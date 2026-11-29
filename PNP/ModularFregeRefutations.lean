/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.ModularFregeParisWilkie
import PNP.AC0FregeTseitinSeparations

/-!
# Polynomial-Size `AC⁰[p]`-Frege Refutations of Modular Tseitin, `Mod_p` Partition, and `benSassonTseitin`

This module constructs explicit polynomial-size depth-`d` (`1 ≤ d`) `AC⁰[p]`-Frege refutations for:

1. **Bounded-Degree Modular Tseitin (`ModPTseitin`) and `Mod_p` Partition (`ModPPartition`):**
   - `modPVertexClauses` and `extractModPGateFromClauses` for bounded-degree modular Tseitin
     instances (`ModPHypergraph`, `modPTseitinCNF`, `cyclicModPHypergraph`), yielding polynomial
     refutations `ac0ModPFrege_poly_refutes_modPTseitin`.
   - `ModPPartitionSpec`, `modPPartitionCNF`, and `cycleModPPartition` (`Count^p_{pm+1}`), with
     polynomial depth-`1` refutations `ac0ModPFrege_poly_refutes_modPPartition` avoiding any
     `2^Δ` blowup via `modPOneOfMutuallyExclDeriv`.

2. **Ben-Sasson Bounded-Degree `Tseitin` Contradictions in `AC⁰[2]`-Frege (`Section 2`):**
   - Structural match between `parityClausesAux` and `modPVertexClauses` at `p = 2`,
     double-counting incidence permutation `incEdges_count_two`, and explicit polynomial-size
     `ac0ModPFregeSystem 2 d` (`1 ≤ d`) refutations `benSassonTseitin_ac0ModP2_poly_refutation`.

## References
- Ben-Sasson (2002), *Hard Examples for the Bounded Depth Frege Proof System*,
  *Comput. Complex.* 11(3–4):109–136.
- Krajíček (1995), *Bounded Arithmetic, Propositional Logic, and Complexity Theory*, Ch. 12.
- Prior-art audit: credits `cslib-frontier` (`Logics/Propositional/ParitySystem/Tseitin.lean`,
  `Logics/Propositional/Frege.lean`) and `open-goat/pequalnp-proofs` (`Defs/ProofComplexityLin.lean`)
  for base propositional/Tseitin/Frege definitions; zero prior mechanizations of modular Frege
  Tseitin/`Mod_p`-partition refutations exist in either repository.
-/

namespace PNP.ModularFregeRefutations

open PNP.ModularFregeCore
open PNP.ModularFregeTranslation
open PNP.ModularFregeParisWilkie
open PNP.ModularBoundedArith
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AC0FregeTseitinCore
open PNP.AC0FregeTseitinSeparations
open PNP.DAGResolutionWidthSize
open PNP.PigeonholeTreeResolution
open PNP.BoundedDepthFregeAndInterpolation hiding Word

/-! ## Section 1: Polynomial-Size `AC⁰[p]`-Frege Refutations of Modular Tseitin and `Mod_p` Partition -/

/-- CNF encoding of the vertex modular constraint `countTrue a es % p = r.val` for arbitrary `p ≥ 1`.
Matches `parityClausesAux` structurally when `p = 2`. -/
def modPVertexClauses {p n : Nat} (hp : 0 < p) : List (Fin n) → Fin p → CNF n
  | [], r => if r = ⟨0, hp⟩ then [] else [[]]
  | e :: es, r =>
      (modPVertexClauses hp es r).map (fun c => ⟨e, true⟩ :: c) ++
      (modPVertexClauses hp es (prevMod hp r)).map (fun c => ⟨e, false⟩ :: c)

/-- Every clause in `modPVertexClauses hp es r` has length `≤ es.length`. -/
theorem modPVertexClauses_len_le {p n : Nat} (hp : 0 < p) :
    ∀ (es : List (Fin n)) (r : Fin p) (c : Clause n),
      c ∈ modPVertexClauses hp es r → c.length ≤ es.length
  | [], r, c, hc => by
      dsimp only [modPVertexClauses] at hc
      split_ifs at hc
      · cases hc
      · rw [List.mem_singleton.mp hc]
        exact Nat.le_refl 0
  | e :: es, r, c, hc => by
      dsimp only [modPVertexClauses] at hc
      rcases List.mem_append.mp hc with h1 | h2
      · rw [List.mem_map] at h1
        obtain ⟨c', hc', rfl⟩ := h1
        have := modPVertexClauses_len_le hp es r c' hc'
        dsimp only [List.length_cons]
        omega
      · rw [List.mem_map] at h2
        obtain ⟨c', hc', rfl⟩ := h2
        have := modPVertexClauses_len_le hp es (prevMod hp r) c' hc'
        dsimp only [List.length_cons]
        omega

/-- Total count of true edges in a list `es` under Boolean assignment `a`. -/
def countTrueEdges {n : Nat} (a : Fin n → Bool) : List (Fin n) → Nat
  | [] => 0
  | e :: es => (if a e then 1 else 0) + countTrueEdges a es

private theorem cnf_eval_append_mod {n : Nat} (c₁ c₂ : CNF n) (a : Fin n → Bool) :
    CNF.eval (c₁ ++ c₂) a = (CNF.eval c₁ a && CNF.eval c₂ a) := by
  dsimp only [CNF.eval]
  rw [List.all_append]

private theorem cnf_eval_map_cons_mod {n : Nat} (lt : Lit n) (cnf : CNF n) (a : Fin n → Bool) :
    CNF.eval (cnf.map fun c => lt :: c) a = (Lit.eval lt a || CNF.eval cnf a) := by
  induction cnf with
  | nil =>
      dsimp only [List.map_nil, CNF.eval, List.all_nil]
      cases Lit.eval lt a
      · rfl
      · rfl
  | cons c cs ih =>
      simp only [List.map_cons, CNF.eval, List.all_cons, Clause.eval_cons] at ih ⊢
      rw [ih]
      cases Lit.eval lt a
      · cases Clause.eval c a
        · cases cs.all (fun cl => Clause.eval cl a)
          · rfl
          · rfl
        · cases cs.all (fun cl => Clause.eval cl a)
          · rfl
          · rfl
      · cases Clause.eval c a
        · cases cs.all (fun cl => Clause.eval cl a)
          · rfl
          · rfl
        · cases cs.all (fun cl => Clause.eval cl a)
          · rfl
          · rfl

/-- Exact semantics of `modPVertexClauses`: satisfied iff `countTrueEdges a es % p = r.val`. -/
theorem modPVertexClauses_eval {p n : Nat} (hp : 0 < p) (a : Fin n → Bool) :
    ∀ (es : List (Fin n)) (r : Fin p),
      (modPVertexClauses hp es r).eval a = decide (countTrueEdges a es % p = r.val)
  | [], r => by
      dsimp only [modPVertexClauses, countTrueEdges]
      split_ifs with hr
      · subst hr
        simp only [Nat.zero_mod, CNF.eval, List.all_nil]
        rfl
      · have hne : (0 : Nat) ≠ r.val := fun h => hr (Fin.ext h.symm)
        simp only [Nat.zero_mod, CNF.eval, List.all_cons, List.all_nil, Clause.eval,
          List.any_nil, Bool.and_true]
        exact (decide_eq_false hne).symm
  | e :: es, r => by
      dsimp only [modPVertexClauses, countTrueEdges]
      rw [cnf_eval_append_mod, cnf_eval_map_cons_mod, cnf_eval_map_cons_mod,
        modPVertexClauses_eval hp a es r, modPVertexClauses_eval hp a es (prevMod hp r)]
      by_cases ha : a e = true
      · have hlt1 : Lit.eval ⟨e, true⟩ a = true := by
          dsimp only [Lit.eval]
          rw [ha]
          rfl
        have hlt2 : Lit.eval ⟨e, false⟩ a = false := by
          dsimp only [Lit.eval]
          rw [ha]
          rfl
        rw [hlt1, hlt2, Bool.true_or, Bool.false_or, Bool.true_and]
        simp only [ha, ↓reduceIte, Nat.add_comm 1]
        exact decide_eq_decide.mpr
          (mod_succ_eq_iff_mod_eq_prevMod hp r (countTrueEdges a es)).symm
      · have haf : a e = false := Bool.eq_false_iff.mpr ha
        have hlt1 : Lit.eval ⟨e, true⟩ a = false := by
          dsimp only [Lit.eval]
          rw [haf]
          rfl
        have hlt2 : Lit.eval ⟨e, false⟩ a = true := by
          dsimp only [Lit.eval]
          rw [haf]
          rfl
        rw [hlt1, hlt2, Bool.false_or, Bool.true_or, Bool.and_true]
        exact decide_eq_decide.mpr (by
          rw [haf]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add])

private def extraLHS {p n : Nat} (extra : Clause n) : List (AC0ModPFormula p n) :=
  (extra.filter fun l => !l.sign).map fun l => .var l.var

private def extraRHS {p n : Nat} (extra : Clause n) : List (AC0ModPFormula p n) :=
  (extra.filter fun l => l.sign).map fun l => .var l.var

private theorem mem_extra_sides {p n : Nat} (extra : Clause n) (l : Lit n) (hl : l ∈ extra) :
    (l.sign = true → AC0ModPCircuit.var (p := p) l.var ∈ extraRHS extra) ∧
    (l.sign = false → AC0ModPCircuit.var (p := p) l.var ∈ extraLHS extra) := by
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · dsimp only [extraRHS]
    rw [List.mem_map]
    refine ⟨l, List.mem_filter.mpr ⟨hl, hs⟩, rfl⟩
  · dsimp only [extraLHS]
    rw [List.mem_map]
    refine ⟨l, List.mem_filter.mpr ⟨hl, ?_⟩, rfl⟩
    rw [hs]
    rfl

private theorem extraLHS_append_true {p n : Nat} (extra : Clause n) (e : Fin n) :
    extraLHS (p := p) (extra ++ [⟨e, true⟩]) = extraLHS extra := by
  dsimp only [extraLHS]
  rw [List.filter_append, List.map_append]
  have hf : ([⟨e, true⟩] : Clause n).filter (fun l => !l.sign) = [] := rfl
  rw [hf, List.map_nil, List.append_nil]

private theorem extraRHS_append_false {p n : Nat} (extra : Clause n) (e : Fin n) :
    extraRHS (p := p) (extra ++ [⟨e, false⟩]) = extraRHS extra := by
  dsimp only [extraRHS]
  rw [List.filter_append, List.map_append]
  have hf : ([⟨e, false⟩] : Clause n).filter (fun l => l.sign) = [] := rfl
  rw [hf, List.map_nil, List.append_nil]

private theorem extraLHS_append_false {p n : Nat} (extra : Clause n) (e : Fin n) :
    extraLHS (p := p) (extra ++ [⟨e, false⟩]) = extraLHS extra ++ [.var e] := by
  dsimp only [extraLHS]
  rw [List.filter_append, List.map_append]
  rfl

private theorem extraRHS_append_true {p n : Nat} (extra : Clause n) (e : Fin n) :
    extraRHS (p := p) (extra ++ [⟨e, true⟩]) = extraRHS extra ++ [.var e] := by
  dsimp only [extraRHS]
  rw [List.filter_append, List.map_append]
  rfl

private theorem extraLHS_depth {p n : Nat} (extra : Clause n) :
    AC0ModPCircuit.depth.listMaxDepth (extraLHS (p := p) extra) = 0 :=
  Nat.eq_zero_of_le_zero (AC0ModPCircuit.listMaxDepth_le 0 _ fun φ hφ => by
    dsimp only [extraLHS] at hφ
    rw [List.mem_map] at hφ
    obtain ⟨_, _, rfl⟩ := hφ
    exact Nat.le_refl 0)

private theorem extraRHS_depth {p n : Nat} (extra : Clause n) :
    AC0ModPCircuit.depth.listMaxDepth (extraRHS (p := p) extra) = 0 :=
  Nat.eq_zero_of_le_zero (AC0ModPCircuit.listMaxDepth_le 0 _ fun φ hφ => by
    dsimp only [extraRHS] at hφ
    rw [List.mem_map] at hφ
    obtain ⟨_, _, rfl⟩ := hφ
    exact Nat.le_refl 0)

private theorem extraSides_size_le {p n : Nat} (extra : Clause n) :
    AC0ModPCircuit.size.listSumSize (extraLHS (p := p) extra) +
      AC0ModPCircuit.size.listSumSize (extraRHS (p := p) extra) ≤ 2 * extra.length := by
  have h1 := AC0ModPCircuit.listSumSize_le 1 (extraLHS (p := p) extra) (fun φ hφ => by
    dsimp only [extraLHS] at hφ
    rw [List.mem_map] at hφ
    obtain ⟨_, _, rfl⟩ := hφ
    exact Nat.le_refl 1)
  have h2 := AC0ModPCircuit.listSumSize_le 1 (extraRHS (p := p) extra) (fun φ hφ => by
    dsimp only [extraRHS] at hφ
    rw [List.mem_map] at hφ
    obtain ⟨_, _, rfl⟩ := hφ
    exact Nat.le_refl 1)
  have hL : (extraLHS (p := p) extra).length ≤ extra.length := by
    dsimp only [extraLHS]
    rw [List.length_map]
    exact List.length_filter_le _ _
  have hR : (extraRHS (p := p) extra).length ≤ extra.length := by
    dsimp only [extraRHS]
    rw [List.length_map]
    exact List.length_filter_le _ _
  omega

private theorem modPGate_vars_size {p n : Nat} (r : Fin p) (es : List (Fin n)) :
    (AC0ModPCircuit.modPGate r (es.map .var)).size = es.length + 1 := by
  dsimp only [AC0ModPCircuit.size]
  have hs : AC0ModPCircuit.size.listSumSize (es.map (AC0ModPCircuit.var (p := p))) = es.length := by
    induction es with
    | nil => rfl
    | cons _ _ ih =>
        dsimp only [List.map, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size, List.length]
        omega
  omega

private theorem listMaxDepth_map_var {p n : Nat} (es : List (Fin n)) :
    AC0ModPCircuit.depth.listMaxDepth (es.map (AC0ModPCircuit.var (p := p))) = 0 := by
  induction es with
  | nil => rfl
  | cons _ _ ih =>
      dsimp only [List.map, AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth]
      omega

private def extractModPGateAux {p n : Nat} (hp : 0 < p) (cnf : CNF n) :
    ∀ (es : List (Fin n)) (extra : Clause n) (r : Fin p),
      (∀ c ∈ modPVertexClauses hp es r, extra ++ c ∈ cnf) →
      { D : AC0ModPFregeDerivation p hp cnf 1
          ⟨extraLHS extra, .modPGate r (es.map .var) :: extraRHS extra⟩ //
        D.symbolSize ≤ (2 ^ (es.length + 1) - 1) * (32 * (es.length + extra.length + 4) ^ 2) }
  | [], extra, r, hcnf => by
      let Γ := extraLHS (p := p) extra
      let Δ : List (AC0ModPFormula p n) := .modPGate r [] :: extraRHS extra
      have hdep : max 1 (AC0ModPSequent.mk Γ Δ).depth ≤ 1 := by
        dsimp only [AC0ModPSequent.depth, Γ, Δ, AC0ModPCircuit.depth.listMaxDepth,
          AC0ModPCircuit.depth]
        rw [extraLHS_depth, extraRHS_depth]
        omega
      by_cases hr : r = ⟨0, hp⟩
      · subst hr
        let d0 : AC0ModPFregeDerivation p hp cnf
            (AC0ModPFregeStep.sequent hp (.modPEmptyTrue (p := p) (n := n))).depth
            ⟨[], [.modPGate ⟨0, hp⟩ []]⟩ :=
          AC0ModPFregeDerivation.ofStep hp cnf (.modPEmptyTrue (p := p) (n := n)) rfl
        have hd0 : max (AC0ModPFregeStep.sequent hp (.modPEmptyTrue (p := p) (n := n))).depth
            (AC0ModPSequent.mk Γ Δ).depth ≤ 1 := by
          simp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
            AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth] at hdep ⊢
          omega
        let D := (d0.structDeriv Γ Δ (fun _ hx => by cases hx)
          (fun _ hy => by
            rw [List.mem_singleton.mp hy]
            exact List.mem_cons_self ..)).weakenDepth hd0
        refine ⟨D, ?_⟩
        have hw := AC0ModPFregeDerivation.weakenDepth_symbolSize
          (d0.structDeriv Γ Δ
            (fun _ hx => by cases hx)
            (fun _ hy => by
              rw [List.mem_singleton.mp hy]
              exact List.mem_cons_self ..)) hd0
        have hst := d0.structDeriv_symbolSize Γ Δ
          (fun _ hx => by cases hx)
          (fun _ hy => by
            rw [List.mem_singleton.mp hy]
            exact List.mem_cons_self ..)
        have hd0_sz : d0.symbolSize = 3 := by
          calc d0.symbolSize
              = (AC0ModPFregeStep.sequent hp (.modPEmptyTrue (p := p) (n := n))).size + 1 :=
                AC0ModPFregeDerivation.ofStep_symbolSize hp cnf (.modPEmptyTrue (p := p) (n := n)) rfl
            _ = 3 := by
                simp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
                  AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
        have hS : (AC0ModPSequent.mk Γ Δ).size ≤ 2 * extra.length + 2 := by
          dsimp only [AC0ModPSequent.size, Γ, Δ, AC0ModPCircuit.size.listSumSize,
            AC0ModPCircuit.size]
          have hs := extraSides_size_le (p := p) extra
          omega
        have hsq : 2 * extra.length + 5 ≤ 32 * (0 + extra.length + 4) ^ 2 := by
          have h1 : 1 ≤ 0 + extra.length + 4 := by omega
          have h2 : 0 + extra.length + 4 ≤ (0 + extra.length + 4) ^ 2 := by
            calc 0 + extra.length + 4 = (0 + extra.length + 4) * 1 := (Nat.mul_one _).symm
              _ ≤ (0 + extra.length + 4) * (0 + extra.length + 4) := Nat.mul_le_mul_left _ h1
              _ = (0 + extra.length + 4) ^ 2 := (Nat.pow_two _).symm
          omega
        dsimp only [D]
        have hnil : ([] : List (Fin n)).length = 0 := rfl
        have hbase : (2 ^ (([] : List (Fin n)).length + 1) - 1) = 1 := rfl
        rw [hw, hst, hd0_sz, hbase, Nat.one_mul, hnil]
        omega
      · have hmem : ([] : Clause n) ∈ modPVertexClauses (n := n) hp ([] : List (Fin n)) r := by
          dsimp only [modPVertexClauses]
          simp only [hr, ↓reduceIte]
          exact List.mem_singleton_self []
        have hc : extra ∈ cnf := by
          simpa only [List.append_nil] using hcnf [] hmem
        let ⟨D, hD⟩ := clauseExtractDeriv hp cnf 1 extra hc Γ Δ
          (fun l hl =>
            ⟨fun hs => List.mem_cons_of_mem _ ((mem_extra_sides extra l hl).1 hs),
             (mem_extra_sides extra l hl).2⟩) hdep
        refine ⟨D, ?_⟩
        have hS : (AC0ModPSequent.mk Γ Δ).size ≤ 2 * extra.length + 2 := by
          dsimp only [AC0ModPSequent.size, Γ, Δ, AC0ModPCircuit.size.listSumSize,
            AC0ModPCircuit.size]
          have hs := extraSides_size_le (p := p) extra
          omega
        have hmul : (extra.length + 3) * (2 * extra.length + (AC0ModPSequent.mk Γ Δ).size + 20) ≤
            32 * (0 + extra.length + 4) ^ 2 := by
          have h1 : extra.length + 3 ≤ 0 + extra.length + 4 := by omega
          have h2 : 2 * extra.length + (AC0ModPSequent.mk Γ Δ).size + 20 ≤
              32 * (0 + extra.length + 4) := by omega
          have hm := Nat.mul_le_mul h1 h2
          calc (extra.length + 3) * (2 * extra.length + (AC0ModPSequent.mk Γ Δ).size + 20)
              ≤ (0 + extra.length + 4) * (32 * (0 + extra.length + 4)) := hm
            _ = 32 * ((0 + extra.length + 4) * (0 + extra.length + 4)) := by ac_rfl
            _ = 32 * (0 + extra.length + 4) ^ 2 := by rw [← Nat.pow_two]
        have hnil : ([] : List (Fin n)).length = 0 := rfl
        have hbase : (2 ^ (([] : List (Fin n)).length + 1) - 1) = 1 := rfl
        rw [hbase, Nat.one_mul, hnil]
        exact Nat.le_trans hD hmul
  | e :: es, extra, r, hcnf => by
      let extraF := extra ++ [⟨e, true⟩]
      let extraT := extra ++ [⟨e, false⟩]
      have hcnfF : ∀ c ∈ modPVertexClauses hp es r, extraF ++ c ∈ cnf := fun c hc => by
        dsimp only [extraF]
        rw [List.append_assoc, List.singleton_append]
        apply hcnf
        dsimp only [modPVertexClauses]
        exact List.mem_append_left _ (List.mem_map_of_mem hc)
      have hcnfT : ∀ c ∈ modPVertexClauses hp es (prevMod hp r), extraT ++ c ∈ cnf := fun c hc => by
        dsimp only [extraT]
        rw [List.append_assoc, List.singleton_append]
        apply hcnf
        dsimp only [modPVertexClauses]
        exact List.mem_append_right _ (List.mem_map_of_mem hc)
      let ⟨D_f0, hD_f0⟩ := extractModPGateAux hp cnf es extraF r hcnfF
      let ⟨D_t0, hD_t0⟩ := extractModPGateAux hp cnf es extraT (prevMod hp r) hcnfT
      let g0 := AC0ModPCircuit.modPGate r (es.map .var)
      let gp := AC0ModPCircuit.modPGate (prevMod hp r) (es.map .var)
      let g1 := AC0ModPCircuit.modPGate r ((e :: es).map .var)
      let ve : AC0ModPFormula p n := .var e
      let Γ := extraLHS (p := p) extra
      let ΔR := extraRHS (p := p) extra
      let d_fStep : AC0ModPFregeDerivation p hp cnf
          (AC0ModPFregeStep.sequent hp (.modPStepFalseIn r ve (es.map .var))).depth
          ⟨[g0], [ve, g1]⟩ :=
        AC0ModPFregeDerivation.ofStep hp cnf (.modPStepFalseIn r ve (es.map .var)) rfl
      let d_tStep : AC0ModPFregeDerivation p hp cnf
          (AC0ModPFregeStep.sequent hp (.modPStepTrueIn r ve (es.map .var))).depth
          ⟨[ve, gp], [g1]⟩ :=
        AC0ModPFregeDerivation.ofStep hp cnf (.modPStepTrueIn r ve (es.map .var)) rfl
      have hdep_Γ : ∀ h ∈ Γ, h.depth ≤ 1 := fun h hh => by
        have := AC0ModPCircuit.depth_le_listMaxDepth (c := h) (cs := Γ) hh
        rw [extraLHS_depth] at this
        omega
      have hdep_ΔR : ∀ h ∈ ΔR, h.depth ≤ 1 := fun h hh => by
        have := AC0ModPCircuit.depth_le_listMaxDepth (c := h) (cs := ΔR) hh
        rw [extraRHS_depth] at this
        omega
      have hd_f1 : max 1 (AC0ModPSequent.mk Γ (g0 :: ve :: g1 :: ΔR)).depth ≤ 1 :=
        Nat.max_le.mpr ⟨Nat.le_refl 1, seq_depth_le_of_mem hdep_Γ (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz1
          · dsimp only [g0, AC0ModPCircuit.depth]
            rw [listMaxDepth_map_var]
          · rcases List.mem_cons.mp hz1 with rfl | hz2
            · dsimp only [ve, AC0ModPCircuit.depth]
              omega
            · rcases List.mem_cons.mp hz2 with rfl | hz3
              · dsimp only [g1, AC0ModPCircuit.depth]
                rw [listMaxDepth_map_var]
              · exact hdep_ΔR z hz3)⟩
      have hd_f2 : max (AC0ModPFregeStep.sequent hp (.modPStepFalseIn r ve (es.map .var))).depth
          (AC0ModPSequent.mk (g0 :: Γ) (ve :: g1 :: ΔR)).depth ≤ 1 :=
        Nat.max_le.mpr ⟨by
          simp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
            AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth, ve,
            listMaxDepth_map_var]
          omega,
          seq_depth_le_of_mem (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz1
            · dsimp only [g0, AC0ModPCircuit.depth]
              rw [listMaxDepth_map_var]
            · exact hdep_Γ z hz1) (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz1
            · dsimp only [ve, AC0ModPCircuit.depth]
              omega
            · rcases List.mem_cons.mp hz1 with rfl | hz2
              · dsimp only [g1, AC0ModPCircuit.depth]
                rw [listMaxDepth_map_var]
              · exact hdep_ΔR z hz2)⟩
      let hL_f0 : ∀ φ ∈ extraLHS (p := p) extraF, φ ∈ Γ := fun φ hφ => by
        dsimp only [extraF] at hφ
        rw [extraLHS_append_true] at hφ
        exact hφ
      let hR_f0 : ∀ ψ ∈ g0 :: extraRHS (p := p) extraF, ψ ∈ g0 :: ve :: g1 :: ΔR :=
        fun ψ hψ => by
          rcases List.mem_cons.mp hψ with rfl | hψ1
          · exact List.mem_cons_self ..
          · dsimp only [extraF] at hψ1
            rw [extraRHS_append_true] at hψ1
            rcases List.mem_append.mp hψ1 with h1 | h2
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1))
            · rw [List.mem_singleton.mp h2]
              exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      let D_f1 := (D_f0.structDeriv Γ (g0 :: ve :: g1 :: ΔR) hL_f0 hR_f0).weakenDepth hd_f1
      let D_f2 := (d_fStep.structDeriv (g0 :: Γ) (ve :: g1 :: ΔR)
        (fun _ hx => by
          rw [List.mem_singleton.mp hx]
          exact List.mem_cons_self ..)
        (fun _ hy => by
          rcases List.mem_cons.mp hy with rfl | hy1
          · exact List.mem_cons_self ..
          · rw [List.mem_singleton.mp hy1]
            exact List.mem_cons_of_mem _ (List.mem_cons_self ..))).weakenDepth hd_f2
      have hd_f_fin : max (max 1 1) (AC0ModPSequent.mk Γ (ve :: g1 :: ΔR)).depth ≤ 1 :=
        Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl 1, Nat.le_refl 1⟩,
          seq_depth_le_of_mem hdep_Γ (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz1
            · dsimp only [ve, AC0ModPCircuit.depth]
              omega
            · rcases List.mem_cons.mp hz1 with rfl | hz2
              · dsimp only [g1, AC0ModPCircuit.depth]
                rw [listMaxDepth_map_var]
              · exact hdep_ΔR z hz2)⟩
      let D_f := (D_f1.cutDeriv D_f2).weakenDepth hd_f_fin
      have hd_t1 : max 1 (AC0ModPSequent.mk (ve :: Γ) (gp :: g1 :: ΔR)).depth ≤ 1 :=
        Nat.max_le.mpr ⟨Nat.le_refl 1, seq_depth_le_of_mem
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz1
            · dsimp only [ve, AC0ModPCircuit.depth]
              omega
            · exact hdep_Γ z hz1)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz1
            · dsimp only [gp, AC0ModPCircuit.depth]
              rw [listMaxDepth_map_var]
            · rcases List.mem_cons.mp hz1 with rfl | hz2
              · dsimp only [g1, AC0ModPCircuit.depth]
                rw [listMaxDepth_map_var]
              · exact hdep_ΔR z hz2)⟩
      have hd_t2 : max (AC0ModPFregeStep.sequent hp (.modPStepTrueIn r ve (es.map .var))).depth
          (AC0ModPSequent.mk (gp :: ve :: Γ) (g1 :: ΔR)).depth ≤ 1 :=
        Nat.max_le.mpr ⟨by
          simp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
            AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth, ve,
            listMaxDepth_map_var]
          omega,
          seq_depth_le_of_mem (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz1
            · dsimp only [gp, AC0ModPCircuit.depth]
              rw [listMaxDepth_map_var]
            · rcases List.mem_cons.mp hz1 with rfl | hz2
              · dsimp only [ve, AC0ModPCircuit.depth]
                omega
              · exact hdep_Γ z hz2) (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz1
            · dsimp only [g1, AC0ModPCircuit.depth]
              rw [listMaxDepth_map_var]
            · exact hdep_ΔR z hz1)⟩
      let hL_t0 : ∀ φ ∈ extraLHS (p := p) extraT, φ ∈ ve :: Γ := fun φ hφ => by
        dsimp only [extraT] at hφ
        rw [extraLHS_append_false] at hφ
        rcases List.mem_append.mp hφ with h1 | h2
        · exact List.mem_cons_of_mem _ h1
        · rw [List.mem_singleton.mp h2]
          exact List.mem_cons_self ..
      let hR_t0 : ∀ ψ ∈ gp :: extraRHS (p := p) extraT, ψ ∈ gp :: g1 :: ΔR := fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | hψ1
        · exact List.mem_cons_self ..
        · dsimp only [extraT] at hψ1
          rw [extraRHS_append_false] at hψ1
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hψ1)
      let D_t1 := (D_t0.structDeriv (ve :: Γ) (gp :: g1 :: ΔR) hL_t0 hR_t0).weakenDepth hd_t1
      let D_t2 := (d_tStep.structDeriv (gp :: ve :: Γ) (g1 :: ΔR)
        (fun _ hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          · rw [List.mem_singleton.mp hx1]
            exact List.mem_cons_self ..)
        (fun _ hy => by
          rw [List.mem_singleton.mp hy]
          exact List.mem_cons_self ..)).weakenDepth hd_t2
      have hd_t_fin : max (max 1 1) (AC0ModPSequent.mk (ve :: Γ) (g1 :: ΔR)).depth ≤ 1 :=
        Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl 1, Nat.le_refl 1⟩,
          seq_depth_le_of_mem
            (fun z hz => by
              rcases List.mem_cons.mp hz with rfl | hz1
              · dsimp only [ve, AC0ModPCircuit.depth]
                omega
              · exact hdep_Γ z hz1)
            (fun z hz => by
              rcases List.mem_cons.mp hz with rfl | hz1
              · dsimp only [g1, AC0ModPCircuit.depth]
                rw [listMaxDepth_map_var]
              · exact hdep_ΔR z hz1)⟩
      let D_t := (D_t1.cutDeriv D_t2).weakenDepth hd_t_fin
      have hd_fin : max (max 1 1) (AC0ModPSequent.mk Γ (g1 :: ΔR)).depth ≤ 1 :=
        Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl 1, Nat.le_refl 1⟩,
          seq_depth_le_of_mem hdep_Γ (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz1
            · dsimp only [g1, AC0ModPCircuit.depth]
              rw [listMaxDepth_map_var]
            · exact hdep_ΔR z hz1)⟩
      let D_fin := (D_f.cutDeriv D_t).weakenDepth hd_fin
      refine ⟨D_fin, ?_⟩
      have hw_fin := AC0ModPFregeDerivation.weakenDepth_symbolSize (D_f.cutDeriv D_t) hd_fin
      have hcut_fin := D_f.cutDeriv_symbolSize D_t
      have hw_f := AC0ModPFregeDerivation.weakenDepth_symbolSize (D_f1.cutDeriv D_f2) hd_f_fin
      have hcut_f := D_f1.cutDeriv_symbolSize D_f2
      have hw_f1 := AC0ModPFregeDerivation.weakenDepth_symbolSize
        (D_f0.structDeriv Γ (g0 :: ve :: g1 :: ΔR) hL_f0 hR_f0) hd_f1
      have hst_f1 := D_f0.structDeriv_symbolSize Γ (g0 :: ve :: g1 :: ΔR) hL_f0 hR_f0
      have hw_f2 := AC0ModPFregeDerivation.weakenDepth_symbolSize
        (d_fStep.structDeriv (g0 :: Γ) (ve :: g1 :: ΔR)
          (fun _ hx => by
            rw [List.mem_singleton.mp hx]
            exact List.mem_cons_self ..)
          (fun _ hy => by
            rcases List.mem_cons.mp hy with rfl | hy1
            · exact List.mem_cons_self ..
            · rw [List.mem_singleton.mp hy1]
              exact List.mem_cons_of_mem _ (List.mem_cons_self ..))) hd_f2
      have hst_f2 := d_fStep.structDeriv_symbolSize (g0 :: Γ) (ve :: g1 :: ΔR)
        (fun _ hx => by
          rw [List.mem_singleton.mp hx]
          exact List.mem_cons_self ..)
        (fun _ hy => by
          rcases List.mem_cons.mp hy with rfl | hy1
          · exact List.mem_cons_self ..
          · rw [List.mem_singleton.mp hy1]
            exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hd_fStep_sz : d_fStep.symbolSize =
          (AC0ModPSequent.mk [g0] [ve, g1]).size + 1 := by
        calc d_fStep.symbolSize
            = (AC0ModPFregeStep.sequent hp (.modPStepFalseIn r ve (es.map .var))).size + 1 :=
              AC0ModPFregeDerivation.ofStep_symbolSize hp cnf
                (.modPStepFalseIn r ve (es.map .var)) rfl
          _ = (AC0ModPSequent.mk [g0] [ve, g1]).size + 1 := rfl
      have hw_t := AC0ModPFregeDerivation.weakenDepth_symbolSize (D_t1.cutDeriv D_t2) hd_t_fin
      have hcut_t := D_t1.cutDeriv_symbolSize D_t2
      have hw_t1 := AC0ModPFregeDerivation.weakenDepth_symbolSize
        (D_t0.structDeriv (ve :: Γ) (gp :: g1 :: ΔR) hL_t0 hR_t0) hd_t1
      have hst_t1 := D_t0.structDeriv_symbolSize (ve :: Γ) (gp :: g1 :: ΔR) hL_t0 hR_t0
      have hw_t2 := AC0ModPFregeDerivation.weakenDepth_symbolSize
        (d_tStep.structDeriv (gp :: ve :: Γ) (g1 :: ΔR)
          (fun _ hx => by
            rcases List.mem_cons.mp hx with rfl | hx1
            · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
            · rw [List.mem_singleton.mp hx1]
              exact List.mem_cons_self ..)
          (fun _ hy => by
            rw [List.mem_singleton.mp hy]
            exact List.mem_cons_self ..)) hd_t2
      have hst_t2 := d_tStep.structDeriv_symbolSize (gp :: ve :: Γ) (g1 :: ΔR)
        (fun _ hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          · rw [List.mem_singleton.mp hx1]
            exact List.mem_cons_self ..)
        (fun _ hy => by
          rw [List.mem_singleton.mp hy]
          exact List.mem_cons_self ..)
      have hd_tStep_sz : d_tStep.symbolSize =
          (AC0ModPSequent.mk [ve, gp] [g1]).size + 1 := by
        calc d_tStep.symbolSize
            = (AC0ModPFregeStep.sequent hp (.modPStepTrueIn r ve (es.map .var))).size + 1 :=
              AC0ModPFregeDerivation.ofStep_symbolSize hp cnf
                (.modPStepTrueIn r ve (es.map .var)) rfl
          _ = (AC0ModPSequent.mk [ve, gp] [g1]).size + 1 := rfl
      let B := es.length + extra.length + 4
      have hsides := extraSides_size_le (p := p) extra
      have hg0_sz : g0.size = es.length + 1 := modPGate_vars_size r es
      have hgp_sz : gp.size = es.length + 1 := modPGate_vars_size (prevMod hp r) es
      have hg1_sz : g1.size = es.length + 2 := by
        dsimp only [g1]
        rw [modPGate_vars_size r (e :: es), List.length_cons]
      have hraw : D_fin.symbolSize ≤ D_f0.symbolSize + D_t0.symbolSize + 32 * B := by
        have hc0 : D_fin.symbolSize ≤ D_f.symbolSize + D_t.symbolSize +
            (AC0ModPSequent.mk Γ (g1 :: ΔR)).size :=
          Nat.le_trans (Nat.le_of_eq hw_fin) hcut_fin
        have hcf : D_f.symbolSize ≤ D_f1.symbolSize + D_f2.symbolSize +
            (AC0ModPSequent.mk Γ (ve :: g1 :: ΔR)).size :=
          Nat.le_trans (Nat.le_of_eq hw_f) hcut_f
        have hct : D_t.symbolSize ≤ D_t1.symbolSize + D_t2.symbolSize +
            (AC0ModPSequent.mk (ve :: Γ) (g1 :: ΔR)).size :=
          Nat.le_trans (Nat.le_of_eq hw_t) hcut_t
        dsimp only [D_f1, D_f2] at hcf
        dsimp only [D_t1, D_t2] at hct
        rw [hw_f1, hst_f1, hw_f2, hst_f2, hd_fStep_sz] at hcf
        rw [hw_t1, hst_t1, hw_t2, hst_t2, hd_tStep_sz] at hct
        dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, ve, AC0ModPCircuit.size,
          Γ, ΔR, B] at hc0 hcf hct ⊢
        omega
      have hlen_F : extraF.length = extra.length + 1 := by
        dsimp only [extraF]
        rw [List.length_append, List.length_singleton]
      have hlen_T : extraT.length = extra.length + 1 := by
        dsimp only [extraT]
        rw [List.length_append, List.length_singleton]
      rw [hlen_F] at hD_f0
      rw [hlen_T] at hD_t0
      have hstep_b : (2 ^ (es.length + 1) - 1) * (32 * (es.length + (extra.length + 1) + 4) ^ 2) +
          (2 ^ (es.length + 1) - 1) * (32 * (es.length + (extra.length + 1) + 4) ^ 2) + 32 * B ≤
          (2 ^ ((e :: es).length + 1) - 1) * (32 * ((e :: es).length + extra.length + 4) ^ 2) := by
        let C := (e :: es).length + extra.length + 4
        let M := 32 * C ^ 2
        have hBeq : es.length + (extra.length + 1) + 4 = C := by
          dsimp only [C]
          rw [List.length_cons]
          omega
        have hB1 : B ≤ C := by
          dsimp only [B, C, List.length_cons]
          omega
        have h1C : 1 ≤ C := by
          dsimp only [C]
          omega
        have hBsq : B ≤ C ^ 2 := by
          calc B ≤ C := hB1
            _ = C * 1 := (Nat.mul_one _).symm
            _ ≤ C * C := Nat.mul_le_mul_left C h1C
            _ = C ^ 2 := (Nat.pow_two C).symm
        have h32 : 32 * B ≤ M := Nat.mul_le_mul_left 32 hBsq
        have hpow_ge : 1 ≤ 2 ^ (es.length + 1) := Nat.one_le_two_pow
        have hcoeff : 2 * (2 ^ (es.length + 1) - 1) + 1 = 2 ^ ((e :: es).length + 1) - 1 := by
          rw [List.length_cons, Nat.pow_succ]
          omega
        have hsum : (2 ^ (es.length + 1) - 1) * M + (2 ^ (es.length + 1) - 1) * M + 32 * B ≤
            (2 ^ ((e :: es).length + 1) - 1) * M := by
          calc (2 ^ (es.length + 1) - 1) * M + (2 ^ (es.length + 1) - 1) * M + 32 * B
              ≤ (2 ^ (es.length + 1) - 1) * M + (2 ^ (es.length + 1) - 1) * M + M :=
                Nat.add_le_add_left h32 _
            _ = (2 * (2 ^ (es.length + 1) - 1) + 1) * M := by
                rw [Nat.add_mul (2 * (2 ^ (es.length + 1) - 1)) 1 M, Nat.one_mul,
                  Nat.two_mul, Nat.add_mul]
            _ = (2 ^ ((e :: es).length + 1) - 1) * M := by rw [hcoeff]
        rw [hBeq]
        exact hsum
      exact Nat.le_trans hraw (Nat.le_trans (Nat.add_le_add_right
        (Nat.add_le_add hD_f0 hD_t0) (32 * B)) hstep_b)

/-- Extract `[] ⇒ [.modPGate r (es.map .var)]` directly from `modPVertexClauses hp es r ⊆ cnf`. -/
def extractModPGateFromClauses {p n : Nat} (hp : 0 < p) (cnf : CNF n)
    (es : List (Fin n)) (r : Fin p)
    (hcnf : ∀ c ∈ modPVertexClauses hp es r, c ∈ cnf) :
    { D : AC0ModPFregeDerivation p hp cnf 1 ⟨[], [.modPGate r (es.map .var)]⟩ //
      D.symbolSize ≤ 2 ^ (es.length + 1) * (32 * (es.length + 4) ^ 2) } :=
  let ⟨D, hD⟩ := extractModPGateAux hp cnf es [] r (fun c hc => hcnf c hc)
  ⟨D, by
    change D.symbolSize ≤ 2 ^ (es.length + 1) * (32 * (es.length + 4) ^ 2)
    have hD' : D.symbolSize ≤ (2 ^ (es.length + 1) - 1) * (32 * (es.length + 4) ^ 2) := by
      have hlen : ([] : Clause n).length = 0 := rfl
      rw [hlen, Nat.add_zero] at hD
      exact hD
    exact Nat.le_trans hD' (Nat.mul_le_mul_right _ (Nat.sub_le _ 1))⟩


private theorem listMaxDepth_flatten_map_var {p n : Nat}
    (pairs : List (Fin p × List (Fin n))) :
    AC0ModPCircuit.depth.listMaxDepth
      ((pairs.map (fun q => (q.1, q.2.map (AC0ModPCircuit.var (p := p))))).map Prod.snd).flatten =
      0 := by
  induction pairs with
  | nil => rfl
  | cons q rest ih =>
      change AC0ModPCircuit.depth.listMaxDepth
        (q.2.map (AC0ModPCircuit.var (p := p)) ++
          ((rest.map (fun q => (q.1, q.2.map (AC0ModPCircuit.var (p := p))))).map Prod.snd).flatten) = 0
      rw [listMaxDepth_append, listMaxDepth_map_var, ih]
      rfl

private theorem listSumSize_var_map {p n : Nat} (xs : List (Fin n)) :
    AC0ModPCircuit.size.listSumSize (xs.map (AC0ModPCircuit.var (p := p))) = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
      dsimp only [List.map, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size, List.length]
      omega

private theorem listSumSize_modPGate_varPairs {p n : Nat}
    (pairs : List (Fin p × List (Fin n))) :
    AC0ModPCircuit.size.listSumSize
      (pairs.map (fun q => AC0ModPCircuit.modPGate (p := p) (n := n) q.1 (q.2.map .var))) =
      (pairs.flatMap Prod.snd).length + pairs.length := by
  induction pairs with
  | nil => rfl
  | cons q rest ih =>
      dsimp only [List.map, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
      rw [List.flatMap_cons, List.length_append, List.length_cons, listSumSize_var_map, ih]
      omega

private theorem flatten_varPairs_eq {p n : Nat} (pairs : List (Fin p × List (Fin n))) :
    ((pairs.map (fun q => (q.1, q.2.map (AC0ModPCircuit.var (p := p))))).map Prod.snd).flatten =
      (pairs.flatMap Prod.snd).map (AC0ModPCircuit.var (p := p)) := by
  induction pairs with
  | nil => rfl
  | cons q rest ih =>
      rw [List.map_cons, List.map_cons, List.flatten_cons, List.flatMap_cons, List.map_append]
      exact congrArg ((q.2.map (AC0ModPCircuit.var (p := p))) ++ ·) ih

private theorem flatMap_replicate_map {α β : Type} (p : Nat) (f : α → β) (xs : List α) :
    (xs.flatMap (List.replicate p)).map f = (xs.map f).flatMap (List.replicate p) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.flatMap_cons, List.map_cons, List.map_append, List.map_replicate]
      exact congrArg (List.replicate p (f x) ++ ·) ih

private theorem seq_depth_le_one_of_var_gate {p n : Nat} (r : Fin p) (xs : List (Fin n)) :
    (AC0ModPSequent.mk (p := p) (n := n) [] [.modPGate r (xs.map .var)]).depth ≤ 1 := by
  dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth]
  rw [listMaxDepth_map_var]
  omega

private theorem listSumSize_cons_pw {p n : Nat} (a : AC0ModPFormula p n)
    (as : List (AC0ModPFormula p n)) :
    AC0ModPCircuit.size.listSumSize (a :: as) = a.size + AC0ModPCircuit.size.listSumSize as := rfl

private theorem listSumSize_nil_pw {p n : Nat} :
    AC0ModPCircuit.size.listSumSize ([] : List (AC0ModPFormula p n)) = 0 := rfl

private theorem var_size_pw {p n : Nat} (v : Fin n) :
    (AC0ModPCircuit.var (p := p) v).size = 1 := rfl

/-- Iteratively cut a list of closed unit hypotheses `[] ⊢ [f x]` against `xs.map f ⊢ Δ`. -/
private def cutAllLHS {α : Type} {p n : Nat} (hp : 0 < p) (cnf : CNF n) (d : Nat)
    (f : α → AC0ModPFormula p n) :
    ∀ (xs : List α) (Δ : List (AC0ModPFormula p n)) (M : Nat),
      (∀ x ∈ xs, (f x).depth ≤ d) →
      (∀ δ ∈ Δ, δ.depth ≤ d) →
      (∀ x, { D : AC0ModPFregeDerivation p hp cnf d ⟨[], [f x]⟩ // D.symbolSize ≤ M }) →
      (D_main : AC0ModPFregeDerivation p hp cnf d ⟨xs.map f, Δ⟩) →
      { D : AC0ModPFregeDerivation p hp cnf d ⟨[], Δ⟩ //
        D.symbolSize ≤ D_main.symbolSize +
          xs.length * (M + 4 * (AC0ModPCircuit.size.listSumSize (xs.map f) +
            AC0ModPCircuit.size.listSumSize Δ + 4)) }
  | [], Δ, _, _, _, _, D_main => ⟨D_main, Nat.le_add_right _ _⟩
  | x :: rest, Δ, M, hd_xs, hd_Δ, hds, D_main => by
      have hd_h : (f x).depth ≤ d := hd_xs x (List.mem_cons_self ..)
      have hd_rest : ∀ g ∈ rest.map f, g.depth ≤ d := fun g hg => by
        rw [List.mem_map] at hg
        obtain ⟨y, hy, rfl⟩ := hg
        exact hd_xs y (List.mem_cons_of_mem _ hy)
      let ⟨D_h, hD_h⟩ := hds x
      have hd_st : max d (AC0ModPSequent.mk [] (f x :: Δ)).depth ≤ d :=
        Nat.max_le.mpr ⟨Nat.le_refl d, seq_depth_le_of_mem (fun _ hx => by cases hx)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz1
            · exact hd_h
            · exact hd_Δ z hz1)⟩
      let D_h1 := (D_h.structDeriv [] (f x :: Δ) (fun _ hx => by cases hx)
        (fun _ hy => by
          rw [List.mem_singleton.mp hy]
          exact List.mem_cons_self ..)).weakenDepth hd_st
      have hd_h_rest : max d (AC0ModPSequent.mk (rest.map f) (f x :: Δ)).depth ≤ d :=
        Nat.max_le.mpr ⟨Nat.le_refl d, seq_depth_le_of_mem hd_rest
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz1
            · exact hd_h
            · exact hd_Δ z hz1)⟩
      let D_h2 := (D_h1.structDeriv (rest.map f) (f x :: Δ) (fun _ hx => by cases hx)
        (fun _ hy => hy)).weakenDepth hd_h_rest
      have hd_cut : max (max d d) (AC0ModPSequent.mk (rest.map f) Δ).depth ≤ d :=
        Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl d, Nat.le_refl d⟩,
          seq_depth_le_of_mem hd_rest hd_Δ⟩
      let D_step := (D_h2.cutDeriv D_main).weakenDepth hd_cut
      let ⟨D_rec, hD_rec⟩ := cutAllLHS hp cnf d f rest Δ M
        (fun y hy => hd_xs y (List.mem_cons_of_mem _ hy)) hd_Δ hds D_step
      refine ⟨D_rec, ?_⟩
      have hw_cut := AC0ModPFregeDerivation.weakenDepth_symbolSize
        (D_h2.cutDeriv D_main) hd_cut
      have hcut := D_h2.cutDeriv_symbolSize D_main
      have hw_h2 := AC0ModPFregeDerivation.weakenDepth_symbolSize
        (D_h1.structDeriv (rest.map f) (f x :: Δ)
          (fun _ hx => by cases hx) (fun _ hy => hy)) hd_h_rest
      have hst_h2 := D_h1.structDeriv_symbolSize (rest.map f) (f x :: Δ)
        (fun _ hx => by cases hx) (fun _ hy => hy)
      have hw_h1 := AC0ModPFregeDerivation.weakenDepth_symbolSize
        (D_h.structDeriv [] (f x :: Δ)
          (fun _ hx => by cases hx)
          (fun _ hy => by
            rw [List.mem_singleton.mp hy]
            exact List.mem_cons_self ..)) hd_st
      have hst_h1 := D_h.structDeriv_symbolSize [] (f x :: Δ)
        (fun _ hx => by cases hx)
        (fun _ hy => by
          rw [List.mem_singleton.mp hy]
          exact List.mem_cons_self ..)
      have hsz_tot : AC0ModPCircuit.size.listSumSize ((x :: rest).map f) =
          (f x).size + AC0ModPCircuit.size.listSumSize (rest.map f) := by
        rw [List.map_cons, listSumSize_cons_pw]
      have h_Dh1 : D_h1.symbolSize = D_h.symbolSize + (AC0ModPSequent.mk [] (f x :: Δ)).size := by
        dsimp only [D_h1]
        rw [hw_h1, hst_h1]
      have h_Dh2 : D_h2.symbolSize =
          D_h1.symbolSize + (AC0ModPSequent.mk (rest.map f) (f x :: Δ)).size := by
        dsimp only [D_h2]
        rw [hw_h2, hst_h2]
      have hstep_sz : D_step.symbolSize ≤ D_main.symbolSize + M +
          4 * (AC0ModPCircuit.size.listSumSize ((x :: rest).map f) +
            AC0ModPCircuit.size.listSumSize Δ + 4) := by
        dsimp only [D_step]
        rw [hw_cut]
        have hc := hcut
        rw [h_Dh2, h_Dh1] at hc
        dsimp only [AC0ModPSequent.size] at hc
        rw [listSumSize_nil_pw, listSumSize_cons_pw] at hc
        rw [hsz_tot]
        omega
      let B := AC0ModPCircuit.size.listSumSize ((x :: rest).map f) +
        AC0ModPCircuit.size.listSumSize Δ + 4
      let B' := AC0ModPCircuit.size.listSumSize (rest.map f) +
        AC0ModPCircuit.size.listSumSize Δ + 4
      have hBB : B' ≤ B := by
        dsimp only [B, B']
        rw [hsz_tot]
        omega
      have hrec_le : rest.length * (M + 4 * B') ≤ rest.length * (M + 4 * B) :=
        Nat.mul_le_mul_left rest.length (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hBB) M)
      have hlen : (x :: rest).length * (M + 4 * B) =
          rest.length * (M + 4 * B) + (M + 4 * B) := by
        rw [List.length_cons, Nat.succ_mul]
      calc D_rec.symbolSize
          ≤ D_step.symbolSize + rest.length * (M + 4 * B') := hD_rec
        _ ≤ (D_main.symbolSize + M + 4 * B) + rest.length * (M + 4 * B) :=
            Nat.add_le_add hstep_sz hrec_le
        _ = D_main.symbolSize + (x :: rest).length * (M + 4 * B) := by
            rw [hlen]
            omega

private theorem length_flatMap_replicate {α : Type} (p : Nat) :
    ∀ xs : List α, (xs.flatMap (List.replicate p)).length = p * xs.length
  | [] => (Nat.mul_zero p).symm
  | _ :: rest => by
      rw [List.flatMap_cons, List.length_append, List.length_replicate,
        length_flatMap_replicate p rest, List.length_cons, Nat.mul_succ, Nat.add_comm p]

/-- Common depth-`1` polynomial refutation engine combining per-vertex `MOD_p` derivations via
`modPSumListDeriv`, edge-multiplicity permutation (`modPPermDeriv`), and `modPCancelGroupListDeriv`. -/
def refuteViaModPGateSum {α : Type} {p n : Nat} (hp : 0 < p) (cnf : CNF n)
    (xs : List α) (g : α → Fin p × List (Fin n)) (reps : List (Fin n)) (M_v : Nat)
    (hds : ∀ x : α,
      { D : AC0ModPFregeDerivation p hp cnf 1 ⟨[], [.modPGate (g x).1 ((g x).2.map .var)]⟩ //
        D.symbolSize ≤ M_v })
    (hperm : ((xs.map g).flatMap Prod.snd).Perm (reps.flatMap (List.replicate p)))
    (hne : finSumList hp ((xs.map g).map Prod.fst) ≠ ⟨0, hp⟩) :
    { π : AC0ModPFregeRefutation p hp cnf 1 //
      π.symbolSize ≤ xs.length * M_v +
        6000 * p ^ 3 *
          (p * reps.length + ((xs.map g).flatMap Prod.snd).length + xs.length + p + 12) ^ 4 } :=
  by
    let pairs := xs.map g
    let varPairs : List (Fin p × List (AC0ModPFormula p n)) :=
      pairs.map (fun q => (q.1, q.2.map (AC0ModPCircuit.var (p := p))))
    let hs := varPairs.map (fun q => AC0ModPCircuit.modPGate q.1 q.2)
    let r_tot := finSumList hp (pairs.map Prod.fst)
    let allInc := (pairs.flatMap Prod.snd).map (AC0ModPCircuit.var (p := p))
    let allReps := reps.map (AC0ModPCircuit.var (p := p))
    let ⟨D_sum0, hD_sum0⟩ := modPSumListDeriv hp cnf varPairs
    have hd_sum : 1 + AC0ModPCircuit.depth.listMaxDepth (varPairs.map Prod.snd).flatten = 1 := by
      dsimp only [varPairs]
      rw [listMaxDepth_flatten_map_var]
    have hd_sum_le : 1 + AC0ModPCircuit.depth.listMaxDepth (varPairs.map Prod.snd).flatten ≤ 1 :=
      Nat.le_of_eq hd_sum
    have hfr_eq : finSumList hp (varPairs.map Prod.fst) = r_tot := by
      dsimp only [varPairs, r_tot]
      rw [List.map_map]
      rfl
    have hfl_eq : (varPairs.map Prod.snd).flatten = allInc := by
      dsimp only [varPairs, allInc]
      exact flatten_varPairs_eq pairs
    have heq_sum : AC0ModPSequent.mk hs
        [.modPGate (finSumList hp (varPairs.map Prod.fst)) (varPairs.map Prod.snd).flatten] =
        AC0ModPSequent.mk hs [.modPGate r_tot allInc] :=
      congrArg (fun x => AC0ModPSequent.mk hs [x]) (by rw [hfr_eq, hfl_eq])
    let fGate : α → AC0ModPFormula p n :=
      fun x => AC0ModPCircuit.modPGate (g x).1 ((g x).2.map .var)
    have hhs_eq : hs = xs.map fGate := by
      dsimp only [hs, varPairs, pairs, fGate]
      rw [List.map_map, List.map_map]
      rfl
    let D_sum1 := substDerivSeq (congrArg (fun l => AC0ModPSequent.mk l [.modPGate r_tot allInc]) hhs_eq)
      ((substDerivSeq heq_sum D_sum0).weakenDepth hd_sum_le)
    have hd_hs : ∀ x ∈ xs, (fGate x).depth ≤ 1 := fun x _ => by
      dsimp only [fGate, AC0ModPCircuit.depth]
      rw [listMaxDepth_map_var]
    have hd_inc : (AC0ModPCircuit.modPGate r_tot allInc).depth ≤ 1 := by
      dsimp only [AC0ModPCircuit.depth, allInc]
      rw [listMaxDepth_map_var]
    let ⟨D_g0, hD_g0⟩ := cutAllLHS hp cnf 1 fGate xs [.modPGate r_tot allInc] M_v
      hd_hs (fun z hz => by
        rw [List.mem_singleton.mp hz]
        exact hd_inc) hds D_sum1
    have hperm_vars : allInc.Perm (allReps.flatMap (List.replicate p)) := by
      dsimp only [allInc, allReps]
      rw [← flatMap_replicate_map]
      exact hperm.map _
    let ⟨D_perm0, hD_perm0⟩ := modPPermDeriv hp cnf r_tot hperm_vars
    have hd_perm : 1 + AC0ModPCircuit.depth.listMaxDepth (allReps.flatMap (List.replicate p)) = 1 := by
      dsimp only [allReps]
      rw [← flatMap_replicate_map, listMaxDepth_map_var]
    have hd_perm_le : 1 + AC0ModPCircuit.depth.listMaxDepth (allReps.flatMap (List.replicate p)) ≤ 1 :=
      Nat.le_of_eq hd_perm
    let D_perm := D_perm0.weakenDepth hd_perm_le
    have hd_reps_g : (AC0ModPCircuit.modPGate r_tot (allReps.flatMap (List.replicate p))).depth ≤ 1 := by
      dsimp only [AC0ModPCircuit.depth, allReps]
      rw [← flatMap_replicate_map, listMaxDepth_map_var]
    have hd_g0_st : max 1 (AC0ModPSequent.mk []
        [.modPGate r_tot allInc, .modPGate r_tot (allReps.flatMap (List.replicate p))]).depth ≤ 1 :=
      Nat.max_le.mpr ⟨Nat.le_refl 1, seq_depth_le_of_mem (fun _ hx => by cases hx)
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz1
          · exact hd_inc
          · rw [List.mem_singleton.mp hz1]
            exact hd_reps_g)⟩
    let D_g0_st := (D_g0.structDeriv []
        [.modPGate r_tot allInc, .modPGate r_tot (allReps.flatMap (List.replicate p))]
        (fun _ hx => by cases hx)
        (fun _ hy => by
          rw [List.mem_singleton.mp hy]
          exact List.mem_cons_self ..)).weakenDepth hd_g0_st
    have hd_c1 : max (max 1 1)
        (AC0ModPSequent.mk [] [.modPGate r_tot (allReps.flatMap (List.replicate p))]).depth ≤ 1 :=
      Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl 1, Nat.le_refl 1⟩,
        seq_depth_le_of_mem (fun _ hx => by cases hx)
          (fun z hz => by
            rw [List.mem_singleton.mp hz]
            exact hd_reps_g)⟩
    let D_g1 := (D_g0_st.cutDeriv D_perm).weakenDepth hd_c1
    let ⟨D_can0, hD_can0⟩ := modPCancelGroupListDeriv hp cnf r_tot [] allReps
    have hd_can : 1 + max (AC0ModPCircuit.depth.listMaxDepth allReps)
        (AC0ModPCircuit.depth.listMaxDepth ([] : List (AC0ModPFormula p n))) = 1 := by
      dsimp only [allReps, AC0ModPCircuit.depth.listMaxDepth]
      rw [listMaxDepth_map_var]
      rfl
    have hd_can_le : 1 + max (AC0ModPCircuit.depth.listMaxDepth allReps)
        (AC0ModPCircuit.depth.listMaxDepth ([] : List (AC0ModPFormula p n))) ≤ 1 :=
      Nat.le_of_eq hd_can
    have heq_can : AC0ModPSequent.mk
        [AC0ModPCircuit.modPGate r_tot (allReps.flatMap (List.replicate p) ++ [])]
        [AC0ModPCircuit.modPGate r_tot []] =
        AC0ModPSequent.mk [AC0ModPCircuit.modPGate r_tot (allReps.flatMap (List.replicate p))]
          [AC0ModPCircuit.modPGate r_tot []] := by
      rw [List.append_nil]
    let D_can := (substDerivSeq heq_can D_can0).weakenDepth hd_can_le
    have hd_empty_g : (AC0ModPCircuit.modPGate (p := p) (n := n) r_tot []).depth ≤ 1 := by
      dsimp only [AC0ModPCircuit.depth, AC0ModPCircuit.depth.listMaxDepth]
      omega
    have hd_g1_st : max 1 (AC0ModPSequent.mk []
        [.modPGate r_tot (allReps.flatMap (List.replicate p)), .modPGate r_tot []]).depth ≤ 1 :=
      Nat.max_le.mpr ⟨Nat.le_refl 1, seq_depth_le_of_mem (fun _ hx => by cases hx)
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz1
          · exact hd_reps_g
          · rw [List.mem_singleton.mp hz1]
            exact hd_empty_g)⟩
    let D_g1_st := (D_g1.structDeriv []
        [.modPGate r_tot (allReps.flatMap (List.replicate p)), .modPGate r_tot []]
        (fun _ hx => by cases hx)
        (fun _ hy => by
          rw [List.mem_singleton.mp hy]
          exact List.mem_cons_self ..)).weakenDepth hd_g1_st
    have hd_c2 : max (max 1 1) (AC0ModPSequent.mk [] [.modPGate r_tot []]).depth ≤ 1 :=
      Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl 1, Nat.le_refl 1⟩,
        seq_depth_le_of_mem (fun _ hx => by cases hx)
          (fun z hz => by
            rw [List.mem_singleton.mp hz]
            exact hd_empty_g)⟩
    let D_g2 := (D_g1_st.cutDeriv D_can).weakenDepth hd_c2
    have hval_empty : AC0ModPFregeStep.isValid hp cnf [] (.modPEmptyFalse (p := p) (n := n) r_tot) = true := by
      dsimp only [AC0ModPFregeStep.isValid]
      rw [decide_eq_true_eq]
      exact fun h => hne (Fin.ext h)
    let D_emp0 : AC0ModPFregeDerivation p hp cnf
        (AC0ModPFregeStep.sequent hp (.modPEmptyFalse (p := p) (n := n) r_tot)).depth
        ⟨[.modPGate r_tot []], []⟩ :=
      AC0ModPFregeDerivation.ofStep hp cnf (.modPEmptyFalse r_tot) hval_empty
    have hd_emp : (AC0ModPFregeStep.sequent hp (.modPEmptyFalse (p := p) (n := n) r_tot)).depth ≤ 1 := by
      dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth,
        AC0ModPCircuit.depth]
      omega
    have hd_fin : max (max 1 1) (AC0ModPSequent.mk (p := p) (n := n) [] []).depth ≤ 1 :=
      Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl 1, Nat.le_refl 1⟩, by
        dsimp only [AC0ModPSequent.depth, AC0ModPCircuit.depth.listMaxDepth]
        omega⟩
    let D_fin := (D_g2.cutDeriv (D_emp0.weakenDepth hd_emp)).weakenDepth hd_fin
    refine ⟨D_fin, ?_⟩
    have hw_fin := AC0ModPFregeDerivation.weakenDepth_symbolSize
      (D_g2.cutDeriv (D_emp0.weakenDepth hd_emp)) hd_fin
    have hcut_fin := D_g2.cutDeriv_symbolSize (D_emp0.weakenDepth hd_emp)
    have hw_emp := AC0ModPFregeDerivation.weakenDepth_symbolSize D_emp0 hd_emp
    have hsz_emp : D_emp0.symbolSize = 3 := by
      calc D_emp0.symbolSize
          = (AC0ModPFregeStep.sequent hp (.modPEmptyFalse (p := p) (n := n) r_tot)).size + 1 :=
            AC0ModPFregeDerivation.ofStep_symbolSize hp cnf (.modPEmptyFalse r_tot) hval_empty
        _ = 3 := by
            simp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
              AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
    have hw_c2 := AC0ModPFregeDerivation.weakenDepth_symbolSize (D_g1_st.cutDeriv D_can) hd_c2
    have hcut_c2 := D_g1_st.cutDeriv_symbolSize D_can
    have hw_g1_st := AC0ModPFregeDerivation.weakenDepth_symbolSize
      (D_g1.structDeriv []
        [.modPGate r_tot (allReps.flatMap (List.replicate p)), .modPGate r_tot []]
        (fun _ hx => by cases hx)
        (fun _ hy => by
          rw [List.mem_singleton.mp hy]
          exact List.mem_cons_self ..)) hd_g1_st
    have hst_g1_st := D_g1.structDeriv_symbolSize []
      [.modPGate r_tot (allReps.flatMap (List.replicate p)), .modPGate r_tot []]
      (fun _ hx => by cases hx)
      (fun _ hy => by
        rw [List.mem_singleton.mp hy]
        exact List.mem_cons_self ..)
    have hw_can := AC0ModPFregeDerivation.weakenDepth_symbolSize
      (substDerivSeq heq_can D_can0) hd_can_le
    have hsub_can := substDerivSeq_symbolSize heq_can D_can0
    have hw_c1 := AC0ModPFregeDerivation.weakenDepth_symbolSize (D_g0_st.cutDeriv D_perm) hd_c1
    have hcut_c1 := D_g0_st.cutDeriv_symbolSize D_perm
    have hw_g0_st := AC0ModPFregeDerivation.weakenDepth_symbolSize
      (D_g0.structDeriv []
        [.modPGate r_tot allInc, .modPGate r_tot (allReps.flatMap (List.replicate p))]
        (fun _ hx => by cases hx)
        (fun _ hy => by
          rw [List.mem_singleton.mp hy]
          exact List.mem_cons_self ..)) hd_g0_st
    have hst_g0_st := D_g0.structDeriv_symbolSize []
      [.modPGate r_tot allInc, .modPGate r_tot (allReps.flatMap (List.replicate p))]
      (fun _ hx => by cases hx)
      (fun _ hy => by
        rw [List.mem_singleton.mp hy]
        exact List.mem_cons_self ..)
    have hw_perm := AC0ModPFregeDerivation.weakenDepth_symbolSize D_perm0 hd_perm_le
    have hsub_sum1 := substDerivSeq_symbolSize
      (congrArg (fun l => AC0ModPSequent.mk l [.modPGate r_tot allInc]) hhs_eq)
      ((substDerivSeq heq_sum D_sum0).weakenDepth hd_sum_le)
    have hw_sum := AC0ModPFregeDerivation.weakenDepth_symbolSize
      (substDerivSeq heq_sum D_sum0) hd_sum_le
    have hsub_sum := substDerivSeq_symbolSize heq_sum D_sum0
    let L := (pairs.flatMap Prod.snd).length
    let K := xs.length
    let R := reps.length
    let W := p * R + L + K + p + 12
    have hL_eq : L = p * R := by
      dsimp only [L, R]
      have hpe := hperm.length_eq
      rw [length_flatMap_replicate] at hpe
      exact hpe
    have hW1 : 1 ≤ W := by omega
    have hW_p : p ≤ W := by omega
    have hK_le_W : K ≤ W := by omega
    have hR_le_pR : R ≤ p * R := Nat.le_mul_of_pos_left R hp
    have hR_le_W : R + 1 ≤ W := by omega
    have h1_le_p : 1 ≤ p := hp
    have hp_le_p3 : p ≤ p ^ 3 := by
      calc p = p * 1 := (Nat.mul_one p).symm
        _ ≤ p * p := Nat.mul_le_mul_left p hp
        _ = p * p * 1 := (Nat.mul_one _).symm
        _ ≤ p * p * p := Nat.mul_le_mul_left _ hp
        _ = p ^ 3 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    have hp2_le_p3 : p * p ≤ p ^ 3 := by
      calc p * p = p * p * 1 := (Nat.mul_one _).symm
        _ ≤ p * p * p := Nat.mul_le_mul_left _ hp
        _ = p ^ 3 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    have hW2_le_W4 : W * W ≤ W ^ 4 := by
      have h1 : 1 ≤ W * W := Nat.mul_pos hW1 hW1
      calc W * W = W * W * 1 := (Nat.mul_one _).symm
        _ ≤ W * W * (W * W) := Nat.mul_le_mul_left _ h1
        _ = W ^ 4 := by
            simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
            ac_rfl
    have hW3_le_W4 : W * W * W ≤ W ^ 4 := by
      calc W * W * W = W * W * W * 1 := (Nat.mul_one _).symm
        _ ≤ W * W * W * W := Nat.mul_le_mul_left _ hW1
        _ = W ^ 4 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    have h_allReps_sz : AC0ModPCircuit.size.listSumSize allReps = R := listSumSize_var_map reps
    have h_flatReps_sz : AC0ModPCircuit.size.listSumSize (allReps.flatMap (List.replicate p)) = p * R := by
      rw [← flatMap_replicate_map]
      rw [listSumSize_var_map, length_flatMap_replicate]
    have h_allInc_sz : AC0ModPCircuit.size.listSumSize allInc = L := listSumSize_var_map (pairs.flatMap Prod.snd)
    have h_hs_sz : AC0ModPCircuit.size.listSumSize (xs.map fGate) = L + K := by
      have hplen : pairs.length = K := by
        dsimp only [pairs, K]
        exact List.length_map ..
      rw [← hhs_eq]
      dsimp only [hs, varPairs]
      rw [List.map_map]
      dsimp only [Function.comp_def]
      rw [listSumSize_modPGate_varPairs pairs]
      dsimp only [pairs, L]
      rw [hplen]
    have h_vp_len : varPairs.length = K := by
      dsimp only [varPairs, pairs, K]
      rw [List.length_map, List.length_map]
    have h_vp_fl_len : (varPairs.map Prod.snd).flatten.length = L := by
      rw [hfl_eq]
      dsimp only [allInc, L]
      exact List.length_map ..
    have h_vp_fl_sz : AC0ModPCircuit.size.listSumSize (varPairs.map Prod.snd).flatten = L := by
      rw [hfl_eq]
      exact h_allInc_sz
    have h_sum_bd : D_sum1.symbolSize ≤ 200 * p ^ 3 * W ^ 4 := by
      dsimp only [D_sum1]
      rw [hsub_sum1, hw_sum, hsub_sum]
      rw [h_vp_fl_len, h_vp_len, h_vp_fl_sz] at hD_sum0
      have ha : L + K + 1 ≤ W := by omega
      have hb : L + K + 8 ≤ W := by omega
      have hm1 : 200 * p * p * (L + K + 1) * (L + K + 8) ≤ 200 * p ^ 3 * (W * W) := by
        calc 200 * p * p * (L + K + 1) * (L + K + 8)
            = 200 * (p * p) * ((L + K + 1) * (L + K + 8)) := by ac_rfl
          _ ≤ 200 * p ^ 3 * (W * W) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 200 hp2_le_p3) (Nat.mul_le_mul ha hb)
      exact Nat.le_trans hD_sum0 (Nat.le_trans hm1 (Nat.mul_le_mul_left (200 * p ^ 3) hW2_le_W4))
    have h_perm_bd : D_perm.symbolSize ≤ 902 * p ^ 3 * W ^ 4 := by
      dsimp only [D_perm]
      rw [hw_perm]
      have hlen_fr : (allReps.flatMap (List.replicate p)).length = p * R := by
        dsimp only [allReps, R]
        rw [← flatMap_replicate_map, List.length_map, length_flatMap_replicate]
      rw [hlen_fr, h_flatReps_sz] at hD_perm0
      have ha : p * R + 1 ≤ W := by omega
      have hb : p * R + 8 ≤ W := by omega
      have hc : p * R * 2 + 12 ≤ 2 * W := by omega
      have hm1 : 900 * p * (p * R + 1) * (p * R + 1) * (p * R + 8) ≤ 900 * p ^ 3 * W ^ 4 := by
        have hfact1 : 900 * p * (p * R + 1) * (p * R + 1) * (p * R + 8) =
            (900 * p) * ((p * R + 1) * (p * R + 1) * (p * R + 8)) := by ac_rfl
        have hfact2 : 900 * p ^ 3 * W ^ 4 = (900 * p ^ 3) * (W ^ 4) := rfl
        have hmul_w : (p * R + 1) * (p * R + 1) * (p * R + 8) ≤ W ^ 4 :=
          Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul ha ha) hb) hW3_le_W4
        rw [hfact1, hfact2]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left 900 hp_le_p3) hmul_w
      have hm2 : p * R * 2 + 12 ≤ 2 * p ^ 3 * W ^ 4 := by
        have hp3_ge : 1 ≤ p ^ 3 := Nat.le_trans h1_le_p hp_le_p3
        have hw4_ge : W ≤ W ^ 4 := by
          calc W = 1 * W := (Nat.one_mul W).symm
            _ ≤ (W * W * W) * W := Nat.mul_le_mul_right W (Nat.mul_pos (Nat.mul_pos hW1 hW1) hW1)
            _ = W ^ 4 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        calc p * R * 2 + 12 ≤ 2 * W := hc
          _ = 2 * 1 * W := by ac_rfl
          _ ≤ 2 * p ^ 3 * W ^ 4 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp3_ge) hw4_ge
      calc (D_perm0.weakenDepth hd_perm_le).symbolSize
          ≤ 900 * p * (p * R + 1) * (p * R + 1) * (p * R + 8) + (p * R * 2 + 12) := hD_perm0
        _ ≤ 900 * p ^ 3 * W ^ 4 + 2 * p ^ 3 * W ^ 4 := Nat.add_le_add hm1 hm2
        _ = 902 * p ^ 3 * W ^ 4 := by
            rw [Nat.mul_assoc 900, Nat.mul_assoc 2, Nat.mul_assoc 902, ← Nat.add_mul]
    have h_can_bd : D_can.symbolSize ≤ 2600 * p ^ 3 * W ^ 4 := by
      dsimp only [D_can]
      rw [hw_can, hsub_can]
      have h_allReps_len : allReps.length = R := by
        dsimp only [allReps, R]
        exact List.length_map ..
      rw [h_allReps_len, h_allReps_sz] at hD_can0
      have hnil_len : ([] : List (AC0ModPFormula p n)).length = 0 := rfl
      have hnil_sz : AC0ModPCircuit.size.listSumSize ([] : List (AC0ModPFormula p n)) = 0 := rfl
      rw [hnil_len, hnil_sz] at hD_can0
      have ha : R + 1 ≤ W := hR_le_W
      have hb : p * R + 0 + p + 1 ≤ W := by omega
      have hc : p * R + 0 + 12 ≤ W := by omega
      have hm : 2600 * p * p * p * (R + 1) * (p * R + 0 + p + 1) * (p * R + 0 + p + 1) *
          (p * R + 0 + 12) ≤ 2600 * p ^ 3 * W ^ 4 := by
        have hp3_eq : 2600 * p * p * p * (R + 1) * (p * R + 0 + p + 1) * (p * R + 0 + p + 1) *
            (p * R + 0 + 12) = (2600 * p ^ 3) *
            ((R + 1) * (p * R + 0 + p + 1) * (p * R + 0 + p + 1) * (p * R + 0 + 12)) := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          ac_rfl
        have hw4_eq : 2600 * p ^ 3 * W ^ 4 = (2600 * p ^ 3) * (W * W * W * W) := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        rw [hp3_eq, hw4_eq]
        exact Nat.mul_le_mul_left (2600 * p ^ 3)
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hb) hc)
      exact Nat.le_trans hD_can0 hm
    have h_cut_oh : D_fin.symbolSize ≤ D_g0.symbolSize + D_perm.symbolSize + D_can.symbolSize + 20 * W := by
      have hsz0 : (AC0ModPSequent.mk (p := p) (n := n) []
          [.modPGate r_tot allInc, .modPGate r_tot (allReps.flatMap (List.replicate p))]).size ≤ 3 * W := by
        dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
        rw [h_allInc_sz, h_flatReps_sz]
        omega
      have hsz1 : (AC0ModPSequent.mk (p := p) (n := n) []
          [.modPGate r_tot (allReps.flatMap (List.replicate p))]).size ≤ W := by
        dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
        rw [h_flatReps_sz]
        omega
      have hsz1b : (AC0ModPSequent.mk (p := p) (n := n) []
          [.modPGate r_tot (allReps.flatMap (List.replicate p)), .modPGate r_tot []]).size ≤ 2 * W := by
        dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
        rw [h_flatReps_sz]
        omega
      have hsz2 : (AC0ModPSequent.mk (p := p) (n := n) [] [.modPGate r_tot []]).size ≤ W := by
        dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
        omega
      have hsz3 : (AC0ModPSequent.mk (p := p) (n := n) [] []).size ≤ W := by
        dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize]
        omega
      have h_g0st : D_g0_st.symbolSize ≤ D_g0.symbolSize + 3 * W := by
        dsimp only [D_g0_st]
        rw [hw_g0_st, hst_g0_st]
        omega
      have h_dg1 : D_g1.symbolSize ≤ D_g0_st.symbolSize + D_perm.symbolSize + W := by
        dsimp only [D_g1]
        rw [hw_c1]
        exact Nat.le_trans hcut_c1 (Nat.add_le_add_left hsz1 _)
      have h_g1st : D_g1_st.symbolSize ≤ D_g1.symbolSize + 2 * W := by
        dsimp only [D_g1_st]
        rw [hw_g1_st, hst_g1_st]
        omega
      have h_dg2 : D_g2.symbolSize ≤ D_g1_st.symbolSize + D_can.symbolSize + W := by
        dsimp only [D_g2]
        rw [hw_c2]
        exact Nat.le_trans hcut_c2 (Nat.add_le_add_left hsz2 _)
      have h_dfin : D_fin.symbolSize ≤ D_g2.symbolSize + 3 + W := by
        dsimp only [D_fin]
        rw [hw_fin]
        calc (D_g2.cutDeriv (D_emp0.weakenDepth hd_emp)).symbolSize
            ≤ D_g2.symbolSize + (D_emp0.weakenDepth hd_emp).symbolSize +
                (AC0ModPSequent.mk (p := p) (n := n) [] []).size := hcut_fin
          _ ≤ D_g2.symbolSize + 3 + W := by
              rw [hw_emp, hsz_emp]
              exact Nat.add_le_add_left hsz3 _
      omega
    have h_g0_oh : D_g0.symbolSize ≤ D_sum1.symbolSize + K * M_v + 8 * W ^ 2 := by
      rw [h_hs_sz] at hD_g0
      have h_rhs_sz : AC0ModPCircuit.size.listSumSize [.modPGate r_tot allInc] = L + 1 := by
        dsimp only [AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
        rw [h_allInc_sz]
        omega
      rw [h_rhs_sz] at hD_g0
      have h_mul : K * (M_v + 4 * (L + K + (L + 1) + 4)) ≤ K * M_v + 8 * W ^ 2 := by
        have h1 : 4 * (L + K + (L + 1) + 4) ≤ 8 * W := by omega
        calc K * (M_v + 4 * (L + K + (L + 1) + 4))
            = K * M_v + K * (4 * (L + K + (L + 1) + 4)) := Nat.mul_add ..
          _ ≤ K * M_v + W * (8 * W) := Nat.add_le_add_left (Nat.mul_le_mul hK_le_W h1) _
          _ = K * M_v + 8 * W ^ 2 := by
              rw [Nat.pow_two]
              ac_rfl
      have h_mul' : D_sum1.symbolSize + xs.length * (M_v + 4 * (L + K + L + 1 + 4)) ≤
          D_sum1.symbolSize + K * M_v + 8 * W ^ 2 := by
        dsimp only [K] at h_mul ⊢
        rw [Nat.add_assoc D_sum1.symbolSize]
        have h_eq : L + xs.length + (L + 1) + 4 = L + xs.length + L + 1 + 4 := by omega
        rw [← h_eq]
        exact Nat.add_le_add_left h_mul D_sum1.symbolSize
      exact Nat.le_trans hD_g0 h_mul'
    have h_tail_bd : 8 * W ^ 2 + 20 * W ≤ 2000 * p ^ 3 * W ^ 4 := by
      have hp3_ge : 1 ≤ p ^ 3 := Nat.le_trans h1_le_p hp_le_p3
      have h_w_le : W ≤ W ^ 4 := by
        calc W = 1 * W := (Nat.one_mul W).symm
          _ ≤ (W * W * W) * W := Nat.mul_le_mul_right W (Nat.mul_pos (Nat.mul_pos hW1 hW1) hW1)
          _ = W ^ 4 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      have h_w2_le : W ^ 2 ≤ W ^ 4 := by
        rw [Nat.pow_two]
        exact hW2_le_W4
      have h24 : 8 * W ^ 2 + 20 * W ≤ 28 * W ^ 4 := by omega
      calc 8 * W ^ 2 + 20 * W ≤ 28 * W ^ 4 := h24
        _ ≤ 2000 * (1 * W ^ 4) := by omega
        _ ≤ 2000 * (p ^ 3 * W ^ 4) := Nat.mul_le_mul_left 2000 (Nat.mul_le_mul_right _ hp3_ge)
        _ = 2000 * p ^ 3 * W ^ 4 := by ac_rfl
    have h_all_sum : 200 * p ^ 3 * W ^ 4 + 902 * p ^ 3 * W ^ 4 + 2600 * p ^ 3 * W ^ 4 +
        2000 * p ^ 3 * W ^ 4 ≤ 6000 * p ^ 3 * W ^ 4 := by
      have hfact : 200 * p ^ 3 * W ^ 4 + 902 * p ^ 3 * W ^ 4 + 2600 * p ^ 3 * W ^ 4 +
          2000 * p ^ 3 * W ^ 4 = (200 + 902 + 2600 + 2000) * (p ^ 3 * W ^ 4) := by
        simp only [Nat.add_mul]
        ac_rfl
      rw [hfact]
      have hc : (200 + 902 + 2600 + 2000 : Nat) ≤ 6000 := by decide
      calc (200 + 902 + 2600 + 2000) * (p ^ 3 * W ^ 4)
          ≤ 6000 * (p ^ 3 * W ^ 4) := Nat.mul_le_mul_right _ hc
        _ = 6000 * p ^ 3 * W ^ 4 := by ac_rfl
    have h_step1 : D_fin.symbolSize ≤ D_sum1.symbolSize + K * M_v + 8 * W ^ 2 +
        902 * p ^ 3 * W ^ 4 + 2600 * p ^ 3 * W ^ 4 + 20 * W :=
      Nat.le_trans h_cut_oh (Nat.add_le_add_right
        (Nat.add_le_add (Nat.add_le_add h_g0_oh h_perm_bd) h_can_bd) _)
    have h_step2 : D_fin.symbolSize ≤ K * M_v +
        (200 * p ^ 3 * W ^ 4 + 902 * p ^ 3 * W ^ 4 + 2600 * p ^ 3 * W ^ 4 + (8 * W ^ 2 + 20 * W)) := by
      calc D_fin.symbolSize
          ≤ D_sum1.symbolSize + K * M_v + 8 * W ^ 2 + 902 * p ^ 3 * W ^ 4 +
              2600 * p ^ 3 * W ^ 4 + 20 * W := h_step1
        _ ≤ 200 * p ^ 3 * W ^ 4 + K * M_v + 8 * W ^ 2 + 902 * p ^ 3 * W ^ 4 +
              2600 * p ^ 3 * W ^ 4 + 20 * W := by
            exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
              (Nat.add_le_add_right (Nat.add_le_add_right h_sum_bd _) _) _) _) _
        _ = K * M_v + (200 * p ^ 3 * W ^ 4 + 902 * p ^ 3 * W ^ 4 + 2600 * p ^ 3 * W ^ 4 +
              (8 * W ^ 2 + 20 * W)) := by ac_rfl
    exact Nat.le_trans h_step2 (Nat.add_le_add_left
      (Nat.le_trans (Nat.add_le_add_left h_tail_bd _) h_all_sum) _)

/-- Bounded-degree modular hypergraph for `MOD_p` Tseitin contradictions. -/
structure ModPHypergraph where
  -- Number of vertices.
  numV : Nat
  -- Number of edges (Boolean variables).
  numE : Nat
  -- List of incident edges at each vertex.
  inc : Fin numV → List (Fin numE)

/-- `MOD_p` Tseitin CNF over hypergraph `H` and vertex charge `charge`. -/
def modPTseitinCNF {p : Nat} (hp : 0 < p) (H : ModPHypergraph) (charge : Fin H.numV → Fin p) :
    CNF H.numE :=
  (List.finRange H.numV).flatMap fun v => modPVertexClauses hp (H.inc v) (charge v)

/-- Every clause of `modPVertexClauses hp (H.inc v) (charge v)` lies in `modPTseitinCNF hp H charge`. -/
theorem modPVertexClauses_mem_modPTseitinCNF {p : Nat} (hp : 0 < p) (H : ModPHypergraph)
    (charge : Fin H.numV → Fin p) (v : Fin H.numV) {c : Clause H.numE}
    (hc : c ∈ modPVertexClauses hp (H.inc v) (charge v)) :
    c ∈ modPTseitinCNF hp H charge := by
  dsimp only [modPTseitinCNF]
  rw [List.mem_flatMap]
  exact ⟨v, List.mem_finRange v, hc⟩

/-- Depth-`d` (`1 ≤ d`) polynomial `AC⁰[p]`-Frege refutation of any bounded-degree `modPTseitinCNF`
whose edges have uniform multiplicity `p` and total charge is nonzero mod `p`. -/
def ac0ModPFrege_poly_refutes_modPTseitin {p d Δ : Nat} (hp : 0 < p) (hd : 1 ≤ d)
    (H : ModPHypergraph) (charge : Fin H.numV → Fin p)
    (hdeg : ∀ v : Fin H.numV, (H.inc v).length ≤ Δ)
    (hperm : ((List.finRange H.numV).flatMap H.inc).Perm ((List.finRange H.numE).flatMap (List.replicate p)))
    (hne : finSumList hp ((List.finRange H.numV).map charge) ≠ ⟨0, hp⟩) :
    { π : AC0ModPFregeRefutation p hp (modPTseitinCNF hp H charge) d //
      π.symbolSize ≤ H.numV * (2 ^ (Δ + 1) * (32 * (Δ + 4) ^ 2)) +
        6000 * p ^ 3 * (p * H.numE + H.numV * Δ + H.numV + p + 12) ^ 4 } := by
  let cnf := modPTseitinCNF hp H charge
  let xs := List.finRange H.numV
  let g : Fin H.numV → Fin p × List (Fin H.numE) := fun v => (charge v, H.inc v)
  let reps := List.finRange H.numE
  let M_v := 2 ^ (Δ + 1) * (32 * (Δ + 4) ^ 2)
  let hds : ∀ v : Fin H.numV,
      { D : AC0ModPFregeDerivation p hp cnf 1 ⟨[], [.modPGate (g v).1 ((g v).2.map .var)]⟩ //
        D.symbolSize ≤ M_v } := fun v =>
    let ⟨D, hD⟩ := extractModPGateFromClauses hp cnf (H.inc v) (charge v)
      (fun c hc => modPVertexClauses_mem_modPTseitinCNF hp H charge v hc)
    ⟨D, by
      have hdv := hdeg v
      have hpow : 2 ^ ((H.inc v).length + 1) ≤ 2 ^ (Δ + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hdv)
      have hsq : ((H.inc v).length + 4) ^ 2 ≤ (Δ + 4) ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two]
        exact Nat.mul_le_mul (by omega) (by omega)
      exact Nat.le_trans hD (Nat.mul_le_mul hpow (Nat.mul_le_mul_left 32 hsq))⟩
  have hperm' : ((xs.map g).flatMap Prod.snd).Perm (reps.flatMap (List.replicate p)) := by
    have hfe : (xs.map g).flatMap Prod.snd = (List.finRange H.numV).flatMap H.inc := by
      dsimp only [xs, g]
      rw [List.flatMap_map]
    rw [hfe]
    exact hperm
  have hne' : finSumList hp ((xs.map g).map Prod.fst) ≠ ⟨0, hp⟩ := by
    have hmp : (xs.map g).map Prod.fst = (List.finRange H.numV).map charge := by
      dsimp only [xs, g]
      rw [List.map_map]
      rfl
    rw [hmp]
    exact hne
  let ⟨π₀, hπ₀⟩ := refuteViaModPGateSum hp cnf xs g reps M_v hds hperm' hne'
  refine ⟨π₀.weakenDepth hd, ?_⟩
  rw [AC0ModPFregeDerivation.weakenDepth_symbolSize]
  have h_len_p : xs.length = H.numV := List.length_finRange
  have h_len_r : reps.length = H.numE := List.length_finRange
  have h_len_fl : ((xs.map g).flatMap Prod.snd).length ≤ H.numV * Δ := by
    have hfe : (xs.map g).flatMap Prod.snd = (List.finRange H.numV).flatMap H.inc := by
      dsimp only [xs, g]
      rw [List.flatMap_map]
    rw [hfe, List.length_flatMap]
    have hle : ∀ x ∈ (List.finRange H.numV).map (fun v => (H.inc v).length), x ≤ Δ := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨v, _, rfl⟩ := hx
      exact hdeg v
    have hsum_le := List.sum_le_length_nsmul _ Δ hle
    rw [List.length_map, List.length_finRange] at hsum_le
    exact hsum_le
  have hW_le : p * reps.length + ((xs.map g).flatMap Prod.snd).length + xs.length + p + 12 ≤
      p * H.numE + H.numV * Δ + H.numV + p + 12 := by
    rw [h_len_p, h_len_r]
    omega
  have hW4 := Nat.pow_le_pow_left hW_le 4
  dsimp only [M_v] at hπ₀
  rw [h_len_p, h_len_r] at hπ₀
  have hq := Nat.mul_le_mul_left (6000 * p ^ 3) hW4
  have hbound : π₀.symbolSize ≤ H.numV * (2 ^ (Δ + 1) * (32 * (Δ + 4) ^ 2)) +
      6000 * p ^ 3 * (p * H.numE + H.numV * Δ + H.numV + p + 12) ^ 4 := by
    have hfl_bound : (List.flatMap Prod.snd (xs.map g)).length ≤ H.numV * Δ := h_len_fl
    have hpow_mono : (p * H.numE + (List.flatMap Prod.snd (xs.map g)).length + H.numV + p + 12) ^ 4 ≤
        (p * H.numE + H.numV * Δ + H.numV + p + 12) ^ 4 :=
      Nat.pow_le_pow_left (by omega) 4
    have hmul_mono := Nat.mul_le_mul_left (6000 * p ^ 3) hpow_mono
    omega
  exact hbound

private theorem list_count_flatMap {α β : Type} [DecidableEq β] (b : β)
    (f : α → List β) (xs : List α) :
    (xs.flatMap f).count b = (xs.map (fun x => (f x).count b)).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons, List.count_append, ih]

private theorem list_count_map_eq {α β : Type} [DecidableEq β] (b : β)
    (g : α → β) (xs : List α) :
    (xs.map g).count b = (xs.map (fun x => if g x = b then 1 else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.map_cons, List.count_cons, List.sum_cons, ih, beq_iff_eq]
      split_ifs with h
      · omega
      · omega

private theorem list_sum_map_comm {α β : Type} (F : α → β → Nat)
    (xs : List α) (ys : List β) :
    (xs.map (fun x => (ys.map (fun y => F x y)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => F x y)).sum)).sum := by
  induction xs with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      induction ys with
      | nil => rfl
      | cons _ ys' ih =>
          rw [List.map_cons, List.sum_cons]
          exact congrArg (0 + ·) ih
  | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      clear ih
      induction ys with
      | nil => simp only [List.map_nil, List.sum_nil, Nat.add_zero]
      | cons y ys' ih' =>
          simp only [List.map_cons, List.sum_cons] at ih' ⊢
          omega

private theorem fin_sum_map_add {α : Type} (f g : α → Nat) (xs : List α) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      omega

private theorem list_sum_finRange_ite_eq {n : Nat} (e : Fin n) (c : Nat) :
    ((List.finRange n).map (fun v => if v = e then c else 0)).sum = c := by
  have h1 : ∀ (xs : List (Fin n)), xs.Nodup →
      (xs.map (fun v => if v = e then c else 0)).sum = if e ∈ xs then c else 0 := by
    intro xs hnd
    induction xs with
    | nil => simp only [List.map_nil, List.sum_nil, List.not_mem_nil, ↓reduceIte]
    | cons x rest ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons, ih hnd.2, List.mem_cons]
        by_cases hx : x = e
        · subst hx
          simp only [↓reduceIte, hnd.1, or_false, Nat.add_zero]
        · have hne_x : ¬ (e = x) := fun h => hx h.symm
          by_cases he : e ∈ rest
          · simp only [hx, hne_x, he, false_or, ↓reduceIte, Nat.zero_add]
          · simp only [hx, hne_x, he, or_self, ↓reduceIte, Nat.zero_add]
  have hfin := h1 (List.finRange n) (List.nodup_finRange n)
  simp only [List.mem_finRange, ↓reduceIte] at hfin
  exact hfin

private theorem finSumList_all_zero {p : Nat} (hp : 0 < p) :
    ∀ xs : List (Fin p), (∀ x ∈ xs, x = ⟨0, hp⟩) → finSumList hp xs = ⟨0, hp⟩
  | [], _ => rfl
  | x :: rest, hx => by
      dsimp only [finSumList]
      rw [hx x (List.mem_cons_self ..), finSumList_all_zero hp rest (fun y hy => hx y (List.mem_cons_of_mem _ hy))]
      exact zero_add_fin hp ⟨0, hp⟩

private theorem finSumList_head_zero_only {p N : Nat} (hp : 0 < p) (m : Nat) (hN : N = m + 1)
    (r₀ : Fin p) :
    finSumList hp ((List.finRange N).map (fun v => if v.val = 0 then r₀ else ⟨0, hp⟩)) = r₀ := by
  subst hN
  rw [List.finRange_succ, List.map_cons]
  dsimp only [finSumList]
  have hhd : (if (0 : Fin (m + 1)).val = 0 then r₀ else ⟨0, hp⟩) = r₀ := rfl
  rw [hhd]
  have htail : finSumList hp
      ((List.map Fin.succ (List.finRange m)).map (fun v => if v.val = 0 then r₀ else ⟨0, hp⟩)) =
      ⟨0, hp⟩ := by
    apply finSumList_all_zero hp
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    rw [List.mem_map] at hv
    obtain ⟨u, _, rfl⟩ := hv
    have hnz : ¬ (Fin.succ u).val = 0 := by
      simp only [Fin.val_succ]
      omega
    simp only [hnz, ↓reduceIte]
  rw [htail]
  exact add_zero_fin hp r₀

private theorem cycle_inc_perm {p m : Nat} (_hp : 0 < p) :
    let N := p * m + 1
    let inc : Fin N → List (Fin N) :=
      fun v => (List.range p).map (fun k => ⟨(v.val + k) % N, Nat.mod_lt _ (Nat.succ_pos _)⟩)
    ((List.finRange N).flatMap inc).Perm ((List.finRange N).flatMap (List.replicate p)) := by
  intro N inc
  rw [List.perm_iff_count]
  intro e
  rw [list_count_flatMap, list_count_flatMap]
  have hrhs : ((List.finRange N).map (fun x => (List.replicate p x).count e)).sum = p := by
    have hmap : (List.finRange N).map (fun x => (List.replicate p x).count e) =
        (List.finRange N).map (fun x => if x = e then p else 0) := by
      congr 1
      funext x
      rw [List.count_replicate]
      by_cases h : x = e
      · simp only [h, beq_self_eq_true, ↓reduceIte]
      · simp only [h, beq_iff_eq, ↓reduceIte]
    rw [hmap]
    exact list_sum_finRange_ite_eq e p
  rw [hrhs]
  have hf_eq : (fun v => (inc v).count e) = (fun v => ((List.range p).map (fun k =>
      if (⟨(v.val + k) % N, Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin N) = e then 1 else 0)).sum) := by
    funext v
    exact list_count_map_eq e (fun k => (⟨(v.val + k) % N, Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin N))
      (List.range p)
  have hlhs1 : ((List.finRange N).map (fun v => (inc v).count e)).sum =
      ((List.finRange N).map (fun v => ((List.range p).map (fun k =>
        if (⟨(v.val + k) % N, Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin N) = e then 1 else 0)).sum)).sum :=
    congrArg List.sum (congrArg (fun fn => (List.finRange N).map fn) hf_eq)
  rw [hlhs1, list_sum_map_comm]
  have hinner : (List.range p).map (fun k => ((List.finRange N).map (fun v =>
      if (⟨(v.val + k) % N, Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin N) = e then 1 else 0)).sum) =
      (List.range p).map (fun _ => 1) := by
    congr 1
    funext k
    let v₀ : Fin N := ⟨(e.val + N - k % N) % N, Nat.mod_lt _ (Nat.succ_pos _)⟩
    have hpt : (List.finRange N).map (fun v =>
        if (⟨(v.val + k) % N, Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin N) = e then 1 else 0) =
        (List.finRange N).map (fun v => if v = v₀ then 1 else 0) := by
      congr 1
      funext v
      have hiff : (⟨(v.val + k) % N, Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin N) = e ↔ v = v₀ := by
        have hk : k % N < N := Nat.mod_lt k (Nat.succ_pos _)
        have he : e.val < N := e.isLt
        have hv : v.val < N := v.isLt
        constructor
        · intro h
          apply Fin.ext
          have hval : (v.val + k) % N = e.val := congrArg Fin.val h
          rw [Nat.add_mod] at hval
          rw [Nat.mod_eq_of_lt hv] at hval
          by_cases hsum : v.val + k % N < N
          · have h1 : (v.val + k % N) % N = v.val + k % N := Nat.mod_eq_of_lt hsum
            rw [h1] at hval
            have hsub : e.val + N - k % N = N + v.val := by omega
            dsimp only [v₀]
            rw [hsub, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hv]
          · have hsum_ge : N ≤ v.val + k % N := by omega
            have hsum_lt : v.val + k % N - N < N := by omega
            have h1 : (v.val + k % N) % N = v.val + k % N - N := by
              rw [Nat.mod_eq_sub_mod hsum_ge, Nat.mod_eq_of_lt hsum_lt]
            rw [h1] at hval
            have hsub : e.val + N - k % N = v.val := by omega
            dsimp only [v₀]
            rw [hsub, Nat.mod_eq_of_lt hv]
        · intro h
          subst h
          apply Fin.ext
          dsimp only [v₀]
          have h_mod_k : ∀ a : Nat, (a + k) % N = (a + k % N) % N := fun a => by
            rw [Nat.add_mod a k N, Nat.add_mod a (k % N) N, Nat.mod_mod]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h_mod_k]
          by_cases hke : k % N ≤ e.val
          · have h1 : e.val + N - k % N = (e.val - k % N) + N := by omega
            rw [h1, Nat.add_comm (e.val - k % N) N, Nat.add_assoc, Nat.add_mod_left]
            have h2 : e.val - k % N + k % N = e.val := by omega
            rw [h2, Nat.mod_eq_of_lt he]
          · have hlt : e.val + N - k % N < N := by omega
            have h2 : e.val + N - k % N + k % N = e.val + N := by omega
            rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt he]
      simp only [hiff]
    rw [hpt]
    exact list_sum_finRange_ite_eq v₀ 1
  rw [hinner]
  have hsum_ones : ((List.range p).map (fun _ => 1)).sum = p := by
    have hcon : ((List.range p).map (fun _ => 1)).sum = (List.range p).length := by
      clear hinner hlhs1 hrhs
      induction (List.range p) with
      | nil => rfl
      | cons _ _ ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
          omega
    rw [hcon, List.length_range]
  exact hsum_ones

/-- Explicit cyclic bounded-degree `MOD_p` hypergraph on `N = p * m + 1` vertices and edges. -/
def cyclicModPHypergraph (p m : Nat) (_hp : 0 < p) : ModPHypergraph where
  numV := p * m + 1
  numE := p * m + 1
  inc := fun v => (List.range p).map (fun k => ⟨(v.val + k) % (p * m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)

/-- Canonical odd-charge assignment for `cyclicModPHypergraph`. -/
def cyclicModPCharge (p m : Nat) (hp : 0 < p) : Fin (p * m + 1) → Fin p :=
  fun v => if v.val = 0 then ⟨1 % p, Nat.mod_lt 1 hp⟩ else ⟨0, hp⟩

/-- Explicit `O(p^4 * (p * m + 1)^4)` depth-`1` `AC⁰[p]`-Frege refutation of `cyclicModPHypergraph`. -/
def cyclicModPTseitin_ac0ModPFrege_poly_refutation {p m d : Nat} (hp : 2 ≤ p) (hd : 1 ≤ d) :
    { π : AC0ModPFregeRefutation (p := p) (by omega)
        (modPTseitinCNF (by omega) (cyclicModPHypergraph p m (by omega))
          (cyclicModPCharge p m (by omega))) d //
      π.symbolSize ≤ (p * m + 1) * (2 ^ (p + 1) * (32 * (p + 4) ^ 2)) +
        6000 * p ^ 3 * (p * (p * m + 1) + (p * m + 1) * p + (p * m + 1) + p + 12) ^ 4 } :=
  have hp0 : 0 < p := by omega
  have hdeg : ∀ v : Fin (p * m + 1), ((cyclicModPHypergraph p m hp0).inc v).length ≤ p := fun v => by
    dsimp only [cyclicModPHypergraph]
    rw [List.length_map, List.length_range]
  have hperm : ((List.finRange (p * m + 1)).flatMap (cyclicModPHypergraph p m hp0).inc).Perm
      ((List.finRange (p * m + 1)).flatMap (List.replicate p)) :=
    cycle_inc_perm hp0
  have hne : finSumList hp0 ((List.finRange (p * m + 1)).map (cyclicModPCharge p m hp0)) ≠ ⟨0, hp0⟩ := by
    have hmap : (List.finRange (p * m + 1)).map (cyclicModPCharge p m hp0) =
        (List.finRange (p * m + 1)).map
          (fun v => if v.val = 0 then ⟨1 % p, Nat.mod_lt 1 hp0⟩ else ⟨0, hp0⟩) := rfl
    rw [hmap, finSumList_head_zero_only hp0 (p * m) rfl ⟨1 % p, Nat.mod_lt 1 hp0⟩]
    intro h
    have hv : 1 % p = 0 := congrArg Fin.val h
    rw [Nat.mod_eq_of_lt hp] at hv
    omega
  ac0ModPFrege_poly_refutes_modPTseitin hp0 hd (cyclicModPHypergraph p m hp0)
    (cyclicModPCharge p m hp0) hdeg hperm hne

/-- Unsatisfiability of the cyclic `MOD_p` Tseitin CNF (`p ≥ 2`). -/
theorem cyclicModPTseitin_unsat {p m : Nat} (hp : 2 ≤ p) :
    (modPTseitinCNF (by omega : 0 < p) (cyclicModPHypergraph p m (by omega))
      (cyclicModPCharge p m (by omega))).Unsatisfiable :=
  ac0ModPFrege_refutation_sound (cyclicModPTseitin_ac0ModPFrege_poly_refutation hp (Nat.le_refl 1)).1

/-- General `Mod_p` partition instance over `numE` edge variables and `numV` vertex constraints,
encoding "at least one incident edge is true" plus pairwise mutual exclusion (avoiding any `2^Δ`
clause table even when degrees `Δ` are unbounded). -/
structure ModPPartitionSpec where
  -- Number of vertex / block constraints.
  numV : Nat
  -- Number of hyperedge variables.
  numE : Nat
  -- Incident hyperedges for each vertex.
  inc : Fin numV → List (Fin numE)

/-- Clauses enforcing "exactly one edge in `es` is true" via cover + pairwise 2-clauses. -/
def modPExactlyOneClauses {n : Nat} (es : List (Fin n)) : CNF n :=
  let cover : Clause n := es.map (fun e => ⟨e, true⟩)
  let pairs : CNF n :=
    (List.finRange es.length).flatMap fun i =>
      (List.finRange es.length).filterMap fun j =>
        if i.val < j.val then some [⟨es.get i, false⟩, ⟨es.get j, false⟩] else none
  cover :: pairs

/-- `Mod_p` partition CNF over a `ModPPartitionSpec`. -/
def modPPartitionCNF (S : ModPPartitionSpec) : CNF S.numE :=
  (List.finRange S.numV).flatMap fun v => modPExactlyOneClauses (S.inc v)

private theorem prevMod_one_mod {p : Nat} (hp : 0 < p) :
    prevMod hp ⟨1 % p, Nat.mod_lt 1 hp⟩ = ⟨0, hp⟩ := by
  apply Fin.ext
  exact ((mod_succ_eq_iff_mod_eq_prevMod hp ⟨1 % p, Nat.mod_lt 1 hp⟩ 0).mp rfl).symm

private def pairwiseExclDeriv {p n : Nat} (hp : 0 < p) (cnf : CNF n) (a b : Fin n)
    (h : [⟨a, false⟩, ⟨b, false⟩] ∈ cnf ∨ [⟨b, false⟩, ⟨a, false⟩] ∈ cnf) :
    { D : AC0ModPFregeDerivation p hp cnf 1 ⟨[.var a, .var b], []⟩ // D.symbolSize ≤ 150 } := by
  have hd_ex_d : max 1 (AC0ModPSequent.mk (p := p) (n := n) [.var a, .var b] []).depth ≤ 1 :=
    Nat.max_le.mpr ⟨Nat.le_refl 1, seq_depth_le_of_mem
      (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz1
        · dsimp only [AC0ModPCircuit.depth]
          omega
        · rw [List.mem_singleton.mp hz1]
          dsimp only [AC0ModPCircuit.depth]
          omega)
      (fun _ hz => by cases hz)⟩
  have hsz_le : (AC0ModPSequent.mk (p := p) (n := n) [.var a, .var b] []).size ≤ 3 := by
    dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
    omega
  by_cases hc : [⟨a, false⟩, ⟨b, false⟩] ∈ cnf
  · let ⟨D, hD⟩ := clauseExtractDeriv hp cnf 1 [⟨a, false⟩, ⟨b, false⟩] hc [.var a, .var b] []
      (fun l hl => by
        constructor
        · intro hs
          rcases List.mem_cons.mp hl with rfl | hl1
          · cases hs
          · rw [List.mem_singleton.mp hl1] at hs
            cases hs
        · intro _
          rcases List.mem_cons.mp hl with rfl | hl1
          · exact List.mem_cons_self ..
          · rw [List.mem_singleton.mp hl1]
            exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
      hd_ex_d
    exact ⟨D, by
      rw [List.length_cons, List.length_singleton] at hD
      omega⟩
  · have hc2 : [⟨b, false⟩, ⟨a, false⟩] ∈ cnf := Or.resolve_left h hc
    let ⟨D, hD⟩ := clauseExtractDeriv hp cnf 1 [⟨b, false⟩, ⟨a, false⟩] hc2 [.var a, .var b] []
      (fun l hl => by
        constructor
        · intro hs
          rcases List.mem_cons.mp hl with rfl | hl1
          · cases hs
          · rw [List.mem_singleton.mp hl1] at hs
            cases hs
        · intro _
          rcases List.mem_cons.mp hl with rfl | hl1
          · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          · rw [List.mem_singleton.mp hl1]
            exact List.mem_cons_self ..)
      hd_ex_d
    exact ⟨D, by
      rw [List.length_cons, List.length_singleton] at hD
      omega⟩

private def modPAllFalseFromPairwise {p n : Nat} (hp : 0 < p) (cnf : CNF n) (e_sel : Fin n) :
    ∀ (xs : List (Fin n)),
      (∀ e ∈ xs, [⟨e_sel, false⟩, ⟨e, false⟩] ∈ cnf ∨ [⟨e, false⟩, ⟨e_sel, false⟩] ∈ cnf) →
      { D : AC0ModPFregeDerivation p hp cnf 1
          ⟨[.var e_sel], [.modPGate ⟨0, hp⟩ (xs.map .var)]⟩ //
        D.symbolSize ≤ (xs.length + 1) * (50 * (xs.length + 6)) }
  | [], _ => by
      let d0 : AC0ModPFregeDerivation p hp cnf
          (AC0ModPFregeStep.sequent hp (.modPEmptyTrue (p := p) (n := n))).depth
          ⟨[], [.modPGate ⟨0, hp⟩ []]⟩ :=
        AC0ModPFregeDerivation.ofStep hp cnf (.modPEmptyTrue (p := p) (n := n)) rfl
      have hd_w : max (AC0ModPFregeStep.sequent hp (.modPEmptyTrue (p := p) (n := n))).depth
          (AC0ModPSequent.mk [.var e_sel] [.modPGate ⟨0, hp⟩ []]).depth ≤ 1 :=
        Nat.max_le.mpr ⟨by
          dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
            AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth]
          omega,
          seq_depth_le_of_mem
            (fun z hz => by
              rw [List.mem_singleton.mp hz]
              dsimp only [AC0ModPCircuit.depth]
              omega)
            (fun z hz => by
              rw [List.mem_singleton.mp hz]
              dsimp only [AC0ModPCircuit.depth, AC0ModPCircuit.depth.listMaxDepth]
              omega)⟩
      let D := (d0.structDeriv [.var e_sel] [.modPGate ⟨0, hp⟩ []]
        (fun _ hx => by cases hx) (fun _ hy => hy)).weakenDepth hd_w
      refine ⟨D, ?_⟩
      have hw := AC0ModPFregeDerivation.weakenDepth_symbolSize
        (d0.structDeriv [.var e_sel] [.modPGate ⟨0, hp⟩ []]
          (fun _ hx => by cases hx) (fun _ hy => hy)) hd_w
      have hst := d0.structDeriv_symbolSize [.var e_sel] [.modPGate ⟨0, hp⟩ []]
        (fun _ hx => by cases hx) (fun _ hy => hy)
      have hd0_sz : d0.symbolSize = 3 := by
        calc d0.symbolSize
            = (AC0ModPFregeStep.sequent hp (.modPEmptyTrue (p := p) (n := n))).size + 1 :=
              AC0ModPFregeDerivation.ofStep_symbolSize hp cnf (.modPEmptyTrue (p := p) (n := n)) rfl
          _ = 3 := by
              simp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
                AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
      dsimp only [D]
      rw [hw, hst, hd0_sz]
      dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size,
        List.length]
      omega
  | y :: rest, hy_ex => by
      let ⟨D_rec, hD_rec⟩ := modPAllFalseFromPairwise hp cnf e_sel rest
        (fun e he => hy_ex e (List.mem_cons_of_mem _ he))
      let ⟨D_ex0, hD_ex0⟩ := pairwiseExclDeriv hp cnf e_sel y (hy_ex y (List.mem_cons_self ..))
      let g0 := AC0ModPCircuit.modPGate (p := p) ⟨0, hp⟩ (rest.map .var)
      let g1 := AC0ModPCircuit.modPGate (p := p) ⟨0, hp⟩ ((y :: rest).map .var)
      let d_st : AC0ModPFregeDerivation p hp cnf
          (AC0ModPFregeStep.sequent hp (.modPStepFalseIn ⟨0, hp⟩ (.var y) (rest.map .var))).depth
          ⟨[g0], [.var y, g1]⟩ :=
        AC0ModPFregeDerivation.ofStep hp cnf (.modPStepFalseIn ⟨0, hp⟩ (.var y) (rest.map .var)) rfl
      have hg0_d : g0.depth ≤ 1 := by
        dsimp only [g0, AC0ModPCircuit.depth]
        rw [listMaxDepth_map_var]
      have hg1_d : g1.depth ≤ 1 := by
        dsimp only [g1, AC0ModPCircuit.depth]
        rw [listMaxDepth_map_var]
      have hd_r1 : max 1 (AC0ModPSequent.mk [.var e_sel] [g0, .var y, g1]).depth ≤ 1 :=
        Nat.max_le.mpr ⟨Nat.le_refl 1, seq_depth_le_of_mem
          (fun z hz => by
            rw [List.mem_singleton.mp hz]
            dsimp only [AC0ModPCircuit.depth]
            omega)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz1
            · exact hg0_d
            · rcases List.mem_cons.mp hz1 with rfl | hz2
              · dsimp only [AC0ModPCircuit.depth]
                omega
              · rw [List.mem_singleton.mp hz2]
                exact hg1_d)⟩
      have hd_st_d : (AC0ModPFregeStep.sequent hp
          (.modPStepFalseIn (p := p) ⟨0, hp⟩ (.var y) (rest.map .var))).depth ≤ 1 := by
        simp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
          AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth, listMaxDepth_map_var]
        omega
      have hd_s1 : max (AC0ModPFregeStep.sequent hp
          (.modPStepFalseIn (p := p) ⟨0, hp⟩ (.var y) (rest.map .var))).depth
          (AC0ModPSequent.mk [g0, .var e_sel] [.var y, g1]).depth ≤ 1 :=
        Nat.max_le.mpr ⟨hd_st_d, seq_depth_le_of_mem
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz1
            · exact hg0_d
            · rw [List.mem_singleton.mp hz1]
              dsimp only [AC0ModPCircuit.depth]
              omega)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz1
            · dsimp only [AC0ModPCircuit.depth]
              omega
            · rw [List.mem_singleton.mp hz1]
              exact hg1_d)⟩
      let D_r1 := (D_rec.structDeriv [.var e_sel] [g0, .var y, g1] (fun _ hx => hx)
        (fun _ hy => by
          rw [List.mem_singleton.mp hy]
          exact List.mem_cons_self ..)).weakenDepth hd_r1
      let D_s1 := (d_st.structDeriv [g0, .var e_sel] [.var y, g1]
        (fun _ hx => by
          rw [List.mem_singleton.mp hx]
          exact List.mem_cons_self ..)
        (fun _ hy => hy)).weakenDepth hd_s1
      have hd_c1 : max (max 1 1) (AC0ModPSequent.mk [.var e_sel] [.var y, g1]).depth ≤ 1 :=
        Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl 1, Nat.le_refl 1⟩,
          seq_depth_le_of_mem
            (fun z hz => by
              rw [List.mem_singleton.mp hz]
              dsimp only [AC0ModPCircuit.depth]
              omega)
            (fun z hz => by
              rcases List.mem_cons.mp hz with rfl | hz1
              · dsimp only [AC0ModPCircuit.depth]
                omega
              · rw [List.mem_singleton.mp hz1]
                exact hg1_d)⟩
      let D_c1 := (D_r1.cutDeriv D_s1).weakenDepth hd_c1
      have hd_ex_w : max 1 (AC0ModPSequent.mk [.var y, .var e_sel] [g1]).depth ≤ 1 :=
        Nat.max_le.mpr ⟨Nat.le_refl 1, seq_depth_le_of_mem
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz1
            · dsimp only [AC0ModPCircuit.depth]
              omega
            · rw [List.mem_singleton.mp hz1]
              dsimp only [AC0ModPCircuit.depth]
              omega)
          (fun z hz => by
            rw [List.mem_singleton.mp hz]
            exact hg1_d)⟩
      let D_ex1 := (D_ex0.structDeriv [.var y, .var e_sel] [g1]
        (fun _ hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          · rw [List.mem_singleton.mp hx1]
            exact List.mem_cons_self ..)
        (fun _ hy => by cases hy)).weakenDepth hd_ex_w
      have hd_fin : max (max 1 1) (AC0ModPSequent.mk [.var e_sel] [g1]).depth ≤ 1 :=
        Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl 1, Nat.le_refl 1⟩,
          seq_depth_le_of_mem
            (fun z hz => by
              rw [List.mem_singleton.mp hz]
              dsimp only [AC0ModPCircuit.depth]
              omega)
            (fun z hz => by
              rw [List.mem_singleton.mp hz]
              exact hg1_d)⟩
      let D_fin := (D_c1.cutDeriv D_ex1).weakenDepth hd_fin
      refine ⟨D_fin, ?_⟩
      have hw_fin := AC0ModPFregeDerivation.weakenDepth_symbolSize (D_c1.cutDeriv D_ex1) hd_fin
      have hcut_fin := D_c1.cutDeriv_symbolSize D_ex1
      have hw_c1 := AC0ModPFregeDerivation.weakenDepth_symbolSize (D_r1.cutDeriv D_s1) hd_c1
      have hcut_c1 := D_r1.cutDeriv_symbolSize D_s1
      have hw_r1 := AC0ModPFregeDerivation.weakenDepth_symbolSize
        (D_rec.structDeriv [.var e_sel] [g0, .var y, g1]
          (fun _ hx => hx)
          (fun _ hy => by
            rw [List.mem_singleton.mp hy]
            exact List.mem_cons_self ..)) hd_r1
      have hst_r1 := D_rec.structDeriv_symbolSize [.var e_sel] [g0, .var y, g1]
        (fun _ hx => hx)
        (fun _ hy => by
          rw [List.mem_singleton.mp hy]
          exact List.mem_cons_self ..)
      have hw_s1 := AC0ModPFregeDerivation.weakenDepth_symbolSize
        (d_st.structDeriv [g0, .var e_sel] [.var y, g1]
          (fun _ hx => by
            rw [List.mem_singleton.mp hx]
            exact List.mem_cons_self ..)
          (fun _ hy => hy)) hd_s1
      have hst_s1 := d_st.structDeriv_symbolSize [g0, .var e_sel] [.var y, g1]
        (fun _ hx => by
          rw [List.mem_singleton.mp hx]
          exact List.mem_cons_self ..)
        (fun _ hy => hy)
      have hd_st_sz : d_st.symbolSize = (AC0ModPSequent.mk [g0] [.var y, g1]).size + 1 := by
        calc d_st.symbolSize
            = (AC0ModPFregeStep.sequent hp (.modPStepFalseIn ⟨0, hp⟩ (.var y) (rest.map .var))).size + 1 :=
              AC0ModPFregeDerivation.ofStep_symbolSize hp cnf
                (.modPStepFalseIn ⟨0, hp⟩ (.var y) (rest.map .var)) rfl
          _ = (AC0ModPSequent.mk [g0] [.var y, g1]).size + 1 := rfl
      have hw_ex1 := AC0ModPFregeDerivation.weakenDepth_symbolSize
        (D_ex0.structDeriv [.var y, .var e_sel] [g1]
          (fun _ hx => by
            rcases List.mem_cons.mp hx with rfl | hx1
            · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
            · rw [List.mem_singleton.mp hx1]
              exact List.mem_cons_self ..)
          (fun _ hy => by cases hy)) hd_ex_w
      have hst_ex1 := D_ex0.structDeriv_symbolSize [.var y, .var e_sel] [g1]
        (fun _ hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
          · rw [List.mem_singleton.mp hx1]
            exact List.mem_cons_self ..)
        (fun _ hy => by cases hy)
      have hg0_sz : g0.size = rest.length + 1 := modPGate_vars_size ⟨0, hp⟩ rest
      have hg1_sz : g1.size = rest.length + 2 := by
        dsimp only [g1]
        rw [modPGate_vars_size ⟨0, hp⟩ (y :: rest), List.length_cons]
      have hsz_ex1 : (AC0ModPSequent.mk [.var y, .var e_sel] [g1]).size ≤ 2 * rest.length + 12 := by
        simp only [AC0ModPSequent.size, listSumSize_cons_pw, listSumSize_nil_pw, var_size_pw, hg1_sz]
        omega
      have h_ex1 : D_ex1.symbolSize ≤ 150 + 2 * rest.length + 12 := by
        dsimp only [D_ex1]
        rw [hw_ex1, hst_ex1]
        exact Nat.le_trans (Nat.add_le_add hD_ex0 hsz_ex1) (by omega)
      have hsz_r1 : (AC0ModPSequent.mk [.var e_sel] [g0, .var y, g1]).size ≤ 2 * rest.length + 7 := by
        simp only [AC0ModPSequent.size, listSumSize_cons_pw, listSumSize_nil_pw, var_size_pw,
          hg0_sz, hg1_sz]
        omega
      have h_r1 : D_r1.symbolSize ≤ D_rec.symbolSize + (2 * rest.length + 7) := by
        dsimp only [D_r1]
        rw [hw_r1, hst_r1]
        exact Nat.add_le_add_left hsz_r1 _
      have hsz_st0 : (AC0ModPSequent.mk [g0] [.var y, g1]).size ≤ 2 * rest.length + 6 := by
        simp only [AC0ModPSequent.size, listSumSize_cons_pw, listSumSize_nil_pw, var_size_pw,
          hg0_sz, hg1_sz]
        omega
      have hsz_s1 : (AC0ModPSequent.mk [g0, .var e_sel] [.var y, g1]).size ≤ 2 * rest.length + 7 := by
        simp only [AC0ModPSequent.size, listSumSize_cons_pw, listSumSize_nil_pw, var_size_pw,
          hg0_sz, hg1_sz]
        omega
      have h_s1 : D_s1.symbolSize ≤ (2 * rest.length + 7) + (2 * rest.length + 7) := by
        dsimp only [D_s1]
        rw [hw_s1, hst_s1, hd_st_sz]
        exact Nat.add_le_add (Nat.add_le_add_right hsz_st0 1) hsz_s1
      have hsz_c1 : (AC0ModPSequent.mk [.var e_sel] [.var y, g1]).size ≤ rest.length + 6 := by
        simp only [AC0ModPSequent.size, listSumSize_cons_pw, listSumSize_nil_pw, var_size_pw, hg1_sz]
        omega
      have h_c1 : D_c1.symbolSize ≤ D_r1.symbolSize + D_s1.symbolSize + (rest.length + 6) := by
        dsimp only [D_c1]
        rw [hw_c1]
        exact Nat.le_trans hcut_c1 (Nat.add_le_add_left hsz_c1 _)
      have hsz_fin : (AC0ModPSequent.mk [.var e_sel] [g1]).size ≤ rest.length + 5 := by
        simp only [AC0ModPSequent.size, listSumSize_cons_pw, listSumSize_nil_pw, var_size_pw, hg1_sz]
        omega
      have hstep_bd : D_fin.symbolSize ≤ D_rec.symbolSize + 50 * (rest.length + 6) := by
        have h_pre : D_fin.symbolSize ≤ D_c1.symbolSize + D_ex1.symbolSize + (rest.length + 5) := by
          dsimp only [D_fin]
          rw [hw_fin]
          exact Nat.le_trans hcut_fin (Nat.add_le_add_left hsz_fin _)
        have h_c1' : D_c1.symbolSize ≤ D_rec.symbolSize + (7 * rest.length + 27) :=
          Nat.le_trans h_c1 (Nat.le_trans
            (Nat.add_le_add_right (Nat.add_le_add h_r1 h_s1) _) (by omega))
        calc D_fin.symbolSize
            ≤ D_c1.symbolSize + D_ex1.symbolSize + (rest.length + 5) := h_pre
          _ ≤ (D_rec.symbolSize + (7 * rest.length + 27)) +
                (150 + 2 * rest.length + 12) + (rest.length + 5) :=
              Nat.add_le_add_right (Nat.add_le_add h_c1' h_ex1) _
          _ ≤ D_rec.symbolSize + 50 * (rest.length + 6) := by omega
      have hrec_le : (rest.length + 1) * (50 * (rest.length + 6)) ≤
          (rest.length + 1) * (50 * ((y :: rest).length + 6)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 50 (by
          rw [List.length_cons]
          omega))
      have hmul_s : ((y :: rest).length + 1) * (50 * ((y :: rest).length + 6)) =
          (rest.length + 1) * (50 * ((y :: rest).length + 6)) +
            50 * ((y :: rest).length + 6) := by
        rw [List.length_cons, Nat.succ_mul]
      have htail_le : 50 * (rest.length + 6) ≤ 50 * ((y :: rest).length + 6) := by
        rw [List.length_cons]
        omega
      calc D_fin.symbolSize
          ≤ D_rec.symbolSize + 50 * (rest.length + 6) := hstep_bd
        _ ≤ (rest.length + 1) * (50 * (rest.length + 6)) + 50 * (rest.length + 6) :=
            Nat.add_le_add_right hD_rec _
        _ ≤ (rest.length + 1) * (50 * ((y :: rest).length + 6)) + 50 * ((y :: rest).length + 6) :=
            Nat.add_le_add hrec_le htail_le
        _ = ((y :: rest).length + 1) * (50 * ((y :: rest).length + 6)) := hmul_s.symm

private def modPOneSelDeriv {p n : Nat} (hp : 0 < p) (cnf : CNF n)
    (pref suf : List (Fin n)) (e_k : Fin n)
    (hpref : ∀ e ∈ pref, [⟨e_k, false⟩, ⟨e, false⟩] ∈ cnf ∨ [⟨e, false⟩, ⟨e_k, false⟩] ∈ cnf)
    (hsuf : ∀ e ∈ suf, [⟨e_k, false⟩, ⟨e, false⟩] ∈ cnf ∨ [⟨e, false⟩, ⟨e_k, false⟩] ∈ cnf) :
    { D : AC0ModPFregeDerivation p hp cnf 1
        ⟨[.var e_k], [.modPGate ⟨1 % p, Nat.mod_lt 1 hp⟩ ((pref ++ e_k :: suf).map .var)]⟩ //
      D.symbolSize ≤ 450 * p * p * (pref.length + suf.length + 12) ^ 2 } := by
  let r0 : Fin p := ⟨0, hp⟩
  let r1 : Fin p := ⟨1 % p, Nat.mod_lt 1 hp⟩
  let ⟨D_L, hD_L⟩ := modPAllFalseFromPairwise (p := p) hp cnf e_k pref hpref
  let ⟨D_R, hD_R⟩ := modPAllFalseFromPairwise (p := p) hp cnf e_k suf hsuf
  let gp := AC0ModPCircuit.modPGate (p := p) r0 (suf.map .var)
  let geR := AC0ModPCircuit.modPGate (p := p) r1 ((e_k :: suf).map .var)
  let gL := AC0ModPCircuit.modPGate (p := p) r0 (pref.map .var)
  let gFull := AC0ModPCircuit.modPGate (p := p) r1 ((pref ++ e_k :: suf).map .var)
  let d_step0 : AC0ModPFregeDerivation p hp cnf
      (AC0ModPFregeStep.sequent hp (.modPStepTrueIn r1 (.var e_k) (suf.map .var))).depth
      ⟨[.var e_k, AC0ModPCircuit.modPGate (prevMod hp r1) (suf.map .var)], [geR]⟩ :=
    AC0ModPFregeDerivation.ofStep hp cnf (.modPStepTrueIn r1 (.var e_k) (suf.map .var)) rfl
  let d_step := substDerivSeq (congrArg (fun q =>
    AC0ModPSequent.mk [.var e_k, AC0ModPCircuit.modPGate q (suf.map .var)] [geR])
    (prevMod_one_mod hp)) d_step0
  have hgp_d : gp.depth ≤ 1 := by
    dsimp only [gp, AC0ModPCircuit.depth]
    rw [listMaxDepth_map_var]
  have hgeR_d : geR.depth ≤ 1 := by
    dsimp only [geR, AC0ModPCircuit.depth]
    rw [listMaxDepth_map_var]
  have hgL_d : gL.depth ≤ 1 := by
    dsimp only [gL, AC0ModPCircuit.depth]
    rw [listMaxDepth_map_var]
  have hgFull_d : gFull.depth ≤ 1 := by
    dsimp only [gFull, AC0ModPCircuit.depth]
    rw [listMaxDepth_map_var]
  have hd_step0 : (AC0ModPFregeStep.sequent hp
      (.modPStepTrueIn (p := p) r1 (.var e_k) (suf.map .var))).depth ≤ 1 := by
    simp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
      AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth, listMaxDepth_map_var]
    omega
  have hd_r1 : max 1 (AC0ModPSequent.mk [.var e_k] [gp, geR]).depth ≤ 1 :=
    Nat.max_le.mpr ⟨Nat.le_refl 1, seq_depth_le_of_mem
      (fun z hz => by
        rw [List.mem_singleton.mp hz]
        dsimp only [AC0ModPCircuit.depth]
        omega)
      (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz1
        · exact hgp_d
        · rw [List.mem_singleton.mp hz1]
          exact hgeR_d)⟩
  have hd_s1 : max (AC0ModPFregeStep.sequent hp
      (.modPStepTrueIn (p := p) r1 (.var e_k) (suf.map .var))).depth
      (AC0ModPSequent.mk [gp, .var e_k] [geR]).depth ≤ 1 :=
    Nat.max_le.mpr ⟨hd_step0, seq_depth_le_of_mem
      (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz1
        · exact hgp_d
        · rw [List.mem_singleton.mp hz1]
          dsimp only [AC0ModPCircuit.depth]
          omega)
      (fun z hz => by
        rw [List.mem_singleton.mp hz]
        exact hgeR_d)⟩
  let D_R1 := (D_R.structDeriv [.var e_k] [gp, geR] (fun _ hx => hx)
    (fun _ hy => by
      rw [List.mem_singleton.mp hy]
      exact List.mem_cons_self ..)).weakenDepth hd_r1
  let D_S1 := (d_step.structDeriv [gp, .var e_k] [geR]
    (fun _ hx => by
      rcases List.mem_cons.mp hx with rfl | hx1
      · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      · rw [List.mem_singleton.mp hx1]
        exact List.mem_cons_self ..)
    (fun _ hy => hy)).weakenDepth hd_s1
  have hd_eR : max (max 1 1) (AC0ModPSequent.mk [.var e_k] [geR]).depth ≤ 1 :=
    Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl 1, Nat.le_refl 1⟩,
      seq_depth_le_of_mem
        (fun z hz => by
          rw [List.mem_singleton.mp hz]
          dsimp only [AC0ModPCircuit.depth]
          omega)
        (fun z hz => by
          rw [List.mem_singleton.mp hz]
          exact hgeR_d)⟩
  let D_eR := (D_R1.cutDeriv D_S1).weakenDepth hd_eR
  let ⟨D_m0, hD_m0⟩ := modPAppendMergeDeriv hp cnf r0 r1 (pref.map .var) ((e_k :: suf).map .var)
  have hd_m : 1 + max (AC0ModPCircuit.depth.listMaxDepth (pref.map (AC0ModPCircuit.var (p := p))))
      (AC0ModPCircuit.depth.listMaxDepth ((e_k :: suf).map (AC0ModPCircuit.var (p := p)))) = 1 := by
    rw [listMaxDepth_map_var, listMaxDepth_map_var]
    rfl
  have hd_m_le : 1 + max (AC0ModPCircuit.depth.listMaxDepth (pref.map (AC0ModPCircuit.var (p := p))))
      (AC0ModPCircuit.depth.listMaxDepth ((e_k :: suf).map (AC0ModPCircuit.var (p := p)))) ≤ 1 :=
    Nat.le_of_eq hd_m
  have hsum_r : r0 + r1 = r1 := zero_add_fin hp r1
  have happ_eq : pref.map (AC0ModPCircuit.var (p := p)) ++ (e_k :: suf).map .var =
      (pref ++ e_k :: suf).map .var := by
    rw [← List.map_append]
  have hg_m_eq : AC0ModPSequent.mk [gL, geR]
      [AC0ModPCircuit.modPGate (r0 + r1) (pref.map .var ++ (e_k :: suf).map .var)] =
      AC0ModPSequent.mk [gL, geR] [gFull] :=
    congrArg (fun q => AC0ModPSequent.mk [gL, geR] [q]) (by
      dsimp only [gFull]
      rw [hsum_r, happ_eq])
  let D_m1 := substDerivSeq hg_m_eq (D_m0.weakenDepth hd_m_le)
  have hd_L1 : max 1 (AC0ModPSequent.mk [geR, .var e_k] [gL, gFull]).depth ≤ 1 :=
    Nat.max_le.mpr ⟨Nat.le_refl 1, seq_depth_le_of_mem
      (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz1
        · exact hgeR_d
        · rw [List.mem_singleton.mp hz1]
          dsimp only [AC0ModPCircuit.depth]
          omega)
      (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz1
        · exact hgL_d
        · rw [List.mem_singleton.mp hz1]
          exact hgFull_d)⟩
  let D_L1 := (D_L.structDeriv [geR, .var e_k] [gL, gFull]
    (fun _ hx => by
      rw [List.mem_singleton.mp hx]
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (fun _ hy => by
      rw [List.mem_singleton.mp hy]
      exact List.mem_cons_self ..)).weakenDepth hd_L1
  have hd_m2 : max 1 (AC0ModPSequent.mk [gL, geR, .var e_k] [gFull]).depth ≤ 1 :=
    Nat.max_le.mpr ⟨Nat.le_refl 1, seq_depth_le_of_mem
      (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz1
        · exact hgL_d
        · rcases List.mem_cons.mp hz1 with rfl | hz2
          · exact hgeR_d
          · rw [List.mem_singleton.mp hz2]
            dsimp only [AC0ModPCircuit.depth]
            omega)
      (fun z hz => by
        rw [List.mem_singleton.mp hz]
        exact hgFull_d)⟩
  let D_m2 := (D_m1.structDeriv [gL, geR, .var e_k] [gFull]
    (fun _ hx => by
      rcases List.mem_cons.mp hx with rfl | hx1
      · exact List.mem_cons_self ..
      · rw [List.mem_singleton.mp hx1]
        exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (fun _ hy => hy)).weakenDepth hd_m2
  have hd_c_mid : max (max 1 1) (AC0ModPSequent.mk [geR, .var e_k] [gFull]).depth ≤ 1 :=
    Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl 1, Nat.le_refl 1⟩,
      seq_depth_le_of_mem
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz1
          · exact hgeR_d
          · rw [List.mem_singleton.mp hz1]
            dsimp only [AC0ModPCircuit.depth]
            omega)
        (fun z hz => by
          rw [List.mem_singleton.mp hz]
          exact hgFull_d)⟩
  let D_mid := (D_L1.cutDeriv D_m2).weakenDepth hd_c_mid
  have hd_eR2 : max 1 (AC0ModPSequent.mk [.var e_k] [geR, gFull]).depth ≤ 1 :=
    Nat.max_le.mpr ⟨Nat.le_refl 1, seq_depth_le_of_mem
      (fun z hz => by
        rw [List.mem_singleton.mp hz]
        dsimp only [AC0ModPCircuit.depth]
        omega)
      (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz1
        · exact hgeR_d
        · rw [List.mem_singleton.mp hz1]
          exact hgFull_d)⟩
  let D_eR2 := (D_eR.structDeriv [.var e_k] [geR, gFull] (fun _ hx => hx)
    (fun _ hy => by
      rw [List.mem_singleton.mp hy]
      exact List.mem_cons_self ..)).weakenDepth hd_eR2
  have hd_fin : max (max 1 1) (AC0ModPSequent.mk [.var e_k] [gFull]).depth ≤ 1 :=
    Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl 1, Nat.le_refl 1⟩,
      seq_depth_le_of_mem
        (fun z hz => by
          rw [List.mem_singleton.mp hz]
          dsimp only [AC0ModPCircuit.depth]
          omega)
        (fun z hz => by
          rw [List.mem_singleton.mp hz]
          exact hgFull_d)⟩
  let D_fin := (D_eR2.cutDeriv D_mid).weakenDepth hd_fin
  refine ⟨D_fin, ?_⟩
  let W := pref.length + suf.length + 12
  have hw_fin := AC0ModPFregeDerivation.weakenDepth_symbolSize (D_eR2.cutDeriv D_mid) hd_fin
  have hcut_fin := D_eR2.cutDeriv_symbolSize D_mid
  have hw_eR2 := AC0ModPFregeDerivation.weakenDepth_symbolSize
    (D_eR.structDeriv [.var e_k] [geR, gFull] (fun _ hx => hx)
      (fun _ hy => by
        rw [List.mem_singleton.mp hy]
        exact List.mem_cons_self ..)) hd_eR2
  have hst_eR2 := D_eR.structDeriv_symbolSize [.var e_k] [geR, gFull] (fun _ hx => hx)
    (fun _ hy => by
      rw [List.mem_singleton.mp hy]
      exact List.mem_cons_self ..)
  have hw_mid := AC0ModPFregeDerivation.weakenDepth_symbolSize (D_L1.cutDeriv D_m2) hd_c_mid
  have hcut_mid := D_L1.cutDeriv_symbolSize D_m2
  have hw_L1 := AC0ModPFregeDerivation.weakenDepth_symbolSize
    (D_L.structDeriv [geR, .var e_k] [gL, gFull]
      (fun _ hx => by
        rw [List.mem_singleton.mp hx]
        exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (fun _ hy => by
        rw [List.mem_singleton.mp hy]
        exact List.mem_cons_self ..)) hd_L1
  have hst_L1 := D_L.structDeriv_symbolSize [geR, .var e_k] [gL, gFull]
    (fun _ hx => by
      rw [List.mem_singleton.mp hx]
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (fun _ hy => by
      rw [List.mem_singleton.mp hy]
      exact List.mem_cons_self ..)
  have hw_m2 := AC0ModPFregeDerivation.weakenDepth_symbolSize
    (D_m1.structDeriv [gL, geR, .var e_k] [gFull]
      (fun _ hx => by
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact List.mem_cons_self ..
        · rw [List.mem_singleton.mp hx1]
          exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (fun _ hy => hy)) hd_m2
  have hst_m2 := D_m1.structDeriv_symbolSize [gL, geR, .var e_k] [gFull]
    (fun _ hx => by
      rcases List.mem_cons.mp hx with rfl | hx1
      · exact List.mem_cons_self ..
      · rw [List.mem_singleton.mp hx1]
        exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (fun _ hy => hy)
  have hsub_m1 := substDerivSeq_symbolSize hg_m_eq (D_m0.weakenDepth hd_m_le)
  have hw_m1 := AC0ModPFregeDerivation.weakenDepth_symbolSize D_m0 hd_m_le
  have hw_eR := AC0ModPFregeDerivation.weakenDepth_symbolSize (D_R1.cutDeriv D_S1) hd_eR
  have hcut_eR := D_R1.cutDeriv_symbolSize D_S1
  have hw_R1 := AC0ModPFregeDerivation.weakenDepth_symbolSize
    (D_R.structDeriv [.var e_k] [gp, geR] (fun _ hx => hx)
      (fun _ hy => by
        rw [List.mem_singleton.mp hy]
        exact List.mem_cons_self ..)) hd_r1
  have hst_R1 := D_R.structDeriv_symbolSize [.var e_k] [gp, geR] (fun _ hx => hx)
    (fun _ hy => by
      rw [List.mem_singleton.mp hy]
      exact List.mem_cons_self ..)
  have hw_S1 := AC0ModPFregeDerivation.weakenDepth_symbolSize
    (d_step.structDeriv [gp, .var e_k] [geR]
      (fun _ hx => by
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · rw [List.mem_singleton.mp hx1]
          exact List.mem_cons_self ..)
      (fun _ hy => hy)) hd_s1
  have hst_S1 := d_step.structDeriv_symbolSize [gp, .var e_k] [geR]
    (fun _ hx => by
      rcases List.mem_cons.mp hx with rfl | hx1
      · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      · rw [List.mem_singleton.mp hx1]
        exact List.mem_cons_self ..)
    (fun _ hy => hy)
  have hsub_step := substDerivSeq_symbolSize (congrArg (fun q =>
    AC0ModPSequent.mk [.var e_k, AC0ModPCircuit.modPGate q (suf.map .var)] [geR])
    (prevMod_one_mod hp)) d_step0
  have hsz_step0 : d_step0.symbolSize =
      (AC0ModPSequent.mk [.var e_k, AC0ModPCircuit.modPGate (prevMod hp r1) (suf.map .var)] [geR]).size + 1 := by
    calc d_step0.symbolSize
        = (AC0ModPFregeStep.sequent hp (.modPStepTrueIn r1 (.var e_k) (suf.map .var))).size + 1 :=
          AC0ModPFregeDerivation.ofStep_symbolSize hp cnf
            (.modPStepTrueIn r1 (.var e_k) (suf.map .var)) rfl
      _ = (AC0ModPSequent.mk [.var e_k, AC0ModPCircuit.modPGate (prevMod hp r1) (suf.map .var)] [geR]).size + 1 := rfl
  have hgp_sz : gp.size = suf.length + 1 := modPGate_vars_size r0 suf
  have hgpp_sz : (AC0ModPCircuit.modPGate (p := p) (prevMod hp r1) (suf.map .var)).size = suf.length + 1 :=
    modPGate_vars_size (prevMod hp r1) suf
  have hgeR_sz : geR.size = suf.length + 2 := by
    dsimp only [geR]
    rw [modPGate_vars_size r1 (e_k :: suf), List.length_cons]
  have hgL_sz : gL.size = pref.length + 1 := modPGate_vars_size r0 pref
  have hgFull_sz : gFull.size = pref.length + suf.length + 2 := by
    dsimp only [gFull]
    rw [modPGate_vars_size r1 (pref ++ e_k :: suf), List.length_append, List.length_cons]
    omega
  have hsz_st : (AC0ModPSequent.mk [.var e_k, AC0ModPCircuit.modPGate (prevMod hp r1) (suf.map .var)]
      [geR]).size ≤ 2 * suf.length + 6 := by
    simp only [AC0ModPSequent.size, listSumSize_cons_pw, listSumSize_nil_pw, var_size_pw,
      hgpp_sz, hgeR_sz]
    omega
  have hsz_S1 : (AC0ModPSequent.mk [gp, .var e_k] [geR]).size ≤ 2 * suf.length + 6 := by
    simp only [AC0ModPSequent.size, listSumSize_cons_pw, listSumSize_nil_pw, var_size_pw,
      hgp_sz, hgeR_sz]
    omega
  have h_S1 : D_S1.symbolSize ≤ 4 * suf.length + 13 := by
    dsimp only [D_S1]
    rw [hw_S1, hst_S1, hsub_step, hsz_step0]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right hsz_st 1) hsz_S1) (by omega)
  have hsz_R1 : (AC0ModPSequent.mk [.var e_k] [gp, geR]).size ≤ 2 * suf.length + 6 := by
    simp only [AC0ModPSequent.size, listSumSize_cons_pw, listSumSize_nil_pw, var_size_pw,
      hgp_sz, hgeR_sz]
    omega
  have h_R1 : D_R1.symbolSize ≤ D_R.symbolSize + 2 * suf.length + 6 := by
    dsimp only [D_R1]
    rw [hw_R1, hst_R1]
    exact Nat.le_trans (Nat.add_le_add_left hsz_R1 _) (by omega)
  have hsz_eR : (AC0ModPSequent.mk [.var e_k] [geR]).size ≤ suf.length + 5 := by
    simp only [AC0ModPSequent.size, listSumSize_cons_pw, listSumSize_nil_pw, var_size_pw, hgeR_sz]
    omega
  have h_eR : D_eR.symbolSize ≤ D_R.symbolSize + 7 * suf.length + 24 := by
    have h1 : D_eR.symbolSize ≤ D_R1.symbolSize + D_S1.symbolSize + (suf.length + 5) := by
      dsimp only [D_eR]
      rw [hw_eR]
      exact Nat.le_trans hcut_eR (Nat.add_le_add_left hsz_eR _)
    clear hcut_eR hst_R1 hst_S1 hsub_step hsz_step0 hw_eR hw_R1 hw_S1
    omega
  have hsz_eR2 : (AC0ModPSequent.mk [.var e_k] [geR, gFull]).size ≤ pref.length + 2 * suf.length + 7 := by
    simp only [AC0ModPSequent.size, listSumSize_cons_pw, listSumSize_nil_pw, var_size_pw,
      hgeR_sz, hgFull_sz]
    omega
  have h_eR2 : D_eR2.symbolSize ≤ D_eR.symbolSize + pref.length + 2 * suf.length + 7 := by
    dsimp only [D_eR2]
    rw [hw_eR2, hst_eR2]
    exact Nat.le_trans (Nat.add_le_add_left hsz_eR2 _) (by omega)
  have hsz_L1 : (AC0ModPSequent.mk [geR, .var e_k] [gL, gFull]).size ≤
      2 * pref.length + 2 * suf.length + 8 := by
    simp only [AC0ModPSequent.size, listSumSize_cons_pw, listSumSize_nil_pw, var_size_pw,
      hgeR_sz, hgL_sz, hgFull_sz]
    omega
  have h_L1 : D_L1.symbolSize ≤ D_L.symbolSize + 2 * pref.length + 2 * suf.length + 8 := by
    dsimp only [D_L1]
    rw [hw_L1, hst_L1]
    exact Nat.le_trans (Nat.add_le_add_left hsz_L1 _) (by omega)
  have h_m1 : D_m1.symbolSize = D_m0.symbolSize := by
    dsimp only [D_m1]
    rw [hsub_m1, hw_m1]
  have hsz_m2 : (AC0ModPSequent.mk [gL, geR, .var e_k] [gFull]).size ≤
      2 * pref.length + 2 * suf.length + 8 := by
    simp only [AC0ModPSequent.size, listSumSize_cons_pw, listSumSize_nil_pw, var_size_pw,
      hgL_sz, hgeR_sz, hgFull_sz]
    omega
  have h_m2 : D_m2.symbolSize ≤ D_m0.symbolSize + 2 * pref.length + 2 * suf.length + 8 := by
    dsimp only [D_m2]
    rw [hw_m2, hst_m2, h_m1]
    exact Nat.le_trans (Nat.add_le_add_left hsz_m2 _) (by omega)
  have hsz_mid : (AC0ModPSequent.mk [geR, .var e_k] [gFull]).size ≤
      pref.length + 2 * suf.length + 7 := by
    simp only [AC0ModPSequent.size, listSumSize_cons_pw, listSumSize_nil_pw, var_size_pw,
      hgeR_sz, hgFull_sz]
    omega
  have h_mid : D_mid.symbolSize ≤ D_L1.symbolSize + D_m2.symbolSize +
      (pref.length + 2 * suf.length + 7) := by
    dsimp only [D_mid]
    rw [hw_mid]
    exact Nat.le_trans hcut_mid (Nat.add_le_add_left hsz_mid _)
  have hsz_fin : (AC0ModPSequent.mk [.var e_k] [gFull]).size ≤ pref.length + suf.length + 5 := by
    simp only [AC0ModPSequent.size, listSumSize_cons_pw, listSumSize_nil_pw, var_size_pw, hgFull_sz]
    omega
  have hraw : D_fin.symbolSize ≤ D_L.symbolSize + D_R.symbolSize + D_m0.symbolSize + 20 * W := by
    have h1 : D_fin.symbolSize ≤ D_eR2.symbolSize + D_mid.symbolSize + (pref.length + suf.length + 5) := by
      dsimp only [D_fin]
      rw [hw_fin]
      exact Nat.le_trans hcut_fin (Nat.add_le_add_left hsz_fin _)
    have h_eR2' : D_eR2.symbolSize ≤ D_R.symbolSize + pref.length + 9 * suf.length + 31 := by
      calc D_eR2.symbolSize
          ≤ D_eR.symbolSize + pref.length + 2 * suf.length + 7 := h_eR2
        _ ≤ D_R.symbolSize + 7 * suf.length + 24 + pref.length + 2 * suf.length + 7 :=
            Nat.add_le_add_right
              (Nat.add_le_add_right (Nat.add_le_add_right h_eR pref.length) (2 * suf.length)) 7
        _ = D_R.symbolSize + pref.length + 9 * suf.length + 31 := by omega
    have h_mid' : D_mid.symbolSize ≤
        (D_L.symbolSize + D_m0.symbolSize) + (5 * pref.length + 6 * suf.length + 23) := by
      calc D_mid.symbolSize
          ≤ D_L1.symbolSize + D_m2.symbolSize + (pref.length + 2 * suf.length + 7) := h_mid
        _ ≤ (D_L.symbolSize + 2 * pref.length + 2 * suf.length + 8) +
              (D_m0.symbolSize + 2 * pref.length + 2 * suf.length + 8) +
              (pref.length + 2 * suf.length + 7) :=
            Nat.add_le_add_right (Nat.add_le_add h_L1 h_m2) _
        _ = (D_L.symbolSize + D_m0.symbolSize) + (5 * pref.length + 6 * suf.length + 23) := by omega
    calc D_fin.symbolSize
        ≤ D_eR2.symbolSize + D_mid.symbolSize + (pref.length + suf.length + 5) := h1
      _ ≤ (D_R.symbolSize + pref.length + 9 * suf.length + 31) +
            ((D_L.symbolSize + D_m0.symbolSize) + (5 * pref.length + 6 * suf.length + 23)) +
            (pref.length + suf.length + 5) := Nat.add_le_add_right (Nat.add_le_add h_eR2' h_mid') _
      _ = (D_L.symbolSize + D_R.symbolSize + D_m0.symbolSize) +
            (7 * pref.length + 16 * suf.length + 59) := by omega
      _ ≤ D_L.symbolSize + D_R.symbolSize + D_m0.symbolSize + 20 * W := by
          dsimp only [W]
          omega
  have hp2 : 1 ≤ p * p := Nat.mul_pos hp hp
  have hW_ge : 12 ≤ W := by omega
  have hW_sq : W ≤ W ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right W (by omega)
  have hDL_bd : D_L.symbolSize ≤ 50 * W ^ 2 := by
    have h1 : pref.length + 1 ≤ W := by omega
    have h2 : 50 * (pref.length + 6) ≤ 50 * W := by omega
    have hm : (pref.length + 1) * (50 * (pref.length + 6)) ≤ W * (50 * W) :=
      Nat.mul_le_mul h1 h2
    have heq : W * (50 * W) = 50 * W ^ 2 := by
      rw [Nat.pow_two]
      ac_rfl
    omega
  have hDR_bd : D_R.symbolSize ≤ 50 * W ^ 2 := by
    have h1 : suf.length + 1 ≤ W := by omega
    have h2 : 50 * (suf.length + 6) ≤ 50 * W := by omega
    have hm : (suf.length + 1) * (50 * (suf.length + 6)) ≤ W * (50 * W) :=
      Nat.mul_le_mul h1 h2
    have heq : W * (50 * W) = 50 * W ^ 2 := by
      rw [Nat.pow_two]
      ac_rfl
    omega
  have hDm_bd : D_m0.symbolSize ≤ 200 * p * p * W ^ 2 := by
    have hD_m0' : D_m0.symbolSize ≤
        160 * p * p * (pref.length + 1) * (pref.length + (e_k :: suf).length + 8) +
          (2 * (pref.length + (e_k :: suf).length) + 16) := by
      have hm_sz1 : AC0ModPCircuit.size.listSumSize (pref.map (AC0ModPCircuit.var (p := p))) =
          pref.length := listSumSize_var_map pref
      have hm_sz2 : AC0ModPCircuit.size.listSumSize ((e_k :: suf).map (AC0ModPCircuit.var (p := p))) =
          (e_k :: suf).length := listSumSize_var_map (e_k :: suf)
      have hm_len : (pref.map (AC0ModPCircuit.var (p := p))).length = pref.length := List.length_map ..
      calc D_m0.symbolSize
          ≤ 160 * p * p * ((pref.map (AC0ModPCircuit.var (p := p))).length + 1) *
              (AC0ModPCircuit.size.listSumSize (pref.map (AC0ModPCircuit.var (p := p))) +
                AC0ModPCircuit.size.listSumSize ((e_k :: suf).map (AC0ModPCircuit.var (p := p))) + 8) +
              (2 * (AC0ModPCircuit.size.listSumSize (pref.map (AC0ModPCircuit.var (p := p))) +
                AC0ModPCircuit.size.listSumSize ((e_k :: suf).map (AC0ModPCircuit.var (p := p)))) + 16) := hD_m0
        _ = 160 * p * p * (pref.length + 1) * (pref.length + (e_k :: suf).length + 8) +
              (2 * (pref.length + (e_k :: suf).length) + 16) := by
            rw [hm_sz1, hm_sz2, hm_len]
    have h1 : pref.length + 1 ≤ W := by omega
    have h2 : pref.length + (e_k :: suf).length + 8 ≤ W := by
      dsimp only [W]
      rw [List.length_cons]
      omega
    have hm1 : 160 * p * p * (pref.length + 1) * (pref.length + (e_k :: suf).length + 8) ≤
        160 * p * p * W ^ 2 := by
      have heq : 160 * p * p * W ^ 2 = 160 * p * p * (W * W) := by rw [Nat.pow_two]
      rw [heq]
      calc 160 * p * p * (pref.length + 1) * (pref.length + (e_k :: suf).length + 8)
          = 160 * p * p * ((pref.length + 1) * (pref.length + (e_k :: suf).length + 8)) := by ac_rfl
        _ ≤ 160 * p * p * (W * W) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
    have h3 : 2 * (pref.length + (e_k :: suf).length) + 16 ≤ 40 * W := by
      dsimp only [W]
      rw [List.length_cons]
      omega
    have h4 : 40 * W ≤ 40 * p * p * W ^ 2 := by
      calc 40 * W = 40 * 1 * W := by ac_rfl
        _ ≤ 40 * (p * p) * W ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left 40 hp2) hW_sq
        _ = 40 * p * p * W ^ 2 := by ac_rfl
    have h_madd : 160 * p * p * W ^ 2 + 40 * p * p * W ^ 2 = 200 * p * p * W ^ 2 := by
      have h_f : ∀ c : Nat, c * p * p * W ^ 2 = c * (p * (p * W ^ 2)) := fun c => by
        ac_rfl
      rw [h_f 160, h_f 40, h_f 200, ← Nat.add_mul]
    calc D_m0.symbolSize
        ≤ 160 * p * p * (pref.length + 1) * (pref.length + (e_k :: suf).length + 8) +
            (2 * (pref.length + (e_k :: suf).length) + 16) := hD_m0'
      _ ≤ 160 * p * p * W ^ 2 + 40 * p * p * W ^ 2 :=
          Nat.add_le_add hm1 (Nat.le_trans h3 h4)
      _ = 200 * p * p * W ^ 2 := h_madd
  have hpW_le : 100 * W ^ 2 ≤ 100 * p * p * W ^ 2 := by
    calc 100 * W ^ 2 = 100 * 1 * W ^ 2 := by ac_rfl
      _ ≤ 100 * (p * p) * W ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 100 hp2)
      _ = 100 * p * p * W ^ 2 := by ac_rfl
  have h20W : 20 * W ≤ 150 * p * p * W ^ 2 := by
    calc 20 * W ≤ 150 * W := by omega
      _ = 150 * 1 * W := by ac_rfl
      _ ≤ 150 * (p * p) * W ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left 150 hp2) hW_sq
      _ = 150 * p * p * W ^ 2 := by ac_rfl
  have hLR_sum : 50 * W ^ 2 + 50 * W ^ 2 ≤ 100 * p * p * W ^ 2 := by
    have h_eq : 50 * W ^ 2 + 50 * W ^ 2 = 100 * W ^ 2 := by omega
    rw [h_eq]
    exact hpW_le
  have h_tot_add : 100 * p * p * W ^ 2 + 200 * p * p * W ^ 2 + 150 * p * p * W ^ 2 =
      450 * p * p * W ^ 2 := by
    have h_f : ∀ c : Nat, c * p * p * W ^ 2 = c * (p * (p * W ^ 2)) := fun c => by
      ac_rfl
    rw [h_f 100, h_f 200, h_f 150, h_f 450, ← Nat.add_mul, ← Nat.add_mul]
  calc D_fin.symbolSize
      ≤ D_L.symbolSize + D_R.symbolSize + D_m0.symbolSize + 20 * W := hraw
    _ ≤ (50 * W ^ 2 + 50 * W ^ 2) + 200 * p * p * W ^ 2 + 150 * p * p * W ^ 2 := by
        have h1 : D_L.symbolSize + D_R.symbolSize ≤ 50 * W ^ 2 + 50 * W ^ 2 :=
          Nat.add_le_add hDL_bd hDR_bd
        have h2 := Nat.add_le_add (Nat.add_le_add h1 hDm_bd) h20W
        exact Nat.le_trans h2 (Nat.le_refl _)
    _ ≤ 100 * p * p * W ^ 2 + 200 * p * p * W ^ 2 + 150 * p * p * W ^ 2 :=
        Nat.add_le_add_right (Nat.add_le_add_right hLR_sum _) _
    _ = 450 * p * p * W ^ 2 := h_tot_add
    _ = 450 * p * p * (pref.length + suf.length + 12) ^ 2 := rfl

private theorem getElem_pair_of_pref {n : Nat} {cnf : CNF n} {pref suf : List (Fin n)} {e : Fin n}
    (hpairs : ∀ (i j : Fin (pref ++ e :: suf).length), i.val < j.val →
      [⟨(pref ++ e :: suf).get i, false⟩, ⟨(pref ++ e :: suf).get j, false⟩] ∈ cnf)
    {x : Fin n} (hx : x ∈ pref) :
    [⟨e, false⟩, ⟨x, false⟩] ∈ cnf ∨ [⟨x, false⟩, ⟨e, false⟩] ∈ cnf := by
  rw [List.mem_iff_getElem] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have hi_tot : i < (pref ++ e :: suf).length := by
    rw [List.length_append, List.length_cons]
    omega
  have hk_tot : pref.length < (pref ++ e :: suf).length := by
    rw [List.length_append, List.length_cons]
    omega
  have hcl := hpairs ⟨i, hi_tot⟩ ⟨pref.length, hk_tot⟩ hi
  simp only [List.get_eq_getElem] at hcl
  rw [List.getElem_append_left hi, List.getElem_append_right (Nat.le_refl _)] at hcl
  have hsub : pref.length - pref.length = 0 := Nat.sub_self _
  simp only [hsub, List.getElem_cons_zero] at hcl
  exact Or.inr hcl

private theorem getElem_pair_of_suf {n : Nat} {cnf : CNF n} {pref suf : List (Fin n)} {e : Fin n}
    (hpairs : ∀ (i j : Fin (pref ++ e :: suf).length), i.val < j.val →
      [⟨(pref ++ e :: suf).get i, false⟩, ⟨(pref ++ e :: suf).get j, false⟩] ∈ cnf)
    {x : Fin n} (hx : x ∈ suf) :
    [⟨e, false⟩, ⟨x, false⟩] ∈ cnf ∨ [⟨x, false⟩, ⟨e, false⟩] ∈ cnf := by
  rw [List.mem_iff_getElem] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  have hk_tot : pref.length < (pref ++ e :: suf).length := by
    rw [List.length_append, List.length_cons]
    omega
  have hj_tot : pref.length + 1 + j < (pref ++ e :: suf).length := by
    rw [List.length_append, List.length_cons]
    omega
  have hlt : pref.length < pref.length + 1 + j := by omega
  have hcl := hpairs ⟨pref.length, hk_tot⟩ ⟨pref.length + 1 + j, hj_tot⟩ hlt
  simp only [List.get_eq_getElem] at hcl
  rw [List.getElem_append_right (Nat.le_refl _),
    List.getElem_append_right (by omega : pref.length ≤ pref.length + 1 + j)] at hcl
  have h0 : pref.length - pref.length = 0 := Nat.sub_self _
  have h1 : pref.length + 1 + j - pref.length = j + 1 := by omega
  simp only [h0, h1, List.getElem_cons_zero, List.getElem_cons_succ] at hcl
  exact Or.inl hcl

private def modPOneOfFromSplit {p n : Nat} (hp : 0 < p) (cnf : CNF n) :
    ∀ (suf pref : List (Fin n)),
      (∀ (i j : Fin (pref ++ suf).length), i.val < j.val →
        [⟨(pref ++ suf).get i, false⟩, ⟨(pref ++ suf).get j, false⟩] ∈ cnf) →
      (D_cur : AC0ModPFregeDerivation p hp cnf 1
        ⟨[], suf.map .var ++ [.modPGate ⟨1 % p, Nat.mod_lt 1 hp⟩ ((pref ++ suf).map .var)]⟩) →
      { D : AC0ModPFregeDerivation p hp cnf 1
          ⟨[], [.modPGate ⟨1 % p, Nat.mod_lt 1 hp⟩ ((pref ++ suf).map .var)]⟩ //
        D.symbolSize ≤ D_cur.symbolSize +
          (suf.length + 1) * (470 * p * p * (pref.length + suf.length + 12) ^ 2) }
  | [], _, _, D_cur => ⟨D_cur, Nat.le_add_right _ _⟩
  | e :: suf', pref, hpairs, D_cur => by
      let r1 : Fin p := ⟨1 % p, Nat.mod_lt 1 hp⟩
      let g := AC0ModPCircuit.modPGate (p := p) r1 ((pref ++ e :: suf').map .var)
      let ⟨D_sel, hD_sel⟩ := modPOneSelDeriv (p := p) hp cnf pref suf' e
        (fun x hx => getElem_pair_of_pref hpairs hx)
        (fun x hx => getElem_pair_of_suf hpairs hx)
      have hg_d : g.depth ≤ 1 := by
        dsimp only [g, AC0ModPCircuit.depth]
        rw [listMaxDepth_map_var]
      have h_rhs_d : ∀ z ∈ suf'.map (AC0ModPCircuit.var (p := p)) ++ [g], z.depth ≤ 1 := fun z hz => by
        rcases List.mem_append.mp hz with hz1 | hz2
        · rw [List.mem_map] at hz1
          obtain ⟨_, _, rfl⟩ := hz1
          dsimp only [AC0ModPCircuit.depth]
          omega
        · rw [List.mem_singleton.mp hz2]
          exact hg_d
      have hd_st : max 1 (AC0ModPSequent.mk [.var e] (suf'.map .var ++ [g])).depth ≤ 1 :=
        Nat.max_le.mpr ⟨Nat.le_refl 1, seq_depth_le_of_mem
          (fun z hz => by
            rw [List.mem_singleton.mp hz]
            dsimp only [AC0ModPCircuit.depth]
            omega)
          h_rhs_d⟩
      let D_sel_st := (D_sel.structDeriv [.var e] (suf'.map .var ++ [g])
        (fun _ hx => hx)
        (fun _ hy => by
          rw [List.mem_singleton.mp hy]
          exact List.mem_append_right _ (List.mem_singleton_self ..))).weakenDepth hd_st
      have hd_cut : max (max 1 1) (AC0ModPSequent.mk [] (suf'.map .var ++ [g])).depth ≤ 1 :=
        Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl 1, Nat.le_refl 1⟩,
          seq_depth_le_of_mem (fun _ hx => by cases hx) h_rhs_d⟩
      let D_next0 := (D_cur.cutDeriv D_sel_st).weakenDepth hd_cut
      have happ_r : (pref ++ [e]) ++ suf' = pref ++ e :: suf' := by
        rw [List.append_assoc, List.singleton_append]
      let D_next := substDerivSeq (congrArg (fun q =>
        AC0ModPSequent.mk [] (suf'.map .var ++ [.modPGate r1 (q.map .var)])) happ_r.symm) D_next0
      have hpairs' : ∀ (i j : Fin ((pref ++ [e]) ++ suf').length), i.val < j.val →
          [⟨((pref ++ [e]) ++ suf').get i, false⟩,
            ⟨((pref ++ [e]) ++ suf').get j, false⟩] ∈ cnf := by
        intro i j hij
        have hi' : i.val < (pref ++ e :: suf').length := by
          rw [← happ_r]
          exact i.isLt
        have hj' : j.val < (pref ++ e :: suf').length := by
          rw [← happ_r]
          exact j.isLt
        have hcl := hpairs ⟨i.val, hi'⟩ ⟨j.val, hj'⟩ hij
        simp only [List.get_eq_getElem] at hcl ⊢
        simpa only [happ_r] using hcl
      let ⟨D_rec0, hD_rec0⟩ := modPOneOfFromSplit hp cnf suf' (pref ++ [e]) hpairs' D_next
      let D_rec := substDerivSeq (congrArg (fun q =>
        AC0ModPSequent.mk [] [.modPGate r1 (q.map .var)]) happ_r) D_rec0
      refine ⟨D_rec, ?_⟩
      let W := pref.length + (e :: suf').length + 12
      have hsub_rec := substDerivSeq_symbolSize (congrArg (fun q =>
        AC0ModPSequent.mk [] [.modPGate r1 (q.map .var)]) happ_r) D_rec0
      have hsub_n := substDerivSeq_symbolSize (congrArg (fun q =>
        AC0ModPSequent.mk [] (suf'.map .var ++ [.modPGate r1 (q.map .var)])) happ_r.symm) D_next0
      have hw_cut := AC0ModPFregeDerivation.weakenDepth_symbolSize (D_cur.cutDeriv D_sel_st) hd_cut
      have hcut := D_cur.cutDeriv_symbolSize D_sel_st
      have hw_st := AC0ModPFregeDerivation.weakenDepth_symbolSize
        (D_sel.structDeriv [.var e] (suf'.map .var ++ [g])
          (fun _ hx => hx)
          (fun _ hy => by
            rw [List.mem_singleton.mp hy]
            exact List.mem_append_right _ (List.mem_singleton_self ..))) hd_st
      have hst := D_sel.structDeriv_symbolSize [.var e] (suf'.map .var ++ [g])
        (fun _ hx => hx)
        (fun _ hy => by
          rw [List.mem_singleton.mp hy]
          exact List.mem_append_right _ (List.mem_singleton_self ..))
      have hg_sz : g.size = pref.length + suf'.length + 2 := by
        dsimp only [g]
        rw [modPGate_vars_size r1 (pref ++ e :: suf'), List.length_append, List.length_cons]
        omega
      have hsuf_sz : AC0ModPCircuit.size.listSumSize (suf'.map (AC0ModPCircuit.var (p := p))) =
          suf'.length := listSumSize_var_map suf'
      have h_sel_st : D_sel_st.symbolSize ≤ D_sel.symbolSize + 2 * suf'.length + pref.length + 5 := by
        dsimp only [D_sel_st]
        rw [hw_st, hst]
        dsimp only [AC0ModPSequent.size]
        rw [listSumSize_append, hsuf_sz]
        dsimp only [AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
        omega
      have hsz_next : (AC0ModPSequent.mk (p := p) (n := n) [] (suf'.map .var ++ [g])).size ≤
          pref.length + 2 * suf'.length + 5 := by
        simp only [AC0ModPSequent.size, listSumSize_append, hsuf_sz, listSumSize_cons_pw,
          listSumSize_nil_pw, hg_sz]
        omega
      have hd_step : D_next.symbolSize ≤ D_cur.symbolSize + D_sel.symbolSize + 6 * W := by
        have h1 : D_next.symbolSize ≤
            D_cur.symbolSize + D_sel_st.symbolSize + (pref.length + 2 * suf'.length + 5) := by
          dsimp only [D_next]
          rw [hsub_n]
          dsimp only [D_next0]
          rw [hw_cut]
          exact Nat.le_trans hcut (Nat.add_le_add_left hsz_next _)
        calc D_next.symbolSize
            ≤ D_cur.symbolSize + D_sel_st.symbolSize + (pref.length + 2 * suf'.length + 5) := h1
          _ ≤ D_cur.symbolSize + (D_sel.symbolSize + 2 * suf'.length + pref.length + 5) +
                (pref.length + 2 * suf'.length + 5) :=
              Nat.add_le_add_right (Nat.add_le_add_left h_sel_st _) _
          _ ≤ D_cur.symbolSize + D_sel.symbolSize + 6 * W := by
              dsimp only [W]
              rw [List.length_cons]
              omega
      have hW_eq : (pref ++ [e]).length + suf'.length + 12 = W := by
        dsimp only [W]
        rw [List.length_append, List.length_singleton, List.length_cons]
        omega
      have hW_eq2 : pref.length + (suf'.length + 1) + 12 = W := by
        dsimp only [W]
        rw [List.length_cons]
      have hsel_eq : pref.length + suf'.length + 12 ≤ W := by
        dsimp only [W]
        rw [List.length_cons]
        omega
      have h_oh : 6 * W ≤ 20 * p * p * W ^ 2 := by
        have hp2 : 1 ≤ p * p := Nat.mul_pos hp hp
        have hW_pos : 1 ≤ W := by omega
        have hW_sq : W ≤ W ^ 2 := by
          rw [Nat.pow_two]
          exact Nat.le_mul_of_pos_right W hW_pos
        calc 6 * W ≤ 20 * W := by omega
          _ = 20 * 1 * W := by ac_rfl
          _ ≤ 20 * (p * p) * W ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left 20 hp2) hW_sq
          _ = 20 * p * p * W ^ 2 := by ac_rfl
      have hsel_sq : 450 * p * p * (pref.length + suf'.length + 12) ^ 2 ≤ 450 * p * p * W ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsel_eq 2)
      dsimp only [D_rec]
      rw [hsub_rec, List.length_cons, hW_eq2]
      rw [hW_eq] at hD_rec0
      have hstep_comb : D_next.symbolSize + (suf'.length + 1) * (470 * p * p * W ^ 2) ≤
          D_cur.symbolSize + (suf'.length + 1) * (470 * p * p * W ^ 2) + 470 * p * p * W ^ 2 := by
        have h_add : 450 * p * p * W ^ 2 + 20 * p * p * W ^ 2 = 470 * p * p * W ^ 2 := by
          have h_f : ∀ c : Nat, c * p * p * W ^ 2 = c * (p * (p * W ^ 2)) := fun c => by
            ac_rfl
          rw [h_f 450, h_f 20, h_f 470, ← Nat.add_mul]
        have h1 : D_sel.symbolSize + 6 * W ≤ 470 * p * p * W ^ 2 := by
          calc D_sel.symbolSize + 6 * W
              ≤ 450 * p * p * (pref.length + suf'.length + 12) ^ 2 + 20 * p * p * W ^ 2 :=
                Nat.add_le_add hD_sel h_oh
            _ ≤ 450 * p * p * W ^ 2 + 20 * p * p * W ^ 2 := Nat.add_le_add_right hsel_sq _
            _ = 470 * p * p * W ^ 2 := h_add
        calc D_next.symbolSize + (suf'.length + 1) * (470 * p * p * W ^ 2)
            ≤ (D_cur.symbolSize + D_sel.symbolSize + 6 * W) +
                (suf'.length + 1) * (470 * p * p * W ^ 2) :=
              Nat.add_le_add_right hd_step _
          _ = D_cur.symbolSize + (suf'.length + 1) * (470 * p * p * W ^ 2) +
                (D_sel.symbolSize + 6 * W) := by ac_rfl
          _ ≤ D_cur.symbolSize + (suf'.length + 1) * (470 * p * p * W ^ 2) + 470 * p * p * W ^ 2 :=
              Nat.add_le_add_left h1 _
      have hmul_c : ((suf'.length + 1) + 1) * (470 * p * p * W ^ 2) =
          (suf'.length + 1) * (470 * p * p * W ^ 2) + 470 * p * p * W ^ 2 := Nat.succ_mul ..
      calc D_rec0.symbolSize
          ≤ D_next.symbolSize + (suf'.length + 1) * (470 * p * p * W ^ 2) := hD_rec0
        _ ≤ D_cur.symbolSize + (suf'.length + 1) * (470 * p * p * W ^ 2) + 470 * p * p * W ^ 2 :=
            hstep_comb
        _ = D_cur.symbolSize + ((suf'.length + 1) + 1) * (470 * p * p * W ^ 2) := by
            rw [hmul_c, Nat.add_assoc]

/-- Polynomial-size (`O(p^2 * Δ^3)`, free of `2^Δ`) depth-`1` derivation of
`[] ⊢ [.modPGate ⟨1 % p, _⟩ (es.map .var)]` from `modPExactlyOneClauses es`. -/
def modPOneOfMutuallyExclDeriv {p n : Nat} (hp : 0 < p) (cnf : CNF n) (es : List (Fin n))
    (hcov : es.map (fun e => ⟨e, true⟩) ∈ cnf)
    (hpairs : ∀ (i j : Fin es.length), i.val < j.val →
      [⟨es.get i, false⟩, ⟨es.get j, false⟩] ∈ cnf) :
    { D : AC0ModPFregeDerivation p hp cnf 1
        ⟨[], [.modPGate ⟨1 % p, Nat.mod_lt 1 hp⟩ (es.map .var)]⟩ //
      D.symbolSize ≤ 500 * p * p * (es.length + 12) ^ 3 } := by
  let r1 : Fin p := ⟨1 % p, Nat.mod_lt 1 hp⟩
  let g := AC0ModPCircuit.modPGate (p := p) r1 (es.map .var)
  have hg_d : g.depth ≤ 1 := by
    dsimp only [g, AC0ModPCircuit.depth]
    rw [listMaxDepth_map_var]
  have hd_cov : max 1 (AC0ModPSequent.mk [] (es.map .var ++ [g])).depth ≤ 1 :=
    Nat.max_le.mpr ⟨Nat.le_refl 1, seq_depth_le_of_mem (fun _ hx => by cases hx)
      (fun z hz => by
        rcases List.mem_append.mp hz with hz1 | hz2
        · rw [List.mem_map] at hz1
          obtain ⟨_, _, rfl⟩ := hz1
          dsimp only [AC0ModPCircuit.depth]
          omega
        · rw [List.mem_singleton.mp hz2]
          exact hg_d)⟩
  have hmem_cov : ∀ l ∈ es.map (fun e => (⟨e, true⟩ : Lit n)),
      (l.sign = true → .var l.var ∈ es.map (AC0ModPCircuit.var (p := p)) ++ [g]) ∧
      (l.sign = false → .var l.var ∈ ([] : List (AC0ModPFormula p n))) := by
    intro l hl
    rw [List.mem_map] at hl
    obtain ⟨e, he, hle⟩ := hl
    rw [← hle]
    refine ⟨fun _ => List.mem_append_left _ (List.mem_map_of_mem he), fun hs => ?_⟩
    cases hs
  cases clauseExtractDeriv hp cnf 1 (es.map (fun e => ⟨e, true⟩)) hcov
      [] (es.map .var ++ [g]) hmem_cov hd_cov with
  | mk D_cov hD_cov =>
  have hpairs0 : ∀ (i j : Fin ([] ++ es).length), i.val < j.val →
      [⟨([] ++ es).get i, false⟩, ⟨([] ++ es).get j, false⟩] ∈ cnf := hpairs
  cases modPOneOfFromSplit hp cnf es [] hpairs0 D_cov with
  | mk D_fin hD_fin =>
  refine ⟨D_fin, ?_⟩
  let W := es.length + 12
  have hg_sz : g.size = es.length + 1 := modPGate_vars_size r1 es
  have hcov_bd : D_cov.symbolSize ≤ 30 * W ^ 2 := by
    refine Nat.le_trans hD_cov ?_
    simp only [List.length_map, AC0ModPSequent.size, listSumSize_append,
      listSumSize_var_map, listSumSize_cons_pw, listSumSize_nil_pw, hg_sz]
    have h1 : es.length + 3 ≤ W := by omega
    have h2 : 2 * es.length + (0 + (es.length + (es.length + 1 + 0)) + 1) + 20 ≤ 30 * W := by omega
    have hm := Nat.mul_le_mul h1 h2
    have heq : W * (30 * W) = 30 * W ^ 2 := by
      rw [Nat.pow_two]
      ac_rfl
    exact Nat.le_trans hm (Nat.le_of_eq heq)
  have hp2 : 1 ≤ p * p := Nat.mul_pos hp hp
  have hW_pos : 1 ≤ W := by omega
  have hW23 : W ^ 2 ≤ W ^ 3 := by
    rw [Nat.pow_succ W 2]
    exact Nat.le_mul_of_pos_right _ hW_pos
  have hcov3 : D_cov.symbolSize ≤ 30 * p * p * W ^ 3 := by
    have h1 : 30 * W ^ 2 ≤ 30 * (p * p) * W ^ 3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 30 hp2) hW23
    have heq : 30 * (p * p) * W ^ 3 = 30 * p * p * W ^ 3 := by ac_rfl
    omega
  have htail3 : (es.length + 1) * (470 * p * p * (0 + es.length + 12) ^ 2) ≤
      470 * p * p * W ^ 3 := by
    have heq0 : 0 + es.length + 12 = W := by omega
    rw [heq0]
    have h1 : es.length + 1 ≤ W := by omega
    calc (es.length + 1) * (470 * p * p * W ^ 2)
        ≤ W * (470 * p * p * W ^ 2) := Nat.mul_le_mul_right _ h1
      _ = 470 * p * p * (W ^ 2 * W) := by ac_rfl
      _ = 470 * p * p * W ^ 3 := by rw [← Nat.pow_succ W 2]
  have h_tot500 : 30 * p * p * W ^ 3 + 470 * p * p * W ^ 3 = 500 * p * p * W ^ 3 := by
    have h_f : ∀ c : Nat, c * p * p * W ^ 3 = c * (p * (p * W ^ 3)) := fun c => by ac_rfl
    rw [h_f 30, h_f 470, h_f 500, ← Nat.add_mul]
  calc D_fin.symbolSize
      ≤ D_cov.symbolSize + (es.length + 1) * (470 * p * p * (0 + es.length + 12) ^ 2) := hD_fin
    _ ≤ 30 * p * p * W ^ 3 + 470 * p * p * W ^ 3 := Nat.add_le_add hcov3 htail3
    _ = 500 * p * p * W ^ 3 := h_tot500
    _ = 500 * p * p * (es.length + 12) ^ 3 := rfl

/-- Polynomial-size depth-`d` (`1 ≤ d`) `AC⁰[p]`-Frege refutation of any `Mod_p` partition instance
whose edge multiplicity is uniform `p` and whose total vertex count is not divisible by `p`.
Crucially, the bound has ZERO `2^Δ` dependence. -/
def ac0ModPFrege_poly_refutes_modPPartition {p d Δ : Nat} (hp : 0 < p) (hd : 1 ≤ d)
    (S : ModPPartitionSpec)
    (hdeg : ∀ v : Fin S.numV, (S.inc v).length ≤ Δ)
    (hperm : ((List.finRange S.numV).flatMap S.inc).Perm ((List.finRange S.numE).flatMap (List.replicate p)))
    (hndiv : ¬ (S.numV % p = 0)) :
    { π : AC0ModPFregeRefutation p hp (modPPartitionCNF S) d //
      π.symbolSize ≤ S.numV * (500 * p * p * (Δ + 12) ^ 3) +
        6000 * p ^ 3 * (p * S.numE + S.numV * Δ + S.numV + p + 12) ^ 4 } := by
  let cnf := modPPartitionCNF S
  let r1 : Fin p := ⟨1 % p, Nat.mod_lt 1 hp⟩
  let xs := List.finRange S.numV
  let g : Fin S.numV → Fin p × List (Fin S.numE) := fun v => (r1, S.inc v)
  let reps := List.finRange S.numE
  let M_v := 500 * p * p * (Δ + 12) ^ 3
  let hds : ∀ v : Fin S.numV,
      { D : AC0ModPFregeDerivation p hp cnf 1 ⟨[], [.modPGate (g v).1 ((g v).2.map .var)]⟩ //
        D.symbolSize ≤ M_v } := fun v => by
    have hmem_v : ∀ c ∈ modPExactlyOneClauses (S.inc v), c ∈ cnf := fun c hc => by
      dsimp only [cnf, modPPartitionCNF]
      rw [List.mem_flatMap]
      exact ⟨v, List.mem_finRange v, hc⟩
    have hcov : (S.inc v).map (fun e => ⟨e, true⟩) ∈ cnf :=
      hmem_v _ (List.mem_cons_self ..)
    have hpairs : ∀ (i j : Fin (S.inc v).length), i.val < j.val →
        [⟨(S.inc v).get i, false⟩, ⟨(S.inc v).get j, false⟩] ∈ cnf := fun i j hij => by
      apply hmem_v
      dsimp only [modPExactlyOneClauses]
      apply List.mem_cons_of_mem
      rw [List.mem_flatMap]
      refine ⟨i, List.mem_finRange i, ?_⟩
      rw [List.mem_filterMap]
      refine ⟨j, List.mem_finRange j, ?_⟩
      simp only [hij, ↓reduceIte]
    let ⟨D, hD⟩ := modPOneOfMutuallyExclDeriv hp cnf (S.inc v) hcov hpairs
    have h1 : (S.inc v).length + 12 ≤ Δ + 12 := Nat.add_le_add_right (hdeg v) 12
    exact ⟨D, Nat.le_trans hD (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 3))⟩
  have hperm' : ((xs.map g).flatMap Prod.snd).Perm (reps.flatMap (List.replicate p)) := by
    have hfe : (xs.map g).flatMap Prod.snd = (List.finRange S.numV).flatMap S.inc := by
      dsimp only [xs, g]
      rw [List.flatMap_map]
    rw [hfe]
    exact hperm
  have hne : finSumList hp ((xs.map g).map Prod.fst) ≠ ⟨0, hp⟩ := by
    have h_sum_const : ∀ (k : Nat), finSumList hp (List.replicate k r1) =
        ⟨k % p, Nat.mod_lt k hp⟩ := fun k => by
      induction k with
      | zero =>
          apply Fin.ext
          exact (Nat.zero_mod p).symm
      | succ k ih =>
          dsimp only [List.replicate_succ, finSumList]
          rw [ih]
          apply Fin.ext
          dsimp only [HAdd.hAdd, Add.add, addMod, r1]
          change (1 % p + k % p) % p = (k + 1) % p
          rw [Nat.add_comm (1 % p)]
          exact (Nat.add_mod k 1 p).symm
    have hmp : (xs.map g).map Prod.fst = List.replicate S.numV r1 := by
      dsimp only [xs, g]
      rw [List.map_map]
      have hlen : (List.finRange S.numV).length = S.numV := List.length_finRange
      conv_rhs => rw [← hlen]
      clear hds hperm' h_sum_const
      induction (List.finRange S.numV) with
      | nil => rfl
      | cons _ _ ih =>
          dsimp only [List.map_cons, List.length_cons, List.replicate_succ]
          exact congrArg (r1 :: ·) ih
    rw [hmp, h_sum_const]
    intro h
    exact hndiv (congrArg Fin.val h)
  let ⟨π₀, hπ₀⟩ := refuteViaModPGateSum hp cnf xs g reps M_v hds hperm' hne
  refine ⟨π₀.weakenDepth hd, ?_⟩
  rw [AC0ModPFregeDerivation.weakenDepth_symbolSize]
  have h_len_p : xs.length = S.numV := List.length_finRange
  have h_len_r : reps.length = S.numE := List.length_finRange
  have h_len_fl : ((xs.map g).flatMap Prod.snd).length ≤ S.numV * Δ := by
    have hfe : (xs.map g).flatMap Prod.snd = (List.finRange S.numV).flatMap S.inc := by
      dsimp only [xs, g]
      rw [List.flatMap_map]
    rw [hfe, List.length_flatMap]
    have hle : ∀ x ∈ (List.finRange S.numV).map (fun v => (S.inc v).length), x ≤ Δ := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨v, _, rfl⟩ := hx
      exact hdeg v
    have hsum_le := List.sum_le_length_nsmul _ Δ hle
    rw [List.length_map, List.length_finRange] at hsum_le
    exact hsum_le
  have hW_le : p * reps.length + ((xs.map g).flatMap Prod.snd).length + xs.length + p + 12 ≤
      p * S.numE + S.numV * Δ + S.numV + p + 12 := by
    rw [h_len_p, h_len_r]
    omega
  dsimp only [M_v] at hπ₀
  rw [h_len_p, h_len_r] at hπ₀
  have hpow_mono : (p * S.numE + (List.flatMap Prod.snd (xs.map g)).length + S.numV + p + 12) ^ 4 ≤
      (p * S.numE + S.numV * Δ + S.numV + p + 12) ^ 4 :=
    Nat.pow_le_pow_left (by omega) 4
  have hmul_mono := Nat.mul_le_mul_left (6000 * p ^ 3) hpow_mono
  omega

/-- Concrete cyclic `Mod_p` partition instance on `p * m + 1` elements (`p ≥ 2`). -/
def cycleModPPartitionSpec (p m : Nat) (_hp : 0 < p) : ModPPartitionSpec where
  numV := p * m + 1
  numE := p * m + 1
  inc := fun v => (List.range p).map (fun k => ⟨(v.val + k) % (p * m + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)

/-- Explicit `O(p^3 * (p * m + 1)^4)` depth-`d` (`1 ≤ d`) `AC⁰[p]`-Frege refutation of
`modPPartitionCNF (cycleModPPartitionSpec p m _)`. -/
def cycleModPPartition_ac0ModPFrege_poly_refutation {p m d : Nat} (hp : 2 ≤ p) (hd : 1 ≤ d) :
    { π : AC0ModPFregeRefutation (p := p) (by omega)
        (modPPartitionCNF (cycleModPPartitionSpec p m (by omega))) d //
      π.symbolSize ≤ (p * m + 1) * (500 * p * p * (p + 12) ^ 3) +
        6000 * p ^ 3 * (p * (p * m + 1) + (p * m + 1) * p + (p * m + 1) + p + 12) ^ 4 } :=
  have hp0 : 0 < p := by omega
  have hdeg : ∀ v : Fin (p * m + 1), ((cycleModPPartitionSpec p m hp0).inc v).length ≤ p := fun _ => by
    dsimp only [cycleModPPartitionSpec]
    rw [List.length_map, List.length_range]
  have hperm : ((List.finRange (p * m + 1)).flatMap (cycleModPPartitionSpec p m hp0).inc).Perm
      ((List.finRange (p * m + 1)).flatMap (List.replicate p)) :=
    cycle_inc_perm hp0
  have hndiv : ¬ ((p * m + 1) % p = 0) := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp]
    omega
  ac0ModPFrege_poly_refutes_modPPartition hp0 hd (cycleModPPartitionSpec p m hp0) hdeg hperm hndiv

/-- Unsatisfiability of `modPPartitionCNF (cycleModPPartitionSpec p m _)` for `p ≥ 2`. -/
theorem cycleModPPartition_unsat {p m : Nat} (hp : 2 ≤ p) :
    (modPPartitionCNF (cycleModPPartitionSpec p m (by omega : 0 < p))).Unsatisfiable :=
  ac0ModPFrege_refutation_sound (cycleModPPartition_ac0ModPFrege_poly_refutation hp (Nat.le_refl 1)).1












/-! ## Section 2: Polynomial-Size `AC⁰[2]`-Frege Refutation of `benSassonTseitin` -/

/-- Canonical embedding `Bool → Fin 2` mapping `false ↦ 0`, `true ↦ 1`. -/
def boolToFin2 (b : Bool) : Fin 2 :=
  ⟨if b then 1 else 0, by cases b <;> decide⟩

/-- Modular predecessor in `Fin 2` corresponds directly to Boolean negation `!b`. -/
theorem prevMod_boolToFin2 (b : Bool) :
    prevMod (by omega : 0 < 2) (boolToFin2 b) = boolToFin2 (!b) := by
  cases b <;> decide

/-- Structural clause alignment: every clause in `modPVertexClauses (p := 2) es (boolToFin2 target)`
appears in `parityClausesAux es target`. -/
theorem mem_modPVertexClauses_two_of_mem_parityClausesAux {n : Nat} :
    ∀ (es : List (Fin n)) (target : Bool) (c : Clause n),
      c ∈ modPVertexClauses (p := 2) (by omega : 0 < 2) es (boolToFin2 target) →
      c ∈ parityClausesAux es target
  | [], target, c, hc => by
      dsimp only [modPVertexClauses] at hc
      rw [parityClausesAux.eq_1]
      cases target
      · have h0 : (boolToFin2 false = ⟨0, by omega⟩) := rfl
        simp only [h0, ↓reduceIte] at hc
        cases hc
      · have h1 : ¬ (boolToFin2 true = ⟨0, by omega⟩) := by decide
        simp only [h1, ↓reduceIte] at hc
        exact hc
  | e :: rest, target, c, hc => by
      dsimp only [modPVertexClauses] at hc
      rw [List.mem_append, Or.comm] at hc
      rw [parityClausesAux.eq_2, List.mem_append]
      rcases hc with hL | hR
      · left
        rw [List.mem_map] at hL ⊢
        obtain ⟨c', hc', rfl⟩ := hL
        rw [prevMod_boolToFin2] at hc'
        exact ⟨c', mem_modPVertexClauses_two_of_mem_parityClausesAux rest (!target) c' hc', rfl⟩
      · right
        rw [List.mem_map] at hR ⊢
        obtain ⟨c', hc', rfl⟩ := hR
        exact ⟨c', mem_modPVertexClauses_two_of_mem_parityClausesAux rest target c' hc', rfl⟩

/-- Extract a `MOD_{2, r}` gate (`r = boolToFin2 target`) directly from `parityClausesAux` premises. -/
def extractParityGateFromClauses {n : Nat} (cnf : CNF n) (es : List (Fin n)) (target : Bool)
    (hcnf : ∀ c ∈ parityClausesAux es target, c ∈ cnf) :
    { D : AC0ModPFregeDerivation 2 (by omega : 0 < 2) cnf 1
        ⟨[], [.modPGate (boolToFin2 target) (es.map .var)]⟩ //
      D.symbolSize ≤ 2 ^ (es.length + 1) * (32 * (es.length + 4) ^ 2) } :=
  extractModPGateFromClauses (by omega : 0 < 2) cnf es (boolToFin2 target)
    (fun c hc => hcnf c (mem_modPVertexClauses_two_of_mem_parityClausesAux es target c hc))

/-- Count of `a` in `l.filter p` equals `if p a then l.count a else 0`. -/
private theorem list_count_filter_ite {α : Type} [DecidableEq α] (p : α → Bool) (a : α) :
    ∀ l : List α, (l.filter p).count a = if p a = true then l.count a else 0
  | [] => by simp
  | x :: rest => by
      rw [List.filter_cons]
      by_cases hpx : p x = true
      · simp only [hpx, ↓reduceIte, List.count_cons, list_count_filter_ite p a rest]
        by_cases hxa : x = a
        · subst hxa
          simp only [hpx, ↓reduceIte, beq_self_eq_true]
        · have hne : (x == a) = false := beq_false_of_ne hxa
          simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      · have hpxf : p x = false := Bool.eq_false_iff.mpr hpx
        simp only [hpxf, Bool.false_eq_true, ↓reduceIte, List.count_cons, list_count_filter_ite p a rest]
        by_cases hxa : x = a
        · subst hxa
          simp only [hpxf, Bool.false_eq_true, ↓reduceIte]
        · have hne : (x == a) = false := beq_false_of_ne hxa
          simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Incidence count for `incEdges G v`: edge `e` appears once iff `v` is an endpoint of `e`. -/
private theorem incEdges_count_eq {G : TseitinGraph} (v : Fin G.numV) (e : Fin G.numE) :
    (incEdges G v).count e =
      (if v = (G.endpoints e).1 then 1 else 0) + (if v = (G.endpoints e).2 then 1 else 0) := by
  dsimp only [incEdges]
  rw [list_count_filter_ite]
  have h1 : (List.finRange G.numE).count e = 1 :=
    (List.nodup_iff_count_eq_one.mp (List.nodup_finRange G.numE)) e (List.mem_finRange e)
  rw [h1]
  have hne : (G.endpoints e).1 ≠ (G.endpoints e).2 := G.no_self_loop e
  by_cases h1e : v = (G.endpoints e).1
  · have h2e : v ≠ (G.endpoints e).2 := fun h => hne (h1e.symm.trans h)
    have hp : decide ((decide ((G.endpoints e).1 = v) || decide ((G.endpoints e).2 = v)) = true) = true := by
      simp [h1e.symm]
    rw [hp]
    have h_a : (if v = (G.endpoints e).1 then 1 else 0) = 1 := by
      split_ifs
      rfl
    have h_b : (if v = (G.endpoints e).2 then 1 else 0) = 0 := by
      split_ifs
      · contradiction
      · rfl
    rw [h_a, h_b]
    rfl
  · by_cases h2e : v = (G.endpoints e).2
    · have hp : decide ((decide ((G.endpoints e).1 = v) || decide ((G.endpoints e).2 = v)) = true) = true := by
        simp [h2e.symm]
      rw [hp]
      have h_a : (if v = (G.endpoints e).1 then 1 else 0) = 0 := by
        split_ifs
        rfl
      have h_b : (if v = (G.endpoints e).2 then 1 else 0) = 1 := by
        split_ifs
        rfl
      rw [h_a, h_b]
      rfl
    · have hp : decide ((decide ((G.endpoints e).1 = v) || decide ((G.endpoints e).2 = v)) = true) = false := by
        simp [Ne.symm h1e, Ne.symm h2e]
      rw [hp]
      simp only [Bool.false_eq_true, h1e, h2e, ↓reduceIte]

/-- Edge-vertex double counting for any simple `TseitinGraph`:
every edge appears exactly twice across all vertex `incEdges`. -/
theorem tseitinGraph_incEdges_perm (G : TseitinGraph) :
    ((List.finRange G.numV).flatMap (incEdges G)).Perm
      ((List.finRange G.numE).flatMap (List.replicate 2)) := by
  rw [List.perm_iff_count]
  intro e
  rw [list_count_flatMap e (incEdges G) (List.finRange G.numV),
    list_count_flatMap e (List.replicate 2) (List.finRange G.numE)]
  have hL : ((List.finRange G.numV).map (fun v => (incEdges G v).count e)).sum = 2 := by
    have hmap : (List.finRange G.numV).map (fun v => (incEdges G v).count e) =
        (List.finRange G.numV).map (fun v =>
          (if v = (G.endpoints e).1 then 1 else 0) + (if v = (G.endpoints e).2 then 1 else 0)) := by
      apply List.map_congr_left
      intro v _
      exact incEdges_count_eq v e
    rw [hmap, fin_sum_map_add, list_sum_finRange_ite_eq, list_sum_finRange_ite_eq]
  have hR : ((List.finRange G.numE).map (fun e' => (List.replicate 2 e').count e)).sum = 2 := by
    have hmap : (List.finRange G.numE).map (fun e' => (List.replicate 2 e').count e) =
        (List.finRange G.numE).map (fun e' => if e' = e then 2 else 0) := by
      apply List.map_congr_left
      intro e' _
      by_cases he : e' = e
      · subst he
        simp
      · simp [he]
    rw [hmap, list_sum_finRange_ite_eq]
  rw [hL, hR]

/-- Exact equivalence between `Fin 2` summation and `xorList` over Boolean lists. -/
theorem finSumList_two_xorList {α : Type} (f : α → Bool) :
    ∀ xs : List α,
      finSumList (p := 2) (by omega : 0 < 2) (xs.map (fun a => boolToFin2 (f a))) =
        boolToFin2 (xorList f xs)
  | [] => rfl
  | x :: rest => by
      rw [List.map_cons, finSumList.eq_2, finSumList_two_xorList f rest, xorList.eq_2]
      cases f x <;> cases xorList f rest <;> decide

/-- Explicit polynomial-size depth-`d` (`1 ≤ d`) `AC⁰[2]`-Frege refutation of `benSassonTseitin n`
(`1 ≤ n`), obtained directly by extracting per-vertex `MOD_{2,r}` gates and running Gaussian parity
cancellation via `refuteViaModPGateSum`. -/
def benSassonTseitin_ac0ModP2_poly_refutation {n d : Nat} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    { π : AC0ModPFregeRefutation (p := 2) (by omega : 0 < 2) (benSassonTseitin n) d //
      π.symbolSize ≤ bsNumV n * 25088 +
        6000 * 2 ^ 3 * (2 * bsNumE n + bsNumV n * 3 + bsNumV n + 2 + 12) ^ 4 } := by
  let hp2 : 0 < 2 := Nat.zero_lt_two
  let xs := List.finRange (benSassonGraph n).numV
  let g : Fin (benSassonGraph n).numV → Fin 2 × List (Fin (benSassonGraph n).numE) :=
    fun v => (boolToFin2 (benSassonCharge n v), incEdges (benSassonGraph n) v)
  let reps : List (Fin (bsNumE n)) := List.finRange (bsNumE n)
  let M_v := 25088
  have hds : ∀ v : Fin (benSassonGraph n).numV,
      { D : AC0ModPFregeDerivation 2 hp2 (benSassonTseitin n) 1
          ⟨[], [.modPGate (g v).1 ((g v).2.map .var)]⟩ //
        D.symbolSize ≤ M_v } := fun v => by
    have hcnf : ∀ c ∈ parityClausesAux (incEdges (benSassonGraph n) v) (benSassonCharge n v),
        c ∈ benSassonTseitin n := by
      intro c hc
      dsimp only [benSassonTseitin, tseitinCNF]
      exact List.mem_flatMap.mpr ⟨v, List.mem_finRange v, hc⟩
    cases extractParityGateFromClauses (benSassonTseitin n)
        (incEdges (benSassonGraph n) v) (benSassonCharge n v) hcnf with
    | mk D hD =>
    refine ⟨D, ?_⟩
    have hdeg : (incEdges (benSassonGraph n) v).length ≤ 3 := benSassonGraph_degree_le_three n v
    have h_pow : 2 ^ ((incEdges (benSassonGraph n) v).length + 1) ≤ 2 ^ 4 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h_sq : 32 * ((incEdges (benSassonGraph n) v).length + 4) ^ 2 ≤ 32 * 7 ^ 2 := by
      have hsq : ((incEdges (benSassonGraph n) v).length + 4) ^ 2 ≤ 7 ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      omega
    have h_mul := Nat.mul_le_mul h_pow h_sq
    have h_eval : 2 ^ 4 * (32 * 7 ^ 2) = M_v := by decide
    exact Nat.le_trans hD (Nat.le_trans h_mul (Nat.le_of_eq h_eval))
  have hperm : ((xs.map g).flatMap Prod.snd).Perm (reps.flatMap (List.replicate 2)) := by
    have hfl : (xs.map g).flatMap Prod.snd =
        (List.finRange (benSassonGraph n).numV).flatMap (incEdges (benSassonGraph n)) := by
      dsimp only [xs, g]
      rw [List.flatMap_map]
    rw [hfl]
    exact tseitinGraph_incEdges_perm (benSassonGraph n)
  have hne : finSumList hp2 ((xs.map g).map Prod.fst) ≠ ⟨0, hp2⟩ := by
    have hmp : (xs.map g).map Prod.fst =
        (List.finRange (bsNumV n)).map (fun v => boolToFin2 (benSassonCharge n v)) := by
      dsimp only [xs, g]
      rw [List.map_map]
      rfl
    rw [hmp, finSumList_two_xorList]
    have htot : xorList (benSassonCharge n) (List.finRange (bsNumV n)) = true :=
      benSassonCharge_total_true hn
    change boolToFin2 (xorList (benSassonCharge n) (List.finRange (bsNumV n))) ≠ ⟨0, hp2⟩
    rw [htot]
    exact Fin.ne_of_val_ne (by decide)
  cases refuteViaModPGateSum hp2 (benSassonTseitin n) xs g reps M_v hds hperm hne with
  | mk π₀ hπ₀ =>
  refine ⟨π₀.weakenDepth hd, ?_⟩
  rw [AC0ModPFregeDerivation.weakenDepth_symbolSize]
  have h_len_v : xs.length = bsNumV n := List.length_finRange
  have h_len_e : reps.length = bsNumE n := List.length_finRange
  have h_len_fl : ((xs.map g).flatMap Prod.snd).length ≤ bsNumV n * 3 := by
    have hfe : (xs.map g).flatMap Prod.snd =
        (List.finRange (benSassonGraph n).numV).flatMap (incEdges (benSassonGraph n)) := by
      dsimp only [xs, g]
      rw [List.flatMap_map]
    rw [hfe, List.length_flatMap]
    have hle : ∀ x ∈ (List.finRange (benSassonGraph n).numV).map
        (fun v => (incEdges (benSassonGraph n) v).length), x ≤ 3 := by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨v, _, rfl⟩ := hx
      exact benSassonGraph_degree_le_three n v
    have hsum_le := List.sum_le_length_nsmul _ 3 hle
    rw [List.length_map, List.length_finRange] at hsum_le
    exact hsum_le
  have h_pow_mono : (2 * reps.length + ((xs.map g).flatMap Prod.snd).length + xs.length + 2 + 12) ^ 4 ≤
      (2 * bsNumE n + bsNumV n * 3 + bsNumV n + 2 + 12) ^ 4 :=
    Nat.pow_le_pow_left (by omega) 4
  exact Nat.le_trans hπ₀ (Nat.add_le_add
    (Nat.mul_le_mul_right M_v (Nat.le_of_eq h_len_v))
    (Nat.mul_le_mul_left (6000 * 2 ^ 3) h_pow_mono))

end PNP.ModularFregeRefutations
