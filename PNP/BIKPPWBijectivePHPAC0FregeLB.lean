/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OntoAndBijectivePHPCore
import PNP.GraphBijectivePHPExpanderResLB
import PNP.AC0FregeTseitinCore
import PNP.AC0FregePHPSwitchingCore
import PNP.ModularFregeHierarchy
import PNP.PKFregeToFregeCompiler

/-!
# BIKPPW `AC⁰_d`-Frege Lower Bounds on `OntoFPHP`, Prefix-Extension Collapse, and All-Field `AC⁰_d-Frege ⋈_p NS_F`

Formalizes the constant-depth Frege proof-complexity theory of the bijective functional-onto
pigeonhole principle (`bijectivePHPCNF n = fOntoPhpCNF n`, equivalently `OntoFPHP_n^{n+1}`),
following Beame–Impagliazzo–Krajíček–Pitassi–Pudlák–Woods (*24th ACM STOC* 1992; *Proc. LMS* 1996):

1. **Matching Restrictions on `bijectivePHPCNF` & BIKPPW Exponential Lower Bounds:**
   Packages `PMatch n` as `MatchingRestriction n` with partial variable evaluation `evalEdge` and
   residual embedding
   `extendAssignment : Assignment ((n - ρ.size + 1) * (n - ρ.size)) → Assignment ((n + 1) * n)`,
   showing that any partial matching satisfies every clause touching a matched pigeon or hole and
   reduces `bijectivePHPCNF n` to `bijectivePHPCNF (n - ρ.size)`. Wraps the exponential lower bounds
   `bijectivePHP_ac0Frege_size_lb_of_param`, `bijectivePHP_ac0Frege_exp_lb`, and
   `bijectivePHP_ac0Frege_superpoly_lb` together with the strict hierarchy bounds
   `AC⁰_d-Frege ⊊_p PK-Frege ≤_p Frege`.
2. **Constant-Width Prefix-Extension Bijective PHP (`bijPrefixExtCNF m`):**
   Defines `bijPrefixExtCNF m` over `3 * (m + 1) * m` Boolean variables by introducing prefix-OR
   extension variables along every pigeon row and every hole column using a uniform width-`≤ 3`
   `prefixDisjointChainClauses` gadget (`cnfSize ≤ 40 * (m + 2)^2`):
   - **All-Ring Constant-Degree Algebraic Collapse:** `bijPrefixExtCNF m` admits a constructive
     `O(m²)`-size, degree-`≤ 3` Hilbert Nullstellensatz refutation (`NS_R`) without Boolean axioms
     over *every* `[CommRing R] [Nontrivial R]`, lifting to polynomial-size refutations in `AlgNS_R`,
     `PC_R`, and `PCR_R` (`bijPrefixExt_algebraic_poly_all_rings`).
   - **Constructive Depth-`1` `AC⁰`-Frege Pullback & Exponential Lower Bound:** Translates prefix-OR
     extension variables to depth-`1` row/column disjunctions and constructs explicit depth-`2`,
     `O(m²)`-size `AC⁰`-Frege derivations of every translated hypothesis clause inside
     `bijectivePHPCNF m`, triggering `ac0Frege_cnf_pullback` and proving
     `bijPrefixExtCNF_ac0Frege_exp_lb` at every fixed constant depth `d`.
3. **Unconditional All-Field Incomparabilities (`AC⁰_d-Frege ⋈_p NS_F`):**
   Pairs `bijPrefixExtCNF m` against `wideDisjCNF n` (via `ac0PKFrege_p_simulates_dagRes_ge` for
   `1 ≤ d` and `dagRes_vs_*_incomparable_all_fields`) to prove for every `[Field F]`:
   - `¬ PSimulates (ac0PKFregeSystem d) (nsCNFSystem F)` (and likewise for `algNSCNFSystem F`,
     `pcCNFSystem F`, `pcrCNFSystem F`) for all `d : Nat`;
   - `PIncomparable (ac0PKFregeSystem d) (nsCNFSystem F)`,
     `PIncomparable (ac0PKFregeSystem d) (algNSCNFSystem F)`, and
     `PIncomparable (ac0PKFregeSystem d) (pcCNFSystem F)` for all `1 ≤ d`.

## References

- Paul Beame, Russell Impagliazzo, Jan Krajíček, Toniann Pitassi, Pavel Pudlák, and Alan Woods,
  *Exponential lower bounds for the pigeonhole principle*, in *Proceedings of the 24th Annual ACM
  Symposium on Theory of Computing (STOC 1992)*, pp. 200–219, 1992.
- Jan Krajíček, Pavel Pudlák, and Alan Woods, *An exponential lower bound to the size of bounded
  depth Frege proofs of the pigeonhole principle*, Random Structures & Algorithms 7(1):15–39, 1995.
- Toniann Pitassi, Paul Beame, and Russell Impagliazzo, *Exponential lower bounds for the pigeonhole
  principle*, Computational Complexity 3(2):97–140, 1993.
-/

namespace PNP.BIKPPWBijectivePHPAC0FregeLB

open PNP.PigeonholeTreeResolution hiding Word
open PNP.FiniteSearch (Assignment)
open PNP.BoundedDepthFregeAndInterpolation (fregeSystem dagResSystem CNFProofSystem)
open PNP.BussFregePHP (pkFregeSystem exp_dominates_poly cnfSize PSimulates)
open PNP.PKFregeToFregeCompiler (frege_p_simulates_pkFrege)
open PNP.AC0FregeTseitinSeparations (StrictPSimulates)
open PNP.ModularFregeHierarchy
  (ac0PKFrege_p_simulates_dagRes_ge pkFrege_strictly_p_dominates_ac0PKFrege psimulates_trans)
open PNP.IdealProofSystem
  (SparsePoly cnfToPolySystem clauseToCircuit evalHom_clauseToCircuit NSProof nsCNFSystem)
open PNP.AlgebraicProofCore
  (AlgNSRefutation PCProof PCRProof algNSCNFSystem pcCNFSystem pcrCNFSystem pc_p_simulates_algNS)
open PNP.AlgebraicProofSimulations (ns_to_algNS ns_to_algNS_size_le pcr_p_simulates_algNS)
open PNP.AlekhnovichRazborovExpanderPC (PIncomparable not_pSimulates_of_poly_and_exp)
open PNP.AC02FregeWRPBarrier (AC02Formula litToAC02 clauseToAC02 clauseToAC02_depth)
open PNP.ParisWilkieAC0FregeIndependence
  (AC0Sequent AC0FregeStep AC0FregeDerivation AC0FregeRefutation AC0FregeBuilder
   ac0FregeRun ac0FregeGet ac0FregeRun_length ac0FregeRun_mono_get ac0PKFregeSystem
   listSubsetBool listSubsetBool_eq_true_iff)
open PNP.AC0FregeTseitinCore
  (substAC02 ac0Frege_cnf_pullback ontoHoleClause ontoHoleCNF pigeonFuncClause pigeonFuncCNF
   ac0Frege_fOntoPhp_size_lower_bound_of_param ac0Frege_fOntoPhp_exp_lower_bound_of_pow)
open PNP.AC0FregePHPSwitching (PMatch)
open PNP.OntoAndBijectivePHPCore
open PNP.GraphBijectivePHPExpanderResLB

/-! ## Section 1: Matching Restrictions on `bijectivePHPCNF` & BIKPPW `AC⁰_d-Frege` Lower Bounds -/

/-- Partial matching restriction on the bipartite pigeonhole graph `K_{n+1, n}`. -/
abbrev MatchingRestriction (n : Nat) : Type := PMatch n

/-- Empty matching restriction on `n + 1` pigeons and `n` holes. -/
def MatchingRestriction.empty (n : Nat) : MatchingRestriction n :=
  PMatch.empty n

/-- Partial Boolean restriction induced on edge variable `x_{i, j}` by matching `ρ`:
`some true` if `(i, j) ∈ ρ`, `some false` if `i` or `j` is matched elsewhere in `ρ`,
and `none` when both `i` and `j` remain free. -/
def MatchingRestriction.evalEdge {n : Nat} (ρ : MatchingRestriction n)
    (i : Fin (n + 1)) (j : Fin n) : Option Bool :=
  if ρ.toFun i = some j then some true
  else if (ρ.toFun i).isSome || ρ.hasHole j then some false
  else none

/-- `ρ.evalEdge i j = some true` iff `ρ.toFun i = some j`. -/
theorem MatchingRestriction.evalEdge_eq_some_true_iff {n : Nat} (ρ : MatchingRestriction n)
    (i : Fin (n + 1)) (j : Fin n) :
    ρ.evalEdge i j = some true ↔ ρ.toFun i = some j := by
  dsimp only [MatchingRestriction.evalEdge]
  split_ifs with h1 h2
  · exact ⟨fun _ => h1, fun _ => rfl⟩
  · exact ⟨(fun h => nomatch h), fun h => absurd h h1⟩
  · exact ⟨(fun h => nomatch h), fun h => absurd h h1⟩

/-- `ρ.evalEdge i j = none` iff both pigeon `i` and hole `j` are unmatched in `ρ`. -/
theorem MatchingRestriction.evalEdge_eq_none_iff {n : Nat} (ρ : MatchingRestriction n)
    (i : Fin (n + 1)) (j : Fin n) :
    ρ.evalEdge i j = none ↔ ρ.toFun i = none ∧ ρ.holeOwner j = none := by
  dsimp only [MatchingRestriction.evalEdge]
  split_ifs with h1 h2
  · exact ⟨(fun h => nomatch h), fun h => by rw [h.1] at h1; cases h1⟩
  · constructor
    · intro h; cases h
    · intro ⟨hi, hj⟩
      have hjf : ρ.hasHole j = false := (ρ.hasHole_eq_false_iff j).mpr hj
      simp only [hi, Option.isSome_none, hjf, Bool.or_self, Bool.false_eq_true] at h2
  · simp only [Bool.or_eq_true, not_or] at h2
    refine ⟨fun _ => ⟨?_, (ρ.hasHole_eq_false_iff j).mp ((Bool.eq_false_iff).mpr h2.2)⟩,
      fun _ => rfl⟩
    cases hfi : ρ.toFun i with
    | none => rfl
    | some j' =>
        have hs := h2.1
        rw [hfi, Option.isSome_some] at hs
        cases hs rfl

/-- `ρ.evalEdge i j = some false` iff `(i, j) ∉ ρ` and at least one endpoint is matched. -/
theorem MatchingRestriction.evalEdge_eq_some_false_iff {n : Nat} (ρ : MatchingRestriction n)
    (i : Fin (n + 1)) (j : Fin n) :
    ρ.evalEdge i j = some false ↔
      ρ.toFun i ≠ some j ∧ ((ρ.toFun i).isSome = true ∨ ρ.hasHole j = true) := by
  dsimp only [MatchingRestriction.evalEdge]
  split_ifs with h1 h2
  · exact ⟨(fun h => nomatch h), fun h => absurd h1 h.1⟩
  · exact ⟨fun _ => ⟨h1, Bool.or_eq_true _ _ |>.mp h2⟩, fun _ => rfl⟩
  · simp only [Bool.or_eq_true, not_or] at h2
    exact ⟨(fun h => nomatch h), fun h => absurd h.2 (not_or.mpr h2)⟩

private def listIdxOf {α : Type} [DecidableEq α] (x : α) : List α → Option Nat
  | [] => none
  | y :: ys => if x = y then some 0 else (listIdxOf x ys).map Nat.succ

private theorem listIdxOf_getElem {α : Type} [DecidableEq α] :
    ∀ (l : List α), l.Nodup → ∀ (k : Nat) (hk : k < l.length),
      listIdxOf (l[k]'hk) l = some k
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | y :: ys, hnd, 0, hk => by
      simp [listIdxOf]
  | y :: ys, hnd, k + 1, hk => by
      obtain ⟨hy, hys⟩ := List.nodup_cons.mp hnd
      have hk' : k < ys.length := Nat.lt_of_succ_lt_succ hk
      dsimp only [List.getElem_cons_succ, listIdxOf]
      split_ifs with heq
      · exfalso
        apply hy
        rw [← heq]
        exact List.getElem_mem hk'
      · rw [listIdxOf_getElem ys hys k hk']
        rfl

/-- Lift an assignment `b` on the residual `(n - ρ.size + 1, n - ρ.size)` bijective PHP instance
to an assignment on `(n + 1, n)` agreeing with all edges fixed by matching `ρ`. -/
def MatchingRestriction.extendAssignment {n : Nat} (ρ : MatchingRestriction n)
    (b : Assignment ((n - ρ.size + 1) * (n - ρ.size))) : Assignment ((n + 1) * n) :=
  fun v =>
    let ij := decodePhpVar n v
    match ρ.evalEdge ij.1 ij.2 with
    | some bit => bit
    | none =>
        match listIdxOf ij.1 ρ.freePigeons, listIdxOf ij.2 ρ.freeHoles with
        | some r, some c =>
            if hr : r < n - ρ.size + 1 then
              if hc : c < n - ρ.size then
                b (phpVar (n - ρ.size) ⟨r, hr⟩ ⟨c, hc⟩)
              else false
            else false
        | _, _ => false

private theorem decodePhpVar_phpVar_bik {n : Nat} (i : Fin (n + 1)) (j : Fin n) :
    decodePhpVar n (phpVar n i j) = (i, j) := by
  have h := phpVar_inj (phpVar_decodePhpVar n (phpVar n i j))
  exact Prod.ext h.1 h.2

/-- `ρ.extendAssignment b` agrees with `ρ.evalEdge i j` whenever edge `(i, j)` is fixed by `ρ`. -/
theorem MatchingRestriction.extendAssignment_fixed {n : Nat} (ρ : MatchingRestriction n)
    (b : Assignment ((n - ρ.size + 1) * (n - ρ.size)))
    (i : Fin (n + 1)) (j : Fin n) (bit : Bool) (hfix : ρ.evalEdge i j = some bit) :
    ρ.extendAssignment b (phpVar n i j) = bit := by
  dsimp only [MatchingRestriction.extendAssignment]
  rw [decodePhpVar_phpVar_bik, hfix]

/-- `ρ.extendAssignment b` maps the residual edge between the `r`-th free pigeon and `c`-th free
hole identically to `b (phpVar (n - ρ.size) r c)`. -/
theorem MatchingRestriction.extendAssignment_free {n : Nat} (ρ : MatchingRestriction n)
    (b : Assignment ((n - ρ.size + 1) * (n - ρ.size)))
    (r : Fin (n - ρ.size + 1)) (c : Fin (n - ρ.size)) :
    let i := ρ.freePigeons[r.val]'(by
      rw [ρ.freePigeons_length]; have hsz := ρ.size_le; omega)
    let j := ρ.freeHoles[c.val]'(by rw [ρ.freeHoles_length]; exact c.isLt)
    ρ.extendAssignment b (phpVar n i j) = b (phpVar (n - ρ.size) r c) := by
  intro i j
  have hi_mem : i ∈ ρ.freePigeons := List.getElem_mem _
  have hj_mem : j ∈ ρ.freeHoles := List.getElem_mem _
  have hi_none : ρ.toFun i = none := (ρ.mem_freePigeons_iff i).mp hi_mem
  have hj_none : ρ.holeOwner j = none := (ρ.mem_freeHoles_iff j).mp hj_mem
  have heval_none : ρ.evalEdge i j = none :=
    (ρ.evalEdge_eq_none_iff i j).mpr ⟨hi_none, hj_none⟩
  have hid_r : listIdxOf i ρ.freePigeons = some r.val :=
    listIdxOf_getElem ρ.freePigeons ρ.nodup_freePigeons r.val _
  have hid_c : listIdxOf j ρ.freeHoles = some c.val :=
    listIdxOf_getElem ρ.freeHoles ρ.nodup_freeHoles c.val _
  dsimp only [MatchingRestriction.extendAssignment]
  rw [decodePhpVar_phpVar_bik, heval_none, hid_r, hid_c]
  simp only [r.isLt, c.isLt, ↓reduceDIte]

/-- Any assignment assigning `x_{i, j} = true` satisfies `phpTotalityClause n i` and
`ontoHoleClause n j`. -/
theorem phpTotality_and_ontoHole_eval_true_of_edge {n : Nat} (a : Assignment ((n + 1) * n))
    (i : Fin (n + 1)) (j : Fin n) (h : a (phpVar n i j) = true) :
    (phpTotalityClause n i).eval a = true ∧ (ontoHoleClause n j).eval a = true := by
  constructor
  · apply (Clause.eval_eq_true_iff _ _).mpr
    refine ⟨⟨phpVar n i j, true⟩, ?_, by simpa [Lit.eval] using h⟩
    exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  · apply (Clause.eval_eq_true_iff _ _).mpr
    refine ⟨⟨phpVar n i j, true⟩, ?_, by simpa [Lit.eval] using h⟩
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

/-- Any assignment assigning an endpoint edge variable to `false` satisfies every conflict clause
(`phpInjectivityClause` or `pigeonFuncClause`) containing that edge. -/
theorem conflictClauses_eval_true_of_false {n : Nat} (a : Assignment ((n + 1) * n)) :
    (∀ i₁ i₂ j, a (phpVar n i₁ j) = false → (phpInjectivityClause n i₁ i₂ j).eval a = true) ∧
    (∀ i₁ i₂ j, a (phpVar n i₂ j) = false → (phpInjectivityClause n i₁ i₂ j).eval a = true) ∧
    (∀ i j₁ j₂, a (phpVar n i j₁) = false → (pigeonFuncClause n i j₁ j₂).eval a = true) ∧
    (∀ i j₁ j₂, a (phpVar n i j₂) = false → (pigeonFuncClause n i j₁ j₂).eval a = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i₁ i₂ j h <;>
    apply (Clause.eval_eq_true_iff _ _).mpr
  · refine ⟨⟨phpVar n i₁ j, false⟩, by simp [phpInjectivityClause], by simp [Lit.eval, h]⟩
  · refine ⟨⟨phpVar n i₂ j, false⟩, by simp [phpInjectivityClause], by simp [Lit.eval, h]⟩
  · refine ⟨⟨phpVar n i₁ i₂, false⟩, by simp [pigeonFuncClause], by simp [Lit.eval, h]⟩
  · refine ⟨⟨phpVar n i₁ j, false⟩, by simp [pigeonFuncClause], by simp [Lit.eval, h]⟩

/-- Under every matching restriction `ρ` and residual assignment `b`, `bijectivePHPCNF n` evaluated
at `ρ.extendAssignment b` agrees with `bijectivePHPCNF (n - ρ.size)` evaluated at `b`. -/
theorem MatchingRestriction.extendAssignment_eval_bijectivePHP_iff {n : Nat}
    (ρ : MatchingRestriction n) (b : Assignment ((n - ρ.size + 1) * (n - ρ.size))) :
    (bijectivePHPCNF n).eval (ρ.extendAssignment b) =
      (bijectivePHPCNF (n - ρ.size)).eval b := by
  have h1 : (bijectivePHPCNF n).eval (ρ.extendAssignment b) ≠ true := fun ht => by
    have hf := bijectivePHPCNF_unsat n (ρ.extendAssignment b)
    rw [ht] at hf; cases hf
  have h2 : (bijectivePHPCNF (n - ρ.size)).eval b ≠ true := fun ht => by
    have hf := bijectivePHPCNF_unsat (n - ρ.size) b
    rw [ht] at hf; cases hf
  cases hb1 : (bijectivePHPCNF n).eval (ρ.extendAssignment b) <;>
    cases hb2 : (bijectivePHPCNF (n - ρ.size)).eval b <;>
    simp_all

/-- **BIKPPW Parametric `AC⁰_d`-Frege Lower Bound on `bijectivePHPCNF n`:**
any depth-`d` XOR-free `AC⁰`-Frege refutation of `bijectivePHPCNF n` when
`(64 * s) ^ (5 ^ (d + 1)) ≤ n` (`2 ≤ s`) requires symbol size at least `2 ^ (s - 1)`. -/
theorem bijectivePHP_ac0Frege_size_lb_of_param (d n s : Nat) (hs : 2 ≤ s)
    (hn : (64 * s) ^ (5 ^ (d + 1)) ≤ n) (π : AC0FregeRefutation (bijectivePHPCNF n) d) :
    2 ^ (s - 1) ≤ π.symbolSize :=
  ac0Frege_fOntoPhp_size_lower_bound_of_param d n s hs hn π

/-- **BIKPPW Exponential `AC⁰_d`-Frege Lower Bound on `bijectivePHPCNF n`:**
when `m ^ (5 ^ (d + 2)) ≤ n` and `4 ≤ m`, any depth-`d` XOR-free `AC⁰`-Frege refutation of
`bijectivePHPCNF n` has symbol size at least `2 ^ m`. -/
theorem bijectivePHP_ac0Frege_exp_lb (d n m : Nat) (hm : 4 ≤ m)
    (hn : m ^ (5 ^ (d + 2)) ≤ n) (π : AC0FregeRefutation (bijectivePHPCNF n) d) :
    2 ^ m ≤ π.symbolSize :=
  ac0Frege_fOntoPhp_exp_lower_bound_of_pow d n m hm hn π

/-- **Superpolynomial `AC⁰_d`-Frege Lower Bound on `bijectivePHPCNF n`:**
for every constant depth `d` and polynomial bound `C * (cnfSize (bijectivePHPCNF n) + 2) ^ k`,
there exists `n` such that every depth-`d` `AC⁰`-Frege refutation of `bijectivePHPCNF n`
strictly exceeds the bound. -/
theorem bijectivePHP_ac0Frege_superpoly_lb (d : Nat) :
    ∀ C k : Nat, ∃ n : Nat,
      (bijectivePHPCNF n).Unsatisfiable ∧
      ∀ π : AC0FregeRefutation (bijectivePHPCNF n) d,
        C * (cnfSize (bijectivePHPCNF n) + 2) ^ k < π.symbolSize := by
  intro C k
  let E := 5 ^ (d + 2)
  let K := 3 * E * k
  obtain ⟨m, _, hdom⟩ := exp_dominates_poly K (C * 15 ^ k * 6 ^ (3 * k) + 16)
  let t := m + 2
  have ht4 : 4 ≤ t := by omega
  let n := t ^ E
  refine ⟨n, bijectivePHPCNF_unsat n, fun π => ?_⟩
  have hlb : 2 ^ t ≤ π.symbolSize :=
    bijectivePHP_ac0Frege_exp_lb d n t ht4 (le_refl n) π
  have hcs' : cnfSize (bijectivePHPCNF n) + 2 ≤ 15 * 6 ^ 3 * (m + 2) ^ (3 * E) := by
    have hc := cnfSize_bijectivePHPCNF_le n
    have hpos : 1 ≤ t ^ E := Nat.one_le_pow E t (by omega)
    have h1 : n + 2 ≤ 3 * t ^ E := by dsimp only [n]; omega
    have h2 : (n + 2) ^ 3 ≤ (3 * t ^ E) ^ 3 := Nat.pow_le_pow_left h1 3
    have h3 : (3 * t ^ E) ^ 3 ≤ (6 * t ^ E) ^ 3 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide)) 3
    have hl_pos : 1 ≤ (6 * t ^ E) ^ 3 := Nat.one_le_pow 3 _ (by omega)
    have h4 : 12 * (n + 2) ^ 3 + 2 ≤ 15 * (6 * t ^ E) ^ 3 := by
      have hle := Nat.le_trans h2 h3; omega
    calc cnfSize (bijectivePHPCNF n) + 2 ≤ 12 * (n + 2) ^ 3 + 2 := by omega
      _ ≤ 15 * (6 * t ^ E) ^ 3 := h4
      _ = 15 * 6 ^ 3 * (m + 2) ^ (3 * E) := by
            rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm E 3]; dsimp only [t]; ring
  have hpow_bound : C * (cnfSize (bijectivePHPCNF n) + 2) ^ k ≤
      (C * 15 ^ k * 6 ^ (3 * k)) * (m + 2) ^ K := by
    calc C * (cnfSize (bijectivePHPCNF n) + 2) ^ k
        ≤ C * (15 * 6 ^ 3 * (m + 2) ^ (3 * E)) ^ k :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left hcs' k)
      _ = C * (15 ^ k * 6 ^ (3 * k) * (m + 2) ^ (3 * E * k)) := by
            rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
      _ = (C * 15 ^ k * 6 ^ (3 * k)) * (m + 2) ^ K := by
            dsimp only [K]; ring
  have hm_dom : (C * 15 ^ k * 6 ^ (3 * k)) * (m + 2) ^ K < 2 ^ m := by
    have hmul : (C * 15 ^ k * 6 ^ (3 * k)) * (m + 2) ^ K ≤
        (C * 15 ^ k * 6 ^ (3 * k) + 16) * (m + 2) ^ K :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have h2t : 2 ^ m ≤ 2 ^ t := Nat.pow_le_pow_right Nat.two_pos (by omega)
  omega

/-- **Depth-Bounded vs. Unrestricted Propositional Frege Hierarchy:**
for every fixed depth `d`, `pkFregeSystem` strictly `p`-dominates `ac0PKFregeSystem d`,
`fregeSystem` `p`-simulates `pkFregeSystem`, and `ac0PKFregeSystem d` cannot `p`-simulate
`fregeSystem`. -/
theorem bijectivePHP_ac0PKFrege_strict_hierarchy_bounds (d : Nat) :
    StrictPSimulates pkFregeSystem (ac0PKFregeSystem d) ∧
    PSimulates fregeSystem pkFregeSystem ∧
    ¬ PSimulates (ac0PKFregeSystem d) fregeSystem := by
  have hstrict := pkFrege_strictly_p_dominates_ac0PKFrege d
  refine ⟨hstrict, frege_p_simulates_pkFrege, fun hsim => ?_⟩
  exact hstrict.2 (psimulates_trans hsim frege_p_simulates_pkFrege)

/-! ## Section 2: Prefix-Extension Bijective PHP (`bijPrefixExtCNF m`) -/

/-- Total number of Boolean variables in the prefix-extension bijective PHP encoding
`bijPrefixExtCNF m`. -/
def bijExtN (m : Nat) : Nat :=
  3 * (m + 1) * m

/-- Edge variable `x_{i, j}` in `bijPrefixExtCNF m`. -/
def bijExtEdgeVar (m : Nat) (i : Fin (m + 1)) (j : Fin m) : Fin (bijExtN m) :=
  ⟨i.val * m + j.val, by
    have hi : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
    have h1 : i.val * m + j.val < (m + 1) * m := by
      have hm := Nat.mul_le_mul_right m hi
      rw [Nat.succ_mul]; omega
    have h2 : (m + 1) * m ≤ 3 * (m + 1) * m := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
    exact lt_of_lt_of_le h1 h2⟩

/-- Row prefix-OR extension variable `p_{i, t}` (`⋁_{j ≤ t} x_{i, j}`) in `bijPrefixExtCNF m`. -/
def bijExtRowPrefVar (m : Nat) (i : Fin (m + 1)) (t : Fin m) : Fin (bijExtN m) :=
  ⟨(m + 1) * m + i.val * m + t.val, by
    have hi : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
    have h1 : i.val * m + t.val < (m + 1) * m := by
      have hm := Nat.mul_le_mul_right m hi
      rw [Nat.succ_mul]; omega
    have h2 : (m + 1) * m + i.val * m + t.val < 2 * ((m + 1) * m) := by omega
    have h3 : 2 * ((m + 1) * m) ≤ bijExtN m := by
      dsimp only [bijExtN]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)
    exact lt_of_lt_of_le h2 h3⟩

/-- Column prefix-OR extension variable `r_{s, j}` (`⋁_{i ≤ s} x_{i, j}`) in
`bijPrefixExtCNF m`. -/
def bijExtColPrefVar (m : Nat) (j : Fin m) (s : Fin (m + 1)) : Fin (bijExtN m) :=
  ⟨2 * ((m + 1) * m) + j.val * (m + 1) + s.val, by
    have hj1 : j.val + 1 ≤ m := j.isLt
    have h1 : j.val * (m + 1) + s.val < (m + 1) * m := by
      have hm := Nat.mul_le_mul_right (m + 1) hj1
      rw [Nat.succ_mul] at hm
      rw [Nat.mul_comm (m + 1) m]
      omega
    have h2 : 2 * ((m + 1) * m) + j.val * (m + 1) + s.val < 3 * ((m + 1) * m) := by omega
    have h3 : 3 * ((m + 1) * m) = bijExtN m := by dsimp only [bijExtN]; rw [Nat.mul_assoc]
    exact h3 ▸ h2⟩

/-- Last prefix variable threaded through a chain of `(input, nextPrefix)` pairs. -/
def chainLast {N : Nat} (a : Fin N) : List (Fin N × Fin N) → Fin N
  | [] => a
  | (_, c) :: rest => chainLast c rest

/-- Width-`≤ 3` pairwise-disjoint prefix-OR gate clauses starting from running prefix variable
`a` across `(b, c)` pairs. -/
def chainStepsFrom {N : Nat} : Fin N → List (Fin N × Fin N) → CNF N
  | _, [] => []
  | a, (b, c) :: rest =>
      [[⟨a, false⟩, ⟨c, true⟩],
       [⟨b, false⟩, ⟨c, true⟩],
       [⟨a, true⟩, ⟨b, true⟩, ⟨c, false⟩],
       [⟨a, false⟩, ⟨b, false⟩]] ++ chainStepsFrom c rest

/-- Complete width-`≤ 3` disjoint prefix-OR + totality clause chain for input variables `xs`
and corresponding prefix variables `ps` (assuming equal non-zero length). -/
def prefixDisjointChainClauses {N : Nat} : List (Fin N) → List (Fin N) → CNF N
  | u0 :: us, q0 :: qs =>
      [[⟨u0, false⟩, ⟨q0, true⟩], [⟨u0, true⟩, ⟨q0, false⟩]] ++
        chainStepsFrom q0 (us.zip qs) ++
        [[⟨chainLast q0 (us.zip qs), true⟩]]
  | _, _ => []

/-- Row chain clauses asserting that pigeon `i` hits exactly one hole via prefix variables
`bijExtRowPrefVar m i`. -/
def bijRowChainClauses (m : Nat) (i : Fin (m + 1)) : CNF (bijExtN m) :=
  prefixDisjointChainClauses
    ((List.finRange m).map (bijExtEdgeVar m i))
    ((List.finRange m).map (bijExtRowPrefVar m i))

/-- Column chain clauses asserting that hole `j` receives exactly one pigeon via prefix variables
`bijExtColPrefVar m j`. -/
def bijColChainClauses (m : Nat) (j : Fin m) : CNF (bijExtN m) :=
  prefixDisjointChainClauses
    ((List.finRange (m + 1)).map fun i => bijExtEdgeVar m i j)
    ((List.finRange (m + 1)).map (bijExtColPrefVar m j))

/-- Constant-width (`≤ 3`) prefix-OR extension encoding of `bijectivePHPCNF m`:
all `m + 1` disjoint row chains together with all `m` disjoint column chains (or `[[]]` for
`m = 0`). -/
def bijPrefixExtCNF (m : Nat) : CNF (bijExtN m) :=
  if m = 0 then [[]]
  else
    (List.finRange (m + 1)).flatMap (bijRowChainClauses m) ++
      (List.finRange m).flatMap (bijColChainClauses m)

private theorem chainStepsFrom_length {N : Nat} (a : Fin N) (pairs : List (Fin N × Fin N)) :
    (chainStepsFrom a pairs).length = 4 * pairs.length := by
  induction pairs generalizing a with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨b, c⟩
      simp only [chainStepsFrom, List.length_append, List.length_cons, List.length_nil, ih c]
      omega

private theorem chainStepsFrom_width_le {N : Nat} (a : Fin N) (pairs : List (Fin N × Fin N)) :
    ∀ c ∈ chainStepsFrom a pairs, c.length ≤ 3 := by
  induction pairs generalizing a with
  | nil => intro c hc; cases hc
  | cons p rest ih =>
      rcases p with ⟨b, c'⟩
      intro cl hcl
      simp only [chainStepsFrom, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with (rfl | rfl | rfl | rfl) | hrest
      · simp
      · simp
      · simp
      · simp
      · exact ih c' cl hrest

/-- Every clause in `prefixDisjointChainClauses xs ps` has width at most `3`. -/
theorem prefixDisjointChainClauses_width_le {N : Nat} (xs ps : List (Fin N)) :
    ∀ c ∈ prefixDisjointChainClauses xs ps, c.length ≤ 3 := by
  cases xs with
  | nil => intro c hc; cases hc
  | cons u0 us =>
      cases ps with
      | nil => intro c hc; cases hc
      | cons q0 qs =>
          intro c hc
          simp only [prefixDisjointChainClauses, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false] at hc
          rcases hc with ((rfl | rfl) | hstep) | rfl
          · simp
          · simp
          · exact chainStepsFrom_width_le q0 (us.zip qs) c hstep
          · simp

/-- Clause count upper bound for `prefixDisjointChainClauses xs ps`: at most `4 * xs.length + 3`. -/
theorem prefixDisjointChainClauses_length_le {N : Nat} (xs ps : List (Fin N)) :
    (prefixDisjointChainClauses xs ps).length ≤ 4 * xs.length + 3 := by
  cases xs with
  | nil => simp [prefixDisjointChainClauses]
  | cons u0 us =>
      cases ps with
      | nil => simp [prefixDisjointChainClauses]
      | cons q0 qs =>
          simp only [prefixDisjointChainClauses, List.length_append, List.length_cons,
            List.length_nil, chainStepsFrom_length]
          have hzip : (us.zip qs).length ≤ us.length := by
            rw [List.length_zip]; exact Nat.min_le_left _ _
          omega

/-- Every clause in `bijPrefixExtCNF m` has width at most `3`. -/
theorem bijPrefixExtCNF_width_le (m : Nat) :
    ∀ c ∈ bijPrefixExtCNF m, c.length ≤ 3 := by
  intro c hc
  dsimp only [bijPrefixExtCNF] at hc
  split_ifs at hc with hm0
  · obtain rfl := List.mem_singleton.mp hc; exact Nat.zero_le 3
  · rcases List.mem_append.mp hc with hrow | hcol
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hrow
      exact prefixDisjointChainClauses_width_le _ _ c hi
    · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hcol
      exact prefixDisjointChainClauses_width_le _ _ c hj

private theorem length_flatMap_le_bik {α β : Type} (f : α → List β) (k : Nat) (l : List α)
    (hf : ∀ x ∈ l, (f x).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := hf x List.mem_cons_self
      have h2 := ih fun y hy => hf y (List.mem_cons_of_mem x hy)
      rw [Nat.add_mul, Nat.one_mul]
      omega

private theorem cnfSize_le_of_width_bik {N : Nat} (W : Nat) (cnf : CNF N)
    (hw : ∀ c ∈ cnf, c.length ≤ W) : cnfSize cnf ≤ cnf.length * (W + 1) := by
  induction cnf with
  | nil => simp [cnfSize]
  | cons c cs ih =>
      have hc := hw c List.mem_cons_self
      have hcs := ih fun d hd => hw d (List.mem_cons_of_mem c hd)
      dsimp only [cnfSize, List.length_cons] at hcs ⊢
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Literal-weighted `cnfSize` upper bound for `bijPrefixExtCNF m`:
`cnfSize (bijPrefixExtCNF m) ≤ 40 * (m + 2) ^ 2`. -/
theorem bijPrefixExtCNF_cnfSize_le (m : Nat) :
    cnfSize (bijPrefixExtCNF m) ≤ 40 * (m + 2) ^ 2 := by
  dsimp only [bijPrefixExtCNF]
  split_ifs with hm0
  · subst hm0; simp [cnfSize]
  · have hlen_row : ∀ i ∈ List.finRange (m + 1), (bijRowChainClauses m i).length ≤ 4 * m + 3 :=
      fun i _ => by
        dsimp only [bijRowChainClauses]
        have h := prefixDisjointChainClauses_length_le
          ((List.finRange m).map (bijExtEdgeVar m i))
          ((List.finRange m).map (bijExtRowPrefVar m i))
        simp only [List.length_map, List.length_finRange] at h
        exact h
    have hlen_col : ∀ j ∈ List.finRange m, (bijColChainClauses m j).length ≤ 4 * m + 7 :=
      fun j _ => by
        dsimp only [bijColChainClauses]
        have h := prefixDisjointChainClauses_length_le
          ((List.finRange (m + 1)).map fun i => bijExtEdgeVar m i j)
          ((List.finRange (m + 1)).map (bijExtColPrefVar m j))
        simp only [List.length_map, List.length_finRange] at h
        omega
    have hr := length_flatMap_le_bik (bijRowChainClauses m) (4 * m + 3) (List.finRange (m + 1))
      hlen_row
    have hc := length_flatMap_le_bik (bijColChainClauses m) (4 * m + 7) (List.finRange m) hlen_col
    rw [List.length_finRange] at hr hc
    have hw : ∀ c ∈ ((List.finRange (m + 1)).flatMap (bijRowChainClauses m) ++
        (List.finRange m).flatMap (bijColChainClauses m)), c.length ≤ 3 := by
      intro c hcm
      have hc' : c ∈ bijPrefixExtCNF m := by
        dsimp only [bijPrefixExtCNF]
        simpa only [hm0, ↓reduceIte] using hcm
      exact bijPrefixExtCNF_width_le m c hc'
    have hcs := cnfSize_le_of_width_bik 3 _ hw
    have htot_len :
        ((List.finRange (m + 1)).flatMap (bijRowChainClauses m) ++
          (List.finRange m).flatMap (bijColChainClauses m)).length ≤
        10 * (m + 2) ^ 2 := by
      rw [List.length_append]
      nlinarith
    have hmul :
        ((List.finRange (m + 1)).flatMap (bijRowChainClauses m) ++
          (List.finRange m).flatMap (bijColChainClauses m)).length * (3 + 1) ≤
        40 * (m + 2) ^ 2 := by
      omega
    exact le_trans hcs hmul

/-! ### Part 2A: All-Ring Constant-Degree (`≤ 3`) Nullstellensatz Refutation of `bijPrefixExtCNF m` -/

private def chainStepMults (R : Type) [CommRing R] {N : Nat} :
    Fin N → List (Fin N × Fin N) → List (SparsePoly R N)
  | _, [] => []
  | _, (_, c) :: rest =>
      [[(1, [])], [(1, [])], [(-1, [])], [(1, [c])]] ++ chainStepMults R c rest

private def prefixChainMults (R : Type) [CommRing R] {N : Nat} :
    List (Fin N) → List (Fin N) → List (SparsePoly R N)
  | _ :: us, q0 :: qs =>
      [[(1, [])], [(-1, [])]] ++ chainStepMults R q0 (us.zip qs) ++ [[(-1, [])]]
  | _, _ => []

private def sparsePolyNegList {R : Type} [CommRing R] {N : Nat} (ps : List (SparsePoly R N)) :
    List (SparsePoly R N) :=
  ps.map fun p => p.map fun (r, mon) => (-r, mon)

private theorem chainStepMults_length (R : Type) [CommRing R] {N : Nat} (a : Fin N)
    (pairs : List (Fin N × Fin N)) :
    (chainStepMults R a pairs).length = (chainStepsFrom a pairs).length := by
  induction pairs generalizing a with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨b, c⟩
      simp only [chainStepMults, chainStepsFrom, List.length_append, List.length_cons,
        List.length_nil, ih c]

private theorem prefixChainMults_length (R : Type) [CommRing R] {N : Nat}
    (xs ps : List (Fin N)) :
    (prefixChainMults R xs ps).length = (prefixDisjointChainClauses xs ps).length := by
  cases xs with
  | nil => rfl
  | cons u0 us =>
      cases ps with
      | nil => rfl
      | cons q0 qs =>
          simp only [prefixChainMults, prefixDisjointChainClauses, List.length_append,
            List.length_cons, List.length_nil, chainStepMults_length]

private theorem chainStepMults_symbolSize_le (R : Type) [CommRing R] {N : Nat} (a : Fin N)
    (pairs : List (Fin N × Fin N)) :
    ∀ p ∈ chainStepMults R a pairs, p.symbolSize ≤ 2 := by
  induction pairs generalizing a with
  | nil => intro p hp; cases hp
  | cons q rest ih =>
      rcases q with ⟨b, c⟩
      intro p hp
      simp only [chainStepMults, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (rfl | rfl | rfl | rfl) | hrest
      · simp [SparsePoly.symbolSize]
      · simp [SparsePoly.symbolSize]
      · simp [SparsePoly.symbolSize]
      · simp [SparsePoly.symbolSize]
      · exact ih c p hrest

private theorem prefixChainMults_symbolSize_le (R : Type) [CommRing R] {N : Nat}
    (xs ps : List (Fin N)) :
    ∀ p ∈ prefixChainMults R xs ps, p.symbolSize ≤ 2 := by
  cases xs with
  | nil => intro p hp; cases hp
  | cons u0 us =>
      cases ps with
      | nil => intro p hp; cases hp
      | cons q0 qs =>
          intro p hp
          simp only [prefixChainMults, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false] at hp
          rcases hp with ((rfl | rfl) | hstep) | rfl
          · simp [SparsePoly.symbolSize]
          · simp [SparsePoly.symbolSize]
          · exact chainStepMults_symbolSize_le R q0 (us.zip qs) p hstep
          · simp [SparsePoly.symbolSize]

private theorem sparsePolyNegList_symbolSize {R : Type} [CommRing R] {N : Nat}
    (p : SparsePoly R N) :
    SparsePoly.symbolSize (p.map fun (r, mon) => (-r, mon)) = SparsePoly.symbolSize p := by
  dsimp only [SparsePoly.symbolSize]
  induction p with
  | nil => rfl
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, ih]

private theorem sparsePolyNeg_evalHom {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (ι : R →+* S) (x : Fin N → S) (p : SparsePoly R N) :
    SparsePoly.evalHom ι (p.map fun (r, mon) => (-r, mon)) x = -(SparsePoly.evalHom ι p x) := by
  induction p with
  | nil => simp [SparsePoly.evalHom]
  | cons t ts ih =>
      rcases t with ⟨r, mon⟩
      simp only [SparsePoly.evalHom, List.map_cons, List.sum_cons] at ih ⊢
      rw [map_neg, ih]
      ring

private theorem zipWith_append_bik {α β γ : Type} (f : α → β → γ) :
    ∀ (xs₁ xs₂ : List α) (ys₁ ys₂ : List β),
      xs₁.length = ys₁.length →
      (xs₁ ++ xs₂).zipWith f (ys₁ ++ ys₂) = xs₁.zipWith f ys₁ ++ xs₂.zipWith f ys₂
  | [], xs₂, [], ys₂, _ => rfl
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h
  | x :: xs₁, xs₂, y :: ys₁, ys₂, h => by
      simp only [List.cons_append, List.zipWith_cons_cons,
        zipWith_append_bik f xs₁ xs₂ ys₁ ys₂ (Nat.succ.inj h)]

private theorem sum_zipWith_flatMap_bik {α β γ : Type} {S : Type} [AddCommMonoid S]
    (f : β → γ → S) (F : α → List β) (G : α → List γ)
    (hlen : ∀ a, (F a).length = (G a).length) :
    ∀ (ls : List α),
      ((ls.flatMap F).zipWith f (ls.flatMap G)).sum =
        (ls.map fun a => ((F a).zipWith f (G a)).sum).sum
  | [] => rfl
  | a :: ls => by
      simp only [List.flatMap_cons, zipWith_append_bik f (F a) (ls.flatMap F) (G a) (ls.flatMap G)
        (hlen a), List.sum_append, List.map_cons, List.sum_cons,
        sum_zipWith_flatMap_bik f F G hlen ls]

private theorem list_map_finRange_zipWith_eq_bik {α β γ : Type} (f : α → β → γ)
    (xs : List α) (ys : List β) (h : xs.length = ys.length) :
    (List.finRange ys.length).map
        (fun j => f (xs[j.val]'(by rw [h]; exact j.isLt)) (ys[j.val]'j.isLt)) =
      xs.zipWith f ys := by
  refine List.ext_getElem (by simp [h]) fun k hk1 hk2 => ?_
  simp only [List.length_map, List.length_finRange] at hk1
  simp only [List.getElem_map, List.getElem_finRange, List.getElem_zipWith, Fin.val_cast]

private theorem sum_map_zipWith_neg_bik {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (ι : R →+* S) (x : Fin N → S) :
    ∀ (l : List (SparsePoly R N)) (cl : CNF N),
      ((l.map fun p => p.map fun (r, mon) => (-r, mon)).zipWith
        (fun p c => SparsePoly.evalHom ι p x * (clauseToCircuit R c).evalHom ι x) cl).sum =
      -((l.zipWith (fun p c => SparsePoly.evalHom ι p x * (clauseToCircuit R c).evalHom ι x)
        cl).sum)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | p :: l, c :: cl => by
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons,
        sparsePolyNeg_evalHom, sum_map_zipWith_neg_bik ι x l cl]
      ring

private theorem chainStepsFrom_eval_sum {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (ι : R →+* S) (x : Fin N → S) :
    ∀ (a : Fin N) (pairs : List (Fin N × Fin N)),
      ((chainStepMults R a pairs).zipWith
        (fun p c => SparsePoly.evalHom ι p x * (clauseToCircuit R c).evalHom ι x)
        (chainStepsFrom a pairs)).sum =
      x a + (pairs.map fun q => x q.1).sum - x (chainLast a pairs)
  | a, [] => by simp [chainStepMults, chainStepsFrom, chainLast]
  | a, (b, c) :: rest => by
      have ih := chainStepsFrom_eval_sum ι x c rest
      let ms : List (SparsePoly R N) := [[(1, [])], [(1, [])], [(-1, [])], [(1, [c])]]
      let cs : CNF N :=
        [[⟨a, false⟩, ⟨c, true⟩], [⟨b, false⟩, ⟨c, true⟩],
         [⟨a, true⟩, ⟨b, true⟩, ⟨c, false⟩], [⟨a, false⟩, ⟨b, false⟩]]
      have hlen : ms.length = cs.length := rfl
      dsimp only [chainStepMults, chainStepsFrom, chainLast]
      rw [zipWith_append_bik _ ms _ cs _ hlen, List.sum_append, ih]
      simp only [ms, cs, List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons,
        List.sum_nil, List.map_cons, List.map_nil, evalHom_clauseToCircuit, SparsePoly.evalHom,
        map_one, map_neg, List.prod_cons, List.prod_nil, Bool.false_eq_true, ↓reduceIte]
      ring

private theorem map_fst_zip_eq_bik {α : Type} :
    ∀ (xs ys : List α), xs.length = ys.length → (xs.zip ys).map Prod.fst = xs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, _ :: ys, h => by
      simp only [List.zip_cons_cons, List.map_cons,
        map_fst_zip_eq_bik xs ys (Nat.succ.inj h)]

private theorem prefixChainMults_eval_sum {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (ι : R →+* S) (x : Fin N → S) (xs ps : List (Fin N))
    (hne : 0 < xs.length) (hlen : xs.length = ps.length) :
    ((prefixChainMults R xs ps).zipWith
      (fun p c => SparsePoly.evalHom ι p x * (clauseToCircuit R c).evalHom ι x)
      (prefixDisjointChainClauses xs ps)).sum =
    (xs.map x).sum - 1 := by
  cases xs with
  | nil => cases hne
  | cons u0 us =>
      cases ps with
      | nil => simp at hlen
      | cons q0 qs =>
          have hus : us.length = qs.length := Nat.succ.inj hlen
          let bms : List (SparsePoly R N) := [[(1, [])], [(-1, [])]]
          let bcs : CNF N := [[⟨u0, false⟩, ⟨q0, true⟩], [⟨u0, true⟩, ⟨q0, false⟩]]
          have hbase_len : bms.length = bcs.length := rfl
          have hstep_len : (chainStepMults R q0 (us.zip qs)).length =
              (chainStepsFrom q0 (us.zip qs)).length := chainStepMults_length R q0 (us.zip qs)
          have hpref_len :
              (bms ++ chainStepMults R q0 (us.zip qs)).length =
              (bcs ++ chainStepsFrom q0 (us.zip qs)).length := by
            simp only [List.length_append, hbase_len, hstep_len]
          dsimp only [prefixChainMults, prefixDisjointChainClauses]
          rw [zipWith_append_bik _ _ _ _ _ hpref_len,
            zipWith_append_bik _ bms _ bcs _ hbase_len,
            List.sum_append, List.sum_append, chainStepsFrom_eval_sum ι x q0 (us.zip qs)]
          have hfst : ((us.zip qs).map fun q => x q.1) = us.map x := by
            have hz := congrArg (List.map x) (map_fst_zip_eq_bik us qs hus)
            simpa [List.map_map, Function.comp_def] using hz
          rw [hfst]
          simp only [bms, bcs, List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons,
            List.sum_nil, List.map_cons, List.map_nil, evalHom_clauseToCircuit, SparsePoly.evalHom,
            map_one, map_neg, List.prod_cons, List.prod_nil, Bool.false_eq_true, ↓reduceIte]
          ring

private theorem sum_finRange_matrix_swap {S : Type} [AddCommMonoid S] (a b : Nat)
    (f : Fin a → Fin b → S) :
    ((List.finRange a).map fun i => ((List.finRange b).map fun j => f i j).sum).sum =
      ((List.finRange b).map fun j => ((List.finRange a).map fun i => f i j).sum).sum := by
  have h1 : ∀ (k : Nat) (g : Fin k → S),
      ((List.finRange k).map g).sum = ∑ x : Fin k, g x := fun k g => by
    rw [Fin.sum_univ_def]
  rw [h1 a (fun i => ((List.finRange b).map fun j => f i j).sum),
    h1 b (fun j => ((List.finRange a).map fun i => f i j).sum)]
  simp only [h1]
  exact Finset.sum_comm

private def bijExtAxPolys (R : Type) [CommRing R] (m : Nat) : List (SparsePoly R (bijExtN m)) :=
  if m = 0 then [[(1, [])]]
  else
    (List.finRange (m + 1)).flatMap
        (fun i =>
          sparsePolyNegList
            (prefixChainMults R ((List.finRange m).map (bijExtEdgeVar m i))
              ((List.finRange m).map (bijExtRowPrefVar m i)))) ++
      (List.finRange m).flatMap
        (fun j =>
          prefixChainMults R ((List.finRange (m + 1)).map fun i => bijExtEdgeVar m i j)
            ((List.finRange (m + 1)).map (bijExtColPrefVar m j)))

private theorem bijExtAxPolys_len (R : Type) [CommRing R] (m : Nat) :
    (bijExtAxPolys R m).length = (bijPrefixExtCNF m).length := by
  dsimp only [bijExtAxPolys, bijPrefixExtCNF]
  split_ifs with hm0
  · rfl
  · simp only [List.length_append, List.length_flatMap]
    congr 1
    · congr 2; funext i
      dsimp only [sparsePolyNegList, bijRowChainClauses]
      rw [List.length_map, prefixChainMults_length]
    · congr 2; funext j
      dsimp only [bijColChainClauses]
      exact prefixChainMults_length R _ _

/-- Constructive Nullstellensatz refutation of `bijPrefixExtCNF m` over *any* commutative ring `R`,
with degree at most `3` and zero Boolean axioms (`boolPolys := fun _ => []`). -/
noncomputable def bijPrefixExt_nsProof (R : Type) [CommRing R] (m : Nat) :
    NSProof R (cnfToPolySystem R (bijPrefixExtCNF m)) where
  axPolys := bijExtAxPolys R m
  axLen := by rw [bijExtAxPolys_len]; simp [cnfToPolySystem]
  boolPolys _ := []
  sum_eq_one := by
    intro S _ ι x
    have hzero : ((List.finRange (bijExtN m)).map fun i =>
        SparsePoly.evalHom ι ([] : SparsePoly R (bijExtN m)) x * (x i ^ 2 - x i)).sum = 0 := by
      have h0 : ∀ l : List (Fin (bijExtN m)),
          (l.map fun i => SparsePoly.evalHom ι ([] : SparsePoly R (bijExtN m)) x *
            (x i ^ 2 - x i)).sum = 0 := by
        intro l; induction l <;> simp [SparsePoly.evalHom, *]
      exact h0 _
    rw [hzero, add_zero]
    have hflat :
        ((List.finRange (cnfToPolySystem R (bijPrefixExtCNF m)).length).map fun j =>
          let ax := bijExtAxPolys R m
          let sys := cnfToPolySystem R (bijPrefixExtCNF m)
          SparsePoly.evalHom ι (ax[j.val]'(by
              dsimp only [ax]
              rw [bijExtAxPolys_len]
              simpa only [cnfToPolySystem, List.length_map] using j.isLt)) x *
            (sys[j.val]'j.isLt).evalHom ι x).sum =
        ((bijExtAxPolys R m).zipWith
          (fun p c => SparsePoly.evalHom ι p x * (clauseToCircuit R c).evalHom ι x)
          (bijPrefixExtCNF m)).sum := by
      have hlen : (bijExtAxPolys R m).length = (cnfToPolySystem R (bijPrefixExtCNF m)).length := by
        rw [bijExtAxPolys_len]; simp [cnfToPolySystem]
      have hz := list_map_finRange_zipWith_eq_bik
        (fun (p : SparsePoly R (bijExtN m)) (C : IdealProofSystem.AlgCircuit R (bijExtN m)) =>
          SparsePoly.evalHom ι p x * C.evalHom ι x)
        (bijExtAxPolys R m) (cnfToPolySystem R (bijPrefixExtCNF m)) hlen
      rw [hz]
      congr 1
      dsimp only [cnfToPolySystem]
      have hz2 : ∀ (ps : List (SparsePoly R (bijExtN m))) (cs : CNF (bijExtN m)),
          ps.zipWith (fun p C => SparsePoly.evalHom ι p x * C.evalHom ι x)
            (cs.map (clauseToCircuit R)) =
          ps.zipWith (fun p c => SparsePoly.evalHom ι p x * (clauseToCircuit R c).evalHom ι x) cs := by
        intro ps cs
        induction ps generalizing cs with
        | nil => cases cs <;> rfl
        | cons p ps ih =>
            cases cs with
            | nil => rfl
            | cons c cs => simp [ih cs]
      exact hz2 (bijExtAxPolys R m) (bijPrefixExtCNF m)
    rw [hflat]
    dsimp only [bijExtAxPolys, bijPrefixExtCNF]
    split_ifs with hm0
    · subst hm0
      simp [SparsePoly.evalHom, evalHom_clauseToCircuit]
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have hrow_len : ∀ i : Fin (m + 1),
          (sparsePolyNegList (prefixChainMults R
            ((List.finRange m).map (bijExtEdgeVar m i))
            ((List.finRange m).map (bijExtRowPrefVar m i)))).length =
          (bijRowChainClauses m i).length := fun i => by
        dsimp only [sparsePolyNegList, bijRowChainClauses]
        rw [List.length_map, prefixChainMults_length]
      have hcol_len : ∀ j : Fin m,
          (prefixChainMults R
            ((List.finRange (m + 1)).map fun i => bijExtEdgeVar m i j)
            ((List.finRange (m + 1)).map (bijExtColPrefVar m j))).length =
          (bijColChainClauses m j).length := fun j =>
        prefixChainMults_length R _ _
      have hrows_len :
          ((List.finRange (m + 1)).flatMap fun i =>
            sparsePolyNegList (prefixChainMults R
              ((List.finRange m).map (bijExtEdgeVar m i))
              ((List.finRange m).map (bijExtRowPrefVar m i)))).length =
          ((List.finRange (m + 1)).flatMap (bijRowChainClauses m)).length := by
        simp only [List.length_flatMap]
        congr 2; funext i; exact hrow_len i
      rw [zipWith_append_bik _ _ _ _ _ hrows_len, List.sum_append,
        sum_zipWith_flatMap_bik _ _ _ hrow_len, sum_zipWith_flatMap_bik _ _ _ hcol_len]
      have hrow_sum : ∀ i : Fin (m + 1),
          ((sparsePolyNegList (prefixChainMults R
            ((List.finRange m).map (bijExtEdgeVar m i))
            ((List.finRange m).map (bijExtRowPrefVar m i)))).zipWith
            (fun p c => SparsePoly.evalHom ι p x * (clauseToCircuit R c).evalHom ι x)
            (bijRowChainClauses m i)).sum =
          1 - ((List.finRange m).map fun j => x (bijExtEdgeVar m i j)).sum := by
        intro i
        dsimp only [sparsePolyNegList, bijRowChainClauses]
        rw [sum_map_zipWith_neg_bik ι x,
          prefixChainMults_eval_sum ι x _ _ (by simp [hm_pos]) (by simp)]
        rw [List.map_map]; dsimp only [Function.comp_def]; ring
      have hcol_sum : ∀ j : Fin m,
          ((prefixChainMults R
            ((List.finRange (m + 1)).map fun i => bijExtEdgeVar m i j)
            ((List.finRange (m + 1)).map (bijExtColPrefVar m j))).zipWith
            (fun p c => SparsePoly.evalHom ι p x * (clauseToCircuit R c).evalHom ι x)
            (bijColChainClauses m j)).sum =
          ((List.finRange (m + 1)).map fun i => x (bijExtEdgeVar m i j)).sum - 1 := by
        intro j
        dsimp only [bijColChainClauses]
        rw [prefixChainMults_eval_sum ι x _ _ (by simp) (by simp), List.map_map]
        rfl
      have hr :
          ((List.finRange (m + 1)).map fun i =>
            ((sparsePolyNegList (prefixChainMults R
              ((List.finRange m).map (bijExtEdgeVar m i))
              ((List.finRange m).map (bijExtRowPrefVar m i)))).zipWith
              (fun p c => SparsePoly.evalHom ι p x * (clauseToCircuit R c).evalHom ι x)
              (bijRowChainClauses m i)).sum).sum =
          ((m + 1 : Nat) : S) -
            ((List.finRange (m + 1)).map fun i =>
              ((List.finRange m).map fun j => x (bijExtEdgeVar m i j)).sum).sum := by
        have hcong : ((List.finRange (m + 1)).map fun i =>
            ((sparsePolyNegList (prefixChainMults R
              ((List.finRange m).map (bijExtEdgeVar m i))
              ((List.finRange m).map (bijExtRowPrefVar m i)))).zipWith
              (fun p c => SparsePoly.evalHom ι p x * (clauseToCircuit R c).evalHom ι x)
              (bijRowChainClauses m i)).sum) =
            (List.finRange (m + 1)).map
              (fun i => 1 - ((List.finRange m).map fun j => x (bijExtEdgeVar m i j)).sum) := by
          congr 1; funext i; exact hrow_sum i
        rw [hcong]
        have hdiff : ∀ (xs ys : List S), xs.length = ys.length →
            (xs.zipWith (fun a b => a - b) ys).sum = xs.sum - ys.sum := by
          intro xs ys h
          induction xs generalizing ys with
          | nil => cases ys with | nil => simp | cons _ _ => simp at h
          | cons a xs ih =>
              cases ys with
              | nil => simp at h
              | cons b ys =>
                  simp only [List.zipWith_cons_cons, List.sum_cons, ih ys (Nat.succ.inj h)]
                  ring
        have hmap_eq : (List.finRange (m + 1)).map
            (fun i => (1 : S) - ((List.finRange m).map fun j => x (bijExtEdgeVar m i j)).sum) =
            ((List.finRange (m + 1)).map (fun _ => (1 : S))).zipWith (fun a b => a - b)
              ((List.finRange (m + 1)).map
                fun i => ((List.finRange m).map fun j => x (bijExtEdgeVar m i j)).sum) := by
          refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
          simp
        rw [hmap_eq, hdiff _ _ (by simp)]
        have hones : ((List.finRange (m + 1)).map fun _ : Fin (m + 1) => (1 : S)).sum =
            ((m + 1 : Nat) : S) := by
          have hcard : (List.finRange (m + 1)).length = m + 1 := List.length_finRange
          have hsum_const : ∀ l : List (Fin (m + 1)), (l.map fun _ => (1 : S)).sum = (l.length : S) :=
            fun l => by
              induction l with
              | nil => simp
              | cons _ _ ih =>
                  simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
                    Nat.cast_one, ih]
                  ring
          rw [hsum_const, hcard]
        rw [hones]
      have hc :
          ((List.finRange m).map fun j =>
            ((prefixChainMults R
              ((List.finRange (m + 1)).map fun i => bijExtEdgeVar m i j)
              ((List.finRange (m + 1)).map (bijExtColPrefVar m j))).zipWith
              (fun p c => SparsePoly.evalHom ι p x * (clauseToCircuit R c).evalHom ι x)
              (bijColChainClauses m j)).sum).sum =
          ((List.finRange m).map fun j =>
            ((List.finRange (m + 1)).map fun i => x (bijExtEdgeVar m i j)).sum).sum - (m : S) := by
        have hcong : ((List.finRange m).map fun j =>
            ((prefixChainMults R
              ((List.finRange (m + 1)).map fun i => bijExtEdgeVar m i j)
              ((List.finRange (m + 1)).map (bijExtColPrefVar m j))).zipWith
              (fun p c => SparsePoly.evalHom ι p x * (clauseToCircuit R c).evalHom ι x)
              (bijColChainClauses m j)).sum) =
            (List.finRange m).map
              (fun j => ((List.finRange (m + 1)).map fun i => x (bijExtEdgeVar m i j)).sum - 1) := by
          congr 1; funext j; exact hcol_sum j
        rw [hcong]
        have hdiff : ∀ (xs ys : List S), xs.length = ys.length →
            (xs.zipWith (fun a b => a - b) ys).sum = xs.sum - ys.sum := by
          intro xs ys h
          induction xs generalizing ys with
          | nil => cases ys with | nil => simp | cons _ _ => simp at h
          | cons a xs ih =>
              cases ys with
              | nil => simp at h
              | cons b ys =>
                  simp only [List.zipWith_cons_cons, List.sum_cons, ih ys (Nat.succ.inj h)]
                  ring
        have hmap_eq : (List.finRange m).map
            (fun j => ((List.finRange (m + 1)).map fun i => x (bijExtEdgeVar m i j)).sum - (1 : S)) =
            ((List.finRange m).map
              fun j => ((List.finRange (m + 1)).map fun i => x (bijExtEdgeVar m i j)).sum).zipWith
              (fun a b => a - b) ((List.finRange m).map (fun _ => (1 : S))) := by
          refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
          simp
        rw [hmap_eq, hdiff _ _ (by simp)]
        have hones : ((List.finRange m).map fun _ : Fin m => (1 : S)).sum = (m : S) := by
          have hcard : (List.finRange m).length = m := List.length_finRange
          have hsum_const : ∀ l : List (Fin m), (l.map fun _ => (1 : S)).sum = (l.length : S) :=
            fun l => by
              induction l with
              | nil => simp
              | cons _ _ ih =>
                  simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
                    Nat.cast_one, ih]
                  ring
          rw [hsum_const, hcard]
        rw [hones]
      rw [hr, hc, sum_finRange_matrix_swap (m + 1) m (fun i j => x (bijExtEdgeVar m i j))]
      push_cast
      ring

private theorem sum_map_le_const_bik {α : Type} (f : α → Nat) (C : Nat) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ C) → (l.map f).sum ≤ l.length * C
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
      have h1 := h x List.mem_cons_self
      have h2 := sum_map_le_const_bik f C xs fun y hy => h y (List.mem_cons_of_mem x hy)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Size bound for `bijPrefixExt_nsProof R m`: total monomial symbol size at most
`35 * (m + 2) ^ 2` uniformly across all commutative rings `R`. -/
theorem bijPrefixExt_nsProof_size_le (R : Type) [CommRing R] (m : Nat) :
    (bijPrefixExt_nsProof R m).size ≤ 35 * (m + 2) ^ 2 := by
  dsimp only [NSProof.size, bijPrefixExt_nsProof]
  have hbool : ((List.finRange (bijExtN m)).map fun _ : Fin (bijExtN m) =>
      SparsePoly.symbolSize ([] : SparsePoly R (bijExtN m))).sum = 0 := by
    have h0 : ∀ l : List (Fin (bijExtN m)),
        (l.map fun _ => SparsePoly.symbolSize ([] : SparsePoly R (bijExtN m))).sum = 0 := by
      intro l; induction l <;> simp [SparsePoly.symbolSize, *]
    exact h0 _
  rw [hbool]
  have hax_sz : ∀ p ∈ bijExtAxPolys R m, p.symbolSize ≤ 2 := by
    intro p hp
    dsimp only [bijExtAxPolys] at hp
    split_ifs at hp with hm0
    · obtain rfl := List.mem_singleton.mp hp
      simp [SparsePoly.symbolSize]
    · rcases List.mem_append.mp hp with hrow | hcol
      · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hrow
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hi
        rw [sparsePolyNegList_symbolSize (R := R)]
        exact prefixChainMults_symbolSize_le R _ _ q hq
      · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hcol
        exact prefixChainMults_symbolSize_le R _ _ p hj
  have hax_sum : ((bijExtAxPolys R m).map SparsePoly.symbolSize).sum ≤
      (bijExtAxPolys R m).length * 2 :=
    sum_map_le_const_bik SparsePoly.symbolSize 2 (bijExtAxPolys R m) hax_sz
  have hcnf_len : (bijPrefixExtCNF m).length ≤ 10 * (m + 2) ^ 2 := by
    dsimp only [bijPrefixExtCNF]
    split_ifs with hm0
    · simp; nlinarith
    · have hlen_row : ∀ i ∈ List.finRange (m + 1), (bijRowChainClauses m i).length ≤ 4 * m + 3 :=
        fun i _ => by
          dsimp only [bijRowChainClauses]
          have h := prefixDisjointChainClauses_length_le
            ((List.finRange m).map (bijExtEdgeVar m i))
            ((List.finRange m).map (bijExtRowPrefVar m i))
          simp only [List.length_map, List.length_finRange] at h
          exact h
      have hlen_col : ∀ j ∈ List.finRange m, (bijColChainClauses m j).length ≤ 4 * m + 7 :=
        fun j _ => by
          dsimp only [bijColChainClauses]
          have h := prefixDisjointChainClauses_length_le
            ((List.finRange (m + 1)).map fun i => bijExtEdgeVar m i j)
            ((List.finRange (m + 1)).map (bijExtColPrefVar m j))
          simp only [List.length_map, List.length_finRange] at h
          omega
      have hr := length_flatMap_le_bik (bijRowChainClauses m) (4 * m + 3) (List.finRange (m + 1))
        hlen_row
      have hc := length_flatMap_le_bik (bijColChainClauses m) (4 * m + 7) (List.finRange m)
        hlen_col
      rw [List.length_finRange] at hr hc
      rw [List.length_append]
      nlinarith
  have hc_len : (cnfToPolySystem R (bijPrefixExtCNF m)).length ≤ 10 * (m + 2) ^ 2 := by
    simpa [cnfToPolySystem] using hcnf_len
  have hax_len : (bijExtAxPolys R m).length ≤ 10 * (m + 2) ^ 2 := by
    rw [bijExtAxPolys_len]; exact hcnf_len
  have hax_bound : ((bijExtAxPolys R m).map SparsePoly.symbolSize).sum ≤ 20 * (m + 2) ^ 2 :=
    le_trans hax_sum (by omega)
  have hvars : bijExtN m ≤ 3 * (m + 2) ^ 2 := by
    dsimp only [bijExtN]; nlinarith
  have hc1 : 1 ≤ (m + 2) ^ 2 := Nat.one_le_pow 2 (m + 2) (by omega)
  omega

/-- Every prefix-extension instance `bijPrefixExtCNF m` is unsatisfiable. -/
theorem bijPrefixExtCNF_unsat (m : Nat) : (bijPrefixExtCNF m).Unsatisfiable := by
  intro a
  exact (nsCNFSystem ℚ).sound (bijPrefixExt_nsProof ℚ m) a

/-- **All-Ring Algebraic Polynomial-Size Collapse for `bijPrefixExtCNF m`:**
for every nontrivial commutative ring `R`, `bijPrefixExtCNF m` admits polynomial-size
refutations in `NS_R`, `AlgNS_R`, `PC_R`, and `PCR_R` (with `O(m²)` explicit size in `NS_R`
and `AlgNS_R`). -/
theorem bijPrefixExt_algebraic_poly_all_rings (R : Type) [CommRing R] [Nontrivial R] :
    (∀ m : Nat, ∃ π : (nsCNFSystem R).Proof (bijPrefixExtCNF m),
      (nsCNFSystem R).size π ≤ 35 * (m + 2) ^ 2) ∧
    (∀ m : Nat, ∃ π : (algNSCNFSystem R).Proof (bijPrefixExtCNF m),
      (algNSCNFSystem R).size π ≤ 350 * (m + 2) ^ 2) ∧
    (∃ Cpc dpc : Nat, 1 ≤ dpc ∧ ∀ m : Nat,
      ∃ π : (pcCNFSystem R).Proof (bijPrefixExtCNF m),
        (pcCNFSystem R).size π ≤ Cpc * (m + 2) ^ dpc) ∧
    (∃ Cpcr dpcr : Nat, 1 ≤ dpcr ∧ ∀ m : Nat,
      ∃ π : (pcrCNFSystem R).Proof (bijPrefixExtCNF m),
        (pcrCNFSystem R).size π ≤ Cpcr * (m + 2) ^ dpcr) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    exact ⟨bijPrefixExt_nsProof R m, bijPrefixExt_nsProof_size_le R m⟩
  · intro m
    refine ⟨ns_to_algNS (bijPrefixExt_nsProof R m), ?_⟩
    have hns := bijPrefixExt_nsProof_size_le R m
    have hsz := ns_to_algNS_size_le (bijPrefixExt_nsProof R m) 3 (bijPrefixExtCNF_width_le m)
    have hp : (2 ^ 3 + 2) * (bijPrefixExt_nsProof R m).size ≤ 350 * (m + 2) ^ 2 := by omega
    exact le_trans hsz hp
  · obtain ⟨c, k, hsim⟩ := pc_p_simulates_algNS R
    refine ⟨c * (40 + 350 + 3 + 2) ^ k + 1, 2 * k + 1, by omega, fun m => ?_⟩
    obtain ⟨π_pc, hπ_pc⟩ := hsim (ns_to_algNS (bijPrefixExt_nsProof R m))
    refine ⟨π_pc, ?_⟩
    have hcs := bijPrefixExtCNF_cnfSize_le m
    have hans : (algNSCNFSystem R).size (ns_to_algNS (bijPrefixExt_nsProof R m)) ≤
        350 * (m + 2) ^ 2 := by
      dsimp only [algNSCNFSystem]
      have hsz := ns_to_algNS_size_le (bijPrefixExt_nsProof R m) 3 (bijPrefixExtCNF_width_le m)
      have hns := bijPrefixExt_nsProof_size_le R m
      omega
    have hvars : bijExtN m ≤ 3 * (m + 2) ^ 2 := by dsimp only [bijExtN]; nlinarith
    have harg : (algNSCNFSystem R).size (ns_to_algNS (bijPrefixExt_nsProof R m)) +
        cnfSize (bijPrefixExtCNF m) + bijExtN m + 2 ≤
        (40 + 350 + 3 + 2) * (m + 2) ^ 2 := by
      have h1 : 1 ≤ (m + 2) ^ 2 := Nat.one_le_pow 2 (m + 2) (by omega)
      omega
    have hpow : ((algNSCNFSystem R).size (ns_to_algNS (bijPrefixExt_nsProof R m)) +
        cnfSize (bijPrefixExtCNF m) + bijExtN m + 2) ^ k ≤
        ((40 + 350 + 3 + 2) * (m + 2) ^ 2) ^ k := Nat.pow_le_pow_left harg k
    have h2k : ((40 + 350 + 3 + 2) * (m + 2) ^ 2) ^ k ≤
        (40 + 350 + 3 + 2) ^ k * (m + 2) ^ (2 * k + 1) := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    calc (pcCNFSystem R).size π_pc
        ≤ c * ((algNSCNFSystem R).size (ns_to_algNS (bijPrefixExt_nsProof R m)) +
            cnfSize (bijPrefixExtCNF m) + bijExtN m + 2) ^ k := hπ_pc
      _ ≤ c * ((40 + 350 + 3 + 2) ^ k * (m + 2) ^ (2 * k + 1)) :=
            Nat.mul_le_mul_left c (le_trans hpow h2k)
      _ ≤ (c * (40 + 350 + 3 + 2) ^ k + 1) * (m + 2) ^ (2 * k + 1) := by
            rw [← Nat.mul_assoc]
            exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  · obtain ⟨c, k, hsim⟩ := pcr_p_simulates_algNS R
    refine ⟨c * (40 + 350 + 3 + 2) ^ k + 1, 2 * k + 1, by omega, fun m => ?_⟩
    obtain ⟨π_pcr, hπ_pcr⟩ := hsim (ns_to_algNS (bijPrefixExt_nsProof R m))
    refine ⟨π_pcr, ?_⟩
    have hcs := bijPrefixExtCNF_cnfSize_le m
    have hans : (algNSCNFSystem R).size (ns_to_algNS (bijPrefixExt_nsProof R m)) ≤
        350 * (m + 2) ^ 2 := by
      dsimp only [algNSCNFSystem]
      have hsz := ns_to_algNS_size_le (bijPrefixExt_nsProof R m) 3 (bijPrefixExtCNF_width_le m)
      have hns := bijPrefixExt_nsProof_size_le R m
      omega
    have hvars : bijExtN m ≤ 3 * (m + 2) ^ 2 := by dsimp only [bijExtN]; nlinarith
    have harg : (algNSCNFSystem R).size (ns_to_algNS (bijPrefixExt_nsProof R m)) +
        cnfSize (bijPrefixExtCNF m) + bijExtN m + 2 ≤
        (40 + 350 + 3 + 2) * (m + 2) ^ 2 := by
      have h1 : 1 ≤ (m + 2) ^ 2 := Nat.one_le_pow 2 (m + 2) (by omega)
      omega
    have hpow : ((algNSCNFSystem R).size (ns_to_algNS (bijPrefixExt_nsProof R m)) +
        cnfSize (bijPrefixExtCNF m) + bijExtN m + 2) ^ k ≤
        ((40 + 350 + 3 + 2) * (m + 2) ^ 2) ^ k := Nat.pow_le_pow_left harg k
    have h2k : ((40 + 350 + 3 + 2) * (m + 2) ^ 2) ^ k ≤
        (40 + 350 + 3 + 2) ^ k * (m + 2) ^ (2 * k + 1) := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    calc (pcrCNFSystem R).size π_pcr
        ≤ c * ((algNSCNFSystem R).size (ns_to_algNS (bijPrefixExt_nsProof R m)) +
            cnfSize (bijPrefixExtCNF m) + bijExtN m + 2) ^ k := hπ_pcr
      _ ≤ c * ((40 + 350 + 3 + 2) ^ k * (m + 2) ^ (2 * k + 1)) :=
            Nat.mul_le_mul_left c (le_trans hpow h2k)
      _ ≤ (c * (40 + 350 + 3 + 2) ^ k + 1) * (m + 2) ^ (2 * k + 1) := by
            rw [← Nat.mul_assoc]
            exact Nat.mul_le_mul_right _ (Nat.le_succ _)

/-! ### Part 2B: `AC⁰`-Frege Pullback of `bijPrefixExtCNF m` to `bijectivePHPCNF m` -/

/-- Row prefix-OR formula `⋁_{j ≤ t} x_{i, j}` over `bijectivePHPCNF m`. -/
def bijRowPrefFormula (m : Nat) (i : Fin (m + 1)) (t : Nat) : AC02Formula ((m + 1) * m) :=
  .orList (((List.finRange m).take (t + 1)).map fun k => .var (phpVar m i k))

/-- Column prefix-OR formula `⋁_{i ≤ s} x_{i, j}` over `bijectivePHPCNF m`. -/
def bijColPrefFormula (m : Nat) (j : Fin m) (s : Nat) : AC02Formula ((m + 1) * m) :=
  .orList (((List.finRange (m + 1)).take (s + 1)).map fun k => .var (phpVar m k j))

private theorem div_lt_of_lt_mul_bik {k a b : Nat} (hk : k < a * b) (_hb : 0 < b) :
    k / b < a := by
  rcases Nat.lt_or_ge (k / b) a with hlt | hge
  · exact hlt
  · exfalso
    have hm := Nat.mul_le_mul_right b hge
    have hdm := Nat.div_add_mod k b
    rw [Nat.mul_comm] at hdm
    omega

/-- Depth-`1` propositional substitution mapping `bijExtN m` variables to their `bijectivePHPCNF m`
interpretations (edges to single literals, prefix variables to prefix-OR disjunctions). -/
def bijExtSubst (m : Nat) (v : Fin (bijExtN m)) : AC02Formula ((m + 1) * m) :=
  let S := (m + 1) * m
  if hv1 : v.val < S then .var ⟨v.val, hv1⟩
  else if hv2 : v.val < 2 * S then
    have hm_pos : 0 < m := by
      cases m with
      | zero => simp [S] at hv2
      | succ m' => exact Nat.succ_pos m'
    let off := v.val - S
    have hoff : off < (m + 1) * m := by omega
    bijRowPrefFormula m ⟨off / m, div_lt_of_lt_mul_bik hoff hm_pos⟩ (off % m)
  else
    have hm_pos : 0 < m := by
      cases m with
      | zero =>
          have hlt := v.isLt
          change v.val < 0 at hlt
          exact absurd hlt (Nat.not_lt_zero _)
      | succ m' => exact Nat.succ_pos m'
    let off := v.val - 2 * S
    have hoff : off < m * (m + 1) := by
      have hv : v.val < 3 * ((m + 1) * m) := by
        simpa only [bijExtN, Nat.mul_assoc] using v.isLt
      rw [Nat.mul_comm m (m + 1)]
      dsimp only [off, S] at hv ⊢
      omega
    bijColPrefFormula m ⟨off / (m + 1), div_lt_of_lt_mul_bik hoff (Nat.succ_pos m)⟩
      (off % (m + 1))

private theorem allNoXor_eq_all_bik {M : Nat} :
    ∀ fs : List (AC02Formula M),
      AC02Formula.hasNoXor.allNoXor fs = fs.all AC02Formula.hasNoXor
  | [] => rfl
  | _ :: fs => by simp only [AC02Formula.hasNoXor.allNoXor, List.all_cons, allNoXor_eq_all_bik fs]

private theorem maxDepth_le_iff_bik {M : Nat} :
    ∀ (fs : List (AC02Formula M)) (d : Nat),
      AC02Formula.depth.maxDepth fs ≤ d ↔ ∀ f ∈ fs, f.depth ≤ d
  | [], d => by simp [AC02Formula.depth.maxDepth]
  | f :: fs, d => by
      rw [AC02Formula.depth.maxDepth, Nat.max_le, maxDepth_le_iff_bik fs d]
      constructor
      · intro ⟨h1, h2⟩ g hg
        rcases List.mem_cons.mp hg with rfl | htail
        · exact h1
        · exact h2 g htail
      · intro h
        exact ⟨h f List.mem_cons_self, fun g hg => h g (List.mem_cons_of_mem f hg)⟩

private theorem sumSize_map_var_le_bik {M : Nat} (xs : List (Fin M)) :
    AC02Formula.size.sumSize (xs.map AC02Formula.var) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, AC02Formula.size.sumSize, AC02Formula.size, List.length_cons, ih]
      omega

private theorem sumSize_map_var_fn_le_bik {α : Type} {M : Nat} (f : α → Fin M) (xs : List α) :
    AC02Formula.size.sumSize (xs.map fun a => AC02Formula.var (f a)) = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.map_cons, AC02Formula.size.sumSize, AC02Formula.size, List.length_cons, ih]
      omega

private theorem bijRowPrefFormula_depth (m : Nat) (i : Fin (m + 1)) (t : Nat) :
    (bijRowPrefFormula m i t).depth ≤ 1 := by
  dsimp only [bijRowPrefFormula, AC02Formula.depth]
  have hm := (maxDepth_le_iff_bik
    (((List.finRange m).take (t + 1)).map fun k => .var (phpVar m i k)) 0).mpr fun f hf => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hf; rfl
  omega

private theorem bijColPrefFormula_depth (m : Nat) (j : Fin m) (s : Nat) :
    (bijColPrefFormula m j s).depth ≤ 1 := by
  dsimp only [bijColPrefFormula, AC02Formula.depth]
  have hm := (maxDepth_le_iff_bik
    (((List.finRange (m + 1)).take (s + 1)).map fun k => .var (phpVar m k j)) 0).mpr
    fun f hf => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hf; rfl
  omega

private theorem bijExtSubst_noXor (m : Nat) (v : Fin (bijExtN m)) :
    (bijExtSubst m v).hasNoXor = true := by
  dsimp only [bijExtSubst]
  split_ifs with hv1 hv2
  · rfl
  · dsimp only [bijRowPrefFormula, AC02Formula.hasNoXor]
    rw [allNoXor_eq_all_bik, List.all_map, List.all_eq_true]
    intro _ _; rfl
  · dsimp only [bijColPrefFormula, AC02Formula.hasNoXor]
    rw [allNoXor_eq_all_bik, List.all_map, List.all_eq_true]
    intro _ _; rfl

private theorem bijExtSubst_depth_le (m : Nat) (v : Fin (bijExtN m)) :
    (bijExtSubst m v).depth ≤ 1 := by
  dsimp only [bijExtSubst]
  split_ifs with hv1 hv2
  · simp [AC02Formula.depth]
  · exact bijRowPrefFormula_depth m _ _
  · exact bijColPrefFormula_depth m _ _

private theorem bijExtSubst_size_le (m : Nat) (v : Fin (bijExtN m)) :
    (bijExtSubst m v).size ≤ m + 2 := by
  dsimp only [bijExtSubst]
  split_ifs with hv1 hv2
  · simp [AC02Formula.size]
  · dsimp only [bijRowPrefFormula, AC02Formula.size]
    rw [sumSize_map_var_fn_le_bik, List.length_take, List.length_finRange]
    omega
  · dsimp only [bijColPrefFormula, AC02Formula.size]
    rw [sumSize_map_var_fn_le_bik, List.length_take, List.length_finRange]
    omega

private theorem mul_add_div_lt_bik {i b t : Nat} (ht : t < b) :
    (i * b + t) / b = i ∧ (i * b + t) % b = t := by
  have h0 : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) ht
  have hd : (i * b + t) / b = i := by
    rw [Nat.mul_comm i b, Nat.mul_add_div h0, Nat.div_eq_of_lt ht, Nat.add_zero]
  have hm : (i * b + t) % b = t := by
    rw [Nat.mul_comm i b, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  exact ⟨hd, hm⟩

private theorem bijExtSubst_edge (m : Nat) (i : Fin (m + 1)) (j : Fin m) :
    bijExtSubst m (bijExtEdgeVar m i j) = .var (phpVar m i j) := by
  have hi : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
  have h1 : i.val * m + j.val < (m + 1) * m := by
    have hm := Nat.mul_le_mul_right m hi
    rw [Nat.succ_mul]; omega
  dsimp only [bijExtSubst, bijExtEdgeVar]
  simp only [h1, ↓reduceDIte]
  rfl

private theorem bijExtSubst_rowPref (m : Nat) (i : Fin (m + 1)) (t : Fin m) :
    bijExtSubst m (bijExtRowPrefVar m i t) = bijRowPrefFormula m i t.val := by
  have hi : i.val ≤ m := Nat.lt_succ_iff.mp i.isLt
  have h1 : i.val * m + t.val < (m + 1) * m := by
    have hm := Nat.mul_le_mul_right m hi
    rw [Nat.succ_mul]; omega
  dsimp only [bijExtSubst, bijExtRowPrefVar]
  have hn : ¬ ((m + 1) * m + i.val * m + t.val < (m + 1) * m) := by omega
  have hy : (m + 1) * m + i.val * m + t.val < 2 * ((m + 1) * m) := by omega
  simp only [hn, hy, ↓reduceDIte]
  have hadd : (m + 1) * m + i.val * m + t.val - (m + 1) * m = i.val * m + t.val := by omega
  obtain ⟨hd, hm⟩ := mul_add_div_lt_bik (i := i.val) t.isLt
  simp only [hadd, hd, hm, Fin.eta]

private theorem bijExtSubst_colPref (m : Nat) (j : Fin m) (s : Fin (m + 1)) :
    bijExtSubst m (bijExtColPrefVar m j s) = bijColPrefFormula m j s.val := by
  have h1 : j.val * (m + 1) + s.val < (m + 1) * m := by
    have hm := Nat.mul_le_mul_right (m + 1) j.isLt
    rw [Nat.succ_mul] at hm
    rw [Nat.mul_comm (m + 1) m]
    omega
  dsimp only [bijExtSubst, bijExtColPrefVar]
  have hn1 : ¬ (2 * ((m + 1) * m) + j.val * (m + 1) + s.val < (m + 1) * m) := by omega
  have hn2 : ¬ (2 * ((m + 1) * m) + j.val * (m + 1) + s.val < 2 * ((m + 1) * m)) := by omega
  simp only [hn1, hn2, ↓reduceDIte]
  have hadd : 2 * ((m + 1) * m) + j.val * (m + 1) + s.val - 2 * ((m + 1) * m) =
      j.val * (m + 1) + s.val := by omega
  obtain ⟨hd, hm⟩ := mul_add_div_lt_bik (i := j.val) s.isLt
  simp only [hadd, hd, hm, Fin.eta]

private def ac0Push2 {M maxSz : Nat} {cnf : CNF M}
    (b : AC0FregeBuilder cnf 2 maxSz) (s : AC0FregeStep M)
    (hv : s.isValid cnf (ac0FregeRun [] b.steps) = true)
    (hd : s.sequent.depth ≤ 2) (hs : s.sequent.size ≤ maxSz) :
    { p : AC0FregeBuilder cnf 2 maxSz × Nat //
      p.1.steps = b.steps ++ [s] ∧ p.2 = b.steps.length ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some s.sequent } :=
  b.push s hv hd hs

private theorem ac0SeqDepth_le_bik {M d : Nat} {S : AC0Sequent M}
    (hL : ∀ f ∈ S.lhs, f.depth ≤ d) (hR : ∀ f ∈ S.rhs, f.depth ≤ d) : S.depth ≤ d :=
  Nat.max_le.mpr ⟨(maxDepth_le_iff_bik S.lhs d).mpr hL, (maxDepth_le_iff_bik S.rhs d).mpr hR⟩

private theorem listSubsetBool_ac0_eq_true_bik {M : Nat} [DecidableEq (AC02Formula M)]
    (xs ys : List (AC02Formula M)) :
    listSubsetBool xs ys = true ↔ ∀ x ∈ xs, x ∈ ys :=
  listSubsetBool_eq_true_iff xs ys

private def ac0DeriveOr2 {M maxSz : Nat} {cnf : CNF M}
    (b : AC0FregeBuilder cnf 2 maxSz) (idx : Nat) (A B : AC02Formula M)
    (hget : ac0FregeGet (ac0FregeRun [] b.steps) idx = some ⟨[], [A, B]⟩)
    (hAn : A.hasNoXor = true) (hBn : B.hasNoXor = true)
    (hAd : A.depth ≤ 1) (hBd : B.depth ≤ 1)
    (hsz : 2 * (1 + A.size + B.size) + 1 ≤ maxSz) :
    { p : AC0FregeBuilder cnf 2 maxSz × Nat //
      p.1.steps.length = b.steps.length + 4 ∧
      p.2 = p.1.steps.length - 1 ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some ⟨[], [.orList [A, B]]⟩ } := by
  let O : AC02Formula M := .orList [A, B]
  have hOn : O.hasNoXor = true := by
    simp [O, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor, hAn, hBn]
  have hOd : O.depth ≤ 2 := by
    simp only [O, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega
  have hOs : O.size = 1 + A.size + B.size := by
    simp only [O, AC02Formula.size, AC02Formula.size.sumSize]; omega
  obtain ⟨⟨b1, i1⟩, hs1, _, hg1⟩ := ac0Push2 b (.orR idx 0 [A, B] [] [B])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hget
      simp [hAn, hBn, hget])
    (ac0SeqDepth_le_bik (fun _ h => by cases h) (fun f hf => by
      simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨⟨b2, i2⟩, hs2, _, hg2⟩ := ac0Push2 b1 (.struct i1 [] [B, O])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg1
      rw [hg1]; simp [AC0FregeStep.sequent, listSubsetBool_ac0_eq_true_bik, O, hBn, hOn])
    (ac0SeqDepth_le_bik (fun _ h => by cases h) (fun f hf => by
      simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨⟨b3, i3⟩, hs3, _, hg3⟩ := ac0Push2 b2 (.orR i2 1 [A, B] [] [O])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg2
      simp [AC0FregeStep.sequent, hAn, hBn, hg2])
    (ac0SeqDepth_le_bik (fun _ h => by cases h) (fun f hf => by
      simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨⟨b4, i4⟩, hs4, hl4, hg4⟩ := ac0Push2 b3 (.struct i3 [] [O])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg3
      rw [hg3]; simp [AC0FregeStep.sequent, listSubsetBool_ac0_eq_true_bik, O, hOn])
    (ac0SeqDepth_le_bik (fun _ h => by cases h) (fun f hf => by
      obtain rfl := List.mem_singleton.mp hf; exact hOd))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  refine ⟨⟨b4, i4⟩, ?_, ?_, hg4⟩
  · dsimp only at hs4 hs3 hs2 hs1 ⊢
    simp only [hs4, hs3, hs2, hs1, List.length_append, List.length_singleton]
  · dsimp only at hl4 hs4 ⊢
    simp only [hl4, hs4, List.length_append, List.length_singleton]; omega

private def ac0DeriveOr3 {M maxSz : Nat} {cnf : CNF M}
    (b : AC0FregeBuilder cnf 2 maxSz) (idx : Nat) (A B C : AC02Formula M)
    (hget : ac0FregeGet (ac0FregeRun [] b.steps) idx = some ⟨[], [A, B, C]⟩)
    (hAn : A.hasNoXor = true) (hBn : B.hasNoXor = true) (hCn : C.hasNoXor = true)
    (hAd : A.depth ≤ 1) (hBd : B.depth ≤ 1) (hCd : C.depth ≤ 1)
    (hsz : 2 * (1 + A.size + B.size + C.size) + C.size + 1 ≤ maxSz) :
    { p : AC0FregeBuilder cnf 2 maxSz × Nat //
      p.1.steps.length = b.steps.length + 6 ∧
      p.2 = p.1.steps.length - 1 ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some ⟨[], [.orList [A, B, C]]⟩ } := by
  let O : AC02Formula M := .orList [A, B, C]
  have hOn : O.hasNoXor = true := by
    simp [O, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor, hAn, hBn, hCn]
  have hOd : O.depth ≤ 2 := by
    simp only [O, AC02Formula.depth, AC02Formula.depth.maxDepth]; omega
  have hOs : O.size = 1 + A.size + B.size + C.size := by
    simp only [O, AC02Formula.size, AC02Formula.size.sumSize]; omega
  obtain ⟨⟨b1, i1⟩, hs1, _, hg1⟩ := ac0Push2 b (.orR idx 0 [A, B, C] [] [B, C])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hget
      simp [hAn, hBn, hCn, hget])
    (ac0SeqDepth_le_bik (fun _ h => by cases h) (fun f hf => by
      simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨⟨b2, i2⟩, hs2, _, hg2⟩ := ac0Push2 b1 (.struct i1 [] [B, O, C])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg1
      rw [hg1]; simp [AC0FregeStep.sequent, listSubsetBool_ac0_eq_true_bik, O, hBn, hCn, hOn])
    (ac0SeqDepth_le_bik (fun _ h => by cases h) (fun f hf => by
      simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨⟨b3, i3⟩, hs3, _, hg3⟩ := ac0Push2 b2 (.orR i2 1 [A, B, C] [] [O, C])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg2
      simp [AC0FregeStep.sequent, hAn, hBn, hCn, hg2])
    (ac0SeqDepth_le_bik (fun _ h => by cases h) (fun f hf => by
      simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨⟨b4, i4⟩, hs4, _, hg4⟩ := ac0Push2 b3 (.struct i3 [] [C, O])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg3
      rw [hg3]; simp [AC0FregeStep.sequent, listSubsetBool_ac0_eq_true_bik, O, hCn, hOn])
    (ac0SeqDepth_le_bik (fun _ h => by cases h) (fun f hf => by
      simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨⟨b5, i5⟩, hs5, _, hg5⟩ := ac0Push2 b4 (.orR i4 2 [A, B, C] [] [O])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg4
      simp [AC0FregeStep.sequent, hAn, hBn, hCn, hg4])
    (ac0SeqDepth_le_bik (fun _ h => by cases h) (fun f hf => by
      simp only [AC0FregeStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> omega))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  obtain ⟨⟨b6, i6⟩, hs6, hl6, hg6⟩ := ac0Push2 b5 (.struct i5 [] [O])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg5
      rw [hg5]; simp [AC0FregeStep.sequent, listSubsetBool_ac0_eq_true_bik, O, hOn])
    (ac0SeqDepth_le_bik (fun _ h => by cases h) (fun f hf => by
      obtain rfl := List.mem_singleton.mp hf; exact hOd))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  refine ⟨⟨b6, i6⟩, ?_, ?_, hg6⟩
  · dsimp only at hs6 hs5 hs4 hs3 hs2 hs1 ⊢
    simp only [hs6, hs5, hs4, hs3, hs2, hs1, List.length_append, List.length_singleton]
  · dsimp only at hl6 hs6 ⊢
    simp only [hl6, hs6, List.length_append, List.length_singleton]; omega

private def prefFormulaBik {M : Nat} (xs : List (Fin M)) (t : Nat) : AC02Formula M :=
  .orList ((xs.take (t + 1)).map AC02Formula.var)

private theorem prefFormulaBik_noXor {M : Nat} (xs : List (Fin M)) (t : Nat) :
    (prefFormulaBik xs t).hasNoXor = true := by
  dsimp only [prefFormulaBik, AC02Formula.hasNoXor]
  rw [allNoXor_eq_all_bik, List.all_map, List.all_eq_true]
  intro _ _; rfl

private theorem prefFormulaBik_depth {M : Nat} (xs : List (Fin M)) (t : Nat) :
    (prefFormulaBik xs t).depth ≤ 1 := by
  dsimp only [prefFormulaBik, AC02Formula.depth]
  have hm : AC02Formula.depth.maxDepth ((xs.take (t + 1)).map AC02Formula.var) ≤ 0 :=
    (maxDepth_le_iff_bik _ 0).mpr fun f hf => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl
  omega

private theorem prefFormulaBik_size_le {M : Nat} (xs : List (Fin M)) (t : Nat) :
    (prefFormulaBik xs t).size ≤ xs.length + 1 := by
  dsimp only [prefFormulaBik, AC02Formula.size]
  rw [sumSize_map_var_le_bik, List.length_take]
  omega

private def emitSubsetToOrBik {M maxSz : Nat} {cnf : CNF M}
    (qs : List (Fin M)) (extra : List (AC02Formula M))
    (hex_n : extra.all AC02Formula.hasNoXor = true)
    (hex_d : ∀ f ∈ extra, f.depth ≤ 1)
    (hex_s : AC02Formula.size.sumSize extra + qs.length + 4 ≤ maxSz) :
    ∀ (ps : List (Fin M)) (off : Nat) (b : AC0FregeBuilder cnf 2 maxSz)
      (hlen : off + ps.length ≤ qs.length),
      (∀ t (ht : t < ps.length), qs[off + t]'(by omega) = ps[t]'ht) →
      { p : AC0FregeBuilder cnf 2 maxSz × List Nat //
        ∃ ext : List (AC0FregeStep M),
          p.1.steps = b.steps ++ ext ∧
          p.1.steps.length ≤ b.steps.length + 3 * ps.length ∧
          p.2.length = ps.length ∧
          (p.2.zip (ps.map AC02Formula.var)).all (fun e =>
            decide (getElem? (ac0FregeRun [] p.1.steps) e.1 =
              some ⟨[e.2], [.orList (qs.map AC02Formula.var)] ++ extra⟩)) = true }
  | [], _, b, _, _ => ⟨(b, []), ⟨[], by simp, by dsimp only; simp, rfl, rfl⟩⟩
  | q :: ps, off, b, hlen, hmatch => by
      have hk : off < qs.length := by simp only [List.length_cons] at hlen; omega
      have hqeq : qs[off]'hk = q := hmatch 0 (Nat.succ_pos _)
      have hqs_n : (qs.map AC02Formula.var).all AC02Formula.hasNoXor = true := by
        rw [List.all_map, List.all_eq_true]; intro _ _; rfl
      let Q : AC02Formula M := .orList (qs.map AC02Formula.var)
      have hQd : Q.depth ≤ 1 := by
        dsimp only [Q, AC02Formula.depth]
        have hm := (maxDepth_le_iff_bik (qs.map AC02Formula.var) 0).mpr fun f hf => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl
        omega
      have hQs : Q.size = qs.length + 1 := by
        dsimp only [Q, AC02Formula.size]; rw [sumSize_map_var_le_bik]; omega
      obtain ⟨⟨b1, i1⟩, hs1, _, hg1⟩ := ac0Push2 b (.ax (.var q)) rfl
        (ac0SeqDepth_le_bik
          (fun f hf => by obtain rfl := List.mem_singleton.mp hf; simp [AC02Formula.depth])
          (fun f hf => by obtain rfl := List.mem_singleton.mp hf; simp [AC02Formula.depth]))
        (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
          AC02Formula.size]; omega)
      have hk_map : off < (qs.map AC02Formula.var).length := by rw [List.length_map]; exact hk
      have hget_map : (qs.map AC02Formula.var).getD off (.const false) = .var q := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_map, Option.getD_some,
          List.getElem_map, hqeq]
      obtain ⟨⟨b2, i2⟩, hs2, _, hg2⟩ := ac0Push2 b1 (.orR i1 off (qs.map AC02Formula.var) [.var q] [])
        (by
          dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg1
          rw [hget_map, hg1]; simp [AC0FregeStep.sequent, hk, hqs_n])
        (ac0SeqDepth_le_bik
          (fun f hf => by obtain rfl := List.mem_singleton.mp hf; simp [AC02Formula.depth])
          (fun f hf => by
            obtain rfl := List.mem_singleton.mp hf
            have hQd' : (AC02Formula.orList (qs.map AC02Formula.var)).depth ≤ 1 := hQd
            omega))
        (by
          simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size, sumSize_map_var_le_bik]
          omega)
      have hQn : Q.hasNoXor = true := by
        dsimp only [Q, AC02Formula.hasNoXor]; rw [allNoXor_eq_all_bik]; exact hqs_n
      obtain ⟨⟨b3, i3⟩, hs3, _, hg3⟩ := ac0Push2 b2 (.struct i2 [.var q] ([Q] ++ extra))
        (by
          dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg2
          rw [hg2]
          simp [AC0FregeStep.sequent, listSubsetBool_ac0_eq_true_bik, hex_n,
            AC02Formula.hasNoXor, Q, allNoXor_eq_all_bik, hqs_n])
        (ac0SeqDepth_le_bik
          (fun f hf => by obtain rfl := List.mem_singleton.mp hf; simp [AC02Formula.depth])
          (fun f hf => by
            rcases List.mem_append.mp hf with hfQ | hfe
            · obtain rfl := List.mem_singleton.mp hfQ; exact Nat.le_trans hQd (by decide)
            · exact Nat.le_trans (hex_d f hfe) (by decide)))
        (by
          have hsum_app : ∀ xs ys : List (AC02Formula M),
              AC02Formula.size.sumSize (xs ++ ys) =
                AC02Formula.size.sumSize xs + AC02Formula.size.sumSize ys := by
            intro xs ys; induction xs <;> simp [AC02Formula.size.sumSize, *, Nat.add_assoc]
          simp only [AC0FregeStep.sequent, AC0Sequent.size, hsum_app,
            AC02Formula.size.sumSize, AC02Formula.size]
          omega)
      have hmatch' : ∀ t (ht : t < ps.length),
          qs[off + 1 + t]'(by simp only [List.length_cons] at hlen; omega) = ps[t]'ht := by
        intro t ht
        have h := hmatch (t + 1) (Nat.succ_lt_succ ht)
        have harith : off + (t + 1) = off + 1 + t := by omega
        simpa only [harith, List.getElem_cons_succ] using h
      obtain ⟨⟨b', idxs⟩, hsub⟩ :=
        emitSubsetToOrBik qs extra hex_n hex_d hex_s ps (off + 1) b3
          (by simp only [List.length_cons] at hlen; omega) hmatch'
      refine ⟨(b', i3 :: idxs), ?_⟩
      obtain ⟨ext, hext, hlen', hidxLen, hall⟩ := hsub
      have hmono : getElem? (ac0FregeRun [] b'.steps) i3 =
          some ⟨[.var q], [.orList (qs.map AC02Formula.var)] ++ extra⟩ := by
        rw [hext]; exact ac0FregeRun_mono_get b3.steps ext i3 _ hg3
      refine ⟨([.ax (.var q), .orR i1 off (qs.map AC02Formula.var) [.var q] [],
        .struct i2 [.var q] ([Q] ++ extra)] ++ ext), ?_, ?_, ?_, ?_⟩
      · dsimp only at hext hs3 hs2 hs1 ⊢
        simp [hext, hs3, hs2, hs1, List.append_assoc]
      · dsimp only at hs3 hs2 hs1 hlen' ⊢
        simp only [hs3, hs2, hs1, List.length_append, List.length_nil,
          List.length_cons] at hlen' ⊢
        omega
      · dsimp only at hidxLen ⊢; simp [hidxLen]
      · dsimp only at hall ⊢
        simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨hmono, hall⟩

private def emitConflictLoopBik {M maxSz : Nat} {cnf : CNF M}
    (u : Fin M) (hsz : 20 ≤ maxSz) :
    ∀ (ps : List (Fin M)) (b : AC0FregeBuilder cnf 2 maxSz),
      (∀ v ∈ ps, [⟨v, false⟩, ⟨u, false⟩] ∈ cnf) →
      { p : AC0FregeBuilder cnf 2 maxSz × List Nat //
        ∃ ext : List (AC0FregeStep M),
          p.1.steps = b.steps ++ ext ∧
          p.1.steps.length ≤ b.steps.length + 9 * ps.length ∧
          p.2.length = ps.length ∧
          (p.2.zip (ps.map AC02Formula.var)).all (fun e =>
            decide (getElem? (ac0FregeRun [] p.1.steps) e.1 =
              some ⟨[e.2], [.neg (.var u)]⟩)) = true }
  | [], b, _ => ⟨(b, []), ⟨[], by simp, by dsimp only; simp, rfl, rfl⟩⟩
  | v :: ps, b, hmem => by
      have hv_mem : [⟨v, false⟩, ⟨u, false⟩] ∈ cnf := hmem v List.mem_cons_self
      let C : AC02Formula M := .orList [.neg (.var v), .neg (.var u)]
      have hCn : C.hasNoXor = true := by
        simp [C, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor]
      have hCd : C.depth ≤ 2 := by
        simp only [C, AC02Formula.depth, AC02Formula.depth.maxDepth]; decide
      have hCs : C.size = 5 := by
        simp [C, AC02Formula.size, AC02Formula.size.sumSize]
      have hCeq : clauseToAC02 [⟨v, false⟩, ⟨u, false⟩] = C := rfl
      obtain ⟨⟨b1, i1⟩, hs1, _, hg1⟩ := ac0Push2 b (.hyp [⟨v, false⟩, ⟨u, false⟩])
        (decide_eq_true hv_mem)
        (ac0SeqDepth_le_bik (fun _ h => by cases h) (fun f hf => by
          obtain rfl := List.mem_singleton.mp hf
          rw [hCeq]; exact hCd))
        (by
          simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, hCeq]
          omega)
      obtain ⟨⟨b2, i2⟩, hs2, _, hg2⟩ := ac0Push2 b1 (.struct i1 [.var v] [C, .neg (.var u)])
        (by
          dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg1
          rw [hg1]
          simp [AC0FregeStep.sequent, listSubsetBool_ac0_eq_true_bik, hCeq, C,
            AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor])
        (ac0SeqDepth_le_bik
          (fun f hf => by obtain rfl := List.mem_singleton.mp hf; simp [AC02Formula.depth])
          (fun f hf => by
            rcases List.mem_cons.mp hf with rfl | hf'
            · exact hCd
            · obtain rfl := List.mem_singleton.mp hf'; simp [AC02Formula.depth]))
        (by
          simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size]
          omega)
      obtain ⟨⟨b3, i3⟩, hs3, _, hg3⟩ := ac0Push2 b2 (.ax (.var v)) rfl
        (ac0SeqDepth_le_bik
          (fun f hf => by obtain rfl := List.mem_singleton.mp hf; simp [AC02Formula.depth])
          (fun f hf => by obtain rfl := List.mem_singleton.mp hf; simp [AC02Formula.depth]))
        (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
          AC02Formula.size]; omega)
      obtain ⟨⟨b4, i4⟩, hs4, _, hg4⟩ := ac0Push2 b3 (.negL i3 (.var v) [.var v] [])
        (by dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg3; exact decide_eq_true hg3)
        (ac0SeqDepth_le_bik
          (fun f hf => by
            rcases List.mem_cons.mp hf with rfl | hf'
            · simp [AC02Formula.depth]
            · obtain rfl := List.mem_singleton.mp hf'; simp [AC02Formula.depth])
          (fun _ h => by cases h))
        (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
          AC02Formula.size]; omega)
      obtain ⟨⟨b5, i5⟩, hs5, _, hg5⟩ :=
        ac0Push2 b4 (.struct i4 [.neg (.var v), .var v] [.neg (.var u)])
          (by
            dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg4
            rw [hg4]; simp [AC0FregeStep.sequent, listSubsetBool_ac0_eq_true_bik, AC02Formula.hasNoXor])
          (ac0SeqDepth_le_bik
            (fun f hf => by
              rcases List.mem_cons.mp hf with rfl | hf'
              · simp [AC02Formula.depth]
              · obtain rfl := List.mem_singleton.mp hf'; simp [AC02Formula.depth])
            (fun f hf => by obtain rfl := List.mem_singleton.mp hf; simp [AC02Formula.depth]))
          (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size]; omega)
      obtain ⟨⟨b6, i6⟩, hs6, _, hg6⟩ := ac0Push2 b5 (.ax (.neg (.var u))) rfl
        (ac0SeqDepth_le_bik
          (fun f hf => by obtain rfl := List.mem_singleton.mp hf; simp [AC02Formula.depth])
          (fun f hf => by obtain rfl := List.mem_singleton.mp hf; simp [AC02Formula.depth]))
        (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
          AC02Formula.size]; omega)
      obtain ⟨⟨b7, i7⟩, hs7, _, hg7⟩ :=
        ac0Push2 b6 (.struct i6 [.neg (.var u), .var v] [.neg (.var u)])
          (by
            dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg6
            rw [hg6]; simp [AC0FregeStep.sequent, listSubsetBool_ac0_eq_true_bik, AC02Formula.hasNoXor])
          (ac0SeqDepth_le_bik
            (fun f hf => by
              rcases List.mem_cons.mp hf with rfl | hf'
              · simp [AC02Formula.depth]
              · obtain rfl := List.mem_singleton.mp hf'; simp [AC02Formula.depth])
            (fun f hf => by obtain rfl := List.mem_singleton.mp hf; simp [AC02Formula.depth]))
          (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size]; omega)
      obtain ⟨⟨b8, i8⟩, hs8, _, hg8⟩ :=
        ac0Push2 b7 (.orL [i5, i7] [.neg (.var v), .neg (.var u)] [.var v] [.neg (.var u)])
          (by
            dsimp only [AC0FregeStep.isValid]
            dsimp only at hs7 hs6 hs5 hs4 hs3
            dsimp only [ac0FregeGet] at hg5 hg7
            have h5 : getElem? (ac0FregeRun [] b7.steps) i5 =
                some ⟨[.neg (.var v), .var v], [.neg (.var u)]⟩ := by
              change ac0FregeGet (ac0FregeRun [] b7.steps) i5 = _
              rw [hs7, hs6, List.append_assoc]
              exact ac0FregeRun_mono_get b5.steps _ i5 _ hg5
            have h7 : getElem? (ac0FregeRun [] b7.steps) i7 =
                some ⟨[.neg (.var u), .var v], [.neg (.var u)]⟩ := hg7
            simp [h5, h7, AC02Formula.hasNoXor])
          (ac0SeqDepth_le_bik
            (fun f hf => by
              rcases List.mem_cons.mp hf with rfl | hf'
              · exact hCd
              · obtain rfl := List.mem_singleton.mp hf'; simp [AC02Formula.depth])
            (fun f hf => by obtain rfl := List.mem_singleton.mp hf; simp [AC02Formula.depth]))
          (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size]; omega)
      obtain ⟨⟨b9, i9⟩, hs9, _, hg9⟩ :=
        ac0Push2 b8 (.cut i2 i8 C [.var v] [.neg (.var u)])
          (by
            dsimp only [AC0FregeStep.isValid]
            dsimp only at hs8 hs7 hs6 hs5 hs4 hs3 hs2
            dsimp only [ac0FregeGet] at hg2 hg8
            have h2 : getElem? (ac0FregeRun [] b8.steps) i2 =
                some ⟨[.var v], [C, .neg (.var u)]⟩ := by
              change ac0FregeGet (ac0FregeRun [] b8.steps) i2 = _
              rw [hs8, hs7, hs6, hs5, hs4, hs3, List.append_assoc, List.append_assoc,
                List.append_assoc, List.append_assoc, List.append_assoc]
              exact ac0FregeRun_mono_get b2.steps _ i2 _ hg2
            have h8 : getElem? (ac0FregeRun [] b8.steps) i8 =
                some ⟨[C, .var v], [.neg (.var u)]⟩ := hg8
            simp [h2, h8])
          (ac0SeqDepth_le_bik
            (fun f hf => by obtain rfl := List.mem_singleton.mp hf; simp [AC02Formula.depth])
            (fun f hf => by obtain rfl := List.mem_singleton.mp hf; simp [AC02Formula.depth]))
          (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size]; omega)
      obtain ⟨⟨b', idxs⟩, hsub⟩ :=
        emitConflictLoopBik u hsz ps b9 (fun w hw => hmem w (List.mem_cons_of_mem v hw))
      refine ⟨(b', i9 :: idxs), ?_⟩
      obtain ⟨ext, hext, hlen', hidxLen, hall⟩ := hsub
      have hmono : getElem? (ac0FregeRun [] b'.steps) i9 =
          some ⟨[.var v], [.neg (.var u)]⟩ := by
        rw [hext]; exact ac0FregeRun_mono_get b9.steps ext i9 _ hg9
      refine ⟨([.hyp [⟨v, false⟩, ⟨u, false⟩],
        .struct i1 [.var v] [C, .neg (.var u)],
        .ax (.var v), .negL i3 (.var v) [.var v] [],
        .struct i4 [.neg (.var v), .var v] [.neg (.var u)],
        .ax (.neg (.var u)), .struct i6 [.neg (.var u), .var v] [.neg (.var u)],
        .orL [i5, i7] [.neg (.var v), .neg (.var u)] [.var v] [.neg (.var u)],
        .cut i2 i8 C [.var v] [.neg (.var u)]] ++ ext), ?_, ?_, ?_, ?_⟩
      · dsimp only at hext hs9 hs8 hs7 hs6 hs5 hs4 hs3 hs2 hs1 ⊢
        simp [hext, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2, hs1, List.append_assoc]
      · dsimp only at hs9 hs8 hs7 hs6 hs5 hs4 hs3 hs2 hs1 hlen' ⊢
        simp only [hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2, hs1, List.length_append,
          List.length_nil, List.length_cons] at hlen' ⊢
        omega
      · dsimp only at hidxLen ⊢; simp [hidxLen]
      · dsimp only at hall ⊢
        simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨hmono, hall⟩

private def deriveBase1Bik {M : Nat} (cnf : CNF M) (xs : List (Fin M)) (hne : 0 < xs.length) :
    let u0 := xs[0]'hne
    let P0 := prefFormulaBik xs 0
    { δ : AC0FregeDerivation cnf 2 ⟨[], [.orList [.neg (.var u0), P0]]⟩ //
      δ.symbolSize ≤ 10 * (10 * (xs.length + 4)) + 1 } := by
  intro u0 P0
  let maxSz := 10 * (xs.length + 4)
  have hP0_eq : P0 = .orList [.var u0] := by
    cases xs with
    | nil => cases hne
    | cons x xs' => rfl
  have hP0_n : P0.hasNoXor = true := prefFormulaBik_noXor xs 0
  have hP0_d : P0.depth ≤ 1 := prefFormulaBik_depth xs 0
  have hP0_s : P0.size = 2 := by rw [hP0_eq]; simp [AC02Formula.size, AC02Formula.size.sumSize]
  let b0 := AC0FregeBuilder.empty cnf 2 maxSz
  obtain ⟨⟨b1, i1⟩, hs1, _, hg1⟩ := ac0Push2 b0 (.ax (.var u0)) rfl
    (ac0SeqDepth_le_bik
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; simp [AC02Formula.depth])
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; simp [AC02Formula.depth]))
    (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
      AC02Formula.size, maxSz]; omega)
  obtain ⟨⟨b2, i2⟩, hs2, _, hg2⟩ := ac0Push2 b1 (.orR i1 0 [.var u0] [.var u0] [])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg1
      simp [hg1, AC0FregeStep.sequent, AC02Formula.hasNoXor])
    (ac0SeqDepth_le_bik
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; simp [AC02Formula.depth])
      (fun f hf => by
        obtain rfl := List.mem_singleton.mp hf
        rw [← hP0_eq]; omega))
    (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
      AC02Formula.size, maxSz]; omega)
  obtain ⟨⟨b3, i3⟩, hs3, _, hg3⟩ := ac0Push2 b2 (.negR i2 (.var u0) [] [P0])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg2
      rw [hP0_eq]; exact decide_eq_true hg2)
    (ac0SeqDepth_le_bik
      (fun _ h => by cases h)
      (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hf'
        · simp [AC02Formula.depth]
        · obtain rfl := List.mem_singleton.mp hf'; omega))
    (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
      AC02Formula.size, maxSz]; omega)
  obtain ⟨⟨b4, i4⟩, hl4, hi4, hg4⟩ := ac0DeriveOr2 b3 i3 (.neg (.var u0)) P0 hg3
    rfl hP0_n (by simp [AC02Formula.depth]) hP0_d
    (by simp only [AC02Formula.size, maxSz]; omega)
  have hlen4 : b4.steps.length = 7 := by
    dsimp only at hl4 hs3 hs2 hs1
    simp [hl4, hs3, hs2, hs1, b0, AC0FregeBuilder.empty]
  have hne4 : b4.steps ≠ [] := fun h => by rw [h] at hlen4; cases hlen4
  have hi4' : b4.steps.length - 1 = i4 := by dsimp only at hi4; exact hi4.symm
  have hlast : ac0FregeGet (ac0FregeRun [] b4.steps) (b4.steps.length - 1) =
      some ⟨[], [.orList [.neg (.var u0), P0]]⟩ := hi4' ▸ hg4
  exact ⟨b4.toDerivation hne4 hlast,
    Nat.le_trans (b4.toDerivation_symbolSize_le hne4 hlast) (by rw [hlen4]; omega)⟩

private def deriveBase2Bik {M : Nat} (cnf : CNF M) (xs : List (Fin M)) (hne : 0 < xs.length) :
    let u0 := xs[0]'hne
    let P0 := prefFormulaBik xs 0
    { δ : AC0FregeDerivation cnf 2 ⟨[], [.orList [.var u0, .neg P0]]⟩ //
      δ.symbolSize ≤ 10 * (10 * (xs.length + 4)) + 1 } := by
  intro u0 P0
  let maxSz := 10 * (xs.length + 4)
  have hP0_eq : P0 = .orList [.var u0] := by
    cases xs with
    | nil => cases hne
    | cons x xs' => rfl
  have hP0_n : P0.hasNoXor = true := prefFormulaBik_noXor xs 0
  have hP0_d : P0.depth ≤ 1 := prefFormulaBik_depth xs 0
  have hP0_s : P0.size = 2 := by rw [hP0_eq]; simp [AC02Formula.size, AC02Formula.size.sumSize]
  let b0 := AC0FregeBuilder.empty cnf 2 maxSz
  obtain ⟨⟨b1, i1⟩, hs1, _, hg1⟩ := ac0Push2 b0 (.ax (.var u0)) rfl
    (ac0SeqDepth_le_bik
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; simp [AC02Formula.depth])
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; simp [AC02Formula.depth]))
    (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
      AC02Formula.size, maxSz]; omega)
  obtain ⟨⟨b2, i2⟩, hs2, _, hg2⟩ := ac0Push2 b1 (.orL [i1] [.var u0] [] [.var u0])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg1
      simp [hg1, AC0FregeStep.sequent, AC02Formula.hasNoXor])
    (ac0SeqDepth_le_bik
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; rw [← hP0_eq]; omega)
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; simp [AC02Formula.depth]))
    (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
      AC02Formula.size, maxSz]; omega)
  obtain ⟨⟨b3, i3⟩, hs3, _, hg3⟩ := ac0Push2 b2 (.negR i2 P0 [] [.var u0])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg2
      rw [hP0_eq]; exact decide_eq_true hg2)
    (ac0SeqDepth_le_bik
      (fun _ h => by cases h)
      (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hf'
        · simp only [AC02Formula.depth]; omega
        · obtain rfl := List.mem_singleton.mp hf'; simp [AC02Formula.depth]))
    (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
      AC02Formula.size, maxSz]; omega)
  obtain ⟨⟨b4, i4⟩, hs4, _, hg4⟩ := ac0Push2 b3 (.struct i3 [] [.var u0, .neg P0])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg3
      rw [hg3]; simp [AC0FregeStep.sequent, listSubsetBool_ac0_eq_true_bik, AC02Formula.hasNoXor, hP0_n])
    (ac0SeqDepth_le_bik
      (fun _ h => by cases h)
      (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hf'
        · simp [AC02Formula.depth]
        · obtain rfl := List.mem_singleton.mp hf'; simp only [AC02Formula.depth]; omega))
    (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
      AC02Formula.size, maxSz]; omega)
  obtain ⟨⟨b5, i5⟩, hl5, hi5, hg5⟩ := ac0DeriveOr2 b4 i4 (.var u0) (.neg P0) hg4
    rfl (by simpa [AC02Formula.hasNoXor] using hP0_n)
    (by simp [AC02Formula.depth]) (by simpa [AC02Formula.depth] using hP0_d)
    (by simp only [AC02Formula.size, maxSz]; omega)
  have hlen5 : b5.steps.length = 8 := by
    dsimp only at hl5 hs4 hs3 hs2 hs1
    simp [hl5, hs4, hs3, hs2, hs1, b0, AC0FregeBuilder.empty]
  have hne5 : b5.steps ≠ [] := fun h => by rw [h] at hlen5; cases hlen5
  have hi5' : b5.steps.length - 1 = i5 := by dsimp only at hi5; exact hi5.symm
  have hlast : ac0FregeGet (ac0FregeRun [] b5.steps) (b5.steps.length - 1) =
      some ⟨[], [.orList [.var u0, .neg P0]]⟩ := hi5' ▸ hg5
  exact ⟨b5.toDerivation hne5 hlast,
    Nat.le_trans (b5.toDerivation_symbolSize_le hne5 hlast) (by rw [hlen5]; omega)⟩

private def deriveStep1Bik {M : Nat} (cnf : CNF M) (xs : List (Fin M)) (k : Nat)
    (hk1 : k + 1 < xs.length) :
    let Pk := prefFormulaBik xs k
    let Pk1 := prefFormulaBik xs (k + 1)
    { δ : AC0FregeDerivation cnf 2 ⟨[], [.orList [.neg Pk, Pk1]]⟩ //
      δ.symbolSize ≤ (3 * xs.length + 8) * (10 * (xs.length + 4)) + 1 } := by
  intro Pk Pk1
  let maxSz := 10 * (xs.length + 4)
  have hPkn : Pk.hasNoXor = true := prefFormulaBik_noXor xs k
  have hPk1n : Pk1.hasNoXor = true := prefFormulaBik_noXor xs (k + 1)
  have hPkd : Pk.depth ≤ 1 := prefFormulaBik_depth xs k
  have hPk1d : Pk1.depth ≤ 1 := prefFormulaBik_depth xs (k + 1)
  have hPks : Pk.size ≤ xs.length + 1 := prefFormulaBik_size_le xs k
  have hPk1s : Pk1.size ≤ xs.length + 1 := prefFormulaBik_size_le xs (k + 1)
  let qs := xs.take (k + 2)
  let ps := xs.take (k + 1)
  have hqs_len : qs.length ≤ xs.length := by rw [List.length_take]; omega
  have hps_len : ps.length ≤ qs.length := by simp [ps, qs, List.length_take]
  have hmatch : ∀ t (ht : t < ps.length), qs[0 + t]'(by omega) = ps[t]'ht := by
    intro t ht
    simp only [Nat.zero_add, qs, ps, List.getElem_take]
  let b0 := AC0FregeBuilder.empty cnf 2 maxSz
  have hb0 : b0.steps.length = 0 := rfl
  obtain ⟨⟨b1, idxs⟩, hsub1⟩ :=
    emitSubsetToOrBik qs [] rfl (fun _ h => by cases h)
      (by simp only [AC02Formula.size.sumSize]; omega) ps 0 b0
      (by rw [Nat.zero_add]; exact hps_len) hmatch
  have hlen1 : b1.steps.length ≤ b0.steps.length + 3 * ps.length := by
    obtain ⟨_, _, h, _, _⟩ := hsub1; exact h
  have hidxLen : idxs.length = ps.length := by
    obtain ⟨_, _, _, h, _⟩ := hsub1; exact h
  have hall : (idxs.zip (ps.map AC02Formula.var)).all (fun e =>
      decide (getElem? (ac0FregeRun [] b1.steps) e.1 =
        some ⟨[e.2], [.orList (qs.map AC02Formula.var)] ++ []⟩)) = true := by
    obtain ⟨_, _, _, _, h⟩ := hsub1; exact h
  have hPk_eq : AC02Formula.orList (ps.map AC02Formula.var) = Pk := rfl
  have hPk1_eq : AC02Formula.orList (qs.map AC02Formula.var) = Pk1 := rfl
  have hall' : (idxs.zip (ps.map AC02Formula.var)).all (fun e =>
      decide (getElem? (ac0FregeRun [] b1.steps) e.1 = some ⟨[e.2], [Pk1]⟩)) = true := by
    simpa [hPk1_eq] using hall
  obtain ⟨⟨b2, i2⟩, hs2, _, hg2⟩ :=
    ac0Push2 b1 (.orL idxs (ps.map AC02Formula.var) [] [Pk1])
      (by
        dsimp only [AC0FregeStep.isValid]
        simp [hidxLen, hPk1n, hall'])
      (ac0SeqDepth_le_bik
        (fun f hf => by obtain rfl := List.mem_singleton.mp hf; rw [hPk_eq]; omega)
        (fun f hf => by obtain rfl := List.mem_singleton.mp hf; omega))
      (by
        simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, hPk_eq]
        omega)
  obtain ⟨⟨b3, i3⟩, hs3, _, hg3⟩ := ac0Push2 b2 (.negR i2 Pk [] [Pk1])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg2
      exact decide_eq_true hg2)
    (ac0SeqDepth_le_bik
      (fun _ h => by cases h)
      (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hf'
        · simp only [AC02Formula.depth]; omega
        · obtain rfl := List.mem_singleton.mp hf'; omega))
    (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
      AC02Formula.size]; omega)
  obtain ⟨⟨b4, i4⟩, hl4, hi4, hg4⟩ := ac0DeriveOr2 b3 i3 (.neg Pk) Pk1 hg3
    (by simpa [AC02Formula.hasNoXor] using hPkn) hPk1n
    (by simpa [AC02Formula.depth] using hPkd) hPk1d
    (by simp only [AC02Formula.size, maxSz]; omega)
  have hlen4 : b4.steps.length ≤ 3 * xs.length + 8 := by
    have hps_le : ps.length ≤ xs.length := by simp [ps, List.length_take]
    dsimp only at hl4 hs3 hs2 hlen1
    simp only [hl4, hs3, hs2, List.length_append, List.length_nil, List.length_cons]
    omega
  have hne4 : b4.steps ≠ [] := fun h => by
    have hgt : 0 < b4.steps.length := by
      dsimp only at hl4
      omega
    rw [h] at hgt; cases hgt
  have hi4' : b4.steps.length - 1 = i4 := by dsimp only at hi4; exact hi4.symm
  have hlast : ac0FregeGet (ac0FregeRun [] b4.steps) (b4.steps.length - 1) =
      some ⟨[], [.orList [.neg Pk, Pk1]]⟩ := hi4' ▸ hg4
  exact ⟨b4.toDerivation hne4 hlast, by
    have h1 := b4.toDerivation_symbolSize_le hne4 hlast
    have hmul := Nat.mul_le_mul_right maxSz hlen4
    dsimp only [maxSz] at h1 hmul
    omega⟩

private def deriveStep2Bik {M : Nat} (cnf : CNF M) (xs : List (Fin M)) (k : Nat)
    (hk1 : k + 1 < xs.length) :
    let u := xs[k + 1]'hk1
    let Pk1 := prefFormulaBik xs (k + 1)
    { δ : AC0FregeDerivation cnf 2 ⟨[], [.orList [.neg (.var u), Pk1]]⟩ //
      δ.symbolSize ≤ 10 * (10 * (xs.length + 4)) + 1 } := by
  intro u Pk1
  let maxSz := 10 * (xs.length + 4)
  have hPk1n : Pk1.hasNoXor = true := prefFormulaBik_noXor xs (k + 1)
  have hPk1d : Pk1.depth ≤ 1 := prefFormulaBik_depth xs (k + 1)
  have hPk1s : Pk1.size ≤ xs.length + 1 := prefFormulaBik_size_le xs (k + 1)
  let qs := xs.take (k + 2)
  have hqs_le : qs.length ≤ xs.length := by simp [qs, List.length_take]
  have hqs_n : (qs.map AC02Formula.var).all AC02Formula.hasNoXor = true := by
    rw [List.all_map, List.all_eq_true]; intro _ _; rfl
  have hk_qs : k + 1 < qs.length := by simp [qs, List.length_take]; omega
  have hget_qs : (qs.map AC02Formula.var).getD (k + 1) (.const false) = .var u := by
    have hk_map : k + 1 < (qs.map AC02Formula.var).length := by rw [List.length_map]; exact hk_qs
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_map, Option.getD_some,
      List.getElem_map]
    simp [qs, u]
  let b0 := AC0FregeBuilder.empty cnf 2 maxSz
  obtain ⟨⟨b1, i1⟩, hs1, _, hg1⟩ := ac0Push2 b0 (.ax (.var u)) rfl
    (ac0SeqDepth_le_bik
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; simp [AC02Formula.depth])
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; simp [AC02Formula.depth]))
    (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
      AC02Formula.size, maxSz]; omega)
  obtain ⟨⟨b2, i2⟩, hs2, _, hg2⟩ := ac0Push2 b1 (.orR i1 (k + 1) (qs.map AC02Formula.var) [.var u] [])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg1
      rw [hget_qs, hg1]; simp [AC0FregeStep.sequent, hk_qs, hqs_n])
    (ac0SeqDepth_le_bik
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; simp [AC02Formula.depth])
      (fun f hf => by
        obtain rfl := List.mem_singleton.mp hf
        have hPk1d' : (AC02Formula.orList (List.map AC02Formula.var qs)).depth ≤ 1 := hPk1d
        omega))
    (by
      simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
        AC02Formula.size, sumSize_map_var_le_bik, maxSz]
      omega)
  obtain ⟨⟨b3, i3⟩, hs3, _, hg3⟩ := ac0Push2 b2 (.negR i2 (.var u) [] [Pk1])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg2
      exact decide_eq_true hg2)
    (ac0SeqDepth_le_bik
      (fun _ h => by cases h)
      (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hf'
        · simp [AC02Formula.depth]
        · obtain rfl := List.mem_singleton.mp hf'; omega))
    (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
      AC02Formula.size, maxSz]; omega)
  obtain ⟨⟨b4, i4⟩, hl4, hi4, hg4⟩ := ac0DeriveOr2 b3 i3 (.neg (.var u)) Pk1 hg3
    rfl hPk1n (by simp [AC02Formula.depth]) hPk1d
    (by simp only [AC02Formula.size, maxSz]; omega)
  have hlen4 : b4.steps.length = 7 := by
    dsimp only at hl4 hs3 hs2 hs1
    simp [hl4, hs3, hs2, hs1, b0, AC0FregeBuilder.empty]
  have hne4 : b4.steps ≠ [] := fun h => by rw [h] at hlen4; cases hlen4
  have hi4' : b4.steps.length - 1 = i4 := by dsimp only at hi4; exact hi4.symm
  have hlast : ac0FregeGet (ac0FregeRun [] b4.steps) (b4.steps.length - 1) =
      some ⟨[], [.orList [.neg (.var u), Pk1]]⟩ := hi4' ▸ hg4
  exact ⟨b4.toDerivation hne4 hlast,
    Nat.le_trans (b4.toDerivation_symbolSize_le hne4 hlast) (by rw [hlen4]; omega)⟩

private theorem all_zip_append_single_bik {α β : Type} (p : α × β → Bool)
    (xs : List α) (ys : List β) (x : α) (y : β) (hlen : xs.length = ys.length) :
    ((xs ++ [x]).zip (ys ++ [y])).all p = ((xs.zip ys).all p && p (x, y)) := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => simp
      | cons _ _ => simp at hlen
  | cons a xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons b ys =>
          simp only [List.cons_append, List.zip_cons_cons, List.all_cons]
          rw [ih ys (Nat.succ.inj hlen), Bool.and_assoc]

private def deriveStep3Bik {M : Nat} (cnf : CNF M) (xs : List (Fin M)) (k : Nat)
    (hk1 : k + 1 < xs.length) :
    let u := xs[k + 1]'hk1
    let Pk := prefFormulaBik xs k
    let Pk1 := prefFormulaBik xs (k + 1)
    { δ : AC0FregeDerivation cnf 2 ⟨[], [.orList [Pk, .var u, .neg Pk1]]⟩ //
      δ.symbolSize ≤ (3 * xs.length + 14) * (10 * (xs.length + 4)) + 1 } := by
  intro u Pk Pk1
  let maxSz := 10 * (xs.length + 4)
  have hPkn : Pk.hasNoXor = true := prefFormulaBik_noXor xs k
  have hPk1n : Pk1.hasNoXor = true := prefFormulaBik_noXor xs (k + 1)
  have hPkd : Pk.depth ≤ 1 := prefFormulaBik_depth xs k
  have hPk1d : Pk1.depth ≤ 1 := prefFormulaBik_depth xs (k + 1)
  have hPks : Pk.size ≤ xs.length + 1 := prefFormulaBik_size_le xs k
  have hPk1s : Pk1.size ≤ xs.length + 1 := prefFormulaBik_size_le xs (k + 1)
  let ps := xs.take (k + 1)
  let qs := xs.take (k + 2)
  have hps_len : ps.length ≤ xs.length := by simp [ps, List.length_take]
  have hqs_split : qs = ps ++ [u] := by
    have htake : ∀ (l : List (Fin M)) (j : Nat) (hj : j < l.length),
        l.take (j + 1) = l.take j ++ [l[j]'hj] := by
      intro l
      induction l with
      | nil => intro _ hj; cases hj
      | cons y ys ih =>
          intro j hj
          cases j with
          | zero => rfl
          | succ j' =>
              have hj' : j' < ys.length := Nat.lt_of_succ_lt_succ hj
              simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append, ih j' hj']
    exact htake xs (k + 1) hk1
  have hmatch : ∀ t (ht : t < ps.length), ps[0 + t]'(by omega) = ps[t]'ht := fun t _ => by
    simp only [Nat.zero_add]
  let b0 := AC0FregeBuilder.empty cnf 2 maxSz
  have hb0 : b0.steps.length = 0 := rfl
  obtain ⟨⟨b1, idxs⟩, hsub1⟩ :=
    emitSubsetToOrBik ps [.var u] (by simp [AC02Formula.hasNoXor])
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; simp [AC02Formula.depth])
      (by simp only [AC02Formula.size.sumSize, AC02Formula.size]; omega)
      ps 0 b0 (by omega) hmatch
  have hlen1 : b1.steps.length ≤ b0.steps.length + 3 * ps.length := by
    obtain ⟨_, _, h, _, _⟩ := hsub1; exact h
  have hidxLen : idxs.length = ps.length := by
    obtain ⟨_, _, _, h, _⟩ := hsub1; exact h
  have hall : (idxs.zip (ps.map AC02Formula.var)).all (fun e =>
      decide (getElem? (ac0FregeRun [] b1.steps) e.1 =
        some ⟨[e.2], [.orList (ps.map AC02Formula.var)] ++ [.var u]⟩)) = true := by
    obtain ⟨_, _, _, _, h⟩ := hsub1; exact h
  obtain ⟨⟨b2, i2⟩, hs2, _, hg2⟩ := ac0Push2 b1 (.ax (.var u)) rfl
    (ac0SeqDepth_le_bik
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; simp [AC02Formula.depth])
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; simp [AC02Formula.depth]))
    (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
      AC02Formula.size]; omega)
  obtain ⟨⟨b3, i3⟩, hs3, _, hg3⟩ := ac0Push2 b2 (.struct i2 [.var u] [Pk, .var u])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg2
      rw [hg2]; simp [AC0FregeStep.sequent, listSubsetBool_ac0_eq_true_bik, AC02Formula.hasNoXor, hPkn])
    (ac0SeqDepth_le_bik
      (fun f hf => by obtain rfl := List.mem_singleton.mp hf; simp [AC02Formula.depth])
      (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hf'
        · omega
        · obtain rfl := List.mem_singleton.mp hf'; simp [AC02Formula.depth]))
    (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
      AC02Formula.size]; omega)
  have hall_b3 : ((idxs ++ [i3]).zip (qs.map AC02Formula.var)).all (fun e =>
      decide (getElem? (ac0FregeRun [] b3.steps) e.1 = some ⟨[e.2], [Pk, .var u]⟩)) = true := by
    have hmap_split : qs.map AC02Formula.var = ps.map AC02Formula.var ++ [.var u] := by
      rw [hqs_split, List.map_append]; rfl
    rw [hmap_split, all_zip_append_single_bik _ idxs (ps.map AC02Formula.var) i3 (.var u)
      (by simp [hidxLen])]
    rw [Bool.and_eq_true]
    constructor
    · rw [List.all_eq_true] at hall ⊢
      intro ⟨idx, f⟩ hmem
      have h1 := of_decide_eq_true (hall (idx, f) hmem)
      have hmono : getElem? (ac0FregeRun [] b3.steps) idx = some ⟨[f], [Pk, .var u]⟩ := by
        dsimp only at hs3 hs2
        change ac0FregeGet (ac0FregeRun [] b3.steps) idx = _
        rw [hs3, hs2, List.append_assoc]
        exact ac0FregeRun_mono_get b1.steps [.ax (.var u), .struct i2 [.var u] [Pk, .var u]]
          idx ⟨[f], [Pk, .var u]⟩ h1
      exact decide_eq_true hmono
    · exact decide_eq_true hg3
  have hPk1_eq : AC02Formula.orList (qs.map AC02Formula.var) = Pk1 := rfl
  obtain ⟨⟨b4, i4⟩, hs4, _, hg4⟩ :=
    ac0Push2 b3 (.orL (idxs ++ [i3]) (qs.map AC02Formula.var) [] [Pk, .var u])
      (by
        dsimp only [AC0FregeStep.isValid]
        have hlen_zip : (idxs ++ [i3]).length = (qs.map AC02Formula.var).length := by
          rw [hqs_split, List.map_append, List.length_append, List.length_append, hidxLen]
          simp
        simp [hlen_zip, hPkn, hall_b3, AC02Formula.hasNoXor])
      (ac0SeqDepth_le_bik
        (fun f hf => by obtain rfl := List.mem_singleton.mp hf; rw [hPk1_eq]; omega)
        (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | hf'
          · omega
          · obtain rfl := List.mem_singleton.mp hf'; simp [AC02Formula.depth]))
      (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
        AC02Formula.size, hPk1_eq, maxSz]; omega)
  obtain ⟨⟨b5, i5⟩, hs5, _, hg5⟩ := ac0Push2 b4 (.negR i4 Pk1 [] [Pk, .var u])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg4
      exact decide_eq_true hg4)
    (ac0SeqDepth_le_bik
      (fun _ h => by cases h)
      (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hf'
        · simp only [AC02Formula.depth]; omega
        · rcases List.mem_cons.mp hf' with rfl | hf''
          · omega
          · obtain rfl := List.mem_singleton.mp hf''; simp [AC02Formula.depth]))
    (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
      AC02Formula.size, maxSz]; omega)
  obtain ⟨⟨b6, i6⟩, hs6, _, hg6⟩ := ac0Push2 b5 (.struct i5 [] [Pk, .var u, .neg Pk1])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg5
      rw [hg5]
      simp [AC0FregeStep.sequent, listSubsetBool_ac0_eq_true_bik, AC02Formula.hasNoXor, hPkn, hPk1n])
    (ac0SeqDepth_le_bik
      (fun _ h => by cases h)
      (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hf'
        · omega
        · rcases List.mem_cons.mp hf' with rfl | hf''
          · simp [AC02Formula.depth]
          · obtain rfl := List.mem_singleton.mp hf''; simp only [AC02Formula.depth]; omega))
    (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
      AC02Formula.size, maxSz]; omega)
  obtain ⟨⟨b7, i7⟩, hl7, hi7, hg7⟩ := ac0DeriveOr3 b6 i6 Pk (.var u) (.neg Pk1) hg6
    hPkn rfl (by simpa [AC02Formula.hasNoXor] using hPk1n)
    hPkd (by simp [AC02Formula.depth]) (by simpa [AC02Formula.depth] using hPk1d)
    (by simp only [AC02Formula.size, maxSz]; omega)
  have hlen7 : b7.steps.length ≤ 3 * xs.length + 14 := by
    dsimp only at hl7 hs6 hs5 hs4 hs3 hs2 hlen1
    simp only [hl7, hs6, hs5, hs4, hs3, hs2, List.length_append, List.length_nil, List.length_cons]
    omega
  have hne7 : b7.steps ≠ [] := fun h => by
    have hgt : 0 < b7.steps.length := by
      dsimp only at hl7
      omega
    rw [h] at hgt; cases hgt
  have hi7' : b7.steps.length - 1 = i7 := by dsimp only at hi7; exact hi7.symm
  have hlast : ac0FregeGet (ac0FregeRun [] b7.steps) (b7.steps.length - 1) =
      some ⟨[], [.orList [Pk, .var u, .neg Pk1]]⟩ := hi7' ▸ hg7
  exact ⟨b7.toDerivation hne7 hlast, by
    have h1 := b7.toDerivation_symbolSize_le hne7 hlast
    have hmul := Nat.mul_le_mul_right maxSz hlen7
    dsimp only [maxSz] at h1 hmul
    omega⟩

private def deriveStep4Bik {M : Nat} (cnf : CNF M) (xs : List (Fin M)) (k : Nat)
    (hk1 : k + 1 < xs.length)
    (hpairs : ∀ (a b : Nat) (hab : a < b) (hb : b < xs.length),
      [⟨xs[a]'(by omega), false⟩, ⟨xs[b]'hb, false⟩] ∈ cnf) :
    let u := xs[k + 1]'hk1
    let Pk := prefFormulaBik xs k
    { δ : AC0FregeDerivation cnf 2 ⟨[], [.orList [.neg Pk, .neg (.var u)]]⟩ //
      δ.symbolSize ≤ (9 * xs.length + 9) * (10 * (xs.length + 4)) + 1 } := by
  intro u Pk
  let maxSz := 10 * (xs.length + 4)
  have hPkn : Pk.hasNoXor = true := prefFormulaBik_noXor xs k
  have hPkd : Pk.depth ≤ 1 := prefFormulaBik_depth xs k
  have hPks : Pk.size ≤ xs.length + 1 := prefFormulaBik_size_le xs k
  let ps := xs.take (k + 1)
  have hps_len : ps.length = k + 1 := by simp [ps, List.length_take]; omega
  have hconf : ∀ v ∈ ps, [⟨v, false⟩, ⟨u, false⟩] ∈ cnf := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hv
    have htk : t < k + 1 := by omega
    have h := hpairs t (k + 1) htk hk1
    simpa [ps] using h
  let b0 := AC0FregeBuilder.empty cnf 2 maxSz
  have hb0 : b0.steps.length = 0 := rfl
  obtain ⟨⟨b1, idxs⟩, hsub1⟩ :=
    emitConflictLoopBik u (by omega) ps b0 hconf
  have hlen1 : b1.steps.length ≤ b0.steps.length + 9 * ps.length := by
    obtain ⟨_, _, h, _, _⟩ := hsub1; exact h
  have hidxLen : idxs.length = ps.length := by
    obtain ⟨_, _, _, h, _⟩ := hsub1; exact h
  have hall : (idxs.zip (ps.map AC02Formula.var)).all (fun e =>
      decide (getElem? (ac0FregeRun [] b1.steps) e.1 =
        some ⟨[e.2], [.neg (.var u)]⟩)) = true := by
    obtain ⟨_, _, _, _, h⟩ := hsub1; exact h
  have hPk_eq : AC02Formula.orList (ps.map AC02Formula.var) = Pk := rfl
  have hps_le : ps.length ≤ xs.length := by simp [ps, List.length_take]
  obtain ⟨⟨b2, i2⟩, hs2, _, hg2⟩ :=
    ac0Push2 b1 (.orL idxs (ps.map AC02Formula.var) [] [.neg (.var u)])
      (by
        dsimp only [AC0FregeStep.isValid]
        simp [hidxLen, AC02Formula.hasNoXor, hall])
      (ac0SeqDepth_le_bik
        (fun f hf => by obtain rfl := List.mem_singleton.mp hf; rw [hPk_eq]; omega)
        (fun f hf => by obtain rfl := List.mem_singleton.mp hf; simp [AC02Formula.depth]))
      (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
        AC02Formula.size, hPk_eq, maxSz]; omega)
  obtain ⟨⟨b3, i3⟩, hs3, _, hg3⟩ := ac0Push2 b2 (.negR i2 Pk [] [.neg (.var u)])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet] at hg2
      exact decide_eq_true hg2)
    (ac0SeqDepth_le_bik
      (fun _ h => by cases h)
      (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | hf'
        · simp only [AC02Formula.depth]; omega
        · obtain rfl := List.mem_singleton.mp hf'; simp [AC02Formula.depth]))
    (by simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
      AC02Formula.size, maxSz]; omega)
  obtain ⟨⟨b4, i4⟩, hl4, hi4, hg4⟩ := ac0DeriveOr2 b3 i3 (.neg Pk) (.neg (.var u)) hg3
    (by simpa [AC02Formula.hasNoXor] using hPkn) rfl
    (by simpa [AC02Formula.depth] using hPkd) (by simp [AC02Formula.depth])
    (by simp only [AC02Formula.size, maxSz]; omega)
  have hlen4 : b4.steps.length ≤ 9 * xs.length + 9 := by
    dsimp only at hl4 hs3 hs2 hlen1
    simp only [hl4, hs3, hs2, List.length_append, List.length_nil, List.length_cons]
    omega
  have hne4 : b4.steps ≠ [] := fun h => by
    have hgt : 0 < b4.steps.length := by
      dsimp only at hl4
      omega
    rw [h] at hgt; cases hgt
  have hi4' : b4.steps.length - 1 = i4 := by dsimp only at hi4; exact hi4.symm
  have hlast : ac0FregeGet (ac0FregeRun [] b4.steps) (b4.steps.length - 1) =
      some ⟨[], [.orList [.neg Pk, .neg (.var u)]]⟩ := hi4' ▸ hg4
  exact ⟨b4.toDerivation hne4 hlast, by
    have h1 := b4.toDerivation_symbolSize_le hne4 hlast
    have hmul := Nat.mul_le_mul_right maxSz hlen4
    dsimp only [maxSz] at h1 hmul
    omega⟩

private def deriveTopBik {M : Nat} (cnf : CNF M) (xs : List (Fin M)) (hne : 0 < xs.length)
    (htot : (xs.map fun v => (⟨v, true⟩ : Lit M)) ∈ cnf) :
    let Plast := prefFormulaBik xs (xs.length - 1)
    { δ : AC0FregeDerivation cnf 2 ⟨[], [.orList [Plast]]⟩ //
      δ.symbolSize ≤ 10 * (10 * (xs.length + 4)) + 1 } := by
  intro Plast
  let maxSz := 10 * (xs.length + 4)
  have hPlast_eq : Plast = clauseToAC02 (xs.map fun v => (⟨v, true⟩ : Lit M)) := by
    dsimp only [Plast, prefFormulaBik, clauseToAC02]
    have htake : xs.take (xs.length - 1 + 1) = xs := by
      have hle : xs.length ≤ xs.length - 1 + 1 := by omega
      exact List.take_of_length_le hle
    rw [htake, List.map_map]
    rfl
  have hPn : Plast.hasNoXor = true := prefFormulaBik_noXor xs (xs.length - 1)
  have hPd : Plast.depth ≤ 1 := prefFormulaBik_depth xs (xs.length - 1)
  have hPs : Plast.size ≤ xs.length + 1 := prefFormulaBik_size_le xs (xs.length - 1)
  let b0 := AC0FregeBuilder.empty cnf 2 maxSz
  obtain ⟨⟨b1, i1⟩, hs1, _, hg1⟩ := ac0Push2 b0 (.hyp (xs.map fun v => (⟨v, true⟩ : Lit M)))
    (decide_eq_true htot)
    (ac0SeqDepth_le_bik (fun _ h => by cases h) (fun f hf => by
      obtain rfl := List.mem_singleton.mp hf
      rw [← hPlast_eq]; exact Nat.le_trans hPd (by decide)))
    (by
      simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, ← hPlast_eq, maxSz]
      omega)
  obtain ⟨⟨b2, i2⟩, hs2, hl2, hg2⟩ := ac0Push2 b1 (.orR i1 0 [Plast] [] [])
    (by
      dsimp only [AC0FregeStep.isValid]; dsimp only [ac0FregeGet, AC0FregeStep.sequent] at hg1
      rw [← hPlast_eq] at hg1
      simp [hg1, hPn])
    (ac0SeqDepth_le_bik (fun _ h => by cases h) (fun f hf => by
      obtain rfl := List.mem_singleton.mp hf
      simp only [AC02Formula.depth, AC02Formula.depth.maxDepth]
      omega))
    (by
      simp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
        AC02Formula.size, maxSz]
      omega)
  have hlen2 : b2.steps.length = 2 := by
    dsimp only at hs2 hs1
    simp [hs2, hs1, b0, AC0FregeBuilder.empty]
  have hne2 : b2.steps ≠ [] := fun h => by rw [h] at hlen2; cases hlen2
  have hi2' : b2.steps.length - 1 = i2 := by
    dsimp only at hl2 hs1
    rw [hlen2, hl2, hs1]; simp [b0, AC0FregeBuilder.empty]
  have hlast : ac0FregeGet (ac0FregeRun [] b2.steps) (b2.steps.length - 1) =
      some ⟨[], [.orList [Plast]]⟩ := hi2' ▸ hg2
  exact ⟨b2.toDerivation hne2 hlast,
    Nat.le_trans (b2.toDerivation_symbolSize_le hne2 hlast) (by rw [hlen2]; omega)⟩

private theorem substAC02_clauseToAC02_lit2 {N M : Nat} (σ : Fin N → AC02Formula M)
    (l₁ l₂ : Lit N) :
    substAC02 σ (clauseToAC02 [l₁, l₂]) =
      .orList [substAC02 σ (litToAC02 l₁), substAC02 σ (litToAC02 l₂)] := rfl

private theorem substAC02_clauseToAC02_lit3 {N M : Nat} (σ : Fin N → AC02Formula M)
    (l₁ l₂ l₃ : Lit N) :
    substAC02 σ (clauseToAC02 [l₁, l₂, l₃]) =
      .orList [substAC02 σ (litToAC02 l₁), substAC02 σ (litToAC02 l₂),
        substAC02 σ (litToAC02 l₃)] := rfl

private theorem substAC02_clauseToAC02_lit1 {N M : Nat} (σ : Fin N → AC02Formula M) (l : Lit N) :
    substAC02 σ (clauseToAC02 [l]) = .orList [substAC02 σ (litToAC02 l)] := rfl

private def castDerivationBik {M d : Nat} {cnf : CNF M} {S₁ S₂ : AC0Sequent M}
    (h : S₁ = S₂) (δ : AC0FregeDerivation cnf d S₁) :
    { δ' : AC0FregeDerivation cnf d S₂ // δ'.symbolSize = δ.symbolSize } :=
  ⟨h ▸ δ, by cases h; rfl⟩

private theorem chainLast_tail_eq_bik {N : Nat} :
    ∀ (xs ps : List (Fin N)) (off : Nat) (a : Fin N) (us qs : List (Fin N))
      (hlen : xs.length = ps.length) (hoff : off + 1 + us.length = xs.length)
      (hlen2 : us.length = qs.length) (_hoff_lt : off < xs.length),
      (∀ t (ht : t < us.length),
        us[t]'ht = xs[off + 1 + t]'(by omega) ∧
        qs[t]'(hlen2 ▸ ht) = ps[off + 1 + t]'(by omega)) →
      a = ps[off]'(by omega) →
      chainLast a (us.zip qs) = ps[xs.length - 1]'(by omega)
  | xs, ps, off, a, [], [], hlen, hoff, _, _, _, ha => by
      have heq : off = xs.length - 1 := by simp at hoff; omega
      simpa [chainLast, heq] using ha
  | xs, ps, off, a, _ :: _, [], _, _, hlen2, _, _, _ => by simp at hlen2
  | xs, ps, off, a, [], _ :: _, _, _, hlen2, _, _, _ => by simp at hlen2
  | xs, ps, off, a, b :: us, c :: qs, hlen, hoff, hlen2, _, hmatch, _ => by
      have h0 := hmatch 0 (Nat.succ_pos _)
      have hrec : ∀ t (ht : t < us.length),
          us[t]'ht = xs[(off + 1) + 1 + t]'(by simp only [List.length_cons] at hoff; omega) ∧
          qs[t]'(by simp only [List.length_cons] at hlen2; omega) =
            ps[(off + 1) + 1 + t]'(by simp only [List.length_cons] at hoff; omega) := by
        intro t ht
        have h := hmatch (t + 1) (Nat.succ_lt_succ ht)
        have harith : off + 1 + (t + 1) = (off + 1) + 1 + t := by omega
        simpa only [harith, List.getElem_cons_succ] using h
      dsimp only [chainLast, List.zip_cons_cons]
      exact chainLast_tail_eq_bik xs ps (off + 1) c us qs hlen
        (by simp only [List.length_cons] at hoff; omega) (Nat.succ.inj hlen2)
        (by simp only [List.length_cons] at hoff; omega) hrec h0.2

private def chainStepsFrom_derive_bik {N M : Nat} (cnf : CNF M)
    (σ : Fin N → AC02Formula M) (xs_ext ps_ext : List (Fin N)) (xs : List (Fin M))
    (hlen1 : xs_ext.length = xs.length) (hlen2 : ps_ext.length = xs.length)
    (hσ_x : ∀ t (ht : t < xs.length), σ (xs_ext[t]'(hlen1 ▸ ht)) = .var (xs[t]'ht))
    (hσ_p : ∀ t (ht : t < xs.length), σ (ps_ext[t]'(hlen2 ▸ ht)) = prefFormulaBik xs t)
    (hpairs : ∀ (a b : Nat) (hab : a < b) (hb : b < xs.length),
      [⟨xs[a]'(by omega), false⟩, ⟨xs[b]'hb, false⟩] ∈ cnf) :
    ∀ (off : Nat) (a : Fin N) (us qs : List (Fin N))
      (hoff : off + 1 + us.length = xs.length) (hlen2_uq : us.length = qs.length),
      (∀ t (ht : t < us.length),
        us[t]'ht = xs_ext[off + 1 + t]'(by omega) ∧
        qs[t]'(hlen2_uq ▸ ht) = ps_ext[off + 1 + t]'(by omega)) →
      a = ps_ext[off]'(by omega) →
      ∀ (cl : Clause N), cl ∈ chainStepsFrom a (us.zip qs) →
        { δ : AC0FregeDerivation cnf 2 ⟨[], [substAC02 σ (clauseToAC02 cl)]⟩ //
          δ.symbolSize ≤ (9 * xs.length + 16) * (10 * (xs.length + 4)) + 1 }
  | _, _, [], [], _, _, _, _, cl, hcl => by simp [chainStepsFrom] at hcl
  | _, _, _ :: _, [], _, hlen2_uq, _, _, _, _ => by simp at hlen2_uq
  | _, _, [], _ :: _, _, hlen2_uq, _, _, _, _ => by simp at hlen2_uq
  | off, a, b :: us, c :: qs, hoff, hlen2_uq, hmatch, ha, cl, hcl => by
      have h0 := hmatch 0 (Nat.succ_pos _)
      have hok1 : off + 1 < xs.length := by
        simp only [List.length_cons] at hoff; omega
      have hok0 : off < xs.length := by omega
      have hb_eq : b = xs_ext[off + 1]'(by omega) := h0.1
      have hc_eq : c = ps_ext[off + 1]'(by omega) := h0.2
      have hσ_a : σ a = prefFormulaBik xs off := by
        rw [ha]; exact hσ_p off hok0
      have hσ_b : σ b = .var (xs[off + 1]'hok1) := by
        rw [hb_eq]; exact hσ_x (off + 1) hok1
      have hσ_c : σ c = prefFormulaBik xs (off + 1) := by
        rw [hc_eq]; exact hσ_p (off + 1) hok1
      dsimp only [chainStepsFrom, List.zip_cons_cons] at hcl
      if h1 : cl = [⟨a, false⟩, ⟨c, true⟩] then
        have hseq : ⟨[], [.orList [.neg (prefFormulaBik xs off), prefFormulaBik xs (off + 1)]]⟩ =
            (⟨[], [substAC02 σ (clauseToAC02 cl)]⟩ : AC0Sequent M) := by
          rw [h1, substAC02_clauseToAC02_lit2]
          simp [litToAC02, substAC02, hσ_a, hσ_c]
        let d1 := deriveStep1Bik cnf xs off hok1
        let d' := castDerivationBik hseq d1.1
        have hmul := Nat.mul_le_mul_right (10 * (xs.length + 4))
          (by omega : 3 * xs.length + 8 ≤ 9 * xs.length + 16)
        exact ⟨d'.1, by
          have hd := d1.2
          have heq := d'.2
          omega⟩
      else if h2 : cl = [⟨b, false⟩, ⟨c, true⟩] then
        have hseq : ⟨[], [.orList [.neg (.var (xs[off + 1]'hok1)), prefFormulaBik xs (off + 1)]]⟩ =
            (⟨[], [substAC02 σ (clauseToAC02 cl)]⟩ : AC0Sequent M) := by
          rw [h2, substAC02_clauseToAC02_lit2]
          simp [litToAC02, substAC02, hσ_b, hσ_c]
        let d1 := deriveStep2Bik cnf xs off hok1
        let d' := castDerivationBik hseq d1.1
        have hmul := Nat.mul_le_mul_right (10 * (xs.length + 4))
          (by omega : 10 ≤ 9 * xs.length + 16)
        exact ⟨d'.1, by
          have hd := d1.2
          have heq := d'.2
          omega⟩
      else if h3 : cl = [⟨a, true⟩, ⟨b, true⟩, ⟨c, false⟩] then
        have hseq : ⟨[], [.orList [prefFormulaBik xs off, .var (xs[off + 1]'hok1),
            .neg (prefFormulaBik xs (off + 1))]]⟩ =
            (⟨[], [substAC02 σ (clauseToAC02 cl)]⟩ : AC0Sequent M) := by
          rw [h3, substAC02_clauseToAC02_lit3]
          simp [litToAC02, substAC02, hσ_a, hσ_b, hσ_c]
        let d1 := deriveStep3Bik cnf xs off hok1
        let d' := castDerivationBik hseq d1.1
        have hmul := Nat.mul_le_mul_right (10 * (xs.length + 4))
          (by omega : 3 * xs.length + 14 ≤ 9 * xs.length + 16)
        exact ⟨d'.1, by
          have hd := d1.2
          have heq := d'.2
          omega⟩
      else if h4 : cl = [⟨a, false⟩, ⟨b, false⟩] then
        have hseq : ⟨[], [.orList [.neg (prefFormulaBik xs off),
            .neg (.var (xs[off + 1]'hok1))]]⟩ =
            (⟨[], [substAC02 σ (clauseToAC02 cl)]⟩ : AC0Sequent M) := by
          rw [h4, substAC02_clauseToAC02_lit2]
          simp [litToAC02, substAC02, hσ_a, hσ_b]
        let d1 := deriveStep4Bik cnf xs off hok1 hpairs
        let d' := castDerivationBik hseq d1.1
        have hmul := Nat.mul_le_mul_right (10 * (xs.length + 4))
          (by omega : 9 * xs.length + 9 ≤ 9 * xs.length + 16)
        exact ⟨d'.1, by
          have hd := d1.2
          have heq := d'.2
          omega⟩
      else
        have hcl_rest : cl ∈ chainStepsFrom c (us.zip qs) := by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcl
          rcases hcl with (h' | h' | h' | h') | hr
          · exact absurd h' h1
          · exact absurd h' h2
          · exact absurd h' h3
          · exact absurd h' h4
          · exact hr
        have hrec : ∀ t (ht : t < us.length),
            us[t]'ht = xs_ext[(off + 1) + 1 + t]'(by simp only [List.length_cons] at hoff; omega) ∧
            qs[t]'(by simp only [List.length_cons] at hlen2_uq; omega) =
              ps_ext[(off + 1) + 1 + t]'(by simp only [List.length_cons] at hoff; omega) := by
          intro t ht
          have h := hmatch (t + 1) (Nat.succ_lt_succ ht)
          have harith : off + 1 + (t + 1) = (off + 1) + 1 + t := by omega
          simpa only [harith, List.getElem_cons_succ] using h
        exact chainStepsFrom_derive_bik cnf σ xs_ext ps_ext xs hlen1 hlen2 hσ_x hσ_p hpairs
          (off + 1) c us qs (by simp only [List.length_cons] at hoff; omega)
          (Nat.succ.inj hlen2_uq) hrec h0.2 cl hcl_rest

private def prefixChain_ac0Pullback_bik {N M : Nat} (cnf : CNF M) (σ : Fin N → AC02Formula M)
    (xs_ext ps_ext : List (Fin N)) (xs : List (Fin M))
    (hne : 0 < xs.length) (hlen1 : xs_ext.length = xs.length) (hlen2 : ps_ext.length = xs.length)
    (hσ_x : ∀ t (ht : t < xs.length), σ (xs_ext[t]'(hlen1 ▸ ht)) = .var (xs[t]'ht))
    (hσ_p : ∀ t (ht : t < xs.length), σ (ps_ext[t]'(hlen2 ▸ ht)) = prefFormulaBik xs t)
    (htot : (xs.map fun v => (⟨v, true⟩ : Lit M)) ∈ cnf)
    (hpairs : ∀ (a b : Nat) (hab : a < b) (hb : b < xs.length),
      [⟨xs[a]'(by omega), false⟩, ⟨xs[b]'hb, false⟩] ∈ cnf) :
    ∀ cl ∈ prefixDisjointChainClauses xs_ext ps_ext,
      { δ : AC0FregeDerivation cnf 2 ⟨[], [substAC02 σ (clauseToAC02 cl)]⟩ //
        δ.symbolSize ≤ (9 * xs.length + 16) * (10 * (xs.length + 4)) + 1 } := by
  intro cl hcl
  cases hxs : xs_ext with
  | nil =>
      rw [hxs, List.length_nil] at hlen1
      omega
  | cons u0 us =>
      cases hps : ps_ext with
      | nil =>
          rw [hps, List.length_nil] at hlen2
          omega
      | cons q0 qs =>
          rw [hxs, hps] at hcl
          have hσ_u0 : σ u0 = .var (xs[0]'hne) := by
            have h := hσ_x 0 hne
            simpa [hxs] using h
          have hσ_q0 : σ q0 = prefFormulaBik xs 0 := by
            have h := hσ_p 0 hne
            simpa [hps] using h
          if h1 : cl = [⟨u0, false⟩, ⟨q0, true⟩] then
            have hseq : ⟨[], [.orList [.neg (.var (xs[0]'hne)), prefFormulaBik xs 0]]⟩ =
                (⟨[], [substAC02 σ (clauseToAC02 cl)]⟩ : AC0Sequent M) := by
              rw [h1, substAC02_clauseToAC02_lit2]
              simp [litToAC02, substAC02, hσ_u0, hσ_q0]
            let d1 := deriveBase1Bik cnf xs hne
            let d' := castDerivationBik hseq d1.1
            have hmul := Nat.mul_le_mul_right (10 * (xs.length + 4))
              (by omega : 10 ≤ 9 * xs.length + 16)
            exact ⟨d'.1, by
              have hd := d1.2
              have heq := d'.2
              omega⟩
          else if h2 : cl = [⟨u0, true⟩, ⟨q0, false⟩] then
            have hseq : ⟨[], [.orList [.var (xs[0]'hne), .neg (prefFormulaBik xs 0)]]⟩ =
                (⟨[], [substAC02 σ (clauseToAC02 cl)]⟩ : AC0Sequent M) := by
              rw [h2, substAC02_clauseToAC02_lit2]
              simp [litToAC02, substAC02, hσ_u0, hσ_q0]
            let d1 := deriveBase2Bik cnf xs hne
            let d' := castDerivationBik hseq d1.1
            have hmul := Nat.mul_le_mul_right (10 * (xs.length + 4))
              (by omega : 10 ≤ 9 * xs.length + 16)
            exact ⟨d'.1, by
              have hd := d1.2
              have heq := d'.2
              omega⟩
          else if htop : cl = [⟨chainLast q0 (us.zip qs), true⟩] then
            have hus_len : 0 + 1 + us.length = xs.length := by
              rw [hxs, List.length_cons] at hlen1; omega
            have hq_len : us.length = qs.length := by
              rw [hxs, List.length_cons] at hlen1
              rw [hps, List.length_cons] at hlen2
              omega
            have hmatch : ∀ t (ht : t < us.length),
                us[t]'ht = xs_ext[0 + 1 + t]'(by omega) ∧
                qs[t]'(hq_len ▸ ht) = ps_ext[0 + 1 + t]'(by omega) := by
              intro t ht
              have h1t : 1 + t = t + 1 := Nat.add_comm 1 t
              simp only [hxs, hps, Nat.zero_add, h1t, List.getElem_cons_succ, and_self]
            have hlast_eq : chainLast q0 (us.zip qs) = ps_ext[xs.length - 1]'(by omega) := by
              have hle := chainLast_tail_eq_bik xs_ext ps_ext 0 q0 us qs (by omega)
                (by rw [hxs, List.length_cons] at hlen1; omega) hq_len
                (by rw [hlen1]; exact hne) hmatch (by simp [hps])
              simpa only [hlen1] using hle
            have hσ_last : σ (chainLast q0 (us.zip qs)) = prefFormulaBik xs (xs.length - 1) := by
              rw [hlast_eq]; exact hσ_p (xs.length - 1) (by omega)
            have hseq : ⟨[], [.orList [prefFormulaBik xs (xs.length - 1)]]⟩ =
                (⟨[], [substAC02 σ (clauseToAC02 cl)]⟩ : AC0Sequent M) := by
              rw [htop, substAC02_clauseToAC02_lit1]
              simp [litToAC02, substAC02, hσ_last]
            let d1 := deriveTopBik cnf xs hne htot
            let d' := castDerivationBik hseq d1.1
            have hmul := Nat.mul_le_mul_right (10 * (xs.length + 4))
              (by omega : 10 ≤ 9 * xs.length + 16)
            exact ⟨d'.1, by
              have hd := d1.2
              have heq := d'.2
              omega⟩
          else
            have hcl_step : cl ∈ chainStepsFrom q0 (us.zip qs) := by
              simp only [prefixDisjointChainClauses, List.mem_append, List.mem_cons,
                List.not_mem_nil, or_false] at hcl
              rcases hcl with ((h' | h') | hs) | ht
              · exact absurd h' h1
              · exact absurd h' h2
              · exact hs
              · exact absurd ht htop
            have hq_len : us.length = qs.length := by
              rw [hxs, List.length_cons] at hlen1
              rw [hps, List.length_cons] at hlen2
              omega
            have hmatch : ∀ t (ht : t < us.length),
                us[t]'ht = xs_ext[0 + 1 + t]'(by
                  rw [hxs, List.length_cons] at hlen1; omega) ∧
                qs[t]'(hq_len ▸ ht) = ps_ext[0 + 1 + t]'(by
                  rw [hps, List.length_cons] at hlen2; omega) := by
              intro t ht
              have h1t : 1 + t = t + 1 := Nat.add_comm 1 t
              simp only [hxs, hps, Nat.zero_add, h1t, List.getElem_cons_succ, and_self]
            exact chainStepsFrom_derive_bik cnf σ xs_ext ps_ext xs hlen1 hlen2 hσ_x hσ_p hpairs
              0 q0 us qs (by rw [hxs, List.length_cons] at hlen1; omega) hq_len hmatch
              (by simp [hps]) cl hcl_step

private theorem rowChain_ac0_pullback_bound (m : Nat) :
    (9 * m + 16) * (10 * (m + 4)) + 1 ≤ (9 * (m + 1) + 16) * (10 * ((m + 1) + 4)) + 1 := by
  nlinarith

private theorem phpTotalityClause_mem_bijectivePHPCNF (n : Nat) (i : Fin (n + 1)) :
    phpTotalityClause n i ∈ bijectivePHPCNF n :=
  phpCNF_subset_bijectivePHPCNF n _ (phpTotalityClause_mem_phpCNF n i)

private theorem phpInjectivityClause_mem_bijectivePHPCNF {n : Nat} {i₁ i₂ : Fin (n + 1)}
    (hlt : i₁.val < i₂.val) (j : Fin n) :
    phpInjectivityClause n i₁ i₂ j ∈ bijectivePHPCNF n :=
  phpCNF_subset_bijectivePHPCNF n _ (phpInjectivityClause_mem_phpCNF hlt j)

private theorem ontoHoleClause_mem_bijectivePHPCNF (n : Nat) (j : Fin n) :
    ontoHoleClause n j ∈ bijectivePHPCNF n :=
  ontoPHPCNF_subset_bijectivePHPCNF n _ (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))

private theorem pigeonFuncClause_mem_bijectivePHPCNF {n : Nat} (i : Fin (n + 1))
    {j₁ j₂ : Fin n} (hlt : j₁.val < j₂.val) :
    pigeonFuncClause n i j₁ j₂ ∈ bijectivePHPCNF n := by
  refine fphpCNF_subset_bijectivePHPCNF n _ (List.mem_append_right _ ?_)
  refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
  refine List.mem_flatMap.mpr ⟨j₁, List.mem_finRange j₁, ?_⟩
  refine List.mem_map.mpr ⟨j₂, List.mem_filter.mpr ⟨List.mem_finRange j₂, decide_eq_true hlt⟩, rfl⟩

private def bijPrefixExt_pullback_hyps (m : Nat) (hm : 1 ≤ m) :
    ∀ cl : Clause (bijExtN m), cl ∈ bijPrefixExtCNF m →
      { δ : AC0FregeDerivation (bijectivePHPCNF m) 2
          ⟨[], [substAC02 (bijExtSubst m) (clauseToAC02 cl)]⟩ //
        δ.symbolSize ≤ (9 * (m + 1) + 16) * (10 * ((m + 1) + 4)) + 1 } := by
  intro cl hcl
  have hm0 : m ≠ 0 := by omega
  match hrowFind : (List.finRange (m + 1)).find? fun i => decide (cl ∈ bijRowChainClauses m i) with
  | some i =>
      have hi : cl ∈ bijRowChainClauses m i :=
        of_decide_eq_true (List.find?_some (p := fun i => decide (cl ∈ bijRowChainClauses m i)) hrowFind)
      let xs_ext := (List.finRange m).map (bijExtEdgeVar m i)
      let ps_ext := (List.finRange m).map (bijExtRowPrefVar m i)
      let xs := (List.finRange m).map (phpVar m i)
      have hxs_len : xs.length = m := by simp [xs]
      have htot : (xs.map fun v => (⟨v, true⟩ : Lit ((m + 1) * m))) ∈ bijectivePHPCNF m := by
        have hsub : xs.map (fun v => (⟨v, true⟩ : Lit ((m + 1) * m))) = phpTotalityClause m i := by
          simp [xs, phpTotalityClause, List.map_map]
        rw [hsub]
        exact phpTotalityClause_mem_bijectivePHPCNF m i
      have hpairs : ∀ (a b : Nat) (hab : a < b) (hb : b < xs.length),
          [⟨xs[a]'(by omega), false⟩, ⟨xs[b]'hb, false⟩] ∈ bijectivePHPCNF m := by
        intro a b hab hb
        have ha' : a < m := by omega
        have hb' : b < m := by omega
        have hsub : [⟨xs[a]'(by omega), false⟩, ⟨xs[b]'hb, false⟩] =
            pigeonFuncClause m i ⟨a, ha'⟩ ⟨b, hb'⟩ := by
          simp [xs, pigeonFuncClause]
        rw [hsub]
        exact pigeonFuncClause_mem_bijectivePHPCNF i hab
      have hσ_x : ∀ t (ht : t < xs.length),
          bijExtSubst m (xs_ext[t]'(by simp [xs_ext, xs] at ht ⊢; exact ht)) = .var (xs[t]'ht) := by
        intro t ht
        have ht' : t < m := by omega
        simp only [xs_ext, xs, List.getElem_map, List.getElem_finRange]
        exact bijExtSubst_edge m i ⟨t, ht'⟩
      have hσ_p : ∀ t (ht : t < xs.length),
          bijExtSubst m (ps_ext[t]'(by simp [ps_ext, xs] at ht ⊢; exact ht)) =
            prefFormulaBik xs t := by
        intro t ht
        have ht' : t < m := by omega
        simp only [ps_ext, List.getElem_map, List.getElem_finRange, Fin.val_cast,
          bijExtSubst_rowPref]
        simp only [bijRowPrefFormula, prefFormulaBik, xs, List.map_take, List.map_map]
        rfl
      obtain ⟨δ, hsz⟩ := prefixChain_ac0Pullback_bik (bijectivePHPCNF m) (bijExtSubst m)
        xs_ext ps_ext xs (by omega) (by simp [xs_ext, xs]) (by simp [ps_ext, xs])
        hσ_x hσ_p htot hpairs cl hi
      exact ⟨δ, Nat.le_trans hsz (by rw [hxs_len]; exact rowChain_ac0_pullback_bound m)⟩
  | none =>
      match hcolFind : (List.finRange m).find? fun j => decide (cl ∈ bijColChainClauses m j) with
      | some j =>
          have hj : cl ∈ bijColChainClauses m j :=
            of_decide_eq_true (List.find?_some (p := fun j => decide (cl ∈ bijColChainClauses m j)) hcolFind)
          let xs_ext := (List.finRange (m + 1)).map fun i => bijExtEdgeVar m i j
          let ps_ext := (List.finRange (m + 1)).map (bijExtColPrefVar m j)
          let xs := (List.finRange (m + 1)).map fun i => phpVar m i j
          have hxs_len : xs.length = m + 1 := by simp [xs]
          have htot : (xs.map fun v => (⟨v, true⟩ : Lit ((m + 1) * m))) ∈ bijectivePHPCNF m := by
            have hsub : xs.map (fun v => (⟨v, true⟩ : Lit ((m + 1) * m))) = ontoHoleClause m j := by
              simp [xs, ontoHoleClause, List.map_map]
            rw [hsub]
            exact ontoHoleClause_mem_bijectivePHPCNF m j
          have hpairs : ∀ (a b : Nat) (hab : a < b) (hb : b < xs.length),
              [⟨xs[a]'(by omega), false⟩, ⟨xs[b]'hb, false⟩] ∈ bijectivePHPCNF m := by
            intro a b hab hb
            have ha' : a < m + 1 := by omega
            have hb' : b < m + 1 := by omega
            have hsub : [⟨xs[a]'(by omega), false⟩, ⟨xs[b]'hb, false⟩] =
                phpInjectivityClause m ⟨a, ha'⟩ ⟨b, hb'⟩ j := by
              simp [xs, phpInjectivityClause]
            rw [hsub]
            exact phpInjectivityClause_mem_bijectivePHPCNF hab j
          have hσ_x : ∀ t (ht : t < xs.length),
              bijExtSubst m (xs_ext[t]'(by simp [xs_ext, xs] at ht ⊢; exact ht)) = .var (xs[t]'ht) := by
            intro t ht
            have ht' : t < m + 1 := by omega
            simp only [xs_ext, xs, List.getElem_map, List.getElem_finRange]
            exact bijExtSubst_edge m ⟨t, ht'⟩ j
          have hσ_p : ∀ t (ht : t < xs.length),
              bijExtSubst m (ps_ext[t]'(by simp [ps_ext, xs] at ht ⊢; exact ht)) =
                prefFormulaBik xs t := by
            intro t ht
            have ht' : t < m + 1 := by omega
            simp only [ps_ext, List.getElem_map, List.getElem_finRange, Fin.val_cast,
              bijExtSubst_colPref]
            simp only [bijColPrefFormula, prefFormulaBik, xs, List.map_take, List.map_map]
            rfl
          obtain ⟨δ, hsz⟩ := prefixChain_ac0Pullback_bik (bijectivePHPCNF m) (bijExtSubst m)
            xs_ext ps_ext xs (by simp [xs]) (by simp [xs_ext, xs]) (by simp [ps_ext, xs])
            hσ_x hσ_p htot hpairs cl hj
          exact ⟨δ, by simpa only [hxs_len] using hsz⟩
      | none =>
          exact False.elim (by
            dsimp only [bijPrefixExtCNF] at hcl
            simp only [hm0, ↓reduceIte, List.mem_append, List.mem_flatMap] at hcl
            rcases hcl with ⟨i, hi_r, hi_m⟩ | ⟨j, hj_r, hj_m⟩
            · have hno := List.find?_eq_none.mp hrowFind i hi_r
              simp [decide_eq_true hi_m] at hno
            · have hno := List.find?_eq_none.mp hcolFind j hj_r
              simp [decide_eq_true hj_m] at hno)

/-- **Constructive Pullback & BIKPPW Exponential `AC⁰_d`-Frege Lower Bound on `bijPrefixExtCNF m`:**
every depth-`d` XOR-free `AC⁰`-Frege refutation `π` of `bijPrefixExtCNF m` compiles to a depth-`max (d + 1) 2`
refutation of `bijectivePHPCNF m` with `O(m²)` multiplicative overhead, enforcing
`2 ^ t ≤ π.symbolSize * (250 * (m + 5) ^ 2)` whenever `4 ≤ t` and
`t ^ (5 ^ (max (d + 1) 2 + 2)) ≤ m`. -/
theorem bijPrefixExtCNF_ac0Frege_exp_lb (d m t : Nat) (ht4 : 4 ≤ t)
    (htm : t ^ (5 ^ (max (d + 1) 2 + 2)) ≤ m)
    (π : AC0FregeRefutation (bijPrefixExtCNF m) d) :
    2 ^ t ≤ π.symbolSize * (250 * (m + 5) ^ 2) := by
  have ht_pos : 1 ≤ m := by
    have hp : 1 ≤ t ^ (5 ^ (max (d + 1) 2 + 2)) := Nat.one_le_pow _ _ (by omega)
    omega
  let B := (9 * (m + 1) + 16) * (10 * ((m + 1) + 4)) + 1
  obtain ⟨π', hπ'_sz⟩ := ac0Frege_cnf_pullback (bijExtSubst m) (bijExtSubst_noXor m)
    (bijExtSubst_depth_le m) (by omega : 1 ≤ m + 2) (bijExtSubst_size_le m)
    (by omega : 1 ≤ B) (bijPrefixExt_pullback_hyps m ht_pos) π
  have hlb := bijectivePHP_ac0Frege_exp_lb (max (d + 1) 2) m t ht4 htm π'
  have hB_le : max (m + 2) B ≤ 250 * (m + 5) ^ 2 := by
    dsimp only [B]
    have hm2 : m + 2 ≤ 250 * (m + 5) ^ 2 := by nlinarith
    have hmB : (9 * (m + 1) + 16) * (10 * ((m + 1) + 4)) + 1 ≤ 250 * (m + 5) ^ 2 := by nlinarith
    exact max_le hm2 hmB
  have hmul : π.symbolSize * max (m + 2) B ≤ π.symbolSize * (250 * (m + 5) ^ 2) :=
    Nat.mul_le_mul_left _ hB_le
  exact le_trans hlb (le_trans hπ'_sz hmul)

/-- **Superpolynomial `AC⁰_d`-Frege Lower Bound on `bijPrefixExtCNF m`:**
for every fixed constant depth `d` and every polynomial bound `C * (cnfSize (bijPrefixExtCNF m) + 2) ^ k`,
there exists `m ≥ 4` such that every depth-`d` `AC⁰`-Frege refutation of `bijPrefixExtCNF m`
strictly exceeds the bound. -/
theorem bijPrefixExtCNF_ac0Frege_superpoly_lb (d : Nat) :
    ∀ C k : Nat, ∃ m : Nat,
      4 ≤ m ∧ (bijPrefixExtCNF m).Unsatisfiable ∧
      ∀ π : AC0FregeRefutation (bijPrefixExtCNF m) d,
        C * (cnfSize (bijPrefixExtCNF m) + 2) ^ k < π.symbolSize := by
  intro C k
  let E := 5 ^ (max (d + 1) 2 + 2)
  let A := 2 ^ E + 5
  let K := 2 * E * (k + 1)
  let Cbig := C * 42 ^ k * A ^ (2 * k + 2) * 250 + 250
  obtain ⟨r, hr2, hdom⟩ := exp_dominates_poly K Cbig
  let t := r + 4
  have ht4 : 4 ≤ t := by omega
  let m := t ^ E
  have hm4 : 4 ≤ m := by
    have hpow : t ^ 1 ≤ t ^ E := Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ 5 (by decide))
    have ht1 : t ^ 1 = t := Nat.pow_one t
    dsimp only [m]; omega
  refine ⟨m, hm4, bijPrefixExtCNF_unsat m, fun π => ?_⟩
  have hlb := bijPrefixExtCNF_ac0Frege_exp_lb d m t ht4 (le_refl m) π
  have hm5_le : m + 5 ≤ A * (r + 2) ^ E := by
    have ht_le : t ≤ 2 * (r + 2) := by dsimp only [t]; omega
    have hm_le : m ≤ 2 ^ E * (r + 2) ^ E := by
      dsimp only [m]
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left ht_le E
    have hpow1 : 1 ≤ (r + 2) ^ E := Nat.one_le_pow E (r + 2) (by omega)
    calc m + 5 ≤ 2 ^ E * (r + 2) ^ E + 5 * (r + 2) ^ E := by omega
      _ = A * (r + 2) ^ E := by dsimp only [A]; ring
  have hcs_le : cnfSize (bijPrefixExtCNF m) + 2 ≤ 42 * A ^ 2 * (r + 2) ^ (2 * E) := by
    have h1 := bijPrefixExtCNF_cnfSize_le m
    have h2 : 1 ≤ (m + 2) ^ 2 := Nat.one_le_pow 2 (m + 2) (by omega)
    have h3 : cnfSize (bijPrefixExtCNF m) + 2 ≤ 42 * (m + 2) ^ 2 := by omega
    have h4 : (m + 2) ^ 2 ≤ (A * (r + 2) ^ E) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h5 : (A * (r + 2) ^ E) ^ 2 = A ^ 2 * (r + 2) ^ (2 * E) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm E 2]
    calc cnfSize (bijPrefixExtCNF m) + 2 ≤ 42 * (m + 2) ^ 2 := h3
      _ ≤ 42 * (A * (r + 2) ^ E) ^ 2 := Nat.mul_le_mul_left 42 h4
      _ = 42 * A ^ 2 * (r + 2) ^ (2 * E) := by rw [h5, Nat.mul_assoc]
  have hm_sq : 250 * (m + 5) ^ 2 ≤ 250 * A ^ 2 * (r + 2) ^ (2 * E) := by
    have h1 : (m + 5) ^ 2 ≤ (A * (r + 2) ^ E) ^ 2 := Nat.pow_le_pow_left hm5_le 2
    have h2 : (A * (r + 2) ^ E) ^ 2 = A ^ 2 * (r + 2) ^ (2 * E) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm E 2]
    calc 250 * (m + 5) ^ 2 ≤ 250 * (A * (r + 2) ^ E) ^ 2 := Nat.mul_le_mul_left 250 h1
      _ = 250 * A ^ 2 * (r + 2) ^ (2 * E) := by rw [h2, Nat.mul_assoc]
  have hprod : C * (cnfSize (bijPrefixExtCNF m) + 2) ^ k * (250 * (m + 5) ^ 2) <
      2 ^ t := by
    have hpow_cs : (cnfSize (bijPrefixExtCNF m) + 2) ^ k ≤
        42 ^ k * A ^ (2 * k) * (r + 2) ^ (2 * E * k) := by
      calc (cnfSize (bijPrefixExtCNF m) + 2) ^ k
          ≤ (42 * A ^ 2 * (r + 2) ^ (2 * E)) ^ k := Nat.pow_le_pow_left hcs_le k
        _ = 42 ^ k * (A ^ 2) ^ k * ((r + 2) ^ (2 * E)) ^ k := by
              rw [Nat.mul_pow, Nat.mul_pow]
        _ = 42 ^ k * A ^ (2 * k) * (r + 2) ^ (2 * E * k) := by
              rw [← Nat.pow_mul, ← Nat.pow_mul]
    have hK_eq : (r + 2) ^ (2 * E * k) * (r + 2) ^ (2 * E) = (r + 2) ^ K := by
      rw [← Nat.pow_add]
      dsimp only [K]; ring_nf
    have hmul_bound : C * (cnfSize (bijPrefixExtCNF m) + 2) ^ k * (250 * (m + 5) ^ 2) ≤
        Cbig * (r + 2) ^ K := by
      calc C * (cnfSize (bijPrefixExtCNF m) + 2) ^ k * (250 * (m + 5) ^ 2)
          ≤ C * (42 ^ k * A ^ (2 * k) * (r + 2) ^ (2 * E * k)) *
              (250 * A ^ 2 * (r + 2) ^ (2 * E)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left C hpow_cs) hm_sq
        _ = (C * 42 ^ k * (A ^ (2 * k) * A ^ 2) * 250) *
              ((r + 2) ^ (2 * E * k) * (r + 2) ^ (2 * E)) := by ring
        _ = (C * 42 ^ k * A ^ (2 * k + 2) * 250) * (r + 2) ^ K := by
              rw [← Nat.pow_add, hK_eq]
        _ ≤ Cbig * (r + 2) ^ K := by
              exact Nat.mul_le_mul_right _ (by dsimp only [Cbig]; omega)
    have h2t : 2 ^ r ≤ 2 ^ t := Nat.pow_le_pow_right Nat.two_pos (by dsimp only [t]; omega)
    omega
  by_contra hle
  push Not at hle
  have hle_mul := Nat.mul_le_mul_right (250 * (m + 5) ^ 2) hle
  omega

/-! ## Section 3: Unconditional All-Field `AC⁰_d-Frege ⋈_p NS_F` Incomparability & Synthesis -/

/-- If a `CNFProofSystem` `S` refutes `bijPrefixExtCNF m` in polynomial size, then
`ac0PKFregeSystem d` cannot `p`-simulate `S`. -/
theorem ac0PKFrege_cannot_p_simulate_of_bijPrefixExt_poly (d : Nat) (S : CNFProofSystem)
    (hpoly : ∃ C_s d_s : Nat, 1 ≤ d_s ∧ ∀ m : Nat,
      ∃ π : S.Proof (bijPrefixExtCNF m), S.size π ≤ C_s * (m + 2) ^ d_s) :
    ¬ PSimulates (ac0PKFregeSystem d) S := by
  intro hsim
  obtain ⟨C, k, hsim_sz⟩ := hsim
  obtain ⟨C_s, d_s, _, hS_poly⟩ := hpoly
  let E := 5 ^ (max (d + 1) 2 + 2)
  let A := 2 ^ E + 5
  let D := max d_s 2
  let K := E * (D * k + 2)
  let Cbig := C * (40 + C_s + 3 + 2) ^ k * A ^ (D * k + 2) * 250 + 250
  obtain ⟨r, _, hdom⟩ := exp_dominates_poly K Cbig
  let t := r + 4
  have ht4 : 4 ≤ t := by omega
  let m := t ^ E
  obtain ⟨π_S, hπ_S⟩ := hS_poly m
  obtain ⟨π_ac0, hπ_ac0⟩ := hsim_sz π_S
  have hlb := bijPrefixExtCNF_ac0Frege_exp_lb d m t ht4 (le_refl m) π_ac0
  have hm5_le : m + 5 ≤ A * (r + 2) ^ E := by
    have ht_le : t ≤ 2 * (r + 2) := by dsimp only [t]; omega
    have hm_le : m ≤ 2 ^ E * (r + 2) ^ E := by
      dsimp only [m]
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left ht_le E
    have hpow1 : 1 ≤ (r + 2) ^ E := Nat.one_le_pow E (r + 2) (by omega)
    calc m + 5 ≤ 2 ^ E * (r + 2) ^ E + 5 * (r + 2) ^ E := by omega
      _ = A * (r + 2) ^ E := by dsimp only [A]; ring
  have hm2_le : m + 2 ≤ A * (r + 2) ^ E := by omega
  have hbase_le : S.size π_S + cnfSize (bijPrefixExtCNF m) + bijExtN m + 2 ≤
      (40 + C_s + 3 + 2) * A ^ D * (r + 2) ^ (E * D) := by
    have hcs := bijPrefixExtCNF_cnfSize_le m
    have hvars : bijExtN m ≤ 3 * (m + 2) ^ 2 := by dsimp only [bijExtN]; nlinarith
    have hpow2D : (m + 2) ^ 2 ≤ (m + 2) ^ D :=
      Nat.pow_le_pow_right (by omega) (le_max_right d_s 2)
    have hpowdsD : (m + 2) ^ d_s ≤ (m + 2) ^ D :=
      Nat.pow_le_pow_right (by omega) (le_max_left d_s 2)
    have hpow1 : 1 ≤ (m + 2) ^ D := Nat.one_le_pow D (m + 2) (by omega)
    have h1 : S.size π_S + cnfSize (bijPrefixExtCNF m) + bijExtN m + 2 ≤
        (40 + C_s + 3 + 2) * (m + 2) ^ D := by
      have hm_le1 := Nat.mul_le_mul_left 40 hpow2D
      have hv_le1 := Nat.mul_le_mul_left 3 hpow2D
      have hs_le1 := Nat.mul_le_mul_left C_s hpowdsD
      have hdist : (40 + C_s + 3 + 2) * (m + 2) ^ D =
          40 * (m + 2) ^ D + C_s * (m + 2) ^ D + 3 * (m + 2) ^ D + 2 * (m + 2) ^ D := by ring
      rw [hdist]
      omega
    have h2 : (m + 2) ^ D ≤ (A * (r + 2) ^ E) ^ D := Nat.pow_le_pow_left hm2_le D
    have h3 : (A * (r + 2) ^ E) ^ D = A ^ D * (r + 2) ^ (E * D) := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
    calc S.size π_S + cnfSize (bijPrefixExtCNF m) + bijExtN m + 2
        ≤ (40 + C_s + 3 + 2) * (m + 2) ^ D := h1
      _ ≤ (40 + C_s + 3 + 2) * (A ^ D * (r + 2) ^ (E * D)) := Nat.mul_le_mul_left _ (h3 ▸ h2)
      _ = (40 + C_s + 3 + 2) * A ^ D * (r + 2) ^ (E * D) := by ring
  have hpow_ac0 : (ac0PKFregeSystem d).size π_ac0 ≤
      C * (40 + C_s + 3 + 2) ^ k * A ^ (D * k) * (r + 2) ^ (E * D * k) := by
    have hpow_b := Nat.pow_le_pow_left hbase_le k
    have hrew : ((40 + C_s + 3 + 2) * A ^ D * (r + 2) ^ (E * D)) ^ k =
        (40 + C_s + 3 + 2) ^ k * A ^ (D * k) * (r + 2) ^ (E * D * k) := by
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    calc (ac0PKFregeSystem d).size π_ac0
        ≤ C * (S.size π_S + cnfSize (bijPrefixExtCNF m) + bijExtN m + 2) ^ k := hπ_ac0
      _ ≤ C * ((40 + C_s + 3 + 2) ^ k * A ^ (D * k) * (r + 2) ^ (E * D * k)) :=
            Nat.mul_le_mul_left C (hrew ▸ hpow_b)
      _ = C * (40 + C_s + 3 + 2) ^ k * A ^ (D * k) * (r + 2) ^ (E * D * k) := by ring
  have hm_sq : 250 * (m + 5) ^ 2 ≤ 250 * A ^ 2 * (r + 2) ^ (E * 2) := by
    have h1 : (m + 5) ^ 2 ≤ (A * (r + 2) ^ E) ^ 2 := Nat.pow_le_pow_left hm5_le 2
    have h2 : (A * (r + 2) ^ E) ^ 2 = A ^ 2 * (r + 2) ^ (E * 2) := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
    calc 250 * (m + 5) ^ 2 ≤ 250 * (A * (r + 2) ^ E) ^ 2 := Nat.mul_le_mul_left 250 h1
      _ = 250 * A ^ 2 * (r + 2) ^ (E * 2) := by rw [h2, Nat.mul_assoc]
  have hK_eq : (r + 2) ^ (E * D * k) * (r + 2) ^ (E * 2) = (r + 2) ^ K := by
    rw [← Nat.pow_add]
    dsimp only [K]; ring_nf
  have hsz_eq : (ac0PKFregeSystem d).size π_ac0 = π_ac0.symbolSize := rfl
  have h2t : 2 ^ r ≤ 2 ^ t := Nat.pow_le_pow_right Nat.two_pos (by dsimp only [t]; omega)
  have hfin : 2 ^ t ≤ Cbig * (r + 2) ^ K := by
    calc 2 ^ t ≤ π_ac0.symbolSize * (250 * (m + 5) ^ 2) := hlb
      _ ≤ (C * (40 + C_s + 3 + 2) ^ k * A ^ (D * k) * (r + 2) ^ (E * D * k)) *
            (250 * A ^ 2 * (r + 2) ^ (E * 2)) :=
          Nat.mul_le_mul (hsz_eq ▸ hpow_ac0) hm_sq
      _ = (C * (40 + C_s + 3 + 2) ^ k * (A ^ (D * k) * A ^ 2) * 250) *
            ((r + 2) ^ (E * D * k) * (r + 2) ^ (E * 2)) := by ring
      _ = (C * (40 + C_s + 3 + 2) ^ k * A ^ (D * k + 2) * 250) * (r + 2) ^ K := by
            rw [← Nat.pow_add, hK_eq]
      _ ≤ Cbig * (r + 2) ^ K := Nat.mul_le_mul_right _ (by dsimp only [Cbig]; omega)
  omega

/-- Over every field `F`, `ac0PKFregeSystem d` cannot `p`-simulate `nsCNFSystem F`. -/
theorem ac0PKFrege_cannot_p_simulate_ns_all_fields (d : Nat) (F : Type) [Field F] :
    ¬ PSimulates (ac0PKFregeSystem d) (nsCNFSystem F) :=
  ac0PKFrege_cannot_p_simulate_of_bijPrefixExt_poly d (nsCNFSystem F)
    ⟨35, 2, by decide, (bijPrefixExt_algebraic_poly_all_rings F).1⟩

/-- Over every field `F`, `ac0PKFregeSystem d` cannot `p`-simulate `algNSCNFSystem F`. -/
theorem ac0PKFrege_cannot_p_simulate_algNS_all_fields (d : Nat) (F : Type) [Field F] :
    ¬ PSimulates (ac0PKFregeSystem d) (algNSCNFSystem F) :=
  ac0PKFrege_cannot_p_simulate_of_bijPrefixExt_poly d (algNSCNFSystem F)
    ⟨350, 2, by decide, (bijPrefixExt_algebraic_poly_all_rings F).2.1⟩

/-- Over every field `F`, `ac0PKFregeSystem d` cannot `p`-simulate `pcCNFSystem F`. -/
theorem ac0PKFrege_cannot_p_simulate_pc_all_fields (d : Nat) (F : Type) [Field F] :
    ¬ PSimulates (ac0PKFregeSystem d) (pcCNFSystem F) :=
  ac0PKFrege_cannot_p_simulate_of_bijPrefixExt_poly d (pcCNFSystem F)
    (bijPrefixExt_algebraic_poly_all_rings F).2.2.1

/-- Over every field `F`, `ac0PKFregeSystem d` cannot `p`-simulate `pcrCNFSystem F`. -/
theorem ac0PKFrege_cannot_p_simulate_pcr_all_fields (d : Nat) (F : Type) [Field F] :
    ¬ PSimulates (ac0PKFregeSystem d) (pcrCNFSystem F) :=
  ac0PKFrege_cannot_p_simulate_of_bijPrefixExt_poly d (pcrCNFSystem F)
    (bijPrefixExt_algebraic_poly_all_rings F).2.2.2

/-- For every `1 ≤ d` and every field `F`, `nsCNFSystem F` cannot `p`-simulate
`ac0PKFregeSystem d`. -/
theorem ns_cannot_p_simulate_ac0PKFrege_all_fields {d : Nat} (hd : 1 ≤ d) (F : Type) [Field F] :
    ¬ PSimulates (nsCNFSystem F) (ac0PKFregeSystem d) :=
  fun h => (dagRes_vs_ns_incomparable_all_fields F).1
    (psimulates_trans h (ac0PKFrege_p_simulates_dagRes_ge hd))

/-- For every `1 ≤ d` and every field `F`, `algNSCNFSystem F` cannot `p`-simulate
`ac0PKFregeSystem d`. -/
theorem algNS_cannot_p_simulate_ac0PKFrege_all_fields {d : Nat} (hd : 1 ≤ d)
    (F : Type) [Field F] :
    ¬ PSimulates (algNSCNFSystem F) (ac0PKFregeSystem d) :=
  fun h => (dagRes_vs_algNS_incomparable_all_fields F).1
    (psimulates_trans h (ac0PKFrege_p_simulates_dagRes_ge hd))

/-- For every `1 ≤ d` and every field `F`, `pcCNFSystem F` cannot `p`-simulate
`ac0PKFregeSystem d`. -/
theorem pc_cannot_p_simulate_ac0PKFrege_all_fields {d : Nat} (hd : 1 ≤ d) (F : Type) [Field F] :
    ¬ PSimulates (pcCNFSystem F) (ac0PKFregeSystem d) :=
  fun h => (dagRes_vs_pc_incomparable_all_fields F).1
    (psimulates_trans h (ac0PKFrege_p_simulates_dagRes_ge hd))

/-- **All-Field `AC⁰_d-Frege ⋈_p NS_F` Incomparability (`ac0PKFrege_vs_ns_incomparable_all_fields`):**
for *every* depth `1 ≤ d` and *every* `[Field F]`, neither `ac0PKFregeSystem d` nor
`nsCNFSystem F` `p`-simulates the other. -/
theorem ac0PKFrege_vs_ns_incomparable_all_fields {d : Nat} (hd : 1 ≤ d) (F : Type) [Field F] :
    PIncomparable (ac0PKFregeSystem d) (nsCNFSystem F) :=
  ⟨ac0PKFrege_cannot_p_simulate_ns_all_fields d F,
   ns_cannot_p_simulate_ac0PKFrege_all_fields hd F⟩

/-- **All-Field `AC⁰_d-Frege ⋈_p AlgNS_F` Incomparability:**
for *every* depth `1 ≤ d` and *every* `[Field F]`, neither `ac0PKFregeSystem d` nor
`algNSCNFSystem F` `p`-simulates the other. -/
theorem ac0PKFrege_vs_algNS_incomparable_all_fields {d : Nat} (hd : 1 ≤ d)
    (F : Type) [Field F] :
    PIncomparable (ac0PKFregeSystem d) (algNSCNFSystem F) :=
  ⟨ac0PKFrege_cannot_p_simulate_algNS_all_fields d F,
   algNS_cannot_p_simulate_ac0PKFrege_all_fields hd F⟩

/-- **All-Field `AC⁰_d-Frege ⋈_p PC_F` Incomparability:**
for *every* depth `1 ≤ d` and *every* `[Field F]`, neither `ac0PKFregeSystem d` nor
`pcCNFSystem F` `p`-simulates the other. -/
theorem ac0PKFrege_vs_pc_incomparable_all_fields {d : Nat} (hd : 1 ≤ d) (F : Type) [Field F] :
    PIncomparable (ac0PKFregeSystem d) (pcCNFSystem F) :=
  ⟨ac0PKFrege_cannot_p_simulate_pc_all_fields d F,
   pc_cannot_p_simulate_ac0PKFrege_all_fields hd F⟩

/-- **Module-3 Grand Synthesis (`bikppw_bijective_php_ac0_frege_lb_synthesis`):**
unifies BIKPPW `AC⁰_d`-Frege exponential lower bounds on `bijectivePHPCNF`, the width-`≤ 3`
prefix-extension encoding `bijPrefixExtCNF m` with its all-ring algebraic collapse vs.
`AC⁰_d`-Frege superpolynomial lower bound, and unconditional all-field incomparabilities
`AC⁰_d-Frege ⋈_p NS_F`, `AC⁰_d-Frege ⋈_p AlgNS_F`, and `AC⁰_d-Frege ⋈_p PC_F` alongside
`AC⁰_d-Frege ⊊_p PK-Frege ≤_p Frege`. -/
theorem bikppw_bijective_php_ac0_frege_lb_synthesis :
    (∀ d n m : Nat, 4 ≤ m → m ^ (5 ^ (d + 2)) ≤ n →
      ∀ π : AC0FregeRefutation (bijectivePHPCNF n) d, 2 ^ m ≤ π.symbolSize) ∧
    (∀ m : Nat, cnfSize (bijPrefixExtCNF m) ≤ 40 * (m + 2) ^ 2 ∧
      (∀ c ∈ bijPrefixExtCNF m, c.length ≤ 3) ∧
      (bijPrefixExtCNF m).Unsatisfiable) ∧
    (∀ (R : Type) [CommRing R] [Nontrivial R],
      (∀ m : Nat, ∃ π : (nsCNFSystem R).Proof (bijPrefixExtCNF m),
        (nsCNFSystem R).size π ≤ 35 * (m + 2) ^ 2) ∧
      (∀ m : Nat, ∃ π : (algNSCNFSystem R).Proof (bijPrefixExtCNF m),
        (algNSCNFSystem R).size π ≤ 350 * (m + 2) ^ 2)) ∧
    (∀ d : Nat, StrictPSimulates pkFregeSystem (ac0PKFregeSystem d) ∧
      PSimulates fregeSystem pkFregeSystem ∧
      ¬ PSimulates (ac0PKFregeSystem d) fregeSystem) ∧
    (∀ d : Nat, ∀ (F : Type) [Field F],
      ¬ PSimulates (ac0PKFregeSystem d) (pcrCNFSystem F)) ∧
    (∀ d : Nat, 1 ≤ d → ∀ (F : Type) [Field F],
      PIncomparable (ac0PKFregeSystem d) (nsCNFSystem F) ∧
      PIncomparable (ac0PKFregeSystem d) (algNSCNFSystem F) ∧
      PIncomparable (ac0PKFregeSystem d) (pcCNFSystem F)) :=
  ⟨bijectivePHP_ac0Frege_exp_lb,
   fun m => ⟨bijPrefixExtCNF_cnfSize_le m, bijPrefixExtCNF_width_le m, bijPrefixExtCNF_unsat m⟩,
   fun R _ _ =>
     ⟨(bijPrefixExt_algebraic_poly_all_rings R).1,
      (bijPrefixExt_algebraic_poly_all_rings R).2.1⟩,
   bijectivePHP_ac0PKFrege_strict_hierarchy_bounds,
   ac0PKFrege_cannot_p_simulate_pcr_all_fields,
   fun _ hd F _ =>
     ⟨ac0PKFrege_vs_ns_incomparable_all_fields hd F,
      ac0PKFrege_vs_algNS_incomparable_all_fields hd F,
      ac0PKFrege_vs_pc_incomparable_all_fields hd F⟩⟩

end PNP.BIKPPWBijectivePHPAC0FregeLB
