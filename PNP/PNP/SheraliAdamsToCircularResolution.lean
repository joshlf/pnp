/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CircularResolutionToSheraliAdams
import PNP.SoSAndSheraliAdamsAtlas
import PNP.TreeCPCommunicationCore

/-!
# From Sherali–Adams (`SA`) to Circular Resolution (`CircRes`) & Exponential `Res` Separation

This module formalizes the reverse direction of Atserias and Lauria's (SAT 2019; ACM Trans.
Comput. Logic 2023) equivalence between Sherali–Adams (`SA`) and Circular Resolution
(`CircRes`), together with an explicit polynomial-size cyclic `CircRes` refutation of the
standard propositional Pigeonhole Principle `phpCNF n` exponentially separating `CircRes`
from general DAG Resolution (`DAGRes`) and Tree-Like Sherali–Adams (`TreeSA`):

1. **Monomial-Basis Clause Cancellation Engine (`elimPosVars`, `cancelResidual`):**
   - Identifies each multilinear monomial `m : Monomial n` with the all-negative canonical
     clause `monoToCClause m = {¬x_v | v ∈ m.vars}`, proving exact polynomial equivalence
     `cclausePoly (monoToCClause m) ≡ MLPoly.ofMono m 1` and injectivity.
   - Defines `elimPosVars` to peel off positive literals from any signed clause `(C, ±w)`
     using `2^p - 1` Symmetric Split / Symmetric Resolution steps of width `≤ C.width`.
   - Proves that whenever a signed clause residual `R` satisfies `∑_{(C, s) ∈ R} s · F(C) ≡ 0`
     modulo `x_v² = x_v`, `cancelResidual R` cancels `R` identically to `0` at every single
     canonical clause `C : CClause n` by linear independence of the monomial basis.

2. **Exact Width-Preserving Reverse Simulation for Junta-Axiom `SA` (`saJunta_to_circRes`):**
   - Compiles any `SAJuntaProof cnf` of degree `d` into a flow-balanced `CircResProof cnf`
     with **exact** `width ≤ d` and size linear in the proof's monomial expansion size plus
     axiom literal counts.

3. **Reverse Simulation for Linear-Clause `SheraliAdamsCore.SAProof` (`sheraliAdams_to_circRes`):**
   - Defines `symResChain` converting any linear clause inequality `J · (∑_{l ∈ C} l - 1)`
     into an explicit `CircRes` gadget (`Axiom` + `Weakening` + `SymRes`) with exact net flow
     `+w` at `D = juntaToCClause J`, `-w` at `D ∨ ¬l` for each `l ∈ C \ D`, and `0` elsewhere
     (handling contradictory juntas, tautological clauses, absorbed literals, and duplicate
     literals uniformly).
   - Compiles every `SAProof cnf` (and rational-coefficient `SAProofRat cnf`) into a
     flow-balanced `CircResProof cnf` (and `CircResProofRat cnf`) of width
     `≤ max π.degree (maxAxCombinedWidth π) ≤ π.degree + cnfWidth cnf` and size polynomial in
     monomial expansion size and axiom clause lengths.

4. **Polynomial-Size Cyclic `CircRes` Refutation of `phpCNF n` & Exponential `Res` Separation:**
   - Constructs `phpCircResProof n : CircResProof (phpCNF n)` with all unit flows (`flow = 1`),
     width `≤ n + 1`, polynomial size `≤ 3 * (n + 1)^4 + 2`, and a genuine directed 2-cycle
     `⊥ → [¬x_{0,0}] → ⊥` for every `n ≥ 1`.
   - Combines `phpCircResProof` with published exponential/superpolynomial lower bounds for
     `DAGResProof (phpCNF n)` (`TreeCPCommunicationCore.dagRes_php_exp_lower_bound`,
     `dagRes_php_superpoly_lower_bound`) and `TreeSAProof (phpCNF n)`
     (`SheraliAdamsPHPLowerBound.php_tree_sa_exp_lower_bound`) to prove unconditional
     separations `DAGRes ⊊_p CircRes` and `TreeSA ⊊_p CircRes` on the exact same `phpCNF n`.

## References

- Albert Atserias and Massimo Lauria (2019), *Circular (Yet Sound) Proofs in Propositional
  Logic*, Proc. SAT 2019, LNCS 11628, pp. 1–18, doi:10.1007/978-3-030-24258-9_1.
- Albert Atserias and Massimo Lauria (2023), *Circular (Yet Sound) Proofs in Propositional
  Logic*, ACM Trans. Comput. Logic 24(3), Article 20, pp. 1–26, doi:10.1145/3579997.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SheraliAdamsToCircularResolution

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.OptimalProofSystems
open PNP.SheraliAdamsCore
open PNP.CircularResolutionFlowCore
open PNP.CircularResolutionToSheraliAdams
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const
  intSum_comm)

/-! ## Section 1: Monomial-Basis Clauses & Positive-Literal Elimination Engine -/

/-- Canonical all-negative clause `{¬x_v | v ∈ m.vars}` whose falsifying junta is `m`. -/
def monoToCClause {n : Nat} (m : Monomial n) : CClause n :=
  CClause.ofClause (m.vars.map fun v => ⟨v, false⟩)

/-- Test whether every literal in canonical clause `C` has negative polarity (`sign = false`). -/
def isAllNeg {n : Nat} (C : CClause n) : Bool :=
  C.lits.all (fun l => !l.sign)

/-- Extract the canonical multilinear monomial `∏_{l ∈ C} x_{l.var}` of a clause `C`. -/
def cclauseToMono {n : Nat} (C : CClause n) : Monomial n :=
  Monomial.ofList (C.lits.map Lit.var)

/-- `monoToCClause (Monomial.one n)` is the empty canonical clause `CClause.empty n`. -/
@[simp] theorem monoToCClause_one (n : Nat) :
    monoToCClause (Monomial.one n) = CClause.empty n := rfl

/-- Every monomial clause `monoToCClause m` has all-negative literals (`isAllNeg = true`). -/
theorem monoToCClause_isAllNeg {n : Nat} (m : Monomial n) :
    isAllNeg (monoToCClause m) = true := by
  dsimp only [isAllNeg, monoToCClause]
  refine List.all_eq_true.mpr fun l hl => ?_
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp ((CClause.mem_ofClause _ l).mp hl)
  rfl

/-- `monoToCClause` is injective on `Monomial n`. -/
theorem monoToCClause_inj {n : Nat} {m₁ m₂ : Monomial n}
    (h : monoToCClause m₁ = monoToCClause m₂) : m₁ = m₂ := by
  refine Monomial.ext_mem fun v => ?_
  have hl : (⟨v, false⟩ : Lit n) ∈ (monoToCClause m₁).lits ↔
      (⟨v, false⟩ : Lit n) ∈ (monoToCClause m₂).lits := by rw [h]
  dsimp only [monoToCClause] at hl
  simp only [CClause.mem_ofClause, List.mem_map] at hl
  constructor
  · intro hv
    obtain ⟨w, hw, heq⟩ := hl.mp ⟨v, hv, rfl⟩
    cases heq; exact hw
  · intro hv
    obtain ⟨w, hw, heq⟩ := hl.mpr ⟨v, hv, rfl⟩
    cases heq; exact hw

/-- Every all-negative canonical clause `C` is recovered by `monoToCClause (cclauseToMono C)`. -/
theorem monoToCClause_cclauseToMono {n : Nat} {C : CClause n} (h : isAllNeg C = true) :
    monoToCClause (cclauseToMono C) = C := by
  refine CClause.ext_mem fun l => ?_
  dsimp only [monoToCClause, cclauseToMono]
  rw [CClause.mem_ofClause, List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨x, hxC, hxv⟩ := List.mem_map.mp ((Monomial.mem_ofList _ v).mp hv)
    have hsign : (!x.sign) = true := List.all_eq_true.mp h x hxC
    rcases x with ⟨vx, (_ | _)⟩
    · dsimp only at hxv; subst hxv; exact hxC
    · cases hsign
  · intro hlC
    have hsign : (!l.sign) = true := List.all_eq_true.mp h l hlC
    rcases l with ⟨vl, (_ | _)⟩
    · exact ⟨vl, (Monomial.mem_ofList _ vl).mpr (List.mem_map.mpr ⟨⟨vl, false⟩, hlC, rfl⟩), rfl⟩
    · cases hsign

/-- `cclauseToMono (monoToCClause m) = m` for every monomial `m`. -/
@[simp] theorem cclauseToMono_monoToCClause {n : Nat} (m : Monomial n) :
    cclauseToMono (monoToCClause m) = m :=
  monoToCClause_inj (monoToCClause_cclauseToMono (monoToCClause_isAllNeg m))

/-- `MLPoly.ofMono m 1` has coefficient `1` at `m` and `0` at every other monomial. -/
theorem coeff_ofMono_one {n : Nat} (m m' : Monomial n) :
    (MLPoly.ofMono m 1).coeff m' = if m = m' then 1 else 0 := by
  dsimp only [MLPoly.ofMono, MLPoly.coeff]
  simp only [show (1 : Int) ≠ 0 by decide, ↓reduceIte, intSum_cons, intSum_nil, Int.add_zero]

private theorem mul_var_ofMono_one_equiv {n : Nat} (v : Fin n) (m : Monomial n) :
    ((MLPoly.var v).mul (MLPoly.ofMono m 1)).Equiv
      (MLPoly.ofMono ((Monomial.var v).mul m) 1) := by
  intro m'
  dsimp only [MLPoly.var, MLPoly.ofMono, MLPoly.mul, MLPoly.coeff]
  simp only [show (1 : Int) ≠ 0 by decide, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
    List.map_cons, List.map_nil, List.append_nil, intSum_cons, intSum_nil, Int.add_zero,
    Int.mul_one]

/-- **Basis-Monomial Identity:** `cclausePoly (monoToCClause m) ≡ MLPoly.ofMono m 1`. -/
theorem cclausePoly_monoToCClause_equiv {n : Nat} (m : Monomial n) :
    (cclausePoly (monoToCClause m)).Equiv (MLPoly.ofMono m 1) := by
  have hgen : ∀ (vs : List (Fin n)),
      (JuntaTerm.mk (vs.map fun v => ⟨v, true⟩)).toMLPoly.Equiv
        (MLPoly.ofMono (Monomial.ofList vs) 1) := by
    intro vs
    induction vs with
    | nil =>
        intro m'
        change (MLPoly.one n).coeff m' = (MLPoly.ofMono (Monomial.one n) 1).coeff m'
        rw [MLPoly.coeff_one, coeff_ofMono_one]
    | cons v rest ih =>
        have hmul : (JuntaTerm.mk ((v :: rest).map fun u => ⟨u, true⟩)).toMLPoly.Equiv
            ((MLPoly.var v).mul (JuntaTerm.mk (rest.map fun u => ⟨u, true⟩)).toMLPoly) := by
          have h1 := JuntaTerm.toMLPoly_mul_equiv (JuntaTerm.ofLit ⟨v, true⟩)
            (JuntaTerm.mk (rest.map fun u => ⟨u, true⟩))
          have h2 := JuntaTerm.toMLPoly_ofLit_equiv (⟨v, true⟩ : Lit n)
          exact h1.trans (MLPoly.equiv_mul h2 (MLPoly.Equiv.refl _))
        have hmono : (Monomial.var v).mul (Monomial.ofList rest) = Monomial.ofList (v :: rest) := by
          refine Monomial.ext_mem fun w => ?_
          simp only [Monomial.mem_mul, Monomial.mem_ofList, Monomial.var, List.mem_singleton,
            List.mem_cons, List.not_mem_nil, or_false]
        refine hmul.trans ?_
        refine (MLPoly.equiv_mul (MLPoly.Equiv.refl _) ih).trans ?_
        rw [← hmono]
        exact mul_var_ofMono_one_equiv v (Monomial.ofList rest)
  have hmem : ∀ l : Lit n, l ∈ (cclauseJunta (monoToCClause m)).lits ↔
      l ∈ (m.vars.map fun v => (⟨v, true⟩ : Lit n)) := by
    intro l
    dsimp only [cclauseJunta, monoToCClause]
    simp only [List.mem_map, CClause.mem_ofClause]
    constructor
    · rintro ⟨x, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨v, false⟩, ⟨v, hv, rfl⟩, rfl⟩
  have hof : Monomial.ofList m.vars = m :=
    Monomial.ext_mem fun v => Monomial.mem_ofList m.vars v
  refine (JuntaTerm.toMLPoly_equiv_of_mem_iff hmem).trans ?_
  simpa only [hof] using hgen m.vars

/-- Coefficient evaluation of `cclausePoly` on an all-negative clause `C`:
returns `1` iff `C = monoToCClause m`, and `0` otherwise. -/
theorem coeff_cclausePoly_of_isAllNeg {n : Nat} {C : CClause n} (hneg : isAllNeg C = true)
    (m : Monomial n) :
    (cclausePoly C).coeff m = if C = monoToCClause m then 1 else 0 := by
  have hC := monoToCClause_cclauseToMono hneg
  conv_lhs => rw [← hC]
  rw [cclausePoly_monoToCClause_equiv (cclauseToMono C) m, coeff_ofMono_one]
  by_cases hm : cclauseToMono C = m
  · subst hm; simp only [hC, ↓reduceIte]
  · have hne : C ≠ monoToCClause m := fun heq => hm (by rw [heq, cclauseToMono_monoToCClause])
    simp only [hm, hne, ↓reduceIte]

/-- Polynomial conservation for pure `Split` / `SymRes` step lists: summing `netFlow steps C *
(cclausePoly C).coeff m` over any duplicate-free superset `S` of active clauses yields `0`. -/
theorem splitSymRes_netFlow_poly_zero {n : Nat} (steps : List (CircResStep n))
    (honly : ∀ s ∈ steps, (∃ b v, s.rule = .split b v) ∨ (∃ b v, s.rule = .symRes b v))
    (S : List (CClause n)) (hnd : S.Nodup)
    (hprem : ∀ s ∈ steps, ∀ C ∈ s.rule.premises, C ∈ S)
    (hconc : ∀ s ∈ steps, ∀ C ∈ s.rule.conclusions, C ∈ S) (m : Monomial n) :
    intSum S (fun C => netFlow steps C * (cclausePoly C).coeff m) = 0 := by
  induction steps with
  | nil =>
      have hz : ∀ C ∈ S, netFlow ([] : List (CircResStep n)) C * (cclausePoly C).coeff m = 0 :=
        fun C _ => by simp only [netFlow_nil, Int.zero_mul]
      rw [intSum_congr (g := fun _ => (0 : Int)) hz, intSum_const, Int.mul_zero]
  | cons s rest ih =>
      have hsplit : intSum S (fun C => netFlow (s :: rest) C * (cclausePoly C).coeff m) =
          intSum S (fun C => netFlow [s] C * (cclausePoly C).coeff m) +
          intSum S (fun C => netFlow rest C * (cclausePoly C).coeff m) := by
        rw [← intSum_add]
        exact intSum_congr fun C _ => by rw [netFlow_cons]; ring
      rw [hsplit, ih (fun x hx => honly x (List.mem_cons_of_mem _ hx))
        (fun x hx => hprem x (List.mem_cons_of_mem _ hx))
        (fun x hx => hconc x (List.mem_cons_of_mem _ hx)), Int.add_zero]
      -- Single `split` or `symRes` step sums to `0` over `S`:
      have hsingle_val : ∀ (A : CClause n), A ∈ S →
          intSum S (fun C => (if A = C then (s.flow : Int) else 0) * (cclausePoly C).coeff m) =
            (s.flow : Int) * (cclausePoly A).coeff m := fun A hA => by
        have hgen : ∀ (l : List (CClause n)), l.Nodup → A ∈ l →
            intSum l (fun C => (if A = C then (s.flow : Int) else 0) * (cclausePoly C).coeff m) =
              (s.flow : Int) * (cclausePoly A).coeff m := by
          intro l
          induction l with
          | nil => intro _ hm; cases hm
          | cons X xs ihl =>
              intro hl_nd hmem
              obtain ⟨hX_nin, hxs_nd⟩ := List.nodup_cons.mp hl_nd
              rw [intSum_cons]
              rcases List.mem_cons.mp hmem with hAX | hrest
              · subst hAX
                simp only [↓reduceIte]
                have hz : intSum xs (fun C => (if A = C then (s.flow : Int) else 0) *
                    (cclausePoly C).coeff m) = 0 := by
                  have hz' : ∀ C ∈ xs, (if A = C then (s.flow : Int) else 0) *
                      (cclausePoly C).coeff m = 0 := fun C hC => by
                    have hne : A ≠ C := fun h => hX_nin (h ▸ hC)
                    simp only [hne, ↓reduceIte, Int.zero_mul]
                  rw [intSum_congr (g := fun _ => (0 : Int)) hz', intSum_const, Int.mul_zero]
                rw [hz, Int.add_zero]
              · have hne : A ≠ X := fun h => hX_nin (h ▸ hrest)
                simp only [hne, ↓reduceIte, Int.zero_mul, Int.zero_add]
                exact ihl hxs_nd hrest
        exact hgen S hnd hA
      have h1 := honly s List.mem_cons_self
      rcases s with ⟨r, w⟩
      rcases h1 with ⟨base, v, hr⟩ | ⟨base, v, hr⟩
      · subst hr
        have hbS : base ∈ S := hprem _ List.mem_cons_self base List.mem_cons_self
        have hpS : base.insert ⟨v, true⟩ ∈ S :=
          hconc _ List.mem_cons_self _ List.mem_cons_self
        have hnS : base.insert ⟨v, false⟩ ∈ S :=
          hconc _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hrew : intSum S (fun C => netFlow [⟨.split base v, w⟩] C * (cclausePoly C).coeff m) =
            intSum S (fun C => (if base.insert ⟨v, true⟩ = C then (w : Int) else 0) *
              (cclausePoly C).coeff m) +
            intSum S (fun C => (if base.insert ⟨v, false⟩ = C then (w : Int) else 0) *
              (cclausePoly C).coeff m) -
            intSum S (fun C => (if base = C then (w : Int) else 0) *
              (cclausePoly C).coeff m) := by
          rw [← intSum_add, ← intSum_sub]
          refine intSum_congr fun C _ => ?_
          rw [netFlow_singleton_split]; ring
        rw [hrew, hsingle_val _ hpS, hsingle_val _ hnS, hsingle_val _ hbS]
        have hsp := cclausePoly_split_equiv base v m
        rw [MLPoly.coeff_add] at hsp
        rw [hsp]; ring
      · subst hr
        have hbS : base ∈ S := hconc _ List.mem_cons_self base List.mem_cons_self
        have hpS : base.insert ⟨v, true⟩ ∈ S :=
          hprem _ List.mem_cons_self _ List.mem_cons_self
        have hnS : base.insert ⟨v, false⟩ ∈ S :=
          hprem _ List.mem_cons_self _ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hrew : intSum S (fun C => netFlow [⟨.symRes base v, w⟩] C * (cclausePoly C).coeff m) =
            intSum S (fun C => (if base = C then (w : Int) else 0) * (cclausePoly C).coeff m) -
            intSum S (fun C => (if base.insert ⟨v, true⟩ = C then (w : Int) else 0) *
              (cclausePoly C).coeff m) -
            intSum S (fun C => (if base.insert ⟨v, false⟩ = C then (w : Int) else 0) *
              (cclausePoly C).coeff m) := by
          rw [← intSum_sub, ← intSum_sub]
          refine intSum_congr fun C _ => ?_
          rw [netFlow_singleton_symRes]; ring
        rw [hrew, hsingle_val _ hbS, hsingle_val _ hpS, hsingle_val _ hnS]
        have hsr := cclausePoly_symRes_equiv base v m
        rw [MLPoly.coeff_add] at hsr
        rw [← hsr]; ring

/-- Signed weight helper: `sInt true w = +w`, `sInt false w = -w`. -/
def sInt (signPos : Bool) (w : Nat) : Int :=
  if signPos then (w : Int) else -(w : Int)

/-- Binary `Split`/`SymRes` expansion eliminating positive variables `posVars` from
`negC.insertList (posVars.map ⟨·, true⟩)` into all-negative monomial clauses.
Uses `2 ^ posVars.length - 1` steps of width `≤ negC.width + posVars.length`. -/
def elimPosVars {n : Nat} (negC : CClause n) :
    List (Fin n) → Bool → Nat → List (CircResStep n)
  | [], _, _ => []
  | v :: rest, signPos, w =>
      let base := negC.insertList (rest.map fun u => ⟨u, true⟩)
      let step : CircResStep n :=
        if signPos then ⟨.symRes base v, w⟩ else ⟨.split base v, w⟩
      step :: (elimPosVars negC rest signPos w ++
               elimPosVars (negC.insert ⟨v, false⟩) rest (!signPos) w)

/-- Exact step count of `elimPosVars`: `(elimPosVars negC posVars signPos w).length = 2 ^ posVars.length - 1`. -/
theorem elimPosVars_length {n : Nat} (negC : CClause n) (posVars : List (Fin n))
    (signPos : Bool) (w : Nat) :
    (elimPosVars negC posVars signPos w).length = 2 ^ posVars.length - 1 := by
  induction posVars generalizing negC signPos with
  | nil => rfl
  | cons v rest ih =>
      dsimp only [elimPosVars]
      rw [List.length_cons, List.length_append, ih negC signPos,
        ih (negC.insert ⟨v, false⟩) (!signPos), List.length_cons, Nat.pow_succ]
      have h1 : 1 ≤ 2 ^ rest.length := Nat.one_le_pow _ 2 (by decide)
      omega

private theorem width_insertList_le {n : Nat} (ls : List (Lit n)) (C : CClause n) :
    (C.insertList ls).width ≤ C.width + ls.length := by
  induction ls with
  | nil => simp only [CClause.insertList, List.length_nil, Nat.add_zero, Nat.le_refl]
  | cons l rest ih =>
      dsimp only [CClause.insertList]
      have h1 := CClause.width_insert_le l (C.insertList rest)
      rw [List.length_cons]
      omega

/-- Properties of every step emitted by `elimPosVars`: exact flow `w`, valid for any `cnf`,
strictly `split` or `symRes`, and `maxWidth ≤ negC.width + posVars.length`. -/
theorem elimPosVars_props {n : Nat} (cnf : CNF n) (negC : CClause n) (posVars : List (Fin n))
    (signPos : Bool) (w : Nat) :
    ∀ s ∈ elimPosVars negC posVars signPos w,
      s.flow = w ∧ s.rule.isValid cnf = true ∧
      ((∃ b v, s.rule = .split b v) ∨ (∃ b v, s.rule = .symRes b v)) ∧
      s.rule.maxWidth ≤ negC.width + posVars.length := by
  induction posVars generalizing negC signPos with
  | nil => intro _ h; cases h
  | cons v rest ih =>
      intro s hs
      dsimp only [elimPosVars] at hs
      rcases List.mem_cons.mp hs with rfl | hrest
      · let base := negC.insertList (rest.map fun u => ⟨u, true⟩)
        have hbw : base.width ≤ negC.width + rest.length := by
          have h1 := width_insertList_le (rest.map fun u => ⟨u, true⟩) negC
          rw [List.length_map] at h1
          exact h1
        have hbp : (base.insert ⟨v, true⟩).width ≤ negC.width + (v :: rest).length := by
          have := CClause.width_insert_le ⟨v, true⟩ base
          rw [List.length_cons]; omega
        have hbn : (base.insert ⟨v, false⟩).width ≤ negC.width + (v :: rest).length := by
          have := CClause.width_insert_le ⟨v, false⟩ base
          rw [List.length_cons]; omega
        cases signPos with
        | true =>
            refine ⟨rfl, rfl, Or.inr ⟨base, v, rfl⟩, ?_⟩
            dsimp only [CircResRule.maxWidth]
            dsimp only [base] at hbw hbp hbn
            rw [List.length_cons] at hbp hbn ⊢
            exact Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨hbp, hbn⟩⟩
        | false =>
            refine ⟨rfl, rfl, Or.inl ⟨base, v, rfl⟩, ?_⟩
            dsimp only [CircResRule.maxWidth]
            dsimp only [base] at hbw hbp hbn
            rw [List.length_cons] at hbp hbn ⊢
            exact Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨hbp, hbn⟩⟩
      · rcases List.mem_append.mp hrest with h1 | h2
        · obtain ⟨hf, hv, ho, hw⟩ := ih negC signPos s h1
          rw [List.length_cons]
          exact ⟨hf, hv, ho, by omega⟩
        · obtain ⟨hf, hv, ho, hw⟩ := ih (negC.insert ⟨v, false⟩) (!signPos) s h2
          have hnw := CClause.width_insert_le ⟨v, false⟩ negC
          rw [List.length_cons]
          exact ⟨hf, hv, ho, by omega⟩

/-- Exact net flow of `elimPosVars` on every non-all-negative clause `D` (`isAllNeg D = false`):
cancels `(negC.insertList (posVars.map ⟨·, true⟩), sInt signPos w)` and leaves `0` on all
other non-all-negative clauses. -/
theorem netFlow_elimPosVars_of_not_allNeg {n : Nat} (negC : CClause n) (hneg : isAllNeg negC = true)
    (posVars : List (Fin n)) (signPos : Bool) (w : Nat) {D : CClause n}
    (hD : isAllNeg D = false) :
    netFlow (elimPosVars negC posVars signPos w) D =
      if negC.insertList (posVars.map fun u => ⟨u, true⟩) = D then -sInt signPos w else 0 := by
  induction posVars generalizing negC signPos with
  | nil =>
      dsimp only [elimPosVars]
      rw [netFlow_nil]
      have hne : negC ≠ D := fun heq => by rw [heq, hD] at hneg; cases hneg
      simp [hne, CClause.insertList]
  | cons v rest ih =>
      dsimp only [elimPosVars]
      let base := negC.insertList (rest.map fun u => ⟨u, true⟩)
      have hneg' : isAllNeg (negC.insert ⟨v, false⟩) = true := by
        dsimp only [isAllNeg] at hneg ⊢
        refine List.all_eq_true.mpr fun l hl => ?_
        rcases (CClause.mem_insert ⟨v, false⟩ l negC).mp hl with rfl | hl0
        · rfl
        · exact List.all_eq_true.mp hneg l hl0
      have hbase_neg : (negC.insert ⟨v, false⟩).insertList (rest.map fun u => ⟨u, true⟩) =
          base.insert ⟨v, false⟩ := by
        refine CClause.ext_mem fun x => ?_
        dsimp only [base]
        simp only [CClause.mem_insertList, CClause.mem_insert]
        tauto
      have htarget : negC.insertList ((v :: rest).map fun u => ⟨u, true⟩) =
          base.insert ⟨v, true⟩ := rfl
      rw [netFlow_cons, netFlow_append, ih negC hneg signPos,
        ih (negC.insert ⟨v, false⟩) hneg' (!signPos), hbase_neg, htarget]
      cases signPos with
      | true =>
          simp only [↓reduceIte, Bool.not_true, sInt, netFlow_singleton_symRes]
          dsimp only [base]
          by_cases h2 : (negC.insertList (rest.map fun u => ⟨u, true⟩)).insert ⟨v, true⟩ = D <;>
            by_cases h3 : (negC.insertList (rest.map fun u => ⟨u, true⟩)).insert ⟨v, false⟩ = D <;>
            by_cases h1 : negC.insertList (rest.map fun u => ⟨u, true⟩) = D <;>
            (simp only [h2, h3, ↓reduceIte, Bool.false_eq_true]; simp only [h1, ↓reduceIte]; omega)
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, sInt, netFlow_singleton_split]
          dsimp only [base]
          by_cases h2 : (negC.insertList (rest.map fun u => ⟨u, true⟩)).insert ⟨v, true⟩ = D <;>
            by_cases h3 : (negC.insertList (rest.map fun u => ⟨u, true⟩)).insert ⟨v, false⟩ = D <;>
            by_cases h1 : negC.insertList (rest.map fun u => ⟨u, true⟩) = D <;>
            (simp only [h2, h3, ↓reduceIte, Bool.false_eq_true]; simp only [h1, ↓reduceIte]; omega)

/-- Positive-polarity variables of canonical clause `C` (`l.sign = true`). -/
def cclausePosVars {n : Nat} (C : CClause n) : List (Fin n) :=
  (C.lits.filter (fun l => l.sign)).map Lit.var

/-- Negative-polarity subclause of canonical clause `C` (`l.sign = false`). -/
def cclauseNegPart {n : Nat} (C : CClause n) : CClause n :=
  CClause.ofClause (C.lits.filter (fun l => !l.sign))

/-- `cclauseNegPart C` is always all-negative. -/
theorem cclauseNegPart_isAllNeg {n : Nat} (C : CClause n) :
    isAllNeg (cclauseNegPart C) = true := by
  dsimp only [isAllNeg, cclauseNegPart]
  refine List.all_eq_true.mpr fun l hl => ?_
  exact (List.mem_filter.mp ((CClause.mem_ofClause _ l).mp hl)).2

/-- Reconstructing `C` from its negative part and positive variables:
`(cclauseNegPart C).insertList ((cclausePosVars C).map ⟨·, true⟩) = C`. -/
theorem cclauseNegPart_insertList_posVars {n : Nat} (C : CClause n) :
    (cclauseNegPart C).insertList ((cclausePosVars C).map fun u => ⟨u, true⟩) = C := by
  refine CClause.ext_mem fun l => ?_
  dsimp only [cclauseNegPart, cclausePosVars]
  rw [CClause.mem_insertList, CClause.mem_ofClause, List.mem_map, List.mem_filter]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨hlC, _⟩)
    · obtain ⟨x, hx, hxu⟩ := List.mem_map.mp hu
      obtain ⟨hxC, hxs⟩ := List.mem_filter.mp hx
      rcases x with ⟨vx, (_ | _)⟩
      · cases hxs
      · dsimp only at hxu; subst hxu; exact hxC
    · exact hlC
  · intro hlC
    rcases l with ⟨vl, (_ | _)⟩
    · exact Or.inr ⟨hlC, rfl⟩
    · exact Or.inl ⟨vl, List.mem_map.mpr ⟨⟨vl, true⟩, List.mem_filter.mpr ⟨hlC, rfl⟩, rfl⟩, rfl⟩

/-- Exact width partition: `(cclauseNegPart C).width + (cclausePosVars C).length = C.width`. -/
theorem cclauseNegPart_width_add_posVars {n : Nat} (C : CClause n) :
    (cclauseNegPart C).width + (cclausePosVars C).length = C.width := by
  dsimp only [cclauseNegPart, cclausePosVars]
  rw [CClause.ofClause_width, List.length_map]
  dsimp only [CClause.width]
  have hnd : (C.lits.filter (fun l => !l.sign)).Nodup :=
    (nodup_of_isClauseSorted C.sorted).filter _
  have hcw : clauseWidth (C.lits.filter (fun l => !l.sign)) =
      (C.lits.filter (fun l => !l.sign)).length := by
    have h1 := length_dedupLits_le (C.lits.filter (fun l => !l.sign))
    have h2 := nodup_length_le_of_subset (C.lits.filter (fun l => !l.sign))
      (dedupLits (C.lits.filter (fun l => !l.sign))) hnd (fun x hx => mem_dedupLits.mpr hx)
    dsimp only [clauseWidth]; omega
  rw [hcw]
  have hpart : ∀ (ls : List (Lit n)),
      (ls.filter (fun l => !l.sign)).length + (ls.filter (fun l => l.sign)).length = ls.length := by
    intro ls
    induction ls with
    | nil => rfl
    | cons l rest ih =>
        rcases l with ⟨v, (_ | _)⟩ <;> simp only [List.filter_cons, Bool.not_false, Bool.not_true,
          ↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
  exact hpart C.lits

/-- Emit `Split`/`SymRes` cancellation steps for a single signed residual entry `(C, s)`. -/
def cancelEntry {n : Nat} (e : CClause n × Int) : List (CircResStep n) :=
  if e.2 = 0 then []
  else if 0 < e.2 then elimPosVars (cclauseNegPart e.1) (cclausePosVars e.1) true e.2.natAbs
  else elimPosVars (cclauseNegPart e.1) (cclausePosVars e.1) false e.2.natAbs

/-- Emit `Split`/`SymRes` cancellation steps for an entire signed clause residual list `R`. -/
def cancelResidual {n : Nat} (R : List (CClause n × Int)) : List (CircResStep n) :=
  R.flatMap cancelEntry

/-- Total signed residual weight assigned to clause `C` by list `R`. -/
def resWeight {n : Nat} (R : List (CClause n × Int)) (C : CClause n) : Int :=
  intSum R (fun e => if e.1 = C then e.2 else 0)

/-- Exact step count of `cancelEntry (C, s)`: at most `2 ^ (cclausePosVars C).length - 1`. -/
theorem cancelEntry_length_le {n : Nat} (e : CClause n × Int) :
    (cancelEntry e).length ≤ 2 ^ (cclausePosVars e.1).length - 1 := by
  dsimp only [cancelEntry]
  split_ifs
  · exact Nat.zero_le _
  · rw [elimPosVars_length]
  · rw [elimPosVars_length]

/-- Every step emitted by `cancelEntry (C, s)` has positive flow `|s|`, is valid for any `cnf`,
is strictly `split` or `symRes`, and has `maxWidth ≤ C.width`. -/
theorem cancelEntry_props {n : Nat} (cnf : CNF n) (e : CClause n × Int) :
    ∀ s ∈ cancelEntry e,
      0 < s.flow ∧ s.flow = e.2.natAbs ∧ s.rule.isValid cnf = true ∧
      ((∃ b v, s.rule = .split b v) ∨ (∃ b v, s.rule = .symRes b v)) ∧
      s.rule.maxWidth ≤ e.1.width := by
  intro s hs
  dsimp only [cancelEntry] at hs
  split_ifs at hs with h0 hpos
  · cases hs
  · obtain ⟨hf, hv, ho, hw⟩ := elimPosVars_props cnf (cclauseNegPart e.1) (cclausePosVars e.1)
      true e.2.natAbs s hs
    rw [cclauseNegPart_width_add_posVars] at hw
    exact ⟨by rw [hf]; omega, hf, hv, ho, hw⟩
  · obtain ⟨hf, hv, ho, hw⟩ := elimPosVars_props cnf (cclauseNegPart e.1) (cclausePosVars e.1)
      false e.2.natAbs s hs
    rw [cclauseNegPart_width_add_posVars] at hw
    exact ⟨by rw [hf]; omega, hf, hv, ho, hw⟩

/-- Exact net flow of `cancelEntry e` on every non-all-negative clause `D`. -/
theorem netFlow_cancelEntry_of_not_allNeg {n : Nat} (e : CClause n × Int)
    {D : CClause n} (hD : isAllNeg D = false) :
    netFlow (cancelEntry e) D = -(if e.1 = D then e.2 else 0) := by
  dsimp only [cancelEntry]
  by_cases h0 : e.2 = 0
  · simp only [h0, ↓reduceIte, netFlow_nil]
    split_ifs <;> rfl
  · by_cases hpos : 0 < e.2
    · simp only [h0, hpos, ↓reduceIte]
      rw [netFlow_elimPosVars_of_not_allNeg _ (cclauseNegPart_isAllNeg e.1) _ true _ hD,
        cclauseNegPart_insertList_posVars]
      dsimp only [sInt]
      have habs : (e.2.natAbs : Int) = e.2 := Int.natAbs_of_nonneg (by omega)
      rw [habs]
      by_cases h1 : e.1 = D <;> simp only [h1, ↓reduceIte, Int.neg_zero]
    · simp only [h0, hpos, ↓reduceIte]
      rw [netFlow_elimPosVars_of_not_allNeg _ (cclauseNegPart_isAllNeg e.1) _ false _ hD,
        cclauseNegPart_insertList_posVars]
      dsimp only [sInt]
      have habs : -(e.2.natAbs : Int) = e.2 := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, habs]
      by_cases h1 : e.1 = D <;> simp only [h1, ↓reduceIte, Int.neg_zero]

/-- Exact net flow of `cancelResidual R` on every non-all-negative clause `D`:
equals `-resWeight R D`. -/
theorem netFlow_cancelResidual_of_not_allNeg {n : Nat} (R : List (CClause n × Int))
    {D : CClause n} (hD : isAllNeg D = false) :
    netFlow (cancelResidual R) D = -resWeight R D := by
  induction R with
  | nil => simp only [cancelResidual, List.flatMap_nil, netFlow_nil, resWeight, intSum_nil, Int.neg_zero]
  | cons e rest ih =>
      dsimp only [cancelResidual] at ih ⊢
      rw [List.flatMap_cons, netFlow_append, netFlow_cancelEntry_of_not_allNeg e hD, ih]
      dsimp only [resWeight]
      rw [intSum_cons]
      omega

/-- **Master Monomial-Basis Cancellation Theorem (`cancelResidual_exact`):**
If a signed clause residual `R : List (CClause n × Int)` satisfies the multilinear polynomial
identity `∑_{(C, s) ∈ R} s · cclausePoly C ≡ 0`, then `cancelResidual R` cancels `R`
**identically at every canonical clause `C : CClause n`**:
`resWeight R C + netFlow (cancelResidual R) C = 0`. -/
theorem cancelResidual_exact {n : Nat} (R : List (CClause n × Int))
    (hzero : ∀ m : Monomial n, intSum R (fun e => e.2 * (cclausePoly e.1).coeff m) = 0)
    (C : CClause n) :
    resWeight R C + netFlow (cancelResidual R) C = 0 := by
  cases hneg : isAllNeg C with
  | false =>
      rw [netFlow_cancelResidual_of_not_allNeg R hneg]
      omega
  | true =>
      let m := cclauseToMono C
      have hC_eq : C = monoToCClause m := (monoToCClause_cclauseToMono hneg).symm
      let G := cancelResidual R
      let S := dedupLits (C :: R.map Prod.fst ++ activeClauses G)
      have hS_nd : S.Nodup := nodup_dedupLits _
      have hC_S : C ∈ S := mem_dedupLits.mpr (List.mem_append_left _ List.mem_cons_self)
      have hR_S : ∀ e ∈ R, e.1 ∈ S := fun e he =>
        mem_dedupLits.mpr (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩)))
      have hprem_S : ∀ s ∈ G, ∀ D ∈ s.rule.premises, D ∈ S := fun s hs D hD =>
        mem_dedupLits.mpr (List.mem_append_right _ (mem_activeClauses_of_premise hs hD))
      have hconc_S : ∀ s ∈ G, ∀ D ∈ s.rule.conclusions, D ∈ S := fun s hs D hD =>
        mem_dedupLits.mpr (List.mem_append_right _ (mem_activeClauses_of_conclusion hs hD))
      have honly : ∀ s ∈ G, (∃ b v, s.rule = .split b v) ∨ (∃ b v, s.rule = .symRes b v) := by
        intro s hs
        obtain ⟨e, _, hse⟩ := List.mem_flatMap.mp hs
        exact (cancelEntry_props [] e s hse).2.2.2.1
      -- 1. `∑_{D ∈ S} resWeight R D * (cclausePoly D).coeff m = 0`:
      have hres_sum : intSum S (fun D => resWeight R D * (cclausePoly D).coeff m) = 0 := by
        dsimp only [resWeight]
        have h1 : intSum S (fun D => intSum R (fun e => if e.1 = D then e.2 else 0) *
              (cclausePoly D).coeff m) =
            intSum R (fun e => intSum S (fun D => (if e.1 = D then e.2 else 0) *
              (cclausePoly D).coeff m)) := by
          calc intSum S (fun D => intSum R (fun e => if e.1 = D then e.2 else 0) *
                (cclausePoly D).coeff m)
              = intSum S (fun D => intSum R (fun e => (if e.1 = D then e.2 else 0) *
                  (cclausePoly D).coeff m)) :=
                intSum_congr fun D _ => intSum_mul_right _ _ _
            _ = intSum R (fun e => intSum S (fun D => (if e.1 = D then e.2 else 0) *
                  (cclausePoly D).coeff m)) := intSum_comm S R _
        have hsingle : ∀ e ∈ R,
            intSum S (fun D => (if e.1 = D then e.2 else 0) * (cclausePoly D).coeff m) =
              e.2 * (cclausePoly e.1).coeff m := fun e he => by
          have hgen : ∀ (l : List (CClause n)), l.Nodup → e.1 ∈ l →
              intSum l (fun D => (if e.1 = D then e.2 else 0) * (cclausePoly D).coeff m) =
                e.2 * (cclausePoly e.1).coeff m := by
            intro l
            induction l with
            | nil => intro _ hm; cases hm
            | cons X xs ihl =>
                intro hl_nd hmem
                obtain ⟨hX_nin, hxs_nd⟩ := List.nodup_cons.mp hl_nd
                rw [intSum_cons]
                rcases List.mem_cons.mp hmem with hEX | hrest
                · subst hEX
                  simp only [↓reduceIte]
                  have hz : intSum xs (fun D => (if e.1 = D then e.2 else 0) *
                      (cclausePoly D).coeff m) = 0 := by
                    have hz' : ∀ D ∈ xs, (if e.1 = D then e.2 else 0) *
                        (cclausePoly D).coeff m = 0 := fun D hD => by
                      have hne : e.1 ≠ D := fun h => hX_nin (h ▸ hD)
                      simp only [hne, ↓reduceIte, Int.zero_mul]
                    rw [intSum_congr (g := fun _ => (0 : Int)) hz', intSum_const, Int.mul_zero]
                  rw [hz, Int.add_zero]
                · have hne : e.1 ≠ X := fun h => hX_nin (h ▸ hrest)
                  simp only [hne, ↓reduceIte, Int.zero_mul, Int.zero_add]
                  exact ihl hxs_nd hrest
          exact hgen S hS_nd (hR_S e he)
        rw [h1, intSum_congr hsingle, hzero m]
      -- 2. `∑_{D ∈ S} netFlow G D * (cclausePoly D).coeff m = 0`:
      have hnet_sum := splitSymRes_netFlow_poly_zero G honly S hS_nd hprem_S hconc_S m
      -- 3. Combine: the combined sum over `S` equals `0`, yet every `D ≠ C` contributes `0`!
      have htot : intSum S (fun D => (resWeight R D + netFlow G D) * (cclausePoly D).coeff m) = 0 := by
        have hadd : intSum S (fun D => (resWeight R D + netFlow G D) * (cclausePoly D).coeff m) =
            intSum S (fun D => resWeight R D * (cclausePoly D).coeff m) +
            intSum S (fun D => netFlow G D * (cclausePoly D).coeff m) := by
          rw [← intSum_add]
          exact intSum_congr fun D _ => by ring
        rw [hadd, hres_sum, hnet_sum, Int.add_zero]
      have hpoint : ∀ D ∈ S,
          (resWeight R D + netFlow G D) * (cclausePoly D).coeff m =
            if D = C then resWeight R C + netFlow G C else 0 := fun D _ => by
        cases hDn : isAllNeg D with
        | false =>
            have hne : D ≠ C := fun heq => by rw [heq, hneg] at hDn; cases hDn
            have hcan := netFlow_cancelResidual_of_not_allNeg R hDn
            simp only [hne, ↓reduceIte, G]
            rw [hcan]; ring
        | true =>
            rw [coeff_cclausePoly_of_isAllNeg hDn m, ← hC_eq]
            by_cases hDC : D = C
            · subst hDC; simp only [↓reduceIte, Int.mul_one]
            · simp only [hDC, ↓reduceIte, Int.mul_zero]
      rw [intSum_congr hpoint] at htot
      have hsingleC : ∀ (l : List (CClause n)), l.Nodup → C ∈ l →
          intSum l (fun D => if D = C then resWeight R C + netFlow G C else 0) =
            resWeight R C + netFlow G C := by
        intro l
        induction l with
        | nil => intro _ hm; cases hm
        | cons X xs ihl =>
            intro hl_nd hmem
            obtain ⟨hX_nin, hxs_nd⟩ := List.nodup_cons.mp hl_nd
            rw [intSum_cons]
            rcases List.mem_cons.mp hmem with rfl | hrest
            · simp only [↓reduceIte]
              have hz : intSum xs (fun D => if D = C then resWeight R C + netFlow G C else 0) = 0 := by
                have hz' : ∀ D ∈ xs, (if D = C then resWeight R C + netFlow G C else 0) = 0 :=
                  fun D hD => by
                    have hne : D ≠ C := fun h => hX_nin (h ▸ hD)
                    simp only [hne, ↓reduceIte]
                rw [intSum_congr (g := fun _ => (0 : Int)) hz', intSum_const, Int.mul_zero]
              rw [hz, Int.add_zero]
            · have hne : X ≠ C := fun h => hX_nin (h ▸ hrest)
              simp only [hne, ↓reduceIte, Int.zero_add]
              exact ihl hxs_nd hrest
      rw [hsingleC S hS_nd hC_S] at htot
      exact htot

/-! ## Section 2: Junta Consistency, Monomial Size, & Exact `SAJunta → CircRes` -/

/-- Test whether a `JuntaTerm n` contains no complementary literal pair `(l, ¬l)`. -/
def isJuntaConsistent {n : Nat} (J : JuntaTerm n) : Bool :=
  J.lits.all (fun l => decide (negLit l ∉ J.lits))

/-- Number of negated literals `(1 - x_v)` (i.e. `l.sign = false`) in `dedupLits J.lits`. -/
def juntaNegCount {n : Nat} (J : JuntaTerm n) : Nat :=
  ((dedupLits J.lits).filter (fun l => !l.sign)).length

/-- Convert a `JuntaTerm n` to the canonical clause `C` whose falsifying junta equals `J`. -/
def juntaToCClause {n : Nat} (J : JuntaTerm n) : CClause n :=
  CClause.ofClause (J.lits.map negLit)

/-- If a junta is inconsistent (`∃ l, l ∈ J ∧ ¬l ∈ J`), its polynomial is identically `0`. -/
theorem junta_toMLPoly_zero_of_inconsistent {n : Nat} {J : JuntaTerm n}
    (hin : isJuntaConsistent J = false) : J.toMLPoly.Equiv (MLPoly.zero n) := by
  have hex : ∃ l ∈ J.lits, negLit l ∈ J.lits := by
    by_contra hno
    have htrue : isJuntaConsistent J = true :=
      List.all_eq_true.mpr fun l hl => decide_eq_true (fun hnl => hno ⟨l, hl, hnl⟩)
    rw [htrue] at hin; cases hin
  obtain ⟨l, hl, hnl⟩ := hex
  have h1 : J.toMLPoly.Equiv ((litPoly l).mul J.toMLPoly) := by
    have hm := JuntaTerm.toMLPoly_mul_equiv (JuntaTerm.ofLit l) J
    have hsame : ((JuntaTerm.ofLit l).mul J).toMLPoly.Equiv J.toMLPoly :=
      JuntaTerm.toMLPoly_equiv_of_mem_iff fun x => by
        dsimp only [JuntaTerm.mul, JuntaTerm.ofLit]
        rw [List.mem_append, List.mem_singleton]
        exact ⟨fun h => h.elim (fun hx => hx ▸ hl) id, Or.inr⟩
    exact hsame.symm.trans (hm.trans (MLPoly.equiv_mul (JuntaTerm.toMLPoly_ofLit_equiv l)
      (MLPoly.Equiv.refl _)))
  exact h1.trans (JuntaTerm.mul_litPoly_eq_zero_of_negLit_mem hnl)

/-- Exact polynomial identity: `cclausePoly (juntaToCClause J) ≡ J.toMLPoly`. -/
theorem cclausePoly_juntaToCClause_equiv {n : Nat} (J : JuntaTerm n) :
    (cclausePoly (juntaToCClause J)).Equiv J.toMLPoly := by
  refine JuntaTerm.toMLPoly_equiv_of_mem_iff fun x => ?_
  dsimp only [cclauseJunta, juntaToCClause]
  simp only [List.mem_map, CClause.mem_ofClause]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    simpa only [negLit_negLit] using hz
  · intro hx
    exact ⟨negLit x, ⟨x, hx, rfl⟩, negLit_negLit x⟩

/-- Exact width identity: `(juntaToCClause J).width = J.deg`. -/
@[simp] theorem juntaToCClause_width {n : Nat} (J : JuntaTerm n) :
    (juntaToCClause J).width = J.deg := by
  dsimp only [juntaToCClause, JuntaTerm.deg]
  rw [CClause.ofClause_width]
  have h1 : (dedupLits (J.lits.map negLit)).length ≤ (dedupLits J.lits).length := by
    have hsub : ∀ x ∈ dedupLits (J.lits.map negLit), x ∈ (dedupLits J.lits).map negLit := fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (mem_dedupLits.mp hx)
      exact List.mem_map.mpr ⟨y, mem_dedupLits.mpr hy, rfl⟩
    have hle := nodup_length_le_of_subset _ _ (nodup_dedupLits _) hsub
    rwa [List.length_map] at hle
  have h2 : (dedupLits J.lits).length ≤ (dedupLits (J.lits.map negLit)).length := by
    have hsub : ∀ x ∈ dedupLits J.lits, x ∈ (dedupLits (J.lits.map negLit)).map negLit := fun x hx =>
      List.mem_map.mpr ⟨negLit x, mem_dedupLits.mpr (List.mem_map.mpr ⟨x, mem_dedupLits.mp hx, rfl⟩),
        negLit_negLit x⟩
    have hle := nodup_length_le_of_subset _ _ (nodup_dedupLits _) hsub
    rwa [List.length_map] at hle
  dsimp only [clauseWidth]; omega

/-- Positive-literal count of `juntaToCClause J` equals `juntaNegCount J`. -/
theorem cclausePosVars_juntaToCClause_length {n : Nat} (J : JuntaTerm n) :
    (cclausePosVars (juntaToCClause J)).length = juntaNegCount J := by
  dsimp only [cclausePosVars, juntaToCClause, juntaNegCount]
  rw [List.length_map]
  have hnd1 : ((CClause.ofClause (J.lits.map negLit)).lits.filter (fun l => l.sign)).Nodup :=
    (nodup_of_isClauseSorted (CClause.ofClause (J.lits.map negLit)).sorted).filter _
  have hnd2 : ((dedupLits J.lits).filter (fun l => !l.sign)).Nodup :=
    (nodup_dedupLits J.lits).filter _
  have h1 : ((CClause.ofClause (J.lits.map negLit)).lits.filter (fun l => l.sign)).length ≤
      ((dedupLits J.lits).filter (fun l => !l.sign)).length := by
    have hsub : ∀ x ∈ (CClause.ofClause (J.lits.map negLit)).lits.filter (fun l => l.sign),
        x ∈ ((dedupLits J.lits).filter (fun l => !l.sign)).map negLit := by
      intro x hx
      obtain ⟨hxM, hxs⟩ := List.mem_filter.mp hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ((CClause.mem_ofClause _ x).mp hxM)
      exact List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨mem_dedupLits.mpr hy, hxs⟩, rfl⟩
    have hle := nodup_length_le_of_subset _ _ hnd1 hsub
    rwa [List.length_map] at hle
  have h2 : ((dedupLits J.lits).filter (fun l => !l.sign)).length ≤
      ((CClause.ofClause (J.lits.map negLit)).lits.filter (fun l => l.sign)).length := by
    have hsub : ∀ y ∈ (dedupLits J.lits).filter (fun l => !l.sign),
        y ∈ ((CClause.ofClause (J.lits.map negLit)).lits.filter (fun l => l.sign)).map negLit := by
      intro y hy
      obtain ⟨hyM, hys⟩ := List.mem_filter.mp hy
      exact List.mem_map.mpr ⟨negLit y, List.mem_filter.mpr
        ⟨(CClause.mem_ofClause _ _).mpr (List.mem_map.mpr ⟨y, mem_dedupLits.mp hyM, rfl⟩), hys⟩,
        negLit_negLit y⟩
    have hle := nodup_length_le_of_subset _ _ hnd2 hsub
    rwa [List.length_map] at hle
  omega

/-- Monomial expansion size of a junta-axiom `SAJuntaProof cnf`: sums `2 ^ negCount` plus
axiom clause-weakening overhead across all terms. -/
def saJuntaMonomialSize {n : Nat} {cnf : CNF n} (σ : SAJuntaProof cnf) : Nat :=
  natSum σ.axiomTerms (fun t =>
      (t.junta.mul (falsifyingJunta t.clause)).deg +
      2 ^ juntaNegCount (t.junta.mul (falsifyingJunta t.clause))) +
    natSum σ.juntaTerms (fun h => 2 ^ juntaNegCount h.junta)

private def saJuntaStage1 {n : Nat} (axT : List (SAJuntaAxTerm n)) : List (CircResStep n) :=
  axT.flatMap fun t =>
    if t.coeff = 0 then []
    else
      let D := juntaToCClause (t.junta.mul (falsifyingJunta t.clause))
      ⟨.axiomRule t.clause, t.coeff⟩ :: weakenTo (CClause.ofClause t.clause) D t.coeff

private def saJuntaResidual {n : Nat} (denom : Nat) (axT : List (SAJuntaAxTerm n))
    (juT : List (SAJuntaTerm n)) : List (CClause n × Int) :=
  (CClause.empty n, -(denom : Int)) ::
    (axT.map fun t => (juntaToCClause (t.junta.mul (falsifyingJunta t.clause)), (t.coeff : Int))) ++
    (juT.map fun h => (juntaToCClause h.junta, -(h.coeff : Int)))

private theorem saJuntaStage1_props {n : Nat} {cnf : CNF n} (axT : List (SAJuntaAxTerm n))
    (hvalid : ∀ t ∈ axT, t.clause ∈ cnf) (B : Nat)
    (hdeg : ∀ t ∈ axT, (t.junta.mul (falsifyingJunta t.clause)).deg ≤ B) :
    (∀ C : CClause n,
      netFlow (saJuntaStage1 axT) C =
        intSum axT (fun t =>
          if juntaToCClause (t.junta.mul (falsifyingJunta t.clause)) = C
          then (t.coeff : Int) else 0)) ∧
    (∀ s ∈ saJuntaStage1 axT, 0 < s.flow ∧ s.rule.isValid cnf = true ∧ s.rule.maxWidth ≤ B) ∧
    (saJuntaStage1 axT).length ≤
      natSum axT (fun t => (t.junta.mul (falsifyingJunta t.clause)).deg + 1) := by
  induction axT with
  | nil =>
      exact ⟨fun _ => rfl, (fun _ h => nomatch h), Nat.le_refl 0⟩
  | cons t rest ih =>
      obtain ⟨ih_net, ih_props, ih_len⟩ := ih
        (fun x hx => hvalid x (List.mem_cons_of_mem _ hx))
        (fun x hx => hdeg x (List.mem_cons_of_mem _ hx))
      have ht_mem : t.clause ∈ cnf := hvalid t List.mem_cons_self
      have ht_deg : (t.junta.mul (falsifyingJunta t.clause)).deg ≤ B := hdeg t List.mem_cons_self
      let D := juntaToCClause (t.junta.mul (falsifyingJunta t.clause))
      have hsub : ∀ l ∈ (CClause.ofClause t.clause).lits, l ∈ D.lits := fun l hl => by
        dsimp only [D, juntaToCClause, JuntaTerm.mul, falsifyingJunta]
        rw [CClause.mem_ofClause] at hl ⊢
        refine List.mem_map.mpr ⟨negLit l, List.mem_append_right _ ?_, negLit_negLit l⟩
        exact List.mem_map.mpr ⟨l, mem_dedupLits.mpr hl, rfl⟩
      have hDw : D.width ≤ B := by dsimp only [D]; rw [juntaToCClause_width]; exact ht_deg
      dsimp only [saJuntaStage1] at ih_net ih_props ih_len ⊢
      rw [List.flatMap_cons]
      split_ifs with hc0
      · refine ⟨fun C => ?_, ih_props, ?_⟩
        · rw [List.nil_append, ih_net C, intSum_cons, hc0]
          have hz : (if D = C then ((0 : Nat) : Int) else 0) = 0 := by split_ifs <;> rfl
          dsimp only [D] at hz
          rw [hz, Int.zero_add]
        · rw [List.nil_append, natSum_cons]; omega
      · have hc_pos : 0 < t.coeff := Nat.pos_of_ne_zero hc0
        refine ⟨fun C => ?_, fun s hs => ?_, ?_⟩
        · rw [List.cons_append, netFlow_cons, netFlow_append, netFlow_singleton_axiom,
            netFlow_weakenTo t.coeff hsub C, ih_net C, intSum_cons]
          dsimp only [D]
          by_cases h1 : CClause.ofClause t.clause = C <;>
            by_cases h2 : juntaToCClause (t.junta.mul (falsifyingJunta t.clause)) = C <;>
            simp only [h1, h2, ↓reduceIte] <;> omega
        · rcases List.mem_append.mp hs with hpre | hrec
          · rcases List.mem_cons.mp hpre with rfl | hwt
            · refine ⟨hc_pos, decide_eq_true ht_mem, ?_⟩
              dsimp only [CircResRule.maxWidth]
              exact Nat.le_trans (CClause.width_le_of_subset hsub) hDw
            · obtain ⟨hf, hv, hw⟩ := weakenTo_props cnf t.coeff hsub s hwt
              exact ⟨hf ▸ hc_pos, hv, Nat.le_trans hw hDw⟩
          · exact ih_props s hrec
        · rw [List.length_append, List.length_cons, natSum_cons]
          have hwl := weakenTo_length_le (CClause.ofClause t.clause) D t.coeff
          dsimp only [D] at hwl
          rw [juntaToCClause_width] at hwl
          omega

/-- **Exact Width-Preserving Reverse Compiler (`saJuntaToCircRes`):**
Compiles any `SAJuntaProof cnf` of degree `d` into a flow-balanced `CircResProof cnf`
with **exact** `width ≤ d` and size `≤ σ.monomialSize`. -/
def saJuntaToCircRes {n : Nat} {cnf : CNF n} (σ : SAJuntaProof cnf) : CircResProof cnf :=
  let G1 := saJuntaStage1 σ.axiomTerms
  let R := saJuntaResidual σ.denom σ.axiomTerms σ.juntaTerms
  let G2 := cancelResidual R
  have hvalid : ∀ t ∈ σ.axiomTerms, t.clause ∈ cnf := fun t ht =>
    of_decide_eq_true (List.all_eq_true.mp σ.clauses_valid t ht)
  have hdeg := (saJuntaCombDegree_le_iff σ.axiomTerms σ.juntaTerms σ.degree).mp (Nat.le_refl _)
  have hG1 := saJuntaStage1_props σ.axiomTerms hvalid σ.degree hdeg.1
  have hR_zero : ∀ m : Monomial n, intSum R (fun e => e.2 * (cclausePoly e.1).coeff m) = 0 := by
    intro m
    have href := ((MLPoly.equivBool_eq_true_iff _ _).mp σ.refutes) m
    dsimp only [saJuntaCombPoly] at href
    rw [MLPoly.coeff_add, MLPoly.coeff_const] at href
    have hax_sum : intSum (σ.axiomTerms.map fun t =>
          (juntaToCClause (t.junta.mul (falsifyingJunta t.clause)), (t.coeff : Int)))
          (fun e => e.2 * (cclausePoly e.1).coeff m) =
        -(σ.axiomTerms.foldr
          (fun t acc =>
            (((t.junta.mul (falsifyingJunta t.clause)).toMLPoly.neg).scale t.coeff).add acc)
          (MLPoly.zero n)).coeff m := by
      induction σ.axiomTerms with
      | nil => simp only [List.map_nil, intSum_nil, List.foldr_nil, MLPoly.coeff_zero, Int.neg_zero]
      | cons t rest ih =>
          rw [List.map_cons, intSum_cons, List.foldr_cons, MLPoly.coeff_add, MLPoly.coeff_scale,
            ih]
          have h1 := cclausePoly_juntaToCClause_equiv (t.junta.mul (falsifyingJunta t.clause)) m
          dsimp only [MLPoly.neg]
          rw [MLPoly.coeff_scale, h1]
          ring
    have hju_sum : intSum (σ.juntaTerms.map fun h => (juntaToCClause h.junta, -(h.coeff : Int)))
          (fun e => e.2 * (cclausePoly e.1).coeff m) =
        -(σ.juntaTerms.foldr
          (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc) (MLPoly.zero n)).coeff m := by
      induction σ.juntaTerms with
      | nil => simp only [List.map_nil, intSum_nil, List.foldr_nil, MLPoly.coeff_zero, Int.neg_zero]
      | cons h rest ih =>
          rw [List.map_cons, intSum_cons, List.foldr_cons, MLPoly.coeff_add, MLPoly.coeff_scale,
            ih, cclausePoly_juntaToCClause_equiv h.junta m]
          ring
    dsimp only [R, saJuntaResidual]
    rw [List.cons_append, intSum_cons, intSum_append, hax_sum, hju_sum, cclausePoly_empty,
      MLPoly.coeff_one]
    by_cases hm : Monomial.one n = m <;> simp only [hm, ↓reduceIte] at href ⊢ <;> omega
  have hnet_eq : ∀ C : CClause n,
      netFlow (G1 ++ G2) C =
        (if CClause.empty n = C then (σ.denom : Int) else 0) +
        intSum σ.juntaTerms (fun h => if juntaToCClause h.junta = C then (h.coeff : Int) else 0) := by
    intro C
    have hcan := cancelResidual_exact R hR_zero C
    have hres_exp : resWeight R C =
        -(if CClause.empty n = C then (σ.denom : Int) else 0) +
        netFlow G1 C -
        intSum σ.juntaTerms (fun h => if juntaToCClause h.junta = C then (h.coeff : Int) else 0) := by
      dsimp only [resWeight, R, saJuntaResidual]
      rw [List.cons_append, intSum_cons, intSum_append, intSum_map, intSum_map, hG1.1 C]
      dsimp only
      have h1 : (if CClause.empty n = C then -(σ.denom : Int) else 0) =
          -(if CClause.empty n = C then (σ.denom : Int) else 0) := by split_ifs <;> omega
      have h2 : intSum σ.juntaTerms (fun h => if juntaToCClause h.junta = C then -(h.coeff : Int) else 0) =
          -intSum σ.juntaTerms (fun h => if juntaToCClause h.junta = C then (h.coeff : Int) else 0) := by
        rw [← intSum_neg]
        exact intSum_congr fun h _ => by split_ifs <;> omega
      rw [h1, h2]; omega
    rw [netFlow_append]
    dsimp only [G2] at hcan ⊢
    omega
  { steps := G1 ++ G2
    flows_pos := fun s hs => by
      rcases List.mem_append.mp hs with h1 | h2
      · exact (hG1.2.1 s h1).1
      · obtain ⟨e, _, hse⟩ := List.mem_flatMap.mp h2
        exact (cancelEntry_props cnf e s hse).1
    axioms_valid := fun s hs => by
      rcases List.mem_append.mp hs with h1 | h2
      · exact (hG1.2.1 s h1).2.1
      · obtain ⟨e, _, hse⟩ := List.mem_flatMap.mp h2
        exact (cancelEntry_props cnf e s hse).2.2.1
    empty_net_pos := by
      have hn := hnet_eq (CClause.empty n)
      simp only [↓reduceIte] at hn
      have hju_nn : 0 ≤ intSum σ.juntaTerms (fun h =>
          if juntaToCClause h.junta = CClause.empty n then (h.coeff : Int) else 0) := by
        induction σ.juntaTerms with
        | nil => exact Int.le_refl 0
        | cons h rest ih =>
            rw [intSum_cons]
            have h1 : (0 : Int) ≤ if juntaToCClause h.junta = CClause.empty n then (h.coeff : Int) else 0 := by
              split_ifs <;> omega
            omega
      have hd := σ.denom_pos
      dsimp only [netFlow] at hn
      omega
    nonempty_balanced := fun C hne => by
      have hn := hnet_eq C
      have hne' : CClause.empty n ≠ C := Ne.symm hne
      simp only [hne', ↓reduceIte, Int.zero_add] at hn
      have hju_nn : 0 ≤ intSum σ.juntaTerms (fun h =>
          if juntaToCClause h.junta = C then (h.coeff : Int) else 0) := by
        induction σ.juntaTerms with
        | nil => exact Int.le_refl 0
        | cons h rest ih =>
            rw [intSum_cons]
            have h1 : (0 : Int) ≤ if juntaToCClause h.junta = C then (h.coeff : Int) else 0 := by
              split_ifs <;> omega
            omega
      dsimp only [netFlow] at hn
      omega }

/-- **Exact Width-Preserving Reverse Theorem (`saJunta_to_circRes`):**
Every `SAJuntaProof cnf` compiles via `saJuntaToCircRes σ` into a flow-balanced `CircResProof cnf`
with:
1. Exact width preservation `(saJuntaToCircRes σ).width ≤ σ.degree` (zero `+1` slack), and
2. Size `(saJuntaToCircRes σ).size ≤ saJuntaMonomialSize σ`. -/
theorem saJunta_to_circRes {n : Nat} {cnf : CNF n} (σ : SAJuntaProof cnf) :
    (saJuntaToCircRes σ).width ≤ σ.degree ∧
    (saJuntaToCircRes σ).size ≤ saJuntaMonomialSize σ := by
  have hvalid : ∀ t ∈ σ.axiomTerms, t.clause ∈ cnf := fun t ht =>
    of_decide_eq_true (List.all_eq_true.mp σ.clauses_valid t ht)
  have hdeg := (saJuntaCombDegree_le_iff σ.axiomTerms σ.juntaTerms σ.degree).mp (Nat.le_refl _)
  have hG1 := saJuntaStage1_props σ.axiomTerms hvalid σ.degree hdeg.1
  constructor
  · refine circStepsWidth_le_of_all fun s hs => ?_
    dsimp only [saJuntaToCircRes] at hs
    rcases List.mem_append.mp hs with h1 | h2
    · exact (hG1.2.1 s h1).2.2
    · obtain ⟨e, he, hse⟩ := List.mem_flatMap.mp h2
      have hsw := (cancelEntry_props cnf e s hse).2.2.2.2
      dsimp only [saJuntaResidual] at he
      rcases List.mem_append.mp he with hpre | hju
      · rcases List.mem_cons.mp hpre with rfl | hax
        · simp only [CClause.width_empty] at hsw; exact Nat.le_trans hsw (Nat.zero_le _)
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hax
          rw [juntaToCClause_width] at hsw
          exact Nat.le_trans hsw (hdeg.1 t ht)
      · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hju
        rw [juntaToCClause_width] at hsw
        exact Nat.le_trans hsw (hdeg.2 h hh)
  · dsimp only [CircResProof.size, saJuntaToCircRes, saJuntaMonomialSize]
    rw [List.length_append]
    have hG2_len : (cancelResidual (saJuntaResidual σ.denom σ.axiomTerms σ.juntaTerms)).length ≤
        natSum σ.axiomTerms (fun t => 2 ^ juntaNegCount (t.junta.mul (falsifyingJunta t.clause)) - 1) +
        natSum σ.juntaTerms (fun h => 2 ^ juntaNegCount h.junta - 1) := by
      have hflat : ∀ (xs : List (CClause n × Int)),
          (cancelResidual xs).length ≤ natSum xs (fun e => 2 ^ (cclausePosVars e.1).length - 1) := by
        intro xs
        induction xs with
        | nil => exact Nat.le_refl 0
        | cons e rest ih =>
            dsimp only [cancelResidual] at ih ⊢
            rw [List.flatMap_cons, List.length_append, natSum_cons]
            exact Nat.add_le_add (cancelEntry_length_le e) ih
      have h1 := hflat (saJuntaResidual σ.denom σ.axiomTerms σ.juntaTerms)
      dsimp only [saJuntaResidual] at h1
      rw [List.cons_append, natSum_cons, natSum_append, natSum_map, natSum_map] at h1
      have hemp0 : 2 ^ (cclausePosVars (CClause.empty n)).length - 1 = 0 := rfl
      rw [hemp0, Nat.zero_add] at h1
      have hax_eq : natSum σ.axiomTerms (fun t =>
            2 ^ (cclausePosVars (juntaToCClause (t.junta.mul (falsifyingJunta t.clause)))).length - 1) =
          natSum σ.axiomTerms (fun t =>
            2 ^ juntaNegCount (t.junta.mul (falsifyingJunta t.clause)) - 1) :=
        natSum_congr fun t _ => by rw [cclausePosVars_juntaToCClause_length]
      have hju_eq : natSum σ.juntaTerms (fun h =>
            2 ^ (cclausePosVars (juntaToCClause h.junta)).length - 1) =
          natSum σ.juntaTerms (fun h => 2 ^ juntaNegCount h.junta - 1) :=
        natSum_congr fun h _ => by rw [cclausePosVars_juntaToCClause_length]
      rwa [hax_eq, hju_eq] at h1
    have hax_comb : natSum σ.axiomTerms (fun t => (t.junta.mul (falsifyingJunta t.clause)).deg + 1) +
        natSum σ.axiomTerms (fun t => 2 ^ juntaNegCount (t.junta.mul (falsifyingJunta t.clause)) - 1) =
        natSum σ.axiomTerms (fun t => (t.junta.mul (falsifyingJunta t.clause)).deg +
          2 ^ juntaNegCount (t.junta.mul (falsifyingJunta t.clause))) := by
      induction σ.axiomTerms with
      | nil => rfl
      | cons t rest ih =>
          rw [natSum_cons, natSum_cons, natSum_cons]
          have hpow : 1 ≤ 2 ^ juntaNegCount (t.junta.mul (falsifyingJunta t.clause)) :=
            Nat.one_le_pow _ 2 (by decide)
          omega
    have hju_le : natSum σ.juntaTerms (fun h => 2 ^ juntaNegCount h.junta - 1) ≤
        natSum σ.juntaTerms (fun h => 2 ^ juntaNegCount h.junta) :=
      natSum_le_natSum fun _ _ => Nat.sub_le _ _
    have h1 := hG1.2.2
    omega

/-! ## Section 3: Symmetric Resolution Chain & Reverse Simulation for `SAProof` / `SAProofRat` -/

/-- Recursive `SymRes` + `Weaken` gadget transforming `base ∨ ls` (`+w`) into
`+w` at `base` and `-w` at `base ∨ ¬l` for each `l ∈ ls`, cancelling all intermediates. -/
def symResChain {n : Nat} (base : CClause n) : List (Lit n) → Nat → List (CircResStep n)
  | [], _ => []
  | l :: rest, w =>
      (rest.map fun r => ⟨.weaken (base.insert (negLit r)) l, w⟩) ++
        symResChain (base.insert l) rest w ++
        [⟨.symRes base l.var, w⟩]

/-- Length bound: `(symResChain base ls w).length ≤ ls.length * ls.length`. -/
theorem symResChain_length_le {n : Nat} (base : CClause n) (ls : List (Lit n)) (w : Nat) :
    (symResChain base ls w).length ≤ ls.length * ls.length := by
  induction ls generalizing base with
  | nil => exact Nat.le_refl 0
  | cons l rest ih =>
      dsimp only [symResChain]
      rw [List.length_append, List.length_append, List.length_map, List.length_singleton,
        List.length_cons]
      have hrec := ih (base.insert l)
      nlinarith

/-- Step properties of `symResChain`: exact flow `w`, valid for any `cnf`, and
every step has `maxWidth ≤ base.width + ls.length`. -/
theorem symResChain_props {n : Nat} (cnf : CNF n) (base : CClause n) (ls : List (Lit n))
    (w : Nat) :
    ∀ s ∈ symResChain base ls w,
      s.flow = w ∧ s.rule.isValid cnf = true ∧ s.rule.maxWidth ≤ base.width + ls.length := by
  induction ls generalizing base with
  | nil => intro _ h; cases h
  | cons l rest ih =>
      intro s hs
      dsimp only [symResChain] at hs
      rcases List.mem_append.mp hs with hpre | hsym
      · rcases List.mem_append.mp hpre with hwk | hrec
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hwk
          have hr_pos : 1 ≤ rest.length := List.length_pos_of_mem hr
          refine ⟨rfl, rfl, ?_⟩
          dsimp only [CircResRule.maxWidth]
          have h1 := CClause.width_insert_le (negLit r) base
          have h2 := CClause.width_insert_le l (base.insert (negLit r))
          rw [List.length_cons]
          exact Nat.max_le.mpr ⟨by omega, by omega⟩
        · obtain ⟨hf, hv, hw⟩ := ih (base.insert l) s hrec
          have h1 := CClause.width_insert_le l base
          rw [List.length_cons]
          exact ⟨hf, hv, by omega⟩
      · obtain rfl := List.mem_singleton.mp hsym
        refine ⟨rfl, rfl, ?_⟩
        dsimp only [CircResRule.maxWidth]
        have h1 := CClause.width_insert_le ⟨l.var, true⟩ base
        have h2 := CClause.width_insert_le ⟨l.var, false⟩ base
        rw [List.length_cons]
        exact Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩

/-- Exact telescoping net flow of `symResChain base ls w`:
`+w` at `base`, `-w` at `base.insertList ls`, `-w` at `base.insert (negLit l)` for each `l ∈ ls`. -/
theorem netFlow_symResChain {n : Nat} (base : CClause n) (ls : List (Lit n)) (w : Nat)
    (C : CClause n) :
    netFlow (symResChain base ls w) C =
      (if base = C then (w : Int) else 0) -
      (if base.insertList ls = C then (w : Int) else 0) -
      intSum ls (fun l => if base.insert (negLit l) = C then (w : Int) else 0) := by
  induction ls generalizing base with
  | nil =>
      dsimp only [symResChain, CClause.insertList]
      rw [netFlow_nil, intSum_nil, Int.sub_zero]
      exact (sub_self _).symm
  | cons l rest ih =>
      dsimp only [symResChain]
      rw [netFlow_append, netFlow_append, ih (base.insert l), netFlow_singleton_symRes]
      have hwk_net : ∀ (rs : List (Lit n)),
          netFlow (rs.map fun r => ⟨.weaken (base.insert (negLit r)) l, w⟩) C =
            intSum rs (fun r =>
              (if (base.insert l).insert (negLit r) = C then (w : Int) else 0) -
              (if base.insert (negLit r) = C then (w : Int) else 0)) := by
        intro rs
        induction rs with
        | nil => rfl
        | cons r rs' ihr =>
            rw [List.map_cons, netFlow_cons, netFlow_singleton_weaken, ihr, intSum_cons,
              CClause.insert_comm (negLit r) l base]
      have hsym_l :
          (if base.insert ⟨l.var, true⟩ = C then (w : Int) else 0) +
          (if base.insert ⟨l.var, false⟩ = C then (w : Int) else 0) =
          (if base.insert l = C then (w : Int) else 0) +
          (if base.insert (negLit l) = C then (w : Int) else 0) := by
        rcases l with ⟨v, (_ | _)⟩
        · simp only [negLit, Bool.not_false]
          by_cases h1 : base.insert ⟨v, true⟩ = C <;>
            by_cases h2 : base.insert ⟨v, false⟩ = C <;>
            simp only [h1, h2, ↓reduceIte] <;> omega
        · simp only [negLit, Bool.not_true]
      have hins_eq : (base.insert l).insertList rest = base.insertList (l :: rest) := by
        refine CClause.ext_mem fun x => ?_
        simp only [CClause.mem_insertList, CClause.mem_insert, List.mem_cons]
        tauto
      rw [hwk_net rest, intSum_sub, hins_eq, intSum_cons]
      omega

/-- Exact polynomial identity of `symResChain` + `Axiom`:
for any `J : JuntaTerm n` and `c : Clause n`,
`cclausePoly D - ∑_{l ∈ c} cclausePoly (D ∨ ¬l) ≡ -(J.toMLPoly · clausePoly c)`
where `D = juntaToCClause J`! -/
theorem linear_axiom_poly_identity {n : Nat} (J : JuntaTerm n) (c : Clause n) (m : Monomial n) :
    (cclausePoly (juntaToCClause J)).coeff m -
      intSum c (fun l => (cclausePoly ((juntaToCClause J).insert (negLit l))).coeff m) =
    -(J.toMLPoly.mul (clausePoly c)).coeff m := by
  have hfold : ∀ (xs : Clause n),
      intSum xs (fun l => (cclausePoly ((juntaToCClause J).insert (negLit l))).coeff m) =
        (J.toMLPoly.mul (xs.foldr (fun l acc => (litPoly l).add acc) (MLPoly.zero n))).coeff m := by
    intro xs
    induction xs with
    | nil =>
        rw [intSum_nil, List.foldr_nil]
        have hz : (J.toMLPoly.mul (MLPoly.zero n)).Equiv (MLPoly.zero n) :=
          (MLPoly.mul_comm_equiv _ _).trans (fun _ => rfl)
        rw [hz m]; rfl
    | cons l rest ih =>
        rw [intSum_cons, List.foldr_cons, ih]
        have h1 : (cclausePoly ((juntaToCClause J).insert (negLit l))).Equiv
            (J.toMLPoly.mul (litPoly l)) := by
          refine (cclausePoly_insert_equiv (negLit l) (juntaToCClause J)).trans ?_
          rw [negLit_negLit]
          exact MLPoly.equiv_mul (cclausePoly_juntaToCClause_equiv J) (MLPoly.Equiv.refl _)
        have h2 := MLPoly.mul_add_equiv J.toMLPoly (litPoly l)
          (rest.foldr (fun x acc => (litPoly x).add acc) (MLPoly.zero n)) m
        rw [MLPoly.coeff_add] at h2
        rw [h1 m, ← h2]
  have hcl : (J.toMLPoly.mul (clausePoly c)).Equiv
      ((J.toMLPoly.mul (c.foldr (fun l acc => (litPoly l).add acc) (MLPoly.zero n))).add
        (J.toMLPoly.neg)) := by
    dsimp only [clausePoly]
    refine (MLPoly.equiv_mul (MLPoly.Equiv.refl _) (MLPoly.compress_equiv _)).trans ?_
    refine (MLPoly.mul_add_equiv _ _ _).trans ?_
    refine MLPoly.equiv_add (MLPoly.Equiv.refl _) ?_
    have hconst : MLPoly.const n (-1) = (MLPoly.one n).scale (-1) := rfl
    rw [hconst]
    refine (MLPoly.mul_comm_equiv _ _).trans ?_
    refine (MLPoly.scale_mul_equiv (-1) _ _).trans ?_
    exact MLPoly.equiv_scale (-1) (MLPoly.one_mul_equiv J.toMLPoly)
  have hcl_m := hcl m
  rw [MLPoly.coeff_add] at hcl_m
  dsimp only [MLPoly.neg] at hcl_m
  rw [MLPoly.coeff_scale] at hcl_m
  rw [hfold c, cclausePoly_juntaToCClause_equiv J m, hcl_m]
  ring

/-- Monomial expansion size of a published `SheraliAdamsCore.SAProof cnf`:
accounts for the `2 ^ negCount` monomial expansion of every axiom and junta term plus
clause-gadget quadratic overhead `(|C| + 1)^2 + |D|`. -/
def saMonomialSize {n : Nat} {cnf : CNF n} (π : SAProof cnf) : Nat :=
  natSum π.axiomTerms (fun t =>
      (t.clause.length + 1) * (t.clause.length + 1) + t.junta.deg +
      (2 * t.clause.length + 1) * 2 ^ juntaNegCount t.junta) +
    natSum π.juntaTerms (fun h => 2 ^ juntaNegCount h.junta)

/-- Maximum combined width `t.junta.deg + t.clause.length` across axiom terms of `π`. -/
def maxAxCombinedWidth {n : Nat} {cnf : CNF n} (π : SAProof cnf) : Nat :=
  π.axiomTerms.foldl (fun m t => max m (t.junta.deg + t.clause.length)) 0

private def saLinearStage1 {n : Nat} (axT : List (SAAxiomTerm n)) : List (CircResStep n) :=
  axT.flatMap fun t =>
    if t.coeff = 0 then []
    else
      let D := juntaToCClause t.junta
      ⟨.axiomRule t.clause, t.coeff⟩ ::
        (weakenTo (CClause.ofClause t.clause) (D.insertList t.clause) t.coeff ++
         symResChain D t.clause t.coeff)

private def saLinearResidual {n : Nat} (denom : Nat) (axT : List (SAAxiomTerm n))
    (juT : List (SAJuntaTerm n)) : List (CClause n × Int) :=
  (CClause.empty n, -(denom : Int)) ::
    (axT.flatMap fun t =>
      let D := juntaToCClause t.junta
      (D, (t.coeff : Int)) :: t.clause.map fun l => (D.insert (negLit l), -(t.coeff : Int))) ++
    (juT.map fun h => (juntaToCClause h.junta, -(h.coeff : Int)))

private theorem saLinearStage1_props {n : Nat} {cnf : CNF n} (axT : List (SAAxiomTerm n))
    (hvalid : ∀ t ∈ axT, t.clause ∈ cnf) (B : Nat)
    (hw : ∀ t ∈ axT, t.junta.deg + t.clause.length ≤ B) :
    (∀ C : CClause n,
      netFlow (saLinearStage1 axT) C =
        intSum axT (fun t =>
          let D := juntaToCClause t.junta
          (if D = C then (t.coeff : Int) else 0) -
          intSum t.clause (fun l => if D.insert (negLit l) = C then (t.coeff : Int) else 0))) ∧
    (∀ s ∈ saLinearStage1 axT, 0 < s.flow ∧ s.rule.isValid cnf = true ∧ s.rule.maxWidth ≤ B) ∧
    (saLinearStage1 axT).length ≤
      natSum axT (fun t => t.clause.length * t.clause.length + t.junta.deg + t.clause.length + 1) := by
  induction axT with
  | nil =>
      exact ⟨fun _ => rfl, (fun _ h => nomatch h), Nat.le_refl 0⟩
  | cons t rest ih =>
      obtain ⟨ih_net, ih_props, ih_len⟩ := ih
        (fun x hx => hvalid x (List.mem_cons_of_mem _ hx))
        (fun x hx => hw x (List.mem_cons_of_mem _ hx))
      have ht_mem : t.clause ∈ cnf := hvalid t List.mem_cons_self
      have ht_w : t.junta.deg + t.clause.length ≤ B := hw t List.mem_cons_self
      let D := juntaToCClause t.junta
      have hsub : ∀ l ∈ (CClause.ofClause t.clause).lits, l ∈ (D.insertList t.clause).lits :=
        fun l hl => (CClause.mem_insertList t.clause D l).mpr
          (Or.inl ((CClause.mem_ofClause t.clause l).mp hl))
      have hDins_w : (D.insertList t.clause).width ≤ B := by
        have h1 := width_insertList_le t.clause D
        dsimp only [D] at h1 ⊢
        rw [juntaToCClause_width] at h1
        omega
      dsimp only [saLinearStage1] at ih_net ih_props ih_len ⊢
      rw [List.flatMap_cons]
      split_ifs with hc0
      · refine ⟨fun C => ?_, ih_props, ?_⟩
        · rw [List.nil_append, ih_net C, intSum_cons, hc0]
          have hz1 : (if D = C then ((0 : Nat) : Int) else 0) = 0 := by split_ifs <;> rfl
          have hz2 : intSum t.clause (fun l =>
              if D.insert (negLit l) = C then ((0 : Nat) : Int) else 0) = 0 := by
            have hz' : ∀ l ∈ t.clause, (if D.insert (negLit l) = C then ((0 : Nat) : Int) else 0) = 0 :=
              fun _ _ => by split_ifs <;> rfl
            rw [intSum_congr (g := fun _ => (0 : Int)) hz', intSum_const, Int.mul_zero]
          dsimp only [D] at hz1 hz2
          rw [hz1, hz2]; omega
        · rw [List.nil_append, natSum_cons]; omega
      · have hc_pos : 0 < t.coeff := Nat.pos_of_ne_zero hc0
        refine ⟨fun C => ?_, fun s hs => ?_, ?_⟩
        · rw [List.cons_append, netFlow_cons, netFlow_append, netFlow_append,
            netFlow_singleton_axiom, netFlow_weakenTo t.coeff hsub C,
            netFlow_symResChain D t.clause t.coeff C, ih_net C, intSum_cons]
          dsimp only [D]
          by_cases h1 : CClause.ofClause t.clause = C <;>
            by_cases h2 : (juntaToCClause t.junta).insertList t.clause = C <;>
            simp only [h1, h2, ↓reduceIte] <;> omega
        · rcases List.mem_append.mp hs with hpre | hrec
          · rcases List.mem_cons.mp hpre with rfl | hmid
            · refine ⟨hc_pos, decide_eq_true ht_mem, ?_⟩
              dsimp only [CircResRule.maxWidth]
              exact Nat.le_trans (CClause.width_le_of_subset hsub) hDins_w
            · rcases List.mem_append.mp hmid with hwt | hsr
              · obtain ⟨hf, hv, hwid⟩ := weakenTo_props cnf t.coeff hsub s hwt
                exact ⟨hf ▸ hc_pos, hv, Nat.le_trans hwid hDins_w⟩
              · obtain ⟨hf, hv, hwid⟩ := symResChain_props cnf D t.clause t.coeff s hsr
                dsimp only [D] at hwid
                rw [juntaToCClause_width] at hwid
                exact ⟨hf ▸ hc_pos, hv, Nat.le_trans hwid ht_w⟩
          · exact ih_props s hrec
        · simp only [List.length_append, List.length_cons, natSum_cons]
          have hwl := weakenTo_length_le (CClause.ofClause t.clause) (D.insertList t.clause) t.coeff
          have hsl := symResChain_length_le D t.clause t.coeff
          have hdw := width_insertList_le t.clause D
          dsimp only [D] at hdw hwl hsl
          rw [juntaToCClause_width] at hdw
          omega

private theorem foldl_max_ax_combined {n : Nat} (axT : List (SAAxiomTerm n)) :
    ∀ t ∈ axT, t.junta.deg + t.clause.length ≤
      axT.foldl (fun m x => max m (x.junta.deg + x.clause.length)) 0 := by
  suffices h : ∀ (xs : List (SAAxiomTerm n)) (init : Nat),
      (∀ t ∈ xs, t.junta.deg + t.clause.length ≤
        xs.foldl (fun m x => max m (x.junta.deg + x.clause.length)) init) ∧
      init ≤ xs.foldl (fun m x => max m (x.junta.deg + x.clause.length)) init from
    (h axT 0).1
  intro xs
  induction xs with
  | nil => intro init; exact ⟨(fun _ hx => nomatch hx), Nat.le_refl init⟩
  | cons a rest ih =>
      intro init
      obtain ⟨ih1, ih2⟩ := ih (max init (a.junta.deg + a.clause.length))
      refine ⟨fun x hx => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) ih2
      · exact ih1 x hmem

private theorem cclausePosVars_insert_le {n : Nat} (l : Lit n) (C : CClause n) :
    (cclausePosVars (C.insert l)).length ≤ (cclausePosVars C).length + 1 := by
  dsimp only [cclausePosVars]
  rw [List.length_map, List.length_map]
  have hnd : ((C.insert l).lits.filter (fun x => x.sign)).Nodup :=
    (nodup_of_isClauseSorted (C.insert l).sorted).filter _
  have hsub : ∀ x ∈ (C.insert l).lits.filter (fun x => x.sign),
      x ∈ l :: C.lits.filter (fun x => x.sign) := by
    intro x hx
    obtain ⟨hxM, hxs⟩ := List.mem_filter.mp hx
    rcases (CClause.mem_insert l x C).mp hxM with rfl | hxC
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem l (List.mem_filter.mpr ⟨hxC, hxs⟩)
  have hle := nodup_length_le_of_subset _ _ hnd hsub
  simpa only [List.length_cons] using hle

/-- **Atserias–Lauria Reverse Compiler (`saToCircRes`):**
Compiles any published linear-clause `SheraliAdamsCore.SAProof cnf` into an explicit
flow-balanced `CircResProof cnf` with width `≤ max π.degree (maxAxCombinedWidth π)` and
size `≤ saMonomialSize π`. -/
def saToCircRes {n : Nat} {cnf : CNF n} (π : SAProof cnf) : CircResProof cnf :=
  let W := max π.degree (maxAxCombinedWidth π)
  let G1 := saLinearStage1 π.axiomTerms
  let R := saLinearResidual π.denom π.axiomTerms π.juntaTerms
  let G2 := cancelResidual R
  have hvalid : ∀ t ∈ π.axiomTerms, t.clause ∈ cnf := fun t ht =>
    of_decide_eq_true (List.all_eq_true.mp π.clauses_valid t ht)
  have hw_ax : ∀ t ∈ π.axiomTerms, t.junta.deg + t.clause.length ≤ W := fun t ht =>
    Nat.le_trans (foldl_max_ax_combined π.axiomTerms t ht) (Nat.le_max_right _ _)
  have hG1 := saLinearStage1_props π.axiomTerms hvalid W hw_ax
  have hR_zero : ∀ m : Monomial n, intSum R (fun e => e.2 * (cclausePoly e.1).coeff m) = 0 := by
    intro m
    have href := ((MLPoly.equivBool_eq_true_iff _ _).mp π.refutes) m
    dsimp only [saCombPoly] at href
    rw [MLPoly.coeff_add, MLPoly.coeff_const] at href
    have hax_sum : intSum (π.axiomTerms.flatMap fun t =>
          let D := juntaToCClause t.junta
          (D, (t.coeff : Int)) :: t.clause.map fun l => (D.insert (negLit l), -(t.coeff : Int)))
          (fun e => e.2 * (cclausePoly e.1).coeff m) =
        -(π.axiomTerms.foldr
          (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale t.coeff).add acc)
          (MLPoly.zero n)).coeff m := by
      induction π.axiomTerms with
      | nil => simp only [List.flatMap_nil, intSum_nil, List.foldr_nil, MLPoly.coeff_zero, Int.neg_zero]
      | cons t rest ih =>
          rw [List.flatMap_cons, intSum_append, intSum_cons, intSum_map, List.foldr_cons,
            MLPoly.coeff_add, MLPoly.coeff_scale, ih]
          have h1 : intSum t.clause (fun l => -(t.coeff : Int) *
                (cclausePoly ((juntaToCClause t.junta).insert (negLit l))).coeff m) =
              -(t.coeff : Int) * intSum t.clause (fun l =>
                (cclausePoly ((juntaToCClause t.junta).insert (negLit l))).coeff m) :=
            (intSum_mul_left _ _ _).symm
          rw [h1]
          have hid := linear_axiom_poly_identity t.junta t.clause m
          have hmul : (t.coeff : Int) * (cclausePoly (juntaToCClause t.junta)).coeff m +
              -(t.coeff : Int) * intSum t.clause (fun l =>
                (cclausePoly ((juntaToCClause t.junta).insert (negLit l))).coeff m) =
              (t.coeff : Int) * ((cclausePoly (juntaToCClause t.junta)).coeff m -
                intSum t.clause (fun l =>
                  (cclausePoly ((juntaToCClause t.junta).insert (negLit l))).coeff m)) := by ring
          rw [hmul, hid]; ring
    have hju_sum : intSum (π.juntaTerms.map fun h => (juntaToCClause h.junta, -(h.coeff : Int)))
          (fun e => e.2 * (cclausePoly e.1).coeff m) =
        -(π.juntaTerms.foldr
          (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc) (MLPoly.zero n)).coeff m := by
      induction π.juntaTerms with
      | nil => simp only [List.map_nil, intSum_nil, List.foldr_nil, MLPoly.coeff_zero, Int.neg_zero]
      | cons h rest ih =>
          rw [List.map_cons, intSum_cons, List.foldr_cons, MLPoly.coeff_add, MLPoly.coeff_scale,
            ih, cclausePoly_juntaToCClause_equiv h.junta m]
          ring
    dsimp only [R, saLinearResidual]
    rw [List.cons_append, intSum_cons, intSum_append, hax_sum, hju_sum, cclausePoly_empty,
      MLPoly.coeff_one]
    by_cases hm : Monomial.one n = m <;> simp only [hm, ↓reduceIte] at href ⊢ <;> omega
  have hres_ax : ∀ (ts : List (SAAxiomTerm n)) (C : CClause n),
      intSum (ts.flatMap fun t =>
        let D := juntaToCClause t.junta
        (D, (t.coeff : Int)) :: t.clause.map fun l => (D.insert (negLit l), -(t.coeff : Int)))
        (fun e => if e.1 = C then e.2 else 0) =
      intSum ts (fun t =>
        let D := juntaToCClause t.junta
        (if D = C then (t.coeff : Int) else 0) -
        intSum t.clause (fun l => if D.insert (negLit l) = C then (t.coeff : Int) else 0)) := by
    intro ts C
    induction ts with
    | nil => rfl
    | cons t rest ih =>
        rw [List.flatMap_cons, intSum_append, intSum_cons, intSum_map, intSum_cons, ih]
        dsimp only
        have hneg : intSum t.clause (fun l =>
              if (juntaToCClause t.junta).insert (negLit l) = C then -(t.coeff : Int) else 0) =
            -intSum t.clause (fun l =>
              if (juntaToCClause t.junta).insert (negLit l) = C then (t.coeff : Int) else 0) := by
          rw [← intSum_neg]
          exact intSum_congr fun l _ => by split_ifs <;> omega
        rw [hneg]; omega
  have hnet_eq : ∀ C : CClause n,
      netFlow (G1 ++ G2) C =
        (if CClause.empty n = C then (π.denom : Int) else 0) +
        intSum π.juntaTerms (fun h => if juntaToCClause h.junta = C then (h.coeff : Int) else 0) := by
    intro C
    have hcan := cancelResidual_exact R hR_zero C
    have hres_exp : resWeight R C =
        -(if CClause.empty n = C then (π.denom : Int) else 0) +
        netFlow G1 C -
        intSum π.juntaTerms (fun h => if juntaToCClause h.junta = C then (h.coeff : Int) else 0) := by
      dsimp only [resWeight, R, saLinearResidual]
      rw [List.cons_append, intSum_cons, intSum_append, hres_ax π.axiomTerms C, intSum_map, hG1.1 C]
      dsimp only
      have h1 : (if CClause.empty n = C then -(π.denom : Int) else 0) =
          -(if CClause.empty n = C then (π.denom : Int) else 0) := by split_ifs <;> omega
      have h2 : intSum π.juntaTerms (fun h => if juntaToCClause h.junta = C then -(h.coeff : Int) else 0) =
          -intSum π.juntaTerms (fun h => if juntaToCClause h.junta = C then (h.coeff : Int) else 0) := by
        rw [← intSum_neg]
        exact intSum_congr fun h _ => by split_ifs <;> omega
      rw [h1, h2]; omega
    rw [netFlow_append]
    dsimp only [G2] at hcan ⊢
    omega
  { steps := G1 ++ G2
    flows_pos := fun s hs => by
      rcases List.mem_append.mp hs with h1 | h2
      · exact (hG1.2.1 s h1).1
      · obtain ⟨e, _, hse⟩ := List.mem_flatMap.mp h2
        exact (cancelEntry_props cnf e s hse).1
    axioms_valid := fun s hs => by
      rcases List.mem_append.mp hs with h1 | h2
      · exact (hG1.2.1 s h1).2.1
      · obtain ⟨e, _, hse⟩ := List.mem_flatMap.mp h2
        exact (cancelEntry_props cnf e s hse).2.2.1
    empty_net_pos := by
      have hn := hnet_eq (CClause.empty n)
      simp only [↓reduceIte] at hn
      have hju_nn : 0 ≤ intSum π.juntaTerms (fun h =>
          if juntaToCClause h.junta = CClause.empty n then (h.coeff : Int) else 0) := by
        induction π.juntaTerms with
        | nil => exact Int.le_refl 0
        | cons h rest ih =>
            rw [intSum_cons]
            have h1 : (0 : Int) ≤ if juntaToCClause h.junta = CClause.empty n then (h.coeff : Int) else 0 := by
              split_ifs <;> omega
            omega
      have hd := π.denom_pos
      dsimp only [netFlow] at hn
      omega
    nonempty_balanced := fun C hne => by
      have hn := hnet_eq C
      have hne' : CClause.empty n ≠ C := Ne.symm hne
      simp only [hne', ↓reduceIte, Int.zero_add] at hn
      have hju_nn : 0 ≤ intSum π.juntaTerms (fun h =>
          if juntaToCClause h.junta = C then (h.coeff : Int) else 0) := by
        induction π.juntaTerms with
        | nil => exact Int.le_refl 0
        | cons h rest ih =>
            rw [intSum_cons]
            have h1 : (0 : Int) ≤ if juntaToCClause h.junta = C then (h.coeff : Int) else 0 := by
              split_ifs <;> omega
            omega
      dsimp only [netFlow] at hn
      omega }

/-- **Atserias–Lauria Reverse Simulation (`sheraliAdams_to_circRes`):**
Every published `SheraliAdamsCore.SAProof cnf` compiles via `saToCircRes π` into a
flow-balanced `CircResProof cnf` with:
1. Width `(saToCircRes π).width ≤ max π.degree (maxAxCombinedWidth π) ≤ π.degree + maxRawClauseLen cnf`,
2. Size `(saToCircRes π).size ≤ saMonomialSize π` (polynomial in monomial expansion size and
   axiom clause lengths). -/
theorem sheraliAdams_to_circRes {n : Nat} {cnf : CNF n} (π : SAProof cnf) :
    (saToCircRes π).width ≤ max π.degree (maxAxCombinedWidth π) ∧
    (saToCircRes π).width ≤ π.degree + maxRawClauseLen cnf ∧
    (saToCircRes π).size ≤ saMonomialSize π := by
  let W := max π.degree (maxAxCombinedWidth π)
  have hvalid : ∀ t ∈ π.axiomTerms, t.clause ∈ cnf := fun t ht =>
    of_decide_eq_true (List.all_eq_true.mp π.clauses_valid t ht)
  have hw_ax : ∀ t ∈ π.axiomTerms, t.junta.deg + t.clause.length ≤ W := fun t ht =>
    Nat.le_trans (foldl_max_ax_combined π.axiomTerms t ht) (Nat.le_max_right _ _)
  have hG1 := saLinearStage1_props π.axiomTerms hvalid W hw_ax
  have hW_le : (saToCircRes π).width ≤ W := by
    refine circStepsWidth_le_of_all fun s hs => ?_
    dsimp only [saToCircRes] at hs
    rcases List.mem_append.mp hs with h1 | h2
    · exact (hG1.2.1 s h1).2.2
    · obtain ⟨e, he, hse⟩ := List.mem_flatMap.mp h2
      have hsw := (cancelEntry_props cnf e s hse).2.2.2.2
      dsimp only [saLinearResidual] at he
      rcases List.mem_append.mp he with hpre | hju
      · rcases List.mem_cons.mp hpre with rfl | hax
        · simp only [CClause.width_empty] at hsw; exact Nat.le_trans hsw (Nat.zero_le _)
        · obtain ⟨t, ht, hte⟩ := List.mem_flatMap.mp hax
          rcases List.mem_cons.mp hte with rfl | hcl
          · rw [juntaToCClause_width] at hsw
            have := hw_ax t ht; omega
          · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hcl
            dsimp only at hsw
            have h1 := CClause.width_insert_le (negLit l) (juntaToCClause t.junta)
            rw [juntaToCClause_width] at h1
            have hcl_pos : 1 ≤ t.clause.length := List.length_pos_of_mem hl
            have := hw_ax t ht
            omega
      · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hju
        rw [juntaToCClause_width] at hsw
        exact Nat.le_trans hsw (Nat.le_trans (π.juntaTerm_deg_le hh) (Nat.le_max_left _ _))
  have hmax_le : maxAxCombinedWidth π ≤ π.degree + maxRawClauseLen cnf := by
    dsimp only [maxAxCombinedWidth]
    have hgen : ∀ (xs : List (SAAxiomTerm n)) (init : Nat),
        init ≤ π.degree + maxRawClauseLen cnf →
        (∀ t ∈ xs, t.junta.deg + t.clause.length ≤ π.degree + maxRawClauseLen cnf) →
        xs.foldl (fun m x => max m (x.junta.deg + x.clause.length)) init ≤
          π.degree + maxRawClauseLen cnf := by
      intro xs
      induction xs with
      | nil => intro init hi _; exact hi
      | cons a rest ih =>
          intro init hi hall
          exact ih (max init (a.junta.deg + a.clause.length))
            (Nat.max_le.mpr ⟨hi, hall a List.mem_cons_self⟩)
            (fun t ht => hall t (List.mem_cons_of_mem _ ht))
    refine hgen π.axiomTerms 0 (Nat.zero_le _) fun t ht => ?_
    have hd := π.axiomTerm_deg_le ht
    have hcl : t.clause.length ≤ maxRawClauseLen cnf := by
      have hm := hvalid t ht
      suffices h : ∀ (cs : CNF n) (init : Nat),
          (∀ c ∈ cs, c.length ≤ cs.foldl (fun m d => max m d.length) init) ∧
          init ≤ cs.foldl (fun m d => max m d.length) init from (h cnf 0).1 t.clause hm
      intro cs
      induction cs with
      | nil => intro init; exact ⟨(fun _ hx => nomatch hx), Nat.le_refl init⟩
      | cons d ds ih =>
          intro init
          obtain ⟨ih1, ih2⟩ := ih (max init d.length)
          refine ⟨fun c hc => ?_, Nat.le_trans (Nat.le_max_left _ _) ih2⟩
          rcases List.mem_cons.mp hc with rfl | hmem
          · exact Nat.le_trans (Nat.le_max_right _ _) ih2
          · exact ih1 c hmem
    omega
  refine ⟨hW_le, Nat.le_trans hW_le (Nat.max_le.mpr ⟨Nat.le_add_right _ _, hmax_le⟩), ?_⟩
  dsimp only [CircResProof.size, saToCircRes, saMonomialSize]
  rw [List.length_append]
  have hflat : ∀ (xs : List (CClause n × Int)),
      (cancelResidual xs).length ≤ natSum xs (fun e => 2 ^ (cclausePosVars e.1).length - 1) := by
    intro xs
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons e rest ih =>
        dsimp only [cancelResidual] at ih ⊢
        rw [List.flatMap_cons, List.length_append, natSum_cons]
        exact Nat.add_le_add (cancelEntry_length_le e) ih
  have hG2 := hflat (saLinearResidual π.denom π.axiomTerms π.juntaTerms)
  dsimp only [saLinearResidual] at hG2
  rw [List.cons_append, natSum_cons, natSum_append, natSum_map] at hG2
  have hemp0 : 2 ^ (cclausePosVars (CClause.empty n)).length - 1 = 0 := rfl
  rw [hemp0, Nat.zero_add] at hG2
  have hax_g2 : natSum (π.axiomTerms.flatMap fun t =>
        let D := juntaToCClause t.junta
        (D, (t.coeff : Int)) :: t.clause.map fun l => (D.insert (negLit l), -(t.coeff : Int)))
        (fun e => 2 ^ (cclausePosVars e.1).length - 1) ≤
      natSum π.axiomTerms (fun t => (2 * t.clause.length + 1) * 2 ^ juntaNegCount t.junta) := by
    induction π.axiomTerms with
    | nil => exact Nat.le_refl 0
    | cons t rest ih =>
        rw [List.flatMap_cons, natSum_append, natSum_cons, natSum_map, natSum_cons]
        have hDpos := cclausePosVars_juntaToCClause_length t.junta
        have h1 : 2 ^ (cclausePosVars (juntaToCClause t.junta)).length - 1 ≤
            2 ^ juntaNegCount t.junta := by rw [hDpos]; exact Nat.sub_le _ _
        have h2 : natSum t.clause (fun l =>
              2 ^ (cclausePosVars ((juntaToCClause t.junta).insert (negLit l))).length - 1) ≤
            t.clause.length * (2 * 2 ^ juntaNegCount t.junta) := by
          rw [← natSum_const]
          refine natSum_le_natSum fun l _ => ?_
          have hp := cclausePosVars_insert_le (negLit l) (juntaToCClause t.junta)
          rw [hDpos] at hp
          have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hp
          rw [Nat.pow_succ] at hpow
          have hmul2 : 2 ^ juntaNegCount t.junta * 2 = 2 * 2 ^ juntaNegCount t.junta := by ring
          omega
        have hring : (2 * t.clause.length + 1) * 2 ^ juntaNegCount t.junta =
            2 ^ juntaNegCount t.junta + t.clause.length * (2 * 2 ^ juntaNegCount t.junta) := by ring
        dsimp only at ih ⊢
        omega
  have hju_g2 : natSum π.juntaTerms (fun h =>
        2 ^ (cclausePosVars (juntaToCClause h.junta)).length - 1) ≤
      natSum π.juntaTerms (fun h => 2 ^ juntaNegCount h.junta) :=
    natSum_le_natSum fun h _ => by rw [cclausePosVars_juntaToCClause_length]; exact Nat.sub_le _ _
  have hax_g1_le : natSum π.axiomTerms
        (fun t => t.clause.length * t.clause.length + t.junta.deg + t.clause.length + 1) +
      natSum π.axiomTerms (fun t => (2 * t.clause.length + 1) * 2 ^ juntaNegCount t.junta) ≤
      natSum π.axiomTerms (fun t =>
        (t.clause.length + 1) * (t.clause.length + 1) + t.junta.deg +
        (2 * t.clause.length + 1) * 2 ^ juntaNegCount t.junta) := by
    induction π.axiomTerms with
    | nil => exact Nat.le_refl 0
    | cons t rest ih =>
        rw [natSum_cons, natSum_cons, natSum_cons]
        have hsq : t.clause.length * t.clause.length + t.clause.length + 1 ≤
            (t.clause.length + 1) * (t.clause.length + 1) := by nlinarith
        omega
  have h1 := hG1.2.2
  dsimp only [saLinearResidual] at hG2 hax_g2 ⊢
  rw [List.cons_append]
  omega

/-- Clear denominators of a rational `SAProofRat cnf` into an integer `SAProof cnf` preserving
exact degree. -/
def saProofRatToInt {n : Nat} {cnf : CNF n} (π : SAProofRat cnf) : SAProof cnf :=
  let dens : List Nat := π.axiomTerms.map (fun t => t.1.den) ++ π.juntaTerms.map (fun h => h.1.den)
  let D : Nat := dens.foldl (fun a b => a * b) 1
  have hfold_pos : ∀ (xs : List Nat) (init : Nat), 0 < init → (∀ x ∈ xs, 0 < x) →
      0 < xs.foldl (fun a b => a * b) init := by
    intro xs
    induction xs with
    | nil => intro init hi _; exact hi
    | cons x rest ih =>
        intro init hi hall
        exact ih (init * x) (Nat.mul_pos hi (hall x List.mem_cons_self))
          (fun y hy => hall y (List.mem_cons_of_mem _ hy))
  have hfold_dvd : ∀ (xs : List Nat) (init : Nat),
      (init ∣ xs.foldl (fun a b => a * b) init) ∧
      (∀ x ∈ xs, x ∣ xs.foldl (fun a b => a * b) init) := by
    intro xs
    induction xs with
    | nil => intro init; exact ⟨Nat.dvd_refl init, (fun _ h => nomatch h)⟩
    | cons x rest ih =>
        intro init
        obtain ⟨ih1, ih2⟩ := ih (init * x)
        refine ⟨Nat.dvd_trans (Nat.dvd_mul_right init x) ih1, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact Nat.dvd_trans (Nat.dvd_mul_left y init) ih1
        · exact ih2 y hmem
  have hD_pos : 0 < D := by
    refine hfold_pos dens 1 Nat.zero_lt_one fun x hx => ?_
    rcases List.mem_append.mp hx with ha | hj
    · obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha; exact t.1.den_pos
    · obtain ⟨h, _, rfl⟩ := List.mem_map.mp hj; exact h.1.den_pos
  have hscale_q : ∀ (q : ℚ), (0 : ℚ) ≤ q → q.den ∣ D →
      ((q.num.natAbs * (D / q.den) : Nat) : ℚ) = (D : ℚ) * q := fun q hq hdvd => by
    have hnum_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
    have hnum_cast : ((q.num.natAbs : Nat) : ℚ) = (q.num : ℚ) := by
      have h1 : ((q.num.natAbs : Int) : ℚ) = (q.num : ℚ) := by
        exact_mod_cast Int.natAbs_of_nonneg hnum_nn
      simpa only [Int.cast_natCast] using h1
    have hdiv_cast : ((D / q.den : Nat) : ℚ) * (q.den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt q.den_pos
    have hrat_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    calc ((q.num.natAbs * (D / q.den) : Nat) : ℚ)
        = (q.num : ℚ) * ((D / q.den : Nat) : ℚ) := by rw [Nat.cast_mul, hnum_cast]
      _ = ((D / q.den : Nat) : ℚ) * (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by
            field_simp [hden_ne]
      _ = (D : ℚ) * q := by rw [hdiv_cast, ← hrat_eq]
  { denom := D
    denom_pos := hD_pos
    axiomTerms := π.axiomTerms.map fun t => ⟨t.1.num.natAbs * (D / t.1.den), t.2.1, t.2.2⟩
    juntaTerms := π.juntaTerms.map fun h => ⟨h.1.num.natAbs * (D / h.1.den), h.2⟩
    clauses_valid := by
      refine List.all_eq_true.mpr fun t ht => ?_
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      exact decide_eq_true (π.clauses_valid t₀ ht₀)
    refutes := by
      refine (MLPoly.equivBool_eq_true_iff _ _).mpr fun m => ?_
      have href := π.refutes m
      have hax_eq :
          (((π.axiomTerms.map fun t =>
              (⟨t.1.num.natAbs * (D / t.1.den), t.2.1, t.2.2⟩ : SAAxiomTerm n)).foldr
            (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale t.coeff).add acc)
            (MLPoly.zero n)).coeff m : ℚ) =
          (D : ℚ) * ratSum π.axiomTerms
            (fun t => t.1 * ((t.2.1.toMLPoly.mul (clausePoly t.2.2)).coeff m : ℚ)) := by
        suffices hgen : ∀ (ts : List (ℚ × JuntaTerm n × Clause n)),
            (∀ t ∈ ts, 0 ≤ t.1 ∧ t.1.den ∣ D) →
            (((ts.map fun t =>
                (⟨t.1.num.natAbs * (D / t.1.den), t.2.1, t.2.2⟩ : SAAxiomTerm n)).foldr
              (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale t.coeff).add acc)
              (MLPoly.zero n)).coeff m : ℚ) =
            (D : ℚ) * ratSum ts
              (fun t => t.1 * ((t.2.1.toMLPoly.mul (clausePoly t.2.2)).coeff m : ℚ)) from
          hgen π.axiomTerms fun t ht => ⟨π.axiom_coeffs_nonneg t ht,
            (hfold_dvd dens 1).2 t.1.den
              (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩))⟩
        intro ts hts
        induction ts with
        | nil => simp only [List.map_nil, List.foldr_nil, MLPoly.coeff_zero, Int.cast_zero,
            ratSum_nil, mul_zero]
        | cons t rest ih =>
            obtain ⟨hnn, hdvd⟩ := hts t List.mem_cons_self
            simp only [List.map_cons, List.foldr_cons, MLPoly.coeff_add, MLPoly.coeff_scale,
              Int.cast_add, Int.cast_mul, Int.cast_natCast, ratSum_cons, mul_add]
            rw [hscale_q t.1 hnn hdvd, ih fun x hx => hts x (List.mem_cons_of_mem _ hx)]
            ring
      have hju_eq :
          (((π.juntaTerms.map fun h =>
              (⟨h.1.num.natAbs * (D / h.1.den), h.2⟩ : SAJuntaTerm n)).foldr
            (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc)
            (MLPoly.zero n)).coeff m : ℚ) =
          (D : ℚ) * ratSum π.juntaTerms (fun h => h.1 * (h.2.toMLPoly.coeff m : ℚ)) := by
        suffices hgen : ∀ (hs : List (ℚ × JuntaTerm n)),
            (∀ h ∈ hs, 0 ≤ h.1 ∧ h.1.den ∣ D) →
            (((hs.map fun h =>
                (⟨h.1.num.natAbs * (D / h.1.den), h.2⟩ : SAJuntaTerm n)).foldr
              (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc)
              (MLPoly.zero n)).coeff m : ℚ) =
            (D : ℚ) * ratSum hs (fun h => h.1 * (h.2.toMLPoly.coeff m : ℚ)) from
          hgen π.juntaTerms fun h hh => ⟨π.junta_coeffs_nonneg h hh,
            (hfold_dvd dens 1).2 h.1.den
              (List.mem_append_right _ (List.mem_map.mpr ⟨h, hh, rfl⟩))⟩
        intro hs hhs
        induction hs with
        | nil => simp only [List.map_nil, List.foldr_nil, MLPoly.coeff_zero, Int.cast_zero,
            ratSum_nil, mul_zero]
        | cons h rest ih =>
            obtain ⟨hnn, hdvd⟩ := hhs h List.mem_cons_self
            simp only [List.map_cons, List.foldr_cons, MLPoly.coeff_add, MLPoly.coeff_scale,
              Int.cast_add, Int.cast_mul, Int.cast_natCast, ratSum_cons, mul_add]
            rw [hscale_q h.1 hnn hdvd, ih fun x hx => hhs x (List.mem_cons_of_mem _ hx)]
            ring
      have hq_eq : ((saCombPoly
            (π.axiomTerms.map fun t => ⟨t.1.num.natAbs * (D / t.1.den), t.2.1, t.2.2⟩)
            (π.juntaTerms.map fun h => ⟨h.1.num.natAbs * (D / h.1.den), h.2⟩)).coeff m : ℚ) =
          ((MLPoly.const n (-(D : Int))).coeff m : ℚ) := by
        dsimp only [saCombPoly]
        rw [MLPoly.coeff_add, Int.cast_add, hax_eq, hju_eq, ← mul_add, href, MLPoly.coeff_const]
        by_cases hm : m = Monomial.one n
        · subst hm; simp only [↓reduceIte, Int.cast_neg, Int.cast_natCast]; ring
        · have hm' : Monomial.one n ≠ m := fun e => hm e.symm
          simp only [hm, hm', ↓reduceIte, mul_zero, Int.cast_zero]
      exact_mod_cast hq_eq }

/-- `saProofRatToInt` preserves exact `SA`-degree. -/
@[simp] theorem saProofRatToInt_degree {n : Nat} {cnf : CNF n} (π : SAProofRat cnf) :
    (saProofRatToInt π).degree = π.degree := by
  dsimp only [SAProof.degree, saCombDegree, saProofRatToInt, SAProofRat.degree]
  rw [List.foldl_map, List.foldl_map]

/-- Rational reverse simulation (`sheraliAdamsRat_to_circRes`): every rational `SAProofRat cnf`
compiles into a rational-flow `CircResProofRat cnf` with width `≤ π.degree + maxRawClauseLen cnf`. -/
theorem sheraliAdamsRat_to_circRes {n : Nat} {cnf : CNF n} (π : SAProofRat cnf) :
    ∃ ρ : CircResProofRat cnf,
      ρ.width ≤ π.degree + maxRawClauseLen cnf ∧
      ρ.size ≤ saMonomialSize (saProofRatToInt π) := by
  have h := sheraliAdams_to_circRes (saProofRatToInt π)
  refine ⟨(saToCircRes (saProofRatToInt π)).toRat, ?_, ?_⟩
  · rw [CircResProof.toRat_width]
    simpa only [saProofRatToInt_degree] using h.2.1
  · rw [CircResProof.toRat_size]
    exact h.2.2

/-! ## Section 4: Polynomial-Size Cyclic `CircRes` Refutation of `phpCNF n` & `DAGRes` Separation -/

private def phpPigeonSteps (n : Nat) (i : Fin (n + 1)) : List (CircResStep ((n + 1) * n)) :=
  ⟨.axiomRule (phpTotalityClause n i), 1⟩ ::
    symResChain (CClause.empty ((n + 1) * n)) (phpTotalityClause n i) 1

private theorem phpPigeonSteps_props (n : Nat) (i : Fin (n + 1)) :
    (∀ C : CClause ((n + 1) * n),
      netFlow (phpPigeonSteps n i) C =
        (if CClause.empty ((n + 1) * n) = C then 1 else 0) -
        intSum (List.finRange n) (fun j =>
          if (CClause.empty ((n + 1) * n)).insert ⟨phpVar n i j, false⟩ = C then 1 else 0)) ∧
    (∀ s ∈ phpPigeonSteps n i,
      s.flow = 1 ∧ s.rule.isValid (phpCNF n) = true ∧ s.rule.maxWidth ≤ n) ∧
    (phpPigeonSteps n i).length ≤ n * n + 1 := by
  dsimp only [phpPigeonSteps]
  refine ⟨fun C => ?_, fun s hs => ?_, ?_⟩
  · rw [netFlow_cons, netFlow_singleton_axiom, netFlow_symResChain]
    have hof : CClause.ofClause (phpTotalityClause n i) =
        (CClause.empty ((n + 1) * n)).insertList (phpTotalityClause n i) := rfl
    rw [hof]
    dsimp only [phpTotalityClause]
    rw [intSum_map]
    have hneg_eq : intSum (List.finRange n) (fun j =>
          if (CClause.empty ((n + 1) * n)).insert (negLit ⟨phpVar n i j, true⟩) = C then ((1 : Nat) : Int) else 0) =
        intSum (List.finRange n) (fun j =>
          if (CClause.empty ((n + 1) * n)).insert ⟨phpVar n i j, false⟩ = C then (1 : Int) else 0) :=
      intSum_congr fun j _ => rfl
    rw [hneg_eq]
    by_cases h1 : (CClause.empty ((n + 1) * n)).insertList
          ((List.finRange n).map fun j => ⟨phpVar n i j, true⟩) = C <;>
      by_cases h2 : CClause.empty ((n + 1) * n) = C <;>
      simp only [h1, h2, ↓reduceIte, Int.ofNat_one] <;> omega
  · rcases List.mem_cons.mp hs with rfl | hsr
    · refine ⟨rfl, decide_eq_true (phpTotalityClause_mem_phpCNF n i), ?_⟩
      dsimp only [CircResRule.maxWidth]
      rw [CClause.ofClause_width]
      have hle := length_dedupLits_le (phpTotalityClause n i)
      dsimp only [clauseWidth, phpTotalityClause] at hle ⊢
      rw [List.length_map, List.length_finRange] at hle
      exact hle
    · obtain ⟨hf, hv, hw⟩ := symResChain_props (phpCNF n) (CClause.empty _)
        (phpTotalityClause n i) 1 s hsr
      simp only [CClause.width_empty, Nat.zero_add, phpTotalityClause, List.length_map,
        List.length_finRange] at hw
      exact ⟨hf, hv, hw⟩
  · rw [List.length_cons]
    have hlen := symResChain_length_le (CClause.empty ((n + 1) * n)) (phpTotalityClause n i) 1
    have hpl : (phpTotalityClause n i).length = n := by
      simp only [phpTotalityClause, List.length_map, List.length_finRange]
    rw [hpl] at hlen
    omega

/-- Reduce `P_m ∨ ¬x_{m, j}` (where `P_m = {x_{r, j} | r ∈ prev}`) to `[¬x_{m, j}]`
using injectivity axioms `[¬x_{r, j}, ¬x_{m, j}]`, weakenings, and `SymRes`. -/
private def reduceHolePigeon (n : Nat) (j : Fin n) (m : Fin (n + 1)) :
    List (Fin (n + 1)) → List (CircResStep ((n + 1) * n))
  | [] => []
  | r :: rest =>
      let base := ((CClause.empty ((n + 1) * n)).insert ⟨phpVar n m j, false⟩).insertList
        (rest.map fun p => ⟨phpVar n p j, true⟩)
      ⟨.axiomRule (phpInjectivityClause n r m j), 1⟩ ::
        (weakenTo (CClause.ofClause (phpInjectivityClause n r m j))
            (base.insert ⟨phpVar n r j, false⟩) 1 ++
         [⟨.symRes base (phpVar n r j), 1⟩] ++
         reduceHolePigeon n j m rest)

private theorem reduceHolePigeon_props (n : Nat) (j : Fin n) (m : Fin (n + 1))
    (prev : List (Fin (n + 1))) (hlt : ∀ r ∈ prev, r.val < m.val) :
    (∀ C : CClause ((n + 1) * n),
      netFlow (reduceHolePigeon n j m prev) C =
        (if (CClause.empty ((n + 1) * n)).insert ⟨phpVar n m j, false⟩ = C then 1 else 0) -
        (if ((CClause.empty ((n + 1) * n)).insert ⟨phpVar n m j, false⟩).insertList
            (prev.map fun p => ⟨phpVar n p j, true⟩) = C then 1 else 0)) ∧
    (∀ s ∈ reduceHolePigeon n j m prev,
      s.flow = 1 ∧ s.rule.isValid (phpCNF n) = true ∧ s.rule.maxWidth ≤ prev.length + 1) ∧
    (reduceHolePigeon n j m prev).length ≤ prev.length * (prev.length + 3) := by
  induction prev with
  | nil =>
      refine ⟨fun C => ?_, (fun _ h => nomatch h), Nat.le_refl 0⟩
      dsimp only [reduceHolePigeon, List.map_nil, CClause.insertList]
      rw [netFlow_nil]
      exact (sub_self _).symm
  | cons r rest ih =>
      obtain ⟨ih_net, ih_props, ih_len⟩ := ih fun p hp => hlt p (List.mem_cons_of_mem _ hp)
      have hrm : r.val < m.val := hlt r List.mem_cons_self
      let cNm := (CClause.empty ((n + 1) * n)).insert ⟨phpVar n m j, false⟩
      let base := cNm.insertList (rest.map fun p => ⟨phpVar n p j, true⟩)
      have hsub : ∀ l ∈ (CClause.ofClause (phpInjectivityClause n r m j)).lits,
          l ∈ (base.insert ⟨phpVar n r j, false⟩).lits := fun l hl => by
        rw [CClause.mem_ofClause] at hl
        dsimp only [phpInjectivityClause] at hl
        rcases List.mem_cons.mp hl with rfl | hrest
        · exact (CClause.mem_insert _ _ _).mpr (Or.inl rfl)
        · obtain rfl := List.mem_singleton.mp hrest
          refine (CClause.mem_insert _ _ _).mpr (Or.inr ?_)
          exact (CClause.mem_insertList _ _ _).mpr
            (Or.inr ((CClause.mem_insert _ _ _).mpr (Or.inl rfl)))
      have hbw : base.width ≤ rest.length + 1 := by
        have h1 := width_insertList_le (rest.map fun p => ⟨phpVar n p j, true⟩) cNm
        rw [List.length_map] at h1
        have h2 : cNm.width ≤ 1 := by
          dsimp only [cNm]; exact CClause.width_insert_le _ (CClause.empty _)
        dsimp only [base]
        omega
      have hbp_w : (base.insert ⟨phpVar n r j, true⟩).width ≤ (r :: rest).length + 1 := by
        have := CClause.width_insert_le ⟨phpVar n r j, true⟩ base
        rw [List.length_cons]; omega
      have hbn_w : (base.insert ⟨phpVar n r j, false⟩).width ≤ (r :: rest).length + 1 := by
        have := CClause.width_insert_le ⟨phpVar n r j, false⟩ base
        rw [List.length_cons]; omega
      dsimp only [reduceHolePigeon]
      refine ⟨fun C => ?_, fun s hs => ?_, ?_⟩
      · rw [netFlow_cons, netFlow_append, netFlow_append, netFlow_singleton_axiom,
          netFlow_weakenTo 1 hsub C, netFlow_singleton_symRes, ih_net C]
        have hins_eq : cNm.insertList ((r :: rest).map fun p => ⟨phpVar n p j, true⟩) =
            base.insert ⟨phpVar n r j, true⟩ := rfl
        dsimp only [base, cNm] at hins_eq ⊢
        rw [hins_eq]
        by_cases h1 : CClause.ofClause (phpInjectivityClause n r m j) = C <;>
          by_cases h2 : (((CClause.empty ((n + 1) * n)).insert ⟨phpVar n m j, false⟩).insertList
            (rest.map fun p => ⟨phpVar n p j, true⟩)).insert ⟨phpVar n r j, false⟩ = C <;>
          by_cases h3 : (((CClause.empty ((n + 1) * n)).insert ⟨phpVar n m j, false⟩).insertList
            (rest.map fun p => ⟨phpVar n p j, true⟩)).insert ⟨phpVar n r j, true⟩ = C <;>
          by_cases h4 : ((CClause.empty ((n + 1) * n)).insert ⟨phpVar n m j, false⟩).insertList
            (rest.map fun p => ⟨phpVar n p j, true⟩) = C <;>
          simp only [h1, h2, h3, h4, ↓reduceIte, Int.ofNat_one] <;> omega
      · rcases List.mem_cons.mp hs with rfl | htail
        · refine ⟨rfl, decide_eq_true (phpInjectivityClause_mem_phpCNF hrm j), ?_⟩
          dsimp only [CircResRule.maxWidth]
          exact Nat.le_trans (CClause.width_le_of_subset hsub) hbn_w
        · rcases List.mem_append.mp htail with hpre | hrec
          · rcases List.mem_append.mp hpre with hwt | hsym
            · obtain ⟨hf, hv, hw⟩ := weakenTo_props (phpCNF n) 1 hsub s hwt
              exact ⟨hf, hv, Nat.le_trans hw hbn_w⟩
            · obtain rfl := List.mem_singleton.mp hsym
              refine ⟨rfl, rfl, ?_⟩
              dsimp only [CircResRule.maxWidth]
              dsimp only [base, cNm] at hbw hbp_w hbn_w
              exact Nat.max_le.mpr ⟨by rw [List.length_cons]; omega, Nat.max_le.mpr ⟨hbp_w, hbn_w⟩⟩
          · obtain ⟨hf, hv, hw⟩ := ih_props s hrec
            rw [List.length_cons]
            exact ⟨hf, hv, by omega⟩
      · simp only [List.length_cons, List.length_append, List.length_singleton]
        have hwl := weakenTo_length_le (CClause.ofClause (phpInjectivityClause n r m j))
          (base.insert ⟨phpVar n r j, false⟩) 1
        dsimp only [base, cNm] at hwl hbn_w
        rw [List.length_cons] at hbn_w
        have hlen_le : (weakenTo (CClause.ofClause (phpInjectivityClause n r m j))
            ((((CClause.empty ((n + 1) * n)).insert ⟨phpVar n m j, false⟩).insertList
              (rest.map fun p => ⟨phpVar n p j, true⟩)).insert ⟨phpVar n r j, false⟩) 1).length ≤
            rest.length + 2 := Nat.le_trans hwl hbn_w
        simp only [List.length_nil]
        nlinarith

private def prefixPigeons (n k : Nat) (hk : k ≤ n + 1) : List (Fin (n + 1)) :=
  (List.finRange k).map fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩

private theorem prefixPigeons_length (n k : Nat) (hk : k ≤ n + 1) :
    (prefixPigeons n k hk).length = k := by
  simp only [prefixPigeons, List.length_map, List.length_finRange]

private def holePrefixClause (n : Nat) (j : Fin n) (k : Nat) (hk : k ≤ n + 1) :
    CClause ((n + 1) * n) :=
  (CClause.empty ((n + 1) * n)).insertList
    ((prefixPigeons n k hk).map fun p => ⟨phpVar n p j, true⟩)

private def phpHoleStepsPrefix (n : Nat) (j : Fin n) :
    (k : Nat) → k ≤ n + 1 → List (CircResStep ((n + 1) * n))
  | 0, _ => []
  | k + 1, hk =>
      let m : Fin (n + 1) := ⟨k, hk⟩
      let prev := prefixPigeons n k (Nat.le_of_succ_le hk)
      let Pm := holePrefixClause n j k (Nat.le_of_succ_le hk)
      phpHoleStepsPrefix n j k (Nat.le_of_succ_le hk) ++
        ⟨.split Pm (phpVar n m j), 1⟩ :: reduceHolePigeon n j m prev

private theorem phpHoleStepsPrefix_props (n : Nat) (j : Fin n) :
    ∀ (k : Nat) (hk : k ≤ n + 1),
      (∀ C : CClause ((n + 1) * n),
        netFlow (phpHoleStepsPrefix n j k hk) C =
          (if holePrefixClause n j k hk = C then 1 else 0) -
          (if CClause.empty ((n + 1) * n) = C then 1 else 0) +
          intSum (prefixPigeons n k hk) (fun i =>
            if (CClause.empty ((n + 1) * n)).insert ⟨phpVar n i j, false⟩ = C then 1 else 0)) ∧
      (∀ s ∈ phpHoleStepsPrefix n j k hk,
        s.flow = 1 ∧ s.rule.isValid (phpCNF n) = true ∧ s.rule.maxWidth ≤ n + 1) ∧
      (phpHoleStepsPrefix n j k hk).length ≤ k * (k * (k + 3) + 1) := by
  intro k
  induction k with
  | zero =>
      intro hk
      refine ⟨fun C => ?_, (fun _ h => nomatch h), Nat.le_refl 0⟩
      have hpref0 : prefixPigeons n 0 hk = [] := rfl
      have hcl0 : holePrefixClause n j 0 hk = CClause.empty ((n + 1) * n) := rfl
      dsimp only [phpHoleStepsPrefix]
      rw [netFlow_nil, hpref0, hcl0, intSum_nil, Int.add_zero]
      exact (sub_self _).symm
  | succ k ih =>
      intro hk
      have hk' : k ≤ n + 1 := Nat.le_of_succ_le hk
      obtain ⟨ih_net, ih_props, ih_len⟩ := ih hk'
      let m : Fin (n + 1) := ⟨k, hk⟩
      let prev := prefixPigeons n k hk'
      let Pm := holePrefixClause n j k hk'
      have hlt : ∀ r ∈ prev, r.val < m.val := fun r hr => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
        exact i.isLt
      have hred := reduceHolePigeon_props n j m prev hlt
      have hpref_succ : prefixPigeons n (k + 1) hk = prev ++ [m] := by
        dsimp only [prefixPigeons, prev, m]
        rw [List.finRange_succ_last, List.map_append, List.map_cons, List.map_nil, List.map_map]
        rfl
      have hP_succ : holePrefixClause n j (k + 1) hk = Pm.insert ⟨phpVar n m j, true⟩ := by
        refine CClause.ext_mem fun x => ?_
        dsimp only [holePrefixClause, Pm]
        rw [hpref_succ, List.map_append, List.map_singleton]
        simp only [CClause.mem_insertList, CClause.mem_insert, List.mem_append, List.mem_singleton]
        tauto
      have hP_neg : ((CClause.empty ((n + 1) * n)).insert ⟨phpVar n m j, false⟩).insertList
            (prev.map fun p => ⟨phpVar n p j, true⟩) =
          Pm.insert ⟨phpVar n m j, false⟩ := by
        refine CClause.ext_mem fun x => ?_
        dsimp only [Pm, holePrefixClause]
        simp only [CClause.mem_insertList, CClause.mem_insert]
        tauto
      have hPm_w : Pm.width ≤ k := by
        dsimp only [Pm, holePrefixClause]
        have h1 := width_insertList_le (prev.map fun p => ⟨phpVar n p j, true⟩) (CClause.empty _)
        rw [CClause.width_empty, Nat.zero_add, List.length_map, prefixPigeons_length] at h1
        exact h1
      dsimp only [phpHoleStepsPrefix]
      refine ⟨fun C => ?_, fun s hs => ?_, ?_⟩
      · rw [netFlow_append, netFlow_cons, ih_net C, netFlow_singleton_split, hred.1 C,
          hP_succ, hP_neg, hpref_succ, intSum_append, intSum_cons, intSum_nil, Int.add_zero]
        dsimp only [Pm, m, prev]
        by_cases h2 : (holePrefixClause n j k hk').insert ⟨phpVar n ⟨k, hk⟩ j, true⟩ = C <;>
          by_cases h3 : (holePrefixClause n j k hk').insert ⟨phpVar n ⟨k, hk⟩ j, false⟩ = C <;>
          by_cases h1 : holePrefixClause n j k hk' = C <;>
          simp only [h2, h3, h1, ↓reduceIte, Int.ofNat_one] <;> omega
      · rcases List.mem_append.mp hs with h1 | h2
        · exact ih_props s h1
        · rcases List.mem_cons.mp h2 with rfl | h3
          · refine ⟨rfl, rfl, ?_⟩
            dsimp only [CircResRule.maxWidth]
            have hp := CClause.width_insert_le ⟨phpVar n m j, true⟩ Pm
            have hn := CClause.width_insert_le ⟨phpVar n m j, false⟩ Pm
            dsimp only [Pm, m] at hPm_w hp hn
            exact Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
          · obtain ⟨hf, hv, hw⟩ := hred.2.1 s h3
            rw [prefixPigeons_length] at hw
            exact ⟨hf, hv, by omega⟩
      · rw [List.length_append, List.length_cons]
        have hrl := hred.2.2
        rw [prefixPigeons_length] at hrl
        nlinarith

/-- **Explicit Polynomial-Size, Unit-Flow, Genuinely Cyclic `CircRes` Refutation of `phpCNF n`:**
Combines `n + 1` pigeon chains (each producing `+1` at `⊥` and consuming `-1` at `[¬x_{i,j}]`)
with `n` hole chains (each consuming `-1` at `⊥`, producing `+1` at `[¬x_{i,j}]`, and leaving
a harmless `+1` surplus at `P_{n+1}^{(j)}`). Every step has unit flow `1`, width `≤ n + 1`,
and total step count `≤ 3 * (n + 1) ^ 4 + 2`. -/
def phpCircResProof (n : Nat) : CircResProof (phpCNF n) :=
  let pigeons := (List.finRange (n + 1)).flatMap (phpPigeonSteps n)
  let holes := (List.finRange n).flatMap fun j => phpHoleStepsPrefix n j (n + 1) (Nat.le_refl _)
  have hpig_net : ∀ C : CClause ((n + 1) * n),
      netFlow pigeons C =
        ((n + 1 : Nat) : Int) * (if CClause.empty ((n + 1) * n) = C then 1 else 0) -
        intSum (List.finRange (n + 1)) (fun i =>
          intSum (List.finRange n) (fun j =>
            if (CClause.empty ((n + 1) * n)).insert ⟨phpVar n i j, false⟩ = C then 1 else 0)) := by
    intro C
    have hflat : ∀ (is : List (Fin (n + 1))),
        netFlow (is.flatMap (phpPigeonSteps n)) C =
          intSum is (fun i => netFlow (phpPigeonSteps n i) C) := by
      intro is
      induction is with
      | nil => rfl
      | cons i rest ih => rw [List.flatMap_cons, netFlow_append, intSum_cons, ih]
    rw [hflat, intSum_congr (fun i _ => (phpPigeonSteps_props n i).1 C), intSum_sub, intSum_const,
      List.length_finRange]
  have hhole_net : ∀ C : CClause ((n + 1) * n),
      netFlow holes C =
        intSum (List.finRange n) (fun j =>
          if holePrefixClause n j (n + 1) (Nat.le_refl _) = C then 1 else 0) -
        (n : Int) * (if CClause.empty ((n + 1) * n) = C then 1 else 0) +
        intSum (List.finRange n) (fun j =>
          intSum (List.finRange (n + 1)) (fun i =>
            if (CClause.empty ((n + 1) * n)).insert ⟨phpVar n i j, false⟩ = C then 1 else 0)) := by
    intro C
    have hflat : ∀ (js : List (Fin n)),
        netFlow (js.flatMap fun j => phpHoleStepsPrefix n j (n + 1) (Nat.le_refl _)) C =
          intSum js (fun j => netFlow (phpHoleStepsPrefix n j (n + 1) (Nat.le_refl _)) C) := by
      intro js
      induction js with
      | nil => rfl
      | cons j rest ih => rw [List.flatMap_cons, netFlow_append, intSum_cons, ih]
    have hpref_id : prefixPigeons n (n + 1) (Nat.le_refl _) = List.finRange (n + 1) := by
      dsimp only [prefixPigeons]
      exact List.map_id _
    rw [hflat, intSum_congr (fun j _ => (phpHoleStepsPrefix_props n j (n + 1) (Nat.le_refl _)).1 C),
      intSum_add, intSum_sub, intSum_const, List.length_finRange]
    simp only [hpref_id]
  have hnet_tot : ∀ C : CClause ((n + 1) * n),
      netFlow (pigeons ++ holes) C =
        (if CClause.empty ((n + 1) * n) = C then 1 else 0) +
        intSum (List.finRange n) (fun j =>
          if holePrefixClause n j (n + 1) (Nat.le_refl _) = C then 1 else 0) := fun C => by
    rw [netFlow_append, hpig_net C, hhole_net C, intSum_comm (List.finRange n) (List.finRange (n + 1))]
    push_cast
    ring
  have hsurp_nn : ∀ C : CClause ((n + 1) * n),
      0 ≤ intSum (List.finRange n) (fun j =>
        if holePrefixClause n j (n + 1) (Nat.le_refl _) = C then 1 else 0) := fun C => by
    suffices hgen : ∀ (js : List (Fin n)),
        0 ≤ intSum js (fun j =>
          if holePrefixClause n j (n + 1) (Nat.le_refl _) = C then (1 : Int) else 0) from
      hgen (List.finRange n)
    intro js
    induction js with
    | nil => exact Int.le_refl 0
    | cons j rest ih =>
        rw [intSum_cons]
        have h1 : (0 : Int) ≤ if holePrefixClause n j (n + 1) (Nat.le_refl _) = C then 1 else 0 := by
          split_ifs <;> omega
        omega
  { steps := pigeons ++ holes
    flows_pos := fun s hs => by
      rcases List.mem_append.mp hs with hp | hh
      · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hp
        rw [(phpPigeonSteps_props n i).2.1 s hi |>.1]; exact Nat.zero_lt_one
      · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hh
        rw [(phpHoleStepsPrefix_props n j (n + 1) (Nat.le_refl _)).2.1 s hj |>.1]
        exact Nat.zero_lt_one
    axioms_valid := fun s hs => by
      rcases List.mem_append.mp hs with hp | hh
      · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hp
        exact (phpPigeonSteps_props n i).2.1 s hi |>.2.1
      · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hh
        exact (phpHoleStepsPrefix_props n j (n + 1) (Nat.le_refl _)).2.1 s hj |>.2.1
    empty_net_pos := by
      have hn := hnet_tot (CClause.empty ((n + 1) * n))
      simp only [↓reduceIte] at hn
      have hnn := hsurp_nn (CClause.empty ((n + 1) * n))
      dsimp only [netFlow] at hn
      omega
    nonempty_balanced := fun C hne => by
      have hn := hnet_tot C
      have hne' : CClause.empty ((n + 1) * n) ≠ C := Ne.symm hne
      simp only [hne', ↓reduceIte, Int.zero_add] at hn
      have hnn := hsurp_nn C
      dsimp only [netFlow] at hn
      omega }

/-- **Polynomial-Size, Unit-Flow, Cyclic `CircRes` Refutation of `phpCNF n`
(`php_circRes_poly_size`):**
For every `n : Nat`, `phpCircResProof n` refutes `phpCNF n` with:
1. Width `≤ n + 1`,
2. Step count `size ≤ 3 * (n + 1) ^ 4 + 2`,
3. Unit flows (`totalFlow = size`) and binary size `bitSize ≤ (n + 3) * (3 * (n + 1) ^ 4 + 2)`,
4. For every `1 ≤ n`, a genuine directed 2-cycle `⊥ → [¬x_{0,0}] → ⊥` (`HasDirectedCycle`). -/
theorem php_circRes_poly_size (n : Nat) :
    (phpCircResProof n).width ≤ n + 1 ∧
    (phpCircResProof n).size ≤ 3 * (n + 1) ^ 4 + 2 ∧
    (phpCircResProof n).totalFlow = (phpCircResProof n).size ∧
    (phpCircResProof n).bitSize ≤ (n + 3) * (3 * (n + 1) ^ 4 + 2) ∧
    (1 ≤ n → HasDirectedCycle (phpCircResProof n).steps) := by
  have hall_prop : ∀ s ∈ (phpCircResProof n).steps, s.flow = 1 ∧ s.rule.maxWidth ≤ n + 1 := by
    intro s hs
    dsimp only [phpCircResProof] at hs
    rcases List.mem_append.mp hs with hp | hh
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hp
      have h1 := (phpPigeonSteps_props n i).2.1 s hi
      exact ⟨h1.1, Nat.le_trans h1.2.2 (Nat.le_succ n)⟩
    · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hh
      have h1 := (phpHoleStepsPrefix_props n j (n + 1) (Nat.le_refl _)).2.1 s hj
      exact ⟨h1.1, h1.2.2⟩
  have hwid : (phpCircResProof n).width ≤ n + 1 :=
    circStepsWidth_le_of_all fun s hs => (hall_prop s hs).2
  have hsz : (phpCircResProof n).size ≤ 3 * (n + 1) ^ 4 + 2 := by
    dsimp only [CircResProof.size, phpCircResProof]
    rw [List.length_append]
    have hflat_le : ∀ {α β : Type} (xs : List α) (g : α → List β) (B : Nat),
        (∀ x ∈ xs, (g x).length ≤ B) → (xs.flatMap g).length ≤ xs.length * B := by
      intro α β xs g B hB
      induction xs with
      | nil => simp only [List.flatMap_nil, List.length_nil, Nat.zero_mul, Nat.le_refl]
      | cons x rest ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
          have h1 := hB x List.mem_cons_self
          have h2 := ih fun y hy => hB y (List.mem_cons_of_mem _ hy)
          omega
    have h1 : ((List.finRange (n + 1)).flatMap (phpPigeonSteps n)).length ≤
        (n + 1) * (n * n + 1) := by
      simpa only [List.length_finRange] using
        hflat_le (List.finRange (n + 1)) (phpPigeonSteps n) (n * n + 1)
          (fun i _ => (phpPigeonSteps_props n i).2.2)
    have h2 : ((List.finRange n).flatMap fun j =>
          phpHoleStepsPrefix n j (n + 1) (Nat.le_refl _)).length ≤
        n * ((n + 1) * ((n + 1) * (n + 4) + 1)) := by
      simpa only [List.length_finRange] using
        hflat_le (List.finRange n) (fun j => phpHoleStepsPrefix n j (n + 1) (Nat.le_refl _))
          ((n + 1) * ((n + 1) * (n + 4) + 1))
          (fun j _ => (phpHoleStepsPrefix_props n j (n + 1) (Nat.le_refl _)).2.2)
    have hbound : (n + 1) * (n * n + 1) + n * ((n + 1) * ((n + 1) * (n + 4) + 1)) ≤
        3 * (n + 1) ^ 4 + 2 := by
      have hpoly : (n + 1) ^ 4 = (n + 1) * (n + 1) * (n + 1) * (n + 1) := by ring
      rw [hpoly]
      nlinarith
    omega
  have htf : (phpCircResProof n).totalFlow = (phpCircResProof n).size := by
    dsimp only [CircResProof.totalFlow, CircResProof.size]
    rw [natSum_congr (g := fun _ => 1) (fun s hs => (hall_prop s hs).1), natSum_const, Nat.mul_one]
  have hbs : (phpCircResProof n).bitSize ≤ (n + 3) * (3 * (n + 1) ^ 4 + 2) := by
    dsimp only [CircResProof.bitSize]
    have hle : natSum (phpCircResProof n).steps
          (fun s => (Nat.log2 s.flow + 1) + s.rule.maxWidth + 1) ≤
        natSum (phpCircResProof n).steps (fun _ => n + 3) :=
      natSum_le_natSum fun s hs => by
        obtain ⟨hf, hw⟩ := hall_prop s hs
        rw [hf]
        have hlog : Nat.log2 1 = 0 := rfl
        omega
    rw [natSum_const] at hle
    have hmul : (phpCircResProof n).steps.length * (n + 3) ≤ (n + 3) * (3 * (n + 1) ^ 4 + 2) := by
      rw [Nat.mul_comm (phpCircResProof n).steps.length (n + 3)]
      exact Nat.mul_le_mul_left (n + 3) hsz
    exact Nat.le_trans hle hmul
  refine ⟨hwid, hsz, htf, hbs, fun hn1 => ?_⟩
  let i0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  let j0 : Fin n := ⟨0, hn1⟩
  let v0 : Fin ((n + 1) * n) := phpVar n i0 j0
  let emp := CClause.empty ((n + 1) * n)
  let cNeg0 := emp.insert ⟨v0, false⟩
  -- Edge 1 (`emp → cNeg0`): comes from Hole `j0`'s `k = 0` step `split emp v0`:
  have hsplit_mem : ⟨.split emp v0, 1⟩ ∈ (phpCircResProof n).steps := by
    dsimp only [phpCircResProof]
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨j0, List.mem_finRange j0, ?_⟩)
    -- `phpHoleStepsPrefix n j0 (n + 1) _` starts with `phpHoleStepsPrefix n j0 1 _` which
    -- contains `⟨.split emp v0, 1⟩`!
    have hmem_pref : ∀ (k : Nat) (hk : k ≤ n + 1), 1 ≤ k →
        ⟨.split emp v0, 1⟩ ∈ phpHoleStepsPrefix n j0 k hk := by
      intro k
      induction k with
      | zero => intro _ h1; omega
      | succ k' ih =>
          intro hk _
          cases k' with
          | zero =>
              dsimp only [phpHoleStepsPrefix]
              refine List.mem_append_right _ List.mem_cons_self
          | succ k'' =>
              dsimp only [phpHoleStepsPrefix]
              exact List.mem_append_left _ (ih (Nat.le_of_succ_le hk) (Nat.succ_le_succ (Nat.zero_le _)))
    exact hmem_pref (n + 1) (Nat.le_refl _) (Nat.succ_le_succ (Nat.zero_le _))
  -- Edge 2 (`cNeg0 → emp`): comes from Pigeon `i0`'s `symResChain` final step `symRes emp v0`:
  have hsym_mem : ⟨.symRes emp v0, 1⟩ ∈ (phpCircResProof n).steps := by
    dsimp only [phpCircResProof]
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨i0, List.mem_finRange i0, ?_⟩)
    dsimp only [phpPigeonSteps]
    refine List.mem_cons_of_mem _ ?_
    have hfr : ∃ rest : List (Fin n), List.finRange n = j0 :: rest := by
      cases n with
      | zero => omega
      | succ m =>
          refine ⟨(List.finRange m).map Fin.succ, ?_⟩
          rw [List.finRange_succ]
          rfl
    obtain ⟨rest, hrest⟩ := hfr
    dsimp only [phpTotalityClause]
    rw [hrest, List.map_cons]
    dsimp only [symResChain]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have he1 : ClauseEdge (phpCircResProof n).steps emp cNeg0 :=
    ⟨⟨.split emp v0, 1⟩, hsplit_mem, List.mem_cons_self,
      List.mem_cons_of_mem _ List.mem_cons_self⟩
  have he2 : ClauseEdge (phpCircResProof n).steps cNeg0 emp :=
    ⟨⟨.symRes emp v0, 1⟩, hsym_mem, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_self⟩
  exact ⟨emp, ClauseReach.step he1 (ClauseReach.single he2)⟩

/-- **Atserias–Lauria Exponential & Superpolynomial Separation of `CircRes` over `DAGRes` and
`TreeSA` on Standard `phpCNF n` (`circRes_exp_beats_resolution`):**
1. For every `n : Nat`, `CircRes` refutes `phpCNF n` in polynomial size `≤ 3 * (n + 1) ^ 4 + 2`
   with unit flows and width `≤ n + 1` (genuinely cyclic for `1 ≤ n`).
2. For every `n ≥ 4 ^ 125`, every general `DAGResProof (phpCNF n)` requires exponential size
   `2 ^ (natRoot 125 n) ≤ (π.size * (3 * n + 4) + 1) * (2 * (n + 1) * n + 2 * n + 5) + 1`.
3. For every polynomial `(K, C)`, there exists `n ≥ 2` where every `DAGResProof (phpCNF n)`
   satisfies `C * (n + 2) ^ K < π.size` while `phpCircResProof n` has size `≤ 3 * (n + 1) ^ 4 + 2`.
4. For every `n : Nat`, every `TreeSAProof (phpCNF n)` requires at least `2 ^ (n - 1)` leaves
   and size. -/
theorem circRes_exp_beats_resolution :
    (∀ n : Nat,
      (phpCircResProof n).width ≤ n + 1 ∧
      (phpCircResProof n).size ≤ 3 * (n + 1) ^ 4 + 2 ∧
      (phpCircResProof n).totalFlow = (phpCircResProof n).size ∧
      (1 ≤ n → HasDirectedCycle (phpCircResProof n).steps)) ∧
    (∀ (n : Nat), 4 ^ 125 ≤ n → ∀ (π : DAGResProof (phpCNF n)),
      4 ≤ AC0FregePHPLowerBound.natRoot 125 n ∧
      2 ^ (AC0FregePHPLowerBound.natRoot 125 n) ≤
        (π.size * (3 * n + 4) + 1) * (2 * (n + 1) * n + 2 * n + 5) + 1) ∧
    (∀ (K C : Nat), ∃ n : Nat, 2 ≤ n ∧
      (phpCircResProof n).size ≤ 3 * (n + 1) ^ 4 + 2 ∧
      ∀ (π : DAGResProof (phpCNF n)), C * (n + 2) ^ K < π.size) ∧
    (∀ (n : Nat) (T : SheraliAdamsPHPLowerBound.TreeSAProof (phpCNF n)),
      2 ^ (n - 1) ≤ T.leaves ∧ 2 ^ (n - 1) ≤ T.size) := by
  refine ⟨fun n => ?_, fun n hn π => TreeCPCommunicationCore.dagRes_php_exp_lower_bound n hn π,
    fun K C => ?_, fun n T => SheraliAdamsPHPLowerBound.php_tree_sa_exp_lower_bound n T⟩
  · have h := php_circRes_poly_size n
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩
  · obtain ⟨n, hn2, hlb⟩ := TreeCPCommunicationCore.dagRes_php_superpoly_lower_bound K C
    exact ⟨n, hn2, (php_circRes_poly_size n).2.1, hlb⟩

end PNP.SheraliAdamsToCircularResolution
