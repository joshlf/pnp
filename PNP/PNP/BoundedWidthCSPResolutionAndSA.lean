/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CSPProofComplexityCore
import PNP.ResolutionWidthGameAndSAAtlas

/-!
# Bounded-Width CSPs (`k`-Consistency, Majority, & Semilattice) ↔ Narrow `DAGRes` & `SA`

This module formalizes the bounded-width half of the Atserias–Ochremiak (*LICS* 2018 / *ToCL* 2019),
Baker–Pixley (1975), Jeavons–Cohen–Cooper (1998), and Dalmau–Pearson (1999) CSP proof-complexity
classification, connecting universal-algebraic polymorphisms directly to `PNP.AtseriasDalmauWidthDuality`
and `PNP.ResolutionWidthGameAndSAAtlas`:

1. **Polynomial-Size Narrow-Width `DAGRes` & `SA` Compiler (`Section 1`):**
   - Proves `binomLe_le_pow : binomLe n k ≤ (n + 1) ^ k`.
   - Compiles canonical width-`k` Resolution saturation (`saturateWidth k F`) into an explicit DAG
     derivation (`satDAGAt k F`) that reuses every derived canonical clause, proving
     `narrowWidth_implies_poly_dagRes_and_sa`: every `HasNarrowWidthRefutation F k` yields:
     - a `DAGResProof F` with `narrowWidth π ≤ k`, `π.width ≤ max k (cnfWidth F)`, and polynomial
       size `π.size ≤ F.length + 2 ^ k * binomLe n k + 1 ≤ F.length + (2 * (n + 1)) ^ k + 1`; and
     - an integer-multiplier `SAProof F` (`σ.denom = 1`) of constant degree
       `σ.degree ≤ max k (cnfWidth F) + 1` and explicit polynomial `termCount` and `size`.

2. **`CSP(Γ)` Pebble-Game & Consistency Duality (`Section 2`):**
   - Defines relational `p`-consistency families `CSPKConsistency I p := RelKConsistency (cspToRelHom I) p`
     and proves `csp_kConsistency_duality`, bridging `CSPKConsistency I p`,
     `KConsistencyFamily (cspToCNF I)`, `SpoilerWinsPebbleGame (cspToCNF I)`,
     `HasNarrowWidthRefutation (cspToCNF I)`, and `SAProof (cspToCNF I)`.

3. **Baker–Pixley / Majority Bounded-Width Theorem (`Section 3`):**
   - Proves the Baker–Pixley binary-projection theorem (`baker_pixley_of_majority`) and closes any
     `CSPKConsistency I p` family under coordinatewise majority (`MajClosed.toCSPKConsistency`).
   - Constructs a global satisfying assignment by incremental Helly extension (`majority_extend_to_var`),
     proving `majority_polymorphism_implies_3_consistency_decides_csp`: over any majority template `Γ`
     (`0 < d`, `3 ≤ p`, `Γ.maxArity ≤ p`), `Nonempty (CSPKConsistency I p) ↔ CSPSat I`.
   - Deduces `majority_csp_has_width3_poly_dagRes_and_sa` (and `twoSat_csp_width3_poly_dagRes_and_sa`
     for `twoSatTemplate`): every unsatisfiable `CSP(Γ)` instance admits a constant-width,
     polynomial-size `DAGResProof` AND a constant-degree, polynomial-size `SAProof`.

4. **Semilattice / Horn Bounded-Width Theorem (`Section 4`):**
   - Closes any `CSPKConsistency I p` family under a semilattice polymorphism (`OpClosed.toCSPKConsistency`),
     extracts the unique `op`-minimum allowed value `φ(v)` per variable, and proves
     `semilattice_polymorphism_implies_consistency_decides_csp`: for `1 ≤ p` and `Γ.maxArity ≤ p`,
     `Nonempty (CSPKConsistency I p) ↔ CSPSat I`.
   - Deduces `semilattice_csp_unit_prop_poly_dagRes` and `horn3_csp_unit_prop_poly_dagRes`: every
     unsatisfiable semilattice / `Horn-3-SAT` CSP admits constant-width polynomial-size `DAGRes`
     and constant-degree polynomial-size `SA` refutations.

## Prior-Art Context

Constructively complements `cslib-community/cslib-frontier` (`Logics/Polymorphism.lean`,
`Logics/Polymorphism/BooleanClone.lean`,
`Logics/Propositional/CSP/PrimitivePositive/Polymorphism.lean`, and `Problems/HornSAT.lean`)
and builds directly on our published modules `PNP.AtseriasDalmauWidthDuality`,
`PNP.ExistentialPebbleConsistencyCore`, `PNP.BerkholzResolutionWidthHardness`, and
`PNP.ResolutionWidthGameAndSAAtlas`.

## References

- Albert Atserias and Joanna Ochremiak (2019), *Proof complexity meets algebra*, ACM Trans.
  Comput. Logic 20(1), Article 1 (preliminary version in *LICS* 2018, 65–74).
- Albert Atserias and Víctor Dalmau (2008), *A combinatorial characterization of resolution
  width*, J. Comput. System Sci. 74(3), 323–334.
- Kirby A. Baker and Alden F. Pixley (1975), *Polynomial interpolation and the Chinese remainder
  theorem for algebraic systems*, Math. Z. 143(2), 165–174.
- Peter Jeavons, David Cohen, and Martin Cooper (1998), *Constraints, consistency and closure*,
  Artif. Intell. 101(1–2), 251–265.
- Víctor Dalmau and Justin Pearson (1999), *Closure functions and width 1 problems*, CP 1999,
  159–173.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BoundedWidthCSPResolutionAndSA

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.SheraliAdamsCore
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality
open PNP.BerkholzResolutionWidthHardness
open PNP.ResolutionWidthGameAndSAAtlas
open PNP.CSPProofComplexityCore

/-! ## Section 1: Polynomial-Size Narrow-Width `DAGRes` & `SA` Saturation Compiler -/

/-- Explicit polynomial upper bound `binomLe n m ≤ (n + 1) ^ m` for cumulative binomial sums. -/
theorem binomLe_le_pow (n m : Nat) : binomLe n m ≤ (n + 1) ^ m := by
  induction n generalizing m with
  | zero =>
      rw [binomLe_zero_left, Nat.zero_add, Nat.one_pow]
  | succ n ih =>
      cases m with
      | zero =>
          rw [binomLe_zero_right, Nat.pow_zero]
      | succ m =>
          dsimp only [binomLe]
          have h1 := ih (m + 1)
          have h2 := ih m
          have hstep : (n + 1) ^ (m + 1) + (n + 1) ^ m ≤ (n + 2) ^ (m + 1) := by
            rw [Nat.pow_succ (n + 1) m, Nat.mul_comm ((n + 1) ^ m) (n + 1)]
            have hsum : (n + 1) * (n + 1) ^ m + (n + 1) ^ m = (n + 2) * (n + 1) ^ m := by
              calc
                (n + 1) * (n + 1) ^ m + (n + 1) ^ m
                    = (n + 1) * (n + 1) ^ m + 1 * (n + 1) ^ m := by rw [Nat.one_mul]
                _ = (n + 2) * (n + 1) ^ m := (Nat.add_mul (n + 1) 1 _).symm
            rw [hsum, Nat.pow_succ (n + 2) m, Nat.mul_comm ((n + 2) ^ m) (n + 2)]
            exact Nat.mul_le_mul_left (n + 2) (Nat.pow_le_pow_left (Nat.le_succ (n + 1)) m)
          exact Nat.le_trans (Nat.add_le_add h1 h2) hstep

private theorem memBool_true_iff_bw {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact ⟨(fun h => by cases h), (fun h => nomatch h)⟩
  | cons y ys ih =>
      dsimp only [memBool, List.any_cons]
      constructor
      · intro h
        rcases (Bool.or_eq_true _ _).mp h with hxy | hys
        · exact (of_decide_eq_true hxy) ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem y (ih.mp hys)
      · intro h
        rcases List.mem_cons.mp h with rfl | hys
        · exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))
        · exact (Bool.or_eq_true _ _).mpr (Or.inr (ih.mpr hys))

private theorem memBool_false_iff_bw {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = false ↔ x ∉ xs := by
  cases hm : memBool x xs with
  | false =>
      exact ⟨(fun _ hx => by have := memBool_true_iff_bw.mpr hx; rw [hm] at this; cases this),
        (fun _ => rfl)⟩
  | true =>
      exact ⟨(fun h => by cases h), (fun hnot => False.elim (hnot (memBool_true_iff_bw.mp hm)))⟩

/-- Find a single valid `.weaken` or `.resolve` `DAGResStep` deriving `c` from `prev`. -/
def findStepForClause {n : Nat} (prev : List (Clause n)) (c : Clause n) : Option (DAGResStep n) :=
  match (List.range prev.length).find? (fun i =>
      match prev[i]? with
      | some c₀ => c₀.all fun lt => decide (lt ∈ c)
      | none => false) with
  | some i => some (.weaken i c)
  | none =>
      (List.finRange n).findSome? fun x =>
        (List.range prev.length).findSome? fun iL =>
          match prev[iL]? with
          | none => none
          | some cL =>
              if decide (⟨x, true⟩ ∈ cL) &&
                 cL.all (fun lt => decide (lt = ⟨x, true⟩) || decide (lt ∈ c)) then
                (List.range prev.length).findSome? fun iR =>
                  match prev[iR]? with
                  | none => none
                  | some cR =>
                      if decide (⟨x, false⟩ ∈ cR) &&
                         cR.all (fun lt => decide (lt = ⟨x, false⟩) || decide (lt ∈ c)) then
                        some (.resolve x iL iR c)
                      else none
              else none

private theorem findStepForClause_sound {n k : Nat} {F : CNF n}
    {prev : List (Clause n)} {c : Clause n} {s : DAGResStep n}
    (hcw : clauseWidth c ≤ k)
    (hfind : findStepForClause prev c = some s) :
    s.clause = c ∧ s.isValid F prev = true ∧ isNarrowStep k s = true := by
  dsimp only [findStepForClause] at hfind
  cases hw : (List.range prev.length).find? (fun i =>
      match prev[i]? with
      | some c₀ => c₀.all fun lt => decide (lt ∈ c)
      | none => false) with
  | some i =>
      rw [hw] at hfind
      injection hfind with hs_eq
      subst hs_eq
      have hok := List.find?_some (p := fun (i : Nat) =>
        match prev[i]? with
        | some (c₀ : Clause n) => c₀.all fun lt => decide (lt ∈ c)
        | none => false) hw
      refine ⟨rfl, ?_, decide_eq_true hcw⟩
      dsimp only [DAGResStep.isValid]
      cases hpi : prev[i]? <;> simp [hpi] at hok ⊢
      exact hok
  | none =>
      rw [hw] at hfind
      obtain ⟨_, x, _, _, hx_some, _⟩ := List.findSome?_eq_some_iff.mp hfind
      obtain ⟨_, iL, _, _, hL_some, _⟩ := List.findSome?_eq_some_iff.mp hx_some
      cases hgL : prev[iL]? with
      | none => rw [hgL] at hL_some; cases hL_some
      | some cL =>
          rw [hgL] at hL_some
          dsimp only at hL_some
          split_ifs at hL_some with hcondL
          obtain ⟨_, iR, _, _, hR_some, _⟩ := List.findSome?_eq_some_iff.mp hL_some
          cases hgR : prev[iR]? with
          | none => rw [hgR] at hR_some; cases hR_some
          | some cR =>
              rw [hgR] at hR_some
              dsimp only at hR_some
              split_ifs at hR_some with hcondR
              injection hR_some with hs_eq
              subst hs_eq
              refine ⟨rfl, ?_, decide_eq_true hcw⟩
              dsimp only [DAGResStep.isValid]
              rw [hgL, hgR]
              simp only [Bool.and_eq_true] at hcondL hcondR ⊢
              exact ⟨⟨⟨hcondL.1, hcondR.1⟩, hcondL.2⟩, hcondR.2⟩

private theorem findSome?_isSome_of_mem {α β : Type} {f : α → Option β} {xs : List α}
    {x : α} (hx : x ∈ xs) (hfx : (f x).isSome = true) :
    (xs.findSome? f).isSome = true := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      dsimp only [List.findSome?]
      cases hfy : f y with
      | some b => rfl
      | none =>
          rcases List.mem_cons.mp hx with rfl | hys
          · rw [hfy] at hfx; cases hfx
          · exact ih hys

private theorem findStepForClause_complete {n : Nat} {F : CNF n}
    {D prev : List (Clause n)} {c : Clause n}
    (hsub : ∀ d ∈ F ++ D, d ∈ prev)
    (hcan : canDeriveCanonStep F D c = true)
    (hnot : c ∉ prev) :
    (findStepForClause prev c).isSome = true := by
  have hmem_idx : ∀ {d : Clause n}, d ∈ prev → ∃ i ∈ List.range prev.length, prev[i]? = some d := by
    intro d hd
    obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hd
    exact ⟨i, List.mem_range.mpr hi_lt, by rw [List.getElem?_eq_getElem hi_lt, hi_eq]⟩
  dsimp only [findStepForClause]
  cases hw : (List.range prev.length).find? (fun i =>
      match prev[i]? with
      | some c₀ => c₀.all fun lt => decide (lt ∈ c)
      | none => false) with
  | some i => rfl
  | none =>
      dsimp only [canDeriveCanonStep] at hcan
      rcases (Bool.or_eq_true _ _).mp hcan with h12 | hres
      · rcases (Bool.or_eq_true _ _).mp h12 with hmemD | hax
        · exact False.elim (hnot (hsub c (List.mem_append_right _ (memBool_true_iff_bw.mp hmemD))))
        · obtain ⟨A, hAF, hAsub⟩ := List.any_eq_true.mp hax
          obtain ⟨i, hi_r, hi_get⟩ := hmem_idx (hsub A (List.mem_append_left _ hAF))
          have hbad := List.find?_eq_none.mp hw i hi_r
          rw [hi_get] at hbad
          dsimp only at hbad
          have hall : A.all (fun lt => decide (lt ∈ c)) = true :=
            List.all_eq_true.mpr fun lt hlt =>
              decide_eq_true (memBool_true_iff_bw.mp (List.all_eq_true.mp hAsub lt hlt))
          rw [hall] at hbad
          exact False.elim (hbad rfl)
      · obtain ⟨x, hx_r, hL⟩ := List.any_eq_true.mp hres
        obtain ⟨cL, hcL_in, hL_rest⟩ := List.any_eq_true.mp hL
        obtain ⟨hL_cond, hR⟩ := (Bool.and_eq_true _ _).mp hL_rest
        obtain ⟨hxL, hsubL⟩ := (Bool.and_eq_true _ _).mp hL_cond
        obtain ⟨cR, hcR_in, hR_cond⟩ := List.any_eq_true.mp hR
        obtain ⟨hxR, hsubR⟩ := (Bool.and_eq_true _ _).mp hR_cond
        obtain ⟨iL, hiL_r, hiL_get⟩ := hmem_idx (hsub cL hcL_in)
        obtain ⟨iR, hiR_r, hiR_get⟩ := hmem_idx (hsub cR hcR_in)
        refine findSome?_isSome_of_mem hx_r ?_
        refine findSome?_isSome_of_mem hiL_r ?_
        rw [hiL_get]
        dsimp only
        have hcondL : (decide (⟨x, true⟩ ∈ cL) &&
            cL.all (fun lt => decide (lt = ⟨x, true⟩) || decide (lt ∈ c))) = true := by
          rw [Bool.and_eq_true]
          refine ⟨hxL, List.all_eq_true.mpr fun lt hlt => ?_⟩
          rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp hsubL lt hlt) with heq | hmem
          · exact (Bool.or_eq_true _ _).mpr (Or.inl heq)
          · exact (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true (memBool_true_iff_bw.mp hmem)))
        simp only [hcondL, ↓reduceIte]
        refine findSome?_isSome_of_mem hiR_r ?_
        rw [hiR_get]
        dsimp only
        have hcondR : (decide (⟨x, false⟩ ∈ cR) &&
            cR.all (fun lt => decide (lt = ⟨x, false⟩) || decide (lt ∈ c))) = true := by
          rw [Bool.and_eq_true]
          refine ⟨hxR, List.all_eq_true.mpr fun lt hlt => ?_⟩
          rcases (Bool.or_eq_true _ _).mp (List.all_eq_true.mp hsubR lt hlt) with heq | hmem
          · exact (Bool.or_eq_true _ _).mpr (Or.inl heq)
          · exact (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true (memBool_true_iff_bw.mp hmem)))
        simp only [hcondR, ↓reduceIte]
        rfl

private theorem dagStepsValid_append_bw {n : Nat} {F : CNF n}
    (ss₁ ss₂ : List (DAGResStep n)) :
    ∀ (prev : List (Clause n)),
      dagStepsValid F prev (ss₁ ++ ss₂) =
        (dagStepsValid F prev ss₁ &&
          dagStepsValid F (prev ++ ss₁.map DAGResStep.clause) ss₂) := by
  induction ss₁ with
  | nil => intro prev; simp [dagStepsValid]
  | cons s rest ih =>
      intro prev
      simp only [List.cons_append, dagStepsValid, List.map_cons, ih, Bool.and_assoc,
        List.append_assoc, List.singleton_append, List.nil_append]

/-- Single saturation sweep appending at most one narrow `DAGResStep` per newly derivable
canonical clause `c ∈ cs`. -/
def satDAGFold {n : Nat} (steps : List (DAGResStep n)) : List (Clause n) → List (DAGResStep n)
  | [] => steps
  | c :: cs =>
      let prev := steps.map DAGResStep.clause
      if memBool c prev then
        satDAGFold steps cs
      else
        match findStepForClause prev c with
        | some s => satDAGFold (steps ++ [s]) cs
        | none => satDAGFold steps cs

/-- One pass of DAG saturation across `allCanonClausesLe n k`. -/
def oneSatDAGPass {n : Nat} (k : Nat) (steps : List (DAGResStep n)) : List (DAGResStep n) :=
  satDAGFold steps (allCanonClausesLe n k)

/-- Iterate `oneSatDAGPass k` for `r` rounds starting from `F.map .axiomClause`. -/
def satDAGAt {n : Nat} (k : Nat) (F : CNF n) : Nat → List (DAGResStep n)
  | 0 => F.map DAGResStep.axiomClause
  | r + 1 => oneSatDAGPass k (satDAGAt k F r)

private structure SatDAGInv {n : Nat} (k : Nat) (F : CNF n) (steps : List (DAGResStep n)) : Prop where
  valid : dagStepsValid F [] steps = true
  narrow : steps.all (isNarrowStep k) = true
  pref : steps.take F.length = F.map DAGResStep.axiomClause
  tail_nodup : ((steps.drop F.length).map DAGResStep.clause).Nodup
  tail_canon : ∀ c ∈ (steps.drop F.length).map DAGResStep.clause, c ∈ allCanonClausesLe n k

private theorem satDAGFold_preserves_inv {n : Nat} (k : Nat) (F : CNF n) :
    ∀ (cs : List (Clause n)) (steps : List (DAGResStep n)),
      (∀ c ∈ cs, c ∈ allCanonClausesLe n k) →
      SatDAGInv k F steps →
      SatDAGInv k F (satDAGFold steps cs) ∧
      (∀ d ∈ steps.map DAGResStep.clause, d ∈ (satDAGFold steps cs).map DAGResStep.clause) ∧
      (∀ (D : List (Clause n)),
        (∀ d ∈ F ++ D, d ∈ steps.map DAGResStep.clause) →
        ∀ c ∈ cs, canDeriveCanonStep F D c = true →
          c ∈ (satDAGFold steps cs).map DAGResStep.clause)
  | [], steps, _, hinv =>
      ⟨hinv, fun _ hd => hd, fun _ _ _ hc _ => nomatch hc⟩
  | c :: cs, steps, hcs, hinv => by
      have hc_canon : c ∈ allCanonClausesLe n k := hcs c List.mem_cons_self
      have hcw : clauseWidth c ≤ k := clauseWidth_le_of_mem_allCanonClausesLe hc_canon
      have hcs_rest : ∀ d ∈ cs, d ∈ allCanonClausesLe n k :=
        fun d hd => hcs d (List.mem_cons_of_mem c hd)
      dsimp only [satDAGFold]
      cases hm : memBool c (steps.map DAGResStep.clause) with
      | true =>
          simp only [↓reduceIte]
          obtain ⟨hinv', hmono, hcov⟩ := satDAGFold_preserves_inv k F cs steps hcs_rest hinv
          refine ⟨hinv', hmono, fun D hD x hx hcan => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx_rest
          · exact hmono x (memBool_true_iff_bw.mp hm)
          · exact hcov D hD x hx_rest hcan
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hc_nin : c ∉ steps.map DAGResStep.clause := memBool_false_iff_bw.mp hm
          cases hf : findStepForClause (steps.map DAGResStep.clause) c with
          | none =>
              dsimp only
              obtain ⟨hinv', hmono, hcov⟩ := satDAGFold_preserves_inv k F cs steps hcs_rest hinv
              refine ⟨hinv', hmono, fun D hD x hx hcan => ?_⟩
              rcases List.mem_cons.mp hx with rfl | hx_rest
              · exfalso
                have hsome := findStepForClause_complete hD hcan hc_nin
                rw [hf] at hsome; cases hsome
              · exact hcov D hD x hx_rest hcan
          | some s =>
              dsimp only
              obtain ⟨hs_cl, hs_val, hs_nar⟩ := findStepForClause_sound (F := F) hcw hf
              have hlen_ge : F.length ≤ steps.length := by
                have h := congrArg List.length hinv.pref
                rw [List.length_take, List.length_map] at h
                omega
              have hinv1 : SatDAGInv k F (steps ++ [s]) :=
                { valid := by
                    rw [dagStepsValid_append_bw, Bool.and_eq_true, List.nil_append]
                    exact ⟨hinv.valid, by simp [dagStepsValid, hs_val]⟩
                  narrow := by
                    rw [List.all_append, Bool.and_eq_true]
                    exact ⟨hinv.narrow, by simp [hs_nar]⟩
                  pref := by
                    rw [List.take_append_of_le_length hlen_ge]
                    exact hinv.pref
                  tail_nodup := by
                    rw [List.drop_append_of_le_length hlen_ge, List.map_append, List.map_singleton,
                      hs_cl]
                    refine List.nodup_append.mpr ⟨hinv.tail_nodup, List.nodup_singleton c,
                      fun a ha b hb heq => ?_⟩
                    obtain rfl := List.mem_singleton.mp hb
                    subst heq
                    obtain ⟨st, hst_drop, rfl⟩ := List.mem_map.mp ha
                    exact hc_nin (List.mem_map.mpr ⟨st, List.mem_of_mem_drop hst_drop, rfl⟩)
                  tail_canon := by
                    rw [List.drop_append_of_le_length hlen_ge, List.map_append, List.map_singleton,
                      hs_cl]
                    intro d hd
                    rcases List.mem_append.mp hd with h1 | h2
                    · exact hinv.tail_canon d h1
                    · obtain rfl := List.mem_singleton.mp h2; exact hc_canon }
              obtain ⟨hinv', hmono, hcov⟩ := satDAGFold_preserves_inv k F cs (steps ++ [s]) hcs_rest hinv1
              have hmono0 : ∀ d ∈ steps.map DAGResStep.clause,
                  d ∈ (satDAGFold (steps ++ [s]) cs).map DAGResStep.clause := fun d hd =>
                hmono d (by rw [List.map_append]; exact List.mem_append_left _ hd)
              refine ⟨hinv', hmono0, fun D hD x hx hcan => ?_⟩
              rcases List.mem_cons.mp hx with rfl | hx_rest
              · refine hmono x ?_
                rw [List.map_append, List.map_singleton, hs_cl]
                exact List.mem_append_right _ List.mem_cons_self
              · exact hcov D (fun d hd => by
                  rw [List.map_append]; exact List.mem_append_left _ (hD d hd)) x hx_rest hcan

private theorem satDAGAt_init_inv {n : Nat} (k : Nat) (F : CNF n) :
    SatDAGInv k F (F.map DAGResStep.axiomClause) := by
  have hval_all : ∀ (cs : List (Clause n)) (prev : List (Clause n)),
      (∀ c ∈ cs, c ∈ F) → dagStepsValid F prev (cs.map DAGResStep.axiomClause) = true := by
    intro cs
    induction cs with
    | nil => intro _ _; rfl
    | cons c rest ih =>
        intro prev hc
        simp only [List.map_cons, dagStepsValid, DAGResStep.isValid,
          hc c List.mem_cons_self, decide_true, Bool.true_and]
        exact ih _ fun d hd => hc d (List.mem_cons_of_mem c hd)
  exact
    { valid := hval_all F [] fun _ h => h
      narrow := by
        rw [List.all_map]
        exact List.all_eq_true.mpr fun _ _ => rfl
      pref := by rw [List.take_of_length_le (by rw [List.length_map])]
      tail_nodup := by rw [List.drop_of_length_le (by rw [List.length_map])]; simp
      tail_canon := by rw [List.drop_of_length_le (by rw [List.length_map])]; intro _ h; cases h }

private theorem satDAGAt_spec {n : Nat} (k : Nat) (F : CNF n) :
    ∀ r : Nat,
      SatDAGInv k F (satDAGAt k F r) ∧
      (∀ c ∈ F, c ∈ (satDAGAt k F r).map DAGResStep.clause) ∧
      (∀ c ∈ saturateWidthAt k F r, c ∈ (satDAGAt k F r).map DAGResStep.clause)
  | 0 => by
      refine ⟨satDAGAt_init_inv k F, fun c hc => ?_, fun _ h => nomatch h⟩
      dsimp only [satDAGAt]
      rw [List.map_map]
      exact List.mem_map.mpr ⟨c, hc, rfl⟩
  | r + 1 => by
      obtain ⟨hinv, hF, hsat⟩ := satDAGAt_spec k F r
      obtain ⟨hinv', hmono, hcov⟩ :=
        satDAGFold_preserves_inv k F (allCanonClausesLe n k) (satDAGAt k F r) (fun _ h => h) hinv
      refine ⟨hinv', fun c hc => hmono c (hF c hc), fun c hc => ?_⟩
      dsimp only [saturateWidthAt, widthSatStep] at hc
      obtain ⟨hc_canon, hcan⟩ := List.mem_filter.mp hc
      exact hcov (saturateWidthAt k F r)
        (fun d hd => (List.mem_append.mp hd).elim (hF d) (hsat d)) c hc_canon hcan

/-- **Polynomial-Size Narrow-Width `DAGRes` & `SA` Compiler (`narrowWidth_implies_poly_dagRes_and_sa`):**
For every `F : CNF n` and width bound `k : Nat`, whenever `HasNarrowWidthRefutation F k`:
1. There exists a `DAGResProof F` with `narrowWidth π ≤ k`, `π.width ≤ max k (cnfWidth F)`,
   and explicit polynomial size `π.size ≤ F.length + 2 ^ k * binomLe n k + 1`
   (in particular `π.size ≤ F.length + (2 * (n + 1)) ^ k + 1`);
2. There exists an integer-multiplier `SAProof F` (`σ.denom = 1`) of degree
   `σ.degree ≤ max k (cnfWidth F) + 1`, `σ.termCount ≤ (4 * n + 3) * π.size`, and
   `σ.size ≤ 1 + (4 * n + 3) * π.size * (2 * π.size + 2 * n + maxRawClauseLen F + 3)`. -/
theorem narrowWidth_implies_poly_dagRes_and_sa {n k : Nat} {F : CNF n}
    (href : HasNarrowWidthRefutation F k) :
    ∃ π : DAGResProof F,
      narrowWidth π ≤ k ∧
      π.width ≤ max k (cnfWidth F) ∧
      π.size ≤ F.length + 2 ^ k * binomLe n k + 1 ∧
      π.size ≤ F.length + (2 * (n + 1)) ^ k + 1 ∧
      ∃ σ : SAProof F,
        σ.denom = 1 ∧
        σ.degree ≤ max k (cnfWidth F) + 1 ∧
        σ.termCount ≤ (4 * n + 3) * π.size ∧
        σ.size ≤ 1 + (4 * n + 3) * π.size * (2 * π.size + 2 * n + maxRawClauseLen F + 3) := by
  let R := (allCanonClausesLe n k).length
  have hsat_true : widthSaturationAlg k F = true :=
    (widthSaturationAlg_iff_hasNarrowWidthRefutation k F).1.mpr href
  have hnil_sat : ([] : Clause n) ∈ saturateWidth k F := memBool_true_iff_bw.mp hsat_true
  obtain ⟨hinv, _, hcov⟩ := satDAGAt_spec k F R
  let steps := satDAGAt k F R
  have hnil_in : ([] : Clause n) ∈ steps.map DAGResStep.clause := hcov [] hnil_sat
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hnil_in
  let finSteps := steps ++ [.weaken idx []]
  have hval : dagStepsValid F [] finSteps = true := by
    rw [dagStepsValid_append_bw, Bool.and_eq_true, List.nil_append]
    refine ⟨hinv.valid, ?_⟩
    simp only [dagStepsValid, Bool.and_true, DAGResStep.isValid]
    rw [List.getElem?_eq_getElem hidx_lt, hidx_eq]
    rfl
  have hne : finSteps ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hlast : (finSteps.getLast hne).clause = [] := by
    dsimp only [finSteps]
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  let π : DAGResProof F :=
    { steps := finSteps
      valid := hval
      nonempty := hne
      last_nil := hlast }
  have hnw : narrowWidth π ≤ k := by
    rw [narrowWidth_le_iff_all_isNarrowStep]
    dsimp only [π, finSteps]
    rw [List.all_append, Bool.and_eq_true]
    exact ⟨hinv.narrow, by simp [isNarrowStep]⟩
  have hw : π.width ≤ max k (cnfWidth F) :=
    Nat.le_trans (width_le_max_narrowWidth_cnfWidth π)
      (Nat.max_le.mpr ⟨Nat.le_trans hnw (Nat.le_max_left _ _), Nat.le_max_right _ _⟩)
  have htail_len : (steps.drop F.length).length ≤ 2 ^ k * binomLe n k := by
    have h1 := nodup_length_le_of_subset
      ((steps.drop F.length).map DAGResStep.clause) (allCanonClausesLe n k)
      hinv.tail_nodup hinv.tail_canon
    rw [List.length_map] at h1
    exact Nat.le_trans h1 (allCanonClausesLe_length_le n k)
  have hsteps_len : steps.length ≤ F.length + 2 ^ k * binomLe n k := by
    have hsplit : steps.length = (steps.take F.length).length + (steps.drop F.length).length := by
      rw [← List.length_append, List.take_append_drop]
    have htake : (steps.take F.length).length = F.length := by
      rw [hinv.pref, List.length_map]
    omega
  have hsize1 : π.size ≤ F.length + 2 ^ k * binomLe n k + 1 := by
    dsimp only [DAGResProof.size, π, finSteps]
    rw [List.length_append, List.length_singleton]
    omega
  have hpow : 2 ^ k * binomLe n k ≤ (2 * (n + 1)) ^ k := by
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_left (2 ^ k) (binomLe_le_pow n k)
  have hsize2 : π.size ≤ F.length + (2 * (n + 1)) ^ k + 1 := by omega
  obtain ⟨hden, hdeg, htc, hsz⟩ := sa_simulates_dagRes_size_and_width π
  exact ⟨π, hnw, hw, hsize1, hsize2,
    dagResToSA π, hden, Nat.le_trans hdeg (Nat.add_le_add_right hw 1), htc, hsz⟩

/-! ## Section 2: `CSP(Γ)` Pebble-Game & Consistency Duality -/

/-- Relational `p`-consistency family on a `CSP(Γ)` instance `I` (unified with `RelKConsistency`). -/
abbrev CSPKConsistency {d n : Nat} {Γ : RelTemplate d} (I : CSPInstance Γ n) (p : Nat) : Type :=
  RelKConsistency (cspToRelHom I) p

/-- Every satisfiable `CSP(Γ)` instance admits a `CSPKConsistency I p` family for every `p`. -/
noncomputable def CSPKConsistency.ofCSPSat {d n : Nat} {Γ : RelTemplate d} {I : CSPInstance Γ n}
    (hsat : CSPSat I) (p : Nat) : CSPKConsistency I p :=
  let φ := Classical.choose hsat
  have hφ : I.eval φ = true := Classical.choose_spec hsat
  { mem := fun f => (relDom f).length ≤ p ∧ ∀ v a, f v = some a → φ v = a
    witness := fun _ => none
    witness_mem := by
      have hdom : relDom (fun (_ : Fin n) => (none : Option (Fin d))) = [] :=
        List.filter_eq_nil_iff.mpr fun _ _ => by simp
      exact ⟨by rw [hdom]; exact Nat.zero_le p, fun _ _ h => by cases h⟩
    card_le := fun h => h.1
    consistent := by
      rintro f ⟨_, hcompat⟩ t ht hall
      obtain ⟨con, hcon, ht_con⟩ := List.mem_flatMap.mp ht
      obtain ⟨τ, hτ_f, rfl⟩ := List.mem_map.mp ht_con
      have hτ_false : con.rel.holds τ = false := by
        have hb := (List.mem_filter.mp hτ_f).2
        cases hr : con.rel.holds τ with
        | false => rfl
        | true => rw [hr] at hb; cases hb
      have hcon_sat : con.rel.holds (fun i => φ (con.scope i)) = true :=
        (CSPInstance.eval_eq_true_iff I φ).mp hφ con hcon
      have hfun : (fun i => φ (con.scope i)) = τ := by
        funext i
        exact hcompat (con.scope i) (τ i)
          (hall (con.scope i, τ i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
      rw [hfun, hτ_false] at hcon_sat
      cases hcon_sat
    downward := by
      rintro f' f ⟨hlen, hcompat⟩ hsub
      have hdom_sub : ∀ v ∈ relDom f', v ∈ relDom f := by
        intro v hv
        dsimp only [relDom] at hv ⊢
        rw [List.mem_filter] at hv ⊢
        refine ⟨hv.1, ?_⟩
        cases hf' : f' v with
        | none => rw [hf'] at hv; cases hv.2
        | some a => rw [hsub v a hf']; rfl
      exact ⟨Nat.le_trans (nodup_length_le_of_subset _ _ ((List.nodup_finRange n).filter _) hdom_sub)
          hlen, fun v a h' => hcompat v a (hsub v a h')⟩
    forth := by
      rintro f v ⟨hlen, hcompat⟩ hlt
      refine ⟨φ v, ?_, fun u a hu => ?_⟩
      · have hdom_sub : ∀ u ∈ relDom (fun x => if x = v then some (φ v) else f x), u ∈ v :: relDom f := by
          intro u hu
          by_cases huv : u = v
          · subst huv; exact List.mem_cons_self
          · refine List.mem_cons_of_mem v ?_
            dsimp only [relDom] at hu ⊢
            rw [List.mem_filter] at hu ⊢
            simp only [huv, ↓reduceIte] at hu
            exact hu
        have hle : (relDom (fun x => if x = v then some (φ v) else f x)).length ≤
            (v :: relDom f).length :=
          nodup_length_le_of_subset _ (v :: relDom f)
            ((List.nodup_finRange n).filter _) hdom_sub
        rw [List.length_cons] at hle
        omega
      · by_cases huv : u = v
        · subst huv; simp only [↓reduceIte, Option.some.injEq] at hu; exact hu
        · simp only [huv, ↓reduceIte] at hu; exact hcompat u a hu }

/-- The empty partial assignment `fun _ => none` belongs to every `CSPKConsistency I p`. -/
theorem CSPKConsistency.empty_mem {d n p : Nat} {Γ : RelTemplate d} {I : CSPInstance Γ n}
    (H : CSPKConsistency I p) : H.mem (fun _ => none) :=
  H.downward H.witness_mem (fun _ _ h => by cases h)

/-- Helper: restrict partial assignment `f` to variable list `S`. -/
def relRestrict {n d : Nat} (f : Fin n → Option (Fin d)) (S : List (Fin n)) :
    Fin n → Option (Fin d) :=
  fun v => if memBool v S then f v else none

/-- `relRestrict f S` is a sub-assignment of `f`. -/
theorem relRestrict_sub {n d : Nat} (f : Fin n → Option (Fin d)) (S : List (Fin n)) :
    ∀ v a, relRestrict f S v = some a → f v = some a := by
  intro v a h
  dsimp only [relRestrict] at h
  split_ifs at h
  exact h

/-- `relRestrict f S v = f v` whenever `v ∈ S`. -/
theorem relRestrict_of_mem {n d : Nat} (f : Fin n → Option (Fin d)) {S : List (Fin n)} {v : Fin n}
    (hv : v ∈ S) : relRestrict f S v = f v := by
  dsimp only [relRestrict]
  rw [memBool_true_iff_bw.mpr hv]
  rfl

/-- `relRestrict f S v = none` whenever `v ∉ S`. -/
theorem relRestrict_of_not_mem {n d : Nat} (f : Fin n → Option (Fin d)) {S : List (Fin n)}
    {v : Fin n} (hv : v ∉ S) : relRestrict f S v = none := by
  dsimp only [relRestrict]
  rw [memBool_false_iff_bw.mpr hv]
  rfl

/-- Domain length of `relRestrict f S` is at most `S.length`. -/
theorem relDom_relRestrict_length_le {n d : Nat} (f : Fin n → Option (Fin d)) (S : List (Fin n)) :
    (relDom (relRestrict f S)).length ≤ S.length := by
  have hsub : ∀ v ∈ relDom (relRestrict f S), v ∈ S := by
    intro v hv
    dsimp only [relDom, relRestrict] at hv
    have hs := (List.mem_filter.mp hv).2
    cases hm : memBool v S with
    | false => rw [hm] at hs; cases hs
    | true => exact memBool_true_iff_bw.mp hm
  exact nodup_length_le_of_subset _ _ ((List.nodup_finRange n).filter _) hsub

/-- Helper: single-point update of a partial assignment. -/
def relSet {n d : Nat} (f : Fin n → Option (Fin d)) (v : Fin n) (a : Fin d) :
    Fin n → Option (Fin d) :=
  fun x => if x = v then some a else f x

/-- Domain length increases by at most `1` under `relSet`. -/
theorem relDom_relSet_length_le {n d : Nat} (f : Fin n → Option (Fin d)) (v : Fin n) (a : Fin d) :
    (relDom (relSet f v a)).length ≤ (relDom f).length + 1 := by
  have hsub : ∀ u ∈ relDom (relSet f v a), u ∈ v :: relDom f := by
    intro u hu
    by_cases huv : u = v
    · subst huv; exact List.mem_cons_self
    · refine List.mem_cons_of_mem v ?_
      dsimp only [relDom, relSet] at hu ⊢
      rw [List.mem_filter] at hu ⊢
      simp only [huv, ↓reduceIte] at hu
      exact hu
  have hle : (relDom (relSet f v a)).length ≤ (v :: relDom f).length :=
    nodup_length_le_of_subset _ (v :: relDom f)
      ((List.nodup_finRange n).filter _) hsub
  simpa only [List.length_cons] using hle

/-- Extend `f ∈ H` sequentially across a variable list `vs` while `(relDom f).length + vs.length ≤ p`. -/
theorem CSPKConsistency.extend_list {d n p : Nat} {Γ : RelTemplate d} {I : CSPInstance Γ n}
    (H : CSPKConsistency I p) :
    ∀ (vs : List (Fin n)) {f : Fin n → Option (Fin d)},
      H.mem f →
      (relDom f).length + vs.length ≤ p →
      ∃ g : Fin n → Option (Fin d),
        H.mem g ∧
        (∀ x a, f x = some a → g x = some a) ∧
        (∀ v ∈ vs, (g v).isSome = true)
  | [], f, hf, _ => ⟨f, hf, fun _ _ h => h, fun _ h => nomatch h⟩
  | v :: rest, f, hf, hbudget => by
      cases hfv : f v with
      | some a =>
          have hbudget' : (relDom f).length + rest.length ≤ p := by
            simp only [List.length_cons] at hbudget; omega
          obtain ⟨g, hg_mem, hg_ext, hg_rest⟩ := H.extend_list rest hf hbudget'
          refine ⟨g, hg_mem, hg_ext, fun u hu => ?_⟩
          rcases List.mem_cons.mp hu with rfl | hmem
          · rw [hg_ext u a hfv]; rfl
          · exact hg_rest u hmem
      | none =>
          have hstep : (relDom f).length + 1 ≤ p := by
            simp only [List.length_cons] at hbudget; omega
          obtain ⟨a, hf1⟩ := H.forth v hf hstep
          let f₁ := relSet f v a
          have hsub1 : ∀ x b, f x = some b → f₁ x = some b := by
            intro x b hx
            dsimp only [f₁, relSet]
            by_cases hxv : x = v
            · subst hxv; rw [hfv] at hx; cases hx
            · simp only [hxv, ↓reduceIte]; exact hx
          have hlen1 : (relDom f₁).length ≤ (relDom f).length + 1 := relDom_relSet_length_le f v a
          have hbudget1 : (relDom f₁).length + rest.length ≤ p := by
            simp only [List.length_cons] at hbudget; omega
          obtain ⟨g, hg_mem, hg_ext, hg_rest⟩ := H.extend_list rest hf1 hbudget1
          refine ⟨g, hg_mem, fun x b hx => hg_ext x b (hsub1 x b hx), fun u hu => ?_⟩
          rcases List.mem_cons.mp hu with rfl | hmem
          · rw [hg_ext u a (by simp [f₁, relSet])]; rfl
          · exact hg_rest u hmem

/-- Any `g ∈ H` defined on every variable of a constraint `c ∈ I.constraints` induces a satisfying
tuple of `c.rel`. -/
theorem CSPKConsistency.constraint_sat {d n p : Nat} {Γ : RelTemplate d} {I : CSPInstance Γ n}
    (H : CSPKConsistency I p) {g : Fin n → Option (Fin d)} (hg : H.mem g)
    {c : CSPConstraint Γ n} (hc : c ∈ I.constraints)
    (τ : Fin c.rel.arity → Fin d) (hτ : ∀ i : Fin c.rel.arity, g (c.scope i) = some (τ i)) :
    c.rel.holds τ = true := by
  cases hr : c.rel.holds τ with
  | true => rfl
  | false =>
      exfalso
      have hτ_f : τ ∈ (allFinTuples c.rel.arity d).filter (fun s => !c.rel.holds s) :=
        List.mem_filter.mpr ⟨mem_allFinTuples τ, by rw [hr]; rfl⟩
      let t := (List.finRange c.rel.arity).map fun i => (c.scope i, τ i)
      have ht_in : t ∈ (cspToRelHom I).forbiddenHomTuples :=
        List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨τ, hτ_f, rfl⟩⟩
      apply H.consistent hg t ht_in
      intro ab hab
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hab
      exact hτ i

/-- **Exact `CSP(Γ)` Pebble-Game & Consistency Duality (`csp_kConsistency_duality`):**
For every finite-domain instance `I : CSPInstance Γ n` (`0 < d`):
1. `Nonempty (CSPKConsistency I (k + 1)) → ¬ HasNarrowWidthRefutation (cspToCNF I) k`;
2. for `1 ≤ p`, `IsEmpty (CSPKConsistency I p)` implies `HasNarrowWidthRefutation (cspToCNF I) (p * d - 1)`,
   `SpoilerWinsPebbleGame (cspToCNF I) (p * d)`, and explicit polynomial-size constant-width
   `DAGResProof (cspToCNF I)` and constant-degree `SAProof (cspToCNF I)`. -/
theorem csp_kConsistency_duality {d n : Nat} {Γ : RelTemplate d}
    (hd : 0 < d) (I : CSPInstance Γ n) :
    (∀ k : Nat, Nonempty (CSPKConsistency I (k + 1)) →
      ¬ HasNarrowWidthRefutation (cspToCNF I) k) ∧
    (∀ p : Nat, 1 ≤ p → IsEmpty (CSPKConsistency I p) →
      let K := p * d - 1
      let W := max K (max d (max 2 Γ.maxArity))
      HasNarrowWidthRefutation (cspToCNF I) K ∧
      SpoilerWinsPebbleGame (cspToCNF I) (p * d) ∧
      (∃ π : DAGResProof (cspToCNF I),
        narrowWidth π ≤ K ∧ π.width ≤ W ∧
        π.size ≤ (cspToCNF I).length + 2 ^ K * binomLe (n * d) K + 1 ∧
        π.size ≤ (cspToCNF I).length + (2 * (n * d + 1)) ^ K + 1) ∧
      (∃ σ : SAProof (cspToCNF I),
        σ.denom = 1 ∧ σ.degree ≤ W + 1 ∧
        σ.termCount ≤ (4 * (n * d) + 3) *
          ((cspToCNF I).length + 2 ^ K * binomLe (n * d) K + 1))) := by
  obtain ⟨h1, h2⟩ := relPebble_to_narrowWidth_duality (cspToRelHom I) hd
  refine ⟨h1, fun p hp hempty => ?_⟩
  intro K W
  have href : HasNarrowWidthRefutation (cspToCNF I) K := by
    by_contra hno
    obtain ⟨R⟩ := h2 p hp hno
    exact hempty.false R
  have hK1 : K + 1 = p * d := by
    have hpos : 1 ≤ p * d := Nat.mul_pos hp hd
    dsimp only [K]; omega
  have hspoil : SpoilerWinsPebbleGame (cspToCNF I) (p * d) := by
    rw [← hK1]
    exact (atserias_dalmau_width_duality (cspToCNF I) K).1.mp href
  obtain ⟨π, hnw, hpw, hsz1, hsz2, σ, hden, hdeg, htc, _⟩ :=
    narrowWidth_implies_poly_dagRes_and_sa href
  have hcw := cspToCNF_width_le I
  have hW_ge : max K (cnfWidth (cspToCNF I)) ≤ W :=
    Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans hcw (Nat.le_max_right _ _)⟩
  refine ⟨href, hspoil,
    ⟨π, hnw, Nat.le_trans hpw hW_ge, hsz1, hsz2⟩,
    ⟨σ, hden, Nat.le_trans hdeg (Nat.add_le_add_right hW_ge 1),
      Nat.le_trans htc (Nat.mul_le_mul_left _ hsz1)⟩⟩

/-! ## Section 3: Baker–Pixley / Majority Bounded-Width Theorem -/

/-- Apply majority `maj` coordinatewise to three tuples `σ₁, σ₂, σ₃ : α → Fin d`. -/
def maj3Vec {α : Type} {d : Nat} (maj : (Fin 3 → Fin d) → Fin d)
    (σ₁ σ₂ σ₃ : α → Fin d) : α → Fin d :=
  fun i => maj fun j =>
    match j.val with
    | 0 => σ₁ i
    | 1 => σ₂ i
    | _ => σ₃ i

/-- Majority identity when two of three arguments match `x`. -/
theorem IsMajorityOp.of_two_eq {d : Nat} {maj : (Fin 3 → Fin d) → Fin d}
    (hmaj : IsMajorityOp maj) {a b c x : Fin d}
    (h : (a = x ∧ b = x) ∨ (a = x ∧ c = x) ∨ (b = x ∧ c = x)) :
    maj (fun j => match j.val with | 0 => a | 1 => b | _ => c) = x := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
  · have heq : (fun j : Fin 3 => match j.val with | 0 => a | 1 => b | _ => c) =
        (fun j : Fin 3 => if j.val = 2 then c else x) := by
      funext j; fin_cases j <;> simp [ha, hb]
    rw [heq]; exact (hmaj x c).2.2
  · have heq : (fun j : Fin 3 => match j.val with | 0 => a | 1 => b | _ => c) =
        (fun j : Fin 3 => if j.val = 1 then b else x) := by
      funext j; fin_cases j <;> simp [ha, hc]
    rw [heq]; exact (hmaj x b).2.1
  · have heq : (fun j : Fin 3 => match j.val with | 0 => a | 1 => b | _ => c) =
        (fun j : Fin 3 => if j.val = 0 then a else x) := by
      funext j; fin_cases j <;> simp [hb, hc]
    rw [heq]; exact (hmaj x a).1

/-- **Baker–Pixley Binary-Projection Theorem (`baker_pixley_of_majority`):**
If `maj` is a majority polymorphism preserving `R`, then any tuple `τ : Fin R.arity → Fin d`
whose every pair of coordinates `{i, j}` extends to a tuple in `R` itself belongs to `R`. -/
theorem baker_pixley_of_majority {d : Nat} {R : RelSymbol d}
    {maj : (Fin 3 → Fin d) → Fin d} (hmaj : IsMajorityOp maj) (hpres : PreservesRel R maj)
    (τ : Fin R.arity → Fin d)
    (hpair : ∀ i j : Fin R.arity, ∃ σ : Fin R.arity → Fin d,
      R.holds σ = true ∧ σ i = τ i ∧ σ j = τ j)
    (hnonempty : ∃ σ : Fin R.arity → Fin d, R.holds σ = true) :
    R.holds τ = true := by
  have hlen : ∀ (m : Nat) (S : List (Fin R.arity)), S.length ≤ m →
      ∃ σ : Fin R.arity → Fin d, R.holds σ = true ∧ ∀ i ∈ S, σ i = τ i := by
    intro m
    induction m with
    | zero =>
        intro S hS
        have hnil : S = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hS)
        subst hnil
        obtain ⟨σ, hσ⟩ := hnonempty
        exact ⟨σ, hσ, fun _ h => nomatch h⟩
    | succ m ih =>
        intro S hS
        match S with
        | [] =>
            obtain ⟨σ, hσ⟩ := hnonempty
            exact ⟨σ, hσ, fun _ h => nomatch h⟩
        | [i₀] =>
            obtain ⟨σ, hσ, hi₀, _⟩ := hpair i₀ i₀
            exact ⟨σ, hσ, fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact hi₀⟩
        | [i₀, i₁] =>
            obtain ⟨σ, hσ, hi₀, hi₁⟩ := hpair i₀ i₁
            refine ⟨σ, hσ, fun x hx => ?_⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> assumption
        | i₀ :: i₁ :: i₂ :: rest =>
            simp only [List.length_cons] at hS
            obtain ⟨σ₁, hσ₁, ha₁⟩ := ih (i₁ :: i₂ :: rest) (by simp only [List.length_cons]; omega)
            obtain ⟨σ₂, hσ₂, ha₂⟩ := ih (i₀ :: i₂ :: rest) (by simp only [List.length_cons]; omega)
            obtain ⟨σ₃, hσ₃, ha₃⟩ := ih (i₀ :: i₁ :: rest) (by simp only [List.length_cons]; omega)
            let M : Fin 3 → Fin R.arity → Fin d := fun j =>
              match j.val with
              | 0 => σ₁
              | 1 => σ₂
              | _ => σ₃
            have hM : ∀ j : Fin 3, R.holds (M j) = true := fun j => by
              fin_cases j <;> assumption
            have hmajM : (fun i => maj fun j => M j i) = maj3Vec maj σ₁ σ₂ σ₃ := by
              funext i; dsimp only [maj3Vec, M]; congr 1; funext j; fin_cases j <;> rfl
            refine ⟨maj3Vec maj σ₁ σ₂ σ₃, hmajM ▸ hpres M hM, fun x hx => ?_⟩
            dsimp only [maj3Vec]
            simp only [List.mem_cons] at hx
            rcases hx with rfl | rfl | rfl | hrest
            · exact IsMajorityOp.of_two_eq hmaj (Or.inr (Or.inr
                ⟨ha₂ x List.mem_cons_self, ha₃ x List.mem_cons_self⟩))
            · exact IsMajorityOp.of_two_eq hmaj (Or.inr (Or.inl
                ⟨ha₁ x List.mem_cons_self, ha₃ x (List.mem_cons_of_mem _ List.mem_cons_self)⟩))
            · exact IsMajorityOp.of_two_eq hmaj (Or.inl
                ⟨ha₁ x (List.mem_cons_of_mem _ List.mem_cons_self),
                 ha₂ x (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
            · exact IsMajorityOp.of_two_eq hmaj (Or.inl
                ⟨ha₁ x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest)),
                 ha₂ x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest))⟩)
  obtain ⟨σ, hσ, hall⟩ := hlen R.arity (List.finRange R.arity) (by rw [List.length_finRange])
  have heq : σ = τ := funext fun i => hall i (List.mem_finRange i)
  rwa [heq] at hσ

/-- Coordinatewise majority on three partial assignments. -/
def maj3Opt {n d : Nat} (maj : (Fin 3 → Fin d) → Fin d)
    (f₁ f₂ f₃ : Fin n → Option (Fin d)) : Fin n → Option (Fin d) :=
  fun v =>
    match f₁ v, f₂ v, f₃ v with
    | some a₁, some a₂, some a₃ =>
        some (maj fun j => match j.val with | 0 => a₁ | 1 => a₂ | _ => a₃)
    | _, _, _ => none

/-- Majority-closed hull of a `CSPKConsistency I p` family on same-domain partial assignments. -/
inductive MajClosed {n d : Nat} (maj : (Fin 3 → Fin d) → Fin d)
    (base : (Fin n → Option (Fin d)) → Prop) : (Fin n → Option (Fin d)) → Prop
  | of_base {f} : base f → MajClosed maj base f
  | of_maj {f₁ f₂ f₃} :
      MajClosed maj base f₁ → MajClosed maj base f₂ → MajClosed maj base f₃ →
      (∀ v, (f₁ v).isSome = (f₂ v).isSome) →
      (∀ v, (f₁ v).isSome = (f₃ v).isSome) →
      MajClosed maj base (maj3Opt maj f₁ f₂ f₃)

private theorem relDom_maj3Opt {n d : Nat} (maj : (Fin 3 → Fin d) → Fin d)
    {f₁ f₂ f₃ : Fin n → Option (Fin d)}
    (h12 : ∀ v, (f₁ v).isSome = (f₂ v).isSome)
    (h13 : ∀ v, (f₁ v).isSome = (f₃ v).isSome) :
    relDom (maj3Opt maj f₁ f₂ f₃) = relDom f₁ := by
  dsimp only [relDom]
  congr 1; funext v
  have h2 := h12 v; have h3 := h13 v
  dsimp only [maj3Opt]
  cases hf1 : f₁ v <;> cases hf2 : f₂ v <;> cases hf3 : f₃ v <;>
    simp_all

private theorem majClosed_card_le {d n p : Nat} {Γ : RelTemplate d} {I : CSPInstance Γ n}
    {maj : (Fin 3 → Fin d) → Fin d} (H : CSPKConsistency I p) :
    ∀ {f}, MajClosed maj H.mem f → (relDom f).length ≤ p := by
  intro f hf
  induction hf with
  | of_base hb => exact H.card_le hb
  | of_maj _ _ _ h12 h13 ih1 _ _ =>
      rw [relDom_maj3Opt maj h12 h13]
      exact ih1

private theorem majClosed_consistent {d n p : Nat} {Γ : RelTemplate d} {I : CSPInstance Γ n}
    {maj : (Fin 3 → Fin d) → Fin d} (hpoly : IsPolymorphism Γ maj) (H : CSPKConsistency I p) :
    ∀ {f}, MajClosed maj H.mem f → RelLocallyConsistent (cspToRelHom I) f := by
  intro f hf
  induction hf with
  | of_base hb => exact H.consistent hb
  | @of_maj f₁ f₂ f₃ _ _ _ h12 h13 ih1 ih2 ih3 =>
      intro t ht hall
      obtain ⟨con, hcon, ht_con⟩ := List.mem_flatMap.mp ht
      obtain ⟨τ, hτ_f, rfl⟩ := List.mem_map.mp ht_con
      have hτ_false : con.rel.holds τ = false := by
        have hb := (List.mem_filter.mp hτ_f).2
        cases hr : con.rel.holds τ with
        | false => rfl
        | true => rw [hr] at hb; cases hb
      have hex_coord : ∀ i : Fin con.rel.arity,
          ∃ a₁ a₂ a₃ : Fin d,
            f₁ (con.scope i) = some a₁ ∧
            f₂ (con.scope i) = some a₂ ∧
            f₃ (con.scope i) = some a₃ ∧
            maj (fun j => match j.val with | 0 => a₁ | 1 => a₂ | _ => a₃) = τ i := by
        intro i
        have hmi := hall (con.scope i, τ i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
        dsimp only [maj3Opt] at hmi
        cases hf1 : f₁ (con.scope i) with
        | none => rw [hf1] at hmi; cases hmi
        | some a₁ =>
            cases hf2 : f₂ (con.scope i) with
            | none => rw [hf1, hf2] at hmi; cases hmi
            | some a₂ =>
                cases hf3 : f₃ (con.scope i) with
                | none => rw [hf1, hf2, hf3] at hmi; cases hmi
                | some a₃ =>
                    rw [hf1, hf2, hf3] at hmi
                    exact ⟨a₁, a₂, a₃, rfl, rfl, rfl, Option.some.inj hmi⟩
      choose τ₁ τ₂ τ₃ hτ₁ hτ₂ hτ₃ hmaj_eq using hex_coord
      have hsat_j : ∀ (g : Fin n → Option (Fin d)) (σ : Fin con.rel.arity → Fin d),
          RelLocallyConsistent (cspToRelHom I) g →
          (∀ i, g (con.scope i) = some (σ i)) →
          con.rel.holds σ = true := by
        intro g σ hlc hg
        cases hr : con.rel.holds σ with
        | true => rfl
        | false =>
            exfalso
            have hσ_f : σ ∈ (allFinTuples con.rel.arity d).filter (fun s => !con.rel.holds s) :=
              List.mem_filter.mpr ⟨mem_allFinTuples σ, by rw [hr]; rfl⟩
            let ts := (List.finRange con.rel.arity).map fun i => (con.scope i, σ i)
            have hts : ts ∈ (cspToRelHom I).forbiddenHomTuples :=
              List.mem_flatMap.mpr ⟨con, hcon, List.mem_map.mpr ⟨σ, hσ_f, rfl⟩⟩
            apply hlc ts hts
            intro ab hab
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hab
            exact hg i
      have hs1 := hsat_j f₁ τ₁ ih1 hτ₁
      have hs2 := hsat_j f₂ τ₂ ih2 hτ₂
      have hs3 := hsat_j f₃ τ₃ ih3 hτ₃
      let M : Fin 3 → Fin con.rel.arity → Fin d := fun j =>
        match j.val with | 0 => τ₁ | 1 => τ₂ | _ => τ₃
      have hM : ∀ j : Fin 3, con.rel.holds (M j) = true := fun j => by
        fin_cases j <;> assumption
      have hpres := hpoly con.rel con.rel_mem M hM
      have hfun : (fun i => maj (fun j => M j i)) = τ := by
        funext i
        rw [← hmaj_eq i]
        congr 1; funext j; fin_cases j <;> rfl
      rw [hfun, hτ_false] at hpres
      cases hpres

private theorem majClosed_downward {d n p : Nat} {Γ : RelTemplate d} {I : CSPInstance Γ n}
    {maj : (Fin 3 → Fin d) → Fin d} (H : CSPKConsistency I p) :
    ∀ {f}, MajClosed maj H.mem f →
      ∀ {f'}, (∀ v a, f' v = some a → f v = some a) → MajClosed maj H.mem f' := by
  intro f hf
  induction hf with
  | of_base hb =>
      intro f' hsub
      exact .of_base (H.downward hb hsub)
  | @of_maj f₁ f₂ f₃ _ _ _ h12 h13 ih1 ih2 ih3 =>
      intro f' hsub
      let g₁ : Fin n → Option (Fin d) := fun v => if (f' v).isSome then f₁ v else none
      let g₂ : Fin n → Option (Fin d) := fun v => if (f' v).isSome then f₂ v else none
      let g₃ : Fin n → Option (Fin d) := fun v => if (f' v).isSome then f₃ v else none
      have hg1 : MajClosed maj H.mem g₁ := ih1 fun v a h => by
        dsimp only [g₁] at h; split_ifs at h; exact h
      have hg2 : MajClosed maj H.mem g₂ := ih2 fun v a h => by
        dsimp only [g₂] at h; split_ifs at h; exact h
      have hg3 : MajClosed maj H.mem g₃ := ih3 fun v a h => by
        dsimp only [g₃] at h; split_ifs at h; exact h
      have hg12 : ∀ v, (g₁ v).isSome = (g₂ v).isSome := fun v => by
        dsimp only [g₁, g₂]; split_ifs; exact h12 v; rfl
      have hg13 : ∀ v, (g₁ v).isSome = (g₃ v).isSome := fun v => by
        dsimp only [g₁, g₃]; split_ifs; exact h13 v; rfl
      have heq : f' = maj3Opt maj g₁ g₂ g₃ := by
        funext v
        cases hfv : f' v with
        | none =>
            dsimp only [maj3Opt, g₁, g₂, g₃]
            simp [hfv]
        | some a =>
            have hmaj := hsub v a hfv
            dsimp only [maj3Opt, g₁, g₂, g₃] at hmaj ⊢
            simp only [hfv, Option.isSome_some, ↓reduceIte]
            exact hmaj.symm
      rw [heq]
      exact .of_maj hg1 hg2 hg3 hg12 hg13

private theorem majClosed_forth {d n p : Nat} {Γ : RelTemplate d} {I : CSPInstance Γ n}
    {maj : (Fin 3 → Fin d) → Fin d} (H : CSPKConsistency I p) :
    ∀ {f}, MajClosed maj H.mem f →
      ∀ (v : Fin n), (relDom f).length + 1 ≤ p →
        ∃ b : Fin d, MajClosed maj H.mem (fun x => if x = v then some b else f x) := by
  intro f hf
  induction hf with
  | of_base hb =>
      intro v hcard
      obtain ⟨b, hb'⟩ := H.forth v hb hcard
      exact ⟨b, .of_base hb'⟩
  | @of_maj f₁ f₂ f₃ _ _ _ h12 h13 ih1 ih2 ih3 =>
      intro v hcard
      rw [relDom_maj3Opt maj h12 h13] at hcard
      have hdom12 : relDom f₁ = relDom f₂ := by
        dsimp only [relDom]; congr 1; funext u; exact h12 u
      have hdom13 : relDom f₁ = relDom f₃ := by
        dsimp only [relDom]; congr 1; funext u; exact h13 u
      obtain ⟨b₁, hb₁⟩ := ih1 v hcard
      obtain ⟨b₂, hb₂⟩ := ih2 v (by rw [← hdom12]; exact hcard)
      obtain ⟨b₃, hb₃⟩ := ih3 v (by rw [← hdom13]; exact hcard)
      let b := maj fun j => match j.val with | 0 => b₁ | 1 => b₂ | _ => b₃
      refine ⟨b, ?_⟩
      have h12' : ∀ u, (if u = v then some b₁ else f₁ u).isSome =
          (if u = v then some b₂ else f₂ u).isSome := fun u => by
        by_cases huv : u = v <;> simp [huv, h12 u]
      have h13' : ∀ u, (if u = v then some b₁ else f₁ u).isSome =
          (if u = v then some b₃ else f₃ u).isSome := fun u => by
        by_cases huv : u = v <;> simp [huv, h13 u]
      have heq : (fun x => if x = v then some b else maj3Opt maj f₁ f₂ f₃ x) =
          maj3Opt maj (fun x => if x = v then some b₁ else f₁ x)
                      (fun x => if x = v then some b₂ else f₂ x)
                      (fun x => if x = v then some b₃ else f₃ x) := by
        funext x
        dsimp only [maj3Opt, b]
        by_cases hxv : x = v <;> simp [hxv]
      rw [heq]
      exact .of_maj hb₁ hb₂ hb₃ h12' h13'

/-- Close any `CSPKConsistency I p` family under a majority polymorphism `maj` of `Γ`. -/
def MajClosed.toCSPKConsistency {d n p : Nat} {Γ : RelTemplate d} {I : CSPInstance Γ n}
    {maj : (Fin 3 → Fin d) → Fin d} (hpoly : IsPolymorphism Γ maj)
    (H : CSPKConsistency I p) : CSPKConsistency I p where
  mem := MajClosed maj H.mem
  witness := H.witness
  witness_mem := .of_base H.witness_mem
  card_le := majClosed_card_le H
  consistent := majClosed_consistent hpoly H
  downward hf hsub := majClosed_downward H hf hsub
  forth v hf hlt := majClosed_forth H hf v hlt

private theorem majority_combine_pair {d n p : Nat} {Γ : RelTemplate d} {I : CSPInstance Γ n}
    {maj : (Fin 3 → Fin d) → Fin d} (hmaj : IsMajorityOp maj)
    (hpoly : IsPolymorphism Γ maj) (H : CSPKConsistency I p) (hp3 : 3 ≤ p)
    {u v₀ : Fin n} (hne : u ≠ v₀) {a_u b₁ b₂ b₃ : Fin d}
    (hc1 : (∃ f, MajClosed maj H.mem f ∧ f u = some a_u ∧ f v₀ = some b₁) ∧
           (∃ f, MajClosed maj H.mem f ∧ f u = some a_u ∧ f v₀ = some b₂) ∧
           (∃ f, MajClosed maj H.mem f ∧ f v₀ = some b₃) ∨
           (∃ f, MajClosed maj H.mem f ∧ f u = some a_u ∧ f v₀ = some b₁) ∧
           (∃ f, MajClosed maj H.mem f ∧ f v₀ = some b₂) ∧
           (∃ f, MajClosed maj H.mem f ∧ f u = some a_u ∧ f v₀ = some b₃) ∨
           (∃ f, MajClosed maj H.mem f ∧ f v₀ = some b₁) ∧
           (∃ f, MajClosed maj H.mem f ∧ f u = some a_u ∧ f v₀ = some b₂) ∧
           (∃ f, MajClosed maj H.mem f ∧ f u = some a_u ∧ f v₀ = some b₃)) :
    ∃ f, MajClosed maj H.mem f ∧
      f u = some a_u ∧
      f v₀ = some (maj fun j => match j.val with | 0 => b₁ | 1 => b₂ | _ => b₃) := by
  let H' := MajClosed.toCSPKConsistency hpoly H
  have hmk : ∀ (bx : Fin d), (∃ f, H'.mem f ∧ f v₀ = some bx) →
      ∃ g, H'.mem g ∧ (∃ ax, g u = some ax) ∧ g v₀ = some bx := by
    rintro bx ⟨f, hf, hfv⟩
    let f₀ := relRestrict f [v₀]
    have hf₀ : H'.mem f₀ := H'.downward hf (relRestrict_sub f [v₀])
    have hcard : (relDom f₀).length + 1 ≤ p := by
      have h1 : (relDom f₀).length ≤ [v₀].length := relDom_relRestrict_length_le f [v₀]
      simp only [List.length_singleton] at h1; omega
    obtain ⟨ax, hg⟩ := H'.forth u hf₀ hcard
    refine ⟨fun x => if x = u then some ax else f₀ x, hg, ⟨ax, by simp⟩, ?_⟩
    simp only [hne.symm, ↓reduceIte]
    dsimp only [f₀]
    rw [relRestrict_of_mem f List.mem_cons_self]
    exact hfv
  have hmerge : ∀ {a₁ a₂ a₃ : Fin d}
      (h2eq : (a₁ = a_u ∧ a₂ = a_u) ∨ (a₁ = a_u ∧ a₃ = a_u) ∨ (a₂ = a_u ∧ a₃ = a_u))
      (g₁ g₂ g₃ : Fin n → Option (Fin d)),
      H'.mem g₁ → g₁ u = some a₁ → g₁ v₀ = some b₁ →
      H'.mem g₂ → g₂ u = some a₂ → g₂ v₀ = some b₂ →
      H'.mem g₃ → g₃ u = some a₃ → g₃ v₀ = some b₃ →
      ∃ f, MajClosed maj H.mem f ∧
        f u = some a_u ∧
        f v₀ = some (maj fun j => match j.val with | 0 => b₁ | 1 => b₂ | _ => b₃) := by
    intro a₁ a₂ a₃ h2eq g₁ g₂ g₃ hg₁ hu₁ hv₁ hg₂ hu₂ hv₂ hg₃ hu₃ hv₃
    let r₁ := relRestrict g₁ [u, v₀]
    let r₂ := relRestrict g₂ [u, v₀]
    let r₃ := relRestrict g₃ [u, v₀]
    have hr₁ : MajClosed maj H.mem r₁ := H'.downward hg₁ (relRestrict_sub g₁ [u, v₀])
    have hr₂ : MajClosed maj H.mem r₂ := H'.downward hg₂ (relRestrict_sub g₂ [u, v₀])
    have hr₃ : MajClosed maj H.mem r₃ := H'.downward hg₃ (relRestrict_sub g₃ [u, v₀])
    have hdom12 : ∀ x, (r₁ x).isSome = (r₂ x).isSome := fun x => by
      by_cases hxu : x = u
      · subst hxu
        simp [r₁, r₂, relRestrict_of_mem _ List.mem_cons_self, hu₁, hu₂]
      · by_cases hxv : x = v₀
        · subst hxv
          simp [r₁, r₂, relRestrict_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hv₁, hv₂]
        · have hnin : x ∉ [u, v₀] := by simp [hxu, hxv]
          simp [r₁, r₂, relRestrict_of_not_mem _ hnin]
    have hdom13 : ∀ x, (r₁ x).isSome = (r₃ x).isSome := fun x => by
      by_cases hxu : x = u
      · subst hxu
        simp [r₁, r₃, relRestrict_of_mem _ List.mem_cons_self, hu₁, hu₃]
      · by_cases hxv : x = v₀
        · subst hxv
          simp [r₁, r₃, relRestrict_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hv₁, hv₃]
        · have hnin : x ∉ [u, v₀] := by simp [hxu, hxv]
          simp [r₁, r₃, relRestrict_of_not_mem _ hnin]
    refine ⟨maj3Opt maj r₁ r₂ r₃, .of_maj hr₁ hr₂ hr₃ hdom12 hdom13, ?_, ?_⟩
    · dsimp only [maj3Opt, r₁, r₂, r₃]
      rw [relRestrict_of_mem _ List.mem_cons_self, relRestrict_of_mem _ List.mem_cons_self,
        relRestrict_of_mem _ List.mem_cons_self, hu₁, hu₂, hu₃]
      exact congrArg some (IsMajorityOp.of_two_eq hmaj h2eq)
    · dsimp only [maj3Opt, r₁, r₂, r₃]
      rw [relRestrict_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
        relRestrict_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
        relRestrict_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), hv₁, hv₂, hv₃]
  rcases hc1 with ⟨⟨g₁, hg₁, hu₁, hv₁⟩, ⟨g₂, hg₂, hu₂, hv₂⟩, h3⟩ |
                  ⟨⟨g₁, hg₁, hu₁, hv₁⟩, h2, ⟨g₃, hg₃, hu₃, hv₃⟩⟩ |
                  ⟨h1, ⟨g₂, hg₂, hu₂, hv₂⟩, ⟨g₃, hg₃, hu₃, hv₃⟩⟩
  · obtain ⟨g₃, hg₃, ⟨a₃, hu₃⟩, hv₃⟩ := hmk b₃ h3
    exact hmerge (Or.inl ⟨rfl, rfl⟩) g₁ g₂ g₃ hg₁ hu₁ hv₁ hg₂ hu₂ hv₂ hg₃ hu₃ hv₃
  · obtain ⟨g₂, hg₂, ⟨a₂, hu₂⟩, hv₂⟩ := hmk b₂ h2
    exact hmerge (Or.inr (Or.inl ⟨rfl, rfl⟩)) g₁ g₂ g₃ hg₁ hu₁ hv₁ hg₂ hu₂ hv₂ hg₃ hu₃ hv₃
  · obtain ⟨g₁, hg₁, ⟨a₁, hu₁⟩, hv₁⟩ := hmk b₁ h1
    exact hmerge (Or.inr (Or.inr ⟨rfl, rfl⟩)) g₁ g₂ g₃ hg₁ hu₁ hv₁ hg₂ hu₂ hv₂ hg₃ hu₃ hv₃

private theorem majority_extend_to_var {d n p : Nat} {Γ : RelTemplate d} {I : CSPInstance Γ n}
    {maj : (Fin 3 → Fin d) → Fin d} (hmaj : IsMajorityOp maj)
    (hpoly : IsPolymorphism Γ maj) (H : CSPKConsistency I p) (hp3 : 3 ≤ p)
    (v₀ : Fin n) (φ : Fin n → Fin d) :
    ∀ (m : Nat) (U : List (Fin n)),
      U.length ≤ m →
      v₀ ∉ U →
      (∀ u₁ ∈ U, ∀ u₂ ∈ U, ∃ f, MajClosed maj H.mem f ∧ f u₁ = some (φ u₁) ∧ f u₂ = some (φ u₂)) →
      ∃ b : Fin d,
        (∃ f, MajClosed maj H.mem f ∧ f v₀ = some b) ∧
        ∀ u ∈ U, ∃ f, MajClosed maj H.mem f ∧ f u = some (φ u) ∧ f v₀ = some b := by
  let H' := MajClosed.toCSPKConsistency hpoly H
  intro m
  induction m with
  | zero =>
      intro U hU _ _
      have hnil : U = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hU)
      subst hnil
      have hdom0 : (relDom (fun (_ : Fin n) => (none : Option (Fin d)))).length = 0 := by
        dsimp only [relDom]
        rw [List.filter_eq_nil_iff.mpr fun _ _ => by simp]
        rfl
      obtain ⟨b, hb⟩ := H'.forth v₀ H'.empty_mem (by rw [hdom0]; omega)
      exact ⟨b, ⟨_, hb, by simp⟩, fun _ h => nomatch h⟩
  | succ m ih =>
      intro U hU hv₀ hpair
      match U with
      | [] =>
          have hdom0 : (relDom (fun (_ : Fin n) => (none : Option (Fin d)))).length = 0 := by
            dsimp only [relDom]
            rw [List.filter_eq_nil_iff.mpr fun _ _ => by simp]
            rfl
          obtain ⟨b, hb⟩ := H'.forth v₀ H'.empty_mem (by rw [hdom0]; omega)
          exact ⟨b, ⟨_, hb, by simp⟩, fun _ h => nomatch h⟩
      | [u₀] =>
          obtain ⟨f, hf, hu₀, _⟩ := hpair u₀ List.mem_cons_self u₀ List.mem_cons_self
          have hne : u₀ ≠ v₀ := fun h => hv₀ (h ▸ List.mem_cons_self)
          let f₀ := relRestrict f [u₀]
          have hf₀ : H'.mem f₀ := H'.downward hf (relRestrict_sub f [u₀])
          have hcard : (relDom f₀).length + 1 ≤ p := by
            have h1 : (relDom f₀).length ≤ [u₀].length := relDom_relRestrict_length_le f [u₀]
            simp only [List.length_singleton] at h1; omega
          obtain ⟨b, hb⟩ := H'.forth v₀ hf₀ hcard
          refine ⟨b, ⟨_, hb, by simp⟩, fun x hx => ?_⟩
          obtain rfl := List.mem_singleton.mp hx
          refine ⟨_, hb, ?_, by simp⟩
          simp only [hne, ↓reduceIte]
          dsimp only [f₀]
          rw [relRestrict_of_mem f List.mem_cons_self]
          exact hu₀
      | [u₀, u₁] =>
          obtain ⟨f, hf, hu₀, hu₁⟩ :=
            hpair u₀ List.mem_cons_self u₁ (List.mem_cons_of_mem _ List.mem_cons_self)
          have hne0 : u₀ ≠ v₀ := fun h => hv₀ (h ▸ List.mem_cons_self)
          have hne1 : u₁ ≠ v₀ := fun h => hv₀ (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          let f₀ := relRestrict f [u₀, u₁]
          have hf₀ : H'.mem f₀ := H'.downward hf (relRestrict_sub f [u₀, u₁])
          have hcard : (relDom f₀).length + 1 ≤ p := by
            have h1 : (relDom f₀).length ≤ [u₀, u₁].length :=
              relDom_relRestrict_length_le f [u₀, u₁]
            simp only [List.length_cons, List.length_nil] at h1; omega
          obtain ⟨b, hb⟩ := H'.forth v₀ hf₀ hcard
          refine ⟨b, ⟨_, hb, by simp⟩, fun x hx => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · refine ⟨_, hb, ?_, by simp⟩
            simp only [hne0, ↓reduceIte]
            dsimp only [f₀]
            rw [relRestrict_of_mem f List.mem_cons_self]
            exact hu₀
          · refine ⟨_, hb, ?_, by simp⟩
            simp only [hne1, ↓reduceIte]
            dsimp only [f₀]
            rw [relRestrict_of_mem f (List.mem_cons_of_mem _ List.mem_cons_self)]
            exact hu₁
      | u₀ :: u₁ :: u₂ :: rest =>
          simp only [List.length_cons] at hU
          have hnin1 : v₀ ∉ u₁ :: u₂ :: rest := fun h => hv₀ (List.mem_cons_of_mem u₀ h)
          have hnin2 : v₀ ∉ u₀ :: u₂ :: rest := fun h => hv₀ (by
            rcases List.mem_cons.mp h with rfl | hr
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem u₀ (List.mem_cons_of_mem u₁ hr))
          have hnin3 : v₀ ∉ u₀ :: u₁ :: rest := fun h => hv₀ (by
            rcases List.mem_cons.mp h with rfl | hr
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp hr with rfl | hr2
              · exact List.mem_cons_of_mem u₀ List.mem_cons_self
              · exact List.mem_cons_of_mem u₀ (List.mem_cons_of_mem u₁ (List.mem_cons_of_mem u₂ hr2)))
          have hp1 : ∀ x ∈ u₁ :: u₂ :: rest, ∀ y ∈ u₁ :: u₂ :: rest,
              ∃ f, MajClosed maj H.mem f ∧ f x = some (φ x) ∧ f y = some (φ y) :=
            fun x hx y hy => hpair x (List.mem_cons_of_mem u₀ hx) y (List.mem_cons_of_mem u₀ hy)
          have hp2 : ∀ x ∈ u₀ :: u₂ :: rest, ∀ y ∈ u₀ :: u₂ :: rest,
              ∃ f, MajClosed maj H.mem f ∧ f x = some (φ x) ∧ f y = some (φ y) :=
            fun x hx y hy => hpair x (by
              rcases List.mem_cons.mp hx with rfl | hr
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem u₀ (List.mem_cons_of_mem u₁ hr))
              y (by
              rcases List.mem_cons.mp hy with rfl | hr
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem u₀ (List.mem_cons_of_mem u₁ hr))
          have hp3' : ∀ x ∈ u₀ :: u₁ :: rest, ∀ y ∈ u₀ :: u₁ :: rest,
              ∃ f, MajClosed maj H.mem f ∧ f x = some (φ x) ∧ f y = some (φ y) :=
            fun x hx y hy => hpair x (by
              rcases List.mem_cons.mp hx with rfl | hr
              · exact List.mem_cons_self
              · rcases List.mem_cons.mp hr with rfl | hr2
                · exact List.mem_cons_of_mem u₀ List.mem_cons_self
                · exact List.mem_cons_of_mem u₀ (List.mem_cons_of_mem u₁ (List.mem_cons_of_mem u₂ hr2)))
              y (by
              rcases List.mem_cons.mp hy with rfl | hr
              · exact List.mem_cons_self
              · rcases List.mem_cons.mp hr with rfl | hr2
                · exact List.mem_cons_of_mem u₀ List.mem_cons_self
                · exact List.mem_cons_of_mem u₀ (List.mem_cons_of_mem u₁ (List.mem_cons_of_mem u₂ hr2)))
          obtain ⟨b₁, hb₁_v, hb₁⟩ := ih (u₁ :: u₂ :: rest) (by simp only [List.length_cons]; omega) hnin1 hp1
          obtain ⟨b₂, hb₂_v, hb₂⟩ := ih (u₀ :: u₂ :: rest) (by simp only [List.length_cons]; omega) hnin2 hp2
          obtain ⟨b₃, hb₃_v, hb₃⟩ := ih (u₀ :: u₁ :: rest) (by simp only [List.length_cons]; omega) hnin3 hp3'
          let b := maj fun j => match j.val with | 0 => b₁ | 1 => b₂ | _ => b₃
          have hall : ∀ x ∈ u₀ :: u₁ :: u₂ :: rest,
              ∃ f, MajClosed maj H.mem f ∧ f x = some (φ x) ∧ f v₀ = some b := by
            intro x hx
            have hne : x ≠ v₀ := fun h => hv₀ (h ▸ hx)
            simp only [List.mem_cons] at hx
            rcases hx with rfl | rfl | rfl | hrest
            · exact majority_combine_pair hmaj hpoly H hp3 hne
                (Or.inr (Or.inr ⟨hb₁_v, hb₂ x List.mem_cons_self, hb₃ x List.mem_cons_self⟩))
            · exact majority_combine_pair hmaj hpoly H hp3 hne
                (Or.inr (Or.inl ⟨hb₁ x List.mem_cons_self, hb₂_v,
                  hb₃ x (List.mem_cons_of_mem _ List.mem_cons_self)⟩))
            · exact majority_combine_pair hmaj hpoly H hp3 hne
                (Or.inl ⟨hb₁ x (List.mem_cons_of_mem _ List.mem_cons_self),
                  hb₂ x (List.mem_cons_of_mem _ List.mem_cons_self), hb₃_v⟩)
            · exact majority_combine_pair hmaj hpoly H hp3 hne
                (Or.inl ⟨hb₁ x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest)),
                  hb₂ x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest)), hb₃_v⟩)
          obtain ⟨f_ex, hf_ex, _, hfv_ex⟩ := hall u₀ List.mem_cons_self
          exact ⟨b, ⟨f_ex, hf_ex, hfv_ex⟩, hall⟩

/-- **Baker–Pixley / Majority Bounded-Width Theorem (`majority_polymorphism_implies_3_consistency_decides_csp`):**
If `Γ` admits a majority polymorphism (`HasMajority Γ`, `0 < d`), then for every `I : CSPInstance Γ n`
and every `p` with `3 ≤ p` and `Γ.maxArity ≤ p` (in particular `p = 3` whenever `Γ.maxArity ≤ 3`),
`Nonempty (CSPKConsistency I p) ↔ CSPSat I`. -/
theorem majority_polymorphism_implies_3_consistency_decides_csp {d n p : Nat} {Γ : RelTemplate d}
    (hd : 0 < d) (hmaj_ex : HasMajority Γ) (hp3 : 3 ≤ p) (har : Γ.maxArity ≤ p)
    (I : CSPInstance Γ n) :
    Nonempty (CSPKConsistency I p) ↔ CSPSat I := by
  constructor
  · rintro ⟨H⟩
    obtain ⟨maj, hmaj, hpoly⟩ := hmaj_ex
    let H' := MajClosed.toCSPKConsistency hpoly H
    -- Construct a global pairwise-consistent assignment `φ` by induction on `k ≤ n`
    have hpref : ∀ k : Nat, k ≤ n →
        ∃ φ : Fin n → Fin d,
          ∀ u v : Fin n, u.val < k → v.val < k →
            ∃ f, MajClosed maj H.mem f ∧ f u = some (φ u) ∧ f v = some (φ v) := by
      intro k
      induction k with
      | zero =>
          intro _
          exact ⟨fun _ => ⟨0, hd⟩, fun _ _ hu _ => by omega⟩
      | succ k ih =>
          intro hk
          obtain ⟨φ₀, hφ₀⟩ := ih (Nat.le_of_succ_le hk)
          let v₀ : Fin n := ⟨k, hk⟩
          let U : List (Fin n) := (List.finRange n).filter fun u => decide (u.val < k)
          have hv₀_nin : v₀ ∉ U := by
            intro hin
            have hlt := of_decide_eq_true (List.mem_filter.mp hin).2
            dsimp only [v₀] at hlt; omega
          have hU_pair : ∀ u₁ ∈ U, ∀ u₂ ∈ U,
              ∃ f, MajClosed maj H.mem f ∧ f u₁ = some (φ₀ u₁) ∧ f u₂ = some (φ₀ u₂) := by
            intro u₁ hu₁ u₂ hu₂
            exact hφ₀ u₁ u₂
              (of_decide_eq_true (List.mem_filter.mp hu₁).2)
              (of_decide_eq_true (List.mem_filter.mp hu₂).2)
          obtain ⟨b, hb_v, hb_all⟩ :=
            majority_extend_to_var hmaj hpoly H hp3 v₀ φ₀ U.length U (Nat.le_refl _) hv₀_nin hU_pair
          let φ : Fin n → Fin d := fun u => if u = v₀ then b else φ₀ u
          refine ⟨φ, fun u v hu hv => ?_⟩
          by_cases huk : u.val < k
          · have hu_ne : u ≠ v₀ := fun h => by have := congrArg Fin.val h; dsimp only [v₀] at this; omega
            have hu_in : u ∈ U := List.mem_filter.mpr ⟨List.mem_finRange u, decide_eq_true huk⟩
            by_cases hvk : v.val < k
            · have hv_ne : v ≠ v₀ := fun h => by have := congrArg Fin.val h; dsimp only [v₀] at this; omega
              obtain ⟨f, hf, hfu, hfv⟩ := hφ₀ u v huk hvk
              exact ⟨f, hf, by simp [φ, hu_ne, hfu], by simp [φ, hv_ne, hfv]⟩
            · have hv_eq : v = v₀ := Fin.ext (by dsimp only [v₀]; omega)
              subst hv_eq
              obtain ⟨f, hf, hfu, hfv⟩ := hb_all u hu_in
              exact ⟨f, hf, by simp [φ, hu_ne, hfu], by simp [φ, hfv]⟩
          · have hu_eq : u = v₀ := Fin.ext (by dsimp only [v₀]; omega)
            subst hu_eq
            by_cases hvk : v.val < k
            · have hv_ne : v ≠ v₀ := fun h => by have := congrArg Fin.val h; dsimp only [v₀] at this; omega
              have hv_in : v ∈ U := List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hvk⟩
              obtain ⟨f, hf, hfv, hfu⟩ := hb_all v hv_in
              exact ⟨f, hf, by simp [φ, hfu], by simp [φ, hv_ne, hfv]⟩
            · have hv_eq : v = v₀ := Fin.ext (by dsimp only [v₀]; omega)
              subst hv_eq
              obtain ⟨f, hf, hfv⟩ := hb_v
              exact ⟨f, hf, by simp [φ, hfv], by simp [φ, hfv]⟩
    obtain ⟨φ, hφ⟩ := hpref n (Nat.le_refl n)
    refine ⟨φ, (CSPInstance.eval_eq_true_iff I φ).mpr fun con hcon => ?_⟩
    dsimp only [CSPConstraint.satisfiedBy]
    have hcar : con.rel.arity ≤ p := Nat.le_trans (Γ.arity_le_maxArity con.rel_mem) har
    -- Apply Baker–Pixley: every pair `(i, j)` of constraint coordinates extends in `H'` to all of `con.scope`
    refine baker_pixley_of_majority hmaj (hpoly con.rel con.rel_mem) (fun i => φ (con.scope i)) ?_ ?_
    · intro i j
      obtain ⟨f, hf, hfi, hfj⟩ := hφ (con.scope i) (con.scope j) (con.scope i).isLt (con.scope j).isLt
      let f₀ := relRestrict f [con.scope i, con.scope j]
      have hf₀ : H'.mem f₀ := H'.downward hf (relRestrict_sub f [con.scope i, con.scope j])
      let restIdx := (List.finRange con.rel.arity).filter fun k => decide (k ≠ i ∧ k ≠ j)
      let restVars := restIdx.map con.scope
      have hbudget : (relDom f₀).length + restVars.length ≤ p := by
        -- Count how many coordinates of `Fin con.rel.arity` are excluded (`1` if `i = j`, `2` if `i ≠ j`)
        by_cases hij : i = j
        · subst hij
          have hdom1 : (relDom f₀).length ≤ 1 := by
            have hsub : ∀ v ∈ relDom f₀, v ∈ [con.scope i] := by
              intro v hv
              dsimp only [relDom, f₀, relRestrict] at hv
              have hs := (List.mem_filter.mp hv).2
              cases hm : memBool v [con.scope i, con.scope i] with
              | false => rw [hm] at hs; cases hs
              | true =>
                  have hm' := memBool_true_iff_bw.mp hm
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
                  rcases hm' with rfl | rfl <;> exact List.mem_cons_self
            exact nodup_length_le_of_subset _ _ ((List.nodup_finRange n).filter _) hsub
          have hrest_le : restIdx.length + 1 ≤ con.rel.arity := by
            have hsub : ∀ k ∈ i :: restIdx, k ∈ List.finRange con.rel.arity :=
              fun k _ => List.mem_finRange k
            have hnin : i ∉ restIdx := fun h => by
              have hne := of_decide_eq_true (List.mem_filter.mp h).2; exact hne.1 rfl
            have hnd : (i :: restIdx).Nodup :=
              List.nodup_cons.mpr ⟨hnin, (List.nodup_finRange _).filter _⟩
            have hle := nodup_length_le_of_subset _ _ hnd hsub
            rw [List.length_cons, List.length_finRange] at hle
            exact hle
          dsimp only [restVars]; rw [List.length_map]; omega
        · have hdom2 : (relDom f₀).length ≤ 2 :=
            relDom_relRestrict_length_le f [con.scope i, con.scope j]
          have hrest_le : restIdx.length + 2 ≤ con.rel.arity := by
            have hsub : ∀ k ∈ i :: j :: restIdx, k ∈ List.finRange con.rel.arity :=
              fun k _ => List.mem_finRange k
            have hnin_i : i ∉ j :: restIdx := fun h => by
              rcases List.mem_cons.mp h with rfl | hr
              · exact hij rfl
              · exact (of_decide_eq_true (List.mem_filter.mp hr).2).1 rfl
            have hnin_j : j ∉ restIdx := fun h =>
              (of_decide_eq_true (List.mem_filter.mp h).2).2 rfl
            have hnd : (i :: j :: restIdx).Nodup :=
              List.nodup_cons.mpr ⟨hnin_i, List.nodup_cons.mpr ⟨hnin_j, (List.nodup_finRange _).filter _⟩⟩
            have hle := nodup_length_le_of_subset _ _ hnd hsub
            simp only [List.length_cons, List.length_finRange] at hle
            exact hle
          dsimp only [restVars]; rw [List.length_map]; omega
      obtain ⟨g, hg_mem, hg_ext, hg_rest⟩ := H'.extend_list restVars hf₀ hbudget
      have hg_all : ∀ k : Fin con.rel.arity, (g (con.scope k)).isSome = true := by
        intro k
        by_cases hki : k = i
        · subst hki
          have h1 : f₀ (con.scope k) = some (φ (con.scope k)) := by
            dsimp only [f₀]; rw [relRestrict_of_mem f List.mem_cons_self]; exact hfi
          rw [hg_ext _ _ h1]; rfl
        · by_cases hkj : k = j
          · subst hkj
            have h2 : f₀ (con.scope k) = some (φ (con.scope k)) := by
              dsimp only [f₀]; rw [relRestrict_of_mem f (List.mem_cons_of_mem _ List.mem_cons_self)]; exact hfj
            rw [hg_ext _ _ h2]; rfl
          · exact hg_rest (con.scope k) (List.mem_map.mpr
              ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true ⟨hki, hkj⟩⟩, rfl⟩)
      let σ : Fin con.rel.arity → Fin d := fun k => (g (con.scope k)).get (hg_all k)
      have hσ_eq : ∀ k : Fin con.rel.arity, g (con.scope k) = some (σ k) := fun k =>
        (Option.some_get (hg_all k)).symm
      refine ⟨σ, H'.constraint_sat hg_mem hcon σ hσ_eq, ?_, ?_⟩
      · have hgi : g (con.scope i) = some (φ (con.scope i)) :=
          hg_ext _ _ (by dsimp only [f₀]; rw [relRestrict_of_mem f List.mem_cons_self]; exact hfi)
        rw [hσ_eq i] at hgi; exact Option.some.inj hgi
      · have hgj : g (con.scope j) = some (φ (con.scope j)) :=
          hg_ext _ _ (by
            dsimp only [f₀]
            rw [relRestrict_of_mem f (List.mem_cons_of_mem _ List.mem_cons_self)]
            exact hfj)
        rw [hσ_eq j] at hgj; exact Option.some.inj hgj
    · -- Nonemptiness of `con.rel`: extend `empty` across `(List.finRange con.rel.arity).map con.scope`
      let allVars := (List.finRange con.rel.arity).map con.scope
      have hdom0 : (relDom (fun (_ : Fin n) => (none : Option (Fin d)))).length = 0 := by
        dsimp only [relDom]; rw [List.filter_eq_nil_iff.mpr fun _ _ => by simp]; rfl
      have hbudget : (relDom (fun (_ : Fin n) => (none : Option (Fin d)))).length + allVars.length ≤ p := by
        rw [hdom0, Nat.zero_add]; dsimp only [allVars]; rw [List.length_map, List.length_finRange]; exact hcar
      obtain ⟨g, hg_mem, _, hg_all⟩ := H'.extend_list allVars H'.empty_mem hbudget
      have hsome : ∀ k : Fin con.rel.arity, (g (con.scope k)).isSome = true := fun k =>
        hg_all (con.scope k) (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
      let σ : Fin con.rel.arity → Fin d := fun k => (g (con.scope k)).get (hsome k)
      exact ⟨σ, H'.constraint_sat hg_mem hcon σ fun k => (Option.some_get (hsome k)).symm⟩
  · intro hsat
    exact ⟨CSPKConsistency.ofCSPSat hsat p⟩

/-- **Majority Bounded-Width `DAGRes` & `SA` Upper Bound (`majority_csp_has_width3_poly_dagRes_and_sa`):**
Every unsatisfiable `CSP(Γ)` instance over a majority template `Γ` (`0 < d`) admits:
- empty `p`-consistency (`p := max 3 Γ.maxArity`),
- narrow width-`≤ (p * d - 1)` `DAGRes` refutation of polynomial size
  `≤ (cspToCNF I).length + (2 * (n * d + 1)) ^ (p * d - 1) + 1`, and
- constant-degree `SAProof` (`σ.denom = 1`, `σ.degree ≤ max (p * d - 1) (max d p) + 1`) of
  polynomial `termCount` and `size`. -/
theorem majority_csp_has_width3_poly_dagRes_and_sa {d n : Nat} {Γ : RelTemplate d}
    (hd : 0 < d) (hmaj : HasMajority Γ) (I : CSPInstance Γ n) (hunsat : CSPUnsat I) :
    let p := max 3 Γ.maxArity
    let K := p * d - 1
    let W := max K (max d (max 2 Γ.maxArity))
    IsEmpty (CSPKConsistency I p) ∧
    HasNarrowWidthRefutation (cspToCNF I) K ∧
    SpoilerWinsPebbleGame (cspToCNF I) (p * d) ∧
    (∃ π : DAGResProof (cspToCNF I),
      narrowWidth π ≤ K ∧ π.width ≤ W ∧
      π.size ≤ (cspToCNF I).length + 2 ^ K * binomLe (n * d) K + 1 ∧
      π.size ≤ (cspToCNF I).length + (2 * (n * d + 1)) ^ K + 1) ∧
    (∃ σ : SAProof (cspToCNF I),
      σ.denom = 1 ∧ σ.degree ≤ W + 1 ∧
      σ.termCount ≤ (4 * (n * d) + 3) *
        ((cspToCNF I).length + 2 ^ K * binomLe (n * d) K + 1)) := by
  intro p K W
  have hp3 : 3 ≤ p := Nat.le_max_left 3 _
  have har : Γ.maxArity ≤ p := Nat.le_max_right 3 _
  have hempty : IsEmpty (CSPKConsistency I p) :=
    ⟨fun H => (cspUnsat_iff_not_cspSat I).mp hunsat
      ((majority_polymorphism_implies_3_consistency_decides_csp hd hmaj hp3 har I).mp ⟨H⟩)⟩
  obtain ⟨href, hspoil, hdag, hsa⟩ :=
    (csp_kConsistency_duality hd I).2 p (by omega) hempty
  exact ⟨hempty, href, hspoil, hdag, hsa⟩

/-- Concrete specialization of `majority_csp_has_width3_poly_dagRes_and_sa` to Boolean `2-SAT`:
every unsatisfiable `CSP(twoSatTemplate)` instance is refuted in `DAGRes` at narrow width `≤ 5`
(standard width `≤ 5`) and polynomial size `≤ |F| + (4 * n + 2) ^ 5 + 1`, and in degree-`≤ 6`
polynomial-size `SA`. -/
theorem twoSat_csp_width3_poly_dagRes_and_sa {n : Nat}
    (I : CSPInstance twoSatTemplate n) (hunsat : CSPUnsat I) :
    IsEmpty (CSPKConsistency I 3) ∧
    HasNarrowWidthRefutation (cspToCNF I) 5 ∧
    (∃ π : DAGResProof (cspToCNF I),
      narrowWidth π ≤ 5 ∧ π.width ≤ 5 ∧
      π.size ≤ (cspToCNF I).length + (2 * (n * 2 + 1)) ^ 5 + 1) ∧
    (∃ σ : SAProof (cspToCNF I),
      σ.denom = 1 ∧ σ.degree ≤ 6 ∧
      σ.termCount ≤ (4 * (n * 2) + 3) *
        ((cspToCNF I).length + 2 ^ 5 * binomLe (n * 2) 5 + 1)) := by
  have hma : twoSatTemplate.maxArity = 2 := by decide
  have h := majority_csp_has_width3_poly_dagRes_and_sa (by decide) twoSatTemplate_has_majority I hunsat
  simp only [hma] at h
  obtain ⟨hempty, href, _, ⟨π, hnw, hpw, _, hsz2⟩, ⟨σ, hden, hdeg, htc⟩⟩ := h
  exact ⟨hempty, href, ⟨π, hnw, hpw, hsz2⟩, ⟨σ, hden, hdeg, htc⟩⟩

/-! ## Section 4: Semilattice / Horn Bounded-Width Theorem -/

/-- Coordinatewise binary operation on two partial assignments. -/
def op2Opt {n d : Nat} (op : Fin d → Fin d → Fin d)
    (f₁ f₂ : Fin n → Option (Fin d)) : Fin n → Option (Fin d) :=
  fun v =>
    match f₁ v, f₂ v with
    | some a₁, some a₂ => some (op a₁ a₂)
    | _, _ => none

/-- Semilattice-closed hull of a `CSPKConsistency I p` family on same-domain partial assignments. -/
inductive OpClosed {n d : Nat} (op : Fin d → Fin d → Fin d)
    (base : (Fin n → Option (Fin d)) → Prop) : (Fin n → Option (Fin d)) → Prop
  | of_base {f} : base f → OpClosed op base f
  | of_op {f₁ f₂} :
      OpClosed op base f₁ → OpClosed op base f₂ →
      (∀ v, (f₁ v).isSome = (f₂ v).isSome) →
      OpClosed op base (op2Opt op f₁ f₂)

private theorem relDom_op2Opt {n d : Nat} (op : Fin d → Fin d → Fin d)
    {f₁ f₂ : Fin n → Option (Fin d)} (h12 : ∀ v, (f₁ v).isSome = (f₂ v).isSome) :
    relDom (op2Opt op f₁ f₂) = relDom f₁ := by
  dsimp only [relDom]
  congr 1; funext v
  have h2 := h12 v
  dsimp only [op2Opt]
  cases hf1 : f₁ v <;> cases hf2 : f₂ v <;> simp_all

private theorem opClosed_card_le {d n p : Nat} {Γ : RelTemplate d} {I : CSPInstance Γ n}
    {op : Fin d → Fin d → Fin d} (H : CSPKConsistency I p) :
    ∀ {f}, OpClosed op H.mem f → (relDom f).length ≤ p := by
  intro f hf
  induction hf with
  | of_base hb => exact H.card_le hb
  | of_op _ _ h12 ih1 _ => rw [relDom_op2Opt op h12]; exact ih1

private theorem opClosed_consistent {d n p : Nat} {Γ : RelTemplate d} {I : CSPInstance Γ n}
    {op : Fin d → Fin d → Fin d}
    (hpoly : IsPolymorphism Γ (fun t : Fin 2 → Fin d => op (t 0) (t 1)))
    (H : CSPKConsistency I p) :
    ∀ {f}, OpClosed op H.mem f → RelLocallyConsistent (cspToRelHom I) f := by
  intro f hf
  induction hf with
  | of_base hb => exact H.consistent hb
  | @of_op f₁ f₂ _ _ h12 ih1 ih2 =>
      intro t ht hall
      obtain ⟨con, hcon, ht_con⟩ := List.mem_flatMap.mp ht
      obtain ⟨τ, hτ_f, rfl⟩ := List.mem_map.mp ht_con
      have hτ_false : con.rel.holds τ = false := by
        have hb := (List.mem_filter.mp hτ_f).2
        cases hr : con.rel.holds τ with
        | false => rfl
        | true => rw [hr] at hb; cases hb
      have hex_coord : ∀ i : Fin con.rel.arity,
          ∃ a₁ a₂ : Fin d,
            f₁ (con.scope i) = some a₁ ∧
            f₂ (con.scope i) = some a₂ ∧
            op a₁ a₂ = τ i := by
        intro i
        have hmi := hall (con.scope i, τ i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
        dsimp only [op2Opt] at hmi
        cases hf1 : f₁ (con.scope i) with
        | none => rw [hf1] at hmi; cases hmi
        | some a₁ =>
            cases hf2 : f₂ (con.scope i) with
            | none => rw [hf1, hf2] at hmi; cases hmi
            | some a₂ =>
                rw [hf1, hf2] at hmi
                exact ⟨a₁, a₂, rfl, rfl, Option.some.inj hmi⟩
      choose τ₁ τ₂ hτ₁ hτ₂ hop_eq using hex_coord
      have hsat_j : ∀ (g : Fin n → Option (Fin d)) (σ : Fin con.rel.arity → Fin d),
          RelLocallyConsistent (cspToRelHom I) g →
          (∀ i, g (con.scope i) = some (σ i)) →
          con.rel.holds σ = true := by
        intro g σ hlc hg
        cases hr : con.rel.holds σ with
        | true => rfl
        | false =>
            exfalso
            have hσ_f : σ ∈ (allFinTuples con.rel.arity d).filter (fun s => !con.rel.holds s) :=
              List.mem_filter.mpr ⟨mem_allFinTuples σ, by rw [hr]; rfl⟩
            let ts := (List.finRange con.rel.arity).map fun i => (con.scope i, σ i)
            have hts : ts ∈ (cspToRelHom I).forbiddenHomTuples :=
              List.mem_flatMap.mpr ⟨con, hcon, List.mem_map.mpr ⟨σ, hσ_f, rfl⟩⟩
            apply hlc ts hts
            intro ab hab
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hab
            exact hg i
      have hs1 := hsat_j f₁ τ₁ ih1 hτ₁
      have hs2 := hsat_j f₂ τ₂ ih2 hτ₂
      let M : Fin 2 → Fin con.rel.arity → Fin d := fun j =>
        match j.val with | 0 => τ₁ | _ => τ₂
      have hM : ∀ j : Fin 2, con.rel.holds (M j) = true := fun j => by
        fin_cases j <;> assumption
      have hpres := hpoly con.rel con.rel_mem M hM
      have hfun : (fun i => op (M 0 i) (M 1 i)) = τ := funext hop_eq
      rw [hfun, hτ_false] at hpres
      cases hpres

private theorem opClosed_downward {d n p : Nat} {Γ : RelTemplate d} {I : CSPInstance Γ n}
    {op : Fin d → Fin d → Fin d} (H : CSPKConsistency I p) :
    ∀ {f}, OpClosed op H.mem f →
      ∀ {f'}, (∀ v a, f' v = some a → f v = some a) → OpClosed op H.mem f' := by
  intro f hf
  induction hf with
  | of_base hb => intro f' hsub; exact .of_base (H.downward hb hsub)
  | @of_op f₁ f₂ _ _ h12 ih1 ih2 =>
      intro f' hsub
      let g₁ : Fin n → Option (Fin d) := fun v => if (f' v).isSome then f₁ v else none
      let g₂ : Fin n → Option (Fin d) := fun v => if (f' v).isSome then f₂ v else none
      have hg1 : OpClosed op H.mem g₁ := ih1 fun v a h => by
        dsimp only [g₁] at h; split_ifs at h; exact h
      have hg2 : OpClosed op H.mem g₂ := ih2 fun v a h => by
        dsimp only [g₂] at h; split_ifs at h; exact h
      have hg12 : ∀ v, (g₁ v).isSome = (g₂ v).isSome := fun v => by
        dsimp only [g₁, g₂]; split_ifs; exact h12 v; rfl
      have heq : f' = op2Opt op g₁ g₂ := by
        funext v
        cases hfv : f' v with
        | none => dsimp only [op2Opt, g₁, g₂]; simp [hfv]
        | some a =>
            have hop := hsub v a hfv
            dsimp only [op2Opt, g₁, g₂] at hop ⊢
            simp only [hfv, Option.isSome_some, ↓reduceIte]
            exact hop.symm
      rw [heq]
      exact .of_op hg1 hg2 hg12

private theorem opClosed_forth {d n p : Nat} {Γ : RelTemplate d} {I : CSPInstance Γ n}
    {op : Fin d → Fin d → Fin d} (H : CSPKConsistency I p) :
    ∀ {f}, OpClosed op H.mem f →
      ∀ (v : Fin n), (relDom f).length + 1 ≤ p →
        ∃ b : Fin d, OpClosed op H.mem (fun x => if x = v then some b else f x) := by
  intro f hf
  induction hf with
  | of_base hb =>
      intro v hcard
      obtain ⟨b, hb'⟩ := H.forth v hb hcard
      exact ⟨b, .of_base hb'⟩
  | @of_op f₁ f₂ _ _ h12 ih1 ih2 =>
      intro v hcard
      rw [relDom_op2Opt op h12] at hcard
      have hdom12 : relDom f₁ = relDom f₂ := by
        dsimp only [relDom]; congr 1; funext u; exact h12 u
      obtain ⟨b₁, hb₁⟩ := ih1 v hcard
      obtain ⟨b₂, hb₂⟩ := ih2 v (by rw [← hdom12]; exact hcard)
      refine ⟨op b₁ b₂, ?_⟩
      have h12' : ∀ u, (if u = v then some b₁ else f₁ u).isSome =
          (if u = v then some b₂ else f₂ u).isSome := fun u => by
        by_cases huv : u = v <;> simp [huv, h12 u]
      have heq : (fun x => if x = v then some (op b₁ b₂) else op2Opt op f₁ f₂ x) =
          op2Opt op (fun x => if x = v then some b₁ else f₁ x)
                    (fun x => if x = v then some b₂ else f₂ x) := by
        funext x
        dsimp only [op2Opt]
        by_cases hxv : x = v <;> simp [hxv]
      rw [heq]
      exact .of_op hb₁ hb₂ h12'

/-- Close any `CSPKConsistency I p` family under a binary semilattice polymorphism `op` of `Γ`. -/
def OpClosed.toCSPKConsistency {d n p : Nat} {Γ : RelTemplate d} {I : CSPInstance Γ n}
    {op : Fin d → Fin d → Fin d}
    (hpoly : IsPolymorphism Γ (fun t : Fin 2 → Fin d => op (t 0) (t 1)))
    (H : CSPKConsistency I p) : CSPKConsistency I p where
  mem := OpClosed op H.mem
  witness := H.witness
  witness_mem := .of_base H.witness_mem
  card_le := opClosed_card_le H
  consistent := opClosed_consistent hpoly H
  downward hf hsub := opClosed_downward H hf hsub
  forth v hf hlt := opClosed_forth H hf v hlt

/-- Fold a binary operation across a non-empty list `a :: xs`. -/
def opFold {d : Nat} (op : Fin d → Fin d → Fin d) (a : Fin d) (xs : List (Fin d)) : Fin d :=
  xs.foldl op a

private theorem opFold_mem_closed {d : Nat} {op : Fin d → Fin d → Fin d} {P : Fin d → Prop}
    (hcl : ∀ x y, P x → P y → P (op x y)) :
    ∀ (xs : List (Fin d)) (a : Fin d), P a → (∀ x ∈ xs, P x) → P (opFold op a xs)
  | [], _a, ha, _ => ha
  | x :: rest, a, ha, hxs =>
      opFold_mem_closed hcl rest (op a x) (hcl a x ha (hxs x List.mem_cons_self))
        fun y hy => hxs y (List.mem_cons_of_mem x hy)

private theorem opFold_absorb_right {d : Nat} {op : Fin d → Fin d → Fin d}
    (hsl : IsSemilatticeOp op) :
    ∀ (xs : List (Fin d)) (a y : Fin d),
      op a y = a → op (opFold op a xs) y = opFold op a xs := by
  obtain ⟨hassoc, hcomm, _⟩ := hsl
  intro xs
  induction xs with
  | nil => intro a y hay; exact hay
  | cons x rest ih =>
      intro a y hay
      dsimp only [opFold, List.foldl_cons]
      refine ih (op a x) y ?_
      rw [hassoc, hcomm x y, ← hassoc, hay]

private theorem opFold_absorb {d : Nat} {op : Fin d → Fin d → Fin d}
    (hsl : IsSemilatticeOp op) :
    ∀ (xs : List (Fin d)) (a x : Fin d),
      x ∈ a :: xs → op (opFold op a xs) x = opFold op a xs := by
  obtain ⟨hassoc, hcomm, hidem⟩ := hsl
  intro xs
  induction xs with
  | nil =>
      intro a x hx
      obtain rfl := List.mem_singleton.mp hx
      exact hidem x
  | cons y rest ih =>
      intro a x hx
      dsimp only [opFold, List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hrest
      · refine opFold_absorb_right ⟨hassoc, hcomm, hidem⟩ rest (op x y) x ?_
        rw [hcomm x y, hassoc, hidem, hcomm]
      · rcases List.mem_cons.mp hrest with rfl | htail
        · refine opFold_absorb_right ⟨hassoc, hcomm, hidem⟩ rest (op a x) x ?_
          rw [hassoc, hidem]
        · exact ih (op a y) x (List.mem_cons_of_mem _ htail)

private theorem opFold_preserves_rel {d : Nat} {R : RelSymbol d} {op : Fin d → Fin d → Fin d}
    (hpres : PreservesRel R (fun t : Fin 2 → Fin d => op (t 0) (t 1))) :
    ∀ (τs : List (Fin R.arity → Fin d)) (τ₀ : Fin R.arity → Fin d),
      R.holds τ₀ = true →
      (∀ τ ∈ τs, R.holds τ = true) →
      R.holds (fun i => opFold op (τ₀ i) (τs.map fun τ => τ i)) = true
  | [], τ₀, h₀, _ => h₀
  | τ₁ :: rest, τ₀, h₀, hall => by
      let M : Fin 2 → Fin R.arity → Fin d := fun j =>
        match j.val with | 0 => τ₀ | _ => τ₁
      have hM : ∀ j : Fin 2, R.holds (M j) = true := fun j => by
        fin_cases j
        · exact h₀
        · exact hall τ₁ List.mem_cons_self
      have hcomb : R.holds (fun i => op (τ₀ i) (τ₁ i)) = true := hpres M hM
      exact opFold_preserves_rel hpres rest (fun i => op (τ₀ i) (τ₁ i)) hcomb
        fun τ hτ => hall τ (List.mem_cons_of_mem τ₁ hτ)

/-- **Semilattice / Horn Bounded-Width Theorem (`semilattice_polymorphism_implies_consistency_decides_csp`):**
If `Γ` admits a semilattice polymorphism (`HasSemilattice Γ`, `0 < d`), then for every
`I : CSPInstance Γ n` and every `p` with `1 ≤ p` and `Γ.maxArity ≤ p`,
`Nonempty (CSPKConsistency I p) ↔ CSPSat I`. -/
theorem semilattice_polymorphism_implies_consistency_decides_csp {d n p : Nat} {Γ : RelTemplate d}
    (hd : 0 < d) (hsl_ex : HasSemilattice Γ) (hp1 : 1 ≤ p) (har : Γ.maxArity ≤ p)
    (I : CSPInstance Γ n) :
    Nonempty (CSPKConsistency I p) ↔ CSPSat I := by
  classical
  constructor
  · rintro ⟨H⟩
    obtain ⟨op, hsl, hpoly⟩ := hsl_ex
    let H' := OpClosed.toCSPKConsistency hpoly H
    let allow (v : Fin n) (a : Fin d) : Prop := H'.mem (relSet (fun _ => none) v a)
    have hallow_cl : ∀ v x y, allow v x → allow v y → allow v (op x y) := by
      intro v x y hx hy
      have hdom : ∀ u, (relSet (fun _ => none) v x u).isSome =
          (relSet (fun _ => none) v y u).isSome := fun u => by
        dsimp only [relSet]; by_cases huv : u = v <;> simp [huv]
      have heq : relSet (fun _ => none) v (op x y) =
          op2Opt op (relSet (fun _ => none) v x) (relSet (fun _ => none) v y) := by
        funext u; dsimp only [relSet, op2Opt]; by_cases huv : u = v <;> simp [huv]
      dsimp only [allow]
      rw [heq]
      exact .of_op hx hy hdom
    have hallow_ne : ∀ v : Fin n, ∃ a : Fin d, allow v a := by
      intro v
      have hdom0 : (relDom (fun (_ : Fin n) => (none : Option (Fin d)))).length = 0 := by
        dsimp only [relDom]; rw [List.filter_eq_nil_iff.mpr fun _ _ => by simp]; rfl
      exact H'.forth v H'.empty_mem (by rw [hdom0]; omega)
    let domList (v : Fin n) : List (Fin d) :=
      (List.finRange d).filter fun a => decide (allow v a)
    have hmem_domList : ∀ v a, a ∈ domList v ↔ allow v a := fun v a => by
      simp [domList]
    let φ : Fin n → Fin d := fun v =>
      match domList v with
      | [] => ⟨0, hd⟩
      | a :: rest => opFold op a rest
    have hphi_allow : ∀ v : Fin n, allow v (φ v) := by
      intro v
      dsimp only [φ]
      cases hdl : domList v with
      | nil =>
          exfalso
          obtain ⟨a, ha⟩ := hallow_ne v
          have hm := (hmem_domList v a).mpr ha
          rw [hdl] at hm; cases hm
      | cons a rest =>
          have ha : allow v a := (hmem_domList v a).mp (by rw [hdl]; exact List.mem_cons_self)
          have hrest : ∀ x ∈ rest, allow v x := fun x hx =>
            (hmem_domList v x).mp (by rw [hdl]; exact List.mem_cons_of_mem a hx)
          exact opFold_mem_closed (hallow_cl v) rest a ha hrest
    have hphi_min : ∀ v a, allow v a → op (φ v) a = φ v := by
      intro v a ha
      have hm : a ∈ domList v := (hmem_domList v a).mpr ha
      dsimp only [φ]
      cases hdl : domList v with
      | nil => rw [hdl] at hm; cases hm
      | cons a₀ rest =>
          rw [hdl] at hm
          exact opFold_absorb hsl rest a₀ a hm
    -- Verify `φ` satisfies every constraint `con ∈ I.constraints`
    refine ⟨φ, (CSPInstance.eval_eq_true_iff I φ).mpr fun con hcon => ?_⟩
    dsimp only [CSPConstraint.satisfiedBy]
    have hcar : con.rel.arity ≤ p := Nat.le_trans (Γ.arity_le_maxArity con.rel_mem) har
    by_cases hr : con.rel.arity = 0
    · have hem : H'.mem (fun _ => none) := H'.empty_mem
      exact H'.constraint_sat hem hcon (fun i => φ (con.scope i))
        (fun i => Fin.elim0 (hr ▸ i))
    · -- For each coordinate `i : Fin con.rel.arity`, extend `{con.scope i ↦ φ(con.scope i)}` to all of `con.scope`
      have hex_i : ∀ i : Fin con.rel.arity,
          ∃ τ : Fin con.rel.arity → Fin d,
            con.rel.holds τ = true ∧
            τ i = φ (con.scope i) ∧
            ∀ k : Fin con.rel.arity, allow (con.scope k) (τ k) := by
        intro i
        let f₀ := relSet (fun _ => none) (con.scope i) (φ (con.scope i))
        have hf₀ : H'.mem f₀ := hphi_allow (con.scope i)
        let restIdx := (List.finRange con.rel.arity).filter fun k => decide (k ≠ i)
        let restVars := restIdx.map con.scope
        have hdom1 : (relDom f₀).length ≤ 1 := by
          have h1 : (relDom f₀).length ≤ (relDom (fun (_ : Fin n) => (none : Option (Fin d)))).length + 1 :=
            relDom_relSet_length_le (fun _ => none) (con.scope i) (φ (con.scope i))
          have h0 : (relDom (fun (_ : Fin n) => (none : Option (Fin d)))).length = 0 := by
            dsimp only [relDom]; rw [List.filter_eq_nil_iff.mpr fun _ _ => by simp]; rfl
          omega
        have hrest_le : restIdx.length + 1 ≤ con.rel.arity := by
          have hsub : ∀ k ∈ i :: restIdx, k ∈ List.finRange con.rel.arity :=
            fun k _ => List.mem_finRange k
          have hnin : i ∉ restIdx := fun h => of_decide_eq_true (List.mem_filter.mp h).2 rfl
          have hnd : (i :: restIdx).Nodup :=
            List.nodup_cons.mpr ⟨hnin, (List.nodup_finRange _).filter _⟩
          have hle := nodup_length_le_of_subset _ _ hnd hsub
          rw [List.length_cons, List.length_finRange] at hle
          exact hle
        have hbudget : (relDom f₀).length + restVars.length ≤ p := by
          dsimp only [restVars]; rw [List.length_map]; omega
        obtain ⟨g, hg_mem, hg_ext, hg_rest⟩ := H'.extend_list restVars hf₀ hbudget
        have hsome : ∀ k : Fin con.rel.arity, (g (con.scope k)).isSome = true := by
          intro k
          by_cases hki : k = i
          · subst hki
            rw [hg_ext (con.scope k) (φ (con.scope k)) (by simp [f₀, relSet])]; rfl
          · exact hg_rest (con.scope k) (List.mem_map.mpr
              ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true hki⟩, rfl⟩)
        let τ : Fin con.rel.arity → Fin d := fun k => (g (con.scope k)).get (hsome k)
        have hτ_eq : ∀ k, g (con.scope k) = some (τ k) := fun k => (Option.some_get (hsome k)).symm
        refine ⟨τ, H'.constraint_sat hg_mem hcon τ hτ_eq, ?_, ?_⟩
        · have hgi : g (con.scope i) = some (φ (con.scope i)) :=
            hg_ext _ _ (by simp [f₀, relSet])
          rw [hτ_eq i] at hgi; exact Option.some.inj hgi
        · intro k
          refine H'.downward hg_mem fun x a hx => ?_
          dsimp only [relSet] at hx
          by_cases hxk : x = con.scope k
          · subst hxk; simp only [↓reduceIte, Option.some.injEq] at hx; rw [← hx]; exact hτ_eq k
          · simp only [hxk, ↓reduceIte] at hx; cases hx
      choose T hT_sat hT_diag hT_allow using hex_i
      let i₀ : Fin con.rel.arity := ⟨0, Nat.pos_of_ne_zero hr⟩
      let restT : List (Fin con.rel.arity → Fin d) :=
        (List.finRange con.rel.arity).map T
      have hfold_sat := opFold_preserves_rel (hpoly con.rel con.rel_mem) restT (T i₀) (hT_sat i₀)
        (fun τ hτ => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hτ; exact hT_sat k)
      have hfold_eq : (fun k => opFold op (T i₀ k) (restT.map fun τ => τ k)) =
          fun k => φ (con.scope k) := by
        funext k
        have hmem_k : φ (con.scope k) ∈ (T i₀ k) :: (restT.map fun τ => τ k) := by
          refine List.mem_cons_of_mem _ (List.mem_map.mpr ⟨T k, ?_, hT_diag k⟩)
          exact List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩
        have hall_allow : ∀ a ∈ (T i₀ k) :: (restT.map fun τ => τ k), allow (con.scope k) a := by
          intro a ha
          rcases List.mem_cons.mp ha with rfl | hrest
          · exact hT_allow i₀ k
          · obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hrest
            obtain ⟨j, _, rfl⟩ := List.mem_map.mp hτ
            exact hT_allow j k
        -- Both `φ(con.scope k)` and the fold absorb each other, hence are equal by commutativity!
        have hfold_allow : allow (con.scope k) (opFold op (T i₀ k) (restT.map fun τ => τ k)) :=
          opFold_mem_closed (hallow_cl (con.scope k)) _ _ (hT_allow i₀ k)
            (fun a ha => hall_allow a (List.mem_cons_of_mem _ ha))
        have h1 : op (opFold op (T i₀ k) (restT.map fun τ => τ k)) (φ (con.scope k)) =
            opFold op (T i₀ k) (restT.map fun τ => τ k) :=
          opFold_absorb hsl _ _ _ hmem_k
        have h2 : op (φ (con.scope k)) (opFold op (T i₀ k) (restT.map fun τ => τ k)) =
            φ (con.scope k) :=
          hphi_min (con.scope k) _ hfold_allow
        rw [← h1, hsl.2.1, h2]
      rwa [hfold_eq] at hfold_sat
  · intro hsat
    exact ⟨CSPKConsistency.ofCSPSat hsat p⟩

/-- **Semilattice / Horn Bounded-Width `DAGRes` & `SA` Upper Bound (`semilattice_csp_unit_prop_poly_dagRes`):**
Every unsatisfiable `CSP(Γ)` instance over a semilattice template `Γ` (`0 < d`) admits:
- empty `p`-consistency (`p := max 1 Γ.maxArity`),
- narrow width-`≤ (p * d - 1)` `DAGRes` refutation of polynomial size
  `≤ (cspToCNF I).length + (2 * (n * d + 1)) ^ (p * d - 1) + 1`, and
- constant-degree polynomial-size `SAProof`. -/
theorem semilattice_csp_unit_prop_poly_dagRes {d n : Nat} {Γ : RelTemplate d}
    (hd : 0 < d) (hsl : HasSemilattice Γ) (I : CSPInstance Γ n) (hunsat : CSPUnsat I) :
    let p := max 1 Γ.maxArity
    let K := p * d - 1
    let W := max K (max d (max 2 Γ.maxArity))
    IsEmpty (CSPKConsistency I p) ∧
    HasNarrowWidthRefutation (cspToCNF I) K ∧
    SpoilerWinsPebbleGame (cspToCNF I) (p * d) ∧
    (∃ π : DAGResProof (cspToCNF I),
      narrowWidth π ≤ K ∧ π.width ≤ W ∧
      π.size ≤ (cspToCNF I).length + 2 ^ K * binomLe (n * d) K + 1 ∧
      π.size ≤ (cspToCNF I).length + (2 * (n * d + 1)) ^ K + 1) ∧
    (∃ σ : SAProof (cspToCNF I),
      σ.denom = 1 ∧ σ.degree ≤ W + 1 ∧
      σ.termCount ≤ (4 * (n * d) + 3) *
        ((cspToCNF I).length + 2 ^ K * binomLe (n * d) K + 1)) := by
  intro p K W
  have hp1 : 1 ≤ p := Nat.le_max_left 1 _
  have har : Γ.maxArity ≤ p := Nat.le_max_right 1 _
  have hempty : IsEmpty (CSPKConsistency I p) :=
    ⟨fun H => (cspUnsat_iff_not_cspSat I).mp hunsat
      ((semilattice_polymorphism_implies_consistency_decides_csp hd hsl hp1 har I).mp ⟨H⟩)⟩
  obtain ⟨href, hspoil, hdag, hsa⟩ :=
    (csp_kConsistency_duality hd I).2 p hp1 hempty
  exact ⟨hempty, href, hspoil, hdag, hsa⟩

/-- Concrete specialization to `Horn-3-SAT` (`horn3Template`) paired with direct propositional
unit-propagation width-`≤ 3` Resolution & degree-`≤ 4` `SA` on Horn `3`-CNFs. -/
theorem horn3_csp_unit_prop_poly_dagRes {n : Nat}
    (I : CSPInstance horn3Template n) (hunsat : CSPUnsat I) :
    IsEmpty (CSPKConsistency I 3) ∧
    HasNarrowWidthRefutation (cspToCNF I) 5 ∧
    (∃ π : DAGResProof (cspToCNF I),
      narrowWidth π ≤ 5 ∧ π.width ≤ 5 ∧
      π.size ≤ (cspToCNF I).length + (2 * (n * 2 + 1)) ^ 5 + 1) ∧
    (∃ σ : SAProof (cspToCNF I),
      σ.denom = 1 ∧ σ.degree ≤ 6 ∧
      σ.termCount ≤ (4 * (n * 2) + 3) *
        ((cspToCNF I).length + 2 ^ 5 * binomLe (n * 2) 5 + 1)) := by
  have hma : horn3Template.maxArity = 3 := by decide
  have h := semilattice_csp_unit_prop_poly_dagRes (by decide) horn3Template_has_semilattice I hunsat
  simp only [hma] at h
  obtain ⟨hempty, href, _, ⟨π, hnw, hpw, _, hsz2⟩, ⟨σ, hden, hdeg, htc⟩⟩ := h
  exact ⟨hempty, href, ⟨π, hnw, hpw, hsz2⟩, ⟨σ, hden, hdeg, htc⟩⟩

/-- Direct propositional Horn `3`-CNF polynomial-size width-`≤ 3` `DAGRes` and degree-`≤ 4` `SA`
refutation theorem via `hornSat_reduces_to_width3_refutability` + `narrowWidth_implies_poly_dagRes_and_sa`. -/
theorem horn3CNF_unit_prop_poly_dagRes_and_sa {n : Nat} {F : CNF n}
    (hHorn : IsHornCNF F = true) (hw3 : cnfWidth F ≤ 3) (hunsat : F.Unsatisfiable) :
    HasNarrowWidthRefutation F 2 ∧
    (∃ π : DAGResProof F,
      narrowWidth π ≤ 2 ∧ π.width ≤ 3 ∧
      π.size ≤ F.length + (2 * (n + 1)) ^ 2 + 1) ∧
    (∃ σ : SAProof F,
      σ.denom = 1 ∧ σ.degree ≤ 4 ∧
      σ.termCount ≤ (4 * n + 3) * (F.length + 2 ^ 2 * binomLe n 2 + 1)) := by
  have href : HasNarrowWidthRefutation F 2 :=
    (hornSat_reduces_to_width3_refutability hHorn hw3).1.mp hunsat
  obtain ⟨π, hnw, hpw, hsz1, hsz2, σ, hden, hdeg, htc, _⟩ :=
    narrowWidth_implies_poly_dagRes_and_sa href
  have hmax : max 2 (cnfWidth F) ≤ 3 := Nat.max_le.mpr ⟨by decide, hw3⟩
  exact ⟨href, ⟨π, hnw, Nat.le_trans hpw hmax, hsz2⟩,
    ⟨σ, hden, Nat.le_trans hdeg (Nat.add_le_add_right hmax 1),
      Nat.le_trans htc (Nat.mul_le_mul_left _ hsz1)⟩⟩

end PNP.BoundedWidthCSPResolutionAndSA
