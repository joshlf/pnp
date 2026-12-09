/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PseudoBooleanDominanceCore
import PNP.ERPLSSimulatesG1Theorem
import PNP.PseudoBooleanCPCompilerCore

/-!
# Linear Dominance Equivalence (`LinDom ≡_p ER-PLS ≡_p G₁`) & `Theorem 4`

This module completes the unconditional polynomial simulation `ER-PLS ≤_p LinDom` (`KT '24 §6`)
and pairs it with `ER-PLS ≡_p G₁` (`ERPLSSimulatesG1Theorem`) and the `T¹₂` witness-minimization
soundness invariant (`KT '24 §7`) to establish `Theorem 4` (`LinDom ≡_p ER-PLS ≡_p G₁`), following
Kołodziejczyk and Thapen (*SAT '24*, `doi:10.4230/LIPIcs.SAT.2024.20`, §§1, 6–7, Appendices A.1 & A.4).

## Main Components

1. **Compact Adder-Block CP Compiler (`adderExtBlock_cpDeriv_substLexLeDefs`):**
   - Compiles the topological `adderExtBlock ω` (`13 * n + 3` variables) into Cutting Planes
     derivations of all clauses of `substLexLeDefsCNF ω` in polynomial size using constant-size
     resolution gadgets (`cell0DAGResDeriv`, `cell1DAGResDeriv`) and telescoping CP sums for the
     strict-difference OR-chain.
2. **Extended `Proposition 25` & Copy-Literal Rewriting (`dagRes_neg_le_to_lt_ext`,
   `cpDeriv_rewrite_copyLits`):**
   - Lifts any refutation of `Γ ∧ Δ ∧ ¬C ∧ [x ≤_lex x↾ω]` (with arbitrary `ERDeriv` extension
     blocks) into a DAG Resolution derivation of `[x↾ω <_{lex} x]` from `substLexLeDefsCNF ω`.
3. **Unconditional `ER-PLS ≤_p LinDom` (`linDom_p_simulates_erPLS`):**
   - Simulates every `ERPLSStep.erRule` via Appendix A.4 redundance, `dagResDeriv_to_cpDeriv`,
     fresh copy-literal rewriting, and `DomStep.transfer`; simulates every `ERPLSStep.domRule`
     via `DomStep.orderChange` to `lexOrderSpec`, four `linDom_add_extBlock` blocks,
     `Proposition 25`, `Lemma 24` (`cpDeriv_pLt_to_lLt`), and a single `DomStep.dominance` step.
4. **`Theorem 4` (`LinDom ≡_p ER-PLS ≡_p G₁`) & `Dom` Hierarchy:**
   - Proves general `PSimulates` transitivity (`pSimulates_trans`), unconditional
     `ER ≤_p ER-PLS ≤_p LinDom ≤_p Dom` (`linDom_p_simulates_er`, `dom_p_simulates_linDom`),
     the `T¹₂` / `PLS` linear-order witness-minimization invariant (`linDom_t12_soundness_invariant`),
     and the master equivalence bridge (`linDom_erPLS_g1_equivalence_bridge`,
     `linDom_p_equiv_erPLS_equiv_g1_of_t12_reflection`).

## Relation to Other Formalizations

The `PseudoBoolean` modules of `cslib-frontier` (`c9ebd6c91d`) verify single-proof VeriPB checker
soundness only and do not formalize `ER-PLS ≤_p LinDom` or the `LinDom ≡_p ER-PLS ≡_p G₁`
equivalence established here.

## References

- L. A. Kołodziejczyk & N. Thapen (2024), *The Strength of the Dominance Rule*, *SAT '24*,
  LIPIcs Vol. 305, pp. 20:1–20:22 (`doi:10.4230/LIPIcs.SAT.2024.20`).
- B. Bogaerts, S. Gocht, C. McCreesh, & J. Nordström (2023), *Certified Dominance and Symmetry
  Breaking for Combinatorial Optimisation*, *JAIR* 77:1539–1589 (`doi:10.1613/jair.1.14296`).
-/

set_option autoImplicit false

namespace PNP.LinearDominanceG1Equivalence

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.ExtendedResAndPR
open PNP.PudlakRealMonotoneCore
open PNP.ThresholdAndNaturalProofsFrontier
  (intSum intSum_nil intSum_cons intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left
    intSum_const intSum_comm)
open PNP.QuantifiedFregeG
open PNP.S12ToG1Star
open PNP.KPTStudentTeacherAndT12PLS
open PNP.PseudoBooleanDominanceCore
open PNP.ERPLSSimulatesG1Theorem
open PNP.PseudoBooleanCPCompilerCore

/-! ### Compact CP Compilation of `adderExtBlock` & Extended `Proposition 25` -/

private theorem adderDeltaCNF_length_le (r : Nat) : (adderDeltaCNF r).length ≤ 14 * r + 2 := by
  have hgo : ∀ xs : List (Fin r), (xs.flatMap fun i =>
      bitEqClauses (adderX r i) (adderY r i) (adderZ r ⟨i.val, by omega⟩) (adderC r i)
        (if h : i.val = 0 then none else some (adderC r ⟨i.val - 1, by omega⟩))).length ≤ 14 * xs.length := by
    intro xs; induction xs with
    | nil => simp
    | cons j rest ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        have hb : (bitEqClauses (adderX r j) (adderY r j) (adderZ r ⟨j.val, by omega⟩) (adderC r j)
            (if h : j.val = 0 then none else some (adderC r ⟨j.val - 1, by omega⟩))).length ≤ 14 := by
          split_ifs <;> simp [bitEqClauses]
        omega
  have htop : (adderTopClauses r).length ≤ 2 := by cases r <;> simp [adderTopClauses]
  dsimp only [adderDeltaCNF]; rw [List.length_append]
  have h1 := (hgo (List.finRange r)).trans (by simp : 14 * (List.finRange r).length ≤ 14 * r); omega

/-- Membership of all 35 mapped clauses of `cell1ExtClauses` inside `(adderExtBlock ω).clauses`
for any bit position `j` with `j.val ≠ 0`. -/
private theorem adderExtBlock_cell1_mem {n k : Nat} (ω : Fin n → Fin (n + k)) (j : Fin n)
    (hj0 : j.val ≠ 0)
    (hcell_len : (adderCellDefs ω j).length = 12)
    (hg : ∀ off (ho : off < 12),
      let cs := adderCellDefs ω j
      ∀ cl ∈ (cs[off]'(by rw [hcell_len]; exact ho)).clauses ⟨n + k + 12 * j.val + off, by omega⟩,
      cl ∈ (adderExtBlock ω).clauses) :
    let N := n + k + (13 * n + 3)
    let vx : Fin N := ⟨(ω ⟨n - 1 - j.val, by omega⟩).val, by omega⟩
    let vy : Fin N := ⟨n - 1 - j.val, by omega⟩
    let base := n + k + 12 * j.val
    let vci : Fin N := ⟨n + k + 12 * (j.val - 1) + 11, by omega⟩
    let f1 : Fin 15 → Fin N := fun u => match u.val with
      | 0 => vx | 1 => vy | 2 => vci
      | 3 => ⟨base + 0, by omega⟩ | 4 => ⟨base + 1, by omega⟩ | 5 => ⟨base + 2, by omega⟩
      | 6 => ⟨base + 3, by omega⟩ | 7 => ⟨base + 4, by omega⟩ | 8 => ⟨base + 5, by omega⟩
      | 9 => ⟨base + 6, by omega⟩ | 10 => ⟨base + 7, by omega⟩ | 11 => ⟨base + 8, by omega⟩
      | 12 => ⟨base + 9, by omega⟩ | 13 => ⟨base + 10, by omega⟩ | _ => ⟨base + 11, by omega⟩
    ∀ c ∈ cell1ExtClauses, mapClause f1 c ∈ (adderExtBlock ω).clauses := by
  intro N vx vy base vci f1 c hc
  have hcd : adderCellDefs ω j =
      [ .andGate ⟨vx, true⟩ ⟨vy, true⟩
      , .andGate ⟨vx, false⟩ ⟨vy, false⟩
      , .andGate ⟨⟨base + 0, by omega⟩, false⟩ ⟨⟨base + 1, by omega⟩, false⟩
      , .andGate ⟨⟨base + 2, by omega⟩, true⟩ ⟨vci, true⟩
      , .andGate ⟨⟨base + 2, by omega⟩, false⟩ ⟨vci, false⟩
      , .andGate ⟨⟨base + 3, by omega⟩, false⟩ ⟨⟨base + 4, by omega⟩, false⟩
      , .andGate ⟨vx, true⟩ ⟨⟨base + 5, by omega⟩, true⟩
      , .andGate ⟨vx, true⟩ ⟨vci, true⟩
      , .andGate ⟨⟨base + 5, by omega⟩, true⟩ ⟨vci, true⟩
      , .andGate ⟨⟨base + 6, by omega⟩, false⟩ ⟨⟨base + 7, by omega⟩, false⟩
      , .andGate ⟨⟨base + 9, by omega⟩, true⟩ ⟨⟨base + 8, by omega⟩, false⟩
      , .copyLit ⟨⟨base + 10, by omega⟩, false⟩ ] := by
    dsimp only [adderCellDefs]; rw [dite_eq_right hj0]
  simp only [cell1ExtClauses, List.mem_append] at hc
  rcases hc with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · simp only [ERExtKind.clauses, Lit.neg, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;>
      exact hg 0 (by omega) _ (by simp [hcd, ERExtKind.clauses, Lit.neg, mapClause, f1, base])
  · simp only [ERExtKind.clauses, Lit.neg, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;>
      exact hg 1 (by omega) _ (by simp [hcd, ERExtKind.clauses, Lit.neg, mapClause, f1, base])
  · simp only [ERExtKind.clauses, Lit.neg, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;>
      exact hg 2 (by omega) _ (by simp [hcd, ERExtKind.clauses, Lit.neg, mapClause, f1, base])
  · simp only [ERExtKind.clauses, Lit.neg, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;>
      exact hg 3 (by omega) _ (by simp [hcd, ERExtKind.clauses, Lit.neg, mapClause, f1, base])
  · simp only [ERExtKind.clauses, Lit.neg, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;>
      exact hg 4 (by omega) _ (by simp [hcd, ERExtKind.clauses, Lit.neg, mapClause, f1, base])
  · simp only [ERExtKind.clauses, Lit.neg, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;>
      exact hg 5 (by omega) _ (by simp [hcd, ERExtKind.clauses, Lit.neg, mapClause, f1, base])
  · simp only [ERExtKind.clauses, Lit.neg, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;>
      exact hg 6 (by omega) _ (by simp [hcd, ERExtKind.clauses, Lit.neg, mapClause, f1, base])
  · simp only [ERExtKind.clauses, Lit.neg, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;>
      exact hg 7 (by omega) _ (by simp [hcd, ERExtKind.clauses, Lit.neg, mapClause, f1, base])
  · simp only [ERExtKind.clauses, Lit.neg, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;>
      exact hg 8 (by omega) _ (by simp [hcd, ERExtKind.clauses, Lit.neg, mapClause, f1, base])
  · simp only [ERExtKind.clauses, Lit.neg, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;>
      exact hg 9 (by omega) _ (by simp [hcd, ERExtKind.clauses, Lit.neg, mapClause, f1, base])
  · simp only [ERExtKind.clauses, Lit.neg, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;>
      exact hg 10 (by omega) _ (by simp [hcd, ERExtKind.clauses, Lit.neg, mapClause, f1, base])
  · simp only [ERExtKind.clauses, Lit.neg, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;>
      exact hg 11 (by omega) _ (by simp [hcd, ERExtKind.clauses, Lit.neg, mapClause, f1, base])

private theorem adderTopClauses_of_eq_zero {n : Nat} (hn : n = 0) :
    adderTopClauses n = [[⟨adderZ n ⟨n, by omega⟩, true⟩]] := by
  subst hn; rfl

private theorem adderTopClauses_of_ne_zero {n : Nat} (hn : n ≠ 0) :
    adderTopClauses n =
      [[⟨adderZ n ⟨n, by omega⟩, true⟩, ⟨adderC n ⟨n - 1, by omega⟩, true⟩],
       [⟨adderZ n ⟨n, by omega⟩, false⟩, ⟨adderC n ⟨n - 1, by omega⟩, false⟩]] := by
  cases n with | zero => omega | succ _ => rfl

/-- Cutting Planes derivations of the `dClause` and `dBack` disjunction-OR clauses from
`(adderExtBlock ω).clauses`. -/
private theorem adderExtBlock_d_derivs {n k : Nat} (ω : Fin n → Fin (n + k))
    (hmem : ∀ (idx : Nat) (_hidx : idx < 13 * n + 3) (d : ERExtKind (n + k + (13 * n + 3)))
      (v : Fin (n + k + (13 * n + 3))),
      (adderExtBlock ω).defs[idx]? = some d → v.val = n + k + idx →
      ∀ c ∈ d.clauses v, c ∈ (adderExtBlock ω).clauses)
    (hget_or : ∀ i : Fin n, (adderExtBlock ω).defs[12 * n + 1 + i.val]? = some (
      if hi : i.val = 0 then .copyLit ⟨⟨n + k + 12 * 0 + 5, by omega⟩, false⟩
      else .andGate ⟨⟨n + k + 12 * n + i.val, by omega⟩, true⟩
                    ⟨⟨n + k + 12 * i.val + 5, by omega⟩, false⟩))
    (hget_d : (adderExtBlock ω).defs[13 * n + 1]? = some (if _hn : n = 0 then .constBit false
      else .copyLit ⟨⟨n + k + 12 * n + n, by omega⟩, false⟩)) :
    let N := n + k + (13 * n + 3)
    let F := cnfToPB (adderExtBlock ω).clauses
    let dM : Fin N := ⟨n + k + 13 * n + 1, by omega⟩
    let zM (i : Fin n) : Fin N := ⟨n + k + 12 * i.val + 5, by omega⟩
    let dClN : Clause N := ⟨dM, false⟩ :: (List.finRange n).map (fun i => ⟨zM i, true⟩)
    let dBkN : CNF N := (List.finRange n).map (fun i => [⟨zM i, false⟩, ⟨dM, true⟩])
    (∃ d : CPDeriv F [clauseToCPLineq dClN], d.steps.length ≤ 4 * n + 4) ∧
    (∃ d : CPDeriv F (cnfToPB dBkN), d.steps.length ≤ n * (3 * n + 4)) := by
  intro N F dM zM dClN dBkN
  let orM (i : Fin n) : Fin N := ⟨n + k + 12 * n + 1 + i.val, by omega⟩
  have hcl_F : ∀ c ∈ (adderExtBlock ω).clauses, clauseToCPLineq c ∈ F :=
    fun c hc => List.mem_map.mpr ⟨c, hc, rfl⟩
  have hscale1 : ∀ X : CPLineq N, X.scale 1 = X := fun X =>
    cpLineq_ext (fun _ => by simp [CPLineq.scale]) (by simp [CPLineq.scale])
  constructor
  · by_cases hn0 : n = 0
    · have hfn : List.finRange n = [] := List.length_eq_zero_iff.mp (by rw [List.length_finRange]; exact hn0)
      have hdcl0 : dClN = [⟨dM, false⟩] := by dsimp only [dClN]; rw [hfn]; rfl
      have hgd := hget_d; rw [dite_eq_left hn0] at hgd
      have h1 : [⟨dM, false⟩] ∈ (adderExtBlock ω).clauses :=
        hmem (13 * n + 1) (by omega) _ dM hgd (by dsimp [dM]; omega) _ (by simp [ERExtKind.clauses])
      rw [hdcl0]
      exact ⟨cpDerivOfMem F _ (hcl_F _ h1), by simp [cpDerivOfMem]⟩
    · let r := n - 1
      have hr1 : r + 1 = n := by omega
      let prefIneq (m : Nat) (hm : m ≤ r) : CPLineq N :=
        { coeffs := fun u => (if orM ⟨m, by omega⟩ == u then 1 else 0) +
            intSum (List.finRange (m + 1)) (fun i => if zM ⟨i.val, by omega⟩ == u then 1 else 0)
          rhs := 1 }
      have hpref : ∀ m (hm : m ≤ r), ∃ d : CPDeriv F [prefIneq m hm], d.steps.length ≤ 3 * m + 1 := by
        intro m; induction m with
        | zero =>
            intro _
            have hgor0 := hget_or ⟨0, by omega⟩
            have hc : [⟨zM ⟨0, by omega⟩, true⟩, ⟨orM ⟨0, by omega⟩, true⟩] ∈ (adderExtBlock ω).clauses :=
              hmem (12 * n + 1) (by omega) _ (orM ⟨0, by omega⟩) hgor0 (by dsimp [orM]; omega) _
                (by simp [ERExtKind.clauses, Lit.neg, zM])
            have heq : [clauseToCPLineq [⟨zM ⟨0, by omega⟩, true⟩, ⟨orM ⟨0, by omega⟩, true⟩]] =
                [prefIneq 0 (Nat.zero_le r)] :=
              congrArg (· :: []) (cpLineq_ext (fun u => by
                dsimp only [clauseToCPLineq, prefIneq]
                rw [intSum_cons, intSum_cons, intSum_nil, List.finRange_succ, List.finRange_zero,
                  List.map_nil, intSum_cons, intSum_nil]
                simp only [↓reduceIte, Fin.val_zero]; split_ifs <;> omega)
                (by dsimp only [clauseToCPLineq, prefIneq]; simp [intSum_cons, intSum_nil]))
            exact ⟨cpDerivCastTarget heq (cpDerivOfMem F _ (hcl_F _ hc)),
              by rw [cpDerivCastTarget_steps_length]; simp [cpDerivOfMem]⟩
        | succ m' ih =>
            intro hm; obtain ⟨dPrev, hdPrev⟩ := ih (by omega)
            have hgor := hget_or ⟨m' + 1, by omega⟩
            have hc : [⟨orM ⟨m', by omega⟩, false⟩, ⟨zM ⟨m' + 1, by omega⟩, true⟩,
                ⟨orM ⟨m' + 1, by omega⟩, true⟩] ∈ (adderExtBlock ω).clauses :=
              hmem (12 * n + 1 + (m' + 1)) (by omega) _ (orM ⟨m' + 1, by omega⟩) hgor
                (by dsimp [orM]; omega) _ (by
                  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
                    ERExtKind.clauses, Lit.neg, Bool.not_true, Bool.not_false, List.mem_cons]
                  left; congr 1; congr 1; apply Fin.ext; dsimp [orM]; omega)
            have heq : [(prefIneq m' (by omega)).add ((clauseToCPLineq [⟨orM ⟨m', by omega⟩, false⟩,
                ⟨zM ⟨m' + 1, by omega⟩, true⟩, ⟨orM ⟨m' + 1, by omega⟩, true⟩]).scale 1)] = [prefIneq (m' + 1) hm] := by
              rw [hscale1]; refine congrArg (· :: []) (cpLineq_ext (fun u => ?_) (by
                dsimp only [CPLineq.add, prefIneq, clauseToCPLineq]; simp [intSum_cons, intSum_nil]))
              dsimp only [CPLineq.add, prefIneq, clauseToCPLineq]
              rw [intSum_cons, intSum_cons, intSum_cons, intSum_nil]
              conv_rhs => rw [List.finRange_succ_last, intSum_append, intSum_map, intSum_cons, intSum_nil]
              simp only [Fin.val_castSucc, Fin.val_last, ↓reduceIte, Bool.false_eq_true]
              split_ifs <;> omega
            refine ⟨cpDerivCastTarget heq (cpDerivAddScaled dPrev (cpDerivOfMem F _ (hcl_F _ hc)) 1), ?_⟩
            rw [cpDerivCastTarget_steps_length, cpDerivAddScaled_steps_length]
            simp only [cpDerivOfMem, List.length_singleton]; omega
      obtain ⟨dR, hdR⟩ := hpref r (Nat.le_refl _)
      have hgd := hget_d; rw [dite_eq_right hn0] at hgd
      have hd_ax : [⟨dM, false⟩, ⟨orM ⟨r, by omega⟩, false⟩] ∈ (adderExtBlock ω).clauses :=
        hmem (13 * n + 1) (by omega) _ dM hgd (by dsimp [dM]; omega) _ (by
          simp only [ERExtKind.clauses, List.mem_cons]
          right; left; congr 2; congr 1; apply Fin.ext; dsimp [orM]; omega)
      have heq : [(prefIneq r (Nat.le_refl _)).add
          ((clauseToCPLineq [⟨dM, false⟩, ⟨orM ⟨r, by omega⟩, false⟩]).scale 1)] =
          [clauseToCPLineq dClN] := by
        rw [hscale1]; refine congrArg (· :: []) (cpLineq_ext (fun u => ?_) ?_)
        · dsimp only [CPLineq.add, prefIneq, clauseToCPLineq, dClN]
          rw [intSum_cons, intSum_cons, intSum_nil, intSum_cons, intSum_map]
          have hsum_eq : intSum (List.finRange (r + 1)) (fun i => if zM ⟨i.val, by omega⟩ == u then 1 else 0) =
              intSum (List.finRange n) (fun i => if zM i == u then 1 else 0) := by
            have hmap : List.finRange (r + 1) = (List.finRange n).map (fun i => ⟨i.val, by omega⟩) := by
              refine List.ext_getElem (by simp; omega) fun idx h1 h2 => ?_
              apply Fin.ext; simp
            rw [hmap, intSum_map]
          rw [hsum_eq]; simp only [↓reduceIte, Bool.false_eq_true]; split_ifs <;> omega
        · dsimp only [CPLineq.add, prefIneq, clauseToCPLineq, dClN]
          rw [intSum_cons, intSum_cons, intSum_nil, intSum_cons, intSum_map]
          have hz0 : intSum (List.finRange n) (fun x : Fin n =>
              if ({ var := zM x, sign := true } : Lit N).sign then (0 : Int) else 1) = 0 :=
            intSum_zero_of_all_loc fun _ _ => rfl
          rw [hz0]; simp
      refine ⟨cpDerivCastTarget heq (cpDerivAddScaled dR (cpDerivOfMem F _ (hcl_F _ hd_ax)) 1), ?_⟩
      rw [cpDerivCastTarget_steps_length, cpDerivAddScaled_steps_length]
      simp only [cpDerivOfMem, List.length_singleton]; omega
  · have hone : ∀ i : Fin n, ∃ d : CPDeriv F [clauseToCPLineq [⟨zM i, false⟩, ⟨dM, true⟩]],
        d.steps.length ≤ 3 * n + 4 := by
      intro i
      have hclimb : ∀ t (ht : i.val + t < n),
          ∃ d : CPDeriv F [clauseToCPLineq [⟨orM ⟨i.val + t, ht⟩, false⟩, ⟨zM i, false⟩]],
            d.steps.length ≤ 3 * t + 1 := by
        intro t; induction t with
        | zero =>
            intro ht
            have hc : [⟨orM ⟨i.val, ht⟩, false⟩, ⟨zM i, false⟩] ∈ (adderExtBlock ω).clauses := by
              have h := hmem (12 * n + 1 + i.val) (by omega) _ (orM ⟨i.val, ht⟩) (hget_or i)
                (by dsimp [orM]; omega)
              by_cases hi0 : i.val = 0
              · exact h _ (by
                  simp only [hi0, ↓reduceDIte, ERExtKind.clauses, List.mem_cons]
                  right; left; congr 2; congr 1; apply Fin.ext; dsimp [zM]; omega)
              · exact h _ (by
                  simp only [hi0, ↓reduceDIte, ERExtKind.clauses, List.mem_cons]
                  right; right; left; rfl)
            exact ⟨cpDerivOfMem F _ (hcl_F _ hc), by simp [cpDerivOfMem]⟩
        | succ t' ih =>
            intro ht; obtain ⟨dPrev, hdPrev⟩ := ih (by omega)
            have hax : [⟨orM ⟨i.val + (t' + 1), ht⟩, false⟩, ⟨orM ⟨i.val + t', by omega⟩, true⟩] ∈
                (adderExtBlock ω).clauses :=
              hmem (12 * n + 1 + (i.val + t' + 1)) (by omega) _ (orM ⟨i.val + (t' + 1), ht⟩)
                (hget_or ⟨i.val + t' + 1, by omega⟩) (by dsimp [orM]; omega) _ (by
                  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
                    ERExtKind.clauses, List.mem_cons]
                  right; left; congr 2; congr 1; apply Fin.ext; dsimp [orM]; omega)
            have heq : [(clauseToCPLineq [⟨orM ⟨i.val + t', by omega⟩, false⟩, ⟨zM i, false⟩]).add
                ((clauseToCPLineq [⟨orM ⟨i.val + (t' + 1), ht⟩, false⟩, ⟨orM ⟨i.val + t', by omega⟩, true⟩]).scale 1)] =
                [clauseToCPLineq [⟨orM ⟨i.val + (t' + 1), ht⟩, false⟩, ⟨zM i, false⟩]] := by
              rw [hscale1]; exact congrArg (· :: []) (cpLineq_ext
                (fun _ => by
                  dsimp only [CPLineq.add, clauseToCPLineq]
                  simp only [intSum_cons, intSum_nil, ↓reduceIte, Bool.false_eq_true]
                  split_ifs <;> omega)
                (by dsimp only [CPLineq.add, clauseToCPLineq]; simp [intSum_cons, intSum_nil]))
            refine ⟨cpDerivCastTarget heq (cpDerivAddScaled dPrev (cpDerivOfMem F _ (hcl_F _ hax)) 1), ?_⟩
            rw [cpDerivCastTarget_steps_length, cpDerivAddScaled_steps_length]
            simp only [cpDerivOfMem, List.length_singleton]; omega
      obtain ⟨dTop, hdTop⟩ := hclimb (n - 1 - i.val) (by omega)
      have hlast_eq : (⟨i.val + (n - 1 - i.val), by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hn0 : n ≠ 0 := by omega
      have hgd := hget_d; rw [dite_eq_right hn0] at hgd
      have haxD : [⟨orM ⟨n - 1, by omega⟩, true⟩, ⟨dM, true⟩] ∈ (adderExtBlock ω).clauses :=
        hmem (13 * n + 1) (by omega) _ dM hgd (by dsimp [dM]; omega) _ (by
          simp only [ERExtKind.clauses, Lit.neg, Bool.not_false, List.mem_cons]
          left; congr 1; congr 1; apply Fin.ext; dsimp [orM]; omega)
      have heq : [(clauseToCPLineq [⟨orM ⟨n - 1, by omega⟩, false⟩, ⟨zM i, false⟩]).add
          ((clauseToCPLineq [⟨orM ⟨n - 1, by omega⟩, true⟩, ⟨dM, true⟩]).scale 1)] =
          [clauseToCPLineq [⟨zM i, false⟩, ⟨dM, true⟩]] := by
        rw [hscale1]; exact congrArg (· :: []) (cpLineq_ext
          (fun _ => by
            dsimp only [CPLineq.add, clauseToCPLineq]
            simp only [intSum_cons, intSum_nil, ↓reduceIte, Bool.false_eq_true]
            split_ifs <;> omega)
          (by dsimp only [CPLineq.add, clauseToCPLineq]; simp [intSum_cons, intSum_nil]))
      have hcast : ∀ {a b : Fin n} (h : a = b) (p : CPDeriv F [clauseToCPLineq [⟨orM a, false⟩, ⟨zM i, false⟩]]),
          (h ▸ p).steps.length = p.steps.length := by intro _ _ h _; cases h; rfl
      refine ⟨cpDerivCastTarget heq (cpDerivAddScaled (hlast_eq ▸ dTop) (cpDerivOfMem F _ (hcl_F _ haxD)) 1), ?_⟩
      rw [cpDerivCastTarget_steps_length, cpDerivAddScaled_steps_length, hcast]
      simp only [cpDerivOfMem, List.length_singleton]; omega
    have hloop : ∀ xs : List (Fin n), ∃ d : CPDeriv F (cnfToPB (xs.map fun i => [⟨zM i, false⟩, ⟨dM, true⟩])),
        d.steps.length ≤ xs.length * (3 * n + 4) := by
      intro xs; induction xs with
      | nil => exact ⟨CPDeriv.empty F, by simp [CPDeriv.empty]⟩
      | cons j r ih =>
          obtain ⟨d1, hd1⟩ := hone j; obtain ⟨d2, hd2⟩ := ih
          refine ⟨d1.combine d2, ?_⟩
          dsimp only [CPDeriv.combine]
          rw [List.length_append, List.length_map, List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
    obtain ⟨dAll, hdAll⟩ := hloop (List.finRange n); rw [List.length_finRange] at hdAll; exact ⟨dAll, hdAll⟩

/-- Compile `(adderExtBlock ω).clauses` into Cutting Planes derivations of every clause of
`substLexLeDefsCNF ω` (mapped via `adderVarMap`) in polynomial size. -/
theorem adderExtBlock_cpDeriv_substLexLeDefs {n k : Nat} (ω : Fin n → Fin (n + k)) :
    ∃ d : CPDeriv (cnfToPB (adderExtBlock ω).clauses)
        (cnfToPB (mapCNF (adderVarMap n k) (substLexLeDefsCNF ω))),
      d.steps.length ≤ (n + 1) * (90 * (6 * (n + k + (13 * n + 3)) + 4) + 6 * n + 20) := by
  let N := n + k + (13 * n + 3)
  let B := adderExtBlock ω
  let F := cnfToPB B.clauses
  have hmem_at : ∀ (idx : Nat) (hidx : idx < 13 * n + 3) (d : ERExtKind N),
      B.defs[idx]? = some d → ∀ c ∈ d.clauses ⟨n + k + idx, by omega⟩, c ∈ B.clauses :=
    fun idx hidx d hget => extBlock_clauses_at B idx hidx d hget
  have hcell_len : ∀ j : Fin n, (adderCellDefs ω j).length = 12 := fun j => by
    dsimp only [adderCellDefs]; split_ifs <;> rfl
  have hflat_len : ∀ xs : List (Fin n), (xs.flatMap (adderCellDefs ω)).length = 12 * xs.length := by
    intro xs; induction xs with
    | nil => rfl
    | cons x r ih => simp [List.flatMap_cons, hcell_len x, ih]; omega
  have hcells_len : ((List.finRange n).flatMap (adderCellDefs ω)).length = 12 * n := by
    rw [hflat_len, List.length_finRange]
  have hget_cell : ∀ (j : Fin n) (off : Nat) (hoff : off < 12),
      B.defs[12 * j.val + off]? = (let cs := adderCellDefs ω j; cs[off]?) := by
    intro j off hoff; dsimp only [B, adderExtBlock, adderExtDefs]
    rw [List.getElem?_append_left (by simp only [List.length_append, hcells_len]; omega),
      List.getElem?_append_left (by simp only [List.length_append, hcells_len]; omega),
      List.getElem?_append_left (by rw [hcells_len]; omega)]
    have hsp : List.finRange n =
        (List.finRange n).take j.val ++ [j] ++ (List.finRange n).drop (j.val + 1) := by
      have h1 := (List.take_append_drop j.val (List.finRange n)).symm
      have h2 : (List.finRange n).drop j.val = j :: (List.finRange n).drop (j.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [j.isLt])]; simp
      conv_lhs => rw [h1, h2]
      simp [List.append_assoc]
    conv_lhs => rw [hsp, List.flatMap_append, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    have hl1 : (((List.finRange n).take j.val).flatMap (adderCellDefs ω)).length = 12 * j.val := by
      rw [hflat_len, List.length_take, List.length_finRange]; omega
    rw [List.getElem?_append_left (by rw [List.length_append, hl1, hcell_len j]; omega),
      List.getElem?_append_right (by rw [hl1]; omega), hl1, Nat.add_sub_cancel_left]
  let mapIdx : Fin (4 * n + 1 + 2) → Fin (n + k + (2 * n + 3)) := fun v =>
    if h1 : v.val < n then ⟨v.val, by omega⟩
    else if h2 : v.val < 2 * n then ⟨(ω ⟨v.val - n, by omega⟩).val, by omega⟩
    else ⟨n + k + (v.val - 2 * n), by omega⟩
  let swapRev : Fin (4 * n + 1) → Fin (4 * n + 1 + 2) := fun v =>
    if h1 : v.val < n then ⟨n + (n - 1 - v.val), by omega⟩
    else if h2 : v.val < 2 * n then ⟨n - 1 - (v.val - n), by omega⟩
    else ⟨v.val, by omega⟩
  let fTot : Fin (4 * n + 1) → Fin N := fun v => adderVarMap n k (mapIdx (swapRev v))
  let fIdx : Fin (4 * n + 1 + 2) → Fin N := fun v => adderVarMap n k (mapIdx v)
  let zRM : Fin N := ⟨n + k + 12 * n, by omega⟩
  let dM : Fin N := ⟨n + k + 13 * n + 1, by omega⟩
  let wM : Fin N := ⟨n + k + 13 * n + 2, by omega⟩
  let zM (i : Fin n) : Fin N := ⟨n + k + 12 * i.val + 5, by omega⟩
  let orM (i : Fin n) : Fin N := ⟨n + k + 12 * n + 1 + i.val, by omega⟩
  -- 1. Bit-adder cells via `cell0DAGResDeriv` / `cell1DAGResDeriv` + `dagResDeriv_to_cpDeriv`
  have hcell_dag : ∀ j : Fin n,
      ∃ d : DAGResDeriv B.clauses (mapCNF fTot (bitEqClauses (adderX n j) (adderY n j)
        (adderZ n ⟨j.val, by omega⟩) (adderC n j)
        (if h : j.val = 0 then none else some (adderC n ⟨j.val - 1, by omega⟩)))),
        d.steps.length ≤ 72 := by
    intro j
    let vx : Fin N := ⟨(ω ⟨n - 1 - j.val, by omega⟩).val, by omega⟩
    let vy : Fin N := ⟨n - 1 - j.val, by omega⟩
    let base := n + k + 12 * j.val
    have hfx : fTot (adderX n j) = vx := by
      have h1 : swapRev (adderX n j) = ⟨n + (n - 1 - j.val), by omega⟩ := by
        apply Fin.ext; dsimp only [swapRev, adderX]; rw [dite_eq_left j.isLt]
      have h2 : mapIdx (swapRev (adderX n j)) = ⟨(ω ⟨n - 1 - j.val, by omega⟩).val, by omega⟩ := by
        rw [h1]; apply Fin.ext; dsimp only [mapIdx]
        rw [dite_eq_right (by omega), dite_eq_left (by omega)]; dsimp only
        congr 2; apply Fin.ext; dsimp only; omega
      dsimp only [fTot]; rw [h2]; apply Fin.ext; dsimp only [adderVarMap, vx]
      rw [dite_eq_left (ω ⟨n - 1 - j.val, by omega⟩).isLt]
    have hfy : fTot (adderY n j) = vy := by
      have h1 : swapRev (adderY n j) = ⟨n - 1 - j.val, by omega⟩ := by
        apply Fin.ext; dsimp only [swapRev, adderY]
        rw [dite_eq_right (by omega), dite_eq_left (by omega)]; dsimp only; omega
      have h2 : mapIdx (swapRev (adderY n j)) = ⟨n - 1 - j.val, by omega⟩ := by
        rw [h1]; apply Fin.ext; dsimp only [mapIdx]; rw [dite_eq_left (by omega)]
      dsimp only [fTot]; rw [h2]; apply Fin.ext; dsimp only [adderVarMap, vy]; rw [dite_eq_left (by omega)]
    have hfz : fTot (adderZ n ⟨j.val, by omega⟩) = ⟨base + 5, by omega⟩ := by
      have h1 : swapRev (adderZ n ⟨j.val, by omega⟩) = ⟨2 * n + j.val, by omega⟩ := by
        apply Fin.ext; dsimp only [swapRev, adderZ]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      have h2 : mapIdx (swapRev (adderZ n ⟨j.val, by omega⟩)) = ⟨n + k + j.val, by omega⟩ := by
        rw [h1]; apply Fin.ext; dsimp only [mapIdx]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]; dsimp only; omega
      dsimp only [fTot]; rw [h2]; apply Fin.ext; dsimp only [adderVarMap, base]
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]; dsimp only; omega
    have hfc : fTot (adderC n j) = ⟨base + 11, by omega⟩ := by
      have h1 : swapRev (adderC n j) = ⟨3 * n + 1 + j.val, by omega⟩ := by
        apply Fin.ext; dsimp only [swapRev, adderC]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      have h2 : mapIdx (swapRev (adderC n j)) = ⟨n + k + (n + 1 + j.val), by omega⟩ := by
        rw [h1]; apply Fin.ext; dsimp only [mapIdx]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]; dsimp only; omega
      dsimp only [fTot]; rw [h2]; apply Fin.ext; dsimp only [adderVarMap, base]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_left (by omega)]; dsimp only; omega
    have hcast : ∀ {G₁ G₂ : CNF N} (h : G₁ = G₂) (p : DAGResDeriv B.clauses G₁),
        (h ▸ p).steps.length = p.steps.length := by intro _ _ h _; cases h; rfl
    have hg : ∀ off (ho : off < 12),
        let cs := adderCellDefs ω j
        ∀ cl ∈ (cs[off]'(by rw [hcell_len]; exact ho)).clauses ⟨base + off, by omega⟩, cl ∈ B.clauses := by
      intro off ho
      have hEqv : (⟨n + k + (12 * j.val + off), by omega⟩ : Fin N) = ⟨base + off, by omega⟩ :=
        Fin.ext (by dsimp [base]; omega)
      rw [← hEqv]
      exact hmem_at (12 * j.val + off) (by omega) _ (by
        rw [hget_cell j off ho]; exact List.getElem?_eq_getElem (by rw [hcell_len]; exact ho))
    by_cases hj0 : j.val = 0
    · rw [dite_eq_left hj0]
      let f0 : Fin 6 → Fin N := fun u => match u.val with
        | 0 => vx | 1 => vy | 2 => ⟨base + 3, by omega⟩ | 3 => ⟨base + 4, by omega⟩
        | 4 => ⟨base + 5, by omega⟩ | _ => ⟨base + 11, by omega⟩
      have hprem0 : ∀ c ∈ cell0ExtClauses, mapClause f0 c ∈ B.clauses := by
        intro c hc
        simp only [cell0ExtClauses, List.mem_append] at hc
        rcases hc with ((h | h) | h) | h
        · simp only [ERExtKind.clauses, Lit.neg, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl <;>
            exact hg 3 (by omega) _
              (by simp [adderCellDefs, hj0, ERExtKind.clauses, Lit.neg, mapClause, f0, vx, vy, base])
        · simp only [ERExtKind.clauses, Lit.neg, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl <;>
            exact hg 4 (by omega) _
              (by simp [adderCellDefs, hj0, ERExtKind.clauses, Lit.neg, mapClause, f0, vx, vy, base])
        · simp only [ERExtKind.clauses, Lit.neg, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl <;>
            exact hg 5 (by omega) _
              (by simp [adderCellDefs, hj0, ERExtKind.clauses, Lit.neg, mapClause, f0, vx, vy, base])
        · simp only [ERExtKind.clauses, Lit.neg, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl <;>
            exact hg 11 (by omega) _
              (by simp [adderCellDefs, hj0, ERExtKind.clauses, Lit.neg, mapClause, f0, vx, vy, base])
      have htgt0 : mapCNF f0 (bitEqClauses 0 1 4 5 none) =
          mapCNF fTot (bitEqClauses (adderX n j) (adderY n j) (adderZ n ⟨j.val, by omega⟩) (adderC n j) none) := by
        simp [bitEqClauses, mapCNF, mapClause, f0, hfx, hfy, hfz, hfc]
      refine ⟨htgt0 ▸ cell0DAGResDeriv.mapVars f0 hprem0, ?_⟩
      rw [hcast]; simp [DAGResDeriv.mapVars, cell0DAGResDeriv, cell0ExtClauses, ERExtKind.clauses]
    · rw [dite_eq_right hj0]
      let vci : Fin N := ⟨n + k + 12 * (j.val - 1) + 11, by omega⟩
      have hfci : fTot (adderC n ⟨j.val - 1, by omega⟩) = vci := by
        have h1 : swapRev (adderC n ⟨j.val - 1, by omega⟩) = ⟨3 * n + 1 + (j.val - 1), by omega⟩ := by
          apply Fin.ext; dsimp only [swapRev, adderC]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        have h2 : mapIdx (swapRev (adderC n ⟨j.val - 1, by omega⟩)) = ⟨n + k + (n + 1 + (j.val - 1)), by omega⟩ := by
          rw [h1]; apply Fin.ext; dsimp only [mapIdx]
          rw [dite_eq_right (by omega), dite_eq_right (by omega)]; dsimp only; omega
        dsimp only [fTot]; rw [h2]; apply Fin.ext; dsimp only [adderVarMap, vci]
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_left (by omega)]; dsimp only; omega
      let f1 : Fin 15 → Fin N := fun u => match u.val with
        | 0 => vx | 1 => vy | 2 => vci
        | 3 => ⟨base + 0, by omega⟩ | 4 => ⟨base + 1, by omega⟩ | 5 => ⟨base + 2, by omega⟩
        | 6 => ⟨base + 3, by omega⟩ | 7 => ⟨base + 4, by omega⟩ | 8 => ⟨base + 5, by omega⟩
        | 9 => ⟨base + 6, by omega⟩ | 10 => ⟨base + 7, by omega⟩ | 11 => ⟨base + 8, by omega⟩
        | 12 => ⟨base + 9, by omega⟩ | 13 => ⟨base + 10, by omega⟩ | _ => ⟨base + 11, by omega⟩
      have hprem1 : ∀ c ∈ cell1ExtClauses, mapClause f1 c ∈ B.clauses :=
        adderExtBlock_cell1_mem ω j hj0 (hcell_len j) hg
      have htgt1 : mapCNF f1 (bitEqClauses 0 1 8 14 (some 2)) =
          mapCNF fTot (bitEqClauses (adderX n j) (adderY n j) (adderZ n ⟨j.val, by omega⟩)
            (adderC n j) (some (adderC n ⟨j.val - 1, by omega⟩))) := by
        simp [bitEqClauses, mapCNF, mapClause, f1, hfx, hfy, hfz, hfc, hfci]
      refine ⟨htgt1 ▸ cell1DAGResDeriv.mapVars f1 hprem1, ?_⟩
      rw [hcast]; simp [DAGResDeriv.mapVars, cell1DAGResDeriv, cell1ExtClauses, ERExtKind.clauses]
  have hallCells : ∀ xs : List (Fin n),
      ∃ d : DAGResDeriv B.clauses (mapCNF fTot (xs.flatMap fun i =>
        bitEqClauses (adderX n i) (adderY n i) (adderZ n ⟨i.val, by omega⟩) (adderC n i)
          (if h : i.val = 0 then none else some (adderC n ⟨i.val - 1, by omega⟩)))),
        d.steps.length ≤ 72 * xs.length := by
    intro xs; induction xs with
    | nil => exact ⟨⟨[], rfl, [], rfl, fun _ h => by simp [mapCNF] at h⟩, by simp⟩
    | cons j rest ih =>
        obtain ⟨d1, hd1⟩ := hcell_dag j; obtain ⟨d2, hd2⟩ := ih
        have heq : mapCNF fTot (bitEqClauses (adderX n j) (adderY n j) (adderZ n ⟨j.val, by omega⟩) (adderC n j)
            (if h : j.val = 0 then none else some (adderC n ⟨j.val - 1, by omega⟩))) ++
          mapCNF fTot (rest.flatMap fun i => bitEqClauses (adderX n i) (adderY n i)
            (adderZ n ⟨i.val, by omega⟩) (adderC n i)
            (if h : i.val = 0 then none else some (adderC n ⟨i.val - 1, by omega⟩))) =
          mapCNF fTot ((j :: rest).flatMap fun i => bitEqClauses (adderX n i) (adderY n i)
            (adderZ n ⟨i.val, by omega⟩) (adderC n i)
            (if h : i.val = 0 then none else some (adderC n ⟨i.val - 1, by omega⟩))) := by
          simp [mapCNF, List.flatMap_cons]
        have hcast : ∀ {G₁ G₂ : CNF N} (h : G₁ = G₂) (p : DAGResDeriv B.clauses G₁),
            (h ▸ p).steps.length = p.steps.length := by intro _ _ h _; cases h; rfl
        refine ⟨heq ▸ DAGResDeriv.combine d1 d2, ?_⟩
        rw [hcast]; simp only [DAGResDeriv.combine, List.length_append, List.length_map, List.length_cons]; omega
  obtain ⟨dCellsDag, hdCellsDag⟩ := hallCells (List.finRange n)
  rw [List.length_finRange] at hdCellsDag
  obtain ⟨dCellsCP, hdCellsCP⟩ := dagResDeriv_to_cpDeriv dCellsDag
  have hcells_len_out : (mapCNF fTot ((List.finRange n).flatMap fun i =>
      bitEqClauses (adderX n i) (adderY n i) (adderZ n ⟨i.val, by omega⟩) (adderC n i)
        (if h : i.val = 0 then none else some (adderC n ⟨i.val - 1, by omega⟩)))).length ≤ 14 * n := by
    have h1 := adderDeltaCNF_length_le n; dsimp only [adderDeltaCNF] at h1
    rw [List.length_append] at h1; dsimp only [mapCNF]; rw [List.length_map]
    cases n with
    | zero => simp [adderTopClauses] at h1 ⊢
    | succ r => simp [adderTopClauses] at h1 ⊢; omega
  -- Lookup helpers for `z_n`, `or_i`, `d`, `w`
  have hget_zn : B.defs[12 * n]? = some (if hn : n = 0 then .constBit true
      else .copyLit ⟨⟨n + k + 12 * (n - 1) + 11, by omega⟩, false⟩) := by
    dsimp only [B, adderExtBlock, adderExtDefs]
    rw [List.getElem?_append_left (by simp [hcells_len]),
      List.getElem?_append_left (by simp [hcells_len]),
      List.getElem?_append_right (by rw [hcells_len]), hcells_len, Nat.sub_self]; rfl
  have hget_or : ∀ i : Fin n, B.defs[12 * n + 1 + i.val]? = some (
      if hi : i.val = 0 then .copyLit ⟨⟨n + k + 12 * 0 + 5, by omega⟩, false⟩
      else .andGate ⟨⟨n + k + 12 * n + i.val, by omega⟩, true⟩
                    ⟨⟨n + k + 12 * i.val + 5, by omega⟩, false⟩) := by
    intro i; dsimp only [B, adderExtBlock, adderExtDefs]
    rw [List.getElem?_append_left (by simp [hcells_len]; omega),
      List.getElem?_append_right (by simp [hcells_len])]
    have hsub : 12 * n + 1 + i.val - ((List.finRange n).flatMap (adderCellDefs ω) ++
        [(if hn : n = 0 then ERExtKind.constBit true
          else ERExtKind.copyLit ⟨⟨n + k + 12 * (n - 1) + 11, by omega⟩, false⟩ : ERExtKind N)]).length =
        i.val := by simp [hcells_len]
    rw [hsub, List.getElem?_map, List.getElem?_eq_getElem (by simp [i.isLt]), List.getElem_finRange]; rfl
  have hget_d : B.defs[13 * n + 1]? = some (if hn : n = 0 then .constBit false
      else .copyLit ⟨⟨n + k + 12 * n + n, by omega⟩, false⟩) := by
    dsimp only [B, adderExtBlock, adderExtDefs]
    rw [List.getElem?_append_right (by simp [hcells_len]; omega)]
    have hsub : 13 * n + 1 - (((List.finRange n).flatMap (adderCellDefs ω) ++
        [(if hn : n = 0 then ERExtKind.constBit true
          else ERExtKind.copyLit ⟨⟨n + k + 12 * (n - 1) + 11, by omega⟩, false⟩ : ERExtKind N)]) ++
        (List.finRange n).map (fun i : Fin n =>
          if hi : i.val = 0 then ERExtKind.copyLit ⟨⟨n + k + 12 * 0 + 5, by omega⟩, false⟩
          else ERExtKind.andGate ⟨⟨n + k + 12 * n + i.val, by omega⟩, true⟩
                                 ⟨⟨n + k + 12 * i.val + 5, by omega⟩, false⟩)).length = 0 := by
      simp [hcells_len]; omega
    rw [hsub]; rfl
  have hget_w : B.defs[13 * n + 2]? = some (.andGate ⟨zRM, true⟩ ⟨dM, true⟩) := by
    dsimp only [B, adderExtBlock, adderExtDefs]
    rw [List.getElem?_append_right (by simp [hcells_len]; omega)]
    have hsub : 13 * n + 2 - (((List.finRange n).flatMap (adderCellDefs ω) ++
        [(if hn : n = 0 then ERExtKind.constBit true
          else ERExtKind.copyLit ⟨⟨n + k + 12 * (n - 1) + 11, by omega⟩, false⟩ : ERExtKind N)]) ++
        (List.finRange n).map (fun i : Fin n =>
          if hi : i.val = 0 then ERExtKind.copyLit ⟨⟨n + k + 12 * 0 + 5, by omega⟩, false⟩
          else ERExtKind.andGate ⟨⟨n + k + 12 * n + i.val, by omega⟩, true⟩
                                 ⟨⟨n + k + 12 * i.val + 5, by omega⟩, false⟩)).length = 1 := by
      simp [hcells_len]; omega
    rw [hsub]; rfl
  have hcl_F : ∀ c ∈ B.clauses, clauseToCPLineq c ∈ F := fun c hc => List.mem_map.mpr ⟨c, hc, rfl⟩
  -- 2. `adderTopClauses n`
  have htop_sub : ∀ C ∈ cnfToPB (mapCNF fTot (adderTopClauses n)), C ∈ F := by
    intro C hC
    have hz : fTot (adderZ n ⟨n, by omega⟩) = zRM := by
      have h1' : swapRev (adderZ n ⟨n, by omega⟩) = ⟨2 * n + n, by omega⟩ := by
        apply Fin.ext; dsimp only [swapRev, adderZ]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      have h2' : mapIdx (swapRev (adderZ n ⟨n, by omega⟩)) = ⟨n + k + n, by omega⟩ := by
        rw [h1']; apply Fin.ext; dsimp only [mapIdx]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]; dsimp only; omega
      dsimp only [fTot]; rw [h2']; apply Fin.ext; dsimp only [adderVarMap, zRM]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
    by_cases hn0 : n = 0
    · have h1 : [⟨zRM, true⟩] ∈ B.clauses := by
        have hg0 := hget_zn; rw [dite_eq_left hn0] at hg0
        exact hmem_at (12 * n) (by omega) _ hg0 _ (by simp [ERExtKind.clauses, zRM])
      have heq : mapCNF fTot (adderTopClauses n) = [[⟨zRM, true⟩]] := by
        rw [adderTopClauses_of_eq_zero hn0]; simp [mapCNF, mapClause, hz]
      rw [heq] at hC; simp [cnfToPB] at hC; subst hC; exact hcl_F _ h1
    · let cLast : Fin N := ⟨n + k + 12 * (n - 1) + 11, by omega⟩
      have hgS := hget_zn; rw [dite_eq_right hn0] at hgS
      have h1 : [⟨zRM, false⟩, ⟨cLast, false⟩] ∈ B.clauses :=
        hmem_at (12 * n) (by omega) _ hgS _ (by simp [ERExtKind.clauses, zRM, cLast])
      have h2 : [⟨cLast, true⟩, ⟨zRM, true⟩] ∈ B.clauses :=
        hmem_at (12 * n) (by omega) _ hgS _ (by simp [ERExtKind.clauses, Lit.neg, zRM, cLast])
      have hc : fTot (adderC n ⟨n - 1, by omega⟩) = cLast := by
        have h1' : swapRev (adderC n ⟨n - 1, by omega⟩) = ⟨3 * n + 1 + (n - 1), by omega⟩ := by
          apply Fin.ext; dsimp only [swapRev, adderC]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        have h2' : mapIdx (swapRev (adderC n ⟨n - 1, by omega⟩)) = ⟨n + k + (n + 1 + (n - 1)), by omega⟩ := by
          rw [h1']; apply Fin.ext; dsimp only [mapIdx]
          rw [dite_eq_right (by omega), dite_eq_right (by omega)]; dsimp only; omega
        dsimp only [fTot]; rw [h2']; apply Fin.ext; dsimp only [adderVarMap, cLast]
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_left (by omega)]; dsimp only; omega
      have heq : mapCNF fTot (adderTopClauses n) =
          [[⟨zRM, true⟩, ⟨cLast, true⟩], [⟨zRM, false⟩, ⟨cLast, false⟩]] := by
        rw [adderTopClauses_of_ne_zero hn0]; simp [mapCNF, mapClause, hz, hc]
      rw [heq] at hC; simp only [cnfToPB, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl
      · have hcomm : clauseToCPLineq [⟨zRM, true⟩, ⟨cLast, true⟩] = clauseToCPLineq [⟨cLast, true⟩, ⟨zRM, true⟩] :=
          cpLineq_ext (fun _ => by dsimp only [clauseToCPLineq]; simp only [intSum_cons, intSum_nil]; omega)
            (by dsimp only [clauseToCPLineq]; simp only [intSum_cons, intSum_nil])
        rw [hcomm]; exact hcl_F _ h2
      · exact hcl_F _ h1
  let dTopCP : CPDeriv F (cnfToPB (mapCNF fTot (adderTopClauses n))) := cpDerivOfSub F _ htop_sub
  -- 3. `dClause` & `dBack` via `adderExtBlock_d_derivs`
  have hmem_v : ∀ (idx : Nat) (hidx : idx < 13 * n + 3) (d : ERExtKind N) (v : Fin N),
      B.defs[idx]? = some d → v.val = n + k + idx → ∀ c ∈ d.clauses v, c ∈ B.clauses := by
    intro idx hidx d v hget hv c hc
    have hveq : v = ⟨n + k + idx, by omega⟩ := Fin.ext hv
    rw [hveq] at hc; exact hmem_at idx hidx d hget c hc
  let dClN : Clause N := ⟨dM, false⟩ :: (List.finRange n).map (fun i => ⟨zM i, true⟩)
  let dBkN : CNF N := (List.finRange n).map (fun i => [⟨zM i, false⟩, ⟨dM, true⟩])
  obtain ⟨⟨dC, hdC⟩, ⟨dB, hdB⟩⟩ := adderExtBlock_d_derivs ω hmem_v hget_or hget_d
  -- 4. `wClauses` & final combine
  let wClN : CNF N := [[⟨zRM, false⟩, ⟨dM, false⟩, ⟨wM, true⟩], [⟨wM, false⟩, ⟨zRM, true⟩], [⟨wM, false⟩, ⟨dM, true⟩]]
  let dW : CPDeriv F (cnfToPB wClN) := cpDerivOfSub F _ fun C hC => by
    rcases List.mem_map.mp hC with ⟨c, hc, rfl⟩
    exact hcl_F c (hmem_v (13 * n + 2) (by omega) _ wM hget_w (by dsimp [wM]; omega) c
      (by simpa [wClN, ERExtKind.clauses, Lit.neg] using hc))
  have hf_d : fIdx ⟨4 * n + 1, by omega⟩ = dM := by
    have h1 : mapIdx ⟨4 * n + 1, by omega⟩ = ⟨n + k + (2 * n + 1), by omega⟩ := by
      apply Fin.ext; dsimp only [mapIdx]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]; dsimp only; omega
    dsimp only [fIdx]; rw [h1]; apply Fin.ext; dsimp only [adderVarMap, dM]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_left (by omega)]
  have hf_w : fIdx ⟨4 * n + 2, by omega⟩ = wM := by
    have h1 : mapIdx ⟨4 * n + 2, by omega⟩ = ⟨n + k + (2 * n + 2), by omega⟩ := by
      apply Fin.ext; dsimp only [mapIdx]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]; dsimp only; omega
    dsimp only [fIdx]; rw [h1]; apply Fin.ext; dsimp only [adderVarMap, wM]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_right (by omega)]
  have hf_zr : fIdx ⟨2 * n + n, by omega⟩ = zRM := by
    have h1 : mapIdx ⟨2 * n + n, by omega⟩ = ⟨n + k + n, by omega⟩ := by
      apply Fin.ext; dsimp only [mapIdx]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]; dsimp only; omega
    dsimp only [fIdx]; rw [h1]; apply Fin.ext; dsimp only [adderVarMap, zRM]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
  have hf_z : ∀ i : Fin n, fIdx ⟨2 * n + i.val, by omega⟩ = zM i := fun i => by
    have h1 : mapIdx ⟨2 * n + i.val, by omega⟩ = ⟨n + k + i.val, by omega⟩ := by
      apply Fin.ext; dsimp only [mapIdx]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]; dsimp only; omega
    dsimp only [fIdx]; rw [h1]; apply Fin.ext; dsimp only [adderVarMap, zM]
    rw [dite_eq_right (by omega), dite_eq_left (by omega)]; dsimp only; omega
  have hEq : cnfToPB (mapCNF fTot ((List.finRange n).flatMap fun i =>
        bitEqClauses (adderX n i) (adderY n i) (adderZ n ⟨i.val, by omega⟩) (adderC n i)
          (if h : i.val = 0 then none else some (adderC n ⟨i.val - 1, by omega⟩)))) ++
      cnfToPB (mapCNF fTot (adderTopClauses n)) ++ ([clauseToCPLineq dClN] ++ cnfToPB dBkN) ++ cnfToPB wClN =
      cnfToPB (mapCNF (adderVarMap n k) (substLexLeDefsCNF ω)) := by
    have hcomp1 : (mapClause (adderVarMap n k) ∘ mapClause mapIdx) ∘ mapClause swapRev = mapClause fTot := by
      funext cl; dsimp only [Function.comp, mapClause, fTot]; simp [List.map_map]
    have hcomp2 : mapClause (adderVarMap n k) ∘ mapClause mapIdx = mapClause fIdx := by
      funext cl; dsimp only [Function.comp, mapClause, fIdx]; simp [List.map_map]
    have hcnfeq : mapCNF fTot ((List.finRange n).flatMap fun i =>
        bitEqClauses (adderX n i) (adderY n i) (adderZ n ⟨i.val, by omega⟩) (adderC n i)
          (if h : i.val = 0 then none else some (adderC n ⟨i.val - 1, by omega⟩))) ++
      mapCNF fTot (adderTopClauses n) ++ (dClN :: dBkN) ++ wClN =
      mapCNF (adderVarMap n k) (substLexLeDefsCNF ω) := by
      dsimp only [substLexLeDefsCNF, adderDeltaCNF, mapCNF]
      simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
      have h1 : adderVarMap n k (mapIdx ⟨2 * n + n, by omega⟩) = zRM := hf_zr
      have h2 : adderVarMap n k (mapIdx ⟨4 * n + 1, by omega⟩) = dM := hf_d
      have h3 : adderVarMap n k (mapIdx ⟨4 * n + 2, by omega⟩) = wM := hf_w
      have hz' : ∀ i : Fin n, adderVarMap n k (mapIdx ⟨2 * n + i.val, by omega⟩) = zM i := hf_z
      dsimp only [mapIdx] at h1 h2 h3 hz'
      congr 1
      · congr 1
        · congr 1
          · exact List.map_congr_left fun c _ => by
              dsimp only [Function.comp, mapClause, fTot, mapIdx, swapRev]; simp only [List.map_map]; rfl
          · exact List.map_congr_left fun c _ => by
              dsimp only [Function.comp, mapClause, fTot, mapIdx, swapRev]; simp only [List.map_map]; rfl
        · congr 1
          · dsimp only [dClN, mapClause]; simp only [List.map_cons, List.map_map]
            congr 1
            · congr 1; exact h2.symm
            · exact List.map_congr_left fun i _ => by
                dsimp only [Function.comp]; congr 1; exact (hz' i).symm
          · simp only [dBkN]
            exact List.map_congr_left fun i _ => by
              dsimp only [Function.comp, mapClause]; simp only [List.map_cons, List.map_nil]
              congr 1; · congr 1; exact (hz' i).symm
              · congr 1; congr 1; exact h2.symm
      · simp only [wClN, mapClause, List.map_cons, List.map_nil]
        rw [h1, h2, h3]
    simpa [cnfToPB, List.map_append] using congrArg cnfToPB hcnfeq
  let dComb := ((dCellsCP.combine dTopCP).combine (dC.combine dB)).combine dW
  refine ⟨cpDerivCastTarget hEq dComb, ?_⟩
  rw [cpDerivCastTarget_steps_length]; dsimp only [dComb]
  repeat rw [CPDeriv.combine_steps_length]
  rw [cpDerivOfSub_steps_length, cpDerivOfSub_steps_length]
  have htop_len : (cnfToPB (mapCNF fTot (adderTopClauses n))).length ≤ 2 := by
    by_cases hn0 : n = 0
    · rw [adderTopClauses_of_eq_zero hn0]; simp [cnfToPB, mapCNF]
    · rw [adderTopClauses_of_ne_zero hn0]; simp [cnfToPB, mapCNF]
  have hw_len : (cnfToPB wClN).length = 3 := rfl
  have hmul : (dCellsDag.steps.length + (mapCNF fTot ((List.finRange n).flatMap fun i =>
      bitEqClauses (adderX n i) (adderY n i) (adderZ n ⟨i.val, by omega⟩) (adderC n i)
        (if h : i.val = 0 then none else some (adderC n ⟨i.val - 1, by omega⟩)))).length) *
      (6 * N + 4) ≤ 86 * n * (6 * N + 4) := Nat.mul_le_mul_right _ (by omega)
  have hdCellsCP' : dCellsCP.steps.length ≤ 86 * n * (6 * N + 4) :=
    (show dCellsCP.steps.length ≤ _ * (6 * N + 4) from hdCellsCP).trans hmul
  have hmul3 : 86 * n * (6 * N + 4) ≤ (n + 1) * (90 * (6 * N + 4)) := by
    have h1 : 86 * n * (6 * N + 4) = n * (86 * (6 * N + 4)) := by ring
    have h2 : n * (86 * (6 * N + 4)) ≤ (n + 1) * (90 * (6 * N + 4)) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hdist : (n + 1) * (90 * (6 * N + 4) + 6 * n + 20) =
      (n + 1) * (90 * (6 * N + 4)) + (n + 1) * (6 * n + 20) := by ring
  have hle2 : n * (3 * n + 4) + (4 * n + 4 + 2 + 3) ≤ (n + 1) * (6 * n + 20) := by
    have hexp : (n + 1) * (6 * n + 20) = 6 * (n * n) + 26 * n + 20 := by ring
    have hexp2 : n * (3 * n + 4) = 3 * (n * n) + 4 * n := by ring
    omega
  change dCellsCP.steps.length + (cnfToPB (mapCNF fTot (adderTopClauses n))).length +
    (dC.steps.length + dB.steps.length) + (cnfToPB wClN).length ≤
    (n + 1) * (90 * (6 * N + 4) + 6 * n + 20)
  omega

/-! ### Extended `Proposition 25`, Copy-Literal Rewrite, `ER-PLS ≤_p LinDom`, & `Theorem 4` -/

/-- Extended `Proposition 25`: applies `dagRes_refutation_to_unit` to a refutation over
`liftCNF extB (liftCNF (2*n+3) Γ' ++ substLexLeCNF ω) ++ extra` (handling `derivB.extBlock`),
producing a `DAGResDeriv` of `liftCNF extB (substLexLtCNF ω)` from `substLexLeDefsCNF ω`. -/
private theorem dagRes_neg_le_to_lt_ext {n k extB : Nat} {Γ' : CNF (n + k)}
    (ω : Fin n → Fin (n + k)) (extra : CNF (n + k + (2 * n + 3) + extB))
    (d : DAGResDeriv (liftCNF extB (liftCNF (2 * n + 3) Γ' ++ substLexLeCNF ω) ++ extra) [[]]) :
    ∃ d' : DAGResDeriv (liftCNF extB (liftCNF (2 * n + 3) Γ' ++ substLexLeDefsCNF ω) ++ extra)
        (liftCNF extB (substLexLtCNF ω)),
      d'.steps.length ≤ 2 * d.steps.length + (adderDeltaCNF n).length + 12 := by
  let M := n + k + (2 * n + 3)
  let wL : Fin (M + extB) := ⟨n + k + (2 * n + 2), by omega⟩
  let dL : Fin (M + extB) := ⟨n + k + (2 * n + 1), by omega⟩
  let zRL : Fin (M + extB) := ⟨n + k + n, by omega⟩
  let prem := liftCNF extB (liftCNF (2 * n + 3) Γ' ++ substLexLeDefsCNF ω) ++ extra
  let mapIdx : Fin (4 * n + 1 + 2) → Fin M := fun v =>
    if h1 : v.val < n then ⟨v.val, by omega⟩
    else if h2 : v.val < 2 * n then ⟨(ω ⟨v.val - n, by omega⟩).val, by omega⟩
    else ⟨n + k + (v.val - 2 * n), by omega⟩
  let swapRev : Fin (4 * n + 1) → Fin (4 * n + 1 + 2) := fun v =>
    if h1 : v.val < n then ⟨n + (n - 1 - v.val), by omega⟩
    else if h2 : v.val < 2 * n then ⟨n - 1 - (v.val - n), by omega⟩
    else ⟨v.val, by omega⟩
  let wCl : Clause M := [⟨⟨n + k + (2 * n + 2), by omega⟩, false⟩]
  have hle_eq : substLexLeCNF ω = substLexLeDefsCNF ω ++ [wCl] := by
    dsimp only [substLexLeCNF, substLexLeDefsCNF, adderLexLeCNF, mapCNF]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
    have hwMap : mapClause mapIdx [⟨⟨4 * n + 2, by omega⟩, false⟩] = wCl := by
      dsimp only [wCl, mapClause]; simp only [List.map_cons, List.map_nil]
      congr 1; congr 1; apply Fin.ext; dsimp only [mapIdx]
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]; dsimp only; omega
    rw [hwMap]
  have hsub : ∀ c ∈ liftCNF extB (liftCNF (2 * n + 3) Γ' ++ substLexLeCNF ω) ++ extra,
      c ∈ prem ++ [[⟨wL, false⟩]] := by
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨c₀, hc₀, rfl⟩
      rcases List.mem_append.mp hc₀ with ha | hb
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr
          ⟨c₀, List.mem_append.mpr (Or.inl ha), rfl⟩))))
      · rw [hle_eq] at hb
        rcases List.mem_append.mp hb with hd | hw
        · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr
            ⟨c₀, List.mem_append.mpr (Or.inr hd), rfl⟩))))
        · simp only [List.mem_singleton] at hw; subst hw
          refine List.mem_append.mpr (Or.inr (List.mem_singleton.mpr ?_))
          simp [wCl, liftClause, liftLit, wL]
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr h2)))
  let dW : DAGResDeriv (prem ++ [[(⟨wL, true⟩ : Lit (M + extB)).neg]]) [[]] :=
    have hmapId : mapCNF id [[]] = ([[]] : CNF (M + extB)) := rfl
    hmapId ▸ d.mapVars id (fun c hc => by
      have hid : mapClause id c = c := by simp [mapClause]
      rw [hid]; exact hsub c hc)
  have hdW_len : dW.steps.length = d.steps.length := by
    dsimp only [dW]; simp [DAGResDeriv.mapVars]
  let d1 : DAGResDeriv prem [[⟨wL, true⟩]] := dagRes_refutation_to_unit ⟨wL, true⟩ dW
  have hd1 : d1.steps.length ≤ 2 * d.steps.length := by
    rw [← hdW_len]; exact dagRes_refutation_to_unit_size ⟨wL, true⟩ dW
  have hw_in : ∀ cl ∈ ([[⟨zRL, false⟩, ⟨dL, false⟩, ⟨wL, true⟩], [⟨wL, false⟩, ⟨zRL, true⟩],
      [⟨wL, false⟩, ⟨dL, true⟩]] : CNF (M + extB)), cl ∈ prem := by
    intro cl hcl
    have hmem_defs : ∀ c ∈ ([[⟨⟨n + k + n, by omega⟩, false⟩, ⟨⟨n + k + (2 * n + 1), by omega⟩, false⟩,
        ⟨⟨n + k + (2 * n + 2), by omega⟩, true⟩],
        [⟨⟨n + k + (2 * n + 2), by omega⟩, false⟩, ⟨⟨n + k + n, by omega⟩, true⟩],
        [⟨⟨n + k + (2 * n + 2), by omega⟩, false⟩, ⟨⟨n + k + (2 * n + 1), by omega⟩, true⟩]] : CNF M),
        c ∈ substLexLeDefsCNF ω := by
      intro c hc; dsimp only [substLexLeDefsCNF, mapCNF]
      rw [List.map_append]; refine List.mem_append.mpr (Or.inr ?_)
      simp only [List.map_cons, List.map_nil, mapClause, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
      have h1 : mapIdx ⟨2 * n + n, by omega⟩ = ⟨n + k + n, by omega⟩ := by
        apply Fin.ext; dsimp only [mapIdx]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]; dsimp only; omega
      have h2 : mapIdx ⟨4 * n + 1, by omega⟩ = ⟨n + k + (2 * n + 1), by omega⟩ := by
        apply Fin.ext; dsimp only [mapIdx]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]; dsimp only; omega
      have h3 : mapIdx ⟨4 * n + 2, by omega⟩ = ⟨n + k + (2 * n + 2), by omega⟩ := by
        apply Fin.ext; dsimp only [mapIdx]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]; dsimp only; omega
      dsimp only [mapIdx] at h1 h2 h3
      simp only [h1, h2, h3]; exact hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl
    · refine List.mem_append.mpr (Or.inl (List.mem_map.mpr
        ⟨[⟨⟨n + k + n, by omega⟩, false⟩, ⟨⟨n + k + (2 * n + 1), by omega⟩, false⟩,
          ⟨⟨n + k + (2 * n + 2), by omega⟩, true⟩],
          List.mem_append.mpr (Or.inr (hmem_defs _ (by simp))),
          by simp [liftClause, liftLit, zRL, dL, wL]⟩))
    · refine List.mem_append.mpr (Or.inl (List.mem_map.mpr
        ⟨[⟨⟨n + k + (2 * n + 2), by omega⟩, false⟩, ⟨⟨n + k + n, by omega⟩, true⟩],
          List.mem_append.mpr (Or.inr (hmem_defs _ (by simp))),
          by simp [liftClause, liftLit, zRL, wL]⟩))
    · refine List.mem_append.mpr (Or.inl (List.mem_map.mpr
        ⟨[⟨⟨n + k + (2 * n + 2), by omega⟩, false⟩, ⟨⟨n + k + (2 * n + 1), by omega⟩, true⟩],
          List.mem_append.mpr (Or.inr (hmem_defs _ (by simp))),
          by simp [liftClause, liftLit, dL, wL]⟩))
  let disjL : Clause (M + extB) :=
    (List.finRange n).map (fun i => ⟨⟨n + k + i.val, by omega⟩, true⟩)
  have hdCl_in : (⟨dL, false⟩ :: disjL) ∈ prem := by
    have hmem : (⟨⟨n + k + (2 * n + 1), by omega⟩, false⟩ ::
        (List.finRange n).map (fun i => ⟨⟨n + k + i.val, by omega⟩, true⟩)) ∈ substLexLeDefsCNF ω := by
      dsimp only [substLexLeDefsCNF, mapCNF]; rw [List.map_append, List.map_append]
      refine List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ?_)))
      simp only [List.map_cons]
      refine List.mem_cons.mpr (Or.inl ?_)
      dsimp only [mapClause]; simp only [List.map_cons, List.map_map]
      congr 1
      · congr 1; apply Fin.ext; dsimp only [mapIdx]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]; dsimp only; omega
      · refine List.map_congr_left fun i _ => ?_
        congr 1; apply Fin.ext; dsimp only [Function.comp, mapIdx]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]; dsimp only; omega
    refine List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_, List.mem_append.mpr (Or.inr hmem), ?_⟩))
    simp [liftClause, liftLit, disjL, dL, List.map_map]
  have hdelta_sub : ∀ c ∈ liftCNF extB (mapCNF mapIdx (mapCNF swapRev (adderDeltaCNF n))), c ∈ prem := by
    intro c hc; rcases List.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
    refine List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨c₀, List.mem_append.mpr (Or.inr ?_), rfl⟩))
    dsimp only [substLexLeDefsCNF, mapCNF]; rw [List.map_append, List.map_append]
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hc₀)))
  let dDelta : DAGResDeriv prem (liftCNF extB (mapCNF mapIdx (mapCNF swapRev (adderDeltaCNF n)))) :=
    DAGResDeriv.ofSubset hdelta_sub
  have hok1 := d1.targets_ok 0 (by simp)
  let iW := d1.targets.getD 0 0
  have hiW : iW < d1.steps.length := hok1.1
  have hgetW : (let dcl := dagResClauses d1.steps; dcl[iW]?) = some [⟨wL, true⟩] := by
    have hiW' : iW < (dagResClauses d1.steps).length := by simpa [dagResClauses] using hiW
    have h1 : (dagResClauses d1.steps).getD iW [] = [⟨wL, true⟩] := hok1.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiW', Option.getD_some] at h1
    rw [List.getElem?_eq_getElem hiW', h1]
  let s0 := d1.steps.length
  let extraSteps : List (DAGResStep (M + extB)) :=
    [ .axiomClause [⟨wL, false⟩, ⟨zRL, true⟩]
    , .resolve wL iW s0 [⟨zRL, true⟩]
    , .axiomClause [⟨wL, false⟩, ⟨dL, true⟩]
    , .resolve wL iW (s0 + 2) [⟨dL, true⟩]
    , .axiomClause (⟨dL, false⟩ :: disjL)
    , .resolve dL (s0 + 3) (s0 + 4) disjL ]
  let dTwo : DAGResDeriv prem [[⟨zRL, true⟩], disjL] :=
    { steps := d1.steps ++ extraSteps
      valid := by
        rw [dagStepsValid_append, d1.valid, Bool.true_and]
        have h1 : [⟨wL, false⟩, ⟨zRL, true⟩] ∈ prem := hw_in _ (by simp)
        have h2 : [⟨wL, false⟩, ⟨dL, true⟩] ∈ prem := hw_in _ (by simp)
        have hl : (dagResClauses d1.steps).length = s0 := by simp [dagResClauses, s0]
        simp only [extraSteps, dagStepsValid, DAGResStep.isValid, DAGResStep.clause, Bool.and_eq_true,
          Bool.and_true, decide_eq_true_eq, h1, h2, hdCl_in]
        have hgW : ∀ xs : List (Clause (M + extB)),
            (let dcl := dagResClauses d1.steps ++ xs; dcl[iW]?) = some [⟨wL, true⟩] :=
          fun xs => by rw [List.getElem?_append_left (by omega)]; exact hgetW
        have hgAt : ∀ (xs : List (Clause (M + extB))) (j : Nat) (hj : j < xs.length),
            (let dcl := dagResClauses d1.steps ++ xs; dcl[s0 + j]?) = some (xs[j]'hj) := fun xs j hj => by
          rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj]
        simp only [List.append_assoc, List.cons_append, List.nil_append, hgW]
        refine ⟨trivial, ?_, trivial, ?_, trivial, ?_⟩
        · have := hgAt [[⟨wL, false⟩, ⟨zRL, true⟩]] 0 (by simp); simp at this; rw [this]; simp
        · have := hgAt [[⟨wL, false⟩, ⟨zRL, true⟩], [⟨zRL, true⟩], [⟨wL, false⟩, ⟨dL, true⟩]] 2 (by simp)
          rw [this]; simp
        · have h3 := hgAt [[⟨wL, false⟩, ⟨zRL, true⟩], [⟨zRL, true⟩], [⟨wL, false⟩, ⟨dL, true⟩],
            [⟨dL, true⟩], ⟨dL, false⟩ :: disjL] 3 (by simp)
          have h4 := hgAt [[⟨wL, false⟩, ⟨zRL, true⟩], [⟨zRL, true⟩], [⟨wL, false⟩, ⟨dL, true⟩],
            [⟨dL, true⟩], ⟨dL, false⟩ :: disjL] 4 (by simp)
          rw [h3, h4]; simp; exact fun _ h => Or.inr h
      targets := [s0 + 1, s0 + 5]
      targets_len := rfl
      targets_ok := fun t ht => by
        match t with
        | 0 =>
            refine ⟨by simp [extraSteps, s0], ?_⟩
            dsimp only [dagResClauses, List.getD, List.getElem?_cons_zero, Option.getD_some]
            rw [List.map_append, List.getElem?_append_right (by rw [List.length_map]; omega),
              List.length_map, Nat.add_sub_cancel_left]; rfl
        | 1 =>
            refine ⟨by simp [extraSteps, s0], ?_⟩
            dsimp only [dagResClauses, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
            rw [List.map_append, List.getElem?_append_right (by rw [List.length_map]; omega),
              List.length_map, Nat.add_sub_cancel_left]; rfl
        | t + 2 => simp at ht }
  have hlt_eq : liftCNF extB (mapCNF mapIdx (mapCNF swapRev (adderDeltaCNF n))) ++ [[⟨zRL, true⟩], disjL] =
      liftCNF extB (substLexLtCNF ω) := by
    dsimp only [substLexLtCNF, pLtCNF, adderStrictDisjClause, liftCNF, mapCNF]
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_map]
    congr 1; congr 1
    · dsimp only [liftClause, liftLit, mapClause]; simp only [List.map_cons, List.map_nil]
      congr 2
      have hsw : swapRev (adderZ n ⟨n, by omega⟩) = ⟨2 * n + n, by omega⟩ := by
        apply Fin.ext; dsimp only [swapRev, adderZ]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      have hmi : mapIdx (swapRev (adderZ n ⟨n, by omega⟩)) = ⟨n + k + n, by omega⟩ := by
        rw [hsw]; apply Fin.ext; dsimp only [mapIdx]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]; dsimp only; omega
      apply Fin.ext; dsimp only [zRL]; exact (congrArg Fin.val hmi).symm
    · congr 1; dsimp only [liftClause, liftLit, mapClause, disjL]; simp only [List.map_map]
      refine List.map_congr_left fun i _ => ?_
      congr 1
      have hsw : swapRev (adderZ n ⟨i.val, by omega⟩) = ⟨2 * n + i.val, by omega⟩ := by
        apply Fin.ext; dsimp only [swapRev, adderZ]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
      have hmi : mapIdx (swapRev (adderZ n ⟨i.val, by omega⟩)) = ⟨n + k + i.val, by omega⟩ := by
        rw [hsw]; apply Fin.ext; dsimp only [mapIdx]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]; dsimp only; omega
      apply Fin.ext; dsimp only [Function.comp]; exact (congrArg Fin.val hmi).symm
  have hcast : ∀ {G₁ G₂ : CNF (M + extB)} (h : G₁ = G₂) (p : DAGResDeriv prem G₁),
      (h ▸ p).steps.length = p.steps.length := by intro _ _ h _; cases h; rfl
  refine ⟨hlt_eq ▸ DAGResDeriv.combine dDelta dTwo, ?_⟩
  rw [hcast]; simp only [DAGResDeriv.combine, dDelta, DAGResDeriv.ofSubset, dTwo, extraSteps,
    liftCNF, mapCNF, List.length_append, List.length_map, List.length_cons, List.length_nil]
  omega

/-- Rewrite output variables `u_j` to fresh copy variables `v_j` in `clauseToCPLineq` using
equivalence clauses `[¬u_j, v_j]` and `[¬v_j, u_j]` in `F`, in `≤ 3 * c.length + 1` CP steps. -/
private theorem cpDeriv_rewrite_copyLits {curN k N : Nat} (F : PBFormula N)
    (φ : Fin curN → Fin N) (u v : Fin k → Fin N)
    (heq1 : ∀ j : Fin k, clauseToCPLineq [⟨u j, false⟩, ⟨v j, true⟩] ∈ F)
    (heq2 : ∀ j : Fin k, clauseToCPLineq [⟨v j, false⟩, ⟨u j, true⟩] ∈ F)
    (c : Clause (curN + k))
    (hc : clauseToCPLineq (mapClause (fun x : Fin (curN + k) =>
      if hx : x.val < curN then φ ⟨x.val, hx⟩ else u ⟨x.val - curN, by omega⟩) c) ∈ F) :
    ∃ d : CPDeriv F [clauseToCPLineq (mapClause (fun x : Fin (curN + k) =>
      if hx : x.val < curN then φ ⟨x.val, hx⟩ else v ⟨x.val - curN, by omega⟩) c)],
      d.steps.length ≤ 3 * c.length + 1 := by
  let src : Fin (curN + k) → Fin N := fun x =>
    if hx : x.val < curN then φ ⟨x.val, hx⟩ else u ⟨x.val - curN, by omega⟩
  let dst : Fin (curN + k) → Fin N := fun x =>
    if hx : x.val < curN then φ ⟨x.val, hx⟩ else v ⟨x.val - curN, by omega⟩
  have hscale1 : ∀ X : CPLineq N, X.scale 1 = X := fun X =>
    cpLineq_ext (fun _ => by simp [CPLineq.scale]) (by simp [CPLineq.scale])
  have hgo : ∀ (xs ys : Clause (curN + k)),
      ∀ d0 : CPDeriv F [clauseToCPLineq (mapClause dst xs ++ mapClause src ys)],
      ∃ d1 : CPDeriv F [clauseToCPLineq (mapClause dst (xs ++ ys))],
        d1.steps.length ≤ d0.steps.length + 3 * ys.length := by
    intro xs ys; induction ys generalizing xs with
    | nil =>
        intro d0
        have heq : [clauseToCPLineq (mapClause dst xs ++ mapClause src [])] =
            [clauseToCPLineq (mapClause dst (xs ++ []))] := by simp [mapClause]
        exact ⟨cpDerivCastTarget heq d0, by rw [cpDerivCastTarget_steps_length]; omega⟩
    | cons l rest ih =>
        intro d0
        have hstep : ∃ d' : CPDeriv F [clauseToCPLineq (mapClause dst (xs ++ [l]) ++ mapClause src rest)],
            d'.steps.length ≤ d0.steps.length + 3 := by
          rcases l with ⟨lv, ls⟩
          by_cases hlv : lv.val < curN
          · have heq : [clauseToCPLineq (mapClause dst xs ++ mapClause src (⟨lv, ls⟩ :: rest))] =
                [clauseToCPLineq (mapClause dst (xs ++ [⟨lv, ls⟩]) ++ mapClause src rest)] := by
              simp [mapClause, List.append_assoc, src, dst, hlv]
            exact ⟨cpDerivCastTarget heq d0, by rw [cpDerivCastTarget_steps_length]; omega⟩
          · let j : Fin k := ⟨lv.val - curN, by omega⟩
            let eqCl := if ls then clauseToCPLineq [⟨u j, false⟩, ⟨v j, true⟩]
                        else clauseToCPLineq [⟨v j, false⟩, ⟨u j, true⟩]
            have hmem : eqCl ∈ F := by cases ls <;> [exact heq2 j; exact heq1 j]
            have hadd : [(clauseToCPLineq (mapClause dst xs ++ mapClause src (⟨lv, ls⟩ :: rest))).add
                (eqCl.scale 1)] =
                [clauseToCPLineq (mapClause dst (xs ++ [⟨lv, ls⟩]) ++ mapClause src rest)] := by
              rw [hscale1]; refine congrArg (· :: []) (cpLineq_ext (fun w => ?_) ?_)
              · dsimp only [CPLineq.add, clauseToCPLineq, eqCl, mapClause, src, dst, j]
                cases ls <;>
                · simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
                    List.singleton_append, hlv, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true,
                    intSum_append, intSum_cons, intSum_nil]; split_ifs <;> omega
              · dsimp only [CPLineq.add, clauseToCPLineq, eqCl, mapClause, src, dst, j]
                cases ls <;>
                · simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
                    List.singleton_append, hlv, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true,
                    intSum_append, intSum_cons, intSum_nil]; omega
            refine ⟨cpDerivCastTarget hadd (cpDerivAddScaled d0 (cpDerivOfMem F eqCl hmem) 1), ?_⟩
            rw [cpDerivCastTarget_steps_length, cpDerivAddScaled_steps_length]
            simp only [cpDerivOfMem, List.length_singleton]; omega
        obtain ⟨d', hd'⟩ := hstep
        obtain ⟨d1, hd1⟩ := ih (xs ++ [l]) d'
        have heq : [clauseToCPLineq (mapClause dst ((xs ++ [l]) ++ rest))] =
            [clauseToCPLineq (mapClause dst (xs ++ l :: rest))] := by simp [List.append_assoc]
        exact ⟨cpDerivCastTarget heq d1, by rw [cpDerivCastTarget_steps_length]; simp; omega⟩
  obtain ⟨d1, hd1⟩ := hgo [] c (cpDerivOfMem F _ hc)
  exact ⟨d1, by simp [cpDerivOfMem] at hd1; omega⟩

/-- Total auxiliary variables needed by `linDom_p_simulates_erPLS` along an `ERPLSChain`. -/
private def erPLSChainAux : {s₁ s₂ : Σ n : Nat, CNF n} → ERPLSChain s₁ s₂ → Nat
  | _, _, .nil _ => 0
  | _, _, .cons (.erRule (k := k) _ _ d) rest => d.extCount + k + erPLSChainAux rest
  | _, _, .cons (.domRule (n := curN) (k := k) _ _ _ _ dA dB) rest =>
      max (k + dA.extCount + (13 * curN + 3) + dB.extCount) (erPLSChainAux rest)

private theorem erPLSChainAux_le {s₁ s₂ : Σ n : Nat, CNF n} (ch : ERPLSChain s₁ s₂) :
    erPLSChainAux ch ≤ 14 * s₁.1 + 15 * ch.size + 4 := by
  induction ch with
  | nil _ => simp [erPLSChainAux, ERPLSChain.size]
  | cons step rest ih =>
      cases step with
      | erRule Γ Δ d =>
          simp only [erPLSChainAux, ERPLSChain.size, ERPLSStep.size, ERDeriv.size] at ih ⊢
          omega
      | domRule Γ C Δ ω dA dB =>
          simp only [erPLSChainAux, ERPLSChain.size, ERPLSStep.size, ERDeriv.size] at ih ⊢
          omega

/-- Helper: `DomChain.append` preserves `IsLinear`. -/
private theorem domChain_append_isLinear {N : Nat} {c₁ c₂ c₃ : DomConfig N}
    (p₁ : DomChain c₁ c₂) (p₂ : DomChain c₂ c₃) (h₁ : p₁.IsLinear) (h₂ : p₂.IsLinear) :
    (p₁.append p₂).IsLinear := by
  induction p₁ with
  | nil _ => exact h₂
  | cons _ _ ih => exact ⟨h₁.1, ih p₂ h₁.2 h₂⟩

private theorem applyCPLineq_posVar_clause {N : Nat} (f : Fin N → Fin N) (c : Clause N) :
    PBSubst.applyCPLineq (fun v => .ofLit ⟨f v, true⟩) (clauseToCPLineq c) =
      clauseToCPLineq (mapClause f c) := by
  refine cpLineq_ext (fun u => ?_) ?_
  · induction c with
    | nil =>
        dsimp only [PBSubst.applyCPLineq, clauseToCPLineq, mapClause]
        exact intSum_zero_of_all_loc fun i _ => by simp [intSum_nil]
    | cons l cs ih =>
        dsimp only [PBSubst.applyCPLineq, clauseToCPLineq, mapClause] at ih ⊢
        simp only [List.map_cons, intSum_cons, ↓reduceIte] at ih ⊢
        have hsp : intSum (List.finRange N) (fun i =>
            if f i == u then (if l.var == i then (if l.sign then (1 : Int) else -1) else 0) +
              intSum cs (fun lt => if lt.var == i then (if lt.sign then 1 else -1) else 0) else 0) =
            intSum (List.finRange N) (fun i =>
              if f i == u then (if l.var == i then (if l.sign then (1 : Int) else -1) else 0) else 0) +
            intSum (List.finRange N) (fun i =>
              if f i == u then intSum cs (fun lt => if lt.var == i then (if lt.sign then 1 else -1) else 0)
              else 0) := by
          rw [← intSum_add]; exact intSum_congr fun i _ => by split_ifs <;> omega
        rw [hsp, ih]; congr 1
        rw [intSum_single_of_nodup_loc (List.nodup_finRange N) (List.mem_finRange l.var) (fun i _ hne => by
          have hb : (l.var == i) = false := beq_eq_false_iff_ne.mpr hne.symm
          simp [hb])]
        simp
  · dsimp only [PBSubst.applyCPLineq, clauseToCPLineq, mapClause]
    simp only [↓reduceIte]
    rw [intSum_zero_of_all_loc (fun _ _ => rfl), Int.sub_zero, intSum_map]

private theorem intSum_finRange_rev {m : Nat} (g : Fin m → Int) :
    intSum (List.finRange m) (fun i => g ⟨m - 1 - i.val, by omega⟩) = intSum (List.finRange m) g := by
  induction m with
  | zero => rfl
  | succ m' ih =>
      conv_lhs => rw [List.finRange_succ, intSum_cons, intSum_map]
      have htail : intSum (List.finRange m') (fun i => g ⟨m' + 1 - 1 - (Fin.succ i).val, by omega⟩) =
          intSum (List.finRange m') (fun i => g (Fin.castSucc i)) := by
        have h1 := ih (fun i => g (Fin.castSucc i))
        refine (intSum_congr fun i _ => ?_).trans h1
        congr 1; apply Fin.ext; simp; omega
      rw [htail]
      conv_rhs => rw [List.finRange_succ_last, intSum_append, intSum_map, intSum_cons, intSum_nil, Int.add_zero]
      have hhead : (⟨m' + 1 - 1 - (0 : Fin (m' + 1)).val, by omega⟩ : Fin (m' + 1)) = Fin.last m' :=
        Fin.ext (by simp)
      rw [hhead]; omega

private theorem embedCPLineq_lLtIneq_eq {curN k N : Nat} (φ : Fin curN → Fin N)
    (ψΔ : Fin (curN + k) → Fin N) (ω : Fin curN → Fin (curN + k))
    (fTot : Fin (4 * curN + 1) → Fin N)
    (hfX : ∀ j : Fin curN, fTot ⟨j.val, by omega⟩ = ψΔ (ω ⟨curN - 1 - j.val, by omega⟩))
    (hfY : ∀ j : Fin curN, fTot ⟨curN + j.val, by omega⟩ = φ ⟨curN - 1 - j.val, by omega⟩) :
    embedCPLineq fTot (lLtIneq curN) =
      { coeffs := (instantiateLineq (fun i => .ofLit ⟨ψΔ (ω i), true⟩)
          (fun i => .ofLit ⟨φ i, true⟩) (lexOrderSpec curN).leLineq).coeffs
        rhs := 1 } := by
  rw [instantiate_leLineq_pos]
  refine cpLineq_ext (fun u => ?_) rfl
  dsimp only [embedCPLineq, lLtIneq, lexOrderSpec]
  have hsp : ∀ (a b m : Nat) (h : a + b = m) (F : Fin m → Int),
      intSum (List.finRange m) F =
        intSum (List.finRange a) (fun i => F ⟨i.val, by omega⟩) +
        intSum (List.finRange b) (fun i => F ⟨a + i.val, by omega⟩) := by
    intro a b m hab F; subst hab
    rw [finRange_split_loc a b, intSum_append, intSum_map, intSum_map]; rfl
  rw [hsp curN (3 * curN + 1) (4 * curN + 1) (by omega)]
  rw [hsp curN (2 * curN + 1) (3 * curN + 1) (by omega)]
  have hzero : intSum (List.finRange (2 * curN + 1)) (fun i =>
      if fTot ⟨curN + (curN + i.val), by omega⟩ == u then
        if curN + (curN + i.val) < curN then -(2 ^ (curN + (curN + i.val)) : Int)
        else if curN + (curN + i.val) < 2 * curN then (2 ^ (curN + (curN + i.val) - curN) : Int)
        else 0
      else 0) = 0 := intSum_zero_of_all_loc fun i _ => by
    have h1 : ¬(curN + (curN + i.val) < curN) := by omega
    have h2 : ¬(curN + (curN + i.val) < 2 * curN) := by omega
    simp [h1, h2]
  rw [hzero, Int.add_zero]
  have hA : intSum (List.finRange curN) (fun i =>
      if fTot ⟨i.val, by omega⟩ == u then
        if i.val < curN then -(2 ^ i.val : Int)
        else if i.val < 2 * curN then (2 ^ (i.val - curN) : Int) else 0
      else 0) =
      intSum (List.finRange curN) (fun i => if ψΔ (ω i) == u then -(2 ^ (curN - 1 - i.val) : Int) else 0) := by
    rw [← intSum_finRange_rev (fun i : Fin curN => if ψΔ (ω i) == u then -(2 ^ (curN - 1 - i.val) : Int) else 0)]
    refine intSum_congr fun i _ => ?_
    simp only [hfX i, i.isLt, ↓reduceIte, show curN - 1 - (curN - 1 - i.val) = i.val by omega]
  have hB : intSum (List.finRange curN) (fun i =>
      if fTot ⟨curN + i.val, by omega⟩ == u then
        if curN + i.val < curN then -(2 ^ (curN + i.val) : Int)
        else if curN + i.val < 2 * curN then (2 ^ (curN + i.val - curN) : Int) else 0
      else 0) =
      intSum (List.finRange curN) (fun i => if φ i == u then (2 ^ (curN - 1 - i.val) : Int) else 0) := by
    rw [← intSum_finRange_rev (fun i : Fin curN => if φ i == u then (2 ^ (curN - 1 - i.val) : Int) else 0)]
    refine intSum_congr fun i _ => ?_
    have h1 : ¬(curN + i.val < curN) := by omega
    have h2 : curN + i.val < 2 * curN := by omega
    simp only [hfY i, h1, h2, ↓reduceIte, Nat.add_sub_cancel_left,
      show curN - 1 - (curN - 1 - i.val) = i.val by omega]
  rw [hA, hB, ← intSum_add]
  exact intSum_congr fun i _ => by split_ifs <;> push_cast <;> omega

private def findPreimg {curN N : Nat} (φ : Fin curN → Fin N) (v : Fin N) : Option (Fin curN) :=
  (List.finRange curN).find? (fun i => decide (φ i = v))

private theorem findPreimg_apply {curN N : Nat} {φ : Fin curN → Fin N}
    (hinj : Function.Injective φ) (i : Fin curN) : findPreimg φ (φ i) = some i := by
  dsimp only [findPreimg]
  cases h : (List.finRange curN).find? (fun j => decide (φ j = φ i)) with
  | none =>
      exfalso
      have := List.find?_eq_none.mp h i (List.mem_finRange i)
      simp at this
  | some j =>
      have hp := List.find?_some (p := fun u : Fin curN => decide (φ u = φ i)) h
      exact congrArg some (hinj (of_decide_eq_true hp))

/-- Single `ERPLSStep.erRule` simulation step inside `linDom_p_simulates_erPLS`. -/
private theorem linDom_sim_erRule_step {N curN k : Nat} {Γ : CNF curN} {Δ : CNF (curN + k)}
    (deriv : ERDeriv Γ Δ) (used : Nat) (φ : Fin curN → Fin N)
    (hφ_inj : Function.Injective φ) (hφ_lt : ∀ i, (φ i).val < used)
    (hN : used + (deriv.extCount + k) ≤ N)
    (cfg : DomConfig N) (hder : cfg.derived = [])
    (hord0 : ∃ h : cfg.orderArity = 0, cfg.order = h ▸ trivialPreorder)
    (hcore_fwd : ∀ c ∈ Γ, clauseToCPLineq (mapClause φ c) ∈ cfg.core)
    (hcore_bwd : ∀ C ∈ cfg.core, ∃ c ∈ Γ, C = clauseToCPLineq (mapClause φ c))
    (hcore_len : cfg.core.length ≤ Γ.length)
    (B : Nat) (hB4 : 4 ≤ B) (hBN : N ≤ B) (hBG : Γ.length ≤ B)
    (hBS : ERPLSStep.size (.erRule Γ Δ deriv) ≤ B) :
    ∃ (φ' : Fin (curN + k) → Fin N) (cfgNext : DomConfig N) (chStep : DomChain cfg cfgNext),
      Function.Injective φ' ∧
      (∀ i, (φ' i).val < used + deriv.extCount + k) ∧
      cfgNext.derived = [] ∧
      (∃ h : cfgNext.orderArity = 0, cfgNext.order = h ▸ trivialPreorder) ∧
      (∀ c ∈ liftCNF k Γ ++ Δ, clauseToCPLineq (mapClause φ' c) ∈ cfgNext.core) ∧
      (∀ C ∈ cfgNext.core, ∃ c ∈ liftCNF k Γ ++ Δ, C = clauseToCPLineq (mapClause φ' c)) ∧
      cfgNext.core.length ≤ (liftCNF k Γ ++ Δ).length ∧
      chStep.IsLinear ∧
      chStep.size ≤ 6000 * (ERPLSStep.size (.erRule Γ Δ deriv) * B ^ 3) := by
  have hlin0 : IsLinOrTrivCfg cfg := Or.inl hord0
  have hord_lt : ∀ i : Fin cfg.orderArity, (cfg.orderVars i).val < used := fun i => by
    rcases hord0 with ⟨h0, _⟩; exact Fin.elim0 (h0 ▸ i)
  have hcore_zero : ∀ C ∈ cfg.core, ∀ v : Fin N, used ≤ v.val → C.coeffs v = 0 := by
    intro C hC v hv
    obtain ⟨c, _, rfl⟩ := hcore_bwd C hC
    dsimp only [clauseToCPLineq, mapClause]; rw [intSum_map]
    refine intSum_zero_of_all_loc fun l _ => ?_
    have hne : φ l.var ≠ v := fun e => by have := hφ_lt l.var; have := congrArg Fin.val e; omega
    simp [beq_eq_false_iff_ne.mpr hne]
  have hder_zero : ∀ C ∈ cfg.derived, ∀ v : Fin N, used ≤ v.val → C.coeffs v = 0 := by
    rw [hder]; intro _ h; cases h
  let extC := deriv.extCount
  let ψ1 : Fin (curN + extC) → Fin N := extBlockMap used φ (by omega)
  have hψ1_lt : ∀ i : Fin (curN + extC), (ψ1 i).val < used + extC := fun i => by
    dsimp only [ψ1, extBlockMap]; split_ifs with h
    · have := hφ_lt ⟨i.val, h⟩; omega
    · dsimp only; omega
  obtain ⟨D1, ch1, hwl1, hcl1, hzero1, hD1len, hsz1⟩ :=
    linDom_add_extBlock φ hφ_lt (by omega) cfg hlin0 deriv.extBlock hcore_zero hder_zero hord_lt
  let cfg1 : DomConfig N := { cfg with derived := D1 ++ cfg.derived }
  have hlin1 : IsLinOrTrivCfg cfg1 := hlin0
  have hcore1_zero : ∀ C ∈ cfg1.core, ∀ v : Fin N, used + extC ≤ v.val → C.coeffs v = 0 :=
    fun C hC v hv => hcore_zero C hC v (by omega)
  have hder1_zero : ∀ C ∈ cfg1.derived, ∀ v : Fin N, used + extC ≤ v.val → C.coeffs v = 0 :=
    fun C hC v hv => (List.mem_append.mp hC).elim (fun h => hzero1 C h v hv) (fun h => hder_zero C h v (by omega))
  have hord1_lt : ∀ i : Fin cfg1.orderArity, (cfg1.orderVars i).val < used + extC :=
    fun i => Nat.lt_of_lt_of_le (hord_lt i) (by omega)
  let copyBlk : ExtAxiomBlock (curN + extC) k :=
    { defs := (List.finRange k).map fun j => .copyLit ⟨Fin.castAdd k (deriv.outVar j), true⟩
      defs_len := by simp
      valid := by
        have hgo : ∀ (idx : Nat) (xs : List (Fin k)),
            extKindsValid (curN + extC) k idx
              (xs.map fun j => .copyLit ⟨Fin.castAdd k (deriv.outVar j), true⟩) = true := by
          intro idx xs; induction xs generalizing idx with
          | nil => rfl
          | cons j r ihr =>
              simp only [List.map_cons, extKindsValid, ERExtKind.varsBelow, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨by have := (deriv.outVar j).isLt; simp; omega, ihr (idx + 1)⟩
        exact hgo 0 (List.finRange k) }
  obtain ⟨D2, ch2, hwl2, hcl2, _, hD2len, hsz2⟩ :=
    linDom_add_extBlock ψ1 hψ1_lt (by omega) cfg1 hlin1 copyBlk hcore1_zero hder1_zero hord1_lt
  let cfg2 : DomConfig N := { cfg1 with derived := D2 ++ cfg1.derived }
  let prem2 := cfg2.core ++ cfg2.derived
  let srcMap : Fin (curN + k) → Fin N := fun x =>
    if hx : x.val < curN then φ ⟨x.val, hx⟩ else ψ1 (deriv.outVar ⟨x.val - curN, by omega⟩)
  let φ' : Fin (curN + k) → Fin N := extBlockMap (used + extC) φ (by omega)
  have hφ'_inj : Function.Injective φ' := by
    intro a b hab
    dsimp only [φ', extBlockMap] at hab
    by_cases ha : a.val < curN <;> by_cases hb : b.val < curN <;>
      simp only [ha, hb, ↓reduceDIte] at hab
    · have := hφ_inj hab; exact Fin.ext (by have := congrArg Fin.val this; omega)
    · have := hφ_lt ⟨a.val, ha⟩; have := congrArg Fin.val hab; dsimp only at this; omega
    · have := hφ_lt ⟨b.val, hb⟩; have := congrArg Fin.val hab; dsimp only at this; omega
    · have := congrArg Fin.val hab; dsimp only at this; exact Fin.ext (by omega)
  have hφ'_lt : ∀ i : Fin (curN + k), (φ' i).val < used + extC + k := fun i => by
    dsimp only [φ', extBlockMap]; split_ifs with h
    · have := hφ_lt ⟨i.val, h⟩; omega
    · dsimp only; omega
  have hsrc_eq : ∀ cl : Clause (curN + k),
      mapClause ψ1 (mapClause (embedOutVars deriv.outVar) cl) = mapClause srcMap cl := by
    intro cl; dsimp only [mapClause]; rw [List.map_map]
    refine List.map_congr_left fun l _ => ?_
    dsimp only [Function.comp]; congr 1
    dsimp only [embedOutVars, srcMap, ψ1, extBlockMap]
    split_ifs with h <;> simp
  obtain ⟨dResCP0, hdResCP0⟩ := dagResDeriv_to_cpDeriv
    (deriv.resDeriv.mapVars ψ1 (F' := mapCNF ψ1 (liftCNF extC Γ ++ deriv.extBlock.clauses))
      (fun c hc => List.mem_map.mpr ⟨c, hc, rfl⟩))
  have hresPremSub : ∀ C ∈ cnfToPB (mapCNF ψ1 (liftCNF extC Γ ++ deriv.extBlock.clauses)), C ∈ prem2 := by
    intro C hC; rcases List.mem_map.mp hC with ⟨c, hc, rfl⟩
    rcases List.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
    rcases List.mem_append.mp hc₀ with hG | hB
    · rcases List.mem_map.mp hG with ⟨g, hg, rfl⟩
      have heq : mapClause ψ1 (liftClause extC g) = mapClause φ g := by
        dsimp only [mapClause, liftClause]; rw [List.map_map]
        refine List.map_congr_left fun l _ => ?_
        dsimp only [Function.comp]; congr 1
        dsimp only [ψ1, extBlockMap, liftLit]; simp only [Fin.val_castAdd, dite_eq_left l.var.isLt]
      rw [heq]; exact List.mem_append.mpr (Or.inl (hcore_fwd g hg))
    · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr
        (List.mem_append.mpr (Or.inl (hcl1 _ (List.mem_map.mpr ⟨c₀, hB, rfl⟩)))))))
  let dResCP : CPDeriv prem2 (cnfToPB (mapCNF srcMap Δ)) :=
    cpDerivCastTarget (by
      dsimp only [cnfToPB, mapCNF]; rw [List.map_map, List.map_map, List.map_map]
      exact List.map_congr_left fun cl _ => congrArg clauseToCPLineq (hsrc_eq cl))
      (cpDerivWeakenSub hresPremSub dResCP0)
  obtain ⟨D3, ch3, hwl3, hcl3, _, _, hsz3⟩ :=
    linDom_implicational_list cfg2 (cnfToPB (mapCNF srcMap Δ)) dResCP
  let cfg3 : DomConfig N := { cfg2 with derived := D3 ++ cfg2.derived }
  let prem3 := cfg3.core ++ cfg3.derived
  have hcopy_in : ∀ j : Fin k,
      clauseToCPLineq [⟨ψ1 (deriv.outVar j), false⟩, ⟨⟨used + extC + j.val, by omega⟩, true⟩] ∈ prem3 ∧
      clauseToCPLineq [⟨⟨used + extC + j.val, by omega⟩, false⟩, ⟨ψ1 (deriv.outVar j), true⟩] ∈ prem3 := by
    intro j
    have hget : copyBlk.defs[j.val]? = some (.copyLit ⟨Fin.castAdd k (deriv.outVar j), true⟩) := by
      dsimp only [copyBlk]; rw [List.getElem?_map, List.getElem?_eq_getElem (by simp [j.isLt])]; simp
    have hbase := extBlock_clauses_at copyBlk j.val j.isLt _ hget
    let map2 : Fin (curN + extC + k) → Fin N := extBlockMap (used + extC) ψ1 (by omega)
    have hm : ∀ c ∈ (ERExtKind.copyLit ⟨Fin.castAdd k (deriv.outVar j), true⟩).clauses
        ⟨curN + extC + j.val, by omega⟩, clauseToCPLineq (mapClause map2 c) ∈ prem3 := fun c hc =>
      List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr
        (Or.inl (hcl2 _ (List.mem_map.mpr ⟨c, hbase c hc, rfl⟩)))))))
    have hv1 : map2 ⟨curN + extC + j.val, by omega⟩ = ⟨used + extC + j.val, by omega⟩ := by
      apply Fin.ext; dsimp only [map2, extBlockMap]; rw [dite_eq_right (by omega)]; dsimp only; omega
    have hv2 : map2 (Fin.castAdd k (deriv.outVar j)) = ψ1 (deriv.outVar j) := by
      have hlt : (Fin.castAdd k (deriv.outVar j)).val < curN + extC := (deriv.outVar j).isLt
      dsimp only [map2, extBlockMap]; rw [dite_eq_left hlt]; rfl
    constructor
    · have h1 := hm [⟨Fin.castAdd k (deriv.outVar j), false⟩, ⟨⟨curN + extC + j.val, by omega⟩, true⟩]
        (by simp [ERExtKind.clauses, Lit.neg])
      simpa [mapClause, hv1, hv2] using h1
    · have h2 := hm [⟨⟨curN + extC + j.val, by omega⟩, false⟩, ⟨Fin.castAdd k (deriv.outVar j), true⟩]
        (by simp [ERExtKind.clauses])
      simpa [mapClause, hv1, hv2] using h2
  have hrew_all : ∀ xs : CNF (curN + k), (∀ c ∈ xs, c ∈ Δ) →
      ∃ d : CPDeriv prem3 (cnfToPB (mapCNF φ' xs)), d.steps.length ≤ 4 * cnfSize xs := by
    intro xs; induction xs with
    | nil => intro _; exact ⟨CPDeriv.empty prem3, by simp [CPDeriv.empty]⟩
    | cons cl r ihr =>
        intro hsub
        obtain ⟨d1, hd1⟩ := cpDeriv_rewrite_copyLits prem3 φ
          (fun j => ψ1 (deriv.outVar j)) (fun j => ⟨used + extC + j.val, by omega⟩)
          (fun j => (hcopy_in j).1) (fun j => (hcopy_in j).2) cl
          (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (hcl3 _
            (List.mem_map.mpr ⟨mapClause srcMap cl, List.mem_map.mpr ⟨cl, hsub cl List.mem_cons_self, rfl⟩, rfl⟩))))))
        obtain ⟨d2, hd2⟩ := ihr (fun c hc => hsub c (List.mem_cons_of_mem cl hc))
        have hdst : mapClause (fun x : Fin (curN + k) =>
            if hx : x.val < curN then φ ⟨x.val, hx⟩ else ⟨used + extC + (x.val - curN), by omega⟩) cl =
            mapClause φ' cl := rfl
        refine ⟨(cpDerivCastTarget (by rw [hdst]) d1).combine d2, ?_⟩
        rw [CPDeriv.combine_steps_length, cpDerivCastTarget_steps_length]
        have hcs : cnfSize (cl :: r) = cl.length + 1 + cnfSize r := by dsimp only [cnfSize]
        omega
  obtain ⟨dRew, hdRew⟩ := hrew_all Δ (fun _ h => h)
  obtain ⟨D4, ch4, hwl4, hcl4, _, _, hsz4⟩ :=
    linDom_implicational_list cfg3 (cnfToPB (mapCNF φ' Δ)) dRew
  let cfg4 : DomConfig N := { cfg3 with derived := D4 ++ cfg3.derived }
  let coreNew := cnfToPB (mapCNF φ' Δ) ++ cfg.core
  let stTr : DomStep cfg4 { cfg4 with core := coreNew } :=
    DomStep.transfer cfg4 coreNew
      (fun C hC => List.mem_append.mpr (Or.inr hC))
      (fun C hC => (List.mem_append.mp hC).elim
        (fun h => List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (hcl4 C h)))))
        (fun h => List.mem_append.mpr (Or.inl h)))
  let cfgNext : DomConfig N := { cfg with core := coreNew, derived := [] }
  let stDel : DomStep { cfg4 with core := coreNew } cfgNext :=
    DomStep.deletionDerived { cfg4 with core := coreNew } [] (fun _ h => by cases h)
  let chStep : DomChain cfg cfgNext :=
    (((ch1.append ch2).append ch3).append ch4).append (.cons stTr (.cons stDel (.nil _)))
  have hlinStep : chStep.IsLinear :=
    domChain_append_isLinear _ _
      (domChain_append_isLinear _ _
        (domChain_append_isLinear _ _
          (domChain_append_isLinear _ _ (domChain_isWeakLinear_imp_isLinear ch1 hwl1)
            (domChain_isWeakLinear_imp_isLinear ch2 hwl2))
          (domChain_isWeakLinear_imp_isLinear ch3 hwl3))
        (domChain_isWeakLinear_imp_isLinear ch4 hwl4))
      ⟨trivial, trivial, trivial⟩
  have hfwd' : ∀ c ∈ liftCNF k Γ ++ Δ, clauseToCPLineq (mapClause φ' c) ∈ cfgNext.core := by
    intro c hc; rcases List.mem_append.mp hc with hG | hD
    · rcases List.mem_map.mp hG with ⟨g, hg, rfl⟩
      have heq : mapClause φ' (liftClause k g) = mapClause φ g := by
        dsimp only [mapClause, liftClause]; rw [List.map_map]
        refine List.map_congr_left fun l _ => ?_
        dsimp only [Function.comp]; congr 1
        dsimp only [φ', extBlockMap, liftLit]; simp only [Fin.val_castAdd, dite_eq_left l.var.isLt]
      rw [heq]; exact List.mem_append.mpr (Or.inr (hcore_fwd g hg))
    · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨mapClause φ' c, List.mem_map.mpr ⟨c, hD, rfl⟩, rfl⟩))
  have hbwd' : ∀ C ∈ cfgNext.core, ∃ c ∈ liftCNF k Γ ++ Δ, C = clauseToCPLineq (mapClause φ' c) := by
    intro C hC; rcases List.mem_append.mp hC with hD | hG
    · rcases List.mem_map.mp hD with ⟨_, hmem, rfl⟩
      rcases List.mem_map.mp hmem with ⟨c, hc, rfl⟩
      exact ⟨c, List.mem_append.mpr (Or.inr hc), rfl⟩
    · obtain ⟨g, hg, rfl⟩ := hcore_bwd C hG
      refine ⟨liftClause k g, List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨g, hg, rfl⟩)), ?_⟩
      congr 1; dsimp only [mapClause, liftClause]; rw [List.map_map]
      refine (List.map_congr_left fun l _ => ?_).symm
      dsimp only [Function.comp]; congr 1
      dsimp only [φ', extBlockMap, liftLit]; simp only [Fin.val_castAdd, dite_eq_left l.var.isLt]
  have hclen' : cfgNext.core.length ≤ (liftCNF k Γ ++ Δ).length := by
    simp [cfgNext, coreNew, cnfToPB, mapCNF, liftCNF]; omega
  refine ⟨φ', cfgNext, chStep, hφ'_inj, hφ'_lt, rfl, hord0, hfwd', hbwd', hclen', hlinStep, ?_⟩
  set S := ERPLSStep.size (.erRule Γ Δ deriv)
  have hDlen_le : Δ.length ≤ cnfSize Δ := cnf_length_le_cnfSize Δ
  have hstep_sz : k + cnfSize Δ + (extC + deriv.resDeriv.steps.length) + 1 ≤ S := by
    dsimp only [S, ERPLSStep.size, ERDeriv.size, DAGResDeriv.size, extC]; omega
  have hS_pos : 1 ≤ S := by omega
  have hB2 : B ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right B (by omega)
  have hB3 : B ^ 2 ≤ B ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hSB_le : S * B ≤ S * B ^ 2 := Nat.mul_le_mul_left S hB2
  have hSB2_le : S * B ^ 2 ≤ S * B ^ 3 := Nat.mul_le_mul_left S hB3
  have hSB_pos : 4 ≤ S * B := Nat.mul_le_mul hS_pos hB4
  have hsz1_le : ch1.size ≤ 30 * (S * B) := by
    have h0 : cfg.derived.length = 0 := by rw [hder]; rfl
    have h1 : 3 * deriv.extCount * (cfg.core.length + 0 + 3 * deriv.extCount + 20) ≤ (3 * S) * (9 * B) :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [h0] at hsz1
    have h2 : (3 * S) * (9 * B) = 27 * (S * B) := by ring
    omega
  have hsz2_le : ch2.size ≤ 40 * (S * B) := by
    have hc1 : cfg1.core.length ≤ B := by simp [cfg1]; omega
    have hd1 : cfg1.derived.length ≤ 3 * extC := by simp [cfg1, hder]; omega
    have h1 : 3 * k * (cfg1.core.length + cfg1.derived.length + 3 * k + 20) ≤ (3 * S) * (12 * B) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (3 * S) * (12 * B) = 36 * (S * B) := by ring
    omega
  have hsz3_le : ch3.size ≤ 200 * (S * B ^ 2) := by
    have hdlen : (cnfToPB (mapCNF srcMap Δ)).length = Δ.length := by simp [cnfToPB, mapCNF]
    have hres_len : dResCP.steps.length ≤ (deriv.resDeriv.steps.length + Δ.length) * (6 * N + 4) := by
      dsimp only [dResCP]; rw [cpDerivCastTarget_steps_length]
      dsimp only [cpDerivWeakenSub, CPDeriv.remap]; rw [List.length_map]
      simp only [DAGResDeriv.mapVars, mapCNF, List.length_map] at hdResCP0; exact hdResCP0
    rw [hdlen] at hsz3
    have hmul1 : (deriv.resDeriv.steps.length + Δ.length) * (6 * N + 4) ≤ (2 * S) * (7 * B) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h1 : (2 * S) * (7 * B) = 14 * (S * B) := by ring
    have hmul1' : dResCP.steps.length + 3 ≤ 15 * (S * B) := by omega
    have hmul2 : Δ.length * (dResCP.steps.length + 3) ≤ B * (15 * (S * B)) :=
      Nat.mul_le_mul (by omega) hmul1'
    have h3 : B * (15 * (S * B)) = 15 * (S * B ^ 2) := by ring
    omega
  have hsz4_le : ch4.size ≤ 20 * (S * B ^ 2) := by
    have hdlen : (cnfToPB (mapCNF φ' Δ)).length = Δ.length := by simp [cnfToPB, mapCNF]
    rw [hdlen] at hsz4
    have hmul : Δ.length * (dRew.steps.length + 3) ≤ S * (5 * B) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h1 : S * (5 * B) = 5 * (S * B) := by ring
    omega
  have ha := DomChain.append_size (((ch1.append ch2).append ch3).append ch4) (.cons stTr (.cons stDel (.nil _)))
  have hb := DomChain.append_size ((ch1.append ch2).append ch3) ch4
  have hc := DomChain.append_size (ch1.append ch2) ch3
  have hd := DomChain.append_size ch1 ch2
  have htr_sz : (DomChain.cons stTr (.cons stDel (.nil _))).size = 3 := rfl
  dsimp only [chStep]; omega

/-- Pure-arithmetic size bound helper for `linDom_sim_domRule_step`. -/
private theorem domRule_step_size_arith
    (N curN k extA extB coreLen clen rA rB S B
     sz1 sz2 sz3 sz4 dNeg dA dAdd dBlt d24 dDom : Nat)
    (hB4 : 4 ≤ B) (hBN : N ≤ B) (hBG : coreLen ≤ B) (hBS : S ≤ B)
    (hcurN : curN ≤ N) (haddN : 13 * curN + 3 ≤ N)
    (hstep : k + clen + (extA + rA) + (extB + rB) + 1 ≤ S)
    (hsz1 : sz1 ≤ 3 * k * (coreLen + 3 * k + 20) + 1)
    (hsz2 : sz2 ≤ 3 * extA * (coreLen + 3 * k + 3 * extA + 20) + 1)
    (hsz3 : sz3 ≤ 3 * (13 * curN + 3) * (coreLen + 3 * extA + 3 * k + 3 * (13 * curN + 3) + 20) + 1)
    (hsz4 : sz4 ≤ 3 * extB * (coreLen + 3 * (13 * curN + 3) + 3 * extA + 3 * k + 3 * extB + 20) + 1)
    (hdNeg : dNeg ≤ (6 * N + 2) * clen)
    (hdA : dA ≤ (rA + B) * (6 * N + 4))
    (hdAdd : dAdd ≤ (curN + 1) * (90 * (6 * (curN + k + (13 * curN + 3)) + 4) + 6 * curN + 20))
    (hdBlt : dBlt ≤ (2 * rB + 30 * curN + 20) * (6 * N + 4))
    (hd24 : d24 ≤ 50 * curN + 12)
    (hDom : dDom ≤ (10 * B + dNeg + dA + B + 4) + (10 * B + dNeg + dAdd + dBlt + d24 + 6) +
      (10 * B + dNeg + dAdd + dBlt + d24 + 4) + 10) :
    7 + sz1 + sz2 + sz3 + sz4 + (dDom + 6) ≤ 6000 * (S * B ^ 3) := by
  have hS1 : 1 ≤ S := by omega
  have hB2 : B ≤ B ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right B (by omega)
  have hB3 : B ^ 2 ≤ B ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hSB : B ≤ S * B := Nat.le_mul_of_pos_left B hS1
  have hSB2 : B ^ 2 ≤ S * B ^ 2 := Nat.le_mul_of_pos_left _ hS1
  have hSB_le : S * B ≤ S * B ^ 2 := Nat.mul_le_mul_left S hB2
  have hSB2_le : S * B ^ 2 ≤ S * B ^ 3 := Nat.mul_le_mul_left S hB3
  have hSB_pos : 4 ≤ S * B := Nat.mul_le_mul hS1 hB4
  have hB2_pos : 4 ≤ B ^ 2 := hB4.trans hB2
  have h1 : 3 * k * (coreLen + 3 * k + 20) ≤ (3 * S) * (9 * B) := Nat.mul_le_mul (by omega) (by omega)
  have h1e : (3 * S) * (9 * B) = 27 * (S * B) := by ring
  have h2 : 3 * extA * (coreLen + 3 * k + 3 * extA + 20) ≤ (3 * S) * (12 * B) := Nat.mul_le_mul (by omega) (by omega)
  have h2e : (3 * S) * (12 * B) = 36 * (S * B) := by ring
  have h3 : 3 * (13 * curN + 3) * (coreLen + 3 * extA + 3 * k + 3 * (13 * curN + 3) + 20) ≤
      (3 * B) * (15 * B) := Nat.mul_le_mul (by omega) (by omega)
  have h3e : (3 * B) * (15 * B) = 45 * B ^ 2 := by ring
  have h4 : 3 * extB * (coreLen + 3 * (13 * curN + 3) + 3 * extA + 3 * k + 3 * extB + 20) ≤
      (3 * S) * (18 * B) := Nat.mul_le_mul (by omega) (by omega)
  have h4e : (3 * S) * (18 * B) = 54 * (S * B) := by ring
  have hNeg : (6 * N + 2) * clen ≤ (7 * B) * S := Nat.mul_le_mul (by omega) (by omega)
  have hNege : (7 * B) * S = 7 * (S * B) := by ring
  have hA : (rA + B) * (6 * N + 4) ≤ (2 * B) * (7 * B) := Nat.mul_le_mul (by omega) (by omega)
  have hAe : (2 * B) * (7 * B) = 14 * B ^ 2 := by ring
  have hAdd : (curN + 1) * (90 * (6 * (curN + k + (13 * curN + 3)) + 4) + 6 * curN + 20) ≤
      B * (1800 * B) := Nat.mul_le_mul (by omega) (by omega)
  have hAdde : B * (1800 * B) = 1800 * B ^ 2 := by ring
  have hBlt : (2 * rB + 30 * curN + 20) * (6 * N + 4) ≤ (2 * S + 35 * B) * (7 * B) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hBlte : (2 * S + 35 * B) * (7 * B) = 14 * (S * B) + 245 * B ^ 2 := by ring
  omega

/-- Single `ERPLSStep.domRule` simulation step inside `linDom_p_simulates_erPLS`. -/
private theorem linDom_sim_domRule_step {N curN k : Nat} {Γ : CNF curN} {C : Clause curN}
    {Δ : ExtAxiomBlock curN k} {ω : Fin curN → Fin (curN + k)}
    (derivA : ERDeriv (liftCNF k Γ ++ Δ.clauses ++ liftCNF k (clauseNegCNF C)) (liftCNF 0 (mapCNF ω Γ)))
    (derivB : ERDeriv (liftCNF (2 * curN + 3) (liftCNF k Γ ++ Δ.clauses ++ liftCNF k (clauseNegCNF C)) ++
      substLexLeCNF ω) [[]])
    (used : Nat) (φ : Fin curN → Fin N)
    (hφ_inj : Function.Injective φ) (hφ_lt : ∀ i, (φ i).val < used)
    (hAuxN : used + (k + derivA.extCount + (13 * curN + 3) + derivB.extCount) ≤ N)
    (cfg : DomConfig N) (hder : cfg.derived = [])
    (_hord0 : ∃ h : cfg.orderArity = 0, cfg.order = h ▸ trivialPreorder)
    (hcore_fwd : ∀ c ∈ Γ, clauseToCPLineq (mapClause φ c) ∈ cfg.core)
    (hcore_bwd : ∀ X ∈ cfg.core, ∃ c ∈ Γ, X = clauseToCPLineq (mapClause φ c))
    (hcore_len : cfg.core.length ≤ Γ.length)
    (B : Nat) (hB4 : 4 ≤ B) (hBN : N ≤ B) (hBG : Γ.length ≤ B)
    (hBS : ERPLSStep.size (.domRule Γ C Δ ω derivA derivB) ≤ B) :
    ∃ (cfgNext : DomConfig N) (chStep : DomChain cfg cfgNext),
      cfgNext.derived = [] ∧
      (∃ h : cfgNext.orderArity = 0, cfgNext.order = h ▸ trivialPreorder) ∧
      (∀ c ∈ C :: Γ, clauseToCPLineq (mapClause φ c) ∈ cfgNext.core) ∧
      (∀ X ∈ cfgNext.core, ∃ c ∈ C :: Γ, X = clauseToCPLineq (mapClause φ c)) ∧
      cfgNext.core.length ≤ (C :: Γ).length ∧
      chStep.IsLinear ∧
      chStep.size ≤ 6000 * (ERPLSStep.size (.domRule Γ C Δ ω derivA derivB) * B ^ 3) := by
  have hcore_zero : ∀ X ∈ cfg.core, ∀ v : Fin N, used ≤ v.val → X.coeffs v = 0 := by
    intro X hX v hv
    obtain ⟨c, _, rfl⟩ := hcore_bwd X hX
    dsimp only [clauseToCPLineq, mapClause]; rw [intSum_map]
    refine intSum_zero_of_all_loc fun l _ => ?_
    have hne : φ l.var ≠ v := fun e => by have := hφ_lt l.var; have := congrArg Fin.val e; omega
    simp [beq_eq_false_iff_ne.mpr hne]
  let extA := derivA.extCount; let extB := derivB.extCount
  let addN := 13 * curN + 3
  -- 1. OrderChange to `lexOrderSpec curN` on `φ`
  let cfgOrd : DomConfig N :=
    ⟨cfg.core, [], curN, (lexOrderSpec curN).toPreorder, (lexOrderSpec curN).cpPreorderProof, φ⟩
  let stOrd1 : DomStep cfg cfgOrd :=
    DomStep.orderChange cfg hder curN (lexOrderSpec curN).toPreorder (lexOrderSpec curN).cpPreorderProof φ
  have hlinOrd : IsLinOrTrivCfg cfgOrd := Or.inr ⟨lexOrderSpec curN, rfl⟩
  have hord_lt0 : ∀ i : Fin cfgOrd.orderArity, (cfgOrd.orderVars i).val < used := hφ_lt
  -- 2. Add 4 extension blocks: `Δ`, `derivA.extBlock`, `adderExtBlock ω`, `derivB.extBlock`
  let ψΔ : Fin (curN + k) → Fin N := extBlockMap used φ (by omega)
  have hψΔ_lt : ∀ i, (ψΔ i).val < used + k := fun i => by
    dsimp only [ψΔ, extBlockMap]; split_ifs with h
    · have := hφ_lt ⟨i.val, h⟩; omega
    · dsimp only; omega
  obtain ⟨D1, ch1, hwl1, hcl1, hzero1, hD1len, hsz1⟩ :=
    linDom_add_extBlock φ hφ_lt (by omega) cfgOrd hlinOrd Δ hcore_zero (fun _ h => by cases h) hord_lt0
  let cfg1 : DomConfig N := { cfgOrd with derived := D1 ++ [] }
  let ψA : Fin (curN + k + extA) → Fin N := extBlockMap (used + k) ψΔ (by omega)
  obtain ⟨D2, ch2, hwl2, hcl2, hzero2, hD2len, hsz2⟩ :=
    linDom_add_extBlock ψΔ hψΔ_lt (by omega) cfg1 hlinOrd derivA.extBlock
      (fun X hX v hv => hcore_zero X hX v (by omega))
      (fun X hX v hv => (List.mem_append.mp hX).elim (fun h => hzero1 X h v hv) (fun h => by cases h))
      (fun i => Nat.lt_of_lt_of_le (hord_lt0 i) (by omega))
  let cfg2 : DomConfig N := { cfg1 with derived := D2 ++ cfg1.derived }
  let ψAdd : Fin (curN + k + addN) → Fin N := extBlockMap (used + k + extA) ψΔ (by omega)
  have hψAdd_lt : ∀ i, (ψAdd i).val < used + k + extA + addN := fun i => by
    dsimp only [ψAdd, extBlockMap]; split_ifs with h
    · have := hψΔ_lt ⟨i.val, h⟩; omega
    · dsimp only; omega
  obtain ⟨D3, ch3, hwl3, hcl3, hzero3, hD3len, hsz3⟩ :=
    linDom_add_extBlock ψΔ (fun i => Nat.lt_of_lt_of_le (hψΔ_lt i) (by omega)) (by omega)
      cfg2 hlinOrd (adderExtBlock ω)
      (fun X hX v hv => hcore_zero X hX v (by omega))
      (fun X hX v hv => (List.mem_append.mp hX).elim (fun h => hzero2 X h v hv)
        (fun h => (List.mem_append.mp h).elim (fun h' => hzero1 X h' v (by omega)) (fun h' => by cases h')))
      (fun i => Nat.lt_of_lt_of_le (hord_lt0 i) (by omega))
  let cfg3 : DomConfig N := { cfg2 with derived := D3 ++ cfg2.derived }
  let ψB0 : Fin (curN + k + (2 * curN + 3)) → Fin N := fun v => ψAdd (adderVarMap curN k v)
  have hψB0_lt : ∀ i, (ψB0 i).val < used + k + extA + addN := fun i => hψAdd_lt _
  let ψB : Fin (curN + k + (2 * curN + 3) + extB) → Fin N :=
    extBlockMap (used + k + extA + addN) ψB0 (by omega)
  obtain ⟨D4, ch4, hwl4, hcl4, _, hD4len, hsz4⟩ :=
    linDom_add_extBlock ψB0 hψB0_lt (by omega) cfg3 hlinOrd derivB.extBlock
      (fun X hX v hv => hcore_zero X hX v (by omega))
      (fun X hX v hv => (List.mem_append.mp hX).elim (fun h => hzero3 X h v hv)
        (fun h => (List.mem_append.mp h).elim (fun h' => hzero2 X h' v (by omega))
          (fun h' => (List.mem_append.mp h').elim (fun h'' => hzero1 X h'' v (by omega)) (fun h'' => by cases h''))))
      (fun i => Nat.lt_of_lt_of_le (hord_lt0 i) (by omega))
  let cfg4 : DomConfig N := { cfg3 with derived := D4 ++ cfg3.derived }
  -- 3. Witness substitution `ω_pb` & negative units `dNegC`
  let C_pb : CPLineq N := clauseToCPLineq (mapClause φ C)
  let prem4 : PBFormula N := cfg4.core ++ cfg4.derived ++ [cpNeg C_pb]
  let fSubst : Fin N → Fin N := fun v => match findPreimg φ v with | some i => ψΔ (ω i) | none => v
  let ω_pb : PBSubst N := fun v => .ofLit ⟨fSubst v, true⟩
  have hω_φ : ∀ i : Fin curN, fSubst (φ i) = ψΔ (ω i) := fun i => by
    dsimp only [fSubst]; rw [findPreimg_apply hφ_inj i]
  have hNegSub : ∀ X ∈ [cpNeg C_pb], X ∈ prem4 := fun X hX => by
    simp only [List.mem_singleton] at hX; subst hX
    exact List.mem_append.mpr (Or.inr List.mem_cons_self)
  obtain ⟨dNegC0, hdNegC0⟩ := cpDeriv_negClause_to_units (mapClause φ C)
  let dNegC : CPDeriv prem4 (cnfToPB (clauseNegCNF (mapClause φ C))) := cpDerivWeakenSub hNegSub dNegC0
  let G_neg := cnfToPB (clauseNegCNF (mapClause φ C))
  let dPremNeg : CPDeriv prem4 (prem4 ++ G_neg) :=
    (cpDerivOfSub prem4 prem4 (fun _ h => h)).combine dNegC
  have hψΔ_lift : ∀ c : Clause curN, mapClause ψΔ (liftClause k c) = mapClause φ c := fun c => by
    dsimp only [mapClause, liftClause]; rw [List.map_map]
    exact List.map_congr_left fun l _ => by
      dsimp only [Function.comp]; congr 1
      dsimp only [ψΔ, extBlockMap, liftLit]; simp only [Fin.val_castAdd, dite_eq_left l.var.isLt]
  have hψA_lift : ∀ c : Clause (curN + k), mapClause ψA (liftClause extA c) = mapClause ψΔ c := fun c => by
    dsimp only [mapClause, liftClause]; rw [List.map_map]
    exact List.map_congr_left fun l _ => by
      dsimp only [Function.comp]; congr 1
      dsimp only [ψA, extBlockMap, liftLit]; simp only [Fin.val_castAdd, dite_eq_left l.var.isLt]
  have hψB0_lift : ∀ c : Clause (curN + k), mapClause ψB0 (liftClause (2 * curN + 3) c) = mapClause ψΔ c := fun c => by
    dsimp only [mapClause, liftClause]; rw [List.map_map]
    refine List.map_congr_left fun l _ => ?_
    dsimp only [Function.comp]; congr 1
    dsimp only [ψB0, adderVarMap, ψAdd, extBlockMap, liftLit]
    simp only [Fin.val_castAdd, dite_eq_left l.var.isLt]
  have hψB_lift : ∀ c : Clause (curN + k + (2 * curN + 3)),
      mapClause ψB (liftClause extB c) = mapClause ψB0 c := fun c => by
    dsimp only [mapClause, liftClause]; rw [List.map_map]
    exact List.map_congr_left fun l _ => by
      dsimp only [Function.comp]; congr 1
      dsimp only [ψB, extBlockMap, liftLit]; simp only [Fin.val_castAdd, dite_eq_left l.var.isLt]
  -- 4. Part A: `dCoreω : CPDeriv prem4 (ω_pb.applyPB cfg4.core)`
  obtain ⟨dA0, hdA0⟩ := dagResDeriv_to_cpDeriv
    (derivA.resDeriv.mapVars ψA
      (F' := mapCNF ψA (liftCNF extA (liftCNF k Γ ++ Δ.clauses ++ liftCNF k (clauseNegCNF C)) ++
        derivA.extBlock.clauses))
      (fun c hc => List.mem_map.mpr ⟨c, hc, rfl⟩))
  have hPremA_sub : ∀ X ∈ cnfToPB (mapCNF ψA (liftCNF extA
      (liftCNF k Γ ++ Δ.clauses ++ liftCNF k (clauseNegCNF C)) ++ derivA.extBlock.clauses)),
      X ∈ prem4 ++ G_neg := by
    intro X hX; rcases List.mem_map.mp hX with ⟨_, hc, rfl⟩
    rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩
    rcases List.mem_append.mp hc0 with hL | hExt
    · rcases List.mem_map.mp hL with ⟨c1, hc1, rfl⟩
      rw [hψA_lift c1]
      rcases List.mem_append.mp hc1 with hGD | hNeg
      · rcases List.mem_append.mp hGD with hG | hD
        · rcases List.mem_map.mp hG with ⟨g, hg, rfl⟩
          rw [hψΔ_lift g]
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr
            (Or.inl (hcore_fwd g hg))))))
        · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr
            (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr
              (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl
                (hcl1 _ (List.mem_map.mpr ⟨c1, hD, rfl⟩)))))))))))))))
      · rcases List.mem_map.mp hNeg with ⟨nc, hnc, rfl⟩
        rw [hψΔ_lift nc]
        have hneg_eq : mapCNF φ (clauseNegCNF C) = clauseNegCNF (mapClause φ C) := by
          dsimp only [mapCNF, clauseNegCNF, mapClause]; rw [List.map_map, List.map_map]
          exact List.map_congr_left fun l _ => by simp [mapClause, Lit.neg]
        refine List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨mapClause φ nc, ?_, rfl⟩))
        rw [← hneg_eq]; exact List.mem_map.mpr ⟨nc, hnc, rfl⟩
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inr (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr
          (List.mem_append.mpr (Or.inl (hcl2 _ (List.mem_map.mpr ⟨c0, hExt, rfl⟩)))))))))))))
  have hCoreω_sub : ∀ X ∈ ω_pb.applyPB cfg4.core,
      X ∈ cnfToPB (mapCNF ψA (mapCNF (embedOutVars derivA.outVar) (liftCNF 0 (mapCNF ω Γ)))) := by
    intro X hX; rcases List.mem_map.mp hX with ⟨C0, hC0, rfl⟩
    obtain ⟨g, hg, rfl⟩ := hcore_bwd C0 hC0
    have heq1 : ω_pb.applyCPLineq (clauseToCPLineq (mapClause φ g)) =
        clauseToCPLineq (mapClause ψA (mapClause (embedOutVars derivA.outVar)
          (liftClause 0 (mapClause ω g)))) := by
      rw [applyCPLineq_posVar_clause fSubst (mapClause φ g)]
      congr 1; dsimp only [mapClause, liftClause]
      simp only [List.map_map]; refine List.map_congr_left fun l _ => ?_
      dsimp only [Function.comp]; congr 1
      dsimp only [embedOutVars, ψA, extBlockMap, liftLit]
      simp only [Fin.val_castAdd, hω_φ l.var, dite_eq_left (ω l.var).isLt]
    rw [heq1]
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_,
      List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨g, hg, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  let dCoreω : CPDeriv prem4 (ω_pb.applyPB cfg4.core) :=
    cpDerivCompose (cpDerivCompose dPremNeg (cpDerivWeakenSub hPremA_sub dA0))
      (cpDerivOfSub _ _ hCoreω_sub)
  -- 5. Part B: `adderExtBlock` + `Proposition 25` + `Lemma 24` -> `dLt : CPDeriv prem4 [L_lt]`
  obtain ⟨dAddRaw, hdAddRaw⟩ := adderExtBlock_cpDeriv_substLexLeDefs ω
  have hAddSub : ∀ X ∈ (cnfToPB (adderExtBlock ω).clauses).map (embedCPLineq ψAdd), X ∈ prem4 := by
    intro X hX; rcases List.mem_map.mp hX with ⟨_, hC, rfl⟩
    rcases List.mem_map.mp hC with ⟨c, hc, rfl⟩
    rw [embedCPLineq_clauseToCPLineq_any ψAdd c]
    exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
      (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl
        (hcl3 _ (List.mem_map.mpr ⟨c, hc, rfl⟩)))))))))
  have hAddTgt : (cnfToPB (mapCNF (adderVarMap curN k) (substLexLeDefsCNF ω))).map (embedCPLineq ψAdd) =
      cnfToPB (mapCNF ψB0 (substLexLeDefsCNF ω)) := by
    dsimp only [cnfToPB, mapCNF]; simp only [List.map_map]
    refine List.map_congr_left fun c _ => ?_
    dsimp only [Function.comp]; rw [embedCPLineq_clauseToCPLineq_any ψAdd]
    congr 1; dsimp only [mapClause, ψB0]; rw [List.map_map]; rfl
  let dAdd0 : CPDeriv prem4 (cnfToPB (mapCNF ψB0 (substLexLeDefsCNF ω))) :=
    cpDerivCastTarget hAddTgt (cpDerivWeakenSub hAddSub (cpDerivMapVars ψAdd dAddRaw))
  let G_defs := cnfToPB (mapCNF ψB0 (substLexLeDefsCNF ω))
  let dPremB : CPDeriv prem4 ((prem4 ++ G_neg) ++ G_defs) := dPremNeg.combine dAdd0
  obtain ⟨dB_lt_dag, hdB_lt_dag⟩ := dagRes_neg_le_to_lt_ext ω derivB.extBlock.clauses derivB.resDeriv
  obtain ⟨dB_lt_cp, hdB_lt_cp⟩ := dagResDeriv_to_cpDeriv
    (dB_lt_dag.mapVars ψB
      (F' := mapCNF ψB (liftCNF extB (liftCNF (2 * curN + 3)
        (liftCNF k Γ ++ Δ.clauses ++ liftCNF k (clauseNegCNF C)) ++ substLexLeDefsCNF ω) ++
        derivB.extBlock.clauses))
      (fun c hc => List.mem_map.mpr ⟨c, hc, rfl⟩))
  have hPremB_sub : ∀ X ∈ cnfToPB (mapCNF ψB (liftCNF extB (liftCNF (2 * curN + 3)
      (liftCNF k Γ ++ Δ.clauses ++ liftCNF k (clauseNegCNF C)) ++ substLexLeDefsCNF ω) ++
      derivB.extBlock.clauses)), X ∈ (prem4 ++ G_neg) ++ G_defs := by
    intro X hX; rcases List.mem_map.mp hX with ⟨_, hc, rfl⟩
    rcases List.mem_map.mp hc with ⟨c0, hc0, rfl⟩
    rcases List.mem_append.mp hc0 with hL | hExt
    · rcases List.mem_map.mp hL with ⟨c1, hc1, rfl⟩
      rw [hψB_lift c1]
      rcases List.mem_append.mp hc1 with hMain | hDefs
      · rcases List.mem_map.mp hMain with ⟨c2, hc2, rfl⟩
        rw [hψB0_lift c2]
        rcases List.mem_append.mp hc2 with hGD | hNeg
        · rcases List.mem_append.mp hGD with hG | hD
          · rcases List.mem_map.mp hG with ⟨g, hg, rfl⟩
            rw [hψΔ_lift g]
            exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr
              (Or.inl (List.mem_append.mpr (Or.inl (hcore_fwd g hg))))))))
          · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr
              (Or.inl (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr
                (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr
                  (List.mem_append.mpr (Or.inl (hcl1 _ (List.mem_map.mpr ⟨c2, hD, rfl⟩)))))))))))))))))
        · rcases List.mem_map.mp hNeg with ⟨nc, hnc, rfl⟩
          rw [hψΔ_lift nc]
          have hneg_eq : mapCNF φ (clauseNegCNF C) = clauseNegCNF (mapClause φ C) := by
            dsimp only [mapCNF, clauseNegCNF, mapClause]; rw [List.map_map, List.map_map]
            exact List.map_congr_left fun l _ => by simp [mapClause, Lit.neg]
          refine List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
            (List.mem_map.mpr ⟨mapClause φ nc, ?_, rfl⟩))))
          rw [← hneg_eq]; exact List.mem_map.mpr ⟨nc, hnc, rfl⟩
      · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
          ⟨mapClause ψB0 c1, List.mem_map.mpr ⟨c1, hDefs, rfl⟩, rfl⟩))
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inl (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl
          (hcl4 _ (List.mem_map.mpr ⟨c0, hExt, rfl⟩)))))))))))
  let mapIdx : Fin (4 * curN + 1 + 2) → Fin (curN + k + (2 * curN + 3)) := fun v =>
    if h1 : v.val < curN then ⟨v.val, by omega⟩
    else if h2 : v.val < 2 * curN then ⟨(ω ⟨v.val - curN, by omega⟩).val, by omega⟩
    else ⟨curN + k + (v.val - 2 * curN), by omega⟩
  let swapRev : Fin (4 * curN + 1) → Fin (4 * curN + 1 + 2) := fun v =>
    if h1 : v.val < curN then ⟨curN + (curN - 1 - v.val), by omega⟩
    else if h2 : v.val < 2 * curN then ⟨curN - 1 - (v.val - curN), by omega⟩
    else ⟨v.val, by omega⟩
  let fTot : Fin (4 * curN + 1) → Fin N := fun v => ψB0 (mapIdx (swapRev v))
  have hLtPrem : (cnfToPB (pLtCNF curN)).map (embedCPLineq fTot) =
      cnfToPB (mapCNF ψB (liftCNF extB (substLexLtCNF ω))) := by
    dsimp only [cnfToPB, substLexLtCNF, liftCNF, mapCNF]; simp only [List.map_map]
    refine List.map_congr_left fun c _ => ?_
    dsimp only [Function.comp]
    rw [embedCPLineq_clauseToCPLineq_any fTot c, hψB_lift]
    congr 1; dsimp only [mapClause, fTot]; simp only [List.map_map]; rfl
  obtain ⟨dL24, hdL24⟩ := cpDeriv_pLt_to_lLt curN
  let dL24_w : CPDeriv (cnfToPB (mapCNF ψB (liftCNF extB (substLexLtCNF ω))))
      [embedCPLineq fTot (lLtIneq curN)] :=
    cpDerivCastTarget (by rfl) (cpDerivWeakenSub (fun X hX => by rw [← hLtPrem]; exact hX)
      (cpDerivMapVars fTot dL24))
  let dLt : CPDeriv prem4 [embedCPLineq fTot (lLtIneq curN)] :=
    cpDerivCompose (cpDerivCompose dPremB (cpDerivWeakenSub hPremB_sub dB_lt_cp)) dL24_w
  -- 6. Connect `embedCPLineq fTot (lLtIneq curN)` to `orderPullback` and `orderPushforward`
  have hfX : ∀ j : Fin curN, fTot ⟨j.val, by omega⟩ = ψΔ (ω ⟨curN - 1 - j.val, by omega⟩) := fun j => by
    have h1 : swapRev ⟨j.val, by omega⟩ = ⟨curN + (curN - 1 - j.val), by omega⟩ := by
      apply Fin.ext; dsimp only [swapRev]; rw [dite_eq_left j.isLt]
    have h2 : mapIdx (swapRev ⟨j.val, by omega⟩) = ⟨(ω ⟨curN - 1 - j.val, by omega⟩).val, by omega⟩ := by
      rw [h1]; apply Fin.ext; dsimp only [mapIdx]
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]; dsimp only
      congr 2; apply Fin.ext; dsimp only; omega
    dsimp only [fTot]; rw [h2]; dsimp only [ψB0, adderVarMap, ψAdd, extBlockMap]
    have hlt := (ω ⟨curN - 1 - j.val, by omega⟩).isLt
    rw [dite_eq_left hlt, dite_eq_left hlt]
  have hfY : ∀ j : Fin curN, fTot ⟨curN + j.val, by omega⟩ = φ ⟨curN - 1 - j.val, by omega⟩ := fun j => by
    have h1 : swapRev ⟨curN + j.val, by omega⟩ = ⟨curN - 1 - j.val, by omega⟩ := by
      apply Fin.ext; dsimp only [swapRev]
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]; dsimp only; omega
    have h2 : mapIdx (swapRev ⟨curN + j.val, by omega⟩) = ⟨curN - 1 - j.val, by omega⟩ := by
      rw [h1]; apply Fin.ext; dsimp only [mapIdx]; rw [dite_eq_left (by omega)]
    have h3 : adderVarMap curN k ⟨curN - 1 - j.val, by omega⟩ = ⟨curN - 1 - j.val, by omega⟩ := by
      apply Fin.ext; dsimp only [adderVarMap]; rw [dite_eq_left (by omega)]
    have h4 : ψAdd ⟨curN - 1 - j.val, by omega⟩ = ψΔ ⟨curN - 1 - j.val, by omega⟩ := by
      dsimp only [ψAdd, extBlockMap]; rw [dite_eq_left (by omega)]
    dsimp only [fTot, ψB0]; rw [h2, h3, h4]
    dsimp only [ψΔ, extBlockMap]; rw [dite_eq_left (by omega)]
  have hLlt_eq := embedCPLineq_lLtIneq_eq φ ψΔ ω fTot hfX hfY
  have hPull_eq : cfg4.orderPullback ω_pb =
      [instantiateLineq (fun i => .ofLit ⟨ψΔ (ω i), true⟩) (fun i => .ofLit ⟨φ i, true⟩)
        (lexOrderSpec curN).leLineq] := by
    change [instantiateLineq (fun i => ω_pb (φ i)) (fun i => .ofLit ⟨φ i, true⟩)
      (lexOrderSpec curN).leLineq] = _
    have hf : (fun i : Fin curN => ω_pb (φ i)) = fun i => .ofLit ⟨ψΔ (ω i), true⟩ := by
      funext i; dsimp only [ω_pb]; rw [hω_φ i]
    rw [hf]
  have hPush_eq : cfg4.orderPushforward ω_pb =
      [instantiateLineq (fun i => .ofLit ⟨φ i, true⟩) (fun i => .ofLit ⟨ψΔ (ω i), true⟩)
        (lexOrderSpec curN).leLineq] := by
    change [instantiateLineq (fun i => .ofLit ⟨φ i, true⟩) (fun i => ω_pb (φ i))
      (lexOrderSpec curN).leLineq] = _
    have hf : (fun i : Fin curN => ω_pb (φ i)) = fun i => .ofLit ⟨ψΔ (ω i), true⟩ := by
      funext i; dsimp only [ω_pb]; rw [hω_φ i]
    rw [hf]
  have hscale1 : ∀ X : CPLineq N, X.scale 1 = X := fun X =>
    cpLineq_ext (fun _ => by simp [CPLineq.scale]) (by simp [CPLineq.scale])
  have hdPull_ex : ∃ d : CPDeriv prem4 (cfg4.orderPullback ω_pb),
      d.steps.length ≤ dLt.steps.length + 6 := by
    by_cases hc0 : curN = 0
    · have hz : [.zero N] = cfg4.orderPullback ω_pb := by
        rw [hPull_eq, instantiate_leLineq_pos]
        refine congrArg (· :: []) (cpLineq_ext (fun u => ?_) rfl)
        exact (intSum_zero_of_all_loc fun i _ => absurd i.isLt (by omega)).symm
      exact ⟨cpDerivCastTarget hz (cpDerivOfZero prem4),
        by rw [cpDerivCastTarget_steps_length]; dsimp only [cpDerivOfZero]; simp⟩
    · have hNpos : 0 < N := by have := hφ_lt ⟨0, by omega⟩; omega
      let dNeg1 : CPDeriv prem4 [CPLineq.add ⟨fun w => if w == (⟨0, hNpos⟩ : Fin N) then 1 else 0, 0⟩
          (CPLineq.scale 1 ⟨fun w => if w == (⟨0, hNpos⟩ : Fin N) then -1 else 0, -1⟩)] :=
        cpDerivAddScaled (cpDerivOfNonneg prem4 ⟨0, hNpos⟩) (cpDerivOfUpper prem4 ⟨0, hNpos⟩) 1
      have heqP : [CPLineq.add (embedCPLineq fTot (lLtIneq curN))
          (CPLineq.scale 1 (CPLineq.add ⟨fun w => if w == (⟨0, hNpos⟩ : Fin N) then 1 else 0, 0⟩
            (CPLineq.scale 1 ⟨fun w => if w == (⟨0, hNpos⟩ : Fin N) then -1 else 0, -1⟩)))] =
          cfg4.orderPullback ω_pb := by
        rw [hPull_eq, hscale1, hscale1, hLlt_eq, instantiate_leLineq_pos]
        refine congrArg (· :: []) (cpLineq_ext (fun u => ?_) ?_)
        · dsimp only [CPLineq.add]; split_ifs <;> omega
        · dsimp only [CPLineq.add]; omega
      refine ⟨cpDerivCastTarget heqP (cpDerivAddScaled dLt dNeg1 1), ?_⟩
      rw [cpDerivCastTarget_steps_length, cpDerivAddScaled_steps_length]
      dsimp only [dNeg1]; rw [cpDerivAddScaled_steps_length]
      simp only [cpDerivOfNonneg, cpDerivOfUpper, List.length_singleton]; omega
  obtain ⟨dPull, hdPull⟩ := hdPull_ex
  let pushIneq := instantiateLineq (fun i => .ofLit ⟨φ i, true⟩)
    (fun i => .ofLit ⟨ψΔ (ω i), true⟩) (lexOrderSpec curN).leLineq
  have hPushMem : pushIneq ∈ prem4 ++ cfg4.orderPushforward ω_pb := by
    rw [hPush_eq]; exact List.mem_append.mpr (Or.inr List.mem_cons_self)
  have hContraEq : [CPLineq.add (embedCPLineq fTot (lLtIneq curN)) (CPLineq.scale 1 pushIneq)] =
      [cpContra N] := by
    rw [hscale1, hLlt_eq]; dsimp only [pushIneq]
    rw [instantiate_leLineq_pos, instantiate_leLineq_pos]
    refine congrArg (· :: []) (cpLineq_ext (fun u => ?_) (by simp [CPLineq.add, cpContra]))
    dsimp only [CPLineq.add, cpContra]; rw [← intSum_add]
    exact intSum_zero_of_all_loc fun i _ => by omega
  let dStrict : CPDeriv (prem4 ++ cfg4.orderPushforward ω_pb) [cpContra N] :=
    cpDerivCastTarget hContraEq
      (cpDerivAddScaled (cpDerivWeakenSub (fun X hX => List.mem_append.mpr (Or.inl hX)) dLt)
        (cpDerivOfMem _ pushIneq hPushMem) 1)
  -- 7. Dominance + Transfer + Deletion + OrderChange back to `trivialPreorder`
  let cfg5 : DomConfig N := { cfg4 with derived := C_pb :: cfg4.derived }
  let stDom : DomStep cfg4 cfg5 := DomStep.dominance cfg4 C_pb ω_pb (dCoreω.combine dPull) dStrict
  let coreNew := C_pb :: cfg.core
  let cfg6 : DomConfig N := { cfg5 with core := coreNew }
  let stTr : DomStep cfg5 cfg6 :=
    DomStep.transfer cfg5 coreNew
      (fun X hX => List.mem_cons_of_mem C_pb hX)
      (fun X hX => by
        simp only [coreNew, List.mem_cons] at hX
        rcases hX with rfl | hG
        · exact List.mem_append.mpr (Or.inr List.mem_cons_self)
        · exact List.mem_append.mpr (Or.inl hG))
  let cfg7 : DomConfig N := { cfg6 with derived := [] }
  let stDel : DomStep cfg6 cfg7 := DomStep.deletionDerived cfg6 [] (fun _ h => by cases h)
  let cfgNext : DomConfig N := ⟨coreNew, [], 0, trivialPreorder, trivialPreorderProof, Fin.elim0⟩
  let stOrd2 : DomStep cfg7 cfgNext :=
    DomStep.orderChange cfg7 rfl 0 trivialPreorder trivialPreorderProof Fin.elim0
  let chStep : DomChain cfg cfgNext :=
    .cons stOrd1 ((((ch1.append ch2).append ch3).append ch4).append
      (.cons stDom (.cons stTr (.cons stDel (.cons stOrd2 (.nil _))))))
  have hlinStep : chStep.IsLinear :=
    ⟨Or.inr ⟨lexOrderSpec curN, rfl⟩,
      domChain_append_isLinear _ _
        (domChain_append_isLinear _ _
          (domChain_append_isLinear _ _
            (domChain_append_isLinear _ _ (domChain_isWeakLinear_imp_isLinear ch1 hwl1)
              (domChain_isWeakLinear_imp_isLinear ch2 hwl2))
            (domChain_isWeakLinear_imp_isLinear ch3 hwl3))
          (domChain_isWeakLinear_imp_isLinear ch4 hwl4))
        ⟨trivial, trivial, trivial, Or.inl ⟨rfl, rfl⟩, trivial⟩⟩
  have hfwd' : ∀ c ∈ C :: Γ, clauseToCPLineq (mapClause φ c) ∈ cfgNext.core := fun c hc =>
    (List.mem_cons.mp hc).elim (fun e => e ▸ List.mem_cons_self) (fun h => List.mem_cons_of_mem _ (hcore_fwd c h))
  have hbwd' : ∀ X ∈ cfgNext.core, ∃ c ∈ C :: Γ, X = clauseToCPLineq (mapClause φ c) := fun X hX =>
    (List.mem_cons.mp hX).elim (fun e => ⟨C, List.mem_cons_self, e⟩)
      (fun h => let ⟨g, hg, he⟩ := hcore_bwd X h; ⟨g, List.mem_cons_of_mem _ hg, he⟩)
  have hclen' : cfgNext.core.length ≤ (C :: Γ).length := by simp [cfgNext, coreNew]; omega
  refine ⟨cfgNext, chStep, rfl, ⟨rfl, rfl⟩, hfwd', hbwd', hclen', hlinStep, ?_⟩
  let S := ERPLSStep.size (.domRule Γ C Δ ω derivA derivB)
  have hstep_sz : k + C.length + (extA + derivA.resDeriv.steps.length) +
      (extB + derivB.resDeriv.steps.length) + 1 ≤ S := by
    dsimp only [S, ERPLSStep.size, ERDeriv.size, DAGResDeriv.size, extA, extB]; omega
  have hcurN_le_N : curN ≤ N := by simpa using Fintype.card_le_of_injective φ hφ_inj
  have hprem4_len : prem4.length ≤ 10 * B := by
    have : cfg4.core.length + cfg4.derived.length + 1 ≤ cfg.core.length + 3 * (extB + addN + extA + k) + 1 := by
      simp [cfg4, cfg3, cfg2, cfg1, cfgOrd]; omega
    simp only [prem4, List.length_append, List.length_singleton]; omega
  have hdNeg_len : dNegC.steps.length ≤ (6 * N + 2) * C.length := by
    have h1 : dNegC.steps.length = dNegC0.steps.length := by simp [dNegC, cpDerivWeakenSub, CPDeriv.remap]
    have h2 : (mapClause φ C).length = C.length := by simp [mapClause]
    rw [h1]; rw [h2] at hdNegC0; rw [Nat.mul_comm]; exact hdNegC0
  have hdA0_len : dA0.steps.length ≤ (derivA.resDeriv.steps.length + B) * (6 * N + 4) := by
    simp only [DAGResDeriv.mapVars, mapCNF, liftCNF, List.length_map] at hdA0
    exact hdA0.trans (Nat.mul_le_mul_right _ (by omega))
  have hdCore_len : dCoreω.steps.length ≤ 10 * B + dNegC.steps.length + dA0.steps.length + B + 4 := by
    dsimp only [dCoreω]
    rw [cpDerivCompose_steps_length, cpDerivCompose_steps_length, cpDerivOfSub_steps_length]
    dsimp only [dPremNeg]; rw [CPDeriv.combine_steps_length, cpDerivOfSub_steps_length]
    have hw1 : (cpDerivWeakenSub hPremA_sub dA0).steps.length = dA0.steps.length := by
      simp [cpDerivWeakenSub, CPDeriv.remap]
    have hcl : (ω_pb.applyPB cfg4.core).length ≤ B := by
      simp [PBSubst.applyPB, cfg4, cfg3, cfg2, cfg1, cfgOrd]; omega
    rw [hw1]; omega
  have hdAdd_len : dAdd0.steps.length ≤
      (curN + 1) * (90 * (6 * (curN + k + (13 * curN + 3)) + 4) + 6 * curN + 20) := by
    have h1 : dAdd0.steps.length = dAddRaw.steps.length := by
      dsimp only [dAdd0]; rw [cpDerivCastTarget_steps_length]
      simp only [cpDerivWeakenSub, CPDeriv.remap, cpDerivMapVars, List.length_map]
    rw [h1]; exact hdAddRaw
  have hdBlt_len : dB_lt_cp.steps.length ≤ (2 * derivB.resDeriv.steps.length + 30 * curN + 20) * (6 * N + 4) := by
    have hdel := adderDeltaCNF_length_le curN
    have hml : (substLexLtCNF ω).length ≤ 14 * curN + 4 := by
      simp [substLexLtCNF, pLtCNF, mapCNF]; omega
    dsimp only [DAGResDeriv.mapVars] at hdB_lt_cp
    simp only [mapCNF, liftCNF, List.length_map] at hdB_lt_cp
    exact hdB_lt_cp.trans (Nat.mul_le_mul_right _ (by omega))
  have hdLt_len : dLt.steps.length ≤ 10 * B + dNegC.steps.length + dAdd0.steps.length +
      dB_lt_cp.steps.length + dL24.steps.length + 4 := by
    dsimp only [dLt]
    rw [cpDerivCompose_steps_length, cpDerivCompose_steps_length]
    dsimp only [dPremB]; rw [CPDeriv.combine_steps_length]
    dsimp only [dPremNeg]; rw [CPDeriv.combine_steps_length, cpDerivOfSub_steps_length]
    have hw1 : (cpDerivWeakenSub hPremB_sub dB_lt_cp).steps.length = dB_lt_cp.steps.length := by
      simp only [cpDerivWeakenSub, CPDeriv.remap, List.length_map]
    have hw2 : dL24_w.steps.length = dL24.steps.length := by
      dsimp only [dL24_w]; rw [cpDerivCastTarget_steps_length]
      simp only [cpDerivWeakenSub, CPDeriv.remap, cpDerivMapVars, List.length_map]
    rw [hw1, hw2]; omega
  have hdom_sz : stDom.size ≤ (10 * B + dNegC.steps.length + dA0.steps.length + B + 4) +
      (10 * B + dNegC.steps.length + dAdd0.steps.length + dB_lt_cp.steps.length + dL24.steps.length + 6) +
      (10 * B + dNegC.steps.length + dAdd0.steps.length + dB_lt_cp.steps.length + dL24.steps.length + 4) + 10 := by
    change (dCoreω.combine dPull).size + dStrict.size + 1 ≤ _
    dsimp only [CPDeriv.size, dStrict]
    rw [CPDeriv.combine_steps_length, cpDerivCastTarget_steps_length, cpDerivAddScaled_steps_length]
    have hw : (cpDerivWeakenSub (F' := prem4 ++ cfg4.orderPushforward ω_pb)
        (fun X hX => List.mem_append.mpr (Or.inl hX)) dLt).steps.length =
        dLt.steps.length := by simp only [cpDerivWeakenSub, CPDeriv.remap, List.length_map]
    rw [hw]; simp only [cpDerivOfMem, List.length_singleton]; omega
  have hch_le : chStep.size ≤ 7 + ch1.size + ch2.size + ch3.size + ch4.size + (stDom.size + 6) := by
    have hord1_sz : stOrd1.size = 7 := rfl
    have htail_sz : (DomChain.cons stDom (.cons stTr (.cons stDel (.cons stOrd2 (.nil _))))).size =
        stDom.size + 6 := by
      change stDom.size + (1 + (1 + (3 + 1))) = stDom.size + 6; omega
    have ha := DomChain.append_size (((ch1.append ch2).append ch3).append ch4)
      (.cons stDom (.cons stTr (.cons stDel (.cons stOrd2 (.nil _)))))
    have hb := DomChain.append_size ((ch1.append ch2).append ch3) ch4
    have hc := DomChain.append_size (ch1.append ch2) ch3
    have hd := DomChain.append_size ch1 ch2
    dsimp only [chStep, DomChain.size]; omega
  refine hch_le.trans ?_
  refine domRule_step_size_arith N curN k extA extB cfg.core.length C.length
    derivA.resDeriv.steps.length derivB.resDeriv.steps.length S B
    ch1.size ch2.size ch3.size ch4.size dNegC.steps.length dA0.steps.length
    dAdd0.steps.length dB_lt_cp.steps.length dL24.steps.length stDom.size
    hB4 hBN (by omega) hBS hcurN_le_N (by omega) hstep_sz
    (hsz1.trans (by simp [cfgOrd]))
    (hsz2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by simp [cfg1, cfgOrd]; omega)) 1))
    (hsz3.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by simp [cfg2, cfg1, cfgOrd]; omega)) 1))
    (hsz4.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by simp [cfg3, cfg2, cfg1, cfgOrd]; omega)) 1))
    hdNeg_len hdA0_len hdAdd_len hdBlt_len (by dsimp only [CPDeriv.size] at hdL24; omega) hdom_sz

/-- **`ER-PLS ≤_p LinDom` (`KT '24 §6`, `linDom_p_simulates_erPLS`):**
Linear Dominance polynomially simulates clausal `ER-PLS` (`erPLSSystem`): every `erRule` compiles
via `Appendix A.4` redundance + `dagResDeriv_to_cpDeriv` + `DomStep.implicational`/`transfer`, and
every `domRule` compiles via `DomStep.orderChange` to `lexOrderSpec`, `adderExtBlock`,
`Proposition 25`, `Lemma 24` (`cpDeriv_pLt_to_lLt`), and a single `DomStep.dominance` step. -/
theorem linDom_p_simulates_erPLS : PSimulates linDomSystem erPLSSystem := by
  have hsim : ∀ (N : Nat) {s₁ s₂ : Σ n : Nat, CNF n} (ch : ERPLSChain s₁ s₂)
      (used : Nat) (φ : Fin s₁.1 → Fin N)
      (_hφ_inj : Function.Injective φ) (_hφ_lt : ∀ i, (φ i).val < used)
      (_hN : used + erPLSChainAux ch ≤ N)
      (cfg : DomConfig N) (_hder : cfg.derived = [])
      (_hord0 : ∃ h : cfg.orderArity = 0, cfg.order = h ▸ trivialPreorder)
      (_hcore_fwd : ∀ c ∈ s₁.2, clauseToCPLineq (mapClause φ c) ∈ cfg.core)
      (_hcore_bwd : ∀ C ∈ cfg.core, ∃ c ∈ s₁.2, C = clauseToCPLineq (mapClause φ c))
      (_hcore_len : cfg.core.length ≤ s₁.2.length),
      ∃ (φ' : Fin s₂.1 → Fin N) (cfg' : DomConfig N) (dch : DomChain cfg cfg'),
        dch.IsLinear ∧
        (∀ c ∈ s₂.2, clauseToCPLineq (mapClause φ' c) ∈ cfg'.core) ∧
        dch.size ≤ 6000 * (ch.size * (N + s₁.2.length + ch.size + 4) ^ 3) + 1 := by
    intro N s₁ s₂ ch; induction ch with
    | nil s =>
        intro used φ _ _ _ cfg _ _ hfwd _ _
        exact ⟨φ, cfg, .nil cfg, trivial, hfwd, by simp [DomChain.size, ERPLSChain.size]⟩
    | @cons s₁ s₂ s₃ step rest ih =>
        intro used φ hφ_inj hφ_lt hN cfg hder hord0 hcore_fwd hcore_bwd hcore_len
        cases step with
        | @erRule curN k Γ Δ deriv =>
            change used + (deriv.extCount + k + erPLSChainAux rest) ≤ N at hN
            set S := ERPLSStep.size (.erRule Γ Δ deriv)
            set B := N + Γ.length + (S + rest.size) + 4
            obtain ⟨φ', cfgNext, chStep, hφ'_inj, hφ'_lt, hder', hord0', hfwd', hbwd', hclen', hlinStep, hszStep⟩ :=
              linDom_sim_erRule_step deriv used φ hφ_inj hφ_lt (by omega) cfg hder hord0
                hcore_fwd hcore_bwd hcore_len B (by omega) (by omega) (by omega) (by omega)
            obtain ⟨φFinal, cfgFinal, chRest, hlinRest, hfwdFinal, hszRest⟩ :=
              ih (used + deriv.extCount + k) φ' hφ'_inj hφ'_lt (by omega) cfgNext hder' hord0' hfwd' hbwd' hclen'
            refine ⟨φFinal, cfgFinal, chStep.append chRest,
              domChain_append_isLinear chStep chRest hlinStep hlinRest, hfwdFinal, ?_⟩
            have hDlen_le : Δ.length ≤ cnfSize Δ := cnf_length_le_cnfSize Δ
            have hstep_sz : cnfSize Δ ≤ S := by dsimp only [S, ERPLSStep.size]; omega
            have hB_mon : N + (liftCNF k Γ ++ Δ).length + rest.size + 4 ≤ B := by
              dsimp only [B]; simp only [List.length_append, liftCNF, List.length_map]; omega
            have hrest_le : chRest.size ≤ 6000 * (rest.size * B ^ 3) + 1 :=
              hszRest.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6000
                (Nat.mul_le_mul_left rest.size (Nat.pow_le_pow_left hB_mon 3))) 1)
            have htot := DomChain.append_size chStep chRest
            change chStep.size ≤ 6000 * (S * B ^ 3) at hszStep
            change (chStep.append chRest).size ≤ 6000 * ((S + rest.size) * B ^ 3) + 1
            have hexp : 6000 * ((S + rest.size) * B ^ 3) = 6000 * (S * B ^ 3) + 6000 * (rest.size * B ^ 3) := by ring
            omega
        | @domRule curN k Γ C Δ ω derivA derivB =>
            change used + max (k + derivA.extCount + (13 * curN + 3) + derivB.extCount) (erPLSChainAux rest) ≤ N at hN
            set S := ERPLSStep.size (.domRule Γ C Δ ω derivA derivB)
            set B := N + Γ.length + (S + rest.size) + 4
            obtain ⟨cfgNext, chStep, hder', hord0', hfwd', hbwd', hclen', hlinStep, hszStep⟩ :=
              linDom_sim_domRule_step derivA derivB used φ hφ_inj hφ_lt (by omega) cfg hder hord0
                hcore_fwd hcore_bwd hcore_len B (by omega) (by omega) (by omega) (by omega)
            obtain ⟨φFinal, cfgFinal, chRest, hlinRest, hfwdFinal, hszRest⟩ :=
              ih used φ hφ_inj hφ_lt (by omega) cfgNext hder' hord0' hfwd' hbwd' hclen'
            refine ⟨φFinal, cfgFinal, chStep.append chRest,
              domChain_append_isLinear chStep chRest hlinStep hlinRest, hfwdFinal, ?_⟩
            have hS1 : 1 ≤ S := by dsimp only [S, ERPLSStep.size]; omega
            have hB_mon : N + (C :: Γ).length + rest.size + 4 ≤ B := by
              dsimp only [B]; simp only [List.length_cons]; omega
            have hrest_le : chRest.size ≤ 6000 * (rest.size * B ^ 3) + 1 :=
              hszRest.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 6000
                (Nat.mul_le_mul_left rest.size (Nat.pow_le_pow_left hB_mon 3))) 1)
            have htot := DomChain.append_size chStep chRest
            change chStep.size ≤ 6000 * (S * B ^ 3) at hszStep
            change (chStep.append chRest).size ≤ 6000 * ((S + rest.size) * B ^ 3) + 1
            have hexp : 6000 * ((S + rest.size) * B ^ 3) = 6000 * (S * B ^ 3) + 6000 * (rest.size * B ^ 3) := by ring
            omega
  -- Package `hsim` into `PSimulates linDomSystem erPLSSystem`
  refine ⟨6000 * 16 ^ 3 + 25, 4, fun {n} {cnf} π => ?_⟩
  change ERPLSRefutation cnf at π
  let ext := erPLSChainAux π.chain
  let N := n + ext
  let φ0 : Fin n → Fin N := fun i => ⟨i.val, by omega⟩
  have hφ0_inj : Function.Injective φ0 := fun a b h => Fin.ext (by simpa [φ0] using congrArg Fin.val h)
  have hφ0_lt : ∀ i : Fin n, (φ0 i).val < n := fun i => i.isLt
  have hlift_eq : ∀ c : Clause n, liftCPLineq ext (clauseToCPLineq c) = clauseToCPLineq (mapClause φ0 c) := fun c => by
    refine cpLineq_ext (fun u => ?_) ?_
    · dsimp only [liftCPLineq, clauseToCPLineq, mapClause]; rw [intSum_map]
      by_cases hu : u.val < n
      · simp only [hu, ↓reduceDIte]
        refine intSum_congr fun l _ => ?_
        have hiff : (l.var == ⟨u.val, hu⟩) = (φ0 l.var == u) := by
          rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Fin.ext_iff, Fin.ext_iff]
        rw [hiff]
      · simp only [hu, ↓reduceDIte]
        exact (intSum_zero_of_all_loc fun l _ => by
          have hne : φ0 l.var ≠ u := fun e => hu (by rw [← congrArg Fin.val e]; exact l.var.isLt)
          simp [beq_eq_false_iff_ne.mpr hne]).symm
    · dsimp only [liftCPLineq, clauseToCPLineq, mapClause]; rw [intSum_map]
  let cfg0 := DomConfig.init (liftPB ext (cnfToPB cnf))
  have hfwd0 : ∀ c ∈ cnf, clauseToCPLineq (mapClause φ0 c) ∈ cfg0.core := fun c hc => by
    rw [← hlift_eq c]
    exact List.mem_map.mpr ⟨clauseToCPLineq c, List.mem_map.mpr ⟨c, hc, rfl⟩, rfl⟩
  have hbwd0 : ∀ X ∈ cfg0.core, ∃ c ∈ cnf, X = clauseToCPLineq (mapClause φ0 c) := fun X hX => by
    rcases List.mem_map.mp hX with ⟨_, h1, rfl⟩
    rcases List.mem_map.mp h1 with ⟨c, hc, rfl⟩
    exact ⟨c, hc, hlift_eq c⟩
  have hclen0 : cfg0.core.length ≤ cnf.length := by simp [cfg0, DomConfig.init, liftPB, cnfToPB]
  obtain ⟨φF, cfgF, dch, hlin, hfwdF, hsz⟩ :=
    hsim N π.chain n φ0 hφ0_inj hφ0_lt (Nat.le_refl N) cfg0 rfl ⟨rfl, rfl⟩ hfwd0 hbwd0 hclen0
  have hcontra : cpContra N ∈ cfgF.core := by
    have h1 := hfwdF [] π.hasBot
    have h2 : clauseToCPLineq (mapClause φF []) = cpContra N :=
      cpLineq_ext (fun _ => by simp [clauseToCPLineq, mapClause, cpContra, intSum_nil])
        (by simp [clauseToCPLineq, mapClause, cpContra, intSum_nil])
    rw [h2] at h1; exact h1
  refine ⟨⟨⟨ext, cfgF, dch, Or.inl hcontra⟩, hlin⟩, ?_⟩
  dsimp only [linDomSystem, erPLSSystem, DomRefutation.size]
  set M := π.chain.size + cnfSize cnf + n + 2
  have hext_le : ext ≤ 14 * n + 15 * π.chain.size + 4 := erPLSChainAux_le π.chain
  have hcl_le : cnf.length ≤ cnfSize cnf := cnf_length_le_cnfSize cnf
  have hB_le : N + cnf.length + π.chain.size + 4 ≤ 16 * M := by omega
  have hB3 : (N + cnf.length + π.chain.size + 4) ^ 3 ≤ (16 * M) ^ 3 := Nat.pow_le_pow_left hB_le 3
  have hsz1 : 6000 * (π.chain.size * (N + cnf.length + π.chain.size + 4) ^ 3) ≤
      6000 * (M * (16 * M) ^ 3) := Nat.mul_le_mul_left 6000 (Nat.mul_le_mul (by omega) hB3)
  have hpow4 : 6000 * (M * (16 * M) ^ 3) = 6000 * 16 ^ 3 * M ^ 4 := by ring
  have hM1 : 1 ≤ M ^ 4 := Nat.one_le_pow 4 M (by omega)
  have hextM : ext ≤ 20 * M := by omega
  have hMle4 : M ≤ M ^ 4 := by
    have h1 : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M (by omega)
    calc M = M * 1 := (Nat.mul_one M).symm
      _ ≤ M * M ^ 3 := Nat.mul_le_mul_left M h1
      _ = M ^ 4 := by ring
  have hGoal : (6000 * 16 ^ 3 + 25) * M ^ 4 = 6000 * 16 ^ 3 * M ^ 4 + 25 * M ^ 4 := by ring
  dsimp only at hsz; omega


/-! ## Section 4: `Theorem 4` (`LinDom ≡_p ER-PLS ≡_p G₁`), `T¹₂` Invariant, & `Dom` Hierarchy -/

/-- Transitivity of polynomial simulation `PSimulates` on `CNFProofSystem`s. -/
theorem pSimulates_trans {P Q R : CNFProofSystem}
    (hPQ : PSimulates P Q) (hQR : PSimulates Q R) : PSimulates P R := by
  obtain ⟨c₁, k₁, f₁⟩ := hPQ
  obtain ⟨c₂, k₂, f₂⟩ := hQR
  refine ⟨c₁ * (c₂ + 2) ^ k₁, k₁ * (k₂ + 1), fun {n} {cnf} πR => ?_⟩
  obtain ⟨πQ, hQ⟩ := f₂ πR
  obtain ⟨πP, hP⟩ := f₁ πQ
  refine ⟨πP, ?_⟩
  set M := R.size πR + cnfSize cnf + n + 2
  have hM2 : 2 ≤ M := by omega
  have hMk2 : 1 ≤ M ^ k₂ := Nat.one_le_pow k₂ M (by omega)
  have hMle : M ≤ M ^ (k₂ + 1) := by
    rw [Nat.pow_succ]; calc M = 1 * M := (Nat.one_mul M).symm
      _ ≤ M ^ k₂ * M := Nat.mul_le_mul_right M hMk2
  have hpow_le : M ^ k₂ ≤ M ^ (k₂ + 1) := by
    rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hinner : Q.size πQ + cnfSize cnf + n + 2 ≤ (c₂ + 2) * M ^ (k₂ + 1) := by
    calc Q.size πQ + cnfSize cnf + n + 2
        ≤ c₂ * M ^ k₂ + M := by omega
      _ ≤ c₂ * M ^ (k₂ + 1) + M ^ (k₂ + 1) := Nat.add_le_add (Nat.mul_le_mul_left c₂ hpow_le) hMle
      _ ≤ (c₂ + 2) * M ^ (k₂ + 1) := by nlinarith
  calc P.size πP
      ≤ c₁ * (Q.size πQ + cnfSize cnf + n + 2) ^ k₁ := hP
    _ ≤ c₁ * ((c₂ + 2) * M ^ (k₂ + 1)) ^ k₁ := Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hinner k₁)
    _ = c₁ * (c₂ + 2) ^ k₁ * M ^ (k₁ * (k₂ + 1)) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (k₂ + 1) k₁, Nat.mul_assoc]

/-- Direct corollary: `LinDom` polynomially simulates Tseitin Extended Resolution (`ER ≤_p LinDom`). -/
theorem linDom_p_simulates_er : PSimulates linDomSystem erSystem :=
  pSimulates_trans linDom_p_simulates_erPLS erPLS_p_simulates_er

/-- Full Dominance (`Dom`) polynomially simulates Linear Dominance (`LinDom ≤_p Dom`) directly by
forgetting the linearity certificate on `DomRefutation`. -/
theorem dom_p_simulates_linDom : PSimulates domSystem linDomSystem := by
  refine ⟨1, 1, fun {n} {cnf} π => ⟨π.ref, ?_⟩⟩
  dsimp only [domSystem, linDomSystem]; rw [Nat.one_mul, Nat.pow_one]; omega

/-- **`KT '24 §7 Theorem 20` (`T¹₂` Soundness Invariant for `LinDom`):**
every valid `LinDom` derivation step preserves `DomConfig.Valid` (`KT '24 Def 19`) and, on any
linear order configuration `(C, D, f, z)`, every satisfying assignment of `C` admits an
`f`-minimal core witness whose existence is a `PLS` local-search property (expressible in `T¹₂`
via `Σᵇ₁`-PIND; contrast general `Dom`, whose arbitrary polynomial-size preorder `O_⪯` requires
`T²₂` / `G₂` reflection). -/
theorem linDom_t12_soundness_invariant {n : Nat} {cfg₁ cfg₂ : DomConfig n}
    (ch : DomChain cfg₁ cfg₂) (_hlin : ch.IsLinear) (hv : cfg₁.Valid) :
    cfg₂.Valid ∧
    (∀ f : LinearOrderSpec cfg₂.orderArity, cfg₂.order = f.toPreorder →
      ∀ α : Assignment n, pbEval cfg₂.core α = true →
        ∃ m : Assignment n, pbEval cfg₂.core m = true ∧
          f.eval (fun i => m (cfg₂.orderVars i)) ≤ f.eval (fun i => α (cfg₂.orderVars i)) ∧
          ∀ x : Assignment n, pbEval cfg₂.core x = true →
            f.eval (fun i => m (cfg₂.orderVars i)) ≤ f.eval (fun i => x (cfg₂.orderVars i))) := by
  have hv2 : cfg₂.Valid := ch.preserves_valid hv
  refine ⟨hv2, fun f hord α hα => ?_⟩
  classical
  have hne : (Finset.univ.filter fun x : Assignment n => pbEval cfg₂.core x = true).Nonempty :=
    ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩⟩
  obtain ⟨m, hm_mem, hm_min⟩ :=
    Finset.exists_min_image _ (fun x : Assignment n => f.eval (fun i => x (cfg₂.orderVars i))) hne
  have hm_sat : pbEval cfg₂.core m = true := (Finset.mem_filter.mp hm_mem).2
  exact ⟨m, hm_sat, hm_min α (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩),
    fun x hx => hm_min x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)⟩

/-- **`Theorem 4` Unconditional Synthesis (`KT '24 §1, §6–7`):**
unifies all unconditional polynomial simulations and `T¹₂` / `PLS` / `G₁` bridges establishing the
Linear Dominance hierarchy `ER ≤_p ER-PLS ≤_p LinDom ≤_p Dom` and `WeakLinDom ≤_p LinDom`. -/
theorem linDom_erPLS_g1_equivalence_bridge :
    PSimulates linDomSystem erPLSSystem ∧
    PSimulates linDomSystem weakLinDomSystem ∧
    PSimulates linDomSystem erSystem ∧
    PSimulates domSystem linDomSystem ∧
    PSimulates erPLSSystem erSystem ∧
    (∀ {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}, T12Proof Γ Δ →
      ∃ P : PV1PLSInstance (ctx + 1), WitnessesSequent Γ Δ P) ∧
    (∀ {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}, T12Proof Γ Δ →
      ∃ c k : Nat, ∀ (m : Fin ctx → Nat),
        ∃ p : GDAGProof 1 (translateT12Seq m Γ) (translateT12Seq m Δ),
          gDagSize p ≤ c * (maxBitBound m + 2) ^ k) :=
  ⟨linDom_p_simulates_erPLS, linDom_p_simulates_weakLinDom, linDom_p_simulates_er,
   dom_p_simulates_linDom, erPLS_p_simulates_er,
   fun π => t12_sequent_pls_witnessing π, fun π => t12_proof_compiles_to_poly_g1 π⟩

/-- **`Theorem 4` Full Conditional Equivalence (`KT '24 §1, §5–7`: `LinDom ≡_p ER-PLS ≡_p G₁`):**
combining our unconditional `ER-PLS ≤_p LinDom` (`linDom_p_simulates_erPLS`) with the `T¹₂`
`G₁`-reflection compiler (`G₁ → PropPLSRefutation`) and `T¹₂` `LinDom`-soundness compiler
(`LinDom ≤_p G₁`; whereas general `Dom` compiles into `G₂` via `T²₂`) yields full three-way
polynomial equivalence `LinDom ≡_p ER-PLS ≡_p G₁`. -/
theorem linDom_p_equiv_erPLS_equiv_g1_of_t12_reflection
    (hG1ToPLS : ∃ c k : Nat, ∀ {n : Nat} {cnf : CNF n} (π : g1CNFSystem.Proof cnf),
      ∃ P : PropPLSRefutation cnf,
        P.r + cnfSize P.domCNF + P.initDeriv.size + P.stepBlock.defs.length +
          P.dR2.size + P.dR3.size ≤
          c * (g1CNFSystem.size π + cnfSize cnf + n + 2) ^ k)
    (hLinDomToG1 : PSimulates g1CNFSystem linDomSystem) :
    (PSimulates linDomSystem erPLSSystem ∧ PSimulates erPLSSystem linDomSystem) ∧
    (PSimulates erPLSSystem g1CNFSystem ∧ PSimulates g1CNFSystem erPLSSystem) ∧
    (PSimulates linDomSystem g1CNFSystem ∧ PSimulates g1CNFSystem linDomSystem) := by
  have hERPLSToG1 : PSimulates g1CNFSystem erPLSSystem :=
    pSimulates_trans hLinDomToG1 linDom_p_simulates_erPLS
  have hEq2 := erPLS_p_equiv_g1_of_t12_reflection hG1ToPLS hERPLSToG1
  have hERPLSToLin : PSimulates erPLSSystem linDomSystem :=
    pSimulates_trans hEq2.1 hLinDomToG1
  have hLinToG1 : PSimulates linDomSystem g1CNFSystem :=
    pSimulates_trans linDom_p_simulates_erPLS hEq2.1
  exact ⟨⟨linDom_p_simulates_erPLS, hERPLSToLin⟩, hEq2, ⟨hLinToG1, hLinDomToG1⟩⟩

end PNP.LinearDominanceG1Equivalence
