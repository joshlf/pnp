/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SemanticVsSyntacticCPSeparation

/-!
# Separation of Semantic and Syntactic Cutting Planes (`CP ⊊_p SemCP`) & `k`-ary Semantic `CP`

This module completes the formalization of Filmus, Hrubeš, and Lauria
(*Proc. 33rd STACS*, LIPIcs Vol. 47, 35:1–35:13, 2016), Sections 4–5, building on
`Proposition 8` slack elimination, formula families `T(A)`, `S(A)`, `F(A)`, Claim 11, and
Lemma 10 (`F(A) ↔ S(A)`) in `PNP.SemanticVsSyntacticCPSeparation`.

## Main Results

1. **Lemma 9 (`fhl16_lemma9_S_unsat`, `fhl16_lemma9_S_semCP`, `fhl16_lemma9_S_to_T`,
   `fhl16_lemma9_T_cliqueColoring_lb`):**
   - `A.Unsatisfiable → eqSystemUnsat (fhl16SEqs A)`, giving a `6 * (A.length + P) + 3`-line
     semantic Cutting Planes refutation of `fhl16S A` (`P = fhl16TotalLits A`).
   - Syntactic slack elimination (`prop8_batch_slack_elim`) compiles any syntactic Cutting Planes
     refutation of `fhl16S A` to a refutation of `fhl16T A` with additive overhead `≤ 3 * P + 2`.
   - For `t ≥ 2`, `n ≥ 2048 * t ^ 8`, `k = t ^ 2 + 1`, and `A = (cliqueColoringSplitCNF n k).toCNF`,
     lifting `fhl16T A` to a monotone split system `SplitCPLineqs` and applying
     `semCP_extracts_monotone_real_interpolant_ineqs` with Pudlák's monotone real circuit lower bound
     yields `2 ^ t ≤ π.size + 1` for every `SemCPLineqProof (fhl16T A)`.

2. **Theorem 12 & Strict `p`-Separation (`fhl16_theorem12_separation`,
   `cp_strictly_p_dominated_by_semCP`):**
   - On `F = fhl16F (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF`, semantic Cutting Planes refutes
     `F` in polynomial size in `n`, whereas syntactic Cutting Planes requires at least `2 ^ Ω(n ^ (1 / 8))`
     lines, establishing `PSimulates semanticCPSystem cuttingPlanesSystem` and
     `¬ PSimulates cuttingPlanesSystem semanticCPSystem`.

3. **Corollary 13 (Single-Equation Hardness, `fhl16_single_equation_cp_exp_lb`):**
   - Produces an explicit unsatisfiable linear equation `E = aggLinEq (fhl16SEqs A) M` with
     polynomial-bit-length integer coefficients and RHS (`≤ M ^ (A.length + P)`), a `3`-line
     semantic Cutting Planes refutation of `[E, cpNegate E]`, and a `2 ^ Ω(n ^ (1 / 8))` syntactic
     Cutting Planes lower bound.

4. **`k`-ary Semantic Cutting Planes (`KSemCPProof`, `kSemCPSystem`, Open Problems 14–16):**
   - Formalizes `k`-ary semantic Cutting Planes (`KSemCPStep`, `KSemCPProof`, `kSemCP_sound`,
     `kSemCPSystem`), proving `kSemCP_p_simulates_semCP` (`2 ≤ k`) and `kSemCP_mono` (`k₁ ≤ k₂`),
     together with formal problem statements for Open Problems 14–16.

## References

- Yuval Filmus, Pavel Hrubeš, and Massimo Lauria, *Semantic versus syntactic cutting planes*,
  in Proc. 33rd STACS, LIPIcs Vol. 47, pp. 35:1–35:13, 2016.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.FHL16SeparationAndKSemCP

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.PudlakRealMonotoneCore
open PNP.MonotoneKWAndRazborovBarrier
open PNP.PudlakCuttingPlanesLowerBound
open PNP.BussFregePHP
open PNP.SemanticVsSyntacticCuttingPlanes
open PNP.SemanticVsSyntacticCPSeparation
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const
  intSum_comm)

/-! ## Section 1: Clause Slot Partition Helpers & Lemma 9 -/

private theorem intSum_zero_fin {α : Type} {l : List α} {f : α → Int}
    (h : ∀ a ∈ l, f a = 0) : intSum l f = 0 := by
  have hz : intSum l (fun _ => (0 : Int)) = 0 := by rw [intSum_const, Int.mul_zero]
  rw [← hz]
  exact intSum_congr h

private theorem intSum_single_fin {α : Type} {l : List α} (hnd : l.Nodup)
    {a : α} (ha : a ∈ l) {f : α → Int} (hz : ∀ w ∈ l, w ≠ a → f w = 0) :
    intSum l f = f a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
      rw [intSum_cons]
      obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp ha with rfl | hmem
      · have hxs := intSum_zero_fin (l := xs) (f := f) fun w hw =>
          hz w (List.mem_cons_of_mem _ hw) (fun heq => hnot (heq ▸ hw))
        rw [hxs, Int.add_zero]
      · have hx0 := hz x List.mem_cons_self (fun heq => hnot (heq ▸ hmem))
        rw [hx0, Int.zero_add, ih hnd' hmem (fun w hw hne => hz w (List.mem_cons_of_mem _ hw) hne)]

private theorem intSum_finRange_add_aux :
    ∀ (m n k : Nat) (hk : m + n = k) (f : Fin k → Int),
      intSum (List.finRange k) f =
        intSum (List.finRange m) (fun i => f ⟨i.val, by omega⟩) +
        intSum (List.finRange n) (fun j => f ⟨m + j.val, by omega⟩)
  | 0, n, k, hk, f => by
      rw [Nat.zero_add] at hk
      subst hk
      have hz : intSum (List.finRange 0) (fun i => f ⟨i.val, by omega⟩) = 0 := rfl
      rw [hz, Int.zero_add]
      exact intSum_congr fun j _ => congrArg f (Fin.ext (by simp))
  | m + 1, n, k, hk, f => by
      have hk' : k = (m + n) + 1 := by omega
      subst hk'
      rw [List.finRange_succ, intSum_cons, intSum_map,
        List.finRange_succ, intSum_cons, intSum_map]
      have hih := intSum_finRange_add_aux m n (m + n) rfl (fun x => f x.succ)
      have h0 : f 0 = f ⟨(0 : Fin (m + 1)).val, by omega⟩ := rfl
      have h1 : intSum (List.finRange m) (fun i => f ⟨(i.succ : Fin (m + 1)).val, by omega⟩) =
          intSum (List.finRange m) (fun i => f (⟨i.val, by omega⟩ : Fin (m + n)).succ) :=
        intSum_congr fun i _ => rfl
      have h2 : intSum (List.finRange n) (fun j => f ⟨(m + 1) + j.val, by omega⟩) =
          intSum (List.finRange n) (fun j => f (⟨m + j.val, by omega⟩ : Fin (m + n)).succ) :=
        intSum_congr fun j _ => by congr 1; exact Fin.ext (by simp [Fin.succ]; omega)
      rw [h1, h2, hih, h0]
      omega

private theorem intSum_finRange_add (m n : Nat) (f : Fin (m + n) → Int) :
    intSum (List.finRange (m + n)) f =
      intSum (List.finRange m) (fun i => f ⟨i.val, by omega⟩) +
      intSum (List.finRange n) (fun j => f ⟨m + j.val, by omega⟩) :=
  intSum_finRange_add_aux m n (m + n) rfl f

private theorem fhl16TotalLits_append {N : Nat} (cs₁ cs₂ : CNF N) :
    fhl16TotalLits (cs₁ ++ cs₂) = fhl16TotalLits cs₁ + fhl16TotalLits cs₂ := by
  simp only [fhl16TotalLits, List.map_append, List.sum_append]

private theorem fhl16Lits_append {N : Nat} (cs₁ cs₂ : CNF N) :
    fhl16Lits (cs₁ ++ cs₂) = fhl16Lits cs₁ ++ fhl16Lits cs₂ := by
  induction cs₁ with
  | nil => rfl
  | cons c cs ih => simp only [List.cons_append, fhl16Lits, ih, List.append_assoc]

private theorem fhl16ClauseSlots_pi {N : Nat} (P : Nat) :
    ∀ (cs : CNF N) (off : Nat) (h₁ h₂ : off + fhl16TotalLits cs ≤ P),
      fhl16ClauseSlots P cs off h₁ = fhl16ClauseSlots P cs off h₂ :=
  fun _ _ _ _ => rfl

private theorem fhl16ClauseSlots_congr_off {N : Nat} (P : Nat) (cs : CNF N)
    {off₁ off₂ : Nat} (hoff : off₁ = off₂)
    (h₁ : off₁ + fhl16TotalLits cs ≤ P) (h₂ : off₂ + fhl16TotalLits cs ≤ P) :
    fhl16ClauseSlots P cs off₁ h₁ = fhl16ClauseSlots P cs off₂ h₂ := by
  subst hoff
  exact fhl16ClauseSlots_pi P cs off₁ h₁ h₂

private theorem fhl16ClauseSlots_append {N : Nat} (P : Nat) :
    ∀ (cs₁ cs₂ : CNF N) (off : Nat) (h : off + fhl16TotalLits (cs₁ ++ cs₂) ≤ P),
      fhl16ClauseSlots P (cs₁ ++ cs₂) off h =
        fhl16ClauseSlots P cs₁ off (by rw [fhl16TotalLits_append] at h; omega) ++
          fhl16ClauseSlots P cs₂ (off + fhl16TotalLits cs₁)
            (by rw [fhl16TotalLits_append] at h; omega)
  | [], cs₂, off, h => by
      simp only [List.nil_append, fhl16ClauseSlots]
      have h0 : fhl16TotalLits ([] : CNF N) = 0 := rfl
      exact fhl16ClauseSlots_congr_off P cs₂ (by omega) h _
  | c :: cs₁, cs₂, off, h => by
      dsimp only [List.cons_append, fhl16ClauseSlots]
      congr 1
      have h' : off + c.length + fhl16TotalLits (cs₁ ++ cs₂) ≤ P := by
        simp only [List.cons_append, fhl16TotalLits, List.map_cons, List.sum_cons] at h ⊢
        omega
      rw [fhl16ClauseSlots_append P cs₁ cs₂ (off + c.length) h']
      congr 1
      exact fhl16ClauseSlots_congr_off P cs₂ (by
        simp only [fhl16TotalLits, List.map_cons, List.sum_cons]; omega) _ _

private theorem fhl16ClauseSlots_exists_local {N : Nat} (P : Nat) :
    ∀ (cs : CNF N) (off : Nat) (h : off + fhl16TotalLits cs ≤ P) {c : Clause N},
      c ∈ cs → ∃ etas : List (Fin P), (c, etas) ∈ fhl16ClauseSlots P cs off h
  | [], _, _, _, hc => False.elim (by cases hc)
  | c₀ :: cs, off, h, c, hc => by
      dsimp only [fhl16ClauseSlots]
      rcases List.mem_cons.mp hc with rfl | hrest
      · exact ⟨_, List.mem_cons_self⟩
      · obtain ⟨etas, het⟩ := fhl16ClauseSlots_exists_local P cs (off + c₀.length) (by
          have htot : c₀.length + fhl16TotalLits cs = fhl16TotalLits (c₀ :: cs) := by
            simp only [fhl16TotalLits, List.map_cons, List.sum_cons]
          omega) hrest
        exact ⟨etas, List.mem_cons_of_mem _ het⟩

private theorem fhl16ClauseSlots_spec {N : Nat} (P : Nat) :
    ∀ (cs : CNF N) (off : Nat) (h : off + fhl16TotalLits cs ≤ P)
      (p : Clause N × List (Fin P)),
      p ∈ fhl16ClauseSlots P cs off h →
        p.1 ∈ cs ∧
        p.2.Nodup ∧
        p.2.length = p.1.length ∧
        ∀ (k : Nat) (hk : k < p.1.length) (hpk : k < p.2.length),
          off ≤ (p.2[k]'hpk).val ∧
          (p.2[k]'hpk).val < off + fhl16TotalLits cs ∧
          ∀ (hl : (p.2[k]'hpk).val - off < (fhl16Lits cs).length),
            (fhl16Lits cs).get ⟨(p.2[k]'hpk).val - off, hl⟩ = p.1[k]'hk
  | [], _, _, _, hp => False.elim (by cases hp)
  | c :: cs, off, h, p, hp => by
      dsimp only [fhl16ClauseSlots] at hp
      rcases List.mem_cons.mp hp with rfl | hrest
      · have htot : c.length + fhl16TotalLits cs = fhl16TotalLits (c :: cs) := by
          simp only [fhl16TotalLits, List.map_cons, List.sum_cons]
        let etas₀ : List (Fin P) := (List.finRange c.length).map fun k : Fin c.length =>
          ⟨off + k.val, by omega⟩
        have hnd : etas₀.Nodup := List.Nodup.map (fun a b hab => Fin.ext (by
          have hv := congrArg Fin.val hab; dsimp only at hv; omega)) (List.nodup_finRange _)
        refine ⟨List.mem_cons_self, hnd, by simp [etas₀], fun k hk hpk => ?_⟩
        dsimp only at hk hpk ⊢
        have heq_val : (etas₀[k]'hpk).val = off + k := by simp [etas₀]
        dsimp only [etas₀] at heq_val
        refine ⟨by omega, by omega, fun hl => ?_⟩
        have hsub : (etas₀[k]'hpk).val - off = k := by
          dsimp only [etas₀]
          rw [heq_val]
          omega
        have hfin : (⟨(etas₀[k]'hpk).val - off, hl⟩ : Fin (fhl16Lits (c :: cs)).length) =
            ⟨k, by rw [fhl16Lits_length, ← htot]; omega⟩ := Fin.ext hsub
        dsimp only [etas₀] at hfin
        rw [hfin]
        simp only [fhl16Lits, List.get_eq_getElem, List.getElem_append_left hk]
      · have htot : c.length + fhl16TotalLits cs = fhl16TotalLits (c :: cs) := by
          simp only [fhl16TotalLits, List.map_cons, List.sum_cons]
        obtain ⟨hc, hnd, hlen, hidx⟩ := fhl16ClauseSlots_spec P cs (off + c.length) (by omega) p hrest
        refine ⟨List.mem_cons_of_mem _ hc, hnd, hlen, fun k hk hpk => ?_⟩
        obtain ⟨hlo, hhi, hget⟩ := hidx k hk hpk
        have hsub_ge : c.length ≤ (p.2[k]'hpk).val - off := by omega
        refine ⟨by omega, by omega, fun _ => ?_⟩
        have hl' : (p.2[k]'hpk).val - (off + c.length) < (fhl16Lits cs).length := by
          rw [fhl16Lits_length]; omega
        have hget' := hget hl'
        simp only [fhl16Lits, List.get_eq_getElem] at hget' ⊢
        rw [List.getElem_append_right hsub_ge, ← hget']
        congr 1; omega

private theorem fhl16Lits_mem_clause {N : Nat} :
    ∀ (cs : CNF N) {idx : Nat} (h : idx < (fhl16Lits cs).length),
      ∃ c ∈ cs, (fhl16Lits cs).get ⟨idx, h⟩ ∈ c
  | [], _, h => False.elim (by cases h)
  | c :: cs, idx, h => by
      by_cases hlt : idx < c.length
      · refine ⟨c, List.mem_cons_self, ?_⟩
        simp only [fhl16Lits, List.get_eq_getElem, List.getElem_append_left hlt]
        exact List.getElem_mem hlt
      · have hge : c.length ≤ idx := Nat.le_of_not_lt hlt
        have hlt' : idx - c.length < (fhl16Lits cs).length := by
          dsimp only [fhl16Lits] at h; rw [List.length_append] at h; omega
        obtain ⟨c', hc', hmem⟩ := fhl16Lits_mem_clause cs hlt'
        refine ⟨c', List.mem_cons_of_mem _ hc', ?_⟩
        simp only [fhl16Lits, List.get_eq_getElem] at hmem ⊢
        rw [List.getElem_append_right hge]
        exact hmem

private theorem prop8LiftBaseIneq_lhs {n t : Nat} (l : CPLineq n) (a : Assignment (n + t)) :
    (prop8LiftBaseIneq n t l).lhs a = l.lhs (fun i => a ⟨i.val, by omega⟩) := by
  dsimp only [CPLineq.lhs, prop8LiftBaseIneq]
  rw [intSum_finRange_add n t]
  have h1 : intSum (List.finRange n) (fun i =>
      if a ⟨i.val, by omega⟩ then if h : i.val < n then l.coeffs ⟨i.val, h⟩ else 0 else 0) =
      intSum (List.finRange n) (fun i => if a ⟨i.val, by omega⟩ then l.coeffs i else 0) :=
    intSum_congr fun i _ => by
      have hi : i.val < n := i.isLt
      simp only [hi, ↓reduceDIte]
  have h2 : intSum (List.finRange t) (fun j =>
      if a ⟨n + j.val, by omega⟩ then
        if h : n + j.val < n then l.coeffs ⟨n + j.val, h⟩ else 0
      else 0) = 0 :=
    intSum_zero_fin fun j _ => by
      have hge : ¬ (n + j.val < n) := by omega
      cases a ⟨n + j.val, by omega⟩ <;> simp [hge]
  rw [h1, h2, Int.add_zero]

private theorem prop8SlackEq_lhs {n t : Nat} (u : Fin t → CPLineq n) (j : Fin t)
    (a : Assignment (n + t)) :
    (prop8SlackEq n t u j).lhs a =
      (u j).lhs (fun i => a ⟨i.val, by omega⟩) - (if a ⟨n + j.val, by omega⟩ then 1 else 0) := by
  dsimp only [CPLineq.lhs, prop8SlackEq]
  rw [intSum_finRange_add n t]
  have h1 : intSum (List.finRange n) (fun i =>
      if a ⟨i.val, by omega⟩ then
        if h : i.val < n then (u j).coeffs ⟨i.val, h⟩
        else if i.val == n + j.val then -1 else 0
      else 0) =
      intSum (List.finRange n) (fun i => if a ⟨i.val, by omega⟩ then (u j).coeffs i else 0) :=
    intSum_congr fun i _ => by
      have hi : i.val < n := i.isLt
      simp only [hi, ↓reduceDIte]
  have h2 : intSum (List.finRange t) (fun k =>
      if a ⟨n + k.val, by omega⟩ then
        if h : n + k.val < n then (u j).coeffs ⟨n + k.val, h⟩
        else if n + k.val == n + j.val then -1 else 0
      else 0) = -(if a ⟨n + j.val, by omega⟩ then 1 else 0) := by
    rw [intSum_single_fin (List.nodup_finRange _) (List.mem_finRange j)]
    · have hge : ¬ (n + j.val < n) := by omega
      have hb : (n + j.val == n + j.val) = true := decide_eq_true rfl
      cases a ⟨n + j.val, by omega⟩ <;> simp [hge, hb]
    · intro k _ hne
      have hge : ¬ (n + k.val < n) := by omega
      have hb : (n + k.val == n + j.val) = false :=
        decide_eq_false (fun heq => hne (Fin.ext (by omega)))
      cases a ⟨n + k.val, by omega⟩ <;> simp [hge, hb]
  rw [h1, h2]; omega

private theorem fhl16LitU_lhs {N : Nat} (A : CNF N) (j : Fin (fhl16TotalLits A))
    (a : Assignment (N + fhl16TotalLits A)) :
    let lt := fhl16LitAt A j
    (fhl16LitU A j).lhs a - (fhl16LitU A j).rhs =
      (if lt.eval (fun i => a ⟨i.val, by omega⟩) then 1 else 0) -
        (if a ⟨N + j.val, by omega⟩ then 1 else 0) := by
  intro lt
  dsimp only [CPLineq.lhs, fhl16LitU]
  rw [intSum_finRange_add N (fhl16TotalLits A)]
  have h1 : intSum (List.finRange N) (fun i =>
      if a ⟨i.val, by omega⟩ then
        if h : i.val < N then
          if lt.var == ⟨i.val, h⟩ then (if lt.sign then 1 else -1) else 0
        else if i.val == N + j.val then -1 else 0
      else 0) =
      if a ⟨lt.var.val, by omega⟩ then (if lt.sign then 1 else -1) else 0 := by
    rw [intSum_single_fin (List.nodup_finRange _) (List.mem_finRange lt.var)]
    · have hi : lt.var.val < N := lt.var.isLt
      have hb : (lt.var == ⟨lt.var.val, hi⟩) = true := decide_eq_true (Fin.ext rfl)
      cases a ⟨lt.var.val, by omega⟩ <;> simp [hi, hb]
    · intro i _ hne
      have hi : i.val < N := i.isLt
      have hb : (lt.var == ⟨i.val, hi⟩) = false :=
        decide_eq_false (fun heq => hne (Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)))
      cases a ⟨i.val, by omega⟩ <;> simp [hi, hb]
  have h2 : intSum (List.finRange (fhl16TotalLits A)) (fun k =>
      if a ⟨N + k.val, by omega⟩ then
        if h : N + k.val < N then
          if lt.var == ⟨N + k.val, h⟩ then (if lt.sign then 1 else -1) else 0
        else if N + k.val == N + j.val then -1 else 0
      else 0) = -(if a ⟨N + j.val, by omega⟩ then 1 else 0) := by
    rw [intSum_single_fin (List.nodup_finRange _) (List.mem_finRange j)]
    · have hge : ¬ (N + j.val < N) := by omega
      have hb : (N + j.val == N + j.val) = true := decide_eq_true rfl
      cases a ⟨N + j.val, by omega⟩ <;> simp [hge, hb]
    · intro k _ hne
      have hge : ¬ (N + k.val < N) := by omega
      have hb : (N + k.val == N + j.val) = false :=
        decide_eq_false (fun heq => hne (Fin.ext (by omega)))
      cases a ⟨N + k.val, by omega⟩ <;> simp [hge, hb]
  rw [h1, h2]
  dsimp only [Lit.eval, lt]
  by_cases hsign : (fhl16LitAt A j).sign = true <;>
    by_cases ha : a ⟨(fhl16LitAt A j).var.val, by omega⟩ = true <;>
    simp [hsign, ha] <;> omega

private theorem fhl16SumEq_lhs_eq {N P : Nat} {etas : List (Fin P)} (hnd : etas.Nodup)
    (a : Assignment (N + P)) :
    (fhl16SumEq N P etas).lhs a =
      intSum etas (fun j => if a ⟨N + j.val, by omega⟩ then 1 else 0) := by
  dsimp only [CPLineq.lhs, fhl16SumEq]
  rw [intSum_finRange_add N P]
  have hN : intSum (List.finRange N) (fun i =>
      if a ⟨i.val, by omega⟩ then
        if h : N ≤ i.val then
          if (⟨i.val - N, by omega⟩ : Fin P) ∈ etas then 1 else 0
        else 0
      else 0) = 0 :=
    intSum_zero_fin fun i _ => by
      have hlt : ¬ (N ≤ i.val) := Nat.not_le.mpr i.isLt
      cases a ⟨i.val, by omega⟩ <;> simp [hlt]
  rw [hN, Int.zero_add]
  have hP : ∀ (l : List (Fin P)), l.Nodup →
      intSum (List.finRange P) (fun k =>
        if a ⟨N + k.val, by omega⟩ then
          if h : N ≤ (⟨N + k.val, by omega⟩ : Fin (N + P)).val then
            if (⟨(N + k.val) - N, by omega⟩ : Fin P) ∈ l then 1 else 0
          else 0
        else 0) =
      intSum l (fun j => if a ⟨N + j.val, by omega⟩ then 1 else 0) := by
    intro l
    induction l with
    | nil =>
        intro _
        rw [intSum_nil]
        exact intSum_zero_fin fun k _ => by
          have hge : N ≤ N + k.val := by omega
          cases a ⟨N + k.val, by omega⟩ <;> simp [hge]
    | cons j₀ js ih =>
        intro hnd_l
        obtain ⟨hj₀, hjs⟩ := List.nodup_cons.mp hnd_l
        rw [intSum_cons, ← ih hjs]
        have hsingle : intSum (List.finRange P) (fun k =>
            if k = j₀ then (if a ⟨N + j₀.val, by omega⟩ then (1 : Int) else 0) else 0) =
            if a ⟨N + j₀.val, by omega⟩ then 1 else 0 := by
          rw [intSum_single_fin (List.nodup_finRange _) (List.mem_finRange j₀)
            (fun k _ hne => by simp [hne])]
          simp
        rw [← hsingle, ← intSum_add]
        refine intSum_congr fun k _ => ?_
        have hge : N ≤ (⟨N + k.val, by omega⟩ : Fin (N + P)).val := by dsimp only; omega
        have hsub : (⟨(N + k.val) - N, by omega⟩ : Fin P) = k := Fin.ext (by dsimp only; omega)
        simp only [hge, ↓reduceDIte, hsub]
        by_cases hk : k = j₀
        · subst hk; simp [hj₀]
        · simp [hk]
  exact hP etas hnd

/-- **Filmus–Hrubeš–Lauria (2016) Lemma 9a (Unsatisfiability of `S(A)`):**
Whenever `A : CNF N` is unsatisfiable, the linear equation system `fhl16SEqs A` has no `0/1`
solution. -/
theorem fhl16_lemma9_S_unsat {N : Nat} {A : CNF N} (hunsat : A.Unsatisfiable) :
    eqSystemUnsat (fhl16SEqs A) := by
  intro a
  by_contra hnone
  push Not at hnone
  have ha : ∀ e ∈ fhl16SEqs A, e.lhs a = e.rhs := hnone
  let P := fhl16TotalLits A
  let aBase : Assignment N := fun i => a ⟨i.val, by omega⟩
  let aMid : Assignment (N + P) := fun v => a ⟨v.val, by omega⟩
  have haA : A.eval aBase = false := hunsat aBase
  have hex : ∃ c ∈ A, c.eval aBase = false := by
    by_contra hnc
    push Not at hnc
    have hall : ∀ c ∈ A, c.eval aBase = true := fun c hc => by
      cases hv : c.eval aBase with
      | true => rfl
      | false => exact False.elim (hnc c hc hv)
    rw [(CNF.eval_eq_true_iff A aBase).mpr hall] at haA
    cases haA
  obtain ⟨c, hcA, hc_false⟩ := hex
  obtain ⟨etas, het⟩ := fhl16ClauseSlots_exists_local (N := N) P A 0 (Nat.zero_add _).le hcA
  have hsp := fhl16ClauseSlots_spec P A 0 (Nat.zero_add _).le (c, etas) het
  have hsum_eq : prop8LiftBaseIneq (N + P) P (fhl16SumEq N P etas) ∈ fhl16SEqs A :=
    List.mem_append_left _ (List.mem_map_of_mem (List.mem_map.mpr ⟨(c, etas), het, rfl⟩))
  have hsum_val := ha _ hsum_eq
  rw [prop8LiftBaseIneq_lhs, fhl16SumEq_lhs_eq hsp.2.1] at hsum_val
  change intSum etas (fun j => if aMid ⟨N + j.val, by omega⟩ then 1 else 0) = 1 at hsum_val
  have hpos_j : ∃ j ∈ etas, aMid ⟨N + j.val, by omega⟩ = true := by
    by_contra hnj
    push Not at hnj
    have hz : intSum etas (fun j => if aMid ⟨N + j.val, by omega⟩ then 1 else 0) = 0 :=
      intSum_zero_fin fun j hj => by simp [hnj j hj]
    omega
  obtain ⟨j, hj, hj_true⟩ := hpos_j
  obtain ⟨k, hk_etas, rfl⟩ := List.getElem_of_mem hj
  have hk_c : k < c.length := by rw [← hsp.2.2.1]; exact hk_etas
  have hidx_eq := hsp.2.2.2 k hk_c hk_etas
  have hlit_eq : fhl16LitAt A (etas[k]'hk_etas) = c[k]'hk_c := by
    dsimp only [fhl16LitAt]
    have hl' : (etas[k]'hk_etas).val - 0 < (fhl16Lits A).length := by
      rw [fhl16Lits_length]
      have := hidx_eq.2.1
      omega
    simpa [List.get_eq_getElem] using hidx_eq.2.2 hl'
  have hlit_mem : fhl16LitAt A (etas[k]'hk_etas) ∈ c := by
    rw [hlit_eq]; exact List.getElem_mem hk_c
  have hlit_false : (fhl16LitAt A (etas[k]'hk_etas)).eval aBase = false := by
    by_contra htrue
    have hlt_t : (fhl16LitAt A (etas[k]'hk_etas)).eval aBase = true := by
      cases hv : (fhl16LitAt A (etas[k]'hk_etas)).eval aBase with
      | true => rfl
      | false => exact False.elim (htrue hv)
    have hct : c.eval aBase = true := (Clause.eval_eq_true_iff c aBase).mpr ⟨_, hlit_mem, hlt_t⟩
    rw [hct] at hc_false
    cases hc_false
  have hslack_mem : prop8SlackEq (N + P) P (fhl16LitU A) (etas[k]'hk_etas) ∈ fhl16SEqs A :=
    List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange _))
  have hslack_val := ha _ hslack_mem
  rw [prop8SlackEq_lhs] at hslack_val
  have hu_diff := fhl16LitU_lhs A (etas[k]'hk_etas) aMid
  have ha_eq : (fun i : Fin N => aMid ⟨i.val, by omega⟩) = aBase := rfl
  change ((fhl16LitU A (etas[k]'hk_etas)).lhs aMid - (fhl16LitU A (etas[k]'hk_etas)).rhs) =
    (if (fhl16LitAt A (etas[k]'hk_etas)).eval (fun i : Fin N => aMid ⟨i.val, by omega⟩) = true
      then 1 else 0) -
    (if aMid ⟨N + (etas[k]'hk_etas).val, by omega⟩ = true then 1 else 0) at hu_diff
  rw [ha_eq, hlit_false, hj_true] at hu_diff
  simp only [Bool.false_eq_true, ↓reduceIte] at hu_diff
  change ((fhl16LitU A (etas[k]'hk_etas)).lhs aMid -
    if a ⟨N + P + (etas[k]'hk_etas).val, by omega⟩ = true then 1 else 0) =
    (fhl16LitU A (etas[k]'hk_etas)).rhs at hslack_val
  cases haσ : a ⟨N + P + (etas[k]'hk_etas).val, by omega⟩ <;>
    simp only [haσ, Bool.false_eq_true, ↓reduceIte] at hslack_val <;> omega

/-- **Filmus–Hrubeš–Lauria (2016) Lemma 9a (Linear `SemCP` Refutation of `S(A)`):**
Any unsatisfiable `A : CNF N` yields a semantic Cutting Planes refutation of `fhl16S A`
of size `6 * (A.length + fhl16TotalLits A) + 3`. -/
def fhl16_lemma9_S_semCP {N : Nat} (A : CNF N) (hunsat : A.Unsatisfiable) :
    SemCPLineqProof (fhl16S A) :=
  unsat_linEqs_semCP_linear (fhl16SEqs A) (fhl16_lemma9_S_unsat hunsat)

/-- Exact line count of `fhl16_lemma9_S_semCP`: `6 * (A.length + fhl16TotalLits A) + 3`. -/
theorem fhl16_lemma9_S_semCP_size {N : Nat} (A : CNF N) (hunsat : A.Unsatisfiable) :
    (fhl16_lemma9_S_semCP A hunsat).size = 6 * (A.length + fhl16TotalLits A) + 3 := by
  change (unsat_linEqs_semCP_linear (fhl16SEqs A) (fhl16_lemma9_S_unsat hunsat)).size =
    6 * (A.length + fhl16TotalLits A) + 3
  rw [unsat_linEqs_semCP_linear_size, fhl16SEqs, List.length_append, List.length_map,
    fhl16ClauseSumEqs, List.length_map, fhl16Slots, fhl16SlackEqs, List.length_map,
    List.length_finRange]
  have hlen : ∀ (P : Nat) (cs : CNF N) (off : Nat) (h : off + fhl16TotalLits cs ≤ P),
      (fhl16ClauseSlots P cs off h).length = cs.length := by
    intro P cs
    induction cs with
    | nil => intro _ _; rfl
    | cons c cs ih =>
        intro off h
        dsimp only [fhl16ClauseSlots]
        rw [List.length_cons, List.length_cons, ih (off + c.length) (by
          simp only [fhl16TotalLits, List.map_cons, List.sum_cons] at h ⊢; omega)]
  rw [hlen]

private def fhl16UBStepsAux {N : Nat} (A : CNF N) :
    List (Fin (fhl16TotalLits A)) → Nat → List (CPLineqStep (N + fhl16TotalLits A))
  | [], _ => []
  | j :: js, off =>
      let lt := fhl16LitAt A j
      let vBase : Fin (N + fhl16TotalLits A) := ⟨lt.var.val, by omega⟩
      let vEta : Fin (N + fhl16TotalLits A) := ⟨N + j.val, by omega⟩
      let s0 : CPLineqStep (N + fhl16TotalLits A) :=
        if lt.sign then .axiomUpper vBase else .axiomNonneg vBase
      s0 :: .axiomNonneg vEta :: .add off (off + 1) :: fhl16UBStepsAux A js (off + 3)

private theorem fhl16UBStepsAux_length {N : Nat} (A : CNF N) :
    ∀ (js : List (Fin (fhl16TotalLits A))) (off : Nat),
      (fhl16UBStepsAux A js off).length = 3 * js.length
  | [], _ => rfl
  | _ :: js, off => by
      dsimp only [fhl16UBStepsAux]
      simp only [List.length_cons, fhl16UBStepsAux_length A js (off + 3)]
      omega

private theorem fhl16UBStepsAux_valid {N : Nat} (A : CNF N)
    (base : List (CPLineq (N + fhl16TotalLits A))) :
    ∀ (js : List (Fin (fhl16TotalLits A))) (prev : List (CPLineq (N + fhl16TotalLits A))),
      cpLineqStepsValid base prev (fhl16UBStepsAux A js prev.length) = true
  | [], _ => rfl
  | j :: js, prev => by
      let lt := fhl16LitAt A j
      let vBase : Fin (N + fhl16TotalLits A) := ⟨lt.var.val, by omega⟩
      let vEta : Fin (N + fhl16TotalLits A) := ⟨N + j.val, by omega⟩
      let s0 : CPLineqStep (N + fhl16TotalLits A) :=
        if lt.sign then .axiomUpper vBase else .axiomNonneg vBase
      have hs0_val : s0.isValid base prev = true := by
        dsimp only [s0]; split_ifs <;> rfl
      let prev1 := prev ++ [s0.ineq prev]
      let prev2 := prev1 ++ [(CPLineqStep.axiomNonneg vEta).ineq prev1]
      let prev3 := prev2 ++ [(CPLineqStep.add prev.length (prev.length + 1)).ineq prev2]
      have hlen2 : prev2.length = prev.length + 2 := by
        dsimp only [prev2, prev1]; simp only [List.length_append, List.length_singleton]
      have hlen3 : prev3.length = prev.length + 3 := by
        dsimp only [prev3, prev2, prev1]; simp only [List.length_append, List.length_singleton]
      have hadd_val : (CPLineqStep.add prev.length (prev.length + 1)).isValid base prev2 = true := by
        dsimp only [CPLineqStep.isValid]
        rw [hlen2]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        omega
      dsimp only [fhl16UBStepsAux, cpLineqStepsValid]
      rw [hs0_val]
      change (true && ((CPLineqStep.axiomNonneg vEta).isValid base prev1 &&
        ((CPLineqStep.add prev.length (prev.length + 1)).isValid base prev2 &&
          cpLineqStepsValid base prev3 (fhl16UBStepsAux A js (prev.length + 3))))) = true
      rw [hadd_val, ← hlen3]
      simp only [CPLineqStep.isValid, Bool.true_and]
      exact fhl16UBStepsAux_valid A base js prev3

private theorem fhl16UBStepsAux_getD {N : Nat} (A : CNF N) :
    ∀ (js : List (Fin (fhl16TotalLits A))) (prev : List (CPLineq (N + fhl16TotalLits A)))
      (k : Nat) (hk : k < js.length),
      (cpLineqRun prev (fhl16UBStepsAux A js prev.length)).getD (prev.length + 3 * k + 2)
        (.zero (N + fhl16TotalLits A)) = prop8UpperBoundIneq (fhl16LitU A (js[k]'hk))
  | [], _, _, hk => False.elim (Nat.not_lt_zero _ hk)
  | j :: js, prev, k, hk => by
      let lt := fhl16LitAt A j
      let vBase : Fin (N + fhl16TotalLits A) := ⟨lt.var.val, by omega⟩
      let vEta : Fin (N + fhl16TotalLits A) := ⟨N + j.val, by omega⟩
      let s0 : CPLineqStep (N + fhl16TotalLits A) :=
        if lt.sign then .axiomUpper vBase else .axiomNonneg vBase
      let prev1 := prev ++ [s0.ineq prev]
      let prev2 := prev1 ++ [(CPLineqStep.axiomNonneg vEta).ineq prev1]
      let prev3 := prev2 ++ [(CPLineqStep.add prev.length (prev.length + 1)).ineq prev2]
      have hlen2 : prev2.length = prev.length + 2 := by
        dsimp only [prev2, prev1]; simp only [List.length_append, List.length_singleton]
      have hlen3 : prev3.length = prev.length + 3 := by
        dsimp only [prev3, prev2, prev1]; simp only [List.length_append, List.length_singleton]
      dsimp only [fhl16UBStepsAux, cpLineqRun]
      cases k with
      | zero =>
          have hlt3 : prev.length + 3 * 0 + 2 < prev3.length := by rw [hlen3]; omega
          rw [cpLineqRun_prefix_getD prev3 _ hlt3]
          dsimp only [prev3]
          have hidx_eq : prev.length + 3 * 0 + 2 = prev2.length := by rw [hlen2]
          rw [hidx_eq]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          dsimp only [CPLineqStep.ineq]
          have hget0 : prev2.getD prev.length (.zero _) = s0.ineq prev := by
            dsimp only [prev2, prev1]
            rw [List.append_assoc, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
            rfl
          have hget1 : prev2.getD (prev.length + 1) (.zero _) = (CPLineqStep.axiomNonneg vEta).ineq prev1 := by
            dsimp only [prev2, prev1]
            have hlen1 : (prev ++ [s0.ineq prev]).length = prev.length + 1 := by simp
            rw [← hlen1, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [hget0, hget1]
          refine cpLineq_ext (funext fun w => ?_) ?_
          · dsimp only [CPLineq.add, prop8UpperBoundIneq, fhl16LitU, s0, CPLineqStep.ineq]
            by_cases hw : w.val < N
            · simp only [hw, ↓reduceDIte]
              have hne_eta : (w == vEta) = false :=
                decide_eq_false (fun h => by have := congrArg Fin.val h; dsimp only [vEta] at this; omega)
              have hvar_iff : (w == vBase) = (lt.var == ⟨w.val, hw⟩) := by
                by_cases h1 : w = vBase
                · have h2 : lt.var = ⟨w.val, hw⟩ := Fin.ext (by
                    have := congrArg Fin.val h1; dsimp only [vBase] at this; exact this.symm)
                  simp [h1, h2]
                · have h2 : lt.var ≠ ⟨w.val, hw⟩ := fun heq => h1 (Fin.ext (by
                    have := congrArg Fin.val heq; dsimp only [vBase]; exact this.symm))
                  simp [h1, h2]
              by_cases hs : lt.sign = true <;>
                simp only [hs, Bool.false_eq_true, ↓reduceIte, hne_eta, hvar_iff, Int.add_zero,
                  CPLineqStep.ineq]
              · cases hcv : (lt.var == ⟨w.val, hw⟩) <;> simp [hcv, hs, lt]
              · cases hcv : (lt.var == ⟨w.val, hw⟩) <;> simp [hcv, hs, lt]
            · have hne_base : (w == vBase) = false :=
                decide_eq_false (fun h => hw (by
                  have := congrArg Fin.val h; dsimp only [vBase] at this; omega))
              have hveq : (w == vEta) = (w.val == N + j.val) := by
                by_cases h1 : w = vEta
                · subst h1; dsimp only [vEta]; simp
                · have h2 : w.val ≠ N + j.val := fun heq => h1 (Fin.ext (by
                    dsimp only [vEta]; exact heq))
                  simp [h1, h2]
              simp only [hw, ↓reduceDIte]
              by_cases hs : lt.sign = true <;>
                simp only [hs, Bool.false_eq_true, ↓reduceIte, hne_base, hveq, Int.add_zero,
                  CPLineqStep.ineq]
              · cases hwv : (w.val == N + j.val) <;> simp [hwv]
              · cases hwv : (w.val == N + j.val) <;> simp [hwv]
          · dsimp only [CPLineq.add, prop8UpperBoundIneq, fhl16LitU, s0, CPLineqStep.ineq, lt]
            by_cases hs : (fhl16LitAt A j).sign = true <;> simp [hs]
      | succ k' =>
          have hk' : k' < js.length := Nat.lt_of_succ_lt_succ hk
          have hih := fhl16UBStepsAux_getD A js prev3 k' hk'
          have hadd_eq : prev3.length + 3 * k' + 2 = prev.length + 3 * (k' + 1) + 2 := by
            rw [hlen3]; omega
          change (cpLineqRun prev3 (fhl16UBStepsAux A js (prev.length + 3))).getD
            (prev.length + 3 * (k' + 1) + 2) _ = _
          rw [← hlen3, ← hadd_eq]
          exact hih

private theorem fhl16S_mem_slackSystem {N : Nat} (A : CNF N) :
    ∀ l ∈ fhl16S A,
      l ∈ prop8SlackSystem (eqsToIneqs (fhl16ClauseSumEqs A)) (fhl16LitU A) := by
  intro l hl
  let P := fhl16TotalLits A
  dsimp only [fhl16S, eqsToIneqs, fhl16SEqs] at hl
  dsimp only [prop8SlackSystem, eqsToIneqs]
  rcases List.mem_append.mp hl with hpos | hneg
  · rcases List.mem_append.mp hpos with h1 | h2
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
      exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ he))
    · exact List.mem_append_right _ (List.mem_append_left _ h2)
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hneg
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h1
      have hneg_lift : cpNegate (prop8LiftBaseIneq (N + P) P e') =
          prop8LiftBaseIneq (N + P) P (cpNegate e') := by
        refine cpLineq_ext (funext fun v => ?_) rfl
        dsimp only [cpNegate, prop8LiftBaseIneq]
        split_ifs <;> omega
      rw [hneg_lift]
      exact List.mem_append_left _ (List.mem_map_of_mem
        (List.mem_append_right _ (List.mem_map_of_mem he')))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem h2))

private theorem fhl16UBIdx_spec {N : Nat} (A : CNF N) (j : Fin (fhl16TotalLits A)) :
    let P := fhl16TotalLits A
    let ubSteps := fhl16UBStepsAux A (List.finRange P) 0
    3 * j.val + 2 < (cpLineqRun [] ubSteps).length ∧
      (cpLineqRun [] ubSteps).getD (3 * j.val + 2) (.zero (N + P)) =
        prop8UpperBoundIneq (fhl16LitU A j) := by
  intro P ubSteps
  refine ⟨?_, ?_⟩
  · rw [cpLineqRun_length, List.length_nil, Nat.zero_add,
      fhl16UBStepsAux_length, List.length_finRange]
    have hj := j.isLt
    dsimp only [P]
    omega
  · have hj' : j.val < (List.finRange P).length := by simp; exact j.isLt
    have hget := fhl16UBStepsAux_getD A (List.finRange P) [] j.val hj'
    simp only [List.length_nil, Nat.zero_add, List.getElem_finRange] at hget
    have hcast : (Fin.cast (List.length_finRange (n := P)) ⟨j.val, hj'⟩ : Fin P) = j := Fin.ext rfl
    rw [hcast] at hget
    exact hget

/-- **Filmus–Hrubeš–Lauria (2016) Lemma 9b (Syntactic Reduction `S(A) ≤_p T(A)`):**
Every syntactic Cutting Planes refutation of `fhl16S A` compiles to a syntactic Cutting Planes
refutation of `fhl16T A` with at most `3 * fhl16TotalLits A + 2` additional steps via
Proposition 8 slack elimination. -/
def fhl16_lemma9_S_to_T {N : Nat} (A : CNF N) (π : SyntacticCPLineqProof (fhl16S A)) :
    SyntacticCPLineqProof (fhl16T A) :=
  prop8_batch_slack_elim (eqsToIneqs (fhl16ClauseSumEqs A)) (fhl16LitU A)
    (fhl16UBStepsAux A (List.finRange (fhl16TotalLits A)) 0)
    (fhl16UBStepsAux_valid A _ (List.finRange (fhl16TotalLits A)) [])
    (fun j => 3 * j.val + 2) (fhl16UBIdx_spec A)
    (cpLineqProof_weaken (fhl16S_mem_slackSystem A) π)

/-- Size bound for `fhl16_lemma9_S_to_T`: `π'.size ≤ π.size + 3 * fhl16TotalLits A + 2`. -/
theorem fhl16_lemma9_S_to_T_size {N : Nat} (A : CNF N) (π : SyntacticCPLineqProof (fhl16S A)) :
    (fhl16_lemma9_S_to_T A π).size ≤ π.size + 3 * fhl16TotalLits A + 2 := by
  dsimp only [fhl16_lemma9_S_to_T]
  refine Nat.le_trans (prop8_batch_slack_elim_size _ _ _ _ _ _ _) ?_
  rw [cpLineqProof_weaken_size, fhl16UBStepsAux_length, List.length_finRange]
  omega

private def fhl16SplitEquiv (nA nB nZ PA PB : Nat) :
    Fin ((nA + nB + nZ) + (PA + PB)) ≃ Fin ((nA + PA) + (nB + PB) + nZ) where
  toFun v :=
    ⟨if v.val < nA then v.val
     else if v.val < nA + nB then nA + PA + (v.val - nA)
     else if v.val < nA + nB + nZ then nA + PA + nB + PB + (v.val - (nA + nB))
     else if v.val < nA + nB + nZ + PA then nA + (v.val - (nA + nB + nZ))
     else nA + PA + nB + (v.val - (nA + nB + nZ + PA)), by
      have hv := v.isLt
      split_ifs <;> omega⟩
  invFun w :=
    ⟨if w.val < nA then w.val
     else if w.val < nA + PA then nA + nB + nZ + (w.val - nA)
     else if w.val < nA + PA + nB then nA + (w.val - (nA + PA))
     else if w.val < nA + PA + nB + PB then nA + nB + nZ + PA + (w.val - (nA + PA + nB))
     else nA + nB + (w.val - (nA + PA + nB + PB)), by
      have hw := w.isLt
      split_ifs <;> omega⟩
  left_inv v := Fin.ext (by
    have hv := v.isLt
    dsimp only
    split_ifs <;> omega)
  right_inv w := Fin.ext (by
    have hw := w.isLt
    dsimp only
    split_ifs <;> omega)

private noncomputable def fhl16SplitEquivS {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) :
    Fin ((nA + nB + nZ) + fhl16TotalLits S.toCNF) ≃
      Fin ((nA + fhl16TotalLits S.clausesA) + (nB + fhl16TotalLits S.clausesB) + nZ) where
  toFun v :=
    let PA := fhl16TotalLits S.clausesA
    let PB := fhl16TotalLits S.clausesB
    ⟨if v.val < nA then v.val
     else if v.val < nA + nB then nA + PA + (v.val - nA)
     else if v.val < nA + nB + nZ then nA + PA + nB + PB + (v.val - (nA + nB))
     else if v.val < nA + nB + nZ + PA then nA + (v.val - (nA + nB + nZ))
     else nA + PA + nB + (v.val - (nA + nB + nZ + PA)), by
      have hv := v.isLt
      have hP : fhl16TotalLits S.toCNF = PA + PB := by rw [SplitCNF.toCNF, fhl16TotalLits_append]
      split_ifs <;> omega⟩
  invFun w :=
    let PA := fhl16TotalLits S.clausesA
    let PB := fhl16TotalLits S.clausesB
    ⟨if w.val < nA then w.val
     else if w.val < nA + PA then nA + nB + nZ + (w.val - nA)
     else if w.val < nA + PA + nB then nA + (w.val - (nA + PA))
     else if w.val < nA + PA + nB + PB then nA + nB + nZ + PA + (w.val - (nA + PA + nB))
     else nA + nB + (w.val - (nA + PA + nB + PB)), by
      have hw := w.isLt
      have hP : fhl16TotalLits S.toCNF = PA + PB := by rw [SplitCNF.toCNF, fhl16TotalLits_append]
      split_ifs <;> omega⟩
  left_inv v := Fin.ext (by
    have hv := v.isLt
    have hP : fhl16TotalLits S.toCNF = fhl16TotalLits S.clausesA + fhl16TotalLits S.clausesB := by
      rw [SplitCNF.toCNF, fhl16TotalLits_append]
    dsimp only
    split_ifs <;> omega)
  right_inv w := Fin.ext (by
    have hw := w.isLt
    have hP : fhl16TotalLits S.toCNF = fhl16TotalLits S.clausesA + fhl16TotalLits S.clausesB := by
      rw [SplitCNF.toCNF, fhl16TotalLits_append]
    dsimp only
    split_ifs <;> omega)

private theorem fhl16SplitEquivS_symm_X {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (i : Fin (nA + fhl16TotalLits S.clausesA)) :
    let w := (fhl16SplitEquivS S).symm (splitVarX (nA + fhl16TotalLits S.clausesA)
      (nB + fhl16TotalLits S.clausesB) nZ i)
    (i.val < nA ∧ w.val = i.val) ∨
      (nA ≤ i.val ∧ w.val = (nA + nB + nZ) + (i.val - nA)) := by
  intro w
  dsimp only [w, fhl16SplitEquivS, fhl16SplitEquiv, Equiv.symm, splitVarX]
  by_cases hi : i.val < nA
  · left; simp [hi]
  · right
    have hlt : i.val < nA + fhl16TotalLits S.clausesA := i.isLt
    simp [hi, hlt]; omega

private theorem fhl16SplitEquivS_symm_Y {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (y : Fin (nB + fhl16TotalLits S.clausesB)) :
    let w := (fhl16SplitEquivS S).symm (splitVarY (nA + fhl16TotalLits S.clausesA)
      (nB + fhl16TotalLits S.clausesB) nZ y)
    (y.val < nB ∧ w.val = nA + y.val) ∨
      (nB ≤ y.val ∧ w.val = (nA + nB + nZ) + fhl16TotalLits S.clausesA + (y.val - nB)) := by
  intro w
  let PA := fhl16TotalLits S.clausesA
  let PB := fhl16TotalLits S.clausesB
  dsimp only [w, fhl16SplitEquivS, fhl16SplitEquiv, Equiv.symm, splitVarY]
  by_cases hy : y.val < nB
  · left
    have h1 : ¬ (nA + PA + y.val < nA) := by omega
    have h2 : ¬ (nA + PA + y.val < nA + PA) := by omega
    have h3 : nA + PA + y.val < nA + PA + nB := by omega
    refine ⟨hy, ?_⟩
    simp [PA, h1, h2, h3]
  · right
    have h1 : ¬ (nA + PA + y.val < nA) := by omega
    have h2 : ¬ (nA + PA + y.val < nA + PA) := by omega
    have h3 : ¬ (nA + PA + y.val < nA + PA + nB) := by omega
    have h4 : nA + PA + y.val < nA + PA + nB + PB := by have := y.isLt; dsimp only [PB]; omega
    refine ⟨Nat.le_of_not_lt hy, ?_⟩
    simp [PA, PB, h1, h2, h3, h4]; omega

private theorem fhl16SplitEquivS_symm_Z {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (z : Fin nZ) :
    ((fhl16SplitEquivS S).symm (splitVarZ (nA + fhl16TotalLits S.clausesA)
      (nB + fhl16TotalLits S.clausesB) nZ z)).val = nA + nB + z.val := by
  let PA := fhl16TotalLits S.clausesA
  let PB := fhl16TotalLits S.clausesB
  dsimp only [fhl16SplitEquivS, fhl16SplitEquiv, Equiv.symm, splitVarZ]
  have h1 : ¬ (nA + PA + (nB + PB) + z.val < nA) := by omega
  have h2 : ¬ (nA + PA + (nB + PB) + z.val < nA + PA) := by omega
  have h3 : ¬ (nA + PA + (nB + PB) + z.val < nA + PA + nB) := by omega
  have h4 : ¬ (nA + PA + (nB + PB) + z.val < nA + PA + nB + PB) := by omega
  simp [PA, PB, h1, h2, h3, h4]; omega

private def firstTrueLitIdx {N : Nat} (a : Assignment N) : Clause N → Option Nat
  | [] => none
  | lt :: rest => if lt.eval a then some 0 else (firstTrueLitIdx a rest).map (· + 1)

private theorem firstTrueLitIdx_spec {N : Nat} (a : Assignment N) :
    ∀ (c : Clause N), c.eval a = true →
      ∃ r : Nat, firstTrueLitIdx a c = some r ∧
        ∃ hr : r < c.length, (c[r]'hr).eval a = true
  | [], hc => by simp [Clause.eval] at hc
  | lt :: rest, hc => by
      dsimp only [firstTrueLitIdx]
      cases hlt : lt.eval a with
      | true => exact ⟨0, rfl, Nat.zero_lt_succ _, hlt⟩
      | false =>
          have hrest : Clause.eval rest a = true := by
            rw [Clause.eval_eq_true_iff] at hc ⊢
            rcases hc with ⟨x, hx, hxt⟩
            rcases List.mem_cons.mp hx with rfl | hxrest
            · rw [hlt] at hxt; cases hxt
            · exact ⟨x, hxrest, hxt⟩
          obtain ⟨r, hr_eq, hr_lt, hval⟩ := firstTrueLitIdx_spec a rest hrest
          refine ⟨r + 1, by simp [hr_eq], Nat.succ_lt_succ hr_lt, hval⟩

private theorem firstTrueLitIdx_eq_some {N : Nat} (a : Assignment N) :
    ∀ (c : Clause N) {r : Nat}, firstTrueLitIdx a c = some r →
      ∃ hr : r < c.length, (c[r]'hr).eval a = true
  | [], _, h => by cases h
  | lt :: rest, r, h => by
      dsimp only [firstTrueLitIdx] at h
      split_ifs at h with hlt
      · obtain rfl := Option.some.inj h
        exact ⟨Nat.zero_lt_succ _, hlt⟩
      · obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨hr'_lt, hr'_val⟩ := firstTrueLitIdx_eq_some a rest hr'
        exact ⟨Nat.succ_lt_succ hr'_lt, hr'_val⟩

private theorem list_get_append_right {α : Type _} (as bs : List α) {i : Nat}
    (h : as.length ≤ i) (hi : i < (as ++ bs).length) (hj : i - as.length < bs.length) :
    (as ++ bs).get ⟨i, hi⟩ = bs.get ⟨i - as.length, hj⟩ := by
  simp only [List.get_eq_getElem, List.getElem_append_right h]

private theorem list_get_congr_list {α : Type _} {l₁ l₂ : List α} (hl : l₁ = l₂)
    {i : Nat} (h₁ : i < l₁.length) (h₂ : i < l₂.length) :
    l₁.get ⟨i, h₁⟩ = l₂.get ⟨i, h₂⟩ := by
  subst hl; rfl

private def selectForCNF {N : Nat} (a : Assignment N) : CNF N → Nat → Nat → Bool
  | [], _, _ => false
  | c :: cs, off, idx =>
      if idx < off + c.length then decide (firstTrueLitIdx a c = some (idx - off))
      else selectForCNF a cs (off + c.length) idx

private theorem selectForCNF_eval_true {N : Nat} (a : Assignment N) :
    ∀ (cs : CNF N) (off idx : Nat) (hlo : off ≤ idx) (hhi : idx < off + fhl16TotalLits cs),
      selectForCNF a cs off idx = true →
      ((fhl16Lits cs).get ⟨idx - off, by rw [fhl16Lits_length]; omega⟩).eval a = true
  | [], _, _, hlo, hhi, _ => by
      simp only [fhl16TotalLits, List.map_nil, List.sum_nil] at hhi
      omega
  | c :: cs, off, idx, hlo, hhi, hsel => by
      have htot : c.length + fhl16TotalLits cs = fhl16TotalLits (c :: cs) := by
        simp only [fhl16TotalLits, List.map_cons, List.sum_cons]
      dsimp only [selectForCNF] at hsel
      by_cases hlt : idx < off + c.length
      · simp only [hlt, ↓reduceIte, decide_eq_true_eq] at hsel
        obtain ⟨hr_lt, hr_val⟩ := firstTrueLitIdx_eq_some a c hsel
        have hlt_app : idx - off < c.length := by omega
        simp only [fhl16Lits, List.get_eq_getElem, List.getElem_append_left hlt_app]
        exact hr_val
      · simp only [hlt, ↓reduceIte] at hsel
        have hlt_cs : idx < (off + c.length) + fhl16TotalLits cs := by omega
        have hih := selectForCNF_eval_true a cs (off + c.length) idx (by omega) hlt_cs hsel
        have hge : c.length ≤ idx - off := by omega
        have hj : idx - off - c.length < (fhl16Lits cs).length := by rw [fhl16Lits_length]; omega
        have hget_app := list_get_append_right c (fhl16Lits cs) hge
          (by rw [List.length_append, fhl16Lits_length]; omega) hj
        change ((c ++ fhl16Lits cs).get ⟨idx - off, _⟩).eval a = true
        rw [hget_app]
        have hfin : (⟨idx - off - c.length, hj⟩ : Fin (fhl16Lits cs).length) =
            ⟨idx - (off + c.length), by rw [fhl16Lits_length]; omega⟩ :=
          Fin.ext (by simp only [Fin.val_mk]; omega)
        rw [hfin]
        exact hih

private theorem selectForCNF_sum_one {N : Nat} (a : Assignment N) (P : Nat) :
    ∀ (cs : CNF N) (off : Nat) (h : off + fhl16TotalLits cs ≤ P),
      cs.eval a = true →
      ∀ p ∈ fhl16ClauseSlots P cs off h,
        intSum p.2 (fun j => if selectForCNF a cs off j.val then 1 else 0) = 1
  | [], _, _, _, _, hp => False.elim (by cases hp)
  | c₀ :: cs, off, h, hcs_eval, p, hp => by
      have htot : c₀.length + fhl16TotalLits cs = fhl16TotalLits (c₀ :: cs) := by
        simp only [fhl16TotalLits, List.map_cons, List.sum_cons]
      have hc₀_eval : c₀.eval a = true := (CNF.eval_eq_true_iff _ _).mp hcs_eval c₀ List.mem_cons_self
      have hcs'_eval : CNF.eval cs a = true :=
        (CNF.eval_eq_true_iff _ _).mpr fun d hd =>
          (CNF.eval_eq_true_iff _ _).mp hcs_eval d (List.mem_cons_of_mem _ hd)
      dsimp only [fhl16ClauseSlots] at hp
      rcases List.mem_cons.mp hp with rfl | hrest
      · obtain ⟨r, hr_eq, hr_lt, _⟩ := firstTrueLitIdx_spec a c₀ hc₀_eval
        let etas := (List.finRange c₀.length).map fun k : Fin c₀.length =>
          (⟨off + k.val, by omega⟩ : Fin P)
        have hnd : etas.Nodup := List.Nodup.map (fun u v huv => Fin.ext (by
          have hv := congrArg Fin.val huv; dsimp only at hv; omega)) (List.nodup_finRange _)
        let jr : Fin P := ⟨off + r, by omega⟩
        have hjr_mem : jr ∈ etas :=
          List.mem_map.mpr ⟨⟨r, hr_lt⟩, List.mem_finRange _, rfl⟩
        rw [intSum_single_fin hnd hjr_mem]
        · have hlt : jr.val < off + c₀.length := by dsimp only [jr]; omega
          have hsub : jr.val - off = r := by dsimp only [jr]; omega
          simp [selectForCNF, hlt, hsub, hr_eq]
        · intro j hj hne
          obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
          have hlt : off + k.val < off + c₀.length := by have := k.isLt; omega
          have hkne : k.val ≠ r := fun heq => hne (Fin.ext (by dsimp only [jr]; omega))
          have hsub : (⟨off + k.val, by omega⟩ : Fin P).val - off = k.val := by dsimp only; omega
          have hnf : firstTrueLitIdx a c₀ ≠ some k.val := by
            rw [hr_eq]
            intro heq
            exact hkne (Option.some.inj heq).symm
          simp [selectForCNF, hlt, hsub, hnf]
      · have hih := selectForCNF_sum_one a P cs (off + c₀.length) (by omega) hcs'_eval p hrest
        have hsp := fhl16ClauseSlots_spec P cs (off + c₀.length) (by omega) p hrest
        have hcongr : intSum p.2 (fun j => if selectForCNF a (c₀ :: cs) off j.val then 1 else 0) =
            intSum p.2 (fun j => if selectForCNF a cs (off + c₀.length) j.val then 1 else 0) := by
          refine intSum_congr fun j hj => ?_
          obtain ⟨k, hk_et, rfl⟩ := List.getElem_of_mem hj
          have hk_c : k < p.1.length := by rw [← hsp.2.2.1]; exact hk_et
          have hlo := (hsp.2.2.2 k hk_c hk_et).1
          have hnot : ¬ ((p.2[k]'hk_et).val < off + c₀.length) := by omega
          dsimp only [selectForCNF]
          simp only [hnot, ↓reduceIte]
        rw [hcongr, hih]

private theorem fhl16TotalLits_add_le {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) :
    0 + fhl16TotalLits S.clausesA ≤ fhl16TotalLits S.toCNF ∧
    fhl16TotalLits S.clausesA + fhl16TotalLits S.clausesB ≤ fhl16TotalLits S.toCNF := by
  rw [SplitCNF.toCNF, fhl16TotalLits_append]
  exact ⟨by omega, by omega⟩

private noncomputable def splitFHL16T {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) :
    SplitCPLineqs (nA + fhl16TotalLits S.clausesA) (nB + fhl16TotalLits S.clausesB) nZ :=
  let N := nA + nB + nZ
  let PA := fhl16TotalLits S.clausesA
  let PB := fhl16TotalLits S.clausesB
  let P := fhl16TotalLits S.toCNF
  let hle := fhl16TotalLits_add_le S
  let e := fhl16SplitEquivS S
  let slotsA := fhl16ClauseSlots P S.clausesA 0 hle.1
  let slotsB := fhl16ClauseSlots P S.clausesB PA hle.2
  let eqsA := slotsA.map fun p => fhl16SumEq N P p.2
  let eqsB := slotsB.map fun p => fhl16SumEq N P p.2
  let litUA := (List.finRange PA).map fun jA : Fin PA =>
    fhl16LitU S.toCNF ⟨jA.val, by
      have := jA.isLt; have := hle.2; dsimp only [PA, PB, P] at *; omega⟩
  let litUB := (List.finRange PB).map fun jB : Fin PB =>
    fhl16LitU S.toCNF ⟨PA + jB.val, by
      have := jB.isLt; have := hle.2; dsimp only [PA, PB, P] at *; omega⟩
  { ineqsA := (eqsToIneqs eqsA ++ litUA).map (cpReindex e)
    ineqsB := (eqsToIneqs eqsB ++ litUB).map (cpReindex e)
    onlyXZ := by
      intro l hl y
      obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
      dsimp only [cpReindex]
      let w := e.symm (splitVarY (nA + PA) (nB + PB) nZ y)
      have hw_case := fhl16SplitEquivS_symm_Y S y
      have hw_eq : (fhl16SplitEquivS S).symm (splitVarY (nA + fhl16TotalLits S.clausesA)
          (nB + fhl16TotalLits S.clausesB) nZ y) = w := rfl
      rw [hw_eq] at hw_case
      rcases List.mem_append.mp hl₀ with heq | hlit
      · have heq_zero : ∀ p ∈ slotsA, ∀ m : CPLineq (N + P),
            m = fhl16SumEq N P p.2 ∨ m = cpNegate (fhl16SumEq N P p.2) → m.coeffs w = 0 := by
          intro p hp m hm
          have hsp := fhl16ClauseSlots_spec P S.clausesA 0 hle.1 p hp
          have hnot_in : ∀ hge : N ≤ w.val, (⟨w.val - N, by omega⟩ : Fin P) ∉ p.2 := by
            intro hge hmem
            obtain ⟨k, hk_p2, hk_eq⟩ := List.getElem_of_mem hmem
            have hk_p1 : k < p.1.length := by rw [← hsp.2.2.1]; exact hk_p2
            have hhi := (hsp.2.2.2 k hk_p1 hk_p2).2.1
            have hval_lt : (p.2[k]'hk_p2).val < PA := by omega
            rw [hk_eq] at hval_lt
            dsimp only [N] at hval_lt
            rcases hw_case with ⟨hy, hweq⟩ | ⟨hy, hweq⟩
            · have := y.isLt; omega
            · omega
          rcases hm with rfl | rfl
          · dsimp only [fhl16SumEq]
            split_ifs with hge hm_in
            · exact False.elim (hnot_in hge hm_in)
            · rfl
            · rfl
          · dsimp only [cpNegate, fhl16SumEq]
            split_ifs with hge hm_in
            · exact False.elim (hnot_in hge hm_in)
            · simp
            · simp
        rcases List.mem_append.mp heq with hp1 | hp2
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp1
          exact heq_zero p hp _ (Or.inl rfl)
        · obtain ⟨m, hm_mem, rfl⟩ := List.mem_map.mp hp2
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm_mem
          exact heq_zero p hp _ (Or.inr rfl)
      · obtain ⟨jA, _, rfl⟩ := List.mem_map.mp hlit
        let j : Fin P := ⟨jA.val, by
          have := jA.isLt; have := hle.2; dsimp only [PA, PB, P] at *; omega⟩
        let lt := fhl16LitAt S.toCNF j
        have hlt_eq : lt = (fhl16Lits S.clausesA).get ⟨jA.val,
            by rw [fhl16Lits_length]; exact jA.isLt⟩ := by
          dsimp only [lt, fhl16LitAt, SplitCNF.toCNF, j]
          simp only [fhl16Lits_append, List.get_eq_getElem,
            List.getElem_append_left (by rw [fhl16Lits_length]; exact jA.isLt)]
        obtain ⟨c, hcA, hlt_mem⟩ := fhl16Lits_mem_clause S.clausesA
          (by rw [fhl16Lits_length]; exact jA.isLt)
        rw [← hlt_eq] at hlt_mem
        have hc_xz := S.onlyXZ c hcA
        dsimp only [isAClause] at hc_xz
        rw [List.all_eq_true] at hc_xz
        have hny := hc_xz lt hlt_mem
        simp only [isVarY, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
          not_le, not_lt] at hny
        dsimp only [fhl16LitU]
        change (if h : w.val < N then _ else _) = 0
        rcases hw_case with ⟨hy, hweq⟩ | ⟨hy, hweq⟩
        · have hwN : w.val < N := by omega
          simp only [hwN, ↓reduceDIte, beq_iff_eq]
          split_ifs with h1 <;> first
            | rfl
            | (exfalso; have hval : lt.var.val = w.val := congrArg Fin.val h1
               rcases hny with h1' | h2' <;> omega)
        · have hwN : ¬ (w.val < N) := by omega
          simp only [hwN, ↓reduceDIte, beq_iff_eq]
          split_ifs with h1 <;> first
            | rfl
            | (exfalso; have hval : w.val = N + j.val := h1
               dsimp only [N, j] at hval; omega)
    onlyYZ := by
      intro l hl x
      obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
      dsimp only [cpReindex]
      let w := e.symm (splitVarX (nA + PA) (nB + PB) nZ x)
      have hw_case := fhl16SplitEquivS_symm_X S x
      have hw_eq : (fhl16SplitEquivS S).symm (splitVarX (nA + fhl16TotalLits S.clausesA)
          (nB + fhl16TotalLits S.clausesB) nZ x) = w := rfl
      rw [hw_eq] at hw_case
      rcases List.mem_append.mp hl₀ with heq | hlit
      · have heq_zero : ∀ p ∈ slotsB, ∀ m : CPLineq (N + P),
            m = fhl16SumEq N P p.2 ∨ m = cpNegate (fhl16SumEq N P p.2) → m.coeffs w = 0 := by
          intro p hp m hm
          have hsp := fhl16ClauseSlots_spec P S.clausesB PA hle.2 p hp
          have hnot_in : ∀ hge : N ≤ w.val, (⟨w.val - N, by omega⟩ : Fin P) ∉ p.2 := by
            intro hge hmem
            obtain ⟨k, hk_p2, hk_eq⟩ := List.getElem_of_mem hmem
            have hk_p1 : k < p.1.length := by rw [← hsp.2.2.1]; exact hk_p2
            have hlo := (hsp.2.2.2 k hk_p1 hk_p2).1
            rw [hk_eq] at hlo
            dsimp only [N] at hge hlo
            rcases hw_case with ⟨hx, hweq⟩ | ⟨hx, hweq⟩
            · omega
            · have := x.isLt; omega
          rcases hm with rfl | rfl
          · dsimp only [fhl16SumEq]
            split_ifs with hge hm_in
            · exact False.elim (hnot_in hge hm_in)
            · rfl
            · rfl
          · dsimp only [cpNegate, fhl16SumEq]
            split_ifs with hge hm_in
            · exact False.elim (hnot_in hge hm_in)
            · simp
            · simp
        rcases List.mem_append.mp heq with hp1 | hp2
        · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp1
          exact heq_zero p hp _ (Or.inl rfl)
        · obtain ⟨m, hm_mem, rfl⟩ := List.mem_map.mp hp2
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm_mem
          exact heq_zero p hp _ (Or.inr rfl)
      · obtain ⟨jB, _, rfl⟩ := List.mem_map.mp hlit
        let j : Fin P := ⟨PA + jB.val, by
          have := jB.isLt; have := hle.2; dsimp only [PA, PB, P] at *; omega⟩
        let lt := fhl16LitAt S.toCNF j
        have hlt_eq : lt = (fhl16Lits S.clausesB).get ⟨jB.val,
            by rw [fhl16Lits_length]; exact jB.isLt⟩ := by
          dsimp only [lt, fhl16LitAt, SplitCNF.toCNF, j]
          have hlenA : (fhl16Lits S.clausesA).length = PA := fhl16Lits_length S.clausesA
          have hge : (fhl16Lits S.clausesA).length ≤ PA + jB.val := by rw [hlenA]; omega
          have hlt_app : PA + jB.val < (fhl16Lits S.clausesA ++ fhl16Lits S.clausesB).length := by
            rw [List.length_append, hlenA, fhl16Lits_length]; have := jB.isLt; dsimp only [PB] at this; omega
          have hlt_sub : PA + jB.val - (fhl16Lits S.clausesA).length < (fhl16Lits S.clausesB).length := by
            rw [hlenA, fhl16Lits_length]; have := jB.isLt; dsimp only [PB] at this; omega
          exact (list_get_congr_list (fhl16Lits_append S.clausesA S.clausesB) _ hlt_app).trans
            ((list_get_append_right (fhl16Lits S.clausesA) (fhl16Lits S.clausesB) hge hlt_app hlt_sub).trans
              (congrArg (fhl16Lits S.clausesB).get (Fin.ext (by simp only [Fin.val_mk]; rw [hlenA]; omega))))
        obtain ⟨c, hcB, hlt_mem⟩ := fhl16Lits_mem_clause S.clausesB
          (by rw [fhl16Lits_length]; exact jB.isLt)
        rw [← hlt_eq] at hlt_mem
        have hc_yz := S.onlyYZ c hcB
        dsimp only [isBClause] at hc_yz
        rw [List.all_eq_true] at hc_yz
        have hnx := hc_yz lt hlt_mem
        simp only [isVarX, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hnx
        dsimp only [fhl16LitU]
        change (if h : w.val < N then _ else _) = 0
        rcases hw_case with ⟨hx, hweq⟩ | ⟨hx, hweq⟩
        · have hwN : w.val < N := by omega
          simp only [hwN, ↓reduceDIte, beq_iff_eq]
          split_ifs with h1 <;> first
            | rfl
            | (exfalso; have hval : lt.var.val = w.val := congrArg Fin.val h1; omega)
        · have hwN : ¬ (w.val < N) := by omega
          simp only [hwN, ↓reduceDIte, beq_iff_eq]
          split_ifs with h1 <;> first
            | rfl
            | (exfalso; have hval : w.val = N + j.val := h1
               have : x.val - nA < PA := by have := x.isLt; omega
               dsimp only [N, j] at hval; omega) }

private theorem splitFHL16T_zNonneg {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (hzpos : S.zPosOnlyInA) : (splitFHL16T S).zNonnegInA := by
  intro l hl z
  dsimp only [splitFHL16T] at hl
  obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
  dsimp only [cpReindex]
  let N := nA + nB + nZ
  let PA := fhl16TotalLits S.clausesA
  let PB := fhl16TotalLits S.clausesB
  let P := fhl16TotalLits S.toCNF
  let hle := fhl16TotalLits_add_le S
  let w := (fhl16SplitEquivS S).symm (splitVarZ (nA + PA) (nB + PB) nZ z)
  have hw_val : w.val = nA + nB + z.val := fhl16SplitEquivS_symm_Z S z
  have hw_ltN : w.val < N := by have := z.isLt; dsimp only [N]; omega
  rcases List.mem_append.mp hl₀ with heq | hlit
  · rcases List.mem_append.mp heq with hp1 | hp2
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
      dsimp only [fhl16SumEq]
      split_ifs <;> simp
    · obtain ⟨m, hm_mem, rfl⟩ := List.mem_map.mp hp2
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm_mem
      dsimp only [cpNegate, fhl16SumEq]
      split_ifs with h1 <;> first
        | (simp; done)
        | (exfalso; have hw_le : N ≤ ↑w := h1; dsimp only [N] at hw_ltN hw_le; omega)
  · obtain ⟨jA, _, rfl⟩ := List.mem_map.mp hlit
    let j : Fin P := ⟨jA.val, by
      have := jA.isLt; have := hle.2; dsimp only [PA, PB, P] at *; omega⟩
    let lt := fhl16LitAt S.toCNF j
    have hlt_eq : lt = (fhl16Lits S.clausesA).get ⟨jA.val,
        by rw [fhl16Lits_length]; exact jA.isLt⟩ := by
      dsimp only [lt, fhl16LitAt, SplitCNF.toCNF, j]
      simp only [fhl16Lits_append, List.get_eq_getElem,
        List.getElem_append_left (by rw [fhl16Lits_length]; exact jA.isLt)]
    obtain ⟨c, hcA, hlt_mem⟩ := fhl16Lits_mem_clause S.clausesA
      (by rw [fhl16Lits_length]; exact jA.isLt)
    rw [← hlt_eq] at hlt_mem
    dsimp only [fhl16LitU]
    change 0 ≤ if h : w.val < N then _ else _
    simp only [hw_ltN, ↓reduceDIte, beq_iff_eq]
    split_ifs with hvar hsign
    · omega
    · exfalso
      have hvar' : lt.var = ⟨w.val, hw_ltN⟩ := hvar
      have hiz : isVarZ nA nB nZ lt.var = true := by
        dsimp only [isVarZ]; rw [hvar']; exact decide_eq_true (by dsimp only; omega)
      have hpos := hzpos c hcA lt hlt_mem hiz
      dsimp only [lt] at hpos
      rw [hpos] at hsign
      exact hsign rfl
    · omega

private theorem splitFHL16T_maxZNonzero_le_one {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) :
    maxZNonzero (nA := nA + fhl16TotalLits S.clausesA) (nB := nB + fhl16TotalLits S.clausesB)
      (nZ := nZ) (splitFHL16T S).ineqsA ≤ 1 := by
  let L := splitFHL16T S
  let nA' := nA + fhl16TotalLits S.clausesA
  let nB' := nB + fhl16TotalLits S.clausesB
  let N := nA + nB + nZ
  let PA := fhl16TotalLits S.clausesA
  let PB := fhl16TotalLits S.clausesB
  let P := fhl16TotalLits S.toCNF
  let hle := fhl16TotalLits_add_le S
  have hP : P = PA + PB := by dsimp only [P, SplitCNF.toCNF, PA, PB]; exact fhl16TotalLits_append _ _
  suffices h : ∀ (ls : List (CPLineq (nA' + nB' + nZ))) (acc : Nat),
      acc ≤ 1 →
      (∀ l ∈ ls, (nonzeroZVars (nA := nA') (nB := nB') (nZ := nZ) l).length ≤ 1) →
      ls.foldl (fun a l => max a (nonzeroZVars (nA := nA') (nB := nB') (nZ := nZ) l).length) acc ≤ 1 by
    refine h L.ineqsA 0 (Nat.zero_le _) fun l hl => ?_
    dsimp only [L, splitFHL16T] at hl
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    have hZ_val : ∀ k : Fin nZ,
        ((fhl16SplitEquivS S).symm (splitVarZ nA' nB' nZ k)).val = nA + nB + k.val :=
      fhl16SplitEquivS_symm_Z S
    rcases List.mem_append.mp hl₀ with heq | hlit
    · have h0 : ∀ m ∈ eqsToIneqs ((fhl16ClauseSlots P S.clausesA 0 hle.1).map
          fun p => fhl16SumEq N P p.2),
          ∀ k : Fin nZ, (cpReindex (fhl16SplitEquivS S) m).coeffs (splitVarZ nA' nB' nZ k) = 0 := by
        intro m hm k
        dsimp only [cpReindex]
        have hltN : ¬ (nA + nB + nZ ≤ ((fhl16SplitEquivS S).symm (splitVarZ nA' nB' nZ k)).val) := by
          rw [hZ_val]; have := k.isLt; omega
        rcases List.mem_append.mp hm with hp1 | hp2
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
          dsimp only [fhl16SumEq]; simp [hltN, N]
        · obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hp2
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm'
          dsimp only [cpNegate, fhl16SumEq]; simp [hltN, N]
      have hfil : nonzeroZVars (nA := nA') (nB := nB') (nZ := nZ)
          (cpReindex (fhl16SplitEquivS S) l₀) = [] := by
        dsimp only [nonzeroZVars]
        rw [List.filter_eq_nil_iff]
        intro k _
        simp [h0 l₀ heq k]
      rw [hfil]; simp
    · obtain ⟨jA, _, rfl⟩ := List.mem_map.mp hlit
      let j : Fin P := ⟨jA.val, by
        have := jA.isLt; have := hle.2; dsimp only [PA, PB, P] at *; omega⟩
      let lt := fhl16LitAt S.toCNF j
      by_cases hge : nA + nB ≤ lt.var.val
      · let k₀ : Fin nZ := ⟨lt.var.val - (nA + nB), by have := lt.var.isLt; omega⟩
        have hsub : ∀ k ∈ nonzeroZVars (nA := nA') (nB := nB') (nZ := nZ)
            (cpReindex (fhl16SplitEquivS S) (fhl16LitU S.toCNF j)), k ∈ [k₀] := by
          intro k hk
          dsimp only [nonzeroZVars] at hk
          rw [List.mem_filter, decide_eq_true_eq] at hk
          have hnz := hk.2
          dsimp only [cpReindex, fhl16LitU] at hnz
          have hltN : ((fhl16SplitEquivS S).symm (splitVarZ nA' nB' nZ k)).val < nA + nB + nZ := by
            rw [hZ_val]; have := k.isLt; omega
          simp only [hltN, ↓reduceDIte] at hnz
          by_cases heq : lt.var = ⟨((fhl16SplitEquivS S).symm (splitVarZ nA' nB' nZ k)).val, hltN⟩
          · have hval := congrArg Fin.val heq
            rw [hZ_val] at hval
            exact List.mem_singleton.mpr (Fin.ext (by dsimp only [k₀]; omega))
          · have hbf : (lt.var ==
                ⟨((fhl16SplitEquivS S).symm (splitVarZ nA' nB' nZ k)).val, hltN⟩) = false :=
              beq_false_of_ne heq
            simp [hbf, lt] at hnz
        have hnodup : (nonzeroZVars (nA := nA') (nB := nB') (nZ := nZ)
            (cpReindex (fhl16SplitEquivS S) (fhl16LitU S.toCNF j))).Nodup :=
          List.Nodup.filter _ (List.nodup_finRange _)
        cases hfil_list : nonzeroZVars (nA := nA') (nB := nB') (nZ := nZ)
            (cpReindex (fhl16SplitEquivS S) (fhl16LitU S.toCNF j)) with
        | nil => simp
        | cons a tl =>
            cases tl with
            | nil => simp
            | cons b _ =>
                rw [hfil_list] at hnodup
                have ha : a = k₀ := List.mem_singleton.mp (hsub a (by rw [hfil_list]; simp))
                have hb : b = k₀ := List.mem_singleton.mp (hsub b (by rw [hfil_list]; simp))
                subst ha; subst hb
                exact False.elim ((List.nodup_cons.mp hnodup).1 (by simp))
      · have hfil : nonzeroZVars (nA := nA') (nB := nB') (nZ := nZ)
            (cpReindex (fhl16SplitEquivS S) (fhl16LitU S.toCNF j)) = [] := by
          dsimp only [nonzeroZVars]
          rw [List.filter_eq_nil_iff]
          intro k _
          simp only [cpReindex, fhl16LitU, decide_eq_true_eq, ne_eq, not_not]
          have hltN : ((fhl16SplitEquivS S).symm (splitVarZ nA' nB' nZ k)).val < nA + nB + nZ := by
            rw [hZ_val]; have := k.isLt; omega
          simp only [hltN, ↓reduceDIte]
          have hne : (lt.var ==
              ⟨((fhl16SplitEquivS S).symm (splitVarZ nA' nB' nZ k)).val, hltN⟩) = false := by
            refine beq_false_of_ne fun heq => ?_
            have hval := congrArg Fin.val heq
            rw [hZ_val] at hval
            omega
          simp [hne, lt]
        rw [hfil]; simp
  intro ls acc hacc hall
  induction ls generalizing acc with
  | nil => exact hacc
  | cons d ds ih =>
      exact ih (max acc (nonzeroZVars (nA := nA') (nB := nB') (nZ := nZ) d).length)
        (Nat.max_le.mpr ⟨hacc, hall d List.mem_cons_self⟩)
        (fun x hx => hall x (List.mem_cons_of_mem _ hx))

private theorem fhl16SplitEquivS_splitAssignA {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (x : Assignment nA) (ηA : Assignment (fhl16TotalLits S.clausesA)) (z : Assignment nZ) :
    let PA := fhl16TotalLits S.clausesA
    let _PB := fhl16TotalLits S.clausesB
    let N := nA + nB + nZ
    let x' : Assignment (nA + PA) := fun i =>
      if h : i.val < nA then x ⟨i.val, h⟩ else ηA ⟨i.val - nA, by have := i.isLt; omega⟩
    let aXZ : Assignment N := splitAssign x (fun _ => false) z
    ∀ v : Fin (N + fhl16TotalLits S.toCNF),
      splitAssign x' (fun _ => false) z (fhl16SplitEquivS S v) =
        if h : v.val < N then aXZ ⟨v.val, h⟩
        else if h2 : v.val < N + PA then ηA ⟨v.val - N, by omega⟩
        else false := by
  intro PA PB N x' aXZ v
  have hP : fhl16TotalLits S.toCNF = PA + PB := by
    dsimp only [SplitCNF.toCNF, PA, PB]
    exact fhl16TotalLits_append _ _
  dsimp only [fhl16SplitEquivS, fhl16SplitEquiv, splitAssign]
  by_cases h1 : v.val < nA
  · have hA : v.val < nA + PA := by omega
    have hN : v.val < N := by dsimp only [N]; omega
    simp [h1, hA, hN, x', aXZ, splitAssign]
  · by_cases h2 : v.val < nA + nB
    · have hA1 : ¬ (nA + PA + (v.val - nA) < nA + PA) := by omega
      have hAB : nA + PA + (v.val - nA) < (nA + PA) + (nB + PB) := by omega
      have hN : v.val < N := by dsimp only [N]; omega
      simp [PA, PB, h1, h2, hA1, hAB, hN, aXZ, splitAssign]
    · by_cases h3 : v.val < N
      · have hA1 : ¬ (nA + PA + nB + PB + (v.val - (nA + nB)) < nA + PA) := by omega
        have hAB : ¬ (nA + PA + nB + PB + (v.val - (nA + nB)) < (nA + PA) + (nB + PB)) := by omega
        dsimp only [N] at h3
        simp [PA, PB, N, h1, h2, h3, hA1, hAB, aXZ, splitAssign]
        exact congrArg z (Fin.ext (by simp only [Fin.val_mk]; omega))
      · by_cases h4 : v.val < N + PA
        · have hA : nA + (v.val - N) < nA + PA := by omega
          have hlt : ¬ (nA + (v.val - N) < nA) := by omega
          dsimp only [N] at h3 h4 hA hlt
          try dsimp only [N, PA] at h1 h2 h3 h4 hA hlt
          simp only [Equiv.coe_fn_mk, Fin.val_mk, N, PA, h1, h2, h3, h4, ↓reduceIte, hA, ↓reduceDIte, hlt, x']
          apply congrArg ηA
          apply Fin.ext
          try simp only [Fin.val_mk]
          omega
        · have hA1 : ¬ (nA + PA + nB + (v.val - (N + PA)) < nA + PA) := by omega
          have hAB : nA + PA + nB + (v.val - (N + PA)) < (nA + PA) + (nB + PB) := by
            have hv := Nat.lt_of_lt_of_eq v.isLt (congrArg (N + ·) hP)
            dsimp only [N] at hv
            omega
          dsimp only [N] at h3 h4
          simp [PA, PB, N, h1, h2, h3, h4, hA1, hAB]

private theorem fhl16SplitEquivS_splitAssignB {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (y : Assignment nB) (ηB : Assignment (fhl16TotalLits S.clausesB)) (z : Assignment nZ) :
    let PA := fhl16TotalLits S.clausesA
    let PB := fhl16TotalLits S.clausesB
    let N := nA + nB + nZ
    let y' : Assignment (nB + PB) := fun i =>
      if h : i.val < nB then y ⟨i.val, h⟩ else ηB ⟨i.val - nB, by have := i.isLt; omega⟩
    let aYZ : Assignment N := splitAssign (fun _ => false) y z
    ∀ v : Fin (N + fhl16TotalLits S.toCNF),
      splitAssign (fun _ => false) y' z (fhl16SplitEquivS S v) =
        if h : v.val < N then aYZ ⟨v.val, h⟩
        else if h2 : v.val < N + PA then false
        else ηB ⟨v.val - (N + PA), by
          have hv : v.val < N + (PA + PB) :=
            Nat.lt_of_lt_of_eq v.isLt (congrArg (N + ·) (fhl16TotalLits_append S.clausesA S.clausesB))
          omega⟩ := by
  intro PA PB N y' aYZ v
  have hP : fhl16TotalLits S.toCNF = PA + PB := by
    dsimp only [SplitCNF.toCNF, PA, PB]
    exact fhl16TotalLits_append _ _
  dsimp only [fhl16SplitEquivS, fhl16SplitEquiv, splitAssign]
  by_cases h1 : v.val < nA
  · have hA : v.val < nA + PA := by omega
    have hN : v.val < N := by dsimp only [N]; omega
    simp [PA, N, h1, hA, hN, aYZ, splitAssign]
  · by_cases h2 : v.val < nA + nB
    · have hA1 : ¬ (nA + PA + (v.val - nA) < nA + PA) := by omega
      have hAB : nA + PA + (v.val - nA) < (nA + PA) + (nB + PB) := by omega
      have hN : v.val < N := by dsimp only [N]; omega
      have hsub : nA + PA + (v.val - nA) - (nA + PA) = v.val - nA := by omega
      have hltB : v.val - nA < nB := by omega
      simp [PA, PB, N, h1, h2, hA1, hAB, hN, hsub, y', hltB, aYZ, splitAssign]
    · by_cases h3 : v.val < N
      · have hA1 : ¬ (nA + PA + nB + PB + (v.val - (nA + nB)) < nA + PA) := by omega
        have hAB : ¬ (nA + PA + nB + PB + (v.val - (nA + nB)) < (nA + PA) + (nB + PB)) := by omega
        dsimp only [N] at h3
        simp [PA, PB, N, h1, h2, h3, hA1, hAB, aYZ, splitAssign]
        exact congrArg z (Fin.ext (by try simp only [Fin.val_mk]; omega))
      · by_cases h4 : v.val < N + PA
        · have hA : nA + (v.val - N) < nA + PA := by omega
          dsimp only [N] at h3 h4
          simp [PA, N, h1, h2, h3, h4, hA]
        · have hA1 : ¬ (nA + PA + nB + (v.val - (N + PA)) < nA + PA) := by omega
          have hAB : nA + PA + nB + (v.val - (N + PA)) < (nA + PA) + (nB + PB) := by
            have hv := Nat.lt_of_lt_of_eq v.isLt (congrArg (N + ·) hP)
            dsimp only [N] at hv
            omega
          have hsub1 : nA + PA + nB + (v.val - (N + PA)) - (nA + PA) = nB + (v.val - (N + PA)) := by
            omega
          have hnotB : ¬ (nB + (v.val - (N + PA)) < nB) := by omega
          dsimp only [N] at h3 h4
          simp only [Equiv.coe_fn_mk, Fin.val_mk, PA, PB, N, h1, h2, h3, h4, ↓reduceIte, hA1, hAB,
            ↓reduceDIte, hsub1, y', hnotB]
          apply congrArg ηB
          apply Fin.ext
          try simp only [Fin.val_mk]
          omega

private theorem splitFHL16T_evalA {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    {x : Assignment nA} {z : Assignment nZ} (hx : S.evalA x z = true) :
    ∃ x' : Assignment (nA + fhl16TotalLits S.clausesA), (splitFHL16T S).evalA x' z := by
  let N := nA + nB + nZ
  let PA := fhl16TotalLits S.clausesA
  let P := fhl16TotalLits S.toCNF
  let hle := fhl16TotalLits_add_le S
  let aXZ : Assignment N := splitAssign x (fun _ => false) z
  have hcsA : S.clausesA.eval aXZ = true := hx
  let ηA : Assignment PA := fun j => selectForCNF aXZ S.clausesA 0 j.val
  let x' : Assignment (nA + PA) := fun i =>
    if h : i.val < nA then x ⟨i.val, h⟩ else ηA ⟨i.val - nA, by have := i.isLt; omega⟩
  refine ⟨x', ?_⟩
  have ha_mid : (fun v : Fin (N + P) =>
      splitAssign x' (fun _ => false) z (fhl16SplitEquivS S v)) =
      fun v : Fin (N + P) =>
        if h : v.val < N then aXZ ⟨v.val, h⟩
        else if h2 : v.val < N + PA then ηA ⟨v.val - N, by omega⟩
        else false :=
    funext (fhl16SplitEquivS_splitAssignA S x ηA z)
  intro l hl
  dsimp only [splitFHL16T] at hl
  obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
  rw [cpReindex_eval]
  change l₀.eval (fun v => splitAssign x' (fun _ => false) z (fhl16SplitEquivS S v)) = true
  rw [ha_mid]
  rcases List.mem_append.mp hl₀ with heq | hlit
  · have heval_sum : ∀ p ∈ fhl16ClauseSlots P S.clausesA 0 hle.1,
        (fhl16SumEq N P p.2).eval (fun v =>
          if h : v.val < N then aXZ ⟨v.val, h⟩
          else if h2 : v.val < N + PA then ηA ⟨v.val - N, by omega⟩
          else false) = true ∧
        (cpNegate (fhl16SumEq N P p.2)).eval (fun v =>
          if h : v.val < N then aXZ ⟨v.val, h⟩
          else if h2 : v.val < N + PA then ηA ⟨v.val - N, by omega⟩
          else false) = true := by
      intro p hp
      have hsp := fhl16ClauseSlots_spec P S.clausesA 0 hle.1 p hp
      have hsum := selectForCNF_sum_one aXZ P S.clausesA 0 hle.1 hcsA p hp
      have hlhs : (fhl16SumEq N P p.2).lhs (fun v =>
          if h : v.val < N then aXZ ⟨v.val, h⟩
          else if h2 : v.val < N + PA then ηA ⟨v.val - N, by omega⟩
          else false) = 1 := by
        have hcongr : (fhl16SumEq N P p.2).lhs (fun v =>
            if h : v.val < N then aXZ ⟨v.val, h⟩
            else if h2 : v.val < N + PA then ηA ⟨v.val - N, by omega⟩
            else false) =
            intSum p.2 (fun j => if selectForCNF aXZ S.clausesA 0 j.val then 1 else 0) := by
          rw [fhl16SumEq_lhs_eq hsp.2.1]
          refine intSum_congr fun j hj => ?_
          obtain ⟨k, hk_p2, rfl⟩ := List.getElem_of_mem hj
          have hk_p1 : k < p.1.length := by rw [← hsp.2.2.1]; exact hk_p2
          have hhi := (hsp.2.2.2 k hk_p1 hk_p2).2.1
          have hltN : ¬ (N + (p.2[k]'hk_p2).val < N) := by omega
          have hPA : N + (p.2[k]'hk_p2).val < N + PA := by dsimp only [PA]; omega
          have hsubN : N + (p.2[k]'hk_p2).val - N = (p.2[k]'hk_p2).val := Nat.add_sub_cancel_left _ _
          simp only [hltN, ↓reduceDIte, hPA, ηA, hsubN]
        rw [hcongr, hsum]
      rw [CPLineq.eval_eq_true_iff, CPLineq.eval_eq_true_iff]
      dsimp only [cpNegate, CPLineq.lhs]
      have hneg_lhs : intSum (List.finRange (N + P)) (fun v =>
          if (if h : v.val < N then aXZ ⟨v.val, h⟩
              else if h2 : v.val < N + PA then ηA ⟨v.val - N, by omega⟩
              else false) then
            -(fhl16SumEq N P p.2).coeffs v
          else 0) = -(fhl16SumEq N P p.2).lhs (fun v =>
            if h : v.val < N then aXZ ⟨v.val, h⟩
            else if h2 : v.val < N + PA then ηA ⟨v.val - N, by omega⟩
            else false) := by
        dsimp only [CPLineq.lhs]
        have hcongr_neg : intSum (List.finRange (N + P)) (fun v =>
            if (if h : v.val < N then aXZ ⟨v.val, h⟩
                else if h2 : v.val < N + PA then ηA ⟨v.val - N, by omega⟩
                else false) then
              -(fhl16SumEq N P p.2).coeffs v
            else 0) = intSum (List.finRange (N + P)) (fun v =>
              -(if (if h : v.val < N then aXZ ⟨v.val, h⟩
                    else if h2 : v.val < N + PA then ηA ⟨v.val - N, by omega⟩
                    else false) then
                  (fhl16SumEq N P p.2).coeffs v
                else 0)) :=
          intSum_congr fun v _ => by split_ifs <;> omega
        rw [hcongr_neg, intSum_neg]
      rw [hneg_lhs]
      dsimp only [fhl16SumEq, CPLineq.lhs] at hlhs ⊢
      exact ⟨by omega, by omega⟩
    rcases List.mem_append.mp heq with hp1 | hp2
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp1
      exact (heval_sum p hp).1
    · obtain ⟨m, hm_mem, rfl⟩ := List.mem_map.mp hp2
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm_mem
      exact (heval_sum p hp).2
  · obtain ⟨jA, _, rfl⟩ := List.mem_map.mp hlit
    let j : Fin P := ⟨jA.val, by
      have := jA.isLt; have := hle.2; dsimp only [PA, P] at *; omega⟩
    rw [CPLineq.eval_eq_true_iff]
    have hdiff := fhl16LitU_lhs S.toCNF j (fun v =>
      if h : v.val < N then aXZ ⟨v.val, h⟩
      else if h2 : v.val < N + PA then ηA ⟨v.val - N, by omega⟩
      else false)
    have hbase : (fun i : Fin N =>
        if h : i.val < N then aXZ ⟨i.val, h⟩
        else if h2 : i.val < N + PA then ηA ⟨i.val - N, by omega⟩
        else false) = aXZ := funext fun i => by simp [i.isLt]
    have hltN : ¬ (N + j.val < N) := by omega
    have hltPA : N + j.val < N + PA := by have := jA.isLt; dsimp only [j]; omega
    have hη_eq : ηA ⟨N + j.val - N, by omega⟩ = selectForCNF aXZ S.clausesA 0 jA.val := by
      change selectForCNF aXZ S.clausesA 0 (N + j.val - N) = selectForCNF aXZ S.clausesA 0 jA.val
      congr 1; dsimp only [j]; omega
    change ((fhl16LitU S.toCNF j).lhs _ - (fhl16LitU S.toCNF j).rhs) =
      (if (fhl16LitAt S.toCNF j).eval (fun i : Fin N =>
        if h : i.val < N then aXZ ⟨i.val, h⟩
        else if h2 : i.val < N + PA then ηA ⟨i.val - N, by omega⟩
        else false) = true then 1 else 0) -
      (if (if h : N + j.val < N then aXZ ⟨N + j.val, h⟩
           else if h2 : N + j.val < N + PA then ηA ⟨N + j.val - N, by omega⟩
           else false) = true then 1 else 0) at hdiff
    rw [hbase] at hdiff
    simp only [hltN, ↓reduceDIte, hltPA, hη_eq] at hdiff
    change (fhl16LitU S.toCNF j).rhs ≤ (fhl16LitU S.toCNF j).lhs (fun v =>
      if h : v.val < N then aXZ ⟨v.val, h⟩
      else if h2 : v.val < N + PA then ηA ⟨v.val - N, by omega⟩
      else false)
    have hlt_eq : fhl16LitAt S.toCNF j =
        (fhl16Lits S.clausesA).get ⟨jA.val, by rw [fhl16Lits_length]; exact jA.isLt⟩ := by
      dsimp only [fhl16LitAt, SplitCNF.toCNF, j]
      simp only [fhl16Lits_append, List.get_eq_getElem,
        List.getElem_append_left (by rw [fhl16Lits_length]; exact jA.isLt)]
    by_cases hsel : selectForCNF aXZ S.clausesA 0 jA.val = true
    · have ht := selectForCNF_eval_true aXZ S.clausesA 0 jA.val (Nat.zero_le _)
        (by simp [jA.isLt]) hsel
      simp only [Nat.sub_zero] at ht
      rw [← hlt_eq] at ht
      rw [ht, hsel] at hdiff
      simp only [↓reduceIte] at hdiff
      omega
    · have hsf : selectForCNF aXZ S.clausesA 0 jA.val = false := Bool.eq_false_iff.mpr hsel
      rw [hsf] at hdiff
      by_cases hlt : (fhl16LitAt S.toCNF j).eval aXZ = true <;>
        (simp [hlt] at hdiff; omega)

private theorem splitFHL16T_evalB {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    {y : Assignment nB} {z : Assignment nZ} (hy : S.evalB y z = true) :
    ∃ y' : Assignment (nB + fhl16TotalLits S.clausesB), (splitFHL16T S).evalB y' z := by
  let N := nA + nB + nZ
  let PA := fhl16TotalLits S.clausesA
  let PB := fhl16TotalLits S.clausesB
  let P := fhl16TotalLits S.toCNF
  let hle := fhl16TotalLits_add_le S
  have hP : P = PA + PB := by
    dsimp only [P, SplitCNF.toCNF, PA, PB]
    exact fhl16TotalLits_append _ _
  have hv_bnd : ∀ u : Fin (N + P), u.val < N + (PA + PB) :=
    fun u => Nat.lt_of_lt_of_eq u.isLt (congrArg (N + ·) hP)
  let aYZ : Assignment N := splitAssign (fun _ => false) y z
  have hcsB : S.clausesB.eval aYZ = true := hy
  let ηB : Assignment PB := fun j => selectForCNF aYZ S.clausesB PA (PA + j.val)
  let y' : Assignment (nB + PB) := fun i =>
    if h : i.val < nB then y ⟨i.val, h⟩ else ηB ⟨i.val - nB, by have := i.isLt; omega⟩
  refine ⟨y', ?_⟩
  have ha_mid : (fun v : Fin (N + P) =>
      splitAssign (fun _ => false) y' z (fhl16SplitEquivS S v)) =
      fun v : Fin (N + P) =>
        if h : v.val < N then aYZ ⟨v.val, h⟩
        else if h2 : v.val < N + PA then false
        else ηB ⟨v.val - (N + PA), by have := hv_bnd v; omega⟩ :=
    funext (fhl16SplitEquivS_splitAssignB S y ηB z)
  intro l hl
  dsimp only [splitFHL16T] at hl
  obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
  rw [cpReindex_eval]
  change l₀.eval (fun v => splitAssign (fun _ => false) y' z (fhl16SplitEquivS S v)) = true
  rw [ha_mid]
  rcases List.mem_append.mp hl₀ with heq | hlit
  · have heval_sum : ∀ p ∈ fhl16ClauseSlots P S.clausesB PA hle.2,
        (fhl16SumEq N P p.2).eval (fun v =>
          if h : v.val < N then aYZ ⟨v.val, h⟩
          else if h2 : v.val < N + PA then false
          else ηB ⟨v.val - (N + PA), by have := hv_bnd v; omega⟩) = true ∧
        (cpNegate (fhl16SumEq N P p.2)).eval (fun v =>
          if h : v.val < N then aYZ ⟨v.val, h⟩
          else if h2 : v.val < N + PA then false
          else ηB ⟨v.val - (N + PA), by have := hv_bnd v; omega⟩) = true := by
      intro p hp
      have hsp := fhl16ClauseSlots_spec P S.clausesB PA hle.2 p hp
      have hsum := selectForCNF_sum_one aYZ P S.clausesB PA hle.2 hcsB p hp
      have hlhs : (fhl16SumEq N P p.2).lhs (fun v =>
          if h : v.val < N then aYZ ⟨v.val, h⟩
          else if h2 : v.val < N + PA then false
          else ηB ⟨v.val - (N + PA), by have := hv_bnd v; omega⟩) = 1 := by
        have hcongr : (fhl16SumEq N P p.2).lhs (fun v =>
            if h : v.val < N then aYZ ⟨v.val, h⟩
            else if h2 : v.val < N + PA then false
            else ηB ⟨v.val - (N + PA), by have := hv_bnd v; omega⟩) =
            intSum p.2 (fun j => if selectForCNF aYZ S.clausesB PA j.val then 1 else 0) := by
          rw [fhl16SumEq_lhs_eq hsp.2.1]
          refine intSum_congr fun j hj => ?_
          obtain ⟨k, hk_p2, rfl⟩ := List.getElem_of_mem hj
          have hk_p1 : k < p.1.length := by rw [← hsp.2.2.1]; exact hk_p2
          have hlo := (hsp.2.2.2 k hk_p1 hk_p2).1
          have hltN : ¬ (N + (p.2[k]'hk_p2).val < N) := by omega
          have hPA : ¬ (N + (p.2[k]'hk_p2).val < N + PA) := by dsimp only [PA]; omega
          have hidx_eq : PA + (N + (p.2[k]'hk_p2).val - (N + PA)) = (p.2[k]'hk_p2).val := by omega
          simp only [hltN, ↓reduceDIte, hPA, ηB, hidx_eq]
        rw [hcongr, hsum]
      rw [CPLineq.eval_eq_true_iff, CPLineq.eval_eq_true_iff]
      dsimp only [cpNegate, CPLineq.lhs]
      have hneg_lhs : intSum (List.finRange (N + P)) (fun v =>
          if (if h : v.val < N then aYZ ⟨v.val, h⟩
              else if h2 : v.val < N + PA then false
              else ηB ⟨v.val - (N + PA), by have := hv_bnd v; omega⟩) then
            -(fhl16SumEq N P p.2).coeffs v
          else 0) = -(fhl16SumEq N P p.2).lhs (fun v =>
            if h : v.val < N then aYZ ⟨v.val, h⟩
            else if h2 : v.val < N + PA then false
            else ηB ⟨v.val - (N + PA), by have := hv_bnd v; omega⟩) := by
        dsimp only [CPLineq.lhs]
        have hcongr_neg : intSum (List.finRange (N + P)) (fun v =>
            if (if h : v.val < N then aYZ ⟨v.val, h⟩
                else if h2 : v.val < N + PA then false
                else ηB ⟨v.val - (N + PA), by have := hv_bnd v; omega⟩) then
              -(fhl16SumEq N P p.2).coeffs v
            else 0) = intSum (List.finRange (N + P)) (fun v =>
              -(if (if h : v.val < N then aYZ ⟨v.val, h⟩
                    else if h2 : v.val < N + PA then false
                    else ηB ⟨v.val - (N + PA), by have := hv_bnd v; omega⟩) then
                  (fhl16SumEq N P p.2).coeffs v
                else 0)) :=
          intSum_congr fun v _ => by split_ifs <;> omega
        rw [hcongr_neg, intSum_neg]
      rw [hneg_lhs]
      dsimp only [fhl16SumEq, CPLineq.lhs] at hlhs ⊢
      exact ⟨by omega, by omega⟩
    rcases List.mem_append.mp heq with hp1 | hp2
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp1
      exact (heval_sum p hp).1
    · obtain ⟨m, hm_mem, rfl⟩ := List.mem_map.mp hp2
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm_mem
      exact (heval_sum p hp).2
  · obtain ⟨jB, _, rfl⟩ := List.mem_map.mp hlit
    let j : Fin P := ⟨PA + jB.val, by
      have := jB.isLt; have := hle.2; dsimp only [PA, PB, P] at *; omega⟩
    rw [CPLineq.eval_eq_true_iff]
    have hdiff := fhl16LitU_lhs S.toCNF j (fun v =>
      if h : v.val < N then aYZ ⟨v.val, h⟩
      else if h2 : v.val < N + PA then false
      else ηB ⟨v.val - (N + PA), by have := hv_bnd v; omega⟩)
    have hbase : (fun i : Fin N =>
        if h : i.val < N then aYZ ⟨i.val, h⟩
        else if h2 : i.val < N + PA then false
        else ηB ⟨i.val - (N + PA), by have := i.isLt; dsimp only [N] at *; omega⟩) =
        aYZ :=
      funext fun i => by simp [i.isLt]
    have hltN : ¬ (N + j.val < N) := by omega
    have hltPA : ¬ (N + j.val < N + PA) := by dsimp only [j]; omega
    have hη_eq : ηB ⟨N + j.val - (N + PA), by
        have := Nat.lt_of_lt_of_eq j.isLt hP; omega⟩ =
        selectForCNF aYZ S.clausesB PA (PA + jB.val) := by
      change selectForCNF aYZ S.clausesB PA (PA + (N + j.val - (N + PA))) =
        selectForCNF aYZ S.clausesB PA (PA + jB.val)
      congr 1; dsimp only [j]; omega
    change ((fhl16LitU S.toCNF j).lhs _ - (fhl16LitU S.toCNF j).rhs) =
      (if (fhl16LitAt S.toCNF j).eval (fun i : Fin N =>
        if h : i.val < N then aYZ ⟨i.val, h⟩
        else if h2 : i.val < N + PA then false
        else ηB ⟨i.val - (N + PA), by have := i.isLt; dsimp only [N] at *; omega⟩) = true then 1 else 0) -
      (if (if h : N + j.val < N then aYZ ⟨N + j.val, h⟩
           else if h2 : N + j.val < N + PA then false
           else ηB ⟨N + j.val - (N + PA), by
             have := Nat.lt_of_lt_of_eq j.isLt hP; omega⟩) = true then 1 else 0) at hdiff
    rw [hbase] at hdiff
    simp only [hltN, ↓reduceDIte, hltPA, hη_eq] at hdiff
    have hlt_eq : fhl16LitAt S.toCNF j =
        (fhl16Lits S.clausesB).get ⟨jB.val, by rw [fhl16Lits_length]; exact jB.isLt⟩ := by
      dsimp only [fhl16LitAt, SplitCNF.toCNF, j]
      have hlenA : (fhl16Lits S.clausesA).length = PA := fhl16Lits_length S.clausesA
      have hge : (fhl16Lits S.clausesA).length ≤ PA + jB.val := by rw [hlenA]; omega
      have hlt_app : PA + jB.val < (fhl16Lits S.clausesA ++ fhl16Lits S.clausesB).length := by
        rw [List.length_append, hlenA, fhl16Lits_length]; have := jB.isLt; omega
      have hlt_sub : PA + jB.val - (fhl16Lits S.clausesA).length < (fhl16Lits S.clausesB).length := by
        rw [hlenA, fhl16Lits_length]; have := jB.isLt; omega
      exact (list_get_congr_list (fhl16Lits_append S.clausesA S.clausesB) _ hlt_app).trans
        ((list_get_append_right (fhl16Lits S.clausesA) (fhl16Lits S.clausesB) hge hlt_app hlt_sub).trans
          (congrArg (fhl16Lits S.clausesB).get (Fin.ext (by simp only [Fin.val_mk]; rw [hlenA]; omega))))
    change (fhl16LitU S.toCNF j).rhs ≤ (fhl16LitU S.toCNF j).lhs (fun v =>
      if h : v.val < N then aYZ ⟨v.val, h⟩
      else if h2 : v.val < N + PA then false
      else ηB ⟨v.val - (N + PA), by have := hv_bnd v; omega⟩)
    by_cases hsel : selectForCNF aYZ S.clausesB PA (PA + jB.val) = true
    · have ht := selectForCNF_eval_true aYZ S.clausesB PA (PA + jB.val)
        (Nat.le_add_right _ _) (by have := jB.isLt; omega) hsel
      have hsubB : PA + jB.val - PA = jB.val := by omega
      simp only [hsubB] at ht
      rw [← hlt_eq] at ht
      rw [ht, hsel] at hdiff
      simp only [↓reduceIte] at hdiff
      omega
    · have hsf : selectForCNF aYZ S.clausesB PA (PA + jB.val) = false := Bool.eq_false_iff.mpr hsel
      rw [hsf] at hdiff
      by_cases hlt : (fhl16LitAt S.toCNF j).eval aYZ = true <;>
        (simp [hlt] at hdiff; omega)

private theorem fhl16T_mem_splitFHL16T {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) :
    ∀ l ∈ (fhl16T S.toCNF).map (cpReindex (fhl16SplitEquivS S)),
      l ∈ (splitFHL16T S).toList := by
  intro l hl
  obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
  let PA := fhl16TotalLits S.clausesA
  let PB := fhl16TotalLits S.clausesB
  let P := fhl16TotalLits S.toCNF
  let hle := fhl16TotalLits_add_le S
  have hP : P = PA + PB := by
    dsimp only [P, SplitCNF.toCNF, PA, PB]
    exact fhl16TotalLits_append _ _
  dsimp only [SplitCPLineqs.toList, splitFHL16T]
  dsimp only [fhl16T, prop8TargetSystem, eqsToIneqs, fhl16ClauseSumEqs, fhl16Slots] at hl₀
  have hslots : fhl16ClauseSlots P S.toCNF 0 (Nat.zero_add _).le =
      fhl16ClauseSlots P S.clausesA 0 hle.1 ++
      fhl16ClauseSlots P S.clausesB PA hle.2 := by
    have hle' : 0 + fhl16TotalLits (S.clausesA ++ S.clausesB) ≤ P := by
      change 0 + fhl16TotalLits S.toCNF ≤ P
      exact (Nat.zero_add _).le
    have h := fhl16ClauseSlots_append P S.clausesA S.clausesB 0 hle'
    have h0 : 0 + fhl16TotalLits S.clausesA = PA := Nat.zero_add _
    have hsl_eq : fhl16ClauseSlots P S.toCNF 0 (Nat.zero_add _).le =
        fhl16ClauseSlots P (S.clausesA ++ S.clausesB) 0 hle' :=
      fhl16ClauseSlots_pi P _ 0 _ _
    have hsl_a : fhl16ClauseSlots P S.clausesA 0 (by omega) =
        fhl16ClauseSlots P S.clausesA 0 hle.1 :=
      fhl16ClauseSlots_pi P S.clausesA 0 _ _
    have hsl_b : fhl16ClauseSlots P S.clausesB (0 + fhl16TotalLits S.clausesA) (by omega) =
        fhl16ClauseSlots P S.clausesB PA hle.2 :=
      fhl16ClauseSlots_congr_off P S.clausesB h0 _ _
    rw [hsl_eq, h, hsl_a, hsl_b]
  rcases List.mem_append.mp hl₀ with heq | hlit
  · rcases List.mem_append.mp heq with hp1 | hp2
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp1
      rw [hslots] at hp
      rcases List.mem_append.mp hp with hpA | hpB
      · exact List.mem_append_left _ (List.mem_map_of_mem
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, hpA, rfl⟩))))
      · exact List.mem_append_right _ (List.mem_map_of_mem
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, hpB, rfl⟩))))
    · obtain ⟨m, hm_mem, rfl⟩ := List.mem_map.mp hp2
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm_mem
      rw [hslots] at hp
      rcases List.mem_append.mp hp with hpA | hpB
      · exact List.mem_append_left _ (List.mem_map_of_mem
          (List.mem_append_left _ (List.mem_append_right _
            (List.mem_map_of_mem (List.mem_map.mpr ⟨p, hpA, rfl⟩)))))
      · exact List.mem_append_right _ (List.mem_map_of_mem
          (List.mem_append_left _ (List.mem_append_right _
            (List.mem_map_of_mem (List.mem_map.mpr ⟨p, hpB, rfl⟩)))))
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hlit
    by_cases hj : j.val < PA
    · exact List.mem_append_left _ (List.mem_map_of_mem
        (List.mem_append_right _ (List.mem_map.mpr
          ⟨⟨j.val, hj⟩, List.mem_finRange _, rfl⟩)))
    · have hj_lt : j.val < PA + PB := Nat.lt_of_lt_of_eq j.isLt hP
      have hjB : j.val - PA < PB := by dsimp only [PA, PB] at *; omega
      have hj_eq : (⟨PA + (j.val - PA), by
          have := hle.2; have := hj_lt; dsimp only [PA, PB, P] at *; omega⟩ : Fin P) = j :=
        Fin.ext (by simp only [Fin.val_mk]; omega)
      refine List.mem_append_right _ (List.mem_map_of_mem
        (List.mem_append_right _ (List.mem_map.mpr
          ⟨⟨j.val - PA, hjB⟩, List.mem_finRange _, ?_⟩)))
      dsimp only [PA] at hj_eq ⊢
      simp [hj_eq]

/-- **Filmus–Hrubeš–Lauria (2016) Lemma 9c (Exponential Lower Bound on `T(Clique_n ∧ Color_n)`):**
For `t ≥ 2`, `n ≥ 2048 * t ^ 8`, `k = t ^ 2 + 1`, and `A = (cliqueColoringSplitCNF n k).toCNF`,
every semantic (and hence every syntactic) Cutting Planes refutation `π` of `fhl16T A`
satisfies `2 ^ t ≤ π.size + 1`. -/
theorem fhl16_lemma9_T_cliqueColoring_lb {t n : Nat} (ht : 2 ≤ t) (hn : 2048 * t ^ 8 ≤ n)
    (π : SemCPLineqProof (fhl16T (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF)) :
    2 ^ t ≤ π.size + 1 := by
  let k := t ^ 2 + 1
  let S := cliqueColoringSplitCNF n k
  have hzpos := cliqueColoringSplitCNF_zPosOnlyInA n k
  let L := splitFHL16T S
  let e := fhl16SplitEquivS S
  let πr := semCPLineqProof_weaken (fhl16T_mem_splitFHL16T S) (semCP_reindex e π)
  have hπr_size : πr.size = π.size := by
    dsimp only [πr]
    rw [semCPLineqProof_weaken_size, semCP_reindex_size]
  obtain ⟨_, hI_size, hI_sep⟩ :=
    semCP_extracts_monotone_real_interpolant_ineqs L (splitFHL16T_zNonneg S hzpos) πr
  have hmax_z := splitFHL16T_maxZNonzero_le_one S
  have hmax1 : max 1 (maxZNonzero (nA := k * n + fhl16TotalLits S.clausesA)
      (nB := n * (k - 1) + fhl16TotalLits S.clausesB) (nZ := n * n) L.ineqsA) = 1 :=
    Nat.max_eq_left hmax_z
  rw [hmax1, Nat.one_mul, hπr_size] at hI_size
  have hsep_cc : SeparatesMRCCliqueColoring n k (extractSemCPRealInterpolant L πr) := by
    refine ⟨fun K hK => ?_, fun col => ?_⟩
    · obtain ⟨x, hx⟩ := cliqueColoringSplitCNF_evalA_of_clique hK
      exact hI_sep.1 (cliqueAssign K) (splitFHL16T_evalA S hx)
    · obtain ⟨y, hy⟩ := cliqueColoringSplitCNF_evalB_of_coloring col
      exact hI_sep.2 (coloringAssign col) (splitFHL16T_evalB S hy)
  have hstrict := strictlySeparatesMRCCliqueColoring_of_separates hsep_cc
  have hlb := monotone_real_circuit_clique_coloring_exp_lb ht hn hstrict
  exact Nat.le_trans hlb hI_size

/-! ## Section 2: Polynomial Size Bounds, Theorem 12, and Strict `p`-Separation -/

private theorem cnfSize_eq_totalLits_add_length {N : Nat} :
    ∀ A : CNF N, cnfSize A = fhl16TotalLits A + A.length
  | [] => rfl
  | c :: cs => by
      simp only [cnfSize, fhl16TotalLits, List.map_cons, List.sum_cons, List.length_cons,
        cnfSize_eq_totalLits_add_length cs]
      omega

private theorem totalLits_le_of_all_len {N : Nat} :
    ∀ (cs : CNF N) (B : Nat), (∀ c ∈ cs, c.length ≤ B) → fhl16TotalLits cs ≤ cs.length * B
  | [], _, _ => by simp [fhl16TotalLits]
  | c :: cs, B, hall => by
      have hc : c.length ≤ B := hall c List.mem_cons_self
      have hih := totalLits_le_of_all_len cs B (fun d hd => hall d (List.mem_cons_of_mem _ hd))
      dsimp only [fhl16TotalLits] at hih ⊢
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      nlinarith

private theorem flatMap_length_le {α β : Type} :
    ∀ (xs : List α) (f : α → List β) (B : Nat),
      (∀ x ∈ xs, (f x).length ≤ B) → (xs.flatMap f).length ≤ xs.length * B
  | [], _, _, _ => by simp
  | x :: xs, f, B, hall => by
      have hx := hall x List.mem_cons_self
      have hih := flatMap_length_le xs f B (fun y hy => hall y (List.mem_cons_of_mem _ hy))
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      nlinarith

private theorem cliqueColoringSplitCNF_sizes {t n : Nat} (ht : 2 ≤ t) (hn : 2048 * t ^ 8 ≤ n) :
    let k := t ^ 2 + 1
    let A := (cliqueColoringSplitCNF n k).toCNF
    A.length ≤ 6 * n ^ 4 ∧ fhl16TotalLits A ≤ 20 * n ^ 4 ∧ (k * n + n * (k - 1) + n * n) ≤ 3 * n ^ 2 := by
  intro k A
  have hk_le_n : k ≤ n := by
    have hpow : t ^ 2 ≤ t ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have ht2 : 4 ≤ t ^ 2 := by rw [Nat.pow_two]; nlinarith
    dsimp only [k]; omega
  have hn_pos : 1 ≤ n := Nat.le_trans (by omega) hk_le_n
  have h1 : (ccClausesA1 n k).length = k := by simp [ccClausesA1]
  have h1_lits : fhl16TotalLits (ccClausesA1 n k) ≤ k * n := by
    refine Nat.le_trans (totalLits_le_of_all_len _ n fun c hc => ?_) (by rw [h1])
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
    simp
  have h2 : (ccClausesA2 n k).length ≤ k * k * n := by
    dsimp only [ccClausesA2]
    refine Nat.le_trans (flatMap_length_le _ _ (k * n) fun a _ => ?_) (by simp [Nat.mul_assoc])
    refine Nat.le_trans (flatMap_length_le _ _ n fun b _ => ?_) (by simp)
    split_ifs <;> simp
  have h2_lits : fhl16TotalLits (ccClausesA2 n k) ≤ k * k * n * 2 := by
    refine Nat.le_trans (totalLits_le_of_all_len _ 2 fun c hc => ?_) (Nat.mul_le_mul_right 2 h2)
    dsimp only [ccClausesA2] at hc
    rw [List.mem_flatMap] at hc
    obtain ⟨a, _, ha⟩ := hc
    rw [List.mem_flatMap] at ha
    obtain ⟨b, _, hb⟩ := ha
    split_ifs at hb
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb; simp
    · cases hb
  have h3 : (ccClausesA3 n k).length ≤ k * k * n * n := by
    dsimp only [ccClausesA3]
    refine Nat.le_trans (flatMap_length_le _ _ (k * n * n) fun a _ => ?_)
      (by simp [Nat.mul_assoc])
    refine Nat.le_trans (flatMap_length_le _ _ (n * n) fun b _ => ?_) (by simp [Nat.mul_assoc])
    split_ifs
    · refine Nat.le_trans (flatMap_length_le _ _ n fun u _ => ?_) (by simp)
      refine Nat.le_trans (flatMap_length_le _ _ 1 fun v _ => ?_) (by simp)
      split_ifs <;> simp
    · simp
  have h3_lits : fhl16TotalLits (ccClausesA3 n k) ≤ k * k * n * n * 3 := by
    refine Nat.le_trans (totalLits_le_of_all_len _ 3 fun c hc => ?_) (Nat.mul_le_mul_right 3 h3)
    dsimp only [ccClausesA3] at hc
    rw [List.mem_flatMap] at hc
    obtain ⟨a, _, ha⟩ := hc
    rw [List.mem_flatMap] at ha
    obtain ⟨b, _, hb⟩ := ha
    split_ifs at hb
    · rw [List.mem_flatMap] at hb
      obtain ⟨u, _, hu⟩ := hb
      rw [List.mem_flatMap] at hu
      obtain ⟨v, _, hv⟩ := hu
      split_ifs at hv
      · obtain rfl := List.mem_singleton.mp hv; simp
      · cases hv
    · cases hb
  have hb1 : (ccClausesB1 n k).length = n := by simp [ccClausesB1]
  have hb1_lits : fhl16TotalLits (ccClausesB1 n k) ≤ n * k := by
    refine Nat.le_trans (totalLits_le_of_all_len _ k fun c hc => ?_) (by rw [hb1])
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
    simp [Nat.sub_le]
  have hb2 : (ccClausesB2 n k).length ≤ n * n * k := by
    dsimp only [ccClausesB2]
    refine Nat.le_trans (flatMap_length_le _ _ (n * k) fun u _ => ?_) (by simp [Nat.mul_assoc])
    refine Nat.le_trans (flatMap_length_le _ _ k fun v _ => ?_) (by simp)
    split_ifs <;> simp [Nat.sub_le]
  have hb2_lits : fhl16TotalLits (ccClausesB2 n k) ≤ n * n * k * 3 := by
    refine Nat.le_trans (totalLits_le_of_all_len _ 3 fun c hc => ?_) (Nat.mul_le_mul_right 3 hb2)
    dsimp only [ccClausesB2] at hc
    rw [List.mem_flatMap] at hc
    obtain ⟨u, _, hu⟩ := hc
    rw [List.mem_flatMap] at hu
    obtain ⟨v, _, hv⟩ := hu
    split_ifs at hv
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; simp
    · cases hv
  have hkn_le : k ≤ n := hk_le_n
  have hn_le_n4 : n ≤ n ^ 4 := Nat.le_self_pow (by omega) n
  have h1n : k ≤ n ^ 4 := Nat.le_trans hkn_le hn_le_n4
  have hkn2 : k * n ≤ n ^ 4 := by
    have : n * n ≤ n ^ 4 := by
      have : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn_pos (by omega)
      simpa [Nat.pow_two] using this
    exact Nat.le_trans (Nat.mul_le_mul_right n hkn_le) this
  have hnk2 : n * k ≤ n ^ 4 := by rw [Nat.mul_comm]; exact hkn2
  have hkkn : k * k * n ≤ n ^ 4 := by
    have : n * n * n ≤ n ^ 4 := by
      have : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn_pos (by omega)
      nlinarith
    have hmul : k * k ≤ n * n := Nat.mul_le_mul hkn_le hkn_le
    exact Nat.le_trans (Nat.mul_le_mul_right n hmul) this
  have hkknn : k * k * n * n ≤ n ^ 4 := by
    have hmul : k * k ≤ n * n := Nat.mul_le_mul hkn_le hkn_le
    have : n * n * n * n = n ^ 4 := by ring_nf
    calc
      k * k * n * n ≤ n * n * n * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_right n hmul)
      _ = n ^ 4 := this
  have hnnk : n * n * k ≤ n ^ 4 := by
    have : n * n * n ≤ n ^ 4 := by
      have : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn_pos (by omega)
      nlinarith
    exact Nat.le_trans (Nat.mul_le_mul_left (n * n) hkn_le) this
  have hAlen : A.length ≤ 6 * n ^ 4 := by
    dsimp only [A, SplitCNF.toCNF, cliqueColoringSplitCNF]
    simp only [List.length_append]
    omega
  have hAlits : fhl16TotalLits A ≤ 20 * n ^ 4 := by
    dsimp only [A, SplitCNF.toCNF, cliqueColoringSplitCNF]
    simp only [fhl16TotalLits_append]
    omega
  have hN : k * n + n * (k - 1) + n * n ≤ 3 * n ^ 2 := by
    have h1' : k * n ≤ n ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right n hkn_le
    have h2' : n * (k - 1) ≤ n ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_left n (by omega)
    have h3' : n * n = n ^ 2 := (Nat.pow_two n).symm
    omega
  exact ⟨hAlen, hAlits, hN⟩

private theorem pairNegClauses_length_le {n : Nat} :
    ∀ vs : List (Fin n), (pairNegClauses vs).length ≤ vs.length * vs.length
  | [] => by simp [pairNegClauses]
  | _ :: vs => by
      have ih := pairNegClauses_length_le vs
      simp only [pairNegClauses, List.length_append, List.length_map, List.length_cons]
      nlinarith

private theorem pairNegClauses_totalLits_le {n : Nat} :
    ∀ vs : List (Fin n), fhl16TotalLits (pairNegClauses vs) ≤ 2 * (vs.length * vs.length)
  | [] => by simp [pairNegClauses, fhl16TotalLits]
  | _ :: vs => by
      have ih := pairNegClauses_totalLits_le vs
      have hlen : ∀ (w : Fin n) (ws : List (Fin n)),
          fhl16TotalLits (ws.map fun u => [⟨w, false⟩, ⟨u, false⟩]) = 2 * ws.length := by
        intro w ws
        induction ws with
        | nil => rfl
        | cons u us ihu =>
            simp only [List.map_cons, List.length_cons]
            dsimp only [fhl16TotalLits] at ihu ⊢
            simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil] at ihu ⊢
            omega
      simp only [pairNegClauses, fhl16TotalLits_append, List.length_cons, hlen]
      nlinarith

private theorem fhl16F_cnfSize_le {N : Nat} (A : CNF N) :
    let P := fhl16TotalLits A
    cnfSize (fhl16F A) ≤ (A.length + P + 1) * (4 * P * P + 18) := by
  intro P
  rw [cnfSize_eq_totalLits_add_length]
  have hslots_len : (fhl16Slots A).length = A.length := by
    have h : ∀ (cs : CNF N) (off : Nat) (h : off + fhl16TotalLits cs ≤ P),
        (fhl16ClauseSlots P cs off h).length = cs.length := by
      intro cs
      induction cs with
      | nil => intro _ _; rfl
      | cons _ _ ih =>
          intro _ _; dsimp only [fhl16ClauseSlots]
          rw [List.length_cons, List.length_cons, ih]
    exact h A 0 (Nat.zero_add _).le
  have hp_len : (fhl16F_pos A).length = A.length := by
    dsimp only [fhl16F_pos]; rw [List.length_map, hslots_len]
  have hcl : ∀ (cs : CNF N) (d : Clause N), d ∈ cs → d.length ≤ fhl16TotalLits cs := by
    intro cs
    induction cs with
    | nil => intro _ hd; cases hd
    | cons x xs ih =>
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hrest
        · simp only [fhl16TotalLits, List.map_cons, List.sum_cons]; omega
        · have := ih d hrest
          simp only [fhl16TotalLits, List.map_cons, List.sum_cons] at this ⊢; omega
  have hp_lits : fhl16TotalLits (fhl16F_pos A) ≤ A.length * P := by
    refine Nat.le_trans (totalLits_le_of_all_len (fhl16F_pos A) P fun c hc => ?_) (by rw [hp_len])
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    have hsp := fhl16ClauseSlots_spec P A 0 (Nat.zero_add _).le p hp
    rw [List.length_map, hsp.2.2.1]
    exact hcl A p.1 hsp.1
  have hpair_len : (fhl16F_pairs A).length ≤ A.length * (P * P) := by
    dsimp only [fhl16F_pairs]
    refine Nat.le_trans (flatMap_length_le _ _ (P * P) fun p hp => ?_) (by rw [hslots_len])
    have hsp := fhl16ClauseSlots_spec P A 0 (Nat.zero_add _).le p hp
    have hp2_le : p.2.length ≤ P := by rw [hsp.2.2.1]; exact hcl A p.1 hsp.1
    have h1 := pairNegClauses_length_le (p.2.map (fhl16EtaVar N P))
    rw [List.length_map] at h1
    nlinarith
  have hpair_lits : fhl16TotalLits (fhl16F_pairs A) ≤ A.length * (2 * P * P) := by
    refine Nat.le_trans (totalLits_le_of_all_len (fhl16F_pairs A) 2 fun c hc => ?_)
      (by nlinarith)
    dsimp only [fhl16F_pairs] at hc
    obtain ⟨p, _, hc_p⟩ := List.mem_flatMap.mp hc
    have hlen2 : ∀ {m : Nat} (xs : List (Fin m)) (d : Clause m),
        d ∈ pairNegClauses xs → d.length = 2 := by
      intro m xs
      induction xs with
      | nil => intro _ hd; cases hd
      | cons _ vs ih =>
          intro d hd
          rcases List.mem_append.mp hd with h1 | h2
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
          · exact ih d h2
    rw [hlen2 _ c hc_p]
  have hgam_len : (fhl16F_gamma A).length = 4 * P := by
    dsimp only [fhl16F_gamma]
    have h4 : ∀ (js : List (Fin P)),
        (js.flatMap fun j => fhl16GammaClauses N P (fhl16LitAt A j) j).length = 4 * js.length := by
      intro js
      induction js with
      | nil => rfl
      | cons j js ih =>
          rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
          have hg4 : (fhl16GammaClauses N P (fhl16LitAt A j) j).length = 4 := rfl
          rw [hg4]; omega
    rw [h4, List.length_finRange]
  have hgam_lits : fhl16TotalLits (fhl16F_gamma A) ≤ 12 * P := by
    refine Nat.le_trans (totalLits_le_of_all_len (fhl16F_gamma A) 3 fun c hc => ?_)
      (by rw [hgam_len]; omega)
    dsimp only [fhl16F_gamma] at hc
    obtain ⟨j, _, hc_g⟩ := List.mem_flatMap.mp hc
    dsimp only [fhl16GammaClauses] at hc_g
    rcases List.mem_cons.mp hc_g with rfl | h1
    · simp
    · rcases List.mem_cons.mp h1 with rfl | h2
      · simp
      · rcases List.mem_cons.mp h2 with rfl | h3
        · simp
        · obtain rfl := List.mem_singleton.mp h3; simp
  dsimp only [fhl16F]
  rw [fhl16TotalLits_append, fhl16TotalLits_append, List.length_append, List.length_append]
  nlinarith

/-- **Filmus–Hrubeš–Lauria (2016) Theorem 12 (Semantic vs. Syntactic `CP` Exponential Separation):**
For every `t ≥ 2` and `n ≥ 2048 * t ^ 8`, setting `k = t ^ 2 + 1`, `A = (cliqueColoringSplitCNF n k).toCNF`,
and `F = fhl16F A` (`A.length ≤ 6 * n ^ 4`, `P = fhl16TotalLits A ≤ 20 * n ^ 4`),
1. Semantic Cutting Planes refutes `F` in polynomial size
   `πsem.size ≤ 6 * (A.length + P) + 3 + (2 * A.length + 2 * P) * (4 * P * P + P + 6)`, while
2. Every syntactic Cutting Planes refutation `π` of `F` satisfies
   `2 ^ t ≤ π.size + (A.length + A.length * (P * P) + 4 * P) * (2 * P + 3) + 3 * P + 3`. -/
theorem fhl16_theorem12_separation {t n : Nat} (ht : 2 ≤ t) (hn : 2048 * t ^ 8 ≤ n) :
    let k := t ^ 2 + 1
    let A := (cliqueColoringSplitCNF n k).toCNF
    let P := fhl16TotalLits A
    let F := fhl16F A
    (A.length ≤ 6 * n ^ 4 ∧ P ≤ 20 * n ^ 4 ∧ cnfSize F ≤ (A.length + P + 1) * (4 * P * P + 18)) ∧
    (∃ πsem : SemCPProof F,
      πsem.size ≤ (6 * (A.length + P) + 3) + (2 * A.length + 2 * P) * (4 * P * P + P + 6)) ∧
    (∀ π : CPProof F,
      2 ^ t ≤ π.size + (A.length + A.length * (P * P) + 4 * P) * (2 * P + 3) + 3 * P + 3) := by
  intro k A P F
  have hsz := cliqueColoringSplitCNF_sizes ht hn
  have hunsat : A.Unsatisfiable := cliqueColoringSplitCNF_unsat (by omega : 1 ≤ k)
  let πS := fhl16_lemma9_S_semCP A hunsat
  let πsem := fhl16_lemma10_F_to_S_sem A πS
  have hsem_sz : πsem.size ≤ (6 * (A.length + P) + 3) +
      (2 * A.length + 2 * P) * (4 * P * P + P + 6) := by
    have h1 := fhl16_lemma10_F_to_S_sem_size A πS
    have h2 := fhl16_lemma9_S_semCP_size A hunsat
    dsimp only [πsem, πS, P] at h1 h2 ⊢
    omega
  refine ⟨⟨hsz.1, hsz.2.1, fhl16F_cnfSize_le A⟩, ⟨πsem, hsem_sz⟩, fun π => ?_⟩
  let π₀ := cpProofToLineqProof π
  have hπ₀_size : π₀.size = π.size := List.length_map _
  let πS_syn := fhl16_lemma10_S_to_F A π₀
  let πT_syn := fhl16_lemma9_S_to_T A πS_syn
  let πT_sem := syntacticToSemCPLineq πT_syn
  have hlb := fhl16_lemma9_T_cliqueColoring_lb ht hn πT_sem
  have hsz1 := fhl16_lemma10_S_to_F_size A π₀
  have hsz2 := fhl16_lemma9_S_to_T_size A πS_syn
  have hsz3 : πT_sem.size = πT_syn.size := by
    dsimp only [πT_sem, syntacticToSemCPLineq, SemCPLineqProof.size, SyntacticCPLineqProof.size]
    simp [lineqStepsToSem_length]
  dsimp only [π₀, πS_syn, πT_syn, πT_sem, P] at hπ₀_size hlb hsz1 hsz2 hsz3 ⊢
  omega

private theorem sq_lt_two_pow : ∀ u : Nat, 5 ≤ u → u ^ 2 < 2 ^ u
  | 5, _ => by decide
  | u + 1, hu => by
      rcases Nat.eq_or_lt_of_le hu with h_eq | hgt
      · have hu4 : u = 4 := by omega
        subst hu4
        decide
      · have ih := sq_lt_two_pow u (by omega)
        have hstep : (u + 1) ^ 2 < 2 * u ^ 2 := by nlinarith
        calc
          (u + 1) ^ 2 < 2 * u ^ 2 := hstep
          _ < 2 * 2 ^ u := Nat.mul_lt_mul_of_pos_left ih (by omega)
          _ = 2 ^ (u + 1) := by ring_nf

private theorem exists_two_pow_gt_mul_add_pow (M K : Nat) :
    ∃ t : Nat, 2 ≤ t ∧ M * (t + 2) ^ K < 2 ^ t := by
  let u := M + K + 6
  let t := (K + 1) * u
  have hu5 : 5 ≤ u := by omega
  have ht2 : 2 ≤ t := by
    dsimp only [t]; exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_left u (Nat.succ_pos K))
  have ht_add : t + 2 ≤ u ^ 2 := by
    dsimp only [t, u]; rw [Nat.pow_two]; nlinarith
  have hmul : M * (t + 2) ^ K < (u ^ 2) ^ (K + 1) := by
    have hpow : (t + 2) ^ K ≤ (u ^ 2) ^ K := Nat.pow_le_pow_left ht_add K
    have hM : M < u ^ 2 := by dsimp only [u]; rw [Nat.pow_two]; nlinarith
    calc
      M * (t + 2) ^ K ≤ M * (u ^ 2) ^ K := Nat.mul_le_mul_left M hpow
      _ < u ^ 2 * (u ^ 2) ^ K := Nat.mul_lt_mul_of_pos_right hM (Nat.pow_pos (by omega))
      _ = (u ^ 2) ^ (K + 1) := Nat.pow_succ'.symm
  have h2u : (u ^ 2) ^ (K + 1) < 2 ^ t := by
    have hlt := sq_lt_two_pow u hu5
    calc
      (u ^ 2) ^ (K + 1) < (2 ^ u) ^ (K + 1) := Nat.pow_lt_pow_left hlt (Nat.succ_ne_zero K)
      _ = 2 ^ (u * (K + 1)) := (Nat.pow_mul 2 u (K + 1)).symm
      _ = 2 ^ t := by rw [Nat.mul_comm u (K + 1)]
  exact ⟨t, ht2, Nat.lt_trans hmul h2u⟩

/-- **Filmus–Hrubeš–Lauria (2016) Strict `p`-Separation (`CP ⊊_p SemCP`):**
Semantic Cutting Planes strictly `p`-dominates syntactic Cutting Planes:
`semanticCPSystem` `p`-simulates `cuttingPlanesSystem`, whereas `cuttingPlanesSystem` does
not `p`-simulate `semanticCPSystem`. -/
theorem cp_strictly_p_dominated_by_semCP :
    PSimulates semanticCPSystem cuttingPlanesSystem ∧
    ¬ PSimulates cuttingPlanesSystem semanticCPSystem := by
  refine ⟨semCP_p_simulates_cp, ?_⟩
  rintro ⟨c, d, hsim⟩
  let M : Nat := c * (130000 ^ d) + 200000
  let K : Nat := 168 * d + 224
  obtain ⟨t, ht2, hgap⟩ := exists_two_pow_gt_mul_add_pow M K
  let n := 2048 * t ^ 8
  have hsep := fhl16_theorem12_separation ht2 (Nat.le_refl n)
  obtain ⟨⟨hAlen, hP, hcnf⟩, ⟨πsem, hsem_sz⟩, hcp_lb⟩ := hsep
  let k := t ^ 2 + 1
  let A := (cliqueColoringSplitCNF n k).toCNF
  let P := fhl16TotalLits A
  let F := fhl16F A
  obtain ⟨πcp, hcp_le⟩ := hsim πsem
  have hlb := hcp_lb πcp
  have hn_pos : 1 ≤ n := by
    have := (Nat.pow_pos (by omega : 0 < t) : 0 < t ^ 8)
    dsimp only [n]; omega
  have hn_le : n ≤ (t + 2) ^ 14 := by
    have h2048 : 2048 ≤ (t + 2) ^ 6 := by
      have h4 : 4 ^ 6 ≤ (t + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
      omega
    have ht8 : t ^ 8 ≤ (t + 2) ^ 8 := Nat.pow_le_pow_left (by omega) 8
    calc
      n = 2048 * t ^ 8 := rfl
      _ ≤ (t + 2) ^ 6 * (t + 2) ^ 8 := Nat.mul_le_mul h2048 ht8
      _ = (t + 2) ^ 14 := (Nat.pow_add (t + 2) 6 8).symm
  let B := (t + 2) ^ 56
  have hn4 : n ^ 4 ≤ B := by
    dsimp only [B]
    calc
      n ^ 4 ≤ ((t + 2) ^ 14) ^ 4 := Nat.pow_le_pow_left hn_le 4
      _ = (t + 2) ^ 56 := (Nat.pow_mul (t + 2) 14 4).symm
  have hB1 : 1 ≤ B := Nat.pow_pos (by omega)
  have hB2 : B ≤ B * B := Nat.le_mul_of_pos_right B (by omega)
  have hB3 : B * B ≤ B * B * B := Nat.le_mul_of_pos_right (B * B) (by omega)
  have hB12 : B ≤ B * B * B := Nat.le_trans hB2 hB3
  have hP_le : P ≤ 20 * B := Nat.le_trans hP (Nat.mul_le_mul_left 20 hn4)
  have hA_le : A.length ≤ 6 * B := Nat.le_trans hAlen (Nat.mul_le_mul_left 6 hn4)
  have hP2_le : P * P ≤ 400 * (B * B) := by
    calc
      P * P ≤ (20 * B) * (20 * B) := Nat.mul_le_mul hP_le hP_le
      _ = 400 * (B * B) := by ring_nf
  have hvars_le : k * n + n * (k - 1) + n * n + P + P ≤ 43 * B := by
    have hN : k * n + n * (k - 1) + n * n ≤ 3 * n ^ 2 :=
      (cliqueColoringSplitCNF_sizes ht2 (Nat.le_refl n)).2.2
    have hn2 : n ^ 2 ≤ B := by
      have : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn_pos (by omega)
      exact Nat.le_trans this hn4
    omega
  have hP_bb : P ≤ 20 * (B * B) := Nat.le_trans hP_le (Nat.mul_le_mul_left 20 hB2)
  have h1_bb : 1 ≤ B * B := Nat.mul_pos hB1 hB1
  have hsem_le : πsem.size ≤ 84711 * (B * B * B) := by
    have h1' : 6 * (A.length + P) + 3 ≤ 159 * B := by omega
    have h1 : 6 * (A.length + P) + 3 ≤ 159 * (B * B * B) :=
      Nat.le_trans h1' (Nat.mul_le_mul_left 159 hB12)
    have h2 : 2 * A.length + 2 * P ≤ 52 * B := by omega
    have h6_bb : 6 ≤ 6 * (B * B) := by omega
    have h3 : 4 * P * P + P + 6 ≤ 1626 * (B * B) := by
      nlinarith only [hP2_le, hP_bb, h6_bb]
    have h4 : (2 * A.length + 2 * P) * (4 * P * P + P + 6) ≤ (52 * B) * (1626 * (B * B)) :=
      Nat.mul_le_mul h2 h3
    nlinarith only [hsem_sz, h1, h4]
  have hcnf_le : cnfSize F ≤ 43686 * (B * B * B) := by
    have h1 : A.length + P + 1 ≤ 27 * B := by omega
    have h18_bb : 18 ≤ 18 * (B * B) := by omega
    have h2 : 4 * P * P + 18 ≤ 1618 * (B * B) := by
      nlinarith only [hP2_le, h18_bb]
    have h3 : (A.length + P + 1) * (4 * P * P + 18) ≤ (27 * B) * (1618 * (B * B)) :=
      Nat.mul_le_mul h1 h2
    nlinarith only [hcnf, h1, h2, h3]
  have hbase_le : πsem.size + cnfSize F + (k * n + n * (k - 1) + n * n + P + P) + 2 ≤
      130000 * (t + 2) ^ 168 := by
    have hB3_pow : B * B * B = (t + 2) ^ 168 := by
      dsimp only [B]
      rw [← Nat.pow_add, ← Nat.pow_add]
    rw [← hB3_pow]
    omega
  have hcp_bound : πcp.size ≤ c * (130000 ^ d) * (t + 2) ^ (168 * d) := by
    have h1 : (πsem.size + cnfSize F + (k * n + n * (k - 1) + n * n + P + P) + 2) ^ d ≤
        (130000 * (t + 2) ^ 168) ^ d := Nat.pow_le_pow_left hbase_le d
    have h2 : (130000 * (t + 2) ^ 168) ^ d = 130000 ^ d * (t + 2) ^ (168 * d) := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
    have h3 : cuttingPlanesSystem.size πcp ≤
        c * (semanticCPSystem.size πsem + cnfSize F + (k * n + n * (k - 1) + n * n + P + P) + 2) ^ d :=
      hcp_le
    dsimp only [cuttingPlanesSystem, semanticCPSystem, SemCPLineqProof.size] at h3
    rw [h2] at h1
    have hrhs : c * (130000 ^ d * (t + 2) ^ (168 * d)) = c * (130000 ^ d) * (t + 2) ^ (168 * d) :=
      (Nat.mul_assoc _ _ _).symm
    exact Nat.le_trans h3 (hrhs ▸ Nat.mul_le_mul_left c h1)
  have hoh_bound : (A.length + A.length * (P * P) + 4 * P) * (2 * P + 3) + 3 * P + 3 ≤
      200000 * (t + 2) ^ 224 := by
    have hA_3B : A.length ≤ 6 * (B * B * B) := Nat.le_trans hA_le (Nat.mul_le_mul_left 6 hB12)
    have h4P_3B : 4 * P ≤ 80 * (B * B * B) := by
      have : 4 * P ≤ 80 * B := by omega
      exact Nat.le_trans this (Nat.mul_le_mul_left 80 hB12)
    have h1 : A.length + A.length * (P * P) + 4 * P ≤ 2486 * (B * B * B) := by
      have hmul : A.length * (P * P) ≤ (6 * B) * (400 * (B * B)) := Nat.mul_le_mul hA_le hP2_le
      nlinarith only [hmul, hA_3B, h4P_3B]
    have h2 : 2 * P + 3 ≤ 43 * B := by omega
    have h3 : (A.length + A.length * (P * P) + 4 * P) * (2 * P + 3) ≤
        (2486 * (B * B * B)) * (43 * B) := Nat.mul_le_mul h1 h2
    have hB4_pow : B * B * B * B = (t + 2) ^ 224 := by
      dsimp only [B]
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    have hB4_ge : B ≤ B * B * B * B := Nat.le_trans hB12 (Nat.le_mul_of_pos_right _ hB1)
    have h3P3 : 3 * P + 3 ≤ 63 * B := by omega
    rw [← hB4_pow]
    nlinarith only [h3, h3P3, hB4_ge]
  have hpowK1 : (t + 2) ^ (168 * d) ≤ (t + 2) ^ K :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hpowK2 : (t + 2) ^ 224 ≤ (t + 2) ^ K :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have htotal : πcp.size + ((A.length + A.length * (P * P) + 4 * P) * (2 * P + 3) + 3 * P + 3) ≤
      M * (t + 2) ^ K := by
    have h1 : πcp.size ≤ (c * (130000 ^ d)) * (t + 2) ^ K :=
      Nat.le_trans hcp_bound (Nat.mul_le_mul_left _ hpowK1)
    have h2 : (A.length + A.length * (P * P) + 4 * P) * (2 * P + 3) + 3 * P + 3 ≤
        200000 * (t + 2) ^ K :=
      Nat.le_trans hoh_bound (Nat.mul_le_mul_left _ hpowK2)
    dsimp only [M]
    have hrhs := Nat.add_mul (c * 130000 ^ d) 200000 ((t + 2) ^ K)
    omega
  dsimp only [A, P, k] at htotal
  dsimp only [cuttingPlanesSystem] at hcp_le
  omega

/-! ## Section 3: Corollary 13 (Single-Equation Hardness) -/

/-- **Filmus–Hrubeš–Lauria (2016) Corollary 13 (Single Linear Equation Separation):**
For every `t ≥ 2` and `n ≥ 2048 * t ^ 8`, setting `k = t ^ 2 + 1`, `A = (cliqueColoringSplitCNF n k).toCNF`,
`eqs = fhl16SEqs A`, `M = linEqAggBase eqs`, and `E = aggLinEq eqs M`:
1. The single linear equation `E` (`∑ v, E.coeffs v * x_v = E.rhs`) is unsatisfiable over `{0, 1}`,
2. Every coefficient and the RHS of `E` has magnitude `≤ M ^ (A.length + P) - 1`, where
   `M ≤ 2 + (k * n + n * (k - 1) + n * n) + 2 * P` and `A.length + P = O(n ^ 4)` (`poly(n)` bit-length),
3. `E` admits a constant `3`-line semantic Cutting Planes refutation `SemCPLineqProof [E, cpNegate E]`, and
4. Every syntactic Cutting Planes refutation `π` of `[E, cpNegate E]` requires size
   `2 ^ t ≤ π.size + (6 * (A.length + P) + 2 + 3 * P + 3)` (`2 ^ Ω(n ^ (1 / 8))`). -/
theorem fhl16_single_equation_cp_exp_lb {t n : Nat} (ht : 2 ≤ t) (hn : 2048 * t ^ 8 ≤ n) :
    let k := t ^ 2 + 1
    let A := (cliqueColoringSplitCNF n k).toCNF
    let P := fhl16TotalLits A
    let eqs := fhl16SEqs A
    let M := linEqAggBase eqs
    let E := aggLinEq eqs M
    eqSystemUnsat [E] ∧
    ((∀ v, (E.coeffs v).natAbs ≤ M ^ eqs.length - 1) ∧ E.rhs.natAbs ≤ M ^ eqs.length - 1) ∧
    (∃ πsem : SemCPLineqProof [E, cpNegate E], πsem.size = 3) ∧
    (∀ π : SyntacticCPLineqProof [E, cpNegate E],
      2 ^ t ≤ π.size + (6 * eqs.length + 2 + 3 * P + 3)) := by
  intro k A P eqs M E
  have hunsat_A : A.Unsatisfiable := cliqueColoringSplitCNF_unsat (by omega : 1 ≤ k)
  have hunsat_eqs : eqSystemUnsat eqs := fhl16_lemma9_S_unsat hunsat_A
  have hunsat_E : eqSystemUnsat [E] :=
    fun a => ⟨E, List.mem_cons_self, aggLinEq_unsat hunsat_eqs a⟩
  refine ⟨hunsat_E, aggLinEq_coeff_and_rhs_bound eqs,
    ⟨aggLinEq_semCP_single_eq eqs hunsat_eqs, rfl⟩, fun π => ?_⟩
  have hne : eqs ≠ [] := by
    dsimp only [eqs, fhl16SEqs]
    have hlen : 0 < (fhl16ClauseSumEqs A).length := by
      dsimp only [fhl16ClauseSumEqs, List.length_map, fhl16Slots]
      have hcs : ∀ (cs : CNF (k * n + n * (k - 1) + n * n)) (off : Nat) (h : off + fhl16TotalLits cs ≤ P),
          (fhl16ClauseSlots P cs off h).length = cs.length := by
        intro cs; induction cs with
        | nil => intro _ _; rfl
        | cons _ _ ih =>
            intro _ _; dsimp only [fhl16ClauseSlots]
            rw [List.length_cons, List.length_cons, ih]
      dsimp only [P] at hcs
      rw [List.length_map, hcs]
      dsimp only [A, SplitCNF.toCNF, cliqueColoringSplitCNF, ccClausesA1]
      simp only [List.length_append, List.length_map, List.length_finRange]
      omega
    intro heq
    have hl := congrArg List.length heq
    rw [List.length_append, List.length_map, List.length_nil] at hl
    omega
  have hsp := aggLinEqSyntacticSteps_spec eqs M hne
  let ss := aggLinEqSyntacticSteps eqs M hne
  let idx : CPLineq _ → Nat := fun l =>
    if l = E then 3 * eqs.length + 1 else 6 * eqs.length + 1
  have hidx : ∀ l ∈ [E, cpNegate E],
      idx l < (cpLineqRun [] ss).length ∧ (cpLineqRun [] ss).getD (idx l) (.zero _) = l := by
    intro l hl
    rcases List.mem_cons.mp hl with rfl | h2
    · simp only [idx, ↓reduceIte]; exact ⟨hsp.2.1, hsp.2.2.1⟩
    · obtain rfl := List.mem_singleton.mp h2
      by_cases he : cpNegate E = E
      · simp only [idx, he, ↓reduceIte]; exact ⟨hsp.2.1, hsp.2.2.1⟩
      · simp only [idx, he, ↓reduceIte]; exact ⟨hsp.2.2.2.1, hsp.2.2.2.2⟩
  let πS : SyntacticCPLineqProof (fhl16S A) :=
    cpLineqCompose ss hsp.1 idx hidx π
  let πT := fhl16_lemma9_S_to_T A πS
  let πT_sem := syntacticToSemCPLineq πT
  have hlb := fhl16_lemma9_T_cliqueColoring_lb ht hn πT_sem
  have hsz1 : πS.size = ss.length + π.size := cpLineqCompose_size ss hsp.1 idx hidx π
  dsimp only [ss] at hsz1
  have hsz2 := fhl16_lemma9_S_to_T_size A πS
  try dsimp only [P] at hsz2
  have hsz3 : πT_sem.size = πT.size := by
    dsimp only [πT_sem, syntacticToSemCPLineq, SemCPLineqProof.size, SyntacticCPLineqProof.size]
    simp [lineqStepsToSem_length]
  rw [aggLinEqSyntacticSteps_length] at hsz1
  have hij : πT.size = (fhl16_lemma9_S_to_T A πS).size := rfl
  omega

/-! ## Section 4: `k`-ary Semantic Cutting Planes & Open Problems 14–16 -/

/-- Step in a `k`-ary semantic Cutting Planes derivation: either a Boolean variable axiom,
a base CNF clause inequality, or a `≤ k`-premise sound semantic inference over `{0, 1} ^ n`. -/
inductive KSemCPStep (k n : Nat) where
  | axiomNonneg (v : Fin n)
  | axiomUpper (v : Fin n)
  | axiomIneq (l : CPLineq n)
  | semInfer (premises : List Nat) (concl : CPLineq n)

/-- Extract the linear inequality produced by a `KSemCPStep`. -/
def KSemCPStep.ineq {k n : Nat} : KSemCPStep k n → CPLineq n
  | .axiomNonneg v => ⟨fun w => if w == v then 1 else 0, 0⟩
  | .axiomUpper v => ⟨fun w => if w == v then -1 else 0, -1⟩
  | .axiomIneq l => l
  | .semInfer _ concl => concl

/-- Validity of a `KSemCPStep k n`: base membership for input axioms, and at most `k`
earlier premises semantically entailing `concl` over `{0, 1} ^ n` for `semInfer`. -/
def KSemCPStep.Valid {k n : Nat} (base prev : List (CPLineq n)) : KSemCPStep k n → Prop
  | .axiomNonneg _ => True
  | .axiomUpper _ => True
  | .axiomIneq l => l ∈ base
  | .semInfer premises concl =>
      premises.length ≤ k ∧
      (∀ i ∈ premises, i < prev.length) ∧
      ∀ a : Assignment n,
        (∀ i ∈ premises, (prev.getD i (.zero n)).eval a = true) → concl.eval a = true

/-- Execute a list of `k`-ary semantic Cutting Planes steps, accumulating derived inequalities. -/
def kSemCPRun {k n : Nat} (prev : List (CPLineq n)) : List (KSemCPStep k n) → List (CPLineq n)
  | [] => prev
  | s :: ss => kSemCPRun (prev ++ [s.ineq]) ss

/-- Length of `kSemCPRun prev ss` equals `prev.length + ss.length`. -/
theorem kSemCPRun_length {k n : Nat} (prev : List (CPLineq n)) (ss : List (KSemCPStep k n)) :
    (kSemCPRun prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih =>
      rw [kSemCPRun, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Recursive validity of a sequence of `k`-ary semantic Cutting Planes steps. -/
def kSemCPStepsValid {k n : Nat} (base prev : List (CPLineq n)) :
    List (KSemCPStep k n) → Prop
  | [] => True
  | s :: ss => s.Valid base prev ∧ kSemCPStepsValid base (prev ++ [s.ineq]) ss

/-- `k`-ary semantic Cutting Planes refutation of `cnf : CNF n`. -/
structure KSemCPProof {n : Nat} (k : Nat) (cnf : CNF n) where
  -- Sequence of `k`-ary semantic Cutting Planes steps.
  steps : List (KSemCPStep k n)
  -- Every step is `k`-ary semantically valid from base clause inequalities and prior lines.
  valid : kSemCPStepsValid (cnf.map clauseToCPLineq) [] steps
  -- Refutation contains at least one line.
  nonempty : steps ≠ []
  -- Final line is a syntactic contradiction `0 ≥ b` with `b ≥ 1`.
  last_contra : ((kSemCPRun [] steps).getD (steps.length - 1) (.zero n)).isContradiction = true

private theorem kSemCPStep_sound {k n : Nat} {base prev : List (CPLineq n)}
    {s : KSemCPStep k n} (hs : s.Valid base prev) {a : Assignment n}
    (hbase : ∀ l ∈ base, l.eval a = true)
    (hprev : ∀ i < prev.length, (prev.getD i (.zero n)).eval a = true) :
    s.ineq.eval a = true := by
  cases s with
  | axiomNonneg v =>
      rw [CPLineq.eval_eq_true_iff]
      dsimp only [KSemCPStep.ineq, CPLineq.lhs]
      rw [intSum_single_fin (List.nodup_finRange _) (List.mem_finRange v)]
      · have hvv : (v == v) = true := decide_eq_true rfl
        cases a v <;> simp [hvv]
      · intro w _ hne
        have hbf : (w == v) = false := decide_eq_false hne
        cases a w <;> simp [hbf]
  | axiomUpper v =>
      rw [CPLineq.eval_eq_true_iff]
      dsimp only [KSemCPStep.ineq, CPLineq.lhs]
      rw [intSum_single_fin (List.nodup_finRange _) (List.mem_finRange v)]
      · have hvv : (v == v) = true := decide_eq_true rfl
        cases a v <;> simp [hvv]
      · intro w _ hne
        have hbf : (w == v) = false := decide_eq_false hne
        cases a w <;> simp [hbf]
  | axiomIneq l => exact hbase l hs
  | semInfer premises concl =>
      exact hs.2.2 a fun i hi => hprev i (hs.2.1 i hi)

private theorem kSemCPSteps_sound_inv {k n : Nat} (base : List (CPLineq n)) :
    ∀ (ss : List (KSemCPStep k n)) (prev : List (CPLineq n)) (a : Assignment n),
      (∀ l ∈ base, l.eval a = true) →
      kSemCPStepsValid base prev ss →
      (∀ i < prev.length, (prev.getD i (.zero n)).eval a = true) →
      ∀ idx < (kSemCPRun prev ss).length,
        ((kSemCPRun prev ss).getD idx (.zero n)).eval a = true
  | [], prev, _, _, _, hprev, idx, hidx => hprev idx hidx
  | s :: ss, prev, a, hbase, ⟨hs, hss⟩, hprev, idx, hidx => by
      refine kSemCPSteps_sound_inv base ss (prev ++ [s.ineq]) a hbase hss (fun i hi => ?_) idx hidx
      rw [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < prev.length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
        exact hprev i hlt
      · have heq : i = prev.length := by omega
        subst heq
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        exact kSemCPStep_sound hs hbase hprev

/-- **Soundness of `k`-ary Semantic Cutting Planes (`kSemCP_sound`):**
Every `CNF` admitting a `KSemCPProof k cnf` is unsatisfiable. -/
theorem kSemCP_sound {k n : Nat} {cnf : CNF n} (π : KSemCPProof k cnf) :
    cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have hall := kSemCPSteps_sound_inv (cnf.map clauseToCPLineq) π.steps [] a
        (fun l hl => by
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
          exact clauseToCPLineq_sound c a ((CNF.eval_eq_true_iff cnf a).mp ha c hc))
        π.valid (fun _ h => False.elim (Nat.not_lt_zero _ h))
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hlt : π.steps.length - 1 < (kSemCPRun [] π.steps).length := by
        rw [kSemCPRun_length, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
      have hev := hall (π.steps.length - 1) hlt
      have hcontra := CPLineq.isContradiction_unsat π.last_contra a
      rw [hev] at hcontra
      cases hcontra

/-- `k`-ary semantic Cutting Planes packaged as a `CNFProofSystem` (measured by line count). -/
def kSemCPSystem (k : Nat) : CNFProofSystem where
  Proof := KSemCPProof k
  size π := π.steps.length
  sound := kSemCP_sound

private def semStepToKSem (k : Nat) {n : Nat} : SemCPStep n → KSemCPStep k n
  | .axiomNonneg v => .axiomNonneg v
  | .axiomUpper v => .axiomUpper v
  | .axiomIneq l => .axiomIneq l
  | .semInfer i j concl => .semInfer [i, j] concl

private theorem semToKSem_spec {k n : Nat} (hk : 2 ≤ k) (base : List (CPLineq n)) :
    ∀ (ss : List (SemCPStep n)) (prev : List (CPLineq n)),
      semCPStepsValid base prev ss →
      kSemCPStepsValid base prev (ss.map (semStepToKSem k)) ∧
      kSemCPRun prev (ss.map (semStepToKSem k)) = semCPRun prev ss
  | [], _, _ => ⟨trivial, rfl⟩
  | s :: ss, prev, ⟨hs, hss⟩ => by
      have hineq : (semStepToKSem k s).ineq = s.ineq := by cases s <;> rfl
      have hval : (semStepToKSem k s).Valid base prev := by
        cases s with
        | axiomNonneg _ => trivial
        | axiomUpper _ => trivial
        | axiomIneq _ => exact hs
        | semInfer i j concl =>
            refine ⟨by simp [hk], fun idx hidx => ?_, fun a ha => ?_⟩
            · simp only [List.mem_cons, List.mem_singleton] at hidx
              rcases hidx with rfl | h2
              · exact hs.1
              · simp only [List.not_mem_nil, or_false] at h2
                subst h2
                exact hs.2.1
            · exact hs.2.2 a (ha i List.mem_cons_self)
                (ha j (List.mem_cons_of_mem _ List.mem_cons_self))
      have hih := semToKSem_spec hk base ss (prev ++ [s.ineq]) hss
      simp only [List.map_cons, kSemCPStepsValid, kSemCPRun, semCPRun, hineq]
      exact ⟨⟨hval, hih.1⟩, hih.2⟩

/-- For every `k ≥ 2`, `kSemCPSystem k` `p`-simulates standard (`2`-ary) `semanticCPSystem`
with exact 1-to-1 line count preservation. -/
theorem kSemCP_p_simulates_semCP {k : Nat} (hk : 2 ≤ k) :
    PSimulates (kSemCPSystem k) semanticCPSystem := by
  refine ⟨1, 1, fun {n cnf} π => ?_⟩
  have hsp := semToKSem_spec hk (cnf.map clauseToCPLineq) π.steps [] π.valid
  refine ⟨{ steps := π.steps.map (semStepToKSem k)
            valid := hsp.1
            nonempty := fun h => π.nonempty (List.eq_nil_of_map_eq_nil h)
            last_contra := by
              rw [List.length_map, hsp.2]; exact π.last_contra }, ?_⟩
  simp [kSemCPSystem, semanticCPSystem, SemCPLineqProof.size]
  omega

private def liftKSemStep {k₁ k₂ n : Nat} : KSemCPStep k₁ n → KSemCPStep k₂ n
  | .axiomNonneg v => .axiomNonneg v
  | .axiomUpper v => .axiomUpper v
  | .axiomIneq l => .axiomIneq l
  | .semInfer ps concl => .semInfer ps concl

private theorem liftKSem_spec {k₁ k₂ n : Nat} (hk : k₁ ≤ k₂) (base : List (CPLineq n)) :
    ∀ (ss : List (KSemCPStep k₁ n)) (prev : List (CPLineq n)),
      kSemCPStepsValid base prev ss →
      kSemCPStepsValid base prev (ss.map (liftKSemStep (k₂ := k₂))) ∧
      kSemCPRun prev (ss.map (liftKSemStep (k₂ := k₂))) = kSemCPRun prev ss
  | [], _, _ => ⟨trivial, rfl⟩
  | s :: ss, prev, ⟨hs, hss⟩ => by
      have hineq : (liftKSemStep (k₂ := k₂) s).ineq = s.ineq := by cases s <;> rfl
      have hval : (liftKSemStep (k₂ := k₂) s).Valid base prev := by
        cases s with
        | axiomNonneg _ => trivial
        | axiomUpper _ => trivial
        | axiomIneq _ => exact hs
        | semInfer _ _ => exact ⟨Nat.le_trans hs.1 hk, hs.2.1, hs.2.2⟩
      have hih := liftKSem_spec hk base ss (prev ++ [s.ineq]) hss
      simp only [List.map_cons, kSemCPStepsValid, kSemCPRun]
      exact ⟨⟨hval, by simpa [hineq] using hih.1⟩, by simpa [hineq] using hih.2⟩

/-- Monotonicity of `kSemCPSystem`: whenever `k₁ ≤ k₂`, `kSemCPSystem k₂` `p`-simulates
`kSemCPSystem k₁` with exact 1-to-1 line count preservation. -/
theorem kSemCP_mono {k₁ k₂ : Nat} (h : k₁ ≤ k₂) :
    PSimulates (kSemCPSystem k₂) (kSemCPSystem k₁) := by
  refine ⟨1, 1, fun {n cnf} π => ?_⟩
  let π' : KSemCPProof k₁ cnf := π
  have hsp := liftKSem_spec h (cnf.map clauseToCPLineq) π'.steps [] π'.valid
  refine ⟨{ steps := π'.steps.map (liftKSemStep (k₂ := k₂))
            valid := hsp.1
            nonempty := fun hnil => π'.nonempty (List.eq_nil_of_map_eq_nil hnil)
            last_contra := by
              rw [List.length_map, hsp.2]
              exact π'.last_contra }, ?_⟩
  simp [kSemCPSystem, π']
  omega

/-- **Filmus–Hrubeš–Lauria (2016) Open Problem 14 (`k`-ary vs `(k + 1)`-ary Semantic `CP`):**
Does `(k + 1)`-ary semantic Cutting Planes strictly `p`-dominate `k`-ary semantic Cutting Planes
for `k ≥ 2`, i.e., `∀ k ≥ 2, ¬ PSimulates (kSemCPSystem k) (kSemCPSystem (k + 1))`?
Even `2`-ary vs `3`-ary semantic Cutting Planes remains open. -/
def FHL16OpenProblem14 : Prop :=
  ∀ k : Nat, 2 ≤ k → ¬ PSimulates (kSemCPSystem k) (kSemCPSystem (k + 1))

/-- **Filmus–Hrubeš–Lauria (2016) Open Problem 15 (Exponential Lower Bounds for `SemCP`):**
Establish an explicit CNF family refutable in `Frege` (or with short semantic proofs over
unbounded arity) requiring superpolynomial `SemCP` size without using `Clique–Coloring`,
such as random `k`-CNFs, Tseitin contradictions, or Pigeonhole formulas in `semanticCPSystem`. -/
def FHL16OpenProblem15 : Prop :=
  ¬ PSimulates semanticCPSystem cuttingPlanesSystem ∨
    ∃ F : (n : Nat) → CNF n,
      (∀ n, (F n).Unsatisfiable) ∧
      (∀ c k : Nat, ∃ n : Nat, ∀ π : SemCPProof (F n),
        c * (cnfSize (F n) + n + 2) ^ k < π.size)

/-- **Filmus–Hrubeš–Lauria (2016) Open Problem 16 (Semantic `CP` vs `Frege`):**
Does `Frege` strictly `p`-dominate semantic Cutting Planes (`PSimulates fregeSystem semanticCPSystem`
or `¬ PSimulates semanticCPSystem fregeSystem`), and conversely does `semanticCPSystem` `p`-simulate
bounded-depth Frege? -/
def FHL16OpenProblem16 : Prop :=
  ∀ k : Nat, 2 ≤ k → ∃ S : CNFProofSystem, PSimulates S (kSemCPSystem k)

end PNP.FHL16SeparationAndKSemCP
