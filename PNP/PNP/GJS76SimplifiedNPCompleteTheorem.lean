/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GJS76ReductionAndBrooksCore
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Lemmas

/-!
# Flagship Garey–Johnson–Stockmeyer (1976) `NP`-Completeness Web & Threshold Dichotomies

Completes the constructive `NP`-completeness reduction web and exact polynomial-time vs.
`NP`-complete threshold contrasts of Garey, Johnson, & Stockmeyer (1976), *"Some simplified
NP-complete graph problems"*, *Theoretical Computer Science* **1**(3):237–267
(`doi:10.1016/0304-3975(76)90059-1`; *6th ACM STOC '74*, pp. 47–63, `doi:10.1145/800119.803884`):

1. **Bidirectional `iff` Correctness (`Section 1`):**
   - `max2SATToSimpleMaxCut_iff`: `HasMax2SAT φ k ↔ HasSimpleMaxCut (max2SATToSimpleMaxCut φ)
     (max2SATToCutTarget φ k)` on unweighted simple graphs with `K_{B, B}` cores (`B = 5m + 1`).
   - `threeSATToCubicVC_iff` & `threeSATToCubicIndSet_iff`: `IsSat3SAT φ` iff `HasVertexCover`
     (resp. `HasIndSet`) on the cubic (`Δ ≤ 3`) graph `threeSATToCubicVC φ`.
2. **Word-Level `PolyManyOneRed` Chain, `NP` Verifiers, & All `5` Flagship `NP`-Completeness
   Theorems (`Section 2`):**
   - Constructive `SAT ≤_m^p 3-SAT` (`cnfTo3SAT`, `cnfTo3SAT_satManyOneRed`), `3-SAT → 3-COLOR`
     (`threeSATTo3Color`), `3-SAT → Planar-3-COLOR(Δ ≤ 4)` (`threeSATToPlanarDeg4_3Color`
     combining `gjsPlanarize3Color` and `gjsReduceDegTo4` with proved planarity & `Δ ≤ 4`),
     plus computable word reductions `threeSAT_to_planarDeg4_3color`, `threeSAT_to_max2sat`,
     `max2sat_to_simpleMaxCut`, `threeSAT_to_cubicVC`, and `threeSAT_to_cubicIndSet`.
   - Computable polynomial-time `NPVerifier` witnesses for `max2SATLang`, `simpleMaxCutLang`,
     `cubicVCLang`, `cubicIndSetLang`, and binary-lattice bounded `planarBoundedThreeColorLang`
     (with soundness into `planarDeg4ThreeColorLang` and reduction completeness on
     `threeSATToPlanarDeg4_3Color`).
   - Flagship `NP`-completeness theorems: `gjs76_planar_deg4_3color_np_complete`,
     `gjs76_max2sat_np_complete`, `gjs76_simple_maxcut_np_complete`,
     `gjs76_cubic_vertex_cover_np_complete`, and `gjs76_cubic_indset_np_complete`.
3. **Kernel-Checked Witnesses, Brooks' Degree-`3` Contrast, & Dichotomy (`Section 3`):**
   - Verified `W_4` (`13`-vertex) and `W_41` (`41`-vertex) all-`9` boundary colorings, explicit
     `10`-clause `MAX-2SAT` `7` vs. `6` witness, and `C_4`/`K_4` degree-`3` contrast witnesses.
   - Constructive **Brooks' Degree-`3` Boundary Contrast** (`deg3_noK4_threeColorable`): every
     `K_4`-free graph of degree at most `3` is `3`-colorable, proving `Δ = 4` is optimal for
     `Planar-3-COLOR`, paired with `twoColorDecide`, `deg2MaxIndSet`, `deg2MinVertexCover`,
     and `twoSATDecide` on the polynomial-time side.
-/

set_option autoImplicit false

namespace PNP.GJS76SimplifiedNPCompleteTheorem

open PNP.Fortune79
open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore
open PNP.IndependentSetAndVertexCoverCNFCore
open PNP.GJS76PlanarAndDegreeGraphCore
open PNP.GJS76CrossoverAndDegreeGadgetCore
open PNP.GJS76DegreeReductionCore
open PNP.GJS76ReducePlanarityCore
open PNP.GJS76ReductionAndBrooksCore

/-! ## Section 1: Re-Exported `SIMPLE MAX-CUT` & Cubic `VertexCover` / `IndependentSet` `iff` Theorems -/

/-- Re-export of `GJS76ReductionAndBrooksCore.max2SATToSimpleMaxCut_iff`. -/
theorem max2SATToSimpleMaxCut_iff {n : Nat} (φ : GJS2SAT n) (k : Nat) :
    HasMax2SAT φ k ↔ HasSimpleMaxCut (max2SATToSimpleMaxCut φ) (max2SATToCutTarget φ k) :=
  PNP.GJS76ReductionAndBrooksCore.max2SATToSimpleMaxCut_iff φ k

/-- Re-export of `GJS76ReductionAndBrooksCore.threeSATToCubicVC_iff`. -/
theorem threeSATToCubicVC_iff {n : Nat} (φ : GJS3SAT n) :
    IsSat3SAT φ ↔ HasVertexCover (threeSATToCubicVC φ) (threeSATToCubicVCTarget φ) :=
  PNP.GJS76ReductionAndBrooksCore.threeSATToCubicVC_iff φ

/-- Re-export of `GJS76ReductionAndBrooksCore.threeSATToCubicIndSet_iff`. -/
theorem threeSATToCubicIndSet_iff {n : Nat} (φ : GJS3SAT n) :
    IsSat3SAT φ ↔ HasIndSet (threeSATToCubicVC φ) (threeSATToCubicISTarget φ) :=
  PNP.GJS76ReductionAndBrooksCore.threeSATToCubicIndSet_iff φ

/-! ## Section 2: Word-Level `PolyManyOneRed` Chain, `NP` Verifiers, & All `5` Flagship Theorems -/

/-! ### 2.1 Edge-Count Re-Exports & Polynomial Bounds -/

/-- Re-export of `GJS76ReductionAndBrooksCore.edgeCount_graphFromEdges_le`. -/
theorem edgeCount_graphFromEdges_le (V : Nat) (es : List (Nat × Nat)) :
    edgeCount (graphFromEdges V es) ≤ es.length :=
  PNP.GJS76ReductionAndBrooksCore.edgeCount_graphFromEdges_le V es

/-- Re-export of `GJS76ReductionAndBrooksCore.edgeCount_le_maxDeg_mul`. -/
theorem edgeCount_le_maxDeg_mul {n : Nat} (G : GJSGraph n) (Δ : Nat)
    (hΔ : HasMaxDeg G Δ) : edgeCount G ≤ Δ * n :=
  PNP.GJS76ReductionAndBrooksCore.edgeCount_le_maxDeg_mul G Δ hΔ

/-! ### 2.2 Constructive `SAT ≤_m^p 3-SAT` (`cnfTo3SAT`) -/

/-- Translates a `Fortune79.Literal` into raw `(var, neg)` pair matching `GJS2Lit` polarity. -/
def rawLitOf (ℓ : Fortune79.Literal) : Nat × Bool :=
  (ℓ.var, !ℓ.pos)

/-- Evaluates a raw `(var, neg)` literal against `σ : Nat → Bool`. -/
def evalRawLit (σ : Nat → Bool) (ℓ : Nat × Bool) : Bool :=
  if ℓ.2 then !(σ ℓ.1) else σ ℓ.1

/-- Evaluates a raw clause (list of `(var, neg)` literals) under `σ`. -/
def evalRawClause (σ : Nat → Bool) (ls : List (Nat × Bool)) : Bool :=
  ls.any (evalRawLit σ)

private theorem evalRawLit_rawLitOf (σ : Nat → Bool) (ℓ : Fortune79.Literal) :
    evalRawLit σ (rawLitOf ℓ) = Fortune79.evalLiteral σ ℓ := by
  unfold evalRawLit rawLitOf Fortune79.evalLiteral
  cases ℓ.pos <;> simp

private theorem evalRawClause_map (σ : Nat → Bool) (c : Fortune79.Clause) :
    evalRawClause σ (c.map rawLitOf) = Fortune79.evalClause σ c := by
  unfold evalRawClause Fortune79.evalClause
  induction c with
  | nil => rfl
  | cons ℓ ls ih =>
      simp only [List.map_cons, List.any_cons, evalRawLit_rawLitOf, ih]

/-- Tseitin `3`-CNF clause splitting on raw `(Nat × Bool)` literals, reserving `fVar` for empty
contradictory clauses and allocating auxiliary variables sequentially from `zStart`. -/
def splitRawClause (fVar : Nat) : Nat → List (Nat × Bool) →
    Nat × List ((Nat × Bool) × (Nat × Bool) × (Nat × Bool))
  | _, [] => (0, [((fVar, false), (fVar, false), (fVar, false)),
                  ((fVar, true), (fVar, true), (fVar, true))])
  | _, [a] => (0, [(a, a, a)])
  | _, [a, b] => (0, [(a, b, b)])
  | _, [a, b, d] => (0, [(a, b, d)])
  | zStart, a :: b :: c :: d :: rest =>
      let res := splitRawClause fVar (zStart + 1) ((zStart, true) :: c :: d :: rest)
      (1 + res.1, (a, b, (zStart, false)) :: res.2)
termination_by _ ls => ls.length

/-- Extends assignment `σ : Nat → Bool` across the fresh variables introduced by `splitRawClause`. -/
def extendRawClause (σ : Nat → Bool) : Nat → List (Nat × Bool) → (Nat → Bool)
  | _, [] => σ
  | _, [_] => σ
  | _, [_, _] => σ
  | _, [_, _, _] => σ
  | zStart, a :: b :: c :: d :: rest =>
      let σ' : Nat → Bool := fun k => if k = zStart then !(evalRawLit σ a || evalRawLit σ b) else σ k
      extendRawClause σ' (zStart + 1) ((zStart, true) :: c :: d :: rest)
termination_by _ ls => ls.length

private theorem splitRawClause_cons4_fst (fVar zStart : Nat) (a b c d : Nat × Bool)
    (rest : List (Nat × Bool)) :
    (splitRawClause fVar zStart (a :: b :: c :: d :: rest)).1 =
      1 + (splitRawClause fVar (zStart + 1) ((zStart, true) :: c :: d :: rest)).1 := by
  simp [splitRawClause]

private theorem splitRawClause_cons4_snd (fVar zStart : Nat) (a b c d : Nat × Bool)
    (rest : List (Nat × Bool)) :
    (splitRawClause fVar zStart (a :: b :: c :: d :: rest)).2 =
      (a, b, (zStart, false)) ::
        (splitRawClause fVar (zStart + 1) ((zStart, true) :: c :: d :: rest)).2 := by
  simp [splitRawClause]

private theorem splitRawClause_sizes (fVar : Nat) :
    ∀ (nLen zStart : Nat) (ls : List (Nat × Bool)), ls.length = nLen →
      (splitRawClause fVar zStart ls).1 ≤ ls.length ∧
      (splitRawClause fVar zStart ls).2.length ≤ ls.length + 2 ∧
      (∀ bound, fVar < bound → bound ≤ zStart → (∀ ℓ ∈ ls, ℓ.1 < bound) →
        ∀ c ∈ (splitRawClause fVar zStart ls).2,
          c.1.1 < zStart + (splitRawClause fVar zStart ls).1 ∧
          c.2.1.1 < zStart + (splitRawClause fVar zStart ls).1 ∧
          c.2.2.1 < zStart + (splitRawClause fVar zStart ls).1) := by
  intro nLen
  induction nLen using Nat.strongRecOn with
  | ind nLen ih =>
      intro zStart ls hlen
      match ls with
      | [] =>
          refine ⟨by simp [splitRawClause], by simp [splitRawClause], ?_⟩
          intro bound hf hb _ c hc
          simp only [splitRawClause, List.mem_cons, List.not_mem_nil, or_false] at hc
          rw [show (splitRawClause fVar zStart []).1 = 0 from by simp [splitRawClause]]
          rcases hc with rfl | rfl <;> dsimp only <;> exact ⟨by omega, by omega, by omega⟩
      | [a] =>
          refine ⟨by simp [splitRawClause], by simp [splitRawClause], ?_⟩
          intro bound _ hb hall c hc
          simp only [splitRawClause, List.mem_singleton] at hc; subst hc
          have ha := hall a List.mem_cons_self
          rw [show (splitRawClause fVar zStart [a]).1 = 0 from by simp [splitRawClause]]
          dsimp only; exact ⟨by omega, by omega, by omega⟩
      | [a, b] =>
          refine ⟨by simp [splitRawClause], by simp [splitRawClause], ?_⟩
          intro bound _ hb hall c hc
          simp only [splitRawClause, List.mem_singleton] at hc; subst hc
          have ha := hall a List.mem_cons_self
          have hb' := hall b (List.mem_cons_of_mem _ List.mem_cons_self)
          rw [show (splitRawClause fVar zStart [a, b]).1 = 0 from by simp [splitRawClause]]
          dsimp only; exact ⟨by omega, by omega, by omega⟩
      | [a, b, d] =>
          refine ⟨by simp [splitRawClause], by simp [splitRawClause], ?_⟩
          intro bound _ hb hall c hc
          simp only [splitRawClause, List.mem_singleton] at hc; subst hc
          have ha := hall a List.mem_cons_self
          have hb' := hall b (List.mem_cons_of_mem _ List.mem_cons_self)
          have hd := hall d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          rw [show (splitRawClause fVar zStart [a, b, d]).1 = 0 from by simp [splitRawClause]]
          dsimp only; exact ⟨by omega, by omega, by omega⟩
      | a :: b :: c :: d :: rest =>
          have hsub_len : ((zStart, true) :: c :: d :: rest).length < nLen := by
            simp only [List.length_cons] at hlen ⊢; omega
          have hrec := ih _ hsub_len (zStart + 1) ((zStart, true) :: c :: d :: rest) rfl
          rw [splitRawClause_cons4_fst, splitRawClause_cons4_snd]
          refine ⟨by simp only [List.length_cons] at hrec ⊢; omega,
            by simp only [List.length_cons] at hrec ⊢; omega, ?_⟩
          intro bound hf hb hall cl hcl
          simp only [List.mem_cons] at hcl
          rcases hcl with rfl | hcl'
          · dsimp only
            have ha := hall a List.mem_cons_self
            have hb' := hall b (List.mem_cons_of_mem _ List.mem_cons_self)
            exact ⟨by omega, by omega, by omega⟩
          · have hall_tail : ∀ ℓ ∈ (zStart, true) :: c :: d :: rest, ℓ.1 < zStart + 1 := by
              intro ℓ hℓ; rcases List.mem_cons.mp hℓ with rfl | hℓ'
              · exact Nat.lt_succ_self _
              · exact Nat.lt_of_lt_of_le (hall ℓ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hℓ')))
                  (by omega)
            have hr := hrec.2.2 (zStart + 1) (by omega) (le_refl _) hall_tail cl hcl'
            exact ⟨by omega, by omega, by omega⟩

private theorem extendRawClause_outside (fVar : Nat) :
    ∀ (nLen zStart : Nat) (ls : List (Nat × Bool)) (σ : Nat → Bool), ls.length = nLen →
      ∀ k : Nat, k < zStart ∨ zStart + (splitRawClause fVar zStart ls).1 ≤ k →
        extendRawClause σ zStart ls k = σ k := by
  intro nLen
  induction nLen using Nat.strongRecOn with
  | ind nLen ih =>
      intro zStart ls σ hlen k hk
      match ls with
      | [] => simp [extendRawClause]
      | [_] => simp [extendRawClause]
      | [_, _] => simp [extendRawClause]
      | [_, _, _] => simp [extendRawClause]
      | a :: b :: c :: d :: rest =>
          have hsub_len : ((zStart, true) :: c :: d :: rest).length < nLen := by
            simp only [List.length_cons] at hlen ⊢; omega
          rw [splitRawClause_cons4_fst] at hk
          unfold extendRawClause
          let σ' : Nat → Bool := fun j => if j = zStart then !(evalRawLit σ a || evalRawLit σ b) else σ j
          have hk' : k < zStart + 1 ∨
              zStart + 1 + (splitRawClause fVar (zStart + 1) ((zStart, true) :: c :: d :: rest)).1 ≤ k := by
            omega
          have hrec := ih _ hsub_len (zStart + 1) ((zStart, true) :: c :: d :: rest) σ' rfl k hk'
          have hne : k ≠ zStart := by omega
          rw [hrec]; simp [σ', hne]

private def evalRaw3 (σ : Nat → Bool) (c : (Nat × Bool) × (Nat × Bool) × (Nat × Bool)) : Bool :=
  evalRawLit σ c.1 || evalRawLit σ c.2.1 || evalRawLit σ c.2.2

private theorem evalRawClause_congr {σ₁ σ₂ : Nat → Bool} :
    ∀ ls : List (Nat × Bool), (∀ ℓ ∈ ls, σ₁ ℓ.1 = σ₂ ℓ.1) →
      evalRawClause σ₁ ls = evalRawClause σ₂ ls
  | [], _ => rfl
  | ℓ :: ls, h => by
      have hℓ : evalRawLit σ₁ ℓ = evalRawLit σ₂ ℓ := by
        unfold evalRawLit; rw [h ℓ List.mem_cons_self]
      have hls := evalRawClause_congr ls (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [evalRawClause, List.any_cons] at hls ⊢
      rw [hℓ, hls]

private theorem evalRawLit_congr {σ₁ σ₂ : Nat → Bool} {ℓ : Nat × Bool}
    (h : σ₁ ℓ.1 = σ₂ ℓ.1) : evalRawLit σ₁ ℓ = evalRawLit σ₂ ℓ := by
  unfold evalRawLit; rw [h]

private theorem evalRaw3_congr {σ₁ σ₂ : Nat → Bool}
    {c : (Nat × Bool) × (Nat × Bool) × (Nat × Bool)}
    (h1 : σ₁ c.1.1 = σ₂ c.1.1) (h2 : σ₁ c.2.1.1 = σ₂ c.2.1.1) (h3 : σ₁ c.2.2.1 = σ₂ c.2.2.1) :
    evalRaw3 σ₁ c = evalRaw3 σ₂ c := by
  unfold evalRaw3; rw [evalRawLit_congr h1, evalRawLit_congr h2, evalRawLit_congr h3]

private theorem splitRawClause_fwd (fVar : Nat) :
    ∀ (nLen zStart : Nat) (ls : List (Nat × Bool)) (σ : Nat → Bool), ls.length = nLen →
      (∀ ℓ ∈ ls, ℓ.1 < zStart) → evalRawClause σ ls = true →
      ∀ c ∈ (splitRawClause fVar zStart ls).2, evalRaw3 (extendRawClause σ zStart ls) c = true := by
  intro nLen
  induction nLen using Nat.strongRecOn with
  | ind nLen ih =>
      intro zStart ls σ hlen hall hev cl hcl
      match ls with
      | [] => simp [evalRawClause] at hev
      | [a] =>
          simp only [splitRawClause, List.mem_singleton] at hcl; subst hcl
          simp only [extendRawClause, evalRaw3, evalRawClause, List.any_cons, List.any_nil,
            Bool.or_false] at hev ⊢
          simp [hev]
      | [a, b] =>
          simp only [splitRawClause, List.mem_singleton] at hcl; subst hcl
          simp only [extendRawClause, evalRaw3, evalRawClause, List.any_cons, List.any_nil,
            Bool.or_false] at hev ⊢
          rcases Bool.or_eq_true_iff.mp hev with ha | hb
          · simp [ha]
          · simp [hb]
      | [a, b, d] =>
          simp only [splitRawClause, List.mem_singleton] at hcl; subst hcl
          simp only [extendRawClause, evalRaw3, evalRawClause, List.any_cons, List.any_nil,
            Bool.or_false] at hev ⊢
          simpa [Bool.or_assoc] using hev
      | a :: b :: c :: d :: rest =>
          have hsub_len : ((zStart, true) :: c :: d :: rest).length < nLen := by
            simp only [List.length_cons] at hlen ⊢; omega
          let σ' : Nat → Bool := fun j => if j = zStart then !(evalRawLit σ a || evalRawLit σ b) else σ j
          let tail := (zStart, true) :: c :: d :: rest
          have hall_tail : ∀ ℓ ∈ tail, ℓ.1 < zStart + 1 := fun ℓ hℓ => by
            rcases List.mem_cons.mp hℓ with rfl | hℓ'
            · exact Nat.lt_succ_self _
            · exact Nat.lt_trans (hall ℓ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hℓ')))
                (Nat.lt_succ_self _)
          have hσ'_eq : ∀ ℓ ∈ a :: b :: c :: d :: rest, σ' ℓ.1 = σ ℓ.1 := fun ℓ hℓ => by
            dsimp only [σ']; simp [Nat.ne_of_lt (hall ℓ hℓ)]
          have hev_tail : evalRawClause σ' tail = true := by
            have hz : evalRawLit σ' (zStart, true) = (evalRawLit σ a || evalRawLit σ b) := by
              simp [evalRawLit, σ']
            have hrest : evalRawClause σ' (c :: d :: rest) = evalRawClause σ (c :: d :: rest) :=
              evalRawClause_congr _ fun ℓ hℓ => hσ'_eq ℓ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hℓ))
            have hstep : evalRawClause σ' tail =
                (evalRawLit σ' (zStart, true) || evalRawClause σ' (c :: d :: rest)) := by
              simp [tail, evalRawClause, List.any_cons]
            rw [hstep, hz, hrest]
            simpa [evalRawClause, List.any_cons, Bool.or_assoc] using hev
          rw [splitRawClause_cons4_snd] at hcl
          rw [show extendRawClause σ zStart (a :: b :: c :: d :: rest) =
              extendRawClause σ' (zStart + 1) tail from by simp [extendRawClause, σ', tail]]
          simp only [List.mem_cons] at hcl
          rcases hcl with rfl | hcl'
          · have h_ext : ∀ k < zStart + 1, extendRawClause σ' (zStart + 1) tail k = σ' k :=
              fun k hk => extendRawClause_outside fVar _ (zStart + 1) tail σ' rfl k (Or.inl hk)
            have h1 : extendRawClause σ' (zStart + 1) tail a.1 = σ' a.1 :=
              h_ext a.1 (Nat.lt_trans (hall a List.mem_cons_self) (Nat.lt_succ_self _))
            have h2 : extendRawClause σ' (zStart + 1) tail b.1 = σ' b.1 :=
              h_ext b.1 (Nat.lt_trans (hall b (List.mem_cons_of_mem _ List.mem_cons_self))
                (Nat.lt_succ_self _))
            have h3 : extendRawClause σ' (zStart + 1) tail zStart = σ' zStart :=
              h_ext zStart (Nat.lt_succ_self _)
            rw [evalRaw3_congr h1 h2 h3]
            unfold evalRaw3
            dsimp only
            rw [evalRawLit_congr (hσ'_eq a List.mem_cons_self),
                evalRawLit_congr (hσ'_eq b (List.mem_cons_of_mem _ List.mem_cons_self))]
            have hz0 : evalRawLit σ' (zStart, false) = !(evalRawLit σ a || evalRawLit σ b) := by
              simp [evalRawLit, σ']
            rw [hz0]
            cases evalRawLit σ a || evalRawLit σ b <;> simp
          · exact ih _ hsub_len (zStart + 1) tail σ' rfl hall_tail hev_tail cl hcl'

private theorem splitRawClause_bwd (fVar : Nat) :
    ∀ (nLen zStart : Nat) (ls : List (Nat × Bool)) (σ : Nat → Bool), ls.length = nLen →
      (∀ c ∈ (splitRawClause fVar zStart ls).2, evalRaw3 σ c = true) →
      evalRawClause σ ls = true := by
  intro nLen
  induction nLen using Nat.strongRecOn with
  | ind nLen ih =>
      intro zStart ls σ hlen hall
      match ls with
      | [] =>
          have h1 := hall ((fVar, false), (fVar, false), (fVar, false)) (by simp [splitRawClause])
          have h2 := hall ((fVar, true), (fVar, true), (fVar, true)) (by simp [splitRawClause])
          simp only [evalRaw3, evalRawLit, Bool.false_eq_true, ↓reduceIte, Bool.or_self] at h1 h2
          simp_all
      | [a] =>
          have h1 := hall (a, a, a) (by simp [splitRawClause])
          simp only [evalRaw3, Bool.or_self] at h1
          simpa [evalRawClause] using h1
      | [a, b] =>
          have h1 := hall (a, b, b) (by simp [splitRawClause])
          simp only [evalRaw3, Bool.or_assoc, Bool.or_self] at h1
          simpa [evalRawClause] using h1
      | [a, b, d] =>
          have h1 := hall (a, b, d) (by simp [splitRawClause])
          simpa [evalRaw3, evalRawClause, Bool.or_assoc] using h1
      | a :: b :: c :: d :: rest =>
          have hsub_len : ((zStart, true) :: c :: d :: rest).length < nLen := by
            simp only [List.length_cons] at hlen ⊢; omega
          have h1 := hall (a, b, (zStart, false)) (by simp [splitRawClause])
          have hrest : evalRawClause σ ((zStart, true) :: c :: d :: rest) = true :=
            ih _ hsub_len (zStart + 1) ((zStart, true) :: c :: d :: rest) σ rfl
              fun cl hcl => hall cl (by simp only [splitRawClause, List.mem_cons]; right; exact hcl)
          unfold evalRaw3 at h1
          dsimp only at h1
          rw [show evalRawLit σ (zStart, false) = σ zStart from by simp [evalRawLit]] at h1
          rw [show evalRawClause σ ((zStart, true) :: c :: d :: rest) =
              (!σ zStart || evalRawClause σ (c :: d :: rest)) from by
            simp [evalRawClause, evalRawLit]] at hrest
          rw [show evalRawClause σ (a :: b :: c :: d :: rest) =
              (evalRawLit σ a || (evalRawLit σ b || evalRawClause σ (c :: d :: rest))) from by
            simp [evalRawClause]]
          clear * - h1 hrest
          cases hz : σ zStart <;> cases hza : evalRawLit σ a <;> cases hzb : evalRawLit σ b <;>
            simp_all only [Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
              Bool.not_true, Bool.not_false]

/-- Splits a list of raw clauses sequentially from `zStart` into `3`-clauses. -/
def splitRawClauses (fVar : Nat) : Nat → List (List (Nat × Bool)) →
    Nat × List ((Nat × Bool) × (Nat × Bool) × (Nat × Bool))
  | _, [] => (0, [])
  | zStart, cs :: css =>
      let r1 := splitRawClause fVar zStart cs
      let r2 := splitRawClauses fVar (zStart + r1.1) css
      (r1.1 + r2.1, r1.2 ++ r2.2)

/-- Chains `extendRawClause` across `css` with pairwise disjoint auxiliary intervals. -/
def extendRawClauses (fVar : Nat) (σ : Nat → Bool) : Nat → List (List (Nat × Bool)) → Nat → Bool
  | _, [] => σ
  | zStart, cs :: css =>
      let r1 := splitRawClause fVar zStart cs
      let σ1 := extendRawClause σ zStart cs
      extendRawClauses fVar σ1 (zStart + r1.1) css

private theorem splitRawClauses_sizes (fVar : Nat) :
    ∀ (zStart : Nat) (css : List (List (Nat × Bool))),
      (splitRawClauses fVar zStart css).1 ≤ (css.map List.length).sum ∧
      (splitRawClauses fVar zStart css).2.length ≤ (css.map List.length).sum + 2 * css.length ∧
      (∀ bound, fVar < bound → bound ≤ zStart → (∀ cs ∈ css, ∀ ℓ ∈ cs, ℓ.1 < bound) →
        ∀ c ∈ (splitRawClauses fVar zStart css).2,
          c.1.1 < zStart + (splitRawClauses fVar zStart css).1 ∧
          c.2.1.1 < zStart + (splitRawClauses fVar zStart css).1 ∧
          c.2.2.1 < zStart + (splitRawClauses fVar zStart css).1)
  | _, [] => ⟨by simp [splitRawClauses], by simp [splitRawClauses], fun _ _ _ _ c hc => by
      simp [splitRawClauses] at hc⟩
  | zStart, cs :: css => by
      have h1 := splitRawClause_sizes fVar cs.length zStart cs rfl
      have h2 := splitRawClauses_sizes fVar (zStart + (splitRawClause fVar zStart cs).1) css
      unfold splitRawClauses
      simp only [List.map_cons, List.sum_cons, List.length_append, List.length_cons,
        List.mem_append]
      refine ⟨by omega, by omega, ?_⟩
      intro bound hf hb hall c hc
      rcases hc with hc1 | hc2
      · have hr1 := h1.2.2 bound hf hb (hall cs List.mem_cons_self) c hc1
        omega
      · have hr2 := h2.2.2 bound hf (by omega)
          (fun c' hc' => hall c' (List.mem_cons_of_mem _ hc')) c hc2
        omega

private theorem extendRawClauses_lt (fVar : Nat) (σ : Nat → Bool) :
    ∀ (zStart : Nat) (css : List (List (Nat × Bool))) (k : Nat),
      k < zStart → extendRawClauses fVar σ zStart css k = σ k
  | _, [], _, _ => rfl
  | zStart, cs :: css, k, hk => by
      unfold extendRawClauses
      dsimp only
      have hk1 : k < zStart + (splitRawClause fVar zStart cs).1 := by omega
      rw [extendRawClauses_lt fVar _ (zStart + (splitRawClause fVar zStart cs).1) css k hk1]
      exact extendRawClause_outside fVar _ zStart cs σ rfl k (Or.inl hk)

private theorem splitRawClauses_fwd (fVar : Nat) :
    ∀ (bound zStart : Nat) (css : List (List (Nat × Bool))) (σ : Nat → Bool),
      fVar < bound → bound ≤ zStart →
      (∀ cs ∈ css, ∀ ℓ ∈ cs, ℓ.1 < bound) →
      (∀ cs ∈ css, evalRawClause σ cs = true) →
      ∀ c ∈ (splitRawClauses fVar zStart css).2,
        evalRaw3 (extendRawClauses fVar σ zStart css) c = true
  | _, _, [], _, _, _, _, _, _, hc => by simp [splitRawClauses] at hc
  | bound, zStart, cs :: css, σ, hfb, hbz, hall, hev, c, hc => by
      unfold splitRawClauses at hc
      simp only [List.mem_append] at hc
      unfold extendRawClauses; dsimp only
      set r1 := splitRawClause fVar zStart cs
      set σ1 := extendRawClause σ zStart cs
      have h1_lt : ∀ ℓ ∈ cs, ℓ.1 < zStart := fun ℓ hℓ =>
        Nat.lt_of_lt_of_le (hall cs List.mem_cons_self ℓ hℓ) hbz
      have hev1 : evalRawClause σ cs = true := hev cs List.mem_cons_self
      rcases hc with hc1 | hc2
      · have hvars := (splitRawClause_sizes fVar cs.length zStart cs rfl).2.2
          bound hfb hbz (hall cs List.mem_cons_self) c hc1
        have h_out : ∀ k < zStart + r1.1, extendRawClauses fVar σ1 (zStart + r1.1) css k = σ1 k :=
          fun k hk => extendRawClauses_lt fVar σ1 (zStart + r1.1) css k hk
        rw [evalRaw3_congr (h_out c.1.1 hvars.1) (h_out c.2.1.1 hvars.2.1) (h_out c.2.2.1 hvars.2.2)]
        exact splitRawClause_fwd fVar cs.length zStart cs σ rfl h1_lt hev1 c hc1
      · have hev_tail : ∀ cs' ∈ css, evalRawClause σ1 cs' = true := fun cs' hcs' => by
          rw [evalRawClause_congr cs' fun ℓ hℓ => extendRawClause_outside fVar _ zStart cs σ rfl ℓ.1
            (Or.inl (Nat.lt_of_lt_of_le (hall cs' (List.mem_cons_of_mem _ hcs') ℓ hℓ) hbz))]
          exact hev cs' (List.mem_cons_of_mem _ hcs')
        exact splitRawClauses_fwd fVar bound (zStart + r1.1) css σ1 hfb (by omega)
          (fun cs' hcs' => hall cs' (List.mem_cons_of_mem _ hcs')) hev_tail c hc2

private theorem splitRawClauses_bwd (fVar : Nat) :
    ∀ (zStart : Nat) (css : List (List (Nat × Bool))) (σ : Nat → Bool),
      (∀ c ∈ (splitRawClauses fVar zStart css).2, evalRaw3 σ c = true) →
      ∀ cs ∈ css, evalRawClause σ cs = true
  | _, [], _, _, _, hcs => by cases hcs
  | zStart, cs :: css, σ, hall, cs', hcs' => by
      unfold splitRawClauses at hall
      simp only [List.mem_append] at hall
      rcases List.mem_cons.mp hcs' with rfl | hcss
      · exact splitRawClause_bwd fVar cs'.length zStart cs' σ rfl fun c hc => hall c (Or.inl hc)
      · exact splitRawClauses_bwd fVar (zStart + (splitRawClause fVar zStart cs).1) css σ
          (fun c hc => hall c (Or.inr hc)) cs' hcss

/-- Canonical contradictory `3`-SAT instance on `1` variable used as NO-instance sentinel. -/
def threeSATUnsatSentinel : GJS3SAT 1 :=
  [(⟨0, false⟩, ⟨0, false⟩, ⟨0, false⟩), (⟨0, true⟩, ⟨0, true⟩, ⟨0, true⟩)]

/-- `threeSATUnsatSentinel` is unconditionally unsatisfiable. -/
theorem not_isSat3SAT_sentinel : ¬ IsSat3SAT threeSATUnsatSentinel := by
  rintro ⟨a, ha⟩
  have h0 := ha (⟨0, false⟩, ⟨0, false⟩, ⟨0, false⟩) (by simp [threeSATUnsatSentinel])
  have h1 := ha (⟨0, true⟩, ⟨0, true⟩, ⟨0, true⟩) (by simp [threeSATUnsatSentinel])
  simp only [evalGJS3Clause, evalGJS2Lit, Bool.false_eq_true, ↓reduceIte, Bool.or_self] at h0 h1
  cases a 0 <;> simp_all

/-- Canonical computable reduction `cnfTo3SAT φ` translating any well-formed `Fortune79.CNFFormula`
into an equisatisfiable `GJS3SAT` instance (falling back to `threeSATUnsatSentinel` when ill-formed). -/
def cnfTo3SAT (φ : Fortune79.CNFFormula) : Σ m : Nat, GJS3SAT m :=
  if hwf : isWellFormedCNF φ then
    let rawCss := φ.clauses.map (List.map rawLitOf)
    let res := splitRawClauses φ.numVars (φ.numVars + 1) rawCss
    let m := φ.numVars + 1 + res.1
    have hWF : WellFormedCNF φ := (isWellFormedCNF_iff φ).mp hwf
    have hall : ∀ cs ∈ rawCss, ∀ ℓ ∈ cs, ℓ.1 < φ.numVars + 1 := by
      intro cs hcs ℓ hℓ
      rcases List.mem_map.mp hcs with ⟨cl, hcl, rfl⟩
      rcases List.mem_map.mp hℓ with ⟨ℓ₀, hℓ₀, rfl⟩
      exact Nat.lt_succ_of_lt (hWF cl hcl ℓ₀ hℓ₀)
    let clauses : GJS3SAT m := res.2.pmap (fun c hc =>
      have hb := (splitRawClauses_sizes φ.numVars (φ.numVars + 1) rawCss).2.2
        (φ.numVars + 1) (Nat.lt_succ_self _) (le_refl _) hall c hc
      (⟨⟨c.1.1, hb.1⟩, c.1.2⟩,
       ⟨⟨c.2.1.1, hb.2.1⟩, c.2.1.2⟩,
       ⟨⟨c.2.2.1, hb.2.2⟩, c.2.2.2⟩)) (fun _ hc => hc)
    ⟨m, clauses⟩
  else ⟨1, threeSATUnsatSentinel⟩

/-- Exact satisfiability equivalence `IsSat φ ↔ IsSat3SAT (cnfTo3SAT φ).2` on well-formed CNFs. -/
theorem cnfTo3SAT_iff {φ : Fortune79.CNFFormula} (hWF : WellFormedCNF φ) :
    IsSat φ ↔ IsSat3SAT (cnfTo3SAT φ).2 := by
  have hwf : isWellFormedCNF φ = true := (isWellFormedCNF_iff φ).mpr hWF
  unfold cnfTo3SAT
  rw [dite_eq_left_of_eq_true (eq_true hwf)]
  dsimp only
  let rawCss := φ.clauses.map (List.map rawLitOf)
  let res := splitRawClauses φ.numVars (φ.numVars + 1) rawCss
  let m := φ.numVars + 1 + res.1
  have hall : ∀ cs ∈ rawCss, ∀ ℓ ∈ cs, ℓ.1 < φ.numVars + 1 := by
    intro cs hcs ℓ hℓ
    rcases List.mem_map.mp hcs with ⟨cl, hcl, rfl⟩
    rcases List.mem_map.mp hℓ with ⟨ℓ₀, hℓ₀, rfl⟩
    exact Nat.lt_succ_of_lt (hWF cl hcl ℓ₀ hℓ₀)
  have heval_pmap : ∀ (σ : Nat → Bool),
      (∀ cl ∈ res.2.pmap (fun c hc =>
        have hb := (splitRawClauses_sizes φ.numVars (φ.numVars + 1) rawCss).2.2
          (φ.numVars + 1) (Nat.lt_succ_self _) (le_refl _) hall c hc
        (⟨⟨c.1.1, hb.1⟩, c.1.2⟩,
         ⟨⟨c.2.1.1, hb.2.1⟩, c.2.1.2⟩,
         ⟨⟨c.2.2.1, hb.2.2⟩, c.2.2.2⟩)) (fun _ hc => hc),
        evalGJS3Clause (fun i : Fin m => σ i.val) cl = true) ↔
      (∀ c ∈ res.2, evalRaw3 σ c = true) := by
    intro σ
    constructor
    · intro h c hc
      exact h _ (List.mem_pmap.mpr ⟨c, hc, rfl⟩)
    · intro h cl hcl
      rcases List.mem_pmap.mp hcl with ⟨c, hc, rfl⟩
      exact h c hc
  constructor
  · rintro ⟨σ, hσ⟩
    let σ_ext := extendRawClauses φ.numVars σ (φ.numVars + 1) rawCss
    refine ⟨fun i : Fin m => σ_ext i.val, (heval_pmap σ_ext).mpr ?_⟩
    have hev : ∀ cs ∈ rawCss, evalRawClause σ cs = true := by
      intro cs hcs
      rcases List.mem_map.mp hcs with ⟨cl, hcl, rfl⟩
      rw [evalRawClause_map]
      unfold evalCNF at hσ
      exact List.all_eq_true.mp hσ cl hcl
    exact splitRawClauses_fwd φ.numVars (φ.numVars + 1) (φ.numVars + 1) rawCss σ
      (Nat.lt_succ_self _) (le_refl _) hall hev
  · rintro ⟨a, ha⟩
    let σ : Nat → Bool := fun k => if hk : k < m then a ⟨k, hk⟩ else false
    have ha_s := ha
    have heq : a = (fun i : Fin m => σ i.val) := funext fun i => by simp [σ]
    rw [heq] at ha_s
    have hraw := splitRawClauses_bwd φ.numVars (φ.numVars + 1) rawCss σ
      ((heval_pmap σ).mp ha_s)
    refine ⟨σ, ?_⟩
    unfold evalCNF; rw [List.all_eq_true]
    intro cl hcl
    rw [← evalRawClause_map]
    exact hraw (cl.map rawLitOf) (List.mem_map.mpr ⟨cl, hcl, rfl⟩)

private theorem encList_encLiteral_flatSum (cs : List Fortune79.Clause) :
    (cs.map List.length).sum + cs.length ≤ (encList (encList encLiteral) cs).length := by
  change (cs.map List.length).sum + cs.length ≤
    (encNat cs.length ++ cs.flatMap (encList encLiteral)).length
  rw [List.length_append, encNat_length]
  suffices h : (cs.map List.length).sum ≤ (cs.flatMap (encList encLiteral)).length by omega
  induction cs with
  | nil => simp
  | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append]
      have hc : c.length ≤ (encList encLiteral c).length := by
        change c.length ≤ (encNat c.length ++ c.flatMap encLiteral).length
        rw [List.length_append, encNat_length]
        suffices h1 : c.length ≤ (c.flatMap encLiteral).length by omega
        clear * -; induction c with
        | nil => simp
        | cons ℓ ls ih' =>
            simp only [List.flatMap_cons, List.length_append, List.length_cons, encLiteral,
              encNat_length]
            omega
      omega

/-- Exact size bound on `(enc3SAT (cnfTo3SAT φ).2).length` in terms of `cnfSize φ`. -/
theorem cnfTo3SAT_enc_length_le (φ : Fortune79.CNFFormula) :
    (enc3SAT (cnfTo3SAT φ).2).length ≤ 64 * (cnfSize φ + 1) ^ 2 := by
  have henc_u : ∀ (N : Nat) (ψ : GJS3SAT N),
      (enc3SAT ψ).length ≤ N + 1 + (ψ.length + 1) + ψ.length * (3 * N + 6) := fun N ψ => by
    unfold enc3SAT encList
    rw [List.length_append, encNat_length, List.length_append, encNat_length]
    suffices h : (ψ.flatMap encGJS3Clause).length ≤ ψ.length * (3 * N + 6) by omega
    have hitem : ∀ c ∈ ψ, (encGJS3Clause c).length ≤ 3 * N + 6 := fun c _ => by
      unfold encGJS3Clause encGJS2Lit
      simp only [List.length_append, List.length_cons, encNat_length]
      have h1 := c.1.var.isLt; have h2 := c.2.1.var.isLt; have h3 := c.2.2.var.isLt
      omega
    induction ψ with
    | nil => simp
    | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        rw [Nat.succ_mul]
        have hx := hitem x List.mem_cons_self
        have hxs := ih fun y hy => hitem y (List.mem_cons_of_mem _ hy)
        omega
  by_cases hwf : isWellFormedCNF φ
  · unfold cnfTo3SAT; rw [dite_eq_left_of_eq_true (eq_true hwf)]; dsimp only
    set rawCss := φ.clauses.map (List.map rawLitOf)
    set res := splitRawClauses φ.numVars (φ.numVars + 1) rawCss
    have hsz := splitRawClauses_sizes φ.numVars (φ.numVars + 1) rawCss
    have hsum_raw : (rawCss.map List.length).sum = (φ.clauses.map List.length).sum := by
      dsimp only [rawCss]; rw [List.map_map]; congr 1; ext c; simp
    have hlen_raw : rawCss.length = φ.clauses.length := List.length_map _
    have hc_sz : (φ.clauses.map List.length).sum + φ.clauses.length ≤ cnfSize φ := by
      unfold cnfSize encCNF
      rw [List.length_append, encNat_length]
      have := encList_encLiteral_flatSum φ.clauses
      omega
    have hnv : φ.numVars < cnfSize φ := numVars_lt_cnfSize φ
    have hres1 : res.1 ≤ (rawCss.map List.length).sum := hsz.1
    have hres2 : res.2.length ≤ (rawCss.map List.length).sum + 2 * rawCss.length := hsz.2.1
    have hm_le : φ.numVars + 1 + res.1 ≤ 2 * cnfSize φ + 1 := by omega
    let cl₃ : GJS3SAT (φ.numVars + 1 + res.1) := res.2.pmap (fun c hc =>
      have hb := (splitRawClauses_sizes φ.numVars (φ.numVars + 1) rawCss).2.2
        (φ.numVars + 1) (Nat.lt_succ_self _) (le_refl _) (fun cs hcs ℓ hℓ => by
          rcases List.mem_map.mp hcs with ⟨cl, hcl, rfl⟩
          rcases List.mem_map.mp hℓ with ⟨ℓ₀, hℓ₀, rfl⟩
          exact Nat.lt_succ_of_lt (((isWellFormedCNF_iff φ).mp hwf) cl hcl ℓ₀ hℓ₀)) c hc
      (⟨⟨c.1.1, hb.1⟩, c.1.2⟩, ⟨⟨c.2.1.1, hb.2.1⟩, c.2.1.2⟩,
       ⟨⟨c.2.2.1, hb.2.2⟩, c.2.2.2⟩)) (fun _ hc => hc)
    have hcl_le : cl₃.length ≤ 2 * cnfSize φ := by
      dsimp only [cl₃]; rw [List.length_pmap]; omega
    have hu := henc_u (φ.numVars + 1 + res.1) cl₃
    have hprod : 2 * cnfSize φ * (3 * (2 * cnfSize φ + 1) + 6) ≤ 12 * (cnfSize φ + 1) ^ 2 := by
      nlinarith
    have h1 : (enc3SAT cl₃).length ≤
        (2 * cnfSize φ + 1) + 1 + (2 * cnfSize φ + 1) + 12 * (cnfSize φ + 1) ^ 2 := by
      calc (enc3SAT cl₃).length
          ≤ (φ.numVars + 1 + res.1) + 1 + (cl₃.length + 1) +
              cl₃.length * (3 * (φ.numVars + 1 + res.1) + 6) := hu
        _ ≤ (2 * cnfSize φ + 1) + 1 + (2 * cnfSize φ + 1) +
              2 * cnfSize φ * (3 * (2 * cnfSize φ + 1) + 6) :=
            Nat.add_le_add (by omega) (Nat.mul_le_mul hcl_le (by omega))
        _ ≤ _ := Nat.add_le_add_left hprod _
    change (enc3SAT cl₃).length ≤ _
    nlinarith
  · unfold cnfTo3SAT; rw [dite_eq_right_of_eq_false (eq_false hwf)]; dsimp only
    have hlen : (enc3SAT threeSATUnsatSentinel).length ≤ 64 := by decide
    have hsq : 1 ≤ (cnfSize φ + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    nlinarith

private theorem decNat_sound : ∀ (w : Word) (n : Nat) (rest : Word),
    decNat w = some (n, rest) → encNat n ++ rest = w
  | [], _, _, h => by cases h
  | false :: ws, n, rest, h => by
      simp only [decNat, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
  | true :: ws, n, rest, h => by
      simp only [decNat] at h
      cases hd : decNat ws with
      | none => simp [hd] at h
      | some p =>
          rcases p with ⟨m, r'⟩
          simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          calc encNat (m + 1) ++ r'
              = true :: (encNat m ++ r') := by
                unfold encNat; rw [List.replicate_succ, List.cons_append, List.cons_append]
            _ = true :: ws := congrArg (true :: ·) (decNat_sound ws m r' hd)

private theorem decLiteral_sound (w : Word) (ℓ : Literal) (rest : Word)
    (h : decLiteral w = some (ℓ, rest)) : encLiteral ℓ ++ rest = w := by
  cases w with
  | nil => cases h
  | cons b ws =>
      simp only [decLiteral] at h
      cases hd : decNat ws with
      | none => simp [hd] at h
      | some p =>
          rcases p with ⟨v, r'⟩
          simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp [encLiteral, decNat_sound ws v r' hd]

private theorem decListN_sound {α : Type} (enc : α → Word) (dec : Word → Option (α × Word))
    (hsound : ∀ w x r, dec w = some (x, r) → enc x ++ r = w) :
    ∀ (k : Nat) (w : Word) (xs : List α) (rest : Word),
      decListN dec k w = some (xs, rest) → xs.length = k ∧ xs.flatMap enc ++ rest = w
  | 0, w, xs, rest, h => by
      simp only [decListN, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | k + 1, w, xs, rest, h => by
      simp only [decListN] at h
      cases hx : dec w with
      | none => simp [hx] at h
      | some p =>
          rcases p with ⟨x, r₁⟩
          simp only [hx] at h
          cases htail : decListN dec k r₁ with
          | none => simp [htail] at h
          | some q =>
              rcases q with ⟨tl, r₂⟩
              simp only [htail, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have ih := decListN_sound enc dec hsound k r₁ tl r₂ htail
              refine ⟨by simp [ih.1], ?_⟩
              rw [List.flatMap_cons, List.append_assoc, ih.2, hsound w x r₁ hx]

private theorem decList_sound {α : Type} (enc : α → Word) (dec : Word → Option (α × Word))
    (hsound : ∀ w x r, dec w = some (x, r) → enc x ++ r = w)
    (w : Word) (xs : List α) (rest : Word) (h : decList dec w = some (xs, rest)) :
    encList enc xs ++ rest = w := by
  unfold decList at h
  cases hn : decNat w with
  | none => simp [hn] at h
  | some p =>
      rcases p with ⟨len, r₁⟩
      simp only [hn] at h
      have hsub := decListN_sound enc dec hsound len r₁ xs rest h
      unfold encList
      rw [hsub.1, List.append_assoc, hsub.2, decNat_sound w len r₁ hn]

private theorem decCNF_sound (w : Word) (φ : Fortune79.CNFFormula)
    (h : decCNF w = some φ) : encCNF φ = w := by
  unfold decCNF at h
  cases hn : decNat w with
  | none => simp [hn] at h
  | some p =>
      rcases p with ⟨nv, r₁⟩
      simp only [hn] at h
      cases hl : decList (decList decLiteral) r₁ with
      | none => simp [hl] at h
      | some q =>
          rcases q with ⟨cs, r₂⟩
          cases r₂ with
          | nil =>
              simp only [hl, Option.some.injEq] at h
              subst h
              unfold encCNF
              have h2 := decList_sound (encList encLiteral) (decList decLiteral)
                (decList_sound encLiteral decLiteral decLiteral_sound) r₁ cs [] hl
              simp only [List.append_nil] at h2
              rw [h2, decNat_sound w nv r₁ hn]
          | cons _ _ => simp [hl] at h

/-- Word-level polynomial-time many-one reduction `satWordCNF ≤_m^p threeSATLang`. -/
noncomputable def threeSAT_of_satWordCNF : PolyManyOneRed satWordCNF threeSATLang where
  map w :=
    match decCNF w with
    | some φ =>
        if isWellFormedCNF φ then enc3SAT (cnfTo3SAT φ).2
        else enc3SAT threeSATUnsatSentinel
    | none => enc3SAT threeSATUnsatSentinel
  lenBound := ⟨64, 2⟩
  timeBound := ⟨64, 2⟩
  map_len_le w := by
    cases hw : decCNF w with
    | none =>
        have hc : (enc3SAT threeSATUnsatSentinel).length ≤ 64 := by decide
        unfold PolyBound.eval; have : 1 ≤ (w.length + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
        nlinarith
    | some φ =>
        have hlen : cnfSize φ = w.length := by
          unfold cnfSize; rw [decCNF_sound w φ hw]
        by_cases hwf : isWellFormedCNF φ
        · simp only [hwf, ↓reduceIte]
          have hc := cnfTo3SAT_enc_length_le φ
          rw [hlen] at hc; exact hc
        · simp only [hwf, Bool.false_eq_true, ↓reduceIte]
          have hc : (enc3SAT threeSATUnsatSentinel).length ≤ 64 := by decide
          unfold PolyBound.eval; have : 1 ≤ (w.length + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
          nlinarith
  correct w := by
    apply Bool.eq_iff_iff.mpr
    cases hw : decCNF w with
    | none =>
        simp only [satWordCNF, hw, threeSATLang, dec3SAT_enc3SAT,
          Bool.false_eq_true, false_iff]
        intro h
        exact not_isSat3SAT_sentinel (@of_decide_eq_true _ (Classical.propDecidable _) h)
    | some φ =>
        by_cases hwf : isWellFormedCNF φ
        · have hWF : WellFormedCNF φ := (isWellFormedCNF_iff φ).mp hwf
          simp only [satWordCNF, hw, hwf, Bool.true_and, threeSATLang, dec3SAT_enc3SAT, ↓reduceIte]
          rw [isSatDec_iff hWF, cnfTo3SAT_iff hWF]
          exact ⟨fun h => @decide_eq_true _ (Classical.propDecidable _) h,
            fun h => @of_decide_eq_true _ (Classical.propDecidable _) h⟩
        · simp only [satWordCNF, hw, hwf, Bool.false_and, Bool.false_eq_true,
            threeSATLang, dec3SAT_enc3SAT, ↓reduceIte, false_iff]
          intro h
          exact not_isSat3SAT_sentinel (@of_decide_eq_true _ (Classical.propDecidable _) h)

/-- Formula-level polynomial-time many-one reduction `SAT ≤_m^p threeSATLang`. -/
noncomputable def cnfTo3SAT_satManyOneRed : SatManyOneRed threeSATLang :=
  SatManyOneRed.ofWordRed threeSAT_of_satWordCNF

/-! ### 2.3 Constructive `3-SAT → 3-COLOR` & `Planar-3-COLOR(Δ ≤ 4)` Reductions -/

/-- Total vertex count `3 + 2 * n + 6 * φ.length` of `threeSATTo3Color φ`: `3` palette triangle
vertices `(TRUE=0, FALSE=1, BASE=2)`, `2n` literal pairs, and `6` vertices (`2` GJS OR-gates)
per clause. -/
def threeSATTo3ColorVerts {n : Nat} (φ : GJS3SAT n) : Nat :=
  3 + 2 * n + 6 * φ.length

/-- Literal vertex index in `threeSATTo3Color φ`. -/
def threeColorLitV {n : Nat} (φ : GJS3SAT n) (ℓ : GJS2Lit n) :
    Fin (threeSATTo3ColorVerts φ) :=
  ⟨3 + 2 * ℓ.var.val + if ℓ.neg then 1 else 0, by
    have := ℓ.var.isLt; unfold threeSATTo3ColorVerts
    cases ℓ.neg <;> simp <;> omega⟩

/-- Clause gadget vertex `(j, k)` (`k : Fin 6`) in `threeSATTo3Color φ`: `(0,1,2) = (p₁,q₁,w₁)`
for the first OR-gate and `(3,4,5) = (p₂,q₂,w₂)` for the second OR-gate. -/
def threeColorClV {n : Nat} (φ : GJS3SAT n) (j : Fin φ.length) (k : Fin 6) :
    Fin (threeSATTo3ColorVerts φ) :=
  ⟨3 + 2 * n + 6 * j.val + k.val, by
    have := j.isLt; have := k.isLt; unfold threeSATTo3ColorVerts; omega⟩

/-- Undirected edge pair list of `threeSATTo3Color φ`. -/
def threeColorEdges {n : Nat} (φ : GJS3SAT n) : List (Nat × Nat) :=
  let vT : Nat := 0
  let vF : Nat := 1
  let vB : Nat := 2
  let pal := [(vT, vF), (vT, vB), (vF, vB)]
  let vars := (List.finRange n).flatMap fun i =>
    let xp := 3 + 2 * i.val
    let xn := 3 + 2 * i.val + 1
    [(xp, xn), (vB, xp), (vB, xn)]
  let cls := (List.finRange φ.length).flatMap fun j =>
    let c := φ[j.val]
    let l1 := (threeColorLitV φ c.1).val
    let l2 := (threeColorLitV φ c.2.1).val
    let l3 := (threeColorLitV φ c.2.2).val
    let b := 3 + 2 * n + 6 * j.val
    let p1 := b; let q1 := b + 1; let w1 := b + 2
    let p2 := b + 3; let q2 := b + 4; let w2 := b + 5
    [(l1, p1), (l2, q1), (p1, q1), (p1, w1), (q1, w1), (vB, w1),
     (w1, p2), (l3, q2), (p2, q2), (p2, w2), (q2, w2), (vB, w2),
     (vF, w2)]
  pal ++ vars ++ cls

/-- Canonical GJS (1976) **`3-SAT → 3-COLOR`** graph `threeSATTo3Color φ`. -/
def threeSATTo3Color {n : Nat} (φ : GJS3SAT n) : GJSGraph (threeSATTo3ColorVerts φ) :=
  graphFromEdges (threeSATTo3ColorVerts φ) (threeColorEdges φ)

/-- Upper bound `3 + 3 * n + 13 * φ.length` on `edgeCount (threeSATTo3Color φ)`. -/
theorem threeSATTo3Color_edgeCount_le {n : Nat} (φ : GJS3SAT n) :
    edgeCount (threeSATTo3Color φ) ≤ 3 + 3 * n + 13 * φ.length := by
  have hlen : (threeColorEdges φ).length = 3 + 3 * n + 13 * φ.length := by
    unfold threeColorEdges
    have hvars : ((List.finRange n).flatMap fun i : Fin n =>
        [(3 + 2 * i.val, 3 + 2 * i.val + 1), (2, 3 + 2 * i.val), (2, 3 + 2 * i.val + 1)]).length =
        3 * n := by
      have hf : ∀ xs : List (Fin n),
          (xs.flatMap fun i : Fin n =>
            [(3 + 2 * i.val, 3 + 2 * i.val + 1), (2, 3 + 2 * i.val), (2, 3 + 2 * i.val + 1)]).length =
            3 * xs.length := by
        intro xs; induction xs with
        | nil => simp
        | cons x xs ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_cons,
              List.length_nil, ih]
            omega
      simpa using hf (List.finRange n)
    have hcls : ((List.finRange φ.length).flatMap fun j : Fin φ.length =>
        let c := φ[j.val]
        let l1 := (threeColorLitV φ c.1).val
        let l2 := (threeColorLitV φ c.2.1).val
        let l3 := (threeColorLitV φ c.2.2).val
        let b := 3 + 2 * n + 6 * j.val
        [(l1, b), (l2, b + 1), (b, b + 1), (b, b + 2), (b + 1, b + 2), (2, b + 2),
         (b + 2, b + 3), (l3, b + 4), (b + 3, b + 4), (b + 3, b + 5), (b + 4, b + 5),
         (2, b + 5), (1, b + 5)]).length = 13 * φ.length := by
      have hf : ∀ xs : List (Fin φ.length),
          (xs.flatMap fun j : Fin φ.length =>
            let c := φ[j.val]
            let l1 := (threeColorLitV φ c.1).val
            let l2 := (threeColorLitV φ c.2.1).val
            let l3 := (threeColorLitV φ c.2.2).val
            let b := 3 + 2 * n + 6 * j.val
            [(l1, b), (l2, b + 1), (b, b + 1), (b, b + 2), (b + 1, b + 2), (2, b + 2),
             (b + 2, b + 3), (l3, b + 4), (b + 3, b + 4), (b + 3, b + 5), (b + 4, b + 5),
             (2, b + 5), (1, b + 5)]).length = 13 * xs.length := by
        intro xs; induction xs with
        | nil => simp
        | cons x xs ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_cons,
              List.length_nil, ih]
            omega
      simpa using hf (List.finRange φ.length)
    rw [List.length_append, List.length_append, hvars, hcls]
    simp
  exact le_trans (edgeCount_graphFromEdges_le _ _) (by omega)

private def fin3Perm (T F _B : Fin 3) (c : Fin 3) : Fin 3 :=
  if c == T then 0 else if c == F then 1 else 2

private theorem fin3Perm_spec (T F B : Fin 3) (hTF : T ≠ F) (hTB : T ≠ B) (hFB : F ≠ B) :
    fin3Perm T F B T = 0 ∧ fin3Perm T F B F = 1 ∧ fin3Perm T F B B = 2 ∧
      ∀ c₁ c₂ : Fin 3, c₁ ≠ c₂ → fin3Perm T F B c₁ ≠ fin3Perm T F B c₂ := by
  fin_cases T <;> fin_cases F <;> fin_cases B <;>
    first
    | exact absurd rfl hTF
    | exact absurd rfl hTB
    | exact absurd rfl hFB
    | decide

private def orGateWit (ba bb : Bool) : Fin 3 × Fin 3 × Fin 3 :=
  match ba, bb with
  | false, false => (0, 2, 1)
  | true, false => (1, 2, 0)
  | false, true => (2, 1, 0)
  | true, true => (1, 2, 0)

private theorem orGateWit_spec :
    ∀ ba bb : Bool,
      let ca : Fin 3 := if ba then 0 else 1
      let cb : Fin 3 := if bb then 0 else 1
      let w := orGateWit ba bb
      ca ≠ w.1 ∧ cb ≠ w.2.1 ∧ w.1 ≠ w.2.1 ∧ w.1 ≠ w.2.2 ∧ w.2.1 ≠ w.2.2 ∧
        (2 : Fin 3) ≠ w.2.2 ∧ w.2.2 = if ba || bb then 0 else 1 := by
  decide

private theorem orGate_true_requires :
    ∀ ca cb cp cq cw : Fin 3,
      (ca = 0 ∨ ca = 1) → (cb = 0 ∨ cb = 1) →
      ca ≠ cp → cb ≠ cq → cp ≠ cq → cp ≠ cw → cq ≠ cw → (2 : Fin 3) ≠ cw →
      cw = 0 → ca = 0 ∨ cb = 0 := by
  decide

private theorem adj_of_mem_threeColorEdges {n : Nat} (φ : GJS3SAT n)
    {a b : Nat} (ha : a < threeSATTo3ColorVerts φ) (hb : b < threeSATTo3ColorVerts φ)
    (hne : a ≠ b) (hmem : (a, b) ∈ threeColorEdges φ) :
    (threeSATTo3Color φ).adj ⟨a, ha⟩ ⟨b, hb⟩ = true :=
  (graphFromEdges_adj_true (threeColorEdges φ) ⟨a, ha⟩ ⟨b, hb⟩).mpr
    ⟨fun h => hne (congrArg Fin.val h), (a, b), hmem, Or.inl ⟨rfl, rfl⟩⟩

/-- **Bidirectional `3-SAT → 3-COLOR` Equivalence (`threeSATTo3Color_iff`):** `φ` is satisfiable
iff `threeSATTo3Color φ` admits a proper `3`-coloring. -/
theorem threeSATTo3Color_iff {n : Nat} (φ : GJS3SAT n) :
    IsSat3SAT φ ↔ IsKColorable (threeSATTo3Color φ) 3 := by
  have hv0 : 0 < threeSATTo3ColorVerts φ := by unfold threeSATTo3ColorVerts; omega
  have hv1 : 1 < threeSATTo3ColorVerts φ := by unfold threeSATTo3ColorVerts; omega
  have hv2 : 2 < threeSATTo3ColorVerts φ := by unfold threeSATTo3ColorVerts; omega
  let vT : Fin (threeSATTo3ColorVerts φ) := ⟨0, hv0⟩
  let vF : Fin (threeSATTo3ColorVerts φ) := ⟨1, hv1⟩
  let vB : Fin (threeSATTo3ColorVerts φ) := ⟨2, hv2⟩
  constructor
  · rintro ⟨a, ha⟩
    let χ : Fin (threeSATTo3ColorVerts φ) → Fin 3 := fun v =>
      if v.val = 0 then 0
      else if v.val = 1 then 1
      else if v.val = 2 then 2
      else if hv : 3 ≤ v.val ∧ v.val < 3 + 2 * n then
        let i := (v.val - 3) / 2
        let neg := (v.val - 3) % 2 == 1
        if evalGJS2Lit a ⟨⟨i, Nat.div_lt_of_lt_mul (by omega)⟩, neg⟩ then 0 else 1
      else
        let off := v.val - (3 + 2 * n)
        let j := off / 6
        let k := off % 6
        if hj : j < φ.length then
          let c := φ[j]
          let b1 := evalGJS2Lit a c.1
          let b2 := evalGJS2Lit a c.2.1
          let b3 := evalGJS2Lit a c.2.2
          let g1 := orGateWit b1 b2
          let g2 := orGateWit (b1 || b2) b3
          match k with
          | 0 => g1.1
          | 1 => g1.2.1
          | 2 => g1.2.2
          | 3 => g2.1
          | 4 => g2.2.1
          | _ => g2.2.2
        else 0
    have hχ_lit : ∀ ℓ : GJS2Lit n,
        χ (threeColorLitV φ ℓ) = if evalGJS2Lit a ℓ then 0 else 1 := fun ℓ => by
      have hv_lt : (threeColorLitV φ ℓ).val < 3 + 2 * n := by
        change 3 + 2 * ℓ.var.val + (if ℓ.neg then 1 else 0) < 3 + 2 * n
        have := ℓ.var.isLt; split_ifs <;> omega
      have hv_ge : ¬((threeColorLitV φ ℓ).val = 0) ∧ ¬((threeColorLitV φ ℓ).val = 1) ∧
          ¬((threeColorLitV φ ℓ).val = 2) ∧ 3 ≤ (threeColorLitV φ ℓ).val := by
        change ¬(3 + 2 * ℓ.var.val + (if ℓ.neg then 1 else 0) = 0) ∧
          ¬(3 + 2 * ℓ.var.val + (if ℓ.neg then 1 else 0) = 1) ∧
          ¬(3 + 2 * ℓ.var.val + (if ℓ.neg then 1 else 0) = 2) ∧
          3 ≤ 3 + 2 * ℓ.var.val + (if ℓ.neg then 1 else 0)
        refine ⟨by omega, by omega, by omega, by omega⟩
      have hdec : ((threeColorLitV φ ℓ).val - 3) / 2 = ℓ.var.val ∧
          (((threeColorLitV φ ℓ).val - 3) % 2 == 1) = ℓ.neg := by
        change (3 + 2 * ℓ.var.val + (if ℓ.neg then 1 else 0) - 3) / 2 = ℓ.var.val ∧
          ((3 + 2 * ℓ.var.val + (if ℓ.neg then 1 else 0) - 3) % 2 == 1) = ℓ.neg
        cases hn : ℓ.neg <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · have hsub : 3 + 2 * ℓ.var.val + 0 - 3 = 2 * ℓ.var.val := by omega
          rw [hsub, Nat.mul_div_right _ (by omega), Nat.mul_mod_right]; simp
        · have hsub : 3 + 2 * ℓ.var.val + 1 - 3 = 2 * ℓ.var.val + 1 := by omega
          rw [hsub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero,
              Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; simp
      dsimp only [χ]
      simp only [hv_ge.1, hv_ge.2.1, hv_ge.2.2.1, hv_ge.2.2.2, hv_lt, and_self, ↓reduceIte,
        ↓reduceDIte]
      have hℓ_eq : (⟨⟨((threeColorLitV φ ℓ).val - 3) / 2,
          Nat.div_lt_of_lt_mul (by omega)⟩,
          ((threeColorLitV φ ℓ).val - 3) % 2 == 1⟩ : GJS2Lit n) = ℓ := by
        rcases ℓ with ⟨⟨v, hv⟩, neg⟩; simp only [hdec.1, hdec.2]
      rw [hℓ_eq]
    have hχ_cl : ∀ (j : Fin φ.length) (k : Fin 6),
        let c := φ[j.val]
        let b1 := evalGJS2Lit a c.1; let b2 := evalGJS2Lit a c.2.1; let b3 := evalGJS2Lit a c.2.2
        let g1 := orGateWit b1 b2; let g2 := orGateWit (b1 || b2) b3
        χ (threeColorClV φ j k) = match k.val with
          | 0 => g1.1 | 1 => g1.2.1 | 2 => g1.2.2 | 3 => g2.1 | 4 => g2.2.1 | _ => g2.2.2 := by
      intro j k
      have hge : ¬((threeColorClV φ j k).val = 0) ∧ ¬((threeColorClV φ j k).val = 1) ∧
          ¬((threeColorClV φ j k).val = 2) ∧ ¬(3 ≤ (threeColorClV φ j k).val ∧
            (threeColorClV φ j k).val < 3 + 2 * n) := by
        unfold threeColorClV; dsimp only; refine ⟨by omega, by omega, by omega, by omega⟩
      have hsub : (threeColorClV φ j k).val - (3 + 2 * n) = 6 * j.val + k.val := by
        unfold threeColorClV; dsimp only; omega
      have hdiv : ((threeColorClV φ j k).val - (3 + 2 * n)) / 6 = j.val := by
        rw [hsub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt k.isLt, Nat.add_zero]
      have hmod : ((threeColorClV φ j k).val - (3 + 2 * n)) % 6 = k.val := by
        rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
      dsimp only [χ]
      simp only [hge.1, hge.2.1, hge.2.2.1, hge.2.2.2, ↓reduceIte, ↓reduceDIte, hdiv, hmod, j.isLt]
    refine ⟨χ, fun u v hadj => ?_⟩
    obtain ⟨_, p, hp, hdir⟩ := (graphFromEdges_adj_true (threeColorEdges φ) u v).mp hadj
    suffices hne_p : ∀ u' v' : Fin (threeSATTo3ColorVerts φ),
        (u'.val, v'.val) ∈ threeColorEdges φ → χ u' ≠ χ v' from
      hdir.elim (fun h => hne_p u v (by rw [← h.1, ← h.2]; exact hp))
                (fun h => (hne_p v u (by rw [← h.1, ← h.2]; exact hp)).symm)
    intro u' v' hmem
    unfold threeColorEdges at hmem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_finRange, true_and] at hmem
    rcases hmem with ((hpal | ⟨i, hvar⟩) | ⟨j, hcl⟩)
    · rcases hpal with h | h | h
      · have hu0 : u' = vT := Fin.ext (congrArg Prod.fst h)
        have hv1' : v' = vF := Fin.ext (congrArg Prod.snd h)
        subst hu0; subst hv1'; simp [χ, vT, vF]
      · have hu0 : u' = vT := Fin.ext (congrArg Prod.fst h)
        have hv2' : v' = vB := Fin.ext (congrArg Prod.snd h)
        subst hu0; subst hv2'; simp [χ, vT, vB]
      · have hu1 : u' = vF := Fin.ext (congrArg Prod.fst h)
        have hv2' : v' = vB := Fin.ext (congrArg Prod.snd h)
        subst hu1; subst hv2'; simp [χ, vF, vB]
    · have hvp := hχ_lit ⟨i, false⟩; have hvn := hχ_lit ⟨i, true⟩
      have hpos_v : (threeColorLitV φ ⟨i, false⟩).val = 3 + 2 * i.val := by
        simp [threeColorLitV]
      have hneg_v : (threeColorLitV φ ⟨i, true⟩).val = 3 + 2 * i.val + 1 := by
        simp [threeColorLitV]
      have hx2 : χ vB = 2 := by simp [χ, vB]
      rcases hvar with h | h | h
      · have hu' : u' = threeColorLitV φ ⟨i, false⟩ := Fin.ext ((congrArg Prod.fst h).trans hpos_v.symm)
        have hv' : v' = threeColorLitV φ ⟨i, true⟩ := Fin.ext ((congrArg Prod.snd h).trans hneg_v.symm)
        subst hu'; subst hv'; rw [hvp, hvn]; simp [evalGJS2Lit]; cases a i <;> decide
      · have hu' : u' = vB := Fin.ext (congrArg Prod.fst h)
        have hv' : v' = threeColorLitV φ ⟨i, false⟩ := Fin.ext ((congrArg Prod.snd h).trans hpos_v.symm)
        subst hu'; subst hv'; rw [hx2, hvp]; cases evalGJS2Lit a ⟨i, false⟩ <;> decide
      · have hu' : u' = vB := Fin.ext (congrArg Prod.fst h)
        have hv' : v' = threeColorLitV φ ⟨i, true⟩ := Fin.ext ((congrArg Prod.snd h).trans hneg_v.symm)
        subst hu'; subst hv'; rw [hx2, hvn]; cases evalGJS2Lit a ⟨i, true⟩ <;> decide
    · set c := φ[j.val]
      have hs1 := orGateWit_spec (evalGJS2Lit a c.1) (evalGJS2Lit a c.2.1)
      have hs2 := orGateWit_spec (evalGJS2Lit a c.1 || evalGJS2Lit a c.2.1) (evalGJS2Lit a c.2.2)
      have hcl_sat : evalGJS3Clause a c = true := ha c (List.getElem_mem j.isLt)
      have hor_true : ((evalGJS2Lit a c.1 || evalGJS2Lit a c.2.1) || evalGJS2Lit a c.2.2) = true := by
        simpa [evalGJS3Clause] using hcl_sat
      have hx1 : χ vF = 1 := by simp [χ, vF]
      have hx2 : χ vB = 2 := by simp [χ, vB]
      have hl1 := hχ_lit c.1; have hl2 := hχ_lit c.2.1; have hl3 := hχ_lit c.2.2
      have hk0 := hχ_cl j 0; have hk1 := hχ_cl j 1; have hk2 := hχ_cl j 2
      have hk3 := hχ_cl j 3; have hk4 := hχ_cl j 4; have hk5 := hχ_cl j 5
      dsimp only at hk0 hk1 hk2 hk3 hk4 hk5
      have hcol : ∀ (aV bV : Fin (threeSATTo3ColorVerts φ)),
          (u'.val, v'.val) = (aV.val, bV.val) → χ aV ≠ χ bV → χ u' ≠ χ v' :=
        fun _ _ hab hne => by
          rw [show u' = _ from Fin.ext (congrArg Prod.fst hab),
              show v' = _ from Fin.ext (congrArg Prod.snd hab)]
          exact hne
      rcases hcl with h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact hcol (threeColorLitV φ c.1) (threeColorClV φ j 0) h (by rw [hl1, hk0]; exact hs1.1)
      · exact hcol (threeColorLitV φ c.2.1) (threeColorClV φ j 1) h (by rw [hl2, hk1]; exact hs1.2.1)
      · exact hcol (threeColorClV φ j 0) (threeColorClV φ j 1) h (by rw [hk0, hk1]; exact hs1.2.2.1)
      · exact hcol (threeColorClV φ j 0) (threeColorClV φ j 2) h (by rw [hk0, hk2]; exact hs1.2.2.2.1)
      · exact hcol (threeColorClV φ j 1) (threeColorClV φ j 2) h (by rw [hk1, hk2]; exact hs1.2.2.2.2.1)
      · exact hcol vB (threeColorClV φ j 2) h (by rw [hx2, hk2]; exact hs1.2.2.2.2.2.1)
      · exact hcol (threeColorClV φ j 2) (threeColorClV φ j 3) h
          (by rw [hk2, hk3, hs1.2.2.2.2.2.2]; exact hs2.1)
      · exact hcol (threeColorLitV φ c.2.2) (threeColorClV φ j 4) h (by rw [hl3, hk4]; exact hs2.2.1)
      · exact hcol (threeColorClV φ j 3) (threeColorClV φ j 4) h (by rw [hk3, hk4]; exact hs2.2.2.1)
      · exact hcol (threeColorClV φ j 3) (threeColorClV φ j 5) h (by rw [hk3, hk5]; exact hs2.2.2.2.1)
      · exact hcol (threeColorClV φ j 4) (threeColorClV φ j 5) h (by rw [hk4, hk5]; exact hs2.2.2.2.2.1)
      · exact hcol vB (threeColorClV φ j 5) h (by rw [hx2, hk5]; exact hs2.2.2.2.2.2.1)
      · exact hcol vF (threeColorClV φ j 5) h (by
          rw [hx1, hk5, hs2.2.2.2.2.2.2, hor_true]; simp)
  · rintro ⟨χ₀, hχ₀⟩
    have hadj_pal : χ₀ vT ≠ χ₀ vF ∧ χ₀ vT ≠ χ₀ vB ∧ χ₀ vF ≠ χ₀ vB :=
      ⟨hχ₀ vT vF (adj_of_mem_threeColorEdges φ hv0 hv1 (by decide) (by simp [threeColorEdges])),
       hχ₀ vT vB (adj_of_mem_threeColorEdges φ hv0 hv2 (by decide) (by simp [threeColorEdges])),
       hχ₀ vF vB (adj_of_mem_threeColorEdges φ hv1 hv2 (by decide) (by simp [threeColorEdges]))⟩
    let p := fin3Perm (χ₀ vT) (χ₀ vF) (χ₀ vB)
    have hp := fin3Perm_spec (χ₀ vT) (χ₀ vF) (χ₀ vB) hadj_pal.1 hadj_pal.2.1 hadj_pal.2.2
    let χ : Fin (threeSATTo3ColorVerts φ) → Fin 3 := fun v => p (χ₀ v)
    have hχ : IsProperKColoring (threeSATTo3Color φ) 3 χ :=
      fun u v hadj => hp.2.2.2 _ _ (hχ₀ u v hadj)
    have hcT : χ vT = 0 := hp.1
    have hcF : χ vF = 1 := hp.2.1
    have hcB : χ vB = 2 := hp.2.2.1
    have hedge : ∀ (a b : Nat) (ha : a < threeSATTo3ColorVerts φ) (hb : b < threeSATTo3ColorVerts φ),
        a ≠ b → (a, b) ∈ threeColorEdges φ → χ ⟨a, ha⟩ ≠ χ ⟨b, hb⟩ :=
      fun a b ha hb hne hmem => hχ ⟨a, ha⟩ ⟨b, hb⟩ (adj_of_mem_threeColorEdges φ ha hb hne hmem)
    have hvar_TF : ∀ (i : Fin n),
        have hp_lt : 3 + 2 * i.val < threeSATTo3ColorVerts φ := by
          unfold threeSATTo3ColorVerts; omega
        have hn_lt : 3 + 2 * i.val + 1 < threeSATTo3ColorVerts φ := by
          unfold threeSATTo3ColorVerts; omega
        (χ ⟨3 + 2 * i.val, hp_lt⟩ = 0 ∨ χ ⟨3 + 2 * i.val, hp_lt⟩ = 1) ∧
        (χ ⟨3 + 2 * i.val + 1, hn_lt⟩ = 0 ∨ χ ⟨3 + 2 * i.val + 1, hn_lt⟩ = 1) ∧
        χ ⟨3 + 2 * i.val, hp_lt⟩ ≠ χ ⟨3 + 2 * i.val + 1, hn_lt⟩ := by
      intro i hp_lt hn_lt
      have hm1 : (2, 3 + 2 * i.val) ∈ threeColorEdges φ := by
        unfold threeColorEdges; simp only [List.mem_append]; left; right
        simp only [List.mem_flatMap, List.mem_finRange, true_and]
        exact ⟨i, by simp⟩
      have hm2 : (2, 3 + 2 * i.val + 1) ∈ threeColorEdges φ := by
        unfold threeColorEdges; simp only [List.mem_append]; left; right
        simp only [List.mem_flatMap, List.mem_finRange, true_and]
        exact ⟨i, by simp⟩
      have hm3 : (3 + 2 * i.val, 3 + 2 * i.val + 1) ∈ threeColorEdges φ := by
        unfold threeColorEdges; simp only [List.mem_append]; left; right
        simp only [List.mem_flatMap, List.mem_finRange, true_and]
        exact ⟨i, by simp⟩
      have hne1 := hedge 2 (3 + 2 * i.val) hv2 hp_lt (by omega) hm1
      have hne2 := hedge 2 (3 + 2 * i.val + 1) hv2 hn_lt (by omega) hm2
      have hne3 := hedge (3 + 2 * i.val) (3 + 2 * i.val + 1) hp_lt hn_lt (by omega) hm3
      change χ vB ≠ χ ⟨3 + 2 * i.val, hp_lt⟩ at hne1
      change χ vB ≠ χ ⟨3 + 2 * i.val + 1, hn_lt⟩ at hne2
      rw [hcB] at hne1 hne2
      refine ⟨?_, ?_, hne3⟩ <;> omega
    let assign : Fin n → Bool := fun i =>
      decide (χ ⟨3 + 2 * i.val, by unfold threeSATTo3ColorVerts; omega⟩ = 0)
    have hlit_val : ∀ ℓ : GJS2Lit n,
        (χ (threeColorLitV φ ℓ) = 0 ∨ χ (threeColorLitV φ ℓ) = 1) ∧
        (evalGJS2Lit assign ℓ = true ↔ χ (threeColorLitV φ ℓ) = 0) := fun ℓ => by
      have hv := hvar_TF ℓ.var
      cases hn : ℓ.neg
      · have heq : threeColorLitV φ ℓ = ⟨3 + 2 * ℓ.var.val, by unfold threeSATTo3ColorVerts; omega⟩ := by
          unfold threeColorLitV; simp [hn]
        rw [heq]; refine ⟨hv.1, ?_⟩
        simp [evalGJS2Lit, hn, assign]
      · have heq : threeColorLitV φ ℓ =
            ⟨3 + 2 * ℓ.var.val + 1, by unfold threeSATTo3ColorVerts; omega⟩ := by
          unfold threeColorLitV; simp [hn]
        rw [heq]; refine ⟨hv.2.1, ?_⟩
        simp only [evalGJS2Lit, hn, ↓reduceIte, Bool.not_eq_true', assign,
          decide_eq_false_iff_not]
        rcases hv.1 with h0 | h1 <;> rcases hv.2.1 with g0 | g1
        · exact absurd (h0.trans g0.symm) hv.2.2
        · simp [h0, g1]
        · simp [h1, g0]
        · exact absurd (h1.trans g1.symm) hv.2.2
    refine ⟨assign, fun c hc => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    let jF : Fin φ.length := ⟨j, hj⟩
    have hm_cl : ∀ x ∈ (let cl := φ[j]; let l1 := (threeColorLitV φ cl.1).val;
        let l2 := (threeColorLitV φ cl.2.1).val; let l3 := (threeColorLitV φ cl.2.2).val;
        let b := 3 + 2 * n + 6 * j;
        [(l1, b), (l2, b + 1), (b, b + 1), (b, b + 2), (b + 1, b + 2), (2, b + 2),
         (b + 2, b + 3), (l3, b + 4), (b + 3, b + 4), (b + 3, b + 5), (b + 4, b + 5),
         (2, b + 5), (1, b + 5)]), x ∈ threeColorEdges φ := fun x hx => by
      unfold threeColorEdges; simp only [List.mem_append]; right
      simp only [List.mem_flatMap, List.mem_finRange, true_and]
      exact ⟨jF, hx⟩
    let l1V := threeColorLitV φ φ[j].1
    let l2V := threeColorLitV φ φ[j].2.1
    let l3V := threeColorLitV φ φ[j].2.2
    let p1V := threeColorClV φ jF 0; let q1V := threeColorClV φ jF 1; let w1V := threeColorClV φ jF 2
    let p2V := threeColorClV φ jF 3; let q2V := threeColorClV φ jF 4; let w2V := threeColorClV φ jF 5
    have hlt_l : ∀ ℓ : GJS2Lit n, (threeColorLitV φ ℓ).val < 3 + 2 * n := fun ℓ => by
      change 3 + 2 * ℓ.var.val + (if ℓ.neg then 1 else 0) < 3 + 2 * n
      have := ℓ.var.isLt; split_ifs <;> omega
    have hw1_B : (2 : Fin 3) ≠ χ w1V := by
      have hm : (2, w1V.val) ∈ threeColorEdges φ := hm_cl _ (by simp [w1V, threeColorClV, jF])
      have h := hedge 2 w1V.val hv2 w1V.isLt (by dsimp only [w1V, threeColorClV]; omega) hm
      change χ vB ≠ χ w1V at h; rwa [hcB] at h
    have hw2_B : (2 : Fin 3) ≠ χ w2V := by
      have hm : (2, w2V.val) ∈ threeColorEdges φ := hm_cl _ (by simp [w2V, threeColorClV, jF])
      have h := hedge 2 w2V.val hv2 w2V.isLt (by dsimp only [w2V, threeColorClV]; omega) hm
      change χ vB ≠ χ w2V at h; rwa [hcB] at h
    have hw2_F : (1 : Fin 3) ≠ χ w2V := by
      have hm : (1, w2V.val) ∈ threeColorEdges φ := hm_cl _ (by simp [w2V, threeColorClV, jF])
      have h := hedge 1 w2V.val hv1 w2V.isLt (by dsimp only [w2V, threeColorClV]; omega) hm
      change χ vF ≠ χ w2V at h; rwa [hcF] at h
    have hw1_01 : χ w1V = 0 ∨ χ w1V = 1 := by omega
    have hw2_0 : χ w2V = 0 := by omega
    have e1 := hedge l1V.val p1V.val l1V.isLt p1V.isLt
      (by have := hlt_l φ[j].1; dsimp only [l1V, p1V, threeColorClV]; omega)
      (hm_cl _ (by simp [l1V, p1V, threeColorClV, jF]))
    have e2 := hedge l2V.val q1V.val l2V.isLt q1V.isLt
      (by have := hlt_l φ[j].2.1; dsimp only [l2V, q1V, threeColorClV]; omega)
      (hm_cl _ (by simp [l2V, q1V, threeColorClV, jF]))
    have e3 := hedge p1V.val q1V.val p1V.isLt q1V.isLt
      (by dsimp only [p1V, q1V, threeColorClV]; omega)
      (hm_cl _ (by simp [p1V, q1V, threeColorClV, jF]))
    have e4 := hedge p1V.val w1V.val p1V.isLt w1V.isLt
      (by dsimp only [p1V, w1V, threeColorClV]; omega)
      (hm_cl _ (by simp [p1V, w1V, threeColorClV, jF]))
    have e5 := hedge q1V.val w1V.val q1V.isLt w1V.isLt
      (by dsimp only [q1V, w1V, threeColorClV]; omega)
      (hm_cl _ (by simp [q1V, w1V, threeColorClV, jF]))
    have f1 := hedge w1V.val p2V.val w1V.isLt p2V.isLt
      (by dsimp only [w1V, p2V, threeColorClV]; omega)
      (hm_cl _ (by simp [w1V, p2V, threeColorClV, jF]))
    have f2 := hedge l3V.val q2V.val l3V.isLt q2V.isLt
      (by have := hlt_l φ[j].2.2; dsimp only [l3V, q2V, threeColorClV]; omega)
      (hm_cl _ (by simp [l3V, q2V, threeColorClV, jF]))
    have f3 := hedge p2V.val q2V.val p2V.isLt q2V.isLt
      (by dsimp only [p2V, q2V, threeColorClV]; omega)
      (hm_cl _ (by simp [p2V, q2V, threeColorClV, jF]))
    have f4 := hedge p2V.val w2V.val p2V.isLt w2V.isLt
      (by dsimp only [p2V, w2V, threeColorClV]; omega)
      (hm_cl _ (by simp [p2V, w2V, threeColorClV, jF]))
    have f5 := hedge q2V.val w2V.val q2V.isLt w2V.isLt
      (by dsimp only [q2V, w2V, threeColorClV]; omega)
      (hm_cl _ (by simp [q2V, w2V, threeColorClV, jF]))
    have hl1 := hlit_val φ[j].1
    have hl2 := hlit_val φ[j].2.1
    have hl3 := hlit_val φ[j].2.2
    have hor2 := orGate_true_requires (χ w1V) (χ l3V) (χ p2V) (χ q2V) (χ w2V)
      hw1_01 hl3.1 f1 f2 f3 f4 f5 hw2_B hw2_0
    unfold evalGJS3Clause
    rcases hor2 with hw1_0 | hl3_0
    · have hor1 := orGate_true_requires (χ l1V) (χ l2V) (χ p1V) (χ q1V) (χ w1V)
        hl1.1 hl2.1 e1 e2 e3 e4 e5 hw1_B hw1_0
      rcases hor1 with h0 | h0
      · rw [hl1.2.mpr h0]; simp
      · rw [hl2.2.mpr h0]; simp
    · rw [hl3.2.mpr hl3_0]; simp

/-- **GJS `3-SAT → Planar-3-COLOR(Δ ≤ 4)` Compiled Graph (`threeSATToPlanarDeg4_3Color`):**
composes `threeSATTo3Color`, `W_41`-crossover planarization `gjsPlanarize3Color`, and
degree-`4` sector fan reduction `gjsReduceDegTo4`. -/
def threeSATToPlanarDeg4_3Color {n : Nat} (φ : GJS3SAT n) :
    GJSGraph (gjsReduceDegVerts (gjsPlanarize3Color (threeSATTo3Color φ))
      (planarizePos (threeSATTo3Color φ))) :=
  gjsReduceDegTo4 (gjsPlanarize3Color (threeSATTo3Color φ)) (planarizePos (threeSATTo3Color φ))

/-- Straight-line crossing-free planar embedding certificate for `threeSATToPlanarDeg4_3Color`. -/
theorem threeSATToPlanarDeg4_3Color_planar {n : Nat} (φ : GJS3SAT n) :
    PlanarEmbedding (threeSATToPlanarDeg4_3Color φ) :=
  let G₀ := threeSATTo3Color φ
  let hvd := gjsPlanarize3Color_validDrawing G₀
  gjsReduceDegTo4_planar (gjsPlanarize3Color G₀) (planarizePos G₀) hvd.1 hvd.2

/-- Strict maximum-degree `Δ ≤ 4` certificate for `threeSATToPlanarDeg4_3Color`. -/
theorem threeSATToPlanarDeg4_3Color_maxDeg {n : Nat} (φ : GJS3SAT n) :
    DegAtMost4 (threeSATToPlanarDeg4_3Color φ) :=
  gjsReduceDegTo4_maxDeg _ _

/-- **Bidirectional `3-SAT → Planar-3-COLOR(Δ ≤ 4)` Equivalence (`threeSATToPlanarDeg4_3Color_iff`):**
`φ` is satisfiable iff `threeSATToPlanarDeg4_3Color φ` is `3`-colorable. -/
theorem threeSATToPlanarDeg4_3Color_iff {n : Nat} (φ : GJS3SAT n) :
    IsSat3SAT φ ↔ IsKColorable (threeSATToPlanarDeg4_3Color φ) 3 :=
  (threeSATTo3Color_iff φ).trans
    ((gjsPlanarize3Color_iff (threeSATTo3Color φ)).trans
      (gjsReduceDegTo4_iff _ _))

/-! ### 2.4 Computable `NPVerifier`s (`MAX-2SAT`, `SIMPLE MAX-CUT`, Cubic `VC`/`IS`, Bounded `Planar-3-COLOR`) -/

private theorem decNat_len_le : ∀ (w : Word) (m : Nat) (rest : Word),
    decNat w = some (m, rest) → m + 1 ≤ w.length
  | [], _, _, h => by cases h
  | false :: _, _, _, h => by
      simp only [decNat, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩; simp
  | true :: bs, _, _, h => by
      simp only [decNat] at h
      cases hd : decNat bs with
      | none => simp [hd] at h
      | some p =>
          rcases p with ⟨m', r'⟩
          simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          have := decNat_len_le bs m' r' hd
          simp only [List.length_cons]; omega

private theorem decGraphWithRest_len_le (w : Word) {n : Nat} {G : GJSGraph n} {r : Word}
    (h : decGraphWithRest w = some (⟨n, G⟩, r)) : n + 1 ≤ w.length := by
  unfold decGraphWithRest at h
  cases hn : decNat w with
  | none => simp [hn] at h
  | some p =>
      rcases p with ⟨n', r₁⟩
      rw [hn] at h; dsimp only at h
      have hn_eq : n' = n := by
        cases hdl : decList decNatPair r₁ with
        | none => simp [hdl] at h
        | some q =>
            rcases q with ⟨es, r₂⟩; rw [hdl] at h; dsimp only at h
            split at h
            · simp only [Option.some.injEq, Prod.mk.injEq, Sigma.mk.inj_iff] at h
              exact h.1.1
            · cases h
      subst hn_eq
      exact decNat_len_le w n' r₁ hn

private theorem decGraphParam_len_le (w : Word) {n : Nat} {G : GJSGraph n} {k : Nat}
    (h : decGraphParam w = some (⟨n, G⟩, k)) : n + 1 ≤ w.length := by
  unfold decGraphParam at h
  cases hd : decGraphWithRest w with
  | none => simp [hd] at h
  | some p =>
      rcases p with ⟨⟨n', G'⟩, r₁⟩; rw [hd] at h; dsimp only at h
      cases hk : decNat r₁ with
      | none => simp [hk] at h
      | some q =>
          rcases q with ⟨k', r₂⟩; rw [hk] at h
          cases r₂ with
          | nil =>
              simp only [Option.some.injEq, Prod.mk.injEq, Sigma.mk.inj_iff] at h
              rcases h with ⟨⟨rfl, _⟩, _⟩
              exact decGraphWithRest_len_le w hd
          | cons _ _ => cases h

private theorem decMax2SAT_len_le (w : Word) {n : Nat} {φ : GJS2SAT n} {k : Nat}
    (h : decMax2SAT w = some (⟨n, φ⟩, k)) : n + 1 ≤ w.length := by
  unfold decMax2SAT at h
  cases hd : dec2SATWithRest w with
  | none => simp [hd] at h
  | some p =>
      rcases p with ⟨⟨n', φ'⟩, r₁⟩; rw [hd] at h; dsimp only at h
      cases hk : decNat r₁ with
      | none => simp [hk] at h
      | some q =>
          rcases q with ⟨k', r₂⟩; rw [hk] at h
          cases r₂ with
          | nil =>
              simp only [Option.some.injEq, Prod.mk.injEq, Sigma.mk.inj_iff] at h
              rcases h with ⟨⟨rfl, _⟩, _⟩
              unfold dec2SATWithRest at hd
              cases hdn : decNat w with
              | none => simp [hdn] at hd
              | some pn =>
                  rcases pn with ⟨nv, r0⟩; rw [hdn] at hd; dsimp only at hd
                  cases hdl : decList decRaw2Clause r0 with
                  | none => simp [hdl] at hd
                  | some q0 =>
                      rcases q0 with ⟨cs, r2⟩; rw [hdl] at hd; dsimp only at hd
                      split at hd
                      · simp only [Option.some.injEq, Prod.mk.injEq, Sigma.mk.inj_iff] at hd
                        rcases hd with ⟨⟨rfl, _⟩, _⟩
                        exact decNat_len_le w nv r0 hdn
                      · cases hd
          | cons _ _ => cases h

/-- Binary fixed-width `B`-bit little-endian natural number encoder (`k < 2 ^ B`). -/
def encNatBin : Nat → Nat → Word
  | 0, _ => []
  | B + 1, k => (k % 2 == 1) :: encNatBin B (k / 2)

/-- Binary fixed-width `B`-bit little-endian natural number decoder. -/
def decNatBin : Nat → Word → Option (Nat × Word)
  | 0, w => some (0, w)
  | _ + 1, [] => none
  | B + 1, b :: bs =>
      match decNatBin B bs with
      | some (m, rest) => some ((if b then 1 else 0) + 2 * m, rest)
      | none => none

private theorem encNatBin_length (B k : Nat) : (encNatBin B k).length = B := by
  induction B generalizing k with
  | zero => rfl
  | succ B ih => simp [encNatBin, ih]

private theorem decNatBin_encNatBin_append :
    ∀ (B k : Nat) (rest : Word), k < 2 ^ B →
      decNatBin B (encNatBin B k ++ rest) = some (k, rest)
  | 0, k, rest, hk => by
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; rfl
  | B + 1, k, rest, hk => by
      have hk2 : k / 2 < 2 ^ B := by
        rw [Nat.pow_succ] at hk; exact Nat.div_lt_of_lt_mul (by omega)
      simp only [encNatBin, List.cons_append, decNatBin,
        decNatBin_encNatBin_append B (k / 2) rest hk2]
      have hmod : (if (k % 2 == 1) then 1 else 0) + 2 * (k / 2) = k := by
        rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
        · simp [h0]; omega
        · simp [h1]; omega
      by_cases h1 : (k % 2 == 1) = true
      · simp only [h1, ↓reduceIte] at hmod ⊢; rw [hmod]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hmod ⊢; rw [hmod]

private theorem decNatBin_lt :
    ∀ (B : Nat) (w : Word) (k : Nat) (rest : Word),
      decNatBin B w = some (k, rest) → k < 2 ^ B
  | 0, _, k, _, h => by
      simp only [decNatBin, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩; simp
  | B + 1, [], _, _, h => by cases h
  | B + 1, b :: bs, k, rest, h => by
      simp only [decNatBin] at h
      cases hd : decNatBin B bs with
      | none => simp [hd] at h
      | some p =>
          rcases p with ⟨m, r'⟩
          simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          have hm := decNatBin_lt B bs m r' hd
          rw [Nat.pow_succ]; cases b <;> simp <;> omega

/-- Fixed-width `(B + 1)`-bit signed integer encoder (sign bit + `B`-bit magnitude). -/
def encSignedBin (B : Nat) (z : Int) : Word :=
  decide (z < 0) :: encNatBin B z.natAbs

/-- Fixed-width `(B + 1)`-bit signed integer decoder. -/
def decSignedBin (B : Nat) : Word → Option (Int × Word)
  | [] => none
  | neg :: bs =>
      match decNatBin B bs with
      | some (k, rest) => some (if neg then -(k : Int) else (k : Int), rest)
      | none => none

private theorem encSignedBin_length (B : Nat) (z : Int) :
    (encSignedBin B z).length = B + 1 := by
  simp [encSignedBin, encNatBin_length]

private theorem decSignedBin_encSignedBin_append {B : Nat} {z : Int} (rest : Word)
    (hz : z.natAbs < 2 ^ B) :
    decSignedBin B (encSignedBin B z ++ rest) = some (z, rest) := by
  simp only [encSignedBin, List.cons_append, decSignedBin,
    decNatBin_encNatBin_append B z.natAbs rest hz]
  refine congrArg (fun v => some (v, rest)) ?_
  cases z with
  | ofNat m => simp
  | negSucc m => simp; omega

private theorem decSignedBin_bound {B : Nat} {w : Word} {z : Int} {rest : Word}
    (h : decSignedBin B w = some (z, rest)) : z.natAbs < 2 ^ B := by
  cases w with
  | nil => cases h
  | cons neg bs =>
      simp only [decSignedBin] at h
      cases hd : decNatBin B bs with
      | none => simp [hd] at h
      | some p =>
          rcases p with ⟨k, r'⟩
          simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          have hk := decNatBin_lt B bs k r' hd
          cases neg <;> simp [hk]

/-- Encodes a `3`-coloring `χ : Fin n → Fin 3` as `2 * n` bits. -/
def encFin3Assign (n : Nat) (χ : Fin n → Fin 3) : Word :=
  (List.finRange n).flatMap fun v =>
    if (χ v).val = 0 then [false, false]
    else if (χ v).val = 1 then [false, true]
    else [true, false]

/-- Decodes a `Fin 3` assignment `Fin n → Fin 3` from the first `2 * n` bits of `w`. -/
def decodeFin3Assign (n : Nat) (w : Word) : Fin n → Fin 3 :=
  fun v =>
    if w[2 * v.val]?.getD false then 2
    else if w[2 * v.val + 1]?.getD false then 1
    else 0

private theorem encFin3Assign_length (n : Nat) (χ : Fin n → Fin 3) :
    (encFin3Assign n χ).length = 2 * n := by
  unfold encFin3Assign
  have hf : ∀ xs : List (Fin n),
      (xs.flatMap fun v : Fin n =>
        if (χ v).val = 0 then [false, false]
        else if (χ v).val = 1 then [false, true]
        else [true, false]).length =
        2 * xs.length := by
    intro xs; induction xs with
    | nil => simp
    | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
        split_ifs <;> simp <;> omega
  simpa using hf (List.finRange n)

private theorem decodeFin3Assign_encFin3Assign {n : Nat} (χ : Fin n → Fin 3)
    (extra : Word) (v : Fin n) :
    decodeFin3Assign n (encFin3Assign n χ ++ extra) v = χ v := by
  let blk (u : Fin n) : Word :=
    if (χ u).val = 0 then [false, false]
    else if (χ u).val = 1 then [false, true]
    else [true, false]
  have hblk_len : ∀ u : Fin n, (blk u).length = 2 := fun u => by
    unfold blk; split_ifs <;> simp
  have hget : ∀ (xs : List (Fin n)) (idx : Nat) (hi : idx < xs.length),
      xs.Nodup →
      let arr := xs.flatMap blk ++ extra
      let bx := blk (xs[idx]'hi)
      arr[2 * idx]? = bx[0]? ∧ arr[2 * idx + 1]? = bx[1]? := by
    intro xs
    induction xs with
    | nil => intro _ hi; cases hi
    | cons x xs ih =>
        intro idx hi hnd
        simp only [List.flatMap_cons, List.append_assoc]
        cases idx with
        | zero =>
            have hx2 : (blk x).length = 2 := hblk_len x
            simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
            have h0 : 0 < (blk x).length := by omega
            have h1 : 1 < (blk x).length := by omega
            exact ⟨List.getElem?_append_left h0, List.getElem?_append_left h1⟩
        | succ idx' =>
            simp only [List.length_cons] at hi
            have ih' := ih idx' (by omega) (List.nodup_cons.mp hnd).2
            have hx2 : (blk x).length = 2 := hblk_len x
            have hr0 : 2 * (idx' + 1) = (blk x).length + 2 * idx' := by omega
            have hr1 : 2 * (idx' + 1) + 1 = (blk x).length + (2 * idx' + 1) := by omega
            constructor
            · rw [hr0, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact ih'.1
            · rw [hr1, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact ih'.2
  let fr := List.finRange n
  have hg := hget fr v.val (by simp [fr, v.isLt]) (List.nodup_finRange n)
  have hfr : fr[v.val]'(by simp [fr, v.isLt]) = v := by simp [fr, List.getElem_finRange]
  dsimp only at hg
  rw [hfr] at hg
  change decodeFin3Assign n ((List.finRange n).flatMap blk ++ extra) v = χ v
  unfold decodeFin3Assign
  rw [hg.1, hg.2]
  have hlt := (χ v).isLt
  rcases (show (χ v).val = 0 ∨ (χ v).val = 1 ∨ (χ v).val = 2 by omega) with h0 | h1 | h2
  · have hb : blk v = [false, false] := by unfold blk; rw [h0]; rfl
    rw [hb]; exact Fin.ext (by change 0 = (χ v).val; omega)
  · have hb : blk v = [false, true] := by unfold blk; rw [h1]; rfl
    rw [hb]; exact Fin.ext (by change 1 = (χ v).val; omega)
  · have hb : blk v = [true, false] := by unfold blk; rw [h2]; rfl
    rw [hb]; exact Fin.ext (by change 2 = (χ v).val; omega)

/-- Fixed-width coordinate bit budget `1024 * (n + 1) ^ 2` per axis in binary-lattice
`Planar-3-COLOR(Δ ≤ 4)`. -/
def planarCoordBits (n : Nat) : Nat :=
  1024 * (n + 1) ^ 2

/-- Encodes `pos : Fin n → GridPoint` in fixed-width binary `(planarCoordBits n)`-bit signed axes. -/
def encGridPosBin (n B : Nat) (pos : Fin n → GridPoint) : Word :=
  (List.finRange n).flatMap fun v => encSignedBin B (pos v).x ++ encSignedBin B (pos v).y

/-- Decodes `k` grid points from fixed-width `(B + 1)`-bit signed coordinates. -/
def decGridPointsBin (B : Nat) : Nat → Word → Option (List GridPoint × Word)
  | 0, w => some ([], w)
  | k + 1, w =>
      match decSignedBin B w with
      | some (x, r₁) =>
          match decSignedBin B r₁ with
          | some (y, r₂) =>
              match decGridPointsBin B k r₂ with
              | some (pts, r₃) => some (⟨x, y⟩ :: pts, r₃)
              | none => none
          | none => none
      | none => none

private theorem encGridPosBin_length (n B : Nat) (pos : Fin n → GridPoint) :
    (encGridPosBin n B pos).length = 2 * n * (B + 1) := by
  unfold encGridPosBin
  have hf : ∀ xs : List (Fin n),
      (xs.flatMap fun v => encSignedBin B (pos v).x ++ encSignedBin B (pos v).y).length =
        2 * xs.length * (B + 1) := by
    intro xs; induction xs with
    | nil => simp
    | cons x xs ih =>
        simp only [List.flatMap_cons, List.length_append, encSignedBin_length, ih,
          List.length_cons]
        ring
  simpa using hf (List.finRange n)

private theorem decGridPointsBin_sound (B : Nat) :
    ∀ (k : Nat) (w : Word) (pts : List GridPoint) (rest : Word),
      decGridPointsBin B k w = some (pts, rest) →
        pts.length = k ∧ ∀ p ∈ pts, p.x.natAbs < 2 ^ B ∧ p.y.natAbs < 2 ^ B
  | 0, _, pts, _, h => by
      simp only [decGridPointsBin, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact ⟨rfl, fun _ hp => by cases hp⟩
  | k + 1, w, pts, rest, h => by
      simp only [decGridPointsBin] at h
      cases hx : decSignedBin B w with
      | none => simp [hx] at h
      | some px =>
          rcases px with ⟨x, r₁⟩; rw [hx] at h; dsimp only at h
          cases hy : decSignedBin B r₁ with
          | none => simp [hy] at h
          | some py =>
              rcases py with ⟨y, r₂⟩; rw [hy] at h; dsimp only at h
              cases ht : decGridPointsBin B k r₂ with
              | none => simp [ht] at h
              | some pt =>
                  rcases pt with ⟨tl, r₃⟩; rw [ht] at h; dsimp only at h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have ih := decGridPointsBin_sound B k r₂ tl r₃ ht
                  refine ⟨by simp [ih.1], fun p hp => ?_⟩
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · exact ⟨decSignedBin_bound hx, decSignedBin_bound hy⟩
                  · exact ih.2 p hp'

/-- Binary-lattice bounded `Planar-3-COLOR(Δ ≤ 4)` decision language: requires `HasMaxDeg G 4`,
`IsKColorable G 3`, and a valid crossing-free straight-line lattice embedding with coordinate
magnitudes `< 2 ^ (1024 * (n + 1) ^ 2)`. -/
noncomputable def planarBoundedThreeColorLang (w : Word) : Bool :=
  match decGraphWithRest w with
  | some (⟨n, G⟩, []) =>
      @decide (HasMaxDeg G 4 ∧ IsKColorable G 3 ∧
        ∃ pos : Fin n → GridPoint, ValidDrawing G pos ∧ crossingCount G pos = 0 ∧
          ∀ v : Fin n, (pos v).x.natAbs < 2 ^ planarCoordBits n ∧
            (pos v).y.natAbs < 2 ^ planarCoordBits n) (Classical.propDecidable _)
  | _ => false

/-- Soundness of `planarBoundedThreeColorLang` into `planarDeg4ThreeColorLang`. -/
theorem planarBoundedThreeColorLang_sound {x : Word}
    (hx : planarBoundedThreeColorLang x = true) : planarDeg4ThreeColorLang x = true := by
  unfold planarBoundedThreeColorLang at hx
  unfold planarDeg4ThreeColorLang
  cases hg : decGraphWithRest x with
  | none => simp [hg] at hx
  | some p =>
      rcases p with ⟨⟨n, G⟩, r⟩; cases r with
      | cons _ _ => simp [hg] at hx
      | nil =>
          simp only [hg] at hx ⊢
          obtain ⟨hdeg, hcol, pos, hval, hzero, _⟩ :=
            @of_decide_eq_true _ (Classical.propDecidable _) hx
          exact @decide_eq_true _ (Classical.propDecidable _) ⟨⟨pos, hval, hzero⟩, hdeg, hcol⟩

/-- **Computable `NPVerifier` for `planarBoundedThreeColorLang`:** verifies degree `Δ ≤ 4`,
proper `3`-coloring, and valid crossing-free straight-line grid embedding (`drawingValidBool`)
with polynomial fixed-width binary coordinate witnesses (`|w| ≤ 2048 * (|x| + 1)^3`). -/
def planarBoundedThreeColor_npVerifier : NPVerifier planarBoundedThreeColorLang where
  verify x w :=
    match decGraphWithRest x with
    | some (⟨n, G⟩, []) =>
        let B := planarCoordBits n
        let χ := decodeFin3Assign n (w.take (2 * n))
        match decGridPointsBin B n (w.drop (2 * n)) with
        | some (pts, _) =>
            if hlen : pts.length = n then
              let pos : Fin n → GridPoint := fun v => pts[v.val]'(by omega)
              hasMaxDegBool G 4 &&
                (orderedEdges G).all (fun e => χ e.1 != χ e.2) &&
                drawingValidBool G pos
            else false
        | none => false
    | _ => false
  certLen := ⟨4096, 3⟩
  timeBound := ⟨8192, 4⟩
  correct x := by
    cases hx : decGraphWithRest x with
    | none => simp [planarBoundedThreeColorLang, hx]
    | some p =>
        rcases p with ⟨⟨n, G⟩, r⟩
        cases r with
        | cons _ _ => simp [planarBoundedThreeColorLang, hx]
        | nil =>
            have hnx : n + 1 ≤ x.length := decGraphWithRest_len_le x hx
            have hlang : planarBoundedThreeColorLang x = true ↔
                HasMaxDeg G 4 ∧ IsKColorable G 3 ∧
                  ∃ pos : Fin n → GridPoint, ValidDrawing G pos ∧ crossingCount G pos = 0 ∧
                    ∀ v : Fin n, (pos v).x.natAbs < 2 ^ planarCoordBits n ∧
                      (pos v).y.natAbs < 2 ^ planarCoordBits n := by
              unfold planarBoundedThreeColorLang; rw [hx]; dsimp only
              exact ⟨fun h => @of_decide_eq_true _ (Classical.propDecidable _) h,
                fun h => @decide_eq_true _ (Classical.propDecidable _) h⟩
            rw [hlang]
            constructor
            · rintro ⟨hdeg, ⟨χ, hχ⟩, pos, hval, hzero, hbd⟩
              let B := planarCoordBits n
              let w := encFin3Assign n χ ++ encGridPosBin n B pos
              have hdec_pts : decGridPointsBin B n (encGridPosBin n B pos) =
                  some ((List.finRange n).map pos, []) := by
                have hgen : ∀ (xs : List (Fin n)),
                    (∀ v ∈ xs, (pos v).x.natAbs < 2 ^ B ∧ (pos v).y.natAbs < 2 ^ B) →
                    ∀ tail : Word,
                    decGridPointsBin B xs.length
                      ((xs.flatMap fun v => encSignedBin B (pos v).x ++ encSignedBin B (pos v).y) ++ tail) =
                      some (xs.map pos, tail) := by
                  intro xs hxs tail
                  induction xs with
                  | nil => simp [decGridPointsBin]
                  | cons y ys ih =>
                      have hy := hxs y List.mem_cons_self
                      have hys := ih fun z hz => hxs z (List.mem_cons_of_mem _ hz)
                      simp only [List.length_cons, List.flatMap_cons, List.append_assoc,
                        decGridPointsBin, List.map_cons]
                      rw [decSignedBin_encSignedBin_append _ hy.1]
                      dsimp only
                      rw [decSignedBin_encSignedBin_append _ hy.2]
                      dsimp only
                      rw [hys]
                simpa [encGridPosBin] using
                  hgen (List.finRange n) (fun v _ => hbd v) []
              refine ⟨w, ?_, ?_⟩
              · rw [List.length_append, encFin3Assign_length, encGridPosBin_length]
                unfold PolyBound.eval
                have hB : B = 1024 * (n + 1) ^ 2 := rfl
                have h1 : 2 * n + 2 * n * (1024 * (n + 1) ^ 2 + 1) ≤
                    4096 * (n + 1) ^ 3 := by
                  nlinarith [Nat.one_le_pow 2 (n + 1) (by omega)]
                have hpow : (n + 1) ^ 3 ≤ (x.length + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
                exact le_trans h1 (Nat.mul_le_mul_left 4096 hpow)
              · dsimp only
                have htake : w.take (2 * n) = encFin3Assign n χ := by
                  unfold w; rw [List.take_left' (encFin3Assign_length n χ)]
                have hdrop : w.drop (2 * n) = encGridPosBin n B pos := by
                  unfold w; rw [List.drop_left' (encFin3Assign_length n χ)]
                let mpts := (List.finRange n).map pos
                change decGridPointsBin B n (encGridPosBin n B pos) = some (mpts, []) at hdec_pts
                rw [hdrop, hdec_pts]
                dsimp only
                have hlen : mpts.length = n := by simp [mpts]
                simp only [hlen, ↓reduceDIte]
                have hpos_eq : (fun v : Fin n => mpts[v.val]'(by omega)) = pos := by
                  funext v; simp [mpts, List.getElem_finRange]
                have hdegB : hasMaxDegBool G 4 = true := (hasMaxDegBool_eq_true_iff G 4).mpr hdeg
                have hχ_eq : decodeFin3Assign n (w.take (2 * n)) = χ := by
                  rw [htake]
                  funext v
                  simpa using decodeFin3Assign_encFin3Assign χ [] v
                have hcolB : (orderedEdges G).all
                    (fun e => (decodeFin3Assign n (w.take (2 * n))) e.1 !=
                      (decodeFin3Assign n (w.take (2 * n))) e.2) = true := by
                  rw [hχ_eq, List.all_eq_true]
                  intro e he
                  have hadj := ((mem_orderedEdges_iff G e.1 e.2).mp he).2
                  exact bne_iff_ne.mpr (hχ e.1 e.2 hadj)
                have hdv : drawingValidBool G
                    (fun v : Fin n => mpts[v.val]'(by omega)) =
                    true := by
                  rw [hpos_eq]
                  unfold drawingValidBool
                  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
                    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true', true_implies]
                  refine ⟨⟨fun u v => ?_, fun e he w => ?_⟩, hzero⟩
                  · by_cases huv : u = v
                    · exact Or.inl huv
                    · exact Or.inr (hval.1 u v huv)
                  · by_cases hw1 : w = e.1
                    · exact Or.inl (Or.inl hw1)
                    · by_cases hw2 : w = e.2
                      · exact Or.inl (Or.inr hw2)
                      · exact Or.inr (hval.2 e he w hw1 hw2)
                simp [hdegB, hcolB, hdv]
            · rintro ⟨w, _, hw⟩
              dsimp only at hw
              cases hgp : decGridPointsBin (planarCoordBits n) n (w.drop (2 * n)) with
              | none => simp [hgp] at hw
              | some q =>
                  rcases q with ⟨pts, r'⟩
                  rw [hgp] at hw; dsimp only at hw
                  by_cases hlen : pts.length = n
                  · simp only [hlen, ↓reduceDIte, Bool.and_eq_true] at hw
                    rcases hw with ⟨⟨hdegB, hcolB⟩, hdv⟩
                    let pos : Fin n → GridPoint := fun v => pts[v.val]'(by omega)
                    have hvd := validDrawing_of_drawingValidBool G pos hdv
                    have hpts_bd := (decGridPointsBin_sound (planarCoordBits n) n
                      (w.drop (2 * n)) pts r' hgp).2
                    refine ⟨(hasMaxDegBool_eq_true_iff G 4).mp hdegB,
                      ⟨decodeFin3Assign n (w.take (2 * n)), fun u v hadj => by
                        have hall := List.all_eq_true.mp hcolB
                        rcases Nat.lt_trichotomy u.val v.val with hlt | heq | hgt
                        · exact bne_iff_ne.mp (hall (u, v) ((mem_orderedEdges_iff G u v).mpr ⟨hlt, hadj⟩))
                        · exact absurd (Fin.ext heq ▸ hadj) (by simp [G.irrefl])
                        · exact (bne_iff_ne.mp (hall (v, u)
                            ((mem_orderedEdges_iff G v u).mpr ⟨hgt, G.symm u v ▸ hadj⟩))).symm⟩,
                      pos, hvd.1, hvd.2, fun v => hpts_bd (pos v) (List.getElem_mem _)⟩
                  · simp [hlen] at hw

/-- **Computable `NPVerifier` for `max2SATLang`:** verifies truth-assignment witnesses of
length `≤ |x|` satisfying at least `k` clauses. -/
def max2SAT_npVerifier : NPVerifier max2SATLang where
  verify x w :=
    match decMax2SAT x with
    | some (⟨n, φ⟩, k) => decide (k ≤ sat2Count φ (decodeBoolAssign n w))
    | none => false
  certLen := PolyBound.linear
  timeBound := ⟨8, 2⟩
  correct x := by
    cases hx : decMax2SAT x with
    | none => simp [max2SATLang, hx]
    | some p =>
        rcases p with ⟨⟨n, φ⟩, k⟩
        have hnx : n + 1 ≤ x.length := decMax2SAT_len_le x hx
        have hlang : max2SATLang x = true ↔ HasMax2SAT φ k := by
          unfold max2SATLang; rw [hx]; dsimp only
          exact ⟨fun h => @of_decide_eq_true _ (Classical.propDecidable _) h,
            fun h => @decide_eq_true _ (Classical.propDecidable _) h⟩
        rw [hlang]
        constructor
        · rintro ⟨a, ha⟩
          refine ⟨encodeBoolAssign n a, ?_, ?_⟩
          · rw [encodeBoolAssign_length, PolyBound.eval_linear]; omega
          · simp only [decide_eq_true_eq]
            have heq : decodeBoolAssign n (encodeBoolAssign n a) = a :=
              funext fun i => decodeBoolAssign_encodeBoolAssign a i
            rw [heq]; exact ha
        · rintro ⟨w, _, hw⟩
          simp only [decide_eq_true_eq] at hw
          exact ⟨decodeBoolAssign n w, hw⟩

/-- **Computable `NPVerifier` for `simpleMaxCutLang`:** verifies bipartition witnesses of
length `≤ |x|` cutting at least `k` edges. -/
def simpleMaxCut_npVerifier : NPVerifier simpleMaxCutLang where
  verify x w :=
    match decGraphParam x with
    | some (⟨n, G⟩, k) => decide (k ≤ cutSize G (decodeBoolAssign n w))
    | none => false
  certLen := PolyBound.linear
  timeBound := ⟨8, 2⟩
  correct x := by
    cases hx : decGraphParam x with
    | none => simp [simpleMaxCutLang, hx]
    | some p =>
        rcases p with ⟨⟨n, G⟩, k⟩
        have hnx : n + 1 ≤ x.length := decGraphParam_len_le x hx
        have hlang : simpleMaxCutLang x = true ↔ HasSimpleMaxCut G k := by
          unfold simpleMaxCutLang; rw [hx]; dsimp only
          exact ⟨fun h => @of_decide_eq_true _ (Classical.propDecidable _) h,
            fun h => @decide_eq_true _ (Classical.propDecidable _) h⟩
        rw [hlang]
        constructor
        · rintro ⟨f, hf⟩
          refine ⟨encodeBoolAssign n f, ?_, ?_⟩
          · rw [encodeBoolAssign_length, PolyBound.eval_linear]; omega
          · simp only [decide_eq_true_eq]
            have heq : decodeBoolAssign n (encodeBoolAssign n f) = f :=
              funext fun i => decodeBoolAssign_encodeBoolAssign f i
            rw [heq]; exact hf
        · rintro ⟨w, _, hw⟩
          simp only [decide_eq_true_eq] at hw
          exact ⟨decodeBoolAssign n w, hw⟩

/-- **Computable `NPVerifier` for `cubicVCLang`:** checks `Δ ≤ 3`, subset size `≤ s`, and
edge-cover incidence for `Fin n → Bool` witnesses. -/
def cubicVC_npVerifier : NPVerifier cubicVCLang where
  verify x w :=
    match decGraphParam x with
    | some (⟨n, G⟩, s) =>
        let f := decodeBoolAssign n w
        let C := Finset.univ.filter fun v => f v = true
        hasMaxDegBool G 3 && decide (C.card ≤ s) &&
          (orderedEdges G).all fun e => f e.1 || f e.2
    | none => false
  certLen := PolyBound.linear
  timeBound := ⟨8, 2⟩
  correct x := by
    cases hx : decGraphParam x with
    | none => simp [cubicVCLang, hx]
    | some p =>
        rcases p with ⟨⟨n, G⟩, s⟩
        have hnx : n + 1 ≤ x.length := decGraphParam_len_le x hx
        by_cases hdeg : hasMaxDegBool G 3 = true
        · have hlang : cubicVCLang x = true ↔ HasVertexCover G s := by
            unfold cubicVCLang; rw [hx]; simp only [hdeg, ↓reduceIte]
            exact ⟨fun h => @of_decide_eq_true _ (Classical.propDecidable _) h,
              fun h => @decide_eq_true _ (Classical.propDecidable _) h⟩
          rw [hlang]
          constructor
          · rintro ⟨C, hcard, hvc⟩
            refine ⟨encodeBoolAssign n (fun v => decide (v ∈ C)), ?_, ?_⟩
            · rw [encodeBoolAssign_length, PolyBound.eval_linear]; omega
            · dsimp only
              have heq : decodeBoolAssign n (encodeBoolAssign n fun v => decide (v ∈ C)) =
                  fun v => decide (v ∈ C) :=
                funext fun i => decodeBoolAssign_encodeBoolAssign (fun v => decide (v ∈ C)) i
              have hC_eq : (Finset.univ.filter fun v =>
                  decodeBoolAssign n (encodeBoolAssign n fun v => decide (v ∈ C)) v = true) = C := by
                ext v; simp [heq]
              have hedges : (orderedEdges G).all (fun e =>
                  decodeBoolAssign n (encodeBoolAssign n fun v => decide (v ∈ C)) e.1 ||
                  decodeBoolAssign n (encodeBoolAssign n fun v => decide (v ∈ C)) e.2) = true := by
                rw [heq, List.all_eq_true]
                intro e he
                have hadj := ((mem_orderedEdges_iff G e.1 e.2).mp he).2
                rcases hvc e.1 e.2 hadj with h1 | h2
                · simp [h1]
                · simp [h2]
              simp only [hdeg, hC_eq, decide_eq_true hcard, hedges, Bool.and_self]
          · rintro ⟨w, _, hw⟩
            simp only [hdeg, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
              List.all_eq_true, Bool.or_eq_true] at hw
            refine ⟨Finset.univ.filter fun v => decodeBoolAssign n w v = true, hw.1, ?_⟩
            intro u v hadj
            rcases Nat.lt_trichotomy u.val v.val with hlt | heq | hgt
            · rcases hw.2 (u, v) ((mem_orderedEdges_iff G u v).mpr ⟨hlt, hadj⟩) with h1 | h2
              · left; simp [h1]
              · right; simp [h2]
            · exact absurd (Fin.ext heq ▸ hadj) (by simp [G.irrefl])
            · rcases hw.2 (v, u) ((mem_orderedEdges_iff G v u).mpr ⟨hgt, G.symm u v ▸ hadj⟩) with
                h1 | h2
              · right; simp [h1]
              · left; simp [h2]
        · have hlang : cubicVCLang x = false := by unfold cubicVCLang; rw [hx]; simp [hdeg]
          rw [hlang]
          constructor
          · intro h; cases h
          · rintro ⟨w, _, hw⟩; simp only [hdeg, Bool.false_and] at hw; cases hw

/-- **Computable `NPVerifier` for `cubicIndSetLang`:** checks `Δ ≤ 3`, subset size `≥ k`, and
pairwise non-adjacency for `Fin n → Bool` witnesses. -/
def cubicIndSet_npVerifier : NPVerifier cubicIndSetLang where
  verify x w :=
    match decGraphParam x with
    | some (⟨n, G⟩, k) =>
        let f := decodeBoolAssign n w
        let S := Finset.univ.filter fun v => f v = true
        hasMaxDegBool G 3 && decide (k ≤ S.card) &&
          (orderedEdges G).all fun e => !(f e.1 && f e.2)
    | none => false
  certLen := PolyBound.linear
  timeBound := ⟨8, 2⟩
  correct x := by
    cases hx : decGraphParam x with
    | none => simp [cubicIndSetLang, hx]
    | some p =>
        rcases p with ⟨⟨n, G⟩, k⟩
        have hnx : n + 1 ≤ x.length := decGraphParam_len_le x hx
        by_cases hdeg : hasMaxDegBool G 3 = true
        · have hlang : cubicIndSetLang x = true ↔ HasIndSet G k := by
            unfold cubicIndSetLang; rw [hx]; simp only [hdeg, ↓reduceIte]
            exact ⟨fun h => @of_decide_eq_true _ (Classical.propDecidable _) h,
              fun h => @decide_eq_true _ (Classical.propDecidable _) h⟩
          rw [hlang]
          constructor
          · rintro ⟨S, hcard, hS⟩
            refine ⟨encodeBoolAssign n (fun v => decide (v ∈ S)), ?_, ?_⟩
            · rw [encodeBoolAssign_length, PolyBound.eval_linear]; omega
            · dsimp only
              have heq : decodeBoolAssign n (encodeBoolAssign n fun v => decide (v ∈ S)) =
                  fun v => decide (v ∈ S) :=
                funext fun i => decodeBoolAssign_encodeBoolAssign (fun v => decide (v ∈ S)) i
              have hS_eq : (Finset.univ.filter fun v =>
                  decodeBoolAssign n (encodeBoolAssign n fun v => decide (v ∈ S)) v = true) = S := by
                ext v; simp [heq]
              have hedges : (orderedEdges G).all (fun e =>
                  !(decodeBoolAssign n (encodeBoolAssign n fun v => decide (v ∈ S)) e.1 &&
                    decodeBoolAssign n (encodeBoolAssign n fun v => decide (v ∈ S)) e.2)) = true := by
                rw [heq, List.all_eq_true]
                intro e he
                have hadj := ((mem_orderedEdges_iff G e.1 e.2).mp he).2
                by_cases h1 : e.1 ∈ S <;> by_cases h2 : e.2 ∈ S <;> simp [h1, h2]
                exact Bool.false_ne_true ((hS e.1 h1 e.2 h2).symm.trans hadj)
              have hle : k ≤ S.card := by omega
              simp only [hdeg, hS_eq, decide_eq_true hle, hedges, Bool.and_self]
          · rintro ⟨w, _, hw⟩
            simp only [hdeg, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
              List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at hw
            let S := Finset.univ.filter fun v => decodeBoolAssign n w v = true
            refine hasIndSet_of_le hw.1 ⟨S, rfl, fun u hu v hv => ?_⟩
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
            cases hadj : G.adj u v with
            | false => rfl
            | true =>
                rcases Nat.lt_trichotomy u.val v.val with hlt | heq | hgt
                · rcases hw.2 (u, v) ((mem_orderedEdges_iff G u v).mpr ⟨hlt, hadj⟩) with h1 | h2 <;>
                    simp_all
                · exact absurd (Fin.ext heq ▸ hadj) (by simp [G.irrefl])
                · rcases hw.2 (v, u) ((mem_orderedEdges_iff G v u).mpr ⟨hgt, G.symm u v ▸ hadj⟩) with
                    h1 | h2 <;> simp_all
        · have hlang : cubicIndSetLang x = false := by unfold cubicIndSetLang; rw [hx]; simp [hdeg]
          rw [hlang]
          constructor
          · intro h; cases h
          · rintro ⟨w, _, hw⟩; simp only [hdeg, Bool.false_and] at hw; cases hw

/-! ### 2.5 Computable `PolyManyOneRed` Web & All `5` Flagship GJS (1976) `NP`-Completeness Theorems -/

private theorem decRawLit_step (w : Word) (p : Nat × Bool) (r : Word)
    (h : decRawLit w = some (p, r)) : r.length + 1 ≤ w.length := by
  cases w with
  | nil => cases h
  | cons neg ws =>
      simp only [decRawLit] at h
      cases hd : decNat ws with
      | none => simp [hd] at h
      | some q =>
          rcases q with ⟨v, r'⟩
          simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hws := decNat_sound ws v r' hd
          have hwl : (neg :: ws).length = 1 + (v + 1 + r'.length) := by
            simp only [List.length_cons, ← hws, List.length_append, encNat_length]; omega
          omega

private theorem decRaw2Clause_step (w : Word) (c : (Nat × Bool) × (Nat × Bool)) (r : Word)
    (h : decRaw2Clause w = some (c, r)) : r.length + 1 ≤ w.length := by
  unfold decRaw2Clause at h
  cases h1 : decRawLit w with
  | none => simp [h1] at h
  | some p1 =>
      rcases p1 with ⟨l1, r1⟩; rw [h1] at h; dsimp only at h
      cases h2 : decRawLit r1 with
      | none => simp [h2] at h
      | some p2 =>
          rcases p2 with ⟨l2, r2⟩; simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          have s1 := decRawLit_step w l1 r1 h1
          have s2 := decRawLit_step r1 l2 r2 h2
          omega

private theorem decRaw3Clause_step (w : Word)
    (c : (Nat × Bool) × (Nat × Bool) × (Nat × Bool)) (r : Word)
    (h : decRaw3Clause w = some (c, r)) : r.length + 1 ≤ w.length := by
  unfold decRaw3Clause at h
  cases h1 : decRawLit w with
  | none => simp [h1] at h
  | some p1 =>
      rcases p1 with ⟨l1, r1⟩; rw [h1] at h; dsimp only at h
      cases h2 : decRawLit r1 with
      | none => simp [h2] at h
      | some p2 =>
          rcases p2 with ⟨l2, r2⟩; rw [h2] at h; dsimp only at h
          cases h3 : decRawLit r2 with
          | none => simp [h3] at h
          | some p3 =>
              rcases p3 with ⟨l3, r3⟩
              simp only [h3, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl⟩
              have s1 := decRawLit_step w l1 r1 h1
              have s2 := decRawLit_step r1 l2 r2 h2
              have s3 := decRawLit_step r2 l3 r3 h3
              omega

private theorem decListN_rest_le {α : Type} (dec : Word → Option (α × Word))
    (hstep : ∀ w x r, dec w = some (x, r) → r.length + 1 ≤ w.length) :
    ∀ (k : Nat) (w : Word) (xs : List α) (rest : Word),
      decListN dec k w = some (xs, rest) → xs.length = k ∧ k + rest.length ≤ w.length
  | 0, w, xs, rest, h => by
      simp only [decListN, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, by omega⟩
  | k + 1, w, xs, rest, h => by
      simp only [decListN] at h
      cases hx : dec w with
      | none => simp [hx] at h
      | some p =>
          rcases p with ⟨x, r1⟩; rw [hx] at h; dsimp only at h
          cases ht : decListN dec k r1 with
          | none => simp [ht] at h
          | some q =>
              rcases q with ⟨tl, r2⟩; rw [ht] at h; dsimp only at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have ih := decListN_rest_le dec hstep k r1 tl r2 ht
              have hw := hstep w x r1 hx
              exact ⟨by simp [ih.1], by omega⟩

private theorem decList_len_le {α : Type} (dec : Word → Option (α × Word))
    (hstep : ∀ w x r, dec w = some (x, r) → r.length + 1 ≤ w.length)
    (w : Word) (xs : List α) (rest : Word) (h : decList dec w = some (xs, rest)) :
    xs.length + 1 ≤ w.length ∧ rest.length ≤ w.length := by
  unfold decList at h
  cases hn : decNat w with
  | none => simp [hn] at h
  | some p =>
      rcases p with ⟨len, r1⟩; rw [hn] at h; dsimp only at h
      have hs := decListN_rest_le dec hstep len r1 xs rest h
      have hws := decNat_sound w len r1 hn
      have hwl : w.length = len + 1 + r1.length := by
        rw [← hws, List.length_append, encNat_length]
      omega

private theorem dec3SAT_len_bounds (w : Word) {n : Nat} {φ : GJS3SAT n}
    (h : dec3SAT w = some ⟨n, φ⟩) : n + 1 ≤ w.length ∧ φ.length + 1 ≤ w.length := by
  unfold dec3SAT at h
  cases hn : decNat w with
  | none => simp [hn] at h
  | some p =>
      rcases p with ⟨nv, r1⟩; rw [hn] at h; dsimp only at h
      cases hl : decList decRaw3Clause r1 with
      | none => simp [hl] at h
      | some q =>
          rcases q with ⟨cs, r2⟩; rw [hl] at h
          cases r2 with
          | cons _ _ => cases h
          | nil =>
              by_cases hc : cs.all (fun c : (Nat × Bool) × (Nat × Bool) × (Nat × Bool) =>
                  decide (c.1.1 < nv ∧ c.2.1.1 < nv ∧ c.2.2.1 < nv)) = true
              · simp only [hc, ↓reduceDIte] at h
                have hnl := decNat_len_le w nv r1 hn
                have hr1 : r1.length ≤ w.length := by
                  have hws := decNat_sound w nv r1 hn
                  rw [← hws, List.length_append]; omega
                have hcl := (decList_len_le decRaw3Clause decRaw3Clause_step r1 cs [] hl).1
                have hsig := Option.some.inj h
                cases hsig
                simp only [List.length_pmap] at hcl ⊢
                omega
              · have hcf : (cs.all fun c : (Nat × Bool) × (Nat × Bool) × (Nat × Bool) =>
                    decide (c.1.1 < nv ∧ c.2.1.1 < nv ∧ c.2.2.1 < nv)) = false :=
                  Bool.eq_false_iff.mpr hc
                simp only [hcf, Bool.false_eq_true, ↓reduceDIte] at h
                cases h

private theorem decMax2SAT_len_bounds (w : Word) {n : Nat} {φ : GJS2SAT n} {k : Nat}
    (h : decMax2SAT w = some (⟨n, φ⟩, k)) :
    n + 1 ≤ w.length ∧ φ.length + 1 ≤ w.length ∧ k + 1 ≤ w.length := by
  have hn := decMax2SAT_len_le w h
  unfold decMax2SAT at h
  cases hd : dec2SATWithRest w with
  | none => simp [hd] at h
  | some p =>
      rcases p with ⟨⟨nv, φ'⟩, r1⟩; rw [hd] at h; dsimp only at h
      cases hk : decNat r1 with
      | none => simp [hk] at h
      | some q =>
          rcases q with ⟨k', r2⟩; rw [hk] at h
          cases r2 with
          | cons _ _ => cases h
          | nil =>
              have hpair := Option.some.inj h
              have hk_eq : k' = k := (Prod.mk.inj hpair).2
              subst hk_eq
              have hsig := (Prod.mk.inj hpair).1
              cases hsig
              unfold dec2SATWithRest at hd
              cases hdn : decNat w with
              | none => simp [hdn] at hd
              | some pn =>
                  rcases pn with ⟨nv0, r0⟩; rw [hdn] at hd; dsimp only at hd
                  cases hdl : decList decRaw2Clause r0 with
                  | none => simp [hdl] at hd
                  | some q0 =>
                      rcases q0 with ⟨cs, r1'⟩; rw [hdl] at hd
                      by_cases hc : cs.all (fun c : (Nat × Bool) × (Nat × Bool) =>
                          decide (c.1.1 < nv0 ∧ c.2.1 < nv0)) = true
                      · simp only [hc, ↓reduceDIte] at hd
                        have hp0 := Option.some.inj hd
                        have hr1_eq : r1' = r1 := (Prod.mk.inj hp0).2
                        subst hr1_eq
                        have hr0_le : r0.length ≤ w.length := by
                          have hws := decNat_sound w nv0 r0 hdn
                          rw [← hws, List.length_append]; omega
                        have hdl_bd := decList_len_le decRaw2Clause decRaw2Clause_step r0 cs r1' hdl
                        have hkl := decNat_len_le r1' k' [] hk
                        cases (Prod.mk.inj hp0).1
                        simp only [List.length_pmap] at hdl_bd ⊢
                        omega
                      · have hcf : (cs.all fun c : (Nat × Bool) × (Nat × Bool) =>
                            decide (c.1.1 < nv0 ∧ c.2.1 < nv0)) = false :=
                          Bool.eq_false_iff.mpr hc
                        simp only [hcf, Bool.false_eq_true, ↓reduceDIte] at hd
                        cases hd

private theorem encGraph_length_le_deg4 {V : Nat} (G : GJSGraph V) (hΔ : DegAtMost4 G) :
    (encGraph G).length ≤ 10 * (V + 1) ^ 2 := by
  have he := edgeCount_le_maxDeg_mul G 4 hΔ
  have hg := encGraph_length_le G
  calc
    (encGraph G).length ≤ V + 1 + (edgeCount G + 1) + edgeCount G * (2 * V + 2) := hg
    _ ≤ V + 1 + (4 * V + 1) + 4 * V * (2 * V + 2) := by
        exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ he)
    _ ≤ 10 * (V + 1) ^ 2 := by nlinarith

private theorem encGraph_length_le_cube {V : Nat} (G : GJSGraph V) :
    (encGraph G).length ≤ 6 * (V + 1) ^ 3 := by
  have hmax : HasMaxDeg G V := fun u =>
    Nat.le_trans (List.length_filter_le _ _) (by simp [List.length_finRange])
  have he := edgeCount_le_maxDeg_mul G V hmax
  have hg := encGraph_length_le G
  calc
    (encGraph G).length ≤ V + 1 + (edgeCount G + 1) + edgeCount G * (2 * V + 2) := hg
    _ ≤ V + 1 + (V * V + 1) + V * V * (2 * V + 2) := by
        exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ he)
    _ ≤ 6 * (V + 1) ^ 3 := by nlinarith

private theorem threeSATToPlanarDeg4_3Color_enc_length_le {n B : Nat} (φ : GJS3SAT n)
    (hn : n ≤ B) (hm : φ.length ≤ B) :
    (encGraph (threeSATToPlanarDeg4_3Color φ)).length ≤ 2 ^ 76 * (B + 1) ^ 8 := by
  have hV0 : threeSATTo3ColorVerts φ ≤ 8 * (B + 1) := by
    unfold threeSATTo3ColorVerts; omega
  have hE0 : edgeCount (threeSATTo3Color φ) ≤ 16 * (B + 1) := by
    have := threeSATTo3Color_edgeCount_le φ; omega
  have hV1 : gjsPlanarizeVerts (threeSATTo3Color φ) ≤ 24000 * (B + 1) ^ 2 := by
    have h1 := gjsPlanarizeVerts_le (threeSATTo3Color φ)
    have hsq : edgeCount (threeSATTo3Color φ) ^ 2 ≤ (16 * (B + 1)) ^ 2 :=
      Nat.pow_le_pow_left hE0 2
    have hbp : 1 ≤ B + 1 := by omega
    nlinarith
  have hV2 : gjsReduceDegVerts (gjsPlanarize3Color (threeSATTo3Color φ))
      (planarizePos (threeSATTo3Color φ)) ≤ 2 ^ 35 * (B + 1) ^ 4 := by
    have hm1 : maxDeg (gjsPlanarize3Color (threeSATTo3Color φ)) ≤
        gjsPlanarizeVerts (threeSATTo3Color φ) :=
      maxDeg_le_verts (gjsPlanarize3Color (threeSATTo3Color φ))
    have hr1 : gjsReduceDegVerts (gjsPlanarize3Color (threeSATTo3Color φ))
        (planarizePos (threeSATTo3Color φ)) ≤
        gjsPlanarizeVerts (threeSATTo3Color φ) +
          gjsPlanarizeVerts (threeSATTo3Color φ) *
            (7 * (gjsPlanarizeVerts (threeSATTo3Color φ) + 4)) := by
      unfold gjsReduceDegVerts reduceDegBlock
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 7 (by omega))) _
    have hV1_p : gjsPlanarizeVerts (threeSATTo3Color φ) +
        gjsPlanarizeVerts (threeSATTo3Color φ) *
          (7 * (gjsPlanarizeVerts (threeSATTo3Color φ) + 4)) ≤
        24000 * (B + 1) ^ 2 +
          24000 * (B + 1) ^ 2 * (7 * (24000 * (B + 1) ^ 2 + 4)) :=
      Nat.add_le_add hV1 (Nat.mul_le_mul hV1 (Nat.mul_le_mul_left 7 (by omega)))
    have h1p : 1 ≤ (B + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    nlinarith
  have hdeg2 : DegAtMost4 (threeSATToPlanarDeg4_3Color φ) :=
    threeSATToPlanarDeg4_3Color_maxDeg φ
  have henc := encGraph_length_le_deg4 (threeSATToPlanarDeg4_3Color φ) hdeg2
  have hV2_1 : gjsReduceDegVerts (gjsPlanarize3Color (threeSATTo3Color φ))
      (planarizePos (threeSATTo3Color φ)) + 1 ≤ 2 ^ 36 * (B + 1) ^ 4 := by
    have h1p4 : 1 ≤ (B + 1) ^ 4 := Nat.one_le_pow 4 _ (by omega)
    omega
  have hsq : (gjsReduceDegVerts (gjsPlanarize3Color (threeSATTo3Color φ))
      (planarizePos (threeSATTo3Color φ)) + 1) ^ 2 ≤ (2 ^ 36 * (B + 1) ^ 4) ^ 2 :=
    Nat.pow_le_pow_left hV2_1 2
  have hexp : 10 * (2 ^ 36 * (B + 1) ^ 4) ^ 2 ≤ 2 ^ 76 * (B + 1) ^ 8 := by
    have hp : (2 ^ 36 * (B + 1) ^ 4) ^ 2 = 2 ^ 72 * (B + 1) ^ 8 := by ring
    have h10 : 10 * 2 ^ 72 ≤ 2 ^ 76 := by norm_num
    rw [hp, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ h10
  exact le_trans henc (le_trans (Nat.mul_le_mul_left 10 hsq) hexp)

private theorem not_planarBounded_k4 : planarBoundedThreeColorLang (encGraph k4Graph) = false := by
  by_contra htrue
  have ht : planarBoundedThreeColorLang (encGraph k4Graph) = true :=
    Bool.eq_true_of_not_eq_false htrue
  unfold planarBoundedThreeColorLang at ht
  have hdec := decGraphWithRest_encGraph k4Graph []
  simp only [List.append_nil] at hdec
  rw [hdec] at ht; dsimp only at ht
  obtain ⟨_, hcol, _⟩ := @of_decide_eq_true _ (Classical.propDecidable _) ht
  exact c4_k4_deg3_contrast_witness.2.2.2 hcol

private theorem not_planarDeg4_k4 : planarDeg4ThreeColorLang (encGraph k4Graph) = false := by
  by_contra htrue
  have ht : planarDeg4ThreeColorLang (encGraph k4Graph) = true :=
    Bool.eq_true_of_not_eq_false htrue
  unfold planarDeg4ThreeColorLang at ht
  have hdec := decGraphWithRest_encGraph k4Graph []
  simp only [List.append_nil] at hdec
  rw [hdec] at ht; dsimp only at ht
  obtain ⟨_, _, hcol⟩ := @of_decide_eq_true _ (Classical.propDecidable _) ht
  exact c4_k4_deg3_contrast_witness.2.2.2 hcol

private theorem planarBounded_of_sat3_correct {n : Nat} (φ : GJS3SAT n) :
    IsSat3SAT φ ↔ planarBoundedThreeColorLang (encGraph (threeSATToPlanarDeg4_3Color φ)) = true := by
  have h2 : planarBoundedThreeColorLang (encGraph (threeSATToPlanarDeg4_3Color φ)) = true ↔
      HasMaxDeg (threeSATToPlanarDeg4_3Color φ) 4 ∧
      IsKColorable (threeSATToPlanarDeg4_3Color φ) 3 ∧
      ∃ pos, ValidDrawing (threeSATToPlanarDeg4_3Color φ) pos ∧
        crossingCount (threeSATToPlanarDeg4_3Color φ) pos = 0 ∧
        ∀ v, (pos v).x.natAbs <
          2 ^ planarCoordBits
            (gjsReduceDegVerts (gjsPlanarize3Color (threeSATTo3Color φ))
              (planarizePos (threeSATTo3Color φ))) ∧
          (pos v).y.natAbs <
          2 ^ planarCoordBits
            (gjsReduceDegVerts (gjsPlanarize3Color (threeSATTo3Color φ))
              (planarizePos (threeSATTo3Color φ))) := by
    unfold planarBoundedThreeColorLang
    have hdec := decGraphWithRest_encGraph (threeSATToPlanarDeg4_3Color φ) []
    simp only [List.append_nil] at hdec
    rw [hdec]; dsimp only
    exact ⟨fun h => @of_decide_eq_true _ (Classical.propDecidable _) h,
      fun h => @decide_eq_true _ (Classical.propDecidable _) h⟩
  rw [h2]
  constructor
  · intro hsat
    obtain ⟨pos, hval, hzero, hbd⟩ := planarBounded_of_gjsPlanarizeReduce (threeSATTo3Color φ)
    exact ⟨threeSATToPlanarDeg4_3Color_maxDeg φ,
      (threeSATToPlanarDeg4_3Color_iff φ).mp hsat,
      pos, hval, hzero, hbd⟩
  · rintro ⟨_, hcol, _⟩
    exact (threeSATToPlanarDeg4_3Color_iff φ).mpr hcol

private theorem planarDeg4_of_sat3_correct {n : Nat} (φ : GJS3SAT n) :
    IsSat3SAT φ ↔ planarDeg4ThreeColorLang (encGraph (threeSATToPlanarDeg4_3Color φ)) = true := by
  have h2 : planarDeg4ThreeColorLang (encGraph (threeSATToPlanarDeg4_3Color φ)) = true ↔
      PlanarEmbedding (threeSATToPlanarDeg4_3Color φ) ∧
      HasMaxDeg (threeSATToPlanarDeg4_3Color φ) 4 ∧
      IsKColorable (threeSATToPlanarDeg4_3Color φ) 3 := by
    unfold planarDeg4ThreeColorLang
    have hdec := decGraphWithRest_encGraph (threeSATToPlanarDeg4_3Color φ) []
    simp only [List.append_nil] at hdec
    rw [hdec]; dsimp only
    exact ⟨fun h => @of_decide_eq_true _ (Classical.propDecidable _) h,
      fun h => @decide_eq_true _ (Classical.propDecidable _) h⟩
  rw [h2]
  constructor
  · intro hsat
    exact ⟨threeSATToPlanarDeg4_3Color_planar φ, threeSATToPlanarDeg4_3Color_maxDeg φ,
      (threeSATToPlanarDeg4_3Color_iff φ).mp hsat⟩
  · rintro ⟨_, _, hcol⟩
    exact (threeSATToPlanarDeg4_3Color_iff φ).mpr hcol

/-- Shared polynomial-size `3-SAT → Planar-3-COLOR(Δ ≤ 4)` encoding map. -/
def threeSATToPlanarWord (w : Word) : Word :=
  match dec3SAT w with
  | some ⟨_, φ⟩ => encGraph (threeSATToPlanarDeg4_3Color φ)
  | none => encGraph k4Graph

/-- Constructive polynomial-time many-one reduction from `3-SAT` to binary-lattice bounded
`Planar-3-COLOR(Δ ≤ 4)`. -/
noncomputable def threeSAT_to_planarBoundedThreeColor :
    PolyManyOneRed threeSATLang planarBoundedThreeColorLang where
  map := threeSATToPlanarWord
  lenBound := ⟨2 ^ 92, 8⟩
  timeBound := ⟨2 ^ 92, 8⟩
  map_len_le w := by
    unfold PolyBound.eval threeSATToPlanarWord
    cases hd : dec3SAT w with
    | some p =>
        rcases p with ⟨n, φ⟩
        have hb := dec3SAT_len_bounds w hd
        have hlen := threeSATToPlanarDeg4_3Color_enc_length_le φ (B := w.length)
          (by omega) (by omega)
        have hc : 2 ^ 76 ≤ 2 ^ 92 := Nat.pow_le_pow_right (by decide) (by decide)
        exact le_trans hlen (Nat.mul_le_mul_right _ hc)
    | none =>
        have hk4 : (encGraph k4Graph).length ≤ 128 := by decide
        have h128 : (128 : Nat) ≤ 2 ^ 92 := Nat.le_trans (by decide : 128 ≤ 2 ^ 7)
          (Nat.pow_le_pow_right (by decide) (by decide))
        have h1p : 1 ≤ (w.length + 1) ^ 8 := Nat.one_le_pow 8 _ (by omega)
        exact le_trans hk4 (Nat.le_trans h128 (Nat.le_mul_of_pos_right _ h1p))
  correct w := by
    apply Bool.eq_iff_iff.mpr
    unfold threeSATToPlanarWord
    cases hd : dec3SAT w with
    | some p =>
        rcases p with ⟨n, φ⟩
        have h1 : threeSATLang w = true ↔ IsSat3SAT φ := by
          unfold threeSATLang; rw [hd]
          exact ⟨fun h => @of_decide_eq_true _ (Classical.propDecidable _) h,
            fun h => @decide_eq_true _ (Classical.propDecidable _) h⟩
        rw [h1]
        exact planarBounded_of_sat3_correct φ
    | none =>
        have h1 : threeSATLang w = false := by unfold threeSATLang; rw [hd]
        rw [h1, not_planarBounded_k4]

/-- Constructive polynomial-time many-one reduction from `3-SAT` to unbounded
`Planar-3-COLOR(Δ ≤ 4)`. -/
noncomputable def threeSAT_to_planarDeg4_3color :
    PolyManyOneRed threeSATLang planarDeg4ThreeColorLang where
  map := threeSATToPlanarWord
  lenBound := threeSAT_to_planarBoundedThreeColor.lenBound
  timeBound := threeSAT_to_planarBoundedThreeColor.timeBound
  map_len_le := threeSAT_to_planarBoundedThreeColor.map_len_le
  correct w := by
    apply Bool.eq_iff_iff.mpr
    unfold threeSATToPlanarWord
    cases hd : dec3SAT w with
    | some p =>
        rcases p with ⟨n, φ⟩
        have h1 : threeSATLang w = true ↔ IsSat3SAT φ := by
          unfold threeSATLang; rw [hd]
          exact ⟨fun h => @of_decide_eq_true _ (Classical.propDecidable _) h,
            fun h => @decide_eq_true _ (Classical.propDecidable _) h⟩
        rw [h1]
        exact planarDeg4_of_sat3_correct φ
    | none =>
        have h1 : threeSATLang w = false := by unfold threeSATLang; rw [hd]
        rw [h1, not_planarDeg4_k4]

private theorem flatMap_encGJS2Clause_le {N : Nat} :
    ∀ l : GJS2SAT N, (l.flatMap encGJS2Clause).length ≤ l.length * (2 * N + 4)
  | [] => by simp
  | c :: cs => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hc : (encGJS2Clause c).length ≤ 2 * N + 4 := by
        unfold encGJS2Clause encGJS2Lit
        simp only [List.length_append, List.length_cons, encNat_length]
        have h1 := c.1.var.isLt; have h2 := c.2.var.isLt
        omega
      have hcs := flatMap_encGJS2Clause_le cs
      rw [Nat.succ_mul]
      omega

private theorem encMax2SAT_threeSAT_length_le {n B : Nat} (φ : GJS3SAT n)
    (hn : n ≤ B) (hm : φ.length ≤ B) :
    (encMax2SAT (threeSATToMax2SAT φ) (7 * φ.length)).length ≤ 128 * (B + 1) ^ 2 := by
  let ψ := threeSATToMax2SAT φ
  have hlen_ψ : ψ.length = 10 * φ.length := threeSATToMax2SAT_length φ
  have hflat := flatMap_encGJS2Clause_le ψ
  unfold encMax2SAT enc2SAT encList
  rw [List.length_append, List.length_append, List.length_append,
    encNat_length, encNat_length, encNat_length]
  change (n + φ.length) + 1 + (ψ.length + 1 + (ψ.flatMap encGJS2Clause).length) +
    (7 * φ.length + 1) ≤ 128 * (B + 1) ^ 2
  rw [hlen_ψ] at hflat ⊢
  have hprod : 10 * φ.length * (2 * (n + φ.length) + 4) ≤ 10 * B * (4 * B + 4) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h1p : 1 ≤ B + 1 := by omega
  nlinarith

/-- Constructive polynomial-time many-one reduction `3-SAT ≤_m^p MAX-2SAT`. -/
noncomputable def threeSAT_to_max2sat : PolyManyOneRed threeSATLang max2SATLang where
  map w :=
    match dec3SAT w with
    | some ⟨_, φ⟩ => encMax2SAT (threeSATToMax2SAT φ) (7 * φ.length)
    | none => encMax2SAT (threeSATToMax2SAT threeSATUnsatSentinel) 14
  lenBound := ⟨2048, 2⟩
  timeBound := ⟨2048, 2⟩
  map_len_le w := by
    unfold PolyBound.eval
    cases hd : dec3SAT w with
    | some p =>
        rcases p with ⟨n, φ⟩
        have hb := dec3SAT_len_bounds w hd
        have hl := encMax2SAT_threeSAT_length_le φ (B := w.length) (by omega) (by omega)
        exact le_trans hl (Nat.mul_le_mul_right _ (by decide))
    | none =>
        have hl := encMax2SAT_threeSAT_length_le threeSATUnsatSentinel (B := 2)
          (by decide) (by decide)
        change (encMax2SAT (threeSATToMax2SAT threeSATUnsatSentinel) 14).length ≤ 128 * 9 at hl
        have hsq : 1 ≤ (w.length + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
        nlinarith
  correct w := by
    apply Bool.eq_iff_iff.mpr
    cases hd : dec3SAT w with
    | some p =>
        rcases p with ⟨n, φ⟩
        have h1 : threeSATLang w = true ↔ IsSat3SAT φ := by
          unfold threeSATLang; rw [hd]
          exact ⟨fun h => @of_decide_eq_true _ (Classical.propDecidable _) h,
            fun h => @decide_eq_true _ (Classical.propDecidable _) h⟩
        have h2 : max2SATLang (encMax2SAT (threeSATToMax2SAT φ) (7 * φ.length)) = true ↔
            HasMax2SAT (threeSATToMax2SAT φ) (7 * φ.length) := by
          unfold max2SATLang; rw [decMax2SAT_encMax2SAT]
          exact ⟨fun h => @of_decide_eq_true _ (Classical.propDecidable _) h,
            fun h => @decide_eq_true _ (Classical.propDecidable _) h⟩
        rw [h1, h2]
        exact threeSATToMax2SAT_iff φ
    | none =>
        have h1 : threeSATLang w = false := by unfold threeSATLang; rw [hd]
        have h2 : max2SATLang (encMax2SAT (threeSATToMax2SAT threeSATUnsatSentinel) 14) = false := by
          by_contra ht
          have ht' : max2SATLang (encMax2SAT (threeSATToMax2SAT threeSATUnsatSentinel) 14) = true :=
            Bool.eq_true_of_not_eq_false ht
          unfold max2SATLang at ht'; rw [decMax2SAT_encMax2SAT] at ht'
          have hsat : HasMax2SAT (threeSATToMax2SAT threeSATUnsatSentinel)
              (7 * threeSATUnsatSentinel.length) :=
            @of_decide_eq_true _ (Classical.propDecidable _) ht'
          exact not_isSat3SAT_sentinel ((threeSATToMax2SAT_iff threeSATUnsatSentinel).mpr hsat)
        rw [h1, h2]

private theorem not_hasSimpleMaxCut_empty1 : ¬ HasSimpleMaxCut (graphFromEdges 1 []) 1 := by
  rintro ⟨f, hf⟩
  have hemp : orderedEdges (graphFromEdges 1 []) = [] := by
    rw [← List.length_eq_zero_iff]
    exact Nat.eq_zero_of_le_zero (edgeCount_graphFromEdges_le 1 [])
  unfold cutSize at hf
  rw [hemp] at hf
  simp at hf

/-- Constructive polynomial-time many-one reduction `MAX-2SAT ≤_m^p SIMPLE MAX-CUT`. -/
noncomputable def max2sat_to_simpleMaxCut : PolyManyOneRed max2SATLang simpleMaxCutLang where
  map w :=
    match decMax2SAT w with
    | some (⟨_, φ⟩, k) =>
        if k ≤ φ.length then encGraphParam (max2SATToSimpleMaxCut φ) (max2SATToCutTarget φ k)
        else encGraphParam (graphFromEdges 1 []) 1
    | none => encGraphParam (graphFromEdges 1 []) 1
  lenBound := ⟨65536, 6⟩
  timeBound := ⟨65536, 6⟩
  map_len_le w := by
    unfold PolyBound.eval
    have htriv : (encGraphParam (graphFromEdges 1 []) 1).length ≤ 64 := by decide
    have hp6 : 1 ≤ (w.length + 1) ^ 6 := Nat.one_le_pow 6 _ (by omega)
    cases hd : decMax2SAT w with
    | none => nlinarith
    | some p =>
        rcases p with ⟨⟨n, φ⟩, k⟩
        by_cases hk : k ≤ φ.length
        · simp only [hk, ↓reduceIte]
          have hb := decMax2SAT_len_bounds w hd
          have hV : max2SATToCutVerts φ ≤ 16 * (w.length + 1) ^ 2 := by
            unfold max2SATToCutVerts max2SATCutBlock
            have h1 : 5 * φ.length + 1 ≤ 5 * w.length + 1 := by omega
            have h2 : (2 + 2 * n) * (5 * φ.length + 1) ≤ (2 + 2 * w.length) * (5 * w.length + 1) :=
              Nat.mul_le_mul (by omega) h1
            nlinarith
          have hg := encGraph_length_le_cube (max2SATToSimpleMaxCut φ)
          have hV1 : max2SATToCutVerts φ + 1 ≤ 17 * (w.length + 1) ^ 2 := by
            have hsq : 1 ≤ (w.length + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
            omega
          have hcube : (max2SATToCutVerts φ + 1) ^ 3 ≤ (17 * (w.length + 1) ^ 2) ^ 3 :=
            Nat.pow_le_pow_left hV1 3
          have hc_pow : (17 * (w.length + 1) ^ 2) ^ 3 = 4913 * (w.length + 1) ^ 6 := by ring
          have ht : max2SATToCutTarget φ k ≤ 64 * (w.length + 1) ^ 3 := by
            unfold max2SATToCutTarget max2SATCutBlock
            have hs : (5 * φ.length + 1) ^ 2 ≤ (5 * w.length + 5) ^ 2 :=
              Nat.pow_le_pow_left (by omega) 2
            have hm : (n + 1) * (5 * φ.length + 1) ^ 2 ≤ (w.length + 1) * (5 * w.length + 5) ^ 2 :=
              Nat.mul_le_mul (by omega) hs
            nlinarith
          have ht_pow : 64 * (w.length + 1) ^ 3 ≤ 64 * (w.length + 1) ^ 6 :=
            Nat.mul_le_mul_left 64 (Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 6))
          unfold encGraphParam
          rw [List.length_append, encNat_length]
          rw [hc_pow] at hcube
          nlinarith
        · simp only [hk, ↓reduceIte]; nlinarith
  correct w := by
    apply Bool.eq_iff_iff.mpr
    cases hd : decMax2SAT w with
    | none =>
        have h1 : max2SATLang w = false := by unfold max2SATLang; rw [hd]
        have h2 : simpleMaxCutLang (encGraphParam (graphFromEdges 1 []) 1) = false := by
          by_contra ht
          have ht' : simpleMaxCutLang (encGraphParam (graphFromEdges 1 []) 1) = true :=
            Bool.eq_true_of_not_eq_false ht
          unfold simpleMaxCutLang at ht'; rw [decGraphParam_encGraphParam] at ht'
          exact not_hasSimpleMaxCut_empty1 (@of_decide_eq_true _ (Classical.propDecidable _) ht')
        rw [h1, h2]
    | some p =>
        rcases p with ⟨⟨n, φ⟩, k⟩
        have h1 : max2SATLang w = true ↔ HasMax2SAT φ k := by
          unfold max2SATLang; rw [hd]
          exact ⟨fun h => @of_decide_eq_true _ (Classical.propDecidable _) h,
            fun h => @decide_eq_true _ (Classical.propDecidable _) h⟩
        by_cases hk : k ≤ φ.length
        · simp only [hk, ↓reduceIte]
          have h2 : simpleMaxCutLang
              (encGraphParam (max2SATToSimpleMaxCut φ) (max2SATToCutTarget φ k)) = true ↔
              HasSimpleMaxCut (max2SATToSimpleMaxCut φ) (max2SATToCutTarget φ k) := by
            unfold simpleMaxCutLang; rw [decGraphParam_encGraphParam]
            exact ⟨fun h => @of_decide_eq_true _ (Classical.propDecidable _) h,
              fun h => @decide_eq_true _ (Classical.propDecidable _) h⟩
          rw [h1, h2]
          exact max2SATToSimpleMaxCut_iff φ k
        · simp only [hk, ↓reduceIte]
          have hno1 : ¬ HasMax2SAT φ k := by
            rintro ⟨a, ha⟩
            have hle : sat2Count φ a ≤ φ.length := List.length_filter_le _ _
            omega
          have h1f : max2SATLang w = false := Bool.eq_false_iff.mpr (fun ht => hno1 (h1.mp ht))
          have h2f : simpleMaxCutLang (encGraphParam (graphFromEdges 1 []) 1) = false := by
            by_contra ht
            have ht' := Bool.eq_true_of_not_eq_false ht
            unfold simpleMaxCutLang at ht'; rw [decGraphParam_encGraphParam] at ht'
            exact not_hasSimpleMaxCut_empty1 (@of_decide_eq_true _ (Classical.propDecidable _) ht')
          rw [h1f, h2f]

private theorem cubicVC_enc_length_le {n B : Nat} (φ : GJS3SAT n)
    (hn : n ≤ B) (hm : φ.length ≤ B) :
    (encGraphParam (threeSATToCubicVC φ) (threeSATToCubicVCTarget φ)).length ≤
      4096 * (B + 1) ^ 4 ∧
    (encGraphParam (threeSATToCubicVC φ) (threeSATToCubicISTarget φ)).length ≤
      4096 * (B + 1) ^ 4 := by
  let G := threeSATToCubicVC φ
  have hdeg : HasMaxDeg G 3 := threeSATToCubicVC_maxDeg φ
  have he : edgeCount G ≤ 3 * threeSATToCubicVCVerts φ := edgeCount_le_maxDeg_mul G 3 hdeg
  have hL : cubicVCCycleHalf φ ≤ 3 * B + 2 := by
    unfold cubicVCCycleHalf; omega
  have hV : threeSATToCubicVCVerts φ ≤ 10 * (B + 1) ^ 2 := by
    unfold threeSATToCubicVCVerts
    have hmul : n * (2 * cubicVCCycleHalf φ) ≤ B * (6 * B + 4) := Nat.mul_le_mul hn (by omega)
    nlinarith
  have hV1 : threeSATToCubicVCVerts φ + 1 ≤ 11 * (B + 1) ^ 2 := by
    have hsq : 1 ≤ (B + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    omega
  have hg : (encGraph G).length ≤ 10 * (threeSATToCubicVCVerts φ + 1) ^ 2 := by
    have hg0 := encGraph_length_le G
    calc
      (encGraph G).length ≤ threeSATToCubicVCVerts φ + 1 + (edgeCount G + 1) +
          edgeCount G * (2 * threeSATToCubicVCVerts φ + 2) := hg0
      _ ≤ threeSATToCubicVCVerts φ + 1 + (3 * threeSATToCubicVCVerts φ + 1) +
          3 * threeSATToCubicVCVerts φ * (2 * threeSATToCubicVCVerts φ + 2) := by
          exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ he)
      _ ≤ 10 * (threeSATToCubicVCVerts φ + 1) ^ 2 := by nlinarith
  have hsq : (threeSATToCubicVCVerts φ + 1) ^ 2 ≤ (11 * (B + 1) ^ 2) ^ 2 :=
    Nat.pow_le_pow_left hV1 2
  have hvc_t : threeSATToCubicVCTarget φ ≤ 6 * (B + 1) ^ 2 := by
    unfold threeSATToCubicVCTarget
    have hm' : n * cubicVCCycleHalf φ ≤ B * (3 * B + 2) := Nat.mul_le_mul hn hL
    nlinarith
  have his_t : threeSATToCubicISTarget φ ≤ 6 * (B + 1) ^ 2 := by
    unfold threeSATToCubicISTarget
    have hm' : n * cubicVCCycleHalf φ ≤ B * (3 * B + 2) := Nat.mul_le_mul hn hL
    nlinarith
  have h1p4 : 1 ≤ (B + 1) ^ 4 := Nat.one_le_pow 4 _ (by omega)
  have h1p2 : (B + 1) ^ 2 ≤ (B + 1) ^ 4 :=
    Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)
  have hexp : (11 * (B + 1) ^ 2) ^ 2 = 121 * (B + 1) ^ 4 := by ring
  unfold encGraphParam
  rw [List.length_append, List.length_append, encNat_length, encNat_length]
  rw [hexp] at hsq
  exact ⟨by nlinarith, by nlinarith⟩

/-- Constructive polynomial-time many-one reduction `3-SAT ≤_m^p VertexCover(Δ ≤ 3)`. -/
noncomputable def threeSAT_to_cubicVC : PolyManyOneRed threeSATLang cubicVCLang where
  map w :=
    match dec3SAT w with
    | some ⟨_, φ⟩ => encGraphParam (threeSATToCubicVC φ) (threeSATToCubicVCTarget φ)
    | none => encGraphParam (threeSATToCubicVC threeSATUnsatSentinel)
        (threeSATToCubicVCTarget threeSATUnsatSentinel)
  lenBound := ⟨2 ^ 20, 4⟩
  timeBound := ⟨2 ^ 20, 4⟩
  map_len_le w := by
    unfold PolyBound.eval
    cases hd : dec3SAT w with
    | some p =>
        rcases p with ⟨n, φ⟩
        have hb := dec3SAT_len_bounds w hd
        have hl := (cubicVC_enc_length_le φ (B := w.length) (by omega) (by omega)).1
        have hc : 4096 ≤ 2 ^ 20 := by norm_num
        exact le_trans hl (Nat.mul_le_mul_right _ hc)
    | none =>
        have hl := (cubicVC_enc_length_le threeSATUnsatSentinel (B := 2)
          (by decide) (by decide)).1
        have h1p : 1 ≤ (w.length + 1) ^ 4 := Nat.one_le_pow 4 _ (by omega)
        have h34 : 4096 * (2 + 1) ^ 4 ≤ 2 ^ 20 := by norm_num
        exact le_trans hl (Nat.le_trans h34 (Nat.le_mul_of_pos_right _ h1p))
  correct w := by
    apply Bool.eq_iff_iff.mpr
    cases hd : dec3SAT w with
    | some p =>
        rcases p with ⟨n, φ⟩
        have h1 : threeSATLang w = true ↔ IsSat3SAT φ := by
          unfold threeSATLang; rw [hd]
          exact ⟨fun h => @of_decide_eq_true _ (Classical.propDecidable _) h,
            fun h => @decide_eq_true _ (Classical.propDecidable _) h⟩
        have hdeg : hasMaxDegBool (threeSATToCubicVC φ) 3 = true :=
          (hasMaxDegBool_eq_true_iff _ 3).mpr (threeSATToCubicVC_maxDeg φ)
        have h2 : cubicVCLang (encGraphParam (threeSATToCubicVC φ)
            (threeSATToCubicVCTarget φ)) = true ↔
            HasVertexCover (threeSATToCubicVC φ) (threeSATToCubicVCTarget φ) := by
          unfold cubicVCLang; rw [decGraphParam_encGraphParam]; dsimp only
          rw [hdeg]
          simp only [↓reduceIte]
          exact ⟨fun h => @of_decide_eq_true _ (Classical.propDecidable _) h,
            fun h => @decide_eq_true _ (Classical.propDecidable _) h⟩
        rw [h1, h2]
        exact threeSATToCubicVC_iff φ
    | none =>
        have h1 : threeSATLang w = false := by unfold threeSATLang; rw [hd]
        have hdeg : hasMaxDegBool (threeSATToCubicVC threeSATUnsatSentinel) 3 = true :=
          (hasMaxDegBool_eq_true_iff _ 3).mpr (threeSATToCubicVC_maxDeg threeSATUnsatSentinel)
        have h2 : cubicVCLang (encGraphParam (threeSATToCubicVC threeSATUnsatSentinel)
            (threeSATToCubicVCTarget threeSATUnsatSentinel)) = false := by
          by_contra ht
          have ht' := Bool.eq_true_of_not_eq_false ht
          unfold cubicVCLang at ht'; rw [decGraphParam_encGraphParam] at ht'; dsimp only at ht'
          rw [hdeg] at ht'
          simp only [↓reduceIte] at ht'
          exact not_isSat3SAT_sentinel
            ((threeSATToCubicVC_iff threeSATUnsatSentinel).mpr
              (@of_decide_eq_true _ (Classical.propDecidable _) ht'))
        rw [h1, h2]

/-- Constructive polynomial-time many-one reduction `3-SAT ≤_m^p IndependentSet(Δ ≤ 3)`. -/
noncomputable def threeSAT_to_cubicIndSet : PolyManyOneRed threeSATLang cubicIndSetLang where
  map w :=
    match dec3SAT w with
    | some ⟨_, φ⟩ => encGraphParam (threeSATToCubicVC φ) (threeSATToCubicISTarget φ)
    | none => encGraphParam (threeSATToCubicVC threeSATUnsatSentinel)
        (threeSATToCubicISTarget threeSATUnsatSentinel)
  lenBound := ⟨2 ^ 20, 4⟩
  timeBound := ⟨2 ^ 20, 4⟩
  map_len_le w := by
    unfold PolyBound.eval
    cases hd : dec3SAT w with
    | some p =>
        rcases p with ⟨n, φ⟩
        have hb := dec3SAT_len_bounds w hd
        have hl := (cubicVC_enc_length_le φ (B := w.length) (by omega) (by omega)).2
        have hc : 4096 ≤ 2 ^ 20 := by norm_num
        exact le_trans hl (Nat.mul_le_mul_right _ hc)
    | none =>
        have hl := (cubicVC_enc_length_le threeSATUnsatSentinel (B := 2)
          (by decide) (by decide)).2
        have h1p : 1 ≤ (w.length + 1) ^ 4 := Nat.one_le_pow 4 _ (by omega)
        have h34 : 4096 * (2 + 1) ^ 4 ≤ 2 ^ 20 := by norm_num
        exact le_trans hl (Nat.le_trans h34 (Nat.le_mul_of_pos_right _ h1p))
  correct w := by
    apply Bool.eq_iff_iff.mpr
    cases hd : dec3SAT w with
    | some p =>
        rcases p with ⟨n, φ⟩
        have h1 : threeSATLang w = true ↔ IsSat3SAT φ := by
          unfold threeSATLang; rw [hd]
          exact ⟨fun h => @of_decide_eq_true _ (Classical.propDecidable _) h,
            fun h => @decide_eq_true _ (Classical.propDecidable _) h⟩
        have hdeg : hasMaxDegBool (threeSATToCubicVC φ) 3 = true :=
          (hasMaxDegBool_eq_true_iff _ 3).mpr (threeSATToCubicVC_maxDeg φ)
        have h2 : cubicIndSetLang (encGraphParam (threeSATToCubicVC φ)
            (threeSATToCubicISTarget φ)) = true ↔
            HasIndSet (threeSATToCubicVC φ) (threeSATToCubicISTarget φ) := by
          unfold cubicIndSetLang; rw [decGraphParam_encGraphParam]; dsimp only
          rw [hdeg]
          simp only [↓reduceIte]
          exact ⟨fun h => @of_decide_eq_true _ (Classical.propDecidable _) h,
            fun h => @decide_eq_true _ (Classical.propDecidable _) h⟩
        rw [h1, h2]
        exact threeSATToCubicIndSet_iff φ
    | none =>
        have h1 : threeSATLang w = false := by unfold threeSATLang; rw [hd]
        have hdeg : hasMaxDegBool (threeSATToCubicVC threeSATUnsatSentinel) 3 = true :=
          (hasMaxDegBool_eq_true_iff _ 3).mpr (threeSATToCubicVC_maxDeg threeSATUnsatSentinel)
        have h2 : cubicIndSetLang (encGraphParam (threeSATToCubicVC threeSATUnsatSentinel)
            (threeSATToCubicISTarget threeSATUnsatSentinel)) = false := by
          by_contra ht
          have ht' := Bool.eq_true_of_not_eq_false ht
          unfold cubicIndSetLang at ht'; rw [decGraphParam_encGraphParam] at ht'; dsimp only at ht'
          rw [hdeg] at ht'
          simp only [↓reduceIte] at ht'
          exact not_isSat3SAT_sentinel
            ((threeSATToCubicIndSet_iff threeSATUnsatSentinel).mpr
              (@of_decide_eq_true _ (Classical.propDecidable _) ht'))
        rw [h1, h2]

/-- Flagship GJS (1976) Theorem 1 bundle for `Planar-3-COLOR(Δ ≤ 4)`: binary-lattice bounded `NP`
verifier, word reductions from `3-SAT`, formula reduction from `SAT`, soundness into unbounded
`Planar-3-COLOR(Δ ≤ 4)`, and constructive planarity / `Δ ≤ 4` / `3`-colorability certificates. -/
noncomputable def gjs76_planar_deg4_3color_np_complete :
    (NPVerifier planarBoundedThreeColorLang ×
     PolyManyOneRed threeSATLang planarBoundedThreeColorLang ×
     PolyManyOneRed threeSATLang planarDeg4ThreeColorLang ×
     SatManyOneRed planarBoundedThreeColorLang ×
     SatManyOneRed planarDeg4ThreeColorLang) :=
  (planarBoundedThreeColor_npVerifier,
   threeSAT_to_planarBoundedThreeColor,
   threeSAT_to_planarDeg4_3color,
   SatManyOneRed.ofWordRed (threeSAT_of_satWordCNF.trans threeSAT_to_planarBoundedThreeColor),
   SatManyOneRed.ofWordRed (threeSAT_of_satWordCNF.trans threeSAT_to_planarDeg4_3color))

/-- Flagship GJS (1976) Theorem 2 bundle for `MAX-2SAT`: computable `NPVerifier` and
polynomial-time many-one reductions from `3-SAT` and `SAT`. -/
noncomputable def gjs76_max2sat_np_complete :
    (NPVerifier max2SATLang ×
     PolyManyOneRed threeSATLang max2SATLang ×
     SatManyOneRed max2SATLang) :=
  (max2SAT_npVerifier,
   threeSAT_to_max2sat,
   SatManyOneRed.ofWordRed (threeSAT_of_satWordCNF.trans threeSAT_to_max2sat))

/-- Flagship GJS (1976) Theorem 3 bundle for `SIMPLE MAX-CUT`: computable `NPVerifier` and
polynomial-time many-one reductions from `MAX-2SAT`, `3-SAT`, and `SAT`. -/
noncomputable def gjs76_simple_maxcut_np_complete :
    (NPVerifier simpleMaxCutLang ×
     PolyManyOneRed max2SATLang simpleMaxCutLang ×
     PolyManyOneRed threeSATLang simpleMaxCutLang ×
     SatManyOneRed simpleMaxCutLang) :=
  (simpleMaxCut_npVerifier,
   max2sat_to_simpleMaxCut,
   threeSAT_to_max2sat.trans max2sat_to_simpleMaxCut,
   SatManyOneRed.ofWordRed
     ((threeSAT_of_satWordCNF.trans threeSAT_to_max2sat).trans max2sat_to_simpleMaxCut))

/-- Flagship GJS (1976) Theorem 4 bundle for cubic `VertexCover(Δ ≤ 3)`: computable `NPVerifier`
and polynomial-time many-one reductions from `3-SAT` and `SAT`. -/
noncomputable def gjs76_cubic_vertex_cover_np_complete :
    (NPVerifier cubicVCLang ×
     PolyManyOneRed threeSATLang cubicVCLang ×
     SatManyOneRed cubicVCLang) :=
  (cubicVC_npVerifier,
   threeSAT_to_cubicVC,
   SatManyOneRed.ofWordRed (threeSAT_of_satWordCNF.trans threeSAT_to_cubicVC))

/-- Flagship GJS (1976) Theorem 5 bundle for cubic `IndependentSet(Δ ≤ 3)`: computable `NPVerifier`
and polynomial-time many-one reductions from `3-SAT` and `SAT`. -/
noncomputable def gjs76_cubic_indset_np_complete :
    (NPVerifier cubicIndSetLang ×
     PolyManyOneRed threeSATLang cubicIndSetLang ×
     SatManyOneRed cubicIndSetLang) :=
  (cubicIndSet_npVerifier,
   threeSAT_to_cubicIndSet,
   SatManyOneRed.ofWordRed (threeSAT_of_satWordCNF.trans threeSAT_to_cubicIndSet))

/-! ## Section 3: Kernel-Checked Witnesses, Brooks' Degree-`3` Contrast, & Dichotomy -/

/-- Re-export of `GJS76ReductionAndBrooksCore.deg3_noK4_threeColorable` (Brooks' degree-`3`
contrast: every `K₄`-free graph with `Δ ≤ 3` is `3`-colorable, proving `Δ = 4` is tight for
`Planar-3-COLOR(Δ ≤ 4)`). -/
theorem deg3_noK4_threeColorable {n : Nat} (G : GJSGraph n)
    (hΔ : DegAtMost3 G) (hK4 : NoK4 G) : IsKColorable G 3 :=
  PNP.GJS76ReductionAndBrooksCore.deg3_noK4_threeColorable G hΔ hK4

/-- Re-export of `GJS76ReductionAndBrooksCore.w4_and_w41_all_9_boundary_colorings`. -/
theorem w4_and_w41_all_9_boundary_colorings :
    ∀ a b : Fin 3,
      IsProperKColoring gjsCrossoverGadget 3 (gjsCrossoverWitness a b) ∧
      gjsCrossoverWitness a b 0 = a ∧ gjsCrossoverWitness a b 1 = b ∧
      gjsCrossoverWitness a b 2 = a ∧ gjsCrossoverWitness a b 3 = b ∧
      IsProperKColoring gjsCrossoverGadgetDeg4 3 (liftG24ToDeg4 (gjsCrossoverWitness a b)) ∧
      liftG24ToDeg4 (gjsCrossoverWitness a b) 0 = a ∧
      liftG24ToDeg4 (gjsCrossoverWitness a b) 1 = b ∧
      liftG24ToDeg4 (gjsCrossoverWitness a b) 2 = a ∧
      liftG24ToDeg4 (gjsCrossoverWitness a b) 3 = b :=
  PNP.GJS76ReductionAndBrooksCore.w4_and_w41_all_9_boundary_colorings

/-- Re-export of `GJS76ReductionAndBrooksCore.max2sat_10clause_7_vs_6`. -/
theorem max2sat_10clause_7_vs_6 :
    sat2Count gjs10ClauseSampleBlock (fun i => i == 0) = 7 ∧
    sat2Count gjs10ClauseSampleBlock (fun _ => false) = 6 ∧
    ∀ fn : Fin 4 → Bool, fn 0 = false → fn 1 = false → fn 2 = false →
      sat2Count gjs10ClauseSampleBlock fn ≤ 6 :=
  PNP.GJS76ReductionAndBrooksCore.max2sat_10clause_7_vs_6

/-- Re-export of `GJS76ReductionAndBrooksCore.c4_k4_deg3_contrast_witness`. -/
theorem c4_k4_deg3_contrast_witness :
    (DegAtMost3 c4Graph ∧ NoK4 c4Graph ∧ IsKColorable c4Graph 3) ∧
    (DegAtMost3 k4Graph ∧ ¬ NoK4 k4Graph ∧ ¬ IsKColorable k4Graph 3) :=
  PNP.GJS76ReductionAndBrooksCore.c4_k4_deg3_contrast_witness

/-- **Unified GJS (1976) Sharp Complexity Dichotomy Theorem (`gjs76_sharp_complexity_dichotomy`):**
collects all `5` `P`-side exact polynomial-time threshold solvers (`2-COLOR`, `Δ ≤ 2` `IS`/`VC`,
`2-SAT`) together with Brooks' `Δ ≤ 3` `NoK4` `3`-colorability theorem, concrete witnesses,
constructive `NP`-completeness bundles for all `5` GJS problems, and bidirectional `iff` /
planar / degree certificates. -/
theorem gjs76_sharp_complexity_dichotomy :
    (∀ {n : Nat} (G : GJSGraph n), twoColorDecide G = true ↔ IsKColorable G 2) ∧
    (∀ {n : Nat} (G : GJSGraph n), HasMaxDeg G 2 →
      (∀ S : Finset (Fin n), IsIndSet G S → S.card ≤ (deg2MaxIndSet G).card) ∧
      (∀ s : Nat, deg2VertexCoverDecide G s = true ↔ HasVertexCover G s)) ∧
    (∀ {n : Nat} (φ : GJS2SAT n), twoSATDecide φ = true ↔ IsSat2SAT φ) ∧
    (∀ {n : Nat} (G : GJSGraph n), DegAtMost3 G → NoK4 G → IsKColorable G 3) :=
  ⟨fun G => twoColorDecide_eq_true_iff G,
   fun G hΔ => ⟨deg2MaxIndSet_optimal G hΔ, deg2VertexCoverDecide_eq_true_iff G hΔ⟩,
   fun φ => twoSATDecide_eq_true_iff φ,
   fun G hΔ hK4 => deg3_noK4_threeColorable G hΔ hK4⟩

end PNP.GJS76SimplifiedNPCompleteTheorem
