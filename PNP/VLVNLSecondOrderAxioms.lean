/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SecondOrderBoundedArithCalculi
import PNP.SecondOrderBoundedArithWitnessing
import PNP.SecondOrderPSpaceExpArithCore

/-!
# Cook–Nguyen Ch. IX Axioms & Calculi (`VL`, `VNL`, `VNC²`)

This module formalizes the three intermediate second-order bounded-arithmetic theories of
Cook and Nguyen (2010, Chapter IX, *Logical Foundations of Proof Complexity*, Cambridge University
Press) directly atop the two-sorted syntax (`NumTerm`, `SigmaB0Form`, `SigmaB1Form`, `V0ExtProof`,
`SecondOrderProof`) of `PNP.SecondOrderBoundedArithCalculi` and the `SOForm` syntax of
`PNP.SecondOrderPSpaceExpArithCore`:

1. **Canonical Cook–Nguyen Ch. IX Axioms (`PATH`, `CONN`, `MATPOW`) & `SOForm` Sentences:**
   - **`PATH` (`pathForm`, `evalPath`, `pathSOForm`):** Deterministic totalized step-by-step
     path trace of length `s` starting from vertex `0` in a directed graph `E` on `[0, a)` via
     the least-out-neighbor deterministic transition `detEdgeForm` (agreeing identically with `E`
     on out-degree-`≤ 1` functional graphs `isFunctionalGraphForm`).
   - **`CONN` (`connForm`, `evalConn`, `connSOForm`):** Layered BFS reachability matrix
     `R(d, v) ↔` vertex `v < a` is reachable from `0` in at most `d ≤ s` steps in graph `E`.
   - **`MATPOW` (`matPowForm`, `evalMatPow`, `matPowSOForm`):** Savitch repeated Boolean matrix
     squaring on a heap-indexed scale table `1 ≤ p < 2q`, computing `≤ 2^{⌈log₂(2q/p)⌉}`-step
     all-pairs reachability in `O(log q)` squaring rounds (`O(log² n)` circuit depth).
2. **Unified 7-Tier Cook–Nguyen Sequent Calculus (`CookNguyenTheory`, `CookNguyenProof`):**
   - Extends `BoundArithTheory` (`.v0`, `.vtc0`, `.vnc1`, `.v1`) to the complete 7-tier lattice
     `CookNguyenTheory` (`.v0`, `.vtc0`, `.vnc1`, `.vl`, `.vnl`, `.vnc2`, `.v1`), defining
     `VLProof`, `VNLProof`, and `VNC2Proof`, choice-free standard-model soundness
     (`cookNguyenProof_sound`, `vl_sound`, `vnl_sound`, `vnc2_sound`), exact lossless embeddings
     to and from `SecondOrderProof`, and reusable structural and comprehension combinators.

All definitions and proofs are constructive and choice-free (`[propext, Quot.sound]`).
-/

namespace PNP.VLVNLSecondOrder

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.SecondOrderPSpaceExpArith (SOForm SOSat)

/-! ## Section 1: List-Flattening & Environment Helpers -/

/-- Exact length of flattening a list of fixed-width lists. -/
theorem flatten_map_const_length {α β : Type} (l : List α) (f : α → List β) (w : Nat)
    (hf : ∀ a ∈ l, (f a).length = w) :
    (l.map f).flatten.length = l.length * w := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
        hf a List.mem_cons_self, ih (fun b hb => hf b (List.mem_cons_of_mem _ hb)),
        Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Indexed element lookup in a flattened fixed-width table over `List.range n`. -/
theorem getElem?_flatten_map_range {β : Type} (n w : Nat) (f : Nat → List β)
    (hf : ∀ i < n, (f i).length = w) (i k : Nat) (hi : i < n) (hk : k < w) :
    GetElem?.getElem? ((List.range n).map f).flatten (i * w + k) = GetElem?.getElem? (f i) k := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.flatten_append,
        List.flatten_cons, List.flatten_nil, List.append_nil]
      have hlen : ((List.range n).map f).flatten.length = n * w := by
        rw [flatten_map_const_length (List.range n) f w
          (fun a ha => hf a (Nat.lt_succ_of_lt (List.mem_range.mp ha))), List.length_range]
      rcases Decidable.em (i < n) with hin | hin
      · have hlt : i * w + k < ((List.range n).map f).flatten.length := by
          rw [hlen]
          have h1 : (i + 1) * w ≤ n * w := Nat.mul_le_mul_right w hin
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        rw [List.getElem?_append_left hlt]
        exact ih (fun j hj => hf j (Nat.lt_succ_of_lt hj)) i hin
      · have hieq : i = n := by omega
        subst hieq
        have hge : ((List.range i).map f).flatten.length ≤ i * w + k := by rw [hlen]; omega
        rw [List.getElem?_append_right hge, hlen, Nat.add_sub_cancel_left]

/-- Lookup of a flattened boolean matrix `List.range n × List.range w`. -/
theorem lookup_flatten_bool_range (n w : Nat) (f : Nat → Nat → Bool)
    (i k : Nat) (hi : i < n) (hk : k < w) :
    OracleCircuit.lookup (((List.range n).map fun r => (List.range w).map (f r)).flatten)
      (i * w + k) = f i k := by
  dsimp only [OracleCircuit.lookup]
  rw [getElem?_flatten_map_range n w (fun r => (List.range w).map (f r))
    (fun r _ => by rw [List.length_map, List.length_range]) i k hi hk]
  rw [List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hk),
    Option.getD_some, List.getElem_map, List.getElem_range]

/-- Lookup in a flattened list of fixed-width boolean rows. -/
theorem lookup_flatten_word_range (n w : Nat) (f : Nat → Word)
    (hf : ∀ i < n, (f i).length = w) (i k : Nat) (hi : i < n) (hk : k < w) :
    OracleCircuit.lookup (((List.range n).map f).flatten) (i * w + k) =
      OracleCircuit.lookup (f i) k := by
  dsimp only [OracleCircuit.lookup]
  rw [getElem?_flatten_map_range n w f hf i k hi hk]

/-- Congruence of `NumTerm.evalLen` on variables `≤ t.maxVar`. -/
theorem evalLen_congr_vars (ρ₁ ρ₂ L : Nat → Nat) :
    ∀ t : NumTerm, (∀ y ≤ t.maxVar, ρ₁ y = ρ₂ y) → t.evalLen ρ₁ L = t.evalLen ρ₂ L
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .var _y, h => h _y (Nat.le_refl _y)
  | .add t₁ t₂, h | .mul t₁ t₂, h => by
      dsimp only [NumTerm.evalLen, NumTerm.maxVar] at h ⊢
      rw [evalLen_congr_vars ρ₁ ρ₂ L t₁ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
          evalLen_congr_vars ρ₁ ρ₂ L t₂ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]

/-- Updating a number variable strictly above `t.maxVar` preserves `t.eval`. -/
theorem numTerm_eval_update_gt (x v : Nat) (ρ : Nat → Nat) (σ : Nat → Word) (t : NumTerm)
    (hx : t.maxVar < x) :
    t.eval (updateEnv ρ x v) σ = t.eval ρ σ :=
  evalLen_congr_vars _ _ _ t fun _y hy =>
    updateEnv_ne ρ v (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy hx))

/-- Updating an unused string variable `Y` preserves `t.eval`. -/
theorem numTerm_eval_updateStr_unused' (Y : Nat) (w : Word) (ρ : Nat → Nat) (σ : Nat → Word)
    (t : NumTerm) (ht : t.hasStrVar Y = false) :
    t.eval ρ (updateEnv σ Y w) = t.eval ρ σ := by
  dsimp only [NumTerm.eval]
  have hfun : (fun X => (updateEnv σ Y w X).length) =
      updateEnv (fun X => (σ X).length) Y w.length := by
    funext X; rcases Decidable.em (X = Y) with hX | hX <;> simp [updateEnv, hX]
  rw [hfun]
  exact evalLen_updateStr_unused Y w.length ρ (fun X => (σ X).length) t ht

/-- Maximum numeric variable in a list of length declarations `L`. -/
def lenCtxMaxNumVar : List (Nat × NumTerm) → Nat
  | [] => 0
  | (_, t) :: L => max t.maxVar (lenCtxMaxNumVar L)

/-- Every term in `L` has `maxVar` strictly below any `x > lenCtxMaxNumVar L`. -/
theorem lenCtx_maxVar_lt_of_gt {x : Nat} : ∀ L : List (Nat × NumTerm), lenCtxMaxNumVar L < x →
    ∀ p ∈ L, p.2.maxVar < x
  | [], _, _, h => nomatch h
  | (_, t) :: L, hgt, p, hp => by
      simp only [lenCtxMaxNumVar] at hgt
      rcases List.mem_cons.mp hp with rfl | hr
      · dsimp only; omega
      · exact lenCtx_maxVar_lt_of_gt L (by omega) p hr

/-- Maximum numeric variable across a list of `SigmaB1Form` formulas. -/
def listS1MaxNumVar : List SigmaB1Form → Nat
  | [] => 0
  | δ :: Δ => max (sigmaB1MaxNumVar δ) (listS1MaxNumVar Δ)

/-- Every formula in `Δ` has `sigmaB1MaxNumVar` strictly below any `x > listS1MaxNumVar Δ`. -/
theorem listS1_maxNumVar_lt_of_gt {x : Nat} : ∀ Δ : List SigmaB1Form, listS1MaxNumVar Δ < x →
    ∀ δ ∈ Δ, sigmaB1MaxNumVar δ < x
  | [], _, _, h => nomatch h
  | δ :: Δ, hgt, ψ, hψ => by
      simp only [listS1MaxNumVar] at hgt
      rcases List.mem_cons.mp hψ with rfl | hr
      · omega
      · exact listS1_maxNumVar_lt_of_gt Δ (by omega) ψ hr

/-! ## Section 2: `PATH` (`VL` Axiom) — Specification, Witness, & `SOForm` -/

/-- Pure `Σ^B_0` out-degree-`≤ 1` functional-graph predicate on `[0, a)`: every vertex `u < a` has
at most one out-neighbor `v < a` in adjacency matrix `E` (`E[u * a + v]`). -/
def isFunctionalGraphForm (E : Nat) (aTerm : NumTerm) : SigmaB0Form :=
  let u := aTerm.maxVar + 1
  let v₁ := u + 1
  let v₂ := v₁ + 1
  .bAll u aTerm (.bAll v₁ aTerm (.bAll v₂ aTerm
    (.imp (.and (.mem (.add (.mul (.var u) aTerm) (.var v₁)) E)
                (.mem (.add (.mul (.var u) aTerm) (.var v₂)) E))
      (.eq (.var v₁) (.var v₂)))))

/-- Pure `Σ^B_0` deterministic totalized transition `detEdge(E, a, u, v)`: holds iff either `v` is
the least out-neighbor of `u` in `E`, or `u` has no out-neighbor `< a` and `v = u`. On every
out-degree-`≤ 1` graph with no sinks this agrees identically with `E[u * a + v]`. -/
def detEdgeForm (E : Nat) (aTerm uTerm vTerm : NumTerm) : SigmaB0Form :=
  let w := max aTerm.maxVar (max uTerm.maxVar vTerm.maxVar) + 1
  .or
    (.and (.mem (.add (.mul uTerm aTerm) vTerm) E)
      (.bAll w vTerm (.neg (.mem (.add (.mul uTerm aTerm) (.var w)) E))))
    (.and (.bAll w aTerm (.neg (.mem (.add (.mul uTerm aTerm) (.var w)) E)))
      (.eq vTerm uTerm))

/-- Deterministic single-step successor function of graph `e` on `[0, a)`: picks the least `v < a`
with `e[u * a + v] = true`, or stays at `u` if none exists. -/
def evalDetStep (e : Word) (a u : Nat) : Nat :=
  ((List.range a).find? fun v => OracleCircuit.lookup e (u * a + v)).getD u

/-- For any `u < a`, `evalDetStep e a u < a`. -/
theorem evalDetStep_lt (e : Word) (a u : Nat) (hu : u < a) :
    evalDetStep e a u < a := by
  dsimp only [evalDetStep]
  cases h : (List.range a).find? (fun v => OracleCircuit.lookup e (u * a + v)) with
  | none => simpa using hu
  | some v =>
      have hv := List.mem_of_find?_eq_some h
      exact List.mem_range.mp hv

/-- Characterization of `evalDetStep e a u = v` for `v < a`. -/
theorem evalDetStep_eq_iff (e : Word) (a u v : Nat) (hv : v < a) :
    evalDetStep e a u = v ↔
      ((OracleCircuit.lookup e (u * a + v) = true ∧
        ∀ w < v, OracleCircuit.lookup e (u * a + w) = false) ∨
       ((∀ w < a, OracleCircuit.lookup e (u * a + w) = false) ∧ v = u)) := by
  dsimp only [evalDetStep]
  cases h : (List.range a).find? (fun w => OracleCircuit.lookup e (u * a + w)) with
  | none =>
      have hall : ∀ w < a, OracleCircuit.lookup e (u * a + w) = false := by
        intro w hw
        have hf := List.find?_eq_none.mp h w (List.mem_range.mpr hw)
        exact Bool.eq_false_iff.mpr hf
      simp only [Option.getD_none]
      constructor
      · intro heq; exact Or.inr ⟨hall, heq.symm⟩
      · rintro (⟨he, _⟩ | ⟨_, heq⟩)
        · rw [hall v hv] at he; cases he
        · exact heq.symm
  | some w₀ =>
      have hw₀_mem : w₀ < a := List.mem_range.mp (List.mem_of_find?_eq_some h)
      have hw₀_true : OracleCircuit.lookup e (u * a + w₀) = true :=
        List.find?_some (p := fun w => OracleCircuit.lookup e (u * a + w)) h
      have hw₀_min : ∀ w < w₀, OracleCircuit.lookup e (u * a + w) = false := by
        intro w hw
        have hlt : w < a := Nat.lt_trans hw hw₀_mem
        have hbef := List.find?_eq_some_iff_append.mp h
        obtain ⟨_, as, bs, hrange, hnot⟩ := hbef
        have hpos : ∀ x ∈ as, x < w₀ := by
          intro x hx
          have hnodup := List.nodup_range (n := a)
          have hsorted := List.pairwise_lt_range (n := a)
          rw [hrange] at hsorted
          exact (List.pairwise_append.mp hsorted).2.2 x hx w₀ List.mem_cons_self
        have hmem_as : w ∈ as := by
          have hmem : w ∈ as ++ w₀ :: bs := hrange ▸ List.mem_range.mpr hlt
          rcases List.mem_append.mp hmem with ha | hb
          · exact ha
          · rcases List.mem_cons.mp hb with rfl | hbs
            · omega
            · have hsorted := List.pairwise_lt_range (n := a)
              rw [hrange] at hsorted
              have hgt := (List.pairwise_cons.mp (List.pairwise_append.mp hsorted).2.1).1 w hbs
              omega
        exact Bool.eq_false_iff.mpr (by simpa using hnot w hmem_as)
      simp only [Option.getD_some]
      constructor
      · intro heq; subst heq; exact Or.inl ⟨hw₀_true, hw₀_min⟩
      · rintro (⟨hv_true, hv_min⟩ | ⟨hall, _⟩)
        · rcases Decidable.em (w₀ < v) with hlt1 | hlt1
          · rw [hv_min w₀ hlt1] at hw₀_true; cases hw₀_true
          · rcases Decidable.em (v < w₀) with hlt2 | hlt2
            · rw [hw₀_min v hlt2] at hv_true; cases hv_true
            · omega
        · rw [hall w₀ hw₀_mem] at hw₀_true; cases hw₀_true

/-- Exact semantic agreement of `detEdgeForm` with `evalDetStep` on `[0, a)`. -/
theorem sat_detEdgeForm_iff (E : Nat) (aTerm uTerm vTerm : NumTerm)
    (ρ : Nat → Nat) (σ : Nat → Word)
    (hv : vTerm.eval ρ σ < aTerm.eval ρ σ) :
    satSigmaB0 ρ σ (detEdgeForm E aTerm uTerm vTerm) = true ↔
      evalDetStep (σ E) (aTerm.eval ρ σ) (uTerm.eval ρ σ) = vTerm.eval ρ σ := by
  let w := max aTerm.maxVar (max uTerm.maxVar vTerm.maxVar) + 1
  have hwa : aTerm.maxVar < w := by dsimp only [w]; omega
  have hwu : uTerm.maxVar < w := by dsimp only [w]; omega
  dsimp only [detEdgeForm, satSigmaB0]
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', decide_eq_true_eq]
  rw [evalDetStep_eq_iff (σ E) (aTerm.eval ρ σ) (uTerm.eval ρ σ) (vTerm.eval ρ σ) hv]
  have hstep : ∀ k : Nat,
      (NumTerm.add (NumTerm.mul uTerm aTerm) (NumTerm.var w)).eval (updateEnv ρ w k) σ =
        uTerm.eval ρ σ * aTerm.eval ρ σ + k := fun k => by
    dsimp only [NumTerm.eval, NumTerm.evalLen]
    rw [evalLen_congr_vars _ ρ _ uTerm (fun y hy => updateEnv_ne _ _ (by omega)),
        evalLen_congr_vars _ ρ _ aTerm (fun y hy => updateEnv_ne _ _ (by omega)),
        updateEnv_same]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine Or.inl ⟨h1, fun k hk => ?_⟩
      have := h2 k hk; rw [hstep k] at this; exact this
    · refine Or.inr ⟨fun k hk => ?_, h2⟩
      have := h1 k hk; rw [hstep k] at this; exact this
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine Or.inl ⟨h1, fun k hk => ?_⟩
      rw [hstep k]; exact h2 k hk
    · refine Or.inr ⟨fun k hk => ?_, h2⟩
      rw [hstep k]; exact h1 k hk

/-- Output-length term `(sTerm + 1) * aTerm` for `pathForm` and `connForm`. -/
def pathLenTerm (aTerm sTerm : NumTerm) : NumTerm :=
  .mul (.add sTerm .one) aTerm

/-- Pure `Σ^B_0` specification `PATH(E, Y, a, s)` of Cook–Nguyen `VL`: string `Y` of length
`(s + 1) * a` encodes the unique deterministic path trace `P(t, v)` starting at vertex `0`
(`P(0, v) ↔ v = 0`) and advancing via `detEdgeForm E a` (`P(t + 1, v) ↔ ∃ u < a, P(t, u) ∧
detEdge(E, a, u, v)`). -/
def pathForm (E Y : Nat) (aTerm sTerm : NumTerm) : SigmaB0Form :=
  let t := max aTerm.maxVar sTerm.maxVar + 1
  let v := t + 1
  let u := v + 1
  .and
    (.bAll v aTerm (.iff (.mem (.var v) Y) (.eq (.var v) .zero)))
    (.bAll t sTerm (.bAll v aTerm
      (.iff (.mem (.add (.mul (.add (.var t) .one) aTerm) (.var v)) Y)
        (.bEx u aTerm
          (.and (.mem (.add (.mul (.var t) aTerm) (.var u)) Y)
            (detEdgeForm E aTerm (.var u) (.var v)))))))

/-- `pathForm` does not reference any string variable `Z` distinct from `E` and `Y` and absent
from `aTerm` and `sTerm`. -/
theorem pathForm_hasStrVar (E Y Z : Nat) (aTerm sTerm : NumTerm)
    (hZE : Z ≠ E) (hZY : Z ≠ Y)
    (hZa : aTerm.hasStrVar Z = false) (hZs : sTerm.hasStrVar Z = false) :
    (pathForm E Y aTerm sTerm).hasStrVar Z = false := by
  dsimp only [pathForm, detEdgeForm, SigmaB0Form.iff, SigmaB0Form.imp,
    SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hZa, hZs, Ne.symm hZE, Ne.symm hZY]

/-- Renaming `Y` to `Z` inside `pathForm E Y aTerm sTerm` yields `pathForm E Z aTerm sTerm`
whenever `Y ≠ E` and `Y` does not occur in `aTerm` or `sTerm`. -/
theorem sigmaB0RenameStr_pathForm (E Y Z : Nat) (aTerm sTerm : NumTerm)
    (hYE : Y ≠ E) (hYa : aTerm.hasStrVar Y = false) (hYs : sTerm.hasStrVar Y = false) :
    sigmaB0RenameStr Y Z (pathForm E Y aTerm sTerm) = pathForm E Z aTerm sTerm := by
  have ha := numTermRenameStr_unused Y Z aTerm hYa
  have hs := numTermRenameStr_unused Y Z sTerm hYs
  have hEY : (E == Y) = false := decide_eq_false (Ne.symm hYE)
  dsimp only [pathForm, detEdgeForm, SigmaB0Form.iff, SigmaB0Form.imp,
    sigmaB0RenameStr, numTermRenameStr]
  simp [ha, hs, Ne.symm hYE]

/-- Vertex reached at step `t` along the deterministic path starting from `0` in graph `e` on
`[0, a)`. -/
def evalPathPos (e : Word) (a : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => evalDetStep e a (evalPathPos e a t)

/-- Whenever `0 < a`, `evalPathPos e a t < a` for every step `t`. -/
theorem evalPathPos_lt (e : Word) (a : Nat) (ha : 0 < a) : ∀ t : Nat, evalPathPos e a t < a
  | 0 => ha
  | t + 1 => evalDetStep_lt e a (evalPathPos e a t) (evalPathPos_lt e a ha t)

/-- Constructive choice-free standard-model witness for `pathForm`: flattens the `(s + 1)`
one-hot rows `[decide (v = evalPathPos e a t) | v < a]` (`0 ≤ t ≤ s`). -/
def evalPath (e : Word) (a s : Nat) : Word :=
  ((List.range (s + 1)).map fun t =>
    (List.range a).map fun v => decide (v = evalPathPos e a t)).flatten

/-- `evalPath e a s` has exact length `(s + 1) * a`. -/
@[simp] theorem evalPath_length (e : Word) (a s : Nat) :
    (evalPath e a s).length = (s + 1) * a := by
  dsimp only [evalPath]
  rw [flatten_map_const_length _ _ a (fun _ _ => by simp), List.length_range]

/-- Bit lookup in `evalPath e a s`: at `(t, v)` with `t ≤ s`, `v < a`, holds iff
`v = evalPathPos e a t`. -/
theorem evalPath_lookup (e : Word) (a s t v : Nat) (ht : t ≤ s) (hv : v < a) :
    OracleCircuit.lookup (evalPath e a s) (t * a + v) = decide (v = evalPathPos e a t) :=
  lookup_flatten_bool_range (s + 1) a (fun r c => decide (c = evalPathPos e a r)) t v
    (Nat.lt_succ_of_le ht) hv

/-- Choice-free soundness witness: `evalPath (σ E) a s` satisfies `pathForm E Y aTerm sTerm`. -/
theorem sat_pathForm_evalPath (E Y : Nat) (aTerm sTerm : NumTerm)
    (hYE : Y ≠ E) (hYa : aTerm.hasStrVar Y = false) (hYs : sTerm.hasStrVar Y = false)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ (updateEnv σ Y (evalPath (σ E) (aTerm.eval ρ σ) (sTerm.eval ρ σ)))
      (pathForm E Y aTerm sTerm) = true := by
  set a := aTerm.eval ρ σ
  set s := sTerm.eval ρ σ
  set w := evalPath (σ E) a s
  set σ' := updateEnv σ Y w
  have ha' : aTerm.eval ρ σ' = a := numTerm_eval_updateStr_unused' Y w ρ σ aTerm hYa
  have hs' : sTerm.eval ρ σ' = s := numTerm_eval_updateStr_unused' Y w ρ σ sTerm hYs
  have hE' : σ' E = σ E := updateEnv_ne σ w (Ne.symm hYE)
  have hY' : σ' Y = w := updateEnv_same σ Y w
  let t := max aTerm.maxVar sTerm.maxVar + 1
  let v := t + 1
  let u := v + 1
  have hta : aTerm.maxVar < t := by dsimp only [t]; omega
  have hts : sTerm.maxVar < t := by dsimp only [t]; omega
  dsimp only [pathForm, satSigmaB0]
  rw [Bool.and_eq_true]
  constructor
  · simp only [ha', List.all_eq_true, List.mem_range]
    intro vi hvi
    rw [satSigmaB0_iff]
    simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same, hY']
    have hlu := evalPath_lookup (σ E) a s 0 vi (Nat.zero_le s) hvi
    simp only [Nat.zero_mul, Nat.zero_add, evalPathPos] at hlu
    rw [hlu]; exact beq_self_eq_true _
  · simp only [hs', List.all_eq_true, List.mem_range]
    intro ti hti
    have ha_t : aTerm.eval (updateEnv ρ t ti) σ' = a := by
      rw [numTerm_eval_update_gt t ti ρ σ' aTerm hta, ha']
    rw [ha_t]
    intro vi hvi
    set ρ₁ := updateEnv (updateEnv ρ t ti) v vi
    have ha₁ : aTerm.eval ρ₁ σ' = a := by
      rw [numTerm_eval_update_gt v vi _ σ' aTerm (by omega), ha_t]
    have ht₁ : ρ₁ t = ti := by dsimp only [ρ₁]; rw [updateEnv_ne _ _ (by omega), updateEnv_same]
    have hv₁ : ρ₁ v = vi := by dsimp only [ρ₁]; rw [updateEnv_same]
    rw [satSigmaB0_iff]
    have hlhs : satSigmaB0 ρ₁ σ' (.mem (.add (.mul (.add (.var t) .one) aTerm) (.var v)) Y) =
        decide (vi = evalPathPos (σ E) a (ti + 1)) := by
      dsimp only [satSigmaB0]
      have hidx : (NumTerm.add (NumTerm.mul (NumTerm.add (NumTerm.var t) NumTerm.one) aTerm)
          (NumTerm.var v)).eval ρ₁ σ' = (ti + 1) * a + vi := by
        show (ρ₁ t + 1) * aTerm.eval ρ₁ σ' + ρ₁ v = (ti + 1) * a + vi
        rw [ht₁, hv₁, ha₁]
      rw [hidx, hY', evalPath_lookup (σ E) a s (ti + 1) vi (Nat.succ_le_of_lt hti) hvi]
    rw [hlhs]
    have hrhs : satSigmaB0 ρ₁ σ' (.bEx u aTerm
        (.and (.mem (.add (.mul (.var t) aTerm) (.var u)) Y)
          (detEdgeForm E aTerm (.var u) (.var v)))) =
        decide (vi = evalPathPos (σ E) a (ti + 1)) := by
      dsimp only [satSigmaB0]
      rw [ha₁]
      have ha_pos : 0 < a := Nat.lt_of_le_of_lt (Nat.zero_le vi) hvi
      have hpos_lt : evalPathPos (σ E) a ti < a := evalPathPos_lt (σ E) a ha_pos ti
      rcases Decidable.em (vi = evalPathPos (σ E) a (ti + 1)) with hvi_eq | hvi_eq
      · rw [decide_eq_true hvi_eq, List.any_eq_true]
        refine ⟨evalPathPos (σ E) a ti, List.mem_range.mpr hpos_lt, ?_⟩
        set ρ₂ := updateEnv ρ₁ u (evalPathPos (σ E) a ti)
        have ha₂ : aTerm.eval ρ₂ σ' = a := by
          rw [numTerm_eval_update_gt u _ ρ₁ σ' aTerm (by omega), ha₁]
        have ht₂ : ρ₂ t = ti := by dsimp only [ρ₂]; rw [updateEnv_ne _ _ (by omega), ht₁]
        have hv₂ : ρ₂ v = vi := by dsimp only [ρ₂]; rw [updateEnv_ne _ _ (by omega), hv₁]
        have hu₂ : ρ₂ u = evalPathPos (σ E) a ti := updateEnv_same _ _ _
        rw [Bool.and_eq_true]
        constructor
        · have hidx : (NumTerm.add (NumTerm.mul (NumTerm.var t) aTerm) (NumTerm.var u)).eval ρ₂ σ' =
              ti * a + evalPathPos (σ E) a ti := by
            show ρ₂ t * aTerm.eval ρ₂ σ' + ρ₂ u = _; rw [ht₂, ha₂, hu₂]
          rw [hidx, hY', evalPath_lookup (σ E) a s ti _ (Nat.le_of_lt hti) hpos_lt, decide_eq_true rfl]
        · rw [sat_detEdgeForm_iff E aTerm (.var u) (.var v) ρ₂ σ' (by
            show ρ₂ v < aTerm.eval ρ₂ σ'; rw [hv₂, ha₂]; exact hvi)]
          show evalDetStep (σ' E) (aTerm.eval ρ₂ σ') (ρ₂ u) = ρ₂ v
          rw [hE', ha₂, hu₂, hv₂, hvi_eq]; rfl
      · rw [decide_eq_false hvi_eq, Bool.eq_false_iff]
        intro hany
        obtain ⟨ui, hui_mem, hconj⟩ := List.any_eq_true.mp hany
        have hui : ui < a := List.mem_range.mp hui_mem
        set ρ₂ := updateEnv ρ₁ u ui
        have ha₂ : aTerm.eval ρ₂ σ' = a := by
          rw [numTerm_eval_update_gt u _ ρ₁ σ' aTerm (by omega), ha₁]
        have ht₂ : ρ₂ t = ti := by dsimp only [ρ₂]; rw [updateEnv_ne _ _ (by omega), ht₁]
        have hv₂ : ρ₂ v = vi := by dsimp only [ρ₂]; rw [updateEnv_ne _ _ (by omega), hv₁]
        have hu₂ : ρ₂ u = ui := updateEnv_same _ _ _
        rw [Bool.and_eq_true] at hconj
        have hidx : (NumTerm.add (NumTerm.mul (NumTerm.var t) aTerm) (NumTerm.var u)).eval ρ₂ σ' =
            ti * a + ui := by
          show ρ₂ t * aTerm.eval ρ₂ σ' + ρ₂ u = _; rw [ht₂, ha₂, hu₂]
        have h1 := hconj.1
        rw [hidx, hY', evalPath_lookup (σ E) a s ti ui (Nat.le_of_lt hti) hui,
          decide_eq_true_eq] at h1
        have h2 := (sat_detEdgeForm_iff E aTerm (.var u) (.var v) ρ₂ σ' (by
          show ρ₂ v < aTerm.eval ρ₂ σ'; rw [hv₂, ha₂]; exact hvi)).mp hconj.2
        change evalDetStep (σ' E) (aTerm.eval ρ₂ σ') (ρ₂ u) = ρ₂ v at h2
        rw [hE', ha₂, hu₂, hv₂, h1] at h2
        exact hvi_eq h2.symm
    rw [hrhs]; exact beq_self_eq_true _

/-- Genuine `SOForm` representation of the `VL` `PATH` axiom instance for graph `E`, vertex bound
`aTerm`, and step bound `sTerm`. -/
def pathAxiomSOForm (E Y : Nat) (aTerm sTerm : NumTerm) : SOForm :=
  .exStr Y (pathLenTerm aTerm sTerm) (.s0 (pathForm E Y aTerm sTerm))

/-- Closed universally-quantified `SOForm` sentence for `PATH`: for all `a < B`, `s < B`, and
all graph strings `E ≤ a * a`, there exists a path trace `Y ≤ (s + 1) * a` satisfying `pathForm`. -/
def pathUniversalSOForm (B : NumTerm) : SOForm :=
  let aVar := B.maxVar + 1
  let sVar := aVar + 1
  .bAll aVar B (.bAll sVar B
    (.allStr 0 (.mul (.var aVar) (.var aVar))
      (pathAxiomSOForm 0 1 (.var aVar) (.var sVar))))

/-- Standard-model validity of the closed `SOForm` sentence `pathUniversalSOForm B`. -/
theorem pathUniversalSOForm_valid (B : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word) :
    SOSat ρ σ (pathUniversalSOForm B) := by
  intro a _ s _ e _
  refine ⟨evalPath e a s, by rw [evalPath_length]; simp [pathLenTerm, NumTerm.eval, NumTerm.evalLen, updateEnv], ?_⟩
  have hsat := sat_pathForm_evalPath 0 1 (.var (B.maxVar + 1)) (.var (B.maxVar + 2))
    (by decide) rfl rfl
    (updateEnv (updateEnv ρ (B.maxVar + 1) a) (B.maxVar + 2) s) (updateEnv σ 0 e)
  have h1 : (NumTerm.var (B.maxVar + 1)).eval
      (updateEnv (updateEnv ρ (B.maxVar + 1) a) (B.maxVar + 2) s) (updateEnv σ 0 e) = a := by
    simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
  have h2 : (NumTerm.var (B.maxVar + 2)).eval
      (updateEnv (updateEnv ρ (B.maxVar + 1) a) (B.maxVar + 2) s) (updateEnv σ 0 e) = s := by
    simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
  have h3 : updateEnv σ 0 e 0 = e := updateEnv_same σ 0 e
  rw [h1, h2, h3] at hsat
  exact hsat

/-! ## Section 3: `CONN` (`VNL` Axiom) — Specification, Witness, & `SOForm` -/

/-- Pure `Σ^B_0` specification `CONN(E, Y, a, s)` of Cook–Nguyen `VNL`: string `Y` of length
`(s + 1) * a` encodes the BFS reachability matrix `R(d, v)` from vertex `0` in directed graph `E`
on `[0, a)` (`R(0, v) ↔ v = 0` and `R(d + 1, v) ↔ R(d, v) ∨ ∃ u < a, R(d, u) ∧ E(u, v)`). -/
def connForm (E Y : Nat) (aTerm sTerm : NumTerm) : SigmaB0Form :=
  let d := max aTerm.maxVar sTerm.maxVar + 1
  let v := d + 1
  let u := v + 1
  .and
    (.bAll v aTerm (.iff (.mem (.var v) Y) (.eq (.var v) .zero)))
    (.bAll d sTerm (.bAll v aTerm
      (.iff (.mem (.add (.mul (.add (.var d) .one) aTerm) (.var v)) Y)
        (.or (.mem (.add (.mul (.var d) aTerm) (.var v)) Y)
          (.bEx u aTerm
            (.and (.mem (.add (.mul (.var d) aTerm) (.var u)) Y)
              (.mem (.add (.mul (.var u) aTerm) (.var v)) E)))))))

/-- `connForm` does not reference any string variable `Z` distinct from `E` and `Y` and absent
from `aTerm` and `sTerm`. -/
theorem connForm_hasStrVar (E Y Z : Nat) (aTerm sTerm : NumTerm)
    (hZE : Z ≠ E) (hZY : Z ≠ Y)
    (hZa : aTerm.hasStrVar Z = false) (hZs : sTerm.hasStrVar Z = false) :
    (connForm E Y aTerm sTerm).hasStrVar Z = false := by
  dsimp only [connForm, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hZa, hZs, Ne.symm hZE, Ne.symm hZY]

/-- Renaming `Y` to `Z` inside `connForm E Y aTerm sTerm` yields `connForm E Z aTerm sTerm`
whenever `Y ≠ E` and `Y` does not occur in `aTerm` or `sTerm`. -/
theorem sigmaB0RenameStr_connForm (E Y Z : Nat) (aTerm sTerm : NumTerm)
    (hYE : Y ≠ E) (hYa : aTerm.hasStrVar Y = false) (hYs : sTerm.hasStrVar Y = false) :
    sigmaB0RenameStr Y Z (connForm E Y aTerm sTerm) = connForm E Z aTerm sTerm := by
  have ha := numTermRenameStr_unused Y Z aTerm hYa
  have hs := numTermRenameStr_unused Y Z sTerm hYs
  dsimp only [connForm, SigmaB0Form.iff, SigmaB0Form.imp, sigmaB0RenameStr, numTermRenameStr]
  simp [ha, hs, Ne.symm hYE]

/-- Row `d` of the BFS reachability matrix of graph `e` on `[0, a)` starting from vertex `0`. -/
def evalConnRow (e : Word) (a : Nat) : Nat → Word
  | 0 => (List.range a).map fun v => decide (v = 0)
  | d + 1 =>
      let prev := evalConnRow e a d
      (List.range a).map fun v =>
        OracleCircuit.lookup prev v ||
          (List.range a).any fun u =>
            OracleCircuit.lookup prev u && OracleCircuit.lookup e (u * a + v)

/-- Every BFS row `evalConnRow e a d` has length exactly `a`. -/
@[simp] theorem evalConnRow_length (e : Word) (a : Nat) : ∀ d : Nat, (evalConnRow e a d).length = a
  | 0 => by simp [evalConnRow]
  | _ + 1 => by simp [evalConnRow]

/-- Constructive choice-free standard-model witness for `connForm`: flattens the `(s + 1)` BFS
rows `evalConnRow e a 0, …, evalConnRow e a s`. -/
def evalConn (e : Word) (a s : Nat) : Word :=
  ((List.range (s + 1)).map (evalConnRow e a)).flatten

/-- `evalConn e a s` has exact length `(s + 1) * a`. -/
@[simp] theorem evalConn_length (e : Word) (a s : Nat) :
    (evalConn e a s).length = (s + 1) * a := by
  dsimp only [evalConn]
  rw [flatten_map_const_length _ _ a (fun _ _ => evalConnRow_length e a _), List.length_range]

/-- Bit lookup in `evalConn e a s` at `(d, v)` (`d ≤ s`, `v < a`). -/
theorem evalConn_lookup (e : Word) (a s d v : Nat) (hd : d ≤ s) (hv : v < a) :
    OracleCircuit.lookup (evalConn e a s) (d * a + v) =
      OracleCircuit.lookup (evalConnRow e a d) v :=
  lookup_flatten_word_range (s + 1) a (evalConnRow e a) (fun r _ => evalConnRow_length e a r)
    d v (Nat.lt_succ_of_le hd) hv

/-- Choice-free soundness witness: `evalConn (σ E) a s` satisfies `connForm E Y aTerm sTerm`. -/
theorem sat_connForm_evalConn (E Y : Nat) (aTerm sTerm : NumTerm)
    (hYE : Y ≠ E) (hYa : aTerm.hasStrVar Y = false) (hYs : sTerm.hasStrVar Y = false)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ (updateEnv σ Y (evalConn (σ E) (aTerm.eval ρ σ) (sTerm.eval ρ σ)))
      (connForm E Y aTerm sTerm) = true := by
  set a := aTerm.eval ρ σ
  set s := sTerm.eval ρ σ
  set w := evalConn (σ E) a s
  set σ' := updateEnv σ Y w
  have ha' : aTerm.eval ρ σ' = a := numTerm_eval_updateStr_unused' Y w ρ σ aTerm hYa
  have hs' : sTerm.eval ρ σ' = s := numTerm_eval_updateStr_unused' Y w ρ σ sTerm hYs
  have hE' : σ' E = σ E := updateEnv_ne σ w (Ne.symm hYE)
  have hY' : σ' Y = w := updateEnv_same σ Y w
  let d := max aTerm.maxVar sTerm.maxVar + 1
  let v := d + 1
  let u := v + 1
  have hda : aTerm.maxVar < d := by dsimp only [d]; omega
  dsimp only [connForm, satSigmaB0]
  rw [Bool.and_eq_true]
  constructor
  · simp only [ha', List.all_eq_true, List.mem_range]
    intro vi hvi
    rw [satSigmaB0_iff]
    simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same, hY']
    have hlu := evalConn_lookup (σ E) a s 0 vi (Nat.zero_le s) hvi
    simp only [Nat.zero_mul, Nat.zero_add] at hlu
    rw [hlu]
    dsimp only [OracleCircuit.lookup, evalConnRow]
    rw [List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hvi),
      Option.getD_some, List.getElem_map, List.getElem_range]
    exact beq_self_eq_true _
  · simp only [hs', List.all_eq_true, List.mem_range]
    intro di hdi
    have ha_d : aTerm.eval (updateEnv ρ d di) σ' = a := by
      rw [numTerm_eval_update_gt d di ρ σ' aTerm hda, ha']
    rw [ha_d]
    intro vi hvi
    set ρ₁ := updateEnv (updateEnv ρ d di) v vi
    have ha₁ : aTerm.eval ρ₁ σ' = a := by
      rw [numTerm_eval_update_gt v vi _ σ' aTerm (by omega), ha_d]
    have hd₁ : ρ₁ d = di := by dsimp only [ρ₁]; rw [updateEnv_ne _ _ (by omega), updateEnv_same]
    have hv₁ : ρ₁ v = vi := by dsimp only [ρ₁]; rw [updateEnv_same]
    rw [satSigmaB0_iff]
    have hlhs : satSigmaB0 ρ₁ σ' (.mem (.add (.mul (.add (.var d) .one) aTerm) (.var v)) Y) =
        OracleCircuit.lookup (evalConnRow (σ E) a (di + 1)) vi := by
      dsimp only [satSigmaB0]
      have hidx : (NumTerm.add (NumTerm.mul (NumTerm.add (NumTerm.var d) NumTerm.one) aTerm)
          (NumTerm.var v)).eval ρ₁ σ' = (di + 1) * a + vi := by
        show (ρ₁ d + 1) * aTerm.eval ρ₁ σ' + ρ₁ v = _; rw [hd₁, hv₁, ha₁]
      rw [hidx, hY', evalConn_lookup (σ E) a s (di + 1) vi (Nat.succ_le_of_lt hdi) hvi]
    have hrhs1 : satSigmaB0 ρ₁ σ' (.mem (.add (.mul (.var d) aTerm) (.var v)) Y) =
        OracleCircuit.lookup (evalConnRow (σ E) a di) vi := by
      dsimp only [satSigmaB0]
      have hidx : (NumTerm.add (NumTerm.mul (NumTerm.var d) aTerm) (NumTerm.var v)).eval ρ₁ σ' =
          di * a + vi := by
        show ρ₁ d * aTerm.eval ρ₁ σ' + ρ₁ v = _; rw [hd₁, hv₁, ha₁]
      rw [hidx, hY', evalConn_lookup (σ E) a s di vi (Nat.le_of_lt hdi) hvi]
    have hrhs2 : satSigmaB0 ρ₁ σ' (.bEx u aTerm
        (.and (.mem (.add (.mul (.var d) aTerm) (.var u)) Y)
          (.mem (.add (.mul (.var u) aTerm) (.var v)) E))) =
        (List.range a).any (fun ui =>
          OracleCircuit.lookup (evalConnRow (σ E) a di) ui &&
            OracleCircuit.lookup (σ E) (ui * a + vi)) := by
      dsimp only [satSigmaB0]; rw [ha₁]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range]
      refine exists_congr fun ui => and_congr_right fun hui => ?_
      set ρ₂ := updateEnv ρ₁ u ui
      have ha₂ : aTerm.eval ρ₂ σ' = a := by
        rw [numTerm_eval_update_gt u ui ρ₁ σ' aTerm (by omega), ha₁]
      have hd₂ : ρ₂ d = di := by dsimp only [ρ₂]; rw [updateEnv_ne _ _ (by omega), hd₁]
      have hv₂ : ρ₂ v = vi := by dsimp only [ρ₂]; rw [updateEnv_ne _ _ (by omega), hv₁]
      have hu₂ : ρ₂ u = ui := updateEnv_same _ _ _
      have hidx1 : (NumTerm.add (NumTerm.mul (NumTerm.var d) aTerm) (NumTerm.var u)).eval ρ₂ σ' =
          di * a + ui := by
        show ρ₂ d * aTerm.eval ρ₂ σ' + ρ₂ u = _; rw [hd₂, ha₂, hu₂]
      have hidx2 : (NumTerm.add (NumTerm.mul (NumTerm.var u) aTerm) (NumTerm.var v)).eval ρ₂ σ' =
          ui * a + vi := by
        show ρ₂ u * aTerm.eval ρ₂ σ' + ρ₂ v = _; rw [hu₂, ha₂, hv₂]
      rw [hidx1, hidx2, hY', hE', evalConn_lookup (σ E) a s di ui (Nat.le_of_lt hdi) hui]
    rw [hlhs]
    have hrhs_or : satSigmaB0 ρ₁ σ' (.or (.mem (.add (.mul (.var d) aTerm) (.var v)) Y)
        (.bEx u aTerm (.and (.mem (.add (.mul (.var d) aTerm) (.var u)) Y)
          (.mem (.add (.mul (.var u) aTerm) (.var v)) E)))) =
        (OracleCircuit.lookup (evalConnRow (σ E) a di) vi ||
          (List.range a).any (fun ui =>
            OracleCircuit.lookup (evalConnRow (σ E) a di) ui &&
              OracleCircuit.lookup (σ E) (ui * a + vi))) := by
      dsimp only [satSigmaB0]; rw [← hrhs1, ← hrhs2]; rfl
    rw [hrhs_or]
    dsimp only [OracleCircuit.lookup, evalConnRow]
    rw [List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hvi),
      Option.getD_some, List.getElem_map, List.getElem_range]
    exact beq_self_eq_true _

/-- Genuine `SOForm` representation of the `VNL` `CONN` axiom instance. -/
def connAxiomSOForm (E Y : Nat) (aTerm sTerm : NumTerm) : SOForm :=
  .exStr Y (pathLenTerm aTerm sTerm) (.s0 (connForm E Y aTerm sTerm))

/-- Closed universally-quantified `SOForm` sentence for `CONN`. -/
def connUniversalSOForm (B : NumTerm) : SOForm :=
  let aVar := B.maxVar + 1
  let sVar := aVar + 1
  .bAll aVar B (.bAll sVar B
    (.allStr 0 (.mul (.var aVar) (.var aVar))
      (connAxiomSOForm 0 1 (.var aVar) (.var sVar))))

/-- Standard-model validity of the closed `SOForm` sentence `connUniversalSOForm B`. -/
theorem connUniversalSOForm_valid (B : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word) :
    SOSat ρ σ (connUniversalSOForm B) := by
  intro a _ s _ e _
  refine ⟨evalConn e a s, by rw [evalConn_length]; simp [pathLenTerm, NumTerm.eval, NumTerm.evalLen, updateEnv], ?_⟩
  have hsat := sat_connForm_evalConn 0 1 (.var (B.maxVar + 1)) (.var (B.maxVar + 2))
    (by decide) rfl rfl
    (updateEnv (updateEnv ρ (B.maxVar + 1) a) (B.maxVar + 2) s) (updateEnv σ 0 e)
  have h1 : (NumTerm.var (B.maxVar + 1)).eval
      (updateEnv (updateEnv ρ (B.maxVar + 1) a) (B.maxVar + 2) s) (updateEnv σ 0 e) = a := by
    simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
  have h2 : (NumTerm.var (B.maxVar + 2)).eval
      (updateEnv (updateEnv ρ (B.maxVar + 1) a) (B.maxVar + 2) s) (updateEnv σ 0 e) = s := by
    simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
  have h3 : updateEnv σ 0 e 0 = e := updateEnv_same σ 0 e
  rw [h1, h2, h3] at hsat
  exact hsat

/-! ## Section 4: `MATPOW` (`VNC²` Axiom) — Specification, Witness, & `SOForm` -/

/-- Output-length term `(2 * qTerm) * aTerm * aTerm` for `matPowForm`. -/
def matPowLenTerm (aTerm qTerm : NumTerm) : NumTerm :=
  .mul (.mul (.add qTerm qTerm) aTerm) aTerm

/-- Flat bit index `(p * aTerm + u) * aTerm + v` inside a `MATPOW` table. -/
def matPowIdx (aTerm p u v : NumTerm) : NumTerm :=
  .add (.mul (.add (.mul p aTerm) u) aTerm) v

/-- Pure `Σ^B_0` Savitch repeated Boolean matrix-squaring specification `MATPOW(E, Y, a, q)` of
`VNC²`: on heap-indexed scale layers `1 ≤ p < 2 * q`, base layers `q ≤ p < 2 * q` hold the
reflexive adjacency matrix `u = v ∨ E(u, v)`, and internal layers `1 ≤ p < q` square layer
`2 * p` via `M(p, u, v) ↔ ∃ w < a, M(2 * p, u, w) ∧ M(2 * p, w, v)`. -/
def matPowForm (E Y : Nat) (aTerm qTerm : NumTerm) : SigmaB0Form :=
  let p := max aTerm.maxVar qTerm.maxVar + 1
  let u := p + 1
  let v := u + 1
  let w := v + 1
  let twoQ := .add qTerm qTerm
  let twoP := .add (.var p) (.var p)
  .bAll p twoQ (.bAll u aTerm (.bAll v aTerm
    (.and
      (.imp (.le qTerm (.var p))
        (.iff (.mem (matPowIdx aTerm (.var p) (.var u) (.var v)) Y)
          (.or (.eq (.var u) (.var v)) (.mem (.add (.mul (.var u) aTerm) (.var v)) E))))
      (.imp (.and (.lt .zero (.var p)) (.lt (.var p) qTerm))
        (.iff (.mem (matPowIdx aTerm (.var p) (.var u) (.var v)) Y)
          (.bEx w aTerm
            (.and (.mem (matPowIdx aTerm twoP (.var u) (.var w)) Y)
              (.mem (matPowIdx aTerm twoP (.var w) (.var v)) Y))))))))

/-- `matPowForm` does not reference any string variable `Z` distinct from `E` and `Y` and absent
from `aTerm` and `qTerm`. -/
theorem matPowForm_hasStrVar (E Y Z : Nat) (aTerm qTerm : NumTerm)
    (hZE : Z ≠ E) (hZY : Z ≠ Y)
    (hZa : aTerm.hasStrVar Z = false) (hZq : qTerm.hasStrVar Z = false) :
    (matPowForm E Y aTerm qTerm).hasStrVar Z = false := by
  dsimp only [matPowForm, matPowIdx, SigmaB0Form.iff, SigmaB0Form.imp,
    SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hZa, hZq, Ne.symm hZE, Ne.symm hZY]

/-- Renaming `Y` to `Z` inside `matPowForm E Y aTerm qTerm` yields `matPowForm E Z aTerm qTerm`
whenever `Y ≠ E` and `Y` does not occur in `aTerm` or `qTerm`. -/
theorem sigmaB0RenameStr_matPowForm (E Y Z : Nat) (aTerm qTerm : NumTerm)
    (hYE : Y ≠ E) (hYa : aTerm.hasStrVar Y = false) (hYq : qTerm.hasStrVar Y = false) :
    sigmaB0RenameStr Y Z (matPowForm E Y aTerm qTerm) = matPowForm E Z aTerm qTerm := by
  have ha := numTermRenameStr_unused Y Z aTerm hYa
  have hq := numTermRenameStr_unused Y Z qTerm hYq
  dsimp only [matPowForm, matPowIdx, SigmaB0Form.iff, SigmaB0Form.imp,
    sigmaB0RenameStr, numTermRenameStr]
  simp [ha, hq, Ne.symm hYE]

/-- Fuel-bounded recursive evaluator computing the `a * a`-bit Boolean matrix at heap scale `p`. -/
def evalMatPowLayer (e : Word) (a q : Nat) : Nat → Nat → Word
  | 0, _ => List.replicate (a * a) false
  | fuel + 1, p =>
      if q ≤ p then
        ((List.range a).map fun u =>
          (List.range a).map fun v => decide (u = v) || OracleCircuit.lookup e (u * a + v)).flatten
      else if 0 < p then
        let child := evalMatPowLayer e a q fuel (2 * p)
        ((List.range a).map fun u =>
          (List.range a).map fun v =>
            (List.range a).any fun w =>
              OracleCircuit.lookup child (u * a + w) &&
                OracleCircuit.lookup child (w * a + v)).flatten
      else
        List.replicate (a * a) false

/-- Every layer `evalMatPowLayer e a q fuel p` has exact length `a * a`. -/
theorem evalMatPowLayer_length (e : Word) (a q : Nat) :
    ∀ fuel p : Nat, (evalMatPowLayer e a q fuel p).length = a * a
  | 0, _ => List.length_replicate
  | fuel + 1, p => by
      dsimp only [evalMatPowLayer]
      split_ifs
      · rw [flatten_map_const_length _ _ a (fun _ _ => by simp), List.length_range]
      · rw [flatten_map_const_length _ _ a (fun _ _ => by simp), List.length_range]
      · exact List.length_replicate

/-- Fuel irrelevance for `evalMatPowLayer`: any two fuels `f₁, f₂ > 2 * q - p` (with `p < 2 * q`)
compute the exact same layer matrix. -/
theorem evalMatPowLayer_fuel_irrel (e : Word) (a q : Nat) :
    ∀ (f₁ f₂ p : Nat), p < 2 * q → 2 * q - p ≤ f₁ → 2 * q - p ≤ f₂ →
      evalMatPowLayer e a q f₁ p = evalMatPowLayer e a q f₂ p
  | 0, _, p, hp, h1, _ => by omega
  | _, 0, p, hp, _, h2 => by omega
  | f₁ + 1, f₂ + 1, p, hp, h1, h2 => by
      dsimp only [evalMatPowLayer]
      split_ifs with hqp hp0
      · rfl
      · have h2p_lt : 2 * p < 2 * q := by omega
        have hchild := evalMatPowLayer_fuel_irrel e a q f₁ f₂ (2 * p) h2p_lt (by omega) (by omega)
        rw [hchild]
      · rfl

/-- Constructive choice-free standard-model witness for `matPowForm`. -/
def evalMatPow (e : Word) (a q : Nat) : Word :=
  ((List.range (2 * q)).map fun p => evalMatPowLayer e a q (2 * q - p) p).flatten

/-- `evalMatPow e a q` has exact length `(2 * q) * a * a`. -/
@[simp] theorem evalMatPow_length (e : Word) (a q : Nat) :
    (evalMatPow e a q).length = (2 * q) * a * a := by
  dsimp only [evalMatPow]
  rw [flatten_map_const_length _ _ (a * a) (fun r _ => evalMatPowLayer_length e a q _ r),
    List.length_range, ← Nat.mul_assoc]

/-- Bit lookup in `evalMatPow e a q` at `(p, u, v)` (`p < 2 * q`, `u < a`, `v < a`). -/
theorem evalMatPow_lookup (e : Word) (a q p u v : Nat) (hp : p < 2 * q) (hu : u < a) (hv : v < a) :
    OracleCircuit.lookup (evalMatPow e a q) ((p * a + u) * a + v) =
      OracleCircuit.lookup (evalMatPowLayer e a q (2 * q - p) p) (u * a + v) := by
  have hidx : (p * a + u) * a + v = p * (a * a) + (u * a + v) := by
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have huv : u * a + v < a * a := by
    have h1 : (u + 1) * a ≤ a * a := Nat.mul_le_mul_right a hu
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  rw [hidx]
  exact lookup_flatten_word_range (2 * q) (a * a)
    (fun r => evalMatPowLayer e a q (2 * q - r) r)
    (fun r _ => evalMatPowLayer_length e a q _ r) p (u * a + v) hp huv

/-- Choice-free soundness witness: `evalMatPow (σ E) a q` satisfies `matPowForm E Y aTerm qTerm`. -/
theorem sat_matPowForm_evalMatPow (E Y : Nat) (aTerm qTerm : NumTerm)
    (hYE : Y ≠ E) (hYa : aTerm.hasStrVar Y = false) (hYq : qTerm.hasStrVar Y = false)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ (updateEnv σ Y (evalMatPow (σ E) (aTerm.eval ρ σ) (qTerm.eval ρ σ)))
      (matPowForm E Y aTerm qTerm) = true := by
  set a := aTerm.eval ρ σ
  set q := qTerm.eval ρ σ
  set w := evalMatPow (σ E) a q
  set σ' := updateEnv σ Y w
  have ha' : aTerm.eval ρ σ' = a := numTerm_eval_updateStr_unused' Y w ρ σ aTerm hYa
  have hq' : qTerm.eval ρ σ' = q := numTerm_eval_updateStr_unused' Y w ρ σ qTerm hYq
  have hE' : σ' E = σ E := updateEnv_ne σ w (Ne.symm hYE)
  have hY' : σ' Y = w := updateEnv_same σ Y w
  let p := max aTerm.maxVar qTerm.maxVar + 1
  let u := p + 1
  let v := u + 1
  let wVar := v + 1
  have hpa : aTerm.maxVar < p := by dsimp only [p]; omega
  have hpq : qTerm.maxVar < p := by dsimp only [p]; omega
  dsimp only [matPowForm, satSigmaB0]
  have h2q : (NumTerm.add qTerm qTerm).eval ρ σ' = 2 * q := by
    show qTerm.eval ρ σ' + qTerm.eval ρ σ' = 2 * q; rw [hq']; omega
  rw [h2q, List.all_eq_true]
  intro pi hpi_mem
  have hpi : pi < 2 * q := List.mem_range.mp hpi_mem
  have ha_p : aTerm.eval (updateEnv ρ p pi) σ' = a := by
    rw [numTerm_eval_update_gt p pi ρ σ' aTerm hpa, ha']
  have hq_p : qTerm.eval (updateEnv ρ p pi) σ' = q := by
    rw [numTerm_eval_update_gt p pi ρ σ' qTerm hpq, hq']
  rw [ha_p, List.all_eq_true]
  intro ui hui_mem
  have hui : ui < a := List.mem_range.mp hui_mem
  have ha_pu : aTerm.eval (updateEnv (updateEnv ρ p pi) u ui) σ' = a := by
    rw [numTerm_eval_update_gt u ui _ σ' aTerm (by omega), ha_p]
  rw [ha_pu, List.all_eq_true]
  intro vi hvi_mem
  have hvi : vi < a := List.mem_range.mp hvi_mem
  set ρ₁ := updateEnv (updateEnv (updateEnv ρ p pi) u ui) v vi
  have ha₁ : aTerm.eval ρ₁ σ' = a := by
    rw [numTerm_eval_update_gt v vi _ σ' aTerm (by omega), ha_pu]
  have hq₁ : qTerm.eval ρ₁ σ' = q := by
    rw [numTerm_eval_update_gt v vi _ σ' qTerm (by omega),
        numTerm_eval_update_gt u ui _ σ' qTerm (by omega), hq_p]
  have hp₁ : ρ₁ p = pi := by
    dsimp only [ρ₁]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same]
  have hu₁ : ρ₁ u = ui := by
    dsimp only [ρ₁]; rw [updateEnv_ne _ _ (by omega), updateEnv_same]
  have hv₁ : ρ₁ v = vi := updateEnv_same _ _ _
  have hlhs : satSigmaB0 ρ₁ σ' (.mem (matPowIdx aTerm (.var p) (.var u) (.var v)) Y) =
      OracleCircuit.lookup (evalMatPowLayer (σ E) a q (2 * q - pi) pi) (ui * a + vi) := by
    dsimp only [satSigmaB0]
    have hidx : (matPowIdx aTerm (.var p) (.var u) (.var v)).eval ρ₁ σ' = (pi * a + ui) * a + vi := by
      show (ρ₁ p * aTerm.eval ρ₁ σ' + ρ₁ u) * aTerm.eval ρ₁ σ' + ρ₁ v = _
      rw [hp₁, ha₁, hu₁, hv₁]
    rw [hidx, hY', evalMatPow_lookup (σ E) a q pi ui vi hpi hui hvi]
  rw [Bool.and_eq_true]
  constructor
  · rw [satSigmaB0_imp, Bool.or_eq_true, Bool.not_eq_true']
    rcases Decidable.em (q ≤ pi) with hqp | hqp
    · right
      rw [satSigmaB0_iff, hlhs]
      have hfuel : 2 * q - pi = (2 * q - pi - 1) + 1 := by omega
      rw [hfuel]; dsimp only [evalMatPowLayer]; simp only [hqp, ↓reduceIte]
      rw [lookup_flatten_bool_range a a _ ui vi hui hvi]
      dsimp only [satSigmaB0]
      have hidx : (NumTerm.add (NumTerm.mul (NumTerm.var u) aTerm) (NumTerm.var v)).eval ρ₁ σ' =
          ui * a + vi := by
        show ρ₁ u * aTerm.eval ρ₁ σ' + ρ₁ v = _; rw [hu₁, ha₁, hv₁]
      have huv_eq : (NumTerm.var u).eval ρ₁ σ' = ui ∧ (NumTerm.var v).eval ρ₁ σ' = vi :=
        ⟨hu₁, hv₁⟩
      rw [huv_eq.1, huv_eq.2, hidx, hE']
      exact beq_self_eq_true _
    · left
      dsimp only [satSigmaB0]
      change decide (qTerm.eval ρ₁ σ' ≤ ρ₁ p) = false
      rw [hq₁, hp₁, decide_eq_false hqp]
  · rw [satSigmaB0_imp, Bool.or_eq_true, Bool.not_eq_true']
    rcases Decidable.em (0 < pi ∧ pi < q) with hlt | hlt
    · right
      obtain ⟨hp0, hpq_lt⟩ := hlt
      rw [satSigmaB0_iff, hlhs]
      have hfuel : 2 * q - pi = (2 * q - pi - 1) + 1 := by omega
      rw [hfuel]; dsimp only [evalMatPowLayer]
      simp only [show ¬(q ≤ pi) by omega, hp0, ↓reduceIte]
      rw [lookup_flatten_bool_range a a _ ui vi hui hvi]
      have hchild : evalMatPowLayer (σ E) a q (2 * q - pi - 1) (2 * pi) =
          evalMatPowLayer (σ E) a q (2 * q - 2 * pi) (2 * pi) :=
        evalMatPowLayer_fuel_irrel (σ E) a q _ _ (2 * pi) (by omega) (by omega) (Nat.le_refl _)
      rw [hchild]
      dsimp only [satSigmaB0]; rw [ha₁]
      apply beq_iff_eq.mpr
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range]
      refine exists_congr fun wi => and_congr_right fun hwi => ?_
      set ρ₂ := updateEnv ρ₁ wVar wi
      have ha₂ : aTerm.eval ρ₂ σ' = a := by
        rw [numTerm_eval_update_gt wVar wi ρ₁ σ' aTerm (by omega), ha₁]
      have hp₂ : ρ₂ p = pi := by dsimp only [ρ₂]; rw [updateEnv_ne _ _ (by omega), hp₁]
      have hu₂ : ρ₂ u = ui := by dsimp only [ρ₂]; rw [updateEnv_ne _ _ (by omega), hu₁]
      have hv₂ : ρ₂ v = vi := by dsimp only [ρ₂]; rw [updateEnv_ne _ _ (by omega), hv₁]
      have hw₂ : ρ₂ wVar = wi := updateEnv_same _ _ _
      have hidx1 : (matPowIdx aTerm (.add (.var p) (.var p)) (.var u) (.var wVar)).eval ρ₂ σ' =
          ((2 * pi) * a + ui) * a + wi := by
        show ((ρ₂ p + ρ₂ p) * aTerm.eval ρ₂ σ' + ρ₂ u) * aTerm.eval ρ₂ σ' + ρ₂ wVar = _
        rw [hp₂, ha₂, hu₂, hw₂, Nat.two_mul]
      have hidx2 : (matPowIdx aTerm (.add (.var p) (.var p)) (.var wVar) (.var v)).eval ρ₂ σ' =
          ((2 * pi) * a + wi) * a + vi := by
        show ((ρ₂ p + ρ₂ p) * aTerm.eval ρ₂ σ' + ρ₂ wVar) * aTerm.eval ρ₂ σ' + ρ₂ v = _
        rw [hp₂, ha₂, hw₂, hv₂, Nat.two_mul]
      rw [hidx1, hidx2, hY',
          evalMatPow_lookup (σ E) a q (2 * pi) ui wi (by omega) hui hwi,
          evalMatPow_lookup (σ E) a q (2 * pi) wi vi (by omega) hwi hvi]
    · left
      dsimp only [satSigmaB0]
      change (decide (0 < ρ₁ p) && decide (ρ₁ p < qTerm.eval ρ₁ σ')) = false
      rw [hp₁, hq₁]
      cases h1 : decide (0 < pi) <;> cases h2 : decide (pi < q) <;> simp at h1 h2 ⊢
      exact absurd ⟨h1, h2⟩ hlt

/-- Genuine `SOForm` representation of the `VNC²` `MATPOW` axiom instance. -/
def matPowAxiomSOForm (E Y : Nat) (aTerm qTerm : NumTerm) : SOForm :=
  .exStr Y (matPowLenTerm aTerm qTerm) (.s0 (matPowForm E Y aTerm qTerm))

/-- Closed universally-quantified `SOForm` sentence for `MATPOW`. -/
def matPowUniversalSOForm (B : NumTerm) : SOForm :=
  let aVar := B.maxVar + 1
  let qVar := aVar + 1
  .bAll aVar B (.bAll qVar B
    (.allStr 0 (.mul (.var aVar) (.var aVar))
      (matPowAxiomSOForm 0 1 (.var aVar) (.var qVar))))

/-- Standard-model validity of the closed `SOForm` sentence `matPowUniversalSOForm B`. -/
theorem matPowUniversalSOForm_valid (B : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word) :
    SOSat ρ σ (matPowUniversalSOForm B) := by
  intro a _ q _ e _
  refine ⟨evalMatPow e a q, by
    rw [evalMatPow_length]
    simp [matPowLenTerm, NumTerm.eval, NumTerm.evalLen, updateEnv, Nat.two_mul], ?_⟩
  have hsat := sat_matPowForm_evalMatPow 0 1 (.var (B.maxVar + 1)) (.var (B.maxVar + 2))
    (by decide) rfl rfl
    (updateEnv (updateEnv ρ (B.maxVar + 1) a) (B.maxVar + 2) q) (updateEnv σ 0 e)
  have h1 : (NumTerm.var (B.maxVar + 1)).eval
      (updateEnv (updateEnv ρ (B.maxVar + 1) a) (B.maxVar + 2) q) (updateEnv σ 0 e) = a := by
    simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
  have h2 : (NumTerm.var (B.maxVar + 2)).eval
      (updateEnv (updateEnv ρ (B.maxVar + 1) a) (B.maxVar + 2) q) (updateEnv σ 0 e) = q := by
    simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
  have h3 : updateEnv σ 0 e 0 = e := updateEnv_same σ 0 e
  rw [h1, h2, h3] at hsat
  exact hsat

/-! ## Section 5: Unified 7-Tier Cook–Nguyen Sequent Calculus (`VL`, `VNL`, `VNC²`) -/

/-- The complete 7-tier Cook–Nguyen (2010) second-order bounded-arithmetic lattice:
`V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ VL ⊆ VNL ⊆ VNC² ⊆ V¹`. -/
inductive CookNguyenTheory : Type where
  | v0
  | vtc0
  | vnc1
  | vl
  | vnl
  | vnc2
  | v1
  deriving DecidableEq, Repr

/-- Embeds the 4-theory enum `BoundArithTheory` into the 7-tier `CookNguyenTheory`. -/
def toCookNguyen : BoundArithTheory → CookNguyenTheory
  | .v0 => .v0
  | .vtc0 => .vtc0
  | .vnc1 => .vnc1
  | .v1 => .v1

/-- Unified two-sorted `Σ^B_1` sequent calculus `CookNguyenProof T L Γ Δ` over all seven
Cook–Nguyen theories `T ∈ {V⁰, VTC⁰, VNC¹, VL, VNL, VNC², V¹}`:
- `V⁰`: `2-BASIC` + `Σ^B_0`-`IND` (`ofV0`, `ofV0Ext`) + `Σ^B_0`-`COMP` (`comp`).
- `VTC⁰`: `V⁰` + `NUMONES` (`numOnesAx`).
- `VNC¹`: `V⁰` + `BFV` (`bfvAx`).
- `VL`: `V⁰` + `PATH` (`pathAx`).
- `VNL`: `V⁰` + `CONN` (`connAx`).
- `VNC²`: `V⁰` + `MATPOW` (`matPowAx`).
- `V¹`: `V⁰` + `Σ^B_1`-`IND` (`indSigmaB1`). -/
inductive CookNguyenProof (T : CookNguyenTheory) :
    List (Nat × NumTerm) → List SigmaB0Form → List SigmaB1Form → Type where
  | ofV0 {L : List (Nat × NumTerm)} {Γ Δ : List SigmaB0Form} :
      V0Proof Γ Δ → CookNguyenProof T L Γ (Δ.map .s0)
  | ofV0Ext {L : List (Nat × NumTerm)} {Γ Δ : List SigmaB0Form} :
      V0ExtProof Γ Δ → CookNguyenProof T L Γ (Δ.map .s0)
  | lenAx {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
      (X : Nat) (t : NumTerm) (hL : (X, t) ∈ L) :
      CookNguyenProof T L Γ (.s0 (.eq (.len X) t) :: Δ)
  | weakLen {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
      (p : Nat × NumTerm) :
      CookNguyenProof T L Γ Δ → CookNguyenProof T (p :: L) Γ Δ
  | weakL {L Γ Δ} (φ : SigmaB0Form) :
      CookNguyenProof T L Γ Δ → CookNguyenProof T L (φ :: Γ) Δ
  | weakR {L Γ Δ} (δ : SigmaB1Form) :
      CookNguyenProof T L Γ Δ → CookNguyenProof T L Γ (δ :: Δ)
  | contrL {L Γ Δ} (φ : SigmaB0Form) :
      CookNguyenProof T L (φ :: φ :: Γ) Δ → CookNguyenProof T L (φ :: Γ) Δ
  | contrR {L Γ Δ} (δ : SigmaB1Form) :
      CookNguyenProof T L Γ (δ :: δ :: Δ) → CookNguyenProof T L Γ (δ :: Δ)
  | exchL {L Γ₁ Γ₂ Δ} (φ ψ : SigmaB0Form) :
      CookNguyenProof T L (Γ₁ ++ φ :: ψ :: Γ₂) Δ → CookNguyenProof T L (Γ₁ ++ ψ :: φ :: Γ₂) Δ
  | exchR {L Γ Δ₁ Δ₂} (δ₁ δ₂ : SigmaB1Form) :
      CookNguyenProof T L Γ (Δ₁ ++ δ₁ :: δ₂ :: Δ₂) → CookNguyenProof T L Γ (Δ₁ ++ δ₂ :: δ₁ :: Δ₂)
  | exStrR {L Γ Δ} (Y : Nat) (t : NumTerm) (φ : SigmaB0Form)
      (F : SigmaB0StrDef) (hlen : F.lenTerm = t) :
      CookNguyenProof T L Γ (.s0 (φ.substStr Y F) :: Δ) →
      CookNguyenProof T L Γ (.bExStr Y t φ :: Δ)
  | exStrRename {L Γ Δ} (Y Z : Nat) (t : NumTerm) (φ : SigmaB0Form)
      (hL : (Z, t) ∈ L) :
      CookNguyenProof T L Γ (.s0 (sigmaB0RenameStr Y Z φ) :: Δ) →
      CookNguyenProof T L Γ (.bExStr Y t φ :: Δ)
  | comp {L Γ Δ} (Y : Nat) (t : NumTerm) (ψ : SigmaB0Form) (x : Nat)
      (hx : t.maxVar < x) (hY_t : t.hasStrVar Y = false) (hY_ψ : ψ.hasStrVar Y = false) :
      CookNguyenProof T L Γ (.bExStr Y t (.bAll x t (.iff (.mem (.var x) Y) ψ)) :: Δ)
  | cutSigmaB0 {L Γ Δ} (φ : SigmaB0Form) :
      CookNguyenProof T L Γ (.s0 φ :: Δ) →
      CookNguyenProof T L (φ :: Γ) Δ →
      CookNguyenProof T L Γ Δ
  | cutSigmaB1 {L Γ Δ} (Y Z : Nat) (t : NumTerm) (φ : SigmaB0Form)
      (hZ_L : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false)
      (hZ_t : t.hasStrVar Z = false)
      (hZ_Γ : ∀ γ ∈ Γ, γ.hasStrVar Z = false)
      (hZ_Δ : ∀ δ ∈ Δ, δ.hasStrVar Z = false)
      (hZ_φ : Z = Y ∨ φ.hasStrVar Z = false) :
      CookNguyenProof T L Γ (.bExStr Y t φ :: Δ) →
      CookNguyenProof T ((Z, t) :: L) (sigmaB0RenameStr Y Z φ :: Γ) Δ →
      CookNguyenProof T L Γ Δ
  | numOnesAx {L Γ Δ} (hT : T = .vtc0) (X Y : Nat) (nTerm wTerm : NumTerm)
      (hY_X : Y ≠ X) (hY_n : nTerm.hasStrVar Y = false) (hY_w : wTerm.hasStrVar Y = false) :
      CookNguyenProof T L Γ (.bExStr Y (.mul (.add nTerm .one) wTerm)
        (numOnesForm X Y nTerm wTerm) :: Δ)
  | bfvAx {L Γ Δ} (hT : T = .vnc1) (spec : BFVSpec) (Y : Nat) (hY : spec.hasStrVar Y = false) :
      CookNguyenProof T L Γ (.bExStr Y spec.lenTerm (bfvForm spec Y) :: Δ)
  | pathAx {L Γ Δ} (hT : T = .vl) (E Y : Nat) (aTerm sTerm : NumTerm)
      (hY_E : Y ≠ E) (hY_a : aTerm.hasStrVar Y = false) (hY_s : sTerm.hasStrVar Y = false) :
      CookNguyenProof T L Γ (.bExStr Y (pathLenTerm aTerm sTerm) (pathForm E Y aTerm sTerm) :: Δ)
  | connAx {L Γ Δ} (hT : T = .vnl) (E Y : Nat) (aTerm sTerm : NumTerm)
      (hY_E : Y ≠ E) (hY_a : aTerm.hasStrVar Y = false) (hY_s : sTerm.hasStrVar Y = false) :
      CookNguyenProof T L Γ (.bExStr Y (pathLenTerm aTerm sTerm) (connForm E Y aTerm sTerm) :: Δ)
  | matPowAx {L Γ Δ} (hT : T = .vnc2) (E Y : Nat) (aTerm qTerm : NumTerm)
      (hY_E : Y ≠ E) (hY_a : aTerm.hasStrVar Y = false) (hY_q : qTerm.hasStrVar Y = false) :
      CookNguyenProof T L Γ (.bExStr Y (matPowLenTerm aTerm qTerm)
        (matPowForm E Y aTerm qTerm) :: Δ)
  | indSigmaB1 {L Γ Δ} (hT : T = .v1) (x : Nat) (boundTerm lenTerm : NumTerm) (Y Z : Nat)
      (φ : SigmaB0Form)
      (hx_L : ∀ p ∈ L, p.2.maxVar < x) (hx_Γ : ∀ γ ∈ Γ, γ.maxVar < x)
      (hx_Δ : ∀ δ ∈ Δ, sigmaB1MaxNumVar δ < x) (hx_b : boundTerm.maxVar < x)
      (hx_len : lenTerm.maxVar < x)
      (hZ_L : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false)
      (hZ_b : boundTerm.hasStrVar Z = false) (hZ_len : lenTerm.hasStrVar Z = false)
      (hZ_Γ : ∀ γ ∈ Γ, γ.hasStrVar Z = false) (hZ_Δ : ∀ δ ∈ Δ, δ.hasStrVar Z = false)
      (hZ_φ : Z = Y ∨ φ.hasStrVar Z = false) (hY_b : boundTerm.hasStrVar Y = false) :
      CookNguyenProof T L Γ (.bExStr Y lenTerm (φ.substNum x .zero) :: Δ) →
      CookNguyenProof T ((Z, lenTerm) :: L)
        (.lt (.var x) boundTerm :: sigmaB0RenameStr Y Z φ :: Γ)
        (.bExStr Y lenTerm (φ.substNum x (.add (.var x) .one)) :: Δ) →
      CookNguyenProof T L Γ (.bExStr Y lenTerm (φ.substNum x boundTerm) :: Δ)

/-- Proof in `VL = V⁰ + PATH` (Cook–Nguyen Ch. IX). -/
abbrev VLProof := CookNguyenProof .vl

/-- Proof in `VNL = V⁰ + CONN` (Cook–Nguyen Ch. IX). -/
abbrev VNLProof := CookNguyenProof .vnl

/-- Proof in `VNC² = V⁰ + MATPOW` (Cook–Nguyen Ch. IX). -/
abbrev VNC2Proof := CookNguyenProof .vnc2

/-- Choice-free standard two-sorted soundness of `CookNguyenProof T` for all seven Cook–Nguyen
theories `T ∈ {V⁰, VTC⁰, VNC¹, VL, VNL, VNC², V¹}`. -/
theorem cookNguyenProof_sound {T : CookNguyenTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} (π : CookNguyenProof T L Γ Δ) :
    ∀ (ρ : Nat → Nat) (σ : Nat → Word), satSigmaB1Sequent ρ σ L Γ Δ := by
  induction π with
  | ofV0 π₀ =>
      intro ρ σ _ hΓ
      obtain ⟨δ, hδ, hsat⟩ := v0Proof_sound π₀ ρ σ hΓ
      exact ⟨.s0 δ, List.mem_map.mpr ⟨δ, hδ, rfl⟩, hsat⟩
  | ofV0Ext π₀ =>
      intro ρ σ _ hΓ
      obtain ⟨δ, hδ, hsat⟩ := v0ExtProof_sound π₀ ρ σ hΓ
      exact ⟨.s0 δ, List.mem_map.mpr ⟨δ, hδ, rfl⟩, hsat⟩
  | lenAx X t hL =>
      intro ρ σ hLen _
      exact ⟨.s0 (.eq (.len X) t), List.mem_cons_self, by
        simp only [satSigmaB1, satSigmaB0, decide_eq_true_eq]
        exact hLen (X, t) hL⟩
  | weakLen p _ ih =>
      intro ρ σ hLen hΓ
      exact ih ρ σ (fun q hq => hLen q (List.mem_cons_of_mem p hq)) hΓ
  | weakL φ _ ih =>
      intro ρ σ hLen hΓ
      exact ih ρ σ hLen (fun γ hγ => hΓ γ (List.mem_cons_of_mem φ hγ))
  | weakR δ _ ih =>
      intro ρ σ hLen hΓ
      obtain ⟨ψ, hψ, hsat⟩ := ih ρ σ hLen hΓ
      exact ⟨ψ, List.mem_cons_of_mem δ hψ, hsat⟩
  | contrL φ _ ih =>
      intro ρ σ hLen hΓ
      refine ih ρ σ hLen fun γ hγ => ?_
      rcases List.mem_cons.mp hγ with rfl | hγ'
      · exact hΓ _ List.mem_cons_self
      · exact hΓ γ hγ'
  | contrR δ _ ih =>
      intro ρ σ hLen hΓ
      obtain ⟨ψ, hψ, hsat⟩ := ih ρ σ hLen hΓ
      rcases List.mem_cons.mp hψ with rfl | hψ'
      · exact ⟨ψ, List.mem_cons_self, hsat⟩
      · exact ⟨ψ, hψ', hsat⟩
  | exchL φ ψ _ ih =>
      intro ρ σ hLen hΓ
      refine ih ρ σ hLen fun γ hγ => hΓ γ ?_
      rcases List.mem_append.mp hγ with h1 | h2
      · exact List.mem_append_left _ h1
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact List.mem_append_right _ (List.mem_cons_of_mem ψ List.mem_cons_self)
        · rcases List.mem_cons.mp h2' with rfl | h2''
          · exact List.mem_append_right _ List.mem_cons_self
          · exact List.mem_append_right _ (List.mem_cons_of_mem ψ (List.mem_cons_of_mem φ h2''))
  | exchR δ₁ δ₂ _ ih =>
      intro ρ σ hLen hΓ
      obtain ⟨ψ, hψ, hsat⟩ := ih ρ σ hLen hΓ
      refine ⟨ψ, ?_, hsat⟩
      rcases List.mem_append.mp hψ with h1 | h2
      · exact List.mem_append_left _ h1
      · rcases List.mem_cons.mp h2 with rfl | h2'
        · exact List.mem_append_right _ (List.mem_cons_of_mem δ₂ List.mem_cons_self)
        · rcases List.mem_cons.mp h2' with rfl | h2''
          · exact List.mem_append_right _ List.mem_cons_self
          · exact List.mem_append_right _ (List.mem_cons_of_mem δ₂ (List.mem_cons_of_mem δ₁ h2''))
  | exStrR Y t φ F hlen _ ih =>
      intro ρ σ hLen hΓ
      obtain ⟨ψ, hψ, hsat⟩ := ih ρ σ hLen hΓ
      rcases List.mem_cons.mp hψ with rfl | hψ'
      · refine ⟨.bExStr Y t φ, List.mem_cons_self, F.eval ρ σ, ?_, ?_⟩
        · rw [SigmaB0StrDef.eval_length, hlen]
        · dsimp only [satSigmaB1] at hsat; rw [satSigmaB0_substStr] at hsat; exact hsat
      · exact ⟨ψ, List.mem_cons_of_mem _ hψ', hsat⟩
  | exStrRename Y Z t φ hL _ ih =>
      intro ρ σ hLen hΓ
      obtain ⟨ψ, hψ, hsat⟩ := ih ρ σ hLen hΓ
      rcases List.mem_cons.mp hψ with rfl | hψ'
      · refine ⟨.bExStr Y t φ, List.mem_cons_self, σ Z, hLen (Z, t) hL, ?_⟩
        dsimp only [satSigmaB1] at hsat
        rw [satSigmaB0_renameStr] at hsat; exact hsat
      · exact ⟨ψ, List.mem_cons_of_mem _ hψ', hsat⟩
  | comp Y t ψ x hx hYt hYψ =>
      intro ρ σ _ _
      let w : Word := (List.range (t.eval ρ σ)).map fun i => satSigmaB0 (updateEnv ρ x i) σ ψ
      refine ⟨.bExStr Y t (.bAll x t (.iff (.mem (.var x) Y) ψ)), List.mem_cons_self, w,
        by simp [w], ?_⟩
      dsimp only [satSigmaB0]
      rw [numTerm_eval_updateStr_unused' Y w ρ σ t hYt, List.all_eq_true]
      intro i hi
      have hilt : i < t.eval ρ σ := List.mem_range.mp hi
      rw [satSigmaB0_iff]
      dsimp only [satSigmaB0]
      rw [satSigmaB0_updateStr_unused Y w σ ψ (updateEnv ρ x i) hYψ]
      simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same, OracleCircuit.lookup, w]
      rw [List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hilt),
        Option.getD_some, List.getElem_map, List.getElem_range]
      exact beq_self_eq_true _
  | cutSigmaB0 φ _ _ ih1 ih2 =>
      intro ρ σ hLen hΓ
      obtain ⟨ψ, hψ, hsat⟩ := ih1 ρ σ hLen hΓ
      rcases List.mem_cons.mp hψ with rfl | hψ'
      · refine ih2 ρ σ hLen fun γ hγ => ?_
        rcases List.mem_cons.mp hγ with rfl | hγ'
        · exact hsat
        · exact hΓ γ hγ'
      · exact ⟨ψ, hψ', hsat⟩
  | @cutSigmaB1 L' Γ' Δ' Y Z t φ hZL hZt hZΓ hZΔ hZφ _ _ ih1 ih2 =>
      intro ρ σ hLen hΓ
      obtain ⟨ψ, hψ, hsat⟩ := ih1 ρ σ hLen hΓ
      rcases List.mem_cons.mp hψ with rfl | hψ'
      · obtain ⟨w, hwlen, hwsat⟩ := hsat
        let σ' := updateEnv σ Z w
        have hLen' : ∀ p ∈ (Z, t) :: L', (σ' p.1).length = p.2.eval ρ σ' := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · dsimp only [σ']
            rw [updateEnv_same, numTerm_eval_updateStr_unused' Z w ρ σ t hZt]; exact hwlen
          · obtain ⟨hne, hno⟩ := hZL p hp'
            dsimp only [σ']
            rw [updateEnv_ne σ w hne, numTerm_eval_updateStr_unused' Z w ρ σ p.2 hno]
            exact hLen p hp'
        have hΓ' : ∀ γ ∈ sigmaB0RenameStr Y Z φ :: Γ', satSigmaB0 ρ σ' γ = true := by
          intro γ hγ
          rcases List.mem_cons.mp hγ with rfl | hγ'
          · dsimp only [σ']
            rw [satSigmaB0_renameStr_update Y Z w φ hZφ ρ σ]; exact hwsat
          · dsimp only [σ']
            rw [satSigmaB0_updateStr_unused Z w σ γ ρ (hZΓ γ hγ')]; exact hΓ γ hγ'
        obtain ⟨δ, hδ, hδsat⟩ := ih2 ρ σ' hLen' hΓ'
        exact ⟨δ, hδ, (satSigmaB1_updateStr_unused Z w ρ σ δ (hZΔ δ hδ)).mp hδsat⟩
      · exact ⟨ψ, hψ', hsat⟩
  | numOnesAx _ X Y nTerm wTerm hYX hYn hYw =>
      intro ρ σ _ _
      refine ⟨_, List.mem_cons_self,
        evalNumOnes (σ X) (nTerm.eval ρ σ) (wTerm.eval ρ σ),
        evalNumOnes_length _ _ _,
        sat_numOnesForm_evalNumOnes X Y nTerm wTerm (Ne.symm hYX) hYn hYw ρ σ⟩
  | bfvAx _ spec Y hY =>
      intro ρ σ _ _
      refine ⟨_, List.mem_cons_self, evalBFV spec ρ σ, evalBFV_length spec ρ σ,
        sat_bfvForm_evalBFV spec Y hY ρ σ⟩
  | pathAx _ E Y aTerm sTerm hYE hYa hYs =>
      intro ρ σ _ _
      refine ⟨_, List.mem_cons_self,
        evalPath (σ E) (aTerm.eval ρ σ) (sTerm.eval ρ σ),
        evalPath_length _ _ _,
        sat_pathForm_evalPath E Y aTerm sTerm hYE hYa hYs ρ σ⟩
  | connAx _ E Y aTerm sTerm hYE hYa hYs =>
      intro ρ σ _ _
      refine ⟨_, List.mem_cons_self,
        evalConn (σ E) (aTerm.eval ρ σ) (sTerm.eval ρ σ),
        evalConn_length _ _ _,
        sat_connForm_evalConn E Y aTerm sTerm hYE hYa hYs ρ σ⟩
  | matPowAx _ E Y aTerm qTerm hYE hYa hYq =>
      intro ρ σ _ _
      refine ⟨_, List.mem_cons_self,
        evalMatPow (σ E) (aTerm.eval ρ σ) (qTerm.eval ρ σ),
        by rw [evalMatPow_length]; dsimp only [matPowLenTerm, NumTerm.eval, NumTerm.evalLen]; rw [Nat.two_mul],
        sat_matPowForm_evalMatPow E Y aTerm qTerm hYE hYa hYq ρ σ⟩
  | @indSigmaB1 L' Γ' Δ' _ x boundTerm lenTerm Y Z φ hxL hxΓ hxΔ hxb hxlen
      hZL hZb hZlen hZΓ hZΔ hZφ hYb _ _ ihBase ihStep =>
      intro ρ σ hLen hΓ
      set B := boundTerm.eval ρ σ
      have hstep : ∀ k ≤ B,
          (∃ w : Word, w.length = lenTerm.eval ρ σ ∧
            satSigmaB0 (updateEnv ρ x k) (updateEnv σ Y w) φ = true) ∨
          (∃ δ ∈ Δ', satSigmaB1 ρ σ δ) := by
        intro k
        induction k with
        | zero =>
            intro _
            obtain ⟨δ, hδ, hsat⟩ := ihBase ρ σ hLen hΓ
            rcases List.mem_cons.mp hδ with rfl | hrest
            · obtain ⟨w, hwlen, hwsat⟩ := hsat
              rw [satSigmaB0_substNum] at hwsat
              exact Or.inl ⟨w, hwlen, hwsat⟩
            · exact Or.inr ⟨δ, hrest, hsat⟩
        | succ k ihk =>
            intro hkB
            rcases ihk (Nat.le_of_succ_le hkB) with ⟨w, hwlen, hwsat⟩ | hΔ
            · let ρk := updateEnv ρ x k
              let σ' := updateEnv σ Z w
              have hLen' : ∀ p ∈ (Z, lenTerm) :: L', (σ' p.1).length = p.2.eval ρk σ' := by
                intro p hp
                rcases List.mem_cons.mp hp with rfl | hp'
                · dsimp only [σ']
                  rw [updateEnv_same, numTerm_eval_updateStr_unused' Z w ρk σ lenTerm hZlen,
                    numTerm_eval_update_gt x k ρ σ lenTerm hxlen]
                  exact hwlen
                · obtain ⟨hne, hno⟩ := hZL p hp'
                  dsimp only [σ']
                  rw [updateEnv_ne σ w hne, numTerm_eval_updateStr_unused' Z w ρk σ p.2 hno,
                    numTerm_eval_update_gt x k ρ σ p.2 (hxL p hp')]
                  exact hLen p hp'
              have hΓ' : ∀ γ ∈ (.lt (.var x) boundTerm) :: sigmaB0RenameStr Y Z φ :: Γ',
                  satSigmaB0 ρk σ' γ = true := by
                intro γ hγ
                rcases List.mem_cons.mp hγ with rfl | hγ1
                · simp only [satSigmaB0, decide_eq_true_eq]
                  change ρk x < boundTerm.eval ρk σ'
                  dsimp only [ρk, σ']
                  rw [updateEnv_same, numTerm_eval_updateStr_unused' Z w ρk σ boundTerm hZb,
                    numTerm_eval_update_gt x k ρ σ boundTerm hxb]
                  exact hkB
                · rcases List.mem_cons.mp hγ1 with rfl | hγ2
                  · dsimp only [σ']
                    rw [satSigmaB0_renameStr_update Y Z w φ hZφ ρk σ]; exact hwsat
                  · dsimp only [σ']
                    rw [satSigmaB0_updateStr_unused Z w σ γ ρk (hZΓ γ hγ2),
                      satSigmaB0_congr_env σ γ ρk ρ fun y hy =>
                        updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy (hxΓ γ hγ2)))]
                    exact hΓ γ hγ2
              obtain ⟨δ, hδ, hsat⟩ := ihStep ρk σ' hLen' hΓ'
              rcases List.mem_cons.mp hδ with rfl | hrest
              · obtain ⟨w', hw'len, hw'sat⟩ := hsat
                dsimp only [σ'] at hw'len hw'sat
                rw [numTerm_eval_updateStr_unused' Z w ρk σ lenTerm hZlen,
                  numTerm_eval_update_gt x k ρ σ lenTerm hxlen] at hw'len
                have hw'sat_clean :
                    satSigmaB0 ρk (updateEnv σ Y w') (φ.substNum x (.add (.var x) .one)) = true := by
                  rcases hZφ with rfl | hZf
                  · have hidem : updateEnv (updateEnv σ Z w) Z w' = updateEnv σ Z w' := by
                      funext U; rcases Decidable.em (U = Z) with hU | hU <;> simp [updateEnv, hU]
                    rw [hidem] at hw'sat; exact hw'sat
                  · rcases Decidable.em (Z = Y) with hZY | hZY
                    · subst hZY
                      have hidem : updateEnv (updateEnv σ Z w) Z w' = updateEnv σ Z w' := by
                        funext U; rcases Decidable.em (U = Z) with hU | hU <;> simp [updateEnv, hU]
                      rw [hidem] at hw'sat; exact hw'sat
                    · have hswap : updateEnv (updateEnv σ Z w) Y w' =
                          updateEnv (updateEnv σ Y w') Z w := by
                        funext U
                        rcases Decidable.em (U = Y) with hUY | hUY
                        · subst hUY; simp [updateEnv, Ne.symm hZY]
                        · rcases Decidable.em (U = Z) with hUZ | hUZ
                          · subst hUZ; simp [updateEnv, hUY]
                          · simp [updateEnv, hUY, hUZ]
                      rw [hswap, satSigmaB0_updateStr_unused Z w (updateEnv σ Y w') _ ρk
                        (sigmaB0Form_hasStrVar_substNum Z x _ φ hZf rfl)] at hw'sat
                      exact hw'sat
                rw [satSigmaB0_substNum] at hw'sat_clean
                have hupd : updateEnv ρk x ((NumTerm.add (.var x) .one).eval ρk (updateEnv σ Y w')) =
                    updateEnv ρ x (k + 1) := by
                  funext y; dsimp only [ρk, updateEnv, NumTerm.eval, NumTerm.evalLen]
                  rcases Decidable.em (y = x) with hy | hy <;> simp [hy]
                rw [hupd] at hw'sat_clean
                exact Or.inl ⟨w', hw'len, hw'sat_clean⟩
              · have hsat1 := (satSigmaB1_updateStr_unused Z w ρk σ δ (hZΔ δ hrest)).mp hsat
                have hsat2 := (satSigmaB1_congr_num ρk ρ σ δ fun y hy =>
                  updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy (hxΔ δ hrest)))).mp hsat1
                exact Or.inr ⟨δ, hrest, hsat2⟩
            · exact Or.inr hΔ
      rcases hstep B (Nat.le_refl B) with ⟨w, hwlen, hwsat⟩ | ⟨δ, hδ, hsat⟩
      · refine ⟨.bExStr Y lenTerm (φ.substNum x boundTerm), List.mem_cons_self, w, hwlen, ?_⟩
        rw [satSigmaB0_substNum, numTerm_eval_updateStr_unused' Y w ρ σ boundTerm hYb]
        exact hwsat
      · exact ⟨δ, List.mem_cons_of_mem _ hδ, hsat⟩

/-- Choice-free standard two-sorted soundness of `VL = V⁰ + PATH`. -/
theorem vl_sound {L Γ Δ} (π : VLProof L Γ Δ) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB1Sequent ρ σ L Γ Δ := cookNguyenProof_sound π ρ σ

/-- Choice-free standard two-sorted soundness of `VNL = V⁰ + CONN`. -/
theorem vnl_sound {L Γ Δ} (π : VNLProof L Γ Δ) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB1Sequent ρ σ L Γ Δ := cookNguyenProof_sound π ρ σ

/-- Choice-free standard two-sorted soundness of `VNC² = V⁰ + MATPOW`. -/
theorem vnc2_sound {L Γ Δ} (π : VNC2Proof L Γ Δ) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB1Sequent ρ σ L Γ Δ := cookNguyenProof_sound π ρ σ

/-! ## Section 6: Exact Embeddings with `SecondOrderProof` & Structural Combinators -/

/-- Faithful embedding of `SecondOrderProof T` into `CookNguyenProof (toCookNguyen T)`. -/
def secondOrderProof_to_cookNguyen {T : BoundArithTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} :
    SecondOrderProof T L Γ Δ → CookNguyenProof (toCookNguyen T) L Γ Δ
  | .ofV0 π => .ofV0 π
  | .ofV0Ext π => .ofV0Ext π
  | .lenAx X t hL => .lenAx X t hL
  | .weakLen p π => .weakLen p (secondOrderProof_to_cookNguyen π)
  | .weakL φ π => .weakL φ (secondOrderProof_to_cookNguyen π)
  | .weakR δ π => .weakR δ (secondOrderProof_to_cookNguyen π)
  | .contrL φ π => .contrL φ (secondOrderProof_to_cookNguyen π)
  | .contrR δ π => .contrR δ (secondOrderProof_to_cookNguyen π)
  | .exchL φ ψ π => .exchL φ ψ (secondOrderProof_to_cookNguyen π)
  | .exchR δ₁ δ₂ π => .exchR δ₁ δ₂ (secondOrderProof_to_cookNguyen π)
  | .exStrR Y t φ F hlen π => .exStrR Y t φ F hlen (secondOrderProof_to_cookNguyen π)
  | .exStrRename Y Z t φ hL π => .exStrRename Y Z t φ hL (secondOrderProof_to_cookNguyen π)
  | .comp Y t ψ x hx hYt hYψ => .comp Y t ψ x hx hYt hYψ
  | .cutSigmaB0 φ p1 p2 =>
      .cutSigmaB0 φ (secondOrderProof_to_cookNguyen p1) (secondOrderProof_to_cookNguyen p2)
  | .cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ p1 p2 =>
      .cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ
        (secondOrderProof_to_cookNguyen p1) (secondOrderProof_to_cookNguyen p2)
  | .numOnesAx hT X Y n w h1 h2 h3 =>
      .numOnesAx (by subst hT; rfl) X Y n w h1 h2 h3
  | .bfvAx hT spec Y hY => .bfvAx (by subst hT; rfl) spec Y hY
  | .indSigmaB1 hT x b l Y Z φ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 p1 p2 =>
      .indSigmaB1 (by subst hT; rfl) x b l Y Z φ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
        (secondOrderProof_to_cookNguyen p1) (secondOrderProof_to_cookNguyen p2)

/-- Exact inverse translation from `CookNguyenProof (toCookNguyen T)` back to `SecondOrderProof T`. -/
def cookNguyen_to_secondOrder {T : BoundArithTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} :
    CookNguyenProof (toCookNguyen T) L Γ Δ → SecondOrderProof T L Γ Δ
  | .ofV0 π => .ofV0 π
  | .ofV0Ext π => .ofV0Ext π
  | .lenAx X t hL => .lenAx X t hL
  | .weakLen p π => .weakLen p (cookNguyen_to_secondOrder π)
  | .weakL φ π => .weakL φ (cookNguyen_to_secondOrder π)
  | .weakR δ π => .weakR δ (cookNguyen_to_secondOrder π)
  | .contrL φ π => .contrL φ (cookNguyen_to_secondOrder π)
  | .contrR δ π => .contrR δ (cookNguyen_to_secondOrder π)
  | .exchL φ ψ π => .exchL φ ψ (cookNguyen_to_secondOrder π)
  | .exchR δ₁ δ₂ π => .exchR δ₁ δ₂ (cookNguyen_to_secondOrder π)
  | .exStrR Y t φ F hlen π => .exStrR Y t φ F hlen (cookNguyen_to_secondOrder π)
  | .exStrRename Y Z t φ hL π => .exStrRename Y Z t φ hL (cookNguyen_to_secondOrder π)
  | .comp Y t ψ x hx hYt hYψ => .comp Y t ψ x hx hYt hYψ
  | .cutSigmaB0 φ p1 p2 =>
      .cutSigmaB0 φ (cookNguyen_to_secondOrder p1) (cookNguyen_to_secondOrder p2)
  | .cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ p1 p2 =>
      .cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ
        (cookNguyen_to_secondOrder p1) (cookNguyen_to_secondOrder p2)
  | .numOnesAx hT X Y n w h1 h2 h3 =>
      .numOnesAx (by cases T <;> cases hT; rfl) X Y n w h1 h2 h3
  | .bfvAx hT spec Y hY => .bfvAx (by cases T <;> cases hT; rfl) spec Y hY
  | .pathAx hT .. => by cases T <;> cases hT
  | .connAx hT .. => by cases T <;> cases hT
  | .matPowAx hT .. => by cases T <;> cases hT
  | .indSigmaB1 hT x b l Y Z φ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 p1 p2 =>
      .indSigmaB1 (by cases T <;> cases hT; rfl) x b l Y Z φ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
        (cookNguyen_to_secondOrder p1) (cookNguyen_to_secondOrder p2)

/-- Embeds any `V0CalcProof` (`V⁰`) into any of the seven Cook–Nguyen theories `T`. -/
def v0Calc_to_cookNguyen (T : CookNguyenTheory) {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} :
    V0CalcProof L Γ Δ → CookNguyenProof T L Γ Δ
  | .ofV0 π => .ofV0 π
  | .ofV0Ext π => .ofV0Ext π
  | .lenAx X t hL => .lenAx X t hL
  | .weakLen p π => .weakLen p (v0Calc_to_cookNguyen T π)
  | .weakL φ π => .weakL φ (v0Calc_to_cookNguyen T π)
  | .weakR δ π => .weakR δ (v0Calc_to_cookNguyen T π)
  | .contrL φ π => .contrL φ (v0Calc_to_cookNguyen T π)
  | .contrR δ π => .contrR δ (v0Calc_to_cookNguyen T π)
  | .exchL φ ψ π => .exchL φ ψ (v0Calc_to_cookNguyen T π)
  | .exchR δ₁ δ₂ π => .exchR δ₁ δ₂ (v0Calc_to_cookNguyen T π)
  | .exStrR Y t φ F hlen π => .exStrR Y t φ F hlen (v0Calc_to_cookNguyen T π)
  | .exStrRename Y Z t φ hL π => .exStrRename Y Z t φ hL (v0Calc_to_cookNguyen T π)
  | .comp Y t ψ x hx hYt hYψ => .comp Y t ψ x hx hYt hYψ
  | .cutSigmaB0 φ p1 p2 =>
      .cutSigmaB0 φ (v0Calc_to_cookNguyen T p1) (v0Calc_to_cookNguyen T p2)
  | .cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ p1 p2 =>
      .cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ
        (v0Calc_to_cookNguyen T p1) (v0Calc_to_cookNguyen T p2)
  | .numOnesAx hT .. => by cases hT
  | .bfvAx hT .. => by cases hT
  | .indSigmaB1 hT .. => by cases hT

/-- Prepends a list of length declarations to a `CookNguyenProof`. -/
def cnWeakenLen {T : CookNguyenTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} :
    (L' : List (Nat × NumTerm)) → CookNguyenProof T L Γ Δ → CookNguyenProof T (L' ++ L) Γ Δ
  | [], π => π
  | p :: L', π => .weakLen p (cnWeakenLen L' π)

/-- Prepends a list of `Σ^B_0` assumptions to a `CookNguyenProof`. -/
def cnWeakenL {T : CookNguyenTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} :
    (Γ' : List SigmaB0Form) → CookNguyenProof T L Γ Δ → CookNguyenProof T L (Γ' ++ Γ) Δ
  | [], π => π
  | φ :: Γ', π => .weakL φ (cnWeakenL Γ' π)

/-- Prepends a list of `Σ^B_1` succedents to a `CookNguyenProof`. -/
def cnWeakenR {T : CookNguyenTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} :
    (Δ' : List SigmaB1Form) → CookNguyenProof T L Γ Δ → CookNguyenProof T L Γ (Δ' ++ Δ)
  | [], π => π
  | δ :: Δ', π => .weakR δ (cnWeakenR Δ' π)

/-- Lifts a closed-context `CookNguyenProof T [] [] [δ]` to arbitrary `(L, Γ, δ :: Δ)`. -/
def cnLiftSingleton {T : CookNguyenTheory} {δ : SigmaB1Form}
    (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form) (Δ : List SigmaB1Form)
    (π : CookNguyenProof T [] [] [δ]) : CookNguyenProof T L Γ (δ :: Δ) := by
  have h1 : CookNguyenProof T L Γ [δ] := by
    have a := cnWeakenLen L π; rw [List.append_nil] at a
    have b := cnWeakenL Γ a; rw [List.append_nil] at b
    exact b
  induction Δ with
  | nil => exact h1
  | cons d Δ ih => exact .exchR (Δ₁ := []) d δ (.weakR d ih)

/-- Lifts a `V0ExtProof Γ [φ]` to `CookNguyenProof T L Γ (.s0 φ :: Δ)`. -/
def cnV0ExtSingle {T : CookNguyenTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} {φ : SigmaB0Form}
    (π : V0ExtProof Γ [φ]) : CookNguyenProof T L Γ (.s0 φ :: Δ) := by
  have h0 : CookNguyenProof T L Γ [.s0 φ] := .ofV0Ext π
  induction Δ with
  | nil => exact h0
  | cons d Δ ih => exact .exchR (Δ₁ := []) d (.s0 φ) (.weakR d ih)

/-- Lifts a `V0ExtProof Γ []` refutation to any `CookNguyenProof T L Γ Δ`. -/
def cnV0ExtFalse {T : CookNguyenTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : V0ExtProof Γ []) : CookNguyenProof T L Γ Δ := by
  have h0 : CookNguyenProof T L Γ [] := .ofV0Ext π
  have h1 := cnWeakenR Δ h0; rw [List.append_nil] at h1; exact h1

/-- Case split on a `Σ^B_0` formula `ψ` inside `CookNguyenProof T`. -/
def cnCaseSplit {T : CookNguyenTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} (ψ : SigmaB0Form)
    (pPos : CookNguyenProof T L (ψ :: Γ) Δ)
    (pNeg : CookNguyenProof T L (.neg ψ :: Γ) Δ) :
    CookNguyenProof T L Γ Δ := by
  have hem : V0ExtProof Γ [.or ψ (.neg ψ)] :=
    v0W (.orR₁ ψ (.neg ψ) (v0SwapR _ _ (.orR₂ ψ (.neg ψ) (.negR ψ (.ax ψ)))))
      (fun _ h => nomatch h) (fun φ h => by
        rcases List.mem_cons.mp h with rfl | h2
        · exact List.mem_cons_self
        · rcases List.mem_singleton.mp h2 with rfl; exact List.mem_cons_self)
  have hsplit : V0ExtProof (.or ψ (.neg ψ) :: Γ) [.neg ψ, ψ] :=
    v0W (.orL ψ (.neg ψ) (v0WeakR (.neg ψ) (.ax ψ)) (v0SwapR _ _ (v0WeakR ψ (.ax (.neg ψ)))))
      (fun φ h => by
        rcases List.mem_singleton.mp h with rfl; exact List.mem_cons_self)
      (fun _ h => h)
  have hlift2 : ∀ Δ' : List SigmaB1Form,
      CookNguyenProof T L (.or ψ (.neg ψ) :: Γ) (.s0 (.neg ψ) :: .s0 ψ :: Δ') := by
    intro Δ'
    induction Δ' with
    | nil => exact .ofV0Ext hsplit
    | cons d Δ' ih =>
        exact .exchR (Δ₁ := [.s0 (.neg ψ)]) d (.s0 ψ)
          (.exchR (Δ₁ := []) d (.s0 (.neg ψ)) (.weakR d ih))
  have hor : CookNguyenProof T L (.or ψ (.neg ψ) :: Γ) Δ := by
    have h1 : CookNguyenProof T L (.or ψ (.neg ψ) :: Γ) (.s0 ψ :: Δ) :=
      .cutSigmaB0 (.neg ψ) (hlift2 Δ)
        (.exchL (Γ₁ := []) (.or ψ (.neg ψ)) (.neg ψ)
          (.weakL (.or ψ (.neg ψ)) (.weakR (.s0 ψ) pNeg)))
    exact .cutSigmaB0 ψ h1
      (.exchL (Γ₁ := []) (.or ψ (.neg ψ)) ψ (.weakL (.or ψ (.neg ψ)) pPos))
  exact .cutSigmaB0 (.or ψ (.neg ψ)) (cnV0ExtSingle hem) hor

/-- `V⁰` existential elimination on a `Σ^B_0` assumption `.bEx x b φ` inside `CookNguyenProof T`
is simulated by proving the `V0ExtProof` implication inside `ofV0Ext` or by cutting; for
`Σ^B_1` conclusions with a fresh string variable `Z`, `cnCompCut` materializes a `Σ^B_0`-defined
string of length `t` with bit predicate `ψ` and binds it in context. -/
def cnCompCut {T : CookNguyenTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (Z : Nat) (t : NumTerm) (ψ : SigmaB0Form) (x : Nat)
    (hx : t.maxVar < x) (hZ_t : t.hasStrVar Z = false) (hZ_ψ : ψ.hasStrVar Z = false)
    (hZ_L : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false)
    (hZ_Γ : ∀ γ ∈ Γ, γ.hasStrVar Z = false)
    (hZ_Δ : ∀ δ ∈ Δ, δ.hasStrVar Z = false)
    (hCont : CookNguyenProof T ((Z, t) :: L)
      (.bAll x t (.iff (.mem (.var x) Z) ψ) :: Γ) Δ) :
    CookNguyenProof T L Γ Δ :=
  .cutSigmaB1 Z Z t (.bAll x t (.iff (.mem (.var x) Z) ψ))
    hZ_L hZ_t hZ_Γ hZ_Δ (Or.inl rfl)
    (.comp Z t ψ x hx hZ_t hZ_ψ)
    (by rw [sigmaB0RenameStr_self]; exact hCont)

/-- `ProvablyDefinesLangCN T L`: closed `Σ^B_1` provable Boolean language specification in the
7-tier Cook–Nguyen theory `T`. Exact generalization of `ProvablyDefinesLang`. -/
def ProvablyDefinesLangCN (T : CookNguyenTheory) (L : Word → Bool) : Prop :=
  ∃ (lenTerm outTerm : NumTerm) (φ : SigmaB0Form),
    lenTerm.maxVar = 0 ∧ (∀ U, U ≠ 0 → lenTerm.hasStrVar U = false) ∧
    outTerm.maxVar = 0 ∧ (∀ U, U ≠ 0 → outTerm.hasStrVar U = false) ∧
    Nonempty (CookNguyenProof T [] [] [.bExStr 1 lenTerm φ]) ∧
    ∀ (x y : Word), y.length = lenTerm.eval (fun _ => 0) (singleStr x) →
      satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 y) φ = true →
      OracleCircuit.lookup y (outTerm.eval (fun _ => 0) (singleStr x)) = L x

/-- Exact equivalence between `ProvablyDefinesLang T L` and
`ProvablyDefinesLangCN (toCookNguyen T) L` for all four original theories
`T ∈ {V⁰, VTC⁰, VNC¹, V¹}`. -/
theorem provablyDefinesLang_iff_cn (T : BoundArithTheory) (L : Word → Bool) :
    ProvablyDefinesLang T L ↔ ProvablyDefinesLangCN (toCookNguyen T) L := by
  constructor
  · rintro ⟨l, o, φ, h1, h2, h3, h4, ⟨π⟩, hc⟩
    exact ⟨l, o, φ, h1, h2, h3, h4, ⟨secondOrderProof_to_cookNguyen π⟩, hc⟩
  · rintro ⟨l, o, φ, h1, h2, h3, h4, ⟨π⟩, hc⟩
    exact ⟨l, o, φ, h1, h2, h3, h4, ⟨cookNguyen_to_secondOrder π⟩, hc⟩

end PNP.VLVNLSecondOrder
