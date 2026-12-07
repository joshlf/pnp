/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license (dual-licensed).
See LICENSE-APACHE and LICENSE-MIT for details.

Tree-Like Parity Resolution Lower Bounds (`TreeRes(⊕) ⊊_p DAG-Res(⊕)`) and
Master Tree-vs-DAG Proof Complexity Phase-Transition Atlas.

## Main Results

1. **`Maj₃`-Lifted Pyramid Pebbling Contradiction (`pebMaj3CNF h`):**
   Explicit `3 * tri h`-variable, `O(h²)`-clause CNF formula lifting Cook's (`1974`) pyramid
   pebbling contradiction `pebPyrCNF h` with the 3-bit majority gadget `Maj₃`.
2. **Polynomial `DAGRes` and `DAG-Res(⊕)` Upper Bounds (`pebMaj3CNF_dagRes_poly`,
   `pebMaj3CNF_dagResXor_poly`):**
   Every `pebMaj3CNF h` (`1 ≤ h`) admits a bottom-up `DAGResProof` of size `≤ 250 * tri h + 25`
   via a constant-size (`15`-step) 3-bit `Maj₃` elimination gadget, and therefore a
   `DAGResXorProof` of identical size via `dagRes_to_dagResXor`.
3. **Unconditional Exponential `TreeRes(⊕)` Lower Bound
   (`pebMaj3CNF_treeResXor_exp_lower_bound`, Itsykson–Sokolov APAL 2020):**
   Every `TreeResXorProof (pebMaj3CNF h)` (`2 ≤ h`) has at least `2 ^ (h - 2)` leaves and size
   `≥ 2 ^ (h - 2)`. The proof combines `prover_delayer_treeResXor_lb` with the `𝔽₂`
   Rado 1-pivot-per-block solver `affine_one_pivot_rref`, Cook's black-pebbling adversary
   `advBatch`, and 1-stifling of `Maj₃` (fixing any 2 of 3 bits forces the majority output
   regardless of the 3rd pivot bit).
4. **Unconditional Exponential Separation `TreeRes(⊕) ⊊_p DAG-Res(⊕)`
   (`treeResXor_strictly_p_dominated_by_dagResXor`):**
   `DAG-Res(⊕)` `p`-simulates `TreeRes(⊕)` (`dagResXor_p_simulates_treeResXor`), while
   `TreeRes(⊕)` cannot `p`-simulate either `DAGRes` (`treeResXor_cannot_p_simulate_dagRes`)
   or `DAG-Res(⊕)` (`treeResXor_cannot_p_simulate_dagResXor`).
5. **Master Tree-vs-DAG Proof Complexity Phase-Transition Atlas
   (`master_tree_vs_dag_phase_transition_atlas`):**
   Unifies all five foundational regimes in propositional proof complexity:
   - `TreeRes ⊊_p RegularRes ⊊_p DAGRes` (`RegularVsDAGResolution`),
   - `TreeCP ⊊_p DAG-CP` (`TreeCPVsDAGCP`),
   - `TreeCP ⋈_p DAGRes` (`TreeCPVsDAGCP`),
   - `TreeRes(⊕) ⊊_p DAG-Res(⊕)` (this module),
   - `TreeFrege ≡_p DAGFrege` (`FregeTreeAndLogDepthEquiv`, Krajíček Theorem 4.4.8).

## Attribution & Prior Art

- Proof-complexity definitions (`CNF`, `DAGResProof`, `CPProof`, `PSimulates`) build on the
  existing `PNP` repository modules, `cslib-frontier`, `bernborgess/lean-cutting-planes`, and
  `open-goat/pequalnp-proofs` (`L107`).
- The `Maj₃`-lifted pebbling separation of `TreeRes(⊕)` from `DAG-Res(⊕)` follows
  Itsykson & Sokolov (APAL 2020, *Resolution over linear equations modulo two*).
-/

import PNP.ResXorLinearAlgebraCore
import PNP.FregeTreeAndLogDepthEquiv
import PNP.RegularVsDAGResolution

namespace PNP.TreeResXorAndAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation
open PNP.BussFregePHP
open PNP.RegularResAndROBP
open PNP.OrderingPrincipleSeparation
open PNP.RegularVsDAGResolution
open PNP.PudlakCuttingPlanesLowerBound
open PNP.TreeCPCommunicationCore
open PNP.TreeCPDensityCore
open PNP.TreeCPVsDAGCP
open PNP.ResXorLinearAlgebraCore
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth

/-! ## Section 1: `Maj₃`-Lifted Pyramid Pebbling Contradiction `pebMaj3CNF` -/

/-- Variable index for bit `j ∈ Fin 3` of block `v ∈ Fin N` inside `Fin (3 * N)`. -/
def maj3Var (N : Nat) (v : Fin N) (j : Fin 3) : Fin (3 * N) :=
  ⟨3 * v.val + j.val, by omega⟩

/-- The three unordered pairs of indices in `Fin 3`: `(0,1)`, `(0,2)`, `(1,2)`. -/
def pairs3 : List (Fin 3 × Fin 3) :=
  [(⟨0, by decide⟩, ⟨1, by decide⟩),
   (⟨0, by decide⟩, ⟨2, by decide⟩),
   (⟨1, by decide⟩, ⟨2, by decide⟩)]

/-- 3-bit Boolean majority function `Maj₃(b₀, b₁, b₂)`. -/
def maj3 (b : Fin 3 → Bool) : Bool :=
  (b ⟨0, by decide⟩ && b ⟨1, by decide⟩) ||
  (b ⟨0, by decide⟩ && b ⟨2, by decide⟩) ||
  (b ⟨1, by decide⟩ && b ⟨2, by decide⟩)

/-- **1-Stifling Property of `Maj₃`:**
If at least the 2 non-pivot coordinates `j ≠ p` of `b : Fin 3 → Bool` agree with `s : Bool`,
then `maj3 b = s` regardless of the pivot coordinate `b p`. -/
theorem maj3_stifle (b : Fin 3 → Bool) (s : Bool) (p : Fin 3)
    (h : ∀ j : Fin 3, j ≠ p → b j = s) : maj3 b = s := by
  dsimp only [maj3]
  have h012 : p = ⟨0, by decide⟩ ∨ p = ⟨1, by decide⟩ ∨ p = ⟨2, by decide⟩ := by
    rcases p with ⟨pv, hpv⟩
    have : pv = 0 ∨ pv = 1 ∨ pv = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases h012 with rfl | rfl | rfl
  · have h1 := h ⟨1, by decide⟩ (by decide)
    have h2 := h ⟨2, by decide⟩ (by decide)
    rw [h1, h2]; cases b ⟨0, by decide⟩ <;> cases s <;> rfl
  · have h0 := h ⟨0, by decide⟩ (by decide)
    have h2 := h ⟨2, by decide⟩ (by decide)
    rw [h0, h2]; cases b ⟨1, by decide⟩ <;> cases s <;> rfl
  · have h0 := h ⟨0, by decide⟩ (by decide)
    have h1 := h ⟨1, by decide⟩ (by decide)
    rw [h0, h1]; cases b ⟨2, by decide⟩ <;> cases s <;> rfl

/-- Positive 2-clause `x_{v,p.1} ∨ x_{v,p.2}` encoding `Maj₃(x_v) = true`. -/
def maj3PosClause (N : Nat) (v : Fin N) (p : Fin 3 × Fin 3) : Clause (3 * N) :=
  [⟨maj3Var N v p.1, true⟩, ⟨maj3Var N v p.2, true⟩]

/-- Negative 2-clause `¬x_{v,p.1} ∨ ¬x_{v,p.2}` encoding `Maj₃(x_v) = false`. -/
def maj3NegClause (N : Nat) (v : Fin N) (p : Fin 3 × Fin 3) : Clause (3 * N) :=
  [⟨maj3Var N v p.1, false⟩, ⟨maj3Var N v p.2, false⟩]

/-- If `maj3 (x_v) = true`, every positive 2-clause `maj3PosClause N v p` (`p ∈ pairs3`) holds. -/
theorem maj3PosClause_eval_of_maj3_true {N : Nat} (v : Fin N) (a : F2Vec (3 * N))
    (hm : maj3 (fun j => a (maj3Var N v j)) = true)
    {p : Fin 3 × Fin 3} (hp : p ∈ pairs3) :
    (maj3PosClause N v p).eval a = true := by
  dsimp only [maj3] at hm
  dsimp only [pairs3] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  dsimp only [maj3PosClause, Clause.eval, Lit.eval]
  rcases hp with rfl | rfl | rfl <;>
    cases h0 : a (maj3Var N v ⟨0, by decide⟩) <;>
    cases h1 : a (maj3Var N v ⟨1, by decide⟩) <;>
    cases h2 : a (maj3Var N v ⟨2, by decide⟩) <;>
    rw [h0, h1, h2] at hm <;>
    simp_all

/-- If `maj3 (x_v) = false`, every negative 2-clause `maj3NegClause N v p` (`p ∈ pairs3`) holds. -/
theorem maj3NegClause_eval_of_maj3_false {N : Nat} (v : Fin N) (a : F2Vec (3 * N))
    (hm : maj3 (fun j => a (maj3Var N v j)) = false)
    {p : Fin 3 × Fin 3} (hp : p ∈ pairs3) :
    (maj3NegClause N v p).eval a = true := by
  dsimp only [maj3] at hm
  dsimp only [pairs3] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  dsimp only [maj3NegClause, Clause.eval, Lit.eval]
  rcases hp with rfl | rfl | rfl <;>
    cases h0 : a (maj3Var N v ⟨0, by decide⟩) <;>
    cases h1 : a (maj3Var N v ⟨1, by decide⟩) <;>
    cases h2 : a (maj3Var N v ⟨2, by decide⟩) <;>
    rw [h0, h1, h2] at hm <;>
    simp_all

/-- Sink clause of `pebMaj3CNF h` forcing `Maj₃(x_{root}) = false`. -/
def maj3SinkClause (h : Nat) (hh : 1 ≤ h) (p : Fin 3 × Fin 3) : Clause (3 * tri h) :=
  maj3NegClause (tri h) (pyrIdx h 0 0 hh (Nat.le_refl 0)) p

/-- Source clause of `pebMaj3CNF h` forcing `Maj₃(x_{bottom, c}) = true`. -/
def maj3SourceClause (h : Nat) (hh : 1 ≤ h) (c : Fin h) (p : Fin 3 × Fin 3) : Clause (3 * tri h) :=
  maj3PosClause (tri h) (pyrIdx h (h - 1) c.val (by omega) (by omega)) p

/-- Propagation clause of `pebMaj3CNF h` encoding
`Maj₃(x_u) ∧ Maj₃(x_w) → Maj₃(x_p)` for children `u, w` of parent `p` at `(r, c)`. -/
def maj3PropClause (h r c : Nat) (hr : r + 1 < h) (hc : c ≤ r)
    (p₁ p₂ p₃ : Fin 3 × Fin 3) : Clause (3 * tri h) :=
  let N := tri h
  maj3NegClause N (pyrIdx h (r + 1) c hr (by omega)) p₁ ++
  maj3NegClause N (pyrIdx h (r + 1) (c + 1) hr (by omega)) p₂ ++
  maj3PosClause N (pyrIdx h r c (by omega) hc) p₃

/-- All `27` propagation clauses for internal pyramid vertex `(r, c)`. -/
def maj3PropVertexClauses (h r c : Nat) (hr : r + 1 < h) (hc : c ≤ r) : CNF (3 * tri h) :=
  pairs3.flatMap fun p₁ =>
    pairs3.flatMap fun p₂ =>
      pairs3.map fun p₃ => maj3PropClause h r c hr hc p₁ p₂ p₃

/-- The `Maj₃`-lifted pyramid pebbling contradiction `pebMaj3CNF h` (`1 ≤ h`, `3 * tri h` vars). -/
def pebMaj3CNF (h : Nat) (hh : 1 ≤ h) : CNF (3 * tri h) :=
  (pairs3.map (maj3SinkClause h hh)) ++
  ((List.finRange h).flatMap fun c => pairs3.map (maj3SourceClause h hh c)) ++
  ((List.finRange (h - 1)).flatMap fun r =>
    (List.finRange (r.val + 1)).flatMap fun c =>
      maj3PropVertexClauses h r.val c.val (by omega) (by omega))

private theorem maj3SinkClause_mem (h : Nat) (hh : 1 ≤ h) {p : Fin 3 × Fin 3} (hp : p ∈ pairs3) :
    maj3SinkClause h hh p ∈ pebMaj3CNF h hh := by
  dsimp only [pebMaj3CNF]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))

private theorem maj3SourceClause_mem (h : Nat) (hh : 1 ≤ h) (c : Fin h)
    {p : Fin 3 × Fin 3} (hp : p ∈ pairs3) :
    maj3SourceClause h hh c p ∈ pebMaj3CNF h hh := by
  dsimp only [pebMaj3CNF]
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨c, List.mem_finRange c, List.mem_map.mpr ⟨p, hp, rfl⟩⟩))

private theorem maj3PropClause_mem (h r c : Nat) (hh : 1 ≤ h) (hr : r + 1 < h) (hc : c ≤ r)
    {p₁ p₂ p₃ : Fin 3 × Fin 3} (hp1 : p₁ ∈ pairs3) (hp2 : p₂ ∈ pairs3) (hp3 : p₃ ∈ pairs3) :
    maj3PropClause h r c hr hc p₁ p₂ p₃ ∈ pebMaj3CNF h hh := by
  dsimp only [pebMaj3CNF]
  refine List.mem_append_right _
    (List.mem_flatMap.mpr ⟨⟨r, by omega⟩, List.mem_finRange _,
      List.mem_flatMap.mpr ⟨⟨c, Nat.lt_succ_of_le hc⟩, List.mem_finRange _, ?_⟩⟩)
  dsimp only [maj3PropVertexClauses]
  exact List.mem_flatMap.mpr ⟨p₁, hp1, List.mem_flatMap.mpr ⟨p₂, hp2, List.mem_map.mpr ⟨p₃, hp3, rfl⟩⟩⟩

private theorem cnfSize_append {n : Nat} (F G : CNF n) :
    cnfSize (F ++ G) = cnfSize F + cnfSize G := by
  induction F with
  | nil => simp [cnfSize]
  | cons c cs ih => simp only [List.cons_append, cnfSize, ih]; omega

private theorem cnfSize_le_mul {n : Nat} (F : CNF n) (B : Nat)
    (hB : ∀ C ∈ F, C.length + 1 ≤ B) : cnfSize F ≤ F.length * B := by
  induction F with
  | nil => simp [cnfSize]
  | cons c cs ih =>
      simp only [cnfSize, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := hB c List.mem_cons_self
      have h2 := ih fun d hd => hB d (List.mem_cons_of_mem c hd)
      omega

private theorem list_flatMap_length_le {α β : Type} (l : List α) (f : α → List β) (B : Nat)
    (hB : ∀ x ∈ l, (f x).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := hB x List.mem_cons_self
      have h2 := ih fun y hy => hB y (List.mem_cons_of_mem x hy)
      omega

/-- Explicit quadratic CNF size bound for `pebMaj3CNF h`:
`cnfSize (pebMaj3CNF h hh) ≤ 250 * h ^ 2 + 30`. -/
theorem cnfSize_pebMaj3CNF_le (h : Nat) (hh : 1 ≤ h) :
    cnfSize (pebMaj3CNF h hh) ≤ 250 * h ^ 2 + 30 := by
  have hwid : ∀ C ∈ pebMaj3CNF h hh, C.length + 1 ≤ 7 := by
    intro C hC
    dsimp only [pebMaj3CNF] at hC
    rcases List.mem_append.mp hC with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨p, _, rfl⟩ := List.mem_map.mp h1
        dsimp only [maj3SinkClause, maj3NegClause]; simp
      · obtain ⟨c, _, hm⟩ := List.mem_flatMap.mp h2
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hm
        dsimp only [maj3SourceClause, maj3PosClause]; simp
    · obtain ⟨r, _, h1⟩ := List.mem_flatMap.mp h3
      obtain ⟨c, _, h2⟩ := List.mem_flatMap.mp h1
      dsimp only [maj3PropVertexClauses] at h2
      obtain ⟨p₁, _, h3'⟩ := List.mem_flatMap.mp h2
      obtain ⟨p₂, _, h4⟩ := List.mem_flatMap.mp h3'
      obtain ⟨p₃, _, rfl⟩ := List.mem_map.mp h4
      dsimp only [maj3PropClause, maj3NegClause, maj3PosClause]; simp
  have hlen : (pebMaj3CNF h hh).length ≤ 3 + 3 * h + 27 * h * h := by
    dsimp only [pebMaj3CNF]
    rw [List.length_append, List.length_append]
    have h1 : (pairs3.map (maj3SinkClause h hh)).length = 3 := rfl
    have h2 : ((List.finRange h).flatMap fun c => pairs3.map (maj3SourceClause h hh c)).length ≤
        h * 3 := by
      have := list_flatMap_length_le (List.finRange h)
        (fun c => pairs3.map (maj3SourceClause h hh c)) 3 (fun _ _ => by simp [pairs3])
      rwa [List.length_finRange] at this
    have h3 : ((List.finRange (h - 1)).flatMap fun r =>
        (List.finRange (r.val + 1)).flatMap fun c =>
          maj3PropVertexClauses h r.val c.val (by omega) (by omega)).length ≤ h * (h * 27) := by
      have hA := list_flatMap_length_le (List.finRange (h - 1))
        (fun r => (List.finRange (r.val + 1)).flatMap fun c =>
          maj3PropVertexClauses h r.val c.val (by omega) (by omega))
        (h * 27) (fun r _ => by
          have hB := list_flatMap_length_le (List.finRange (r.val + 1))
            (fun c => maj3PropVertexClauses h r.val c.val (by omega) (by omega))
            27 (fun c _ => by dsimp only [maj3PropVertexClauses, pairs3]; rfl)
          rw [List.length_finRange] at hB
          exact Nat.le_trans hB (Nat.mul_le_mul_right 27 (by omega)))
      rw [List.length_finRange] at hA
      exact Nat.le_trans hA (Nat.mul_le_mul_right (h * 27) (by omega))
    have hmul : h * (h * 27) = 27 * h * h := by ac_rfl
    rw [hmul] at h3
    omega
  have hcs := cnfSize_le_mul (pebMaj3CNF h hh) 7 hwid
  have hsq : h ^ 2 = h * h := Nat.pow_two h
  have hh_le : h ≤ h * h := Nat.le_mul_of_pos_right h (by omega)
  have h7 : (3 + 3 * h + 27 * h * h) * 7 = 21 + 21 * h + 189 * (h * h) := by
    have : 27 * h * h * 7 = 189 * (h * h) := by
      calc 27 * h * h * 7 = (27 * 7) * (h * h) := by ac_rfl
        _ = 189 * (h * h) := rfl
    omega
  have hbound : (pebMaj3CNF h hh).length * 7 ≤ (3 + 3 * h + 27 * h * h) * 7 :=
    Nat.mul_le_mul_right 7 hlen
  rw [hsq]; omega

/-! ## Section 2: Polynomial `DAGRes` and `DAG-Res(⊕)` Refutations of `pebMaj3CNF` -/

/-- Constant-size (`15`-step) `DAGRes` gadget eliminating a `Maj₃` block `v`: given the `3`
positive 2-clauses `maj3PosClause N v p` and the `3` negative-plus-tail clauses
`maj3NegClause N v p ++ tail` (for `p ∈ pairs3`), derives `tail` in `15` steps via the complete
3-bit binary resolution tree. -/
private def resolveMaj3Elim {N : Nat} {cnf : CNF (3 * N)} (v : Fin N) (tail : Clause (3 * N))
    (b0 : DAGResBuilder cnf)
    (posIdx negIdx : (Fin 3 × Fin 3) → Nat)
    (hpos : ∀ p ∈ pairs3, b0.clauses[posIdx p]? = some (maj3PosClause N v p))
    (hneg : ∀ p ∈ pairs3, b0.clauses[negIdx p]? = some (maj3NegClause N v p ++ tail))
    (b : DAGResBuilder cnf)
    (hmono : ∀ (i : Nat) (cl : Clause (3 * N)), b0.clauses[i]? = some cl → b.clauses[i]? = some cl) :
    { p : DAGResBuilder cnf × Nat //
      p.1.steps.length = b.steps.length + 15 ∧
      (∀ (i : Nat) (cl : Clause (3 * N)), b.clauses[i]? = some cl → p.1.clauses[i]? = some cl) ∧
      p.1.clauses[p.2]? = some tail } := by
  let mLit : Fin 3 → Bool → Lit (3 * N) := fun j s => ⟨maj3Var N v j, s⟩
  let j0 : Fin 3 := ⟨0, by decide⟩
  let j1 : Fin 3 := ⟨1, by decide⟩
  let j2 : Fin 3 := ⟨2, by decide⟩
  let leafClause : Bool → Bool → Bool → Clause (3 * N) := fun b0' b1' b2' =>
    [mLit j0 (!b0'), mLit j1 (!b1'), mLit j2 (!b2')] ++ tail
  let pushLeaf : (bCur : DAGResBuilder cnf) →
      (∀ (i : Nat) (cl : Clause (3 * N)),
        b0.clauses[i]? = some cl → bCur.clauses[i]? = some cl) →
      (b0' b1' b2' : Bool) →
      { p : DAGResBuilder cnf × Nat //
        p.1.steps.length = bCur.steps.length + 1 ∧
        (∀ (i : Nat) (cl : Clause (3 * N)),
          bCur.clauses[i]? = some cl → p.1.clauses[i]? = some cl) ∧
        p.1.clauses[p.2]? = some (leafClause b0' b1' b2') } :=
    fun bCur hmCur b0' b1' b2' => by
    let tgt := leafClause b0' b1' b2'
    if h01f : b0' = false ∧ b1' = false then
      have hv : (DAGResStep.weaken (posIdx (j0, j1)) tgt).isValid cnf bCur.clauses = true := by
        dsimp only [DAGResStep.isValid]
        rw [hmCur _ _ (hpos (j0, j1) (by decide))]
        simp [maj3PosClause, tgt, leafClause, mLit, h01f.1, h01f.2]
      obtain ⟨⟨b', idx⟩, heq, _, hm', hg'⟩ := bCur.push (.weaken (posIdx (j0, j1)) tgt) hv
      exact ⟨(b', idx), by dsimp only at heq ⊢; rw [heq, List.length_append, List.length_singleton],
        hm', hg'⟩
    else if h02f : b0' = false ∧ b2' = false then
      have hv : (DAGResStep.weaken (posIdx (j0, j2)) tgt).isValid cnf bCur.clauses = true := by
        dsimp only [DAGResStep.isValid]
        rw [hmCur _ _ (hpos (j0, j2) (by decide))]
        simp [maj3PosClause, tgt, leafClause, mLit, h02f.1, h02f.2]
      obtain ⟨⟨b', idx⟩, heq, _, hm', hg'⟩ := bCur.push (.weaken (posIdx (j0, j2)) tgt) hv
      exact ⟨(b', idx), by dsimp only at heq ⊢; rw [heq, List.length_append, List.length_singleton],
        hm', hg'⟩
    else if h12f : b1' = false ∧ b2' = false then
      have hv : (DAGResStep.weaken (posIdx (j1, j2)) tgt).isValid cnf bCur.clauses = true := by
        dsimp only [DAGResStep.isValid]
        rw [hmCur _ _ (hpos (j1, j2) (by decide))]
        simp [maj3PosClause, tgt, leafClause, mLit, h12f.1, h12f.2]
      obtain ⟨⟨b', idx⟩, heq, _, hm', hg'⟩ := bCur.push (.weaken (posIdx (j1, j2)) tgt) hv
      exact ⟨(b', idx), by dsimp only at heq ⊢; rw [heq, List.length_append, List.length_singleton],
        hm', hg'⟩
    else if h01t : b0' = true ∧ b1' = true then
      have hv : (DAGResStep.weaken (negIdx (j0, j1)) tgt).isValid cnf bCur.clauses = true := by
        dsimp only [DAGResStep.isValid]
        rw [hmCur _ _ (hneg (j0, j1) (by decide))]
        rw [List.all_eq_true]; intro l hl
        rcases List.mem_append.mp hl with h1 | h2
        · simp [maj3NegClause] at h1
          rcases h1 with rfl | rfl <;> simp [tgt, leafClause, mLit, h01t.1, h01t.2]
        · exact decide_eq_true (List.mem_append_right _ h2)
      obtain ⟨⟨b', idx⟩, heq, _, hm', hg'⟩ := bCur.push (.weaken (negIdx (j0, j1)) tgt) hv
      exact ⟨(b', idx), by dsimp only at heq ⊢; rw [heq, List.length_append, List.length_singleton],
        hm', hg'⟩
    else if h02t : b0' = true ∧ b2' = true then
      have hv : (DAGResStep.weaken (negIdx (j0, j2)) tgt).isValid cnf bCur.clauses = true := by
        dsimp only [DAGResStep.isValid]
        rw [hmCur _ _ (hneg (j0, j2) (by decide))]
        rw [List.all_eq_true]; intro l hl
        rcases List.mem_append.mp hl with h1 | h2
        · simp [maj3NegClause] at h1
          rcases h1 with rfl | rfl <;> simp [tgt, leafClause, mLit, h02t.1, h02t.2]
        · exact decide_eq_true (List.mem_append_right _ h2)
      obtain ⟨⟨b', idx⟩, heq, _, hm', hg'⟩ := bCur.push (.weaken (negIdx (j0, j2)) tgt) hv
      exact ⟨(b', idx), by dsimp only at heq ⊢; rw [heq, List.length_append, List.length_singleton],
        hm', hg'⟩
    else
      have h12t : b1' = true ∧ b2' = true := by
        cases b0' <;> cases b1' <;> cases b2' <;> simp_all
      have hv : (DAGResStep.weaken (negIdx (j1, j2)) tgt).isValid cnf bCur.clauses = true := by
        dsimp only [DAGResStep.isValid]
        rw [hmCur _ _ (hneg (j1, j2) (by decide))]
        rw [List.all_eq_true]; intro l hl
        rcases List.mem_append.mp hl with h1 | h2
        · simp [maj3NegClause] at h1
          rcases h1 with rfl | rfl <;> simp [tgt, leafClause, mLit, h12t.1, h12t.2]
        · exact decide_eq_true (List.mem_append_right _ h2)
      obtain ⟨⟨b', idx⟩, heq, _, hm', hg'⟩ := bCur.push (.weaken (negIdx (j1, j2)) tgt) hv
      exact ⟨(b', idx), by dsimp only at heq ⊢; rw [heq, List.length_append, List.length_singleton],
        hm', hg'⟩
  let res2 : (bCur : DAGResBuilder cnf) →
      (∀ (i : Nat) (cl : Clause (3 * N)),
        b0.clauses[i]? = some cl → bCur.clauses[i]? = some cl) →
      (b0' b1' : Bool) →
      { p : DAGResBuilder cnf × Nat //
        p.1.steps.length = bCur.steps.length + 3 ∧
        (∀ (i : Nat) (cl : Clause (3 * N)),
          bCur.clauses[i]? = some cl → p.1.clauses[i]? = some cl) ∧
        p.1.clauses[p.2]? = some ([mLit j0 (!b0'), mLit j1 (!b1')] ++ tail) } :=
    fun bCur hmCur b0' b1' => by
    obtain ⟨⟨b1, iF⟩, hl1, hm1, hg1⟩ := pushLeaf bCur hmCur b0' b1' false
    obtain ⟨⟨b2, iT⟩, hl2, hm2, hg2⟩ :=
      pushLeaf b1 (fun i cl hi => hm1 i cl (hmCur i cl hi)) b0' b1' true
    let out := [mLit j0 (!b0'), mLit j1 (!b1')] ++ tail
    obtain ⟨⟨b3, iR⟩, hl3, hm3, hg3⟩ := b2.pushResolve (maj3Var N v j2) iF iT
      (leafClause b0' b1' false) (leafClause b0' b1' true) out (hm2 _ _ hg1) hg2
      (by simp [leafClause, mLit]) (by simp [leafClause, mLit])
      (fun l hl => by
        rcases List.mem_append.mp hl with h1 | h2
        · simp [mLit] at h1; rcases h1 with rfl | rfl | rfl <;> simp [out, mLit]
        · exact Or.inr (List.mem_append_right _ h2))
      (fun l hl => by
        rcases List.mem_append.mp hl with h1 | h2
        · simp [mLit] at h1; rcases h1 with rfl | rfl | rfl <;> simp [out, mLit]
        · exact Or.inr (List.mem_append_right _ h2))
    exact ⟨(b3, iR), by dsimp only at *; omega,
      fun i cl hi => hm3 _ _ (hm2 _ _ (hm1 _ _ hi)), hg3⟩
  let res1 : (bCur : DAGResBuilder cnf) →
      (∀ (i : Nat) (cl : Clause (3 * N)),
        b0.clauses[i]? = some cl → bCur.clauses[i]? = some cl) →
      (b0' : Bool) →
      { p : DAGResBuilder cnf × Nat //
        p.1.steps.length = bCur.steps.length + 7 ∧
        (∀ (i : Nat) (cl : Clause (3 * N)),
          bCur.clauses[i]? = some cl → p.1.clauses[i]? = some cl) ∧
        p.1.clauses[p.2]? = some ([mLit j0 (!b0')] ++ tail) } :=
    fun bCur hmCur b0' => by
    obtain ⟨⟨b1, iF⟩, hl1, hm1, hg1⟩ := res2 bCur hmCur b0' false
    obtain ⟨⟨b2, iT⟩, hl2, hm2, hg2⟩ :=
      res2 b1 (fun i cl hi => hm1 i cl (hmCur i cl hi)) b0' true
    let out := [mLit j0 (!b0')] ++ tail
    obtain ⟨⟨b3, iR⟩, hl3, hm3, hg3⟩ := b2.pushResolve (maj3Var N v j1) iF iT
      ([mLit j0 (!b0'), mLit j1 true] ++ tail) ([mLit j0 (!b0'), mLit j1 false] ++ tail) out
      (hm2 _ _ hg1) hg2 (by simp [mLit]) (by simp [mLit])
      (fun l hl => by
        rcases List.mem_append.mp hl with h1 | h2
        · simp [mLit] at h1; rcases h1 with rfl | rfl <;> simp [out, mLit]
        · exact Or.inr (List.mem_append_right _ h2))
      (fun l hl => by
        rcases List.mem_append.mp hl with h1 | h2
        · simp [mLit] at h1; rcases h1 with rfl | rfl <;> simp [out, mLit]
        · exact Or.inr (List.mem_append_right _ h2))
    exact ⟨(b3, iR), by dsimp only at *; omega,
      fun i cl hi => hm3 _ _ (hm2 _ _ (hm1 _ _ hi)), hg3⟩
  obtain ⟨⟨b1, iF⟩, hl1, hm1, hg1⟩ := res1 b hmono false
  obtain ⟨⟨b2, iT⟩, hl2, hm2, hg2⟩ :=
    res1 b1 (fun i cl hi => hm1 i cl (hmono i cl hi)) true
  obtain ⟨⟨b3, iR⟩, hl3, hm3, hg3⟩ := b2.pushResolve (maj3Var N v j0) iF iT
    ([mLit j0 true] ++ tail) ([mLit j0 false] ++ tail) tail
    (hm2 _ _ hg1) hg2 (by simp [mLit]) (by simp [mLit])
    (fun l hl => by
      rcases List.mem_append.mp hl with h1 | h2
      · simp [mLit] at h1; exact Or.inl h1
      · exact Or.inr h2)
    (fun l hl => by
      rcases List.mem_append.mp hl with h1 | h2
      · simp [mLit] at h1; exact Or.inl h1
      · exact Or.inr h2)
  exact ⟨(b3, iR), by dsimp only at *; omega,
    fun i cl hi => hm3 _ _ (hm2 _ _ (hm1 _ _ hi)), hg3⟩

/-- Push one propagation axiom `maj3PropClause` and reorder `w`'s negative 2-clause to the front
by 1 weakening step (`2` steps total). -/
private def pushMaj3PropSwapped (h r c : Nat) (hh : 1 ≤ h) (hr : r + 1 < h) (hc : c ≤ r)
    (p₁ p₂ p₃ : Fin 3 × Fin 3) (hp1 : p₁ ∈ pairs3) (hp2 : p₂ ∈ pairs3) (hp3 : p₃ ∈ pairs3)
    (b : DAGResBuilder (pebMaj3CNF h hh)) :
    { q : DAGResBuilder (pebMaj3CNF h hh) × Nat //
      q.1.steps.length = b.steps.length + 2 ∧
      (∀ (i : Nat) (cl : Clause (3 * tri h)),
        b.clauses[i]? = some cl → q.1.clauses[i]? = some cl) ∧
      q.1.clauses[q.2]? = some
        (maj3NegClause (tri h) (pyrIdx h (r + 1) (c + 1) hr (by omega)) p₂ ++
          (maj3NegClause (tri h) (pyrIdx h (r + 1) c hr (by omega)) p₁ ++
            maj3PosClause (tri h) (pyrIdx h r c (by omega) hc) p₃)) } := by
  let N := tri h
  let u := pyrIdx h (r + 1) c hr (by omega)
  let w := pyrIdx h (r + 1) (c + 1) hr (by omega)
  let pV := pyrIdx h r c (by omega) hc
  obtain ⟨⟨b1, iAx⟩, hl1, hm1, hg1⟩ :=
    b.pushAx (maj3PropClause h r c hr hc p₁ p₂ p₃)
      (maj3PropClause_mem h r c hh hr hc hp1 hp2 hp3)
  let tgt := maj3NegClause N w p₂ ++ (maj3NegClause N u p₁ ++ maj3PosClause N pV p₃)
  have hwk : (DAGResStep.weaken iAx tgt).isValid (pebMaj3CNF h hh) b1.clauses = true := by
    dsimp only [DAGResStep.isValid]
    rw [hg1]
    rw [List.all_eq_true]
    intro l hl
    dsimp only [maj3PropClause] at hl
    rcases List.mem_append.mp hl with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact decide_eq_true (List.mem_append_right _ (List.mem_append_left _ h1))
      · exact decide_eq_true (List.mem_append_left _ h2)
    · exact decide_eq_true (List.mem_append_right _ (List.mem_append_right _ h3))
  obtain ⟨⟨b2, iW⟩, heq2, _, hm2, hg2⟩ := b1.push (.weaken iAx tgt) hwk
  exact ⟨(b2, iW), by dsimp only at hl1 heq2 ⊢; rw [heq2, List.length_append, List.length_singleton]; omega,
    fun i cl hi => hm2 _ _ (hm1 _ _ hi), hg2⟩

/-- Derive `maj3PosClause N pV p₃` for a single pair `p₃ ∈ pairs3` at internal vertex `(r, c)`
from its two children `u, w` in `78` steps (`3 * 21` w-elims + `15` u-elim). -/
private def buildMaj3SingleTarget (h r c : Nat) (hh : 1 ≤ h) (hr : r + 1 < h) (hc : c ≤ r)
    (p₃ : Fin 3 × Fin 3) (hp3 : p₃ ∈ pairs3)
    (b0 : DAGResBuilder (pebMaj3CNF h hh))
    (fU fW : (Fin 3 × Fin 3) → Nat)
    (hU : ∀ p ∈ pairs3, b0.clauses[fU p]? =
      some (maj3PosClause (tri h) (pyrIdx h (r + 1) c hr (by omega)) p))
    (hW : ∀ p ∈ pairs3, b0.clauses[fW p]? =
      some (maj3PosClause (tri h) (pyrIdx h (r + 1) (c + 1) hr (by omega)) p))
    (b : DAGResBuilder (pebMaj3CNF h hh))
    (hmb : ∀ (i : Nat) (cl : Clause (3 * tri h)),
      b0.clauses[i]? = some cl → b.clauses[i]? = some cl) :
    { q : DAGResBuilder (pebMaj3CNF h hh) × Nat //
      q.1.steps.length = b.steps.length + 78 ∧
      (∀ (i : Nat) (cl : Clause (3 * tri h)),
        b.clauses[i]? = some cl → q.1.clauses[i]? = some cl) ∧
      q.1.clauses[q.2]? =
        some (maj3PosClause (tri h) (pyrIdx h r c (by omega) hc) p₃) } := by
  let N := tri h
  let u := pyrIdx h (r + 1) c hr (by omega)
  let w := pyrIdx h (r + 1) (c + 1) hr (by omega)
  let pV := pyrIdx h r c (by omega) hc
  let q0 : Fin 3 × Fin 3 := (⟨0, by decide⟩, ⟨1, by decide⟩)
  let q1 : Fin 3 × Fin 3 := (⟨0, by decide⟩, ⟨2, by decide⟩)
  let q2 : Fin 3 × Fin 3 := (⟨1, by decide⟩, ⟨2, by decide⟩)
  let elimW : (p₁ : Fin 3 × Fin 3) → p₁ ∈ pairs3 → (bCur : DAGResBuilder (pebMaj3CNF h hh)) →
      (∀ (i : Nat) (cl : Clause (3 * N)),
        b0.clauses[i]? = some cl → bCur.clauses[i]? = some cl) →
      { q : DAGResBuilder (pebMaj3CNF h hh) × Nat //
        q.1.steps.length = bCur.steps.length + 21 ∧
        (∀ (i : Nat) (cl : Clause (3 * N)),
          bCur.clauses[i]? = some cl → q.1.clauses[i]? = some cl) ∧
        q.1.clauses[q.2]? = some (maj3NegClause N u p₁ ++ maj3PosClause N pV p₃) } :=
    fun p₁ hp1 bCur hmCur => by
    obtain ⟨⟨b1, i0⟩, hl1, hm1, hg1⟩ :=
      pushMaj3PropSwapped h r c hh hr hc p₁ q0 p₃ hp1 (by decide) hp3 bCur
    obtain ⟨⟨b2, i1⟩, hl2, hm2, hg2⟩ :=
      pushMaj3PropSwapped h r c hh hr hc p₁ q1 p₃ hp1 (by decide) hp3 b1
    obtain ⟨⟨b3, i2⟩, hl3, hm3, hg3⟩ :=
      pushMaj3PropSwapped h r c hh hr hc p₁ q2 p₃ hp1 (by decide) hp3 b2
    let negW : (Fin 3 × Fin 3) → Nat := fun p =>
      if p = q0 then i0 else if p = q1 then i1 else i2
    have hposW : ∀ p ∈ pairs3, b3.clauses[fW p]? = some (maj3PosClause N w p) := fun p hp =>
      hm3 _ _ (hm2 _ _ (hm1 _ _ (hmCur _ _ (hW p hp))))
    have hnegW : ∀ p ∈ pairs3,
        b3.clauses[negW p]? = some (maj3NegClause N w p ++ (maj3NegClause N u p₁ ++ maj3PosClause N pV p₃)) := by
      intro p hp
      dsimp only [pairs3] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · simpa [negW, q0] using hm3 _ _ (hm2 _ _ hg1)
      · simpa [negW, q0, q1] using hm3 _ _ hg2
      · simpa [negW, q0, q1, q2] using hg3
    obtain ⟨⟨b4, iOut⟩, hl4, hm4, hg4⟩ :=
      resolveMaj3Elim w (maj3NegClause N u p₁ ++ maj3PosClause N pV p₃) b3 fW negW hposW hnegW
        b3 (fun _ _ h => h)
    exact ⟨(b4, iOut), by dsimp only at *; omega,
      fun i cl hi => hm4 _ _ (hm3 _ _ (hm2 _ _ (hm1 _ _ hi))), hg4⟩
  obtain ⟨⟨b1, iU0⟩, hl1, hm1, hg1⟩ := elimW q0 (by decide) b hmb
  obtain ⟨⟨b2, iU1⟩, hl2, hm2, hg2⟩ :=
    elimW q1 (by decide) b1 (fun i cl hi => hm1 i cl (hmb i cl hi))
  obtain ⟨⟨b3, iU2⟩, hl3, hm3, hg3⟩ :=
    elimW q2 (by decide) b2 (fun i cl hi => hm2 i cl (hm1 i cl (hmb i cl hi)))
  let negU : (Fin 3 × Fin 3) → Nat := fun p =>
    if p = q0 then iU0 else if p = q1 then iU1 else iU2
  have hposU : ∀ p ∈ pairs3, b3.clauses[fU p]? = some (maj3PosClause N u p) := fun p hp =>
    hm3 _ _ (hm2 _ _ (hm1 _ _ (hmb _ _ (hU p hp))))
  have hnegU : ∀ p ∈ pairs3,
      b3.clauses[negU p]? = some (maj3NegClause N u p ++ maj3PosClause N pV p₃) := by
    intro p hp
    dsimp only [pairs3] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · simpa [negU, q0] using hm3 _ _ (hm2 _ _ hg1)
    · simpa [negU, q0, q1] using hm3 _ _ hg2
    · simpa [negU, q0, q1, q2] using hg3
  obtain ⟨⟨b4, iOut⟩, hl4, hm4, hg4⟩ :=
    resolveMaj3Elim u (maj3PosClause N pV p₃) b3 fU negU hposU hnegU b3 (fun _ _ h => h)
  exact ⟨(b4, iOut), by dsimp only at *; omega,
    fun i cl hi => hm4 _ _ (hm3 _ _ (hm2 _ _ (hm1 _ _ hi))), hg4⟩

/-- Derive all 3 positive 2-clauses for internal vertex `(r, c)` in `234` steps. -/
private def buildMaj3Vertex (h r c : Nat) (hh : 1 ≤ h) (hr : r + 1 < h) (hc : c ≤ r)
    (b0 : DAGResBuilder (pebMaj3CNF h hh))
    (fU fW : (Fin 3 × Fin 3) → Nat)
    (hU : ∀ p ∈ pairs3, b0.clauses[fU p]? =
      some (maj3PosClause (tri h) (pyrIdx h (r + 1) c hr (by omega)) p))
    (hW : ∀ p ∈ pairs3, b0.clauses[fW p]? =
      some (maj3PosClause (tri h) (pyrIdx h (r + 1) (c + 1) hr (by omega)) p))
    (b : DAGResBuilder (pebMaj3CNF h hh))
    (hmb : ∀ (i : Nat) (cl : Clause (3 * tri h)),
      b0.clauses[i]? = some cl → b.clauses[i]? = some cl) :
    { q : DAGResBuilder (pebMaj3CNF h hh) × ((Fin 3 × Fin 3) → Nat) //
      q.1.steps.length = b.steps.length + 234 ∧
      (∀ (i : Nat) (cl : Clause (3 * tri h)),
        b.clauses[i]? = some cl → q.1.clauses[i]? = some cl) ∧
      ∀ p ∈ pairs3, q.1.clauses[q.2 p]? =
        some (maj3PosClause (tri h) (pyrIdx h r c (by omega) hc) p) } := by
  let q0 : Fin 3 × Fin 3 := (⟨0, by decide⟩, ⟨1, by decide⟩)
  let q1 : Fin 3 × Fin 3 := (⟨0, by decide⟩, ⟨2, by decide⟩)
  let q2 : Fin 3 × Fin 3 := (⟨1, by decide⟩, ⟨2, by decide⟩)
  obtain ⟨⟨b1, i0⟩, hl1, hm1, hg1⟩ := buildMaj3SingleTarget h r c hh hr hc q0 (by decide) b0 fU fW hU hW b hmb
  obtain ⟨⟨b2, i1⟩, hl2, hm2, hg2⟩ :=
    buildMaj3SingleTarget h r c hh hr hc q1 (by decide) b0 fU fW hU hW b1
      (fun i cl hi => hm1 i cl (hmb i cl hi))
  obtain ⟨⟨b3, i2⟩, hl3, hm3, hg3⟩ :=
    buildMaj3SingleTarget h r c hh hr hc q2 (by decide) b0 fU fW hU hW b2
      (fun i cl hi => hm2 i cl (hm1 i cl (hmb i cl hi)))
  let fOut : (Fin 3 × Fin 3) → Nat := fun p =>
    if p = q0 then i0 else if p = q1 then i1 else i2
  refine ⟨(b3, fOut), by dsimp only at *; omega,
    fun i cl hi => hm3 _ _ (hm2 _ _ (hm1 _ _ hi)), fun p hp => ?_⟩
  dsimp only [pairs3] at hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · simpa [fOut, q0] using hm3 _ _ (hm2 _ _ hg1)
  · simpa [fOut, q0, q1] using hm3 _ _ hg2
  · simpa [fOut, q0, q1, q2] using hg3

/-- Push the bottom-row source clauses for columns `0 .. k - 1` (`3 * k` steps). -/
private def buildMaj3BottomRow (h : Nat) (hh : 1 ≤ h) :
    ∀ (k : Nat) (hk : k ≤ h),
      { q : DAGResBuilder (pebMaj3CNF h hh) × (Fin k → (Fin 3 × Fin 3) → Nat) //
        q.1.steps.length = 3 * k ∧
        ∀ (c : Fin k) (p : Fin 3 × Fin 3), p ∈ pairs3 →
          q.1.clauses[q.2 c p]? =
            some (maj3PosClause (tri h) (pyrIdx h (h - 1) c.val (by omega) (by omega)) p) }
  | 0, _ => ⟨(DAGResBuilder.empty _, fun c => Fin.elim0 c), rfl, fun c => Fin.elim0 c⟩
  | k + 1, hk => by
      obtain ⟨⟨b0, f0⟩, hl0, hg0⟩ := buildMaj3BottomRow h hh k (by omega)
      let cLast : Fin h := ⟨k, hk⟩
      let q0 : Fin 3 × Fin 3 := (⟨0, by decide⟩, ⟨1, by decide⟩)
      let q1 : Fin 3 × Fin 3 := (⟨0, by decide⟩, ⟨2, by decide⟩)
      let q2 : Fin 3 × Fin 3 := (⟨1, by decide⟩, ⟨2, by decide⟩)
      obtain ⟨⟨b1, i0⟩, hl1, hm1, hg1⟩ :=
        b0.pushAx (maj3SourceClause h hh cLast q0) (maj3SourceClause_mem h hh cLast (by decide))
      obtain ⟨⟨b2, i1⟩, hl2, hm2, hg2⟩ :=
        b1.pushAx (maj3SourceClause h hh cLast q1) (maj3SourceClause_mem h hh cLast (by decide))
      obtain ⟨⟨b3, i2⟩, hl3, hm3, hg3⟩ :=
        b2.pushAx (maj3SourceClause h hh cLast q2) (maj3SourceClause_mem h hh cLast (by decide))
      let fLast : (Fin 3 × Fin 3) → Nat := fun p =>
        if p = q0 then i0 else if p = q1 then i1 else i2
      refine ⟨(b3, fun c => if hc : c.val < k then f0 ⟨c.val, hc⟩ else fLast),
        by dsimp only at *; omega, fun c p hp => ?_⟩
      by_cases hc : c.val < k
      · simp only [hc, ↓reduceDIte]
        exact hm3 _ _ (hm2 _ _ (hm1 _ _ (hg0 ⟨c.val, hc⟩ p hp)))
      · simp only [hc, ↓reduceDIte]
        have hck : c.val = k := by omega
        dsimp only [pairs3] at hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · simpa [fLast, q0, maj3SourceClause, cLast, hck] using hm3 _ _ (hm2 _ _ hg1)
        · simpa [fLast, q0, q1, maj3SourceClause, cLast, hck] using hm3 _ _ hg2
        · simpa [fLast, q0, q1, q2, maj3SourceClause, cLast, hck] using hg3

/-- Derive an entire internal row `r` (`columns 0 .. k - 1`) in `234 * k` steps. -/
private def buildMaj3InternalRow (h r : Nat) (hh : 1 ≤ h) (hr : r + 1 < h)
    (b0 : DAGResBuilder (pebMaj3CNF h hh))
    (fChild : Fin (r + 2) → (Fin 3 × Fin 3) → Nat)
    (hChild : ∀ (c : Fin (r + 2)) (p : Fin 3 × Fin 3), p ∈ pairs3 →
      b0.clauses[fChild c p]? =
        some (maj3PosClause (tri h) (pyrIdx h (r + 1) c.val hr (by omega)) p)) :
    ∀ (k : Nat) (hk : k ≤ r + 1) (b : DAGResBuilder (pebMaj3CNF h hh)),
      (∀ (i : Nat) (cl : Clause (3 * tri h)),
        b0.clauses[i]? = some cl → b.clauses[i]? = some cl) →
      { q : DAGResBuilder (pebMaj3CNF h hh) × (Fin k → (Fin 3 × Fin 3) → Nat) //
        q.1.steps.length = b.steps.length + 234 * k ∧
        (∀ (i : Nat) (cl : Clause (3 * tri h)),
          b.clauses[i]? = some cl → q.1.clauses[i]? = some cl) ∧
        ∀ (c : Fin k) (p : Fin 3 × Fin 3), p ∈ pairs3 →
          q.1.clauses[q.2 c p]? =
            some (maj3PosClause (tri h) (pyrIdx h r c.val (by omega) (by omega)) p) }
  | 0, _, b, _ => ⟨(b, fun c => Fin.elim0 c), by simp, fun _ _ h => h, fun c => Fin.elim0 c⟩
  | k + 1, hk, b, hmb => by
      obtain ⟨⟨b1, f1⟩, hl1, hm1, hg1⟩ :=
        buildMaj3InternalRow h r hh hr b0 fChild hChild k (by omega) b hmb
      obtain ⟨⟨b2, fLast⟩, hl2, hm2, hg2⟩ :=
        buildMaj3Vertex h r k hh hr (by omega) b0
          (fChild ⟨k, by omega⟩) (fChild ⟨k + 1, by omega⟩)
          (fun p hp => hChild ⟨k, by omega⟩ p hp)
          (fun p hp => hChild ⟨k + 1, by omega⟩ p hp)
          b1 (fun i cl hi => hm1 i cl (hmb i cl hi))
      refine ⟨(b2, fun c => if hc : c.val < k then f1 ⟨c.val, hc⟩ else fLast),
        by dsimp only at *; omega, fun i cl hi => hm2 _ _ (hm1 _ _ hi), fun c p hp => ?_⟩
      by_cases hc : c.val < k
      · simp only [hc, ↓reduceDIte]
        exact hm2 _ _ (hg1 ⟨c.val, hc⟩ p hp)
      · simp only [hc, ↓reduceDIte]
        have hck : c.val = k := by omega
        simpa [hck] using hg2 p hp

/-- Derive all rows bottom-up from row `h - 1` up to row `h - 1 - d`. -/
private def buildMaj3RowsUp (h : Nat) (hh : 1 ≤ h) :
    ∀ (d : Nat) (_hd : d ≤ h - 1),
      { q : DAGResBuilder (pebMaj3CNF h hh) ×
            (Fin (h - 1 - d + 1) → (Fin 3 × Fin 3) → Nat) //
        q.1.steps.length ≤ (tri h - tri (h - 1 - d)) * 234 ∧
        ∀ (c : Fin (h - 1 - d + 1)) (p : Fin 3 × Fin 3), p ∈ pairs3 →
          q.1.clauses[q.2 c p]? =
            some (maj3PosClause (tri h) (pyrIdx h (h - 1 - d) c.val (by omega) (by omega)) p) }
  | 0, _ => by
      obtain ⟨⟨b, f⟩, hl, hg⟩ := buildMaj3BottomRow h hh h (Nat.le_refl h)
      refine ⟨(b, fun c => f ⟨c.val, by omega⟩), ?_, fun c p hp => ?_⟩
      · dsimp only at hl ⊢
        have htri : tri h = tri (h - 1) + h := by
          have h1 : h = (h - 1) + 1 := by omega
          conv_lhs => rw [h1, tri_succ]
          omega
        have hsub0 : tri h - tri (h - 1 - 0) = h := by simp only [Nat.sub_zero]; omega
        rw [hsub0]; omega
      · simpa using hg ⟨c.val, by omega⟩ p hp
  | d + 1, hd => by
      obtain ⟨⟨bPrev, fChild⟩, hlPrev, hgPrev⟩ := buildMaj3RowsUp h hh d (by omega)
      have hr : (h - 1 - (d + 1)) + 1 < h := by omega
      have heqRow : h - 1 - (d + 1) + 1 = h - 1 - d := by omega
      have hchild : ∀ (c : Fin ((h - 1 - (d + 1)) + 2)) (p : Fin 3 × Fin 3), p ∈ pairs3 →
          bPrev.clauses[fChild ⟨c.val, by omega⟩ p]? =
            some (maj3PosClause (tri h)
              (pyrIdx h ((h - 1 - (d + 1)) + 1) c.val hr (by omega)) p) := by
        intro c p hp
        have h1 := hgPrev ⟨c.val, by omega⟩ p hp
        simpa [heqRow] using h1
      obtain ⟨⟨bNext, fNext⟩, hlNext, _, hgNext⟩ :=
        buildMaj3InternalRow h (h - 1 - (d + 1)) hh hr bPrev
          (fun c => fChild ⟨c.val, by omega⟩) hchild
          (h - 1 - (d + 1) + 1) (Nat.le_refl _) bPrev (fun _ _ h => h)
      refine ⟨(bNext, fun c => fNext ⟨c.val, by omega⟩), ?_, fun c p hp => ?_⟩
      · dsimp only at hlPrev hlNext ⊢
        have ht1 : tri (h - 1 - d) = tri (h - 1 - (d + 1)) + (h - 1 - (d + 1) + 1) := by
          rw [← heqRow, tri_succ]
        have ht2 : tri (h - 1 - d) ≤ tri h := tri_mono (by omega)
        have ht3 : tri (h - 1 - (d + 1)) ≤ tri h := tri_mono (by omega)
        have hsub : (tri h - tri (h - 1 - d)) + (h - 1 - (d + 1) + 1) =
            tri h - tri (h - 1 - (d + 1)) := by omega
        rw [← hsub, Nat.add_mul]
        omega
      · simpa using hgNext ⟨c.val, by omega⟩ p hp

/-- **Polynomial `DAGRes` Refutation of `pebMaj3CNF h`:**
For every `h ≥ 1`, `pebMaj3CNF h hh` admits an explicit `DAGResProof` of size
`≤ 234 * tri h + 20`. -/
theorem pebMaj3CNF_dagRes_poly (h : Nat) (hh : 1 ≤ h) :
    ∃ π : DAGResProof (pebMaj3CNF h hh), π.size ≤ 234 * tri h + 20 := by
  obtain ⟨⟨bTop, fTop⟩, hlTop, hgTop⟩ := buildMaj3RowsUp h hh (h - 1) (Nat.le_refl _)
  dsimp only at hlTop
  let N := tri h
  let rt := pyrIdx h 0 0 hh (Nat.le_refl 0)
  let q0 : Fin 3 × Fin 3 := (⟨0, by decide⟩, ⟨1, by decide⟩)
  let q1 : Fin 3 × Fin 3 := (⟨0, by decide⟩, ⟨2, by decide⟩)
  let q2 : Fin 3 × Fin 3 := (⟨1, by decide⟩, ⟨2, by decide⟩)
  obtain ⟨⟨b1, iS0⟩, hl1, hm1, hg1⟩ :=
    bTop.pushAx (maj3SinkClause h hh q0) (maj3SinkClause_mem h hh (by decide))
  obtain ⟨⟨b2, iS1⟩, hl2, hm2, hg2⟩ :=
    b1.pushAx (maj3SinkClause h hh q1) (maj3SinkClause_mem h hh (by decide))
  obtain ⟨⟨b3, iS2⟩, hl3, hm3, hg3⟩ :=
    b2.pushAx (maj3SinkClause h hh q2) (maj3SinkClause_mem h hh (by decide))
  let posRoot : (Fin 3 × Fin 3) → Nat := fTop ⟨0, by omega⟩
  let negRoot : (Fin 3 × Fin 3) → Nat := fun p =>
    if p = q0 then iS0 else if p = q1 then iS1 else iS2
  have hposR : ∀ p ∈ pairs3, b3.clauses[posRoot p]? = some (maj3PosClause N rt p) := fun p hp => by
    have hz : h - 1 - (h - 1) = 0 := Nat.sub_self (h - 1)
    have h0 : bTop.clauses[posRoot p]? = some (maj3PosClause N rt p) := by
      simpa [posRoot, N, rt, hz] using hgTop ⟨0, by omega⟩ p hp
    exact hm3 _ _ (hm2 _ _ (hm1 _ _ h0))
  have hnegR : ∀ p ∈ pairs3, b3.clauses[negRoot p]? = some (maj3NegClause N rt p ++ []) := by
    intro p hp
    dsimp only [pairs3] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · simpa [negRoot, q0, maj3SinkClause, N, rt] using hm3 _ _ (hm2 _ _ hg1)
    · simpa [negRoot, q0, q1, maj3SinkClause, N, rt] using hm3 _ _ hg2
    · simpa [negRoot, q0, q1, q2, maj3SinkClause, N, rt] using hg3
  obtain ⟨⟨bFin, iFin⟩, hlFin, _, hgFin⟩ :=
    resolveMaj3Elim rt [] b3 posRoot negRoot hposR hnegR b3 (fun _ _ h => h)
  have hwk_val : (DAGResStep.weaken iFin []).isValid (pebMaj3CNF h hh) bFin.clauses = true := by
    dsimp only [DAGResStep.isValid]; rw [hgFin]; rfl
  obtain ⟨⟨bOut, idxOut⟩, heqOut, hidxOut, _, hgOut⟩ := bFin.push (.weaken iFin []) hwk_val
  dsimp only at hl1 hl2 hl3 hlFin heqOut hidxOut hgOut
  have hlenOut : bOut.steps.length = bFin.steps.length + 1 := by
    rw [heqOut, List.length_append, List.length_singleton]
  have hneOut : bOut.steps ≠ [] := fun hc => by rw [hc, List.length_nil] at hlenOut; omega
  have hlastOut : bOut.clauses[bOut.steps.length - 1]? = some [] := by
    have : bOut.steps.length - 1 = idxOut := by omega
    rw [this]; exact hgOut
  obtain ⟨π, hsz⟩ := bOut.finish hneOut hlastOut
  refine ⟨π, ?_⟩
  have hz : tri (h - 1 - (h - 1)) = 0 := by simp [tri]
  have hmul : (tri h - tri (h - 1 - (h - 1))) * 234 = 234 * tri h := by
    rw [hz, Nat.sub_zero, Nat.mul_comm]
  omega

/-- **Polynomial `DAG-Res(⊕)` Refutation of `pebMaj3CNF h`:**
Direct compilation from `pebMaj3CNF_dagRes_poly` via `dagRes_to_dagResXor`. -/
theorem pebMaj3CNF_dagResXor_poly (h : Nat) (hh : 1 ≤ h) :
    ∃ π : DAGResXorProof (pebMaj3CNF h hh), π.size ≤ 234 * tri h + 20 := by
  obtain ⟨δ, hδ⟩ := pebMaj3CNF_dagRes_poly h hh
  obtain ⟨π, hπ⟩ := dagRes_to_dagResXor δ
  exact ⟨π, hπ ▸ hδ⟩

/-! ## Section 3: Exponential `TreeRes(⊕)` Lower Bound on `pebMaj3CNF h` (Itsykson–Sokolov) -/

/-- Remaining unfixed pyramid blocks `U = [0..N-1] \ I`. -/
def remBlocks {N : Nat} (I : List (Fin N)) : List (Fin N) :=
  (List.finRange N).filter fun v => decide (v ∉ I)

/-- Substitute fixed assignment `xFix` on blocks `I` into linear equation `e`, projecting its
linear part onto the remaining blocks `remBlocks I`. -/
def subsEq {N : Nat} (I : List (Fin N)) (xFix : F2Vec (3 * N)) (e : LinLit (3 * N)) :
    LinLit (3 * N) :=
  ⟨projVec (blockCoords N (remBlocks I)) e.vec,
   xor e.rhs (f2Dot (projVec (blockCoords N I) e.vec) xFix)⟩

/-- Merge `xFix` on blocks `I` with `y` on blocks outside `I`. -/
def mergeAssign {N : Nat} (I : List (Fin N)) (xFix y : F2Vec (3 * N)) : F2Vec (3 * N) :=
  fun i => if i ∈ blockCoords N I then xFix i else y i

private theorem mem_blockCoords_iff_local {N : Nat} {J : List (Fin N)} {i : Fin (3 * N)} :
    i ∈ blockCoords N J ↔ (⟨i.val / 3, by omega⟩ : Fin N) ∈ J := by
  dsimp only [blockCoords]
  constructor
  · intro hi
    obtain ⟨v, hv, hm⟩ := List.mem_flatMap.mp hi
    obtain ⟨j, _, heq⟩ := List.mem_map.mp hm
    have hv_eq : (⟨i.val / 3, by omega⟩ : Fin N) = v := by
      apply Fin.ext
      have hval : i.val = 3 * v.val + j.val := (congrArg Fin.val heq).symm
      have hj : j.val < 3 := j.isLt
      dsimp only; omega
    rwa [hv_eq]
  · intro hv
    refine List.mem_flatMap.mpr ⟨⟨i.val / 3, by omega⟩, hv,
      List.mem_map.mpr ⟨⟨i.val % 3, by omega⟩, List.mem_finRange _, ?_⟩⟩
    apply Fin.ext; dsimp only; omega

private theorem mem_remBlocks_iff {N : Nat} {I : List (Fin N)} {v : Fin N} :
    v ∈ remBlocks I ↔ v ∉ I := by
  dsimp only [remBlocks]
  simp [List.mem_filter, List.mem_finRange]

private theorem eval_subsEq_eq {N : Nat} (I : List (Fin N)) (xFix y : F2Vec (3 * N))
    (e : LinLit (3 * N)) :
    (subsEq I xFix e).eval y = e.eval (mergeAssign I xFix y) := by
  dsimp only [subsEq, LinLit.eval]
  have hsplit : e.vec = f2Add (projVec (blockCoords N (remBlocks I)) e.vec)
      (projVec (blockCoords N I) e.vec) := by
    funext i
    dsimp only [f2Add, projVec]
    by_cases hI : i ∈ blockCoords N I
    · have hU : i ∉ blockCoords N (remBlocks I) := fun hm =>
        (mem_remBlocks_iff.mp (mem_blockCoords_iff_local.mp hm)) (mem_blockCoords_iff_local.mp hI)
      simp [hI, hU]
    · have hU : i ∈ blockCoords N (remBlocks I) :=
        mem_blockCoords_iff_local.mpr (mem_remBlocks_iff.mpr fun hm =>
          hI (mem_blockCoords_iff_local.mpr hm))
      simp [hI, hU]
  have hdotU : f2Dot (projVec (blockCoords N (remBlocks I)) e.vec) (mergeAssign I xFix y) =
      f2Dot (projVec (blockCoords N (remBlocks I)) e.vec) y := by
    refine f2Dot_congr_on_supp fun i hi => ?_
    dsimp only [projVec] at hi
    by_cases hU : i ∈ blockCoords N (remBlocks I)
    · have hnotI : i ∉ blockCoords N I := fun hm =>
        (mem_remBlocks_iff.mp (mem_blockCoords_iff_local.mp hU)) (mem_blockCoords_iff_local.mp hm)
      dsimp only [mergeAssign]; simp [hnotI]
    · simp [hU] at hi
  have hdotI : f2Dot (projVec (blockCoords N I) e.vec) (mergeAssign I xFix y) =
      f2Dot (projVec (blockCoords N I) e.vec) xFix := by
    refine f2Dot_congr_on_supp fun i hi => ?_
    dsimp only [projVec] at hi
    by_cases hI : i ∈ blockCoords N I
    · dsimp only [mergeAssign]; simp [hI]
    · simp [hI] at hi
  conv_rhs => rw [hsplit]
  rw [f2Dot_add_left, hdotU, hdotI]
  cases f2Dot (projVec (blockCoords N (remBlocks I)) e.vec) y <;>
    cases f2Dot (projVec (blockCoords N I) e.vec) xFix <;>
    cases e.rhs <;> rfl

private theorem subsEq_neg {N : Nat} (I : List (Fin N)) (xFix : F2Vec (3 * N))
    (e : LinLit (3 * N)) :
    subsEq I xFix e.neg = (subsEq I xFix e).neg := by
  dsimp only [subsEq, LinLit.neg]
  congr 1
  cases e.rhs <;> cases f2Dot (projVec (blockCoords N I) e.vec) xFix <;> rfl

private theorem maj3_from_one_pivot_rref {N : Nat} {Bpiv : List (Fin (3 * N) × LinLit (3 * N))}
    (hblk : ((Bpiv.map Prod.fst).map fun i => i.val / 3).Nodup)
    (v : Fin N) (s : Bool) (xFree : F2Vec (3 * N))
    (hx : ∀ j : Fin 3, xFree (maj3Var N v j) = s) :
    maj3 (fun j => rrefSolve Bpiv xFree (maj3Var N v j)) = s := by
  -- At most one coordinate `j ∈ Fin 3` of block `v` can appear as a pivot in `Bpiv`.
  have huniq : ∀ j₁ j₂ : Fin 3,
      maj3Var N v j₁ ∈ Bpiv.map Prod.fst →
      maj3Var N v j₂ ∈ Bpiv.map Prod.fst → j₁ = j₂ := by
    intro j₁ j₂ h1 h2
    have haux : ∀ L : List (Fin (3 * N)), (L.map fun i => i.val / 3).Nodup →
        ∀ a ∈ L, ∀ b ∈ L, a.val / 3 = b.val / 3 → a = b := by
      intro L hL
      induction L with
      | nil => intro _ h; cases h
      | cons x xs ih =>
          obtain ⟨hx_not, hxs⟩ := List.nodup_cons.mp hL
          intro a ha b hb hab
          rcases List.mem_cons.mp ha with rfl | ha' <;>
            rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · exact False.elim (hx_not (List.mem_map.mpr ⟨b, hb', hab.symm⟩))
          · exact False.elim (hx_not (List.mem_map.mpr ⟨a, ha', hab⟩))
          · exact ih hxs a ha' b hb' hab
    have hdiv : (maj3Var N v j₁).val / 3 = (maj3Var N v j₂).val / 3 := by
      dsimp only [maj3Var]; omega
    have heq := haux (Bpiv.map Prod.fst) hblk _ h1 _ h2 hdiv
    have hval := congrArg Fin.val heq
    dsimp only [maj3Var] at hval
    exact Fin.ext (by omega)
  by_cases h0 : maj3Var N v ⟨0, by decide⟩ ∈ Bpiv.map Prod.fst
  · refine maj3_stifle _ s ⟨0, by decide⟩ fun j hne => ?_
    have hnp : maj3Var N v j ∉ Bpiv.map Prod.fst := fun hm => hne (huniq j ⟨0, by decide⟩ hm h0)
    rw [rrefSolve_nonpivot Bpiv xFree hnp, hx j]
  · by_cases h1 : maj3Var N v ⟨1, by decide⟩ ∈ Bpiv.map Prod.fst
    · refine maj3_stifle _ s ⟨1, by decide⟩ fun j hne => ?_
      have hnp : maj3Var N v j ∉ Bpiv.map Prod.fst := fun hm => hne (huniq j ⟨1, by decide⟩ hm h1)
      rw [rrefSolve_nonpivot Bpiv xFree hnp, hx j]
    · refine maj3_stifle _ s ⟨2, by decide⟩ fun j hne => ?_
      have hnp : maj3Var N v j ∉ Bpiv.map Prod.fst := by
        rcases j with ⟨jv, hjv⟩
        have : jv = 0 ∨ jv = 1 := by
          have : jv ≠ 2 := fun h => hne (Fin.ext h); omega
        rcases this with rfl | rfl
        · exact h0
        · exact h1
      rw [rrefSolve_nonpivot Bpiv xFree hnp, hx j]

private theorem f2Dim_cons_eq_imp_same_ker {n : Nat} (w : F2Vec n) (vecs : List (F2Vec n))
    (heq : f2Dim (w :: vecs) = f2Dim vecs) :
    ∀ a : F2Vec n, (∀ u ∈ w :: vecs, f2Dot u a = false) ↔ (∀ u ∈ vecs, f2Dot u a = false) := by
  intro a
  constructor
  · exact fun h u hu => h u (List.mem_cons_of_mem w hu)
  · intro h u hu
    rcases List.mem_cons.mp hu with heq_uw | hu'
    · rw [heq_uw]
      by_contra hne
      have htrue : f2Dot w a = true := by cases hv : f2Dot w a <;> simp [hv] at hne ⊢
      obtain ⟨hR1, hr1, hk1, _⟩ := homRREF_spec [] (List.finRange n) (fun i => List.mem_finRange i) vecs
      obtain ⟨hR2, hr2, hk2, _⟩ := homRREF_spec [] (List.finRange n) (fun i => List.mem_finRange i) (w :: vecs)
      let S1 := (allF2Vecs n).filter fun x => (homRREF [] (List.finRange n) vecs).all fun pr => pr.2.eval x
      let S2 := (allF2Vecs n).filter fun x => (homRREF [] (List.finRange n) (w :: vecs)).all fun pr => pr.2.eval x
      have hlen_eq : S2.length = S1.length := by
        dsimp only [S1, S2]
        rw [rref_sols_length hR2, rref_sols_length hR1]
        dsimp only [f2Dim] at heq
        rw [heq]
      have hsub : ∀ x ∈ S2, x ∈ S1 := fun x hx => by
        have hsat2 := List.all_eq_true.mp (List.mem_filter.mp hx).2
        have hker2 : ∀ pr ∈ homRREF [] (List.finRange n) (w :: vecs), f2Dot pr.2.vec x = false :=
          fun pr hpr => by
            have := hsat2 pr hpr; dsimp only [LinLit.eval] at this; rw [hr2 pr hpr] at this
            exact eq_of_beq this
        have hker1 : ∀ pr ∈ homRREF [] (List.finRange n) vecs, f2Dot pr.2.vec x = false :=
          (hk1 x).mpr fun v hv => (hk2 x).mp hker2 v (List.mem_cons_of_mem w hv)
        exact List.mem_filter.mpr ⟨(List.mem_filter.mp hx).1, List.all_eq_true.mpr fun pr hpr => by
          dsimp only [LinLit.eval]; rw [hker1 pr hpr, hr1 pr hpr]; rfl⟩
      have ha_in1 : a ∈ S1 := by
        have hmem_all : a ∈ allF2Vecs n := by
          -- Derive `a ∈ allF2Vecs n` from `a ∈ allFinFuns n [false, true]`
          dsimp only [allF2Vecs]
          have haux : ∀ (k : Nat) (f : Fin k → Bool), f ∈ allFinFuns k [false, true] := by
            intro k
            induction k with
            | zero =>
                intro f
                have : f = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
                rw [this]; exact List.mem_cons_self
            | succ k ih =>
                intro f
                dsimp only [allFinFuns]
                refine List.mem_flatMap.mpr ⟨f 0, by cases f 0 <;> decide,
                  List.mem_map.mpr ⟨fun i => f i.succ, ih _, ?_⟩⟩
                funext i; cases i using Fin.cases <;> rfl
          exact haux n a
        exact List.mem_filter.mpr ⟨hmem_all, List.all_eq_true.mpr fun pr hpr => by
          dsimp only [LinLit.eval]; rw [(hk1 a).mpr h pr hpr, hr1 pr hpr]; rfl⟩
      have ha_not2 : a ∉ S2 := fun hm => by
        have hsat2 := List.all_eq_true.mp (List.mem_filter.mp hm).2
        have hker2 : ∀ pr ∈ homRREF [] (List.finRange n) (w :: vecs), f2Dot pr.2.vec a = false :=
          fun pr hpr => by
            have := hsat2 pr hpr; dsimp only [LinLit.eval] at this; rw [hr2 pr hpr] at this
            exact eq_of_beq this
        have h0 := (hk2 a).mp hker2 w List.mem_cons_self
        rw [htrue] at h0; cases h0
      have hnd1 : S1.Nodup := by
        dsimp only [S1, allF2Vecs]
        have haux : ∀ k : Nat, (allFinFuns k [false, true]).Nodup := by
          intro k
          induction k with
          | zero => exact List.nodup_singleton _
          | succ k ih =>
              dsimp only [allFinFuns]
              have hinj : ∀ b : Bool,
                  Function.Injective (fun (f : Fin k → Bool) =>
                    (Fin.cases b f : Fin (k + 1) → Bool)) := by
                intro b f₁ f₂ hEq; funext i; simpa using congrFun hEq i.succ
              simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nodup_append]
              refine ⟨ih.map (hinj false), ih.map (hinj true), fun f hf g hg hfg => ?_⟩
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg
              have h0 := congrFun hfg 0; cases h0
        exact (haux n).filter _
      have hnd2 : S2.Nodup := by
        dsimp only [S2, allF2Vecs]
        have haux : ∀ k : Nat, (allFinFuns k [false, true]).Nodup := by
          intro k
          induction k with
          | zero => exact List.nodup_singleton _
          | succ k ih =>
              dsimp only [allFinFuns]
              have hinj : ∀ b : Bool,
                  Function.Injective (fun (f : Fin k → Bool) =>
                    (Fin.cases b f : Fin (k + 1) → Bool)) := by
                intro b f₁ f₂ hEq; funext i; simpa using congrFun hEq i.succ
              simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nodup_append]
              refine ⟨ih.map (hinj false), ih.map (hinj true), fun f hf g hg hfg => ?_⟩
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg
              have h0 := congrFun hfg 0; cases h0
        exact (haux n).filter _
      have hsub_cons : ∀ x ∈ a :: S2, x ∈ S1 := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha_in1
        · exact hsub x hx'
      have hlen_lt := list_nodup_len_le_of_sub (a :: S2) S1 (List.nodup_cons.mpr ⟨ha_not2, hnd2⟩) hsub_cons
      simp only [List.length_cons] at hlen_lt
      omega
    · exact h u hu'

private theorem f2Dim_cons_ge {n : Nat} (w : F2Vec n) (vecs : List (F2Vec n)) :
    f2Dim vecs ≤ f2Dim (w :: vecs) := by
  have h1 := f2_rank_nullity vecs (List.finRange n)
  have h2 := f2_rank_nullity (w :: vecs) (List.finRange n)
  have hsub := f2SubDim_le_of_ker_imp (v₁ := vecs) (v₂ := w :: vecs) (List.finRange n)
    (fun a ha v hv => ha v (List.mem_cons_of_mem w hv))
  have hs1 : f2SubDim vecs (List.finRange n) = f2Dim vecs :=
    f2SubDim_eq_f2Dim_of_supp vecs (List.finRange n) (fun _ _ i hi => False.elim (hi (List.mem_finRange i)))
  have hs2 : f2SubDim (w :: vecs) (List.finRange n) = f2Dim (w :: vecs) :=
    f2SubDim_eq_f2Dim_of_supp (w :: vecs) (List.finRange n)
      (fun _ _ i hi => False.elim (hi (List.mem_finRange i)))
  omega

private theorem exists_max_len_violating {N : Nat} (U : List (Fin N)) (vecs : List (F2Vec (3 * N)))
    (hex : ∃ J : List (Fin N),
      J.Nodup ∧ (∀ v ∈ J, v ∈ U) ∧ J.length < f2SubDim vecs (blockCoords N J)) :
    ∃ Δ : List (Fin N),
      Δ.Nodup ∧ (∀ v ∈ Δ, v ∈ U) ∧ Δ.length < f2SubDim vecs (blockCoords N Δ) ∧
      ∀ K : List (Fin N), K.Nodup → (∀ v ∈ K, v ∈ U) →
        K.length < f2SubDim vecs (blockCoords N K) → K.length ≤ Δ.length := by
  have hmax : ∀ m : Nat,
      (∃ J : List (Fin N), J.Nodup ∧ (∀ v ∈ J, v ∈ U) ∧
        J.length < f2SubDim vecs (blockCoords N J) ∧ J.length ≤ m) →
      ∃ Δ : List (Fin N), Δ.Nodup ∧ (∀ v ∈ Δ, v ∈ U) ∧
        Δ.length < f2SubDim vecs (blockCoords N Δ) ∧ Δ.length ≤ m ∧
        ∀ K : List (Fin N), K.Nodup → (∀ v ∈ K, v ∈ U) →
          K.length < f2SubDim vecs (blockCoords N K) → K.length ≤ m → K.length ≤ Δ.length := by
    intro m
    induction m with
    | zero =>
        rintro ⟨J, hJnd, hJsub, hJlt, hJ0⟩
        have hJnil : J = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hJnil
        have h0 : f2SubDim vecs (blockCoords N []) = 0 := f2SubDim_nil vecs
        rw [h0] at hJlt; omega
    | succ m ih =>
        rintro ⟨J, hJnd, hJsub, hJlt, hJm⟩
        by_cases htop : ∃ K : List (Fin N), K.Nodup ∧ (∀ v ∈ K, v ∈ U) ∧
            K.length < f2SubDim vecs (blockCoords N K) ∧ K.length = m + 1
        · obtain ⟨K, hKnd, hKsub, hKlt, hKeq⟩ := htop
          exact ⟨K, hKnd, hKsub, hKlt, by omega, fun _ _ _ _ hle => by omega⟩
        · have hJle : J.length ≤ m := by
            by_contra hgt
            exact htop ⟨J, hJnd, hJsub, hJlt, by omega⟩
          obtain ⟨Δ, hΔnd, hΔsub, hΔlt, hΔm, hΔmax⟩ := ih ⟨J, hJnd, hJsub, hJlt, hJle⟩
          refine ⟨Δ, hΔnd, hΔsub, hΔlt, by omega, fun K hKnd hKsub hKlt hKle => ?_⟩
          have hKm : K.length ≤ m := by
            by_contra hgt
            exact htop ⟨K, hKnd, hKsub, hKlt, by omega⟩
          exact hΔmax K hKnd hKsub hKlt hKm
  obtain ⟨J₀, hJ0nd, hJ0sub, hJ0lt⟩ := hex
  have hleU : J₀.length ≤ U.length := list_nodup_len_le_of_sub J₀ U hJ0nd hJ0sub
  obtain ⟨Δ, hΔnd, hΔsub, hΔlt, _, hΔmax⟩ := hmax U.length ⟨J₀, hJ0nd, hJ0sub, hJ0lt, hleU⟩
  exact ⟨Δ, hΔnd, hΔsub, hΔlt, fun K hKnd hKsub hKlt =>
    hΔmax K hKnd hKsub hKlt (list_nodup_len_le_of_sub K U hKnd hKsub)⟩

/-- **Unconditional Exponential `TreeRes(⊕)` Lower Bound on `pebMaj3CNF h` (Itsykson–Sokolov):**
For every pyramid height `h ≥ 2`, every `TreeResXorProof (pebMaj3CNF h hh)` has at least
`2 ^ (h - 2)` leaves and size `≥ 2 ^ (h - 2)`. -/
theorem pebMaj3CNF_treeResXor_exp_lower_bound (h : Nat) (hh : 2 ≤ h)
    (π : TreeResXorProof (pebMaj3CNF h (by omega))) :
    2 ^ (h - 2) ≤ π.leaves ∧ 2 ^ (h - 2) ≤ π.size := by
  have hh1 : 1 ≤ h := by omega
  let N := tri h
  let State := List (Fin N) × (Fin N → Bool) × F2Vec (3 * N)
  let Good : State → List (LinLit (3 * N)) → Nat → Prop := fun σ A rem =>
    let I := σ.1
    let ρ := σ.2.1
    let xFix := σ.2.2
    let U := remBlocks I
    let AU := A.map (subsEq I xFix)
    I.Nodup ∧
    I.length + f2Dim (AU.map LinLit.vec) + rem ≤ h - 2 ∧
    hasDTBool (pebPyrCNF h hh1) (fun v => if v ∈ I then some (ρ v) else none)
      ((h - 2) - I.length) = false ∧
    (∀ v ∈ I, maj3 (fun j => xFix (maj3Var N v j)) = ρ v) ∧
    (∃ a : F2Vec (3 * N), ∀ e ∈ AU, e.eval a = true) ∧
    BlockSparse N U (AU.map LinLit.vec)
  -- Helper: every `subsEq I xFix e` is supported inside `blockCoords N (remBlocks I)`.
  have hsubs_supp : ∀ (I : List (Fin N)) (xFix : F2Vec (3 * N)) (A : List (LinLit (3 * N))),
      ∀ e ∈ A.map (subsEq I xFix), ∀ i : Fin (3 * N),
        i ∉ blockCoords N (remBlocks I) → e.vec i = false := by
    intro I xFix A e he i hi
    obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he
    dsimp only [subsEq, projVec]; simp [hi]
  have hleaf : ∀ σ A rem, Good σ A rem →
      (∃ a : F2Vec (3 * N), ∀ e ∈ A, e.eval a = true) ∧
      ∀ C ∈ pebMaj3CNF h hh1, ∃ a : F2Vec (3 * N),
        (∀ e ∈ A, e.eval a = true) ∧ C.eval a = true := by
    rintro ⟨I, ρ, xFix⟩ A rem ⟨hInd, hpot, hdt, hmajI, ⟨a₀, ha₀⟩, hsp⟩
    dsimp only at hInd hpot hdt hmajI ha₀ hsp
    let U := remBlocks I
    let AU := A.map (subsEq I xFix)
    have hUnd : U.Nodup := (List.nodup_finRange N).filter _
    obtain ⟨Bpiv, hRB, _, _, hblk, heqv⟩ :=
      affine_one_pivot_rref U AU hUnd ⟨a₀, ha₀⟩ (hsubs_supp I xFix A) hsp
    -- Helper: for any `(v, s)` not falsified by `ρOpt`, produce `a` satisfying `A` with `maj3_v = s`.
    let ρOpt : TreeCPDensityCore.PartialAssign N := fun v => if v ∈ I then some (ρ v) else none
    have hsatisfy_lit : ∀ (v : Fin N) (s : Bool), ρOpt v ≠ some (!s) →
        ∃ a : F2Vec (3 * N), (∀ e ∈ A, e.eval a = true) ∧
          maj3 (fun j => a (maj3Var N v j)) = s := by
      intro v s hnf
      by_cases hvI : v ∈ I
      · have hρeq : ρ v = s := by
          dsimp only [ρOpt] at hnf
          simp only [hvI, ↓reduceIte] at hnf
          cases hrv : ρ v <;> cases s <;> simp_all
        refine ⟨mergeAssign I xFix a₀, fun e he => ?_, ?_⟩
        · rw [← eval_subsEq_eq I xFix a₀ e]
          exact ha₀ _ (List.mem_map.mpr ⟨e, he, rfl⟩)
        · have hcongr : (fun j : Fin 3 => mergeAssign I xFix a₀ (maj3Var N v j)) =
              (fun j : Fin 3 => xFix (maj3Var N v j)) := by
            funext j
            have hm : maj3Var N v j ∈ blockCoords N I :=
              mem_blockCoords_iff_local.mpr (by
                have : (⟨(maj3Var N v j).val / 3, by omega⟩ : Fin N) = v := by
                  apply Fin.ext; dsimp only [maj3Var]; omega
                rwa [this])
            dsimp only [mergeAssign]; simp [hm]
          rw [hcongr, hmajI v hvI, hρeq]
      · let xFree : F2Vec (3 * N) := fun _ => s
        let y := rrefSolve Bpiv xFree
        refine ⟨mergeAssign I xFix y, fun e he => ?_, ?_⟩
        · rw [← eval_subsEq_eq I xFix y e]
          exact (heqv y).mp (rrefSolve_sat hRB xFree) _ (List.mem_map.mpr ⟨e, he, rfl⟩)
        · have hcongr : (fun j : Fin 3 => mergeAssign I xFix y (maj3Var N v j)) =
              (fun j : Fin 3 => y (maj3Var N v j)) := by
            funext j
            have hnm : maj3Var N v j ∉ blockCoords N I := fun hm => by
              have h1 := mem_blockCoords_iff_local.mp hm
              have : (⟨(maj3Var N v j).val / 3, by omega⟩ : Fin N) = v := by
                apply Fin.ext; dsimp only [maj3Var]; omega
              exact hvI (this ▸ h1)
            dsimp only [mergeAssign]; simp [hnm]
          rw [hcongr]
          exact maj3_from_one_pivot_rref hblk v s xFree (fun _ => rfl)
    refine ⟨⟨mergeAssign I xFix a₀, fun e he => by
        rw [← eval_subsEq_eq I xFix a₀ e]
        exact ha₀ _ (List.mem_map.mpr ⟨e, he, rfl⟩)⟩, ?_⟩
    intro C hC
    dsimp only [pebMaj3CNF] at hC
    rcases List.mem_append.mp hC with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h1
        have hmem_pyr : pebSinkClause h hh1 ∈ pebPyrCNF h hh1 := by
          dsimp only [pebPyrCNF]; exact List.mem_cons_self
        have hnf := not_clauseFalsified_of_hasDTBool_false hdt (pebSinkClause h hh1) hmem_pyr
        have hlit_nf : ρOpt (pyrIdx h 0 0 hh1 (Nat.le_refl 0)) ≠ some (!false) := by
          intro hbad
          apply hnf
          intro l hl
          dsimp only [pebSinkClause] at hl
          rcases List.mem_singleton.mp hl with rfl
          exact hbad
        obtain ⟨a, hAa, hmaj⟩ := hsatisfy_lit _ false hlit_nf
        exact ⟨a, hAa, maj3NegClause_eval_of_maj3_false _ a hmaj hp⟩
      · obtain ⟨c, _, hm⟩ := List.mem_flatMap.mp h2
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
        have hmem_pyr : pebSourceClause h hh1 c ∈ pebPyrCNF h hh1 := by
          dsimp only [pebPyrCNF]
          exact List.mem_cons_of_mem _ (List.mem_append_left _
            (List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩))
        have hnf := not_clauseFalsified_of_hasDTBool_false hdt (pebSourceClause h hh1 c) hmem_pyr
        have hlit_nf : ρOpt (pyrIdx h (h - 1) c.val (by omega) (by omega)) ≠ some (!true) := by
          intro hbad
          apply hnf
          intro l hl
          dsimp only [pebSourceClause] at hl
          rcases List.mem_singleton.mp hl with rfl
          exact hbad
        obtain ⟨a, hAa, hmaj⟩ := hsatisfy_lit _ true hlit_nf
        exact ⟨a, hAa, maj3PosClause_eval_of_maj3_true _ a hmaj hp⟩
    · obtain ⟨r, hr, h1⟩ := List.mem_flatMap.mp h3
      obtain ⟨c, hc, h2⟩ := List.mem_flatMap.mp h1
      dsimp only [maj3PropVertexClauses] at h2
      obtain ⟨p₁, hp1, h3'⟩ := List.mem_flatMap.mp h2
      obtain ⟨p₂, hp2, h4⟩ := List.mem_flatMap.mp h3'
      obtain ⟨p₃, hp3, rfl⟩ := List.mem_map.mp h4
      have hr' : r.val + 1 < h := by omega
      have hc' : c.val ≤ r.val := by omega
      have hmem_pyr : pebPropClause h r.val c.val hr' hc' ∈ pebPyrCNF h hh1 := by
        dsimp only [pebPyrCNF]
        refine List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, ?_⟩))
        dsimp only [pebPropRowClauses]
        exact List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩
      have hnf := not_clauseFalsified_of_hasDTBool_false hdt
        (pebPropClause h r.val c.val hr' hc') hmem_pyr
      have hex_lit : ∃ l ∈ pebPropClause h r.val c.val hr' hc', ρOpt l.var ≠ some (!l.sign) := by
        by_contra hall
        apply hnf
        intro l hl
        by_contra hne
        exact hall ⟨l, hl, hne⟩
      obtain ⟨l, hl, hlnf⟩ := hex_lit
      dsimp only [pebPropClause] at hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · obtain ⟨a, hAa, hmaj⟩ := hsatisfy_lit _ false hlnf
        refine ⟨a, hAa, ?_⟩
        dsimp only [maj3PropClause]
        rw [Clause.eval, List.any_append, List.any_append]
        have h1 := maj3NegClause_eval_of_maj3_false _ a hmaj hp1
        dsimp only [Clause.eval] at h1
        rw [h1]; rfl
      · obtain ⟨a, hAa, hmaj⟩ := hsatisfy_lit _ false hlnf
        refine ⟨a, hAa, ?_⟩
        dsimp only [maj3PropClause]
        rw [Clause.eval, List.any_append, List.any_append]
        have h1 := maj3NegClause_eval_of_maj3_false _ a hmaj hp2
        dsimp only [Clause.eval] at h1
        rw [h1]; simp
      · obtain ⟨a, hAa, hmaj⟩ := hsatisfy_lit _ true hlnf
        refine ⟨a, hAa, ?_⟩
        dsimp only [maj3PropClause]
        rw [Clause.eval, List.any_append, List.any_append]
        have h1 := maj3PosClause_eval_of_maj3_true _ a hmaj hp3
        dsimp only [Clause.eval] at h1
        rw [h1]; simp
  have hstep : ∀ σ A rem (l : LinLit (3 * N)), 1 ≤ rem → Good σ A rem →
      (∃ a : F2Vec (3 * N), (∀ e ∈ A, e.eval a = true) ∧ l.eval a = true) →
      (∃ a : F2Vec (3 * N), (∀ e ∈ A, e.eval a = true) ∧ l.eval a = false) →
      (∃ σ', Good σ' (l.neg :: A) rem) ∨
      (∃ σ', Good σ' (l :: A) rem) ∨
      ((∃ σF, Good σF (l.neg :: A) (rem - 1)) ∧ (∃ σT, Good σT (l :: A) (rem - 1))) := by
    rintro ⟨I, ρ, xFix⟩ A rem l hrem1 ⟨hInd, hpot, hdt, hmajI, ⟨a₀, ha₀⟩, hsp⟩ _ _
    dsimp only at hInd hpot hdt hmajI ha₀ hsp
    let U := remBlocks I
    let AU := A.map (subsEq I xFix)
    let vecs := AU.map LinLit.vec
    let lU := subsEq I xFix l
    have hpot_v : I.length + f2Dim vecs + rem ≤ h - 2 := hpot
    have hsp_v : BlockSparse N U vecs := hsp
    have hUnd : U.Nodup := (List.nodup_finRange N).filter _
    have hvecs_l : ((l :: A).map (subsEq I xFix)).map LinLit.vec = lU.vec :: vecs := rfl
    have hvecs_ln : ((l.neg :: A).map (subsEq I xFix)).map LinLit.vec = lU.vec :: vecs := by
      simp only [List.map_cons, subsEq_neg]
      rfl
    by_cases hdep : f2Dim (lU.vec :: vecs) = f2Dim vecs
    · -- Case 0: `lU.vec ∈ span(vecs)`: keep `σ` and `rem` unchanged (`0` points)!
      have hker_eq := f2Dim_cons_eq_imp_same_ker lU.vec vecs hdep
      have hsp' : BlockSparse N U (lU.vec :: vecs) := fun J hJnd hJsub => by
        have hle := f2SubDim_le_of_ker_imp (v₁ := lU.vec :: vecs) (v₂ := vecs) (blockCoords N J)
          (fun a ha => (hker_eq a).mpr ha)
        exact Nat.le_trans hle (hsp J hJnd hJsub)
      cases hval0 : lU.eval a₀ with
      | true =>
          refine Or.inr (Or.inl ⟨(I, ρ, xFix), hInd, ?_, hdt, hmajI, ?_, ?_⟩)
          · dsimp only; rw [hvecs_l, hdep]; exact hpot_v
          · refine ⟨a₀, fun e he => ?_⟩
            rcases List.mem_cons.mp he with rfl | he'
            · exact hval0
            · exact ha₀ e he'
          · dsimp only; rw [hvecs_l]; exact hsp'
      | false =>
          refine Or.inl ⟨(I, ρ, xFix), hInd, ?_, hdt, hmajI, ?_, ?_⟩
          · dsimp only; rw [hvecs_ln, hdep]; exact hpot_v
          · refine ⟨a₀, fun e he => ?_⟩
            rcases List.mem_cons.mp he with rfl | he'
            · rw [subsEq_neg, LinLit.eval_neg, hval0]; rfl
            · exact ha₀ e he'
          · dsimp only; rw [hvecs_ln]; exact hsp'
    · -- Case 1: `f2Dim (lU.vec :: vecs) = f2Dim vecs + 1`.
      have hdim_inc : f2Dim (lU.vec :: vecs) = f2Dim vecs + 1 := by
        have h1 := f2Dim_cons_le lU.vec vecs
        have h2 := f2Dim_cons_ge lU.vec vecs
        omega
      by_cases hsp_new : BlockSparse N U (lU.vec :: vecs)
      · -- Case 1a: `BlockSparse` still holds -> branch BOTH ways (`1` point)!
        have hex_z : ∃ z : F2Vec (3 * N),
            (∀ v ∈ vecs, f2Dot v z = false) ∧ f2Dot lU.vec z = true := by
          by_contra hno
          apply hdep
          refine f2Dim_eq_of_same_ker fun z => ⟨fun h u hu => h u (List.mem_cons_of_mem _ hu),
            fun h u hu => ?_⟩
          rcases List.mem_cons.mp hu with rfl | hu'
          · cases hv : f2Dot lU.vec z with
            | false => rfl
            | true => exact False.elim (hno ⟨z, h, hv⟩)
          · exact h u hu'
        obtain ⟨z, hz_vecs, hz_lU⟩ := hex_z
        have ha1_AU : ∀ e ∈ AU, e.eval (f2Add a₀ z) = true := fun e he => by
          dsimp only [LinLit.eval]
          rw [f2Dot_add_right, hz_vecs e.vec (List.mem_map.mpr ⟨e, he, rfl⟩), Bool.xor_false]
          exact ha₀ e he
        have ha1_lU : lU.eval (f2Add a₀ z) = !lU.eval a₀ := by
          dsimp only [LinLit.eval]
          rw [f2Dot_add_right, hz_lU]
          cases f2Dot lU.vec a₀ <;> cases lU.rhs <;> rfl
        have hsat_T : ∃ a : F2Vec (3 * N), ∀ e ∈ lU :: AU, e.eval a = true := by
          cases hv : lU.eval a₀ with
          | true =>
              exact ⟨a₀, fun e he => by
                rcases List.mem_cons.mp he with rfl | he'; exact hv; exact ha₀ e he'⟩
          | false =>
              exact ⟨f2Add a₀ z, fun e he => by
                rcases List.mem_cons.mp he with rfl | he'
                · rw [ha1_lU, hv]; rfl
                · exact ha1_AU e he'⟩
        have hsat_F : ∃ a : F2Vec (3 * N), ∀ e ∈ lU.neg :: AU, e.eval a = true := by
          cases hv : lU.eval a₀ with
          | false =>
              exact ⟨a₀, fun e he => by
                rcases List.mem_cons.mp he with rfl | he'
                · rw [LinLit.eval_neg, hv]; rfl
                · exact ha₀ e he'⟩
          | true =>
              exact ⟨f2Add a₀ z, fun e he => by
                rcases List.mem_cons.mp he with rfl | he'
                · rw [LinLit.eval_neg, ha1_lU, hv]; rfl
                · exact ha1_AU e he'⟩
        refine Or.inr (Or.inr ⟨⟨(I, ρ, xFix), hInd, ?_, hdt, hmajI, ?_, ?_⟩,
          ⟨(I, ρ, xFix), hInd, ?_, hdt, hmajI, ?_, ?_⟩⟩)
        · dsimp only; rw [hvecs_ln, hdim_inc]; omega
        · dsimp only; rwa [List.map_cons, subsEq_neg]
        · dsimp only; rw [hvecs_ln]; exact hsp_new
        · dsimp only; rw [hvecs_l, hdim_inc]; omega
        · exact hsat_T
        · exact hsp_new
      · -- Case 1b: `BlockSparse N U (lU.vec :: vecs)` fails -> close maximal violating `Δ` (`0` points)!
        have hex_viol : ∃ J : List (Fin N),
            J.Nodup ∧ (∀ v ∈ J, v ∈ U) ∧
            J.length < f2SubDim (lU.vec :: vecs) (blockCoords N J) := by
          by_contra hno
          apply hsp_new
          intro J hJnd hJsub
          by_contra hgt
          exact hno ⟨J, hJnd, hJsub, by omega⟩
        obtain ⟨Δ, hΔnd, hΔsub, hΔlt, hΔmax⟩ := exists_max_len_violating U (lU.vec :: vecs) hex_viol
        have hΔ_eq1 : f2SubDim (lU.vec :: vecs) (blockCoords N Δ) = Δ.length + 1 := by
          have h1 := f2SubDim_cons_le lU.vec vecs (blockCoords N Δ)
          have h2 := hsp_v Δ hΔnd hΔsub
          omega
        have hΔ_eq0 : f2SubDim vecs (blockCoords N Δ) = Δ.length := by
          have h1 := f2SubDim_cons_le lU.vec vecs (blockCoords N Δ)
          have h2 := hsp_v Δ hΔnd hΔsub
          omega
        have hΔ_le_dim : Δ.length ≤ f2Dim vecs := by
          have h := f2_rank_nullity vecs (blockCoords N Δ)
          dsimp only [] at h
          omega
        -- Step 1: Extend the pebbling adversary `ρ` across `Δ` via `advBatch`.
        let ρOpt : TreeCPDensityCore.PartialAssign N := fun v => if v ∈ I then some (ρ v) else none
        let ρOpt' := advBatch (pebPyrCNF h hh1) ρOpt ((h - 2) - I.length) Δ
        let ρ' : Fin N → Bool := fun v => (ρOpt' v).getD (ρ v)
        have hdisj_IΔ : ∀ v ∈ Δ, v ∉ I := fun v hv => mem_remBlocks_iff.mp (hΔsub v hv)
        have hI'_nd : (I ++ Δ).Nodup :=
          List.nodup_append.mpr ⟨hInd, hΔnd, fun u hu v hv huv => hdisj_IΔ v hv (huv ▸ hu)⟩
        have hρOpt'_eq : (fun v => if v ∈ I ++ Δ then some (ρ' v) else none) = ρOpt' := by
          funext v
          by_cases hvΔ : v ∈ Δ
          · have hvIn : v ∈ I ++ Δ := List.mem_append_right I hvΔ
            obtain ⟨b, hb⟩ := advBatch_defined_mem (pebPyrCNF h hh1) Δ ρOpt ((h - 2) - I.length) v hvΔ
            dsimp only [ρOpt'] at hb ⊢
            simp only [hvIn, ↓reduceIte, ρ', ρOpt', hb, Option.getD_some]
          · have hout := advBatch_outside (pebPyrCNF h hh1) Δ ρOpt ((h - 2) - I.length) v hvΔ
            by_cases hvI : v ∈ I
            · have hvIn : v ∈ I ++ Δ := List.mem_append_left Δ hvI
              dsimp only [ρ', ρOpt']
              rw [hout]
              simp only [hvIn, ↓reduceIte, ρOpt, hvI, Option.getD_some]
            · have hvNot : v ∉ I ++ Δ := fun hm => by
                rcases List.mem_append.mp hm with h1 | h2
                · exact hvI h1
                · exact hvΔ h2
              dsimp only [ρOpt']
              rw [hout]
              simp only [hvNot, ↓reduceIte, ρOpt, hvI]
        have hdt' : hasDTBool (pebPyrCNF h hh1)
            (fun v => if v ∈ I ++ Δ then some (ρ' v) else none) ((h - 2) - (I ++ Δ).length) = false := by
          rw [hρOpt'_eq]
          have hsub : (h - 2) - (I ++ Δ).length = ((h - 2) - I.length) - Δ.length := by
            rw [List.length_append]; omega
          rw [hsub]
          exact advBatch_spec (pebPyrCNF h hh1) Δ ρOpt ((h - 2) - I.length) (by omega) hdt
        -- Step 2: Solve `AU |_Δ` with 1 pivot per block in `Δ`, then lift to a FULL solution `a*` of `AU`!
        let outΔ := (List.finRange (3 * N)).filter fun i => decide (i ∉ blockCoords N Δ)
        have hfullΔ : ∀ i : Fin (3 * N), i ∈ outΔ ++ blockCoords N Δ := fun i => by
          by_cases hc : i ∈ blockCoords N Δ
          · exact List.mem_append_right _ hc
          · exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hc⟩)
        have hrref := rrefBuild_spec outΔ (blockCoords N Δ) hfullΔ AU
        cases hbΔ : rrefBuild (outΔ ++ blockCoords N Δ) AU with
        | none =>
            rw [hbΔ] at hrref
            exact False.elim (hrref a₀ ha₀)
        | some BΔ =>
            rw [hbΔ] at hrref
            obtain ⟨hRBΔ, heqvBΔ, houtBΔ⟩ := hrref
            let BΔin := BΔ.filter fun pr => decide (pr.1 ∉ outΔ)
            let eqsΔ := BΔin.map Prod.snd
            have heqsΔ_sat : ∃ a : F2Vec (3 * N), ∀ e ∈ eqsΔ, e.eval a = true :=
              ⟨a₀, fun e he => by
                obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp he
                exact (heqvBΔ a₀).mpr ha₀ pr (List.mem_filter.mp hpr).1⟩
            have heqsΔ_supp : ∀ e ∈ eqsΔ, ∀ i : Fin (3 * N),
                i ∉ blockCoords N Δ → e.vec i = false := fun e he i hi => by
              obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp he
              obtain ⟨hprB, hprNot⟩ := List.mem_filter.mp hpr
              exact houtBΔ pr hprB (of_decide_eq_true hprNot) i
                (List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi⟩)
            have heqsΔ_sp : BlockSparse N Δ (eqsΔ.map LinLit.vec) := fun J hJnd hJsub => by
              have hker_imp : ∀ z : F2Vec (3 * N),
                  (∀ v ∈ vecs, f2Dot v z = false) →
                  ∀ v ∈ eqsΔ.map LinLit.vec, f2Dot v z = false := by
                intro z hz v hv
                obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
                obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp he
                have ha_z : ∀ eq ∈ AU, eq.eval (f2Add z a₀) = true := fun eq heq => by
                  dsimp only [LinLit.eval]
                  rw [f2Dot_add_right, hz eq.vec (List.mem_map.mpr ⟨eq, heq, rfl⟩),
                    Bool.false_xor, eq_of_beq (ha₀ eq heq)]
                  exact beq_self_eq_true _
                have h1 := eq_of_beq ((heqvBΔ (f2Add z a₀)).mpr ha_z pr (List.mem_filter.mp hpr).1)
                have h2 := eq_of_beq ((heqvBΔ a₀).mpr ha₀ pr (List.mem_filter.mp hpr).1)
                rw [f2Dot_add_right, h2] at h1
                cases hdz : f2Dot pr.2.vec z <;> cases pr.2.rhs <;> simp [hdz] at h1 ⊢
              exact Nat.le_trans (f2SubDim_le_of_ker_imp (blockCoords N J) hker_imp)
                (hsp J hJnd fun v hv => hΔsub v (hJsub v hv))
            obtain ⟨BpivΔ, hRBpivΔ, _, _, hblkΔ, heqvΔ⟩ :=
              affine_one_pivot_rref Δ eqsΔ hΔnd heqsΔ_sat heqsΔ_supp heqsΔ_sp
            let xTarget : F2Vec (3 * N) := fun i => ρ' ⟨i.val / 3, by omega⟩
            let xFixΔ := rrefSolve BpivΔ xTarget
            have hxFixΔ_sat : ∀ pr ∈ BΔin, pr.2.eval xFixΔ = true := fun pr hpr =>
              (heqvΔ xFixΔ).mp (rrefSolve_sat hRBpivΔ xTarget) pr.2 (List.mem_map.mpr ⟨pr, hpr, rfl⟩)
            let aStar := rrefSolve BΔ xFixΔ
            have haStar_AU : ∀ e ∈ AU, e.eval aStar = true :=
              (heqvBΔ aStar).mp (rrefSolve_sat hRBΔ xFixΔ)
            -- `aStar` agrees with `xFixΔ` on EVERY coordinate of `blockCoords N Δ`!
            have haStar_eq_Δ : ∀ i ∈ blockCoords N Δ, aStar i = xFixΔ i := by
              intro i hi
              dsimp only [aStar, rrefSolve]
              cases hf : BΔ.find? (fun pr => pr.1 == i) with
              | none => rfl
              | some pe =>
                  rcases pe with ⟨p, e⟩
                  dsimp only
                  have hpm := List.mem_of_find?_eq_some hf
                  have hpi : p = i := by have h := List.find?_some hf; exact eq_of_beq h
                  subst hpi
                  have hpnot : p ∉ outΔ := fun hm =>
                    of_decide_eq_true (List.mem_filter.mp hm).2 hi
                  have hpin : (p, e) ∈ BΔin := List.mem_filter.mpr ⟨hpm, decide_eq_true hpnot⟩
                  have hev := eq_of_beq (hxFixΔ_sat (p, e) hpin)
                  dsimp only at hev
                  rw [f2Dot_split_coord e.vec xFixΔ p, hRBΔ.2.1 (p, e) hpm, Bool.true_and] at hev
                  rw [← hev, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
            let xFix' := mergeAssign I xFix aStar
            have hmajI' : ∀ v ∈ I ++ Δ, maj3 (fun j => xFix' (maj3Var N v j)) = ρ' v := by
              intro v hv
              rcases List.mem_append.mp hv with hvI | hvΔ
              · have hvNotΔ : v ∉ Δ := fun hm => hdisj_IΔ v hm hvI
                have hρ'_eq : ρ' v = ρ v := by
                  dsimp only [ρ', ρOpt']
                  rw [advBatch_outside (pebPyrCNF h hh1) Δ ρOpt ((h - 2) - I.length) v hvNotΔ]
                  simp [ρOpt, hvI]
                have hcongr : (fun j : Fin 3 => xFix' (maj3Var N v j)) =
                    (fun j : Fin 3 => xFix (maj3Var N v j)) := funext fun j => by
                  have hm : maj3Var N v j ∈ blockCoords N I :=
                    mem_blockCoords_iff_local.mpr (by
                      have : (⟨(maj3Var N v j).val / 3, by omega⟩ : Fin N) = v := by
                        apply Fin.ext; dsimp only [maj3Var]; omega
                      rwa [this])
                  dsimp only [xFix', mergeAssign]; simp [hm]
                rw [hcongr, hmajI v hvI, hρ'_eq]
              · have hvNotI : v ∉ I := hdisj_IΔ v hvΔ
                have hcongr : (fun j : Fin 3 => xFix' (maj3Var N v j)) =
                    (fun j : Fin 3 => xFixΔ (maj3Var N v j)) := funext fun j => by
                  have hnotI : maj3Var N v j ∉ blockCoords N I := fun hm => by
                    have h1 := mem_blockCoords_iff_local.mp hm
                    have : (⟨(maj3Var N v j).val / 3, by omega⟩ : Fin N) = v := by
                      apply Fin.ext; dsimp only [maj3Var]; omega
                    exact hvNotI (this ▸ h1)
                  have hinΔ : maj3Var N v j ∈ blockCoords N Δ :=
                    mem_blockCoords_iff_local.mpr (by
                      have : (⟨(maj3Var N v j).val / 3, by omega⟩ : Fin N) = v := by
                        apply Fin.ext; dsimp only [maj3Var]; omega
                      rwa [this])
                  dsimp only [xFix', mergeAssign]; simp only [hnotI, ↓reduceIte]
                  exact haStar_eq_Δ _ hinΔ
                rw [hcongr]
                refine maj3_from_one_pivot_rref hblkΔ v (ρ' v) xTarget fun j => ?_
                dsimp only [xTarget]
                have : (⟨(maj3Var N v j).val / 3, by omega⟩ : Fin N) = v := by
                  apply Fin.ext; dsimp only [maj3Var]; omega
                rw [this]
            -- Key merge identity: `mergeAssign (I ++ Δ) xFix' aStar = mergeAssign I xFix aStar`!
            have hmerge_eq : mergeAssign (I ++ Δ) xFix' aStar = mergeAssign I xFix aStar := by
              funext i
              dsimp only [mergeAssign, xFix']
              by_cases hI : i ∈ blockCoords N I
              · have hIΔ : i ∈ blockCoords N (I ++ Δ) :=
                  mem_blockCoords_iff_local.mpr (List.mem_append_left Δ (mem_blockCoords_iff_local.mp hI))
                simp [hI, hIΔ]
              · by_cases hIΔ : i ∈ blockCoords N (I ++ Δ) <;> simp [hI, hIΔ]
            -- Projection identity: linear part of `subsEq (I ++ Δ) xFix' e` = `projVec outΔ (subsEq I xFix e).vec`!
            have hproj_eq : ∀ e : LinLit (3 * N),
                (subsEq (I ++ Δ) xFix' e).vec = projVec outΔ (subsEq I xFix e).vec := fun e => by
              funext i
              dsimp only [subsEq, projVec, outΔ]
              by_cases hI : (⟨i.val / 3, by omega⟩ : Fin N) ∈ I
              · have h1 : i ∉ blockCoords N (remBlocks (I ++ Δ)) := fun hm =>
                  (mem_remBlocks_iff.mp (mem_blockCoords_iff_local.mp hm)) (List.mem_append_left Δ hI)
                have h2 : i ∉ blockCoords N (remBlocks I) := fun hm =>
                  (mem_remBlocks_iff.mp (mem_blockCoords_iff_local.mp hm)) hI
                by_cases h3 : i ∈ (List.finRange (3 * N)).filter fun j => decide (j ∉ blockCoords N Δ)
                · simp only [h1, h2, h3, ↓reduceIte]
                · simp only [h1, h3, ↓reduceIte]
              · by_cases hΔ : (⟨i.val / 3, by omega⟩ : Fin N) ∈ Δ
                · have h1 : i ∉ blockCoords N (remBlocks (I ++ Δ)) := fun hm =>
                    (mem_remBlocks_iff.mp (mem_blockCoords_iff_local.mp hm)) (List.mem_append_right I hΔ)
                  have h3 : i ∉ (List.finRange (3 * N)).filter fun j => decide (j ∉ blockCoords N Δ) :=
                    fun hm => of_decide_eq_true (List.mem_filter.mp hm).2 (mem_blockCoords_iff_local.mpr hΔ)
                  simp only [h1, h3, ↓reduceIte]
                · have h1 : i ∈ blockCoords N (remBlocks (I ++ Δ)) :=
                    mem_blockCoords_iff_local.mpr (mem_remBlocks_iff.mpr fun hm => by
                      rcases List.mem_append.mp hm with h1' | h2'
                      · exact hI h1'
                      · exact hΔ h2')
                  have h2 : i ∈ blockCoords N (remBlocks I) :=
                    mem_blockCoords_iff_local.mpr (mem_remBlocks_iff.mpr hI)
                  have h3 : i ∈ (List.finRange (3 * N)).filter fun j => decide (j ∉ blockCoords N Δ) :=
                    List.mem_filter.mpr ⟨List.mem_finRange i,
                      decide_eq_true fun hm => hΔ (mem_blockCoords_iff_local.mp hm)⟩
                  simp only [h1, h2, h3, ↓reduceIte]
            have hvecs'_eq : ∀ l' : LinLit (3 * N), l'.vec = l.vec →
                ((l' :: A).map (subsEq (I ++ Δ) xFix')).map LinLit.vec =
                  (lU.vec :: vecs).map (projVec outΔ) := fun l' hl'v => by
              rw [List.map_cons, List.map_cons, List.map_cons]
              congr 1
              · rw [hproj_eq l']; dsimp only [lU, subsEq]; rw [hl'v]
              · rw [List.map_map, List.map_map, List.map_map]
                congr 1; funext e; exact hproj_eq e
            have hdim' : f2Dim ((lU.vec :: vecs).map (projVec outΔ)) + (Δ.length + 1) =
                f2Dim vecs + 1 := by
              have hrn := f2_rank_nullity (lU.vec :: vecs) (blockCoords N Δ)
              dsimp only [] at hrn
              dsimp only [outΔ]
              rw [hΔ_eq1, hdim_inc] at hrn
              exact hrn
            have hsp' : BlockSparse N (remBlocks (I ++ Δ)) ((lU.vec :: vecs).map (projVec outΔ)) := by
              intro K hKnd hKsub
              by_cases hKnil : K = []
              · subst hKnil
                change f2SubDim ((lU.vec :: vecs).map (projVec outΔ)) [] ≤ 0
                rw [f2SubDim_nil]
              · have hK_notI : ∀ v ∈ K, v ∉ I := fun v hv hm =>
                  (mem_remBlocks_iff.mp (hKsub v hv)) (List.mem_append_left Δ hm)
                have hK_notΔ : ∀ v ∈ K, v ∉ Δ := fun v hv hm =>
                  (mem_remBlocks_iff.mp (hKsub v hv)) (List.mem_append_right I hm)
                have hdisj_c : ∀ i ∈ blockCoords N K, i ∉ blockCoords N Δ := fun i hi hm =>
                  hK_notΔ _ (mem_blockCoords_iff_local.mp hi) (mem_blockCoords_iff_local.mp hm)
                have hpr := f2SubDim_proj_eq (lU.vec :: vecs) (blockCoords N Δ) (blockCoords N K) hdisj_c
                dsimp only [] at hpr
                rw [show blockCoords N Δ ++ blockCoords N K = blockCoords N (Δ ++ K) from
                  List.flatMap_append.symm] at hpr
                have hΔK_nd : (Δ ++ K).Nodup :=
                  List.nodup_append.mpr ⟨hΔnd, hKnd, fun u hu v hv huv => hK_notΔ v hv (huv ▸ hu)⟩
                have hΔK_sub : ∀ v ∈ Δ ++ K, v ∈ U := fun v hv => by
                  rcases List.mem_append.mp hv with h1 | h2
                  · exact hΔsub v h1
                  · exact mem_remBlocks_iff.mpr (hK_notI v h2)
                have hKpos : 1 ≤ K.length := List.length_pos_of_ne_nil hKnil
                have hnot_viol : f2SubDim (lU.vec :: vecs) (blockCoords N (Δ ++ K)) ≤ (Δ ++ K).length := by
                  by_contra hgt
                  have hle := hΔmax (Δ ++ K) hΔK_nd hΔK_sub (by omega)
                  rw [List.length_append] at hle; omega
                rw [hΔ_eq1] at hpr
                rw [List.length_append] at hnot_viol
                dsimp only [outΔ]
                omega
            cases hlStar : lU.eval aStar with
            | true =>
                refine Or.inr (Or.inl ⟨(I ++ Δ, ρ', xFix'), hI'_nd, ?_, hdt', hmajI', ?_, ?_⟩)
                · dsimp only
                  rw [hvecs'_eq l rfl, List.length_append]; omega
                · refine ⟨aStar, fun e he => ?_⟩
                  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
                  rw [eval_subsEq_eq, hmerge_eq, ← eval_subsEq_eq]
                  rcases List.mem_cons.mp he₀ with rfl | he₀'
                  · exact hlStar
                  · exact haStar_AU _ (List.mem_map.mpr ⟨e₀, he₀', rfl⟩)
                · dsimp only; rw [hvecs'_eq l rfl]; exact hsp'
            | false =>
                refine Or.inl ⟨(I ++ Δ, ρ', xFix'), hI'_nd, ?_, hdt', hmajI', ?_, ?_⟩
                · dsimp only
                  rw [hvecs'_eq l.neg rfl, List.length_append]; omega
                · refine ⟨aStar, fun e he => ?_⟩
                  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
                  rw [eval_subsEq_eq, hmerge_eq, ← eval_subsEq_eq]
                  rcases List.mem_cons.mp he₀ with rfl | he₀'
                  · rw [subsEq_neg, LinLit.eval_neg, hlStar]; rfl
                  · exact haStar_AU _ (List.mem_map.mpr ⟨e₀, he₀', rfl⟩)
                · dsimp only; rw [hvecs'_eq l.neg rfl]; exact hsp'
  -- Initial state `([], fun _ => false, f2Zero _)` with `A = []`, `rem = h - 2`.
  have hinit : Good ([], fun _ => false, f2Zero (3 * N)) [] (h - 2) := by
    refine ⟨List.nodup_nil, ?_, ?_, (fun _ h => by cases h), ⟨f2Zero _, (fun _ h => by cases h)⟩, ?_⟩
    · simp [f2Dim, homRREF, rrefBuild]
    · have h0 : (fun (v : Fin N) => if v ∈ ([] : List (Fin N)) then some false else none) =
          (fun _ => none) := funext fun _ => rfl
      simpa [h0] using pebPyrCNF_no_short_dt h hh
    · intro J _ _
      simp only [List.map_nil]
      have h0 : f2SubDim ([] : List (F2Vec (3 * N))) (blockCoords N J) = 0 := by
        have h := f2_rank_nullity ([] : List (F2Vec (3 * N))) (blockCoords N J)
        dsimp only [] at h
        have hd0 : f2Dim ([] : List (F2Vec (3 * N))) = 0 := rfl
        omega
      omega
  have hlb := prover_delayer_treeResXor_lb Good hleaf hstep π.tree
    ([], fun _ => false, f2Zero (3 * N)) [] (h - 2) hinit (fun _ _ => rfl)
  exact ⟨hlb, Nat.le_trans hlb π.tree.leaves_le_size⟩

/-! ## Section 4: Unconditional Separations & Master Tree-vs-DAG Phase-Transition Atlas -/

private theorem exists_exp_gt_poly_local (C d : Nat) :
    ∃ h : Nat, 2 ≤ h ∧ C * (h + 1) ^ d < 2 ^ (h - 2) := by
  have hC : C < 2 ^ C := by
    induction C with
    | zero => decide
    | succ c ih =>
        rw [Nat.pow_succ, Nat.mul_two]
        have : 1 ≤ 2 ^ c := Nat.pow_pos (by decide); omega
  let t := C + 2 * d + 6
  let k := 2 ^ t
  refine ⟨k + 2, Nat.le_add_left 2 k, ?_⟩
  have hquad : ∀ s : Nat, 5 ≤ s → s * s < 2 ^ s := by
    intro s hs
    induction s with
    | zero => omega
    | succ s ih =>
        by_cases hs5 : s < 5
        · have heq : s = 4 := by omega
          subst heq; decide
        · have ih' := ih (by omega)
          rw [Nat.pow_succ, Nat.mul_two]
          have hlin : 2 * s + 1 ≤ s * s := by
            have h3 : 3 * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
            omega
          have hsq : (s + 1) * (s + 1) = s * s + (2 * s + 1) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          omega
  have hbase : k + 2 + 1 ≤ 2 ^ (t + 1) := by
    have h1 : 4 ≤ 2 ^ t := by
      have : 2 ^ 2 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by dsimp only [t]; omega)
      omega
    have h2 : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [Nat.pow_succ, Nat.mul_two]
    dsimp only [k]; omega
  have hC_le : C ≤ 2 ^ C := Nat.le_of_lt hC
  have hmul_le : C * (k + 2 + 1) ^ d ≤ 2 ^ (C + (t + 1) * d) := by
    calc C * (k + 2 + 1) ^ d
        ≤ 2 ^ C * (2 ^ (t + 1)) ^ d := Nat.mul_le_mul hC_le (Nat.pow_le_pow_left hbase d)
      _ = 2 ^ C * 2 ^ ((t + 1) * d) := by rw [← Nat.pow_mul]
      _ = 2 ^ (C + (t + 1) * d) := (Nat.pow_add 2 C ((t + 1) * d)).symm
  have hlt_exp : C + (t + 1) * d < k := by
    have hsqt := hquad t (by dsimp only [t]; omega)
    have h2d : 2 * d + 1 ≤ t := by dsimp only [t]; omega
    have h1 : (t + 1) * d ≤ (2 * t) * d := Nat.mul_le_mul_right d (by dsimp only [t]; omega)
    have h2 : (2 * t) * d = t * (2 * d) := by ac_rfl
    have h3 : C + t * (2 * d) ≤ t + t * (2 * d) := Nat.add_le_add_right (by dsimp only [t]; omega) _
    have h4 : t + t * (2 * d) = t * (2 * d + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    have h5 : t * (2 * d + 1) ≤ t * t := Nat.mul_le_mul_left t h2d
    dsimp only [k]; omega
  have hsub2 : k + 2 - 2 = k := by omega
  rw [hsub2]
  exact Nat.lt_of_le_of_lt hmul_le (Nat.pow_lt_pow_right (by decide) hlt_exp)

/-- **`TreeRes(⊕)` Cannot `p`-Simulate `DAGRes` (`treeResXor_cannot_p_simulate_dagRes`):**
On `pebMaj3CNF h`, `DAGRes` has `O(h²)` refutations while `TreeRes(⊕)` requires `≥ 2 ^ (h - 2)`. -/
theorem treeResXor_cannot_p_simulate_dagRes :
    ¬ PSimulates treeResXorSystem dagResSystem := by
  rintro ⟨c, k, hsim⟩
  obtain ⟨h, hh2, hgt⟩ :=
    exists_exp_gt_poly_local (c * 1000 ^ k) (2 * k)
  have hh1 : 1 ≤ h := by omega
  obtain ⟨δ, hδ⟩ := pebMaj3CNF_dagRes_poly h hh1
  obtain ⟨τ, hτ⟩ := hsim δ
  have hlb := (pebMaj3CNF_treeResXor_exp_lower_bound h hh2 τ).2
  have hcnf := cnfSize_pebMaj3CNF_le h hh1
  have htri : tri h ≤ h ^ 2 := by
    clear * -
    induction h with
    | zero => exact Nat.le_refl 0
    | succ m ih =>
        rw [tri_succ, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        rw [Nat.pow_two] at ih
        omega
  have hbase : δ.size + cnfSize (pebMaj3CNF h hh1) + 3 * tri h + 2 ≤ 1000 * h ^ 2 := by
    have h1 : 1 ≤ h ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_pos (by omega) (by omega)
    omega
  have hpow : (δ.size + cnfSize (pebMaj3CNF h hh1) + 3 * tri h + 2) ^ k ≤
      (1000 * h ^ 2) ^ k := Nat.pow_le_pow_left hbase k
  have hpow_split : (1000 * h ^ 2) ^ k = 1000 ^ k * h ^ (2 * k) := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  have hupper : τ.size ≤ (c * 1000 ^ k) * h ^ (2 * k) := by
    have h1 : τ.size ≤ c * (δ.size + cnfSize (pebMaj3CNF h hh1) + 3 * tri h + 2) ^ k := hτ
    have h2 : c * (δ.size + cnfSize (pebMaj3CNF h hh1) + 3 * tri h + 2) ^ k ≤
        c * (1000 * h ^ 2) ^ k := Nat.mul_le_mul_left c hpow
    rw [hpow_split, ← Nat.mul_assoc] at h2
    exact Nat.le_trans h1 h2
  have hmono : h ^ (2 * k) ≤ (h + 1) ^ (2 * k) := Nat.pow_le_pow_left (by omega) (2 * k)
  have hupper2 : τ.size ≤ (c * 1000 ^ k) * (h + 1) ^ (2 * k) :=
    Nat.le_trans hupper (Nat.mul_le_mul_left _ hmono)
  omega

/-- **`TreeRes(⊕)` Cannot `p`-Simulate `DAG-Res(⊕)` (`treeResXor_cannot_p_simulate_dagResXor`):**
Immediate from `pebMaj3CNF_dagResXor_poly` and `pebMaj3CNF_treeResXor_exp_lower_bound`. -/
theorem treeResXor_cannot_p_simulate_dagResXor :
    ¬ PSimulates treeResXorSystem dagResXorSystem := by
  rintro ⟨c, k, hsim⟩
  apply treeResXor_cannot_p_simulate_dagRes
  refine ⟨c, k, fun {n cnf} δ => ?_⟩
  obtain ⟨π, hπ⟩ := dagRes_to_dagResXor δ
  obtain ⟨τ, hτ⟩ := hsim π
  refine ⟨τ, ?_⟩
  show τ.size ≤ c * (δ.size + cnfSize cnf + n + 2) ^ k
  rw [← hπ]; exact hτ

/-- **Unconditional Exponential Separation `TreeRes(⊕) ⊊_p DAG-Res(⊕)`
(`treeResXor_strictly_p_dominated_by_dagResXor`, Itsykson–Sokolov APAL 2020):**
`DAG-Res(⊕)` `p`-simulates `TreeRes(⊕)`, while `TreeRes(⊕)` cannot `p`-simulate `DAG-Res(⊕)`
(and in fact cannot even `p`-simulate ordinary `DAGRes`), witnessed explicitly by `pebMaj3CNF h`. -/
theorem treeResXor_strictly_p_dominated_by_dagResXor :
    PSimulates dagResXorSystem treeResXorSystem ∧
    ¬ PSimulates treeResXorSystem dagResXorSystem ∧
    ¬ PSimulates treeResXorSystem dagResSystem ∧
    (∀ (h : Nat) (hh : 2 ≤ h),
      (∃ δ : DAGResXorProof (pebMaj3CNF h (by omega)), δ.size ≤ 234 * tri h + 20) ∧
      (∀ τ : TreeResXorProof (pebMaj3CNF h (by omega)),
        2 ^ (h - 2) ≤ τ.leaves ∧ 2 ^ (h - 2) ≤ τ.size)) :=
  ⟨dagResXor_p_simulates_treeResXor,
   treeResXor_cannot_p_simulate_dagResXor,
   treeResXor_cannot_p_simulate_dagRes,
   fun h hh => ⟨pebMaj3CNF_dagResXor_poly h (by omega),
     pebMaj3CNF_treeResXor_exp_lower_bound h hh⟩⟩

/-- **CNF-Level Polynomial Equivalence `TreeFrege ≡_p DAGFrege` (`treeFrege_p_equiv_dagFrege_cnf`):**
Lifts Krajíček's Theorem 4.4.8 (`FregeTreeAndLogDepth.treeFrege_p_equiv_dagFrege`) directly into
`PSimulates` over `CNFProofSystem`. -/
theorem treeFrege_p_equiv_dagFrege_cnf :
    PSimulates dagFregeCNFSystem treeFregeCNFSystem ∧
    PSimulates treeFregeCNFSystem dagFregeCNFSystem := by
  obtain ⟨hT2D, hD2T⟩ := frege_tree_dag_logdepth_grand_synthesis.1
  constructor
  · refine ⟨1, 1, fun {n cnf} π => ?_⟩
    obtain ⟨π', hsz, _⟩ := hT2D π
    refine ⟨π', ?_⟩
    show π'.dagSize ≤ 1 * (π.treeSize + cnfSize cnf + n + 2) ^ 1
    rw [Nat.pow_one, Nat.one_mul]; omega
  · refine ⟨3500, 3, fun {n cnf} π => ?_⟩
    obtain ⟨π', hsz, _⟩ := hD2T π
    refine ⟨π', ?_⟩
    show π'.treeSize ≤ 3500 * (π.dagSize + cnfSize cnf + n + 2) ^ 3
    exact Nat.le_trans hsz (Nat.mul_le_mul_left 3500 (Nat.pow_le_pow_left (by omega) 3))

/-- **Master Tree-vs-DAG Proof Complexity Phase-Transition Atlas
(`master_tree_vs_dag_phase_transition_atlas`):**
Unifies all five canonical tree-vs-DAG regimes across propositional proof complexity in one
machine-checked synthesis theorem:
1. **Resolution Refinement Chain (`TreeRes ⊊_p RegularRes ⊊_p DAGRes`):**
   Complete `RegularVsDAGResolution.complete_resolution_refinement_hierarchy`.
2. **Cutting Planes Tree-vs-DAG Separation (`TreeCP ⊊_p DAG-CP`):**
   `DAG-CP` `p`-simulates `TreeCP`, whereas `TreeCP` cannot `p`-simulate `DAG-CP`
   (`TreeCPVsDAGCP.treeCP_strictly_p_dominated_by_dagCP`).
3. **Tree-like Cutting Planes vs DAG Resolution Incomparability (`TreeCP ⋈_p DAGRes`):**
   `TreeCP` polynomially refutes `phpCNF n` where `DAGRes` requires exponential size, while
   `DAGRes` polynomially refutes `pebIndCNF h m` where `TreeCP` requires exponential size
   (`TreeCPVsDAGCP.treeCP_incomparable_dagRes`).
4. **Parity Resolution Tree-vs-DAG Separation (`TreeRes(⊕) ⊊_p DAG-Res(⊕)`):**
   `DAG-Res(⊕)` `p`-simulates `TreeRes(⊕)`, whereas `TreeRes(⊕)` cannot `p`-simulate `DAG-Res(⊕)`
   or even `DAGRes` on `pebMaj3CNF h` (`treeResXor_strictly_p_dominated_by_dagResXor`).
5. **Frege Collapse (`TreeFrege ≡_p DAGFrege`):**
   Above the threshold of full Boolean formulas, tree-like and DAG-like Frege polynomially
   simulate each other (`treeFrege_p_equiv_dagFrege_cnf` and
   `FregeTreeAndLogDepth.frege_tree_dag_logdepth_grand_synthesis`). -/
theorem master_tree_vs_dag_phase_transition_atlas :
    -- (1) Resolution hierarchy: TreeRes ⊊_p RegularRes ⊊_p DAGRes
    ((∀ {n : Nat} {cnf : CNF n} (t : TreeResProof cnf),
        ∃ π : RegularResProof cnf, π.size ≤ 2 * t.tree.size) ∧
      (∀ c k : Nat, ∃ n : Nat, 2 ≤ n ∧
        (gtCNF n).Unsatisfiable ∧
        OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (gtFormula n)) = true ∧
        (∃ π : RegularResProof (gtCNF n), π.size ≤ 3 * n ^ 3 + n) ∧
        (∀ t : TreeResProof (gtCNF n), c * (3 * n ^ 3 + n + 1) ^ k < t.tree.size))) ∧
    ((∀ {n : Nat} {cnf : CNF n} (π : RegularResProof cnf),
        ∃ δ : DAGResProof cnf, δ.size = π.size) ∧
      (∀ c d : Nat, ∃ k : Nat, 1 ≤ k ∧
        (ajpuGtCNF k).Unsatisfiable ∧
        OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (ajpuGtFormula k)) = true ∧
        (∃ δ : DAGResProof (ajpuGtCNF k), δ.size ≤ 300000 * k ^ 3) ∧
        (∀ π : RegularResProof (ajpuGtCNF k), c * (300000 * k ^ 3 + 1) ^ d < π.size))) ∧
    -- (2) Cutting Planes: TreeCP ⊊_p DAG-CP
    (PSimulates cuttingPlanesSystem treeCPSystem ∧
      ¬ PSimulates treeCPSystem cuttingPlanesSystem) ∧
    -- (3) TreeCP vs DAGRes incomparability: TreeCP ⋈_p DAGRes
    (¬ PSimulates treeCPSystem dagResSystem ∧
      ¬ PSimulates dagResSystem treeCPSystem) ∧
    -- (4) Parity Resolution: TreeRes(⊕) ⊊_p DAG-Res(⊕) (and TreeRes(⊕) ≰_p DAGRes)
    (PSimulates dagResXorSystem treeResXorSystem ∧
      ¬ PSimulates treeResXorSystem dagResXorSystem ∧
      ¬ PSimulates treeResXorSystem dagResSystem) ∧
    -- (5) Frege phase-transition collapse: TreeFrege ≡_p DAGFrege (+ NC¹-Frege synthesis)
    (PSimulates dagFregeCNFSystem treeFregeCNFSystem ∧
      PSimulates treeFregeCNFSystem dagFregeCNFSystem) ∧
    ((∀ {φ : FregeTreeAndDepth.BForm} (π : TreeFregeProof φ),
        ∃ π' : DAGFregeProof φ, π'.dagSize ≤ π.treeSize ∧ π'.dagMaxDepth ≤ π.treeMaxDepth) ∧
      (∀ {φ : FregeTreeAndDepth.BForm} (π : DAGFregeProof φ),
        ∃ π' : TreeFregeProof φ,
          π'.treeSize ≤ 3500 * (π.dagSize + 1) ^ 3 ∧
          π'.treeMaxDepth ≤ π.dagMaxDepth + 2 * Nat.log2 (π.dagSize + 1) + 18)) := by
  have hRes := complete_resolution_refinement_hierarchy
  have hCP := treeCP_strictly_p_dominated_by_dagCP
  have hInc := treeCP_incomparable_dagRes
  have hXor := treeResXor_strictly_p_dominated_by_dagResXor
  have hFrCNF := treeFrege_p_equiv_dagFrege_cnf
  have hFr := frege_tree_dag_logdepth_grand_synthesis
  exact ⟨hRes.2.1, hRes.2.2.1, hCP, hInc,
    ⟨hXor.1, hXor.2.1, hXor.2.2.1⟩, hFrCNF, hFr.1⟩

end PNP.TreeResXorAndAtlas
