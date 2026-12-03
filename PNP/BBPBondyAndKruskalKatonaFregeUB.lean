/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BBPCombinatorialTautologiesCore
import PNP.TC0FregeSimulations
import PNP.PKFregeToFregeCompiler

/-!
# Polynomial-Size `TC⁰`-Frege & `Frege` Upper Bounds for Bondy, Local LYM, and Sperner

Following Bonet, Buss, and Pitassi (*"Are There Hard Examples for Frege Systems?"*, in *Feasible
Mathematics II*, Birkhäuser, 1995, pp. 30–56, `doi:10.1007/978-1-4612-2566-9_3`), this module
constructs explicit constant-depth `TC⁰`-Frege (`PKTRefutation`) and polynomial-size unrestricted
`Frege` (`FregeRefutation` and Hilbert `FregeProof`) refutations of:

1. **Bondy's Theorem (`bondyCNF m n`, `Section 1`):**
   - Formalizes the canonical lexicographic-successor coordinate set `bCoord c` inside `PKT` at
     constant depth (`≤ 10`), using `pkt_finite_order_has_max` / `pkt_finite_order_has_min` from
     `PNP.BBPCombinatorialTautologiesCore` to extract `PKTRefutation (bondyCNF m n) 10`,
     `FregeRefutation (bondyCNF m n)`, and Hilbert `FregeProof (bondyCNF m n)` of explicit polynomial
     size in `m + n + 2` for all `1 ≤ m ≤ n`.

2. **Local LYM Shadow Inequality & Sperner's Theorem (`Section 2`):**
   - Explicit depth-`2` `PKTRefutation` and polynomial-size `FregeRefutation` of
     `localLymShadowCNF n r M S` for `(n - r + 1) * S < r * M`, polynomial in
     `C(n, r) + C(n, r - 1) + M + S`.
   - Explicit depth-`3` `PKTRefutation` and polynomial-size `FregeRefutation` of
     `spernerAntichainCNF n M` for `M > C(n, n / 2)`, polynomial in `2 ^ n + M`, via iterated
     Local-LYM upward and downward cone merges to the middle layer `n / 2`.

## Scope Boundaries

- For `localLymShadowCNF n r M S` and `spernerAntichainCNF n M`, proof size is polynomial in the
  propositional input size of the indicator encoding (`C(n, r) + C(n, r - 1) + M + S` and
  `2 ^ n + M`).
- Arbitrary-order Kruskal–Katona UV-compression is mechanized semantically in
  `PNP.BBPCombinatorialTautologiesCore.bbp_kruskal_katona` and is not compiled into `PKT` here.
-/
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BBPBondyAndKruskalKatonaFregeUB

open PNP.FiniteSearch PNP.TC0Frege PNP.PKFregeToFregeCompiler PNP.BBPCombinatorialTautologies
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BussFregePHP
local macro "pkt_depth" : tactic => `(tactic| bbp_pkt_depth)
local macro "pkt_size" : tactic => `(tactic| bbp_pkt_size)
local macro "pkt_mem_close" : tactic => `(tactic| bbp_pkt_mem_close)
local macro "pkt_mem" : tactic => `(tactic| bbp_pkt_mem)

/-! ## Section 1: Polynomial-Size `TC⁰`-Frege & `Frege` Refutations of `bondyCNF m n` -/
/-- Matrix variable formula `A_i(c)` for `bondyCNF m n`. -/
abbrev bMat {m n : Nat} (i : Fin m) (c : Fin n) : PKTFormula (bondyNumVars m n) := .var (bondyMatVar i c)
/-- Symmetric difference formula `d_{i, j, c}` for `bondyCNF m n` (depth `0`, size `1`). -/
def bDiff {m n : Nat} (i j : Fin m) (c : Fin n) : PKTFormula (bondyNumVars m n) :=
  if i.val < j.val then .var (bondyDiffVar i j c)
  else if j.val < i.val then .var (bondyDiffVar j i c)
  else .const false
/-- Depth of `bDiff` is `0`. -/
theorem depth_bDiff {m n : Nat} (i j : Fin m) (c : Fin n) : (bDiff i j c).depth = 0 := by
  dsimp only [bDiff]; split_ifs <;> rfl
/-- Size of `bDiff` is `1`. -/
theorem size_bDiff {m n : Nat} (i j : Fin m) (c : Fin n) : (bDiff i j c).size = 1 := by
  dsimp only [bDiff]; split_ifs <;> rfl
/-- `bDiff` is symmetric on the nose (`bDiff i j c = bDiff j i c`). -/
theorem bDiff_comm {m n : Nat} (i j : Fin m) (c : Fin n) : bDiff i j c = bDiff j i c := by
  dsimp only [bDiff]; rcases Nat.lt_trichotomy i.val j.val with h | h | h
  · simp [h, show ¬(j.val < i.val) by omega]
  · simp [show ¬(i.val < j.val) by omega, show ¬(j.val < i.val) by omega]
  · simp [h, show ¬(i.val < j.val) by omega]
/-- Diagonal `bDiff i i c = .const false`. -/
theorem bDiff_self_eq {m n : Nat} (i : Fin m) (c : Fin n) : bDiff i i c = .const false := by simp [bDiff]
/-- Lexicographic comparison at coordinate `c`: `¬A_i(c) ∧ A_j(c) ∧ ⋀_{c' < c} ¬bDiff i j c'`. -/
def bLexLtAt {m n : Nat} (i j : Fin m) (c : Fin n) : PKTFormula (bondyNumVars m n) :=
  .andList (.neg (bMat i c) :: bMat j c ::
    ((List.finRange n).filter fun c' => decide (c'.val < c.val)).map fun c' => .neg (bDiff i j c'))
/-- `maxDepth` of the prefix-agreement tail inside `bLexLtAt i j c` is `0`. -/
theorem maxDepth_bLexLtAt_tail_le {m n : Nat} (i j : Fin m) (c : Fin n) :
    PKTFormula.depth.maxDepth (((List.finRange n).filter fun c' => decide (c'.val < c.val)).map
      fun c' => .neg (bDiff i j c')) ≤ 0 :=
  maxDepth_map_le 0 (fun c' => PKTFormula.neg (bDiff i j c'))
    ((List.finRange n).filter fun c' => decide (c'.val < c.val)) (fun c' _ => by dsimp only [bDiff]; split_ifs <;> rfl)
/-- Depth of `bLexLtAt` is at most `1`. -/
theorem depth_bLexLtAt_le {m n : Nat} (i j : Fin m) (c : Fin n) : (bLexLtAt i j c).depth ≤ 1 := by
  have hm := maxDepth_bLexLtAt_tail_le i j c; dsimp only [bLexLtAt, bMat]
  simp only [PKTFormula.depth, PKTFormula.depth.maxDepth]; omega
/-- `sumSize` of the prefix-agreement tail inside `bLexLtAt i j c` is at most `2 * n`. -/
theorem sumSize_bLexLtAt_tail_le {m n : Nat} (i j : Fin m) (c : Fin n) :
    PKTFormula.size.sumSize (((List.finRange n).filter fun c' => decide (c'.val < c.val)).map
      fun c' => .neg (bDiff i j c')) ≤ 2 * n := by
  have hs := sumSize_map_le 2 (fun c' => PKTFormula.neg (bDiff i j c'))
    ((List.finRange n).filter fun c' => decide (c'.val < c.val))
    (fun c' _ => by simp only [PKTFormula.size, size_bDiff]; omega)
  have hl : ((List.finRange n).filter fun c' => decide (c'.val < c.val)).length ≤ n :=
    Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange]); omega
/-- Size of `bLexLtAt` is at most `2 * n + 4`. -/
theorem size_bLexLtAt_le {m n : Nat} (i j : Fin m) (c : Fin n) : (bLexLtAt i j c).size ≤ 2 * n + 4 := by
  have hs := sumSize_bLexLtAt_tail_le i j c; dsimp only [bLexLtAt, bMat]
  simp only [PKTFormula.size, PKTFormula.size.sumSize]; omega
/-- Lexicographic strict order `bLexLt n i j := ⋁_{c < n} bLexLtAt i j c` (depth `≤ 2`). -/
def bLexLt {m : Nat} (n : Nat) (i j : Fin m) : PKTFormula (bondyNumVars m n) :=
  .orList ((List.finRange n).map (bLexLtAt i j))
/-- `maxDepth` of `(List.finRange n).map (bLexLtAt i j)` is at most `1`. -/
theorem maxDepth_bLexLtAt_le {m : Nat} (n : Nat) (i j : Fin m) :
    PKTFormula.depth.maxDepth ((List.finRange n).map (bLexLtAt i j)) ≤ 1 :=
  maxDepth_map_le 1 (bLexLtAt i j) (List.finRange n) fun c _ => depth_bLexLtAt_le i j c
/-- Depth of `bLexLt` is at most `2`. -/
theorem depth_bLexLt_le {m : Nat} (n : Nat) (i j : Fin m) : (bLexLt n i j).depth ≤ 2 := by
  have hm := maxDepth_bLexLtAt_le n i j; dsimp only [bLexLt]; simp only [PKTFormula.depth]; omega
/-- `sumSize` of `(List.finRange n).map (bLexLtAt i j)` is at most `n * (2 * n + 4)`. -/
theorem sumSize_bLexLtAt_le {m : Nat} (n : Nat) (i j : Fin m) :
    PKTFormula.size.sumSize ((List.finRange n).map (bLexLtAt i j)) ≤ n * (2 * n + 4) := by
  have hs := sumSize_map_le (2 * n + 4) (bLexLtAt i j) (List.finRange n) fun c _ => size_bLexLtAt_le i j c
  rwa [List.length_finRange] at hs
/-- Size of `bLexLt` is at most `n * (2 * n + 4) + 1`. -/
theorem size_bLexLt_le {m : Nat} (n : Nat) (i j : Fin m) : (bLexLt n i j).size ≤ n * (2 * n + 4) + 1 := by
  have hs := sumSize_bLexLtAt_le n i j; dsimp only [bLexLt]; simp only [PKTFormula.size]; omega
/-- Lexicographic successor `bLexSucc n i j := bLexLt n i j ∧ ⋀_k (¬bLexLt n i k ∨ ¬bLexLt n k j)`. -/
def bLexSucc {m : Nat} (n : Nat) (i j : Fin m) : PKTFormula (bondyNumVars m n) :=
  .andList (bLexLt n i j :: (List.finRange m).map fun k =>
    .orList [.neg (bLexLt n i k), .neg (bLexLt n k j)])
/-- Depth of `bLexSucc` is at most `5`. -/
theorem depth_bLexSucc_le {m : Nat} (n : Nat) (i j : Fin m) : (bLexSucc n i j).depth ≤ 5 := by
  dsimp only [bLexSucc]; simp only [PKTFormula.depth, PKTFormula.depth.maxDepth]; have h1 := depth_bLexLt_le n i j
  have hm := maxDepth_map_le 4 (fun k => PKTFormula.orList [.neg (bLexLt n i k), .neg (bLexLt n k j)])
    (List.finRange m) fun k _ => by have ha := depth_bLexLt_le n i k; have hb := depth_bLexLt_le n k j; pkt_depth
  omega
/-- Size of `bLexSucc` is at most `(m + 1) * (2 * (n * (2 * n + 4) + 1) + 4) + 1`. -/
theorem size_bLexSucc_le {m : Nat} (n : Nat) (i j : Fin m) :
    (bLexSucc n i j).size ≤ (m + 1) * (2 * (n * (2 * n + 4) + 1) + 4) + 1 := by
  dsimp only [bLexSucc]; simp only [PKTFormula.size, PKTFormula.size.sumSize]
  have h1 := size_bLexLt_le n i j; have hm := sumSize_map_le (2 * (n * (2 * n + 4) + 1) + 4)
    (fun k => PKTFormula.orList [.neg (bLexLt n i k), .neg (bLexLt n k j)]) (List.finRange m)
    fun k _ => by
      have ha := size_bLexLt_le n i k; have hb := size_bLexLt_le n k j
      simp only [PKTFormula.size, PKTFormula.size.sumSize]; omega
  rw [List.length_finRange] at hm; rw [Nat.succ_mul]; omega
/-- Lex-successor edge formula `bEdge i j c := bLexSucc n i j ∧ bLexLtAt i j c` (depth `≤ 6`). -/
def bEdge {m n : Nat} (i j : Fin m) (c : Fin n) : PKTFormula (bondyNumVars m n) :=
  .andList [bLexSucc n i j, bLexLtAt i j c]
/-- Depth of `bEdge` is at most `6`. -/
theorem depth_bEdge_le {m n : Nat} (i j : Fin m) (c : Fin n) : (bEdge i j c).depth ≤ 6 := by
  dsimp only [bEdge]; have h1 := depth_bLexSucc_le n i j; have h2 := depth_bLexLtAt_le i j c; pkt_depth
/-- Size of `bEdge` is at most `(m + 2) * (2 * (n * (2 * n + 4) + 1) + 4)`. -/
theorem size_bEdge_le {m n : Nat} (i j : Fin m) (c : Fin n) :
    (bEdge i j c).size ≤ (m + 2) * (2 * (n * (2 * n + 4) + 1) + 4) := by
  dsimp only [bEdge]; have h1 := size_bLexSucc_le n i j; have h2 := size_bLexLtAt_le i j c
  have hle : 2 * n + 6 ≤ 2 * (n * (2 * n + 4) + 1) + 4 := by
    cases n with | zero => omega | succ n' =>
      have : 1 * (2 * (n' + 1) + 4) ≤ (n' + 1) * (2 * (n' + 1) + 4) := Nat.mul_le_mul_right _ (Nat.succ_pos n'); omega
  simp only [PKTFormula.size, PKTFormula.size.sumSize]; have hmul : (m + 2) * (2 * (n * (2 * n + 4) + 1) + 4) =
      (m + 1) * (2 * (n * (2 * n + 4) + 1) + 4) + (2 * (n * (2 * n + 4) + 1) + 4) := Nat.succ_mul _ _; omega
/-- Row edge list for `i : Fin m`: all `bEdge i j c` across `j : Fin m` and `c : Fin n`. -/
def bRowEdges {m : Nat} (n : Nat) (i : Fin m) : List (PKTFormula (bondyNumVars m n)) :=
  (List.finRange m).flatMap fun j => (List.finRange n).map fun c => bEdge i j c
/-- Column edge list for `c : Fin n`: all `bEdge i j c` across `i, j : Fin m`. -/
def bCoordEdges (m : Nat) {n : Nat} (c : Fin n) : List (PKTFormula (bondyNumVars m n)) :=
  (List.finRange m).flatMap fun i => (List.finRange m).map fun j => bEdge i j c
/-- Canonical Bondy coordinate membership formula `bCoord m c := ⋁_{i, j} bEdge i j c` (depth `≤ 7`). -/
def bCoord (m : Nat) {n : Nat} (c : Fin n) : PKTFormula (bondyNumVars m n) := .orList (bCoordEdges m c)
/-- `maxDepth` of `bCoordEdges m c` is at most `6`. -/
theorem maxDepth_bCoordEdges_le (m : Nat) {n : Nat} (c : Fin n) : PKTFormula.depth.maxDepth (bCoordEdges m c) ≤ 6 := by
  dsimp only [bCoordEdges]; rw [PKTFormula.maxDepth_le_iff]; intro f hf
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hf
  rcases hf with ⟨i, j, rfl⟩; exact depth_bEdge_le i j c
/-- `sumSize` of `bCoordEdges m c` is at most `m * m * ((m + 2) * (2 * (n * (2 * n + 4) + 1) + 4))`. -/
theorem sumSize_bCoordEdges_le (m : Nat) {n : Nat} (c : Fin n) :
    PKTFormula.size.sumSize (bCoordEdges m c) ≤ m * m * ((m + 2) * (2 * (n * (2 * n + 4) + 1) + 4)) := by
  have h1 := sumSize_le_of_forall ((m + 2) * (2 * (n * (2 * n + 4) + 1) + 4)) (bCoordEdges m c) fun f hf => by
    simp only [bCoordEdges, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hf
    rcases hf with ⟨i, j, rfl⟩; exact size_bEdge_le i j c
  have hlen : (bCoordEdges m c).length = m * m := by simp [bCoordEdges, List.length_flatMap]
  rwa [hlen] at h1
/-- Depth of `bCoord m c` is at most `7`. -/
theorem depth_bCoord_le (m : Nat) {n : Nat} (c : Fin n) : (bCoord m c).depth ≤ 7 := by
  have hm := maxDepth_bCoordEdges_le m c; dsimp only [bCoord]; simp only [PKTFormula.depth]; omega
/-- Extract `xorDefClauses` laws for `bDiff i j c`:
1. `bDiff i j c ⇒ A_i(c), A_j(c)`
2. `bDiff i j c, A_i(c), A_j(c) ⇒`
3. `A_j(c) ⇒ bDiff i j c, A_i(c)`
4. `A_i(c) ⇒ bDiff i j c, A_j(c)`. -/
theorem bondy_diff_laws {m n d w : Nat} {avail : List (PKTSequent (bondyNumVars m n))}
    (hd : 1 ≤ d) (hw : 28 ≤ w) (i j : Fin m) (c : Fin n) :
    PKTDerives (bondyCNF m n) avail d w ⟨[bDiff i j c], [bMat i c, bMat j c]⟩ 20 ∧
    PKTDerives (bondyCNF m n) avail d w ⟨[bDiff i j c, bMat i c, bMat j c], []⟩ 20 ∧
    PKTDerives (bondyCNF m n) avail d w ⟨[bMat j c], [bDiff i j c, bMat i c]⟩ 20 ∧
    PKTDerives (bondyCNF m n) avail d w ⟨[bMat i c], [bDiff i j c, bMat j c]⟩ 20 := by
  have hclMem : ∀ (u v : Fin m), u.val < v.val → ∀ cl ∈ xorDefClauses
      (bondyDiffVar u v c) (bondyMatVar u c) (bondyMatVar v c), cl ∈ bondyCNF m n := by
    intro u v huv cl hcl; simp only [bondyCNF, bondyDiffClauses, List.mem_append]; left; left; left
    simp only [List.mem_flatMap, List.mem_finRange, true_and]; exact ⟨(u, v), mem_orderedPairs.mpr huv, c, hcl⟩
  have hOrdered : ∀ (u v : Fin m), u.val < v.val →
      PKTDerives (bondyCNF m n) avail d w ⟨[.var (bondyDiffVar u v c)], [bMat u c, bMat v c]⟩ 18 ∧
      PKTDerives (bondyCNF m n) avail d w ⟨[.var (bondyDiffVar u v c), bMat u c, bMat v c], []⟩ 18 ∧
      PKTDerives (bondyCNF m n) avail d w ⟨[bMat v c], [.var (bondyDiffVar u v c), bMat u c]⟩ 18 ∧
      PKTDerives (bondyCNF m n) avail d w ⟨[bMat u c], [.var (bondyDiffVar u v c), bMat v c]⟩ 18 := by
    intro u v huv
    have cutNeg : ∀ {x : Fin (bondyNumVars m n)} {Γ Δ : List (PKTFormula (bondyNumVars m n))} {k : Nat},
        PKTDerives (bondyCNF m n) avail d w ⟨Γ, .neg (.var x) :: Δ⟩ k →
        (⟨.var x :: Γ, Δ⟩ : PKTSequent _).depth ≤ d → (⟨.var x :: Γ, Δ⟩ : PKTSequent _).size + 6 ≤ w →
        PKTDerives (bondyCNF m n) avail d w ⟨.var x :: Γ, Δ⟩ (k + 6) := by
      intro x Γ Δ k h hdG hwG
      simp only [PKTSequent.depth, PKTFormula.depth, PKTFormula.depth.maxDepth] at hdG
      simp only [PKTSequent.size, PKTFormula.size, PKTFormula.size.sumSize] at hwG
      have hnl := PKTDerives.negL (cnf := bondyCNF m n) (avail := avail) (d := d) (w := w)
        (Γ := [.var x]) (Δ := []) (.var x)
        (PKTDerives.ax (.var x) (by simp) (by simp) (by pkt_depth) (by pkt_size)) (by pkt_depth) (by pkt_size)
      exact (pkt_cut' (.neg (.var x)) h hnl (Γ := .var x :: Γ) (Δ := Δ) (hd := hdG)).steps_le (by omega)
    have h0 := pkt_clause3_rhs (avail := avail) (d := d) (w := w) (hclMem u v huv
      [⟨bondyDiffVar u v c, false⟩, ⟨bondyMatVar u c, true⟩, ⟨bondyMatVar v c, true⟩] (by simp [xorDefClauses]))
      hd (by omega)
    have h2 := pkt_clause3_rhs (avail := avail) (d := d) (w := w) (hclMem u v huv
      [⟨bondyDiffVar u v c, true⟩, ⟨bondyMatVar u c, true⟩, ⟨bondyMatVar v c, false⟩] (by simp [xorDefClauses]))
      hd (by omega)
    have h3 := pkt_clause3_rhs (avail := avail) (d := d) (w := w) (hclMem u v huv
      [⟨bondyDiffVar u v c, true⟩, ⟨bondyMatVar u c, false⟩, ⟨bondyMatVar v c, true⟩] (by simp [xorDefClauses]))
      hd (by omega)
    simp only [litToPKT, ↓reduceIte, Bool.false_eq_true] at h0 h2 h3
    have g1 : PKTDerives (bondyCNF m n) avail d w ⟨[.var (bondyDiffVar u v c)], [bMat u c, bMat v c]⟩ 18 :=
      (cutNeg h0 (by simp [bMat, PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth])
        (by simp [bMat, PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)).steps_le (by omega)
    have g2 : PKTDerives (bondyCNF m n) avail d w ⟨[.var (bondyDiffVar u v c), bMat u c, bMat v c], []⟩ 18 := by
      have hcl : ([⟨bondyDiffVar u v c, false⟩, ⟨bondyMatVar u c, false⟩, ⟨bondyMatVar v c, false⟩] : Clause _) ∈
          bondyCNF m n := hclMem u v huv _ (by simp [xorDefClauses])
      have hyp : PKTDerives (bondyCNF m n) avail d w
          ⟨[], [.orList [.neg (.var (bondyDiffVar u v c)), .neg (bMat u c), .neg (bMat v c)]]⟩ 1 := by
        simpa [clauseToPKT, litToPKT, bMat] using PKTDerives.hyp (avail := avail) (d := d) (w := w) hcl hd
          (by simp only [clauseToPKT, litToPKT, List.map, ↓reduceIte, Bool.false_eq_true, PKTFormula.size,
              PKTFormula.size.sumSize]; omega)
      have hax := fun (f : PKTFormula (bondyNumVars m n))
          (hf : f ∈ [.var (bondyDiffVar u v c), bMat u c, bMat v c]) (hd0 : f.depth = 0) (hs0 : f.size = 1) =>
        PKTDerives.negL (cnf := bondyCNF m n) (avail := avail) (d := d) (w := w)
          (Γ := [.var (bondyDiffVar u v c), bMat u c, bMat v c]) (Δ := []) f
          (PKTDerives.ax f hf List.mem_cons_self (by have := hd0; pkt_depth) (by have := hs0; pkt_size))
          (by have := hd0; pkt_depth) (by have := hs0; pkt_size)
      have hor := PKTDerives.orL [.neg (.var (bondyDiffVar u v c)), .neg (bMat u c), .neg (bMat v c)]
        (PKTDerivesL.cons (hax _ List.mem_cons_self rfl rfl) (PKTDerivesL.cons (hax _ (by simp) rfl rfl)
          (PKTDerivesL.cons (hax _ (by simp) rfl rfl) PKTDerivesL.nil))) (by pkt_depth) (by pkt_size)
      exact (pkt_cut' (.orList [.neg (.var (bondyDiffVar u v c)), .neg (bMat u c), .neg (bMat v c)])
        hyp hor (Γ := [.var (bondyDiffVar u v c), bMat u c, bMat v c]) (Δ := [])).steps_le (by omega)
    have g3 := cutNeg (pkt_struct' h2 (Γ := []) (Δ := [.neg (bMat v c), .var (bondyDiffVar u v c), bMat u c]))
      (by simp [bMat, PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth])
      (by simp [bMat, PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
    have g4 := cutNeg (pkt_struct' h3 (Γ := []) (Δ := [.neg (bMat u c), .var (bondyDiffVar u v c), bMat v c]))
      (by simp [bMat, PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth])
      (by simp [bMat, PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
    exact ⟨g1, g2, g3, g4⟩
  rcases Nat.lt_trichotomy i.val j.val with hij | hij | hji
  · rw [show bDiff i j c = .var (bondyDiffVar i j c) by simp [bDiff, hij]]
    obtain ⟨g1, g2, g3, g4⟩ := hOrdered i j hij
    exact ⟨g1.steps_le (by omega), g2.steps_le (by omega), g3.steps_le (by omega), g4.steps_le (by omega)⟩
  · have hEq : i = j := Fin.ext hij; subst hEq; rw [bDiff_self_eq]
    exact ⟨(PKTDerives.constFalseL (by simp) (by pkt_depth) (by pkt_size)).steps_le (by omega),
      (PKTDerives.constFalseL (by simp) (by pkt_depth) (by pkt_size)).steps_le (by omega),
      (PKTDerives.ax (bMat i c) (by simp) (by simp) (by pkt_depth) (by pkt_size)).steps_le (by omega),
      (PKTDerives.ax (bMat i c) (by simp) (by simp) (by pkt_depth) (by pkt_size)).steps_le (by omega)⟩
  · have hni : ¬(i.val < j.val) := (by omega)
    rw [show bDiff i j c = .var (bondyDiffVar j i c) by simp [bDiff, hni, hji]]
    obtain ⟨g1, g2, g3, g4⟩ := hOrdered j i hji
    exact ⟨(pkt_struct' g1 (Γ := [.var (bondyDiffVar j i c)]) (Δ := [bMat i c, bMat j c])).steps_le (by omega),
      (pkt_struct' g2 (Γ := [.var (bondyDiffVar j i c), bMat i c, bMat j c]) (Δ := [])).steps_le (by omega),
      g4.steps_le (by omega), g3.steps_le (by omega)⟩
/-- Triangle inequality for `bDiff`: `bDiff i k c ⇒ bDiff i j c, bDiff j k c`. -/
theorem bondy_diff_tri {m n d w : Nat} {avail : List (PKTSequent (bondyNumVars m n))}
    (hd : 1 ≤ d) (hw : 32 ≤ w) (i j k : Fin m) (c : Fin n) :
    PKTDerives (bondyCNF m n) avail d w ⟨[bDiff i k c], [bDiff i j c, bDiff j k c]⟩ 140 := by
  obtain ⟨h00, h11, _, _⟩ := bondy_diff_laws (avail := avail) (d := d) (w := w) hd (by omega) i k c
  obtain ⟨_, _, hij_01, hij_10⟩ := bondy_diff_laws (avail := avail) (d := d) (w := w) hd (by omega) i j c
  obtain ⟨_, _, hjk_01, hjk_10⟩ := bondy_diff_laws (avail := avail) (d := d) (w := w) hd (by omega) j k c
  have hd_ij := depth_bDiff i j c; have hd_jk := depth_bDiff j k c; have hd_ik := depth_bDiff i k c
  have hs_ij := size_bDiff i j c; have hs_jk := size_bDiff j k c; have hs_ik := size_bDiff i k c
  have hAjT := pkt_cut' (bMat k c) hjk_10 (pkt_cut' (bMat i c) hij_01 h11
    (Γ := [bDiff i k c, bMat j c, bMat k c]) (Δ := [bDiff i j c]))
    (Γ := [bMat j c, bDiff i k c]) (Δ := [bDiff i j c, bDiff j k c])
  have hAjF := pkt_cut' (bMat k c) (pkt_cut' (bMat i c) h00 hij_10
    (Γ := [bDiff i k c]) (Δ := [bMat k c, bDiff i j c, bMat j c])) hjk_01
    (Γ := [bDiff i k c]) (Δ := [bMat j c, bDiff i j c, bDiff j k c])
  exact (pkt_cut' (bMat j c) hAjF hAjT (Γ := [bDiff i k c]) (Δ := [bDiff i j c, bDiff j k c])).steps_le (by omega)
/-- Distinctness clause `(C2)` for any `i ≠ j`: `⇒ ⋁_c bDiff i j c`. -/
theorem bondy_distinct_or {m n d w : Nat} {avail : List (PKTSequent (bondyNumVars m n))}
    (hd : 1 ≤ d) (hw : n + 4 ≤ w) {i j : Fin m} (hne : i ≠ j) :
    PKTDerives (bondyCNF m n) avail d w ⟨[], [.orList ((List.finRange n).map (bDiff i j))]⟩ 1 := by
  have hord : ∀ (u v : Fin m), u.val < v.val →
      ((List.finRange n).map fun c => ⟨bondyDiffVar u v c, true⟩ : Clause _) ∈ bondyCNF m n := by
    intro u v huv; simp only [bondyCNF, bondyDistinctClauses, List.mem_append]; left; left; right
    exact List.mem_map.mpr ⟨(u, v), mem_orderedPairs.mpr huv, rfl⟩
  have hsz : PKTFormula.size (.orList ((List.finRange n).map (bDiff i j))) + 1 ≤ w := by
    have hs := sumSize_map_le 1 (bDiff i j) (List.finRange n) fun c _ => by rw [size_bDiff]
    rw [List.length_finRange] at hs; simp only [PKTFormula.size]; omega
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hij | hji
  · have hEq : clauseToPKT ((List.finRange n).map fun c => ⟨bondyDiffVar i j c, true⟩) =
        .orList ((List.finRange n).map (bDiff i j)) := by
      simp [clauseToPKT, litToPKT, bDiff, hij, List.map_map, Function.comp_def]
    rw [← hEq]; exact PKTDerives.hyp (hord i j hij) hd (by rwa [hEq])
  · have hni : ¬(i.val < j.val) := by omega
    have hEq : clauseToPKT ((List.finRange n).map fun c => ⟨bondyDiffVar j i c, true⟩) =
        .orList ((List.finRange n).map (bDiff i j)) := by
      simp [clauseToPKT, litToPKT, bDiff, hni, hji, List.map_map, Function.comp_def]
    rw [← hEq]; exact PKTDerives.hyp (hord j i hji) hd (by rwa [hEq])
/-- Extract `¬A_a(c)` from `bLexLtAt a b c`: `[bMat a c, bLexLtAt a b c] ⇒ []`. -/
theorem bondy_lexLtAt_extNotA {m n d w : Nat} {avail : List (PKTSequent (bondyNumVars m n))}
    (hd : 1 ≤ d) (hw : 2 * n + 8 ≤ w) (a b : Fin m) (c : Fin n) :
    PKTDerives (bondyCNF m n) avail d w ⟨[bMat a c, bLexLtAt a b c], []⟩ 5 := by
  have h1 := PKTDerives.negL (cnf := bondyCNF m n) (avail := avail) (d := d) (w := w)
    (Γ := [bMat a c]) (Δ := []) (bMat a c)
    (PKTDerives.ax (bMat a c) (by simp) (by simp) (by pkt_depth) (by pkt_size)) (by pkt_depth) (by pkt_size)
  have hdA := depth_bLexLtAt_le a b c; have hsA := size_bLexLtAt_le a b c
  have h2 := pkt_andL_mem (gs := .neg (bMat a c) :: bMat b c ::
      ((List.finRange n).filter fun x : Fin n => decide (x.val < c.val)).map fun x => .neg (bDiff a b x))
    List.mem_cons_self h1
    (by simp only [bLexLtAt, PKTFormula.depth, PKTFormula.depth.maxDepth] at hdA; pkt_depth)
    (by simp only [bLexLtAt, PKTFormula.size, PKTFormula.size.sumSize] at hsA; pkt_size)
  exact pkt_struct' h2 (Γ := [bMat a c, bLexLtAt a b c]) (Δ := [])
/-- Extract `A_b(c)` from `bLexLtAt a b c`: `[bLexLtAt a b c] ⇒ [bMat b c]`. -/
theorem bondy_lexLtAt_extB {m n d w : Nat} {avail : List (PKTSequent (bondyNumVars m n))}
    (hd : 1 ≤ d) (hw : 2 * n + 8 ≤ w) (a b : Fin m) (c : Fin n) :
    PKTDerives (bondyCNF m n) avail d w ⟨[bLexLtAt a b c], [bMat b c]⟩ 3 := by
  have hdA := depth_bLexLtAt_le a b c; have hsA := size_bLexLtAt_le a b c
  exact pkt_andL_mem (gs := .neg (bMat a c) :: bMat b c ::
      ((List.finRange n).filter fun x : Fin n => decide (x.val < c.val)).map fun x => .neg (bDiff a b x))
    (List.mem_cons_of_mem _ List.mem_cons_self)
    (PKTDerives.ax (bMat b c) (by simp) (by simp) (by pkt_depth) (by pkt_size))
    (by simp only [bLexLtAt, PKTFormula.depth, PKTFormula.depth.maxDepth] at hdA; pkt_depth)
    (by simp only [bLexLtAt, PKTFormula.size, PKTFormula.size.sumSize] at hsA; pkt_size)
/-- Extract prefix agreement `¬bDiff a b c'` (`c' < c`) from `bLexLtAt a b c`. -/
theorem bondy_lexLtAt_extPre {m n d w : Nat} {avail : List (PKTSequent (bondyNumVars m n))}
    (hd : 1 ≤ d) (hw : 2 * n + 8 ≤ w) (a b : Fin m) (c c' : Fin n) (hlt : c'.val < c.val) :
    PKTDerives (bondyCNF m n) avail d w ⟨[bDiff a b c', bLexLtAt a b c], []⟩ 5 := by
  have hdA := depth_bLexLtAt_le a b c; have hsA := size_bLexLtAt_le a b c
  have := depth_bDiff a b c'; have := size_bDiff a b c'
  have hmem : PKTFormula.neg (bDiff a b c') ∈ (.neg (bMat a c) :: bMat b c ::
      ((List.finRange n).filter fun x => decide (x.val < c.val)).map fun x => .neg (bDiff a b x)) :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨c', List.mem_filter.mpr ⟨List.mem_finRange c', decide_eq_true hlt⟩, rfl⟩))
  have h1 := PKTDerives.negL (cnf := bondyCNF m n) (avail := avail) (d := d) (w := w)
    (Γ := [bDiff a b c']) (Δ := []) (bDiff a b c')
    (PKTDerives.ax (bDiff a b c') (by simp) (by simp) (by pkt_depth) (by pkt_size)) (by pkt_depth) (by pkt_size)
  have h2 := pkt_andL_mem hmem h1
    (by simp only [bLexLtAt, PKTFormula.depth, PKTFormula.depth.maxDepth] at hdA; pkt_depth)
    (by simp only [bLexLtAt, PKTFormula.size, PKTFormula.size.sumSize] at hsA; pkt_size)
  exact pkt_struct' h2 (Γ := [bDiff a b c', bLexLtAt a b c]) (Δ := [])
/-- From `bLexLtAt a b c`, derive `bDiff a b c` in 36 steps. -/
theorem bondy_lexLtAt_imp_diff {m n d w : Nat} {avail : List (PKTSequent (bondyNumVars m n))}
    (hd : 1 ≤ d) (hw : 2 * n + 32 ≤ w) (a b : Fin m) (c : Fin n) :
    PKTDerives (bondyCNF m n) avail d w ⟨[bLexLtAt a b c], [bDiff a b c]⟩ 36 := by
  obtain ⟨_, _, h01, _⟩ := bondy_diff_laws (avail := avail) (d := d) (w := w) hd (by omega) a b c
  have h1 := bondy_lexLtAt_extB (avail := avail) (d := d) (w := w) hd (by omega) a b c
  have h2 := bondy_lexLtAt_extNotA (avail := avail) (d := d) (w := w) hd (by omega) a b c
  have := depth_bLexLtAt_le a b c; have := size_bLexLtAt_le a b c; have := depth_bDiff a b c; have := size_bDiff a b c
  have hc1 := pkt_cut' (bMat b c) h1 h01 (Γ := [bLexLtAt a b c]) (Δ := [bDiff a b c, bMat a c])
  exact (pkt_cut' (bMat a c) hc1 h2 (Γ := [bLexLtAt a b c]) (Δ := [bDiff a b c])).steps_le (by omega)
/-- Strict total order axioms for `bLexLt` inside `PKT` (irreflexivity, asymmetry, transitivity,
trichotomy) with polynomial step counts at depth `≤ 3`. -/
theorem bondy_lexLt_order_laws {m n d w : Nat} {avail : List (PKTSequent (bondyNumVars m n))}
    (hd : 3 ≤ d) (hw : 12 * (n * (2 * n + 4) + 1) + 40 ≤ w) :
    (∀ i : Fin m, PKTDerives (bondyCNF m n) avail d w ⟨[bLexLt n i i], []⟩ (12 * n + 4)) ∧
    (∀ i j : Fin m, PKTDerives (bondyCNF m n) avail d w ⟨[bLexLt n i j, bLexLt n j i], []⟩
      ((n + 1) * (n + 1) * 52)) ∧
    (∀ i j k : Fin m, PKTDerives (bondyCNF m n) avail d w ⟨[bLexLt n i j, bLexLt n j k], [bLexLt n i k]⟩
      ((n + 1) * (n + 1) * (170 * n + 140))) ∧
    (∀ i j : Fin m, i ≠ j → PKTDerives (bondyCNF m n) avail d w ⟨[], [bLexLt n i j, bLexLt n j i]⟩
      ((n + 1) * (20 * n + 140) + 16)) := by
  let S := n * (2 * n + 4) + 1; have hLtD : ∀ a b : Fin m, (bLexLt n a b).depth ≤ 2 := depth_bLexLt_le n
  have hLtS : ∀ a b : Fin m, (bLexLt n a b).size ≤ S := size_bLexLt_le n
  have hMaxLtD : ∀ a b : Fin m, PKTFormula.depth.maxDepth ((List.finRange n).map (bLexLtAt a b)) ≤ 1 :=
    maxDepth_bLexLtAt_le n
  have hSumLtS : ∀ a b : Fin m, PKTFormula.size.sumSize ((List.finRange n).map (bLexLtAt a b)) ≤ S :=
    fun a b => Nat.le_trans (sumSize_bLexLtAt_le n a b) (Nat.le_succ _)
  have hAtD : ∀ (a b : Fin m) (c : Fin n), (bLexLtAt a b c).depth ≤ 1 := depth_bLexLtAt_le
  have hAtS : ∀ (a b : Fin m) (c : Fin n), (bLexLtAt a b c).size ≤ 2 * n + 4 := size_bLexLtAt_le
  have hAtLeS : 2 * n + 4 ≤ S + 4 := by
    cases n with
    | zero => simp [S]
    | succ n' =>
        have : 1 * (2 * (n' + 1) + 4) ≤ (n' + 1) * (2 * (n' + 1) + 4) := Nat.mul_le_mul_right _ (Nat.succ_pos n')
        dsimp only [S]; omega
  have extNotA := fun a b c => bondy_lexLtAt_extNotA (m := m) (n := n) (avail := avail) (d := d) (w := w)
    (by omega) (by omega) a b c
  have extB := fun a b c => bondy_lexLtAt_extB (m := m) (n := n) (avail := avail) (d := d) (w := w)
    (by omega) (by omega) a b c
  have extPre := fun a b c c' hlt => bondy_lexLtAt_extPre (m := m) (n := n) (avail := avail) (d := d) (w := w)
    (by omega) (by omega) a b c c' hlt
  have atImpDiff := fun a b c => bondy_lexLtAt_imp_diff (m := m) (n := n) (avail := avail) (d := d) (w := w)
    (by omega) (by omega) a b c
  have hirr : ∀ i : Fin m, PKTDerives (bondyCNF m n) avail d w ⟨[bLexLt n i i], []⟩ (12 * n + 4) := fun i => by
    have hbr : PKTDerivesL (bondyCNF m n) avail d w
        (((List.finRange n).map (bLexLtAt i i)).map fun f => ⟨[f], []⟩) (n * 12) := by
      rw [List.map_map]
      refine (PKTDerivesL.of_forall_mem (List.finRange n) (fun c => ⟨[bLexLtAt i i c], []⟩) 12 fun c _ => by
        have := hAtD i i c; have := hAtS i i c; exact (pkt_cut' (bMat i c) (extB i i c) (extNotA i i c)
          (Γ := [bLexLtAt i i c]) (Δ := [])).steps_le (by omega)).steps_le (by simp [Nat.mul_comm])
    exact (PKTDerives.orL ((List.finRange n).map (bLexLtAt i i)) hbr
      (by have := hMaxLtD i i; pkt_depth) (by have := hSumLtS i i; pkt_size)).steps_le (by omega)
  have liftPair : ∀ {a₁ b₁ a₂ b₂ : Fin m} {Δ : List (PKTFormula (bondyNumVars m n))} {K : Nat},
      (∀ c₁ c₂ : Fin n, PKTDerives (bondyCNF m n) avail d w ⟨[bLexLtAt a₁ b₁ c₁, bLexLtAt a₂ b₂ c₂], Δ⟩ K) →
      (∀ f ∈ Δ, f.depth ≤ 2 ∧ f.size ≤ S) → Δ.length ≤ 1 →
      PKTDerives (bondyCNF m n) avail d w ⟨[bLexLt n a₁ b₁, bLexLt n a₂ b₂], Δ⟩
        ((n + 1) * (n + 1) * (K + 8)) := by
    intro a₁ b₁ a₂ b₂ Δ K hpair hΔ hΔlen
    have hΔd : PKTFormula.depth.maxDepth Δ ≤ 2 := by rw [PKTFormula.maxDepth_le_iff]; intro f hf; exact (hΔ f hf).1
    have hΔs : PKTFormula.size.sumSize Δ ≤ S := by
      have := sumSize_le_of_forall S Δ fun f hf => (hΔ f hf).2; have : Δ.length * S ≤ 1 * S :=
        Nat.mul_le_mul_right S hΔlen; omega
    have houter : PKTDerivesL (bondyCNF m n) avail d w
        (((List.finRange n).map (bLexLtAt a₁ b₁)).map fun f => ⟨[f, bLexLt n a₂ b₂], Δ⟩) (n * (n * (K + 2) + 3)) := by
      rw [List.map_map]
      refine (PKTDerivesL.of_forall_mem (List.finRange n) (fun c₁ => ⟨[bLexLtAt a₁ b₁ c₁, bLexLt n a₂ b₂], Δ⟩)
        (n * (K + 2) + 3) fun c₁ _ => by
        have hinner : PKTDerivesL (bondyCNF m n) avail d w
            (((List.finRange n).map (bLexLtAt a₂ b₂)).map fun g => ⟨[g, bLexLtAt a₁ b₁ c₁], Δ⟩) (n * (K + 2)) := by
          rw [List.map_map]
          refine (PKTDerivesL.of_forall_mem (List.finRange n)
            (fun c₂ => ⟨[bLexLtAt a₂ b₂ c₂, bLexLtAt a₁ b₁ c₁], Δ⟩) (K + 2) fun c₂ _ => by
            have := hAtD a₁ b₁ c₁; have := hAtD a₂ b₂ c₂; have := hAtS a₁ b₁ c₁; have := hAtS a₂ b₂ c₂
            exact (pkt_struct' (hpair c₁ c₂) (Γ := [bLexLtAt a₂ b₂ c₂, bLexLtAt a₁ b₁ c₁]) (Δ := Δ)).steps_le
              (by omega)).steps_le (by simp [Nat.mul_comm])
        have := hAtD a₁ b₁ c₁; have := hMaxLtD a₂ b₂; have := hLtD a₂ b₂
        have := hAtS a₁ b₁ c₁; have := hSumLtS a₂ b₂; have := hLtS a₂ b₂
        exact (pkt_struct' (PKTDerives.orL ((List.finRange n).map (bLexLtAt a₂ b₂)) hinner (by pkt_depth)
          (by pkt_size)) (Γ := [bLexLtAt a₁ b₁ c₁, bLexLt n a₂ b₂]) (Δ := Δ)).steps_le (by omega)).steps_le
        (by simp [Nat.mul_comm])
    have := hMaxLtD a₁ b₁; have := hLtD a₂ b₂; have := hSumLtS a₁ b₁; have := hLtS a₂ b₂
    refine (PKTDerives.orL ((List.finRange n).map (bLexLtAt a₁ b₁)) houter (by pkt_depth) (by pkt_size)).steps_le ?_
    have h0 : n * (K + 2) ≤ n * (K + 8) := Nat.mul_le_mul_left n (by omega)
    have h1 : n * (K + 2) + 3 ≤ (n + 1) * (K + 8) := by rw [Nat.succ_mul]; omega
    have h2 : n * (n * (K + 2) + 3) + 1 ≤ (n + 1) * ((n + 1) * (K + 8)) := by
      have := Nat.mul_le_mul_left n h1; rw [Nat.succ_mul]; have : 1 ≤ (n + 1) * (K + 8) :=
        Nat.mul_pos (Nat.succ_pos n) (by omega); omega
    rwa [Nat.mul_assoc]
  have hasym : ∀ i j : Fin m, PKTDerives (bondyCNF m n) avail d w ⟨[bLexLt n i j, bLexLt n j i], []⟩
      ((n + 1) * (n + 1) * 52) := fun i j => by
    refine (liftPair (a₁ := i) (b₁ := j) (a₂ := j) (b₂ := i) (Δ := []) (K := 44) (fun c₁ c₂ => by
      have := hAtD i j c₁; have := hAtD j i c₂; have := hAtS i j c₁; have := hAtS j i c₂
      rcases Nat.lt_trichotomy c₁.val c₂.val with hlt | heq | hgt
      · have h1 := atImpDiff i j c₁; rw [bDiff_comm] at h1; have := depth_bDiff j i c₁; have := size_bDiff j i c₁
        exact (pkt_cut' (bDiff j i c₁) h1 (extPre j i c₂ c₁ hlt)
          (Γ := [bLexLtAt i j c₁, bLexLtAt j i c₂]) (Δ := [])).steps_le (by omega)
      · have hc : c₁ = c₂ := Fin.ext heq; subst hc
        exact (pkt_cut' (bMat j c₁) (extB i j c₁) (extNotA j i c₁)
          (Γ := [bLexLtAt i j c₁, bLexLtAt j i c₁]) (Δ := [])).steps_le (by omega)
      · have h1 := atImpDiff j i c₂; rw [bDiff_comm] at h1; have := depth_bDiff i j c₂; have := size_bDiff i j c₂
        exact (pkt_cut' (bDiff i j c₂) h1 (extPre i j c₁ c₂ hgt)
          (Γ := [bLexLtAt i j c₁, bLexLtAt j i c₂]) (Δ := [])).steps_le (by omega))
      nofun (by simp)).steps_le (by omega)
  have htrans : ∀ i j k : Fin m, PKTDerives (bondyCNF m n) avail d w
      ⟨[bLexLt n i j, bLexLt n j k], [bLexLt n i k]⟩ ((n + 1) * (n + 1) * (170 * n + 140)) := fun i j k => by
    refine (liftPair (a₁ := i) (b₁ := j) (a₂ := j) (b₂ := k) (Δ := [bLexLt n i k]) (K := 160 * n + 100)
      (fun c₁ c₂ => by
        have := hAtD i j c₁; have := hAtD j k c₂; have := hAtS i j c₁; have := hAtS j k c₂
        have mkPre : ∀ c₀ : Fin n, c₀.val ≤ c₁.val → c₀.val ≤ c₂.val →
            PKTDerivesL (bondyCNF m n) avail d w
              ((((List.finRange n).filter fun c' => decide (c'.val < c₀.val)).map
                fun c' => .neg (bDiff i k c')).map fun f => ⟨[bLexLtAt i j c₁, bLexLtAt j k c₂], [f]⟩) (n * 160) := by
          intro c₀ hc1 hc2; rw [List.map_map]
          have hfl : ((List.finRange n).filter fun c' => decide (c'.val < c₀.val)).length ≤ n :=
            Nat.le_trans (List.length_filter_le _ _) (by simp)
          refine (PKTDerivesL.of_forall_mem _ (fun c' => ⟨[bLexLtAt i j c₁, bLexLtAt j k c₂], [.neg (bDiff i k c')]⟩)
            160 fun c' hc' => by
            have hlt : c'.val < c₀.val := of_decide_eq_true (List.mem_filter.mp hc').2
            have htri := bondy_diff_tri (avail := avail) (d := d) (w := w) (by omega) (by omega) i j k c'
            have := depth_bDiff i j c'; have := depth_bDiff j k c'; have := depth_bDiff i k c'
            have := size_bDiff i j c'; have := size_bDiff j k c'; have := size_bDiff i k c'
            have hcc1 := pkt_cut' (bDiff i j c') htri (extPre i j c₁ c' (Nat.lt_of_lt_of_le hlt hc1))
              (Γ := [bDiff i k c', bLexLtAt i j c₁, bLexLtAt j k c₂]) (Δ := [bDiff j k c'])
            have hcc2 := pkt_cut' (bDiff j k c') hcc1 (extPre j k c₂ c' (Nat.lt_of_lt_of_le hlt hc2))
              (Γ := [bDiff i k c', bLexLtAt i j c₁, bLexLtAt j k c₂]) (Δ := [])
            exact (PKTDerives.negR (bDiff i k c') hcc2 (by pkt_depth) (by pkt_size)).steps_le (by omega)).steps_le
            (by have := Nat.mul_le_mul_left 160 hfl; rw [Nat.mul_comm]; omega)
        rcases Nat.lt_trichotomy c₁.val c₂.val with hlt | heq | hgt
        · have hNAi : PKTDerives (bondyCNF m n) avail d w ⟨[bLexLtAt i j c₁, bLexLtAt j k c₂], [.neg (bMat i c₁)]⟩ 8 :=
            (PKTDerives.negR (bMat i c₁) (pkt_struct' (extNotA i j c₁) (Γ := [bMat i c₁, bLexLtAt i j c₁,
              bLexLtAt j k c₂]) (Δ := [])) (by pkt_depth) (by pkt_size)).steps_le (by omega)
          obtain ⟨_, _, _, h10⟩ := bondy_diff_laws (avail := avail) (d := d) (w := w) (by omega) (by omega) j k c₁
          have := depth_bDiff j k c₁; have := size_bDiff j k c₁
          have hAk : PKTDerives (bondyCNF m n) avail d w ⟨[bLexLtAt i j c₁, bLexLtAt j k c₂], [bMat k c₁]⟩ 40 :=
            (pkt_cut' (bDiff j k c₁) (pkt_cut' (bMat j c₁) (extB i j c₁) h10 (Γ := [bLexLtAt i j c₁, bLexLtAt j k c₂])
              (Δ := [bDiff j k c₁, bMat k c₁])) (extPre j k c₂ c₁ hlt) (Γ := [bLexLtAt i j c₁, bLexLtAt j k c₂])
              (Δ := [bMat k c₁])).steps_le (by omega)
          have hand : PKTDerives (bondyCNF m n) avail d w ⟨[bLexLtAt i j c₁, bLexLtAt j k c₂], [bLexLtAt i k c₁]⟩ _ :=
            PKTDerives.andR _ (PKTDerivesL.cons hNAi (PKTDerivesL.cons hAk (mkPre c₁ (Nat.le_refl _)
              (Nat.le_of_lt hlt)))) (by have := maxDepth_bLexLtAt_tail_le i k c₁; pkt_depth)
              (by have := sumSize_bLexLtAt_tail_le i k c₁; pkt_size)
          exact (PKTDerives.orR_mem (List.mem_map.mpr ⟨c₁, List.mem_finRange c₁, rfl⟩) hand
            (by have := hMaxLtD i k; pkt_depth) (by have := hSumLtS i k; pkt_size)).steps_le (by omega)
        · have hc : c₁ = c₂ := Fin.ext heq; subst hc; have := hLtD i k; have := hLtS i k
          exact (pkt_cut' (bMat j c₁) (extB i j c₁) (extNotA j k c₁)
            (Γ := [bLexLtAt i j c₁, bLexLtAt j k c₁]) (Δ := [bLexLt n i k])).steps_le (by omega)
        · have hAk : PKTDerives (bondyCNF m n) avail d w ⟨[bLexLtAt i j c₁, bLexLtAt j k c₂], [bMat k c₂]⟩ 8 :=
            (pkt_struct' (extB j k c₂) (Γ := [bLexLtAt i j c₁, bLexLtAt j k c₂]) (Δ := [bMat k c₂])).steps_le (by omega)
          obtain ⟨_, _, _, h10⟩ := bondy_diff_laws (avail := avail) (d := d) (w := w) (by omega) (by omega) i j c₂
          have := depth_bDiff i j c₂; have := size_bDiff i j c₂; have hNAi : PKTDerives (bondyCNF m n) avail d w
              ⟨[bLexLtAt i j c₁, bLexLtAt j k c₂], [.neg (bMat i c₂)]⟩ 40 :=
            (PKTDerives.negR (bMat i c₂) (pkt_cut' (bMat j c₂) (pkt_cut' (bDiff i j c₂) h10 (extPre i j c₁ c₂ hgt)
              (Γ := [bMat i c₂, bLexLtAt i j c₁, bLexLtAt j k c₂]) (Δ := [bMat j c₂])) (extNotA j k c₂)
              (Γ := [bMat i c₂, bLexLtAt i j c₁, bLexLtAt j k c₂]) (Δ := [])) (by pkt_depth) (by pkt_size)).steps_le
              (by omega)
          have hand : PKTDerives (bondyCNF m n) avail d w ⟨[bLexLtAt i j c₁, bLexLtAt j k c₂], [bLexLtAt i k c₂]⟩ _ :=
            PKTDerives.andR _ (PKTDerivesL.cons hNAi (PKTDerivesL.cons hAk (mkPre c₂ (Nat.le_of_lt hgt)
              (Nat.le_refl _)))) (by have := maxDepth_bLexLtAt_tail_le i k c₂; pkt_depth)
              (by have := sumSize_bLexLtAt_tail_le i k c₂; pkt_size)
          exact (PKTDerives.orR_mem (List.mem_map.mpr ⟨c₂, List.mem_finRange c₂, rfl⟩) hand
            (by have := hMaxLtD i k; pkt_depth) (by have := hSumLtS i k; pkt_size)).steps_le (by omega))
      (fun f hf => by rw [List.mem_singleton.mp hf]; exact ⟨hLtD i k, hLtS i k⟩) (by simp)).steps_le
      (Nat.mul_le_mul_left _ (by omega))
  have htrich : ∀ i j : Fin m, i ≠ j → PKTDerives (bondyCNF m n) avail d w ⟨[], [bLexLt n i j, bLexLt n j i]⟩
      ((n + 1) * (20 * n + 140) + 16) := fun i j hne => by
    let preDiff (k : Nat) : List (PKTFormula (bondyNumVars m n)) :=
      ((List.finRange n).filter fun c => decide (c.val < k)).map (bDiff i j)
    have hpreMaxD : ∀ k, PKTFormula.depth.maxDepth (preDiff k) ≤ 0 := fun k =>
      maxDepth_map_le 0 (bDiff i j) _ fun c _ => by simp [depth_bDiff]
    have hpreSumS : ∀ k, PKTFormula.size.sumSize (preDiff k) ≤ n := fun k => by
      have hs := sumSize_map_le 1 (bDiff i j) ((List.finRange n).filter fun c => decide (c.val < k))
        fun c _ => by simp [size_bDiff]
      have hl : ((List.finRange n).filter fun c => decide (c.val < k)).length ≤ n :=
        Nat.le_trans (List.length_filter_le _ _) (by simp)
      rw [Nat.mul_one] at hs; exact Nat.le_trans hs hl
    have hpreD : ∀ k, (PKTFormula.orList (preDiff k)).depth ≤ 1 := fun k => by
      have := hpreMaxD k; simp only [PKTFormula.depth]; omega
    have hpreS : ∀ k, (PKTFormula.orList (preDiff k)).size ≤ n + 1 := fun k => by
      have := hpreSumS k; simp only [PKTFormula.size]; omega
    have hstep : ∀ c : Fin n, PKTDerives (bondyCNF m n) avail d w
        ⟨[bDiff i j c], [.orList (preDiff c.val), bLexLt n i j, bLexLt n j i]⟩ (10 * n + 110) := fun c => by
      have := hpreMaxD c.val; have := hpreSumS c.val; have := hpreD c.val; have := hpreS c.val
      have := depth_bDiff i j c; have := size_bDiff i j c
      have mkSide : ∀ (u v : Fin m), (∀ x : Fin n, bDiff u v x = bDiff i j x) → PKTDerives (bondyCNF m n) avail d w
          ⟨[bMat v c, bDiff i j c], [bMat u c, .orList (preDiff c.val), bLexLt n u v]⟩ (5 * n + 14) := by
        intro u v hcomm; have h1 := PKTDerives.negR (cnf := bondyCNF m n) (avail := avail) (d := d) (w := w)
          (Γ := [bMat v c, bDiff i j c]) (Δ := [bMat u c, .orList (preDiff c.val)]) (bMat u c)
          (PKTDerives.ax (bMat u c) (by simp) (by simp) (by pkt_depth) (by pkt_size)) (by pkt_depth) (by pkt_size)
        have h2 := PKTDerives.ax (cnf := bondyCNF m n) (avail := avail) (d := d) (w := w)
          (Γ := [bMat v c, bDiff i j c]) (Δ := [bMat v c, bMat u c, .orList (preDiff c.val)]) (bMat v c)
          (by simp) (by simp) (by pkt_depth) (by pkt_size)
        have hPre : PKTDerivesL (bondyCNF m n) avail d w ((((List.finRange n).filter fun c' =>
            decide (c'.val < c.val)).map fun c' => .neg (bDiff u v c')).map fun f =>
            ⟨[bMat v c, bDiff i j c], [f, bMat u c, .orList (preDiff c.val)]⟩) (n * 5) := by
          rw [List.map_map]; have hfl : ((List.finRange n).filter fun c' => decide (c'.val < c.val)).length ≤ n :=
            Nat.le_trans (List.length_filter_le _ _) (by simp)
          refine (PKTDerivesL.of_forall_mem _ (fun c' =>
            ⟨[bMat v c, bDiff i j c], [.neg (bDiff u v c'), bMat u c, .orList (preDiff c.val)]⟩) 5 fun c' hc' => by
            have hmem : bDiff u v c' ∈ preDiff c.val := by rw [hcomm c']; exact List.mem_map.mpr ⟨c', hc', rfl⟩
            have := depth_bDiff u v c'; have := size_bDiff u v c'
            have hor : PKTDerives (bondyCNF m n) avail d w ⟨[bDiff u v c'], [.orList (preDiff c.val)]⟩ 3 :=
              PKTDerives.orR_mem hmem (PKTDerives.ax (bDiff u v c') (by simp) (by simp) (by pkt_depth) (by pkt_size))
                (by pkt_depth) (by pkt_size)
            have horS := pkt_struct' hor (Γ := [bDiff u v c', bMat v c, bDiff i j c])
              (Δ := [bMat u c, .orList (preDiff c.val)])
            exact (PKTDerives.negR (bDiff u v c') horS (by pkt_depth) (by pkt_size)).steps_le (by omega)).steps_le
            (by have := Nat.mul_le_mul_left 5 hfl; rw [Nat.mul_comm]; omega)
        have hand : PKTDerives (bondyCNF m n) avail d w
            ⟨[bMat v c, bDiff i j c], [bLexLtAt u v c, bMat u c, .orList (preDiff c.val)]⟩
            (2 + 1 + (2 + n * 5) + 1) := PKTDerives.andR _ (PKTDerivesL.cons h1 (PKTDerivesL.cons h2 hPre))
              (by have := maxDepth_bLexLtAt_tail_le u v c; pkt_depth)
              (by have := sumSize_bLexLtAt_tail_le u v c; pkt_size)
        have horR : PKTDerives (bondyCNF m n) avail d w
            ⟨[bMat v c, bDiff i j c], [bLexLt n u v, bMat u c, .orList (preDiff c.val)]⟩
            (2 + 1 + (2 + n * 5) + 1 + 1) := PKTDerives.orR_mem (gs := (List.finRange n).map (bLexLtAt u v))
              (List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩) hand (by have := hMaxLtD u v; pkt_depth)
              (by have := hSumLtS u v; pkt_size)
        have := hLtD u v; have := hLtS u v; exact (pkt_struct' horR (Γ := [bMat v c, bDiff i j c])
          (Δ := [bMat u c, .orList (preDiff c.val), bLexLt n u v])).steps_le (by omega)
      have hs1 := mkSide i j (fun _ => rfl); have hs2 := mkSide j i (fun x => bDiff_comm j i x)
      obtain ⟨h00, h11, _, _⟩ := bondy_diff_laws (avail := avail) (d := d) (w := w) (by omega) (by omega) i j c
      have := hLtD i j; have := hLtD j i; have := hLtS i j; have := hLtS j i; have hA_or := pkt_cut' (bMat j c) h00 hs1
        (Γ := [bDiff i j c]) (Δ := [bMat i c, .orList (preDiff c.val), bLexLt n i j, bLexLt n j i])
      have hA_imp := pkt_cut' (bMat j c) hs2 h11
        (Γ := [bMat i c, bDiff i j c]) (Δ := [.orList (preDiff c.val), bLexLt n i j, bLexLt n j i])
      exact (pkt_cut' (bMat i c) hA_or hA_imp
        (Γ := [bDiff i j c]) (Δ := [.orList (preDiff c.val), bLexLt n i j, bLexLt n j i])).steps_le (by omega)
    have hind : ∀ k : Nat, k ≤ n → PKTDerives (bondyCNF m n) avail d w
        ⟨[.orList (preDiff k)], [bLexLt n i j, bLexLt n j i]⟩ (k * (20 * n + 140) + 2) := by
      intro k; induction k with
      | zero =>
          intro _; rw [show preDiff 0 = [] by simp [preDiff]]
          exact (PKTDerives.orL [] PKTDerivesL.nil (by have := hLtD i j; have := hLtD j i; pkt_depth)
            (by have := hLtS i j; have := hLtS j i; pkt_size)).steps_le (by omega)
      | succ k ih =>
          intro hkn; have hih := ih (Nat.le_of_succ_le hkn)
          let av' := (⟨[.orList (preDiff k)], [bLexLt n i j, bLexLt n j i]⟩ : PKTSequent _) :: avail
          have hmem : PKTDerives (bondyCNF m n) av' d w ⟨[.orList (preDiff k)], [bLexLt n i j, bLexLt n j i]⟩ 0 :=
            PKTDerives.avail_mem List.mem_cons_self
          have := hLtD i j; have := hLtD j i; have := hLtS i j; have := hLtS j i
          have := hpreMaxD k; have := hpreSumS k; have := hpreD k; have := hpreS k
          have hFast : ∀ x : Fin n, x.val < k →
              PKTDerives (bondyCNF m n) av' d w ⟨[bDiff i j x], [bLexLt n i j, bLexLt n j i]⟩ 6 := fun x hxlt => by
            have := depth_bDiff i j x; have := size_bDiff i j x
            have hor : PKTDerives (bondyCNF m n) av' d w ⟨[bDiff i j x], [.orList (preDiff k)]⟩ 3 :=
              PKTDerives.orR_mem (List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨List.mem_finRange x,
                decide_eq_true hxlt⟩, rfl⟩) (PKTDerives.ax (bDiff i j x) (by simp) (by simp)
                (by pkt_depth) (by pkt_size)) (by pkt_depth) (by pkt_size)
            exact (pkt_cut' (.orList (preDiff k)) hor hmem (Γ := [bDiff i j x])
              (Δ := [bLexLt n i j, bLexLt n j i])).steps_le (by omega)
          have hbr : PKTDerivesL (bondyCNF m n) av' d w
              ((preDiff (k + 1)).map fun f => ⟨[f], [bLexLt n i j, bLexLt n j i]⟩) (n * 6 + (10 * n + 120)) := by
            dsimp only [preDiff]; rw [List.map_map]
            have hfl : ((List.finRange n).filter fun c => decide (c.val < k + 1)).length ≤ n :=
              Nat.le_trans (List.length_filter_le _ _) (by simp)
            have hwalk : ∀ cs : List (Fin n), (∀ c ∈ cs, c.val < k + 1) → cs.Nodup → PKTDerivesL (bondyCNF m n)
                av' d w (cs.map fun c => ⟨[bDiff i j c], [bLexLt n i j, bLexLt n j i]⟩)
                (cs.length * 6 + (10 * n + 120)) := by
              intro cs hcs hnd; induction cs with
              | nil => exact PKTDerivesL.nil.steps_le (Nat.zero_le _)
              | cons c rs ihr =>
                  have hc_lt := hcs c List.mem_cons_self; have hnd_r := (List.nodup_cons.mp hnd).2
                  have hrs_lt : ∀ x ∈ rs, x.val < k + 1 := fun x hx => hcs x (List.mem_cons_of_mem _ hx)
                  have hc_not_rs := (List.nodup_cons.mp hnd).1; by_cases hck : c.val < k
                  · exact (PKTDerivesL.cons (hFast c hck) (ihr hrs_lt hnd_r)).steps_le
                      (by simp only [List.length_cons, Nat.succ_mul]; omega)
                  · have hceq : c.val = k := by omega
                    have hs := (hstep c).mono (avail' := av') (fun _ hA => List.mem_cons_of_mem _ hA)
                      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _); rw [hceq] at hs
                    have := depth_bDiff i j c; have := size_bDiff i j c
                    have h1 : PKTDerives (bondyCNF m n) av' d w ⟨[bDiff i j c], [bLexLt n i j, bLexLt n j i]⟩
                        (10 * n + 115) := (pkt_cut' (.orList (preDiff k)) hs hmem (Γ := [bDiff i j c])
                      (Δ := [bLexLt n i j, bLexLt n j i])).steps_le (by omega)
                    have hrs_fast := PKTDerivesL.of_forall_mem rs (fun x => ⟨[bDiff i j x],
                      [bLexLt n i j, bLexLt n j i]⟩) 6 fun x hx => hFast x (by
                        have := hrs_lt x hx; have : x.val ≠ c.val := fun h => hc_not_rs (Fin.ext h ▸ hx); omega)
                    have hcomm : 6 * rs.length = rs.length * 6 := Nat.mul_comm _ _
                    exact (PKTDerivesL.cons h1 hrs_fast).steps_le (by simp only [List.length_cons, Nat.succ_mul]; omega)
            exact (hwalk _ (fun c hc => of_decide_eq_true (List.mem_filter.mp hc).2)
              (List.Nodup.filter _ (List.nodup_finRange n))).steps_le (by omega)
          have hor := PKTDerives.orL (preDiff (k + 1)) hbr (by have := hpreMaxD (k + 1); pkt_depth)
            (by have := hpreSumS (k + 1); pkt_size)
          exact (PKTDerivesL.chain hih hor).steps_le (by
            have : (k + 1) * (20 * n + 140) = k * (20 * n + 140) + (20 * n + 140) := Nat.succ_mul k _; omega)
    have hfull := hind n (Nat.le_refl n); have hEqPre : preDiff n = (List.finRange n).map (bDiff i j) := by
      dsimp only [preDiff]; rw [List.filter_eq_self.mpr fun c _ => decide_eq_true c.isLt]
    rw [hEqPre] at hfull; have := hLtD i j; have := hLtD j i; have := hLtS i j; have := hLtS j i
    have hpd := hpreMaxD n; rw [hEqPre] at hpd; have hps := hpreSumS n; rw [hEqPre] at hps
    have hpfd := hpreD n; rw [hEqPre] at hpfd; have hpfs := hpreS n; rw [hEqPre] at hpfs
    exact (pkt_cut' (.orList ((List.finRange n).map (bDiff i j))) (bondy_distinct_or (avail := avail) (d := d) (w := w)
      (by omega) (by omega) hne) hfull (Γ := []) (Δ := [bLexLt n i j, bLexLt n j i])).steps_le
      (by have := Nat.mul_le_mul_right (20 * n + 140) (show n ≤ n + 1 by omega); omega)
  exact ⟨hirr, hasym, htrans, htrich⟩
/-- Eliminate `Th_1 xs` in context `Γ ⇒ Δ` when every `f ∈ xs` derives `f :: Γ ⇒ Δ`. -/
theorem pkt_th1_elim {V : Nat} {cnf : CNF V} {avail : List (PKTSequent V)} {d w s : Nat}
    {Γ Δ : List (PKTFormula V)} :
    ∀ xs : List (PKTFormula V), (∀ f ∈ xs, PKTDerives cnf avail d w ⟨f :: Γ, Δ⟩ s) →
      (⟨.th 1 xs :: Γ, Δ⟩ : PKTSequent V).depth ≤ d →
      (⟨.th 1 xs :: Γ, Δ⟩ : PKTSequent V).size + PKTFormula.size.sumSize xs + 4 ≤ w →
      PKTDerives cnf avail d w ⟨.th 1 xs :: Γ, Δ⟩ (xs.length * (s + 2) + 2)
  | [], _, hd, hw => by
      simp only [PKTSequent.depth, PKTFormula.depth, PKTFormula.depth.maxDepth] at hd
      simp only [PKTSequent.size, PKTFormula.size, PKTFormula.size.sumSize] at hw
      exact (PKTDerives.thEmptyL 0 (Γ := Γ) (Δ := Δ) (by pkt_depth) (by pkt_size)).steps_le (by omega)
  | f :: rs, hall, hd, hw => by
      have hd' := hd; have hw' := hw
      simp only [PKTSequent.depth, PKTFormula.depth, PKTFormula.depth.maxDepth] at hd'
      simp only [PKTSequent.size, PKTFormula.size, PKTFormula.size.sumSize] at hw'
      have hf := PKTDerives.struct (hall f List.mem_cons_self) (Γ' := f :: .th 0 rs :: Γ) (Δ' := Δ)
        (by pkt_mem) (fun z hz => hz) (by pkt_depth) (by pkt_size)
      have ihr := pkt_th1_elim rs (fun g hg => hall g (List.mem_cons_of_mem _ hg)) (by pkt_depth) (by pkt_size)
      exact (PKTDerives.thConsL 0 f rs hf ihr hd (by pkt_size)).steps_le
        (by simp only [List.length_cons, Nat.succ_mul]; omega)
/-- Every `Th_k xs` with `xs.length < k` is refutable in polynomial `PKT` steps. -/
theorem pkt_th_refute_gt_length {V : Nat} {cnf : CNF V} {avail : List (PKTSequent V)} {d w k : Nat}
    (xs : List (PKTFormula V)) (hlt : xs.length < k) (hd : PKTFormula.depth.maxDepth xs + 1 ≤ d)
    (hw : 8 * PKTFormula.size.sumSize xs + 20 ≤ w) :
    PKTDerives cnf avail d w ⟨[.th k xs], []⟩
      (xs.length * refuteAtMostOneStepCost xs.length xs.length 6 + 14 * (xs.length + 1) * (k + 1) + 3 * k + 10) := by
  have hblocks : (xs.map fun f => [f]).flatten = xs := by
    clear hlt hd hw; induction xs with | nil => rfl | cons _ _ ih => simp [ih]
  have hsingle : ∀ b ∈ xs.map (fun f => [f]), PKTDerives cnf avail d w ⟨[.th 2 b], []⟩ 6 := by
    intro b hb; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hb
    have hfd := PKTFormula.depth_le_maxDepth_of_mem hf; have hfs := PKTFormula.size_le_sumSize_of_mem hf
    have h1 := PKTDerives.struct (PKTDerives.thEmptyL (cnf := cnf) (avail := avail) (d := d) (w := w) 0
      (Γ := []) (Δ := []) (by pkt_depth) (by pkt_size)) (Γ' := [f, .th 1 []]) (Δ' := []) (by pkt_mem) nofun
      (by pkt_depth) (by pkt_size)
    have h2 : PKTDerives cnf avail d w ⟨[.th 2 []], []⟩ 2 :=
      PKTDerives.thEmptyL 1 (Γ := []) (Δ := []) (by pkt_depth) (by pkt_size)
    exact (PKTDerives.thConsL 1 f [] h1 h2 (by pkt_depth) (by pkt_size)).steps_le (by omega)
  have href := pkt_th_refute_atMostOne (cnf := cnf) (avail := avail) (d := d) (w := w) xs.length xs.length 6
    (xs.map fun f => [f]) (by simp) (by rw [hblocks]) hsingle (by rw [hblocks]; exact hd) (by rw [hblocks]; exact hw)
  rw [hblocks, List.length_map] at href
  have hmono := pkt_th_mono (cnf := cnf) (avail := avail) (d := d) (w := w) (a := xs.length + 1) (b := k) xs hlt hd
    (by omega)
  exact (PKTDerives.cutR1 hmono href (by pkt_depth) (by pkt_depth) (by pkt_size)).steps_le (by omega)
/-- Subset monotonicity for `PKTFormula.depth.maxDepth`. -/
theorem maxDepth_le_of_subset {V : Nat} (xs ys : List (PKTFormula V))
    (h : ∀ f ∈ xs, f ∈ ys) : PKTFormula.depth.maxDepth xs ≤ PKTFormula.depth.maxDepth ys :=
  (PKTFormula.maxDepth_le_iff _ _).mpr fun f hf => PKTFormula.depth_le_maxDepth_of_mem (h f hf)
/-- Permuting formulas preserves `PKTFormula.depth.maxDepth`. -/
theorem maxDepth_perm {V : Nat} {xs ys : List (PKTFormula V)} (hp : xs.Perm ys) :
    PKTFormula.depth.maxDepth xs = PKTFormula.depth.maxDepth ys :=
  Nat.le_antisymm (maxDepth_le_of_subset _ _ fun _ hx => hp.subset hx)
    (maxDepth_le_of_subset _ _ fun _ hx => hp.symm.subset hx)
/-- `xs.flatMap f = (xs.map f).flatten`. -/
theorem flatMap_eq_flatten_map {α β : Type} (f : α → List β) (xs : List α) : xs.flatMap f = (xs.map f).flatten := by
  induction xs with | nil => rfl | cons a rs ih => simp [ih]
/-- Pointwise permutation congruence for `List.flatMap`. -/
theorem perm_flatMap_of_forall {α β : Type} {f g : α → List β} :
    ∀ xs : List α, (∀ x ∈ xs, (f x).Perm (g x)) → (xs.flatMap f).Perm (xs.flatMap g)
  | [], _ => List.Perm.nil
  | a :: rs, h =>
      (h a List.mem_cons_self).append (perm_flatMap_of_forall rs fun x hx => h x (List.mem_cons_of_mem _ hx))
/-- Swap two nested `List.flatMap` loops up to permutation. -/
theorem flatMap_comm_perm {α β γ : Type} (xs : List α) (ys : List β) (f : α → β → List γ) :
    (xs.flatMap fun a => ys.flatMap fun b => f a b).Perm (ys.flatMap fun b => xs.flatMap fun a => f a b) := by
  induction xs with
  | nil => simp
  | cons a rs ih =>
      simp only [List.flatMap_cons]
      have hsplit : ∀ zs : List β, (zs.flatMap fun b => f a b ++ rs.flatMap fun x => f x b).Perm
            ((zs.flatMap fun b => f a b) ++ (zs.flatMap fun b => rs.flatMap fun x => f x b)) := by
        intro zs; induction zs with | nil => simp | cons b bs ihb =>
          simp only [List.flatMap_cons]; refine ((List.Perm.refl _).append ihb).trans ?_
          simp only [List.append_assoc]; refine (List.Perm.refl _).append ?_
          rw [← List.append_assoc, ← List.append_assoc]; exact List.perm_append_comm.append (List.Perm.refl _)
      exact ((List.Perm.refl _).append ih).trans (hsplit ys).symm
/-- Permute `c`-major `bCoordEdges` to `i`-major `bRowEdges`. -/
theorem bCoordEdges_flatMap_perm (m n : Nat) :
    ((List.finRange n).flatMap (bCoordEdges m)).Perm ((List.finRange m).flatMap (bRowEdges n)) := by
  have h1 := flatMap_comm_perm (List.finRange n) (List.finRange m)
    (fun c i => (List.finRange m).map fun j => bEdge i j c)
  refine h1.trans (perm_flatMap_of_forall (List.finRange m) fun i _ => ?_)
  have hc := flatten_map_comm_perm (List.finRange n) (List.finRange m) (fun c j => bEdge i j c)
  simpa only [bRowEdges, flatMap_eq_flatten_map, List.map_map, Function.comp_def] using hc
/-- Polynomial upper bound for `subaddBudget`. -/
private theorem subaddBudget_le_160 {B M U : Nat} (hB : B + 3 ≤ U) (hM : M + 2 ≤ U) (hU : 2 ≤ U) :
    subaddBudget B M ≤ 160 * U ^ 4 := by
  dsimp only [subaddBudget, cube3]; have hM3 : (M + 2) * (M + 2) * (M + 2) ≤ U ^ 3 :=
    (Nat.mul_le_mul (Nat.mul_le_mul hM hM) hM).trans_eq (by ring)
  have hBM : (B + 3) * (M + 2) ≤ U ^ 3 := (Nat.mul_le_mul hB hM).trans
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < U)).trans_eq (by ring))
  have h1 : 20 * (B + 3) * (M + 2) = 20 * ((B + 3) * (M + 2)) := Nat.mul_assoc _ _ _
  have hProd := (Nat.mul_le_mul (show M + 1 ≤ U by omega) (show 100 * ((M + 2) * (M + 2) * (M + 2)) +
    20 * (B + 3) * (M + 2) ≤ 120 * U ^ 3 by omega)).trans_eq (by ring : U * (120 * U ^ 3) = 120 * U ^ 4)
  have h14 := (Nat.mul_le_mul (show M + 1 ≤ U by omega) (show B + 2 ≤ U by omega)).trans_eq (by ring : U * U = U ^ 2)
  have := (Nat.pow_le_pow_right (by omega : 1 ≤ U) (by decide : 2 ≤ 4)); have hr := Nat.mul_assoc 14 (M + 1) (B + 2)
  have hU1 : U ≤ U ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) U; have h1 : 1 ≤ U ^ 4 := Nat.pow_pos (by omega); omega
/-- Polynomial upper bound for `subaddBudget`. -/
theorem subaddBudget_le_poly {B M U : Nat} (hB : B + 3 ≤ U) (hM : M + 2 ≤ U) (hU : 2 ≤ U) :
    subaddBudget B M ≤ 256 * U ^ 4 := Nat.le_trans (subaddBudget_le_160 hB hM hU) (Nat.mul_le_mul_right _ (by decide))
/-- Polynomial upper bound for `superaddBudget`. -/
theorem superaddBudget_le_poly {K M U : Nat} (hK : K + 3 ≤ U) (hM : M + 2 ≤ U) (hU : 2 ≤ U) :
    superaddBudget K M ≤ 256 * U ^ 4 := by
  have hsub := subaddBudget_le_poly hK hM hU; dsimp only [superaddBudget, subaddBudget, cube3] at hsub ⊢
  have h1 : (M + 1) * (60 * ((M + 2) * (M + 2) * (M + 2)) + 20 * (K + 2) * (M + 2)) ≤
      (M + 1) * (100 * ((M + 2) * (M + 2) * (M + 2)) + 20 * (K + 3) * (M + 2)) :=
    Nat.mul_le_mul_left (M + 1) (Nat.add_le_add (Nat.mul_le_mul_right _ (by decide))
      (Nat.mul_le_mul_right _ (by omega)))
  have h2 : 14 * (M + 1) * (K + 1) ≤ 14 * (M + 1) * (K + 2) := Nat.mul_le_mul_left _ (by omega); omega
/-- Polynomial upper bound for `refuteAtMostOneStepCost`. -/
theorem refuteAtMostOneStepCost_le_poly {B M s U : Nat} (hB : B + 3 ≤ U) (hM : M + 2 ≤ U) (hU : 2 ≤ U) :
    refuteAtMostOneStepCost B M s ≤ s + 256 * U ^ 4 + 24 := by
  have hsub := subaddBudget_le_160 hB hM hU; have hU1 : U ≤ U ^ 4 := Nat.le_self_pow (by decide : 4 ≠ 0) U
  have h1 : 1 ≤ U ^ 4 := Nat.pow_pos (by omega); dsimp only [subaddBudget, cube3] at hsub
  change s + (M + 1) * (100 * ((M + 2) * (M + 2) * (M + 2)) + 20 * (B + 3) * (M + 2)) +
      14 * (M + 1) * (B + 3) + 3 * (B + 2) + 24 ≤ s + 256 * U ^ 4 + 24
  have hex : 14 * (M + 1) * (B + 3) = 14 * (M + 1) * (B + 2) + 14 * (M + 1) := (by ring); omega
/-- Polynomial upper bound for `expandBlockStepCost`. -/
theorem expandBlockStepCost_le_poly {K M s U : Nat} (hK : K + 3 ≤ U) (hM : M + 2 ≤ U) (hU : 2 ≤ U) :
    expandBlockStepCost K M s ≤ U * (s + 600 * U ^ 4 + 20) + 4 := by
  have hsup := superaddBudget_le_poly hK hM hU; dsimp only [expandBlockStepCost]
  have hMul := Nat.mul_le_mul (show K + 1 ≤ U by omega)
    (show s + 2 * superaddBudget K M + 20 ≤ s + 600 * U ^ 4 + 20 by omega)
  omega
private theorem poly_sMax_le {m x N : Nat} (hm : m + 1 ≤ N) (hN : 1 ≤ N) (hx : x ≤ 545 * N ^ 3) :
    (m + 1) * ((m + 1) * ((m + 1) * x + 12) + 8) ≤ 565 * N ^ 6 := by
  have h1 : (m + 1) * x + 12 ≤ 557 * N ^ 4 := by
    have ha := Nat.mul_le_mul hm hx; have he : N * (545 * N ^ 3) = 545 * N ^ 4 := (by ring)
    have h4 : 1 ≤ N ^ 4 := Nat.pow_pos hN; omega
  have h2 : (m + 1) * ((m + 1) * x + 12) + 8 ≤ 565 * N ^ 5 := by
    have hb := Nat.mul_le_mul hm h1; have he : N * (557 * N ^ 4) = 557 * N ^ 5 := (by ring)
    have h5 : 1 ≤ N ^ 5 := Nat.pow_pos hN; omega
  have hc := Nat.mul_le_mul hm h2; have he : N * (565 * N ^ 5) = 565 * N ^ 6 := (by ring); omega
/-- Helper compiling `FregeRefutation` polynomial bounds into Hilbert `FregeProof` polynomial bounds. -/
private theorem hilbert_of_frege_poly {V : Nat} (F : CNF V) {c_s A B k C0 k0 : Nat}
    (hpk : ∀ πF : FregeRefutation F, (PKFregeToFregeCompiler.pkFregeToFrege πF).size ≤ c_s * πF.symbolSize ^ 3)
    (hF : ∃ πF : FregeRefutation F, πF.symbolSize ≤ C0 * (A * k0 ^ k + 2) ^ 98) (hA : A * k0 ^ k + 2 ≤ B * k0 ^ k) :
    ∃ π : FregeProof F, π.size ≤ c_s * (C0 * B ^ 98) ^ 3 * k0 ^ (k * 98 * 3) := by
  obtain ⟨πF, hπF⟩ := hF; refine ⟨PKFregeToFregeCompiler.pkFregeToFrege πF, Nat.le_trans (hpk πF) ?_⟩
  have h2 : (A * k0 ^ k + 2) ^ 98 ≤ B ^ 98 * k0 ^ (k * 98) :=
    (Nat.pow_le_pow_left hA 98).trans (by rw [Nat.mul_pow, Nat.pow_mul])
  have h3 : πF.symbolSize ≤ (C0 * B ^ 98) * k0 ^ (k * 98) :=
    (Nat.le_trans hπF (Nat.mul_le_mul_left C0 h2)).trans_eq (Nat.mul_assoc C0 (B ^ 98) _).symm
  calc c_s * πF.symbolSize ^ 3
      ≤ c_s * ((C0 * B ^ 98) * k0 ^ (k * 98)) ^ 3 := Nat.mul_le_mul_left c_s (Nat.pow_le_pow_left h3 3)
    _ = c_s * (C0 * B ^ 98) ^ 3 * k0 ^ (k * 98 * 3) := by rw [Nat.mul_pow, ← Nat.mul_assoc, ← Nat.pow_mul]
private def bSOrd (n : Nat) : Nat := (n + 1) * (n + 1) * (170 * n + 140) + 16
private def bSRow (m n : Nat) : Nat := (m * n + 1) * (m * n + 1) * (bSOrd n + 70) + 4
private def bSPerm (m n : Nat) : Nat := 160 * (m * m * n + 1) * (m * m * n + 4) * (m * m * n + 4) * (m + 1)
private def bSEachMax (m n : Nat) : Nat :=
  m * refuteAtMostOneStepCost m (m * m * n) (bSRow m n) +
    subaddBudget m (m * m * n) + bSPerm m n + m * n * 28 + 40
private def bSOrTh (m : Nat) : Nat := 40 * (m * m + 1) * (m * m + 1) * (m * m) + 1
private def bSMax (m n : Nat) : Nat := (m + 1) * ((m + 1) * ((m + 1) * (bSOrd n + 33) + 12) + 8)
private def bSDir (m n : Nat) : Nat :=
  bSMax m n + m * (bSMax m n + m * (n * (560 * n + 400) + 24) + 180 * n + 100) + 4 * n + 40
private theorem add_nest16 {A B C D a b c d u : Nat}
    (h1 : A ≤ a) (h2 : B ≤ b) (h3 : C ≤ c) (h4 : D ≤ d) (h5 : 16 ≤ u) :
    A + (B + (2 + 1 + C + 3 + (D + 1) + 3) + 3) + 3 ≤ a + b + c + d + u := by omega
private theorem add_five_le {X Y Z : Nat} (h1 : X ≤ Y) (h2 : 5 ≤ Z) : 1 + (X + 1) + 3 ≤ Y + Z := by omega
private theorem bSOrd_le {n N : Nat} (hn : n + 1 ≤ N) (hN : 1 ≤ N) : bSOrd n ≤ 512 * N ^ 3 := by
  have h1 := (Nat.mul_le_mul (Nat.mul_le_mul hn hn) (show 170 * n + 140 ≤ 170 * N by omega)).trans_eq
    (show N * N * (170 * N) = 170 * N ^ 3 by ring)
  have : 1 ≤ N ^ 3 := Nat.pow_pos hN; dsimp only [bSOrd]; omega
private theorem bondy_pkt_poly_bounds_N {m n N : Nat} (hm : m + 1 ≤ N) (hn : n + 1 ≤ N) (hN : 2 ≤ N) :
    ((n + 1) * expandBlockStepCost m (m * m * n) (bSOrTh m) +
       (bSPerm m n + (2 + 1 + (m + 1) * ((m + 1) * ((m + 1) * (bSOrd n + 32) + 12) + 8) +
         3 + (m * bSEachMax m n + 1) + 3) + 3) + 3 ≤ 2 ^ 30 * N ^ 16) ∧
    (1 + ((2 * bSDir m n + 18 * n + 80) * (orderedPairs m).length + 1) + 3 ≤ 2 ^ 24 * N ^ 12) := by
  have hmN : m ≤ N := (by omega); have hnN : n ≤ N := (by omega); have h1 : 1 ≤ N := (by omega)
  have hpos : ∀ a, 1 ≤ N ^ a := fun a => Nat.pow_pos h1
  have hpow : ∀ a b, a ≤ b → N ^ a ≤ N ^ b := fun a b h => Nat.pow_le_pow_right h1 h; let U := 2 * N ^ 3
  have hU2 : 2 ≤ U := (by have := hpos 3; dsimp only [U]; omega); have hM : m * m * n + 4 ≤ U := by
    have h3 := (Nat.mul_le_mul (Nat.mul_le_mul hmN hmN) hnN).trans_eq (show N * N * N = N ^ 3 by ring)
    have : 4 ≤ N ^ 3 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hN 3); dsimp only [U]; omega
  have hm3U : m + 3 ≤ U := by
    have := Nat.le_self_pow (by decide : 3 ≠ 0) N
    have : 2 ≤ N ^ 3 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hN 3); dsimp only [U]; omega
  have hU4 : U ^ 4 = 16 * N ^ 12 := (by dsimp only [U]; ring)
  have hU5 : U * U ^ 4 = 32 * N ^ 15 := (by dsimp only [U]; ring); have hsOrd := bSOrd_le hn h1; constructor
  · have hsRow : bSRow m n ≤ 2 ^ 11 * N ^ 7 := by
      have ha := Nat.mul_le_mul_right N hm; rw [Nat.succ_mul] at ha; have hmn : m * n + 1 ≤ N ^ 2 := by
        have h1' := Nat.mul_le_mul_left m hnN; have h2' : N * N = N ^ 2 := (by ring); omega
      have hp := (Nat.mul_le_mul (Nat.mul_le_mul hmn hmn)
          (show bSOrd n + 70 ≤ 582 * N ^ 3 by have := hpos 3; omega)).trans_eq
        (show N ^ 2 * N ^ 2 * (582 * N ^ 3) = 582 * N ^ 7 by ring); have := hpos 7; dsimp only [bSRow]; omega
    have hRef : refuteAtMostOneStepCost m (m * m * n) (bSRow m n) ≤ 8192 * N ^ 12 := by
      have hr0 := refuteAtMostOneStepCost_le_poly (B := m) (M := m * m * n) (s := bSRow m n) hm3U (by omega) hU2
      rw [hU4] at hr0; have hr1 := hsRow.trans (Nat.mul_le_mul (by decide : 2 ^ 11 ≤ 2048) (hpow 7 12 (by decide)))
      have := hpos 12; omega
    have hsPerm12 : bSPerm m n ≤ 2560 * N ^ 12 := by
      have hp := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (show m * m * n + 1 ≤ U by omega) hM) hM)
        (show m + 1 ≤ U by omega)
      have : U * U * U * U = 16 * N ^ 12 := (by rw [← hU4]; ring)
      have h160 : bSPerm m n = 160 * ((m * m * n + 1) * (m * m * n + 4) * (m * m * n + 4) * (m + 1)) := by
        dsimp only [bSPerm]; ring
      omega
    have hsPerm16 := hsPerm12.trans (Nat.mul_le_mul (by decide : 2560 ≤ 2 ^ 12) (hpow 12 16 (by decide)))
    have hSub : subaddBudget m (m * m * n) ≤ 4096 * N ^ 12 := by
      have hsb := subaddBudget_le_poly (B := m) (M := m * m * n) hm3U (by omega) hU2; rw [hU4] at hsb; omega
    have hmEach : m * bSEachMax m n ≤ 2 ^ 15 * N ^ 16 := by
      have ha := (Nat.mul_le_mul hmN hRef).trans_eq (show N * (8192 * N ^ 12) = 8192 * N ^ 13 by ring)
      have hb := hSub.trans (Nat.mul_le_mul_left _ (hpow 12 13 (by decide)))
      have hc := hsPerm12.trans (Nat.mul_le_mul_left _ (hpow 12 13 (by decide)))
      have hd : m * n * 28 + 40 ≤ 68 * N ^ 13 := by
        have h28 := (Nat.mul_le_mul (Nat.mul_le_mul hmN hnN) (Nat.le_refl 28)).trans_eq
          (show N * N * 28 = 28 * N ^ 2 by ring); have := hpow 2 13 (by decide); have := hpos 13; omega
      have hse : bSEachMax m n ≤ 2 ^ 15 * N ^ 13 := (by dsimp only [bSEachMax]; omega)
      exact ((Nat.mul_le_mul hmN hse).trans_eq (show N * (2 ^ 15 * N ^ 13) = 2 ^ 15 * N ^ 14 by ring)).trans
        (Nat.mul_le_mul_left _ (hpow 14 16 (by decide)))
    have hMax16 : (m + 1) * ((m + 1) * ((m + 1) * (bSOrd n + 32) + 12) + 8) ≤ 2 ^ 12 * N ^ 16 :=
      (poly_sMax_le hm h1 (by have := hpos 3; omega)).trans
        (Nat.mul_le_mul (by decide : 565 ≤ 2 ^ 12) (hpow 6 16 (by decide)))
    have hExp : (n + 1) * expandBlockStepCost m (m * m * n) (bSOrTh m) ≤ 2 ^ 20 * N ^ 16 := by
      have hm2 : m * m + 1 ≤ U := by
        have h1' := Nat.mul_le_mul hmN hmN; have h2' : N * N = N ^ 2 := (by ring); have := hpow 2 3 (by decide)
        dsimp only [U]; omega
      have hU3 := (Nat.mul_le_mul (Nat.mul_le_mul hm2 hm2) (show m * m ≤ U by omega)).trans_eq
        (show U * U * U = U ^ 3 by ring)
      have hU34 : U ^ 3 ≤ U ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      have hU1 := Nat.pow_pos (show 0 < U by omega) (n := 4); have hsOr : bSOrTh m ≤ 41 * U ^ 4 := by
        have : bSOrTh m = 40 * ((m * m + 1) * (m * m + 1) * (m * m)) + 1 := (by dsimp only [bSOrTh]; ring); omega
      have hex := expandBlockStepCost_le_poly (K := m) (M := m * m * n) (s := bSOrTh m) hm3U (by omega) hU2
      have ha : U * (bSOrTh m + 600 * U ^ 4 + 20) ≤ 661 * (32 * N ^ 15) :=
        (Nat.mul_le_mul_left U (show bSOrTh m + 600 * U ^ 4 + 20 ≤ 661 * U ^ 4 by omega)).trans_eq
          (show U * (661 * U ^ 4) = 661 * (32 * N ^ 15) by rw [← hU5]; ring)
      have := hpos 15; have hstep : expandBlockStepCost m (m * m * n) (bSOrTh m) ≤ 665 * (32 * N ^ 15) := (by omega)
      exact ((Nat.mul_le_mul hn hstep).trans_eq (show N * (665 * (32 * N ^ 15)) = 21280 * N ^ 16 by ring)).trans
        (Nat.mul_le_mul_right _ (by decide))
    exact (add_nest16 hExp hsPerm16 hMax16 hmEach (Nat.le_mul_of_pos_right 16 (hpos 16))).trans
      (by rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide))
  · have hsMax : bSMax m n ≤ 2 ^ 10 * N ^ 6 :=
      (poly_sMax_le hm h1 (by have := hpos 3; omega)).trans (Nat.mul_le_mul_right _ (by decide))
    have hsCase : n * (560 * n + 400) + 24 ≤ 984 * N ^ 2 := by
      have h1' := Nat.mul_le_mul hnN (show 560 * n + 400 ≤ 960 * N by omega); have h2' : N * (960 * N) = 960 * N ^ 2 :=
        (by ring)
      exact (Nat.add_le_add (h1'.trans_eq h2') (Nat.le_mul_of_pos_right 24 (hpos 2))).trans (by rw [← Nat.add_mul])
    have hsDir : bSDir m n ≤ 2 ^ 14 * N ^ 7 := by
      have h1' := ((Nat.mul_le_mul hmN hsCase).trans_eq (show N * (984 * N ^ 2) = 984 * N ^ 3 by ring)).trans
        (Nat.mul_le_mul_left 984 (hpow 3 6 (by decide)))
      have hn6 := hnN.trans (Nat.le_self_pow (by decide : 6 ≠ 0) N); have := hpos 6
      have hin : bSMax m n + m * (n * (560 * n + 400) + 24) + 180 * n + 100 ≤ 2300 * N ^ 6 := (by omega)
      have hmid := (Nat.mul_le_mul hmN hin).trans_eq (show N * (2300 * N ^ 6) = 2300 * N ^ 7 by ring)
      have hMax7 := hsMax.trans (Nat.mul_le_mul_left (2 ^ 10) (hpow 6 7 (by decide)))
      have hn7 := hnN.trans (Nat.le_self_pow (by decide : 7 ≠ 0) N); have := hpos 7; dsimp only [bSDir]; omega
    have hP2 : (orderedPairs m).length ≤ N ^ 2 :=
      (orderedPairs_length_le m).trans ((Nat.mul_le_mul hmN hmN).trans_eq (by ring))
    have hn7 := hnN.trans (Nat.le_self_pow (by decide : 7 ≠ 0) N); have := hpos 7
    have hIn : 2 * bSDir m n + 18 * n + 80 ≤ 2 ^ 16 * N ^ 7 := (by omega)
    have hProd : (2 * bSDir m n + 18 * n + 80) * (orderedPairs m).length ≤ 2 ^ 16 * N ^ 12 := by
      rw [Nat.mul_comm]
      exact ((Nat.mul_le_mul hP2 hIn).trans_eq (show N ^ 2 * (2 ^ 16 * N ^ 7) = 2 ^ 16 * N ^ 9 by ring)).trans
        (Nat.mul_le_mul_left _ (hpow 9 12 (by decide)))
    exact (add_five_le hProd (Nat.le_mul_of_pos_right 5 (hpos 12))).trans
      (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide))
/-- Combined polynomial step-bound proofs for `bondy_pkt_upper_bound` and `bondy_pkt_lower_bound`. -/
private theorem bondy_pkt_poly_bounds (m n : Nat) :
    (let sOrd := (n + 1) * (n + 1) * (170 * n + 140) + 16
     let sRow := (m * n + 1) * (m * n + 1) * (sOrd + 70) + 4
     let sPerm := 160 * (m * m * n + 1) * (m * m * n + 4) * (m * m * n + 4) * (m + 1)
     let sEachMax := m * refuteAtMostOneStepCost m (m * m * n) sRow +
       subaddBudget m (m * m * n) + sPerm + m * n * 28 + 40
     let sOrTh := 40 * (m * m + 1) * (m * m + 1) * (m * m) + 1; (n + 1) * expandBlockStepCost m (m * m * n) sOrTh +
       (sPerm + (2 + 1 + (m + 1) * ((m + 1) * ((m + 1) * (sOrd + 32) + 12) + 8) + 3 + (m * sEachMax + 1) + 3) + 3) +
       3 ≤ 2 ^ 30 * (m + n + 2) ^ 16) ∧
    (let sOrd := (n + 1) * (n + 1) * (170 * n + 140) + 16
     let sMax := (m + 1) * ((m + 1) * ((m + 1) * (sOrd + 33) + 12) + 8); let sCase := 560 * n + 400
     let sDir := sMax + m * (sMax + m * (n * sCase + 24) + 180 * n + 100) + 4 * n + 40
     1 + ((2 * sDir + 18 * n + 80) * (orderedPairs m).length + 1) + 3 ≤ 2 ^ 24 * (m + n + 2) ^ 12) :=
  bondy_pkt_poly_bounds_N (by omega) (by omega) (by omega)
/-- **Bondy Upper Bound in `PKT`:** For `1 ≤ m`, `Th_m ((List.finRange n).map (bCoord m)) ⇒` is
derivable at depth `≤ 10` in explicit polynomial steps. -/
theorem bondy_pkt_upper_bound {m n d w : Nat} {avail : List (PKTSequent (bondyNumVars m n))}
    (hm : 1 ≤ m) (hd : 10 ≤ d) (hw : 16 * (m * m * n + m + 2) * ((m + 2) * (2 * (n * (2 * n + 4) + 1) + 4)) + 200 ≤ w) :
    ∃ K : Nat, K ≤ 2 ^ 30 * (m + n + 2) ^ 16 ∧
      PKTDerives (bondyCNF m n) avail d w ⟨[.th m ((List.finRange n).map (bCoord m))], []⟩ K := by
  let S := n * (2 * n + 4) + 1; let E := (m + 2) * (2 * S + 4)
  have hEdgeD : ∀ (i j : Fin m) (c : Fin n), (bEdge i j c).depth ≤ 6 := depth_bEdge_le
  have hEdgeS : ∀ (i j : Fin m) (c : Fin n), (bEdge i j c).size ≤ E := size_bEdge_le
  have hLtD : ∀ a b : Fin m, (bLexLt n a b).depth ≤ 2 := depth_bLexLt_le n
  have hLtS : ∀ a b : Fin m, (bLexLt n a b).size ≤ S := size_bLexLt_le n
  have hSuccD : ∀ a b : Fin m, (bLexSucc n a b).depth ≤ 5 := depth_bLexSucc_le n
  have hSuccE : ∀ {x : Nat}, x ≤ (m + 1) * (2 * S + 4) + 4 → x ≤ E := fun hx => by
    have : (m + 2) * (2 * S + 4) = (m + 1) * (2 * S + 4) + (2 * S + 4) := Nat.succ_mul _ _
    dsimp only [E, S] at *; omega
  have hSuccS : ∀ a b : Fin m, (bLexSucc n a b).size ≤ E := fun a b =>
    hSuccE (Nat.le_trans (size_bLexSucc_le n a b) (by dsimp only [S]; omega))
  have hAtD : ∀ (a b : Fin m) (c : Fin n), (bLexLtAt a b c).depth ≤ 1 := depth_bLexLtAt_le
  have hAtS : ∀ (a b : Fin m) (c : Fin n), (bLexLtAt a b c).size ≤ E := fun a b c => by
    have := size_bLexLtAt_le a b c; have h2 : 2 * n + 4 ≤ 2 * S + 4 := by
      cases n with
      | zero => dsimp only [S]; omega
      | succ n' =>
          have : 1 * (2 * (n' + 1) + 4) ≤ (n' + 1) * (2 * (n' + 1) + 4) := Nat.mul_le_mul_right _ (Nat.succ_pos n')
          dsimp only [S]; omega
    have : 2 * S + 4 ≤ (m + 2) * (2 * S + 4) := Nat.le_mul_of_pos_left _ (by omega); dsimp only [E]; omega
  have hS_le_E : S ≤ E := by have := Nat.le_mul_of_pos_left (2 * S + 4) (show 0 < m + 2 by omega); dsimp only [E]; omega
  have hw' : 16 * ((m * m * n + m + 2) * E) + 200 ≤ w := by dsimp only [E, S]; rw [← Nat.mul_assoc]; exact hw
  have hE1 : 1 * E ≤ (m * m * n + m + 2) * E := Nat.mul_le_mul_right E (by omega)
  have hE0 : m * m * n * E ≤ (m * m * n + m + 2) * E := Nat.mul_le_mul_right E (by omega)
  have hmE_le : m * E ≤ (m * m * n + m + 2) * E := Nat.mul_le_mul_right E (by omega)
  have hm_le_E : m ≤ E := by have := Nat.mul_le_mul_left (m + 2) (show 1 ≤ 2 * S + 4 by omega); dsimp only [E]; omega
  have hn_le_E : n ≤ E := by
    have : n * 1 ≤ n * (2 * n + 4) := Nat.mul_le_mul_left n (by omega)
    have : 2 * S + 4 ≤ (m + 2) * (2 * S + 4) := Nat.le_mul_of_pos_left _ (by omega); dsimp only [E, S] at *; omega
  obtain ⟨hirr, hasym, htrans, htrich⟩ :=
    bondy_lexLt_order_laws (m := m) (n := n) (avail := avail) (d := d) (w := w) (by omega) (by omega)
  let sOrd := (n + 1) * (n + 1) * (170 * n + 140) + 16
  have hRowLen : ∀ i : Fin m, (bRowEdges n i).length = m * n := fun i => by
    dsimp only [bRowEdges]; simp [List.length_flatMap]
  have hAllRowLen : ((List.finRange m).flatMap (bRowEdges n)).length = m * m * n := by
    simp [List.length_flatMap, hRowLen, Nat.mul_assoc]
  have hAllRowD : PKTFormula.depth.maxDepth ((List.finRange m).flatMap (bRowEdges n)) ≤ 6 := by
    rw [PKTFormula.maxDepth_le_iff]; intro f hf
    simp only [bRowEdges, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hf
    rcases hf with ⟨i, j, c, rfl⟩; exact hEdgeD i j c
  have hAllRowS : PKTFormula.size.sumSize ((List.finRange m).flatMap (bRowEdges n)) ≤ m * m * n * E := by
    have := sumSize_le_of_forall E ((List.finRange m).flatMap (bRowEdges n)) fun f hf => by
      simp only [bRowEdges, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hf
      rcases hf with ⟨i, j, c, rfl⟩; exact hEdgeS i j c
    rwa [hAllRowLen] at this
  have hCoordLen : ∀ c : Fin n, (bCoordEdges m c).length = m * m := fun c => by
    dsimp only [bCoordEdges]; simp [List.length_flatMap]
  have hAllCoordLen : ((List.finRange n).flatMap (bCoordEdges m)).length = m * m * n := by
    rw [(bCoordEdges_flatMap_perm m n).length_eq, hAllRowLen]
  have hAllCoordS : PKTFormula.size.sumSize ((List.finRange n).flatMap (bCoordEdges m)) ≤ m * m * n * E := by
    rw [PKTFormula.sumSize_perm (bCoordEdges_flatMap_perm m n)]; exact hAllRowS
  have hAllCoordD : PKTFormula.depth.maxDepth ((List.finRange n).flatMap (bCoordEdges m)) ≤ 6 := by
    rw [maxDepth_perm (bCoordEdges_flatMap_perm m n)]; exact hAllRowD
  have extEdgeLt : ∀ (i j : Fin m) (c : Fin n),
      PKTDerives (bondyCNF m n) avail d w ⟨[bEdge i j c], [bLexLt n i j]⟩ 5 := fun i j c => by
    have h1 : PKTDerives (bondyCNF m n) avail d w ⟨[bLexSucc n i j], [bLexLt n i j]⟩ 3 :=
      pkt_andL_mem (gs := bLexLt n i j :: (List.finRange m).map fun k => .orList [.neg (bLexLt n i k),
        .neg (bLexLt n k j)]) List.mem_cons_self (PKTDerives.ax (bLexLt n i j) (by simp) (by simp)
          (by have := hLtD i j; pkt_depth) (by have := hLtS i j; pkt_size))
        (by have := hSuccD i j; simp only [bLexSucc, PKTFormula.depth, PKTFormula.depth.maxDepth] at this; pkt_depth)
        (by have := hSuccS i j; simp only [bLexSucc, PKTFormula.size, PKTFormula.size.sumSize] at this
            have := hLtS i j; pkt_size)
    exact (pkt_andL_mem (gs := [bLexSucc n i j, bLexLtAt i j c]) List.mem_cons_self h1
      (by have := hEdgeD i j c; simp only [bEdge, PKTFormula.depth, PKTFormula.depth.maxDepth] at this
          have := hLtD i j; pkt_depth)
      (by have := hEdgeS i j c; simp only [bEdge, PKTFormula.size, PKTFormula.size.sumSize] at this
          have := hLtS i j; pkt_size)).steps_le (by omega)
  have extEdgeNoMid : ∀ (i j k : Fin m) (c : Fin n),
      PKTDerives (bondyCNF m n) avail d w ⟨[bLexLt n i k, bLexLt n k j, bEdge i j c], []⟩ 14 := fun i j k c => by
    have hsc := pkt_isMaxIn_elim (cnf := bondyCNF m n) (avail := avail) (d := d) (w := w) (fun a b => bLexLt n b a)
      (bLexLt n i) (List.finRange m) j k (List.mem_finRange k) (Nat.le_trans (hSuccD i j) (by omega))
      (by have := hLtD i k; omega) (by have := hLtD k j; omega)
      (by have := hSuccS i j; have := hLtS i k; have := hLtS k j; dsimp only [isMaxIn, bLexSucc] at *; omega)
    have hsc' : PKTDerives (bondyCNF m n) avail d w ⟨[bLexSucc n i j, bLexLt n i k, bLexLt n k j], []⟩ 11 :=
      pkt_struct' hsc (Γ := [bLexSucc n i j, bLexLt n i k, bLexLt n k j]) (Δ := [])
        (hd := by have := hSuccD i j; have := hLtD i k; have := hLtD k j; pkt_depth)
        (hw := by have := hSuccS i j; have := hLtS i k; have := hLtS k j; pkt_size)
    have hed : PKTDerives (bondyCNF m n) avail d w ⟨[bEdge i j c, bLexLt n i k, bLexLt n k j], []⟩ 12 :=
      pkt_andL_mem (gs := [bLexSucc n i j, bLexLtAt i j c]) List.mem_cons_self hsc'
        (by have := hEdgeD i j c; simp only [bEdge, PKTFormula.depth, PKTFormula.depth.maxDepth] at this
            have := hLtD i k; have := hLtD k j; pkt_depth)
        (by have := hEdgeS i j c; simp only [bEdge, PKTFormula.size, PKTFormula.size.sumSize] at this
            have := hLtS i k; have := hLtS k j; pkt_size)
    exact (pkt_struct' hed (Γ := [bLexLt n i k, bLexLt n k j, bEdge i j c]) (Δ := [])
      (hd := by have := hEdgeD i j c; have := hLtD i k; have := hLtD k j; pkt_depth)
      (hw := by have := hEdgeS i j c; have := hLtS i k; have := hLtS k j; pkt_size)).steps_le (by omega)
  have hRowPair : ∀ (i j₁ j₂ : Fin m) (c₁ c₂ : Fin n), (j₁ ≠ j₂ ∨ c₁ ≠ c₂) →
      PKTDerives (bondyCNF m n) avail d w ⟨[bEdge i j₁ c₁, bEdge i j₂ c₂], []⟩ (sOrd + 60) := by
    intro i j₁ j₂ c₁ c₂ hne
    have := hEdgeD i j₁ c₁; have := hEdgeD i j₂ c₂; have := hEdgeS i j₁ c₁; have := hEdgeS i j₂ c₂
    by_cases hj : j₁ = j₂
    · subst hj; have hcne : c₁ ≠ c₂ := hne.resolve_left (not_not.mpr rfl)
      have hAtConf : ∀ (cₐ c_b : Fin n), cₐ.val < c_b.val →
          PKTDerives (bondyCNF m n) avail d w ⟨[bLexLtAt i j₁ cₐ, bLexLtAt i j₁ c_b], []⟩ 55 := fun cₐ c_b hlt => by
        have := hAtD i j₁ cₐ; have := hAtD i j₁ c_b; have := hAtS i j₁ cₐ; have := hAtS i j₁ c_b
        have := depth_bDiff i j₁ cₐ; have := size_bDiff i j₁ cₐ
        exact (pkt_cut' (bDiff i j₁ cₐ) (bondy_lexLtAt_imp_diff (by omega) (by omega) i j₁ cₐ)
          (bondy_lexLtAt_extPre (by omega) (by omega) i j₁ c_b cₐ hlt)
          (Γ := [bLexLtAt i j₁ cₐ, bLexLtAt i j₁ c_b]) (Δ := [])).steps_le (by omega)
      have := hAtD i j₁ c₁; have := hAtD i j₁ c₂; have := hAtS i j₁ c₁; have := hAtS i j₁ c₂
      have hAtBoth : PKTDerives (bondyCNF m n) avail d w ⟨[bLexLtAt i j₁ c₁, bLexLtAt i j₁ c₂], []⟩ 56 := by
        rcases Nat.lt_or_gt_of_ne (fun h => hcne (Fin.ext h)) with hlt | hgt
        · exact (hAtConf c₁ c₂ hlt).steps_le (by omega)
        · exact pkt_struct' (hAtConf c₂ c₁ hgt) (Γ := [bLexLtAt i j₁ c₁, bLexLtAt i j₁ c₂]) (Δ := [])
      have h1 := pkt_andL_mem (gs := [bLexSucc n i j₁, bLexLtAt i j₁ c₁]) (List.mem_cons_of_mem _ List.mem_cons_self)
        hAtBoth (by have := hEdgeD i j₁ c₁; simp only [bEdge, PKTFormula.depth, PKTFormula.depth.maxDepth] at this
                    pkt_depth)
        (by have := hEdgeS i j₁ c₁; simp only [bEdge, PKTFormula.size, PKTFormula.size.sumSize] at this; pkt_size)
      have h2 := pkt_andL_mem (gs := [bLexSucc n i j₁, bLexLtAt i j₁ c₂]) (List.mem_cons_of_mem _ List.mem_cons_self)
        (pkt_struct' h1 (Γ := [bLexLtAt i j₁ c₂, bEdge i j₁ c₁]) (Δ := []))
        (by have := hEdgeD i j₁ c₂; simp only [bEdge, PKTFormula.depth, PKTFormula.depth.maxDepth] at this; pkt_depth)
        (by have := hEdgeS i j₁ c₂; simp only [bEdge, PKTFormula.size, PKTFormula.size.sumSize] at this; pkt_size)
      exact (pkt_struct' h2 (Γ := [bEdge i j₁ c₁, bEdge i j₁ c₂]) (Δ := [])).steps_le (by omega)
    · have := hLtD i j₁; have := hLtD i j₂; have := hLtD j₁ j₂; have := hLtD j₂ j₁
      have := hLtS i j₁; have := hLtS i j₂; have := hLtS j₁ j₂; have := hLtS j₂ j₁
      have hc1 := pkt_cut' (bLexLt n i j₁) (extEdgeLt i j₁ c₁) (extEdgeNoMid i j₂ j₁ c₂)
        (Γ := [bLexLt n j₁ j₂, bEdge i j₁ c₁, bEdge i j₂ c₂]) (Δ := [])
      have hc2 := pkt_cut' (bLexLt n i j₂) (extEdgeLt i j₂ c₂) (extEdgeNoMid i j₁ j₂ c₁)
        (Γ := [bLexLt n j₂ j₁, bEdge i j₁ c₁, bEdge i j₂ c₂]) (Δ := [])
      have hcut1 := pkt_cut' (bLexLt n j₁ j₂) (htrich j₁ j₂ hj) hc1 (Γ := [bEdge i j₁ c₁, bEdge i j₂ c₂])
        (Δ := [bLexLt n j₂ j₁])
      exact (pkt_cut' (bLexLt n j₂ j₁) hcut1 hc2 (Γ := [bEdge i j₁ c₁, bEdge i j₂ c₂]) (Δ := [])).steps_le (by
        have h1 := Nat.mul_le_mul_left (n + 1) (Nat.le_trans (show 20 * n + 140 ≤ 1 * (170 * n + 140) by omega)
          (Nat.mul_le_mul_right (170 * n + 140) (show 1 ≤ n + 1 by omega)))
        rw [← Nat.mul_assoc] at h1; dsimp only [sOrd]; omega)
  have hRowTh2 : ∀ i : Fin m, PKTDerives (bondyCNF m n) avail d w ⟨[.th 2 (bRowEdges n i)], []⟩
      ((m * n + 1) * (m * n + 1) * (sOrd + 70) + 4) := fun i => by
    let pairs := (List.finRange m).flatMap fun j => (List.finRange n).map fun c => (j, c)
    have hRowEq : bRowEdges n i = pairs.map fun p => bEdge i p.1 p.2 := by
      dsimp only [bRowEdges, pairs]; induction (List.finRange m) with
      | nil => rfl | cons j rs ih => simp [List.map_append, List.map_map, Function.comp_def, ih]
    have hPairsLen : pairs.length = m * n := by dsimp only [pairs]; simp [List.length_flatMap]
    have hPairsNd : pairs.Nodup := by
      dsimp only [pairs]; rw [List.nodup_flatMap]
      refine ⟨fun j _ => (List.nodup_finRange n).map (fun _ _ h => (Prod.mk.inj h).2), (List.nodup_finRange m).imp
        fun {j₁ j₂} hne _ h1 h2 => ?_⟩
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; obtain ⟨_, _, hEq⟩ := List.mem_map.mp h2
      exact hne (Prod.mk.inj hEq).1.symm
    rw [hRowEq]; have hRef := pkt_th2_refute_of_pairwise (cnf := bondyCNF m n) (avail := avail) (d := d) (w := w)
      (s := sOrd + 60) (pairs.map fun p => bEdge i p.1 p.2) (fun p q hp hq hpq => by
        simp only [List.length_map] at hp hq
        have hne_p : pairs[p] ≠ pairs[q] := fun h => Nat.ne_of_lt hpq ((List.Nodup.getElem_inj_iff hPairsNd).mp h)
        have hne_or : pairs[p].1 ≠ pairs[q].1 ∨ pairs[p].2 ≠ pairs[q].2 :=
          if h1 : pairs[p].1 = pairs[q].1 then Or.inr fun h2 => hne_p (Prod.ext h1 h2) else Or.inl h1
        simpa [List.getElem_map] using hRowPair i pairs[p].1 pairs[q].1 pairs[p].2 pairs[q].2 hne_or)
      (by rw [← hRowEq]; exact Nat.le_trans (Nat.add_le_add_right (maxDepth_le_of_subset _ _ fun x hx =>
        List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hx⟩) 1) (by omega)) (by
        rw [← hRowEq]; have hs : PKTFormula.size.sumSize (bRowEdges n i) ≤ PKTFormula.size.sumSize
            ((List.finRange m).flatMap (bRowEdges n)) := by
          have hpf := List.Perm.flatMap_right (bRowEdges n) (List.perm_cons_erase (List.mem_finRange i))
          rw [PKTFormula.sumSize_perm hpf, List.flatMap_cons, PKTFormula.sumSize_append]; omega
        omega)
    refine hRef.steps_le ?_; simp only [List.length_map, hPairsLen]
    have ha : m * n * (sOrd + 60 + 4) + 5 ≤ (m * n + 1) * (sOrd + 70) := calc
      m * n * (sOrd + 60 + 4) + 5 ≤ m * n * (sOrd + 70) + (sOrd + 70) :=
        Nat.add_le_add (Nat.mul_le_mul_left (m * n) (by omega)) (by omega)
      _ = (m * n + 1) * (sOrd + 70) := (Nat.succ_mul (m * n) (sOrd + 70)).symm
    exact ((Nat.add_le_add (Nat.mul_le_mul (Nat.le_succ _) ha) (by decide)).trans_eq
      (congrArg (· + 4) (Nat.mul_assoc _ _ _).symm))
  let inAll : Fin m → PKTFormula (bondyNumVars m n) := fun _ => .const true
  have hInAllD : ∀ k, (inAll k).depth = 0 := fun _ => rfl; have hInAllS : ∀ k, (inAll k).size = 1 := fun _ => rfl
  have hMdIn := maxDepth_map_le 0 inAll (List.finRange m) fun _ _ => Nat.le_refl 0
  have hSsIn : PKTFormula.size.sumSize ((List.finRange m).map inAll) ≤ m := by
    have := sumSize_map_le 1 inAll (List.finRange m) fun _ _ => Nat.le_refl 1
    rw [List.length_finRange, Nat.mul_one] at this; exact this
  have hMdMax := maxDepth_map_le 4 (isMaxIn (bLexLt n) inAll (List.finRange m)) (List.finRange m) fun x _ =>
    depth_isMaxIn_le (D := 2) (bLexLt n) inAll (List.finRange m) x (fun k => by rw [hInAllD k]; omega) hLtD
  have hSsMax : PKTFormula.size.sumSize ((List.finRange m).map (isMaxIn (bLexLt n) inAll (List.finRange m))) ≤
      m * E := by
    have := sumSize_map_le E (isMaxIn (bLexLt n) inAll (List.finRange m)) (List.finRange m) fun x _ => by
      have hsz := size_isMaxIn_le (bLexLt n) inAll (List.finRange m) x
        (fun k => by rw [hInAllS k]; dsimp only [S]; omega) hLtS
      rw [List.length_finRange] at hsz; exact hSuccE (Nat.le_trans hsz (by omega))
    rwa [List.length_finRange] at this
  have hHasMax := pkt_finite_order_has_max (cnf := bondyCNF m n) (avail := avail) (d := d) (w := w) (D := 2) (S := S)
    (s := sOrd) (bLexLt n) inAll (fun k => ⟨by rw [hInAllD k]; omega, by rw [hInAllS k]; dsimp only [S]; omega⟩)
    (fun a b => ⟨hLtD a b, hLtS a b⟩) (fun a => (hirr a).steps_le (by
      have := Nat.mul_le_mul_right (170 * n + 140) (Nat.mul_pos (show 0 < n + 1 by omega) (show 0 < n + 1 by omega))
      dsimp only [sOrd]; omega))
    (fun a b => (hasym a b).steps_le (by
      have := Nat.mul_le_mul_left ((n + 1) * (n + 1)) (show 52 ≤ 170 * n + 140 by omega); dsimp only [sOrd]; omega))
    (fun a b c => (htrans a b c).steps_le (by dsimp only [sOrd]; omega)) (fun a b hne => (htrich a b hne).steps_le (by
      have h1 := Nat.mul_le_mul_left (n + 1) (Nat.le_trans (show 20 * n + 140 ≤ 1 * (170 * n + 140) by omega)
        (Nat.mul_le_mul_right (170 * n + 140) (show 1 ≤ n + 1 by omega)))
      rw [← Nat.mul_assoc] at h1; dsimp only [sOrd]; omega))
    (List.finRange m) (by omega) (by
      rw [List.length_finRange]; have h1 := hSuccE (Nat.le_refl ((m + 1) * (2 * S + 4) + 4))
      have h2 := Nat.mul_le_mul_left (m + 1) h1
      have h3 := Nat.mul_le_mul_right E (show m + 1 ≤ m * m * n + m + 2 by omega); rw [Nat.mul_assoc]; omega)
  have hExMax := pkt_cut' (.orList ((List.finRange m).map inAll))
    (PKTDerives.orR_mem (gs := (List.finRange m).map inAll) (List.mem_map.mpr ⟨⟨0, hm⟩, List.mem_finRange _, rfl⟩)
      (PKTDerives.constTrueR (Γ := []) (Δ := [.const true]) List.mem_cons_self (by pkt_depth) (by pkt_size))
      (by pkt_depth) (by pkt_size)) hHasMax (Γ := [])
      (Δ := [.orList ((List.finRange m).map (isMaxIn (bLexLt n) inAll (List.finRange m)))])
  let allRowEdges := (List.finRange m).flatMap (bRowEdges n)
  have hAllRowLen' : allRowEdges.length = m * m * n := hAllRowLen
  have hAllRowD' : PKTFormula.depth.maxDepth allRowEdges ≤ 6 := hAllRowD
  have hAllRowS' : PKTFormula.size.sumSize allRowEdges ≤ m * m * n * E := hAllRowS
  let sRow := (m * n + 1) * (m * n + 1) * (sOrd + 70) + 4
  let sPerm := 160 * (m * m * n + 1) * (m * m * n + 4) * (m * m * n + 4) * (m + 1)
  let sEachMax := m * refuteAtMostOneStepCost m (m * m * n) sRow + subaddBudget m (m * m * n) + sPerm + m * n * 28 + 40
  have hFromMax : ∀ imax : Fin m, PKTDerives (bondyCNF m n) avail d w ⟨[isMaxIn (bLexLt n) inAll
      (List.finRange m) imax, .th m allRowEdges], []⟩ sEachMax := by
    intro imax; let H := isMaxIn (bLexLt n) inAll (List.finRange m) imax
    have hHD : H.depth ≤ 4 := depth_isMaxIn_le (D := 2) (bLexLt n) inAll (List.finRange m) imax
      (fun k => by rw [hInAllD k]; omega) hLtD
    have hHS : H.size ≤ E := by
      have hsz := size_isMaxIn_le (bLexLt n) inAll (List.finRange m) imax
        (fun k => by rw [hInAllS k]; dsimp only [S]; omega) hLtS
      rw [List.length_finRange] at hsz; exact hSuccE (Nat.le_trans hsz (by omega))
    have hHD' : (isMaxIn (bLexLt n) inAll (List.finRange m) imax).depth ≤ 4 := hHD
    have hHS' : (isMaxIn (bLexLt n) inAll (List.finRange m) imax).size ≤ E := hHS; have hRowImaxD := Nat.le_trans
      (maxDepth_le_of_subset _ allRowEdges fun x hx => List.mem_flatMap.mpr ⟨imax, List.mem_finRange imax, hx⟩) hAllRowD
    have hRowImaxS : PKTFormula.size.sumSize (bRowEdges n imax) ≤ m * m * n * E := by
      have hp := List.Perm.flatMap_right (bRowEdges n) (List.perm_cons_erase (List.mem_finRange imax))
      have hss : PKTFormula.size.sumSize (bRowEdges n imax) ≤ PKTFormula.size.sumSize allRowEdges := by
        change _ ≤ PKTFormula.size.sumSize ((List.finRange m).flatMap (bRowEdges n))
        rw [PKTFormula.sumSize_perm hp, List.flatMap_cons, PKTFormula.sumSize_append]; omega
      exact Nat.le_trans hss hAllRowS
    have hZero : PKTDerives (bondyCNF m n) avail d w ⟨[.th 1 (bRowEdges n imax), H], []⟩ (m * n * 27 + 2) := by
      have hRef := pkt_th1_elim (cnf := bondyCNF m n) (avail := avail) (d := d) (w := w) (Γ := [H]) (Δ := []) (s := 25)
        (bRowEdges n imax) (fun f hf => by
          simp only [bRowEdges, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hf
          rcases hf with ⟨j, c, rfl⟩
          have := hLtD imax j; have := hLtS imax j; have := hEdgeD imax j c; have := hEdgeS imax j c
          have := hInAllD j; have := hInAllS j
          have hEl : PKTDerives (bondyCNF m n) avail d w ⟨[inAll j, bLexLt n imax j, H], []⟩ 10 :=
            pkt_isMaxIn_elim (bLexLt n) inAll (List.finRange m) imax j (List.mem_finRange j)
              (Nat.le_trans hHD' (by omega)) (by omega) (by omega) (by omega)
          have hH_lt := pkt_cut' (inAll j) (PKTDerives.constTrueR (Γ := []) (Δ := [.const true]) List.mem_cons_self
            (by pkt_depth) (by pkt_size)) hEl (Γ := [H, bLexLt n imax j]) (Δ := [])
            (hφd := by rw [hInAllD j]; omega) (hd := by pkt_depth) (hw := by pkt_size)
          exact (pkt_cut' (bLexLt n imax j) (extEdgeLt imax j c) hH_lt (Γ := [bEdge imax j c, H]) (Δ := [])
            (hd := by pkt_depth) (hw := by pkt_size)).steps_le (by omega)) (by pkt_depth) (by pkt_size)
      rwa [hRowLen imax] at hRef
    let restRows := (List.finRange m).erase imax
    have hPermRows : (imax :: restRows).Perm (List.finRange m) := (List.perm_cons_erase (List.mem_finRange imax)).symm
    have hRestLen : restRows.length = m - 1 := by
      have := hPermRows.length_eq; simp only [List.length_cons, List.length_finRange] at this; omega
    have hPermFlat : allRowEdges.Perm (bRowEdges n imax ++ restRows.flatMap (bRowEdges n)) := by
      simpa only [allRowEdges, List.flatMap_cons] using (List.Perm.flatMap_right (bRowEdges n) hPermRows).symm
    have hPd : max (PKTFormula.depth.maxDepth (bRowEdges n imax)) (PKTFormula.depth.maxDepth (restRows.flatMap
      (bRowEdges n))) ≤ 6 := by rw [← PKTFormula.maxDepth_append, ← maxDepth_perm hPermFlat]; exact hAllRowD
    have hRestD := (Nat.max_le.mp hPd).2
    have hPs : PKTFormula.size.sumSize (bRowEdges n imax) + PKTFormula.size.sumSize (restRows.flatMap
      (bRowEdges n)) ≤ m * m * n * E := by
      rw [← PKTFormula.sumSize_append, ← PKTFormula.sumSize_perm hPermFlat]; exact hAllRowS
    have hRestS : PKTFormula.size.sumSize (restRows.flatMap (bRowEdges n)) ≤ m * m * n * E := (by omega)
    have hLenSplit : (bRowEdges n imax).length + (restRows.flatMap (bRowEdges n)).length = m * m * n := by
      rw [← List.length_append, ← hPermFlat.length_eq]; exact hAllRowLen
    have hRestRef := pkt_th_refute_atMostOne (cnf := bondyCNF m n) (avail := avail) (d := d) (w := w) m (m * m * n) sRow
      (restRows.map (bRowEdges n)) (by simp [hRestLen]) (by rw [← flatMap_eq_flatten_map]; omega)
      (fun b hb => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb; exact hRowTh2 i)
      (by rw [← flatMap_eq_flatten_map]; omega) (by rw [← flatMap_eq_flatten_map]; omega)
    rw [List.length_map, ← flatMap_eq_flatten_map, hRestLen, show m - 1 + 1 = m by omega] at hRestRef
    have hSub := pkt_subadd_ub (cnf := bondyCNF m n) (avail := avail) (d := d) (w := w) m (m * m * n) 0 (m - 1)
      (bRowEdges n imax) (restRows.flatMap (bRowEdges n)) (by omega) (by omega)
      (by rw [PKTFormula.maxDepth_append]; exact Nat.le_trans (Nat.add_le_add_right hPd 1) (by omega))
      (by rw [PKTFormula.sumSize_append]; omega)
    rw [Nat.zero_add, show m - 1 + 1 = m by omega] at hSub
    have hPerm0 := pkt_th_of_perm (cnf := bondyCNF m n) (avail := avail) (d := d) (w := w) m hPermFlat
      (by omega) (by omega); rw [hAllRowLen'] at hPerm0
    have h1 := pkt_cut' (.th m (bRowEdges n imax ++ restRows.flatMap (bRowEdges n))) hPerm0 hSub
      (Γ := [.th m allRowEdges]) (Δ := [.th 1 (bRowEdges n imax), .th m (restRows.flatMap (bRowEdges n))])
      (hφd := by rw [PKTFormula.depth, PKTFormula.maxDepth_append, Nat.add_comm]; exact Nat.le_trans (by omega) hd)
      (hd := by pkt_depth)
      (hw := by simp only [PKTSequent.size, PKTFormula.size, PKTFormula.size.sumSize, PKTFormula.sumSize_append]; omega)
    have h2 := pkt_cut' (.th m (restRows.flatMap (bRowEdges n))) h1 hRestRef (Γ := [.th m allRowEdges])
      (Δ := [.th 1 (bRowEdges n imax)]) (hφd := by pkt_depth) (hd := by pkt_depth) (hw := by pkt_size)
    have hFin := pkt_cut' (.th 1 (bRowEdges n imax)) h2 hZero (Γ := [H, .th m allRowEdges]) (Δ := [])
      (hφd := by pkt_depth) (hd := by pkt_depth) (hw := by pkt_size)
    refine hFin.steps_le ?_
    have h1 := Nat.mul_le_mul_right (refuteAtMostOneStepCost m (m * m * n) sRow) (show m - 1 ≤ m by omega)
    dsimp only [sEachMax, sPerm]; omega
  have hME : m * E + m * m * n * E ≤ (m * m * n + m + 2) * E :=
    (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right E (by omega))
  have hOrMax : PKTDerives (bondyCNF m n) avail d w ⟨[.orList ((List.finRange m).map (isMaxIn (bLexLt n) inAll
      (List.finRange m))), .th m allRowEdges], []⟩ (m * sEachMax + 1) := by
    refine PKTDerives.orL _ ?_ (by pkt_depth) (by pkt_size); rw [List.map_map]
    exact (PKTDerivesL.of_forall_mem (List.finRange m) (fun imax => ⟨[isMaxIn (bLexLt n) inAll (List.finRange m) imax,
      .th m allRowEdges], []⟩) sEachMax (fun imax _ => hFromMax imax)).steps_le (by simp [Nat.mul_comm])
  have hRefRows := pkt_cut' (.orList ((List.finRange m).map (isMaxIn (bLexLt n) inAll (List.finRange m))))
    hExMax hOrMax (Γ := [.th m allRowEdges]) (Δ := []) (hw := by pkt_size)
  have hPermCoord := pkt_th_of_perm (cnf := bondyCNF m n) (avail := avail) (d := d) (w := w) m
    (bCoordEdges_flatMap_perm m n) (by omega) (by omega)
  have hRefCoordFlat := pkt_cut' (.th m allRowEdges) hPermCoord hRefRows
    (Γ := [.th m ((List.finRange n).flatMap (bCoordEdges m))]) (Δ := []) (hφd := by pkt_depth) (hd := by pkt_depth)
    (hw := by pkt_size)
  let sOrTh := 40 * (m * m + 1) * (m * m + 1) * (m * m) + 1
  have hCoordSumS : PKTFormula.size.sumSize ((List.finRange n).map (bCoord m)) ≤ m * m * n * E + n := by
    have haux : ∀ cs : List (Fin n), PKTFormula.size.sumSize (cs.map (bCoord m)) =
        PKTFormula.size.sumSize (cs.flatMap (bCoordEdges m)) + cs.length := fun cs => by
      induction cs with | nil => simp [PKTFormula.size.sumSize] | cons c rs ih =>
        simp only [List.map_cons, List.flatMap_cons, PKTFormula.size.sumSize, bCoord, PKTFormula.size,
          PKTFormula.sumSize_append, List.length_cons, ih]; omega
    rw [haux, List.length_finRange]; omega
  have hCoordMaxD := maxDepth_map_le 7 (bCoord m) (List.finRange n) fun c _ => depth_bCoord_le m c
  have hEplus : m * m * n * E + E ≤ (m * m * n + m + 2) * E := by
    have : (m * m * n + 1) * E = m * m * n * E + E := (by ring)
    have := Nat.mul_le_mul_right E (show m * m * n + 1 ≤ m * m * n + m + 2 by omega); omega
  have hExpRow := pkt_impRow_expand_blocks (cnf := bondyCNF m n) (avail := avail) (d := d) (w := w) m (m * m * n)
    sOrTh ((List.finRange n).map (bCoord m)) ((List.finRange n).map (bCoordEdges m)) (by simp)
    (by rw [← flatMap_eq_flatten_map, hAllCoordLen]) (fun i h1 h2 => by
      simp only [List.length_map, List.length_finRange] at h1 h2; simp only [List.getElem_map, bCoord]
      let cs := List.finRange n; have hci : i < cs.length := (by simpa [cs] using h1)
      have := Nat.le_trans (maxDepth_le_of_subset _ _ fun x hx =>
        List.mem_flatMap.mpr ⟨cs[i], List.getElem_mem hci, hx⟩) hAllCoordD
      have hCeS : PKTFormula.size.sumSize (bCoordEdges m cs[i]) ≤ m * m * n * E := Nat.le_trans (by
        have hp := List.Perm.flatMap_right (bCoordEdges m) (List.perm_cons_erase (List.getElem_mem hci))
        change PKTFormula.size.sumSize (bCoordEdges m cs[i]) ≤ PKTFormula.size.sumSize (cs.flatMap (bCoordEdges m))
        rw [PKTFormula.sumSize_perm hp, List.flatMap_cons, PKTFormula.sumSize_append]; omega) hAllCoordS
      simpa only [hCoordLen, sOrTh] using pkt_orList_imp_th1 (cnf := bondyCNF m n) (avail := avail) (d := d) (w := w)
        (bCoordEdges m cs[i]) (by omega) (by omega))
    (by omega) (by rw [← flatMap_eq_flatten_map]; omega) (by rw [← flatMap_eq_flatten_map]; omega)
  have hExpM := hExpRow.subset (fun x hx => by
    rw [List.mem_singleton.mp hx]
    exact mem_impRow ((List.finRange n).map (bCoord m)) (((List.finRange n).map (bCoordEdges m)).flatten)
      (Nat.le_refl m))
  rw [← flatMap_eq_flatten_map] at hExpM
  have hDone := pkt_cut' (.th m ((List.finRange n).flatMap (bCoordEdges m))) hExpM hRefCoordFlat
    (Γ := [.th m ((List.finRange n).map (bCoord m))]) (Δ := []) (hφd := by pkt_depth) (hd := by pkt_depth)
    (hw := by pkt_size)
  refine ⟨_, ?_, hDone⟩
  rw [hAllCoordLen]; simp only [List.length_map, List.length_finRange]; exact (bondy_pkt_poly_bounds m n).1
/-- **Bondy Lower Bound in `PKT`:** For every `c : Fin n`, `⇒ bCoord m c` is derivable at depth
`≤ 10` in explicit polynomial steps using the prefix-agreement set `S₀(u, c)` and
`pkt_finite_order_has_max` (for both `k* = max(S₀)` and `ℓ* = min(Above(k*))`). -/
theorem bondy_pkt_lower_bound {m n d w : Nat} {avail : List (PKTSequent (bondyNumVars m n))}
    (hd : 10 ≤ d) (hw : 16 * (m * m * n + m + 2) * ((m + 2) * (2 * (n * (2 * n + 4) + 1) + 4)) + 200 ≤ w) (c : Fin n) :
    ∃ K : Nat, K ≤ 2 ^ 24 * (m + n + 2) ^ 12 ∧ PKTDerives (bondyCNF m n) avail d w ⟨[], [bCoord m c]⟩ K := by
  let S := n * (2 * n + 4) + 1; let E := (m + 2) * (2 * S + 4)
  have hw' : 16 * ((m * m * n + m + 2) * E) + 200 ≤ w := by dsimp only [E, S]; rw [← Nat.mul_assoc]; exact hw
  have hS_le_E : S ≤ E := by have := Nat.le_mul_of_pos_left (2 * S + 4) (show 0 < m + 2 by omega); dsimp only [E]; omega
  have hE1 : 1 * E ≤ (m * m * n + m + 2) * E := Nat.mul_le_mul_right E (by omega); have hn_le_E : n ≤ E := by
    have : n * 1 ≤ n * (2 * n + 4) := Nat.mul_le_mul_left n (by omega)
    have : 2 * S + 4 ≤ (m + 2) * (2 * S + 4) := Nat.le_mul_of_pos_left _ (by omega); dsimp only [E, S] at *; omega
  have hLtD : ∀ a b : Fin m, (bLexLt n a b).depth ≤ 2 := depth_bLexLt_le n
  have hLtS : ∀ a b : Fin m, (bLexLt n a b).size ≤ S := size_bLexLt_le n
  have hAtD : ∀ (a b : Fin m) (x : Fin n), (bLexLtAt a b x).depth ≤ 1 := depth_bLexLtAt_le
  have hAtS : ∀ (a b : Fin m) (x : Fin n), (bLexLtAt a b x).size ≤ 2 * n + 4 := size_bLexLtAt_le
  have hSuccE : ∀ {x : Nat}, x ≤ (m + 1) * (2 * S + 4) + 4 → x ≤ E := fun hx => by
    have : (m + 2) * (2 * S + 4) = (m + 1) * (2 * S + 4) + (2 * S + 4) := Nat.succ_mul _ _
    dsimp only [E, S] at *; omega
  have hSuccS : ∀ a b : Fin m, (bLexSucc n a b).size ≤ E := fun a b =>
    hSuccE (Nat.le_trans (size_bLexSucc_le n a b) (by dsimp only [S]; omega))
  have hAtE : 2 * n + 4 ≤ S + 4 := by
    cases n with | zero => dsimp only [S]; omega | succ n' =>
      have : 1 * (2 * (n' + 1) + 4) ≤ (n' + 1) * (2 * (n' + 1) + 4) := Nat.mul_le_mul_right _ (Nat.succ_pos n')
      dsimp only [S]; omega
  have h2n8 : 2 * n + 8 ≤ w := by have : 2 * n + 8 ≤ S + 8 := (by dsimp only [S] at hAtE; omega); omega
  have hCoordMaxD : PKTFormula.depth.maxDepth (bCoordEdges m c) ≤ 6 := maxDepth_bCoordEdges_le m c
  have hCoordSumS : PKTFormula.size.sumSize (bCoordEdges m c) ≤ m * m * E := sumSize_bCoordEdges_le m c
  have hCoordS : (bCoord m c).size ≤ m * m * E + 1 := by dsimp only [bCoord]; simp only [PKTFormula.size]; omega
  have hmmE : m * m * E ≤ (m * m * n + m + 2) * E := by
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 c)
    have : m * m * 1 ≤ m * m * n := Nat.mul_le_mul_left _ hn1; exact Nat.mul_le_mul_right E (by omega)
  have hCoordD := depth_bCoord_le m c; obtain ⟨hirr, hasym, htrans, htrich⟩ :=
    bondy_lexLt_order_laws (m := m) (n := n) (avail := avail) (d := d) (w := w) (by omega) (by omega)
  let sOrd := (n + 1) * (n + 1) * (170 * n + 140) + 16
  have hsOrd0 : (n + 1) * (n + 1) ≥ 1 := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
  have hOrdAll : (∀ a : Fin m, PKTDerives (bondyCNF m n) avail d w ⟨[bLexLt n a a], []⟩ sOrd) ∧
      (∀ a b : Fin m, PKTDerives (bondyCNF m n) avail d w ⟨[bLexLt n a b, bLexLt n b a], []⟩ sOrd) ∧
      (∀ a b z : Fin m, PKTDerives (bondyCNF m n) avail d w ⟨[bLexLt n a b, bLexLt n b z], [bLexLt n a z]⟩ sOrd) ∧
      (∀ a b : Fin m, a ≠ b → PKTDerives (bondyCNF m n) avail d w ⟨[], [bLexLt n a b, bLexLt n b a]⟩ sOrd) :=
    ⟨fun a => (hirr a).steps_le (by have := Nat.mul_le_mul_right (170 * n + 140) hsOrd0; dsimp only [sOrd]; omega),
     fun a b => (hasym a b).steps_le (by
      have := Nat.mul_le_mul_left ((n + 1) * (n + 1)) (show 52 ≤ 170 * n + 140 by omega); dsimp only [sOrd]; omega),
     fun a b z => (htrans a b z).steps_le (by dsimp only [sOrd]; omega),
     fun a b hne => (htrich a b hne).steps_le (by
      have h1 := Nat.mul_le_mul_left (n + 1) (Nat.le_trans (show 20 * n + 140 ≤ 1 * (170 * n + 140) by omega)
        (Nat.mul_le_mul_right (170 * n + 140) (show 1 ≤ n + 1 by omega)))
      rw [← Nat.mul_assoc] at h1; dsimp only [sOrd]; omega)⟩
  have hwMax : 4 * ((List.finRange m).length + 1) * (((List.finRange m).length + 1) * (2 * S + 4) + 4) + 32 ≤ w := by
    rw [List.length_finRange]; have h1 := hSuccE (Nat.le_refl ((m + 1) * (2 * S + 4) + 4))
    have h2 := Nat.mul_le_mul_left (m + 1) h1
    have h3 := Nat.mul_le_mul_right E (show m + 1 ≤ m * m * n + m + 2 by omega); rw [Nat.mul_assoc]; omega
  let sMax := (m + 1) * ((m + 1) * ((m + 1) * (sOrd + 33) + 12) + 8); let sCase := 560 * n + 400
  let sDir := sMax + m * (sMax + m * (n * sCase + 24) + 180 * n + 100) + 4 * n + 40
  have hDir : ∀ (W : PKTFormula (bondyNumVars m n)) (u v : Fin m), W.depth = 0 → W.size = 1 →
      (∀ c' : Fin n, c' ≠ c → PKTDerives (bondyCNF m n) avail d w ⟨[W, bDiff u v c'], []⟩ 12) →
      PKTDerives (bondyCNF m n) avail d w ⟨[W, bMat v c], [bMat u c, bCoord m c]⟩ sDir := by
    intro W u v hWD hWS hWdiff; let inS0 (k : Fin m) : PKTFormula (bondyNumVars m n) := .andList (.neg (bMat k c) ::
      ((List.finRange n).filter fun c' => decide (c'.val < c.val)).map fun c' => .neg (bDiff u k c'))
    have hS0D : ∀ k, (inS0 k).depth ≤ 2 := fun k => by
      dsimp only [inS0]; simp only [PKTFormula.depth, PKTFormula.depth.maxDepth]
      have := maxDepth_map_le 0 (fun c' => PKTFormula.neg (bDiff u k c'))
        ((List.finRange n).filter fun c' => decide (c'.val < c.val))
        (fun c' _ => by dsimp only [bDiff]; split_ifs <;> rfl); omega
    have hS0S : ∀ k, (inS0 k).size ≤ S := fun k => by
      dsimp only [inS0]; simp only [PKTFormula.size, PKTFormula.size.sumSize]
      have := sumSize_map_le 2 (fun c' => PKTFormula.neg (bDiff u k c'))
        ((List.finRange n).filter fun c' => decide (c'.val < c.val))
          fun c' _ => by simp only [PKTFormula.size, size_bDiff]; omega
      have : ((List.finRange n).filter fun c' => decide (c'.val < c.val)).length ≤ n :=
        Nat.le_trans (List.length_filter_le _ _) (by simp)
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 c)
      have : 1 * (2 * n + 4) ≤ n * (2 * n + 4) := Nat.mul_le_mul_right _ hn1; dsimp only [S]; omega
    have hMaxEq : (m + 1) * ((m + 1) * ((m + 1) * (sOrd + 1 + 32) + 12) + 8) = sMax := rfl
    have hMaxK' := pkt_finite_order_has_max (cnf := bondyCNF m n) (avail := avail) (d := d) (w := w)
      (D := 2) (S := S) (s := sOrd + 1) (bLexLt n) inS0 (fun k => ⟨hS0D k, hS0S k⟩) (fun a b => ⟨hLtD a b, hLtS a b⟩)
      (fun a => (hOrdAll.1 a).steps_le (by omega)) (fun a b => (hOrdAll.2.1 a b).steps_le (by omega))
      (fun a b z => (hOrdAll.2.2.1 a b z).steps_le (by omega))
      (fun a b hne => (hOrdAll.2.2.2 a b hne).steps_le (by omega)) (List.finRange m) (by omega) hwMax
    rw [List.length_finRange, hMaxEq] at hMaxK'
    have huInS0 : PKTDerives (bondyCNF m n) avail d w ⟨[], [inS0 u, bMat u c]⟩ (3 * n + 6) := by
      have h1 : PKTDerives (bondyCNF m n) avail d w ⟨[], [.neg (bMat u c), bMat u c]⟩ 3 :=
        PKTDerives.negR (bMat u c) (PKTDerives.ax (bMat u c) (by simp) (by simp) (by pkt_depth) (by pkt_size))
          (by pkt_depth) (by pkt_size)
      have hpre : PKTDerivesL (bondyCNF m n) avail d w ((((List.finRange n).filter fun c' =>
          decide (c'.val < c.val)).map fun c' => .neg (bDiff u u c')).map fun f => ⟨[], [f, bMat u c]⟩) (n * 3) := by
        rw [List.map_map]; have hl : ((List.finRange n).filter fun c' => decide (c'.val < c.val)).length ≤ n :=
          Nat.le_trans (List.length_filter_le _ _) (by simp)
        refine (PKTDerivesL.of_forall_mem _ (fun c' => ⟨[], [.neg (bDiff u u c'), bMat u c]⟩) 3 fun c' _ => ?_).steps_le
          (by have := Nat.mul_le_mul_left 3 hl; rw [Nat.mul_comm]; omega)
        rw [bDiff_self_eq]
        exact PKTDerives.negR (.const false) (PKTDerives.constFalseL (Γ := [.const false]) (Δ := [bMat u c])
          List.mem_cons_self (by pkt_depth) (by pkt_size)) (by pkt_depth) (by pkt_size)
      exact (PKTDerives.andR _ (PKTDerivesL.cons h1 hpre)
        (by have := hS0D u; simp only [inS0, PKTFormula.depth, PKTFormula.depth.maxDepth] at this; pkt_depth)
        (by have := hS0S u; simp only [inS0, PKTFormula.size, PKTFormula.size.sumSize] at this; pkt_size)).steps_le
          (by omega)
    have hMdS0 := maxDepth_map_le 2 inS0 (List.finRange m) fun k _ => hS0D k
    have hSsS0 : PKTFormula.size.sumSize ((List.finRange m).map inS0) ≤ m * S := by
      have := sumSize_map_le S inS0 (List.finRange m) fun k _ => hS0S k; rwa [List.length_finRange] at this
    have hMdMK := maxDepth_map_le 4 (isMaxIn (bLexLt n) inS0 (List.finRange m)) (List.finRange m)
      fun x _ => depth_isMaxIn_le (D := 2) (bLexLt n) inS0 (List.finRange m) x hS0D hLtD
    have hSsMK : PKTFormula.size.sumSize ((List.finRange m).map (isMaxIn (bLexLt n) inS0
      (List.finRange m))) ≤ m * E := by
      have h := sumSize_map_le E (isMaxIn (bLexLt n) inS0 (List.finRange m)) (List.finRange m) fun x _ =>
        hSuccE (Nat.le_trans (by
          simpa [List.length_finRange] using size_isMaxIn_le (bLexLt n) inS0 (List.finRange m) x hS0S hLtS) (by omega))
      rwa [List.length_finRange] at h
    have hmE : m * E ≤ (m * m * n + m + 2) * E := Nat.mul_le_mul_right E (by omega)
    have hmS : m * S ≤ m * E := Nat.mul_le_mul_left m hS_le_E
    have hExK := pkt_cut' (.orList ((List.finRange m).map inS0))
      (PKTDerives.orR_mem (gs := (List.finRange m).map inS0)
        (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩) huInS0 (by pkt_depth) (by pkt_size))
      hMaxK' (Γ := []) (Δ := [.orList ((List.finRange m).map (isMaxIn (bLexLt n) inS0 (List.finRange m))), bMat u c])
    have hFromK : ∀ kstar : Fin m, PKTDerives (bondyCNF m n) avail d w
        ⟨[isMaxIn (bLexLt n) inS0 (List.finRange m) kstar, W, bMat v c], [bCoord m c]⟩
        (sMax + m * (n * sCase + 24) + 180 * n + 100) := fun kstar => by
      let Hk := isMaxIn (bLexLt n) inS0 (List.finRange m) kstar
      have hHkD : Hk.depth ≤ 4 := depth_isMaxIn_le (D := 2) (bLexLt n) inS0 (List.finRange m) kstar hS0D hLtD
      have hHkS : Hk.size ≤ E := hSuccE (Nat.le_trans (by
        simpa [List.length_finRange] using size_isMaxIn_le (bLexLt n) inS0 (List.finRange m) kstar hS0S hLtS)
          (by omega))
      have hHk_notC : PKTDerives (bondyCNF m n) avail d w ⟨[bMat kstar c, Hk], []⟩ 6 := by
        have h1 : PKTDerives (bondyCNF m n) avail d w ⟨[inS0 kstar, bMat kstar c], []⟩ 4 :=
          pkt_andL_mem (gs := .neg (bMat kstar c) :: ((List.finRange n).filter fun c' => decide (c'.val < c.val)).map
              fun c' => .neg (bDiff u kstar c')) List.mem_cons_self
            (PKTDerives.negL (bMat kstar c) (Γ := [bMat kstar c]) (Δ := [])
              (PKTDerives.ax (bMat kstar c) (by simp) (by simp) (by pkt_depth) (by pkt_size)) (by pkt_depth)
                (by pkt_size))
            (by have := hS0D kstar; simp only [inS0, PKTFormula.depth, PKTFormula.depth.maxDepth] at this; pkt_depth)
            (by have := hS0S kstar; simp only [inS0, PKTFormula.size, PKTFormula.size.sumSize] at this; pkt_size)
        exact pkt_struct' (pkt_andL_mem (gs := inS0 kstar :: (List.finRange m).map fun y =>
            .orList [.neg (inS0 y), .neg (bLexLt n kstar y)]) List.mem_cons_self h1
          (by have := hHkD; simp only [Hk, isMaxIn, PKTFormula.depth, PKTFormula.depth.maxDepth] at this; pkt_depth)
          (by have := hHkS; simp only [Hk, isMaxIn, PKTFormula.size, PKTFormula.size.sumSize] at this; pkt_size))
          (Γ := [bMat kstar c, Hk]) (Δ := [])
      have hHk_pre : ∀ c' : Fin n, c'.val < c.val → PKTDerives
        (bondyCNF m n) avail d w ⟨[bDiff u kstar c', Hk], []⟩ 6 :=
        fun c' hlt => by
          have := depth_bDiff u kstar c'; have := size_bDiff u kstar c'
          have hmem : PKTFormula.neg (bDiff u kstar c') ∈ (.neg (bMat kstar c) ::
              ((List.finRange n).filter fun x => decide (x.val < c.val)).map fun x => .neg (bDiff u kstar x)) :=
            List.mem_cons_of_mem _
              (List.mem_map.mpr ⟨c', List.mem_filter.mpr ⟨List.mem_finRange c', decide_eq_true hlt⟩, rfl⟩)
          have h1 : PKTDerives (bondyCNF m n) avail d w ⟨[inS0 kstar, bDiff u kstar c'], []⟩ 4 :=
            pkt_andL_mem hmem (PKTDerives.negL (bDiff u kstar c') (Γ := [bDiff u kstar c']) (Δ := [])
                (PKTDerives.ax (bDiff u kstar c') (by simp) (by simp) (by pkt_depth) (by pkt_size))
                  (by pkt_depth) (by pkt_size))
              (by have := hS0D kstar; simp only [inS0, PKTFormula.depth, PKTFormula.depth.maxDepth] at this; pkt_depth)
              (by have := hS0S kstar; simp only [inS0, PKTFormula.size, PKTFormula.size.sumSize] at this; pkt_size)
          exact pkt_struct' (pkt_andL_mem (gs := inS0 kstar :: (List.finRange m).map fun y =>
              .orList [.neg (inS0 y), .neg (bLexLt n kstar y)]) List.mem_cons_self h1
            (by have := hHkD; simp only [Hk, isMaxIn, PKTFormula.depth, PKTFormula.depth.maxDepth] at this; pkt_depth)
            (by have := hHkS; simp only [Hk, isMaxIn, PKTFormula.size, PKTFormula.size.sumSize] at this; pkt_size))
            (Γ := [bDiff u kstar c', Hk]) (Δ := [])
      have hKvPre : ∀ c' : Fin n, c'.val < c.val →
          PKTDerives (bondyCNF m n) avail d w ⟨[bDiff kstar v c', Hk, W], []⟩ 166 := fun c' hlt => by
        have htri := bondy_diff_tri (avail := avail) (d := d) (w := w) (by omega) (by omega) kstar u v c'
        rw [bDiff_comm kstar u c'] at htri
        have := depth_bDiff u kstar c'; have := depth_bDiff kstar v c'; have := depth_bDiff u v c'
        have := size_bDiff u kstar c'; have := size_bDiff kstar v c'; have := size_bDiff u v c'
        have hc1 := pkt_cut' (bDiff u kstar c') htri (hHk_pre c' hlt)
          (Γ := [bDiff kstar v c', Hk, W]) (Δ := [bDiff u v c'])
        exact (pkt_cut' (bDiff u v c') hc1 (hWdiff c' (fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)))
          (Γ := [bDiff kstar v c', Hk, W]) (Δ := [])).steps_le (by omega)
      have hKltV : PKTDerives (bondyCNF m n) avail d w ⟨[Hk, W, bMat v c], [bLexLt n kstar v]⟩ (170 * n + 20) := by
        have h1 : PKTDerives (bondyCNF m n) avail d w ⟨[Hk, W, bMat v c], [.neg (bMat kstar c)]⟩ 8 :=
          PKTDerives.negR (bMat kstar c) (pkt_struct' hHk_notC (Γ := [bMat kstar c, Hk, W, bMat v c]) (Δ := []))
            (by pkt_depth) (by pkt_size)
        have h2 : PKTDerives (bondyCNF m n) avail d w ⟨[Hk, W, bMat v c], [bMat v c]⟩ 2 :=
          PKTDerives.ax (bMat v c) (by simp) (by simp) (by pkt_depth) (by pkt_size)
        have hpre : PKTDerivesL (bondyCNF m n) avail d w ((((List.finRange n).filter
          fun c' => decide (c'.val < c.val)).map
              fun c' => .neg (bDiff kstar v c')).map fun f => ⟨[Hk, W, bMat v c], [f]⟩) (n * 168) := by
          rw [List.map_map]; have hl : ((List.finRange n).filter fun c' => decide (c'.val < c.val)).length ≤ n :=
            Nat.le_trans (List.length_filter_le _ _) (by simp)
          refine (PKTDerivesL.of_forall_mem _ (fun c' => ⟨[Hk, W, bMat v c], [.neg (bDiff kstar v c')]⟩)
            168 fun c' hc' => ?_).steps_le (by have := Nat.mul_le_mul_left 168 hl; rw [Nat.mul_comm]; omega)
          have := depth_bDiff kstar v c'; have := size_bDiff kstar v c'
          exact (PKTDerives.negR (bDiff kstar v c') (pkt_struct' (hKvPre c' (of_decide_eq_true
            (List.mem_filter.mp hc').2)) (Γ := [bDiff kstar v c', Hk, W, bMat v c]) (Δ := []))
            (by pkt_depth) (by pkt_size)).steps_le (by omega)
        have hand : PKTDerives (bondyCNF m n) avail d w ⟨[Hk, W, bMat v c], [bLexLtAt kstar v c]⟩
            (8 + (2 + n * 168) + 1) := by
          dsimp only [bLexLtAt]; exact PKTDerives.andR _ (PKTDerivesL.cons h1 (PKTDerivesL.cons h2 hpre))
            (by have := hAtD kstar v c; simp only [bLexLtAt, PKTFormula.depth, PKTFormula.depth.maxDepth] at this
                pkt_depth)
            (by have := hAtS kstar v c; simp only [bLexLtAt, PKTFormula.size, PKTFormula.size.sumSize] at this
                pkt_size)
        exact (PKTDerives.orR_mem (List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩) hand
          (by have := hLtD kstar v; simp only [bLexLt, PKTFormula.depth, PKTFormula.depth.maxDepth] at this; pkt_depth)
          (by have := hLtS kstar v; simp only [bLexLt, PKTFormula.size, PKTFormula.size.sumSize] at this
              pkt_size)).steps_le (by omega)
      let ltRev (a b : Fin m) : PKTFormula (bondyNumVars m n) := bLexLt n b a
      have hLtRevD : ∀ a b : Fin m, (ltRev a b).depth ≤ 2 := fun a b => hLtD b a
      have hLtRevS : ∀ a b : Fin m, (ltRev a b).size ≤ S := fun a b => hLtS b a
      have hMinL := pkt_finite_order_has_max (cnf := bondyCNF m n) (avail := avail) (d := d) (w := w) (D := 2) (S := S)
        (s := sOrd + 1) ltRev (bLexLt n kstar) (fun y => ⟨hLtD kstar y, hLtS kstar y⟩)
        (fun a b => ⟨hLtRevD a b, hLtRevS a b⟩) (fun a => (hOrdAll.1 a).steps_le (by omega))
        (fun a b => (hOrdAll.2.1 b a).steps_le (by omega)) (fun a b z => pkt_struct' (hOrdAll.2.2.1 z b a)
          (Γ := [ltRev a b, ltRev b z]) (Δ := [ltRev a z])
          (hd := by have := hLtRevD a b; have := hLtRevD b z; have := hLtRevD a z; pkt_depth)
          (hw := by have := hLtRevS a b; have := hLtRevS b z; have := hLtRevS a z; pkt_size))
        (fun a b hne => (hOrdAll.2.2.2 b a hne.symm).steps_le (by omega)) (List.finRange m) (by omega) hwMax
      rw [List.length_finRange, hMaxEq] at hMinL
      have hMdAb := maxDepth_map_le 2 (bLexLt n kstar) (List.finRange m) fun y _ => hLtD kstar y
      have hSsAb : PKTFormula.size.sumSize ((List.finRange m).map (bLexLt n kstar)) ≤ m * S := by
        have := sumSize_map_le S (bLexLt n kstar) (List.finRange m) fun y _ => hLtS kstar y
        rwa [List.length_finRange] at this
      have hMdML := maxDepth_map_le 5 (bLexSucc n kstar) (List.finRange m) fun y _ => depth_bLexSucc_le n kstar y
      have hSsML : PKTFormula.size.sumSize ((List.finRange m).map (bLexSucc n kstar)) ≤ m * E := by
        have := sumSize_map_le E (bLexSucc n kstar) (List.finRange m) fun y _ => hSuccS kstar y
        rwa [List.length_finRange] at this
      have hMinL' : PKTDerives (bondyCNF m n) avail d w ⟨[.orList ((List.finRange m).map (bLexLt n kstar))],
          [.orList ((List.finRange m).map (bLexSucc n kstar))]⟩ sMax := hMinL
      have hExL := pkt_cut' (.orList ((List.finRange m).map (bLexLt n kstar))) (PKTDerives.orR_mem
        (gs := (List.finRange m).map (bLexLt n kstar)) (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩) hKltV
        (by pkt_depth) (by pkt_size)) hMinL' (Γ := [Hk, W, bMat v c])
        (Δ := [.orList ((List.finRange m).map (bLexSucc n kstar))])
      have hFromL : ∀ lstar : Fin m, PKTDerives (bondyCNF m n) avail d w
          ⟨[bLexSucc n kstar lstar, Hk, W, bMat v c], [bCoord m c]⟩ (n * sCase + 20) := fun lstar => by
        let Hl := bLexSucc n kstar lstar
        have hHlD : Hl.depth ≤ 5 := depth_bLexSucc_le n kstar lstar; have hHlS : Hl.size ≤ E := hSuccS kstar lstar
        have hHl_lt : PKTDerives (bondyCNF m n) avail d w ⟨[Hl], [bLexLt n kstar lstar]⟩ 3 :=
          pkt_andL_mem (gs := bLexLt n kstar lstar :: (List.finRange m).map fun k =>
              .orList [.neg (bLexLt n kstar k), .neg (bLexLt n k lstar)]) List.mem_cons_self
            (PKTDerives.ax (bLexLt n kstar lstar) (by simp) (by simp) (by have := hLtD kstar lstar; pkt_depth)
              (by have := hLtS kstar lstar; pkt_size))
            (by have := hHlD; simp only [Hl, bLexSucc, PKTFormula.depth, PKTFormula.depth.maxDepth] at this; pkt_depth)
            (by have := hHlS; simp only [Hl, bLexSucc, PKTFormula.size, PKTFormula.size.sumSize] at this
                have := hLtS kstar lstar; pkt_size)
        have hCaseD : ∀ e : Fin n, PKTDerives (bondyCNF m n) avail d w
            ⟨[bLexLtAt kstar lstar e, Hl, Hk, W, bMat v c], [bCoord m c]⟩ sCase := fun e => by
          have hAtE_D := hAtD kstar lstar e; have hAtE_S : (bLexLtAt kstar lstar e).size ≤ S + 4 :=
            Nat.le_trans (hAtS kstar lstar e) hAtE
          rcases Nat.lt_trichotomy e.val c.val with hlt | heq | hgt
          · have hNAk := bondy_lexLtAt_extNotA (avail := avail) (d := d) (w := w) (by omega) h2n8 kstar lstar e
            have hBl := bondy_lexLtAt_extB (avail := avail) (d := d) (w := w) (by omega) h2n8 kstar lstar e
            have hNAv : PKTDerives (bondyCNF m n) avail d w ⟨[bLexLtAt kstar lstar e, Hl, Hk, W, bMat v c],
                [.neg (bMat v e)]⟩ 200 := by
              obtain ⟨_, _, h01, _⟩ := bondy_diff_laws (avail := avail) (d := d) (w := w) (by omega)
                (by omega) kstar v e
              have := depth_bDiff kstar v e; have := size_bDiff kstar v e
              have hc1 := pkt_cut' (bDiff kstar v e) h01 (hKvPre e hlt)
                (Γ := [bMat v e, bLexLtAt kstar lstar e, Hl, Hk, W, bMat v c]) (Δ := [bMat kstar e])
              have hc2 := pkt_cut' (bMat kstar e) hc1 hNAk
                (Γ := [bMat v e, bLexLtAt kstar lstar e, Hl, Hk, W, bMat v c]) (Δ := [])
              exact (PKTDerives.negR (bMat v e) hc2 (by pkt_depth) (by pkt_size)).steps_le (by omega)
            have hPreVL : PKTDerivesL (bondyCNF m n) avail d w ((((List.finRange n).filter
                fun c' => decide (c'.val < e.val)).map fun c' => .neg (bDiff v lstar c')).map
                fun f => ⟨[bLexLtAt kstar lstar e, Hl, Hk, W, bMat v c], [f]⟩) (n * 330) := by
              rw [List.map_map]; have hl : ((List.finRange n).filter fun c' => decide (c'.val < e.val)).length ≤ n :=
                Nat.le_trans (List.length_filter_le _ _) (by simp)
              refine (PKTDerivesL.of_forall_mem _ (fun c' => ⟨[bLexLtAt kstar lstar e, Hl, Hk, W, bMat v c],
                [.neg (bDiff v lstar c')]⟩) 330 fun c' hc' => ?_).steps_le
                (by have := Nat.mul_le_mul_left 330 hl; rw [Nat.mul_comm]; omega)
              have hc'e : c'.val < e.val := of_decide_eq_true (List.mem_filter.mp hc').2
              have htri := bondy_diff_tri (avail := avail) (d := d) (w := w) (by omega) (by omega) v kstar lstar c'
              rw [bDiff_comm v kstar c'] at htri
              have := depth_bDiff kstar v c'; have := depth_bDiff v lstar c'; have := depth_bDiff kstar lstar c'
              have := size_bDiff kstar v c'; have := size_bDiff v lstar c'; have := size_bDiff kstar lstar c'
              have hc1 := pkt_cut' (bDiff kstar v c') htri (hKvPre c' (Nat.lt_trans hc'e hlt))
                (Γ := [bDiff v lstar c', bLexLtAt kstar lstar e, Hl, Hk, W, bMat v c]) (Δ := [bDiff kstar lstar c'])
              have hc2 := pkt_cut' (bDiff kstar lstar c') hc1 (bondy_lexLtAt_extPre (avail := avail) (d := d) (w := w)
                (by omega) h2n8 kstar lstar e c' hc'e)
                (Γ := [bDiff v lstar c', bLexLtAt kstar lstar e, Hl, Hk, W, bMat v c]) (Δ := [])
              exact (PKTDerives.negR (bDiff v lstar c') hc2 (by pkt_depth) (by pkt_size)).steps_le (by omega)
            have hVlAt : PKTDerives (bondyCNF m n) avail d w ⟨[bLexLtAt kstar lstar e, Hl, Hk, W, bMat v c],
                [bLexLtAt v lstar e]⟩ (200 + ((3 + 1) + n * 330) + 1) := by
              change PKTDerives (bondyCNF m n) avail d w ⟨[bLexLtAt kstar lstar e, Hl, Hk, W, bMat v c],
                [.andList (.neg (bMat v e) :: bMat lstar e :: (((List.finRange n).filter
                  fun c' => decide (c'.val < e.val)).map fun c' => .neg (bDiff v lstar c')))]⟩ _
              exact PKTDerives.andR _ (PKTDerivesL.cons hNAv (PKTDerivesL.cons (pkt_struct' hBl
                (Γ := [bLexLtAt kstar lstar e, Hl, Hk, W, bMat v c]) (Δ := [bMat lstar e])) hPreVL))
                (by have := maxDepth_bLexLtAt_tail_le v lstar e; pkt_depth)
                (by have := sumSize_bLexLtAt_tail_le v lstar e; pkt_size)
            have hVl := PKTDerives.orR_mem (gs := (List.finRange n).map (bLexLtAt v lstar))
              (List.mem_map.mpr ⟨e, List.mem_finRange e, rfl⟩) hVlAt
              (by have := maxDepth_bLexLtAt_le n v lstar; pkt_depth)
              (by have := sumSize_bLexLtAt_le n v lstar; pkt_size)
            have := hLtD kstar v; have := hLtD v lstar; have := hLtS kstar v; have := hLtS v lstar
            have := hLtRevD lstar v; have := hLtRevS lstar v
            have hHlD' : (isMaxIn ltRev (bLexLt n kstar) (List.finRange m) lstar).depth ≤ 5 := hHlD
            have hHlS' : (isMaxIn ltRev (bLexLt n kstar) (List.finRange m) lstar).size ≤ E := hHlS
            have hHlNoV : PKTDerives (bondyCNF m n) avail d w ⟨[bLexLt n kstar v, bLexLt n v lstar, Hl], []⟩ 10 :=
              pkt_isMaxIn_elim ltRev (bLexLt n kstar) (List.finRange m) lstar v (List.mem_finRange v)
                (Nat.le_trans hHlD' (by omega)) (by omega) (by omega) (by omega)
            have hc1' := pkt_cut' (bLexLt n kstar v) hKltV hHlNoV (Γ := [Hl, Hk, W, bMat v c, bLexLt n v lstar])
              (Δ := []) (hφd := by pkt_depth) (hd := by pkt_depth) (hw := by pkt_size)
            exact (pkt_cut' (bLexLt n v lstar) hVl hc1' (Γ := [bLexLtAt kstar lstar e, Hl, Hk, W, bMat v c])
              (Δ := [bCoord m c]) (hφd := by pkt_depth) (hd := by pkt_depth) (hw := by pkt_size)).steps_le
              (by dsimp only [sCase]; omega)
          · have hec : e = c := Fin.ext heq
            have hEd : PKTDerives (bondyCNF m n) avail d w
                ⟨[bLexLtAt kstar lstar e, Hl, Hk, W, bMat v c], [bEdge kstar lstar c]⟩ 5 := by
              rw [← hec]; exact PKTDerives.andR [Hl, bLexLtAt kstar lstar e]
                (PKTDerivesL.cons (PKTDerives.ax Hl (by simp) (by simp) (by pkt_depth) (by pkt_size))
                (PKTDerivesL.cons (PKTDerives.ax (bLexLtAt kstar lstar e) (by simp) (by simp) (by pkt_depth)
                  (by pkt_size)) PKTDerivesL.nil)) (by pkt_depth) (by pkt_size)
            have hmemC : bEdge kstar lstar c ∈ bCoordEdges m c :=
              List.mem_flatMap.mpr ⟨kstar, List.mem_finRange kstar,
                List.mem_map.mpr ⟨lstar, List.mem_finRange lstar, rfl⟩⟩
            exact (PKTDerives.orR_mem hmemC hEd (by pkt_depth) (by pkt_size)).steps_le (by dsimp only [sCase]; omega)
          · have hNAl : PKTDerives (bondyCNF m n) avail d w
                ⟨[bLexLtAt kstar lstar e, Hl, Hk, W, bMat v c], [.neg (bMat lstar c)]⟩ 40 := by
              obtain ⟨_, _, h01, _⟩ := bondy_diff_laws (avail := avail) (d := d) (w := w) (by omega)
                (by omega) kstar lstar c
              have := depth_bDiff kstar lstar c; have := size_bDiff kstar lstar c
              have hc1 := pkt_cut' (bDiff kstar lstar c) h01 (bondy_lexLtAt_extPre (avail := avail) (d := d) (w := w)
                (by omega) h2n8 kstar lstar e c hgt)
                (Γ := [bMat lstar c, bLexLtAt kstar lstar e, Hl, Hk, W, bMat v c]) (Δ := [bMat kstar c])
              have hc2 := pkt_cut' (bMat kstar c) hc1 hHk_notC
                (Γ := [bMat lstar c, bLexLtAt kstar lstar e, Hl, Hk, W, bMat v c]) (Δ := [])
              exact (PKTDerives.negR (bMat lstar c) hc2 (by pkt_depth) (by pkt_size)).steps_le (by omega)
            have hPreUL : PKTDerivesL (bondyCNF m n) avail d w ((((List.finRange n).filter
                fun c' => decide (c'.val < c.val)).map fun c' => .neg (bDiff u lstar c')).map
                fun f => ⟨[bLexLtAt kstar lstar e, Hl, Hk, W, bMat v c], [f]⟩) (n * 165) := by
              rw [List.map_map]; have hl : ((List.finRange n).filter fun c' => decide (c'.val < c.val)).length ≤ n :=
                Nat.le_trans (List.length_filter_le _ _) (by simp)
              refine (PKTDerivesL.of_forall_mem _ (fun c' => ⟨[bLexLtAt kstar lstar e, Hl, Hk, W, bMat v c],
                [.neg (bDiff u lstar c')]⟩) 165 fun c' hc' => ?_).steps_le
                (by have := Nat.mul_le_mul_left 165 hl; rw [Nat.mul_comm]; omega)
              have hc'c : c'.val < c.val := of_decide_eq_true (List.mem_filter.mp hc').2
              have htri := bondy_diff_tri (avail := avail) (d := d) (w := w) (by omega) (by omega) u kstar lstar c'
              have := depth_bDiff u kstar c'; have := depth_bDiff u lstar c'; have := depth_bDiff kstar lstar c'
              have := size_bDiff u kstar c'; have := size_bDiff u lstar c'; have := size_bDiff kstar lstar c'
              have hc1 := pkt_cut' (bDiff u kstar c') htri (hHk_pre c' hc'c)
                (Γ := [bDiff u lstar c', bLexLtAt kstar lstar e, Hl, Hk, W, bMat v c]) (Δ := [bDiff kstar lstar c'])
              have hc2 := pkt_cut' (bDiff kstar lstar c') hc1 (bondy_lexLtAt_extPre (avail := avail) (d := d) (w := w)
                (by omega) h2n8 kstar lstar e c' (Nat.lt_trans hc'c hgt))
                (Γ := [bDiff u lstar c', bLexLtAt kstar lstar e, Hl, Hk, W, bMat v c]) (Δ := [])
              exact (PKTDerives.negR (bDiff u lstar c') hc2 (by pkt_depth) (by pkt_size)).steps_le (by omega)
            have hInS0L : PKTDerives (bondyCNF m n) avail d w
                ⟨[bLexLtAt kstar lstar e, Hl, Hk, W, bMat v c], [inS0 lstar]⟩ (40 + n * 165 + 1) :=
              PKTDerives.andR (.neg (bMat lstar c) :: (((List.finRange n).filter fun c' =>
                  decide (c'.val < c.val)).map fun c' => .neg (bDiff u lstar c')))
                (PKTDerivesL.cons hNAl (by rw [List.map_map] at hPreUL ⊢; exact hPreUL))
                (by have := hS0D lstar; simp only [inS0, PKTFormula.depth, PKTFormula.depth.maxDepth] at this
                    pkt_depth)
                (by have := hS0S lstar; simp only [inS0, PKTFormula.size, PKTFormula.size.sumSize] at this; pkt_size)
            have := hS0D lstar; have := hS0S lstar; have := hLtD kstar lstar; have := hLtS kstar lstar
            have hHkD' : (isMaxIn (bLexLt n) inS0 (List.finRange m) kstar).depth ≤ 4 := hHkD
            have hHkS' : (isMaxIn (bLexLt n) inS0 (List.finRange m) kstar).size ≤ E := hHkS
            have hHkNoL : PKTDerives (bondyCNF m n) avail d w ⟨[inS0 lstar, bLexLt n kstar lstar, Hk], []⟩ 10 :=
              pkt_isMaxIn_elim (bLexLt n) inS0 (List.finRange m) kstar lstar (List.mem_finRange lstar)
                (Nat.le_trans hHkD' (by omega)) (by omega) (by omega) (by omega)
            have hc1 := pkt_cut' (bLexLt n kstar lstar) hHl_lt hHkNoL (Γ := [Hl, Hk, inS0 lstar]) (Δ := [])
            exact (pkt_cut' (inS0 lstar) hInS0L hc1 (Γ := [bLexLtAt kstar lstar e, Hl, Hk, W, bMat v c])
              (Δ := [bCoord m c])).steps_le (by dsimp only [sCase]; omega)
        have hOrD := PKTDerives.orL ((List.finRange n).map (bLexLtAt kstar lstar)) (by
          rw [List.map_map]; exact PKTDerivesL.of_forall_mem (List.finRange n) (fun e =>
            ⟨[bLexLtAt kstar lstar e, Hl, Hk, W, bMat v c], [bCoord m c]⟩) sCase fun e _ => hCaseD e)
          (by have := maxDepth_bLexLtAt_le n kstar lstar; pkt_depth)
          (by have := sumSize_bLexLtAt_le n kstar lstar; pkt_size)
        have hcommD : sCase * (List.finRange n).length = n * sCase := (by rw [List.length_finRange, Nat.mul_comm])
        have := hLtD kstar lstar; have := hLtS kstar lstar
        exact (pkt_cut' (bLexLt n kstar lstar) hHl_lt hOrD (Γ := [Hl, Hk, W, bMat v c]) (Δ := [bCoord m c])).steps_le
          (by omega)
      have hOrL := PKTDerives.orL ((List.finRange m).map (bLexSucc n kstar)) (by
        rw [List.map_map]; exact PKTDerivesL.of_forall_mem (List.finRange m) (fun lstar =>
          ⟨[bLexSucc n kstar lstar, Hk, W, bMat v c], [bCoord m c]⟩) (n * sCase + 20) fun lstar _ => hFromL lstar)
        (by pkt_depth) (by pkt_size)
      have hcommL : (n * sCase + 20) * (List.finRange m).length = m * (n * sCase + 20) :=
        (by rw [List.length_finRange, Nat.mul_comm])
      have hm20 : m * (n * sCase + 20) ≤ m * (n * sCase + 24) := Nat.mul_le_mul_left m (by omega)
      exact (pkt_cut' (.orList ((List.finRange m).map (bLexSucc n kstar))) hExL hOrL
        (Γ := [Hk, W, bMat v c]) (Δ := [bCoord m c])).steps_le (by omega)
    have hOrK := PKTDerives.orL ((List.finRange m).map (isMaxIn (bLexLt n) inS0 (List.finRange m))) (by
      rw [List.map_map]; exact PKTDerivesL.of_forall_mem (List.finRange m) (fun kstar =>
        ⟨[isMaxIn (bLexLt n) inS0 (List.finRange m) kstar, W, bMat v c], [bCoord m c]⟩)
        (sMax + m * (n * sCase + 24) + 180 * n + 100) (fun kstar _ => hFromK kstar)) (by pkt_depth) (by pkt_size)
    have hcommK : (sMax + m * (n * sCase + 24) + 180 * n + 100) * (List.finRange m).length =
        m * (sMax + m * (n * sCase + 24) + 180 * n + 100) := (by rw [List.length_finRange, Nat.mul_comm])
    exact (pkt_cut' (.orList ((List.finRange m).map (isMaxIn (bLexLt n) inS0 (List.finRange m)))) hExK hOrK
      (Γ := [W, bMat v c]) (Δ := [bMat u c, bCoord m c])).steps_le (by dsimp only [sDir]; omega)
  have hFromWit : ∀ p ∈ orderedPairs m,
      PKTDerives (bondyCNF m n) avail d w ⟨[.var (bondyWitVar c p.1 p.2)], [bCoord m c]⟩ (2 * sDir + 18 * n + 80) := by
    rintro ⟨i, j⟩ hp; have hij := mem_orderedPairs.mp hp; have hne : i ≠ j :=
      fun h => Nat.ne_of_lt hij (congrArg Fin.val h)
    let W := PKTFormula.var (bondyWitVar c i j); have hWd : W.depth = 0 := rfl; have hWs : W.size = 1 := rfl
    have hCol : ∀ c' : Fin n, c' ≠ c → PKTDerives (bondyCNF m n) avail d w ⟨[W, bDiff i j c'], []⟩ 12 :=
      fun c' hc' => by
      have hcl : ([⟨bondyWitVar c i j, false⟩, ⟨bondyDiffVar i j c', false⟩] : Clause _) ∈ bondyCNF m n := by
        simp only [bondyCNF, bondyCollisionClauses, List.mem_append]; right
        simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact ⟨c, (i, j), hp, c', hc', rfl⟩
      rw [show bDiff i j c' = .var (bondyDiffVar i j c') by simp [bDiff, hij]]
      exact (pkt_clause_conflict hcl (by omega) (by omega)).steps_le (by omega)
    have := depth_bDiff i j c; have := size_bDiff i j c
    have hMdDiff := maxDepth_map_le 0 (bDiff i j) (List.finRange n) fun x _ => by simp [depth_bDiff]
    have hSsDiff : PKTFormula.size.sumSize ((List.finRange n).map (bDiff i j)) ≤ n := by
      have := sumSize_map_le 1 (bDiff i j) (List.finRange n) (fun x _ => by simp [size_bDiff])
      rw [List.length_finRange] at this; omega
    have hW_diffC : PKTDerives (bondyCNF m n) avail d w ⟨[W], [bDiff i j c]⟩ (15 * n + 10) := by
      have hOrD : PKTDerives (bondyCNF m n) avail d w
          ⟨[.orList ((List.finRange n).map (bDiff i j)), W], [bDiff i j c]⟩ (14 * (List.finRange n).length + 1) :=
        PKTDerives.orL ((List.finRange n).map (bDiff i j)) (by
          rw [List.map_map]; refine PKTDerivesL.of_forall_mem (List.finRange n)
            (fun c' => ⟨[bDiff i j c', W], [bDiff i j c]⟩) 14 fun c' _ => ?_
          have := depth_bDiff i j c'; have := size_bDiff i j c'; by_cases he : c' = c
          · have hDc' := depth_bDiff i j c'; have hSc' := size_bDiff i j c'; rw [he] at hDc' hSc' ⊢
            exact (PKTDerives.ax (bDiff i j c) (by simp) (by simp) (by pkt_depth) (by pkt_size)).steps_le (by omega)
          · exact (pkt_struct' (hCol c' he) (Γ := [bDiff i j c', W]) (Δ := [bDiff i j c])).steps_le (by omega))
          (by pkt_depth) (by pkt_size)
      have hcomm : 14 * (List.finRange n).length = 14 * n := (by rw [List.length_finRange])
      have hDis := bondy_distinct_or (m := m) (n := n) (avail := avail) (d := d) (w := w)
        (by omega) (by omega) hne
      exact (pkt_cut' (.orList ((List.finRange n).map (bDiff i j))) hDis hOrD
        (Γ := [W]) (Δ := [bDiff i j c])).steps_le (by omega)
    have hD1 := hDir W i j hWd hWs hCol
    have hD2 := hDir W j i hWd hWs (fun c' hc' => by rw [bDiff_comm j i c']; exact hCol c' hc')
    obtain ⟨h00, h11, _, _⟩ := bondy_diff_laws (avail := avail) (d := d) (w := w) (by omega) (by omega) i j c
    have hA_or := pkt_cut' (bMat j c) h00 hD1 (Γ := [W, bDiff i j c]) (Δ := [bMat i c, bCoord m c])
    have hA_imp := pkt_cut' (bMat j c) hD2 h11 (Γ := [W, bDiff i j c, bMat i c]) (Δ := [bCoord m c])
    have hFromDiff := pkt_cut' (bMat i c) hA_or hA_imp (Γ := [W, bDiff i j c]) (Δ := [bCoord m c])
    exact (pkt_cut' (bDiff i j c) hW_diffC hFromDiff (Γ := [W]) (Δ := [bCoord m c])).steps_le (by omega)
  have hMdW := maxDepth_map_le 0 (fun p : Fin m × Fin m => PKTFormula.var (bondyWitVar c p.1 p.2))
    (orderedPairs m) fun _ _ => Nat.le_refl 0
  have hSsW : PKTFormula.size.sumSize ((orderedPairs m).map fun p => .var (bondyWitVar c p.1 p.2)) ≤ m * m * E := by
    have := sumSize_map_le 1 (fun p : Fin m × Fin m => PKTFormula.var (bondyWitVar c p.1 p.2)) (orderedPairs m)
      fun _ _ => Nat.le_refl 1
    have := orderedPairs_length_le m; have : m * m ≤ m * m * E := Nat.le_mul_of_pos_right _ (by dsimp only [E]; omega)
    omega
  have hC3 : PKTDerives (bondyCNF m n) avail d w ⟨[], [.orList ((orderedPairs m).map
      fun p => .var (bondyWitVar c p.1 p.2))]⟩ 1 := by
    have hcl : ((orderedPairs m).map fun p => ⟨bondyWitVar c p.1 p.2, true⟩ : Clause _) ∈ bondyCNF m n := by
      simp only [bondyCNF, bondyNonRedundantClauses, List.mem_append]; left; right
      exact List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩
    have hEq : clauseToPKT ((orderedPairs m).map fun p => ⟨bondyWitVar c p.1 p.2, true⟩) =
        .orList ((orderedPairs m).map fun p => .var (bondyWitVar c p.1 p.2)) := by
      simp [clauseToPKT, litToPKT, List.map_map, Function.comp_def]
    rw [← hEq]; exact PKTDerives.hyp hcl (by omega) (by rw [hEq]; simp only [PKTFormula.size]; omega)
  have hOrW := PKTDerives.orL ((orderedPairs m).map fun p => .var (bondyWitVar c p.1 p.2)) (by
    rw [List.map_map]; exact PKTDerivesL.of_forall_mem (orderedPairs m)
      (fun p => ⟨[.var (bondyWitVar c p.1 p.2)], [bCoord m c]⟩) (2 * sDir + 18 * n + 80) hFromWit)
    (by pkt_depth) (by pkt_size)
  have hFin := pkt_cut' (.orList ((orderedPairs m).map fun p => .var (bondyWitVar c p.1 p.2))) hC3 hOrW
    (Γ := []) (Δ := [bCoord m c]); refine ⟨_, (bondy_pkt_poly_bounds m n).2, hFin⟩
private theorem bondy_tc0_poly_bound_N {m n N Ku : Nat}
    (hm2 : m + 2 ≤ N) (hn2 : n + 2 ≤ N) (hN : 2 ≤ N) (hKu : Ku ≤ 2 ^ 30 * N ^ 16) :
    let S := n * (2 * n + 4) + 1; let E := (m + 2) * (2 * S + 4); let w := 16 * (m * m * n + m + 2) * E + 200
    (n * (2 ^ 24 * N ^ 12 + 3) + 2 +
      (14 * (n + 1) * (n + 1) + 3 * n + 2) + 3 + Ku + 3 + 1) * w + 1 ≤
      2 ^ 42 * N ^ 24 := by
  intro S E w; have hmN : m ≤ N := (by omega); have hn : n + 1 ≤ N := (by omega); have hnN : n ≤ N := (by omega)
  have h1 : 1 ≤ N := (by omega); have hpos : ∀ a, 1 ≤ N ^ a := fun a => Nat.pow_pos h1
  have hpow : ∀ a b, a ≤ b → N ^ a ≤ N ^ b := fun a b h => Nat.pow_le_pow_right h1 h; have hE_le : E ≤ 8 * N ^ 3 := by
    have h := (Nat.mul_le_mul hn (show 2 * n + 4 ≤ 2 * N by omega)).trans_eq (show N * (2 * N) = 2 * N ^ 2 by ring)
    have hsucc : (n + 1) * (2 * n + 4) = n * (2 * n + 4) + (2 * n + 4) := Nat.succ_mul _ _
    have hS : n * (2 * n + 4) + 1 ≤ 2 * N ^ 2 := by have := hpos 2; omega
    have hE1 := (Nat.mul_le_mul hm2 (show 2 * (n * (2 * n + 4) + 1) + 4 ≤ 8 * N ^ 2 by have := hpos 2; omega)).trans_eq
      (show N * (8 * N ^ 2) = 8 * N ^ 3 by ring)
    dsimp only [E, S]; exact hE1
  have hw_le : w ≤ 2 ^ 10 * N ^ 6 := by
    have h3 := (Nat.mul_le_mul (Nat.mul_le_mul hmN hmN) hnN).trans_eq (show N * N * N = N ^ 3 by ring)
    have hm2_3 : m + 2 ≤ N ^ 3 := hm2.trans (Nat.le_self_pow (by decide : 3 ≠ 0) N)
    have h2 := (Nat.mul_le_mul (show 16 * (m * m * n + m + 2) ≤ 32 * N ^ 3 by omega) hE_le).trans_eq
      (show 32 * N ^ 3 * (8 * N ^ 3) = 256 * N ^ 6 by ring)
    have := hpos 6; dsimp only [w]; omega
  have hK_le : n * (2 ^ 24 * N ^ 12 + 3) + 2 + (14 * (n + 1) * (n + 1) + 3 * n + 2) + 3 + Ku + 3 + 1 ≤
      2 ^ 31 * N ^ 16 := by
    have hA := ((Nat.mul_le_mul hnN (show 2 ^ 24 * N ^ 12 + 3 ≤ 2 ^ 25 * N ^ 12 by have := hpos 12; omega)).trans_eq
      (show N * (2 ^ 25 * N ^ 12) = 2 ^ 25 * N ^ 13 by ring)).trans (Nat.mul_le_mul_left _ (hpow 13 16 (by decide)))
    have h2 : 14 * (n + 1) * (n + 1) ≤ 14 * N ^ 2 := by
      have hsq := (Nat.mul_le_mul hn hn).trans_eq (show N * N = N ^ 2 by ring)
      exact (Nat.mul_assoc 14 (n + 1) (n + 1)).symm ▸ (Nat.mul_le_mul_left 14 hsq)
    have hB := h2.trans (Nat.mul_le_mul_left _ (hpow 2 16 (by decide)))
    have hC := Nat.mul_le_mul_left 3 (hnN.trans (Nat.le_self_pow (by decide : 16 ≠ 0) N))
    have h11 := Nat.le_mul_of_pos_right 11 (hpos 16); have hsum := Nat.le_trans (Nat.le_of_eq (by ring :
        n * (2 ^ 24 * N ^ 12 + 3) + 2 + (14 * (n + 1) * (n + 1) + 3 * n + 2) + 3 + Ku + 3 + 1 =
        n * (2 ^ 24 * N ^ 12 + 3) + 14 * (n + 1) * (n + 1) + 3 * n + Ku + 11))
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hA hB) hC) hKu) h11)
    exact hsum.trans (by simp only [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide))
  have hProd := (Nat.mul_le_mul hK_le hw_le).trans_eq
    (show 2 ^ 31 * N ^ 16 * (2 ^ 10 * N ^ 6) = 2 ^ 41 * N ^ 22 by ring)
  have hM1 := hProd.trans (Nat.mul_le_mul_left _ (hpow 22 24 (by decide)))
  exact (Nat.add_le_add hM1 ((hpos 24).trans_eq (Nat.one_mul _).symm)).trans
    (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide))
/-- Isolated polynomial arithmetic bound for `tc0Frege_proves_bondy_poly`. -/
private theorem bondy_tc0_poly_bound {m n Ku : Nat} (hKu : Ku ≤ 2 ^ 30 * (m + n + 2) ^ 16) :
    let S := n * (2 * n + 4) + 1; let E := (m + 2) * (2 * S + 4); let w := 16 * (m * m * n + m + 2) * E + 200
    (n * (2 ^ 24 * (m + n + 2) ^ 12 + 3) + 2 +
      (14 * (n + 1) * (n + 1) + 3 * n + 2) + 3 + Ku + 3 + 1) * w + 1 ≤ 2 ^ 42 * (m + n + 2) ^ 24 :=
  @bondy_tc0_poly_bound_N m n (m + n + 2) Ku (by omega) (by omega) (by omega) hKu
/-- **Constant-Depth `TC⁰`-Frege Polynomial Upper Bound for Bondy's Theorem:**
For all `1 ≤ m ≤ n`, `bondyCNF m n` admits an explicit depth-`10` `PKTRefutation` of symbol size
polynomial in `m + n + 2`. -/
theorem tc0Frege_proves_bondy_poly {m n : Nat} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∃ π : PKTRefutation (bondyCNF m n) 10, π.symbolSize ≤ 2 ^ 42 * (m + n + 2) ^ 24 := by
  let S := n * (2 * n + 4) + 1; let E := (m + 2) * (2 * S + 4); let w := 16 * (m * m * n + m + 2) * E + 200
  have hw : 16 * (m * m * n + m + 2) * ((m + 2) * (2 * (n * (2 * n + 4) + 1) + 4)) + 200 ≤ w := Nat.le_refl _
  obtain ⟨Ku, hKu, hUB⟩ := bondy_pkt_upper_bound (m := m) (n := n) (avail := []) (d := 10) (w := w)
    hm (Nat.le_refl 10) hw
  have hAllC : ∀ c : Fin n, PKTDerives (bondyCNF m n) [] 10 w ⟨[], [bCoord m c]⟩ (2 ^ 24 * (m + n + 2) ^ 12) := by
    intro c; obtain ⟨_, hKl, hLB⟩ := bondy_pkt_lower_bound (m := m) (n := n) (avail := []) (d := 10) (w := w)
      (Nat.le_refl 10) hw c; exact hLB.steps_le hKl
  have hCoordS : PKTFormula.size.sumSize ((List.finRange n).map (bCoord m)) ≤ m * m * n * E + n := by
    have haux : ∀ cs : List (Fin n), PKTFormula.size.sumSize (cs.map (bCoord m)) =
        PKTFormula.size.sumSize (cs.flatMap (bCoordEdges m)) + cs.length := by
      intro cs; induction cs with | nil => simp [PKTFormula.size.sumSize] | cons c rs ih =>
        simp only [List.map_cons, List.flatMap_cons, PKTFormula.size.sumSize, bCoord, PKTFormula.size,
          PKTFormula.sumSize_append, List.length_cons, ih]; omega
    have hFlat : PKTFormula.size.sumSize ((List.finRange n).flatMap (bCoordEdges m)) ≤ m * m * n * E := by
      have hs : ∀ xs : List (PKTFormula (bondyNumVars m n)), (∀ f ∈ xs, f.size ≤ E) →
          PKTFormula.size.sumSize xs ≤ xs.length * E := by
        intro xs hxs; induction xs with | nil => simp [PKTFormula.size.sumSize] | cons a rs ih =>
          simp only [PKTFormula.size.sumSize, List.length_cons, Nat.succ_mul]
          have := hxs a List.mem_cons_self; have := ih fun x hx => hxs x (List.mem_cons_of_mem _ hx); omega
      have h1 := hs ((List.finRange n).flatMap (bCoordEdges m)) fun f hf => by
        obtain ⟨c, _, hf⟩ := List.mem_flatMap.mp hf
        simp only [bCoordEdges, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hf
        rcases hf with ⟨i, j, rfl⟩; exact size_bEdge_le i j c
      have hlen : ((List.finRange n).flatMap (bCoordEdges m)).length = m * m * n := by
        simp only [bCoordEdges, List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
          List.sum_replicate, smul_eq_mul]; ring
      rwa [hlen] at h1
    rw [haux, List.length_finRange]; omega
  have hCoordD : PKTFormula.depth.maxDepth ((List.finRange n).map (bCoord m)) ≤ 7 :=
    maxDepth_map_le 7 (bCoord m) (List.finRange n) fun c _ => depth_bCoord_le m c
  have hw_th : 4 * PKTFormula.size.sumSize ((List.finRange n).map (bCoord m)) + 12 ≤ w := by
    have hnE : n ≤ E := by
      have : n * 1 ≤ n * (2 * n + 4) := Nat.mul_le_mul_left n (by omega)
      have : 2 * S + 4 ≤ (m + 2) * (2 * S + 4) := Nat.le_mul_of_pos_left _ (by omega); dsimp only [E, S] at *; omega
    have h1 : m * m * n * E + E ≤ (m * m * n + m + 2) * E := by
      have ha : (m * m * n + 1) * E = m * m * n * E + E := (by ring)
      have hb : (m * m * n + 1) * E ≤ (m * m * n + m + 2) * E := Nat.mul_le_mul_right E (by omega); omega
    dsimp only [w]; rw [Nat.mul_assoc]; omega
  have hAllTrue := pkt_th_of_all_true (cnf := bondyCNF m n) (avail := []) (d := 10) (w := w)
    (s := 2 ^ 24 * (m + n + 2) ^ 12) ((List.finRange n).map (bCoord m))
    (fun f hf => by obtain ⟨c, _, rfl⟩ := List.mem_map.mp hf; exact hAllC c) (by omega) hw_th
  rw [List.length_map, List.length_finRange] at hAllTrue
  have hMono := pkt_th_mono (cnf := bondyCNF m n) (avail := []) (d := 10) (w := w)
    (a := m) (b := n) ((List.finRange n).map (bCoord m)) hmn (by omega) hw_th
  have hGeM := pkt_cut (.th n ((List.finRange n).map (bCoord m))) hAllTrue hMono
    (Γ := []) (Δ := [.th m ((List.finRange n).map (bCoord m))]) nofun (by pkt_mem) (by pkt_mem) (fun z hz => hz)
    (by pkt_depth) (by pkt_depth) (by pkt_size)
  obtain ⟨π, _, hSym⟩ := (PKTDerives.cutR1 hGeM hUB (by pkt_depth) (by pkt_depth) (by pkt_size)).toRefutation
    (by dsimp only [w]; omega)
  simp only [List.length_map, List.length_finRange] at hSym; exact ⟨π, Nat.le_trans hSym (bondy_tc0_poly_bound hKu)⟩
/-- **Unrestricted Gentzen `Frege` Polynomial Upper Bound for Bondy's Theorem:**
Compiles `tc0Frege_proves_bondy_poly` through `TC0Frege.tc0_frege_to_frege` into an unrestricted
`FregeRefutation (bondyCNF m n)` of explicit polynomial symbol size in `m + n + 2`. -/
theorem frege_proves_bondy_poly {m n : Nat} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∃ π : FregeRefutation (bondyCNF m n),
      π.symbolSize ≤ 2 ^ 51 * 8192 ^ 10 * (2 ^ 42 * (m + n + 2) ^ 24 + 2) ^ 98 := by
  obtain ⟨π0, hπ0⟩ := tc0Frege_proves_bondy_poly hm hmn; obtain ⟨π, hπ⟩ := tc0_frege_to_frege π0
  exact ⟨π, Nat.le_trans hπ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 98))⟩
/-- **Hilbert-Style `Frege` Polynomial Upper Bound for Bondy's Theorem:**
Compiles `frege_proves_bondy_poly` through `PKFregeToFregeCompiler.pkFregeToFrege` into a standard
Hilbert-style `FregeProof (bondyCNF m n)` of polynomial step count in `m + n + 2`. -/
theorem hilbertFrege_proves_bondy_poly :
    ∃ C k : Nat, ∀ {m n : Nat}, 1 ≤ m → m ≤ n → ∃ π : FregeProof (bondyCNF m n), π.size ≤ C * (m + n + 2) ^ k := by
  obtain ⟨c_s, _, hpk⟩ := PKFregeToFregeCompiler.pkFregeToFrege_bounds
  refine ⟨c_s * (2 ^ 51 * 8192 ^ 10 * (2 ^ 43) ^ 98) ^ 3, 24 * 98 * 3, fun {m n} hm hmn => ?_⟩
  exact hilbert_of_frege_poly (bondyCNF m n) (fun π => (hpk π).1) (frege_proves_bondy_poly hm hmn)
    (by have : 1 ≤ (m + n + 2) ^ 24 := Nat.pow_pos (by omega); omega)
/-! ## Section 2: Local LYM Shadow Inequality & Sperner's Theorem in `PKT` & `Frege` -/
/-- General bipartite double-counting permutation: iterating `(x, y)` with `p x y = true` over
`xs` then `ys` is a permutation of iterating over `ys` then `xs`. -/
theorem list_bipartite_perm {α β γ : Type} (xs : List α) (ys : List β) (p : α → β → Bool) (f : α → β → γ) :
    (xs.flatMap fun x => (ys.filter (p x)).map (f x)).Perm
      (ys.flatMap fun y => (xs.filter fun x => p x y).map fun x => f x y) := by
  induction xs with
  | nil =>
      have h0 : ∀ zs : List β, zs.flatMap (fun _ => ([] : List γ)) = [] := fun zs => by
        induction zs with | nil => rfl | cons _ _ ih => exact ih
      simp [h0]
  | cons x xs ih =>
      have hstep : ∀ (zs : List β) (g : β → List γ), ((zs.filter (p x)).map (f x) ++ zs.flatMap g).Perm
          (zs.flatMap fun y => (if p x y then [f x y] else []) ++ g y) := fun zs g => by
        induction zs with | nil => simp | cons y zs ihz =>
          simp only [List.filter_cons, List.flatMap_cons]; cases hxy : p x y <;>
            simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.map_cons, List.cons_append]
          · rw [← List.append_assoc]; exact (List.Perm.append_right _ List.perm_append_comm).trans
              (by rw [List.append_assoc]; exact List.Perm.append_left (g y) ihz)
          · apply List.Perm.cons; rw [← List.append_assoc]
            exact (List.Perm.append_right _ List.perm_append_comm).trans
              (by rw [List.append_assoc]; exact List.Perm.append_left (g y) ihz)
      simp only [List.flatMap_cons]; refine ((List.Perm.append_left _ ih).trans (hstep ys _)).trans ?_
      have hfin : ∀ y : β, (if p x y then [f x y] else []) ++ ((xs.filter fun z => p z y).map fun z => f z y) =
          ((x :: xs).filter fun z => p z y).map fun z => f z y := fun y => by
        simp only [List.filter_cons]; cases h : p x y <;> simp [h]
      simp_rw [hfin]; exact List.Perm.refl _
private theorem list_finRange_filter_length {α : Type} (L : List α) (q : α → Bool) :
    ((List.finRange L.length).filter fun i => q L[i.val]).length = (L.filter q).length := by
  have hmap : (List.finRange L.length).map (fun i : Fin L.length => L[i.val]) = L :=
    List.ext_getElem (by simp) fun i h1 h2 => by simp
  have hf := congrArg (List.filter q) hmap; rw [List.filter_map] at hf
  have hlen := congrArg List.length hf; rw [List.length_map] at hlen; simpa [Function.comp_def] using hlen
/-- Number of `(k - 1)`-subsets `B` in `kSubsetsList n (k - 1)` contained in a `k`-subset `A` equals `k`. -/
theorem kSubsetsList_sub_filter_length (n k : Nat) (hk : 1 ≤ k) (A : Finset (Fin n)) (hA : A.card = k) :
    ((kSubsetsList n (k - 1)).filter fun B => decide (B ⊆ A)).length = k := by
  let Bs := kSubsetsList n (k - 1)
  have hnd : (Bs.filter fun B => decide (B ⊆ A)).Nodup := (kSubsetsList_nodup n (k - 1)).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hEq : (Bs.filter fun B => decide (B ⊆ A)).toFinset = A.powersetCard (k - 1) := by
    ext B; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_powersetCard, Bs,
      mem_kSubsetsList_iff]; exact And.comm
  rw [hEq, Finset.card_powersetCard, hA]; have hkk : k = (k - 1) + 1 := (by omega)
  conv_lhs => arg 1; rw [hkk]
  rw [Nat.choose_succ_self_right]; omega
/-- Index-filtered form of `kSubsetsList_sub_filter_length`. -/
theorem kSubsetsList_sub_count (n k : Nat) (hk : 1 ≤ k) (A : Finset (Fin n)) (hA : A.card = k) :
    ((List.finRange (kSubsetsList n (k - 1)).length).filter fun b =>
      decide ((kSubsetsList n (k - 1)).get b ⊆ A)).length = k := by
  let Bs := kSubsetsList n (k - 1); rw [show (kSubsetsList n (k - 1)).get = (Bs[·.val]) from rfl]
  rw [list_finRange_filter_length _ (fun B => decide (B ⊆ A))]; exact kSubsetsList_sub_filter_length n k hk A hA
/-- Number of `(k + 1)`-subsets `A` in `kSubsetsList n (k + 1)` containing a `k`-subset `B` equals `n - k`. -/
theorem kSubsetsList_sup_filter_length (n k : Nat) (hk : k < n) (B : Finset (Fin n)) (hB : B.card = k) :
    ((kSubsetsList n (k + 1)).filter fun A => decide (B ⊆ A)).length = n - k := by
  let As := kSubsetsList n (k + 1)
  have hnd : (As.filter fun A => decide (B ⊆ A)).Nodup := (kSubsetsList_nodup n (k + 1)).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hbij : ((As.filter fun A => decide (B ⊆ A)).toFinset).card = ((Finset.univ \ B).powersetCard 1).card := by
    refine Finset.card_bij (fun A _ => A \ B) ?_ ?_ ?_
    · intro A hA; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, As, mem_kSubsetsList_iff] at hA
      rw [Finset.mem_powersetCard]
      have hdis : Disjoint B (A \ B) := Finset.disjoint_left.mpr fun z hzB hzS => (Finset.mem_sdiff.mp hzS).2 hzB
      have hc : (A \ B).card = 1 := by
        have hsum := Finset.card_union_of_disjoint hdis
        rw [Finset.union_sdiff_of_subset hA.2, hA.1, hB] at hsum; omega
      exact ⟨fun z hz => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hz).2⟩, hc⟩
    · intro A₁ hA₁ A₂ hA₂ heq; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hA₁ hA₂
      rw [← Finset.union_sdiff_of_subset hA₁.2, ← Finset.union_sdiff_of_subset hA₂.2, heq]
    · intro C hC; rw [Finset.mem_powersetCard] at hC
      have hdisj : Disjoint B C := Finset.disjoint_left.mpr fun z hzB hzC => (Finset.mem_sdiff.mp (hC.1 hzC)).2 hzB
      refine ⟨B ∪ C, ?_, Finset.union_sdiff_cancel_left hdisj⟩
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, As, mem_kSubsetsList_iff]
      rw [Finset.card_union_of_disjoint hdisj, hB, hC.2]; exact ⟨rfl, Finset.subset_union_left⟩
  rw [hbij, Finset.card_powersetCard, Nat.choose_one_right]; have hdis : Disjoint B (Finset.univ \ B) :=
    Finset.disjoint_left.mpr fun z hzB hzS => (Finset.mem_sdiff.mp hzS).2 hzB
  have hsum := Finset.card_union_of_disjoint hdis
  rw [Finset.union_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin, hB] at hsum; omega
/-- Index-filtered form of `kSubsetsList_sup_filter_length`. -/
theorem kSubsetsList_sup_count (n k : Nat) (hk : k < n) (B : Finset (Fin n)) (hB : B.card = k) :
    ((List.finRange (kSubsetsList n (k + 1)).length).filter fun a =>
      decide (B ⊆ (kSubsetsList n (k + 1)).get a)).length = n - k := by
  let As := kSubsetsList n (k + 1); rw [show (kSubsetsList n (k + 1)).get = (As[·.val]) from rfl]
  rw [list_finRange_filter_length _ (fun A => decide (B ⊆ A))]; exact kSubsetsList_sup_filter_length n k hk B hB
private theorem list_map_const_eq_replicate {α β : Type} (x : β) :
    ∀ ys : List α, (ys.map fun _ => x) = List.replicate ys.length x
  | [] => rfl | _ :: ys => congrArg (x :: ·) (list_map_const_eq_replicate x ys)
private theorem maxDepth_vars_le {V : Nat} (xs : List (PKTFormula V)) (hv : ∀ f ∈ xs, f.depth = 0) :
    PKTFormula.depth.maxDepth xs ≤ 0 := (PKTFormula.maxDepth_le_iff _ _).mpr fun f hf => by rw [hv f hf]
private theorem sumSize_vars_le {V : Nat} (xs : List (PKTFormula V)) (hv : ∀ f ∈ xs, f.size = 1) :
    PKTFormula.size.sumSize xs ≤ xs.length := by simpa using sumSize_le_of_forall 1 xs fun f hf => (hv f hf).le
private theorem sumOnesStepCost_le_poly {B M s U : Nat} (hB : B + 3 ≤ U) (hM : M + 2 ≤ U) (hU : 2 ≤ U) :
    sumOnesStepCost B M s ≤ s + 128 * U ^ 4 := by
  have hM3 : (M + 2) * (M + 2) * (M + 2) ≤ U ^ 3 := (Nat.mul_le_mul (Nat.mul_le_mul hM hM) hM).trans_eq (by ring)
  have hBM : (B + 2) * (M + 2) ≤ U ^ 3 := (Nat.mul_le_mul (by omega : B + 2 ≤ U) hM).trans
    ((Nat.mul_le_mul_left U (Nat.le_mul_of_pos_right U (by omega : 0 < U))).trans_eq (by ring))
  have hProd : (M + 1) * (60 * ((M + 2) * (M + 2) * (M + 2)) + 20 * (B + 2) * (M + 2)) ≤ 80 * U ^ 4 := by
    have ha : 20 * (B + 2) * (M + 2) = 20 * ((B + 2) * (M + 2)) := Nat.mul_assoc _ _ _
    exact (Nat.mul_le_mul (show M + 1 ≤ U by omega)
      (show 60 * ((M + 2) * (M + 2) * (M + 2)) + 20 * (B + 2) * (M + 2) ≤ 80 * U ^ 3 by omega)).trans_eq (by ring)
  have h1 := Nat.pow_pos (by omega : 1 ≤ U) (n := 4); have hU1 := Nat.le_self_pow (by decide : 4 ≠ 0) U
  change s + (M + 1) * (60 * ((M + 2) * (M + 2) * (M + 2)) + 20 * (B + 2) * (M + 2)) + 28 * (M + 1) + 20 ≤
    s + 128 * U ^ 4; omega
private theorem collapseBlockStepCost_le_poly {K M s Nk U : Nat} (hKN : K + 1 ≤ Nk) (hBM : K * M + K + M + 3 ≤ U)
    (hM : M + 2 ≤ U) (hU : 2 ≤ U) : collapseBlockStepCost K M s ≤ Nk * (2 * s + 512 * U ^ 4 + 20) + 4 := by
  have hsub := subaddBudget_le_poly hBM hM hU; dsimp only [collapseBlockStepCost]
  have hm := Nat.mul_le_mul hKN (show 2 * s + 2 * subaddBudget (K * M + K + M) M + 20 ≤ 2 * s + 512 * U ^ 4 + 20 by
      omega); omega
private theorem perm_budget_le {L K N : Nat} (hL : L ≤ N) (hK : K + 1 ≤ N) (h1 : 1 ≤ N) :
    160 * (L + 1) * (L + 4) * (L + 4) * (K + 1) ≤ 10240 * N ^ 4 := by
  have hL1 : L + 1 ≤ 2 * N := (by omega); have hL4 : L + 4 ≤ 5 * N := (by omega)
  have h8 : 160 * (2 * N) * (5 * N) * (5 * N) * N = 8000 * N ^ 4 := (by ring)
  have h2 : 8000 * N ^ 4 ≤ 10240 * N ^ 4 := Nat.mul_le_mul_right _ (by decide)
  exact ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 160 hL1) hL4) hL4) hK).trans_eq
    h8).trans h2
/-- Generic `PKT` pigeonhole-to-membership reduction (`cTot` + `cInj` + `cMem` ⇒ `Th_M(xs)`):
shared by both `localLymShadowCNF` and `spernerAntichainCNF` at depth `1`. -/
private theorem bdd_mul2 {a b U : Nat} (ha : a ≤ U) (hb : b ≤ U) : a * b ≤ U ^ 2 :=
  (Nat.mul_le_mul ha hb).trans_eq (by ring)
private theorem bipartite_var_grid_props {V M L : Nat} (v : Fin M → Fin L → Fin V) :
    let flatR := (List.finRange M).flatMap fun i => (List.finRange L).map fun j => PKTFormula.var (v i j)
    let flatC := (List.finRange L).flatMap fun j => (List.finRange M).map fun i => PKTFormula.var (v i j)
    flatR.Perm flatC ∧ flatR.length = M * L ∧ flatC.length = M * L ∧
      PKTFormula.depth.maxDepth flatR ≤ 0 ∧ PKTFormula.depth.maxDepth flatC ≤ 0 ∧
      PKTFormula.size.sumSize flatR ≤ M * L ∧ PKTFormula.size.sumSize flatC ≤ M * L := by
  intro flatR flatC; have hL : flatR.length = M * L := by simp [flatR, List.length_flatMap]
  have hP : flatR.Perm flatC := by
    simpa only [flatR, flatC, flatMap_eq_flatten_map, List.map_map, Function.comp_def] using
      flatten_map_comm_perm (List.finRange M) (List.finRange L) fun i j => PKTFormula.var (v i j)
  have hCL : flatC.length = M * L := by rw [← hP.length_eq, hL]
  have hRD : PKTFormula.depth.maxDepth flatR ≤ 0 := maxDepth_vars_le flatR fun f hf => by
    simp only [flatR, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hf
    rcases hf with ⟨_, _, rfl⟩; rfl
  have hCD : PKTFormula.depth.maxDepth flatC ≤ 0 := by rw [← maxDepth_perm hP]; exact hRD
  have hRS : PKTFormula.size.sumSize flatR ≤ M * L := by
    simpa [hL] using sumSize_vars_le flatR fun f hf => by
      simp only [flatR, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hf
      rcases hf with ⟨_, _, rfl⟩; rfl
  have hCS : PKTFormula.size.sumSize flatC ≤ M * L := by rw [← PKTFormula.sumSize_perm hP]; exact hRS
  exact ⟨hP, hL, hCL, hRD, hCD, hRS, hCS⟩
private theorem pigeonhole_to_x_steps_le {M L sOrTh sCol : Nat} (hM : 1 ≤ M) (hL1 : 1 ≤ L)
    (hsOLe : sOrTh ≤ 40 * (L + 1) * (L + 1) * L + 1)
    (hsCLe : sCol ≤ M * (M * 15 + 5) + 2 + 12 * M + 4) : let N := M + L + 2
    M * sumOnesStepCost M (N ^ 2) (sOrTh + 4) + 2 +
      160 * (M * L + 1) * (M * L + 4) * (M * L + 4) * (M + 1) + 3 +
      (L + 1) * collapseBlockStepCost M (N ^ 2) sCol + 3 ≤ 2 ^ 18 * N ^ 14 := by
  intro N; have hN1 : 1 ≤ N := (by dsimp only [N]; omega)
  have hN3 : 3 ≤ N := (by dsimp only [N]; omega); have hN4 : 4 ≤ N := (by dsimp only [N]; omega)
  have hpow : ∀ a b, a ≤ b → N ^ a ≤ N ^ b := fun a b h => Nat.pow_le_pow_right hN1 h
  have hMN : M ≤ N := (by dsimp only [N]; omega); have hLN : L + 1 ≤ N := (by dsimp only [N]; omega)
  have hP2 := Nat.pow_pos hN1 (n := 2); have hP3 := Nat.pow_pos hN1 (n := 3); have hP8 := Nat.pow_pos hN1 (n := 8)
  have hP12 := Nat.pow_pos hN1 (n := 12); have hP13 := Nat.pow_pos hN1 (n := 13); have hP14 := Nat.pow_pos hN1 (n := 14)
  have hML : M * L + 3 ≤ N ^ 2 := by
    have hsq : N ^ 2 = M * M + 2 * (M * L) + L * L + 4 * M + 4 * L + 4 := (by dsimp only [N]; ring); omega
  have hMN2 : M + 3 ≤ N ^ 2 := (show M + 3 ≤ 3 * N by omega).trans ((Nat.mul_le_mul_right N hN3).trans_eq (by ring))
  have hsO : sOrTh ≤ 41 * N ^ 3 := by
    have h40 := (Nat.mul_le_mul_left 40 (Nat.mul_le_mul (bdd_mul2 hLN hLN) (show L ≤ N by omega))).trans_eq
      (by ring : 40 * (N ^ 2 * N) = 40 * N ^ 3)
    rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h40; omega
  have hsC : sCol ≤ 28 * N ^ 2 := by
    have := bdd_mul2 hMN hMN; have h4N : 4 * N ≤ N ^ 2 := (Nat.mul_le_mul_right N hN4).trans_eq (by ring)
    have h5N2 : 20 * N ≤ 5 * N ^ 2 := (by ring : 20 * N = 5 * (4 * N)) ▸ Nat.mul_le_mul_left 5 h4N
    have : M * (M * 15 + 5) = 15 * (M * M) + 5 * M := (by ring); omega
  have hSumOne := sumOnesStepCost_le_poly (B := M) (M := N ^ 2) (s := sOrTh + 4) (U := 2 * N ^ 2)
    (by omega) (by omega) (by omega)
  have hU3 : M * N ^ 2 + M + N ^ 2 + 3 ≤ 3 * N ^ 3 := by
    have := (Nat.mul_le_mul hMN (Nat.le_refl (N ^ 2))).trans_eq (by ring : N * N ^ 2 = N ^ 3)
    have := hMN.trans (Nat.pow_one N ▸ hpow 1 3 (by decide)); have := hpow 2 3 (by decide); omega
  have hColC := collapseBlockStepCost_le_poly (s := sCol) (show M + 1 ≤ N by dsimp only [N]; omega) hU3
    (by have := hpow 2 3 (by decide); omega) (by omega)
  have hPermB := (perm_budget_le (L := M * L) (K := M) (N := N ^ 2) (by omega)
    (by have := Nat.pow_one N ▸ hpow 1 2 (by decide); omega) hP2).trans_eq
    (by ring : 10240 * (N ^ 2) ^ 4 = 10240 * N ^ 8)
  have ha : (2 * N ^ 2) ^ 4 = 16 * N ^ 8 := (by ring); rw [ha] at hSumOne
  have hSum8 : sumOnesStepCost M (N ^ 2) (sOrTh + 4) ≤ 2100 * N ^ 8 :=
    (by have := Nat.mul_le_mul_left 41 (hpow 3 8 (by decide)); omega)
  have hb : (3 * N ^ 3) ^ 4 = 81 * N ^ 12 := (by ring); rw [hb] at hColC
  have hCol13 : collapseBlockStepCost M (N ^ 2) sCol ≤ 44000 * N ^ 13 := by
    have hs2 : 2 * sCol + 512 * (81 * N ^ 12) + 20 ≤ 42000 * N ^ 12 :=
      (by have := Nat.mul_le_mul_left 2 (hsC.trans (Nat.mul_le_mul_left 28 (hpow 2 12 (by decide)))); omega)
    have := (Nat.mul_le_mul (Nat.le_refl N) hs2).trans_eq (by ring : N * (42000 * N ^ 12) = 42000 * N ^ 13); omega
  have hA := ((Nat.mul_le_mul hMN hSum8).trans_eq (by ring : N * (2100 * N ^ 8) = 2100 * N ^ 9)).trans
    (Nat.mul_le_mul_left 2100 (hpow 9 14 (by decide)))
  have hB := (Nat.mul_le_mul hLN hCol13).trans_eq (by ring : N * (44000 * N ^ 13) = 44000 * N ^ 14)
  have := hpow 8 14 (by decide); omega
private theorem pkt_pigeonhole_to_x {V M L d w : Nat} {cnf : CNF V} {avail : List (PKTSequent V)}
    (pVar : Fin M → Fin L → Fin V) (xVar : Fin L → Fin V) (hM : 1 ≤ M) (hL1 : 1 ≤ L)
    (hTot : ∀ i : Fin M, ((List.finRange L).map fun a => ⟨pVar i a, true⟩) ∈ cnf)
    (hInj : ∀ q ∈ orderedPairs M, ∀ a : Fin L, ([⟨pVar q.1 a, false⟩, ⟨pVar q.2 a, false⟩] : Clause V) ∈ cnf)
    (hMem : ∀ i : Fin M, ∀ a : Fin L, ([⟨pVar i a, false⟩, ⟨xVar a, true⟩] : Clause V) ∈ cnf)
    (hd : 1 ≤ d) (hw : 8 * (M * L + L + 2) + 20 ≤ w) :
    ∃ K : Nat, K ≤ 2 ^ 18 * (M + L + 2) ^ 14 ∧
      PKTDerives cnf avail d w ⟨[], [.th M ((List.finRange L).map fun a => .var (xVar a))]⟩ K := by
  have hM_ML : M ≤ M * L := Nat.le_mul_of_pos_right M hL1
  let pRow : Fin M → List (PKTFormula V) := fun i => (List.finRange L).map fun a => .var (pVar i a)
  let pCol : Fin L → List (PKTFormula V) := fun a => (List.finRange M).map fun i => .var (pVar i a)
  let pCols := (List.finRange L).map pCol; let xs := (List.finRange L).map fun a => PKTFormula.var (xVar a)
  let pFlatR := (List.finRange M).flatMap pRow; let pFlatC := (List.finRange L).flatMap pCol
  have hbg : pFlatR.Perm pFlatC ∧ pFlatR.length = M * L ∧ pFlatC.length = M * L ∧
      PKTFormula.depth.maxDepth pFlatR ≤ 0 ∧ PKTFormula.depth.maxDepth pFlatC ≤ 0 ∧
      PKTFormula.size.sumSize pFlatR ≤ M * L ∧ PKTFormula.size.sumSize pFlatC ≤ M * L := bipartite_var_grid_props pVar
  rcases hbg with ⟨hPerm, hFlatRL, hFlatCL, hFlatRD, hFlatCD, hFlatRS, hFlatCS⟩
  have hXsD : PKTFormula.depth.maxDepth xs ≤ 0 := maxDepth_map_le 0 _ _ fun _ _ => Nat.le_refl 0
  have hXsS : PKTFormula.size.sumSize xs ≤ L := by
    simpa [xs] using sumSize_vars_le xs fun f hf => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl
  let N := M + L + 2; have hN3 : 3 ≤ N := (by dsimp only [N]; omega); have hN1 : 1 ≤ N := (by omega)
  have hML : M * L + 3 ≤ N ^ 2 := by
    have hsq : N ^ 2 = M * M + 2 * (M * L) + L * L + 4 * M + 4 * L + 4 := by dsimp only [N]; ring
    omega
  let sOrTh := 40 * (L + 1) * (L + 1) * L + 1
  have hRow1 : ∀ b ∈ (List.finRange M).map pRow, PKTDerives cnf avail d w ⟨[], [.th 1 b]⟩ (sOrTh + 4) := fun b hb => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb; have hpLen : (pRow i).length = L := by simp [pRow]
    have hpD : PKTFormula.depth.maxDepth (pRow i) ≤ 0 :=
      maxDepth_vars_le (pRow i) fun f hf => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl
    have hpS : PKTFormula.size.sumSize (pRow i) ≤ L := by
      simpa [hpLen] using sumSize_vars_le (pRow i) fun f hf => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl
    have hEq : clauseToPKT ((List.finRange L).map fun a => ⟨pVar i a, true⟩) = .orList (pRow i) := by
      simp [clauseToPKT, litToPKT, pRow, List.map_map, Function.comp_def]
    have hC : PKTDerives cnf avail d w ⟨[], [.orList (pRow i)]⟩ 1 := by
      rw [← hEq]; refine PKTDerives.hyp (hTot i) hd ?_; rw [hEq]; dsimp only [PKTFormula.size]; omega
    have hOr := pkt_orList_imp_th1 (cnf := cnf) (avail := avail) (d := d) (w := w) (pRow i) (by omega) (by omega)
    rw [hpLen] at hOr
    exact (pkt_cut' (.orList (pRow i)) hC hOr (Γ := []) (Δ := [.th 1 (pRow i)])).steps_le (by dsimp only [sOrTh]; omega)
  have hSumOnes := pkt_th_sum_ones (cnf := cnf) (avail := avail) (d := d) (w := w) M (N ^ 2) (sOrTh + 4)
    ((List.finRange M).map pRow) (by simp only [List.length_map, List.length_finRange, Nat.le_refl])
    (by rw [← flatMap_eq_flatten_map]; change pFlatR.length ≤ N ^ 2; rw [hFlatRL]; omega) hRow1
    (by rw [← flatMap_eq_flatten_map]; change PKTFormula.depth.maxDepth pFlatR + 1 ≤ d; omega)
    (by rw [← flatMap_eq_flatten_map]; change 8 * PKTFormula.size.sumSize pFlatR + 20 ≤ w; omega)
  rw [List.length_map, List.length_finRange, ← flatMap_eq_flatten_map] at hSumOnes
  have hPermD := pkt_th_of_perm (cnf := cnf) (avail := avail) (d := d) (w := w) M hPerm (by omega) (by omega)
  have hThC := pkt_cut' (.th M pFlatR) hSumOnes hPermD (Γ := []) (Δ := [.th M pFlatC])
  let sCol := M * (M * 15 + 5) + 2 + 12 * M + 4
  have hColD : ∀ a : Fin L, PKTFormula.depth.maxDepth (pCol a) ≤ 0 := fun _ => maxDepth_map_le 0 _ _ fun _ _ =>
      Nat.le_refl 0
  have hColS : ∀ a : Fin L, PKTFormula.size.sumSize (pCol a) ≤ M := fun a => by
    simpa [pCol] using sumSize_vars_le (pCol a) fun f hf => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl
  have hCol2 : ∀ i (hi : i < pCols.length), PKTDerives cnf avail d w ⟨[.th 2 pCols[i]], []⟩ sCol := fun i hi => by
    simp only [pCols, List.length_map, List.length_finRange] at hi
    simp only [pCols, List.getElem_map, List.getElem_finRange]
    let a : Fin L := ⟨i, hi⟩; have := hColD a; have := hColS a
    have h1 := pkt_th2_refute_of_pairwise (cnf := cnf) (avail := avail) (d := d) (w := w) (s := 11) (pCol a)
      (fun u v hu hv huv => by
        simp only [pCol, List.length_map, List.length_finRange] at hu hv
        simp only [pCol, List.getElem_map, List.getElem_finRange]
        exact pkt_clause_conflict (hInj (⟨u, hu⟩, ⟨v, hv⟩) (mem_orderedPairs.mpr huv) a) hd (by omega))
      (by omega) (by omega)
    simp only [pCol, List.length_map, List.length_finRange] at h1
    refine h1.steps_le ?_; dsimp only [sCol]; rw [show (11 : Nat) + 4 = 15 from rfl]; omega
  have hCol1 : ∀ i (hi : i < pCols.length) (hj : i < xs.length), PKTDerives cnf avail d w
      ⟨[.th 1 pCols[i]], [xs[i]]⟩ sCol := fun i hi _ => by
    simp only [pCols, List.length_map, List.length_finRange] at hi
    simp only [pCols, List.getElem_map, xs, List.getElem_finRange]; let a : Fin L := ⟨i, hi⟩
    have := hColD a; have := hColS a
    have h1 := pkt_th1_elim (cnf := cnf) (avail := avail) (d := d) (w := w) (Γ := []) (Δ := [.var (xVar a)]) (s := 10)
      (pCol a) (fun f hf => by obtain ⟨u, _, rfl⟩ := List.mem_map.mp hf; exact pkt_clause_imp (hMem u a) hd (by omega))
      (by pkt_depth) (by pkt_size)
    simp only [pCol, List.length_map, List.length_finRange] at h1; refine h1.steps_le ?_; dsimp only [sCol]; omega
  have hP2_1 : 1 ≤ N ^ 2 := Nat.pow_pos hN1 (n := 2)
  have hColRow := pkt_impRow_collapse_atMostR (cnf := cnf) (avail := avail) (d := d) (w := w) 1 M (N ^ 2) sCol
    (Nat.le_refl 1) hP2_1 pCols xs (by simp [pCols, xs])
    (by simp only [pCols]; rw [← flatMap_eq_flatten_map]; change pFlatC.length ≤ _; omega) hCol2 hCol1
    (by simp only [pCols]; rw [← flatMap_eq_flatten_map]; change PKTFormula.depth.maxDepth pFlatC + 1 ≤ d; omega)
    (by omega) (by
      simp only [pCols]; rw [← flatMap_eq_flatten_map]
      change 6 * PKTFormula.size.sumSize pFlatC + 6 * PKTFormula.size.sumSize xs + 20 ≤ w; omega)
  have hColM := hColRow.subset fun z hz => by
    rw [List.mem_singleton.mp hz]; have hm := mem_impRowR (R := 1) (K := M) pCols.flatten xs (Nat.le_refl M)
    have hne : M ≠ 0 := (by omega); simp only [hne, ↓reduceIte, Nat.one_mul, show M - 1 + 1 = M by omega] at hm
    dsimp only [pCols] at hm; rwa [← flatMap_eq_flatten_map] at hm
  have hFin := pkt_cut' (.th M pFlatC) hThC hColM (Γ := []) (Δ := [.th M xs]); refine ⟨_, ?_, hFin⟩
  dsimp only [pCols]; simp only [List.length_map, List.length_finRange, hFlatRL]
  exact pigeonhole_to_x_steps_le hM hL1 (Nat.le_refl _) (Nat.le_refl _)
/-- Refute `Th_{R+1} (replicate R a ++ ys)` when `1 ≤ R`, `ys.length ≤ R`, and every `y ∈ ys`
conflicts with `a` (`[a, y] ⇒`). -/
private theorem sumSize_replicate {V : Nat} (a : PKTFormula V) :
    ∀ R : Nat, PKTFormula.size.sumSize (List.replicate R a) = R * a.size
  | 0 => by simp [PKTFormula.size.sumSize]
  | r + 1 => by simp only [List.replicate_succ, PKTFormula.size.sumSize, Nat.succ_mul, sumSize_replicate a r]; omega
private theorem refuteAtMostOneStepCost_mono {B₁ B₂ M₁ M₂ s : Nat} (hB : B₁ ≤ B₂) (hM : M₁ ≤ M₂) :
    refuteAtMostOneStepCost B₁ M₁ s ≤ refuteAtMostOneStepCost B₂ M₂ s := by
  change s + (M₁ + 1) * (100 * ((M₁ + 2) * (M₁ + 2) * (M₁ + 2)) + 20 * (B₁ + 3) * (M₁ + 2)) +
      14 * (M₁ + 1) * (B₁ + 3) + 3 * (B₁ + 2) + 24 ≤
    s + (M₂ + 1) * (100 * ((M₂ + 2) * (M₂ + 2) * (M₂ + 2)) + 20 * (B₂ + 3) * (M₂ + 2)) +
      14 * (M₂ + 1) * (B₂ + 3) + 3 * (B₂ + 2) + 24
  have h1 : (M₁ + 2) * (M₁ + 2) * (M₁ + 2) ≤ (M₂ + 2) * (M₂ + 2) * (M₂ + 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left 20 (by omega : B₁ + 3 ≤ B₂ + 3)) (by omega : M₁ + 2 ≤ M₂ + 2)
  have h3 := Nat.mul_le_mul (Nat.mul_le_mul_left 14 (by omega : M₁ + 1 ≤ M₂ + 1)) (by omega : B₁ + 3 ≤ B₂ + 3)
  have h4 := Nat.mul_le_mul (by omega : M₁ + 1 ≤ M₂ + 1) (Nat.add_le_add (Nat.mul_le_mul_left 100 h1) h2); omega
private theorem pkt_th_refute_bipartite_block {V : Nat} {cnf : CNF V} {avail : List (PKTSequent V)} {d w : Nat}
    (R Rmax s : Nat) (hR : 1 ≤ R) (hRR : R ≤ Rmax) (a : PKTFormula V) (ys : List (PKTFormula V)) (hyLen : ys.length ≤ R)
    (hpair : ∀ y ∈ ys, PKTDerives cnf avail d w ⟨[a, y], []⟩ s) (haD : a.depth + 1 ≤ d)
    (hyD : PKTFormula.depth.maxDepth ys + 1 ≤ d) (hw : 8 * (R * a.size + PKTFormula.size.sumSize ys) + 28 ≤ w) :
    PKTDerives cnf avail d w ⟨[.th (R + 1) (List.replicate R a ++ ys)], []⟩ (2 * subaddBudget Rmax (2 * Rmax) +
      2 * (Rmax * refuteAtMostOneStepCost Rmax Rmax 6 + 14 * (Rmax + 1) * (Rmax + 2) + 3 * (Rmax + 1) + 10) +
      Rmax * (s + 8) + 40) := by
  let rep := List.replicate R a; have hRepLen : rep.length = R := List.length_replicate
  have hRepD : PKTFormula.depth.maxDepth rep ≤ a.depth := by
    rw [PKTFormula.maxDepth_le_iff]; intro f hf; rw [(List.mem_replicate.mp hf).2]
  have hRepS : PKTFormula.size.sumSize rep = R * a.size := sumSize_replicate a R
  have h1a : a.size ≤ R * a.size := Nat.le_mul_of_pos_left _ hR; have hLenTot : rep.length + ys.length ≤ 2 * Rmax :=
    (by omega)
  have hSub1 := pkt_subadd_ub (cnf := cnf) (avail := avail) (d := d) (w := w) Rmax (2 * Rmax) 0 R rep ys (by omega)
      hLenTot (by pkt_depth) (by pkt_size); rw [Nat.zero_add] at hSub1
  have hRefGt : ∀ zs : List (PKTFormula V), zs.length ≤ R → PKTFormula.depth.maxDepth zs + 1 ≤ d →
      8 * PKTFormula.size.sumSize zs + 20 ≤ w → PKTDerives cnf avail d w ⟨[.th (R + 1) zs], []⟩
        (Rmax * refuteAtMostOneStepCost Rmax Rmax 6 + 14 * (Rmax + 1) * (Rmax + 2) + 3 * (Rmax + 1) + 10) :=
      fun zs hz hzD hzW => by
    refine (pkt_th_refute_gt_length (cnf := cnf) (avail := avail) (d := d) (w := w) (k := R + 1) zs (by omega) hzD
        hzW).steps_le ?_
    have hcost := refuteAtMostOneStepCost_mono (s := 6) (by omega : zs.length ≤ Rmax) (by omega : zs.length ≤ Rmax)
    have := Nat.mul_le_mul (show zs.length ≤ Rmax by omega) hcost
    have : 14 * (zs.length + 1) * ((R + 1) + 1) ≤ 14 * (Rmax + 1) * (Rmax + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 14 (by omega)) (by omega); omega
  have hTh1Rep := pkt_cut' (.th (R + 1) ys) hSub1 (hRefGt ys hyLen hyD (by omega))
    (Γ := [.th (R + 1) (rep ++ ys)]) (Δ := [.th 1 rep]) (by pkt_depth) (by pkt_depth) (by pkt_size)
  have hRepA : PKTDerives cnf avail d w ⟨[.th 1 rep], [a]⟩ (R * 4 + 2) := by
    have h1 := pkt_th1_elim (cnf := cnf) (avail := avail) (d := d) (w := w) (Γ := []) (Δ := [a]) (s := 2) rep
      (fun f hf => by
        rw [(List.mem_replicate.mp hf).2]; exact PKTDerives.ax a (by simp) (by simp) (by pkt_depth) (by pkt_size))
      (by pkt_depth) (by pkt_size); rwa [hRepLen] at h1
  have hGetA := pkt_cut' (.th 1 rep) hTh1Rep hRepA (Γ := [.th (R + 1) (rep ++ ys)]) (Δ := [a])
    (by pkt_depth) (by pkt_depth) (by pkt_size)
  have hSub2 := pkt_subadd_ub (cnf := cnf) (avail := avail) (d := d) (w := w) Rmax (2 * Rmax) R 0 rep ys (by omega)
      hLenTot (by pkt_depth) (by pkt_size); rw [Nat.add_zero] at hSub2
  have hGetYs := pkt_cut' (.th (R + 1) rep) hSub2 (hRefGt rep (by omega) (by omega) (by omega))
    (Γ := [.th (R + 1) (rep ++ ys)]) (Δ := [.th 1 ys]) (by pkt_depth) (by pkt_depth) (by pkt_size)
  have hC1 := pkt_cut' a hGetA (pkt_th1_conflict_of_pairwise a ys hpair (by omega) hyD (by omega))
    (Γ := [.th (R + 1) (rep ++ ys), .th 1 ys]) (Δ := []) (hφd := by omega) (hd := by pkt_depth) (hw := by pkt_size)
  have hFin := pkt_cut' (.th 1 ys) hGetYs hC1 (Γ := [.th (R + 1) (rep ++ ys)]) (Δ := [])
    (by pkt_depth) (by pkt_depth) (by pkt_size)
  refine hFin.steps_le ?_; have := Nat.mul_le_mul (show ys.length ≤ Rmax by omega) (show s + 4 ≤ s + 4 by omega)
  have := Nat.mul_le_mul_right 4 hRR; have hR8 : Rmax * 4 + Rmax * (s + 4) = Rmax * (s + 8) := (by ring); omega
private theorem bipartite_collapse_steps_le {R M Cmax s U repLen currLen blocksLen : Nat}
    (hR : 1 ≤ R) (hRC : R ≤ Cmax) (hM1 : 1 ≤ M) (hMC : M ≤ Cmax) (hCU : Cmax ≤ U) (hsU : s ≤ 20 * U ^ 2)
    (hU : 2 ≤ U) (hLenCurr : currLen ≤ Cmax) (hRepLen : repLen ≤ U ^ 2) (hBl : blocksLen + 1 ≤ 2 * U) :
    let sBlk := 2 * subaddBudget U (2 * U) +
      2 * (U * refuteAtMostOneStepCost U U 6 + 14 * (U + 1) * (U + 2) + 3 * (U + 1) + 10) + U * (s + 8) + 40
    let sBlk' := sBlk + 2 * U * (s + 2)
    R * (superaddBudget (U * M) (U * currLen) + 5) + 2 +
      (14 * (repLen + 1) * (R * M + 1) + 3 * (R * M) + 2) + 3 +
      160 * (repLen + 1) * (repLen + 4) * (repLen + 4) * (R * (M - 1) + 1 + 1) + 3 +
      (blocksLen + 1) * collapseBlockStepCost M (U ^ 2) sBlk' + 3 ≤ 2 ^ 19 * U ^ 14 := by
  intro sBlk sBlk'; have hU1 : 1 ≤ U := by omega
  have hpow : ∀ a b, a ≤ b → U ^ a ≤ U ^ b := fun a b h => Nat.pow_le_pow_right hU1 h
  have hP3 := Nat.pow_pos hU1 (n := 3); have hP4 := Nat.pow_pos hU1 (n := 4)
  have hP8 := Nat.pow_pos hU1 (n := 8); have hP9 := Nat.pow_pos hU1 (n := 9)
  have hP12 := Nat.pow_pos hU1 (n := 12); have hP13 := Nat.pow_pos hU1 (n := 13); have hP14 := Nat.pow_pos hU1 (n := 14)
  have h3U : (3 * U) ^ 4 = 81 * U ^ 4 := (by ring); have h3U12 : (3 * U ^ 3) ^ 4 = 81 * U ^ 12 := (by ring)
  have hU2_4 : 4 ≤ U ^ 2 := (Nat.mul_le_mul hU hU).trans_eq (by ring)
  have h2U2 : 2 * U ^ 2 ≤ U ^ 3 := (Nat.mul_le_mul_right (U ^ 2) hU).trans_eq (by ring)
  have hU7_128 : 128 ≤ U ^ 7 := (by decide : (2 : Nat) ^ 7 = 128) ▸ Nat.pow_le_pow_left hU 7
  have hUM : U * M + 3 ≤ 2 * U ^ 2 := (by have := bdd_mul2 (Nat.le_refl U) (hMC.trans hCU); omega)
  have hUC : U * currLen + 2 ≤ 2 * U ^ 2 := (by have := bdd_mul2 (Nat.le_refl U) (hLenCurr.trans hCU); omega)
  have hSupU := superaddBudget_le_poly hUM hUC (by omega)
  have hSup8 : R * (superaddBudget (U * M) (U * currLen) + 5) + 2 ≤ 4200 * U ^ 9 := by
    have : (2 * U ^ 2) ^ 4 = 16 * U ^ 8 := (by ring)
    have := (Nat.mul_le_mul (hRC.trans hCU) (show superaddBudget (U * M) (U * currLen) + 5 ≤ 4101 * U ^ 8 by
      omega)).trans_eq (by ring : U * (4101 * U ^ 8) = 4101 * U ^ 9); omega
  have hSubR := subaddBudget_le_poly (B := U) (M := 2 * U) (U := 3 * U) (by omega) (by omega) (by omega)
  have hRefR := refuteAtMostOneStepCost_le_poly (B := U) (M := U) (s := 6) (U := 3 * U) (by omega) (by omega) (by omega)
  rw [h3U] at hSubR hRefR; have hsBlk5 : sBlk' ≤ 90000 * U ^ 5 := by
    have := (Nat.mul_le_mul (Nat.le_refl U) (show refuteAtMostOneStepCost U U 6 ≤ 21000 * U ^ 4 by omega)).trans_eq
      (by ring : U * (21000 * U ^ 4) = 21000 * U ^ 5)
    have := (Nat.mul_le_mul (Nat.mul_le_mul_left 14 (show U + 1 ≤ 2 * U by omega))
      (show U + 2 ≤ 2 * U by omega)).trans_eq (by ring : 14 * (2 * U) * (2 * U) = 56 * U ^ 2)
    have := (Nat.mul_le_mul (Nat.le_refl U) (show s + 8 ≤ 24 * U ^ 2 by omega)).trans_eq
      (by ring : U * (24 * U ^ 2) = 24 * U ^ 3)
    have := (Nat.mul_le_mul (Nat.le_refl (2 * U)) (show s + 2 ≤ 22 * U ^ 2 by omega)).trans_eq
      (by ring : (2 * U) * (22 * U ^ 2) = 44 * U ^ 3)
    have := Nat.pow_one U ▸ hpow 1 5 (by decide); have := hpow 4 5 (by decide)
    have := hpow 3 5 (by decide); have := hpow 2 5 (by decide); dsimp only [sBlk', sBlk]; omega
  have hsBlk12 : 2 * sBlk' ≤ 1500 * U ^ 12 := Nat.le_trans (by omega : 2 * sBlk' ≤ (1500 * 128) * U ^ 5)
    ((Nat.mul_le_mul_right (U ^ 5) (Nat.mul_le_mul_left 1500 hU7_128)).trans_eq (by ring))
  have hColC := collapseBlockStepCost_le_poly (K := M) (M := U ^ 2) (s := sBlk') (Nk := 2 * U) (U := 3 * U ^ 3)
    (by omega) (by have := (Nat.mul_le_mul (hMC.trans hCU) (Nat.le_refl (U ^ 2))).trans_eq (by ring : U * U ^ 2 = U ^ 3)
                   have := (hMC.trans hCU).trans (Nat.pow_one U ▸ hpow 1 2 (by decide))
                   have := hpow 2 3 (by decide); omega)
    (by have := hpow 2 3 (by decide); omega) (by omega)
  rw [h3U12] at hColC; have hCol13 : collapseBlockStepCost M (U ^ 2) sBlk' ≤ 90000 * U ^ 13 := by
    have hs : 2 * sBlk' + 512 * (81 * U ^ 12) + 20 ≤ 43000 * U ^ 12 := (by omega)
    have := (Nat.mul_le_mul (Nat.le_refl (2 * U)) hs).trans_eq (by ring : (2 * U) * (43000 * U ^ 12) = 86000 * U ^ 13)
    omega
  have hBCol := (Nat.mul_le_mul hBl hCol13).trans_eq (by ring : (2 * U) * (90000 * U ^ 13) = 180000 * U ^ 14)
  have hRMU2 : R * M ≤ U ^ 2 := bdd_mul2 (hRC.trans hCU) (hMC.trans hCU)
  have hPermB := (perm_budget_le (L := repLen) (K := R * (M - 1) + 1) (N := 2 * U ^ 2) (by omega)
    (by have : R * M = R * (M - 1) + R := by cases M with | zero => omega | succ m => simp [Nat.mul_succ, Nat.add_comm]
        omega) (by omega : 1 ≤ 2 * U ^ 2)).trans_eq (by ring : 10240 * (2 * U ^ 2) ^ 4 = 163840 * U ^ 8)
  have hMonB : 14 * (repLen + 1) * (R * M + 1) + 3 * (R * M) + 2 ≤ 100 * U ^ 4 := by
    have := (Nat.mul_le_mul (Nat.mul_le_mul_left 14 (show repLen + 1 ≤ 2 * U ^ 2 by omega))
      (show R * M + 1 ≤ 2 * U ^ 2 by omega)).trans_eq (by ring : 14 * (2 * U ^ 2) * (2 * U ^ 2) = 56 * U ^ 4)
    have := hpow 2 4 (by decide); omega
  have := hpow 9 14 (by decide); have := hpow 8 14 (by decide); have := hpow 4 14 (by decide); omega
/-- Generic bipartite degree-`R` threshold collapse in `PKT`, returning polynomial step bound `2^19 * U^14`. -/
private theorem pkt_th_bipartite_collapse {V : Nat} {α β : Type} {cnf : CNF V} {avail : List (PKTSequent V)}
    {d w R M Cmax Fsz s U : Nat} (hR : 1 ≤ R) (hRC : R ≤ Cmax) (hM1 : 1 ≤ M) (hMC : M ≤ Cmax) (_hF1 : 1 ≤ Fsz)
    (hCU : Cmax ≤ U) (hsU : s ≤ 20 * U ^ 2) (hU : 2 ≤ U)
    (curr : List (PKTFormula V)) (lefts : List α) (rights : List β) (p : α → β → Bool)
    (lForm : α → PKTFormula V) (rForm outForm : β → PKTFormula V) (keep : List (PKTFormula V))
    (hPerm : curr.Perm (lefts.map lForm ++ rights.map rForm ++ keep)) (hLenCurr : curr.length ≤ Cmax)
    (hDegL : ∀ a ∈ lefts, (rights.filter (p a)).length = R)
    (hDegR : ∀ b ∈ rights, (lefts.filter fun a => p a b).length ≤ R)
    (hConf : ∀ a ∈ lefts, ∀ b ∈ rights, p a b = true → PKTDerives cnf avail d w ⟨[rForm b, lForm a], []⟩ s)
    (hImpL : ∀ a ∈ lefts, ∀ b ∈ rights, p a b = true → PKTDerives cnf avail d w ⟨[lForm a], [outForm b]⟩ s)
    (hImpR : ∀ b ∈ rights, PKTDerives cnf avail d w ⟨[rForm b], [outForm b]⟩ s)
    (hCurrD : PKTFormula.depth.maxDepth curr + 1 ≤ d) (hOutD : PKTFormula.depth.maxDepth (rights.map outForm) + 1 ≤ d)
    (hCurrS : ∀ f ∈ curr, f.size ≤ Fsz) (hOutS : ∀ b ∈ rights, (outForm b).size ≤ Fsz)
    (hw : 24 * ((R + 1) * (Cmax + 1) * Fsz + 2) + 80 ≤ w) :
    ∃ K : Nat, K ≤ 2 ^ 19 * U ^ 14 ∧ PKTDerives cnf avail d w ⟨[.th M curr], [.th M (rights.map outForm ++ keep)]⟩ K :=
        by
  let blockOf : β → List (PKTFormula V) := fun b => List.replicate R (rForm b) ++ (lefts.filter fun a => p a b).map
      lForm
  let blocks := rights.map blockOf ++ keep.map (List.replicate R); let targets := rights.map outForm ++ keep
  have hU1 : 1 ≤ U := (by omega); have hpow : ∀ a b, a ≤ b → U ^ a ≤ U ^ b := fun a b h => Nat.pow_le_pow_right hU1 h
  have hTargetsLen : targets.length ≤ Cmax := by
    have := hPerm.length_eq; simp only [List.length_append, List.length_map] at this; dsimp only [targets]; simp; omega
  have hTargetsD : PKTFormula.depth.maxDepth targets ≤ PKTFormula.depth.maxDepth curr ⊔ PKTFormula.depth.maxDepth
      (rights.map outForm) := by
    rw [PKTFormula.maxDepth_le_iff]; intro f hf; rcases List.mem_append.mp hf with h1 | h2
    · exact Nat.le_trans (PKTFormula.depth_le_maxDepth_of_mem h1) (le_max_right _ _)
    · exact Nat.le_trans (PKTFormula.depth_le_maxDepth_of_mem (hPerm.symm.subset (List.mem_append_right _ h2)))
          (le_max_left _ _)
  have hCurrSumS : PKTFormula.size.sumSize curr ≤ Cmax * Fsz := Nat.le_trans (sumSize_le_of_forall Fsz curr hCurrS)
      (Nat.mul_le_mul_right Fsz hLenCurr)
  have hTargetsSumS : PKTFormula.size.sumSize targets ≤ Cmax * Fsz := Nat.le_trans (sumSize_le_of_forall Fsz targets fun
      f hf => by
    rcases List.mem_append.mp hf with h1 | h2; · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h1; exact hOutS b hb
    · exact hCurrS f (hPerm.symm.subset (List.mem_append_right _ h2))) (Nat.mul_le_mul_right Fsz hTargetsLen)
  have hBlocksPerm : blocks.flatten.Perm (repFlat R curr) := by
    have hA : (rights.map blockOf).flatten.Perm (rights.flatMap (fun b => List.replicate R (rForm b)) ++
        lefts.flatMap (fun a => (rights.filter (p a)).map fun _ => lForm a)) := by
      have h1 : (rights.map blockOf).flatten = rights.flatMap blockOf := (flatMap_eq_flatten_map blockOf rights).symm
      rw [h1]; have hsplit : ∀ rs : List β, (rs.flatMap blockOf).Perm
          ((rs.flatMap fun b => List.replicate R (rForm b)) ++ (rs.flatMap fun b => (lefts.filter fun a => p a b).map
              lForm)) := fun rs => by
        induction rs with | nil => simp [blockOf] | cons b rs ihr =>
          simp only [List.flatMap_cons, blockOf]; refine (List.Perm.append_left _ ihr).trans ?_; simp only
              [List.append_assoc]
          refine List.Perm.append_left _ ?_; rw [← List.append_assoc, ← List.append_assoc]; exact List.Perm.append_right
              _ List.perm_append_comm
      exact (hsplit rights).trans (List.Perm.append_left _ (list_bipartite_perm lefts rights p (fun a _ => lForm
          a)).symm)
    have hL : (lefts.flatMap fun a => (rights.filter (p a)).map fun _ => lForm a) = lefts.flatMap fun a =>
        List.replicate R (lForm a) := by
      clear hA hPerm hLenCurr hDegR hCurrD hOutD hCurrS hOutS hConf hImpL hImpR
      induction lefts with
      | nil => rfl
      | cons a rs ihr =>
          simp only [List.flatMap_cons]; congr 1
          · rw [list_map_const_eq_replicate, hDegL a List.mem_cons_self]
          · exact ihr (fun x hx => hDegL x (List.mem_cons_of_mem _ hx))
    rw [hL] at hA
    have hB : blocks.flatten.Perm ((lefts.map lForm ++ rights.map rForm ++ keep).flatMap (List.replicate R)) := by
      simp only [blocks, List.flatten_append]; rw [← flatMap_eq_flatten_map (List.replicate R) keep]
      simpa only [List.flatMap_append, List.flatMap_map, Function.comp_def, List.append_assoc] using
        List.Perm.append_right (keep.flatMap (List.replicate R)) (hA.trans List.perm_append_comm)
    exact hB.trans ((List.Perm.flatMap_right (List.replicate R) hPerm.symm).trans
      (flatMap_replicate_perm_repFlat R curr))
  have hFlatD := repFlat_maxDepth_le R curr
  have hBlocksD : PKTFormula.depth.maxDepth blocks.flatten ≤ PKTFormula.depth.maxDepth curr := by
    rw [maxDepth_perm hBlocksPerm]; exact hFlatD
  have hFlatS : PKTFormula.size.sumSize (repFlat R curr) ≤ R * (Cmax * Fsz) := by
    rw [repFlat_sumSize]; exact Nat.mul_le_mul_left R hCurrSumS
  have hBlocksS : PKTFormula.size.sumSize blocks.flatten ≤ R * (Cmax * Fsz) := by
    rw [PKTFormula.sumSize_perm hBlocksPerm]; exact hFlatS
  have hBlocksLen : blocks.flatten.length ≤ U ^ 2 := by
    rw [hBlocksPerm.length_eq, repFlat_length]
    exact (Nat.mul_le_mul (hRC.trans hCU) (hLenCurr.trans hCU)).trans_eq (by ring)
  have hRepLen : (repFlat R curr).length ≤ U ^ 2 := by rw [← hBlocksPerm.length_eq]; exact hBlocksLen
  have hRCR : R * (Cmax * Fsz) ≤ (R + 1) * (Cmax + 1) * Fsz := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right Fsz (Nat.mul_le_mul (Nat.le_succ R) (Nat.le_succ Cmax))
  have hCR : Cmax * Fsz ≤ (R + 1) * (Cmax + 1) * Fsz := Nat.mul_le_mul_right Fsz
    (Nat.le_trans (Nat.le_mul_of_pos_left Cmax (Nat.succ_pos R)) (Nat.mul_le_mul_left _ (Nat.le_succ Cmax)))
  have hRFsz : R * Fsz ≤ (R + 1) * (Cmax + 1) * Fsz := Nat.mul_le_mul_right Fsz
    (Nat.le_trans (Nat.le_succ R) (Nat.le_mul_of_pos_right _ (Nat.succ_pos Cmax)))
  have hFsz_RFsz : Fsz ≤ R * Fsz := Nat.le_mul_of_pos_left Fsz hR
  have hW6 : 6 * ((R + 1) * PKTFormula.size.sumSize curr) + 20 ≤ w := by
    have : 6 * ((R + 1) * PKTFormula.size.sumSize curr) ≤ 6 * ((R + 1) * (Cmax + 1) * Fsz) := Nat.mul_le_mul_left 6
      ((Nat.mul_le_mul_left (R + 1) (hCurrSumS.trans (Nat.mul_le_mul_right Fsz (Nat.le_succ Cmax)))).trans_eq
        (Nat.mul_assoc _ _ Fsz).symm)
    omega
  have hRepGe0 := pkt_th_replicate_ge (cnf := cnf) (avail := avail) (d := d) (w := w) R M curr R (Nat.le_refl R)
      hCurrD hW6
  have hRepGe : PKTDerives cnf avail d w ⟨[.th M curr], [.th (R * M) (repFlat R curr)]⟩
      (R * (superaddBudget (U * M) (U * curr.length) + 5) + 2) := by
    refine hRepGe0.steps_le ?_; have hK : R * M ≤ U * M := Nat.mul_le_mul_right M (hRC.trans hCU)
    have hM' : R * curr.length ≤ U * curr.length := Nat.mul_le_mul_right _ (hRC.trans hCU)
    have hsb : superaddBudget (R * M) (R * curr.length) ≤ superaddBudget (U * M) (U * curr.length) := by
      dsimp only [superaddBudget]; have h3 := cube3_mono (Nat.add_le_add hM' (by decide : 2 ≤ 2))
      have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left 20 (Nat.add_le_add hK (by decide : 2 ≤ 2)))
        (Nat.add_le_add hM' (by decide : 2 ≤ 2))
      have h4 := Nat.mul_le_mul (Nat.add_le_add hM' (by decide : 1 ≤ 1))
        (Nat.add_le_add (Nat.mul_le_mul_left 60 h3) h2)
      have h5 := Nat.mul_le_mul (Nat.mul_le_mul_left 14 (Nat.add_le_add hM' (by decide : 1 ≤ 1)))
        (Nat.add_le_add hK (by decide : 1 ≤ 1))
      omega
    have := Nat.mul_le_mul_left R (Nat.add_le_add_right hsb 5); omega
  have hMono := pkt_th_mono (cnf := cnf) (avail := avail) (d := d) (w := w) (a := R * (M - 1) + 1) (b := R * M)
    (repFlat R curr) (by
      have : R * M = R * (M - 1) + R := by cases M with | zero => omega | succ m => simp [Nat.mul_succ, Nat.add_comm]
      omega) (by omega) (by omega)
  have hPermTh := pkt_th_of_perm (cnf := cnf) (avail := avail) (d := d) (w := w) (R * (M - 1) + 1)
    hBlocksPerm.symm (by omega) (by omega)
  let sBlk := 2 * subaddBudget U (2 * U) +
    2 * (U * refuteAtMostOneStepCost U U 6 + 14 * (U + 1) * (U + 2) + 3 * (U + 1) + 10) + U * (s + 8) + 40
  have hBlkRef : ∀ i (hi : i < blocks.length), PKTDerives cnf avail d w ⟨[.th (R + 1) blocks[i]], []⟩ sBlk :=
      fun i hi => by
    rcases Nat.lt_or_ge i rights.length with hlt | hge
    · have hget : blocks[i] = blockOf rights[i] := by
        dsimp only [blocks]; rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]
      rw [hget]; dsimp only [blockOf]; let b := rights[i]; have hb : b ∈ rights := List.getElem_mem hlt
      let ys := (lefts.filter fun a => p a b).map lForm
      have hrb : rForm b ∈ curr := hPerm.symm.subset (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨b, hb, rfl⟩)))
      have hrD := PKTFormula.depth_le_maxDepth_of_mem hrb; have hrS := hCurrS (rForm b) hrb
      have hRhrS : R * (rForm b).size ≤ R * Fsz := Nat.mul_le_mul_left R hrS
      have hyD : PKTFormula.depth.maxDepth ys ≤ PKTFormula.depth.maxDepth curr :=
          maxDepth_le_of_subset _ _ fun f hf => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
        exact hPerm.symm.subset (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨a, (List.mem_filter.mp ha).1, rfl⟩)))
      have hyLen : ys.length ≤ R := by simp [ys]; exact hDegR b hb
      have hyS : PKTFormula.size.sumSize ys ≤ R * Fsz := Nat.le_trans (sumSize_le_of_forall Fsz ys fun f hf => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hf
        exact hCurrS _ (hPerm.symm.subset (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨a, (List.mem_filter.mp ha).1, rfl⟩))))) (Nat.mul_le_mul_right Fsz hyLen)
      exact pkt_th_refute_bipartite_block (cnf := cnf) (avail := avail) (d := d) (w := w) R U s hR (hRC.trans hCU)
          (rForm b) ys hyLen (fun y hy => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
        exact hConf a (List.mem_filter.mp ha).1 b hb (List.mem_filter.mp ha).2) (by omega) (by omega) (by omega)
    · have hki : i - rights.length < keep.length := by
        simp only [blocks, List.length_append, List.length_map] at hi; omega
      have hget : blocks[i] = List.replicate R keep[i - rights.length] := by
        dsimp only [blocks]; rw [List.getElem_append_right (by simp [hge]), List.getElem_map]; congr 2; simp
      rw [hget]; let f := keep[i - rights.length]
      have hfCurr : f ∈ curr := hPerm.symm.subset (List.mem_append_right _ (List.getElem_mem hki))
      have hfD := PKTFormula.depth_le_maxDepth_of_mem hfCurr; have hfS := hCurrS f hfCurr
      have hRepD : PKTFormula.depth.maxDepth (List.replicate R f) ≤ PKTFormula.depth.maxDepth curr := by
        rw [PKTFormula.maxDepth_le_iff]; intro g hg; rw [(List.mem_replicate.mp hg).2]; exact hfD
      have hRepS : PKTFormula.size.sumSize (List.replicate R f) ≤ R * Fsz := by
        simpa [List.length_replicate] using sumSize_le_of_forall Fsz (List.replicate R f) fun g hg => by
          rw [(List.mem_replicate.mp hg).2]; exact hfS
      have hRef := pkt_th_refute_gt_length (cnf := cnf) (avail := avail) (d := d) (w := w) (k := R + 1)
        (List.replicate R f) (by simp) (by omega) (by omega)
      rw [List.length_replicate] at hRef; refine hRef.steps_le ?_
      have hcost : refuteAtMostOneStepCost R R 6 ≤ refuteAtMostOneStepCost U U 6 :=
        refuteAtMostOneStepCost_mono (hRC.trans hCU) (hRC.trans hCU)
      have h1 := Nat.mul_le_mul (hRC.trans hCU) hcost
      have h2 : 14 * (R + 1) * ((R + 1) + 1) ≤ 14 * (U + 1) * (U + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 14 (by omega)) (by omega)
      omega
  let sBlk' := sBlk + 2 * U * (s + 2)
  have hBlkRef' : ∀ i (hi : i < blocks.length), PKTDerives cnf avail d w ⟨[.th (R + 1) blocks[i]], []⟩ sBlk' :=
    fun i hi => (hBlkRef i hi).steps_le (by dsimp only [sBlk']; omega)
  have hBlk1 : ∀ i (hi : i < blocks.length) (hj : i < targets.length), PKTDerives cnf avail d w ⟨[.th 1 blocks[i]],
      [targets[i]]⟩ sBlk' := fun i hi hj => by
    have hbiD : PKTFormula.depth.maxDepth blocks[i] ≤ PKTFormula.depth.maxDepth blocks.flatten := maxDepth_le_of_subset
        _ _ fun f hf => List.mem_flatten.mpr ⟨blocks[i], List.getElem_mem hi, hf⟩
    have hbiS : PKTFormula.size.sumSize blocks[i] ≤ PKTFormula.size.sumSize blocks.flatten := by
      have hf := (List.Perm.flatten (List.perm_cons_erase (List.getElem_mem hi))).symm
      rw [PKTFormula.sumSize_perm hf.symm, List.flatten_cons, PKTFormula.sumSize_append]; omega
    have htiD := PKTFormula.depth_le_maxDepth_of_mem (List.getElem_mem hj)
    rcases Nat.lt_or_ge i rights.length with hlt | hge
    · have htiS : targets[i].size ≤ Fsz := by
        dsimp only [targets]; rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]
        exact hOutS _ (List.getElem_mem hlt)
      have hgetB : blocks[i] = blockOf rights[i] := by
        dsimp only [blocks]; rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]
      have hgetT : targets[i] = outForm rights[i] := by
        dsimp only [targets]; rw [List.getElem_append_left (by simp [hlt]), List.getElem_map]
      rw [hgetB, hgetT]; let b := rights[i]; have hb : b ∈ rights := List.getElem_mem hlt
      have hLenB : (blockOf b).length ≤ 2 * U := by
        dsimp only [blockOf]; simp only [List.length_append, List.length_replicate, List.length_map]
        have := hDegR b hb; omega
      have h1 := pkt_th1_elim (cnf := cnf) (avail := avail) (d := d) (w := w) (Γ := []) (Δ := [outForm b]) (s := s)
          (blockOf b) (fun f hf => by
            rcases List.mem_append.mp hf with h1 | h2
            · rw [(List.mem_replicate.mp h1).2]; exact hImpR b hb
            · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h2
              exact hImpL a (List.mem_filter.mp ha).1 b hb (List.mem_filter.mp ha).2)
          (by rw [← hgetB, ← hgetT]; pkt_depth)
          (by rw [← hgetB, ← hgetT]; simp only [PKTSequent.size, PKTFormula.size, PKTFormula.size.sumSize]; omega)
      refine h1.steps_le ?_; have := Nat.mul_le_mul_right (s + 2) hLenB; dsimp only [sBlk', sBlk]; omega
    · have hki : i - rights.length < keep.length := by
        simp only [blocks, List.length_append, List.length_map] at hi; omega
      have hgetB : blocks[i] = List.replicate R keep[i - rights.length] := by
        dsimp only [blocks]; rw [List.getElem_append_right (by simp [hge]), List.getElem_map]; congr 2; simp
      have hgetT : targets[i] = keep[i - rights.length] := by
        dsimp only [targets]; have hgeT : (rights.map outForm).length ≤ i := (by simpa only [List.length_map] using hge)
        rw [List.getElem_append_right hgeT]; congr 1; simp [List.length_map]
      let f := keep[i - rights.length]
      have hfD : f.depth ≤ PKTFormula.depth.maxDepth targets := by dsimp only [f]; rw [← hgetT]; exact htiD
      have hfS : f.size ≤ Fsz := hCurrS f (hPerm.symm.subset (List.mem_append_right _ (List.getElem_mem hki)))
      rw [hgetB, hgetT]; change PKTDerives cnf avail d w ⟨[.th 1 (List.replicate R f)], [f]⟩ sBlk'
      have h1 := pkt_th1_elim (cnf := cnf) (avail := avail) (d := d) (w := w) (Γ := []) (Δ := [f]) (s := 2)
          (List.replicate R f) (fun g hg => by
            rw [(List.mem_replicate.mp hg).2]; exact PKTDerives.ax f (by simp) (by simp) (by pkt_depth) (by pkt_size))
          (by rw [← hgetB]; pkt_depth)
          (by rw [← hgetB]; simp only [PKTSequent.size, PKTFormula.size, PKTFormula.size.sumSize]; omega)
      rw [List.length_replicate] at h1; have := Nat.mul_le_mul_right 4 (show R ≤ 2 * U by omega)
      refine h1.steps_le ?_; dsimp only [sBlk', sBlk]; omega
  have hColRow := pkt_impRow_collapse_atMostR (cnf := cnf) (avail := avail) (d := d) (w := w) R M (U ^ 2) sBlk' hR
    (by have := (hRC.trans hCU).trans (Nat.le_self_pow (by decide : 2 ≠ 0) U); omega)
    blocks targets (by simp [blocks, targets]) hBlocksLen hBlkRef' hBlk1 (by omega) (by omega) (by omega)
  have hColM := hColRow.subset fun z hz => by
    rw [List.mem_singleton.mp hz]; have hm := mem_impRowR (R := R) (K := M) blocks.flatten targets (Nat.le_refl M)
    have hne : M ≠ 0 := (by omega); simpa only [hne, ↓reduceIte] using hm
  have hc1 := pkt_cut' (.th (R * M) (repFlat R curr)) hRepGe hMono
    (Γ := [.th M curr]) (Δ := [.th (R * (M - 1) + 1) (repFlat R curr)])
  have hc2 := pkt_cut' (.th (R * (M - 1) + 1) (repFlat R curr)) hc1 hPermTh
    (Γ := [.th M curr]) (Δ := [.th (R * (M - 1) + 1) blocks.flatten])
  have hc3 := pkt_cut' (.th (R * (M - 1) + 1) blocks.flatten) hc2 hColM (Γ := [.th M curr]) (Δ := [.th M targets])
  have hBl : blocks.length + 1 ≤ 2 * U := by
    have := hPerm.length_eq; simp only [blocks, List.length_append, List.length_map] at *; omega
  refine ⟨_, bipartite_collapse_steps_le hR hRC hM1 hMC hCU hsU hU hLenCurr hRepLen hBl, hc3⟩
private theorem localLym_phase1_steps_le {r nr nr1 M S rn1 U K1 : Nat}
    (hrU : r ≤ U) (hrnU : rn1 ≤ U) (hnrU : nr ≤ U) (hMU : M ≤ U) (hSU : S ≤ U) (hnr1U : nr1 ≤ U) (hU2 : 2 ≤ U) :
    ((((((K1 + (r * (superaddBudget (U * M) (U * nr) + 5) + 2) + 3) +
      160 * (r * nr + 1) * (r * nr + 4) * (r * nr + 4) * (r * M + 1) + 3) +
      (r * nr + 1) * (14 * (r * nr + 1) * (r * M + 1) + (r * M + 1) * (10 + 12) + 4) + 3) +
      160 * (r * nr + 1) * (r * nr + 4) * (r * nr + 4) * (r * M + 1) + 3) +
      (14 * (r * nr + 1) * (r * M + 1) + 3 * (r * M) + 2) + 3) +
      (rn1 * (subaddBudget (U * S) (U * nr1) + 5) + 2) + 3) ≤ K1 + 2 ^ 20 * U ^ 14 := by
  have hU1 : 1 ≤ U := (by omega); have hpow : ∀ a b, a ≤ b → U ^ a ≤ U ^ b := fun a b h => Nat.pow_le_pow_right hU1 h
  have hP2 := Nat.pow_pos hU1 (n := 2); have hP4 := Nat.pow_pos hU1 (n := 4)
  have hP8 := Nat.pow_pos hU1 (n := 8); have hP9 := Nat.pow_pos hU1 (n := 9); have hP14 := Nat.pow_pos hU1 (n := 14)
  have hU28 : (2 * U ^ 2) ^ 4 = 16 * U ^ 8 := (by ring)
  have hU2_4 : 4 ≤ U ^ 2 := (Nat.mul_le_mul hU2 hU2).trans_eq (by ring)
  have hrnr2 : r * nr ≤ U ^ 2 := bdd_mul2 hrU hnrU; have hRM2 : r * M ≤ U ^ 2 := bdd_mul2 hrU hMU
  have hUM : U * M + 3 ≤ 2 * U ^ 2 := (by have := bdd_mul2 (Nat.le_refl U) hMU; omega)
  have hUX : U * nr + 2 ≤ 2 * U ^ 2 := (by have := bdd_mul2 (Nat.le_refl U) hnrU; omega)
  have hUS : U * S + 3 ≤ 2 * U ^ 2 := (by have := bdd_mul2 (Nat.le_refl U) hSU; omega)
  have hUY : U * nr1 + 2 ≤ 2 * U ^ 2 := (by have := bdd_mul2 (Nat.le_refl U) hnr1U; omega)
  have hSupU := superaddBudget_le_poly hUM hUX (by omega); have hSubU := subaddBudget_le_poly hUS hUY (by omega)
  rw [hU28] at hSupU hSubU
  have hP12_14 := ((perm_budget_le (L := r * nr) (K := r * M) (N := 2 * U ^ 2) (by omega) (by omega)
    (by omega : 1 ≤ 2 * U ^ 2)).trans_eq (by ring : 10240 * (2 * U ^ 2) ^ 4 = 163840 * U ^ 8)).trans
    (Nat.mul_le_mul_left _ (hpow 8 14 (by decide)))
  have hRep1_14 := ((Nat.mul_le_mul hrU (show superaddBudget (U * M) (U * nr) + 5 ≤ 4101 * U ^ 8 by omega)).trans_eq
    (by ring : U * (4101 * U ^ 8) = 4101 * U ^ 9)).trans (Nat.mul_le_mul_left _ (hpow 9 14 (by decide)))
  have hRep2_14 := ((Nat.mul_le_mul hrnU (show subaddBudget (U * S) (U * nr1) + 5 ≤ 4101 * U ^ 8 by omega)).trans_eq
    (by ring : U * (4101 * U ^ 8) = 4101 * U ^ 9)).trans (Nat.mul_le_mul_left _ (hpow 9 14 (by decide)))
  have h14RM : 14 * (r * nr + 1) * (r * M + 1) ≤ 56 * U ^ 4 := (Nat.mul_assoc 14 (r * nr + 1) (r * M + 1)).symm ▸
    (Nat.mul_le_mul_left 14 ((Nat.mul_le_mul (by omega : r * nr + 1 ≤ 2 * U ^ 2)
      (by omega : r * M + 1 ≤ 2 * U ^ 2)).trans_eq (by ring : _ = 4 * U ^ 4))).trans_eq (by ring)
  have hPW14 : (r * nr + 1) * (14 * (r * nr + 1) * (r * M + 1) + (r * M + 1) * (10 + 12) + 4) ≤ 300 * U ^ 14 := by
    have h44 := Nat.mul_le_mul_left 44 (hpow 2 4 (by decide))
    have h22 : (r * M + 1) * (10 + 12) + 4 ≤ 44 * U ^ 2 := by omega
    have h104 : 14 * (r * nr + 1) * (r * M + 1) + (r * M + 1) * (10 + 12) + 4 ≤ 104 * U ^ 4 := by omega
    have h6 := ((Nat.mul_le_mul (by omega : r * nr + 1 ≤ 2 * U ^ 2) h104).trans_eq
      (by ring : 2 * U ^ 2 * (104 * U ^ 4) = 208 * U ^ 6)).trans
        (Nat.mul_le_mul_right (U ^ 6) (by decide : 208 ≤ 300))
    exact h6.trans (Nat.mul_le_mul_left _ (hpow 6 14 (by decide)))
  have hM4 : 14 * (r * nr + 1) * (r * M + 1) + 3 * (r * M) + 2 ≤ 100 * U ^ 4 := by have := hpow 2 4 (by decide); omega
  have hM14 := hM4.trans (Nat.mul_le_mul_left _ (hpow 4 14 (by decide))); have h3U : 3 ≤ 3 * U ^ 14 := (by omega)
  have hR1 : r * (superaddBudget (U * M) (U * nr) + 5) + 2 ≤ 4200 * U ^ 14 :=
    Nat.le_trans (Nat.add_le_add_right hRep1_14 2) (by have := hP14; omega)
  have hR2 : rn1 * (subaddBudget (U * S) (U * nr1) + 5) + 2 ≤ 4200 * U ^ 14 :=
    Nat.le_trans (Nat.add_le_add_right hRep2_14 2) (by have := hP14; omega)
  have hSum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl K1)
      hR1) h3U) hP12_14) h3U) hPW14) h3U) hP12_14) h3U) hM14) h3U) hR2) h3U
  refine hSum.trans (Nat.le_trans (Nat.le_of_eq ?_)
    (Nat.add_le_add_left (Nat.mul_le_mul_right (U ^ 14) (by decide : 336498 ≤ 2 ^ 20)) K1))
  clear hrU hrnU hnrU hMU hSU hnr1U hU2 hU1 hpow hP2 hP4 hP8 hP9 hP14 hU28 hU2_4 hrnr2 hRM2 hUM hUX hUS hUY hSupU
    hSubU hP12_14 hRep1_14 hRep2_14 h14RM hPW14 hM4 hM14 h3U hR1 hR2 hSum; ring
private theorem localLym_q_steps_le {nr1 S U sQRow sQC : Nat} (hnr1U2 : nr1 + 2 ≤ U) (hSU2 : S + 2 ≤ U) (hU2 : 2 ≤ U)
    (hRow : sQRow = 3 * S + 10 + (40 * (S + 1) * (S + 1) * S + 1) + 4) (hQC : sQC = nr1 * (nr1 * 15 + 5) + 2) :
    (((nr1 + 1) * expandBlockStepCost (S + 1) (U ^ 2) sQRow +
      160 * (nr1 * S + 1) * (nr1 * S + 4) * (nr1 * S + 4) * (S + 1 + 1) + 3) +
      (S * refuteAtMostOneStepCost S (U ^ 2) sQC + 14 * (nr1 * S + 1) * (S + 1 + 1) + 3 * (S + 1) + 10) + 3) ≤
      2 ^ 20 * U ^ 14 := by
  have hU1 : 1 ≤ U := (by omega); have hnr1U : nr1 ≤ U := (by omega); have hSU : S ≤ U := (by omega)
  have hpow : ∀ a b, a ≤ b → U ^ a ≤ U ^ b := fun a b h => Nat.pow_le_pow_right hU1 h
  have hP2 := Nat.pow_pos hU1 (n := 2); have hP3 := Nat.pow_pos hU1 (n := 3)
  have hP8 := Nat.pow_pos hU1 (n := 8); have hP10 := Nat.pow_pos hU1 (n := 10); have hP14 := Nat.pow_pos hU1 (n := 14)
  have hU28 : (2 * U ^ 2) ^ 4 = 16 * U ^ 8 := (by ring); have hnr1S2 : nr1 * S ≤ U ^ 2 := bdd_mul2 hnr1U hSU
  have hU2_4 : 4 ≤ U ^ 2 := (Nat.mul_le_mul hU2 hU2).trans_eq (by ring)
  have hS2 : (S + 1) + 3 ≤ 2 * U ^ 2 := by
    have h2U : 2 * U ≤ U ^ 2 := (Nat.mul_le_mul_right U hU2).trans_eq (by ring); omega
  have hExpU := expandBlockStepCost_le_poly (K := S + 1) (M := U ^ 2) (s := sQRow) (U := 2 * U ^ 2)
    hS2 (by omega) (by omega)
  have hRefU := refuteAtMostOneStepCost_le_poly (B := S) (M := U ^ 2) (s := sQC) (U := 2 * U ^ 2)
    (by omega) (by omega) (by omega)
  rw [hU28] at hExpU hRefU
  have hsQRow3 : sQRow ≤ 45 * U ^ 3 := by
    have h40 := (Nat.mul_le_mul_left 40 (Nat.mul_le_mul (bdd_mul2 (by omega : S + 1 ≤ U)
      (by omega : S + 1 ≤ U)) hSU)).trans_eq (by ring : 40 * (U ^ 2 * U) = 40 * U ^ 3)
    rw [← Nat.mul_assoc, ← Nat.mul_assoc] at h40
    have h8 : 8 ≤ U ^ 3 := (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hU2 3)
    have := hSU.trans (Nat.pow_one U ▸ hpow 1 3 (by decide)); rw [hRow]; omega
  have hsQC2 : sQC ≤ 22 * U ^ 2 := by
    have := bdd_mul2 hnr1U hnr1U; have := hnr1U.trans (Nat.pow_one U ▸ hpow 1 2 (by decide))
    have : nr1 * (nr1 * 15 + 5) = 15 * (nr1 * nr1) + 5 * nr1 := (by ring); rw [hQC]; omega
  have hExp14 : (nr1 + 1) * expandBlockStepCost (S + 1) (U ^ 2) sQRow ≤ 262144 * U ^ 14 := by
    have ha : sQRow + 600 * (16 * U ^ 8) + 20 ≤ 10000 * U ^ 8 := by
      have := Nat.mul_le_mul_left 45 (hpow 3 8 (by decide)); omega
    have hb := (Nat.mul_le_mul (Nat.le_refl (2 * U ^ 2)) ha).trans_eq (by ring : _ = 20000 * U ^ 10)
    have hE1 : expandBlockStepCost (S + 1) (U ^ 2) sQRow ≤ 20004 * U ^ 10 := Nat.le_trans hExpU (by omega)
    have hc := ((Nat.mul_le_mul (by omega : nr1 + 1 ≤ U) hE1).trans_eq (by ring : _ = 20004 * U ^ 11)).trans
      (Nat.mul_le_mul_right (U ^ 11) (by decide : 20004 ≤ 262144))
    exact hc.trans (Nat.mul_le_mul_left _ (hpow 11 14 (by decide)))
  have hRef14 : S * refuteAtMostOneStepCost S (U ^ 2) sQC ≤ 5000 * U ^ 14 := by
    have ha : sQC + 256 * (16 * U ^ 8) + 24 ≤ 4200 * U ^ 8 := by
      have := Nat.mul_le_mul_left 22 (hpow 2 8 (by decide)); omega
    exact (((Nat.mul_le_mul hSU (hRefU.trans ha)).trans_eq (by ring : _ = 4200 * U ^ 9)).trans
      (Nat.mul_le_mul_right (U ^ 9) (by decide : 4200 ≤ 5000))).trans (Nat.mul_le_mul_left _ (hpow 9 14 (by decide)))
  have hPQ14 := ((perm_budget_le (L := nr1 * S) (K := S + 1) (N := 2 * U ^ 2) (by omega) (by omega)
    (by omega : 1 ≤ 2 * U ^ 2)).trans_eq (by ring : 10240 * (2 * U ^ 2) ^ 4 = 163840 * U ^ 8)).trans
    (Nat.mul_le_mul_left _ (hpow 8 14 (by decide)))
  have hRT14 : 14 * (nr1 * S + 1) * (S + 1 + 1) ≤ 100 * U ^ 14 := by
    have h56 := (Nat.mul_le_mul (Nat.mul_le_mul_left 14 (by omega : nr1 * S + 1 ≤ 2 * U ^ 2))
      (by omega : S + 1 + 1 ≤ 2 * U ^ 2)).trans_eq (by ring : _ = 56 * U ^ 4)
    have := hpow 2 4 (by decide); have h100 : 14 * (nr1 * S + 1) * (S + 1 + 1) ≤ 100 * U ^ 4 := by omega
    exact h100.trans (Nat.mul_le_mul_left _ (hpow 4 14 (by decide)))
  have hSU14 : S ≤ U ^ 14 := hSU.trans (Nat.le_self_pow (by decide : 14 ≠ 0) U)
  rw [show (2 : ℕ) ^ 20 * U ^ 14 = 1048576 * U ^ 14 by norm_num]; omega
private theorem localLym_phase1 {n r M S d w K1 : Nat} {avail : List (PKTSequent (lymNumVars n r M S))}
    (hviol : (n - r + 1) * S < r * M) (hd : 2 ≤ d)
    (hw : 16 * (Nat.choose n r + Nat.choose n (r - 1) + M + S + 2) ^ 3 + 100 ≤ w)
    (hr1 : 1 ≤ r) (hM1 : 1 ≤ M) (hrcn : r ≤ n) (_hMle : M ≤ (kSubsetsList n r).length)
    (hThX : PKTDerives (localLymShadowCNF n r M S) avail d w
      ⟨[], [.th M ((List.finRange (kSubsetsList n r).length).map fun a => .var (lymVarX a))]⟩ K1) :
    let U := Nat.choose n r + Nat.choose n (r - 1) + M + S + 2
    let ys := (List.finRange (kSubsetsList n (r - 1)).length).map
      fun b => PKTFormula.var (lymVarY (n := n) (r := r) (M := M) (S := S) b)
    PKTDerives (localLymShadowCNF n r M S) avail d w ⟨[], [.th (S + 1) ys]⟩ (K1 + 2 ^ 20 * U ^ 14) := by
  let As := kSubsetsList n r; let Bs := kSubsetsList n (r - 1); let nr := As.length; let nr1 := Bs.length
  let U := Nat.choose n r + Nat.choose n (r - 1) + M + S + 2; have hwU : 16 * U ^ 3 + 100 ≤ w := hw
  have hnr : nr = Nat.choose n r := kSubsetsList_length n r
  have hnr1 : nr1 = Nat.choose n (r - 1) := kSubsetsList_length n (r - 1)
  have hU2 : 2 ≤ U := (by dsimp only [U]; omega); have hU1 : 1 ≤ U := (by omega)
  have hpow : ∀ a b, a ≤ b → U ^ a ≤ U ^ b := fun a b h => Nat.pow_le_pow_right hU1 h
  have hnrPos : 1 ≤ nr := by rw [hnr]; exact Nat.choose_pos hrcn
  have hnrU : nr ≤ U := (by rw [hnr]; dsimp only [U]; omega)
  have hnr1U : nr1 ≤ U := (by rw [hnr1]; dsimp only [U]; omega)
  have hMU : M ≤ U := (by dsimp only [U]; omega); have hSU : S ≤ U := (by dsimp only [U]; omega)
  let xs := (List.finRange nr).map fun a => PKTFormula.var (lymVarX (n := n) (r := r) (M := M) (S := S) a)
  have hXsD : PKTFormula.depth.maxDepth xs ≤ 0 := maxDepth_map_le 0 _ _ fun _ _ => Nat.le_refl 0
  have hXsS : PKTFormula.size.sumSize xs ≤ nr := by
    simpa [xs] using sumSize_vars_le xs fun f hf => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl
  let p : Fin nr → Fin nr1 → Bool := fun a b => decide (Bs[b.val] ⊆ As[a.val])
  have hDegB : ∀ a : Fin nr, ((List.finRange nr1).filter (p a)).length = r := fun a => by
    simpa [p, As, Bs, nr, nr1] using
      kSubsetsList_sub_count n r hr1 As[a.val] (mem_kSubsetsList_iff.mp (List.getElem_mem a.isLt))
  have hDegA : ∀ b : Fin nr1, ((List.finRange nr).filter fun a => p a b).length = n - r + 1 := fun b => by
    have h1 := kSubsetsList_sup_count n (r - 1) (by omega) Bs[b.val] (mem_kSubsetsList_iff.mp (List.getElem_mem b.isLt))
    rw [show (r - 1) + 1 = r by omega, show n - (r - 1) = n - r + 1 by omega] at h1; simpa [p, As, Bs, nr, nr1] using h1
  have hChooseEq : r * nr = (n - r + 1) * nr1 := by
    have hp := (list_bipartite_perm (List.finRange nr) (List.finRange nr1) p (fun _ _ => ())).length_eq
    have hL : ((List.finRange nr).flatMap fun a => ((List.finRange nr1).filter (p a)).map fun _ => ()).length =
        nr * r := by simp [List.length_flatMap, hDegB]
    have hR : ((List.finRange nr1).flatMap fun b => ((List.finRange nr).filter fun a => p a b).map fun _ => ()).length =
        nr1 * (n - r + 1) := by simp [List.length_flatMap, hDegA]
    rw [hL, hR] at hp; simpa only [Nat.mul_comm] using hp
  have hr_le_nr1 : r ≤ nr1 := by
    have h1 := hDegB ⟨0, by omega⟩; have h2 := List.length_filter_le (p ⟨0, by omega⟩) (List.finRange nr1)
    rw [List.length_finRange] at h2; omega
  have hrn_le_nr : n - r + 1 ≤ nr := by
    have h1 := hDegA ⟨0, by omega⟩; have h2 := List.length_filter_le (fun a => p a ⟨0, by omega⟩) (List.finRange nr)
    rw [List.length_finRange] at h2; omega
  have hwR : r * nr ≤ U ^ 2 :=
    (Nat.mul_le_mul hr_le_nr1 hnrU).trans ((Nat.mul_le_mul hnr1U (Nat.le_refl U)).trans_eq (by ring))
  have hwRepX : 6 * ((U + 1) * PKTFormula.size.sumSize xs) + 20 ≤ w := by
    have hU12 := (Nat.mul_le_mul (show U + 1 ≤ 2 * U by omega) (hXsS.trans hnrU)).trans_eq (by ring : _ = 2 * U ^ 2)
    have := hU12.trans (Nat.mul_le_mul_left 2 (hpow 2 3 (by decide))); have := Nat.pow_pos hU1 (n := 3); omega
  have hRepX := pkt_th_replicate_ge (cnf := localLymShadowCNF n r M S) (avail := avail) (d := d) (w := w) U M xs r
      (by omega) (by omega) hwRepX
  let leftB := (List.finRange nr).flatMap fun a => ((List.finRange nr1).filter (p a)).map fun _ =>
      PKTFormula.var (lymVarX (n := n) (r := r) (M := M) (S := S) a)
  let rightB := (List.finRange nr1).flatMap fun b => ((List.finRange nr).filter fun a => p a b).map fun a =>
      PKTFormula.var (lymVarX (n := n) (r := r) (M := M) (S := S) a)
  let rightY := (List.finRange nr1).flatMap fun b => ((List.finRange nr).filter fun a => p a b).map fun _ =>
      PKTFormula.var (lymVarY (n := n) (r := r) (M := M) (S := S) b)
  let ys := (List.finRange nr1).map fun b => PKTFormula.var (lymVarY (n := n) (r := r) (M := M) (S := S) b)
  have hPerm1 : (repFlat r xs).Perm leftB := (flatMap_replicate_perm_repFlat r xs).symm.trans (by
    dsimp only [xs, leftB]; rw [List.flatMap_map]; refine perm_flatMap_of_forall _ fun a _ => ?_
    rw [list_map_const_eq_replicate, hDegB a])
  have hPerm2 : leftB.Perm rightB :=
    list_bipartite_perm _ _ p (fun a _ => PKTFormula.var (lymVarX (n := n) (r := r) (M := M) (S := S) a))
  have hPerm3 : rightY.Perm (repFlat (n - r + 1) ys) := (perm_flatMap_of_forall _ fun b _ => by
    rw [list_map_const_eq_replicate, hDegA b]).trans (by
      have h1 : (List.finRange nr1).flatMap (fun b => List.replicate (n - r + 1) (PKTFormula.var (lymVarY (n := n)
          (r := r) (M := M) (S := S) b))) = ys.flatMap (List.replicate (n - r + 1)) := by
        dsimp only [ys]; rw [List.flatMap_map]
      rw [h1]; exact flatMap_replicate_perm_repFlat _ ys)
  have hXsL : xs.length = nr := by simp [xs]
  have hRBL : rightB.length = r * nr := by rw [← hPerm2.length_eq, ← hPerm1.length_eq, repFlat_length, hXsL]
  have hRBD : PKTFormula.depth.maxDepth rightB ≤ 0 := by
    rw [← maxDepth_perm hPerm2, ← maxDepth_perm hPerm1]; exact (repFlat_maxDepth_le r xs).trans hXsD
  have hRBS : PKTFormula.size.sumSize rightB ≤ r * nr := by
    rw [← PKTFormula.sumSize_perm hPerm2, ← PKTFormula.sumSize_perm hPerm1, repFlat_sumSize]
    exact Nat.mul_le_mul_left r hXsS
  have hRYL : rightY.length = r * nr := by rw [hPerm3.length_eq, repFlat_length]; simp [ys]; rw [hChooseEq]
  have hRYD : PKTFormula.depth.maxDepth rightY ≤ 0 := maxDepth_vars_le rightY fun f hf => by
    simp only [rightY, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hf
    rcases hf with ⟨_, _, _, rfl⟩; rfl
  have hRYS : PKTFormula.size.sumSize rightY ≤ r * nr := by
    simpa [hRYL] using sumSize_vars_le rightY fun f hf => by
      simp only [rightY, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hf
      rcases hf with ⟨_, _, _, rfl⟩; rfl
  have hP23 := hpow 2 3 (by decide); have hP3 := Nat.pow_pos hU1 (n := 3); have h8R : 8 * (r * nr) + 20 ≤ w := by omega
  have hRepXD := repFlat_maxDepth_le r xs |>.trans hXsD
  have hRepXS : PKTFormula.size.sumSize (repFlat r xs) ≤ r * nr := by
    rw [repFlat_sumSize]; exact Nat.mul_le_mul_left r hXsS
  have hP12 := pkt_th_of_perm (cnf := localLymShadowCNF n r M S) (avail := avail) (d := d) (w := w) (r * M)
      (hPerm1.trans hPerm2) (by omega) (by omega)
  rw [repFlat_length, hXsL] at hP12
  let pairs := (List.finRange nr1).flatMap fun b => ((List.finRange nr).filter fun a => p a b).map fun a => (a, b)
  have hRB_eq : rightB = pairs.map fun pr => PKTFormula.var (lymVarX (n := n) (r := r) (M := M) (S := S) pr.1) := by
    dsimp only [rightB, pairs]; simp only [List.map_flatMap, List.map_map, Function.comp_def]; rfl
  have hRY_eq : rightY = pairs.map fun pr => PKTFormula.var (lymVarY (n := n) (r := r) (M := M) (S := S) pr.2) := by
    dsimp only [rightY, pairs]; simp only [List.map_flatMap, List.map_map, Function.comp_def]
  have hPW := pkt_th_pointwise_imp (cnf := localLymShadowCNF n r M S) (avail := avail) (d := d) (w := w) (r * M) 10
      rightB rightY (by omega)
    (fun i h1 h2 => by
      have hhi : i < pairs.length := by simpa [hRB_eq] using h1
      have hgetB : rightB[i] = .var (lymVarX pairs[i].1) := by simp only [hRB_eq, List.getElem_map]
      have hgetY : rightY[i] = .var (lymVarY pairs[i].2) := by simp only [hRY_eq, List.getElem_map]
      have hmem : pairs[i] ∈ pairs := List.getElem_mem hhi
      simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hmem
      rcases hmem with ⟨b, a, hpab, heq⟩; rw [hgetB, hgetY, ← heq]
      have hcl : ([⟨lymVarX a, false⟩, ⟨lymVarY b, true⟩] : Clause _) ∈ localLymShadowCNF n r M S := by
        simp only [localLymShadowCNF, List.mem_append]; left; left; right
        simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact ⟨a, b, of_decide_eq_true hpab, rfl⟩
      exact pkt_clause_imp hcl (by omega) (by omega)) (by omega) (by omega) (by omega)
  have hP3 := pkt_th_of_perm (cnf := localLymShadowCNF n r M S) (avail := avail) (d := d) (w := w) (r * M) hPerm3
      (by omega) (by omega)
  have hYsD : PKTFormula.depth.maxDepth ys ≤ 0 := maxDepth_map_le 0 _ _ fun _ _ => Nat.le_refl 0
  have hYsS : PKTFormula.size.sumSize ys ≤ nr1 := by
    simpa [ys] using sumSize_vars_le ys fun f hf => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl
  have hRepYD : PKTFormula.depth.maxDepth (repFlat (n - r + 1) ys) ≤ 0 :=
    (repFlat_maxDepth_le (n - r + 1) ys).trans hYsD
  have hRepYS : PKTFormula.size.sumSize (repFlat (n - r + 1) ys) ≤ r * nr := by
    rw [repFlat_sumSize]; have := Nat.mul_le_mul_left (n - r + 1) hYsS; rwa [← hChooseEq] at this
  have hMono := pkt_th_mono (cnf := localLymShadowCNF n r M S) (avail := avail) (d := d) (w := w)
    (a := (n - r + 1) * S + 1) (b := r * M) (repFlat (n - r + 1) ys) (by omega) (by omega) (by omega)
  rw [repFlat_length] at hMono; simp only [ys, List.length_map, List.length_finRange, ← hChooseEq] at hMono
  have hwRepY : 6 * ((U + 1) * PKTFormula.size.sumSize ys) + 20 ≤ w := by
    have hU12 := (Nat.mul_le_mul (show U + 1 ≤ 2 * U by omega) (hYsS.trans hnr1U)).trans_eq (by ring : _ = 2 * U ^ 2)
    have := hU12.trans (Nat.mul_le_mul_left 2 (hpow 2 3 (by decide))); have := Nat.pow_pos hU1 (n := 3); omega
  have hRepY := pkt_th_replicate_le (cnf := localLymShadowCNF n r M S) (avail := avail) (d := d) (w := w) U S ys
    (n - r + 1) (by omega) (by omega) hwRepY
  have hnr_le : nr ≤ r * nr := Nat.le_mul_of_pos_left nr hr1
  have hnr1_le : nr1 ≤ r * nr := by rw [hChooseEq]; exact Nat.le_mul_of_pos_left nr1 (by omega)
  have hc1 := pkt_cut' (.th M xs) hThX hRepX (Γ := []) (Δ := [.th (r * M) (repFlat r xs)])
  have hc2 := pkt_cut' (.th (r * M) (repFlat r xs)) hc1 hP12 (Γ := []) (Δ := [.th (r * M) rightB])
  have hc3 := pkt_cut' (.th (r * M) rightB) hc2 hPW (Γ := []) (Δ := [.th (r * M) rightY])
  have hc4 := pkt_cut' (.th (r * M) rightY) hc3 hP3 (Γ := []) (Δ := [.th (r * M) (repFlat (n - r + 1) ys)])
  have hc5 := pkt_cut' (.th (r * M) (repFlat (n - r + 1) ys)) hc4 hMono (Γ := [])
    (Δ := [.th ((n - r + 1) * S + 1) (repFlat (n - r + 1) ys)])
  have hc6 := pkt_cut' (.th ((n - r + 1) * S + 1) (repFlat (n - r + 1) ys)) hc5 hRepY (Γ := []) (Δ := [.th (S + 1) ys])
  refine hc6.steps_le ?_; have hY : ys.length = nr1 := by simp [ys]
  rw [hXsL, hY, hRBL, hRYL]
  exact localLym_phase1_steps_le (hr_le_nr1.trans hnr1U) (hrn_le_nr.trans hnrU) hnrU hMU hSU hnr1U hU2
private theorem localLym_q_refute {n r M S d w : Nat} {avail : List (PKTSequent (lymNumVars n r M S))}
    (hd : 2 ≤ d) (hw : 16 * (Nat.choose n r + Nat.choose n (r - 1) + M + S + 2) ^ 3 + 100 ≤ w) :
    let U := Nat.choose n r + Nat.choose n (r - 1) + M + S + 2
    let ys := (List.finRange (kSubsetsList n (r - 1)).length).map
      fun b => PKTFormula.var (lymVarY (n := n) (r := r) (M := M) (S := S) b)
    PKTDerives (localLymShadowCNF n r M S) avail d w ⟨[.th (S + 1) ys], []⟩ (2 ^ 20 * U ^ 14) := by
  let nr1 := (kSubsetsList n (r - 1)).length; let U := Nat.choose n r + Nat.choose n (r - 1) + M + S + 2
  have hwU : 16 * U ^ 3 + 100 ≤ w := hw; have hnr1 : nr1 = Nat.choose n (r - 1) := kSubsetsList_length n (r - 1)
  have hU2 : 2 ≤ U := (by dsimp only [U]; omega); have hU1 : 1 ≤ U := (by omega)
  have hpow : ∀ a b, a ≤ b → U ^ a ≤ U ^ b := fun a b h => Nat.pow_le_pow_right hU1 h
  have hnr1U : nr1 ≤ U := (by rw [hnr1]; dsimp only [U]; omega); have hSU : S ≤ U := (by dsimp only [U]; omega)
  have hP23 := hpow 2 3 (by decide); have hP3 := Nat.pow_pos hU1 (n := 3)
  let ys := (List.finRange nr1).map fun b => PKTFormula.var (lymVarY (n := n) (r := r) (M := M) (S := S) b)
  let qRow : Fin nr1 → List (PKTFormula (lymNumVars n r M S)) :=
    fun b => (List.finRange S).map fun j => .var (lymVarQ b j)
  let qCol : Fin S → List (PKTFormula (lymNumVars n r M S)) :=
    fun j => (List.finRange nr1).map fun b => .var (lymVarQ b j)
  let qCols := (List.finRange S).map qCol
  let qFlatR := (List.finRange nr1).flatMap qRow; let qFlatC := (List.finRange S).flatMap qCol
  have hbg : qFlatR.Perm qFlatC ∧ qFlatR.length = nr1 * S ∧ qFlatC.length = nr1 * S ∧
      PKTFormula.depth.maxDepth qFlatR ≤ 0 ∧ PKTFormula.depth.maxDepth qFlatC ≤ 0 ∧
      PKTFormula.size.sumSize qFlatR ≤ nr1 * S ∧ PKTFormula.size.sumSize qFlatC ≤ nr1 * S :=
    bipartite_var_grid_props (lymVarQ (n := n) (r := r) (M := M) (S := S))
  rcases hbg with ⟨hQPerm, hQRL, hQCL, hQRD, hQCD, hQRS, hQCS⟩
  have hwQ : nr1 * S ≤ U ^ 2 := (Nat.mul_le_mul hnr1U hSU).trans_eq (by ring)
  have hwQ3 : nr1 * S ≤ U ^ 3 := hwQ.trans (hpow 2 3 (by decide))
  have hYsD : PKTFormula.depth.maxDepth ys ≤ 0 := maxDepth_map_le 0 _ _ fun _ _ => Nat.le_refl 0
  have hYsS : PKTFormula.size.sumSize ys ≤ nr1 := by
    simpa [ys] using sumSize_vars_le ys fun f hf => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl
  have hW_q : 6 * PKTFormula.size.sumSize ys + 6 * PKTFormula.size.sumSize qFlatR + 20 ≤ w := by
    have := hnr1U.trans (Nat.le_self_pow (by decide : 3 ≠ 0) U); omega
  let sQRow := 3 * S + 10 + (40 * (S + 1) * (S + 1) * S + 1) + 4
  have h4S : 4 * S + 16 ≤ w := by have := hSU.trans (Nat.le_self_pow (by decide : 3 ≠ 0) U); omega
  have hEqFlatR : ((List.finRange nr1).map qRow).flatten = qFlatR := (flatMap_eq_flatten_map qRow _).symm
  have hEqFlatC : ((List.finRange S).map qCol).flatten = qFlatC := (flatMap_eq_flatten_map qCol _).symm
  have hExp := pkt_impRow_expand_blocks (cnf := localLymShadowCNF n r M S) (avail := avail) (d := d) (w := w)
    (S + 1) (U ^ 2) sQRow ys ((List.finRange nr1).map qRow) (by simp [ys])
    (by rw [hEqFlatR, hQRL]; exact hwQ)
    (fun i h1 _ => by
      simp only [ys, List.length_map, List.length_finRange] at h1
      simp only [ys, List.getElem_map, List.getElem_finRange]; let b : Fin nr1 := ⟨i, h1⟩
      change PKTDerives (localLymShadowCNF n r M S) avail d w ⟨[.var (lymVarY b)], [.th 1 (qRow b)]⟩ sQRow
      have hcl' : (⟨lymVarY b, false⟩ :: (((List.finRange S).map (lymVarQ b)).map fun j => ⟨j, true⟩)) ∈
          localLymShadowCNF n r M S := by
        simp only [localLymShadowCNF, List.mem_append, List.map_map, Function.comp_def]
        exact Or.inl (Or.inr (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩))
      have hImpOr := pkt_clause_imp_orList (avail := avail) (d := d) (w := w) hcl' (by omega)
        (by simp only [List.length_map, List.length_finRange]; exact h4S)
      have hEqR : ((List.finRange S).map (lymVarQ b)).map PKTFormula.var = qRow b := by
        simp [qRow, List.map_map, Function.comp_def]
      rw [hEqR, List.length_map, List.length_finRange] at hImpOr
      have hQD : PKTFormula.depth.maxDepth (qRow b) ≤ 0 := maxDepth_map_le 0 _ _ fun _ _ => Nat.le_refl 0
      have hQS : PKTFormula.size.sumSize (qRow b) ≤ S := by
        simpa [qRow] using sumSize_vars_le (qRow b) fun f hf => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl
      have hOrTh := pkt_orList_imp_th1 (cnf := localLymShadowCNF n r M S) (avail := avail) (d := d) (w := w) (qRow b)
        (by omega) (by have := hQS; omega)
      simp only [qRow, List.length_map, List.length_finRange] at hOrTh
      exact (pkt_cut' (.orList (qRow b)) hImpOr hOrTh (Γ := [.var (lymVarY b)]) (Δ := [.th 1 (qRow b)])).steps_le
        (by dsimp only [sQRow]; omega))
    (by omega) (by rw [hEqFlatR]; omega) (by rw [hEqFlatR]; exact hW_q)
  have hExpS := hExp.subset fun z hz => by
    rw [List.mem_singleton.mp hz, hEqFlatR]; exact mem_impRow ys qFlatR (Nat.le_refl (S + 1))
  simp only [ys, List.length_map, List.length_finRange] at hExpS
  have hPermQ := pkt_th_of_perm (cnf := localLymShadowCNF n r M S) (avail := avail) (d := d) (w := w) (S + 1) hQPerm
      (by omega) (by omega)
  let sQC := nr1 * (nr1 * 15 + 5) + 2
  have hRefQ := pkt_th_refute_atMostOne (cnf := localLymShadowCNF n r M S) (avail := avail) (d := d) (w := w) S
    (U ^ 2) sQC qCols (by simp [qCols])
    (by simp only [qCols]; rw [hEqFlatC, hQCL]; exact hwQ)
    (fun blk hblk => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hblk
      have hQD : PKTFormula.depth.maxDepth (qCol j) ≤ 0 := maxDepth_map_le 0 _ _ fun _ _ => Nat.le_refl 0
      have hQS : PKTFormula.size.sumSize (qCol j) ≤ nr1 := by
        simpa [qCol] using sumSize_vars_le (qCol j) fun f hf => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl
      have h1 := pkt_th2_refute_of_pairwise (cnf := localLymShadowCNF n r M S) (avail := avail) (d := d) (w := w)
          (s := 11) (qCol j)
        (fun u v hu hv huv => by
          simp only [qCol, List.length_map, List.length_finRange] at hu hv
          simp only [qCol, List.getElem_map, List.getElem_finRange]
          have hcl : ([⟨lymVarQ ⟨u, hu⟩ j, false⟩, ⟨lymVarQ ⟨v, hv⟩ j, false⟩] : Clause _) ∈
              localLymShadowCNF n r M S := by
            simp only [localLymShadowCNF, List.mem_append]; right
            simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
            exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), mem_orderedPairs.mpr huv, j, rfl⟩
          exact pkt_clause_conflict hcl (by omega) (by omega))
        (by omega) (by have := hnr1U.trans (Nat.le_self_pow (by decide : 3 ≠ 0) U); omega)
      simpa [qCol] using h1.steps_le (Nat.le_refl _))
    (by simp only [qCols]; rw [hEqFlatC]; omega)
    (by simp only [qCols]; rw [hEqFlatC]; have := hnr1U.trans (Nat.le_self_pow (by decide : 3 ≠ 0) U); omega)
  simp only [qCols, List.length_map, List.length_finRange] at hRefQ; rw [hEqFlatC] at hRefQ
  have hwQsum : 2 * PKTFormula.size.sumSize ys + 2 * PKTFormula.size.sumSize qFlatR +
      2 * PKTFormula.size.sumSize qFlatC + 20 ≤ w := by
    have := hnr1U.trans (Nat.le_self_pow (by decide : 3 ≠ 0) U); omega
  have hc1 := pkt_cut' (.th (S + 1) qFlatR) hExpS hPermQ (Γ := [.th (S + 1) ys]) (Δ := [.th (S + 1) qFlatC])
    (hφd := by dsimp only [PKTFormula.depth]; omega)
    (hd := by dsimp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth]; omega)
    (hw := by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
  have hc2 := pkt_cut' (.th (S + 1) qFlatC) hc1 hRefQ (Γ := [.th (S + 1) ys]) (Δ := [])
    (hφd := by dsimp only [PKTFormula.depth]; omega)
    (hd := by dsimp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth]; omega)
    (hw := by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
  refine hc2.steps_le ?_; simp only [hQRL, hQCL]
  have hQ := localLym_q_steps_le (nr1 := nr1) (S := S) (U := U) (sQRow := sQRow) (sQC := sQC)
    (by rw [hnr1]; dsimp only [U]; omega) (by dsimp only [U]; omega) hU2 rfl rfl
  change _ ≤ 2 ^ 20 * U ^ 14; omega
/-- **Local LYM Shadow Inequality in Depth-`2` `PKT` (`localLym_pkt_refutation`):**
For `(n - r + 1) * S < r * M`, `localLymShadowCNF n r M S` has an explicit depth-`2` `PKT` refutation
of polynomial step count in `C(n, r) + C(n, r - 1) + M + S + 2`. -/
theorem localLym_pkt_refutation {n r M S d w : Nat} {avail : List (PKTSequent (lymNumVars n r M S))}
    (hviol : (n - r + 1) * S < r * M) (hd : 2 ≤ d)
    (hw : 16 * (Nat.choose n r + Nat.choose n (r - 1) + M + S + 2) ^ 3 + 100 ≤ w) :
    ∃ K : Nat, K ≤ 2 ^ 24 * (Nat.choose n r + Nat.choose n (r - 1) + M + S + 2) ^ 14 ∧
      PKTDerives (localLymShadowCNF n r M S) avail d w ⟨[], []⟩ K := by
  let nr := (kSubsetsList n r).length; let U := Nat.choose n r + Nat.choose n (r - 1) + M + S + 2
  have hwU : 16 * U ^ 3 + 100 ≤ w := hw; have hnr : nr = Nat.choose n r := kSubsetsList_length n r
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun h => by subst h; simp at hviol
  have hM1 : 1 ≤ M := Nat.pos_of_ne_zero fun h => by subst h; simp at hviol
  have hU2 : 2 ≤ U := (by dsimp only [U]; omega); have hU1 : 1 ≤ U := (by omega)
  have hpow : ∀ a b, a ≤ b → U ^ a ≤ U ^ b := fun a b h => Nat.pow_le_pow_right hU1 h
  by_cases hrn : n < r
  · have hAs0 : nr = 0 := by rw [hnr]; exact Nat.choose_eq_zero_of_lt hrn
    have hcl : ([] : Clause (lymNumVars n r M S)) ∈ localLymShadowCNF n r M S := by
      have h0 : ((List.finRange nr).map fun a => ⟨lymVarP ⟨0, hM1⟩ a, true⟩) ∈ localLymShadowCNF n r M S := by
        simp only [localLymShadowCNF, List.mem_append]
        exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl (List.mem_map.mpr ⟨⟨0, hM1⟩, List.mem_finRange _, rfl⟩)
      have hnil : List.finRange nr = [] := by rw [hAs0]; rfl
      simpa [hnil] using h0
    have hHyp : PKTDerives (localLymShadowCNF n r M S) avail d w ⟨[], [.orList []]⟩ 1 := PKTDerives.hyp hcl
      (by omega) (by simp only [clauseToPKT, List.map_nil, PKTFormula.size, PKTFormula.size.sumSize]; omega)
    have hOr : PKTDerives (localLymShadowCNF n r M S) avail d w ⟨[.orList []], []⟩ 1 := PKTDerives.orL
      (cnf := localLymShadowCNF n r M S) (avail := avail) (d := d) (w := w) (Γ := []) (Δ := []) ([] : List _)
      PKTDerivesL.nil (by dsimp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth]; omega)
      (by dsimp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
    have hCut0 := pkt_cut' (.orList []) hHyp hOr (Γ := []) (Δ := [])
      (hφd := by dsimp only [PKTFormula.depth, PKTFormula.depth.maxDepth]; omega)
      (hd := by dsimp only [PKTSequent.depth, PKTFormula.depth.maxDepth]; omega)
      (hw := by dsimp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
    refine ⟨5, Nat.le_trans (by decide : 5 ≤ 2 ^ 24) (Nat.le_mul_of_pos_right _ (Nat.pow_pos hU1)),
      hCut0.steps_le (by omega)⟩
  · have hrcn : r ≤ n := Nat.le_of_not_lt hrn; have hnrPos : 1 ≤ nr := by rw [hnr]; exact Nat.choose_pos hrcn
    have hnrU : nr ≤ U := (by rw [hnr]; dsimp only [U]; omega); have hMU : M ≤ U := (by dsimp only [U]; omega)
    have hwP : 8 * (M * nr + nr + 2) + 20 ≤ w := by
      have := ((Nat.mul_le_mul hMU hnrU).trans_eq (by ring : U * U = U ^ 2)).trans (hpow 2 3 (by decide))
      have := hnrU.trans (Nat.le_self_pow (by decide : 3 ≠ 0) U); have := Nat.pow_pos hU1 (n := 3); omega
    obtain ⟨K1, hK1, hThX⟩ := pkt_pigeonhole_to_x (cnf := localLymShadowCNF n r M S) (avail := avail) (d := d) (w := w)
        lymVarP lymVarX hM1 hnrPos
      (fun i => by simp only [localLymShadowCNF, List.mem_append, List.mem_map, List.mem_finRange]
                   exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl ⟨i, trivial, rfl⟩)
      (fun q hq a => by
        simp only [localLymShadowCNF, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
        exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨q, hq, a, rfl⟩)
      (fun i a => by
        simp only [localLymShadowCNF, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
        exact Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨i, a, rfl⟩) (by omega) hwP
    have hK1' : K1 ≤ 2 ^ 18 * U ^ 14 := hK1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (by change M + nr + 2 ≤ U; rw [hnr]; dsimp only [U]; omega) 14))
    let xs := (List.finRange nr).map fun a => PKTFormula.var (lymVarX (n := n) (r := r) (M := M) (S := S) a)
    by_cases hMgt : nr < M
    · have hXsD : PKTFormula.depth.maxDepth xs ≤ 0 := maxDepth_map_le 0 _ _ fun _ _ => Nat.le_refl 0
      have hXsS : PKTFormula.size.sumSize xs ≤ nr := by
        simpa [xs] using sumSize_vars_le xs fun f hf => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl
      have hRef := pkt_th_refute_gt_length (cnf := localLymShadowCNF n r M S) (avail := avail) (d := d) (w := w)
          (k := M) xs (by simp [xs]; exact hMgt) (by omega) (by omega)
      refine ⟨_, ?_, pkt_cut' (.th M xs) hThX hRef (Γ := []) (Δ := [])⟩
      have hRefB := refuteAtMostOneStepCost_le_poly (B := nr) (M := nr) (s := 6) (U := U)
        (by dsimp only [U]; rw [← hnr]; omega) (by omega) hU2
      have := (Nat.mul_le_mul hnrU (by have := Nat.pow_pos hU1 (n := 4); exact (by omega :
          refuteAtMostOneStepCost nr nr 6 ≤ 286 * U ^ 4))).trans_eq (by ring : U * (286 * U ^ 4) = 286 * U ^ 5)
      have := (Nat.mul_le_mul (Nat.mul_le_mul_left 14 (show nr + 1 ≤ U by omega))
        (show M + 1 ≤ U by dsimp only [U]; omega)).trans_eq (by ring : 14 * U * U = 14 * U ^ 2)
      have := hpow 5 14 (by decide); have := hpow 2 14 (by decide)
      have := hMU.trans (Nat.le_self_pow (by decide : 14 ≠ 0) U)
      have := Nat.pow_pos hU1 (n := 14); simp only [xs, List.length_map, List.length_finRange]
      clear hThX hRef hXsD hXsS hRefB
      change K1 + (nr * refuteAtMostOneStepCost nr nr 6 + 14 * (nr + 1) * (M + 1) + 3 * M + 10) + 3 ≤ 2 ^ 24 * U ^ 14
      omega
    · have hMle : M ≤ nr := Nat.le_of_not_lt hMgt
      let nr1 := (kSubsetsList n (r - 1)).length
      have hnr1 : nr1 = Nat.choose n (r - 1) := kSubsetsList_length n (r - 1)
      let ys := (List.finRange nr1).map fun b => PKTFormula.var (lymVarY (n := n) (r := r) (M := M) (S := S) b)
      have hYsD : PKTFormula.depth.maxDepth ys ≤ 0 := maxDepth_map_le 0 _ _ fun _ _ => Nat.le_refl 0
      have hYsS : PKTFormula.size.sumSize ys ≤ nr1 := by
        simpa [ys] using sumSize_vars_le ys fun f hf => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl
      have hnr1U : nr1 ≤ U := by rw [hnr1]; dsimp only [U]; omega
      have hCutW : (⟨[], []⟩ : PKTSequent (lymNumVars n r M S)).size + (PKTFormula.th (S + 1) ys).size ≤ w := by
        have := hnr1U.trans (Nat.le_self_pow (by decide : 3 ≠ 0) U); have := Nat.pow_pos hU1 (n := 3)
        simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega
      refine ⟨_, ?_, pkt_cut' _ (localLym_phase1 hviol hd hw hr1 hM1 hrcn hMle hThX)
        (localLym_q_refute (n := n) (r := r) (M := M) (S := S) (avail := avail) hd hw) (Γ := []) (Δ := [])
        (hφd := by pkt_depth) (hw := hCutW)⟩
      have := Nat.pow_pos hU1 (n := 14); clear hThX hwP hYsD hYsS hCutW
      change (K1 + 2 ^ 20 * U ^ 14) + 2 ^ 20 * U ^ 14 + 3 ≤ 2 ^ 24 * U ^ 14; omega
private theorem pkt_tc0_mul_bound {K w U p Cw Kpow Rpow : Nat} (hK : K ≤ 2 ^ 24 * U ^ p) (hw : w ≤ Cw * U ^ 4)
    (hU : 1 ≤ U) (hC : Cw * 2 ^ 25 + 1 ≤ 2 ^ Kpow) (hp : p + 4 = Rpow) :
    (K + 1) * w + 1 ≤ 2 ^ Kpow * U ^ Rpow := by
  subst hp; have := Nat.pow_pos hU (n := p); have hUR := Nat.pow_pos hU (n := p + 4)
  have hK' : K + 1 ≤ 2 ^ 25 * U ^ p := by omega
  have h1 : (K + 1) * w ≤ (Cw * 2 ^ 25) * U ^ (p + 4) :=
    (Nat.mul_le_mul hK' hw).trans_eq (by rw [Nat.pow_add]; ring)
  have h2 := Nat.add_le_add h1 hUR; rw [← Nat.add_one_mul] at h2
  exact h2.trans (Nat.mul_le_mul_right (U ^ (p + 4)) hC)
private theorem localLym_tc0_mul_bound {K w U : Nat} (hK : K ≤ 2 ^ 24 * U ^ 14) (hw : w ≤ 29 * U ^ 3) (hU : 1 ≤ U) :
    (K + 1) * w + 1 ≤ 2 ^ 30 * U ^ 17 := by
  have := Nat.pow_pos hU (n := 14); have hU17 := Nat.pow_pos hU (n := 17)
  have hK' : K + 1 ≤ 2 ^ 25 * U ^ 14 := by omega
  have h1 : (K + 1) * w ≤ (29 * 2 ^ 25) * U ^ 17 := (Nat.mul_le_mul hK' hw).trans_eq (by ring)
  have h2 := Nat.add_le_add h1 hU17; rw [← Nat.add_one_mul] at h2
  exact h2.trans (Nat.mul_le_mul_right (U ^ 17) (by decide : 29 * 2 ^ 25 + 1 ≤ 2 ^ 30))
/-- **Depth-`2` `TC⁰`-Frege Polynomial Upper Bound for Local LYM (`tc0Frege_proves_localLym_poly`):** -/
theorem tc0Frege_proves_localLym_poly {n r M S : Nat} (hviol : (n - r + 1) * S < r * M) :
    ∃ π : PKTRefutation (localLymShadowCNF n r M S) 2,
      π.symbolSize ≤ 2 ^ 30 * (Nat.choose n r + Nat.choose n (r - 1) + M + S + 2) ^ 17 := by
  let U := Nat.choose n r + Nat.choose n (r - 1) + M + S + 2; let w := 16 * U ^ 3 + 100
  obtain ⟨K, hK, hRef⟩ := localLym_pkt_refutation (n := n) (r := r) (M := M) (S := S) (avail := []) (d := 2) (w := w)
      hviol (Nat.le_refl 2) (Nat.le_refl w)
  have hU1 : 1 ≤ U := Nat.le_add_left 1 _; have hU2 : 2 ≤ U := Nat.le_add_left 2 _
  obtain ⟨π, _, hSym⟩ := hRef.toRefutation (by dsimp only [w]; omega)
  have hU3_8 : 8 ≤ U ^ 3 := (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left hU2 3)
  have hw29 : w ≤ 29 * U ^ 3 := by dsimp only [w]; omega
  exact ⟨π, Nat.le_trans hSym (localLym_tc0_mul_bound (U := U) hK hw29 hU1)⟩
/-- **Unrestricted `Frege` Polynomial Upper Bound for Local LYM (`frege_proves_localLym_poly`):** -/
theorem frege_proves_localLym_poly {n r M S : Nat} (hviol : (n - r + 1) * S < r * M) :
    ∃ π : FregeRefutation (localLymShadowCNF n r M S), π.symbolSize ≤
      2 ^ 51 * 8192 ^ 2 * (2 ^ 30 * (Nat.choose n r + Nat.choose n (r - 1) + M + S + 2) ^ 17 + 2) ^ 34 :=
  let ⟨π0, _⟩ := tc0Frege_proves_localLym_poly hviol; let ⟨π, hπ⟩ := tc0_frege_to_frege π0
  ⟨π, Nat.le_trans hπ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 34))⟩
/-- Boolean-cube cone formula `spernerCone n pred := ⋁_{S : pred S} x_S` of depth `≤ 1` and size `≤ 2^n + 1`. -/
def spernerCone (n : Nat) (pred : Finset (Fin n) → Bool) {M : Nat} : PKTFormula (spernerNumVars n M) :=
  .orList ((List.finRange (2 ^ n)).filterMap fun m =>
    if pred (maskToFinset m) then some (.var (spernerVarX m)) else none)
private theorem length_filterMap_le {α β : Type} (f : α → Option β) :
    ∀ xs : List α, (xs.filterMap f).length ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by have := length_filterMap_le f xs; dsimp only [List.filterMap]; cases f x <;> simp <;> omega
private theorem mem_spernerCone_iff {n M : Nat} (pred : Finset (Fin n) → Bool) (f : PKTFormula (spernerNumVars n M)) :
    f ∈ ((List.finRange (2 ^ n)).filterMap fun m => if pred (maskToFinset m) then some (PKTFormula.var (spernerVarX m))
        else none) ↔ ∃ m : Fin (2 ^ n), pred (maskToFinset m) = true ∧ f = .var (spernerVarX m) := by
  simp only [List.mem_filterMap, List.mem_finRange, true_and]; constructor
  · rintro ⟨m, hm⟩; split_ifs at hm with hp; exact ⟨m, hp, (Option.some.inj hm).symm⟩
  · rintro ⟨m, hp, rfl⟩; refine ⟨m, ?_⟩; simp [hp]
private theorem depth_spernerCone_le (n : Nat) (pred : Finset (Fin n) → Bool) {M : Nat} :
    (spernerCone n pred (M := M)).depth ≤ 1 := by
  have := maxDepth_vars_le _ fun f hf => by obtain ⟨_, _, rfl⟩ := (mem_spernerCone_iff (M := M) pred f).mp hf; rfl
  dsimp only [spernerCone, PKTFormula.depth]; omega
private theorem size_spernerCone_le (n : Nat) (pred : Finset (Fin n) → Bool) {M : Nat} :
    (spernerCone n pred (M := M)).size ≤ 2 ^ n + 1 := by
  let L := (List.finRange (2 ^ n)).filterMap fun m =>
    if pred (maskToFinset m) then some (PKTFormula.var (spernerVarX (M := M) m)) else none
  have hs : PKTFormula.size.sumSize L ≤ L.length :=
    sumSize_vars_le L fun f hf => by obtain ⟨_, _, rfl⟩ := (mem_spernerCone_iff (M := M) pred f).mp hf; rfl
  have hl : L.length ≤ 2 ^ n := (length_filterMap_le _ (List.finRange (2 ^ n))).trans_eq List.length_finRange
  dsimp only [spernerCone, PKTFormula.size]; change 1 + PKTFormula.size.sumSize L ≤ 2 ^ n + 1; omega
private theorem spernerAtom_imp_spernerCone {n M d w : Nat} {avail : List (PKTSequent (spernerNumVars n M))}
    (pred : Finset (Fin n) → Bool) (m : Fin (2 ^ n)) (hm : pred (maskToFinset m) = true) (hd : 1 ≤ d)
    (hw : 2 * (2 ^ n) + 8 ≤ w) :
    PKTDerives (spernerAntichainCNF n M) avail d w ⟨[.var (spernerVarX m)], [spernerCone n pred]⟩ 3 := by
  have hmem := (mem_spernerCone_iff (M := M) pred (.var (spernerVarX m))).mpr ⟨m, hm, rfl⟩
  have hsC := size_spernerCone_le n pred (M := M); have hdC := depth_spernerCone_le n pred (M := M)
  dsimp only [spernerCone, PKTFormula.depth, PKTFormula.size] at hsC hdC
  exact PKTDerives.orR_mem hmem (PKTDerives.ax (.var (spernerVarX m)) (by simp) (by simp) (by pkt_depth)
    (by pkt_size)) (by pkt_depth) (by pkt_size)
private theorem spernerCone_mono {n M d w : Nat} {avail : List (PKTSequent (spernerNumVars n M))}
    {p₁ p₂ : Finset (Fin n) → Bool} (himp : ∀ S, p₁ S = true → p₂ S = true) (hd : 1 ≤ d) (hw : 4 * (2 ^ n) + 16 ≤ w) :
    PKTDerives (spernerAntichainCNF n M) avail d w ⟨[spernerCone n p₁], [spernerCone n p₂]⟩ (3 * 2 ^ n + 2) := by
  let L1 := (List.finRange (2 ^ n)).filterMap fun m =>
    if p₁ (maskToFinset m) then some (PKTFormula.var (spernerVarX (M := M) m)) else none
  have hL1d := maxDepth_vars_le L1 fun f hf => by obtain ⟨_, _, rfl⟩ := (mem_spernerCone_iff (M := M) p₁ f).mp hf; rfl
  have hL1l : L1.length ≤ 2 ^ n := (length_filterMap_le _ (List.finRange (2 ^ n))).trans_eq List.length_finRange
  have hL1s : PKTFormula.size.sumSize L1 ≤ 2 ^ n := Nat.le_trans
    (sumSize_vars_le L1 fun f hf => by obtain ⟨_, _, rfl⟩ := (mem_spernerCone_iff (M := M) p₁ f).mp hf; rfl) hL1l
  have := size_spernerCone_le n p₂ (M := M); have := depth_spernerCone_le n p₂ (M := M)
  refine (PKTDerives.orL L1 (PKTDerivesL.of_forall_mem L1 (fun f => ⟨[f], [spernerCone n p₂]⟩) 3 fun f hf => by
    obtain ⟨m, hm1, rfl⟩ := (mem_spernerCone_iff (M := M) p₁ f).mp hf
    exact spernerAtom_imp_spernerCone p₂ m (himp _ hm1) hd (by omega)) (by pkt_depth) (by pkt_size)).steps_le
    (by have := Nat.mul_le_mul_right 3 hL1l; omega)
private theorem spernerCone_mono_sCone {n M d w : Nat} {avail : List (PKTSequent (spernerNumVars n M))}
    {p₁ p₂ : Finset (Fin n) → Bool} (himp : ∀ S, p₁ S = true → p₂ S = true) (hd : 1 ≤ d) (hw : 4 * (2 ^ n) + 16 ≤ w) :
    PKTDerives (spernerAntichainCNF n M) avail d w ⟨[spernerCone n p₁], [spernerCone n p₂]⟩
      (2 ^ n * (14 * 2 ^ n + 6) + 20) := (spernerCone_mono himp hd hw).steps_le
    (by have := Nat.mul_le_mul_right (14 * 2 ^ n + 6) (Nat.one_le_two_pow : 1 ≤ 2 ^ n); omega)
private theorem spernerCone_atom_conflict {n M d w : Nat} {avail : List (PKTSequent (spernerNumVars n M))}
    (m : Fin (2 ^ n)) (p : Finset (Fin n) → Bool)
    (hstrict : ∀ T, p T = true → maskToFinset m ⊂ T ∨ T ⊂ maskToFinset m) (hd : 1 ≤ d) (hw : 4 * (2 ^ n) + 20 ≤ w) :
    PKTDerives (spernerAntichainCNF n M) avail d w ⟨[.var (spernerVarX m), spernerCone n p], []⟩ (14 * 2 ^ n + 5) := by
  let L := (List.finRange (2 ^ n)).filterMap fun m' =>
    if p (maskToFinset m') then some (PKTFormula.var (spernerVarX (M := M) m')) else none
  have hLd := maxDepth_vars_le L fun f hf => by obtain ⟨_, _, rfl⟩ := (mem_spernerCone_iff (M := M) p f).mp hf; rfl
  have hLl : L.length ≤ 2 ^ n := (length_filterMap_le _ (List.finRange (2 ^ n))).trans_eq List.length_finRange
  have hLs : PKTFormula.size.sumSize L ≤ 2 ^ n := Nat.le_trans
    (sumSize_vars_le L fun f hf => by obtain ⟨_, _, rfl⟩ := (mem_spernerCone_iff (M := M) p f).mp hf; rfl) hLl
  have hAnti : ∀ a b : Fin (2 ^ n), maskToFinset a ⊂ maskToFinset b →
      ([⟨spernerVarX (M := M) a, false⟩, ⟨spernerVarX b, false⟩] : Clause _) ∈
        spernerAntichainCNF n M := fun a b h => by
    simp only [spernerAntichainCNF, List.mem_append]; right
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact ⟨a, b, h, rfl⟩
  have h1 : PKTDerives (spernerAntichainCNF n M) avail d w ⟨[.orList L, .var (spernerVarX m)], []⟩
      (14 * L.length + 1) :=
    PKTDerives.orL (avail := avail) L (PKTDerivesL.of_forall_mem (avail := avail) L
        (fun f => ⟨[f, .var (spernerVarX m)], []⟩) 14 fun f hf => by
      obtain ⟨m', hm', rfl⟩ := (mem_spernerCone_iff (M := M) p f).mp hf; rcases hstrict _ hm' with hlt | hgt
      · exact (pkt_struct' (pkt_clause_conflict (avail := avail) (d := d) (w := w) (hAnti m m' hlt) hd (by omega))
          (Γ := [.var (spernerVarX m'), .var (spernerVarX m)]) (Δ := [])).steps_le (by omega)
      · exact (pkt_clause_conflict (avail := avail) (d := d) (w := w) (hAnti m' m hgt) hd (by omega)).steps_le
          (by omega))
      (by have := hLd; pkt_depth) (by pkt_size)
  exact (h1.swapL (by have := hLd; pkt_depth) (by pkt_size)).steps_le (by have := Nat.mul_le_mul_right 14 hLl; omega)
private theorem spernerCone_conflict {n M d w : Nat} {avail : List (PKTSequent (spernerNumVars n M))}
    {p₁ p₂ : Finset (Fin n) → Bool} (hstrict : ∀ S T, p₁ S = true → p₂ T = true → S ⊂ T ∨ T ⊂ S)
    (hd : 1 ≤ d) (hw : 4 * (2 ^ n) + 24 ≤ w) :
    PKTDerives (spernerAntichainCNF n M) avail d w ⟨[spernerCone n p₁, spernerCone n p₂], []⟩
      (2 ^ n * (14 * 2 ^ n + 6) + 2) := by
  let L₁ := (List.finRange (2 ^ n)).filterMap fun m =>
    if p₁ (maskToFinset m) then some (PKTFormula.var (spernerVarX (M := M) m)) else none
  have hLd := maxDepth_vars_le L₁ fun f hf => by obtain ⟨_, _, rfl⟩ := (mem_spernerCone_iff (M := M) p₁ f).mp hf; rfl
  have hLl : L₁.length ≤ 2 ^ n := (length_filterMap_le _ _).trans_eq List.length_finRange
  have hLs : PKTFormula.size.sumSize L₁ ≤ 2 ^ n := Nat.le_trans
    (sumSize_vars_le L₁ fun f hf => by obtain ⟨_, _, rfl⟩ := (mem_spernerCone_iff (M := M) p₁ f).mp hf; rfl) hLl
  have hdC := depth_spernerCone_le n p₂ (M := M); have hsC := size_spernerCone_le n p₂ (M := M)
  have hP2 : (14 * 2 ^ n + 6) * L₁.length ≤ 2 ^ n * (14 * 2 ^ n + 6) := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hLl
  refine (PKTDerives.orL L₁ (PKTDerivesL.of_forall_mem L₁ (fun f => ⟨[f, spernerCone n p₂], []⟩) (14 * 2 ^ n + 6)
    fun f hf => by
      obtain ⟨m, hm1, rfl⟩ := (mem_spernerCone_iff (M := M) p₁ f).mp hf
      exact (spernerCone_atom_conflict m p₂ (fun T hT => hstrict _ T hm1 hT) hd (by omega)).steps_le (by omega))
    (by pkt_depth) (by pkt_size)).steps_le (by omega)
private def natRange (a b : Nat) : List Nat := (List.range (b - a)).map (· + a)
private theorem natRange_self (a : Nat) : natRange a a = [] := by simp [natRange]
private theorem natRange_zero (k : Nat) : natRange 0 k = List.range k := by simp [natRange]
private theorem natRange_cons {a b : Nat} (h : a < b) : natRange a b = a :: natRange (a + 1) b := by
  rw [natRange, show b - a = (b - (a + 1)) + 1 by omega, List.range_succ_eq_map]
  simp only [natRange, List.map_cons, List.map_map, Function.comp_def]
  exact congrArg₂ (· :: ·) (Nat.zero_add a) (List.map_congr_left fun x _ => by omega)
private theorem natRange_snoc {a b : Nat} (h : a < b) : natRange a b = natRange a (b - 1) ++ [b - 1] := by
  rw [natRange, show b - a = (b - 1 - a) + 1 by omega, List.range_succ, List.map_append]; simp [natRange]; omega
private theorem natRange_split {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    natRange a c = natRange a b ++ natRange b c := by
  rw [natRange, show c - a = (b - a) + (c - b) by omega, List.range_add, List.map_append]; congr 1
  simp only [natRange, List.map_map, Function.comp_def]; apply List.map_congr_left; intro x _; omega
private theorem finsetToMask_injective {n : Nat} : Function.Injective (@finsetToMask n) :=
  fun _ _ h => by simpa using congrArg maskToFinset h
private theorem sperner_level_perm (n : Nat) :
    (List.finRange (2 ^ n)).Perm ((natRange 0 (n + 1)).flatMap fun r => (kSubsetsList n r).map finsetToMask) := by
  rw [natRange_zero]; refine (List.perm_ext_iff_of_nodup (List.nodup_finRange (2 ^ n)) ?_).mpr ?_
  · rw [List.nodup_flatMap]; refine ⟨fun r _ => (kSubsetsList_nodup n r).map finsetToMask_injective, ?_⟩
    exact (@List.nodup_range (n + 1)).imp fun {r₁ r₂} hne m h1 h2 => by
      obtain ⟨S₁, hS1, rfl⟩ := List.mem_map.mp h1; obtain ⟨S₂, hS2, hEq⟩ := List.mem_map.mp h2
      rw [mem_kSubsetsList_iff] at hS1 hS2; exact hne (hS1.symm.trans ((finsetToMask_injective hEq.symm) ▸ hS2))
  · intro m; simp only [List.mem_finRange, List.mem_flatMap, List.mem_range, List.mem_map, mem_kSubsetsList_iff,
      true_iff]
    refine ⟨(maskToFinset m).card, Nat.lt_succ_of_le ?_, maskToFinset m, rfl, finsetToMask_maskToFinset m⟩
    calc (maskToFinset m).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
private def spXOf (n M : Nat) (S : Finset (Fin n)) : PKTFormula (spernerNumVars n M) :=
  .var (spernerVarX (finsetToMask S))
private def spUpOf (n M : Nat) (A : Finset (Fin n)) : PKTFormula (spernerNumVars n M) :=
  spernerCone n fun S => decide (S ⊆ A)
private def spDnOf (n M : Nat) (B : Finset (Fin n)) : PKTFormula (spernerNumVars n M) :=
  spernerCone n fun S => decide (B ⊆ S)
private def spMidOf (n M : Nat) (A : Finset (Fin n)) : PKTFormula (spernerNumVars n M) :=
  spernerCone n fun S => decide (S ⊆ A ∨ A ⊆ S)
private def spLvlX (n M r : Nat) : List (PKTFormula (spernerNumVars n M)) := (kSubsetsList n r).map (spXOf n M)
private def spLvlU (n M r : Nat) : List (PKTFormula (spernerNumVars n M)) := (kSubsetsList n r).map (spUpOf n M)
private def spLvlD (n M r : Nat) : List (PKTFormula (spernerNumVars n M)) := (kSubsetsList n r).map (spDnOf n M)
private def spMidX (n M a b : Nat) : List (PKTFormula (spernerNumVars n M)) := (natRange a b).flatMap (spLvlX n M)
private def spUpInv (n M t : Nat) : List (PKTFormula (spernerNumVars n M)) :=
  spLvlU n M t ++ spMidX n M (t + 1) n ++ spLvlD n M n
private def spDnInv (n M r : Nat) : List (PKTFormula (spernerNumVars n M)) :=
  spLvlU n M (n / 2) ++ spMidX n M (n / 2 + 1) r ++ spLvlD n M r
private theorem spSumK_le {n a b : Nat} (hab : a ≤ b) (hbc : b ≤ n + 1) :
    ((natRange a b).flatMap (kSubsetsList n)).length ≤ 2 ^ n := by
  have hsp : natRange 0 (n + 1) = natRange 0 a ++ (natRange a b ++ natRange b (n + 1)) := by
    rw [natRange_split (Nat.zero_le a) (by omega), natRange_split hab hbc]
  have hlen : ((natRange 0 (n + 1)).flatMap (kSubsetsList n)).length = 2 ^ n := by
    have hperm := (sperner_level_perm n).length_eq; rw [List.length_finRange] at hperm
    have hlen' : ((natRange 0 (n + 1)).flatMap fun r => (kSubsetsList n r).map finsetToMask).length = 2 ^ n :=
      hperm.symm
    simpa only [List.length_flatMap, List.length_map] using hlen'
  rw [← hlen, hsp]; simp only [List.flatMap_append, List.length_append]; omega
private theorem spUpInv_len_le {n M t : Nat} (ht : t ≤ n / 2) (hn1 : 1 ≤ n) : (spUpInv n M t).length ≤ 2 ^ n := by
  have hm : n / 2 < n := Nat.div_lt_self hn1 (by decide)
  have h1 := spSumK_le (n := n) (a := t) (b := n + 1) (by omega) (Nat.le_refl _)
  have h2 : natRange t (n + 1) = t :: (natRange (t + 1) n ++ [n]) := by
    rw [natRange_cons (by omega), natRange_snoc (by omega)]; rfl
  dsimp only [spUpInv, spLvlU, spMidX, spLvlD]; simp only [List.length_append, List.length_map, List.length_flatMap]
  rw [h2] at h1
  simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.length_append, List.append_nil] at h1
  simpa only [spLvlX, List.length_flatMap, List.length_map, Nat.add_assoc] using h1
private theorem spDnInv_len_le {n M r : Nat} (hm : n / 2 + 1 ≤ r) (hr : r ≤ n) : (spDnInv n M r).length ≤ 2 ^ n := by
  have h1 := spSumK_le (n := n) (a := n / 2) (b := r + 1) (by omega) (by omega)
  have h2 : natRange (n / 2) (r + 1) = n / 2 :: (natRange (n / 2 + 1) r ++ [r]) := by
    rw [natRange_cons (by omega), natRange_snoc (by omega)]; rfl
  dsimp only [spDnInv, spLvlU, spMidX, spLvlD]; simp only [List.length_append, List.length_map, List.length_flatMap]
  rw [h2] at h1
  simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.length_append, List.append_nil] at h1
  simpa only [spLvlX, List.length_flatMap, List.length_map, Nat.add_assoc] using h1
private theorem spInv_depth_size {n M d : Nat} (hd : 3 ≤ d) (fs : List (PKTFormula (spernerNumVars n M)))
    (hfs : ∀ f ∈ fs, (∃ S, f = spXOf n M S) ∨ (∃ pred, f = spernerCone n pred)) :
    PKTFormula.depth.maxDepth fs + 1 ≤ d ∧ ∀ f ∈ fs, f.size ≤ 2 ^ n + 1 := by
  refine ⟨?_, fun f hf => ?_⟩
  · have hm : PKTFormula.depth.maxDepth fs ≤ 1 := (PKTFormula.maxDepth_le_iff _ _).mpr fun f hf => by
      rcases hfs f hf with ⟨S, rfl⟩ | ⟨pred, rfl⟩; exacts [Nat.zero_le 1, depth_spernerCone_le n pred]
    omega
  · rcases hfs f hf with ⟨S, rfl⟩ | ⟨pred, rfl⟩; exacts [Nat.le_add_left 1 (2 ^ n), size_spernerCone_le n pred]
private theorem spUpInv_ds {n M d : Nat} (hd : 3 ≤ d) (t : Nat) :
    PKTFormula.depth.maxDepth (spUpInv n M t) + 1 ≤ d ∧ ∀ f ∈ spUpInv n M t, f.size ≤ 2 ^ n + 1 :=
  spInv_depth_size hd _ fun f hf => by
    simp only [spUpInv, List.mem_append, List.mem_flatMap, spLvlU, spMidX, spLvlD, spLvlX, List.mem_map] at hf
    rcases hf with (⟨_, _, rfl⟩ | ⟨_, _, S, _, rfl⟩) | ⟨_, _, rfl⟩
    exacts [Or.inr ⟨_, rfl⟩, Or.inl ⟨S, rfl⟩, Or.inr ⟨_, rfl⟩]
private theorem spDnInv_ds {n M d : Nat} (hd : 3 ≤ d) (r : Nat) :
    PKTFormula.depth.maxDepth (spDnInv n M r) + 1 ≤ d ∧ ∀ f ∈ spDnInv n M r, f.size ≤ 2 ^ n + 1 :=
  spInv_depth_size hd _ fun f hf => by
    simp only [spDnInv, List.mem_append, List.mem_flatMap, spLvlU, spMidX, spLvlD, spLvlX, List.mem_map] at hf
    rcases hf with (⟨_, _, rfl⟩ | ⟨_, _, S, _, rfl⟩) | ⟨_, _, rfl⟩
    exacts [Or.inr ⟨_, rfl⟩, Or.inl ⟨S, rfl⟩, Or.inr ⟨_, rfl⟩]
private theorem sp_th_cut {n M d w K₁ K₂ : Nat} {avail : List (PKTSequent (spernerNumVars n M))}
    (hd : 3 ≤ d) (hw : 64 * (2 ^ n + M + 2) ^ 4 + 128 ≤ w) (L₁ L₂ : List (PKTFormula (spernerNumVars n M)))
    (h1 : PKTDerives (spernerAntichainCNF n M) avail d w ⟨[], [.th M L₁]⟩ K₁)
    (h2 : PKTDerives (spernerAntichainCNF n M) avail d w ⟨[.th M L₁], [.th M L₂]⟩ K₂)
    (hd1 : PKTFormula.depth.maxDepth L₁ + 1 ≤ d) (hd2 : PKTFormula.depth.maxDepth L₂ + 1 ≤ d)
    (hs1 : ∀ f ∈ L₁, f.size ≤ 2 ^ n + 1) (hs2 : ∀ f ∈ L₂, f.size ≤ 2 ^ n + 1)
    (hl1 : L₁.length ≤ 2 ^ n) (hl2 : L₂.length ≤ 2 ^ n) :
    PKTDerives (spernerAntichainCNF n M) avail d w ⟨[], [.th M L₂]⟩ (K₁ + K₂ + 3) := by
  let P := 2 ^ n; let U := P + M + 2; let Fsz := P + 1; have hwU : 64 * U ^ 4 + 128 ≤ w := hw
  have hU1 : 1 ≤ U := Nat.le_add_left 1 _; have hPU : P ≤ U := (by dsimp only [U]; omega)
  have hS1 : PKTFormula.size.sumSize L₁ ≤ P * Fsz :=
    (sumSize_le_of_forall Fsz L₁ hs1).trans (Nat.mul_le_mul_right Fsz hl1)
  have hS2 : PKTFormula.size.sumSize L₂ ≤ P * Fsz :=
    (sumSize_le_of_forall Fsz L₂ hs2).trans (Nat.mul_le_mul_right Fsz hl2)
  have hFszU : Fsz ≤ U := (by dsimp only [U, Fsz]; omega)
  have hPF : P * Fsz ≤ U ^ 2 := (Nat.mul_le_mul hPU hFszU).trans_eq (by ring)
  have hU24 := Nat.pow_le_pow_right hU1 (by decide : 2 ≤ 4); have hU4p := Nat.pow_pos hU1 (n := 4)
  exact pkt_cut' (.th M L₁) h1 h2 (Γ := []) (Δ := [.th M L₂]) (hφd := by dsimp only [PKTFormula.depth]; omega)
    (hd := by dsimp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth]; omega)
    (hw := by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
private theorem sperner_base_step {n M d w K1 : Nat} {avail : List (PKTSequent (spernerNumVars n M))}
    (hn1 : 1 ≤ n) (hd : 3 ≤ d) (hw : 64 * (2 ^ n + M + 2) ^ 4 + 128 ≤ w)
    (hThX : PKTDerives (spernerAntichainCNF n M) avail d w
      ⟨[], [.th M ((List.finRange (2 ^ n)).map fun m => .var (spernerVarX m))]⟩ K1) :
    PKTDerives (spernerAntichainCNF n M) avail d w ⟨[], [.th M (spUpInv n M 0)]⟩
      (K1 + 10240 * (2 ^ n + M + 2) ^ 4 + 300 * (2 ^ n + M + 2) ^ 4 + 10) := by
  let P := 2 ^ n; let U := P + M + 2; let Fsz := P + 1; have hwU : 64 * U ^ 4 + 128 ≤ w := hw
  let xs := (List.finRange P).map fun m => PKTFormula.var (spernerVarX (n := n) (M := M) m)
  have hU1 : 1 ≤ U := Nat.le_add_left 1 _; have hPU : P ≤ U := (by dsimp only [U]; omega)
  have hpow : ∀ a b, a ≤ b → U ^ a ≤ U ^ b := fun a b h => Nat.pow_le_pow_right hU1 h
  have hPerm0 : xs.Perm (spLvlX n M 0 ++ spMidX n M 1 n ++ spLvlX n M n) := by
    have h0 : (natRange 0 (n + 1)).flatMap (spLvlX n M) = spLvlX n M 0 ++ spMidX n M 1 n ++ spLvlX n M n := by
      have hs : natRange 0 (n + 1) = 0 :: (natRange 1 n ++ [n]) := by
        rw [natRange_cons (by omega), natRange_snoc (by omega)]; rfl
      rw [hs]; simp [spMidX, List.append_assoc]
    have hfun : spLvlX n M = fun r => ((kSubsetsList n r).map finsetToMask).map fun m =>
        PKTFormula.var (spernerVarX (n := n) (M := M) m) := by
      funext r; simp only [spLvlX, List.map_map, Function.comp_def]; rfl
    have hp := (sperner_level_perm n).map fun m => PKTFormula.var (spernerVarX (n := n) (M := M) m)
    rw [List.map_flatMap] at hp; rw [← h0, hfun]; exact hp
  have h0D := spInv_depth_size (n := n) (M := M) hd (spLvlX n M 0 ++ spMidX n M 1 n ++ spLvlX n M n) fun f hf => by
    simp only [List.mem_append, List.mem_flatMap, spLvlX, spMidX, List.mem_map] at hf
    rcases hf with (⟨S, _, rfl⟩ | ⟨_, _, S, _, rfl⟩) | ⟨S, _, rfl⟩ <;> exact Or.inl ⟨S, rfl⟩
  have hUp0D := spUpInv_ds (n := n) (M := M) hd 0
  have hXsD : PKTFormula.depth.maxDepth xs ≤ 0 := maxDepth_map_le 0 _ _ fun _ _ => Nat.le_refl 0
  have hXsS : PKTFormula.size.sumSize xs ≤ P := by
    simpa [xs] using sumSize_vars_le xs fun f hf => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl
  have hP4 := hPU.trans (Nat.le_self_pow (by decide : 4 ≠ 0) U); have hU4 := Nat.pow_pos hU1 (n := 4)
  have h2n := Nat.one_le_two_pow (n := n); have hW4P : 4 * P + 24 ≤ w := by omega
  have hPerm0D := pkt_th_of_perm (cnf := spernerAntichainCNF n M) (avail := avail) (d := d) (w := w) M hPerm0
    (by omega) (by omega)
  let A := spLvlX n M 0 ++ spMidX n M 1 n; let B := A ++ spLvlX n M n
  have hlenB : B.length = P := by rw [← hPerm0.length_eq]; simp [xs]
  have hFszU : Fsz ≤ U := (by dsimp only [U, Fsz]; omega)
  have hsB : PKTFormula.size.sumSize (spLvlX n M 0 ++ spMidX n M 1 n ++ spLvlX n M n) ≤ P * Fsz :=
    (sumSize_le_of_forall Fsz _ h0D.2).trans (Nat.mul_le_mul_right Fsz hlenB.le)
  have hPF : P * Fsz ≤ U ^ 2 := (Nat.mul_le_mul hPU hFszU).trans_eq (by ring); have hU24 := hpow 2 4 (by decide)
  have hAtom : ∀ (S : Finset (Fin n)) (pred : Finset (Fin n) → Bool), pred S = true →
      PKTDerives (spernerAntichainCNF n M) avail d w ⟨[spXOf n M S], [spernerCone n pred]⟩ 3 := fun S pred hp =>
    spernerAtom_imp_spernerCone pred (finsetToMask S) (by rw [maskToFinset_finsetToMask]; exact hp) (by omega)
      (by omega)
  have hF2 : List.Forall₂ (fun f g => PKTDerives (spernerAntichainCNF n M) avail d w ⟨[f], [g]⟩ 3) B
      (spUpInv n M 0) := by
    show List.Forall₂ _ (spLvlX n M 0 ++ spMidX n M 1 n ++ spLvlX n M n)
      (spLvlU n M 0 ++ spMidX n M 1 n ++ spLvlD n M n)
    refine List.rel_append (List.rel_append ?_ (List.forall₂_same.mpr fun f hf => ?_)) ?_
    · simp only [spLvlX, spLvlU, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun S _ => hAtom S _ (decide_eq_true (Finset.Subset.refl S))
    · have hfB : f ∈ spLvlX n M 0 ++ spMidX n M 1 n ++ spLvlX n M n :=
        List.mem_append_left _ (List.mem_append_right _ hf)
      have := h0D.1; have := PKTFormula.depth_le_maxDepth_of_mem hfB; have := h0D.2 f hfB
      exact (PKTDerives.ax f (by simp) (by simp)
        (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, Nat.max_zero, Nat.max_self]; omega)
        (by simp only [PKTSequent.size, PKTFormula.size.sumSize]; omega)).steps_le (by omega)
    · simp only [spLvlX, spLvlD, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun S _ => hAtom S _ (decide_eq_true (Finset.Subset.refl S))
  have hPW0 := pkt_th_pointwise_imp (cnf := spernerAntichainCNF n M) (avail := avail) (d := d) (w := w) M 3
    B (spUpInv n M 0) hF2.length_eq (fun i h1 h2 => (List.forall₂_iff_get.mp hF2).2 i h1 h2)
    h0D.1 hUp0D.1 (by
      have hs1 : PKTFormula.size.sumSize B ≤ B.length * Fsz := sumSize_le_of_forall Fsz _ h0D.2
      have hs2 := sumSize_le_of_forall Fsz _ hUp0D.2
      have h1 : B.length * Fsz ≤ U ^ 2 := (Nat.mul_le_mul (by omega : _ ≤ U) hFszU).trans_eq (by ring)
      have h2 : (spUpInv n M 0).length * Fsz ≤ U ^ 2 := (Nat.mul_le_mul ((spUpInv_len_le (Nat.zero_le _) hn1).trans
          hPU) hFszU).trans_eq (by ring)
      have := hpow 2 4 (by decide); have := Nat.pow_pos hU1 (n := 4); omega)
  have hc1 := pkt_cut' (.th M xs) hThX hPerm0D (Γ := []) (Δ := [.th M (spLvlX n M 0 ++ spMidX n M 1 n ++ spLvlX n M n)])
    (hd := by have := h0D.1; dsimp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth]; omega)
    (hw := by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
  have hlen0 : B.length ≤ 2 ^ n := hlenB.le
  have hc2 := sp_th_cut hd hw B (spUpInv n M 0) hc1 hPW0 h0D.1 hUp0D.1 h0D.2 hUp0D.2 hlen0
    (spUpInv_len_le (Nat.zero_le _) hn1)
  have hp0 := perm_budget_le (L := xs.length) (K := M) (N := U) (by simp [xs]; dsimp only [U]; omega)
    (by dsimp only [U]; omega) hU1
  have hpw0 : (B.length + 1) * (14 * (B.length + 1) * (M + 1) + (M + 1) * (3 + 12) + 4) ≤ 300 * U ^ 4 := by
    rw [hlenB]; have h1 := (Nat.mul_le_mul (Nat.mul_le_mul_left 14 (show P + 1 ≤ U by dsimp only [U]; omega))
      (show M + 1 ≤ U by dsimp only [U]; omega)).trans_eq (by ring : 14 * U * U = 14 * U ^ 2)
    have h2 := (Nat.mul_le_mul_right 15 (show M + 1 ≤ U by dsimp only [U]; omega)).trans
      (Nat.mul_le_mul_right 15 (Nat.le_self_pow (by decide : 2 ≠ 0) U))
    have := (Nat.mul_le_mul (show P + 1 ≤ U by dsimp only [U]; omega) (show 14 * (P + 1) * (M + 1) +
      (M + 1) * (3 + 12) + 4 ≤ 33 * U ^ 2 by have := Nat.pow_pos hU1 (n := 2); omega)).trans_eq
        (by ring : U * (33 * U ^ 2) = 33 * U ^ 3)
    have := hpow 3 4 (by decide); omega
  refine hc2.steps_le ?_; have := Nat.pow_pos hU1 (n := 4); clear hThX hPerm0 h0D hUp0D hPerm0D hPW0 hc1 hc2
  change _ ≤ K1 + 10240 * U ^ 4 + 300 * U ^ 4 + 10; omega
private theorem sp_loop_bounds {n M w : Nat} (hn1 : 1 ≤ n) (hw : 64 * (2 ^ n + M + 2) ^ 4 + 128 ≤ w) :
    let P := 2 ^ n; let U := P + M + 2; let Fsz := P + 1; let sCone := 2 ^ n * (14 * 2 ^ n + 6) + 20
    sCone ≤ 20 * U ^ 2 ∧ (∀ R ≤ P, 24 * ((R + 1) * (P + 1) * Fsz + 2) + 80 ≤ w) ∧
      4 * P + 24 ≤ w ∧ n ≤ P ∧ n / 2 < n := by
  intro P U Fsz sCone; have hwU : 64 * U ^ 4 + 128 ≤ w := hw; have hU1 : 1 ≤ U := Nat.le_add_left 1 _
  have hPU : P ≤ U := (by dsimp only [U]; omega); have hU2 : 2 ≤ U := Nat.le_add_left 2 _
  have hpow : ∀ a b, a ≤ b → U ^ a ≤ U ^ b := fun a b h => Nat.pow_le_pow_right hU1 h
  refine ⟨?_, fun R hR => ?_, ?_, Nat.lt_two_pow_self.le, Nat.div_lt_self hn1 (by decide)⟩
  · have h14 : 14 * P + 6 ≤ 14 * U := (by dsimp only [U]; omega)
    have h1 := (Nat.mul_le_mul hPU h14).trans_eq (by ring : U * (14 * U) = 14 * U ^ 2)
    have hsq : 4 ≤ U ^ 2 := (Nat.mul_le_mul hU2 hU2).trans_eq (by ring); dsimp only [sCone]
    change P * (14 * P + 6) + 20 ≤ 20 * U ^ 2; omega
  · have h1 := Nat.mul_le_mul (Nat.mul_le_mul (by dsimp only [U]; omega : R + 1 ≤ U)
      (by dsimp only [U]; omega : P + 1 ≤ U)) (by dsimp only [U, Fsz]; omega : Fsz ≤ U)
    have he : U * U * U = U ^ 3 := (by ring); have := hpow 3 4 (by decide); have := Nat.pow_pos hU1 (n := 4); omega
  · have := hPU.trans (Nat.le_self_pow (by decide : 4 ≠ 0) U)
    have := Nat.pow_pos hU1 (n := 4); omega
private theorem sperner_up_loop {n M d w K0 : Nat} {avail : List (PKTSequent (spernerNumVars n M))}
    (hn1 : 1 ≤ n) (hM1 : 1 ≤ M) (hMle : M ≤ 2 ^ n) (hd : 3 ≤ d) (hw : 64 * (2 ^ n + M + 2) ^ 4 + 128 ≤ w)
    (hBase : PKTDerives (spernerAntichainCNF n M) avail d w ⟨[], [.th M (spUpInv n M 0)]⟩ K0) :
    ∀ t, t ≤ n / 2 → PKTDerives (spernerAntichainCNF n M) avail d w ⟨[], [.th M (spUpInv n M t)]⟩
      (K0 + t * (2 ^ 19 * (2 ^ n + M + 2) ^ 14 + 4)) := by
  let P := 2 ^ n; let U := P + M + 2; let Fsz := P + 1; have hU1 : 1 ≤ U := (by dsimp only [U]; omega)
  have hwU : 64 * U ^ 4 + 128 ≤ w := hw; let sCone := 2 ^ n * (14 * 2 ^ n + 6) + 20
  have hU2 : 2 ≤ U := (by dsimp only [U]; omega); have hPU : P ≤ U := (by dsimp only [U]; omega)
  have hsC14 : 14 * 2 ^ n + 5 ≤ sCone := Nat.le_trans (by omega)
    (Nat.add_le_add_right (Nat.mul_le_mul_right (14 * 2 ^ n + 6) (Nat.one_le_two_pow (n := n))) 20)
  obtain ⟨hsCone, hwCol, hW4P, hnP, hm0_lt⟩ := sp_loop_bounds hn1 hw; intro t; induction t with
  | zero => intro _; simpa using hBase
  | succ t ih =>
      intro htm0; have ih' := ih (by omega); have ht_lt : t < n / 2 := (by omega); have hStepPerm : (spUpInv n M t).Perm
          (spLvlU n M t ++ spLvlX n M (t + 1) ++ (spMidX n M (t + 2) n ++ spLvlD n M n)) := by
        have hs : natRange (t + 1) n = (t + 1) :: natRange (t + 2) n := natRange_cons (by omega)
        dsimp only [spUpInv, spMidX]; rw [hs, List.flatMap_cons]; simp only [List.append_assoc]; exact List.Perm.refl _
      have hCurrD := spUpInv_ds (n := n) (M := M) hd t
      have hOutD := spInv_depth_size (n := n) (M := M) hd (spLvlU n M (t + 1)) fun f hf => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; exact Or.inr ⟨_, rfl⟩
      have hDegL : ∀ B ∈ kSubsetsList n t, ((kSubsetsList n (t + 1)).filter fun A => decide (B ⊆ A)).length = n - t :=
        fun B hB => kSubsetsList_sup_filter_length n t (by omega) B (mem_kSubsetsList_iff.mp hB)
      have hDegR : ∀ A ∈ kSubsetsList n (t + 1),
          ((kSubsetsList n t).filter fun B => decide (B ⊆ A)).length ≤ n - t := fun A hA => by
        have := kSubsetsList_sub_filter_length n (t + 1) (by omega) A (mem_kSubsetsList_iff.mp hA)
        simp only [Nat.add_sub_cancel] at this; rw [this]; omega
      have hFszC : ∀ f ∈ spUpInv n M t, f.size ≤ Fsz := hCurrD.2
      have hFszO : ∀ A ∈ kSubsetsList n (t + 1), (spUpOf n M A).size ≤ Fsz := fun A _ => size_spernerCone_le n _
      obtain ⟨Ku, hKu, hCol⟩ := pkt_th_bipartite_collapse (cnf := spernerAntichainCNF n M) (avail := avail)
        (d := d) (w := w) (R := n - t) (M := M) (Cmax := P) (Fsz := Fsz) (s := sCone) (U := U) (by omega)
        (by omega) hM1 hMle (Nat.le_add_left 1 P) hPU hsCone hU2 (spUpInv n M t)
        (kSubsetsList n t) (kSubsetsList n (t + 1)) (fun B A => decide (B ⊆ A)) (spUpOf n M) (spXOf n M) (spUpOf n M)
        (spMidX n M (t + 2) n ++ spLvlD n M n) hStepPerm (spUpInv_len_le (by omega) hn1) hDegL hDegR
        (fun B hB A hA hBA => (spernerCone_atom_conflict (finsetToMask A) _ (fun S hS => Or.inr (by
          rw [maskToFinset_finsetToMask]; exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.Subset.trans
            (of_decide_eq_true hS) (of_decide_eq_true hBA), fun heq => by
            have hc1 := Finset.card_le_card (of_decide_eq_true hS); have hBc := mem_kSubsetsList_iff.mp hB
            have hAc := mem_kSubsetsList_iff.mp hA; rw [heq] at hc1; omega⟩)) (by omega) (by omega)).steps_le hsC14)
        (fun B _ A _ hBA => spernerCone_mono_sCone (fun S hS => decide_eq_true (Finset.Subset.trans
          (of_decide_eq_true hS) (of_decide_eq_true hBA))) (by omega) (by omega))
        (fun A _ => (spernerAtom_imp_spernerCone _ (finsetToMask A) (by simp) (by omega) (by omega)).steps_le
          (by dsimp only [sCone]; omega))
        hCurrD.1 hOutD.1 hFszC hFszO (hwCol (n - t) (by omega))
      have hEqInv : List.map (spUpOf n M) (kSubsetsList n (t + 1)) ++ (spMidX n M (t + 2) n ++ spLvlD n M n) =
          spUpInv n M (t + 1) := by dsimp only [spUpInv, spLvlU]; rw [List.append_assoc]
      rw [hEqInv] at hCol
      have hNextD := spUpInv_ds (n := n) (M := M) hd (t + 1)
      have hc := sp_th_cut hd hw (spUpInv n M t) (spUpInv n M (t + 1)) ih' hCol hCurrD.1 hNextD.1 hCurrD.2 hNextD.2
        (spUpInv_len_le (by omega) hn1) (spUpInv_len_le htm0 hn1)
      refine hc.steps_le ?_
      clear ih ih' hStepPerm hCurrD hOutD hDegL hDegR hCol hc hwCol hW4P hnP hm0_lt hsCone hFszC hFszO hNextD hEqInv
      dsimp only [U, P] at hKu ⊢; rw [Nat.succ_mul t]; omega
private theorem sperner_dn_loop {n M d w K0 : Nat} {avail : List (PKTSequent (spernerNumVars n M))}
    (hn1 : 1 ≤ n) (hM1 : 1 ≤ M) (hMle : M ≤ 2 ^ n) (hd : 3 ≤ d) (hw : 64 * (2 ^ n + M + 2) ^ 4 + 128 ≤ w)
    (hDn0 : PKTDerives (spernerAntichainCNF n M) avail d w ⟨[], [.th M (spDnInv n M n)]⟩ K0) :
    ∀ k, k ≤ n - (n / 2 + 1) → PKTDerives (spernerAntichainCNF n M) avail d w ⟨[], [.th M (spDnInv n M (n - k))]⟩
      (K0 + k * (2 ^ 19 * (2 ^ n + M + 2) ^ 14 + 8 + 10240 * (2 ^ n + M + 2) ^ 4)) := by
  let P := 2 ^ n; let U := P + M + 2; let Fsz := P + 1; have hwU : 64 * U ^ 4 + 128 ≤ w := hw
  let sCone := 2 ^ n * (14 * 2 ^ n + 6) + 20; have hPU : P ≤ U := (by dsimp only [U]; omega)
  have hU1 : 1 ≤ U := Nat.le_add_left 1 _; have hU2 : 2 ≤ U := Nat.le_add_left 2 _
  have hpow : ∀ a b, a ≤ b → U ^ a ≤ U ^ b := fun a b h => Nat.pow_le_pow_right hU1 h
  have hsC14 : 14 * 2 ^ n + 5 ≤ sCone := Nat.le_trans (by omega)
    (Nat.add_le_add_right (Nat.mul_le_mul_right (14 * 2 ^ n + 6) (Nat.one_le_two_pow (n := n))) 20)
  obtain ⟨hsCone, hwCol, hW4P, hnP, hm0_lt⟩ := sp_loop_bounds hn1 hw; intro k; induction k with
  | zero => intro _; simpa using hDn0
  | succ k ih =>
      intro hkn; have ih' := ih (by omega); have hm_lt : n / 2 + 1 < n - k := (by omega)
      let r := n - k; have hr_eq : n - (k + 1) = r - 1 := (by omega)
      have hPermL : (spDnInv n M r).Perm
          (spLvlD n M r ++ spLvlX n M (r - 1) ++ (spLvlU n M (n / 2) ++ spMidX n M (n / 2 + 1) (r - 1))) := by
        have hs : natRange (n / 2 + 1) r = natRange (n / 2 + 1) (r - 1) ++ [r - 1] := natRange_snoc (by omega)
        dsimp only [spDnInv, spMidX]; rw [hs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have h2 := (@List.perm_append_comm _ (spLvlU n M (n / 2) ++ (natRange (n / 2 + 1) (r - 1)).flatMap
          (spLvlX n M)) (spLvlX n M (r - 1))).append_left (spLvlD n M r)
        exact List.perm_append_comm.trans (by simpa only [List.append_assoc] using h2)
      have hCurrD := spDnInv_ds (n := n) (M := M) hd r
      have hOutD := spInv_depth_size (n := n) (M := M) hd (spLvlD n M (r - 1)) fun f hf => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; exact Or.inr ⟨_, rfl⟩
      have hDegL : ∀ B ∈ kSubsetsList n r, ((kSubsetsList n (r - 1)).filter fun A => decide (A ⊆ B)).length = r :=
        fun B hB => kSubsetsList_sub_filter_length n r (by omega) B (mem_kSubsetsList_iff.mp hB)
      have hDegR : ∀ A ∈ kSubsetsList n (r - 1), ((kSubsetsList n r).filter fun B => decide (A ⊆ B)).length ≤ r :=
          fun A hA => by
        have := kSubsetsList_sup_filter_length n (r - 1) (by omega) A (mem_kSubsetsList_iff.mp hA)
        rw [show (r - 1) + 1 = r by omega] at this; rw [this]; omega
      have hFszC : ∀ f ∈ spDnInv n M r, f.size ≤ Fsz := hCurrD.2
      have hFszO : ∀ A ∈ kSubsetsList n (r - 1), (spDnOf n M A).size ≤ Fsz := fun A _ => size_spernerCone_le n _
      obtain ⟨Kd, hKd, hCol⟩ := pkt_th_bipartite_collapse (cnf := spernerAntichainCNF n M) (avail := avail)
        (d := d) (w := w) (R := r) (M := M) (Cmax := P) (Fsz := Fsz) (s := sCone) (U := U) (by omega)
        (by omega) hM1 hMle (Nat.le_add_left 1 P) hPU hsCone hU2 (spDnInv n M r)
        (kSubsetsList n r) (kSubsetsList n (r - 1)) (fun B A => decide (A ⊆ B)) (spDnOf n M) (spXOf n M) (spDnOf n M)
        (spLvlU n M (n / 2) ++ spMidX n M (n / 2 + 1) (r - 1)) hPermL (spDnInv_len_le (by omega) (by omega))
        hDegL hDegR (fun B hB A hA hAB => (spernerCone_atom_conflict (finsetToMask A) _ (fun T hT => Or.inl (by
          rw [maskToFinset_finsetToMask]; exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.Subset.trans
            (of_decide_eq_true hAB) (of_decide_eq_true hT), fun heq => by
            have hc := Finset.card_le_card (of_decide_eq_true hT); have hAc := mem_kSubsetsList_iff.mp hA
            have hBc := mem_kSubsetsList_iff.mp hB; rw [← heq] at hc; omega⟩)) (by omega) (by omega)).steps_le hsC14)
        (fun B _ A _ hAB => spernerCone_mono_sCone (fun T hT => decide_eq_true (Finset.Subset.trans
          (of_decide_eq_true hAB) (of_decide_eq_true hT))) (by omega) (by omega))
        (fun A _ => (spernerAtom_imp_spernerCone _ (finsetToMask A) (by simp) (by omega) (by omega)).steps_le
          (by dsimp only [sCone]; omega))
        hCurrD.1 hOutD.1 hFszC hFszO (hwCol r (by omega))
      let outL := spLvlD n M (r - 1) ++ (spLvlU n M (n / 2) ++ spMidX n M (n / 2 + 1) (r - 1))
      have hPermBack : outL.Perm (spDnInv n M (r - 1)) := by
        dsimp only [outL, spDnInv]
        exact List.perm_append_comm.trans (by simp only [List.append_assoc]; exact List.Perm.refl _)
      have hOutFullD := spInv_depth_size (n := n) (M := M) hd outL fun f hf => by
        simp only [outL, List.mem_append, List.mem_flatMap, spLvlU, spMidX, spLvlD, spLvlX, List.mem_map] at hf
        rcases hf with ⟨S, _, rfl⟩ | (⟨S, _, rfl⟩ | ⟨_, _, S, _, rfl⟩)
        exacts [Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, Or.inl ⟨S, rfl⟩]
      have hPrevDS := spDnInv_ds (n := n) (M := M) hd (r - 1)
      have hPrevLen := spDnInv_len_le (n := n) (M := M) (r := r - 1) (by omega) (by omega)
      have hOutFullS : PKTFormula.size.sumSize outL ≤ P * Fsz := Nat.le_trans
        (sumSize_le_of_forall Fsz _ hOutFullD.2) (Nat.mul_le_mul_right Fsz (hPermBack.length_eq ▸ hPrevLen))
      have hFszU : Fsz ≤ U := (by dsimp only [U, Fsz]; omega)
      have hPFsz : P * Fsz ≤ U ^ 2 := (Nat.mul_le_mul hPU hFszU).trans_eq (by ring)
      have hU24 := hpow 2 4 (by decide); have hU4p := Nat.pow_pos hU1 (n := 4)
      have hPB := pkt_th_of_perm (cnf := spernerAntichainCNF n M) (avail := avail) (d := d) (w := w) M hPermBack
        hOutFullD.1 (by omega)
      have hPBd := perm_budget_le (L := outL.length) (K := M) (N := U)
        (by rw [hPermBack.length_eq]; dsimp only [U]; omega) (by dsimp only [U]; omega) hU1
      have hc1 := sp_th_cut hd hw (spDnInv n M r) outL ih' hCol hCurrD.1 hOutFullD.1 hCurrD.2 hOutFullD.2
        (spDnInv_len_le (by omega) (by omega)) (hPermBack.length_eq ▸ hPrevLen)
      have hc2 := sp_th_cut hd hw outL (spDnInv n M (r - 1)) hc1 hPB hOutFullD.1 hPrevDS.1 hOutFullD.2 hPrevDS.2
        (hPermBack.length_eq ▸ hPrevLen) hPrevLen
      rw [hr_eq]; refine hc2.steps_le ?_
      clear ih ih' hPermL hCurrD hOutD hDegL hDegR hCol hPermBack hOutFullD hPB hc1 hc2 hwCol hW4P hnP hm0_lt hsCone
      clear hPrevDS hPrevLen hOutFullS hPFsz hU24 hU4p hFszC hFszO hFszU
      dsimp only [U, P] at hKd hPBd ⊢; rw [Nat.succ_mul k]; omega
private theorem sperner_mid_refute {n M d w : Nat} {avail : List (PKTSequent (spernerNumVars n M))}
    (hn1 : 1 ≤ n) (hM : Nat.choose n (n / 2) < M) (hMle : M ≤ 2 ^ n) (hd : 3 ≤ d)
    (hw : 64 * (2 ^ n + M + 2) ^ 4 + 128 ≤ w) :
    PKTDerives (spernerAntichainCNF n M) avail d w ⟨[.th M (spDnInv n M (n / 2 + 1))], []⟩
      (2 ^ 19 * (2 ^ n + M + 2) ^ 14 + 304 * (2 ^ n + M + 2) ^ 5 + 13) := by
  let P := 2 ^ n; let U := P + M + 2; let Fsz := P + 1; have hwU : 64 * U ^ 4 + 128 ≤ w := hw
  let sCone := 2 ^ n * (14 * 2 ^ n + 6) + 20; have hM1 : 1 ≤ M := Nat.lt_trans (Nat.choose_pos (Nat.div_le_self n 2)) hM
  have hU1 : 1 ≤ U := (by dsimp only [U]; omega); have hU2 : 2 ≤ U := (by dsimp only [U]; omega)
  have hPU : P ≤ U := (by dsimp only [U]; omega)
  have hpow : ∀ a b, a ≤ b → U ^ a ≤ U ^ b := fun a b h => Nat.pow_le_pow_right hU1 h
  obtain ⟨hsCone, hwCol, hW4P, hnP, hm0_lt⟩ := sp_loop_bounds hn1 hw
  have hMidPerm : (spDnInv n M (n / 2 + 1)).Perm (spLvlD n M (n / 2 + 1) ++ spLvlU n M (n / 2) ++ []) := by
    dsimp only [spDnInv, spMidX]; rw [natRange_self]; simp [List.perm_append_comm]
  have hOutMidD := spInv_depth_size (n := n) (M := M) hd ((kSubsetsList n (n / 2)).map (spMidOf n M))
    fun f hf => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; exact Or.inr ⟨_, rfl⟩
  have hDegLM : ∀ B ∈ kSubsetsList n (n / 2 + 1),
      ((kSubsetsList n (n / 2)).filter fun A => decide (A ⊆ B)).length = n / 2 + 1 := fun B hB =>
    kSubsetsList_sub_filter_length n (n / 2 + 1) (by omega) B (mem_kSubsetsList_iff.mp hB)
  have hDegRM : ∀ A ∈ kSubsetsList n (n / 2), ((kSubsetsList n (n / 2 + 1)).filter fun B =>
      decide (A ⊆ B)).length ≤ n / 2 + 1 := fun A hA => by
    have := kSubsetsList_sup_filter_length n (n / 2) hm0_lt A (mem_kSubsetsList_iff.mp hA); rw [this]; omega
  have hFszC : ∀ f ∈ spDnInv n M (n / 2 + 1), f.size ≤ Fsz := (spDnInv_ds (n := n) (M := M) hd _).2
  have hFszO : ∀ A ∈ kSubsetsList n (n / 2), (spMidOf n M A).size ≤ Fsz := fun A _ => size_spernerCone_le n _
  obtain ⟨Km, hKm, hMidCol⟩ := pkt_th_bipartite_collapse (cnf := spernerAntichainCNF n M) (avail := avail) (d := d)
    (w := w) (R := n / 2 + 1) (M := M) (Cmax := P) (Fsz := Fsz) (s := sCone) (U := U) (by omega)
    (hnP.trans' (by omega)) hM1 hMle (Nat.le_add_left 1 P) hPU hsCone hU2
    (spDnInv n M (n / 2 + 1)) (kSubsetsList n (n / 2 + 1)) (kSubsetsList n (n / 2)) (fun B A => decide (A ⊆ B))
    (spDnOf n M) (spUpOf n M) (spMidOf n M) [] hMidPerm (spDnInv_len_le (Nat.le_refl _) hm0_lt) hDegLM hDegRM
    (fun B hB A hA hAB => (spernerCone_conflict (fun S T hS hT => Or.inl (by
      have h1 : S ⊆ T := Finset.Subset.trans (of_decide_eq_true hS)
        (Finset.Subset.trans (of_decide_eq_true hAB) (of_decide_eq_true hT))
      exact Finset.ssubset_iff_subset_ne.mpr ⟨h1, fun heq => by
        have hc1 := Finset.card_le_card (of_decide_eq_true hS); have hc2 := Finset.card_le_card (of_decide_eq_true hT)
        have hAc := mem_kSubsetsList_iff.mp hA; have hBc := mem_kSubsetsList_iff.mp hB
        rw [heq] at hc1; omega⟩)) (by omega) (by omega)).steps_le (by dsimp only [sCone]; omega))
    (fun B _ A _ hAB => spernerCone_mono_sCone (fun T hT => decide_eq_true (Or.inr (Finset.Subset.trans
      (of_decide_eq_true hAB) (of_decide_eq_true hT)))) (by omega) (by omega))
    (fun A _ => spernerCone_mono_sCone (fun S hS => decide_eq_true (Or.inl (of_decide_eq_true hS))) (by omega)
      (by omega))
    (spDnInv_ds (n := n) (M := M) hd _).1 hOutMidD.1 hFszC hFszO (hwCol (n / 2 + 1) (by omega))
  let midL := (kSubsetsList n (n / 2)).map (spMidOf n M) ++ []
  have hMidLen : midL.length = Nat.choose n (n / 2) := by simp [midL, kSubsetsList_length]
  have hMidLen_le : midL.length ≤ P := by rw [hMidLen]; exact (Nat.lt_of_lt_of_le hM hMle).le
  have hMidS : PKTFormula.size.sumSize midL ≤ P * Fsz := Nat.le_trans
    (sumSize_le_of_forall Fsz _ (by simpa [midL] using hOutMidD.2)) (Nat.mul_le_mul_right Fsz hMidLen_le)
  have hPF4 : P * Fsz ≤ U ^ 4 := ((Nat.mul_le_mul hPU (by dsimp only [U, Fsz]; omega : Fsz ≤ U)).trans_eq
    (by ring : U * U = U ^ 2)).trans (hpow 2 4 (by decide))
  have hRefMid := pkt_th_refute_gt_length (cnf := spernerAntichainCNF n M) (avail := avail) (d := d) (w := w) (k := M)
    midL (by rw [hMidLen]; exact hM) (by have := hOutMidD.1; simp only [midL, List.append_nil]; omega)
    (by have := Nat.pow_pos hU1 (n := 4); omega)
  have hRefB := refuteAtMostOneStepCost_le_poly (B := P) (M := P) (s := 6) (U := U) (by dsimp only [U]; omega)
    (by dsimp only [U]; omega) hU2; have hRefMono := refuteAtMostOneStepCost_mono (s := 6) hMidLen_le hMidLen_le
  have hRef5 : midL.length * refuteAtMostOneStepCost midL.length midL.length 6 ≤ 286 * U ^ 5 :=
    (Nat.mul_le_mul (hMidLen_le.trans hPU) (by have := Nat.pow_pos hU1 (n := 4); omega)).trans_eq
      (by ring : U * (286 * U ^ 4) = 286 * U ^ 5)
  have hDnDS := spDnInv_ds (n := n) (M := M) hd (n / 2 + 1)
  have hDnS : PKTFormula.size.sumSize (spDnInv n M (n / 2 + 1)) ≤ P * Fsz := Nat.le_trans
    (sumSize_le_of_forall Fsz _ hDnDS.2) (Nat.mul_le_mul_right Fsz (spDnInv_len_le (Nat.le_refl _) hm0_lt))
  have hc := pkt_cut' (.th M midL) hMidCol hRefMid (Γ := [.th M (spDnInv n M (n / 2 + 1))]) (Δ := [])
    (hφd := by have := hOutMidD.1; simp only [PKTFormula.depth, midL, List.append_nil]; omega)
    (hd := by have := hDnDS.1; dsimp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth]; omega)
    (hw := by have := Nat.pow_pos hU1 (n := 4); simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]
              omega)
  refine hc.steps_le ?_; have := Nat.mul_le_mul_left 14 (hpow 2 5 (by decide)); have hP5 := Nat.pow_pos hU1 (n := 5)
  have := (Nat.mul_le_mul (Nat.mul_le_mul_left 14 (show midL.length + 1 ≤ U by dsimp only [U]; omega))
    (show M + 1 ≤ U by dsimp only [U]; omega)).trans_eq (by ring : 14 * U * U = 14 * U ^ 2)
  have hMU5 := Nat.mul_le_mul_left 3 ((show M ≤ U by dsimp only [U]; omega).trans
    (Nat.le_self_pow (by decide : 5 ≠ 0) U))
  clear hMidPerm hOutMidD hDegLM hDegRM hMidCol hRefMid hc hsCone hwCol hW4P hnP hm0_lt hMidS hDnDS hDnS hPF4 hRefB
    hRefMono hMidLen hMidLen_le hM hMle hU2 hU1 hpow; change _ ≤ 2 ^ 19 * U ^ 14 + 304 * U ^ 5 + 13; omega
private theorem sperner_main_steps_le {K1 n U : Nat} (hK1 : K1 ≤ 2 ^ 18 * U ^ 14)
    (hn : n / 2 + (n - (n / 2 + 1)) ≤ U) (hU : 1 ≤ U) :
    ((K1 + 10240 * U ^ 4 + 300 * U ^ 4 + 10 + n / 2 * (2 ^ 19 * U ^ 14 + 4)) +
      (n - (n / 2 + 1)) * (2 ^ 19 * U ^ 14 + 8 + 10240 * U ^ 4)) +
      (2 ^ 19 * U ^ 14 + 304 * U ^ 5 + 13) + 3 ≤ 2 ^ 24 * U ^ 15 := by
  have hpow : ∀ a b, a ≤ b → U ^ a ≤ U ^ b := fun a b h => Nat.pow_le_pow_right hU h
  have := hpow 4 14 (by decide); have := hpow 14 15 (by decide); have := hpow 5 15 (by decide)
  have := hpow 4 15 (by decide); have := Nat.pow_pos hU (n := 14); have := Nat.pow_pos hU (n := 15)
  have hB1 : 2 ^ 19 * U ^ 14 + 4 ≤ 2 ^ 20 * U ^ 14 := by omega
  have hB2 : 2 ^ 19 * U ^ 14 + 8 + 10240 * U ^ 4 ≤ 2 ^ 20 * U ^ 14 := by omega
  have hLoops := ((Nat.add_le_add (Nat.mul_le_mul_left _ hB1) (Nat.mul_le_mul_left _ hB2)).trans_eq
    (Nat.add_mul _ _ _).symm).trans ((Nat.mul_le_mul_right _ hn).trans_eq
      (by ring : U * (2 ^ 20 * U ^ 14) = 2 ^ 20 * U ^ 15))
  omega
/-- **Sperner's Theorem in Depth-`3` `PKT` (`sperner_pkt_refutation`):** -/
theorem sperner_pkt_refutation {n M d w : Nat} {avail : List (PKTSequent (spernerNumVars n M))}
    (hM : Nat.choose n (n / 2) < M) (hd : 3 ≤ d) (hw : 64 * (2 ^ n + M + 2) ^ 4 + 128 ≤ w) :
    ∃ K : Nat, K ≤ 2 ^ 24 * (2 ^ n + M + 2) ^ 15 ∧ PKTDerives (spernerAntichainCNF n M) avail d w ⟨[], []⟩ K := by
  let P := 2 ^ n; let U := P + M + 2; have hwU : 64 * U ^ 4 + 128 ≤ w := hw
  have hM1 : 1 ≤ M := Nat.lt_trans (Nat.choose_pos (Nat.div_le_self n 2)) hM
  have hU1 : 1 ≤ U := Nat.le_add_left 1 _; have hU2 : 2 ≤ U := Nat.le_add_left 2 _
  have hPU : P ≤ U := Nat.le_trans (Nat.le_add_right P M) (Nat.le_add_right _ 2)
  have hMU : M ≤ U := Nat.le_trans (Nat.le_add_left M P) (Nat.le_add_right _ 2)
  have hpow : ∀ a b, a ≤ b → U ^ a ≤ U ^ b := fun a b h => Nat.pow_le_pow_right hU1 h
  have hwP : 8 * (M * P + P + 2) + 20 ≤ w := by
    have := (Nat.mul_le_mul hMU hPU).trans_eq (by ring : U * U = U ^ 2); have := this.trans (hpow 2 4 (by decide))
    have := hPU.trans (Nat.le_self_pow (by decide : 4 ≠ 0) U); have := Nat.pow_pos hU1 (n := 4); omega
  obtain ⟨K1, hK1, hThX⟩ := pkt_pigeonhole_to_x (cnf := spernerAntichainCNF n M) (avail := avail) (d := d) (w := w)
      spernerVarP spernerVarX hM1 Nat.one_le_two_pow
    (fun i => by simp only [spernerAntichainCNF, List.mem_append, List.mem_map, List.mem_finRange]
                 exact Or.inl <| Or.inl <| Or.inl ⟨i, trivial, rfl⟩)
    (fun q hq a => by simp only [spernerAntichainCNF, List.mem_append, List.mem_flatMap, List.mem_map,
                        List.mem_finRange, true_and]; exact Or.inl <| Or.inl <| Or.inr ⟨q, hq, a, rfl⟩)
    (fun i a => by simp only [spernerAntichainCNF, List.mem_append, List.mem_flatMap, List.mem_map,
                     List.mem_finRange, true_and]; exact Or.inl <| Or.inr ⟨i, a, rfl⟩) (by omega) hwP
  have hK1' : K1 ≤ 2 ^ 18 * U ^ 14 := hK1.trans (Nat.mul_le_mul_left _ (Nat.le_of_eq (by dsimp only [U]; ring)))
  let xs := (List.finRange P).map fun m => PKTFormula.var (spernerVarX (n := n) (M := M) m)
  by_cases hMgt : P < M
  · have hXsD : PKTFormula.depth.maxDepth xs ≤ 0 := maxDepth_map_le 0 _ _ fun _ _ => Nat.le_refl 0
    have hXsS : PKTFormula.size.sumSize xs ≤ P := by
      simpa [xs] using sumSize_vars_le xs fun f hf => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; rfl
    have hRef := pkt_th_refute_gt_length (cnf := spernerAntichainCNF n M) (avail := avail) (d := d) (w := w) (k := M) xs
        (by simp [xs]; exact hMgt) (by omega) (by omega)
    refine ⟨_, ?_, pkt_cut' (.th M xs) hThX hRef (Γ := []) (Δ := [])⟩
    have hRefB := refuteAtMostOneStepCost_le_poly (B := P) (M := P) (s := 6) (U := U) (by dsimp only [U]; omega)
      (by omega) hU2
    have := (Nat.mul_le_mul hPU (by have := Nat.pow_pos hU1 (n := 4); exact (by omega :
        refuteAtMostOneStepCost P P 6 ≤ 286 * U ^ 4))).trans_eq (by ring : U * (286 * U ^ 4) = 286 * U ^ 5)
    have := (Nat.mul_le_mul (Nat.mul_le_mul_left 14 (show P + 1 ≤ U by dsimp only [U, P]; omega))
      (show M + 1 ≤ U by dsimp only [U, P]; omega)).trans_eq (by ring : 14 * U * U = 14 * U ^ 2)
    have := hpow 5 15 (by decide); have := hpow 14 15 (by decide); have := hpow 2 15 (by decide)
    have := hMU.trans (Nat.le_self_pow (by decide : 15 ≠ 0) U); have := Nat.pow_pos hU1 (n := 15)
    simp only [xs, List.length_map, List.length_finRange]; clear hThX hRef hXsD hXsS hRefB hwP
    change _ ≤ 2 ^ 24 * U ^ 15; omega
  · have hMle : M ≤ P := Nat.le_of_not_lt hMgt
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero fun hn0 => by subst hn0; simp [P] at hM hMle; try omega
    have hUpEnd := sperner_up_loop hn1 hM1 hMle hd hw (sperner_base_step hn1 hd hw hThX) (n / 2) (Nat.le_refl _)
    let kUp := (K1 + 10240 * U ^ 4 + 300 * U ^ 4 + 10) + n / 2 * (2 ^ 19 * U ^ 14 + 4)
    have hDn0 : PKTDerives (spernerAntichainCNF n M) avail d w ⟨[], [.th M (spDnInv n M n)]⟩ kUp := by
      simpa only [spDnInv, spUpInv, kUp, P, U] using hUpEnd
    have hDnEnd := sperner_dn_loop hn1 hM1 hMle hd hw hDn0 (n - (n / 2 + 1)) (Nat.le_refl _)
    have hm0_lt : n / 2 < n := Nat.div_lt_self hn1 (by decide)
    rw [show n - (n - (n / 2 + 1)) = n / 2 + 1 by omega] at hDnEnd
    have hMidDS := spDnInv_ds (n := n) (M := M) hd (n / 2 + 1)
    have hMidLen := spDnInv_len_le (n := n) (M := M) (r := n / 2 + 1) (Nat.le_refl _) hm0_lt
    have hMidSum := (sumSize_le_of_forall (P + 1) _ hMidDS.2).trans (Nat.mul_le_mul_right _ hMidLen)
    have hP1U : P + 1 ≤ U := (by dsimp only [U]; omega); have hP2w : (P + 1) * (P + 1) ≤ U ^ 4 :=
      ((Nat.mul_le_mul hP1U hP1U).trans_eq (by ring : U * U = U ^ 2)).trans (hpow 2 4 (by decide))
    have hCutW : (⟨[], []⟩ : PKTSequent (spernerNumVars n M)).size +
        (PKTFormula.th M (spDnInv n M (n / 2 + 1))).size ≤ w := by
      have : 2 ^ n * (P + 1) ≤ (P + 1) * (P + 1) := Nat.mul_le_mul_right _ (Nat.le_succ P)
      have := Nat.pow_pos hU1 (n := 4); pkt_size
    refine ⟨_, ?_, pkt_cut' (.th M (spDnInv n M (n / 2 + 1))) hDnEnd (sperner_mid_refute hn1 hM hMle hd hw)
      (Γ := []) (Δ := []) (hφd := by have := hMidDS.1; dsimp only [PKTFormula.depth]; omega) (hw := hCutW)⟩
    have hnP : n ≤ P := Nat.lt_two_pow_self.le; have h1 : n / 2 + (n - (n / 2 + 1)) ≤ U := (by dsimp only [U, P]; omega)
    exact sperner_main_steps_le (U := U) hK1' h1 hU1
/-- **Depth-`3` `TC⁰`-Frege Polynomial Upper Bound for Sperner's Theorem (`tc0Frege_proves_sperner_poly`):** -/
theorem tc0Frege_proves_sperner_poly {n M : Nat} (hM : Nat.choose n (n / 2) < M) :
    ∃ π : PKTRefutation (spernerAntichainCNF n M) 3, π.symbolSize ≤ 2 ^ 32 * (2 ^ n + M + 2) ^ 19 := by
  let U := 2 ^ n + M + 2; let w := 64 * U ^ 4 + 128
  obtain ⟨K, hK, hRef⟩ := sperner_pkt_refutation (n := n) (M := M) (avail := []) (d := 3) (w := w) hM
    (Nat.le_refl 3) (Nat.le_refl w)
  have hU1 : 1 ≤ U := Nat.le_add_left 1 _; have hU2 : 2 ≤ U := Nat.le_add_left 2 _
  have hw_pos : 1 ≤ w := (by dsimp only [w]; omega); obtain ⟨π, _, hSym⟩ := hRef.toRefutation hw_pos
  have hw72 : w ≤ 72 * U ^ 4 := by have := Nat.pow_le_pow_left hU2 4; dsimp only [w]; omega
  exact ⟨π, Nat.le_trans hSym (pkt_tc0_mul_bound hK hw72 hU1 (by decide) rfl)⟩
/-- **Unrestricted `Frege` Polynomial Upper Bound for Sperner's Theorem (`frege_proves_sperner_poly`):** -/
theorem frege_proves_sperner_poly {n M : Nat} (hM : Nat.choose n (n / 2) < M) :
    ∃ π : FregeRefutation (spernerAntichainCNF n M),
      π.symbolSize ≤ 2 ^ 51 * 8192 ^ 3 * (2 ^ 32 * (2 ^ n + M + 2) ^ 19 + 2) ^ 42 := by
  obtain ⟨π0, hπ0⟩ := tc0Frege_proves_sperner_poly hM; obtain ⟨π, hπ⟩ := tc0_frege_to_frege π0
  exact ⟨π, Nat.le_trans hπ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 42))⟩
end PNP.BBPBondyAndKruskalKatonaFregeUB
