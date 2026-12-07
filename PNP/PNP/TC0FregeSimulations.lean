/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TC0FregeParitySim

/-!
# `TC⁰`-Frege Polynomial Simulations (`AC⁰[2]`-Frege, `Res(⊕)`, `CP`, `Frege`) & Strict Hierarchy

Building on `PNP.TC0FregeCore`, this module establishes the bidirectional polynomial simulation and
unconditional exponential separation hierarchy surrounding Constant-Depth Threshold-Gate Frege
(`TC⁰`-Frege / `PKT`, Maciel–Pitassi 1998; Cook–Nguyen 2010):

## Main Results

1. **Unconditional Exponential Separation `AC⁰`-Frege `⊊_p` `TC⁰`-Frege & `TreeRes ⊊_p TC⁰`-Frege:**
   - Zero-overhead syntactic embedding `tc0_frege_p_simulates_ac0_frege` (`PSimulates
     (tc0PKFregeSystem d) (ac0PKFregeSystem d)`) and depth-`1` simulation of general DAG and
     tree-like resolution (`tc0_frege_p_simulates_dagRes`, `tc0_frege_p_simulates_treeRes`).
   - Combining `tc0_frege_proves_php_poly_size` (`≤ 1000000 * (n + 2) ^ 11` at depth `1`) with
     Håstad/Ajtai's `2 ^ natRoot (5 ^ (d₀ + 2)) n` `AC⁰`-Frege lower bound yields
     `tc0_frege_exponentially_separates_from_ac0_frege`, `ac0_frege_cannot_p_simulate_tc0_frege`,
     and `tc0_frege_strictly_stronger_than_ac0_frege`.

2. **Constant-Depth `TC⁰`-Frege `p`-Simulates `AC⁰[2]`-Frege, `Res(⊕)`, and Cutting Planes (`CP`):**
   - Expressing unbounded `MOD_2` parity gates via `parityPKT` (`⋁_{j odd} Ex_j`), proves the
     unconditional constant-depth `p`-simulation `tc0_frege_p_simulates_ac02_frege :
     ∀ d, PSimulates (tc0PKFregeSystem (3 * d + 8)) (ac02FregeSystem d)`, together with
     `tc0_frege_p_simulates_resXor`, `tc0_frege_p_simulates_boundedWidthResXor`, and the
     unconditional strict separation `tc0_frege_strictly_stronger_than_dagRes` on `gridTseitinCNF`.
   - Encoding integer linear inequalities `∑ c_i x_i ≥ rhs` at **depth `1`** as shifted unary
     threshold gates `lineqToPKT`, simulates all Cutting Planes rules (bounds, clauses, addition,
     scaling, and Gomory–Chvátal division via replicated subadditive threshold contraction), proving
     `tc0_frege_p_simulates_cp` (`PSimulates (tc0PKFregeSystem d) unaryCuttingPlanesSystem` for all
     `d ≥ 1`).

3. **Unrestricted Frege `p`-Simulates `TC⁰`-Frege (`TC⁰`-Frege `≤_p` `Frege`) & Unified Chain:**
   - Compiling `Th_k(φ₁, …, φ_m)` into Buss's `NC¹` balanced ripple-carry counting trees
     (`BussFregePHP.countBits` + decision-tree threshold comparators `geF`), proves
     `frege_p_simulates_tc0_frege : ∀ d, PSimulates pkFregeSystem (tc0PKFregeSystem d)` completely
     without `Classical.choice` (`[propext, Quot.sound]`).
   - Assembles the unified Constant-Depth-to-Frege Proof Complexity Chain
     `tc0_frege_hierarchy_chain`:
     `TreeRes ⊊_p DAGRes ⊊_p {Res(⊕)_w, AC⁰[2]-Frege, CP*} ≤_p TC⁰-Frege ≤_p Frege` and
     `AC⁰-Frege ⊊_p TC⁰-Frege ≤_p Frege`.

## Related Mechanizations

Complements `cslib-frontier` (`Logics/Propositional/Frege.lean`,
`Logics/Propositional/ParitySystem/Tseitin.lean`), `open-goat/pequalnp-proofs`
(`Defs/ProofComplexityLin.lean`), and `bernborgess/lean-cutting-planes` (standalone Cutting Planes
rules, without `TC⁰`-Frege `PKT` or polynomial cross-system simulations).
-/

namespace PNP.TC0Frege

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BussFregePHP

/-! ## Section 1: `p`-Simulation Preorder, `AC⁰`-Frege Embedding, & Exponential Separations -/

private theorem npow_add_s {N c₁ c₂ a b k : Nat} (hN : 1 ≤ N) (ha : a ≤ k) (hb : b ≤ k)
    {x y : Nat} (hx : x ≤ c₁ * N ^ a) (hy : y ≤ c₂ * N ^ b) :
    x + y ≤ (c₁ + c₂) * N ^ k := by
  rw [Nat.add_mul]
  exact Nat.add_le_add
    (Nat.le_trans hx (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right hN ha)))
    (Nat.le_trans hy (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_right hN hb)))

private theorem npow_mul_s {N c₁ c₂ a b : Nat} {x y : Nat}
    (hx : x ≤ c₁ * N ^ a) (hy : y ≤ c₂ * N ^ b) :
    x * y ≤ (c₁ * c₂) * N ^ (a + b) := by
  have hm := Nat.mul_le_mul hx hy
  have heq : (c₁ * N ^ a) * (c₂ * N ^ b) = (c₁ * c₂) * (N ^ a * N ^ b) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm]
  rw [heq, ← Nat.pow_add] at hm
  exact hm

local macro "pkt_depth" : tactic =>
  `(tactic| ((try simp only [PKTSequent.depth, PKTFormula.depth, PKTFormula.depth.maxDepth,
      PKTFormula.maxDepth_append, depth_exFormula, depth_majFormula] at *); omega))

local macro "pkt_size" : tactic =>
  `(tactic| ((try simp only [PKTSequent.size, PKTFormula.size, PKTFormula.size.sumSize,
      PKTFormula.sumSize_append, size_exFormula, size_majFormula] at *); omega))

/-- **Depth-`d` `TC⁰`-Frege (`d ≥ 1`) `p`-simulates general DAG Resolution.** -/
theorem tc0_frege_p_simulates_dagRes {d : Nat} (hd : 1 ≤ d) :
    PSimulates (tc0PKFregeSystem d) dagResSystem := by
  refine ⟨132, 3, fun {n cnf} π => ?_⟩
  obtain ⟨π', hπ'⟩ := dagRes_to_tc0_frege hd π (cnfSize cnf)
    (fun c hc => by have := length_lt_cnfSize hc; omega)
  refine ⟨π', Nat.le_trans hπ' ?_⟩
  let Z := π.size + cnfSize cnf + n + 2
  have hZ : 1 ≤ Z := by dsimp only [Z]; omega
  have hc : ∀ k, k ≤ k * Z ^ 0 := fun k => by simp
  have hS : π.size ≤ 1 * Z ^ 1 := by rw [Nat.pow_one, Nat.one_mul]; dsimp only [Z]; omega
  have hL : cnfSize cnf ≤ 1 * Z ^ 1 := by rw [Nat.pow_one, Nat.one_mul]; dsimp only [Z]; omega
  have hn : n ≤ 1 * Z ^ 1 := by rw [Nat.pow_one, Nat.one_mul]; dsimp only [Z]; omega
  have hA := npow_add_s hZ (k := 2) (by decide) (by decide)
    (npow_mul_s hS (npow_add_s hZ (k := 1) (by decide) (by decide)
      (npow_mul_s (hc 4) hL) (hc 6))) (hc 2)
  have hB := npow_add_s hZ (k := 1) (by decide) (by decide)
    (npow_add_s hZ (k := 1) (by decide) (by decide)
      (npow_mul_s (hc 2) hL) (npow_mul_s (hc 2) hn)) (hc 6)
  have htot := npow_add_s hZ (k := 3) (by decide) (by decide) (npow_mul_s hA hB) (hc 1)
  exact Nat.le_trans htot (Nat.mul_le_mul_right (Z ^ 3) (by decide))

/-- **Depth-`d` `TC⁰`-Frege (`d ≥ 1`) `p`-simulates Tree-Like Resolution.** -/
theorem tc0_frege_p_simulates_treeRes {d : Nat} (hd : 1 ≤ d) :
    PSimulates (tc0PKFregeSystem d) treeResSystem := by
  have htree_dag : PSimulates dagResSystem treeResSystem := by
    refine ⟨1, 1, fun {n cnf} t => ?_⟩
    obtain ⟨π, hsz, _⟩ := treeRes_embeds_in_dagRes t
    refine ⟨π, ?_⟩
    show π.size ≤ 1 * (t.tree.size + cnfSize cnf + n + 2) ^ 1
    rw [Nat.pow_one, Nat.one_mul]; omega
  exact PSimulates.trans (tc0_frege_p_simulates_dagRes hd) htree_dag

/-- **Any proof system `p`-simulating depth-`d` `TC⁰`-Frege (`d ≥ 1`) refutes `phpCNF n` in
polynomial size.** -/
theorem php_poly_of_p_simulates_tc0_frege {S : CNFProofSystem} {d : Nat} (hd : 1 ≤ d)
    (h : PSimulates S (tc0PKFregeSystem d)) :
    ∃ C K : Nat, ∀ n : Nat, ∃ π : S.Proof (phpCNF n), S.size π ≤ C * (n + 2) ^ K := by
  obtain ⟨c, k, hsim⟩ := h
  refine ⟨c * 1000007 ^ k, 11 * k, fun n => ?_⟩
  obtain ⟨π, hπ⟩ := tc0_frege_proves_php_poly_size n hd
  obtain ⟨π', hπ'⟩ := hsim (cnf := phpCNF n) π
  refine ⟨π', Nat.le_trans hπ' ?_⟩
  let N := n + 2
  have hN : 1 ≤ N := by dsimp only [N]; omega
  have hcsz : cnfSize (phpCNF n) ≤ 4 * N ^ 3 := cnfSize_phpCNF_le n
  have hvars : (n + 1) * n ≤ 1 * N ^ 2 := by
    rw [Nat.one_mul, Nat.pow_two]; dsimp only [N]; exact Nat.mul_le_mul (by omega) (by omega)
  have h2 : 2 ≤ 2 * N ^ 0 := by simp
  have hbase : π.symbolSize + cnfSize (phpCNF n) + (n + 1) * n + 2 ≤ 1000007 * N ^ 11 :=
    npow_add_s hN (k := 11) (by decide) (by decide)
      (npow_add_s hN (k := 11) (by decide) (by decide)
        (npow_add_s hN (k := 11) (by decide) (by decide) hπ hcsz) hvars) h2
  have hpow := Nat.pow_le_pow_left hbase k
  have hm := Nat.mul_le_mul_left c hpow
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc] at hm
  exact hm

/-- **Generic non-simulation criterion against `TC⁰`-Frege:** any system with a superpolynomial
lower bound on `phpCNF n` cannot `p`-simulate `tc0PKFregeSystem d` for `d ≥ 1`. -/
theorem cannot_p_simulate_tc0_frege_of_php_lower_bound (S : CNFProofSystem) {d : Nat}
    (hd : 1 ≤ d)
    (hLB : ∀ K C : Nat, ∃ n : Nat, ∀ π : S.Proof (phpCNF n), C * (n + 2) ^ K < S.size π) :
    ¬ PSimulates S (tc0PKFregeSystem d) := by
  intro h
  obtain ⟨C, K, hpoly⟩ := php_poly_of_p_simulates_tc0_frege hd h
  obtain ⟨n, hn⟩ := hLB K C
  obtain ⟨π, hπ⟩ := hpoly n
  exact absurd hπ (Nat.not_le_of_lt (hn π))

/-- **Tree-Like Resolution cannot `p`-simulate depth-`d` `TC⁰`-Frege (`d ≥ 1`, `[propext, Quot.sound]`).** -/
theorem treeRes_cannot_p_simulate_tc0_frege {d : Nat} (hd : 1 ≤ d) :
    ¬ PSimulates treeResSystem (tc0PKFregeSystem d) := by
  refine cannot_p_simulate_tc0_frege_of_php_lower_bound treeResSystem hd (fun K C => ?_)
  obtain ⟨n, _, hn⟩ := exp_dominates_poly K C
  exact ⟨n, fun π => Nat.lt_of_lt_of_le hn
    (php_tree_resolution_exp_lower_bound n π.tree π.valid π.root_nil).2.2⟩

/-- **Strict `p`-Separation `TreeRes ⊊_p TC⁰`-Frege (`[propext, Quot.sound]`):**
Depth-`d` `TC⁰`-Frege (`d ≥ 1`) `p`-simulates `treeResSystem`, while `treeResSystem` cannot
`p`-simulate `tc0PKFregeSystem d`. -/
theorem tc0_frege_strictly_stronger_than_treeRes {d : Nat} (hd : 1 ≤ d) :
    PSimulates (tc0PKFregeSystem d) treeResSystem ∧
    ¬ PSimulates treeResSystem (tc0PKFregeSystem d) :=
  ⟨tc0_frege_p_simulates_treeRes hd, treeRes_cannot_p_simulate_tc0_frege hd⟩

/-- **Unconditional Exponential Separation of `TC⁰`-Frege from Tree-Like Resolution on `PHP_n`.** -/
theorem tc0_frege_exponentially_separates_from_treeRes (n : Nat) {d : Nat} (hd : 1 ≤ d) :
    (∃ π : PKTRefutation (phpCNF n) d, π.symbolSize ≤ 1000000 * (n + 2) ^ 11) ∧
    (∀ t : TreeResProof (phpCNF n), 2 ^ n ≤ t.tree.size) :=
  ⟨tc0_frege_proves_php_poly_size n hd,
    fun t => (php_tree_resolution_exp_lower_bound n t.tree t.valid t.root_nil).2.2⟩

/-- **Theorem 1A (`tc0_frege_exponentially_separates_from_ac0_frege`):**
For every `AC⁰`-Frege depth `d₀`, every `TC⁰`-Frege depth `d₁ ≥ 1`, and every `n ≥ 4 ^ 5 ^ (d₀ + 2)`,
`phpCNF n` admits a depth-`d₁` `TC⁰`-Frege refutation of polynomial symbol size
`≤ 1000000 * (n + 2) ^ 11`, whereas every depth-`d₀` `AC⁰`-Frege refutation requires exponential
symbol size `≥ 2 ^ natRoot (5 ^ (d₀ + 2)) n`. -/
theorem tc0_frege_exponentially_separates_from_ac0_frege (d₀ d₁ n : Nat)
    (hd₁ : 1 ≤ d₁) (hn : 4 ^ 5 ^ (d₀ + 2) ≤ n) :
    (∃ π : PKTRefutation (phpCNF n) d₁, π.symbolSize ≤ 1000000 * (n + 2) ^ 11) ∧
    (∀ π : AC0FregeRefutation (phpCNF n) d₀,
      2 ^ PNP.AC0FregePHPLowerBound.natRoot (5 ^ (d₀ + 2)) n ≤ π.symbolSize) :=
  ⟨tc0_frege_proves_php_poly_size n hd₁,
    fun π => (PNP.AC0FregePHPLowerBound.ac0_frege_php_exponential_lower_bound d₀ n hn π).2⟩

/-- **Theorem 1B (`ac0_frege_cannot_p_simulate_tc0_frege`):**
For every `d₀ : Nat` and every `d₁ ≥ 1`, depth-`d₀` `AC⁰`-Frege cannot `p`-simulate depth-`d₁`
`TC⁰`-Frege (even at depth `d₁ = 1`). -/
theorem ac0_frege_cannot_p_simulate_tc0_frege (d₀ d₁ : Nat) (hd₁ : 1 ≤ d₁) :
    ¬ PSimulates (ac0PKFregeSystem d₀) (tc0PKFregeSystem d₁) :=
  cannot_p_simulate_tc0_frege_of_php_lower_bound (ac0PKFregeSystem d₀) hd₁ (fun K C => by
    obtain ⟨n, _, hn⟩ := PNP.AC0FregePHPLowerBound.ac0_frege_php_superpoly_lower_bound d₀ K C
    exact ⟨n, hn⟩)

/-- **Theorem 1C (`tc0_frege_strictly_stronger_than_ac0_frege` — `AC⁰`-Frege `⊊_p` `TC⁰`-Frege):**
For every `d ≥ 1`, depth-`d` `TC⁰`-Frege `p`-simulates depth-`d` `AC⁰`-Frege (and in fact every
`d₀ ≤ d`), while no bounded-depth `AC⁰`-Frege system can `p`-simulate depth-`d` `TC⁰`-Frege. -/
theorem tc0_frege_strictly_stronger_than_ac0_frege (d : Nat) (hd : 1 ≤ d) :
    PSimulates (tc0PKFregeSystem d) (ac0PKFregeSystem d) ∧
    (∀ d₀ : Nat, ¬ PSimulates (ac0PKFregeSystem d₀) (tc0PKFregeSystem d)) :=
  ⟨tc0_frege_p_simulates_ac0_frege d, fun d₀ => ac0_frege_cannot_p_simulate_tc0_frege d₀ d hd⟩

/-! ## Section 2: `Res(⊕)_w`, Unconditional `DAGRes ⊊_p TC⁰`-Frege, & Cutting Planes (`CP`) -/

/-! ### Part 2A: Bounded-Width `Res(⊕)_w` & Strict `p`-Separation `DAGRes ⊊_p TC⁰`-Frege -/

/-- Width-`w` parity-extended resolution refutation (`Res(⊕)_w`): a `ParityExtendedResProof cnf`
on a CNF whose maximum clause length `maxCNFClauseLen cnf` is at most `w`. -/
structure BoundedWidthResXorProof (w : Nat) {n : Nat} (cnf : CNF n) where
  proof : ParityExtendedResProof cnf
  clause_len_le : maxCNFClauseLen cnf ≤ w

/-- Width-`w` parity-extended resolution `Res(⊕)_w` packaged as a `CNFProofSystem`. -/
def boundedWidthResXorSystem (w : Nat) : CNFProofSystem where
  Proof := fun cnf => BoundedWidthResXorProof w cnf
  size := fun π => π.proof.size
  sound := fun π => (parityExtended_sound π.proof).1

/-- **Theorem 2b (`tc0_frege_p_simulates_boundedWidthResXor`):**
For every clause-width bound `w` and depth `d ≥ 26`, depth-`d` `TC⁰`-Frege polynomially
`p`-simulates `boundedWidthResXorSystem w`. -/
theorem tc0_frege_p_simulates_boundedWidthResXor (w : Nat) {d : Nat} (hd : 26 ≤ d) :
    PSimulates (tc0PKFregeSystem d) (boundedWidthResXorSystem w) := by
  let Cw := 2 ^ w * (8 * w ^ 2 + 46 * w + 20) + w + 28
  let Bw := (Cw + 6) * (32 * w + 344) + 3
  refine ⟨2 ^ 38 * 6 ^ 7 * Bw ^ 15, 45, fun {n cnf} π => ?_⟩
  obtain ⟨π', hπ'⟩ := tc0_frege_p_simulates_resXor hd π.proof
  refine ⟨π', Nat.le_trans hπ' ?_⟩
  let Z := (boundedWidthResXorSystem w).size π + cnfSize cnf + n + 2
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
  have hw0 : maxCNFClauseLen cnf ≤ w := π.clause_len_le
  have hpow2 : 2 ^ maxCNFClauseLen cnf ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw0
  have hquad : 8 * (maxCNFClauseLen cnf) ^ 2 + 46 * maxCNFClauseLen cnf + 20 ≤
      8 * w ^ 2 + 46 * w + 20 := by
    have hsq : (maxCNFClauseLen cnf) ^ 2 ≤ w ^ 2 := Nat.pow_le_pow_left hw0 2
    omega
  have hper_le : 2 ^ maxCNFClauseLen cnf *
        (8 * (maxCNFClauseLen cnf) ^ 2 + 46 * maxCNFClauseLen cnf + 20) +
        20 * n + maxCNFClauseLen cnf + 8 ≤ Cw * Z ^ 1 := by
    rw [Nat.pow_one]
    have hm := Nat.mul_le_mul hpow2 hquad
    have hAZ : (2 ^ w * (8 * w ^ 2 + 46 * w + 20) + w + 8) * 1 ≤
        (2 ^ w * (8 * w ^ 2 + 46 * w + 20) + w + 8) * Z := Nat.mul_le_mul_left _ hZ1
    rw [Nat.mul_one] at hAZ
    have hnZ : 20 * n ≤ 20 * Z := Nat.mul_le_mul_left 20 (by dsimp only [Z]; omega)
    have hCw : (2 ^ w * (8 * w ^ 2 + 46 * w + 20) + w + 8) * Z + 20 * Z = Cw * Z :=
      (Nat.add_mul _ 20 Z).symm
    omega
  have hsz_Z : π.proof.size ≤ 1 * Z ^ 1 := by
    rw [Nat.pow_one, Nat.one_mul]; dsimp only [Z, boundedWidthResXorSystem]; omega
  have hstep_Z : π.proof.size * (2 ^ maxCNFClauseLen cnf *
        (8 * (maxCNFClauseLen cnf) ^ 2 + 46 * maxCNFClauseLen cnf + 20) +
        20 * n + maxCNFClauseLen cnf + 8) + 6 ≤ (Cw + 6) * Z ^ 2 := by
    have hm := npow_mul_s hsz_Z hper_le
    rw [Nat.one_mul] at hm
    have hc6 : 6 ≤ 6 * Z ^ 0 := by simp
    exact npow_add_s hZ1 (Nat.le_refl 2) (by decide : 0 ≤ 2) hm hc6
  have hW_Z : 32 * max (maxCNFClauseLen cnf) (2 * n) + 280 ≤ (32 * w + 344) * Z ^ 1 := by
    rw [Nat.pow_one]
    have hmax : max (maxCNFClauseLen cnf) (2 * n) ≤ w + 2 * n :=
      Nat.max_le.mpr ⟨by omega, by omega⟩
    have hwZ : (32 * w + 280) * 1 ≤ (32 * w + 280) * Z := Nat.mul_le_mul_left _ hZ1
    have hnZ : 64 * n ≤ 64 * Z := Nat.mul_le_mul_left 64 (by dsimp only [Z]; omega)
    rw [Nat.mul_one] at hwZ
    have hsum : (32 * w + 280) * Z + 64 * Z = (32 * w + 344) * Z := (Nat.add_mul _ 64 Z).symm
    omega
  have hinner : (π.proof.size * (2 ^ maxCNFClauseLen cnf *
        (8 * (maxCNFClauseLen cnf) ^ 2 + 46 * maxCNFClauseLen cnf + 20) +
        20 * n + maxCNFClauseLen cnf + 8) + 6) *
        (32 * max (maxCNFClauseLen cnf) (2 * n) + 280) + 3 ≤ Bw * Z ^ 3 := by
    have hm := npow_mul_s hstep_Z hW_Z
    have hc3 : 3 ≤ 3 * Z ^ 0 := by simp
    exact npow_add_s hZ1 (Nat.le_refl 3) (by decide : 0 ≤ 3) hm hc3
  have hp15 : ((π.proof.size * (2 ^ maxCNFClauseLen cnf *
        (8 * (maxCNFClauseLen cnf) ^ 2 + 46 * maxCNFClauseLen cnf + 20) +
        20 * n + maxCNFClauseLen cnf + 8) + 6) *
        (32 * max (maxCNFClauseLen cnf) (2 * n) + 280) + 3) ^ 15 ≤ Bw ^ 15 * Z ^ 45 := by
    have hp := Nat.pow_le_pow_left hinner 15
    rwa [Nat.mul_pow, ← Nat.pow_mul] at hp
  have hmul := Nat.mul_le_mul_left (2 ^ 38 * 6 ^ 7) hp15
  rwa [← Nat.mul_assoc] at hmul

private theorem parityClausesAux_bounds {n : Nat} :
    ∀ (vs : List (Fin n)) (target : Bool),
      (parityClausesAux vs target).length ≤ 2 ^ vs.length ∧
      ∀ c ∈ parityClausesAux vs target, c.length ≤ vs.length
  | [], target => by
      cases target <;> simp [parityClausesAux]
  | v :: vs, target => by
      obtain ⟨hl1, hc1⟩ := parityClausesAux_bounds vs (!target)
      obtain ⟨hl2, hc2⟩ := parityClausesAux_bounds vs target
      simp only [parityClausesAux, List.length_append, List.length_map, List.length_cons]
      refine ⟨by rw [Nat.pow_succ]; omega, fun c hc => ?_⟩
      rcases List.mem_append.mp hc with h | h
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp h
        have := hc1 c₀ hc₀; simp only [List.length_cons]; omega
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp h
        have := hc2 c₀ hc₀; simp only [List.length_cons]; omega

private theorem grid4Graph_numE_le_s (m : Nat) (hm : 2 ≤ m) :
    (grid4Graph m hm).numE ≤ 4 * m ^ 4 := by
  dsimp only [grid4Graph, grid4NumE]
  have h := Nat.mul_le_mul_left (4 * (m * (m * m))) (Nat.sub_le m 1)
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc] at h ⊢
  exact h

/-- Explicit polynomial CNF size bound `cnfSize (gridTseitinCNF m hm) ≤ 2304 * m ^ 4`. -/
theorem cnfSize_gridTseitinCNF_le (m : Nat) (hm : 2 ≤ m) :
    cnfSize (gridTseitinCNF m hm) ≤ 2304 * m ^ 4 := by
  have hlen : (gridTseitinCNF m hm).length ≤ m ^ 4 * 256 := by
    dsimp only [gridTseitinCNF, tseitinCNF]
    have hf := length_flatMap_le
      (fun v => parityClausesAux (incEdges (grid4Graph m hm) v) (grid4OddCharge m hm v)) 256
      (List.finRange (grid4Graph m hm).numV) (fun v _ => by
        have hb := (parityClausesAux_bounds
          (incEdges (grid4Graph m hm) v) (grid4OddCharge m hm v)).1
        have hd := grid4_maxDeg_le_8 m hm v
        exact Nat.le_trans hb (Nat.pow_le_pow_right (by decide) hd))
    rwa [List.length_finRange] at hf
  have hcs := cnfSize_le 9 (gridTseitinCNF m hm) (fun c hc => by
    dsimp only [gridTseitinCNF, tseitinCNF] at hc
    obtain ⟨v, _, hcv⟩ := List.mem_flatMap.mp hc
    have hb := (parityClausesAux_bounds _ _).2 c hcv
    have hd := grid4_maxDeg_le_8 m hm v
    omega)
  have hm9 := Nat.mul_le_mul_right 9 hlen
  exact Nat.le_trans hcs (by omega)

/-- Explicit multiplicative constant `2 ^ 38 * 6 ^ 7 * (2 ^ 37) ^ 15` bounding the polynomial
depth-`26` `TC⁰`-Frege refutation size of `gridTseitinCNF m hm`. -/
def gridTC0Const : Nat := 2 ^ 38 * 6 ^ 7 * (2 ^ 37) ^ 15

/-- **Polynomial-Size Depth-`26` `TC⁰`-Frege Refutation of 4D Grid Tseitin CNFs:**
For every `m ≥ 2` and `d ≥ 26`, `gridTseitinCNF m hm` admits a depth-`d` `PKTRefutation` of
symbol size `≤ gridTC0Const * m ^ 180`. -/
theorem gridTseitin_tc0_frege_poly_refutation (m : Nat) (hm : 2 ≤ m) {d : Nat} (hd : 26 ≤ d) :
    ∃ π : PKTRefutation (gridTseitinCNF m hm) d,
      π.symbolSize ≤ gridTC0Const * m ^ 180 := by
  obtain ⟨π6, _, hsym6⟩ := gridTseitin_ac02_poly_refutation m hm
  obtain ⟨π26, h26⟩ := ac02_to_tc0_frege π6
  refine ⟨π26.monoDepth hd, ?_⟩
  show π26.symbolSize ≤ gridTC0Const * m ^ 180
  have hm12_pos : 1 ≤ m ^ 12 := Nat.pow_pos (by omega)
  have hbase : π6.proof.symbolSize + 2 ≤ 2 ^ 37 * m ^ 12 := by
    have h1 : π6.proof.symbolSize + 2 ≤ 130000000002 * m ^ 12 := by omega
    exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (by decide : 130000000002 ≤ 2 ^ 37))
  have hp15 : (π6.proof.symbolSize + 2) ^ 15 ≤ (2 ^ 37) ^ 15 * m ^ 180 := by
    have hp := Nat.pow_le_pow_left hbase 15
    rw [Nat.mul_pow (2 ^ 37) (m ^ 12) 15, ← Nat.pow_mul m 12 15] at hp
    exact hp
  have hmul := Nat.mul_le_mul_left (2 ^ 38 * 6 ^ 7) hp15
  rw [← Nat.mul_assoc] at hmul
  exact Nat.le_trans h26 hmul

/-- **General `DAGRes` cannot `p`-simulate depth-`d` `TC⁰`-Frege (`d ≥ 26`):**
proved unconditionally via `gridTseitinCNF` (`2 ^ (m ^ 2 / 4096)` `DAGRes` lower bound vs
polynomial depth-`26` `TC⁰`-Frege upper bound). -/
theorem dagRes_cannot_p_simulate_tc0_frege {d : Nat} (hd : 26 ≤ d) :
    ¬ PSimulates dagResSystem (tc0PKFregeSystem d) := by
  rintro ⟨c, k, hsim⟩
  let C₀ := c * (gridTC0Const + 2310) ^ k * 64 ^ (180 * k)
  obtain ⟨n, hn2, hbeat⟩ := exp_dominates_poly (180 * k) C₀
  let N := n + 2
  let m := 64 * N
  have hm2 : 2 ≤ m := by dsimp only [m, N]; omega
  obtain ⟨π_tc0, htc0⟩ := gridTseitin_tc0_frege_poly_refutation m hm2 hd
  obtain ⟨π_dag, hdag⟩ := hsim (cnf := gridTseitinCNF m hm2) π_tc0
  have hlb := gridTseitin_dag_resolution_lower_bound m hm2 π_dag
  have hm_pos : 1 ≤ m := by omega
  have hcsz := cnfSize_gridTseitinCNF_le m hm2
  have hnumE := grid4Graph_numE_le_s m hm2
  have hZ : π_tc0.symbolSize + cnfSize (gridTseitinCNF m hm2) + (grid4Graph m hm2).numE + 2 ≤
      (gridTC0Const + 2310) * m ^ 180 := by
    have h2 : 2 ≤ 2 * m ^ 0 := by simp
    have hsum := npow_add_s hm_pos (k := 180) (Nat.le_refl 180) (by decide : 0 ≤ 180)
      (npow_add_s hm_pos (k := 180) (Nat.le_refl 180) (by decide : 4 ≤ 180)
        (npow_add_s hm_pos (k := 180) (Nat.le_refl 180) (by decide : 4 ≤ 180) htc0 hcsz)
        hnumE) h2
    have hc_le : gridTC0Const + 2304 + 4 + 2 ≤ gridTC0Const + 2310 := by omega
    exact Nat.le_trans (by dsimp only [tc0PKFregeSystem] at *; omega)
      (Nat.le_trans hsum (Nat.mul_le_mul_right _ hc_le))
  have hpow := Nat.pow_le_pow_left hZ k
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
  have hdag_m : π_dag.size ≤ c * (gridTC0Const + 2310) ^ k * m ^ (180 * k) := by
    have hm1 := Nat.mul_le_mul_left c hpow
    rw [← Nat.mul_assoc] at hm1
    exact Nat.le_trans hdag hm1
  have hm_pow : m ^ (180 * k) = 64 ^ (180 * k) * N ^ (180 * k) := Nat.mul_pow 64 N (180 * k)
  have hdag_N : π_dag.size ≤ C₀ * N ^ (180 * k) := by
    rw [hm_pow, ← Nat.mul_assoc] at hdag_m; exact hdag_m
  have hdiv : m ^ 2 / 4096 = N * N := by
    have hsq : m ^ 2 = N * N * 4096 := by
      dsimp only [m]; rw [Nat.pow_two]
      calc (64 * N) * (64 * N)
          = N * N * (64 * 64) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = N * N * 4096 := rfl
    rw [hsq, Nat.mul_div_cancel _ (by decide : 0 < 4096)]
  have hn_le_NN : n ≤ N * N := by
    have h1 : N * 1 ≤ N * N := Nat.mul_le_mul_left N (by dsimp only [N]; omega)
    dsimp only [N] at h1 ⊢; omega
  have hpow2_le : 2 ^ n ≤ π_dag.size := by
    rw [hdiv] at hlb
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hn_le_NN) hlb
  exact absurd hdag_N (Nat.not_le_of_lt (Nat.lt_of_lt_of_le hbeat hpow2_le))

/-- **Unconditional Strict Separation `DAGRes ⊊_p TC⁰`-Frege:**
For every `d ≥ 26`, depth-`d` `TC⁰`-Frege `p`-simulates `dagResSystem`, whereas `dagResSystem`
cannot `p`-simulate `tc0PKFregeSystem d`. -/
theorem tc0_frege_strictly_stronger_than_dagRes {d : Nat} (hd : 26 ≤ d) :
    PSimulates (tc0PKFregeSystem d) dagResSystem ∧
    ¬ PSimulates dagResSystem (tc0PKFregeSystem d) :=
  ⟨tc0_frege_p_simulates_dagRes (by omega), dagRes_cannot_p_simulate_tc0_frege hd⟩

/-! ### Part 2B: Depth-`1` `TC⁰`-Frege `p`-Simulation of Cutting Planes (`CP`) -/

/-- Unary literal copies encoding `c · x_v` as positive or complemented variables:
`c` copies of `x_v` when `c ≥ 0`, and `-c` copies of `¬x_v` when `c < 0`. -/
def coeffLits {n : Nat} (v : Fin n) (c : Int) : List (PKTFormula n) :=
  if 0 ≤ c then List.replicate c.toNat (.var v)
  else List.replicate (-c).toNat (.neg (.var v))

/-- Non-negative threshold shift compensating complemented negative-coefficient literals:
`0` when `c ≥ 0`, and `(-c).toNat` when `c < 0`. -/
def coeffShift (c : Int) : Nat :=
  if 0 ≤ c then 0 else (-c).toNat

/-- Concatenated unary literal multiset across all variables `v : Fin n` of `l : CPLineq n`. -/
def lineqLits {n : Nat} (l : CPLineq n) : List (PKTFormula n) :=
  (List.finRange n).flatMap fun v => coeffLits v (l.coeffs v)

/-- Sum of `coeffShift (l.coeffs v)` over a list of variables `vs`. -/
def shiftSum {n : Nat} (f : Fin n → Int) : List (Fin n) → Nat
  | [] => 0
  | v :: vs => coeffShift (f v) + shiftSum f vs

/-- Total non-negative shift `∑_v max(-c_v, 0)` of an integer linear inequality `l : CPLineq n`. -/
def lineqShift {n : Nat} (l : CPLineq n) : Nat :=
  shiftSum l.coeffs (List.finRange n)

/-- Shifted non-negative threshold `max(l.rhs + lineqShift l, 0)` of `l : CPLineq n`. -/
def lineqThresh {n : Nat} (l : CPLineq n) : Nat :=
  (l.rhs + (lineqShift l : Int)).toNat

/-- **Depth-`1` `PKTFormula` Compilation of an Integer Linear Inequality `CPLineq n`:**
encodes `∑_i c_i x_i ≥ rhs` as `Th_{lineqThresh l}(lineqLits l)` at alternation depth `1`. -/
def lineqToPKT {n : Nat} (l : CPLineq n) : PKTFormula n :=
  .th (lineqThresh l) (lineqLits l)

private theorem countTrue_replicate {α : Type} (p : α → Bool) (x : α) :
    ∀ m : Nat, countTrue p (List.replicate m x) = if p x then m else 0
  | 0 => by simp
  | m + 1 => by
      simp only [List.replicate_succ, countTrue_cons, countTrue_replicate p x m]
      rcases Bool.eq_false_or_eq_true (p x) with h | h
      · simp [h]; omega
      · simp [h]

private theorem coeffLits_eval_eq {n : Nat} (a : Assignment n) (v : Fin n) (c : Int) :
    ((countTrue (PKTFormula.eval a) (coeffLits v c) : Nat) : Int) =
      (if a v then c else 0) + (coeffShift c : Int) := by
  dsimp only [coeffLits, coeffShift]
  rcases Bool.eq_false_or_eq_true (a v) with ha | ha
  · if hc : 0 ≤ c then
      simp only [hc, ↓reduceIte, countTrue_replicate, PKTFormula.eval, ha]
      omega
    else
      simp only [hc, ↓reduceIte, countTrue_replicate, PKTFormula.eval, ha, Bool.not_true,
        Bool.false_eq_true]
      omega
  · if hc : 0 ≤ c then
      simp only [hc, ↓reduceIte, countTrue_replicate, PKTFormula.eval, ha, Bool.false_eq_true]
      rfl
    else
      simp only [hc, ↓reduceIte, countTrue_replicate, PKTFormula.eval, ha, Bool.not_false,
        Bool.false_eq_true, Int.zero_add]

private theorem countTrue_flatMap_fin {n : Nat} (a : Assignment n) (f : Fin n → Int) :
    ∀ vs : List (Fin n),
      ((countTrue (PKTFormula.eval a) (vs.flatMap fun v => coeffLits v (f v)) : Nat) : Int) =
        PNP.ThresholdAndNaturalProofsFrontier.intSum vs (fun v => if a v then f v else 0) +
          (shiftSum f vs : Int)
  | [] => by simp [shiftSum, PNP.ThresholdAndNaturalProofsFrontier.intSum_nil]
  | v :: vs => by
      rw [List.flatMap_cons, countTrue_append, PNP.ThresholdAndNaturalProofsFrontier.intSum_cons]
      have hv := coeffLits_eval_eq a v (f v)
      have ih := countTrue_flatMap_fin a f vs
      dsimp only [shiftSum]
      omega

/-- Exact semantic equivalence `(lineqToPKT l).eval a = l.eval a` for all `l` and `a`. -/
theorem eval_lineqToPKT {n : Nat} (l : CPLineq n) (a : Assignment n) :
    (lineqToPKT l).eval a = l.eval a := by
  rw [lineqToPKT, PKTFormula.eval_th, CPLineq.eval, Bool.eq_iff_iff,
    decide_eq_true_eq, decide_eq_true_eq]
  have hcnt := countTrue_flatMap_fin a l.coeffs (List.finRange n)
  change ((countTrue (PKTFormula.eval a) (lineqLits l) : Nat) : Int) =
    l.lhs a + (lineqShift l : Int) at hcnt
  unfold lineqThresh
  omega

private theorem coeffLits_mem_bounds {n : Nat} (v : Fin n) (c : Int) :
    ∀ f ∈ coeffLits v c, f.depth = 0 ∧ f.size ≤ 2 := by
  intro f hf
  dsimp only [coeffLits] at hf
  split at hf
  · rw [List.mem_replicate.mp hf |>.2]; exact ⟨rfl, by simp [PKTFormula.size]⟩
  · rw [List.mem_replicate.mp hf |>.2]; exact ⟨rfl, by simp [PKTFormula.size]⟩

private theorem lineqLits_bounds {n : Nat} (l : CPLineq n) :
    PKTFormula.depth.maxDepth (lineqLits l) = 0 ∧
    PKTFormula.size.sumSize (lineqLits l) ≤ 2 * (lineqLits l).length := by
  have hall : ∀ f ∈ lineqLits l, f.depth = 0 ∧ f.size ≤ 2 := fun f hf => by
    obtain ⟨v, _, hfv⟩ := List.mem_flatMap.mp hf
    exact coeffLits_mem_bounds v (l.coeffs v) f hfv
  refine ⟨Nat.eq_zero_of_le_zero ((PKTFormula.maxDepth_le_iff _ 0).mpr fun f hf =>
      Nat.le_of_eq (hall f hf).1), ?_⟩
  rw [Nat.mul_comm]
  exact PKTFormula.sumSize_le_length_mul 2 (lineqLits l) fun f hf => (hall f hf).2

/-- Every compiled linear inequality `lineqToPKT l` has exact alternation depth `1`. -/
theorem depth_lineqToPKT {n : Nat} (l : CPLineq n) : (lineqToPKT l).depth = 1 := by
  simp only [lineqToPKT, PKTFormula.depth, (lineqLits_bounds l).1]

/-- Symbol size bound `(lineqToPKT l).size ≤ 2 * (lineqLits l).length + 1`. -/
theorem size_lineqToPKT_le {n : Nat} (l : CPLineq n) :
    (lineqToPKT l).size ≤ 2 * (lineqLits l).length + 1 := by
  simp only [lineqToPKT, PKTFormula.size]
  have := (lineqLits_bounds l).2; omega

private theorem perm_flatMap {α β : Type} {f g : α → List β} :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).Perm (g x)) → (xs.flatMap f).Perm (xs.flatMap g)
  | [], _ => List.Perm.nil
  | x :: xs, h => by
      simp only [List.flatMap_cons]
      exact (h x List.mem_cons_self).append
        (perm_flatMap xs fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem perm_flatMap_append {α β : Type} (f g : α → List β) :
    ∀ xs : List α, (xs.flatMap f ++ xs.flatMap g).Perm (xs.flatMap fun x => f x ++ g x)
  | [] => List.Perm.nil
  | x :: xs => by
      simp only [List.flatMap_cons]
      have hmid : (xs.flatMap f ++ (g x ++ xs.flatMap g)).Perm
          (g x ++ (xs.flatMap f ++ xs.flatMap g)) := by
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm
      have h1 : ((f x ++ xs.flatMap f) ++ (g x ++ xs.flatMap g)).Perm
          ((f x ++ g x) ++ (xs.flatMap f ++ xs.flatMap g)) := by
        rw [List.append_assoc (f x), List.append_assoc (f x) (g x)]
        exact List.Perm.append_left (f x) hmid
      exact h1.trans (List.Perm.append_left _ (perm_flatMap_append f g xs))

private theorem replicate_replicate_flatten {α : Type} (m : Nat) (x : α) :
    ∀ k : Nat, (List.replicate k (List.replicate m x)).flatten = List.replicate (k * m) x
  | 0 => by simp
  | k + 1 => by
      rw [List.replicate_succ, List.flatten_cons, replicate_replicate_flatten m x k,
        Nat.succ_mul, Nat.add_comm, List.replicate_add]

private theorem perm_replicate_pair {α : Type} (a b : α) :
    ∀ k : Nat, (List.replicate k [a, b]).flatten.Perm (List.replicate k a ++ List.replicate k b)
  | 0 => List.Perm.nil
  | k + 1 => by
      simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append]
      exact List.Perm.cons a
        ((List.Perm.cons b (perm_replicate_pair a b k)).trans List.perm_middle.symm)

private def cancelPairs (c₁ c₂ : Int) : Nat :=
  (coeffShift c₁ + coeffShift c₂) - coeffShift (c₁ + c₂)

private theorem coeffShift_add_cancel (c₁ c₂ : Int) :
    coeffShift (c₁ + c₂) + cancelPairs c₁ c₂ = coeffShift c₁ + coeffShift c₂ := by
  dsimp only [cancelPairs, coeffShift]
  split <;> split <;> split <;> omega

private theorem coeffLits_add_nonneg_neg {n : Nat} (v : Fin n) (c₁ c₂ : Int)
    (hc1 : 0 ≤ c₁) (hc2 : ¬ 0 ≤ c₂) :
    (coeffLits v c₁ ++ coeffLits v c₂).Perm
      (coeffLits v (c₁ + c₂) ++
        (List.replicate (cancelPairs c₁ c₂) [.var v, .neg (.var v)]).flatten) := by
  have hp_pair := perm_replicate_pair (PKTFormula.var v) (.neg (.var v)) (cancelPairs c₁ c₂)
  if h12 : 0 ≤ c₁ + c₂ then
    have hk : cancelPairs c₁ c₂ = (-c₂).toNat := by
      dsimp only [cancelPairs, coeffShift]; simp only [hc1, hc2, h12, ↓reduceIte]; omega
    have hsplit : c₁.toNat = (c₁ + c₂).toNat + (-c₂).toNat := by omega
    dsimp only [coeffLits]
    simp only [hc1, hc2, h12, ↓reduceIte]
    rw [hsplit, List.replicate_add, List.append_assoc, ← hk]
    exact List.Perm.append_left _ hp_pair.symm
  else
    have hk : cancelPairs c₁ c₂ = c₁.toNat := by
      dsimp only [cancelPairs, coeffShift]; simp only [hc1, hc2, h12, ↓reduceIte]; omega
    have hsplit : (-c₂).toNat = (-(c₁ + c₂)).toNat + c₁.toNat := by omega
    dsimp only [coeffLits]
    simp only [hc1, hc2, h12, ↓reduceIte]
    rw [hsplit, Nat.add_comm (-(c₁ + c₂)).toNat c₁.toNat, List.replicate_add, ← hk,
      ← List.append_assoc]
    exact List.perm_append_comm.trans (List.Perm.append_left _ hp_pair.symm)

private theorem coeffLits_add_perm {n : Nat} (v : Fin n) (c₁ c₂ : Int) :
    (coeffLits v c₁ ++ coeffLits v c₂).Perm
      (coeffLits v (c₁ + c₂) ++
        (List.replicate (cancelPairs c₁ c₂) [.var v, .neg (.var v)]).flatten) := by
  if hc1 : 0 ≤ c₁ then
    if hc2 : 0 ≤ c₂ then
      have h12 : 0 ≤ c₁ + c₂ := by omega
      have hk : cancelPairs c₁ c₂ = 0 := by
        dsimp only [cancelPairs, coeffShift]; simp [hc1, hc2, h12]
      have hadd : c₁.toNat + c₂.toNat = (c₁ + c₂).toNat := by omega
      dsimp only [coeffLits]
      simp only [hc1, hc2, h12, ↓reduceIte, hk, List.replicate_zero, List.flatten_nil,
        List.append_nil, ← List.replicate_add, hadd]
      exact List.Perm.refl _
    else
      exact coeffLits_add_nonneg_neg v c₁ c₂ hc1 hc2
  else
    if hc2 : 0 ≤ c₂ then
      have hcomm : c₁ + c₂ = c₂ + c₁ := Int.add_comm c₁ c₂
      have hkcomm : cancelPairs c₁ c₂ = cancelPairs c₂ c₁ := by
        dsimp only [cancelPairs]; rw [Nat.add_comm, hcomm]
      rw [hcomm, hkcomm]
      exact List.perm_append_comm.trans (coeffLits_add_nonneg_neg v c₂ c₁ hc2 hc1)
    else
      have h12 : ¬ 0 ≤ c₁ + c₂ := by omega
      have hk : cancelPairs c₁ c₂ = 0 := by
        dsimp only [cancelPairs, coeffShift]; simp only [hc1, hc2, h12, ↓reduceIte]; omega
      have hadd : (-c₁).toNat + (-c₂).toNat = (-(c₁ + c₂)).toNat := by omega
      dsimp only [coeffLits]
      simp only [hc1, hc2, h12, ↓reduceIte, hk, List.replicate_zero, List.flatten_nil,
        List.append_nil, ← List.replicate_add, hadd]
      exact List.Perm.refl _

private def addCancelBlocks {n : Nat} (l₁ l₂ : CPLineq n) : List (List (PKTFormula n)) :=
  (List.finRange n).flatMap fun v =>
    List.replicate (cancelPairs (l₁.coeffs v) (l₂.coeffs v)) [.var v, .neg (.var v)]

private theorem add_lineq_perm_and_shift {n : Nat} (l₁ l₂ : CPLineq n) :
    (lineqLits l₁ ++ lineqLits l₂).Perm
      (lineqLits (l₁.add l₂) ++ (addCancelBlocks l₁ l₂).flatten) ∧
    lineqShift (l₁.add l₂) + (addCancelBlocks l₁ l₂).length =
      lineqShift l₁ + lineqShift l₂ := by
  have hfl_eq : ∀ vs : List (Fin n),
      (vs.flatMap fun v =>
        List.replicate (cancelPairs (l₁.coeffs v) (l₂.coeffs v))
          ([PKTFormula.var v, .neg (.var v)])).flatten =
      vs.flatMap fun v =>
        (List.replicate (cancelPairs (l₁.coeffs v) (l₂.coeffs v))
          ([PKTFormula.var v, .neg (.var v)])).flatten := by
    intro vs
    induction vs with
    | nil => rfl
    | cons v vs ih => simp only [List.flatMap_cons, List.flatten_append, ih]
  refine ⟨?_, ?_⟩
  · dsimp only [lineqLits, addCancelBlocks]
    rw [hfl_eq]
    have hp_mid : ((List.finRange n).flatMap fun x =>
          coeffLits x (l₁.coeffs x) ++ coeffLits x (l₂.coeffs x)).Perm
        ((List.finRange n).flatMap fun x =>
          coeffLits x ((l₁.add l₂).coeffs x) ++
            (List.replicate (cancelPairs (l₁.coeffs x) (l₂.coeffs x))
              [.var x, .neg (.var x)]).flatten) :=
      perm_flatMap _ fun v _ => coeffLits_add_perm v (l₁.coeffs v) (l₂.coeffs v)
    exact (perm_flatMap_append _ _ _).trans
      (hp_mid.trans (perm_flatMap_append _ _ _).symm)
  · dsimp only [lineqShift, addCancelBlocks, CPLineq.add]
    suffices ∀ vs : List (Fin n),
        shiftSum (fun v => l₁.coeffs v + l₂.coeffs v) vs +
          (vs.flatMap fun v =>
            List.replicate (cancelPairs (l₁.coeffs v) (l₂.coeffs v))
              ([PKTFormula.var v, .neg (.var v)])).length =
          shiftSum l₁.coeffs vs + shiftSum l₂.coeffs vs from this (List.finRange n)
    intro vs
    induction vs with
    | nil => rfl
    | cons v vs ih =>
        have hc := coeffShift_add_cancel (l₁.coeffs v) (l₂.coeffs v)
        simp only [shiftSum, List.flatMap_cons, List.length_append, List.length_replicate]
        omega

private theorem coeffLits_scale {n : Nat} (k : Nat) (v : Fin n) (c : Int) :
    coeffLits v ((k : Int) * c) = (List.replicate k (coeffLits v c)).flatten := by
  cases k with
  | zero => simp [coeffLits]
  | succ k' =>
      dsimp only [coeffLits]
      if hc : 0 ≤ c then
        have hkc : 0 ≤ ((k' + 1 : Nat) : Int) * c :=
          Int.mul_nonneg (Int.natCast_nonneg _) hc
        have hnat : (((k' + 1 : Nat) : Int) * c).toNat = (k' + 1) * c.toNat := by
          rw [Int.toNat_mul (Int.natCast_nonneg _) hc]; rfl
        simp only [hc, hkc, ↓reduceIte, hnat, replicate_replicate_flatten]
      else
        have hkc_lt : ((k' + 1 : Nat) : Int) * c < 0 :=
          Int.mul_neg_of_pos_of_neg (by omega) (Int.lt_of_not_ge hc)
        have hkc : ¬ 0 ≤ ((k' + 1 : Nat) : Int) * c := Int.not_le.mpr hkc_lt
        have hneg : -(((k' + 1 : Nat) : Int) * c) = ((k' + 1 : Nat) : Int) * (-c) :=
          (Int.mul_neg _ _).symm
        have hnat : (-(((k' + 1 : Nat) : Int) * c)).toNat = (k' + 1) * (-c).toNat := by
          rw [hneg, Int.toNat_mul (Int.natCast_nonneg _) (by omega)]; rfl
        simp only [hc, hkc, ↓reduceIte, hnat, replicate_replicate_flatten]

private theorem coeffShift_scale (k : Nat) (c : Int) :
    coeffShift ((k : Int) * c) = k * coeffShift c := by
  cases k with
  | zero => simp [coeffShift]
  | succ k' =>
      dsimp only [coeffShift]
      if hc : 0 ≤ c then
        have hkc : 0 ≤ ((k' + 1 : Nat) : Int) * c :=
          Int.mul_nonneg (Int.natCast_nonneg _) hc
        simp only [hc, hkc, ↓reduceIte, Nat.mul_zero]
      else
        have hkc_lt : ((k' + 1 : Nat) : Int) * c < 0 :=
          Int.mul_neg_of_pos_of_neg (by omega) (Int.lt_of_not_ge hc)
        have hkc : ¬ 0 ≤ ((k' + 1 : Nat) : Int) * c := Int.not_le.mpr hkc_lt
        have hneg : -(((k' + 1 : Nat) : Int) * c) = ((k' + 1 : Nat) : Int) * (-c) :=
          (Int.mul_neg _ _).symm
        have hnat : (-(((k' + 1 : Nat) : Int) * c)).toNat = (k' + 1) * (-c).toNat := by
          rw [hneg, Int.toNat_mul (Int.natCast_nonneg _) (by omega)]; rfl
        simp only [hc, hkc, ↓reduceIte, hnat]

private theorem perm_replicate_flatMap {α β : Type} (xs : List α) (f : α → List β) :
    ∀ k : Nat, (List.replicate k (xs.flatMap f)).flatten.Perm
      (xs.flatMap fun x => (List.replicate k (f x)).flatten)
  | 0 => by
      have hnil : (xs.flatMap fun _ => ([] : List β)) = [] := by
        induction xs with
        | nil => rfl
        | cons _ xs ih => simp [ih]
      simp [hnil]
  | k + 1 => by
      simp only [List.replicate_succ, List.flatten_cons]
      exact (List.Perm.append_left (xs.flatMap f) (perm_replicate_flatMap xs f k)).trans
        (perm_flatMap_append f (fun x => (List.replicate k (f x)).flatten) xs)

private theorem scale_lineq_perm_and_shift {n : Nat} (k : Nat) (l : CPLineq n) :
    (List.replicate k (lineqLits l)).flatten.Perm (lineqLits (l.scale k)) ∧
    lineqShift (l.scale k) = k * lineqShift l := by
  refine ⟨?_, ?_⟩
  · dsimp only [lineqLits, CPLineq.scale]
    exact (perm_replicate_flatMap (List.finRange n) (fun v => coeffLits v (l.coeffs v)) k).trans
      (by have heq : (fun v => (List.replicate k (coeffLits v (l.coeffs v))).flatten) =
            (fun v => coeffLits v ((k : Int) * l.coeffs v)) :=
            funext fun v => (coeffLits_scale k v (l.coeffs v)).symm
          rw [heq])
  · dsimp only [lineqShift, CPLineq.scale]
    suffices ∀ vs : List (Fin n),
        shiftSum (fun v => (k : Int) * l.coeffs v) vs = k * shiftSum l.coeffs vs from
      this (List.finRange n)
    intro vs
    induction vs with
    | nil => simp [shiftSum]
    | cons v vs ih => simp only [shiftSum, coeffShift_scale, ih, Nat.mul_add]

private def clausePosCnt {n : Nat} (c : Clause n) (v : Fin n) : Nat :=
  (c.filter fun l => l.var == v && l.sign).length

private def clauseNegCnt {n : Nat} (c : Clause n) (v : Fin n) : Nat :=
  (c.filter fun l => l.var == v && !l.sign).length

private theorem clauseNegCnt_cons {n : Nat} (lt : Lit n) (cs : Clause n) (v : Fin n) :
    clauseNegCnt (lt :: cs) v =
      (if lt.var = v ∧ lt.sign = false then 1 else 0) + clauseNegCnt cs v := by
  dsimp only [clauseNegCnt]
  rw [List.filter_cons]
  cases hv : (lt.var == v) <;> cases hs : lt.sign
  · simp [beq_eq_false_iff_ne.mp hv]
  · simp [beq_eq_false_iff_ne.mp hv]
  · simp [beq_iff_eq.mp hv]; omega
  · simp [beq_iff_eq.mp hv]

private theorem clause_pos_neg_decomp {n : Nat} (c : Clause n) :
    (∀ v : Fin n, (clauseToCPLineq c).coeffs v = (clausePosCnt c v : Int) - (clauseNegCnt c v : Int)) ∧
    PNP.ThresholdAndNaturalProofsFrontier.intSum c (fun l => if l.sign then (0 : Int) else 1) =
      ((List.finRange n).foldr (fun v acc => clauseNegCnt c v + acc) 0 : Nat) := by
  refine ⟨fun v => ?_, ?_⟩
  · dsimp only [clauseToCPLineq, clausePosCnt, clauseNegCnt]
    induction c with
    | nil => simp [PNP.ThresholdAndNaturalProofsFrontier.intSum_nil]
    | cons lt cs ih =>
        rw [PNP.ThresholdAndNaturalProofsFrontier.intSum_cons, ih]
        simp only [List.filter_cons]
        cases hv : (lt.var == v) <;> cases hs : lt.sign <;> simp <;> omega
  · induction c with
    | nil =>
        have h0 : ∀ vs : List (Fin n), vs.foldr (fun v acc => clauseNegCnt [] v + acc) 0 = 0 := by
          intro vs
          induction vs with
          | nil => rfl
          | cons _ vs ih => rw [List.foldr_cons, ih]; rfl
        rw [PNP.ThresholdAndNaturalProofsFrontier.intSum_nil, h0]
        rfl
    | cons lt cs ih =>
        rw [PNP.ThresholdAndNaturalProofsFrontier.intSum_cons, ih]
        cases hs : lt.sign
        · have h1 : ∀ (vs : List (Fin n)), vs.Nodup →
              vs.foldr (fun v acc => clauseNegCnt (lt :: cs) v + acc) 0 =
              (if lt.var ∈ vs then 1 else 0) +
                vs.foldr (fun v acc => clauseNegCnt cs v + acc) 0 := by
            intro vs hnd
            induction vs with
            | nil => simp
            | cons u us ihu =>
                obtain ⟨hu_nin, hus_nd⟩ := List.nodup_cons.mp hnd
                rw [List.foldr_cons, List.foldr_cons, ihu hus_nd, clauseNegCnt_cons]
                simp only [hs, and_true, List.mem_cons]
                if hlu : lt.var = u then
                  subst hlu
                  simp only [↓reduceIte, true_or, hu_nin]; omega
                else
                  simp only [hlu, false_or, ↓reduceIte]
                  split <;> omega
          rw [h1 (List.finRange n) (List.nodup_finRange n)]
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_finRange]
          omega
        · have h0 : ∀ vs : List (Fin n),
              vs.foldr (fun v acc => clauseNegCnt (lt :: cs) v + acc) 0 =
              vs.foldr (fun v acc => clauseNegCnt cs v + acc) 0 := by
            intro vs
            induction vs with
            | nil => rfl
            | cons u us ihu =>
                rw [List.foldr_cons, List.foldr_cons, ihu, clauseNegCnt_cons]
                simp [hs]
          rw [h0 (List.finRange n)]
          simp only [↓reduceIte, Int.zero_add]

private theorem clause_lineq_cases {n : Nat} (c : Clause n) :
    lineqThresh (clauseToCPLineq c) = 0 ∨
    (lineqThresh (clauseToCPLineq c) = 1 ∧
      ∀ lt ∈ c, litToPKT lt ∈ lineqLits (clauseToCPLineq c)) := by
  obtain ⟨hcoeff, hneg_sum⟩ := clause_pos_neg_decomp c
  have hshift_le : ∀ vs : List (Fin n),
      shiftSum (clauseToCPLineq c).coeffs vs +
        vs.foldr (fun v acc => min (clausePosCnt c v) (clauseNegCnt c v) + acc) 0 =
      vs.foldr (fun v acc => clauseNegCnt c v + acc) 0 := by
    intro vs
    induction vs with
    | nil => rfl
    | cons v vs ih =>
        simp only [shiftSum, List.foldr_cons]
        have hc := hcoeff v
        dsimp only [coeffShift]
        rw [hc]
        if hge : 0 ≤ (clausePosCnt c v : Int) - (clauseNegCnt c v : Int) then
          simp only [hge, ↓reduceIte]; omega
        else
          have hto : (-((clausePosCnt c v : Int) - (clauseNegCnt c v : Int))).toNat =
              clauseNegCnt c v - clausePosCnt c v := by omega
          simp only [hge, ↓reduceIte, hto]; omega
  have htot := hshift_le (List.finRange n)
  let cancTot :=
    (List.finRange n).foldr (fun v acc => min (clausePosCnt c v) (clauseNegCnt c v) + acc) 0
  have hrhs_eq : (clauseToCPLineq c).rhs + (lineqShift (clauseToCPLineq c) : Int) =
      1 - (cancTot : Int) := by
    have hrhs_def : (clauseToCPLineq c).rhs =
        1 - PNP.ThresholdAndNaturalProofsFrontier.intSum c (fun l => if l.sign then 0 else 1) := rfl
    rw [hrhs_def, hneg_sum]
    dsimp only [lineqShift, cancTot] at htot ⊢
    omega
  cases hcanc : cancTot with
  | succ k =>
      left
      dsimp only [lineqThresh]
      rw [hrhs_eq, hcanc]; omega
  | zero =>
      right
      refine ⟨by dsimp only [lineqThresh]; rw [hrhs_eq, hcanc]; rfl, fun lt hlt => ?_⟩
      have hmin0 : ∀ v : Fin n, min (clausePosCnt c v) (clauseNegCnt c v) = 0 := by
        have hall0 : ∀ vs : List (Fin n),
            vs.foldr (fun v acc => min (clausePosCnt c v) (clauseNegCnt c v) + acc) 0 = 0 →
            ∀ v ∈ vs, min (clausePosCnt c v) (clauseNegCnt c v) = 0 := by
          intro vs
          induction vs with
          | nil => intro _ _ hv; cases hv
          | cons u us ihu =>
              simp only [List.foldr_cons]
              intro hsum v hv
              rcases List.mem_cons.mp hv with rfl | hv'
              · omega
              · exact ihu (by omega) v hv'
        intro v
        exact hall0 (List.finRange n) hcanc v (List.mem_finRange v)
      have hm_lt := hmin0 lt.var
      rw [lineqLits, List.mem_flatMap]
      refine ⟨lt.var, List.mem_finRange lt.var, ?_⟩
      have hc := hcoeff lt.var
      cases hs : lt.sign
      · have hneg_pos : 1 ≤ clauseNegCnt c lt.var := by
          have hin : lt ∈ c.filter (fun l => l.var == lt.var && !l.sign) :=
            List.mem_filter.mpr ⟨hlt, by simp [hs]⟩
          exact List.length_pos_of_mem hin
        have hpos0 : clausePosCnt c lt.var = 0 := by omega
        have hlt0 : ¬ 0 ≤ (clauseToCPLineq c).coeffs lt.var := by rw [hc, hpos0]; omega
        have hlen_pos : 0 < (-(clauseToCPLineq c).coeffs lt.var).toNat := by rw [hc, hpos0]; omega
        dsimp only [litToPKT, coeffLits]
        simp only [hs, Bool.false_eq_true, ↓reduceIte, hlt0]
        exact List.mem_replicate.mpr ⟨by omega, rfl⟩
      · have hpos_pos : 1 ≤ clausePosCnt c lt.var := by
          have hin : lt ∈ c.filter (fun l => l.var == lt.var && l.sign) :=
            List.mem_filter.mpr ⟨hlt, by simp [hs]⟩
          exact List.length_pos_of_mem hin
        have hneg0 : clauseNegCnt c lt.var = 0 := by omega
        have hge0 : 0 ≤ (clauseToCPLineq c).coeffs lt.var := by rw [hc, hneg0]; omega
        have hlen_pos : 0 < ((clauseToCPLineq c).coeffs lt.var).toNat := by rw [hc, hneg0]; omega
        dsimp only [litToPKT, coeffLits]
        simp only [hs, ↓reduceIte, hge0]
        exact List.mem_replicate.mpr ⟨by omega, rfl⟩

private def cpW (M : Nat) : Nat := 128 * M + 64

private def cpStepUnit (M : Nat) : Nat := 50000 * (M + 4) ^ 4

private theorem cube_le_eight_pow3 {u Q : Nat} (h : u ≤ 2 * Q) : u * u * u ≤ 8 * Q ^ 3 := by
  have hp := Nat.pow_le_pow_left h 3
  have hl : u ^ 3 = u * u * u := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have hr : (2 * Q) ^ 3 = 8 * Q ^ 3 := by rw [Nat.mul_pow]
  rwa [hl, hr] at hp

private theorem mul_le_pow_s {a b c d Q : Nat} (hQ : 1 ≤ Q)
    (ha : a ≤ c * Q) (hb : b ≤ d * Q) {k : Nat} (hk : 2 ≤ k) :
    a * b ≤ (c * d) * Q ^ k := by
  have hm := Nat.mul_le_mul ha hb
  have heq : (c * Q) * (d * Q) = (c * d) * Q ^ 2 := by
    rw [Nat.pow_two]
    simp only [Nat.mul_left_comm, Nat.mul_comm]
  rw [heq] at hm
  exact Nat.le_trans hm (Nat.mul_le_mul_left (c * d) (Nat.pow_le_pow_right hQ hk))

private theorem mul_pow1_pow2_le_pow5 {a b c d Q : Nat} (hQ : 1 ≤ Q)
    (ha : a ≤ c * Q) (hb : b ≤ d * Q ^ 2) :
    a * b ≤ (c * d) * Q ^ 5 := by
  have hm := Nat.mul_le_mul ha hb
  have heq : (c * Q) * (d * Q ^ 2) = (c * d) * Q ^ 3 := by
    rw [show Q ^ 3 = Q ^ 2 * Q from rfl]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [heq] at hm
  exact Nat.le_trans hm (Nat.mul_le_mul_left (c * d) (Nat.pow_le_pow_right hQ (by decide : 3 ≤ 5)))

private theorem mul4_le_pow5_s {a b c d Q : Nat} (hQ : 1 ≤ Q)
    (ha : a ≤ 2 * Q) (hb : b ≤ 2 * Q) (hc : c ≤ 2 * Q) (hd : d ≤ 2 * Q) :
    a * b * c * d ≤ 16 * Q ^ 5 := by
  have h1 := mul_le_pow_s hQ ha hb (by decide : 2 ≤ 2)
  have h2 := mul_le_pow_s hQ hc hd (by decide : 2 ≤ 2)
  have hm := Nat.mul_le_mul h1 h2
  have heq : (4 * Q ^ 2) * (4 * Q ^ 2) = 16 * Q ^ 4 := by
    have : (4 * Q ^ 2) * (4 * Q ^ 2) = (4 * 4) * (Q ^ 2 * Q ^ 2) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [this, ← Nat.pow_add]
  change (a * b) * (c * d) ≤ (4 * Q ^ 2) * (4 * Q ^ 2) at hm
  rw [← Nat.mul_assoc (a * b) c d, heq] at hm
  exact Nat.le_trans hm (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right hQ (by decide : 4 ≤ 5)))

private theorem maxDepth_perm_eq_s {n : Nat} {xs ys : List (PKTFormula n)}
    (hp : xs.Perm ys) : PKTFormula.depth.maxDepth xs = PKTFormula.depth.maxDepth ys := by
  apply Nat.le_antisymm
  · rw [PKTFormula.maxDepth_le_iff]
    exact fun f hf => PKTFormula.depth_le_maxDepth_of_mem (hp.subset hf)
  · rw [PKTFormula.maxDepth_le_iff]
    exact fun f hf => PKTFormula.depth_le_maxDepth_of_mem (hp.symm.subset hf)

private theorem pkt_th_superadd_s {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d w : Nat} (a b : Nat) (xs ys : List (PKTFormula n))
    (hd : max (PKTFormula.depth.maxDepth xs) (PKTFormula.depth.maxDepth ys) + 1 ≤ d)
    (hw : 6 * (PKTFormula.size.sumSize xs + PKTFormula.size.sumSize ys) + 16 ≤ w) :
    PKTDerives cnf avail d w ⟨[.th a xs, .th b ys], [.th (a + b) (xs ++ ys)]⟩
      ((xs.length + 1) *
        (60 * ((xs.length + ys.length + 2) * (xs.length + ys.length + 2) *
          (xs.length + ys.length + 2)) +
          20 * (b + 2) * (xs.length + ys.length + 2)) +
        14 * (xs.length + 1) * (a + 1) + 3 * a + 10) :=
  pkt_th_superadd a b xs ys (by rw [PKTFormula.maxDepth_append]; exact hd)
    (by rw [PKTFormula.sumSize_append]; exact hw)

private theorem pkt_th_subadd_s {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d w : Nat} (a b : Nat) (xs ys : List (PKTFormula n))
    (hd : max (PKTFormula.depth.maxDepth xs) (PKTFormula.depth.maxDepth ys) + 1 ≤ d)
    (hw : 6 * (PKTFormula.size.sumSize xs + PKTFormula.size.sumSize ys) + 16 ≤ w) :
    PKTDerives cnf avail d w ⟨[.th (a + b + 1) (xs ++ ys)], [.th (a + 1) xs, .th (b + 1) ys]⟩
      ((xs.length + 1) *
        (100 * ((xs.length + ys.length + 2) * (xs.length + ys.length + 2) *
          (xs.length + ys.length + 2)) +
          20 * (b + 3) * (xs.length + ys.length + 2)) +
        14 * (xs.length + ys.length + 1) * (a + b + 2) + 3 * (a + b + 1) + 12) :=
  pkt_th_subadd a b xs ys (by rw [PKTFormula.maxDepth_append]; exact hd)
    (by rw [PKTFormula.sumSize_append]; exact hw)

private theorem refuteAtMostOneStepCost_eq (K L s : Nat) :
    refuteAtMostOneStepCost K L s =
      s + (L + 1) * (100 * ((L + 2) * (L + 2) * (L + 2)) + 20 * (K + 3) * (L + 2)) +
        14 * (L + 1) * (K + 3) + 3 * (K + 2) + 24 := rfl

private theorem pkt_th_scale_rep {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d M t : Nat} (hd : 1 ≤ d) (hM1 : 1 ≤ M) (ht : t ≤ M)
    (xs : List (PKTFormula n))
    (hxs_d : PKTFormula.depth.maxDepth xs = 0)
    (hxs_s : ∀ f ∈ xs, f.size ≤ 2)
    (hav : (⟨[], [.th t xs]⟩ : PKTSequent n) ∈ avail) :
    ∀ k : Nat, k ≤ M → (List.replicate k xs).flatten.length ≤ 2 * M →
      PKTDerives cnf avail d (cpW M)
        ⟨[], [.th (k * t) ((List.replicate k xs).flatten)]⟩
        (k * cpStepUnit M + 2)
  | 0, _, _ => by
      simp only [Nat.zero_mul, List.replicate_zero, List.flatten_nil, Nat.zero_add]
      exact (PKTDerives.thZeroR [] (by pkt_depth)
        (by dsimp only [cpW]; pkt_size)).steps_le (by decide)
  | k + 1, hkM, hlen => by
      simp only [List.replicate_succ, List.flatten_cons, List.length_append] at hlen ⊢
      let rest := (List.replicate k xs).flatten
      change xs.length + rest.length ≤ 2 * M at hlen
      have hrest_d : PKTFormula.depth.maxDepth rest = 0 := by
        apply Nat.eq_zero_of_le_zero
        rw [PKTFormula.maxDepth_le_iff]
        intro f hf
        obtain ⟨l, hl, hfl⟩ := List.mem_flatten.mp hf
        rw [List.mem_replicate.mp hl |>.2] at hfl
        exact PKTFormula.depth_le_maxDepth_of_mem hfl |>.trans (Nat.le_of_eq hxs_d)
      have hrest_s : PKTFormula.size.sumSize rest ≤ 2 * rest.length := by
        rw [Nat.mul_comm]
        exact PKTFormula.sumSize_le_length_mul 2 rest fun f hf => by
          obtain ⟨l, hl, hfl⟩ := List.mem_flatten.mp hf
          rw [List.mem_replicate.mp hl |>.2] at hfl
          exact hxs_s f hfl
      have hxs_sum : PKTFormula.size.sumSize xs ≤ 2 * xs.length := by
        rw [Nat.mul_comm]; exact PKTFormula.sumSize_le_length_mul 2 xs hxs_s
      have ih := pkt_th_scale_rep (cnf := cnf) hd hM1 ht xs hxs_d hxs_s hav k (by omega)
        (by dsimp only [rest] at hlen; omega)
      change PKTDerives cnf avail d (cpW M) ⟨[], [.th (k * t) rest]⟩ _ at ih
      have h0 : PKTDerives cnf avail d (cpW M) ⟨[], [.th t xs]⟩ 0 := PKTDerives.avail_mem hav
      have hsup := pkt_th_superadd_s (cnf := cnf) (avail := avail) (d := d) (w := cpW M)
        t (k * t) xs rest (by pkt_depth) (by dsimp only [cpW]; pkt_size)
      have hc1 := PKTDerives.cutGen (.th t xs) h0 hsup
        (fun _ hx => by cases hx) (fun _ hx => by cases hx)
        (fun x hx => hx) (fun x hx => hx)
        (by pkt_depth) (by pkt_depth) (by dsimp only [cpW]; pkt_size)
      have hc2 := PKTDerives.mp0 ih hc1 (by pkt_depth) (by pkt_depth)
        (by dsimp only [cpW]; pkt_size)
      rw [Nat.succ_mul k t, Nat.add_comm (k * t) t]
      refine hc2.steps_le ?_
      have hkt : k * t ≤ M * M := Nat.mul_le_mul (by omega) ht
      have hU : xs.length + rest.length + 2 ≤ 2 * (M + 4) := by omega
      have hcb := cube_le_eight_pow3 hU
      have hterm2 : (k * t + 2) * (xs.length + rest.length + 2) ≤ 2 * (M + 4) ^ 3 := by
        have h1 : k * t + 2 ≤ (M + 4) * (M + 4) := by
          simp only [Nat.mul_add, Nat.add_mul]; omega
        have hm := Nat.mul_le_mul h1 hU
        calc (k * t + 2) * (xs.length + rest.length + 2)
            ≤ ((M + 4) * (M + 4)) * (2 * (M + 4)) := hm
          _ = 2 * (M + 4) ^ 3 := by
              simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul,
                Nat.mul_left_comm, Nat.mul_comm]
      have hmain : (xs.length + 1) *
            (60 * ((xs.length + rest.length + 2) * (xs.length + rest.length + 2) *
              (xs.length + rest.length + 2)) +
              20 * (k * t + 2) * (xs.length + rest.length + 2)) +
            14 * (xs.length + 1) * (t + 1) + 3 * t + 10 + 6 ≤ cpStepUnit M := by
        have h60 : 60 * ((xs.length + rest.length + 2) * (xs.length + rest.length + 2) *
              (xs.length + rest.length + 2)) +
            20 * (k * t + 2) * (xs.length + rest.length + 2) ≤ 520 * (M + 4) ^ 3 := by
          have a1 := Nat.mul_le_mul_left 60 hcb
          have a2 : 20 * (k * t + 2) * (xs.length + rest.length + 2) ≤ 40 * (M + 4) ^ 3 := by
            rw [Nat.mul_assoc]; exact Nat.le_trans (Nat.mul_le_mul_left 20 hterm2) (by omega)
          have h520 : 480 * (M + 4) ^ 3 + 40 * (M + 4) ^ 3 = 520 * (M + 4) ^ 3 := by
            rw [← Nat.add_mul]
          rw [← Nat.mul_assoc] at a1; omega
        have hm1 : (xs.length + 1) * (520 * (M + 4) ^ 3) ≤ 1040 * (M + 4) ^ 4 := by
          have hm := Nat.mul_le_mul (show xs.length + 1 ≤ 2 * (M + 4) by omega)
            (Nat.le_refl (520 * (M + 4) ^ 3))
          have hQ4 : (2 * (M + 4)) * (520 * (M + 4) ^ 3) = 1040 * (M + 4) ^ 4 := by
            rw [Nat.mul_assoc 2 (M + 4), Nat.mul_left_comm (M + 4) 520, ← Nat.pow_succ',
              ← Nat.mul_assoc]
          rwa [hQ4] at hm
        have hm2 := mul_le_pow_s (by omega : 1 ≤ M + 4)
          (show 14 * (xs.length + 1) ≤ 28 * (M + 4) by omega)
          (show t + 1 ≤ 1 * (M + 4) by omega) (by decide : 2 ≤ 4)
        have hm3 : 3 * t + 16 ≤ 16 * (M + 4) ^ 4 := by
          have hp14 : M + 4 ≤ (M + 4) ^ 4 := by
            simpa only [Nat.pow_one] using
              Nat.pow_le_pow_right (by omega : 1 ≤ M + 4) (by decide : 1 ≤ 4)
          omega
        have ha := Nat.mul_le_mul_left (xs.length + 1) h60
        dsimp only [cpStepUnit]; omega
      rw [Nat.succ_mul k (cpStepUnit M)]
      omega

private theorem pkt_th_div_rep {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d M m : Nat} (hd : 1 ≤ d) (hM1 : 1 ≤ M) (hmM : m ≤ M)
    (xs : List (PKTFormula n))
    (hxs_d : PKTFormula.depth.maxDepth xs = 0)
    (hxs_s : ∀ f ∈ xs, f.size ≤ 2) :
    ∀ k : Nat, 1 ≤ k → k ≤ M → (List.replicate k xs).flatten.length ≤ 2 * M →
      PKTDerives cnf avail d (cpW M)
        ⟨[.th (k * m + 1) ((List.replicate k xs).flatten)], [.th (m + 1) xs]⟩
        (k * cpStepUnit M)
  | 0, hk1, _, _ => False.elim (by omega)
  | 1, _, _, hlen => by
      simp only [Nat.one_mul, List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil] at hlen ⊢
      have hxs_sum : PKTFormula.size.sumSize xs ≤ 2 * xs.length := by
        rw [Nat.mul_comm]; exact PKTFormula.sumSize_le_length_mul 2 xs hxs_s
      have hax := PKTDerives.axRaw (.th (m + 1) xs) (cnf := cnf) (avail := avail)
        (d := d) (w := cpW M) (by pkt_depth) (by dsimp only [cpW]; pkt_size)
      exact hax.steps_le (by
        dsimp only [cpStepUnit]
        have : 1 ≤ (M + 4) ^ 4 := Nat.pow_pos (by omega)
        omega)
  | k' + 2, _, hkM, hlen => by
      let k := k' + 1
      change k + 1 ≤ M at hkM
      have hk2_eq : k' + 2 = k + 1 := rfl
      rw [hk2_eq] at hlen ⊢
      simp only [List.replicate_succ, List.flatten_cons, List.length_append] at hlen ⊢
      let rest := (List.replicate k xs).flatten
      change xs.length + rest.length ≤ 2 * M at hlen
      have hrest_d : PKTFormula.depth.maxDepth rest = 0 := by
        apply Nat.eq_zero_of_le_zero
        rw [PKTFormula.maxDepth_le_iff]
        intro f hf
        obtain ⟨l, hl, hfl⟩ := List.mem_flatten.mp hf
        rw [List.mem_replicate.mp hl |>.2] at hfl
        exact PKTFormula.depth_le_maxDepth_of_mem hfl |>.trans (Nat.le_of_eq hxs_d)
      have hrest_s : PKTFormula.size.sumSize rest ≤ 2 * rest.length := by
        rw [Nat.mul_comm]
        exact PKTFormula.sumSize_le_length_mul 2 rest fun f hf => by
          obtain ⟨l, hl, hfl⟩ := List.mem_flatten.mp hf
          rw [List.mem_replicate.mp hl |>.2] at hfl
          exact hxs_s f hfl
      have hxs_sum : PKTFormula.size.sumSize xs ≤ 2 * xs.length := by
        rw [Nat.mul_comm]; exact PKTFormula.sumSize_le_length_mul 2 xs hxs_s
      have ih := pkt_th_div_rep (cnf := cnf) (avail := avail) hd hM1 hmM xs hxs_d hxs_s k
        (by dsimp only [k]; omega) (by omega) (by dsimp only [rest] at hlen; omega)
      change PKTDerives cnf avail d (cpW M) ⟨[.th (k * m + 1) rest], [.th (m + 1) xs]⟩ _ at ih
      have hsub := pkt_th_subadd_s (cnf := cnf) (avail := avail) (d := d) (w := cpW M)
        m (k * m) xs rest (by pkt_depth) (by dsimp only [cpW]; pkt_size)
      have hsw : PKTDerives cnf avail d (cpW M)
          ⟨[.th (m + k * m + 1) (xs ++ rest)], [.th (k * m + 1) rest, .th (m + 1) xs]⟩ _ :=
        PKTDerives.struct hsub (fun x hx => hx)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
          (by pkt_depth) (by dsimp only [cpW]; pkt_size)
      have hcut := PKTDerives.cutGen (.th (k * m + 1) rest) hsw ih
        (fun x hx => hx) (fun x hx => List.mem_cons_of_mem _ hx)
        (fun _ hx => by cases hx)
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (by pkt_depth) (by pkt_depth) (by dsimp only [cpW]; pkt_size)
      have hcon : PKTDerives cnf avail d (cpW M)
          ⟨[.th (m + k * m + 1) (xs ++ rest)], [.th (m + 1) xs]⟩ _ :=
        PKTDerives.struct hcut (fun x hx => hx)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_self
            · exact hx')
          (by pkt_depth) (by dsimp only [cpW]; pkt_size)
      have hmul_eq : (k' + 2) * m + 1 = m + k * m + 1 := by
        dsimp only [k]; rw [Nat.succ_mul (k' + 1) m, Nat.add_comm ((k' + 1) * m) m]
      rw [hmul_eq]
      refine hcon.steps_le ?_
      have hkm : k * m ≤ M * M := Nat.mul_le_mul (by omega) hmM
      have hU : xs.length + rest.length + 2 ≤ 2 * (M + 4) := by omega
      have hcb := cube_le_eight_pow3 hU
      have hterm2 : (k * m + 3) * (xs.length + rest.length + 2) ≤ 2 * (M + 4) ^ 3 := by
        have h1 : k * m + 3 ≤ (M + 4) * (M + 4) := by
          simp only [Nat.mul_add, Nat.add_mul]; omega
        have hm := Nat.mul_le_mul h1 hU
        calc (k * m + 3) * (xs.length + rest.length + 2)
            ≤ ((M + 4) * (M + 4)) * (2 * (M + 4)) := hm
          _ = 2 * (M + 4) ^ 3 := by
              simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul,
                Nat.mul_left_comm, Nat.mul_comm]
      have h80 : 100 * ((xs.length + rest.length + 2) * (xs.length + rest.length + 2) *
            (xs.length + rest.length + 2)) +
          20 * (k * m + 3) * (xs.length + rest.length + 2) ≤ 840 * (M + 4) ^ 3 := by
        have a1 := Nat.mul_le_mul_left 100 hcb
        have a2 : 20 * (k * m + 3) * (xs.length + rest.length + 2) ≤ 40 * (M + 4) ^ 3 := by
          rw [Nat.mul_assoc]; exact Nat.le_trans (Nat.mul_le_mul_left 20 hterm2) (by omega)
        rw [← Nat.mul_assoc] at a1; omega
      have hm1 : (xs.length + 1) * (840 * (M + 4) ^ 3) ≤ 1680 * (M + 4) ^ 4 := by
        have hm := Nat.mul_le_mul (show xs.length + 1 ≤ 2 * (M + 4) by omega)
          (Nat.le_refl (840 * (M + 4) ^ 3))
        have hQ4 : (2 * (M + 4)) * (840 * (M + 4) ^ 3) = 1680 * (M + 4) ^ 4 := by
          rw [Nat.mul_assoc 2 (M + 4), Nat.mul_left_comm (M + 4) 840, ← Nat.pow_succ',
            ← Nat.mul_assoc]
        rwa [hQ4] at hm
      have hm2 : 14 * (xs.length + rest.length + 1) * (m + k * m + 2) +
          3 * (m + k * m + 1) + 20 ≤ 300 * (M + 4) ^ 4 := by
        obtain ⟨Q, hQdef⟩ : ∃ Q : Nat, Q = M + 4 := ⟨_, rfl⟩
        rw [← hQdef]
        have hQ1 : 1 ≤ Q := by omega
        have h1 : m + k * m + 2 ≤ 2 * Q ^ 2 := by
          have hm1' : (k + 1) * (m + 1) ≤ Q * Q := Nat.mul_le_mul (by omega) (by omega)
          rw [Nat.pow_two]
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one] at hm1'
          omega
        have hp := Nat.mul_le_mul (show 14 * (xs.length + rest.length + 1) ≤ 28 * Q by omega) h1
        have heq : (28 * Q) * (2 * Q ^ 2) = 56 * Q ^ 3 := by
          rw [Nat.mul_assoc 28 Q, Nat.mul_left_comm Q 2, ← Nat.mul_assoc 28 2,
            show 28 * 2 = 56 from rfl, Nat.mul_comm Q (Q ^ 2), ← Nat.pow_succ]
        rw [heq] at hp
        have hp34 := Nat.pow_le_pow_right hQ1 (by decide : 3 ≤ 4)
        have hp24 := Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 4)
        have := Nat.mul_le_mul_left 56 hp34
        have := Nat.mul_le_mul_left 6 hp24
        omega
      have ha := Nat.mul_le_mul_left (xs.length + 1) h80
      have hstep_tot : (xs.length + 1) *
            (100 * ((xs.length + rest.length + 2) * (xs.length + rest.length + 2) *
              (xs.length + rest.length + 2)) +
              20 * (k * m + 3) * (xs.length + rest.length + 2)) +
            14 * (xs.length + rest.length + 1) * (m + k * m + 2) +
            3 * (m + k * m + 1) + 12 + 1 + 3 + 1 ≤ cpStepUnit M := by
        dsimp only [cpStepUnit]; omega
      have hsucc : (k' + 2) * cpStepUnit M = k * cpStepUnit M + cpStepUnit M :=
        Nat.succ_mul k (cpStepUnit M)
      rw [hsucc]; omega

/-- Scalar parameter of a `CPStep` (multiplier `k` for `.scale`, divisor `d` for `.div`, else `1`). -/
def cpStepParam {n : Nat} : CPStep n → Nat
  | .scale k _ => k
  | .div d _ => d
  | _ => 1

/-- **Unary Cutting Planes Proof Size (`cpUnarySize`):**
sums `(lineqLits l).length + lineqThresh l + 1` across all derived inequalities `l` in `cpRun [] π.steps`,
plus `cpStepParam s + 1` across all inference steps `s ∈ π.steps`. -/
def cpUnarySize {n : Nat} {cnf : CNF n} (π : CPProof cnf) : Nat :=
  (cpRun [] π.steps).foldl (fun acc l => acc + (lineqLits l).length + lineqThresh l + 1) 0 +
    π.steps.foldl (fun acc s => acc + cpStepParam s + 1) 0

/-- Unary-weight Cutting Planes (`CP*`) packaged as a `CNFProofSystem`. -/
def unaryCuttingPlanesSystem : CNFProofSystem where
  Proof := fun cnf => CPProof cnf
  size := fun π => cpUnarySize π
  sound := fun π => cuttingPlanes_sound π

private def cpStepFullCost (M : Nat) : Nat := 100000 * (M + 4) ^ 5

private theorem sim_cp_clause {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d M : Nat} (hd : 1 ≤ d) (hM1 : 1 ≤ M)
    (c : Clause n) (hc : c ∈ cnf) (hclen : c.length ≤ M)
    (hout_l : (lineqLits (clauseToCPLineq c)).length ≤ M) :
    PKTDerives cnf avail d (cpW M) ⟨[], [lineqToPKT (clauseToCPLineq c)]⟩ (cpStepFullCost M) := by
  have hM5_pos : 1024 ≤ (M + 4) ^ 5 :=
    Nat.pow_le_pow_left (show 4 ≤ M + 4 by omega) 5
  obtain ⟨hd_out, hs_out⟩ := lineqLits_bounds (clauseToCPLineq c)
  have hcsz := size_clauseToPKT_le c
  have hcd := depth_clauseToPKT c
  rcases clause_lineq_cases c with ht0 | ⟨ht1, hmem_all⟩
  · dsimp only [lineqToPKT]; rw [ht0]
    exact (PKTDerives.thZeroR _ (by pkt_depth)
      (by dsimp only [cpW]; pkt_size)).steps_le (by dsimp only [cpStepFullCost]; omega)
  · dsimp only [lineqToPKT]; rw [ht1]
    have hhyp := PKTDerives.hyp (avail := avail) (d := d) (w := cpW M) hc hd
      (by dsimp only [cpW]; pkt_size)
    have hbr : PKTDerivesL cnf avail d (cpW M)
        ((c.map litToPKT).map fun f => ⟨[f], [.th 1 (lineqLits (clauseToCPLineq c))]⟩)
        (40 * ((lineqLits (clauseToCPLineq c)).length + 1) *
          ((lineqLits (clauseToCPLineq c)).length + 1) * c.length) := by
      rw [List.map_map]
      exact PKTDerivesL.of_forall_mem c
        (fun lt => ⟨[litToPKT lt], [.th 1 (lineqLits (clauseToCPLineq c))]⟩)
        (40 * ((lineqLits (clauseToCPLineq c)).length + 1) *
          ((lineqLits (clauseToCPLineq c)).length + 1))
        (fun lt hlt => pkt_mem_imp_th1 (lineqLits (clauseToCPLineq c)) (hmem_all lt hlt)
          (by pkt_depth) (by dsimp only [cpW]; pkt_size))
    have hor := PKTDerives.orL (c.map litToPKT) hbr
      (by change max (max (clauseToPKT c).depth 0) _ ≤ d; pkt_depth)
      (by change (clauseToPKT c).size + _ + 1 ≤ cpW M; dsimp only [cpW]; pkt_size)
    change PKTDerives cnf avail d (cpW M) ⟨[clauseToPKT c], [.th 1 (lineqLits (clauseToCPLineq c))]⟩
      _ at hor
    have hcut := PKTDerives.mp0 hhyp hor
      (by omega) (by pkt_depth) (by dsimp only [cpW]; pkt_size)
    refine hcut.steps_le ?_
    have hm1 := mul_le_pow_s (by omega : 1 ≤ M + 4)
      (show (lineqLits (clauseToCPLineq c)).length + 1 ≤ 1 * (M + 4) by omega)
      (show (lineqLits (clauseToCPLineq c)).length + 1 ≤ 1 * (M + 4) by omega)
      (by decide : 2 ≤ 2)
    have hm2 : ((lineqLits (clauseToCPLineq c)).length + 1) *
        ((lineqLits (clauseToCPLineq c)).length + 1) * c.length ≤ (M + 4) ^ 5 := by
      rw [Nat.one_mul] at hm1
      have hc1 : c.length ≤ M + 4 := by omega
      have hp := Nat.mul_le_mul hm1 hc1
      rw [← Nat.pow_succ] at hp
      exact Nat.le_trans hp (Nat.pow_le_pow_right (by omega : 1 ≤ M + 4) (by decide : 3 ≤ 5))
    have hm40 := Nat.mul_le_mul_left 40 hm2
    rw [← Nat.mul_assoc, ← Nat.mul_assoc] at hm40
    dsimp only [cpStepFullCost]; omega

private theorem cp_add_rearrange (s₁ x₁ y₁ x₂ y₂ s₂ s₃ x₃ y₃ s₄ : Nat) :
    s₁ + (x₁ + y₁) + (x₂ + y₂) + s₂ + s₃ + (x₃ + y₃) + s₄ + 50 ≤
      s₁ + s₂ + s₃ + s₄ + (x₁ + x₂ + x₃ + y₁ + y₂ + y₃ + 50) := by
  omega

private theorem sim_cp_add_steps_bound {a₁ a₂ a₃ K fl t₁ t₂ : Nat} (m : Nat) {M : Nat}
    (_hM1 : 1 ≤ M) (ha1 : a₁ ≤ M) (ha2 : a₂ ≤ M) (ha3 : a₃ ≤ M)
    (hK : K ≤ M) (hm : m + 1 ≤ M) (ht1 : t₁ ≤ M) (ht2 : t₂ ≤ M)
    (hfl : a₃ + fl = a₁ + a₂) :
    (a₁ + 1) * (60 * ((a₁ + a₂ + 2) * (a₁ + a₂ + 2) * (a₁ + a₂ + 2)) +
        20 * (t₂ + 2) * (a₁ + a₂ + 2)) +
      (14 * (a₁ + 1) * (t₁ + 1) + 3 * t₁) +
      (14 * (a₁ + a₂ + 1) * (t₁ + t₂ + 1) + 3 * (t₁ + t₂)) +
      160 * (a₁ + a₂ + 1) * (a₁ + a₂ + 4) * (a₁ + a₂ + 4) * (m + K + 1 + 1) +
      (a₃ + 1) * (100 * ((a₃ + fl + 2) * (a₃ + fl + 2) * (a₃ + fl + 2)) +
        20 * (K + 3) * (a₃ + fl + 2)) +
      (14 * (a₃ + fl + 1) * (m + K + 2) + 3 * (m + K + 1)) +
      K * refuteAtMostOneStepCost M (2 * M) 16 + 50 ≤ cpStepFullCost M := by
  dsimp only [cpStepFullCost]
  obtain ⟨Q, hQdef⟩ : ∃ Q : Nat, Q = M + 4 := ⟨_, rfl⟩
  rw [← hQdef]
  have hQ1 : 1 ≤ Q := by omega
  have hQ5_pos : 1 ≤ Q ^ 5 := Nat.pow_pos hQ1
  have hcb_l := cube_le_eight_pow3 (Q := Q) (show a₁ + a₂ + 2 ≤ 2 * Q by omega)
  have hcb_b := cube_le_eight_pow3 (Q := Q) (show a₃ + fl + 2 ≤ 2 * Q by omega)
  have hcb_2M := cube_le_eight_pow3 (Q := Q) (show 2 * M + 2 ≤ 2 * Q by omega)
  have hsup_bd : (a₁ + 1) *
      (60 * ((a₁ + a₂ + 2) * (a₁ + a₂ + 2) * (a₁ + a₂ + 2)) +
        20 * (t₂ + 2) * (a₁ + a₂ + 2)) ≤ 520 * Q ^ 5 := by
    have ht3 := mul_le_pow_s hQ1 (show t₂ + 2 ≤ 1 * Q by omega)
      (show a₁ + a₂ + 2 ≤ 2 * Q by omega) (by decide : 2 ≤ 3)
    have hin : 60 * ((a₁ + a₂ + 2) * (a₁ + a₂ + 2) * (a₁ + a₂ + 2)) +
        20 * (t₂ + 2) * (a₁ + a₂ + 2) ≤ 520 * Q ^ 3 := by
      rw [Nat.mul_assoc 20]
      exact Nat.le_trans
        (Nat.add_le_add (Nat.mul_le_mul_left 60 hcb_l) (Nat.mul_le_mul_left 20 ht3))
        (Nat.le_of_eq (by rw [← Nat.mul_assoc 60, ← Nat.mul_assoc 20, ← Nat.add_mul]))
    have hm1 := Nat.mul_le_mul (show a₁ + 1 ≤ Q by omega) hin
    have hQ4 : Q * (520 * Q ^ 3) = 520 * Q ^ 4 := by
      rw [Nat.mul_left_comm Q 520, ← Nat.pow_succ']
    rw [hQ4] at hm1
    exact Nat.le_trans hm1 (Nat.mul_le_mul_left 520 (Nat.pow_le_pow_right hQ1 (by decide : 4 ≤ 5)))
  have hperm_bd : 160 * (a₁ + a₂ + 1) * (a₁ + a₂ + 4) * (a₁ + a₂ + 4) *
      (m + K + 1 + 1) ≤ 3000 * Q ^ 5 := by
    have hm4 := mul4_le_pow5_s hQ1 (show a₁ + a₂ + 1 ≤ 2 * Q by omega)
      (show a₁ + a₂ + 4 ≤ 2 * Q by omega) (show a₁ + a₂ + 4 ≤ 2 * Q by omega)
      (show m + K + 1 + 1 ≤ 2 * Q by omega)
    have hm160 := Nat.mul_le_mul_left 160 hm4
    simp only [← Nat.mul_assoc] at hm160 ⊢
    exact Nat.le_trans hm160 (Nat.mul_le_mul_right (Q ^ 5) (by decide : 160 * 16 ≤ 3000))
  have hsub_bd : (a₃ + 1) *
      (100 * ((a₃ + fl + 2) * (a₃ + fl + 2) * (a₃ + fl + 2)) +
        20 * (K + 3) * (a₃ + fl + 2)) ≤ 840 * Q ^ 5 := by
    have ht3 := mul_le_pow_s hQ1 (show K + 3 ≤ 1 * Q by omega)
      (show a₃ + fl + 2 ≤ 2 * Q by omega) (by decide : 2 ≤ 3)
    have hin : 100 * ((a₃ + fl + 2) * (a₃ + fl + 2) * (a₃ + fl + 2)) +
        20 * (K + 3) * (a₃ + fl + 2) ≤ 840 * Q ^ 3 := by
      rw [Nat.mul_assoc 20]
      exact Nat.le_trans
        (Nat.add_le_add (Nat.mul_le_mul_left 100 hcb_b) (Nat.mul_le_mul_left 20 ht3))
        (Nat.le_of_eq (by rw [← Nat.mul_assoc 100, ← Nat.mul_assoc 20, ← Nat.add_mul]))
    have hm1 := Nat.mul_le_mul (show a₃ + 1 ≤ Q by omega) hin
    have hQ4 : Q * (840 * Q ^ 3) = 840 * Q ^ 4 := by
      rw [Nat.mul_left_comm Q 840, ← Nat.pow_succ']
    rw [hQ4] at hm1
    exact Nat.le_trans hm1 (Nat.mul_le_mul_left 840 (Nat.pow_le_pow_right hQ1 (by decide : 4 ≤ 5)))
  have href_bd : K * refuteAtMostOneStepCost M (2 * M) 16 ≤ 2000 * Q ^ 5 := by
    rw [refuteAtMostOneStepCost_eq]
    have ht3 := mul_le_pow_s hQ1 (show M + 3 ≤ 1 * Q by omega)
      (show 2 * M + 2 ≤ 2 * Q by omega) (by decide : 2 ≤ 3)
    have hin : 100 * ((2 * M + 2) * (2 * M + 2) * (2 * M + 2)) +
        20 * (M + 3) * (2 * M + 2) ≤ 840 * Q ^ 3 := by
      rw [Nat.mul_assoc 20]
      exact Nat.le_trans
        (Nat.add_le_add (Nat.mul_le_mul_left 100 hcb_2M) (Nat.mul_le_mul_left 20 ht3))
        (Nat.le_of_eq (by rw [← Nat.mul_assoc 100, ← Nat.mul_assoc 20, ← Nat.add_mul]))
    have hm1 := Nat.mul_le_mul (show 2 * M + 1 ≤ 2 * Q by omega) hin
    have hQ4 : (2 * Q) * (840 * Q ^ 3) = 1680 * Q ^ 4 := by
      rw [Nat.mul_assoc 2 Q, Nat.mul_left_comm Q 840, ← Nat.pow_succ', ← Nat.mul_assoc]
    rw [hQ4] at hm1
    have h14 := mul_le_pow_s hQ1 (show 14 * (2 * M + 1) ≤ 28 * Q by omega)
      (show M + 3 ≤ 1 * Q by omega) (by decide : 2 ≤ 4)
    have hp14 : Q ≤ Q ^ 4 := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 4)
    have hlin : 16 + 3 * (M + 2) + 24 ≤ 40 * Q ^ 4 :=
      Nat.le_trans (show 16 + 3 * (M + 2) + 24 ≤ 40 * Q by omega) (Nat.mul_le_mul_left 40 hp14)
    have hunit : 16 + (2 * M + 1) *
        (100 * ((2 * M + 2) * (2 * M + 2) * (2 * M + 2)) + 20 * (M + 3) * (2 * M + 2)) +
        14 * (2 * M + 1) * (M + 3) + 3 * (M + 2) + 24 ≤ 1900 * Q ^ 4 := by
      have hsum := Nat.add_le_add (Nat.add_le_add hm1 h14) hlin
      rw [← Nat.add_mul, ← Nat.add_mul] at hsum
      refine Nat.le_trans ?_
        (Nat.le_trans hsum (Nat.mul_le_mul_right (Q ^ 4) (by decide : 1680 + 28 + 40 ≤ 1900)))
      generalize (2 * M + 1) *
        (100 * ((2 * M + 2) * (2 * M + 2) * (2 * M + 2)) + 20 * (M + 3) * (2 * M + 2)) = u₁
      generalize 14 * (2 * M + 1) * (M + 3) = u₂
      omega
    have hm2 := Nat.mul_le_mul (show K ≤ Q by omega) hunit
    have hQ5 : Q * (1900 * Q ^ 4) = 1900 * Q ^ 5 := by
      rw [Nat.mul_left_comm Q 1900, ← Nat.pow_succ']
    rw [hQ5] at hm2
    exact Nat.le_trans hm2 (Nat.mul_le_mul_right (Q ^ 5) (by decide : 1900 ≤ 2000))
  have hlin_bd :
      14 * (a₁ + 1) * (t₁ + 1) + 14 * (a₁ + a₂ + 1) * (t₁ + t₂ + 1) +
      14 * (a₃ + fl + 1) * (m + K + 2) +
      3 * t₁ + 3 * (t₁ + t₂) + 3 * (m + K + 1) + 50 ≤ 500 * Q ^ 5 := by
    have p1 := mul_le_pow_s hQ1 (show 14 * (a₁ + 1) ≤ 14 * Q by omega)
      (show t₁ + 1 ≤ 1 * Q by omega) (by decide : 2 ≤ 5)
    have p2 := mul_le_pow_s hQ1 (show 14 * (a₁ + a₂ + 1) ≤ 28 * Q by omega)
      (show t₁ + t₂ + 1 ≤ 2 * Q by omega) (by decide : 2 ≤ 5)
    have p3 := mul_le_pow_s hQ1 (show 14 * (a₃ + fl + 1) ≤ 28 * Q by omega)
      (show m + K + 2 ≤ 2 * Q by omega) (by decide : 2 ≤ 5)
    have hp15 : Q ≤ Q ^ 5 := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 5)
    have plin : 3 * t₁ + 3 * (t₁ + t₂) + 3 * (m + K + 1) + 50 ≤ 50 * Q ^ 5 :=
      Nat.le_trans (show 3 * t₁ + 3 * (t₁ + t₂) + 3 * (m + K + 1) + 50 ≤ 50 * Q by omega)
        (Nat.mul_le_mul_left 50 hp15)
    have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add p1 p2) p3) plin
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul] at hsum
    simp only [Nat.add_assoc] at hsum ⊢
    exact Nat.le_trans hsum (Nat.mul_le_mul_right (Q ^ 5) (by decide : 14 + 56 + 56 + 50 ≤ 500))
  have hsum := Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hsup_bd hperm_bd) hsub_bd) href_bd) hlin_bd
  rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul] at hsum
  exact Nat.le_trans (cp_add_rearrange _ _ _ _ _ _ _ _ _ _)
    (Nat.le_trans hsum
      (Nat.mul_le_mul_right (Q ^ 5) (by decide : 520 + 3000 + 840 + 2000 + 500 ≤ 100000)))

private theorem sim_cp_add {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d M : Nat} (hd : 1 ≤ d) (hM1 : 1 ≤ M)
    (l₁ l₂ : CPLineq n)
    (hl1_len : (lineqLits l₁).length ≤ M) (ht1_le : lineqThresh l₁ ≤ M)
    (hav1 : (⟨[], [lineqToPKT l₁]⟩ : PKTSequent n) ∈ avail)
    (hl2_len : (lineqLits l₂).length ≤ M) (ht2_le : lineqThresh l₂ ≤ M)
    (hav2 : (⟨[], [lineqToPKT l₂]⟩ : PKTSequent n) ∈ avail)
    (hout_l : (lineqLits (l₁.add l₂)).length ≤ M)
    (hout_t : lineqThresh (l₁.add l₂) ≤ M) :
    PKTDerives cnf avail d (cpW M) ⟨[], [lineqToPKT (l₁.add l₂)]⟩ (cpStepFullCost M) := by
  have hM5_pos : 1024 ≤ (M + 4) ^ 5 :=
    Nat.pow_le_pow_left (show 4 ≤ M + 4 by omega) 5
  obtain ⟨hd_out, hs_out⟩ := lineqLits_bounds (l₁.add l₂)
  dsimp only [lineqToPKT] at hav1 hav2 ⊢
  cases ht_eq : lineqThresh (l₁.add l₂) with
  | zero =>
      exact (PKTDerives.thZeroR _ (by pkt_depth)
        (by dsimp only [cpW]; pkt_size)).steps_le (by dsimp only [cpStepFullCost]; omega)
  | succ m =>
      obtain ⟨hperm, hsh_eq⟩ := add_lineq_perm_and_shift l₁ l₂
      have hfl_len : (lineqLits (l₁.add l₂)).length + (addCancelBlocks l₁ l₂).flatten.length =
          (lineqLits l₁).length + (lineqLits l₂).length := by
        have h := hperm.length_eq.symm
        rwa [List.length_append, List.length_append] at h
      have hblk_mem : ∀ b ∈ addCancelBlocks l₁ l₂,
          ∃ v : Fin n, b = [.var v, .neg (.var v)] := fun b hb => by
        dsimp only [addCancelBlocks] at hb
        obtain ⟨v, _, hbv⟩ := List.mem_flatMap.mp hb
        exact ⟨v, (List.mem_replicate.mp hbv).2⟩
      have hK_le : 2 * (addCancelBlocks l₁ l₂).length ≤ (addCancelBlocks l₁ l₂).flatten.length := by
        have h2 : ∀ bs : List (List (PKTFormula n)),
            (∀ b ∈ bs, b.length = 2) → 2 * bs.length ≤ bs.flatten.length := by
          intro bs h
          induction bs with
          | nil => exact Nat.zero_le 0
          | cons b bs ih =>
              have hb2 := h b List.mem_cons_self
              have hih := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
              simp only [List.length_cons, List.flatten_cons, List.length_append, hb2]; omega
        exact h2 (addCancelBlocks l₁ l₂) fun b hb => by obtain ⟨v, rfl⟩ := hblk_mem b hb; rfl
      have hK_M : (addCancelBlocks l₁ l₂).length ≤ M := by omega
      have hfl_d : PKTFormula.depth.maxDepth (addCancelBlocks l₁ l₂).flatten = 0 := by
        apply Nat.eq_zero_of_le_zero
        rw [PKTFormula.maxDepth_le_iff]
        intro f hf
        obtain ⟨b, hb, hfb⟩ := List.mem_flatten.mp hf
        obtain ⟨v, rfl⟩ := hblk_mem b hb
        rcases List.mem_cons.mp hfb with rfl | hfb'
        · rfl
        · rw [List.mem_singleton.mp hfb']; rfl
      have hfl_s : PKTFormula.size.sumSize (addCancelBlocks l₁ l₂).flatten ≤
          2 * (addCancelBlocks l₁ l₂).flatten.length := by
        rw [Nat.mul_comm]
        exact PKTFormula.sumSize_le_length_mul 2 _ fun f hf => by
          obtain ⟨b, hb, hfb⟩ := List.mem_flatten.mp hf
          obtain ⟨v, rfl⟩ := hblk_mem b hb
          rcases List.mem_cons.mp hfb with rfl | hfb'
          · exact by simp [PKTFormula.size]
          · rw [List.mem_singleton.mp hfb']; exact by simp [PKTFormula.size]
      obtain ⟨hd1, hs1⟩ := lineqLits_bounds l₁
      obtain ⟨hd2, hs2⟩ := lineqLits_bounds l₂
      have ht_ineq : (m + 1) + (addCancelBlocks l₁ l₂).length ≤
          lineqThresh l₁ + lineqThresh l₂ := by
        have ht_eq' := ht_eq
        unfold lineqThresh at ht_eq' ⊢
        have hrhs : (l₁.add l₂).rhs = l₁.rhs + l₂.rhs := rfl
        rw [hrhs] at ht_eq'
        omega
      have hsup := pkt_th_superadd_s (cnf := cnf) (avail := avail) (d := d) (w := cpW M)
        (lineqThresh l₁) (lineqThresh l₂) (lineqLits l₁) (lineqLits l₂)
        (by pkt_depth) (by dsimp only [cpW]; pkt_size)
      have hc_a := PKTDerives.cutGen (.th (lineqThresh l₁) (lineqLits l₁))
        (PKTDerives.avail_mem hav1) hsup
        (fun _ hx => by cases hx) (fun _ hx => by cases hx)
        (fun x hx => hx) (fun x hx => hx)
        (by pkt_depth) (by pkt_depth) (by dsimp only [cpW]; pkt_size)
      have hc_b := PKTDerives.mp0 (PKTDerives.avail_mem hav2) hc_a
        (by pkt_depth) (by pkt_depth) (by dsimp only [cpW]; pkt_size)
      have hmo := pkt_th_mono (cnf := cnf) (avail := avail) (d := d) (w := cpW M)
        (a := (m + 1) + (addCancelBlocks l₁ l₂).length)
        (b := lineqThresh l₁ + lineqThresh l₂)
        (lineqLits l₁ ++ lineqLits l₂) ht_ineq (by pkt_depth) (by dsimp only [cpW]; pkt_size)
      have hc_c := PKTDerives.mp0 hc_b hmo (by pkt_depth) (by pkt_depth)
        (by dsimp only [cpW]; pkt_size)
      have hp_drv := pkt_th_of_perm (cnf := cnf) (avail := avail) (d := d) (w := cpW M)
        ((m + 1) + (addCancelBlocks l₁ l₂).length) hperm
        (by pkt_depth) (by dsimp only [cpW]; pkt_size)
      have hc_d := PKTDerives.mp0 hc_c hp_drv (by pkt_depth) (by pkt_depth)
        (by dsimp only [cpW]; pkt_size)
      have hsub := pkt_th_subadd_s (cnf := cnf) (avail := avail) (d := d) (w := cpW M)
        m (addCancelBlocks l₁ l₂).length (lineqLits (l₁.add l₂))
        (addCancelBlocks l₁ l₂).flatten (by pkt_depth) (by dsimp only [cpW]; pkt_size)
      have heq_mK : (m + 1) + (addCancelBlocks l₁ l₂).length =
          m + (addCancelBlocks l₁ l₂).length + 1 := by omega
      rw [heq_mK] at hc_d
      have hc_e := PKTDerives.mp0 hc_d hsub (by pkt_depth) (by pkt_depth)
        (by dsimp only [cpW]; pkt_size)
      have href_blk := pkt_th_refute_atMostOne (cnf := cnf) (avail := avail)
        (d := d) (w := cpW M) M (2 * M) 16 (addCancelBlocks l₁ l₂) hK_M (by omega)
        (fun b hb => by
          obtain ⟨v, rfl⟩ := hblk_mem b hb
          exact pkt_comp_pair_lt2 (.var v) (by pkt_depth) (by dsimp only [cpW]; pkt_size))
        (by pkt_depth) (by dsimp only [cpW]; pkt_size)
      have hc_sw : PKTDerives cnf avail d (cpW M)
          ⟨[], [.th ((addCancelBlocks l₁ l₂).length + 1) (addCancelBlocks l₁ l₂).flatten,
                .th (m + 1) (lineqLits (l₁.add l₂))]⟩ _ :=
        PKTDerives.struct hc_e (fun _ hx => hx)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
          (by pkt_depth) (by dsimp only [cpW]; pkt_size)
      have hc_fin := PKTDerives.cutGen
        (.th ((addCancelBlocks l₁ l₂).length + 1) (addCancelBlocks l₁ l₂).flatten)
        hc_sw href_blk
        (fun _ hx => hx) (fun x hx => hx)
        (fun _ hx => by cases hx) (fun _ hx => by cases hx)
        (by pkt_depth) (by pkt_depth) (by dsimp only [cpW]; pkt_size)
      refine hc_fin.steps_le ?_
      rw [List.length_append]
      refine Nat.le_trans ?_ (sim_cp_add_steps_bound m hM1 hl1_len hl2_len hout_l hK_M (by omega)
        ht1_le ht2_le hfl_len)
      generalize (lineqLits l₁).length = a₁
      generalize (lineqLits l₂).length = a₂
      generalize (lineqLits (l₁.add l₂)).length = a₃
      generalize (addCancelBlocks l₁ l₂).flatten.length = fl
      generalize (addCancelBlocks l₁ l₂).length = K
      generalize lineqThresh l₁ = t₁
      generalize lineqThresh l₂ = t₂
      generalize refuteAtMostOneStepCost M (2 * M) 16 = R
      generalize (a₁ + a₂ + 2) * (a₁ + a₂ + 2) * (a₁ + a₂ + 2) = c₁
      generalize (a₃ + fl + 2) * (a₃ + fl + 2) * (a₃ + fl + 2) = c₂
      omega

private theorem sim_cp_scale {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d M : Nat} (hd : 1 ≤ d) (hM1 : 1 ≤ M)
    (k : Nat) (l : CPLineq n) (hparam : k ≤ M)
    (_hl_len : (lineqLits l).length ≤ M) (ht_le : lineqThresh l ≤ M)
    (hav : (⟨[], [lineqToPKT l]⟩ : PKTSequent n) ∈ avail)
    (hout_l : (lineqLits (l.scale k)).length ≤ M)
    (hout_t : lineqThresh (l.scale k) ≤ M) :
    PKTDerives cnf avail d (cpW M) ⟨[], [lineqToPKT (l.scale k)]⟩ (cpStepFullCost M) := by
  have hQ1 : 1 ≤ M + 4 := by omega
  have hM5_pos : 1024 ≤ (M + 4) ^ 5 :=
    Nat.pow_le_pow_left (show 4 ≤ M + 4 by omega) 5
  obtain ⟨hd_out, hs_out⟩ := lineqLits_bounds (l.scale k)
  cases ht_eq : lineqThresh (l.scale k) with
  | zero =>
      dsimp only [lineqToPKT]; rw [ht_eq]
      exact (PKTDerives.thZeroR _ (by pkt_depth)
        (by dsimp only [cpW]; pkt_size)).steps_le (by dsimp only [cpStepFullCost]; omega)
  | succ m =>
      obtain ⟨hperm, hsh_eq⟩ := scale_lineq_perm_and_shift k l
      have hrep_len : (List.replicate k (lineqLits l)).flatten.length =
          (lineqLits (l.scale k)).length := hperm.length_eq
      obtain ⟨hdl, hsl⟩ := lineqLits_bounds l
      have hl_mem_s : ∀ f ∈ lineqLits l, f.size ≤ 2 := fun f hf => by
        obtain ⟨v, _, hfv⟩ := List.mem_flatMap.mp hf
        exact (coeffLits_mem_bounds v (l.coeffs v) f hfv).2
      dsimp only [lineqToPKT] at hav ⊢
      rw [ht_eq]
      have hrep := pkt_th_scale_rep (cnf := cnf) (avail := avail) (d := d)
        hd hM1 ht_le (lineqLits l) hdl hl_mem_s hav k hparam (by omega)
      have ht_le_kt : m + 1 ≤ k * lineqThresh l := by
        have ht_eq' := ht_eq
        unfold lineqThresh at ht_eq'
        have hrhs : (l.scale k).rhs = (k : Int) * l.rhs := rfl
        rw [hrhs, hsh_eq, Int.natCast_mul, ← Int.mul_add] at ht_eq'
        have h1 : l.rhs + (lineqShift l : Int) ≤ (lineqThresh l : Int) := by
          unfold lineqThresh; omega
        have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg k)
        rw [← Int.natCast_mul k (lineqThresh l)] at h2
        omega
      have hrep_d : PKTFormula.depth.maxDepth (List.replicate k (lineqLits l)).flatten = 0 := by
        rw [maxDepth_perm_eq_s hperm]; exact hd_out
      have hrep_s : PKTFormula.size.sumSize (List.replicate k (lineqLits l)).flatten ≤ 2 * M := by
        rw [PKTFormula.sumSize_perm hperm]; omega
      have hmo := pkt_th_mono (cnf := cnf) (avail := avail) (d := d) (w := cpW M)
        (a := m + 1) (b := k * lineqThresh l) (List.replicate k (lineqLits l)).flatten
        ht_le_kt (by pkt_depth) (by dsimp only [cpW]; pkt_size)
      have hc1 := PKTDerives.mp0 hrep hmo (by pkt_depth) (by pkt_depth)
        (by dsimp only [cpW]; pkt_size)
      have hp_drv := pkt_th_of_perm (cnf := cnf) (avail := avail) (d := d) (w := cpW M)
        (m + 1) hperm (by pkt_depth) (by dsimp only [cpW]; pkt_size)
      have hc2 := PKTDerives.mp0 hc1 hp_drv (by pkt_depth) (by pkt_depth)
        (by dsimp only [cpW]; pkt_size)
      refine hc2.steps_le ?_
      have hk_rep : k * cpStepUnit M + 2 ≤ 50001 * (M + 4) ^ 5 := by
        dsimp only [cpStepUnit]
        have hm := Nat.mul_le_mul_right (50000 * (M + 4) ^ 4) (show k ≤ M + 4 by omega)
        have heq : (M + 4) * (50000 * (M + 4) ^ 4) = 50000 * (M + 4) ^ 5 := by
          rw [Nat.mul_left_comm (M + 4) 50000, ← Nat.pow_succ']
        rw [heq] at hm; omega
      have hkt_le : k * lineqThresh l ≤ 1 * (M + 4) ^ 2 :=
        mul_le_pow_s hQ1 (show k ≤ 1 * (M + 4) by omega)
          (show lineqThresh l ≤ 1 * (M + 4) by omega) (by decide : 2 ≤ 2)
      have hmo_bd : 14 * ((List.replicate k (lineqLits l)).flatten.length + 1) *
          (k * lineqThresh l + 1) + 3 * (k * lineqThresh l) + 2 ≤ 100 * (M + 4) ^ 5 := by
        rw [Nat.one_mul] at hkt_le
        have h12 : 1 ≤ (M + 4) ^ 2 := Nat.pow_pos hQ1
        have hm := mul_pow1_pow2_le_pow5 hQ1
          (show 14 * ((List.replicate k (lineqLits l)).flatten.length + 1) ≤
            14 * (M + 4) by omega)
          (show k * lineqThresh l + 1 ≤ 2 * (M + 4) ^ 2 by omega)
        have hp25 := Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 5)
        have := Nat.mul_le_mul_left 3 (Nat.le_trans hkt_le hp25)
        omega
      have hp_bd : 160 * ((List.replicate k (lineqLits l)).flatten.length + 1) *
          ((List.replicate k (lineqLits l)).flatten.length + 4) *
          ((List.replicate k (lineqLits l)).flatten.length + 4) * (m + 1 + 1) + 10 ≤
          3000 * (M + 4) ^ 5 := by
        have hm4 := mul4_le_pow5_s hQ1
          (show (List.replicate k (lineqLits l)).flatten.length + 1 ≤ 2 * (M + 4) by omega)
          (show (List.replicate k (lineqLits l)).flatten.length + 4 ≤ 2 * (M + 4) by omega)
          (show (List.replicate k (lineqLits l)).flatten.length + 4 ≤ 2 * (M + 4) by omega)
          (show m + 1 + 1 ≤ 2 * (M + 4) by omega)
        have hm160 := Nat.mul_le_mul_left 160 hm4
        simp only [Nat.mul_assoc] at hm160 ⊢
        omega
      dsimp only [cpStepFullCost]; omega

private theorem sim_cp_div {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d M : Nat} (hd : 1 ≤ d) (hM1 : 1 ≤ M)
    (d_div : Nat) (l : CPLineq n)
    (hd_pos : 0 < d_div) (hparam : d_div ≤ M)
    (hdiv_all : ∀ v ∈ List.finRange n, l.coeffs v % (d_div : Int) = 0)
    (hl_len : (lineqLits l).length ≤ M) (ht_le : lineqThresh l ≤ M)
    (hav : (⟨[], [lineqToPKT l]⟩ : PKTSequent n) ∈ avail)
    (hout_l : (lineqLits (l.div d_div)).length ≤ M)
    (hout_t : lineqThresh (l.div d_div) ≤ M) :
    PKTDerives cnf avail d (cpW M) ⟨[], [lineqToPKT (l.div d_div)]⟩ (cpStepFullCost M) := by
  have hQ1 : 1 ≤ M + 4 := by omega
  have hM5_pos : 1024 ≤ (M + 4) ^ 5 :=
    Nat.pow_le_pow_left (show 4 ≤ M + 4 by omega) 5
  obtain ⟨hd_out, hs_out⟩ := lineqLits_bounds (l.div d_div)
  dsimp only [lineqToPKT] at hav ⊢
  cases htq_eq : lineqThresh (l.div d_div) with
  | zero =>
      exact (PKTDerives.thZeroR _ (by pkt_depth)
        (by dsimp only [cpW]; pkt_size)).steps_le (by dsimp only [cpStepFullCost]; omega)
  | succ m =>
      have hcoeff_eq : l.coeffs = ((l.div d_div).scale d_div).coeffs := funext fun v => by
        dsimp only [CPLineq.scale, CPLineq.div]
        have hm0 := hdiv_all v (List.mem_finRange v)
        have hed := Int.mul_ediv_add_emod (l.coeffs v) (d_div : Int)
        rw [hm0, Int.add_zero] at hed
        exact hed.symm
      have hlits_eq : lineqLits l = lineqLits ((l.div d_div).scale d_div) := by
        dsimp only [lineqLits]; rw [hcoeff_eq]
      have hsh_l_eq : lineqShift l = lineqShift ((l.div d_div).scale d_div) := by
        dsimp only [lineqShift]; rw [hcoeff_eq]
      obtain ⟨hperm_sc, hsh_sc⟩ := scale_lineq_perm_and_shift d_div (l.div d_div)
      have hperm_l : (lineqLits l).Perm (List.replicate d_div (lineqLits (l.div d_div))).flatten := by
        rw [hlits_eq]; exact hperm_sc.symm
      have hrep_len : (List.replicate d_div (lineqLits (l.div d_div))).flatten.length =
          (lineqLits l).length := hperm_l.length_eq.symm
      have hdm_le : d_div * m + 1 ≤ lineqThresh l := by
        have hnot : ¬ (l.rhs ≤ (d_div : Int) * ((m : Int) - (lineqShift (l.div d_div) : Int))) := by
          intro hle
          have hc := ceilDiv_le_of_le_mul hd_pos hle
          have htq' := htq_eq
          unfold lineqThresh at htq'
          have hrhs : (l.div d_div).rhs = ceilDiv l.rhs d_div := rfl
          rw [hrhs] at htq'
          omega
        rw [Int.mul_sub, ← Int.natCast_mul d_div m,
          ← Int.natCast_mul d_div (lineqShift (l.div d_div))] at hnot
        unfold lineqThresh
        rw [hsh_l_eq, hsh_sc]
        omega
      obtain ⟨hdl, hsl⟩ := lineqLits_bounds l
      have hq_mem_s : ∀ f ∈ lineqLits (l.div d_div), f.size ≤ 2 := fun f hf => by
        obtain ⟨v, _, hfv⟩ := List.mem_flatMap.mp hf
        exact (coeffLits_mem_bounds v ((l.div d_div).coeffs v) f hfv).2
      have hrep_d :
          PKTFormula.depth.maxDepth (List.replicate d_div (lineqLits (l.div d_div))).flatten = 0 := by
        rw [← maxDepth_perm_eq_s hperm_l]; exact hdl
      have hrep_s :
          PKTFormula.size.sumSize (List.replicate d_div (lineqLits (l.div d_div))).flatten ≤ 2 * M := by
        rw [← PKTFormula.sumSize_perm hperm_l]; omega
      have hmo := pkt_th_mono (cnf := cnf) (avail := avail) (d := d) (w := cpW M)
        (a := d_div * m + 1) (b := lineqThresh l) (lineqLits l)
        hdm_le (by pkt_depth) (by dsimp only [cpW]; pkt_size)
      have hc1 := PKTDerives.mp0 (PKTDerives.avail_mem hav) hmo
        (by pkt_depth) (by pkt_depth) (by dsimp only [cpW]; pkt_size)
      have hp_drv := pkt_th_of_perm (cnf := cnf) (avail := avail) (d := d) (w := cpW M)
        (d_div * m + 1) hperm_l (by pkt_depth) (by dsimp only [cpW]; pkt_size)
      have hc2 := PKTDerives.mp0 hc1 hp_drv (by pkt_depth) (by pkt_depth)
        (by dsimp only [cpW]; pkt_size)
      have hdiv_drv := pkt_th_div_rep (cnf := cnf) (avail := avail) (d := d)
        hd hM1 (by omega : m ≤ M) (lineqLits (l.div d_div)) hd_out hq_mem_s
        d_div hd_pos hparam (by omega)
      have hc3 := PKTDerives.mp0 hc2 hdiv_drv (by pkt_depth) (by pkt_depth)
        (by dsimp only [cpW]; pkt_size)
      refine hc3.steps_le ?_
      have hd_rep : d_div * cpStepUnit M ≤ 50000 * (M + 4) ^ 5 := by
        dsimp only [cpStepUnit]
        have hm := Nat.mul_le_mul_right (50000 * (M + 4) ^ 4) (show d_div ≤ M + 4 by omega)
        have heq : (M + 4) * (50000 * (M + 4) ^ 4) = 50000 * (M + 4) ^ 5 := by
          rw [Nat.mul_left_comm (M + 4) 50000, ← Nat.pow_succ']
        rwa [heq] at hm
      have hmo_bd : 14 * ((lineqLits l).length + 1) * (lineqThresh l + 1) +
          3 * lineqThresh l + 2 ≤ 50 * (M + 4) ^ 5 := by
        have p1 := mul_le_pow_s hQ1
          (show 14 * ((lineqLits l).length + 1) ≤ 14 * (M + 4) by omega)
          (show lineqThresh l + 1 ≤ 1 * (M + 4) by omega) (by decide : 2 ≤ 5)
        have hp15 : M + 4 ≤ (M + 4) ^ 5 := by
          simpa only [Nat.pow_one] using Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 5)
        have : 3 * lineqThresh l + 2 ≤ 4 * (M + 4) := by omega
        have := Nat.mul_le_mul_left 4 hp15
        omega
      have hp_bd : 160 * ((lineqLits l).length + 1) * ((lineqLits l).length + 4) *
          ((lineqLits l).length + 4) * (d_div * m + 1 + 1) + 10 ≤ 3000 * (M + 4) ^ 5 := by
        have hm4 := mul4_le_pow5_s hQ1
          (show (lineqLits l).length + 1 ≤ 2 * (M + 4) by omega)
          (show (lineqLits l).length + 4 ≤ 2 * (M + 4) by omega)
          (show (lineqLits l).length + 4 ≤ 2 * (M + 4) by omega)
          (show d_div * m + 1 + 1 ≤ 2 * (M + 4) by omega)
        have hm160 := Nat.mul_le_mul_left 160 hm4
        simp only [Nat.mul_assoc] at hm160 ⊢
        omega
      dsimp only [cpStepFullCost]; omega

private theorem sim_cpStep_pkt {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d M : Nat} (hd : 1 ≤ d) (hM1 : 1 ≤ M)
    (hcnf_M : ∀ c ∈ cnf, c.length ≤ M)
    (prev : List (CPLineq n)) (s : CPStep n)
    (hs : s.isValid cnf prev = true)
    (hparam : cpStepParam s ≤ M)
    (hprev : ∀ i < prev.length,
      let l := prev.getD i (.zero n)
      (lineqLits l).length ≤ M ∧ lineqThresh l ≤ M ∧
      (⟨[], [lineqToPKT l]⟩ : PKTSequent n) ∈ avail)
    (hout_l : (lineqLits (s.ineq prev)).length ≤ M)
    (hout_t : lineqThresh (s.ineq prev) ≤ M) :
    PKTDerives cnf avail d (cpW M) ⟨[], [lineqToPKT (s.ineq prev)]⟩ (cpStepFullCost M) := by
  have hM5_pos : 1024 ≤ (M + 4) ^ 5 :=
    Nat.pow_le_pow_left (show 4 ≤ M + 4 by omega) 5
  obtain ⟨hd_out, hs_out⟩ := lineqLits_bounds (s.ineq prev)
  cases s with
  | axiomNonneg v =>
      have ht0 : lineqThresh ((CPStep.axiomNonneg v).ineq prev) = 0 := by
        dsimp only [CPStep.ineq, lineqThresh, lineqShift]
        have hz : ∀ vs : List (Fin n),
            shiftSum (fun w : Fin n => if w == v then (1 : Int) else 0) vs = 0 := by
          intro vs
          induction vs with
          | nil => rfl
          | cons w ws ih => rw [shiftSum, ih]; dsimp only [coeffShift]; split <;> rfl
        rw [hz]; rfl
      dsimp only [lineqToPKT]
      rw [ht0]
      exact (PKTDerives.thZeroR _ (by pkt_depth)
        (by dsimp only [cpW]; pkt_size)).steps_le (by dsimp only [cpStepFullCost]; omega)
  | axiomUpper v =>
      have hsh1 : lineqShift ((CPStep.axiomUpper v).ineq prev) = 1 := by
        dsimp only [CPStep.ineq, lineqShift]
        have h1 : ∀ (vs : List (Fin n)), vs.Nodup →
            shiftSum (fun w : Fin n => if w == v then (-1 : Int) else 0) vs =
              if vs.any (· == v) then 1 else 0 := by
          intro vs hnd
          induction vs with
          | nil => rfl
          | cons w ws ih =>
              obtain ⟨hw_nin, hws_nd⟩ := List.nodup_cons.mp hnd
              rw [shiftSum, ih hws_nd, List.any_cons]
              cases h : (w == v) with
              | false =>
                  have hc0 : coeffShift (if false = true then (-1 : Int) else 0) = 0 := rfl
                  simp only [Bool.false_or, hc0, Nat.zero_add]
              | true =>
                  have hwv : w = v := of_decide_eq_true h
                  subst hwv
                  have hws_f : ws.any (· == w) = false :=
                    Bool.eq_false_iff.mpr fun hany => by
                      obtain ⟨u, hu, huv⟩ := List.any_eq_true.mp hany
                      exact hw_nin ((of_decide_eq_true huv : u = w) ▸ hu)
                  rw [hws_f]; rfl
        have hfin : (List.finRange n).any (· == v) = true :=
          List.any_eq_true.mpr ⟨v, List.mem_finRange v, decide_eq_true rfl⟩
        rw [h1 (List.finRange n) (List.nodup_finRange n), hfin]; rfl
      have ht0 : lineqThresh ((CPStep.axiomUpper v).ineq prev) = 0 := by
        dsimp only [lineqThresh]; rw [hsh1]; rfl
      dsimp only [lineqToPKT]
      rw [ht0]
      exact (PKTDerives.thZeroR _ (by pkt_depth)
        (by dsimp only [cpW]; pkt_size)).steps_le (by dsimp only [cpStepFullCost]; omega)
  | axiomClause c =>
      have hc : c ∈ cnf := of_decide_eq_true hs
      exact sim_cp_clause hd hM1 c hc (hcnf_M c hc) hout_l
  | add i j =>
      simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨hl1, ht1, hav1⟩ := hprev i hs.1
      obtain ⟨hl2, ht2, hav2⟩ := hprev j hs.2
      exact sim_cp_add hd hM1 (prev.getD i (.zero n)) (prev.getD j (.zero n))
        hl1 ht1 hav1 hl2 ht2 hav2 hout_l hout_t
  | scale k i =>
      have hi : i < prev.length := of_decide_eq_true hs
      obtain ⟨hl, ht, hav⟩ := hprev i hi
      exact sim_cp_scale hd hM1 k (prev.getD i (.zero n)) hparam hl ht hav hout_l hout_t
  | div d_div i =>
      simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        beq_iff_eq] at hs
      obtain ⟨⟨hi, hd_pos⟩, hdiv_all⟩ := hs
      obtain ⟨hl, ht, hav⟩ := hprev i hi
      exact sim_cp_div hd hM1 d_div (prev.getD i (.zero n)) hd_pos hparam hdiv_all
        hl ht hav hout_l hout_t

private theorem cpRun_mem_prefix {n : Nat} :
    ∀ (ss : List (CPStep n)) (p : List (CPLineq n)) {x : CPLineq n},
      x ∈ p → x ∈ cpRun p ss
  | [], _, _, hx => hx
  | _ :: ss, _, _, hx => cpRun_mem_prefix ss _ (List.mem_append_left _ hx)

private theorem cpSteps_to_pkt {n : Nat} {cnf : CNF n} {d M : Nat} (hd : 1 ≤ d) (hM1 : 1 ≤ M)
    (hcnf_M : ∀ c ∈ cnf, c.length ≤ M) :
    ∀ (steps : List (CPStep n)) (prev : List (CPLineq n)) (avail : List (PKTSequent n)),
      cpStepsValid cnf prev steps = true →
      (∀ s ∈ steps, cpStepParam s ≤ M) →
      (∀ l ∈ cpRun prev steps, (lineqLits l).length ≤ M ∧ lineqThresh l ≤ M) →
      (∀ l ∈ prev, (⟨[], [lineqToPKT l]⟩ : PKTSequent n) ∈ avail) →
      PKTDerivesL cnf avail d (cpW M)
        ((cpRun prev steps).map fun l => ⟨[], [lineqToPKT l]⟩)
        (steps.length * cpStepFullCost M)
  | [], prev, avail, _, _, _, hav => by
      simp only [cpRun, List.length_nil, Nat.zero_mul]
      exact PKTDerivesL.of_avail fun S hS => by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hS
        exact hav l hl
  | s :: ss, prev, avail, hval, hpar, hrun, hav => by
      simp only [cpStepsValid, Bool.and_eq_true] at hval
      simp only [cpRun] at hrun ⊢
      have hs_in : s.ineq prev ∈ cpRun (prev ++ [s.ineq prev]) ss :=
        cpRun_mem_prefix ss _ (List.mem_append_right _ List.mem_cons_self)
      have hstep := sim_cpStep_pkt (avail := avail) hd hM1 hcnf_M prev s hval.1
        (hpar s List.mem_cons_self)
        (fun i hi => by
          have hmem : prev.getD i (.zero n) ∈ prev := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
            exact List.getElem_mem hi
          have hin := cpRun_mem_prefix ss _ (List.mem_append_left [s.ineq prev] hmem)
          exact ⟨(hrun _ hin).1, (hrun _ hin).2, hav _ hmem⟩)
        (hrun _ hs_in).1 (hrun _ hs_in).2
      have ih := cpSteps_to_pkt hd hM1 hcnf_M ss (prev ++ [s.ineq prev])
        (⟨[], [lineqToPKT (s.ineq prev)]⟩ :: avail) hval.2
        (fun s' hs' => hpar s' (List.mem_cons_of_mem _ hs')) hrun
        (fun l hl => by
          rcases List.mem_append.mp hl with h1 | h2
          · exact List.mem_cons_of_mem _ (hav l h1)
          · rw [List.mem_singleton.mp h2]; exact List.mem_cons_self)
      have hch := PKTDerivesL.chain hstep ih
      simp only [List.length_cons]
      exact hch.steps_le (by rw [Nat.succ_mul ss.length, Nat.add_comm])

private theorem foldl_nat_ge {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (acc : Nat), acc + xs.length ≤ xs.foldl (fun a x => a + f x + 1) acc
  | [], acc => by simp
  | x :: xs, acc => by
      have ih := foldl_nat_ge f xs (acc + f x + 1)
      simp only [List.foldl_cons, List.length_cons]; omega

private theorem foldl_nat_mem {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (acc : Nat) {x : α},
      x ∈ xs → f x ≤ xs.foldl (fun a y => a + f y + 1) acc
  | [], _, _, hx => by cases hx
  | y :: ys, acc, x, hx => by
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hr
      · have hle := foldl_nat_ge f ys (acc + f x + 1); omega
      · exact foldl_nat_mem f ys (acc + f y + 1) hr

/-- **Direct Depth-`1` Translation `CPProof cnf → PKTRefutation cnf d` (`d ≥ 1`):**
translates every Cutting Planes refutation `π` into a depth-`d` `TC⁰`-Frege (`PKT`) refutation of
symbol size polynomial in `cpUnarySize π`, `cnfSize cnf`, and `n`. -/
theorem cp_to_tc0_frege {n : Nat} {cnf : CNF n} {d : Nat} (hd : 1 ≤ d) (π : CPProof cnf) :
    ∃ π' : PKTRefutation cnf d,
      π'.symbolSize ≤ 2 ^ 38 * (cpUnarySize π + cnfSize cnf + n + 2) ^ 7 := by
  let M := cpUnarySize π + cnfSize cnf + n + 2
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hcnf_M : ∀ c ∈ cnf, c.length ≤ M := fun c hc => by
    have := length_lt_cnfSize hc; dsimp only [M]; omega
  have hsteps_len : π.steps.length ≤ M := by
    have h := foldl_nat_ge cpStepParam π.steps 0
    dsimp only [M, cpUnarySize]; omega
  have hpar_M : ∀ s ∈ π.steps, cpStepParam s ≤ M := fun s hs => by
    have h := foldl_nat_mem cpStepParam π.steps 0 hs
    dsimp only [M, cpUnarySize]; omega
  have hrun_M : ∀ l ∈ cpRun [] π.steps, (lineqLits l).length ≤ M ∧ lineqThresh l ≤ M :=
    fun l hl => by
      have h := foldl_nat_mem (fun x => (lineqLits x).length + lineqThresh x) (cpRun [] π.steps) 0 hl
      have heq : (cpRun [] π.steps).foldl
            (fun a y => a + ((lineqLits y).length + lineqThresh y) + 1) 0 =
          (cpRun [] π.steps).foldl (fun a y => a + (lineqLits y).length + lineqThresh y + 1) 0 := by
        congr 1; funext a y; omega
      rw [heq] at h
      dsimp only [M, cpUnarySize]; exact ⟨by omega, by omega⟩
  have hsim := cpSteps_to_pkt hd hM1 hcnf_M π.steps [] [] π.valid hpar_M hrun_M
    (fun _ h => by cases h)
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (cpRun [] π.steps).length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  let l_last := (cpRun [] π.steps).getD (π.steps.length - 1) (.zero n)
  have hlast_mem : l_last ∈ cpRun [] π.steps := by
    dsimp only [l_last]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  have hlast_drv : PKTDerives cnf [] d (cpW M) ⟨[], [lineqToPKT l_last]⟩
      (π.steps.length * cpStepFullCost M) :=
    hsim.subset fun S hS => by
      rw [List.mem_singleton.mp hS]; exact List.mem_map_of_mem hlast_mem
  have hcon_props : lineqLits l_last = [] ∧ 1 ≤ lineqThresh l_last := by
    have hc : l_last.isContradiction = true := π.last_contra
    dsimp only [CPLineq.isContradiction] at hc
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    have hl0 : lineqLits l_last = [] := by
      dsimp only [lineqLits]
      exact List.flatMap_eq_nil_iff.mpr fun v hv => by
        rw [hc.1 v hv]
        rfl
    have hsh0 : lineqShift l_last = 0 := by
      dsimp only [lineqShift]
      have h0 : ∀ vs : List (Fin n),
          (∀ v ∈ vs, l_last.coeffs v = 0) → shiftSum l_last.coeffs vs = 0 := by
        intro vs h
        induction vs with
        | nil => rfl
        | cons v vs ih =>
            rw [shiftSum, ih (fun u hu => h u (List.mem_cons_of_mem _ hu)), h v List.mem_cons_self]
            rfl
      exact h0 (List.finRange n) hc.1
    refine ⟨hl0, ?_⟩
    dsimp only [lineqThresh]; rw [hsh0]; omega
  have ht_pos := hcon_props.2
  have hsz_last : (lineqToPKT l_last).size ≤ 1 := by
    have h := size_lineqToPKT_le l_last
    rw [hcon_props.1] at h
    simpa using h
  have hem : PKTDerives cnf [] d (cpW M) ⟨[lineqToPKT l_last], []⟩ 2 := by
    dsimp only [lineqToPKT]
    rw [hcon_props.1, show lineqThresh l_last = (lineqThresh l_last - 1) + 1 by omega]
    exact PKTDerives.thEmptyL (lineqThresh l_last - 1) (Γ := []) (Δ := [])
      (by pkt_depth) (by dsimp only [cpW]; pkt_size)
  have href := PKTDerives.cutR1 hlast_drv hem
    (by rw [depth_lineqToPKT]; omega) (Nat.zero_le d) (by dsimp only [cpW]; pkt_size)
  obtain ⟨π', _, hsz_π'⟩ := href.toRefutation (by dsimp only [cpW]; omega)
  refine ⟨π', Nat.le_trans hsz_π' ?_⟩
  have hM2 : 2 ≤ M := by dsimp only [M]; omega
  have hQ_le : M + 4 ≤ 3 * M := by omega
  have hcost_M : cpStepFullCost M ≤ 100000 * 243 * M ^ 5 := by
    dsimp only [cpStepFullCost]
    have hp := Nat.pow_le_pow_left hQ_le 5
    rw [Nat.mul_pow] at hp
    have hm := Nat.mul_le_mul_left 100000 hp
    rwa [← Nat.mul_assoc] at hm
  have hk_M : π.steps.length * cpStepFullCost M + 2 + 3 + 1 ≤ 24300006 * M ^ 6 := by
    have h1 : π.steps.length ≤ 1 * M ^ 1 := by rw [Nat.pow_one, Nat.one_mul]; exact hsteps_len
    have hm := npow_mul_s h1 hcost_M
    rw [Nat.one_mul] at hm
    have hc6 : 6 ≤ 6 * M ^ 0 := by simp
    have htot := npow_add_s hM1 (Nat.le_refl 6) (by decide : 0 ≤ 6) hm hc6
    exact Nat.le_trans (by omega) htot
  have hw_M : cpW M ≤ 160 * M ^ 1 := by
    rw [Nat.pow_one]; dsimp only [cpW]; omega
  have hprod := npow_mul_s hk_M hw_M
  have hc1 : 1 ≤ 1 * M ^ 0 := by simp
  have htot := npow_add_s hM1 (Nat.le_refl 7) (by decide : 0 ≤ 7) hprod hc1
  exact Nat.le_trans htot (Nat.mul_le_mul_right (M ^ 7) (by decide : 24300006 * 160 + 1 ≤ 2 ^ 38))

/-- **Theorem 2c (`tc0_frege_p_simulates_cp`):**
For every alternation depth `d ≥ 1`, depth-`d` `TC⁰`-Frege polynomially `p`-simulates unary-weight
Cutting Planes (`unaryCuttingPlanesSystem`). -/
theorem tc0_frege_p_simulates_cp {d : Nat} (hd : 1 ≤ d) :
    PSimulates (tc0PKFregeSystem d) unaryCuttingPlanesSystem :=
  ⟨2 ^ 38, 7, fun π => cp_to_tc0_frege hd π⟩

/-! ## Section 3: Unrestricted Frege `p`-Simulates `TC⁰`-Frege (`TC⁰`-Frege `≤_p` `Frege`) & Hierarchy -/

/-! ### Part 3A: Compiling `PKTFormula` into Buss's `NC¹` Counting Formulas (`BForm`) -/

/-- Right-nested binary conjunction over a list of `BForm α` formulas (`⊤` on `[]`). -/
def foldAnd {α : Type} : List (BForm α) → BForm α
  | [] => .cst true
  | x :: xs => .and x (foldAnd xs)

/-- Right-nested binary disjunction over a list of `BForm α` formulas (`⊥` on `[]`). -/
def foldOr {α : Type} : List (BForm α) → BForm α
  | [] => .cst false
  | x :: xs => .or x (foldOr xs)

private theorem length_le_fsum {α : Type} : ∀ bs : List (BForm α), bs.length ≤ fsum bs
  | [] => Nat.zero_le 0
  | x :: xs => by
      have hx := x.size_pos
      have ih := length_le_fsum xs
      simp only [List.length_cons, fsum_cons]; omega

private theorem size_foldAnd {α : Type} :
    ∀ bs : List (BForm α), (foldAnd bs).size = fsum bs + bs.length + 1
  | [] => rfl
  | x :: xs => by simp only [foldAnd, BForm.size, fsum_cons, List.length_cons, size_foldAnd xs]; omega

private theorem size_foldOr {α : Type} :
    ∀ bs : List (BForm α), (foldOr bs).size = fsum bs + bs.length + 1
  | [] => rfl
  | x :: xs => by simp only [foldOr, BForm.size, fsum_cons, List.length_cons, size_foldOr xs]; omega

private theorem eval_foldAnd {α : Type} (a : α → Bool) :
    ∀ bs : List (BForm α), (foldAnd bs).eval a = bs.all (BForm.eval a)
  | [] => rfl
  | x :: xs => by simp only [foldAnd, BForm.eval, List.all_cons, eval_foldAnd a xs]

private theorem eval_foldOr {α : Type} (a : α → Bool) :
    ∀ bs : List (BForm α), (foldOr bs).eval a = bs.any (BForm.eval a)
  | [] => rfl
  | x :: xs => by simp only [foldOr, BForm.eval, List.any_cons, eval_foldOr a xs]

private theorem derives_foldAnd_proj {n : Nat} {cnf : CNF n} {avail : List (AC0Sequent n)}
    {w m : Nat} {Γ' Δ' : List (BForm (Fin n))} :
    ∀ (bs : List (BForm (Fin n))) {x : BForm (Fin n)}, x ∈ bs →
      Derives cnf avail w (bseq (x :: Γ') Δ') m →
      3 * fsum bs + fsum Γ' + fsum Δ' + 4 ≤ w →
      Derives cnf avail w (bseq (foldAnd bs :: Γ') Δ') (m + bs.length)
  | [], _, hx, _, _ => by cases hx
  | b :: bs, x, hx, h, hw => by
      have hlen := length_le_fsum bs
      have hsz := size_foldAnd bs
      have hb_pos := b.size_pos
      simp only [fsum_cons, List.length_cons] at hw ⊢
      dsimp only [foldAnd]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (Derives.andL₁ x (foldAnd bs) h
          (by simp only [fsum_cons, BForm.size, hsz]; omega)).steps_le (by omega)
      · have ih := derives_foldAnd_proj bs hx' h (by omega)
        exact (Derives.andL₂ b (foldAnd bs) ih
          (by simp only [fsum_cons, BForm.size, hsz]; omega)).steps_le (by omega)

private theorem derives_foldOr_inj {n : Nat} {cnf : CNF n} {avail : List (AC0Sequent n)}
    {w m : Nat} {Γ' Δ' : List (BForm (Fin n))} :
    ∀ (bs : List (BForm (Fin n))) {x : BForm (Fin n)}, x ∈ bs →
      Derives cnf avail w (bseq Γ' (x :: Δ')) m →
      3 * fsum bs + fsum Γ' + fsum Δ' + 4 ≤ w →
      Derives cnf avail w (bseq Γ' (foldOr bs :: Δ')) (m + bs.length)
  | [], _, hx, _, _ => by cases hx
  | b :: bs, x, hx, h, hw => by
      have hlen := length_le_fsum bs
      have hsz := size_foldOr bs
      have hb_pos := b.size_pos
      simp only [fsum_cons, List.length_cons] at hw ⊢
      dsimp only [foldOr]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (Derives.orR₁ x (foldOr bs) h
          (by simp only [fsum_cons, BForm.size, hsz]; omega)).steps_le (by omega)
      · have ih := derives_foldOr_inj bs hx' h (by omega)
        exact (Derives.orR₂ b (foldOr bs) ih
          (by simp only [fsum_cons, BForm.size, hsz]; omega)).steps_le (by omega)

private theorem derives_foldAndR {n : Nat} {cnf : CNF n} {avail : List (AC0Sequent n)}
    {w : Nat} {Γ' Δ' : List (BForm (Fin n))} :
    ∀ (bs : List (BForm (Fin n))),
      (∀ x ∈ bs, bseq Γ' (x :: Δ') ∈ avail) →
      3 * fsum bs + fsum Γ' + fsum Δ' + 4 ≤ w →
      Derives cnf avail w (bseq Γ' (foldAnd bs :: Δ')) (bs.length + 2)
  | [], _, hw => by
      simp only [foldAnd, List.length_nil, Nat.zero_add]
      exact Derives.trueR List.mem_cons_self (by simp only [fsum_cons, BForm.size] at hw ⊢; omega)
  | b :: bs, hav, hw => by
      have hlen := length_le_fsum bs
      have hsz := size_foldAnd bs
      have hb_pos := b.size_pos
      simp only [fsum_cons, List.length_cons] at hw ⊢
      dsimp only [foldAnd]
      have hb : Derives cnf avail w (bseq Γ' (b :: Δ')) 0 :=
        DerivesL.of_avail (forall_mem_one (hav b List.mem_cons_self))
      have ih : Derives cnf avail w (bseq Γ' (foldAnd bs :: Δ')) (bs.length + 2) :=
        derives_foldAndR bs (fun x hx => hav x (List.mem_cons_of_mem _ hx)) (by omega)
      exact (Derives.andR b (foldAnd bs) hb ih
        (by simp only [fsum_cons, BForm.size, hsz]; omega)).steps_le (by omega)

private theorem derives_foldOrL {n : Nat} {cnf : CNF n} {avail : List (AC0Sequent n)}
    {w : Nat} {Γ' Δ' : List (BForm (Fin n))} :
    ∀ (bs : List (BForm (Fin n))),
      (∀ x ∈ bs, bseq (x :: Γ') Δ' ∈ avail) →
      3 * fsum bs + fsum Γ' + fsum Δ' + 4 ≤ w →
      Derives cnf avail w (bseq (foldOr bs :: Γ') Δ') (bs.length + 2)
  | [], _, hw => by
      simp only [foldOr, List.length_nil, Nat.zero_add]
      exact Derives.falseL List.mem_cons_self (by simp only [fsum_cons, BForm.size] at hw ⊢; omega)
  | b :: bs, hav, hw => by
      have hlen := length_le_fsum bs
      have hsz := size_foldOr bs
      have hb_pos := b.size_pos
      simp only [fsum_cons, List.length_cons] at hw ⊢
      dsimp only [foldOr]
      have hb : Derives cnf avail w (bseq (b :: Γ') Δ') 0 :=
        DerivesL.of_avail (forall_mem_one (hav b List.mem_cons_self))
      have ih : Derives cnf avail w (bseq (foldOr bs :: Γ') Δ') (bs.length + 2) :=
        derives_foldOrL bs (fun x hx => hav x (List.mem_cons_of_mem _ hx)) (by omega)
      exact (Derives.orL b (foldOr bs) hb ih
        (by simp only [fsum_cons, BForm.size, hsz]; omega)).steps_le (by omega)

private theorem derives_foldOr_of_rhs {n : Nat} {cnf : CNF n} {avail : List (AC0Sequent n)}
    {w : Nat} :
    ∀ (bs Δ' : List (BForm (Fin n))) {m : Nat},
      Derives cnf avail w (bseq [] (bs ++ Δ')) m →
      5 * fsum bs + fsum Δ' + 6 ≤ w →
      Derives cnf avail w (bseq [] (foldOr bs :: Δ')) (m + 5 * bs.length + 1)
  | [], Δ', _, h, hw => by
      simp only [List.nil_append, foldOr, List.length_nil, Nat.mul_zero, Nat.add_zero] at h ⊢
      exact Derives.struct h (fun _ hx => hx) (fun x hx => List.mem_cons_of_mem _ hx)
        (by simp only [fsum_nil, fsum_cons, BForm.size] at hw ⊢; omega)
  | b :: bs, Δ', m, h, hw => by
      have hlen := length_le_fsum bs
      have hsz := size_foldOr bs
      have hb_pos := b.size_pos
      simp only [List.cons_append, fsum_cons, List.length_cons] at h hw ⊢
      dsimp only [foldOr]
      have h_rot : Derives cnf avail w (bseq [] (bs ++ (b :: Δ'))) (m + 1) :=
        Derives.struct h (fun _ hx => hx)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_append_right _ List.mem_cons_self
            · rcases List.mem_append.mp hx' with h1 | h2
              · exact List.mem_append_left _ h1
              · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))
          (by simp only [fsum_nil, fsum_append, fsum_cons]; omega)
      have h_ih := derives_foldOr_of_rhs bs (b :: Δ') h_rot (by simp only [fsum_cons]; omega)
      have h_or2 := Derives.orR₂ b (foldOr bs) h_ih
        (by simp only [fsum_nil, fsum_cons, BForm.size, hsz]; omega)
      have h_sw : Derives cnf avail w (bseq [] (b :: BForm.or b (foldOr bs) :: Δ')) _ :=
        Derives.struct h_or2 (fun _ hx => hx)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp hx' with rfl | hx''
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx''))
          (by simp only [fsum_nil, fsum_cons, BForm.size, hsz]; omega)
      have h_or1 := Derives.orR₁ b (foldOr bs) h_sw
        (by simp only [fsum_nil, fsum_cons, BForm.size, hsz]; omega)
      have h_con : Derives cnf avail w (bseq [] (BForm.or b (foldOr bs) :: Δ')) _ :=
        Derives.struct h_or1 (fun _ hx => hx)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_self
            · exact hx')
          (by simp only [fsum_nil, fsum_cons, BForm.size, hsz]; omega)
      exact h_con.steps_le (by omega)

/-- Boolean predicate on little-endian bit lists testing `k ≤ bval bs`. -/
def geP (k : Nat) (bs : List Bool) : Bool :=
  decide (k ≤ bval bs)

/-- Decision-tree formula `geF X k` expressing `k ≤ val(X)` for little-endian bit vector `X`. -/
def geF {α : Type} (X : List (BForm α)) (k : Nat) : BForm α :=
  tt X (geP k)

private theorem eval_geF {α : Type} (a : α → Bool) (X : List (BForm α)) (k : Nat) :
    (geF X k).eval a = decide (k ≤ bval (X.map (BForm.eval a))) :=
  eval_tt a X (geP k)

private theorem subst_geF {α β : Type} (σ : α → BForm β) (X : List (BForm α)) (k : Nat) :
    (geF X k).subst σ = geF (X.map (BForm.subst σ)) k :=
  subst_tt σ X (geP k)

private theorem size_geF_le {α : Type} {s K : Nat} (X : List (BForm α)) (k : Nat)
    (hX : ∀ x ∈ X, x.size ≤ s) (hK : X.length ≤ K) : (geF X k).size ≤ 2 ^ K * (2 * s + 5) :=
  size_tt_le X (geP k) hX hK

/-- Padded leaf lookup on `bs.reverse` (`⊥` beyond `bs.length`), aligning `b :: bs` as a single
leaf change at position `bs.length`. -/
def pktLeaf {α : Type} (bs : List (BForm α)) (i : Nat) : BForm α :=
  bs.reverse.getD i (.cst false)

/-- Threshold gate `Th_k(bs)` compiled at adder-tree height `H` via `countBits` and `geF`. -/
def thBForm {α : Type} (H k : Nat) (bs : List (BForm α)) : BForm α :=
  geF (countBits (pktLeaf bs) H 0) k

private theorem pktLeaf_ge {α : Type} (bs : List (BForm α)) {i : Nat} (hi : bs.length ≤ i) :
    pktLeaf bs i = .cst false := by
  dsimp only [pktLeaf]
  exact getD_of_length_le (.cst false) bs.reverse i (by rw [List.length_reverse]; exact hi)

private theorem pktLeaf_nil {α : Type} (i : Nat) :
    pktLeaf ([] : List (BForm α)) i = .cst false :=
  pktLeaf_ge [] (Nat.zero_le i)

private theorem pktLeaf_cons_at_len {α : Type} (b : BForm α) (bs : List (BForm α)) :
    pktLeaf (b :: bs) bs.length = b := by
  dsimp only [pktLeaf]
  rw [List.reverse_cons]
  have hlen : bs.reverse.length = bs.length := List.length_reverse
  rw [← hlen]
  exact getD_append_cons (.cst false) b [] bs.reverse

private theorem getD_append_left_lt {α : Type} (d : α) :
    ∀ (xs ys : List α) (i : Nat), i < xs.length → (xs ++ ys).getD i d = xs.getD i d
  | [], _, _, hi => by cases hi
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, ys, i + 1, hi => by
      rw [List.cons_append, List.getD_cons_succ, List.getD_cons_succ]
      exact getD_append_left_lt d xs ys i (Nat.lt_of_succ_lt_succ hi)

private theorem pktLeaf_cons_ne {α : Type} (b : BForm α) (bs : List (BForm α)) {i : Nat}
    (hne : i ≠ bs.length) : pktLeaf bs i = pktLeaf (b :: bs) i := by
  rcases Nat.lt_or_ge i bs.length with hlt | hge
  · dsimp only [pktLeaf]
    rw [List.reverse_cons]
    exact (getD_append_left_lt (.cst false) bs.reverse [b] i
      (by rwa [List.length_reverse])).symm
  · have hgt : (b :: bs).length ≤ i := by simp only [List.length_cons]; omega
    rw [pktLeaf_ge bs hge, pktLeaf_ge (b :: bs) hgt]

private theorem getD_mem_or_eq {α : Type} (d : α) :
    ∀ (xs : List α) (i : Nat), xs.getD i d ∈ xs ∨ xs.getD i d = d
  | [], _ => Or.inr rfl
  | _ :: _, 0 => Or.inl List.mem_cons_self
  | _ :: xs, i + 1 => by
      rw [List.getD_cons_succ]
      rcases getD_mem_or_eq d xs i with hm | hd
      · exact Or.inl (List.mem_cons_of_mem _ hm)
      · exact Or.inr hd

private theorem pktLeaf_size_le {α : Type} (bs : List (BForm α)) (i : Nat) :
    (pktLeaf bs i).size ≤ fsum bs + 1 := by
  rcases getD_mem_or_eq (.cst false) bs.reverse i with hm | hd
  · have hm' : pktLeaf bs i ∈ bs := List.mem_reverse.mp hm
    have hle := size_le_fsum_of_mem hm'
    omega
  · dsimp only [pktLeaf]; rw [hd]; simp only [BForm.size]; omega

private theorem pktLeaf_countSizeOK {α : Type} (bs : List (BForm α)) {E_form : Nat}
    (hbs : fsum bs ≤ E_form) (H : Nat) :
    CountSizeOK (pktLeaf bs) H (2 * 78 ^ H * (E_form + 1)) :=
  countSizeOK_of_leaf (by omega)
    (fun i => Nat.le_trans (pktLeaf_size_le bs i) (by omega)) H

/-- Per-layer multiplicative size blowup `32 * 156 ^ H` of `pktToBForm H`. -/
def pktBlowup (H : Nat) : Nat :=
  32 * 156 ^ H

private theorem le_pktBlowup (H : Nat) : 32 ≤ pktBlowup H := by
  have h1 : 32 * 1 ≤ 32 * 156 ^ H := Nat.mul_le_mul_left 32 (Nat.pow_pos (by decide))
  unfold pktBlowup; omega

private theorem size_thBForm_le {α : Type} (H k : Nat) (bs : List (BForm α)) :
    (thBForm H k bs).size ≤ pktBlowup H * (fsum bs + 1) := by
  have hc := countBits_size_le (pktLeaf bs) (s := fsum bs + 1) (by omega)
    (pktLeaf_size_le bs) (Nat.le_refl H) 0
  have hge := size_geF_le (countBits (pktLeaf bs) H 0) k hc
    (Nat.le_of_eq (countBits_length (pktLeaf bs) H 0))
  have hpos : 1 ≤ 78 ^ H * (fsum bs + 1) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have hinner : 2 * (2 * 78 ^ H * (fsum bs + 1)) + 5 ≤ 9 * 78 ^ H * (fsum bs + 1) := by
    rw [Nat.mul_assoc 2 (78 ^ H), Nat.mul_assoc 9 (78 ^ H)]
    generalize 78 ^ H * (fsum bs + 1) = P at hpos ⊢
    omega
  have hm := Nat.mul_le_mul_left (2 ^ (H + 1)) hinner
  have heq : 2 ^ (H + 1) * (9 * 78 ^ H * (fsum bs + 1)) = 18 * 156 ^ H * (fsum bs + 1) := by
    have h156 : (156 : Nat) ^ H = 2 ^ H * 78 ^ H := by rw [← Nat.mul_pow]
    rw [Nat.pow_succ, h156]
    calc (2 ^ H * 2) * (9 * 78 ^ H * (fsum bs + 1))
        = (2 * 9) * (2 ^ H * 78 ^ H) * (fsum bs + 1) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ = 18 * (2 ^ H * 78 ^ H) * (fsum bs + 1) := rfl
  rw [heq] at hm
  exact Nat.le_trans hge (Nat.le_trans hm
    (Nat.mul_le_mul_right (fsum bs + 1)
      (Nat.mul_le_mul_right (156 ^ H) (by decide : 18 ≤ 32))))

/-- Compile a `PKTFormula n` into a threshold-free `BForm (Fin n)` using Buss's `countBits`
ripple-carry adder trees of height `H`. -/
def pktToBForm {n : Nat} (H : Nat) : PKTFormula n → BForm (Fin n)
  | .var v => .var v
  | .const b => .cst b
  | .neg φ => .neg (pktToBForm H φ)
  | .andList fs => foldAnd (mapList H fs)
  | .orList fs => foldOr (mapList H fs)
  | .th k fs => thBForm H k (mapList H fs)
where
  mapList {n : Nat} (H : Nat) : List (PKTFormula n) → List (BForm (Fin n))
    | [] => []
    | f :: fs => pktToBForm H f :: mapList H fs

private theorem pktToBForm_mapList_eq {n : Nat} (H : Nat) :
    ∀ fs : List (PKTFormula n), pktToBForm.mapList H fs = fs.map (pktToBForm H)
  | [] => rfl
  | f :: fs => by simp only [pktToBForm.mapList, List.map_cons, pktToBForm_mapList_eq H fs]

private theorem pktToBForm_litToPKT {n : Nat} (H : Nat) (l : Lit n) :
    pktToBForm H (litToPKT l) = litB l := by
  dsimp only [litToPKT, litB]
  cases l.sign <;> rfl

private theorem bval_map_countBits {α : Type} (a : α → Bool) (leaf : Nat → BForm α) :
    ∀ h off : Nat,
      bval ((countBits leaf h off).map (BForm.eval a)) =
        cntRange (fun i => (leaf i).eval a) off (2 ^ h)
  | 0, off => by
      simp only [countBits, List.map_cons, List.map_nil, bval, Nat.pow_zero, cntRange,
        Nat.add_zero, Nat.zero_add, Nat.mul_zero]
  | h + 1, off => by
      have hp : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [Nat.pow_succ]; omega
      rw [countBits, bval_map_addBits a _ _ (by rw [countBits_length, countBits_length]),
        bval_map_countBits a leaf h off, bval_map_countBits a leaf h (off + 2 ^ h),
        hp, cntRange_add]

private theorem cntRange_congr {g₁ g₂ : Nat → Bool} :
    ∀ (off len : Nat), (∀ i, off ≤ i → i < off + len → g₁ i = g₂ i) →
      cntRange g₁ off len = cntRange g₂ off len
  | _, 0, _ => rfl
  | off, len + 1, h => by
      simp only [cntRange, cntRange_congr off len (fun i h1 h2 => h i h1 (by omega)),
        h (off + len) (by omega) (by omega)]

private theorem cntRange_pktLeaf_eq_countTrue {α : Type} (a : α → Bool) :
    ∀ (bs : List (BForm α)) (L : Nat), bs.length ≤ L →
      cntRange (fun i => (pktLeaf bs i).eval a) 0 L = countTrue (BForm.eval a) bs
  | [], L, _ => by
      have hc := cntRange_congr (g₁ := fun i => (pktLeaf ([] : List (BForm α)) i).eval a)
        (g₂ := fun _ => false) 0 L (fun i _ _ => by rw [pktLeaf_nil]; rfl)
      rw [hc, cntRange_false, countTrue_nil]
  | b :: bs, L, hL => by
      simp only [List.length_cons] at hL
      have hL_eq : L = bs.length + (1 + (L - (bs.length + 1))) := by omega
      rw [hL_eq, cntRange_add, cntRange_add, Nat.zero_add]
      have h1_c := cntRange_congr
        (g₁ := fun i => (pktLeaf (b :: bs) i).eval a)
        (g₂ := fun i => (pktLeaf bs i).eval a) 0 bs.length
        (fun i _ hi => by rw [pktLeaf_cons_ne b bs (by omega)])
      rw [h1_c, cntRange_pktLeaf_eq_countTrue a bs bs.length (Nat.le_refl _)]
      have h2 : cntRange (fun i => (pktLeaf (b :: bs) i).eval a) bs.length 1 =
          (b.eval a).toNat := by
        show 0 + ((pktLeaf (b :: bs) (bs.length + 0)).eval a).toNat = _
        rw [Nat.zero_add, Nat.add_zero, pktLeaf_cons_at_len]
      have h3_c := cntRange_congr
        (g₁ := fun i => (pktLeaf (b :: bs) i).eval a)
        (g₂ := fun _ => false) (bs.length + 1) (L - (bs.length + 1))
        (fun i hi _ => by
          rw [pktLeaf_ge (b :: bs) (by simp only [List.length_cons]; omega)]; rfl)
      rw [h2, h3_c, cntRange_false, Nat.add_zero, countTrue_cons]
      cases b.eval a
      · simp
      · simp only [Bool.toNat_true, ↓reduceIte]; exact Nat.add_comm _ 1

/-- **Semantic Soundness of `pktToBForm`:** whenever `φ.size ≤ 2 ^ H`, `pktToBForm H φ`
evaluates identically to `φ` under every Boolean assignment `a`. -/
theorem eval_pktToBForm {n : Nat} (H : Nat) (a : Assignment n) :
    ∀ (φ : PKTFormula n), φ.size ≤ 2 ^ H → (pktToBForm H φ).eval a = φ.eval a
  | .var _, _ | .const _, _ => rfl
  | .neg φ, hsz => by
      simp only [PKTFormula.size] at hsz
      simp only [pktToBForm, BForm.eval, PKTFormula.eval, eval_pktToBForm H a φ (by omega)]
  | .andList fs, hsz => by
      simp only [PKTFormula.size] at hsz
      have hm := mapEval H a fs (by omega)
      rw [pktToBForm, eval_foldAnd, PKTFormula.eval, PKTFormula.evalAnd_eq_all]
      simpa only [List.all_map, Function.id_comp] using congrArg (fun l => l.all id) hm
  | .orList fs, hsz => by
      simp only [PKTFormula.size] at hsz
      have hm := mapEval H a fs (by omega)
      rw [pktToBForm, eval_foldOr, PKTFormula.eval, PKTFormula.evalOr_eq_any]
      simpa only [List.any_map, Function.id_comp] using congrArg (fun l => l.any id) hm
  | .th k fs, hsz => by
      simp only [PKTFormula.size] at hsz
      have hm := mapEval H a fs (by omega)
      have hlen : (pktToBForm.mapList H fs).length ≤ 2 ^ H := by
        rw [pktToBForm_mapList_eq, List.length_map]
        exact Nat.le_trans (PKTFormula.length_le_sumSize fs) (by omega)
      have hcnt : countTrue (BForm.eval a) (pktToBForm.mapList H fs) =
          countTrue (PKTFormula.eval a) fs := by
        simpa only [countTrue_map, id_eq] using congrArg (countTrue id) hm
      rw [pktToBForm, thBForm, eval_geF, bval_map_countBits,
        cntRange_pktLeaf_eq_countTrue a _ (2 ^ H) hlen, hcnt, PKTFormula.eval_th]
where
  mapEval {n : Nat} (H : Nat) (a : Assignment n) :
      ∀ (fs : List (PKTFormula n)), PKTFormula.size.sumSize fs ≤ 2 ^ H →
        (pktToBForm.mapList H fs).map (BForm.eval a) = fs.map (PKTFormula.eval a)
    | [], _ => rfl
    | f :: fs, hsz => by
        simp only [PKTFormula.size.sumSize] at hsz
        simp only [pktToBForm.mapList, List.map_cons,
          eval_pktToBForm H a f (by omega), mapEval H a fs (by omega)]

private theorem size_fold_bound {α : Type} (H mD s : Nat) (bs : List (BForm α))
    (ih : fsum bs ≤ (pktBlowup H) ^ mD * s) :
    fsum bs + bs.length + 1 ≤ (pktBlowup H) ^ (1 + mD) * (1 + s) := by
  have hB := le_pktBlowup H
  have hpos : 1 ≤ (pktBlowup H) ^ mD :=
    Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 32) hB)
  have hlen := length_le_fsum bs
  have h1 : fsum bs + bs.length + 1 ≤ 32 * ((pktBlowup H) ^ mD * (1 + s)) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  have h2 := Nat.mul_le_mul_right ((pktBlowup H) ^ mD * (1 + s)) hB
  rw [← Nat.mul_assoc (pktBlowup H)] at h2
  rw [Nat.pow_add, Nat.pow_one]
  exact Nat.le_trans h1 h2

/-- **Polynomial Size Bound for `pktToBForm`:** at constant depth `φ.depth`, `pktToBForm H φ`
blows up in size by at most `(pktBlowup H) ^ φ.depth`. -/
theorem size_pktToBForm_le {n : Nat} (H : Nat) :
    ∀ (φ : PKTFormula n), (pktToBForm H φ).size ≤ (pktBlowup H) ^ φ.depth * φ.size
  | .var _ | .const _ => by
      simp only [pktToBForm, BForm.size, PKTFormula.depth, PKTFormula.size,
        Nat.pow_zero, Nat.one_mul, Nat.le_refl]
  | .neg φ => by
      have ih := size_pktToBForm_le H φ
      have hpos : 1 ≤ (pktBlowup H) ^ φ.depth :=
        Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 32) (le_pktBlowup H))
      simp only [pktToBForm, BForm.size, PKTFormula.depth, PKTFormula.size]
      rw [Nat.mul_add, Nat.mul_one]; omega
  | .andList fs => by
      simp only [pktToBForm, size_foldAnd, PKTFormula.depth, PKTFormula.size]
      exact size_fold_bound H _ _ _ (fsum_le H fs)
  | .orList fs => by
      simp only [pktToBForm, size_foldOr, PKTFormula.depth, PKTFormula.size]
      exact size_fold_bound H _ _ _ (fsum_le H fs)
  | .th k fs => by
      have ih := fsum_le H fs
      have hth := size_thBForm_le H k (pktToBForm.mapList H fs)
      have hpos : 1 ≤ (pktBlowup H) ^ (PKTFormula.depth.maxDepth fs) :=
        Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 32) (le_pktBlowup H))
      simp only [pktToBForm, PKTFormula.depth, PKTFormula.size]
      have hsum1 : fsum (pktToBForm.mapList H fs) + 1 ≤
          (pktBlowup H) ^ (PKTFormula.depth.maxDepth fs) * (1 + PKTFormula.size.sumSize fs) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have hm := Nat.mul_le_mul_left (pktBlowup H) hsum1
      rw [← Nat.mul_assoc] at hm
      rw [Nat.pow_add, Nat.pow_one]
      exact Nat.le_trans hth hm
where
  fsum_le {n : Nat} (H : Nat) :
      ∀ (fs : List (PKTFormula n)),
        fsum (pktToBForm.mapList H fs) ≤
          (pktBlowup H) ^ (PKTFormula.depth.maxDepth fs) * PKTFormula.size.sumSize fs
    | [] => by simp only [pktToBForm.mapList, fsum_nil, Nat.zero_le]
    | f :: fs => by
        have hf := size_pktToBForm_le H f
        have hfs := fsum_le H fs
        have hB_pos : 0 < pktBlowup H := Nat.lt_of_lt_of_le (by decide : 0 < 32) (le_pktBlowup H)
        have hp1 := Nat.pow_le_pow_right hB_pos
          (Nat.le_max_left f.depth (PKTFormula.depth.maxDepth fs))
        have hp2 := Nat.pow_le_pow_right hB_pos
          (Nat.le_max_right f.depth (PKTFormula.depth.maxDepth fs))
        have hm1 := Nat.mul_le_mul_right f.size hp1
        have hm2 := Nat.mul_le_mul_right (PKTFormula.size.sumSize fs) hp2
        simp only [pktToBForm.mapList, fsum_cons, PKTFormula.depth.maxDepth,
          PKTFormula.size.sumSize]
        rw [Nat.mul_add]
        exact Nat.add_le_add (Nat.le_trans hf hm1) (Nat.le_trans hfs hm2)

private theorem fsum_map_pktToBForm_le_of_depth {n : Nat} (H d : Nat) (fs : List (PKTFormula n))
    (hd : PKTFormula.depth.maxDepth fs ≤ d) :
    fsum (fs.map (pktToBForm H)) ≤ (pktBlowup H) ^ d * PKTFormula.size.sumSize fs := by
  rw [← pktToBForm_mapList_eq]
  have h1 := size_pktToBForm_le.fsum_le H fs
  have hB_pos : 0 < pktBlowup H := Nat.lt_of_lt_of_le (by decide : 0 < 32) (le_pktBlowup H)
  exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hB_pos hd))

/-! ### Part 3B: Simulating `PKTStep` in `BussFregePHP.Derives` & `frege_p_simulates_tc0_frege` -/

/-- Translate a `PKTSequent n` into an `AC0Sequent n` via `pktToBForm H` and `bseq`. -/
def pktSeqToBSeq {n : Nat} (H : Nat) (S : PKTSequent n) : AC0Sequent n :=
  bseq (S.lhs.map (pktToBForm H)) (S.rhs.map (pktToBForm H))

private theorem derives_mp_nil {n : Nat} {cnf : CNF n} {avail : List (AC0Sequent n)} {w : Nat}
    {Γ Δ : List (BForm (Fin n))} (A : BForm (Fin n)) {k₁ k₂ : Nat}
    (h₁ : Derives cnf avail w (bseq [] [A]) k₁)
    (h₂ : Derives cnf avail w (bseq (A :: Γ) Δ) k₂)
    (hw : fsum Γ + fsum (A :: Δ) + 1 ≤ w) :
    Derives cnf avail w (bseq Γ Δ) (k₁ + k₂ + 3) := by
  have h₁' : Derives cnf avail w (bseq Γ [A]) (k₁ + 1) :=
    Derives.struct h₁ (fun _ hx => by cases hx) (fun _ hx => hx)
      (by simp only [fsum_cons, fsum_nil] at hw ⊢; omega)
  exact (Derives.mp A h₁' h₂ hw).steps_le (by omega)

private theorem sim_frege_thZeroR {n : Nat} {cnf : CNF n} {avail : List (AC0Sequent n)}
    {H E_form w : Nat} (bs : List (BForm (Fin n))) (hbs : fsum bs ≤ E_form)
    (hw : widthReq H (2 * 78 ^ H * (E_form + 1)) ≤ w) :
    Derives cnf avail w (bseq [] [thBForm H 0 bs]) (bacSteps H) := by
  let E_bit := 2 * 78 ^ H * (E_form + 1)
  change widthReq H E_bit ≤ w at hw
  let C := countBits (pktLeaf bs) H 0
  have hC_len : C.length = H + 1 := countBits_length (pktLeaf bs) H 0
  have hC_sz : ∀ x ∈ C, x.size ≤ E_bit := pktLeaf_countSizeOK bs hbs H H (Nat.le_refl H) 0
  have eC : (varsFrom 0 (H + 1)).map (BForm.subst (atomσ C)) = C :=
    varsFrom_subst_eq (pre := []) (post := []) (by simp) rfl hC_len.symm
  refine bac (H := H) (E := E_bit) C [] [geF (varsFrom 0 (H + 1)) 0]
    rfl (by simp only [List.map_cons, List.map_nil, subst_geF, eC]; rfl)
    ?_ (by omega) hC_sz forall_mem_nil (forall_mem_one ?_) forall_mem_nil (forall_mem_one ?_)
    (by simp only [List.length_cons, List.length_nil]; omega) hw
  · intro vals _ _
    exact ⟨_, List.mem_singleton.mpr rfl, by rw [eval_geF]; exact decide_eq_true (Nat.zero_le _)⟩
  · exact size_geF_le _ 0 (tmpl_vars_size H 0 (H + 1)) (by rw [varsFrom_length]; omega)
  · exact size_geF_le C 0 hC_sz (by omega)

private theorem sim_frege_thEmptyL {n : Nat} {cnf : CNF n} {avail : List (AC0Sequent n)}
    {H E_form w : Nat} (k : Nat)
    (hw : widthReq H (2 * 78 ^ H * (E_form + 1)) ≤ w) :
    Derives cnf avail w (bseq [thBForm H (k + 1) []] [])
      (cstSteps (bacSteps H + 6) H + bacSteps H + 3) := by
  let E_bit := 2 * 78 ^ H * (E_form + 1)
  change widthReq H E_bit ≤ w at hw
  let C₀ : List (BForm (Fin n)) := countBits (pktLeaf []) H 0
  have hS₀ : CountSizeOK (pktLeaf ([] : List (BForm (Fin n)))) H E_bit :=
    pktLeaf_countSizeOK [] (Nat.zero_le E_form) H
  have hC_len : C₀.length = H + 1 := countBits_length _ H 0
  have hC_sz : ∀ x ∈ C₀, x.size ≤ E_bit := hS₀ H (Nat.le_refl H) 0
  have hW := le_widthReq H E_bit
  have h_zero := frege_count_const (cnf := cnf) (avail := avail) (w := w) (kL := 2)
    (pktLeaf ([] : List (BForm (Fin n)))) (fun _ => false) hS₀ hw H 0 (Nat.le_refl H)
    (fun i _ _ => ⟨fun hg => (by cases hg), fun _ => (by
      rw [pktLeaf_nil]
      exact Derives.falseL List.mem_cons_self
        (by simp only [fsum_cons, fsum_nil, BForm.size]; omega))⟩)
  rw [cntRange_false, show 2 + bacSteps H + 4 = bacSteps H + 6 by omega] at h_zero
  have eC : (varsFrom 0 (H + 1)).map (BForm.subst (atomσ C₀)) = C₀ :=
    varsFrom_subst_eq (pre := []) (post := []) (by simp) rfl hC_len.symm
  have h_eq_sz : (eqF C₀ 0).size ≤ ttSize H E_bit :=
    size_eqF_le C₀ 0 hC_sz (by omega)
  have h_ge_sz : (thBForm H (k + 1) ([] : List (BForm (Fin n)))).size ≤ ttSize H E_bit :=
    size_geF_le C₀ (k + 1) hC_sz (by omega)
  have h_contra : Derives cnf avail w (bseq [eqF C₀ 0, thBForm H (k + 1) []] []) (bacSteps H) := by
    refine bac (H := H) (E := E_bit) C₀
      [eqF (varsFrom 0 (H + 1)) 0, geF (varsFrom 0 (H + 1)) (k + 1)] []
      (by simp only [List.map_cons, List.map_nil, subst_eqF, subst_geF, eC]; rfl) rfl
      ?_ (by omega) hC_sz (forall_mem_two ?_ ?_) forall_mem_nil
      (forall_mem_two h_eq_sz h_ge_sz) forall_mem_nil
      (by simp only [List.length_cons, List.length_nil]; omega) hw
    · intro vals _ hΓ
      exfalso
      have h1 := hΓ _ List.mem_cons_self
      have h2 := hΓ _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
      rw [eval_eqF, decide_eq_true_eq] at h1
      rw [eval_geF, decide_eq_true_eq] at h2
      omega
    · exact size_eqF_le _ 0 (tmpl_vars_size H 0 (H + 1)) (by rw [varsFrom_length]; omega)
    · exact size_geF_le _ (k + 1) (tmpl_vars_size H 0 (H + 1)) (by rw [varsFrom_length]; omega)
  exact derives_mp_nil (eqF C₀ 0) h_zero h_contra (by simp only [fsum_cons, fsum_nil]; omega)

private theorem sim_frege_thCons_core {n : Nat} {cnf : CNF n} {avail : List (AC0Sequent n)}
    {H E_form w : Nat} (k : Nat) (b : BForm (Fin n)) (bs : List (BForm (Fin n)))
    (hlen : bs.length < 2 ^ H) (hbs : b.size + fsum bs ≤ E_form)
    (hw : widthReq H (2 * 78 ^ H * (E_form + 1)) ≤ w) :
    Derives cnf avail w (bseq [thBForm H (k + 1) (b :: bs)] [b, thBForm H (k + 1) bs])
        ((H + 2) * (bacSteps H + 3)) ∧
      Derives cnf avail w (bseq [thBForm H (k + 1) (b :: bs)] [thBForm H k bs])
        ((H + 2) * (bacSteps H + 3)) ∧
      Derives cnf avail w (bseq [b, thBForm H k bs] [thBForm H (k + 1) (b :: bs)])
        ((H + 2) * (bacSteps H + 3)) ∧
      Derives cnf avail w (bseq [thBForm H (k + 1) bs] [thBForm H (k + 1) (b :: bs)])
        ((H + 2) * (bacSteps H + 3)) ∧
      (∀ u, (thBForm H u bs).size ≤ ttSize H (2 * 78 ^ H * (E_form + 1))) ∧
      (∀ u, (thBForm H u (b :: bs)).size ≤ ttSize H (2 * 78 ^ H * (E_form + 1))) := by
  let E_bit := 2 * 78 ^ H * (E_form + 1)
  change widthReq H E_bit ≤ w at hw
  have hE1 : 1 ≤ E_bit := by
    dsimp only [E_bit]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (by omega)
  have hb_E : b.size ≤ E_bit := by
    have hp : 1 * (E_form + 1) ≤ 2 * 78 ^ H * (E_form + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
    dsimp only [E_bit]; omega
  have hS : CountSizeOK (pktLeaf bs) H E_bit := pktLeaf_countSizeOK bs (by omega) H
  have hS' : CountSizeOK (pktLeaf (b :: bs)) H E_bit :=
    pktLeaf_countSizeOK (b :: bs) (by simp only [fsum_cons]; omega) H
  let C := countBits (pktLeaf bs) H 0
  let C' := countBits (pktLeaf (b :: bs)) H 0
  have hC_len : C.length = H + 1 := countBits_length _ H 0
  have hC'_len : C'.length = H + 1 := countBits_length _ H 0
  have hC_sz : ∀ x ∈ C, x.size ≤ E_bit := hS H (Nat.le_refl H) 0
  have hC'_sz : ∀ x ∈ C', x.size ≤ E_bit := hS' H (Nat.le_refl H) 0
  have hW := le_widthReq H E_bit
  have hTT := le_ttSize H E_bit
  have h78 := le_tmpl H
  have h161 := le_tmplSize H
  have h_inc : Derives cnf avail w (bseq [] [relF (.cst false) b C C'])
      ((H + 1) * (bacSteps H + 2)) := by
    have h0 := frege_count_inc_single_bit (cnf := cnf) (avail := avail) (w := w)
      (pktLeaf bs) (pktLeaf (b :: bs)) bs.length hS hS' hw H 0 (Nat.le_refl H)
      (Nat.zero_le _) (by omega) (fun i _ _ hne => pktLeaf_cons_ne b bs hne)
    rw [pktLeaf_ge bs (Nat.le_refl _), pktLeaf_cons_at_len] at h0
    exact h0
  let atoms := b :: (C ++ C')
  have hatoms_len : atoms.length ≤ 3 * H + 5 := by
    dsimp only [atoms]; simp only [List.length_cons, List.length_append, hC_len, hC'_len]; omega
  have hatoms_sz : ∀ x ∈ atoms, x.size ≤ E_bit := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hb_E
    · rcases List.mem_append.mp hx' with h1 | h2
      · exact hC_sz x h1
      · exact hC'_sz x h2
  have eb : (BForm.var 0).subst (atomσ atoms) = b := rfl
  have eC : (varsFrom 1 (H + 1)).map (BForm.subst (atomσ atoms)) = C :=
    varsFrom_subst_eq (pre := [b]) (post := C')
      (by simp only [atoms, List.cons_append, List.nil_append]) rfl hC_len.symm
  have eC' : (varsFrom (H + 2) (H + 1)).map (BForm.subst (atomσ atoms)) = C' :=
    varsFrom_subst_eq (pre := b :: C) (post := [])
      (by simp only [atoms, List.append_nil, List.cons_append])
      (by simp only [List.length_cons, hC_len]) hC'_len.symm
  let relT : BForm Nat := relF (.cst false) (.var 0) (varsFrom 1 (H + 1)) (varsFrom (H + 2) (H + 1))
  have hrelT_sub : relT.subst (atomσ atoms) = relF (.cst false) b C C' := by
    dsimp only [relT]; rw [subst_relF, eb, eC, eC']; rfl
  have hrelT_sz : relT.size ≤ tmplSize H :=
    size_relF_le _ _ _ _ (by simp only [BForm.size]; omega) (by simp only [BForm.size]; omega)
      (tmpl_vars_size H _ _) (tmpl_vars_size H _ _)
      (by rw [varsFrom_length, varsFrom_length]; omega)
  have hrel_sz : (relF (.cst false) b C C').size ≤ ttSize H E_bit :=
    size_relF_le _ _ _ _ (by simp only [BForm.size]; omega) hb_E hC_sz hC'_sz (by omega)
  have hgeT_C : ∀ u, (geF (varsFrom 1 (H + 1)) u).size ≤ tmplSize H := fun u =>
    size_geF_le _ u (tmpl_vars_size H _ _) (by rw [varsFrom_length]; omega)
  have hgeT_C' : ∀ u, (geF (varsFrom (H + 2) (H + 1)) u).size ≤ tmplSize H := fun u =>
    size_geF_le _ u (tmpl_vars_size H _ _) (by rw [varsFrom_length]; omega)
  have hge_C : ∀ u, (thBForm H u bs).size ≤ ttSize H E_bit := fun u =>
    size_geF_le C u hC_sz (by omega)
  have hge_C' : ∀ u, (thBForm H u (b :: bs)).size ≤ ttSize H E_bit := fun u =>
    size_geF_le C' u hC'_sz (by omega)
  have hb_tt : b.size ≤ ttSize H E_bit := by omega
  have hvar0_tm : (BForm.var (0 : Nat)).size ≤ tmplSize H := by simp only [BForm.size]; omega
  have hstep_le : (H + 1) * (bacSteps H + 2) + bacSteps H + 3 ≤ (H + 2) * (bacSteps H + 3) := by
    have hm := Nat.mul_le_mul_left (H + 1) (show bacSteps H + 2 ≤ bacSteps H + 3 by omega)
    have hsucc : (H + 2) * (bacSteps H + 3) = (H + 1) * (bacSteps H + 3) + (bacSteps H + 3) := by
      rw [show H + 2 = (H + 1) + 1 by omega, Nat.succ_mul]
    rw [hsucc]; omega
  have hL1 : Derives cnf avail w
      (bseq [relF (.cst false) b C C', thBForm H (k + 1) (b :: bs)] [b, thBForm H (k + 1) bs])
      (bacSteps H) := by
    refine bac (H := H) (E := E_bit) atoms
      [relT, geF (varsFrom (H + 2) (H + 1)) (k + 1)]
      [.var 0, geF (varsFrom 1 (H + 1)) (k + 1)]
      (by simp only [List.map_cons, List.map_nil, hrelT_sub, subst_geF, eC']; rfl)
      (by simp only [List.map_cons, List.map_nil, eb, subst_geF, eC]; rfl)
      ?_ hatoms_len hatoms_sz (forall_mem_two hrelT_sz (hgeT_C' (k + 1)))
      (forall_mem_two hvar0_tm (hgeT_C (k + 1)))
      (forall_mem_two hrel_sz (hge_C' (k + 1))) (forall_mem_two hb_tt (hge_C (k + 1)))
      (by simp only [List.length_cons, List.length_nil]; omega) hw
    intro vals _ hΓ
    have hr := hΓ _ List.mem_cons_self
    have hg := hΓ _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    dsimp only [relT] at hr
    rw [eval_relF, decide_eq_true_eq] at hr
    rw [eval_geF, decide_eq_true_eq] at hg
    cases hb0 : asg vals 0 with
    | true => exact ⟨_, List.mem_cons_self, hb0⟩
    | false =>
        refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), ?_⟩
        rw [eval_geF, decide_eq_true_eq]
        simp only [BForm.eval, Bool.toNat_false] at hr
        rw [hb0, Bool.toNat_false] at hr
        omega
  have hL2 : Derives cnf avail w
      (bseq [relF (.cst false) b C C', thBForm H (k + 1) (b :: bs)] [thBForm H k bs])
      (bacSteps H) := by
    refine bac (H := H) (E := E_bit) atoms
      [relT, geF (varsFrom (H + 2) (H + 1)) (k + 1)] [geF (varsFrom 1 (H + 1)) k]
      (by simp only [List.map_cons, List.map_nil, hrelT_sub, subst_geF, eC']; rfl)
      (by simp only [List.map_cons, List.map_nil, subst_geF, eC]; rfl)
      ?_ hatoms_len hatoms_sz (forall_mem_two hrelT_sz (hgeT_C' (k + 1)))
      (forall_mem_one (hgeT_C k))
      (forall_mem_two hrel_sz (hge_C' (k + 1))) (forall_mem_one (hge_C k))
      (by simp only [List.length_cons, List.length_nil]; omega) hw
    intro vals _ hΓ
    have hr := hΓ _ List.mem_cons_self
    have hg := hΓ _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    dsimp only [relT] at hr
    rw [eval_relF, decide_eq_true_eq] at hr
    rw [eval_geF, decide_eq_true_eq] at hg
    refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
    rw [eval_geF, decide_eq_true_eq]
    have hb_le := Bool.toNat_le (asg vals 0)
    simp only [BForm.eval, Bool.toNat_false] at hr
    omega
  have hR1 : Derives cnf avail w
      (bseq [relF (.cst false) b C C', b, thBForm H k bs] [thBForm H (k + 1) (b :: bs)])
      (bacSteps H) := by
    refine bac (H := H) (E := E_bit) atoms
      [relT, .var 0, geF (varsFrom 1 (H + 1)) k] [geF (varsFrom (H + 2) (H + 1)) (k + 1)]
      (by simp only [List.map_cons, List.map_nil, hrelT_sub, eb, subst_geF, eC]; rfl)
      (by simp only [List.map_cons, List.map_nil, subst_geF, eC']; rfl)
      ?_ hatoms_len hatoms_sz (forall_mem_three hrelT_sz hvar0_tm (hgeT_C k))
      (forall_mem_one (hgeT_C' (k + 1)))
      (forall_mem_three hrel_sz hb_tt (hge_C k)) (forall_mem_one (hge_C' (k + 1)))
      (by simp only [List.length_cons, List.length_nil]; omega) hw
    intro vals _ hΓ
    have hr := hΓ _ List.mem_cons_self
    have hb0 : asg vals 0 = true := hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hg := hΓ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
    dsimp only [relT] at hr
    rw [eval_relF, decide_eq_true_eq] at hr
    rw [eval_geF, decide_eq_true_eq] at hg
    refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
    rw [eval_geF, decide_eq_true_eq]
    simp only [BForm.eval, Bool.toNat_false] at hr
    rw [hb0, Bool.toNat_true] at hr
    omega
  have hR2 : Derives cnf avail w
      (bseq [relF (.cst false) b C C', thBForm H (k + 1) bs] [thBForm H (k + 1) (b :: bs)])
      (bacSteps H) := by
    refine bac (H := H) (E := E_bit) atoms
      [relT, geF (varsFrom 1 (H + 1)) (k + 1)] [geF (varsFrom (H + 2) (H + 1)) (k + 1)]
      (by simp only [List.map_cons, List.map_nil, hrelT_sub, subst_geF, eC]; rfl)
      (by simp only [List.map_cons, List.map_nil, subst_geF, eC']; rfl)
      ?_ hatoms_len hatoms_sz (forall_mem_two hrelT_sz (hgeT_C (k + 1)))
      (forall_mem_one (hgeT_C' (k + 1)))
      (forall_mem_two hrel_sz (hge_C (k + 1))) (forall_mem_one (hge_C' (k + 1)))
      (by simp only [List.length_cons, List.length_nil]; omega) hw
    intro vals _ hΓ
    have hr := hΓ _ List.mem_cons_self
    have hg := hΓ _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
    dsimp only [relT] at hr
    rw [eval_relF, decide_eq_true_eq] at hr
    rw [eval_geF, decide_eq_true_eq] at hg
    refine ⟨_, List.mem_singleton.mpr rfl, ?_⟩
    rw [eval_geF, decide_eq_true_eq]
    simp only [BForm.eval, Bool.toNat_false] at hr
    omega
  have hsz_t1 := hge_C (k + 1)
  have hsz_t0 := hge_C k
  have hsz_t' := hge_C' (k + 1)
  refine ⟨?_, ?_, ?_, ?_, hge_C, hge_C'⟩
  · exact (derives_mp_nil _ h_inc hL1 (by simp only [fsum_cons, fsum_nil]; omega)).steps_le hstep_le
  · exact (derives_mp_nil _ h_inc hL2 (by simp only [fsum_cons, fsum_nil]; omega)).steps_le hstep_le
  · exact (derives_mp_nil _ h_inc hR1 (by simp only [fsum_cons, fsum_nil]; omega)).steps_le hstep_le
  · exact (derives_mp_nil _ h_inc hR2 (by simp only [fsum_cons, fsum_nil]; omega)).steps_le hstep_le

private theorem sim_frege_thConsL {n : Nat} {cnf : CNF n} {avail : List (AC0Sequent n)}
    {H E_form w : Nat} (k : Nat) (b : BForm (Fin n)) (bs Γ' Δ' : List (BForm (Fin n)))
    (hlen : bs.length < 2 ^ H) (hbs : b.size + fsum bs + fsum Γ' + fsum Δ' ≤ E_form)
    (hav1 : bseq (b :: thBForm H k bs :: Γ') Δ' ∈ avail)
    (hav2 : bseq (thBForm H (k + 1) bs :: Γ') Δ' ∈ avail)
    (hw : widthReq H (2 * 78 ^ H * (E_form + 1)) + 12 * E_form + 64 ≤ w) :
    Derives cnf avail w (bseq (thBForm H (k + 1) (b :: bs) :: Γ') Δ')
      (2 * ((H + 2) * (bacSteps H + 3)) + 10) := by
  let E_bit := 2 * 78 ^ H * (E_form + 1)
  change widthReq H E_bit + 12 * E_form + 64 ≤ w at hw
  have hW := le_widthReq H E_bit
  obtain ⟨cL1, cL2, _, _, hge_C, hge_C'⟩ := sim_frege_thCons_core (cnf := cnf) (avail := avail)
    (H := H) (E_form := E_form) (w := w) k b bs hlen (by omega) (by dsimp only [E_bit] at hw; omega)
  let T₀ := thBForm H k bs
  let T₁ := thBForm H (k + 1) bs
  let T' := thBForm H (k + 1) (b :: bs)
  have hT₀ : T₀.size ≤ ttSize H E_bit := hge_C k
  have hT₁ : T₁.size ≤ ttSize H E_bit := hge_C (k + 1)
  have hT' : T'.size ≤ ttSize H E_bit := hge_C' (k + 1)
  have p₁ : Derives cnf avail w (bseq (b :: T₀ :: Γ') Δ') 0 := DerivesL.of_avail (forall_mem_one hav1)
  have p₂ : Derives cnf avail w (bseq (T₁ :: Γ') Δ') 0 := DerivesL.of_avail (forall_mem_one hav2)
  have wL2 : Derives cnf avail w (bseq (b :: T' :: Γ') (T₀ :: Δ')) _ :=
    Derives.struct cL2
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
      (by simp only [fsum_cons]; omega)
  have wp₁ : Derives cnf avail w (bseq (T₀ :: b :: T' :: Γ') Δ') 1 :=
    Derives.struct p₁
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'')))
      (fun _ hx => hx) (by simp only [fsum_cons]; omega)
  have u₁ := Derives.cut T₀ wL2 wp₁ (by simp only [fsum_cons]; omega)
  have wL1 : Derives cnf avail w (bseq (T' :: Γ') (T₁ :: b :: Δ')) _ :=
    Derives.struct cL1
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
      (by simp only [fsum_cons]; omega)
  have wp₂ : Derives cnf avail w (bseq (T₁ :: T' :: Γ') (b :: Δ')) 1 :=
    Derives.struct p₂
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'))
      (fun x hx => List.mem_cons_of_mem _ hx) (by simp only [fsum_cons]; omega)
  have u₂ := Derives.cut T₁ wL1 wp₂ (by simp only [fsum_cons]; omega)
  exact (Derives.cut b u₂ u₁ (by simp only [fsum_cons]; omega)).steps_le (by omega)

private theorem sim_frege_thConsR {n : Nat} {cnf : CNF n} {avail : List (AC0Sequent n)}
    {H E_form w : Nat} (k : Nat) (b : BForm (Fin n)) (bs Γ' Δ' : List (BForm (Fin n)))
    (hlen : bs.length < 2 ^ H) (hbs : b.size + fsum bs + fsum Γ' + fsum Δ' ≤ E_form)
    (hav1 : bseq Γ' (thBForm H k bs :: Δ') ∈ avail)
    (hav2 : bseq Γ' (b :: thBForm H (k + 1) bs :: Δ') ∈ avail)
    (hw : widthReq H (2 * 78 ^ H * (E_form + 1)) + 12 * E_form + 64 ≤ w) :
    Derives cnf avail w (bseq Γ' (thBForm H (k + 1) (b :: bs) :: Δ'))
      (2 * ((H + 2) * (bacSteps H + 3)) + 10) := by
  let E_bit := 2 * 78 ^ H * (E_form + 1)
  change widthReq H E_bit + 12 * E_form + 64 ≤ w at hw
  have hW := le_widthReq H E_bit
  obtain ⟨_, _, cR1, cR2, hge_C, hge_C'⟩ := sim_frege_thCons_core (cnf := cnf) (avail := avail)
    (H := H) (E_form := E_form) (w := w) k b bs hlen (by omega) (by dsimp only [E_bit] at hw; omega)
  let T₀ := thBForm H k bs
  let T₁ := thBForm H (k + 1) bs
  let T' := thBForm H (k + 1) (b :: bs)
  have hT₀ : T₀.size ≤ ttSize H E_bit := hge_C k
  have hT₁ : T₁.size ≤ ttSize H E_bit := hge_C (k + 1)
  have hT' : T'.size ≤ ttSize H E_bit := hge_C' (k + 1)
  have p₁ : Derives cnf avail w (bseq Γ' (T₀ :: Δ')) 0 := DerivesL.of_avail (forall_mem_one hav1)
  have p₂ : Derives cnf avail w (bseq Γ' (b :: T₁ :: Δ')) 0 := DerivesL.of_avail (forall_mem_one hav2)
  have wp₂ : Derives cnf avail w (bseq Γ' (T₁ :: b :: T' :: Δ')) 1 :=
    Derives.struct p₂ (fun _ hx => hx)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp hx' with rfl | hx''
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'')))
      (by simp only [fsum_cons]; omega)
  have wR2 : Derives cnf avail w (bseq (T₁ :: Γ') (b :: T' :: Δ')) _ :=
    Derives.struct cR2
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
      (fun x hx => by
        rw [List.mem_singleton.mp hx]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (by simp only [fsum_cons]; omega)
  have v₁ := Derives.cut T₁ wp₂ wR2 (by simp only [fsum_cons]; omega)
  have wp₁ : Derives cnf avail w (bseq (b :: Γ') (T₀ :: T' :: Δ')) 1 :=
    Derives.struct p₁ (fun x hx => List.mem_cons_of_mem _ hx)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'))
      (by simp only [fsum_cons]; omega)
  have wR1 : Derives cnf avail w (bseq (T₀ :: b :: Γ') (T' :: Δ')) _ :=
    Derives.struct cR1
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
      (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
      (by simp only [fsum_cons]; omega)
  have v₂ := Derives.cut T₀ wp₁ wR1 (by simp only [fsum_cons]; omega)
  exact (Derives.cut b v₁ v₂ (by simp only [fsum_cons]; omega)).steps_le (by omega)

private def pktFregeEForm (H d S : Nat) : Nat :=
  (pktBlowup H) ^ d * S

private def pktFregeEBit (H d S : Nat) : Nat :=
  2 * 78 ^ H * (pktFregeEForm H d S + 1)

private def pktFregeWidth (H d S : Nat) : Nat :=
  widthReq H (pktFregeEBit H d S) + 12 * pktFregeEForm H d S + 64

private def pktFregeStepCost (H S : Nat) : Nat :=
  2 ^ (H + 2) * (bacSteps H + 6) + 4 * (H + 2) * (bacSteps H + 4) + 8 * S + 16

private theorem zip_mem_of_all {α β : Type} [DecidableEq β] {prev : List β} {idxs : List Nat}
    {fs : List α} (mk : α → β)
    (hv : (decide (idxs.length = fs.length) &&
      (idxs.zip fs).all fun p => decide (prev[p.1]? = some (mk p.2))) = true) :
    ∀ f ∈ fs, mk f ∈ prev := by
  rw [Bool.and_eq_true] at hv
  have hlen : idxs.length = fs.length := of_decide_eq_true hv.1
  have hzip := List.all_eq_true.mp hv.2
  intro f hf
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hf
  have hz : (idxs[k]'(by omega), fs[k]'hk) ∈ idxs.zip fs := by
    rw [List.mem_iff_getElem]
    exact ⟨k, by simp [hlen, hk], by simp⟩
  exact List.mem_of_getElem? (of_decide_eq_true (hzip _ hz))

private theorem list_sub_bounds {n : Nat} (H d S_max : Nat) (fs : List (PKTFormula n))
    (hd : 1 + PKTFormula.depth.maxDepth fs ≤ d)
    (hsz : 1 + PKTFormula.size.sumSize fs ≤ S_max) :
    fsum (fs.map (pktToBForm H)) ≤ pktFregeEForm H d S_max ∧
      (fs.map (pktToBForm H)).length ≤ S_max := by
  refine ⟨Nat.le_trans (fsum_map_pktToBForm_le_of_depth H d fs (by omega))
    (Nat.mul_le_mul_left _ (by omega)), ?_⟩
  rw [List.length_map]
  exact Nat.le_trans (PKTFormula.length_le_sumSize fs) (by omega)

private theorem thCons_sub_bounds {n : Nat} {H d S_max : Nat} (hSH : S_max ≤ 2 ^ H)
    (φ : PKTFormula n) (fs Γ Δ : List (PKTFormula n))
    (hd_main : 1 + max φ.depth (PKTFormula.depth.maxDepth fs) ≤ d)
    (hd_Γ : PKTFormula.depth.maxDepth Γ ≤ d)
    (hd_Δ : PKTFormula.depth.maxDepth Δ ≤ d)
    (hsz : 1 + (φ.size + PKTFormula.size.sumSize fs) +
      PKTFormula.size.sumSize Γ + PKTFormula.size.sumSize Δ + 1 ≤ S_max) :
    (fs.map (pktToBForm H)).length < 2 ^ H ∧
      (pktToBForm H φ).size + fsum (fs.map (pktToBForm H)) +
        fsum (Γ.map (pktToBForm H)) + fsum (Δ.map (pktToBForm H)) ≤
        pktFregeEForm H d S_max := by
  have hφ_pos := φ.size_pos
  have hd_φ : φ.depth ≤ d :=
    Nat.le_trans (Nat.le_max_left φ.depth (PKTFormula.depth.maxDepth fs)) (by omega)
  have hd_fs : PKTFormula.depth.maxDepth fs ≤ d :=
    Nat.le_trans (Nat.le_max_right φ.depth (PKTFormula.depth.maxDepth fs)) (by omega)
  have hB_pos : 0 < pktBlowup H := Nat.lt_of_lt_of_le (by decide : 0 < 32) (le_pktBlowup H)
  have hφ_sz : (pktToBForm H φ).size ≤ (pktBlowup H) ^ d * φ.size :=
    Nat.le_trans (size_pktToBForm_le H φ)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hB_pos hd_φ))
  have hfs_sz := fsum_map_pktToBForm_le_of_depth H d fs hd_fs
  have hΓ_sz := fsum_map_pktToBForm_le_of_depth H d Γ hd_Γ
  have hΔ_sz := fsum_map_pktToBForm_le_of_depth H d Δ hd_Δ
  have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hφ_sz hfs_sz) hΓ_sz) hΔ_sz
  rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add] at hsum
  refine ⟨by rw [List.length_map]; have := PKTFormula.length_le_sumSize fs; omega,
    Nat.le_trans hsum (Nat.mul_le_mul_left _ (by omega))⟩

private theorem sim_pktStep_frege {n : Nat} {cnf : CNF n} {prev : List (PKTSequent n)}
    {H d S_max : Nat} (hSH : S_max ≤ 2 ^ H)
    (_hprev : ∀ T ∈ prev, T.depth ≤ d ∧ T.size ≤ S_max)
    (s : PKTStep n) (hv : s.isValid cnf prev = true)
    (hs_d : s.sequent.depth ≤ d) (hs_sz : s.sequent.size ≤ S_max) :
    Derives cnf (prev.map (pktSeqToBSeq H)) (pktFregeWidth H d S_max)
      (pktSeqToBSeq H s.sequent) (pktFregeStepCost H S_max) := by
  let avail := prev.map (pktSeqToBSeq H)
  let E_form := pktFregeEForm H d S_max
  let w := pktFregeWidth H d S_max
  let K := pktFregeStepCost H S_max
  have hB_pos : 1 ≤ (pktBlowup H) ^ d :=
    Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 32) (le_pktBlowup H))
  have hS_le_Ef : S_max ≤ E_form := by
    dsimp only [E_form, pktFregeEForm]
    exact Nat.le_trans (by omega : S_max ≤ 1 * S_max) (Nat.mul_le_mul_right S_max hB_pos)
  have hw_req : widthReq H (2 * 78 ^ H * (E_form + 1)) ≤ w := by
    dsimp only [w, pktFregeWidth, pktFregeEBit, E_form]; omega
  have hw_full : widthReq H (2 * 78 ^ H * (E_form + 1)) + 12 * E_form + 64 ≤ w :=
    Nat.le_refl w
  have hth_cost : 2 * ((H + 2) * (bacSteps H + 3)) + 10 ≤ K := by
    dsimp only [K, pktFregeStepCost]
    have h1 : (H + 2) * (bacSteps H + 3) ≤ (H + 2) * (bacSteps H + 4) :=
      Nat.mul_le_mul_left (H + 2) (by omega)
    have h2 : 2 * ((H + 2) * (bacSteps H + 4)) ≤ 4 * (H + 2) * (bacSteps H + 4) := by
      rw [Nat.mul_assoc 4]
      exact Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)
    omega
  have hseq_fsum : ∀ T : PKTSequent n, T.depth ≤ d → T.size ≤ S_max →
      fsum (T.lhs.map (pktToBForm H)) + fsum (T.rhs.map (pktToBForm H)) ≤ E_form := by
    intro T hTd hTs
    simp only [PKTSequent.depth, Nat.max_le] at hTd
    simp only [PKTSequent.size] at hTs
    have hl := fsum_map_pktToBForm_le_of_depth H d T.lhs hTd.1
    have hr := fsum_map_pktToBForm_le_of_depth H d T.rhs hTd.2
    have hsum := Nat.add_le_add hl hr
    rw [← Nat.mul_add] at hsum
    exact Nat.le_trans hsum (Nat.mul_le_mul_left _ (by omega))
  have h_concl := hseq_fsum s.sequent hs_d hs_sz
  cases s with
  | ax φ =>
      dsimp only [PKTStep.sequent, pktSeqToBSeq] at h_concl ⊢
      simp only [List.map_cons, List.map_nil, fsum_cons, fsum_nil] at h_concl ⊢
      exact (Derives.axRaw (pktToBForm H φ) (by dsimp only [w, pktFregeWidth]; omega)).steps_le
        (by dsimp only [K, pktFregeStepCost]; omega)
  | hyp c =>
      have hc : c ∈ cnf := of_decide_eq_true hv
      dsimp only [PKTStep.sequent, clauseToPKT] at hs_sz
      simp only [PKTSequent.size, PKTFormula.size, PKTFormula.size.sumSize] at hs_sz
      have hcl_len : c.length ≤ S_max := by
        have hl := PKTFormula.length_le_sumSize (c.map litToPKT)
        rw [List.length_map] at hl; omega
      have hmap_eq : (c.map litToPKT).map (pktToBForm H) = c.map litB := by
        rw [List.map_map]
        exact List.map_congr_left fun l _ => pktToBForm_litToPKT H l
      have hfsum_cl : fsum (c.map litB) ≤ 2 * S_max := by
        have hf := fsum_le_length_mul (E := 2) (c.map litB) (fun x hx => by
          obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx
          exact litB_size_le l)
        rw [List.length_map] at hf; omega
      have hcl_drv := Derives.clause (avail := avail) (w := w) hc
        (by dsimp only [w, pktFregeWidth]; omega)
      have hfold := derives_foldOr_of_rhs (c.map litB) []
        (by simpa only [List.append_nil] using hcl_drv)
        (by simp only [fsum_nil]; dsimp only [w, pktFregeWidth]; omega)
      rw [List.length_map] at hfold
      dsimp only [PKTStep.sequent, pktSeqToBSeq, clauseToPKT]
      simp only [List.map_nil, List.map_cons, pktToBForm, pktToBForm_mapList_eq, hmap_eq]
      exact hfold.steps_le (by dsimp only [K, pktFregeStepCost]; omega)
  | constFalseL =>
      dsimp only [PKTStep.sequent, pktSeqToBSeq]
      simp only [List.map_cons, List.map_nil, pktToBForm]
      exact (Derives.falseL List.mem_cons_self
        (by simp only [fsum_cons, fsum_nil, BForm.size]; dsimp only [w, pktFregeWidth]; omega)).steps_le
        (by dsimp only [K, pktFregeStepCost]; omega)
  | constTrueR =>
      dsimp only [PKTStep.sequent, pktSeqToBSeq]
      simp only [List.map_cons, List.map_nil, pktToBForm]
      exact (Derives.trueR List.mem_cons_self
        (by simp only [fsum_cons, fsum_nil, BForm.size]; dsimp only [w, pktFregeWidth]; omega)).steps_le
        (by dsimp only [K, pktFregeStepCost]; omega)
  | struct i Γ' Δ' =>
      dsimp only [PKTStep.isValid] at hv
      cases hi : prev[i]? with
      | none => simp [hi] at hv
      | some T =>
          simp only [hi, Bool.and_eq_true] at hv
          have hL := (listSubsetBool_eq_true_iff T.lhs Γ').mp hv.1
          have hR := (listSubsetBool_eq_true_iff T.rhs Δ').mp hv.2
          have hmem : pktSeqToBSeq H T ∈ avail :=
            List.mem_map_of_mem (List.mem_of_getElem? hi)
          have h0 : Derives cnf avail w (pktSeqToBSeq H T) 0 :=
            DerivesL.of_avail (forall_mem_one hmem)
          dsimp only [PKTStep.sequent] at h_concl ⊢
          exact (Derives.struct h0
            (fun x hx => by
              obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hx
              exact List.mem_map_of_mem (hL φ hφ))
            (fun x hx => by
              obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hx
              exact List.mem_map_of_mem (hR φ hφ))
            (by dsimp only [w, pktFregeWidth]; omega)).steps_le
            (by dsimp only [K, pktFregeStepCost]; omega)
  | cut i j φ Γ Δ =>
      dsimp only [PKTStep.isValid] at hv
      rw [Bool.and_eq_true] at hv
      have h1 : Derives cnf avail w (pktSeqToBSeq H ⟨Γ, φ :: Δ⟩) 0 :=
        DerivesL.of_avail (forall_mem_one (List.mem_map_of_mem (List.mem_of_getElem? (of_decide_eq_true hv.1))))
      have h2 : Derives cnf avail w (pktSeqToBSeq H ⟨φ :: Γ, Δ⟩) 0 :=
        DerivesL.of_avail (forall_mem_one (List.mem_map_of_mem (List.mem_of_getElem? (of_decide_eq_true hv.2))))
      dsimp only [PKTStep.sequent, pktSeqToBSeq, List.map_cons] at h1 h2 h_concl ⊢
      exact (Derives.cut (pktToBForm H φ) h1 h2
        (by dsimp only [w, pktFregeWidth]; omega)).steps_le
        (by dsimp only [K, pktFregeStepCost]; omega)
  | negL i φ Γ Δ =>
      have h1 : Derives cnf avail w (pktSeqToBSeq H ⟨Γ, φ :: Δ⟩) 0 :=
        DerivesL.of_avail (forall_mem_one (List.mem_map_of_mem (List.mem_of_getElem? (of_decide_eq_true hv))))
      dsimp only [PKTStep.sequent, pktSeqToBSeq] at h1 h_concl ⊢
      simp only [List.map_cons, pktToBForm] at h1 h_concl ⊢
      exact (Derives.negL (pktToBForm H φ) h1
        (by dsimp only [w, pktFregeWidth]; omega)).steps_le
        (by dsimp only [K, pktFregeStepCost]; omega)
  | negR i φ Γ Δ =>
      have h1 : Derives cnf avail w (pktSeqToBSeq H ⟨φ :: Γ, Δ⟩) 0 :=
        DerivesL.of_avail (forall_mem_one (List.mem_map_of_mem (List.mem_of_getElem? (of_decide_eq_true hv))))
      dsimp only [PKTStep.sequent, pktSeqToBSeq] at h1 h_concl ⊢
      simp only [List.map_cons, pktToBForm] at h1 h_concl ⊢
      exact (Derives.negR (pktToBForm H φ) h1
        (by dsimp only [w, pktFregeWidth]; omega)).steps_le
        (by dsimp only [K, pktFregeStepCost]; omega)
  | andL i k fs Γ Δ =>
      dsimp only [PKTStep.isValid] at hv
      rw [Bool.and_eq_true] at hv
      have hk : k < fs.length := of_decide_eq_true hv.1
      have h1 : Derives cnf avail w (pktSeqToBSeq H ⟨fs.getD k (.const false) :: Γ, Δ⟩) 0 :=
        DerivesL.of_avail (forall_mem_one (List.mem_map_of_mem (List.mem_of_getElem? (of_decide_eq_true hv.2))))
      have hmem_bs : pktToBForm H (fs.getD k (.const false)) ∈ fs.map (pktToBForm H) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
        exact List.mem_map_of_mem (List.getElem_mem hk)
      dsimp only [PKTStep.sequent] at hs_d hs_sz h_concl ⊢
      simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth, Nat.max_le] at hs_d
      simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size] at hs_sz
      obtain ⟨hfs_Ef, hlen_S⟩ := list_sub_bounds H d S_max fs hs_d.1.1 (by omega)
      dsimp only [pktSeqToBSeq] at h1 ⊢
      simp only [List.map_cons] at h1
      simp only [List.map_cons, pktToBForm, pktToBForm_mapList_eq, fsum_cons] at h_concl ⊢
      exact (derives_foldAnd_proj (fs.map (pktToBForm H)) hmem_bs h1
        (by dsimp only [w, pktFregeWidth, E_form] at *; omega)).steps_le
        (by dsimp only [K, pktFregeStepCost]; omega)
  | andR idxs fs Γ Δ =>
      dsimp only [PKTStep.isValid] at hv
      have hmem := zip_mem_of_all (fun f => (⟨Γ, f :: Δ⟩ : PKTSequent n)) hv
      have hav_bs : ∀ x ∈ fs.map (pktToBForm H),
          bseq (Γ.map (pktToBForm H)) (x :: Δ.map (pktToBForm H)) ∈ avail := by
        intro x hx
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
        exact List.mem_map_of_mem (f := pktSeqToBSeq H) (hmem f hf)
      dsimp only [PKTStep.sequent] at hs_d hs_sz h_concl ⊢
      simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth, Nat.max_le] at hs_d
      simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size] at hs_sz
      obtain ⟨hfs_Ef, hlen_S⟩ := list_sub_bounds H d S_max fs hs_d.2.1 (by omega)
      dsimp only [pktSeqToBSeq] at h_concl ⊢
      simp only [List.map_cons, pktToBForm, pktToBForm_mapList_eq, fsum_cons] at h_concl ⊢
      exact (derives_foldAndR (fs.map (pktToBForm H)) hav_bs
        (by dsimp only [w, pktFregeWidth, E_form] at *; omega)).steps_le
        (by dsimp only [K, pktFregeStepCost]; omega)
  | orL idxs fs Γ Δ =>
      dsimp only [PKTStep.isValid] at hv
      have hmem := zip_mem_of_all (fun f => (⟨f :: Γ, Δ⟩ : PKTSequent n)) hv
      have hav_bs : ∀ x ∈ fs.map (pktToBForm H),
          bseq (x :: Γ.map (pktToBForm H)) (Δ.map (pktToBForm H)) ∈ avail := by
        intro x hx
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
        exact List.mem_map_of_mem (f := pktSeqToBSeq H) (hmem f hf)
      dsimp only [PKTStep.sequent] at hs_d hs_sz h_concl ⊢
      simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth, Nat.max_le] at hs_d
      simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size] at hs_sz
      obtain ⟨hfs_Ef, hlen_S⟩ := list_sub_bounds H d S_max fs hs_d.1.1 (by omega)
      dsimp only [pktSeqToBSeq] at h_concl ⊢
      simp only [List.map_cons, pktToBForm, pktToBForm_mapList_eq, fsum_cons] at h_concl ⊢
      exact (derives_foldOrL (fs.map (pktToBForm H)) hav_bs
        (by dsimp only [w, pktFregeWidth, E_form] at *; omega)).steps_le
        (by dsimp only [K, pktFregeStepCost]; omega)
  | orR i k fs Γ Δ =>
      dsimp only [PKTStep.isValid] at hv
      rw [Bool.and_eq_true] at hv
      have hk : k < fs.length := of_decide_eq_true hv.1
      have h1 : Derives cnf avail w (pktSeqToBSeq H ⟨Γ, fs.getD k (.const false) :: Δ⟩) 0 :=
        DerivesL.of_avail (forall_mem_one (List.mem_map_of_mem (List.mem_of_getElem? (of_decide_eq_true hv.2))))
      have hmem_bs : pktToBForm H (fs.getD k (.const false)) ∈ fs.map (pktToBForm H) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
        exact List.mem_map_of_mem (List.getElem_mem hk)
      dsimp only [PKTStep.sequent] at hs_d hs_sz h_concl ⊢
      simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth, Nat.max_le] at hs_d
      simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size] at hs_sz
      obtain ⟨hfs_Ef, hlen_S⟩ := list_sub_bounds H d S_max fs hs_d.2.1 (by omega)
      dsimp only [pktSeqToBSeq] at h1 ⊢
      simp only [List.map_cons] at h1
      simp only [List.map_cons, pktToBForm, pktToBForm_mapList_eq, fsum_cons] at h_concl ⊢
      exact (derives_foldOr_inj (fs.map (pktToBForm H)) hmem_bs h1
        (by dsimp only [w, pktFregeWidth, E_form] at *; omega)).steps_le
        (by dsimp only [K, pktFregeStepCost]; omega)
  | thZeroR fs =>
      dsimp only [PKTStep.sequent] at hs_d hs_sz ⊢
      simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth, Nat.max_le] at hs_d
      simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size] at hs_sz
      obtain ⟨hfs_Ef, _⟩ := list_sub_bounds H d S_max fs hs_d.2.1 (by omega)
      dsimp only [pktSeqToBSeq]
      simp only [List.map_nil, List.map_cons, pktToBForm, pktToBForm_mapList_eq]
      have hbac_le : bacSteps H ≤ K := by
        have h1 : 1 * (bacSteps H + 6) ≤ 2 ^ (H + 2) * (bacSteps H + 6) :=
          Nat.mul_le_mul_right _ (Nat.pow_pos (by decide))
        dsimp only [K, pktFregeStepCost]; omega
      exact (sim_frege_thZeroR (fs.map (pktToBForm H)) hfs_Ef hw_req).steps_le hbac_le
  | thEmptyL k =>
      dsimp only [PKTStep.sequent, pktSeqToBSeq]
      simp only [List.map_cons, List.map_nil, pktToBForm, pktToBForm.mapList]
      have hcst := cstSteps_le (bacSteps H + 6) H
      have hpow_add : 2 ^ (H + 2) * (bacSteps H + 6) = 2 * (2 ^ (H + 1) * (bacSteps H + 6)) := by
        rw [show H + 2 = (H + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm (2 ^ (H + 1)) 2,
          Nat.mul_assoc]
      have hpos_p : bacSteps H + 6 ≤ 2 ^ (H + 1) * (bacSteps H + 6) :=
        Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
      exact (sim_frege_thEmptyL (E_form := E_form) k hw_req).steps_le
        (by dsimp only [K, pktFregeStepCost]; omega)
  | thConsL i j k φ fs Γ Δ =>
      dsimp only [PKTStep.isValid] at hv
      rw [Bool.and_eq_true] at hv
      have hm1 := List.mem_map_of_mem (f := pktSeqToBSeq H) (List.mem_of_getElem? (of_decide_eq_true hv.1))
      have hm2 := List.mem_map_of_mem (f := pktSeqToBSeq H) (List.mem_of_getElem? (of_decide_eq_true hv.2))
      simp only [pktSeqToBSeq, List.map_cons, pktToBForm, pktToBForm_mapList_eq] at hm1 hm2
      dsimp only [PKTStep.sequent] at hs_d hs_sz ⊢
      simp only [PKTSequent.depth, PKTFormula.depth, PKTFormula.depth.maxDepth, Nat.max_le] at hs_d
      simp only [PKTSequent.size, PKTFormula.size, PKTFormula.size.sumSize] at hs_sz
      obtain ⟨hfs_len, htot_Ef⟩ :=
        thCons_sub_bounds hSH φ fs Γ Δ hs_d.1.1 hs_d.1.2 hs_d.2 (by omega)
      dsimp only [pktSeqToBSeq]
      simp only [List.map_cons, pktToBForm, pktToBForm_mapList_eq]
      exact (sim_frege_thConsL k (pktToBForm H φ) (fs.map (pktToBForm H))
        (Γ.map (pktToBForm H)) (Δ.map (pktToBForm H)) hfs_len htot_Ef hm1 hm2 hw_full).steps_le
        hth_cost
  | thConsR i j k φ fs Γ Δ =>
      dsimp only [PKTStep.isValid] at hv
      rw [Bool.and_eq_true] at hv
      have hm1 := List.mem_map_of_mem (f := pktSeqToBSeq H) (List.mem_of_getElem? (of_decide_eq_true hv.1))
      have hm2 := List.mem_map_of_mem (f := pktSeqToBSeq H) (List.mem_of_getElem? (of_decide_eq_true hv.2))
      simp only [pktSeqToBSeq, List.map_cons, pktToBForm, pktToBForm_mapList_eq] at hm1 hm2
      dsimp only [PKTStep.sequent] at hs_d hs_sz ⊢
      simp only [PKTSequent.depth, PKTFormula.depth, PKTFormula.depth.maxDepth, Nat.max_le] at hs_d
      simp only [PKTSequent.size, PKTFormula.size, PKTFormula.size.sumSize] at hs_sz
      obtain ⟨hfs_len, htot_Ef⟩ :=
        thCons_sub_bounds hSH φ fs Γ Δ hs_d.2.1 hs_d.1 hs_d.2.2 (by omega)
      dsimp only [pktSeqToBSeq]
      simp only [List.map_cons, pktToBForm, pktToBForm_mapList_eq]
      exact (sim_frege_thConsR k (pktToBForm H φ) (fs.map (pktToBForm H))
        (Γ.map (pktToBForm H)) (Δ.map (pktToBForm H)) hfs_len htot_Ef hm1 hm2 hw_full).steps_le
        hth_cost

private theorem pktSteps_to_frege {n : Nat} {cnf : CNF n} {H d S_max : Nat}
    (hSH : S_max ≤ 2 ^ H) :
    ∀ (steps : List (PKTStep n)) (prev : List (PKTSequent n)),
      pktStepsValid cnf prev steps = true →
      (∀ T ∈ pktRun prev steps, T.depth ≤ d ∧ T.size ≤ S_max) →
      (∀ T ∈ prev, T.depth ≤ d ∧ T.size ≤ S_max) →
      DerivesL cnf (prev.map (pktSeqToBSeq H)) (pktFregeWidth H d S_max)
        ((steps.map PKTStep.sequent).map (pktSeqToBSeq H))
        (steps.length * pktFregeStepCost H S_max)
  | [], _, _, _, _ => by
      simp only [List.map_nil, List.length_nil, Nat.zero_mul]
      exact DerivesL.nil
  | s :: ss, prev, hv, hrun, hprev => by
      simp only [pktStepsValid, Bool.and_eq_true] at hv
      have hs_mem : s.sequent ∈ pktRun prev (s :: ss) := by
        rw [pktRun_eq_append_map, List.map_cons]
        exact List.mem_append_right _ List.mem_cons_self
      obtain ⟨hs_d, hs_sz⟩ := hrun s.sequent hs_mem
      have hs_drv := sim_pktStep_frege hSH hprev s hv.1 hs_d hs_sz
      have hprev' : ∀ T ∈ prev ++ [s.sequent], T.depth ≤ d ∧ T.size ≤ S_max := by
        intro T hT
        rcases List.mem_append.mp hT with h1 | h2
        · exact hprev T h1
        · rw [List.mem_singleton.mp h2]; exact ⟨hs_d, hs_sz⟩
      have ih := pktSteps_to_frege hSH ss (prev ++ [s.sequent]) hv.2 hrun hprev'
      have ih' : DerivesL cnf ([pktSeqToBSeq H s.sequent] ++ prev.map (pktSeqToBSeq H))
          (pktFregeWidth H d S_max)
          ((ss.map PKTStep.sequent).map (pktSeqToBSeq H))
          (ss.length * pktFregeStepCost H S_max) :=
        ih.mono (fun A hA => by
          rw [List.map_append, List.map_singleton] at hA
          rcases List.mem_append.mp hA with h1 | h2
          · exact List.mem_append_right _ h1
          · exact List.mem_append_left _ h2) (Nat.le_refl _) (Nat.le_refl _)
      have hcomb := DerivesL.chain_keep hs_drv ih'
      simp only [List.map_cons, List.length_cons, Nat.succ_mul]
      exact hcomb.steps_le (by omega)

private theorem le_foldl_max_pktDepth {n : Nat} :
    ∀ (l : List (PKTSequent n)) (acc : Nat),
      acc ≤ l.foldl (fun a S => max a S.depth) acc ∧
        ∀ S ∈ l, S.depth ≤ l.foldl (fun a S => max a S.depth) acc
  | [], acc => ⟨Nat.le_refl acc, fun _ h => by cases h⟩
  | S :: ss, acc => by
      obtain ⟨hacc, hss⟩ := le_foldl_max_pktDepth ss (max acc S.depth)
      simp only [List.foldl_cons]
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) hacc, fun T hT => ?_⟩
      rcases List.mem_cons.mp hT with rfl | hT'
      · exact Nat.le_trans (Nat.le_max_right _ _) hacc
      · exact hss T hT'

private theorem pkt_frege_poly_bound {d S L H : Nat} (h1 : 1 ≤ S) (hL : L ≤ S)
    (h2H : 2 ^ H ≤ 2 * S) :
    (L * pktFregeStepCost H S + 1) * pktFregeWidth H d S + 2 ≤
      2 ^ 51 * 8192 ^ d * (S + 2) ^ (8 * d + 18) := by
  obtain ⟨Z, hZdef⟩ : ∃ Z : Nat, Z = 2 * (S + 2) := ⟨_, rfl⟩
  have hZ : 1 ≤ Z := by omega
  have hHlt : H < 2 ^ H := Nat.lt_two_pow_self
  have hQ : PolyBd Z (2 ^ H) 1 1 := PolyBd.of_le (by omega) (PolyBd.self Z)
  have hH : PolyBd Z H 1 1 := PolyBd.of_le (by omega) (PolyBd.self Z)
  have hS : PolyBd Z S 1 1 := PolyBd.of_le (by omega) (PolyBd.self Z)
  have hLb : PolyBd Z L 1 1 := PolyBd.of_le (by omega) (PolyBd.self Z)
  have hc : ∀ c : Nat, PolyBd Z c c 0 := fun c => PolyBd.const hZ c 0
  have hpowH : ∀ b k : Nat, b ≤ 2 ^ k → 1 ^ k ≤ 1 → 1 * k ≤ k → PolyBd Z (b ^ H) 1 k := by
    intro b k hb h1k h1m
    have h := (hQ.pow k).weaken hZ h1k h1m
    rw [← Nat.pow_mul, Nat.mul_comm H k, Nat.pow_mul] at h
    exact PolyBd.of_le (Nat.pow_le_pow_left hb H) h
  have h156 : PolyBd Z (156 ^ H) 1 8 := hpowH 156 8 (by decide) (by decide) (by decide)
  have h78 : PolyBd Z (78 ^ H) 1 7 := hpowH 78 7 (by decide) (by decide) (by decide)
  have hB : PolyBd Z (pktBlowup H) 32 8 := by
    unfold pktBlowup
    exact ((hc 32).mul h156).weaken hZ (by decide) (by decide)
  have hBd : PolyBd Z ((pktBlowup H) ^ d) (32 ^ d) (8 * d) := hB.pow d
  have hEf : PolyBd Z (pktFregeEForm H d S) (32 ^ d) (8 * d + 1) := by
    unfold pktFregeEForm
    have hm := hBd.mul hS
    rwa [Nat.mul_one] at hm
  have hEf_pos : 1 ≤ pktFregeEForm H d S :=
    Nat.mul_pos (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 32) (le_pktBlowup H))) h1
  have hEf1 : PolyBd Z (pktFregeEForm H d S + 1) (2 * 32 ^ d) (8 * d + 1) := by
    have hle : pktFregeEForm H d S + 1 ≤ 2 * pktFregeEForm H d S := by omega
    exact PolyBd.of_le hle ((hc 2).mul hEf |>.weaken hZ (Nat.le_refl _) (by omega))
  have hEb : PolyBd Z (pktFregeEBit H d S) (4 * 32 ^ d) (8 * d + 8) := by
    unfold pktFregeEBit
    have hm := ((hc 2).mul h78).mul hEf1
    exact hm.weaken hZ (by rw [Nat.mul_one, ← Nat.mul_assoc]) (by omega)
  have hEb_pos : 2 ≤ pktFregeEBit H d S := by
    unfold pktFregeEBit
    have hp : 1 ≤ 78 ^ H * (pktFregeEForm H d S + 1) :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 hp
  have hp2 : PolyBd Z (2 ^ (2 * H + 4)) 16 2 := by
    rw [Nat.pow_add, Nat.two_mul, Nat.pow_add]
    exact ((hQ.mul hQ).mul (PolyBd.of_le (by decide : 2 ^ 4 ≤ 16) (hc 16))).weaken hZ
      (by decide) (by decide)
  have hp3 : PolyBd Z (2 ^ (3 * H + 5)) 32 3 := by
    rw [Nat.pow_add, show 3 * H = H + H + H by omega, Nat.pow_add, Nat.pow_add]
    exact (((hQ.mul hQ).mul hQ).mul (PolyBd.of_le (by decide : 2 ^ 5 ≤ 32) (hc 32))).weaken hZ
      (by decide) (by decide)
  have htt : PolyBd Z (ttSize H (pktFregeEBit H d S)) (320 * 32 ^ d) (8 * d + 10) := by
    unfold ttSize
    have h5 : 2 * pktFregeEBit H d S + 5 ≤ 5 * pktFregeEBit H d S := by omega
    have h5Eb : PolyBd Z (5 * pktFregeEBit H d S) (20 * 32 ^ d) (8 * d + 8) :=
      ((hc 5).mul hEb).weaken hZ (by rw [← Nat.mul_assoc]) (by omega)
    have h2Eb := PolyBd.of_le h5 h5Eb
    exact (hp2.mul h2Eb).weaken hZ (by rw [← Nat.mul_assoc]) (by omega)
  have hW : PolyBd Z (pktFregeWidth H d S) (1500 * 32 ^ d) (8 * d + 10) := by
    unfold pktFregeWidth widthReq
    have ha : PolyBd Z (3 * H + 8) 11 1 :=
      (((hc 3).mul hH).add_of hZ (hc 8) (by decide)).weaken hZ (by decide) (by decide)
    have hb : PolyBd Z ((3 * H + 8) * pktFregeEBit H d S) (44 * 32 ^ d) (8 * d + 10) :=
      (ha.mul hEb).weaken hZ (by rw [← Nat.mul_assoc]) (by omega)
    have hd4 : PolyBd Z (4 * ttSize H (pktFregeEBit H d S)) (1280 * 32 ^ d) (8 * d + 10) :=
      ((hc 4).mul htt).weaken hZ (by rw [← Nat.mul_assoc]) (by omega)
    have h12 : PolyBd Z (12 * pktFregeEForm H d S) (12 * 32 ^ d) (8 * d + 10) :=
      ((hc 12).mul hEf).weaken hZ (Nat.le_refl _) (by omega)
    have hc72 : PolyBd Z 72 (72 * 32 ^ d) (8 * d + 10) :=
      (hc 72).weaken hZ (Nat.le_mul_of_pos_right 72 (Nat.pow_pos (by decide))) (Nat.zero_le _)
    have hsum := ((hb.add hd4).add h12).add hc72
    have hcoef : 44 * 32 ^ d + 1280 * 32 ^ d + 12 * 32 ^ d + 72 * 32 ^ d ≤ 1500 * 32 ^ d := by
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
      exact Nat.mul_le_mul_right (32 ^ d) (by decide)
    exact PolyBd.of_le (by omega) (hsum.weaken hZ hcoef (Nat.le_refl _))
  have htm : PolyBd Z (tmplSize H) 2576 3 := by
    unfold tmplSize ttSize
    have ha : PolyBd Z (2 * (78 * 2 ^ H) + 5) 161 1 :=
      (((hc 2).mul ((hc 78).mul hQ)).add_of hZ (hc 5) (by decide)).weaken hZ
        (by decide) (by decide)
    exact (hp2.mul ha).weaken hZ (by decide) (by decide)
  have hb_bac : PolyBd Z (bacSteps H) 164928 6 := by
    unfold bacSteps
    have ha : PolyBd Z (2 * tmplSize H + 2) 5154 3 :=
      (((hc 2).mul htm).add_of hZ (hc 2) (by decide)).weaken hZ (by decide) (by decide)
    exact (hp3.mul ha).weaken hZ (by decide) (by decide)
  have hK : PolyBd Z (pktFregeStepCost H S) 3000000 7 := by
    unfold pktFregeStepCost
    have hpH2 : PolyBd Z (2 ^ (H + 2)) 4 1 := by
      rw [Nat.pow_add]
      exact (hQ.mul (PolyBd.of_le (by decide : 2 ^ 2 ≤ 4) (hc 4))).weaken hZ
        (by decide) (by decide)
    have hb6 : PolyBd Z (bacSteps H + 6) 164934 6 :=
      (hb_bac.add_of hZ (hc 6) (by decide)).weaken hZ (by decide) (by decide)
    have ht1 : PolyBd Z (2 ^ (H + 2) * (bacSteps H + 6)) 659736 7 :=
      (hpH2.mul hb6).weaken hZ (by decide) (by decide)
    have h4H : PolyBd Z (4 * (H + 2)) 12 1 :=
      (((hc 4).mul (hH.add_of hZ (hc 2) (by decide)))).weaken hZ (by decide) (by decide)
    have hb4 : PolyBd Z (bacSteps H + 4) 164932 6 :=
      (hb_bac.add_of hZ (hc 4) (by decide)).weaken hZ (by decide) (by decide)
    have ht2 : PolyBd Z (4 * (H + 2) * (bacSteps H + 4)) 1979184 7 :=
      (h4H.mul hb4).weaken hZ (by decide) (by decide)
    have ht3 : PolyBd Z (8 * S + 16) 24 7 :=
      (((hc 8).mul hS).add_of hZ (hc 16) (by decide)).weaken hZ (by decide) (by decide)
    exact ((ht1.add ht2).add ht3).weaken hZ (by decide) (Nat.le_refl _)
  have htot_steps : PolyBd Z (L * pktFregeStepCost H S + 1) 3000001 8 :=
    ((hLb.mul hK).add_of hZ (hc 1) (by decide)).weaken hZ (by decide) (by decide)
  have hprod : PolyBd Z ((L * pktFregeStepCost H S + 1) * pktFregeWidth H d S + 2)
      (4500001502 * 32 ^ d) (8 * d + 18) := by
    have hm := htot_steps.mul hW
    have hc2 : PolyBd Z 2 (2 * 32 ^ d) (8 * d + 18) :=
      (hc 2).weaken hZ (Nat.le_mul_of_pos_right 2 (Nat.pow_pos (by decide))) (Nat.zero_le _)
    have hm' := hm.weaken hZ (Nat.le_refl _) (show 8 + (8 * d + 10) ≤ 8 * d + 18 by omega)
    have hcoef : 3000001 * (1500 * 32 ^ d) + 2 * 32 ^ d ≤ 4500001502 * 32 ^ d := by
      rw [← Nat.mul_assoc 3000001 1500, ← Nat.add_mul]
    exact (hm'.add hc2).weaken hZ hcoef (Nat.le_refl _)
  unfold PolyBd at hprod
  rw [hZdef, Nat.mul_pow 2 (S + 2) (8 * d + 18), Nat.pow_add 2 (8 * d) 18,
    Nat.pow_mul 2 8 d, show (2 : Nat) ^ 8 = 256 by decide] at hprod
  have heq : 4500001502 * 32 ^ d * (256 ^ d * 2 ^ 18 * (S + 2) ^ (8 * d + 18)) =
      (4500001502 * 2 ^ 18) * (32 ^ d * 256 ^ d) * (S + 2) ^ (8 * d + 18) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [heq, ← Nat.mul_pow 32 256 d, show 32 * 256 = 8192 by decide] at hprod
  exact Nat.le_trans hprod
    (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right (8192 ^ d) (by decide : 4500001502 * 2 ^ 18 ≤ 2 ^ 51)))

/-- **Explicit Compilation of Constant-Depth `TC⁰`-Frege into Unrestricted Frege (`PK`):**
Every depth-`d` `PKTRefutation` `π` of `cnf` compiles constructively (without `Classical.choice`)
into an unrestricted `FregeRefutation` of symbol size at most
`2 ^ 51 * 8192 ^ d * (π.symbolSize + 2) ^ (8 * d + 18)`. -/
theorem tc0_frege_to_frege {n : Nat} {cnf : CNF n} {d : Nat} (π : PKTRefutation cnf d) :
    ∃ π' : FregeRefutation cnf,
      π'.symbolSize ≤ 2 ^ 51 * 8192 ^ d * (π.symbolSize + 2) ^ (8 * d + 18) := by
  let S := π.symbolSize
  have hS1 : 1 ≤ S := by dsimp only [S, PKTDerivation.symbolSize]; omega
  obtain ⟨H, hSH, h2H⟩ := exists_height S hS1
  have hfold_eq : (pktRun [] π.steps).foldl (fun a T => a + (T.size - 1) + 1) 0 =
      (pktRun [] π.steps).foldl (fun a T => a + T.size) 0 := rfl
  have hrun_bounds : ∀ T ∈ pktRun [] π.steps, T.depth ≤ d ∧ T.size ≤ S := by
    intro T hT
    have hd_all := (le_foldl_max_pktDepth (pktRun [] π.steps) 0).2 T hT
    have hs_all := foldl_nat_mem (fun T : PKTSequent n => T.size - 1) (pktRun [] π.steps) 0 hT
    rw [hfold_eq] at hs_all
    exact ⟨Nat.le_trans hd_all π.depth_le,
      by dsimp only [S, PKTDerivation.symbolSize]; omega⟩
  have hsteps_len : π.steps.length ≤ S := by
    have hp := foldl_nat_ge (fun T : PKTSequent n => T.size - 1) (pktRun [] π.steps) 0
    rw [hfold_eq, pktRun_length, List.length_nil, Nat.zero_add, Nat.zero_add] at hp
    dsimp only [S, PKTDerivation.symbolSize]; omega
  have hall := pktSteps_to_frege (d := d) hSH π.steps [] π.valid hrun_bounds
    (fun _ h => by cases h)
  simp only [List.map_nil] at hall
  have hpos_len : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (pktRun [] π.steps).length := by
    rw [pktRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos_len Nat.one_pos
  have hlast_mem : (⟨[], []⟩ : PKTSequent n) ∈ π.steps.map PKTStep.sequent := by
    have hm : (pktRun [] π.steps).getD (π.steps.length - 1) ⟨[], []⟩ ∈ pktRun [] π.steps := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt
    rw [π.last_eq, pktRun_nil_eq_map] at hm
    exact hm
  have hempty : Derives cnf [] (pktFregeWidth H d S) ⟨[], []⟩
      (π.steps.length * pktFregeStepCost H S) := by
    refine hall.subset (fun T hT => ?_)
    rw [List.mem_singleton.mp hT]
    exact List.mem_map_of_mem (f := pktSeqToBSeq H) hlast_mem
  have hempty_plus : Derives cnf [] (pktFregeWidth H d S) ⟨[], []⟩
      (π.steps.length * pktFregeStepCost H S + 1) :=
    hempty.steps_le (Nat.le_succ _)
  obtain ⟨π', hπ'⟩ := hempty_plus.toRefutation
  exact ⟨π', Nat.le_trans hπ' (pkt_frege_poly_bound hS1 hsteps_len h2H)⟩

/-- **Theorem 3 (`frege_p_simulates_tc0_frege` — `TC⁰`-Frege `≤_p` `Frege`):**
For every fixed alternation depth `d : Nat`, unrestricted propositional Frege (`pkFregeSystem`)
polynomially `p`-simulates depth-`d` `TC⁰`-Frege (`tc0PKFregeSystem d`), completely without
`Classical.choice` (`[propext, Quot.sound]`). -/
theorem frege_p_simulates_tc0_frege (d : Nat) :
    PSimulates pkFregeSystem (tc0PKFregeSystem d) := by
  refine ⟨2 ^ 51 * 8192 ^ d, 8 * d + 18, fun {n cnf} π => ?_⟩
  obtain ⟨π', hπ'⟩ := tc0_frege_to_frege π
  refine ⟨π', Nat.le_trans hπ' ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (show π.symbolSize + 2 ≤ (tc0PKFregeSystem d).size π + cnfSize cnf + n + 2 by
      dsimp only [tc0PKFregeSystem]; omega) (8 * d + 18))

/-! ### Part 3C: Unconditional `DAGRes ⊊_p Frege` & Unified Constant-Depth-to-Frege Hierarchy -/

/-- **Unrestricted Frege `p`-Simulates `AC⁰[2]`-Frege of Every Depth:**
obtained by composing `tc0_frege_p_simulates_ac02_frege d` with `frege_p_simulates_tc0_frege`. -/
theorem frege_p_simulates_ac02_frege (d : Nat) :
    PSimulates pkFregeSystem (ac02FregeSystem d) :=
  PSimulates.trans (frege_p_simulates_tc0_frege (3 * d + 8)) (tc0_frege_p_simulates_ac02_frege d)

/-- **Unrestricted Frege `p`-Simulates Unary Cutting Planes:**
obtained by composing `tc0_frege_p_simulates_cp` (`d = 1`) with `frege_p_simulates_tc0_frege 1`. -/
theorem frege_p_simulates_cp :
    PSimulates pkFregeSystem unaryCuttingPlanesSystem :=
  PSimulates.trans (frege_p_simulates_tc0_frege 1) (tc0_frege_p_simulates_cp (Nat.le_refl 1))

/-- **Unconditional Non-Simulation `DAGRes ≰_p Frege`:**
General DAG resolution cannot polynomially `p`-simulate unrestricted propositional Frege (`PK`),
discharging the conditional hypothesis of `BussFregePHP.dagRes_cannot_p_simulate_frege_of_php_lower_bound`
unconditionally via 4D grid Tseitin formulas and `frege_p_simulates_tc0_frege 26`. -/
theorem dagRes_cannot_p_simulate_frege : ¬ PSimulates dagResSystem pkFregeSystem := by
  intro h
  exact dagRes_cannot_p_simulate_tc0_frege (Nat.le_refl 26)
    (PSimulates.trans h (frege_p_simulates_tc0_frege 26))

/-- **Unconditional Strict `p`-Separation `DAGRes ⊊_p Frege`:**
Unrestricted Frege (`PK`) `p`-simulates general DAG resolution, while general DAG resolution cannot
`p`-simulate unrestricted Frege. -/
theorem frege_strictly_stronger_than_dagRes :
    PSimulates pkFregeSystem dagResSystem ∧ ¬ PSimulates dagResSystem pkFregeSystem :=
  ⟨frege_p_simulates_dagRes, dagRes_cannot_p_simulate_frege⟩

/-- **Unified Constant-Depth-to-Frege Proof Complexity Chain (`tc0_frege_hierarchy_chain`):**
1. **Depth-`1` Polynomial `PHP_n` Refutations in `TC⁰`-Frege:** `phpCNF n` has depth-`1` `PKT`
   refutations of symbol size `≤ 1000000 * (n + 2) ^ 11`.
2. **Strict Separation `AC⁰`-Frege `⊊_p` `TC⁰`-Frege:** for every `d ≥ 1`, `tc0PKFregeSystem d`
   `p`-simulates `ac0PKFregeSystem d`, while for every `d₀`, `ac0PKFregeSystem d₀` cannot
   `p`-simulate `tc0PKFregeSystem d`.
3. **Simulation of `AC⁰[2]`-Frege:** for every `d`, `tc0PKFregeSystem (3 * d + 8)` `p`-simulates
   `ac02FregeSystem d`.
4. **Simulation of Bounded-Width `Res(⊕)_w`:** for every `w` and `d ≥ 26`, `tc0PKFregeSystem d`
   `p`-simulates `boundedWidthResXorSystem w`.
5. **Depth-`1` Simulation of Unary Cutting Planes (`CP*`):** for every `d ≥ 1`, `tc0PKFregeSystem d`
   `p`-simulates `unaryCuttingPlanesSystem`.
6. **Unconditional Strict Separation `DAGRes ⊊_p TC⁰`-Frege:** for every `d ≥ 26`,
   `tc0PKFregeSystem d` strictly `p`-dominates `dagResSystem` (and `treeResSystem` for `d ≥ 1`).
7. **Buss `NC¹` Simulation `TC⁰`-Frege `≤_p` `Frege`:** for every `d`, `pkFregeSystem`
   `p`-simulates `tc0PKFregeSystem d`.
8. **Unconditional Strict Separation `DAGRes ⊊_p Frege`:** `pkFregeSystem` strictly `p`-dominates
   `dagResSystem`. -/
theorem tc0_frege_hierarchy_chain :
    (∀ n : Nat, ∃ π : PKTRefutation (phpCNF n) 1, π.symbolSize ≤ 1000000 * (n + 2) ^ 11) ∧
    (∀ d : Nat, 1 ≤ d →
      PSimulates (tc0PKFregeSystem d) (ac0PKFregeSystem d) ∧
      ∀ d₀ : Nat, ¬ PSimulates (ac0PKFregeSystem d₀) (tc0PKFregeSystem d)) ∧
    (∀ d : Nat, PSimulates (tc0PKFregeSystem (3 * d + 8)) (ac02FregeSystem d)) ∧
    (∀ w d : Nat, 26 ≤ d → PSimulates (tc0PKFregeSystem d) (boundedWidthResXorSystem w)) ∧
    (∀ d : Nat, 1 ≤ d → PSimulates (tc0PKFregeSystem d) unaryCuttingPlanesSystem) ∧
    (∀ d : Nat, 26 ≤ d →
      PSimulates (tc0PKFregeSystem d) dagResSystem ∧
      ¬ PSimulates dagResSystem (tc0PKFregeSystem d)) ∧
    (∀ d : Nat, PSimulates pkFregeSystem (tc0PKFregeSystem d)) ∧
    (PSimulates pkFregeSystem dagResSystem ∧ ¬ PSimulates dagResSystem pkFregeSystem) :=
  ⟨fun n => tc0_frege_proves_php_poly_size n (Nat.le_refl 1),
    tc0_frege_strictly_stronger_than_ac0_frege,
    tc0_frege_p_simulates_ac02_frege,
    fun w _ hd => tc0_frege_p_simulates_boundedWidthResXor w hd,
    fun _ hd => tc0_frege_p_simulates_cp hd,
    fun _ hd => tc0_frege_strictly_stronger_than_dagRes hd,
    frege_p_simulates_tc0_frege,
    frege_strictly_stronger_than_dagRes⟩

end PNP.TC0Frege
