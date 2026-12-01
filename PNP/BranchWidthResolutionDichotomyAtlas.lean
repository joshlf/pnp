/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AlekhnovichRazborovTseitinWidthLB
import PNP.ResXorLinearAlgebraCore
import PNP.ParameterizedProofSystemsCore

/-!
# Branchwidth–Resolution Dichotomy and Proof-Complexity Atlas

This module integrates the Alekhnovich–Razborov branchwidth/treewidth width
and size bounds (`BoundedBranchWidthFPTResolution`,
`AlekhnovichRazborovTseitinWidthLB`) with three wider proof-complexity bridges:

1. **Atserias–Dalmau Consistency & Pebble-Game Bridge**: bounded primal CNF
   branchwidth `HasCNFBranchWidth F w` yields narrow resolution width
   `≤ 3 * w / 2`, a Spoiler winning strategy in the `(3 * w / 2 + 1)`-pebble
   game, and emptiness of `KConsistencyFamily F (3 * w / 2 + 1)`. Conversely,
   connected Tseitin formulas with `cw(G)`, `bw(G)`, or `tw(G)` above `k ≥ Δ`
   yield explicit `(k + 1)`-consistency families and Duplicator strategies—
   instantiated to `Ω(m)` consistency on 2D grids, `Ω(N^{2/3})` on 3D grids,
   and `Ω(N)` on bounded-degree expanders.
2. **`DAGRes` vs. `Res(⊕)` Dichotomy**: linear `O(|V|)` Parity-Extended
   Resolution and quadratic `DAGResXorProof` refutations hold for every
   odd-charge Tseitin graph, yielding an exponential separation (`O(N^2)` vs.
   `2^Ω(N^{1/3})` on 3D grids and `2^Ω(N)` on expanders) in contrast to linear
   `DAGRes` on bounded-treewidth paths, cycles, and grid strips.
3. **Parameterized Proof-Complexity Bridge**: lifts `HasCNFBranchWidth` upper
   bounds into `ParameterizedProofSystemsCore` (`InFPTDAGRes`, `InFPTCP`,
   constant-branchwidth `InFPTTreeRes`, and general XP `TreeRes` bounds), with
   concrete `ParamCNFFamily` witnesses (`stripGraphTseitinParamFamily`,
   `cycleTseitinParamFamily`, and `constChainParamFamily`).
-/

namespace PNP.BranchWidthResolutionDichotomyAtlas

open PNP.FiniteSearch
open PNP.BussFregePHP
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.RegularResAndROBP
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality
open PNP.ResXorLinearAlgebraCore
open PNP.ParameterizedProofSystemsCore
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.GraphOrderingPrincipleCore
open PNP.CanonicalGraphWidthFamilies
open PNP.BoundedBranchWidthFPTResolution
open PNP.AlekhnovichRazborovTseitinWidthLB

/-! ## Section 1: Atserias–Dalmau Consistency and Pebble-Game vs. Branchwidth -/

/-- **Bounded Branchwidth Wins the Atserias–Dalmau Pebble Game**:
any unsatisfiable CNF formula `F` with `HasCNFBranchWidth F w` admits a narrow
`DAGRes` refutation of derived width `≤ 3 * w / 2`, so Spoiler wins the
`(3 * w / 2 + 1)`-pebble game and `KConsistencyFamily F (3 * w / 2 + 1)` is
empty, while full clause width satisfies `π.width ≤ max (3 * w / 2) (cnfWidth F)`. -/
theorem bounded_branchWidth_spoiler_wins {n w : Nat} (F : CNF n)
    (hunsat : F.Unsatisfiable) (hbw : HasCNFBranchWidth F w) :
    HasNarrowWidthRefutation F (3 * w / 2) ∧
    SpoilerWinsPebbleGame F (3 * w / 2 + 1) ∧
    IsEmpty (KConsistencyFamily F (3 * w / 2 + 1)) ∧
    (∃ π : DAGResProof F, π.width ≤ max (3 * w / 2) (cnfWidth F)) := by
  obtain ⟨π, hnw, hw, _⟩ := boundedBranchWidth_dagRes_fpt F hunsat hbw
  have hnarrow : HasNarrowWidthRefutation F (3 * w / 2) := ⟨π, hnw⟩
  have hduality := atserias_dalmau_width_duality F (3 * w / 2)
  exact ⟨hnarrow, hduality.1.mp hnarrow, hduality.2.1.mp hnarrow, ⟨π, hw⟩⟩

private theorem tseitin_kConsistency_of_width_lb (G : TseitinGraph)
    (charge : Fin G.numV → Bool) {Δ k : Nat} (hdeg : TseitinHasMaxDeg G Δ)
    (hk_lo : Δ ≤ k)
    (hno_w : ¬ ∃ π : DAGResProof (tseitinCNF G charge), π.width ≤ k) :
    Nonempty (KConsistencyFamily (tseitinCNF G charge) (k + 1)) ∧
    ¬ SpoilerWinsPebbleGame (tseitinCNF G charge) (k + 1) ∧
    ¬ HasNarrowWidthRefutation (tseitinCNF G charge) k := by
  have hcnfw : cnfWidth (tseitinCNF G charge) ≤ k :=
    Nat.le_trans (tseitinCNF_width_le G charge Δ hdeg) hk_lo
  have hno_narrow : ¬ HasNarrowWidthRefutation (tseitinCNF G charge) k := by
    rw [hasNarrowWidthRefutation_iff_exists_width_le_of_cnfWidth_le hcnfw]
    exact hno_w
  have hduality := atserias_dalmau_width_duality (tseitinCNF G charge) k
  exact ⟨hduality.2.2.mp hno_narrow, fun hs => hno_narrow (hduality.1.mpr hs), hno_narrow⟩

/-- **High Carving-Width Yields Atserias–Dalmau `(k+1)`-Consistency**:
on any connected Tseitin graph (max degree `≤ Δ`) with odd total charge,
every `k` satisfying `Δ ≤ k` and `3 * k < carvingWidth G` admits an explicit
`(k + 1)`-consistency family and blocks a Spoiler win in the `(k + 1)`-pebble
game. -/
theorem kConsistencyFamily_of_high_carvingWidth (G : TseitinGraph)
    (charge : Fin G.numV → Bool) (hconn : IsConnected G)
    (hodd : totalCharge G charge = true)
    {Δ k : Nat} (hdeg : TseitinHasMaxDeg G Δ)
    (hk_lo : Δ ≤ k) (hk_hi : 3 * k < carvingWidth G) :
    Nonempty (KConsistencyFamily (tseitinCNF G charge) (k + 1)) ∧
    ¬ SpoilerWinsPebbleGame (tseitinCNF G charge) (k + 1) ∧
    ¬ HasNarrowWidthRefutation (tseitinCNF G charge) k := by
  refine tseitin_kConsistency_of_width_lb G charge hdeg hk_lo ?_
  rintro ⟨π, hle⟩
  have hcw := (tseitin_dagRes_width_ge_carvingWidth G charge hconn hodd π).1
  omega

/-- **High Branchwidth Yields Atserias–Dalmau `(k+1)`-Consistency**:
on any connected Tseitin graph (max degree `≤ Δ`) with odd total charge,
every `k` satisfying `Δ ≤ k` and `3 * k < branchWidth (tseitinToHypergraph G)`
admits an explicit `(k + 1)`-consistency family and blocks a Spoiler win. -/
theorem kConsistencyFamily_of_high_branchWidth (G : TseitinGraph)
    (charge : Fin G.numV → Bool) (hconn : IsConnected G)
    (hodd : totalCharge G charge = true)
    {Δ k : Nat} (hdeg : TseitinHasMaxDeg G Δ)
    (hk_lo : Δ ≤ k) (hk_hi : 3 * k < branchWidth (tseitinToHypergraph G)) :
    Nonempty (KConsistencyFamily (tseitinCNF G charge) (k + 1)) ∧
    ¬ SpoilerWinsPebbleGame (tseitinCNF G charge) (k + 1) ∧
    ¬ HasNarrowWidthRefutation (tseitinCNF G charge) k := by
  refine tseitin_kConsistency_of_width_lb G charge hdeg hk_lo ?_
  rintro ⟨π, hle⟩
  have hbw := (tseitin_dagRes_width_ge_branchWidth G charge hconn hodd π).1
  omega

/-- **High Treewidth Yields Atserias–Dalmau `(k+1)`-Consistency**:
since `tw(G) ≤ max 1 (9 * π.width / 2)` on connected Tseitin formulas with odd
charge, whenever `Δ ≤ k` and `max 1 (9 * k / 2) < treeWidth (tseitinToHypergraph G)`,
a `(k + 1)`-consistency family exists and Spoiler loses the `(k + 1)`-pebble game. -/
theorem kConsistencyFamily_of_high_treeWidth (G : TseitinGraph)
    (charge : Fin G.numV → Bool) (hconn : IsConnected G)
    (hodd : totalCharge G charge = true)
    {Δ k : Nat} (hdeg : TseitinHasMaxDeg G Δ)
    (hk_lo : Δ ≤ k) (hk_hi : max 1 (9 * k / 2) < treeWidth (tseitinToHypergraph G)) :
    Nonempty (KConsistencyFamily (tseitinCNF G charge) (k + 1)) ∧
    ¬ SpoilerWinsPebbleGame (tseitinCNF G charge) (k + 1) ∧
    ¬ HasNarrowWidthRefutation (tseitinCNF G charge) k := by
  refine tseitin_kConsistency_of_width_lb G charge hdeg hk_lo ?_
  rintro ⟨π, hle⟩
  have htw := tseitin_dagRes_width_ge_treeWidth G charge hconn hodd π
  omega

/-- **Branchwidth–Pebble–Width Dichotomy (`bw_pebble_width_dichotomy`)**:
unifies the Atserias–Dalmau pebble-game characterization with graph width across:
1. **Bounded-carving-width upper bound**: Spoiler wins at derived width
   `3 * cw / 2`, killing `KConsistencyFamily` at that threshold.
2. **2D Grid (`m ≥ 23`)**: `(2 * (m + 1) / 9)`-consistency exists (`Ω(m)`).
3. **3D Grid (`m ≥ 8`)**: `(m * m / 9)`-consistency exists (`Ω(N^{2/3})`).
4. **Explicit MGT Expander (`n ≥ 2139`)**: `(n / 93)`-consistency exists (`Ω(n)`). -/
theorem bw_pebble_width_dichotomy :
    (∀ (G : TseitinGraph) (charge : Fin G.numV → Bool) (Δ cw : Nat),
      totalCharge G charge = true → TseitinHasMaxDeg G Δ → HasCarvingWidth G cw →
      HasNarrowWidthRefutation (tseitinCNF G charge) (3 * cw / 2) ∧
      SpoilerWinsPebbleGame (tseitinCNF G charge) (3 * cw / 2 + 1) ∧
      IsEmpty (KConsistencyFamily (tseitinCNF G charge) (3 * cw / 2 + 1))) ∧
    (∀ (m : Nat), 23 ≤ m → ∀ charge : Fin (grid2Graph m).numV → Bool,
      totalCharge (grid2Graph m) charge = true →
      Nonempty (KConsistencyFamily (tseitinCNF (grid2Graph m) charge) (2 * (m + 1) / 9)) ∧
      ¬ SpoilerWinsPebbleGame (tseitinCNF (grid2Graph m) charge) (2 * (m + 1) / 9)) ∧
    (∀ (m : Nat), 8 ≤ m → ∀ charge : Fin (grid3Graph m).numV → Bool,
      totalCharge (grid3Graph m) charge = true →
      Nonempty (KConsistencyFamily (tseitinCNF (grid3Graph m) charge) (m * m / 9)) ∧
      ¬ SpoilerWinsPebbleGame (tseitinCNF (grid3Graph m) charge) (m * m / 9)) ∧
    (∀ (n : Nat), 2139 ≤ n →
      ∀ charge : Fin (simpleGraphToTseitin (explicitMGTGraph n)).numV → Bool,
      totalCharge (simpleGraphToTseitin (explicitMGTGraph n)) charge = true →
      Nonempty (KConsistencyFamily
        (tseitinCNF (simpleGraphToTseitin (explicitMGTGraph n)) charge) (n / 93)) ∧
      ¬ SpoilerWinsPebbleGame
        (tseitinCNF (simpleGraphToTseitin (explicitMGTGraph n)) charge) (n / 93)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G charge Δ cw hodd hdeg hcw
    obtain ⟨π, hnw, _, _⟩ := bounded_carvingWidth_tseitin_dagRes_ub G charge hodd hdeg hcw
    have hn : HasNarrowWidthRefutation (tseitinCNF G charge) (3 * cw / 2) := ⟨π, hnw⟩
    have hd := atserias_dalmau_width_duality (tseitinCNF G charge) (3 * cw / 2)
    exact ⟨hn, hd.1.mp hn, hd.2.1.mp hn⟩
  · intro m hm charge hodd
    have h4 : 4 ≤ 2 * (m + 1) / 9 - 1 := by omega
    have hsub : 2 * (m + 1) / 9 - 1 + 1 = 2 * (m + 1) / 9 := by omega
    have hpt := grid2_tseitin_phase_transition m (by omega) charge hodd
    have hdeg : TseitinHasMaxDeg (grid2Graph m) 4 := rectGridGraph_maxDeg_four m m
    have hk := tseitin_kConsistency_of_width_lb (grid2Graph m) charge hdeg h4 (by
      rintro ⟨π, hle⟩
      have hlb := hpt.1 π
      omega)
    rw [hsub] at hk
    exact ⟨hk.1, hk.2.1⟩
  · intro m hm charge hodd
    have h6 : 6 ≤ m * m / 9 - 1 := by
      have hmm : 64 ≤ m * m := Nat.mul_le_mul hm hm
      omega
    have hsub : m * m / 9 - 1 + 1 = m * m / 9 := by omega
    have hdeg := grid3Graph_maxDeg_six m
    have hlb := (grid3_tseitin_dagRes_exp_lb m (by omega) charge hodd).1
    have hk := tseitin_kConsistency_of_width_lb (grid3Graph m) charge hdeg h6 (by
      rintro ⟨π, hle⟩
      have hpw := (hlb π).1
      omega)
    rw [hsub] at hk
    exact ⟨hk.1, hk.2.1⟩
  · intro n hn charge hodd
    let G := simpleGraphToTseitin (explicitMGTGraph n)
    have hexp := explicit_mgt_tseitin_dagRes_exp_lb n (by omega) charge hodd
    have h22 : 22 ≤ n / 93 - 1 := by omega
    have hsub : n / 93 - 1 + 1 = n / 93 := by omega
    have hk := tseitin_kConsistency_of_width_lb G charge hexp.1 h22 (by
      rintro ⟨π, hle⟩
      have hpw := (hexp.2.2.2.2 π).1
      omega)
    rw [hsub] at hk
    exact ⟨hk.1, hk.2.1⟩

/-! ## Section 2: `DAGRes` vs. `Res(⊕)` Linear-vs-Exponential Dichotomy -/

private theorem parityClausesAux_clause_len {n : Nat} :
    ∀ (vs : List (Fin n)) (b : Bool) (c : Clause n),
      c ∈ parityClausesAux vs b → c.length = vs.length
  | [], b, c, hc => by
      cases b <;> simp [parityClausesAux.eq_1] at hc
      subst hc; rfl
  | v :: vs, b, c, hc => by
      rw [parityClausesAux.eq_2, List.mem_append, List.mem_map, List.mem_map] at hc
      rcases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ <;>
        simp [parityClausesAux_clause_len vs _ c' hc']

private theorem cnfSize_le_of_all_len_le {n : Nat} (B : Nat) :
    ∀ (F : CNF n), (∀ c ∈ F, c.length ≤ B) → cnfSize F ≤ (B + 1) * F.length
  | [], _ => by simp [cnfSize]
  | c :: cs, hall => by
      have hc := hall c List.mem_cons_self
      have hcs := cnfSize_le_of_all_len_le B cs (fun d hd => hall d (List.mem_cons_of_mem _ hd))
      simp only [cnfSize, List.length_cons, Nat.mul_succ]
      omega

private theorem tseitinCNF_cnfSize_le (G : TseitinGraph) (charge : Fin G.numV → Bool)
    {Δ : Nat} (hdeg : TseitinHasMaxDeg G Δ) :
    cnfSize (tseitinCNF G charge) ≤ (Δ + 1) * G.numV * 2 ^ Δ := by
  have hall : ∀ c ∈ tseitinCNF G charge, c.length ≤ Δ := by
    intro c hc
    dsimp only [tseitinCNF] at hc
    obtain ⟨v, _, hcv⟩ := List.mem_flatMap.mp hc
    rw [parityClausesAux_clause_len (incEdges G v) (charge v) c hcv]
    exact hdeg v
  have haux : ∀ (vs : List (Fin G.numE)) (b : Bool),
      (parityClausesAux vs b).length ≤ 2 ^ vs.length := by
    intro vs
    induction vs with
    | nil => intro b; cases b <;> simp [parityClausesAux.eq_1]
    | cons v vs ih =>
        intro b
        rw [parityClausesAux.eq_2, List.length_append, List.length_map, List.length_map,
          List.length_cons, Nat.pow_succ, Nat.mul_two]
        exact Nat.add_le_add (ih (!b)) (ih b)
  have hlen : (tseitinCNF G charge).length ≤ G.numV * 2 ^ Δ := by
    have hfold : ∀ (xs : List (Fin G.numV)),
        (xs.flatMap fun v => parityClausesAux (incEdges G v) (charge v)).length ≤
          xs.length * 2 ^ Δ := by
      intro xs
      induction xs with
      | nil => simp
      | cons v vs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
          have h1 := haux (incEdges G v) (charge v)
          have h2 : 2 ^ (incEdges G v).length ≤ 2 ^ Δ := Nat.pow_le_pow_right (by decide) (hdeg v)
          omega
    simpa [tseitinCNF] using hfold (List.finRange G.numV)
  have hsz := cnfSize_le_of_all_len_le Δ (tseitinCNF G charge) hall
  calc cnfSize (tseitinCNF G charge)
      ≤ (Δ + 1) * (tseitinCNF G charge).length := hsz
    _ ≤ (Δ + 1) * (G.numV * 2 ^ Δ) := Nat.mul_le_mul_left _ hlen
    _ = (Δ + 1) * G.numV * 2 ^ Δ := (Nat.mul_assoc (Δ + 1) G.numV (2 ^ Δ)).symm

/-- **Linear `ParityExtendedResProof` and Polynomial `DAGResXorProof` Upper Bound
for Every Odd-Charge Tseitin Instance**:
every odd-charge `TseitinGraph G` with max degree `≤ Δ` admits a linear-size
`ParityExtendedResProof` (`≤ 2 * G.numV + 1`) and a `DAGResXorProof` of size
`≤ (10 * ((Δ + 1) * G.numV * 2 ^ Δ) + 4) * (2 * G.numV + 1) + 1` (quadratic in
`G.numV` for bounded `Δ`). -/
theorem tseitin_resXor_linear_ub (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) {Δ : Nat} (hdeg : TseitinHasMaxDeg G Δ) :
    (∃ π : ParityExtendedResProof (tseitinCNF G charge), π.size ≤ 2 * G.numV + 1) ∧
    (∃ δ : DAGResXorProof (tseitinCNF G charge),
      δ.size ≤ (10 * ((Δ + 1) * G.numV * 2 ^ Δ) + 4) * (2 * G.numV + 1) + 1) := by
  obtain ⟨π, hπ⟩ := tseitin_parity_refutation_linear G charge hodd
  obtain ⟨δ, hδ⟩ := parityExtended_to_dagResXor π
  have hcnf := tseitinCNF_cnfSize_le G charge hdeg
  have h1 : 10 * cnfSize (tseitinCNF G charge) + 4 ≤
      10 * ((Δ + 1) * G.numV * 2 ^ Δ) + 4 := by omega
  have h2 : (10 * cnfSize (tseitinCNF G charge) + 4) * π.size + 1 ≤
      (10 * ((Δ + 1) * G.numV * 2 ^ Δ) + 4) * (2 * G.numV + 1) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul h1 hπ) 1
  exact ⟨⟨π, hπ⟩, ⟨δ, Nat.le_trans hδ h2⟩⟩

/-- **`DAGRes` vs. `Res(⊕)` Complexity Dichotomy (`tseitin_dagRes_vs_resXor_dichotomy`)**:
contrasts bounded-width `DAGRes` tractability with the exponential `DAGRes`
separation against linear `ParityExtendedResProof` / quadratic `DAGResXorProof`
on 3D grids (`2^Ω(N^{1/3})`) and bounded-degree expanders (`2^Ω(N)`):
1. **3D Grid (`grid3Graph m`, `N = m^3`, `m ≥ 2`)**: linear `≤ 2 * N + 1`
   `ParityExtendedResProof` and `O(N^2)` `DAGResXorProof` vs. `2^Ω(N^{1/3})`
   `DAGRes` lower bound (`grid3_tseitin_dagRes_exp_lb`).
2. **Explicit MGT Expander (`explicitMGTGraph n`, `n ≥ 64`, `Δ ≤ 22`)**: linear
   `≤ 2 * n + 1` `ParityExtendedResProof` and `O(n^2)` `DAGResXorProof` vs.
   `2^Ω(n)` `DAGRes` lower bound (`explicit_mgt_tseitin_dagRes_exp_lb`).
3. **2D Grid (`grid2Graph m`, `m ≥ 2`)**: `Θ(m)` `DAGRes` width and `2^Ω(m)`
   `TreeRes` LB vs. `O(m^2 · 2^(6m+10))` `DAGRes` UB and `≤ 2 * m^2 + 1`
   `ParityExtendedResProof`.
4. **Bounded-Treewidth Families (`cycleGraph`)**: `DAGRes` itself is already
   linear in `|V|`. -/
theorem tseitin_dagRes_vs_resXor_dichotomy :
    (∀ (m : Nat), 2 ≤ m → ∀ charge : Fin (grid3Graph m).numV → Bool,
      totalCharge (grid3Graph m) charge = true →
      (∃ π : ParityExtendedResProof (tseitinCNF (grid3Graph m) charge),
        π.size ≤ 2 * (m * m * m) + 1) ∧
      (∃ δ : DAGResXorProof (tseitinCNF (grid3Graph m) charge),
        δ.size ≤ (4480 * (m * m * m) + 4) * (2 * (m * m * m) + 1) + 1) ∧
      (∀ ρ : DAGResProof (tseitinCNF (grid3Graph m) charge),
        m * m / 9 ≤ ρ.width ∧
        2 ^ ((m * m / 9 - 6) ^ 2 / (24 * (m * m * m))) ≤ ρ.size)) ∧
    (∀ (n : Nat), 64 ≤ n →
      ∀ charge : Fin (simpleGraphToTseitin (explicitMGTGraph n)).numV → Bool,
      totalCharge (simpleGraphToTseitin (explicitMGTGraph n)) charge = true →
      let G := simpleGraphToTseitin (explicitMGTGraph n)
      (∃ π : ParityExtendedResProof (tseitinCNF G charge), π.size ≤ 2 * n + 1) ∧
      (∃ δ : DAGResXorProof (tseitinCNF G charge),
        δ.size ≤ (10 * (23 * n * 2 ^ 22) + 4) * (2 * n + 1) + 1) ∧
      (∀ ρ : DAGResProof (tseitinCNF G charge),
        n / 93 ≤ ρ.width ∧
        2 ^ ((n / 93 - 22) ^ 2 / (176 * n)) ≤ ρ.size)) ∧
    (∀ (m : Nat), 2 ≤ m → ∀ charge : Fin (grid2Graph m).numV → Bool,
      totalCharge (grid2Graph m) charge = true →
      (∃ π : ParityExtendedResProof (tseitinCNF (grid2Graph m) charge),
        π.size ≤ 2 * (m * m) + 1) ∧
      (∃ π₀ : DAGResProof (tseitinCNF (grid2Graph m) charge),
        π₀.width ≤ 6 * (m + 1) ∧
        π₀.size ≤ 5 * (m * m) * 2 ^ (6 * m + 10)) ∧
      (∀ t : TreeResProof (tseitinCNF (grid2Graph m) charge),
        2 ^ (2 * (m + 1) / 9 - 4) ≤ t.tree.leaves)) ∧
    (∀ (n : Nat) (charge : Fin (cycleGraph n).numV → Bool),
      totalCharge (cycleGraph n) charge = true →
      ∃ π : DAGResProof (tseitinCNF (cycleGraph n) charge),
        π.width ≤ 9 ∧ π.size ≤ 10240 * n) := by
  refine ⟨?_, ?_, ?_, cycleGraph_tseitin_dagRes_linear⟩
  · intro m hm charge hodd
    have hrx := tseitin_resXor_linear_ub (grid3Graph m) charge hodd (grid3Graph_maxDeg_six m)
    have hlb := (grid3_tseitin_dagRes_exp_lb m hm charge hodd).1
    have hnum : (grid3Graph m).numV = m * m * m := rfl
    have hpow : (6 + 1) * (m * m * m) * 2 ^ 6 = 448 * (m * m * m) := by omega
    rw [hnum, hpow] at hrx
    refine ⟨hrx.1, ?_, hlb⟩
    obtain ⟨δ, hδ⟩ := hrx.2
    rw [← Nat.mul_assoc 10 448 (m * m * m), show 10 * 448 = 4480 from rfl] at hδ
    exact ⟨δ, hδ⟩
  · intro n hn charge hodd G
    have hexp := explicit_mgt_tseitin_dagRes_exp_lb n hn charge hodd
    have hrx := tseitin_resXor_linear_ub G charge hodd hexp.1
    have hnum : G.numV = n := rfl
    rw [hnum] at hrx
    exact ⟨hrx.1, hrx.2, hexp.2.2.2.2⟩
  · intro m hm charge hodd
    have hdeg : TseitinHasMaxDeg (grid2Graph m) 4 := rectGridGraph_maxDeg_four m m
    have hrx := tseitin_resXor_linear_ub (grid2Graph m) charge hodd hdeg
    have hpt := grid2_tseitin_phase_transition m hm charge hodd
    refine ⟨hrx.1, hpt.2.1, fun t => (hpt.2.2 t).1⟩

/-! ## Section 3: Parameterized Proof-Complexity Bridge (`ParameterizedProofSystemsCore`) -/

/-- **Bounded Branchwidth Implies `InFPTDAGRes` and `InFPTCP`**:
every unsatisfiable `ParamCNFFamily` whose primal CNF branchwidth is bounded
by `b (ℐ.param n k)` and whose clause count is polynomially bounded by
`g (ℐ.param n k) * (n + ℐ.vars n k + 2) ^ d` lies in both `InFPTDAGRes` and
`InFPTCP` (with `FPT` proof size `5 * g(k) * 2^(3*b(k)/2) * (n + vars + 2)^d`). -/
theorem boundedBranchWidth_paramFamily_inFPTDAGRes (ℐ : ParamCNFFamily)
    (hunsat : ∀ n k : Nat, (ℐ.cnf n k).Unsatisfiable)
    (b : Nat → Nat) (hbw : ∀ n k : Nat, HasCNFBranchWidth (ℐ.cnf n k) (b (ℐ.param n k)))
    (g : Nat → Nat) (d : Nat)
    (hcls : ∀ n k : Nat, (ℐ.cnf n k).length ≤ g (ℐ.param n k) * (n + ℐ.vars n k + 2) ^ d) :
    InFPTDAGRes ℐ ∧ InFPTCP ℐ := by
  have hfpt : InFPTDAGRes ℐ := by
    refine ⟨fun p => 5 * g p * 2 ^ (3 * b p / 2), d, fun n k => ?_⟩
    obtain ⟨π, _, _, hsz⟩ :=
      boundedBranchWidth_dagRes_fpt (ℐ.cnf n k) (hunsat n k) (hbw n k)
    refine ⟨WeightedDAGResProof.ofDAGResProof π, ?_⟩
    change π.size ≤ 5 * g (ℐ.param n k) * 2 ^ (3 * b (ℐ.param n k) / 2) *
      (n + ℐ.vars n k + 2) ^ d
    have hmul : 5 * (ℐ.cnf n k).length * 2 ^ (3 * b (ℐ.param n k) / 2) ≤
        5 * (g (ℐ.param n k) * (n + ℐ.vars n k + 2) ^ d) * 2 ^ (3 * b (ℐ.param n k) / 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 (hcls n k))
    have heq : 5 * (g (ℐ.param n k) * (n + ℐ.vars n k + 2) ^ d) * 2 ^ (3 * b (ℐ.param n k) / 2) =
        5 * g (ℐ.param n k) * 2 ^ (3 * b (ℐ.param n k) / 2) * (n + ℐ.vars n k + 2) ^ d := by
      ring
    exact Nat.le_trans hsz (heq ▸ hmul)
  exact ⟨hfpt, fpt_simulation_chain.2.2.2.2 ℐ hfpt⟩

private theorem two_pow_log2_le_succ (m : Nat) : 2 ^ m.log2 ≤ m + 1 := by
  by_cases hm : m = 0
  · subst hm; decide
  · exact Nat.le_trans (Nat.log2_self_le hm) (Nat.le_succ m)

/-- **XP Quasipolynomial `TreeRes` Bound for Bounded Branchwidth**:
any unsatisfiable `CNF n` formula `F` with `HasCNFBranchWidth F w` admits a
`TreeResProof F` of size `≤ 2 ^ (3 * w + 1) * (F.length + 1) ^ (6 * w)`. -/
theorem boundedBranchWidth_treeRes_xp {n w : Nat} (F : CNF n)
    (hunsat : F.Unsatisfiable) (hbw : HasCNFBranchWidth F w) :
    ∃ t : TreeResProof F, t.tree.size ≤ 2 ^ (3 * w + 1) * (F.length + 1) ^ (6 * w) := by
  obtain ⟨t, _, _, hsz⟩ := boundedBranchWidth_treeRes_ub F hunsat hbw
  refine ⟨t, Nat.le_trans hsz ?_⟩
  have hexp : 3 * w * (2 * F.length.log2 + 1) = (6 * w) * F.length.log2 + 3 * w := by ring
  rw [hexp, Nat.pow_add, Nat.mul_comm (2 ^ (6 * w * F.length.log2)) (2 ^ (3 * w)),
    ← Nat.mul_assoc, ← Nat.pow_succ', Nat.mul_comm (6 * w) F.length.log2, Nat.pow_mul]
  have hlog := Nat.pow_le_pow_left (two_pow_log2_le_succ F.length) (6 * w)
  exact Nat.mul_le_mul_left _ hlog

/-- **Constant-Branchwidth Families Lie in `InFPTTreeRes` (and `InFPTDAGRes`, `InFPTCP`)**:
whenever a parameterized CNF family has primal branchwidth bounded by a
constant `w₀` independent of `(n, k)` and polynomial clause count, the XP
`TreeRes` bound collapses to true `InFPTTreeRes`. -/
theorem boundedConstBranchWidth_paramFamily_inFPTTreeRes (ℐ : ParamCNFFamily)
    (hunsat : ∀ n k : Nat, (ℐ.cnf n k).Unsatisfiable)
    (w₀ : Nat) (hbw : ∀ n k : Nat, HasCNFBranchWidth (ℐ.cnf n k) w₀)
    (g : Nat → Nat) (d : Nat)
    (hcls : ∀ n k : Nat, (ℐ.cnf n k).length ≤ g (ℐ.param n k) * (n + ℐ.vars n k + 2) ^ d) :
    InFPTTreeRes ℐ ∧ InFPTDAGRes ℐ ∧ InFPTCP ℐ := by
  have htree : InFPTTreeRes ℐ := by
    refine ⟨fun p => 2 ^ (3 * w₀ + 1) * (g p + 1) ^ (6 * w₀), d * (6 * w₀), fun n k => ?_⟩
    obtain ⟨t, hsz⟩ := boundedBranchWidth_treeRes_xp (ℐ.cnf n k) (hunsat n k) (hbw n k)
    refine ⟨WeightedTreeResProof.ofTreeResProof t, ?_⟩
    change t.tree.size ≤ 2 ^ (3 * w₀ + 1) * (g (ℐ.param n k) + 1) ^ (6 * w₀) *
      (n + ℐ.vars n k + 2) ^ (d * (6 * w₀))
    set B := n + ℐ.vars n k + 2
    have hB1 : 1 ≤ B ^ d := Nat.one_le_pow d B (by omega)
    have hlen : (ℐ.cnf n k).length + 1 ≤ (g (ℐ.param n k) + 1) * B ^ d := by
      have hc : (ℐ.cnf n k).length ≤ g (ℐ.param n k) * B ^ d := hcls n k
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add hc hB1
    have hpow := Nat.pow_le_pow_left hlen (6 * w₀)
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    have hmul := Nat.mul_le_mul_left (2 ^ (3 * w₀ + 1)) hpow
    rw [← Nat.mul_assoc] at hmul
    exact Nat.le_trans hsz hmul
  exact ⟨htree, fpt_simulation_chain.2.2.2.1 ℐ htree,
    fpt_simulation_chain.2.2.2.2 ℐ (fpt_simulation_chain.2.2.2.1 ℐ htree)⟩

private theorem xorList_false_of_all {α : Type} (f : α → Bool) :
    ∀ xs : List α, (∀ x ∈ xs, f x = false) → xorList f xs = false
  | [], _ => rfl
  | x :: xs, hall => by
      simp only [xorList, hall x List.mem_cons_self, Bool.false_xor]
      exact xorList_false_of_all f xs (fun y hy => hall y (List.mem_cons_of_mem _ hy))

private theorem unitZeroCharge_totalCharge (G : TseitinGraph) {m : Nat}
    (hV : G.numV = m + 1) :
    totalCharge G (fun i => decide (i.val = 0)) = true := by
  have hgen : ∀ (k : Nat) (hk : k = m + 1),
      xorList (fun i : Fin k => decide (i.val = 0)) (List.finRange k) = true := by
    intro k hk
    subst hk
    rw [List.finRange_succ]
    dsimp only [xorList]
    have hfa : ∀ y ∈ (List.finRange m).map Fin.succ, decide (y.val = 0) = false := by
      intro y hy
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
      simp
    rw [xorList_false_of_all _ _ hfa]
    simp
  exact hgen G.numV hV

/-- Parameterized family of odd-charge Tseitin instances on `(k + 1) × (n + 1)`
grid strips `stripGraph (k + 1) (n + 1)` (parameter `k`). -/
def stripGraphTseitinParamFamily : ParamCNFFamily where
  vars := fun n k => (stripGraph (k + 1) (n + 1)).numE
  cnf := fun n k => tseitinCNF (stripGraph (k + 1) (n + 1)) (fun i => decide (i.val = 0))
  param := fun _ k => k

/-- `stripGraphTseitinParamFamily` lies in both `InFPTDAGRes` and `InFPTCP`. -/
theorem stripGraphTseitinParamFamily_inFPTDAGRes :
    InFPTDAGRes stripGraphTseitinParamFamily ∧ InFPTCP stripGraphTseitinParamFamily := by
  have hfpt : InFPTDAGRes stripGraphTseitinParamFamily := by
    refine ⟨fun k => 5 * (k + 1) * 2 ^ (6 * k + 16), 1, fun n k => ?_⟩
    have hV : (stripGraph (k + 1) (n + 1)).numV = k * n + k + n + 1 := by
      change (k + 1) * (n + 1) = k * n + k + n + 1
      ring
    have hodd : totalCharge (stripGraph (k + 1) (n + 1)) (fun i => decide (i.val = 0)) = true :=
      unitZeroCharge_totalCharge (stripGraph (k + 1) (n + 1)) hV
    obtain ⟨π, _, hsz⟩ := stripGraph_tseitin_dagRes_linear (k + 1) (n + 1) _ hodd
    refine ⟨WeightedDAGResProof.ofDAGResProof π, ?_⟩
    change π.size ≤ 5 * (k + 1) * 2 ^ (6 * k + 16) *
      (n + (stripGraph (k + 1) (n + 1)).numE + 2) ^ 1
    have hpow : 6 * (k + 1) + 10 = 6 * k + 16 := by omega
    rw [hpow] at hsz
    have hn : n + 1 ≤ n + (stripGraph (k + 1) (n + 1)).numE + 2 := by omega
    have hkn : (k + 1) * (n + 1) ≤ (k + 1) * (n + (stripGraph (k + 1) (n + 1)).numE + 2) :=
      Nat.mul_le_mul_left (k + 1) hn
    have hmul : 5 * ((k + 1) * (n + 1)) * 2 ^ (6 * k + 16) ≤
        5 * (k + 1) * 2 ^ (6 * k + 16) * (n + (stripGraph (k + 1) (n + 1)).numE + 2) ^ 1 := by
      rw [Nat.pow_one]
      have h1 := Nat.mul_le_mul_left 5 (Nat.mul_le_mul_right (2 ^ (6 * k + 16)) hkn)
      calc 5 * ((k + 1) * (n + 1)) * 2 ^ (6 * k + 16)
          = 5 * (((k + 1) * (n + 1)) * 2 ^ (6 * k + 16)) := Nat.mul_assoc _ _ _
        _ ≤ 5 * (((k + 1) * (n + (stripGraph (k + 1) (n + 1)).numE + 2)) * 2 ^ (6 * k + 16)) := h1
        _ = 5 * (k + 1) * 2 ^ (6 * k + 16) *
            (n + (stripGraph (k + 1) (n + 1)).numE + 2) := by ring
    exact Nat.le_trans hsz hmul
  exact ⟨hfpt, fpt_simulation_chain.2.2.2.2 stripGraphTseitinParamFamily hfpt⟩

/-- Parameterized family of odd-charge Tseitin instances on `(n + 2)`-vertex
cycles `cycleGraph (n + 2)`. -/
def cycleTseitinParamFamily : ParamCNFFamily where
  vars := fun n _ => (cycleGraph (n + 2)).numE
  cnf := fun n _ => tseitinCNF (cycleGraph (n + 2)) (fun i => decide (i.val = 0))
  param := fun _ k => k

/-- `cycleTseitinParamFamily` lies in `InFPTDAGRes` and `InFPTCP` with linear size. -/
theorem cycleTseitinParamFamily_inFPTDAGRes :
    InFPTDAGRes cycleTseitinParamFamily ∧ InFPTCP cycleTseitinParamFamily := by
  have hfpt : InFPTDAGRes cycleTseitinParamFamily := by
    refine ⟨fun _ => 10240, 1, fun n k => ?_⟩
    have hodd : totalCharge (cycleGraph (n + 2)) (fun i => decide (i.val = 0)) = true :=
      unitZeroCharge_totalCharge (cycleGraph (n + 2)) (m := n + 1) rfl
    obtain ⟨π, _, hsz⟩ := cycleGraph_tseitin_dagRes_linear (n + 2) _ hodd
    refine ⟨WeightedDAGResProof.ofDAGResProof π, ?_⟩
    change π.size ≤ 10240 * (n + (cycleGraph (n + 2)).numE + 2) ^ 1
    rw [Nat.pow_one]
    exact Nat.le_trans hsz (Nat.mul_le_mul_left 10240 (by omega))
  exact ⟨hfpt, fpt_simulation_chain.2.2.2.2 cycleTseitinParamFamily hfpt⟩

private def constChainCNF (n : Nat) : CNF (n + 1) :=
  [[⟨⟨0, Nat.zero_lt_succ n⟩, true⟩], [⟨⟨0, Nat.zero_lt_succ n⟩, false⟩]]

private theorem constChainCNF_unsat (n : Nat) : (constChainCNF n).Unsatisfiable := by
  intro a
  simp only [constChainCNF, CNF.eval, List.all_cons, List.all_nil, Bool.and_true]
  simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval]
  cases a ⟨0, Nat.zero_lt_succ n⟩ <;> rfl

private theorem cutOrder_le_one_of_all_eq (H : FiniteHypergraph) (A : List (Fin H.numE))
    (v₀ : Fin H.numV) (hall : ∀ v ∈ cutBoundary H A, v = v₀) :
    cutOrder H A ≤ 1 := by
  dsimp only [cutOrder]
  have hnd : (cutBoundary H A).Nodup := canonSubset_nodup _ _
  cases hcb : cutBoundary H A with
  | nil => simp
  | cons a rest =>
      cases rest with
      | nil => simp
      | cons b _ =>
          exfalso
          have ha : a = v₀ := hall a (by rw [hcb]; exact List.mem_cons_self)
          have hb : b = v₀ := hall b (by rw [hcb]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          rw [hcb] at hnd
          exact (List.nodup_cons.mp hnd).1 (by rw [ha, hb]; exact List.mem_cons_self)

private theorem constChainCNF_hasBranchWidth (n : Nat) :
    HasCNFBranchWidth (constChainCNF n) 1 := by
  have hnumE : (cnfHypergraph (constChainCNF n)).numE = 2 := rfl
  let e0 : Fin (cnfHypergraph (constChainCNF n)).numE := ⟨0, by rw [hnumE]; decide⟩
  let e1 : Fin (cnfHypergraph (constChainCNF n)).numE := ⟨1, by rw [hnumE]; decide⟩
  let bt : BTree (Fin (cnfHypergraph (constChainCNF n)).numE) := .node (.leaf e0) (.leaf e1)
  have hnd : bt.leaves.Nodup := by
    refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_singleton e1⟩
    rcases List.mem_singleton.mp h with heq
    have := congrArg Fin.val heq
    cases this
  have hcov : ∀ e : Fin (cnfHypergraph (constChainCNF n)).numE, e ∈ bt.leaves := by
    intro e
    rcases e with ⟨i, hi⟩
    have hi2 : i < 2 := hi
    interval_cases i
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  have hbd : (⟨some bt, Iff.intro (fun h => by cases h) (fun h => by cases h), hnd, hcov⟩ :
      BranchDecomp (cnfHypergraph (constChainCNF n))).width ≤ 1 := by
    dsimp only [BranchDecomp.width, bt]
    rw [BTree.internalOrder_le_iff]
    refine ⟨?_, ?_, Nat.zero_le 1, Nat.zero_le 1⟩
    · refine cutOrder_le_one_of_all_eq _ [e0] ⟨0, Nat.zero_lt_succ n⟩ ?_
      intro v hv
      rw [mem_cutBoundary_iff] at hv
      obtain ⟨⟨e, he, hinc⟩, _⟩ := hv
      rcases List.mem_singleton.mp he with rfl
      obtain ⟨lt, hlt, rfl⟩ := (cnfHypergraph_inc_iff (constChainCNF n) e0 v).mp hinc
      rcases List.mem_singleton.mp hlt with rfl
      rfl
    · refine cutOrder_le_one_of_all_eq _ [e1] ⟨0, Nat.zero_lt_succ n⟩ ?_
      intro v hv
      rw [mem_cutBoundary_iff] at hv
      obtain ⟨⟨e, he, hinc⟩, _⟩ := hv
      rcases List.mem_singleton.mp he with rfl
      obtain ⟨lt, hlt, rfl⟩ := (cnfHypergraph_inc_iff (constChainCNF n) e1 v).mp hinc
      rcases List.mem_singleton.mp hlt with rfl
      rfl
  exact ⟨_, hbd⟩

/-- Concrete constant-branchwidth parameterized CNF family witnessing
`InFPTTreeRes`, `InFPTDAGRes`, and `InFPTCP` via
`boundedConstBranchWidth_paramFamily_inFPTTreeRes`. -/
def constChainParamFamily : ParamCNFFamily where
  vars := fun n _ => n + 1
  cnf := fun n _ => constChainCNF n
  param := fun _ k => k

/-- `constChainParamFamily` lies in `InFPTTreeRes`, `InFPTDAGRes`, and `InFPTCP`. -/
theorem constChainParamFamily_inFPTTreeRes :
    InFPTTreeRes constChainParamFamily ∧
    InFPTDAGRes constChainParamFamily ∧
    InFPTCP constChainParamFamily :=
  boundedConstBranchWidth_paramFamily_inFPTTreeRes constChainParamFamily
    (fun n _ => constChainCNF_unsat n) 1 (fun n _ => constChainCNF_hasBranchWidth n)
    (fun _ => 2) 0 (fun _ _ => by simp [constChainParamFamily, constChainCNF])

/-- **Parameterized Proof-Complexity Bridge (`boundedBranchWidth_fpt_simulation_bridge`)**:
connects bounded-branchwidth resolution upper bounds directly to the
`ParameterizedProofSystemsCore` `FPT` hierarchy `FPTTreeRes ≤_fpt FPTDAGRes ≤_fpt FPTCP`,
general parameterized membership theorems, and concrete bounded-treewidth
Tseitin families. -/
theorem boundedBranchWidth_fpt_simulation_bridge :
    (FPTPSimulates fptDAGResSystem fptTreeResSystem ∧
     FPTPSimulates fptCPSystem fptDAGResSystem ∧
     FPTPSimulates fptCPSystem fptTreeResSystem) ∧
    (∀ (ℐ : ParamCNFFamily), (∀ n k, (ℐ.cnf n k).Unsatisfiable) →
      ∀ (b : Nat → Nat), (∀ n k, HasCNFBranchWidth (ℐ.cnf n k) (b (ℐ.param n k))) →
      ∀ (g : Nat → Nat) (d : Nat),
      (∀ n k, (ℐ.cnf n k).length ≤ g (ℐ.param n k) * (n + ℐ.vars n k + 2) ^ d) →
      InFPTDAGRes ℐ ∧ InFPTCP ℐ) ∧
    (InFPTDAGRes stripGraphTseitinParamFamily ∧ InFPTCP stripGraphTseitinParamFamily) ∧
    (InFPTDAGRes cycleTseitinParamFamily ∧ InFPTCP cycleTseitinParamFamily) ∧
    (InFPTTreeRes constChainParamFamily ∧ InFPTDAGRes constChainParamFamily) :=
  ⟨⟨fpt_simulation_chain.1, fpt_simulation_chain.2.1, fpt_simulation_chain.2.2.1⟩,
   boundedBranchWidth_paramFamily_inFPTDAGRes,
   stripGraphTseitinParamFamily_inFPTDAGRes,
   cycleTseitinParamFamily_inFPTDAGRes,
   ⟨constChainParamFamily_inFPTTreeRes.1, constChainParamFamily_inFPTTreeRes.2.1⟩⟩

/-! ## Section 4: Master Branchwidth–Resolution Dichotomy Atlas -/

/-- **Alekhnovich–Razborov Branchwidth–Resolution Grand Atlas**:
synthesizes the full constructive formalization across all four modules:
1. **FPT Resolution Upper Bounds**: `DAGRes` FPT (`5 * |F| * 2^(3w/2)`),
   `TreeRes` / `RegularRes` quasipolynomial FPT (`2^(O(w * log |F|))`), and
   `O(|V| * 2^(O(Δ * tw)))` bounded-treewidth Tseitin linear upper bounds.
2. **Tight Tseitin Width Equivalence**: `W_Res(Tseitin(G, χ)) = Θ_Δ(bw(G)) = Θ_Δ(tw(G))`.
3. **Atserias–Dalmau Consistency & Pebble Equivalence**: Spoiler wins at
   `3 * w / 2 + 1`, while connected Tseitin graphs with `cw(G) > 3 * k` (`k ≥ Δ`)
   yield `(k + 1)`-consistency families (`Ω(m)` on 2D grids, `Ω(N^{2/3})` on
   3D grids, `Ω(n)` on explicit MGT expanders).
4. **2D / 3D / Expander Separation & `Res(⊕)` Dichotomy**: 2D grids exhibit
   `Θ(m)` width and `2^Ω(m)` `TreeRes` vs. `O(m^2 * 2^O(m))` `DAGRes`; 3D grids
   and explicit MGT expanders admit `2^Ω(N^{1/3})` and `2^Ω(n)` `DAGRes` lower
   bounds versus `2 * |V| + 1` `ParityExtendedResProof` and `O(|V|^2)`
   `DAGResXorProof` upper bounds.
5. **Parameterized Proof-Complexity Bridge**: bounded-branchwidth families lie
   in `InFPTDAGRes` and `InFPTCP`, witnessed concretely by `stripGraphTseitinParamFamily`
   and `cycleTseitinParamFamily`. -/
theorem alekhnovich_razborov_branchwidth_resolution_grand_atlas :
    (∀ {n w : Nat} (F : CNF n), F.Unsatisfiable → HasCNFBranchWidth F w →
      (∃ π : DAGResProof F, narrowWidth π ≤ 3 * w / 2 ∧
        π.width ≤ max (3 * w / 2) (cnfWidth F) ∧ π.size ≤ 5 * F.length * 2 ^ (3 * w / 2)) ∧
      (∃ t : TreeResProof F, t.tree.size ≤ 2 * 2 ^ (3 * w * (2 * F.length.log2 + 1))) ∧
      (∃ ρ : RegularResProof F, ρ.size ≤ 2 * 2 ^ (3 * w * (2 * F.length.log2 + 1)))) ∧
    (∀ (G : TseitinGraph) (charge : Fin G.numV → Bool),
      IsConnected G → totalCharge G charge = true →
      ∀ {Δ : Nat}, TseitinHasMaxDeg G Δ →
      (∀ π : DAGResProof (tseitinCNF G charge),
        branchWidth (tseitinToHypergraph G) ≤ 3 * π.width ∧
        carvingWidth G ≤ 3 * π.width ∧
        treeWidth (tseitinToHypergraph G) ≤ max 1 (9 * π.width / 2)) ∧
      (∃ π₀ : DAGResProof (tseitinCNF G charge),
        π₀.width ≤ max (3 * (Δ * max 1 (branchWidth (tseitinToHypergraph G))) / 2) Δ ∧
        π₀.size ≤ 5 * G.numV *
          2 ^ (Δ + 3 * (Δ * max 1 (branchWidth (tseitinToHypergraph G))) / 2)) ∧
      (∃ p1 : DAGResProof (tseitinCNF G charge),
        p1.width ≤ max (3 * (Δ * max 1 (treeWidth (tseitinToHypergraph G) + 1)) / 2) Δ ∧
        p1.size ≤ 5 * G.numV *
          2 ^ (Δ + 3 * (Δ * max 1 (treeWidth (tseitinToHypergraph G) + 1)) / 2))) ∧
    (∀ {n w : Nat} (F : CNF n), F.Unsatisfiable → HasCNFBranchWidth F w →
      HasNarrowWidthRefutation F (3 * w / 2) ∧
      SpoilerWinsPebbleGame F (3 * w / 2 + 1) ∧
      IsEmpty (KConsistencyFamily F (3 * w / 2 + 1))) ∧
    (∀ (G : TseitinGraph) (charge : Fin G.numV → Bool),
      IsConnected G → totalCharge G charge = true →
      ∀ {Δ k : Nat}, TseitinHasMaxDeg G Δ → Δ ≤ k → 3 * k < carvingWidth G →
      Nonempty (KConsistencyFamily (tseitinCNF G charge) (k + 1)) ∧
      ¬ SpoilerWinsPebbleGame (tseitinCNF G charge) (k + 1)) ∧
    (∀ (m : Nat), 2 ≤ m → ∀ charge : Fin (grid3Graph m).numV → Bool,
      totalCharge (grid3Graph m) charge = true →
      (∃ π : ParityExtendedResProof (tseitinCNF (grid3Graph m) charge),
        π.size ≤ 2 * (m * m * m) + 1) ∧
      (∃ δ : DAGResXorProof (tseitinCNF (grid3Graph m) charge),
        δ.size ≤ (4480 * (m * m * m) + 4) * (2 * (m * m * m) + 1) + 1) ∧
      (∀ ρ : DAGResProof (tseitinCNF (grid3Graph m) charge),
        m * m / 9 ≤ ρ.width ∧
        2 ^ ((m * m / 9 - 6) ^ 2 / (24 * (m * m * m))) ≤ ρ.size)) ∧
    (∀ (n : Nat), 64 ≤ n →
      ∀ charge : Fin (simpleGraphToTseitin (explicitMGTGraph n)).numV → Bool,
      totalCharge (simpleGraphToTseitin (explicitMGTGraph n)) charge = true →
      let G := simpleGraphToTseitin (explicitMGTGraph n)
      (∃ π : ParityExtendedResProof (tseitinCNF G charge), π.size ≤ 2 * n + 1) ∧
      (∃ δ : DAGResXorProof (tseitinCNF G charge),
        δ.size ≤ (10 * (23 * n * 2 ^ 22) + 4) * (2 * n + 1) + 1) ∧
      (∀ ρ : DAGResProof (tseitinCNF G charge),
        n / 93 ≤ ρ.width ∧
        2 ^ ((n / 93 - 22) ^ 2 / (176 * n)) ≤ ρ.size)) ∧
    (InFPTDAGRes stripGraphTseitinParamFamily ∧ InFPTCP stripGraphTseitinParamFamily ∧
     InFPTDAGRes cycleTseitinParamFamily ∧ InFPTCP cycleTseitinParamFamily ∧
     InFPTTreeRes constChainParamFamily) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n w F hunsat hbw
    obtain ⟨π, hnw, hw, hsz⟩ := boundedBranchWidth_dagRes_fpt F hunsat hbw
    obtain ⟨t, _, _, htsz⟩ := boundedBranchWidth_treeRes_ub F hunsat hbw
    obtain ⟨ρ, hρsz⟩ := boundedBranchWidth_regularRes_ub F hunsat hbw
    exact ⟨⟨π, hnw, hw, hsz⟩, ⟨t, htsz⟩, ⟨ρ, hρsz⟩⟩
  · intro G charge hconn hodd Δ hdeg
    have hbw := alekhnovich_razborov_tseitin_width_eq_theta_bw G charge hconn hodd hdeg
    have htw := alekhnovich_razborov_tseitin_width_eq_theta_tw G charge hconn hodd hdeg
    refine ⟨fun π => ⟨(hbw.1 π).1, (hbw.1 π).2, htw.1 π⟩, hbw.2, htw.2⟩
  · intro n w F hunsat hbw
    have hs := bounded_branchWidth_spoiler_wins F hunsat hbw
    exact ⟨hs.1, hs.2.1, hs.2.2.1⟩
  · intro G charge hconn hodd Δ k hdeg hk_lo hk_hi
    have hk := kConsistencyFamily_of_high_carvingWidth G charge hconn hodd hdeg hk_lo hk_hi
    exact ⟨hk.1, hk.2.1⟩
  · exact tseitin_dagRes_vs_resXor_dichotomy.1
  · exact tseitin_dagRes_vs_resXor_dichotomy.2.1
  · exact ⟨stripGraphTseitinParamFamily_inFPTDAGRes.1,
      stripGraphTseitinParamFamily_inFPTDAGRes.2,
      cycleTseitinParamFamily_inFPTDAGRes.1,
      cycleTseitinParamFamily_inFPTDAGRes.2,
      constChainParamFamily_inFPTTreeRes.1⟩

end PNP.BranchWidthResolutionDichotomyAtlas
