/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ABERes2BottleneckCore
import PNP.SBIKDNFResolutionLowerBounds
import PNP.HastadGridTseitinLowerBound
import PNP.ChvatalSzemerediRandomResLB
import PNP.BoundaryExpanderKCNFCore
import PNP.KrajicekResKWPHPExpanderCore
import PNP.MultilinearTseitinAndSeparations

/-!
# Exponential `Res(2)` Lower Bounds for Bounded-Degree `3`-CNF and Expander Contradictions

This module collects unconditional exponential lower bounds for `2`-DNF Resolution `Res(2)`
(`PNP.ABERes2BottleneckCore.Res2Proof`) on explicit bounded-degree and expander contradictions, in
the setting of Atserias, Bonet, and Esteban (*Lower Bounds for the Weak Pigeonhole Principle and
Random Formulas Beyond Resolution*, *Information and Computation* 176(2):136–152, 2002,
`doi:10.1006/inco.2002.3114`), and places them next to the DAG-like Resolution lower bounds for
random `3`-CNFs and the polynomial upper bounds of parity-based systems on Tseitin formulas.

## Main results

1. **An explicit `3`-CNF (`res2_benSasson_tseitin_poly_form`, `res2_benSasson_tseitin_exp_lb`).**
   The Tseitin contradiction `benSassonTseitin n` on Ben-Sasson's bounded-degree graph (maximum
   degree `3`, so every clause has width `≤ 3`) requires `Res(2)` refutations of size
   `2 ^ (⌊n ^ (1 / 5 ^ 6)⌋ / 8)` for all large `n`. The bound holds for every `Res(k)` with the same
   exponent, since `Res(k)` refutations compile into depth-`1` `AC⁰`-Frege refutations with
   polynomial overhead independent of `k`, and the library proves an exponential depth-`1`
   `AC⁰`-Frege lower bound for these formulas. The same formulas have polynomial-size
   Nullstellensatz refutations over `𝔽₂` and polynomial-size depth-`6` `AC⁰[2]`-Frege refutations.
2. **The torus (`res2_torus_tseitin_lb`).** The `N × N` torus Tseitin formula (width `≤ 4`), whose
   graph has edge expansion `≥ N / 9` on balanced vertex sets, requires `Res(2)` size
   `2 ^ ⌊((N - 3) / 3) ^ (1 / 5 ^ 7)⌋ / (1585 * 200)` up to the polynomial term
   `(|π| + |cnf| + 2) ^ 4`, while it has linear-size `Res(⊕)` refutations.
3. **XOR-lifted expander Tseitin formulas (`res2_lifted_expander_tseitin_lb`).** Over the explicit
   Margulis–Gabber–Galil expander with `R ^ 10` vertices, the XOR-lifted Tseitin formula requires
   `Res(2)` size `> 2 ^ (R ^ 5 - 2)` for every `R ≥ 14287000`; this is the `k = 2` instance of the
   library's small-restriction switching lower bound.
4. **Random `3`-CNFs (`random_3cnf_dagRes_contrast`).** For density `Δ ≥ 6` and large `n`, every
   formula in the high-probability set `goodRandomKCNFs n 3 Δ` is unsatisfiable and requires
   DAG-like Resolution width `≥ n / c` and size `≥ 2 ^ (n / c')`. Since `Res(2)` `p`-simulates
   DAG-like Resolution and not conversely, these are lower bounds for a strictly weaker system.

**Scope.** The `Res(2)` lower bounds above are obtained from library results (bounded-depth Frege
lower bounds and the small-restriction switching lemma), not from the random-restriction argument
of the paper. The paper's exponential `Res(2)` lower bound for random `3`-CNFs is not derived here:
for random formulas only the DAG-like Resolution lower bound is stated, and the bottleneck theorem
`PNP.ABERes2BottleneckCore.abe_res2_bottleneck_lower_bound` reduces the `Res(2)` bound to a
counting hypothesis that is not proved for random formulas. Ben-Sasson's graph and the torus are
bounded-degree graphs, not expanders; the only expander-based `Res(2)` bound here is item 3, whose
formulas are XOR-lifted and therefore not `3`-CNFs.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ABERes2RandomAndExpanderLB

open scoped Classical
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.BussFregePHP
open PNP.DAGResolutionWidthSize
open PNP.ResKCoreAndHierarchy
open PNP.ResKSwitchingCore
open PNP.ResKSwitchingAndSeparations
open PNP.SBISmallRestrictionCore
open PNP.SBIKDNFResolutionLowerBounds
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.AC0FregePHPLowerBound
open PNP.AC0FregeTseitinCore
open PNP.AC0FregeTseitinSeparations
open PNP.AC02FregeWRPBarrier
open PNP.GridTseitinBlockAndKTreeCore
open PNP.HastadGridTseitinLowerBound
open PNP.ChvatalSzemerediRandomResLB
open PNP.RandomKCNFExpansionConcentrationCore
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.BoundaryExpanderKCNFCore
open PNP.KrajicekResKWPHPExpanderCore
open PNP.AlgebraicProofCore
open PNP.MultilinearTseitinAndSeparations
open PNP.ABERes2BottleneckCore

/-! ## Section 1: Arithmetic for Extracting Clean Exponents -/

/-- **Clean exponent extraction.** If `2 ^ r ≤ 200 * (S + Q + 2) ^ 4` with `24 ≤ r` and
`Q + 2 ≤ 2 ^ (r / 8)`, then `2 ^ (r / 8) ≤ S`. -/
theorem pow_div8_le_of_poly {r S Q : Nat} (hr : 24 ≤ r) (hQ : Q + 2 ≤ 2 ^ (r / 8))
    (h : 2 ^ r ≤ 200 * (S + Q + 2) ^ 4) : 2 ^ (r / 8) ≤ S := by
  by_contra hlt
  have hS : S < 2 ^ (r / 8) := Nat.lt_of_not_le hlt
  have hX : S + Q + 2 < 2 * 2 ^ (r / 8) := by omega
  have hX4 : (S + Q + 2) ^ 4 < (2 * 2 ^ (r / 8)) ^ 4 := Nat.pow_lt_pow_left hX (by decide)
  have hpow : (2 * 2 ^ (r / 8)) ^ 4 = 2 ^ (4 * (r / 8) + 4) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm (r / 8) 4]
    ring_nf
  have h12 : 200 * 2 ^ (4 * (r / 8) + 4) < 2 ^ (4 * (r / 8) + 12) := by
    have e1 : 2 ^ (4 * (r / 8) + 4 + 8) = 2 ^ (4 * (r / 8) + 4) * 2 ^ 8 := Nat.pow_add _ _ _
    have e2 : (2 : Nat) ^ 8 = 256 := by norm_num
    have e3 : 4 * (r / 8) + 4 + 8 = 4 * (r / 8) + 12 := by omega
    rw [e3, e2] at e1
    have : 0 < 2 ^ (4 * (r / 8) + 4) := Nat.two_pow_pos _
    omega
  have hle : 2 ^ (4 * (r / 8) + 12) ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
  have : 200 * (S + Q + 2) ^ 4 < 2 ^ r := by
    rw [hpow] at hX4
    calc 200 * (S + Q + 2) ^ 4 < 200 * 2 ^ (4 * (r / 8) + 4) := by omega
      _ < 2 ^ (4 * (r / 8) + 12) := h12
      _ ≤ 2 ^ r := hle
  omega

/-- **Polynomial threshold for `n`-th roots.** For every exponent `E ≥ 1` there is `R₁ ≥ 24` such
that, whenever `R₁ ≤ r` and `n < (r + 1) ^ E`, the polynomial `64 * (n + 2) ^ 2 + 2` is at most
`2 ^ (r / 8)`. -/
theorem poly_le_two_pow_div8 (E : Nat) (hE : 1 ≤ E) :
    ∃ R₁ : Nat, 24 ≤ R₁ ∧ ∀ r n : Nat, R₁ ≤ r → n < (r + 1) ^ E →
      64 * (n + 2) ^ 2 + 2 ≤ 2 ^ (r / 8) := by
  obtain ⟨R₀, hR₀, hpoly⟩ := kr_exists_poly_le_two_pow_forall (16 ^ E) E
  refine ⟨8 * R₀ + 24, by omega, fun r n hr hn => ?_⟩
  generalize hB : 16 ^ E = B at hpoly
  set x := r / 8 with hx
  have hxR : R₀ ≤ x := by omega
  have hx2 : 2 ≤ x := by omega
  have hP := hpoly x hxR
  have h1 : n + 2 ≤ (r + 2) ^ E := by
    have hlt : (r + 1) ^ E < (r + 2) ^ E := Nat.pow_lt_pow_left (by omega) (by omega)
    omega
  have h2 : r + 2 ≤ 16 * x := by omega
  have h3 : (r + 2) ^ E ≤ B * x ^ E := by
    rw [← hB, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left h2 E
  have hxE : 1 ≤ x ^ E := Nat.one_le_pow _ _ (by omega)
  have hB1 : 1 ≤ B := by rw [← hB]; exact Nat.one_le_pow _ _ (by decide)
  have h4 : (n + 2) ^ 2 ≤ (B * x ^ E) ^ 2 := Nat.pow_le_pow_left (Nat.le_trans h1 h3) 2
  have h5 : 1 ≤ (B * x ^ E) ^ 2 := Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (by omega))
  have h6 : (800 * B * x ^ E) ^ 2 = 640000 * (B * x ^ E) ^ 2 := by ring
  have h7 : 2 ^ (x - 1) ≤ 2 ^ x := Nat.pow_le_pow_right (by decide) (by omega)
  rw [h6] at hP
  omega

/-! ## Section 2: Size of Bounded-Degree Tseitin Formulas -/

/-- **Size of degree-`3` Tseitin formulas.** If every vertex of `G` has degree at most `3` and
every clause of `tseitinCNF G charge` has at most `3` literals, then the formula has total size at
most `32 * G.numV`. -/
theorem tseitinCNF_cnfSize_le_deg3 (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hdeg : ∀ v : Fin G.numV, (incEdges G v).length ≤ 3)
    (hwidth : ∀ c ∈ tseitinCNF G charge, c.length ≤ 3) :
    cnfSize (tseitinCNF G charge) ≤ 32 * G.numV := by
  have hflat : ∀ vs : List (Fin G.numV),
      (vs.flatMap fun v => parityClausesAux (incEdges G v) (charge v)).length ≤ 8 * vs.length := by
    intro vs
    induction vs with
    | nil => simp
    | cons v rest ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        have hv : (parityClausesAux (incEdges G v) (charge v)).length ≤ 8 :=
          Nat.le_trans (parityClausesAux_length_le_pow _ _)
            (Nat.pow_le_pow_right (by decide) (hdeg v))
        omega
  have hlen : (tseitinCNF G charge).length ≤ 8 * G.numV := by
    have := hflat (List.finRange G.numV)
    rwa [List.length_finRange] at this
  have hw : ∀ c ∈ tseitinCNF G charge, c.length + 1 ≤ 4 := by
    intro c hc
    have := hwidth c hc
    omega
  have hsz := cnfSize_le 4 (tseitinCNF G charge) hw
  omega

/-- The Ben-Sasson Tseitin formula has size at most `64 * (n + 2) ^ 2`. -/
theorem benSassonTseitin_cnfSize_bound (n : Nat) :
    cnfSize (benSassonTseitin n) ≤ 64 * (n + 2) ^ 2 := by
  have h := tseitinCNF_cnfSize_le_deg3 (benSassonGraph n) (benSassonCharge n)
    (benSassonGraph_degree_le_three n) (benSassonTseitin_width_le n)
  have hV : (benSassonGraph n).numV ≤ 2 * (n + 2) ^ 2 := by
    change 2 * ((n + 1) * n) ≤ 2 * (n + 2) ^ 2
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by omega) (by omega))
  change cnfSize (tseitinCNF (benSassonGraph n) (benSassonCharge n)) ≤ 64 * (n + 2) ^ 2
  omega

/-! ## Section 3: An Explicit `3`-CNF: Ben-Sasson's Bounded-Degree Tseitin Formula -/

/-- The root exponent `5 ^ (1 + 5) = 5 ^ 6` in the depth-`1` bounded-depth Frege lower bound,
written exactly as in the library statement. -/
abbrev bsRootExp : Nat := 5 ^ (1 + 5)

/-- The size threshold `(200 * (5 ^ 5) ^ 2) ^ (5 ^ 6)` of the depth-`1` lower bound, written
exactly as in the library statement. -/
abbrev bsThreshold : Nat := (200 * (5 ^ (1 + 4)) ^ 2) ^ 5 ^ (1 + 5)

/-- `benSassonTseitin n` is an unsatisfiable `3`-CNF for every `n ≥ 1`. -/
theorem benSasson_is_unsat_3cnf (n : Nat) (hn : 1 ≤ n) :
    (benSassonTseitin n).Unsatisfiable ∧ ∀ c ∈ benSassonTseitin n, c.length ≤ 3 :=
  ⟨benSassonTseitin_unsat hn, benSassonTseitin_width_le n⟩

/-- **Polynomial form of the `Res(k)` lower bound.** For every `k` and every `n ≥ bsThreshold`,
every `Res(k)` refutation `π` of `benSassonTseitin n` satisfies
`2 ^ ⌊n ^ (1 / 5 ^ 6)⌋ ≤ 200 * (|π| + 64 * (n + 2) ^ 2 + 2) ^ 4`. -/
theorem resK_benSasson_tseitin_poly_form (k n : Nat) (hn : bsThreshold ≤ n)
    (π : ResKProof k (benSassonTseitin n)) :
    2 ^ natRoot bsRootExp n ≤ 200 * (π.symbolSize + 64 * (n + 2) ^ 2 + 2) ^ 4 := by
  obtain ⟨π', hπ'⟩ := resK_to_ac0Frege (d := 1) (le_refl 1) π
  obtain ⟨_, hlb⟩ := ac0Frege_tseitin_exponential_lower_bound 1 n hn π'
  have hc := benSassonTseitin_cnfSize_bound n
  calc 2 ^ natRoot bsRootExp n ≤ π'.symbolSize := hlb
    _ ≤ 200 * (π.symbolSize + cnfSize (benSassonTseitin n) + 2) ^ 4 := hπ'
    _ ≤ 200 * (π.symbolSize + 64 * (n + 2) ^ 2 + 2) ^ 4 :=
        Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left (by omega) 4)

/-- **`Res(2)`, polynomial form.** Every `Res(2)` refutation `π` of `benSassonTseitin n` with
`n ≥ bsThreshold` satisfies `2 ^ ⌊n ^ (1 / 5 ^ 6)⌋ ≤ 200 * (|π| + 64 * (n + 2) ^ 2 + 2) ^ 4`. -/
theorem res2_benSasson_tseitin_poly_form (n : Nat) (hn : bsThreshold ≤ n)
    (π : Res2Proof (benSassonTseitin n)) :
    2 ^ natRoot bsRootExp n ≤ 200 * (π.symbolSize + 64 * (n + 2) ^ 2 + 2) ^ 4 :=
  resK_benSasson_tseitin_poly_form 2 n hn π

/-- **Exponential `Res(k)` lower bound on an explicit `3`-CNF.** There is a threshold `N₁` such
that for every `k` and every `n ≥ N₁`, every `Res(k)` refutation of `benSassonTseitin n` has symbol
size at least `2 ^ (⌊n ^ (1 / 5 ^ 6)⌋ / 8)`. -/
theorem resK_benSasson_tseitin_exp_lb :
    ∃ N₁ : Nat, bsThreshold ≤ N₁ ∧ ∀ (k n : Nat), N₁ ≤ n →
      ∀ π : ResKProof k (benSassonTseitin n), 2 ^ (natRoot bsRootExp n / 8) ≤ π.symbolSize := by
  have hE : 1 ≤ bsRootExp := Nat.one_le_pow _ _ (by decide)
  obtain ⟨R₁, hR₁, hthr⟩ := poly_le_two_pow_div8 bsRootExp hE
  let R₂ := max R₁ (200 * (5 ^ (1 + 4)) ^ 2)
  refine ⟨R₂ ^ bsRootExp, Nat.pow_le_pow_left (Nat.le_max_right _ _) _, fun k n hn π => ?_⟩
  have hthrN : bsThreshold ≤ n :=
    Nat.le_trans (Nat.pow_le_pow_left (Nat.le_max_right _ _) _) hn
  have hr : R₂ ≤ natRoot bsRootExp n := natRoot_ge_of_pow_le hE hn
  have hr1 : R₁ ≤ natRoot bsRootExp n := Nat.le_trans (Nat.le_max_left _ _) hr
  have hlt := lt_succ_natRoot_pow bsRootExp n hE
  exact pow_div8_le_of_poly (by omega) (hthr _ n hr1 hlt)
    (resK_benSasson_tseitin_poly_form k n hthrN π)

/-- **Exponential `Res(2)` lower bound on an explicit `3`-CNF.** For all large `n`, every `Res(2)`
refutation of the bounded-degree `3`-CNF `benSassonTseitin n` has size at least
`2 ^ (⌊n ^ (1 / 5 ^ 6)⌋ / 8)`. -/
theorem res2_benSasson_tseitin_exp_lb :
    ∃ N₁ : Nat, bsThreshold ≤ N₁ ∧ ∀ n : Nat, N₁ ≤ n →
      ∀ π : Res2Proof (benSassonTseitin n), 2 ^ (natRoot bsRootExp n / 8) ≤ π.symbolSize := by
  obtain ⟨N₁, hN₁, h⟩ := resK_benSasson_tseitin_exp_lb
  exact ⟨N₁, hN₁, fun n hn π => h 2 n hn π⟩

/-- **Parity-based upper bounds on the same `3`-CNF.** For every `n ≥ 1`, `benSassonTseitin n` has
a Nullstellensatz refutation over `𝔽₂` of size `≤ 1025 * (n + 2) ^ 2` and a depth-`6`
`AC⁰[2]`-Frege refutation of symbol size `≤ 2 ^ 25 * (n + 2) ^ 6`. -/
theorem benSasson_parity_upper_bounds (n : Nat) (hn : 1 ≤ n) :
    (∃ π : AlgNSRefutation (ZMod 2) ((benSassonTseitin n).map (clausePoly (ZMod 2))),
      π.size ≤ 1025 * (n + 2) ^ 2) ∧
    (∃ π : AC02BoundedProof (benSassonTseitin n) 6,
      π.proof.stepCount ≤ 2 ^ 14 * (n + 2) ^ 4 ∧ π.proof.symbolSize ≤ 2 ^ 25 * (n + 2) ^ 6) :=
  ⟨benSassonTseitin_zmod2_algNS_poly n hn, benSassonTseitin_ac02_poly_refutation n hn⟩

/-! ## Section 4: The Torus Tseitin Formula -/

/-- The root exponent `5 ^ (max 1 2 + 5) = 5 ^ 7` of the torus lower bound at depth `1`, written
exactly as in the library statement. -/
abbrev torusRootExp : Nat := 5 ^ (max 1 2 + 5)

/-- The threshold `(200 * (5 ^ 6) ^ 2) ^ (5 ^ 7)` of the torus lower bound at depth `1`, written
exactly as in the library statement. -/
abbrev torusThreshold : Nat := (200 * (5 ^ (max 1 2 + 4)) ^ 2) ^ 5 ^ (max 1 2 + 5)

/-- **`Res(k)` lower bound on the torus.** For every `k`, every side `N` with
`torusThreshold ≤ (N - 3) / 3`, and every `Res(k)` refutation `π` of the torus Tseitin formula,
`2 ^ ⌊((N - 3) / 3) ^ (1 / 5 ^ 7)⌋ ≤ 1585 * 200 * (|π| + |cnf| + 2) ^ 4`. -/
theorem resK_torus_tseitin_lb (k N : Nat) (hN : 2 ≤ N) (hN₀ : torusThreshold ≤ (N - 3) / 3)
    (π : ResKProof k (grid2DTseitinCNF N hN)) :
    2 ^ natRoot torusRootExp ((N - 3) / 3) ≤
      1585 * (200 * (π.symbolSize + cnfSize (grid2DTseitinCNF N hN) + 2) ^ 4) := by
  obtain ⟨π', hπ'⟩ := resK_to_ac0Frege (d := 1) (le_refl 1) π
  have hlb := grid2DTseitin_ac0Frege_lower_bound 1 N hN hN₀ π'
  calc 2 ^ natRoot torusRootExp ((N - 3) / 3) ≤ π'.symbolSize * 1585 := hlb
    _ = 1585 * π'.symbolSize := Nat.mul_comm _ _
    _ ≤ 1585 * (200 * (π.symbolSize + cnfSize (grid2DTseitinCNF N hN) + 2) ^ 4) :=
        Nat.mul_le_mul_left 1585 hπ'

/-- **`Res(2)` on the torus, against `Res(⊕)` and DAG-like Resolution width.** The torus Tseitin
formula has clause width `≤ 4` and `2 * N ^ 2` variables, needs DAG-like Resolution width
`≥ N / 9`, satisfies the `Res(2)` lower bound of `resK_torus_tseitin_lb`, and has a linear-size
`Res(⊕)` refutation. -/
theorem res2_torus_tseitin_lb (N : Nat) (hN : 2 ≤ N) :
    cnfWidth (grid2DTseitinCNF N hN) ≤ 4 ∧ (torus2D N hN).numE = 2 * (N * N) ∧
    (∀ δ : DAGResProof (grid2DTseitinCNF N hN), N / 9 ≤ δ.width) ∧
    (torusThreshold ≤ (N - 3) / 3 → ∀ π : Res2Proof (grid2DTseitinCNF N hN),
      2 ^ natRoot torusRootExp ((N - 3) / 3) ≤
        1585 * (200 * (π.symbolSize + cnfSize (grid2DTseitinCNF N hN) + 2) ^ 4)) ∧
    (∃ π : ParityExtendedResProof (grid2DTseitinCNF N hN), π.size ≤ 2 * (N * N) + 1) :=
  ⟨grid2DTseitinCNF_width_le N hN, rfl, grid2DTseitin_dagRes_width_lb N hN,
    fun hN₀ π => resK_torus_tseitin_lb 2 N hN hN₀ π, grid2DTseitin_parity_refutation_linear N hN⟩

/-! ## Section 5: XOR-Lifted Tseitin Formulas over Explicit Expanders -/

/-- The small-restriction lifting constant at `k = 2` equals `1089`. -/
theorem sbiLiftConst_two : sbiLiftConst 2 = 1089 := by norm_num [sbiLiftConst]

/-- **`Res(2)` lower bound on XOR-lifted expander Tseitin formulas.** For every `R ≥ 14287000`
and every odd charge on the Margulis–Gabber–Galil expander with `R ^ (2 * (2 ^ 2 + 1)) = R ^ 10`
vertices, every `Res(2)` refutation of the `(2 * (2 ^ 2 + 1) + 9) = 19`-fold XOR-lifted Tseitin
formula has size `> 2 ^ (R ^ 5 - 2)`. The exponents are written as in the library statement. -/
theorem res2_lifted_expander_tseitin_lb (R : Nat) (hR : 14287000 ≤ R)
    (charge : Fin (mgtTseitinGraph (R ^ (2 * (2 ^ 2 + 1)))).numV → Bool)
    (hodd : totalCharge (mgtTseitinGraph (R ^ (2 * (2 ^ 2 + 1)))) charge = true)
    (π : Res2Proof (liftXorCNF (tseitinCNF (mgtTseitinGraph (R ^ (2 * (2 ^ 2 + 1)))) charge)
      (2 * (2 ^ 2 + 1) + 8))) :
    2 ^ (R ^ 5 - 2) < π.symbolSize := by
  have hR' : 13000 * (sbiLiftConst 2 + 2 ^ 2 + 6) ≤ R := by
    have : 13000 * (sbiLiftConst 2 + 2 ^ 2 + 6) = 14287000 := by
      rw [sbiLiftConst_two]
      norm_num
    rw [this]
    exact hR
  have h := sbi_resK_tseitin_exp_lb_sqrt 2 R hR' charge hodd π
  have hsq : Nat.sqrt (R ^ (2 * (2 ^ 2 + 1))) = R ^ 5 := by
    rw [show R ^ (2 * (2 ^ 2 + 1)) = R ^ 5 * R ^ 5 by ring, Nat.sqrt_eq]
  rw [hsq] at h
  exact h

/-! ## Section 6: Random `3`-CNFs and DAG-like Resolution -/

/-- **DAG-like Resolution lower bound for random `3`-CNFs.** For density `Δ ≥ 6` and
`n ≥ randomKCNFDAGThreshold 3 Δ`, every formula in the high-probability set
`goodRandomKCNFs n 3 Δ` is unsatisfiable and requires DAG-like Resolution width
`≥ n / randomKCNFWidthConst 3 Δ` and size `≥ 2 ^ (n / randomKCNFDAGSizeConst 3 Δ)`; at most a
`goodRandomKCNFBadConst 3 Δ / n` fraction of all formulas is outside the set. -/
theorem random_3cnf_dagRes_contrast {n Δ : Nat} (hΔ : 6 ≤ Δ)
    (hn : randomKCNFDAGThreshold 3 Δ ≤ n) :
    (∀ F ∈ goodRandomKCNFs n 3 Δ, F.toCNF.Unsatisfiable ∧
      ∀ π : DAGResProof F.toCNF,
        n / randomKCNFWidthConst 3 Δ ≤ π.width ∧ 2 ^ (n / randomKCNFDAGSizeConst 3 Δ) ≤ π.size) ∧
    (Finset.univ \ goodRandomKCNFs n 3 Δ).card * n ≤
      goodRandomKCNFBadConst 3 Δ * Fintype.card (KCNF n 3 (Δ * n)) := by
  obtain ⟨hgood, _, hbad⟩ := random_3cnf_dagRes_exp_lb hΔ hn
  exact ⟨fun F hF => ⟨(hgood F hF).1, (hgood F hF).2.1⟩, hbad⟩

/-- **The ABE route for random `3`-CNFs, conditionally.** For any formula `F` and restriction space
`R`, the ABE counting hypothesis and a DAG-like Resolution width lower bound for all restricted
formulas give a `2 ^ t` lower bound for `Res(2)` refutations of `F`. This is the reduction used by
the paper for random formulas; the counting hypothesis is not established here for random
`3`-CNFs. -/
theorem abe_random_3cnf_route {n m : Nat} (F : KCNF n 3 m) (π : Res2Proof F.toCNF) {ι : Type}
    [Fintype ι] (R : ι → PartialRes n) (s w t : Nat)
    (hcount : ∀ φ, isKDNF 2 φ = true → cnt (fun i => ¬ AbeGood s w φ (R i)) * 2 ^ t ≤
      Fintype.card ι)
    (hne : 0 < Fintype.card ι)
    (hwide : ∀ i, ∀ δ : DAGResProof (applyResCNF (R i) F.toCNF),
      max (cnfWidth (applyResCNF (R i) F.toCNF)) (3 * (2 * s + w)) < δ.width) :
    2 ^ t ≤ π.lineCount :=
  (abe_res2_bottleneck_lower_bound π R s w t hcount hne hwide).1

/-! ## Section 7: Summary -/

/-- **Summary of the `Res(2)` lower bounds of this module.**
1. an explicit unsatisfiable `3`-CNF family with `Res(2)` size `≥ 2 ^ (⌊n ^ (1 / 5 ^ 6)⌋ / 8)` for
   all large `n`, together with polynomial `𝔽₂`-Nullstellensatz refutations of the same formulas;
2. the `Res(2)` lower bound on XOR-lifted Tseitin formulas over explicit expanders;
3. the DAG-like Resolution lower bound on random `3`-CNFs;
4. `Res(2)` `p`-simulates DAG-like Resolution, and `Res(1)` does not `p`-simulate `Res(2)`. -/
theorem res2_random_and_expander_summary :
    (∃ N₁ : Nat, ∀ n : Nat, N₁ ≤ n →
      (benSassonTseitin n).Unsatisfiable ∧ (∀ c ∈ benSassonTseitin n, c.length ≤ 3) ∧
      (∀ π : Res2Proof (benSassonTseitin n), 2 ^ (natRoot bsRootExp n / 8) ≤ π.symbolSize) ∧
      ∃ π : AlgNSRefutation (ZMod 2) ((benSassonTseitin n).map (clausePoly (ZMod 2))),
        π.size ≤ 1025 * (n + 2) ^ 2) ∧
    (∀ R : Nat, 14287000 ≤ R →
      ∀ (charge : Fin (mgtTseitinGraph (R ^ (2 * (2 ^ 2 + 1)))).numV → Bool),
      totalCharge (mgtTseitinGraph (R ^ (2 * (2 ^ 2 + 1)))) charge = true →
      ∀ π : Res2Proof (liftXorCNF (tseitinCNF (mgtTseitinGraph (R ^ (2 * (2 ^ 2 + 1)))) charge)
        (2 * (2 ^ 2 + 1) + 8)),
        2 ^ (R ^ 5 - 2) < π.symbolSize) ∧
    (∀ n Δ : Nat, 6 ≤ Δ → randomKCNFDAGThreshold 3 Δ ≤ n →
      ∀ F ∈ goodRandomKCNFs n 3 Δ, F.toCNF.Unsatisfiable ∧
        ∀ π : DAGResProof F.toCNF, 2 ^ (n / randomKCNFDAGSizeConst 3 Δ) ≤ π.size) ∧
    PSimulates res2System dagResSystem ∧ ¬ PSimulates (resKSystem 1) res2System := by
  obtain ⟨N₁, hN₁, hlb⟩ := res2_benSasson_tseitin_exp_lb
  have hpos : 1 ≤ N₁ := Nat.le_trans (Nat.one_le_pow _ _ (by decide)) hN₁
  refine ⟨⟨N₁, fun n hn => ?_⟩, fun R hR charge hodd π => res2_lifted_expander_tseitin_lb R hR
      charge hodd π, fun n Δ hΔ hn F hF => ?_, res2_p_simulates_dagRes,
    res2_strict_position.1.2⟩
  · have hn1 : 1 ≤ n := Nat.le_trans hpos hn
    exact ⟨benSassonTseitin_unsat hn1, benSassonTseitin_width_le n, hlb n hn,
      benSassonTseitin_zmod2_algNS_poly n hn1⟩
  · obtain ⟨hgood, _⟩ := random_3cnf_dagRes_contrast hΔ hn
    exact ⟨(hgood F hF).1, fun π => ((hgood F hF).2 π).2⟩

end PNP.ABERes2RandomAndExpanderLB
