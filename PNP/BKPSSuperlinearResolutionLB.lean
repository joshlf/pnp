/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BKPSDenseRandomKCNFExpansionCore
import PNP.ChvatalSzemerediRandomResLB
import PNP.CDCLRestartsEquivDAGRes
import PNP.PigeonholeTreeResolution

/-!
# Beame–Karp–Pitassi–Saks (2002) Super-Linear-Density Resolution Lower Bounds & High-Density Upper Bounds

Establishes BOTH sides of the super-linear random `k`-CNF Resolution density phase diagram on
`KCNF n k m`:

1. **Parametric Super-Linear `DAGRes`, `TreeRes`, & `CDCL + Restarts` Lower Bounds (`Section 1`):**
   - Proves `bkps_pointwise_cdcl_lb_of_dagRes_lb` using `cdclRefutation_to_dagRes`
     (`PNP.CDCLAssertingLearningCore`), lifting any pointwise `DAGResProof` size lower bound `S`
     on an `m`-clause formula over `n` variables directly to `S ≤ m + 1 + π.size * (n + 1)` for
     every `CDCLRefutation`.
   - Proves `bkps_superlinear_parametric_res_and_cdcl_lb` and `bkps_superlinear_3cnf_parametric_dagRes_lb`:
     combining sub-linear-radius boundary expansion (`BKPSDenseRandomKCNFExpansionCore`) with
     Ben-Sasson–Wigderson's size–width tradeoff (`BSWWidthSizeAndExpanderRes`), random `3`-CNFs
     with growing density `Δ` force `DAGRes` size `≥ 2 ^ Ω(n / (T ^ 2 * Δ ^ (4 + 2δ)))` and
     `TreeRes` size `≥ 2 ^ Ω(n / (T * Δ ^ (2 + δ)))`.

2. **Main BKPS (2002) Polynomial-Density `DAGRes`, `TreeRes`, & `CDCL` Lower Bounds (`Section 2`):**
   - Proves `bkps_superlinear_random_kcnf_dagRes_lb`: for EVERY constant `k ≥ 3` and EVERY rational
     density exponent `4 * p < q * (k - 2)` (`Δ ^ q ≤ n ^ p`, i.e., `m = Δ · n ≤ n ^ ((k + 2) / 4 - ε)`),
     setting `b := bkpsDAGParamB k p q`, `y := natRootFloor (6 * b) n = Θ(n ^ (1 / (6 * b)))`,
     outside a bad event of fraction `≤ (12 * q + 1) / y = O(n ^ (- 1 / (6 * b)))`, EVERY
     `F ∈ goodSuperlinearKCNFs n k m R b d` is unsatisfiable and simultaneously requires:
     - `DAGRes` size `≥ 2 ^ y = 2 ^ Ω(n ^ (1 / (6 * b)))` (super-polynomial `2 ^ (n ^ Ω(ε))`),
     - `TreeRes` size `≥ 2 ^ y`, and
     - `CDCL + Restarts` size `≥ 2 ^ (y / 2)`!
   - Specializes explicitly to random `3`-CNFs (`k = 3`, `4 * p < q`, i.e., `m ≤ n ^ (5 / 4 - ε)`)
     in `bkps_superlinear_3cnf_dagRes_lb`, matching BKPS's `n ^ (5 / 4 - ε)` threshold!

3. **Deterministic Linear-Size `2`-CNF `DPLL` / `TreeRes` Refutation Engine (`Section 3`):**
   - Proves Krom's completeness theorem (`twoCNF_unsat_exists_contradiction_var`) and builds an
     explicit caterpillar `DPLLRefutation` (`twoCNF_unsat_dpll_linear_ub`) of size `≤ 8 * n + 3`
     and `≤ 4 * n + 2` leaves for EVERY unsatisfiable `2`-CNF on `n` variables.
   - Provides general prefix-lifting (`liftDPLLTree_valid`) and complete binary prefix-tree gluing
     (`buildPrefixDPLLTree_refutation`) reused across both the high-density polynomial upper bound
     (`Section 4`) and the BKPS Theorem 3 sub-exponential upper bound (`BKPSDPLLOrderedAverageCase`).

4. **High-Density Polynomial `DPLL` / `TreeRes` / `DAGRes` Upper Bound (`Section 4`):**
   - Proves `bkps_high_density_dpll_poly_ub`: when `4 * 2 ^ k * n ^ (k - 1) * L ≤ m` (in particular
     at `m = Ω(n ^ (k - 1))` with `L = 1` and at `m = Ω(n ^ (k - 1) log n)` with
     `L = Nat.log2 n + 1`), outside a bad fraction at most `2 ^ (- (L * n))`, EVERY random `k`-CNF
     `F : KCNF n k m` has a constructive `DPLLRefutation` of linear size `≤ 2 ^ (k - 2) * (8 * n + 4)`,
     a `TreeResProof` with `≤ 2 ^ (k - 2) * (4 * n + 2)` leaves, and a `DAGResProof` of size
     `≤ 2 ^ (k - 1) * (4 * n + 2)`.
   - Specializes explicitly to `k = 3`, `m ≥ 32 * n ^ 2 * (Nat.log2 n + 1)` in
     `bkps_high_density_3cnf_dpll_poly_ub`.

## References

- Paul Beame, Richard Karp, Toniann Pitassi, and Michael Saks (2002), *"The Efficiency of
  Resolution and Davis–Putnam Procedures"*, *SIAM Journal on Computing* **31(4)**:1048–1075
  (`doi:10.1137/S0097539700369156`; preliminary version *STOC* 1998).
- Eli Ben-Sasson and Avi Wigderson (2001), *"Short Proofs Are Narrow — Resolution Made Simple"*,
  *J. ACM* **48(2)**:149–169 (`doi:10.1145/375827.375835`).
- Melven R. Krom (1967), *"The Decision Problem for a Class of First-Order Formulas in Which All
  Disjunctions are Binary"*, *Zeitschrift für mathematische Logik und Grundlagen der Mathematik*
  **13(1–2)**:15–20.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BKPSSuperlinearResolutionLB

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BSWWidthSizeAndExpanderRes
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.RandomKCNFExpansionConcentrationCore
open PNP.ChvatalSzemerediRandomResLB
open PNP.CDCLAssertingLearningCore (CDCLRefutation cdclRefutation_to_dagRes)
open PNP.BKPSDenseRandomKCNFExpansionCore

/-! ## Section 1: Parametric Super-Linear `DAGRes`, `TreeRes`, & `CDCL + Restarts` Lower Bounds -/

/-- **Pointwise `DAGRes` → `CDCL + Restarts` Size Lower Bound (`bkps_pointwise_cdcl_lb_of_dagRes_lb`):**
if every `DAGResProof F.toCNF` has size at least `S`, then every `CDCLRefutation F.toCNF`
satisfies `S ≤ m + 1 + π.size * (n + 1)` via `cdclRefutation_to_dagRes`. -/
theorem bkps_pointwise_cdcl_lb_of_dagRes_lb {n k m S : Nat} (F : KCNF n k m)
    (hdag : ∀ δ : DAGResProof F.toCNF, S ≤ δ.size) (π : CDCLRefutation F.toCNF) :
    S ≤ m + 1 + π.size * (n + 1) := by
  obtain ⟨δ, hsz⟩ := cdclRefutation_to_dagRes π
  have hlen : F.toCNF.length = m := KCNF.toCNF_length F
  rw [hlen] at hsz
  exact le_trans (hdag δ) hsz

/-- **Parametric Super-Linear `DAGRes`, `TreeRes`, & `CDCL` Lower Bound
(`bkps_superlinear_parametric_res_and_cdcl_lb`):**
for any `k ≥ 3`, growing density `Δ ≥ 1`, `n * 2 ^ k ≤ m ≤ Δ * n`, rational slack
`2 * b < d * (k - 2)`, `2 ≤ T ≤ 2 ^ (n / 4)`, and sub-linear radius `r ≥ 2` with `k * r ≤ n` and
`T ^ b * (expConcBase k * Δ) ^ d * r ^ b ≤ n ^ b`, outside a bad fraction at most `(3 * d + 1) / T`,
every `F ∈ goodSuperlinearKCNFs n k m r b d` is unsatisfiable and forces:
1. `DAGRes` width `≥ w := bkpsWidthFloor k r b d` and size `≥ 2 ^ ((w - k) ^ 2 / (8 * n))`;
2. `TreeRes` width `≥ w`, leaf count `≥ 2 ^ (w - k)`, and size `≥ 2 ^ (w - k)`;
3. `CDCL + Restarts` size satisfying `2 ^ ((w - k) ^ 2 / (8 * n)) ≤ m + 1 + π.size * (n + 1)`. -/
theorem bkps_superlinear_parametric_res_and_cdcl_lb {n k m r b d T Δ : Nat}
    (hk : 3 ≤ k) (hn : 1 ≤ n) (hΔ : 1 ≤ Δ)
    (hm_lo : n * 2 ^ k ≤ m) (hm_hi : m ≤ Δ * n)
    (hb1 : 1 ≤ b) (hd1 : 1 ≤ d) (hb : 2 * b < d * (k - 2))
    (hT : 2 ≤ T) (hT_sat : T ≤ 2 ^ (n / 4))
    (hkr : k * r ≤ n) (hr2 : 2 ≤ r)
    (hr_cond : T ^ b * (expConcBase k * Δ) ^ d * r ^ b ≤ n ^ b) :
    (Finset.univ \ goodSuperlinearKCNFs n k m r b d).card * T ≤
      (3 * d + 1) * Fintype.card (KCNF n k m) ∧
    ∀ F ∈ goodSuperlinearKCNFs n k m r b d,
      let w := bkpsWidthFloor k r b d
      F.toCNF.Unsatisfiable ∧
      (∀ π : DAGResProof F.toCNF, w ≤ π.width ∧ 2 ^ ((w - k) ^ 2 / (8 * n)) ≤ π.size) ∧
      (∀ t : TreeResProof F.toCNF,
        w ≤ treeResWidth t.tree ∧ 2 ^ (w - k) ≤ t.tree.leaves ∧ 2 ^ (w - k) ≤ t.tree.size) ∧
      (∀ π : CDCLRefutation F.toCNF,
        2 ^ ((w - k) ^ 2 / (8 * n)) ≤ m + 1 + π.size * (n + 1)) := by
  obtain ⟨hmem, _, _, hcomp⟩ := bkps_superlinear_simultaneous_concentration hk hn hΔ hm_lo hm_hi
    hb1 hd1 hb hT hT_sat hkr hr_cond
  refine ⟨hcomp, fun F hF => ?_⟩
  obtain ⟨hunsat, hexp⟩ := hmem F hF
  have hcNum : 1 ≤ d * (k - 2) - 2 * b := by omega
  obtain ⟨hdag, htree⟩ := kcnf_fracBoundaryExpander_width_and_size_lb F hcNum hd1 hr2 hexp
  exact ⟨hunsat, hdag, htree, fun π =>
    bkps_pointwise_cdcl_lb_of_dagRes_lb F (fun δ => (hdag δ).2) π⟩

/-- **Random `3`-CNF Parametric Super-Linear `DAGRes` & `TreeRes` Lower Bound
(`bkps_superlinear_3cnf_parametric_dagRes_lb`):**
for `k = 3`, growing density `Δ ≥ 8`, `m = Δ * n`, rational slack `2 * b < d` (`d / b = 2 + δ`),
and `r := bkpsRadius n 3 Δ b d T = Θ(n / (T * Δ ^ (2 + δ)))`, every
`F ∈ goodSuperlinearKCNFs n 3 (Δ * n) r b d` forces `DAGRes` size
`≥ 2 ^ ((w - 3) ^ 2 / (8 * n)) = 2 ^ Ω(n / (T ^ 2 * Δ ^ (4 + 2δ)))` and `TreeRes` size
`≥ 2 ^ (w - 3) = 2 ^ Ω(n / (T * Δ ^ (2 + δ)))`. -/
theorem bkps_superlinear_3cnf_parametric_dagRes_lb {n Δ b d T : Nat}
    (hn : 1 ≤ n) (hΔ : 8 ≤ Δ)
    (hb1 : 1 ≤ b) (hd1 : 1 ≤ d) (hb : 2 * b < d)
    (hT : 2 ≤ T) (hT_sat : T ≤ 2 ^ (n / 4))
    (hr2 : 2 ≤ bkpsRadius n 3 Δ b d T) :
    let r := bkpsRadius n 3 Δ b d T
    let w := ((d - 2 * b) * (r / 2 + 1)) / d
    (Finset.univ \ goodSuperlinearKCNFs n 3 (Δ * n) r b d).card * T ≤
      (3 * d + 1) * Fintype.card (KCNF n 3 (Δ * n)) ∧
    ∀ F ∈ goodSuperlinearKCNFs n 3 (Δ * n) r b d,
      F.toCNF.Unsatisfiable ∧
      (∀ π : DAGResProof F.toCNF, w ≤ π.width ∧ 2 ^ ((w - 3) ^ 2 / (8 * n)) ≤ π.size) ∧
      (∀ t : TreeResProof F.toCNF, w ≤ treeResWidth t.tree ∧ 2 ^ (w - 3) ≤ t.tree.size) ∧
      (∀ π : CDCLRefutation F.toCNF,
        2 ^ ((w - 3) ^ 2 / (8 * n)) ≤ Δ * n + 1 + π.size * (n + 1)) := by
  intro r w
  have hm_lo : n * 2 ^ 3 ≤ Δ * n := by
    calc n * 2 ^ 3 = 8 * n := by ring
      _ ≤ Δ * n := Nat.mul_le_mul_right n hΔ
  obtain ⟨hcomp, hgood⟩ := bkps_superlinear_parametric_res_and_cdcl_lb (n := n) (k := 3)
    (m := Δ * n) (r := r) (b := b) (d := d) (T := T) (Δ := Δ) (by omega) hn (by omega) hm_lo
    (le_refl _) hb1 hd1 (by omega) hT hT_sat (bkpsRadius_mul_k_le hb1) hr2
    (bkpsRadius_pow_cond hb1)
  refine ⟨hcomp, fun F hF => ?_⟩
  obtain ⟨hunsat, hdag, htree, hcdcl⟩ := hgood F hF
  have hw_eq : bkpsWidthFloor 3 r b d = w := by simp [bkpsWidthFloor, w]
  rw [hw_eq] at hdag htree hcdcl
  exact ⟨hunsat, hdag, fun t => ⟨(htree t).1, (htree t).2.2⟩, hcdcl⟩

/-! ## Section 2: Main BKPS (2002) Super-Linear Polynomial-Density `DAGRes` & `CDCL` Lower Bounds -/

private theorem two_mul_sq_le_two_pow {t : Nat} (ht : 7 ≤ t) : 2 * t ^ 2 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
      have hstep : 2 * (t + 1) ^ 2 ≤ 2 * (2 * t ^ 2) := by nlinarith
      calc 2 * (t + 1) ^ 2 ≤ 2 * (2 * t ^ 2) := hstep
        _ ≤ 2 * 2 ^ t := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (t + 1) := by rw [Nat.pow_succ]; ring

/-- Elementary exponential-vs-polynomial dominance: for any `1 ≤ E` and `64 * E ^ 2 ≤ z`,
`(2 * z) ^ E ≤ 2 ^ (z / 4)`. -/
theorem two_mul_pow_le_two_pow_div_four {E z : Nat} (hE : 1 ≤ E) (hz : 64 * E ^ 2 ≤ z) :
    (2 * z) ^ E ≤ 2 ^ (z / 4) := by
  set t : Nat := z / (4 * E)
  have h4E : 1 ≤ 4 * E := by omega
  have ht_ge : 16 * E ≤ t := by
    dsimp only [t]
    rw [Nat.le_div_iff_mul_le h4E]
    calc 16 * E * (4 * E) = 64 * E ^ 2 := by ring
      _ ≤ z := hz
  have ht7 : 7 ≤ t := by omega
  have hz_lt : z < 4 * E * (t + 1) := by
    have hdiv := Nat.div_add_mod z (4 * E)
    have hmod := Nat.mod_lt z h4E
    dsimp only [t]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have h2z_le : 2 * z ≤ 2 ^ t := by
    have h1 : 2 * z ≤ 2 * (4 * E * (t + 1)) := Nat.mul_le_mul_left 2 hz_lt.le
    have h2 : 8 * E * (t + 1) ≤ 2 * t ^ 2 := by
      have h8E : 8 * E ≤ t := by omega
      have ht1 : t + 1 ≤ 2 * t := by omega
      calc 8 * E * (t + 1) ≤ t * (2 * t) := Nat.mul_le_mul h8E ht1
        _ = 2 * t ^ 2 := by ring
    calc 2 * z ≤ 2 * (4 * E * (t + 1)) := h1
      _ = 8 * E * (t + 1) := by ring
      _ ≤ 2 * t ^ 2 := h2
      _ ≤ 2 ^ t := two_mul_sq_le_two_pow ht7
  have hEt_le : E * t ≤ z / 4 := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc E * t * 4 = (4 * E) * t := by ring
      _ ≤ z := Nat.mul_div_le z (4 * E)
  calc (2 * z) ^ E ≤ (2 ^ t) ^ E := Nat.pow_le_pow_left h2z_le E
    _ = 2 ^ (E * t) := by rw [← Nat.pow_mul, Nat.mul_comm]
    _ ≤ 2 ^ (z / 4) := Nat.pow_le_pow_right (by omega) hEt_le

/-- Explicit integer root threshold `bkpsDAGRootThreshold k p q` above which
`y := natRootFloor (6 * bkpsDAGParamB k p q) n` guarantees simultaneously:
1. the BKPS sub-linear expansion radius `R := y ^ (3 * b + 3 * g - 2)` satisfies the concentration
   condition;
2. `DAGRes` size `≥ 2 ^ y` and `TreeRes` size `≥ 2 ^ y`;
3. pointwise `CDCL + Restarts` size `≥ 2 ^ (y / 2)`. -/
def bkpsDAGRootThreshold (k p q : Nat) : Nat :=
  let b := bkpsDAGParamB k p q
  let d := bkpsDAGParamD q
  let E := 6 * b * (p + 2)
  max (expConcBase k ^ d)
    (max (max (8 * q * (k + 1)) (2048 * q ^ 2 * 2 ^ (6 * b))) (max (64 * E ^ 2) 16))

/-- **Polynomial-Density `DAGRes` Radius Validity (`bkps_poly_dag_radius_valid`):**
for `3 ≤ k`, `1 ≤ q`, `4 * p < q * (k - 2)`, let `b := bkpsDAGParamB k p q`,
`d := bkpsDAGParamD q`, `g := bkpsDAGGap k p q`, `y := natRootFloor (6 * b) n`, and
`R := y ^ (3 * b + 3 * g - 2)`. Whenever `Δ ^ q ≤ n ^ p` and `bkpsDAGRootThreshold k p q ≤ y`,
we have `2 ≤ y ≤ 2 ^ (n / 4)`, `2 ≤ R`, `k * R ≤ n`, and
`y ^ b * (expConcBase k * Δ) ^ d * R ^ b ≤ n ^ b`. -/
theorem bkps_poly_dag_radius_valid {n k Δ p q : Nat}
    (hk : 3 ≤ k) (hq : 1 ≤ q) (hpq : 4 * p < q * (k - 2)) (hΔ_poly : Δ ^ q ≤ n ^ p)
    (hy_lo : bkpsDAGRootThreshold k p q ≤ natRootFloor (6 * bkpsDAGParamB k p q) n) :
    let b := bkpsDAGParamB k p q
    let d := bkpsDAGParamD q
    let g := bkpsDAGGap k p q
    let y := natRootFloor (6 * b) n
    let R := y ^ (3 * b + 3 * g - 2)
    2 ≤ y ∧ y ≤ 2 ^ (n / 4) ∧ 2 ≤ R ∧ k * R ≤ n ∧
      y ^ b * (expConcBase k * Δ) ^ d * R ^ b ≤ n ^ b := by
  intro b d g y R
  obtain ⟨hb1, hd1, hg1, _, _, h2qb_eq⟩ := bkpsDAGParams_spec hk hq hpq
  have hy_C : expConcBase k ^ d ≤ y := le_trans (le_max_left _ _) hy_lo
  have hy_mid : max (max (8 * q * (k + 1)) (2048 * q ^ 2 * 2 ^ (6 * b)))
      (max (64 * (6 * b * (p + 2)) ^ 2) 16) ≤ y := le_trans (le_max_right _ _) hy_lo
  have hy_8qk : 8 * q * (k + 1) ≤ y :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy_mid
  have hy16 : 16 ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy_mid
  have hy2 : 2 ≤ y := by omega
  have hy_k : k ≤ y := by
    have : k ≤ 8 * q * (k + 1) := by
      have : 1 ≤ 8 * q := by omega
      calc k ≤ k + 1 := Nat.le_succ k
        _ ≤ (8 * q) * (k + 1) := Nat.le_mul_of_pos_left (k + 1) this
    omega
  have hy6b : y ^ (6 * b) ≤ n := natRootFloor_pow_le (by omega)
  have hn32 : 32 ≤ n := by
    have h1 : 16 ^ 6 ≤ y ^ (6 * b) := by
      calc 16 ^ 6 ≤ 16 ^ (6 * b) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ y ^ (6 * b) := Nat.pow_le_pow_left hy16 (6 * b)
    omega
  have hy_le_n : y ≤ n := le_trans (Nat.le_self_pow (by omega) y) hy6b
  have hy_sat : y ≤ 2 ^ (n / 4) := le_trans hy_le_n (nat_le_two_pow_div_four hn32)
  have hR2 : 2 ≤ R := by
    dsimp only [R]
    calc 2 ≤ y := hy2
      _ ≤ y ^ (3 * b + 3 * g - 2) := Nat.le_self_pow (by omega) y
  have hg_le_b : g ≤ b := by
    dsimp only [g, b, bkpsDAGGap, bkpsDAGParamB]
    omega
  have hkR : k * R ≤ n := by
    have hpow_le : 1 + (3 * b + 3 * g - 2) ≤ 6 * b := by omega
    calc k * R ≤ y * y ^ (3 * b + 3 * g - 2) := Nat.mul_le_mul_right R hy_k
      _ = y ^ (1 + (3 * b + 3 * g - 2)) := by rw [Nat.pow_add, Nat.pow_one]
      _ ≤ y ^ (6 * b) := Nat.pow_le_pow_right (by omega) hpow_le
      _ ≤ n := hy6b
  have hcore : (y ^ b * expConcBase k ^ d * R ^ b) ^ 2 ≤ n ^ (b + g) := by
    have hC_yb : expConcBase k ^ d ≤ y ^ b := le_trans hy_C (Nat.le_self_pow (by omega) y)
    have h1 : y ^ b * expConcBase k ^ d * R ^ b ≤ y ^ (3 * b * (b + g)) := by
      have hexp_eq : b + b + (3 * b + 3 * g - 2) * b = 3 * b * (b + g) := by
        have hsub : 2 + (3 * b + 3 * g - 2) = 3 * b + 3 * g := by omega
        calc b + b + (3 * b + 3 * g - 2) * b = (2 + (3 * b + 3 * g - 2)) * b := by ring
          _ = (3 * b + 3 * g) * b := by rw [hsub]
          _ = 3 * b * (b + g) := by ring
      calc y ^ b * expConcBase k ^ d * R ^ b
          ≤ y ^ b * y ^ b * (y ^ (3 * b + 3 * g - 2)) ^ b :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hC_yb)
        _ = y ^ (b + b + (3 * b + 3 * g - 2) * b) := by
            rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
        _ = y ^ (3 * b * (b + g)) := by rw [hexp_eq]
    calc (y ^ b * expConcBase k ^ d * R ^ b) ^ 2
        ≤ (y ^ (3 * b * (b + g))) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = y ^ (6 * b * (b + g)) := by rw [← Nat.pow_mul]; congr 1; ring
      _ = (y ^ (6 * b)) ^ (b + g) := Nat.pow_mul y (6 * b) (b + g)
      _ ≤ n ^ (b + g) := Nat.pow_le_pow_left hy6b (b + g)
  have hpow_2q : (y ^ b * (expConcBase k * Δ) ^ d * R ^ b) ^ (2 * q) ≤ (n ^ b) ^ (2 * q) := by
    calc (y ^ b * (expConcBase k * Δ) ^ d * R ^ b) ^ (2 * q)
        = ((y ^ b * expConcBase k ^ d * R ^ b) ^ 2) ^ q * (Δ ^ q) ^ (2 * d) := by
          rw [Nat.mul_pow (expConcBase k) Δ d]
          have hre : y ^ b * (expConcBase k ^ d * Δ ^ d) * R ^ b =
              (y ^ b * expConcBase k ^ d * R ^ b) * Δ ^ d := by ring
          rw [hre, Nat.mul_pow, Nat.pow_mul _ 2 q, ← Nat.pow_mul Δ d (2 * q),
            ← Nat.pow_mul Δ q (2 * d)]
          congr 2
          ring
      _ ≤ (n ^ (b + g)) ^ q * (n ^ p) ^ (2 * d) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hcore q) (Nat.pow_le_pow_left hΔ_poly (2 * d))
      _ = n ^ (2 * (p * d) + q * (b + g)) := by
          rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
          congr 1
          ring
      _ = n ^ (2 * (q * b)) := by rw [h2qb_eq]
      _ = (n ^ b) ^ (2 * q) := by rw [← Nat.pow_mul]; congr 1; ring
  exact ⟨hy2, hy_sat, hR2, hkR, nat_le_of_pow_le_pow (by omega) hpow_2q⟩

/-- **Main BKPS (2002) Super-Linear-Density `DAGRes`, `TreeRes`, & `CDCL` Lower Bound
(`bkps_superlinear_random_kcnf_dagRes_lb`):**
for EVERY constant `k ≥ 3` and EVERY rational density exponent `4 * p < q * (k - 2)`
(`Δ ^ q ≤ n ^ p`, i.e., `m = Δ · n ≤ n ^ ((k + 2) / 4 - ε)`):
setting `b := bkpsDAGParamB k p q`, `d := bkpsDAGParamD q = 4 * q`,
`g := bkpsDAGGap k p q ≥ 1`, `y := natRootFloor (6 * b) n = Θ(n ^ (1 / (6 * b)))`, and
`R := y ^ (3 * b + 3 * g - 2)`:
for ALL `n` satisfying `bkpsDAGRootThreshold k p q ≤ y` and ALL `m` with
`n * 2 ^ k ≤ m ≤ Δ * n`, outside a bad event of fraction at most
`(3 * d + 1) / y = O(n ^ (- 1 / (6 * b)))`:
1. Every `F ∈ goodSuperlinearKCNFs n k m R b d` is **unsatisfiable**;
2. Every `DAGResProof F.toCNF` has width `≥ R / (4 * q)` and **super-polynomial size `≥ 2 ^ y`**
   (`2 ^ Ω(n ^ (1 / (6 * b)))`);
3. Every `TreeResProof F.toCNF` has width `≥ R / (4 * q)` and **size `≥ 2 ^ y`**;
4. Every `CDCLRefutation F.toCNF` has **super-polynomial size `≥ 2 ^ (y / 2)`**! -/
theorem bkps_superlinear_random_kcnf_dagRes_lb {n k m Δ p q : Nat}
    (hk : 3 ≤ k) (hq : 1 ≤ q) (hΔ1 : 1 ≤ Δ)
    (hpq : 4 * p < q * (k - 2)) (hΔ_poly : Δ ^ q ≤ n ^ p)
    (hm_lo : n * 2 ^ k ≤ m) (hm_hi : m ≤ Δ * n)
    (hy_lo : bkpsDAGRootThreshold k p q ≤ natRootFloor (6 * bkpsDAGParamB k p q) n) :
    let b := bkpsDAGParamB k p q
    let d := bkpsDAGParamD q
    let g := bkpsDAGGap k p q
    let y := natRootFloor (6 * b) n
    let R := y ^ (3 * b + 3 * g - 2)
    (Finset.univ \ goodSuperlinearKCNFs n k m R b d).card * y ≤
      (3 * d + 1) * Fintype.card (KCNF n k m) ∧
    ∀ F ∈ goodSuperlinearKCNFs n k m R b d,
      F.toCNF.Unsatisfiable ∧
      (∀ π : DAGResProof F.toCNF, R / (4 * q) ≤ π.width ∧ 2 ^ y ≤ π.size) ∧
      (∀ t : TreeResProof F.toCNF, R / (4 * q) ≤ treeResWidth t.tree ∧ 2 ^ y ≤ t.tree.size) ∧
      (∀ π : CDCLRefutation F.toCNF, 2 ^ (y / 2) ≤ π.size) := by
  intro b d g y R
  obtain ⟨hb1, hd1, hg1, h2b, hdiff, _⟩ := bkpsDAGParams_spec hk hq hpq
  obtain ⟨hy2, hy_sat, hR2, hkR, hr_cond⟩ := bkps_poly_dag_radius_valid hk hq hpq hΔ_poly hy_lo
  have hn1 : 1 ≤ n := by
    have hR1 : 0 < R := Nat.lt_of_lt_of_le (by decide : 0 < 2) hR2
    exact le_trans (Nat.mul_pos (by omega : 0 < k) hR1) hkR
  obtain ⟨hcomp, hgood⟩ := bkps_superlinear_parametric_res_and_cdcl_lb hk hn1 hΔ1 hm_lo hm_hi
    hb1 hd1 h2b hy2 hy_sat hkR hR2 hr_cond
  have hy_mid : max (max (8 * q * (k + 1)) (2048 * q ^ 2 * 2 ^ (6 * b)))
      (max (64 * (6 * b * (p + 2)) ^ 2) 16) ≤ y := le_trans (le_max_right _ _) hy_lo
  have hy_8qk : 8 * q * (k + 1) ≤ y :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy_mid
  have hy_Cdag : 2048 * q ^ 2 * 2 ^ (6 * b) ≤ y :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy_mid
  have hy_cdcl : 64 * (6 * b * (p + 2)) ^ 2 ≤ y :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy_mid
  have hy16 : 16 ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy_mid
  have hy_le_R : y ≤ R := by
    dsimp only [R]
    exact Nat.le_self_pow (by omega) y
  let w : Nat := bkpsWidthFloor k R b d
  have hw_ge_R4q : R / (4 * q) ≤ w := by
    dsimp only [w, bkpsWidthFloor]
    rw [hdiff]
    have hR_le : R ≤ 2 * g * (R / 2 + 1) := by
      have h1 : R ≤ 2 * (R / 2 + 1) := by omega
      calc R ≤ 2 * (R / 2 + 1) := h1
        _ = 2 * 1 * (R / 2 + 1) := by ring
        _ ≤ 2 * g * (R / 2 + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hg1)
    dsimp only [d, bkpsDAGParamD]
    exact Nat.div_le_div_right hR_le
  have h16q_wk : R ≤ 16 * q * (w - k) := by
    have h8qk_R : 8 * q * (k + 1) ≤ R := le_trans hy_8qk hy_le_R
    have hR8q_ge : k + 1 ≤ R / (8 * q) := (Nat.le_div_iff_mul_le (by omega)).mpr
      (by rw [Nat.mul_comm]; exact h8qk_R)
    have hdiv_ge : R / (8 * q) ≤ w - k := by
      have h2 : 2 * (R / (8 * q)) ≤ R / (4 * q) := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        calc 2 * (R / (8 * q)) * (4 * q) = (8 * q) * (R / (8 * q)) := by ring
          _ ≤ R := Nat.mul_div_le R (8 * q)
      omega
    have hrem : R < 8 * q * (R / (8 * q) + 1) := by
      have hdm := Nat.div_add_mod R (8 * q)
      have hlt := Nat.mod_lt R (by omega : 0 < 8 * q)
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hR_le_16 : R ≤ 16 * q * (R / (8 * q)) := by
      have hpos : 1 ≤ R / (8 * q) := by omega
      calc R ≤ 8 * q * (R / (8 * q) + 1) := hrem.le
        _ ≤ 8 * q * (2 * (R / (8 * q))) := Nat.mul_le_mul_left _ (by omega)
        _ = 16 * q * (R / (8 * q)) := by ring
    exact le_trans hR_le_16 (Nat.mul_le_mul_left (16 * q) hdiv_ge)
  have hy_le_wk : y ≤ w - k := by
    have h2 : 16 * q * y ≤ R := by
      have hy_16q : 16 * q ≤ y := by
        have : 16 * q ≤ 2048 * q ^ 2 * 2 ^ (6 * b) := by
          have h1 : 1 ≤ 2 ^ (6 * b) := Nat.one_le_pow _ 2 (by omega)
          have hq2 : q ≤ q ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left q hq
          nlinarith
        omega
      have hy2_R : y ^ 2 ≤ R := by
        dsimp only [R]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      calc 16 * q * y ≤ y * y := Nat.mul_le_mul_right y hy_16q
        _ = y ^ 2 := (Nat.pow_two y).symm
        _ ≤ R := hy2_R
    have hmul : 16 * q * y ≤ 16 * q * (w - k) := le_trans h2 h16q_wk
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hn_lt_2y : n ≤ 2 ^ (6 * b) * y ^ (6 * b) := by
    have hlt := lt_succ_natRootFloor_pow (e := 6 * b) (n := n) (by omega)
    have hy1_le : y + 1 ≤ 2 * y := by omega
    calc n ≤ (y + 1) ^ (6 * b) := hlt.le
      _ ≤ (2 * y) ^ (6 * b) := Nat.pow_le_pow_left hy1_le (6 * b)
      _ = 2 ^ (6 * b) * y ^ (6 * b) := Nat.mul_pow 2 y (6 * b)
  have hy_le_dag_exp : y ≤ (w - k) ^ 2 / (8 * n) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hR2_ge : y ^ (6 * b) * y ^ 2 ≤ R ^ 2 := by
      dsimp only [R]
      rw [← Nat.pow_mul, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hmul : (16 * q) ^ 2 * (y * (8 * n)) ≤ (16 * q) ^ 2 * (w - k) ^ 2 := by
      calc (16 * q) ^ 2 * (y * (8 * n))
          ≤ (16 * q) ^ 2 * (y * (8 * (2 ^ (6 * b) * y ^ (6 * b)))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left y (Nat.mul_le_mul_left 8 hn_lt_2y))
        _ = (2048 * q ^ 2 * 2 ^ (6 * b)) * y * y ^ (6 * b) := by ring
        _ ≤ y * y * y ^ (6 * b) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right y hy_Cdag)
        _ = y ^ (6 * b) * y ^ 2 := by ring
        _ ≤ R ^ 2 := hR2_ge
        _ ≤ (16 * q * (w - k)) ^ 2 := Nat.pow_le_pow_left h16q_wk 2
        _ = (16 * q) ^ 2 * (w - k) ^ 2 := Nat.mul_pow (16 * q) (w - k) 2
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have hE1 : 1 ≤ 6 * b * (p + 2) := by
    have : 1 ≤ 6 * b := by omega
    exact Nat.mul_pos this (by omega)
  have h2y_E : (2 * y) ^ (6 * b * (p + 2)) ≤ 2 ^ (y / 4) :=
    two_mul_pow_le_two_pow_div_four hE1 hy_cdcl
  have hn_le_2y6b : n ≤ (2 * y) ^ (6 * b) := by
    rw [Nat.mul_pow]
    exact hn_lt_2y
  have hΔ_le_np : Δ ≤ n ^ p := by
    have h1 : Δ ^ q ≤ (n ^ p) ^ q := le_trans hΔ_poly (Nat.le_self_pow (by omega) (n ^ p))
    exact nat_le_of_pow_le_pow hq h1
  have hm1_le : m + 1 ≤ 2 ^ (y / 4) := by
    have hm_le_np2 : m + 1 ≤ n ^ (p + 2) := by
      have hn2 : 2 ≤ n := by
        have : 2 ^ 6 ≤ y ^ (6 * b) := by
          calc 2 ^ 6 ≤ 2 ^ (6 * b) := Nat.pow_le_pow_right (by omega) (by omega)
            _ ≤ y ^ (6 * b) := Nat.pow_le_pow_left hy2 (6 * b)
        have h6b : y ^ (6 * b) ≤ n := natRootFloor_pow_le (by omega)
        omega
      calc m + 1 ≤ Δ * n + 1 := Nat.add_le_add_right hm_hi 1
        _ ≤ n ^ p * n + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right n hΔ_le_np) 1
        _ = n ^ (p + 1) + 1 := by rw [Nat.pow_succ]
        _ ≤ n ^ (p + 1) + n ^ (p + 1) :=
            Nat.add_le_add_left (Nat.one_le_pow (p + 1) n hn1) _
        _ = 2 * n ^ (p + 1) := by ring
        _ ≤ n * n ^ (p + 1) := Nat.mul_le_mul_right _ hn2
        _ = n ^ (p + 2) := by
            have : n ^ (p + 2) = n ^ (p + 1) * n := Nat.pow_succ n (p + 1)
            rw [this, Nat.mul_comm]
    calc m + 1 ≤ n ^ (p + 2) := hm_le_np2
      _ ≤ ((2 * y) ^ (6 * b)) ^ (p + 2) := Nat.pow_le_pow_left hn_le_2y6b (p + 2)
      _ = (2 * y) ^ (6 * b * (p + 2)) := (Nat.pow_mul (2 * y) (6 * b) (p + 2)).symm
      _ ≤ 2 ^ (y / 4) := h2y_E
  have hn1_le : n + 1 ≤ 2 ^ (y / 4) := by
    have h1 : n + 1 ≤ n * 2 ^ k + 1 := Nat.add_le_add_right
      (Nat.le_mul_of_pos_right n (Nat.pow_pos (by omega : 0 < 2))) 1
    exact le_trans (le_trans h1 (Nat.add_le_add_right hm_lo 1)) hm1_le
  refine ⟨hcomp, fun F hF => ?_⟩
  obtain ⟨hunsat, hdag, htree, hcdcl⟩ := hgood F hF
  refine ⟨hunsat, fun π => ?_, fun t => ?_, fun π => ?_⟩
  · exact ⟨le_trans hw_ge_R4q (hdag π).1,
      le_trans (Nat.pow_le_pow_right (by omega) hy_le_dag_exp) (hdag π).2⟩
  · exact ⟨le_trans hw_ge_R4q (htree t).1,
      le_trans (Nat.pow_le_pow_right (by omega) hy_le_wk) (htree t).2.2⟩
  · have hcdcl_y : 2 ^ y ≤ m + 1 + π.size * (n + 1) :=
      le_trans (Nat.pow_le_pow_right (by omega) hy_le_dag_exp) (hcdcl π)
    by_contra hlt
    have hsz_lt : π.size < 2 ^ (y / 2) := Nat.lt_of_not_ge hlt
    have hrhs_lt : m + 1 + π.size * (n + 1) < 2 ^ y := by
      have h1 : π.size * (n + 1) ≤ 2 ^ (y / 2) * 2 ^ (y / 4) :=
        Nat.mul_le_mul hsz_lt.le hn1_le
      have hstrict : 2 ^ (y / 4) < 2 ^ (y / 2) * 2 ^ (y / 4) := by
        have h2y2 : 1 < 2 ^ (y / 2) := by
          calc 1 < 2 ^ 1 := by decide
            _ ≤ 2 ^ (y / 2) := Nat.pow_le_pow_right (by omega) (by omega)
        calc 2 ^ (y / 4) = 1 * 2 ^ (y / 4) := (Nat.one_mul _).symm
          _ < 2 ^ (y / 2) * 2 ^ (y / 4) :=
            Nat.mul_lt_mul_of_pos_right h2y2 (Nat.pow_pos (by omega : 0 < 2))
      have hsum_exp : y / 2 + y / 4 + 1 ≤ y := by omega
      have hle_y : 2 ^ (y / 2) * 2 ^ (y / 4) + 2 ^ (y / 2) * 2 ^ (y / 4) ≤ 2 ^ y := by
        calc 2 ^ (y / 2) * 2 ^ (y / 4) + 2 ^ (y / 2) * 2 ^ (y / 4)
            = 2 ^ (y / 2 + y / 4 + 1) := by rw [← Nat.pow_add, Nat.pow_succ]; ring
          _ ≤ 2 ^ y := Nat.pow_le_pow_right (by omega) hsum_exp
      omega
    omega

/-- **BKPS (2002) Random `3`-CNF `n ^ (5 / 4 - ε)` `DAGRes`, `TreeRes`, & `CDCL` Lower Bound
(`bkps_superlinear_3cnf_dagRes_lb`):**
specializes `bkps_superlinear_random_kcnf_dagRes_lb` directly to `k = 3` and every rational
exponent `4 * p < q` (`Δ ^ q ≤ n ^ p`, i.e., `m = Δ · n ≤ n ^ (5 / 4 - ε)`), proving
super-polynomial `2 ^ y = 2 ^ Ω(n ^ (1 / (6 * (4 * p + q))))` `DAGRes` and `TreeRes` size and
`2 ^ (y / 2)` `CDCL + Restarts` size with failure probability `≤ (12 * q + 1) / y`. -/
theorem bkps_superlinear_3cnf_dagRes_lb {n Δ p q : Nat}
    (hq : 1 ≤ q) (hΔ8 : 8 ≤ Δ)
    (hpq : 4 * p < q) (hΔ_poly : Δ ^ q ≤ n ^ p)
    (hy_lo : bkpsDAGRootThreshold 3 p q ≤ natRootFloor (6 * bkpsDAGParamB 3 p q) n) :
    let b := bkpsDAGParamB 3 p q
    let d := bkpsDAGParamD q
    let g := bkpsDAGGap 3 p q
    let y := natRootFloor (6 * b) n
    let R := y ^ (3 * b + 3 * g - 2)
    (Finset.univ \ goodSuperlinearKCNFs n 3 (Δ * n) R b d).card * y ≤
      (3 * d + 1) * Fintype.card (KCNF n 3 (Δ * n)) ∧
    ∀ F ∈ goodSuperlinearKCNFs n 3 (Δ * n) R b d,
      F.toCNF.Unsatisfiable ∧
      (∀ π : DAGResProof F.toCNF, R / (4 * q) ≤ π.width ∧ 2 ^ y ≤ π.size) ∧
      (∀ t : TreeResProof F.toCNF, R / (4 * q) ≤ treeResWidth t.tree ∧ 2 ^ y ≤ t.tree.size) ∧
      (∀ π : CDCLRefutation F.toCNF, 2 ^ (y / 2) ≤ π.size) := by
  have hm_lo : n * 2 ^ 3 ≤ Δ * n := by
    calc n * 2 ^ 3 = 8 * n := by ring
      _ ≤ Δ * n := Nat.mul_le_mul_right n hΔ8
  exact bkps_superlinear_random_kcnf_dagRes_lb (n := n) (k := 3) (m := Δ * n) (Δ := Δ)
    (p := p) (q := q) (by omega) hq (by omega) (by simpa using hpq) hΔ_poly hm_lo (le_refl _) hy_lo

/-! ## Section 3: Deterministic Linear-Size `2`-CNF `DPLL` Refutation Engine & Prefix Lifting -/

/-- A binary (`2`-literal) clause represented as an ordered pair of literals. -/
abbrev TwoClause (n : Nat) := Lit n × Lit n

/-- Negation of a propositional literal. -/
def litNeg {n : Nat} (l : Lit n) : Lit n :=
  ⟨l.var, !l.sign⟩

/-- Double literal negation is the identity. -/
@[simp] theorem litNeg_litNeg {n : Nat} (l : Lit n) : litNeg (litNeg l) = l := by
  cases l with
  | mk v s => cases s <;> rfl

/-- Embed a `TwoClause n` into a `Clause n`. -/
def twoClauseToClause {n : Nat} (p : TwoClause n) : Clause n :=
  [p.1, p.2]

/-- Embed a list of `TwoClause n` into a `CNF n`. -/
def twoCNFToCNF {n : Nat} (G : List (TwoClause n)) : CNF n :=
  G.map twoClauseToClause

/-- Directed implication edge `a → b` induced by a `2`-CNF `G`: either `(¬a ∨ b) ∈ G` or
`(b ∨ ¬a) ∈ G`. -/
def TwoEdge {n : Nat} (G : List (TwoClause n)) (a b : Lit n) : Prop :=
  (litNeg a, b) ∈ G ∨ (b, litNeg a) ∈ G

/-- Reflexive-transitive closure of `TwoEdge G`. -/
abbrev TwoReach {n : Nat} (G : List (TwoClause n)) : Lit n → Lit n → Prop :=
  Relation.ReflTransGen (TwoEdge G)

/-- Contraposition for a single `TwoEdge` step. -/
theorem twoEdge_contrapose {n : Nat} {G : List (TwoClause n)} {a b : Lit n}
    (h : TwoEdge G a b) : TwoEdge G (litNeg b) (litNeg a) := by
  dsimp only [TwoEdge] at h ⊢
  rw [litNeg_litNeg]
  exact h.symm

/-- Contraposition for `TwoReach`: `a →* b` implies `¬b →* ¬a`. -/
theorem twoReach_contrapose {n : Nat} {G : List (TwoClause n)} {a b : Lit n}
    (h : TwoReach G a b) : TwoReach G (litNeg b) (litNeg a) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (twoEdge_contrapose hstep) ih

private def ImplicationClosed {n : Nat} (G : List (TwoClause n)) (ρ : PartialAssign n) : Prop :=
  ∀ l₁ l₂ : Lit n, ρ l₁.var = some l₁.sign → TwoReach G l₁ l₂ → ρ l₂.var = some l₂.sign

private theorem twoCNF_sat_of_no_contradiction_aux {n : Nat} (G : List (TwoClause n))
    (hno : ∀ v : Fin n, ¬ (TwoReach G ⟨v, true⟩ ⟨v, false⟩ ∧ TwoReach G ⟨v, false⟩ ⟨v, true⟩)) :
    ∀ (u : Nat) (ρ : PartialAssign n),
      ((Finset.univ : Finset (Fin n)).filter (fun v => (ρ v).isNone)).card ≤ u →
      ImplicationClosed G ρ →
      ∃ a : Assignment n, (twoCNFToCNF G).eval a = true := by
  classical
  intro u
  induction u with
  | zero =>
      intro ρ hcard hclosed
      have hall : ∀ v : Fin n, ∃ b : Bool, ρ v = some b := by
        intro v
        cases hrv : ρ v with
        | some b => exact ⟨b, rfl⟩
        | none =>
            have hv : v ∈ (Finset.univ : Finset (Fin n)).filter (fun w => (ρ w).isNone) := by
              simp [hrv]
            have hpos := Finset.card_pos.mpr ⟨v, hv⟩
            omega
      let a : Assignment n := fun v => (ρ v).getD false
      have ha_eq : ∀ v : Fin n, ρ v = some (a v) := by
        intro v
        obtain ⟨b, hb⟩ := hall v
        simp [a, hb]
      refine ⟨a, (CNF.eval_eq_true_iff _ a).mpr fun c hc => ?_⟩
      obtain ⟨⟨l₁, l₂⟩, hpG, rfl⟩ := List.mem_map.mp hc
      rw [twoClauseToClause, Clause.eval_eq_true_iff]
      by_cases hl1 : l₁.eval a = true
      · exact ⟨l₁, List.mem_cons_self, hl1⟩
      · have hne : a l₁.var = !l₁.sign := by
          dsimp only [Lit.eval] at hl1
          cases ha : a l₁.var <;> cases hs : l₁.sign <;> simp [ha, hs] at hl1 ⊢
        have hρ1 : ρ (litNeg l₁).var = some (litNeg l₁).sign := by
          dsimp only [litNeg]
          rw [ha_eq l₁.var, hne]
        have hedge : TwoEdge G (litNeg l₁) l₂ := by
          dsimp only [TwoEdge]
          rw [litNeg_litNeg]
          exact Or.inl hpG
        have hρ2 : ρ l₂.var = some l₂.sign :=
          hclosed (litNeg l₁) l₂ hρ1 (Relation.ReflTransGen.single hedge)
        have ha2 : a l₂.var = l₂.sign := by
          have := ha_eq l₂.var
          rw [hρ2] at this
          exact (Option.some.inj this).symm
        refine ⟨l₂, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
        dsimp only [Lit.eval]
        rw [ha2]
        simp
  | succ u ih =>
      intro ρ hcard hclosed
      by_cases hempty : ((Finset.univ : Finset (Fin n)).filter (fun v => (ρ v).isNone)).card = 0
      · exact ih ρ (by omega) hclosed
      · have hne : ((Finset.univ : Finset (Fin n)).filter (fun v => (ρ v).isNone)).Nonempty :=
          Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
        obtain ⟨v₀, hv₀⟩ := hne
        have hv₀_none : ρ v₀ = none := by
          have := (Finset.mem_filter.mp hv₀).2
          exact Option.isNone_iff_eq_none.mp this
        have hb₀_ex : ∃ b₀ : Bool, ¬ TwoReach G ⟨v₀, b₀⟩ ⟨v₀, !b₀⟩ := by
          by_cases ht : TwoReach G ⟨v₀, true⟩ ⟨v₀, false⟩
          · exact ⟨false, fun hf => hno v₀ ⟨ht, hf⟩⟩
          · exact ⟨true, ht⟩
        obtain ⟨b₀, hb₀⟩ := hb₀_ex
        let l₀ : Lit n := ⟨v₀, b₀⟩
        have hno_contra : ¬ TwoReach G l₀ (litNeg l₀) := hb₀
        let ρ' : PartialAssign n := fun w =>
          match ρ w with
          | some b => some b
          | none =>
              if TwoReach G l₀ ⟨w, true⟩ then some true
              else if TwoReach G l₀ ⟨w, false⟩ then some false
              else none
        have hρ'_ext : ∀ w b, ρ w = some b → ρ' w = some b := by
          intro w b hw
          dsimp only [ρ']
          rw [hw]
        have hρ'_v₀ : ρ' v₀ = some b₀ := by
          dsimp only [ρ']
          rw [hv₀_none]
          cases hb0 : b₀
          · have hnt : ¬ TwoReach G l₀ ⟨v₀, true⟩ := by
              intro ht
              exact hno_contra (by simpa [l₀, litNeg, hb0] using ht)
            have hrf : TwoReach G l₀ ⟨v₀, false⟩ := by
              simpa [l₀, hb0] using (Relation.ReflTransGen.refl : TwoReach G l₀ l₀)
            simp [hnt, hrf]
          · have hrt : TwoReach G l₀ ⟨v₀, true⟩ := by
              simpa [l₀, hb0] using (Relation.ReflTransGen.refl : TwoReach G l₀ l₀)
            simp [hrt]
        have hcard' : ((Finset.univ : Finset (Fin n)).filter (fun v => (ρ' v).isNone)).card ≤ u := by
          have hss : (Finset.univ : Finset (Fin n)).filter (fun v => (ρ' v).isNone) ⊂
              (Finset.univ : Finset (Fin n)).filter (fun v => (ρ v).isNone) := by
            rw [Finset.ssubset_iff_subset_ne]
            constructor
            · intro w hw
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isNone_iff_eq_none] at hw ⊢
              cases hrw : ρ w with
              | none => rfl
              | some b => rw [hρ'_ext w b hrw] at hw; cases hw
            · intro heq
              have hv₀_in : v₀ ∈ (Finset.univ : Finset (Fin n)).filter (fun v => (ρ' v).isNone) :=
                heq ▸ hv₀
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, hρ'_v₀,
                Option.isNone_some] at hv₀_in
              cases hv₀_in
          have hlt := Finset.card_lt_card hss
          omega
        have hclosed' : ImplicationClosed G ρ' := by
          intro l₁ l₂ h1 hreach
          cases hρ1 : ρ l₁.var with
          | some b =>
              have hbeq : b = l₁.sign := by
                have := hρ'_ext l₁.var b hρ1
                rw [h1] at this
                exact (Option.some.inj this).symm
              subst hbeq
              exact hρ'_ext l₂.var l₂.sign (hclosed l₁ l₂ hρ1 hreach)
          | none =>
              have hl0_l1 : TwoReach G l₀ l₁ := by
                dsimp only [ρ'] at h1
                rw [hρ1] at h1
                cases l₁ with
                | mk v1 s1 =>
                    dsimp only at h1 ⊢
                    cases s1
                    · by_cases ht : TwoReach G l₀ ⟨v1, true⟩
                      · simp [ht] at h1
                      · by_cases hf : TwoReach G l₀ ⟨v1, false⟩
                        · exact hf
                        · simp [ht, hf] at h1
                    · by_cases ht : TwoReach G l₀ ⟨v1, true⟩
                      · exact ht
                      · by_cases hf : TwoReach G l₀ ⟨v1, false⟩
                        · simp [ht, hf] at h1
                        · simp [ht, hf] at h1
              have hl0_l2 : TwoReach G l₀ l₂ := Relation.ReflTransGen.trans hl0_l1 hreach
              cases hρ2 : ρ l₂.var with
              | some b =>
                  by_cases hbe : b = l₂.sign
                  · subst hbe; exact hρ'_ext l₂.var l₂.sign hρ2
                  · exfalso
                    have hbn : b = !l₂.sign := by
                      cases b <;> cases hs : l₂.sign <;> simp_all
                    have hρ_neg : ρ (litNeg l₂).var = some (litNeg l₂).sign := by
                      dsimp only [litNeg]; rw [hρ2, hbn]
                    have hback : TwoReach G (litNeg l₂) (litNeg l₀) := twoReach_contrapose hl0_l2
                    have hρ_v0 := hclosed (litNeg l₂) (litNeg l₀) hρ_neg hback
                    dsimp only [litNeg, l₀] at hρ_v0
                    rw [hv₀_none] at hρ_v0
                    cases hρ_v0
              | none =>
                  have hnot_neg : ¬ TwoReach G l₀ (litNeg l₂) := by
                    intro hneg
                    have hback : TwoReach G l₂ (litNeg l₀) := by
                      simpa [litNeg_litNeg] using twoReach_contrapose hneg
                    exact hno_contra (Relation.ReflTransGen.trans hl0_l2 hback)
                  dsimp only [ρ']
                  rw [hρ2]
                  cases l₂ with
                  | mk v2 s2 =>
                      dsimp only [litNeg] at hnot_neg ⊢
                      cases s2
                      · have hnt : ¬ TwoReach G l₀ ⟨v2, true⟩ := hnot_neg
                        simp [hnt, hl0_l2]
                      · simp [hl0_l2]
        exact ih ρ' hcard' hclosed'

/-- **Krom's Theorem (`twoCNF_unsat_exists_contradiction_var`):**
every unsatisfiable `2`-CNF `G : List (TwoClause n)` has some variable `v : Fin n` with
bidirectional implication chains `⟨v, true⟩ →* ⟨v, false⟩` and `⟨v, false⟩ →* ⟨v, true⟩`. -/
theorem twoCNF_unsat_exists_contradiction_var {n : Nat} (G : List (TwoClause n))
    (hunsat : (twoCNFToCNF G).Unsatisfiable) :
    ∃ v : Fin n, TwoReach G ⟨v, true⟩ ⟨v, false⟩ ∧ TwoReach G ⟨v, false⟩ ⟨v, true⟩ := by
  by_contra hnone
  have hno : ∀ v : Fin n, ¬ (TwoReach G ⟨v, true⟩ ⟨v, false⟩ ∧ TwoReach G ⟨v, false⟩ ⟨v, true⟩) :=
    fun v hv => hnone ⟨v, hv⟩
  have hclosed0 : ImplicationClosed G (emptyAssign n) := fun _ _ h _ => by cases h
  obtain ⟨a, ha⟩ := twoCNF_sat_of_no_contradiction_aux G hno n (emptyAssign n)
    (le_trans (Finset.card_filter_le _ _) (by simp)) hclosed0
  have hfalse := hunsat a
  rw [ha] at hfalse
  cases hfalse

private def TwoPath {n : Nat} (G : List (TwoClause n)) : Lit n → List (Lit n) → Prop
  | _, [] => True
  | a, b :: rest => TwoEdge G a b ∧ TwoPath G b rest

private def pathEnd {n : Nat} : Lit n → List (Lit n) → Lit n
  | a, [] => a
  | _, b :: rest => pathEnd b rest

private theorem twoPath_suffix {n : Nat} {G : List (TwoClause n)} :
    ∀ {c a : Lit n} {pref suff : List (Lit n)},
      TwoPath G c (pref ++ a :: suff) →
      TwoPath G a suff ∧ pathEnd c (pref ++ a :: suff) = pathEnd a suff
  | _, _, [], _, hp => ⟨hp.2, rfl⟩
  | _, _, x :: _pref', _, hp => twoPath_suffix (c := x) hp.2

private theorem twoReach_exists_nodup_path {n : Nat} {G : List (TwoClause n)} {a b : Lit n}
    (h : TwoReach G a b) :
    ∃ rest : List (Lit n), (a :: rest).Nodup ∧ TwoPath G a rest ∧ pathEnd a rest = b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], List.nodup_singleton _, trivial, rfl⟩
  | @head a' c' hedge _ ih =>
      obtain ⟨rest, hnd, hpath, hend⟩ := ih
      by_cases hmem : a' ∈ c' :: rest
      · obtain ⟨pref, suff, hsplit⟩ := List.mem_iff_append.mp hmem
        cases pref with
        | nil =>
            simp only [List.nil_append, List.cons.injEq] at hsplit
            obtain ⟨rfl, rfl⟩ := hsplit
            exact ⟨rest, hnd, hpath, hend⟩
        | cons x xs =>
            simp only [List.cons_append, List.cons.injEq] at hsplit
            obtain ⟨rfl, rfl⟩ := hsplit
            have ⟨hp_suff, hend_suff⟩ := twoPath_suffix hpath
            have hnd_suff : (a' :: suff).Nodup := by
              have hsub : List.Sublist (a' :: suff) (c' :: (xs ++ a' :: suff)) :=
                List.Sublist.cons c' (List.sublist_append_right xs (a' :: suff))
              exact hnd.sublist hsub
            exact ⟨suff, hnd_suff, hp_suff, hend_suff.symm.trans hend⟩
      · exact ⟨c' :: rest, List.nodup_cons.mpr ⟨hmem, hnd⟩, ⟨hedge, hpath⟩, hend⟩

private noncomputable def twoPathToDPLL {n : Nat} (G : List (TwoClause n)) :
    Lit n → List (Lit n) → PartialAssign n → DPLLTree n
  | _, [], _ => .falsified []
  | a, b :: rest, ρ =>
      let c_edge : Clause n :=
        haveI := Classical.dec ((litNeg a, b) ∈ G)
        if (litNeg a, b) ∈ G then [litNeg a, b] else [b, litNeg a]
      match ρ b.var with
      | some val =>
          if val = !b.sign then .falsified c_edge
          else twoPathToDPLL G b rest ρ
      | none =>
          if b.sign = true then
            .branch b.var (.falsified c_edge) (twoPathToDPLL G b rest (assignSet ρ b.var true))
          else
            .branch b.var (twoPathToDPLL G b rest (assignSet ρ b.var false)) (.falsified c_edge)

private theorem twoPathToDPLL_size_le {n : Nat} (G : List (TwoClause n)) :
    ∀ (a : Lit n) (rest : List (Lit n)) (ρ : PartialAssign n),
      (twoPathToDPLL G a rest ρ).size ≤ 2 * rest.length + 1 ∧
      (twoPathToDPLL G a rest ρ).leaves ≤ rest.length + 1
  | _, [], _ => ⟨by simp [twoPathToDPLL, DPLLTree.size], by simp [twoPathToDPLL, DPLLTree.leaves]⟩
  | a, b :: rest, ρ => by
      dsimp only [twoPathToDPLL]
      cases hρ : ρ b.var with
      | some val =>
          dsimp only
          by_cases hv : val = !b.sign
          · simp [hv, DPLLTree.size, DPLLTree.leaves]
          · simp only [hv, ↓reduceIte]
            obtain ⟨hs, hl⟩ := twoPathToDPLL_size_le G b rest ρ
            simp only [List.length_cons]
            exact ⟨by omega, by omega⟩
      | none =>
          dsimp only
          by_cases hbs : b.sign = true
          · simp only [hbs, ↓reduceIte]
            simp only [DPLLTree.size, DPLLTree.leaves, List.length_cons]
            obtain ⟨hs, hl⟩ := twoPathToDPLL_size_le G b rest (assignSet ρ b.var true)
            exact ⟨by omega, by omega⟩
          · simp only [hbs, Bool.false_eq_true, ↓reduceIte]
            simp only [DPLLTree.size, DPLLTree.leaves, List.length_cons]
            obtain ⟨hs, hl⟩ := twoPathToDPLL_size_le G b rest (assignSet ρ b.var false)
            exact ⟨by omega, by omega⟩

private theorem twoPathToDPLL_valid {n : Nat} (G : List (TwoClause n)) :
    ∀ (a : Lit n) (rest : List (Lit n)) (ρ : PartialAssign n),
      TwoPath G a rest →
      ρ a.var = some a.sign →
      ρ (pathEnd a rest).var = some (!(pathEnd a rest).sign) →
      (twoPathToDPLL G a rest ρ).isValid (twoCNFToCNF G) ρ = true
  | a, [], ρ, _, ha, hend => by
      dsimp only [pathEnd] at hend
      rw [ha] at hend
      have hne := Option.some.inj hend
      cases hs : a.sign <;> simp [hs] at hne
  | a, b :: rest, ρ, ⟨hedge, hrest⟩, ha, hend => by
      let c_edge : Clause n :=
        haveI := Classical.dec ((litNeg a, b) ∈ G)
        if (litNeg a, b) ∈ G then [litNeg a, b] else [b, litNeg a]
      have hc_mem : c_edge ∈ twoCNFToCNF G := by
        dsimp only [c_edge, twoCNFToCNF]
        split_ifs with h1
        · exact List.mem_map.mpr ⟨(litNeg a, b), h1, rfl⟩
        · have h2 : (b, litNeg a) ∈ G := hedge.resolve_left h1
          exact List.mem_map.mpr ⟨(b, litNeg a), h2, rfl⟩
      have hc_fals : ∀ ρ' : PartialAssign n,
          ρ' a.var = some a.sign → ρ' b.var = some (!b.sign) →
          Clause.falsifiedBy ρ' c_edge = true := by
        intro ρ' ha' hb'
        refine (Clause.falsifiedBy_iff ρ' c_edge).mpr fun l hl => ?_
        have hlit : l = litNeg a ∨ l = b := by
          dsimp only [c_edge] at hl
          split_ifs at hl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;> tauto
        rcases hlit with rfl | rfl
        · dsimp only [litNeg]; rw [ha', Bool.not_not]
        · exact hb'
      dsimp only [twoPathToDPLL]
      change (match ρ b.var with
        | some val =>
            if val = !b.sign then DPLLTree.falsified c_edge
            else twoPathToDPLL G b rest ρ
        | none =>
            if b.sign = true then
              DPLLTree.branch b.var (DPLLTree.falsified c_edge)
                (twoPathToDPLL G b rest (assignSet ρ b.var true))
            else
              DPLLTree.branch b.var (twoPathToDPLL G b rest (assignSet ρ b.var false))
                (DPLLTree.falsified c_edge)).isValid
        (twoCNFToCNF G) ρ = true
      cases hρb : ρ b.var with
      | some val =>
          dsimp only
          by_cases hv : val = !b.sign
          · simp only [hv, ↓reduceIte, DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hc_mem, hc_fals ρ ha (hv ▸ hρb)⟩
          · simp only [hv, ↓reduceIte]
            have hval : val = b.sign := by
              cases val <;> cases hs : b.sign <;> simp_all
            subst hval
            exact twoPathToDPLL_valid G b rest ρ hrest hρb hend
      | none =>
          have hne_end : (pathEnd b rest).var ≠ b.var := by
            intro heq
            dsimp only [pathEnd] at hend
            rw [heq, hρb] at hend
            cases hend
          have hne_a : a.var ≠ b.var := by
            intro heq
            rw [heq, hρb] at ha
            cases ha
          dsimp only
          by_cases hbs : b.sign = true
          · simp only [hbs, ↓reduceIte, DPLLTree.isValid, Bool.and_eq_true,
              Option.isNone_iff_eq_none, decide_eq_true_eq]
            refine ⟨⟨hρb, hc_mem, hc_fals _ ?_ ?_⟩, ?_⟩
            · rw [assignSet_ne ρ hne_a]; exact ha
            · rw [assignSet_self, hbs]; rfl
            · refine twoPathToDPLL_valid G b rest (assignSet ρ b.var true) hrest ?_ ?_
              · rw [assignSet_self, hbs]
              · rw [assignSet_ne ρ hne_end]; exact hend
          · have hbs_f : b.sign = false := Bool.eq_false_iff.mpr hbs
            simp only [hbs, Bool.false_eq_true, ↓reduceIte, DPLLTree.isValid, Bool.and_eq_true,
              Option.isNone_iff_eq_none, decide_eq_true_eq]
            refine ⟨⟨hρb, ?_⟩, hc_mem, hc_fals _ ?_ ?_⟩
            · refine twoPathToDPLL_valid G b rest (assignSet ρ b.var false) hrest ?_ ?_
              · rw [assignSet_self, hbs_f]
              · rw [assignSet_ne ρ hne_end]; exact hend
            · rw [assignSet_ne ρ hne_a]; exact ha
            · rw [assignSet_self, hbs_f]; rfl

/-- **Deterministic Linear-Size `2`-CNF `DPLL` & `TreeRes` Refutation Engine
(`twoCNF_unsat_dpll_linear_ub`):**
EVERY unsatisfiable `2`-CNF `G : List (TwoClause n)` admits a `DPLLRefutation (twoCNFToCNF G)` of
size `≤ 8 * n + 3` and leaf count `≤ 4 * n + 2` (and hence a `TreeResProof` with `≤ 4 * n + 2`
leaves). -/
theorem twoCNF_unsat_dpll_linear_ub {n : Nat} (G : List (TwoClause n))
    (hunsat : (twoCNFToCNF G).Unsatisfiable) :
    ∃ d : DPLLRefutation (twoCNFToCNF G), d.tree.size ≤ 8 * n + 3 ∧ d.tree.leaves ≤ 4 * n + 2 := by
  classical
  obtain ⟨v, htf, hft⟩ := twoCNF_unsat_exists_contradiction_var G hunsat
  obtain ⟨restT, hndT, hpathT, hendT⟩ := twoReach_exists_nodup_path htf
  obtain ⟨restF, hndF, hpathF, hendF⟩ := twoReach_exists_nodup_path hft
  have hlenT : restT.length ≤ 2 * n := by
    have h1 : (⟨v, true⟩ :: restT).length ≤ Fintype.card (Lit n) := by
      rw [← List.toFinset_card_of_nodup hndT]
      exact Finset.card_le_univ _
    rw [card_lit n, List.length_cons] at h1
    omega
  have hlenF : restF.length ≤ 2 * n := by
    have h1 : (⟨v, false⟩ :: restF).length ≤ Fintype.card (Lit n) := by
      rw [← List.toFinset_card_of_nodup hndF]
      exact Finset.card_le_univ _
    rw [card_lit n, List.length_cons] at h1
    omega
  let ρF : PartialAssign n := assignSet (emptyAssign n) v false
  let ρT : PartialAssign n := assignSet (emptyAssign n) v true
  let tF : DPLLTree n := twoPathToDPLL G ⟨v, false⟩ restF ρF
  let tT : DPLLTree n := twoPathToDPLL G ⟨v, true⟩ restT ρT
  have hvF : tF.isValid (twoCNFToCNF G) ρF = true :=
    twoPathToDPLL_valid G ⟨v, false⟩ restF ρF hpathF (by simp [ρF]) (by rw [hendF]; simp [ρF])
  have hvT : tT.isValid (twoCNFToCNF G) ρT = true :=
    twoPathToDPLL_valid G ⟨v, true⟩ restT ρT hpathT (by simp [ρT]) (by rw [hendT]; simp [ρT])
  obtain ⟨hsF, hlF⟩ := twoPathToDPLL_size_le G ⟨v, false⟩ restF ρF
  obtain ⟨hsT, hlT⟩ := twoPathToDPLL_size_le G ⟨v, true⟩ restT ρT
  refine ⟨⟨.branch v tF tT, ?_⟩, ?_, ?_⟩
  · simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none]
    exact ⟨⟨rfl, hvF⟩, hvT⟩
  · simp only [DPLLTree.size]
    dsimp only [tF, tT]
    omega
  · simp only [DPLLTree.leaves]
    dsimp only [tF, tT]
    omega

/-- Combine a base partial assignment `ρ₀` with a subsequent assignment `ρ` (with `ρ₀` taking
precedence). -/
def combineAssign {n : Nat} (ρ₀ ρ : PartialAssign n) : PartialAssign n :=
  fun v => match ρ₀ v with
    | some b => some b
    | none => ρ v

/-- Lift a `DPLLTree` refuting a `ρ₀`-projected CNF to a `DPLLTree` refuting `cnf` under `ρ₀`,
pruning branches already decided by `ρ₀` and mapping each projected clause leaf via `liftClause`. -/
def liftDPLLTree {n : Nat} (ρ₀ : PartialAssign n) (liftClause : Clause n → Clause n) :
    DPLLTree n → DPLLTree n
  | .falsified c => .falsified (liftClause c)
  | .branch v l r =>
      match ρ₀ v with
      | some false => liftDPLLTree ρ₀ liftClause l
      | some true => liftDPLLTree ρ₀ liftClause r
      | none => .branch v (liftDPLLTree ρ₀ liftClause l) (liftDPLLTree ρ₀ liftClause r)

/-- `liftDPLLTree` never increases tree size or leaf count. -/
theorem liftDPLLTree_size_leaves_le {n : Nat} (ρ₀ : PartialAssign n)
    (liftClause : Clause n → Clause n) (t : DPLLTree n) :
    (liftDPLLTree ρ₀ liftClause t).size ≤ t.size ∧
    (liftDPLLTree ρ₀ liftClause t).leaves ≤ t.leaves := by
  induction t with
  | falsified _ => exact ⟨le_refl _, le_refl _⟩
  | branch v l r ihL ihR =>
      dsimp only [liftDPLLTree, DPLLTree.size, DPLLTree.leaves]
      cases ρ₀ v with
      | none =>
          simp only [DPLLTree.size, DPLLTree.leaves]
          exact ⟨by omega, by omega⟩
      | some b =>
          cases b
          · dsimp only
            exact ⟨by omega, by omega⟩
          · dsimp only
            exact ⟨by omega, by omega⟩

private theorem liftDPLLTree_valid_aux {n : Nat} {cnf G : CNF n} (ρ₀ : PartialAssign n)
    (liftClause : Clause n → Clause n)
    (hlift : ∀ c ∈ G, liftClause c ∈ cnf ∧
      ∀ l ∈ liftClause c, l ∈ c ∨ ρ₀ l.var = some (!l.sign)) :
    ∀ (t : DPLLTree n) (ρ : PartialAssign n),
      (∀ v, ρ₀ v ≠ none → ρ v = none ∨ ρ v = ρ₀ v) →
      t.isValid G ρ = true →
      (liftDPLLTree ρ₀ liftClause t).isValid cnf (combineAssign ρ₀ ρ) = true
  | .falsified c, ρ, hcompat, hv => by
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨hc_mem, hcov⟩ := hlift c hv.1
      simp only [liftDPLLTree, DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hc_mem, (Clause.falsifiedBy_iff _ _).mpr fun l hl => ?_⟩
      rcases hcov l hl with hlc | hρ0
      · have hρl := (Clause.falsifiedBy_iff ρ c).mp hv.2 l hlc
        dsimp only [combineAssign]
        cases h0 : ρ₀ l.var with
        | none => exact hρl
        | some b =>
            have hc := hcompat l.var (by simp [h0])
            rcases hc with hnone | heq
            · rw [hnone] at hρl; cases hρl
            · rw [hρl, h0] at heq; exact heq.symm
      · dsimp only [combineAssign]
        rw [hρ0]
  | .branch v l r, ρ, hcompat, hv => by
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨hnone, hlv⟩, hrv⟩ := hv
      dsimp only [liftDPLLTree]
      cases h0 : ρ₀ v with
      | some b =>
          have hcomb_eq : combineAssign ρ₀ (assignSet ρ v b) = combineAssign ρ₀ ρ := by
            funext w
            dsimp only [combineAssign]
            by_cases hw : w = v
            · subst hw; rw [h0]
            · rw [assignSet_ne ρ hw]
          have hcompat' : ∀ w, ρ₀ w ≠ none →
              assignSet ρ v b w = none ∨ assignSet ρ v b w = ρ₀ w := by
            intro w hw
            by_cases hwe : w = v
            · subst hwe; right; rw [assignSet_self, h0]
            · rw [assignSet_ne ρ hwe]; exact hcompat w hw
          cases b
          · rw [← hcomb_eq]
            exact liftDPLLTree_valid_aux ρ₀ liftClause hlift l (assignSet ρ v false) hcompat' hlv
          · rw [← hcomb_eq]
            exact liftDPLLTree_valid_aux ρ₀ liftClause hlift r (assignSet ρ v true) hcompat' hrv
      | none =>
          have hcomb_none : combineAssign ρ₀ ρ v = none := by
            dsimp only [combineAssign]; rw [h0, hnone]
          have hcomb_set : ∀ b : Bool,
              combineAssign ρ₀ (assignSet ρ v b) = assignSet (combineAssign ρ₀ ρ) v b := by
            intro b
            funext w
            dsimp only [combineAssign]
            by_cases hw : w = v
            · subst hw; rw [h0, assignSet_self, assignSet_self]
            · rw [assignSet_ne ρ hw, assignSet_ne _ hw]; rfl
          have hcompat' : ∀ b : Bool, ∀ w, ρ₀ w ≠ none →
              assignSet ρ v b w = none ∨ assignSet ρ v b w = ρ₀ w := by
            intro b w hw
            have hne : w ≠ v := fun he => hw (he ▸ h0)
            rw [assignSet_ne ρ hne]
            exact hcompat w hw
          simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none]
          refine ⟨⟨hcomb_none, ?_⟩, ?_⟩
          · rw [← hcomb_set false]
            exact liftDPLLTree_valid_aux ρ₀ liftClause hlift l (assignSet ρ v false)
              (hcompat' false) hlv
          · rw [← hcomb_set true]
            exact liftDPLLTree_valid_aux ρ₀ liftClause hlift r (assignSet ρ v true)
              (hcompat' true) hrv

/-- **Prefix-Lifting Theorem (`liftDPLLTree_valid`):**
lifting a `DPLLRefutation G` via `liftDPLLTree ρ₀ liftClause` yields a valid `DPLLTree` refuting
`cnf` under `ρ₀` without increasing `size` or `leaves`. -/
theorem liftDPLLTree_valid {n : Nat} {cnf G : CNF n} (ρ₀ : PartialAssign n)
    (liftClause : Clause n → Clause n)
    (hlift : ∀ c ∈ G, liftClause c ∈ cnf ∧
      ∀ l ∈ liftClause c, l ∈ c ∨ ρ₀ l.var = some (!l.sign))
    (d : DPLLRefutation G) :
    (liftDPLLTree ρ₀ liftClause d.tree).isValid cnf ρ₀ = true ∧
    (liftDPLLTree ρ₀ liftClause d.tree).size ≤ d.tree.size ∧
    (liftDPLLTree ρ₀ liftClause d.tree).leaves ≤ d.tree.leaves := by
  have hcomb0 : combineAssign ρ₀ (emptyAssign n) = ρ₀ := by
    funext w
    dsimp only [combineAssign, emptyAssign]
    cases ρ₀ w <;> rfl
  have hv := liftDPLLTree_valid_aux ρ₀ liftClause hlift d.tree (emptyAssign n)
    (fun _ _ => Or.inl rfl) d.valid
  rw [hcomb0] at hv
  exact ⟨hv, liftDPLLTree_size_leaves_le ρ₀ liftClause d.tree⟩

/-- Partial assignment setting the prefix variables `0, ..., B - 1` according to `σ : Fin B → Bool`
and leaving all variables `≥ B` unassigned. -/
def prefixAssign (n B : Nat) (σ : Fin B → Bool) : PartialAssign n :=
  fun v => if h : v.val < B then some (σ ⟨v.val, h⟩) else none

private def buildPrefixDPLLTreeFrom {n : Nat} (B : Nat) (hBn : B ≤ n)
    (leafTree : (Fin B → Bool) → DPLLTree n) :
    (i : Nat) → i ≤ B → (Fin i → Bool) → DPLLTree n
  | i, hi, τ =>
      if hlt : i < B then
        let v : Fin n := ⟨i, by omega⟩
        let ext (b : Bool) : Fin (i + 1) → Bool := fun j =>
          if hj : j.val < i then τ ⟨j.val, hj⟩ else b
        .branch v
          (buildPrefixDPLLTreeFrom B hBn leafTree (i + 1) (by omega) (ext false))
          (buildPrefixDPLLTreeFrom B hBn leafTree (i + 1) (by omega) (ext true))
      else
        leafTree (fun j => τ ⟨j.val, by omega⟩)
termination_by i _ _ => B - i

/-- **Complete Prefix-Tree Gluing Theorem (`buildPrefixDPLLTree_refutation`):**
given `B ≤ n` and a valid `DPLLTree` refuting `cnf` under `prefixAssign n B σ` of size `≤ S` and
leaves `≤ L` for EVERY `σ : Fin B → Bool`, glues them into a valid `DPLLRefutation cnf` of total
size `≤ 2 ^ B * (S + 1)` and leaf count `≤ 2 ^ B * L`. -/
theorem buildPrefixDPLLTree_refutation {n : Nat} (cnf : CNF n) (B : Nat) (hBn : B ≤ n)
    (leafTree : (Fin B → Bool) → DPLLTree n) (S L : Nat)
    (hvalid : ∀ σ : Fin B → Bool, (leafTree σ).isValid cnf (prefixAssign n B σ) = true)
    (hsize : ∀ σ : Fin B → Bool, (leafTree σ).size ≤ S)
    (hleaves : ∀ σ : Fin B → Bool, (leafTree σ).leaves ≤ L) :
    ∃ d : DPLLRefutation cnf, d.tree.size ≤ 2 ^ B * (S + 1) ∧ d.tree.leaves ≤ 2 ^ B * L := by
  have haux : ∀ (d i : Nat) (hi : i ≤ B) (hdi : B - i = d) (τ : Fin i → Bool),
      let t := buildPrefixDPLLTreeFrom B hBn leafTree i hi τ
      t.isValid cnf (prefixAssign n i τ) = true ∧
      t.size + 1 ≤ 2 ^ d * (S + 1) ∧
      t.leaves ≤ 2 ^ d * L := by
    intro d
    induction d with
    | zero =>
        intro i hi hdi τ
        have heq : i = B := by omega
        subst heq
        dsimp only
        rw [buildPrefixDPLLTreeFrom]
        simp only [lt_irrefl, ↓reduceDIte, Nat.pow_zero, Nat.one_mul]
        refine ⟨hvalid τ, Nat.add_le_add_right (hsize τ) 1, hleaves τ⟩
    | succ d ih =>
        intro i hi hdi τ
        have hlt : i < B := by omega
        dsimp only
        rw [buildPrefixDPLLTreeFrom]
        simp only [hlt, ↓reduceDIte]
        let v : Fin n := ⟨i, by omega⟩
        let ext (b : Bool) : Fin (i + 1) → Bool := fun j =>
          if hj : j.val < i then τ ⟨j.val, hj⟩ else b
        have hassign : ∀ b : Bool,
            assignSet (prefixAssign n i τ) v b = prefixAssign n (i + 1) (ext b) := by
          intro b
          funext w
          by_cases hw : w = v
          · subst hw
            simp only [assignSet_self, prefixAssign, v, lt_add_iff_pos_right, Nat.zero_lt_one,
              ↓reduceDIte, ext, lt_irrefl]
          · rw [assignSet_ne _ hw]
            have hwne : w.val ≠ i := fun h => hw (Fin.ext h)
            dsimp only [prefixAssign, ext]
            by_cases hwi : w.val < i
            · have hwi1 : w.val < i + 1 := by omega
              simp [hwi, hwi1]
            · have hwi1 : ¬ w.val < i + 1 := by omega
              simp [hwi, hwi1]
        obtain ⟨hvF, hsF, hlF⟩ := ih (i + 1) (by omega) (by omega) (ext false)
        obtain ⟨hvT, hsT, hlT⟩ := ih (i + 1) (by omega) (by omega) (ext true)
        refine ⟨?_, ?_, ?_⟩
        · simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none]
          refine ⟨⟨by simp [prefixAssign, v], ?_⟩, ?_⟩
          · rw [hassign false]; exact hvF
          · rw [hassign true]; exact hvT
        · simp only [DPLLTree.size, Nat.pow_succ]
          calc 1 + (buildPrefixDPLLTreeFrom B hBn leafTree (i + 1) (by omega) (ext false)).size +
                (buildPrefixDPLLTreeFrom B hBn leafTree (i + 1) (by omega) (ext true)).size + 1
              = ((buildPrefixDPLLTreeFrom B hBn leafTree (i + 1) (by omega) (ext false)).size + 1) +
                ((buildPrefixDPLLTreeFrom B hBn leafTree (i + 1) (by omega) (ext true)).size + 1) := by
                  omega
            _ ≤ 2 ^ d * (S + 1) + 2 ^ d * (S + 1) := Nat.add_le_add hsF hsT
            _ = 2 ^ d * 2 * (S + 1) := by ring
        · simp only [DPLLTree.leaves, Nat.pow_succ]
          calc (buildPrefixDPLLTreeFrom B hBn leafTree (i + 1) (by omega) (ext false)).leaves +
                (buildPrefixDPLLTreeFrom B hBn leafTree (i + 1) (by omega) (ext true)).leaves
              ≤ 2 ^ d * L + 2 ^ d * L := Nat.add_le_add hlF hlT
            _ = 2 ^ d * 2 * L := by ring
  obtain ⟨hv, hs, hl⟩ := haux B 0 (Nat.zero_le B) (Nat.sub_zero B) (fun i => Fin.elim0 i)
  have hempty : prefixAssign n 0 (fun i => Fin.elim0 i) = emptyAssign n := by
    funext w
    simp [prefixAssign, emptyAssign]
  rw [hempty] at hv
  exact ⟨⟨buildPrefixDPLLTreeFrom B hBn leafTree 0 (Nat.zero_le B) (fun i => Fin.elim0 i), hv⟩,
    Nat.le_of_succ_le hs, hl⟩

/-! ## Section 4: BKPS High-Density Polynomial `DPLL` / `TreeRes` / `DAGRes` Upper Bound -/

/-- Exact indicator that a `k`-clause `c : KClause n k` (`k ≥ 3`, `k - 2 ≤ n`) has its first
`k - 2` slots fixed to the distinct falsified literals `⟨0, !σ 0⟩, ..., ⟨k - 3, !σ (k - 3)⟩`. -/
def isHighDensityProjectedClause {n k : Nat} (hk : 3 ≤ k) (hkn : k - 2 ≤ n)
    (σ : Fin (k - 2) → Bool) (c : KClause n k) : Bool :=
  (List.finRange (k - 2)).all fun i =>
    decide (c ⟨i.val, by omega⟩ = ⟨⟨i.val, by omega⟩, !(σ i)⟩)

/-- The `σ`-projected `2`-CNF extracted from `F : KCNF n k m` by restricting to clauses whose
first `k - 2` slots match `isHighDensityProjectedClause` and taking their last `2` literals. -/
def highDensityProj2CNF {n k m : Nat} (hk : 3 ≤ k) (hkn : k - 2 ≤ n)
    (F : KCNF n k m) (σ : Fin (k - 2) → Bool) : List (TwoClause n) :=
  ((List.finRange m).filter (fun j => isHighDensityProjectedClause hk hkn σ (F j))).map fun j =>
    (F j ⟨k - 2, by omega⟩, F j ⟨k - 1, by omega⟩)

/-- Bad event at high density: some `σ : Fin (k - 2) → Bool` leaves `highDensityProj2CNF F σ`
satisfiable. -/
noncomputable def badHighDensityKCNFs (n k m : Nat) (hk : 3 ≤ k) (hkn : k - 2 ≤ n) :
    Finset (KCNF n k m) := by
  classical
  exact (Finset.univ : Finset (KCNF n k m)).filter fun F =>
    ∃ σ : Fin (k - 2) → Bool, ∃ α : Assignment n,
      (twoCNFToCNF (highDensityProj2CNF hk hkn F σ)).eval α = true

private theorem card_kClause_highDensity_falsifying {n k : Nat} (hk : 3 ≤ k) (hkn : k - 2 ≤ n)
    (σ : Fin (k - 2) → Bool) (α : Assignment n) :
    ((Finset.univ : Finset (KClause n k)).filter fun c =>
      isHighDensityProjectedClause hk hkn σ c = true ∧
      (c ⟨k - 2, by omega⟩).eval α = false ∧
      (c ⟨k - 1, by omega⟩).eval α = false).card = n ^ 2 := by
  classical
  let f : Fin n × Fin n → KClause n k := fun ⟨u, v⟩ idx =>
    if h : idx.val < k - 2 then ⟨⟨idx.val, by omega⟩, !(σ ⟨idx.val, h⟩)⟩
    else if idx.val = k - 2 then ⟨u, !(α u)⟩
    else ⟨v, !(α v)⟩
  let S : Finset (KClause n k) := (Finset.univ : Finset (KClause n k)).filter fun c =>
    isHighDensityProjectedClause hk hkn σ c = true ∧
    (c ⟨k - 2, by omega⟩).eval α = false ∧
    (c ⟨k - 1, by omega⟩).eval α = false
  have hbij : Finset.image f Finset.univ = S := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, S, Finset.mem_filter, Prod.exists]
    constructor
    · rintro ⟨u, v, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [isHighDensityProjectedClause, List.all_eq_true, List.mem_finRange,
          decide_eq_true_eq, true_implies]
        intro i
        dsimp only [f]
        simp [i.isLt]
      · dsimp only [f, Lit.eval]
        have h1 : ¬ (k - 2 < k - 2) := lt_irrefl _
        simp only [h1, ↓reduceDIte, ↓reduceIte]
        cases α u <;> rfl
      · dsimp only [f, Lit.eval]
        have h1 : ¬ (k - 1 < k - 2) := by omega
        have h2 : ¬ (k - 1 = k - 2) := by omega
        simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
        cases α v <;> rfl
    · rintro ⟨hproj, h1, h2⟩
      refine ⟨(c ⟨k - 2, by omega⟩).var, (c ⟨k - 1, by omega⟩).var, ?_⟩
      funext idx
      dsimp only [f]
      split_ifs with hlt heq
      · simp only [isHighDensityProjectedClause, List.all_eq_true, List.mem_finRange,
          decide_eq_true_eq, true_implies] at hproj
        exact (hproj ⟨idx.val, hlt⟩).symm
      · have hidx : idx = ⟨k - 2, by omega⟩ := Fin.ext heq
        rw [hidx]
        cases hc : c ⟨k - 2, by omega⟩ with
        | mk u s =>
            rw [hc] at h1
            dsimp only [Lit.eval] at h1
            have hs : s = !(α u) := by
              cases ha : α u <;> cases s <;> simp [ha] at h1 ⊢
            simp [hs]
      · have hidx : idx = ⟨k - 1, by omega⟩ := Fin.ext (show idx.val = k - 1 by omega)
        rw [hidx]
        cases hc : c ⟨k - 1, by omega⟩ with
        | mk v s =>
            rw [hc] at h2
            dsimp only [Lit.eval] at h2
            have hs : s = !(α v) := by
              cases ha : α v <;> cases s <;> simp [ha] at h2 ⊢
            simp [hs]
  have hinj : Function.Injective f := by
    intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
    have h1 := congrFun heq ⟨k - 2, by omega⟩
    have h2 := congrFun heq ⟨k - 1, by omega⟩
    dsimp only [f] at h1 h2
    have hlt1 : ¬ (k - 2 < k - 2) := lt_irrefl _
    have hlt2 : ¬ (k - 1 < k - 2) := by omega
    have hne2 : ¬ (k - 1 = k - 2) := by omega
    simp only [hlt1, ↓reduceDIte, ↓reduceIte, Lit.mk.injEq] at h1
    simp only [hlt2, hne2, ↓reduceDIte, ↓reduceIte, Lit.mk.injEq] at h2
    exact Prod.ext h1.1 h2.1
  change S.card = n ^ 2
  rw [← hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Nat.pow_two]

private theorem card_kCNF_highDensity_sat {n k m : Nat} (hk : 3 ≤ k) (hkn : k - 2 ≤ n)
    (σ : Fin (k - 2) → Bool) (α : Assignment n) :
    ((Finset.univ : Finset (KCNF n k m)).filter fun F =>
      (twoCNFToCNF (highDensityProj2CNF hk hkn F σ)).eval α = true).card =
      ((2 * n) ^ k - n ^ 2) ^ m := by
  classical
  let badClause : KClause n k → Prop := fun c =>
    isHighDensityProjectedClause hk hkn σ c = true ∧
    (c ⟨k - 2, by omega⟩).eval α = false ∧
    (c ⟨k - 1, by omega⟩).eval α = false
  let B : Finset (KClause n k) := Finset.univ.filter badClause
  let G : Finset (KClause n k) := Finset.univ.filter (fun c => ¬ badClause c)
  have hG_card : G.card = (2 * n) ^ k - n ^ 2 := by
    have hdisj : Disjoint B G := by
      rw [Finset.disjoint_left]
      intro c hcB hcG
      exact (Finset.mem_filter.mp hcG).2 (Finset.mem_filter.mp hcB).2
    have hunion : B ∪ G = Finset.univ := by
      ext c
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, B, G, Finset.mem_filter, true_and]
      exact em (badClause c)
    have hcompl : B.card + G.card = Fintype.card (KClause n k) := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hB_card : B.card = n ^ 2 := card_kClause_highDensity_falsifying hk hkn σ α
    rw [hB_card, card_kClause n k] at hcompl
    omega
  have hset_eq : (Finset.univ.filter fun F : KCNF n k m =>
      (twoCNFToCNF (highDensityProj2CNF hk hkn F σ)).eval α = true) =
      Fintype.piFinset (fun _ : Fin m => G) := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, G, badClause]
    rw [CNF.eval_eq_true_iff]
    constructor
    · intro h j hbad
      have hc_in : [F j ⟨k - 2, by omega⟩, F j ⟨k - 1, by omega⟩] ∈
          twoCNFToCNF (highDensityProj2CNF hk hkn F σ) := by
        dsimp only [twoCNFToCNF, highDensityProj2CNF]
        refine List.mem_map.mpr ⟨(F j ⟨k - 2, by omega⟩, F j ⟨k - 1, by omega⟩), ?_, rfl⟩
        exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, hbad.1⟩, rfl⟩
      have hev := h _ hc_in
      simp only [Clause.eval, List.any_cons, List.any_nil, hbad.2.1, hbad.2.2, Bool.or_false] at hev
      cases hev
    · intro hall c hc
      dsimp only [twoCNFToCNF, highDensityProj2CNF] at hc
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have hproj := (List.mem_filter.mp hj).2
      have hnj := hall j
      dsimp only [twoClauseToClause, Clause.eval]
      cases h1 : (F j ⟨k - 2, by omega⟩).eval α <;> cases h2 : (F j ⟨k - 1, by omega⟩).eval α
      · exact False.elim (hnj ⟨hproj, h1, h2⟩)
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
  rw [hset_eq, Fintype.card_piFinset_const, hG_card]

private theorem two_pow_three_lt_exp_four : (8 : ℝ) < Real.exp 4 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero
    linarith
  have h4 : (2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ h1 (by norm_num) (by decide)
  have hexp4 : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  rw [hexp4] at h4
  norm_num at h4
  linarith

/-- **High-Density Bad-Event Exponential Concentration (`badHighDensityKCNFs_card_le`):**
for `3 ≤ k`, `k - 2 ≤ n`, `1 ≤ L`, and `4 * 2 ^ k * n ^ (k - 1) * L ≤ m`:
`2 ^ (L * n) * (badHighDensityKCNFs n k m hk hkn).card ≤ Fintype.card (KCNF n k m)`. -/
theorem badHighDensityKCNFs_card_le {n k m L : Nat} (hk : 3 ≤ k) (hkn : k - 2 ≤ n)
    (hL : 1 ≤ L) (hm : 4 * 2 ^ k * n ^ (k - 1) * L ≤ m) :
    2 ^ (L * n) * (badHighDensityKCNFs n k m hk hkn).card ≤ Fintype.card (KCNF n k m) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hcov : badHighDensityKCNFs n k m hk hkn ⊆
      (Finset.univ : Finset (Fin (k - 2) → Bool)).biUnion fun σ =>
        (Finset.univ : Finset (Assignment n)).biUnion fun α =>
          (Finset.univ : Finset (KCNF n k m)).filter fun F =>
            (twoCNFToCNF (highDensityProj2CNF hk hkn F σ)).eval α = true := by
    intro F hF
    simp only [badHighDensityKCNFs, Finset.mem_filter, Finset.mem_univ, true_and] at hF
    obtain ⟨σ, α, hsat⟩ := hF
    exact Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨α, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsat⟩⟩⟩
  have hcard_le : (badHighDensityKCNFs n k m hk hkn).card ≤
      2 ^ (k - 2) * 2 ^ n * ((2 * n) ^ k - n ^ 2) ^ m := by
    calc (badHighDensityKCNFs n k m hk hkn).card
        ≤ ∑ σ : Fin (k - 2) → Bool,
            ∑ α : Assignment n,
              ((Finset.univ : Finset (KCNF n k m)).filter fun F =>
                (twoCNFToCNF (highDensityProj2CNF hk hkn F σ)).eval α = true).card := by
          refine le_trans (Finset.card_le_card hcov) (le_trans Finset.card_biUnion_le ?_)
          exact Finset.sum_le_sum fun σ _ => Finset.card_biUnion_le
      _ = ∑ _σ : Fin (k - 2) → Bool, ∑ _α : Assignment n, ((2 * n) ^ k - n ^ 2) ^ m := by
          refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun α _ =>
            card_kCNF_highDensity_sat hk hkn σ α
      _ = 2 ^ (k - 2) * 2 ^ n * ((2 * n) ^ k - n ^ 2) ^ m := by
          simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin]
          ring
  set M : Nat := (2 * n) ^ k
  set K : Nat := n ^ 2
  have hK_le_M : K ≤ M := by
    dsimp only [K, M]
    rw [Nat.mul_pow]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have h2 : n ^ 2 ≤ n ^ k := Nat.pow_le_pow_right hn1 (by omega)
    calc n ^ 2 = 1 * n ^ 2 := (Nat.one_mul _).symm
      _ ≤ 2 ^ k * n ^ k := Nat.mul_le_mul h1 h2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : 0 < M := Nat.pow_pos (by omega : 0 < 2 * n)
    exact_mod_cast this
  have hmain_nat : 2 ^ (L * n) * (2 ^ (k - 2) * 2 ^ n * (M - K) ^ m) ≤ M ^ m := by
    have hR : ((2 ^ (L * n) * (2 ^ (k - 2) * 2 ^ n * (M - K) ^ m) : Nat) : ℝ) ≤
        ((M ^ m : Nat) : ℝ) := by
      have hbase : ((M - K : Nat) : ℝ) / (M : ℝ) ≤ Real.exp (- ((K : ℝ) / (M : ℝ))) := by
        have h1 : ((M - K : Nat) : ℝ) / (M : ℝ) = 1 - (K : ℝ) / (M : ℝ) := by
          rw [Nat.cast_sub hK_le_M]
          field_simp [hM_pos.ne']
        rw [h1]
        have he := Real.add_one_le_exp (- ((K : ℝ) / (M : ℝ)))
        linarith
      have hnn : (0 : ℝ) ≤ ((M - K : Nat) : ℝ) / (M : ℝ) := by positivity
      have hpow_le : (((M - K : Nat) : ℝ) / (M : ℝ)) ^ m ≤
          Real.exp (- ((m : ℝ) * (K : ℝ) / (M : ℝ))) := by
        calc (((M - K : Nat) : ℝ) / (M : ℝ)) ^ m
            ≤ (Real.exp (- ((K : ℝ) / (M : ℝ)))) ^ m := pow_le_pow_left₀ hnn hbase m
          _ = Real.exp ((m : ℝ) * (- ((K : ℝ) / (M : ℝ)))) := (Real.exp_nat_mul _ m).symm
          _ = Real.exp (- ((m : ℝ) * (K : ℝ) / (M : ℝ))) := by congr 1; ring
      have h4Ln : (4 * (L * n) : ℝ) ≤ (m : ℝ) * (K : ℝ) / (M : ℝ) := by
        rw [le_div_iff₀ hM_pos]
        have hnat : 4 * (L * n) * M ≤ m * K := by
          have hM_eq : M = 2 ^ k * n ^ (k - 1) * n := by
            dsimp only [M]
            rw [Nat.mul_pow]
            have hnk : n ^ k = n ^ (k - 1) * n := by
              have hk1 : k = (k - 1) + 1 := by omega
              nth_rw 1 [hk1]
              rw [Nat.pow_succ]
            rw [hnk]; ring
          calc 4 * (L * n) * M = (4 * 2 ^ k * n ^ (k - 1) * L) * n ^ 2 := by rw [hM_eq]; ring
            _ ≤ m * K := Nat.mul_le_mul_right (n ^ 2) hm
        have hnatR : ((4 * (L * n) * M : Nat) : ℝ) ≤ ((m * K : Nat) : ℝ) := by exact_mod_cast hnat
        push_cast at hnatR ⊢
        linarith
      have hexp_le : Real.exp (- ((m : ℝ) * (K : ℝ) / (M : ℝ))) ≤
          Real.exp (- (4 * (L * n) : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      have h2_le_exp : ((2 ^ (L * n) * (2 ^ (k - 2) * 2 ^ n) : Nat) : ℝ) ≤
          Real.exp (4 * (L * n) : ℝ) := by
        have hexp_sum : L * n + (k - 2) + n ≤ 3 * (L * n) := by
          have : n ≤ L * n := Nat.le_mul_of_pos_left n hL
          omega
        have hnat : 2 ^ (L * n) * (2 ^ (k - 2) * 2 ^ n) ≤ 8 ^ (L * n) := by
          calc 2 ^ (L * n) * (2 ^ (k - 2) * 2 ^ n)
              = 2 ^ (L * n + (k - 2) + n) := by rw [Nat.pow_add, Nat.pow_add]; ring
            _ ≤ 2 ^ (3 * (L * n)) := Nat.pow_le_pow_right (by omega) hexp_sum
            _ = (2 ^ 3) ^ (L * n) := Nat.pow_mul 2 3 (L * n)
            _ = 8 ^ (L * n) := by norm_num
        have h8 : ((2 ^ (L * n) * (2 ^ (k - 2) * 2 ^ n) : Nat) : ℝ) ≤ (8 : ℝ) ^ (L * n) := by
          exact_mod_cast hnat
        calc ((2 ^ (L * n) * (2 ^ (k - 2) * 2 ^ n) : Nat) : ℝ)
            ≤ (8 : ℝ) ^ (L * n) := h8
          _ ≤ (Real.exp 4) ^ (L * n) :=
              pow_le_pow_left₀ (by norm_num) two_pow_three_lt_exp_four.le (L * n)
          _ = Real.exp (((L * n : Nat) : ℝ) * 4) := (Real.exp_nat_mul 4 (L * n)).symm
          _ = Real.exp (4 * (L * n) : ℝ) := by push_cast; congr 1; ring
      have hdiv_le : ((2 ^ (L * n) * (2 ^ (k - 2) * 2 ^ n) : Nat) : ℝ) *
          (((M - K : Nat) : ℝ) / (M : ℝ)) ^ m ≤ 1 := by
        calc ((2 ^ (L * n) * (2 ^ (k - 2) * 2 ^ n) : Nat) : ℝ) *
              (((M - K : Nat) : ℝ) / (M : ℝ)) ^ m
            ≤ Real.exp (4 * (L * n) : ℝ) * Real.exp (- (4 * (L * n) : ℝ)) :=
              mul_le_mul h2_le_exp (le_trans hpow_le hexp_le) (by positivity) (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hMpow_pos : (0 : ℝ) < (M : ℝ) ^ m := pow_pos hM_pos m
      rw [div_pow] at hdiv_le
      have hmul := (mul_le_mul_iff_left₀ hMpow_pos).mpr hdiv_le
      have hsimp : ((2 ^ (L * n) * (2 ^ (k - 2) * 2 ^ n) : Nat) : ℝ) *
          (((M - K : Nat) : ℝ) ^ m / (M : ℝ) ^ m) * (M : ℝ) ^ m =
          ((2 ^ (L * n) * (2 ^ (k - 2) * 2 ^ n) : Nat) : ℝ) * ((M - K : Nat) : ℝ) ^ m := by
        field_simp [hMpow_pos.ne']
      rw [hsimp, one_mul] at hmul
      push_cast at hmul ⊢
      linarith
    exact_mod_cast hR
  rw [card_kCNF]
  exact le_trans (Nat.mul_le_mul_left _ hcard_le) hmain_nat

/-- **BKPS High-Density Linear-Size `DPLL` / `TreeRes` / `DAGRes` Upper Bound
(`bkps_high_density_dpll_poly_ub_param`):**
whenever `3 ≤ k`, `k - 2 ≤ n`, `1 ≤ L`, and `4 * 2 ^ k * n ^ (k - 1) * L ≤ m`:
1. The bad event `badHighDensityKCNFs n k m hk hkn` has fraction at most `2 ^ (- (L * n))`;
2. Every `F ∉ badHighDensityKCNFs n k m hk hkn` is unsatisfiable and admits:
   - a `DPLLRefutation F.toCNF` of size `≤ 2 ^ (k - 2) * (8 * n + 4)` and leaves
     `≤ 2 ^ (k - 2) * (4 * n + 2)`,
   - a `TreeResProof F.toCNF` with `≤ 2 ^ (k - 2) * (4 * n + 2)` leaves and size
     `≤ 2 ^ (k - 1) * (4 * n + 2)`,
   - a `DAGResProof F.toCNF` of size `≤ 2 ^ (k - 1) * (4 * n + 2)`. -/
theorem bkps_high_density_dpll_poly_ub_param {n k m L : Nat} (hk : 3 ≤ k) (hkn : k - 2 ≤ n)
    (hL : 1 ≤ L) (hm : 4 * 2 ^ k * n ^ (k - 1) * L ≤ m) :
    2 ^ (L * n) * (badHighDensityKCNFs n k m hk hkn).card ≤ Fintype.card (KCNF n k m) ∧
    ∀ F : KCNF n k m, F ∉ badHighDensityKCNFs n k m hk hkn →
      F.toCNF.Unsatisfiable ∧
      (∃ d : DPLLRefutation F.toCNF,
        d.tree.size ≤ 2 ^ (k - 2) * (8 * n + 4) ∧
        d.tree.leaves ≤ 2 ^ (k - 2) * (4 * n + 2)) ∧
      (∃ t : TreeResProof F.toCNF,
        t.tree.leaves ≤ 2 ^ (k - 2) * (4 * n + 2) ∧
        t.tree.size ≤ 2 ^ (k - 1) * (4 * n + 2)) ∧
      (∃ π : DAGResProof F.toCNF, π.size ≤ 2 ^ (k - 1) * (4 * n + 2)) := by
  classical
  refine ⟨badHighDensityKCNFs_card_le hk hkn hL hm, fun F hgood => ?_⟩
  have hall_unsat : ∀ σ : Fin (k - 2) → Bool,
      (twoCNFToCNF (highDensityProj2CNF hk hkn F σ)).Unsatisfiable := by
    intro σ α
    by_contra htf
    apply hgood
    simp only [badHighDensityKCNFs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨σ, α, Bool.eq_true_of_not_eq_false htf⟩
  have hsub : ∀ σ : Fin (k - 2) → Bool,
      ∃ t : DPLLTree n,
        t.isValid F.toCNF (prefixAssign n (k - 2) σ) = true ∧
        t.size ≤ 8 * n + 3 ∧ t.leaves ≤ 4 * n + 2 := by
    intro σ
    obtain ⟨d2, hs2, hl2⟩ := twoCNF_unsat_dpll_linear_ub (highDensityProj2CNF hk hkn F σ)
      (hall_unsat σ)
    let liftC : Clause n → Clause n := fun c =>
      if h : ∃ j : Fin m, isHighDensityProjectedClause hk hkn σ (F j) = true ∧
          [F j ⟨k - 2, by omega⟩, F j ⟨k - 1, by omega⟩] = c then
        (F (Classical.choose h)).toClause
      else c
    have hlift_spec : ∀ c ∈ twoCNFToCNF (highDensityProj2CNF hk hkn F σ),
        liftC c ∈ F.toCNF ∧
        ∀ l ∈ liftC c, l ∈ c ∨ prefixAssign n (k - 2) σ l.var = some (!l.sign) := by
      intro c hc
      dsimp only [twoCNFToCNF, highDensityProj2CNF] at hc
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have hproj := (List.mem_filter.mp hj).2
      have hex : ∃ j' : Fin m, isHighDensityProjectedClause hk hkn σ (F j') = true ∧
          [F j' ⟨k - 2, by omega⟩, F j' ⟨k - 1, by omega⟩] =
            twoClauseToClause (F j ⟨k - 2, by omega⟩, F j ⟨k - 1, by omega⟩) :=
        ⟨j, hproj, rfl⟩
      dsimp only [liftC]
      split_ifs with hex'
      · generalize hjdef : Classical.choose hex' = j₀
        have hchoose : isHighDensityProjectedClause hk hkn σ (F j₀) = true ∧
            [F j₀ ⟨k - 2, by omega⟩, F j₀ ⟨k - 1, by omega⟩] =
              twoClauseToClause (F j ⟨k - 2, by omega⟩, F j ⟨k - 1, by omega⟩) :=
          hjdef ▸ Classical.choose_spec hex'
        refine ⟨List.mem_map.mpr ⟨j₀, List.mem_finRange j₀, rfl⟩, fun l hl => ?_⟩
        obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hl
        have hidx_lt : idx.val < k := idx.isLt
        by_cases hlt : idx.val < k - 2
        · right
          have hproj₀ := hchoose.1
          simp only [isHighDensityProjectedClause, List.all_eq_true, List.mem_finRange,
            decide_eq_true_eq, true_implies] at hproj₀
          have heq_lit := hproj₀ ⟨idx.val, hlt⟩
          have hfin : (⟨idx.val, by omega⟩ : Fin k) = idx := Fin.ext rfl
          rw [hfin] at heq_lit
          rw [heq_lit]
          simp [prefixAssign, hlt]
        · left
          rw [← hchoose.2]
          by_cases h1 : idx.val = k - 2
          · have hfin : idx = ⟨k - 2, by omega⟩ := Fin.ext h1
            rw [hfin]
            exact List.mem_cons_self
          · have hfin : idx = ⟨k - 1, by omega⟩ := Fin.ext (show idx.val = k - 1 by omega)
            rw [hfin]
            exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact False.elim (hex' hex)
    obtain ⟨hv, hs, hl⟩ := liftDPLLTree_valid (prefixAssign n (k - 2) σ) liftC hlift_spec d2
    exact ⟨liftDPLLTree (prefixAssign n (k - 2) σ) liftC d2.tree, hv, le_trans hs hs2,
      le_trans hl hl2⟩
  let leafTree : (Fin (k - 2) → Bool) → DPLLTree n := fun σ => Classical.choose (hsub σ)
  obtain ⟨d, hd_sz, hd_lv⟩ := buildPrefixDPLLTree_refutation F.toCNF (k - 2) hkn leafTree
    (8 * n + 3) (4 * n + 2)
    (fun σ => (Classical.choose_spec (hsub σ)).1)
    (fun σ => (Classical.choose_spec (hsub σ)).2.1)
    (fun σ => (Classical.choose_spec (hsub σ)).2.2)
  have hunsat : F.toCNF.Unsatisfiable := dpll_sound d.valid
  let t : TreeResProof F.toCNF := d.toTreeRes
  have ht_lv : t.tree.leaves ≤ 2 ^ (k - 2) * (4 * n + 2) :=
    le_trans (dpllToTreeRes_leaves_le d.tree (emptyAssign n)) hd_lv
  have ht_sz_2lv : ∀ tr : TreeResTree n, tr.size + 1 ≤ 2 * tr.leaves := by
    intro tr
    induction tr with
    | leaf _ => simp [TreeResTree.size, TreeResTree.leaves]
    | resolve _ _ l r ihL ihR =>
        simp only [TreeResTree.size, TreeResTree.leaves]
        omega
  have hpow_eq : 2 * (2 ^ (k - 2) * (4 * n + 2)) = 2 ^ (k - 1) * (4 * n + 2) := by
    have hk1 : k - 1 = (k - 2) + 1 := by omega
    rw [hk1, Nat.pow_succ]
    ring
  have ht_sz : t.tree.size ≤ 2 ^ (k - 1) * (4 * n + 2) := by
    have hle := ht_sz_2lv t.tree
    calc t.tree.size ≤ 2 * t.tree.leaves := by omega
      _ ≤ 2 * (2 ^ (k - 2) * (4 * n + 2)) := Nat.mul_le_mul_left 2 ht_lv
      _ = 2 ^ (k - 1) * (4 * n + 2) := hpow_eq
  obtain ⟨π, hπ_sz, _⟩ := treeRes_embeds_in_dagRes t
  exact ⟨hunsat, ⟨d, hd_sz, hd_lv⟩, ⟨t, ht_lv, ht_sz⟩, ⟨π, le_trans hπ_sz ht_sz⟩⟩

/-- **BKPS High-Density `m = Ω(n ^ (k - 1) log n)` Polynomial `DPLL` / `TreeRes` / `DAGRes` Upper
Bound (`bkps_high_density_dpll_poly_ub`):**
when `4 * 2 ^ k * n ^ (k - 1) * (Nat.log2 n + 1) ≤ m`, outside a super-exponentially small bad
fraction `≤ 2 ^ (- n * (Nat.log2 n + 1))`, every random `k`-CNF has a linear-size
`O(2 ^ k * n)` `DPLL`, `TreeRes`, and `DAGRes` refutation. -/
theorem bkps_high_density_dpll_poly_ub {n k m : Nat} (hk : 3 ≤ k) (hkn : k - 2 ≤ n)
    (hm : 4 * 2 ^ k * n ^ (k - 1) * (Nat.log2 n + 1) ≤ m) :
    2 ^ ((Nat.log2 n + 1) * n) * (badHighDensityKCNFs n k m hk hkn).card ≤
      Fintype.card (KCNF n k m) ∧
    ∀ F : KCNF n k m, F ∉ badHighDensityKCNFs n k m hk hkn →
      F.toCNF.Unsatisfiable ∧
      (∃ d : DPLLRefutation F.toCNF, d.tree.size ≤ 2 ^ (k - 2) * (8 * n + 4)) ∧
      (∃ t : TreeResProof F.toCNF, t.tree.size ≤ 2 ^ (k - 1) * (4 * n + 2)) ∧
      (∃ π : DAGResProof F.toCNF, π.size ≤ 2 ^ (k - 1) * (4 * n + 2)) := by
  obtain ⟨hbad, hgood⟩ := bkps_high_density_dpll_poly_ub_param hk hkn (Nat.succ_pos _) hm
  refine ⟨hbad, fun F hF => ?_⟩
  obtain ⟨hunsat, ⟨d, hds, _⟩, ⟨t, _, hts⟩, ⟨π, hπs⟩⟩ := hgood F hF
  exact ⟨hunsat, ⟨d, hds⟩, ⟨t, hts⟩, ⟨π, hπs⟩⟩

/-- **High-Density Random `3`-CNF Linear-Size `DPLL` / `TreeRes` / `DAGRes` Upper Bound
(`bkps_high_density_3cnf_dpll_poly_ub`):**
specializes `bkps_high_density_dpll_poly_ub` to `k = 3` and `32 * n ^ 2 * (Nat.log2 n + 1) ≤ m`,
producing `DPLL` refutations of size `≤ 16 * n + 8` and `TreeRes` / `DAGRes` refutations of size
`≤ 16 * n + 8` with failure probability `≤ 2 ^ (- n * (Nat.log2 n + 1))`. -/
theorem bkps_high_density_3cnf_dpll_poly_ub {n m : Nat} (hn : 1 ≤ n)
    (hm : 32 * n ^ 2 * (Nat.log2 n + 1) ≤ m) :
    2 ^ ((Nat.log2 n + 1) * n) * (badHighDensityKCNFs n 3 m (by omega) (by omega)).card ≤
      Fintype.card (KCNF n 3 m) ∧
    ∀ F : KCNF n 3 m, F ∉ badHighDensityKCNFs n 3 m (by omega) (by omega) →
      F.toCNF.Unsatisfiable ∧
      (∃ d : DPLLRefutation F.toCNF, d.tree.size ≤ 16 * n + 8) ∧
      (∃ t : TreeResProof F.toCNF, t.tree.size ≤ 16 * n + 8) ∧
      (∃ π : DAGResProof F.toCNF, π.size ≤ 16 * n + 8) := by
  have hm' : 4 * 2 ^ 3 * n ^ (3 - 1) * (Nat.log2 n + 1) ≤ m := by simpa using hm
  obtain ⟨hbad, hgood⟩ := bkps_high_density_dpll_poly_ub (n := n) (k := 3) (m := m) (by omega)
    (by omega) hm'
  refine ⟨hbad, fun F hF => ?_⟩
  obtain ⟨hunsat, ⟨d, hds⟩, ⟨t, hts⟩, ⟨π, hπs⟩⟩ := hgood F hF
  exact ⟨hunsat, ⟨d, by omega⟩, ⟨t, by omega⟩, ⟨π, by omega⟩⟩

end PNP.BKPSSuperlinearResolutionLB
