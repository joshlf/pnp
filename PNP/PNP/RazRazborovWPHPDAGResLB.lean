/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RazborovPseudoWidthWPHPCore
import PNP.QuasiPolyAC0FregeAndResPolylogWPHP

/-!
# `DAGRes` Lower Bounds for Weak Pigeonhole Principles and Resulting Separations

This module assembles size lower bounds for general (DAG) resolution on the weak pigeonhole
formulas and derives three separations. Each statement records exactly which pigeon range it covers
and whether it depends on a hypothesis.

## Unconditional results

1. **Sub-exponential lower bound for `n < m ≤ 2 * n` (`wphp_dagRes_subexp_lb_le2n`).** Combining the
   polynomial simulation of `DAGRes` by `Res(1)` (`dagRes_to_res1_poly`), monotonicity of `wphp` in the
   number of pigeons, and Krajíček's `Res(k)` lower bound for `WPHP(2n, n)`, every `DAGRes` refutation
   of `wphpCNF m n` with `m ≤ 2 * n` has size `> 2 ^ ⌊√n⌋ / (55 * (n + 1) ^ 4)` for large `n`
   (`2 ^ Ω(√n)`), and beats every quasi-polynomial `C * 2 ^ (A * (⌈log₂ n⌉ + 2) ^ deg)`.
2. **`DAGRes` versus `AC⁰`-Frege / `Res(polylog n)` on `WPHP(2n, n)`
   (`dagRes_vs_ac0Frege_resPolylog_wphp2n`).** Quasi-polynomial `AC⁰`-Frege and `Res(polylog n)`
   refutations exist (Paris–Wilkie–Woods, Maciel–Pitassi–Woods), while every `DAGRes` refutation is
   larger than both bounds for large `n`.
3. **`TreeRes` versus `DAGRes` for many pigeons (`treeRes_vs_dagRes_large_m_separation`).** For
   `n ≥ 2 ^ 16` and `m ≥ bpPigeons n` (at most `2 ^ (6 * (⌊√(n log₂ n)⌋ + 1))` pigeons), the
   Buss–Pitassi refutation has size `≤ 2 ^ (24 * (⌊√(n log₂ n)⌋ + 1)) < 2 ^ n`, while every tree-like
   refutation has size `≥ 2 ^ n`.

## Conditional result (arbitrary `m`)

4. **`m`-independent lower bound from Razborov's core bound
   (`raz_razborov_wphp_dagRes_exp_lb`).** `RazborovCoreBound c` states Razborov's (2003) theorem for
   the functional formula relativized to a pigeon list `U`: size `≥ 2 ^ (n / (c * (log₂ |U| + 1) ^ 2))`.
   This module does **not** prove that hypothesis. Assuming it, pigeon pruning
   (`fwphp_dagRes_prune`) yields, for **every** `m`, `n < c * (log₂ S + 1) ^ 3` for every refutation
   of size `S`, i.e. `S ≥ 2 ^ r` whenever `c * r ^ 3 ≤ n` (a `2 ^ Ω(n ^ (1 / 3))` bound independent of
   `m`), for both `fwphpCNF m n` and `wphpCNF m n`. The same hypothesis gives the `DAGRes` versus
   `Res(log n)` separation on `WPHP(n², n)` (`dagRes_vs_resLog_wphpSq_of_core`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RazRazborovWPHPDAGResLB

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP
open PNP.BoundedDepthFregeAndInterpolation
open PNP.BussPudlakLiarGame
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AC0FregePHPLowerBound
open PNP.ResKCoreAndHierarchy
open PNP.WeakPigeonholeComposition
open PNP.QuasiPolyAC0FregeAndResPolylogWPHP
open PNP.WeakPigeonholeResArbitraryM
open PNP.RazborovPseudoWidthWPHP

/-! ## Section 1: Unconditional Sub-Exponential Lower Bound for `n < m ≤ 2 * n` -/

/-- Translate a `DAGRes` refutation of `wphpCNF m n` (`m ≤ 2 * n`) into a `Res(1)` refutation of
`WPHP(2n, n)` with polynomially related symbol size. -/
theorem dagRes_wphp_to_res1_wphp2n {m n : Nat} (hm : m ≤ 2 * n) (π : DAGResProof (wphpCNF m n)) :
    ∃ ρ : ResKProof 1 (wphpSurplusCNF (2 * n) n),
      ρ.symbolSize ≤ π.size * (2 * cnfSize (wphpSurplusCNF m n) + 8 * (m * n) + 2) + 1 := by
  obtain ⟨ρ, hρ⟩ := resKProof_wphp_mono hm (dagRes_to_res1_poly π)
  exact ⟨ρ, hρ ▸ dagRes_to_res1_poly_symbolSize π⟩

/-- Polynomial bound on the translation overhead when `m ≤ 2 * n`. -/
theorem wphp_overhead_le {m n : Nat} (hm : m ≤ 2 * n) :
    2 * cnfSize (wphpSurplusCNF m n) + 8 * (m * n) + 2 ≤ 54 * (n + 1) ^ 4 := by
  have hc := cnfSize_wphpSurplusCNF_le m n
  have hm' : m ≤ 2 * (n + 1) := by omega
  have h1 : m * m * n ≤ 4 * (n + 1) ^ 3 := by
    have : m * m ≤ (2 * (n + 1)) * (2 * (n + 1)) := Nat.mul_le_mul hm' hm'
    calc m * m * n ≤ (2 * (n + 1)) * (2 * (n + 1)) * (n + 1) := Nat.mul_le_mul this (by omega)
      _ = 4 * (n + 1) ^ 3 := by ring
  have h2 : m + m * m * n ≤ 6 * (n + 1) ^ 3 := by
    have : 2 * (n + 1) ≤ 2 * (n + 1) ^ 3 := by
      have : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by omega) _
      omega
    omega
  have h3 : (m + m * m * n) * (n + 3) ≤ 18 * (n + 1) ^ 4 := by
    calc (m + m * m * n) * (n + 3) ≤ (6 * (n + 1) ^ 3) * (3 * (n + 1)) := Nat.mul_le_mul h2 (by omega)
      _ = 18 * (n + 1) ^ 4 := by ring
  have h4 : 8 * (m * n) ≤ 16 * (n + 1) ^ 4 := by
    have : m * n ≤ (2 * (n + 1)) * (n + 1) := Nat.mul_le_mul hm' (by omega)
    have h5 : (n + 1) * (n + 1) ≤ (n + 1) ^ 4 := by
      calc (n + 1) * (n + 1) = (n + 1) ^ 2 := by ring
        _ ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have h6 : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  omega

/-- **Unconditional `DAGRes` lower bound for `n < m ≤ 2 * n` (`wphp_dagRes_subexp_lb_le2n`).**
For all sufficiently large `n`, every `m ≤ 2 * n`, and every `DAGRes` refutation `π` of
`wphpCNF m n`, `2 ^ ⌊√n⌋ < 55 * (n + 1) ^ 4 * π.size`. -/
theorem wphp_dagRes_subexp_lb_le2n :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → ∀ m : Nat, m ≤ 2 * n →
      ∀ π : DAGResProof (wphpCNF m n), 2 ^ natRoot 2 n < 55 * (n + 1) ^ 4 * π.size := by
  obtain ⟨N₀, _, hLB⟩ := krajicek_resK_wphp_lower_bound 1
  refine ⟨N₀, fun n hn m hm π => ?_⟩
  obtain ⟨ρ, hρ⟩ := dagRes_wphp_to_res1_wphp2n hm π
  have hK := hLB n hn ρ
  have hov := wphp_overhead_le (n := n) hm
  have hsz := π.one_le_size
  have h1 : π.size * (2 * cnfSize (wphpSurplusCNF m n) + 8 * (m * n) + 2) ≤
      π.size * (54 * (n + 1) ^ 4) := Nat.mul_le_mul_left _ hov
  have h2 : 1 ≤ π.size * (n + 1) ^ 4 := Nat.mul_le_mul hsz (Nat.one_le_pow _ _ (by omega))
  have h3 : π.size * (54 * (n + 1) ^ 4) + π.size * (n + 1) ^ 4 = 55 * (n + 1) ^ 4 * π.size := by
    ring
  omega

/-- `55 * (n + 1) ^ 4 ≤ 2 ^ (10 * (⌈log₂ n⌉ + 2) ^ deg)` for `deg ≥ 1` and `n ≥ 1`. -/
theorem overhead_le_two_pow (n deg : Nat) (hn : 1 ≤ n) (hdeg : 1 ≤ deg) :
    55 * (n + 1) ^ 4 ≤ 2 ^ (10 * (ceilLog2 n + 2) ^ deg) := by
  have hnle : n ≤ 2 ^ ceilLog2 n := le_two_pow_ceilLog2 n hn
  have hn1 : n + 1 ≤ 2 ^ (ceilLog2 n + 1) := by rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := ceilLog2 n); omega
  have h4 : (n + 1) ^ 4 ≤ 2 ^ (4 * (ceilLog2 n + 1)) := by
    calc (n + 1) ^ 4 ≤ (2 ^ (ceilLog2 n + 1)) ^ 4 := Nat.pow_le_pow_left hn1 4
      _ = 2 ^ (4 * (ceilLog2 n + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hpow : ceilLog2 n + 2 ≤ (ceilLog2 n + 2) ^ deg := Nat.le_self_pow (by omega) _
  calc 55 * (n + 1) ^ 4 ≤ 2 ^ 6 * 2 ^ (4 * (ceilLog2 n + 1)) := Nat.mul_le_mul (by norm_num) h4
    _ = 2 ^ (6 + 4 * (ceilLog2 n + 1)) := by rw [Nat.pow_add]
    _ ≤ 2 ^ (10 * (ceilLog2 n + 2) ^ deg) := Nat.pow_le_pow_right (by omega) (by omega)

/-- **Super-quasi-polynomial `DAGRes` lower bound for `n < m ≤ 2 * n`
(`wphp_dagRes_super_quasipoly_le2n`).** For all `C, A` and `deg ≥ 1`, eventually every `DAGRes`
refutation of `wphpCNF m n` with `m ≤ 2 * n` has size `> C * 2 ^ (A * (⌈log₂ n⌉ + 2) ^ deg)`. -/
theorem wphp_dagRes_super_quasipoly_le2n (C A deg : Nat) (hdeg : 1 ≤ deg) :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → ∀ m : Nat, m ≤ 2 * n →
      ∀ π : DAGResProof (wphpCNF m n), C * 2 ^ (A * (ceilLog2 n + 2) ^ deg) < π.size := by
  obtain ⟨N₀, hN₀, hB⟩ := krajicek_resK_wphp_beats_exp_polylog 1 C (A + 10) deg
  refine ⟨N₀, fun n hn m hm π => ?_⟩
  have hn1 : 1 ≤ n := Nat.le_trans (by norm_num) (Nat.le_trans hN₀ hn)
  obtain ⟨ρ, hρ⟩ := dagRes_wphp_to_res1_wphp2n hm π
  have hK := hB n hn ρ
  have hov := wphp_overhead_le (n := n) hm
  have hsz := π.one_le_size
  have hP := overhead_le_two_pow n deg hn1 hdeg
  set X := (ceilLog2 n + 2) ^ deg
  set Q := 55 * (n + 1) ^ 4
  have hQpos : 0 < Q := by positivity
  have hup : ρ.symbolSize ≤ Q * π.size := by
    have h1 : π.size * (2 * cnfSize (wphpSurplusCNF m n) + 8 * (m * n) + 2) ≤
        π.size * (54 * (n + 1) ^ 4) := Nat.mul_le_mul_left _ hov
    have h2 : 1 ≤ π.size * (n + 1) ^ 4 := Nat.mul_le_mul hsz (Nat.one_le_pow _ _ (by omega))
    have h3 : π.size * (54 * (n + 1) ^ 4) + π.size * (n + 1) ^ 4 = Q * π.size := by
      simp only [Q]; ring
    omega
  have hsplit : C * 2 ^ ((A + 10) * X) = (C * 2 ^ (A * X)) * 2 ^ (10 * X) := by
    rw [Nat.add_mul, Nat.pow_add, Nat.mul_assoc]
  have hlow : (C * 2 ^ (A * X)) * Q ≤ C * 2 ^ ((A + 10) * X) := by
    rw [hsplit]; exact Nat.mul_le_mul_left _ hP
  have : (C * 2 ^ (A * X)) * Q < π.size * Q := by
    calc (C * 2 ^ (A * X)) * Q ≤ C * 2 ^ ((A + 10) * X) := hlow
      _ < ρ.symbolSize := hK
      _ ≤ Q * π.size := hup
      _ = π.size * Q := Nat.mul_comm _ _
  exact Nat.lt_of_mul_lt_mul_right this

/-! ## Section 2: Unconditional `DAGRes` vs. `AC⁰`-Frege / `Res(polylog n)` on `WPHP(2n, n)` -/

/-- **`DAGRes` versus `AC⁰`-Frege and `Res(polylog n)` on `WPHP(2n, n)`
(`dagRes_vs_ac0Frege_resPolylog_wphp2n`).** For all sufficiently large `n`:
`WPHP(2n, n)` has a depth-`4` `AC⁰`-Frege refutation of size `≤ 2 ^ (124 * (⌈log₂ n⌉ + 2) ^ 2)` and a
`Res((⌈log₂ n⌉ + 2) ^ 2)` refutation of size `≤ 2 ^ (32 * (⌈log₂ n⌉ + 2) ^ 3)`, while every `DAGRes`
refutation is strictly larger than both bounds. -/
theorem dagRes_vs_ac0Frege_resPolylog_wphp2n :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
      (∃ π : AC0FregeRefutation (wphpSurplusCNF (2 * n) n) 4,
        π.symbolSize ≤ 2 ^ (124 * (ceilLog2 n + 2) ^ 2)) ∧
      (∃ ρ : ResKProof ((ceilLog2 n + 2) ^ 2) (wphpSurplusCNF (2 * n) n),
        ρ.symbolSize ≤ 2 ^ (32 * (ceilLog2 n + 2) ^ 3)) ∧
      (∀ δ : DAGResProof (wphpCNF (2 * n) n),
        2 ^ (124 * (ceilLog2 n + 2) ^ 2) < δ.size ∧ 2 ^ (32 * (ceilLog2 n + 2) ^ 3) < δ.size) := by
  obtain ⟨N₁, h₁⟩ := wphp_dagRes_super_quasipoly_le2n 1 124 2 (by norm_num)
  obtain ⟨N₂, h₂⟩ := wphp_dagRes_super_quasipoly_le2n 1 32 3 (by norm_num)
  refine ⟨max 2 (max N₁ N₂), fun n hn => ⟨?_, ?_, fun δ => ⟨?_, ?_⟩⟩⟩
  · exact mpw_wphp2n_quasipoly_ac0Frege n (by omega)
  · exact mpw_wphp2n_quasipoly_resPolylog n (by omega)
  · have := h₁ n (by omega) (2 * n) (Nat.le_refl _) δ
    simpa using this
  · have := h₂ n (by omega) (2 * n) (Nat.le_refl _) δ
    simpa using this

/-! ## Section 3: Unconditional `TreeRes` vs. `DAGRes` Separation for Many Pigeons -/

/-- **`TreeRes` versus `DAGRes` for many pigeons (`treeRes_vs_dagRes_large_m_separation`).**
For `n ≥ 2 ^ 16` and `m ≥ bpPigeons n`, `wphpCNF m n` has a `DAGRes` refutation of size at most
`2 ^ (24 * bpK n) < 2 ^ n`, while every tree-like refutation has size at least `2 ^ n`. -/
theorem treeRes_vs_dagRes_large_m_separation (m n : Nat) (hn : 2 ^ 16 ≤ n) (hm : bpPigeons n ≤ m) :
    (∃ π : DAGResProof (wphpCNF m n), π.size ≤ 2 ^ (24 * bpK n) ∧ π.size < 2 ^ n) ∧
    (∀ t : TreeResProof (wphpCNF m n), 2 ^ n ≤ t.tree.size ∧ 2 ^ (24 * bpK n) < t.tree.size) := by
  have hexp := bpK_exponent_lt n hn
  have hlt : 2 ^ (24 * bpK n) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hexp
  obtain ⟨π, hπ⟩ := buss_pitassi_wphp_subexp_dagRes_ub m n (by omega) hm
  refine ⟨⟨π, hπ, Nat.lt_of_le_of_lt hπ hlt⟩, fun t => ?_⟩
  have h := (treeRes_wphp_arbitrary_m_lb m n t).2
  exact ⟨h, Nat.lt_of_lt_of_le hlt h⟩

/-- The same separation for the functional formula `fwphpCNF m n`. -/
theorem treeRes_vs_dagRes_large_m_separation_fwphp (m n : Nat) (hn : 2 ^ 16 ≤ n)
    (hm : bpPigeons n ≤ m) :
    (∃ π : DAGResProof (fwphpCNF m n), π.size ≤ 2 ^ (24 * bpK n) ∧ π.size < 2 ^ n) ∧
    (∀ t : TreeResProof (fwphpCNF m n), 2 ^ n ≤ t.tree.size ∧ 2 ^ (24 * bpK n) < t.tree.size) := by
  have hexp := bpK_exponent_lt n hn
  have hlt : 2 ^ (24 * bpK n) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hexp
  obtain ⟨π, hπ⟩ := buss_pitassi_fwphp_subexp_dagRes_ub m n (by omega) hm
  refine ⟨⟨π, hπ, Nat.lt_of_le_of_lt hπ hlt⟩, fun t => ?_⟩
  have h := (treeRes_fwphp_arbitrary_m_lb m n t).2
  exact ⟨h, Nat.lt_of_lt_of_le hlt h⟩

/-! ## Section 4: Arbitrary-`m` Lower Bound from Razborov's Core Bound (Conditional) -/

/-- **Razborov's core bound (hypothesis, not proved here).** With constant `c`, every `DAGRes`
refutation of the functional weak pigeonhole formula relativized to a duplicate-free pigeon list
`U` with `n + 1 ≤ |U|` has size at least `2 ^ (n / (c * (log₂ |U| + 1) ^ 2))`. This is the form of
Razborov's (*TCS* 2003) `exp(Ω(n / log² m))` lower bound for `m = |U|` pigeons. -/
def RazborovCoreBound (c : Nat) : Prop :=
  ∀ (m n : Nat) (U : List (Fin m)), U.Nodup → n + 1 ≤ U.length →
    ∀ π : DAGResProof (fwphpOn U n), 2 ^ (n / (c * (Nat.log2 U.length + 1) ^ 2)) ≤ π.size

/-- `log₂` is monotone. -/
theorem log2_mono {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b :=
  (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) hab)

/-- **Arbitrary-`m` reduction (`razborov_m_independent_of_core`).** Under `RazborovCoreBound c`
(`c ≥ 1`), for **every** number of pigeons `m`, every `DAGRes` refutation of `fwphpCNF m n` of size
`S` satisfies `n < c * (log₂ S + 1) ^ 3`. -/
theorem razborov_m_independent_of_core (c : Nat) (hc : 1 ≤ c) (hcore : RazborovCoreBound c)
    (m n : Nat) (π : DAGResProof (fwphpCNF m n)) : n < c * (Nat.log2 π.size + 1) ^ 3 := by
  obtain ⟨U, hUnd, hUle, hUge, π', hπ'⟩ := fwphp_dagRes_prune π
  have hb := hcore m n U hUnd hUge π'
  rw [hπ'] at hb
  set S := π.size
  set ℓ := Nat.log2 S
  have hS1 : 1 ≤ S := π.one_le_size
  have hℓU : Nat.log2 U.length ≤ ℓ := log2_mono (by omega) hUle
  have hden : c * (Nat.log2 U.length + 1) ^ 2 ≤ c * (ℓ + 1) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hdenpos : 0 < c * (Nat.log2 U.length + 1) ^ 2 := by positivity
  have hq : n / (c * (ℓ + 1) ^ 2) ≤ n / (c * (Nat.log2 U.length + 1) ^ 2) :=
    Nat.div_le_div_left hden hdenpos
  have hSlt : S < 2 ^ (ℓ + 1) := Nat.lt_log2_self
  have hpow : 2 ^ (n / (c * (ℓ + 1) ^ 2)) < 2 ^ (ℓ + 1) :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.pow_le_pow_right (by norm_num) hq) hb) hSlt
  have hexp : n / (c * (ℓ + 1) ^ 2) < ℓ + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hpow
  have hpos : 0 < c * (ℓ + 1) ^ 2 := by positivity
  have := (Nat.div_lt_iff_lt_mul hpos).mp hexp
  calc n < (ℓ + 1) * (c * (ℓ + 1) ^ 2) := this
    _ = c * (ℓ + 1) ^ 3 := by ring

/-- **Arbitrary-`m` `DAGRes` lower bound from Razborov's core bound
(`raz_razborov_wphp_dagRes_exp_lb`).** Assume `RazborovCoreBound c` with `c ≥ 1` (not proved in this
development). Then for **every** `m` (independently of `m`) and every `r` with `c * r ^ 3 ≤ n`, every
`DAGRes` refutation of `fwphpCNF m n`, and every `DAGRes` refutation of `wphpCNF m n`, has size at least
`2 ^ r`; that is, size `2 ^ Ω(n ^ (1 / 3))`. -/
theorem raz_razborov_wphp_dagRes_exp_lb (c : Nat) (hc : 1 ≤ c) (hcore : RazborovCoreBound c)
    (m n r : Nat) (hr : c * r ^ 3 ≤ n) :
    (∀ π : DAGResProof (fwphpCNF m n), 2 ^ r ≤ π.size) ∧
    (∀ π : DAGResProof (wphpCNF m n), 2 ^ r ≤ π.size) := by
  have key : ∀ π : DAGResProof (fwphpCNF m n), 2 ^ r ≤ π.size := by
    intro π
    have h := razborov_m_independent_of_core c hc hcore m n π
    have hcube : r ^ 3 < (Nat.log2 π.size + 1) ^ 3 := by
      by_contra hge
      have : c * (Nat.log2 π.size + 1) ^ 3 ≤ c * r ^ 3 := Nat.mul_le_mul_left _ (by omega)
      omega
    have hr' : r < Nat.log2 π.size + 1 := (Nat.pow_lt_pow_iff_left (by norm_num)).mp hcube
    exact Nat.le_trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      (Nat.log2_self_le (by have := π.one_le_size; omega))
  refine ⟨key, fun π => ?_⟩
  have := key (dagResOfSubCNF (fun _ hc => mem_fwphpCNF_of_mem_wphpCNF hc) π)
  exact this

/-- **`DAGRes` versus `Res(log n)` on `WPHP(n², n)` from Razborov's core bound
(`dagRes_vs_resLog_wphpSq_of_core`).** For `n ≥ 2`, `WPHP(n², n)` has a `Res(⌈log₂ n⌉ + 2)` refutation
of size `≤ 2 ^ (26 * (⌈log₂ n⌉ + 2) ^ 2)`; under `RazborovCoreBound c`, every `DAGRes` refutation has
size `≥ 2 ^ r` whenever `c * r ^ 3 ≤ n`. -/
theorem dagRes_vs_resLog_wphpSq_of_core (c : Nat) (hc : 1 ≤ c) (hcore : RazborovCoreBound c)
    (n r : Nat) (hn : 2 ≤ n) (hr : c * r ^ 3 ≤ n) :
    (∃ ρ : ResKProof (ceilLog2 n + 2) (wphpSurplusCNF (n * n) n),
      ρ.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2)) ∧
    (∀ δ : DAGResProof (wphpCNF (n * n) n), 2 ^ r ≤ δ.size) :=
  ⟨mpw_wphpSq_resLog n hn, (raz_razborov_wphp_dagRes_exp_lb c hc hcore (n * n) n r hr).2⟩

end PNP.RazRazborovWPHPDAGResLB
