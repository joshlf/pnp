/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.HG91SmallDepthThresholdCore
import PNP.RossmanThresholdGraphPatternCore

/-!
# Håstad–Goldmann Strongly Exponential NOF, Clique-Parity, and Fan-In Hierarchy Bounds

This module proves Theorems 1–3 of Håstad and Goldmann (*On the power of small-depth threshold
circuits*, *Comput. Complexity* 1(2):113–129, 1991, `doi:10.1007/bf01272517`; preliminary
*FOCS 1990*, pp. 610–618):

1. **Strongly Exponential `GIP_{n, k}` Lower Bounds (`Section 1`, HG91 Theorem 1):**
   - `hg91_thm1_gip_exp_lb`: for every `k = m + 1 ≥ 2` and `n ≥ 4 * (k + 1) * 4 ^ (k - 1)`, every
     normalized `MAJ ∘ SYM ∘ ARB_{k-1}` circuit (covering `MAJ ∘ SYM ∘ AND_{k-1}` and
     `MAJ ∘ MAJ ∘ AND_{k-1}`) computing `GIP_{n, k}` satisfies the explicit exponential bound
     `2 ^ (n / (k * 4 ^ k)) ≤ C.size`.
   - `hg91_thm1_growing_k_exp_lb`: in the super-constant fan-in regime `n = 2 ^ (r * m)` (`r ≥ 3`,
     `m ≥ 5`, so `k = m + 1 = (1 / r) log₂ n + 1`), every normalized `MAJ ∘ SYM ∘ ARB_{k-1}`
     circuit computing `GIP_{n, k}` has strongly exponential size
     `2 ^ (2 ^ ((r - 3) * m)) ≤ C.size` (e.g., `2 ^ (2 ^ m) = 2 ^ (n ^ (1 / 4))` at `r = 4`),
     contrasting with the quasipolynomial `N ^ Ω(log N)` Razborov–Wigderson bound for unbounded
     bottom fan-in.

2. **Circuit Pullbacks Along Single-Variable/Constant Projections (`Section 2`):**
   - `VarProj`, `pullbackSmallGate`, and `pullbackHG91Circuit`: substituting each target variable
     by a single source variable or a Boolean constant preserves circuit size, top weight,
     normalized majority structure, and bottom fan-in bounds exactly.

3. **Undirected `k`-Clique-Parity and `k`-Partite Hypergraph Parity (`Section 3`, HG91 Theorem 3):**
   - `parityKClique N k`: exact parity of the number of `k`-cliques in an undirected graph on `N`
     vertices (`UGraph N`).
   - Exact block-cycle projection `gipCliqueProj k n` (`k ≥ 3`) embedding `GIP_{n, k}` into
     `parityKClique (k * n) k` with `cliqueCount_gipToKCliqueGraph` establishing an exact
     bijection between `k`-cliques and all-ones coordinates of `GIP_{n, k}`.
   - `hg91_thm2_parityKClique_exp_lb` and `hg91_parityTriangles_exp_lb`: unconditional exponential
     lower bound `2 ^ (n / (k * 4 ^ k)) ≤ C.size` for every `MAJ ∘ SYM ∘ ARB_{k-1}` circuit
     computing `parityKClique (k * n) k` (`k ≥ 3`), specializing to `2 ^ (n / 192) ≤ C.size` for
     Triangle Parity (`k = 3`, `n ≥ 256`), contrasted with an explicit `C(N, k) + 1`-size
     `MAJ ∘ SYM ∘ AND_{C(k, 2)}` upper bound (`parityKClique_upper_bound`).
   - `parityKPartiteHypergraph`: `k`-partite `k`-uniform hypergraph induced-edge parity extending
     the exponential lower bound to all `k ≥ 2` (`hg91_thm2_kPartiteHypergraph_exp_lb`).

4. **Sharp Exponential Depth-3 Bottom-Fan-In Hierarchy (`Section 4`, HG91 Theorem 4):**
   - `hg91_thm3_gip_sharp_fanin_separation`: `GIP_{n, k}` has a `MAJ ∘ SYM ∘ AND_k` circuit of
     size `n + 1` (and `THR_{±1} ∘ MAJ ∘ AND_k` circuit of size `n + n ^ 2`) at bottom fan-in `k`,
     while requiring `2 ^ (n / (k * 4 ^ k))` size at bottom fan-in `k - 1`.
   - `hg91_thm3_bottom_fanin_strict_hierarchy` and `hg91_thm3_superconstant_fanin_separation`:
     unconditional separation `MAJ ∘ SYM ∘ ARB_{k-1} ⊊ MAJ ∘ SYM ∘ AND_k` for every fixed `k ≥ 2`
     against all polynomial size bounds, and up to super-constant `k = Θ(log n)`.

## References

- Johan Håstad and Mikael Goldmann, *On the power of small-depth threshold circuits*,
  Comput. Complexity 1(2):113–129, 1991, `doi:10.1007/bf01272517`.
- László Babai, Noam Nisan, and Márió Szegedy, *Multiparty protocols, pseudorandom generators
  for logspace, and time-space trade-offs*, J. Comput. System Sci. 45(2):204–232, 1992.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace PNP.HG91NOFAndCliqueThresholdLB

open scoped BigOperators
open PNP.MultipartyNOFAndLSProtocolCore
open PNP.BPSNOFDiscrepancyAndGIPBounds
open PNP.Depth3ThresholdCircuitCore
open PNP.NOFThresholdSimulationCore
open PNP.HG91SmallDepthThresholdCore
open PNP.RossmanThresholdGraphPatternCore

/-! ## Section 1: Theorem 1 — Strongly Exponential `GIP_{n, k}` Bounds and Growing-`k` Regime -/

/-- For `k ≥ 1` and `n ≥ 1`, `GIP_{n, k}` is non-constant: it evaluates to `false` on the
all-false input and to `true` when all `k` parties hold `true` solely at coordinate `0`. -/
theorem gip_nonconstant {k n : Nat} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    gip k n (fun _ _ => false) = false ∧
      gip k n (fun _ r => decide (r.val = 0)) = true := by
  constructor
  · rw [gip_eq_decide_odd]
    have hc : gipCount k n (fun _ _ => false) = 0 := by
      unfold gipCount
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_false_of_mem
      intro r _ h
      have := h ⟨0, hk⟩
      cases this
    rw [hc]
    rfl
  · rw [gip_eq_decide_odd]
    have hc : gipCount k n (fun _ r => decide (r.val = 0)) = 1 := by
      unfold gipCount
      have hfil : (Finset.univ.filter fun r : Fin n =>
          ∀ _j : Fin k, decide (r.val = 0) = true) = {⟨0, hn⟩} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          decide_eq_true_eq]
        constructor
        · intro h
          exact Fin.ext (h ⟨0, hk⟩)
        · intro hr _
          rw [hr]
      rw [hfil, Finset.card_singleton]
    rw [hc]
    rfl

/-- Any `HG91Depth3Circuit` computing `GIP_{n, k}` (`k, n ≥ 1`) has at least one middle gate, and
hence `1 ≤ C.size`. -/
theorem hg91_gip_size_pos {k n : Nat} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (C : HG91Depth3Circuit (Fin k × Fin n))
    (hC : ∀ y, C.eval (nofAssign y) = gip k n y) :
    1 ≤ C.size := by
  by_contra h0
  have hsz0 : C.size = 0 := by omega
  have hs0 : C.s = 0 := by
    have := C.s_le_size
    omega
  have hconst : ∀ a b, C.eval a = C.eval b := by
    intro a b
    unfold HG91Depth3Circuit.eval HG91Depth3Circuit.linForm
    have hempty : (Finset.univ : Finset (Fin C.s)) = ∅ := by
      ext j
      exact Fin.elim0 (hs0 ▸ j)
    simp [hempty]
  obtain ⟨hf, ht⟩ := gip_nonconstant hk hn
  have heq := hconst (nofAssign (fun _ _ => false)) (nofAssign (fun _ r => decide (r.val = 0)))
  rw [hC, hC, hf, ht] at heq
  cases heq

/-- Pure arithmetic conversion from the log-size bound of `hg91_maj_sym_arb_gip_lb` to the explicit
strongly exponential bound `2 ^ (n / ((m + 1) * 4 ^ (m + 1))) ≤ S`. -/
theorem hg91_exp_size_of_log_bound {m n S : Nat} (hSpos : 1 ≤ S)
    (hn : 4 * (m + 2) * 4 ^ m ≤ n)
    (hlog : n / 2 ^ m ≤ 2 ^ m * ((m + 2) * (Nat.log 2 S + 1) + 2)) :
    2 ^ (n / ((m + 1) * 4 ^ (m + 1))) ≤ S := by
  set L := Nat.log 2 S
  have hstep1 : (m + 2) * (L + 1) + 2 ≤ (m + 2) * (L + 2) := by nlinarith
  have hstep2 : n / 2 ^ m ≤ 2 ^ m * ((m + 2) * (L + 2)) :=
    hlog.trans (Nat.mul_le_mul_left _ hstep1)
  have h4m : 4 ^ m = 2 ^ m * 2 ^ m := by
    have h4 : (4 : Nat) = 2 * 2 := rfl
    rw [h4, Nat.mul_pow]
  have hdiv1 : n / 4 ^ m ≤ (m + 2) * (L + 2) := by
    rw [h4m, ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_of_le_mul hstep2
  have hdiv2 : n / ((m + 2) * 4 ^ m) ≤ L + 2 := by
    rw [Nat.mul_comm (m + 2) (4 ^ m), ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_of_le_mul hdiv1
  have hq4 : 4 ≤ n / ((m + 2) * 4 ^ m) :=
    (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (Nat.pow_pos (by decide)))).mpr
      (by rw [← Nat.mul_assoc]; exact hn)
  have hhalf : n / (2 * (m + 2) * 4 ^ m) ≤ L := by
    have h1 : n / (2 * (m + 2) * 4 ^ m) = (n / ((m + 2) * 4 ^ m)) / 2 := by
      rw [Nat.div_div_eq_div_mul]
      congr 1
      ring
    rw [h1]
    omega
  have hden : 2 * (m + 2) * 4 ^ m ≤ (m + 1) * 4 ^ (m + 1) := by
    rw [Nat.pow_succ]
    have : 2 * (m + 2) ≤ (m + 1) * 4 := by omega
    calc 2 * (m + 2) * 4 ^ m ≤ ((m + 1) * 4) * 4 ^ m := Nat.mul_le_mul_right _ this
      _ = (m + 1) * (4 ^ m * 4) := by ring
  have hexp : n / ((m + 1) * 4 ^ (m + 1)) ≤ L :=
    (Nat.div_le_div_left hden (Nat.mul_pos (by omega) (Nat.pow_pos (by decide)))).trans hhalf
  exact (Nat.pow_le_pow_right (by decide) hexp).trans (Nat.pow_log_le_self 2 (by omega))

/-- **HG91 Theorem 1 (`hg91_thm1_gip_exp_lb`):** for every `k = m + 1 ≥ 2` and
`4 * (k + 1) * 4 ^ (k - 1) ≤ n`, every normalized `MAJ ∘ SYM ∘ ARB_{k-1}` circuit computing
`GIP_{n, k}` satisfies the unconditional strongly exponential size lower bound
`2 ^ (n / (k * 4 ^ k)) ≤ C.size`. -/
theorem hg91_thm1_gip_exp_lb {m n : Nat} (hm : 1 ≤ m)
    (hn : 4 * (m + 2) * 4 ^ m ≤ n)
    (C : HG91Depth3Circuit (Fin (m + 1) × Fin n))
    (hmaj : C.IsNormalizedMajTop) (hfan : C.BottomFaninLe m)
    (hC : ∀ y, C.eval (nofAssign y) = gip (m + 1) n y) :
    2 ^ (n / ((m + 1) * 4 ^ (m + 1))) ≤ C.size := by
  have hn1 : 1 ≤ n := by
    have : 1 ≤ 4 * (m + 2) * 4 ^ m := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
    omega
  exact hg91_exp_size_of_log_bound
    (hg91_gip_size_pos (Nat.succ_pos m) hn1 C hC)
    hn
    (hg91_maj_sym_arb_gip_lb hm C hmaj hfan hC)

/-- **HG91 Theorem 1 for `Depth3Circuit` (`hg91_thm1_depth3_maj_and_exp_lb`):** specialization to
`MAJ ∘ SYM ∘ AND_{k-1}` (and hence `MAJ ∘ MAJ ∘ AND_{k-1}`) circuits of `Depth3ThresholdCircuitCore`. -/
theorem hg91_thm1_depth3_maj_and_exp_lb {m n : Nat} (hm : 1 ≤ m)
    (hn : 4 * (m + 2) * 4 ^ m ≤ n)
    (C : Depth3Circuit (Fin (m + 1) × Fin n))
    (hmaj : C.IsMajTop) (hθ0 : 0 ≤ C.θ) (hθ1 : C.θ ≤ C.s + 1) (hfan : C.BottomFaninLe m)
    (hC : ∀ y, C.eval (nofAssign y) = gip (m + 1) n y) :
    2 ^ (n / ((m + 1) * 4 ^ (m + 1))) ≤ C.size := by
  obtain ⟨heval, hsize, _, hbf, hmt⟩ := depth3ToHG91_spec C
  rw [← hsize]
  exact hg91_thm1_gip_exp_lb hm hn (depth3ToHG91 C) ⟨hmt hmaj, hθ0, hθ1⟩ (hbf m hfan)
    (fun y => by rw [heval, hC y])

/-- Elementary growth bound: `4 * (m + 2) ≤ 2 ^ m` for every `m ≥ 5`. -/
theorem four_mul_add_two_le_two_pow {m : Nat} (hm : 5 ≤ m) : 4 * (m + 2) ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
      rw [Nat.pow_succ, Nat.mul_two]
      omega

/-- **HG91 Theorem 1 in the Growing-`k` Regime (`hg91_thm1_growing_k_exp_lb`):** for every `r ≥ 3`
and `m ≥ 5`, setting `n = 2 ^ (r * m)` (so bottom fan-in `k - 1 = m = (1 / r) log₂ n`), every
normalized `MAJ ∘ SYM ∘ ARB_m` circuit computing `GIP_{2^(r m), m+1}` satisfies
`2 ^ (2 ^ ((r - 3) * m)) ≤ C.size`. In particular `r = 4` gives `2 ^ (2 ^ m) = 2 ^ (n ^ (1/4))`. -/
theorem hg91_thm1_growing_k_exp_lb {r m : Nat} (hr : 3 ≤ r) (hm : 5 ≤ m)
    (C : HG91Depth3Circuit (Fin (m + 1) × Fin (2 ^ (r * m))))
    (hmaj : C.IsNormalizedMajTop) (hfan : C.BottomFaninLe m)
    (hC : ∀ y, C.eval (nofAssign y) = gip (m + 1) (2 ^ (r * m)) y) :
    2 ^ (2 ^ ((r - 3) * m)) ≤ C.size := by
  have h4m : 4 ^ m = 2 ^ (2 * m) := by
    have h4 : (4 : Nat) = 2 ^ 2 := rfl
    rw [h4, ← Nat.pow_mul]
  have hle4 : 4 * (m + 2) * 4 ^ m ≤ 2 ^ (3 * m) := by
    calc 4 * (m + 2) * 4 ^ m ≤ 2 ^ m * 2 ^ (2 * m) := by
          rw [h4m]; exact Nat.mul_le_mul_right _ (four_mul_add_two_le_two_pow hm)
      _ = 2 ^ (3 * m) := by rw [← Nat.pow_add]; congr 1; ring
  have h3r : 2 ^ (3 * m) ≤ 2 ^ (r * m) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right m hr)
  have hlb := hg91_thm1_gip_exp_lb (by omega) (hle4.trans h3r) C hmaj hfan hC
  refine le_trans ?_ hlb
  apply Nat.pow_le_pow_right (by decide)
  have hden : (m + 1) * 4 ^ (m + 1) ≤ 2 ^ (3 * m) := by
    have h1 : (m + 1) * 4 ^ (m + 1) = 4 * (m + 1) * 4 ^ m := by
      rw [Nat.pow_succ]; ring
    rw [h1]
    calc 4 * (m + 1) * 4 ^ m ≤ 4 * (m + 2) * 4 ^ m := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2 ^ (3 * m) := hle4
  have hquot : 2 ^ ((r - 3) * m) * ((m + 1) * 4 ^ (m + 1)) ≤ 2 ^ (r * m) := by
    calc 2 ^ ((r - 3) * m) * ((m + 1) * 4 ^ (m + 1))
        ≤ 2 ^ ((r - 3) * m) * 2 ^ (3 * m) := Nat.mul_le_mul_left _ hden
      _ = 2 ^ (r * m) := by
          rw [← Nat.pow_add]
          congr 1
          have : (r - 3) * m + 3 * m = (r - 3 + 3) * m := by ring
          rw [this, Nat.sub_add_cancel hr]
  exact (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (Nat.pow_pos (by decide)))).mpr hquot

/-! ## Section 2: Circuit Pullbacks Along Single-Variable / Constant Projections -/

/-- A variable projection from target variables `V₂` to source variables `V₁` or fixed Boolean
constants (`Sum.inl v₁` reads source variable `v₁`, `Sum.inr b` fixes constant `b`). -/
abbrev VarProj (V₁ V₂ : Type) := V₂ → V₁ ⊕ Bool

/-- Evaluate a source assignment `a : V₁ → Bool` through a projection `π : VarProj V₁ V₂`. -/
def projAssign {V₁ V₂ : Type} (π : VarProj V₁ V₂) (a : V₁ → Bool) : V₂ → Bool :=
  fun v₂ => match π v₂ with
    | .inl v₁ => a v₁
    | .inr b => b

/-- Pull back a `SmallGate V₂` along a single-variable/constant projection `π : VarProj V₁ V₂`
without increasing its fan-in. -/
def pullbackSmallGate {V₁ V₂ : Type} (π : VarProj V₁ V₂) (g : SmallGate V₂) : SmallGate V₁ where
  inputs := g.inputs.filterMap fun v₂ =>
    match π v₂ with
    | .inl v₁ => some v₁
    | .inr _ => none
  eval := fun a => g.eval (projAssign π a)
  dependsOnly := fun a b hab => by
    apply g.dependsOnly
    intro v₂ hv₂
    unfold projAssign
    cases hπ : π v₂ with
    | inr c => rfl
    | inl v₁ =>
        exact hab v₁ (List.mem_filterMap.mpr ⟨v₂, hv₂, by rw [hπ]⟩)

/-- Pulling back a `SmallGate` never increases its fan-in. -/
theorem pullbackSmallGate_fanin_le {V₁ V₂ : Type} (π : VarProj V₁ V₂) (g : SmallGate V₂) :
    (pullbackSmallGate π g).fanin ≤ g.fanin :=
  List.length_filterMap_le _ _

/-- Pull back an `HG91Depth3Circuit V₂` along `π : VarProj V₁ V₂`. -/
def pullbackHG91Circuit {V₁ V₂ : Type} (π : VarProj V₁ V₂) (C : HG91Depth3Circuit V₂) :
    HG91Depth3Circuit V₁ where
  s := C.s
  mid := fun j =>
    { fanin := (C.mid j).fanin
      bottoms := fun i => pullbackSmallGate π ((C.mid j).bottoms i)
      φ := (C.mid j).φ }
  wt := C.wt
  θ := C.θ

/-- Pulling back an `HG91Depth3Circuit` along `π` preserves evaluation, size, top weight,
normalized majority top, and bottom fan-in bounds. -/
theorem pullbackHG91Circuit_spec {V₁ V₂ : Type} (π : VarProj V₁ V₂) (C : HG91Depth3Circuit V₂) :
    (∀ a, (pullbackHG91Circuit π C).eval a = C.eval (projAssign π a)) ∧
    (pullbackHG91Circuit π C).size = C.size ∧
    (pullbackHG91Circuit π C).topWeight = C.topWeight ∧
    (C.IsNormalizedMajTop → (pullbackHG91Circuit π C).IsNormalizedMajTop) ∧
    (∀ d, C.BottomFaninLe d → (pullbackHG91Circuit π C).BottomFaninLe d) := by
  refine ⟨fun _ => rfl, rfl, rfl, fun h => h, fun d h j i => ?_⟩
  exact (pullbackSmallGate_fanin_le π ((C.mid j).bottoms i)).trans (h j i)

/-! ## Section 3: Theorem 2 — Undirected `k`-Clique-Parity and `k`-Partite Hypergraph Parity -/

/-- Predicate asserting that vertex subset `S : Finset (Fin N)` induces a clique in `G : UGraph N`. -/
def isUndirClique {N : Nat} (G : UGraph N) (S : Finset (Fin N)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ h : u ≠ v, G (mkUndirEdge u v h) = true

/-- Decidability of `isUndirClique`. -/
instance instDecidableIsUndirClique {N : Nat} (G : UGraph N) (S : Finset (Fin N)) :
    Decidable (isUndirClique G S) :=
  inferInstanceAs (Decidable (∀ u ∈ S, ∀ v ∈ S, ∀ h : u ≠ v, G (mkUndirEdge u v h) = true))

/-- Number of `k`-cliques in an undirected graph `G : UGraph N`. -/
def cliqueCount (N k : Nat) (G : UGraph N) : Nat :=
  ((Finset.univ : Finset (Fin N)).powersetCard k |>.filter fun S => isUndirClique G S).card

/-- **`k`-Clique-Parity (`parityKClique N k`):** evaluates to `true` iff the undirected graph `G`
on `N` vertices contains an odd number of `k`-cliques. -/
def parityKClique (N k : Nat) (G : UGraph N) : Bool :=
  decide (cliqueCount N k G % 2 = 1)

/-- Vertex index `r * k + j` in `Fin (k * n)` for party `j : Fin k` in block `r : Fin n`. -/
def blockVert (k n : Nat) (j : Fin k) (r : Fin n) : Fin (k * n) :=
  ⟨r.val * k + j.val, by
    have h1 : r.val * k + j.val < (r.val + 1) * k := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (r.val + 1) * k ≤ k * n := by
      rw [Nat.mul_comm k n]
      exact Nat.mul_le_mul_right k r.isLt
    omega⟩

/-- Block index `v / k` of a vertex `v : Fin (k * n)` (for `1 ≤ k`). -/
def vertBlock {k n : Nat} (hk : 1 ≤ k) (v : Fin (k * n)) : Fin n :=
  ⟨v.val / k, (Nat.div_lt_iff_lt_mul hk).mpr (Nat.lt_of_lt_of_eq v.isLt (Nat.mul_comm k n))⟩

/-- Party index `v % k` of a vertex `v : Fin (k * n)` (for `1 ≤ k`). -/
def vertPart {k n : Nat} (hk : 1 ≤ k) (v : Fin (k * n)) : Fin k :=
  ⟨v.val % k, Nat.mod_lt v.val hk⟩

/-- `vertBlock` recovers `r` from `blockVert k n j r`. -/
@[simp] theorem vertBlock_blockVert {k n : Nat} (hk : 1 ≤ k) (j : Fin k) (r : Fin n) :
    vertBlock hk (blockVert k n j r) = r := by
  apply Fin.ext
  dsimp only [vertBlock, blockVert]
  rw [Nat.mul_comm r.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

/-- `vertPart` recovers `j` from `blockVert k n j r`. -/
@[simp] theorem vertPart_blockVert {k n : Nat} (hk : 1 ≤ k) (j : Fin k) (r : Fin n) :
    vertPart hk (blockVert k n j r) = j := by
  apply Fin.ext
  dsimp only [vertPart, blockVert]
  rw [Nat.mul_comm r.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

/-- Reconstructing `v : Fin (k * n)` from its party and block indices. -/
@[simp] theorem blockVert_vertPart_vertBlock {k n : Nat} (hk : 1 ≤ k) (v : Fin (k * n)) :
    blockVert k n (vertPart hk v) (vertBlock hk v) = v := by
  apply Fin.ext
  dsimp only [blockVert, vertPart, vertBlock]
  rw [Nat.mul_comm, Nat.div_add_mod]

/-- The vertex subset of block `r : Fin n` inside `Fin (k * n)`: all `k` vertices
`{blockVert k n j r | j : Fin k}`. -/
def blockSlice (k n : Nat) (r : Fin n) : Finset (Fin (k * n)) :=
  Finset.univ.image fun j : Fin k => blockVert k n j r

/-- Every block slice has cardinality `k`. -/
theorem card_blockSlice {k n : Nat} (hk : 1 ≤ k) (r : Fin n) :
    (blockSlice k n r).card = k := by
  unfold blockSlice
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    have := congrArg (vertPart hk) h
    simpa using this

/-- **HG91 `GIP → k`-Clique-Parity projection (`gipCliqueProj`):** for `k ≥ 3`, maps each
undirected edge `e` of `Fin (k * n)` to:
- `false` if its endpoints lie in different blocks,
- variable `(j₁, r)` if `e` is the cycle edge `j₁ → (j₁ + 1) mod k` inside block `r`,
- variable `(j₂, r)` if `e` is the cycle edge `j₂ → (j₂ + 1) mod k` inside block `r`,
- `true` for every non-cycle chord inside block `r`. -/
def gipCliqueProj {k n : Nat} (hk : 3 ≤ k) :
    VarProj (Fin k × Fin n) (UndirEdge (k * n)) := fun e =>
  have hk1 : 1 ≤ k := by omega
  let r₁ := vertBlock hk1 e.val.1
  let r₂ := vertBlock hk1 e.val.2
  let j₁ := vertPart hk1 e.val.1
  let j₂ := vertPart hk1 e.val.2
  if r₁ ≠ r₂ then .inr false
  else if (j₁.val + 1) % k = j₂.val then .inl (j₁, r₁)
  else if (j₂.val + 1) % k = j₁.val then .inl (j₂, r₁)
  else .inr true

/-- Undirected graph on `k * n` vertices produced from a `k`-party `GIP_{n, k}` input `y`. -/
def gipToKCliqueGraph {k n : Nat} (hk : 3 ≤ k) (y : Fin k → Fin n → Bool) : UGraph (k * n) :=
  projAssign (gipCliqueProj hk) (nofAssign y)

/-- No cross-block edge is present in `gipToKCliqueGraph`. -/
theorem gipToKCliqueGraph_cross_false {k n : Nat} (hk : 3 ≤ k) (y : Fin k → Fin n → Bool)
    (e : UndirEdge (k * n)) (hne : vertBlock (by omega : 1 ≤ k) e.val.1 ≠ vertBlock (by omega) e.val.2) :
    gipToKCliqueGraph hk y e = false := by
  unfold gipToKCliqueGraph projAssign gipCliqueProj
  simp [hne]

/-- For `k ≥ 3`, two distinct residues `j₁, j₂ < k` cannot satisfy both `(j₁ + 1) % k = j₂` and
`(j₂ + 1) % k = j₁`. -/
theorem not_both_cycle_succ {k j₁ j₂ : Nat} (hk : 3 ≤ k) (h1 : j₁ < k) (h2 : j₂ < k)
    (ha : (j₁ + 1) % k = j₂) (hb : (j₂ + 1) % k = j₁) : False := by
  have h1' : (j₁ + 1) % k = if j₁ + 1 < k then j₁ + 1 else 0 := by
    by_cases hlt : j₁ + 1 < k
    · simp [hlt, Nat.mod_eq_of_lt hlt]
    · have heq : j₁ + 1 = k := by omega
      simp [heq]
  have h2' : (j₂ + 1) % k = if j₂ + 1 < k then j₂ + 1 else 0 := by
    by_cases hlt : j₂ + 1 < k
    · simp [hlt, Nat.mod_eq_of_lt hlt]
    · have heq : j₂ + 1 = k := by omega
      simp [heq]
  rw [h1'] at ha
  rw [h2'] at hb
  split_ifs at ha hb <;> omega

/-- Value of `gipToKCliqueGraph` on the cycle edge between party `j` and `(j + 1) mod k` inside
block `r` is `y j r`. -/
theorem gipToKCliqueGraph_cycle_edge {k n : Nat} (hk : 3 ≤ k) (y : Fin k → Fin n → Bool)
    (j : Fin k) (r : Fin n) :
    let j' : Fin k := ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hne : blockVert k n j r ≠ blockVert k n j' r := by
      intro heq
      have hp := congrArg (vertPart (by omega : 1 ≤ k)) heq
      simp only [vertPart_blockVert] at hp
      have hval := congrArg Fin.val hp
      dsimp only [j'] at hval
      by_cases hlt : j.val + 1 < k
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have hjk : j.val + 1 = k := by omega
        rw [hjk, Nat.mod_self] at hval; omega
    gipToKCliqueGraph hk y (mkUndirEdge (blockVert k n j r) (blockVert k n j' r) hne) = y j r := by
  intro j' hne
  have hk1 : 1 ≤ k := by omega
  have hstep : (j.val + 1) % k = j'.val := rfl
  have hrev : ¬ (j'.val + 1) % k = j.val := fun hb =>
    not_both_cycle_succ hk j.isLt j'.isLt hstep hb
  unfold gipToKCliqueGraph projAssign gipCliqueProj mkUndirEdge
  by_cases hlt : blockVert k n j r < blockVert k n j' r
  · simp [hlt, hstep, nofAssign]
  · simp [hlt, hrev, hstep, nofAssign]

/-- Every edge inside block `r` is true in `gipToKCliqueGraph hk y` whenever all parties hold
`true` at coordinate `r`. -/
theorem gipToKCliqueGraph_block_true_of_all {k n : Nat} (hk : 3 ≤ k) (y : Fin k → Fin n → Bool)
    (r : Fin n) (hall : ∀ j : Fin k, y j r = true)
    (e : UndirEdge (k * n))
    (hr1 : vertBlock (by omega : 1 ≤ k) e.val.1 = r)
    (hr2 : vertBlock (by omega : 1 ≤ k) e.val.2 = r) :
    gipToKCliqueGraph hk y e = true := by
  unfold gipToKCliqueGraph projAssign gipCliqueProj
  simp only [hr1, hr2, ne_eq, not_true_eq_false, ↓reduceIte]
  split_ifs <;> simp [nofAssign, hall]

/-- **Exact clique-count identity (`cliqueCount_gipToKCliqueGraph`):** for every `k ≥ 3`, the
`k`-cliques in `gipToKCliqueGraph hk y` are in bijection with `{r : Fin n | ∀ j, y j r = true}`,
so `cliqueCount (k * n) k (gipToKCliqueGraph hk y) = gipCount k n y`. -/
theorem cliqueCount_gipToKCliqueGraph {k n : Nat} (hk : 3 ≤ k) (y : Fin k → Fin n → Bool) :
    cliqueCount (k * n) k (gipToKCliqueGraph hk y) = gipCount k n y := by
  have hk1 : 1 ≤ k := by omega
  unfold cliqueCount gipCount
  symm
  refine Finset.card_bij (fun r _ => blockSlice k n r) ?_ ?_ ?_
  · intro r hr
    have hall : ∀ j : Fin k, y j r = true := (Finset.mem_filter.mp hr).2
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, card_blockSlice hk1 r⟩, ?_⟩
    intro u hu v hv huv
    obtain ⟨ju, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨jv, _, rfl⟩ := Finset.mem_image.mp hv
    have hr1 : vertBlock hk1 (mkUndirEdge (blockVert k n ju r) (blockVert k n jv r) huv).val.1 = r := by
      unfold mkUndirEdge
      split_ifs <;> simp
    have hr2 : vertBlock hk1 (mkUndirEdge (blockVert k n ju r) (blockVert k n jv r) huv).val.2 = r := by
      unfold mkUndirEdge
      split_ifs <;> simp
    exact gipToKCliqueGraph_block_true_of_all hk y r hall _ hr1 hr2
  · intro r₁ _ r₂ _ heq
    have hmem : blockVert k n ⟨0, hk1⟩ r₁ ∈ blockSlice k n r₂ := by
      rw [← heq]
      exact Finset.mem_image.mpr ⟨⟨0, hk1⟩, Finset.mem_univ _, rfl⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    have := congrArg (vertBlock hk1) hj
    simpa using this.symm
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    obtain ⟨⟨_, hcard⟩, hclq⟩ := hS
    have hneS : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v₀, hv₀⟩ := hneS
    set r₀ := vertBlock hk1 v₀
    have hsub : S ⊆ blockSlice k n r₀ := by
      intro v hv
      have hrv : vertBlock hk1 v = r₀ := by
        by_contra hne
        have hvne : v ≠ v₀ := fun h => hne (congrArg (vertBlock hk1) h)
        have hedge := hclq v hv v₀ hv₀ hvne
        have hfalse : gipToKCliqueGraph hk y (mkUndirEdge v v₀ hvne) = false := by
          apply gipToKCliqueGraph_cross_false hk y
          unfold mkUndirEdge
          split_ifs
          · exact hne
          · exact Ne.symm hne
        rw [hfalse] at hedge
        cases hedge
      exact Finset.mem_image.mpr ⟨vertPart hk1 v, Finset.mem_univ _, by
        rw [← hrv, blockVert_vertPart_vertBlock]⟩
    have hSeq : S = blockSlice k n r₀ :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, card_blockSlice hk1 r₀])
    refine ⟨r₀, ?_, hSeq.symm⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun j => ?_⟩
    let j' : Fin k := ⟨(j.val + 1) % k, Nat.mod_lt _ hk1⟩
    have hne : blockVert k n j r₀ ≠ blockVert k n j' r₀ := by
      intro heq
      have hp := congrArg (vertPart hk1) heq
      simp only [vertPart_blockVert] at hp
      have hval := congrArg Fin.val hp
      dsimp only [j'] at hval
      by_cases hlt : j.val + 1 < k
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · have hjk : j.val + 1 = k := by omega
        rw [hjk, Nat.mod_self] at hval; omega
    have hmem1 : blockVert k n j r₀ ∈ S := by
      rw [hSeq]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    have hmem2 : blockVert k n j' r₀ ∈ S := by
      rw [hSeq]; exact Finset.mem_image.mpr ⟨j', Finset.mem_univ _, rfl⟩
    have htrue := hclq _ hmem1 _ hmem2 hne
    rw [gipToKCliqueGraph_cycle_edge hk y j r₀] at htrue
    exact htrue

/-- **Exact `GIP_{n, k}`-to-`k`-Clique-Parity reduction (`parityKClique_gipToKCliqueGraph`):**
for every `k ≥ 3`, `parityKClique (k * n) k (gipToKCliqueGraph hk y) = gip k n y`. -/
theorem parityKClique_gipToKCliqueGraph {k n : Nat} (hk : 3 ≤ k) (y : Fin k → Fin n → Bool) :
    parityKClique (k * n) k (gipToKCliqueGraph hk y) = gip k n y := by
  rw [parityKClique, cliqueCount_gipToKCliqueGraph hk y, gip_eq_decide_odd]

/-- **HG91 Theorem 2 (Log-Size `k`-Clique-Parity Lower Bound, `hg91_thm2_parityKClique_lb`):**
for every `k = m + 1 ≥ 3`, every normalized `MAJ ∘ SYM ∘ ARB_{k-1}` circuit over `UndirEdge (k * n)`
computing `parityKClique (k * n) k` satisfies `n / 2 ^ m ≤ 2 ^ m * ((m + 2) * (Nat.log 2 C.size + 1) + 2)`. -/
theorem hg91_thm2_parityKClique_lb {m n : Nat} (hm : 2 ≤ m)
    (C : HG91Depth3Circuit (UndirEdge ((m + 1) * n)))
    (hmaj : C.IsNormalizedMajTop) (hfan : C.BottomFaninLe m)
    (hC : C.Computes (parityKClique ((m + 1) * n) (m + 1))) :
    n / 2 ^ m ≤ 2 ^ m * ((m + 2) * (Nat.log 2 C.size + 1) + 2) := by
  have hk : 3 ≤ m + 1 := by omega
  let C' := pullbackHG91Circuit (gipCliqueProj (n := n) hk) C
  obtain ⟨heval, hsize, _, hmt, hbf⟩ := pullbackHG91Circuit_spec (gipCliqueProj (n := n) hk) C
  rw [← hsize]
  refine hg91_maj_sym_arb_gip_lb (by omega) C' (hmt hmaj) (hbf m hfan) fun y => ?_
  rw [heval, hC, ← gipToKCliqueGraph, parityKClique_gipToKCliqueGraph hk y]

/-- **HG91 Theorem 2 (Exponential `k`-Clique-Parity Lower Bound, `hg91_thm2_parityKClique_exp_lb`):**
for every `k = m + 1 ≥ 3` and `4 * (k + 1) * 4 ^ (k - 1) ≤ n`, every normalized
`MAJ ∘ SYM ∘ ARB_{k-1}` circuit computing `parityKClique (k * n) k` has size at least
`2 ^ (n / (k * 4 ^ k))`. -/
theorem hg91_thm2_parityKClique_exp_lb {m n : Nat} (hm : 2 ≤ m)
    (hn : 4 * (m + 2) * 4 ^ m ≤ n)
    (C : HG91Depth3Circuit (UndirEdge ((m + 1) * n)))
    (hmaj : C.IsNormalizedMajTop) (hfan : C.BottomFaninLe m)
    (hC : C.Computes (parityKClique ((m + 1) * n) (m + 1))) :
    2 ^ (n / ((m + 1) * 4 ^ (m + 1))) ≤ C.size := by
  have hk : 3 ≤ m + 1 := by omega
  let C' := pullbackHG91Circuit (gipCliqueProj (n := n) hk) C
  obtain ⟨heval, hsize, _, hmt, hbf⟩ := pullbackHG91Circuit_spec (gipCliqueProj (n := n) hk) C
  rw [← hsize]
  refine hg91_thm1_gip_exp_lb (by omega) hn C' (hmt hmaj) (hbf m hfan) fun y => ?_
  rw [heval, hC, ← gipToKCliqueGraph, parityKClique_gipToKCliqueGraph hk y]

/-- **Triangle-Parity Exponential Lower Bound (`hg91_parityTriangles_exp_lb`):** for every
`n ≥ 256`, every normalized `MAJ ∘ SYM ∘ ARB_2` circuit over `UndirEdge (3 * n)` computing the
parity of triangles satisfies `2 ^ (n / 192) ≤ C.size`. -/
theorem hg91_parityTriangles_exp_lb {n : Nat} (hn : 256 ≤ n)
    (C : HG91Depth3Circuit (UndirEdge (3 * n)))
    (hmaj : C.IsNormalizedMajTop) (hfan : C.BottomFaninLe 2)
    (hC : C.Computes (parityKClique (3 * n) 3)) :
    2 ^ (n / 192) ≤ C.size :=
  hg91_thm2_parityKClique_exp_lb (m := 2) (le_refl 2) (by omega) C hmaj hfan hC

/-- Explicit bottom `AND` gate of fan-in `C(k, 2)` testing whether `S : Finset (Fin N)` is a
clique in `G : UGraph N`. -/
noncomputable def cliqueAndGate {N : Nat} (S : Finset (Fin N)) : AndGate (UndirEdge N) :=
  (cliqueEdges S).toList.map fun e => ⟨e, true⟩

/-- `cliqueAndGate S` evaluates to `true` on `G` iff `S` is a clique in `G`. -/
theorem cliqueAndGate_eval {N : Nat} (S : Finset (Fin N)) (G : UGraph N) :
    (cliqueAndGate S).eval G = true ↔ isUndirClique G S := by
  rw [AndGate.eval_eq_true_iff]
  unfold cliqueAndGate isUndirClique
  simp only [List.mem_map, Finset.mem_toList, mem_cliqueEdges, forall_exists_index, and_imp]
  constructor
  · intro h u hu v hv huv
    have hmem : (mkUndirEdge u v huv).val.1 ∈ S ∧ (mkUndirEdge u v huv).val.2 ∈ S := by
      unfold mkUndirEdge
      split_ifs <;> exact ⟨‹_›, ‹_›⟩
    exact h _ (mkUndirEdge u v huv) hmem.1 hmem.2 rfl
  · intro h _ e he1 he2 rfl
    have := h e.val.1 he1 e.val.2 he2 (ne_of_lt e.property)
    simpa using this

/-- `cliqueAndGate S` has fan-in equal to `S.card.choose 2`. -/
theorem cliqueAndGate_length {N : Nat} (S : Finset (Fin N)) :
    (cliqueAndGate S).length = S.card.choose 2 := by
  unfold cliqueAndGate
  rw [List.length_map, Finset.length_toList, card_cliqueEdges]

/-- **Upper bound for `parityKClique N k` at bottom fan-in `C(k, 2)` (`parityKClique_upper_bound`):**
there exists a `MAJ ∘ SYM ∘ AND_{C(k, 2)}` circuit of size `Nat.choose N k + 1` computing
`parityKClique N k`. For `k = 3`, Triangle Parity has `O(N^3)` size at fan-in `3` versus
`2 ^ (N / 576)` size at fan-in `2`. -/
theorem parityKClique_upper_bound (N k : Nat) :
    ∃ C : Depth3Circuit (UndirEdge N),
      C.BottomFaninLe (k.choose 2) ∧ C.IsMajTop ∧ 0 ≤ C.θ ∧ C.θ ≤ C.s + 1 ∧
      C.size = N.choose k + 1 ∧ C.Computes (parityKClique N k) := by
  classical
  let Ks := (Finset.univ : Finset (Fin N)).powersetCard k
  have hcard : Ks.card = N.choose k := by
    simp [Ks, Finset.card_powersetCard]
  let eqv : Fin (N.choose k) ≃ {S : Finset (Fin N) // S ∈ Ks} :=
    (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  let C : Depth3Circuit (UndirEdge N) :=
    { s := 1
      mid := fun _ =>
        { fanin := N.choose k
          ands := fun i => cliqueAndGate (eqv i).val
          φ := fun c => decide (c % 2 = 1) }
      wt := fun _ => 1
      θ := 1 }
  refine ⟨C, ?_, fun _ => rfl, show (0 : Int) ≤ 1 by decide,
    show (1 : Int) ≤ (1 : Nat) + 1 by decide, ?_, ?_⟩
  · intro _ i
    have hS : (eqv i).val.card = k := (Finset.mem_powersetCard.mp (eqv i).property).2
    rw [show ((C.mid _).ands i).length = (cliqueAndGate (eqv i).val).length from rfl,
      cliqueAndGate_length, hS]
  · show 1 + ∑ _j : Fin 1, N.choose k = N.choose k + 1
    simp [Nat.add_comm]
  · intro G
    have hcnt : (C.mid ⟨0, Nat.zero_lt_one⟩).count G = cliqueCount N k G := by
      unfold MidGate.count cliqueCount
      refine Finset.card_bij (fun i _ => (eqv i).val) ?_ ?_ ?_
      · intro i hi
        have hev := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_filter]
        exact ⟨(eqv i).property, (cliqueAndGate_eval _ G).mp hev⟩
      · intro i₁ _ i₂ _ heq
        exact eqv.injective (Subtype.ext heq)
      · intro S hS
        rw [Finset.mem_filter] at hS
        refine ⟨eqv.symm ⟨S, hS.1⟩, ?_, by simp⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        show (cliqueAndGate (eqv (eqv.symm ⟨S, hS.1⟩)).val).eval G = true
        rw [Equiv.apply_symm_apply, cliqueAndGate_eval]
        exact hS.2
    show decide ((1 : Int) ≤ ∑ _j : Fin 1, (1 : Int) * boolInt ((C.mid ⟨0, Nat.zero_lt_one⟩).eval G)) =
      parityKClique N k G
    simp only [Fin.sum_univ_one, one_mul, MidGate.eval, hcnt, parityKClique]
    change decide ((1 : Int) ≤ boolInt (decide (cliqueCount N k G % 2 = 1))) =
      decide (cliqueCount N k G % 2 = 1)
    cases h : decide (cliqueCount N k G % 2 = 1) <;> simp [boolInt]

/-- A `k`-partite `k`-uniform hypergraph on `k` parts of size `n`: a finite set of `k`-tuples
choosing one vertex per part. -/
abbrev KPartiteHypergraph (k n : Nat) := Finset (Fin k → Fin n)

/-- Parity of fully-active hyperedges in a `k`-partite hypergraph `H` under vertex activation
assignment `a : Fin k × Fin n → Bool`. -/
def parityKPartiteHypergraph {k n : Nat} (H : KPartiteHypergraph k n)
    (a : Fin k × Fin n → Bool) : Bool :=
  decide ((H.filter fun e => ∀ j : Fin k, a (j, e j) = true).card % 2 = 1)

/-- The canonical `n`-matching `k`-partite hypergraph: `n` vertex-disjoint hyperedges
`e_r = (r, r, ..., r)` for `r : Fin n`. -/
def matchingHypergraph (k n : Nat) : KPartiteHypergraph k n :=
  Finset.univ.image fun r : Fin n => fun _ : Fin k => r

/-- On `matchingHypergraph k n` (`k ≥ 1`), `parityKPartiteHypergraph` equals `GIP_{n, k}`. -/
theorem parityKPartiteHypergraph_matching_eq_gip {k n : Nat} (hk : 1 ≤ k)
    (y : Fin k → Fin n → Bool) :
    parityKPartiteHypergraph (matchingHypergraph k n) (nofAssign y) = gip k n y := by
  rw [parityKPartiteHypergraph, gip_eq_decide_odd]
  apply congrArg (fun c : Nat => decide (c % 2 = 1))
  unfold gipCount matchingHypergraph
  symm
  refine Finset.card_bij (fun r _ => fun _ : Fin k => r) ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_filter] at hr ⊢
    exact ⟨Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩, fun j => hr.2 j⟩
  · intro r₁ _ r₂ _ heq
    exact congrFun heq ⟨0, hk⟩
  · intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he.1
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2⟩, rfl⟩

/-- **HG91 Theorem 2 for `k`-Partite Hypergraph Parity (`hg91_thm2_kPartiteHypergraph_exp_lb`):**
for **all** `k = m + 1 ≥ 2` (including `k = 2`) and `4 * (k + 1) * 4 ^ (k - 1) ≤ n`, every
normalized `MAJ ∘ SYM ∘ ARB_{k-1}` circuit computing `parityKPartiteHypergraph (matchingHypergraph k n)`
has size at least `2 ^ (n / (k * 4 ^ k))`. -/
theorem hg91_thm2_kPartiteHypergraph_exp_lb {m n : Nat} (hm : 1 ≤ m)
    (hn : 4 * (m + 2) * 4 ^ m ≤ n)
    (C : HG91Depth3Circuit (Fin (m + 1) × Fin n))
    (hmaj : C.IsNormalizedMajTop) (hfan : C.BottomFaninLe m)
    (hC : C.Computes (parityKPartiteHypergraph (matchingHypergraph (m + 1) n))) :
    2 ^ (n / ((m + 1) * 4 ^ (m + 1))) ≤ C.size :=
  hg91_thm1_gip_exp_lb hm hn C hmaj hfan fun y => by
    rw [hC (nofAssign y), parityKPartiteHypergraph_matching_eq_gip (Nat.succ_pos m) y]

/-! ## Section 4: Theorem 3 — Sharp Exponential Depth-3 Bottom-Fan-In Hierarchy -/

/-- **HG91 Theorem 3 (Sharp Fan-In `k` vs. `k - 1` Separation,
`hg91_thm3_gip_sharp_fanin_separation`):** for every `k = m + 1 ≥ 2` and
`4 * (k + 1) * 4 ^ (k - 1) ≤ n`, `GIP_{n, k}` is computed by:
- a `MAJ ∘ SYM ∘ AND_k` circuit of linear size `n + 1`, and
- a `THR_{±1} ∘ MAJ ∘ AND_k` circuit of quadratic size `n + n ^ 2` and top weight `2 n + 1`,
while **every** normalized `MAJ ∘ SYM ∘ ARB_{k-1}` circuit computing `GIP_{n, k}` requires
exponential size at least `2 ^ (n / (k * 4 ^ k))`. -/
theorem hg91_thm3_gip_sharp_fanin_separation {m n : Nat} (hm : 1 ≤ m)
    (hn : 4 * (m + 2) * 4 ^ m ≤ n) :
    ((gipSymCircuit (m + 1) n).BottomFaninLe (m + 1) ∧
      (gipSymCircuit (m + 1) n).IsMajTop ∧
      (gipSymCircuit (m + 1) n).size = n + 1 ∧
      ∀ y, (gipSymCircuit (m + 1) n).eval (nofAssign y) = gip (m + 1) n y) ∧
    ((gipMajCircuit (m + 1) n).BottomFaninLe (m + 1) ∧
      (∀ t, ((gipMajCircuit (m + 1) n).mid t).IsMaj) ∧
      (gipMajCircuit (m + 1) n).size = n + n * n ∧
      (gipMajCircuit (m + 1) n).topWeight = 2 * n + 1 ∧
      ∀ y, (gipMajCircuit (m + 1) n).eval (nofAssign y) = gip (m + 1) n y) ∧
    (∀ C : HG91Depth3Circuit (Fin (m + 1) × Fin n),
      C.IsNormalizedMajTop → C.BottomFaninLe m →
      (∀ y, C.eval (nofAssign y) = gip (m + 1) n y) →
        2 ^ (n / ((m + 1) * 4 ^ (m + 1))) ≤ C.size) :=
  ⟨⟨(gipSymCircuit_shape (m + 1) n).1, (gipSymCircuit_shape (m + 1) n).2.1,
      (gipSymCircuit_shape (m + 1) n).2.2.1, gipSymCircuit_computes (m + 1) n⟩,
   ⟨(gipMajCircuit_shape (m + 1) n).1, (gipMajCircuit_shape (m + 1) n).2.1,
      (gipMajCircuit_shape (m + 1) n).2.2.1, (gipMajCircuit_shape (m + 1) n).2.2.2,
      gipMajCircuit_computes (m + 1) n⟩,
   fun C hmaj hfan hC => hg91_thm1_gip_exp_lb hm hn C hmaj hfan hC⟩

/-- Elementary exponential-beats-polynomial helper: for every `d` and `c`, `c * t ^ d < 2 ^ t` for
all sufficiently large `t`. -/
private theorem mul_pow_lt_two_pow_hg :
    ∀ (d c : Nat), ∃ T : Nat, ∀ t : Nat, T ≤ t → c * t ^ d < 2 ^ t := by
  intro d
  induction d with
  | zero =>
      intro c
      refine ⟨c + 1, fun t ht => ?_⟩
      simp only [Nat.pow_zero, Nat.mul_one]
      exact lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  | succ d ih =>
      intro c
      obtain ⟨T₁, hT₁⟩ := ih (c * 3 ^ (d + 1))
      refine ⟨2 * max T₁ 1, fun t ht => ?_⟩
      let s := t / 2
      have hsT : T₁ ≤ s := by omega
      have ht_le : t ≤ 3 * s := by omega
      have h2s_le : 2 * s ≤ t := by omega
      have h1 : c * 3 ^ (d + 1) * s ^ d < 2 ^ s := hT₁ s hsT
      have h2 : s < 2 ^ s := Nat.lt_two_pow_self
      calc c * t ^ (d + 1) ≤ c * (3 * s) ^ (d + 1) :=
            Nat.mul_le_mul_left c (Nat.pow_le_pow_left ht_le _)
        _ = (c * 3 ^ (d + 1) * s ^ d) * s := by
            rw [Nat.mul_pow, Nat.pow_succ s d]; ring
        _ < 2 ^ s * 2 ^ s := Nat.mul_lt_mul'' h1 h2
        _ = 2 ^ (2 * s) := by rw [← Nat.pow_add, Nat.two_mul]
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) h2s_le

/-- **Strict Asymptotic Bottom-Fan-In Hierarchy (`hg91_thm3_bottom_fanin_strict_hierarchy`):**
for every constant `k = m + 1 ≥ 2` and every polynomial ceiling `A * ((m + 1) * n + 2) ^ d`,
there exists `n₀` such that for all `n ≥ n₀`, `GIP_{n, k}` has a `MAJ ∘ SYM ∘ AND_k` circuit of
size `n + 1`, whereas every normalized `MAJ ∘ SYM ∘ ARB_{k-1}` circuit computing `GIP_{n, k}`
strictly exceeds `A * ((m + 1) * n + 2) ^ d` in size. -/
theorem hg91_thm3_bottom_fanin_strict_hierarchy {m : Nat} (hm : 1 ≤ m) (A d : Nat) :
    ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
      ((gipSymCircuit (m + 1) n).BottomFaninLe (m + 1) ∧
        (gipSymCircuit (m + 1) n).IsMajTop ∧
        (gipSymCircuit (m + 1) n).size = n + 1 ∧
        ∀ y, (gipSymCircuit (m + 1) n).eval (nofAssign y) = gip (m + 1) n y) ∧
      ∀ C : HG91Depth3Circuit (Fin (m + 1) × Fin n),
        C.IsNormalizedMajTop → C.BottomFaninLe m →
        (∀ y, C.eval (nofAssign y) = gip (m + 1) n y) →
          A * ((m + 1) * n + 2) ^ d < C.size := by
  let D := (m + 1) * 4 ^ (m + 1)
  have hDpos : 0 < D := Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  let B := (m + 1) * (2 * D) + 2
  obtain ⟨T, hT⟩ := mul_pow_lt_two_pow_hg d (A * B ^ d)
  let n₀ := max (4 * (m + 2) * 4 ^ m) (max T 1 * D)
  refine ⟨n₀, fun n hn => ?_⟩
  have h4 : 4 * (m + 2) * 4 ^ m ≤ n := (le_max_left _ _).trans hn
  have hnTD : max T 1 * D ≤ n := (le_max_right _ _).trans hn
  refine ⟨⟨(gipSymCircuit_shape (m + 1) n).1, (gipSymCircuit_shape (m + 1) n).2.1,
      (gipSymCircuit_shape (m + 1) n).2.2.1, gipSymCircuit_computes (m + 1) n⟩,
    fun C hmaj hfan hC => ?_⟩
  have hlb := hg91_thm1_gip_exp_lb hm h4 C hmaj hfan hC
  set q := n / D
  have hqT : T ≤ q := by
    have hqge : max T 1 ≤ q := (Nat.le_div_iff_mul_le hDpos).mpr hnTD
    exact (le_max_left T 1).trans hqge
  have hq1 : 1 ≤ q := by
    have hqge : max T 1 ≤ q := (Nat.le_div_iff_mul_le hDpos).mpr hnTD
    exact (le_max_right T 1).trans hqge
  have hn_le : n ≤ 2 * D * q := by
    have hmod : n < D * (q + 1) := by
      have h1 := Nat.div_add_mod n D
      have h2 := Nat.mod_lt n hDpos
      have h3 : D * (q + 1) = D * q + D := by ring
      dsimp only [q] at h3 ⊢
      omega
    have : D * (q + 1) ≤ 2 * D * q := by nlinarith
    omega
  have hlin : (m + 1) * n + 2 ≤ B * q := by
    have h1 : (m + 1) * n ≤ (m + 1) * (2 * D * q) := Nat.mul_le_mul_left _ hn_le
    have h2 : 2 ≤ 2 * q := by omega
    dsimp only [B]
    nlinarith
  have hpoly : A * ((m + 1) * n + 2) ^ d < 2 ^ q := by
    calc A * ((m + 1) * n + 2) ^ d ≤ A * (B * q) ^ d :=
          Nat.mul_le_mul_left A (Nat.pow_le_pow_left hlin d)
      _ = A * B ^ d * q ^ d := by rw [Nat.mul_pow]; ring
      _ < 2 ^ q := hT q hqT
  exact lt_of_lt_of_le hpoly hlb

/-- **Super-Constant Bottom-Fan-In Separation (`hg91_thm3_superconstant_fanin_separation`):**
for every `m ≥ 5` with `n = 2 ^ (4 * m)` and `k = m + 1`, `GIP_{n, k}` has a `MAJ ∘ SYM ∘ AND_k`
circuit of linear size `n + 1`, whereas every normalized `MAJ ∘ SYM ∘ ARB_{k-1}` circuit computing
`GIP_{n, k}` has strongly exponential size at least `2 ^ (2 ^ m)`. -/
theorem hg91_thm3_superconstant_fanin_separation {m : Nat} (hm : 5 ≤ m) :
    ((gipSymCircuit (m + 1) (2 ^ (4 * m))).BottomFaninLe (m + 1) ∧
      (gipSymCircuit (m + 1) (2 ^ (4 * m))).size = 2 ^ (4 * m) + 1 ∧
      ∀ y, (gipSymCircuit (m + 1) (2 ^ (4 * m))).eval (nofAssign y) =
        gip (m + 1) (2 ^ (4 * m)) y) ∧
    (∀ C : HG91Depth3Circuit (Fin (m + 1) × Fin (2 ^ (4 * m))),
      C.IsNormalizedMajTop → C.BottomFaninLe m →
      (∀ y, C.eval (nofAssign y) = gip (m + 1) (2 ^ (4 * m)) y) →
        2 ^ (2 ^ m) ≤ C.size) := by
  refine ⟨⟨(gipSymCircuit_shape (m + 1) _).1, (gipSymCircuit_shape (m + 1) _).2.2.1,
      gipSymCircuit_computes (m + 1) _⟩, fun C hmaj hfan hC => ?_⟩
  simpa using hg91_thm1_growing_k_exp_lb (r := 4) (by omega) hm C hmaj hfan hC

end PNP.HG91NOFAndCliqueThresholdLB
