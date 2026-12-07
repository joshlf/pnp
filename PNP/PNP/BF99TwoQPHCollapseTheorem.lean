/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BF99TwoQEasyHardStringAdviceCore

/-!
# Flagship Bounded-Query PH Collapse Theorems, Black-Box Lower Bounds, and `decide` Witnesses

This module assembles the flagship theorems of Harry Buhrman and Lance Fortnow, *"Two Queries"*,
*Journal of Computer and System Sciences* **59**(2):182–194 (October 1999),
`doi:10.1006/jcss.1999.1647` (alongside Kadin 1988, Yap 1983, and Hemaspaandra–Hemaspaandra–Hempel
1997), together with unconditional black-box query separations and kernel-checked `decide`
witnesses:

1. **Flagship Theorem 1 — Level-1 Query Collapse (`Section 1`):**
   - `bf99_level1_parallel2_collapse_to_sigma3`:
     `P^{NP[1]} = P^{NP_{||}[2]} → DP = co-DP ∧ BH = DP ∧ co-NP ⊆ NP/poly ∧`
     `NP ⊆ co-NP/poly ∧ Σ_3^P = Π_3^P ∧ PH = Σ_3^P`.
   - `bf99_level1_query_collapse_to_sigma3`:
     `P^{NP[1]} = P^{NP[2]} → P^{NP[1]} = P^{NP_{||}[2]} ∧ DP = co-DP ∧ BH = DP ∧ co-NP ⊆ NP/poly ∧ PH = Σ_3^P`.
2. **Flagship Theorem 2 — Level-`k` (`k ≥ 2`) Collapse & Crown Jewel `k = 2` (`Section 2`):**
   - `bf99_levelk_parallel2_collapse` & `bf99_levelk_two_query_collapse`:
     for every `k ≥ 2`, `P^{Σ_k^P[1]} = P^{Σ_k^P_{||}[2]}` (and hence `P^{Σ_k^P[1]} = P^{Σ_k^P[2]}`)
     implies `Σ_k^P = Π_k^P`, `∀ m ≥ k, Σ_m^P = Π_m^P = Σ_k^P`, `PH = Σ_k^P`, and
     `DP(Σ_k^P) = co-DP(Σ_k^P)`.
   - `bf99_level2_parallel2_collapse_to_sigma2` & `bf99_level2_two_query_collapse_to_sigma2`:
     explicit `k = 2` instantiation `P^{Σ_2^P[1]} = P^{Σ_2^P[2]} → Σ_2^P = Π_2^P ∧ PH = Σ_2^P`.
3. **Flagship Theorem 3 — Unconditional Black-Box Query Lower Bounds (`Section 3`):**
   - Concrete black-box adaptive trees `BlackBoxAdaptive α k` and parallel machines
     `BlackBoxParallel α k`,
   - `oracle_sep_1_vs_2_queries`: NO 1-query black-box oracle machine can compute
     `AND_NOT(O, x, y) := O x && !O y` for distinct `x ≠ y`, whereas 2 parallel queries suffice,
   - `oracle_sep_2_parallel_vs_3_adaptive` & `oracle_sep_3_parallel_vs_3_adaptive`:
     pointer-chasing `ptrChase3` on `Fin 7` is decided by a 3-query adaptive tree (`ptrChase3Tree`)
     but cannot be decided by any 2-query (or even 3-query) parallel machine.
4. **Kernel-Checked `decide` Witnesses (`Section 4`):**
   Exhaustive kernel-checked `decide` witnesses verifying the 1-query
   `AND_NOT` impossibility, the 2-parallel `ptrChase3` impossibility, and both halves (hard-string
   case and no-hard-string case) of the Easy/Hard String Dichotomy on finite `n = 3` (`Fin 8`)
   `SAT_2` / `co-SAT_2` reductions.
-/

set_option autoImplicit false

namespace PNP.BF99

open PNP.HeytingRefutationLattice (Word)

/-! ## Section 1: Flagship Theorem 1 — Level-1 Query Collapse (`P^{NP[1]} = P^{NP[2]} → PH = Σ_3^P`) -/

/-- **Flagship Theorem 1a (`bf99_level1_parallel2_collapse_to_sigma3`):**
If `P^{NP[1]} = P^{NP_{||}[2]}`, then `DP = co-DP`, the Boolean Hierarchy collapses to `DP`,
`co-NP ⊆ NP/poly` and `NP ⊆ co-NP/poly`, and the Polynomial Hierarchy collapses to `Σ_3^P`. -/
theorem bf99_level1_parallel2_collapse_to_sigma3
    (h : ∀ L : Word → Bool, InPQueryClass 1 InNP L ↔ InPParallelQueryClass 2 InNP L) :
    (∀ L : Word → Bool, InDP L ↔ InCoDP L) ∧
    ((∀ k : Nat, 2 ≤ k → ∀ L : Word → Bool, InBH k L ↔ InDP L) ∧
      (∀ L : Word → Bool, InBHUnion L ↔ InDP L)) ∧
    ((∀ L : Word → Bool, InCoNP L → InNPAdvice L) ∧
      (∀ L : Word → Bool, InNP L → InCoNPAdvice L)) ∧
    ((∀ m : Nat, 3 ≤ m → ∀ L : Word → Bool,
        (InSigmaP m L ↔ InSigmaP 3 L) ∧ (InPiP m L ↔ InSigmaP 3 L)) ∧
      (∀ L : Word → Bool, InPH L ↔ InSigmaP 3 L)) := by
  have hdp : ∀ L : Word → Bool, InDP L ↔ InCoDP L :=
    query1_eq_parallel2_imp_dp_eq_codp_over h
  have hbh := dp_eq_codp_implies_bh_collapse hdp
  have hadv := dp_eq_codp_implies_conp_in_np_poly hdp
  have hph := conp_in_np_poly_implies_ph_sigma3 hadv.1
  exact ⟨hdp, hbh, hadv, hph⟩

/-- **Flagship Theorem 1b (`bf99_level1_query_collapse_to_sigma3`):**
If `P^{NP[1]} = P^{NP[2]}`, then `P^{NP[1]} = P^{NP_{||}[2]}`, `DP = co-DP`, `BH = DP`,
`co-NP ⊆ NP/poly`, `NP ⊆ co-NP/poly`, `Σ_3^P = Π_3^P`, and `PH = Σ_3^P`. -/
theorem bf99_level1_query_collapse_to_sigma3
    (h : ∀ L : Word → Bool, InPQueryClass 1 InNP L ↔ InPQueryClass 2 InNP L) :
    (∀ L : Word → Bool, InPQueryClass 1 InNP L ↔ InPParallelQueryClass 2 InNP L) ∧
    (∀ L : Word → Bool, InDP L ↔ InCoDP L) ∧
    ((∀ k : Nat, 2 ≤ k → ∀ L : Word → Bool, InBH k L ↔ InDP L) ∧
      (∀ L : Word → Bool, InBHUnion L ↔ InDP L)) ∧
    ((∀ L : Word → Bool, InCoNP L → InNPAdvice L) ∧
      (∀ L : Word → Bool, InNP L → InCoNPAdvice L)) ∧
    ((∀ m : Nat, 3 ≤ m → ∀ L : Word → Bool,
        (InSigmaP m L ↔ InSigmaP 3 L) ∧ (InPiP m L ↔ InSigmaP 3 L)) ∧
      (∀ L : Word → Bool, InPH L ↔ InSigmaP 3 L)) := by
  have hpar := (adaptive1_eq_adaptive2_imp_dp_eq_codp h).1
  exact ⟨hpar, bf99_level1_parallel2_collapse_to_sigma3 hpar⟩

/-! ## Section 2: Flagship Theorem 2 — Level-`k` (`k ≥ 2`) Collapse (`P^{Σ_k^P[1]} = P^{Σ_k^P[2]} → PH = Σ_k^P`) -/

/-- **Flagship Theorem 2a (`bf99_levelk_parallel2_collapse`):**
For every `k ≥ 2`, if `P^{Σ_k^P[1]} = P^{Σ_k^P_{||}[2]}`, then `Σ_k^P = Π_k^P`,
`DP(Σ_k^P) = co-DP(Σ_k^P)`, every higher level `m ≥ k` collapses to `Σ_k^P`, and `PH = Σ_k^P`. -/
theorem bf99_levelk_parallel2_collapse {k : Nat} (hk : 2 ≤ k)
    (h : ∀ L : Word → Bool,
      InPQueryClass 1 (InSigmaP k) L ↔ InPParallelQueryClass 2 (InSigmaP k) L) :
    (∀ L : Word → Bool, InPiP k L ↔ InSigmaP k L) ∧
    (∀ L : Word → Bool, InDP_over (InSigmaP k) L ↔ InCoDP_over (InSigmaP k) L) ∧
    (∀ m : Nat, k ≤ m → ∀ L : Word → Bool,
      (InSigmaP m L ↔ InSigmaP k L) ∧ (InPiP m L ↔ InSigmaP k L)) ∧
    (∀ L : Word → Bool, InPH L ↔ InSigmaP k L) := by
  have hpi_sub : ∀ L : Word → Bool, InPiP k L → InSigmaP k L :=
    levelk_parallel2_collapse_pi_to_sigma hk h
  have hph := ph_upward_collapse (by omega) hpi_sub
  have hdp := query1_eq_parallel2_imp_dp_eq_codp_over h
  exact ⟨fun L => (hph.1 k le_rfl L).2, hdp, hph.1, hph.2⟩

/-- **Flagship Theorem 2b (`bf99_levelk_two_query_collapse`):**
For every `k ≥ 2`, if `P^{Σ_k^P[1]} = P^{Σ_k^P[2]}`, then `Σ_k^P = Π_k^P`,
`DP(Σ_k^P) = co-DP(Σ_k^P)`, every level `m ≥ k` collapses to `Σ_k^P`, and `PH = Σ_k^P`. -/
theorem bf99_levelk_two_query_collapse {k : Nat} (hk : 2 ≤ k)
    (h : ∀ L : Word → Bool, InPQueryClass 1 (InSigmaP k) L ↔ InPQueryClass 2 (InSigmaP k) L) :
    (∀ L : Word → Bool, InPiP k L ↔ InSigmaP k L) ∧
    (∀ L : Word → Bool, InDP_over (InSigmaP k) L ↔ InCoDP_over (InSigmaP k) L) ∧
    (∀ m : Nat, k ≤ m → ∀ L : Word → Bool,
      (InSigmaP m L ↔ InSigmaP k L) ∧ (InPiP m L ↔ InSigmaP k L)) ∧
    (∀ L : Word → Bool, InPH L ↔ InSigmaP k L) :=
  bf99_levelk_parallel2_collapse hk (adaptive1_eq_adaptive2_imp_parallel2_and_dp_over h).1

/-- **Buhrman–Fortnow (1999) Crown Jewel — Parallel `k = 2` (`bf99_level2_parallel2_collapse_to_sigma2`):**
`P^{Σ_2^P[1]} = P^{Σ_2^P_{||}[2]} → Σ_2^P = Π_2^P ∧ PH = Σ_2^P`. -/
theorem bf99_level2_parallel2_collapse_to_sigma2
    (h : ∀ L : Word → Bool,
      InPQueryClass 1 (InSigmaP 2) L ↔ InPParallelQueryClass 2 (InSigmaP 2) L) :
    (∀ L : Word → Bool, InPiP 2 L ↔ InSigmaP 2 L) ∧
    (∀ m : Nat, 2 ≤ m → ∀ L : Word → Bool,
      (InSigmaP m L ↔ InSigmaP 2 L) ∧ (InPiP m L ↔ InSigmaP 2 L)) ∧
    (∀ L : Word → Bool, InPH L ↔ InSigmaP 2 L) := by
  have hcol := bf99_levelk_parallel2_collapse (k := 2) le_rfl h
  exact ⟨hcol.1, hcol.2.2.1, hcol.2.2.2⟩

/-- **Buhrman–Fortnow (1999) Crown Jewel — Adaptive `k = 2` (`bf99_level2_two_query_collapse_to_sigma2`):**
`P^{Σ_2^P[1]} = P^{Σ_2^P[2]} → Σ_2^P = Π_2^P ∧ PH = Σ_2^P`. -/
theorem bf99_level2_two_query_collapse_to_sigma2
    (h : ∀ L : Word → Bool, InPQueryClass 1 (InSigmaP 2) L ↔ InPQueryClass 2 (InSigmaP 2) L) :
    (∀ L : Word → Bool, InPiP 2 L ↔ InSigmaP 2 L) ∧
    (∀ m : Nat, 2 ≤ m → ∀ L : Word → Bool,
      (InSigmaP m L ↔ InSigmaP 2 L) ∧ (InPiP m L ↔ InSigmaP 2 L)) ∧
    (∀ L : Word → Bool, InPH L ↔ InSigmaP 2 L) := by
  have hcol := bf99_levelk_two_query_collapse (k := 2) le_rfl h
  exact ⟨hcol.1, hcol.2.2.1, hcol.2.2.2⟩

/-! ## Section 3: Unconditional Black-Box Query Lower Bounds (`1` vs `2` and `2`-Parallel vs `3`-Adaptive) -/

/-- Black-box adaptive oracle decision tree of depth `k` over query domain `α`. -/
inductive BlackBoxAdaptive (α : Type) : Nat → Type
  | leaf (b : Bool) : BlackBoxAdaptive α 0
  | query {k : Nat} (q : α) (onFalse onTrue : BlackBoxAdaptive α k) : BlackBoxAdaptive α (k + 1)

/-- Evaluates a `BlackBoxAdaptive α k` tree against an oracle `O : α → Bool`. -/
def BlackBoxAdaptive.eval {α : Type} (O : α → Bool) :
    {k : Nat} → BlackBoxAdaptive α k → Bool
  | _, .leaf b => b
  | _, .query q onFalse onTrue => if O q then onTrue.eval O else onFalse.eval O

/-- Number of leaves of a depth-`k` black-box adaptive tree: `2 ^ k`. -/
def BlackBoxAdaptive.leaves {α : Type} : {k : Nat} → BlackBoxAdaptive α k → Nat
  | _, .leaf _ => 1
  | _, .query _ onFalse onTrue => onFalse.leaves + onTrue.leaves

/-- Every depth-`k` `BlackBoxAdaptive` tree has exactly `2 ^ k` leaves. -/
theorem BlackBoxAdaptive.leaves_eq_two_pow {α : Type} :
    ∀ {k : Nat} (T : BlackBoxAdaptive α k), T.leaves = 2 ^ k
  | 0, .leaf _ => rfl
  | k + 1, .query _ onFalse onTrue => by
      simp only [leaves, leaves_eq_two_pow onFalse, leaves_eq_two_pow onTrue, Nat.pow_succ]
      omega

/-- Black-box `k`-query non-adaptive (parallel) oracle algorithm over query domain `α`. -/
structure BlackBoxParallel (α : Type) (k : Nat) where
  -- The `k` fixed non-adaptive query points.
  queries : Fin k → α
  -- Boolean post-processor applied to the `k`-bit oracle response vector.
  post : (Fin k → Bool) → Bool

/-- Evaluates a `BlackBoxParallel α k` algorithm against an oracle `O : α → Bool`. -/
def BlackBoxParallel.eval {α : Type} {k : Nat} (M : BlackBoxParallel α k) (O : α → Bool) : Bool :=
  M.post (fun i => O (M.queries i))

/-- Oracle-agreement invariance for `BlackBoxParallel`: if `O₁` and `O₂` agree on all `k`
queried points, `M.eval O₁ = M.eval O₂`. -/
theorem BlackBoxParallel.eval_eq_of_agree {α : Type} {k : Nat} (M : BlackBoxParallel α k)
    {O₁ O₂ : α → Bool} (h : ∀ i : Fin k, O₁ (M.queries i) = O₂ (M.queries i)) :
    M.eval O₁ = M.eval O₂ := by
  unfold eval
  congr 1
  exact funext h

/-- The `AND_NOT` oracle predicate `O x && !O y` on two query points `x, y : α`. -/
def andNotOracle {α : Type} (x y : α) (O : α → Bool) : Bool :=
  O x && !O y

/-- Explicit 2-query parallel algorithm computing `andNotOracle x y`. -/
def andNotParallel2 {α : Type} (x y : α) : BlackBoxParallel α 2 where
  queries := Fin.cases x (fun _ => y)
  post := fun v => v 0 && !v 1

/-- `andNotParallel2 x y` computes `andNotOracle x y` on every oracle `O`. -/
theorem andNotParallel2_eval {α : Type} (x y : α) (O : α → Bool) :
    (andNotParallel2 x y).eval O = andNotOracle x y O := rfl

/-- **Unconditional Black-Box `1`-vs-`2` Query Separation (`oracle_sep_1_vs_2_queries`):**
For any query domain `α` with distinct `x ≠ y`, `andNotOracle x y` is decided by 2 parallel
queries (`andNotParallel2`), yet NO 1-query black-box adaptive (or parallel) algorithm can
compute `andNotOracle x y` across all oracles `O : α → Bool`. -/
theorem oracle_sep_1_vs_2_queries {α : Type} [DecidableEq α] {x y : α} (hxy : x ≠ y) :
    (∃ M : BlackBoxParallel α 2, ∀ O : α → Bool, M.eval O = andNotOracle x y O) ∧
    (∀ T : BlackBoxAdaptive α 1, ∃ O : α → Bool, T.eval O ≠ andNotOracle x y O) ∧
    (∀ M : BlackBoxParallel α 1, ∃ O : α → Bool, M.eval O ≠ andNotOracle x y O) := by
  have hno_adapt : ∀ T : BlackBoxAdaptive α 1, ∃ O : α → Bool, T.eval O ≠ andNotOracle x y O := by
    intro T
    cases T with
    | query q onFalse onTrue =>
        cases onFalse with
        | leaf bF =>
            cases onTrue with
            | leaf bT =>
                by_cases hqx : q = x
                · subst hqx
                  let O₁ : α → Bool := fun z => decide (z = q)
                  let O₂ : α → Bool := fun z => decide (z = q ∨ z = y)
                  cases bT with
                  | false => exact ⟨O₁, by simp [BlackBoxAdaptive.eval, andNotOracle, O₁, hxy.symm]⟩
                  | true => exact ⟨O₂, by simp [BlackBoxAdaptive.eval, andNotOracle, O₂]⟩
                · let O₁ : α → Bool := fun _ => false
                  let O₂ : α → Bool := fun z => decide (z = x)
                  cases bF with
                  | false =>
                      exact ⟨O₂, by simp [BlackBoxAdaptive.eval, andNotOracle, O₂, hqx, hxy.symm]⟩
                  | true => exact ⟨O₁, by simp [BlackBoxAdaptive.eval, andNotOracle, O₁]⟩
  refine ⟨⟨andNotParallel2 x y, andNotParallel2_eval x y⟩, hno_adapt, fun M => ?_⟩
  let T : BlackBoxAdaptive α 1 :=
    .query (M.queries 0) (.leaf (M.post (fun _ => false))) (.leaf (M.post (fun _ => true)))
  obtain ⟨O, hO⟩ := hno_adapt T
  refine ⟨O, ?_⟩
  have hTM : T.eval O = M.eval O := by
    simp only [T, BlackBoxAdaptive.eval, BlackBoxParallel.eval]
    have hvec : (fun i : Fin 1 => O (M.queries i)) = fun _ => O (M.queries 0) := by
      funext i; fin_cases i; rfl
    rw [hvec]
    cases O (M.queries 0) <;> rfl
  rwa [← hTM]

/-- 3-adaptive-query pointer-chasing Boolean function on the 7-node complete binary tree `Fin 7`:
root `0` selects child `1` (on `false`) or `2` (on `true`), which selects leaf `3, 4, 5, 6`. -/
def ptrChase3 (O : Fin 7 → Bool) : Bool :=
  if O 0 then (if O 2 then O 6 else O 5) else (if O 1 then O 4 else O 3)

/-- Explicit depth-3 adaptive decision tree computing `ptrChase3`. -/
def ptrChase3Tree : BlackBoxAdaptive (Fin 7) 3 :=
  .query 0
    (.query 1
      (.query 3 (.leaf false) (.leaf true))
      (.query 4 (.leaf false) (.leaf true)))
    (.query 2
      (.query 5 (.leaf false) (.leaf true))
      (.query 6 (.leaf false) (.leaf true)))

/-- `ptrChase3Tree` computes `ptrChase3` identically on all oracles `O : Fin 7 → Bool`. -/
theorem ptrChase3Tree_eval (O : Fin 7 → Bool) : ptrChase3Tree.eval O = ptrChase3 O := by
  simp only [ptrChase3Tree, BlackBoxAdaptive.eval, ptrChase3]
  cases O 0 <;> cases O 1 <;> cases O 2 <;> cases O 3 <;> cases O 4 <;> cases O 5 <;>
    cases O 6 <;> rfl

/-- Routing helper: given a leaf `ℓ ∈ {3, 4, 5, 6}` and target bit `b`, constructs an oracle
`routeLeaf ℓ b : Fin 7 → Bool` whose pointer-chasing path lands at `ℓ` and outputs `b`, while
agreeing with `routeLeaf ℓ false` on every node `i ≠ ℓ`. -/
private def routeLeaf (ℓ : Fin 7) (b : Bool) (i : Fin 7) : Bool :=
  if i = ℓ then b
  else if i = 0 then decide (ℓ.val = 5 ∨ ℓ.val = 6)
  else if i = 1 then decide (ℓ.val = 4)
  else if i = 2 then decide (ℓ.val = 6)
  else false

private theorem routeLeaf_eval_leaf (ℓ : Fin 7) (hℓ : 3 ≤ ℓ.val) (b : Bool) :
    ptrChase3 (routeLeaf ℓ b) = b := by
  fin_cases ℓ
  · simp at hℓ
  · simp at hℓ
  · simp at hℓ
  · cases b <;> decide
  · cases b <;> decide
  · cases b <;> decide
  · cases b <;> decide

private theorem routeLeaf_agree_ne (ℓ : Fin 7) {i : Fin 7} (hi : i ≠ ℓ) :
    routeLeaf ℓ false i = routeLeaf ℓ true i := by
  simp [routeLeaf, hi]

/-- **Unconditional Black-Box `3`-Parallel vs `3`-Adaptive Separation (`oracle_sep_3_parallel_vs_3_adaptive`):**
For any `k ≤ 3`, NO `k`-query non-adaptive parallel algorithm on `Fin 7` can compute `ptrChase3`,
because at most `3` non-adaptive queries miss at least one of the `4` leaves `{3, 4, 5, 6}`. -/
theorem oracle_sep_le3_parallel_vs_3_adaptive {k : Nat} (hk : k ≤ 3) :
    (∃ T : BlackBoxAdaptive (Fin 7) 3, ∀ O : Fin 7 → Bool, T.eval O = ptrChase3 O) ∧
    (∀ M : BlackBoxParallel (Fin 7) k, ∃ O : Fin 7 → Bool, M.eval O ≠ ptrChase3 O) := by
  refine ⟨⟨ptrChase3Tree, ptrChase3Tree_eval⟩, fun M => ?_⟩
  let leaves : Finset (Fin 7) := {3, 4, 5, 6}
  have hleaves_card : leaves.card = 4 := by decide
  let queried : Finset (Fin 7) := Finset.univ.image M.queries
  have hq_card : queried.card ≤ 3 := by
    have h1 : queried.card ≤ k := by
      have h := Finset.card_image_le (f := M.queries) (s := Finset.univ)
      simpa only [Finset.card_univ, Fintype.card_fin] using h
    omega
  have hdiff_pos : 0 < (leaves \ queried).card := by
    have hsub := Finset.card_sdiff_add_card_inter leaves queried
    have hinter : (leaves ∩ queried).card ≤ queried.card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨ℓ, hℓ⟩ := Finset.card_pos.mp hdiff_pos
  rw [Finset.mem_sdiff] at hℓ
  have hℓ_ge : 3 ≤ ℓ.val := by
    rcases Finset.mem_insert.mp hℓ.1 with rfl | h1
    · omega
    · rcases Finset.mem_insert.mp h1 with rfl | h2
      · omega
      · rcases Finset.mem_insert.mp h2 with rfl | h3
        · omega
        · rcases Finset.mem_singleton.mp h3 with rfl
          omega
  have hnotq : ∀ i : Fin k, M.queries i ≠ ℓ := by
    intro i heq
    apply hℓ.2
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq⟩
  have hEq : M.eval (routeLeaf ℓ false) = M.eval (routeLeaf ℓ true) :=
    M.eval_eq_of_agree fun i => routeLeaf_agree_ne ℓ (hnotq i)
  have hF : ptrChase3 (routeLeaf ℓ false) = false := routeLeaf_eval_leaf ℓ hℓ_ge false
  have hT : ptrChase3 (routeLeaf ℓ true) = true := routeLeaf_eval_leaf ℓ hℓ_ge true
  cases hM : M.eval (routeLeaf ℓ false) with
  | false => exact ⟨routeLeaf ℓ true, by rw [← hEq, hM, hT]; decide⟩
  | true => exact ⟨routeLeaf ℓ false, by rw [hM, hF]; decide⟩

/-- **Unconditional Black-Box `2`-Parallel vs `3`-Adaptive Separation (`oracle_sep_2_parallel_vs_3_adaptive`):**
`ptrChase3` is computed by a 3-query adaptive tree (`2^3 = 8` leaves) and cannot be computed by
any 2-query parallel algorithm (`2^2 = 4` oracle-response vectors). -/
theorem oracle_sep_2_parallel_vs_3_adaptive :
    (∃ T : BlackBoxAdaptive (Fin 7) 3, ∀ O : Fin 7 → Bool, T.eval O = ptrChase3 O) ∧
    (∀ M : BlackBoxParallel (Fin 7) 2, ∃ O : Fin 7 → Bool, M.eval O ≠ ptrChase3 O) ∧
    ptrChase3Tree.leaves = 8 ∧ Fintype.card (Fin 2 → Bool) = 4 := by
  have h := oracle_sep_le3_parallel_vs_3_adaptive (k := 2) (by omega)
  exact ⟨h.1, h.2, by decide, by decide⟩

/-! ## Section 4: Kernel-Checked `decide` Witnesses -/

/-- **Kernel-Checked Witness 1 (`witness_1query_cannot_compute_andNot`):**
Exhaustive verification across all 1-query selectors `q : Fin 2` and all 4 Boolean post-processors
`post : Bool → Bool` that `AND_NOT(o) = o 0 && !o 1` fails on at least one of the 4 oracle
assignments `o : Fin 2 → Bool`. -/
theorem witness_1query_cannot_compute_andNot :
    ∀ (q : Fin 2) (post : Bool → Bool),
      ∃ o : Fin 2 → Bool, post (o q) ≠ (o 0 && !o 1) := by
  decide

/-- **Kernel-Checked Witness 2 (`witness_2parallel_cannot_compute_ptrChase3`):**
Exhaustive verification across all 49 pairs of parallel queries `(q₀, q₁) : Fin 7 × Fin 7` and
all 16 Boolean truth tables `post : Bool → Bool → Bool` that `ptrChase3` cannot be decided by
2 parallel queries. -/
theorem witness_2parallel_cannot_compute_ptrChase3 :
    ∀ (q₀ q₁ : Fin 7) (post : Bool → Bool → Bool),
      ∃ o : Fin 7 → Bool, post (o q₀) (o q₁) ≠ ptrChase3 o := by
  decide

/-- Finite `n = 3` (`Fin 8`) model of `UNSAT` (`{4, 5, 6, 7}` unsatisfiable, `{0, 1, 2, 3}`
satisfiable). -/
def finUnsat3 (x : Fin 8) : Bool := decide (4 ≤ x.val)

/-- Finite `n = 3` `co-DP` reduction `(U_hard, V_hard)` exhibiting a hard string (`y* = 7`) while
making `{4, 5, 6}` easy (`V_hard` certifies `y ∈ {4, 5, 6}` via `x = 0`). -/
def finHardU3 (x y : Fin 8) : Bool :=
  if y = 7 then finUnsat3 x else !( !finUnsat3 x && finUnsat3 y )

/-- Companion `V_hard` predicate for the hard-string `n = 3` witness. -/
def finHardV3 (x y : Fin 8) : Bool :=
  !finUnsat3 x && finUnsat3 y && decide (y ≠ 7)

/-- Finite `n = 3` `co-DP` reduction `(U_easy, V_easy)` where NO hard string exists (every
`y ∈ finUnsat3` has an easy witness `x = 0`). -/
def finEasyU3 (_ _ : Fin 8) : Bool := true

/-- Companion `V_easy` predicate for the no-hard-string `n = 3` witness. -/
def finEasyV3 (x y : Fin 8) : Bool :=
  !finUnsat3 x && finUnsat3 y

/-- **Kernel-Checked Witness 3a (`witness_easy_hard_dichotomy_n3_hard_case`):**
Verifies by `decide` on all `8 × 8 = 64` pairs of `Fin 8` that `(finHardU3, finHardV3)` is an
exact `co-DP` reduction of `SAT_2` (`!finUnsat3 x && finUnsat3 y`), that `y* = 7` is a genuine
hard string (`finUnsat3 7 = true` with no easy witness), and that `y* = 7` decides `finUnsat3`
across all 8 strings via `finHardU3 · 7`. -/
theorem witness_easy_hard_dichotomy_n3_hard_case :
    (∀ x y : Fin 8, (!finUnsat3 x && finUnsat3 y) = (!finHardU3 x y || finHardV3 x y)) ∧
    (finUnsat3 7 = true ∧ ∀ x : Fin 8, ¬(finUnsat3 x = false ∧ finHardV3 x 7 = true)) ∧
    (∀ x : Fin 8, finUnsat3 x = finHardU3 x 7) := by
  decide

/-- **Kernel-Checked Witness 3b (`witness_easy_hard_dichotomy_n3_no_hard_case`):**
Verifies by `decide` on all `8 × 8 = 64` pairs of `Fin 8` that `(finEasyU3, finEasyV3)` is an
exact `co-DP` reduction of `SAT_2`, that NO hard string exists at `n = 3`, and that
`finUnsat3 y` coincides with the existence of an easy witness `x : Fin 8` for every `y : Fin 8`. -/
theorem witness_easy_hard_dichotomy_n3_no_hard_case :
    (∀ x y : Fin 8, (!finUnsat3 x && finUnsat3 y) = (!finEasyU3 x y || finEasyV3 x y)) ∧
    (¬∃ y : Fin 8, finUnsat3 y = true ∧ ∀ x : Fin 8, ¬(finUnsat3 x = false ∧ finEasyV3 x y = true)) ∧
    (∀ y : Fin 8, finUnsat3 y = true ↔ ∃ x : Fin 8, finUnsat3 x = false ∧ finEasyV3 x y = true) := by
  decide

/-- **Kernel-Checked Witness 4 (`witness_query_leaf_counts`):**
Leaf-count separation between 1, 2, and 3 oracle queries. -/
theorem witness_query_leaf_counts :
    2 ^ 1 = 2 ∧ 2 ^ 2 = 4 ∧ 2 ^ 3 = 8 ∧ 2 ^ 1 < 2 ^ 2 ∧ 2 ^ 2 < 2 ^ 3 := by
  decide

end PNP.BF99
