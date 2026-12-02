/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GraphOrderingPrincipleCore

/-!
# Hella's Bijective `k`-Pebble Game, Counting Logic `C^k`, & `k`-Dimensional Weisfeiler–Leman

This module builds a fully computable finite-model-theoretic core (all definitions are computable;
proofs use only the standard Lean axioms `[propext, Classical.choice, Quot.sound]`) over finite
simple graphs `SimpleGraphSpec n` (`PNP.GraphOrderingPrincipleCore`), establishing the exact
three-way equivalence between:

1. **Hella's Bijective `k`-Pebble Game (`DuplicatorWinsRounds`, `BijPebbleStrategy`,
   `DuplicatorWinsBijPebble`):**
   - Formalizes finite bijections `FinBij n`, graph isomorphisms `GraphIso G H`, pebble
     configurations `PebbleConfig n k := Fin k → Option (Fin n × Fin n)`, partial isomorphisms
     `IsPartialIso G H cfg`, round-bounded survival `DuplicatorWinsRounds G H k r cfg`, and
     infinite-horizon winning strategies `BijPebbleStrategy G H k`.
   - Proves reflexivity, symmetry, transitivity across graphs, pebble-renaming invariance,
     and sub-configuration monotonicity (`DuplicatorWinsRounds.mono`).

2. **`k`-Variable First-Order Logic with Counting Quantifiers `C^k` (`CountingFormula k`):**
   - Syntax with `⊤`, equality `x_i = x_j`, adjacency `E(x_i, x_j)`, Boolean connectives
     `¬`, `∧`, and counting quantifiers `∃^{\ge m} x_i φ`, together with free-variable lists
     `freeVars`, quantifier rank `qrank`, partial-assignment semantics `evalCfg`, and sentence
     equivalence `CountingLogicEquiv G H k`.
   - Constructs computable Scott–Hintikka characteristic formulas `charFormula G k r a` and
     proves constructively (via an explicit class-rank bijection `bijection_of_class_size_match`)
     that `evalCfg H (charFormula G k r a) b = true ↔ DuplicatorWinsRounds G H k r (combineCfg a b)`.
   - Derives finite round stabilization over `allPairConfigs n k` and the exact equivalence
     `duplicatorWinsBijPebble_iff_countingLogicEquiv : DuplicatorWinsBijPebble G H k ↔ CountingLogicEquiv G H k`.

3. **Oblivious `k`-Dimensional Weisfeiler–Leman Color Refinement (`k-OWL`, `wlColor`):**
   - Defines canonical sorted color trees `WLColor` with a computable strict linear order `wlCmp`
     and insertion-sort canonicalizer `sortWL`, proving `sortWL l₁ = sortWL l₂` iff `l₁` and `l₂`
     have identical color multiplicities.
   - Proves exact round-by-round equivalence between `k-OWL` colors on `k`-tuples and
     `DuplicatorWinsRounds` (`wlColor_eq_iff_duplicatorWinsRounds`), and lifts this to the exact
     graph-level equivalence `duplicatorWinsBijPebble_iff_kwlIndistinguishable` (noting the
     standard indexing convention: oblivious `k`-WL corresponds to `C^k`, matching folklore
     `(k - 1)`-WL for `k ≥ 2`).

## References

- Lauri Hella (1996), *Logical hierarchies in PTIME*, Information and Computation 129(1):1–19.
- Jin-Yi Cai, Martin Fürer, and Neil Immerman (1992), *An optimal lower bound on the number of
  variables for graph identification*, Combinatorica 12(4):389–410.
- Neil Immerman and Eric Lander (1990), *Describing graphs: a first-order approach to graph
  canonization*, Complexity Theory Retrospective, Springer, pp. 59–81.
- Albert Atserias and Elitza Maneva (2013), *Sherali–Adams relaxations and indistinguishability
  in counting logics*, SIAM J. Comput. 42(1):112–137.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BijectivePebbleGameAndCountingLogicCore

open PNP.GraphOrderingPrincipleCore

/-! ## Section 1: Finite Bijections, Graph Isomorphisms, & Pebble Configurations -/

/-- Explicit choice-free bijection on `Fin n` bundled with its two-sided inverse. -/
structure FinBij (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ u : Fin n, invFun (toFun u) = u
  right_inv : ∀ v : Fin n, toFun (invFun v) = v

/-- Identity bijection on `Fin n`. -/
def FinBij.id (n : Nat) : FinBij n where
  toFun := fun u => u
  invFun := fun u => u
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Inverse of a bijection `f : FinBij n`. -/
def FinBij.symm {n : Nat} (f : FinBij n) : FinBij n where
  toFun := f.invFun
  invFun := f.toFun
  left_inv := f.right_inv
  right_inv := f.left_inv

/-- Composition `g ∘ f` of two bijections on `Fin n`. -/
def FinBij.comp {n : Nat} (g f : FinBij n) : FinBij n where
  toFun := fun u => g.toFun (f.toFun u)
  invFun := fun v => f.invFun (g.invFun v)
  left_inv := fun u => by simp only [g.left_inv, f.left_inv]
  right_inv := fun v => by simp only [f.right_inv, g.right_inv]

/-- A bijection `f : FinBij n` is injective. -/
theorem FinBij.injective {n : Nat} (f : FinBij n) {u₁ u₂ : Fin n}
    (h : f.toFun u₁ = f.toFun u₂) : u₁ = u₂ := by
  have h1 := congrArg f.invFun h
  simpa only [f.left_inv] using h1

/-- A bijection `f : FinBij n` preserves filtered counts over `List.finRange n`. -/
theorem FinBij.filter_length_eq {n : Nat} (f : FinBij n) (p q : Fin n → Bool)
    (h : ∀ u : Fin n, p u = q (f.toFun u)) :
    ((List.finRange n).filter p).length = ((List.finRange n).filter q).length := by
  have hle : ∀ (f' : FinBij n) (p' q' : Fin n → Bool), (∀ u, p' u = q' (f'.toFun u)) →
      ((List.finRange n).filter p').length ≤ ((List.finRange n).filter q').length := by
    intro f' p' q' h'
    let mapped := ((List.finRange n).filter p').map f'.toFun
    have hnd : mapped.Nodup :=
      ((List.nodup_finRange n).filter p').map (fun _ _ heq => f'.injective heq)
    have hsub : ∀ v ∈ mapped, v ∈ (List.finRange n).filter q' := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      have hp := (List.mem_filter.mp hu).2
      rw [List.mem_filter]
      exact ⟨List.mem_finRange _, by rw [← h' u]; exact hp⟩
    have hlen := mgt_nodup_length_le_of_subset mapped ((List.finRange n).filter q') hnd hsub
    simpa only [mapped, List.length_map] using hlen
  refine Nat.le_antisymm (hle f p q h) (hle f.symm q p fun v => ?_)
  dsimp only [FinBij.symm]
  rw [h (f.invFun v), f.right_inv v]

/-- Graph isomorphism between two `SimpleGraphSpec n` graphs. -/
structure GraphIso {n : Nat} (G H : SimpleGraphSpec n) where
  bij : FinBij n
  map_adj : ∀ u v : Fin n, G.adj u v = H.adj (bij.toFun u) (bij.toFun v)

/-- Reflexivity of `GraphIso`. -/
def GraphIso.refl {n : Nat} (G : SimpleGraphSpec n) : GraphIso G G where
  bij := FinBij.id n
  map_adj := fun _ _ => rfl

/-- Symmetry of `GraphIso`. -/
def GraphIso.symm {n : Nat} {G H : SimpleGraphSpec n} (e : GraphIso G H) : GraphIso H G where
  bij := e.bij.symm
  map_adj := fun u v => by
    dsimp only [FinBij.symm]
    have h := e.map_adj (e.bij.invFun u) (e.bij.invFun v)
    rw [e.bij.right_inv u, e.bij.right_inv v] at h
    exact h.symm

/-- Transitivity of `GraphIso`. -/
def GraphIso.trans {n : Nat} {G H K : SimpleGraphSpec n}
    (e₁ : GraphIso G H) (e₂ : GraphIso H K) : GraphIso G K where
  bij := e₂.bij.comp e₁.bij
  map_adj := fun u v => by
    dsimp only [FinBij.comp]
    rw [e₁.map_adj u v, e₂.map_adj]

/-- A single-graph `k`-pebble assignment mapping each pebble `i : Fin k` to an optional vertex. -/
abbrev OneCfg (n k : Nat) : Type := Fin k → Option (Fin n)

/-- A paired `k`-pebble configuration mapping each pebble `i : Fin k` to an optional pair
`(u, v) ∈ V(G) × V(H)`. -/
abbrev PebbleConfig (n k : Nat) : Type := Fin k → Option (Fin n × Fin n)

/-- Empty single-graph pebble assignment. -/
def emptyOneCfg (n k : Nat) : OneCfg n k := fun _ => none

/-- Empty paired pebble configuration. -/
def emptyConfig (n k : Nat) : PebbleConfig n k := fun _ => none

/-- Update pebble `i` in a single-graph assignment `a`. -/
def setOne {n k : Nat} (a : OneCfg n k) (i : Fin k) (v : Option (Fin n)) : OneCfg n k :=
  fun j => if j = i then v else a j

/-- Update pebble `i` in a paired configuration `cfg`. -/
def setPebble {n k : Nat} (cfg : PebbleConfig n k) (i : Fin k)
    (p : Option (Fin n × Fin n)) : PebbleConfig n k :=
  fun j => if j = i then p else cfg j

/-- First (left-graph) projection of a paired configuration. -/
def cfgFst {n k : Nat} (cfg : PebbleConfig n k) : OneCfg n k :=
  fun i => (cfg i).map Prod.fst

/-- Second (right-graph) projection of a paired configuration. -/
def cfgSnd {n k : Nat} (cfg : PebbleConfig n k) : OneCfg n k :=
  fun i => (cfg i).map Prod.snd

/-- Reverse a paired configuration by swapping left and right coordinates. -/
def swapCfg {n k : Nat} (cfg : PebbleConfig n k) : PebbleConfig n k :=
  fun i => (cfg i).map Prod.swap

/-- Combine two single-graph assignments `a, b : OneCfg n k` into a paired configuration. -/
def combineCfg {n k : Nat} (a b : OneCfg n k) : PebbleConfig n k :=
  fun i =>
    match a i, b i with
    | some u, some v => some (u, v)
    | _, _ => none

/-- Domain-agreement predicate between two single-graph assignments `a, b : OneCfg n k`. -/
def SameDom {n k : Nat} (a b : OneCfg n k) : Prop :=
  ∀ i : Fin k, (a i).isSome = (b i).isSome

/-- Embed a total `k`-tuple `a : Fin k → Fin n` as a full single-graph assignment. -/
def ofTuple {n k : Nat} (a : Fin k → Fin n) : OneCfg n k :=
  fun i => some (a i)

/-- Embed two total `k`-tuples `a, b : Fin k → Fin n` as a full paired configuration. -/
def tupleConfig {n k : Nat} (a b : Fin k → Fin n) : PebbleConfig n k :=
  fun i => some (a i, b i)

/-- Update coordinate `i` of a total `k`-tuple `a : Fin k → Fin n`. -/
def updateTuple {n k : Nat} (a : Fin k → Fin n) (i : Fin k) (u : Fin n) : Fin k → Fin n :=
  fun j => if j = i then u else a j

/-- Sub-configuration ordering: every pebble placed in `cfg₁` has the same pair in `cfg₂`. -/
def SubConfig {n k : Nat} (cfg₁ cfg₂ : PebbleConfig n k) : Prop :=
  ∀ i : Fin k, ∀ p : Fin n × Fin n, cfg₁ i = some p → cfg₂ i = some p

/-- Reindex a paired configuration along a pebble bijection `σ : FinBij k`. -/
def reindexCfg {n k : Nat} (σ : FinBij k) (cfg : PebbleConfig n k) : PebbleConfig n k :=
  fun i => cfg (σ.toFun i)

/-- Combining `cfgFst cfg` and `cfgSnd cfg` recovers `cfg` identically. -/
@[simp] theorem combineCfg_fst_snd {n k : Nat} (cfg : PebbleConfig n k) :
    combineCfg (cfgFst cfg) (cfgSnd cfg) = cfg := by
  funext i
  dsimp only [combineCfg, cfgFst, cfgSnd]
  cases cfg i with
  | none => rfl
  | some p => rfl

/-- `cfgFst cfg` and `cfgSnd cfg` always share the same domain. -/
theorem cfgFst_sameDom_cfgSnd {n k : Nat} (cfg : PebbleConfig n k) :
    SameDom (cfgFst cfg) (cfgSnd cfg) := by
  intro i
  dsimp only [cfgFst, cfgSnd]
  cases cfg i <;> rfl

/-- Left projection of `combineCfg a b` recovers `a` when `SameDom a b`. -/
theorem cfgFst_combineCfg {n k : Nat} {a b : OneCfg n k} (hdom : SameDom a b) :
    cfgFst (combineCfg a b) = a := by
  funext i
  have hi := hdom i
  dsimp only [cfgFst, combineCfg]
  cases ha : a i <;> cases hb : b i <;> simp [ha, hb] at hi ⊢

/-- Right projection of `combineCfg a b` recovers `b` when `SameDom a b`. -/
theorem cfgSnd_combineCfg {n k : Nat} {a b : OneCfg n k} (hdom : SameDom a b) :
    cfgSnd (combineCfg a b) = b := by
  funext i
  have hi := hdom i
  dsimp only [cfgSnd, combineCfg]
  cases ha : a i <;> cases hb : b i <;> simp [ha, hb] at hi ⊢

/-- Updating a pebble commutes with `combineCfg` when placing `some (u, v)`. -/
theorem setPebble_combineCfg_some {n k : Nat} (a b : OneCfg n k) (i : Fin k) (u v : Fin n) :
    setPebble (combineCfg a b) i (some (u, v)) =
      combineCfg (setOne a i (some u)) (setOne b i (some v)) := by
  funext j
  dsimp only [setPebble, combineCfg, setOne]
  by_cases hji : j = i
  · simp [hji]
  · simp [hji]

/-- Setting pebble `i` to `some` preserves `SameDom`. -/
theorem SameDom.setOne_some {n k : Nat} {a b : OneCfg n k} (hdom : SameDom a b)
    (i : Fin k) (u v : Fin n) :
    SameDom (setOne a i (some u)) (setOne b i (some v)) := by
  intro j
  dsimp only [setOne]
  by_cases hji : j = i
  · simp [hji]
  · simp [hji, hdom j]

/-- Decidable check that `cfg` defines a partial isomorphism between `G` and `H`:
every pair of pebbled slots `(u₁, v₁), (u₂, v₂)` agrees on equality and adjacency. -/
def isPartialIso {n k : Nat} (G H : SimpleGraphSpec n) (cfg : PebbleConfig n k) : Bool :=
  (List.finRange k).all fun i =>
    (List.finRange k).all fun j =>
      match cfg i, cfg j with
      | some (u₁, v₁), some (u₂, v₂) =>
          (decide (u₁ = u₂) == decide (v₁ = v₂)) && (G.adj u₁ u₂ == H.adj v₁ v₂)
      | _, _ => true

/-- Characterization of `isPartialIso G H cfg = true`. -/
theorem isPartialIso_eq_true_iff {n k : Nat} (G H : SimpleGraphSpec n) (cfg : PebbleConfig n k) :
    isPartialIso G H cfg = true ↔
      ∀ i j : Fin k, ∀ u₁ v₁ u₂ v₂ : Fin n,
        cfg i = some (u₁, v₁) → cfg j = some (u₂, v₂) →
        (u₁ = u₂ ↔ v₁ = v₂) ∧ G.adj u₁ u₂ = H.adj v₁ v₂ := by
  dsimp only [isPartialIso]
  rw [List.all_eq_true]
  constructor
  · intro h i j u₁ v₁ u₂ v₂ hi hj
    have h1 := h i (List.mem_finRange i)
    rw [List.all_eq_true] at h1
    have h2 := h1 j (List.mem_finRange j)
    rw [hi, hj] at h2
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    exact ⟨by
      constructor
      · intro hu; have := h2.1; rw [decide_eq_true hu] at this; exact of_decide_eq_true this.symm
      · intro hv; have := h2.1; rw [decide_eq_true hv] at this; exact of_decide_eq_true this,
      h2.2⟩
  · intro h i _
    rw [List.all_eq_true]
    intro j _
    cases hi : cfg i with
    | none => rfl
    | some p₁ =>
        cases hj : cfg j with
        | none => rfl
        | some p₂ =>
            obtain ⟨heq, hadj⟩ := h i j p₁.1 p₁.2 p₂.1 p₂.2 hi hj
            simp only [Bool.and_eq_true, beq_iff_eq]
            refine ⟨?_, hadj⟩
            by_cases hu : p₁.1 = p₂.1
            · rw [decide_eq_true hu, decide_eq_true (heq.mp hu)]
            · rw [decide_eq_false hu, decide_eq_false (fun hv => hu (heq.mpr hv))]

/-- Empty configuration is always a partial isomorphism. -/
theorem isPartialIso_empty {n k : Nat} (G H : SimpleGraphSpec n) :
    isPartialIso G H (emptyConfig n k) = true := by
  rw [isPartialIso_eq_true_iff]
  intro i _ _ _ _ _ hi
  cases hi

/-- `isPartialIso` is downward-closed under `SubConfig`. -/
theorem isPartialIso_mono {n k : Nat} {G H : SimpleGraphSpec n}
    {cfg₁ cfg₂ : PebbleConfig n k} (hsub : SubConfig cfg₁ cfg₂)
    (h2 : isPartialIso G H cfg₂ = true) :
    isPartialIso G H cfg₁ = true := by
  rw [isPartialIso_eq_true_iff] at h2 ⊢
  intro i j u₁ v₁ u₂ v₂ hi hj
  exact h2 i j u₁ v₁ u₂ v₂ (hsub i _ hi) (hsub j _ hj)

/-- `isPartialIso` is symmetric under swapping `G` and `H`. -/
theorem isPartialIso_swap {n k : Nat} {G H : SimpleGraphSpec n} {cfg : PebbleConfig n k}
    (h : isPartialIso G H cfg = true) :
    isPartialIso H G (swapCfg cfg) = true := by
  rw [isPartialIso_eq_true_iff] at h ⊢
  intro i j v₁ u₁ v₂ u₂ hi hj
  dsimp only [swapCfg] at hi hj
  cases hci : cfg i with
  | none => rw [hci] at hi; cases hi
  | some p₁ =>
      cases hcj : cfg j with
      | none => rw [hcj] at hj; cases hj
      | some p₂ =>
          rw [hci] at hi; rw [hcj] at hj
          simp only [Option.map_some, Option.some.injEq, Prod.swap, Prod.mk.injEq] at hi hj
          obtain ⟨rfl, rfl⟩ := hi
          obtain ⟨rfl, rfl⟩ := hj
          obtain ⟨heq, hadj⟩ := h i j p₁.1 p₁.2 p₂.1 p₂.2 hci hcj
          exact ⟨heq.symm, hadj.symm⟩

/-- `isPartialIso` is reflexive on diagonal configurations `combineCfg a a`. -/
theorem isPartialIso_refl {n k : Nat} (G : SimpleGraphSpec n) (a : OneCfg n k) :
    isPartialIso G G (combineCfg a a) = true := by
  rw [isPartialIso_eq_true_iff]
  intro i j u₁ v₁ u₂ v₂ hi hj
  dsimp only [combineCfg] at hi hj
  cases hai : a i with
  | none => rw [hai] at hi; cases hi
  | some x₁ =>
      cases haj : a j with
      | none => rw [haj] at hj; cases hj
      | some x₂ =>
          rw [hai] at hi; rw [haj] at hj
          simp only [Option.some.injEq, Prod.mk.injEq] at hi hj
          obtain ⟨rfl, rfl⟩ := hi
          obtain ⟨rfl, rfl⟩ := hj
          exact ⟨Iff.rfl, rfl⟩

/-- `isPartialIso` is transitive across compatible configurations `(a, b)` and `(b, c)`. -/
theorem isPartialIso_trans {n k : Nat} {G H K : SimpleGraphSpec n} {a b c : OneCfg n k}
    (h1 : isPartialIso G H (combineCfg a b) = true)
    (h2 : isPartialIso H K (combineCfg b c) = true)
    (hdom1 : SameDom a b) (_hdom2 : SameDom b c) :
    isPartialIso G K (combineCfg a c) = true := by
  rw [isPartialIso_eq_true_iff] at h1 h2 ⊢
  intro i j u₁ w₁ u₂ w₂ hi hj
  dsimp only [combineCfg] at hi hj
  cases hai : a i with
  | none => rw [hai] at hi; cases hi
  | some x₁ =>
      cases hci : c i with
      | none => rw [hai, hci] at hi; cases hi
      | some z₁ =>
          cases haj : a j with
          | none => rw [haj] at hj; cases hj
          | some x₂ =>
              cases hcj : c j with
              | none => rw [haj, hcj] at hj; cases hj
              | some z₂ =>
                  rw [hai, hci] at hi; rw [haj, hcj] at hj
                  simp only [Option.some.injEq, Prod.mk.injEq] at hi hj
                  obtain ⟨rfl, rfl⟩ := hi
                  obtain ⟨rfl, rfl⟩ := hj
                  have hbi_s : (b i).isSome = true := by rw [← hdom1 i, hai]; rfl
                  have hbj_s : (b j).isSome = true := by rw [← hdom1 j, haj]; rfl
                  cases hbi : b i with
                  | none => rw [hbi] at hbi_s; cases hbi_s
                  | some y₁ =>
                      cases hbj : b j with
                      | none => rw [hbj] at hbj_s; cases hbj_s
                      | some y₂ =>
                          have h1' := h1 i j x₁ y₁ x₂ y₂
                            (by dsimp only [combineCfg]; rw [hai, hbi])
                            (by dsimp only [combineCfg]; rw [haj, hbj])
                          have h2' := h2 i j y₁ z₁ y₂ z₂
                            (by dsimp only [combineCfg]; rw [hbi, hci])
                            (by dsimp only [combineCfg]; rw [hbj, hcj])
                          exact ⟨h1'.1.trans h2'.1, h1'.2.trans h2'.2⟩

/-- `isPartialIso` is preserved by pebble reindexing `reindexCfg σ`. -/
theorem isPartialIso_reindex {n k : Nat} {G H : SimpleGraphSpec n}
    (σ : FinBij k) {cfg : PebbleConfig n k}
    (h : isPartialIso G H cfg = true) :
    isPartialIso G H (reindexCfg σ cfg) = true := by
  rw [isPartialIso_eq_true_iff] at h ⊢
  intro i j u₁ v₁ u₂ v₂ hi hj
  exact h (σ.toFun i) (σ.toFun j) u₁ v₁ u₂ v₂ hi hj

/-! ## Section 2: Hella's Bijective `k`-Pebble Game & Structural Properties -/

/-- Round-bounded Duplicator victory in Hella's Bijective `k`-Pebble Game on `(G, H)`:
at round `0`, `cfg` is a partial isomorphism; at round `r + 1`, `cfg` is a partial isomorphism
and for every pebble `i : Fin k`, Duplicator has a bijection `f : FinBij n` such that placing
pebble `i` on `(u, f u)` wins `r` further rounds for every `u : Fin n`. -/
def DuplicatorWinsRounds {n : Nat} (G H : SimpleGraphSpec n) (k : Nat) :
    Nat → PebbleConfig n k → Prop
  | 0, cfg => isPartialIso G H cfg = true
  | r + 1, cfg =>
      isPartialIso G H cfg = true ∧
      ∀ i : Fin k, ∃ f : FinBij n, ∀ u : Fin n,
        DuplicatorWinsRounds G H k r (setPebble cfg i (some (u, f.toFun u)))

/-- Infinite-horizon Duplicator survival from configuration `cfg` (wins every finite round `r`). -/
def DuplicatorWinsAllRounds {n : Nat} (G H : SimpleGraphSpec n) (k : Nat)
    (cfg : PebbleConfig n k) : Prop :=
  ∀ r : Nat, DuplicatorWinsRounds G H k r cfg

/-- Explicit coinductive winning strategy for Duplicator in Hella's Bijective `k`-Pebble Game
starting from configuration `startCfg`. -/
structure BijPebbleStrategyFrom {n : Nat} (G H : SimpleGraphSpec n) (k : Nat)
    (startCfg : PebbleConfig n k) where
  Win : PebbleConfig n k → Prop
  start_win : Win startCfg
  win_partialIso : ∀ cfg, Win cfg → isPartialIso G H cfg = true
  win_step : ∀ cfg, Win cfg → ∀ i : Fin k, ∃ f : FinBij n,
    ∀ u : Fin n, Win (setPebble cfg i (some (u, f.toFun u)))

/-- Winning strategy for Duplicator in Hella's Bijective `k`-Pebble Game starting from the
empty board `emptyConfig n k`. -/
abbrev BijPebbleStrategy {n : Nat} (G H : SimpleGraphSpec n) (k : Nat) :=
  BijPebbleStrategyFrom G H k (emptyConfig n k)

/-- Duplicator wins Hella's Bijective `k`-Pebble Game on `(G, H)` (nonempty winning strategy
from the empty configuration). -/
def DuplicatorWinsBijPebble {n : Nat} (G H : SimpleGraphSpec n) (k : Nat) : Prop :=
  Nonempty (BijPebbleStrategy G H k)

/-- Round-bounded Duplicator victory implies `isPartialIso`. -/
theorem DuplicatorWinsRounds.partialIso {n k r : Nat} {G H : SimpleGraphSpec n}
    {cfg : PebbleConfig n k} (h : DuplicatorWinsRounds G H k r cfg) :
    isPartialIso G H cfg = true := by
  cases r with
  | zero => exact h
  | succ _ => exact h.1

/-- Round-bounded Duplicator victory is antitone in the round count `r`. -/
theorem DuplicatorWinsRounds.of_le {n k : Nat} {G H : SimpleGraphSpec n} :
    ∀ {r₁ r₂ : Nat}, r₁ ≤ r₂ → ∀ {cfg : PebbleConfig n k},
      DuplicatorWinsRounds G H k r₂ cfg → DuplicatorWinsRounds G H k r₁ cfg
  | 0, _, _, _, h => h.partialIso
  | r₁ + 1, 0, hle, _, _ => by omega
  | r₁ + 1, r₂ + 1, hle, cfg, ⟨hp, hstep⟩ => by
      refine ⟨hp, fun i => ?_⟩
      obtain ⟨f, hf⟩ := hstep i
      exact ⟨f, fun u => DuplicatorWinsRounds.of_le (Nat.le_of_succ_le_succ hle) (hf u)⟩

/-- Any `BijPebbleStrategyFrom G H k startCfg` implies `DuplicatorWinsAllRounds G H k startCfg`. -/
theorem BijPebbleStrategyFrom.wins_all_rounds {n k : Nat} {G H : SimpleGraphSpec n}
    {startCfg : PebbleConfig n k} (S : BijPebbleStrategyFrom G H k startCfg) :
    DuplicatorWinsAllRounds G H k startCfg := by
  have hgen : ∀ r cfg, S.Win cfg → DuplicatorWinsRounds G H k r cfg := by
    intro r
    induction r with
    | zero => intro cfg hw; exact S.win_partialIso cfg hw
    | succ r ih =>
        intro cfg hw
        refine ⟨S.win_partialIso cfg hw, fun i => ?_⟩
        obtain ⟨f, hf⟩ := S.win_step cfg hw i
        exact ⟨f, fun u => ih _ (hf u)⟩
  intro r
  exact hgen r startCfg S.start_win

/-- `DuplicatorWinsRounds` is downward-closed under `SubConfig` (removing pebbles helps
Duplicator). -/
theorem DuplicatorWinsRounds.mono {n k : Nat} {G H : SimpleGraphSpec n} :
    ∀ {r : Nat} {cfg₁ cfg₂ : PebbleConfig n k},
      SubConfig cfg₁ cfg₂ → DuplicatorWinsRounds G H k r cfg₂ →
      DuplicatorWinsRounds G H k r cfg₁
  | 0, _, _, hsub, h2 => isPartialIso_mono hsub h2
  | r + 1, cfg₁, cfg₂, hsub, ⟨hp, hstep⟩ => by
      refine ⟨isPartialIso_mono hsub hp, fun i => ?_⟩
      obtain ⟨f, hf⟩ := hstep i
      refine ⟨f, fun u => DuplicatorWinsRounds.mono ?_ (hf u)⟩
      intro j p hj
      dsimp only [setPebble] at hj ⊢
      by_cases hji : j = i
      · simpa only [hji, ↓reduceIte] using hj
      · simp only [hji, ↓reduceIte] at hj ⊢
        exact hsub j p hj

/-- Reflexivity of `DuplicatorWinsRounds` on diagonal configurations `combineCfg a a`. -/
theorem DuplicatorWinsRounds.refl {n k : Nat} (G : SimpleGraphSpec n) :
    ∀ (r : Nat) (a : OneCfg n k), DuplicatorWinsRounds G G k r (combineCfg a a)
  | 0, a => isPartialIso_refl G a
  | r + 1, a => by
      refine ⟨isPartialIso_refl G a, fun i => ⟨FinBij.id n, fun u => ?_⟩⟩
      dsimp only [FinBij.id]
      rw [setPebble_combineCfg_some]
      exact DuplicatorWinsRounds.refl G r (setOne a i (some u))

/-- Symmetry of `DuplicatorWinsRounds` under swapping `G` and `H`. -/
theorem DuplicatorWinsRounds.symm {n k : Nat} {G H : SimpleGraphSpec n} :
    ∀ {r : Nat} {cfg : PebbleConfig n k},
      DuplicatorWinsRounds G H k r cfg → DuplicatorWinsRounds H G k r (swapCfg cfg)
  | 0, _, h => isPartialIso_swap h
  | r + 1, cfg, ⟨hp, hstep⟩ => by
      refine ⟨isPartialIso_swap hp, fun i => ?_⟩
      obtain ⟨f, hf⟩ := hstep i
      refine ⟨f.symm, fun v => ?_⟩
      have hsub := DuplicatorWinsRounds.symm (hf (f.invFun v))
      have heq : swapCfg (setPebble cfg i (some (f.invFun v, f.toFun (f.invFun v)))) =
          setPebble (swapCfg cfg) i (some (v, f.symm.toFun v)) := by
        funext j
        dsimp only [swapCfg, setPebble, FinBij.symm]
        by_cases hji : j = i
        · simp only [hji, ↓reduceIte, Option.map_some, Prod.swap, f.right_inv v]
        · simp only [hji, ↓reduceIte]
      rwa [heq] at hsub

/-- Transitivity of `DuplicatorWinsRounds` across compatible configurations `(a, b)` and
`(b, c)`. -/
theorem DuplicatorWinsRounds.trans {n k : Nat} {G H K : SimpleGraphSpec n} :
    ∀ {r : Nat} {a b c : OneCfg n k},
      SameDom a b → SameDom b c →
      DuplicatorWinsRounds G H k r (combineCfg a b) →
      DuplicatorWinsRounds H K k r (combineCfg b c) →
      DuplicatorWinsRounds G K k r (combineCfg a c)
  | 0, _, _, _, h1, h2, hab, hbc => isPartialIso_trans hab hbc h1 h2
  | r + 1, a, b, c, h1, h2, ⟨hp1, hstep1⟩, ⟨hp2, hstep2⟩ => by
      refine ⟨isPartialIso_trans hp1 hp2 h1 h2, fun i => ?_⟩
      obtain ⟨f₁, hf₁⟩ := hstep1 i
      obtain ⟨f₂, hf₂⟩ := hstep2 i
      refine ⟨f₂.comp f₁, fun u => ?_⟩
      dsimp only [FinBij.comp]
      rw [setPebble_combineCfg_some]
      have hA := hf₁ u
      rw [setPebble_combineCfg_some] at hA
      have hB := hf₂ (f₁.toFun u)
      rw [setPebble_combineCfg_some] at hB
      exact DuplicatorWinsRounds.trans (h1.setOne_some i u (f₁.toFun u))
        (h2.setOne_some i (f₁.toFun u) (f₂.toFun (f₁.toFun u))) hA hB

/-- `DuplicatorWinsRounds` is invariant under pebble reindexing `reindexCfg σ`. -/
theorem DuplicatorWinsRounds.reindex {n k : Nat} {G H : SimpleGraphSpec n} (σ : FinBij k) :
    ∀ {r : Nat} {cfg : PebbleConfig n k},
      DuplicatorWinsRounds G H k r cfg → DuplicatorWinsRounds G H k r (reindexCfg σ cfg)
  | 0, _, h => isPartialIso_reindex σ h
  | r + 1, cfg, ⟨hp, hstep⟩ => by
      refine ⟨isPartialIso_reindex σ hp, fun i => ?_⟩
      obtain ⟨f, hf⟩ := hstep (σ.toFun i)
      refine ⟨f, fun u => ?_⟩
      have h' := DuplicatorWinsRounds.reindex σ (hf u)
      have heq : reindexCfg σ (setPebble cfg (σ.toFun i) (some (u, f.toFun u))) =
          setPebble (reindexCfg σ cfg) i (some (u, f.toFun u)) := by
        funext j
        dsimp only [reindexCfg, setPebble]
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte]
        · have hne : σ.toFun j ≠ σ.toFun i := fun he => hji (σ.injective he)
          simp only [hji, hne, ↓reduceIte]
      rwa [heq] at h'

/-- Any graph isomorphism `e : GraphIso G H` yields a winning Duplicator strategy in the
bijective `k`-pebble game for every `k`. -/
def GraphIso.toBijPebbleStrategy {n : Nat} {G H : SimpleGraphSpec n} (e : GraphIso G H)
    (k : Nat) : BijPebbleStrategy G H k where
  Win := fun cfg => ∀ i : Fin k, ∀ u v : Fin n, cfg i = some (u, v) → v = e.bij.toFun u
  start_win := fun _ _ _ h => by cases h
  win_partialIso := fun cfg hw => by
    rw [isPartialIso_eq_true_iff]
    intro i j u₁ v₁ u₂ v₂ hi hj
    have hv1 := hw i u₁ v₁ hi
    have hv2 := hw j u₂ v₂ hj
    subst hv1; subst hv2
    exact ⟨⟨fun h => congrArg e.bij.toFun h, fun h => e.bij.injective h⟩, e.map_adj u₁ u₂⟩
  win_step := fun cfg hw i => ⟨e.bij, fun u j u' v' hj => by
    dsimp only [setPebble] at hj
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hj
      rw [← hj.2, ← hj.1]
    · simp only [hji, ↓reduceIte] at hj
      exact hw j u' v' hj⟩

/-! ## Section 3: `k`-Variable Counting Logic `C^k` & Characteristic Formulas -/

/-- Formulas of `k`-variable first-order logic with counting quantifiers `C^k` over graphs:
`⊤`, equality, adjacency, negation, conjunction, and counting `∃^{\ge m} x_i φ`. -/
inductive CountingFormula (k : Nat) where
  | top
  | eq (i j : Fin k)
  | adj (i j : Fin k)
  | neg (φ : CountingFormula k)
  | conj (φ ψ : CountingFormula k)
  | count (m : Nat) (i : Fin k) (φ : CountingFormula k)
  deriving DecidableEq

/-- Quantifier rank (maximum nesting depth of counting quantifiers `count`) of a `C^k` formula. -/
def CountingFormula.qrank {k : Nat} : CountingFormula k → Nat
  | .top => 0
  | .eq _ _ => 0
  | .adj _ _ => 0
  | .neg φ => φ.qrank
  | .conj φ ψ => max φ.qrank ψ.qrank
  | .count _ _ φ => φ.qrank + 1

/-- Free variable indices occurring in a `C^k` formula. -/
def CountingFormula.freeVars {k : Nat} : CountingFormula k → List (Fin k)
  | .top => []
  | .eq i j => [i, j]
  | .adj i j => [i, j]
  | .neg φ => φ.freeVars
  | .conj φ ψ => φ.freeVars ++ ψ.freeVars
  | .count _ i φ => φ.freeVars.filter (fun j => decide (j ≠ i))

/-- A `C^k` formula is a sentence if it has no free variables. -/
def CountingFormula.IsSentence {k : Nat} (φ : CountingFormula k) : Prop :=
  φ.freeVars = []

/-- A `C^k` formula is valid on single-graph assignment `a : OneCfg n k` if every free variable
of `φ` is assigned in `a`. -/
def CountingFormula.ValidOn {n k : Nat} (φ : CountingFormula k) (a : OneCfg n k) : Prop :=
  ∀ i ∈ φ.freeVars, (a i).isSome = true

/-- Evaluate a `C^k` formula on a graph `G` under partial pebble assignment `a : OneCfg n k`
(for `ValidOn φ a`, every accessed variable is `some`). -/
def evalCfg {n k : Nat} (G : SimpleGraphSpec n) : CountingFormula k → OneCfg n k → Bool
  | .top, _ => true
  | .eq i j, a =>
      match a i, a j with
      | some u, some v => decide (u = v)
      | _, _ => false
  | .adj i j, a =>
      match a i, a j with
      | some u, some v => G.adj u v
      | _, _ => false
  | .neg φ, a => !(evalCfg G φ a)
  | .conj φ ψ, a => evalCfg G φ a && evalCfg G ψ a
  | .count m i φ, a =>
      decide (m ≤ ((List.finRange n).filter (fun u => evalCfg G φ (setOne a i (some u)))).length)

/-- Evaluate a `C^k` sentence on a graph `G` from the empty assignment. -/
def evalSentence {n k : Nat} (G : SimpleGraphSpec n) (φ : CountingFormula k) : Bool :=
  evalCfg G φ (emptyOneCfg n k)

/-- Two `n`-vertex graphs `G` and `H` are `C^k`-indistinguishable (`CountingLogicEquiv G H k`)
if they satisfy the exact same `C^k` sentences. -/
def CountingLogicEquiv {n : Nat} (G H : SimpleGraphSpec n) (k : Nat) : Prop :=
  ∀ φ : CountingFormula k, φ.IsSentence → evalSentence G φ = evalSentence H φ

/-- Finite conjunction of a list of `C^k` formulas. -/
def bigConj {k : Nat} : List (CountingFormula k) → CountingFormula k
  | [] => .top
  | φ :: rest => .conj φ (bigConj rest)

/-- Exact-count counting formula `∃^{= m} x_i φ := (∃^{\ge m} x_i φ) ∧ ¬(∃^{\ge m + 1} x_i φ)`. -/
def exactCount {k : Nat} (m : Nat) (i : Fin k) (φ : CountingFormula k) : CountingFormula k :=
  .conj (.count m i φ) (.neg (.count (m + 1) i φ))

/-- `evalCfg` of `bigConj` is `true` iff every conjunct evaluates to `true`. -/
theorem evalCfg_bigConj {n k : Nat} (G : SimpleGraphSpec n) (fs : List (CountingFormula k))
    (a : OneCfg n k) :
    evalCfg G (bigConj fs) a = true ↔ ∀ φ ∈ fs, evalCfg G φ a = true := by
  induction fs with
  | nil => simp only [bigConj, evalCfg, List.not_mem_nil, false_implies, implies_true]
  | cons φ rest ih =>
      dsimp only [bigConj, evalCfg]
      rw [Bool.and_eq_true, ih]
      exact ⟨fun ⟨h1, h2⟩ ψ hψ => by rcases List.mem_cons.mp hψ with rfl | h; exacts [h1, h2 ψ h],
        fun h => ⟨h φ List.mem_cons_self, fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)⟩⟩

/-- Quantifier rank of `bigConj fs` is bounded by `r` if every conjunct has `qrank ≤ r`. -/
theorem qrank_bigConj_le {k : Nat} {fs : List (CountingFormula k)} {r : Nat}
    (h : ∀ φ ∈ fs, φ.qrank ≤ r) : (bigConj fs).qrank ≤ r := by
  induction fs with
  | nil => exact Nat.zero_le r
  | cons φ rest ih =>
      dsimp only [bigConj, CountingFormula.qrank]
      exact Nat.max_le.mpr ⟨h φ List.mem_cons_self,
        ih (fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ))⟩

/-- `ValidOn` propagates to `bigConj fs` from its conjuncts. -/
theorem validOn_bigConj {n k : Nat} {fs : List (CountingFormula k)} {a : OneCfg n k}
    (h : ∀ φ ∈ fs, φ.ValidOn a) : (bigConj fs).ValidOn a := by
  induction fs with
  | nil => intro i hi; cases hi
  | cons φ rest ih =>
      intro i hi
      dsimp only [bigConj, CountingFormula.freeVars] at hi
      rcases List.mem_append.mp hi with h1 | h2
      · exact h φ List.mem_cons_self i h1
      · exact ih (fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)) i h2

/-- Forward soundness of Hella's Bijective `k`-Pebble Game for `C^k` formulas of quantifier
rank `≤ r`: if Duplicator wins `r` rounds from `cfg`, then every `C^k` formula of `qrank ≤ r`
valid on `cfgFst cfg` takes the same truth value on `(G, cfgFst cfg)` and `(H, cfgSnd cfg)`. -/
theorem duplicatorWinsRounds_preserves_countingFormula {n k : Nat}
    {G H : SimpleGraphSpec n} :
    ∀ {r : Nat} {cfg : PebbleConfig n k},
      DuplicatorWinsRounds G H k r cfg →
      ∀ φ : CountingFormula k, φ.qrank ≤ r → φ.ValidOn (cfgFst cfg) →
        evalCfg G φ (cfgFst cfg) = evalCfg H φ (cfgSnd cfg) := by
  intro r
  induction r with
  | zero =>
      intro cfg hwin φ hqr hval
      induction φ with
      | top => rfl
      | eq i j =>
          have hi : (cfgFst cfg i).isSome = true := hval i List.mem_cons_self
          have hj : (cfgFst cfg j).isSome = true :=
            hval j (List.mem_cons_of_mem _ List.mem_cons_self)
          dsimp only [evalCfg, cfgFst, cfgSnd] at hi hj ⊢
          cases hci : cfg i with
          | none => rw [hci] at hi; cases hi
          | some p₁ =>
              cases hcj : cfg j with
              | none => rw [hcj] at hj; cases hj
              | some p₂ =>
                  simp only [Option.map_some]
                  have hp := (isPartialIso_eq_true_iff G H cfg).mp hwin i j p₁.1 p₁.2 p₂.1 p₂.2
                    hci hcj
                  by_cases hu : p₁.1 = p₂.1
                  · rw [decide_eq_true hu, decide_eq_true (hp.1.mp hu)]
                  · rw [decide_eq_false hu, decide_eq_false (fun hv => hu (hp.1.mpr hv))]
      | adj i j =>
          have hi : (cfgFst cfg i).isSome = true := hval i List.mem_cons_self
          have hj : (cfgFst cfg j).isSome = true :=
            hval j (List.mem_cons_of_mem _ List.mem_cons_self)
          dsimp only [evalCfg, cfgFst, cfgSnd] at hi hj ⊢
          cases hci : cfg i with
          | none => rw [hci] at hi; cases hi
          | some p₁ =>
              cases hcj : cfg j with
              | none => rw [hcj] at hj; cases hj
              | some p₂ =>
                  simp only [Option.map_some]
                  exact ((isPartialIso_eq_true_iff G H cfg).mp hwin i j p₁.1 p₁.2 p₂.1 p₂.2
                    hci hcj).2
      | neg ψ ih =>
          dsimp only [evalCfg]
          rw [ih hqr hval]
      | conj ψ₁ ψ₂ ih₁ ih₂ =>
          dsimp only [CountingFormula.qrank] at hqr
          have hqr1 : ψ₁.qrank ≤ 0 := Nat.le_trans (Nat.le_max_left _ _) hqr
          have hqr2 : ψ₂.qrank ≤ 0 := Nat.le_trans (Nat.le_max_right _ _) hqr
          have hv1 : ψ₁.ValidOn (cfgFst cfg) := fun v hv => hval v (List.mem_append_left _ hv)
          have hv2 : ψ₂.ValidOn (cfgFst cfg) := fun v hv => hval v (List.mem_append_right _ hv)
          dsimp only [evalCfg]
          rw [ih₁ hqr1 hv1, ih₂ hqr2 hv2]
      | count _ _ _ =>
          dsimp only [CountingFormula.qrank] at hqr
          omega
  | succ r ih =>
      intro cfg hwin φ hqr hval
      induction φ with
      | top => rfl
      | eq i j =>
          exact ih (DuplicatorWinsRounds.of_le (Nat.le_succ r) hwin) (.eq i j) (Nat.zero_le r) hval
      | adj i j =>
          exact ih (DuplicatorWinsRounds.of_le (Nat.le_succ r) hwin) (.adj i j) (Nat.zero_le r) hval
      | neg ψ ihψ =>
          dsimp only [evalCfg]
          rw [ihψ hqr hval]
      | conj ψ₁ ψ₂ ih₁ ih₂ =>
          dsimp only [CountingFormula.qrank] at hqr
          have hv1 : ψ₁.ValidOn (cfgFst cfg) := fun v hv => hval v (List.mem_append_left _ hv)
          have hv2 : ψ₂.ValidOn (cfgFst cfg) := fun v hv => hval v (List.mem_append_right _ hv)
          dsimp only [evalCfg]
          rw [ih₁ (Nat.le_trans (Nat.le_max_left _ _) hqr) hv1,
              ih₂ (Nat.le_trans (Nat.le_max_right _ _) hqr) hv2]
      | count m i ψ _ =>
          dsimp only [CountingFormula.qrank] at hqr
          have hqr' : ψ.qrank ≤ r := Nat.le_of_succ_le_succ hqr
          obtain ⟨f, hf⟩ := hwin.2 i
          dsimp only [evalCfg]
          have hlen :
              ((List.finRange n).filter (fun u => evalCfg G ψ (setOne (cfgFst cfg) i (some u)))).length =
              ((List.finRange n).filter (fun v => evalCfg H ψ (setOne (cfgSnd cfg) i (some v)))).length := by
            refine f.filter_length_eq _ _ fun u => ?_
            have hcf : cfgFst (setPebble cfg i (some (u, f.toFun u))) =
                setOne (cfgFst cfg) i (some u) := by
              funext j; dsimp only [cfgFst, setPebble, setOne]
              by_cases hji : j = i <;> simp [hji]
            have hcs : cfgSnd (setPebble cfg i (some (u, f.toFun u))) =
                setOne (cfgSnd cfg) i (some (f.toFun u)) := by
              funext j; dsimp only [cfgSnd, setPebble, setOne]
              by_cases hji : j = i <;> simp [hji]
            have hval' : ψ.ValidOn (cfgFst (setPebble cfg i (some (u, f.toFun u)))) := by
              rw [hcf]
              intro j hj
              dsimp only [setOne]
              by_cases hji : j = i
              · simp [hji]
              · simp only [hji, ↓reduceIte]
                exact hval j (List.mem_filter.mpr ⟨hj, decide_eq_true hji⟩)
            have heq := ih (hf u) ψ hqr' hval'
            rwa [hcf, hcs] at heq
          rw [hlen]

/-- Explicit choice-free bijection extraction from a difunctional class-size-matching Boolean
relation between `Fin n` and `Fin n`: if `relG` is an equivalence relation on `Fin n`, `relGH`
is compatible with `relG` and difunctional, and each `relG`-class has the same cardinality as
its matching `relGH`-class, then there exists a bijection `f : FinBij n` with
`∀ u, relGH u (f u) = true`. -/
def bijection_of_class_size_match {n : Nat}
    (relG relGH : Fin n → Fin n → Bool)
    (hrefl : ∀ u, relG u u = true)
    (hsymm : ∀ u₁ u₂, relG u₁ u₂ = true → relG u₂ u₁ = true)
    (htrans : ∀ u₁ u₂ u₃, relG u₁ u₂ = true → relG u₂ u₃ = true → relG u₁ u₃ = true)
    (hcompat : ∀ u₁ u₂ v, relG u₁ u₂ = true → relGH u₁ v = relGH u₂ v)
    (hdifunc : ∀ u₁ u₂ v, relGH u₁ v = true → relGH u₂ v = true → relG u₁ u₂ = true)
    (hsize : ∀ u,
      ((List.finRange n).filter (fun u' => relG u u')).length =
      ((List.finRange n).filter (fun v => relGH u v)).length) :
    { f : FinBij n // ∀ u : Fin n, relGH u (f.toFun u) = true } := by
  let clsG : Fin n → List (Fin n) := fun u => (List.finRange n).filter (fun u' => relG u u')
  let clsH : Fin n → List (Fin n) := fun u => (List.finRange n).filter (fun v => relGH u v)
  have hmem_clsG : ∀ u, u ∈ clsG u := fun u =>
    List.mem_filter.mpr ⟨List.mem_finRange u, hrefl u⟩
  have hclsG_eq : ∀ {u₁ u₂}, relG u₁ u₂ = true → clsG u₁ = clsG u₂ := by
    intro u₁ u₂ h12
    dsimp only [clsG]
    refine List.filter_congr fun x _ => ?_
    cases hx1 : relG u₁ x with
    | true => exact (htrans u₂ u₁ x (hsymm u₁ u₂ h12) hx1).symm
    | false =>
        cases hx2 : relG u₂ x with
        | false => rfl
        | true =>
            have := htrans u₁ u₂ x h12 hx2
            rw [hx1] at this; cases this
  have hclsH_eq : ∀ {u₁ u₂}, relG u₁ u₂ = true → clsH u₁ = clsH u₂ := by
    intro u₁ u₂ h12
    dsimp only [clsH]
    exact List.filter_congr fun v _ => hcompat u₁ u₂ v h12
  have hidx_lt : ∀ u, (clsG u).idxOf u < (clsH u).length := by
    intro u
    rw [← hsize u]
    exact List.idxOf_lt_length_of_mem (hmem_clsG u)
  let toFun : Fin n → Fin n := fun u => (clsH u).get ⟨(clsG u).idxOf u, hidx_lt u⟩
  have hrel_toFun : ∀ u, relGH u (toFun u) = true := by
    intro u
    have hmem : toFun u ∈ clsH u := List.get_mem (clsH u) ⟨(clsG u).idxOf u, hidx_lt u⟩
    exact (List.mem_filter.mp hmem).2
  have htoFun_inj : ∀ u₁ u₂, toFun u₁ = toFun u₂ → u₁ = u₂ := by
    intro u₁ u₂ heq
    have h1 : relGH u₁ (toFun u₁) = true := hrel_toFun u₁
    have h2 : relGH u₂ (toFun u₁) = true := heq ▸ hrel_toFun u₂
    have hg : relG u₁ u₂ = true := hdifunc u₁ u₂ (toFun u₁) h1 h2
    have hceH : clsH u₁ = clsH u₂ := hclsH_eq hg
    have hceG : clsG u₁ = clsG u₂ := hclsG_eq hg
    have hndH : (clsH u₁).Nodup := (List.nodup_finRange n).filter _
    have hidx_eq : (clsG u₁).idxOf u₁ = (clsG u₁).idxOf u₂ := by
      have hget_inj : ∀ (l₁ l₂ : List (Fin n)) (i₁ i₂ : Nat) (h₁ : i₁ < l₁.length)
          (h₂ : i₂ < l₂.length), l₁ = l₂ → l₁.get ⟨i₁, h₁⟩ = l₂.get ⟨i₂, h₂⟩ →
          l₁.Nodup → i₁ = i₂ := by
        intro l₁ l₂ i₁ i₂ h₁ h₂ hl hge hnd
        subst hl
        exact congrArg Fin.val ((List.Nodup.get_inj_iff hnd).mp hge)
      have h1 := hget_inj (clsH u₁) (clsH u₂) ((clsG u₁).idxOf u₁) ((clsG u₂).idxOf u₂)
        (hidx_lt u₁) (hidx_lt u₂) hceH heq hndH
      rwa [← hceG] at h1
    have hm1 : u₁ ∈ clsG u₁ := hmem_clsG u₁
    have hm2 : u₂ ∈ clsG u₁ := hceG ▸ hmem_clsG u₂
    have hg1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm1)
    have hg2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm2)
    rw [← hg1, ← hg2]
    congr 1
  have hsurj : ∀ v : Fin n, ∃ u : Fin n, toFun u = v := by
    intro v
    by_contra hne
    have hsub : ∀ w ∈ (List.finRange n).map toFun, w ∈ (List.finRange n).erase v := by
      intro w hw
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
      have hne_v : toFun u ≠ v := fun heq => hne ⟨u, heq⟩
      exact (List.mem_erase_of_ne hne_v).mpr (List.mem_finRange _)
    have hnd : ((List.finRange n).map toFun).Nodup :=
      (List.nodup_finRange n).map htoFun_inj
    have hle := mgt_nodup_length_le_of_subset _ _ hnd hsub
    have her : ((List.finRange n).erase v).length + 1 = (List.finRange n).length := by
      have hv_in : v ∈ List.finRange n := List.mem_finRange v
      have hlen_er := List.length_erase_of_mem hv_in
      have hlen_pos : 0 < (List.finRange n).length := List.length_pos_of_mem hv_in
      omega
    rw [List.length_map] at hle
    omega
  have hpre_ne : ∀ v : Fin n, ((List.finRange n).filter (fun u => decide (toFun u = v))) ≠ [] := by
    intro v hnil
    obtain ⟨u, hu⟩ := hsurj v
    have hmem : u ∈ (List.finRange n).filter (fun u => decide (toFun u = v)) :=
      List.mem_filter.mpr ⟨List.mem_finRange u, decide_eq_true hu⟩
    rw [hnil] at hmem
    cases hmem
  let invFun : Fin n → Fin n := fun v =>
    ((List.finRange n).filter (fun u => decide (toFun u = v))).head (hpre_ne v)
  have hright : ∀ v : Fin n, toFun (invFun v) = v := by
    intro v
    have hmem : invFun v ∈ (List.finRange n).filter (fun u => decide (toFun u = v)) :=
      List.head_mem (hpre_ne v)
    exact of_decide_eq_true (List.mem_filter.mp hmem).2
  have hleft : ∀ u : Fin n, invFun (toFun u) = u := by
    intro u
    exact htoFun_inj _ _ (hright (toFun u))
  exact ⟨⟨toFun, invFun, hleft, hright⟩, hrel_toFun⟩

/-- Atomic characteristic formula `atomicCharFormula G a` of quantifier rank `0`, asserting the
exact equality and adjacency type of all pebbled variables in `a : OneCfg n k`. -/
def atomicCharFormula {n k : Nat} (G : SimpleGraphSpec n) (a : OneCfg n k) : CountingFormula k :=
  bigConj ((List.finRange k).flatMap fun i =>
    (List.finRange k).map fun j =>
      match a i, a j with
      | some u, some v =>
          .conj (if u = v then .eq i j else .neg (.eq i j))
                (if G.adj u v then .adj i j else .neg (.adj i j))
      | _, _ => .top)

/-- Computable Scott–Hintikka `r`-round characteristic formula `charFormula G k r a` in `C^k`. -/
def charFormula {n : Nat} (G : SimpleGraphSpec n) (k : Nat) :
    Nat → OneCfg n k → CountingFormula k
  | 0, a => atomicCharFormula G a
  | r + 1, a =>
      .conj (charFormula G k r a)
        (bigConj ((List.finRange k).flatMap fun i =>
          (List.finRange n).map fun u =>
            let ψ := charFormula G k r (setOne a i (some u))
            let c := ((List.finRange n).filter (fun u' => evalCfg G ψ (setOne a i (some u')))).length
            exactCount c i ψ))

/-- `atomicCharFormula G a` has quantifier rank `0`. -/
theorem atomicCharFormula_qrank {n k : Nat} (G : SimpleGraphSpec n) (a : OneCfg n k) :
    (atomicCharFormula G a).qrank ≤ 0 := by
  refine qrank_bigConj_le fun φ hφ => ?_
  obtain ⟨i, _, hmap⟩ := List.mem_flatMap.mp hφ
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hmap
  cases a i with
  | none => exact Nat.le_refl 0
  | some u =>
      cases a j with
      | none => exact Nat.le_refl 0
      | some v =>
          dsimp only [CountingFormula.qrank]
          split <;> split <;> exact Nat.le_refl 0

/-- `atomicCharFormula G a` is valid on `a`. -/
theorem atomicCharFormula_validOn {n k : Nat} (G : SimpleGraphSpec n) (a : OneCfg n k) :
    (atomicCharFormula G a).ValidOn a := by
  refine validOn_bigConj fun φ hφ => ?_
  obtain ⟨i, _, hmap⟩ := List.mem_flatMap.mp hφ
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hmap
  cases hai : a i with
  | none => intro x hx; cases hx
  | some u =>
      cases haj : a j with
      | none => intro x hx; cases hx
      | some v =>
          intro x hx
          have hpair : x = i ∨ x = j := by
            dsimp only [CountingFormula.freeVars] at hx
            rcases List.mem_append.mp hx with h1 | h2
            · split at h1 <;> (dsimp only [CountingFormula.freeVars] at h1; simp at h1; exact h1)
            · split at h2 <;> (dsimp only [CountingFormula.freeVars] at h2; simp at h2; exact h2)
          rcases hpair with rfl | rfl
          · rw [hai]; rfl
          · rw [haj]; rfl

/-- `evalCfg H (atomicCharFormula G a) b = true` iff `isPartialIso G H (combineCfg a b) = true`
(when `SameDom a b`). -/
theorem evalCfg_atomicCharFormula_iff {n k : Nat} (G H : SimpleGraphSpec n)
    {a b : OneCfg n k} (hdom : SameDom a b) :
    evalCfg H (atomicCharFormula G a) b = true ↔
      isPartialIso G H (combineCfg a b) = true := by
  rw [atomicCharFormula, evalCfg_bigConj, isPartialIso_eq_true_iff]
  constructor
  · intro hall i j u₁ v₁ u₂ v₂ hi hj
    have hai : a i = some u₁ := by
      have := congrFun (cfgFst_combineCfg hdom) i
      rw [← this]; dsimp only [cfgFst]; rw [hi]; rfl
    have hbi : b i = some v₁ := by
      have := congrFun (cfgSnd_combineCfg hdom) i
      rw [← this]; dsimp only [cfgSnd]; rw [hi]; rfl
    have haj : a j = some u₂ := by
      have := congrFun (cfgFst_combineCfg hdom) j
      rw [← this]; dsimp only [cfgFst]; rw [hj]; rfl
    have hbj : b j = some v₂ := by
      have := congrFun (cfgSnd_combineCfg hdom) j
      rw [← this]; dsimp only [cfgSnd]; rw [hj]; rfl
    have hmem :
        (match a i, a j with
         | some u, some v =>
             CountingFormula.conj (if u = v then .eq i j else .neg (.eq i j))
               (if G.adj u v then .adj i j else .neg (.adj i j))
         | _, _ => .top) ∈
        ((List.finRange k).flatMap fun i' =>
          (List.finRange k).map fun j' =>
            match a i', a j' with
            | some u, some v =>
                CountingFormula.conj (if u = v then .eq i' j' else .neg (.eq i' j'))
                  (if G.adj u v then .adj i' j' else .neg (.adj i' j'))
            | _, _ => .top) :=
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
    have hev := hall _ hmem
    rw [hai, haj] at hev
    dsimp only [evalCfg] at hev
    rw [Bool.and_eq_true] at hev
    refine ⟨?_, ?_⟩
    · by_cases hu : u₁ = u₂
      · simp only [hu, ↓reduceIte, evalCfg, hbi, hbj, decide_eq_true_eq] at hev
        exact ⟨fun _ => hev.1, fun _ => hu⟩
      · simp only [hu, ↓reduceIte, evalCfg, hbi, hbj, Bool.not_eq_true',
          decide_eq_false_iff_not] at hev
        exact ⟨fun h => False.elim (hu h), fun h => False.elim (hev.1 h)⟩
    · cases hadj : G.adj u₁ u₂ with
      | true =>
          simp only [hadj, ↓reduceIte, evalCfg, hbi, hbj] at hev
          exact hev.2.symm
      | false =>
          simp only [hadj, Bool.false_eq_true, ↓reduceIte, evalCfg, hbi, hbj,
            Bool.not_eq_true'] at hev
          exact hev.2.symm
  · intro hp φ hφ
    obtain ⟨i, _, hmap⟩ := List.mem_flatMap.mp hφ
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hmap
    cases hai : a i with
    | none => rfl
    | some u₁ =>
        cases haj : a j with
        | none => rfl
        | some u₂ =>
            have hbi_s : (b i).isSome = true := by rw [← hdom i, hai]; rfl
            have hbj_s : (b j).isSome = true := by rw [← hdom j, haj]; rfl
            cases hbi : b i with
            | none => rw [hbi] at hbi_s; cases hbi_s
            | some v₁ =>
                cases hbj : b j with
                | none => rw [hbj] at hbj_s; cases hbj_s
                | some v₂ =>
                    obtain ⟨heq, hadj⟩ := hp i j u₁ v₁ u₂ v₂
                      (by dsimp only [combineCfg]; rw [hai, hbi])
                      (by dsimp only [combineCfg]; rw [haj, hbj])
                    dsimp only [evalCfg]
                    rw [Bool.and_eq_true]
                    refine ⟨?_, ?_⟩
                    · by_cases hu : u₁ = u₂
                      · simp only [hu, ↓reduceIte, evalCfg, hbi, hbj, decide_eq_true (heq.mp hu)]
                      · simp only [hu, ↓reduceIte, evalCfg, hbi, hbj,
                          decide_eq_false (fun hv => hu (heq.mpr hv)), Bool.not_false]
                    · cases hg : G.adj u₁ u₂ with
                      | true =>
                          simp only [↓reduceIte, evalCfg, hbi, hbj]
                          rw [← hadj, hg]
                      | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte, evalCfg, hbi, hbj]
                          rw [← hadj, hg]; rfl

/-- Quantifier rank of `charFormula G k r a` is at most `r`. -/
theorem charFormula_qrank {n k : Nat} (G : SimpleGraphSpec n) :
    ∀ (r : Nat) (a : OneCfg n k), (charFormula G k r a).qrank ≤ r
  | 0, a => atomicCharFormula_qrank G a
  | r + 1, a => by
      dsimp only [charFormula, CountingFormula.qrank]
      refine Nat.max_le.mpr ⟨Nat.le_trans (charFormula_qrank G r a) (Nat.le_succ r), ?_⟩
      refine qrank_bigConj_le fun φ hφ => ?_
      obtain ⟨i, _, hmap⟩ := List.mem_flatMap.mp hφ
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hmap
      dsimp only [exactCount, CountingFormula.qrank]
      have ih := charFormula_qrank G r (setOne a i (some u))
      omega

/-- Every free variable of `charFormula G k r a` is assigned in `a`. -/
theorem charFormula_validOn {n k : Nat} (G : SimpleGraphSpec n) :
    ∀ (r : Nat) (a : OneCfg n k), (charFormula G k r a).ValidOn a
  | 0, a => atomicCharFormula_validOn G a
  | r + 1, a => by
      intro x hx
      dsimp only [charFormula, CountingFormula.freeVars] at hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact charFormula_validOn G r a x h1
      · refine validOn_bigConj (fun φ hφ => ?_) x h2
        obtain ⟨i, _, hmap⟩ := List.mem_flatMap.mp hφ
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hmap
        intro y hy
        dsimp only [exactCount, CountingFormula.freeVars] at hy
        have hy' : y ∈ (charFormula G k r (setOne a i (some u))).freeVars ∧ y ≠ i := by
          rcases List.mem_append.mp hy with ha | hb
          · have hm := List.mem_filter.mp ha
            exact ⟨hm.1, of_decide_eq_true hm.2⟩
          · have hm := List.mem_filter.mp hb
            exact ⟨hm.1, of_decide_eq_true hm.2⟩
        have hv := charFormula_validOn G r (setOne a i (some u)) y hy'.1
        dsimp only [setOne] at hv
        simpa only [hy'.2, ↓reduceIte] using hv

/-- `charFormula G k r a` always evaluates to `true` on `(G, a)` itself. -/
theorem evalCfg_charFormula_self {n k : Nat} (G : SimpleGraphSpec n) :
    ∀ (r : Nat) (a : OneCfg n k), evalCfg G (charFormula G k r a) a = true
  | 0, a =>
      (evalCfg_atomicCharFormula_iff G G (fun _ => rfl)).mpr (isPartialIso_refl G a)
  | r + 1, a => by
      dsimp only [charFormula, evalCfg]
      rw [Bool.and_eq_true]
      refine ⟨evalCfg_charFormula_self G r a, (evalCfg_bigConj G _ a).mpr fun φ hφ => ?_⟩
      obtain ⟨i, _, hmap⟩ := List.mem_flatMap.mp hφ
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hmap
      dsimp only [exactCount, evalCfg]
      rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
      exact ⟨Nat.le_refl _, Nat.not_succ_le_self _⟩

/-- **Scott–Hintikka Characterization Theorem (`evalCfg_charFormula_iff`):**
For any graphs `G, H : SimpleGraphSpec n`, round `r`, and domain-matched assignments
`a, b : OneCfg n k`, `evalCfg H (charFormula G k r a) b = true` holds if and only if
`DuplicatorWinsRounds G H k r (combineCfg a b)`. -/
theorem evalCfg_charFormula_iff {n k : Nat} :
    ∀ (r : Nat) (G H : SimpleGraphSpec n) {a b : OneCfg n k},
      SameDom a b →
      (evalCfg H (charFormula G k r a) b = true ↔
        DuplicatorWinsRounds G H k r (combineCfg a b)) := by
  intro r
  induction r with
  | zero =>
      intro G H a b hdom
      exact evalCfg_atomicCharFormula_iff G H hdom
  | succ r ih =>
      intro G H a b hdom
      constructor
      · intro hev
        dsimp only [charFormula, evalCfg] at hev
        rw [Bool.and_eq_true] at hev
        have hprev := (ih G H hdom).mp hev.1
        refine ⟨hprev.partialIso, fun i => ?_⟩
        have hbig := (evalCfg_bigConj H _ b).mp hev.2
        let relG : Fin n → Fin n → Bool := fun u u' =>
          evalCfg G (charFormula G k r (setOne a i (some u))) (setOne a i (some u'))
        let relGH : Fin n → Fin n → Bool := fun u v =>
          evalCfg H (charFormula G k r (setOne a i (some u))) (setOne b i (some v))
        have hrelG_iff : ∀ u u', relG u u' = true ↔
            DuplicatorWinsRounds G G k r (combineCfg (setOne a i (some u)) (setOne a i (some u'))) :=
          fun u u' => ih G G (SameDom.setOne_some (fun _ => rfl) i u u')
        have hrelGH_iff : ∀ u v, relGH u v = true ↔
            DuplicatorWinsRounds G H k r (combineCfg (setOne a i (some u)) (setOne b i (some v))) :=
          fun u v => ih G H (hdom.setOne_some i u v)
        have hrefl : ∀ u, relG u u = true := fun u =>
          (hrelG_iff u u).mpr (DuplicatorWinsRounds.refl G r (setOne a i (some u)))
        have hsymm : ∀ u₁ u₂, relG u₁ u₂ = true → relG u₂ u₁ = true := by
          intro u₁ u₂ h12
          have hw := (hrelG_iff u₁ u₂).mp h12
          have hsw := hw.symm
          have hceq : swapCfg (combineCfg (setOne a i (some u₁)) (setOne a i (some u₂))) =
              combineCfg (setOne a i (some u₂)) (setOne a i (some u₁)) := by
            funext j; dsimp only [swapCfg, combineCfg, setOne]
            by_cases hji : j = i
            · simp [hji]
            · simp only [hji, ↓reduceIte]; cases a j <;> rfl
          rw [hceq] at hsw
          exact (hrelG_iff u₂ u₁).mpr hsw
        have htrans : ∀ u₁ u₂ u₃, relG u₁ u₂ = true → relG u₂ u₃ = true → relG u₁ u₃ = true := by
          intro u₁ u₂ u₃ h12 h23
          exact (hrelG_iff u₁ u₃).mpr (DuplicatorWinsRounds.trans
            (SameDom.setOne_some (fun _ => rfl) i u₁ u₂)
            (SameDom.setOne_some (fun _ => rfl) i u₂ u₃)
            ((hrelG_iff u₁ u₂).mp h12) ((hrelG_iff u₂ u₃).mp h23))
        have hcompat : ∀ u₁ u₂ v, relG u₁ u₂ = true → relGH u₁ v = relGH u₂ v := by
          intro u₁ u₂ v h12
          cases h1v : relGH u₁ v with
          | true =>
              have hw := DuplicatorWinsRounds.trans
                (SameDom.setOne_some (fun _ => rfl) i u₂ u₁)
                (hdom.setOne_some i u₁ v)
                ((hrelG_iff u₂ u₁).mp (hsymm u₁ u₂ h12))
                ((hrelGH_iff u₁ v).mp h1v)
              exact ((hrelGH_iff u₂ v).mpr hw).symm
          | false =>
              cases h2v : relGH u₂ v with
              | false => rfl
              | true =>
                  have hw := DuplicatorWinsRounds.trans
                    (SameDom.setOne_some (fun _ => rfl) i u₁ u₂)
                    (hdom.setOne_some i u₂ v)
                    ((hrelG_iff u₁ u₂).mp h12)
                    ((hrelGH_iff u₂ v).mp h2v)
                  have ht := (hrelGH_iff u₁ v).mpr hw
                  rw [h1v] at ht; cases ht
        have hdifunc : ∀ u₁ u₂ v, relGH u₁ v = true → relGH u₂ v = true → relG u₁ u₂ = true := by
          intro u₁ u₂ v h1v h2v
          have hw2 := ((hrelGH_iff u₂ v).mp h2v).symm
          have hceq : swapCfg (combineCfg (setOne a i (some u₂)) (setOne b i (some v))) =
              combineCfg (setOne b i (some v)) (setOne a i (some u₂)) := by
            funext j; dsimp only [swapCfg, combineCfg, setOne]
            by_cases hji : j = i
            · simp [hji]
            · simp only [hji, ↓reduceIte]
              have hd := hdom j
              cases ha : a j <;> cases hb : b j <;> simp [ha, hb] at hd ⊢
          rw [hceq] at hw2
          have hdom_symm : SameDom b a := fun j => (hdom j).symm
          exact (hrelG_iff u₁ u₂).mpr (DuplicatorWinsRounds.trans
            (hdom.setOne_some i u₁ v) (hdom_symm.setOne_some i v u₂)
            ((hrelGH_iff u₁ v).mp h1v) hw2)
        have hsize : ∀ u, ((List.finRange n).filter (fun u' => relG u u')).length =
            ((List.finRange n).filter (fun v => relGH u v)).length := by
          intro u
          have hmem :
              exactCount ((List.finRange n).filter (fun u' => relG u u')).length i
                (charFormula G k r (setOne a i (some u))) ∈
              ((List.finRange k).flatMap fun i' =>
                (List.finRange n).map fun u' =>
                  let ψ := charFormula G k r (setOne a i' (some u'))
                  let c := ((List.finRange n).filter (fun u'' =>
                    evalCfg G ψ (setOne a i' (some u'')))).length
                  exactCount c i' ψ) :=
            List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩⟩
          have hex := hbig _ hmem
          dsimp only [exactCount, evalCfg] at hex
          rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
            decide_eq_false_iff_not] at hex
          dsimp only [relG, relGH] at hex ⊢
          omega
        obtain ⟨f, hf⟩ := bijection_of_class_size_match relG relGH hrefl hsymm htrans hcompat
          hdifunc hsize
        refine ⟨f, fun u => ?_⟩
        rw [setPebble_combineCfg_some]
        exact (hrelGH_iff u (f.toFun u)).mp (hf u)
      · intro hwin
        have hpres := duplicatorWinsRounds_preserves_countingFormula hwin
          (charFormula G k (r + 1) a) (charFormula_qrank G (r + 1) a)
          (by rw [cfgFst_combineCfg hdom]; exact charFormula_validOn G (r + 1) a)
        rw [cfgFst_combineCfg hdom, cfgSnd_combineCfg hdom, evalCfg_charFormula_self G (r + 1) a]
          at hpres
        exact hpres.symm

/-- Exact round-bounded equivalence between Hella's Bijective `k`-Pebble Game and `C^k`
indistinguishability up to quantifier rank `r`. -/
theorem duplicatorWinsRounds_iff_countingFormula {n k r : Nat}
    (G H : SimpleGraphSpec n) (cfg : PebbleConfig n k) :
    DuplicatorWinsRounds G H k r cfg ↔
      ∀ φ : CountingFormula k, φ.qrank ≤ r → φ.ValidOn (cfgFst cfg) →
        evalCfg G φ (cfgFst cfg) = evalCfg H φ (cfgSnd cfg) := by
  constructor
  · exact duplicatorWinsRounds_preserves_countingFormula
  · intro hall
    have hdom := cfgFst_sameDom_cfgSnd cfg
    have h1 := hall (charFormula G k r (cfgFst cfg)) (charFormula_qrank G r (cfgFst cfg))
      (charFormula_validOn G r (cfgFst cfg))
    rw [evalCfg_charFormula_self G r (cfgFst cfg)] at h1
    have h2 := (evalCfg_charFormula_iff r G H hdom).mp h1.symm
    rwa [combineCfg_fst_snd] at h2

/-! ## Section 4: Finite Round Stabilization & Exact `BijPebble ↔ C^k` Equivalence -/

/-- Enumerate all pairs `(u, v) : Fin n × Fin n` as `Option (Fin n × Fin n)` including `none`. -/
def allOptPairs (n : Nat) : List (Option (Fin n × Fin n)) :=
  none :: (List.finRange n).flatMap fun u => (List.finRange n).map fun v => some (u, v)

/-- Every `o : Option (Fin n × Fin n)` belongs to `allOptPairs n`. -/
theorem mem_allOptPairs {n : Nat} (o : Option (Fin n × Fin n)) : o ∈ allOptPairs n := by
  cases o with
  | none => exact List.mem_cons_self
  | some p =>
      exact List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨p.1, List.mem_finRange p.1,
          List.mem_map.mpr ⟨p.2, List.mem_finRange p.2, rfl⟩⟩)

/-- Enumerate all pebble configurations `PebbleConfig n k`. -/
def allPairConfigs (n : Nat) : (k : Nat) → List (PebbleConfig n k)
  | 0 => [fun i => Fin.elim0 i]
  | k + 1 =>
      (allOptPairs n).flatMap fun o =>
        (allPairConfigs n k).map fun rest =>
          fun i : Fin (k + 1) =>
            if h : i.val = 0 then o else rest ⟨i.val - 1, by omega⟩

/-- Every `cfg : PebbleConfig n k` belongs to `allPairConfigs n k`. -/
theorem mem_allPairConfigs {n : Nat} : ∀ {k : Nat} (cfg : PebbleConfig n k),
    cfg ∈ allPairConfigs n k
  | 0, cfg => by
      dsimp only [allPairConfigs]
      refine List.mem_singleton.mpr ?_
      funext i; exact Fin.elim0 i
  | k + 1, cfg => by
      dsimp only [allPairConfigs]
      refine List.mem_flatMap.mpr ⟨cfg ⟨0, Nat.zero_lt_succ k⟩, mem_allOptPairs _, ?_⟩
      let rest : PebbleConfig n k := fun j => cfg ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      refine List.mem_map.mpr ⟨rest, mem_allPairConfigs rest, ?_⟩
      funext i
      by_cases h0 : i.val = 0
      · have hi : i = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext h0
        subst hi; simp
      · simp only [h0, ↓reduceDIte, rest]
        congr 1; apply Fin.ext; dsimp only; omega

/-- Computable Boolean decider for `DuplicatorWinsRounds G H k r cfg`, via the Scott–Hintikka
characteristic formula. -/
def bijPebbleBool {n k : Nat} (G H : SimpleGraphSpec n) (r : Nat)
    (cfg : PebbleConfig n k) : Bool :=
  evalCfg H (charFormula G k r (cfgFst cfg)) (cfgSnd cfg)

/-- Exact correctness of `bijPebbleBool`. -/
theorem bijPebbleBool_eq_true_iff {n k : Nat} (G H : SimpleGraphSpec n) (r : Nat)
    (cfg : PebbleConfig n k) :
    bijPebbleBool G H r cfg = true ↔ DuplicatorWinsRounds G H k r cfg := by
  dsimp only [bijPebbleBool]
  have h := evalCfg_charFormula_iff r G H (cfgFst_sameDom_cfgSnd cfg)
  rwa [combineCfg_fst_snd] at h

/-- Number of configurations surviving `r` rounds of the bijective `k`-pebble game. -/
def survivingCount {n : Nat} (G H : SimpleGraphSpec n) (k r : Nat) : Nat :=
  ((allPairConfigs n k).filter (bijPebbleBool G H r)).length

private theorem filter_length_le_of_imp {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
      have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      dsimp only [List.filter]
      cases hp : p a with
      | false =>
          cases q a
          · exact ih'
          · simp only [List.length_cons]; omega
      | true =>
          have hq : q a = true := h a List.mem_cons_self hp
          simp only [hq, List.length_cons]
          omega

private theorem filter_length_lt_of_imp_strict {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true)
    (hstrict : ∃ a ∈ l, q a = true ∧ p a = false) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => obtain ⟨_, hm, _⟩ := hstrict; cases hm
  | cons x xs ih =>
      obtain ⟨a, ha, hqa, hpa⟩ := hstrict
      rcases List.mem_cons.mp ha with rfl | hmem
      · dsimp only [List.filter]
        rw [hpa, hqa]
        have hle := filter_length_le_of_imp xs p q (fun y hy => h y (List.mem_cons_of_mem _ hy))
        simp only [List.length_cons]; omega
      · have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) ⟨a, hmem, hqa, hpa⟩
        dsimp only [List.filter]
        cases hp : p x with
        | false =>
            cases q x
            · exact ih'
            · simp only [List.length_cons]; omega
        | true =>
            have hq : q x = true := h x List.mem_cons_self hp
            simp only [hq, List.length_cons]
            omega

/-- `survivingCount` is monotone non-increasing in `r`. -/
theorem survivingCount_antitone {n : Nat} (G H : SimpleGraphSpec n) (k r : Nat) :
    survivingCount G H k (r + 1) ≤ survivingCount G H k r := by
  refine filter_length_le_of_imp _ _ _ fun cfg _ h => ?_
  exact (bijPebbleBool_eq_true_iff G H r cfg).mpr
    (DuplicatorWinsRounds.of_le (Nat.le_succ r) ((bijPebbleBool_eq_true_iff G H (r + 1) cfg).mp h))

/-- Once `DuplicatorWinsRounds` stabilizes at round `r` (every `r`-round winner is an `(r + 1)`-round
winner), it remains invariant for all higher rounds `r + t`. -/
theorem duplicatorWinsRounds_fixedPoint {n k : Nat} {G H : SimpleGraphSpec n} {r : Nat}
    (hfix : ∀ cfg : PebbleConfig n k,
      DuplicatorWinsRounds G H k r cfg → DuplicatorWinsRounds G H k (r + 1) cfg) :
    ∀ t : Nat, ∀ cfg : PebbleConfig n k,
      DuplicatorWinsRounds G H k r cfg → DuplicatorWinsRounds G H k (r + t) cfg
  | 0, _, hw => hw
  | t + 1, cfg, hw => by
      have hw1 := hfix cfg hw
      have hsucc : r + (t + 1) = (r + t) + 1 := by omega
      rw [hsucc]
      refine ⟨hw.partialIso, fun i => ?_⟩
      obtain ⟨f, hf⟩ := hw1.2 i
      exact ⟨f, fun u => duplicatorWinsRounds_fixedPoint hfix t _ (hf u)⟩

/-- Pigeonhole stabilization: there exists a stabilization round `r₀ ≤ (allPairConfigs n k).length`
where `DuplicatorWinsRounds` reaches its exact fixed point. -/
theorem exists_stabilization_round {n k : Nat} (G H : SimpleGraphSpec n) :
    ∃ r₀ ≤ (allPairConfigs n k).length,
      ∀ cfg : PebbleConfig n k,
        DuplicatorWinsRounds G H k r₀ cfg → DuplicatorWinsRounds G H k (r₀ + 1) cfg := by
  have hdec : ∀ m : Nat,
      (∀ r < m, ∃ cfg : PebbleConfig n k,
        DuplicatorWinsRounds G H k r cfg ∧ ¬ DuplicatorWinsRounds G H k (r + 1) cfg) →
      survivingCount G H k m + m ≤ survivingCount G H k 0 := by
    intro m
    induction m with
    | zero => intro _; omega
    | succ m ih =>
        intro hall
        have hm := ih (fun r hr => hall r (Nat.lt_succ_of_lt hr))
        obtain ⟨cfg, hwin, hnwin⟩ := hall m (Nat.lt_succ_self m)
        have hlt : survivingCount G H k (m + 1) < survivingCount G H k m := by
          refine filter_length_lt_of_imp_strict (allPairConfigs n k)
            (bijPebbleBool G H (m + 1)) (bijPebbleBool G H m)
            (fun c _ hc => (bijPebbleBool_eq_true_iff G H m c).mpr
              (DuplicatorWinsRounds.of_le (Nat.le_succ m)
                ((bijPebbleBool_eq_true_iff G H (m + 1) c).mp hc)))
            ⟨cfg, mem_allPairConfigs cfg,
              (bijPebbleBool_eq_true_iff G H m cfg).mpr hwin, ?_⟩
          cases hb : bijPebbleBool G H (m + 1) cfg with
          | false => rfl
          | true => exact False.elim (hnwin ((bijPebbleBool_eq_true_iff G H (m + 1) cfg).mp hb))
        omega
  let N := (allPairConfigs n k).length
  have hle0 : survivingCount G H k 0 ≤ N := List.length_filter_le _ _
  have hex : ∃ r ≤ N, survivingCount G H k (r + 1) = survivingCount G H k r := by
    by_contra hnone
    have hall : ∀ r < N + 1, ∃ cfg : PebbleConfig n k,
        DuplicatorWinsRounds G H k r cfg ∧ ¬ DuplicatorWinsRounds G H k (r + 1) cfg := by
      intro r hr
      have hne : survivingCount G H k (r + 1) ≠ survivingCount G H k r :=
        fun heq => hnone ⟨r, Nat.le_of_lt_succ hr, heq⟩
      have hlt : survivingCount G H k (r + 1) < survivingCount G H k r :=
        Nat.lt_of_le_of_ne (survivingCount_antitone G H k r) hne
      by_contra hno
      have hge : survivingCount G H k r ≤ survivingCount G H k (r + 1) := by
        refine filter_length_le_of_imp _ _ _ fun c _ hc => ?_
        have hwr := (bijPebbleBool_eq_true_iff G H r c).mp hc
        by_contra hnb
        have hnwr : ¬ DuplicatorWinsRounds G H k (r + 1) c := fun h1 =>
          hnb ((bijPebbleBool_eq_true_iff G H (r + 1) c).mpr h1)
        exact hno ⟨c, hwr, hnwr⟩
      omega
    have hbd := hdec (N + 1) hall
    omega
  obtain ⟨r₀, hr₀, heq⟩ := hex
  refine ⟨r₀, hr₀, fun cfg hw => ?_⟩
  by_contra hnw
  have hlt : survivingCount G H k (r₀ + 1) < survivingCount G H k r₀ := by
    refine filter_length_lt_of_imp_strict (allPairConfigs n k)
      (bijPebbleBool G H (r₀ + 1)) (bijPebbleBool G H r₀)
      (fun c _ hc => (bijPebbleBool_eq_true_iff G H r₀ c).mpr
        (DuplicatorWinsRounds.of_le (Nat.le_succ r₀)
          ((bijPebbleBool_eq_true_iff G H (r₀ + 1) c).mp hc)))
      ⟨cfg, mem_allPairConfigs cfg, (bijPebbleBool_eq_true_iff G H r₀ cfg).mpr hw, ?_⟩
    cases hb : bijPebbleBool G H (r₀ + 1) cfg with
    | false => rfl
    | true => exact False.elim (hnw ((bijPebbleBool_eq_true_iff G H (r₀ + 1) cfg).mp hb))
  omega

/-- Round-bounded survival up to `(allPairConfigs n k).length` rounds implies infinite-horizon
survival `DuplicatorWinsAllRounds G H k cfg`. -/
theorem duplicatorWinsAllRounds_of_bounded {n k : Nat} {G H : SimpleGraphSpec n}
    {cfg : PebbleConfig n k}
    (h : DuplicatorWinsRounds G H k (allPairConfigs n k).length cfg) :
    DuplicatorWinsAllRounds G H k cfg := by
  obtain ⟨r₀, hr₀, hfix⟩ := exists_stabilization_round (k := k) G H
  have hwr0 : DuplicatorWinsRounds G H k r₀ cfg := DuplicatorWinsRounds.of_le hr₀ h
  intro r
  by_cases hle : r ≤ r₀
  · exact DuplicatorWinsRounds.of_le hle hwr0
  · have hsum : r = r₀ + (r - r₀) := by omega
    rw [hsum]
    exact duplicatorWinsRounds_fixedPoint hfix (r - r₀) cfg hwr0

/-- Infinite-horizon survival `DuplicatorWinsAllRounds G H k startCfg` yields an explicit
winning strategy `BijPebbleStrategyFrom G H k startCfg`. -/
theorem duplicatorWinsAllRounds_iff_strategyFrom {n k : Nat} (G H : SimpleGraphSpec n)
    (startCfg : PebbleConfig n k) :
    DuplicatorWinsAllRounds G H k startCfg ↔ Nonempty (BijPebbleStrategyFrom G H k startCfg) := by
  constructor
  · intro hall
    obtain ⟨r₀, hr₀, hfix⟩ := exists_stabilization_round (k := k) G H
    refine ⟨{
      Win := fun cfg => DuplicatorWinsRounds G H k r₀ cfg
      start_win := hall r₀
      win_partialIso := fun _ hw => hw.partialIso
      win_step := fun cfg hw i => (hfix cfg hw).2 i
    }⟩
  · intro ⟨S⟩
    exact S.wins_all_rounds

/-- **Hella's Theorem (`duplicatorWinsBijPebble_iff_countingLogicEquiv`):**
Two `n`-vertex simple graphs `G, H` are `C^k`-indistinguishable (`CountingLogicEquiv G H k`)
if and only if Duplicator has a winning strategy in Hella's Bijective `k`-Pebble Game
(`DuplicatorWinsBijPebble G H k`). -/
theorem duplicatorWinsBijPebble_iff_countingLogicEquiv {n : Nat}
    (G H : SimpleGraphSpec n) (k : Nat) :
    DuplicatorWinsBijPebble G H k ↔ CountingLogicEquiv G H k := by
  dsimp only [DuplicatorWinsBijPebble, BijPebbleStrategy, CountingLogicEquiv, evalSentence]
  rw [← duplicatorWinsAllRounds_iff_strategyFrom]
  have hfst : cfgFst (emptyConfig n k) = emptyOneCfg n k := rfl
  have hsnd : cfgSnd (emptyConfig n k) = emptyOneCfg n k := rfl
  constructor
  · intro hall φ hsent
    have hval : φ.ValidOn (cfgFst (emptyConfig n k)) := by
      intro i hi; rw [hsent] at hi; cases hi
    exact duplicatorWinsRounds_preserves_countingFormula (hall φ.qrank) φ (Nat.le_refl _) hval
  · intro hck r
    rw [duplicatorWinsRounds_iff_countingFormula]
    intro φ _ hval
    have hsent : φ.IsSentence := by
      dsimp only [CountingFormula.IsSentence]
      cases hfv : φ.freeVars with
      | nil => rfl
      | cons i _ =>
          have hi := hval i (by rw [hfv]; exact List.mem_cons_self)
          rw [hfst] at hi; cases hi
    exact hck φ hsent

/-! ## Section 5: Oblivious `k`-Dimensional Weisfeiler–Leman (`k-OWL`) & Exact Equivalence -/

/-- Canonical color tree for oblivious `k`-dimensional Weisfeiler–Leman (`k-OWL`) refinement:
`base` stores the atomic equality/adjacency bit-vectors of a `k`-tuple; `step` stores the
previous color together with the sorted neighbor-color lists for each coordinate `i : Fin k`. -/
inductive WLColor where
  | base (eqBits adjBits : List Bool)
  | step (prev : WLColor) (buckets : List (List WLColor))

/-- Lexicographic comparator on lists given an element comparator. -/
def cmpList {α : Type} (cmp : α → α → Ordering) : List α → List α → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
      match cmp x y with
      | .eq => cmpList cmp xs ys
      | o => o

/-- Boolean comparator (`false < true`). -/
def cmpBool : Bool → Bool → Ordering
  | false, false => .eq
  | false, true => .lt
  | true, false => .gt
  | true, true => .eq

mutual
/-- Structural strict linear order comparator on `WLColor`. -/
def wlCmp : WLColor → WLColor → Ordering
  | .base e₁ a₁, .base e₂ a₂ =>
      match cmpList cmpBool e₁ e₂ with
      | .eq => cmpList cmpBool a₁ a₂
      | o => o
  | .base _ _, .step _ _ => .lt
  | .step _ _, .base _ _ => .gt
  | .step p₁ b₁, .step p₂ b₂ =>
      match wlCmp p₁ p₂ with
      | .eq => wlCmpBuckets b₁ b₂
      | o => o

/-- Lexicographic comparator on `List WLColor`. -/
def wlCmpList : List WLColor → List WLColor → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys =>
      match wlCmp x y with
      | .eq => wlCmpList xs ys
      | o => o

/-- Lexicographic comparator on `List (List WLColor)`. -/
def wlCmpBuckets : List (List WLColor) → List (List WLColor) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | l₁ :: r₁, l₂ :: r₂ =>
      match wlCmpList l₁ l₂ with
      | .eq => wlCmpBuckets r₁ r₂
      | o => o
end

private theorem cmpBool_eq_iff (a b : Bool) : cmpBool a b = .eq ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem cmpBool_gt_iff_lt (a b : Bool) : cmpBool a b = .gt ↔ cmpBool b a = .lt := by
  cases a <;> cases b <;> decide

private theorem cmpBool_trans (a b c : Bool) :
    cmpBool a b = .lt → cmpBool b c = .lt → cmpBool a c = .lt := by
  cases a <;> cases b <;> cases c <;> decide

private theorem cmpList_bool_eq_iff : ∀ xs ys : List Bool, cmpList cmpBool xs ys = .eq ↔ xs = ys
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | _ :: _, [] => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | x :: xs, y :: ys => by
      dsimp only [cmpList]
      cases hxy : cmpBool x y with
      | lt =>
          exact ⟨(fun h => by cases h), (fun h => by
            cases h; have := (cmpBool_eq_iff x x).mpr rfl; rw [hxy] at this; cases this)⟩
      | gt =>
          exact ⟨(fun h => by cases h), (fun h => by
            cases h; have := (cmpBool_eq_iff x x).mpr rfl; rw [hxy] at this; cases this)⟩
      | eq =>
          have := (cmpBool_eq_iff x y).mp hxy; subst this
          rw [cmpList_bool_eq_iff xs ys]
          exact ⟨(fun h => by subst h; rfl), (fun h => by cases h; rfl)⟩

private theorem cmpList_bool_gt_iff_lt :
    ∀ xs ys : List Bool, cmpList cmpBool xs ys = .gt ↔ cmpList cmpBool ys xs = .lt
  | [], [] => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | [], _ :: _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | _ :: _, [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | x :: xs, y :: ys => by
      dsimp only [cmpList]
      cases hxy : cmpBool x y with
      | lt =>
          have hyx : cmpBool y x = .gt := (cmpBool_gt_iff_lt y x).mpr hxy
          rw [hyx]; exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      | gt =>
          have hyx : cmpBool y x = .lt := (cmpBool_gt_iff_lt x y).mp hxy
          rw [hyx]; exact ⟨fun _ => rfl, fun _ => rfl⟩
      | eq =>
          have := (cmpBool_eq_iff x y).mp hxy; subst this
          rw [(cmpBool_eq_iff x x).mpr rfl]
          exact cmpList_bool_gt_iff_lt xs ys

private theorem cmpList_bool_trans :
    ∀ xs ys zs : List Bool,
      cmpList cmpBool xs ys = .lt → cmpList cmpBool ys zs = .lt → cmpList cmpBool xs zs = .lt
  | [], [], [], _, h2 => by cases h2
  | [], _ :: _, [], _, h2 => by cases h2
  | [], _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
      dsimp only [cmpList] at h1 h2 ⊢
      cases hxy : cmpBool x y with
      | gt => rw [hxy] at h1; cases h1
      | eq =>
          have := (cmpBool_eq_iff x y).mp hxy; subst this; rw [hxy] at h1
          cases hxz : cmpBool x z with
          | lt => rfl
          | gt => rw [hxz] at h2; cases h2
          | eq => rw [hxz] at h2; exact cmpList_bool_trans xs ys zs h1 h2
      | lt =>
          cases hyz : cmpBool y z with
          | gt => rw [hyz] at h2; cases h2
          | eq => have := (cmpBool_eq_iff y z).mp hyz; subst this; rw [hxy]
          | lt => rw [cmpBool_trans x y z hxy hyz]

mutual
/-- `wlCmp c₁ c₂ = .eq` iff `c₁ = c₂`. -/
theorem wlCmp_eq_iff : ∀ c₁ c₂ : WLColor, wlCmp c₁ c₂ = .eq ↔ c₁ = c₂
  | .base e₁ a₁, .base e₂ a₂ => by
      dsimp only [wlCmp]
      cases he : cmpList cmpBool e₁ e₂ with
      | lt =>
          exact ⟨(fun h => by cases h), (fun h => by
            cases h; have := (cmpList_bool_eq_iff e₁ e₁).mpr rfl; rw [he] at this; cases this)⟩
      | gt =>
          exact ⟨(fun h => by cases h), (fun h => by
            cases h; have := (cmpList_bool_eq_iff e₁ e₁).mpr rfl; rw [he] at this; cases this)⟩
      | eq =>
          have := (cmpList_bool_eq_iff e₁ e₂).mp he; subst this
          rw [cmpList_bool_eq_iff a₁ a₂]
          exact ⟨(fun h => by subst h; rfl), (fun h => by cases h; rfl)⟩
  | .base _ _, .step _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | .step _ _, .base _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | .step p₁ b₁, .step p₂ b₂ => by
      dsimp only [wlCmp]
      cases hp : wlCmp p₁ p₂ with
      | lt =>
          exact ⟨(fun h => by cases h), (fun h => by
            cases h; have := (wlCmp_eq_iff p₁ p₁).mpr rfl; rw [hp] at this; cases this)⟩
      | gt =>
          exact ⟨(fun h => by cases h), (fun h => by
            cases h; have := (wlCmp_eq_iff p₁ p₁).mpr rfl; rw [hp] at this; cases this)⟩
      | eq =>
          have := (wlCmp_eq_iff p₁ p₂).mp hp; subst this
          rw [wlCmpBuckets_eq_iff b₁ b₂]
          exact ⟨(fun h => by subst h; rfl), (fun h => by cases h; rfl)⟩

/-- `wlCmpList xs ys = .eq` iff `xs = ys`. -/
theorem wlCmpList_eq_iff : ∀ xs ys : List WLColor, wlCmpList xs ys = .eq ↔ xs = ys
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | _ :: _, [] => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | x :: xs, y :: ys => by
      dsimp only [wlCmpList]
      cases hxy : wlCmp x y with
      | lt =>
          exact ⟨(fun h => by cases h), (fun h => by
            cases h; have := (wlCmp_eq_iff x x).mpr rfl; rw [hxy] at this; cases this)⟩
      | gt =>
          exact ⟨(fun h => by cases h), (fun h => by
            cases h; have := (wlCmp_eq_iff x x).mpr rfl; rw [hxy] at this; cases this)⟩
      | eq =>
          have := (wlCmp_eq_iff x y).mp hxy; subst this
          rw [wlCmpList_eq_iff xs ys]
          exact ⟨(fun h => by subst h; rfl), (fun h => by cases h; rfl)⟩

/-- `wlCmpBuckets b₁ b₂ = .eq` iff `b₁ = b₂`. -/
theorem wlCmpBuckets_eq_iff :
    ∀ b₁ b₂ : List (List WLColor), wlCmpBuckets b₁ b₂ = .eq ↔ b₁ = b₂
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | _ :: _, [] => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | l₁ :: r₁, l₂ :: r₂ => by
      dsimp only [wlCmpBuckets]
      cases hll : wlCmpList l₁ l₂ with
      | lt =>
          exact ⟨(fun h => by cases h), (fun h => by
            cases h; have := (wlCmpList_eq_iff l₁ l₁).mpr rfl; rw [hll] at this; cases this)⟩
      | gt =>
          exact ⟨(fun h => by cases h), (fun h => by
            cases h; have := (wlCmpList_eq_iff l₁ l₁).mpr rfl; rw [hll] at this; cases this)⟩
      | eq =>
          have := (wlCmpList_eq_iff l₁ l₂).mp hll; subst this
          rw [wlCmpBuckets_eq_iff r₁ r₂]
          exact ⟨(fun h => by subst h; rfl), (fun h => by cases h; rfl)⟩
end

/-- Computable decidable equality on `WLColor` derived from `wlCmp`. -/
instance : DecidableEq WLColor := fun c₁ c₂ =>
  if h : wlCmp c₁ c₂ = .eq then
    isTrue ((wlCmp_eq_iff c₁ c₂).mp h)
  else
    isFalse (fun heq => h ((wlCmp_eq_iff c₁ c₂).mpr heq))

mutual
/-- Skew-symmetry of `wlCmp`: `wlCmp c₁ c₂ = .gt ↔ wlCmp c₂ c₁ = .lt`. -/
theorem wlCmp_gt_iff_lt (c₁ c₂ : WLColor) : wlCmp c₁ c₂ = .gt ↔ wlCmp c₂ c₁ = .lt :=
  match c₁, c₂ with
  | .base e₁ a₁, .base e₂ a₂ => by
      dsimp only [wlCmp]
      cases he : cmpList cmpBool e₁ e₂ with
      | lt =>
          rw [(cmpList_bool_gt_iff_lt e₂ e₁).mpr he]
          exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      | gt =>
          rw [(cmpList_bool_gt_iff_lt e₁ e₂).mp he]
          exact ⟨fun _ => rfl, fun _ => rfl⟩
      | eq =>
          have := (cmpList_bool_eq_iff e₁ e₂).mp he; subst this
          rw [(cmpList_bool_eq_iff e₁ e₁).mpr rfl]
          exact cmpList_bool_gt_iff_lt a₁ a₂
  | .base _ _, .step _ _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | .step _ _, .base _ _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | .step p₁ b₁, .step p₂ b₂ => by
      dsimp only [wlCmp]
      cases hp : wlCmp p₁ p₂ with
      | lt =>
          rw [(wlCmp_gt_iff_lt p₂ p₁).mpr hp]
          exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      | gt =>
          rw [(wlCmp_gt_iff_lt p₁ p₂).mp hp]
          exact ⟨fun _ => rfl, fun _ => rfl⟩
      | eq =>
          have := (wlCmp_eq_iff p₁ p₂).mp hp; subst this
          rw [(wlCmp_eq_iff p₁ p₁).mpr rfl]
          exact wlCmpBuckets_gt_iff_lt b₁ b₂
termination_by sizeOf c₁ + sizeOf c₂

/-- Skew-symmetry of `wlCmpList`. -/
theorem wlCmpList_gt_iff_lt (xs ys : List WLColor) :
    wlCmpList xs ys = .gt ↔ wlCmpList ys xs = .lt :=
  match xs, ys with
  | [], [] => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | [], _ :: _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | _ :: _, [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | x :: xs, y :: ys => by
      dsimp only [wlCmpList]
      cases hxy : wlCmp x y with
      | lt =>
          rw [(wlCmp_gt_iff_lt y x).mpr hxy]
          exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      | gt =>
          rw [(wlCmp_gt_iff_lt x y).mp hxy]
          exact ⟨fun _ => rfl, fun _ => rfl⟩
      | eq =>
          have := (wlCmp_eq_iff x y).mp hxy; subst this
          rw [(wlCmp_eq_iff x x).mpr rfl]
          exact wlCmpList_gt_iff_lt xs ys
termination_by sizeOf xs + sizeOf ys

/-- Skew-symmetry of `wlCmpBuckets`. -/
theorem wlCmpBuckets_gt_iff_lt (b₁ b₂ : List (List WLColor)) :
    wlCmpBuckets b₁ b₂ = .gt ↔ wlCmpBuckets b₂ b₁ = .lt :=
  match b₁, b₂ with
  | [], [] => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | [], _ :: _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | _ :: _, [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | l₁ :: r₁, l₂ :: r₂ => by
      dsimp only [wlCmpBuckets]
      cases hll : wlCmpList l₁ l₂ with
      | lt =>
          rw [(wlCmpList_gt_iff_lt l₂ l₁).mpr hll]
          exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      | gt =>
          rw [(wlCmpList_gt_iff_lt l₁ l₂).mp hll]
          exact ⟨fun _ => rfl, fun _ => rfl⟩
      | eq =>
          have := (wlCmpList_eq_iff l₁ l₂).mp hll; subst this
          rw [(wlCmpList_eq_iff l₁ l₁).mpr rfl]
          exact wlCmpBuckets_gt_iff_lt r₁ r₂
termination_by sizeOf b₁ + sizeOf b₂
end

/-- Antisymmetry of `wlCmp`: `wlCmp c₁ c₂ = .lt → wlCmp c₂ c₁ = .gt`. -/
theorem wlCmp_antisymm (c₁ c₂ : WLColor) : wlCmp c₁ c₂ = .lt → wlCmp c₂ c₁ = .gt :=
  (wlCmp_gt_iff_lt c₂ c₁).mpr

mutual
/-- Transitivity of `wlCmp`: `wlCmp c₁ c₂ = .lt → wlCmp c₂ c₃ = .lt → wlCmp c₁ c₃ = .lt`. -/
theorem wlCmp_trans :
    ∀ c₁ c₂ c₃ : WLColor, wlCmp c₁ c₂ = .lt → wlCmp c₂ c₃ = .lt → wlCmp c₁ c₃ = .lt
  | .base e₁ a₁, .base e₂ a₂, .base e₃ a₃, h12, h23 => by
      dsimp only [wlCmp] at h12 h23 ⊢
      cases he12 : cmpList cmpBool e₁ e₂ with
      | gt => rw [he12] at h12; cases h12
      | eq =>
          have := (cmpList_bool_eq_iff e₁ e₂).mp he12; subst this; rw [he12] at h12
          cases he23 : cmpList cmpBool e₁ e₃ with
          | lt => rfl
          | gt => rw [he23] at h23; cases h23
          | eq => rw [he23] at h23; exact cmpList_bool_trans a₁ a₂ a₃ h12 h23
      | lt =>
          cases he23 : cmpList cmpBool e₂ e₃ with
          | gt => rw [he23] at h23; cases h23
          | eq => have := (cmpList_bool_eq_iff e₂ e₃).mp he23; subst this; rw [he12]
          | lt => rw [cmpList_bool_trans e₁ e₂ e₃ he12 he23]
  | .base _ _, .base _ _, .step _ _, _, _ => rfl
  | .base _ _, .step _ _, .base _ _, _, h23 => by cases h23
  | .base _ _, .step _ _, .step _ _, _, _ => rfl
  | .step _ _, .base _ _, _, h12, _ => by cases h12
  | .step _ _, .step _ _, .base _ _, _, h23 => by cases h23
  | .step p₁ b₁, .step p₂ b₂, .step p₃ b₃, h12, h23 => by
      dsimp only [wlCmp] at h12 h23 ⊢
      cases hp12 : wlCmp p₁ p₂ with
      | gt => rw [hp12] at h12; cases h12
      | eq =>
          have := (wlCmp_eq_iff p₁ p₂).mp hp12; subst this; rw [hp12] at h12
          cases hp23 : wlCmp p₁ p₃ with
          | lt => rfl
          | gt => rw [hp23] at h23; cases h23
          | eq => rw [hp23] at h23; exact wlCmpBuckets_trans b₁ b₂ b₃ h12 h23
      | lt =>
          cases hp23 : wlCmp p₂ p₃ with
          | gt => rw [hp23] at h23; cases h23
          | eq => have := (wlCmp_eq_iff p₂ p₃).mp hp23; subst this; rw [hp12]
          | lt => rw [wlCmp_trans p₁ p₂ p₃ hp12 hp23]

/-- Transitivity of `wlCmpList`. -/
theorem wlCmpList_trans :
    ∀ xs ys zs : List WLColor,
      wlCmpList xs ys = .lt → wlCmpList ys zs = .lt → wlCmpList xs zs = .lt
  | [], [], [], _, h2 => by cases h2
  | [], _ :: _, [], _, h2 => by cases h2
  | [], _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
      dsimp only [wlCmpList] at h1 h2 ⊢
      cases hxy : wlCmp x y with
      | gt => rw [hxy] at h1; cases h1
      | eq =>
          have := (wlCmp_eq_iff x y).mp hxy; subst this; rw [hxy] at h1
          cases hxz : wlCmp x z with
          | lt => rfl
          | gt => rw [hxz] at h2; cases h2
          | eq => rw [hxz] at h2; exact wlCmpList_trans xs ys zs h1 h2
      | lt =>
          cases hyz : wlCmp y z with
          | gt => rw [hyz] at h2; cases h2
          | eq => have := (wlCmp_eq_iff y z).mp hyz; subst this; rw [hxy]
          | lt => rw [wlCmp_trans x y z hxy hyz]

/-- Transitivity of `wlCmpBuckets`. -/
theorem wlCmpBuckets_trans :
    ∀ b₁ b₂ b₃ : List (List WLColor),
      wlCmpBuckets b₁ b₂ = .lt → wlCmpBuckets b₂ b₃ = .lt → wlCmpBuckets b₁ b₃ = .lt
  | [], [], [], _, h2 => by cases h2
  | [], _ :: _, [], _, h2 => by cases h2
  | [], _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2
  | l₁ :: r₁, l₂ :: r₂, l₃ :: r₃, h1, h2 => by
      dsimp only [wlCmpBuckets] at h1 h2 ⊢
      cases hl12 : wlCmpList l₁ l₂ with
      | gt => rw [hl12] at h1; cases h1
      | eq =>
          have := (wlCmpList_eq_iff l₁ l₂).mp hl12; subst this; rw [hl12] at h1
          cases hl23 : wlCmpList l₁ l₃ with
          | lt => rfl
          | gt => rw [hl23] at h2; cases h2
          | eq => rw [hl23] at h2; exact wlCmpBuckets_trans r₁ r₂ r₃ h1 h2
      | lt =>
          cases hl23 : wlCmpList l₂ l₃ with
          | gt => rw [hl23] at h2; cases h2
          | eq => have := (wlCmpList_eq_iff l₂ l₃).mp hl23; subst this; rw [hl12]
          | lt => rw [wlCmpList_trans l₁ l₂ l₃ hl12 hl23]
end

/-- Insert a `WLColor` into a `wlCmp`-sorted list. -/
def insertWL (c : WLColor) : List WLColor → List WLColor
  | [] => [c]
  | x :: xs =>
      match wlCmp c x with
      | .gt => x :: insertWL c xs
      | _ => c :: x :: xs

/-- Canonical insertion sort on `List WLColor`. -/
def sortWL : List WLColor → List WLColor
  | [] => []
  | c :: cs => insertWL c (sortWL cs)

/-- Non-decreasing (`wlCmp x y ≠ .gt`) sortedness predicate for `List WLColor`. -/
def IsSortedWL : List WLColor → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => wlCmp x y ≠ .gt ∧ IsSortedWL (y :: rest)

private theorem count_insertWL (c x : WLColor) (xs : List WLColor) :
    (insertWL c xs).count x = (if x = c then 1 else 0) + xs.count x := by
  induction xs with
  | nil =>
      dsimp only [insertWL]
      by_cases h : x = c
      · subst h; simp only [List.count_cons_self, List.count_nil, ↓reduceIte]
      · simp only [List.count_cons_of_ne (Ne.symm h), List.count_nil, h, ↓reduceIte]
  | cons y ys ih =>
      dsimp only [insertWL]
      cases hcy : wlCmp c y with
      | gt =>
          by_cases hxy : x = y
          · subst hxy; simp only [List.count_cons_self, ih]; omega
          · simp only [List.count_cons_of_ne (Ne.symm hxy), ih]
      | lt =>
          by_cases hxc : x = c
          · subst hxc; simp only [List.count_cons_self, ↓reduceIte]; omega
          · simp only [List.count_cons_of_ne (Ne.symm hxc), hxc, ↓reduceIte, Nat.zero_add]
      | eq =>
          by_cases hxc : x = c
          · subst hxc; simp only [List.count_cons_self, ↓reduceIte]; omega
          · simp only [List.count_cons_of_ne (Ne.symm hxc), hxc, ↓reduceIte, Nat.zero_add]

/-- `sortWL` preserves exact multiplicity of every `WLColor`. -/
theorem count_sortWL (xs : List WLColor) (x : WLColor) :
    (sortWL xs).count x = xs.count x := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
      dsimp only [sortWL]
      rw [count_insertWL, ih]
      by_cases h : x = c
      · subst h; simp only [List.count_cons_self, ↓reduceIte]; omega
      · simp only [List.count_cons_of_ne (Ne.symm h), h, ↓reduceIte, Nat.zero_add]

private theorem isSortedWL_insertWL (c : WLColor) :
    ∀ xs, IsSortedWL xs → IsSortedWL (insertWL c xs)
  | [], _ => trivial
  | [y], _ => by
      dsimp only [insertWL]
      cases hcy : wlCmp c y with
      | lt => exact ⟨by rw [hcy]; decide, trivial⟩
      | eq => exact ⟨by rw [hcy]; decide, trivial⟩
      | gt => exact ⟨by rw [(wlCmp_gt_iff_lt c y).mp hcy]; decide, trivial⟩
  | y :: z :: rest, ⟨hyz, hrest⟩ => by
      dsimp only [insertWL]
      cases hcy : wlCmp c y with
      | lt => exact ⟨by rw [hcy]; decide, hyz, hrest⟩
      | eq => exact ⟨by rw [hcy]; decide, hyz, hrest⟩
      | gt =>
          have hsub := isSortedWL_insertWL c (z :: rest) hrest
          dsimp only [insertWL] at hsub ⊢
          cases hcz : wlCmp c z with
          | gt => rw [hcz] at hsub; exact ⟨hyz, hsub⟩
          | lt => rw [hcz] at hsub; exact ⟨by rw [(wlCmp_gt_iff_lt c y).mp hcy]; decide, hsub⟩
          | eq => rw [hcz] at hsub; exact ⟨by rw [(wlCmp_gt_iff_lt c y).mp hcy]; decide, hsub⟩

/-- `sortWL xs` is always `IsSortedWL`. -/
theorem isSortedWL_sortWL (xs : List WLColor) : IsSortedWL (sortWL xs) := by
  induction xs with
  | nil => trivial
  | cons c cs ih => exact isSortedWL_insertWL c (sortWL cs) ih

private theorem isSortedWL_head_le :
    ∀ {x : WLColor} {xs : List WLColor}, IsSortedWL (x :: xs) → ∀ y ∈ xs, wlCmp x y ≠ .gt
  | _, [], _, _, hy => by cases hy
  | x, z :: rest, ⟨hxz, hrest⟩, y, hy => by
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact hxz
      · have hzy := isSortedWL_head_le hrest y hmem
        intro hgt
        have hlt := (wlCmp_gt_iff_lt x y).mp hgt
        cases h1 : wlCmp x z with
        | gt => exact hxz h1
        | eq =>
            have := (wlCmp_eq_iff x z).mp h1; subst this
            exact hzy hgt
        | lt =>
            have hyz := wlCmp_trans y x z hlt h1
            exact hzy (wlCmp_antisymm y z hyz)

private theorem eq_of_isSortedWL_count_eq :
    ∀ {xs ys : List WLColor}, IsSortedWL xs → IsSortedWL ys →
      (∀ c, xs.count c = ys.count c) → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, _, hc => by
      have h := hc y
      simp only [List.count_nil, List.count_cons_self] at h
      omega
  | x :: xs, [], _, _, hc => by
      have h := hc x
      simp only [List.count_nil, List.count_cons_self] at h
      omega
  | x :: xs, y :: ys, hxs, hys, hc => by
      have hx_in : x ∈ y :: ys := by
        have hpos : 0 < (y :: ys).count x := by
          rw [← hc x, List.count_cons_self]; omega
        exact List.count_pos_iff.mp hpos
      have hy_in : y ∈ x :: xs := by
        have hpos : 0 < (x :: xs).count y := by
          rw [hc y, List.count_cons_self]; omega
        exact List.count_pos_iff.mp hpos
      have hxy : x = y := by
        rcases List.mem_cons.mp hx_in with h1 | h1
        · exact h1
        · rcases List.mem_cons.mp hy_in with h2 | h2
          · exact h2.symm
          · have h1' := isSortedWL_head_le hys x h1
            have h2' := isSortedWL_head_le hxs y h2
            cases hcmp : wlCmp x y with
            | eq => exact (wlCmp_eq_iff x y).mp hcmp
            | lt => exact False.elim (h1' (wlCmp_antisymm x y hcmp))
            | gt => exact False.elim (h2' hcmp)
      subst hxy
      congr 1
      have hxs' : IsSortedWL xs := by cases xs with | nil => trivial | cons _ _ => exact hxs.2
      have hys' : IsSortedWL ys := by cases ys with | nil => trivial | cons _ _ => exact hys.2
      refine eq_of_isSortedWL_count_eq hxs' hys' fun c => ?_
      have h := hc c
      simp only [List.count_cons] at h
      omega

/-- **Canonical Multiset Equality for `sortWL`:** `sortWL xs = sortWL ys` iff `xs` and `ys`
contain every `WLColor` with the exact same multiplicity. -/
theorem sortWL_eq_iff (xs ys : List WLColor) :
    sortWL xs = sortWL ys ↔ ∀ c : WLColor, xs.count c = ys.count c := by
  constructor
  · intro heq c
    rw [← count_sortWL xs c, ← count_sortWL ys c, heq]
  · intro hc
    refine eq_of_isSortedWL_count_eq (isSortedWL_sortWL xs) (isSortedWL_sortWL ys) fun c => ?_
    rw [count_sortWL, count_sortWL, hc c]

/-- Initial `0`-round `k-OWL` color of a `k`-tuple `a : Fin k → Fin n` in graph `G`. -/
def wlInit {n k : Nat} (G : SimpleGraphSpec n) (a : Fin k → Fin n) : WLColor :=
  WLColor.base
    ((List.finRange k).flatMap fun i => (List.finRange k).map fun j => decide (a i = a j))
    ((List.finRange k).flatMap fun i => (List.finRange k).map fun j => G.adj (a i) (a j))

/-- One oblivious `k`-WL (`k-OWL`) refinement step. -/
def wlStep {n k : Nat} (col : (Fin k → Fin n) → WLColor) (a : Fin k → Fin n) : WLColor :=
  WLColor.step (col a)
    ((List.finRange k).map fun i =>
      sortWL ((List.finRange n).map fun u => col (updateTuple a i u)))

/-- `r`-round oblivious `k`-dimensional Weisfeiler–Leman (`k-OWL`) color of a `k`-tuple `a`. -/
def wlColor {n : Nat} (G : SimpleGraphSpec n) (k : Nat) :
    Nat → (Fin k → Fin n) → WLColor
  | 0 => wlInit G
  | r + 1 => wlStep (wlColor G k r)

/-- Enumerate all `k`-tuples `Fin k → Fin n`. -/
def allTuples (n : Nat) : (k : Nat) → List (Fin k → Fin n)
  | 0 => [fun i => Fin.elim0 i]
  | k + 1 =>
      (List.finRange n).flatMap fun u =>
        (allTuples n k).map fun rest =>
          fun i : Fin (k + 1) =>
            if h : i.val = 0 then u else rest ⟨i.val - 1, by omega⟩

/-- Every `a : Fin k → Fin n` belongs to `allTuples n k`. -/
theorem mem_allTuples {n : Nat} : ∀ {k : Nat} (a : Fin k → Fin n), a ∈ allTuples n k
  | 0, a => by
      dsimp only [allTuples]
      refine List.mem_singleton.mpr ?_
      funext i; exact Fin.elim0 i
  | k + 1, a => by
      dsimp only [allTuples]
      refine List.mem_flatMap.mpr ⟨a ⟨0, Nat.zero_lt_succ k⟩, List.mem_finRange _, ?_⟩
      let rest : Fin k → Fin n := fun j => a ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      refine List.mem_map.mpr ⟨rest, mem_allTuples rest, ?_⟩
      funext i
      by_cases h0 : i.val = 0
      · have hi : i = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext h0
        subst hi; simp
      · simp only [h0, ↓reduceDIte, rest]
        congr 1; apply Fin.ext; dsimp only; omega

/-- `allTuples n k` is duplicate-free. -/
theorem nodup_allTuples {n : Nat} : ∀ k : Nat, (allTuples n k).Nodup
  | 0 => List.nodup_singleton _
  | k + 1 => by
      dsimp only [allTuples]
      rw [List.nodup_flatMap]
      refine ⟨fun u _ => (nodup_allTuples k).map (fun r₁ r₂ heq => ?_), ?_⟩
      · funext j
        have h := congrFun heq ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
        simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          Nat.add_sub_cancel] using h
      · refine (List.nodup_finRange n).imp ?_
        intro u₁ u₂ hne x hx₁ hx₂
        obtain ⟨r₁, _, rfl⟩ := List.mem_map.mp hx₁
        obtain ⟨r₂, _, heq⟩ := List.mem_map.mp hx₂
        have h0 := congrFun heq ⟨0, Nat.zero_lt_succ k⟩
        simp only [↓reduceDIte] at h0
        exact hne h0.symm

/-- Two `n`-vertex simple graphs `G, H` are `k-OWL`-indistinguishable if for every refinement
round `r`, the multiset of `k-OWL` colors on `V(G)^k` equals that on `V(H)^k`. -/
def KWLIndistinguishable {n : Nat} (G H : SimpleGraphSpec n) (k : Nat) : Prop :=
  ∀ r : Nat, ∀ c : WLColor,
    ((allTuples n k).filter (fun a => decide (wlColor G k r a = c))).length =
    ((allTuples n k).filter (fun b => decide (wlColor H k r b = c))).length

private theorem count_map_eq_filter_length {α β : Type} [DecidableEq β]
    (l : List α) (f : α → β) (c : β) :
    (l.map f).count c = (l.filter (fun x => decide (f x = c))).length := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
      rw [List.map_cons, List.filter_cons]
      by_cases h : f a = c
      · simp only [h, List.count_cons_self, decide_true, ↓reduceIte, List.length_cons, ih]
      · simp only [List.count_cons_of_ne h, decide_eq_false h, Bool.false_eq_true, ↓reduceIte, ih]

private theorem list_map_inj_getElem {α β : Type} (l : List α) (f g : α → β)
    (heq : l.map f = l.map g) : ∀ a ∈ l, f a = g a := by
  induction l with
  | nil => intro _ ha; cases ha
  | cons x xs ih =>
      simp only [List.map_cons, List.cons.injEq] at heq
      intro a ha
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact heq.1
      · exact ih heq.2 a hmem

/-- `0`-round `k-OWL` color equality is identical to `isPartialIso` on total `k`-tuples. -/
theorem wlInit_eq_iff_isPartialIso {n k : Nat} (G H : SimpleGraphSpec n)
    (a b : Fin k → Fin n) :
    wlInit G a = wlInit H b ↔ isPartialIso G H (tupleConfig a b) = true := by
  rw [isPartialIso_eq_true_iff]
  dsimp only [wlInit, tupleConfig]
  constructor
  · intro heq i j u₁ v₁ u₂ v₂ hi hj
    simp only [Option.some.injEq, Prod.mk.injEq] at hi hj
    obtain ⟨rfl, rfl⟩ := hi
    obtain ⟨rfl, rfl⟩ := hj
    injection heq with he ha
    have he' := list_map_inj_getElem (List.finRange k) _ _
      (by
        have hfl : ∀ (f g : Fin k → List Bool),
            (∀ x, (f x).length = k) → (∀ x, (g x).length = k) →
            (List.finRange k).flatMap f = (List.finRange k).flatMap g →
            ∀ x ∈ List.finRange k, f x = g x := by
          have hgen : ∀ (xs : List (Fin k)) (f g : Fin k → List Bool),
              (∀ x, (f x).length = k) → (∀ x, (g x).length = k) →
              xs.flatMap f = xs.flatMap g → ∀ x ∈ xs, f x = g x := by
            intro xs f g hf hg hflat
            induction xs with
            | nil => intro _ h; cases h
            | cons x xs ih =>
                simp only [List.flatMap_cons] at hflat
                have hlen : (f x).length = (g x).length := by rw [hf x, hg x]
                have ⟨h1, h2⟩ := List.append_inj hflat hlen
                intro z hz
                rcases List.mem_cons.mp hz with rfl | hmem
                · exact h1
                · exact ih h2 z hmem
          exact hgen (List.finRange k)
        have hf1 := hfl _ _ (fun _ => by simp) (fun _ => by simp) he i (List.mem_finRange i)
        exact hf1) j (List.mem_finRange j)
    have ha' := list_map_inj_getElem (List.finRange k) _ _
      (by
        have hgen : ∀ (xs : List (Fin k)) (f g : Fin k → List Bool),
            (∀ x, (f x).length = k) → (∀ x, (g x).length = k) →
            xs.flatMap f = xs.flatMap g → ∀ x ∈ xs, f x = g x := by
          intro xs f g hf hg hflat
          induction xs with
          | nil => intro _ h; cases h
          | cons x xs ih =>
              simp only [List.flatMap_cons] at hflat
              have hlen : (f x).length = (g x).length := by rw [hf x, hg x]
              have ⟨h1, h2⟩ := List.append_inj hflat hlen
              intro z hz
              rcases List.mem_cons.mp hz with rfl | hmem
              · exact h1
              · exact ih h2 z hmem
        exact hgen (List.finRange k) _ _ (fun _ => by simp) (fun _ => by simp) ha
          i (List.mem_finRange i)) j (List.mem_finRange j)
    refine ⟨?_, ha'⟩
    constructor
    · intro h; rw [decide_eq_true h] at he'; exact of_decide_eq_true he'.symm
    · intro h; rw [decide_eq_true h] at he'; exact of_decide_eq_true he'
  · intro hp
    congr 1
    · refine List.flatMap_congr fun i _ => List.map_congr_left fun j _ => ?_
      have h := (hp i j (a i) (b i) (a j) (b j) rfl rfl).1
      by_cases hu : a i = a j
      · rw [decide_eq_true hu, decide_eq_true (h.mp hu)]
      · rw [decide_eq_false hu, decide_eq_false (fun hv => hu (h.mpr hv))]
    · refine List.flatMap_congr fun i _ => List.map_congr_left fun j _ => ?_
      exact (hp i j (a i) (b i) (a j) (b j) rfl rfl).2

/-- **Exact Round-by-Round `k-OWL` ↔ Bijective `k`-Pebble Equivalence:**
For every `r` and all total `k`-tuples `a, b : Fin k → Fin n`,
`wlColor G k r a = wlColor H k r b` holds iff `DuplicatorWinsRounds G H k r (tupleConfig a b)`. -/
theorem wlColor_eq_iff_duplicatorWinsRounds {n k : Nat} :
    ∀ (r : Nat) (G H : SimpleGraphSpec n) (a b : Fin k → Fin n),
      wlColor G k r a = wlColor H k r b ↔ DuplicatorWinsRounds G H k r (tupleConfig a b) := by
  intro r
  induction r with
  | zero =>
      intro G H a b
      exact wlInit_eq_iff_isPartialIso G H a b
  | succ r ih =>
      intro G H a b
      dsimp only [wlColor, wlStep]
      constructor
      · intro heq
        injection heq with hprev hbuck
        have hwin_prev := (ih G H a b).mp hprev
        refine ⟨hwin_prev.partialIso, fun i => ?_⟩
        have hb_i := list_map_inj_getElem (List.finRange k) _ _ hbuck i (List.mem_finRange i)
        have hcnt := (sortWL_eq_iff _ _).mp hb_i
        let relG : Fin n → Fin n → Bool := fun u u' =>
          decide (wlColor G k r (updateTuple a i u) = wlColor G k r (updateTuple a i u'))
        let relGH : Fin n → Fin n → Bool := fun u v =>
          decide (wlColor G k r (updateTuple a i u) = wlColor H k r (updateTuple b i v))
        obtain ⟨f, hf⟩ := bijection_of_class_size_match relG relGH
          (fun u => decide_eq_true rfl)
          (fun u₁ u₂ h => decide_eq_true (of_decide_eq_true h).symm)
          (fun u₁ u₂ u₃ h12 h23 =>
            decide_eq_true ((of_decide_eq_true h12).trans (of_decide_eq_true h23)))
          (fun u₁ u₂ v h12 => by
            dsimp only [relGH]
            rw [of_decide_eq_true h12])
          (fun u₁ u₂ v h1v h2v =>
            decide_eq_true ((of_decide_eq_true h1v).trans (of_decide_eq_true h2v).symm))
          (fun u => by
            have hc := hcnt (wlColor G k r (updateTuple a i u))
            rw [count_map_eq_filter_length, count_map_eq_filter_length] at hc
            have h1 : (List.finRange n).filter (fun u' => relG u u') =
                (List.finRange n).filter (fun u' =>
                  decide (wlColor G k r (updateTuple a i u') = wlColor G k r (updateTuple a i u))) :=
              List.filter_congr fun u' _ => by
                dsimp only [relG]
                by_cases h : wlColor G k r (updateTuple a i u) = wlColor G k r (updateTuple a i u')
                · rw [decide_eq_true h, decide_eq_true h.symm]
                · rw [decide_eq_false h, decide_eq_false (fun h' => h h'.symm)]
            have h2 : (List.finRange n).filter (fun v => relGH u v) =
                (List.finRange n).filter (fun v =>
                  decide (wlColor H k r (updateTuple b i v) = wlColor G k r (updateTuple a i u))) :=
              List.filter_congr fun v _ => by
                dsimp only [relGH]
                by_cases h : wlColor G k r (updateTuple a i u) = wlColor H k r (updateTuple b i v)
                · rw [decide_eq_true h, decide_eq_true h.symm]
                · rw [decide_eq_false h, decide_eq_false (fun h' => h h'.symm)]
            rw [h1, h2]; exact hc)
        refine ⟨f, fun u => ?_⟩
        have ht : setPebble (tupleConfig a b) i (some (u, f.toFun u)) =
            tupleConfig (updateTuple a i u) (updateTuple b i (f.toFun u)) := by
          funext j; dsimp only [setPebble, tupleConfig, updateTuple]
          by_cases hji : j = i <;> simp [hji]
        rw [ht]
        exact (ih G H _ _).mp (of_decide_eq_true (hf u))
      · intro hwin
        have hprev := (ih G H a b).mpr (DuplicatorWinsRounds.of_le (Nat.le_succ r) hwin)
        congr 1
        refine List.map_congr_left fun i _ => ?_
        obtain ⟨f, hf⟩ := hwin.2 i
        rw [sortWL_eq_iff]
        intro c
        rw [count_map_eq_filter_length, count_map_eq_filter_length]
        refine f.filter_length_eq _ _ fun u => ?_
        have ht : setPebble (tupleConfig a b) i (some (u, f.toFun u)) =
            tupleConfig (updateTuple a i u) (updateTuple b i (f.toFun u)) := by
          funext j; dsimp only [setPebble, tupleConfig, updateTuple]
          by_cases hji : j = i <;> simp [hji]
        have hwu := hf u
        rw [ht] at hwu
        have hcol := (ih G H _ _).mpr hwu
        rw [hcol]

/-- Counting lemma for `k-OWL`: from any configuration `cfg` surviving all rounds, the number of
extensions to the remaining unpebbled coordinates hitting a given color `c` at round `r` is
identical in `G` and `H`. -/
private theorem extensions_count_eq_of_winsAll {n k : Nat} {G H : SimpleGraphSpec n}
    (r : Nat) (c : WLColor) :
    ∀ (missing : List (Fin k)), missing.Nodup →
      ∀ (cfg : PebbleConfig n k),
        (∀ i : Fin k, (cfg i).isSome = false → i ∈ missing) →
        DuplicatorWinsAllRounds G H k cfg →
        ((allTuples n k).filter (fun a =>
          decide ((∀ i : Fin k, ∀ u, cfgFst cfg i = some u → a i = u) ∧ wlColor G k r a = c))).length =
        ((allTuples n k).filter (fun b =>
          decide ((∀ i : Fin k, ∀ v, cfgSnd cfg i = some v → b i = v) ∧ wlColor H k r b = c))).length := by
  intro missing
  induction missing with
  | nil =>
      intro _ cfg hcov hall
      have hfull : ∀ i : Fin k, (cfg i).isSome = true := by
        intro i
        cases hi : (cfg i).isSome with
        | true => rfl
        | false => cases hcov i hi
      let a₀ : Fin k → Fin n := fun i => ((cfg i).get (hfull i)).1
      let b₀ : Fin k → Fin n := fun i => ((cfg i).get (hfull i)).2
      have hcfg_eq : cfg = tupleConfig a₀ b₀ := by
        funext i
        obtain ⟨⟨u, v⟩, hp⟩ := Option.isSome_iff_exists.mp (hfull i)
        simp only [tupleConfig, a₀, b₀, hp, Option.get_some]
      have hcol : wlColor G k r a₀ = wlColor H k r b₀ := by
        have hw := hall r
        rw [hcfg_eq] at hw
        exact (wlColor_eq_iff_duplicatorWinsRounds r G H a₀ b₀).mpr hw
      have hfiltG : (allTuples n k).filter (fun a =>
          decide ((∀ i : Fin k, ∀ u, cfgFst cfg i = some u → a i = u) ∧ wlColor G k r a = c)) =
          (allTuples n k).filter (fun a => decide (a = a₀ ∧ wlColor G k r a₀ = c)) := by
        refine List.filter_congr fun a _ => ?_
        have hiff : (∀ i : Fin k, ∀ u, cfgFst cfg i = some u → a i = u) ↔ a = a₀ := by
          constructor
          · intro h; funext i; apply h i (a₀ i)
            rw [hcfg_eq]; rfl
          · intro h i u hu; subst h; rw [hcfg_eq] at hu
            dsimp only [cfgFst, tupleConfig, Option.map_some] at hu
            exact Option.some.inj hu
        by_cases ha : a = a₀
        · subst ha; simp [hiff]
        · have hnot : ¬ (∀ i : Fin k, ∀ u, cfgFst cfg i = some u → a i = u) :=
            fun h => ha (hiff.mp h)
          simp [ha, hnot]
      have hfiltH : (allTuples n k).filter (fun b =>
          decide ((∀ i : Fin k, ∀ v, cfgSnd cfg i = some v → b i = v) ∧ wlColor H k r b = c)) =
          (allTuples n k).filter (fun b => decide (b = b₀ ∧ wlColor H k r b₀ = c)) := by
        refine List.filter_congr fun b _ => ?_
        have hiff : (∀ i : Fin k, ∀ v, cfgSnd cfg i = some v → b i = v) ↔ b = b₀ := by
          constructor
          · intro h; funext i; apply h i (b₀ i)
            rw [hcfg_eq]; rfl
          · intro h i v hv; subst h; rw [hcfg_eq] at hv
            dsimp only [cfgSnd, tupleConfig, Option.map_some] at hv
            exact Option.some.inj hv
        by_cases hb : b = b₀
        · subst hb; simp [hiff]
        · have hnot : ¬ (∀ i : Fin k, ∀ v, cfgSnd cfg i = some v → b i = v) :=
            fun h => hb (hiff.mp h)
          simp [hb, hnot]
      rw [hfiltG, hfiltH, hcol]
      by_cases hc : wlColor H k r b₀ = c
      · simp only [hc, and_true]
        have hsingle : ∀ x : Fin k → Fin n,
            ((allTuples n k).filter (fun y => decide (y = x))).length = 1 := by
          intro x
          have hnd := nodup_allTuples (n := n) k
          have hm := mem_allTuples x
          have hcnt : (allTuples n k).count x = 1 := List.count_eq_one_of_mem hnd hm
          have hceq : (allTuples n k).count x =
              ((allTuples n k).filter (fun y => decide (y = x))).length := by
            have := count_map_eq_filter_length (allTuples n k) (fun y => y) x
            simpa only [List.map_id'] using this
          rw [← hceq, hcnt]
        rw [hsingle a₀, hsingle b₀]
      · simp [hc]
  | cons i rest ih =>
      intro hnd cfg hcov hall
      obtain ⟨hi_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      cases hci : cfg i with
      | some _ =>
          refine ih hrest_nd cfg (fun j hj => ?_) hall
          have hmem := hcov j hj
          rcases List.mem_cons.mp hmem with rfl | h2
          · rw [hci] at hj; cases hj
          · exact h2
      | none =>
          obtain ⟨S⟩ := (duplicatorWinsAllRounds_iff_strategyFrom G H cfg).mp hall
          obtain ⟨f, hf⟩ := S.win_step cfg S.start_win i
          have hpart : ∀ (G' : SimpleGraphSpec n) (a_cfg : OneCfg n k),
              a_cfg i = none →
              ((allTuples n k).filter (fun a =>
                decide ((∀ j : Fin k, ∀ u, a_cfg j = some u → a j = u) ∧ wlColor G' k r a = c))).length =
              ((List.finRange n).map fun u =>
                ((allTuples n k).filter (fun a =>
                  decide ((∀ j : Fin k, ∀ w, setOne a_cfg i (some u) j = some w → a j = w) ∧
                    wlColor G' k r a = c))).length).sum := by
            intro G' a_cfg hnone
            let P : (Fin k → Fin n) → Bool := fun a =>
              decide ((∀ j : Fin k, ∀ u, a_cfg j = some u → a j = u) ∧ wlColor G' k r a = c)
            have hsum_gen : ∀ (xs : List (Fin k → Fin n)),
                (xs.filter P).length =
                ((List.finRange n).map fun u =>
                  (xs.filter (fun a => P a && decide (a i = u))).length).sum := by
              intro xs
              induction xs with
              | nil =>
                  simp only [List.filter_nil, List.length_nil]
                  have hz : ∀ l : List (Fin n), (l.map (fun _ => 0)).sum = 0 := by
                    intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]
                  exact (hz _).symm
              | cons x xs ihx =>
                  dsimp only [List.filter]
                  cases hpx : P x with
                  | false =>
                      simp only [Bool.false_and]
                      exact ihx
                  | true =>
                      simp only [Bool.true_and, List.length_cons, ihx]
                      have h1 : ∀ (us : List (Fin n)), us.Nodup → x i ∈ us →
                          (us.map fun u => (match decide (x i = u) with
                            | true => x :: xs.filter (fun a => P a && decide (a i = u))
                            | false => xs.filter (fun a => P a && decide (a i = u))).length).sum =
                          (us.map fun u => (xs.filter (fun a => P a && decide (a i = u))).length).sum + 1 := by
                        intro us hnd_u hmem_u
                        induction us with
                        | nil => cases hmem_u
                        | cons u us' ihu =>
                            obtain ⟨hu_nin, hus_nd⟩ := List.nodup_cons.mp hnd_u
                            simp only [List.map_cons, List.sum_cons]
                            rcases List.mem_cons.mp hmem_u with hxu | hrest_u
                            · subst hxu
                              have hrest_eq : ∀ w ∈ us',
                                  (match decide (x i = w) with
                                    | true => x :: xs.filter (fun a => P a && decide (a i = w))
                                    | false => xs.filter (fun a => P a && decide (a i = w))).length =
                                  (xs.filter (fun a => P a && decide (a i = w))).length := by
                                intro w hw
                                have hne : x i ≠ w := fun he => hu_nin (he ▸ hw)
                                simp [hne]
                              rw [List.map_congr_left hrest_eq]
                              simp only [decide_true, List.length_cons]
                              omega
                            · have hne : x i ≠ u := fun he => hu_nin (he ▸ hrest_u)
                              simp only [decide_eq_false hne]
                              rw [ihu hus_nd hrest_u]; omega
                      exact (h1 (List.finRange n) (List.nodup_finRange n) (List.mem_finRange (x i))).symm
            rw [hsum_gen (allTuples n k)]
            congr 1
            refine List.map_congr_left fun u _ => congrArg List.length (List.filter_congr fun a _ => ?_)
            dsimp only [P]
            have hiff : ((∀ j : Fin k, ∀ w, setOne a_cfg i (some u) j = some w → a j = w) ∧
                wlColor G' k r a = c) ↔
                (((∀ j : Fin k, ∀ w, a_cfg j = some w → a j = w) ∧ wlColor G' k r a = c) ∧
                  a i = u) := by
              constructor
              · intro ⟨h1, h2⟩
                refine ⟨⟨fun j w hj => h1 j w ?_, h2⟩, h1 i u (by dsimp only [setOne]; simp)⟩
                dsimp only [setOne]
                by_cases hji : j = i
                · subst hji; rw [hnone] at hj; cases hj
                · simpa only [hji, ↓reduceIte] using hj
              · intro ⟨⟨h1, h2⟩, hai⟩
                refine ⟨fun j w hj => ?_, h2⟩
                dsimp only [setOne] at hj
                by_cases hji : j = i
                · subst hji; simp only [↓reduceIte, Option.some.injEq] at hj; rw [hai, hj]
                · simp only [hji, ↓reduceIte] at hj; exact h1 j w hj
            by_cases hL : ((∀ j : Fin k, ∀ w, setOne a_cfg i (some u) j = some w → a j = w) ∧
                wlColor G' k r a = c)
            · have hR := hiff.mp hL
              rw [decide_eq_true hL, decide_eq_true hR.1, decide_eq_true hR.2]; rfl
            · have hR : ¬ (((∀ j : Fin k, ∀ w, a_cfg j = some w → a j = w) ∧
                  wlColor G' k r a = c) ∧ a i = u) := fun h => hL (hiff.mpr h)
              rw [decide_eq_false hL]
              by_cases h1 : (∀ j : Fin k, ∀ w, a_cfg j = some w → a j = w) ∧ wlColor G' k r a = c
              · have h2 : a i ≠ u := fun he => hR ⟨h1, he⟩
                rw [decide_eq_true h1, decide_eq_false h2]; rfl
              · rw [decide_eq_false h1]; rfl
          have hnf : cfgFst cfg i = none := by dsimp only [cfgFst]; rw [hci]; rfl
          have hns : cfgSnd cfg i = none := by dsimp only [cfgSnd]; rw [hci]; rfl
          rw [hpart G (cfgFst cfg) hnf, hpart H (cfgSnd cfg) hns]
          have hsum_bij : ∀ (g₁ g₂ : Fin n → Nat),
              (∀ u, g₁ u = g₂ (f.toFun u)) →
              ((List.finRange n).map g₁).sum = ((List.finRange n).map g₂).sum := by
            intro g₁ g₂ hfg
            have hperm : ∀ (l₁ l₂ : List (Fin n)), l₁.Nodup → l₂.Nodup →
                (∀ x, x ∈ l₁ ↔ x ∈ l₂) → (l₁.map g₂).sum = (l₂.map g₂).sum := by
              intro l₁
              induction l₁ with
              | nil =>
                  intro l₂ _ _ hiff
                  cases l₂ with
                  | nil => rfl
                  | cons y _ => exact False.elim (by have := (hiff y).mpr List.mem_cons_self; cases this)
              | cons x xs ihx =>
                  intro l₂ hnd1 hnd2 hiff
                  obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd1
                  have hx2 : x ∈ l₂ := (hiff x).mp List.mem_cons_self
                  obtain ⟨l₂a, l₂b, rfl⟩ := List.append_of_mem hx2
                  have hnd2' : (l₂a ++ l₂b).Nodup := by
                    have h1 := List.nodup_append.mp hnd2
                    have h2 := List.nodup_cons.mp h1.2.1
                    exact List.nodup_append.mpr ⟨h1.1, h2.2, fun a ha b hb =>
                      h1.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
                  have hx_nin2 : x ∉ l₂a ++ l₂b := by
                    intro hm
                    have h1 := List.nodup_append.mp hnd2
                    have h2 := List.nodup_cons.mp h1.2.1
                    rcases List.mem_append.mp hm with ha | hb
                    · exact h1.2.2 x ha x List.mem_cons_self rfl
                    · exact h2.1 hb
                  have hiff' : ∀ z, z ∈ xs ↔ z ∈ l₂a ++ l₂b := by
                    intro z
                    constructor
                    · intro hz
                      have hne : z ≠ x := fun he => hx_nin (he ▸ hz)
                      have hm := (hiff z).mp (List.mem_cons_of_mem _ hz)
                      rcases List.mem_append.mp hm with ha | hb
                      · exact List.mem_append_left _ ha
                      · rcases List.mem_cons.mp hb with rfl | hb'
                        · exact False.elim (hne rfl)
                        · exact List.mem_append_right _ hb'
                    · intro hz
                      have hne : z ≠ x := fun he => hx_nin2 (he ▸ hz)
                      have hm : z ∈ l₂a ++ x :: l₂b := by
                        rcases List.mem_append.mp hz with ha | hb
                        · exact List.mem_append_left _ ha
                        · exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)
                      rcases List.mem_cons.mp ((hiff z).mpr hm) with rfl | hxs
                      · exact False.elim (hne rfl)
                      · exact hxs
                  have hrec := ihx (l₂a ++ l₂b) hxs_nd hnd2' hiff'
                  simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at hrec ⊢
                  omega
            have hmap : (List.finRange n).map g₁ = ((List.finRange n).map f.toFun).map g₂ := by
              rw [List.map_map]
              exact List.map_congr_left fun u _ => hfg u
            rw [hmap]
            refine hperm ((List.finRange n).map f.toFun) (List.finRange n)
              ((List.nodup_finRange n).map (fun _ _ he => f.injective he))
              (List.nodup_finRange n) fun v => ?_
            exact ⟨fun _ => List.mem_finRange v, fun _ =>
              List.mem_map.mpr ⟨f.invFun v, List.mem_finRange _, f.right_inv v⟩⟩
          refine hsum_bij _ _ fun u => ?_
          let cfg' := setPebble cfg i (some (u, f.toFun u))
          have hcf : cfgFst cfg' = setOne (cfgFst cfg) i (some u) := by
            funext j; dsimp only [cfg', cfgFst, setPebble, setOne]
            by_cases hji : j = i <;> simp [hji]
          have hcs : cfgSnd cfg' = setOne (cfgSnd cfg) i (some (f.toFun u)) := by
            funext j; dsimp only [cfg', cfgSnd, setPebble, setOne]
            by_cases hji : j = i <;> simp [hji]
          rw [← hcf, ← hcs]
          refine ih hrest_nd cfg' (fun j hj => ?_) ?_
          · have hji : j ≠ i := by
              intro h; subst h; dsimp only [cfg', setPebble] at hj; simp at hj
            have hj0 : (cfg j).isSome = false := by
              dsimp only [cfg', setPebble] at hj; simpa only [hji, ↓reduceIte] using hj
            rcases List.mem_cons.mp (hcov j hj0) with rfl | h2
            · exact False.elim (hji rfl)
            · exact h2
          · let S' : BijPebbleStrategyFrom G H k cfg' :=
              { Win := S.Win, start_win := hf u,
                win_partialIso := S.win_partialIso, win_step := S.win_step }
            exact S'.wins_all_rounds

/-- **Exact `BijPebble ↔ k-OWL` Equivalence (`duplicatorWinsBijPebble_iff_kwlIndistinguishable`):**
For all `n, k : Nat`, Duplicator wins Hella's Bijective `k`-Pebble Game on `(G, H)` if and
only if `G` and `H` are `k-OWL`-indistinguishable. -/
theorem duplicatorWinsBijPebble_iff_kwlIndistinguishable {n : Nat}
    (G H : SimpleGraphSpec n) (k : Nat) :
    DuplicatorWinsBijPebble G H k ↔ KWLIndistinguishable G H k := by
  dsimp only [DuplicatorWinsBijPebble, BijPebbleStrategy, KWLIndistinguishable]
  rw [← duplicatorWinsAllRounds_iff_strategyFrom]
  constructor
  · intro hall r c
    have h := extensions_count_eq_of_winsAll (G := G) (H := H) r c (List.finRange k)
      (List.nodup_finRange k) (emptyConfig n k) (fun i _ => List.mem_finRange i) hall
    have h1 : ∀ (G' : SimpleGraphSpec n),
        (allTuples n k).filter (fun a =>
          decide ((∀ i : Fin k, ∀ u, cfgFst (emptyConfig n k) i = some u → a i = u) ∧
            wlColor G' k r a = c)) =
        (allTuples n k).filter (fun a => decide (wlColor G' k r a = c)) := by
      intro G'
      refine List.filter_congr fun a _ => ?_
      have htriv : ∀ i : Fin k, ∀ u, cfgFst (emptyConfig n k) i = some u → a i = u :=
        fun _ _ h => by dsimp only [cfgFst, emptyConfig] at h; cases h
      exact decide_eq_decide.mpr ⟨fun h => h.2, fun h => ⟨htriv, h⟩⟩
    have h2 : (allTuples n k).filter (fun b =>
          decide ((∀ i : Fin k, ∀ v, cfgSnd (emptyConfig n k) i = some v → b i = v) ∧
            wlColor H k r b = c)) =
        (allTuples n k).filter (fun b => decide (wlColor H k r b = c)) := by
      refine List.filter_congr fun b _ => ?_
      have htriv : ∀ i : Fin k, ∀ v, cfgSnd (emptyConfig n k) i = some v → b i = v :=
        fun _ _ h => by dsimp only [cfgSnd, emptyConfig] at h; cases h
      exact decide_eq_decide.mpr ⟨fun h => h.2, fun h => ⟨htriv, h⟩⟩
    rwa [h1 G, h2] at h
  · intro hkwl r
    cases r with
    | zero => exact isPartialIso_empty G H
    | succ r =>
        refine ⟨isPartialIso_empty G H, fun i => ?_⟩
        -- Diagonal tuples `constTuple u := fun _ => u` are uniquely identified by their `k-OWL` color
        let diag : Fin n → (Fin k → Fin n) := fun u _ => u
        have hdiag_inj : ∀ u₁ u₂, diag u₁ = diag u₂ → u₁ = u₂ := fun u₁ u₂ he =>
          congrFun he i
        have hdiag_col : ∀ (G₁ G₂ : SimpleGraphSpec n) (u : Fin n) (b : Fin k → Fin n),
            wlColor G₁ k r (diag u) = wlColor G₂ k r b → b = diag (b i) := by
          intro G₁ G₂ u b heq
          have hw := (wlColor_eq_iff_duplicatorWinsRounds r G₁ G₂ (diag u) b).mp heq
          have hp := (isPartialIso_eq_true_iff G₁ G₂ (tupleConfig (diag u) b)).mp hw.partialIso
          funext j
          exact (hp j i u (b j) u (b i) rfl rfl).1.mp rfl
        let relG : Fin n → Fin n → Bool := fun u u' =>
          decide (wlColor G k r (diag u) = wlColor G k r (diag u'))
        let relGH : Fin n → Fin n → Bool := fun u v =>
          decide (wlColor G k r (diag u) = wlColor H k r (diag v))
        have hcnt_diag : ∀ (G' : SimpleGraphSpec n) (c : WLColor),
            (∀ b : Fin k → Fin n, wlColor G' k r b = c → b = diag (b i)) →
            ((List.finRange n).filter (fun u => decide (wlColor G' k r (diag u) = c))).length =
            ((allTuples n k).filter (fun a => decide (wlColor G' k r a = c))).length := by
          intro G' c honly
          let L1 := ((List.finRange n).filter (fun u => decide (wlColor G' k r (diag u) = c))).map diag
          let L2 := (allTuples n k).filter (fun a => decide (wlColor G' k r a = c))
          have hnd1 : L1.Nodup := ((List.nodup_finRange n).filter _).map hdiag_inj
          have hnd2 : L2.Nodup := (nodup_allTuples k).filter _
          have h12 : ∀ a ∈ L1, a ∈ L2 := by
            intro a ha
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
            exact List.mem_filter.mpr ⟨mem_allTuples _, (List.mem_filter.mp hu).2⟩
          have h21 : ∀ a ∈ L2, a ∈ L1 := by
            intro a ha
            have hc := of_decide_eq_true (List.mem_filter.mp ha).2
            have hda := honly a hc
            refine List.mem_map.mpr ⟨a i, List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩, hda.symm⟩
            rw [← hda]; exact decide_eq_true hc
          have hle1 := mgt_nodup_length_le_of_subset L1 L2 hnd1 h12
          have hle2 := mgt_nodup_length_le_of_subset L2 L1 hnd2 h21
          rw [List.length_map] at hle1 hle2
          exact Nat.le_antisymm hle1 hle2
        obtain ⟨f, hf⟩ := bijection_of_class_size_match relG relGH
          (fun u => decide_eq_true rfl)
          (fun u₁ u₂ h => decide_eq_true (of_decide_eq_true h).symm)
          (fun u₁ u₂ u₃ h12 h23 =>
            decide_eq_true ((of_decide_eq_true h12).trans (of_decide_eq_true h23)))
          (fun u₁ u₂ v h12 => by dsimp only [relGH]; rw [of_decide_eq_true h12])
          (fun u₁ u₂ v h1v h2v =>
            decide_eq_true ((of_decide_eq_true h1v).trans (of_decide_eq_true h2v).symm))
          (fun u => by
            let c := wlColor G k r (diag u)
            have hG := hcnt_diag G c (fun b hb => hdiag_col G G u b hb.symm)
            have hH := hcnt_diag H c (fun b hb => hdiag_col G H u b hb.symm)
            have h1 : (List.finRange n).filter (fun u' => relG u u') =
                (List.finRange n).filter (fun u' => decide (wlColor G k r (diag u') = c)) :=
              List.filter_congr fun u' _ => by
                dsimp only [relG, c]
                by_cases h : wlColor G k r (diag u) = wlColor G k r (diag u')
                · rw [decide_eq_true h, decide_eq_true h.symm]
                · rw [decide_eq_false h, decide_eq_false (fun h' => h h'.symm)]
            have h2 : (List.finRange n).filter (fun v => relGH u v) =
                (List.finRange n).filter (fun v => decide (wlColor H k r (diag v) = c)) :=
              List.filter_congr fun v _ => by
                dsimp only [relGH, c]
                by_cases h : wlColor G k r (diag u) = wlColor H k r (diag v)
                · rw [decide_eq_true h, decide_eq_true h.symm]
                · rw [decide_eq_false h, decide_eq_false (fun h' => h h'.symm)]
            rw [h1, h2, hG, hH]
            exact hkwl r c)
        refine ⟨f, fun u => ?_⟩
        have hdiag_win := (wlColor_eq_iff_duplicatorWinsRounds r G H (diag u) (diag (f.toFun u))).mp
          (of_decide_eq_true (hf u))
        refine DuplicatorWinsRounds.mono ?_ hdiag_win
        intro j p hj
        dsimp only [setPebble, emptyConfig] at hj
        by_cases hji : j = i
        · simp only [hji, ↓reduceIte, Option.some.injEq] at hj
          subst hj; rfl
        · simp only [hji, ↓reduceIte] at hj; cases hj

/-- **Master Three-Way Equivalence (`countingLogic_bijPebble_kwl_equiv`):**
For all `n, k : Nat` and simple graphs `G, H : SimpleGraphSpec n`:
`CountingLogicEquiv G H k ↔ DuplicatorWinsBijPebble G H k` and
`DuplicatorWinsBijPebble G H k ↔ KWLIndistinguishable G H k`. -/
theorem countingLogic_bijPebble_kwl_equiv {n : Nat} (G H : SimpleGraphSpec n) (k : Nat) :
    (CountingLogicEquiv G H k ↔ DuplicatorWinsBijPebble G H k) ∧
    (DuplicatorWinsBijPebble G H k ↔ KWLIndistinguishable G H k) :=
  ⟨(duplicatorWinsBijPebble_iff_countingLogicEquiv G H k).symm,
    duplicatorWinsBijPebble_iff_kwlIndistinguishable G H k⟩

end PNP.BijectivePebbleGameAndCountingLogicCore
