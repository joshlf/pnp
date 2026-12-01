/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ParallelKtAndWeakProofBarrier
import PNP.SipserDepthTautologiesCore
import PNP.ResKCoreAndHierarchy
import PNP.AC0FregeDepthHierarchyAtlas

/-!
# Weak Pigeonhole Surplus CNFs & Propositional Block-Composition Core

This module establishes the foundational weak pigeonhole families and propositional block-composition
algebra underlying the Paris–Wilkie–Woods (`1988`) and Maciel–Pitassi–Woods (`2002`)
quasi-polynomial upper bounds in `AC⁰`-Frege and `Res(polylog n)`.

Constructive attribution to external Lean 4 prior art: we build cleanly alongside
`cslib-community/cslib-frontier` (`CslibFrontier/Logics/Propositional/Pigeonhole/Variants.lean`
and `Algebraic/FunctionalPigeonhole.lean`) and `open-goat/pequalnp-proofs`
(`ProofComplexity/Helpers/WeakPhpBase.lean` and `SmallPhpLin.lean`), which formalize base
propositional and algebraic `PHP` variants; our contribution here provides the surplus-indexed
`wphpSurplusCNF m n` family, monotone pigeon-count embeddings, `AC⁰` relation-composition rules
(`composeWPHPStep`) with depth-preserving `AC0Derives` totality/injectivity proofs, and flat
positive-DNF doubling (`doublePosDNFRel`) compiled directly into `Res(k)` and depth-`3` `AC⁰`-Frege.

## Main Components

1. **Parameterized Weak Pigeonhole CNFs (`wphpSurplusCNF m n`):**
   - `wphpVar`, `wphpTotalityClause`, `wphpInjectivityClause`, and `wphpSurplusCNF m n` (matching
     `ParallelKtAndWeakProofBarrier.weakPhpCNF m n` and generalizing `phpCNF n` at `m = n + 1`),
     with `wphpSurplusCNF_unsat` for all `m ≥ n + 1`.
   - Monotone pigeon embeddings (`wphpEmbedVar`) lifting both `AC0FregeRefutation` and `ResKProof`
     from `wphpSurplusCNF m₁ n` to `wphpSurplusCNF m₂ n` (`m₁ ≤ m₂`).

2. **`AC⁰` Relation Composition (`composeWPHPStep`) & `AC0Derives` Combinators:**
   - Depth-preserving sequent combinators composing `R₁ : [A] → [B]` and `R₂ : [B] → [C]` into
     `Q(u, j) := ⋁_{v < B} (R₁(u, v) ∧ R₂(v, j))`, proving totality preservation and injectivity
     preservation at `depth ≤ max d₁ d₂ + 2` in `O(B * (C + B))` steps.

3. **Flat Positive-DNF Doubling (`doublePosDNFRel`) for `Res(k)` & Depth-`3` `AC⁰`-Frege:**
   - Represents monotone composite indicators as lists of positive variable conjunctions
     (`PosDNFRel N A B`), keeping `AC02Formula` depth uniformly `≤ 2` across arbitrarily many
     doubling rounds while incrementing `Res(k)` term width by `+1` per round.
   - Proves constructive totality and injectivity preservation in both `ResKBuilder` and depth-`2`
     `AC0Derives` with explicit polynomial step bounds.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.WeakPigeonholeComposition

open PNP.SATCertificate
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP
open PNP.ParallelKtAndWeakProofBarrier
open PNP.AC02FregeWRPBarrier
open PNP.ParisWilkieAC0FregeIndependence
open PNP.SipserDepthTautologies
open PNP.ResKCoreAndHierarchy
open PNP.AC0FregeDepthHierarchyAtlas

/-! ## Section 1: Parameterized Weak Pigeonhole CNFs & Monotone Embeddings -/

/-- Variable index encoding "pigeon `i : Fin m` maps to hole `j : Fin n`" in `wphpSurplusCNF m n`. -/
def wphpVar (m n : Nat) (i : Fin m) (j : Fin n) : Fin (m * n) :=
  weakPhpVar m n i j

/-- Injectivity of `wphpVar m n` on `(pigeon, hole)` pairs. -/
theorem wphpVar_inj {m n : Nat} {i₁ i₂ : Fin m} {j₁ j₂ : Fin n}
    (h : wphpVar m n i₁ j₁ = wphpVar m n i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ :=
  weakPhpVar_inj h

/-- Decode pigeon index `i : Fin m` from variable index `v : Fin (m * n)` when `0 < n`. -/
def decodeWphpPigeon {m n : Nat} (_hn : 0 < n) (v : Fin (m * n)) : Fin m :=
  ⟨v.val / n, Nat.div_lt_of_lt_mul (by simp [Nat.mul_comm, v.isLt])⟩

/-- Decode hole index `j : Fin n` from variable index `v : Fin (m * n)` when `0 < n`. -/
def decodeWphpHole {m n : Nat} (hn : 0 < n) (v : Fin (m * n)) : Fin n :=
  ⟨v.val % n, Nat.mod_lt v.val hn⟩

/-- Round-trip identity: `wphpVar m n (decodeWphpPigeon hn v) (decodeWphpHole hn v) = v`. -/
@[simp] theorem wphpVar_decode {m n : Nat} (hn : 0 < n) (v : Fin (m * n)) :
    wphpVar m n (decodeWphpPigeon hn v) (decodeWphpHole hn v) = v := by
  apply Fin.ext
  dsimp only [wphpVar, weakPhpVar, decodeWphpPigeon, decodeWphpHole]
  rw [Nat.mul_comm (v.val / n) n]
  exact Nat.div_add_mod v.val n

/-- Decoding pigeon of `wphpVar m n i j` recovers `i`. -/
@[simp] theorem decodeWphpPigeon_wphpVar {m n : Nat} (hn : 0 < n) (i : Fin m) (j : Fin n) :
    decodeWphpPigeon hn (wphpVar m n i j) = i := by
  apply Fin.ext
  dsimp only [decodeWphpPigeon, wphpVar, weakPhpVar]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.isLt, Nat.zero_add]

/-- Decoding hole of `wphpVar m n i j` recovers `j`. -/
@[simp] theorem decodeWphpHole_wphpVar {m n : Nat} (hn : 0 < n) (i : Fin m) (j : Fin n) :
    decodeWphpHole hn (wphpVar m n i j) = j := by
  apply Fin.ext
  dsimp only [decodeWphpHole, wphpVar, weakPhpVar]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

/-- Totality clause for pigeon `i : Fin m` into `n` holes: `⋁_{j < n} p_{i, j}`. -/
def wphpTotalityClause (m n : Nat) (i : Fin m) : Clause (m * n) :=
  weakPhpTotalityClause m n i

/-- Injectivity clause for pigeons `i₁, i₂ : Fin m` and hole `j : Fin n`: `¬p_{i₁, j} ∨ ¬p_{i₂, j}`. -/
def wphpInjectivityClause (m n : Nat) (i₁ i₂ : Fin m) (j : Fin n) : Clause (m * n) :=
  weakPhpInjectivityClause m n i₁ i₂ j

/-- Parameterized Weak Pigeonhole CNF `wphpSurplusCNF m n` (`m` pigeons, `n` holes). -/
def wphpSurplusCNF (m n : Nat) : CNF (m * n) :=
  weakPhpCNF m n

/-- `wphpSurplusCNF m n` is unsatisfiable whenever `n + 1 ≤ m`. -/
theorem wphpSurplusCNF_unsat (m n : Nat) (hm : n + 1 ≤ m) :
    (wphpSurplusCNF m n).Unsatisfiable :=
  weakPhpCNF_unsat m n hm

/-- Every totality clause `wphpTotalityClause m n i` belongs to `wphpSurplusCNF m n`. -/
theorem wphpTotalityClause_mem {m n : Nat} (i : Fin m) :
    wphpTotalityClause m n i ∈ wphpSurplusCNF m n :=
  List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i))

/-- Every ordered injectivity clause `wphpInjectivityClause m n i₁ i₂ j` (`i₁ < i₂`) belongs to
`wphpSurplusCNF m n`. -/
theorem wphpInjectivityClause_mem {m n : Nat} {i₁ i₂ : Fin m} (hlt : i₁.val < i₂.val) (j : Fin n) :
    wphpInjectivityClause m n i₁ i₂ j ∈ wphpSurplusCNF m n := by
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨i₁, List.mem_finRange i₁, ?_⟩
  refine List.mem_flatMap.mpr ⟨i₂, List.mem_filter.mpr ⟨List.mem_finRange i₂, decide_eq_true hlt⟩, ?_⟩
  exact List.mem_map_of_mem (List.mem_finRange j)

/-- Exact variable correspondence with `phpCNF n` at `m = n + 1`. -/
theorem wphpVar_succ_eq_phpVar (n : Nat) (i : Fin (n + 1)) (j : Fin n) :
    wphpVar (n + 1) n i j = phpVar n i j :=
  rfl

/-- Exact CNF equality `wphpSurplusCNF (n + 1) n = phpCNF n`. -/
theorem wphpSurplusCNF_succ_eq_phpCNF (n : Nat) :
    wphpSurplusCNF (n + 1) n = phpCNF n :=
  rfl

/-- Upper bound on the number of clauses in `wphpSurplusCNF m n`. -/
theorem wphpSurplusCNF_length_le (m n : Nat) :
    (wphpSurplusCNF m n).length ≤ m + m * m * n := by
  dsimp only [wphpSurplusCNF, weakPhpCNF]
  rw [List.length_append, List.length_map, List.length_finRange]
  refine Nat.add_le_add_left ?_ m
  have hinner : ∀ i₁ ∈ List.finRange m,
      (((List.finRange m).filter (fun i₂ => decide (i₁.val < i₂.val))).flatMap fun i₂ =>
        (List.finRange n).map (fun j => weakPhpInjectivityClause m n i₁ i₂ j)).length ≤ m * n := by
    intro i₁ _
    have h1 : ∀ xs : List (Fin m),
        (xs.flatMap fun i₂ =>
          (List.finRange n).map (fun j => weakPhpInjectivityClause m n i₁ i₂ j)).length =
          xs.length * n := by
      intro xs
      induction xs with
      | nil => simp
      | cons _ xs ih =>
          rw [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange, ih,
            List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [h1]
    exact Nat.mul_le_mul_right n (Nat.le_trans (List.length_filter_le _ _)
      (by rw [List.length_finRange]))
  have houter : ∀ xs : List (Fin m),
      (xs.flatMap fun i₁ =>
        ((List.finRange m).filter (fun i₂ => decide (i₁.val < i₂.val))).flatMap fun i₂ =>
          (List.finRange n).map (fun j => weakPhpInjectivityClause m n i₁ i₂ j)).length ≤
        xs.length * (m * n) := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul,
          Nat.add_comm]
        exact Nat.add_le_add ih (hinner x (List.mem_finRange x))
  have hle := houter (List.finRange m)
  rw [List.length_finRange, ← Nat.mul_assoc] at hle
  exact hle

/-- Upper bound on the encoding size `cnfSize (wphpSurplusCNF m n)`. -/
theorem cnfSize_wphpSurplusCNF_le (m n : Nat) :
    cnfSize (wphpSurplusCNF m n) ≤ (m + m * m * n) * (n + 3) := by
  have hclause : ∀ c ∈ wphpSurplusCNF m n, c.length + 1 ≤ n + 3 := by
    intro c hc
    dsimp only [wphpSurplusCNF, weakPhpCNF] at hc
    rcases List.mem_append.mp hc with ht | hi
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
      dsimp only [weakPhpTotalityClause]
      rw [List.length_map, List.length_finRange]
      omega
    · obtain ⟨i₁, _, hc₁⟩ := List.mem_flatMap.mp hi
      obtain ⟨i₂, _, hc₂⟩ := List.mem_flatMap.mp hc₁
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc₂
      have hlen2 : (weakPhpInjectivityClause m n i₁ i₂ j).length = 2 := rfl
      omega
  exact Nat.le_trans (cnfSize_le (n + 3) (wphpSurplusCNF m n) hclause)
    (Nat.mul_le_mul_right (n + 3) (wphpSurplusCNF_length_le m n))

/-! ### Monotone Pigeon Embeddings (`m₁ ≤ m₂`) -/

/-- Variable injection embedding `Fin (m₁ * n)` into `Fin (m₂ * n)` when `m₁ ≤ m₂`. -/
def wphpEmbedVar {m₁ m₂ n : Nat} (hm : m₁ ≤ m₂) (v : Fin (m₁ * n)) : Fin (m₂ * n) :=
  ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.mul_le_mul_right n hm)⟩

/-- Injectivity of `wphpEmbedVar`. -/
theorem wphpEmbedVar_inj {m₁ m₂ n : Nat} (hm : m₁ ≤ m₂) {u v : Fin (m₁ * n)}
    (h : wphpEmbedVar hm u = wphpEmbedVar hm v) : u = v :=
  Fin.ext (congrArg (Fin.val : Fin (m₂ * n) → Nat) h)

/-- `wphpEmbedVar` acts as `Fin.castLE` on the pigeon index of `wphpVar`. -/
@[simp] theorem wphpEmbedVar_wphpVar {m₁ m₂ n : Nat} (hm : m₁ ≤ m₂) (i : Fin m₁) (j : Fin n) :
    wphpEmbedVar hm (wphpVar m₁ n i j) = wphpVar m₂ n ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ j :=
  rfl

/-- Lift a literal along a variable map `f : Fin A → Fin B`. -/
def mapLitVar {A B : Nat} (f : Fin A → Fin B) (l : Lit A) : Lit B :=
  ⟨f l.var, l.sign⟩

/-- Lift a clause along a variable map `f : Fin A → Fin B`. -/
def mapClauseVar {A B : Nat} (f : Fin A → Fin B) (c : Clause A) : Clause B :=
  c.map (mapLitVar f)

/-- `mapLitVar` commutes with `negLit`. -/
@[simp] theorem mapLitVar_negLit {A B : Nat} (f : Fin A → Fin B) (l : Lit A) :
    mapLitVar f (negLit l) = negLit (mapLitVar f l) := by
  cases l; rfl

/-- Monotonicity of `wphpSurplusCNF`: embedding a clause `c ∈ wphpSurplusCNF m₁ n` lands in
`wphpSurplusCNF m₂ n` whenever `m₁ ≤ m₂`. -/
theorem mapClauseVar_mem_wphpSurplusCNF {m₁ m₂ n : Nat} (hm : m₁ ≤ m₂)
    {c : Clause (m₁ * n)} (hc : c ∈ wphpSurplusCNF m₁ n) :
    mapClauseVar (wphpEmbedVar hm) c ∈ wphpSurplusCNF m₂ n := by
  dsimp only [wphpSurplusCNF, weakPhpCNF] at hc
  rcases List.mem_append.mp hc with ht | hi
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ht
    have heq : mapClauseVar (wphpEmbedVar hm) (weakPhpTotalityClause m₁ n i) =
        wphpTotalityClause m₂ n ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩ := by
      dsimp only [mapClauseVar, wphpTotalityClause, weakPhpTotalityClause]
      rw [List.map_map]
      rfl
    rw [heq]
    exact wphpTotalityClause_mem _
  · obtain ⟨i₁, _, hc₁⟩ := List.mem_flatMap.mp hi
    obtain ⟨i₂, hi₂f, hc₂⟩ := List.mem_flatMap.mp hc₁
    obtain ⟨_, hi₂lt⟩ := List.mem_filter.mp hi₂f
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc₂
    let i₁' : Fin m₂ := ⟨i₁.val, Nat.lt_of_lt_of_le i₁.isLt hm⟩
    let i₂' : Fin m₂ := ⟨i₂.val, Nat.lt_of_lt_of_le i₂.isLt hm⟩
    have heq : mapClauseVar (wphpEmbedVar hm) (weakPhpInjectivityClause m₁ n i₁ i₂ j) =
        wphpInjectivityClause m₂ n i₁' i₂' j :=
      rfl
    rw [heq]
    exact @wphpInjectivityClause_mem m₂ n i₁' i₂' (of_decide_eq_true hi₂lt) j

/-- Lift a `ResKTerm` along `f : Fin A → Fin B`. -/
def mapResKTermVar {A B : Nat} (f : Fin A → Fin B) (t : ResKTerm A) : ResKTerm B :=
  t.map (mapLitVar f)

/-- Lift a `ResKDNF` along `f : Fin A → Fin B`. -/
def mapResKDNFVar {A B : Nat} (f : Fin A → Fin B) (F : ResKDNF A) : ResKDNF B :=
  F.map (mapResKTermVar f)

private theorem mapResKTermVar_length {A B : Nat} (f : Fin A → Fin B) (t : ResKTerm A) :
    (mapResKTermVar f t).length = t.length :=
  List.length_map _

private theorem isKDNF_mapResKDNFVar {A B k : Nat} (f : Fin A → Fin B) {F : ResKDNF A}
    (h : isKDNF k F = true) : isKDNF k (mapResKDNFVar f F) = true := by
  refine isKDNF_eq_true_iff.mpr fun t' ht' => ?_
  obtain ⟨t, htF, rfl⟩ := List.mem_map.mp ht'
  rw [mapResKTermVar_length]
  exact isKDNF_eq_true_iff.mp h t htF

private theorem dnfSize_mapResKDNFVar {A B : Nat} (f : Fin A → Fin B) (F : ResKDNF A) :
    dnfSize (mapResKDNFVar f F) = dnfSize F := by
  induction F with
  | nil => rfl
  | cons t ts ih =>
      simp only [mapResKDNFVar, List.map_cons, dnfSize, termSize, mapResKTermVar_length]
      have ih' : dnfSize (ts.map (mapResKTermVar f)) = dnfSize ts := ih
      omega

private theorem mapResKDNFVar_clauseToDNF {A B : Nat} (f : Fin A → Fin B) (c : Clause A) :
    mapResKDNFVar f (clauseToDNF c) = clauseToDNF (mapClauseVar f c) := by
  dsimp only [mapResKDNFVar, clauseToDNF, mapClauseVar]
  rw [List.map_map, List.map_map]
  rfl

/-- Lift a `ResKStep A` along `f : Fin A → Fin B`. -/
def mapResKStepVar {A B : Nat} (f : Fin A → Fin B) : ResKStep A → ResKStep B
  | .axiomClause c => .axiomClause (mapClauseVar f c)
  | .weaken idx F => .weaken idx (mapResKDNFVar f F)
  | .andIntro i₁ i₂ t₁ t₂ t F =>
      .andIntro i₁ i₂ (mapResKTermVar f t₁) (mapResKTermVar f t₂) (mapResKTermVar f t)
        (mapResKDNFVar f F)
  | .cut i₁ i₂ t F => .cut i₁ i₂ (mapResKTermVar f t) (mapResKDNFVar f F)

@[simp] private theorem mapResKStepVar_dnf {A B : Nat} (f : Fin A → Fin B) (s : ResKStep A) :
    (mapResKStepVar f s).dnf = mapResKDNFVar f s.dnf := by
  cases s with
  | axiomClause c => exact (mapResKDNFVar_clauseToDNF f c).symm
  | weaken _ _ | andIntro _ _ _ _ _ _ | cut _ _ _ _ => rfl

private theorem mapResKStepVar_valid {A B k : Nat} {cnf₁ : CNF A} {cnf₂ : CNF B}
    (f : Fin A → Fin B) (hax : ∀ c ∈ cnf₁, mapClauseVar f c ∈ cnf₂)
    {prev : List (ResKDNF A)} {s : ResKStep A} (hv : s.isValid k cnf₁ prev = true) :
    (mapResKStepVar f s).isValid k cnf₂ (prev.map (mapResKDNFVar f)) = true := by
  cases s with
  | axiomClause c =>
      dsimp only [ResKStep.isValid, mapResKStepVar] at hv ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
      exact ⟨hv.1, hax c hv.2⟩
  | weaken idx F =>
      dsimp only [ResKStep.isValid] at hv
      cases hget : prev[idx]? with
      | none => rw [hget] at hv; cases hv
      | some G =>
          rw [hget] at hv
          simp only [Bool.and_eq_true] at hv
          dsimp only [mapResKStepVar, ResKStep.isValid]
          rw [List.getElem?_map, hget]
          simp only [Option.map_some, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
          refine ⟨isKDNF_mapResKDNFVar f hv.1, fun t' ht' => ?_⟩
          obtain ⟨t, htG, rfl⟩ := List.mem_map.mp ht'
          obtain ⟨s, hsF, hsub⟩ := List.any_eq_true.mp (List.all_eq_true.mp hv.2 t htG)
          refine ⟨mapResKTermVar f s, List.mem_map_of_mem hsF, ?_⟩
          rw [termSubBool_eq_true_iff] at hsub ⊢
          intro l' hl'
          obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
          exact List.mem_map_of_mem (hsub l hl)
  | andIntro i₁ i₂ t₁ t₂ t F =>
      dsimp only [ResKStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true] at hv
              obtain ⟨⟨⟨⟨⟨⟨hF, ht1⟩, ht2⟩, ht⟩, hsubt⟩, hG1⟩, hG2⟩ := hv
              dsimp only [mapResKStepVar, ResKStep.isValid]
              rw [List.getElem?_map, h1, List.getElem?_map, h2]
              simp only [Option.map_some, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true]
              refine ⟨⟨⟨⟨⟨⟨isKDNF_mapResKDNFVar f hF, List.mem_map_of_mem ht1⟩,
                List.mem_map_of_mem ht2⟩, List.mem_map_of_mem ht⟩, ?_⟩, ?_⟩, ?_⟩
              · intro l' hl'
                obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
                rcases hsubt l hl with h | h
                · exact Or.inl (List.mem_map_of_mem h)
                · exact Or.inr (List.mem_map_of_mem h)
              · intro s' hs'
                obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
                rcases hG1 s hs with rfl | h
                · exact Or.inl rfl
                · exact Or.inr (List.mem_map_of_mem h)
              · intro s' hs'
                obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
                rcases hG2 s hs with rfl | h
                · exact Or.inl rfl
                · exact Or.inr (List.mem_map_of_mem h)
  | cut i₁ i₂ t F =>
      dsimp only [ResKStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true, List.any_eq_true] at hv
              obtain ⟨⟨⟨hF, hlen⟩, hG1⟩, hG2⟩ := hv
              dsimp only [mapResKStepVar, ResKStep.isValid]
              rw [List.getElem?_map, h1, List.getElem?_map, h2]
              simp only [Option.map_some, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true, List.any_eq_true]
              refine ⟨⟨⟨isKDNF_mapResKDNFVar f hF, by rw [mapResKTermVar_length]; exact hlen⟩,
                ?_⟩, ?_⟩
              · intro s' hs'
                obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
                rcases hG1 s hs with rfl | h
                · exact Or.inl rfl
                · exact Or.inr (List.mem_map_of_mem h)
              · intro s' hs'
                obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
                rcases hG2 s hs with ⟨l, hl, rfl⟩ | h
                · refine Or.inl ⟨mapLitVar f l, List.mem_map_of_mem hl, ?_⟩
                  simp only [mapResKTermVar, List.map_cons, List.map_nil, mapLitVar_negLit]
                · exact Or.inr (List.mem_map_of_mem h)

private theorem mapResKSteps_valid {A B k : Nat} {cnf₁ : CNF A} {cnf₂ : CNF B}
    (f : Fin A → Fin B) (hax : ∀ c ∈ cnf₁, mapClauseVar f c ∈ cnf₂)
    (ss : List (ResKStep A)) :
    ∀ prev : List (ResKDNF A),
      resKStepsValid k cnf₁ prev ss = true →
      resKStepsValid k cnf₂ (prev.map (mapResKDNFVar f)) (ss.map (mapResKStepVar f)) = true := by
  induction ss with
  | nil => intro _ _; rfl
  | cons s ss ih =>
      intro prev hv
      simp only [resKStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, resKStepsValid, Bool.and_eq_true]
      refine ⟨mapResKStepVar_valid f hax hv.1, ?_⟩
      have h := ih (prev ++ [s.dnf]) hv.2
      rwa [List.map_append, List.map_singleton, ← mapResKStepVar_dnf] at h

/-- Lift any `ResKProof k cnf₁` along a variable injection `f` preserving `cnf₁ ⊆ cnf₂`, preserving
`symbolSize` identically. -/
def mapResKProofVar {A B k : Nat} {cnf₁ : CNF A} {cnf₂ : CNF B}
    (f : Fin A → Fin B) (hax : ∀ c ∈ cnf₁, mapClauseVar f c ∈ cnf₂)
    (π : ResKProof k cnf₁) : ResKProof k cnf₂ where
  steps := π.steps.map (mapResKStepVar f)
  valid := mapResKSteps_valid f hax π.steps [] π.valid
  nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
  last_nil := by rw [List.getLast_map, mapResKStepVar_dnf, π.last_nil]; rfl

private theorem resKStepsSymbolSize_map {A B : Nat} (f : Fin A → Fin B) :
    ∀ ss : List (ResKStep A), resKStepsSymbolSize (ss.map (mapResKStepVar f)) = resKStepsSymbolSize ss
  | [] => rfl
  | s :: ss => by
      simp only [List.map_cons, resKStepsSymbolSize, mapResKStepVar_dnf, dnfSize_mapResKDNFVar,
        resKStepsSymbolSize_map f ss]

/-- `mapResKProofVar` preserves `symbolSize` identically. -/
theorem mapResKProofVar_symbolSize {A B k : Nat} {cnf₁ : CNF A} {cnf₂ : CNF B}
    (f : Fin A → Fin B) (hax : ∀ c ∈ cnf₁, mapClauseVar f c ∈ cnf₂) (π : ResKProof k cnf₁) :
    (mapResKProofVar f hax π).symbolSize = π.symbolSize := by
  dsimp only [ResKProof.symbolSize, mapResKProofVar]
  rw [resKStepsSymbolSize_map]

/-- Lift a `Res(k)` refutation of `wphpSurplusCNF m₁ n` to `wphpSurplusCNF m₂ n` for `m₁ ≤ m₂`. -/
theorem resKProof_wphp_mono {k m₁ m₂ n : Nat} (hm : m₁ ≤ m₂)
    (π : ResKProof k (wphpSurplusCNF m₁ n)) :
    ∃ π' : ResKProof k (wphpSurplusCNF m₂ n), π'.symbolSize = π.symbolSize :=
  ⟨mapResKProofVar (wphpEmbedVar hm) (fun _ hc => mapClauseVar_mem_wphpSurplusCNF hm hc) π,
    mapResKProofVar_symbolSize _ _ π⟩

/-! ## Section 2: `AC⁰` Formula Substitution & Block-Composition Algebra (`composeWPHPStep`) -/

mutual
  /-- Propositional variable substitution `φ[v ↦ σ v]` on `AC02Formula A`. -/
  def substAC02Formula {A B : Nat} (σ : Fin A → AC02Formula B) : AC02Formula A → AC02Formula B
    | .var v => σ v
    | .const b => .const b
    | .neg φ => .neg (substAC02Formula σ φ)
    | .andList fs => .andList (substAC02List σ fs)
    | .orList fs => .orList (substAC02List σ fs)
    | .xorList fs => .xorList (substAC02List σ fs)

  /-- Map `substAC02Formula σ` over a list of subformulas. -/
  def substAC02List {A B : Nat} (σ : Fin A → AC02Formula B) :
      List (AC02Formula A) → List (AC02Formula B)
    | [] => []
    | f :: rest => substAC02Formula σ f :: substAC02List σ rest
end

private theorem substAC02List_eq_map {A B : Nat} (σ : Fin A → AC02Formula B)
    (fs : List (AC02Formula A)) :
    substAC02List σ fs = fs.map (substAC02Formula σ) := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
      dsimp only [substAC02List]
      rw [ih]; rfl

mutual
  /-- Semantic evaluation law for `substAC02Formula`. -/
  theorem substAC02Formula_eval {A B : Nat} (σ : Fin A → AC02Formula B) (a : Assignment B) :
      ∀ φ : AC02Formula A,
        (substAC02Formula σ φ).eval a = φ.eval (fun v => (σ v).eval a)
    | .var _ | .const _ => rfl
    | .neg φ => by
        dsimp only [substAC02Formula, AC02Formula.eval]
        rw [substAC02Formula_eval σ a φ]
    | .andList fs => by
        dsimp only [substAC02Formula, AC02Formula.eval]
        exact substAC02List_evalAnd σ a fs
    | .orList fs => by
        dsimp only [substAC02Formula, AC02Formula.eval]
        exact substAC02List_evalOr σ a fs
    | .xorList fs => by
        dsimp only [substAC02Formula, AC02Formula.eval]
        exact substAC02List_evalXor σ a fs

  /-- Semantic `evalAnd` compatibility under `substAC02List`. -/
  theorem substAC02List_evalAnd {A B : Nat} (σ : Fin A → AC02Formula B) (a : Assignment B) :
      ∀ fs : List (AC02Formula A),
        AC02Formula.eval.evalAnd a (substAC02List σ fs) =
          AC02Formula.eval.evalAnd (fun v => (σ v).eval a) fs
    | [] => rfl
    | f :: rest => by
        dsimp only [substAC02List, AC02Formula.eval.evalAnd]
        rw [substAC02Formula_eval σ a f, substAC02List_evalAnd σ a rest]

  /-- Semantic `evalOr` compatibility under `substAC02List`. -/
  theorem substAC02List_evalOr {A B : Nat} (σ : Fin A → AC02Formula B) (a : Assignment B) :
      ∀ fs : List (AC02Formula A),
        AC02Formula.eval.evalOr a (substAC02List σ fs) =
          AC02Formula.eval.evalOr (fun v => (σ v).eval a) fs
    | [] => rfl
    | f :: rest => by
        dsimp only [substAC02List, AC02Formula.eval.evalOr]
        rw [substAC02Formula_eval σ a f, substAC02List_evalOr σ a rest]

  /-- Semantic `evalXor` compatibility under `substAC02List`. -/
  theorem substAC02List_evalXor {A B : Nat} (σ : Fin A → AC02Formula B) (a : Assignment B) :
      ∀ fs : List (AC02Formula A),
        AC02Formula.eval.evalXor a (substAC02List σ fs) =
          AC02Formula.eval.evalXor (fun v => (σ v).eval a) fs
    | [] => rfl
    | f :: rest => by
        dsimp only [substAC02List, AC02Formula.eval.evalXor]
        rw [substAC02Formula_eval σ a f, substAC02List_evalXor σ a rest]
end

mutual
  /-- `substAC02Formula` preserves XOR-freeness whenever `σ` outputs XOR-free formulas. -/
  theorem substAC02Formula_hasNoXor {A B : Nat} (σ : Fin A → AC02Formula B)
      (hσ : ∀ v, (σ v).hasNoXor = true) :
      ∀ φ : AC02Formula A, φ.hasNoXor = true → (substAC02Formula σ φ).hasNoXor = true
    | .var v, _ => hσ v
    | .const _, _ => rfl
    | .neg φ, h => substAC02Formula_hasNoXor σ hσ φ h
    | .andList fs, h => substAC02List_hasNoXor σ hσ fs h
    | .orList fs, h => substAC02List_hasNoXor σ hσ fs h
    | .xorList _, h => by cases h

  /-- List helper for `substAC02Formula_hasNoXor`. -/
  theorem substAC02List_hasNoXor {A B : Nat} (σ : Fin A → AC02Formula B)
      (hσ : ∀ v, (σ v).hasNoXor = true) :
      ∀ fs : List (AC02Formula A),
        AC02Formula.hasNoXor.allNoXor fs = true →
        AC02Formula.hasNoXor.allNoXor (substAC02List σ fs) = true
    | [], _ => rfl
    | f :: rest, h => by
        dsimp only [substAC02List, AC02Formula.hasNoXor.allNoXor] at h ⊢
        rw [Bool.and_eq_true] at h ⊢
        exact ⟨substAC02Formula_hasNoXor σ hσ f h.1, substAC02List_hasNoXor σ hσ rest h.2⟩
end

mutual
  /-- Depth additivity for `substAC02Formula`: if every `σ v` has depth `≤ d₂`, then
  `(substAC02Formula σ φ).depth ≤ φ.depth + d₂`. -/
  theorem substAC02Formula_depth_le {A B : Nat} (σ : Fin A → AC02Formula B) (d₂ : Nat)
      (hσ : ∀ v, (σ v).depth ≤ d₂) :
      ∀ φ : AC02Formula A, (substAC02Formula σ φ).depth ≤ φ.depth + d₂
    | .var v => Nat.le_trans (hσ v) (Nat.le_add_left d₂ 0)
    | .const _ => Nat.zero_le _
    | .neg φ => substAC02Formula_depth_le σ d₂ hσ φ
    | .andList fs => by
        dsimp only [substAC02Formula, AC02Formula.depth]
        have h := substAC02List_maxDepth_le σ d₂ hσ fs
        omega
    | .orList fs => by
        dsimp only [substAC02Formula, AC02Formula.depth]
        have h := substAC02List_maxDepth_le σ d₂ hσ fs
        omega
    | .xorList fs => by
        dsimp only [substAC02Formula, AC02Formula.depth]
        have h := substAC02List_maxDepth_le σ d₂ hσ fs
        omega

  /-- List helper for `substAC02Formula_depth_le`. -/
  theorem substAC02List_maxDepth_le {A B : Nat} (σ : Fin A → AC02Formula B) (d₂ : Nat)
      (hσ : ∀ v, (σ v).depth ≤ d₂) :
      ∀ fs : List (AC02Formula A),
        AC02Formula.depth.maxDepth (substAC02List σ fs) ≤
          AC02Formula.depth.maxDepth fs + d₂
    | [] => by simp [substAC02List, AC02Formula.depth.maxDepth]
    | f :: rest => by
        dsimp only [substAC02List, AC02Formula.depth.maxDepth]
        have hf := substAC02Formula_depth_le σ d₂ hσ f
        have hr := substAC02List_maxDepth_le σ d₂ hσ rest
        omega
end

mutual
  /-- AST size bound for `substAC02Formula`: `(substAC02Formula σ φ).size ≤ φ.size * M` when `1 ≤ M`. -/
  theorem substAC02Formula_size_le {A B : Nat} (σ : Fin A → AC02Formula B) (M : Nat) (hM : 1 ≤ M)
      (hσ : ∀ v, (σ v).size ≤ M) :
      ∀ φ : AC02Formula A, (substAC02Formula σ φ).size ≤ φ.size * M
    | .var v => by simpa [substAC02Formula, AC02Formula.size] using hσ v
    | .const _ => by simpa [substAC02Formula, AC02Formula.size] using hM
    | .neg φ => by
        have ih := substAC02Formula_size_le σ M hM hσ φ
        dsimp only [substAC02Formula, AC02Formula.size]
        rw [Nat.add_mul, Nat.one_mul]
        omega
    | .andList fs => by
        dsimp only [substAC02Formula, AC02Formula.size]
        rw [Nat.add_mul, Nat.one_mul]
        have h := substAC02List_sumSize_le σ M hM hσ fs
        omega
    | .orList fs => by
        dsimp only [substAC02Formula, AC02Formula.size]
        rw [Nat.add_mul, Nat.one_mul]
        have h := substAC02List_sumSize_le σ M hM hσ fs
        omega
    | .xorList fs => by
        dsimp only [substAC02Formula, AC02Formula.size]
        rw [Nat.add_mul, Nat.one_mul]
        have h := substAC02List_sumSize_le σ M hM hσ fs
        omega

  /-- List helper for `substAC02Formula_size_le`. -/
  theorem substAC02List_sumSize_le {A B : Nat} (σ : Fin A → AC02Formula B) (M : Nat) (hM : 1 ≤ M)
      (hσ : ∀ v, (σ v).size ≤ M) :
      ∀ fs : List (AC02Formula A),
        AC02Formula.size.sumSize (substAC02List σ fs) ≤
          AC02Formula.size.sumSize fs * M
    | [] => by simp [substAC02List, AC02Formula.size.sumSize]
    | f :: rest => by
        dsimp only [substAC02List, AC02Formula.size.sumSize]
        rw [Nat.add_mul]
        exact Nat.add_le_add (substAC02Formula_size_le σ M hM hσ f)
          (substAC02List_sumSize_le σ M hM hσ rest)
end

/-- Propositional relation mapping `A` pigeons to `B` holes via `AC02Formula N` indicators. -/
abbrev AC0Rel (N A B : Nat) := Fin A → Fin B → AC02Formula N

/-- Base relation `baseWPHPRel m n` reading the atomic variables of `wphpSurplusCNF m n`. -/
def baseWPHPRel (m n : Nat) : AC0Rel (m * n) m n :=
  fun i j => .var (wphpVar m n i j)

/-- Single-step block composition `Q(u, j) := ⋁_{v < B} (R₁(u, v) ∧ R₂(v, j))`. -/
def composeWPHPStep {N A B C : Nat} (R₁ : AC0Rel N A B) (R₂ : AC0Rel N B C) : AC0Rel N A C :=
  fun u j => .orList ((List.finRange B).map fun v => .andList [R₁ u v, R₂ v j])

/-- Semantic evaluation of `composeWPHPStep R₁ R₂`: `Q(u, j) = true ↔ ∃ v, R₁(u, v) = true ∧ R₂(v, j) = true`. -/
theorem composeWPHPStep_eval {N A B C : Nat} (R₁ : AC0Rel N A B) (R₂ : AC0Rel N B C)
    (a : Assignment N) (u : Fin A) (j : Fin C) :
    (composeWPHPStep R₁ R₂ u j).eval a = true ↔
      ∃ v : Fin B, (R₁ u v).eval a = true ∧ (R₂ v j).eval a = true := by
  dsimp only [composeWPHPStep, AC02Formula.eval]
  have hor : ∀ xs : List (AC02Formula N),
      AC02Formula.eval.evalOr a xs = true ↔ ∃ f ∈ xs, f.eval a = true := by
    intro xs
    induction xs with
    | nil => simp [AC02Formula.eval.evalOr]
    | cons x xs ih =>
        dsimp only [AC02Formula.eval.evalOr]
        rw [Bool.or_eq_true, ih]
        exact ⟨fun h => h.elim (fun h1 => ⟨x, List.mem_cons_self, h1⟩)
            (fun ⟨f, hf, h2⟩ => ⟨f, List.mem_cons_of_mem x hf, h2⟩),
          fun ⟨f, hf, h2⟩ => (List.mem_cons.mp hf).elim
            (fun heq => Or.inl (heq ▸ h2)) (fun hm => Or.inr ⟨f, hm, h2⟩)⟩
  rw [hor]
  constructor
  · rintro ⟨f, hf, hfe⟩
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
    dsimp only [AC02Formula.eval, AC02Formula.eval.evalAnd] at hfe
    simp only [Bool.and_eq_true, Bool.and_true] at hfe
    exact ⟨v, hfe⟩
  · rintro ⟨v, h1, h2⟩
    refine ⟨.andList [R₁ u v, R₂ v j], List.mem_map_of_mem (List.mem_finRange v), ?_⟩
    simp only [AC02Formula.eval, AC02Formula.eval.evalAnd, h1, h2, Bool.and_self]

/-- Depth bound for `composeWPHPStep`: `depth (composeWPHPStep R₁ R₂ u j) ≤ max d₁ d₂ + 2`. -/
theorem composeWPHPStep_depth {N A B C d₁ d₂ : Nat}
    {R₁ : AC0Rel N A B} {R₂ : AC0Rel N B C}
    (h1 : ∀ u v, (R₁ u v).depth ≤ d₁) (h2 : ∀ v j, (R₂ v j).depth ≤ d₂)
    (u : Fin A) (j : Fin C) :
    (composeWPHPStep R₁ R₂ u j).depth ≤ max d₁ d₂ + 2 := by
  dsimp only [composeWPHPStep, AC02Formula.depth]
  suffices h : AC02Formula.depth.maxDepth
      ((List.finRange B).map fun v => AC02Formula.andList [R₁ u v, R₂ v j]) ≤ max d₁ d₂ + 1 by
    omega
  have haux : ∀ xs : List (Fin B),
      AC02Formula.depth.maxDepth
        (xs.map fun v => AC02Formula.andList [R₁ u v, R₂ v j]) ≤ max d₁ d₂ + 1 := by
    intro xs
    induction xs with
    | nil => exact Nat.zero_le _
    | cons v vs ih =>
        rw [List.map_cons]
        dsimp only [AC02Formula.depth.maxDepth, AC02Formula.depth]
        have hv1 := h1 u v
        have hv2 := h2 v j
        have hm : AC02Formula.depth.maxDepth [R₁ u v, R₂ v j] ≤ max d₁ d₂ := by
          dsimp only [AC02Formula.depth.maxDepth]; omega
        omega
  exact haux (List.finRange B)

/-- `composeWPHPStep` preserves XOR-freeness. -/
theorem composeWPHPStep_hasNoXor {N A B C : Nat}
    {R₁ : AC0Rel N A B} {R₂ : AC0Rel N B C}
    (h1 : ∀ u v, (R₁ u v).hasNoXor = true) (h2 : ∀ v j, (R₂ v j).hasNoXor = true)
    (u : Fin A) (j : Fin C) :
    (composeWPHPStep R₁ R₂ u j).hasNoXor = true := by
  dsimp only [composeWPHPStep, AC02Formula.hasNoXor]
  have haux : ∀ xs : List (Fin B),
      AC02Formula.hasNoXor.allNoXor
        (xs.map fun v => AC02Formula.andList [R₁ u v, R₂ v j]) = true := by
    intro xs
    induction xs with
    | nil => rfl
    | cons v vs ih =>
        rw [List.map_cons]
        dsimp only [AC02Formula.hasNoXor.allNoXor, AC02Formula.hasNoXor]
        rw [h1 u v, h2 v j, ih]; rfl
  exact haux (List.finRange B)

/-- AST size bound for `composeWPHPStep`: bounded linearly in `B * (S₁ + S₂ + 1) + 1`. -/
theorem composeWPHPStep_size_le {N A B C S₁ S₂ : Nat}
    {R₁ : AC0Rel N A B} {R₂ : AC0Rel N B C}
    (h1 : ∀ u v, (R₁ u v).size ≤ S₁) (h2 : ∀ v j, (R₂ v j).size ≤ S₂)
    (u : Fin A) (j : Fin C) :
    (composeWPHPStep R₁ R₂ u j).size ≤ B * (S₁ + S₂ + 1) + 1 := by
  dsimp only [composeWPHPStep, AC02Formula.size]
  have haux : ∀ xs : List (Fin B),
      AC02Formula.size.sumSize
        (xs.map fun v => AC02Formula.andList [R₁ u v, R₂ v j]) ≤ xs.length * (S₁ + S₂ + 1) := by
    intro xs
    induction xs with
    | nil => simp [AC02Formula.size.sumSize]
    | cons v vs ih =>
        rw [List.map_cons]
        dsimp only [AC02Formula.size.sumSize, AC02Formula.size, List.length_cons]
        have hv1 := h1 u v
        have hv2 := h2 v j
        rw [Nat.add_mul, Nat.one_mul]
        omega
  have hle := haux (List.finRange B)
  rw [List.length_finRange] at hle
  omega

/-- Totality sequent for relation `R : AC0Rel N A B` at pigeon `u : Fin A`: `⇒ ⋁_{j < B} R(u, j)`. -/
def ac0RelTotality {N A B : Nat} (R : AC0Rel N A B) (u : Fin A) : AC0Sequent N :=
  ⟨[], [.orList ((List.finRange B).map (R u))]⟩

/-- Injectivity sequent for relation `R : AC0Rel N A B` at `(u₁, u₂, j)`: `R(u₁, j), R(u₂, j) ⇒`. -/
def ac0RelInjectivity {N A B : Nat} (R : AC0Rel N A B) (u₁ u₂ : Fin A) (j : Fin B) : AC0Sequent N :=
  ⟨[R u₁ j, R u₂ j], []⟩

private theorem ac0MaxDepth_le_iff {N : Nat} :
    ∀ (fs : List (AC02Formula N)) (d : Nat),
      AC02Formula.depth.maxDepth fs ≤ d ↔ ∀ f ∈ fs, f.depth ≤ d
  | [], _ => ⟨(fun _ _ h => by cases h), (fun _ => Nat.zero_le _)⟩
  | f :: fs, d => by
      dsimp only [AC02Formula.depth.maxDepth]
      rw [Nat.max_le, ac0MaxDepth_le_iff fs d]
      constructor
      · intro ⟨hf, hfs⟩ x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hf
        · exact hfs x hx'
      · intro h
        exact ⟨h f List.mem_cons_self, fun x hx => h x (List.mem_cons_of_mem f hx)⟩

private theorem ac0SumSize_le_of {N : Nat} :
    ∀ (fs : List (AC02Formula N)) (M : Nat),
      (∀ f ∈ fs, f.size ≤ M) → AC02Formula.size.sumSize fs ≤ fs.length * M
  | [], _, _ => by simp [AC02Formula.size.sumSize]
  | f :: fs, M, hall => by
      have hf := hall f List.mem_cons_self
      have hfs := ac0SumSize_le_of fs M (fun g hg => hall g (List.mem_cons_of_mem f hg))
      dsimp only [AC02Formula.size.sumSize, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]
      omega

private theorem ac0Seq_depth_le_iff {N : Nat} (S : AC0Sequent N) (d : Nat) :
    S.depth ≤ d ↔ (∀ φ ∈ S.lhs, φ.depth ≤ d) ∧ (∀ ψ ∈ S.rhs, ψ.depth ≤ d) := by
  dsimp only [AC0Sequent.depth]
  rw [Nat.max_le, ac0MaxDepth_le_iff, ac0MaxDepth_le_iff]

private theorem ac0Seq_size_le_of {N : Nat} {S : AC0Sequent N} {L M : Nat}
    (hlen : S.lhs.length + S.rhs.length ≤ L)
    (hL : ∀ φ ∈ S.lhs, φ.size ≤ M) (hR : ∀ ψ ∈ S.rhs, ψ.size ≤ M) :
    S.size ≤ L * M + 1 := by
  dsimp only [AC0Sequent.size]
  have h1 := ac0SumSize_le_of S.lhs M hL
  have h2 := ac0SumSize_le_of S.rhs M hR
  have hsum : S.lhs.length * M + S.rhs.length * M = (S.lhs.length + S.rhs.length) * M :=
    (Nat.add_mul _ _ _).symm
  have h3 : (S.lhs.length + S.rhs.length) * M ≤ L * M := Nat.mul_le_mul_right M hlen
  omega

/-- Base totality sequent of `baseWPHPRel m n` is derived in `1` step (`hyp`) at depth `1`. -/
theorem baseWPHPRel_totality {m n d w : Nat} (hd : 1 ≤ d) (hw : n + 2 ≤ w) (i : Fin m) :
    AC0Derives (wphpSurplusCNF m n) d [] w (ac0RelTotality (baseWPHPRel m n) i) 1 := by
  have heq : clauseToAC02 (wphpTotalityClause m n i) =
      .orList ((List.finRange n).map (baseWPHPRel m n i)) := by
    dsimp only [clauseToAC02, wphpTotalityClause, weakPhpTotalityClause, baseWPHPRel]
    rw [List.map_map]; rfl
  have hseq : ac0RelTotality (baseWPHPRel m n) i =
      ⟨[], [clauseToAC02 (wphpTotalityClause m n i)]⟩ := by
    dsimp only [ac0RelTotality]; rw [heq]
  rw [hseq]
  refine AC0Derives.hyp (wphpTotalityClause m n i) (wphpTotalityClause_mem i) ?_ ?_
  · rw [ac0Seq_depth_le_iff]
    refine ⟨(fun _ h => by cases h), (fun ψ hψ => ?_)⟩
    obtain rfl := List.mem_singleton.mp hψ
    dsimp only [clauseToAC02, AC02Formula.depth]
    suffices hm : AC02Formula.depth.maxDepth
        ((wphpTotalityClause m n i).map litToAC02) ≤ 0 by omega
    rw [ac0MaxDepth_le_iff]
    intro f hf
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf
    rw [litToAC02_depth]
  · dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, clauseToAC02, AC02Formula.size,
      wphpTotalityClause, weakPhpTotalityClause]
    have hsum : AC02Formula.size.sumSize
        (((List.finRange n).map (fun j => ⟨weakPhpVar m n i j, true⟩)).map litToAC02) = n := by
      rw [List.map_map]
      have haux : ∀ xs : List (Fin n),
          AC02Formula.size.sumSize (xs.map (litToAC02 ∘ fun j => ⟨weakPhpVar m n i j, true⟩)) =
            xs.length := by
        intro xs
        induction xs with
        | nil => rfl
        | cons x xs ih =>
            rw [List.map_cons]
            simp only [Function.comp_apply, litToAC02, AC02Formula.size.sumSize,
              AC02Formula.size, ↓reduceIte, List.length_cons]
            rw [ih]; omega
      rw [haux, List.length_finRange]
    rw [hsum]; omega

/-- Base injectivity sequent of `baseWPHPRel m n` (`i₁ < i₂`) is derived in `10` steps at depth `1`. -/
theorem baseWPHPRel_injectivity {m n d w : Nat} (hd : 1 ≤ d) (hw : 8 ≤ w)
    {i₁ i₂ : Fin m} (hlt : i₁.val < i₂.val) (j : Fin n) :
    AC0Derives (wphpSurplusCNF m n) d [] w (ac0RelInjectivity (baseWPHPRel m n) i₁ i₂ j) 10 := by
  let v₁ := wphpVar m n i₁ j
  let v₂ := wphpVar m n i₂ j
  let φ₁ : AC02Formula (m * n) := .var v₁
  let φ₂ : AC02Formula (m * n) := .var v₂
  let injC := wphpInjectivityClause m n i₁ i₂ j
  have hφ₁_d : φ₁.depth = 0 := rfl
  have hφ₂_d : φ₂.depth = 0 := rfl
  have hφ₁_s : φ₁.size = 1 := rfl
  have hφ₂_s : φ₂.size = 1 := rfl
  have hcl_eq : clauseToAC02 injC = .orList [.neg φ₁, .neg φ₂] := rfl
  have hax1 : AC0Derives (wphpSurplusCNF m n) d [] w ⟨[φ₁], [φ₁]⟩ 1 :=
    AC0Derives.ax φ₁ rfl
      (by simp [AC0Sequent.depth, AC02Formula.depth.maxDepth, hφ₁_d])
      (by simp [AC0Sequent.size, AC02Formula.size.sumSize, hφ₁_s]; omega)
  have hax2 : AC0Derives (wphpSurplusCNF m n) d [] w ⟨[φ₂], [φ₂]⟩ 1 :=
    AC0Derives.ax φ₂ rfl
      (by simp [AC0Sequent.depth, AC02Formula.depth.maxDepth, hφ₂_d])
      (by simp [AC0Sequent.size, AC02Formula.size.sumSize, hφ₂_s]; omega)
  have hhyp : AC0Derives (wphpSurplusCNF m n) d [] w ⟨[], [clauseToAC02 injC]⟩ 1 :=
    AC0Derives.hyp injC (wphpInjectivityClause_mem hlt j)
      (by simp [hcl_eq, AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth,
            hφ₁_d, hφ₂_d]; omega)
      (by simp [hcl_eq, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size,
            hφ₁_s, hφ₂_s]; omega)
  have h1 := AC0DerivesL.append hax1 (AC0DerivesL.append hax2 hhyp)
  have hstep1 : AC0DerivesL (wphpSurplusCNF m n) d
      ([⟨[φ₁], [φ₁]⟩, ⟨[φ₂], [φ₂]⟩, ⟨[], [clauseToAC02 injC]⟩] ++ []) w
      [⟨[.neg φ₁, φ₁, φ₂], []⟩, ⟨[.neg φ₂, φ₁, φ₂], []⟩] 4 := by
    have hs1 : AC0Derives (wphpSurplusCNF m n) d
        [⟨[φ₁], [φ₁]⟩, ⟨[φ₂], [φ₂]⟩, ⟨[], [clauseToAC02 injC]⟩] w ⟨[φ₁, φ₂], [φ₁]⟩ 1 :=
      AC0Derives.struct_of_avail ⟨[φ₁], [φ₁]⟩ List.mem_cons_self [φ₁, φ₂] [φ₁]
        (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact List.mem_cons_self)
        (fun _ hx => hx)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h
          · rfl
          · obtain rfl := List.mem_singleton.mp h; rfl)
        (fun x hx => by obtain rfl := List.mem_singleton.mp hx; rfl)
        (by simp [AC0Sequent.depth, AC02Formula.depth.maxDepth, hφ₁_d, hφ₂_d])
        (by simp [AC0Sequent.size, AC02Formula.size.sumSize, hφ₁_s, hφ₂_s]; omega)
    have hs2 : AC0Derives (wphpSurplusCNF m n) d
        [⟨[φ₁], [φ₁]⟩, ⟨[φ₂], [φ₂]⟩, ⟨[], [clauseToAC02 injC]⟩] w ⟨[φ₁, φ₂], [φ₂]⟩ 1 :=
      AC0Derives.struct_of_avail ⟨[φ₂], [φ₂]⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
        [φ₁, φ₂] [φ₂]
        (fun x hx => by
          obtain rfl := List.mem_singleton.mp hx
          exact List.mem_cons_of_mem _ List.mem_cons_self)
        (fun _ hx => hx)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h
          · rfl
          · obtain rfl := List.mem_singleton.mp h; rfl)
        (fun x hx => by obtain rfl := List.mem_singleton.mp hx; rfl)
        (by simp [AC0Sequent.depth, AC02Formula.depth.maxDepth, hφ₁_d, hφ₂_d])
        (by simp [AC0Sequent.size, AC02Formula.size.sumSize, hφ₁_s, hφ₂_s]; omega)
    have hmid := AC0DerivesL.chain (AC0DerivesL.append hs1 hs2)
      (AC0DerivesL.append
        (AC0Derives.negL_of_avail φ₁ [φ₁, φ₂] [] List.mem_cons_self
          (by simp [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth,
                hφ₁_d, hφ₂_d])
          (by simp [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size,
                hφ₁_s, hφ₂_s]; omega))
        (AC0Derives.negL_of_avail φ₂ [φ₁, φ₂] []
          (List.mem_cons_of_mem _ List.mem_cons_self)
          (by simp [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth,
                hφ₁_d, hφ₂_d])
          (by simp [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size,
                hφ₁_s, hφ₂_s]; omega)))
    exact hmid.steps_le (by omega)
  have hchain1 := AC0DerivesL.chain_keep h1 hstep1
  have hstep2 : AC0Derives (wphpSurplusCNF m n) d
      ([⟨[φ₁], [φ₁]⟩, ⟨[φ₂], [φ₂]⟩, ⟨[], [clauseToAC02 injC]⟩,
        ⟨[.neg φ₁, φ₁, φ₂], []⟩, ⟨[.neg φ₂, φ₁, φ₂], []⟩] ++ []) w
      ⟨[clauseToAC02 injC, φ₁, φ₂], []⟩ 1 := by
    rw [hcl_eq]
    refine AC0Derives.orL_of_avail [.neg φ₁, .neg φ₂] [φ₁, φ₂] []
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | h
        · rfl
        · obtain rfl := List.mem_singleton.mp h; rfl)
      (fun _ h => by cases h)
      (fun f hf => ?_)
      (by simp [AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth,
            hφ₁_d, hφ₂_d]; omega)
      (by simp [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size,
            hφ₁_s, hφ₂_s]; omega)
    rcases List.mem_cons.mp hf with rfl | hf'
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))
    · obtain rfl := List.mem_singleton.mp hf'
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hchain2 := AC0DerivesL.chain_keep hchain1 (by simpa [List.append_nil] using hstep2)
  have hfin : AC0Derives (wphpSurplusCNF m n) d
      ([⟨[φ₁], [φ₁]⟩, ⟨[φ₂], [φ₂]⟩, ⟨[], [clauseToAC02 injC]⟩,
        ⟨[.neg φ₁, φ₁, φ₂], []⟩, ⟨[.neg φ₂, φ₁, φ₂], []⟩,
        ⟨[clauseToAC02 injC, φ₁, φ₂], []⟩] ++ []) w ⟨[φ₁, φ₂], []⟩ 2 := by
    have hw_hyp : AC0Derives (wphpSurplusCNF m n) d
        [⟨[φ₁], [φ₁]⟩, ⟨[φ₂], [φ₂]⟩, ⟨[], [clauseToAC02 injC]⟩,
          ⟨[.neg φ₁, φ₁, φ₂], []⟩, ⟨[.neg φ₂, φ₁, φ₂], []⟩,
          ⟨[clauseToAC02 injC, φ₁, φ₂], []⟩] w
        ⟨[φ₁, φ₂], [clauseToAC02 injC]⟩ 1 :=
      AC0Derives.struct_of_avail ⟨[], [clauseToAC02 injC]⟩
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        [φ₁, φ₂] [clauseToAC02 injC]
        (fun _ h => by cases h)
        (fun _ hx => hx)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h
          · rfl
          · obtain rfl := List.mem_singleton.mp h; rfl)
        (fun x hx => by
          obtain rfl := List.mem_singleton.mp hx
          simp only [hcl_eq, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor]; rfl)
        (by simp [hcl_eq, AC0Sequent.depth, AC02Formula.depth.maxDepth, AC02Formula.depth,
              hφ₁_d, hφ₂_d]; omega)
        (by simp [hcl_eq, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size,
              hφ₁_s, hφ₂_s]; omega)
    have hcut : AC0Derives (wphpSurplusCNF m n) d
        (⟨[φ₁, φ₂], [clauseToAC02 injC]⟩ ::
          [⟨[φ₁], [φ₁]⟩, ⟨[φ₂], [φ₂]⟩, ⟨[], [clauseToAC02 injC]⟩,
          ⟨[.neg φ₁, φ₁, φ₂], []⟩, ⟨[.neg φ₂, φ₁, φ₂], []⟩,
          ⟨[clauseToAC02 injC, φ₁, φ₂], []⟩]) w ⟨[φ₁, φ₂], []⟩ 1 :=
      AC0Derives.cut_of_avail (clauseToAC02 injC) [φ₁, φ₂] []
        List.mem_cons_self
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            List.mem_cons_self))))))
        (by simp [AC0Sequent.depth, AC02Formula.depth.maxDepth, hφ₁_d, hφ₂_d])
        (by simp [AC0Sequent.size, AC02Formula.size.sumSize, hφ₁_s, hφ₂_s]; omega)
    exact (AC0DerivesL.chain hw_hyp hcut).steps_le (by omega)
  have hfull : AC0Derives (wphpSurplusCNF m n) d [] w ⟨[φ₁, φ₂], []⟩ (1 + 1 + 1 + 4 + 1 + 2) := by
    have := AC0DerivesL.chain hchain2 hfin
    simpa [List.append_assoc] using this
  exact hfull.steps_le (by omega)

/-- Depth-preserving `AC0Derives` totality preservation for `composeWPHPStep R₁ R₂`:
if `avail` contains `ac0RelTotality R₁ u` and `ac0RelTotality R₂ v` for all `v : Fin B`,
then `ac0RelTotality (composeWPHPStep R₁ R₂) u` is derivable at depth `≤ d` (when
`max d₁ d₂ + 3 ≤ d`) in `≤ 9 * B * C + 7 * B + 4` steps. -/
theorem composeWPHPStep_totality {N A B C d₁ d₂ d w : Nat} {cnf : CNF N}
    {avail : List (AC0Sequent N)}
    (R₁ : AC0Rel N A B) (R₂ : AC0Rel N B C)
    (u : Fin A) (S₁ S₂ : Nat)
    (hd₁ : ∀ x v, (R₁ x v).depth ≤ d₁) (hd₂ : ∀ v j, (R₂ v j).depth ≤ d₂)
    (hdp : max d₁ d₂ + 3 ≤ d)
    (hnx₁ : ∀ x v, (R₁ x v).hasNoXor = true) (hnx₂ : ∀ v j, (R₂ v j).hasNoXor = true)
    (hs₁ : ∀ x v, (R₁ x v).size ≤ S₁) (hs₂ : ∀ v j, (R₂ v j).size ≤ S₂)
    (hw : (B + 2 * C + 4) * (B * (S₁ + S₂ + 2) + S₁ + S₂ + 4) ≤ w)
    (htot₁ : ac0RelTotality R₁ u ∈ avail)
    (htot₂ : ∀ v : Fin B, ac0RelTotality R₂ v ∈ avail) :
    AC0Derives cnf d avail w (ac0RelTotality (composeWPHPStep R₁ R₂) u) (9 * B * C + 7 * B + 4) := by
  let Q := composeWPHPStep R₁ R₂
  let totQ : AC02Formula N := .orList ((List.finRange C).map (Q u))
  have hQ_d : ∀ j : Fin C, (Q u j).depth ≤ d - 1 := fun j => by
    have h := composeWPHPStep_depth hd₁ hd₂ u j
    dsimp only [Q]
    omega
  have htotQ_d : totQ.depth ≤ d := by
    have hm : AC02Formula.depth.maxDepth ((List.finRange C).map (Q u)) ≤ d - 1 := by
      rw [ac0MaxDepth_le_iff]
      intro f hf
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
      exact hQ_d j
    have hdep : totQ.depth = 1 + AC02Formula.depth.maxDepth ((List.finRange C).map (Q u)) := rfl
    omega
  have hQ_nx : ∀ j : Fin C, (Q u j).hasNoXor = true := fun j =>
    composeWPHPStep_hasNoXor hnx₁ hnx₂ u j
  have htotQ_nx : totQ.hasNoXor = true := by
    dsimp only [totQ, AC02Formula.hasNoXor]
    have haux : ∀ xs : List (Fin C),
        AC02Formula.hasNoXor.allNoXor (xs.map (Q u)) = true := by
      intro xs
      induction xs with
      | nil => rfl
      | cons j js ih =>
          rw [List.map_cons]
          dsimp only [AC02Formula.hasNoXor.allNoXor]
          rw [hQ_nx j, ih]; rfl
    exact haux (List.finRange C)
  let M : Nat := B * (S₁ + S₂ + 2) + S₁ + S₂ + 4
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hwM : (B + 2 * C + 4) * M ≤ w := hw
  have hW_coef : ∀ a : Nat, a ≤ B + 2 * C + 4 → a * M ≤ w := fun a ha =>
    Nat.le_trans (Nat.mul_le_mul_right M ha) hwM
  have h4M : 4 * M ≤ w := hW_coef 4 (by omega)
  have hC4M : (C + 4) * M ≤ w := hW_coef (C + 4) (by omega)
  have h2C4M : (2 * C + 4) * M ≤ w := hW_coef (2 * C + 4) (by omega)
  have hBC3M : (B + C + 3) * M ≤ w := hW_coef (B + C + 3) (by omega)
  have hQ_s : ∀ j : Fin C, (Q u j).size ≤ M := fun j => by
    have hB_le : B * (S₁ + S₂ + 1) ≤ B * (S₁ + S₂ + 2) := Nat.mul_le_mul_left B (by omega)
    have hcs := composeWPHPStep_size_le hs₁ hs₂ u j
    dsimp only [Q, M]
    omega
  have htotQ_s : totQ.size ≤ (C + 1) * M := by
    dsimp only [totQ, AC02Formula.size]
    have hsum := ac0SumSize_le_of ((List.finRange C).map (Q u)) M fun f hf => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf; exact hQ_s j
    rw [List.length_map, List.length_finRange] at hsum
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hR1_d : ∀ v, (R₁ u v).depth ≤ d := fun v => Nat.le_trans (hd₁ u v) (by omega)
  have hR2_d : ∀ v j, (R₂ v j).depth ≤ d := fun v j => Nat.le_trans (hd₂ v j) (by omega)
  have hR1_s : ∀ v, (R₁ u v).size ≤ M := fun v =>
    Nat.le_trans (hs₁ u v) (by dsimp only [M]; omega)
  have hR2_s : ∀ v j, (R₂ v j).size ≤ M := fun v j =>
    Nat.le_trans (hs₂ v j) (by dsimp only [M]; omega)
  have htot1_sz : ((.orList ((List.finRange B).map (R₁ u)) : AC02Formula N)).size ≤ (B + 1) * M := by
    dsimp only [AC02Formula.size]
    have hsum := ac0SumSize_le_of ((List.finRange B).map (R₁ u)) M fun f hf => by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf; exact hR1_s v
    rw [List.length_map, List.length_finRange] at hsum
    rw [Nat.add_mul, Nat.one_mul]; omega
  have htot2_sz : ∀ v, ((.orList ((List.finRange C).map (R₂ v)) : AC02Formula N)).size ≤ (C + 1) * M := by
    intro v
    dsimp only [AC02Formula.size]
    have hsum := ac0SumSize_le_of ((List.finRange C).map (R₂ v)) M fun f hf => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf; exact hR2_s v j
    rw [List.length_map, List.length_finRange] at hsum
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hsz_and_pair : ∀ v j, (AC02Formula.andList [R₁ u v, R₂ v j]).size ≤ 2 * M + 1 := fun v j => by
    dsimp only [AC02Formula.size, AC02Formula.size.sumSize]
    have h1 := hR1_s v; have h2 := hR2_s v j
    omega
  have hC4_add : (C + 1) * M + 3 * M = (C + 4) * M := by
    calc (C + 1) * M + 3 * M = (C + 1 + 3) * M := (Nat.add_mul (C + 1) 3 M).symm
      _ = (C + 4) * M := by congr 1
  have h2C3 : (C + 1) * M + M + (C + 1) * M + 1 ≤ (2 * C + 4) * M := by
    have hc1 : (C + 1) * M + M = (C + 2) * M := by
      calc (C + 1) * M + M = (C + 1) * M + 1 * M := by rw [Nat.one_mul]
        _ = (C + 1 + 1) * M := (Nat.add_mul (C + 1) 1 M).symm
        _ = (C + 2) * M := by congr 1
    have hc2 : (C + 2) * M + (C + 1) * M = (2 * C + 3) * M := by
      have ha : (C + 2) * M + (C + 1) * M = (C + 2 + (C + 1)) * M :=
        (Nat.add_mul (C + 2) (C + 1) M).symm
      have heq : C + 2 + (C + 1) = 2 * C + 3 := by omega
      rw [heq] at ha; exact ha
    have hc3 : (2 * C + 3) * M + M = (2 * C + 4) * M := by
      calc (2 * C + 3) * M + M = (2 * C + 3) * M + 1 * M := by rw [Nat.one_mul]
        _ = (2 * C + 3 + 1) * M := (Nat.add_mul (2 * C + 3) 1 M).symm
        _ = (2 * C + 4) * M := by congr 1
    omega
  have hbr : ∀ v : Fin B,
      AC0Derives cnf d avail w ⟨[R₁ u v], [totQ]⟩ (9 * C + 6) := by
    intro v
    have hpair : ∀ j : Fin C,
        AC0Derives cnf d avail w ⟨[R₂ v j, R₁ u v], [totQ]⟩ 8 := by
      intro j
      have hax1 : AC0Derives cnf d avail w ⟨[R₁ u v], [R₁ u v]⟩ 1 :=
        AC0Derives.ax (R₁ u v) (hnx₁ u v)
          (by rw [ac0Seq_depth_le_iff]; refine ⟨fun _ h => by obtain rfl := List.mem_singleton.mp h; exact hR1_d v,
              fun _ h => by obtain rfl := List.mem_singleton.mp h; exact hR1_d v⟩)
          (by refine Nat.le_trans (ac0Seq_size_le_of (L := 2) (M := M) (by simp) ?_ ?_) (by omega)
              · intro _ h; obtain rfl := List.mem_singleton.mp h; exact hR1_s v
              · intro _ h; obtain rfl := List.mem_singleton.mp h; exact hR1_s v)
      have hax2 : AC0Derives cnf d avail w ⟨[R₂ v j], [R₂ v j]⟩ 1 :=
        AC0Derives.ax (R₂ v j) (hnx₂ v j)
          (by rw [ac0Seq_depth_le_iff]; refine ⟨fun _ h => by obtain rfl := List.mem_singleton.mp h; exact hR2_d v j,
              fun _ h => by obtain rfl := List.mem_singleton.mp h; exact hR2_d v j⟩)
          (by refine Nat.le_trans (ac0Seq_size_le_of (L := 2) (M := M) (by simp) ?_ ?_) (by omega)
              · intro _ h; obtain rfl := List.mem_singleton.mp h; exact hR2_s v j
              · intro _ h; obtain rfl := List.mem_singleton.mp h; exact hR2_s v j)
      have hw12 := AC0DerivesL.append hax1 hax2
      have hw_pair : AC0DerivesL cnf d
          ([⟨[R₁ u v], [R₁ u v]⟩, ⟨[R₂ v j], [R₂ v j]⟩] ++ avail) w
          [⟨[R₂ v j, R₁ u v], [R₁ u v]⟩, ⟨[R₂ v j, R₁ u v], [R₂ v j]⟩] 2 :=
        AC0DerivesL.append
          (AC0Derives.struct_of_avail ⟨[R₁ u v], [R₁ u v]⟩ List.mem_cons_self
            [R₂ v j, R₁ u v] [R₁ u v]
            (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact List.mem_cons_of_mem _ List.mem_cons_self)
            (fun _ hx => hx)
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | h
              · exact hnx₂ v j
              · obtain rfl := List.mem_singleton.mp h; exact hnx₁ u v)
            (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact hnx₁ u v)
            (by rw [ac0Seq_depth_le_iff]; refine ⟨fun x hx => ?_, fun x hx => ?_⟩
                · rcases List.mem_cons.mp hx with rfl | h
                  · exact hR2_d v j
                  · obtain rfl := List.mem_singleton.mp h; exact hR1_d v
                · obtain rfl := List.mem_singleton.mp hx; exact hR1_d v)
            (Nat.le_trans (ac0Seq_size_le_of (L := 3) (M := M) (by simp)
              (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | h <;>
                  first | exact hR2_s v j | cases List.mem_singleton.mp h; exact hR1_s v)
              (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact hR1_s v)) (by omega)))
          (AC0Derives.struct_of_avail ⟨[R₂ v j], [R₂ v j]⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
            [R₂ v j, R₁ u v] [R₂ v j]
            (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact List.mem_cons_self)
            (fun _ hx => hx)
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | h
              · exact hnx₂ v j
              · obtain rfl := List.mem_singleton.mp h; exact hnx₁ u v)
            (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact hnx₂ v j)
            (by rw [ac0Seq_depth_le_iff]; refine ⟨fun x hx => ?_, fun x hx => ?_⟩
                · rcases List.mem_cons.mp hx with rfl | h
                  · exact hR2_d v j
                  · obtain rfl := List.mem_singleton.mp h; exact hR1_d v
                · obtain rfl := List.mem_singleton.mp hx; exact hR2_d v j)
            (Nat.le_trans (ac0Seq_size_le_of (L := 3) (M := M) (by simp)
              (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | h <;>
                  first | exact hR2_s v j | cases List.mem_singleton.mp h; exact hR1_s v)
              (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact hR2_s v j)) (by omega)))
      have hc1 := AC0DerivesL.chain hw12 hw_pair
      let andF := AC02Formula.andList [R₁ u v, R₂ v j]
      have handF_d : andF.depth ≤ d - 1 := by
        dsimp only [andF, AC02Formula.depth, AC02Formula.depth.maxDepth]
        have := hd₁ u v; have := hd₂ v j; omega
      have handR : AC0Derives cnf d
          ([⟨[R₂ v j, R₁ u v], [R₁ u v]⟩, ⟨[R₂ v j, R₁ u v], [R₂ v j]⟩] ++ avail) w
          ⟨[R₂ v j, R₁ u v], [andF]⟩ 1 :=
        AC0Derives.andR_of_avail [R₁ u v, R₂ v j] [R₂ v j, R₁ u v] []
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | h <;>
              first | exact hnx₂ v j | cases List.mem_singleton.mp h; exact hnx₁ u v)
          (fun _ h => by cases h)
          (fun f hf => by
            rcases List.mem_cons.mp hf with rfl | h
            · exact List.mem_cons_self
            · obtain rfl := List.mem_singleton.mp h
              exact List.mem_cons_of_mem _ List.mem_cons_self)
          (by rw [ac0Seq_depth_le_iff]; refine ⟨fun x hx => ?_, fun x hx => ?_⟩
              · rcases List.mem_cons.mp hx with rfl | h
                · exact hR2_d v j
                · obtain rfl := List.mem_singleton.mp h; exact hR1_d v
              · obtain rfl := List.mem_singleton.mp hx; exact Nat.le_trans handF_d (by omega))
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
              have h5M : 5 * M ≤ w := hW_coef 5 (by have := v.isLt; have := j.isLt; omega)
              have h1 := hR1_s v; have h2 := hR2_s v j
              have h3 : (AC02Formula.andList [R₁ u v, R₂ v j]).size ≤ 2 * M + 1 := hsz_and_pair v j
              omega)
      have hc2 := AC0DerivesL.chain hc1 handR
      have hfs_B : ((List.finRange B).map fun x => AC02Formula.andList [R₁ u x, R₂ x j]).getD
          v.val (.const false) = andF := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem
            (by rw [List.length_finRange]; exact v.isLt)]
        simp [andF]
      have horQ : AC0Derives cnf d (⟨[R₂ v j, R₁ u v], [andF]⟩ :: avail) w
          ⟨[R₂ v j, R₁ u v], [Q u j]⟩ 1 :=
        AC0Derives.orR_of_avail v.val
          ((List.finRange B).map fun x => AC02Formula.andList [R₁ u x, R₂ x j])
          [R₂ v j, R₁ u v] []
          (by rw [List.length_map, List.length_finRange]; exact v.isLt)
          (fun f hf => by
            obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf
            dsimp only [AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor]
            rw [hnx₁ u x, hnx₂ x j]; rfl)
          (by rw [hfs_B]; exact List.mem_cons_self)
          (by rw [ac0Seq_depth_le_iff]; refine ⟨fun x hx => ?_, fun x hx => ?_⟩
              · rcases List.mem_cons.mp hx with rfl | h
                · exact hR2_d v j
                · obtain rfl := List.mem_singleton.mp h; exact hR1_d v
              · obtain rfl := List.mem_singleton.mp hx; exact Nat.le_trans (hQ_d j) (by omega))
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
              have h1 := hR1_s v; have h2 := hR2_s v j
              have h3 : (AC02Formula.orList ((List.finRange B).map fun x =>
                  AC02Formula.andList [R₁ u x, R₂ x j])).size ≤ M := hQ_s j
              omega)
      have hc3 := AC0DerivesL.chain hc2 horQ
      have hfs_C : ((List.finRange C).map (Q u)).getD j.val (.const false) = Q u j := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem
            (by rw [List.length_finRange]; exact j.isLt)]
        simp
      have horTot : AC0Derives cnf d (⟨[R₂ v j, R₁ u v], [Q u j]⟩ :: avail) w
          ⟨[R₂ v j, R₁ u v], [totQ]⟩ 1 :=
        AC0Derives.orR_of_avail j.val ((List.finRange C).map (Q u)) [R₂ v j, R₁ u v] []
          (by rw [List.length_map, List.length_finRange]; exact j.isLt)
          (fun f hf => by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hf; exact hQ_nx x)
          (by rw [hfs_C]; exact List.mem_cons_self)
          (by rw [ac0Seq_depth_le_iff]; refine ⟨fun x hx => ?_, fun x hx => ?_⟩
              · rcases List.mem_cons.mp hx with rfl | h
                · exact hR2_d v j
                · obtain rfl := List.mem_singleton.mp h; exact hR1_d v
              · obtain rfl := List.mem_singleton.mp hx; exact htotQ_d)
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
              have h1 := hR1_s v; have h2 := hR2_s v j
              have h3 : (AC02Formula.orList ((List.finRange C).map (Q u))).size ≤ (C + 1) * M :=
                htotQ_s
              have := hC4_add
              omega)
      exact (AC0DerivesL.chain hc3 horTot).steps_le (by omega)
    have hall_j : AC0DerivesL cnf d avail w
        ((List.finRange C).map fun j => ⟨[R₂ v j, R₁ u v], [totQ]⟩) (C * 8) :=
      AC0DerivesL.map (List.finRange C) (fun j => ⟨[R₂ v j, R₁ u v], [totQ]⟩) 8
        (fun j _ => hpair j) |>.steps_le (by rw [List.length_finRange])
    have horL2 : AC0Derives cnf d
        (((List.finRange C).map fun j => ⟨[R₂ v j, R₁ u v], [totQ]⟩) ++ avail) w
        ⟨[.orList ((List.finRange C).map (R₂ v)), R₁ u v], [totQ]⟩ 1 :=
      AC0Derives.orL_of_avail ((List.finRange C).map (R₂ v)) [R₁ u v] [totQ]
        (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact hnx₁ u v)
        (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact htotQ_nx)
        (fun f hf => by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hf
          exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange j)))
        (by rw [ac0Seq_depth_le_iff]; refine ⟨fun x hx => ?_, fun x hx => ?_⟩
            · rcases List.mem_cons.mp hx with rfl | h
              · dsimp only [AC02Formula.depth]
                suffices hm : AC02Formula.depth.maxDepth ((List.finRange C).map (R₂ v)) ≤ d - 1 by omega
                rw [ac0MaxDepth_le_iff]
                intro g hg; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
                exact Nat.le_trans (hd₂ v j) (by omega)
              · obtain rfl := List.mem_singleton.mp h; exact hR1_d v
            · obtain rfl := List.mem_singleton.mp hx; exact htotQ_d)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
            have h1 := hR1_s v; have h2 := htot2_sz v
            omega)
    have hweak2 : AC0Derives cnf d
        (((List.finRange C).map fun j => ⟨[R₂ v j, R₁ u v], [totQ]⟩) ++ avail) w
        ⟨[R₁ u v], [.orList ((List.finRange C).map (R₂ v)), totQ]⟩ 1 :=
      AC0Derives.struct_of_avail (ac0RelTotality R₂ v) (List.mem_append_right _ (htot₂ v))
        [R₁ u v] [.orList ((List.finRange C).map (R₂ v)), totQ]
        (fun _ h => by cases h)
        (fun _ hx => by obtain rfl := List.mem_singleton.mp hx; exact List.mem_cons_self)
        (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact hnx₁ u v)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h
          · dsimp only [AC02Formula.hasNoXor]
            have haux : ∀ xs : List (Fin C),
                AC02Formula.hasNoXor.allNoXor (xs.map (R₂ v)) = true := by
              intro xs; induction xs with
              | nil => rfl
              | cons j js ih =>
                  rw [List.map_cons]
                  dsimp only [AC02Formula.hasNoXor.allNoXor]
                  rw [hnx₂ v j, ih]; rfl
            exact haux (List.finRange C)
          · obtain rfl := List.mem_singleton.mp h; exact htotQ_nx)
        (by rw [ac0Seq_depth_le_iff]; refine ⟨(fun x hx => ?_), (fun x hx => ?_)⟩
            · obtain rfl := List.mem_singleton.mp hx; exact hR1_d v
            · rcases List.mem_cons.mp hx with rfl | h
              · have hm : AC02Formula.depth.maxDepth ((List.finRange C).map (R₂ v)) ≤ d - 1 := by
                  rw [ac0MaxDepth_le_iff]
                  intro g hg; obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
                  exact Nat.le_trans (hd₂ v j) (by omega)
                have hdep : (AC02Formula.orList ((List.finRange C).map (R₂ v))).depth =
                    1 + AC02Formula.depth.maxDepth ((List.finRange C).map (R₂ v)) := rfl
                omega
              · obtain rfl := List.mem_singleton.mp h; exact htotQ_d)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
            have h1 := hR1_s v; have h2 := htot2_sz v
            omega)
    have hboth := AC0DerivesL.chain hall_j (AC0DerivesL.append horL2 hweak2)
    have hcut2 : AC0Derives cnf d
        ([⟨[.orList ((List.finRange C).map (R₂ v)), R₁ u v], [totQ]⟩,
          ⟨[R₁ u v], [.orList ((List.finRange C).map (R₂ v)), totQ]⟩] ++ avail) w
        ⟨[R₁ u v], [totQ]⟩ 1 :=
      AC0Derives.cut_of_avail (.orList ((List.finRange C).map (R₂ v))) [R₁ u v] [totQ]
        (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
        (by rw [ac0Seq_depth_le_iff]; refine ⟨(fun x hx => ?_), (fun x hx => ?_)⟩
            · obtain rfl := List.mem_singleton.mp hx; exact hR1_d v
            · obtain rfl := List.mem_singleton.mp hx; exact htotQ_d)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
            have h1 := hR1_s v
            have hC3M : (C + 3) * M ≤ w := hW_coef (C + 3) (by omega)
            have hC2 : M + (C + 1) * M + 1 ≤ (C + 3) * M := by
              have hc : M + (C + 1) * M = (C + 2) * M := by
                calc M + (C + 1) * M = 1 * M + (C + 1) * M := by rw [Nat.one_mul]
                  _ = (1 + (C + 1)) * M := (Nat.add_mul 1 (C + 1) M).symm
                  _ = (C + 2) * M := by congr 1; omega
              have hstep : (C + 2) * M + M = (C + 3) * M := by
                have h1m : 1 * M = M := Nat.one_mul M
                calc (C + 2) * M + M = (C + 2) * M + 1 * M := by rw [h1m]
                  _ = (C + 2 + 1) * M := (Nat.add_mul (C + 2) 1 M).symm
                  _ = (C + 3) * M := by congr 1
              omega
            omega)
    exact (AC0DerivesL.chain hboth hcut2).steps_le (by omega)
  have hall_v : AC0DerivesL cnf d avail w
      ((List.finRange B).map fun v => ⟨[R₁ u v], [totQ]⟩) (B * (9 * C + 6)) :=
    AC0DerivesL.map (List.finRange B) (fun v => ⟨[R₁ u v], [totQ]⟩) (9 * C + 6)
      (fun v _ => hbr v) |>.steps_le (by rw [List.length_finRange])
  have hBC2_le : (B + 1) * M + (C + 1) * M + 1 ≤ (B + C + 3) * M := by
    have h1 : (B + 1) * M + (C + 1) * M = (B + C + 2) * M := by
      have ha : (B + 1) * M + (C + 1) * M = (B + 1 + (C + 1)) * M :=
        (Nat.add_mul (B + 1) (C + 1) M).symm
      have heq : B + 1 + (C + 1) = B + C + 2 := by omega
      rw [heq] at ha; exact ha
    have h2 : (B + C + 2) * M + M = (B + C + 3) * M := by
      calc (B + C + 2) * M + M = (B + C + 2) * M + 1 * M := by rw [Nat.one_mul]
        _ = (B + C + 2 + 1) * M := (Nat.add_mul (B + C + 2) 1 M).symm
        _ = (B + C + 3) * M := by congr 1
    omega
  have horL1 : AC0Derives cnf d
      (((List.finRange B).map fun v => ⟨[R₁ u v], [totQ]⟩) ++ avail) w
      ⟨[.orList ((List.finRange B).map (R₁ u))], [totQ]⟩ 1 :=
    AC0Derives.orL_of_avail ((List.finRange B).map (R₁ u)) [] [totQ]
      (fun _ h => by cases h)
      (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact htotQ_nx)
      (fun f hf => by
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
        exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange v)))
      (by rw [ac0Seq_depth_le_iff]; refine ⟨(fun x hx => ?_), (fun x hx => ?_)⟩
          · obtain rfl := List.mem_singleton.mp hx
            have hm : AC02Formula.depth.maxDepth ((List.finRange B).map (R₁ u)) ≤ d - 1 := by
              rw [ac0MaxDepth_le_iff]
              intro g hg; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hg
              exact Nat.le_trans (hd₁ u v) (by omega)
            have hdep : (AC02Formula.orList ((List.finRange B).map (R₁ u))).depth =
                1 + AC02Formula.depth.maxDepth ((List.finRange B).map (R₁ u)) := rfl
            omega
          · obtain rfl := List.mem_singleton.mp hx; exact htotQ_d)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          have := htot1_sz; have := htotQ_s
          omega)
  have hweak1 : AC0Derives cnf d
      (((List.finRange B).map fun v => ⟨[R₁ u v], [totQ]⟩) ++ avail) w
      ⟨[], [.orList ((List.finRange B).map (R₁ u)), totQ]⟩ 1 :=
    AC0Derives.struct_of_avail (ac0RelTotality R₁ u) (List.mem_append_right _ htot₁)
      [] [.orList ((List.finRange B).map (R₁ u)), totQ]
      (fun _ h => by cases h)
      (fun _ hx => by obtain rfl := List.mem_singleton.mp hx; exact List.mem_cons_self)
      (fun _ h => by cases h)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | h
        · dsimp only [AC02Formula.hasNoXor]
          have haux : ∀ xs : List (Fin B),
              AC02Formula.hasNoXor.allNoXor (xs.map (R₁ u)) = true := by
            intro xs; induction xs with
            | nil => rfl
            | cons v vs ih =>
                rw [List.map_cons]
                dsimp only [AC02Formula.hasNoXor.allNoXor]
                rw [hnx₁ u v, ih]; rfl
          exact haux (List.finRange B)
        · obtain rfl := List.mem_singleton.mp h; exact htotQ_nx)
      (by rw [ac0Seq_depth_le_iff]; refine ⟨(fun _ h => by cases h), (fun x hx => ?_)⟩
          rcases List.mem_cons.mp hx with rfl | h
          · have hm : AC02Formula.depth.maxDepth ((List.finRange B).map (R₁ u)) ≤ d - 1 := by
              rw [ac0MaxDepth_le_iff]
              intro g hg; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hg
              exact Nat.le_trans (hd₁ u v) (by omega)
            have hdep : (AC02Formula.orList ((List.finRange B).map (R₁ u))).depth =
                1 + AC02Formula.depth.maxDepth ((List.finRange B).map (R₁ u)) := rfl
            omega
          · obtain rfl := List.mem_singleton.mp h; exact htotQ_d)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          have := htot1_sz; have := htotQ_s
          omega)
  have htop := AC0DerivesL.chain hall_v (AC0DerivesL.append horL1 hweak1)
  have hcut1 : AC0Derives cnf d
      ([⟨[.orList ((List.finRange B).map (R₁ u))], [totQ]⟩,
        ⟨[], [.orList ((List.finRange B).map (R₁ u)), totQ]⟩] ++ avail) w
      (ac0RelTotality Q u) 1 :=
    AC0Derives.cut_of_avail (.orList ((List.finRange B).map (R₁ u))) [] [totQ]
      (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      (by
        rw [ac0Seq_depth_le_iff]
        refine ⟨(fun _ h => by cases h), (fun x hx => ?_)⟩
        obtain rfl := List.mem_singleton.mp hx
        exact htotQ_d)
      (by
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
        have := htotQ_s; have := hC4_add
        have hC2 : (C + 1) * M + 1 ≤ (C + 4) * M := by omega
        omega)
  refine (AC0DerivesL.chain htop hcut1).steps_le ?_
  have hmul : B * (9 * C + 6) = 9 * B * C + 6 * B := by
    rw [Nat.mul_add, Nat.mul_left_comm B 9 C, Nat.mul_comm B 6, Nat.mul_assoc]
  omega

/-- Depth-preserving `AC0Derives` injectivity preservation for `composeWPHPStep R₁ R₂`:
if `avail` contains `ac0RelInjectivity R₁ u₁ u₂ v` for all `v : Fin B` and
`ac0RelInjectivity R₂ v₁ v₂ j` for all `v₁ ≠ v₂`, then `ac0RelInjectivity (composeWPHPStep R₁ R₂) u₁ u₂ j`
is derivable at depth `≤ d` (when `max d₁ d₂ + 2 ≤ d`) in `≤ 3 * B * B + 2 * B + 1` steps. -/
theorem composeWPHPStep_injectivity {N A B C d₁ d₂ d w : Nat} {cnf : CNF N}
    {avail : List (AC0Sequent N)}
    (R₁ : AC0Rel N A B) (R₂ : AC0Rel N B C)
    (u₁ u₂ : Fin A) (j : Fin C) (S₁ S₂ : Nat)
    (hd₁ : ∀ x v, (R₁ x v).depth ≤ d₁) (hd₂ : ∀ v y, (R₂ v y).depth ≤ d₂)
    (hdp : max d₁ d₂ + 2 ≤ d)
    (hnx₁ : ∀ x v, (R₁ x v).hasNoXor = true) (hnx₂ : ∀ v y, (R₂ v y).hasNoXor = true)
    (hs₁ : ∀ x v, (R₁ x v).size ≤ S₁) (hs₂ : ∀ v y, (R₂ v y).size ≤ S₂)
    (hw : 6 * (B * (S₁ + S₂ + 2) + S₁ + S₂ + 4) ≤ w)
    (hinj₁ : ∀ v : Fin B, ac0RelInjectivity R₁ u₁ u₂ v ∈ avail)
    (hinj₂ : ∀ v₁ v₂ : Fin B, v₁ ≠ v₂ → ac0RelInjectivity R₂ v₁ v₂ j ∈ avail) :
    AC0Derives cnf d avail w (ac0RelInjectivity (composeWPHPStep R₁ R₂) u₁ u₂ j)
      (3 * B * B + 2 * B + 1) := by
  let Q := composeWPHPStep R₁ R₂
  let andF : Fin A → Fin B → AC02Formula N := fun u v => .andList [R₁ u v, R₂ v j]
  let M : Nat := B * (S₁ + S₂ + 2) + S₁ + S₂ + 4
  have hM4 : 4 ≤ M := by dsimp only [M]; omega
  have h6M : 6 * M ≤ w := hw
  have h5M : 5 * M ≤ w := Nat.le_trans (Nat.mul_le_mul_right M (by omega)) h6M
  have h4M : 4 * M ≤ w := Nat.le_trans (Nat.mul_le_mul_right M (by omega)) h6M
  have h3M : 3 * M ≤ w := Nat.le_trans (Nat.mul_le_mul_right M (by omega)) h6M
  have hQ_d : ∀ u, (Q u j).depth ≤ d := fun u =>
    Nat.le_trans (composeWPHPStep_depth hd₁ hd₂ u j) hdp
  have hQ_nx : ∀ u, (Q u j).hasNoXor = true := fun u =>
    composeWPHPStep_hasNoXor hnx₁ hnx₂ u j
  have hQ_s : ∀ u, (Q u j).size ≤ M := fun u => by
    have hB_le : B * (S₁ + S₂ + 1) ≤ B * (S₁ + S₂ + 2) := Nat.mul_le_mul_left B (by omega)
    have hcs := composeWPHPStep_size_le hs₁ hs₂ u j
    dsimp only [Q, M]
    omega
  have hR1_d : ∀ u v, (R₁ u v).depth ≤ d := fun u v => Nat.le_trans (hd₁ u v) (by omega)
  have hR2_d : ∀ v, (R₂ v j).depth ≤ d := fun v => Nat.le_trans (hd₂ v j) (by omega)
  have hR1_s : ∀ u v, (R₁ u v).size ≤ M := fun u v =>
    Nat.le_trans (hs₁ u v) (by dsimp only [M]; omega)
  have hR2_s : ∀ v, (R₂ v j).size ≤ M := fun v =>
    Nat.le_trans (hs₂ v j) (by dsimp only [M]; omega)
  have hand_d : ∀ u v, (andF u v).depth ≤ d := fun u v => by
    dsimp only [andF, AC02Formula.depth, AC02Formula.depth.maxDepth]
    have h1 := hd₁ u v; have h2 := hd₂ v j
    omega
  have hand_nx : ∀ u v, (andF u v).hasNoXor = true := fun u v => by
    dsimp only [andF, AC02Formula.hasNoXor, AC02Formula.hasNoXor.allNoXor]
    rw [hnx₁ u v, hnx₂ v j]; rfl
  have hand_s : ∀ u v, (andF u v).size ≤ 2 * M + 1 := fun u v => by
    dsimp only [andF, AC02Formula.size, AC02Formula.size.sumSize]
    have h1 := hR1_s u v; have h2 := hR2_s v
    omega
  have hpair_vv : ∀ v₁ v₂ : Fin B,
      AC0Derives cnf d avail w ⟨[andF u₂ v₂, andF u₁ v₁], []⟩ 3 := by
    intro v₁ v₂
    by_cases hveq : v₁ = v₂
    · subst hveq
      have hs1 : AC0Derives cnf d avail w ⟨[andF u₁ v₁, R₁ u₂ v₁], []⟩ 1 :=
        AC0Derives.andL_of_avail 0 [R₁ u₁ v₁, R₂ v₁ j] [R₁ u₂ v₁] []
          (by simp)
          (fun f hf => by
            rcases List.mem_cons.mp hf with rfl | hf'
            · exact hnx₁ u₁ v₁
            · obtain rfl := List.mem_singleton.mp hf'; exact hnx₂ v₁ j)
          (by simpa [List.getD, ac0RelInjectivity] using hinj₁ v₁)
          (by rw [ac0Seq_depth_le_iff]; refine ⟨fun x hx => ?_, fun _ h => by cases h⟩
              rcases List.mem_cons.mp hx with rfl | h
              · exact hand_d u₁ v₁
              · obtain rfl := List.mem_singleton.mp h; exact hR1_d u₂ v₁)
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
              have h1 : (AC02Formula.andList [R₁ u₁ v₁, R₂ v₁ j]).size ≤ 2 * M + 1 := hand_s u₁ v₁
              have h2 := hR1_s u₂ v₁
              omega)
      have hs2 : AC0Derives cnf d (⟨[andF u₁ v₁, R₁ u₂ v₁], []⟩ :: avail) w
          ⟨[R₁ u₂ v₁, andF u₁ v₁], []⟩ 1 :=
        AC0Derives.struct_of_avail ⟨[andF u₁ v₁, R₁ u₂ v₁], []⟩ List.mem_cons_self
          [R₁ u₂ v₁, andF u₁ v₁] []
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | h
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · obtain rfl := List.mem_singleton.mp h; exact List.mem_cons_self)
          (fun _ h => by cases h)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | h
            · exact hnx₁ u₂ v₁
            · obtain rfl := List.mem_singleton.mp h; exact hand_nx u₁ v₁)
          (fun _ h => by cases h)
          (by rw [ac0Seq_depth_le_iff]; refine ⟨fun x hx => ?_, fun _ h => by cases h⟩
              rcases List.mem_cons.mp hx with rfl | h
              · exact hR1_d u₂ v₁
              · obtain rfl := List.mem_singleton.mp h; exact hand_d u₁ v₁)
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
              have h1 := hand_s u₁ v₁; have h2 := hR1_s u₂ v₁
              omega)
      have hs3 : AC0Derives cnf d
          (⟨[R₁ u₂ v₁, andF u₁ v₁], []⟩ :: avail) w
          ⟨[andF u₂ v₁, andF u₁ v₁], []⟩ 1 :=
        AC0Derives.andL_of_avail 0 [R₁ u₂ v₁, R₂ v₁ j] [andF u₁ v₁] []
          (by simp)
          (fun f hf => by
            rcases List.mem_cons.mp hf with rfl | hf'
            · exact hnx₁ u₂ v₁
            · obtain rfl := List.mem_singleton.mp hf'; exact hnx₂ v₁ j)
          (by simp [List.getD])
          (by rw [ac0Seq_depth_le_iff]; refine ⟨fun x hx => ?_, fun _ h => by cases h⟩
              rcases List.mem_cons.mp hx with rfl | h
              · exact hand_d u₂ v₁
              · obtain rfl := List.mem_singleton.mp h; exact hand_d u₁ v₁)
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
              have h1 := hand_s u₁ v₁
              have h2 : (AC02Formula.andList [R₁ u₂ v₁, R₂ v₁ j]).size ≤ 2 * M + 1 := hand_s u₂ v₁
              omega)
      exact (AC0DerivesL.chain (AC0DerivesL.chain hs1 hs2) hs3).steps_le (by omega)
    · have hs1 : AC0Derives cnf d avail w ⟨[andF u₁ v₁, R₂ v₂ j], []⟩ 1 :=
        AC0Derives.andL_of_avail 1 [R₁ u₁ v₁, R₂ v₁ j] [R₂ v₂ j] []
          (by simp)
          (fun f hf => by
            rcases List.mem_cons.mp hf with rfl | hf'
            · exact hnx₁ u₁ v₁
            · obtain rfl := List.mem_singleton.mp hf'; exact hnx₂ v₁ j)
          (by simpa [List.getD, ac0RelInjectivity] using hinj₂ v₁ v₂ hveq)
          (by rw [ac0Seq_depth_le_iff]; refine ⟨fun x hx => ?_, fun _ h => by cases h⟩
              rcases List.mem_cons.mp hx with rfl | h
              · exact hand_d u₁ v₁
              · obtain rfl := List.mem_singleton.mp h; exact hR2_d v₂)
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
              have h1 : (AC02Formula.andList [R₁ u₁ v₁, R₂ v₁ j]).size ≤ 2 * M + 1 := hand_s u₁ v₁
              have h2 := hR2_s v₂
              omega)
      have hs2 : AC0Derives cnf d (⟨[andF u₁ v₁, R₂ v₂ j], []⟩ :: avail) w
          ⟨[R₂ v₂ j, andF u₁ v₁], []⟩ 1 :=
        AC0Derives.struct_of_avail ⟨[andF u₁ v₁, R₂ v₂ j], []⟩ List.mem_cons_self
          [R₂ v₂ j, andF u₁ v₁] []
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | h
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · obtain rfl := List.mem_singleton.mp h; exact List.mem_cons_self)
          (fun _ h => by cases h)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | h
            · exact hnx₂ v₂ j
            · obtain rfl := List.mem_singleton.mp h; exact hand_nx u₁ v₁)
          (fun _ h => by cases h)
          (by rw [ac0Seq_depth_le_iff]; refine ⟨fun x hx => ?_, fun _ h => by cases h⟩
              rcases List.mem_cons.mp hx with rfl | h
              · exact hR2_d v₂
              · obtain rfl := List.mem_singleton.mp h; exact hand_d u₁ v₁)
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
              have h1 := hand_s u₁ v₁; have h2 := hR2_s v₂
              omega)
      have hs3 : AC0Derives cnf d
          (⟨[R₂ v₂ j, andF u₁ v₁], []⟩ :: avail) w
          ⟨[andF u₂ v₂, andF u₁ v₁], []⟩ 1 :=
        AC0Derives.andL_of_avail 1 [R₁ u₂ v₂, R₂ v₂ j] [andF u₁ v₁] []
          (by simp)
          (fun f hf => by
            rcases List.mem_cons.mp hf with rfl | hf'
            · exact hnx₁ u₂ v₂
            · obtain rfl := List.mem_singleton.mp hf'; exact hnx₂ v₂ j)
          (by simp [List.getD])
          (by rw [ac0Seq_depth_le_iff]; refine ⟨fun x hx => ?_, fun _ h => by cases h⟩
              rcases List.mem_cons.mp hx with rfl | h
              · exact hand_d u₂ v₂
              · obtain rfl := List.mem_singleton.mp h; exact hand_d u₁ v₁)
          (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
              have h1 := hand_s u₁ v₁
              have h2 : (AC02Formula.andList [R₁ u₂ v₂, R₂ v₂ j]).size ≤ 2 * M + 1 := hand_s u₂ v₂
              omega)
      exact (AC0DerivesL.chain (AC0DerivesL.chain hs1 hs2) hs3).steps_le (by omega)
  have houter : ∀ v₁ : Fin B,
      AC0Derives cnf d avail w ⟨[andF u₁ v₁, Q u₂ j], []⟩ (3 * B + 2) := by
    intro v₁
    have hall2 : AC0DerivesL cnf d avail w
        ((List.finRange B).map fun v₂ => ⟨[andF u₂ v₂, andF u₁ v₁], []⟩) (B * 3) :=
      AC0DerivesL.map (List.finRange B) (fun v₂ => ⟨[andF u₂ v₂, andF u₁ v₁], []⟩) 3
        (fun v₂ _ => hpair_vv v₁ v₂) |>.steps_le (by rw [List.length_finRange])
    have hor2 : AC0Derives cnf d
        (((List.finRange B).map fun v₂ => ⟨[andF u₂ v₂, andF u₁ v₁], []⟩) ++ avail) w
        ⟨[Q u₂ j, andF u₁ v₁], []⟩ 1 :=
      AC0Derives.orL_of_avail ((List.finRange B).map (andF u₂)) [andF u₁ v₁] []
        (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact hand_nx u₁ v₁)
        (fun _ h => by cases h)
        (fun f hf => by
          obtain ⟨v₂, _, rfl⟩ := List.mem_map.mp hf
          exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange v₂)))
        (by rw [ac0Seq_depth_le_iff]; refine ⟨fun x hx => ?_, fun _ h => by cases h⟩
            rcases List.mem_cons.mp hx with rfl | h
            · have hm : AC02Formula.depth.maxDepth ((List.finRange B).map (andF u₂)) ≤ d - 1 := by
                rw [ac0MaxDepth_le_iff]
                intro g hg; obtain ⟨v₂, _, rfl⟩ := List.mem_map.mp hg
                dsimp only [andF, AC02Formula.depth, AC02Formula.depth.maxDepth]
                have := hd₁ u₂ v₂; have := hd₂ v₂ j; omega
              have hdep : (AC02Formula.orList ((List.finRange B).map (andF u₂))).depth =
                  1 + AC02Formula.depth.maxDepth ((List.finRange B).map (andF u₂)) := rfl
              omega
            · obtain rfl := List.mem_singleton.mp h; exact hand_d u₁ v₁)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
            have h1 : (AC02Formula.orList ((List.finRange B).map (andF u₂))).size ≤ M := by
              have h := hQ_s u₂
              dsimp only [Q, composeWPHPStep, andF] at h
              exact h
            have h2 := hand_s u₁ v₁
            omega)
    have hsw : AC0Derives cnf d (⟨[Q u₂ j, andF u₁ v₁], []⟩ :: avail) w
        ⟨[andF u₁ v₁, Q u₂ j], []⟩ 1 :=
      AC0Derives.struct_of_avail ⟨[Q u₂ j, andF u₁ v₁], []⟩ List.mem_cons_self
        [andF u₁ v₁, Q u₂ j] []
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · obtain rfl := List.mem_singleton.mp h; exact List.mem_cons_self)
        (fun _ h => by cases h)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | h
          · exact hand_nx u₁ v₁
          · obtain rfl := List.mem_singleton.mp h; exact hQ_nx u₂)
        (fun _ h => by cases h)
        (by rw [ac0Seq_depth_le_iff]; refine ⟨fun x hx => ?_, fun _ h => by cases h⟩
            rcases List.mem_cons.mp hx with rfl | h
            · exact hand_d u₁ v₁
            · obtain rfl := List.mem_singleton.mp h; exact hQ_d u₂)
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
            have h1 := hand_s u₁ v₁; have h2 := hQ_s u₂
            omega)
    exact (AC0DerivesL.chain (AC0DerivesL.chain hall2 hor2) hsw).steps_le (by omega)
  have hall1 : AC0DerivesL cnf d avail w
      ((List.finRange B).map fun v₁ => ⟨[andF u₁ v₁, Q u₂ j], []⟩) (B * (3 * B + 2)) :=
    AC0DerivesL.map (List.finRange B) (fun v₁ => ⟨[andF u₁ v₁, Q u₂ j], []⟩) (3 * B + 2)
      (fun v₁ _ => houter v₁) |>.steps_le (by rw [List.length_finRange])
  have hor1 : AC0Derives cnf d
      (((List.finRange B).map fun v₁ => ⟨[andF u₁ v₁, Q u₂ j], []⟩) ++ avail) w
      (ac0RelInjectivity Q u₁ u₂ j) 1 :=
    AC0Derives.orL_of_avail ((List.finRange B).map (andF u₁)) [Q u₂ j] []
      (fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact hQ_nx u₂)
      (fun _ h => by cases h)
      (fun f hf => by
        obtain ⟨v₁, _, rfl⟩ := List.mem_map.mp hf
        exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange v₁)))
      (by rw [ac0Seq_depth_le_iff]; refine ⟨fun x hx => ?_, fun _ h => by cases h⟩
          rcases List.mem_cons.mp hx with rfl | h
          · have hm : AC02Formula.depth.maxDepth ((List.finRange B).map (andF u₁)) ≤ d - 1 := by
              rw [ac0MaxDepth_le_iff]
              intro g hg; obtain ⟨v₁, _, rfl⟩ := List.mem_map.mp hg
              dsimp only [andF, AC02Formula.depth, AC02Formula.depth.maxDepth]
              have := hd₁ u₁ v₁; have := hd₂ v₁ j; omega
            have hdep : (AC02Formula.orList ((List.finRange B).map (andF u₁))).depth =
                1 + AC02Formula.depth.maxDepth ((List.finRange B).map (andF u₁)) := rfl
            omega
          · obtain rfl := List.mem_singleton.mp h; exact hQ_d u₂)
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]
          have h1 : (AC02Formula.orList ((List.finRange B).map (andF u₁))).size ≤ M := by
            have h := hQ_s u₁
            dsimp only [Q, composeWPHPStep, andF] at h
            exact h
          have h2 := hQ_s u₂
          omega)
  refine (AC0DerivesL.chain hall1 hor1).steps_le ?_
  have hmul : B * (3 * B + 2) = 3 * B * B + 2 * B := by
    calc B * (3 * B + 2) = B * (3 * B) + B * 2 := Nat.mul_add B (3 * B) 2
      _ = (B * 3) * B + 2 * B := by rw [Nat.mul_assoc, Nat.mul_comm B 2]
      _ = 3 * B * B + 2 * B := by rw [Nat.mul_comm B 3]
  omega

/-- Variable relabeling on `AC02Formula` induced by `f : Fin A → Fin B`. -/
def mapAC02Formula {A B : Nat} (f : Fin A → Fin B) (φ : AC02Formula A) : AC02Formula B :=
  substAC02Formula (fun v => .var (f v)) φ

/-- Variable relabeling on `AC0Sequent` induced by `f : Fin A → Fin B`. -/
def mapAC0Sequent {A B : Nat} (f : Fin A → Fin B) (S : AC0Sequent A) : AC0Sequent B :=
  ⟨S.lhs.map (mapAC02Formula f), S.rhs.map (mapAC02Formula f)⟩

/-- Variable relabeling on `AC0FregeStep` induced by `f : Fin A → Fin B`. -/
def mapAC0FregeStep {A B : Nat} (f : Fin A → Fin B) : AC0FregeStep A → AC0FregeStep B
  | .ax φ => .ax (mapAC02Formula f φ)
  | .hyp c => .hyp (mapClauseVar f c)
  | .constFalseL => .constFalseL
  | .constTrueR => .constTrueR
  | .struct i Γ' Δ' => .struct i (Γ'.map (mapAC02Formula f)) (Δ'.map (mapAC02Formula f))
  | .cut i j φ Γ Δ => .cut i j (mapAC02Formula f φ) (Γ.map (mapAC02Formula f)) (Δ.map (mapAC02Formula f))
  | .negL i φ Γ Δ => .negL i (mapAC02Formula f φ) (Γ.map (mapAC02Formula f)) (Δ.map (mapAC02Formula f))
  | .negR i φ Γ Δ => .negR i (mapAC02Formula f φ) (Γ.map (mapAC02Formula f)) (Δ.map (mapAC02Formula f))
  | .andL i k fs Γ Δ =>
      .andL i k (fs.map (mapAC02Formula f)) (Γ.map (mapAC02Formula f)) (Δ.map (mapAC02Formula f))
  | .andR idxs fs Γ Δ =>
      .andR idxs (fs.map (mapAC02Formula f)) (Γ.map (mapAC02Formula f)) (Δ.map (mapAC02Formula f))
  | .orL idxs fs Γ Δ =>
      .orL idxs (fs.map (mapAC02Formula f)) (Γ.map (mapAC02Formula f)) (Δ.map (mapAC02Formula f))
  | .orR i k fs Γ Δ =>
      .orR i k (fs.map (mapAC02Formula f)) (Γ.map (mapAC02Formula f)) (Δ.map (mapAC02Formula f))

private theorem mapAC02Formula_hasNoXor_eq {A B : Nat} (f : Fin A → Fin B)
    {φ : AC02Formula A} (h : φ.hasNoXor = true) :
    (mapAC02Formula f φ).hasNoXor = true :=
  substAC02Formula_hasNoXor (fun v => .var (f v)) (fun _ => rfl) φ h

private theorem mapAC02Formula_depth_le {A B : Nat} (f : Fin A → Fin B) (φ : AC02Formula A) :
    (mapAC02Formula f φ).depth ≤ φ.depth :=
  substAC02Formula_depth_le (fun v => .var (f v)) 0 (fun _ => Nat.le_refl 0) φ

private theorem mapAC02Formula_size_le {A B : Nat} (f : Fin A → Fin B) (φ : AC02Formula A) :
    (mapAC02Formula f φ).size ≤ φ.size := by
  have h := substAC02Formula_size_le (fun v => .var (f v)) 1 (Nat.le_refl 1) (fun _ => Nat.le_refl 1) φ
  rwa [Nat.mul_one] at h

private theorem mapAC02Formula_clauseToAC02 {A B : Nat} (f : Fin A → Fin B) (c : Clause A) :
    mapAC02Formula f (clauseToAC02 c) = clauseToAC02 (mapClauseVar f c) := by
  dsimp only [mapAC02Formula, substAC02Formula, clauseToAC02, mapClauseVar]
  rw [substAC02List_eq_map, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro l _
  cases l with
  | mk v s => cases s <;> rfl

private theorem mapAC0Sequent_depth_le {A B : Nat} (f : Fin A → Fin B) (S : AC0Sequent A) :
    (mapAC0Sequent f S).depth ≤ S.depth := by
  rw [ac0Seq_depth_le_iff]
  constructor
  · intro ψ hψ
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
    exact Nat.le_trans (mapAC02Formula_depth_le f φ)
      (((ac0Seq_depth_le_iff S S.depth).mp (Nat.le_refl S.depth)).1 φ hφ)
  · intro ψ hψ
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
    exact Nat.le_trans (mapAC02Formula_depth_le f φ)
      (((ac0Seq_depth_le_iff S S.depth).mp (Nat.le_refl S.depth)).2 φ hφ)

private theorem mapAC0SumSize_le {A B : Nat} (f : Fin A → Fin B) :
    ∀ xs : List (AC02Formula A),
      AC02Formula.size.sumSize (xs.map (mapAC02Formula f)) ≤ AC02Formula.size.sumSize xs
  | [] => Nat.le_refl 0
  | φ :: rest => by
      rw [List.map_cons]
      dsimp only [AC02Formula.size.sumSize]
      have h1 := mapAC02Formula_size_le f φ
      have h2 := mapAC0SumSize_le f rest
      omega

private theorem mapAC0Sequent_size_le {A B : Nat} (f : Fin A → Fin B) (S : AC0Sequent A) :
    (mapAC0Sequent f S).size ≤ S.size := by
  dsimp only [mapAC0Sequent, AC0Sequent.size]
  have h1 := mapAC0SumSize_le f S.lhs
  have h2 := mapAC0SumSize_le f S.rhs
  omega

private theorem mapAC0Sequent_hasNoXor {A B : Nat} (f : Fin A → Fin B)
    {S : AC0Sequent A} (h : S.hasNoXor = true) :
    (mapAC0Sequent f S).hasNoXor = true := by
  dsimp only [AC0Sequent.hasNoXor, mapAC0Sequent] at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  refine ⟨fun ψ hψ => ?_, fun ψ hψ => ?_⟩
  · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
    exact mapAC02Formula_hasNoXor_eq f (h.1 φ hφ)
  · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
    exact mapAC02Formula_hasNoXor_eq f (h.2 φ hφ)

private theorem mapAC0FregeStep_sequent {A B : Nat} (f : Fin A → Fin B) (s : AC0FregeStep A) :
    (mapAC0FregeStep f s).sequent = mapAC0Sequent f s.sequent := by
  cases s with
  | hyp c =>
      simp only [mapAC0FregeStep, AC0FregeStep.sequent, mapAC0Sequent, List.map_cons, List.map_nil]
      rw [mapAC02Formula_clauseToAC02]
  | _ =>
      simp only [mapAC0FregeStep, AC0FregeStep.sequent, mapAC0Sequent, List.map_cons, List.map_nil,
        mapAC02Formula, substAC02Formula, substAC02List_eq_map] <;> rfl

private theorem mapAC0FregeStep_zip_ok {A B : Nat} (f : Fin A → Fin B)
    (prev : List (AC0Sequent A)) (mk : AC02Formula A → AC0Sequent A)
    (mk' : AC02Formula B → AC0Sequent B)
    (hcomm : ∀ φ, mk' (mapAC02Formula f φ) = mapAC0Sequent f (mk φ)) :
    ∀ (idxs : List Nat) (fs : List (AC02Formula A)),
      ((idxs.zip fs).all fun p => decide (prev[p.1]? = some (mk p.2))) = true →
      ((idxs.zip (fs.map (mapAC02Formula f))).all fun p =>
        decide (GetElem?.getElem? (prev.map (mapAC0Sequent f)) p.1 = some (mk' p.2))) = true
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | idx :: idxs, φ :: fs, h => by
      simp only [List.map_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
        decide_eq_true_eq] at h ⊢
      refine ⟨?_, mapAC0FregeStep_zip_ok f prev mk mk' hcomm idxs fs h.2⟩
      rw [List.getElem?_map, h.1, Option.map_some, hcomm φ]

private theorem mapAC0FregeStep_valid {A B : Nat} {cnf₁ : CNF A} {cnf₂ : CNF B}
    (f : Fin A → Fin B) (hax : ∀ c ∈ cnf₁, mapClauseVar f c ∈ cnf₂)
    {prev : List (AC0Sequent A)} {s : AC0FregeStep A} (hv : s.isValid cnf₁ prev = true) :
    (mapAC0FregeStep f s).isValid cnf₂ (prev.map (mapAC0Sequent f)) = true := by
  cases s with
  | ax φ => exact mapAC02Formula_hasNoXor_eq f hv
  | hyp c =>
      dsimp only [AC0FregeStep.isValid, mapAC0FregeStep] at hv ⊢
      exact decide_eq_true (hax c (of_decide_eq_true hv))
  | constFalseL | constTrueR => rfl
  | struct i Γ' Δ' =>
      dsimp only [AC0FregeStep.isValid] at hv
      cases hget : prev[i]? with
      | none => rw [hget] at hv; cases hv
      | some S =>
          rw [hget] at hv
          simp only [Bool.and_eq_true] at hv
          dsimp only [mapAC0FregeStep, AC0FregeStep.isValid]
          rw [List.getElem?_map, hget]
          simp only [Option.map_some, Bool.and_eq_true, listSubsetBool_ac0_eq_true_iff, List.all_eq_true]
          refine ⟨⟨⟨fun ψ hψ => ?_, fun ψ hψ => ?_⟩, fun ψ hψ => ?_⟩, fun ψ hψ => ?_⟩
          · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
            exact List.mem_map_of_mem ((listSubsetBool_ac0_eq_true_iff S.lhs Γ').mp hv.1.1.1 φ hφ)
          · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
            exact List.mem_map_of_mem ((listSubsetBool_ac0_eq_true_iff S.rhs Δ').mp hv.1.1.2 φ hφ)
          · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
            exact mapAC02Formula_hasNoXor_eq f (List.all_eq_true.mp hv.1.2 φ hφ)
          · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
            exact mapAC02Formula_hasNoXor_eq f (List.all_eq_true.mp hv.2 φ hφ)
  | cut i j φ Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      dsimp only [mapAC0FregeStep, AC0FregeStep.isValid]
      rw [List.getElem?_map, hv.1, List.getElem?_map, hv.2]
      simp [mapAC0Sequent]
  | negL i φ Γ Δ | negR i φ Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      simp only [decide_eq_true_eq] at hv
      dsimp only [mapAC0FregeStep, AC0FregeStep.isValid]
      rw [List.getElem?_map, hv]
      simp [mapAC0Sequent, mapAC02Formula, substAC02Formula]
  | andL i k fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
      dsimp only [mapAC0FregeStep, AC0FregeStep.isValid]
      rw [List.getElem?_map, hv.2]
      have hk : k < (fs.map (mapAC02Formula f)).length := by rw [List.length_map]; exact hv.1.1
      have hgetd : (fs.map (mapAC02Formula f)).getD k (.const false) =
          mapAC02Formula f (fs.getD k (.const false)) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hv.1.1]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv.1.1]
      simp only [Option.map_some, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        hgetd, mapAC0Sequent, List.map_cons, and_true]
      refine ⟨hk, fun ψ hψ => ?_⟩
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
      exact mapAC02Formula_hasNoXor_eq f (hv.1.2 φ hφ)
  | orR i k fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
      dsimp only [mapAC0FregeStep, AC0FregeStep.isValid]
      rw [List.getElem?_map, hv.2]
      have hk : k < (fs.map (mapAC02Formula f)).length := by rw [List.length_map]; exact hv.1.1
      have hgetd : (fs.map (mapAC02Formula f)).getD k (.const false) =
          mapAC02Formula f (fs.getD k (.const false)) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hv.1.1]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv.1.1]
      simp only [Option.map_some, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        hgetd, mapAC0Sequent, List.map_cons, and_true]
      refine ⟨hk, fun ψ hψ => ?_⟩
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
      exact mapAC02Formula_hasNoXor_eq f (hv.1.2 φ hφ)
  | andR idxs fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
      dsimp only [mapAC0FregeStep, AC0FregeStep.isValid]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map, List.all_eq_true]
      refine ⟨⟨⟨hv.1.1.1, fun ψ hψ => ?_⟩, fun ψ hψ => ?_⟩, ?_⟩
      · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
        exact mapAC02Formula_hasNoXor_eq f (hv.1.1.2 φ hφ)
      · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
        exact mapAC02Formula_hasNoXor_eq f (hv.1.2 φ hφ)
      · have hz := mapAC0FregeStep_zip_ok f prev
          (fun x => ⟨Γ, x :: Δ⟩)
          (fun x => ⟨Γ.map (mapAC02Formula f), x :: Δ.map (mapAC02Formula f)⟩)
          (fun _ => rfl) idxs fs (List.all_eq_true.mpr fun p hp => decide_eq_true (hv.2 p hp))
        intro p hp
        exact of_decide_eq_true (List.all_eq_true.mp hz p hp)
  | orL idxs fs Γ Δ =>
      dsimp only [AC0FregeStep.isValid] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
      dsimp only [mapAC0FregeStep, AC0FregeStep.isValid]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map, List.all_eq_true]
      refine ⟨⟨⟨hv.1.1.1, fun ψ hψ => ?_⟩, fun ψ hψ => ?_⟩, ?_⟩
      · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
        exact mapAC02Formula_hasNoXor_eq f (hv.1.1.2 φ hφ)
      · obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hψ
        exact mapAC02Formula_hasNoXor_eq f (hv.1.2 φ hφ)
      · have hz := mapAC0FregeStep_zip_ok f prev
          (fun x => ⟨x :: Γ, Δ⟩)
          (fun x => ⟨x :: Γ.map (mapAC02Formula f), Δ.map (mapAC02Formula f)⟩)
          (fun _ => rfl) idxs fs (List.all_eq_true.mpr fun p hp => decide_eq_true (hv.2 p hp))
        intro p hp
        exact of_decide_eq_true (List.all_eq_true.mp hz p hp)

private theorem mapAC0FregeRun_eq {A B : Nat} (f : Fin A → Fin B) :
    ∀ (ss : List (AC0FregeStep A)) (prev : List (AC0Sequent A)),
      ac0FregeRun (prev.map (mapAC0Sequent f)) (ss.map (mapAC0FregeStep f)) =
        (ac0FregeRun prev ss).map (mapAC0Sequent f)
  | [], _ => rfl
  | s :: ss, prev => by
      simp only [List.map_cons, ac0FregeRun]
      rw [mapAC0FregeStep_sequent]
      simpa only [List.map_append, List.map_singleton] using mapAC0FregeRun_eq f ss (prev ++ [s.sequent])

private theorem mapAC0FregeSteps_valid {A B : Nat} {cnf₁ : CNF A} {cnf₂ : CNF B}
    (f : Fin A → Fin B) (hax : ∀ c ∈ cnf₁, mapClauseVar f c ∈ cnf₂) :
    ∀ (ss : List (AC0FregeStep A)) (prev : List (AC0Sequent A)),
      ac0FregeStepsValid cnf₁ prev ss = true →
      ac0FregeStepsValid cnf₂ (prev.map (mapAC0Sequent f)) (ss.map (mapAC0FregeStep f)) = true
  | [], _, _ => rfl
  | s :: ss, prev, hv => by
      simp only [ac0FregeStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, ac0FregeStepsValid, Bool.and_eq_true]
      refine ⟨mapAC0FregeStep_valid f hax hv.1, ?_⟩
      have h := mapAC0FregeSteps_valid f hax ss (prev ++ [s.sequent]) hv.2
      rwa [List.map_append, List.map_singleton, ← mapAC0FregeStep_sequent] at h

private theorem foldl_max_map_le {A B : Nat} (f : Fin A → Fin B) :
    ∀ (xs : List (AC0Sequent A)) (acc₁ acc₂ : Nat),
      acc₁ ≤ acc₂ →
      (xs.map (mapAC0Sequent f)).foldl (fun acc S => max acc S.depth) acc₁ ≤
        xs.foldl (fun acc S => max acc S.depth) acc₂
  | [], _, _, h => h
  | x :: xs, acc₁, acc₂, h => by
      simp only [List.map_cons, List.foldl_cons]
      refine foldl_max_map_le f xs _ _ ?_
      have hx := mapAC0Sequent_depth_le f x
      omega

private theorem foldl_add_map_le {A B : Nat} (f : Fin A → Fin B) :
    ∀ (xs : List (AC0Sequent A)) (acc₁ acc₂ : Nat),
      acc₁ ≤ acc₂ →
      (xs.map (mapAC0Sequent f)).foldl (fun acc S => acc + S.size) acc₁ ≤
        xs.foldl (fun acc S => acc + S.size) acc₂
  | [], _, _, h => h
  | x :: xs, acc₁, acc₂, h => by
      simp only [List.map_cons, List.foldl_cons]
      refine foldl_add_map_le f xs _ _ ?_
      have hx := mapAC0Sequent_size_le f x
      omega

private theorem mapAC0FregeRun_nil_eq {A B : Nat} (f : Fin A → Fin B)
    (ss : List (AC0FregeStep A)) :
    ac0FregeRun [] (ss.map (mapAC0FregeStep f)) =
      (ac0FregeRun [] ss).map (mapAC0Sequent f) :=
  mapAC0FregeRun_eq f ss []

/-- Lift any `AC0FregeDerivation cnf₁ d target` along a variable map `f` preserving `cnf₁ ⊆ cnf₂`,
preserving depth `d` and bounding `symbolSize` by `π.symbolSize`. -/
def mapAC0FregeDerivation {A B d : Nat} {cnf₁ : CNF A} {cnf₂ : CNF B}
    {target : AC0Sequent A} (f : Fin A → Fin B)
    (hax : ∀ c ∈ cnf₁, mapClauseVar f c ∈ cnf₂)
    (π : AC0FregeDerivation cnf₁ d target) :
    AC0FregeDerivation cnf₂ d (mapAC0Sequent f target) where
  steps := π.steps.map (mapAC0FregeStep f)
  valid := mapAC0FregeSteps_valid f hax π.steps [] π.valid
  nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
  last_eq := by
    rw [mapAC0FregeRun_nil_eq f π.steps, List.length_map]
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    have hlt : π.steps.length - 1 < (ac0FregeRun [] π.steps).length := by
      rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]
      exact Nat.sub_lt hpos Nat.one_pos
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
    have hlast := π.last_eq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hlast
    rw [hlast]
  depth_le := by
    rw [mapAC0FregeRun_nil_eq f π.steps]
    exact Nat.le_trans (foldl_max_map_le f (ac0FregeRun [] π.steps) 0 0 (Nat.le_refl 0))
      π.depth_le
  no_xor := by
    rw [mapAC0FregeRun_nil_eq f π.steps, List.all_eq_true]
    intro S' hS'
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hS'
    exact mapAC0Sequent_hasNoXor f (List.all_eq_true.mp π.no_xor S hS)

/-- `mapAC0FregeDerivation` does not increase `symbolSize`. -/
theorem mapAC0FregeDerivation_symbolSize_le {A B d : Nat} {cnf₁ : CNF A} {cnf₂ : CNF B}
    {target : AC0Sequent A} (f : Fin A → Fin B)
    (hax : ∀ c ∈ cnf₁, mapClauseVar f c ∈ cnf₂)
    (π : AC0FregeDerivation cnf₁ d target) :
    (mapAC0FregeDerivation f hax π).symbolSize ≤ π.symbolSize := by
  dsimp only [AC0FregeDerivation.symbolSize, mapAC0FregeDerivation]
  rw [mapAC0FregeRun_nil_eq f π.steps]
  have h := foldl_add_map_le f (ac0FregeRun [] π.steps) 0 0 (Nat.le_refl 0)
  omega

/-- Lift a depth-`d` `AC⁰`-Frege refutation of `wphpSurplusCNF m₁ n` to `wphpSurplusCNF m₂ n`
for `m₁ ≤ m₂` without increasing depth or symbol size. -/
theorem ac0Frege_wphp_mono {d m₁ m₂ n : Nat} (hm : m₁ ≤ m₂)
    (π : AC0FregeRefutation (wphpSurplusCNF m₁ n) d) :
    ∃ π' : AC0FregeRefutation (wphpSurplusCNF m₂ n) d, π'.symbolSize ≤ π.symbolSize := by
  refine ⟨mapAC0FregeDerivation (wphpEmbedVar hm)
    (fun _ hc => mapClauseVar_mem_wphpSurplusCNF hm hc) π, ?_⟩
  exact mapAC0FregeDerivation_symbolSize_le _ _ π

/-! ## Section 3: Depth-`2` Positive-DNF Relations, `ResKExt`, and Domain Doubling -/

/-- Positive conjunction of propositional variable indices in `Fin N`. -/
abbrev PosConj (N : Nat) := List (Fin N)

/-- Depth-`2` positive DNF represented as a list of positive conjunctions. -/
abbrev PosDNF (N : Nat) := List (PosConj N)

/-- Propositional relation mapping `A` pigeons to `B` holes via depth-`2` positive DNFs. -/
abbrev PosDNFRel (N A B : Nat) := Fin A → Fin B → PosDNF N

/-- Convert a positive conjunction into a `ResKTerm N` of positive literals. -/
def posConjToTerm {N : Nat} (t : PosConj N) : ResKTerm N :=
  t.map fun v => ⟨v, true⟩

/-- Convert a `PosDNF N` into a `ResKDNF N`. -/
def posDNFToResK {N : Nat} (ts : PosDNF N) : ResKDNF N :=
  ts.map posConjToTerm

/-- Convert a positive conjunction into a depth-`≤ 1` XOR-free `AC02Formula N`. -/
def posConjToAC02 {N : Nat} (t : PosConj N) : AC02Formula N :=
  .andList (t.map .var)

/-- Convert a `PosDNF N` into a depth-`≤ 2` XOR-free `AC02Formula N`. -/
def posDNFToAC02 {N : Nat} (ts : PosDNF N) : AC02Formula N :=
  .orList (ts.map posConjToAC02)

/-- Convert a `PosDNFRel N A B` into an `AC0Rel N A B` of depth `≤ 2`. -/
def PosDNFRel.toAC0Rel {N A B : Nat} (R : PosDNFRel N A B) : AC0Rel N A B :=
  fun u j => posDNFToAC02 (R u j)

/-- Variable substitution mapping `wphpVar M n i j` to `R.toAC0Rel i j` when `0 < n`. -/
def PosDNFRel.toSubst {N M n : Nat} (hn : 0 < n) (R : PosDNFRel N M n) :
    Fin (M * n) → AC02Formula N :=
  fun v => R.toAC0Rel (decodeWphpPigeon hn v) (decodeWphpHole hn v)

/-- Length of `posConjToTerm t` equals `t.length`. -/
@[simp] theorem posConjToTerm_length {N : Nat} (t : PosConj N) :
    (posConjToTerm t).length = t.length :=
  List.length_map _

/-- `posConjToTerm` commutes with list concatenation. -/
@[simp] theorem posConjToTerm_append {N : Nat} (t₁ t₂ : PosConj N) :
    posConjToTerm (t₁ ++ t₂) = posConjToTerm t₁ ++ posConjToTerm t₂ :=
  List.map_append

/-- `posConjToAC02 t` is XOR-free. -/
theorem posConjToAC02_hasNoXor {N : Nat} (t : PosConj N) :
    (posConjToAC02 t).hasNoXor = true := by
  dsimp only [posConjToAC02, AC02Formula.hasNoXor]
  induction t with
  | nil => rfl
  | cons v vs ih =>
      rw [List.map_cons]
      dsimp only [AC02Formula.hasNoXor.allNoXor, AC02Formula.hasNoXor]
      exact ih

/-- `posDNFToAC02 ts` is XOR-free. -/
theorem posDNFToAC02_hasNoXor {N : Nat} (ts : PosDNF N) :
    (posDNFToAC02 ts).hasNoXor = true := by
  dsimp only [posDNFToAC02, AC02Formula.hasNoXor]
  induction ts with
  | nil => rfl
  | cons t ts ih =>
      rw [List.map_cons]
      dsimp only [AC02Formula.hasNoXor.allNoXor]
      rw [posConjToAC02_hasNoXor, ih]; rfl

/-- `posConjToAC02 t` has depth at most `1`. -/
theorem posConjToAC02_depth_le {N : Nat} (t : PosConj N) :
    (posConjToAC02 t).depth ≤ 1 := by
  dsimp only [posConjToAC02, AC02Formula.depth]
  suffices hm : AC02Formula.depth.maxDepth (t.map AC02Formula.var) ≤ 0 by omega
  rw [ac0MaxDepth_le_iff]
  intro f hf
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
  exact Nat.le_refl 0

/-- `posDNFToAC02 ts` has depth at most `2`, regardless of `ts.length` or width. -/
theorem posDNFToAC02_depth_le {N : Nat} (ts : PosDNF N) :
    (posDNFToAC02 ts).depth ≤ 2 := by
  dsimp only [posDNFToAC02, AC02Formula.depth]
  suffices hm : AC02Formula.depth.maxDepth (ts.map posConjToAC02) ≤ 1 by omega
  rw [ac0MaxDepth_le_iff]
  intro f hf
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hf
  exact posConjToAC02_depth_le t

/-- Exact AST size of `posConjToAC02 t`. -/
theorem posConjToAC02_size {N : Nat} (t : PosConj N) :
    (posConjToAC02 t).size = t.length + 1 := by
  dsimp only [posConjToAC02, AC02Formula.size]
  have hsum : AC02Formula.size.sumSize (t.map AC02Formula.var) = t.length := by
    induction t with
    | nil => rfl
    | cons v vs ih =>
        rw [List.map_cons]
        dsimp only [AC02Formula.size.sumSize, AC02Formula.size, List.length_cons]
        rw [ih]; omega
  rw [hsum]; omega

/-- AST size bound for `posDNFToAC02 ts` when each conjunction has width `≤ W`. -/
theorem posDNFToAC02_size_le {N W : Nat} (ts : PosDNF N) (hw : ∀ t ∈ ts, t.length ≤ W) :
    (posDNFToAC02 ts).size ≤ ts.length * (W + 1) + 1 := by
  dsimp only [posDNFToAC02, AC02Formula.size]
  have hsum := ac0SumSize_le_of (ts.map posConjToAC02) (W + 1) fun f hf => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
    rw [posConjToAC02_size]
    have hlt := hw t ht
    omega
  rw [List.length_map] at hsum
  omega

/-- Every `posDNFToResK ts` is a valid `k`-DNF when all conjunctions have length `≤ k`. -/
theorem isKDNF_posDNFToResK {N k : Nat} (ts : PosDNF N) (hw : ∀ t ∈ ts, t.length ≤ k) :
    isKDNF k (posDNFToResK ts) = true := by
  refine isKDNF_eq_true_iff.mpr fun s hs => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  rw [posConjToTerm_length]
  exact hw t ht

/-- Symbol-size bound for `posDNFToResK ts ++ rest`. -/
theorem dnfSize_append_posDNF_le {N W : Nat} (ts : PosDNF N) (rest : ResKDNF N)
    (hw : ∀ t ∈ ts, t.length ≤ W) :
    dnfSize (posDNFToResK ts ++ rest) ≤ ts.length * (W + 1) + dnfSize rest := by
  induction ts with
  | nil => simp [posDNFToResK]
  | cons t ts ih =>
      simp only [posDNFToResK, List.map_cons, List.cons_append, dnfSize, termSize,
        posConjToTerm_length, List.length_cons]
      have ht := hw t List.mem_cons_self
      have hts := ih (fun x hx => hw x (List.mem_cons_of_mem t hx))
      dsimp only [posDNFToResK] at hts
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Symbol-size bound for `posDNFToResK ts`. -/
theorem dnfSize_posDNFToResK_le {N W : Nat} (ts : PosDNF N) (hw : ∀ t ∈ ts, t.length ≤ W) :
    dnfSize (posDNFToResK ts) ≤ ts.length * (W + 1) + 1 := by
  have h := dnfSize_append_posDNF_le ts [] hw
  simpa [dnfSize] using h

/-- `resKStepsSymbolSize` distributes additively over list concatenation. -/
theorem resKStepsSymbolSize_append {n : Nat} :
    ∀ xs ys : List (ResKStep n),
      resKStepsSymbolSize (xs ++ ys) = resKStepsSymbolSize xs + resKStepsSymbolSize ys
  | [], ys => by simp [resKStepsSymbolSize]
  | x :: xs, ys => by
      simp only [List.cons_append, resKStepsSymbolSize]
      rw [resKStepsSymbolSize_append xs ys]
      omega

/-- `resKStepsSymbolSize` of a single step is `dnfSize s.dnf`. -/
theorem resKStepsSymbolSize_singleton {n : Nat} (s : ResKStep n) :
    resKStepsSymbolSize [s] = dnfSize s.dnf := by
  simp [resKStepsSymbolSize]

/-- Constructive `ResKBuilder` extension deriving `target` at line `idx` with explicit step and
symbol-size budgets, keeping all prior builder lines intact. -/
structure ResKExt {k n : Nat} {cnf : CNF n} (b : ResKBuilder k cnf) (target : ResKDNF n)
    (maxSteps maxSym : Nat) where
  builder : ResKBuilder k cnf
  idx : Nat
  ext : List (ResKStep n)
  steps_eq : builder.steps = b.steps ++ ext
  derived_eq : builder.derived[idx]? = some target
  ext_len : ext.length ≤ maxSteps
  ext_sym : resKStepsSymbolSize ext ≤ maxSym

/-- Any previously derived line `b.derived[i]? = some G` remains available in `r.builder`. -/
theorem ResKExt.liftIdx {k n : Nat} {cnf : CNF n} {b : ResKBuilder k cnf}
    {target : ResKDNF n} {maxSteps maxSym i : Nat} {G : ResKDNF n}
    (r : ResKExt b target maxSteps maxSym) (h : b.derived[i]? = some G) :
    r.builder.derived[i]? = some G := by
  have hi : i < b.derived.length := by
    by_contra hge
    have hnone := List.getElem?_eq_none (Nat.le_of_not_lt hge)
    rw [hnone] at h
    cases h
  dsimp only [ResKBuilder.derived] at h ⊢
  rw [r.steps_eq, List.map_append, List.getElem?_append_left (by simpa [ResKBuilder.derived] using hi)]
  exact h

/-- Relax step and symbol bounds of a `ResKExt`. -/
def ResKExt.relax {k n : Nat} {cnf : CNF n} {b : ResKBuilder k cnf}
    {target : ResKDNF n} {s₁ s₂ y₁ y₂ : Nat}
    (hs : s₁ ≤ s₂) (hy : y₁ ≤ y₂) (r : ResKExt b target s₁ y₁) :
    ResKExt b target s₂ y₂ where
  builder := r.builder
  idx := r.idx
  ext := r.ext
  steps_eq := r.steps_eq
  derived_eq := r.derived_eq
  ext_len := Nat.le_trans r.ext_len hs
  ext_sym := Nat.le_trans r.ext_sym hy

/-- Push one valid `ResKStep n` onto `b` as a `ResKExt`. -/
def ResKExt.ofPush {k n : Nat} {cnf : CNF n} (b : ResKBuilder k cnf) (s : ResKStep n)
    (hv : s.isValid k cnf b.derived = true) :
    ResKExt b s.dnf 1 (dnfSize s.dnf) :=
  let p := b.push s hv
  { builder := p.1.1
    idx := p.1.2
    ext := [s]
    steps_eq := p.2.1
    derived_eq := p.2.2.2
    ext_len := Nat.le_refl 1
    ext_sym := by rw [resKStepsSymbolSize_singleton] }

/-- Chain two `ResKExt` builders sequentially. -/
def ResKExt.chain {k n : Nat} {cnf : CNF n} {b : ResKBuilder k cnf}
    {T₁ T₂ : ResKDNF n} {s₁ s₂ y₁ y₂ : Nat}
    (r₁ : ResKExt b T₁ s₁ y₁) (r₂ : ResKExt r₁.builder T₂ s₂ y₂) :
    ResKExt b T₂ (s₁ + s₂) (y₁ + y₂) where
  builder := r₂.builder
  idx := r₂.idx
  ext := r₁.ext ++ r₂.ext
  steps_eq := by rw [r₂.steps_eq, r₁.steps_eq, List.append_assoc]
  derived_eq := r₂.derived_eq
  ext_len := by rw [List.length_append]; exact Nat.add_le_add r₁.ext_len r₂.ext_len
  ext_sym := by
    rw [resKStepsSymbolSize_append]
    exact Nat.add_le_add r₁.ext_sym r₂.ext_sym

private theorem termSubBool_self_eq_true {n : Nat} (t : ResKTerm n) :
    termSubBool t t = true :=
  (termSubBool_eq_true_iff (s := t) (t := t)).mpr fun _ h => h

private theorem isKDNF_append_eq {n k : Nat} {F G : ResKDNF n}
    (hF : isKDNF k F = true) (hG : isKDNF k G = true) :
    isKDNF k (F ++ G) = true := by
  refine isKDNF_eq_true_iff.mpr fun t ht => ?_
  rcases List.mem_append.mp ht with h | h
  · exact isKDNF_eq_true_iff.mp hF t h
  · exact isKDNF_eq_true_iff.mp hG t h

private theorem dnfSize_append_le {n : Nat} :
    ∀ F G : ResKDNF n, dnfSize (F ++ G) ≤ dnfSize F + dnfSize G
  | [], G => by simp [dnfSize]
  | t :: ts, G => by
      simp only [List.cons_append, dnfSize]
      have h := dnfSize_append_le ts G
      omega

private def pairTermDNF_aux {N k : Nat} {cnf : CNF N}
    (b : ResKBuilder k cnf) (idx₁ idx₂ : Nat) (a : PosConj N) (Γ : ResKDNF N)
    (W : Nat) (hΓ_k : isKDNF k Γ = true)
    (Δ : ResKDNF N) (hΔ_k : isKDNF k Δ = true) (hΓ_sub : ∀ s ∈ Γ, s ∈ Δ)
    (todo done : PosDNF N)
    (htodo_w : ∀ x ∈ todo, a.length + x.length ≤ W)
    (hdone_w : ∀ y ∈ done, y.length ≤ W)
    (hW_k : W ≤ k)
    (h₁ : b.derived[idx₁]? = some (posConjToTerm a :: Γ))
    (h₂ : b.derived[idx₂]? = some (posDNFToResK todo ++ posDNFToResK done ++ Δ)) :
    ResKExt b (posDNFToResK (done ++ todo.map (fun x => a ++ x)) ++ Δ)
      todo.length (todo.length * ((todo.length + done.length) * (W + 1) + dnfSize Δ)) :=
  match todo with
  | [] =>
      { builder := b
        idx := idx₂
        ext := []
        steps_eq := by simp
        derived_eq := by simpa [posDNFToResK] using h₂
        ext_len := Nat.le_refl 0
        ext_sym := Nat.zero_le _ }
  | x :: xs =>
      let prodTerm := posConjToTerm (a ++ x)
      let done' := done ++ [a ++ x]
      let targetLine := posDNFToResK xs ++ posDNFToResK done' ++ Δ
      have hx_len : a.length + x.length ≤ W := htodo_w x List.mem_cons_self
      have hdone'_w : ∀ y ∈ done', y.length ≤ W := fun y hy => by
        rcases List.mem_append.mp hy with hy1 | hy2
        · exact hdone_w y hy1
        · obtain rfl := List.mem_singleton.mp hy2
          rw [List.length_append]; exact hx_len
      have hxs_w : ∀ y ∈ xs, a.length + y.length ≤ W := fun y hy =>
        htodo_w y (List.mem_cons_of_mem x hy)
      have hline_k : isKDNF k targetLine = true := by
        refine isKDNF_append_eq (isKDNF_append_eq ?_ ?_) hΔ_k
        · exact isKDNF_posDNFToResK xs fun y hy => Nat.le_trans (by have := hxs_w y hy; omega) hW_k
        · exact isKDNF_posDNFToResK done' fun y hy => Nat.le_trans (hdone'_w y hy) hW_k
      let st : ResKStep N :=
        .andIntro idx₁ idx₂ (posConjToTerm a) (posConjToTerm x) prodTerm targetLine
      have hsv : st.isValid k cnf b.derived = true := by
        dsimp only [st, ResKStep.isValid]
        rw [h₁, h₂]
        simp only [posDNFToResK, List.map_cons, List.cons_append, Bool.and_eq_true,
          decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
        refine ⟨⟨⟨⟨⟨⟨hline_k, List.mem_cons_self⟩, List.mem_cons_self⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · dsimp only [targetLine, posDNFToResK, done']
          rw [List.map_append, List.map_singleton]
          refine List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ ?_))
          exact List.mem_singleton.mpr rfl
        · intro l hl
          dsimp only [prodTerm] at hl
          rw [posConjToTerm_append] at hl
          exact List.mem_append.mp hl
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact Or.inl rfl
          · exact Or.inr (List.mem_append_right _ (hΓ_sub s hs'))
        · intro s hs
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact Or.inl rfl
          · refine Or.inr ?_
            rcases List.mem_append.mp hs' with hxs_done | hΔ
            · rcases List.mem_append.mp hxs_done with hxs | hdone
              · exact List.mem_append_left _ (List.mem_append_left _ hxs)
              · refine List.mem_append_left _ (List.mem_append_right _ ?_)
                dsimp only [posDNFToResK, done']
                rw [List.map_append]
                exact List.mem_append_left _ hdone
            · exact List.mem_append_right _ hΔ
      let r1 := ResKExt.ofPush b st hsv
      let r2 := pairTermDNF_aux r1.builder idx₁ r1.idx a Γ W hΓ_k Δ hΔ_k hΓ_sub
        xs done' hxs_w hdone'_w hW_k (r1.liftIdx h₁)
        (by simpa [r1, ResKExt.ofPush, st, ResKStep.dnf, targetLine] using r1.derived_eq)
      have heq_target : posDNFToResK (done' ++ xs.map (fun y => a ++ y)) ++ Δ =
          posDNFToResK (done ++ (x :: xs).map (fun y => a ++ y)) ++ Δ := by
        dsimp only [done', posDNFToResK]
        rw [List.map_cons, List.append_assoc, List.singleton_append]
      have hst_sz : dnfSize st.dnf ≤ ((x :: xs).length + done.length) * (W + 1) + dnfSize Δ := by
        dsimp only [st, ResKStep.dnf, targetLine]
        rw [List.append_assoc]
        have hxs_le := dnfSize_append_posDNF_le (W := W) xs (posDNFToResK done' ++ Δ)
          fun y hy => by have := hxs_w y hy; omega
        have hdone_le := dnfSize_append_posDNF_le (W := W) done' Δ hdone'_w
        have hlen : xs.length + done'.length = (x :: xs).length + done.length := by
          dsimp only [done']; rw [List.length_append, List.length_singleton, List.length_cons]; omega
        rw [← hlen, Nat.add_mul]
        omega
      have hrem_le : xs.length * ((xs.length + done'.length) * (W + 1) + dnfSize Δ) +
          dnfSize st.dnf ≤
          (x :: xs).length * (((x :: xs).length + done.length) * (W + 1) + dnfSize Δ) := by
        have hlen : xs.length + done'.length = (x :: xs).length + done.length := by
          dsimp only [done']; rw [List.length_append, List.length_singleton, List.length_cons]; omega
        rw [hlen, List.length_cons]
        let M := (xs.length + 1 + done.length) * (W + 1) + dnfSize Δ
        have hst' : dnfSize st.dnf ≤ M := by
          simpa only [M, List.length_cons] using hst_sz
        calc xs.length * M + dnfSize st.dnf ≤ xs.length * M + M := Nat.add_le_add_left hst' _
          _ = xs.length * M + 1 * M := by rw [Nat.one_mul]
          _ = (xs.length + 1) * M := (Nat.add_mul xs.length 1 M).symm
      let combined := (r1.chain r2).relax (by rw [List.length_cons]; omega)
        (Nat.le_trans (Nat.add_comm _ _ ▸ Nat.le_refl _) hrem_le)
      { builder := combined.builder
        idx := combined.idx
        ext := combined.ext
        steps_eq := combined.steps_eq
        derived_eq := by rw [← heq_target]; exact combined.derived_eq
        ext_len := combined.ext_len
        ext_sym := combined.ext_sym }

/-- Pair a single positive conjunction `a` (from line `posConjToTerm a :: Γ`) with every
conjunction `x ∈ B` (from line `posDNFToResK B ++ Δ`), deriving
`(posDNFToResK (B.map (a ++ ·)) ++ Γ ++ Δ)` in `1 + B.length` steps. -/
def resK_pair_term_dnf {N k : Nat} {cnf : CNF N}
    (b : ResKBuilder k cnf) (idx₁ idx₂ : Nat) (a : PosConj N) (Γ : ResKDNF N)
    (B : PosDNF N) (Δ : ResKDNF N) (W : Nat)
    (hΓ_k : isKDNF k Γ = true) (hΔ_k : isKDNF k Δ = true)
    (hB_w : ∀ x ∈ B, a.length + x.length ≤ W) (hW_k : W ≤ k)
    (h₁ : b.derived[idx₁]? = some (posConjToTerm a :: Γ))
    (h₂ : b.derived[idx₂]? = some (posDNFToResK B ++ Δ)) :
    ResKExt b (posDNFToResK (B.map (fun x => a ++ x)) ++ Γ ++ Δ)
      (1 + B.length) ((1 + B.length) * (B.length * (W + 1) + dnfSize Γ + dnfSize Δ)) :=
  let Δ' := Γ ++ Δ
  let wLine := posDNFToResK B ++ Δ'
  have hΔ'_k : isKDNF k Δ' = true := isKDNF_append_eq hΓ_k hΔ_k
  have hwLine_k : isKDNF k wLine = true := by
    refine isKDNF_append_eq ?_ hΔ'_k
    exact isKDNF_posDNFToResK B fun x hx => Nat.le_trans (by have := hB_w x hx; omega) hW_k
  let wst : ResKStep N := .weaken idx₂ wLine
  have hwv : wst.isValid k cnf b.derived = true := by
    dsimp only [wst, ResKStep.isValid]
    rw [h₂]
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
    refine ⟨hwLine_k, fun t ht => ⟨t, ?_, termSubBool_self_eq_true t⟩⟩
    dsimp only [wLine, Δ']
    rcases List.mem_append.mp ht with hB | hΔ
    · exact List.mem_append_left _ hB
    · exact List.mem_append_right _ (List.mem_append_right _ hΔ)
  let r0 := ResKExt.ofPush b wst hwv
  let r1 := pairTermDNF_aux r0.builder idx₁ r0.idx a Γ W hΓ_k Δ' hΔ'_k
    (fun _ hs => List.mem_append_left _ hs) B [] hB_w (fun _ h => by cases h) hW_k
    (r0.liftIdx h₁)
    (by simpa [r0, ResKExt.ofPush, wst, ResKStep.dnf, wLine, posDNFToResK] using r0.derived_eq)
  have hsz_wst : dnfSize wst.dnf ≤ B.length * (W + 1) + dnfSize Γ + dnfSize Δ := by
    dsimp only [wst, ResKStep.dnf, wLine, Δ']
    have h1 := dnfSize_append_posDNF_le (W := W) B (Γ ++ Δ) fun x hx => by
      have := hB_w x hx; omega
    have h2 := dnfSize_append_le Γ Δ
    omega
  have hsz_r1 : B.length * ((B.length + ([] : PosDNF N).length) * (W + 1) + dnfSize Δ') ≤
      B.length * (B.length * (W + 1) + dnfSize Γ + dnfSize Δ) := by
    dsimp only [Δ']
    have h2 := dnfSize_append_le Γ Δ
    rw [List.length_nil, Nat.add_zero]
    exact Nat.mul_le_mul_left B.length (by omega)
  let comb := (r0.chain r1).relax (Nat.le_refl _) (by
    rw [List.length_nil, Nat.add_zero] at hsz_r1 ⊢
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hsz_wst hsz_r1)
  { builder := comb.builder
    idx := comb.idx
    ext := comb.ext
    steps_eq := comb.steps_eq
    derived_eq := by
      simpa [List.nil_append, List.append_assoc, Δ'] using comb.derived_eq
    ext_len := comb.ext_len
    ext_sym := comb.ext_sym }

/-- Negation clause `¬t₁ ∨ ¬t₂` as a `1`-CNF `ResKDNF N` for `posConj` injectivity. -/
def posDNFInjClause {N : Nat} (t₁ t₂ : PosConj N) : ResKDNF N :=
  (t₁.map fun v => [⟨v, false⟩]) ++ (t₂.map fun v => [⟨v, false⟩])

private theorem negLits_isKDNF {N k : Nat} (hk : 1 ≤ k) (t : PosConj N) :
    isKDNF k (t.map fun v => [⟨v, false⟩]) = true := by
  refine isKDNF_eq_true_iff.mpr fun s hs => ?_
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hs
  exact hk

/-- Every `posDNFInjClause t₁ t₂` is a `k`-DNF whenever `1 ≤ k`. -/
theorem isKDNF_posDNFInjClause {N k : Nat} (hk : 1 ≤ k) (t₁ t₂ : PosConj N) :
    isKDNF k (posDNFInjClause t₁ t₂) = true :=
  isKDNF_append_eq (negLits_isKDNF hk t₁) (negLits_isKDNF hk t₂)

/-- Symbol size bound for `posDNFInjClause t₁ t₂`. -/
theorem dnfSize_posDNFInjClause {N : Nat} (t₁ t₂ : PosConj N) :
    dnfSize (posDNFInjClause t₁ t₂) = 2 * (t₁.length + t₂.length) + 1 := by
  have haux : ∀ xs : PosConj N, ∀ R : ResKDNF N,
      dnfSize (xs.map (fun v => [⟨v, false⟩]) ++ R) = 2 * xs.length + dnfSize R := by
    intro xs R
    induction xs with
    | nil => simp
    | cons x xs ih =>
        rw [List.map_cons, List.cons_append]
        simp only [dnfSize, termSize, List.length_cons, List.length_nil]
        rw [ih]; omega
  dsimp only [posDNFInjClause]
  have h2 := haux t₂ []
  rw [List.append_nil] at h2
  rw [haux t₁, h2]
  simp only [dnfSize]
  omega

/-- Base positive-DNF relation reading `wphpVar m n i j` as singleton `[[wphpVar m n i j]]`. -/
def basePosDNFRel (m n : Nat) : PosDNFRel (m * n) m n :=
  fun i j => [[wphpVar m n i j]]

/-- Width bound for `basePosDNFRel m n`. -/
theorem basePosDNFRel_width_le {m n : Nat} (i : Fin m) (j : Fin n)
    {t : PosConj (m * n)} (ht : t ∈ basePosDNFRel m n i j) : t.length ≤ 1 := by
  obtain rfl := List.mem_singleton.mp ht
  exact Nat.le_refl 1

/-- Length bound for `basePosDNFRel m n`. -/
theorem basePosDNFRel_length_eq (m n : Nat) (i : Fin m) (j : Fin n) :
    (basePosDNFRel m n i j).length = 1 :=
  rfl

/-- Derive base totality line of `basePosDNFRel m n` at pigeon `i` in `1` step (`axiomClause`). -/
def resK_basePosDNFRel_totality {m n k : Nat} (hk : 1 ≤ k)
    (b : ResKBuilder k (wphpSurplusCNF m n)) (i : Fin m) :
    ResKExt b ((List.finRange n).flatMap fun j => posDNFToResK (basePosDNFRel m n i j))
      1 (2 * n + 1) :=
  let c := wphpTotalityClause m n i
  let st : ResKStep (m * n) := .axiomClause c
  have hcm : c ∈ wphpSurplusCNF m n := wphpTotalityClause_mem i
  have hsv : st.isValid k (wphpSurplusCNF m n) b.derived = true := by
    simp only [st, ResKStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hk, hcm⟩
  have heq : st.dnf = (List.finRange n).flatMap fun j => posDNFToResK (basePosDNFRel m n i j) := by
    dsimp only [st, ResKStep.dnf, c, wphpTotalityClause, weakPhpTotalityClause,
      clauseToDNF, posDNFToResK, basePosDNFRel, wphpVar]
    clear hsv hcm
    induction (List.finRange n) with
    | nil => rfl
    | cons j js ih =>
        rw [List.map_cons, List.flatMap_cons]
        dsimp only [List.map]
        rw [List.singleton_append, ih]
        rfl
  let r := ResKExt.ofPush b st hsv
  have hsym : dnfSize st.dnf ≤ 2 * n + 1 := by
    rw [heq]
    have haux : ∀ js : List (Fin n),
        dnfSize (js.flatMap fun j => posDNFToResK (basePosDNFRel m n i j)) = 2 * js.length + 1 := by
      intro js
      induction js with
      | nil => simp [dnfSize]
      | cons j js ih =>
          rw [List.flatMap_cons]
          have h1 : posDNFToResK (basePosDNFRel m n i j) = [[⟨wphpVar m n i j, true⟩]] := rfl
          rw [h1, List.singleton_append]
          simp only [dnfSize, termSize, List.length_cons, List.length_nil]
          rw [ih]; omega
    rw [haux, List.length_finRange]
  { builder := r.builder
    idx := r.idx
    ext := r.ext
    steps_eq := r.steps_eq
    derived_eq := by rw [← heq]; exact r.derived_eq
    ext_len := r.ext_len
    ext_sym := Nat.le_trans r.ext_sym hsym }

/-- Derive base injectivity clause `posDNFInjClause [wphpVar m n i₁ j] [wphpVar m n i₂ j]` for
arbitrary distinct `i₁ ≠ i₂` in `≤ 2` steps (`axiomClause` + `weaken` when `i₂ < i₁`). -/
def resK_basePosDNFRel_injectivity {m n k : Nat} (hk : 1 ≤ k)
    (b : ResKBuilder k (wphpSurplusCNF m n)) {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) (j : Fin n) :
    ResKExt b (posDNFInjClause [wphpVar m n i₁ j] [wphpVar m n i₂ j]) 2 10 := by
  by_cases hlt : i₁.val < i₂.val
  · let c := wphpInjectivityClause m n i₁ i₂ j
    let st : ResKStep (m * n) := .axiomClause c
    have hsv : st.isValid k (wphpSurplusCNF m n) b.derived = true := by
      simp only [st, ResKStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hk, wphpInjectivityClause_mem hlt j⟩
    have heq : st.dnf = posDNFInjClause [wphpVar m n i₁ j] [wphpVar m n i₂ j] := rfl
    have hsym : dnfSize st.dnf ≤ 10 := by
      rw [heq, dnfSize_posDNFInjClause]; simp
    let r := (ResKExt.ofPush b st hsv).relax (by omega : 1 ≤ 2) hsym
    exact { builder := r.builder
            idx := r.idx
            ext := r.ext
            steps_eq := r.steps_eq
            derived_eq := by rw [← heq]; exact r.derived_eq
            ext_len := r.ext_len
            ext_sym := r.ext_sym }
  · have hlt2 : i₂.val < i₁.val := by
      have hne_val : i₁.val ≠ i₂.val := fun h => hne (Fin.ext h)
      omega
    let c := wphpInjectivityClause m n i₂ i₁ j
    let st1 : ResKStep (m * n) := .axiomClause c
    have hsv1 : st1.isValid k (wphpSurplusCNF m n) b.derived = true := by
      simp only [st1, ResKStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hk, wphpInjectivityClause_mem hlt2 j⟩
    let r1 := ResKExt.ofPush b st1 hsv1
    let target := posDNFInjClause [wphpVar m n i₁ j] [wphpVar m n i₂ j]
    let st2 : ResKStep (m * n) := .weaken r1.idx target
    have hsv2 : st2.isValid k (wphpSurplusCNF m n) r1.builder.derived = true := by
      dsimp only [st2, ResKStep.isValid]
      rw [r1.derived_eq]
      simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
      refine ⟨isKDNF_posDNFInjClause hk _ _, fun s hs => ?_⟩
      dsimp only [st1, ResKStep.dnf, c, wphpInjectivityClause, weakPhpInjectivityClause,
        clauseToDNF, target, posDNFInjClause] at hs ⊢
      rcases List.mem_cons.mp hs with rfl | hs'
      · exact ⟨[⟨wphpVar m n i₂ j, false⟩], List.mem_cons_of_mem _ List.mem_cons_self,
          termSubBool_self_eq_true _⟩
      · obtain rfl := List.mem_singleton.mp hs'
        exact ⟨[⟨wphpVar m n i₁ j, false⟩], List.mem_cons_self, termSubBool_self_eq_true _⟩
    let r2 := ResKExt.ofPush r1.builder st2 hsv2
    have hsym : dnfSize st1.dnf + dnfSize st2.dnf ≤ 10 := by
      have h1 : dnfSize st1.dnf = 5 := rfl
      have h2 : dnfSize st2.dnf = 5 := by
        dsimp only [st2, ResKStep.dnf, target]
        rw [dnfSize_posDNFInjClause]; simp
      omega
    exact (r1.chain r2).relax (by omega : 1 + 1 ≤ 2) hsym

/-- Totality `ResKDNF` line of a `PosDNFRel N A B` at pigeon `u : Fin A`. -/
def posDNFRelTotResK {N A B : Nat} (R : PosDNFRel N A B) (u : Fin A) : ResKDNF N :=
  (List.finRange B).flatMap fun v => posDNFToResK (R u v)

/-- Composition of two depth-`2` positive-DNF relations flattened back to a depth-`2` positive
DNF relation `composePosDNFRel R₁ R₂ u j := ⋁_{v, t₁ ∈ R₁ u v, t₂ ∈ R₂ v j} (t₁ ++ t₂)`. -/
def composePosDNFRel {N A B C : Nat} (R₁ : PosDNFRel N A B) (R₂ : PosDNFRel N B C) :
    PosDNFRel N A C :=
  fun u j => (List.finRange B).flatMap fun v =>
    (R₁ u v).flatMap fun t₁ =>
      (R₂ v j).map fun t₂ => t₁ ++ t₂

/-- Width bound for `composePosDNFRel R₁ R₂`: widths add (`W₁ + W₂`). -/
theorem composePosDNFRel_width_le {N A B C W₁ W₂ : Nat}
    {R₁ : PosDNFRel N A B} {R₂ : PosDNFRel N B C}
    (h1 : ∀ u v, ∀ t ∈ R₁ u v, t.length ≤ W₁)
    (h2 : ∀ v j, ∀ t ∈ R₂ v j, t.length ≤ W₂)
    (u : Fin A) (j : Fin C) {t : PosConj N} (ht : t ∈ composePosDNFRel R₁ R₂ u j) :
    t.length ≤ W₁ + W₂ := by
  obtain ⟨v, _, htv⟩ := List.mem_flatMap.mp ht
  obtain ⟨t₁, ht₁, hts⟩ := List.mem_flatMap.mp htv
  obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp hts
  rw [List.length_append]
  exact Nat.add_le_add (h1 u v t₁ ht₁) (h2 v j t₂ ht₂)

/-- Helper bounding the length of a `List.flatMap` uniformly by `xs.length * M`. -/
theorem wphp_flatMap_length_le_of {α β : Type} (xs : List α) (f : α → List β) (M : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ M) :
    (xs.flatMap f).length ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hx := h x List.mem_cons_self
      have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      omega

/-- DNF term-count bound for `composePosDNFRel R₁ R₂`: `≤ B * L₁ * L₂`. -/
theorem composePosDNFRel_length_le {N A B C L₁ L₂ : Nat}
    {R₁ : PosDNFRel N A B} {R₂ : PosDNFRel N B C}
    (h1 : ∀ u v, (R₁ u v).length ≤ L₁) (h2 : ∀ v j, (R₂ v j).length ≤ L₂)
    (u : Fin A) (j : Fin C) :
    (composePosDNFRel R₁ R₂ u j).length ≤ B * L₁ * L₂ := by
  dsimp only [composePosDNFRel]
  refine Nat.le_trans (wphp_flatMap_length_le_of (List.finRange B) _ (L₁ * L₂) fun v _ => ?_) ?_
  · refine Nat.le_trans (wphp_flatMap_length_le_of (R₁ u v) _ L₂ fun t₁ _ => ?_) ?_
    · rw [List.length_map]; exact h2 v j
    · exact Nat.mul_le_mul_right L₂ (h1 u v)
  · rw [List.length_finRange, Nat.mul_assoc]

private theorem posDNFToResK_flatMap {N α : Nat} (xs : List (Fin α)) (f : Fin α → PosDNF N) :
    posDNFToResK (xs.flatMap f) = xs.flatMap (fun x => posDNFToResK (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.flatMap_cons, posDNFToResK, List.map_append, List.flatMap_cons]
      congr 1

private theorem posDNFRelTotResK_eq {N A B : Nat} (R : PosDNFRel N A B) (u : Fin A) :
    posDNFRelTotResK R u = posDNFToResK ((List.finRange B).flatMap fun v => R u v) :=
  (posDNFToResK_flatMap (List.finRange B) (R u)).symm

private def composeTotResK_loop {N A B C k W₁ W₂ L₁ L₂ : Nat} {cnf : CNF N}
    (R₁ : PosDNFRel N A B) (R₂ : PosDNFRel N B C) (u : Fin A)
    (hW : W₁ + W₂ ≤ k)
    (hR1_w : ∀ v, ∀ t ∈ R₁ u v, t.length ≤ W₁)
    (hR1_len : ∀ v, (R₁ u v).length ≤ L₁)
    (hR2_w : ∀ v j, ∀ s ∈ R₂ v j, s.length ≤ W₂)
    (hR2_len : ∀ v : Fin B, ((List.finRange C).flatMap (R₂ v)).length ≤ L₂)
    (idx₂ : Fin B → Nat) (cap : Nat)
    (hcap_tgt : C * (B * L₁ * L₂) ≤ cap) :
    ∀ (todo : List (Fin B × PosConj N)) (done : PosDNF N),
      (∀ p ∈ todo, p.2 ∈ R₁ u p.1) →
      (∀ t ∈ done, t ∈ (List.finRange C).flatMap (composePosDNFRel R₁ R₂ u)) →
      (∀ t ∈ done, t.length ≤ W₁ + W₂) →
      todo.length * (L₂ + 1) + done.length ≤ cap →
      ∀ (b : ResKBuilder k cnf) (idxCur : Nat),
        (∀ v : Fin B, b.derived[idx₂ v]? = some (posDNFRelTotResK R₂ v)) →
        b.derived[idxCur]? = some (posDNFToResK (todo.map Prod.snd) ++ posDNFToResK done) →
        ResKExt b (posDNFRelTotResK (composePosDNFRel R₁ R₂) u)
          (todo.length * (L₂ + 2) + 1)
          ((todo.length * (L₂ + 2) + 1) * (2 * cap * (W₁ + W₂ + 1) + 4))
  | [], done, _, hdone_sub, _, _, b, idxCur, _, hcur =>
      let target := posDNFRelTotResK (composePosDNFRel R₁ R₂) u
      let st : ResKStep N := .weaken idxCur target
      have hQ_k : isKDNF k target = true := by
        dsimp only [target]
        rw [posDNFRelTotResK_eq]
        refine isKDNF_posDNFToResK _ fun t ht => ?_
        obtain ⟨j, _, htj⟩ := List.mem_flatMap.mp ht
        exact Nat.le_trans (composePosDNFRel_width_le (fun _ v x hx => hR1_w v x hx) hR2_w u j htj) hW
      have hsv : st.isValid k cnf b.derived = true := by
        dsimp only [st, ResKStep.isValid]
        rw [hcur]
        simp only [List.map_nil, List.nil_append, Bool.and_eq_true, List.all_eq_true,
          List.any_eq_true]
        refine ⟨hQ_k, fun s hs => ?_⟩
        dsimp only [posDNFToResK] at hs
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
        refine ⟨posConjToTerm t, ?_, termSubBool_self_eq_true _⟩
        dsimp only [target]
        rw [posDNFRelTotResK_eq]
        exact List.mem_map_of_mem (hdone_sub t ht)
      have hR2_single : ∀ v j, (R₂ v j).length ≤ L₂ := fun v j => by
        have hv := hR2_len v
        have hsub : ∀ js : List (Fin C), j ∈ js → (R₂ v j).length ≤ (js.flatMap (R₂ v)).length := by
          intro js hmem
          induction js with
          | nil => cases hmem
          | cons j' js ih =>
              rw [List.flatMap_cons, List.length_append]
              rcases List.mem_cons.mp hmem with rfl | hmem'
              · exact Nat.le_add_right _ _
              · exact Nat.le_trans (ih hmem') (Nat.le_add_left _ _)
        exact Nat.le_trans (hsub (List.finRange C) (List.mem_finRange j)) hv
      have hsym : dnfSize st.dnf ≤ 2 * cap * (W₁ + W₂ + 1) + 4 := by
        dsimp only [st, ResKStep.dnf, target]
        rw [posDNFRelTotResK_eq]
        have hsz : dnfSize (posDNFToResK ((List.finRange C).flatMap fun j =>
            composePosDNFRel R₁ R₂ u j)) ≤
            ((List.finRange C).flatMap fun j =>
              composePosDNFRel R₁ R₂ u j).length * (W₁ + W₂ + 1) + 1 :=
          dnfSize_posDNFToResK_le (W := W₁ + W₂)
            ((List.finRange C).flatMap fun j => composePosDNFRel R₁ R₂ u j) fun t ht => by
              obtain ⟨j, _, htj⟩ := List.mem_flatMap.mp ht
              exact composePosDNFRel_width_le (fun _ v x hx => hR1_w v x hx) hR2_w u j htj
        have hlen : ((List.finRange C).flatMap fun j =>
            composePosDNFRel R₁ R₂ u j).length ≤ C * (B * L₁ * L₂) := by
          have h := wphp_flatMap_length_le_of (List.finRange C) (composePosDNFRel R₁ R₂ u)
            (B * L₁ * L₂) fun j _ => composePosDNFRel_length_le (fun _ v => hR1_len v) hR2_single u j
          rwa [List.length_finRange] at h
        have hlen_cap : ((List.finRange C).flatMap fun j =>
            composePosDNFRel R₁ R₂ u j).length ≤ 2 * cap :=
          Nat.le_trans hlen (Nat.le_trans hcap_tgt (by omega))
        have hmul := Nat.mul_le_mul_right (W₁ + W₂ + 1) hlen_cap
        exact Nat.le_trans hsz (Nat.le_trans (Nat.add_le_add_right hmul 1) (by omega))
      let r := (ResKExt.ofPush b st hsv).relax (by omega : 1 ≤ 0 * (L₂ + 2) + 1)
        (Nat.le_trans hsym (by simp))
      { builder := r.builder
        idx := r.idx
        ext := r.ext
        steps_eq := r.steps_eq
        derived_eq := r.derived_eq
        ext_len := r.ext_len
        ext_sym := r.ext_sym }
  | (v, t) :: rest, done, htodo, hdone_sub, hdone_w, hcap, b, idxCur, h₂, hcur =>
      let B2 := (List.finRange C).flatMap (R₂ v)
      let Γ := posDNFToResK (rest.map Prod.snd) ++ posDNFToResK done
      have ht_mem : t ∈ R₁ u v := htodo (v, t) List.mem_cons_self
      have ht_w : t.length ≤ W₁ := hR1_w v t ht_mem
      have hB2_len : B2.length ≤ L₂ := hR2_len v
      have hB2_w : ∀ s ∈ B2, t.length + s.length ≤ W₁ + W₂ := fun s hs => by
        obtain ⟨j, _, hsj⟩ := List.mem_flatMap.mp hs
        exact Nat.add_le_add ht_w (hR2_w v j s hsj)
      have hrest_k : isKDNF k (posDNFToResK (rest.map Prod.snd)) = true :=
        isKDNF_posDNFToResK (rest.map Prod.snd) fun x hx => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          exact Nat.le_trans (Nat.le_trans (hR1_w p.1 p.2
            (htodo p (List.mem_cons_of_mem (v, t) hp))) (by omega)) hW
      have hdone_k : isKDNF k (posDNFToResK done) = true :=
        isKDNF_posDNFToResK done fun x hx => Nat.le_trans (hdone_w x hx) hW
      have hΓ_k : isKDNF k Γ = true := isKDNF_append_eq hrest_k hdone_k
      have hidx₂ : b.derived[idx₂ v]? = some (posDNFToResK B2 ++ []) := by
        rw [List.append_nil, ← posDNFRelTotResK_eq R₂ v]
        exact h₂ v
      let r1 := resK_pair_term_dnf b idxCur (idx₂ v) t Γ B2 [] (W₁ + W₂)
        hΓ_k (by simp [isKDNF]) hB2_w hW
        (by simpa [posDNFToResK, Γ] using hcur) hidx₂
      let newBatch := B2.map (fun s => t ++ s)
      let done' := done ++ newBatch
      let nextLine := posDNFToResK (rest.map Prod.snd) ++ posDNFToResK done'
      have hdone'_sub : ∀ y ∈ done',
          y ∈ (List.finRange C).flatMap (composePosDNFRel R₁ R₂ u) := fun y hy => by
        rcases List.mem_append.mp hy with hy1 | hy2
        · exact hdone_sub y hy1
        · obtain ⟨s, hsB2, rfl⟩ := List.mem_map.mp hy2
          obtain ⟨j, _, hsj⟩ := List.mem_flatMap.mp hsB2
          refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩
          refine List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩
          refine List.mem_flatMap.mpr ⟨t, ht_mem, ?_⟩
          exact List.mem_map.mpr ⟨s, hsj, rfl⟩
      have hdone'_w : ∀ y ∈ done', y.length ≤ W₁ + W₂ := fun y hy => by
        rcases List.mem_append.mp hy with hy1 | hy2
        · exact hdone_w y hy1
        · obtain ⟨s, hsB2, rfl⟩ := List.mem_map.mp hy2
          rw [List.length_append]; exact hB2_w s hsB2
      have hdone'_k : isKDNF k (posDNFToResK done') = true :=
        isKDNF_posDNFToResK done' fun y hy => Nat.le_trans (hdone'_w y hy) hW
      have hnext_k : isKDNF k nextLine = true := isKDNF_append_eq hrest_k hdone'_k
      let wst : ResKStep N := .weaken r1.idx nextLine
      have hwv : wst.isValid k cnf r1.builder.derived = true := by
        dsimp only [wst, ResKStep.isValid]
        rw [r1.derived_eq]
        simp only [List.append_nil, Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
        refine ⟨hnext_k, fun term hterm => ⟨term, ?_, termSubBool_self_eq_true term⟩⟩
        rcases List.mem_append.mp hterm with hnew | hΓ
        · refine List.mem_append_right _ ?_
          dsimp only [posDNFToResK, done']
          rw [List.map_append]
          exact List.mem_append_right _ hnew
        · rcases List.mem_append.mp hΓ with hrest | hdone
          · exact List.mem_append_left _ hrest
          · refine List.mem_append_right _ ?_
            dsimp only [posDNFToResK, done']
            rw [List.map_append]
            exact List.mem_append_left _ hdone
      let r2 := ResKExt.ofPush r1.builder wst hwv
      have hcap' : rest.length * (L₂ + 1) + done'.length ≤ cap := by
        have hlen_new : newBatch.length ≤ L₂ := by
          dsimp only [newBatch]; rw [List.length_map]; exact hB2_len
        have hlen_done' : done'.length = done.length + newBatch.length := List.length_append
        have hcap_step : ((v, t) :: rest).length * (L₂ + 1) + done.length ≤ cap := hcap
        rw [List.length_cons, Nat.add_mul, Nat.one_mul] at hcap_step
        omega
      let r3 := composeTotResK_loop R₁ R₂ u hW hR1_w hR1_len hR2_w hR2_len idx₂ cap hcap_tgt
        rest done' (fun p hp => htodo p (List.mem_cons_of_mem (v, t) hp))
        hdone'_sub hdone'_w hcap' r2.builder r2.idx
        (fun w => r2.liftIdx (r1.liftIdx (h₂ w)))
        (by simpa [r2, ResKExt.ofPush, wst, ResKStep.dnf, nextLine] using r2.derived_eq)
      let rowSym := 2 * cap * (W₁ + W₂ + 1) + 4
      have h2c : 2 * cap * (W₁ + W₂ + 1) =
          cap * (W₁ + W₂ + 1) + cap * (W₁ + W₂ + 1) := by
        rw [Nat.mul_assoc, Nat.two_mul]
      have hrest_done_le : rest.length + done.length ≤ cap := by
        have hcap_step : ((v, t) :: rest).length * (L₂ + 1) + done.length ≤ cap := hcap
        have : rest.length ≤ ((v, t) :: rest).length * (L₂ + 1) := by
          rw [List.length_cons, Nat.add_mul, Nat.one_mul]
          exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos L₂)) (Nat.le_add_right _ _)
        omega
      have hΓ_sz : dnfSize Γ ≤ cap * (W₁ + W₂ + 1) + 2 := by
        dsimp only [Γ]
        have h1 := dnfSize_append_posDNF_le (W := W₁ + W₂) (rest.map Prod.snd) (posDNFToResK done)
          fun x hx => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
            exact Nat.le_trans (hR1_w p.1 p.2 (htodo p (List.mem_cons_of_mem (v, t) hp)))
              (Nat.le_add_right _ _)
        have h2 := dnfSize_posDNFToResK_le (W := W₁ + W₂) done hdone_w
        rw [List.length_map] at h1
        have hsum_mul : rest.length * (W₁ + W₂ + 1) + done.length * (W₁ + W₂ + 1) =
            (rest.length + done.length) * (W₁ + W₂ + 1) := (Nat.add_mul _ _ _).symm
        have hcap_mul := Nat.mul_le_mul_right (W₁ + W₂ + 1) hrest_done_le
        omega
      have hr1_sym :
          (1 + B2.length) * (B2.length * (W₁ + W₂ + 1) + dnfSize Γ + dnfSize ([] : ResKDNF N)) ≤
            (L₂ + 1) * rowSym := by
        have hB2_cap : B2.length ≤ cap := by
          have h1L : 1 ≤ ((v, t) :: rest).length := by simp
          have h0 : B2.length ≤ 1 * (L₂ + 1) := by rw [Nat.one_mul]; omega
          have h1 : 1 * (L₂ + 1) ≤ ((v, t) :: rest).length * (L₂ + 1) :=
            Nat.mul_le_mul_right (L₂ + 1) h1L
          exact Nat.le_trans h0 (Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right _ _) hcap))
        have hB2_mul := Nat.mul_le_mul_right (W₁ + W₂ + 1) hB2_cap
        have hdnf_nil : dnfSize ([] : ResKDNF N) = 1 := rfl
        have hinner : B2.length * (W₁ + W₂ + 1) + dnfSize Γ + dnfSize ([] : ResKDNF N) ≤ rowSym := by
          dsimp only [rowSym]
          omega
        exact Nat.mul_le_mul (by omega) hinner
      have hwst_sym : dnfSize wst.dnf ≤ rowSym := by
        dsimp only [wst, ResKStep.dnf, nextLine]
        have h1 := dnfSize_append_posDNF_le (W := W₁ + W₂) (rest.map Prod.snd) (posDNFToResK done')
          fun x hx => by
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
            exact Nat.le_trans (hR1_w p.1 p.2 (htodo p (List.mem_cons_of_mem (v, t) hp)))
              (Nat.le_add_right _ _)
        have h2 := dnfSize_posDNFToResK_le (W := W₁ + W₂) done' hdone'_w
        rw [List.length_map] at h1
        have hle_cap : rest.length + done'.length ≤ cap := by
          have : rest.length ≤ rest.length * (L₂ + 1) :=
            Nat.le_mul_of_pos_right _ (Nat.succ_pos L₂)
          omega
        have hsum_mul : rest.length * (W₁ + W₂ + 1) + done'.length * (W₁ + W₂ + 1) =
            (rest.length + done'.length) * (W₁ + W₂ + 1) := (Nat.add_mul _ _ _).symm
        have hcap_mul := Nat.mul_le_mul_right (W₁ + W₂ + 1) hle_cap
        dsimp only [rowSym]
        omega
      have hsteps : 1 + B2.length + 1 + (rest.length * (L₂ + 2) + 1) ≤
          ((v, t) :: rest).length * (L₂ + 2) + 1 := by
        rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      have hsym_tot :
          (1 + B2.length) * (B2.length * (W₁ + W₂ + 1) + dnfSize Γ + dnfSize ([] : ResKDNF N)) +
            dnfSize wst.dnf +
            (rest.length * (L₂ + 2) + 1) * rowSym ≤
          (((v, t) :: rest).length * (L₂ + 2) + 1) * rowSym := by
        have h12 :
            (1 + B2.length) * (B2.length * (W₁ + W₂ + 1) + dnfSize Γ + dnfSize ([] : ResKDNF N)) +
              dnfSize wst.dnf ≤ (L₂ + 2) * rowSym := by
          calc (1 + B2.length) * _ + dnfSize wst.dnf
              ≤ (L₂ + 1) * rowSym + 1 * rowSym := by
                rw [Nat.one_mul]; exact Nat.add_le_add hr1_sym hwst_sym
            _ = (L₂ + 1 + 1) * rowSym := (Nat.add_mul (L₂ + 1) 1 rowSym).symm
            _ = (L₂ + 2) * rowSym := by congr 1
        rw [List.length_cons]
        have hmul1 : ((rest.length + 1) * (L₂ + 2) + 1) * rowSym =
            (L₂ + 2) * rowSym + (rest.length * (L₂ + 2) + 1) * rowSym := by
          have hidx : (rest.length + 1) * (L₂ + 2) + 1 =
              (L₂ + 2) + (rest.length * (L₂ + 2) + 1) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          rw [hidx, Nat.add_mul]
        rw [hmul1]
        exact Nat.add_le_add_right h12 _
      ((r1.chain r2).chain r3).relax hsteps hsym_tot

/-- `Res(k)` totality composition for `composePosDNFRel R₁ R₂`: given `R₁` totality at `u` and
`R₂` totality at every `v : Fin B`, derives `posDNFRelTotResK (composePosDNFRel R₁ R₂) u`. -/
def composePosDNFRel_totality_resK {N A B C k W₁ W₂ L₁ L₂ : Nat} {cnf : CNF N}
    (b : ResKBuilder k cnf)
    (R₁ : PosDNFRel N A B) (R₂ : PosDNFRel N B C)
    (u : Fin A) (idx₁ : Nat) (idx₂ : Fin B → Nat)
    (hW : W₁ + W₂ ≤ k)
    (hR1_w : ∀ v, ∀ t ∈ R₁ u v, t.length ≤ W₁)
    (hR1_len : ∀ v, (R₁ u v).length ≤ L₁)
    (hR2_w : ∀ v j, ∀ s ∈ R₂ v j, s.length ≤ W₂)
    (hR2_len : ∀ v : Fin B, ((List.finRange C).flatMap (R₂ v)).length ≤ L₂)
    (h₁ : b.derived[idx₁]? = some (posDNFRelTotResK R₁ u))
    (h₂ : ∀ v : Fin B, b.derived[idx₂ v]? = some (posDNFRelTotResK R₂ v)) :
    ResKExt b (posDNFRelTotResK (composePosDNFRel R₁ R₂) u)
      (B * L₁ * (L₂ + 2) + 1)
      ((B * L₁ * (L₂ + 2) + 1) *
        (2 * ((C + 1) * (B * L₁ + 1) * (L₂ + 1)) * (W₁ + W₂ + 1) + 4)) :=
  let pairs : List (Fin B × PosConj N) :=
    (List.finRange B).flatMap fun v => (R₁ u v).map fun t => (v, t)
  let cap := (C + 1) * (B * L₁ + 1) * (L₂ + 1)
  have hpairs_len : pairs.length ≤ B * L₁ := by
    dsimp only [pairs]
    refine Nat.le_trans (wphp_flatMap_length_le_of (List.finRange B) _ L₁ fun v _ => ?_) ?_
    · rw [List.length_map]; exact hR1_len v
    · rw [List.length_finRange]
  have hcap_tgt : C * (B * L₁ * L₂) ≤ cap := by
    dsimp only [cap]
    have h1 : B * L₁ * L₂ ≤ (B * L₁ + 1) * (L₂ + 1) :=
      Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    have h2 : C * (B * L₁ * L₂) ≤ C * ((B * L₁ + 1) * (L₂ + 1)) := Nat.mul_le_mul_left C h1
    have h3 : C * ((B * L₁ + 1) * (L₂ + 1)) ≤ (C + 1) * ((B * L₁ + 1) * (L₂ + 1)) :=
      Nat.mul_le_mul_right _ (Nat.le_succ C)
    simpa only [Nat.mul_assoc] using Nat.le_trans h2 h3
  have hpairs_eq : pairs.map Prod.snd = (List.finRange B).flatMap (R₁ u) := by
    dsimp only [pairs]
    clear hpairs_len hcap_tgt
    induction (List.finRange B) with
    | nil => rfl
    | cons v vs ih =>
        rw [List.flatMap_cons, List.map_append, List.map_map]
        have hm : ((R₁ u v).map (Prod.snd ∘ fun t => (v, t))) = R₁ u v := by
          clear ih
          induction (R₁ u v) with
          | nil => rfl
          | cons t ts ih2 => simp [ih2]
        rw [hm, List.flatMap_cons, ih]
  have hcur : b.derived[idx₁]? = some (posDNFToResK (pairs.map Prod.snd) ++ posDNFToResK []) := by
    rw [hpairs_eq]
    have hnil : posDNFToResK ([] : PosDNF N) = [] := rfl
    rw [hnil, List.append_nil, ← posDNFRelTotResK_eq R₁ u]
    exact h₁
  have hcap0 : pairs.length * (L₂ + 1) + ([] : PosDNF N).length ≤ cap := by
    dsimp only [cap]
    rw [List.length_nil, Nat.add_zero]
    have h1 : pairs.length * (L₂ + 1) ≤ (B * L₁ + 1) * (L₂ + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_trans hpairs_len (Nat.le_succ _))
    have h2 : (B * L₁ + 1) * (L₂ + 1) ≤ (C + 1) * ((B * L₁ + 1) * (L₂ + 1)) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos C)
    simpa only [Nat.mul_assoc] using Nat.le_trans h1 h2
  let r := composeTotResK_loop R₁ R₂ u hW hR1_w hR1_len hR2_w hR2_len idx₂ cap hcap_tgt
    pairs []
    (fun p hp => by
      obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hp
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
      exact ht)
    (fun _ h => by cases h)
    (fun _ h => by cases h)
    hcap0 b idx₁ h₂ hcur
  r.relax (by
    have := Nat.mul_le_mul_right (L₂ + 2) hpairs_len
    omega)
    (Nat.mul_le_mul_right _ (by
      have := Nat.mul_le_mul_right (L₂ + 2) hpairs_len
      omega))

private def findMemWitness {α : Type} (p : α → Bool) :
    ∀ xs : List α, (∃ x ∈ xs, p x = true) → { x : α // x ∈ xs ∧ p x = true }
  | [], h => False.elim (by obtain ⟨_, hx, _⟩ := h; cases hx)
  | x :: xs, h =>
      if hpx : p x = true then ⟨x, List.mem_cons_self, hpx⟩
      else
        let r := findMemWitness p xs (by
          obtain ⟨y, hy, hpy⟩ := h
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact False.elim (hpx hpy)
          · exact ⟨y, hy', hpy⟩)
        ⟨r.1, List.mem_cons_of_mem x r.2.1, r.2.2⟩

private def extractComposeWitness {N A B C : Nat} (R₁ : PosDNFRel N A B) (R₂ : PosDNFRel N B C)
    (u : Fin A) (j : Fin C) {t : PosConj N} (ht : t ∈ composePosDNFRel R₁ R₂ u j) :
    Σ v : Fin B, { p : PosConj N × PosConj N //
      p.1 ∈ R₁ u v ∧ p.2 ∈ R₂ v j ∧ t = p.1 ++ p.2 } :=
  let wv := findMemWitness
    (fun v => (R₁ u v).any fun t₁ => (R₂ v j).any fun t₂ => decide (t₁ ++ t₂ = t))
    (List.finRange B)
    (by
      obtain ⟨v, hv, htv⟩ := List.mem_flatMap.mp ht
      obtain ⟨t₁, ht₁, hts⟩ := List.mem_flatMap.mp htv
      obtain ⟨t₂, ht₂, hteq⟩ := List.mem_map.mp hts
      exact ⟨v, hv, List.any_eq_true.mpr ⟨t₁, ht₁,
        List.any_eq_true.mpr ⟨t₂, ht₂, decide_eq_true hteq⟩⟩⟩)
  let wt1 := findMemWitness
    (fun t₁ => (R₂ wv.1 j).any fun t₂ => decide (t₁ ++ t₂ = t))
    (R₁ u wv.1)
    (by
      obtain ⟨t₁, ht₁, hany⟩ := List.any_eq_true.mp wv.2.2
      exact ⟨t₁, ht₁, hany⟩)
  let wt2 := findMemWitness
    (fun t₂ => decide (wt1.1 ++ t₂ = t))
    (R₂ wv.1 j)
    (by
      obtain ⟨t₂, ht₂, hdec⟩ := List.any_eq_true.mp wt1.2.2
      exact ⟨t₂, ht₂, hdec⟩)
  ⟨wv.1, ⟨(wt1.1, wt2.1), wt1.2.1, wt2.2.1, (of_decide_eq_true wt2.2.2).symm⟩⟩

/-- `Res(k)` injectivity composition for `composePosDNFRel R₁ R₂` in `1` `weaken` step per pair. -/
def composePosDNFRel_injectivity_resK {N A B C k W₁ W₂ : Nat} {cnf : CNF N}
    (hk : 1 ≤ k) (b : ResKBuilder k cnf)
    (R₁ : PosDNFRel N A B) (R₂ : PosDNFRel N B C)
    {u₁ u₂ : Fin A} (j : Fin C)
    (hR1_w : ∀ x v, ∀ t ∈ R₁ x v, t.length ≤ W₁)
    (hR2_w : ∀ v y, ∀ s ∈ R₂ v y, s.length ≤ W₂)
    (hinj₁ : ∀ (v : Fin B), ∀ t₁ ∈ R₁ u₁ v, ∀ t₂ ∈ R₁ u₂ v,
      { idx : Nat // b.derived[idx]? = some (posDNFInjClause t₁ t₂) })
    (hinj₂ : ∀ (v₁ v₂ : Fin B), v₁ ≠ v₂ → ∀ s₁ ∈ R₂ v₁ j, ∀ s₂ ∈ R₂ v₂ j,
      { idx : Nat // b.derived[idx]? = some (posDNFInjClause s₁ s₂) })
    {t₁' t₂' : PosConj N}
    (ht₁' : t₁' ∈ composePosDNFRel R₁ R₂ u₁ j)
    (ht₂' : t₂' ∈ composePosDNFRel R₁ R₂ u₂ j) :
    ResKExt b (posDNFInjClause t₁' t₂') 1 (4 * (W₁ + W₂) + 1) :=
  let w₁ := extractComposeWitness R₁ R₂ u₁ j ht₁'
  let w₂ := extractComposeWitness R₁ R₂ u₂ j ht₂'
  let target := posDNFInjClause t₁' t₂'
  have hsym : dnfSize target ≤ 4 * (W₁ + W₂) + 1 := by
    dsimp only [target]
    rw [dnfSize_posDNFInjClause]
    have h1 := composePosDNFRel_width_le hR1_w hR2_w u₁ j ht₁'
    have h2 := composePosDNFRel_width_le hR1_w hR2_w u₂ j ht₂'
    omega
  if hveq : w₁.1 = w₂.1 then
    let v := w₁.1
    let hmem2 : w₂.2.1.1 ∈ R₁ u₂ v := by dsimp only [v]; rw [hveq]; exact w₂.2.2.1
    let wit := hinj₁ v w₁.2.1.1 w₁.2.2.1 w₂.2.1.1 hmem2
    let st : ResKStep N := .weaken wit.1 target
    have hsv : st.isValid k cnf b.derived = true := by
      dsimp only [st, ResKStep.isValid]
      rw [wit.2]
      simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
      refine ⟨isKDNF_posDNFInjClause hk t₁' t₂', fun s hs => ⟨s, ?_, termSubBool_self_eq_true s⟩⟩
      dsimp only [posDNFInjClause] at hs
      rcases List.mem_append.mp hs with hs1 | hs2
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs1
        dsimp only [target, posDNFInjClause]
        refine List.mem_append_left _ (List.mem_map_of_mem ?_)
        rw [w₁.2.2.2.2]; exact List.mem_append_left _ hx
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs2
        dsimp only [target, posDNFInjClause]
        refine List.mem_append_right _ (List.mem_map_of_mem ?_)
        rw [w₂.2.2.2.2]; exact List.mem_append_left _ hx
    (ResKExt.ofPush b st hsv).relax (Nat.le_refl 1) hsym
  else
    let wit := hinj₂ w₁.1 w₂.1 hveq w₁.2.1.2 w₁.2.2.2.1 w₂.2.1.2 w₂.2.2.2.1
    let st : ResKStep N := .weaken wit.1 target
    have hsv : st.isValid k cnf b.derived = true := by
      dsimp only [st, ResKStep.isValid]
      rw [wit.2]
      simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
      refine ⟨isKDNF_posDNFInjClause hk t₁' t₂', fun s hs => ⟨s, ?_, termSubBool_self_eq_true s⟩⟩
      dsimp only [posDNFInjClause] at hs
      rcases List.mem_append.mp hs with hs1 | hs2
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs1
        dsimp only [target, posDNFInjClause]
        refine List.mem_append_left _ (List.mem_map_of_mem ?_)
        rw [w₁.2.2.2.2]; exact List.mem_append_right _ hx
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs2
        dsimp only [target, posDNFInjClause]
        refine List.mem_append_right _ (List.mem_map_of_mem ?_)
        rw [w₂.2.2.2.2]; exact List.mem_append_right _ hx
    (ResKExt.ofPush b st hsv).relax (Nat.le_refl 1) hsym

/-- Split `u : Fin (2 * M)` into bit `b : Fin 2` and sub-index `y : Fin M`. -/
def splitDouble (M : Nat) (u : Fin (2 * M)) : Fin 2 × Fin M :=
  have hM : 0 < M := Nat.pos_of_ne_zero fun h => by
    subst h
    have hu := u.isLt
    omega
  (⟨u.val / M, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨u.val % M, Nat.mod_lt u.val hM⟩)

/-- Injectivity of `splitDouble M`. -/
theorem splitDouble_inj {M : Nat} {u₁ u₂ : Fin (2 * M)}
    (h : splitDouble M u₁ = splitDouble M u₂) : u₁ = u₂ := by
  apply Fin.ext
  have h1 : (splitDouble M u₁).1.val = (splitDouble M u₂).1.val := congrArg (fun p => p.1.val) h
  have h2 : (splitDouble M u₁).2.val = (splitDouble M u₂).2.val := congrArg (fun p => p.2.val) h
  dsimp only [splitDouble] at h1 h2
  calc u₁.val = u₁.val / M * M + u₁.val % M := (Nat.div_add_mod' u₁.val M).symm
    _ = u₂.val / M * M + u₂.val % M := by rw [h1, h2]
    _ = u₂.val := Nat.div_add_mod' u₂.val M

/-- Pair bit `b : Fin 2` and hole `z : Fin n` into `Fin (2 * n)`. -/
def pairTwoN (n : Nat) (b : Fin 2) (z : Fin n) : Fin (2 * n) :=
  ⟨b.val * n + z.val, by
    have hz := z.isLt
    rcases b with ⟨bv, hbv⟩
    dsimp only
    have hcases : bv = 0 ∨ bv = 1 := by omega
    rcases hcases with rfl | rfl <;> omega⟩

/-- Injectivity of `pairTwoN n`. -/
theorem pairTwoN_inj {n : Nat} {b₁ b₂ : Fin 2} {z₁ z₂ : Fin n}
    (h : pairTwoN n b₁ z₁ = pairTwoN n b₂ z₂) : b₁ = b₂ ∧ z₁ = z₂ := by
  have hv : (pairTwoN n b₁ z₁).val = (pairTwoN n b₂ z₂).val := congrArg Fin.val h
  rcases b₁ with ⟨bv₁, hbv₁⟩
  rcases b₂ with ⟨bv₂, hbv₂⟩
  dsimp only [pairTwoN] at hv
  have hz₁ := z₁.isLt
  have hz₂ := z₂.isLt
  have h1 : bv₁ = 0 ∨ bv₁ = 1 := by omega
  have h2 : bv₂ = 0 ∨ bv₂ = 1 := by omega
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · constructor <;> [rfl; exact Fin.ext (by omega)]
  · exfalso; omega
  · exfalso; omega
  · constructor <;> [rfl; exact Fin.ext (by omega)]

/-- One domain-doubling round (`M → 2 * M`) via `base : PosDNFRel N (2 * n) n` and
`R : PosDNFRel N M n`, keeping depth `≤ 2` and adding `≤ W_base` to conjunction width. -/
def stepDoublePosDNFRel {N M n : Nat} (base : PosDNFRel N (2 * n) n) (R : PosDNFRel N M n) :
    PosDNFRel N (2 * M) n :=
  fun u j =>
    let p := splitDouble M u
    composePosDNFRel R (fun z y => base (pairTwoN n p.1 z) y) p.2 j

/-- Width bound for `stepDoublePosDNFRel base R`. -/
theorem stepDoublePosDNFRel_width_le {N M n Wb Wr : Nat}
    {base : PosDNFRel N (2 * n) n} {R : PosDNFRel N M n}
    (hb : ∀ w j, ∀ t ∈ base w j, t.length ≤ Wb)
    (hr : ∀ y z, ∀ t ∈ R y z, t.length ≤ Wr)
    (u : Fin (2 * M)) (j : Fin n) {t : PosConj N}
    (ht : t ∈ stepDoublePosDNFRel base R u j) : t.length ≤ Wr + Wb :=
  composePosDNFRel_width_le hr (fun z y t ht => hb (pairTwoN n (splitDouble M u).1 z) y t ht)
    (splitDouble M u).2 j ht

/-- DNF length bound for `stepDoublePosDNFRel base R`. -/
theorem stepDoublePosDNFRel_length_le {N M n Lr Lb : Nat}
    {base : PosDNFRel N (2 * n) n} {R : PosDNFRel N M n}
    (hr : ∀ y z, (R y z).length ≤ Lr) (hb : ∀ w j, (base w j).length ≤ Lb)
    (u : Fin (2 * M)) (j : Fin n) :
    (stepDoublePosDNFRel base R u j).length ≤ n * Lr * Lb :=
  composePosDNFRel_length_le hr (fun z y => hb (pairTwoN n (splitDouble M u).1 z) y)
    (splitDouble M u).2 j

/-- `Res(k)` totality step for `stepDoublePosDNFRel base R`. -/
def stepDoublePosDNFRel_totality_resK {N M n k Wr Wb Lr Lb : Nat} {cnf : CNF N}
    (b : ResKBuilder k cnf)
    (base : PosDNFRel N (2 * n) n) (R : PosDNFRel N M n)
    (u : Fin (2 * M)) (idxR : Nat) (idxBase : Fin n → Nat)
    (hW : Wr + Wb ≤ k)
    (hR_w : ∀ z, ∀ t ∈ R (splitDouble M u).2 z, t.length ≤ Wr)
    (hR_len : ∀ z, (R (splitDouble M u).2 z).length ≤ Lr)
    (hb_w : ∀ w j, ∀ s ∈ base w j, s.length ≤ Wb)
    (hb_len : ∀ w j, (base w j).length ≤ Lb)
    (h1 : b.derived[idxR]? = some (posDNFRelTotResK R (splitDouble M u).2))
    (h2 : ∀ z : Fin n,
      b.derived[idxBase z]? = some (posDNFRelTotResK base (pairTwoN n (splitDouble M u).1 z))) :
    ResKExt b (posDNFRelTotResK (stepDoublePosDNFRel base R) u)
      (n * Lr * (n * Lb + 2) + 1)
      ((n * Lr * (n * Lb + 2) + 1) *
        (2 * ((n + 1) * (n * Lr + 1) * (n * Lb + 1)) * (Wr + Wb + 1) + 4)) :=
  let bit := (splitDouble M u).1
  let y := (splitDouble M u).2
  let base_b : PosDNFRel N n n := fun z j => base (pairTwoN n bit z) j
  have hb_tot_len : ∀ z : Fin n, ((List.finRange n).flatMap (base_b z)).length ≤ n * Lb := by
    intro z
    refine Nat.le_trans (wphp_flatMap_length_le_of (List.finRange n) (base_b z) Lb fun j _ =>
      hb_len (pairTwoN n bit z) j) ?_
    rw [List.length_finRange]
  composePosDNFRel_totality_resK b R base_b y idxR idxBase hW hR_w hR_len
    (fun z j s hs => hb_w (pairTwoN n bit z) j s hs) hb_tot_len h1 h2

/-- `Res(k)` injectivity step for `stepDoublePosDNFRel base R`. -/
def stepDoublePosDNFRel_injectivity_resK {N M n k Wr Wb : Nat} {cnf : CNF N}
    (hk : 1 ≤ k) (b : ResKBuilder k cnf)
    (base : PosDNFRel N (2 * n) n) (R : PosDNFRel N M n)
    {u₁ u₂ : Fin (2 * M)} (hne : u₁ ≠ u₂) (j : Fin n)
    (hR_w : ∀ y z, ∀ t ∈ R y z, t.length ≤ Wr)
    (hb_w : ∀ w j', ∀ s ∈ base w j', s.length ≤ Wb)
    (hinjR : ∀ {y₁ y₂ : Fin M}, y₁ ≠ y₂ → ∀ (z : Fin n), ∀ t₁ ∈ R y₁ z, ∀ t₂ ∈ R y₂ z,
      { idx : Nat // b.derived[idx]? = some (posDNFInjClause t₁ t₂) })
    (hinjBase : ∀ {w₁ w₂ : Fin (2 * n)}, w₁ ≠ w₂ → ∀ s₁ ∈ base w₁ j, ∀ s₂ ∈ base w₂ j,
      { idx : Nat // b.derived[idx]? = some (posDNFInjClause s₁ s₂) })
    {t₁' t₂' : PosConj N}
    (ht₁' : t₁' ∈ stepDoublePosDNFRel base R u₁ j)
    (ht₂' : t₂' ∈ stepDoublePosDNFRel base R u₂ j) :
    ResKExt b (posDNFInjClause t₁' t₂') 1 (4 * (Wr + Wb) + 1) :=
  let p₁ := splitDouble M u₁
  let p₂ := splitDouble M u₂
  let base₁ : PosDNFRel N n n := fun z y => base (pairTwoN n p₁.1 z) y
  let base₂ : PosDNFRel N n n := fun z y => base (pairTwoN n p₂.1 z) y
  let w₁ := extractComposeWitness R base₁ p₁.2 j ht₁'
  let w₂ := extractComposeWitness R base₂ p₂.2 j ht₂'
  let target := posDNFInjClause t₁' t₂'
  have hsym : dnfSize target ≤ 4 * (Wr + Wb) + 1 := by
    dsimp only [target]
    rw [dnfSize_posDNFInjClause]
    have h1 := stepDoublePosDNFRel_width_le hb_w hR_w u₁ j ht₁'
    have h2 := stepDoublePosDNFRel_width_le hb_w hR_w u₂ j ht₂'
    omega
  if hpair : p₁.1 = p₂.1 ∧ w₁.1 = w₂.1 then
    have hyne : p₁.2 ≠ p₂.2 := fun hy => hne (splitDouble_inj (Prod.ext hpair.1 hy))
    let hmem2 : w₂.2.1.1 ∈ R p₂.2 w₁.1 := by rw [hpair.2]; exact w₂.2.2.1
    let wit := hinjR hyne w₁.1 w₁.2.1.1 w₁.2.2.1 w₂.2.1.1 hmem2
    let st : ResKStep N := .weaken wit.1 target
    have hsv : st.isValid k cnf b.derived = true := by
      dsimp only [st, ResKStep.isValid]
      rw [wit.2]
      simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
      refine ⟨isKDNF_posDNFInjClause hk t₁' t₂', fun s hs => ⟨s, ?_, termSubBool_self_eq_true s⟩⟩
      dsimp only [posDNFInjClause] at hs
      rcases List.mem_append.mp hs with hs1 | hs2
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs1
        dsimp only [target, posDNFInjClause]
        refine List.mem_append_left _ (List.mem_map_of_mem ?_)
        rw [w₁.2.2.2.2]; exact List.mem_append_left _ hx
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs2
        dsimp only [target, posDNFInjClause]
        refine List.mem_append_right _ (List.mem_map_of_mem ?_)
        rw [w₂.2.2.2.2]; exact List.mem_append_left _ hx
    (ResKExt.ofPush b st hsv).relax (Nat.le_refl 1) hsym
  else
    have hwne : pairTwoN n p₁.1 w₁.1 ≠ pairTwoN n p₂.1 w₂.1 := fun heq =>
      hpair (pairTwoN_inj heq)
    let wit := hinjBase hwne w₁.2.1.2 w₁.2.2.2.1 w₂.2.1.2 w₂.2.2.2.1
    let st : ResKStep N := .weaken wit.1 target
    have hsv : st.isValid k cnf b.derived = true := by
      dsimp only [st, ResKStep.isValid]
      rw [wit.2]
      simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
      refine ⟨isKDNF_posDNFInjClause hk t₁' t₂', fun s hs => ⟨s, ?_, termSubBool_self_eq_true s⟩⟩
      dsimp only [posDNFInjClause] at hs
      rcases List.mem_append.mp hs with hs1 | hs2
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs1
        dsimp only [target, posDNFInjClause]
        refine List.mem_append_left _ (List.mem_map_of_mem ?_)
        rw [w₁.2.2.2.2]; exact List.mem_append_right _ hx
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs2
        dsimp only [target, posDNFInjClause]
        refine List.mem_append_right _ (List.mem_map_of_mem ?_)
        rw [w₂.2.2.2.2]; exact List.mem_append_right _ hx
    (ResKExt.ofPush b st hsv).relax (Nat.le_refl 1) hsym

/-- Semantic evaluation of `posConjToAC02 t`: true iff every variable in `t` evaluates to `true`. -/
theorem posConjToAC02_eval {N : Nat} (a : Assignment N) (t : PosConj N) :
    (posConjToAC02 t).eval a = true ↔ ∀ v ∈ t, a v = true := by
  dsimp only [posConjToAC02, AC02Formula.eval]
  induction t with
  | nil => simp [AC02Formula.eval.evalAnd]
  | cons x xs ih =>
      rw [List.map_cons]
      dsimp only [AC02Formula.eval.evalAnd, AC02Formula.eval]
      rw [Bool.and_eq_true, ih]
      constructor
      · intro ⟨hx, hxs⟩ v hv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact hx
        · exact hxs v hv'
      · intro h
        exact ⟨h x List.mem_cons_self, fun v hv => h v (List.mem_cons_of_mem x hv)⟩

/-- Semantic evaluation of `posDNFToAC02 ts`: true iff some conjunction in `ts` holds. -/
theorem posDNFToAC02_eval {N : Nat} (a : Assignment N) (ts : PosDNF N) :
    (posDNFToAC02 ts).eval a = true ↔ ∃ t ∈ ts, ∀ v ∈ t, a v = true := by
  dsimp only [posDNFToAC02, AC02Formula.eval]
  induction ts with
  | nil => simp [AC02Formula.eval.evalOr]
  | cons t ts ih =>
      rw [List.map_cons]
      dsimp only [AC02Formula.eval.evalOr]
      rw [Bool.or_eq_true, posConjToAC02_eval, ih]
      constructor
      · intro h
        rcases h with ht | ⟨t', ht', hsat⟩
        · exact ⟨t, List.mem_cons_self, ht⟩
        · exact ⟨t', List.mem_cons_of_mem t ht', hsat⟩
      · rintro ⟨t', ht', hsat⟩
        rcases List.mem_cons.mp ht' with rfl | ht''
        · exact Or.inl hsat
        · exact Or.inr ⟨t', ht'', hsat⟩

/-- Semantic evaluation of `PosDNFRel.toSubst`: substitutes `wphpVar M n i j ↦ R.toAC0Rel i j`. -/
@[simp] theorem posDNFRel_toSubst_wphpVar {N M n : Nat} (hn : 0 < n) (R : PosDNFRel N M n)
    (i : Fin M) (j : Fin n) :
    R.toSubst hn (wphpVar M n i j) = R.toAC0Rel i j := by
  dsimp only [PosDNFRel.toSubst]
  rw [decodeWphpPigeon_wphpVar, decodeWphpHole_wphpVar]

end PNP.WeakPigeonholeComposition
