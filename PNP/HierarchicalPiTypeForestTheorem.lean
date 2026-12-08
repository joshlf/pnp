/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Relation
import PNP.DepthBoundedPiCalculusCore

/-!
# Hierarchical `π`-Calculus Type-Forest Depth-Boundedness & Strict Separation

This module formalizes the type-forest theory of hierarchical `π`-calculus processes from
Emanuele D'Osualdo and C.-H. Luke Ong, *On Hierarchical Communication Topologies in the
`π`-Calculus*, *ESOP* 2016, LNCS 9632, pp. 149–175, `doi:10.1007/978-3-662-49498-1_7`,
discharging the open external specification in `facebookresearch/atlas-lean`
(`WantedExt/ComputerScience/HierarchicalPiTermsWanted.lean`, line 339, `Hierarchical.depthBounded`)
and establishing the strict inclusion `Hierarchical ⊊ DepthBounded`:

1. **Finite Type Forests, `𝒯`-Compatibility, & `Hierarchical.depthBounded` (D'Osualdo & Ong 2016,
   Definitions 6–7 & Theorem 3):**
   - `Hierarchy T` (acyclic parent forest), strict ancestor order `Hierarchy.Lt`, increasing
     restriction paths `Proc.IncreasingFrom`, `TCompatible`, `ConsistentAnnotation`,
     `ConsistentAnnotation.Step`, `Hierarchical`, and reachability-scoped `ReachHierarchical`.
   - `Proc.IncreasingFrom.nestNu_le_descCount` and `TCompatible.depth_le_card`: every
     `𝒯`-compatible annotated term over a finite type forest `T` has congruence-invariant depth at
     most `Fintype.card T`.
   - `Hierarchical.depthBounded` (exact discharge of `HierarchicalPiTermsWanted.lean#L339`) and
     `ReachHierarchical.depthBounded`, together with tight depth-`k` realizations
     `exactDepthTerm_reachHierarchical` for every `k : ℕ`.
2. **Star Pigeonhole Lemma (`tCompatible_star_forces_child`):**
   - Using `Cong.activeGraphEquiv` and `Proc.activeEdges_cooccur_encloses` from
     `PNP.DepthBoundedPiCalculusCore`, if a `𝒯`-compatible annotated process over finite `T` has an
     active restriction `u` adjacent to `Fintype.card T` pairwise distinct active restrictions
     `v_0, ..., v_{N-1}`, then at least one `v_j` carries a strictly deeper forest type
     `H.Lt (P.nuLabel u) (P.nuLabel v_j)`.
3. **Depth-`2` Non-Hierarchical Witness & Strict Separation (`hierarchical_ssubset_depthBounded`,
   D'Osualdo & Ong 2016, Theorem 4):**
   - Explicit finite `π`-term `nonHierProc : Term` generating dynamically reconfigured star hubs
     whose spokes detach via handshake and promote to independent hubs while carrying unary
     `d`-channel counters.
   - `nonHierProc_isKDepthBounded`: `nonHierProc` is `2`-depth-bounded (hence `DepthBounded`),
     proved via a structural-congruence-invariant star-forest invariant `StarValid` and two-pass
     prenex scope push-in normalization.
   - `nonHierProc_not_reachHierarchical` and `nonHierProc_not_hierarchical`: `nonHierProc` is NOT
     hierarchical (neither under reachability-scoped nor global consistent annotations), proved via
     reduction-monotone `d`-counter label tracking and iterated Star Pigeonhole yielding an
     infinite strictly increasing `H.Lt`-chain in any putative finite forest `T`.
   - `hierarchical_ssubset_depthBounded` and `reachHierarchical_ssubset_depthBounded`: strict
     separation `Hierarchical ⊊ DepthBounded` and `ReachHierarchical ⊊ DepthBounded`.
-/

set_option autoImplicit false

universe u v

namespace PNP.HierarchicalPiTypeForest

open Relation
open PNP.DepthBoundedPiCalculusCore

/-! ## Section 1: Finite Type Forests, `𝒯`-Compatibility, & `Hierarchical.depthBounded` -/

/-- A forest of base types `T`, specified by a parent pointer `parent : T → Option T` with no
cycles (`D'Osualdo & Ong 2016`, Definition 6). -/
structure Hierarchy (T : Type u) where
  -- The parent of a base type, or `none` for a root.
  parent : T → Option T
  -- The parent relation has no cycles.
  acyclic : ∀ t, ¬ TransGen (fun s t => parent t = some s) t t

/-- The strict ancestor order `<` of a forest of base types: `H.Lt s t` when `s` lies strictly
above `t`. -/
def Hierarchy.Lt {T : Type u} (H : Hierarchy T) (s t : T) : Prop :=
  TransGen (fun s t => H.parent t = some s) s t

/-- Direct parent edge implies `Hierarchy.Lt`. -/
theorem Hierarchy.Lt.of_parent {T : Type u} {H : Hierarchy T} {s t : T}
    (h : H.parent t = some s) : H.Lt s t :=
  TransGen.single h

/-- `Hierarchy.Lt` is transitive. -/
theorem Hierarchy.Lt.trans {T : Type u} {H : Hierarchy T} {r s t : T}
    (h₁ : H.Lt r s) (h₂ : H.Lt s t) : H.Lt r t :=
  TransGen.trans h₁ h₂

/-- `Hierarchy.Lt` is irreflexive. -/
theorem Hierarchy.Lt.irrefl {T : Type u} {H : Hierarchy T} (t : T) : ¬ H.Lt t t :=
  H.acyclic t

/-- `Hierarchy.Lt` is asymmetric. -/
theorem Hierarchy.Lt.asymm {T : Type u} {H : Hierarchy T} {s t : T}
    (h : H.Lt s t) : ¬ H.Lt t s :=
  fun h' => Hierarchy.Lt.irrefl s (h.trans h')

/-- Distinctness from `Hierarchy.Lt`. -/
theorem Hierarchy.Lt.ne {T : Type u} {H : Hierarchy T} {s t : T}
    (h : H.Lt s t) : s ≠ t :=
  fun heq => Hierarchy.Lt.irrefl t (heq ▸ h)

/-- Ancestors of any node in a forest are linearly ordered under `Hierarchy.Lt`. -/
theorem Hierarchy.Lt.linear_ancestors {T : Type u} {H : Hierarchy T} {u v w : T}
    (hu : H.Lt u w) (hv : H.Lt v w) : u = v ∨ H.Lt u v ∨ H.Lt v u := by
  induction hu with
  | single hp =>
    cases hv with
    | single hp' =>
      rw [hp] at hp'
      exact Or.inl (Option.some.inj hp')
    | tail hv' hp' =>
      rw [hp] at hp'
      exact Or.inr (Or.inr ((Option.some.inj hp').symm ▸ hv'))
  | tail hu' hp ih =>
    cases hv with
    | single hp' =>
      rw [hp] at hp'
      exact Or.inr (Or.inl ((Option.some.inj hp') ▸ hu'))
    | tail hv' hp' =>
      rw [hp] at hp'
      exact ih ((Option.some.inj hp') ▸ hv')

/-- **Increasing nested restrictions:** along every path of the forest representation of `P`, the
labels of nested active restrictions strictly increase for `lt`, and each one is `lt`-greater than
the optional label `b` of the enclosing active restriction. -/
def _root_.PNP.DepthBoundedPiCalculusCore.Proc.IncreasingFrom {T : Type u}
    (lt : T → T → Prop) : Option T → Proc T → Prop
  | _, .nil => True
  | b, .nu t P => (∀ s ∈ b, lt s t) ∧ P.IncreasingFrom lt (some t)
  | b, .par P Q => P.IncreasingFrom lt b ∧ Q.IncreasingFrom lt b
  | _, .choice _ => True
  | _, .repl _ => True

/-- **`𝒯`-compatibility (`D'Osualdo & Ong 2016`, Definition 6):** some term congruent to `P` has
strictly increasing labels along every path of nested active restrictions. -/
def TCompatible {T : Type u} (H : Hierarchy T) (P : Proc T) : Prop :=
  ∃ P' : Proc T, Cong P P' ∧ P'.IncreasingFrom H.Lt none

/-- `TCompatible` is closed under structural congruence. -/
theorem TCompatible.of_cong {T : Type u} {H : Hierarchy T} {P Q : Proc T}
    (hcong : Cong P Q) (hcomp : TCompatible H Q) : TCompatible H P :=
  let ⟨R, hQR, hinc⟩ := hcomp
  ⟨R, hcong.trans hQR, hinc⟩

/-- **Consistent annotations (`D'Osualdo & Ong 2016`, Section 3):** a choice function that, given an
annotation `A` of a term and a reduction of its erasure to `Q`, returns an annotation of `Q` to
which `A` reduces. -/
structure ConsistentAnnotation (T : Type u) where
  -- The annotated target chosen for a reduction of the erasure.
  next : (A : Proc T) → (Q : Term) → Reduces A.erase Q → Proc T
  -- The chosen target is an annotation of the plain target.
  erase_next : ∀ A Q h, (next A Q h).erase = Q
  -- The annotated term reduces to the chosen target.
  reduces_next : ∀ A Q h, Reduces A (next A Q h)

/-- The transition relation of the annotated system lifted along a consistent annotation. -/
def ConsistentAnnotation.Step {T : Type u} (c : ConsistentAnnotation T) (A B : Proc T) : Prop :=
  ∃ (Q : Term) (h : Reduces A.erase Q), B = c.next A Q h

/-- **Hierarchical terms (`D'Osualdo & Ong 2016`, Definition 7):** there exist a finite forest `𝒯`
of base types, an annotation `A₀` of `P`, and a consistent annotation of the semantics such that
every annotated term reachable from `A₀` is `𝒯`-compatible. -/
def Hierarchical (P : Term) : Prop :=
  ∃ (T : Type) (_ : Finite T) (H : Hierarchy T) (A₀ : Proc T) (c : ConsistentAnnotation T),
    A₀.erase = P ∧ ∀ B, ReflTransGen c.Step A₀ B → TCompatible H B

/-- **Reachability-scoped hierarchical terms (`D'Osualdo & Ong 2016`, Definition 7):** there exist a
finite forest `𝒯` of base types, an initial annotation `A₀` of `P`, and a set `R` of annotated
states containing `A₀` that is closed under lifting plain reductions of erasures and consists
entirely of `𝒯`-compatible processes. -/
def ReachHierarchical (P : Term) : Prop :=
  ∃ (T : Type) (_ : Finite T) (H : Hierarchy T) (A₀ : Proc T) (R : Proc T → Prop),
    A₀.erase = P ∧ R A₀ ∧
    (∀ A, R A → TCompatible H A) ∧
    (∀ A Q, R A → Reduces A.erase Q → ∃ B, R B ∧ B.erase = Q ∧ Reduces A B)

/-- Every `Hierarchical` term is `ReachHierarchical`. -/
theorem Hierarchical.toReachHierarchical {P : Term} (h : Hierarchical P) :
    ReachHierarchical P := by
  obtain ⟨T, hfin, H, A₀, c, h0, hcompat⟩ := h
  refine ⟨T, hfin, H, A₀, ReflTransGen c.Step A₀, h0, .refl, hcompat, fun A Q hRA hred => ?_⟩
  exact ⟨c.next A Q hred, hRA.tail ⟨Q, hred, rfl⟩, c.erase_next A Q hred, c.reduces_next A Q hred⟩

/-- Strict descendant count strictly below optional forest bound `b` (or `Fintype.card T` when
`b = none`). -/
noncomputable def strictDescCount {T : Type} [Fintype T] (H : Hierarchy T) (b : Option T) : ℕ := by
  classical
  exact match b with
    | none => Fintype.card T
    | some s => (Finset.univ.filter (fun u : T => H.Lt s u)).card

/-- Advancing along an `H.Lt`-increasing step strictly decreases `strictDescCount`. -/
theorem strictDescCount_lt_of_bound {T : Type} [Fintype T] (H : Hierarchy T)
    {b : Option T} {t : T} (hb : ∀ s ∈ b, H.Lt s t) :
    strictDescCount H (some t) < strictDescCount H b := by
  classical
  cases b with
  | none =>
    simp only [strictDescCount]
    have hsub : Finset.univ.filter (fun u : T => H.Lt t u) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
      exact ⟨t, Finset.mem_univ t, fun ht => Hierarchy.Lt.irrefl t (Finset.mem_filter.mp ht).2⟩
    simpa [Finset.card_univ] using Finset.card_lt_card hsub
  | some s =>
    have hst : H.Lt s t := hb s rfl
    simp only [strictDescCount]
    have hsub : Finset.univ.filter (fun u : T => H.Lt t u) ⊂
        Finset.univ.filter (fun u : T => H.Lt s u) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hst⟩,
          fun ht => Hierarchy.Lt.irrefl t (Finset.mem_filter.mp ht).2⟩
      · intro u hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hst.trans (Finset.mem_filter.mp hu).2⟩
    exact Finset.card_lt_card hsub

/-- **Nesting-Depth Forest Bound (`Proc.IncreasingFrom.nestNu_le_descCount`):** every
`H.Lt`-increasing process from bound `b` has `nestNu ≤ strictDescCount H b`. -/
theorem Proc.IncreasingFrom.nestNu_le_descCount {T : Type} [Fintype T] {H : Hierarchy T} :
    {b : Option T} → {P : Proc T} → P.IncreasingFrom H.Lt b →
    P.nestNu ≤ strictDescCount H b
  | _, .nil, _ => Nat.zero_le _
  | _, .choice _, _ => Nat.zero_le _
  | _, .repl _, _ => Nat.zero_le _
  | _, .nu _ P, ⟨hb, hP⟩ => by
    have h1 := Proc.IncreasingFrom.nestNu_le_descCount hP
    have h2 := strictDescCount_lt_of_bound H hb
    simp only [Proc.nestNu]
    omega
  | _, .par P Q, ⟨hP, hQ⟩ =>
    max_le (Proc.IncreasingFrom.nestNu_le_descCount hP)
      (Proc.IncreasingFrom.nestNu_le_descCount hQ)

/-- Every `𝒯`-compatible annotated term over a finite type forest `T` has congruence-invariant
erasure depth at most `Fintype.card T`. -/
theorem TCompatible.depth_le_card {T : Type} [Fintype T] {H : Hierarchy T} {P : Proc T}
    (h : TCompatible H P) : P.erase.depth ≤ Fintype.card T := by
  obtain ⟨P', hcong, hinc⟩ := h
  have h1 : P.erase.depth ≤ P'.erase.nestNu := Term.depth_le_of_cong hcong.erase
  have h2 : P'.erase.nestNu = P'.nestNu := Proc.nestNu_erase P'
  have h3 : P'.nestNu ≤ Fintype.card T := Proc.IncreasingFrom.nestNu_le_descCount hinc
  omega

/-- Every plain reduction sequence from `A₀.erase` lifts along a `ConsistentAnnotation` to an
annotated `c.Step` sequence ending at an annotation of the same plain term. -/
theorem ConsistentAnnotation.lift_reach {T : Type u} (c : ConsistentAnnotation T)
    {A₀ : Proc T} {P Q : Term} (h0 : A₀.erase = P) (hreach : ReflTransGen Reduces P Q) :
    ∃ B : Proc T, ReflTransGen c.Step A₀ B ∧ B.erase = Q := by
  induction hreach with
  | refl => exact ⟨A₀, .refl, h0⟩
  | tail _ hstep ih =>
    obtain ⟨B, hB, hBerase⟩ := ih
    have hred : Reduces B.erase _ := hBerase.symm ▸ hstep
    exact ⟨c.next B _ hred, hB.tail ⟨_, hred, rfl⟩, c.erase_next B _ hred⟩

/-- **Reachability-Scoped Type-Forest Depth-Boundedness (`ReachHierarchical.depthBounded`):**
Every reachability-scoped hierarchical `π`-term is depth-bounded by `Fintype.card T`. -/
theorem ReachHierarchical.depthBounded {P : Term} (h : ReachHierarchical P) : DepthBounded P := by
  obtain ⟨T, hfin, H, A₀, R, h0, hRA₀, hcompat, hstep⟩ := h
  have : Fintype T := Fintype.ofFinite T
  refine ⟨Fintype.card T, fun Q hreach => ?_⟩
  have hlift : ∃ B : Proc T, R B ∧ B.erase = Q := by
    induction hreach with
    | refl => exact ⟨A₀, hRA₀, h0⟩
    | tail _ hr ih =>
      obtain ⟨B, hRB, hBerase⟩ := ih
      obtain ⟨B', hRB', hB'e, _⟩ := hstep B _ hRB (hBerase.symm ▸ hr)
      exact ⟨B', hRB', hB'e⟩
  obtain ⟨B, hRB, hBerase⟩ := hlift
  rw [← hBerase]
  exact (hcompat B hRB).depth_le_card

/-- **Flagship Theorem 1 (`Hierarchical.depthBounded`, D'Osualdo & Ong 2016, Theorem 3):**
Every hierarchical `π`-term is depth-bounded. This directly discharges the open external
specification in `facebookresearch/atlas-lean`
(`WantedExt/ComputerScience/HierarchicalPiTermsWanted.lean`, line 339). -/
theorem Hierarchical.depthBounded {P : Term} (h : Hierarchical P) : DepthBounded P :=
  h.toReachHierarchical.depthBounded

/-- Linear chain forest on `Fin k` where `0` is the root and `parent (i + 1) = some i`. -/
def chainHierarchy (k : ℕ) : Hierarchy (Fin k) where
  parent i :=
    if h : i.1 = 0 then none
    else some ⟨i.1 - 1, by omega⟩
  acyclic t hcy := by
    have hlt : ∀ {a b : Fin k},
        TransGen (fun s t : Fin k =>
          (if h : t.1 = 0 then (none : Option (Fin k)) else some ⟨t.1 - 1, by omega⟩) = some s)
          a b → a.1 < b.1 := by
      intro a b hab
      induction hab with
      | single hp =>
        split at hp
        · cases hp
        · have hv := congrArg Fin.val (Option.some.inj hp)
          dsimp only at hv
          omega
      | tail _ hp ih =>
        split at hp
        · cases hp
        · have hv := congrArg Fin.val (Option.some.inj hp)
          dsimp only at hv
          omega
    exact Nat.lt_irrefl t.1 (hlt hcy)

/-- Strict inequality in `Fin k` implies `(chainHierarchy k).Lt`. -/
theorem chainHierarchy_lt_of_lt {k : ℕ} {a b : Fin k} (h : a.1 < b.1) :
    (chainHierarchy k).Lt a b := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h
  induction d generalizing b with
  | zero =>
    have hb0 : b.1 ≠ 0 := by omega
    refine Hierarchy.Lt.of_parent ?_
    simp only [chainHierarchy, hb0, ↓reduceDIte]
    exact congrArg some (Fin.ext (by dsimp only; omega))
  | succ m ih =>
    have hb0 : b.1 ≠ 0 := by omega
    let prev : Fin k := ⟨b.1 - 1, by omega⟩
    have hprev : (chainHierarchy k).Lt a prev :=
      ih (by dsimp only [prev]; omega) (by dsimp only [prev]; omega)
    have hstep : (chainHierarchy k).Lt prev b := by
      refine Hierarchy.Lt.of_parent ?_
      simp only [chainHierarchy, hb0, ↓reduceDIte]
      rfl
    exact hprev.trans hstep

/-- `allVarsOutChain n` lifted into `Proc T` for any type `T` (contains no `nu` binders). -/
def allVarsOutChainT {T : Type u} : ℕ → Proc T
  | 0 => .nil
  | n + 1 => .choice (.prefix (.out (.var n) (.var n)) (allVarsOutChainT n))

/-- Erasing `allVarsOutChainT n` recovers `allVarsOutChain n`. -/
theorem allVarsOutChainT_erase {T : Type u} (n : ℕ) :
    (allVarsOutChainT (T := T) n).erase = allVarsOutChain n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change Proc.choice (.prefix (.out (.var m) (.var m)) (allVarsOutChainT (T := T) m).erase) = _
    rw [ih]; rfl

/-- Wrap a `Proc (Fin k)` in `m` nested restrictions labeled `k - m, k - m + 1, ..., k - 1`
(outermost to innermost). -/
def wrapChainNu (k : ℕ) : (m : ℕ) → m ≤ k → Proc (Fin k) → Proc (Fin k)
  | 0, _, P => P
  | m + 1, hm, P =>
      .nu ⟨k - (m + 1), by omega⟩ (wrapChainNu k m (by omega) P)

/-- Erasing `wrapChainNu k m hm P` gives `wrapNu m P.erase`. -/
theorem wrapChainNu_erase (k m : ℕ) (hm : m ≤ k) (P : Proc (Fin k)) :
    (wrapChainNu k m hm P).erase = wrapNu m P.erase := by
  induction m with
  | zero => rfl
  | succ m' ih =>
    simp only [wrapChainNu, wrapNu, Proc.erase, Proc.relabel]
    exact congrArg (Proc.nu ()) (ih (by omega))

/-- `wrapChainNu k m hm (allVarsOutChainT n)` is `(chainHierarchy k).Lt`-increasing from any bound
strictly below `k - m`. -/
theorem wrapChainNu_increasingFrom (k m n : ℕ) (hm : m ≤ k) (b : Option (Fin k))
    (hb : ∀ s ∈ b, s.1 < k - m) :
    (wrapChainNu k m hm (allVarsOutChainT n)).IncreasingFrom (chainHierarchy k).Lt b := by
  induction m generalizing b with
  | zero =>
    cases n <;> simp [wrapChainNu, allVarsOutChainT, Proc.IncreasingFrom]
  | succ m' ih =>
    refine ⟨fun s hs => chainHierarchy_lt_of_lt (hb s hs), ?_⟩
    exact ih (by omega) (some ⟨k - (m' + 1), by omega⟩) (fun s hs => by
      have hEq : s = ⟨k - (m' + 1), by omega⟩ := Option.some.inj hs.symm
      rw [hEq]; dsimp only; omega)

/-- **Forest-Size Sharpness (`exactDepthTerm_reachHierarchical`):** for every `k : ℕ`,
`exactDepthTerm k` is `ReachHierarchical` (realized by the `k`-node chain forest `Fin k`),
achieving exact congruence-invariant depth `k` and proving tightness of the `Fintype.card T` bound
in `ReachHierarchical.depthBounded`. -/
theorem exactDepthTerm_reachHierarchical (k : ℕ) :
    ReachHierarchical (exactDepthTerm k) ∧ (exactDepthTerm k).depth = k := by
  refine ⟨?_, depth_exactDepthTerm k⟩
  let A₀ : Proc (Fin k) := wrapChainNu k k (le_refl k) (allVarsOutChainT k)
  have h0 : A₀.erase = exactDepthTerm k := by
    rw [wrapChainNu_erase, allVarsOutChainT_erase]; rfl
  have hinc : A₀.IncreasingFrom (chainHierarchy k).Lt none :=
    wrapChainNu_increasingFrom k k k (le_refl k) none (fun _ h => by cases h)
  have hdead : ∀ Q, ¬ Reduces (exactDepthTerm k) Q := fun Q =>
    not_reduces_of_onlyActiveOutputs (exactDepthTerm_onlyActiveOutputs k)
  refine ⟨Fin k, inferInstance, chainHierarchy k, A₀, (· = A₀), h0, rfl, ?_, ?_⟩
  · intro A hA
    subst hA
    exact ⟨A₀, .refl A₀, hinc⟩
  · intro A Q hA hred
    subst hA
    exact False.elim (hdead Q (h0 ▸ hred))

/-- `exactDepthTerm 0 = .nil` is `Hierarchical` over the 1-element forest `Unit`. -/
theorem hierarchical_nil : Hierarchical (.nil : Term) := by
  have her : ∀ P : Term, P.erase = P := fun P => by
    change P.relabel (fun _ : Unit => ()) = P
    have hfun : (fun _ : Unit => ()) = id := by funext x; cases x; rfl
    rw [hfun, Proc.relabel_id]
  let H : Hierarchy Unit := ⟨fun _ => none, fun _ h => by cases h with
    | single hp => cases hp
    | tail _ hp => cases hp⟩
  let c : ConsistentAnnotation Unit :=
    ⟨fun _ Q _ => Q, fun _ Q _ => her Q, fun A Q h => by rwa [her A] at h⟩
  refine ⟨Unit, inferInstance, H, .nil, c, rfl, fun B hB => ?_⟩
  have hnil : B = .nil := by
    induction hB with
    | refl => rfl
    | tail _ hstep ih =>
      subst ih
      obtain ⟨Q, hred, _⟩ := hstep
      exact False.elim (not_reduces_of_onlyActiveOutputs (P := .nil) (Q := Q) rfl hred)
  subst hnil
  exact ⟨.nil, .refl .nil, trivial⟩

/-! ## Section 2: Star Pigeonhole Lemma for `𝒯`-Compatible Processes -/

private theorem Proc.IncreasingFrom.bound_lt_nuLabel {T : Type u} {H : Hierarchy T} :
    {b : Option T} → (P : Proc T) → P.IncreasingFrom H.Lt b →
    (u : P.NuPos) → ∀ s ∈ b, H.Lt s (P.nuLabel u)
  | _, .nil, _, u, _, _ => Empty.elim u
  | _, .choice _, _, u, _, _ => Empty.elim u
  | _, .repl _, _, u, _, _ => Empty.elim u
  | _, .nu _ _, ⟨hb, _⟩, .inl (), s, hs => hb s hs
  | _, .nu t P, ⟨hb, hP⟩, .inr u', s, hs =>
    (hb s hs).trans (Proc.IncreasingFrom.bound_lt_nuLabel P hP u' t rfl)
  | _, .par P _, ⟨hP, _⟩, .inl u', s, hs =>
    Proc.IncreasingFrom.bound_lt_nuLabel P hP u' s hs
  | _, .par _ Q, ⟨_, hQ⟩, .inr v', s, hs =>
    Proc.IncreasingFrom.bound_lt_nuLabel Q hQ v' s hs

/-- Along any `H.Lt`-increasing process, syntactic enclosure `nuEncloses u v` implies strict forest
ordering `H.Lt (P.nuLabel u) (P.nuLabel v)`. -/
theorem Proc.IncreasingFrom.encloses_lt {T : Type u} {H : Hierarchy T} :
    {b : Option T} → (P : Proc T) → P.IncreasingFrom H.Lt b →
    {u v : P.NuPos} → P.nuEncloses u v → H.Lt (P.nuLabel u) (P.nuLabel v)
  | _, .nil, _, u, _, _ => Empty.elim u
  | _, .choice _, _, u, _, _ => Empty.elim u
  | _, .repl _, _, u, _, _ => Empty.elim u
  | _, .nu _ _, _, .inl (), .inl (), h => False.elim h
  | _, .nu t P, ⟨_, hP⟩, .inl (), .inr v', _ =>
    Proc.IncreasingFrom.bound_lt_nuLabel P hP v' t rfl
  | _, .nu _ _, _, .inr _, .inl (), h => False.elim h
  | _, .nu _ P, ⟨_, hP⟩, .inr _, .inr _, h =>
    Proc.IncreasingFrom.encloses_lt P hP h
  | _, .par P _, ⟨hP, _⟩, .inl _, .inl _, h =>
    Proc.IncreasingFrom.encloses_lt P hP h
  | _, .par _ _, _, .inl _, .inr _, h => False.elim h
  | _, .par _ _, _, .inr _, .inl _, h => False.elim h
  | _, .par _ Q, ⟨_, hQ⟩, .inr _, .inr _, h =>
    Proc.IncreasingFrom.encloses_lt Q hQ h

/-- **Star Pigeonhole Lemma (`tCompatible_star_forces_child`):**
If `P : Proc T` is `𝒯`-compatible over a finite forest `H : Hierarchy T`, and an active restriction
`u : P.NuPos` is adjacent in `P.NuAdj` to `Fintype.card T` pairwise distinct active restrictions
`spokes : Fin (Fintype.card T) → P.NuPos`, then at least one spoke `spokes j` carries a strictly
deeper type `H.Lt (P.nuLabel u) (P.nuLabel (spokes j))`. -/
theorem tCompatible_star_forces_child {T : Type} [Fintype T] {H : Hierarchy T} {P : Proc T}
    (hcomp : TCompatible H P) (u : P.NuPos)
    (spokes : Fin (Fintype.card T) → P.NuPos)
    (hinj : Function.Injective spokes)
    (hadj : ∀ i : Fin (Fintype.card T), P.NuAdj u (spokes i)) :
    ∃ j : Fin (Fintype.card T), H.Lt (P.nuLabel u) (P.nuLabel (spokes j)) := by
  classical
  by_cases hcard0 : Fintype.card T = 0
  · exfalso
    have : IsEmpty T := Fintype.card_eq_zero_iff.mp hcard0
    exact IsEmpty.false (P.nuLabel u)
  obtain ⟨P', hcong, hinc⟩ := hcomp
  obtain ⟨eqv⟩ := hcong.activeGraphEquiv
  have hu_used : P.usedNu u := (hadj ⟨0, Nat.pos_of_ne_zero hcard0⟩).usedNu_left
  let u' : P'.NuPos := (eqv.equiv ⟨u, hu_used⟩).1
  have hu_lab : P'.nuLabel u' = P.nuLabel u := eqv.label_eq ⟨u, hu_used⟩
  let sp' : Fin (Fintype.card T) → P'.NuPos := fun i =>
    (eqv.equiv ⟨spokes i, (hadj i).usedNu_right⟩).1
  have hsp'_lab : ∀ i, P'.nuLabel (sp' i) = P.nuLabel (spokes i) := fun i =>
    eqv.label_eq ⟨spokes i, (hadj i).usedNu_right⟩
  have hsp'_inj : Function.Injective sp' := fun i j hEq =>
    hinj (congrArg Subtype.val (eqv.equiv.injective (Subtype.ext hEq)))
  have hsp'_adj : ∀ i, P'.NuAdj u' (sp' i) := fun i =>
    (eqv.adj_iff ⟨u, hu_used⟩ ⟨spokes i, (hadj i).usedNu_right⟩).mp (hadj i)
  by_contra hno
  push Not at hno
  have hanc : ∀ i : Fin (Fintype.card T), P'.nuEncloses (sp' i) u' := by
    intro i
    obtain ⟨hne, e, he, hu'e, hspe⟩ := hsp'_adj i
    rcases P'.activeEdges_cooccur_encloses he hu'e hspe hne with hdown | hup
    · exfalso
      have hlt : H.Lt (P'.nuLabel u') (P'.nuLabel (sp' i)) :=
        Proc.IncreasingFrom.encloses_lt P' hinc hdown
      rw [hu_lab, hsp'_lab i] at hlt
      exact hno i hlt
    · exact hup
  let f : Fin (Fintype.card T) → {t : T // t ≠ P'.nuLabel u'} := fun i =>
    ⟨P'.nuLabel (sp' i), (Proc.IncreasingFrom.encloses_lt P' hinc (hanc i)).ne⟩
  have hf_inj : Function.Injective f := by
    intro i j hEq
    by_contra hne
    have hspne : sp' i ≠ sp' j := fun h => hne (hsp'_inj h)
    have hlabEq : P'.nuLabel (sp' i) = P'.nuLabel (sp' j) := congrArg Subtype.val hEq
    rcases P'.nuEncloses_linear_ancestors (hanc i) (hanc j) hspne with hij | hji
    · exact (Proc.IncreasingFrom.encloses_lt P' hinc hij).ne hlabEq
    · exact (Proc.IncreasingFrom.encloses_lt P' hinc hji).ne hlabEq.symm
  have hle : Fintype.card (Fin (Fintype.card T)) ≤ Fintype.card {t : T // t ≠ P'.nuLabel u'} :=
    Fintype.card_le_of_injective f hf_inj
  have hsubcard : Fintype.card {t : T // t ≠ P'.nuLabel u'} = Fintype.card T - 1 := by
    rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
  rw [Fintype.card_fin, hsubcard] at hle
  omega


end PNP.HierarchicalPiTypeForest

namespace PNP.DepthBoundedPiCalculusCore

open Relation

/-! ## Section 3: Reduction-Monotone `d`-Counter & Hub-Label Tracking -/

/-- List of top-level prefix guards of a `Choice T`, preserved up to permutation by `ChoiceCong`. -/
def Choice.prefixes {T : Type u} : Choice T → List Prefix
  | .nil => []
  | .prefix π _ => [π]
  | .sum M N => M.prefixes ++ N.prefixes

/-- `ChoiceCong` preserves `Choice.prefixes` up to list permutation. -/
theorem ChoiceCong.prefixes_perm {T : Type u} {M N : Choice T} : ChoiceCong M N →
    M.prefixes.Perm N.prefixes
  | .refl _ => List.Perm.refl _
  | .symm h => (ChoiceCong.prefixes_perm h).symm
  | .trans h₁ h₂ => (ChoiceCong.prefixes_perm h₁).trans (ChoiceCong.prefixes_perm h₂)
  | .sum_comm _ _ => List.perm_append_comm
  | .sum_assoc _ _ _ => by simp [Choice.prefixes, List.append_assoc]
  | .sum_nil _ => by simp [Choice.prefixes]
  | .sum_cong h₁ h₂ => (ChoiceCong.prefixes_perm h₁).append (ChoiceCong.prefixes_perm h₂)
  | .prefix_cong _ _ => List.Perm.refl _

/-- `Choice.prefixes` is invariant under `Choice.relabel`. -/
theorem Choice.prefixes_relabel {T : Type u} {U : Type v} (g : T → U) : (M : Choice T) →
    (M.relabel g).prefixes = M.prefixes
  | .nil => rfl
  | .prefix _ _ => rfl
  | .sum M N => by
    simp only [Choice.relabel, Choice.prefixes]
    rw [Choice.prefixes_relabel g M, Choice.prefixes_relabel g N]

/-- `Choice.prefixes` under `Choice.rename f k` maps each prefix via `Prefix.rename f k`. -/
theorem Choice.prefixes_rename {T : Type u} (f : ℕ → Name → Name) (k : ℕ) : (M : Choice T) →
    (Choice.rename f k M).prefixes = M.prefixes.map (Prefix.rename f k)
  | .nil => rfl
  | .prefix π _ => by cases π <;> rfl
  | .sum M N => by
    simp only [Choice.rename, Choice.prefixes, List.map_append]
    rw [Choice.prefixes_rename f k M, Choice.prefixes_rename f k N]

/-- Offered prefixes belong to `Choice.prefixes`. -/
theorem Choice.Offers.mem_prefixes {T : Type u} {M : Choice T} {π : Prefix} {P : Proc T} :
    M.Offers π P → π ∈ M.prefixes
  | .prefix _ _ => by simp [Choice.prefixes]
  | .left _ h => List.mem_append_left _ (Choice.Offers.mem_prefixes h)
  | .right _ h => List.mem_append_right _ (Choice.Offers.mem_prefixes h)

/-- Does `M` have the exact single prefix guard `d̄⟨var i⟩` (where `d = Name.const 1`)? -/
def Choice.isDOut {T : Type u} (i : ℕ) (M : Choice T) : Bool :=
  match M.prefixes with
  | [.out (.const 1) (.var j)] => decide (j = i)
  | _ => false

/-- Does `M` have the exact single prefix guard `d̄⟨var j⟩` for some variable `j : ℕ`? -/
def Choice.isAnyDOut {T : Type u} (M : Choice T) : Bool :=
  match M.prefixes with
  | [.out (.const 1) (.var _)] => true
  | _ => false

/-- Does `M` have the exact single prefix guard `var i(w)`? -/
def Choice.isSelfInp {T : Type u} (i : ℕ) (M : Choice T) : Bool :=
  match M.prefixes with
  | [.inp (.var j)] => decide (j = i)
  | _ => false

private theorem perm_eq_or_ge2 {xs ys : List Prefix} (h : xs.Perm ys) :
    xs = ys ∨ (∃ a b xs' c d ys', xs = a :: b :: xs' ∧ ys = c :: d :: ys') := by
  cases xs with
  | nil => exact .inl h.nil_eq
  | cons a xs' => cases xs' with
    | nil => exact .inl (List.perm_singleton.mp h.symm).symm
    | cons b xs'' =>
      have hlen := h.length_eq.symm
      cases ys with
      | nil => simp at hlen
      | cons c ys' => cases ys' with
        | nil => simp at hlen
        | cons d ys'' => exact .inr ⟨a, b, xs'', c, d, ys'', rfl, rfl⟩

/-- `ChoiceCong` preserves `Choice.isDOut`. -/
theorem ChoiceCong.isDOut_eq {T : Type u} {M N : Choice T} (h : ChoiceCong M N) (i : ℕ) :
    M.isDOut i = N.isDOut i := by
  rcases perm_eq_or_ge2 h.prefixes_perm with heq | ⟨_, _, _, _, _, _, h1, h2⟩ <;>
    simp [Choice.isDOut, *]

/-- `ChoiceCong` preserves `Choice.isAnyDOut`. -/
theorem ChoiceCong.isAnyDOut_eq {T : Type u} {M N : Choice T} (h : ChoiceCong M N) :
    M.isAnyDOut = N.isAnyDOut := by
  rcases perm_eq_or_ge2 h.prefixes_perm with heq | ⟨_, _, _, _, _, _, h1, h2⟩ <;>
    simp [Choice.isAnyDOut, *]

/-- `ChoiceCong` preserves `Choice.isSelfInp`. -/
theorem ChoiceCong.isSelfInp_eq {T : Type u} {M N : Choice T} (h : ChoiceCong M N) (i : ℕ) :
    M.isSelfInp i = N.isSelfInp i := by
  rcases perm_eq_or_ge2 h.prefixes_perm with heq | ⟨_, _, _, _, _, _, h1, h2⟩ <;>
    simp [Choice.isSelfInp, *]

/-- `Choice.isDOut`, `Choice.isAnyDOut`, and `Choice.isSelfInp` are invariant under `relabel`. -/
theorem Choice.isDOut_relabel {T : Type u} {U : Type v} (g : T → U) (i : ℕ) (M : Choice T) :
    (M.relabel g).isDOut i = M.isDOut i := by
  simp [Choice.isDOut, Choice.prefixes_relabel]

/-- `Choice.isAnyDOut` is invariant under `Choice.relabel`. -/
theorem Choice.isAnyDOut_relabel {T : Type u} {U : Type v} (g : T → U) (M : Choice T) :
    (M.relabel g).isAnyDOut = M.isAnyDOut := by
  simp [Choice.isAnyDOut, Choice.prefixes_relabel]

/-- `Choice.isSelfInp` is invariant under `Choice.relabel`. -/
theorem Choice.isSelfInp_relabel {T : Type u} {U : Type v} (g : T → U) (i : ℕ) (M : Choice T) :
    (M.relabel g).isSelfInp i = M.isSelfInp i := by
  simp [Choice.isSelfInp, Choice.prefixes_relabel]

/-- A prefix is `d`-safe if it neither inputs on `const 1` nor transmits `const 1` as payload. -/
def Prefix.dSafe : Prefix → Prop
  | .inp a => a ≠ .const 1
  | .out _ b => b ≠ .const 1
  | .tau => True

mutual
/-- Syntactic `d`-safety invariant: no input on `const 1`, no output with payload `const 1`, and
no replicated `d`-output occurs anywhere in `P`. -/
def Proc.dSafe {T : Type u} : Proc T → Prop
  | .nil => True
  | .nu _ P => P.dSafe
  | .par P Q => P.dSafe ∧ Q.dSafe
  | .choice M => M.dSafe
  | .repl M => M.dSafe ∧ M.isAnyDOut = false

/-- Companion `d`-safety predicate on choices. -/
def Choice.dSafe {T : Type u} : Choice T → Prop
  | .nil => True
  | .prefix π P => π.dSafe ∧ P.dSafe
  | .sum M N => M.dSafe ∧ N.dSafe
end

mutual
/-- `Proc.dSafe` is invariant under `Proc.relabel`. -/
theorem Proc.dSafe_relabel {T : Type u} {U : Type v} (g : T → U) : (P : Proc T) →
    ((P.relabel g).dSafe ↔ P.dSafe)
  | .nil => Iff.rfl
  | .nu _ P => Proc.dSafe_relabel g P
  | .par P Q => and_congr (Proc.dSafe_relabel g P) (Proc.dSafe_relabel g Q)
  | .choice M => Choice.dSafe_relabel g M
  | .repl M => by
    simp only [Proc.relabel, Proc.dSafe, Choice.isAnyDOut_relabel]
    exact and_congr (Choice.dSafe_relabel g M) Iff.rfl

/-- `Choice.dSafe` is invariant under `Choice.relabel`. -/
theorem Choice.dSafe_relabel {T : Type u} {U : Type v} (g : T → U) : (M : Choice T) →
    ((M.relabel g).dSafe ↔ M.dSafe)
  | .nil => Iff.rfl
  | .prefix _ P => and_congr Iff.rfl (Proc.dSafe_relabel g P)
  | .sum M N => and_congr (Choice.dSafe_relabel g M) (Choice.dSafe_relabel g N)
end

/-- `Choice.isDOut` under `lift` renaming. -/
theorem Choice.isDOut_rename_lift {T : Type u} (c k i : ℕ) (M : Choice T) :
    (Choice.rename (fun j => liftName (c + j)) k M).isDOut i =
      if i = c + k then false else if c + k < i then M.isDOut (i - 1) else M.isDOut i := by
  unfold Choice.isDOut; rw [Choice.prefixes_rename]
  match M.prefixes with
  | [] | _ :: _ :: _ => simp
  | [.inp _] | [.tau] => simp [Prefix.rename]
  | [.out (.var m) _] => by_cases hm : c + k ≤ m <;> simp [Prefix.rename, liftName, hm]
  | [.out (.const 0) _] | [.out (.const (_ + 2)) _] | [.out (.const 1) (.const _)] =>
    simp [Prefix.rename, liftName]
  | [.out (.const 1) (.var j)] =>
    simp only [List.map_cons, List.map_nil, Prefix.rename, liftName]
    by_cases hj : c + k ≤ j <;> simp only [hj, ↓reduceIte] <;>
      (by_cases h1 : i = c + k <;> by_cases h2 : c + k < i <;>
        simp [h1, h2, decide_eq_decide] <;> try omega)

/-- `Choice.isAnyDOut` is invariant under `lift` renaming. -/
theorem Choice.isAnyDOut_rename_lift {T : Type u} (c k : ℕ) (M : Choice T) :
    (Choice.rename (fun j => liftName (c + j)) k M).isAnyDOut = M.isAnyDOut := by
  unfold Choice.isAnyDOut; rw [Choice.prefixes_rename]
  match M.prefixes with
  | [] | _ :: _ :: _ => simp
  | [.inp _] | [.tau] => simp [Prefix.rename]
  | [.out (.var m) _] => by_cases hm : c + k ≤ m <;> simp [Prefix.rename, liftName, hm]
  | [.out (.const 0) _] | [.out (.const (_ + 2)) _] | [.out (.const 1) (.const _)] =>
    simp [Prefix.rename, liftName]
  | [.out (.const 1) (.var j)] => by_cases hj : c + k ≤ j <;> simp [Prefix.rename, liftName, hj]

/-- `Choice.isSelfInp` under `lift` renaming. -/
theorem Choice.isSelfInp_rename_lift {T : Type u} (c k i : ℕ) (M : Choice T) :
    (Choice.rename (fun j => liftName (c + j)) k M).isSelfInp i =
      if i = c + k then false else if c + k < i then M.isSelfInp (i - 1) else M.isSelfInp i := by
  unfold Choice.isSelfInp; rw [Choice.prefixes_rename]
  match M.prefixes with
  | [] | _ :: _ :: _ => simp
  | [.out _ _] | [.tau] => simp [Prefix.rename]
  | [.inp (.const _)] => simp [Prefix.rename, liftName]
  | [.inp (.var j)] =>
    simp only [List.map_cons, List.map_nil, Prefix.rename, liftName]
    by_cases hj : c + k ≤ j <;> simp only [hj, ↓reduceIte] <;>
      (by_cases h1 : i = c + k <;> by_cases h2 : c + k < i <;>
        simp [h1, h2, decide_eq_decide] <;> try omega)

/-- `Choice.isDOut` under `swap` renaming. -/
theorem Choice.isDOut_rename_swap {T : Type u} (k i : ℕ) (M : Choice T) :
    (Choice.rename (fun j => swapNameAt j) k M).isDOut i =
      M.isDOut (if i = k then k + 1 else if i = k + 1 then k else i) := by
  unfold Choice.isDOut; rw [Choice.prefixes_rename]
  let sw (n : ℕ) : ℕ := if n = k then k + 1 else if n = k + 1 then k else n
  have hsw : ∀ n, swapNameAt k (.var n) = .var (sw n) := fun n => by dsimp [swapNameAt, sw]; split_ifs <;> rfl
  match M.prefixes with
  | [] | _ :: _ :: _ => simp
  | [.inp _] | [.tau] => simp [Prefix.rename]
  | [.out (.var _) _] => simp [Prefix.rename, hsw]
  | [.out (.const 0) _] | [.out (.const (_ + 2)) _] | [.out (.const 1) (.const _)] =>
    simp [Prefix.rename, swapNameAt]
  | [.out (.const 1) (.var _)] =>
    simp only [List.map_cons, List.map_nil, Prefix.rename, hsw]
    simp only [swapNameAt, decide_eq_decide]
    dsimp only [sw]; split_ifs <;> omega

/-- `Choice.isAnyDOut` is invariant under `swap` renaming. -/
theorem Choice.isAnyDOut_rename_swap {T : Type u} (k : ℕ) (M : Choice T) :
    (Choice.rename (fun j => swapNameAt j) k M).isAnyDOut = M.isAnyDOut := by
  unfold Choice.isAnyDOut; rw [Choice.prefixes_rename]
  let sw (n : ℕ) : ℕ := if n = k then k + 1 else if n = k + 1 then k else n
  have hsw : ∀ n, swapNameAt k (.var n) = .var (sw n) := fun n => by dsimp [swapNameAt, sw]; split_ifs <;> rfl
  match M.prefixes with
  | [] | _ :: _ :: _ => simp
  | [.inp _] | [.tau] => simp [Prefix.rename]
  | [.out (.var _) _] => simp only [List.map_cons, List.map_nil, Prefix.rename, hsw]
  | [.out (.const 1) (.var _)] =>
    simp only [List.map_cons, List.map_nil, Prefix.rename, hsw]; simp [swapNameAt]
  | [.out (.const 0) _] | [.out (.const (_ + 2)) _] | [.out (.const 1) (.const _)] =>
    simp [Prefix.rename, swapNameAt]

/-- `Choice.isSelfInp` under `swap` renaming. -/
theorem Choice.isSelfInp_rename_swap {T : Type u} (k i : ℕ) (M : Choice T) :
    (Choice.rename (fun j => swapNameAt j) k M).isSelfInp i =
      M.isSelfInp (if i = k then k + 1 else if i = k + 1 then k else i) := by
  unfold Choice.isSelfInp; rw [Choice.prefixes_rename]
  let sw (n : ℕ) : ℕ := if n = k then k + 1 else if n = k + 1 then k else n
  have hsw : ∀ n, swapNameAt k (.var n) = .var (sw n) := fun n => by dsimp [swapNameAt, sw]; split_ifs <;> rfl
  match M.prefixes with
  | [] | _ :: _ :: _ => simp
  | [.out _ _] | [.tau] => simp [Prefix.rename]
  | [.inp (.const _)] => simp [Prefix.rename, swapNameAt]
  | [.inp (.var _)] =>
    simp only [List.map_cons, List.map_nil, Prefix.rename, hsw, decide_eq_decide]
    dsimp only [sw]; split_ifs <;> omega

mutual
/-- `Proc.dSafe` is invariant under `lift` renaming. -/
theorem Proc.dSafe_rename_lift {T : Type u} (c k : ℕ) : (P : Proc T) →
    ((Proc.rename (fun j => liftName (c + j)) k P).dSafe ↔ P.dSafe)
  | .nil => Iff.rfl
  | .nu _ P => Proc.dSafe_rename_lift c (k + 1) P
  | .par P Q => and_congr (Proc.dSafe_rename_lift c k P) (Proc.dSafe_rename_lift c k Q)
  | .choice M => Choice.dSafe_rename_lift c k M
  | .repl M => by
    simp only [Proc.rename, Proc.dSafe, Choice.isAnyDOut_rename_lift]
    exact and_congr (Choice.dSafe_rename_lift c k M) Iff.rfl

/-- Companion `Choice.dSafe` invariance under `lift` renaming. -/
theorem Choice.dSafe_rename_lift {T : Type u} (c k : ℕ) : (M : Choice T) →
    ((Choice.rename (fun j => liftName (c + j)) k M).dSafe ↔ M.dSafe)
  | .nil => Iff.rfl
  | .prefix .tau P => and_congr Iff.rfl (Proc.dSafe_rename_lift c k P)
  | .prefix (.out _ b) P => by
    refine and_congr ?_ (Proc.dSafe_rename_lift c k P)
    cases b with
    | const _ => simp [Prefix.rename, liftName, Prefix.dSafe]
    | var _ => simp only [Prefix.rename, liftName, Prefix.dSafe]; split <;> simp
  | .prefix (.inp a) P => by
    refine and_congr ?_ (Proc.dSafe_rename_lift c (k + 1) P)
    cases a with
    | const _ => simp [Prefix.rename, liftName, Prefix.dSafe]
    | var _ => simp only [Prefix.rename, liftName, Prefix.dSafe]; split <;> simp
  | .sum M N => and_congr (Choice.dSafe_rename_lift c k M) (Choice.dSafe_rename_lift c k N)
end

mutual
/-- `Proc.dSafe` is invariant under `swap` renaming. -/
theorem Proc.dSafe_rename_swap {T : Type u} (k : ℕ) : (P : Proc T) →
    ((Proc.rename (fun j => swapNameAt j) k P).dSafe ↔ P.dSafe)
  | .nil => Iff.rfl
  | .nu _ P => Proc.dSafe_rename_swap (k + 1) P
  | .par P Q => and_congr (Proc.dSafe_rename_swap k P) (Proc.dSafe_rename_swap k Q)
  | .choice M => Choice.dSafe_rename_swap k M
  | .repl M => by
    simp only [Proc.rename, Proc.dSafe, Choice.isAnyDOut_rename_swap]
    exact and_congr (Choice.dSafe_rename_swap k M) Iff.rfl

/-- Companion `Choice.dSafe` invariance under `swap` renaming. -/
theorem Choice.dSafe_rename_swap {T : Type u} (k : ℕ) : (M : Choice T) →
    ((Choice.rename (fun j => swapNameAt j) k M).dSafe ↔ M.dSafe)
  | .nil => Iff.rfl
  | .prefix .tau P => and_congr Iff.rfl (Proc.dSafe_rename_swap k P)
  | .prefix (.out _ b) P => by
    refine and_congr ?_ (Proc.dSafe_rename_swap k P)
    cases b with
    | const _ => simp [Prefix.rename, swapNameAt, Prefix.dSafe]
    | var _ => simp only [Prefix.rename, swapNameAt, Prefix.dSafe]; split <;> [simp; (split <;> simp)]
  | .prefix (.inp a) P => by
    refine and_congr ?_ (Proc.dSafe_rename_swap (k + 1) P)
    cases a with
    | const _ => simp [Prefix.rename, swapNameAt, Prefix.dSafe]
    | var _ => simp only [Prefix.rename, swapNameAt, Prefix.dSafe]; split <;> [simp; (split <;> simp)]
  | .sum M N => and_congr (Choice.dSafe_rename_swap k M) (Choice.dSafe_rename_swap k N)
end

private theorem iterate_liftName_ne_const1 {b : Name} (hb : b ≠ .const 1) (j : ℕ) :
    (liftName 0)^[j] b ≠ .const 1 := by
  induction j with
  | zero => exact hb
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    cases h : (liftName 0)^[m] b with | const _ => rw [h] at ih; simpa [liftName] using ih | var _ => simp [liftName]

/-- `Choice.isAnyDOut = false` is preserved under substituting any `b ≠ Name.const 1`. -/
theorem Choice.isAnyDOut_false_rename_subst {T : Type u} {b : Name} (hb : b ≠ .const 1)
    (k : ℕ) (M : Choice T) (hM : M.isAnyDOut = false) :
    (Choice.rename (fun j => substName ((liftName 0)^[j] b) j) k M).isAnyDOut = false := by
  unfold Choice.isAnyDOut at hM ⊢; rw [Choice.prefixes_rename]
  match h : M.prefixes with
  | [] | _ :: _ :: _ => simp
  | [.inp _] | [.tau] => simp [Prefix.rename]
  | [.out (.const 0) _] | [.out (.const (_ + 2)) _] | [.out (.const 1) (.const _)] =>
    simp [Prefix.rename, substName]
  | [.out (.const 1) (.var _)] => rw [h] at hM; simp at hM
  | [.out (.var j) _] =>
    simp only [List.map_cons, List.map_nil, Prefix.rename, substName]
    by_cases hjk : j = k
    · simp only [hjk, ↓reduceIte]
      match hlb : (liftName 0)^[k] b with
      | .var _ | .const 0 | .const (_ + 2) => simp
      | .const 1 => exact (iterate_liftName_ne_const1 hb k hlb).elim
    · by_cases hlt : j < k <;> simp [hjk, hlt]

mutual
/-- `Proc.dSafe` is preserved by substitution of any channel `b ≠ Name.const 1`. -/
theorem Proc.dSafe_rename_subst {T : Type u} {b : Name} (hb : b ≠ .const 1) (k : ℕ) :
    (P : Proc T) → P.dSafe → (Proc.rename (fun j => substName ((liftName 0)^[j] b) j) k P).dSafe
  | .nil, _ => trivial
  | .nu _ P, hP => Proc.dSafe_rename_subst hb (k + 1) P hP
  | .par P Q, ⟨hP, hQ⟩ => ⟨Proc.dSafe_rename_subst hb k P hP, Proc.dSafe_rename_subst hb k Q hQ⟩
  | .choice M, hM => Choice.dSafe_rename_subst hb k M hM
  | .repl M, ⟨hM, hnd⟩ => ⟨Choice.dSafe_rename_subst hb k M hM, Choice.isAnyDOut_false_rename_subst hb k M hnd⟩

/-- Companion `Choice.dSafe` preservation under substitution. -/
theorem Choice.dSafe_rename_subst {T : Type u} {b : Name} (hb : b ≠ .const 1) (k : ℕ) :
    (M : Choice T) → M.dSafe → (Choice.rename (fun j => substName ((liftName 0)^[j] b) j) k M).dSafe
  | .nil, _ => trivial
  | .prefix π P, ⟨hπ, hP⟩ => by
    have hname : ∀ a : Name, a ≠ .const 1 → substName ((liftName 0)^[k] b) k a ≠ .const 1 := fun a ha => by
      cases a with
      | const _ => simpa [substName] using ha
      | var _ => dsimp [substName]; split_ifs <;> first | exact iterate_liftName_ne_const1 hb k | (intro h; cases h)
    cases π with
    | tau => exact ⟨trivial, Proc.dSafe_rename_subst hb k P hP⟩
    | out _ c => exact ⟨hname c hπ, Proc.dSafe_rename_subst hb k P hP⟩
    | inp a => exact ⟨hname a hπ, Proc.dSafe_rename_subst hb (k + 1) P hP⟩
  | .sum M N, ⟨hM, hN⟩ => ⟨Choice.dSafe_rename_subst hb k M hM, Choice.dSafe_rename_subst hb k N hN⟩
end

/-- `Choice.dSafe` is inherited by any offered branch. -/
theorem Choice.Offers.dSafe {T : Type u} {M : Choice T} {π : Prefix} {P : Proc T} :
    M.Offers π P → M.dSafe → π.dSafe ∧ P.dSafe
  | .prefix _ _, hM => hM
  | .left _ h, hM => Choice.Offers.dSafe h hM.1
  | .right _ h, hM => Choice.Offers.dSafe h hM.2

/-- `Reannot` preserves `Proc.dSafe`. -/
theorem Reannot.dSafe {T : Type u} {P Q : Proc T} (hre : Reannot P Q) : P.dSafe ↔ Q.dSafe := by
  induction hre with
  | nil | choice _ | repl _ => exact Iff.rfl
  | nu _ _ _ ih => exact ih
  | par _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂

mutual
/-- `Cong` preserves `Proc.dSafe`. -/
theorem Cong.dSafe_iff {T : Type u} {P Q : Proc T} : Cong P Q → (P.dSafe ↔ Q.dSafe)
  | .refl _ | .choice_nil | .nu_nil _ => Iff.rfl
  | .symm h => (Cong.dSafe_iff h).symm
  | .trans h₁ h₂ => (Cong.dSafe_iff h₁).trans (Cong.dSafe_iff h₂)
  | .par_comm _ _ => and_comm
  | .par_assoc _ _ _ => and_assoc
  | .par_nil _ | .repl_unfold _ => by simp [Proc.dSafe]
  | .nu_swap _ _ P => (Proc.dSafe_rename_swap 0 P).symm
  | .scope _ P _ => and_congr (Proc.dSafe_rename_lift 0 0 P).symm Iff.rfl
  | .nu_cong _ h => by simp only [Proc.dSafe]; exact Cong.dSafe_iff h
  | .par_cong h₁ h₂ => and_congr (Cong.dSafe_iff h₁) (Cong.dSafe_iff h₂)
  | .choice_cong hM => ChoiceCong.dSafe_iff hM
  | .repl_cong hM => by simp only [Proc.dSafe, hM.isAnyDOut_eq]; exact and_congr (ChoiceCong.dSafe_iff hM) Iff.rfl

/-- `ChoiceCong` preserves `Choice.dSafe`. -/
theorem ChoiceCong.dSafe_iff {T : Type u} {M N : Choice T} : ChoiceCong M N → (M.dSafe ↔ N.dSafe)
  | .refl _ => Iff.rfl
  | .symm h => (ChoiceCong.dSafe_iff h).symm
  | .trans h₁ h₂ => (ChoiceCong.dSafe_iff h₁).trans (ChoiceCong.dSafe_iff h₂)
  | .sum_comm _ _ => and_comm
  | .sum_assoc _ _ _ => and_assoc
  | .sum_nil _ => by simp [Choice.dSafe]
  | .sum_cong h₁ h₂ => and_congr (ChoiceCong.dSafe_iff h₁) (ChoiceCong.dSafe_iff h₂)
  | .prefix_cong _ hP => and_congr Iff.rfl (Cong.dSafe_iff hP)
end

/-- `Reduces` preserves `Proc.dSafe`. -/
theorem Reduces.dSafe {T : Type u} {P Q : Proc T} (hred : Reduces P Q) (hP : P.dSafe) : Q.dSafe := by
  induction hred with
  | comm hM hN hreP hreQ =>
    obtain ⟨hb, hP'⟩ := hM.dSafe hP.1; obtain ⟨_, hQ'⟩ := hN.dSafe hP.2
    exact ⟨hreP.dSafe.mp hP', Proc.dSafe_rename_subst hb 0 _ (hreQ.dSafe.mp hQ')⟩
  | tau hre => exact hre.dSafe.mp hP.2
  | par _ _ ih => exact ⟨ih hP.1, hP.2⟩
  | nu _ _ ih => exact ih hP
  | cong h₁ _ h₂ ih => exact h₂.dSafe_iff.mp (ih (h₁.dSafe_iff.mp hP))

/-- Number of active `d̄⟨var i⟩` output choices attached to free variable `i`. -/
def Proc.dCountFree {T : Type u} : Proc T → ℕ → ℕ
  | .nil, _ | .repl _, _ => 0
  | .nu _ P, i => P.dCountFree (i + 1)
  | .par P Q, i => P.dCountFree i + Q.dCountFree i
  | .choice M, i => if M.isDOut i then 1 else 0

/-- Total number of active `d̄⟨var _⟩` output choices across all variables in `P`. -/
def Proc.totalD {T : Type u} : Proc T → ℕ
  | .nil | .repl _ => 0
  | .nu _ P => P.totalD
  | .par P Q => P.totalD + Q.totalD
  | .choice M => if M.isAnyDOut then 1 else 0

/-- Number of active restrictions in `P` labeled `t` with exact `d`-count `k`. -/
def Proc.dTaggedCount {T : Type u} [DecidableEq T] (k : ℕ) (t : T) : Proc T → ℕ
  | .nil | .choice _ | .repl _ => 0
  | .par P Q => P.dTaggedCount k t + Q.dTaggedCount k t
  | .nu s P => (if s = t ∧ P.dCountFree 0 = k then 1 else 0) + P.dTaggedCount k t

/-- Whether `P` contains an active replicated self-input `!(var i(w). ...)` on free variable `i`. -/
def Proc.hasReplSelfInpFree {T : Type u} : Proc T → ℕ → Prop
  | .nil, _ | .choice _, _ => False
  | .nu _ P, i => P.hasReplSelfInpFree (i + 1)
  | .par P Q, i => P.hasReplSelfInpFree i ∨ Q.hasReplSelfInpFree i
  | .repl M, i => M.isSelfInp i = true

/-- Whether `P` contains an active restriction labeled `t` with `d`-count at least `k` and an
active replicated self-input `!(x(w). ...)`. -/
def Proc.hasLabeledHub {T : Type u} (k : ℕ) (t : T) : Proc T → Prop
  | .nil | .choice _ | .repl _ => False
  | .par P Q => P.hasLabeledHub k t ∨ Q.hasLabeledHub k t
  | .nu s P => (s = t ∧ k ≤ P.dCountFree 0 ∧ P.hasReplSelfInpFree 0) ∨ P.hasLabeledHub k t

/-- `dCountFree`, `totalD`, and `hasReplSelfInpFree` are invariant under `Proc.relabel`. -/
theorem Proc.dCountFree_relabel {T : Type u} {U : Type v} (g : T → U) :
    (P : Proc T) → (i : ℕ) → (P.relabel g).dCountFree i = P.dCountFree i
  | .nil, _ | .repl _, _ => rfl
  | .nu _ P, i => Proc.dCountFree_relabel g P (i + 1)
  | .par P Q, i => by simp [Proc.relabel, Proc.dCountFree, Proc.dCountFree_relabel g P i, Proc.dCountFree_relabel g Q i]
  | .choice M, i => by simp [Proc.relabel, Proc.dCountFree, Choice.isDOut_relabel]

/-- `totalD` is invariant under `Proc.relabel`. -/
theorem Proc.totalD_relabel {T : Type u} {U : Type v} (g : T → U) :
    (P : Proc T) → (P.relabel g).totalD = P.totalD
  | .nil | .repl _ => rfl
  | .nu _ P => Proc.totalD_relabel g P
  | .par P Q => by simp [Proc.relabel, Proc.totalD, Proc.totalD_relabel g P, Proc.totalD_relabel g Q]
  | .choice M => by simp [Proc.relabel, Proc.totalD, Choice.isAnyDOut_relabel]

/-- `hasReplSelfInpFree` is invariant under `Proc.relabel`. -/
theorem Proc.hasReplSelfInpFree_relabel {T : Type u} {U : Type v} (g : T → U) :
    (P : Proc T) → (i : ℕ) → ((P.relabel g).hasReplSelfInpFree i ↔ P.hasReplSelfInpFree i)
  | .nil, _ | .choice _, _ => Iff.rfl
  | .nu _ P, i => Proc.hasReplSelfInpFree_relabel g P (i + 1)
  | .par P Q, i => or_congr (Proc.hasReplSelfInpFree_relabel g P i) (Proc.hasReplSelfInpFree_relabel g Q i)
  | .repl M, i => by simp [Proc.relabel, Proc.hasReplSelfInpFree, Choice.isSelfInp_relabel]

private theorem Choice.isDOut_imp_isAnyDOut {T : Type u} (i : ℕ) (M : Choice T)
    (h : M.isDOut i = true) : M.isAnyDOut = true := by
  unfold Choice.isDOut at h; unfold Choice.isAnyDOut
  match hM : M.prefixes with
  | [.out (.const 1) (.var _)] => rfl
  | [] | _ :: _ :: _ | [.inp _] | [.tau] | [.out (.var _) _] | [.out (.const 0) _]
  | [.out (.const (_ + 2)) _] | [.out (.const 1) (.const _)] => rw [hM] at h; simp at h

/-- `dCountFree P i ≤ totalD P` always holds. -/
theorem Proc.dCountFree_le_totalD {T : Type u} : (P : Proc T) → (i : ℕ) → P.dCountFree i ≤ P.totalD
  | .nil, _ | .repl _, _ => Nat.zero_le _
  | .nu _ P, i => Proc.dCountFree_le_totalD P (i + 1)
  | .par P Q, i => Nat.add_le_add (Proc.dCountFree_le_totalD P i) (Proc.dCountFree_le_totalD Q i)
  | .choice M, i => by
    by_cases h : M.isDOut i = true
    · simp [Proc.dCountFree, Proc.totalD, h, Choice.isDOut_imp_isAnyDOut i M h]
    · simp [Proc.dCountFree, h]

/-- If `P.totalD = 0`, then `P.dTaggedCount k t = 0` for every positive `k ≥ 1`. -/
theorem Proc.dTaggedCount_eq_zero_of_totalD_zero {T : Type u} [DecidableEq T]
    {k : ℕ} (hk : 1 ≤ k) (t : T) : (P : Proc T) → P.totalD = 0 → P.dTaggedCount k t = 0
  | .nil, _ | .choice _, _ | .repl _, _ => rfl
  | .par P Q, h => by
    simp only [Proc.totalD, Nat.add_eq_zero_iff] at h
    simp [Proc.dTaggedCount, Proc.dTaggedCount_eq_zero_of_totalD_zero hk t P h.1,
      Proc.dTaggedCount_eq_zero_of_totalD_zero hk t Q h.2]
  | .nu _ P, h => by
    have h0 : P.dCountFree 0 = 0 := Nat.eq_zero_of_le_zero (h ▸ P.dCountFree_le_totalD 0)
    simp [Proc.dTaggedCount, show P.dCountFree 0 ≠ k by omega, Proc.dTaggedCount_eq_zero_of_totalD_zero hk t P h]

/-- Behavior of `dCountFree` under `lift` renaming. -/
theorem Proc.dCountFree_rename_lift {T : Type u} (c k : ℕ) : (P : Proc T) → (i : ℕ) →
    (Proc.rename (fun j => liftName (c + j)) k P).dCountFree i =
      if i = c + k then 0 else if c + k < i then P.dCountFree (i - 1) else P.dCountFree i
  | .nil, _ | .repl _, _ => by split_ifs <;> rfl
  | .nu _ P, i => by
    simp only [Proc.rename, Proc.dCountFree, Proc.dCountFree_rename_lift c (k + 1) P (i + 1)]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  | .par P Q, i => by
    simp only [Proc.rename, Proc.dCountFree, Proc.dCountFree_rename_lift c k P i,
      Proc.dCountFree_rename_lift c k Q i]; split_ifs <;> rfl
  | .choice M, i => by
    simp only [Proc.rename, Proc.dCountFree, Choice.isDOut_rename_lift]
    by_cases h1 : i = c + k
    · simp [h1]
    · by_cases h2 : c + k < i <;> simp [h1, h2]

/-- `totalD` is invariant under `lift` renaming. -/
theorem Proc.totalD_rename_lift {T : Type u} (c k : ℕ) : (P : Proc T) →
    (Proc.rename (fun j => liftName (c + j)) k P).totalD = P.totalD
  | .nil | .repl _ => rfl
  | .nu _ P => Proc.totalD_rename_lift c (k + 1) P
  | .par P Q => by simp [Proc.rename, Proc.totalD, Proc.totalD_rename_lift c k P, Proc.totalD_rename_lift c k Q]
  | .choice M => by simp [Proc.rename, Proc.totalD, Choice.isAnyDOut_rename_lift]

/-- Behavior of `hasReplSelfInpFree` under `lift` renaming. -/
theorem Proc.hasReplSelfInpFree_rename_lift {T : Type u} (c k : ℕ) : (P : Proc T) → (i : ℕ) →
    ((Proc.rename (fun j => liftName (c + j)) k P).hasReplSelfInpFree i ↔
      if i = c + k then False else if c + k < i then P.hasReplSelfInpFree (i - 1) else P.hasReplSelfInpFree i)
  | .nil, _ | .choice _, _ => by split_ifs <;> exact Iff.rfl
  | .nu _ P, i => by
    simp only [Proc.rename, Proc.hasReplSelfInpFree, Proc.hasReplSelfInpFree_rename_lift c (k + 1) P (i + 1)]
    split_ifs
    all_goals try exact Iff.rfl
    all_goals try omega
    rw [show i + 1 - 1 = i - 1 + 1 by omega]
  | .par P Q, i => by
    simp only [Proc.rename, Proc.hasReplSelfInpFree, Proc.hasReplSelfInpFree_rename_lift c k P i,
      Proc.hasReplSelfInpFree_rename_lift c k Q i]; split_ifs <;> simp
  | .repl M, i => by
    simp only [Proc.rename, Proc.hasReplSelfInpFree, Choice.isSelfInp_rename_lift]
    by_cases h1 : i = c + k
    · simp [h1]
    · by_cases h2 : c + k < i <;> simp [h1, h2]

/-- `dTaggedCount` is invariant under `lift` renaming. -/
theorem Proc.dTaggedCount_rename_lift {T : Type u} [DecidableEq T] (c k r : ℕ) (t : T) :
    (P : Proc T) → (Proc.rename (fun j => liftName (c + j)) k P).dTaggedCount r t = P.dTaggedCount r t
  | .nil | .choice _ | .repl _ => rfl
  | .par P Q => by
    simp [Proc.rename, Proc.dTaggedCount, Proc.dTaggedCount_rename_lift c k r t P,
      Proc.dTaggedCount_rename_lift c k r t Q]
  | .nu _ P => by
    simp [Proc.rename, Proc.dTaggedCount, Proc.dCountFree_rename_lift c (k + 1) P 0,
      Proc.dTaggedCount_rename_lift c (k + 1) r t P]

/-- `hasLabeledHub` is invariant under `lift` renaming. -/
theorem Proc.hasLabeledHub_rename_lift {T : Type u} (c k r : ℕ) (t : T) :
    (P : Proc T) → ((Proc.rename (fun j => liftName (c + j)) k P).hasLabeledHub r t ↔ P.hasLabeledHub r t)
  | .nil | .choice _ | .repl _ => Iff.rfl
  | .par P Q => or_congr (Proc.hasLabeledHub_rename_lift c k r t P) (Proc.hasLabeledHub_rename_lift c k r t Q)
  | .nu _ P => by
    simp [Proc.rename, Proc.hasLabeledHub, Proc.dCountFree_rename_lift c (k + 1) P 0,
      Proc.hasReplSelfInpFree_rename_lift c (k + 1) P 0, Proc.hasLabeledHub_rename_lift c (k + 1) r t P]

/-- Behavior of `dCountFree` under `swap` renaming. -/
theorem Proc.dCountFree_rename_swap {T : Type u} (k : ℕ) : (P : Proc T) → (i : ℕ) →
    (Proc.rename (fun j => swapNameAt j) k P).dCountFree i =
      P.dCountFree (if i = k then k + 1 else if i = k + 1 then k else i)
  | .nil, _ | .repl _, _ => rfl
  | .nu _ P, i => by
    simp only [Proc.rename, Proc.dCountFree, Proc.dCountFree_rename_swap (k + 1) P (i + 1)]
    split_ifs <;> first | rfl | omega
  | .par P Q, i => by simp [Proc.rename, Proc.dCountFree, Proc.dCountFree_rename_swap k P i,
      Proc.dCountFree_rename_swap k Q i]
  | .choice M, i => by simp [Proc.rename, Proc.dCountFree, Choice.isDOut_rename_swap]

/-- `totalD` is invariant under `swap` renaming. -/
theorem Proc.totalD_rename_swap {T : Type u} (k : ℕ) : (P : Proc T) →
    (Proc.rename (fun j => swapNameAt j) k P).totalD = P.totalD
  | .nil | .repl _ => rfl
  | .nu _ P => Proc.totalD_rename_swap (k + 1) P
  | .par P Q => by simp [Proc.rename, Proc.totalD, Proc.totalD_rename_swap k P, Proc.totalD_rename_swap k Q]
  | .choice M => by simp [Proc.rename, Proc.totalD, Choice.isAnyDOut_rename_swap]

/-- Behavior of `hasReplSelfInpFree` under `swap` renaming. -/
theorem Proc.hasReplSelfInpFree_rename_swap {T : Type u} (k : ℕ) : (P : Proc T) → (i : ℕ) →
    ((Proc.rename (fun j => swapNameAt j) k P).hasReplSelfInpFree i ↔
      P.hasReplSelfInpFree (if i = k then k + 1 else if i = k + 1 then k else i))
  | .nil, _ | .choice _, _ => Iff.rfl
  | .nu _ P, i => by
    simp only [Proc.rename, Proc.hasReplSelfInpFree, Proc.hasReplSelfInpFree_rename_swap (k + 1) P (i + 1)]
    split_ifs <;> first | exact Iff.rfl | omega
  | .par P Q, i => or_congr (Proc.hasReplSelfInpFree_rename_swap k P i) (Proc.hasReplSelfInpFree_rename_swap k Q i)
  | .repl M, i => by simp [Proc.rename, Proc.hasReplSelfInpFree, Choice.isSelfInp_rename_swap]

/-- `dTaggedCount` is invariant under `swap` renaming at index `k ≥ 1`. -/
theorem Proc.dTaggedCount_rename_swap {T : Type u} [DecidableEq T] (k r : ℕ) (t : T) :
    (P : Proc T) → (Proc.rename (fun j => swapNameAt j) k P).dTaggedCount r t = P.dTaggedCount r t
  | .nil | .choice _ | .repl _ => rfl
  | .par P Q => by
    simp [Proc.rename, Proc.dTaggedCount, Proc.dTaggedCount_rename_swap k r t P,
      Proc.dTaggedCount_rename_swap k r t Q]
  | .nu _ P => by
    simp [Proc.rename, Proc.dTaggedCount, Proc.dCountFree_rename_swap (k + 1) P 0,
      Proc.dTaggedCount_rename_swap (k + 1) r t P]

/-- `hasLabeledHub` is invariant under `swap` renaming. -/
theorem Proc.hasLabeledHub_rename_swap {T : Type u} (k r : ℕ) (t : T) :
    (P : Proc T) → ((Proc.rename (fun j => swapNameAt j) k P).hasLabeledHub r t ↔ P.hasLabeledHub r t)
  | .nil | .choice _ | .repl _ => Iff.rfl
  | .par P Q => or_congr (Proc.hasLabeledHub_rename_swap k r t P) (Proc.hasLabeledHub_rename_swap k r t Q)
  | .nu _ P => by
    simp [Proc.rename, Proc.hasLabeledHub, Proc.dCountFree_rename_swap (k + 1) P 0,
      Proc.hasReplSelfInpFree_rename_swap (k + 1) P 0, Proc.hasLabeledHub_rename_swap (k + 1) r t P]

/-- Under `dSafe`, `Cong` preserves `dCountFree`, `totalD`, `dTaggedCount` (for `k ≥ 1`),
`hasReplSelfInpFree`, and `hasLabeledHub` (for `k ≥ 1`). -/
theorem Cong.dMetrics_eq {T : Type u} [DecidableEq T] {P Q : Proc T} :
    Cong P Q → P.dSafe →
    (∀ i, P.dCountFree i = Q.dCountFree i) ∧ (P.totalD = Q.totalD) ∧
    (∀ k, 1 ≤ k → ∀ t, P.dTaggedCount k t = Q.dTaggedCount k t) ∧
    (∀ i, P.hasReplSelfInpFree i ↔ Q.hasReplSelfInpFree i) ∧
    (∀ k, 1 ≤ k → ∀ t, P.hasLabeledHub k t ↔ Q.hasLabeledHub k t)
  | .refl _, _ | .choice_nil, _ =>
    ⟨fun _ => rfl, rfl, fun _ _ _ => rfl, fun _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  | .symm h1, hP => by
    obtain ⟨a, b, c, d, e⟩ := Cong.dMetrics_eq h1 (h1.dSafe_iff.mpr hP)
    exact ⟨fun i => (a i).symm, b.symm, fun k hk t => (c k hk t).symm,
      fun i => (d i).symm, fun k hk t => (e k hk t).symm⟩
  | .trans h1 h2, hP => by
    obtain ⟨a1, b1, c1, d1, e1⟩ := Cong.dMetrics_eq h1 hP
    obtain ⟨a2, b2, c2, d2, e2⟩ := Cong.dMetrics_eq h2 (h1.dSafe_iff.mp hP)
    exact ⟨fun i => (a1 i).trans (a2 i), b1.trans b2, fun k hk t => (c1 k hk t).trans (c2 k hk t),
      fun i => (d1 i).trans (d2 i), fun k hk t => (e1 k hk t).trans (e2 k hk t)⟩
  | .par_comm _ _, _ => ⟨fun _ => Nat.add_comm _ _, Nat.add_comm _ _,
      fun _ _ _ => Nat.add_comm _ _, fun _ => or_comm, fun _ _ _ => or_comm⟩
  | .par_assoc _ _ _, _ => ⟨fun _ => Nat.add_assoc _ _ _, Nat.add_assoc _ _ _,
      fun _ _ _ => Nat.add_assoc _ _ _, fun _ => or_assoc, fun _ _ _ => or_assoc⟩
  | .par_nil _, _ => ⟨fun _ => Nat.add_zero _, Nat.add_zero _, fun _ _ _ => Nat.add_zero _,
      fun _ => by simp [Proc.hasReplSelfInpFree], fun _ _ _ => by simp [Proc.hasLabeledHub]⟩
  | .nu_nil _, _ =>
    ⟨fun _ => rfl, rfl, fun k hk _ => by simp [Proc.dTaggedCount, Proc.dCountFree, show 0 ≠ k by omega],
      fun _ => Iff.rfl, fun _ _ _ => by simp [Proc.hasLabeledHub, Proc.dCountFree, Proc.hasReplSelfInpFree]⟩
  | .nu_swap _ _ P, _ => by
    have hd0 : P.swap.dCountFree 0 = P.dCountFree 1 := by simpa [Proc.swap] using Proc.dCountFree_rename_swap 0 P 0
    have hd1 : P.swap.dCountFree 1 = P.dCountFree 0 := by simpa [Proc.swap] using Proc.dCountFree_rename_swap 0 P 1
    have hr0 : P.swap.hasReplSelfInpFree 0 ↔ P.hasReplSelfInpFree 1 := by
      simpa [Proc.swap] using Proc.hasReplSelfInpFree_rename_swap 0 P 0
    have hr1 : P.swap.hasReplSelfInpFree 1 ↔ P.hasReplSelfInpFree 0 := by
      simpa [Proc.swap] using Proc.hasReplSelfInpFree_rename_swap 0 P 1
    refine ⟨fun i => by simp [Proc.dCountFree, Proc.swap, Proc.dCountFree_rename_swap],
      by simp [Proc.totalD, Proc.swap, Proc.totalD_rename_swap],
      fun k _ r => by
        simp only [Proc.dTaggedCount, Proc.dCountFree, Nat.zero_add, hd0, hd1,
          Proc.dTaggedCount_rename_swap 0 k r P]; omega,
      fun i => by simp [Proc.hasReplSelfInpFree, Proc.swap, Proc.hasReplSelfInpFree_rename_swap],
      fun k _ r => by
        simp only [Proc.hasLabeledHub, Proc.dCountFree, Proc.hasReplSelfInpFree, Nat.zero_add,
          hd0, hd1, hr0, hr1, Proc.hasLabeledHub_rename_swap 0 k r P]; tauto⟩
  | .repl_unfold M, hP => by
    have hnd : M.isAnyDOut = false := hP.2
    have hnd' : ∀ i, M.isDOut i = false := fun i => by
      cases h : M.isDOut i with | false => rfl | true => rw [Choice.isDOut_imp_isAnyDOut i M h] at hnd; cases hnd
    exact ⟨fun i => by simp [Proc.dCountFree, hnd' i], by simp [Proc.totalD, hnd],
      fun _ _ _ => by simp [Proc.dTaggedCount], fun _ => by simp [Proc.hasReplSelfInpFree],
      fun _ _ _ => by simp [Proc.hasLabeledHub]⟩
  | .scope _ P _, _ => by
    have hd0 : (P.lift 0).dCountFree 0 = 0 := by simpa [Proc.lift] using Proc.dCountFree_rename_lift 0 0 P 0
    have hr0 : (P.lift 0).hasReplSelfInpFree 0 ↔ False := by
      simpa [Proc.lift] using Proc.hasReplSelfInpFree_rename_lift 0 0 P 0
    refine ⟨fun i => by
        simp only [Proc.dCountFree, Proc.lift]
        rw [Proc.dCountFree_rename_lift 0 0 P (i + 1)]; simp [show (0 : ℕ) < i + 1 by omega],
      by simp only [Proc.totalD, Proc.lift]; rw [Proc.totalD_rename_lift 0 0 P],
      fun k _ r => by
        simp only [Proc.dTaggedCount, Proc.dCountFree, hd0, Proc.dTaggedCount_rename_lift 0 0 k r P,
          Nat.zero_add]; omega,
      fun i => by
        simp only [Proc.hasReplSelfInpFree, Proc.lift]
        rw [Proc.hasReplSelfInpFree_rename_lift 0 0 P (i + 1)]; simp [show (0 : ℕ) < i + 1 by omega],
      fun k _ r => by
        simp only [Proc.hasLabeledHub, Proc.dCountFree, Proc.hasReplSelfInpFree, hd0, hr0,
          Proc.hasLabeledHub_rename_lift 0 0 k r P, Nat.zero_add, false_or]; tauto⟩
  | .nu_cong _ h, hP => by
    obtain ⟨a, b, c, d, e⟩ := Cong.dMetrics_eq h hP
    exact ⟨fun i => a (i + 1), b, fun k hk r => by simp only [Proc.dTaggedCount, a 0, c k hk r],
      fun i => d (i + 1), fun k hk r => by simp only [Proc.hasLabeledHub, a 0, d 0, e k hk r]⟩
  | .par_cong h1 h2, hP => by
    obtain ⟨a1, b1, c1, d1, e1⟩ := Cong.dMetrics_eq h1 hP.1
    obtain ⟨a2, b2, c2, d2, e2⟩ := Cong.dMetrics_eq h2 hP.2
    exact ⟨fun i => by simp [Proc.dCountFree, a1 i, a2 i], by simp [Proc.totalD, b1, b2],
      fun k hk r => by simp [Proc.dTaggedCount, c1 k hk r, c2 k hk r],
      fun i => or_congr (d1 i) (d2 i), fun k hk r => or_congr (e1 k hk r) (e2 k hk r)⟩
  | .choice_cong hM, _ => ⟨fun i => by simp [Proc.dCountFree, hM.isDOut_eq i],
      by simp [Proc.totalD, hM.isAnyDOut_eq], fun _ _ _ => rfl, fun _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  | .repl_cong hM, _ => ⟨fun _ => rfl, rfl, fun _ _ _ => rfl,
      fun i => by simp [Proc.hasReplSelfInpFree, hM.isSelfInp_eq i], fun _ _ _ => Iff.rfl⟩

/-- **Monotonicity of `d`-Metrics & Hub Labels along Reduction (`Reduces.dMetrics_mono`):**
Whenever `P.dSafe` and `Reduces P Q`:
1. `P.dCountFree i ≤ Q.dCountFree i` for every `i`,
2. `P.totalD ≤ Q.totalD`,
3. `P.hasReplSelfInpFree i → Q.hasReplSelfInpFree i` for every `i`,
4. `P.hasLabeledHub k t → Q.hasLabeledHub k t` for every `k ≥ 1` and `t : T`, and
5. If moreover `P.totalD = Q.totalD`, then `P.dCountFree i = Q.dCountFree i` for every `i` AND
   `P.dTaggedCount k t = Q.dTaggedCount k t` for every `k ≥ 1` and `t : T`. -/
theorem Reduces.dMetrics_mono {T : Type u} [DecidableEq T] {P Q : Proc T}
    (hred : Reduces P Q) (hP : P.dSafe) :
    (∀ i, P.dCountFree i ≤ Q.dCountFree i) ∧ (P.totalD ≤ Q.totalD) ∧
    (∀ i, P.hasReplSelfInpFree i → Q.hasReplSelfInpFree i) ∧
    (∀ k, 1 ≤ k → ∀ t, P.hasLabeledHub k t → Q.hasLabeledHub k t) ∧
    (P.totalD = Q.totalD → (∀ i, P.dCountFree i = Q.dCountFree i) ∧
      (∀ k, 1 ≤ k → ∀ t, P.dTaggedCount k t = Q.dTaggedCount k t)) := by
  induction hred with
  | @comm M N a _ _ _ _ _ hM hN _ _ =>
    have hM0 : M.isAnyDOut = false := by
      have ha : a ≠ .const 1 := (hN.dSafe hP.2).1
      have hmem := hM.mem_prefixes; unfold Choice.isAnyDOut
      match hp : M.prefixes with
      | [] | _ :: _ :: _ => simp
      | [π] =>
        rw [hp] at hmem; cases List.mem_singleton.mp hmem
        match a, ha with
        | .var _, _ | .const 0, _ | .const (_ + 2), _ => simp
        | .const 1, ha => exact (ha rfl).elim
    have hN0 : N.isAnyDOut = false := by
      have hmem := hN.mem_prefixes; unfold Choice.isAnyDOut
      match hp : N.prefixes with
      | [] | _ :: _ :: _ => simp
      | [π] => rw [hp] at hmem; cases List.mem_singleton.mp hmem; simp
    have htot0 : (Proc.par (.choice M) (.choice N)).totalD = 0 := by simp [Proc.totalD, hM0, hN0]
    have hdc0 : ∀ i, (Proc.par (.choice M) (.choice N)).dCountFree i = 0 := fun i =>
      Nat.eq_zero_of_le_zero (htot0 ▸ (Proc.par (.choice M) (.choice N)).dCountFree_le_totalD i)
    refine ⟨fun i => by rw [hdc0 i]; exact Nat.zero_le _, by rw [htot0]; exact Nat.zero_le _,
      fun _ h => by simp [Proc.hasReplSelfInpFree] at h,
      fun _ _ _ h => by simp [Proc.hasLabeledHub] at h, fun heq => ?_⟩
    have hQ0 : _ = 0 := heq.symm.trans htot0
    exact ⟨fun i => by rw [hdc0 i]; exact (Nat.eq_zero_of_le_zero (hQ0 ▸ Proc.dCountFree_le_totalD _ i)).symm,
      fun k hk t => (Proc.dTaggedCount_eq_zero_of_totalD_zero hk t _ hQ0).symm⟩
  | tau _ =>
    refine ⟨fun _ => Nat.zero_le _, Nat.zero_le _, fun _ h => by simp [Proc.hasReplSelfInpFree] at h,
      fun _ _ _ h => by simp [Proc.hasLabeledHub] at h, fun heq => ?_⟩
    have hQ0 : _ = 0 := heq.symm
    exact ⟨fun i => (Nat.eq_zero_of_le_zero (hQ0 ▸ Proc.dCountFree_le_totalD _ i)).symm,
      fun k hk t => (Proc.dTaggedCount_eq_zero_of_totalD_zero hk t _ hQ0).symm⟩
  | par R _ ih =>
    obtain ⟨a, b, c, d, e⟩ := ih hP.1
    refine ⟨fun i => Nat.add_le_add_right (a i) _, Nat.add_le_add_right b _,
      fun i h => h.imp (c i) id, fun k hk t h => h.imp (d k hk t) id, fun heq => ?_⟩
    obtain ⟨e1, e2⟩ := e (Nat.add_right_cancel heq)
    exact ⟨fun i => congrArg (· + R.dCountFree i) (e1 i),
      fun k hk t => congrArg (· + R.dTaggedCount k t) (e2 k hk t)⟩
  | nu _ _ ih =>
    obtain ⟨a, b, c, d, e⟩ := ih hP
    refine ⟨fun i => a (i + 1), b, fun i h => c (i + 1) h, fun k hk t h =>
        h.elim (fun ⟨rfl, hd, hr⟩ => Or.inl ⟨rfl, le_trans hd (a 0), c 0 hr⟩) (fun hin => Or.inr (d k hk t hin)),
      fun heq => let ⟨e1, e2⟩ := e heq;
        ⟨fun i => e1 (i + 1), fun k hk t => by simp [Proc.dTaggedCount, e1 0, e2 k hk t]⟩⟩
  | cong h1 hred' h2 ih =>
    have hP1 := h1.dSafe_iff.mp hP
    obtain ⟨a1, b1, c1, d1, e1⟩ := h1.dMetrics_eq hP
    obtain ⟨a2, b2, c2, d2, e2⟩ := ih hP1
    obtain ⟨a3, b3, c3, d3, e3⟩ := h2.dMetrics_eq (hred'.dSafe hP1)
    refine ⟨fun i => by rw [a1 i, ← a3 i]; exact a2 i, by rw [b1, ← b3]; exact b2,
      fun i h => (d3 i).mp (c2 i ((d1 i).mp h)),
      fun k hk t h => (e3 k hk t).mp (d2 k hk t ((e1 k hk t).mp h)), fun heq => ?_⟩
    obtain ⟨f1, f2⟩ := e2 (b1.symm.trans (heq.trans b3.symm))
    exact ⟨fun i => (a1 i).trans ((f1 i).trans (a3 i)),
      fun k hk t => (c1 k hk t).trans ((f2 k hk t).trans (c3 k hk t))⟩

/-- Multi-step preservation of `Proc.dSafe` and `Proc.hasLabeledHub` along `ReflTransGen Reduces`. -/
theorem ReflTransGen_Reduces.hasLabeledHub_mono {T : Type u} [DecidableEq T] {A B : Proc T}
    (hreach : ReflTransGen Reduces A B) (hA : A.dSafe) {k : ℕ} (hk : 1 ≤ k) {t : T}
    (hhub : A.hasLabeledHub k t) : B.dSafe ∧ B.hasLabeledHub k t := by
  induction hreach with
  | refl => exact ⟨hA, hhub⟩
  | tail _ hstep ih =>
    obtain ⟨hmid, hhubmid⟩ := ih
    exact ⟨hstep.dSafe hmid, (hstep.dMetrics_mono hmid).2.2.2.1 k hk t hhubmid⟩

end PNP.DepthBoundedPiCalculusCore

/-! ## Section 4: Depth-`2` Non-Hierarchical Witness & Strict Separation `Hierarchical ⊊ DepthBounded` -/

namespace PNP.HierarchicalPiTypeForest

open Relation
open PNP.DepthBoundedPiCalculusCore

/-- Single deadlocked `d`-counter output `d̄⟨var x⟩. 0` (`d = Name.const 1`). -/
def dOutP (x : ℕ) : Term :=
  .choice (.prefix (.out (.const 1) (.var x)) .nil)

/-- Choice guard `τ. d̄⟨var x⟩. 0` spawning a `d`-counter token on `var x`. -/
def dSpawnC (x : ℕ) : Choice Unit :=
  .prefix .tau (dOutP x)

/-- Replicated `d`-counter generator `!(τ. d̄⟨var x⟩. 0)`. -/
def dSpawnR (x : ℕ) : Term :=
  .repl (dSpawnC x)

/-- Ready output `ā⟨var x⟩. 0` (`a = Name.const 0`) requesting promotion to a hub. -/
def readyOutP (x : ℕ) : Term :=
  .choice (.prefix (.out (.const 0) (.var x)) .nil)

/-- Spoke handshake link `x̄⟨y⟩. ā⟨y⟩. 0` connecting parent hub `var x` to spoke `var y`. -/
def spokeLinkP (x y : ℕ) : Term :=
  .choice (.prefix (.out (.var x) (.var y)) (readyOutP y))

/-- Body spawned for each fresh spoke under parent hub `var x`: `νy. (x̄⟨y⟩. ā⟨y⟩. 0 ∥ !(τ. d̄⟨y⟩. 0))`. -/
def spokeSpawnBody (x : ℕ) : Term :=
  .nu () (.par (spokeLinkP (x + 1) 0) (dSpawnR 0))

/-- Choice guard `τ. spokeSpawnBody x`. -/
def spokeSpawnC (x : ℕ) : Choice Unit :=
  .prefix .tau (spokeSpawnBody x)

/-- Replicated hub receptor choice `var x(w). 0`. -/
def hubInpC (x : ℕ) : Choice Unit :=
  .prefix (.inp (.var x)) .nil

/-- Hub process spawned for channel `var x`: `!(var x(w). 0) ∥ !(τ. spokeSpawnBody x)`. -/
def hubBodyAt (x : ℕ) : Term :=
  .par (.repl (hubInpC x)) (.repl (spokeSpawnC x))

/-- Global generator choice `a(0). hubBodyAt 0`. -/
def genC : Choice Unit :=
  .prefix (.inp (.const 0)) (hubBodyAt 0)

/-- Global replicated generator `!(a(0). hubBodyAt 0)`. -/
def genP : Term :=
  .repl genC

/-- `k` parallel copies of `d̄⟨var x⟩. 0`. -/
def dOutPow (x : ℕ) : ℕ → Term
  | 0 => .nil
  | k + 1 => .par (dOutP x) (dOutPow x k)

/-- Closed ready node `νx. (ā⟨x⟩. 0 ∥ !(τ. d̄⟨x⟩. 0) ∥ (d̄⟨x⟩. 0)^k)` awaiting hub activation. -/
def readyNode (k : ℕ) : Term :=
  .nu () (.par (readyOutP 0) (.par (dSpawnR 0) (dOutPow 0 k)))

/-- **Explicit Depth-`2` Non-Hierarchical `π`-Term (`nonHierProc`, D'Osualdo & Ong 2016,
Theorem 4):** `!(a(0). (!(0(w).0) ∥ !(τ. νy. (1̄⟨y⟩. ā⟨y⟩. 0 ∥ !(τ. d̄⟨y⟩. 0))))) ∥ readyNode 1`.
Every reachable state is a forest of depth-`≤ 2` stars (hence `2`-depth-bounded), yet spokes can
detach from any hub and become independent hubs with arbitrarily large unary `d`-tags, ruling out
any finite type-forest annotation. -/
def nonHierProc : Term :=
  .par genP (readyNode 1)

/-- `nonHierProc` satisfies `Proc.dSafe`. -/
theorem nonHierProc_dSafe : nonHierProc.dSafe := by
  simp [nonHierProc, genP, genC, hubBodyAt, hubInpC, spokeSpawnC, spokeSpawnBody, spokeLinkP,
    readyOutP, dSpawnR, dSpawnC, dOutP, readyNode, dOutPow, Proc.dSafe, Choice.dSafe, Prefix.dSafe,
    Choice.isAnyDOut, Choice.prefixes]

/-- `hubBodyAt 0` substituted with `Name.var x` equals `hubBodyAt x`. -/
theorem hubBodyAt_subst_var (x : ℕ) : (hubBodyAt 0).subst (.var x) = hubBodyAt x := by
  simp [Proc.subst, hubBodyAt, hubInpC, spokeSpawnC, spokeSpawnBody, spokeLinkP, readyOutP,
    dSpawnR, dSpawnC, dOutP, Proc.rename, Choice.rename, Prefix.rename, Prefix.binders,
    substName, liftName]

/-- Lifting `spokeSpawnBody x` at cutoff `c + k`. -/
theorem spokeSpawnBody_rename_lift (c k x : ℕ) :
    Proc.rename (fun j => liftName (c + j)) k (spokeSpawnBody x) =
      spokeSpawnBody (if c + k ≤ x then x + 1 else x) := by
  by_cases h : c + k ≤ x <;>
    simp [spokeSpawnBody, spokeLinkP, readyOutP, dSpawnR, dSpawnC, dOutP, Proc.rename,
      Choice.rename, Prefix.rename, Prefix.binders, liftName, h, show ¬ c + (k + 1) ≤ 0 by omega,
      show c + (k + 1) ≤ x + 1 ↔ c + k ≤ x by omega]

/-- Swapping `k` and `k + 1` in `spokeSpawnBody x`. -/
theorem spokeSpawnBody_rename_swap (k x : ℕ) :
    Proc.rename (fun j => swapNameAt j) k (spokeSpawnBody x) =
      spokeSpawnBody (if x = k then k + 1 else if x = k + 1 then k else x) := by
  by_cases h1 : x = k
  · subst h1; simp [spokeSpawnBody, spokeLinkP, readyOutP, dSpawnR, dSpawnC,
      dOutP, Proc.rename, Choice.rename, Prefix.rename, Prefix.binders, swapNameAt]
  by_cases h2 : x = k + 1
  · subst h2; simp [spokeSpawnBody, spokeLinkP, readyOutP, dSpawnR, dSpawnC,
      dOutP, Proc.rename, Choice.rename, Prefix.rename, Prefix.binders, swapNameAt]
  simp [spokeSpawnBody, spokeLinkP, readyOutP, dSpawnR, dSpawnC, dOutP, Proc.rename,
    Choice.rename, Prefix.rename, Prefix.binders, swapNameAt, h1, h2]

/-- Unlifting `spokeSpawnBody x` at cutoff `c + k`. -/
theorem spokeSpawnBody_rename_unlift (c k x : ℕ) :
    Proc.rename (fun j => unliftName (c + j)) k (spokeSpawnBody x) =
      spokeSpawnBody (if c + k < x then x - 1 else x) := by
  by_cases h : c + k < x
  · simp [spokeSpawnBody, spokeLinkP, readyOutP, dSpawnR, dSpawnC, dOutP, Proc.rename,
      Choice.rename, Prefix.rename, Prefix.binders, unliftName, h, show ¬ c + (k + 1) < 0 by omega,
      show c + (k + 1) < x + 1 by omega, show x + 1 - 1 = x - 1 + 1 by omega]
  · simp [spokeSpawnBody, spokeLinkP, readyOutP, dSpawnR, dSpawnC, dOutP, Proc.rename,
      Choice.rename, Prefix.rename, Prefix.binders, unliftName, h, show ¬ c + (k + 1) < 0 by omega,
      show ¬ c + (k + 1) < x + 1 by omega]

/-- Unlifting `dOutP x`, `readyOutP x`, and `hubBodyAt 0`. -/
theorem dOutP_rename_unlift (c k x : ℕ) :
    Proc.rename (fun j => unliftName (c + j)) k (dOutP x) =
      dOutP (if c + k < x then x - 1 else x) := by
  by_cases h : c + k < x <;> simp [dOutP, Proc.rename, Choice.rename, Prefix.rename, unliftName, h]

/-- Unlifting `readyOutP x` at cutoff `c + k`. -/
theorem readyOutP_rename_unlift (c k x : ℕ) :
    Proc.rename (fun j => unliftName (c + j)) k (readyOutP x) =
      readyOutP (if c + k < x then x - 1 else x) := by
  by_cases h : c + k < x <;> simp [readyOutP, Proc.rename, Choice.rename, Prefix.rename, unliftName, h]

/-- Unlifting `hubBodyAt 0` at cutoff `c + (k + 1)` fixes it. -/
theorem hubBodyAt0_rename_unlift (c k : ℕ) :
    Proc.rename (fun j => unliftName (c + j)) (k + 1) (hubBodyAt 0) = hubBodyAt 0 := by
  simp [hubBodyAt, hubInpC, spokeSpawnC, spokeSpawnBody, spokeLinkP, readyOutP, dSpawnR, dSpawnC,
    dOutP, Proc.rename, Choice.rename, Prefix.rename, Prefix.binders, unliftName,
    show ¬ c + (k + 1) < 0 by omega, show ¬ c + (k + 1 + 1) < 0 by omega,
    show ¬ c + (k + 1 + 1) < 1 by omega]

/-- Lifting `dOutP x` at cutoff `c + k`. -/
theorem dOutP_rename_lift (c k x : ℕ) :
    Proc.rename (fun j => liftName (c + j)) k (dOutP x) =
      dOutP (if c + k ≤ x then x + 1 else x) := by
  by_cases h : c + k ≤ x <;> simp [dOutP, Proc.rename, Choice.rename, Prefix.rename, liftName, h]

/-- Swapping `k` and `k + 1` in `dOutP x`. -/
theorem dOutP_rename_swap (k x : ℕ) :
    Proc.rename (fun j => swapNameAt j) k (dOutP x) =
      dOutP (if x = k then k + 1 else if x = k + 1 then k else x) := by
  dsimp only [dOutP, Proc.rename, Choice.rename, Prefix.rename, swapNameAt]; split_ifs <;> rfl

/-- Lifting `readyOutP x` at cutoff `c + k`. -/
theorem readyOutP_rename_lift (c k x : ℕ) :
    Proc.rename (fun j => liftName (c + j)) k (readyOutP x) =
      readyOutP (if c + k ≤ x then x + 1 else x) := by
  by_cases h : c + k ≤ x <;> simp [readyOutP, Proc.rename, Choice.rename, Prefix.rename, liftName, h]

/-- Swapping `k` and `k + 1` in `readyOutP x`. -/
theorem readyOutP_rename_swap (k x : ℕ) :
    Proc.rename (fun j => swapNameAt j) k (readyOutP x) =
      readyOutP (if x = k then k + 1 else if x = k + 1 then k else x) := by
  dsimp only [readyOutP, Proc.rename, Choice.rename, Prefix.rename, swapNameAt]; split_ifs <;> rfl

/-- Lifting `hubBodyAt 0` at cutoff `c + (k + 1)` fixes it. -/
theorem hubBodyAt0_rename_lift (c k : ℕ) :
    Proc.rename (fun j => liftName (c + j)) (k + 1) (hubBodyAt 0) = hubBodyAt 0 := by
  simp [hubBodyAt, hubInpC, spokeSpawnC, spokeSpawnBody, spokeLinkP, readyOutP, dSpawnR, dSpawnC,
    dOutP, Proc.rename, Choice.rename, Prefix.rename, Prefix.binders, liftName,
    show ¬ c + (k + 1) ≤ 0 by omega, show ¬ c + (k + 1 + 1) ≤ 0 by omega,
    show ¬ c + (k + 1 + 1) ≤ 1 by omega]

/-- Swapping at index `k + 1` in `hubBodyAt 0` fixes it. -/
theorem hubBodyAt0_rename_swap (k : ℕ) :
    Proc.rename (fun j => swapNameAt j) (k + 1) (hubBodyAt 0) = hubBodyAt 0 := by
  simp [hubBodyAt, hubInpC, spokeSpawnC, spokeSpawnBody, spokeLinkP, readyOutP, dSpawnR, dSpawnC,
    dOutP, Proc.rename, Choice.rename, Prefix.rename, Prefix.binders, swapNameAt]

/-- Top-level `(π, P)` summands of a plain choice `Choice Unit`. -/
def choiceSummands : Choice Unit → List (Prefix × Term)
  | .nil => []
  | .prefix π P => [(π, P)]
  | .sum M N => choiceSummands M ++ choiceSummands N

/-- `choiceSummands` under `Choice.rename`. -/
theorem choiceSummands_rename (f : ℕ → Name → Name) (k : ℕ) : (M : Choice Unit) →
    choiceSummands (Choice.rename f k M) =
      (choiceSummands M).map (fun p => (p.1.rename f k, Proc.rename f (k + p.1.binders) p.2))
  | .nil => rfl
  | .prefix _ _ => rfl
  | .sum M N => by
    simp only [Choice.rename, choiceSummands, List.map_append]
    rw [choiceSummands_rename f k M, choiceSummands_rename f k N]

/-- Mapping `Prod.fst` over `choiceSummands M` recovers `M.prefixes`. -/
theorem choiceSummands_map_fst : (M : Choice Unit) → (choiceSummands M).map Prod.fst = M.prefixes
  | .nil => rfl
  | .prefix _ _ => rfl
  | .sum M N => by
    simp only [choiceSummands, Choice.prefixes, List.map_append]
    rw [choiceSummands_map_fst M, choiceSummands_map_fst N]

/-- Any offered branch belongs to `choiceSummands M`. -/
theorem Choice.Offers.mem_choiceSummands {M : Choice Unit} {π : Prefix} {P : Term} :
    M.Offers π P → (π, P) ∈ choiceSummands M
  | .prefix _ _ => by simp [choiceSummands]
  | .left _ h => List.mem_append_left _ (Choice.Offers.mem_choiceSummands h)
  | .right _ h => List.mem_append_right _ (Choice.Offers.mem_choiceSummands h)

/-- `ChoiceCong` preserves empty and singleton `choiceSummands` up to `Cong` on continuations. -/
theorem ChoiceCong.summands_equiv {M N : Choice Unit} : ChoiceCong M N →
    (choiceSummands M = [] ↔ choiceSummands N = []) ∧
    (∀ π P, choiceSummands M = [(π, P)] → ∃ P', choiceSummands N = [(π, P')] ∧ Cong P P') ∧
    (∀ π P, choiceSummands N = [(π, P)] → ∃ P', choiceSummands M = [(π, P')] ∧ Cong P' P)
  | .refl _ => ⟨Iff.rfl, fun _ P h => ⟨P, h, .refl P⟩, fun _ P h => ⟨P, h, .refl P⟩⟩
  | .symm h => by
    obtain ⟨he, hf, hb⟩ := ChoiceCong.summands_equiv h
    exact ⟨he.symm, fun π P hs => let ⟨P', hs', hc⟩ := hb π P hs; ⟨P', hs', hc.symm⟩,
      fun π P hs => let ⟨P', hs', hc⟩ := hf π P hs; ⟨P', hs', hc.symm⟩⟩
  | .trans h₁ h₂ => by
    obtain ⟨e₁, f₁, b₁⟩ := ChoiceCong.summands_equiv h₁
    obtain ⟨e₂, f₂, b₂⟩ := ChoiceCong.summands_equiv h₂
    exact ⟨e₁.trans e₂,
      fun π P hs => let ⟨P₁, hs₁, c₁⟩ := f₁ π P hs; let ⟨P₂, hs₂, c₂⟩ := f₂ π P₁ hs₁; ⟨P₂, hs₂, c₁.trans c₂⟩,
      fun π P hs => let ⟨P₁, hs₁, c₁⟩ := b₂ π P hs; let ⟨P₂, hs₂, c₂⟩ := b₁ π P₁ hs₁; ⟨P₂, hs₂, c₂.trans c₁⟩⟩
  | .sum_comm M N => by
    have hsw : ∀ (A B : Choice Unit) π P, choiceSummands A ++ choiceSummands B = [(π, P)] →
        choiceSummands B ++ choiceSummands A = [(π, P)] := fun A B π P hs => by
      cases hA : choiceSummands A with
      | nil => simp [hA] at hs ⊢; exact hs
      | cons _ _ =>
        rw [hA] at hs; simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at hs
        rcases hs with ⟨rfl, rfl, hB⟩; simp [hB]
    exact ⟨by simp [choiceSummands, and_comm], fun π P hs => ⟨P, hsw M N π P hs, .refl P⟩,
      fun π P hs => ⟨P, hsw N M π P hs, .refl P⟩⟩
  | .sum_assoc _ _ _ => ⟨by simp [choiceSummands, List.append_assoc],
      fun _ P hs => ⟨P, by simpa [choiceSummands, List.append_assoc] using hs, .refl P⟩,
      fun _ P hs => ⟨P, by simpa [choiceSummands, List.append_assoc] using hs, .refl P⟩⟩
  | .sum_nil _ => ⟨by simp [choiceSummands],
      fun _ P hs => ⟨P, by simpa [choiceSummands] using hs, .refl P⟩,
      fun _ P hs => ⟨P, by simpa [choiceSummands] using hs, .refl P⟩⟩
  | .sum_cong (M := M) (M' := M') (N := N) (N' := N') h₁ h₂ => by
    obtain ⟨e₁, f₁, b₁⟩ := ChoiceCong.summands_equiv h₁
    obtain ⟨e₂, f₂, b₂⟩ := ChoiceCong.summands_equiv h₂
    refine ⟨by simp [choiceSummands, e₁, e₂], fun π P hs => ?_, fun π P hs => ?_⟩
    · simp only [choiceSummands] at hs ⊢
      cases hM : choiceSummands M with
      | nil =>
        rw [hM, List.nil_append] at hs; obtain ⟨P', hs', hc⟩ := f₂ π P hs
        exact ⟨P', by rw [e₁.mp hM, List.nil_append, hs'], hc⟩
      | cons _ _ =>
        rw [hM, List.cons_append] at hs; simp only [List.cons.injEq, List.append_eq_nil_iff] at hs
        rcases hs with ⟨rfl, rfl, hN⟩; obtain ⟨P', hs', hc⟩ := f₁ π P hM
        exact ⟨P', by rw [hs', e₂.mp hN, List.append_nil], hc⟩
    · simp only [choiceSummands] at hs ⊢
      cases hM : choiceSummands M' with
      | nil =>
        rw [hM, List.nil_append] at hs; obtain ⟨P', hs', hc⟩ := b₂ π P hs
        exact ⟨P', by rw [e₁.mpr hM, List.nil_append, hs'], hc⟩
      | cons _ _ =>
        rw [hM, List.cons_append] at hs; simp only [List.cons.injEq, List.append_eq_nil_iff] at hs
        rcases hs with ⟨rfl, rfl, hN⟩; obtain ⟨P', hs', hc⟩ := b₁ π P hM
        exact ⟨P', by rw [hs', e₂.mpr hN, List.append_nil], hc⟩
  | .prefix_cong _ hP =>
    ⟨by simp [choiceSummands],
      fun _ _ hs => by simp [choiceSummands] at hs; rcases hs with ⟨rfl, rfl⟩; exact ⟨_, rfl, hP⟩,
      fun _ _ hs => by simp [choiceSummands] at hs; rcases hs with ⟨rfl, rfl⟩; exact ⟨_, rfl, hP⟩⟩

/-- Catalog of the 7 active branch shapes reachable from `nonHierProc` (modulo `Cong` on
continuations). -/
def BranchKind (π : Prefix) (P : Term) : Prop :=
  (π = .inp (.const 0) ∧ Cong P (hubBodyAt 0)) ∨
  (∃ x, π = .out (.const 0) (.var x) ∧ Cong P .nil) ∨
  (∃ x, π = .inp (.var x) ∧ Cong P .nil) ∨
  (∃ x, π = .tau ∧ Cong P (spokeSpawnBody x)) ∨
  (∃ x, π = .tau ∧ Cong P (dOutP x)) ∨
  (∃ x, π = .out (.const 1) (.var x) ∧ Cong P .nil) ∨
  (∃ x y, x ≠ y ∧ π = .out (.var x) (.var y) ∧ Cong P (readyOutP y))

/-- Whether a prefix is a spoke-link output `.out (.var _) (.var _)`. -/
def isLinkPrefix : Prefix → Bool
  | .out (.var _) (.var _) => true
  | _ => false

/-- `BranchKind` is closed under structural congruence on the continuation. -/
theorem BranchKind.of_cong {π : Prefix} {P Q : Term} (h : Cong Q P) (hb : BranchKind π P) :
    BranchKind π Q := by
  rcases hb with ⟨rfl, hc⟩ | ⟨x, rfl, hc⟩ | ⟨x, rfl, hc⟩ | ⟨x, rfl, hc⟩ | ⟨x, rfl, hc⟩ |
      ⟨x, rfl, hc⟩ | ⟨x, y, hne, rfl, hc⟩
  · exact .inl ⟨rfl, h.trans hc⟩
  · exact .inr (.inl ⟨x, rfl, h.trans hc⟩)
  · exact .inr (.inr (.inl ⟨x, rfl, h.trans hc⟩))
  · exact .inr (.inr (.inr (.inl ⟨x, rfl, h.trans hc⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨x, rfl, h.trans hc⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨x, rfl, h.trans hc⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨x, y, hne, rfl, h.trans hc⟩)))))

/-- `BranchKind` is preserved by `lift` renaming. -/
theorem BranchKind.rename_lift {π : Prefix} {P : Term} (c k : ℕ) (hb : BranchKind π P) :
    BranchKind (π.rename (fun j => liftName (c + j)) k)
      (Proc.rename (fun j => liftName (c + j)) (k + π.binders) P) := by
  let lf (x : ℕ) : ℕ := if c + k ≤ x then x + 1 else x
  have hlf : ∀ x, liftName (c + k) (.var x) = .var (lf x) := fun x => by dsimp [liftName, lf]; split_ifs <;> rfl
  rcases hb with ⟨rfl, hc⟩ | ⟨x, rfl, hc⟩ | ⟨x, rfl, hc⟩ | ⟨x, rfl, hc⟩ | ⟨x, rfl, hc⟩ |
      ⟨x, rfl, hc⟩ | ⟨x, y, hne, rfl, hc⟩
  · exact .inl ⟨rfl, by simpa [Prefix.binders, hubBodyAt0_rename_lift] using Cong.rename_lift c (k + 1) hc⟩
  · exact .inr (.inl ⟨lf x, by dsimp [Prefix.rename]; rw [hlf]; rfl,
      by simpa [Prefix.binders, Proc.rename] using Cong.rename_lift c k hc⟩)
  · exact .inr (.inr (.inl ⟨lf x, by simp [Prefix.rename, hlf],
      by simpa [Prefix.binders, Proc.rename] using Cong.rename_lift c (k + 1) hc⟩))
  · exact .inr (.inr (.inr (.inl ⟨lf x, rfl,
      by simpa [Prefix.binders, spokeSpawnBody_rename_lift] using Cong.rename_lift c k hc⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨lf x, rfl,
      by simpa [Prefix.binders, dOutP_rename_lift] using Cong.rename_lift c k hc⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨lf x, by dsimp [Prefix.rename]; rw [hlf]; rfl,
      by simpa [Prefix.binders, Proc.rename] using Cong.rename_lift c k hc⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨lf x, lf y, by dsimp [lf]; split_ifs <;> omega,
      by simp [Prefix.rename, hlf], by simpa [Prefix.binders, readyOutP_rename_lift] using Cong.rename_lift c k hc⟩)))))

/-- `BranchKind` is preserved by `swap` renaming. -/
theorem BranchKind.rename_swap {π : Prefix} {P : Term} (k : ℕ) (hb : BranchKind π P) :
    BranchKind (π.rename (fun j => swapNameAt j) k)
      (Proc.rename (fun j => swapNameAt j) (k + π.binders) P) := by
  let sw (x : ℕ) : ℕ := if x = k then k + 1 else if x = k + 1 then k else x
  have hswV : ∀ x, swapNameAt k (.var x) = .var (sw x) := fun x => by dsimp [swapNameAt, sw]; split_ifs <;> rfl
  rcases hb with ⟨rfl, hc⟩ | ⟨x, rfl, hc⟩ | ⟨x, rfl, hc⟩ | ⟨x, rfl, hc⟩ | ⟨x, rfl, hc⟩ |
      ⟨x, rfl, hc⟩ | ⟨x, y, hne, rfl, hc⟩
  · exact .inl ⟨rfl, by simpa [Prefix.binders, hubBodyAt0_rename_swap] using Cong.rename_swap (k + 1) hc⟩
  · exact .inr (.inl ⟨sw x, by dsimp [Prefix.rename]; rw [hswV]; rfl,
      by simpa [Prefix.binders, Proc.rename] using Cong.rename_swap k hc⟩)
  · exact .inr (.inr (.inl ⟨sw x, by simp [Prefix.rename, hswV],
      by simpa [Prefix.binders, Proc.rename] using Cong.rename_swap (k + 1) hc⟩))
  · exact .inr (.inr (.inr (.inl ⟨sw x, rfl,
      by simpa [Prefix.binders, spokeSpawnBody_rename_swap] using Cong.rename_swap k hc⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨sw x, rfl,
      by simpa [Prefix.binders, dOutP_rename_swap] using Cong.rename_swap k hc⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨sw x, by dsimp [Prefix.rename]; rw [hswV]; rfl,
      by simpa [Prefix.binders, Proc.rename] using Cong.rename_swap k hc⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨sw x, sw y, by dsimp [sw]; split_ifs <;> omega,
      by simp [Prefix.rename, hswV], by simpa [Prefix.binders, readyOutP_rename_swap] using Cong.rename_swap k hc⟩)))))

/-- A `Choice Unit` is `GoodChoice isRepl` iff it is empty or a single `BranchKind` branch (with
no spoke-link prefix when `isRepl = true`). -/
def GoodChoice (isRepl : Bool) (M : Choice Unit) : Prop :=
  choiceSummands M = [] ∨
  ∃ π P, choiceSummands M = [(π, P)] ∧ BranchKind π P ∧ (isRepl = true → isLinkPrefix π = false)

/-- `ChoiceCong` preserves `GoodChoice`. -/
theorem ChoiceCong.goodChoice_iff {M N : Choice Unit} (h : ChoiceCong M N) (b : Bool) :
    GoodChoice b M ↔ GoodChoice b N := by
  obtain ⟨he, hf, hb⟩ := ChoiceCong.summands_equiv h
  exact ⟨fun hM => hM.elim (fun h0 => .inl (he.mp h0)) (fun ⟨π, P, hs, hk, hnr⟩ =>
      let ⟨P', hs', hc⟩ := hf π P hs; .inr ⟨π, P', hs', hk.of_cong hc.symm, hnr⟩),
    fun hN => hN.elim (fun h0 => .inl (he.mpr h0)) (fun ⟨π, P, hs, hk, hnr⟩ =>
      let ⟨P', hs', hc⟩ := hb π P hs; .inr ⟨π, P', hs', hk.of_cong hc, hnr⟩)⟩

/-- Left-inverting `BranchKind` under `lift` renaming via `unliftName`. -/
theorem BranchKind.of_rename_lift {π : Prefix} {P : Term} (c k : ℕ)
    (hb : BranchKind (π.rename (fun j => liftName (c + j)) k)
      (Proc.rename (fun j => liftName (c + j)) (k + π.binders) P)) :
    BranchKind π P := by
  have hpc : ∀ n a, liftName (c + k) a = .const n → a = .const n := fun n a h => by
    cases a with | const _ => simpa [liftName] using h | var i => by_cases hi : c + k ≤ i <;> simp [liftName, hi] at h
  have hpv : ∀ a y, liftName (c + k) a = .var y →
      ∃ x, a = .var x ∧ y = if c + k ≤ x then x + 1 else x := fun a y h => by
    cases a with | const _ => cases h | var x =>
      refine ⟨x, rfl, ?_⟩; dsimp [liftName] at h; split_ifs at h with hx <;> cases h <;> simp [hx]
  rcases hb with ⟨hπ, hc⟩ | ⟨y, hπ, hc⟩ | ⟨y, hπ, hc⟩ | ⟨y, hπ, hc⟩ | ⟨y, hπ, hc⟩ |
      ⟨y, hπ, hc⟩ | ⟨x', y', hne, hπ, hc⟩
  · cases π with | out _ _ | tau => cases hπ | inp a =>
      have := hpc 0 a (Prefix.inp.inj hπ); subst this
      have hc' := Cong.rename_unlift c (k + 1) hc
      simp only [Prefix.binders] at hc'; rw [Proc.rename_unlift_lift, hubBodyAt0_rename_unlift] at hc'
      exact .inl ⟨rfl, hc'⟩
  · cases π with | inp _ | tau => cases hπ | out a b =>
      have := hpc 0 a (Prefix.out.inj hπ).1; subst this; obtain ⟨x, rfl, _⟩ := hpv b y (Prefix.out.inj hπ).2
      have hc' := Cong.rename_unlift c k hc; simp only [Prefix.binders, Nat.add_zero] at hc'
      rw [Proc.rename_unlift_lift] at hc'; exact .inr (.inl ⟨x, rfl, hc'⟩)
  · cases π with | out _ _ | tau => cases hπ | inp a =>
      obtain ⟨x, rfl, _⟩ := hpv a y (Prefix.inp.inj hπ)
      have hc' := Cong.rename_unlift c (k + 1) hc; simp only [Prefix.binders] at hc'
      rw [Proc.rename_unlift_lift] at hc'; exact .inr (.inr (.inl ⟨x, rfl, hc'⟩))
  · cases π with | inp _ | out _ _ => cases hπ | tau =>
      have hc' := Cong.rename_unlift c k hc; simp only [Prefix.binders, Nat.add_zero] at hc'
      rw [Proc.rename_unlift_lift, spokeSpawnBody_rename_unlift] at hc'
      exact .inr (.inr (.inr (.inl ⟨_, rfl, hc'⟩)))
  · cases π with | inp _ | out _ _ => cases hπ | tau =>
      have hc' := Cong.rename_unlift c k hc; simp only [Prefix.binders, Nat.add_zero] at hc'
      rw [Proc.rename_unlift_lift, dOutP_rename_unlift] at hc'
      exact .inr (.inr (.inr (.inr (.inl ⟨_, rfl, hc'⟩))))
  · cases π with | inp _ | tau => cases hπ | out a b =>
      have := hpc 1 a (Prefix.out.inj hπ).1; subst this; obtain ⟨x, rfl, _⟩ := hpv b y (Prefix.out.inj hπ).2
      have hc' := Cong.rename_unlift c k hc; simp only [Prefix.binders, Nat.add_zero] at hc'
      rw [Proc.rename_unlift_lift] at hc'; exact .inr (.inr (.inr (.inr (.inr (.inl ⟨x, rfl, hc'⟩)))))
  · cases π with | inp _ | tau => cases hπ | out a b =>
      obtain ⟨x, rfl, hx⟩ := hpv a x' (Prefix.out.inj hπ).1
      obtain ⟨y, rfl, hy⟩ := hpv b y' (Prefix.out.inj hπ).2
      have hc' := Cong.rename_unlift c k hc; simp only [Prefix.binders, Nat.add_zero] at hc'
      rw [Proc.rename_unlift_lift, readyOutP_rename_unlift] at hc'
      rw [show (if c + k < y' then y' - 1 else y') = y by subst hy; split_ifs <;> omega] at hc'
      exact .inr (.inr (.inr (.inr (.inr (.inr ⟨x, y, fun h => hne (by rw [hx, hy, h]), rfl, hc'⟩)))))

/-- `GoodChoice` is invariant under `lift` renaming. -/
theorem GoodChoice.rename_lift_iff (c k : ℕ) (b : Bool) (M : Choice Unit) :
    GoodChoice b (Choice.rename (fun j => liftName (c + j)) k M) ↔ GoodChoice b M := by
  have hlink : ∀ π : Prefix, isLinkPrefix (π.rename (fun j => liftName (c + j)) k) = isLinkPrefix π := fun π => by
    cases π with | inp _ | tau => rfl | out a b' =>
      cases a with | const _ => rfl | var _ => cases b' <;> (dsimp [Prefix.rename, liftName]; split_ifs <;> rfl)
  refine ⟨?_, fun h => h.elim (fun h0 => .inl (by rw [choiceSummands_rename, h0]; rfl))
      (fun ⟨π, P, hs, hk, hnr⟩ => .inr ⟨_, _, by rw [choiceSummands_rename, hs]; rfl,
        hk.rename_lift c k, fun hb => by rw [hlink π]; exact hnr hb⟩)⟩
  rintro (h0 | ⟨_, _, hs', hk', hnr'⟩)
  · rw [choiceSummands_rename, List.map_eq_nil_iff] at h0; exact .inl h0
  · rw [choiceSummands_rename] at hs'
    match hM : choiceSummands M with
    | [] | _ :: _ :: _ => rw [hM] at hs'; simp at hs'
    | [(π, P)] =>
      rw [hM] at hs'; simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hs'
      rcases hs' with ⟨rfl, rfl⟩
      exact .inr ⟨π, P, hM, BranchKind.of_rename_lift c k hk', fun hb => by rw [← hlink π]; exact hnr' hb⟩

/-- `GoodChoice` is invariant under `swap` renaming. -/
theorem GoodChoice.rename_swap_iff (k : ℕ) (b : Bool) (M : Choice Unit) :
    GoodChoice b (Choice.rename (fun j => swapNameAt j) k M) ↔ GoodChoice b M := by
  have hfwd : ∀ N : Choice Unit, GoodChoice b N → GoodChoice b (Choice.rename (fun j => swapNameAt j) k N) := by
    rintro N (h0 | ⟨π, P, hs, hk, hnr⟩)
    · exact .inl (by rw [choiceSummands_rename, h0]; rfl)
    · refine .inr ⟨_, _, by rw [choiceSummands_rename, hs]; rfl, hk.rename_swap k, fun hb => ?_⟩
      have := hnr hb
      cases π with | inp _ | tau => rfl | out a b' =>
        cases a with | const _ => rfl | var _ =>
          cases b' with
          | const _ => dsimp [Prefix.rename, swapNameAt]; split_ifs <;> rfl
          | var _ => simp [isLinkPrefix] at this
  refine ⟨fun h => ?_, hfwd M⟩
  have h2 := hfwd _ h
  rwa [Proc.choice.inj (Proc.rename_swap_swap k (.choice M))] at h2

/-- Whether `M` is a spoke-link choice targeting `var y` (i.e. `M.prefixes = [.out (.var _) (.var y)]`). -/
def _root_.PNP.DepthBoundedPiCalculusCore.Choice.isLinkTo (y : ℕ) (M : Choice Unit) : Bool :=
  match M.prefixes with
  | [.out (.var _) (.var j)] => decide (j = y)
  | _ => false

/-- Number of active spoke-link choices targeting free variable `y`. -/
def _root_.PNP.DepthBoundedPiCalculusCore.Proc.linkIn : Term → ℕ → ℕ
  | .nil, _ | .repl _, _ => 0
  | .nu () P, y => P.linkIn (y + 1)
  | .par P Q, y => P.linkIn y + Q.linkIn y
  | .choice M, y => if M.isLinkTo y then 1 else 0

/-- Whether a single choice `M` uses `var x` in a hub role (ready output, self-input, outgoing
spoke-link source, or `τ. spokeSpawnBody x`). -/
def _root_.PNP.DepthBoundedPiCalculusCore.Choice.hubUses (x : ℕ) (M : Choice Unit) : Prop :=
  ∃ π P, choiceSummands M = [(π, P)] ∧
    (π = .out (.const 0) (.var x) ∨ π = .inp (.var x) ∨
      (∃ y, π = .out (.var x) (.var y)) ∨ (π = .tau ∧ Cong P (spokeSpawnBody x)))

/-- Whether `P` uses free variable `x` in any active hub role. -/
def _root_.PNP.DepthBoundedPiCalculusCore.Proc.hubUses : Term → ℕ → Prop
  | .nil, _ => False
  | .nu () P, x => P.hubUses (x + 1)
  | .par P Q, x => P.hubUses x ∨ Q.hubUses x
  | .choice M, x | .repl M, x => M.hubUses x

/-- Every active choice/replication component of `P` satisfies `GoodChoice`. -/
def _root_.PNP.DepthBoundedPiCalculusCore.Proc.allGood : Term → Prop
  | .nil => True
  | .nu () P => P.allGood
  | .par P Q => P.allGood ∧ Q.allGood
  | .choice M => GoodChoice false M
  | .repl M => GoodChoice true M

/-- **Star-Forest Invariant (`StarValid`):** every active component is in the 7-shape catalog,
every variable (free or bound by an active `ν`) has at most one incoming spoke-link, and no
variable with an incoming spoke-link is simultaneously used in any hub role. -/
def StarValid : Term → Prop
  | .nil => True
  | .choice M => GoodChoice false M
  | .repl M => GoodChoice true M
  | .par P Q => P.allGood ∧ Q.allGood ∧
      (∀ v, (Proc.par P Q).linkIn v ≤ 1 ∧ ((Proc.par P Q).linkIn v = 1 → ¬ (Proc.par P Q).hubUses v)) ∧
      StarValid P ∧ StarValid Q
  | .nu () P => StarValid P

private theorem StarValid.allGood : {P : Term} → StarValid P → P.allGood
  | .nil, _ => trivial
  | .nu () P, h => StarValid.allGood (P := P) h
  | .par _ _, h => ⟨h.1, h.2.1⟩
  | .choice _, h => h
  | .repl _, h => h

private theorem StarValid.link_bound : {P : Term} → StarValid P →
    ∀ v, P.linkIn v ≤ 1 ∧ (P.linkIn v = 1 → ¬ P.hubUses v)
  | .nil, _, _ => ⟨Nat.zero_le _, by simp [Proc.linkIn]⟩
  | .nu () P, h, v => StarValid.link_bound (P := P) h (v + 1)
  | .par _ _, h, v => h.2.2.1 v
  | .repl _, _, _ => ⟨Nat.zero_le _, by simp [Proc.linkIn]⟩
  | .choice M, h, v => by
    constructor
    · simp only [Proc.linkIn]; split_ifs <;> omega
    · intro h1 hhub
      simp only [Proc.linkIn] at h1
      have hlt : M.isLinkTo v = true := by
        cases hm : M.isLinkTo v <;> simp [hm] at h1; rfl
      rcases hhub with ⟨π, P', hs, hcase⟩
      have hpf : M.prefixes = [π] := by
        rw [← choiceSummands_map_fst M, hs]; rfl
      unfold Choice.isLinkTo at hlt
      rw [hpf] at hlt
      rcases h with h0 | ⟨π₀, P₀, hs₀, hbk, _⟩
      · rw [h0] at hs; cases hs
      · rw [hs₀] at hs; cases hs
        rcases hbk with ⟨rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ |
            ⟨_, rfl, _⟩ | ⟨x, y, hne, rfl, _⟩
        all_goals try (simp at hlt)
        subst hlt
        rcases hcase with hc | hc | ⟨_, hc⟩ | ⟨hc, _⟩
        · cases hc
        · cases hc
        · exact hne (Name.var.inj (Prefix.out.inj hc).1)
        · cases hc

private theorem choiceCong_isLinkTo_eq {M N : Choice Unit} (h : ChoiceCong M N) (y : ℕ) :
    M.isLinkTo y = N.isLinkTo y := by
  rcases perm_eq_or_ge2 h.prefixes_perm with heq | ⟨_, _, _, _, _, _, h1, h2⟩ <;>
    simp [Choice.isLinkTo, *]

private theorem ChoiceCong.hubUses_iff {M N : Choice Unit} (h : ChoiceCong M N) (x : ℕ) :
    M.hubUses x ↔ N.hubUses x := by
  obtain ⟨_, hf, hb⟩ := ChoiceCong.summands_equiv h
  refine ⟨fun ⟨π, P, hs, hc⟩ => let ⟨P', hs', hP⟩ := hf π P hs;
      ⟨π, P', hs', hc.imp id (fun h => h.imp id (fun h => h.imp id (fun ⟨rfl, hc'⟩ => ⟨rfl, hP.symm.trans hc'⟩)))⟩,
    fun ⟨π, P, hs, hc⟩ => let ⟨P', hs', hP⟩ := hb π P hs;
      ⟨π, P', hs', hc.imp id (fun h => h.imp id (fun h => h.imp id (fun ⟨rfl, hc'⟩ => ⟨rfl, hP.trans hc'⟩)))⟩⟩

private theorem Choice.isLinkTo_rename_lift (c k y : ℕ) (M : Choice Unit) :
    (Choice.rename (fun j => liftName (c + j)) k M).isLinkTo y =
      if y = c + k then false else if c + k < y then M.isLinkTo (y - 1) else M.isLinkTo y := by
  unfold Choice.isLinkTo; rw [Choice.prefixes_rename]
  match M.prefixes with
  | [] | _ :: _ :: _ => simp
  | [.inp _] | [.tau] | [.out (.const _) _] => simp [Prefix.rename, liftName]
  | [.out (.var i) (.const _)] => by_cases hi : c + k ≤ i <;> simp [Prefix.rename, liftName, hi]
  | [.out (.var i) (.var j)] =>
    by_cases hi : c + k ≤ i <;> by_cases hj : c + k ≤ j <;>
      simp only [List.map_cons, List.map_nil, Prefix.rename, liftName, hi, hj, ↓reduceIte] <;>
      (by_cases h1 : y = c + k <;> by_cases h2 : c + k < y <;>
        simp [h1, h2, decide_eq_decide] <;> try omega)

private theorem Choice.isLinkTo_rename_swap (k y : ℕ) (M : Choice Unit) :
    (Choice.rename (fun j => swapNameAt j) k M).isLinkTo y =
      M.isLinkTo (if y = k then k + 1 else if y = k + 1 then k else y) := by
  unfold Choice.isLinkTo; rw [Choice.prefixes_rename]
  let sw (n : ℕ) : ℕ := if n = k then k + 1 else if n = k + 1 then k else n
  have hsw : ∀ n, swapNameAt k (.var n) = .var (sw n) := fun n => by
    dsimp only [swapNameAt, sw]; split_ifs <;> rfl
  match M.prefixes with
  | [] | _ :: _ :: _ => simp
  | [.inp _] | [.tau] | [.out (.const _) _] => simp [Prefix.rename, swapNameAt]
  | [.out (.var _) (.const _)] => simp [Prefix.rename, swapNameAt]
  | [.out (.var _) (.var j)] =>
    simp only [List.map_cons, List.map_nil, Prefix.rename, hsw, decide_eq_decide]
    dsimp only [sw]; split_ifs <;> omega

private theorem Choice.hubUses_rename_lift (c k x : ℕ) (M : Choice Unit) :
    (Choice.rename (fun j => liftName (c + j)) k M).hubUses x ↔
      if x = c + k then False else if c + k < x then M.hubUses (x - 1) else M.hubUses x := by
  unfold Choice.hubUses; rw [choiceSummands_rename]
  match hM : choiceSummands M with
  | [] | _ :: _ :: _ => simp
  | [(π, P)] =>
    have heq1 : ∀ (π' : Prefix) (P' : Term) (z : ℕ),
        (∃ π₀ P₀, [(π', P')] = [(π₀, P₀)] ∧
          (π₀ = .out (.const 0) (.var z) ∨ π₀ = .inp (.var z) ∨
            (∃ y, π₀ = .out (.var z) (.var y)) ∨ (π₀ = .tau ∧ Cong P₀ (spokeSpawnBody z)))) ↔
        (π' = .out (.const 0) (.var z) ∨ π' = .inp (.var z) ∨
          (∃ y, π' = .out (.var z) (.var y)) ∨ (π' = .tau ∧ Cong P' (spokeSpawnBody z))) :=
      fun π' P' z => ⟨fun ⟨_, _, h, hc⟩ => by
          simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h; rcases h with ⟨rfl, rfl⟩; exact hc,
        fun hc => ⟨π', P', rfl, hc⟩⟩
    simp only [List.map_cons, List.map_nil, heq1]
    match π with
    | .inp (.const _) | .out (.const (_ + 1)) _ | .out (.const 0) (.const _) =>
      simp [Prefix.rename, liftName]
    | .out (.var r) (.const _) => by_cases hr : c + k ≤ r <;> simp [Prefix.rename, liftName, hr]
    | .inp (.var r) =>
      simp only [Prefix.rename, liftName, Prefix.inp.injEq, reduceCtorEq, false_or]
      by_cases hr : c + k ≤ r <;> simp only [hr, ↓reduceIte, Name.var.injEq] <;>
        (by_cases h1 : x = c + k <;> by_cases h2 : c + k < x <;> simp [h1, h2] <;> try omega)
    | .out (.const 0) (.var r) =>
      simp only [Prefix.rename, liftName, Prefix.out.injEq, true_and, reduceCtorEq, false_or]
      by_cases hr : c + k ≤ r <;> simp only [hr, ↓reduceIte, Name.var.injEq] <;>
        (by_cases h1 : x = c + k <;> by_cases h2 : c + k < x <;> simp [h1, h2] <;> try omega)
    | .out (.var r) (.var s) =>
      simp only [Prefix.rename, liftName, Prefix.out.injEq, reduceCtorEq, false_and, false_or]
      by_cases hr : c + k ≤ r <;> by_cases hs : c + k ≤ s <;>
        simp only [hr, hs, ↓reduceIte, Name.var.injEq] <;>
        (by_cases h1 : x = c + k <;> by_cases h2 : c + k < x <;> simp [h1, h2] <;> try omega)
    | .tau =>
      simp only [Prefix.rename, Prefix.binders, Nat.add_zero, reduceCtorEq, false_or, true_and,
        exists_false]
      have hun := Proc.rename_unlift_lift c k P
      by_cases h1 : x = c + k
      · subst h1; simp only [↓reduceIte, iff_false]; intro hc
        have hfv := congrArg (fun S => (c + k) ∈ S) (Cong.freeVars_eq hc)
        have h1' : c + k ∉ (Proc.rename (fun j => liftName (c + j)) k P).freeVars := by
          rw [Proc.freeVars_rename_lift]; simp only [liftVarSet, Finset.mem_image, not_exists, not_and]
          intro a _ ha; split_ifs at ha <;> omega
        exact h1' (hfv.mpr (by simp [spokeSpawnBody, spokeLinkP, readyOutP, dSpawnR, dSpawnC, dOutP,
          Proc.freeVars, Choice.freeVars, Prefix.freeVars, Name.freeVars, mem_shiftDown]))
      · by_cases h2 : c + k < x
        · simp only [h1, h2, ↓reduceIte]
          exact ⟨fun hc => by
              have hc' := Cong.rename_unlift c k hc
              rw [hun, spokeSpawnBody_rename_unlift] at hc'; simpa [h2] using hc',
            fun hc => by
              have hc' := Cong.rename_lift c k hc; rw [spokeSpawnBody_rename_lift] at hc'
              simpa [show c + k ≤ x - 1 by omega, show x - 1 + 1 = x by omega] using hc'⟩
        · simp only [h1, h2, ↓reduceIte]
          exact ⟨fun hc => by
              have hc' := Cong.rename_unlift c k hc
              rw [hun, spokeSpawnBody_rename_unlift] at hc'; simpa [h2] using hc',
            fun hc => by
              have hc' := Cong.rename_lift c k hc; rw [spokeSpawnBody_rename_lift] at hc'
              simpa [show ¬ c + k ≤ x by omega] using hc'⟩

private theorem Choice.hubUses_rename_swap (k x : ℕ) (M : Choice Unit) :
    (Choice.rename (fun j => swapNameAt j) k M).hubUses x ↔
      M.hubUses (if x = k then k + 1 else if x = k + 1 then k else x) := by
  let sw (n : ℕ) : ℕ := if n = k then k + 1 else if n = k + 1 then k else n
  have hswInv : ∀ n, sw (sw n) = n := fun n => by dsimp only [sw]; split_ifs <;> omega
  have hfwd : ∀ (N : Choice Unit) (z : ℕ), N.hubUses z →
      (Choice.rename (fun j => swapNameAt j) k N).hubUses (sw z) := by
    intro N z ⟨π, P, hs, hc⟩
    refine ⟨π.rename (fun j => swapNameAt j) k, Proc.rename (fun j => swapNameAt j) (k + π.binders) P,
      by rw [choiceSummands_rename, hs]; rfl, ?_⟩
    have hswV : ∀ n, swapNameAt k (.var n) = .var (sw n) := fun n => by
      dsimp only [swapNameAt, sw]; split_ifs <;> rfl
    rcases hc with rfl | rfl | ⟨y, rfl⟩ | ⟨rfl, hcong⟩
    · exact Or.inl (by dsimp only [Prefix.rename]; rw [hswV]; rfl)
    · exact Or.inr (Or.inl (by simp [Prefix.rename, hswV]))
    · exact Or.inr (Or.inr (Or.inl ⟨sw y, by simp [Prefix.rename, hswV]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl,
        by simpa [Prefix.binders, spokeSpawnBody_rename_swap] using Cong.rename_swap k hcong⟩))
  refine ⟨fun h => ?_, fun h => by simpa [hswInv x] using hfwd M (sw x) h⟩
  have h2 := hfwd _ x h
  rwa [Proc.choice.inj (Proc.rename_swap_swap k (.choice M))] at h2

private theorem Proc.starMetrics_rename_lift (c k : ℕ) : (P : Term) →
    ((Proc.rename (fun j => liftName (c + j)) k P).allGood ↔ P.allGood) ∧
    (∀ y, (Proc.rename (fun j => liftName (c + j)) k P).linkIn y =
      if y = c + k then 0 else if c + k < y then P.linkIn (y - 1) else P.linkIn y) ∧
    (∀ x, (Proc.rename (fun j => liftName (c + j)) k P).hubUses x ↔
      if x = c + k then False else if c + k < x then P.hubUses (x - 1) else P.hubUses x) ∧
    (StarValid (Proc.rename (fun j => liftName (c + j)) k P) ↔ StarValid P)
  | .nil => ⟨Iff.rfl, fun _ => by split_ifs <;> rfl, fun _ => by split_ifs <;> exact Iff.rfl, Iff.rfl⟩
  | .choice M =>
    ⟨GoodChoice.rename_lift_iff c k false M,
     fun y => by
       simp only [Proc.rename, Proc.linkIn, Choice.isLinkTo_rename_lift]
       by_cases h1 : y = c + k
       · simp [h1]
       · by_cases h2 : c + k < y <;> simp [h1, h2],
     fun x => Choice.hubUses_rename_lift c k x M, GoodChoice.rename_lift_iff c k false M⟩
  | .repl M =>
    ⟨GoodChoice.rename_lift_iff c k true M, fun _ => by split_ifs <;> rfl,
     fun x => Choice.hubUses_rename_lift c k x M, GoodChoice.rename_lift_iff c k true M⟩
  | .nu () P => by
    obtain ⟨ag, li, hu, sv⟩ := Proc.starMetrics_rename_lift c (k + 1) P
    refine ⟨ag, fun y => ?_, fun x => ?_, sv⟩
    · simp only [Proc.rename, Proc.linkIn, li (y + 1)]
      split_ifs <;> first | rfl | omega | (congr 1; omega)
    · simp only [Proc.rename, Proc.hubUses, hu (x + 1)]
      split_ifs; all_goals try exact Iff.rfl
      all_goals try omega
      rw [show x + 1 - 1 = x - 1 + 1 by omega]
  | .par P Q => by
    obtain ⟨agP, liP, huP, svP⟩ := Proc.starMetrics_rename_lift c k P
    obtain ⟨agQ, liQ, huQ, svQ⟩ := Proc.starMetrics_rename_lift c k Q
    refine ⟨and_congr agP agQ,
      fun y => by simp only [Proc.rename, Proc.linkIn, liP y, liQ y]; split_ifs <;> rfl,
      fun x => by simp only [Proc.rename, Proc.hubUses, huP x, huQ x]; split_ifs <;> simp, ?_⟩
    simp only [Proc.rename, StarValid, agP, agQ, svP, svQ, Proc.linkIn, Proc.hubUses, liP, liQ, huP, huQ]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ Iff.rfl))
    refine ⟨fun h v => ?_, fun h v => ?_⟩
    · by_cases hv : c + k ≤ v
      · simpa [show v + 1 ≠ c + k by omega, show c + k < v + 1 by omega] using h (v + 1)
      · simpa [show v ≠ c + k by omega, show ¬ c + k < v by omega] using h v
    · by_cases h1 : v = c + k
      · simp [h1]
      · by_cases h2 : c + k < v <;> [simpa [h1, h2] using h (v - 1); simpa [h1, h2] using h v]

private theorem Proc.starMetrics_rename_swap (k : ℕ) : (P : Term) →
    ((Proc.rename (fun j => swapNameAt j) k P).allGood ↔ P.allGood) ∧
    (∀ y, (Proc.rename (fun j => swapNameAt j) k P).linkIn y =
      P.linkIn (if y = k then k + 1 else if y = k + 1 then k else y)) ∧
    (∀ x, (Proc.rename (fun j => swapNameAt j) k P).hubUses x ↔
      P.hubUses (if x = k then k + 1 else if x = k + 1 then k else x)) ∧
    (StarValid (Proc.rename (fun j => swapNameAt j) k P) ↔ StarValid P)
  | .nil => ⟨Iff.rfl, fun _ => rfl, fun _ => Iff.rfl, Iff.rfl⟩
  | .choice M =>
    ⟨GoodChoice.rename_swap_iff k false M,
     fun y => by simp [Proc.rename, Proc.linkIn, Choice.isLinkTo_rename_swap],
     fun x => Choice.hubUses_rename_swap k x M, GoodChoice.rename_swap_iff k false M⟩
  | .repl M =>
    ⟨GoodChoice.rename_swap_iff k true M, fun _ => rfl,
     fun x => Choice.hubUses_rename_swap k x M, GoodChoice.rename_swap_iff k true M⟩
  | .nu () P => by
    obtain ⟨ag, li, hu, sv⟩ := Proc.starMetrics_rename_swap (k + 1) P
    refine ⟨ag,
      fun y => by simp only [Proc.rename, Proc.linkIn, li (y + 1)]; split_ifs <;> first | rfl | omega,
      fun x => by simp only [Proc.rename, Proc.hubUses, hu (x + 1)]; split_ifs <;> first | exact Iff.rfl | omega, sv⟩
  | .par P Q => by
    obtain ⟨agP, liP, huP, svP⟩ := Proc.starMetrics_rename_swap k P
    obtain ⟨agQ, liQ, huQ, svQ⟩ := Proc.starMetrics_rename_swap k Q
    refine ⟨and_congr agP agQ, fun y => by simp [Proc.rename, Proc.linkIn, liP y, liQ y],
      fun x => by simp [Proc.rename, Proc.hubUses, huP x, huQ x], ?_⟩
    simp only [Proc.rename, StarValid, agP, agQ, svP, svQ, Proc.linkIn, Proc.hubUses, liP, liQ, huP, huQ]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ Iff.rfl))
    let sw (n : ℕ) : ℕ := if n = k then k + 1 else if n = k + 1 then k else n
    have hswInv : ∀ n, sw (sw n) = n := fun n => by dsimp only [sw]; split_ifs <;> omega
    exact ⟨fun h v => by
        have hv := h (sw v)
        rw [show (if sw v = k then k + 1 else if sw v = k + 1 then k else sw v) = v from hswInv v] at hv
        exact hv,
      fun h v => h (sw v)⟩

/-- `Cong` preserves `allGood`, and under `allGood` preserves `linkIn`, `hubUses`, and `StarValid`. -/
theorem Cong.starValid_metrics {P Q : Term} : Cong P Q →
    (P.allGood ↔ Q.allGood) ∧ (P.allGood →
      (∀ y, P.linkIn y = Q.linkIn y) ∧ (∀ x, P.hubUses x ↔ Q.hubUses x) ∧ (StarValid P ↔ StarValid Q))
  | .refl _ | .nu_nil () => ⟨Iff.rfl, fun _ => ⟨fun _ => rfl, fun _ => Iff.rfl, Iff.rfl⟩⟩
  | .symm h => by
    obtain ⟨a, b⟩ := Cong.starValid_metrics h
    exact ⟨a.symm, fun hQ => let ⟨li, hu, sv⟩ := b (a.mpr hQ); ⟨fun y => (li y).symm, fun x => (hu x).symm, sv.symm⟩⟩
  | .trans h₁ h₂ => by
    obtain ⟨a₁, b₁⟩ := Cong.starValid_metrics h₁; obtain ⟨a₂, b₂⟩ := Cong.starValid_metrics h₂
    exact ⟨a₁.trans a₂, fun hP => let ⟨li₁, hu₁, sv₁⟩ := b₁ hP; let ⟨li₂, hu₂, sv₂⟩ := b₂ (a₁.mp hP)
      ⟨fun y => (li₁ y).trans (li₂ y), fun x => (hu₁ x).trans (hu₂ x), sv₁.trans sv₂⟩⟩
  | .par_comm _ _ => ⟨and_comm, fun _ => ⟨fun _ => Nat.add_comm _ _, fun _ => or_comm, by
      simp only [StarValid, Proc.linkIn, Proc.hubUses]
      exact ⟨fun ⟨aP, aQ, h, sP, sQ⟩ => ⟨aQ, aP, fun v => by rw [Nat.add_comm, or_comm]; exact h v, sQ, sP⟩,
        fun ⟨aQ, aP, h, sQ, sP⟩ => ⟨aP, aQ, fun v => by rw [Nat.add_comm, or_comm]; exact h v, sP, sQ⟩⟩⟩⟩
  | .par_assoc _ _ _ => ⟨and_assoc, fun _ => ⟨fun _ => Nat.add_assoc _ _ _, fun _ => or_assoc, by
      simp only [StarValid, Proc.allGood, Proc.linkIn, Proc.hubUses]
      exact ⟨fun ⟨⟨aP, aQ⟩, aR, h, ⟨_, _, _, sP, sQ⟩, sR⟩ =>
          ⟨aP, ⟨aQ, aR⟩, fun v => by rw [← Nat.add_assoc, ← or_assoc]; exact h v, sP, aQ, aR,
            fun v => let ⟨hle, hnh⟩ := h v; ⟨by omega, fun h1 hu => hnh (by omega) (hu.elim (.inl ∘ .inr) .inr)⟩,
            sQ, sR⟩,
        fun ⟨aP, ⟨aQ, aR⟩, h, sP, ⟨_, _, _, sQ, sR⟩⟩ =>
          ⟨⟨aP, aQ⟩, aR, fun v => by rw [Nat.add_assoc, or_assoc]; exact h v,
            ⟨aP, aQ, fun v => let ⟨hle, hnh⟩ := h v;
              ⟨by omega, fun h1 hu => hnh (by omega) (hu.elim .inl (.inr ∘ .inl))⟩,
              sP, sQ⟩, sR⟩⟩⟩⟩
  | .par_nil _ => ⟨by simp [Proc.allGood], fun _ => ⟨fun _ => Nat.add_zero _, fun _ => by simp [Proc.hubUses], by
      simp only [StarValid, Proc.allGood, Proc.linkIn, Proc.hubUses, Nat.add_zero, or_false, and_true]
      exact ⟨fun h => h.2.2.2, fun h => ⟨h.allGood, trivial, h.link_bound, h⟩⟩⟩⟩
  | .choice_nil => ⟨by simp [Proc.allGood, GoodChoice, choiceSummands],
      fun _ => ⟨fun _ => rfl, fun _ => by simp [Proc.hubUses, Choice.hubUses, choiceSummands],
        by simp [StarValid, GoodChoice, choiceSummands]⟩⟩
  | .nu_swap () () P => by
    obtain ⟨ag, li, hu, sv⟩ := Proc.starMetrics_rename_swap 0 P
    exact ⟨ag.symm, fun _ => ⟨fun y => by simp [Proc.linkIn, Proc.swap, li (y + 1 + 1)],
      fun x => by simp [Proc.hubUses, Proc.swap, hu (x + 1 + 1)], sv.symm⟩⟩
  | .repl_unfold M => by
    have hgood : GoodChoice true M → GoodChoice false M ∧ ∀ v, M.isLinkTo v = false := by
      rintro (h0 | ⟨π, P, hs, hbk, hnr⟩)
      · exact ⟨.inl h0, fun _ => by
          simp [Choice.isLinkTo, show M.prefixes = [] by rw [← choiceSummands_map_fst M, h0]; rfl]⟩
      · refine ⟨.inr ⟨π, P, hs, hbk, fun hc => by cases hc⟩, fun v => ?_⟩
        have hnl := hnr rfl; unfold Choice.isLinkTo
        rw [show M.prefixes = [π] by rw [← choiceSummands_map_fst M, hs]; rfl]
        cases π with | inp _ | tau => rfl | out a b => cases a <;> cases b <;> first | rfl | simp [isLinkPrefix] at hnl
    refine ⟨⟨fun h => ⟨(hgood h).1, h⟩, fun h => h.2⟩, fun hM => ?_⟩
    obtain ⟨hMf, hnl⟩ := hgood hM
    refine ⟨fun y => by simp [Proc.linkIn, hnl y], fun _ => by simp [Proc.hubUses], ?_⟩
    simp only [StarValid, Proc.allGood, Proc.linkIn, hnl, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact ⟨fun _ => ⟨hMf, hM, fun _ => ⟨Nat.zero_le 1, fun h => by omega⟩, hMf, hM⟩, fun _ => hM⟩
  | .scope () P Q => by
    obtain ⟨agP, liP, huP, svP⟩ := Proc.starMetrics_rename_lift 0 0 P
    have hli : ∀ y, (Proc.rename (fun k => liftName (0 + k)) 0 P).linkIn (y + 1) = P.linkIn y :=
      fun y => by simpa using liP (y + 1)
    have hhu : ∀ x, (Proc.rename (fun k => liftName (0 + k)) 0 P).hubUses (x + 1) ↔ P.hubUses x :=
      fun x => by simpa using huP (x + 1)
    have hli0 : (Proc.rename (fun k => liftName (0 + k)) 0 P).linkIn 0 = 0 := by simpa using liP 0
    have hhu0 : ¬ (Proc.rename (fun k => liftName (0 + k)) 0 P).hubUses 0 := by simpa using huP 0
    refine ⟨by simp only [Proc.allGood, Proc.lift, agP], fun _ =>
      ⟨fun _ => by simp only [Proc.linkIn, Proc.lift, hli], fun _ => by simp only [Proc.hubUses, Proc.lift, hhu], ?_⟩⟩
    simp only [StarValid, Proc.lift]; rw [agP, svP]
    refine ⟨fun ⟨aP, aQ, h, sP, sQ⟩ => ⟨aP, aQ, fun v => ?_, sP, sQ⟩,
      fun ⟨aP, aQ, h, sP, sQ⟩ => ⟨aP, aQ,
        fun w => by simpa only [Proc.linkIn, Proc.hubUses, hli w, hhu w] using h (w + 1), sP, sQ⟩⟩
    cases v with
    | zero =>
      change (Proc.rename (fun k => liftName (0 + k)) 0 P).linkIn 0 + Q.linkIn 0 ≤ 1 ∧
        ((Proc.rename (fun k => liftName (0 + k)) 0 P).linkIn 0 + Q.linkIn 0 = 1 → _)
      rw [hli0, Nat.zero_add]; obtain ⟨h1, h2⟩ := sQ.link_bound 0
      exact ⟨h1, fun heq hu => h2 heq (hu.elim (fun hp => (hhu0 hp).elim) id)⟩
    | succ w => simpa only [Proc.linkIn, Proc.hubUses, hli w, hhu w] using h w
  | .nu_cong () h => by
    obtain ⟨a, b⟩ := Cong.starValid_metrics h
    exact ⟨a, fun hP => let ⟨li, hu, sv⟩ := b hP; ⟨fun y => li (y + 1), fun x => hu (x + 1), sv⟩⟩
  | .par_cong h₁ h₂ => by
    obtain ⟨a₁, b₁⟩ := Cong.starValid_metrics h₁; obtain ⟨a₂, b₂⟩ := Cong.starValid_metrics h₂
    refine ⟨and_congr a₁ a₂, fun ⟨hP₁, hP₂⟩ => ?_⟩
    obtain ⟨li₁, hu₁, sv₁⟩ := b₁ hP₁; obtain ⟨li₂, hu₂, sv₂⟩ := b₂ hP₂
    refine ⟨fun y => by simp only [Proc.linkIn, li₁ y, li₂ y], fun x => or_congr (hu₁ x) (hu₂ x), ?_⟩
    simp only [StarValid, a₁, a₂, sv₁, sv₂]
    exact ⟨fun ⟨a1, a2, h, s1, s2⟩ => ⟨a1, a2,
        fun v => by simpa only [Proc.linkIn, Proc.hubUses, li₁ v, li₂ v, hu₁ v, hu₂ v] using h v, s1, s2⟩,
      fun ⟨a1, a2, h, s1, s2⟩ => ⟨a1, a2,
        fun v => by simpa only [Proc.linkIn, Proc.hubUses, li₁ v, li₂ v, hu₁ v, hu₂ v] using h v, s1, s2⟩⟩
  | .choice_cong hM => ⟨ChoiceCong.goodChoice_iff hM false, fun _ =>
      ⟨fun y => by simp only [Proc.linkIn, choiceCong_isLinkTo_eq hM y],
       fun x => ChoiceCong.hubUses_iff hM x, ChoiceCong.goodChoice_iff hM false⟩⟩
  | .repl_cong hM => ⟨ChoiceCong.goodChoice_iff hM true, fun _ =>
      ⟨fun _ => rfl, fun x => ChoiceCong.hubUses_iff hM x, ChoiceCong.goodChoice_iff hM true⟩⟩

/-- `StarValid` is invariant under structural congruence. -/
theorem StarValid.of_cong {P Q : Term} (h : Cong P Q) (hP : StarValid P) : StarValid Q :=
  ((Cong.starValid_metrics h).2 hP.allGood).2.2.mp hP

private theorem not_cong_dOutP_spokeSpawnBody (a b : ℕ) : ¬ Cong (dOutP a) (spokeSpawnBody b) := fun hc => by
  have h := (Cong.dMetrics_eq hc (by simp [dOutP, Proc.dSafe, Choice.dSafe, Prefix.dSafe])).2.1
  simp [dOutP, spokeSpawnBody, spokeLinkP, dSpawnR, Proc.totalD, Choice.isAnyDOut, Choice.prefixes] at h

private theorem spokeSpawnBody_freeVars (x : ℕ) : (spokeSpawnBody x).freeVars = {x} := by
  ext v; simp only [spokeSpawnBody, spokeLinkP, readyOutP, dSpawnR, dSpawnC, dOutP, Proc.freeVars,
    Choice.freeVars, Prefix.freeVars, Name.freeVars, mem_shiftDown, Finset.mem_union,
    Finset.mem_singleton, Finset.notMem_empty, or_false, false_or]; omega

private theorem starValid_spokeSpawnBody (x : ℕ) :
    StarValid (spokeSpawnBody x) ∧ (∀ v, (spokeSpawnBody x).linkIn v = 0) ∧
    (∀ v, (spokeSpawnBody x).hubUses v ↔ v = x) := by
  have hL : GoodChoice false (.prefix (.out (.var (x + 1)) (.var 0)) (readyOutP 0)) :=
    .inr ⟨_, _, rfl, .inr (.inr (.inr (.inr (.inr (.inr ⟨x + 1, 0, Nat.succ_ne_zero x, rfl, .refl _⟩))))),
      fun h => by cases h⟩
  have hD : GoodChoice true (dSpawnC 0) :=
    .inr ⟨_, _, rfl, .inr (.inr (.inr (.inr (.inl ⟨0, rfl, .refl _⟩)))), fun _ => rfl⟩
  have hDhu : ∀ v, ¬ (dSpawnC 0).hubUses v := fun v ⟨_, _, hs, hc⟩ => by
    simp only [dSpawnC, choiceSummands, List.cons.injEq, Prod.mk.injEq, and_true] at hs
    rcases hs with ⟨rfl, rfl⟩; rcases hc with h | h | ⟨_, h⟩ | ⟨_, h⟩
    · cases h
    · cases h
    · cases h
    · exact not_cong_dOutP_spokeSpawnBody 0 v h
  have hLhu : ∀ v, (Choice.prefix (.out (.var (x + 1)) (.var 0)) (readyOutP 0)).hubUses v ↔
      v = x + 1 := fun v => by
    refine ⟨fun ⟨_, _, hs, hc⟩ => ?_, fun hv => hv ▸ ⟨_, _, rfl, .inr (.inr (.inl ⟨0, rfl⟩))⟩⟩
    simp only [choiceSummands, List.cons.injEq, Prod.mk.injEq, and_true] at hs
    rcases hs with ⟨rfl, rfl⟩; rcases hc with h | h | ⟨_, h⟩ | ⟨h, _⟩
    · cases h
    · cases h
    · exact (Name.var.inj (Prefix.out.inj h).1).symm
    · cases h
  refine ⟨⟨hL, hD, fun v => ?_, hL, hD⟩,
    fun _ => by simp [spokeSpawnBody, Proc.linkIn, spokeLinkP, dSpawnR, Choice.isLinkTo, Choice.prefixes],
    fun v => by simp only [spokeSpawnBody, spokeLinkP, dSpawnR, Proc.hubUses, hLhu, hDhu, or_false]; omega⟩
  simp only [Proc.linkIn, spokeLinkP, dSpawnR, Choice.isLinkTo, Choice.prefixes, Nat.add_zero,
    Proc.hubUses, hLhu, hDhu, or_false]
  by_cases hv : 0 = v <;> simp [hv]; omega

private theorem starValid_dOutP (x : ℕ) :
    StarValid (dOutP x) ∧ (∀ v, (dOutP x).linkIn v = 0) ∧ (∀ v, ¬ (dOutP x).hubUses v) :=
  ⟨.inr ⟨_, _, rfl, .inr (.inr (.inr (.inr (.inr (.inl ⟨x, rfl, .refl _⟩))))), fun h => by cases h⟩,
   fun _ => by simp [dOutP, Proc.linkIn, Choice.isLinkTo, Choice.prefixes],
   fun _ ⟨_, _, hs, hc⟩ => by
     simp only [choiceSummands, List.cons.injEq, Prod.mk.injEq, and_true] at hs
     rcases hs with ⟨rfl, rfl⟩; rcases hc with h | h | ⟨_, h⟩ | ⟨h, _⟩ <;> cases h⟩

private theorem starValid_readyOutP (x : ℕ) :
    StarValid (readyOutP x) ∧ (∀ v, (readyOutP x).linkIn v = 0) ∧
    (∀ v, (readyOutP x).hubUses v ↔ v = x) := by
  refine ⟨.inr ⟨_, _, rfl, .inr (.inl ⟨x, rfl, .refl _⟩), fun h => by cases h⟩,
    fun _ => by simp [readyOutP, Proc.linkIn, Choice.isLinkTo, Choice.prefixes], fun v => ?_⟩
  refine ⟨fun ⟨_, _, hs, hc⟩ => ?_, fun hv => hv ▸ ⟨_, _, rfl, .inl rfl⟩⟩
  simp only [choiceSummands, List.cons.injEq, Prod.mk.injEq, and_true] at hs
  rcases hs with ⟨rfl, rfl⟩; rcases hc with h | h | ⟨_, h⟩ | ⟨h, _⟩
  · exact (Name.var.inj (Prefix.out.inj h).2).symm
  · cases h
  · cases h
  · cases h

private theorem starValid_hubBodyAt (x : ℕ) :
    StarValid (hubBodyAt x) ∧ (∀ v, (hubBodyAt x).linkIn v = 0) ∧
    (∀ v, (hubBodyAt x).hubUses v ↔ v = x) := by
  have hI : GoodChoice true (hubInpC x) :=
    .inr ⟨_, _, rfl, .inr (.inr (.inl ⟨x, rfl, .refl _⟩)), fun _ => rfl⟩
  have hS : GoodChoice true (spokeSpawnC x) :=
    .inr ⟨_, _, rfl, .inr (.inr (.inr (.inl ⟨x, rfl, .refl _⟩))), fun _ => rfl⟩
  have hIhu : ∀ v, (hubInpC x).hubUses v ↔ v = x := fun v => by
    refine ⟨fun ⟨_, _, hs, hc⟩ => ?_, fun hv => hv ▸ ⟨_, _, rfl, .inr (.inl rfl)⟩⟩
    simp only [hubInpC, choiceSummands, List.cons.injEq, Prod.mk.injEq, and_true] at hs
    rcases hs with ⟨rfl, rfl⟩; rcases hc with h | h | ⟨_, h⟩ | ⟨h, _⟩
    · cases h
    · exact (Name.var.inj (Prefix.inp.inj h)).symm
    · cases h
    · cases h
  have hShu : ∀ v, (spokeSpawnC x).hubUses v ↔ v = x := fun v => by
    refine ⟨fun ⟨_, _, hs, hc⟩ => ?_, fun hv => hv ▸ ⟨_, _, rfl, .inr (.inr (.inr ⟨rfl, .refl _⟩))⟩⟩
    simp only [spokeSpawnC, choiceSummands, List.cons.injEq, Prod.mk.injEq, and_true] at hs
    rcases hs with ⟨rfl, rfl⟩; rcases hc with h | h | ⟨_, h⟩ | ⟨_, h⟩
    · cases h
    · cases h
    · cases h
    · have hfv := Cong.freeVars_eq h
      rw [spokeSpawnBody_freeVars, spokeSpawnBody_freeVars] at hfv
      exact (Finset.singleton_injective hfv).symm
  exact ⟨⟨hI, hS, fun _ => ⟨by simp [Proc.linkIn], by simp [Proc.linkIn]⟩, hI, hS⟩,
    fun _ => rfl, fun v => by simp [hubBodyAt, Proc.hubUses, hIhu, hShu]⟩

private theorem Choice.Offers.eq_single_summand {M : Choice Unit} {π π₀ : Prefix} {P P₀ : Term}
    (hoff : M.Offers π P) (hs : choiceSummands M = [(π₀, P₀)]) : π = π₀ ∧ P = P₀ := by
  have hmem := Choice.Offers.mem_choiceSummands hoff; rw [hs, List.mem_singleton] at hmem; exact Prod.mk.inj hmem

private theorem Proc.erase_unit_eq : (P : Term) → P.erase = P
  | .nil => rfl
  | .nu () P => congrArg (Proc.nu ()) (Proc.erase_unit_eq P)
  | .par P Q => congrArg₂ Proc.par (Proc.erase_unit_eq P) (Proc.erase_unit_eq Q)
  | .choice M => congrArg Proc.choice (Choice.erase_unit_eq M)
  | .repl M => congrArg Proc.repl (Choice.erase_unit_eq M)
where
  Choice.erase_unit_eq : (M : Choice Unit) → Choice.relabel (fun _ => ()) M = M
  | .nil => rfl
  | .prefix π P => congrArg (Choice.prefix π) (Proc.erase_unit_eq P)
  | .sum M N => congrArg₂ Choice.sum (Choice.erase_unit_eq M) (Choice.erase_unit_eq N)

private theorem reannot_unit_eq {A B : Term} (h : Reannot A B) : A = B := by
  have he := h.erase_eq; rwa [Proc.erase_unit_eq, Proc.erase_unit_eq] at he

/-- **Star-Forest Preservation:** Every reduction step from a `StarValid` term preserves
`StarValid`, never increases `linkIn v`, and only introduces `hubUses v` when `linkIn v` strictly
drops (promoting a spoke to a ready hub). -/
theorem Reduces.starValid_step {P Q : Term} (hred : Reduces P Q) (hP : StarValid P) :
    StarValid Q ∧ (∀ v, Q.linkIn v ≤ P.linkIn v) ∧
    (∀ v, Q.hubUses v → P.hubUses v ∨ Q.linkIn v < P.linkIn v) := by
  induction hred with
  | tau hre =>
    rw [← reannot_unit_eq hre]
    rcases hP with h0 | ⟨_, _, hs, hbk, _⟩
    · simp [choiceSummands] at h0
    · simp only [choiceSummands, List.cons.injEq, Prod.mk.injEq, and_true] at hs
      rcases hs with ⟨rfl, rfl⟩
      rcases hbk with ⟨hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨x, _, hcong⟩ | ⟨x, _, hcong⟩ |
          ⟨_, hc, _⟩ | ⟨_, _, _, hc, _⟩
      all_goals try cases hc
      · obtain ⟨sv, li, hu⟩ := starValid_spokeSpawnBody x
        obtain ⟨agm, hm⟩ := Cong.starValid_metrics hcong
        obtain ⟨liQ, huQ, svQ⟩ := hm (agm.mpr sv.allGood)
        refine ⟨svQ.mpr sv, fun v => by rw [liQ v, li v]; exact Nat.zero_le _, fun v hv => ?_⟩
        rw [huQ v, hu v] at hv; subst hv; exact .inl ⟨.tau, _, rfl, .inr (.inr (.inr ⟨rfl, hcong⟩))⟩
      · obtain ⟨sv, li, hu⟩ := starValid_dOutP x
        obtain ⟨agm, hm⟩ := Cong.starValid_metrics hcong
        obtain ⟨liQ, huQ, svQ⟩ := hm (agm.mpr sv.allGood)
        exact ⟨svQ.mpr sv, fun v => by rw [liQ v, li v]; exact Nat.zero_le _,
          fun v hv => ((hu v) ((huQ v).mp hv)).elim⟩
  | @comm M N a b P' Q' P'' Q'' hM hN hreP hreQ =>
    rw [← reannot_unit_eq hreP, ← reannot_unit_eq hreQ]
    rcases hP with ⟨gM, gN, _, _, _⟩
    rcases gM with h0 | ⟨_, _, hsM, hbkM, _⟩
    · have := Choice.Offers.mem_choiceSummands hM; rw [h0] at this; cases this
    rcases gN with h0 | ⟨_, _, hsN, hbkN, _⟩
    · have := Choice.Offers.mem_choiceSummands hN; rw [h0] at this; cases this
    obtain ⟨hπM, rfl⟩ := Choice.Offers.eq_single_summand hM hsM
    obtain ⟨hπN, rfl⟩ := Choice.Offers.eq_single_summand hN hsN
    subst hπM; subst hπN
    rcases hbkM with ⟨hc, _⟩ | ⟨x, hπM, hcP⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ |
        ⟨x, hπM, hcP⟩ | ⟨x, y, _, hπM, hcP⟩
    all_goals try cases hc
    · rcases Prefix.out.inj hπM with ⟨rfl, rfl⟩
      rcases hbkN with ⟨_, hcQ⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ |
          ⟨_, hc, _⟩ | ⟨_, _, _, hc, _⟩
      all_goals try cases hc
      have hcong : Cong (Proc.par P' (Q'.subst (.var x))) (hubBodyAt x) :=
        (Cong.par_cong hcP ((Cong.subst (.var x) hcQ).trans (by rw [hubBodyAt_subst_var]; exact .refl _))).trans
          ((Cong.par_comm _ _).trans (Cong.par_nil _))
      obtain ⟨sv, li, hu⟩ := starValid_hubBodyAt x
      obtain ⟨liQ, huQ, svQ⟩ := (Cong.starValid_metrics hcong).2 ((Cong.starValid_metrics hcong).1.mpr sv.allGood)
      refine ⟨svQ.mpr sv, fun v => by rw [liQ v, li v]; exact Nat.zero_le _, fun v hv => ?_⟩
      rw [huQ v, hu v] at hv; subst hv; exact .inl (.inl ⟨_, _, hsM, .inl rfl⟩)
    · rcases Prefix.out.inj hπM with ⟨rfl, rfl⟩
      rcases hbkN with ⟨hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ |
          ⟨_, hc, _⟩ | ⟨_, _, _, hc, _⟩ <;> cases hc
    · rcases Prefix.out.inj hπM with ⟨rfl, rfl⟩
      rcases hbkN with ⟨hc, _⟩ | ⟨_, hc, _⟩ | ⟨_, _, hcQ⟩ | ⟨_, hc, _⟩ | ⟨_, hc, _⟩ |
          ⟨_, hc, _⟩ | ⟨_, _, _, hc, _⟩
      all_goals try cases hc
      have hcong : Cong (Proc.par P' (Q'.subst (.var y))) (readyOutP y) :=
        (Cong.par_cong hcP (Cong.subst (.var y) hcQ)).trans (Cong.par_nil _)
      obtain ⟨sv, li, hu⟩ := starValid_readyOutP y
      obtain ⟨liQ, huQ, svQ⟩ := (Cong.starValid_metrics hcong).2 ((Cong.starValid_metrics hcong).1.mpr sv.allGood)
      refine ⟨svQ.mpr sv, fun v => by rw [liQ v, li v]; exact Nat.zero_le _, fun v hv => ?_⟩
      rw [huQ v, hu v] at hv; subst hv; right; rw [liQ v, li v]
      have hpfM : M.prefixes = [.out (.var x) (.var v)] := by rw [← choiceSummands_map_fst M, hsM]; rfl
      simp [Proc.linkIn, Choice.isLinkTo, hpfM]; omega
  | @par P₁ Q₁ R _ ih =>
    rcases hP with ⟨_, aR, hbd, svP₁, svR⟩; obtain ⟨svQ₁, hli, hhu⟩ := ih svP₁
    have hbd' : ∀ v, (Proc.par Q₁ R).linkIn v ≤ 1 ∧ ((Proc.par Q₁ R).linkIn v = 1 → ¬ (Proc.par Q₁ R).hubUses v) := by
      intro v; obtain ⟨hle, hnh⟩ := hbd v; have h1 := hli v
      simp only [Proc.linkIn, Proc.hubUses] at hle hnh ⊢
      refine ⟨by omega, fun heq hu => ?_⟩
      by_cases hlt : Q₁.linkIn v < P₁.linkIn v
      · omega
      · exact hnh (by omega) (hu.elim (fun huQ => .inl ((hhu v huQ).resolve_right hlt)) .inr)
    exact ⟨⟨svQ₁.allGood, aR, hbd', svQ₁, svR⟩, fun v => by simp only [Proc.linkIn]; have := hli v; omega,
      fun v hv => hv.elim (fun hvQ => (hhu v hvQ).elim (.inl ∘ .inl)
        (fun hlt => .inr (by simp only [Proc.linkIn]; omega))) (.inl ∘ .inr)⟩
  | nu u _ ih => cases u; obtain ⟨sv, hli, hhu⟩ := ih hP; exact ⟨sv, fun v => hli (v + 1), fun v hv => hhu (v + 1) hv⟩
  | cong h1 _ h2 ih =>
    obtain ⟨li1, hu1, sv1⟩ := (Cong.starValid_metrics h1).2 hP.allGood
    obtain ⟨svQ', hli', hhu'⟩ := ih (sv1.mp hP)
    obtain ⟨li2, hu2, sv2⟩ := (Cong.starValid_metrics h2).2 svQ'.allGood
    exact ⟨sv2.mp svQ', fun v => by rw [← li2 v, li1 v]; exact hli' v,
      fun v hv => (hhu' v ((hu2 v).mpr hv)).elim (fun hp => .inl ((hu1 v).mpr hp))
        (fun hlt => .inr (by rw [← li2 v, li1 v]; exact hlt))⟩

/-- The witness `nonHierProc` satisfies `StarValid`. -/
theorem nonHierProc_starValid : StarValid nonHierProc := by
  have hG : GoodChoice true genC :=
    Or.inr ⟨_, _, rfl, Or.inl ⟨rfl, .refl _⟩, fun _ => rfl⟩
  have hR := (starValid_readyOutP 0).1
  have hD : GoodChoice true (dSpawnC 0) :=
    Or.inr ⟨_, _, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, rfl, .refl _⟩)))), fun _ => rfl⟩
  have hO := (starValid_dOutP 0).1
  have hO1 : StarValid (dOutPow 0 1) :=
    ⟨hO, trivial, fun v => by simp [dOutPow, Proc.linkIn, (starValid_dOutP 0).2.1], hO, trivial⟩
  have hDO : StarValid (Proc.par (dSpawnR 0) (dOutPow 0 1)) :=
    ⟨hD, hO1.allGood, fun v => by simp [dSpawnR, dOutPow, Proc.linkIn, (starValid_dOutP 0).2.1],
      hD, hO1⟩
  have hRN : StarValid (readyNode 1) :=
    ⟨hR, hDO.allGood, fun v => by
      simp [dSpawnR, dOutPow, Proc.linkIn, (starValid_readyOutP 0).2.1,
        (starValid_dOutP 0).2.1], hR, hDO⟩
  exact ⟨hG, hRN.allGood, fun v => by
    simp [genP, readyNode, dSpawnR, dOutPow, Proc.linkIn, (starValid_readyOutP 0).2.1,
      (starValid_dOutP 0).2.1], hG, hRN⟩

/-- Every process reachable from `nonHierProc` satisfies `StarValid`. -/
theorem nonHierProc_reach_starValid {Q : Term} (h : ReflTransGen Reduces nonHierProc Q) :
    StarValid Q := by
  induction h with
  | refl => exact nonHierProc_starValid
  | tail _ hstep ih => exact (Reduces.starValid_step hstep ih).1

private theorem iterate_liftName_var (r k : ℕ) : (liftName 0)^[k] (.var r) = .var (r + k) := by
  induction k with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', ih]; simp [liftName, Nat.add_assoc]

private theorem iterate_liftName_const (c k : ℕ) : (liftName 0)^[k] (.const c) = .const c := by
  induction k with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl

mutual
private theorem freeVars_subst_aux (b : Name) (k : ℕ) : (P : Term) → ∀ v,
    v ∈ (Proc.rename (fun j => substName ((liftName 0)^[j] b) j) k P).freeVars →
      (v < k ∧ v ∈ P.freeVars) ∨ (k ≤ v ∧ v + 1 ∈ P.freeVars) ∨ (∃ r, b = .var r ∧ v = r + k)
  | .nil, _, hv => by simp [Proc.rename, Proc.freeVars] at hv
  | .nu () P, v, hv => by
    simp only [Proc.rename, Proc.freeVars, mem_shiftDown] at hv ⊢
    rcases freeVars_subst_aux b (k + 1) P (v + 1) hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨r, rfl, h1⟩
    · exact .inl ⟨by omega, h2⟩
    · exact .inr (.inl ⟨by omega, h2⟩)
    · exact .inr (.inr ⟨r, rfl, by omega⟩)
  | .par P Q, v, hv => by
    simp only [Proc.rename, Proc.freeVars, Finset.mem_union] at hv ⊢
    rcases hv with h | h
    · exact (freeVars_subst_aux b k P v h).imp (fun ⟨a, c⟩ => ⟨a, .inl c⟩)
        (fun h' => h'.imp (fun ⟨a, c⟩ => ⟨a, .inl c⟩) id)
    · exact (freeVars_subst_aux b k Q v h).imp (fun ⟨a, c⟩ => ⟨a, .inr c⟩)
        (fun h' => h'.imp (fun ⟨a, c⟩ => ⟨a, .inr c⟩) id)
  | .choice M, v, hv | .repl M, v, hv => freeVars_subst_aux_choice b k M v hv

private theorem freeVars_subst_aux_choice (b : Name) (k : ℕ) : (M : Choice Unit) → ∀ v,
    v ∈ (Choice.rename (fun j => substName ((liftName 0)^[j] b) j) k M).freeVars →
      (v < k ∧ v ∈ M.freeVars) ∨ (k ≤ v ∧ v + 1 ∈ M.freeVars) ∨ (∃ r, b = .var r ∧ v = r + k)
  | .nil, _, hv => by simp [Choice.rename, Choice.freeVars] at hv
  | .sum M N, v, hv => by
    simp only [Choice.rename, Choice.freeVars, Finset.mem_union] at hv ⊢
    rcases hv with h | h
    · exact (freeVars_subst_aux_choice b k M v h).imp (fun ⟨a, c⟩ => ⟨a, .inl c⟩)
        (fun h' => h'.imp (fun ⟨a, c⟩ => ⟨a, .inl c⟩) id)
    · exact (freeVars_subst_aux_choice b k N v h).imp (fun ⟨a, c⟩ => ⟨a, .inr c⟩)
        (fun h' => h'.imp (fun ⟨a, c⟩ => ⟨a, .inr c⟩) id)
  | .prefix π P, v, hv => by
    have hname : ∀ (a : Name), v ∈ (substName ((liftName 0)^[k] b) k a).freeVars →
        (v < k ∧ v ∈ a.freeVars) ∨ (k ≤ v ∧ v + 1 ∈ a.freeVars) ∨ (∃ r, b = .var r ∧ v = r + k) := by
      intro a ha; cases a with
      | const _ => simp [substName, Name.freeVars] at ha
      | var i =>
        dsimp only [substName] at ha; split_ifs at ha with h1 h2
        · have hv' := Finset.mem_singleton.mp ha
          exact .inl ⟨by omega, by simp [Name.freeVars, hv']⟩
        · subst h2; cases b with
          | const _ => rw [iterate_liftName_const] at ha; simp [Name.freeVars] at ha
          | var r => rw [iterate_liftName_var] at ha; exact .inr (.inr ⟨r, rfl, Finset.mem_singleton.mp ha⟩)
        · have := Finset.mem_singleton.mp ha; exact .inr (.inl ⟨by omega, by simp [Name.freeVars]; omega⟩)
    cases π with
    | inp a =>
      simp only [Choice.rename, Prefix.rename, Prefix.binders, Choice.freeVars, Prefix.freeVars,
        Finset.mem_union, mem_shiftDown] at hv ⊢
      rcases hv with h | h
      · exact (hname a h).imp (fun ⟨x, y⟩ => ⟨x, .inl y⟩) (fun h' => h'.imp (fun ⟨x, y⟩ => ⟨x, .inl y⟩) id)
      · rcases freeVars_subst_aux b (k + 1) P (v + 1) h with ⟨x, y⟩ | ⟨x, y⟩ | ⟨r, rfl, h1⟩
        · exact .inl ⟨by omega, .inr y⟩
        · exact .inr (.inl ⟨by omega, .inr y⟩)
        · exact .inr (.inr ⟨r, rfl, by omega⟩)
    | out a b' =>
      simp only [Choice.rename, Prefix.rename, Prefix.binders, Nat.add_zero, Choice.freeVars,
        Prefix.freeVars, Finset.mem_union] at hv ⊢
      rcases hv with (h | h) | h
      · exact (hname a h).imp (fun ⟨x, y⟩ => ⟨x, .inl (.inl y)⟩) (fun h' => h'.imp (fun ⟨x, y⟩ => ⟨x,
          .inl (.inl y)⟩) id)
      · exact (hname b' h).imp (fun ⟨x, y⟩ => ⟨x, .inl (.inr y)⟩) (fun h' => h'.imp (fun ⟨x, y⟩ => ⟨x,
          .inl (.inr y)⟩) id)
      · exact (freeVars_subst_aux b k P v h).imp (fun ⟨x, y⟩ => ⟨x, .inr y⟩) (fun h' => h'.imp (fun ⟨x, y⟩ => ⟨x,
          .inr y⟩) id)
    | tau =>
      simp only [Choice.rename, Prefix.rename, Prefix.binders, Nat.add_zero, Choice.freeVars,
        Prefix.freeVars, Finset.empty_union] at hv ⊢
      exact freeVars_subst_aux b k P v hv
end

private theorem Choice.Offers.freeVars_subset {M : Choice Unit} {π : Prefix} {P : Term} :
    M.Offers π P → π.freeVars ⊆ M.freeVars ∧ (if π.binders = 1 then shiftDown P.freeVars else P.freeVars) ⊆ M.freeVars
  | .prefix _ _ => by cases π <;> simp [Choice.freeVars, Prefix.binders, Finset.subset_union_left,
      Finset.subset_union_right]
  | .left _ h => let ⟨a, b⟩ := Choice.Offers.freeVars_subset h;
      ⟨a.trans Finset.subset_union_left, b.trans Finset.subset_union_left⟩
  | .right _ h => let ⟨a, b⟩ := Choice.Offers.freeVars_subset h;
      ⟨a.trans Finset.subset_union_right, b.trans Finset.subset_union_right⟩

private theorem Reduces.freeVars_subset {P Q : Term} (hred : Reduces P Q) : Q.freeVars ⊆ P.freeVars := by
  induction hred with
  | tau hre => rw [← reannot_unit_eq hre]; simp [Proc.freeVars, Choice.freeVars, Prefix.freeVars]
  | @comm M N a b P' Q' _ _ hM hN hreP hreQ =>
    rw [← reannot_unit_eq hreP, ← reannot_unit_eq hreQ]; intro v hv
    obtain ⟨hMπ, hMP⟩ := Choice.Offers.freeVars_subset hM; obtain ⟨hNπ, hNQ⟩ := Choice.Offers.freeVars_subset hN
    simp only [Prefix.binders, reduceCtorEq, ↓reduceIte, Prefix.freeVars] at hMπ hMP hNπ hNQ
    simp only [Proc.freeVars, Finset.mem_union] at hv ⊢
    rcases hv with h | h
    · exact .inl (hMP h)
    · rcases freeVars_subst_aux b 0 Q' v h with ⟨h0, _⟩ | ⟨_, h1⟩ | ⟨r, rfl, h1⟩
      · omega
      · exact .inr (hNQ (by simpa [mem_shiftDown] using h1))
      · exact .inl (hMπ (Finset.mem_union_right _ (by simp [Name.freeVars, h1])))
  | par _ _ ih => exact Finset.union_subset_union_left ih
  | nu u _ ih => cases u; intro v hv; simp only [Proc.freeVars, mem_shiftDown] at hv ⊢; exact ih hv
  | cong h1 _ h2 ih => rw [Cong.freeVars_eq h1, ← Cong.freeVars_eq h2]; exact ih

private theorem nonHierProc_freeVars : nonHierProc.freeVars = ∅ := by
  ext v; simp [nonHierProc, genP, genC, hubBodyAt, hubInpC, spokeSpawnC, spokeSpawnBody, spokeLinkP,
    readyNode, readyOutP, dSpawnR, dSpawnC, dOutPow, dOutP, Proc.freeVars, Choice.freeVars,
    Prefix.freeVars, Name.freeVars, mem_shiftDown]

private theorem nonHierProc_reach_closed {Q : Term} (h : ReflTransGen Reduces nonHierProc Q) : Q.freeVars = ∅ := by
  induction h with
  | refl => exact nonHierProc_freeVars
  | tail _ hstep ih => exact Finset.subset_empty.mp ((Reduces.freeVars_subset hstep).trans (by rw [ih]))

/-! ### Two-Pass Prenex Star-Forest Normalization (`StarValid → depth ≤ 2`) -/

private def parList : List Term → Term
  | [] => .nil
  | c :: cs => .par c (parList cs)

private def IsAtom : Term → Prop
  | .choice _ | .repl _ => True
  | _ => False

private theorem parList_append (xs ys : List Term) :
    Cong (parList (xs ++ ys)) (.par (parList xs) (parList ys)) := by
  induction xs with
  | nil => exact (Cong.par_nil (parList ys)).symm.trans (Cong.par_comm _ _)
  | cons x xs ih => exact (Cong.par_cong (.refl x) ih).trans (Cong.par_assoc x _ _).symm

private theorem parList_filter_split (p : Term → Bool) (xs : List Term) :
    Cong (parList xs) (.par (parList (xs.filter p)) (parList (xs.filter (fun x => !p x)))) := by
  induction xs with
  | nil => exact (Cong.par_nil .nil).symm
  | cons x xs ih =>
    by_cases hp : p x = true
    · simp only [parList, List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      exact (Cong.par_cong (.refl x) ih).trans (Cong.par_assoc x _ _).symm
    · have hpf : p x = false := Bool.eq_false_iff.mpr hp
      simp only [parList, List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (Cong.par_cong (.refl x) ih).trans ((Cong.par_assoc x _ _).symm.trans
        ((Cong.par_cong (Cong.par_comm x _) (.refl _)).trans (Cong.par_assoc _ x _)))

private theorem parList_rename (f : ℕ → Name → Name) (k : ℕ) (xs : List Term) :
    Proc.rename f k (parList xs) = parList (xs.map (Proc.rename f k)) := by
  induction xs with | nil => rfl | cons x xs ih => simp [parList, Proc.rename, ih]

private theorem parList_unlift (xs : List Term) : (parList xs).unlift = parList (xs.map Proc.unlift) := by
  induction xs with | nil => rfl | cons x xs ih => simp [parList, Proc.unlift, Proc.rename, ← ih]

private theorem parList_mem_freeVars {xs : List Term} {v : ℕ} :
    v ∈ (parList xs).freeVars ↔ ∃ x ∈ xs, v ∈ x.freeVars := by
  induction xs with | nil => simp [parList, Proc.freeVars] | cons x xs ih => simp [parList, Proc.freeVars, ih]

private theorem parList_allGood_mem {xs : List Term} (h : (parList xs).allGood) {x : Term} (hx : x ∈ xs) :
    x.allGood := by
  induction xs with
  | nil => cases hx | cons _ _ ih => exact (List.mem_cons.mp hx).elim (fun e => e ▸ h.1) (ih h.2)

private theorem parList_nestNu_le (k : ℕ) (xs : List Term) (h : ∀ x ∈ xs, x.nestNu ≤ k) : (parList xs).nestNu ≤ k := by
  induction xs with
  | nil => exact Nat.zero_le k
  | cons x xs ih => exact max_le (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem parList_freeVars_subset (xs : List Term) (S : Finset ℕ) (h : ∀ x ∈ xs, x.freeVars ⊆ S) :
    (parList xs).freeVars ⊆ S := fun _ hv => let ⟨x, hx, hxv⟩ := parList_mem_freeVars.mp hv; h x hx hxv

private theorem parList_linkIn (xs : List Term) (v : ℕ) : (parList xs).linkIn v = (xs.map (·.linkIn v)).sum := by
  induction xs with | nil => rfl | cons x xs ih => simp [parList, Proc.linkIn, ih]

private theorem parList_hubUses (xs : List Term) (v : ℕ) : (parList xs).hubUses v ↔ ∃ x ∈ xs, x.hubUses v := by
  induction xs with | nil => simp [parList, Proc.hubUses] | cons x xs ih => simp [parList, Proc.hubUses, ih]

private theorem Cong.wrapNu_cong (n : ℕ) {P Q : Term} (h : Cong P Q) : Cong (wrapNu n P) (wrapNu n Q) := by
  induction n with | zero => exact h | succ _ ih => exact Cong.nu_cong () ih

private theorem Cong.wrapNu_par_right (n : ℕ) (P Q : Term) :
    Cong (.par P (wrapNu n Q)) (wrapNu n (.par ((Proc.lift 0)^[n] P) Q)) := by
  induction n generalizing P with
  | zero => exact .refl _
  | succ k ih =>
    simp only [wrapNu]
    exact (Cong.scope () P (wrapNu k Q)).trans
      (Cong.nu_cong () (by simpa only [Function.iterate_succ_apply] using ih (Proc.lift 0 P)))

private theorem Cong.wrapNu_par_left (n : ℕ) (P Q : Term) :
    Cong (.par (wrapNu n P) Q) (wrapNu n (.par P ((Proc.lift 0)^[n] Q))) :=
  (Cong.par_comm _ _).trans ((Cong.wrapNu_par_right n Q P).trans (Cong.wrapNu_cong n (Cong.par_comm _ _)))

private theorem wrapNu_add (a b : ℕ) (P : Term) : wrapNu (a + b) P = wrapNu a (wrapNu b P) := by
  induction a with | zero => simp [wrapNu] | succ _ ih => simp [wrapNu, Nat.succ_add, ih]

private theorem rename_wrapNu (f : ℕ → Name → Name) (k n : ℕ) (P : Term) :
    Proc.rename f k (wrapNu n P) = wrapNu n (Proc.rename f (k + n) P) := by
  induction n generalizing k with
  | zero => simp [wrapNu]
  | succ m ih => simp only [wrapNu, Proc.rename, ih, Nat.add_assoc, Nat.add_comm 1 m]

private theorem Cong.wrapNu_swap_at (n v : ℕ) (hv : v + 1 < n) (P : Term) :
    Cong (wrapNu n P) (wrapNu n (Proc.rename (fun j => swapNameAt j) v P)) := by
  have hn : n = (n - v - 2) + (2 + v) := by omega
  conv => lhs; rw [hn, wrapNu_add, wrapNu_add]
  conv => rhs; rw [hn, wrapNu_add, wrapNu_add]
  refine Cong.wrapNu_cong (n - v - 2) ?_; simp only [wrapNu]
  rw [← show (wrapNu v P).swap = wrapNu v (Proc.rename (fun j => swapNameAt j) v P) by
    simpa [Proc.swap] using rename_wrapNu (fun j => swapNameAt j) 0 v P]
  exact Cong.nu_swap () () (wrapNu v P)

private theorem Cong.wrapNu_closed_out (n : ℕ) {A B : Term} (hcl : A.freeVars = ∅) :
    Cong (wrapNu n (.par A B)) (.par A (wrapNu n B)) := by
  have hlift : (Proc.lift 0)^[n] A = A := by
    induction n with | zero => rfl | succ _ ih => rw [Function.iterate_succ_apply', ih, Proc.lift_of_closed hcl]
  have h := (Cong.wrapNu_par_right n A B).symm; rwa [hlift] at h

private theorem exists_prenex_atoms : (P : Term) →
    ∃ (n : ℕ) (cs : List Term), (∀ c ∈ cs, IsAtom c) ∧ Cong P (wrapNu n (parList cs))
  | .nil => ⟨0, [], by simp, .refl _⟩
  | .choice M => ⟨0, [.choice M], by simp [IsAtom], (Cong.par_nil _).symm⟩
  | .repl M => ⟨0, [.repl M], by simp [IsAtom], (Cong.par_nil _).symm⟩
  | .nu () P => let ⟨n, cs, hat, hc⟩ := exists_prenex_atoms P; ⟨n + 1, cs, hat, Cong.nu_cong () hc⟩
  | .par P Q => by
    obtain ⟨n₁, cs₁, hat₁, hc₁⟩ := exists_prenex_atoms P; obtain ⟨n₂, cs₂, hat₂, hc₂⟩ := exists_prenex_atoms Q
    have hiterR : ∀ (r m : ℕ) (xs : List Term),
        (Proc.rename (fun j => liftName (0 + j)) r)^[m] (parList xs) =
          parList (xs.map ((Proc.rename (fun j => liftName (0 + j)) r)^[m])) := fun r m xs => by
      induction m generalizing xs with
      | zero => simp
      | succ _ ih => rw [Function.iterate_succ_apply, parList_rename, ih, List.map_map]; rfl
    have hatR : ∀ (r m : ℕ) (c : Term), IsAtom c → IsAtom ((Proc.rename (fun j => liftName (0 + j)) r)^[m] c) := by
      intro r m c hc; induction m generalizing c with
      | zero => exact hc
      | succ _ ih =>
        rw [Function.iterate_succ_apply]
        cases c with | choice _ | repl _ => exact ih _ trivial | _ => exact hc.elim
    have hlw : ∀ (m : ℕ) (R : Term),
        (Proc.lift 0)^[m] (wrapNu n₂ R) = wrapNu n₂ ((Proc.rename (fun j => liftName (0 + j)) n₂)^[m] R) := by
      intro m R; induction m generalizing R with
      | zero => rfl
      | succ _ ih =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        simpa [Proc.lift, rename_wrapNu] using ih (Proc.rename (fun j => liftName (0 + j)) n₂ R)
    refine ⟨n₁ + n₂, cs₁.map ((Proc.lift 0)^[n₂]) ++ cs₂.map ((Proc.rename (fun j => liftName (0 + j)) n₂)^[n₁]), ?_,
      ?_⟩
    · intro c hc; rcases List.mem_append.mp hc with h | h <;> (
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
        first | exact hatR 0 n₂ x (hat₁ x hx) | exact hatR n₂ n₁ x (hat₂ x hx))
    · have hstep1 := (Cong.par_cong hc₁ hc₂).trans (Cong.wrapNu_par_left n₁ _ _); rw [hlw n₁ (parList cs₂)] at hstep1
      refine hstep1.trans (by
        rw [wrapNu_add]
        refine Cong.wrapNu_cong n₁ ((Cong.wrapNu_par_right n₂ _ _).trans (Cong.wrapNu_cong n₂ ?_))
        rw [show (Proc.lift 0)^[n₂] (parList cs₁) = parList (cs₁.map ((Proc.lift 0)^[n₂])) from hiterR 0 n₂ cs₁,
          hiterR n₂ n₁ cs₂]
        exact (parList_append _ _).symm)

private theorem Choice.freeVars_of_summands_nil : (M : Choice Unit) → choiceSummands M = [] → M.freeVars = ∅
  | .nil, _ => rfl
  | .prefix _ _, h => by simp [choiceSummands] at h
  | .sum M N, h => by
    simp only [choiceSummands, List.append_eq_nil_iff] at h
    simp [Choice.freeVars, Choice.freeVars_of_summands_nil M h.1, Choice.freeVars_of_summands_nil N h.2]

private theorem Choice.freeVars_of_summands_single : (M : Choice Unit) → (π : Prefix) → (P : Term) →
    choiceSummands M = [(π, P)] → M.freeVars = π.freeVars ∪ (if π.binders = 1 then shiftDown P.freeVars else P.freeVars)
  | .nil, _, _, h => by simp [choiceSummands] at h
  | .prefix π' _, _, _, h => by
    simp only [choiceSummands, List.cons.injEq, Prod.mk.injEq, and_true] at h
    rcases h with ⟨rfl, rfl⟩; cases π' <;> simp [Choice.freeVars, Prefix.binders]
  | .sum M N, π, P, h => by
    simp only [choiceSummands] at h; cases hM : choiceSummands M with
    | nil =>
      rw [hM, List.nil_append] at h
      simp [Choice.freeVars, Choice.freeVars_of_summands_nil M hM, Choice.freeVars_of_summands_single N π P h]
    | cons _ _ =>
      rw [hM, List.cons_append] at h; simp only [List.cons.injEq, List.append_eq_nil_iff] at h
      rcases h with ⟨rfl, rfl, hN⟩
      simp [Choice.freeVars, Choice.freeVars_of_summands_single M π P hM, Choice.freeVars_of_summands_nil N hN]

private theorem atom_good_fv {c : Term} (hat : IsAtom c) (hag : c.allGood) :
    (c.freeVars.card ≤ 1 ∧ ∀ v, c.linkIn v = 0) ∨
    (∃ x y, x ≠ y ∧ c.freeVars = {x, y} ∧ c.linkIn y = 1 ∧ (∀ v, v ≠ y → c.linkIn v = 0) ∧ c.hubUses x) := by
  have hM : ∀ (b : Bool) (M : Choice Unit), GoodChoice b M →
      (M.freeVars.card ≤ 1 ∧ ∀ v, M.isLinkTo v = false) ∨
      (b = false ∧ ∃ x y, x ≠ y ∧ M.freeVars = {x, y} ∧ M.isLinkTo y = true ∧
        (∀ v, v ≠ y → M.isLinkTo v = false) ∧ M.hubUses x) := by
    intro b M hg; rcases hg with h0 | ⟨π, P, hs, hbk, hnr⟩
    · exact .inl ⟨by simp [Choice.freeVars_of_summands_nil M h0],
        fun _ => by simp [Choice.isLinkTo, show M.prefixes = [] by rw [← choiceSummands_map_fst M, h0]; rfl]⟩
    · have hfv := Choice.freeVars_of_summands_single M π P hs
      have hp : M.prefixes = [π] := by rw [← choiceSummands_map_fst M, hs]; rfl
      rcases hbk with ⟨rfl, hc⟩ | ⟨x, rfl, hc⟩ | ⟨x, rfl, hc⟩ | ⟨x, rfl, hc⟩ | ⟨x, rfl, hc⟩ |
          ⟨x, rfl, hc⟩ | ⟨x, y, hne, rfl, hc⟩
      · have hhb : (hubBodyAt 0).freeVars = {0} := by
          ext v; simp [hubBodyAt, hubInpC, spokeSpawnC, spokeSpawnBody_freeVars, Proc.freeVars,
            Choice.freeVars, Prefix.freeVars, Name.freeVars]
        have hsd : shiftDown ({0} : Finset ℕ) = ∅ := by ext v; simp [mem_shiftDown]
        rw [hfv, Cong.freeVars_eq hc, hhb];
          simp [Prefix.freeVars, Name.freeVars, Prefix.binders, hsd, Choice.isLinkTo, hp]
      · rw [hfv, Cong.freeVars_eq hc];
          exact .inl ⟨by simp [Prefix.freeVars, Name.freeVars, Prefix.binders, Proc.freeVars],
          fun _ => by simp [Choice.isLinkTo, hp]⟩
      · rw [hfv, Cong.freeVars_eq hc]; have hsd : shiftDown (∅ : Finset ℕ) = ∅ := by ext v; simp
        exact .inl ⟨by simp [Prefix.freeVars, Name.freeVars, Prefix.binders, Proc.freeVars, hsd],
          fun _ => by simp [Choice.isLinkTo, hp]⟩
      · rw [hfv, Cong.freeVars_eq hc, spokeSpawnBody_freeVars];
          exact .inl ⟨by simp [Prefix.freeVars, Prefix.binders], fun _ => by simp [Choice.isLinkTo, hp]⟩
      · rw [hfv, Cong.freeVars_eq hc];
          exact .inl ⟨by simp [Prefix.freeVars, Prefix.binders, dOutP, Proc.freeVars, Choice.freeVars, Name.freeVars],
          fun _ => by simp [Choice.isLinkTo, hp]⟩
      · rw [hfv, Cong.freeVars_eq hc];
          exact .inl ⟨by simp [Prefix.freeVars, Name.freeVars, Prefix.binders, Proc.freeVars],
          fun _ => by simp [Choice.isLinkTo, hp]⟩
      · have hb : b = false := by cases b with | false => rfl | true => exact absurd (hnr rfl) (by simp [isLinkPrefix])
        refine .inr ⟨hb, x, y, hne, ?_, by simp [Choice.isLinkTo, hp],
          fun v hv => by simp [Choice.isLinkTo, hp, Ne.symm hv], ⟨_, _, hs, .inr (.inr (.inl ⟨y, rfl⟩))⟩⟩
        rw [hfv, Cong.freeVars_eq hc]; ext v;
          simp [Prefix.freeVars, Name.freeVars, Prefix.binders, readyOutP, Proc.freeVars, Choice.freeVars]
  cases c with
  | nil | nu _ _ | par _ _ => exact hat.elim
  | choice M =>
    rcases hM false M hag with ⟨hc, hl⟩ | ⟨_, x, y, hne, hf, hy, hny, hhu⟩
    · exact .inl ⟨hc, fun v => by simp [Proc.linkIn, hl v]⟩
    · exact .inr ⟨x, y, hne, hf, by simp [Proc.linkIn, hy], fun v hv => by simp [Proc.linkIn, hny v hv], hhu⟩
  | repl M => exact (hM true M hag).elim (fun ⟨hc, _⟩ => .inl ⟨hc, fun _ => rfl⟩) (fun ⟨hb, _⟩ => by cases hb)

private theorem card_shiftDown_le_one {S : Finset ℕ} (h : S.card ≤ 1) : (shiftDown S).card ≤ 1 := by
  rw [Finset.card_le_one] at h ⊢; intro a ha b hb; rw [mem_shiftDown] at ha hb;
    exact Nat.succ.inj (h (a + 1) ha (b + 1) hb)

private theorem push_single_var_binders : (m : ℕ) → (ds : List Term) →
    (∀ d ∈ ds, d.nestNu ≤ 1 ∧ d.freeVars.card ≤ 1) →
    ∃ Q : Term, Cong (wrapNu m (parList ds)) Q ∧ Q.nestNu ≤ 2
  | 0, ds, hds => ⟨parList ds, .refl _, (parList_nestNu_le 1 ds (fun d hd => (hds d hd).1)).trans (by omega)⟩
  | m + 1, ds, hds => by
    let p (d : Term) : Bool := decide (0 ∈ d.freeVars); let ds₀ := ds.filter p; let ds₁ := ds.filter (fun d => !p d)
    have h0out : 0 ∉ (parList ds₁).freeVars := fun hmem => by
      obtain ⟨d, hd, h0in⟩ := parList_mem_freeVars.mp hmem
      have hnp := (List.mem_filter.mp hd).2; simp only [p, Bool.not_eq_true', decide_eq_false_iff_not] at hnp;
        exact hnp h0in
    have hA_cl : (Proc.nu () (parList ds₀)).freeVars = ∅ := by
      have hsub : (parList ds₀).freeVars ⊆ {0} := parList_freeVars_subset ds₀ {0} (fun d hd v hv => by
        obtain ⟨hmem, hp⟩ := List.mem_filter.mp hd
        exact Finset.mem_singleton.mpr (Finset.card_le_one.mp (hds d hmem).2 v hv 0 (of_decide_eq_true hp)))
      ext v; simp only [Proc.freeVars, mem_shiftDown, Finset.notMem_empty, iff_false]
      intro hv; have := Finset.mem_singleton.mp (hsub hv); omega
    have hA_nest : (Proc.nu () (parList ds₀)).nestNu ≤ 2 := by
      have := parList_nestNu_le 1 ds₀ (fun d hd => (hds d (List.mem_filter.mp hd).1).1); simp only [Proc.nestNu]; omega
    have hds₁' : ∀ d ∈ ds₁.map Proc.unlift, d.nestNu ≤ 1 ∧ d.freeVars.card ≤ 1 := by
      intro d hd; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd; obtain ⟨hmem, hnp⟩ := List.mem_filter.mp hx
      simp only [p, Bool.not_eq_true', decide_eq_false_iff_not] at hnp
      exact ⟨by simpa [Proc.unlift, Proc.nestNu_rename] using (hds x hmem).1,
        by rw [Proc.freeVars_unlift hnp]; exact card_shiftDown_le_one (hds x hmem).2⟩
    obtain ⟨B', hB', hB'n⟩ := push_single_var_binders m (ds₁.map Proc.unlift) hds₁'
    refine ⟨.par (.nu () (parList ds₀)) B', ?_, max_le hA_nest hB'n⟩
    have hstep1 : Cong (wrapNu (m + 1) (parList ds)) (wrapNu m (.nu () (.par (parList ds₁) (parList ds₀)))) := by
      rw [wrapNu_add m 1];
        exact Cong.wrapNu_cong m (Cong.nu_cong () ((parList_filter_split p ds).trans (Cong.par_comm _ _)))
    have hstep2 : Cong (.nu () (.par (parList ds₁) (parList ds₀))) (.par (.nu () (parList ds₀)) (parList
      (ds₁.map Proc.unlift))) := by
      have hsc := Cong.scope_out_zero () (A := parList ds₁) (B := parList ds₀) h0out; rw [parList_unlift] at hsc;
        exact hsc.trans (Cong.par_comm _ _)
    exact hstep1.trans ((Cong.wrapNu_cong m hstep2).trans ((Cong.wrapNu_closed_out m hA_cl).trans (Cong.par_cong
      (.refl _) hB')))

private theorem list_le_sum_map {α : Type*} (f : α → ℕ) : (xs : List α) → ∀ {z : α}, z ∈ xs → f z ≤ (xs.map f).sum
  | [], _, hz => by cases hz
  | _ :: xs, _, hz => by
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hz with rfl | hz'
    · omega
    · have := list_le_sum_map f xs hz'; omega

private theorem list_sum_le_one_unique {α : Type*} (f : α → ℕ) : (xs : List α) →
    (xs.map f).sum ≤ 1 → ∀ {x y : α}, x ∈ xs → y ∈ xs → f x = 1 → f y = 1 → x = y
  | [], _, _, _, hx, _, _, _ => by cases hx
  | _ :: xs, hsum, _, _, hx, hy, hfx, hfy => by
    simp only [List.map_cons, List.sum_cons] at hsum
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · have := list_le_sum_map f xs hy'; omega
    · have := list_le_sum_map f xs hx'; omega
    · exact list_sum_le_one_unique f xs (by omega) hx' hy' hfx hfy

private theorem push_spoke_binders : (n : ℕ) → (atoms packed : List Term) →
    (∀ a ∈ atoms, IsAtom a) → StarValid (parList atoms) →
    (∀ p ∈ packed, p.nestNu ≤ 1 ∧ p.freeVars.card ≤ 1 ∧ ∀ w ∈ p.freeVars, (parList atoms).linkIn w = 0) →
    (∀ v ≥ n, (parList atoms).linkIn v = 0) →
    ∃ Q : Term, Cong (wrapNu n (.par (parList atoms) (parList packed))) Q ∧ Q.nestNu ≤ 2
  | n, atoms, packed, hat, hsv, hpk, hge => by
    by_cases hsp : ∃ v < n, (parList atoms).linkIn v ≠ 0
    · obtain ⟨v, hvn, hvne⟩ := hsp; cases n with | zero => omega | succ m =>
      have hbubble : ∀ (u : ℕ), u < m + 1 → ∀ (as ps : List Term),
          (∀ a ∈ as, IsAtom a) → StarValid (parList as) →
          (∀ p ∈ ps, p.nestNu ≤ 1 ∧ p.freeVars.card ≤ 1 ∧ ∀ w ∈ p.freeVars, (parList as).linkIn w = 0) →
          (∀ w ≥ m + 1, (parList as).linkIn w = 0) → (parList as).linkIn u ≠ 0 →
          ∃ (as' ps' : List Term),
            Cong (wrapNu (m + 1) (.par (parList as) (parList ps))) (wrapNu (m + 1) (.par (parList as') (parList ps'))) ∧
            (∀ a ∈ as', IsAtom a) ∧ StarValid (parList as') ∧
            (∀ p ∈ ps', p.nestNu ≤ 1 ∧ p.freeVars.card ≤ 1 ∧ ∀ w ∈ p.freeVars, (parList as').linkIn w = 0) ∧
            (∀ w ≥ m + 1, (parList as').linkIn w = 0) ∧ (parList as').linkIn 0 ≠ 0 := by
        intro u; induction u with
        | zero => intro _ as ps ha hs hp hg hne; exact ⟨as, ps, .refl _, ha, hs, hp, hg, hne⟩
        | succ u ih =>
          intro hu as ps ha hs hp hg hne; let swP (T : Term) : Term := Proc.rename (fun j => swapNameAt j) u T
          have hswC : Cong (wrapNu (m + 1) (.par (parList as) (parList ps)))
              (wrapNu (m + 1) (.par (parList (as.map swP)) (parList (ps.map swP)))) := by
            simpa only [Proc.rename,
              parList_rename] using Cong.wrapNu_swap_at (m + 1) u hu (.par (parList as) (parList ps))
          obtain ⟨_, hliA, _, hsvA⟩ := Proc.starMetrics_rename_swap u (parList as)
          have hliEq : ∀ y, (parList (as.map swP)).linkIn y =
              (parList as).linkIn (if y = u then u + 1 else if y = u + 1 then u else y) :=
            fun y => by simpa only [parList_rename] using hliA y
          have hs' : StarValid (parList (as.map swP)) := by rw [← parList_rename]; exact hsvA.mpr hs
          have ha' : ∀ a ∈ as.map swP, IsAtom a := fun a h => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h; have hax := ha x hx;
              cases x with | choice _ | repl _ => trivial | _ => exact hax.elim
          have hp' : ∀ p ∈ ps.map swP, p.nestNu ≤ 1 ∧ p.freeVars.card ≤ 1 ∧ ∀ w ∈ p.freeVars,
            (parList (as.map swP)).linkIn w = 0 := by
            intro p h; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h; obtain ⟨hn, hc, hl⟩ := hp x hx
            refine ⟨by simpa [swP, Proc.nestNu_rename] using hn, ?_, ?_⟩
            · rw [Proc.freeVars_rename_swap, Finset.card_le_one]; rw [Finset.card_le_one] at hc
              intro a ha' b hb'; simp only [swapVarSet, Finset.mem_image] at ha' hb'
              rcases ha' with ⟨a₀, ha₀, rfl⟩; rcases hb' with ⟨b₀, hb₀, rfl⟩; rw [hc a₀ ha₀ b₀ hb₀]
            · intro w hw; rw [Proc.freeVars_rename_swap] at hw; simp only [swapVarSet, Finset.mem_image] at hw
              rcases hw with ⟨w₀, hw₀, rfl⟩; rw [hliEq]
              rw [show (if (if w₀ = u then u + 1 else if w₀ = u + 1 then u else w₀) = u then u + 1
                else if (if w₀ = u then u + 1 else if w₀ = u + 1 then u else w₀) = u + 1 then u
                else (if w₀ = u then u + 1 else if w₀ = u + 1 then u else w₀)) = w₀ by split_ifs <;> omega]
              exact hl w₀ hw₀
          have hg' : ∀ w ≥ m + 1, (parList (as.map swP)).linkIn w = 0 := fun w hw => by
            rw [hliEq]; simp only [show w ≠ u by omega, show w ≠ u + 1 by omega, ↓reduceIte]; exact hg w hw
          obtain ⟨as', ps', hcc, r1, r2, r3, r4, r5⟩ :=
            ih (by omega) (as.map swP) (ps.map swP) ha' hs' hp' hg' (by rw [hliEq]; simpa using hne)
          exact ⟨as', ps', hswC.trans hcc, r1, r2, r3, r4, r5⟩
      obtain ⟨as', ps', hbc, ha', hs', hp', hg', h0ne⟩ := hbubble v hvn atoms packed hat hsv hpk hge hvne
      have h0eq : (parList as').linkIn 0 = 1 := by have := (hs'.link_bound 0).1; omega
      have h0nh : ¬ (parList as').hubUses 0 := (hs'.link_bound 0).2 h0eq
      let p0 (a : Term) : Bool := decide (0 ∈ a.freeVars); let a₀ := as'.filter p0;
        let a₁ := as'.filter (fun a => !p0 a)
      have hsplit := parList_filter_split p0 as'
      have hsv_split : StarValid (.par (parList a₀) (parList a₁)) := StarValid.of_cong hsplit hs'
      have h0out_a₁ : 0 ∉ (parList a₁).freeVars := fun hmem => by
        obtain ⟨a, ha, h0in⟩ := parList_mem_freeVars.mp hmem
        have hnp := (List.mem_filter.mp ha).2; simp only [p0, Bool.not_eq_true', decide_eq_false_iff_not] at hnp;
          exact hnp h0in
      have h0out_ps : 0 ∉ (parList ps').freeVars := fun hmem => by
        obtain ⟨p, hp, h0in⟩ := parList_mem_freeVars.mp hmem; exact h0ne ((hp' p hp).2.2 0 h0in)
      have ha₁_un_link : ∀ w, (parList (a₁.map Proc.unlift)).linkIn w = (parList a₁).linkIn (w + 1) := fun w => by
        have hli := (Proc.starMetrics_rename_lift 0 0 (parList a₁).unlift).2.1 (w + 1)
        rw [show Proc.rename (fun j =>
          liftName (0 + j)) 0 (parList a₁).unlift = parList a₁ from Proc.lift_unlift_of_not_mem h0out_a₁,
          parList_unlift] at hli
        simpa using hli.symm
      have ha₁_un_sv : StarValid (parList (a₁.map Proc.unlift)) := by
        have hsvL := (Proc.starMetrics_rename_lift 0 0 (parList a₁).unlift).2.2.2
        rw [show Proc.rename (fun j =>
          liftName (0 + j)) 0 (parList a₁).unlift = parList a₁ from Proc.lift_unlift_of_not_mem h0out_a₁,
          parList_unlift] at hsvL
        exact hsvL.mp hsv_split.2.2.2.2
      have hli_a₁_le : ∀ w, (parList a₁).linkIn w ≤ (parList as').linkIn w := fun w => by
        have heq := ((Cong.starValid_metrics hsplit).2 hs'.allGood).1 w
        change (parList as').linkIn w = (parList a₀).linkIn w + (parList a₁).linkIn w at heq; omega
      have hA_prop : (Proc.nu () (parList a₀)).nestNu ≤ 1 ∧ (Proc.nu () (parList a₀)).freeVars.card ≤ 1 ∧
          ∀ w ∈ (Proc.nu () (parList a₀)).freeVars, (parList (a₁.map Proc.unlift)).linkIn w = 0 := by
        have hmem_link : ∀ w ∈ (Proc.nu () (parList a₀)).freeVars,
            ∃ a ∈ a₀, a.freeVars = {w + 1, 0} ∧ a.linkIn 0 = 1 ∧ a.hubUses (w + 1) := by
          intro w hw; simp only [Proc.freeVars, mem_shiftDown] at hw; obtain ⟨a, ha, hw1⟩ := parList_mem_freeVars.mp hw
          obtain ⟨hamem, hap0⟩ := List.mem_filter.mp ha; have h0in : 0 ∈ a.freeVars := of_decide_eq_true hap0
          rcases atom_good_fv (ha' a hamem) (parList_allGood_mem hs'.allGood hamem) with ⟨hcard, _⟩ | ⟨x, y, _, hfv,
            hly, _, hhu⟩
          · have := Finset.card_le_one.mp hcard (w + 1) hw1 0 h0in; omega
          · have h0xy : 0 = x ∨ 0 = y := by simpa [hfv] using h0in
            have hwxy : w + 1 = x ∨ w + 1 = y := by simpa [hfv] using hw1
            rcases h0xy with rfl | rfl
            · exact (h0nh ((parList_hubUses as' 0).mpr ⟨a, hamem, hhu⟩)).elim
            · rcases hwxy with rfl | _
              · exact ⟨a, ha, hfv, hly, hhu⟩
              · omega
        refine ⟨?_, ?_, ?_⟩
        · have := parList_nestNu_le 0 a₀ (fun a ha => by
            have hax := ha' a (List.mem_filter.mp ha).1
            cases a with | choice _ | repl _ => exact Nat.le_refl 0 | _ => exact hax.elim)
          simp only [Proc.nestNu]; omega
        · rw [Finset.card_le_one]; intro w₁ hw₁ w₂ hw₂
          obtain ⟨a, ha, hfva, hla, _⟩ := hmem_link w₁ hw₁; obtain ⟨b, hb, hfvb, hlb, _⟩ := hmem_link w₂ hw₂
          have hab := list_sum_le_one_unique (·.linkIn 0) as' (by rw [← parList_linkIn]; omega)
            (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1 hla hlb
          subst hab; have hmem1 : w₁ + 1 ∈ ({w₂ + 1, 0} : Finset ℕ) := by rw [← hfvb, hfva]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1; omega
        · intro w hw; obtain ⟨a, ha, _, _, hhu⟩ := hmem_link w hw
          have hhub : (parList as').hubUses (w + 1) := (parList_hubUses as' (w + 1)).mpr ⟨a, (List.mem_filter.mp ha).1,
            hhu⟩
          have hli0 : (parList as').linkIn (w + 1) = 0 := by
            obtain ⟨hle, hnh⟩ := hs'.link_bound (w + 1); by_contra hne; exact hnh (by omega) hhub
          rw [ha₁_un_link w]; have := hli_a₁_le (w + 1); omega
      have hpk_next : ∀ p ∈ (Proc.nu () (parList a₀)) :: ps'.map Proc.unlift,
          p.nestNu ≤ 1 ∧ p.freeVars.card ≤ 1 ∧ ∀ w ∈ p.freeVars, (parList (a₁.map Proc.unlift)).linkIn w = 0 := by
        intro p hp; rcases List.mem_cons.mp hp with rfl | hpm
        · exact hA_prop
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hpm; obtain ⟨hn, hc, hl⟩ := hp' x hx
          have h0nx : 0 ∉ x.freeVars := fun h0 => h0ne (hl 0 h0)
          refine ⟨by simpa [Proc.unlift, Proc.nestNu_rename] using hn,
            by rw [Proc.freeVars_unlift h0nx]; exact card_shiftDown_le_one hc, fun w hw => ?_⟩
          rw [Proc.freeVars_unlift h0nx, mem_shiftDown] at hw; rw [ha₁_un_link w]
          have := hli_a₁_le (w + 1); have := hl (w + 1) hw; omega
      have ha_next : ∀ a ∈ a₁.map Proc.unlift, IsAtom a := fun a h => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h; have hax := ha' x (List.mem_filter.mp hx).1
        cases x with | choice _ | repl _ => trivial | _ => exact hax.elim
      have hge_next : ∀ w ≥ m, (parList (a₁.map Proc.unlift)).linkIn w = 0 := fun w hw => by
        rw [ha₁_un_link w]; have := hli_a₁_le (w + 1); have := hg' (w + 1) (by omega); omega
      obtain ⟨Q, hQ, hQn⟩ := push_spoke_binders m (a₁.map Proc.unlift)
        ((Proc.nu () (parList a₀)) :: ps'.map Proc.unlift) ha_next ha₁_un_sv hpk_next hge_next
      refine ⟨Q, ?_, hQn⟩
      have hstep1 : Cong (wrapNu (m + 1) (.par (parList as') (parList ps'))) (wrapNu m (.nu () (.par (.par
        (parList a₁) (parList ps')) (parList a₀)))) := by
        rw [wrapNu_add m 1]; refine Cong.wrapNu_cong m (Cong.nu_cong () ?_)
        exact (Cong.par_cong (hsplit.trans (Cong.par_comm _ _)) (.refl _)).trans
          ((Cong.par_assoc _ _ _).trans ((Cong.par_cong (.refl _) (Cong.par_comm _ _)).trans
            (Cong.par_assoc _ _ _).symm))
      have hstep2 : Cong (.nu () (.par (.par (parList a₁) (parList ps')) (parList a₀)))
          (.par (parList (a₁.map Proc.unlift)) (parList ((Proc.nu () (parList a₀)) :: ps'.map Proc.unlift))) := by
        have hsc := Cong.scope_out_zero () (A := .par (parList a₁) (parList ps'))
          (by simp [Proc.freeVars, h0out_a₁, h0out_ps]) (B := parList a₀)
        rw [show (Proc.par (parList a₁) (parList ps')).unlift =
          .par (parList (a₁.map Proc.unlift)) (parList (ps'.map Proc.unlift)) by
          simp only [Proc.unlift, Proc.rename, ← parList_unlift]] at hsc
        exact hsc.trans ((Cong.par_assoc _ _ _).trans (Cong.par_cong (.refl _) (Cong.par_comm _ _)))
      exact hbc.trans (hstep1.trans ((Cong.wrapNu_cong m hstep2).trans hQ))
    · push Not at hsp
      have hall0 : ∀ v, (parList atoms).linkIn v = 0 := fun v => if h : v < n then hsp v h else hge v (by omega)
      have hds : ∀ d ∈ atoms ++ packed, d.nestNu ≤ 1 ∧ d.freeVars.card ≤ 1 := by
        intro d hd; rcases List.mem_append.mp hd with ha | hp
        · rcases atom_good_fv (hat d ha) (parList_allGood_mem hsv.allGood ha) with ⟨hc, _⟩ | ⟨_, y, _, _, hly, _, _⟩
          · have hax := hat d ha
            exact ⟨by cases d with | choice _ | repl _ => exact Nat.zero_le 1 | _ => exact hax.elim, hc⟩
          · have hle : d.linkIn y ≤ (parList atoms).linkIn y := by
              rw [parList_linkIn]; exact list_le_sum_map (·.linkIn y) atoms ha
            rw [hall0 y, hly] at hle; omega
        · exact ⟨(hpk d hp).1, (hpk d hp).2.1⟩
      obtain ⟨Q, hQ, hQn⟩ := push_single_var_binders n (atoms ++ packed) hds
      exact ⟨Q, (Cong.wrapNu_cong n (parList_append atoms packed).symm).trans hQ, hQn⟩

/-- Every closed `StarValid` term is structurally congruent to a term of nesting depth at most `2`. -/
theorem StarValid.depth_le_two {P : Term} (hsv : StarValid P) (hcl : P.freeVars = ∅) : P.depth ≤ 2 := by
  obtain ⟨n, atoms, hat, hc⟩ := exists_prenex_atoms P
  have hsv' : StarValid (parList atoms) := by
    have h := StarValid.of_cong hc hsv; clear hc hsv hcl hat
    induction n with | zero => exact h | succ _ ih => exact ih h
  have hge : ∀ v ≥ n, (parList atoms).linkIn v = 0 := by
    intro v hv; have hcl' : (wrapNu n (parList atoms)).freeVars = ∅ := by rw [← Cong.freeVars_eq hc, hcl]
    have hvn : v ∉ (parList atoms).freeVars := fun hmem => by
      have hup : ∀ (k : ℕ) (R : Term) (w : ℕ), w + k ∈ R.freeVars → w ∈ (wrapNu k R).freeVars := fun k => by
        induction k with
        | zero => intro _ _ hw; simpa [wrapNu] using hw
        | succ k ih =>
          intro R w hw; simp only [wrapNu, Proc.freeVars, mem_shiftDown]
          exact ih R (w + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hw)
      have hmem' := hup n (parList atoms) (v - n) (by simpa [Nat.sub_add_cancel hv] using hmem)
      rw [hcl'] at hmem'; exact Finset.notMem_empty _ hmem'
    rw [parList_linkIn]
    exact List.sum_eq_zero (fun r hr => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
      have hvn_a : v ∉ a.freeVars := fun hma => hvn (parList_mem_freeVars.mpr ⟨a, ha, hma⟩)
      rcases atom_good_fv (hat a ha) (parList_allGood_mem hsv'.allGood ha) with ⟨_, hl0⟩ | ⟨_, _, _, hfv, _, hny, _⟩
      · exact hl0 v
      · exact hny v (fun hvy => hvn_a (by simp [hfv, hvy])))
  obtain ⟨Q, hQ, hQn⟩ := push_spoke_binders n atoms [] hat hsv' (by simp) hge
  exact le_trans (Nat.sInf_le ⟨Q, hc.trans ((Cong.wrapNu_cong n (Cong.par_nil _).symm).trans hQ), rfl⟩) hQn

/-- `nonHierProc` is `2`-depth-bounded. -/
theorem nonHierProc_isKDepthBounded : IsKDepthBounded nonHierProc 2 := fun _ hreach =>
  (nonHierProc_reach_starValid hreach).depth_le_two (nonHierProc_reach_closed hreach)

/-- `nonHierProc` is depth-bounded (at bound `k = 2`). -/
theorem nonHierProc_depthBounded : DepthBounded nonHierProc :=
  ⟨2, nonHierProc_isKDepthBounded⟩

/-! ### Non-Hierarchicality of `nonHierProc` (`ESOP '16`, Theorem 4) -/

/-- Activated hub node carrying `k` copies of `dOutP 0`. -/
private def hubNode (k : ℕ) : Term :=
  .nu () (.par (hubBodyAt 0) (.par (dSpawnR 0) (dOutPow 0 k)))

/-- Unpromoted spoke node attached to hub `var 1` carrying `k` copies of `dOutP 0`. -/
private def spokeNode (k : ℕ) : Term :=
  .nu () (.par (spokeLinkP 1 0) (.par (dSpawnR 0) (dOutPow 0 k)))

/-- `n` parallel spoke nodes carrying `K, K + 1, ..., K + n - 1` copies of `dOutP 0`. -/
private def spokesList (K : ℕ) : ℕ → Term
  | 0 => .nil
  | n + 1 => .par (spokeNode (K + n)) (spokesList K n)

/-- `spokesList K n` with spoke `i : Fin n` removed. -/
private def spokesListSkip (K : ℕ) : (n : ℕ) → Fin n → Term
  | 0, i => Fin.elim0 i
  | n + 1, i =>
    if h : i.1 = n then spokesList K n
    else .par (spokeNode (K + n)) (spokesListSkip K n ⟨i.1, by omega⟩)

private theorem spokesList_split (K : ℕ) : (n : ℕ) → (i : Fin n) →
    Cong (spokesList K n) (.par (spokeNode (K + i.1)) (spokesListSkip K n i))
  | 0, i => Fin.elim0 i
  | n + 1, i => by
    unfold spokesListSkip
    by_cases h : i.1 = n
    · simp only [h, ↓reduceDIte]; exact .refl _
    · simp only [h, ↓reduceDIte]
      exact (Cong.par_cong (.refl _) (spokesList_split K n ⟨i.1, by omega⟩)).trans
        ((Cong.par_assoc _ _ _).symm.trans
          ((Cong.par_cong (Cong.par_comm _ _) (.refl _)).trans (Cong.par_assoc _ _ _)))

private theorem dOutPow_metrics (x k : ℕ) :
    (dOutPow x k).dCountFree x = k ∧ (dOutPow x k).totalD = k ∧
    ¬ (dOutPow x k).hasReplSelfInpFree x ∧
    (∀ m, ¬ (dOutPow x k).hasLabeledHub m ()) ∧
    (∀ m, (dOutPow x k).dTaggedCount m () = 0) := by
  induction k with
  | zero => simp [dOutPow, Proc.dCountFree, Proc.totalD, Proc.hasReplSelfInpFree,
      Proc.hasLabeledHub, Proc.dTaggedCount]
  | succ k ih =>
    obtain ⟨a, b, c, d, e⟩ := ih
    refine ⟨by simp [dOutPow, dOutP, Proc.dCountFree, Choice.isDOut, Choice.prefixes, a]; omega,
      by simp [dOutPow, dOutP, Proc.totalD, Choice.isAnyDOut, Choice.prefixes, b]; omega,
      by simp [dOutPow, dOutP, Proc.hasReplSelfInpFree, c],
      fun m => by simp [dOutPow, dOutP, Proc.hasLabeledHub, d m],
      fun m => by simp [dOutPow, dOutP, Proc.dTaggedCount, e m]⟩

private theorem dOutPow_freeVars_subset (x k : ℕ) : (dOutPow x k).freeVars ⊆ {x} := by
  induction k with
  | zero => exact Finset.empty_subset _
  | succ k ih =>
    exact Finset.union_subset (by simp [dOutP, Proc.freeVars, Choice.freeVars, Prefix.freeVars,
      Name.freeVars]) ih

private theorem readyNode_freeVars (k : ℕ) : (readyNode k).freeVars = ∅ := by
  ext v
  simp only [readyNode, readyOutP, dSpawnR, dSpawnC, dOutP, Proc.freeVars, Choice.freeVars,
    Prefix.freeVars, Name.freeVars, mem_shiftDown, Finset.mem_union, Finset.mem_singleton,
    Finset.notMem_empty, or_false, false_or, iff_false, not_or]
  refine ⟨by omega, by omega, fun h => ?_⟩
  have := Finset.mem_singleton.mp (dOutPow_freeVars_subset 0 k h); omega

private theorem hubNode_freeVars (k : ℕ) : (hubNode k).freeVars = ∅ := by
  ext v
  simp only [hubNode, hubBodyAt, hubInpC, spokeSpawnC, spokeSpawnBody_freeVars, dSpawnR, dSpawnC,
    dOutP, Proc.freeVars, Choice.freeVars, Prefix.freeVars, Name.freeVars, mem_shiftDown,
    Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, or_false, false_or, iff_false,
    not_or]
  refine ⟨⟨by omega, by omega⟩, by omega, fun h => ?_⟩
  have := Finset.mem_singleton.mp (dOutPow_freeVars_subset 0 k h); omega

private theorem genP_freeVars : genP.freeVars = ∅ := by
  ext v
  have hhb : (hubBodyAt 0).freeVars = {0} := by
    ext w; simp [hubBodyAt, hubInpC, spokeSpawnC, spokeSpawnBody_freeVars, Proc.freeVars,
      Choice.freeVars, Prefix.freeVars, Name.freeVars]
  simp [genP, genC, Proc.freeVars, Choice.freeVars, Prefix.freeVars, Name.freeVars, hhb,
    mem_shiftDown]

private theorem genP_lift : Proc.lift 0 genP = genP := Proc.lift_of_closed genP_freeVars

private theorem readyNode_lift (k : ℕ) : Proc.lift 0 (readyNode k) = readyNode k :=
  Proc.lift_of_closed (readyNode_freeVars k)

private theorem hubNode_lift (k : ℕ) : Proc.lift 0 (hubNode k) = hubNode k :=
  Proc.lift_of_closed (hubNode_freeVars k)

private theorem reduces_activate_ready (k : ℕ) (R : Term) :
    Reduces (.par genP (.par (readyNode k) R)) (.par genP (.par (hubNode k) R)) := by
  have hbase : Reduces (.par genP (readyNode k)) (.par genP (hubNode k)) := by
    have hunf : Cong genP (.par (.choice genC) genP) := Cong.repl_unfold genC
    have hlift : Proc.lift 0 (.par (.choice genC) genP) = .par (.choice genC) genP :=
      Proc.lift_of_closed (by rw [← Cong.freeVars_eq hunf]; exact genP_freeVars)
    have h1 : Cong (.par genP (readyNode k))
        (.nu () (.par (.par (readyOutP 0) (.choice genC)) (.par genP (.par (dSpawnR 0) (dOutPow 0 k))))) := by
      have hsc := Cong.scope () (.par (.choice genC) genP) (.par (readyOutP 0) (.par (dSpawnR 0) (dOutPow 0 k)))
      rw [hlift] at hsc
      exact ((Cong.par_cong hunf (.refl _)).trans hsc).trans (Cong.nu_cong () ((Cong.par_assoc _ _ _).trans
        ((Cong.par_cong (.refl _) ((Cong.par_assoc _ _ _).symm.trans
          ((Cong.par_cong (Cong.par_comm _ _) (.refl _)).trans (Cong.par_assoc _ _ _)))).trans
          ((Cong.par_assoc _ _ _).symm.trans (Cong.par_cong (Cong.par_comm _ _) (.refl _))))))
    have hcomm : Reduces (.par (readyOutP 0) (.choice genC))
        (.par .nil ((hubBodyAt 0).subst (.var 0))) :=
      Reduces.comm (Choice.Offers.prefix _ _) (Choice.Offers.prefix _ _) (Reannot.refl _) (Reannot.refl _)
    rw [hubBodyAt_subst_var 0] at hcomm
    have h2 : Cong (.nu () (.par (.par .nil (hubBodyAt 0)) (.par genP (.par (dSpawnR 0) (dOutPow 0 k)))))
        (.par genP (hubNode k)) := by
      have hmid : Cong (.nu () (.par (.par .nil (hubBodyAt 0)) (.par genP (.par (dSpawnR 0) (dOutPow 0 k)))))
          (.nu () (.par (Proc.lift 0 genP) (.par (hubBodyAt 0) (.par (dSpawnR 0) (dOutPow 0 k))))) := by
        rw [genP_lift]
        exact Cong.nu_cong () ((Cong.par_cong ((Cong.par_comm _ _).trans (Cong.par_nil _)) (.refl _)).trans
          ((Cong.par_assoc _ _ _).symm.trans ((Cong.par_cong (Cong.par_comm _ _) (.refl _)).trans
            (Cong.par_assoc _ _ _))))
      exact hmid.trans (Cong.scope () genP _).symm
    exact Reduces.cong h1 (Reduces.nu () (Reduces.par _ hcomm)) h2
  exact Reduces.cong (Cong.par_assoc _ _ _).symm (Reduces.par R hbase) (Cong.par_assoc _ _ _)

private theorem reduces_dSpawn_succ (x k : ℕ) :
    Reduces (.par (dSpawnR x) (dOutPow x k)) (.par (dSpawnR x) (dOutPow x (k + 1))) :=
  Reduces.cong ((Cong.par_cong (Cong.repl_unfold (dSpawnC x)) (.refl _)).trans (Cong.par_assoc _ _ _))
    (Reduces.par _ (Reduces.tau (Reannot.refl _)))
    ((Cong.par_assoc _ _ _).symm.trans ((Cong.par_cong (Cong.par_comm _ _) (.refl _)).trans (Cong.par_assoc _ _ _)))

private theorem reduces_spokeNode_pump (k : ℕ) : ReflTransGen Reduces (spokeNode 0) (spokeNode k) := by
  induction k with
  | zero => exact .refl
  | succ m ih =>
      exact ih.tail (Reduces.nu () (Reduces.cong (Cong.par_comm _ _) (Reduces.par _ (reduces_dSpawn_succ 0 m))
      (Cong.par_comm _ _)))

private theorem reduces_spawn_one_spoke (c : ℕ) (A B : Term) :
    ReflTransGen Reduces (.par (hubBodyAt 0) (.par A B)) (.par (hubBodyAt 0) (.par A (.par (spokeNode c) B))) := by
  have hunf : Cong (hubBodyAt 0) (.par (.choice (spokeSpawnC 0)) (hubBodyAt 0)) :=
    (Cong.par_cong (.refl _) (Cong.repl_unfold (spokeSpawnC 0))).trans
      ((Cong.par_assoc _ _ _).symm.trans ((Cong.par_cong (Cong.par_comm _ _) (.refl _)).trans (Cong.par_assoc _ _ _)))
  have hfirst : Reduces (.par (hubBodyAt 0) (.par A B)) (.par (hubBodyAt 0) (.par A (.par (spokeNode 0) B))) :=
    Reduces.cong ((Cong.par_cong hunf (.refl _)).trans (Cong.par_assoc _ _ _))
      (Reduces.par _ (Reduces.tau (Reannot.refl _)))
      ((Cong.par_cong (Cong.nu_cong () (Cong.par_cong (.refl _) (Cong.par_nil _).symm)) (.refl _)).trans
        ((Cong.par_assoc _ _ _).symm.trans ((Cong.par_cong (Cong.par_comm _ _) (.refl _)).trans
          ((Cong.par_assoc _ _ _).trans (Cong.par_cong (.refl _)
            ((Cong.par_assoc _ _ _).symm.trans ((Cong.par_cong (Cong.par_comm _ _) (.refl _)).trans
              (Cong.par_assoc _ _ _))))))))
  refine ReflTransGen.head hfirst ((reduces_spokeNode_pump c).lift
    (fun X => .par (hubBodyAt 0) (.par A (.par X B))) (fun _ _ h =>
      Reduces.cong (Cong.par_comm _ _) (Reduces.par _ (Reduces.cong (Cong.par_comm _ _)
        (Reduces.par _ (Reduces.par _ h)) (Cong.par_comm _ _))) (Cong.par_comm _ _)))

private theorem reduces_spawn_spokes (k K m : ℕ) (R : Term) :
    ReflTransGen Reduces (.par genP (.par (hubNode k) R))
      (.par genP (.par (.nu () (.par (hubBodyAt 0) (.par (.par (dSpawnR 0) (dOutPow 0 k)) (spokesList K
        (m + 1))))) R)) := by
  have hrest : ReflTransGen Reduces
      (.par (hubBodyAt 0) (.par (.par (dSpawnR 0) (dOutPow 0 k)) (spokesList K 1)))
      (.par (hubBodyAt 0) (.par (.par (dSpawnR 0) (dOutPow 0 k)) (spokesList K (m + 1)))) := by
    induction m with | zero => exact .refl | succ r ih => exact ih.trans (reduces_spawn_one_spoke (K + (r + 1)) _ _)
  have hstep1 : ReflTransGen Reduces (.par (hubBodyAt 0) (.par (dSpawnR 0) (dOutPow 0 k)))
      (.par (hubBodyAt 0) (.par (.par (dSpawnR 0) (dOutPow 0 k)) (spokesList K 1))) := by
    cases reduces_spawn_one_spoke K (.par (dSpawnR 0) (dOutPow 0 k)) .nil using ReflTransGen.head_induction_on with
    | head hstep htail =>
        exact ReflTransGen.head (Reduces.cong (Cong.par_cong (.refl _) (Cong.par_nil _).symm) hstep (.refl _)) htail
  exact (hstep1.trans hrest).lift (fun X => .par genP (.par (.nu () X) R)) (fun _ _ h =>
    Reduces.cong (Cong.par_comm _ _) (Reduces.par _ (Reduces.par _ (Reduces.nu () h))) (Cong.par_comm _ _))

private theorem reduces_promote_spoke (k k' : ℕ) (S : Term) :
    Reduces (.nu () (.par (hubBodyAt 0) (.par (.par (dSpawnR 0) (dOutPow 0 k)) (.par (spokeNode k') S))))
      (.par (readyNode k') (.nu () (.par (hubBodyAt 0) (.par (.par (dSpawnR 0) (dOutPow 0 k)) S)))) := by
  let H : Term := Proc.par (hubBodyAt 0) (.par (.par (dSpawnR 0) (dOutPow 0 k)) S)
  let I : Choice Unit := Choice.prefix (.inp (.var 0)) .nil
  have hunf : Cong (hubBodyAt 0) (.par (.choice I) (hubBodyAt 0)) :=
    (Cong.par_cong (Cong.repl_unfold (hubInpC 0)) (.refl _)).trans (Cong.par_assoc _ _ _)
  have h1 : Cong (.nu () (.par (hubBodyAt 0) (.par (.par (dSpawnR 0) (dOutPow 0 k)) (.par (spokeNode k') S))))
      (.nu () (.nu () (.par (.par (spokeLinkP 1 0) (.choice (.prefix (.inp (.var 1)) .nil)))
        (.par (.par (dSpawnR 0) (dOutPow 0 k')) (Proc.lift 0 H))))) := by
    have ha : Cong (.par (hubBodyAt 0) (.par (.par (dSpawnR 0) (dOutPow 0 k)) (.par (spokeNode k') S))) (.par (.par
      (.choice I) H) (spokeNode k')) :=
      (Cong.par_cong (.refl _) ((Cong.par_cong (.refl _) (Cong.par_comm _ _)).trans (Cong.par_assoc _ _ _).symm)).trans
        ((Cong.par_assoc _ _ _).symm.trans (Cong.par_cong ((Cong.par_cong hunf (.refl _)).trans
          (Cong.par_assoc _ _ _)) (.refl _)))
    have hsc := Cong.scope () (.par (.choice I) H) (.par (spokeLinkP 1 0) (.par (dSpawnR 0) (dOutPow 0 k')))
    have hI : Choice.rename (fun k => liftName (0 + k)) 0 I = .prefix (.inp (.var 1)) .nil := by
      simp [I, Choice.rename, Prefix.rename, liftName, Proc.rename]
    refine Cong.nu_cong () (ha.trans (hsc.trans (Cong.nu_cong () ?_)))
    simp only [Proc.lift, Proc.rename, hI]
    exact (Cong.par_comm _ _).trans ((Cong.par_assoc _ _ _).trans ((Cong.par_cong (.refl _)
      ((Cong.par_assoc _ _ _).symm.trans ((Cong.par_cong (Cong.par_comm _ _) (.refl _)).trans
        (Cong.par_assoc _ _ _)))).trans
      (Cong.par_assoc _ _ _).symm))
  have hcomm : Reduces (.par (spokeLinkP 1 0) (.choice (.prefix (.inp (.var 1)) .nil))) (.par (readyOutP 0)
    ((.nil : Term).subst (.var 0))) :=
    Reduces.comm (Choice.Offers.prefix _ _) (Choice.Offers.prefix _ _) (Reannot.refl _) (Reannot.refl _)
  have h2 : Cong (.nu () (.nu () (.par (.par (readyOutP 0) ((.nil : Term).subst (.var 0))) (.par (.par (dSpawnR 0)
    (dOutPow 0 k')) (Proc.lift 0 H)))))
      (.par (readyNode k') (.nu () H)) := by
    have hstepA : Cong (.nu () (.par (.par (readyOutP 0) ((.nil : Term).subst (.var 0))) (.par (.par (dSpawnR 0)
      (dOutPow 0 k')) (Proc.lift 0 H))))
        (.par (readyNode k') H) :=
      (Cong.nu_cong () ((Cong.par_cong (Cong.par_nil _) (.refl _)).trans ((Cong.par_assoc _ _ _).symm.trans
        (Cong.par_comm _ _)))).trans
        ((Cong.scope () H _).symm.trans (Cong.par_comm _ _))
    have hstepB : Cong (.nu () (.par (readyNode k') H)) (.par (readyNode k') (.nu () H)) := by
      have hsc := (Cong.scope () (readyNode k') H).symm; rwa [readyNode_lift k'] at hsc
    exact (Cong.nu_cong () hstepA).trans hstepB
  exact Reduces.cong h1 (Reduces.nu () (Reduces.nu () (Reduces.par _ hcomm))) h2

private theorem Proc.hasLabeledHub_of_erase {T : Type u} {k : ℕ} : (A : Proc T) →
    (∀ t, A.hasLabeledHub k t → A.erase.hasLabeledHub k ()) ∧ (A.erase.hasLabeledHub k () → ∃ t, A.hasLabeledHub k t)
  | .nil | .choice _ | .repl _ => ⟨fun _ h => h, fun h => h.elim⟩
  | .par P Q => by
    obtain ⟨fP, bP⟩ := Proc.hasLabeledHub_of_erase P; obtain ⟨fQ, bQ⟩ := Proc.hasLabeledHub_of_erase Q
    exact ⟨fun t h => h.imp (fP t) (fQ t), fun h => h.elim (fun h1 => let ⟨t, ht⟩ := bP h1; ⟨t, .inl ht⟩)
      (fun h2 => let ⟨t, ht⟩ := bQ h2; ⟨t, .inr ht⟩)⟩
  | .nu s P => by
    obtain ⟨fP, bP⟩ := Proc.hasLabeledHub_of_erase P
    have hd : P.erase.dCountFree 0 = P.dCountFree 0 := Proc.dCountFree_relabel _ P 0
    have hr : P.erase.hasReplSelfInpFree 0 ↔ P.hasReplSelfInpFree 0 := Proc.hasReplSelfInpFree_relabel _ P 0
    exact ⟨fun t h => h.elim (fun ⟨_, h1, h2⟩ => .inl ⟨rfl,
        by change k ≤ P.erase.dCountFree 0; rwa [hd], hr.mpr h2⟩) (fun h => .inr (fP t h)),
      fun h => h.elim (fun ⟨_, h1, h2⟩ => ⟨s, .inl ⟨rfl,
        by change k ≤ P.erase.dCountFree 0 at h1; rwa [← hd], hr.mp h2⟩⟩)
        (fun h => let ⟨t, ht⟩ := bP h; ⟨t, .inr ht⟩)⟩

private theorem Proc.dTaggedCount_zero_of_totalD_lt {T : Type u} [DecidableEq T] (k : ℕ) (t : T) :
    (A : Proc T) → A.totalD < k → A.dTaggedCount k t = 0
  | .nil, _ | .choice _, _ | .repl _, _ => rfl
  | .par P Q, h => by
    simp only [Proc.totalD] at h
    simp [Proc.dTaggedCount, Proc.dTaggedCount_zero_of_totalD_lt k t P (by omega),
      Proc.dTaggedCount_zero_of_totalD_lt k t Q (by omega)]
  | .nu _ P, h => by
    simp only [Proc.totalD] at h; have := P.dCountFree_le_totalD 0
    simp only [Proc.dTaggedCount, Proc.dTaggedCount_zero_of_totalD_lt k t P h, Nat.add_zero]; split_ifs <;> [omega; rfl]

private theorem Proc.hasLabeledHub_false_of_totalD_lt {T : Type u} {k : ℕ} (t : T) :
    (A : Proc T) → A.totalD < k → ¬ A.hasLabeledHub k t
  | .nil, _ | .choice _, _ | .repl _, _ => fun h => h
  | .par P Q, h => by
    simp only [Proc.totalD] at h; rintro (h1 | h2)
    · exact Proc.hasLabeledHub_false_of_totalD_lt t P (by omega) h1
    · exact Proc.hasLabeledHub_false_of_totalD_lt t Q (by omega) h2
  | .nu _ P, h => by
    simp only [Proc.totalD] at h; rintro (⟨_, h1, _⟩ | h2)
    · have := P.dCountFree_le_totalD 0; omega
    · exact Proc.hasLabeledHub_false_of_totalD_lt t P h h2

private theorem dOutPow_annotated_dt0 {T : Type u} [DecidableEq T] (m : ℕ) (t : T) :
    (c : ℕ) → (Y : Proc T) → Y.erase = dOutPow 0 c → Y.dTaggedCount m t = 0
  | 0, Y, h => by rw [Proc.erase_eq_nil h]; rfl
  | c + 1, Y, h => by
    obtain ⟨U, V, rfl, hU, hV⟩ := Proc.erase_eq_par h; obtain ⟨_, rfl, _⟩ := Proc.erase_eq_choice hU
    simp [Proc.dTaggedCount, dOutPow_annotated_dt0 m t c V hV]

private theorem spokesList_dCountFree_and_dSafe (K n : ℕ) :
    (spokesList K n).dCountFree 0 = 0 ∧ (spokesList K n).dSafe := by
  induction n with
  | zero => exact ⟨rfl, trivial⟩
  | succ m ihm =>
    refine ⟨?_, ⟨⟨by simp [spokeLinkP, readyOutP, Proc.dSafe, Choice.dSafe, Prefix.dSafe],
      by simp [dSpawnR, dSpawnC, dOutP, Proc.dSafe, Choice.dSafe, Prefix.dSafe, Choice.isAnyDOut, Choice.prefixes],
        ?_⟩, ihm.2⟩⟩
    · simp only [spokesList, spokeNode, spokeLinkP, dSpawnR, Proc.dCountFree, Choice.isDOut, Choice.prefixes,
        Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ihm.1, Nat.add_zero]
      induction (K + m) with | zero => rfl | succ _ ihc => simp [dOutPow, dOutP, Proc.dCountFree, Choice.isDOut,
        Choice.prefixes, ihc]
    · induction (K + m) with | zero => trivial | succ _ ihc => exact ⟨by simp [dOutP, Proc.dSafe, Choice.dSafe,
        Prefix.dSafe], ihc⟩

private theorem spokesList_annotated {T : Type u} [DecidableEq T] (K : ℕ) (hK : 1 ≤ K) :
    (n : ℕ) → (A : Proc T) → A.erase = spokesList K n →
      (∀ k t, ¬ A.hasLabeledHub k t) ∧ (∀ m t, K + n ≤ m → A.dTaggedCount m t = 0) ∧
      ∃ (pos : Fin n → A.NuPos), Function.Injective pos ∧
        (∀ r : Fin n, ∃ e ∈ A.activeEdges, Sum.inl (pos r) ∈ e ∧ Sum.inr 0 ∈ e) ∧
        (∀ r : Fin n, ∀ s : T, s ≠ A.nuLabel (pos r) → A.dTaggedCount (K + r.1) s = 0)
  | 0, A, hA => by
    rw [Proc.erase_eq_nil hA]
    exact ⟨fun _ _ h => h, fun _ _ _ => rfl, ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i⟩⟩
  | n + 1, A, hA => by
    obtain ⟨A₁, A₂, rfl, h1, h2⟩ := Proc.erase_eq_par hA
    obtain ⟨t_n, B, rfl, hB⟩ := Proc.erase_eq_nu h1
    obtain ⟨hnh2, hdt0, pos₂, hinj₂, hedge₂, hdt₂⟩ := spokesList_annotated K hK n A₂ h2
    obtain ⟨B₁, B₂, rfl, hB₁, hB₂⟩ := Proc.erase_eq_par hB
    obtain ⟨M₁, rfl, hM₁⟩ := Proc.erase_eq_choice hB₁
    have hB_d0 : (Proc.par (.choice M₁) B₂).dCountFree 0 = K + n := by
      rw [← Proc.dCountFree_relabel (fun _ => ()), show Proc.relabel (fun _ => ()) _ = _ from hB]
      simp [spokeLinkP, dSpawnR, Proc.dCountFree, Choice.isDOut, Choice.prefixes, (dOutPow_metrics 0 (K + n)).1]
    have hB_nsi : ¬ (Proc.par (.choice M₁) B₂).hasReplSelfInpFree 0 := by
      rw [← Proc.hasReplSelfInpFree_relabel (fun _ => ()), show Proc.relabel (fun _ => ()) _ = _ from hB]
      simp [spokeLinkP, dSpawnR, dSpawnC, Proc.hasReplSelfInpFree, Choice.isSelfInp, Choice.prefixes,
        (dOutPow_metrics 0 (K + n)).2.2.1]
    have hB_noHub : ∀ k t, ¬ (Proc.par (.choice M₁) B₂).hasLabeledHub k t := fun k t h => by
      have he := (Proc.hasLabeledHub_of_erase (Proc.par (.choice M₁) B₂)).1 t h; rw [hB] at he
      simp [spokeLinkP, dSpawnR, Proc.hasLabeledHub, (dOutPow_metrics 0 (K + n)).2.2.2.1] at he
    have hB₂_dt : ∀ m t, B₂.dTaggedCount m t = 0 := fun m t => by
      obtain ⟨B₂a, B₂b, rfl, hB₂a, hB₂b⟩ := Proc.erase_eq_par hB₂
      have ha : B₂a.dTaggedCount m t = 0 := by cases B₂a with | repl _ => rfl | _ => cases hB₂a
      simp [Proc.dTaggedCount, ha, dOutPow_annotated_dt0 m t (K + n) B₂b hB₂b]
    have hnu_dt : ∀ m t, (Proc.nu t_n (.par (.choice M₁) B₂)).dTaggedCount m t = if t_n = t ∧ K + n = m then 1 else 0 :=
      fun m t => by simp [Proc.dTaggedCount, hB_d0, hB₂_dt]
    refine ⟨fun k t h => h.elim (fun h1 => h1.elim (fun ⟨_, _, hsi⟩ => hB_nsi hsi) (hB_noHub k t)) (hnh2 k t),
      fun m t hm => by
        change (Proc.nu t_n (.par (.choice M₁) B₂)).dTaggedCount m t + A₂.dTaggedCount m t = 0
        rw [hnu_dt m t, hdt0 m t (by omega), Nat.add_zero]; split_ifs <;> [omega; rfl], ?_⟩
    let pos : Fin (n + 1) → (Proc.par (.nu t_n (.par (.choice M₁) B₂)) A₂).NuPos := fun r =>
      if h : r.1 = n then Sum.inl (Sum.inl ()) else Sum.inr (pos₂ ⟨r.1, by omega⟩)
    refine ⟨pos, fun i j hij => ?_, fun r => ?_, fun r s hs => ?_⟩
    · dsimp only [pos] at hij; by_cases hi : i.1 = n <;> by_cases hj : j.1 = n
      · exact Fin.ext (by omega)
      · simp [hi, hj] at hij
      · simp [hi, hj] at hij
      · simp only [hi, hj, ↓reduceDIte] at hij
        exact Fin.ext (by simpa using congrArg Fin.val (hinj₂ (Sum.inr.inj hij)))
    · dsimp only [pos]; split_ifs with hr
      · have hM₁_fv : M₁.freeVars = {0, 1} := by
          rw [← Proc.freeVars_relabel.Choice.freeVars_relabel (fun _ => ()), hM₁]; ext v
          simp only [readyOutP, Choice.freeVars, Prefix.freeVars, Name.freeVars, Proc.freeVars,
            Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, Finset.notMem_empty, or_false, false_or]; tauto
        refine ⟨((M₁.freeVars.image Sum.inr).image mapLeft |>.image bindZero).image mapLeft,
          Set.mem_union_left _ ⟨_, ⟨_, Set.mem_union_left _ ⟨_, by simp [Proc.activeEdges, hM₁_fv], rfl⟩, rfl⟩, rfl⟩,
            ?_, ?_⟩
        · simp only [hM₁_fv, Finset.mem_image]
          exact ⟨Sum.inl (Sum.inl ()), ⟨Sum.inr 0, ⟨Sum.inr 0, ⟨0, by simp, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        · simp only [hM₁_fv, Finset.mem_image]
          exact ⟨Sum.inr 0, ⟨Sum.inr 1, ⟨Sum.inr 1, ⟨1, by simp, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      · obtain ⟨e, he, hpos, h0⟩ := hedge₂ ⟨r.1, by omega⟩
        exact ⟨e.image mapRight, Set.mem_union_right _ ⟨e, he, rfl⟩, Finset.mem_image.mpr ⟨Sum.inl _, hpos, rfl⟩,
          Finset.mem_image.mpr ⟨Sum.inr 0, h0, rfl⟩⟩
    · dsimp only [pos] at hs
      change (Proc.nu t_n (.par (.choice M₁) B₂)).dTaggedCount (K + r.1) s + A₂.dTaggedCount (K + r.1) s = 0
      rw [hnu_dt]; by_cases hr : r.1 = n
      · simp only [hr, ↓reduceDIte, Proc.nuLabel] at hs; rw [hr, hdt0 (K + n) s (Nat.le_refl _), Nat.add_zero]
        split_ifs with hc
        · exact (hs hc.1.symm).elim
        · rfl
      · simp only [hr, ↓reduceDIte, Proc.nuLabel] at hs; rw [hdt₂ ⟨r.1, by omega⟩ s hs, Nat.add_zero]
        split_ifs <;> [omega; rfl]

private theorem spokeNode_noHub (c k : ℕ) : ¬ (spokeNode c).hasLabeledHub k () := by
  rintro (⟨_, _, hsi⟩ | hinner)
  · simp [spokeLinkP, dSpawnR, dSpawnC, Proc.hasReplSelfInpFree, Choice.isSelfInp, Choice.prefixes,
      (dOutPow_metrics 0 c).2.2.1] at hsi
  · simp [spokeLinkP, dSpawnR, Proc.hasLabeledHub, (dOutPow_metrics 0 c).2.2.2.1] at hinner

private theorem spokesList_noHub (K : ℕ) : (n : ℕ) → (k : ℕ) → ¬ (spokesList K n).hasLabeledHub k ()
  | 0, _ => fun h => h
  | n + 1, k => fun h => h.elim (spokeNode_noHub (K + n) k) (spokesList_noHub K n k)

private theorem spokesListSkip_noHub (K : ℕ) : (n : ℕ) → (i : Fin n) → (k : ℕ) → ¬
  (spokesListSkip K n i).hasLabeledHub k ()
  | 0, i, _ => Fin.elim0 i
  | n + 1, i, k => by
    unfold spokesListSkip; by_cases h : i.1 = n
    · simp only [h, ↓reduceDIte]; exact spokesList_noHub K n k
    · simp only [h, ↓reduceDIte]
      exact fun hh => hh.elim (spokeNode_noHub (K + n) k) (spokesListSkip_noHub K n ⟨i.1, by omega⟩ k)

private theorem ReflTransGen_Reduces.dTaggedCount_eq_of_totalD_eq {T : Type u} [DecidableEq T]
    {A B : Proc T} (hreach : ReflTransGen Reduces A B) (hA : A.dSafe) (htot : A.totalD = B.totalD) :
    ∀ k, 1 ≤ k → ∀ t, A.dTaggedCount k t = B.dTaggedCount k t := by
  have hdSafe_reach : ∀ {X Y : Proc T}, ReflTransGen Reduces X Y → X.dSafe → Y.dSafe := fun h hX => by
    induction h with | refl => exact hX | tail _ hs ih => exact hs.dSafe ih
  have htot_mono : ∀ {X Y : Proc T}, ReflTransGen Reduces X Y → X.dSafe → X.totalD ≤ Y.totalD := fun h hX => by
    induction h with | refl => exact Nat.le_refl _ | tail h1 hs ih =>
      exact le_trans ih (hs.dMetrics_mono (hdSafe_reach h1 hX)).2.1
  induction hreach with
  | refl => intro _ _ _; rfl
  | @tail C D hAC hCD ih =>
    have hC_ds := hdSafe_reach hAC hA; have := htot_mono hAC hA; have := (hCD.dMetrics_mono hC_ds).2.1
    exact fun k hk t => (ih (by omega) k hk t).trans (((hCD.dMetrics_mono hC_ds).2.2.2.2 (by omega)).2 k hk t)

private theorem spokesList_totalD_split (K : ℕ) : (n : ℕ) → (i : Fin n) →
    (spokesList K n).totalD = K + i.1 + (spokesListSkip K n i).totalD
  | 0, i => Fin.elim0 i
  | n + 1, i => by
    unfold spokesListSkip; by_cases h : i.1 = n
    · simp only [h, ↓reduceDIte, spokesList, spokeNode, spokeLinkP, dSpawnR, Proc.totalD, Choice.isAnyDOut,
        Choice.prefixes, Bool.false_eq_true, ↓reduceIte, (dOutPow_metrics 0 (K + n)).2.1, Nat.zero_add]
    · simp only [h, ↓reduceDIte, spokesList, spokeNode, spokeLinkP, dSpawnR, Proc.totalD, Choice.isAnyDOut,
        Choice.prefixes, Bool.false_eq_true, ↓reduceIte, (dOutPow_metrics 0 (K + n)).2.1, Nat.zero_add]
      have ih := spokesList_totalD_split K n ⟨i.1, by omega⟩; dsimp only at ih; omega

/-- **Non-Hierarchicality (`ESOP '16`, Theorem 4):** `nonHierProc` is NOT reachably hierarchical. -/
theorem nonHierProc_not_reachHierarchical : ¬ ReachHierarchical nonHierProc := by
  rintro ⟨T, hfin, H, A₀, Reach, hA₀_er, hA₀_reach, hReach_tc, hstep⟩
  let _ : Fintype T := Fintype.ofFinite T; let _ : DecidableEq T := Classical.decEq T; let N := Fintype.card T
  have hlift : ∀ {A : Proc T} {Q : Term}, Reach A → ReflTransGen Reduces A.erase Q →
      ∃ B, Reach B ∧ B.erase = Q ∧ ReflTransGen Reduces A B := fun hRA hred => by
    induction hred with
    | refl => exact ⟨_, hRA, rfl, .refl⟩
    | tail _ hs ih =>
      obtain ⟨M, hRM, hMer, hAM⟩ := ih; obtain ⟨B, hRB, hBer, hMB⟩ := hstep M _ hRM (hMer ▸ hs)
      exact ⟨B, hRB, hBer, hAM.tail hMB⟩
  obtain ⟨A₁, hA₁_reach, hA₁_er, hA₁_r⟩ := hlift (Q := .par genP (.par (hubNode 1) .nil)) hA₀_reach (by
    rw [hA₀_er]
    exact ReflTransGen.single (Reduces.cong (Cong.par_cong (.refl _) (Cong.par_nil _).symm)
      (reduces_activate_ready 1 .nil) (.refl _)))
  have hA₀_ds : A₀.dSafe := by
    rw [← Proc.dSafe_relabel (fun _ => ()), show Proc.relabel (fun _ => ()) A₀ = A₀.erase from rfl, hA₀_er]
    exact nonHierProc_dSafe
  have hA₁_ds : A₁.dSafe := by
    clear hA₁_er hA₁_reach; induction hA₁_r with | refl => exact hA₀_ds | tail _ s ih => exact s.dSafe ih
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : T, A₁.hasLabeledHub 1 t₀ := (Proc.hasLabeledHub_of_erase A₁).2 (by
    rw [hA₁_er]
    exact .inr (.inl (.inl ⟨rfl, by simp [hubBodyAt, hubInpC, spokeSpawnC, dSpawnR, Proc.dCountFree,
      (dOutPow_metrics 0 1).1],
      by simp [hubBodyAt, hubInpC, Proc.hasReplSelfInpFree, Choice.isSelfInp, Choice.prefixes]⟩)))
  have hNpos : 0 < N := Fintype.card_pos_iff.mpr ⟨t₀⟩
  let Stage := Σ' (k : ℕ) (t : T) (R : Term) (A : Proc T),
    1 ≤ k ∧ Reach A ∧ A.erase = .par genP (.par (hubNode k) R) ∧ A.dSafe ∧ A.hasLabeledHub k t ∧ ¬ R.hasLabeledHub k ()
  have hnext : ∀ (s : Stage), ∃ (s' : Stage), H.Lt s.2.1 s'.2.1 := by
    rintro ⟨k, t, R, A, hk, hreachA, hAer, hAds, hAhub, hRnh⟩
    let K := (Proc.par genP (.par (hubNode k) R)).totalD + 1
    have hK_ge1 : 1 ≤ K := by omega
    have hK_gt_k : k < K := by
      have : (hubNode k).totalD = k := by simp [hubNode, hubBodyAt, hubInpC, spokeSpawnC, dSpawnR, Proc.totalD,
        (dOutPow_metrics 0 k).2.1]
      dsimp only [K]; simp only [Proc.totalD, this]; omega
    have hK_gt_R : R.totalD < K := by dsimp only [K]; simp only [Proc.totalD]; omega
    let P_star : Term :=
      .par genP (.par (.nu () (.par (hubBodyAt 0) (.par (.par (dSpawnR 0) (dOutPow 0 k)) (spokesList K N)))) R)
    obtain ⟨A_star, hAs_reach, hAs_er, hAs_r⟩ := hlift (Q := P_star) hreachA (by
      rw [hAer]; simpa [P_star, show N - 1 + 1 = N by omega] using reduces_spawn_spokes k K (N - 1) R)
    have hAs_tc : TCompatible H A_star := hReach_tc A_star hAs_reach
    have ⟨hAs_ds, hAs_hub⟩ := ReflTransGen_Reduces.hasLabeledHub_mono hAs_r hAds hk hAhub
    obtain ⟨Ag, Arest, rfl, hAg_er, hArest_er⟩ := Proc.erase_eq_par hAs_er
    obtain ⟨Ahub, AR, rfl, hAhub_er, hAR_er⟩ := Proc.erase_eq_par hArest_er
    obtain ⟨t_hub, Ahb_all, rfl, hAhb_all_er⟩ := Proc.erase_eq_nu hAhub_er
    obtain ⟨Ahb, Ahd_sp, rfl, hAhb_er, hAhd_sp_er⟩ := Proc.erase_eq_par hAhb_all_er
    obtain ⟨Ahd, Asp, rfl, hAhd_er, hAsp_er⟩ := Proc.erase_eq_par hAhd_sp_er
    obtain ⟨hAsp_nh, _, pos_sp, hinj_sp, hedge_sp, hdt_sp⟩ := spokesList_annotated K hK_ge1 N Asp hAsp_er
    have hthub_eq : t_hub = t := by
      rcases hAs_hub with h | ((⟨heq, _, _⟩ | (h | (h | h))) | h)
      · have he := (Proc.hasLabeledHub_of_erase Ag).1 t h; rw [hAg_er] at he; exact he.elim
      · exact heq
      · have he := (Proc.hasLabeledHub_of_erase Ahb).1 t h
        rw [hAhb_er] at he; simp [hubBodyAt, Proc.hasLabeledHub] at he
      · have he := (Proc.hasLabeledHub_of_erase Ahd).1 t h
        rw [hAhd_er] at he; simp [dSpawnR, Proc.hasLabeledHub, (dOutPow_metrics 0 k).2.2.2.1] at he
      · exact (hAsp_nh k t h).elim
      · exact (hRnh (by have he := (Proc.hasLabeledHub_of_erase AR).1 t h; rwa [hAR_er] at he)).elim
    let A_star_full := Proc.par Ag (.par (.nu t_hub (.par Ahb (.par Ahd Asp))) AR)
    let u_hub : A_star_full.NuPos := Sum.inr (Sum.inl (Sum.inl ()))
    let sp_pos : Fin N → A_star_full.NuPos := fun r => Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr (pos_sp r)))))
    have hadj_full : ∀ r : Fin N, A_star_full.NuAdj u_hub (sp_pos r) := fun r => by
      refine ⟨(fun hc => by dsimp only [u_hub, sp_pos] at hc; cases hc), ?_⟩
      obtain ⟨e, he, hpr, h0⟩ := hedge_sp r
      let _ := Proc.instDecidableEqNuPos (Ahd.par Asp); let _ := Proc.instDecidableEqNuPos (Ahb.par (Ahd.par Asp))
      let _ := Proc.instDecidableEqNuPos (Proc.nu t_hub (Ahb.par (Ahd.par Asp)))
      let _ := Proc.instDecidableEqNuPos ((Proc.nu t_hub (Ahb.par (Ahd.par Asp))).par AR)
      let _ := Proc.instDecidableEqNuPos A_star_full
      refine ⟨_, Set.mem_union_right _ (Set.mem_image_of_mem _ (Set.mem_union_left _ (Set.mem_image_of_mem _
        (Set.mem_image_of_mem _ (Set.mem_union_right _ (Set.mem_image_of_mem _ (Set.mem_union_right _
          (Set.mem_image_of_mem _ he)))))))),
        Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _
          (Finset.mem_image_of_mem _ h0)))),
        Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _
          (Finset.mem_image_of_mem _ hpr))))⟩
    obtain ⟨i₀, hi₀_lt⟩ := tCompatible_star_forces_child hAs_tc u_hub sp_pos
      (fun _ _ hij => hinj_sp (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inl.inj (Sum.inr.inj hij)))))) hadj_full
    let t' : T := Asp.nuLabel (pos_sp i₀); let k' : ℕ := K + i₀.1
    have hlt_tt' : H.Lt t t' := by rw [← hthub_eq]; simpa [A_star_full, u_hub, sp_pos, Proc.nuLabel, t'] using hi₀_lt
    have hk'_ge1 : 1 ≤ k' := by omega
    have hAs_dt_zero : ∀ s : T, s ≠ t' → A_star_full.dTaggedCount k' s = 0 := fun s hs => by
      have hAg_0 : Ag.dTaggedCount k' s = 0 := by cases Ag with | repl _ => rfl | _ => cases hAg_er
      have hAR_0 : AR.dTaggedCount k' s = 0 := Proc.dTaggedCount_zero_of_totalD_lt k' s AR (by
        rw [← Proc.totalD_relabel (fun _ => ()), show Proc.relabel (fun _ => ()) AR = R from hAR_er]; omega)
      have hAhb_0 : Ahb.dTaggedCount k' s = 0 := by
        obtain ⟨X, Y, rfl, hX, hY⟩ := Proc.erase_eq_par hAhb_er
        have hx : X.dTaggedCount k' s = 0 := by cases X with | repl _ => rfl | _ => cases hX
        have hy : Y.dTaggedCount k' s = 0 := by cases Y with | repl _ => rfl | _ => cases hY
        simp [Proc.dTaggedCount, hx, hy]
      have hAhd_0 : Ahd.dTaggedCount k' s = 0 := by
        obtain ⟨X, Y, rfl, hX, hY⟩ := Proc.erase_eq_par hAhd_er
        have hx : X.dTaggedCount k' s = 0 := by cases X with | repl _ => rfl | _ => cases hX
        simp [Proc.dTaggedCount, hx, dOutPow_annotated_dt0 k' s k Y hY]
      have hbody_d0 : (Proc.par Ahb (.par Ahd Asp)).dCountFree 0 = k := by
        rw [← Proc.dCountFree_relabel (fun _ => ()), show Proc.relabel (fun _ => ()) (Proc.par Ahb (.par Ahd Asp)) =
            .par (hubBodyAt 0) (.par (.par (dSpawnR 0) (dOutPow 0 k)) (spokesList K N)) from by
          simp [Proc.relabel, show Proc.relabel (fun _ => ()) Ahb = _ from hAhb_er,
            show Proc.relabel (fun _ => ()) Ahd = _ from hAhd_er, show Proc.relabel (fun _ => ()) Asp = _ from hAsp_er]]
        simp [hubBodyAt, hubInpC, spokeSpawnC, dSpawnR, Proc.dCountFree, (dOutPow_metrics 0 k).1,
          (spokesList_dCountFree_and_dSafe K N).1]
      have hsp_0 : Asp.dTaggedCount k' s = 0 := hdt_sp i₀ s hs
      simp [A_star_full, Proc.dTaggedCount, hAg_0, hAR_0, hAhb_0, hAhd_0, hbody_d0, hsp_0, show k ≠ k' by omega]
    let R' : Term :=
      .par (.nu () (.par (hubBodyAt 0) (.par (.par (dSpawnR 0) (dOutPow 0 k)) (spokesListSkip K N i₀)))) R
    have hP_mid_step : Reduces P_star (.par genP (.par (readyNode k') R')) :=
      Reduces.cong (Cong.par_cong (.refl _) (Cong.par_cong (Cong.nu_cong () (Cong.par_cong (.refl _) (Cong.par_cong
        (.refl _) (spokesList_split K N i₀)))) (.refl _)))
        (Reduces.cong (Cong.par_comm _ _) (Reduces.par _ (Reduces.cong (.refl _)
          (Reduces.par R (reduces_promote_spoke k k' (spokesListSkip K N i₀))) (Cong.par_assoc _ _ _)))
            (Cong.par_comm _ _)) (.refl _)
    obtain ⟨A_next, hAn_reach, hAn_er, hAn_r⟩ := hlift (Q := .par genP (.par (hubNode k') R')) hAs_reach (by
      rw [hAs_er]; exact ReflTransGen.head hP_mid_step (ReflTransGen.single (reduces_activate_ready k' R')))
    have hAn_ds : A_next.dSafe := by
      clear hAn_er hAn_reach; induction hAn_r with | refl => exact hAs_ds | tail _ s ih => exact s.dSafe ih
    have htot_eq : A_star_full.totalD = A_next.totalD := by
      rw [← Proc.totalD_relabel (fun _ => ()) A_star_full, ← Proc.totalD_relabel (fun _ => ()) A_next,
        show Proc.relabel (fun _ => ()) A_star_full = P_star from hAs_er,
        show Proc.relabel (fun _ => ()) A_next = .par genP (.par (hubNode k') R') from hAn_er]
      simp only [P_star, R', hubNode, genP, hubBodyAt, hubInpC, spokeSpawnC, dSpawnR, Proc.totalD,
        (dOutPow_metrics 0 k).2.1, (dOutPow_metrics 0 k').2.1, spokesList_totalD_split K N i₀]; omega
    obtain ⟨Ag', Arest', hAn_eq, _, hArest'_er⟩ := Proc.erase_eq_par hAn_er
    obtain ⟨Ahub', AR', hArest'_eq, hAhub'_er, _⟩ := Proc.erase_eq_par hArest'_er
    obtain ⟨t_new, B_new, hAhub'_eq, hB_new_er⟩ := Proc.erase_eq_nu hAhub'_er
    have hB_new_d0 : B_new.dCountFree 0 = k' := by
      rw [← Proc.dCountFree_relabel (fun _ => ()), show Proc.relabel (fun _ => ()) B_new = _ from hB_new_er]
      simp [hubBodyAt, hubInpC, spokeSpawnC, dSpawnR, Proc.dCountFree, (dOutPow_metrics 0 k').1]
    have hB_new_si : B_new.hasReplSelfInpFree 0 := by
      rw [← Proc.hasReplSelfInpFree_relabel (fun _ => ()), show Proc.relabel (fun _ => ()) B_new = _ from hB_new_er]
      simp [hubBodyAt, hubInpC, Proc.hasReplSelfInpFree, Choice.isSelfInp, Choice.prefixes]
    have ht_new_eq : t_new = t' := by
      by_contra hne
      have h0 : A_next.dTaggedCount k' t_new = 0 := by
        rw [← ReflTransGen_Reduces.dTaggedCount_eq_of_totalD_eq hAn_r hAs_ds htot_eq k' hk'_ge1 t_new]
        exact hAs_dt_zero t_new hne
      rw [hAn_eq, hArest'_eq, hAhub'_eq] at h0; simp only [Proc.dTaggedCount, hB_new_d0, true_and, ↓reduceIte] at h0
      omega
    subst ht_new_eq
    have hR'_nh : ¬ R'.hasLabeledHub k' () := by
      rintro ((⟨_, hd, _⟩ | (h | (h | h))) | hR_hub)
      · have hskip0 : (spokesListSkip K N i₀).dCountFree 0 = 0 := by
          have heq := (Cong.dMetrics_eq (spokesList_split K N i₀) (spokesList_dCountFree_and_dSafe K N).2).1 0
          rw [(spokesList_dCountFree_and_dSafe K N).1] at heq; simp only [Proc.dCountFree] at heq; omega
        have hbody : (Proc.par (hubBodyAt 0) (.par (.par (dSpawnR 0) (dOutPow 0 k))
          (spokesListSkip K N i₀))).dCountFree 0 = k := by
          simp [hubBodyAt, hubInpC, spokeSpawnC, dSpawnR, Proc.dCountFree, (dOutPow_metrics 0 k).1, hskip0]
        rw [hbody] at hd; omega
      · simp [hubBodyAt, Proc.hasLabeledHub] at h
      · simp [dSpawnR, Proc.hasLabeledHub, (dOutPow_metrics 0 k).2.2.2.1] at h
      · exact spokesListSkip_noHub K N i₀ k' h
      · exact Proc.hasLabeledHub_false_of_totalD_lt () R (by omega) hR_hub
    exact ⟨⟨k', t', R', A_next, hk'_ge1, hAn_reach, hAn_er, hAn_ds,
      by
        rw [hAn_eq, hArest'_eq, hAhub'_eq]
        exact .inr (.inl (.inl ⟨rfl, by rw [hB_new_d0], hB_new_si⟩)), hR'_nh⟩, hlt_tt'⟩
  let s₀ : Stage := ⟨1, t₀, .nil, A₁, Nat.le_refl 1, hA₁_reach, hA₁_er, hA₁_ds, ht₀, fun h => h⟩
  let stepFn : Stage → Stage := fun s => Classical.choose (hnext s)
  have hstepLt : ∀ s : Stage, H.Lt s.2.1 (stepFn s).2.1 := fun s => Classical.choose_spec (hnext s)
  let chain : ℕ → Stage := fun m => stepFn^[m] s₀
  have hchain_succ : ∀ m, chain (m + 1) = stepFn (chain m) := fun m => Function.iterate_succ_apply' stepFn m s₀
  have hchain_lt : ∀ m d : ℕ, H.Lt (chain m).2.1 (chain (m + d + 1)).2.1 := fun m d => by
    induction d with
    | zero => rw [Nat.add_zero, hchain_succ]; exact hstepLt (chain m)
    | succ d ih =>
      rw [show m + (d + 1) + 1 = (m + d + 1) + 1 by omega, hchain_succ]; exact ih.trans (hstepLt (chain (m + d + 1)))
  have hinj : Function.Injective (fun m : ℕ => (chain m).2.1) := fun a b hab => by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := hchain_lt a (b - a - 1); rw [show a + (b - a - 1) + 1 = b by omega] at h; exact h.ne hab
    · have h := hchain_lt b (a - b - 1); rw [show b + (a - b - 1) + 1 = a by omega] at h; exact h.ne hab.symm
  obtain ⟨_, _, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ => (chain m).2.1); exact hne (hinj heq)

/-- `nonHierProc` is NOT verbatim `Hierarchical`. -/
theorem nonHierProc_not_hierarchical : ¬ Hierarchical nonHierProc := fun h =>
  nonHierProc_not_reachHierarchical h.toReachHierarchical

/-- **Strict Separation (`ESOP '16`, Theorem 4 — Reachably Hierarchical):**
Every reachably hierarchical term is depth-bounded, and `nonHierProc` witnesses strict inclusion
`ReachHierarchical ⊊ DepthBounded`. -/
theorem reachHierarchical_ssubset_depthBounded :
    (∀ P : Term, ReachHierarchical P → DepthBounded P) ∧
    ∃ P : Term, DepthBounded P ∧ ¬ ReachHierarchical P :=
  ⟨fun _ h => h.depthBounded, nonHierProc, nonHierProc_depthBounded,
    nonHierProc_not_reachHierarchical⟩

/-- **Strict Separation (`ESOP '16`, Theorem 4 — Verbatim Hierarchical):**
Every hierarchical term is depth-bounded, and `nonHierProc` witnesses strict inclusion
`Hierarchical ⊊ DepthBounded`. -/
theorem hierarchical_ssubset_depthBounded :
    (∀ P : Term, Hierarchical P → DepthBounded P) ∧
    ∃ P : Term, DepthBounded P ∧ ¬ Hierarchical P :=
  ⟨fun _ h => h.depthBounded, nonHierProc, nonHierProc_depthBounded,
    nonHierProc_not_hierarchical⟩

end PNP.HierarchicalPiTypeForest

