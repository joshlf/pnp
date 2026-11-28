import PNP.BoundedDepthFregeAndInterpolation
import PNP.NaturalProofsBarrier
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Monotone Circuit Complexity, Karchmer–Wigderson Games, & the Razborov–Alon–Boppana Barrier

This module formalizes four connected results in monotone circuit complexity,
communication complexity, and propositional proof complexity. Every definition is
computable; the Karchmer–Wigderson monotone depth equivalence
(`kw_monotone_depth_iff`, `kw_min_depth_eq_monoFormula_min_depth`), `MonoFormula`
circuit compilation, `parityInterpCircuit_spec`, and
`approximator_cannot_close_under_negation` are strictly `Classical.choice`-free
(`[propext, Quot.sound]`), while the `Finset`-based combinatorial bounds
(`erdos_rado_sunflower`, `razborov_alon_boppana_*`, `dagRes_cliqueColoring_*`,
`monotone_parity_inapprox`) are constructively formulated and depend on
`Classical.choice` only through Mathlib's `Finset` membership infrastructure:

1. **Erdős–Rado Sunflower Lemma (`erdos_rado_sunflower`):**
   Defines `IsSunflower S core` for finite set families `S : Finset (Finset α)`
   and proves by induction on the set-size bound `ℓ` that any family `F` of sets
   of cardinality `≤ ℓ` with `F.card > ℓ! * (p - 1) ^ ℓ` (`1 ≤ p`) contains a
   sunflower of size `p`, handling empty sets explicitly without assuming uniform
   set cardinality.

2. **Razborov (1985) / Alon–Boppana (1987) Method of Approximations for `CLIQUE`:**
   Works directly over `PNP.BoundedDepthFregeAndInterpolation.MonotoneCircuit (n * n)`
   so circuit lower bounds compose with monotone feasible interpolation without
   translation glue. Represents approximators as families of at most
   `m = ℓ! * (p - 1) ^ ℓ` vertex subsets of size `≤ ℓ` reduced by repeated
   sunflower plucking (`PluckChain`), and proves exact finite-counting error
   bounds in `Nat`:
   - Zero positive error on `k`-cliques for `OR` gates and plucking, and at most
     `m ^ 2 * Nat.choose (n - (ℓ + 1)) (k - (ℓ + 1))` positive errors per `AND` gate.
   - At most `(ℓ.choose 2) ^ p * (k - 1) ^ n / (k - 1) ^ p` negative errors on
     `(k - 1)`-colorings per pluck step (proved by exact fiber counting over
     disjoint sunflower petals conditioned on the core coloring).
   - Combined master bound (`razborov_alon_boppana_master_bound`), explicit
     `2 ^ Ω(n ^ (1/8))` exponential monotone lower bound
     (`razborov_alon_boppana_exp_bound`), and superpolynomial monotone lower
     bound (`razborov_alon_boppana_superpoly`) for every monotone circuit
     separating `k`-cliques from `(k - 1)`-colorings (and hence for `hasClique`).

3. **Karchmer–Wigderson (`KW`) Monotone Depth Equivalence (`kw_monotone_depth_iff`):**
   Defines monotone Boolean formulas (`MonoFormula n`) and deterministic binary
   communication protocols (`KWProtocol n`) for the monotone Karchmer–Wigderson
   relation `KW_m(f)`. Proves constructively that minimum `KWProtocol` depth
   equals minimum `MonoFormula` depth (`kw_monotone_depth_iff`,
   `kw_min_depth_eq_monoFormula_min_depth`), and deduces an unconditional
   `Ω(n ^ (1/8))` `KW` communication depth lower bound for `CLIQUE`
   (`kw_clique_depth_lower_bound`).

4. **Bridge to `DAGRes` Monotone Feasible Interpolation & Non-Monotone Gap Barrier:**
   Constructs the explicit split CNF `cliqueColoringSplitCNF n k` with shared
   edge variables appearing only positively in the clique half, proves it is
   unsatisfiable, and composes `dagRes_monotone_feasible_interpolation` with
   `razborov_alon_boppana_exp_bound` to obtain an unconditional `2 ^ Ω(n ^ (1/8))`
   and superpolynomial lower bound on `DAGResProof` refutations of
   `cliqueColoringSplitCNF` (and on any proof system admitting polynomial-size
   Boolean monotone feasible interpolation). Finally, formalizes the
   monotone-vs-general barrier: why negation gates break monotone approximator
   closure (`approximator_cannot_close_under_negation`) and why `parityFn m` has
   a `≤ 4 * m`-gate general `InterpCircuit` while every `MonotoneCircuit` errs on
   at least `2 ^ (m - 2)` inputs (`parity_linear_interp_vs_monotone_inapprox`).

## Scope & Literature Notes

- Tardos (1988) proved an exponential separation between monotone and general
  circuits even for monotone functions in `P` (via the Lovász theta function),
  and Cavalar–Kumar–Rossman (`ECCC TR25-102`) survey contemporary frontiers in
  monotone circuit complexity and approximation methods.
- Pudlák's (1997) feasible interpolation for Cutting Planes extracts monotone
  *real* threshold circuits rather than Boolean `AND`/`OR` monotone circuits;
  our direct proof-complexity lower bound applies to general DAG Resolution and
  to any proof system admitting Boolean monotone feasible interpolation.
- Proving superpolynomial *general* (non-monotone) circuit lower bounds for
  `CLIQUE` remains open (`P ≠ NP`) and is obstructed both by the breakdown of
  approximator monotonicity under negation and by the Razborov–Rudich natural
  proofs barrier (`PNP.NaturalProofsBarrier`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MonotoneKWAndRazborovBarrier

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation

/-! ## Section 1: Finite Combinatorics Helpers & Constructive Erdős–Rado Sunflower Lemma -/

/-- A family `S` of finite sets is a sunflower with core `core` if every two
distinct sets in `S` intersect in exactly `core`. -/
def IsSunflower {α : Type*} [DecidableEq α]
    (S : Finset (Finset α)) (core : Finset α) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = core

/-- Constructive maximum-cardinality element of a nonempty `Finset` of `Finset`s,
avoiding `Classical.choice`. -/
theorem finset_exists_max_card {β : Type*} [DecidableEq β]
    (P : Finset (Finset β)) (hP : P.Nonempty) :
    ∃ M ∈ P, ∀ N ∈ P, N.card ≤ M.card := by
  induction P using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hP)
  | insert A P hA ih =>
      by_cases hPe : P.Nonempty
      · obtain ⟨M, hM, hmax⟩ := ih hPe
        by_cases hle : M.card ≤ A.card
        · refine ⟨A, Finset.mem_insert_self A P, fun N hN => ?_⟩
          rcases Finset.mem_insert.mp hN with rfl | hNP
          · exact Nat.le_refl _
          · exact Nat.le_trans (hmax N hNP) hle
        · refine ⟨M, Finset.mem_insert_of_mem hM, fun N hN => ?_⟩
          rcases Finset.mem_insert.mp hN with rfl | hNP
          · exact Nat.le_of_not_ge hle
          · exact hmax N hNP
      · rw [Finset.not_nonempty_iff_eq_empty] at hPe
        subst hPe
        refine ⟨A, Finset.mem_singleton_self A, fun N hN => ?_⟩
        rw [Finset.mem_singleton.mp hN]

/-- Finite pigeonhole principle on `Finset.sum`: if the sum of `f` over `U`
exceeds `U.card * m`, then some element `x ∈ U` satisfies `m < f x`. -/
theorem finset_sum_gt_mul_exists {α : Type*} [DecidableEq α]
    (U : Finset α) (f : α → Nat) (m : Nat) (h : U.card * m < ∑ x ∈ U, f x) :
    ∃ x ∈ U, m < f x := by
  induction U using Finset.induction with
  | empty => simp at h
  | insert a s ha ih =>
      rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha] at h
      by_cases hfa : m < f a
      · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
      · have hle : f a ≤ m := Nat.le_of_not_lt hfa
        have hlt : s.card * m < ∑ x ∈ s, f x := by
          rw [Nat.succ_mul] at h
          omega
        obtain ⟨x, hx, hfx⟩ := ih hlt
        exact ⟨x, Finset.mem_insert_of_mem hx, hfx⟩

/-- Every `Finset` of cardinality `≥ p` contains a subset of cardinality `p`
(constructive induction on the `Finset`). -/
theorem finset_exists_subset_card_eq {α : Type*} [DecidableEq α]
    (M : Finset α) {p : Nat} (hp : p ≤ M.card) :
    ∃ S ⊆ M, S.card = p :=
  Finset.exists_subset_card_eq hp

/-- Cardinality of a `biUnion` of sets each having cardinality `≤ k`. -/
theorem card_biUnion_le_mul {α β : Type*} [DecidableEq α] [DecidableEq β]
    (M : Finset α) (f : α → Finset β) (k : Nat)
    (hk : ∀ a ∈ M, (f a).card ≤ k) :
    (M.biUnion f).card ≤ M.card * k := by
  calc
    (M.biUnion f).card ≤ ∑ a ∈ M, (f a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ M, k := Finset.sum_le_sum hk
    _ = M.card * k := by simp

private theorem mem_biUnion_filter_of_inter {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {U : Finset α}
    (hcover : ∀ A ∈ F, ∃ x ∈ U, x ∈ A) :
    F ⊆ U.biUnion (fun x => F.filter (fun A => x ∈ A)) := by
  intro A hA
  obtain ⟨x, hxU, hxA⟩ := hcover A hA
  exact Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_filter.mpr ⟨hA, hxA⟩⟩

private theorem erdos_rado_exists_hitting_elem {α : Type*} [DecidableEq α]
    {F M : Finset (Finset α)} {ℓ p : Nat}
    (hp : 2 ≤ p) (hcard : ∀ A ∈ F, A.card ≤ ℓ + 1)
    (hbig : (ℓ + 1).factorial * (p - 1) ^ (ℓ + 1) < F.card)
    (hMF : M ⊆ F) (hMdisj : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
    (hMmax : ∀ N ⊆ F, (∀ A ∈ N, ∀ B ∈ N, A ≠ B → Disjoint A B) → N.card ≤ M.card)
    (hMcard : M.card ≤ p - 1) :
    ∃ x : α, ℓ.factorial * (p - 1) ^ ℓ < (F.filter (fun A => x ∈ A)).card := by
  have hins_disj : ∀ A ∈ F, A ∉ M → (∀ B ∈ M, Disjoint A B) → False := by
    intro A hAF hAM hdisjA
    have hle := hMmax (insert A M) (Finset.insert_subset hAF hMF) (fun X hX Y hY hXY => by
      rcases Finset.mem_insert.mp hX with rfl | hXM <;>
        rcases Finset.mem_insert.mp hY with rfl | hYM
      · exact False.elim (hXY rfl)
      · exact hdisjA Y hYM
      · exact (hdisjA X hXM).symm
      · exact hMdisj X hXM Y hYM hXY)
    rw [Finset.card_insert_of_notMem hAM] at hle
    omega
  let U : Finset α := M.biUnion id
  have hnonempty_hits : ∀ A ∈ F, A.Nonempty → ∃ x ∈ U, x ∈ A := by
    intro A hAF hAne
    by_cases hAM : A ∈ M
    · obtain ⟨x, hxA⟩ := hAne
      exact ⟨x, Finset.mem_biUnion.mpr ⟨A, hAM, hxA⟩, hxA⟩
    · by_cases hhit : ∃ x ∈ U, x ∈ A
      · exact hhit
      · exfalso
        refine hins_disj A hAF hAM fun B hBM => Finset.disjoint_left.mpr fun x hxA hxB =>
          hhit ⟨x, Finset.mem_biUnion.mpr ⟨B, hBM, hxB⟩, hxA⟩
  have hfact_eq : (ℓ + 1).factorial * (p - 1) ^ (ℓ + 1) =
      ((p - 1) * (ℓ + 1)) * (ℓ.factorial * (p - 1) ^ ℓ) := by
    rw [Nat.factorial_succ, Nat.pow_succ]; ac_rfl
  by_cases hempty : (∅ : Finset α) ∈ F
  · have hemptyM : (∅ : Finset α) ∈ M := by
      by_cases h0M : (∅ : Finset α) ∈ M
      · exact h0M
      · exact False.elim (hins_disj ∅ hempty h0M fun B _ => Finset.disjoint_empty_left B)
    have hU_eq : U = (M.erase ∅).biUnion id := by
      ext x
      simp only [U, Finset.mem_biUnion, id_eq, Finset.mem_erase]
      constructor
      · rintro ⟨A, hAM, hxA⟩
        refine ⟨A, ⟨?_, hAM⟩, hxA⟩
        rintro rfl
        exact Finset.notMem_empty x hxA
      · rintro ⟨A, ⟨_, hAM⟩, hxA⟩
        exact ⟨A, hAM, hxA⟩
    have hUcard : U.card ≤ (p - 2) * (ℓ + 1) := by
      rw [hU_eq]
      have hsub := card_biUnion_le_mul (M.erase ∅) id (ℓ + 1)
        (fun A hA => hcard A (hMF (Finset.mem_of_mem_erase hA)))
      have herase : (M.erase ∅).card = M.card - 1 := Finset.card_erase_of_mem hemptyM
      have hle_p : M.card - 1 ≤ p - 2 := by omega
      exact Nat.le_trans hsub (Nat.mul_le_mul_right (ℓ + 1) (herase ▸ hle_p))
    let F' := F.erase ∅
    have hF'cover : ∀ A ∈ F', ∃ x ∈ U, x ∈ A := by
      intro A hA
      have hAne : A ≠ ∅ := (Finset.mem_erase.mp hA).1
      exact hnonempty_hits A (Finset.mem_of_mem_erase hA) (Finset.nonempty_iff_ne_empty.mpr hAne)
    have hF'card : (ℓ + 1).factorial * (p - 1) ^ (ℓ + 1) ≤ F'.card := by
      have hce : F'.card = F.card - 1 := Finset.card_erase_of_mem hempty
      omega
    have hpos_m : 0 < ℓ.factorial * (p - 1) ^ ℓ :=
      Nat.mul_pos (Nat.factorial_pos ℓ) (Nat.pow_pos (by omega))
    have hstrict : U.card * (ℓ.factorial * (p - 1) ^ ℓ) < F'.card := by
      have hlt_p : (p - 2) * (ℓ + 1) < (p - 1) * (ℓ + 1) := by
        apply Nat.mul_lt_mul_of_pos_right (by omega) (Nat.succ_pos ℓ)
      have h1 : U.card * (ℓ.factorial * (p - 1) ^ ℓ) ≤
          ((p - 2) * (ℓ + 1)) * (ℓ.factorial * (p - 1) ^ ℓ) :=
        Nat.mul_le_mul_right _ hUcard
      have h2 : ((p - 2) * (ℓ + 1)) * (ℓ.factorial * (p - 1) ^ ℓ) <
          ((p - 1) * (ℓ + 1)) * (ℓ.factorial * (p - 1) ^ ℓ) :=
        Nat.mul_lt_mul_of_pos_right hlt_p hpos_m
      rw [← hfact_eq] at h2
      exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h2 hF'card)
    have hsum : F'.card ≤ ∑ x ∈ U, (F'.filter (fun A => x ∈ A)).card :=
      Nat.le_trans (Finset.card_le_card (mem_biUnion_filter_of_inter hF'cover))
        Finset.card_biUnion_le
    obtain ⟨x, _, hxbig⟩ :=
      finset_sum_gt_mul_exists U (fun x => (F'.filter (fun A => x ∈ A)).card)
        (ℓ.factorial * (p - 1) ^ ℓ) (Nat.lt_of_lt_of_le hstrict hsum)
    refine ⟨x, Nat.lt_of_lt_of_le hxbig (Finset.card_le_card ?_)⟩
    intro A hA
    have ⟨hAF', hxA⟩ := Finset.mem_filter.mp hA
    exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hAF', hxA⟩
  · have hFcover : ∀ A ∈ F, ∃ x ∈ U, x ∈ A := by
      intro A hAF
      have hAne : A ≠ ∅ := fun h => hempty (h ▸ hAF)
      exact hnonempty_hits A hAF (Finset.nonempty_iff_ne_empty.mpr hAne)
    have hUcard : U.card ≤ (p - 1) * (ℓ + 1) := by
      have hsub := card_biUnion_le_mul M id (ℓ + 1) (fun A hA => hcard A (hMF hA))
      exact Nat.le_trans hsub (Nat.mul_le_mul_right (ℓ + 1) hMcard)
    have hsum : F.card ≤ ∑ x ∈ U, (F.filter (fun A => x ∈ A)).card :=
      Nat.le_trans (Finset.card_le_card (mem_biUnion_filter_of_inter hFcover))
        Finset.card_biUnion_le
    have hstrict : U.card * (ℓ.factorial * (p - 1) ^ ℓ) <
        ∑ x ∈ U, (F.filter (fun A => x ∈ A)).card := by
      have h1 : U.card * (ℓ.factorial * (p - 1) ^ ℓ) ≤
          ((p - 1) * (ℓ + 1)) * (ℓ.factorial * (p - 1) ^ ℓ) :=
        Nat.mul_le_mul_right _ hUcard
      rw [← hfact_eq] at h1
      exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le hbig hsum)
    obtain ⟨x, _, hxbig⟩ :=
      finset_sum_gt_mul_exists U (fun x => (F.filter (fun A => x ∈ A)).card)
        (ℓ.factorial * (p - 1) ^ ℓ) hstrict
    exact ⟨x, hxbig⟩

/-- **Erdős–Rado Sunflower Lemma (1960):**
Any finite family `F` of sets of cardinality `≤ ℓ` with
`F.card > ℓ! * (p - 1) ^ ℓ` (for `1 ≤ p`) contains a sunflower of size `p`. -/
theorem erdos_rado_sunflower {α : Type*} [DecidableEq α]
    (ℓ p : Nat) (hp : 1 ≤ p) :
    ∀ (F : Finset (Finset α)),
      (∀ A ∈ F, A.card ≤ ℓ) →
      ℓ.factorial * (p - 1) ^ ℓ < F.card →
      ∃ S ⊆ F, ∃ core : Finset α, S.card = p ∧ IsSunflower S core := by
  induction ℓ with
  | zero =>
      intro F hcard hbig
      exfalso
      have hsub : F ⊆ {∅} := by
        intro A hA
        rw [Finset.mem_singleton]
        exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hcard A hA))
      have hle : F.card ≤ 1 := by
        simpa using Finset.card_le_card hsub
      simp only [Nat.factorial_zero, Nat.pow_zero, Nat.mul_one] at hbig
      omega
  | succ ℓ ih =>
      intro F hcard hbig
      by_cases hp1 : p = 1
      · subst hp1
        have hFne : F.Nonempty := Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hbig)
        obtain ⟨A, hAF⟩ := hFne
        refine ⟨{A}, Finset.singleton_subset_iff.mpr hAF, ∅, Finset.card_singleton A, ?_⟩
        intro X hX Y hY hXY
        rw [Finset.mem_singleton.mp hX, Finset.mem_singleton.mp hY] at hXY
        exact False.elim (hXY rfl)
      · have hp2 : 2 ≤ p := by omega
        have hmax_disj : ∃ M ∈ F.powerset,
            (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧
            ∀ N ∈ F.powerset, (∀ A ∈ N, ∀ B ∈ N, A ≠ B → Disjoint A B) → N.card ≤ M.card := by
          let P := F.powerset.filter (fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
          have hP_ne : P.Nonempty := by
            refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset F, ?_⟩⟩
            intro A hA; exact False.elim (Finset.notMem_empty A hA)
          obtain ⟨M, hMP, hMmax⟩ := finset_exists_max_card P hP_ne
          have ⟨hMF, hMd⟩ := Finset.mem_filter.mp hMP
          exact ⟨M, hMF, hMd, fun N hNF hNd => hMmax N (Finset.mem_filter.mpr ⟨hNF, hNd⟩)⟩
        obtain ⟨M, hMFp, hMdisj, hMmax⟩ := hmax_disj
        have hMF : M ⊆ F := Finset.mem_powerset.mp hMFp
        by_cases hMp : p ≤ M.card
        · obtain ⟨S, hSM, hScard⟩ := finset_exists_subset_card_eq M hMp
          refine ⟨S, Finset.Subset.trans hSM hMF, ∅, hScard, ?_⟩
          intro A hA B hB hAB
          exact Finset.disjoint_iff_inter_eq_empty.mp (hMdisj A (hSM hA) B (hSM hB) hAB)
        · have hMle : M.card ≤ p - 1 := by omega
          obtain ⟨x, hxbig⟩ := erdos_rado_exists_hitting_elem hp2 hcard hbig hMF hMdisj
            (fun N hNF hNd => hMmax N (Finset.mem_powerset.mpr hNF) hNd) hMle
          let Fx := F.filter (fun A => x ∈ A)
          let G := Fx.image (fun A => A.erase x)
          have hinj : Set.InjOn (fun A : Finset α => A.erase x) (Fx : Set (Finset α)) := by
            intro A hA B hB heq
            dsimp only at heq
            have hxA : x ∈ A := (Finset.mem_filter.mp hA).2
            have hxB : x ∈ B := (Finset.mem_filter.mp hB).2
            rw [← Finset.insert_erase hxA, ← Finset.insert_erase hxB, heq]
          have hGcard : ℓ.factorial * (p - 1) ^ ℓ < G.card := by
            rw [Finset.card_image_of_injOn hinj]
            exact hxbig
          have hGsize : ∀ B ∈ G, B.card ≤ ℓ := by
            intro B hB
            obtain ⟨A, hAFx, rfl⟩ := Finset.mem_image.mp hB
            have hAF : A ∈ F := (Finset.mem_filter.mp hAFx).1
            have hxA : x ∈ A := (Finset.mem_filter.mp hAFx).2
            have hAcard := hcard A hAF
            rw [Finset.card_erase_of_mem hxA]
            omega
          obtain ⟨S', hS'G, core', hS'card, hS'sun⟩ := ih G hGsize hGcard
          have hnotmem : ∀ B ∈ S', x ∉ B := by
            intro B hB
            obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp (hS'G hB)
            exact Finset.notMem_erase x A
          let S := S'.image (insert x)
          have hinj_ins : Set.InjOn (insert x) (S' : Set (Finset α)) := by
            intro A hA B hB heq
            have h1 := congrArg (fun T => T.erase x) heq
            simpa [Finset.erase_insert (hnotmem A hA), Finset.erase_insert (hnotmem B hB)] using h1
          have hSF : S ⊆ F := by
            intro A hA
            obtain ⟨B, hBS', rfl⟩ := Finset.mem_image.mp hA
            obtain ⟨A₀, hA₀Fx, hB_eq⟩ := Finset.mem_image.mp (hS'G hBS')
            have hxA₀ : x ∈ A₀ := (Finset.mem_filter.mp hA₀Fx).2
            have hA₀F : A₀ ∈ F := (Finset.mem_filter.mp hA₀Fx).1
            rw [← hB_eq, Finset.insert_erase hxA₀]
            exact hA₀F
          refine ⟨S, hSF, insert x core', ?_, ?_⟩
          · rw [Finset.card_image_of_injOn hinj_ins, hS'card]
          · intro A hA B hB hAB
            obtain ⟨A', hA'S', rfl⟩ := Finset.mem_image.mp hA
            obtain ⟨B', hB'S', rfl⟩ := Finset.mem_image.mp hB
            have hne : A' ≠ B' := fun h => hAB (congrArg (insert x) h)
            rw [← Finset.insert_inter_distrib, hS'sun A' hA'S' B' hB'S' hne]

/-! ## Section 2: Graph Assignments, Cliques, Colorings, & Approximator Plucking -/

/-- Encode an ordered vertex pair `(u, v)` on `n` vertices as an input index in `Fin (n * n)`. -/
def edgeVar (n : Nat) (u v : Fin n) : Fin (n * n) :=
  ⟨u.val * n + v.val, by
    have hu : u.val + 1 ≤ n := u.isLt
    have hv : v.val < n := v.isLt
    calc
      u.val * n + v.val < u.val * n + n := Nat.add_lt_add_left hv _
      _ = (u.val + 1) * n := by rw [Nat.succ_mul]
      _ ≤ n * n := Nat.mul_le_mul_right n hu⟩

/-- Extract the source vertex `u` from an encoded edge index `e : Fin (n * n)`. -/
def edgeSrc {n : Nat} (e : Fin (n * n)) : Fin n :=
  ⟨e.val / n, by
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact False.elim (Nat.not_lt_zero _ e.isLt)
      · exact hpos
    exact Nat.div_lt_of_lt_mul e.isLt⟩

/-- Extract the destination vertex `v` from an encoded edge index `e : Fin (n * n)`. -/
def edgeDst {n : Nat} (e : Fin (n * n)) : Fin n :=
  ⟨e.val % n, by
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact False.elim (Nat.not_lt_zero _ e.isLt)
      · exact hpos
    exact Nat.mod_lt e.val hn⟩

/-- `edgeSrc` recovers `u` from `edgeVar n u v`. -/
@[simp] theorem edgeSrc_edgeVar {n : Nat} (u v : Fin n) :
    edgeSrc (edgeVar n u v) = u := by
  apply Fin.ext
  dsimp only [edgeSrc, edgeVar]
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  rw [Nat.mul_comm u.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero]

/-- `edgeDst` recovers `v` from `edgeVar n u v`. -/
@[simp] theorem edgeDst_edgeVar {n : Nat} (u v : Fin n) :
    edgeDst (edgeVar n u v) = v := by
  apply Fin.ext
  dsimp only [edgeDst, edgeVar]
  rw [Nat.mul_comm u.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]

/-- Reconstructing `edgeVar n (edgeSrc e) (edgeDst e)` returns `e`. -/
@[simp] theorem edgeVar_edgeSrc_edgeDst {n : Nat} (e : Fin (n * n)) :
    edgeVar n (edgeSrc e) (edgeDst e) = e := by
  apply Fin.ext
  dsimp only [edgeVar, edgeSrc, edgeDst]
  rw [Nat.mul_comm, Nat.div_add_mod]

/-- Positive test input: edge assignment of the `k`-clique on vertex subset `S`. -/
def cliqueAssign {n : Nat} (S : Finset (Fin n)) : Assignment (n * n) :=
  fun e => decide (edgeSrc e ∈ S ∧ edgeDst e ∈ S ∧ edgeSrc e ≠ edgeDst e)

/-- Evaluating `cliqueAssign S` on `edgeVar n u v`. -/
theorem cliqueAssign_edgeVar {n : Nat} (S : Finset (Fin n)) (u v : Fin n) :
    cliqueAssign S (edgeVar n u v) = true ↔ u ∈ S ∧ v ∈ S ∧ u ≠ v := by
  simp only [cliqueAssign, edgeSrc_edgeVar, edgeDst_edgeVar, decide_eq_true_eq]

/-- Negative test input: complete `c`-partite graph induced by vertex coloring `col`. -/
def coloringAssign {n c : Nat} (col : Fin n → Fin c) : Assignment (n * n) :=
  fun e => decide (col (edgeSrc e) ≠ col (edgeDst e))

/-- Evaluating `coloringAssign col` on `edgeVar n u v`. -/
theorem coloringAssign_edgeVar {n c : Nat} (col : Fin n → Fin c) (u v : Fin n) :
    coloringAssign col (edgeVar n u v) = true ↔ col u ≠ col v := by
  simp only [coloringAssign, edgeSrc_edgeVar, edgeDst_edgeVar, decide_eq_true_eq]

/-- Graph predicate `CLIQUE_{n, k}`: `z` contains a `k`-element vertex subset with all
distinct pairs connected by edges. -/
def hasClique (n k : Nat) (z : Assignment (n * n)) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → z (edgeVar n u v) = true

/-- Every `k`-element vertex subset `S` yields a positive instance of `hasClique n k`. -/
theorem hasClique_cliqueAssign {n k : Nat} {S : Finset (Fin n)} (hS : S.card = k) :
    hasClique n k (cliqueAssign S) :=
  ⟨S, hS, fun _ hu _ hv huv => (cliqueAssign_edgeVar S _ _).mpr ⟨hu, hv, huv⟩⟩

/-- No `(k - 1)`-coloring assignment contains a `k`-clique (by finite pigeonhole). -/
theorem not_hasClique_coloringAssign {n k : Nat} (hk : 1 ≤ k)
    (col : Fin n → Fin (k - 1)) :
    ¬ hasClique n k (coloringAssign col) := by
  rintro ⟨S, hScard, hclique⟩
  have hinj : Set.InjOn col (S : Set (Fin n)) := by
    intro u hu v hv heq
    by_cases huv : u = v
    · exact huv
    · exfalso
      have hne := (coloringAssign_edgeVar col u v).mp (hclique u hu v hv huv)
      exact hne heq
  have hle : S.card ≤ (Finset.univ : Finset (Fin (k - 1))).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (Finset.subset_univ _)
  rw [hScard, Finset.card_univ, Fintype.card_fin] at hle
  omega

/-- A `MonotoneCircuit (n * n)` separates `k`-cliques from `(k - 1)`-colorings if it accepts
every `cliqueAssign S` (`S.card = k`) and rejects every `coloringAssign col`. -/
def SeparatesCliqueColoring (n k : Nat) (C : MonotoneCircuit (n * n)) : Prop :=
  (∀ S : Finset (Fin n), S.card = k → C.eval (cliqueAssign S) = true) ∧
  (∀ col : Fin n → Fin (k - 1), C.eval (coloringAssign col) = false)

/-- A `MonotoneCircuit (n * n)` computes `hasClique n k` on all edge assignments. -/
def ComputesClique (n k : Nat) (C : MonotoneCircuit (n * n)) : Prop :=
  ∀ z : Assignment (n * n), C.eval z = true ↔ hasClique n k z

/-- Any circuit computing `hasClique n k` separates `k`-cliques from `(k - 1)`-colorings. -/
theorem separatesCliqueColoring_of_computesClique {n k : Nat} (hk : 1 ≤ k)
    {C : MonotoneCircuit (n * n)} (hC : ComputesClique n k C) :
    SeparatesCliqueColoring n k C := by
  refine ⟨fun S hS => (hC _).mpr (hasClique_cliqueAssign hS), fun col => ?_⟩
  cases h : C.eval (coloringAssign col) with
  | false => rfl
  | true => exact False.elim (not_hasClique_coloringAssign hk col ((hC _).mp h))

/-- Erdős–Rado family-size threshold `m = ℓ! * (p - 1) ^ ℓ` for approximators. -/
def sunflowerThreshold (ℓ p : Nat) : Nat :=
  ℓ.factorial * (p - 1) ^ ℓ

/-- A vertex coloring `col` is rainbow (injective) on vertex subset `X`. -/
def isRainbow {n c : Nat} (col : Fin n → Fin c) (X : Finset (Fin n)) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, u ≠ v → col u ≠ col v

instance instDecidableIsRainbow {n c : Nat} (col : Fin n → Fin c) (X : Finset (Fin n)) :
    Decidable (isRainbow col X) :=
  inferInstanceAs (Decidable (∀ u ∈ X, ∀ v ∈ X, u ≠ v → col u ≠ col v))

/-- Evaluate an approximator family `A` on a clique `S`: true iff some `X ∈ A` satisfies `X ⊆ S`. -/
def approxClique {n : Nat} (A : Finset (Finset (Fin n))) (S : Finset (Fin n)) : Bool :=
  decide (∃ X ∈ A, X ⊆ S)

/-- Evaluate an approximator family `A` on a coloring `col`: true iff some `X ∈ A` is rainbow. -/
def approxColor {n c : Nat} (A : Finset (Finset (Fin n))) (col : Fin n → Fin c) : Bool :=
  decide (∃ X ∈ A, isRainbow col X)

/-- Approximator validity: cardinality at most `sunflowerThreshold ℓ p`, every set of size `≤ ℓ`. -/
def ValidApprox {n : Nat} (ℓ p : Nat) (A : Finset (Finset (Fin n))) : Prop :=
  A.card ≤ sunflowerThreshold ℓ p ∧ ∀ X ∈ A, X.card ≤ ℓ

/-- Colorings where plucking sunflower `S` to `core` introduces a false positive:
`core` is rainbow under `col`, yet no petal-extended set `X ∈ S` is rainbow. -/
def badColoringsForPluck {n c : Nat}
    (S : Finset (Finset (Fin n))) (core : Finset (Fin n)) : Finset (Fin n → Fin c) :=
  Finset.univ.filter (fun col => isRainbow col core ∧ ∀ X ∈ S, ¬ isRainbow col X)

/-- Witness trace of repeated sunflower plucking from family `F` to `F'` in `steps` steps,
accumulating the union `bads` of per-step false-positive coloring sets. -/
inductive PluckChain {n : Nat} (c ℓ p : Nat) :
    Finset (Finset (Fin n)) → Finset (Finset (Fin n)) → Nat →
    Finset (Fin n → Fin c) → Prop where
  | refl (F : Finset (Finset (Fin n))) : PluckChain c ℓ p F F 0 ∅
  | step {F F' : Finset (Finset (Fin n))} {S : Finset (Finset (Fin n))}
      {core : Finset (Fin n)} {steps : Nat} {bads : Finset (Fin n → Fin c)}
      (hSF : S ⊆ F) (hScard : S.card = p) (hsun : IsSunflower S core)
      (hrest : PluckChain c ℓ p (insert core (F \ S)) F' steps bads) :
      PluckChain c ℓ p F F' (steps + 1) (badColoringsForPluck S core ∪ bads)

/-- Every set in a sunflower of size `≥ 2` contains the sunflower's core. -/
theorem core_subset_of_isSunflower {α : Type*} [DecidableEq α]
    {S : Finset (Finset α)} {core : Finset α}
    (hS2 : 2 ≤ S.card) (hsun : IsSunflower S core) {A : Finset α} (hA : A ∈ S) :
    core ⊆ A := by
  have hne : (S.erase A).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hA]
    omega
  obtain ⟨B, hB⟩ := hne
  have hBA : B ≠ A := (Finset.mem_erase.mp hB).1
  have hBS : B ∈ S := Finset.mem_of_mem_erase hB
  rw [← hsun A hA B hBS hBA.symm]
  exact Finset.inter_subset_left

/-- Plucking preserves the `≤ ℓ` set-size invariant. -/
theorem PluckChain.size_le {n c ℓ p : Nat} (hp : 2 ≤ p)
    {F F' : Finset (Finset (Fin n))} {steps : Nat} {bads : Finset (Fin n → Fin c)}
    (hch : PluckChain c ℓ p F F' steps bads) :
    (∀ X ∈ F, X.card ≤ ℓ) → ∀ X ∈ F', X.card ≤ ℓ := by
  induction hch with
  | refl _ => exact id
  | @step F F' S core steps bads hSF hScard hsun _ ih =>
      intro hF
      apply ih
      intro X hX
      rcases Finset.mem_insert.mp hX with rfl | hXs
      · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨A, hAS⟩ := hSne
        have hsub := core_subset_of_isSunflower (by omega) hsun hAS
        exact Nat.le_trans (Finset.card_le_card hsub) (hF A (hSF hAS))
      · exact hF X (Finset.mem_sdiff.mp hXs).1

/-- Plucking introduces zero positive error on `k`-cliques: replacing petals by their core
can only shrink sets and therefore preserves `approxClique`. -/
theorem PluckChain.pos_mono {n c ℓ p : Nat} (hp : 2 ≤ p)
    {F F' : Finset (Finset (Fin n))} {steps : Nat} {bads : Finset (Fin n → Fin c)}
    (hch : PluckChain c ℓ p F F' steps bads) (K : Finset (Fin n)) :
    approxClique F K = true → approxClique F' K = true := by
  induction hch with
  | refl _ => exact id
  | @step F F' S core steps bads hSF hScard hsun _ ih =>
      intro hFK
      apply ih
      obtain ⟨X, hXF, hXK⟩ := of_decide_eq_true hFK
      apply decide_eq_true
      by_cases hXS : X ∈ S
      · refine ⟨core, Finset.mem_insert_self core _, ?_⟩
        exact Finset.Subset.trans (core_subset_of_isSunflower (by omega) hsun hXS) hXK
      · exact ⟨X, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hXF, hXS⟩), hXK⟩

/-- Any coloring newly accepted after a pluck chain must belong to `bads`. -/
theorem PluckChain.neg_err_mem {n c ℓ p : Nat}
    {F F' : Finset (Finset (Fin n))} {steps : Nat} {bads : Finset (Fin n → Fin c)}
    (hch : PluckChain c ℓ p F F' steps bads) (col : Fin n → Fin c) :
    approxColor F' col = true → approxColor F col = false → col ∈ bads := by
  induction hch with
  | refl _ =>
      intro h1 h2
      rw [h1] at h2
      cases h2
  | @step F F' S core steps bads hSF _ _ _ ih =>
      intro hF' hF
      by_cases hmid : approxColor (insert core (F \ S)) col = true
      · obtain ⟨X, hXins, hXrain⟩ := of_decide_eq_true hmid
        rcases Finset.mem_insert.mp hXins with rfl | hXdiff
        · apply Finset.mem_union_left
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ col, hXrain, fun Y hYS hYrain => ?_⟩
          have hFT : approxColor F col = true := decide_eq_true ⟨Y, hSF hYS, hYrain⟩
          rw [hFT] at hF
          cases hF
        · exfalso
          have hFT : approxColor F col = true :=
            decide_eq_true ⟨X, (Finset.mem_sdiff.mp hXdiff).1, hXrain⟩
          rw [hFT] at hF
          cases hF
      · have hmidF : approxColor (insert core (F \ S)) col = false :=
          Bool.eq_false_iff.mpr hmid
        exact Finset.mem_union_right _ (ih hF' hmidF)

/-- Constructive existence of a plucking chain reducing any `≤ ℓ`-set family `F` to
size `≤ sunflowerThreshold ℓ p` in at most `F.card - sunflowerThreshold ℓ p` steps. -/
theorem exists_pluckChain {n : Nat} (c ℓ p : Nat) (hp : 2 ≤ p) :
    ∀ (k : Nat) (F : Finset (Finset (Fin n))),
      F.card ≤ k →
      (∀ X ∈ F, X.card ≤ ℓ) →
      ∃ F' steps bads,
        PluckChain c ℓ p F F' steps bads ∧
        ValidApprox ℓ p F' ∧
        steps ≤ F.card - sunflowerThreshold ℓ p := by
  intro k
  induction k with
  | zero =>
      intro F hFcard hFsize
      have h0 : F.card = 0 := Nat.eq_zero_of_le_zero hFcard
      refine ⟨F, 0, ∅, PluckChain.refl F, ⟨by omega, hFsize⟩, Nat.zero_le _⟩
  | succ k ih =>
      intro F hFcard hFsize
      by_cases hle : F.card ≤ sunflowerThreshold ℓ p
      · refine ⟨F, 0, ∅, PluckChain.refl F, ⟨hle, hFsize⟩, Nat.zero_le _⟩
      · have hgt : sunflowerThreshold ℓ p < F.card := Nat.lt_of_not_ge hle
        obtain ⟨S, hSF, core, hScard, hsun⟩ :=
          erdos_rado_sunflower ℓ p (by omega) F hFsize hgt
        let F₁ := insert core (F \ S)
        have hF₁_card_le : F₁.card ≤ F.card - 1 := by
          have h1 : F₁.card ≤ (F \ S).card + 1 := Finset.card_insert_le core (F \ S)
          have h2 : (F \ S).card = F.card - S.card := Finset.card_sdiff_of_subset hSF
          have hSp : S.card ≤ F.card := Finset.card_le_card hSF
          omega
        have hF₁_k : F₁.card ≤ k := by omega
        have hF₁_size : ∀ X ∈ F₁, X.card ≤ ℓ := by
          intro X hX
          rcases Finset.mem_insert.mp hX with rfl | hXd
          · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨A, hAS⟩ := hSne
            exact Nat.le_trans
              (Finset.card_le_card (core_subset_of_isSunflower (by omega) hsun hAS))
              (hFsize A (hSF hAS))
          · exact hFsize X (Finset.mem_sdiff.mp hXd).1
        obtain ⟨F', steps, bads, hch, hval, hsteps⟩ := ih F₁ hF₁_k hF₁_size
        refine ⟨F', steps + 1, badColoringsForPluck S core ∪ bads,
          PluckChain.step hSF hScard hsun hch, hval, ?_⟩
        omega

/-! ## Section 3: Exact Finite Counting Bounds & Razborov–Alon–Boppana `CLIQUE` Lower Bound -/

/-- Set of `c`-colorings agreeing with `col₀` outside vertex set `U`. -/
def agreeOutside {n c : Nat} (U : Finset (Fin n)) (col₀ : Fin n → Fin c) :
    Finset (Fin n → Fin c) :=
  Finset.univ.filter (fun col => ∀ v, v ∉ U → col v = col₀ v)

/-- Set of `c`-colorings agreeing with `col₀` on vertex set `D`. -/
def colorFiber {n c : Nat} (D : Finset (Fin n)) (col₀ : Fin n → Fin c) :
    Finset (Fin n → Fin c) :=
  Finset.univ.filter (fun col => ∀ v ∈ D, col v = col₀ v)

/-- `colorFiber D col₀` equals `agreeOutside (Finset.univ \ D) col₀`. -/
theorem colorFiber_eq_agreeOutside {n c : Nat} (D : Finset (Fin n)) (col₀ : Fin n → Fin c) :
    colorFiber D col₀ = agreeOutside (Finset.univ \ D) col₀ := by
  ext col
  simp only [colorFiber, agreeOutside, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff, not_and, not_not]

/-- Exact cardinality of `agreeOutside U col₀`: equals `c ^ U.card`. -/
theorem card_agreeOutside {n c : Nat} (U : Finset (Fin n)) :
    ∀ col₀ : Fin n → Fin c, (agreeOutside U col₀).card = c ^ U.card := by
  induction U using Finset.induction with
  | empty =>
      intro col₀
      have heq : agreeOutside (∅ : Finset (Fin n)) col₀ = {col₀} := by
        ext col
        simp only [agreeOutside, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, not_false_eq_true, forall_const, Finset.mem_singleton]
        exact ⟨fun h => funext h, fun h v => congrFun h v⟩
      rw [heq, Finset.card_singleton, Finset.card_empty, Nat.pow_zero]
  | insert a U ha ih =>
      intro col₀
      have hdecomp : agreeOutside (insert a U) col₀ =
          (Finset.univ : Finset (Fin c)).biUnion
            (fun k => agreeOutside U (Function.update col₀ a k)) := by
        ext col
        simp only [agreeOutside, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, not_or, Finset.mem_biUnion]
        constructor
        · intro h
          refine ⟨col a, fun v hvU => ?_⟩
          by_cases hva : v = a
          · subst hva; simp [Function.update]
          · simp only [Function.update, hva, ↓reduceDIte]
            exact h v ⟨hva, hvU⟩
        · rintro ⟨k, hk⟩ v ⟨hva, hvU⟩
          have h1 := hk v hvU
          simp only [Function.update, hva, ↓reduceDIte] at h1
          exact h1
      have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin c)) : Set (Fin c))
          (fun k => agreeOutside U (Function.update col₀ a k)) := by
        intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro col h1 h2
        have c1 := (Finset.mem_filter.mp h1).2 a ha
        have c2 := (Finset.mem_filter.mp h2).2 a ha
        simp only [Function.update, ↓reduceDIte] at c1 c2
        exact hne (c1.symm.trans c2)
      rw [hdecomp, Finset.card_biUnion hdisj, Finset.card_insert_of_notMem ha, Nat.pow_succ']
      calc
        ∑ k : Fin c, (agreeOutside U (Function.update col₀ a k)).card
            = ∑ _k : Fin c, c ^ U.card := by
              refine Finset.sum_congr rfl fun k _ => ih _
        _ = c * c ^ U.card := by simp

/-- Exact cardinality of `colorFiber D col₀`: equals `c ^ (n - D.card)`. -/
theorem card_colorFiber {n c : Nat} (D : Finset (Fin n)) (col₀ : Fin n → Fin c) :
    (colorFiber D col₀).card = c ^ (n - D.card) := by
  rw [colorFiber_eq_agreeOutside, card_agreeOutside,
    Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin]

/-- Strictly ordered pairs `(u, v)` with `u.val < v.val` from a vertex set `X`. -/
def orderedPairs {n : Nat} (X : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (X ×ˢ X).filter (fun p => p.1.val < p.2.val)

/-- The number of strictly ordered pairs in `X` equals `X.card.choose 2`. -/
theorem card_orderedPairs {n : Nat} (X : Finset (Fin n)) :
    (orderedPairs X).card = X.card.choose 2 := by
  induction X using Finset.induction with
  | empty =>
      simp [orderedPairs]
  | insert a X ha ih =>
      let A := X.filter (fun v => a.val < v.val)
      let B := X.filter (fun v => v.val < a.val)
      have hdecomp : orderedPairs (insert a X) =
          orderedPairs X ∪ (A.image (fun v => (a, v)) ∪ B.image (fun v => (v, a))) := by
        ext ⟨u, v⟩
        simp only [orderedPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
          Finset.mem_union, Finset.mem_image, A, B]
        constructor
        · rintro ⟨⟨hu, hv⟩, hlt⟩
          rcases hu with rfl | huX <;> rcases hv with rfl | hvX
          · exact False.elim (Nat.lt_irrefl _ hlt)
          · exact Or.inr (Or.inl ⟨v, ⟨hvX, hlt⟩, rfl⟩)
          · exact Or.inr (Or.inr ⟨u, ⟨huX, hlt⟩, rfl⟩)
          · exact Or.inl ⟨⟨huX, hvX⟩, hlt⟩
        · intro h
          rcases h with ⟨⟨huX, hvX⟩, hlt⟩ | (⟨w, ⟨hwX, hlt⟩, heq⟩ | ⟨w, ⟨hwX, hlt⟩, heq⟩)
          · exact ⟨⟨Or.inr huX, Or.inr hvX⟩, hlt⟩
          · cases heq; exact ⟨⟨Or.inl rfl, Or.inr hwX⟩, hlt⟩
          · cases heq; exact ⟨⟨Or.inr hwX, Or.inl rfl⟩, hlt⟩
      have hdisj1 : Disjoint (orderedPairs X)
          (A.image (fun v => (a, v)) ∪ B.image (fun v => (v, a))) := by
        rw [Finset.disjoint_left]
        rintro ⟨u, v⟩ h1 h2
        have ⟨hprod, _⟩ := Finset.mem_filter.mp h1
        have ⟨huX, hvX⟩ := Finset.mem_product.mp hprod
        rcases Finset.mem_union.mp h2 with hA | hB
        · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hA
          cases heq; exact ha huX
        · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hB
          cases heq; exact ha hvX
      have hdisj2 : Disjoint (A.image (fun v => (a, v))) (B.image (fun v => (v, a))) := by
        rw [Finset.disjoint_left]
        rintro ⟨u, v⟩ h1 h2
        obtain ⟨w₁, hw₁, heq1⟩ := Finset.mem_image.mp h1
        obtain ⟨w₂, hw₂, heq2⟩ := Finset.mem_image.mp h2
        cases heq1; cases heq2
        have hlt := (Finset.mem_filter.mp hw₁).2
        exact Nat.lt_irrefl _ hlt
      have hinjA : Set.InjOn (fun v : Fin n => (a, v)) (A : Set (Fin n)) := by
        intro _ _ _ _ h; cases h; rfl
      have hinjB : Set.InjOn (fun v : Fin n => (v, a)) (B : Set (Fin n)) := by
        intro _ _ _ _ h; cases h; rfl
      have hAB_part : A ∪ B = X := by
        ext v
        simp only [Finset.mem_union, Finset.mem_filter, A, B]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hvX
          have hne : v ≠ a := fun h => ha (h ▸ hvX)
          rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
          · exact Or.inr ⟨hvX, hlt⟩
          · exact Or.inl ⟨hvX, hgt⟩
      have hAB_disj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        have hlt1 := (Finset.mem_filter.mp h1).2
        have hlt2 := (Finset.mem_filter.mp h2).2
        omega
      rw [hdecomp, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
        Finset.card_image_of_injOn hinjA, Finset.card_image_of_injOn hinjB,
        ← Finset.card_union_of_disjoint hAB_disj, hAB_part, ih,
        Finset.card_insert_of_notMem ha, Nat.choose_succ_succ, Nat.choose_one_right]
      exact Nat.add_comm _ _

private theorem card_fiber_collision_le {n c : Nat}
    (D : Finset (Fin n)) (col₀ : Fin n → Fin c)
    {w other : Fin n} (hwD : w ∉ D) (hne : w ≠ other) :
    ((colorFiber D col₀).filter (fun col => col w = col other)).card * c ≤
      c ^ (n - D.card) := by
  let S := (colorFiber D col₀).filter (fun col => col w = col other)
  let f : (Fin n → Fin c) → (Fin n → Fin c) := fun col => Function.update col w (col₀ w)
  have hmaps : S.image f ⊆ colorFiber (insert w D) col₀ := by
    intro col' hcol'
    obtain ⟨col, hcolS, rfl⟩ := Finset.mem_image.mp hcol'
    have hcolF := (Finset.mem_filter.mp hcolS).1
    have hag := (Finset.mem_filter.mp hcolF).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hvD
    · simp [f, Function.update]
    · have hvw : v ≠ w := fun h => hwD (h ▸ hvD)
      simp only [f, Function.update, hvw, ↓reduceDIte]
      exact hag v hvD
  have hinj : Set.InjOn f (S : Set (Fin n → Fin c)) := by
    intro c₁ hc₁ c₂ hc₂ heq
    have h1 : c₁ w = c₁ other := (Finset.mem_filter.mp hc₁).2
    have h2 : c₂ w = c₂ other := (Finset.mem_filter.mp hc₂).2
    funext v
    by_cases hvw : v = w
    · have hon : other ≠ w := hne.symm
      have hoth := congrFun heq other
      simp only [f, Function.update, hon, ↓reduceDIte] at hoth
      rw [hvw, h1, h2, hoth]
    · have hv := congrFun heq v
      simp only [f, Function.update, hvw, ↓reduceDIte] at hv
      exact hv
  have hle : S.card ≤ c ^ (n - (insert w D).card) := by
    calc
      S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (colorFiber (insert w D) col₀).card := Finset.card_le_card hmaps
      _ = c ^ (n - (insert w D).card) := card_colorFiber (insert w D) col₀
  have hDlt : D.card < n := by
    have hlt : D.card < (Finset.univ : Finset (Fin n)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ D, fun h => hwD (h ▸ Finset.mem_univ w)⟩)
    simpa [Finset.card_univ, Fintype.card_fin] using hlt
  rw [Finset.card_insert_of_notMem hwD] at hle
  have hexp : n - (D.card + 1) + 1 = n - D.card := by omega
  calc
    S.card * c ≤ c ^ (n - (D.card + 1)) * c := Nat.mul_le_mul_right c hle
    _ = c ^ (n - (D.card + 1) + 1) := (Nat.pow_succ c _).symm
    _ = c ^ (n - D.card) := by rw [hexp]

/-- Single-petal non-rainbow bound inside a fiber `colorFiber D col₀`:
if `col₀` is rainbow on `core ⊆ D` and `X \ core` is disjoint from `D` with `X.card ≤ ℓ`,
then at most `(ℓ.choose 2) / c` of the fiber fails to make `X` rainbow. -/
theorem card_fiber_nonRainbow_single {n c ℓ : Nat}
    {D core X : Finset (Fin n)} {col₀ : Fin n → Fin c}
    (hcoreD : core ⊆ D) (hrain : isRainbow col₀ core)
    (hXsize : X.card ≤ ℓ) (hdisj : Disjoint (X \ core) D) :
    ((colorFiber D col₀).filter (fun col => ¬ isRainbow col X)).card * c ≤
      ℓ.choose 2 * c ^ (n - D.card) := by
  let P := (orderedPairs X).filter (fun p => ¬ (p.1 ∈ core ∧ p.2 ∈ core))
  have hcover : (colorFiber D col₀).filter (fun col => ¬ isRainbow col X) ⊆
      P.biUnion (fun p => (colorFiber D col₀).filter (fun col => col p.1 = col p.2)) := by
    intro col hcol
    have ⟨hfib, hnotr⟩ := Finset.mem_filter.mp hcol
    have hex : ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ col u = col v := by
      by_contra hno
      apply hnotr
      intro u hu v hv huv hcol_eq
      exact hno ⟨u, hu, v, hv, huv, hcol_eq⟩
    obtain ⟨u, huX, v, hvX, huv, hcol_eq⟩ := hex
    have hlt_or : u.val < v.val ∨ v.val < u.val :=
      Nat.lt_or_gt_of_ne (fun h => huv (Fin.ext h))
    have hnot_both : ∀ a b : Fin n, a ≠ b → col a = col b → ¬ (a ∈ core ∧ b ∈ core) := by
      intro a b hab hceq ⟨haC, hbC⟩
      have hag := (Finset.mem_filter.mp hfib).2
      have hca := hag a (hcoreD haC)
      have hcb := hag b (hcoreD hbC)
      exact hrain a haC b hbC hab (hca.symm.trans (hceq.trans hcb))
    rcases hlt_or with hlt | hgt
    · refine Finset.mem_biUnion.mpr ⟨(u, v), ?_, Finset.mem_filter.mpr ⟨hfib, hcol_eq⟩⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huX, hvX⟩, hlt⟩,
          hnot_both u v huv hcol_eq⟩
    · refine Finset.mem_biUnion.mpr ⟨(v, u), ?_, Finset.mem_filter.mpr ⟨hfib, hcol_eq.symm⟩⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvX, huX⟩, hgt⟩,
          hnot_both v u huv.symm hcol_eq.symm⟩
  have hpair_bound : ∀ p ∈ P,
      ((colorFiber D col₀).filter (fun col => col p.1 = col p.2)).card * c ≤
        c ^ (n - D.card) := by
    rintro ⟨u, v⟩ hp
    have ⟨hord, hnotC⟩ := Finset.mem_filter.mp hp
    have ⟨hprod, hlt⟩ := Finset.mem_filter.mp hord
    have ⟨huX, hvX⟩ := Finset.mem_product.mp hprod
    have huv : u ≠ v := fun h => Nat.lt_irrefl _ (h ▸ hlt)
    by_cases hvC : v ∈ core
    · have huC : u ∉ core := fun hu => hnotC ⟨hu, hvC⟩
      have huP : u ∈ X \ core := Finset.mem_sdiff.mpr ⟨huX, huC⟩
      have huD : u ∉ D := Finset.disjoint_left.mp hdisj huP
      exact card_fiber_collision_le D col₀ huD huv
    · have hvP : v ∈ X \ core := Finset.mem_sdiff.mpr ⟨hvX, hvC⟩
      have hvD : v ∉ D := Finset.disjoint_left.mp hdisj hvP
      have heq_f : (colorFiber D col₀).filter (fun col => col u = col v) =
          (colorFiber D col₀).filter (fun col => col v = col u) := by
        ext col; simp [eq_comm]
      rw [heq_f]
      exact card_fiber_collision_le D col₀ hvD huv.symm
  have hPcard : P.card ≤ ℓ.choose 2 := by
    calc
      P.card ≤ (orderedPairs X).card := Finset.card_filter_le _ _
      _ = X.card.choose 2 := card_orderedPairs X
      _ ≤ ℓ.choose 2 := Nat.choose_le_choose 2 hXsize
  calc
    ((colorFiber D col₀).filter (fun col => ¬ isRainbow col X)).card * c
        ≤ (P.biUnion (fun p => (colorFiber D col₀).filter (fun col => col p.1 = col p.2))).card * c :=
          Nat.mul_le_mul_right c (Finset.card_le_card hcover)
    _ ≤ (∑ p ∈ P, ((colorFiber D col₀).filter (fun col => col p.1 = col p.2)).card) * c :=
          Nat.mul_le_mul_right c Finset.card_biUnion_le
    _ = ∑ p ∈ P, ((colorFiber D col₀).filter (fun col => col p.1 = col p.2)).card * c :=
          Finset.sum_mul _ _ _
    _ ≤ ∑ _p ∈ P, c ^ (n - D.card) := Finset.sum_le_sum hpair_bound
    _ = P.card * c ^ (n - D.card) := by simp
    _ ≤ ℓ.choose 2 * c ^ (n - D.card) := Nat.mul_le_mul_right _ hPcard

/-- Multi-petal independence bound inside a fiber `colorFiber D col₀`:
if the petals `X \ core` (`X ∈ T`) are pairwise disjoint and disjoint from `D`,
and `col₀` is rainbow on `core ⊆ D`, then the fraction of the fiber failing to make
every `X ∈ T` rainbow is at most `((ℓ.choose 2) / c) ^ T.card`. -/
theorem card_fiber_all_nonRainbow {n c ℓ : Nat} (core : Finset (Fin n)) :
    ∀ (T : Finset (Finset (Fin n))) (D : Finset (Fin n)) (col₀ : Fin n → Fin c),
      core ⊆ D →
      isRainbow col₀ core →
      (∀ X ∈ T, X.card ≤ ℓ ∧ core ⊆ X ∧ Disjoint (X \ core) D) →
      (∀ X ∈ T, ∀ Y ∈ T, X ≠ Y → Disjoint (X \ core) (Y \ core)) →
      ((colorFiber D col₀).filter (fun col => ∀ X ∈ T, ¬ isRainbow col X)).card * c ^ T.card ≤
        (ℓ.choose 2) ^ T.card * c ^ (n - D.card) := by
  intro T
  induction T using Finset.induction with
  | empty =>
      intro D col₀ _ _ _ _
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.filter_true,
        Finset.card_empty, Nat.pow_zero, Nat.mul_one, Nat.one_mul, card_colorFiber, le_refl]
  | insert X T hXT ih =>
      intro D col₀ hcoreD hrain hTprop hTdisj
      have hXprop := hTprop X (Finset.mem_insert_self X T)
      let D' := D ∪ (X \ core)
      have hDD' : D ⊆ D' := Finset.subset_union_left
      have hXD' : X ⊆ D' := by
        intro v hvX
        by_cases hvC : v ∈ core
        · exact hDD' (hcoreD hvC)
        · exact Finset.mem_union_right D (Finset.mem_sdiff.mpr ⟨hvX, hvC⟩)
      let proj : (Fin n → Fin c) → (Fin n → Fin c) :=
        fun col v => if v ∈ D' then col v else col₀ v
      let Reps := (colorFiber D col₀).filter
        (fun r => ¬ isRainbow r X ∧ ∀ v, v ∉ D' → r v = col₀ v)
      have hB_sub : (colorFiber D col₀).filter (fun col => ∀ Y ∈ insert X T, ¬ isRainbow col Y) ⊆
          Reps.biUnion (fun r =>
            (colorFiber D' r).filter (fun col => ∀ Y ∈ T, ¬ isRainbow col Y)) := by
        intro col hcol
        have ⟨hfib, hall⟩ := Finset.mem_filter.mp hcol
        have hagD := (Finset.mem_filter.mp hfib).2
        have hproj_mem : proj col ∈ Reps := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_, ?_⟩
          · intro v hvD
            simp only [proj, hDD' hvD, ↓reduceIte]
            exact hagD v hvD
          · intro hr
            apply hall X (Finset.mem_insert_self X T)
            intro u hu v hv huv
            have h1 := hr u hu v hv huv
            simp only [proj, hXD' hu, hXD' hv, ↓reduceIte] at h1
            exact h1
          · intro v hvD'
            simp only [proj, hvD', ↓reduceIte]
        refine Finset.mem_biUnion.mpr ⟨proj col, hproj_mem, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hvD' => ?_⟩
          simp only [proj, hvD', ↓reduceIte]
        · exact fun Y hYT => hall Y (Finset.mem_insert_of_mem hYT)
      have hReps_fibers : Reps.biUnion (fun r => colorFiber D' r) ⊆
          (colorFiber D col₀).filter (fun col => ¬ isRainbow col X) := by
        intro col hcol
        obtain ⟨r, hrReps, hcolF⟩ := Finset.mem_biUnion.mp hcol
        have ⟨hrF, hrnotX, _⟩ := Finset.mem_filter.mp hrReps
        have hragD := (Finset.mem_filter.mp hrF).2
        have hagD' := (Finset.mem_filter.mp hcolF).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro v hvD
          rw [hagD' v (hDD' hvD), hragD v hvD]
        · intro hcr
          apply hrnotX
          intro u hu v hv huv
          rw [← hagD' u (hXD' hu), ← hagD' v (hXD' hv)]
          exact hcr u hu v hv huv
      have hReps_disj : Set.PairwiseDisjoint (Reps : Set (Fin n → Fin c))
          (fun r => colorFiber D' r) := by
        intro r₁ hr₁ r₂ hr₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro col h1 h2
        apply hne
        funext v
        by_cases hvD' : v ∈ D'
        · exact ((Finset.mem_filter.mp h1).2 v hvD').symm.trans
            ((Finset.mem_filter.mp h2).2 v hvD')
        · exact ((Finset.mem_filter.mp hr₁).2.2 v hvD').trans
            ((Finset.mem_filter.mp hr₂).2.2 v hvD').symm
      have hReps_card : Reps.card * c ^ (n - D'.card) * c ≤
          ℓ.choose 2 * c ^ (n - D.card) := by
        have hsum_eq : (Reps.biUnion (fun r => colorFiber D' r)).card =
            Reps.card * c ^ (n - D'.card) := by
          rw [Finset.card_biUnion hReps_disj]
          calc
            ∑ r ∈ Reps, (colorFiber D' r).card = ∑ _r ∈ Reps, c ^ (n - D'.card) :=
              Finset.sum_congr rfl fun r _ => card_colorFiber D' r
            _ = Reps.card * c ^ (n - D'.card) := by simp
        rw [← hsum_eq]
        exact Nat.le_trans
          (Nat.mul_le_mul_right c (Finset.card_le_card hReps_fibers))
          (card_fiber_nonRainbow_single hcoreD hrain hXprop.1 hXprop.2.2)
      have hih_each : ∀ r ∈ Reps,
          ((colorFiber D' r).filter (fun col => ∀ Y ∈ T, ¬ isRainbow col Y)).card * c ^ T.card ≤
            (ℓ.choose 2) ^ T.card * c ^ (n - D'.card) := by
        intro r hrReps
        have hrF := (Finset.mem_filter.mp hrReps).1
        have hragD := (Finset.mem_filter.mp hrF).2
        have hrrain : isRainbow r core := by
          intro u hu v hv huv
          rw [hragD u (hcoreD hu), hragD v (hcoreD hv)]
          exact hrain u hu v hv huv
        refine ih D' r (Finset.Subset.trans hcoreD hDD') hrrain ?_ ?_
        · intro Y hYT
          have hYp := hTprop Y (Finset.mem_insert_of_mem hYT)
          have hYX : Y ≠ X := fun h => hXT (h ▸ hYT)
          refine ⟨hYp.1, hYp.2.1, ?_⟩
          exact Finset.disjoint_union_right.mpr
            ⟨hYp.2.2, hTdisj Y (Finset.mem_insert_of_mem hYT) X (Finset.mem_insert_self X T) hYX⟩
        · intro Y hY Z hZ hYZ
          exact hTdisj Y (Finset.mem_insert_of_mem hY) Z (Finset.mem_insert_of_mem hZ) hYZ
      have hstep1 :
          ((colorFiber D col₀).filter (fun col => ∀ Y ∈ insert X T, ¬ isRainbow col Y)).card *
              c ^ T.card ≤
            Reps.card * ((ℓ.choose 2) ^ T.card * c ^ (n - D'.card)) := by
        calc
          ((colorFiber D col₀).filter (fun col => ∀ Y ∈ insert X T, ¬ isRainbow col Y)).card *
              c ^ T.card
              ≤ (Reps.biUnion (fun r =>
                  (colorFiber D' r).filter (fun col => ∀ Y ∈ T, ¬ isRainbow col Y))).card *
                  c ^ T.card :=
                Nat.mul_le_mul_right _ (Finset.card_le_card hB_sub)
          _ ≤ (∑ r ∈ Reps,
                ((colorFiber D' r).filter (fun col => ∀ Y ∈ T, ¬ isRainbow col Y)).card) *
                  c ^ T.card :=
                Nat.mul_le_mul_right _ Finset.card_biUnion_le
          _ = ∑ r ∈ Reps,
                ((colorFiber D' r).filter (fun col => ∀ Y ∈ T, ¬ isRainbow col Y)).card *
                  c ^ T.card := Finset.sum_mul _ _ _
          _ ≤ ∑ _r ∈ Reps, (ℓ.choose 2) ^ T.card * c ^ (n - D'.card) :=
                Finset.sum_le_sum hih_each
          _ = Reps.card * ((ℓ.choose 2) ^ T.card * c ^ (n - D'.card)) := by simp
      rw [Finset.card_insert_of_notMem hXT, Nat.pow_succ, Nat.pow_succ]
      calc
        ((colorFiber D col₀).filter (fun col => ∀ Y ∈ insert X T, ¬ isRainbow col Y)).card *
            (c ^ T.card * c)
            = (((colorFiber D col₀).filter (fun col => ∀ Y ∈ insert X T, ¬ isRainbow col Y)).card *
                c ^ T.card) * c := by rw [Nat.mul_assoc]
        _ ≤ (Reps.card * ((ℓ.choose 2) ^ T.card * c ^ (n - D'.card))) * c :=
              Nat.mul_le_mul_right c hstep1
        _ = (ℓ.choose 2) ^ T.card * (Reps.card * c ^ (n - D'.card) * c) := by ac_rfl
        _ ≤ (ℓ.choose 2) ^ T.card * (ℓ.choose 2 * c ^ (n - D.card)) :=
              Nat.mul_le_mul_left _ hReps_card
        _ = (ℓ.choose 2) ^ T.card * ℓ.choose 2 * c ^ (n - D.card) := by rw [Nat.mul_assoc]

/-- **Core Alon–Boppana Plucking Error Bound (Exact Finite Counting in `Nat`):**
For any `p`-sunflower `S` (`2 ≤ p`) with core `core` and sets of size `≤ ℓ`,
replacing `S` by `core` introduces false positives on at most a
`((ℓ.choose 2) / c) ^ p` fraction of all `c ^ n` colorings `Fin n → Fin c`. -/
theorem card_badColoringsForPluck_le {n c ℓ p : Nat} (hp : 2 ≤ p)
    {S : Finset (Finset (Fin n))} {core : Finset (Fin n)}
    (hScard : S.card = p) (hsun : IsSunflower S core)
    (hsize : ∀ X ∈ S, X.card ≤ ℓ) :
    (badColoringsForPluck (c := c) S core).card * c ^ p ≤ (ℓ.choose 2) ^ p * c ^ n := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have h0 : (0 : Nat) ^ p = 0 := Nat.zero_pow (by omega)
    rw [h0, Nat.mul_zero]
    exact Nat.zero_le _
  · let col0 : Fin n → Fin c := fun _ => ⟨0, hc⟩
    let CoreReps := (agreeOutside core col0).filter (fun r => isRainbow r core)
    let proj : (Fin n → Fin c) → (Fin n → Fin c) :=
      fun col v => if v ∈ core then col v else col0 v
    have hcover : badColoringsForPluck (c := c) S core ⊆
        CoreReps.biUnion (fun r =>
          (colorFiber core r).filter (fun col => ∀ X ∈ S, ¬ isRainbow col X)) := by
      intro col hcol
      have ⟨hrain, hall⟩ := (Finset.mem_filter.mp hcol).2
      have hproj_mem : proj col ∈ CoreReps := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · intro v hvC; simp only [proj, hvC, ↓reduceIte]
        · intro u hu v hv huv
          simp only [proj, hu, hv, ↓reduceIte]
          exact hrain u hu v hv huv
      refine Finset.mem_biUnion.mpr ⟨proj col, hproj_mem, Finset.mem_filter.mpr ⟨?_, hall⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hvC => ?_⟩
      simp only [proj, hvC, ↓reduceIte]
    have hSprop : ∀ X ∈ S, X.card ≤ ℓ ∧ core ⊆ X ∧ Disjoint (X \ core) core := by
      intro X hX
      exact ⟨hsize X hX, core_subset_of_isSunflower (by omega) hsun hX, Finset.sdiff_disjoint⟩
    have hSdisj : ∀ X ∈ S, ∀ Y ∈ S, X ≠ Y → Disjoint (X \ core) (Y \ core) := by
      intro X hX Y hY hXY
      rw [Finset.disjoint_left]
      intro v hvX hvY
      have hvX' := Finset.mem_sdiff.mp hvX
      have hvY' := Finset.mem_sdiff.mp hvY
      have hvInter : v ∈ X ∩ Y := Finset.mem_inter.mpr ⟨hvX'.1, hvY'.1⟩
      rw [hsun X hX Y hY hXY] at hvInter
      exact hvX'.2 hvInter
    have hCoreCard : CoreReps.card ≤ c ^ core.card := by
      calc
        CoreReps.card ≤ (agreeOutside core col0).card := Finset.card_filter_le _ _
        _ = c ^ core.card := card_agreeOutside core col0
    have hcore_le_n : core.card ≤ n := by
      have h := Finset.card_le_univ core
      simpa [Fintype.card_fin] using h
    calc
      (badColoringsForPluck (c := c) S core).card * c ^ p
          ≤ (CoreReps.biUnion (fun r =>
              (colorFiber core r).filter (fun col => ∀ X ∈ S, ¬ isRainbow col X))).card * c ^ p :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hcover)
      _ ≤ (∑ r ∈ CoreReps,
            ((colorFiber core r).filter (fun col => ∀ X ∈ S, ¬ isRainbow col X)).card) * c ^ p :=
            Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ r ∈ CoreReps,
            ((colorFiber core r).filter (fun col => ∀ X ∈ S, ¬ isRainbow col X)).card *
              c ^ S.card := by rw [Finset.sum_mul, hScard]
      _ ≤ ∑ _r ∈ CoreReps, (ℓ.choose 2) ^ S.card * c ^ (n - core.card) := by
            refine Finset.sum_le_sum fun r hr => ?_
            exact card_fiber_all_nonRainbow core S core r (Finset.Subset.refl _)
              (Finset.mem_filter.mp hr).2 hSprop hSdisj
      _ = CoreReps.card * ((ℓ.choose 2) ^ p * c ^ (n - core.card)) := by rw [hScard]; simp
      _ ≤ c ^ core.card * ((ℓ.choose 2) ^ p * c ^ (n - core.card)) :=
            Nat.mul_le_mul_right _ hCoreCard
      _ = (ℓ.choose 2) ^ p * (c ^ core.card * c ^ (n - core.card)) := by ac_rfl
      _ = (ℓ.choose 2) ^ p * c ^ n := by
            rw [← Nat.pow_add, Nat.add_sub_of_le hcore_le_n]

/-- Cumulative negative error of a `steps`-step plucking chain. -/
theorem PluckChain.bads_card_le {n c ℓ p : Nat} (hp : 2 ≤ p)
    {F F' : Finset (Finset (Fin n))} {steps : Nat} {bads : Finset (Fin n → Fin c)}
    (hch : PluckChain c ℓ p F F' steps bads) :
    (∀ X ∈ F, X.card ≤ ℓ) →
    bads.card * c ^ p ≤ steps * (ℓ.choose 2) ^ p * c ^ n := by
  induction hch with
  | refl _ =>
      intro _
      simp
  | @step F F' S core steps bads hSF hScard hsun hrest ih =>
      intro hFsize
      have hSsize : ∀ X ∈ S, X.card ≤ ℓ := fun X hX => hFsize X (hSF hX)
      have hF₁size : ∀ X ∈ insert core (F \ S), X.card ≤ ℓ := by
        intro X hX
        rcases Finset.mem_insert.mp hX with rfl | hXd
        · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨A, hAS⟩ := hSne
          exact Nat.le_trans
            (Finset.card_le_card (core_subset_of_isSunflower (by omega) hsun hAS))
            (hSsize A hAS)
        · exact hFsize X (Finset.mem_sdiff.mp hXd).1
      have h1 := card_badColoringsForPluck_le (c := c) hp hScard hsun hSsize
      have h2 := ih hF₁size
      calc
        (badColoringsForPluck S core ∪ bads).card * c ^ p
            ≤ ((badColoringsForPluck S core).card + bads.card) * c ^ p :=
              Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
        _ = (badColoringsForPluck S core).card * c ^ p + bads.card * c ^ p :=
              Nat.add_mul _ _ _
        _ ≤ (ℓ.choose 2) ^ p * c ^ n + steps * (ℓ.choose 2) ^ p * c ^ n :=
              Nat.add_le_add h1 h2
        _ = (steps + 1) * (ℓ.choose 2) ^ p * c ^ n := by
              rw [Nat.succ_mul, Nat.add_mul, Nat.add_comm]

/-- When `2 * ℓ.choose 2 ≤ c`, each plucking step errs on at most `1 / 2 ^ p` of all
`c ^ n` colorings (`bads.card * 2 ^ p ≤ steps * c ^ n`). -/
theorem PluckChain.bads_card_le_two_pow {n c ℓ p : Nat} (hp : 2 ≤ p)
    (h2l : 2 * ℓ.choose 2 ≤ c)
    {F F' : Finset (Finset (Fin n))} {steps : Nat} {bads : Finset (Fin n → Fin c)}
    (hch : PluckChain c ℓ p F F' steps bads)
    (hFsize : ∀ X ∈ F, X.card ≤ ℓ) :
    bads.card * 2 ^ p ≤ steps * c ^ n := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have hempty : ∀ {F F' : Finset (Finset (Fin n))} {steps : Nat}
        {bads : Finset (Fin n → Fin 0)},
        PluckChain 0 ℓ p F F' steps bads → bads = ∅ := by
      intro F₁ F₂ st bs h
      induction h with
      | refl _ => rfl
      | @step F₁ F₂ S core st bs _ hScard _ _ ih =>
          have hSbad : badColoringsForPluck (c := 0) S core = ∅ := by
            ext col
            simp only [badColoringsForPluck, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, not_and, not_forall, not_not]
            intro _
            have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨X, hXS⟩ := hSne
            exact ⟨X, hXS, fun u _ _ _ _ => False.elim (Fin.elim0 (col u))⟩
          rw [hSbad, Finset.empty_union, ih]
    rw [hempty hch, Finset.card_empty, Nat.zero_mul]
    exact Nat.zero_le _
  · have hpos : 0 < c ^ p := Nat.pow_pos hc
    have hb := hch.bads_card_le hp hFsize
    have hpow_le : (ℓ.choose 2) ^ p * 2 ^ p ≤ c ^ p := by
      rw [← Nat.mul_pow, Nat.mul_comm]
      exact Nat.pow_le_pow_left h2l p
    have hmul : (bads.card * 2 ^ p) * c ^ p ≤ (steps * c ^ n) * c ^ p := by
      calc
        (bads.card * 2 ^ p) * c ^ p = (bads.card * c ^ p) * 2 ^ p := by ac_rfl
        _ ≤ (steps * (ℓ.choose 2) ^ p * c ^ n) * 2 ^ p := Nat.mul_le_mul_right _ hb
        _ = (steps * c ^ n) * ((ℓ.choose 2) ^ p * 2 ^ p) := by ac_rfl
        _ ≤ (steps * c ^ n) * c ^ p := Nat.mul_le_mul_left _ hpow_le
    exact Nat.le_of_mul_le_mul_right hmul hpos

/-- All `k`-element subsets of `Fin n`. -/
def allKCliques (n k : Nat) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard k

/-- Exact cardinality of `allKCliques n k`: equals `n.choose k`. -/
theorem card_allKCliques (n k : Nat) : (allKCliques n k).card = n.choose k := by
  simp [allKCliques, Finset.card_powersetCard]

/-- Monotonicity of `(n - r).choose (k - r)` downward in `r`: if `a ≤ b ≤ k ≤ n`,
then `(n - b).choose (k - b) ≤ (n - a).choose (k - a)`. -/
theorem choose_sub_le_choose_sub {n k a b : Nat} (hab : a ≤ b) (hbk : b ≤ k) (hkn : k ≤ n) :
    (n - b).choose (k - b) ≤ (n - a).choose (k - a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
      have hstep : (n - (a + d + 1)).choose (k - (a + d + 1)) ≤
          (n - (a + d)).choose (k - (a + d)) := by
        have h1 : n - (a + d) = (n - (a + d + 1)) + 1 := by omega
        have h2 : k - (a + d) = (k - (a + d + 1)) + 1 := by omega
        rw [h1, h2, Nat.choose_succ_succ]
        exact Nat.le_add_right _ _
      exact Nat.le_trans hstep (ih (by omega) (by omega))

/-- Number of `k`-cliques containing a fixed subset `Z : Finset (Fin n)` of size `≥ r`
is at most `(n - r).choose (k - r)` (provided `k ≤ n`). -/
theorem card_kCliques_containing_le {n k r : Nat} (hkn : k ≤ n)
    (Z : Finset (Fin n)) (hZ : r ≤ Z.card) :
    ((allKCliques n k).filter (fun S => Z ⊆ S)).card ≤ (n - r).choose (k - r) := by
  by_cases hZk : Z.card ≤ k
  · let dom := ((Finset.univ : Finset (Fin n)) \ Z).powersetCard (k - Z.card)
    have hsub : (allKCliques n k).filter (fun S => Z ⊆ S) ⊆ dom.image (fun T => T ∪ Z) := by
      intro S hS
      have ⟨hSk, hZS⟩ := Finset.mem_filter.mp hS
      have hScard := (Finset.mem_powersetCard.mp hSk).2
      refine Finset.mem_image.mpr ⟨S \ Z, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · intro v hv
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, (Finset.mem_sdiff.mp hv).2⟩
      · rw [Finset.card_sdiff_of_subset hZS, hScard]
      · exact Finset.sdiff_union_of_subset hZS
    have hdom_card : dom.card = (n - Z.card).choose (k - Z.card) := by
      simp only [dom, Finset.card_powersetCard,
        Finset.card_sdiff_of_subset (Finset.subset_univ Z), Finset.card_univ, Fintype.card_fin]
    calc
      ((allKCliques n k).filter (fun S => Z ⊆ S)).card
          ≤ (dom.image (fun T => T ∪ Z)).card := Finset.card_le_card hsub
      _ ≤ dom.card := Finset.card_image_le
      _ = (n - Z.card).choose (k - Z.card) := hdom_card
      _ ≤ (n - r).choose (k - r) := choose_sub_le_choose_sub hZ hZk hkn
  · have hempty : (allKCliques n k).filter (fun S => Z ⊆ S) = ∅ := by
      ext S
      simp only [allKCliques, Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty,
        iff_false, not_and]
      intro hS hZS
      have hle := Finset.card_le_card hZS
      omega
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

/-- Exact `Nat` binomial ratio inequality: for `r ≤ k ≤ n`,
`n ^ r * (n - r).choose (k - r) ≤ k ^ r * n.choose k`. -/
theorem pow_mul_choose_sub_le {n k r : Nat} (hrk : r ≤ k) (hkn : k ≤ n) :
    n ^ r * (n - r).choose (k - r) ≤ k ^ r * n.choose k := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hstep : n * (n - (r + 1)).choose (k - (r + 1)) ≤ k * (n - r).choose (k - r) := by
        have hpos : 0 < n - r := by omega
        have h1 : n - r = (n - (r + 1)) + 1 := by omega
        have h2 : k - r = (k - (r + 1)) + 1 := by omega
        have hchoose : (n - r) * (n - (r + 1)).choose (k - (r + 1)) =
            (k - r) * (n - r).choose (k - r) := by
          have := Nat.add_one_mul_choose_eq (n - (r + 1)) (k - (r + 1))
          rw [← h1, ← h2] at this
          rw [Nat.mul_comm (k - r), ← this]
        have hmul_le : n * (k - r) ≤ k * (n - r) := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_comm k n]
          exact Nat.sub_le_sub_left (Nat.mul_le_mul_right r hkn) (n * k)
        have hboth : (n - r) * (n * (n - (r + 1)).choose (k - (r + 1))) ≤
            (n - r) * (k * (n - r).choose (k - r)) := by
          calc
            (n - r) * (n * (n - (r + 1)).choose (k - (r + 1)))
                = n * ((n - r) * (n - (r + 1)).choose (k - (r + 1))) := by ac_rfl
            _ = n * ((k - r) * (n - r).choose (k - r)) := by rw [hchoose]
            _ = (n * (k - r)) * (n - r).choose (k - r) := by rw [Nat.mul_assoc]
            _ ≤ (k * (n - r)) * (n - r).choose (k - r) := Nat.mul_le_mul_right _ hmul_le
            _ = (n - r) * (k * (n - r).choose (k - r)) := by ac_rfl
        exact Nat.le_of_mul_le_mul_left hboth hpos
      rw [Nat.pow_succ, Nat.pow_succ]
      calc
        n ^ r * n * (n - (r + 1)).choose (k - (r + 1))
            = n ^ r * (n * (n - (r + 1)).choose (k - (r + 1))) := by rw [Nat.mul_assoc]
        _ ≤ n ^ r * (k * (n - r).choose (k - r)) := Nat.mul_le_mul_left _ hstep
        _ = k * (n ^ r * (n - r).choose (k - r)) := by ac_rfl
        _ ≤ k * (k ^ r * n.choose k) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = k ^ r * k * n.choose k := by ac_rfl

/-- Approximator of a base wire `.const b` or `.var e` (or gate wire lookup from `approxes`). -/
def approxOfWire {n : Nat} (approxes : List (Finset (Finset (Fin n)))) :
    MonoWire (n * n) → Finset (Finset (Fin n))
  | .const false => ∅
  | .const true => {∅}
  | .var e =>
      if edgeSrc e = edgeDst e then ∅ else {{edgeSrc e, edgeDst e}}
  | .gate idx => approxes.getD idx ∅

/-- Base wire approximators are valid when `2 ≤ ℓ` and `2 ≤ p`. -/
theorem approxOfWire_valid {n ℓ p : Nat} (hℓ : 2 ≤ ℓ) (hp : 2 ≤ p)
    (approxes : List (Finset (Finset (Fin n))))
    (happrox : ∀ A ∈ approxes, ValidApprox ℓ p A)
    (w : MonoWire (n * n)) :
    ValidApprox ℓ p (approxOfWire approxes w) := by
  have hm1 : 1 ≤ sunflowerThreshold ℓ p :=
    Nat.mul_pos (Nat.factorial_pos ℓ) (Nat.pow_pos (by omega))
  cases w with
  | const b =>
      cases b with
      | false =>
          refine ⟨Nat.zero_le _, fun X hX => False.elim (Finset.notMem_empty X hX)⟩
      | true =>
          refine ⟨by dsimp only [approxOfWire]; simpa using hm1, fun X hX => ?_⟩
          rw [Finset.mem_singleton.mp hX, Finset.card_empty]
          exact Nat.zero_le ℓ
  | var e =>
      dsimp only [approxOfWire]
      split_ifs with heq
      · exact ⟨Nat.zero_le _, fun X hX => False.elim (Finset.notMem_empty X hX)⟩
      · refine ⟨by simpa using hm1, fun X hX => ?_⟩
        rw [Finset.mem_singleton.mp hX]
        exact Nat.le_trans (Finset.card_le_two) hℓ
  | gate idx =>
      dsimp only [approxOfWire]
      by_cases hlt : idx < approxes.length
      · have hget : approxes.getD idx ∅ = approxes[idx] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        rw [hget]
        exact happrox approxes[idx] (List.getElem_mem hlt)
      · have hnone : approxes[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
        simp only [List.getD_eq_getElem?_getD, hnone, Option.getD_none]
        exact ⟨Nat.zero_le _, fun X hX => False.elim (Finset.notMem_empty X hX)⟩

/-- Base `.const` and `.var` wire approximators agree exactly with circuit evaluation on all cliques. -/
theorem approxOfWire_clique_exact {n : Nat} (approxes : List (Finset (Finset (Fin n))))
    (vals : List Bool) (S : Finset (Fin n)) (_hlen : vals.length = approxes.length)
    (hgate : ∀ i < vals.length,
      vals.getD i false = true → approxClique (approxes.getD i ∅) S = true)
    (w : MonoWire (n * n)) :
    w.eval (cliqueAssign S) vals = true →
      approxClique (approxOfWire approxes w) S = true := by
  cases w with
  | const b =>
      cases b with
      | false => intro h; cases h
      | true => intro _; exact decide_eq_true ⟨∅, Finset.mem_singleton_self ∅, Finset.empty_subset S⟩
  | var e =>
      intro h
      dsimp only [MonoWire.eval, cliqueAssign] at h
      have ⟨huS, hvS, huv⟩ := of_decide_eq_true h
      dsimp only [approxOfWire]
      simp only [huv, ↓reduceIte]
      refine decide_eq_true ⟨{edgeSrc e, edgeDst e}, Finset.mem_singleton_self _, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact huS
      · rw [Finset.mem_singleton.mp hx']; exact hvS
  | gate idx =>
      intro h
      by_cases hlt : idx < vals.length
      · exact hgate idx hlt h
      · have hnone : vals[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
        simp only [MonoWire.eval, List.getD_eq_getElem?_getD, hnone, Option.getD_none] at h
        cases h

/-- Base `.const` and `.var` wire approximators agree exactly with circuit evaluation on colorings. -/
theorem approxOfWire_color_exact {n c : Nat} (approxes : List (Finset (Finset (Fin n))))
    (vals : List Bool) (col : Fin n → Fin c) (hlen : vals.length = approxes.length)
    (hgate : ∀ i < vals.length,
      approxColor (approxes.getD i ∅) col = true → vals.getD i false = true)
    (w : MonoWire (n * n)) :
    approxColor (approxOfWire approxes w) col = true →
      w.eval (coloringAssign col) vals = true := by
  cases w with
  | const b =>
      cases b with
      | false =>
          intro h
          obtain ⟨X, hX, _⟩ := of_decide_eq_true h
          exact False.elim (Finset.notMem_empty X hX)
      | true => intro _; rfl
  | var e =>
      intro h
      dsimp only [approxOfWire] at h
      split_ifs at h with heq
      · obtain ⟨X, hX, _⟩ := of_decide_eq_true h
        exact False.elim (Finset.notMem_empty X hX)
      · obtain ⟨X, hX, hrain⟩ := of_decide_eq_true h
        rw [Finset.mem_singleton.mp hX] at hrain
        have hne := hrain (edgeSrc e) (Finset.mem_insert_self _ _)
          (edgeDst e) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) heq
        exact decide_eq_true hne
  | gate idx =>
      intro h
      by_cases hlt : idx < vals.length
      · exact hgate idx hlt h
      · have hlt' : ¬ idx < approxes.length := by omega
        have hnone : approxes[idx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt')
        simp only [approxOfWire, List.getD_eq_getElem?_getD, hnone, Option.getD_none] at h
        obtain ⟨X, hX, _⟩ := of_decide_eq_true h
        exact False.elim (Finset.notMem_empty X hX)

/-- Single monotone gate approximation (`OR` or `AND`) with exact error bounds:
produces a valid approximator `A'` plus explicit error sets `posErr` (cliques) and
`negErr` (colorings) bounded by `m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1))` and
`m ^ 2 * c ^ n / 2 ^ p` respectively. -/
theorem approx_gate_exists {n k c ℓ p : Nat}
    (hp : 2 ≤ p) (_hℓk : ℓ + 1 ≤ k) (hkn : k ≤ n)
    (h2l : 2 * ℓ.choose 2 ≤ c)
    {A B : Finset (Finset (Fin n))} (hA : ValidApprox ℓ p A) (hB : ValidApprox ℓ p B)
    (isOr : Bool) :
    let m := sunflowerThreshold ℓ p
    ∃ (A' : Finset (Finset (Fin n))) (posErr : Finset (Finset (Fin n)))
      (negErr : Finset (Fin n → Fin c)),
      ValidApprox ℓ p A' ∧
      posErr.card ≤ m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) ∧
      negErr.card * 2 ^ p ≤ m ^ 2 * c ^ n ∧
      (∀ S ∈ allKCliques n k,
        (if isOr then (approxClique A S || approxClique B S)
         else (approxClique A S && approxClique B S)) = true →
        approxClique A' S = false → S ∈ posErr) ∧
      (∀ col : Fin n → Fin c,
        approxColor A' col = true →
        (if isOr then (approxColor A col || approxColor B col)
         else (approxColor A col && approxColor B col)) = false →
        col ∈ negErr) := by
  intro m
  have hm1 : 1 ≤ m := Nat.mul_pos (Nat.factorial_pos ℓ) (Nat.pow_pos (by omega))
  cases isOr with
  | true =>
      let U := A ∪ B
      have hUsize : ∀ X ∈ U, X.card ≤ ℓ := by
        intro X hX
        rcases Finset.mem_union.mp hX with h | h
        · exact hA.2 X h
        · exact hB.2 X h
      have hUcard : U.card ≤ 2 * m := by
        calc
          U.card ≤ A.card + B.card := Finset.card_union_le A B
          _ ≤ m + m := Nat.add_le_add hA.1 hB.1
          _ = 2 * m := by omega
      obtain ⟨A', steps, bads, hch, hval, hsteps⟩ :=
        exists_pluckChain c ℓ p hp U.card U (Nat.le_refl _) hUsize
      have hsteps_m2 : steps ≤ m ^ 2 := by
        have h1 : steps ≤ m := by omega
        have h2 : m ≤ m * m := Nat.le_mul_of_pos_right m hm1
        rw [Nat.pow_two]
        exact Nat.le_trans h1 h2
      refine ⟨A', ∅, bads, hval, Nat.zero_le _, ?_, ?_, ?_⟩
      · exact Nat.le_trans (hch.bads_card_le_two_pow hp h2l hUsize)
          (Nat.mul_le_mul_right _ hsteps_m2)
      · intro S _ hor hA'F
        exfalso
        have hUT : approxClique U S = true := by
          rcases Bool.or_eq_true_iff.mp hor with h1 | h2
          · obtain ⟨X, hXA, hXS⟩ := of_decide_eq_true h1
            exact decide_eq_true ⟨X, Finset.mem_union_left B hXA, hXS⟩
          · obtain ⟨X, hXB, hXS⟩ := of_decide_eq_true h2
            exact decide_eq_true ⟨X, Finset.mem_union_right A hXB, hXS⟩
        have hA'T := hch.pos_mono hp S hUT
        rw [hA'T] at hA'F
        cases hA'F
      · intro col hA'T horF
        have hUF : approxColor U col = false := by
          cases hU : approxColor U col with
          | false => rfl
          | true =>
              obtain ⟨X, hXU, hrain⟩ := of_decide_eq_true hU
              rcases Finset.mem_union.mp hXU with hXA | hXB
              · have h1 : approxColor A col = true := decide_eq_true ⟨X, hXA, hrain⟩
                simp [h1] at horF
              · have h2 : approxColor B col = true := decide_eq_true ⟨X, hXB, hrain⟩
                simp [h2] at horF
        exact hch.neg_err_mem col hA'T hUF
  | false =>
      let W := (A ×ˢ B).image (fun pq => pq.1 ∪ pq.2)
      have hWcard : W.card ≤ m ^ 2 := by
        calc
          W.card ≤ (A ×ˢ B).card := Finset.card_image_le
          _ = A.card * B.card := Finset.card_product A B
          _ ≤ m * m := Nat.mul_le_mul hA.1 hB.1
          _ = m ^ 2 := (Nat.pow_two m).symm
      let Wsmall := W.filter (fun Z => Z.card ≤ ℓ)
      let Wbig := W.filter (fun Z => ℓ < Z.card)
      have hWsmall_size : ∀ Z ∈ Wsmall, Z.card ≤ ℓ := fun Z hZ => (Finset.mem_filter.mp hZ).2
      have hWsmall_card : Wsmall.card ≤ m ^ 2 :=
        Nat.le_trans (Finset.card_filter_le _ _) hWcard
      have hWbig_card : Wbig.card ≤ m ^ 2 :=
        Nat.le_trans (Finset.card_filter_le _ _) hWcard
      obtain ⟨A', steps, bads, hch, hval, hsteps⟩ :=
        exists_pluckChain c ℓ p hp Wsmall.card Wsmall (Nat.le_refl _) hWsmall_size
      let posErr := Wbig.biUnion (fun Z => (allKCliques n k).filter (fun S => Z ⊆ S))
      have hpos_card : posErr.card ≤ m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) := by
        calc
          posErr.card ≤ Wbig.card * (n - (ℓ + 1)).choose (k - (ℓ + 1)) := by
            refine card_biUnion_le_mul Wbig _ _ fun Z hZ => ?_
            have hZgt : ℓ + 1 ≤ Z.card := (Finset.mem_filter.mp hZ).2
            exact card_kCliques_containing_le hkn Z hZgt
          _ ≤ m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) := Nat.mul_le_mul_right _ hWbig_card
      have hsteps_m2 : steps ≤ m ^ 2 := by omega
      refine ⟨A', posErr, bads, hval, hpos_card, ?_, ?_, ?_⟩
      · exact Nat.le_trans (hch.bads_card_le_two_pow hp h2l hWsmall_size)
          (Nat.mul_le_mul_right _ hsteps_m2)
      · intro S hSk hand hA'F
        have ⟨hAT, hBT⟩ := Bool.and_eq_true_iff.mp hand
        obtain ⟨X, hXA, hXS⟩ := of_decide_eq_true hAT
        obtain ⟨Y, hYB, hYS⟩ := of_decide_eq_true hBT
        let Z := X ∪ Y
        have hZW : Z ∈ W := Finset.mem_image.mpr ⟨(X, Y), Finset.mem_product.mpr ⟨hXA, hYB⟩, rfl⟩
        have hZS : Z ⊆ S := Finset.union_subset hXS hYS
        by_cases hZle : Z.card ≤ ℓ
        · exfalso
          have hWT : approxClique Wsmall S = true :=
            decide_eq_true ⟨Z, Finset.mem_filter.mpr ⟨hZW, hZle⟩, hZS⟩
          have hA'T := hch.pos_mono hp S hWT
          rw [hA'T] at hA'F
          cases hA'F
        · have hZbig : Z ∈ Wbig := Finset.mem_filter.mpr ⟨hZW, Nat.lt_of_not_ge hZle⟩
          exact Finset.mem_biUnion.mpr ⟨Z, hZbig, Finset.mem_filter.mpr ⟨hSk, hZS⟩⟩
      · intro col hA'T handF
        have hWF : approxColor Wsmall col = false := by
          cases hW : approxColor Wsmall col with
          | false => rfl
          | true =>
              obtain ⟨Z, hZsm, hZrain⟩ := of_decide_eq_true hW
              have hZW := (Finset.mem_filter.mp hZsm).1
              obtain ⟨⟨X, Y⟩, hXY, rfl⟩ := Finset.mem_image.mp hZW
              have ⟨hXA, hYB⟩ := Finset.mem_product.mp hXY
              have hXrain : isRainbow col X := fun u hu v hv huv =>
                hZrain u (Finset.mem_union_left Y hu) v (Finset.mem_union_left Y hv) huv
              have hYrain : isRainbow col Y := fun u hu v hv huv =>
                hZrain u (Finset.mem_union_right X hu) v (Finset.mem_union_right X hv) huv
              have hAT : approxColor A col = true := decide_eq_true ⟨X, hXA, hXrain⟩
              have hBT : approxColor B col = true := decide_eq_true ⟨Y, hYB, hYrain⟩
              simp [hAT, hBT] at handF
        exact hch.neg_err_mem col hA'T hWF

private theorem evalMonoGates_approx_inv {n k c ℓ p : Nat}
    (hp : 2 ≤ p) (hℓ : 2 ≤ ℓ) (hℓk : ℓ + 1 ≤ k) (hkn : k ≤ n)
    (h2l : 2 * ℓ.choose 2 ≤ c) :
    ∀ (gs : List (MonoGate (n * n))) (prev : List (Finset (Finset (Fin n))))
      (posAcc : Finset (Finset (Fin n))) (negAcc : Finset (Fin n → Fin c)),
      (∀ A ∈ prev, ValidApprox ℓ p A) →
      ∃ (res : List (Finset (Finset (Fin n))))
        (posErr : Finset (Finset (Fin n))) (negErr : Finset (Fin n → Fin c)),
        res.length = prev.length + gs.length ∧
        posAcc ⊆ posErr ∧
        negAcc ⊆ negErr ∧
        (∀ A ∈ res, ValidApprox ℓ p A) ∧
        posErr.card ≤ posAcc.card +
          gs.length * (sunflowerThreshold ℓ p) ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) ∧
        negErr.card * 2 ^ p ≤ negAcc.card * 2 ^ p +
          gs.length * (sunflowerThreshold ℓ p) ^ 2 * c ^ n ∧
        (∀ S ∈ allKCliques n k, S ∉ posErr →
          ∀ vals : List Bool, vals.length = prev.length →
            (∀ i < vals.length,
              vals.getD i false = true → approxClique (prev.getD i ∅) S = true) →
            ∀ i < (evalMonoGates (cliqueAssign S) gs vals).length,
              (evalMonoGates (cliqueAssign S) gs vals).getD i false = true →
              approxClique (res.getD i ∅) S = true) ∧
        (∀ col : Fin n → Fin c, col ∉ negErr →
          ∀ vals : List Bool, vals.length = prev.length →
            (∀ i < vals.length,
              approxColor (prev.getD i ∅) col = true → vals.getD i false = true) →
            ∀ i < (evalMonoGates (coloringAssign col) gs vals).length,
              approxColor (res.getD i ∅) col = true →
              (evalMonoGates (coloringAssign col) gs vals).getD i false = true) := by
  intro gs
  induction gs with
  | nil =>
      intro prev posAcc negAcc hprev
      refine ⟨prev, posAcc, negAcc, by simp, Finset.Subset.refl _, Finset.Subset.refl _,
        hprev, by simp, by simp, ?_, ?_⟩
      · intro S _ _ vals _ hinv i hi hval
        exact hinv i hi hval
      · intro col _ vals _ hinv i hi hcol
        exact hinv i hi hcol
  | cons g gs ih =>
      intro prev posAcc negAcc hprev
      let m := sunflowerThreshold ℓ p
      let wL : MonoWire (n * n) := match g with | .and l _ => l | .or l _ => l
      let wR : MonoWire (n * n) := match g with | .and _ r => r | .or _ r => r
      let isOr : Bool := match g with | .and _ _ => false | .or _ _ => true
      have hAL := approxOfWire_valid hℓ hp prev hprev wL
      have hAR := approxOfWire_valid hℓ hp prev hprev wR
      obtain ⟨A', pStep, nStep, hA'val, hpStep, hnStep, hposStep, hnegStep⟩ :=
        approx_gate_exists hp hℓk hkn h2l hAL hAR isOr
      let prev1 := prev ++ [A']
      have hprev1 : ∀ A ∈ prev1, ValidApprox ℓ p A := by
        intro A hA
        rcases List.mem_append.mp hA with h | h
        · exact hprev A h
        · rw [List.mem_singleton.mp h]; exact hA'val
      obtain ⟨res, posErr, negErr, hlen, hposSub, hnegSub, hresVal, hposCard, hnegCard,
          hposInv, hnegInv⟩ :=
        ih prev1 (posAcc ∪ pStep) (negAcc ∪ nStep) hprev1
      refine ⟨res, posErr, negErr, ?_,
        Finset.Subset.trans Finset.subset_union_left hposSub,
        Finset.Subset.trans Finset.subset_union_left hnegSub,
        hresVal, ?_, ?_, ?_, ?_⟩
      · simp only [prev1, List.length_append, List.length_cons, List.length_nil] at hlen ⊢
        omega
      · have hu : (posAcc ∪ pStep).card ≤ posAcc.card + pStep.card := Finset.card_union_le _ _
        simp only [List.length_cons]
        have hstep_eq : (gs.length + 1) * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) =
            m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) +
              gs.length * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) := by
          rw [Nat.succ_mul, Nat.add_mul, Nat.add_comm]
        change posErr.card ≤ posAcc.card +
          (gs.length + 1) * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1))
        rw [hstep_eq]
        change pStep.card ≤ m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) at hpStep
        change posErr.card ≤ (posAcc ∪ pStep).card +
          gs.length * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) at hposCard
        omega
      · have hu : (negAcc ∪ nStep).card * 2 ^ p ≤
            negAcc.card * 2 ^ p + nStep.card * 2 ^ p := by
          rw [← Nat.add_mul]
          exact Nat.mul_le_mul_right _ (Finset.card_union_le _ _)
        simp only [List.length_cons]
        have hstep_eq : (gs.length + 1) * m ^ 2 * c ^ n =
            m ^ 2 * c ^ n + gs.length * m ^ 2 * c ^ n := by
          rw [Nat.succ_mul, Nat.add_mul, Nat.add_comm]
        change negErr.card * 2 ^ p ≤ negAcc.card * 2 ^ p + (gs.length + 1) * m ^ 2 * c ^ n
        rw [hstep_eq]
        change nStep.card * 2 ^ p ≤ m ^ 2 * c ^ n at hnStep
        change negErr.card * 2 ^ p ≤
          (negAcc ∪ nStep).card * 2 ^ p + gs.length * m ^ 2 * c ^ n at hnegCard
        omega
      · intro S hSk hSnot vals hvalsLen hinv
        have hSnotStep : S ∉ pStep := fun h => hSnot (hposSub (Finset.mem_union_right posAcc h))
        have hstep_ok : ∀ i < (vals ++ [g.eval (cliqueAssign S) vals]).length,
            (vals ++ [g.eval (cliqueAssign S) vals]).getD i false = true →
            approxClique (prev1.getD i ∅) S = true := by
          intro i hi hval
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < vals.length
          · have hlt' : i < prev.length := hvalsLen ▸ hlt
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
              prev1, List.getElem?_append_left hlt'] at hval ⊢
            exact hinv i hlt hval
          · have heq : i = vals.length := by omega
            subst heq
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hval
            rw [List.getD_eq_getElem?_getD, hvalsLen]
            simp only [prev1, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]
            cases hA' : approxClique A' S with
            | true => rfl
            | false =>
                exfalso
                apply hSnotStep
                apply hposStep S hSk _ hA'
                cases g with
                | and l r =>
                    dsimp only [MonoGate.eval] at hval
                    have ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp hval
                    have hAL' := approxOfWire_clique_exact prev vals S hvalsLen hinv l hL
                    have hAR' := approxOfWire_clique_exact prev vals S hvalsLen hinv r hR
                    simp [wL, wR, isOr, hAL', hAR']
                | or l r =>
                    dsimp only [MonoGate.eval] at hval
                    rcases Bool.or_eq_true_iff.mp hval with hL | hR
                    · have hAL' := approxOfWire_clique_exact prev vals S hvalsLen hinv l hL
                      simp [wL, wR, isOr, hAL']
                    · have hAR' := approxOfWire_clique_exact prev vals S hvalsLen hinv r hR
                      simp [wL, wR, isOr, hAR']
        exact hposInv S hSk hSnot (vals ++ [g.eval (cliqueAssign S) vals])
          (by simp [prev1, hvalsLen]) hstep_ok
      · intro col hcolNot vals hvalsLen hinv
        have hcolNotStep : col ∉ nStep :=
          fun h => hcolNot (hnegSub (Finset.mem_union_right negAcc h))
        have hstep_ok : ∀ i < (vals ++ [g.eval (coloringAssign col) vals]).length,
            approxColor (prev1.getD i ∅) col = true →
            (vals ++ [g.eval (coloringAssign col) vals]).getD i false = true := by
          intro i hi hcol
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < vals.length
          · have hlt' : i < prev.length := hvalsLen ▸ hlt
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
              prev1, List.getElem?_append_left hlt'] at hcol ⊢
            exact hinv i hlt hcol
          · have heq : i = vals.length := by omega
            subst heq
            rw [List.getD_eq_getElem?_getD, hvalsLen] at hcol
            simp only [prev1, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some] at hcol
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            have hcomb : (if isOr then
                (approxColor (approxOfWire prev wL) col || approxColor (approxOfWire prev wR) col)
              else
                (approxColor (approxOfWire prev wL) col &&
                  approxColor (approxOfWire prev wR) col)) = true := by
              cases hres : (if isOr then
                  (approxColor (approxOfWire prev wL) col ||
                    approxColor (approxOfWire prev wR) col)
                else
                  (approxColor (approxOfWire prev wL) col &&
                    approxColor (approxOfWire prev wR) col)) with
              | true => rfl
              | false => exact False.elim (hcolNotStep (hnegStep col hcol hres))
            cases g with
            | and l r =>
                dsimp only [wL, wR, isOr] at hcomb
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcomb
                have hL := approxOfWire_color_exact prev vals col hvalsLen hinv l hcomb.1
                have hR := approxOfWire_color_exact prev vals col hvalsLen hinv r hcomb.2
                simp [MonoGate.eval, hL, hR]
            | or l r =>
                dsimp only [wL, wR, isOr] at hcomb
                simp only [↓reduceIte, Bool.or_eq_true] at hcomb
                rcases hcomb with hL' | hR'
                · have hL := approxOfWire_color_exact prev vals col hvalsLen hinv l hL'
                  simp [MonoGate.eval, hL]
                · have hR := approxOfWire_color_exact prev vals col hvalsLen hinv r hR'
                  simp [MonoGate.eval, hR]
        exact hnegInv col hcolNot (vals ++ [g.eval (coloringAssign col) vals])
          (by simp [prev1, hvalsLen]) hstep_ok

/-- Single-set rainbow density bound: for any `X : Finset (Fin n)` with `X.card ≤ ℓ`,
if `2 * ℓ.choose 2 ≤ c`, then at least half of all `c ^ n` colorings make `X` rainbow. -/
theorem card_rainbow_ge_half {n c ℓ : Nat} (h2l : 2 * ℓ.choose 2 ≤ c)
    (X : Finset (Fin n)) (hX : X.card ≤ ℓ) :
    c ^ n ≤ 2 * (Finset.univ.filter (fun col : Fin n → Fin c => isRainbow col X)).card := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · by_cases hn : n = 0
    · subst hn
      have huniv : (Finset.univ.filter (fun col : Fin 0 → Fin 0 => isRainbow col X)).card = 1 := by
        have htrue : Finset.univ.filter (fun col : Fin 0 → Fin 0 => isRainbow col X) =
            Finset.univ := by
          ext col
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          intro u _ _ _ _; exact Fin.elim0 u
        rw [htrue, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        rfl
      rw [huniv]
      simp
    · rw [Nat.zero_pow (Nat.pos_of_ne_zero hn)]
      exact Nat.zero_le _
  · let col0 : Fin n → Fin c := fun _ => ⟨0, hc⟩
    have hfib_eq : colorFiber (∅ : Finset (Fin n)) col0 = Finset.univ := by
      ext col; simp [colorFiber]
    have hnot : ((Finset.univ : Finset (Fin n → Fin c)).filter
        (fun col => ¬ isRainbow col X)).card * c ≤ ℓ.choose 2 * c ^ n := by
      have h := card_fiber_nonRainbow_single (D := ∅) (core := ∅) (X := X) (col₀ := col0)
        (Finset.Subset.refl _) (fun _ hu => False.elim (Finset.notMem_empty _ hu))
        hX (Finset.disjoint_empty_right _)
      simpa [hfib_eq] using h
    have hnot2 : 2 * ((Finset.univ : Finset (Fin n → Fin c)).filter
        (fun col => ¬ isRainbow col X)).card ≤ c ^ n := by
      have hmul : (2 * ((Finset.univ : Finset (Fin n → Fin c)).filter
          (fun col => ¬ isRainbow col X)).card) * c ≤ c ^ n * c := by
        calc
          (2 * ((Finset.univ : Finset (Fin n → Fin c)).filter
              (fun col => ¬ isRainbow col X)).card) * c
              = 2 * (((Finset.univ : Finset (Fin n → Fin c)).filter
                  (fun col => ¬ isRainbow col X)).card * c) := by rw [Nat.mul_assoc]
          _ ≤ 2 * (ℓ.choose 2 * c ^ n) := Nat.mul_le_mul_left 2 hnot
          _ = (2 * ℓ.choose 2) * c ^ n := by rw [Nat.mul_assoc]
          _ ≤ c * c ^ n := Nat.mul_le_mul_right _ h2l
          _ = c ^ n * c := Nat.mul_comm _ _
      exact Nat.le_of_mul_le_mul_right hmul hc
    have hpart : (Finset.univ.filter (fun col : Fin n → Fin c => isRainbow col X)).card +
        (Finset.univ.filter (fun col : Fin n → Fin c => ¬ isRainbow col X)).card = c ^ n := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    omega

/-- **Razborov (1985) / Alon–Boppana (1987) Master Lower Bound (Exact `Nat` Dichotomy):**
For any `n, k, ℓ, p` with `2 ≤ p`, `2 ≤ ℓ`, `ℓ + 1 ≤ k ≤ n`, and `2 * ℓ.choose 2 ≤ k - 1`,
let `m = ℓ! * (p - 1) ^ ℓ`. Any `MonotoneCircuit (n * n)` separating `k`-cliques from
`(k - 1)`-colorings satisfies either
`n ^ (ℓ + 1) ≤ C.size * m ^ 2 * k ^ (ℓ + 1)` (empty final approximator) or
`2 ^ (p - 1) ≤ C.size * m ^ 2` (nonempty final approximator). -/
theorem razborov_alon_boppana_master_bound {n k ℓ p : Nat}
    (hp : 2 ≤ p) (hℓ : 2 ≤ ℓ) (hℓk : ℓ + 1 ≤ k) (hkn : k ≤ n)
    (h2l : 2 * ℓ.choose 2 ≤ k - 1)
    {C : MonotoneCircuit (n * n)} (hsep : SeparatesCliqueColoring n k C) :
    let m := sunflowerThreshold ℓ p
    n ^ (ℓ + 1) ≤ C.size * m ^ 2 * k ^ (ℓ + 1) ∨
    2 ^ (p - 1) ≤ C.size * m ^ 2 := by
  intro m
  obtain ⟨res, posErr, negErr, hresLen, _, _, hresVal, hposCard, hnegCard, hposInv, hnegInv⟩ :=
    evalMonoGates_approx_inv (c := k - 1) hp hℓ hℓk hkn h2l C.gates [] ∅ ∅
      (fun _ h => by cases h)
  simp only [List.length_nil, Nat.zero_add, Finset.card_empty, Nat.zero_mul] at hresLen hposCard
  simp only [List.length_nil, Nat.zero_add, Finset.card_empty, Nat.zero_mul] at hnegCard
  let Aout := approxOfWire res C.output
  have hAout_val : ValidApprox ℓ p Aout := approxOfWire_valid hℓ hp res hresVal C.output
  by_cases hAempty : Aout = ∅
  · left
    have hall_err : allKCliques n k ⊆ posErr := by
      intro S hSk
      by_contra hnot
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hSk).2
      have hCT : C.eval (cliqueAssign S) = true := hsep.1 S hScard
      have hvals_len : (evalMonoGates (cliqueAssign S) C.gates []).length = res.length := by
        rw [evalMonoGates_length, List.length_nil, Nat.zero_add, hresLen]
      have hgate_ok := hposInv S hSk hnot [] rfl (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
      have hAoutT : approxClique Aout S = true :=
        approxOfWire_clique_exact res (evalMonoGates (cliqueAssign S) C.gates []) S
          hvals_len hgate_ok C.output hCT
      rw [hAempty] at hAoutT
      obtain ⟨X, hX, _⟩ := of_decide_eq_true hAoutT
      exact Finset.notMem_empty X hX
    have hchoose_le : n.choose k ≤ C.size * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) := by
      calc
        n.choose k = (allKCliques n k).card := (card_allKCliques n k).symm
        _ ≤ posErr.card := Finset.card_le_card hall_err
        _ ≤ C.size * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) := hposCard
    have hchoose_pos : 0 < n.choose k := Nat.choose_pos hkn
    have hmul : n ^ (ℓ + 1) * n.choose k ≤ (C.size * m ^ 2 * k ^ (ℓ + 1)) * n.choose k := by
      calc
        n ^ (ℓ + 1) * n.choose k
            ≤ n ^ (ℓ + 1) * (C.size * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1))) :=
              Nat.mul_le_mul_left _ hchoose_le
        _ = (C.size * m ^ 2) * (n ^ (ℓ + 1) * (n - (ℓ + 1)).choose (k - (ℓ + 1))) := by ac_rfl
        _ ≤ (C.size * m ^ 2) * (k ^ (ℓ + 1) * n.choose k) :=
              Nat.mul_le_mul_left _ (pow_mul_choose_sub_le hℓk hkn)
        _ = (C.size * m ^ 2 * k ^ (ℓ + 1)) * n.choose k := by ac_rfl
    exact Nat.le_of_mul_le_mul_right hmul hchoose_pos
  · right
    have hAne : Aout.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAempty
    obtain ⟨X, hXA⟩ := hAne
    have hXsize : X.card ≤ ℓ := hAout_val.2 X hXA
    have hrain_sub : Finset.univ.filter (fun col : Fin n → Fin (k - 1) => isRainbow col X) ⊆
        negErr := by
      intro col hcol
      have hrain : isRainbow col X := (Finset.mem_filter.mp hcol).2
      by_contra hnot
      have hvals_len : (evalMonoGates (coloringAssign col) C.gates []).length = res.length := by
        rw [evalMonoGates_length, List.length_nil, Nat.zero_add, hresLen]
      have hgate_ok := hnegInv col hnot [] rfl (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
      have hAoutT : approxColor Aout col = true := decide_eq_true ⟨X, hXA, hrain⟩
      have hCT : C.eval (coloringAssign col) = true :=
        approxOfWire_color_exact res (evalMonoGates (coloringAssign col) C.gates []) col
          hvals_len hgate_ok C.output hAoutT
      rw [hsep.2 col] at hCT
      cases hCT
    have hhalf : (k - 1) ^ n ≤ 2 * negErr.card := by
      calc
        (k - 1) ^ n ≤ 2 * (Finset.univ.filter
            (fun col : Fin n → Fin (k - 1) => isRainbow col X)).card :=
          card_rainbow_ge_half h2l X hXsize
        _ ≤ 2 * negErr.card := Nat.mul_le_mul_left 2 (Finset.card_le_card hrain_sub)
    have hpow_split : 2 ^ p = 2 ^ (p - 1) * 2 := by
      have hp1 : p = (p - 1) + 1 := by omega
      conv_lhs => rw [hp1, Nat.pow_succ]
    have hc_pos : 0 < (k - 1) ^ n := Nat.pow_pos (by omega)
    have hmul : 2 ^ (p - 1) * (k - 1) ^ n ≤ (C.size * m ^ 2) * (k - 1) ^ n := by
      calc
        2 ^ (p - 1) * (k - 1) ^ n ≤ 2 ^ (p - 1) * (2 * negErr.card) :=
          Nat.mul_le_mul_left _ hhalf
        _ = negErr.card * (2 ^ (p - 1) * 2) := by ac_rfl
        _ = negErr.card * 2 ^ p := by rw [← hpow_split]
        _ ≤ (C.size * m ^ 2) * (k - 1) ^ n := hnegCard
    exact Nat.le_of_mul_le_mul_right hmul hc_pos

private theorem factorial_le_pow (t : Nat) : t.factorial ≤ t ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Nat.factorial_succ, Nat.pow_succ']
      have h1 : t ^ t ≤ (t + 1) ^ t := Nat.pow_le_pow_left (Nat.le_succ t) t
      exact Nat.mul_le_mul_left (t + 1) (Nat.le_trans ih h1)

private theorem le_two_pow_pred {t : Nat} (ht : 1 ≤ t) : t ≤ 2 ^ (t - 1) := by
  induction t with
  | zero => omega
  | succ t ih =>
      cases t with
      | zero => simp
      | succ t =>
          have h := ih (by omega)
          simp only [Nat.add_sub_cancel] at h ⊢
          rw [Nat.pow_succ']
          omega

/-- **Explicit Exponential Monotone Circuit Lower Bound (`2 ^ Ω(n ^ (1/8))` / `2 ^ Ω(√k)`):**
For every `t ≥ 2` and `n ≥ 256 * t ^ 8`, with `k = t ^ 2 + 1`, every `MonotoneCircuit (n * n)`
separating `k`-cliques from `(k - 1)`-colorings (and in particular every monotone circuit
computing `hasClique n k`) has size at least `2 ^ t`. -/
theorem razborov_alon_boppana_exp_bound {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    {C : MonotoneCircuit (n * n)} (hsep : SeparatesCliqueColoring n (t ^ 2 + 1) C) :
    2 ^ t ≤ C.size := by
  let k := t ^ 2 + 1
  let ℓ := t
  let p := 8 * t ^ 2
  have hp : 2 ≤ p := by
    have : 4 ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul ht ht
    omega
  have hℓk : ℓ + 1 ≤ k := by
    have : t ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right t (by omega)
    omega
  have hkt2 : k ≤ 2 * t ^ 2 := by
    have : 1 ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_pos (by omega) (by omega)
    omega
  have ht2_le_t8 : 2 * t ^ 2 ≤ 256 * t ^ 8 := by
    have hpow : t ^ 2 ≤ t ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hkn : k ≤ n := Nat.le_trans hkt2 (Nat.le_trans ht2_le_t8 hn)
  have h2l : 2 * ℓ.choose 2 ≤ k - 1 := by
    rw [Nat.choose_two_right]
    have hdiv : 2 * (t * (t - 1) / 2) ≤ t * (t - 1) := Nat.mul_div_le (t * (t - 1)) 2
    have hmul : t * (t - 1) ≤ t * t := Nat.mul_le_mul_left t (Nat.sub_le t 1)
    rw [← Nat.pow_two] at hmul
    exact Nat.le_trans hdiv (by omega)
  let m := sunflowerThreshold ℓ p
  have hm_pos : 0 < m := Nat.mul_pos (Nat.factorial_pos ℓ) (Nat.pow_pos (by omega))
  have hm_le : m ≤ (8 * t ^ 3) ^ t := by
    calc
      m = t.factorial * (p - 1) ^ t := rfl
      _ ≤ t ^ t * p ^ t :=
        Nat.mul_le_mul (factorial_le_pow t) (Nat.pow_le_pow_left (Nat.sub_le p 1) t)
      _ = (t * p) ^ t := (Nat.mul_pow t p t).symm
      _ = (8 * t ^ 3) ^ t := by
        have htp : t * (8 * t ^ 2) = 8 * t ^ 3 := by
          rw [show t ^ 3 = t * t ^ 2 by rw [Nat.pow_succ']]; ac_rfl
        rw [htp]
  have hm2_le : m ^ 2 ≤ (64 * t ^ 6) ^ t := by
    calc
      m ^ 2 ≤ ((8 * t ^ 3) ^ t) ^ 2 := Nat.pow_le_pow_left hm_le 2
      _ = ((8 * t ^ 3) ^ 2) ^ t := by rw [← Nat.pow_mul, Nat.mul_comm t 2, Nat.pow_mul]
      _ = (64 * t ^ 6) ^ t := by
        have hsq : (8 * t ^ 3) ^ 2 = 64 * t ^ 6 := by
          rw [Nat.mul_pow, ← Nat.pow_mul]
        rw [hsq]
  rcases razborov_alon_boppana_master_bound hp ht hℓk hkn h2l hsep with hA | hB
  · have hstep : 2 ^ t * (m ^ 2 * k ^ (t + 1)) ≤ n ^ (t + 1) := by
      have hmul_base : 2 * (64 * t ^ 6) * (2 * t ^ 2) = 256 * t ^ 8 := by
        have hpow8 : t ^ 6 * t ^ 2 = t ^ 8 := (Nat.pow_add t 6 2).symm
        calc
          2 * (64 * t ^ 6) * (2 * t ^ 2) = (2 * 64 * 2) * (t ^ 6 * t ^ 2) := by ac_rfl
          _ = 256 * t ^ 8 := by rw [hpow8]
      calc
        2 ^ t * (m ^ 2 * k ^ (t + 1))
            ≤ 2 ^ t * ((64 * t ^ 6) ^ t * (2 * t ^ 2) ^ (t + 1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hm2_le (Nat.pow_le_pow_left hkt2 _))
        _ = (2 * t ^ 2) * (2 ^ t * (64 * t ^ 6) ^ t * (2 * t ^ 2) ^ t) := by
              rw [show (2 * t ^ 2) ^ (t + 1) = (2 * t ^ 2) * (2 * t ^ 2) ^ t from Nat.pow_succ']
              ac_rfl
        _ = (2 * t ^ 2) * (2 * (64 * t ^ 6) * (2 * t ^ 2)) ^ t := by
              rw [← Nat.mul_pow, ← Nat.mul_pow]
        _ = (2 * t ^ 2) * (256 * t ^ 8) ^ t := by rw [hmul_base]
        _ ≤ (256 * t ^ 8) * (256 * t ^ 8) ^ t := Nat.mul_le_mul_right _ ht2_le_t8
        _ = (256 * t ^ 8) ^ (t + 1) := Nat.pow_succ'.symm
        _ ≤ n ^ (t + 1) := Nat.pow_le_pow_left hn (t + 1)
    have hpos_rhs : 0 < m ^ 2 * k ^ (t + 1) :=
      Nat.mul_pos (Nat.pow_pos hm_pos) (Nat.pow_pos (by omega))
    have hA' : n ^ (t + 1) ≤ C.size * (m ^ 2 * k ^ (t + 1)) := by
      simpa only [Nat.mul_assoc] using hA
    have hfin : 2 ^ t * (m ^ 2 * k ^ (t + 1)) ≤ C.size * (m ^ 2 * k ^ (t + 1)) :=
      Nat.le_trans hstep hA'
    exact Nat.le_of_mul_le_mul_right hfin hpos_rhs
  · have h8t3 : 8 * t ^ 3 ≤ 2 ^ (3 * t) := by
      have ht1 : t ≤ 2 ^ (t - 1) := le_two_pow_pred (by omega)
      have hpow3 : t ^ 3 ≤ 2 ^ (3 * (t - 1)) := by
        calc
          t ^ 3 ≤ (2 ^ (t - 1)) ^ 3 := Nat.pow_le_pow_left ht1 3
          _ = 2 ^ ((t - 1) * 3) := (Nat.pow_mul 2 (t - 1) 3).symm
          _ = 2 ^ (3 * (t - 1)) := by rw [Nat.mul_comm]
      have hexp : 3 + 3 * (t - 1) = 3 * t := by omega
      calc
        8 * t ^ 3 = 2 ^ 3 * t ^ 3 := rfl
        _ ≤ 2 ^ 3 * 2 ^ (3 * (t - 1)) := Nat.mul_le_mul_left _ hpow3
        _ = 2 ^ (3 + 3 * (t - 1)) := (Nat.pow_add 2 3 _).symm
        _ = 2 ^ (3 * t) := by rw [hexp]
    have hm_pow2 : m ≤ 2 ^ (3 * t ^ 2) := by
      calc
        m ≤ (8 * t ^ 3) ^ t := hm_le
        _ ≤ (2 ^ (3 * t)) ^ t := Nat.pow_le_pow_left h8t3 t
        _ = 2 ^ (3 * t * t) := (Nat.pow_mul 2 (3 * t) t).symm
        _ = 2 ^ (3 * t ^ 2) := by rw [Nat.mul_assoc, ← Nat.pow_two]
    have hm2_pow2 : m ^ 2 ≤ 2 ^ (6 * t ^ 2) := by
      calc
        m ^ 2 ≤ (2 ^ (3 * t ^ 2)) ^ 2 := Nat.pow_le_pow_left hm_pow2 2
        _ = 2 ^ (3 * t ^ 2 * 2) := (Nat.pow_mul 2 (3 * t ^ 2) 2).symm
        _ = 2 ^ (6 * t ^ 2) := by
          have : 3 * t ^ 2 * 2 = 6 * t ^ 2 := by omega
          rw [this]
    have hexp_le : t + 6 * t ^ 2 ≤ p - 1 := by
      have ht2 : 2 * t ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right t ht
      have ht2_ge : 4 ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul ht ht
      omega
    have hmul : 2 ^ t * m ^ 2 ≤ C.size * m ^ 2 := by
      calc
        2 ^ t * m ^ 2 ≤ 2 ^ t * 2 ^ (6 * t ^ 2) := Nat.mul_le_mul_left _ hm2_pow2
        _ = 2 ^ (t + 6 * t ^ 2) := (Nat.pow_add 2 t (6 * t ^ 2)).symm
        _ ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by omega) hexp_le
        _ ≤ C.size * m ^ 2 := hB
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos hm_pos)

/-- Monotone `CLIQUE_{n, k}` corollary of `razborov_alon_boppana_exp_bound`. -/
theorem razborov_alon_boppana_clique_lower_bound {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    {C : MonotoneCircuit (n * n)} (hC : ComputesClique n (t ^ 2 + 1) C) :
    2 ^ t ≤ C.size :=
  razborov_alon_boppana_exp_bound ht hn
    (separatesCliqueColoring_of_computesClique (by omega) hC)

private theorem mul_pow_lt_two_pow :
    ∀ (k c : Nat), ∃ T : Nat, ∀ t : Nat, T ≤ t → c * t ^ k < 2 ^ t := by
  intro k
  induction k with
  | zero =>
      intro c
      refine ⟨c + 1, fun t ht => ?_⟩
      simp only [Nat.pow_zero, Nat.mul_one]
      exact Nat.lt_trans (by omega) Nat.lt_two_pow_self
  | succ k ih =>
      intro c
      obtain ⟨T₁, hT₁⟩ := ih (c * 3 ^ (k + 1))
      refine ⟨2 * max T₁ 1, fun t ht => ?_⟩
      let s := t / 2
      have hs1 : 1 ≤ s := by omega
      have hsT : T₁ ≤ s := by omega
      have ht_le : t ≤ 3 * s := by omega
      have h2s_le : 2 * s ≤ t := by omega
      have h1 : c * 3 ^ (k + 1) * s ^ k < 2 ^ s := hT₁ s hsT
      have h2 : s < 2 ^ s := Nat.lt_two_pow_self
      calc
        c * t ^ (k + 1) ≤ c * (3 * s) ^ (k + 1) :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left ht_le _)
        _ = (c * 3 ^ (k + 1) * s ^ k) * s := by
          rw [Nat.mul_pow, Nat.pow_succ s k]; ac_rfl
        _ < 2 ^ s * 2 ^ s := Nat.mul_lt_mul'' h1 h2
        _ = 2 ^ (2 * s) := by rw [← Nat.pow_add, Nat.two_mul]
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) h2s_le

private theorem le_sqrt_of_sq_le {a b : Nat} (h : a ^ 2 ≤ b) : a ≤ Nat.sqrt b :=
  Nat.le_sqrt.mpr (by simpa [Nat.pow_two] using h)

private theorem sqrt_sq_le (b : Nat) : (Nat.sqrt b) ^ 2 ≤ b := by
  simpa [Nat.pow_two] using Nat.sqrt_le b

private theorem lt_succ_sqrt_sq (b : Nat) : b < (Nat.sqrt b + 1) ^ 2 := by
  simpa [Nat.pow_two] using Nat.lt_succ_sqrt b

/-- **Superpolynomial Monotone Circuit Lower Bound for `CLIQUE`:**
For every polynomial degree `d` and constant `A`, there exists `N` such that for every
`n ≥ N`, there is a clique size `k ≤ n` for which every `MonotoneCircuit (n * n)`
separating `k`-cliques from `(k - 1)`-colorings (and hence every monotone circuit
computing `hasClique n k`) has size strictly exceeding `A * n ^ d`. -/
theorem razborov_alon_boppana_superpoly (A d : Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∃ k : Nat, k ≤ n ∧
        ∀ C : MonotoneCircuit (n * n), SeparatesCliqueColoring n k C →
          A * n ^ d < C.size := by
  obtain ⟨T₀, hT₀⟩ := mul_pow_lt_two_pow (8 * d) (A * 65536 ^ d)
  let T := max T₀ 2
  refine ⟨256 * T ^ 8, fun n hn => ?_⟩
  let a := n / 256
  let b := Nat.sqrt a
  let c := Nat.sqrt b
  let t := Nat.sqrt c
  have hT8 : T ^ 8 ≤ a := by omega
  have hT4 : T ^ 4 ≤ b := le_sqrt_of_sq_le (by rw [← Nat.pow_mul]; exact hT8)
  have hT2 : T ^ 2 ≤ c := le_sqrt_of_sq_le (by rw [← Nat.pow_mul]; exact hT4)
  have hTt : T ≤ t := le_sqrt_of_sq_le hT2
  have ht2 : 2 ≤ t := Nat.le_trans (Nat.le_max_right _ _) hTt
  have htT0 : T₀ ≤ t := Nat.le_trans (Nat.le_max_left _ _) hTt
  have ht8_le : t ^ 8 ≤ a := by
    have h1 : t ^ 2 ≤ c := sqrt_sq_le c
    have h2 : t ^ 4 ≤ b := Nat.le_trans
      (by rw [show t ^ 4 = (t ^ 2) ^ 2 by rw [← Nat.pow_mul]]; exact Nat.pow_le_pow_left h1 2)
      (sqrt_sq_le b)
    exact Nat.le_trans
      (by rw [show t ^ 8 = (t ^ 4) ^ 2 by rw [← Nat.pow_mul]]; exact Nat.pow_le_pow_left h2 2)
      (sqrt_sq_le a)
  have h256t8 : 256 * t ^ 8 ≤ n := by omega
  have ha_lt : a < (t + 1) ^ 8 := by
    have h1 : c + 1 ≤ (t + 1) ^ 2 := lt_succ_sqrt_sq c
    have h2 : b + 1 ≤ (t + 1) ^ 4 :=
      Nat.lt_of_lt_of_le (lt_succ_sqrt_sq b)
        (by rw [show (t + 1) ^ 4 = ((t + 1) ^ 2) ^ 2 by rw [← Nat.pow_mul]]
            exact Nat.pow_le_pow_left h1 2)
    exact Nat.lt_of_lt_of_le (lt_succ_sqrt_sq a)
      (by rw [show (t + 1) ^ 8 = ((t + 1) ^ 4) ^ 2 by rw [← Nat.pow_mul]]
          exact Nat.pow_le_pow_left h2 2)
  have hn_le : n ≤ 65536 * t ^ 8 := by
    calc
      n ≤ 256 * (a + 1) := by omega
      _ ≤ 256 * (t + 1) ^ 8 := Nat.mul_le_mul_left 256 ha_lt
      _ ≤ 256 * (2 * t) ^ 8 := Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left (by omega) 8)
      _ = 65536 * t ^ 8 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  have hk_le_n : t ^ 2 + 1 ≤ n := by
    have h1 : t ^ 2 ≤ t ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 1 ≤ t ^ 8 := Nat.pow_pos (by omega)
    omega
  refine ⟨t ^ 2 + 1, hk_le_n, fun C hsep => ?_⟩
  have hexp := razborov_alon_boppana_exp_bound ht2 h256t8 hsep
  have hpoly : A * n ^ d < 2 ^ t := by
    calc
      A * n ^ d ≤ A * (65536 * t ^ 8) ^ d := Nat.mul_le_mul_left A (Nat.pow_le_pow_left hn_le d)
      _ = (A * 65536 ^ d) * t ^ (8 * d) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
      _ < 2 ^ t := hT₀ t htT0
  exact Nat.lt_of_lt_of_le hpoly hexp

/-! ## Section 4: Karchmer–Wigderson (`KW`) Communication Game ↔ Monotone Formula Depth -/

/-- Fan-in-2 monotone Boolean formula over `n` input variables (`const`, `var`, `and`, `or`). -/
inductive MonoFormula (n : Nat) where
  | const (b : Bool)
  | var (v : Fin n)
  | and (l r : MonoFormula n)
  | or (l r : MonoFormula n)
  deriving DecidableEq, Repr

/-- Evaluate a `MonoFormula n` on Boolean assignment `x`. -/
def MonoFormula.eval {n : Nat} : MonoFormula n → Assignment n → Bool
  | .const b, _ => b
  | .var v, x => x v
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x

/-- Tree depth of a `MonoFormula n` (leaves have depth `0`). -/
def MonoFormula.depth {n : Nat} : MonoFormula n → Nat
  | .const _ => 0
  | .var _ => 0
  | .and l r => max l.depth r.depth + 1
  | .or l r => max l.depth r.depth + 1

/-- Every `MonoFormula n` evaluates to a monotone Boolean function. -/
theorem MonoFormula.eval_monotone {n : Nat} (φ : MonoFormula n)
    {x y : Assignment n} (hxy : ∀ v : Fin n, x v = true → y v = true) :
    φ.eval x = true → φ.eval y = true := by
  induction φ with
  | const _ => exact id
  | var v => exact hxy v
  | and l r ihl ihr =>
      intro h
      have ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨ihl hl, ihr hr⟩
  | or l r ihl ihr =>
      intro h
      rcases Bool.or_eq_true_iff.mp h with hl | hr
      · exact Bool.or_eq_true_iff.mpr (Or.inl (ihl hl))
      · exact Bool.or_eq_true_iff.mpr (Or.inr (ihr hr))

/-- Compile a `MonoFormula n` into an existing `MonoGate n` list, returning the extended
gate list and output `MonoWire n`. -/
def compileMonoFormula {n : Nat} :
    MonoFormula n → List (MonoGate n) → List (MonoGate n) × MonoWire n
  | .const b, acc => (acc, .const b)
  | .var v, acc => (acc, .var v)
  | .and l r, acc =>
      let (g1, wL) := compileMonoFormula l acc
      let (g2, wR) := compileMonoFormula r g1
      (g2 ++ [.and wL wR], .gate g2.length)
  | .or l r, acc =>
      let (g1, wL) := compileMonoFormula l acc
      let (g2, wR) := compileMonoFormula r g1
      (g2 ++ [.or wL wR], .gate g2.length)

/-- Compile a `MonoFormula n` into an equivalent `MonotoneCircuit n`. -/
def MonoFormula.toMonotoneCircuit {n : Nat} (φ : MonoFormula n) : MonotoneCircuit n :=
  let (gs, out) := compileMonoFormula φ []
  { gates := gs, output := out }

private theorem compileMonoFormula_bin_size {d1 d2 a b c : Nat}
    (h1 : b + 1 ≤ a + 2 ^ d1) (h2 : c + 1 ≤ b + 2 ^ d2) :
    (c + 1) + 1 ≤ a + 2 ^ (max d1 d2 + 1) := by
  have hm1 : 2 ^ d1 ≤ 2 ^ max d1 d2 := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  have hm2 : 2 ^ d2 ≤ 2 ^ max d1 d2 := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
  have hpow : 2 ^ (max d1 d2 + 1) = 2 ^ max d1 d2 + 2 ^ max d1 d2 := by
    rw [Nat.pow_succ, Nat.mul_two]
  omega

private theorem compileMonoFormula_bin_step {n : Nat} {acc g1 g2 e1 e2 : List (MonoGate n)}
    {g : MonoGate n} {d1 d2 : Nat}
    (he1 : g1 = acc ++ e1) (he2 : g2 = g1 ++ e2)
    (hsz1 : g1.length + 1 ≤ acc.length + 2 ^ d1)
    (hsz2 : g2.length + 1 ≤ g1.length + 2 ^ d2) :
    (∃ extra, g2 ++ [g] = acc ++ extra) ∧
    (g2 ++ [g]).length + 1 ≤ acc.length + 2 ^ (max d1 d2 + 1) ∧
    (@MonoWire.gate n g2.length).valid (g2 ++ [g]).length = true := by
  refine ⟨⟨e1 ++ (e2 ++ [g]), by rw [he2, he1, List.append_assoc, List.append_assoc]⟩, ?_, ?_⟩
  · rw [List.length_append, List.length_singleton]
    exact compileMonoFormula_bin_size hsz1 hsz2
  · simp only [MonoWire.valid, List.length_append, List.length_singleton]
    exact decide_eq_true (Nat.lt_succ_self _)

private theorem compileMonoFormula_spec {n : Nat} (φ : MonoFormula n) :
    ∀ acc : List (MonoGate n),
      let res := compileMonoFormula φ acc
      (∃ extra, res.1 = acc ++ extra) ∧
      res.1.length + 1 ≤ acc.length + 2 ^ φ.depth ∧
      res.2.valid res.1.length = true ∧
      (∀ z : Assignment n, res.2.eval z (evalMonoGates z res.1 []) = φ.eval z) := by
  induction φ with
  | const b =>
      intro acc
      exact ⟨⟨[], (List.append_nil acc).symm⟩, Nat.le_refl _, rfl, fun _ => rfl⟩
  | var v =>
      intro acc
      exact ⟨⟨[], (List.append_nil acc).symm⟩, Nat.le_refl _, rfl, fun _ => rfl⟩
  | and l r ihl ihr =>
      intro acc
      dsimp only [compileMonoFormula]
      obtain ⟨⟨e1, he1⟩, hsz1, hval1, hev1⟩ := ihl acc
      obtain ⟨⟨e2, he2⟩, hsz2, _, hev2⟩ := ihr (compileMonoFormula l acc).1
      set g1 := (compileMonoFormula l acc).1
      set wL := (compileMonoFormula l acc).2
      set g2 := (compileMonoFormula r g1).1
      set wR := (compileMonoFormula r g1).2
      obtain ⟨hpref, hsz, hval⟩ :=
        compileMonoFormula_bin_step (g := MonoGate.and wL wR) he1 he2 hsz1 hsz2
      refine ⟨hpref, hsz, hval, fun z => ?_⟩
      dsimp only [MonoWire.eval]
      rw [evalMonoGates_snoc_getD]
      dsimp only [MonoGate.eval, MonoFormula.eval]
      rw [he2, MonoWire.eval_append z g1 e2 hval1, ← he2, hev1 z, hev2 z]
  | or l r ihl ihr =>
      intro acc
      dsimp only [compileMonoFormula]
      obtain ⟨⟨e1, he1⟩, hsz1, hval1, hev1⟩ := ihl acc
      obtain ⟨⟨e2, he2⟩, hsz2, _, hev2⟩ := ihr (compileMonoFormula l acc).1
      set g1 := (compileMonoFormula l acc).1
      set wL := (compileMonoFormula l acc).2
      set g2 := (compileMonoFormula r g1).1
      set wR := (compileMonoFormula r g1).2
      obtain ⟨hpref, hsz, hval⟩ :=
        compileMonoFormula_bin_step (g := MonoGate.or wL wR) he1 he2 hsz1 hsz2
      refine ⟨hpref, hsz, hval, fun z => ?_⟩
      dsimp only [MonoWire.eval]
      rw [evalMonoGates_snoc_getD]
      dsimp only [MonoGate.eval, MonoFormula.eval]
      rw [he2, MonoWire.eval_append z g1 e2 hval1, ← he2, hev1 z, hev2 z]

/-- Compiling `φ : MonoFormula n` to `MonotoneCircuit n` preserves semantics exactly. -/
theorem MonoFormula.toMonotoneCircuit_eval {n : Nat} (φ : MonoFormula n) (z : Assignment n) :
    φ.toMonotoneCircuit.eval z = φ.eval z :=
  (compileMonoFormula_spec φ []).2.2.2 z

/-- A depth-`d` `MonoFormula n` compiles to a `MonotoneCircuit n` of size `< 2 ^ d`
(`size + 1 ≤ 2 ^ depth`). -/
theorem MonoFormula.toMonotoneCircuit_size_le {n : Nat} (φ : MonoFormula n) :
    φ.toMonotoneCircuit.size + 1 ≤ 2 ^ φ.depth := by
  have h := (compileMonoFormula_spec φ []).2.1
  simpa only [MonoFormula.toMonotoneCircuit, MonotoneCircuit.size, List.length_nil,
    Nat.zero_add] using h

/-- Deterministic binary communication protocol for the monotone Karchmer–Wigderson game
on `n`-bit assignments. -/
inductive KWProtocol (n : Nat) where
  | leaf (i : Fin n)
  | alice (bit : Assignment n → Bool) (onFalse onTrue : KWProtocol n)
  | bob (bit : Assignment n → Bool) (onFalse onTrue : KWProtocol n)

/-- Execute a `KWProtocol n` on Alice's input `x` and Bob's input `y`. -/
def KWProtocol.run {n : Nat} : KWProtocol n → Assignment n → Assignment n → Fin n
  | .leaf i, _, _ => i
  | .alice bit onF onT, x, y => if bit x then onT.run x y else onF.run x y
  | .bob bit onF onT, x, y => if bit y then onT.run x y else onF.run x y

/-- Worst-case communication depth (number of bits exchanged) of a `KWProtocol n`. -/
def KWProtocol.depth {n : Nat} : KWProtocol n → Nat
  | .leaf _ => 0
  | .alice _ onF onT => max onF.depth onT.depth + 1
  | .bob _ onF onT => max onF.depth onT.depth + 1

/-- Correctness of `π : KWProtocol n` on the combinatorial rectangle `X × Y`:
for all `x` with `X x = true` and `y` with `Y y = true`, `π.run x y` outputs a coordinate
`i` satisfying `x i = true ∧ y i = false`. -/
def KWProtocol.SolvesRect {n : Nat} (π : KWProtocol n)
    (X Y : Assignment n → Bool) : Prop :=
  ∀ x y : Assignment n, X x = true → Y y = true →
    x (π.run x y) = true ∧ y (π.run x y) = false

/-- Correctness of `π : KWProtocol n` for the monotone Karchmer–Wigderson relation `KW_m(f)`. -/
def KWProtocol.SolvesMonoKW {n : Nat} (π : KWProtocol n) (f : Assignment n → Bool) : Prop :=
  π.SolvesRect f (fun y => !f y)

/-- Compile a `MonoFormula n` into a `KWProtocol n` of the same depth (given `0 < n`). -/
def monoFormulaToKW {n : Nat} (hn : 0 < n) : MonoFormula n → KWProtocol n
  | .const _ => .leaf ⟨0, hn⟩
  | .var v => .leaf v
  | .or l r => .alice (fun x => l.eval x) (monoFormulaToKW hn r) (monoFormulaToKW hn l)
  | .and l r => .bob (fun y => l.eval y) (monoFormulaToKW hn l) (monoFormulaToKW hn r)

/-- Depth preservation for `monoFormulaToKW`: `(monoFormulaToKW hn φ).depth = φ.depth`. -/
theorem monoFormulaToKW_depth {n : Nat} (hn : 0 < n) (φ : MonoFormula n) :
    (monoFormulaToKW hn φ).depth = φ.depth := by
  induction φ with
  | const _ => rfl
  | var _ => rfl
  | and l r ihl ihr =>
      simp only [monoFormulaToKW, KWProtocol.depth, MonoFormula.depth, ihl, ihr]
  | or l r ihl ihr =>
      simp only [monoFormulaToKW, KWProtocol.depth, MonoFormula.depth, ihl, ihr, Nat.max_comm]

/-- Correctness of `monoFormulaToKW`: the compiled protocol solves `KW_m(φ.eval)`. -/
theorem monoFormulaToKW_solves {n : Nat} (hn : 0 < n) (φ : MonoFormula n) :
    (monoFormulaToKW hn φ).SolvesMonoKW φ.eval := by
  induction φ with
  | const b =>
      intro x y hx hy
      dsimp only [MonoFormula.eval] at hx hy
      rw [hx] at hy; cases hy
  | var v =>
      intro x y hx hy
      dsimp only [MonoFormula.eval, monoFormulaToKW, KWProtocol.run] at hx hy ⊢
      refine ⟨hx, ?_⟩
      cases hyv : y v with | false => rfl | true => rw [hyv] at hy; cases hy
  | or l r ihl ihr =>
      intro x y hx hy
      have hy' : (l.eval y || r.eval y) = false := by
        dsimp only [MonoFormula.eval] at hy
        cases h : (l.eval y || r.eval y) with | false => rfl | true => rw [h] at hy; cases hy
      have ⟨hly, hry⟩ := Bool.or_eq_false_iff.mp hy'
      dsimp only [monoFormulaToKW, KWProtocol.run]
      rcases Bool.eq_false_or_eq_true (l.eval x) with hlx | hlx
      · simp only [hlx, ↓reduceIte]
        exact ihl x y hlx (by dsimp only; rw [hly]; rfl)
      · simp only [hlx, Bool.false_eq_true, ↓reduceIte]
        dsimp only [MonoFormula.eval] at hx
        rw [hlx, Bool.false_or] at hx
        exact ihr x y hx (by dsimp only; rw [hry]; rfl)
  | and l r ihl ihr =>
      intro x y hx hy
      have ⟨hlx, hrx⟩ := Bool.and_eq_true_iff.mp hx
      have hy' : (l.eval y && r.eval y) = false := by
        dsimp only [MonoFormula.eval] at hy
        cases h : (l.eval y && r.eval y) with | false => rfl | true => rw [h] at hy; cases hy
      dsimp only [monoFormulaToKW, KWProtocol.run]
      rcases Bool.eq_false_or_eq_true (l.eval y) with hly | hly
      · simp only [hly, ↓reduceIte]
        rw [hly, Bool.true_and] at hy'
        exact ihr x y hrx (by dsimp only; rw [hy']; rfl)
      · simp only [hly, Bool.false_eq_true, ↓reduceIte]
        exact ihl x y hlx (by dsimp only; rw [hly]; rfl)

/-- Enumerate all `2 ^ n` Boolean assignments `Assignment n` as a `List` without `Classical.choice`. -/
def allAssignments : (n : Nat) → List (Assignment n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
      let prev := allAssignments n
      prev.map (fun f i => Fin.cases false f i) ++ prev.map (fun f i => Fin.cases true f i)

private theorem mem_allAssignments : ∀ {n : Nat} (x : Assignment n), x ∈ allAssignments n
  | 0, x => by
      have hx : x = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
      rw [hx]; exact List.mem_cons_self
  | n + 1, x => by
      dsimp only [allAssignments]
      let f : Assignment n := fun j => x j.succ
      have hf : f ∈ allAssignments n := mem_allAssignments f
      have hre : x = fun i => Fin.cases (x 0) f i := by
        funext i; refine Fin.cases rfl (fun _ => rfl) i
      cases hx0 : x 0 with
      | false =>
          apply List.mem_append_left
          exact List.mem_map.mpr ⟨f, hf, by rw [← hx0]; exact hre.symm⟩
      | true =>
          apply List.mem_append_right
          exact List.mem_map.mpr ⟨f, hf, by rw [← hx0]; exact hre.symm⟩

/-- Compile a `KWProtocol n` solving rectangle `X × Y` into a separating `MonoFormula n`
strictly within `[propext, Quot.sound]` (deciding empty sub-rectangles over `allAssignments n`). -/
def kwToMonoFormula {n : Nat} :
    (Assignment n → Bool) → (Assignment n → Bool) → KWProtocol n → MonoFormula n
  | X, Y, .leaf i =>
      if (allAssignments n).all (fun x => !X x) then .const false
      else if (allAssignments n).all (fun y => !Y y) then .const true
      else .var i
  | X, Y, .alice bit onF onT =>
      .or (kwToMonoFormula (fun x => X x && !bit x) Y onF)
          (kwToMonoFormula (fun x => X x && bit x) Y onT)
  | X, Y, .bob bit onF onT =>
      .and (kwToMonoFormula X (fun y => Y y && !bit y) onF)
           (kwToMonoFormula X (fun y => Y y && bit y) onT)

/-- Depth preservation for `kwToMonoFormula`: `(kwToMonoFormula X Y π).depth ≤ π.depth`. -/
theorem kwToMonoFormula_depth {n : Nat} (π : KWProtocol n) :
    ∀ X Y : Assignment n → Bool, (kwToMonoFormula X Y π).depth ≤ π.depth := by
  induction π with
  | leaf i =>
      intro X Y
      dsimp only [kwToMonoFormula, KWProtocol.depth]
      cases hX : (allAssignments n).all (fun x => !X x) with
      | true => exact Nat.le_refl 0
      | false =>
          cases hY : (allAssignments n).all (fun y => !Y y) <;> exact Nat.le_refl 0
  | alice bit onF onT ihF ihT =>
      intro X Y
      dsimp only [kwToMonoFormula, MonoFormula.depth, KWProtocol.depth]
      have h1 := ihF (fun x => X x && !bit x) Y
      have h2 := ihT (fun x => X x && bit x) Y
      exact Nat.succ_le_succ (Nat.max_le.mpr
        ⟨Nat.le_trans h1 (Nat.le_max_left _ _), Nat.le_trans h2 (Nat.le_max_right _ _)⟩)
  | bob bit onF onT ihF ihT =>
      intro X Y
      dsimp only [kwToMonoFormula, MonoFormula.depth, KWProtocol.depth]
      have h1 := ihF X (fun y => Y y && !bit y)
      have h2 := ihT X (fun y => Y y && bit y)
      exact Nat.succ_le_succ (Nat.max_le.mpr
        ⟨Nat.le_trans h1 (Nat.le_max_left _ _), Nat.le_trans h2 (Nat.le_max_right _ _)⟩)

private theorem exists_true_of_all_not_false {n : Nat} {P : Assignment n → Bool}
    (h : (allAssignments n).all (fun x => !P x) = false) :
    ∃ x₀ : Assignment n, P x₀ = true := by
  suffices hs : ∀ xs : List (Assignment n), xs.all (fun x => !P x) = false →
      ∃ x₀ ∈ xs, P x₀ = true by
    obtain ⟨x₀, _, hx₀⟩ := hs (allAssignments n) h
    exact ⟨x₀, hx₀⟩
  intro xs
  induction xs with
  | nil => intro hf; cases hf
  | cons a xs ih =>
      intro hf
      simp only [List.all_cons] at hf
      cases ha : P a with
      | true => exact ⟨a, List.mem_cons_self, ha⟩
      | false =>
          rw [ha] at hf
          obtain ⟨x₀, hx₀, hP⟩ := ih hf
          exact ⟨x₀, List.mem_cons_of_mem a hx₀, hP⟩

/-- Soundness of `kwToMonoFormula`: if `π.SolvesRect X Y`, then `kwToMonoFormula X Y π`
accepts every `x ∈ X` and rejects every `y ∈ Y`. -/
theorem kwToMonoFormula_separates {n : Nat} (π : KWProtocol n) :
    ∀ (X Y : Assignment n → Bool), π.SolvesRect X Y →
      (∀ x : Assignment n, X x = true → (kwToMonoFormula X Y π).eval x = true) ∧
      (∀ y : Assignment n, Y y = true → (kwToMonoFormula X Y π).eval y = false) := by
  induction π with
  | leaf i =>
      intro X Y hsol
      dsimp only [kwToMonoFormula]
      cases hX : (allAssignments n).all (fun x => !X x) with
      | true =>
          refine ⟨fun x hx => ?_, fun _ _ => rfl⟩
          have hfx := List.all_eq_true.mp hX x (mem_allAssignments x)
          rw [hx] at hfx; cases hfx
      | false =>
          cases hY : (allAssignments n).all (fun y => !Y y) with
          | true =>
              refine ⟨fun _ _ => rfl, fun y hy => ?_⟩
              have hfy := List.all_eq_true.mp hY y (mem_allAssignments y)
              rw [hy] at hfy; cases hfy
          | false =>
              obtain ⟨x₀, hx₀⟩ := exists_true_of_all_not_false hX
              obtain ⟨y₀, hy₀⟩ := exists_true_of_all_not_false hY
              exact ⟨fun x hx => (hsol x y₀ hx hy₀).1, fun y hy => (hsol x₀ y hx₀ hy).2⟩
  | alice bit onF onT ihF ihT =>
      intro X Y hsol
      have hsolF : onF.SolvesRect (fun x => X x && !bit x) Y := by
        intro x y hx hy
        have ⟨hXx, hbx⟩ := Bool.and_eq_true_iff.mp hx
        have hbf : bit x = false := by
          cases h : bit x with | false => rfl | true => rw [h] at hbx; cases hbx
        have h := hsol x y hXx hy
        simpa only [KWProtocol.run, hbf, Bool.false_eq_true, ↓reduceIte] using h
      have hsolT : onT.SolvesRect (fun x => X x && bit x) Y := by
        intro x y hx hy
        have ⟨hXx, hbx⟩ := Bool.and_eq_true_iff.mp hx
        have h := hsol x y hXx hy
        simpa only [KWProtocol.run, hbx, ↓reduceIte] using h
      obtain ⟨hFx, hFy⟩ := ihF _ Y hsolF
      obtain ⟨hTx, hTy⟩ := ihT _ Y hsolT
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · dsimp only [kwToMonoFormula, MonoFormula.eval]
        cases hbx : bit x with
        | false =>
            have h1 := hFx x (by rw [hx, hbx]; rfl)
            rw [h1]; rfl
        | true =>
            have h2 := hTx x (by rw [hx, hbx]; rfl)
            rw [h2]; exact Bool.or_true _
      · dsimp only [kwToMonoFormula, MonoFormula.eval]
        rw [hFy y hy, hTy y hy]; rfl
  | bob bit onF onT ihF ihT =>
      intro X Y hsol
      have hsolF : onF.SolvesRect X (fun y => Y y && !bit y) := by
        intro x y hx hy
        have ⟨hYy, hby⟩ := Bool.and_eq_true_iff.mp hy
        have hbf : bit y = false := by
          cases h : bit y with | false => rfl | true => rw [h] at hby; cases hby
        have h := hsol x y hx hYy
        simpa only [KWProtocol.run, hbf, Bool.false_eq_true, ↓reduceIte] using h
      have hsolT : onT.SolvesRect X (fun y => Y y && bit y) := by
        intro x y hx hy
        have ⟨hYy, hby⟩ := Bool.and_eq_true_iff.mp hy
        have h := hsol x y hx hYy
        simpa only [KWProtocol.run, hby, ↓reduceIte] using h
      obtain ⟨hFx, hFy⟩ := ihF X _ hsolF
      obtain ⟨hTx, hTy⟩ := ihT X _ hsolT
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · dsimp only [kwToMonoFormula, MonoFormula.eval]
        rw [hFx x hx, hTx x hx]; rfl
      · dsimp only [kwToMonoFormula, MonoFormula.eval]
        cases hby : bit y with
        | false =>
            have h1 := hFy y (by rw [hy, hby]; rfl)
            rw [h1]; rfl
        | true =>
            have h2 := hTy y (by rw [hy, hby]; rfl)
            rw [h2]; exact Bool.and_false _

/-- **Karchmer–Wigderson (1988) Monotone Depth Equivalence Theorem:**
For every `0 < n`, Boolean function `f : Assignment n → Bool`, and depth bound `d : Nat`,
there exists a deterministic `KWProtocol n` of depth `≤ d` solving `KW_m(f)` if and only if
there exists a `MonoFormula n` of depth `≤ d` computing `f`. -/
theorem kw_monotone_depth_iff {n : Nat} (hn : 0 < n) (f : Assignment n → Bool) (d : Nat) :
    (∃ π : KWProtocol n, π.depth ≤ d ∧ π.SolvesMonoKW f) ↔
    (∃ φ : MonoFormula n, φ.depth ≤ d ∧ ∀ x : Assignment n, φ.eval x = f x) := by
  constructor
  · rintro ⟨π, hdepth, hsol⟩
    refine ⟨kwToMonoFormula f (fun y => !f y) π,
      Nat.le_trans (kwToMonoFormula_depth π _ _) hdepth, fun x => ?_⟩
    obtain ⟨hx, hy⟩ := kwToMonoFormula_separates π f (fun y => !f y) hsol
    cases hfx : f x with
    | true => exact hx x hfx
    | false => exact hy x (by rw [hfx]; rfl)
  · rintro ⟨φ, hdepth, hev⟩
    refine ⟨monoFormulaToKW hn φ, by rw [monoFormulaToKW_depth]; exact hdepth, ?_⟩
    intro x y hx hy
    have hfx : φ.eval x = true := by rw [hev x]; exact hx
    have hfy : (!φ.eval y) = true := by dsimp only at hy; rw [hev y]; exact hy
    exact monoFormulaToKW_solves hn φ x y hfx hfy

/-- Exact equality of minimum `KWProtocol` depth and minimum `MonoFormula` depth for `f`. -/
theorem kw_min_depth_eq_monoFormula_min_depth {n : Nat} (hn : 0 < n)
    (f : Assignment n → Bool) {dKW dFm : Nat}
    (hKW_ach : ∃ π : KWProtocol n, π.depth ≤ dKW ∧ π.SolvesMonoKW f)
    (hKW_min : ∀ d, (∃ π : KWProtocol n, π.depth ≤ d ∧ π.SolvesMonoKW f) → dKW ≤ d)
    (hFm_ach : ∃ φ : MonoFormula n, φ.depth ≤ dFm ∧ ∀ x, φ.eval x = f x)
    (hFm_min : ∀ d, (∃ φ : MonoFormula n, φ.depth ≤ d ∧ ∀ x, φ.eval x = f x) → dFm ≤ d) :
    dKW = dFm := by
  have h1 : dKW ≤ dFm := hKW_min dFm ((kw_monotone_depth_iff hn f dFm).mpr hFm_ach)
  have h2 : dFm ≤ dKW := hFm_min dKW ((kw_monotone_depth_iff hn f dKW).mp hKW_ach)
  exact Nat.le_antisymm h1 h2

/-- **Unconditional `Ω(n ^ (1/8))` Karchmer–Wigderson Communication Depth Lower Bound for `CLIQUE`:**
For every `t ≥ 2` and `n ≥ 256 * t ^ 8`, any `KWProtocol (n * n)` solving the monotone
Karchmer–Wigderson game for any function separating `(t ^ 2 + 1)`-cliques from
`t ^ 2`-colorings has communication depth at least `t`. -/
theorem kw_clique_depth_lower_bound {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    {f : Assignment (n * n) → Bool}
    (hpos : ∀ S : Finset (Fin n), S.card = t ^ 2 + 1 → f (cliqueAssign S) = true)
    (hneg : ∀ col : Fin n → Fin (t ^ 2), f (coloringAssign col) = false)
    {π : KWProtocol (n * n)} (hsol : π.SolvesMonoKW f) :
    t ≤ π.depth := by
  let φ := kwToMonoFormula f (fun y => !f y) π
  have hsep_φ := kwToMonoFormula_separates π f (fun y => !f y) hsol
  let C := φ.toMonotoneCircuit
  have hsepC : SeparatesCliqueColoring n (t ^ 2 + 1) C := by
    refine ⟨fun S hS => ?_, fun col => ?_⟩
    · rw [MonoFormula.toMonotoneCircuit_eval]
      exact hsep_φ.1 (cliqueAssign S) (hpos S hS)
    · rw [MonoFormula.toMonotoneCircuit_eval]
      have h1 : f (coloringAssign col) = false := hneg col
      exact hsep_φ.2 (coloringAssign col) (by simp [h1])
  have hlow := razborov_alon_boppana_exp_bound ht hn hsepC
  have hup : C.size ≤ 2 ^ π.depth := by
    have h1 : C.size + 1 ≤ 2 ^ φ.depth := φ.toMonotoneCircuit_size_le
    have h2 : φ.depth ≤ π.depth := kwToMonoFormula_depth π _ _
    have h3 : 2 ^ φ.depth ≤ 2 ^ π.depth := Nat.pow_le_pow_right (by omega) h2
    omega
  have hpow : 2 ^ t ≤ 2 ^ π.depth := Nat.le_trans hlow hup
  by_contra hlt
  have hlt' : π.depth < t := Nat.lt_of_not_ge hlt
  have hstrict : 2 ^ π.depth < 2 ^ t := Nat.pow_lt_pow_right (by omega) hlt'
  omega

/-! ## Section 5: Bridge to `DAGRes` Monotone Feasible Interpolation & Non-Monotone Gap Barrier -/

/-- Private `A`-variable index for clique slot `a : Fin k` and vertex `u : Fin n`. -/
def cliqueSlotVar (n k : Nat) (a : Fin k) (u : Fin n) : Fin (k * n) :=
  ⟨a.val * n + u.val, by
    have ha : a.val + 1 ≤ k := a.isLt
    calc
      a.val * n + u.val < a.val * n + n := Nat.add_lt_add_left u.isLt _
      _ = (a.val + 1) * n := by rw [Nat.succ_mul]
      _ ≤ k * n := Nat.mul_le_mul_right n ha⟩

/-- Private `B`-variable index for vertex `u : Fin n` and color `c : Fin (k - 1)`. -/
def colorSlotVar (n k : Nat) (u : Fin n) (c : Fin (k - 1)) : Fin (n * (k - 1)) :=
  ⟨u.val * (k - 1) + c.val, by
    have hu : u.val + 1 ≤ n := u.isLt
    calc
      u.val * (k - 1) + c.val < u.val * (k - 1) + (k - 1) := Nat.add_lt_add_left c.isLt _
      _ = (u.val + 1) * (k - 1) := by rw [Nat.succ_mul]
      _ ≤ n * (k - 1) := Nat.mul_le_mul_right (k - 1) hu⟩

/-- Total number of variables in `cliqueColoringSplitCNF n k`. -/
abbrev ccTotalVars (n k : Nat) : Nat := k * n + n * (k - 1) + n * n

/-- Clique-slot existence clauses: each slot `a : Fin k` chooses some vertex `u : Fin n`. -/
def ccClausesA1 (n k : Nat) : CNF (ccTotalVars n k) :=
  (List.finRange k).map fun a =>
    (List.finRange n).map fun u =>
      ⟨splitVarX (k * n) (n * (k - 1)) (n * n) (cliqueSlotVar n k a u), true⟩

/-- Clique-slot injectivity clauses: distinct slots `a < b` cannot share vertex `u`. -/
def ccClausesA2 (n k : Nat) : CNF (ccTotalVars n k) :=
  (List.finRange k).flatMap fun a =>
    (List.finRange k).flatMap fun b =>
      if a.val < b.val then
        (List.finRange n).map fun u =>
          [⟨splitVarX (k * n) (n * (k - 1)) (n * n) (cliqueSlotVar n k a u), false⟩,
           ⟨splitVarX (k * n) (n * (k - 1)) (n * n) (cliqueSlotVar n k b u), false⟩]
      else []

/-- Clique-edge consistency clauses (positive in `z`!): if slot `a` picks `u` and slot `b`
picks `v` (`a < b`, `u ≠ v`), then edge `z_{u, v}` must be present. -/
def ccClausesA3 (n k : Nat) : CNF (ccTotalVars n k) :=
  (List.finRange k).flatMap fun a =>
    (List.finRange k).flatMap fun b =>
      if a.val < b.val then
        (List.finRange n).flatMap fun u =>
          (List.finRange n).flatMap fun v =>
            if u ≠ v then
              [[⟨splitVarX (k * n) (n * (k - 1)) (n * n) (cliqueSlotVar n k a u), false⟩,
                ⟨splitVarX (k * n) (n * (k - 1)) (n * n) (cliqueSlotVar n k b v), false⟩,
                ⟨splitVarZ (k * n) (n * (k - 1)) (n * n) (edgeVar n u v), true⟩]]
            else []
      else []

/-- Coloring totality clauses: every vertex `u : Fin n` receives some color `c : Fin (k - 1)`. -/
def ccClausesB1 (n k : Nat) : CNF (ccTotalVars n k) :=
  (List.finRange n).map fun u =>
    (List.finRange (k - 1)).map fun c =>
      ⟨splitVarY (k * n) (n * (k - 1)) (n * n) (colorSlotVar n k u c), true⟩

/-- Proper-coloring clauses: adjacent vertices `u ≠ v` cannot share color `c`. -/
def ccClausesB2 (n k : Nat) : CNF (ccTotalVars n k) :=
  (List.finRange n).flatMap fun u =>
    (List.finRange n).flatMap fun v =>
      if u ≠ v then
        (List.finRange (k - 1)).map fun c =>
          [⟨splitVarY (k * n) (n * (k - 1)) (n * n) (colorSlotVar n k u c), false⟩,
           ⟨splitVarY (k * n) (n * (k - 1)) (n * n) (colorSlotVar n k v c), false⟩,
           ⟨splitVarZ (k * n) (n * (k - 1)) (n * n) (edgeVar n u v), false⟩]
      else []

private theorem isVarY_splitVarX {nA nB nZ : Nat} (i : Fin nA) :
    isVarY nA nB nZ (splitVarX nA nB nZ i) = false := by
  dsimp only [isVarY, splitVarX]
  rw [decide_eq_false (by omega), Bool.false_and]

private theorem isVarY_splitVarZ {nA nB nZ : Nat} (k : Fin nZ) :
    isVarY nA nB nZ (splitVarZ nA nB nZ k) = false := by
  dsimp only [isVarY, splitVarZ]
  have h : ¬ (nA + nB + k.val < nA + nB) := by omega
  rw [decide_eq_false h, Bool.and_false]

private theorem isVarX_splitVarY {nA nB nZ : Nat} (j : Fin nB) :
    isVarX nA nB nZ (splitVarY nA nB nZ j) = false := by
  dsimp only [isVarX, splitVarY]
  exact decide_eq_false (by omega)

private theorem isVarX_splitVarZ {nA nB nZ : Nat} (k : Fin nZ) :
    isVarX nA nB nZ (splitVarZ nA nB nZ k) = false := by
  dsimp only [isVarX, splitVarZ]
  exact decide_eq_false (by omega)

private theorem isVarZ_splitVarX {nA nB nZ : Nat} (i : Fin nA) :
    isVarZ nA nB nZ (splitVarX nA nB nZ i) = false := by
  dsimp only [isVarZ, splitVarX]
  exact decide_eq_false (by omega)

/-- The canonical unsatisfiable `Clique–Coloring` split CNF `A(x, z) ∧ B(y, z)` over `n`
vertices and clique parameter `k`, with shared edge variables `z` occurring only positively
in `A`. -/
def cliqueColoringSplitCNF (n k : Nat) : SplitCNF (k * n) (n * (k - 1)) (n * n) where
  clausesA := ccClausesA1 n k ++ ccClausesA2 n k ++ ccClausesA3 n k
  clausesB := ccClausesB1 n k ++ ccClausesB2 n k
  onlyXZ := by
    intro c hc
    rcases List.mem_append.mp hc with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h1
        simp [isAClause, isVarY_splitVarX]
      · simp only [ccClausesA2, List.mem_flatMap] at h2
        obtain ⟨a, _, b, _, hmem⟩ := h2
        split_ifs at hmem with hab
        · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hmem
          simp [isAClause, isVarY_splitVarX]
        · cases hmem
    · simp only [ccClausesA3, List.mem_flatMap] at h3
      obtain ⟨a, _, b, _, hmem1⟩ := h3
      split_ifs at hmem1 with hab
      · simp only [List.mem_flatMap] at hmem1
        obtain ⟨u, _, v, _, hmem2⟩ := hmem1
        split_ifs at hmem2 with huv
        · obtain rfl := List.mem_singleton.mp hmem2
          simp [isAClause, isVarY_splitVarX, isVarY_splitVarZ]
        · cases hmem2
      · cases hmem1
  onlyYZ := by
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
      simp [isBClause, isVarX_splitVarY]
    · simp only [ccClausesB2, List.mem_flatMap] at h2
      obtain ⟨u, _, v, _, hmem⟩ := h2
      split_ifs at hmem with huv
      · obtain ⟨col, _, rfl⟩ := List.mem_map.mp hmem
        simp [isBClause, isVarX_splitVarY, isVarX_splitVarZ]
      · cases hmem

/-- Every shared edge variable `z` appears only positively in the clique half `clausesA` of
`cliqueColoringSplitCNF n k`. -/
theorem cliqueColoringSplitCNF_zPosOnlyInA (n k : Nat) :
    (cliqueColoringSplitCNF n k).zPosOnlyInA := by
  intro c hc l hl hz
  rcases List.mem_append.mp hc with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hl
      rfl
    · simp only [ccClausesA2, List.mem_flatMap] at h2
      obtain ⟨a, _, b, _, hmem⟩ := h2
      split_ifs at hmem with hab
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> (rw [isVarZ_splitVarX] at hz; cases hz)
      · cases hmem
  · simp only [ccClausesA3, List.mem_flatMap] at h3
    obtain ⟨a, _, b, _, hmem1⟩ := h3
    split_ifs at hmem1 with hab
    · simp only [List.mem_flatMap] at hmem1
      obtain ⟨u, _, v, _, hmem2⟩ := hmem1
      split_ifs at hmem2 with huv
      · obtain rfl := List.mem_singleton.mp hmem2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · rw [isVarZ_splitVarX] at hz; cases hz
        · rw [isVarZ_splitVarX] at hz; cases hz
        · rfl
      · cases hmem2
    · cases hmem1

/-- Every `k`-clique `S` constructively satisfies the `A`-half of `cliqueColoringSplitCNF n k`
on `z = cliqueAssign S`. -/
theorem cliqueColoringSplitCNF_evalA_of_clique {n k : Nat}
    {S : Finset (Fin n)} (hS : S.card = k) :
    ∃ x : Assignment (k * n),
      (cliqueColoringSplitCNF n k).evalA x (cliqueAssign S) = true := by
  let xs : List (Fin n) := S.sort (· ≤ ·)
  have hlen : xs.length = k := by rw [Finset.length_sort, hS]
  have hnodup : xs.Nodup := Finset.sort_nodup S (· ≤ ·)
  have hmemS : ∀ u ∈ xs, u ∈ S := fun u hu => (Finset.mem_sort (· ≤ ·)).mp hu
  let x : Assignment (k * n) := fun i =>
    if hn : n = 0 then false
    else decide (xs[i.val / n]? = some ⟨i.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩)
  have hx_at : ∀ (a : Fin k) (u : Fin n),
      x (cliqueSlotVar n k a u) = decide (xs[a.val]? = some u) := by
    intro a u
    have hn : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt)
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    dsimp only [x, cliqueSlotVar]
    simp only [hn, ↓reduceDIte]
    have hdiv : (a.val * n + u.val) / n = a.val := by
      rw [Nat.mul_comm a.val n, Nat.mul_add_div hnpos, Nat.div_eq_of_lt u.isLt, Nat.add_zero]
    have hmod : (a.val * n + u.val) % n = u.val := by
      rw [Nat.mul_comm a.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
    simp only [hdiv, hmod, Fin.eta]
  refine ⟨x, ?_⟩
  dsimp only [SplitCNF.evalA, cliqueColoringSplitCNF]
  rw [CNF.eval_eq_true_iff]
  intro c hc
  rcases List.mem_append.mp hc with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h1
      have halt : a.val < xs.length := hlen ▸ a.isLt
      let u := xs[a.val]
      rw [Clause.eval_eq_true_iff]
      refine ⟨⟨splitVarX _ _ _ (cliqueSlotVar n k a u), true⟩,
        List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩, ?_⟩
      simp [Lit.eval, splitAssign_varX, hx_at, List.getElem?_eq_getElem halt, u]
    · simp only [ccClausesA2, List.mem_flatMap] at h2
      obtain ⟨a, _, b, _, hmem⟩ := h2
      split_ifs at hmem with hab
      · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hmem
        rw [Clause.eval_eq_true_iff]
        by_cases ha : xs[a.val]? = some u
        · have hb : xs[b.val]? ≠ some u := by
            intro hbeq
            have halt : a.val < xs.length := hlen ▸ a.isLt
            have hblt : b.val < xs.length := hlen ▸ b.isLt
            rw [List.getElem?_eq_getElem halt, Option.some.injEq] at ha
            rw [List.getElem?_eq_getElem hblt, Option.some.injEq] at hbeq
            have heq := (List.Nodup.getElem_inj_iff hnodup).mp (ha.trans hbeq.symm)
            omega
          refine ⟨⟨splitVarX _ _ _ (cliqueSlotVar n k b u), false⟩, by simp, ?_⟩
          simp [Lit.eval, splitAssign_varX, hx_at, hb]
        · refine ⟨⟨splitVarX _ _ _ (cliqueSlotVar n k a u), false⟩, by simp, ?_⟩
          simp [Lit.eval, splitAssign_varX, hx_at, ha]
      · cases hmem
  · simp only [ccClausesA3, List.mem_flatMap] at h3
    obtain ⟨a, _, b, _, hmem1⟩ := h3
    split_ifs at hmem1 with hab
    · simp only [List.mem_flatMap] at hmem1
      obtain ⟨u, _, v, _, hmem2⟩ := hmem1
      split_ifs at hmem2 with huv
      · obtain rfl := List.mem_singleton.mp hmem2
        rw [Clause.eval_eq_true_iff]
        by_cases ha : xs[a.val]? = some u
        · by_cases hb : xs[b.val]? = some v
          · have halt : a.val < xs.length := hlen ▸ a.isLt
            have hblt : b.val < xs.length := hlen ▸ b.isLt
            rw [List.getElem?_eq_getElem halt, Option.some.injEq] at ha
            rw [List.getElem?_eq_getElem hblt, Option.some.injEq] at hb
            have huS : u ∈ S := hmemS u (ha ▸ List.getElem_mem halt)
            have hvS : v ∈ S := hmemS v (hb ▸ List.getElem_mem hblt)
            refine ⟨⟨splitVarZ _ _ _ (edgeVar n u v), true⟩, by simp, ?_⟩
            simp [Lit.eval, splitAssign_varZ, cliqueAssign_edgeVar, huS, hvS, huv]
          · refine ⟨⟨splitVarX _ _ _ (cliqueSlotVar n k b v), false⟩, by simp, ?_⟩
            simp [Lit.eval, splitAssign_varX, hx_at, hb]
        · refine ⟨⟨splitVarX _ _ _ (cliqueSlotVar n k a u), false⟩, by simp, ?_⟩
          simp [Lit.eval, splitAssign_varX, hx_at, ha]
      · cases hmem2
    · cases hmem1

/-- Every `(k - 1)`-coloring `col` constructively satisfies the `B`-half of
`cliqueColoringSplitCNF n k` on `z = coloringAssign col`. -/
theorem cliqueColoringSplitCNF_evalB_of_coloring {n k : Nat}
    (col : Fin n → Fin (k - 1)) :
    ∃ y : Assignment (n * (k - 1)),
      (cliqueColoringSplitCNF n k).evalB y (coloringAssign col) = true := by
  let y : Assignment (n * (k - 1)) := fun i =>
    if hc : k - 1 = 0 then false
    else
      let hpos : 0 < k - 1 := Nat.pos_of_ne_zero hc
      let uval := i.val / (k - 1)
      let cval := i.val % (k - 1)
      if hu : uval < n then decide ((col ⟨uval, hu⟩).val = cval) else false
  have hy_at : ∀ (u : Fin n) (c : Fin (k - 1)),
      y (colorSlotVar n k u c) = decide (col u = c) := by
    intro u c
    have hc : k - 1 ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt)
    have hpos : 0 < k - 1 := Nat.pos_of_ne_zero hc
    dsimp only [y, colorSlotVar]
    simp only [hc, ↓reduceDIte]
    have hdiv : (u.val * (k - 1) + c.val) / (k - 1) = u.val := by
      rw [Nat.mul_comm u.val (k - 1), Nat.mul_add_div hpos,
        Nat.div_eq_of_lt c.isLt, Nat.add_zero]
    have hmod : (u.val * (k - 1) + c.val) % (k - 1) = c.val := by
      rw [Nat.mul_comm u.val (k - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
    simp only [hdiv, hmod, u.isLt, ↓reduceDIte, Fin.eta]
    by_cases heq : col u = c
    · simp [heq]
    · have hne : (col u).val ≠ c.val := fun h => heq (Fin.ext h)
      simp [heq, hne]
  refine ⟨y, ?_⟩
  dsimp only [SplitCNF.evalB, cliqueColoringSplitCNF]
  rw [CNF.eval_eq_true_iff]
  intro cl hcl
  rcases List.mem_append.mp hcl with h1 | h2
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
    rw [Clause.eval_eq_true_iff]
    refine ⟨⟨splitVarY _ _ _ (colorSlotVar n k u (col u)), true⟩,
      List.mem_map.mpr ⟨col u, List.mem_finRange _, rfl⟩, ?_⟩
    simp [Lit.eval, splitAssign_varY, hy_at]
  · simp only [ccClausesB2, List.mem_flatMap] at h2
    obtain ⟨u, _, v, _, hmem⟩ := h2
    split_ifs at hmem with huv
    · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hmem
      rw [Clause.eval_eq_true_iff]
      by_cases hcu : col u = c
      · by_cases hcv : col v = c
        · refine ⟨⟨splitVarZ _ _ _ (edgeVar n u v), false⟩, by simp, ?_⟩
          have heq : col u = col v := hcu.trans hcv.symm
          simp [Lit.eval, splitAssign_varZ, coloringAssign, edgeSrc_edgeVar, edgeDst_edgeVar, heq]
        · refine ⟨⟨splitVarY _ _ _ (colorSlotVar n k v c), false⟩, by simp, ?_⟩
          simp [Lit.eval, splitAssign_varY, hy_at, hcv]
      · refine ⟨⟨splitVarY _ _ _ (colorSlotVar n k u c), false⟩, by simp, ?_⟩
        simp [Lit.eval, splitAssign_varY, hy_at, hcu]
    · cases hmem

private theorem find?_finRange_getD {m : Nat} (hm : 0 < m) (p : Fin m → Bool)
    (hex : ∃ i : Fin m, p i = true) :
    p (((List.finRange m).find? p).getD ⟨0, hm⟩) = true := by
  cases hfind : (List.finRange m).find? p with
  | some i => simpa only [Option.getD_some] using List.find?_some hfind
  | none =>
      exfalso
      obtain ⟨i, hi⟩ := hex
      exact List.find?_eq_none.mp hfind i (List.mem_finRange i) hi

/-- `cliqueColoringSplitCNF n k` is unsatisfiable for every `1 ≤ k` (by Pigeonhole). -/
theorem cliqueColoringSplitCNF_unsat {n k : Nat} (hk : 1 ≤ k) :
    (cliqueColoringSplitCNF n k).toCNF.Unsatisfiable := by
  intro ρ
  cases hsat : (cliqueColoringSplitCNF n k).toCNF.eval ρ with
  | false => rfl
  | true =>
      exfalso
      have hall := (CNF.eval_eq_true_iff _ ρ).mp hsat
      have hA1 : ∀ a : Fin k, ∃ u : Fin n,
          ρ (splitVarX (k * n) (n * (k - 1)) (n * n) (cliqueSlotVar n k a u)) = true := by
        intro a
        have hmem : ((List.finRange n).map fun u =>
            (⟨splitVarX (k * n) (n * (k - 1)) (n * n) (cliqueSlotVar n k a u), true⟩ :
              Lit (ccTotalVars n k))) ∈ (cliqueColoringSplitCNF n k).toCNF :=
          List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩)))
        obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff _ ρ).mp (hall _ hmem)
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hl
        exact ⟨u, by simpa [Lit.eval] using hlev⟩
      have hn : 0 < n := by
        obtain ⟨u, _⟩ := hA1 ⟨0, by omega⟩; exact Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
      let f : Fin k → Fin n := fun a =>
        ((List.finRange n).find? fun u =>
          ρ (splitVarX (k * n) (n * (k - 1)) (n * n) (cliqueSlotVar n k a u))).getD ⟨0, hn⟩
      have hf_spec : ∀ a : Fin k,
          ρ (splitVarX (k * n) (n * (k - 1)) (n * n) (cliqueSlotVar n k a (f a))) = true :=
        fun a => find?_finRange_getD hn _ (hA1 a)
      have hB1 : ∀ u : Fin n, ∃ c : Fin (k - 1),
          ρ (splitVarY (k * n) (n * (k - 1)) (n * n) (colorSlotVar n k u c)) = true := by
        intro u
        have hmem : ((List.finRange (k - 1)).map fun c =>
            (⟨splitVarY (k * n) (n * (k - 1)) (n * n) (colorSlotVar n k u c), true⟩ :
              Lit (ccTotalVars n k))) ∈ (cliqueColoringSplitCNF n k).toCNF :=
          List.mem_append_right _ (List.mem_append_left _
            (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩))
        obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff _ ρ).mp (hall _ hmem)
        obtain ⟨c, _, rfl⟩ := List.mem_map.mp hl
        exact ⟨c, by simpa [Lit.eval] using hlev⟩
      have hcpos : 0 < k - 1 := by
        obtain ⟨c, _⟩ := hB1 ⟨0, hn⟩; exact Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
      let g : Fin n → Fin (k - 1) := fun u =>
        ((List.finRange (k - 1)).find? fun c =>
          ρ (splitVarY (k * n) (n * (k - 1)) (n * n) (colorSlotVar n k u c))).getD ⟨0, hcpos⟩
      have hg_spec : ∀ u : Fin n,
          ρ (splitVarY (k * n) (n * (k - 1)) (n * n) (colorSlotVar n k u (g u))) = true :=
        fun u => find?_finRange_getD hcpos _ (hB1 u)
      have hgf_inj : Function.Injective (fun a : Fin k => g (f a)) := by
        intro a b heq
        by_contra hne
        have hlt_or : a.val < b.val ∨ b.val < a.val :=
          Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
        suffices hpair : ∀ x y : Fin k, x.val < y.val → g (f x) ≠ g (f y) by
          rcases hlt_or with h | h
          · exact hpair a b h heq
          · exact hpair b a h heq.symm
        intro x y hxy hcol_eq
        have hfx_ne_fy : f x ≠ f y := by
          intro hfeq
          have hmemA2 : [⟨splitVarX (k * n) (n * (k - 1)) (n * n) (cliqueSlotVar n k x (f x)),
              false⟩,
            ⟨splitVarX (k * n) (n * (k - 1)) (n * n) (cliqueSlotVar n k y (f x)), false⟩] ∈
              (cliqueColoringSplitCNF n k).toCNF := by
            apply List.mem_append_left
            apply List.mem_append_left
            apply List.mem_append_right
            simp only [ccClausesA2, List.mem_flatMap]
            refine ⟨x, List.mem_finRange x, y, List.mem_finRange y, ?_⟩
            simp only [hxy, ↓reduceIte, List.mem_map]
            exact ⟨f x, List.mem_finRange _, rfl⟩
          have hev := hall _ hmemA2
          have h1 := hf_spec x
          have h2 := hf_spec y
          rw [← hfeq] at h2
          simp [Clause.eval, Lit.eval, h1, h2] at hev
        have hz_edge : ρ (splitVarZ (k * n) (n * (k - 1)) (n * n) (edgeVar n (f x) (f y))) =
            true := by
          have hmemA3 : [⟨splitVarX (k * n) (n * (k - 1)) (n * n) (cliqueSlotVar n k x (f x)),
              false⟩,
            ⟨splitVarX (k * n) (n * (k - 1)) (n * n) (cliqueSlotVar n k y (f y)), false⟩,
            ⟨splitVarZ (k * n) (n * (k - 1)) (n * n) (edgeVar n (f x) (f y)), true⟩] ∈
              (cliqueColoringSplitCNF n k).toCNF := by
            apply List.mem_append_left
            apply List.mem_append_right
            simp only [ccClausesA3, List.mem_flatMap]
            refine ⟨x, List.mem_finRange x, y, List.mem_finRange y, ?_⟩
            simp only [hxy, ↓reduceIte, List.mem_flatMap]
            refine ⟨f x, List.mem_finRange _, f y, List.mem_finRange _, ?_⟩
            simp [hfx_ne_fy]
          have hev := hall _ hmemA3
          simp [Clause.eval, Lit.eval, hf_spec x, hf_spec y] at hev
          exact hev
        have hmemB2 : [⟨splitVarY (k * n) (n * (k - 1)) (n * n) (colorSlotVar n k (f x) (g (f x))),
            false⟩,
          ⟨splitVarY (k * n) (n * (k - 1)) (n * n) (colorSlotVar n k (f y) (g (f x))), false⟩,
          ⟨splitVarZ (k * n) (n * (k - 1)) (n * n) (edgeVar n (f x) (f y)), false⟩] ∈
            (cliqueColoringSplitCNF n k).toCNF := by
          apply List.mem_append_right
          apply List.mem_append_right
          simp only [ccClausesB2, List.mem_flatMap]
          refine ⟨f x, List.mem_finRange _, f y, List.mem_finRange _, ?_⟩
          split_ifs
          exact List.mem_map.mpr ⟨g (f x), List.mem_finRange _, rfl⟩
        have hev := hall _ hmemB2
        have hg1 := hg_spec (f x)
        have hg2 := hg_spec (f y)
        rw [← hcol_eq] at hg2
        simp [Clause.eval, Lit.eval, hg1, hg2, hz_edge] at hev
      have hcard_le : k ≤ k - 1 := by
        have h := Fintype.card_le_of_injective _ hgf_inj
        simpa [Fintype.card_fin] using h
      omega

/-- **Unconditional `2 ^ Ω(n ^ (1/8))` General DAG Resolution Refutation Lower Bound for
`cliqueColoringSplitCNF`:**
Combines `dagRes_monotone_feasible_interpolation` from `PNP.BoundedDepthFregeAndInterpolation`
with `razborov_alon_boppana_exp_bound` to prove that every `DAGResProof` refuting
`cliqueColoringSplitCNF n (t ^ 2 + 1)` (`t ≥ 2`, `n ≥ 256 * t ^ 8`) satisfies
`2 ^ t ≤ 2 * π.size + 1` (and hence `2 ^ (t - 1) ≤ π.size`). -/
theorem dagRes_cliqueColoring_exp_lower_bound {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    (π : DAGResProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF) :
    2 ^ t ≤ 2 * π.size + 1 ∧ 2 ^ (t - 1) ≤ π.size := by
  let S := cliqueColoringSplitCNF n (t ^ 2 + 1)
  have hinterp :=
    dagRes_monotone_feasible_interpolation S (cliqueColoringSplitCNF_zPosOnlyInA n (t ^ 2 + 1)) π
  obtain ⟨_, hsz, _, hA, hB⟩ := hinterp
  let I := extractMonotoneDAGResInterpolant S π
  have hsep : SeparatesCliqueColoring n (t ^ 2 + 1) I := by
    refine ⟨fun K hK => hA (cliqueAssign K) (cliqueColoringSplitCNF_evalA_of_clique hK),
      fun col => hB (coloringAssign col) (cliqueColoringSplitCNF_evalB_of_coloring col)⟩
  have hlow : 2 ^ t ≤ I.size := razborov_alon_boppana_exp_bound ht hn hsep
  have h1 : 2 ^ t ≤ 2 * π.size + 1 := Nat.le_trans hlow hsz
  have hpow : 2 ^ t = 2 * 2 ^ (t - 1) := by
    have ht1 : t = (t - 1) + 1 := by omega
    conv_lhs => rw [ht1, Nat.pow_succ']
  exact ⟨h1, by omega⟩

/-- **Superpolynomial General DAG Resolution Lower Bound for `cliqueColoringSplitCNF`:**
For every degree `d` and constant `A`, for all sufficiently large `n`, there exists `k ≤ n`
such that every `DAGResProof` refuting `cliqueColoringSplitCNF n k` has size `> A * n ^ d`. -/
theorem dagRes_cliqueColoring_superpoly_lower_bound (A d : Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∃ k : Nat, k ≤ n ∧
        ∀ π : DAGResProof (cliqueColoringSplitCNF n k).toCNF, A * n ^ d < π.size := by
  obtain ⟨N, hN⟩ := razborov_alon_boppana_superpoly (2 * A + 2) d
  refine ⟨max N 1, fun n hn => ?_⟩
  obtain ⟨k, hkn, hbound⟩ := hN n (Nat.le_trans (Nat.le_max_left _ _) hn)
  refine ⟨k, hkn, fun π => ?_⟩
  let S := cliqueColoringSplitCNF n k
  have hinterp := dagRes_monotone_feasible_interpolation S (cliqueColoringSplitCNF_zPosOnlyInA n k) π
  obtain ⟨_, hsz, _, hA, hB⟩ := hinterp
  let I := extractMonotoneDAGResInterpolant S π
  have hsep : SeparatesCliqueColoring n k I :=
    ⟨fun K hK => hA (cliqueAssign K) (cliqueColoringSplitCNF_evalA_of_clique hK),
     fun col => hB (coloringAssign col) (cliqueColoringSplitCNF_evalB_of_coloring col)⟩
  have hlt := hbound I hsep
  have hnd : 1 ≤ n ^ d := Nat.pow_pos (Nat.lt_of_lt_of_le (Nat.zero_lt_one)
    (Nat.le_trans (Nat.le_max_right _ _) hn))
  have h2 : 2 * (A * n ^ d) + 2 ≤ (2 * A + 2) * n ^ d := by
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  change I.size ≤ 2 * π.size + 1 at hsz
  omega

/-- Abstract interface for any propositional proof family on `cliqueColoringSplitCNF` admitting
Boolean monotone feasible interpolation with polynomial blowup `c * size ^ e + c`. -/
def AdmitsBoolMonotoneInterpolation
    (RefSize : (n k : Nat) → Nat → Prop) (c e : Nat) : Prop :=
  ∀ n k s : Nat, RefSize n k s →
    ∃ I : MonotoneCircuit (n * n),
      I.size ≤ c * s ^ e + c ∧ SeparatesCliqueColoring n k I

/-- Any proof system admitting polynomial-size Boolean monotone feasible interpolation
requires superpolynomial refutations on `cliqueColoringSplitCNF`. -/
theorem boolMonotoneInterpolation_superpoly_lower_bound
    {RefSize : (n k : Nat) → Nat → Prop} {c e : Nat}
    (hinterp : AdmitsBoolMonotoneInterpolation RefSize c e) (A d : Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∃ k : Nat, k ≤ n ∧ ∀ s : Nat, RefSize n k s → A * n ^ d < s := by
  let B := c * (A + 1) ^ e + c + 1
  obtain ⟨N, hN⟩ := razborov_alon_boppana_superpoly B (d * e + 1)
  refine ⟨max N 1, fun n hn => ?_⟩
  obtain ⟨k, hkn, hbound⟩ := hN n (Nat.le_trans (Nat.le_max_left _ _) hn)
  refine ⟨k, hkn, fun s hs => ?_⟩
  obtain ⟨I, hIsize, hIsep⟩ := hinterp n k s hs
  have hlt := hbound I hIsep
  by_contra hle
  have hs_le : s ≤ A * n ^ d := Nat.le_of_not_lt hle
  have hn1 : 1 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hnd1 : 1 ≤ n ^ (d * e + 1) := Nat.pow_pos (by omega)
  have hs_pow : s ^ e ≤ (A + 1) ^ e * n ^ (d * e + 1) := by
    calc
      s ^ e ≤ ((A + 1) * n ^ d) ^ e :=
        Nat.pow_le_pow_left (Nat.le_trans hs_le (Nat.mul_le_mul_right _ (Nat.le_succ A))) e
      _ = (A + 1) ^ e * (n ^ d) ^ e := Nat.mul_pow _ _ _
      _ = (A + 1) ^ e * n ^ (d * e) := by rw [← Nat.pow_mul]
      _ ≤ (A + 1) ^ e * n ^ (d * e + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have hI_le : I.size ≤ B * n ^ (d * e + 1) := by
    calc
      I.size ≤ c * s ^ e + c := hIsize
      _ ≤ c * ((A + 1) ^ e * n ^ (d * e + 1)) + c * n ^ (d * e + 1) :=
        Nat.add_le_add (Nat.mul_le_mul_left c hs_pow) (Nat.le_mul_of_pos_right c hnd1)
      _ = (c * (A + 1) ^ e + c) * n ^ (d * e + 1) := by rw [Nat.add_mul, Nat.mul_assoc]
      _ ≤ B * n ^ (d * e + 1) := Nat.mul_le_mul_right _ (by omega)
  omega

/-! ### Section 5B: Monotone-vs-General Barrier (Why Negation Shatters Approximator Closure) -/

/-- `m`-bit parity function (`XOR` of all `m` coordinates). -/
def parityFn (m : Nat) (x : Assignment m) : Bool :=
  (List.finRange m).foldl (fun acc i => xor acc (x i)) false

private theorem foldl_xor_init (xs : List Bool) (b : Bool) :
    xs.foldl xor b = xor b (xs.foldl xor false) := by
  induction xs generalizing b with
  | nil => cases b <;> rfl
  | cons a xs ih =>
      simp only [List.foldl_cons]
      rw [ih (xor b a), ih (xor false a)]
      cases b <;> cases a <;> cases (xs.foldl xor false) <;> rfl

/-- Flipping any single coordinate `j : Fin m` inverts `parityFn m`. -/
theorem parityFn_update_not {m : Nat} (x : Assignment m) (j : Fin m) :
    parityFn m (Function.update x j (!x j)) = !(parityFn m x) := by
  suffices h : ∀ (l : List (Fin m)), l.Nodup →
      l.foldl (fun acc i => xor acc (Function.update x j (!x j) i)) false =
        if j ∈ l then !(l.foldl (fun acc i => xor acc (x i)) false)
        else l.foldl (fun acc i => xor acc (x i)) false by
    have hfin := h (List.finRange m) (List.nodup_finRange m)
    simpa [parityFn, List.mem_finRange] using hfin
  intro l
  induction l with
  | nil => intro _; simp
  | cons a ls ih =>
      intro hnd
      have ⟨ha_not, hls_nd⟩ := List.nodup_cons.mp hnd
      simp only [List.foldl_cons, List.mem_cons]
      let x' := Function.update x j (!x j)
      have h1 : (ls.map x').foldl xor (xor false (x' a)) =
          xor (xor false (x' a)) ((ls.map x').foldl xor false) :=
        foldl_xor_init _ _
      have h2 : (ls.map x).foldl xor (xor false (x a)) =
          xor (xor false (x a)) ((ls.map x).foldl xor false) :=
        foldl_xor_init _ _
      simp only [List.foldl_map] at h1 h2
      rw [h1, h2, ih hls_nd]
      by_cases hja : j = a
      · subst hja
        simp only [ha_not, ↓reduceIte, true_or, x', Function.update, ↓reduceDIte]
        cases x j <;> cases (ls.foldl (fun acc i => xor acc (x i)) false) <;> rfl
      · have haj : a ≠ j := Ne.symm hja
        simp only [hja, false_or, x', Function.update, haj, ↓reduceDIte]
        by_cases hjls : j ∈ ls
        · simp only [hjls, ↓reduceIte]
          cases x a <;> cases (ls.foldl (fun acc i => xor acc (x i)) false) <;> rfl
        · simp only [hjls, ↓reduceIte]

/-- Single `XOR` gadget appended to a general `InterpCircuit m` (`4` gates: `not`, `and`, `and`, `or`). -/
def xorGateStep {m : Nat} (st : List (InterpGate m) × InterpWire m) (i : Fin m) :
    List (InterpGate m) × InterpWire m :=
  let k := st.1.length
  let w := st.2
  (st.1 ++ [.not w, .and w (.lit i false), .and (.gate k) (.lit i true),
    .or (.gate (k + 1)) (.gate (k + 2))], .gate (k + 3))

/-- Explicit `4 * m`-gate general Boolean circuit (`InterpCircuit m`) computing `parityFn m`. -/
def parityInterpCircuit (m : Nat) : InterpCircuit m :=
  let st := (List.finRange m).foldl xorGateStep ([], .const false)
  { gates := st.1, output := st.2 }

private theorem append1_interp_valid {m : Nat} {gs : List (InterpGate m)} {g : InterpGate m}
    (hgs : ∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true)
    (hg : g.valid gs.length = true) :
    let gs1 := gs ++ [g]
    ∀ (i : Nat) (hi : i < gs1.length), gs1[i].valid i = true := by
  intro gs1 i hi
  dsimp only [gs1] at hi ⊢
  rw [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_ge i gs.length with hlt | hge
  · rw [List.getElem_append_left hlt]; exact hgs i hlt
  · have heq : i = gs.length := by omega
    subst heq
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
    exact hg

private theorem parityInterp_fold_inv {m : Nat} (xs : List (Fin m)) :
    ∀ (gs : List (InterpGate m)) (w : InterpWire m),
      w.valid gs.length = true →
      (∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true) →
      let st := xs.foldl xorGateStep (gs, w)
      st.1.length = gs.length + 4 * xs.length ∧
      st.2.valid st.1.length = true ∧
      (∀ (i : Nat) (hi : i < st.1.length), st.1[i].valid i = true) ∧
      (∀ x : Assignment m,
        st.2.eval x (evalInterpGates x st.1 []) =
          xs.foldl (fun acc i => xor acc (x i)) (w.eval x (evalInterpGates x gs []))) := by
  induction xs with
  | nil =>
      intro gs w hw hgs
      exact ⟨by simp only [List.foldl_nil, List.length_nil, Nat.mul_zero, Nat.add_zero],
        hw, hgs, fun _ => rfl⟩
  | cons a xs ih =>
      intro gs w hw hgs
      dsimp only [List.foldl_cons, xorGateStep]
      let k := gs.length
      let g0 : InterpGate m := .not w
      let g1 : InterpGate m := .and w (.lit a false)
      let g2 : InterpGate m := .and (.gate k) (.lit a true)
      let g3 : InterpGate m := .or (.gate (k + 1)) (.gate (k + 2))
      let gs' := gs ++ [g0, g1, g2, g3]
      have hgs4 : gs' = (((gs ++ [g0]) ++ [g1]) ++ [g2]) ++ [g3] := by
        simp only [gs', List.append_assoc, List.cons_append, List.nil_append]
      have hlen0 : (gs ++ [g0]).length = k + 1 := by
        simp only [k, List.length_append, List.length_cons, List.length_nil]
      have hlen1 : ((gs ++ [g0]) ++ [g1]).length = k + 2 := by
        simp only [k, List.length_append, List.length_cons, List.length_nil]
      have hlen2 : (((gs ++ [g0]) ++ [g1]) ++ [g2]).length = k + 3 := by
        simp only [k, List.length_append, List.length_cons, List.length_nil]
      have hlen' : gs'.length = k + 4 := by
        simp only [gs', k, List.length_append, List.length_cons, List.length_nil]
      have hwf' : ∀ (i : Nat) (hi : i < gs'.length), gs'[i].valid i = true := by
        have h1 := append1_interp_valid (g := g0) hgs hw
        have h2 := append1_interp_valid (g := g1) h1 (by
          rw [hlen0]; simp only [g1, InterpGate.valid, InterpWire.valid, Bool.and_true]
          exact InterpWire.valid_mono (Nat.le_succ _) hw)
        have h3 := append1_interp_valid (g := g2) h2 (by
          rw [hlen1]; simp only [g2, InterpGate.valid, InterpWire.valid, Bool.and_true]
          exact decide_eq_true (by omega))
        have h4 := append1_interp_valid (g := g3) h3 (by
          rw [hlen2]; simp only [g3, InterpGate.valid, InterpWire.valid, Bool.and_eq_true]
          exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩)
        simpa only [← hgs4] using h4
      have hw' : (@InterpWire.gate m (k + 3)).valid gs'.length = true := by
        simp only [InterpWire.valid, hlen']
        exact decide_eq_true (by omega)
      have hev_step : ∀ x : Assignment m,
          (@InterpWire.gate m (k + 3)).eval x (evalInterpGates x gs' []) =
            xor (w.eval x (evalInterpGates x gs [])) (x a) := by
        intro x
        have hv0 : (@InterpWire.gate m k).eval x (evalInterpGates x (gs ++ [g0]) []) =
            !(w.eval x (evalInterpGates x gs [])) := by
          dsimp only [InterpWire.eval, k]; rw [evalInterpGates_snoc_getD]; rfl
        have hv1 : (@InterpWire.gate m (k + 1)).eval x
            (evalInterpGates x ((gs ++ [g0]) ++ [g1]) []) =
            (w.eval x (evalInterpGates x gs []) && (x a == false)) := by
          dsimp only [InterpWire.eval]; rw [← hlen0, evalInterpGates_snoc_getD]
          dsimp only [g1, InterpGate.eval]; rw [InterpWire.eval_append x gs [g0] hw]; rfl
        have hv2 : (@InterpWire.gate m (k + 2)).eval x
            (evalInterpGates x (((gs ++ [g0]) ++ [g1]) ++ [g2]) []) =
            (!(w.eval x (evalInterpGates x gs [])) && (x a == true)) := by
          dsimp only [InterpWire.eval]; rw [← hlen1, evalInterpGates_snoc_getD]
          dsimp only [g2, InterpGate.eval]
          have hgk : (@InterpWire.gate m k).valid (gs ++ [g0]).length = true := by
            simp only [InterpWire.valid, hlen0]; exact decide_eq_true (by omega)
          rw [InterpWire.eval_append x (gs ++ [g0]) [g1] hgk, hv0]; rfl
        change (evalInterpGates x gs' []).getD (k + 3) false =
          xor (w.eval x (evalInterpGates x gs [])) (x a)
        rw [hgs4, ← hlen2, evalInterpGates_snoc_getD]
        dsimp only [g3, InterpGate.eval]
        have hgk1 : (@InterpWire.gate m (k + 1)).valid ((gs ++ [g0]) ++ [g1]).length = true := by
          simp only [InterpWire.valid, hlen1]; exact decide_eq_true (by omega)
        rw [InterpWire.eval_append x ((gs ++ [g0]) ++ [g1]) [g2] hgk1, hv1, hv2]
        cases w.eval x (evalInterpGates x gs []) <;> cases x a <;> rfl
      obtain ⟨r_len, r_val, r_wf, r_ev⟩ := ih gs' (.gate (k + 3)) hw' hwf'
      refine ⟨?_, r_val, r_wf, fun x => by rw [r_ev x, hev_step x]⟩
      rw [r_len, hlen', List.length_cons]
      dsimp only [k]
      omega

/-- `parityInterpCircuit m` is well-formed, has size `4 * m`, and computes `parityFn m`. -/
theorem parityInterpCircuit_spec (m : Nat) :
    (parityInterpCircuit m).WellFormed ∧
    (parityInterpCircuit m).size = 4 * m ∧
    ∀ x : Assignment m, (parityInterpCircuit m).eval x = parityFn m x := by
  have h := parityInterp_fold_inv (List.finRange m) [] (.const false) rfl
    (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
  obtain ⟨hlen, hval, hwf, hev⟩ := h
  refine ⟨⟨hval, hwf⟩, ?_, fun x => hev x⟩
  dsimp only [parityInterpCircuit, InterpCircuit.size]
  rw [hlen, List.length_nil, Nat.zero_add, List.length_finRange]

private theorem flipBit_inv {m : Nat} (i : Fin m) (x : Assignment m) :
    Function.update (Function.update x i (!x i)) i (!(Function.update x i (!x i) i)) = x := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [Function.update]
  · simp [Function.update, hj]

private theorem card_eq_of_invol {α : Type*} [DecidableEq α] {f : α → α} {A B : Finset α}
    (hinv : ∀ x, f (f x) = x) (hAB : ∀ x ∈ A, f x ∈ B) (hBA : ∀ y ∈ B, f y ∈ A) :
    A.card = B.card := by
  have himg : A.image f = B := by
    ext y; simp only [Finset.mem_image]
    exact ⟨fun ⟨x, hx, heq⟩ => heq ▸ hAB x hx, fun hy => ⟨f y, hBA y hy, hinv y⟩⟩
  have hinj : Set.InjOn f (A : Set α) := fun x _ y _ h => by rw [← hinv x, ← hinv y, h]
  rw [← himg, Finset.card_image_of_injOn hinj]

/-- **Monotone Inapproximability of `PARITY` (`≥ 1/4` Error Density):**
For every `m ≥ 2` and every monotone Boolean function `g : Assignment m → Bool`,
`g` disagrees with `parityFn m` on at least `2 ^ (m - 2)` inputs. -/
theorem monotone_parity_inapprox {m : Nat} (hm : 2 ≤ m)
    (g : Assignment m → Bool)
    (hmono : ∀ x y : Assignment m, (∀ i : Fin m, x i = true → y i = true) →
      g x = true → g y = true) :
    2 ^ (m - 2) ≤ (Finset.univ.filter (fun x : Assignment m => g x ≠ parityFn m x)).card := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h; have hval := congrArg Fin.val h; dsimp only [i0, i1] at hval; omega
  let flip0 : Assignment m → Assignment m := fun x => Function.update x i0 (!x i0)
  let flip1 : Assignment m → Assignment m := fun x => Function.update x i1 (!x i1)
  let Z := (Finset.univ : Finset (Assignment m)).filter (fun x => x i0 = false)
  let Z' := (Finset.univ : Finset (Assignment m)).filter (fun x => x i0 = true)
  have hZeq : Z.card = Z'.card := card_eq_of_invol (f := flip0) (flipBit_inv i0)
    (fun x hx => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp [flip0, Function.update, (Finset.mem_filter.mp hx).2]⟩)
    (fun y hy => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp [flip0, Function.update, (Finset.mem_filter.mp hy).2]⟩)
  have hZsum : Z.card + Z'.card = 2 ^ m := by
    have hnot : Z' = (Finset.univ : Finset (Assignment m)).filter (fun x => ¬ (x i0 = false)) := by
      ext x; simp [Z']
    rw [hnot, Finset.card_filter_add_card_filter_not, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hZcard : Z.card = 2 ^ (m - 1) := by
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm1, Nat.pow_succ']
    omega
  let A := Z.filter (fun x => parityFn m x = true)
  let B := Z.filter (fun x => parityFn m x = false)
  have hAeq : A.card = B.card := card_eq_of_invol (f := flip1) (flipBit_inv i1)
    (fun x hx => by
      have ⟨hxZ, hpx⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp [flip1, Function.update, h01, (Finset.mem_filter.mp hxZ).2]
      · rw [parityFn_update_not x i1, hpx]; rfl)
    (fun y hy => by
      have ⟨hyZ, hpy⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simp [flip1, Function.update, h01, (Finset.mem_filter.mp hyZ).2]
      · rw [parityFn_update_not y i1, hpy]; rfl)
  have hAsum : A.card + B.card = Z.card := by
    have hnot : B = Z.filter (fun x => ¬ (parityFn m x = true)) := by ext x; simp [B]
    rw [hnot, Finset.card_filter_add_card_filter_not]
  have hAcard : A.card = 2 ^ (m - 2) := by
    have hpow : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
      have hm2 : m - 1 = (m - 2) + 1 := by omega
      conv_lhs => rw [hm2, Nat.pow_succ']
    omega
  let pickErr : Assignment m → Assignment m := fun x => if g x = true then flip0 x else x
  let Err := (Finset.univ : Finset (Assignment m)).filter (fun x => g x ≠ parityFn m x)
  have hmaps : A.image pickErr ⊆ Err := by
    intro y hy
    obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hy
    have ⟨hxZ, hpx⟩ := Finset.mem_filter.mp hxA
    have hx0 : x i0 = false := (Finset.mem_filter.mp hxZ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [pickErr]
    cases hgx : g x with
    | true =>
        simp only [↓reduceIte]
        have hle : ∀ i : Fin m, x i = true → flip0 x i = true := by
          intro i hi
          by_cases hi0 : i = i0
          · subst hi0; rw [hx0] at hi; cases hi
          · simp [flip0, Function.update, hi0, hi]
        have hgf := hmono x (flip0 x) hle hgx
        rw [hgf, parityFn_update_not x i0, hpx]; decide
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [hgx, hpx]; decide
  have hinj : Set.InjOn pickErr (A : Set (Assignment m)) := by
    intro x hxA y hyA heq
    have hx0 : x i0 = false := (Finset.mem_filter.mp (Finset.mem_filter.mp hxA).1).2
    have hy0 : y i0 = false := (Finset.mem_filter.mp (Finset.mem_filter.mp hyA).1).2
    dsimp only [pickErr] at heq
    cases hgx : g x <;> cases hgy : g y <;>
      simp only [hgx, hgy, Bool.false_eq_true, ↓reduceIte] at heq
    · exact heq
    · have h := congrFun heq i0; simp [flip0, Function.update, hx0, hy0] at h
    · have h := congrFun heq i0; simp [flip0, Function.update, hx0, hy0] at h
    · rw [← flipBit_inv i0 x, ← flipBit_inv i0 y]; exact congrArg flip0 heq
  calc
    2 ^ (m - 2) = A.card := hAcard.symm
    _ = (A.image pickErr).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Err.card := Finset.card_le_card hmaps

/-- **Monotone-vs-General Barrier (`PARITY`):**
`parityFn m` (`m ≥ 2`) is computed by an explicit well-formed general `InterpCircuit m`
of linear size `4 * m`, yet every `MonotoneCircuit m` (of arbitrary size!) disagrees with
`parityFn m` on at least `2 ^ (m - 2)` inputs. -/
theorem parity_linear_interp_vs_monotone_inapprox {m : Nat} (hm : 2 ≤ m) :
    ((parityInterpCircuit m).WellFormed ∧
     (parityInterpCircuit m).size = 4 * m ∧
     ∀ x : Assignment m, (parityInterpCircuit m).eval x = parityFn m x) ∧
    (∀ C : MonotoneCircuit m,
      2 ^ (m - 2) ≤ (Finset.univ.filter (fun x : Assignment m => C.eval x ≠ parityFn m x)).card) :=
  ⟨parityInterpCircuit_spec m, fun C => monotone_parity_inapprox hm C.eval (fun _ _ => C.eval_monotone)⟩

/-- **Approximator-Closure Breakdown Under Negation:**
Whenever `g : Assignment m → Bool` increases from `false` to `true` across a comparable pair
`x ≤ y`, no `MonotoneCircuit m` agrees with `fun z => !g z` on both `x` and `y`. In particular,
a single negation gate breaks the monotonicity invariant required by Razborov–Alon–Boppana
approximator families (`approxClique`). -/
theorem approximator_cannot_close_under_negation {m : Nat}
    {g : Assignment m → Bool} {x y : Assignment m}
    (hxy : ∀ i : Fin m, x i = true → y i = true)
    (hgx : g x = false) (hgy : g y = true) (C : MonotoneCircuit m) :
    C.eval x ≠ !g x ∨ C.eval y ≠ !g y := by
  by_cases hCx : C.eval x = true
  · right
    have hCy := C.eval_monotone hxy hCx
    rw [hCy, hgy]
    decide
  · left
    rw [hgx]
    intro heq
    exact hCx heq

/-- Specific instance of approximator breakdown on `CLIQUE`: for any `k`-clique `S` (`1 ≤ k`),
no Alon–Boppana approximator family `A` agrees with the negation of `hasClique` on both the
empty vertex set `∅` and `S`. -/
theorem clique_approximator_cannot_negate {n : Nat} (A : Finset (Finset (Fin n)))
    (S : Finset (Fin n)) :
    approxClique A ∅ = false ∨ approxClique A S = true := by
  cases h0 : approxClique A ∅ with
  | false => exact Or.inl rfl
  | true =>
      right
      obtain ⟨X, hXA, hX0⟩ := of_decide_eq_true h0
      exact decide_eq_true ⟨X, hXA, Finset.Subset.trans hX0 (Finset.empty_subset S)⟩

/-- **Combined Synthesis of Monotone Circuit Complexity, Karchmer–Wigderson Depth,
`DAGRes` Feasible Interpolation, and the Monotone-vs-General Barrier:**
Packages (1) the constructive Erdős–Rado Sunflower Lemma, (2) the `2 ^ Ω(n ^ (1/8))`
Razborov–Alon–Boppana monotone lower bound for `CLIQUE`, (3) the Karchmer–Wigderson
monotone depth equivalence and `Ω(n ^ (1/8))` communication lower bound for `CLIQUE`,
(4) the `2 ^ Ω(n ^ (1/8))` `DAGRes` refutation lower bound for `cliqueColoringSplitCNF`,
and (5) the linear-general vs. `1/4`-monotone-inapproximable `PARITY` barrier. -/
theorem monotone_kw_razborov_barrier_synthesis :
    (∀ (α : Type) [DecidableEq α] (ℓ p : Nat), 1 ≤ p →
      ∀ F : Finset (Finset α), (∀ A ∈ F, A.card ≤ ℓ) →
        ℓ.factorial * (p - 1) ^ ℓ < F.card →
        ∃ S ⊆ F, ∃ core : Finset α, S.card = p ∧ IsSunflower S core) ∧
    (∀ t n : Nat, 2 ≤ t → 256 * t ^ 8 ≤ n →
      ∀ C : MonotoneCircuit (n * n), ComputesClique n (t ^ 2 + 1) C → 2 ^ t ≤ C.size) ∧
    (∀ (n : Nat) (_ : 0 < n) (f : Assignment n → Bool) (d : Nat),
      (∃ π : KWProtocol n, π.depth ≤ d ∧ π.SolvesMonoKW f) ↔
      (∃ φ : MonoFormula n, φ.depth ≤ d ∧ ∀ x, φ.eval x = f x)) ∧
    (∀ t n : Nat, 2 ≤ t → 256 * t ^ 8 ≤ n →
      ∀ π : DAGResProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF,
        2 ^ (t - 1) ≤ π.size) ∧
    (∀ m : Nat, 2 ≤ m →
      (parityInterpCircuit m).size = 4 * m ∧
      (∀ x, (parityInterpCircuit m).eval x = parityFn m x) ∧
      ∀ C : MonotoneCircuit m,
        2 ^ (m - 2) ≤ (Finset.univ.filter (fun x => C.eval x ≠ parityFn m x)).card) :=
  ⟨fun _ _ ℓ p hp => erdos_rado_sunflower ℓ p hp,
   fun _ _ ht hn _ hC => razborov_alon_boppana_clique_lower_bound ht hn hC,
   fun _ hn f d => kw_monotone_depth_iff hn f d,
   fun _ _ ht hn π => (dagRes_cliqueColoring_exp_lower_bound ht hn π).2,
   fun _ hm =>
     let h := parity_linear_interp_vs_monotone_inapprox hm
     ⟨h.1.2.1, h.1.2.2, h.2⟩⟩

end PNP.MonotoneKWAndRazborovBarrier



