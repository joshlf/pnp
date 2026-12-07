/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.AMORelWPHPSwitchingLemma
import PNP.QuasiPolyAC0FregeAndResPolylogWPHP
import PNP.ResKSwitchingAndSeparations

/-!
# Relativized Weak Pigeonhole `Res(k)` Refutation Lower Bounds & Phase Separations

This module establishes unconditional refutation lower bounds and proof-complexity phase
separations for the relativized weak pigeonhole principle `relWPHPCNF m r n` ("`m` pigeons map
injectively into `r` resting places, every occupied resting place is active, and active resting
places map injectively into `n` holes") in `Res(k)` (DNF resolution):

1. **Section 1 (AMO Partial-Matching Shallow-Decision-Tree Adversary):**
   - Defines deterministic partial evaluation `dtEvalPartial` and queried-variable trace
     `dtPathVars` for binary decision trees `ResKDT N`, together with computable, choice-free
     single-query extension (`amoDecideVar`, `amoWalkDT`) and path-support pruning (`amoPrune`)
     over structured AMO partial-matching restrictions (`AMOStructure m r n`).
   - Proves `amo_shallow_dt_refutation_lb`: for **all** `m, r, n, k, h : Nat` (including large
     pigeon counts `m = n * n`, `m = 2 ^ n`, and unbounded conjunction width `k`) and **every**
     base `AMORestriction m r n` `B`, if every line of a refutation
     `π : ResKProof k (relWPHPCNF m r n)` is computed under `B.1.toRes` by a `ResKDT` of height
     at most `h`, then `min n r < B.1.size + 2 * h + 1`.
   - Proves the empty-base specialization `amo_shallow_dt_refutation_lb_empty`:
     `min n r ≤ 2 * h`.

2. **Section 2 (Unconditional Exponential `Res(k)` Lower Bounds on `relWPHPCNF`):**
   - **Growing conjunction width `k = Ω(√(log n / log log n))` (`amo_relWPHP_resK_growing_k_exp_lb`):**
     For every `n ≥ 2 ^ 20`, every resting universe `r ≥ 2 * n` (explicitly instantiated at
     `r = n * n` and `r = 2 ^ n`), and every `k` satisfying
     `64 * (max k 1) ^ 2 * ceilLog2 (ceilLog2 n) ≤ ceilLog2 n`, every `Res(k)` refutation
     `π : ResKProof k (relWPHPCNF (2 * n) r n)` satisfies `2 ^ (natRoot 4 n) < π.symbolSize`.
     This is proved directly from `amo_resK_to_narrow_dagRes`, the closed-form height bound
     `amoHeightBound_le`, and `wphp_goodHole_dagRes_width_lower_bound`.
   - **Constant conjunction width `k` across all `n < m ≤ 2 * n` (`amo_relWPHP_resK_const_k_exp_lb`,
     `amo_relWPHP_resK_super_quasipoly`):**
     For every fixed `k : Nat`, every `n + 1 ≤ m ≤ 2 * n`, and every `r ≥ m`, every `Res(k)`
     refutation of `relWPHPCNF m r n` exceeds `2 ^ (natRoot 2 n) / (2 * max n 2 + 2)` and beats
     every quasipolynomial `C * 2 ^ ((ceilLog2 n + 2) ^ deg)` for sufficiently large `n`.
   - **Unbounded conjunction width `k : Nat` on strict relativized PHP
     (`amo_strictRelWPHP_resK_all_k_exp_lb`, `amo_strictRelWPHP_resK_all_k_beats_quasipoly`):**
     For **every** `k : Nat` (including `k = ceilLog2 n + 2` and `k = (ceilLog2 n + 2) ^ 2`),
     every `n ≥ (2 ^ 17) ^ 125`, and every `r ≥ n + 1` (including `r = n * n`), every `Res(k)`
     refutation of `relWPHPCNF (n + 1) r n` satisfies
     `2 ^ (natRoot 125 n / 8) ≤ (2 * max n 2 + 2) * π.symbolSize`, unconditionally exceeding
     the quasipolynomial `Res(log n)`, `Res(polylog n)`, and `AC⁰`-Frege upper bounds for
     unrelativized `WPHP`.

3. **Section 3 (Relativized vs. Unrelativized `WPHP` Phase Separations):**
   - `relWPHP_vs_unrelWPHP_resK_separation` and `relWPHP_strict_vs_unrelWPHP_resPolylog_separation`
     contrast the quasi-polynomial `Res(log n)` / `Res(polylog n)` / `AC⁰`-Frege refutations of
     unrelativized `wphpSurplusCNF (n * n) n` and `wphpSurplusCNF (2 * n) n` (from
     `QuasiPolyAC0FregeAndResPolylogWPHP`) with the exponential `Res(k)` lower bounds on
     `relWPHPCNF`.

**Scope Note:** This formalization does *not* claim Atserias–Müller–Oliva's unbounded-width
`2 ^ ((log n) ^ (3/2 - ε))` lower bound for `Res(log n)` on `relWPHPCNF (2 * n) (n * n) n`, nor an
unconditional `Res(k)` size lower bound for `relWPHPCNF (n * n) r n` (`m = n²` pigeons). For
arbitrary `m` (including `m = n²` and `m = 2 ^ n`) and unbounded `k`, Section 1 proves the
unconditional AMO shallow-decision-tree adversary (`amo_shallow_dt_refutation_lb`), while Section 2
proves unconditional exponential `Res(k)` size lower bounds for `m = 2n` with growing
`k = Ω(√(log n / log log n))` and arbitrary `r ≥ 2n`, for all `n < m ≤ 2n` with fixed `k`, and for
`m = n + 1` with all `k : Nat`.
-/

namespace PNP.AMORelWPHPDNFRefutationLB

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ParisWilkieAC0FregeIndependence
open PNP.DAGResolutionWidthSize
open PNP.ResKCoreAndHierarchy
open PNP.ResKSwitchingCore
open PNP.ResKSwitchingAndSeparations
open PNP.BussPudlakLiarGame
open PNP.AC0FregePHPLowerBound
open PNP.WeakPigeonholeComposition
open PNP.KrajicekResKWPHPExpanderCore
open PNP.KrajicekResKWPHPLowerBound
open PNP.KrajicekResKWPHPSwitchCore
open PNP.QuasiPolyAC0FregeAndResPolylogWPHP
open PNP.RelativizedWPHPResting
open PNP.AMORelWPHPSwitching

/-! ## Section 1: AMO Partial-Matching Shallow-Decision-Tree Adversary -/

/-- Deterministic partial evaluation of a binary decision tree `ResKDT N` under `ρ : PartialRes N`.
Returns `some b` when every queried variable along the root-to-leaf path is fixed by `ρ`, and
`none` as soon as an unfixed variable is reached. -/
def dtEvalPartial {N : Nat} : ResKDT N → PartialRes N → Option Bool
  | .leaf b, _ => some b
  | .branch v lo hi, ρ =>
      match ρ v with
      | none => none
      | some false => dtEvalPartial lo ρ
      | some true => dtEvalPartial hi ρ

/-- List of variables queried along the prefix of `T` determined by `ρ : PartialRes N`. -/
def dtPathVars {N : Nat} : ResKDT N → PartialRes N → List (Fin N)
  | .leaf _, _ => []
  | .branch v lo hi, ρ =>
      match ρ v with
      | none => []
      | some false => v :: dtPathVars lo ρ
      | some true => v :: dtPathVars hi ρ

/-- The number of variables queried by `dtPathVars` never exceeds `T.height`. -/
theorem dtPathVars_length_le {N : Nat} :
    ∀ (T : ResKDT N) (ρ : PartialRes N), (dtPathVars T ρ).length ≤ T.height
  | .leaf _, _ => Nat.le_refl 0
  | .branch v lo hi, ρ => by
      dsimp only [dtPathVars, ResKDT.height]
      cases ρ v with
      | none => exact Nat.zero_le _
      | some b =>
          cases b with
          | false =>
              have ih := dtPathVars_length_le lo ρ
              simp only [List.length_cons]
              omega
          | true =>
              have ih := dtPathVars_length_le hi ρ
              simp only [List.length_cons]
              omega

/-- Every variable listed in `dtPathVars T ρ` is fixed (`≠ none`) by `ρ`. -/
theorem dtPathVars_mem_isSome {N : Nat} :
    ∀ (T : ResKDT N) (ρ : PartialRes N) {v : Fin N},
      v ∈ dtPathVars T ρ → ∃ b : Bool, ρ v = some b
  | .leaf _, _, _, h => by cases h
  | .branch u lo hi, ρ, v, h => by
      dsimp only [dtPathVars] at h
      cases hru : ρ u with
      | none => rw [hru] at h; cases h
      | some b =>
          rw [hru] at h
          cases b with
          | false =>
              rcases List.mem_cons.mp h with rfl | hrest
              · exact ⟨false, hru⟩
              · exact dtPathVars_mem_isSome lo ρ hrest
          | true =>
              rcases List.mem_cons.mp h with rfl | hrest
              · exact ⟨true, hru⟩
              · exact dtPathVars_mem_isSome hi ρ hrest

/-- Monotonicity of `dtEvalPartial` under pointwise extension of partial restrictions. -/
theorem dtEvalPartial_mono {N : Nat} {ρ₁ ρ₂ : PartialRes N}
    (hmono : ∀ v b, ρ₁ v = some b → ρ₂ v = some b) :
    ∀ (T : ResKDT N) {b : Bool}, dtEvalPartial T ρ₁ = some b → dtEvalPartial T ρ₂ = some b
  | .leaf b₀, _, h => h
  | .branch v lo hi, b, h => by
      dsimp only [dtEvalPartial] at h ⊢
      cases hr : ρ₁ v with
      | none => rw [hr] at h; cases h
      | some bv =>
          rw [hr] at h
          rw [hmono v bv hr]
          cases bv with
          | false => exact dtEvalPartial_mono hmono lo h
          | true => exact dtEvalPartial_mono hmono hi h

/-- If `ρ'` agrees with `ρ` on every variable in `dtPathVars T ρ`, then `dtEvalPartial T ρ'`
reaches the same leaf as `dtEvalPartial T ρ`. -/
theorem dtEvalPartial_agree_on_path {N : Nat} {ρ ρ' : PartialRes N} :
    ∀ (T : ResKDT N) {b : Bool},
      dtEvalPartial T ρ = some b →
      (∀ v ∈ dtPathVars T ρ, ρ' v = ρ v) →
      dtEvalPartial T ρ' = some b
  | .leaf b₀, _, h, _ => h
  | .branch u lo hi, b, h, hag => by
      dsimp only [dtEvalPartial] at h ⊢
      cases hru : ρ u with
      | none => rw [hru] at h; cases h
      | some bu =>
          rw [hru] at h
          have hmem_u : u ∈ dtPathVars (.branch u lo hi) ρ := by
            dsimp only [dtPathVars]; rw [hru]; cases bu <;> exact List.mem_cons_self
          have hru' : ρ' u = some bu := by rw [hag u hmem_u, hru]
          rw [hru']
          cases bu with
          | false =>
              refine dtEvalPartial_agree_on_path lo h fun v hv => hag v ?_
              dsimp only [dtPathVars]; rw [hru]; exact List.mem_cons_of_mem u hv
          | true =>
              refine dtEvalPartial_agree_on_path hi h fun v hv => hag v ?_
              dsimp only [dtPathVars]; rw [hru]; exact List.mem_cons_of_mem u hv

/-- Soundness of `dtEvalPartial`: when `dtEvalPartial T ρ = some b`, `T` evaluates to `b` on
`patchAssign ρ a` for every total assignment `a : Assignment N`. -/
theorem dtEvalPartial_eval {N : Nat} :
    ∀ (T : ResKDT N) (ρ : PartialRes N) {b : Bool},
      dtEvalPartial T ρ = some b →
      ∀ a : Assignment N, T.eval (patchAssign ρ a) = b
  | .leaf b₀, _, _, h, _ => Option.some.inj h
  | .branch u lo hi, ρ, b, h, a => by
      dsimp only [dtEvalPartial] at h
      dsimp only [ResKDT.eval]
      cases hru : ρ u with
      | none => rw [hru] at h; cases h
      | some bu =>
          rw [hru] at h
          have hpu : patchAssign ρ a u = bu := by
            dsimp only [patchAssign]; rw [hru]; rfl
          rw [hpu]
          cases bu with
          | false => exact dtEvalPartial_eval lo ρ h a
          | true => exact dtEvalPartial_eval hi ρ h a

private theorem filter_length_update_le {α : Type} [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (x₀ : α) (p q : α → Bool)
    (hdiff : ∀ x, x ≠ x₀ → q x = p x) :
    (l.filter q).length ≤ (l.filter p).length + 1 := by
  induction l with
  | nil => exact Nat.zero_le 1
  | cons x xs ih =>
      have ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      by_cases hxeq : x = x₀
      · subst hxeq
        have hfeq : xs.filter q = xs.filter p := by
          refine List.filter_congr fun y hy => ?_
          exact hdiff y fun heq => hx_not (heq ▸ hy)
        dsimp only [List.filter]
        rw [hfeq]
        cases q x <;> cases p x <;> (simp; try omega)
      · have hih := ih hxs_nd
        dsimp only [List.filter]
        rw [hdiff x hxeq]
        cases p x <;> (simp; try omega)

/-- Declare an undecided resting place `j` inactive (`slot j := some none`). -/
def amoSetInactive {m r n : Nat} (S : AMOStructure m r n) (j : Fin r) : AMOStructure m r n :=
  { pig := S.pig, slot := fun j' => if j' = j then some none else S.slot j' }

/-- Declare an undecided resting place `j` active with unoccupied hole `k`. -/
def amoSetActive {m r n : Nat} (S : AMOStructure m r n) (j : Fin r) (k : Fin n) :
    AMOStructure m r n :=
  { pig := S.pig, slot := fun j' => if j' = j then some (some k) else S.slot j' }

/-- Assign an undecided pigeon `i` to an unoccupied active resting place `j`. -/
def amoSetPig {m r n : Nat} (S : AMOStructure m r n) (i : Fin m) (j : Fin r) :
    AMOStructure m r n :=
  { pig := fun i' => if i' = i then some j else S.pig i', slot := S.slot }

private theorem amoSetInactive_props {m r n : Nat} {S : AMOStructure m r n}
    (hG : S.Good) {j : Fin r} (hj : S.slot j = none) :
    (amoSetInactive S j).Good ∧ S.Le (amoSetInactive S j) ∧
    (amoSetInactive S j).size ≤ S.size + 1 := by
  refine ⟨⟨?_, hG.2.1, ?_⟩, ⟨fun _ _ h => h, ?_⟩, ?_⟩
  · intro i j' hp
    have ⟨k, hk⟩ := hG.1 i j' hp
    have hne : j' ≠ j := fun heq => by subst heq; rw [hj] at hk; cases hk
    exact ⟨k, by dsimp only [amoSetInactive]; simp [hne, hk]⟩
  · intro j₁ j₂ k h1 h2
    dsimp only [amoSetInactive] at h1 h2
    by_cases he1 : j₁ = j
    · simp [he1] at h1
    · by_cases he2 : j₂ = j
      · simp [he2] at h2
      · simp [he1] at h1; simp [he2] at h2; exact hG.2.2 j₁ j₂ k h1 h2
  · intro j' o ho
    dsimp only [amoSetInactive]
    by_cases he : j' = j
    · subst he; rw [hj] at ho; cases ho
    · simp [he, ho]
  · dsimp only [AMOStructure.size, AMOStructure.decidedPigs, AMOStructure.decidedSlots,
      amoSetInactive]
    have hle := filter_length_update_le (List.finRange r) (List.nodup_finRange r) j
      (fun j' => (S.slot j').isSome)
      (fun j' => (if j' = j then some none else S.slot j').isSome)
      (fun j' hne => by simp [hne])
    omega

private theorem amoSetActive_props {m r n : Nat} {S : AMOStructure m r n}
    (hG : S.Good) {j : Fin r} {k : Fin n} (hj : S.slot j = none)
    (hk : ∀ j' : Fin r, S.slot j' ≠ some (some k)) :
    (amoSetActive S j k).Good ∧ S.Le (amoSetActive S j k) ∧
    (amoSetActive S j k).size ≤ S.size + 1 := by
  refine ⟨⟨?_, hG.2.1, ?_⟩, ⟨fun _ _ h => h, ?_⟩, ?_⟩
  · intro i j' hp
    have ⟨k', hk'⟩ := hG.1 i j' hp
    have hne : j' ≠ j := fun heq => by subst heq; rw [hj] at hk'; cases hk'
    exact ⟨k', by dsimp only [amoSetActive]; simp [hne, hk']⟩
  · intro j₁ j₂ k' h1 h2
    dsimp only [amoSetActive] at h1 h2
    by_cases he1 : j₁ = j
    · subst he1
      simp at h1; subst h1
      by_cases he2 : j₂ = j₁
      · exact he2.symm
      · simp [he2] at h2; exact absurd h2 (hk j₂)
    · by_cases he2 : j₂ = j
      · subst he2
        simp at h2; subst h2
        simp [he1] at h1; exact absurd h1 (hk j₁)
      · simp [he1] at h1; simp [he2] at h2; exact hG.2.2 j₁ j₂ k' h1 h2
  · intro j' o ho
    dsimp only [amoSetActive]
    by_cases he : j' = j
    · subst he; rw [hj] at ho; cases ho
    · simp [he, ho]
  · dsimp only [AMOStructure.size, AMOStructure.decidedPigs, AMOStructure.decidedSlots,
      amoSetActive]
    have hle := filter_length_update_le (List.finRange r) (List.nodup_finRange r) j
      (fun j' => (S.slot j').isSome)
      (fun j' => (if j' = j then some (some k) else S.slot j').isSome)
      (fun j' hne => by simp [hne])
    omega

private theorem amoSetPig_props {m r n : Nat} {S : AMOStructure m r n}
    (hG : S.Good) {i : Fin m} {j : Fin r}
    (hi : S.pig i = none) (hfree_j : ∀ i' : Fin m, S.pig i' ≠ some j)
    (hact : ∃ k : Fin n, S.slot j = some (some k)) :
    (amoSetPig S i j).Good ∧ S.Le (amoSetPig S i j) ∧
    (amoSetPig S i j).size ≤ S.size + 1 := by
  refine ⟨⟨?_, ?_, hG.2.2⟩, ⟨?_, fun _ _ h => h⟩, ?_⟩
  · intro i' j' hp
    dsimp only [amoSetPig] at hp ⊢
    by_cases he : i' = i
    · simp [he] at hp; subst hp; exact hact
    · simp [he] at hp; exact hG.1 i' j' hp
  · intro i₁ i₂ j' h1 h2
    dsimp only [amoSetPig] at h1 h2
    by_cases he1 : i₁ = i
    · subst he1
      simp at h1; subst h1
      by_cases he2 : i₂ = i₁
      · exact he2.symm
      · simp [he2] at h2; exact absurd h2 (hfree_j i₂)
    · by_cases he2 : i₂ = i
      · subst he2
        simp at h2; subst h2
        simp [he1] at h1; exact absurd h1 (hfree_j i₁)
      · simp [he1] at h1; simp [he2] at h2; exact hG.2.1 i₁ i₂ j' h1 h2
  · intro i' j' hp
    dsimp only [amoSetPig]
    by_cases he : i' = i
    · subst he; rw [hi] at hp; cases hp
    · simp [he, hp]
  · dsimp only [AMOStructure.size, AMOStructure.decidedPigs, AMOStructure.decidedSlots,
      amoSetPig]
    have hle := filter_length_update_le (List.finRange m) (List.nodup_finRange m) i
      (fun i' => (S.pig i').isSome)
      (fun i' => (if i' = i then some j else S.pig i').isSome)
      (fun i' hne => by simp [hne])
    omega

/-- Extend a good `AMOStructure m r n` by at most `+1` decided entity to decide a single
propositional variable `v : Fin (relVarCount m r n)`. -/
def amoDecideVar {m r n : Nat} (S : AMOStructure m r n) (v : Fin (relVarCount m r n)) :
    AMOStructure m r n :=
  match S.toRes v with
  | some _ => S
  | none =>
      match relDecode v with
      | .pig i j =>
          match S.slot j with
          | none => amoSetInactive S j
          | some (some _) => amoSetPig S i j
          | some none => S
      | .act j => amoSetInactive S j
      | .hole j _ => amoSetInactive S j

/-- Single-query extension preserves goodness, extends `S`, adds at most `1` to `S.size`, and
decides `v`. -/
theorem amoDecideVar_props {m r n : Nat} {S : AMOStructure m r n} (hG : S.Good)
    (v : Fin (relVarCount m r n)) :
    (amoDecideVar S v).Good ∧ S.Le (amoDecideVar S v) ∧
    (amoDecideVar S v).size ≤ S.size + 1 ∧
    ∃ b : Bool, (amoDecideVar S v).toRes v = some b := by
  dsimp only [amoDecideVar]
  cases hrv : S.toRes v with
  | some b =>
      exact ⟨hG, AMOStructure.Le.refl S, Nat.le_succ S.size, ⟨b, hrv⟩⟩
  | none =>
      dsimp only [AMOStructure.toRes] at hrv
      cases hdec : relDecode v with
      | pig i j =>
          rw [hdec] at hrv; dsimp only at hrv ⊢
          cases hpi : S.pig i with
          | some j' => rw [hpi] at hrv; cases hrv
          | none =>
              rw [hpi] at hrv; dsimp only at hrv
              by_cases hany : (List.finRange m).any (fun i' => decide (S.pig i' = some j)) = true
              · simp [hany] at hrv
              · have hfree_j : ∀ i' : Fin m, S.pig i' ≠ some j := fun i' heq =>
                  hany (List.any_eq_true.mpr ⟨i', List.mem_finRange i', decide_eq_true heq⟩)
                cases hsj : S.slot j with
                | none =>
                    have ⟨hg', hle', hsz'⟩ := amoSetInactive_props hG hsj
                    refine ⟨hg', hle', hsz', false, ?_⟩
                    dsimp only [AMOStructure.toRes, amoSetInactive]
                    rw [hdec]; dsimp only
                    rw [hpi]
                    simp [hany]
                | some o =>
                    cases o with
                    | none => simp [hany, hsj] at hrv
                    | some k =>
                        have ⟨hg', hle', hsz'⟩ := amoSetPig_props hG hpi hfree_j ⟨k, hsj⟩
                        refine ⟨hg', hle', hsz', true, ?_⟩
                        dsimp only [AMOStructure.toRes, amoSetPig]
                        rw [hdec]; dsimp only
                        simp
      | act j =>
          rw [hdec] at hrv; dsimp only at hrv ⊢
          cases hsj : S.slot j with
          | some o => rw [hsj] at hrv; cases o <;> cases hrv
          | none =>
              have ⟨hg', hle', hsz'⟩ := amoSetInactive_props hG hsj
              refine ⟨hg', hle', hsz', false, ?_⟩
              dsimp only [AMOStructure.toRes, amoSetInactive]
              rw [hdec]; dsimp only
              simp
      | hole j k =>
          rw [hdec] at hrv; dsimp only at hrv ⊢
          cases hsj : S.slot j with
          | some o => rw [hsj] at hrv; cases o <;> cases hrv
          | none =>
              have ⟨hg', hle', hsz'⟩ := amoSetInactive_props hG hsj
              refine ⟨hg', hle', hsz', false, ?_⟩
              dsimp only [AMOStructure.toRes, amoSetInactive]
              rw [hdec]; dsimp only
              simp

/-- Walk a `ResKDT (relVarCount m r n)` from a good `AMOStructure m r n` to a leaf by deciding
each queried variable on the fly. -/
def amoWalkDT {m r n : Nat} :
    ResKDT (relVarCount m r n) → AMOStructure m r n → AMOStructure m r n
  | .leaf _, S => S
  | .branch v lo hi, S =>
      let S₁ := amoDecideVar S v
      match S₁.toRes v with
      | some false => amoWalkDT lo S₁
      | some true => amoWalkDT hi S₁
      | none => S₁

/-- Walking any decision tree `T` from a good structure `S` produces a good extension `S'` with
`S'.size ≤ S.size + T.height` on which `T` evaluates to a leaf. -/
theorem amoWalkDT_props {m r n : Nat} :
    ∀ (T : ResKDT (relVarCount m r n)) {S : AMOStructure m r n}, S.Good →
      (amoWalkDT T S).Good ∧ S.Le (amoWalkDT T S) ∧
      (amoWalkDT T S).size ≤ S.size + T.height ∧
      ∃ b : Bool, dtEvalPartial T (amoWalkDT T S).toRes = some b
  | .leaf b, S, hG =>
      ⟨hG, AMOStructure.Le.refl S, Nat.le_refl S.size, ⟨b, rfl⟩⟩
  | .branch v lo hi, S, hG => by
      dsimp only [amoWalkDT, ResKDT.height]
      have ⟨hG₁, hle₁, hsz₁, bv, hbv⟩ := amoDecideVar_props hG v
      rw [hbv]
      cases bv with
      | false =>
          dsimp only
          have ⟨hG₂, hle₂, hsz₂, b, hb⟩ := amoWalkDT_props lo hG₁
          refine ⟨hG₂, hle₁.trans hle₂, by omega, b, ?_⟩
          dsimp only [dtEvalPartial]
          rw [AMOStructure.toRes_mono hle₂ hG₂ hbv]
          exact hb
      | true =>
          dsimp only
          have ⟨hG₂, hle₂, hsz₂, b, hb⟩ := amoWalkDT_props hi hG₁
          refine ⟨hG₂, hle₁.trans hle₂, by omega, b, ?_⟩
          dsimp only [dtEvalPartial]
          rw [AMOStructure.toRes_mono hle₂ hG₂ hbv]
          exact hb

/-- Copy slot `j`'s decision from `S` into a sub-structure `S₀` (`S₀.Le S`). -/
def amoCopySlot {m r n : Nat} (S₀ S : AMOStructure m r n) (j : Fin r) : AMOStructure m r n :=
  { pig := S₀.pig, slot := fun j' => if j' = j then S.slot j else S₀.slot j' }

private theorem amoCopySlot_props {m r n : Nat} {S₀ S : AMOStructure m r n}
    (hG₀ : S₀.Good) (hG : S.Good) (hle : S₀.Le S) (j : Fin r) :
    (amoCopySlot S₀ S j).Good ∧ S₀.Le (amoCopySlot S₀ S j) ∧ (amoCopySlot S₀ S j).Le S ∧
    (amoCopySlot S₀ S j).size ≤ S₀.size + 1 ∧ (amoCopySlot S₀ S j).slot j = S.slot j := by
  have hle_S : (amoCopySlot S₀ S j).Le S := by
    refine ⟨hle.1, fun j' o ho => ?_⟩
    dsimp only [amoCopySlot] at ho
    by_cases he : j' = j
    · subst he; simp at ho; exact ho
    · simp [he] at ho; exact hle.2 j' o ho
  refine ⟨⟨?_, hG₀.2.1, ?_⟩, ⟨fun _ _ h => h, ?_⟩, hle_S, ?_, by simp [amoCopySlot]⟩
  · intro i j' hp
    have ⟨k, hk⟩ := hG₀.1 i j' hp
    refine ⟨k, ?_⟩
    dsimp only [amoCopySlot]
    by_cases he : j' = j
    · subst he; simp [hle.2 j' (some k) hk]
    · simp [he, hk]
  · intro j₁ j₂ k h1 h2
    exact hG.2.2 j₁ j₂ k (hle_S.2 j₁ (some k) h1) (hle_S.2 j₂ (some k) h2)
  · intro j' o ho
    dsimp only [amoCopySlot]
    by_cases he : j' = j
    · subst he; simp [hle.2 j' o ho]
    · simp [he, ho]
  · dsimp only [AMOStructure.size, AMOStructure.decidedPigs, AMOStructure.decidedSlots,
      amoCopySlot]
    have hle_len := filter_length_update_le (List.finRange r) (List.nodup_finRange r) j
      (fun j' => (S₀.slot j').isSome)
      (fun j' => (if j' = j then S.slot j else S₀.slot j').isSome)
      (fun j' hne => by simp [hne])
    omega

/-- Copy pigeon `i`'s decision (and its active slot) from `S` into a sub-structure `S₀` (`S₀.Le S`). -/
def amoCopyPig {m r n : Nat} (S₀ S : AMOStructure m r n) (i : Fin m) : AMOStructure m r n :=
  match S.pig i with
  | none => S₀
  | some j =>
      let S₁ := amoCopySlot S₀ S j
      { pig := fun i' => if i' = i then some j else S₁.pig i', slot := S₁.slot }

private theorem amoCopyPig_props {m r n : Nat} {S₀ S : AMOStructure m r n}
    (hG₀ : S₀.Good) (hG : S.Good) (hle : S₀.Le S) (i : Fin m) :
    (amoCopyPig S₀ S i).Good ∧ S₀.Le (amoCopyPig S₀ S i) ∧ (amoCopyPig S₀ S i).Le S ∧
    (amoCopyPig S₀ S i).size ≤ S₀.size + 2 ∧ (amoCopyPig S₀ S i).pig i = S.pig i := by
  dsimp only [amoCopyPig]
  cases hpi : S.pig i with
  | none =>
      dsimp only
      have hp0 : S₀.pig i = none := by
        cases h0 : S₀.pig i with
        | none => rfl
        | some j => have := hle.1 i j h0; rw [hpi] at this; cases this
      exact ⟨hG₀, AMOStructure.Le.refl S₀, hle, by omega, hp0⟩
  | some j =>
      dsimp only
      have ⟨hG₁, h01, h1S, hsz₁, hslot₁⟩ := amoCopySlot_props hG₀ hG hle j
      let S₁ := amoCopySlot S₀ S j
      let S₂ : AMOStructure m r n :=
        { pig := fun i' => if i' = i then some j else S₁.pig i', slot := S₁.slot }
      have h2S : S₂.Le S := by
        refine ⟨fun i' j' hp => ?_, h1S.2⟩
        dsimp only [S₂] at hp
        by_cases he : i' = i
        · subst he; simp at hp; subst hp; exact hpi
        · simp [he] at hp; exact h1S.1 i' j' hp
      have hG₂ : S₂.Good := by
        refine ⟨?_, ?_, hG₁.2.2⟩
        · intro i' j' hp
          dsimp only [S₂] at hp ⊢
          by_cases he : i' = i
          · simp [he] at hp; subst hp
            obtain ⟨k, hk⟩ := hG.1 i j hpi
            exact ⟨k, by rw [hslot₁]; exact hk⟩
          · simp [he] at hp; exact hG₁.1 i' j' hp
        · intro i₁ i₂ j' h1 h2
          exact hG.2.1 i₁ i₂ j' (h2S.1 i₁ j' h1) (h2S.1 i₂ j' h2)
      have h02 : S₀.Le S₂ := by
        refine ⟨fun i' j' hp => ?_, h01.2⟩
        dsimp only [S₂]
        by_cases he : i' = i
        · subst he
          have hj' := hle.1 i' j' hp
          rw [hpi] at hj'; cases hj'; simp
        · simp only [he, ite_false]; exact h01.1 i' j' hp
      have hsz₂ : S₂.size ≤ S₁.size + 1 := by
        dsimp only [AMOStructure.size, AMOStructure.decidedPigs, AMOStructure.decidedSlots, S₂]
        have hle_len := filter_length_update_le (List.finRange m) (List.nodup_finRange m) i
          (fun i' => (S₁.pig i').isSome)
          (fun i' => (if i' = i then some j else S₁.pig i').isSome)
          (fun i' hne => by simp [hne])
        omega
      have hsz_tot : S₂.size ≤ S₀.size + 2 := Nat.le_trans hsz₂ (by dsimp only [S₁]; omega)
      exact ⟨hG₂, h02, h2S, hsz_tot, by simp⟩

/-- Copy minimal witnesses from `S` into `S₀` (`S₀.Le S`) to preserve the value of `S.toRes v`,
adding at most `+2` to `S₀.size`. -/
def amoPruneStep {m r n : Nat} (S₀ S : AMOStructure m r n)
    (v : Fin (relVarCount m r n)) : AMOStructure m r n :=
  match relDecode v with
  | .pig i j =>
      match S.pig i with
      | some _ => amoCopyPig S₀ S i
      | none =>
          match (List.finRange m).find? (fun i' => decide (S.pig i' = some j)) with
          | some i' => amoCopyPig S₀ S i'
          | none => amoCopySlot S₀ S j
  | .act j => amoCopySlot S₀ S j
  | .hole j k =>
      match S.slot j with
      | some _ => amoCopySlot S₀ S j
      | none =>
          match (List.finRange r).find? (fun j' => decide (S.slot j' = some (some k))) with
          | some j' => amoCopySlot S₀ S j'
          | none => S₀

private theorem amoPruneStep_props {m r n : Nat} {S₀ S : AMOStructure m r n}
    (hG₀ : S₀.Good) (hG : S.Good) (hle : S₀.Le S)
    {v : Fin (relVarCount m r n)} {b : Bool} (hv : S.toRes v = some b) :
    (amoPruneStep S₀ S v).Good ∧ S₀.Le (amoPruneStep S₀ S v) ∧ (amoPruneStep S₀ S v).Le S ∧
    (amoPruneStep S₀ S v).size ≤ S₀.size + 2 ∧ (amoPruneStep S₀ S v).toRes v = some b := by
  dsimp only [amoPruneStep]
  dsimp only [AMOStructure.toRes] at hv
  cases hdec : relDecode v with
  | pig i j =>
      rw [hdec] at hv; dsimp only at hv ⊢
      cases hpi : S.pig i with
      | some j' =>
          rw [hpi] at hv
          have ⟨hg', h0', hS', hsz', hp'⟩ := amoCopyPig_props hG₀ hG hle i
          refine ⟨hg', h0', hS', hsz', ?_⟩
          dsimp only [AMOStructure.toRes]
          rw [hdec]; dsimp only; rw [hp', hpi]; exact hv
      | none =>
          rw [hpi] at hv; dsimp only at hv
          cases hfind : (List.finRange m).find? (fun i' => decide (S.pig i' = some j)) with
          | some i' =>
              have hi' : S.pig i' = some j := of_decide_eq_true
                (List.find?_some (p := fun i' : Fin m => decide (S.pig i' = some j)) hfind)
              have ⟨hg', h0', hS', hsz', hp'⟩ := amoCopyPig_props hG₀ hG hle i'
              refine ⟨hg', h0', hS', hsz', ?_⟩
              have hanyS : (List.finRange m).any (fun x => decide (S.pig x = some j)) = true :=
                List.any_eq_true.mpr ⟨i', List.mem_finRange i', decide_eq_true hi'⟩
              simp [hanyS] at hv; subst hv
              have hpi0 : (amoCopyPig S₀ S i').pig i = none := by
                cases h0 : (amoCopyPig S₀ S i').pig i with
                | none => rfl
                | some j0 => have := hS'.1 i j0 h0; rw [hpi] at this; cases this
              have hany' : (List.finRange m).any
                  (fun x => decide ((amoCopyPig S₀ S i').pig x = some j)) = true :=
                List.any_eq_true.mpr ⟨i', List.mem_finRange i', decide_eq_true (by rw [hp', hi'])⟩
              dsimp only [AMOStructure.toRes]
              rw [hdec]; dsimp only; rw [hpi0]; simp [hany']
          | none =>
              have hno : (List.finRange m).any (fun x => decide (S.pig x = some j)) = false := by
                cases hany : (List.finRange m).any (fun x => decide (S.pig x = some j)) with
                | false => rfl
                | true =>
                    obtain ⟨i', _, hi'⟩ := List.any_eq_true.mp hany
                    have hfn := List.find?_eq_none.mp hfind i' (List.mem_finRange i')
                    exact absurd hi' hfn
              rw [hno] at hv
              simp only [Bool.false_eq_true, ite_false] at hv
              by_cases hsn : S.slot j = some none
              · simp [hsn] at hv; subst hv
                have ⟨hg', h0', hS', hsz', hs'⟩ := amoCopySlot_props hG₀ hG hle j
                refine ⟨hg', h0', hS', Nat.le_trans hsz' (by omega), ?_⟩
                have hpi0 : (amoCopySlot S₀ S j).pig i = none := by
                  cases h0 : (amoCopySlot S₀ S j).pig i with
                  | none => rfl
                  | some j0 => have := hS'.1 i j0 h0; rw [hpi] at this; cases this
                have hno' : (List.finRange m).any
                    (fun x => decide ((amoCopySlot S₀ S j).pig x = some j)) = false := by
                  cases hany : (List.finRange m).any
                      (fun x => decide ((amoCopySlot S₀ S j).pig x = some j)) with
                  | false => rfl
                  | true =>
                      obtain ⟨i', _, hi'⟩ := List.any_eq_true.mp hany
                      have hS_i' := hS'.1 i' j (of_decide_eq_true hi')
                      have hfn := List.find?_eq_none.mp hfind i' (List.mem_finRange i')
                      simp [hS_i'] at hfn
                dsimp only [AMOStructure.toRes]
                rw [hdec]; dsimp only; rw [hpi0, hno', hs', hsn]; simp
              · simp [hsn] at hv
  | act j =>
      rw [hdec] at hv; dsimp only at hv ⊢
      have ⟨hg', h0', hS', hsz', hs'⟩ := amoCopySlot_props hG₀ hG hle j
      refine ⟨hg', h0', hS', Nat.le_trans hsz' (by omega), ?_⟩
      dsimp only [AMOStructure.toRes]
      rw [hdec]; dsimp only; rw [hs']; exact hv
  | hole j k =>
      rw [hdec] at hv; dsimp only at hv ⊢
      cases hsj : S.slot j with
      | some o =>
          rw [hsj] at hv
          have ⟨hg', h0', hS', hsz', hs'⟩ := amoCopySlot_props hG₀ hG hle j
          refine ⟨hg', h0', hS', Nat.le_trans hsz' (by omega), ?_⟩
          dsimp only [AMOStructure.toRes]
          rw [hdec]; dsimp only; rw [hs', hsj]; cases o <;> exact hv
      | none =>
          rw [hsj] at hv; dsimp only at hv
          cases hfind : (List.finRange r).find?
              (fun j' => decide (S.slot j' = some (some k))) with
          | some j' =>
              have hj' : S.slot j' = some (some k) := of_decide_eq_true
                (List.find?_some (p := fun j' : Fin r => decide (S.slot j' = some (some k))) hfind)
              have hanyS : (List.finRange r).any
                  (fun x => decide (S.slot x = some (some k))) = true :=
                List.any_eq_true.mpr ⟨j', List.mem_finRange j', decide_eq_true hj'⟩
              simp [hanyS] at hv; subst hv
              have ⟨hg', h0', hS', hsz', hs'⟩ := amoCopySlot_props hG₀ hG hle j'
              refine ⟨hg', h0', hS', Nat.le_trans hsz' (by omega), ?_⟩
              have hsj0 : (amoCopySlot S₀ S j').slot j = none := by
                cases h0 : (amoCopySlot S₀ S j').slot j with
                | none => rfl
                | some o => have := hS'.2 j o h0; rw [hsj] at this; cases this
              have hany' : (List.finRange r).any
                  (fun x => decide ((amoCopySlot S₀ S j').slot x = some (some k))) = true :=
                List.any_eq_true.mpr
                  ⟨j', List.mem_finRange j', decide_eq_true (by rw [hs', hj'])⟩
              dsimp only [AMOStructure.toRes]
              rw [hdec]; dsimp only; rw [hsj0]; simp [hany']
          | none =>
              have hno : (List.finRange r).any
                  (fun x => decide (S.slot x = some (some k))) = false := by
                cases hany : (List.finRange r).any
                    (fun x => decide (S.slot x = some (some k))) with
                | false => rfl
                | true =>
                    obtain ⟨j', _, hj'⟩ := List.any_eq_true.mp hany
                    have hfn := List.find?_eq_none.mp hfind j' (List.mem_finRange j')
                    exact absurd hj' hfn
              simp [hno] at hv

/-- Prune a good extension `S` (`B.Le S`) back to a sub-structure extending `B` that preserves
`S.toRes` on every variable in `V`, with size at most `B.size + 2 * V.length`. -/
def amoPrune {m r n : Nat} (B S : AMOStructure m r n) :
    List (Fin (relVarCount m r n)) → AMOStructure m r n
  | [] => B
  | v :: vs => amoPruneStep (amoPrune B S vs) S v

/-- Correctness and size bound for `amoPrune`. -/
theorem amoPrune_props {m r n : Nat} {B S : AMOStructure m r n}
    (hGB : B.Good) (hGS : S.Good) (hle : B.Le S) :
    ∀ (V : List (Fin (relVarCount m r n))),
      (∀ v ∈ V, ∃ b : Bool, S.toRes v = some b) →
      (amoPrune B S V).Good ∧ B.Le (amoPrune B S V) ∧ (amoPrune B S V).Le S ∧
      (amoPrune B S V).size ≤ B.size + 2 * V.length ∧
      ∀ v ∈ V, (amoPrune B S V).toRes v = S.toRes v
  | [], _ => by
      dsimp only [amoPrune]
      exact ⟨hGB, AMOStructure.Le.refl B, hle, by omega, fun _ h => by cases h⟩
  | v :: vs, hV => by
      dsimp only [amoPrune]
      have ⟨hG₁, hB₁, h1S, hsz₁, hag₁⟩ :=
        amoPrune_props hGB hGS hle vs (fun u hu => hV u (List.mem_cons_of_mem v hu))
      obtain ⟨bv, hbv⟩ := hV v List.mem_cons_self
      have ⟨hG₂, h12, h2S, hsz₂, hbv₂⟩ := amoPruneStep_props hG₁ hGS h1S hbv
      refine ⟨hG₂, hB₁.trans h12, h2S, ?_, fun u hu => ?_⟩
      · simp only [List.length_cons]; omega
      · rcases List.mem_cons.mp hu with rfl | hus
        · rw [hbv₂, hbv]
        · obtain ⟨bu, hbu⟩ := hV u (List.mem_cons_of_mem v hus)
          have hu₁ : (amoPrune B S vs).toRes u = some bu := by rw [hag₁ u hus, hbu]
          rw [AMOStructure.toRes_mono h12 hG₂ hu₁, hbu]

/-- Any good `AMOStructure m r n` with `S.size < min n r` can be extended to a good structure
`S'` that satisfies any single axiom clause `c ∈ relWPHPCNF m r n`. -/
theorem amoSatisfyClause {m r n : Nat} {S : AMOStructure m r n}
    (hG : S.Good) (hsz : S.size < min n r)
    {c : Clause (relVarCount m r n)} (hc : c ∈ relWPHPCNF m r n) :
    ∃ S' : AMOStructure m r n, S'.Good ∧ S.Le S' ∧
      ∃ l ∈ c, litSatBy S'.toRes l = true := by
  have hfree_slot : S.decidedSlots.length < r :=
    Nat.lt_of_le_of_lt S.decidedSlots_length_le_size (Nat.lt_of_lt_of_le hsz (Nat.min_le_right n r))
  have hfree_hole : S.usedHoles.length < n :=
    Nat.lt_of_le_of_lt S.usedHoles_length_le_size (Nat.lt_of_lt_of_le hsz (Nat.min_le_left n r))
  rcases mem_relWPHPCNF_iff.mp hc with
    ⟨i, rfl⟩ | ⟨i, i', j, hlt, rfl⟩ | ⟨i, j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, j', k, hlt, rfl⟩
  · cases hpi : S.pig i with
    | some j =>
        refine ⟨S, hG, AMOStructure.Le.refl S, ⟨pVar i j, true⟩,
          List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, ?_⟩
        dsimp only [litSatBy, AMOStructure.toRes]
        rw [relDecode_pVar]; dsimp only; rw [hpi]; simp
    | none =>
        obtain ⟨j, hj⟩ := S.exists_free_slot hfree_slot
        obtain ⟨k, hk⟩ := S.exists_free_hole hfree_hole
        have ⟨hG₁, h01, _⟩ := amoSetActive_props hG hj hk
        let S₁ := amoSetActive S j k
        have hpi₁ : S₁.pig i = none := hpi
        have hfree_j₁ : ∀ i' : Fin m, S₁.pig i' ≠ some j := fun i' heq => by
          obtain ⟨k', hk'⟩ := hG.1 i' j heq
          rw [hj] at hk'; cases hk'
        have hact₁ : ∃ k', S₁.slot j = some (some k') := ⟨k, by simp [S₁, amoSetActive]⟩
        have ⟨hG₂, h12, _⟩ := amoSetPig_props hG₁ hpi₁ hfree_j₁ hact₁
        refine ⟨amoSetPig S₁ i j, hG₂, h01.trans h12, ⟨pVar i j, true⟩,
          List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, ?_⟩
        dsimp only [litSatBy, AMOStructure.toRes, amoSetPig]
        rw [relDecode_pVar]; dsimp only; simp
  · have hne_i : i ≠ i' := fun heq => by subst heq; omega
    cases hpi : S.pig i with
    | some j₁ =>
        by_cases hj1 : j₁ = j
        · subst hj1
          refine ⟨S, hG, AMOStructure.Le.refl S, ⟨pVar i' j₁, false⟩,
            by simp [pigInjClause], ?_⟩
          dsimp only [litSatBy, AMOStructure.toRes]
          rw [relDecode_pVar]; dsimp only
          cases hpi' : S.pig i' with
          | some j₂ =>
              have hj2ne : j₂ ≠ j₁ := fun heq => by
                subst heq; exact hne_i (hG.2.1 i i' j₂ hpi hpi')
              simp [hj2ne]
          | none =>
              have hany : (List.finRange m).any (fun x => decide (S.pig x = some j₁)) = true :=
                List.any_eq_true.mpr ⟨i, List.mem_finRange i, decide_eq_true hpi⟩
              simp [hany]
        · refine ⟨S, hG, AMOStructure.Le.refl S, ⟨pVar i j, false⟩,
            by simp [pigInjClause], ?_⟩
          dsimp only [litSatBy, AMOStructure.toRes]
          rw [relDecode_pVar]; dsimp only; rw [hpi]; simp [hj1]
    | none =>
        by_cases hany : (List.finRange m).any (fun x => decide (S.pig x = some j)) = true
        · refine ⟨S, hG, AMOStructure.Le.refl S, ⟨pVar i j, false⟩,
            by simp [pigInjClause], ?_⟩
          dsimp only [litSatBy, AMOStructure.toRes]
          rw [relDecode_pVar]; dsimp only; rw [hpi]; simp [hany]
        · have hfree_j : ∀ x : Fin m, S.pig x ≠ some j := fun x hx =>
            hany (List.any_eq_true.mpr ⟨x, List.mem_finRange x, decide_eq_true hx⟩)
          cases hsj : S.slot j with
          | none =>
              have ⟨hG₁, h01, _⟩ := amoSetInactive_props hG hsj
              refine ⟨amoSetInactive S j, hG₁, h01, ⟨pVar i j, false⟩,
                by simp [pigInjClause], ?_⟩
              dsimp only [litSatBy, AMOStructure.toRes, amoSetInactive]
              rw [relDecode_pVar]; dsimp only; rw [hpi]; simp [hany]
          | some o =>
              cases o with
              | none =>
                  refine ⟨S, hG, AMOStructure.Le.refl S, ⟨pVar i j, false⟩,
                    by simp [pigInjClause], ?_⟩
                  dsimp only [litSatBy, AMOStructure.toRes]
                  rw [relDecode_pVar]; dsimp only; rw [hpi]; simp [hany, hsj]
              | some k =>
                  have ⟨hG₁, h01, _⟩ := amoSetPig_props hG hpi hfree_j ⟨k, hsj⟩
                  refine ⟨amoSetPig S i j, hG₁, h01, ⟨pVar i' j, false⟩,
                    by simp [pigInjClause], ?_⟩
                  dsimp only [litSatBy, AMOStructure.toRes, amoSetPig]
                  rw [relDecode_pVar]; dsimp only
                  have hne_i' : i' ≠ i := hne_i.symm
                  simp only [hne_i', ite_false]
                  cases hpi' : S.pig i' with
                  | some j₂ =>
                      have hj2ne : j₂ ≠ j := fun heq => hfree_j i' (heq ▸ hpi')
                      simp [hj2ne]
                  | none =>
                      simp
  · cases hsj : S.slot j with
    | none =>
        have ⟨hG₁, h01, _⟩ := amoSetInactive_props hG hsj
        refine ⟨amoSetInactive S j, hG₁, h01, ⟨pVar i j, false⟩, by simp [landClause], ?_⟩
        dsimp only [litSatBy, AMOStructure.toRes, amoSetInactive]
        rw [relDecode_pVar]; dsimp only
        cases hpi : S.pig i with
        | some j₁ =>
            have hj1ne : j₁ ≠ j := fun heq => by
              subst heq; obtain ⟨k, hk⟩ := hG.1 i j₁ hpi; rw [hsj] at hk; cases hk
            simp [hj1ne]
        | none =>
            by_cases hany : (List.finRange m).any (fun x => decide (S.pig x = some j)) = true
            · simp [hany]
            · simp [hany]
    | some o =>
        cases o with
        | none =>
            refine ⟨S, hG, AMOStructure.Le.refl S, ⟨pVar i j, false⟩, by simp [landClause], ?_⟩
            dsimp only [litSatBy, AMOStructure.toRes]
            rw [relDecode_pVar]; dsimp only
            cases hpi : S.pig i with
            | some j₁ =>
                have hj1ne : j₁ ≠ j := fun heq => by
                  subst heq; obtain ⟨k, hk⟩ := hG.1 i j₁ hpi; rw [hsj] at hk; cases hk
                simp [hj1ne]
            | none =>
                by_cases hany : (List.finRange m).any (fun x => decide (S.pig x = some j)) = true
                · simp [hany]
                · simp [hany, hsj]
        | some k =>
            refine ⟨S, hG, AMOStructure.Le.refl S, ⟨aVar j, true⟩, by simp [landClause], ?_⟩
            dsimp only [litSatBy, AMOStructure.toRes]
            rw [relDecode_aVar]; dsimp only; rw [hsj]; rfl
  · cases hsj : S.slot j with
    | none =>
        have ⟨hG₁, h01, _⟩ := amoSetInactive_props hG hsj
        refine ⟨amoSetInactive S j, hG₁, h01, ⟨aVar j, false⟩, by simp [slotClause], ?_⟩
        dsimp only [litSatBy, AMOStructure.toRes, amoSetInactive]
        rw [relDecode_aVar]; dsimp only; simp
    | some o =>
        cases o with
        | none =>
            refine ⟨S, hG, AMOStructure.Le.refl S, ⟨aVar j, false⟩, by simp [slotClause], ?_⟩
            dsimp only [litSatBy, AMOStructure.toRes]
            rw [relDecode_aVar]; dsimp only; rw [hsj]; rfl
        | some k =>
            refine ⟨S, hG, AMOStructure.Le.refl S, ⟨qVar j k, true⟩,
              List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩), ?_⟩
            dsimp only [litSatBy, AMOStructure.toRes]
            rw [relDecode_qVar]; dsimp only; rw [hsj]; simp
  · have hne_j : j ≠ j' := fun heq => by subst heq; omega
    cases hsj : S.slot j with
    | none =>
        have ⟨hG₁, h01, _⟩ := amoSetInactive_props hG hsj
        refine ⟨amoSetInactive S j, hG₁, h01, ⟨qVar j k, false⟩, by simp [holeInjClause], ?_⟩
        dsimp only [litSatBy, AMOStructure.toRes, amoSetInactive]
        rw [relDecode_qVar]; dsimp only; simp
    | some o =>
        cases o with
        | none =>
            refine ⟨S, hG, AMOStructure.Le.refl S, ⟨qVar j k, false⟩,
              by simp [holeInjClause], ?_⟩
            dsimp only [litSatBy, AMOStructure.toRes]
            rw [relDecode_qVar]; dsimp only; rw [hsj]; rfl
        | some k₁ =>
            by_cases hk1 : k₁ = k
            · subst hk1
              refine ⟨S, hG, AMOStructure.Le.refl S, ⟨qVar j' k₁, false⟩,
                by simp [holeInjClause], ?_⟩
              dsimp only [litSatBy, AMOStructure.toRes]
              rw [relDecode_qVar]; dsimp only
              cases hsj' : S.slot j' with
              | some o' =>
                  cases o' with
                  | none => rfl
                  | some k₂ =>
                      have hk2ne : k₂ ≠ k₁ := fun heq => by
                        subst heq; exact hne_j (hG.2.2 j j' k₂ hsj hsj')
                      simp [hk2ne]
              | none =>
                  have hany : (List.finRange r).any
                      (fun x => decide (S.slot x = some (some k₁))) = true :=
                    List.any_eq_true.mpr ⟨j, List.mem_finRange j, decide_eq_true hsj⟩
                  simp [hany]
            · refine ⟨S, hG, AMOStructure.Le.refl S, ⟨qVar j k, false⟩,
                by simp [holeInjClause], ?_⟩
              dsimp only [litSatBy, AMOStructure.toRes]
              rw [relDecode_qVar]; dsimp only; rw [hsj]; simp [hk1]

private theorem patchAssign_comp_of_le {m r n : Nat} {B S : AMOStructure m r n}
    (hle : B.Le S) (hGS : S.Good) (a : Assignment (relVarCount m r n)) :
    patchAssign B.toRes (patchAssign S.toRes a) = patchAssign S.toRes a := by
  funext v
  dsimp only [patchAssign]
  cases hBv : B.toRes v with
  | none => rfl
  | some b =>
      rw [AMOStructure.toRes_mono hle hGS hBv]; rfl

private theorem resKStepsValid_extract {N k : Nat} {cnf : CNF N} :
    ∀ (prev : List (ResKDNF N)) (ss : List (ResKStep N)),
      resKStepsValid k cnf prev ss = true →
      ∀ (i : Nat) (hi : i < ss.length),
        (ss[i]'hi).isValid k cnf (prev ++ (ss.take i).map ResKStep.dnf) = true
  | _, [], _, i, hi => by simp at hi
  | prev, s :: ss, hv, 0, _ => by
      dsimp only [resKStepsValid] at hv
      have hv' := (Bool.and_eq_true _ _).mp hv
      simpa using hv'.1
  | prev, s :: ss, hv, i + 1, hi => by
      dsimp only [resKStepsValid] at hv
      have hv' := (Bool.and_eq_true _ _).mp hv
      have hih := resKStepsValid_extract (prev ++ [s.dnf]) ss hv'.2 i (Nat.lt_of_succ_lt_succ hi)
      have hpre : prev ++ ((s :: ss).take (i + 1)).map ResKStep.dnf =
          (prev ++ [s.dnf]) ++ (ss.take i).map ResKStep.dnf := by
        simp [List.take_succ_cons, List.map_cons, List.append_assoc]
      rw [hpre]
      exact hih

private theorem resKStep_local_weaken {N k : Nat} {cnf : CNF N}
    {prev : List (ResKDNF N)} {idx : Nat} {F G : ResKDNF N} {a : Assignment N}
    (hv : (ResKStep.weaken idx F).isValid k cnf prev = true)
    (hget : prev[idx]? = some G) (hG : G.eval a = true) : F.eval a = true := by
  dsimp only [ResKStep.isValid] at hv
  rw [hget] at hv
  have hall := ((Bool.and_eq_true _ _).mp hv).2
  obtain ⟨t, htG, hte⟩ := (ResKDNF.eval_eq_true_iff G a).mp hG
  obtain ⟨s, hsF, hsub⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall t htG)
  refine (ResKDNF.eval_eq_true_iff F a).mpr ⟨s, hsF, ?_⟩
  refine (ResKTerm.eval_eq_true_iff s a).mpr fun l hl => ?_
  have hl' : l ∈ t := of_decide_eq_true (List.all_eq_true.mp hsub l hl)
  exact (ResKTerm.eval_eq_true_iff t a).mp hte l hl'

private theorem resKStep_local_andIntro {N k : Nat} {cnf : CNF N}
    {prev : List (ResKDNF N)} {i₁ i₂ : Nat} {t₁ t₂ t : ResKTerm N} {F G₁ G₂ : ResKDNF N}
    {a : Assignment N}
    (hv : (ResKStep.andIntro i₁ i₂ t₁ t₂ t F).isValid k cnf prev = true)
    (h1 : prev[i₁]? = some G₁) (h2 : prev[i₂]? = some G₂)
    (hG₁ : G₁.eval a = true) (hG₂ : G₂.eval a = true) : F.eval a = true := by
  dsimp only [ResKStep.isValid] at hv
  rw [h1, h2] at hv
  simp only [Bool.and_eq_true] at hv
  have htF : t ∈ F := of_decide_eq_true hv.1.1.1.2
  have htsub := hv.1.1.2
  have hG1sub := hv.1.2
  have hG2sub := hv.2
  obtain ⟨s₁, hs₁, hs₁e⟩ := (ResKDNF.eval_eq_true_iff G₁ a).mp hG₁
  by_cases h1eq : s₁ = t₁
  · subst h1eq
    obtain ⟨s₂, hs₂, hs₂e⟩ := (ResKDNF.eval_eq_true_iff G₂ a).mp hG₂
    by_cases h2eq : s₂ = t₂
    · subst h2eq
      refine (ResKDNF.eval_eq_true_iff F a).mpr ⟨t, htF, ?_⟩
      refine (ResKTerm.eval_eq_true_iff t a).mpr fun l hl => ?_
      have hor := List.all_eq_true.mp htsub l hl
      rcases (Bool.or_eq_true _ _).mp hor with hlt1 | hlt2
      · exact (ResKTerm.eval_eq_true_iff s₁ a).mp hs₁e l (of_decide_eq_true hlt1)
      · exact (ResKTerm.eval_eq_true_iff s₂ a).mp hs₂e l (of_decide_eq_true hlt2)
    · have hmemF : s₂ ∈ F := by
        have hor := List.all_eq_true.mp hG2sub s₂ hs₂
        rcases (Bool.or_eq_true _ _).mp hor with heq | hF
        · exact absurd (of_decide_eq_true heq) h2eq
        · exact of_decide_eq_true hF
      exact (ResKDNF.eval_eq_true_iff F a).mpr ⟨s₂, hmemF, hs₂e⟩
  · have hmemF : s₁ ∈ F := by
      have hor := List.all_eq_true.mp hG1sub s₁ hs₁
      rcases (Bool.or_eq_true _ _).mp hor with heq | hF
      · exact absurd (of_decide_eq_true heq) h1eq
      · exact of_decide_eq_true hF
    exact (ResKDNF.eval_eq_true_iff F a).mpr ⟨s₁, hmemF, hs₁e⟩

private theorem resKStep_local_cut {N k : Nat} {cnf : CNF N}
    {prev : List (ResKDNF N)} {i₁ i₂ : Nat} {t : ResKTerm N} {F G₁ G₂ : ResKDNF N}
    {a : Assignment N}
    (hv : (ResKStep.cut i₁ i₂ t F).isValid k cnf prev = true)
    (h1 : prev[i₁]? = some G₁) (h2 : prev[i₂]? = some G₂)
    (hG₁ : G₁.eval a = true) (hG₂ : G₂.eval a = true) : F.eval a = true := by
  dsimp only [ResKStep.isValid] at hv
  rw [h1, h2] at hv
  simp only [Bool.and_eq_true] at hv
  have hG1sub := hv.1.2
  have hG2sub := hv.2
  obtain ⟨s₁, hs₁, hs₁e⟩ := (ResKDNF.eval_eq_true_iff G₁ a).mp hG₁
  by_cases h1eq : s₁ = t
  · subst h1eq
    obtain ⟨s₂, hs₂, hs₂e⟩ := (ResKDNF.eval_eq_true_iff G₂ a).mp hG₂
    have hor := List.all_eq_true.mp hG2sub s₂ hs₂
    rcases (Bool.or_eq_true _ _).mp hor with hneg | hF
    · obtain ⟨l, hlt, hs2eq⟩ := List.any_eq_true.mp hneg
      have hs2_is : s₂ = [negLit l] := of_decide_eq_true hs2eq
      subst hs2_is
      have hle1 : l.eval a = true := (ResKTerm.eval_eq_true_iff s₁ a).mp hs₁e l hlt
      have hle2 : (negLit l).eval a = true :=
        (ResKTerm.eval_eq_true_iff [negLit l] a).mp hs₂e (negLit l) List.mem_cons_self
      dsimp only [negLit, Lit.eval] at hle2
      dsimp only [Lit.eval] at hle1
      cases l.sign <;> simp_all
    · exact (ResKDNF.eval_eq_true_iff F a).mpr ⟨s₂, of_decide_eq_true hF, hs₂e⟩
  · have hmemF : s₁ ∈ F := by
      have hor := List.all_eq_true.mp hG1sub s₁ hs₁
      rcases (Bool.or_eq_true _ _).mp hor with heq | hF
      · exact absurd (of_decide_eq_true heq) h1eq
      · exact of_decide_eq_true hF
    exact (ResKDNF.eval_eq_true_iff F a).mpr ⟨s₁, hmemF, hs₁e⟩

/-- **AMO Partial-Matching Shallow-Decision-Tree Adversary (`amo_shallow_dt_refutation_lb`):**
For **all** `m, r, n, k, h : Nat` (including large pigeon counts `m = n * n`, `m = 2 ^ n`, and
unbounded conjunction width `k`) and **every** base AMO restriction `B : AMORestriction m r n`,
if every line of `π : ResKProof k (relWPHPCNF m r n)` is computed under `B.1.toRes` by a binary
decision tree `ResKDT (relVarCount m r n)` of height at most `h`, then
`min n r < B.1.size + 2 * h + 1`. -/
theorem amo_shallow_dt_refutation_lb {m r n k h : Nat}
    (B : AMORestriction m r n)
    (π : ResKProof k (relWPHPCNF m r n))
    (hDT : ∀ s ∈ π.steps, ∃ T : ResKDT (relVarCount m r n),
      T.height ≤ h ∧
      ∀ a : Assignment (relVarCount m r n),
        T.eval (patchAssign B.1.toRes a) = (applyResDNF B.1.toRes s.dnf).eval a) :
    min n r < B.1.size + 2 * h + 1 := by
  by_contra hnot
  have hcap : B.1.size + 2 * h < min n r := by omega
  have hstep_valid : ∀ (i : Nat) (hi : i < π.steps.length),
      (π.steps[i]'hi).isValid k (relWPHPCNF m r n) ((π.steps.take i).map ResKStep.dnf) = true := by
    intro i hi
    have hv := resKStepsValid_extract [] π.steps π.valid i hi
    simpa using hv
  have hinv : ∀ (i : Nat) (hi : i < π.steps.length)
      (T : ResKDT (relVarCount m r n)),
      T.height ≤ h →
      (∀ a : Assignment (relVarCount m r n),
        T.eval (patchAssign B.1.toRes a) =
          (applyResDNF B.1.toRes (π.steps[i]'hi).dnf).eval a) →
      ∀ (S : AMOStructure m r n), S.Good → B.1.Le S → S.size ≤ B.1.size + 2 * h →
        dtEvalPartial T S.toRes ≠ some false := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi T hTh hTev S hGS hBS hSsz hfalse
      have hv := hstep_valid i hi
      cases hsi : π.steps[i]'hi with
      | axiomClause c =>
          rw [hsi] at hv hTev
          dsimp only [ResKStep.isValid] at hv
          have hc : c ∈ relWPHPCNF m r n := of_decide_eq_true ((Bool.and_eq_true _ _).mp hv).2
          have hSlt : S.size < min n r := Nat.lt_of_le_of_lt hSsz hcap
          obtain ⟨S', hGS', hSS', l, hlc, hlsat⟩ := amoSatisfyClause hGS hSlt hc
          have hBS' : B.1.Le S' := hBS.trans hSS'
          have hfalse' : dtEvalPartial T S'.toRes = some false :=
            dtEvalPartial_mono (fun v b hb => AMOStructure.toRes_mono hSS' hGS' hb) T hfalse
          let a₀ : Assignment (relVarCount m r n) := patchAssign S'.toRes (fun _ => false)
          have hT0 : T.eval (patchAssign B.1.toRes a₀) = false := by
            dsimp only [a₀]
            rw [patchAssign_comp_of_le hBS' hGS']
            exact dtEvalPartial_eval T S'.toRes hfalse' (fun _ => false)
          have hD0 : (applyResDNF B.1.toRes (ResKStep.axiomClause c).dnf).eval a₀ = true := by
            rw [applyResDNF_eval]
            dsimp only [ResKStep.dnf]
            rw [clauseToDNF_eval]
            dsimp only [a₀]
            rw [patchAssign_comp_of_le hBS' hGS']
            refine (Clause.eval_eq_true_iff c (patchAssign S'.toRes (fun _ => false))).mpr
              ⟨l, hlc, ?_⟩
            dsimp only [litSatBy] at hlsat
            cases hlv : S'.toRes l.var with
            | none => rw [hlv] at hlsat; cases hlsat
            | some bl =>
                rw [hlv] at hlsat
                have hbleq : bl = l.sign := by simpa using hlsat
                dsimp only [Lit.eval, patchAssign]
                rw [hlv]; simp [hbleq]
          rw [hTev a₀] at hT0
          rw [hD0] at hT0; cases hT0
      | weaken idx F =>
          rw [hsi] at hv hTev
          let prev := (π.steps.take i).map ResKStep.dnf
          have hv' : (ResKStep.weaken idx F).isValid k (relWPHPCNF m r n) prev = true := hv
          have hidx_lt : idx < i := by
            dsimp only [ResKStep.isValid] at hv'
            cases hget : prev[idx]? with
            | none => rw [hget] at hv'; cases hv'
            | some _ =>
                have hlt : idx < prev.length := by
                  by_contra hge
                  have hn := List.getElem?_eq_none (Nat.le_of_not_lt hge)
                  rw [hn] at hget; cases hget
                dsimp only [prev] at hlt
                rw [List.length_map, List.length_take] at hlt
                omega
          have hidx_len : idx < π.steps.length := Nat.lt_trans hidx_lt hi
          have hget : prev[idx]? = some (π.steps[idx]'hidx_len).dnf := by
            have hlt : idx < prev.length := by
              dsimp only [prev]; rw [List.length_map, List.length_take]; omega
            rw [List.getElem?_eq_getElem hlt]
            dsimp only [prev]
            rw [List.getElem_map, List.getElem_take]
          obtain ⟨T₁, hT₁h, hT₁ev⟩ := hDT (π.steps[idx]'hidx_len) (List.getElem_mem hidx_len)
          have ⟨hG₁, hS₁, _, b₁, hb₁⟩ := amoWalkDT_props T₁ hGS
          let S₁ := amoWalkDT T₁ S
          have hB₁ : B.1.Le S₁ := hBS.trans hS₁
          have hb₁_true : b₁ = true := by
            cases b₁ with
            | true => rfl
            | false =>
                let V₁ := dtPathVars T₁ S₁.toRes
                have hV₁ : ∀ v ∈ V₁, ∃ b, S₁.toRes v = some b :=
                  fun v hv => dtPathVars_mem_isSome T₁ S₁.toRes hv
                have ⟨hGm, hBm, _, hszm, hagm⟩ := amoPrune_props B.2 hG₁ hB₁ V₁ hV₁
                have hlenV₁ : V₁.length ≤ h :=
                  Nat.le_trans (dtPathVars_length_le T₁ S₁.toRes) hT₁h
                have hszm' : (amoPrune B.1 S₁ V₁).size ≤ B.1.size + 2 * h :=
                  Nat.le_trans hszm (by omega)
                have hm_false : dtEvalPartial T₁ (amoPrune B.1 S₁ V₁).toRes = some false :=
                  dtEvalPartial_agree_on_path T₁ hb₁ hagm
                exact absurd hm_false (ih idx hidx_lt hidx_len T₁ hT₁h hT₁ev _ hGm hBm hszm')
          subst hb₁_true
          have hfalse₁ : dtEvalPartial T S₁.toRes = some false :=
            dtEvalPartial_mono (fun v b hb => AMOStructure.toRes_mono hS₁ hG₁ hb) T hfalse
          let a₁ : Assignment (relVarCount m r n) := patchAssign S₁.toRes (fun _ => false)
          have hG1_eval : (π.steps[idx]'hidx_len).dnf.eval a₁ = true := by
            have h1 := hT₁ev a₁
            rw [applyResDNF_eval] at h1
            have hcomp := patchAssign_comp_of_le hB₁ hG₁ (fun _ => false)
            dsimp only [a₁] at h1 ⊢
            rw [hcomp] at h1
            rw [← h1]
            exact dtEvalPartial_eval T₁ S₁.toRes hb₁ (fun _ => false)
          have hF_eval : F.eval a₁ = false := by
            have h1 := hTev a₁
            rw [applyResDNF_eval] at h1
            have hcomp := patchAssign_comp_of_le hB₁ hG₁ (fun _ => false)
            dsimp only [a₁, ResKStep.dnf] at h1 ⊢
            rw [hcomp] at h1
            rw [← h1]
            exact dtEvalPartial_eval T S₁.toRes hfalse₁ (fun _ => false)
          have hsound := resKStep_local_weaken hv hget hG1_eval
          rw [hF_eval] at hsound; cases hsound
      | andIntro i₁ i₂ t₁ t₂ t F =>
          rw [hsi] at hv hTev
          let prev := (π.steps.take i).map ResKStep.dnf
          have hv' : (ResKStep.andIntro i₁ i₂ t₁ t₂ t F).isValid k (relWPHPCNF m r n) prev = true := hv
          have hi1_lt : i₁ < i := by
            dsimp only [ResKStep.isValid] at hv'
            cases h1 : prev[i₁]? with
            | none => rw [h1] at hv'; cases hv'
            | some _ =>
                have hlt : i₁ < prev.length := by
                  by_contra hge
                  have hn := List.getElem?_eq_none (Nat.le_of_not_lt hge)
                  rw [hn] at h1; cases h1
                dsimp only [prev] at hlt
                rw [List.length_map, List.length_take] at hlt; omega
          have hi2_lt : i₂ < i := by
            dsimp only [ResKStep.isValid] at hv'
            cases h1 : prev[i₁]? with
            | none => rw [h1] at hv'; cases hv'
            | some _ =>
                cases h2 : prev[i₂]? with
                | none => rw [h1, h2] at hv'; cases hv'
                | some _ =>
                    have hlt : i₂ < prev.length := by
                      by_contra hge
                      have hn := List.getElem?_eq_none (Nat.le_of_not_lt hge)
                      rw [hn] at h2; cases h2
                    dsimp only [prev] at hlt
                    rw [List.length_map, List.length_take] at hlt; omega
          have hi1_len : i₁ < π.steps.length := Nat.lt_trans hi1_lt hi
          have hi2_len : i₂ < π.steps.length := Nat.lt_trans hi2_lt hi
          have hget1 : prev[i₁]? = some (π.steps[i₁]'hi1_len).dnf := by
            have hlt : i₁ < prev.length := by
              dsimp only [prev]; rw [List.length_map, List.length_take]; omega
            rw [List.getElem?_eq_getElem hlt]; dsimp only [prev]
            rw [List.getElem_map, List.getElem_take]
          have hget2 : prev[i₂]? = some (π.steps[i₂]'hi2_len).dnf := by
            have hlt : i₂ < prev.length := by
              dsimp only [prev]; rw [List.length_map, List.length_take]; omega
            rw [List.getElem?_eq_getElem hlt]; dsimp only [prev]
            rw [List.getElem_map, List.getElem_take]
          obtain ⟨T₁, hT₁h, hT₁ev⟩ := hDT (π.steps[i₁]'hi1_len) (List.getElem_mem hi1_len)
          obtain ⟨T₂, hT₂h, hT₂ev⟩ := hDT (π.steps[i₂]'hi2_len) (List.getElem_mem hi2_len)
          have ⟨hG₁, hS₁, _, b₁, hb₁⟩ := amoWalkDT_props T₁ hGS
          let S₁ := amoWalkDT T₁ S
          have ⟨hG₂, h12, _, b₂, hb₂⟩ := amoWalkDT_props T₂ hG₁
          let S₂ := amoWalkDT T₂ S₁
          have hB₁ : B.1.Le S₁ := hBS.trans hS₁
          have hB₂ : B.1.Le S₂ := hB₁.trans h12
          have hb₁_true : b₁ = true := by
            cases b₁ with
            | true => rfl
            | false =>
                let V₁ := dtPathVars T₁ S₁.toRes
                have ⟨hGm, hBm, _, hszm, hagm⟩ :=
                  amoPrune_props B.2 hG₁ hB₁ V₁ (fun v hv => dtPathVars_mem_isSome T₁ S₁.toRes hv)
                have hlenV₁ : V₁.length ≤ h :=
                  Nat.le_trans (dtPathVars_length_le T₁ S₁.toRes) hT₁h
                exact absurd (dtEvalPartial_agree_on_path T₁ hb₁ hagm)
                  (ih i₁ hi1_lt hi1_len T₁ hT₁h hT₁ev _ hGm hBm (by omega))
          subst hb₁_true
          have hb₂_true : b₂ = true := by
            cases b₂ with
            | true => rfl
            | false =>
                let V₂ := dtPathVars T₂ S₂.toRes
                have ⟨hGm, hBm, _, hszm, hagm⟩ :=
                  amoPrune_props B.2 hG₂ hB₂ V₂ (fun v hv => dtPathVars_mem_isSome T₂ S₂.toRes hv)
                have hlenV₂ : V₂.length ≤ h :=
                  Nat.le_trans (dtPathVars_length_le T₂ S₂.toRes) hT₂h
                exact absurd (dtEvalPartial_agree_on_path T₂ hb₂ hagm)
                  (ih i₂ hi2_lt hi2_len T₂ hT₂h hT₂ev _ hGm hBm (by omega))
          subst hb₂_true
          have hb₁' : dtEvalPartial T₁ S₂.toRes = some true :=
            dtEvalPartial_mono (fun v b hb => AMOStructure.toRes_mono h12 hG₂ hb) T₁ hb₁
          have hfalse₂ : dtEvalPartial T S₂.toRes = some false :=
            dtEvalPartial_mono
              (fun v b hb => AMOStructure.toRes_mono (hS₁.trans h12) hG₂ hb) T hfalse
          let a₂ : Assignment (relVarCount m r n) := patchAssign S₂.toRes (fun _ => false)
          have hcomp := patchAssign_comp_of_le hB₂ hG₂ (fun _ => false)
          have hG1_eval : (π.steps[i₁]'hi1_len).dnf.eval a₂ = true := by
            have h1 := hT₁ev a₂
            rw [applyResDNF_eval] at h1
            dsimp only [a₂] at h1 ⊢
            rw [hcomp] at h1
            rw [← h1]
            exact dtEvalPartial_eval T₁ S₂.toRes hb₁' (fun _ => false)
          have hG2_eval : (π.steps[i₂]'hi2_len).dnf.eval a₂ = true := by
            have h2 := hT₂ev a₂
            rw [applyResDNF_eval] at h2
            dsimp only [a₂] at h2 ⊢
            rw [hcomp] at h2
            rw [← h2]
            exact dtEvalPartial_eval T₂ S₂.toRes hb₂ (fun _ => false)
          have hF_eval : F.eval a₂ = false := by
            have hf := hTev a₂
            rw [applyResDNF_eval] at hf
            dsimp only [a₂, ResKStep.dnf] at hf ⊢
            rw [hcomp] at hf
            rw [← hf]
            exact dtEvalPartial_eval T S₂.toRes hfalse₂ (fun _ => false)
          have hsound := resKStep_local_andIntro hv hget1 hget2 hG1_eval hG2_eval
          rw [hF_eval] at hsound; cases hsound
      | cut i₁ i₂ t F =>
          rw [hsi] at hv hTev
          let prev := (π.steps.take i).map ResKStep.dnf
          have hv' : (ResKStep.cut i₁ i₂ t F).isValid k (relWPHPCNF m r n) prev = true := hv
          have hi1_lt : i₁ < i := by
            dsimp only [ResKStep.isValid] at hv'
            cases h1 : prev[i₁]? with
            | none => rw [h1] at hv'; cases hv'
            | some _ =>
                have hlt : i₁ < prev.length := by
                  by_contra hge
                  have hn := List.getElem?_eq_none (Nat.le_of_not_lt hge)
                  rw [hn] at h1; cases h1
                dsimp only [prev] at hlt
                rw [List.length_map, List.length_take] at hlt; omega
          have hi2_lt : i₂ < i := by
            dsimp only [ResKStep.isValid] at hv'
            cases h1 : prev[i₁]? with
            | none => rw [h1] at hv'; cases hv'
            | some _ =>
                cases h2 : prev[i₂]? with
                | none => rw [h1, h2] at hv'; cases hv'
                | some _ =>
                    have hlt : i₂ < prev.length := by
                      by_contra hge
                      have hn := List.getElem?_eq_none (Nat.le_of_not_lt hge)
                      rw [hn] at h2; cases h2
                    dsimp only [prev] at hlt
                    rw [List.length_map, List.length_take] at hlt; omega
          have hi1_len : i₁ < π.steps.length := Nat.lt_trans hi1_lt hi
          have hi2_len : i₂ < π.steps.length := Nat.lt_trans hi2_lt hi
          have hget1 : prev[i₁]? = some (π.steps[i₁]'hi1_len).dnf := by
            have hlt : i₁ < prev.length := by
              dsimp only [prev]; rw [List.length_map, List.length_take]; omega
            rw [List.getElem?_eq_getElem hlt]; dsimp only [prev]
            rw [List.getElem_map, List.getElem_take]
          have hget2 : prev[i₂]? = some (π.steps[i₂]'hi2_len).dnf := by
            have hlt : i₂ < prev.length := by
              dsimp only [prev]; rw [List.length_map, List.length_take]; omega
            rw [List.getElem?_eq_getElem hlt]; dsimp only [prev]
            rw [List.getElem_map, List.getElem_take]
          obtain ⟨T₁, hT₁h, hT₁ev⟩ := hDT (π.steps[i₁]'hi1_len) (List.getElem_mem hi1_len)
          obtain ⟨T₂, hT₂h, hT₂ev⟩ := hDT (π.steps[i₂]'hi2_len) (List.getElem_mem hi2_len)
          have ⟨hG₁, hS₁, _, b₁, hb₁⟩ := amoWalkDT_props T₁ hGS
          let S₁ := amoWalkDT T₁ S
          have ⟨hG₂, h12, _, b₂, hb₂⟩ := amoWalkDT_props T₂ hG₁
          let S₂ := amoWalkDT T₂ S₁
          have hB₁ : B.1.Le S₁ := hBS.trans hS₁
          have hB₂ : B.1.Le S₂ := hB₁.trans h12
          have hb₁_true : b₁ = true := by
            cases b₁ with
            | true => rfl
            | false =>
                let V₁ := dtPathVars T₁ S₁.toRes
                have ⟨hGm, hBm, _, hszm, hagm⟩ :=
                  amoPrune_props B.2 hG₁ hB₁ V₁ (fun v hv => dtPathVars_mem_isSome T₁ S₁.toRes hv)
                have hlenV₁ : V₁.length ≤ h :=
                  Nat.le_trans (dtPathVars_length_le T₁ S₁.toRes) hT₁h
                exact absurd (dtEvalPartial_agree_on_path T₁ hb₁ hagm)
                  (ih i₁ hi1_lt hi1_len T₁ hT₁h hT₁ev _ hGm hBm (by omega))
          subst hb₁_true
          have hb₂_true : b₂ = true := by
            cases b₂ with
            | true => rfl
            | false =>
                let V₂ := dtPathVars T₂ S₂.toRes
                have ⟨hGm, hBm, _, hszm, hagm⟩ :=
                  amoPrune_props B.2 hG₂ hB₂ V₂ (fun v hv => dtPathVars_mem_isSome T₂ S₂.toRes hv)
                have hlenV₂ : V₂.length ≤ h :=
                  Nat.le_trans (dtPathVars_length_le T₂ S₂.toRes) hT₂h
                exact absurd (dtEvalPartial_agree_on_path T₂ hb₂ hagm)
                  (ih i₂ hi2_lt hi2_len T₂ hT₂h hT₂ev _ hGm hBm (by omega))
          subst hb₂_true
          have hb₁' : dtEvalPartial T₁ S₂.toRes = some true :=
            dtEvalPartial_mono (fun v b hb => AMOStructure.toRes_mono h12 hG₂ hb) T₁ hb₁
          have hfalse₂ : dtEvalPartial T S₂.toRes = some false :=
            dtEvalPartial_mono
              (fun v b hb => AMOStructure.toRes_mono (hS₁.trans h12) hG₂ hb) T hfalse
          let a₂ : Assignment (relVarCount m r n) := patchAssign S₂.toRes (fun _ => false)
          have hcomp := patchAssign_comp_of_le hB₂ hG₂ (fun _ => false)
          have hG1_eval : (π.steps[i₁]'hi1_len).dnf.eval a₂ = true := by
            have h1 := hT₁ev a₂
            rw [applyResDNF_eval] at h1
            dsimp only [a₂] at h1 ⊢
            rw [hcomp] at h1
            rw [← h1]
            exact dtEvalPartial_eval T₁ S₂.toRes hb₁' (fun _ => false)
          have hG2_eval : (π.steps[i₂]'hi2_len).dnf.eval a₂ = true := by
            have h2 := hT₂ev a₂
            rw [applyResDNF_eval] at h2
            dsimp only [a₂] at h2 ⊢
            rw [hcomp] at h2
            rw [← h2]
            exact dtEvalPartial_eval T₂ S₂.toRes hb₂ (fun _ => false)
          have hF_eval : F.eval a₂ = false := by
            have hf := hTev a₂
            rw [applyResDNF_eval] at hf
            dsimp only [a₂, ResKStep.dnf] at hf ⊢
            rw [hcomp] at hf
            rw [← hf]
            exact dtEvalPartial_eval T S₂.toRes hfalse₂ (fun _ => false)
          have hsound := resKStep_local_cut hv hget1 hget2 hG1_eval hG2_eval
          rw [hF_eval] at hsound; cases hsound
  have hlen_pos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  let ilast := π.steps.length - 1
  have hilast : ilast < π.steps.length := by dsimp only [ilast]; omega
  have hlast_eq : (π.steps[ilast]'hilast).dnf = [] := by
    have hgl : π.steps.getLast π.nonempty = π.steps[ilast]'hilast :=
      List.getLast_eq_getElem π.nonempty
    rw [← hgl]
    exact π.last_nil
  obtain ⟨T_last, hTh, hTev⟩ := hDT (π.steps[ilast]'hilast) (List.getElem_mem hilast)
  have ⟨hG₀, hB₀, _, b₀, hb₀⟩ := amoWalkDT_props T_last B.2
  let S₀ := amoWalkDT T_last B.1
  have hb₀_false : b₀ = false := by
    let a₀ : Assignment (relVarCount m r n) := patchAssign S₀.toRes (fun _ => false)
    have he1 := dtEvalPartial_eval T_last S₀.toRes hb₀ (fun _ => false)
    have hcomp := patchAssign_comp_of_le hB₀ hG₀ (fun _ => false)
    have he2 := hTev a₀
    rw [applyResDNF_eval, hlast_eq] at he2
    rw [hcomp] at he2
    have he3 : ResKDNF.eval ([] : ResKDNF (relVarCount m r n))
        (patchAssign S₀.toRes (fun _ => false)) = false := rfl
    rw [he3] at he2
    rw [← he1, he2]
  subst hb₀_false
  let V₀ := dtPathVars T_last S₀.toRes
  have ⟨hGm, hBm, _, hszm, hagm⟩ :=
    amoPrune_props B.2 hG₀ hB₀ V₀ (fun v hv => dtPathVars_mem_isSome T_last S₀.toRes hv)
  have hlenV₀ : V₀.length ≤ h := Nat.le_trans (dtPathVars_length_le T_last S₀.toRes) hTh
  exact absurd (dtEvalPartial_agree_on_path T_last hb₀ hagm)
    (hinv ilast hilast T_last hTh hTev _ hGm hBm (by omega))

/-- Empty-base specialization of `amo_shallow_dt_refutation_lb`: any `Res(k)` refutation of
`relWPHPCNF m r n` (for arbitrary `m, r, n, k`, including `m = n * n` and unbounded `k`) whose
lines are computed by decision trees of height `≤ h` satisfies `min n r ≤ 2 * h`. -/
theorem amo_shallow_dt_refutation_lb_empty {m r n k h : Nat}
    (π : ResKProof k (relWPHPCNF m r n))
    (hDT : ∀ s ∈ π.steps, ∃ T : ResKDT (relVarCount m r n),
      T.height ≤ h ∧
      ∀ a : Assignment (relVarCount m r n), T.eval a = s.dnf.eval a) :
    min n r ≤ 2 * h := by
  have hB := amo_shallow_dt_refutation_lb (AMORestriction.empty m r n) π fun s hs => by
    obtain ⟨T, hTh, hTev⟩ := hDT s hs
    refine ⟨T, hTh, fun a => ?_⟩
    have hp : patchAssign (AMORestriction.empty m r n).1.toRes a = a := by
      funext v; dsimp only [patchAssign, AMORestriction.empty]
      rw [AMOStructure.empty_toRes]; rfl
    rw [applyResDNF_eval, hp, hTev a]
  dsimp only [AMORestriction.empty] at hB
  rw [AMOStructure.empty_size] at hB
  omega

/-! ## Section 2: Unconditional Exponential `Res(k)` Lower Bounds on `relWPHPCNF` -/

private theorem amoHeightBound_le_n_div_96 {n k : Nat} (hn : 2 ^ 20 ≤ n)
    (hk : 64 * (max k 1) ^ 2 * ceilLog2 (ceilLog2 n) ≤ ceilLog2 n) :
    max k 1 < 2 * krD n ∧
    3 * max (2 * krD n) (amoHeightBound n (max k 1) (natRoot 4 n + 1)) ≤ n / 96 := by
  let k₁ := max k 1
  have hk1 : 1 ≤ k₁ := Nat.le_max_right k 1
  let L := ceilLog2 n
  let q := ceilLog2 L
  have hn0 : 0 < n := by omega
  have hn2 : 2 ≤ n := by omega
  have hL20 : 20 ≤ L := by
    have hcm := ceilLog2_mono (2 ^ 20) n hn
    rwa [ceilLog2_two_pow] at hcm
  have hL_pos : 0 < L := by omega
  have hq5 : 5 ≤ q := by
    by_contra hlt
    have hle4 : q ≤ 4 := by omega
    have hLle : L ≤ 2 ^ q := le_two_pow_ceilLog2 L hL_pos
    have h2q : 2 ^ q ≤ 2 ^ 4 := Nat.pow_le_pow_right Nat.zero_lt_two hle4
    omega
  have hk1_sq : 1 ≤ k₁ ^ 2 := by
    have : 1 * 1 ≤ k₁ * k₁ := Nat.mul_le_mul hk1 hk1
    simpa [Nat.pow_two] using this
  have hL320 : 320 ≤ L := by
    have h1 : 64 * 1 * 5 ≤ 64 * k₁ ^ 2 * q := by
      have ha : 64 * 1 ≤ 64 * k₁ ^ 2 := Nat.mul_le_mul_left 64 hk1_sq
      exact Nat.mul_le_mul ha hq5
    exact Nat.le_trans h1 hk
  have hk1_le_sq : k₁ ≤ k₁ ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self k₁
  have hk1_le_L : k₁ ≤ L := by
    have h1 : k₁ ≤ 64 * k₁ ^ 2 * q := by nlinarith
    exact Nat.le_trans h1 hk
  have hL_le_2q : L ≤ 2 ^ q := le_two_pow_ceilLog2 L hL_pos
  have hk1_le_2q : k₁ ≤ 2 ^ q := Nat.le_trans hk1_le_L hL_le_2q
  have hk_lt_2D : k₁ < 2 * krD n := by dsimp only [krD]; omega
  -- Bound `2 ^ (L - 8) ≤ n / 96`
  have h2pow_le_div96 : 2 ^ (L - 8) ≤ n / 96 := by
    have hpred : 2 ^ (L - 1) < n := kr_two_pow_ceilLog2_pred_lt n hn2
    have h96 : 96 * 2 ^ (L - 8) < n := by
      calc 96 * 2 ^ (L - 8) ≤ 128 * 2 ^ (L - 8) := Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ 7 * 2 ^ (L - 8) := by ring
        _ = 2 ^ (7 + (L - 8)) := (Nat.pow_add 2 7 (L - 8)).symm
        _ = 2 ^ (L - 1) := by congr 1; omega
        _ < n := hpred
    omega
  -- Bound `3 * (2 * krD n) ≤ 2 ^ (L - 8)`
  have h6D : 3 * (2 * krD n) ≤ 2 ^ (L - 8) := by
    have hq_le_L64 : 64 * q ≤ L := by
      have : 64 * 1 * q ≤ 64 * k₁ ^ 2 * q :=
        Nat.mul_le_mul_right q (Nat.mul_le_mul_left 64 hk1_sq)
      exact Nat.le_trans (by simpa using this) hk
    calc 3 * (2 * krD n) = 384 * L := by dsimp only [krD]; ring
      _ ≤ 512 * 2 ^ q := Nat.mul_le_mul (by decide) hL_le_2q
      _ = 2 ^ 9 * 2 ^ q := by ring
      _ = 2 ^ (9 + q) := (Nat.pow_add 2 9 q).symm
      _ ≤ 2 ^ (L - 8) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  -- Bound `s₀ + 9 ≤ 2 ^ (L / 4 + 2)` where `s₀ = natRoot 4 n`
  let s₀ := natRoot 4 n
  have hs0_lt : s₀ < 2 ^ (L / 4 + 1) := by
    by_contra hge
    have hle : 2 ^ (L / 4 + 1) ≤ s₀ := Nat.le_of_not_lt hge
    have hpow : (2 ^ (L / 4 + 1)) ^ 4 ≤ n :=
      Nat.le_trans (Nat.pow_le_pow_left hle 4) (natRoot_pow_le 4 n (by decide))
    have hpow2 : (2 ^ (L / 4 + 1)) ^ 4 = 2 ^ (4 * (L / 4 + 1)) := by
      rw [← Nat.pow_mul, Nat.mul_comm]
    have hnle : n ≤ 2 ^ L := le_two_pow_ceilLog2 n hn0
    have hlt : 2 ^ L < 2 ^ (4 * (L / 4 + 1)) :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    omega
  have hs0_add9 : s₀ + 1 + 8 ≤ 2 ^ (L / 4 + 2) := by
    have h8 : 8 ≤ 2 ^ (L / 4 + 1) := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ (L / 4 + 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have h2 : 2 ^ (L / 4 + 1) + 2 ^ (L / 4 + 1) = 2 ^ (L / 4 + 2) := by
      have hsucc : 2 ^ (L / 4 + 2) = 2 ^ (L / 4 + 1) * 2 := Nat.pow_succ 2 (L / 4 + 1)
      omega
    omega
  -- Bound `krD n`, `krQ0 n`, and `amoB n k₁`
  have hD_le : krD n ≤ 2 ^ (q + 6) := by
    calc krD n = 2 ^ 6 * L := by dsimp only [krD]; ring
      _ ≤ 2 ^ 6 * 2 ^ q := Nat.mul_le_mul_left _ hL_le_2q
      _ = 2 ^ (6 + q) := (Nat.pow_add 2 6 q).symm
      _ = 2 ^ (q + 6) := by congr 1; omega
  have hQ0_le : krQ0 n ≤ 2 ^ (7 * q) := by
    have hL3 : L ^ 3 ≤ (2 ^ q) ^ 3 := Nat.pow_le_pow_left hL_le_2q 3
    calc krQ0 n = 2 ^ 19 * L ^ 3 := by dsimp only [krQ0, krD]; ring
      _ ≤ 2 ^ 19 * (2 ^ q) ^ 3 := Nat.mul_le_mul_left _ hL3
      _ = 2 ^ 19 * 2 ^ (3 * q) := by rw [← Nat.pow_mul, Nat.mul_comm q 3]
      _ = 2 ^ (19 + 3 * q) := (Nat.pow_add 2 19 (3 * q)).symm
      _ ≤ 2 ^ (7 * q) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hQ0_pow : (krQ0 n) ^ k₁ ≤ 2 ^ (7 * q * k₁) := by
    calc (krQ0 n) ^ k₁ ≤ (2 ^ (7 * q)) ^ k₁ := Nat.pow_le_pow_left hQ0_le k₁
      _ = 2 ^ (7 * q * k₁) := (Nat.pow_mul 2 (7 * q) k₁).symm
  have hB_le : amoB n k₁ ≤ 2 ^ (10 * q * k₁) := by
    have hL11 : L + 11 ≤ 2 ^ (q + 1) := by
      calc L + 11 ≤ 2 * L := by omega
        _ ≤ 2 * 2 ^ q := Nat.mul_le_mul_left 2 hL_le_2q
        _ = 2 ^ (q + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hprod : k₁ * (L + 11) * (krQ0 n) ^ k₁ ≤
        2 ^ q * 2 ^ (q + 1) * 2 ^ (7 * q * k₁) :=
      Nat.mul_le_mul (Nat.mul_le_mul hk1_le_2q hL11) hQ0_pow
    have hpos : 1 ≤ 2 ^ q * 2 ^ (q + 1) * 2 ^ (7 * q * k₁) :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos Nat.zero_lt_two) (Nat.pow_pos Nat.zero_lt_two))
        (Nat.pow_pos Nat.zero_lt_two)
    have h1 : amoB n k₁ ≤ 2 * (2 ^ q * 2 ^ (q + 1) * 2 ^ (7 * q * k₁)) := by
      change 1 + k₁ * (L + 11) * (krQ0 n) ^ k₁ ≤ _
      omega
    have h2 : 2 * (2 ^ q * 2 ^ (q + 1) * 2 ^ (7 * q * k₁)) =
        2 ^ (2 * q + 2 + 7 * q * k₁) := by
      calc 2 * (2 ^ q * 2 ^ (q + 1) * 2 ^ (7 * q * k₁))
          = 2 ^ 1 * (2 ^ (q + (q + 1)) * 2 ^ (7 * q * k₁)) := by rw [Nat.pow_one, ← Nat.pow_add]
        _ = 2 ^ 1 * 2 ^ (q + (q + 1) + 7 * q * k₁) := by rw [← Nat.pow_add]
        _ = 2 ^ (1 + (q + (q + 1) + 7 * q * k₁)) := (Nat.pow_add 2 1 _).symm
        _ = 2 ^ (2 * q + 2 + 7 * q * k₁) := by congr 1; omega
    have hexp : 2 * q + 2 + 7 * q * k₁ ≤ 10 * q * k₁ := by
      have h3 : 3 * q ≤ 3 * q * k₁ := Nat.le_mul_of_pos_right (3 * q) hk1
      have h10 : 3 * q * k₁ + 7 * q * k₁ = 10 * q * k₁ := by ring
      omega
    exact Nat.le_trans h1 (h2 ▸ Nat.pow_le_pow_right Nat.zero_lt_two hexp)
  have hB_pow : (amoB n k₁) ^ k₁ ≤ 2 ^ (10 * q * k₁ ^ 2) := by
    calc (amoB n k₁) ^ k₁ ≤ (2 ^ (10 * q * k₁)) ^ k₁ := Nat.pow_le_pow_left hB_le k₁
      _ = 2 ^ (10 * q * k₁ * k₁) := (Nat.pow_mul 2 (10 * q * k₁) k₁).symm
      _ = 2 ^ (10 * q * k₁ ^ 2) := by congr 1; rw [Nat.pow_two]; ring
  have hH_le : 3 * amoHeightBound n k₁ (s₀ + 1) ≤ 2 ^ (L - 8) := by
    have hhb := amoHeightBound_le n k₁ (s₀ + 1)
    have h3 : 3 * amoHeightBound n k₁ (s₀ + 1) ≤
        54 * (k₁ * k₁) * (krQ0 n) ^ k₁ * (amoB n k₁) ^ k₁ * krD n * (s₀ + 1 + 8) := by
      calc 3 * amoHeightBound n k₁ (s₀ + 1)
          ≤ 3 * (k₁ * k₁ * (krQ0 n) ^ k₁ * (amoB n k₁) ^ k₁ * (18 * krD n) * (s₀ + 1 + 8)) :=
            Nat.mul_le_mul_left 3 hhb
        _ = 54 * (k₁ * k₁) * (krQ0 n) ^ k₁ * (amoB n k₁) ^ k₁ * krD n * (s₀ + 1 + 8) := by ring
    have h54 : 54 ≤ 2 ^ 6 := by decide
    have hk2 : k₁ * k₁ ≤ 2 ^ (2 * q) := by
      calc k₁ * k₁ ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul hk1_le_2q hk1_le_2q
        _ = 2 ^ (q + q) := (Nat.pow_add 2 q q).symm
        _ = 2 ^ (2 * q) := by congr 1; omega
    have hprod : 54 * (k₁ * k₁) * (krQ0 n) ^ k₁ * (amoB n k₁) ^ k₁ * krD n * (s₀ + 1 + 8) ≤
        2 ^ 6 * 2 ^ (2 * q) * 2 ^ (7 * q * k₁) * 2 ^ (10 * q * k₁ ^ 2) *
          2 ^ (q + 6) * 2 ^ (L / 4 + 2) :=
      Nat.mul_le_mul
        (Nat.mul_le_mul
          (Nat.mul_le_mul
            (Nat.mul_le_mul (Nat.mul_le_mul h54 hk2) hQ0_pow) hB_pow) hD_le) hs0_add9
    have hpow_comb :
        2 ^ 6 * 2 ^ (2 * q) * 2 ^ (7 * q * k₁) * 2 ^ (10 * q * k₁ ^ 2) *
          2 ^ (q + 6) * 2 ^ (L / 4 + 2) =
        2 ^ (14 + 3 * q + 7 * q * k₁ + 10 * q * k₁ ^ 2 + L / 4) := by
      repeat rw [← Nat.pow_add]
      congr 1; omega
    have hexp_le : 14 + 3 * q + 7 * q * k₁ + 10 * q * k₁ ^ 2 + L / 4 ≤ L - 8 := by
      have h7 : 7 * q * k₁ ≤ 7 * q * k₁ ^ 2 := Nat.mul_le_mul_left (7 * q) hk1_le_sq
      have h6 : 6 * q ≤ 6 * q * k₁ ^ 2 := Nat.le_mul_of_pos_right (6 * q) hk1_sq
      have h23 : 23 * (q * k₁ ^ 2) ≤ L / 2 := by
        have hcomm : 64 * (q * k₁ ^ 2) ≤ L := by
          have : 64 * (q * k₁ ^ 2) = 64 * k₁ ^ 2 * q := by ring
          rw [this]; exact hk
        omega
      have hsum : 14 + 3 * q + 7 * q * k₁ + 10 * q * k₁ ^ 2 ≤ 23 * (q * k₁ ^ 2) := by
        have h14 : 14 ≤ 3 * q := by omega
        calc 14 + 3 * q + 7 * q * k₁ + 10 * q * k₁ ^ 2
            ≤ 6 * q + 7 * q * k₁ ^ 2 + 10 * q * k₁ ^ 2 := by omega
          _ ≤ 6 * q * k₁ ^ 2 + 7 * q * k₁ ^ 2 + 10 * q * k₁ ^ 2 := by omega
          _ = 23 * (q * k₁ ^ 2) := by ring
      omega
    exact Nat.le_trans h3 (Nat.le_trans hprod (hpow_comb ▸
      Nat.pow_le_pow_right Nat.zero_lt_two hexp_le))
  refine ⟨hk_lt_2D, ?_⟩
  have hmax : 3 * max (2 * krD n) (amoHeightBound n k₁ (s₀ + 1)) ≤ 2 ^ (L - 8) := by
    by_cases hle : 2 * krD n ≤ amoHeightBound n k₁ (s₀ + 1)
    · rw [Nat.max_eq_right hle]; exact hH_le
    · rw [Nat.max_eq_left (Nat.le_of_not_le hle)]; exact h6D
  exact Nat.le_trans hmax h2pow_le_div96

/-- **Unconditional Growing-`k` Exponential `Res(k)` Lower Bound on `relWPHPCNF (2 * n) r n`
(`amo_relWPHP_resK_growing_k_exp_lb`):**
For every `n ≥ 2 ^ 20`, every resting universe size `r ≥ 2 * n`, and every conjunction width `k`
up to `Ω(√(log n / log log n))` (explicitly
`64 * (max k 1) ^ 2 * ceilLog2 (ceilLog2 n) ≤ ceilLog2 n`), every `Res(k)` refutation
`π : ResKProof k (relWPHPCNF (2 * n) r n)` has symbol size strictly greater than
`2 ^ (natRoot 4 n)`. -/
theorem amo_relWPHP_resK_growing_k_exp_lb {n r k : Nat} (hn : 2 ^ 20 ≤ n) (hr : 2 * n ≤ r)
    (hk : 64 * (max k 1) ^ 2 * ceilLog2 (ceilLog2 n) ≤ ceilLog2 n)
    (π : ResKProof k (relWPHPCNF (2 * n) r n)) :
    2 ^ (natRoot 4 n) < π.symbolSize := by
  by_contra hnot
  have hle_sym : π.symbolSize ≤ 2 ^ (natRoot 4 n) := Nat.le_of_not_lt hnot
  have hle_line : π.lineCount ≤ 2 ^ (natRoot 4 n) :=
    Nat.le_trans (Nat.le_of_lt π.lineCount_lt_symbolSize) hle_sym
  obtain ⟨G⟩ := exists_sparseWPHPGraph n hn
  obtain ⟨hk_lt, hwidth_le⟩ := amoHeightBound_le_n_div_96 hn hk
  obtain ⟨u, _, hGood, δ, hδ_le⟩ :=
    amo_resK_to_narrow_dagRes hn hr G hk_lt π hle_line
  have hδ_gt : n / 96 < δ.width := wphp_goodHole_dagRes_width_lower_bound hn G hGood δ
  omega

/-- **Unconditional Exponential `Res(k)` Lower Bound on `relWPHPCNF (2 * n) r n`
(`amo_relWPHP_resK_exp_lb`):**
Public umbrella alias for `amo_relWPHP_resK_growing_k_exp_lb`: for every `n ≥ 2 ^ 20`, every
resting universe `r ≥ 2 * n`, and every conjunction width `k` satisfying
`64 * (max k 1) ^ 2 * ceilLog2 (ceilLog2 n) ≤ ceilLog2 n`, every `Res(k)` refutation of
`relWPHPCNF (2 * n) r n` has symbol size strictly greater than `2 ^ (natRoot 4 n)`. -/
theorem amo_relWPHP_resK_exp_lb {n r k : Nat} (hn : 2 ^ 20 ≤ n) (hr : 2 * n ≤ r)
    (hk : 64 * (max k 1) ^ 2 * ceilLog2 (ceilLog2 n) ≤ ceilLog2 n)
    (π : ResKProof k (relWPHPCNF (2 * n) r n)) :
    2 ^ (natRoot 4 n) < π.symbolSize :=
  amo_relWPHP_resK_growing_k_exp_lb hn hr hk π

/-- Quadratic resting universe (`r = n * n`) instantiation of `amo_relWPHP_resK_growing_k_exp_lb`:
for `n ≥ 2 ^ 20` and `64 * (max k 1) ^ 2 * ceilLog2 (ceilLog2 n) ≤ ceilLog2 n`, every `Res(k)`
refutation of `relWPHPCNF (2 * n) (n * n) n` satisfies `2 ^ (natRoot 4 n) < π.symbolSize`. -/
theorem amo_relWPHP_sq_resK_growing_k_exp_lb {n k : Nat} (hn : 2 ^ 20 ≤ n)
    (hk : 64 * (max k 1) ^ 2 * ceilLog2 (ceilLog2 n) ≤ ceilLog2 n)
    (π : ResKProof k (relWPHPCNF (2 * n) (n * n) n)) :
    2 ^ (natRoot 4 n) < π.symbolSize :=
  amo_relWPHP_resK_growing_k_exp_lb hn (by nlinarith) hk π

/-- Exponential resting universe (`r = 2 ^ n`) instantiation of `amo_relWPHP_resK_growing_k_exp_lb`:
for `n ≥ 2 ^ 20` and `64 * (max k 1) ^ 2 * ceilLog2 (ceilLog2 n) ≤ ceilLog2 n`, every `Res(k)`
refutation of `relWPHPCNF (2 * n) (2 ^ n) n` satisfies `2 ^ (natRoot 4 n) < π.symbolSize`. -/
theorem amo_relWPHP_exp_rest_resK_growing_k_exp_lb {n k : Nat} (hn : 2 ^ 20 ≤ n)
    (hk : 64 * (max k 1) ^ 2 * ceilLog2 (ceilLog2 n) ≤ ceilLog2 n)
    (π : ResKProof k (relWPHPCNF (2 * n) (2 ^ n) n)) :
    2 ^ (natRoot 4 n) < π.symbolSize := by
  have h2n_le : 2 * n ≤ 2 ^ n := by
    have haux : ∀ t : Nat, 2 ≤ t → 2 * t ≤ 2 ^ t := fun t ht => by
      induction t with
      | zero => omega
      | succ t ih =>
          by_cases ht2 : 2 ≤ t
          · have hih := ih ht2
            rw [Nat.pow_succ]; omega
          · have : t = 1 := by omega
            subst this; decide
    exact haux n (by omega)
  exact amo_relWPHP_resK_growing_k_exp_lb hn h2n_le hk π

/-- **Constant-Width Exponential `Res(k)` Lower Bound on `relWPHPCNF m r n` (`n < m ≤ 2 * n`,
`m ≤ r`) (`amo_relWPHP_resK_const_k_exp_lb`):**
For every fixed `k : Nat`, there exists `N₀ ≥ 2 ^ 20` such that for all `n ≥ N₀`, all
`n + 1 ≤ m ≤ 2 * n`, and all resting universes `r ≥ m`, every `Res(k)` refutation
`π : ResKProof k (relWPHPCNF m r n)` satisfies
`2 ^ (natRoot 2 n) < (2 * max n 2 + 2) * π.symbolSize`. -/
theorem amo_relWPHP_resK_const_k_exp_lb (k : Nat) :
    ∃ N₀ : Nat, 2 ^ 20 ≤ N₀ ∧ ∀ (n m r : Nat), N₀ ≤ n → n + 1 ≤ m → m ≤ 2 * n → m ≤ r →
      ∀ (π : ResKProof k (relWPHPCNF m r n)),
        2 ^ (natRoot 2 n) < (2 * max n 2 + 2) * π.symbolSize := by
  obtain ⟨N₀, hN₀, hLB⟩ := krajicek_resK_wphp_lower_bound k
  refine ⟨N₀, hN₀, fun n m r hn hm_lo hm_hi hmr π => ?_⟩
  let col := relWPHP_resK_collapse_to_wphp (by omega : 0 < m) hmr π
  obtain ⟨pi2, hsz2⟩ := resKProof_wphp_mono hm_hi col.1
  have hgt := hLB n hn pi2
  rw [hsz2] at hgt
  exact Nat.lt_of_lt_of_le hgt col.2.2

/-- **Super-Quasipolynomial Constant-Width `Res(k)` Lower Bound on `relWPHPCNF m r n`
(`amo_relWPHP_resK_super_quasipoly`):**
For every fixed `k, C, deg : Nat`, there exists `N₀ ≥ 2 ^ 20` such that for all `n ≥ N₀`, all
`n + 1 ≤ m ≤ 2 * n`, and all `r ≥ m`, every `Res(k)` refutation of `relWPHPCNF m r n` exceeds
`C * 2 ^ ((ceilLog2 n + 2) ^ deg)`. -/
theorem amo_relWPHP_resK_super_quasipoly (k C deg : Nat) :
    ∃ N₀ : Nat, 2 ^ 20 ≤ N₀ ∧ ∀ (n m r : Nat), N₀ ≤ n → n + 1 ≤ m → m ≤ 2 * n → m ≤ r →
      ∀ (π : ResKProof k (relWPHPCNF m r n)),
        C * 2 ^ ((ceilLog2 n + 2) ^ deg) < π.symbolSize := by
  let deg' := max deg 1
  obtain ⟨N₀, hN₀, hLB⟩ := krajicek_resK_wphp_beats_exp_polylog k (8 * (C + 1)) 2 deg'
  refine ⟨N₀, hN₀, fun n m r hn hm_lo hm_hi hmr π => ?_⟩
  have hn20 : 2 ^ 20 ≤ n := Nat.le_trans hN₀ hn
  let col := relWPHP_resK_collapse_to_wphp (by omega : 0 < m) hmr π
  obtain ⟨pi2, hsz2⟩ := resKProof_wphp_mono hm_hi col.1
  have hgt := hLB n hn pi2
  rw [hsz2] at hgt
  have hcol_gt : 8 * (C + 1) * 2 ^ (2 * (ceilLog2 n + 2) ^ deg') <
      (2 * max n 2 + 2) * π.symbolSize := Nat.lt_of_lt_of_le hgt col.2.2
  have hn_le_2pow : 2 * max n 2 + 2 ≤ 8 * 2 ^ ((ceilLog2 n + 2) ^ deg') := by
    have hmax : max n 2 = n := Nat.max_eq_left (by omega)
    rw [hmax]
    have h1 : n ≤ 2 ^ ceilLog2 n := le_two_pow_ceilLog2 n (by omega)
    have h2 : ceilLog2 n ≤ (ceilLog2 n + 2) ^ deg' := by
      have hge1 : 1 ≤ deg' := Nat.le_max_right deg 1
      calc ceilLog2 n ≤ ceilLog2 n + 2 := by omega
        _ = (ceilLog2 n + 2) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (ceilLog2 n + 2) ^ deg' := Nat.pow_le_pow_right (by omega) hge1
    have h3 : n ≤ 2 ^ ((ceilLog2 n + 2) ^ deg') :=
      Nat.le_trans h1 (Nat.pow_le_pow_right Nat.zero_lt_two h2)
    have hpos : 1 ≤ 2 ^ ((ceilLog2 n + 2) ^ deg') := Nat.one_le_two_pow
    omega
  have hdeg_le : (ceilLog2 n + 2) ^ deg ≤ (ceilLog2 n + 2) ^ deg' :=
    Nat.pow_le_pow_right (by omega) (Nat.le_max_left deg 1)
  have hmul_lt : (2 * max n 2 + 2) * (C * 2 ^ ((ceilLog2 n + 2) ^ deg)) <
      (2 * max n 2 + 2) * π.symbolSize := by
    have hle : (2 * max n 2 + 2) * (C * 2 ^ ((ceilLog2 n + 2) ^ deg)) ≤
        8 * (C + 1) * 2 ^ (2 * (ceilLog2 n + 2) ^ deg') := by
      calc (2 * max n 2 + 2) * (C * 2 ^ ((ceilLog2 n + 2) ^ deg))
          ≤ (8 * 2 ^ ((ceilLog2 n + 2) ^ deg')) * ((C + 1) * 2 ^ ((ceilLog2 n + 2) ^ deg')) :=
            Nat.mul_le_mul hn_le_2pow
              (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right Nat.zero_lt_two hdeg_le))
        _ = 8 * (C + 1) * (2 ^ ((ceilLog2 n + 2) ^ deg') * 2 ^ ((ceilLog2 n + 2) ^ deg')) := by
            ring
        _ = 8 * (C + 1) * 2 ^ (2 * (ceilLog2 n + 2) ^ deg') := by
            rw [← Nat.pow_add]; congr 2; omega
    exact Nat.lt_of_le_of_lt hle hcol_gt
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

/-- **Unbounded-`k` Exponential `Res(k)` Lower Bound on Strict Relativized PHP
(`amo_strictRelWPHP_resK_all_k_exp_lb`):**
For **every** conjunction width `k : Nat` (including `Res(log n)` and `Res(polylog n)`), every
`n ≥ (2 ^ 17) ^ 125`, and every resting universe size `r ≥ n + 1` (including `r = n * n`), every
`Res(k)` refutation `π : ResKProof k (relWPHPCNF (n + 1) r n)` satisfies
`2 ^ (natRoot 125 n / 8) ≤ (2 * max n 2 + 2) * π.symbolSize`. -/
theorem amo_strictRelWPHP_resK_all_k_exp_lb (k n r : Nat)
    (hn : (2 ^ 17) ^ 125 ≤ n) (hr : n + 1 ≤ r)
    (π : ResKProof k (relWPHPCNF (n + 1) r n)) :
    2 ^ (natRoot 125 n / 8) ≤ (2 * max n 2 + 2) * π.symbolSize := by
  let col := relWPHP_resK_collapse_to_php hr π
  exact Nat.le_trans (resK_php_exp_lower_bound k n hn col.1) col.2.2

/-- Strict relativized PHP (`relWPHPCNF (n + 1) r n`) beats every fixed quasipolynomial
`2 ^ (A * (ceilLog2 n + 2) ^ deg)` for **all** conjunction widths `k : Nat` simultaneously. -/
theorem amo_strictRelWPHP_resK_all_k_beats_quasipoly (A deg : Nat) :
    ∃ N₀ : Nat, (2 ^ 17) ^ 125 ≤ N₀ ∧ ∀ (n r k : Nat), N₀ ≤ n → n + 1 ≤ r →
      ∀ (π : ResKProof k (relWPHPCNF (n + 1) r n)),
        2 ^ (A * (ceilLog2 n + 2) ^ deg) < π.symbolSize := by
  let deg' := max deg 1
  let M : Nat := (A + 2) * (2000 ^ deg') + 1
  obtain ⟨Q₀, hQ₀, hpoly⟩ := kr_exists_poly_le_two_pow_forall M deg'
  let N₀ : Nat := max ((2 ^ 17) ^ 125) (2 ^ (125 * (Q₀ + 6) + 1))
  refine ⟨N₀, Nat.le_max_left _ _, fun n r k hn hr π => ?_⟩
  have hn125 : (2 ^ 17) ^ 125 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn_pow : 2 ^ (125 * (Q₀ + 6) + 1) ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hn2 : 2 ≤ n := Nat.le_trans (by decide : 2 ≤ 2 ^ 17)
    (Nat.le_trans (Nat.le_self_pow (by decide : 125 ≠ 0) (2 ^ 17)) hn125)
  let L := ceilLog2 n
  have hL_ge : 125 * (Q₀ + 6) + 1 ≤ L := by
    have hcm := ceilLog2_mono (2 ^ (125 * (Q₀ + 6) + 1)) n hn_pow
    rwa [ceilLog2_two_pow] at hcm
  let q := (L - 1) / 125
  have hq_ge : Q₀ + 6 ≤ q := by dsimp only [q]; omega
  let q' := q - 3
  have hq'_ge_Q0 : Q₀ ≤ q' := by dsimp only [q']; omega
  have hq'20 : 20 ≤ q' := Nat.le_trans hQ₀ hq'_ge_Q0
  have hq_pow : (2 ^ q) ^ 125 < n := by
    have hpred : 2 ^ (L - 1) < n := kr_two_pow_ceilLog2_pred_lt n hn2
    have h125q : 125 * q ≤ L - 1 := by dsimp only [q]; omega
    rw [← Nat.pow_mul, Nat.mul_comm q 125]
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right Nat.zero_lt_two h125q) hpred
  have hroot : 2 ^ q ≤ natRoot 125 n :=
    natRoot_ge_of_pow_le (e := 125) (by decide) (Nat.le_of_lt hq_pow)
  have hroot_div8 : 2 ^ q' ≤ natRoot 125 n / 8 := by
    have hmul : 8 * 2 ^ q' ≤ natRoot 125 n := by
      calc 8 * 2 ^ q' = 2 ^ 3 * 2 ^ q' := by ring
        _ = 2 ^ (3 + q') := (Nat.pow_add 2 3 q').symm
        _ = 2 ^ q := by congr 1; dsimp only [q']; omega
        _ ≤ natRoot 125 n := hroot
    omega
  have hL_le : L + 4 ≤ 2000 * q' := by
    have h1 : L - 1 ≤ 125 * q + 124 := by dsimp only [q]; omega
    have h2 : q ≤ 2 * q' := by dsimp only [q']; omega
    omega
  have hdeg_le : (L + 2) ^ deg ≤ (L + 2) ^ deg' :=
    Nat.pow_le_pow_right (by omega) (Nat.le_max_left deg 1)
  have hpow_deg' : (L + 2) ^ deg' ≤ 2000 ^ deg' * q' ^ deg' := by
    calc (L + 2) ^ deg' ≤ (2000 * q') ^ deg' := Nat.pow_le_pow_left (by omega) deg'
      _ = 2000 ^ deg' * q' ^ deg' := Nat.mul_pow 2000 q' deg'
  have hq'_le_pow : q' ≤ q' ^ deg' := by
    have hd1 : 1 ≤ deg' := Nat.le_max_right deg 1
    calc q' = q' ^ 1 := (Nat.pow_one q').symm
      _ ≤ q' ^ deg' := Nat.pow_le_pow_right (by omega) hd1
  have h2000_le : 2000 ≤ 2000 ^ deg' := by
    have hd1 : 1 ≤ deg' := Nat.le_max_right deg 1
    calc 2000 = 2000 ^ 1 := (Nat.pow_one 2000).symm
      _ ≤ 2000 ^ deg' := Nat.pow_le_pow_right (by decide) hd1
  have hlin : (L + 4) + A * (L + 2) ^ deg ≤ 800 * M * q' ^ deg' := by
    have hA_le : A * (L + 2) ^ deg ≤ A * 2000 ^ deg' * q' ^ deg' := by
      calc A * (L + 2) ^ deg ≤ A * (L + 2) ^ deg' := Nat.mul_le_mul_left A hdeg_le
        _ ≤ A * (2000 ^ deg' * q' ^ deg') := Nat.mul_le_mul_left A hpow_deg'
        _ = A * 2000 ^ deg' * q' ^ deg' := (Nat.mul_assoc _ _ _).symm
    have hL4_le : L + 4 ≤ 2000 ^ deg' * q' ^ deg' :=
      Nat.le_trans hL_le (Nat.mul_le_mul h2000_le hq'_le_pow)
    have hM_ge : (A + 1) * 2000 ^ deg' ≤ 800 * M := by dsimp only [M]; nlinarith
    calc (L + 4) + A * (L + 2) ^ deg
        ≤ 2000 ^ deg' * q' ^ deg' + A * 2000 ^ deg' * q' ^ deg' := Nat.add_le_add hL4_le hA_le
      _ = (A + 1) * 2000 ^ deg' * q' ^ deg' := by ring
      _ ≤ 800 * M * q' ^ deg' := Nat.mul_le_mul_right _ hM_ge
  have hsq : 800 * M * q' ^ deg' ≤ (800 * M * q' ^ deg') ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_self _
  have hpoly_q' : (800 * M * q' ^ deg') ^ 2 ≤ 2 ^ (q' - 1) := hpoly q' hq'_ge_Q0
  have hexp_lt : (L + 3) + A * (L + 2) ^ deg < natRoot 125 n / 8 := by
    have h2lt : 2 ^ (q' - 1) ≤ 2 ^ q' := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    omega
  have hn_le_2L3 : 2 * max n 2 + 2 ≤ 2 ^ (L + 3) := by
    have hmax : max n 2 = n := Nat.max_eq_left hn2
    rw [hmax]
    have h1 : n ≤ 2 ^ L := le_two_pow_ceilLog2 n (by omega)
    have h2 : 2 ^ (L + 3) = 8 * 2 ^ L := by
      rw [Nat.pow_add]; ring
    omega
  have hbound : (2 * max n 2 + 2) * 2 ^ (A * (L + 2) ^ deg) < 2 ^ (natRoot 125 n / 8) := by
    calc (2 * max n 2 + 2) * 2 ^ (A * (L + 2) ^ deg)
        ≤ 2 ^ (L + 3) * 2 ^ (A * (L + 2) ^ deg) := Nat.mul_le_mul_right _ hn_le_2L3
      _ = 2 ^ ((L + 3) + A * (L + 2) ^ deg) := (Nat.pow_add 2 (L + 3) _).symm
      _ < 2 ^ (natRoot 125 n / 8) := Nat.pow_lt_pow_right (by decide : 1 < 2) hexp_lt
  have hlb := amo_strictRelWPHP_resK_all_k_exp_lb k n r hn125 hr π
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hbound hlb)

/-! ## Section 3: Relativized vs. Unrelativized `WPHP` Phase Separations -/

/-- **Sharp Relativized vs. Unrelativized `WPHP` Phase Separation
(`relWPHP_vs_unrelWPHP_resK_separation`):**
1. Unrelativized `wphpSurplusCNF (n * n) n` admits quasi-polynomial `Res(ceilLog2 n + 2)` and
   depth-`1` `AC⁰`-Frege refutations (`mpw_wphpSq_resLog`, `mpw_wphpSq_quasipoly_ac0Frege`), and
   `wphpSurplusCNF (2 * n) n` admits quasi-polynomial `Res((ceilLog2 n + 2) ^ 2)` and depth-`4`
   `AC⁰`-Frege refutations (`mpw_wphp2n_quasipoly_resPolylog`, `mpw_wphp2n_quasipoly_ac0Frege`).
2. By contrast, relativized `relWPHPCNF (2 * n) r n` (for every `r ≥ 2 * n`, including
   `r = n * n` and `r = 2 ^ n`) requires exponential size `> 2 ^ (natRoot 4 n)` in `Res(k)` for
   all growing conjunction widths `k` up to `64 * (max k 1) ^ 2 * ceilLog2 (ceilLog2 n) ≤ ceilLog2 n`,
   and beats every quasipolynomial `C * 2 ^ ((ceilLog2 n + 2) ^ deg)` for every fixed `k` across
   all `n + 1 ≤ m ≤ 2 * n`. -/
theorem relWPHP_vs_unrelWPHP_resK_separation :
    (∀ n : Nat, 2 ≤ n →
      (∃ π : ResKProof (ceilLog2 n + 2) (wphpSurplusCNF (n * n) n),
        π.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2)) ∧
      (∃ π : AC0FregeRefutation (wphpSurplusCNF (n * n) n) 1,
        π.symbolSize ≤ 2 ^ (108 * (ceilLog2 n + 2) ^ 2)) ∧
      (∃ π : ResKProof ((ceilLog2 n + 2) ^ 2) (wphpSurplusCNF (2 * n) n),
        π.symbolSize ≤ 2 ^ (32 * (ceilLog2 n + 2) ^ 3)) ∧
      (∃ π : AC0FregeRefutation (wphpSurplusCNF (2 * n) n) 4,
        π.symbolSize ≤ 2 ^ (124 * (ceilLog2 n + 2) ^ 2))) ∧
    (∀ n r k : Nat, 2 ^ 20 ≤ n → 2 * n ≤ r →
      64 * (max k 1) ^ 2 * ceilLog2 (ceilLog2 n) ≤ ceilLog2 n →
      ∀ π : ResKProof k (relWPHPCNF (2 * n) r n), 2 ^ (natRoot 4 n) < π.symbolSize) ∧
    (∀ k C deg : Nat, ∃ N₀ : Nat, 2 ^ 20 ≤ N₀ ∧
      ∀ n m r : Nat, N₀ ≤ n → n + 1 ≤ m → m ≤ 2 * n → m ≤ r →
        ∀ π : ResKProof k (relWPHPCNF m r n),
          C * 2 ^ ((ceilLog2 n + 2) ^ deg) < π.symbolSize) :=
  ⟨fun n hn => ⟨mpw_wphpSq_resLog n hn, mpw_wphpSq_quasipoly_ac0Frege n hn,
      mpw_wphp2n_quasipoly_resPolylog n hn, mpw_wphp2n_quasipoly_ac0Frege n hn⟩,
    fun _ _ _ hn hr hk π => amo_relWPHP_resK_growing_k_exp_lb hn hr hk π,
    fun k C deg => amo_relWPHP_resK_super_quasipoly k C deg⟩

/-- **Strict Relativized PHP vs. Unrelativized `WPHP` Separation Across All Conjunction Widths
(`relWPHP_strict_vs_unrelWPHP_resPolylog_separation`):**
There exists a threshold `N₀ ≥ (2 ^ 17) ^ 125` such that for every `n ≥ N₀` and every resting
universe `r ≥ n + 1` (including `r = n * n`):
- Unrelativized `wphpSurplusCNF (2 * n) n` has a `Res((ceilLog2 n + 2) ^ 2)` refutation of size
  `≤ 2 ^ (32 * (ceilLog2 n + 2) ^ 3)`, and `wphpSurplusCNF (n * n) n` has a `Res(ceilLog2 n + 2)`
  refutation of size `≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2)`.
- Every `Res(k)` refutation of `relWPHPCNF (n + 1) r n` — for **every** `k : Nat`, including
  `k = ceilLog2 n + 2` and `k = (ceilLog2 n + 2) ^ 2` — strictly exceeds
  `2 ^ (32 * (ceilLog2 n + 2) ^ 3)` and `2 ^ (124 * (ceilLog2 n + 2) ^ 2)`. -/
theorem relWPHP_strict_vs_unrelWPHP_resPolylog_separation :
    ∃ N₀ : Nat, (2 ^ 17) ^ 125 ≤ N₀ ∧ ∀ (n r : Nat), N₀ ≤ n → n + 1 ≤ r →
      (∃ π : ResKProof ((ceilLog2 n + 2) ^ 2) (wphpSurplusCNF (2 * n) n),
        π.symbolSize ≤ 2 ^ (32 * (ceilLog2 n + 2) ^ 3)) ∧
      (∃ π : ResKProof (ceilLog2 n + 2) (wphpSurplusCNF (n * n) n),
        π.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2)) ∧
      (∀ (k : Nat) (π : ResKProof k (relWPHPCNF (n + 1) r n)),
        2 ^ (32 * (ceilLog2 n + 2) ^ 3) < π.symbolSize ∧
        2 ^ (124 * (ceilLog2 n + 2) ^ 2) < π.symbolSize) := by
  obtain ⟨N₁, hN₁, h1⟩ := amo_strictRelWPHP_resK_all_k_beats_quasipoly 32 3
  obtain ⟨N₂, hN₂, h2⟩ := amo_strictRelWPHP_resK_all_k_beats_quasipoly 124 2
  refine ⟨max N₁ N₂, Nat.le_trans hN₁ (Nat.le_max_left _ _), fun n r hn hr => ?_⟩
  have hn1 : N₁ ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn2 : N₂ ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hge2 : 2 ≤ n := Nat.le_trans (by decide : 2 ≤ 2 ^ 17)
    (Nat.le_trans (Nat.le_self_pow (by decide : 125 ≠ 0) (2 ^ 17)) (Nat.le_trans hN₁ hn1))
  exact ⟨mpw_wphp2n_quasipoly_resPolylog n hge2, mpw_wphpSq_resLog n hge2,
    fun k π => ⟨h1 n r k hn1 hr π, h2 n r k hn2 hr π⟩⟩

end PNP.AMORelWPHPDNFRefutationLB
