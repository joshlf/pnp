/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KM69CoverabilityTreeCore
import Mathlib.Tactic.FinCases

/-!
# Karp–Miller Decidability Theorems and Sharpness Witnesses

This module proves the three flagship decidability and sharpness theorems of Richard M. Karp and
Raymond E. Miller, *Parallel program schemata*, *Journal of Computer and System Sciences*
3(2):147–195 (May 1969), `doi:10.1016/s0022-0000(69)80011-5`, directly from the finite
coverability tree `kmTree W v₀` constructed in `PNP.KM69CoverabilityTreeCore`:

1. **Flagship Theorem 1 (`km69_coverability_iff_tree_covers` — Exact Coverability):**
   A target marking `t : Fin k → ℕ` is coverable (`∃ v, Reachable W v₀ v ∧ t ≤ v`) if and only
   if some node `m ∈ (kmTree W v₀).nodes` satisfies `embed t ≤ m`.
2. **Flagship Theorem 2 (`km69_place_boundedness_iff_no_omega`, `km69_bounded_iff_no_omega` —
   Exact Place-Boundedness & Global Boundedness):**
   - Coordinate `i` is unbounded (`¬ PlaceBounded W v₀ i`) iff some node `m ∈ (kmTree W v₀).nodes`
     has `m i = ω`.
   - The VAS `(W, v₀)` is globally bounded (`IsBounded W v₀`) iff zero nodes of `kmTree W v₀`
     contain `ω` in any coordinate.
3. **Flagship Theorem 3 (`km69_terminates_iff_no_omega_and_no_cycle`,
   `km69_decidability_and_sharpness_witnesses`,
   `km69_tree_non_elementary_vs_exact_reachability`):**
   - Exact characterization of VAS termination (`¬ HasInfiniteRun W v₀`): a VAS terminates iff
     `kmTree W v₀` has neither any `ω` coordinate nor any duplicate-ancestor cycle.
   - Explicit Boolean decision procedures (`decideCoverable`, `decidePlaceBounded`,
     `decideBounded`, `decideTerminates`) and `Decidable` instances over the finite coverability
     tree, together with purely computable fueled counterparts (`decide*Fuel`).
   - Concrete kernel-checked sharpness witnesses:
     - `pumpVAS2D`: 2D producer–consumer pump whose 3-node coverability tree certifies place `0`
       bounded (`≤ 1`) and place `1` unbounded (`(1, ω)`).
     - `evenCounter1D` (`omega_cover_does_not_imply_exact_reach`): 1D VAS with `v₀ = 0` and
       `W = {+2}` whose coverability tree has `(ω)` covering `1`, yet `1` is not exactly
       reachable — separating Karp–Miller coverability from exact reachability (Mayr–Kosaraju).
     - `tokenRing2D`: bounded yet non-terminating 2D token-conserving net (3 nodes, `ω`-free,
       duplicate cycle).
     - `drainingNet2D`: bounded and terminating 2D draining net (3 nodes, `ω`-free, acyclic).
-/

namespace PNP.KM69DecidabilityAndSharpnessTheorem

open PNP.KM69OmegaMarkingAndVASCore
open PNP.KM69CoverabilityTreeCore

/-! ## Section 1: Flagship Theorem 1 — Exact Coverability -/

/-- **Flagship Theorem 1 (`km69_coverability_iff_tree_covers` — Karp–Miller Exact Coverability
Theorem):**
A target marking `t : Fin k → ℕ` is coverable from `v₀` under transitions `W` if and only if
some node `m ∈ (kmTree W v₀).nodes` satisfies `embed t ≤ m`. -/
theorem km69_coverability_iff_tree_covers {k : ℕ} (W : List (Fin k → ℤ))
    (v₀ t : Fin k → ℕ) :
    Covers W v₀ t ↔ ∃ m ∈ (kmTree W v₀).nodes, embed t ≤ m := by
  constructor
  · rintro ⟨v, hv, htv⟩
    obtain ⟨m, hm, hvm⟩ := kmTree_covers_reachable hv
    exact ⟨m, hm, le_trans ((embed_le_embed_iff t v).mpr htv) hvm⟩
  · rintro ⟨m, hm, htm⟩
    let N : ℕ := Finset.univ.sup t
    obtain ⟨v, hv, hfin, hom⟩ := km69_omega_pump_realizability W v₀ hm N
    refine ⟨v, hv, fun i => ?_⟩
    cases hmi : m i with
    | fin a =>
      have hvi : v i = a := hfin i a hmi
      have hti : t i ≤ a := by
        have hle := htm i
        rw [hmi] at hle
        exact hle
      rw [hvi]
      exact hti
    | omega =>
      have htiN : t i ≤ N := Finset.le_sup (f := t) (Finset.mem_univ i)
      exact le_trans htiN (hom i hmi)

/-- Boolean form of Flagship Theorem 1: `Covers W v₀ t ↔ (kmTree W v₀).coversVec t = true`. -/
theorem km69_coverability_iff_coversVec {k : ℕ} (W : List (Fin k → ℤ))
    (v₀ t : Fin k → ℕ) :
    Covers W v₀ t ↔ (kmTree W v₀).coversVec t = true := by
  rw [km69_coverability_iff_tree_covers, KMTree.coversVec_eq_true_iff]

/-! ## Section 2: Flagship Theorem 2 — Exact Place-Boundedness & Global Boundedness -/

/-- Auxiliary ceiling of coordinate `i` over a list of `OmegaVec k` markings. -/
def coordFinBound {k : ℕ} (ms : List (OmegaVec k)) (i : Fin k) : ℕ :=
  ms.foldl (fun acc m => max acc (m i).toNat) 0

/-- General accumulator monotonicity for `List.foldl (fun acc m => max acc (m i).toNat)`. -/
private theorem le_foldl_max_init {k : ℕ} (ms : List (OmegaVec k)) (i : Fin k) (init : ℕ) :
    init ≤ ms.foldl (fun acc m => max acc (m i).toNat) init := by
  induction ms generalizing init with
  | nil => exact le_rfl
  | cons m rest ih =>
    simp only [List.foldl_cons]
    exact le_trans (Nat.le_max_left init _) (ih _)

/-- Every `m ∈ ms` has `(m i).toNat ≤ coordFinBound ms i`. -/
theorem toNat_le_coordFinBound {k : ℕ} {ms : List (OmegaVec k)} {m : OmegaVec k}
    (hm : m ∈ ms) (i : Fin k) :
    (m i).toNat ≤ coordFinBound ms i := by
  suffices ∀ init : ℕ, (m i).toNat ≤ ms.foldl (fun acc x => max acc (x i).toNat) init from
    this 0
  induction ms with
  | nil => cases hm
  | cons x rest ih =>
    intro init
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | hrest
    · exact le_trans (Nat.le_max_right init _) (le_foldl_max_init rest i _)
    · exact ih hrest (max init (x i).toNat)

/-- **Flagship Theorem 2a (`km69_unbounded_place_iff_omega` — Karp–Miller Exact
Place-Unboundedness):**
Coordinate `i` is unbounded (`¬ PlaceBounded W v₀ i`) if and only if some node
`m ∈ (kmTree W v₀).nodes` has `m i = ω`. -/
theorem km69_unbounded_place_iff_omega {k : ℕ} (W : List (Fin k → ℤ))
    (v₀ : Fin k → ℕ) (i : Fin k) :
    ¬ PlaceBounded W v₀ i ↔ ∃ m ∈ (kmTree W v₀).nodes, m i = NatOmega.omega := by
  constructor
  · intro hunb
    by_contra hno
    push Not at hno
    apply hunb
    refine ⟨coordFinBound (kmTree W v₀).nodes i, fun v hv => ?_⟩
    obtain ⟨m, hm, hvm⟩ := kmTree_covers_reachable hv
    cases hmi : m i with
    | omega => exact False.elim (hno m hm hmi)
    | fin a =>
      have hle : v i ≤ a := by
        have h := hvm i
        rw [hmi] at h
        exact h
      have hbd : a ≤ coordFinBound (kmTree W v₀).nodes i := by
        have h1 := toNat_le_coordFinBound hm i
        simpa only [hmi, NatOmega.toNat] using h1
      exact le_trans hle hbd
  · rintro ⟨m, hm, hmi⟩ ⟨B, hB⟩
    obtain ⟨v, hv, _, hom⟩ := km69_omega_pump_realizability W v₀ hm (B + 1)
    have hge : B + 1 ≤ v i := hom i hmi
    have hle : v i ≤ B := hB v hv
    omega

/-- **Flagship Theorem 2b (`km69_place_boundedness_iff_no_omega` — Karp–Miller Exact
Place-Boundedness):**
Coordinate `i` is place-bounded (`PlaceBounded W v₀ i`) if and only if NO node of `kmTree W v₀`
has `ω` in coordinate `i`. -/
theorem km69_place_boundedness_iff_no_omega {k : ℕ} (W : List (Fin k → ℤ))
    (v₀ : Fin k → ℕ) (i : Fin k) :
    PlaceBounded W v₀ i ↔ ∀ m ∈ (kmTree W v₀).nodes, m i ≠ NatOmega.omega := by
  have h := km69_unbounded_place_iff_omega W v₀ i
  constructor
  · intro hpb m hm hmi
    exact h.mpr ⟨m, hm, hmi⟩ hpb
  · intro hno
    by_contra hunb
    obtain ⟨m, hm, hmi⟩ := h.mp hunb
    exact hno m hm hmi

/-- **Flagship Theorem 2c (`km69_bounded_iff_no_omega` — Karp–Miller Exact Global Boundedness):**
The VAS `(W, v₀)` is globally bounded (`IsBounded W v₀`) if and only if ZERO nodes of
`kmTree W v₀` contain `ω` in any coordinate. -/
theorem km69_bounded_iff_no_omega {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ) :
    IsBounded W v₀ ↔ ∀ m ∈ (kmTree W v₀).nodes, ∀ i : Fin k, m i ≠ NatOmega.omega := by
  constructor
  · intro hb m hm i
    exact (km69_place_boundedness_iff_no_omega W v₀ i).mp (hb i) m hm
  · intro hno i
    exact (km69_place_boundedness_iff_no_omega W v₀ i).mpr fun m hm => hno m hm i

/-- Boolean form of Flagship Theorem 2b: `PlaceBounded W v₀ i ↔ (kmTree W v₀).hasOmegaAt i = false`. -/
theorem km69_place_boundedness_iff_hasOmegaAt_false {k : ℕ} (W : List (Fin k → ℤ))
    (v₀ : Fin k → ℕ) (i : Fin k) :
    PlaceBounded W v₀ i ↔ (kmTree W v₀).hasOmegaAt i = false := by
  rw [km69_place_boundedness_iff_no_omega]
  cases h : (kmTree W v₀).hasOmegaAt i with
  | true =>
    simp only [Bool.true_eq_false, iff_false, not_forall, Classical.not_not]
    obtain ⟨m, hm, hmi⟩ := (KMTree.hasOmegaAt_eq_true_iff _ _).mp h
    exact ⟨m, hm, hmi⟩
  | false =>
    simp only [iff_true]
    intro m hm hmi
    have ht : (kmTree W v₀).hasOmegaAt i = true :=
      (KMTree.hasOmegaAt_eq_true_iff _ _).mpr ⟨m, hm, hmi⟩
    rw [h] at ht
    cases ht

/-- Boolean form of Flagship Theorem 2c: `IsBounded W v₀ ↔ (kmTree W v₀).hasAnyOmega = false`. -/
theorem km69_bounded_iff_hasAnyOmega_false {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ) :
    IsBounded W v₀ ↔ (kmTree W v₀).hasAnyOmega = false := by
  rw [km69_bounded_iff_no_omega]
  cases h : (kmTree W v₀).hasAnyOmega with
  | true =>
    simp only [Bool.true_eq_false, iff_false]
    intro hall
    obtain ⟨m, hm, i, hmi⟩ := (KMTree.hasAnyOmega_eq_true_iff _).mp h
    exact hall m hm i hmi
  | false =>
    simp only [iff_true]
    intro m hm i hmi
    have ht : (kmTree W v₀).hasAnyOmega = true :=
      (KMTree.hasAnyOmega_eq_true_iff _).mpr ⟨m, hm, i, hmi⟩
    rw [h] at ht
    cases ht

/-! ## Section 3: Exact VAS Termination Characterization -/

/-- A VAS `(W, v₀)` admits an infinite firing run iff there exist infinite sequences of markings
`v : ℕ → Fin k → ℕ` and transitions `w : ℕ → Fin k → ℤ` starting at `v 0 = v₀` where every
step fires an enabled transition in `W`. -/
def HasInfiniteRun {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ) : Prop :=
  ∃ (v : ℕ → Fin k → ℕ) (w : ℕ → Fin k → ℤ),
    v 0 = v₀ ∧ ∀ n, w n ∈ W ∧ Enabled (v n) (w n) ∧ v (n + 1) = applyTrans (v n) (w n)

/-- A VAS `(W, v₀)` terminates iff it admits no infinite firing run. -/
def Terminates {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ) : Prop :=
  ¬ HasInfiniteRun W v₀

/-- Evaluates a finite prefix of a transition list from a starting marking. -/
def runPrefix {k : ℕ} (u : Fin k → ℕ) (seq : List (Fin k → ℤ)) : ℕ → Fin k → ℕ
  | 0 => u
  | n + 1 =>
    match seq with
    | [] => u
    | w :: ws => runPrefix (applyTrans u w) ws n

/-- Running `runPrefix` for the full length of `seq` reaches the target marking `v`. -/
private theorem runPrefix_length_eq {k : ℕ} {W : List (Fin k → ℤ)}
    {u v : Fin k → ℕ} {seq : List (Fin k → ℤ)} (hf : Fires W u seq v) :
    runPrefix u seq seq.length = v := by
  induction hf with
  | nil u => rfl
  | cons _ _ _ ih => exact ih

/-- Each step `r < seq.length` of `runPrefix` fires `seq[r]` cleanly. -/
private theorem runPrefix_step {k : ℕ} {W : List (Fin k → ℤ)}
    {u v : Fin k → ℕ} {seq : List (Fin k → ℤ)} (hf : Fires W u seq v) :
    ∀ (r : ℕ) (hr : r < seq.length),
      seq[r] ∈ W ∧
      Enabled (runPrefix u seq r) seq[r] ∧
      runPrefix u seq (r + 1) = applyTrans (runPrefix u seq r) seq[r] := by
  induction hf with
  | nil u => intro r hr; simp at hr
  | @cons u' v' w' ws' hw hen hrest ih =>
    intro r hr
    cases r with
    | zero =>
      exact ⟨hw, hen, by simp [runPrefix]⟩
    | succ r' =>
      have hr' : r' < ws'.length := by simp at hr; omega
      exact ih r' hr'

/-- Any infinite run yields valid finite firing sequences of arbitrary length `L`. -/
private theorem fires_of_infiniteRun {k : ℕ} {W : List (Fin k → ℤ)} {v₀ : Fin k → ℕ}
    {v : ℕ → Fin k → ℕ} {w : ℕ → Fin k → ℤ}
    (h0 : v 0 = v₀)
    (hstep : ∀ n, w n ∈ W ∧ Enabled (v n) (w n) ∧ v (n + 1) = applyTrans (v n) (w n)) :
    ∀ L : ℕ, ∃ seq : List (Fin k → ℤ), seq.length = L ∧ Fires W v₀ seq (v L) := by
  intro L
  induction L with
  | zero =>
    rw [h0]
    exact ⟨[], rfl, Fires.nil v₀⟩
  | succ L ih =>
    obtain ⟨seq, hlen, hf⟩ := ih
    rcases hstep L with ⟨hw, hen, hnext⟩
    refine ⟨seq ++ [w L], by simp [hlen], ?_⟩
    rw [hnext]
    exact hf.append (Fires.single hw hen)

/-- **Self-Covering Loop Produces an Infinite Run:**
If a reachable marking `u` admits a nonempty firing sequence `seq` to a marking `v` with
`u ≤ v`, then `(W, v₀)` admits an infinite firing run. -/
theorem hasInfiniteRun_of_nonempty_pump {k : ℕ} {W : List (Fin k → ℤ)} {v₀ u v : Fin k → ℕ}
    {seq : List (Fin k → ℤ)} (hreach : Reachable W v₀ u) (hf : Fires W u seq v)
    (hne : seq ≠ []) (hle : u ≤ v) :
    HasInfiniteRun W v₀ := by
  rcases hreach with ⟨s₀, hs₀⟩
  have hlen_pos : 0 < seq.length := List.length_pos_of_ne_nil hne
  let L₀ : ℕ := s₀.length
  let L : ℕ := seq.length
  let state : ℕ → Fin k → ℕ := fun n =>
    if n < L₀ then
      runPrefix v₀ s₀ n
    else
      let q := (n - L₀) / L
      let r := (n - L₀) % L
      fun i => runPrefix u seq r i + q * (v i - u i)
  let trans : ℕ → Fin k → ℤ := fun n =>
    if hn : n < L₀ then
      s₀[n]
    else
      seq[(n - L₀) % L]'(Nat.mod_lt _ hlen_pos)
  refine ⟨state, trans, ?_, fun n => ?_⟩
  · dsimp only [state]
    by_cases h0 : 0 < L₀
    · simp [h0, runPrefix]
    · have hL0 : L₀ = 0 := by omega
      have hs0_nil : s₀ = [] := List.eq_nil_of_length_eq_zero hL0
      subst hs0_nil
      cases hs₀
      simp [h0, runPrefix]
  · by_cases hn : n < L₀
    · have hst := runPrefix_step hs₀ n hn
      have hsn : state n = runPrefix v₀ s₀ n := by simp [state, hn]
      have htn : trans n = s₀[n] := by simp [trans, hn]
      rw [hsn, htn]
      refine ⟨hst.1, hst.2.1, ?_⟩
      by_cases hn1 : n + 1 < L₀
      · simp only [state, hn1, ↓reduceIte]
        exact hst.2.2
      · have hne_eq : n + 1 = L₀ := by omega
        simp only [state, hne_eq, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, Nat.zero_div,
          Nat.zero_mod, Nat.zero_mul, Nat.add_zero, runPrefix]
        have hfin : runPrefix v₀ s₀ (n + 1) = u := by
          rw [hne_eq]
          exact runPrefix_length_eq hs₀
        exact hfin.symm.trans hst.2.2
    · have hge : L₀ ≤ n := by omega
      have hn1_not : ¬ (n + 1 < L₀) := by omega
      let q := (n - L₀) / L
      let r := (n - L₀) % L
      have hr : r < L := Nat.mod_lt _ hlen_pos
      have hst := runPrefix_step hf r hr
      have hsn : state n = fun i => runPrefix u seq r i + q * (v i - u i) := by
        simp [state, hn, q, r]
      have htn : trans n = seq[r]'hr := by simp [trans, hn, r]
      rw [hsn, htn]
      have hen' : Enabled (fun i => runPrefix u seq r i + q * (v i - u i)) (seq[r]'hr) :=
        hst.2.1.add_right
      refine ⟨hst.1, hen', ?_⟩
      rw [applyTrans_add_right hst.2.1, ← hst.2.2]
      simp only [state, hn1_not, ↓reduceIte]
      have hsub : n + 1 - L₀ = (n - L₀) + 1 := by omega
      rw [hsub]
      by_cases hwrap : r + 1 < L
      · have hdiv : ((n - L₀) + 1) / L = q := by
          have hdecomp : n - L₀ = L * q + r := (Nat.div_add_mod (n - L₀) L).symm
          have hadd : (n - L₀) + 1 = (r + 1) + L * q := by omega
          rw [hadd, Nat.add_mul_div_left _ _ hlen_pos, Nat.div_eq_of_lt hwrap, Nat.zero_add]
        have hmod : ((n - L₀) + 1) % L = r + 1 := by
          have hdecomp : n - L₀ = L * q + r := (Nat.div_add_mod (n - L₀) L).symm
          have hadd : (n - L₀) + 1 = (r + 1) + L * q := by omega
          rw [hadd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hwrap]
        rw [hdiv, hmod]
      · have hr_eq : r + 1 = L := by omega
        have hdiv : ((n - L₀) + 1) / L = q + 1 := by
          have hdecomp : n - L₀ = L * q + r := (Nat.div_add_mod (n - L₀) L).symm
          have hadd : (n - L₀) + 1 = L * (q + 1) := by rw [Nat.mul_succ]; omega
          rw [hadd, Nat.mul_div_cancel_left _ hlen_pos]
        have hmod : ((n - L₀) + 1) % L = 0 := by
          have hdecomp : n - L₀ = L * q + r := (Nat.div_add_mod (n - L₀) L).symm
          have hadd : (n - L₀) + 1 = L * (q + 1) := by rw [Nat.mul_succ]; omega
          rw [hadd, Nat.mul_mod_right]
        rw [hdiv, hmod]
        funext i
        have hend : runPrefix u seq (r + 1) = v := by
          rw [hr_eq]
          exact runPrefix_length_eq hf
        rw [hend]
        simp only [runPrefix, Nat.succ_mul]
        have hi : u i ≤ v i := hle i
        omega

/-- Dichotomy on every `InKMTree` position: either the VAS already admits a nonempty
self-covering pump loop, or the node and all its strict ancestors are concrete finite embeddings
connected by nonempty firing paths. -/
private theorem inKMTree_pump_or_concrete {k : ℕ} {W : List (Fin k → ℤ)} {v₀ : Fin k → ℕ}
    {m : OmegaVec k} {anc : List (OmegaVec k)} (h : InKMTree W v₀ m anc) :
    (∃ u seq v, Reachable W v₀ u ∧ Fires W u seq v ∧ seq ≠ [] ∧ u ≤ v) ∨
    (∃ v : Fin k → ℕ, m = embed v ∧ Reachable W v₀ v ∧
      ∀ a ∈ anc, ∃ u seq, a = embed u ∧ Reachable W v₀ u ∧ Fires W u seq v ∧ seq ≠ []) := by
  induction h with
  | root =>
    exact Or.inr ⟨v₀, rfl, Reachable.refl W v₀, fun a ha => by cases ha⟩
  | @child m' anc' w' hprev hnot hw hen ih =>
    rcases ih with hpump | ⟨v, rfl, hv_reach, hanc⟩
    · exact Or.inl hpump
    · have hven : Enabled v w' := (omegaEnabled_embed_iff v w').mp hen
      let v' := applyTrans v w'
      have hv'_reach : Reachable W v₀ v' := hv_reach.step hw hven
      have hanc' : ∀ a ∈ embed v :: anc', ∃ u seq,
          a = embed u ∧ Reachable W v₀ u ∧ Fires W u seq v' ∧ seq ≠ [] := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact ⟨v, [w'], rfl, hv_reach, Fires.single hw hven, List.cons_ne_nil _ _⟩
        · obtain ⟨u, seq, rfl, hu_reach, huseq, hne⟩ := hanc a ha'
          exact ⟨u, seq ++ [w'], rfl, hu_reach, huseq.append (Fires.single hw hven),
            List.append_ne_nil_of_left_ne_nil hne _⟩
      by_cases hdom : ∃ a ∈ embed v :: anc', a ≤ embed v'
      · rcases hdom with ⟨a, ha, hale⟩
        obtain ⟨u, seq, rfl, hu_reach, huseq, hne⟩ := hanc' a ha
        exact Or.inl ⟨u, seq, v', hu_reach, huseq, hne, (embed_le_embed_iff u v').mp hale⟩
      · right
        have hacc : accelerate (embed v :: anc') (omegaStep (embed v) w') = embed v' := by
          funext i
          rw [omegaStep_embed]
          change accelerate (embed v :: anc') (embed v') i = embed v' i
          unfold accelerate
          have hno : ¬ ∃ a ∈ embed v :: anc', a ≤ embed v' ∧ a i < embed v' i := by
            rintro ⟨a, ha, hale, _⟩
            exact hdom ⟨a, ha, hale⟩
          simp only [hno, ↓reduceIte]
        exact ⟨v', hacc, hv'_reach, hanc'⟩

/-- Every node label `m ∈ (kmTree W v₀).nodes` arises at some `InKMTree W v₀ m anc` position. -/
private theorem exists_inKMTree_of_mem_nodes {k : ℕ} {W : List (Fin k → ℤ)} {v₀ : Fin k → ℕ} :
    ∀ st : OmegaVec k × List (OmegaVec k),
      InKMTree W v₀ st.1 st.2 →
      ∀ x ∈ (kmTreeAux W st).nodes, ∃ anc_x, InKMTree W v₀ x anc_x := by
  intro st
  refine WellFounded.induction (kmChild_wf W) st (C := fun s =>
    InKMTree W v₀ s.1 s.2 →
    ∀ x ∈ (kmTreeAux W s).nodes, ∃ anc_x, InKMTree W v₀ x anc_x) ?_
  rintro ⟨m, anc⟩ ih hpos x hx
  rw [kmTreeAux_eq] at hx
  split_ifs at hx with hmem
  · rw [KMTree.mem_nodes_node_iff] at hx
    rcases hx with rfl | ⟨p, hp, _⟩
    · exact ⟨anc, hpos⟩
    · cases hp
  · rw [KMTree.mem_nodes_node_iff] at hx
    rcases hx with rfl | ⟨⟨w, t⟩, hp, hxt⟩
    · exact ⟨anc, hpos⟩
    · rw [List.mem_filterMap] at hp
      rcases hp with ⟨w', hw', hsome⟩
      split_ifs at hsome with hen
      simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl⟩
      have hch : KMChild W (m, anc) (accelerate (m :: anc) (omegaStep m w'), m :: anc) :=
        ⟨hmem, rfl, w', hw', hen, rfl⟩
      exact ih _ hch (InKMTree.child hpos hmem hw' hen) x hxt

/-- **Karp–Miller Exact VAS Termination Theorem (`km69_terminates_iff_no_omega_and_no_cycle`):**
A VAS `(W, v₀)` terminates (admits no infinite firing run) if and only if its coverability tree
`kmTree W v₀` contains NO `ω` coordinate and NO duplicate-ancestor cycle. -/
theorem km69_terminates_iff_no_omega_and_no_cycle {k : ℕ} (W : List (Fin k → ℤ))
    (v₀ : Fin k → ℕ) :
    Terminates W v₀ ↔
      (kmTree W v₀).hasAnyOmega = false ∧ (kmTree W v₀).hasCycle = false := by
  constructor
  · intro hterm
    by_contra hnot
    apply hterm
    have hor : (kmTree W v₀).hasAnyOmega = true ∨ (kmTree W v₀).hasCycle = true := by
      cases ho : (kmTree W v₀).hasAnyOmega <;> cases hc : (kmTree W v₀).hasCycle <;> simp_all
    rcases hor with hom | hcyc
    · obtain ⟨m, hm, i, hmi⟩ := (KMTree.hasAnyOmega_eq_true_iff _).mp hom
      obtain ⟨anc, hpos⟩ := exists_inKMTree_of_mem_nodes (embed v₀, []) InKMTree.root m hm
      rcases inKMTree_pump_or_concrete hpos with
        ⟨u, seq, v, hreach, hf, hne, hle⟩ | ⟨v, rfl, _, _⟩
      · exact hasInfiniteRun_of_nonempty_pump hreach hf hne hle
      · exact False.elim (embed_ne_omega v i hmi)
    · unfold KMTree.hasCycle kmTree at hcyc
      obtain ⟨st, hreach, hmem⟩ := (kmTreeAux_hasCycleAux_iff W (embed v₀, [])).mp hcyc
      have hpos : InKMTree W v₀ st.1 st.2 := inKMTree_of_reflTransGen hreach
      rcases inKMTree_pump_or_concrete hpos with
        ⟨u, seq, v, hu_reach, hf, hne, hle⟩ | ⟨v, hv_eq, _, hanc⟩
      · exact hasInfiniteRun_of_nonempty_pump hu_reach hf hne hle
      · obtain ⟨u, seq, hu_eq, hu_reach, hf, hne⟩ := hanc st.1 hmem
        have huv : u = v := embed_injective (hu_eq.symm.trans hv_eq)
        exact hasInfiniteRun_of_nonempty_pump hu_reach hf hne (huv ▸ le_rfl)
  · rintro ⟨hno_om, hno_cyc⟩ ⟨v, w, h0, hstep⟩
    have hno_omega : ∀ m ∈ (kmTree W v₀).nodes, ∀ i : Fin k, m i ≠ NatOmega.omega :=
      (km69_bounded_iff_no_omega W v₀).mp ((km69_bounded_iff_hasAnyOmega_false W v₀).mpr hno_om)
    obtain ⟨seq, hlen, hf⟩ := fires_of_infiniteRun h0 hstep ((kmTree W v₀).height + 1)
    have hle := fires_length_le_height_of_no_omega_no_cycle hno_omega hno_cyc InKMTree.root hf
    change seq.length ≤ (kmTree W v₀).height at hle
    omega

/-! ## Section 4: Explicit Decision Procedures & `Decidable` Instances -/

/-- Coverability decision procedure via `kmTree W v₀`. -/
noncomputable def decideCoverable {k : ℕ} (W : List (Fin k → ℤ)) (v₀ t : Fin k → ℕ) : Bool :=
  (kmTree W v₀).coversVec t

/-- Per-coordinate place-boundedness decision procedure via `kmTree W v₀`. -/
noncomputable def decidePlaceBounded {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ)
    (i : Fin k) : Bool :=
  !(kmTree W v₀).hasOmegaAt i

/-- Global boundedness decision procedure via `kmTree W v₀`. -/
noncomputable def decideBounded {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ) : Bool :=
  !(kmTree W v₀).hasAnyOmega

/-- VAS termination decision procedure via `kmTree W v₀`. -/
noncomputable def decideTerminates {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ) : Bool :=
  !(kmTree W v₀).hasAnyOmega && !(kmTree W v₀).hasCycle

/-- Soundness and completeness of `decideCoverable`. -/
theorem decideCoverable_eq_true_iff {k : ℕ} (W : List (Fin k → ℤ)) (v₀ t : Fin k → ℕ) :
    decideCoverable W v₀ t = true ↔ Covers W v₀ t :=
  (km69_coverability_iff_coversVec W v₀ t).symm

/-- Soundness and completeness of `decidePlaceBounded`. -/
theorem decidePlaceBounded_eq_true_iff {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ)
    (i : Fin k) :
    decidePlaceBounded W v₀ i = true ↔ PlaceBounded W v₀ i := by
  unfold decidePlaceBounded
  rw [Bool.not_eq_true', km69_place_boundedness_iff_hasOmegaAt_false]

/-- Soundness and completeness of `decideBounded`. -/
theorem decideBounded_eq_true_iff {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ) :
    decideBounded W v₀ = true ↔ IsBounded W v₀ := by
  unfold decideBounded
  rw [Bool.not_eq_true', km69_bounded_iff_hasAnyOmega_false]

/-- Soundness and completeness of `decideTerminates`. -/
theorem decideTerminates_eq_true_iff {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ) :
    decideTerminates W v₀ = true ↔ Terminates W v₀ := by
  unfold decideTerminates
  rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true',
    km69_terminates_iff_no_omega_and_no_cycle]

-- Unconditional `Decidable` instance for VAS coverability via `decideCoverable`.
noncomputable instance instDecidableCovers {k : ℕ} (W : List (Fin k → ℤ)) (v₀ t : Fin k → ℕ) :
    Decidable (Covers W v₀ t) :=
  decidable_of_iff (decideCoverable W v₀ t = true) (decideCoverable_eq_true_iff W v₀ t)

-- Unconditional `Decidable` instance for per-place boundedness via `decidePlaceBounded`.
noncomputable instance instDecidablePlaceBounded {k : ℕ} (W : List (Fin k → ℤ))
    (v₀ : Fin k → ℕ) (i : Fin k) :
    Decidable (PlaceBounded W v₀ i) :=
  decidable_of_iff (decidePlaceBounded W v₀ i = true) (decidePlaceBounded_eq_true_iff W v₀ i)

-- Unconditional `Decidable` instance for global boundedness via `decideBounded`.
noncomputable instance instDecidableIsBounded {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ) :
    Decidable (IsBounded W v₀) :=
  decidable_of_iff (decideBounded W v₀ = true) (decideBounded_eq_true_iff W v₀)

-- Unconditional `Decidable` instance for VAS termination via `decideTerminates`.
noncomputable instance instDecidableTerminates {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ) :
    Decidable (Terminates W v₀) :=
  decidable_of_iff (decideTerminates W v₀ = true) (decideTerminates_eq_true_iff W v₀)

/-- Purely computable fueled coverability check. -/
def decideCoverableFuel {k : ℕ} (fuel : ℕ) (W : List (Fin k → ℤ)) (v₀ t : Fin k → ℕ) :
    Option Bool :=
  (kmTreeFuel fuel W (embed v₀) []).map (fun T => T.coversVec t)

/-- Purely computable fueled place-boundedness check. -/
def decidePlaceBoundedFuel {k : ℕ} (fuel : ℕ) (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ)
    (i : Fin k) : Option Bool :=
  (kmTreeFuel fuel W (embed v₀) []).map (fun T => !T.hasOmegaAt i)

/-- Purely computable fueled global boundedness check. -/
def decideBoundedFuel {k : ℕ} (fuel : ℕ) (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ) :
    Option Bool :=
  (kmTreeFuel fuel W (embed v₀) []).map (fun T => !T.hasAnyOmega)

/-- Purely computable fueled termination check. -/
def decideTerminatesFuel {k : ℕ} (fuel : ℕ) (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ) :
    Option Bool :=
  (kmTreeFuel fuel W (embed v₀) []).map (fun T => !T.hasAnyOmega && !T.hasCycle)

/-- Whenever `kmTreeFuel fuel W (embed v₀) [] = some T`, `T` equals `kmTree W v₀`. -/
theorem kmTree_eq_of_fuel {k : ℕ} {fuel : ℕ} {W : List (Fin k → ℤ)} {v₀ : Fin k → ℕ}
    {T : KMTree k} (h : kmTreeFuel fuel W (embed v₀) [] = some T) :
    kmTree W v₀ = T :=
  (kmTreeFuel_eq_some_imp_eq fuel W (embed v₀) [] T h).symm

/-- Soundness of `decideCoverableFuel`: returning `some b` certifies `b = true ↔ Covers W v₀ t`. -/
theorem decideCoverableFuel_sound {k : ℕ} {fuel : ℕ} {W : List (Fin k → ℤ)}
    {v₀ t : Fin k → ℕ} {b : Bool} (h : decideCoverableFuel fuel W v₀ t = some b) :
    b = true ↔ Covers W v₀ t := by
  unfold decideCoverableFuel at h
  cases hf : kmTreeFuel fuel W (embed v₀) [] with
  | none => simp [hf] at h
  | some T =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    rw [← h, ← kmTree_eq_of_fuel hf]
    exact (km69_coverability_iff_coversVec W v₀ t).symm

/-- Soundness of `decidePlaceBoundedFuel`. -/
theorem decidePlaceBoundedFuel_sound {k : ℕ} {fuel : ℕ} {W : List (Fin k → ℤ)}
    {v₀ : Fin k → ℕ} {i : Fin k} {b : Bool}
    (h : decidePlaceBoundedFuel fuel W v₀ i = some b) :
    b = true ↔ PlaceBounded W v₀ i := by
  unfold decidePlaceBoundedFuel at h
  cases hf : kmTreeFuel fuel W (embed v₀) [] with
  | none => simp [hf] at h
  | some T =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    rw [← h, ← kmTree_eq_of_fuel hf]
    exact decidePlaceBounded_eq_true_iff W v₀ i

/-- Soundness of `decideBoundedFuel`. -/
theorem decideBoundedFuel_sound {k : ℕ} {fuel : ℕ} {W : List (Fin k → ℤ)}
    {v₀ : Fin k → ℕ} {b : Bool} (h : decideBoundedFuel fuel W v₀ = some b) :
    b = true ↔ IsBounded W v₀ := by
  unfold decideBoundedFuel at h
  cases hf : kmTreeFuel fuel W (embed v₀) [] with
  | none => simp [hf] at h
  | some T =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    rw [← h, ← kmTree_eq_of_fuel hf]
    exact decideBounded_eq_true_iff W v₀

/-- Soundness of `decideTerminatesFuel`. -/
theorem decideTerminatesFuel_sound {k : ℕ} {fuel : ℕ} {W : List (Fin k → ℤ)}
    {v₀ : Fin k → ℕ} {b : Bool} (h : decideTerminatesFuel fuel W v₀ = some b) :
    b = true ↔ Terminates W v₀ := by
  unfold decideTerminatesFuel at h
  cases hf : kmTreeFuel fuel W (embed v₀) [] with
  | none => simp [hf] at h
  | some T =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    rw [← h, ← kmTree_eq_of_fuel hf]
    exact decideTerminates_eq_true_iff W v₀

/-! ## Section 5: Concrete Kernel-Checked Sharpness Witnesses -/

/-- Explicit 2D Producer–Consumer / Unbounded Pump VAS: `v₀ = (1, 0)` with transition `(0, +1)`.
Place `0` stays fixed at `1` (bounded), while place `1` grows without bound (`ω`). -/
def pumpVAS2D : KMVAS 2 where
  W := [![(0 : ℤ), 1]]
  v₀ := ![1, 0]

/-- Expected 3-node coverability tree of `pumpVAS2D`: `(1, 0) → (1, ω) → (1, ω)`. -/
def pumpVAS2DTree : KMTree 2 :=
  KMTree.node ![NatOmega.fin 1, NatOmega.fin 0]
    [(![(0 : ℤ), 1],
      KMTree.node ![NatOmega.fin 1, NatOmega.omega]
        [(![(0 : ℤ), 1],
          KMTree.node ![NatOmega.fin 1, NatOmega.omega] [])])]

/-- Helper showing `embed pumpVAS2D.v₀ = ![fin 1, fin 0]`. -/
private theorem pumpVAS2D_embed_v0 :
    embed pumpVAS2D.v₀ = ![NatOmega.fin 1, NatOmega.fin 0] := by
  funext i; fin_cases i <;> rfl

/-- Exact kernel-checked execution trace of `kmTreeFuel` on `pumpVAS2D` at fuel `4`. -/
theorem pumpVAS2D_kmTree_eq :
    kmTree pumpVAS2D.W pumpVAS2D.v₀ = pumpVAS2DTree := by
  apply kmTree_eq_of_fuel (fuel := 4)
  rw [pumpVAS2D_embed_v0]
  have h1 : OmegaEnabled ![NatOmega.fin 1, NatOmega.fin 0] ![(0 : ℤ), 1] := by
    intro i; fin_cases i <;> decide
  have hstep1 : omegaStep ![NatOmega.fin 1, NatOmega.fin 0] ![(0 : ℤ), 1] =
      ![NatOmega.fin 1, NatOmega.fin 1] := by
    funext i; fin_cases i <;> rfl
  have hacc1 : accelerate [![NatOmega.fin 1, NatOmega.fin 0]]
      ![NatOmega.fin 1, NatOmega.fin 1] = ![NatOmega.fin 1, NatOmega.omega] := by
    funext i
    fin_cases i
    · exact (accelerate_eq_fin_iff _ _ _ _).mpr ⟨rfl, fun a ha _ hlt => by
        rcases List.mem_singleton.mp ha with rfl
        exact lt_irrefl _ hlt⟩
    · exact (accelerate_eq_omega_iff _ _ _).mpr (Or.inr
        ⟨![NatOmega.fin 1, NatOmega.fin 0], List.mem_singleton_self _,
          fun j => by fin_cases j <;> decide, by decide⟩)
  have hnot1 : ![(NatOmega.fin 1), NatOmega.omega] ∉ [![NatOmega.fin 1, NatOmega.fin 0]] := by
    intro hmem
    rcases List.mem_singleton.mp hmem with heq
    have h1 := congrFun heq 1
    cases h1
  have h2 : OmegaEnabled ![NatOmega.fin 1, NatOmega.omega] ![(0 : ℤ), 1] := by
    intro i; fin_cases i <;> decide
  have hstep2 : omegaStep ![NatOmega.fin 1, NatOmega.omega] ![(0 : ℤ), 1] =
      ![NatOmega.fin 1, NatOmega.omega] := by
    funext i; fin_cases i <;> rfl
  have hacc2 : accelerate
      [![NatOmega.fin 1, NatOmega.omega], ![NatOmega.fin 1, NatOmega.fin 0]]
      ![NatOmega.fin 1, NatOmega.omega] = ![NatOmega.fin 1, NatOmega.omega] := by
    funext i
    fin_cases i
    · exact (accelerate_eq_fin_iff _ _ _ _).mpr ⟨rfl, fun a ha _ hlt => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact lt_irrefl _ hlt
        · rcases List.mem_singleton.mp ha' with rfl
          exact lt_irrefl _ hlt⟩
    · exact (accelerate_eq_omega_iff _ _ _).mpr (Or.inl rfl)
  simp only [kmTreeFuel, pumpVAS2D, List.not_mem_nil, ↓reduceIte, kmEdgesFuel, h1, hstep1, hacc1,
    hnot1, h2, hstep2, hacc2, List.mem_cons, true_or, Option.map_some, pumpVAS2DTree]

/-- `pumpVAS2D` has a 3-node coverability tree certifying place `0` bounded (`≤ 1`), place `1`
unbounded, global unboundedness, and non-termination. -/
theorem pumpVAS2D_witness :
    (kmTree pumpVAS2D.W pumpVAS2D.v₀).size = 3 ∧
    PlaceBounded pumpVAS2D.W pumpVAS2D.v₀ 0 ∧
    ¬ PlaceBounded pumpVAS2D.W pumpVAS2D.v₀ 1 ∧
    ¬ IsBounded pumpVAS2D.W pumpVAS2D.v₀ ∧
    ¬ Terminates pumpVAS2D.W pumpVAS2D.v₀ := by
  have htree := pumpVAS2D_kmTree_eq
  have hnodes : (kmTree pumpVAS2D.W pumpVAS2D.v₀).nodes =
      [![NatOmega.fin 1, NatOmega.fin 0],
       ![NatOmega.fin 1, NatOmega.omega],
       ![NatOmega.fin 1, NatOmega.omega]] := by
    rw [htree]; rfl
  have hsize : (kmTree pumpVAS2D.W pumpVAS2D.v₀).size = 3 := by
    unfold KMTree.size; rw [hnodes]; rfl
  have hbd0 : PlaceBounded pumpVAS2D.W pumpVAS2D.v₀ 0 := by
    rw [km69_place_boundedness_iff_no_omega, hnodes]
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · decide
    · rcases List.mem_cons.mp hm' with rfl | hm''
      · decide
      · rcases List.mem_singleton.mp hm'' with rfl
        decide
  have hunb1 : ¬ PlaceBounded pumpVAS2D.W pumpVAS2D.v₀ 1 := by
    rw [km69_unbounded_place_iff_omega, hnodes]
    exact ⟨![NatOmega.fin 1, NatOmega.omega], List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  have hunb : ¬ IsBounded pumpVAS2D.W pumpVAS2D.v₀ := fun hb => hunb1 (hb 1)
  have hnt : ¬ Terminates pumpVAS2D.W pumpVAS2D.v₀ := by
    intro ht
    have hno := ((km69_terminates_iff_no_omega_and_no_cycle _ _).mp ht).1
    exact hunb ((km69_bounded_iff_hasAnyOmega_false _ _).mpr hno)
  exact ⟨hsize, hbd0, hunb1, hunb, hnt⟩

/-- Explicit 1D even-counter VAS (`v₀ = 0`, `W = {+2}`): demonstrates that coverability via
`ω`-markings does NOT imply exact reachability (Karp–Miller vs. Mayr–Kosaraju). -/
def evenCounter1D : KMVAS 1 where
  W := [![(2 : ℤ)]]
  v₀ := ![0]

/-- Expected 3-node coverability tree of `evenCounter1D`: `(0) → (ω) → (ω)`. -/
def evenCounter1DTree : KMTree 1 :=
  KMTree.node ![NatOmega.fin 0]
    [(![(2 : ℤ)],
      KMTree.node ![NatOmega.omega]
        [(![(2 : ℤ)],
          KMTree.node ![NatOmega.omega] [])])]

/-- Helper showing `embed evenCounter1D.v₀ = ![fin 0]`. -/
private theorem evenCounter1D_embed_v0 :
    embed evenCounter1D.v₀ = ![NatOmega.fin 0] := by
  funext i; fin_cases i; rfl

/-- Exact kernel-checked execution trace of `kmTree` on `evenCounter1D`. -/
theorem evenCounter1D_kmTree_eq :
    kmTree evenCounter1D.W evenCounter1D.v₀ = evenCounter1DTree := by
  apply kmTree_eq_of_fuel (fuel := 4)
  rw [evenCounter1D_embed_v0]
  have h1 : OmegaEnabled ![NatOmega.fin 0] ![(2 : ℤ)] := by
    intro i; fin_cases i; decide
  have hstep1 : omegaStep ![NatOmega.fin 0] ![(2 : ℤ)] = ![NatOmega.fin 2] := by
    funext i; fin_cases i; rfl
  have hacc1 : accelerate [![NatOmega.fin 0]] ![NatOmega.fin 2] = ![NatOmega.omega] := by
    funext i; fin_cases i
    exact (accelerate_eq_omega_iff _ _ _).mpr (Or.inr
      ⟨![NatOmega.fin 0], List.mem_singleton_self _,
        fun j => by fin_cases j; decide, by decide⟩)
  have hnot1 : ![NatOmega.omega] ∉ [![NatOmega.fin 0]] := by
    intro hmem
    rcases List.mem_singleton.mp hmem with heq
    have h0 := congrFun heq 0
    cases h0
  have h2 : OmegaEnabled ![NatOmega.omega] ![(2 : ℤ)] := by
    intro i; fin_cases i; decide
  have hstep2 : omegaStep ![NatOmega.omega] ![(2 : ℤ)] = ![NatOmega.omega] := by
    funext i; fin_cases i; rfl
  have hacc2 : accelerate [![NatOmega.omega], ![NatOmega.fin 0]] ![NatOmega.omega] =
      ![NatOmega.omega] := by
    funext i; fin_cases i
    unfold accelerate
    split_ifs <;> rfl
  simp only [kmTreeFuel, evenCounter1D, List.not_mem_nil, ↓reduceIte, kmEdgesFuel, h1, hstep1,
    hacc1, hnot1, h2, hstep2, hacc2, List.mem_cons, true_or, Option.map_some, evenCounter1DTree]

/-- Every reachable marking of `evenCounter1D` is even in coordinate `0`. -/
theorem evenCounter1D_reachable_even {v : Fin 1 → ℕ}
    (hr : Reachable evenCounter1D.W evenCounter1D.v₀ v) :
    v 0 % 2 = 0 := by
  rcases hr with ⟨seq, hseq⟩
  have hinv : ∀ {u v : Fin 1 → ℕ} {s : List (Fin 1 → ℤ)},
      Fires evenCounter1D.W u s v → u 0 % 2 = 0 → v 0 % 2 = 0 := by
    intro u v s hf
    induction hf with
    | nil _ => exact id
    | @cons u' _ w' _ hw hen _ ih =>
      intro hu
      apply ih
      have hw_eq : w' = ![(2 : ℤ)] := List.mem_singleton.mp hw
      subst hw_eq
      have hcoe := applyTrans_coe hen 0
      change (applyTrans u' ![(2 : ℤ)] 0 : ℤ) = (u' 0 : ℤ) + 2 at hcoe
      omega
  exact hinv hseq rfl

/-- **Non-Monotone Reachability Counterexample (`omega_cover_does_not_imply_exact_reach`):**
In `evenCounter1D` (`v₀ = 0`, `W = {+2}`), the coverability tree contains `(ω)` covering `1`,
so `1` is coverable, yet `1` is NOT exactly reachable — witnessing why Karp–Miller decides
coverability and boundedness while exact VAS reachability requires Mayr–Kosaraju. -/
theorem omega_cover_does_not_imply_exact_reach :
    (kmTree evenCounter1D.W evenCounter1D.v₀).size = 3 ∧
    (∃ m ∈ (kmTree evenCounter1D.W evenCounter1D.v₀).nodes, embed ![1] ≤ m) ∧
    Covers evenCounter1D.W evenCounter1D.v₀ ![1] ∧
    ¬ Reachable evenCounter1D.W evenCounter1D.v₀ ![1] := by
  have htree := evenCounter1D_kmTree_eq
  have hnodes : (kmTree evenCounter1D.W evenCounter1D.v₀).nodes =
      [![NatOmega.fin 0], ![NatOmega.omega], ![NatOmega.omega]] := by
    rw [htree]; rfl
  have hsize : (kmTree evenCounter1D.W evenCounter1D.v₀).size = 3 := by
    unfold KMTree.size; rw [hnodes]; rfl
  have hcov_tree : ∃ m ∈ (kmTree evenCounter1D.W evenCounter1D.v₀).nodes, embed ![1] ≤ m := by
    rw [hnodes]
    refine ⟨![NatOmega.omega], List.mem_cons_of_mem _ List.mem_cons_self, fun i => ?_⟩
    fin_cases i
    exact NatOmega.le_omega _
  have hcov : Covers evenCounter1D.W evenCounter1D.v₀ ![1] :=
    (km69_coverability_iff_tree_covers _ _ _).mpr hcov_tree
  have hnot_reach : ¬ Reachable evenCounter1D.W evenCounter1D.v₀ ![1] := by
    intro hr
    have hev := evenCounter1D_reachable_even hr
    simp at hev
  exact ⟨hsize, hcov_tree, hcov, hnot_reach⟩

/-- Explicit bounded token-conserving 2D VAS: `v₀ = (1, 0)` with transitions `(-1, +1)` and
`(+1, -1)`. Globally bounded (`v 0 + v 1 = 1`), yet non-terminating (duplicate cycle). -/
def tokenRing2D : KMVAS 2 where
  W := [![(-1 : ℤ), 1], ![1, -1]]
  v₀ := ![1, 0]

/-- Expected 3-node coverability tree of `tokenRing2D`: `(1, 0) → (0, 1) → (1, 0)`. -/
def tokenRing2DTree : KMTree 2 :=
  KMTree.node ![NatOmega.fin 1, NatOmega.fin 0]
    [(![(-1 : ℤ), 1],
      KMTree.node ![NatOmega.fin 0, NatOmega.fin 1]
        [(![(1 : ℤ), -1],
          KMTree.node ![NatOmega.fin 1, NatOmega.fin 0] [])])]

/-- Helper showing `embed tokenRing2D.v₀ = ![fin 1, fin 0]`. -/
private theorem tokenRing2D_embed_v0 :
    embed tokenRing2D.v₀ = ![NatOmega.fin 1, NatOmega.fin 0] := by
  funext i; fin_cases i <;> rfl

/-- Exact kernel-checked execution trace of `kmTree` on `tokenRing2D`. -/
theorem tokenRing2D_kmTree_eq :
    kmTree tokenRing2D.W tokenRing2D.v₀ = tokenRing2DTree := by
  apply kmTree_eq_of_fuel (fuel := 4)
  rw [tokenRing2D_embed_v0]
  have he10_1 : OmegaEnabled ![NatOmega.fin 1, NatOmega.fin 0] ![(-1 : ℤ), 1] := by
    intro i; fin_cases i <;> decide
  have he10_2 : ¬ OmegaEnabled ![NatOmega.fin 1, NatOmega.fin 0] ![(1 : ℤ), -1] := by
    intro h; have h1 := h 1; simp [NatOmega.enabled] at h1
  have hstep1 : omegaStep ![NatOmega.fin 1, NatOmega.fin 0] ![(-1 : ℤ), 1] =
      ![NatOmega.fin 0, NatOmega.fin 1] := by
    funext i; fin_cases i <;> rfl
  have hacc1 : accelerate [![NatOmega.fin 1, NatOmega.fin 0]]
      ![NatOmega.fin 0, NatOmega.fin 1] = ![NatOmega.fin 0, NatOmega.fin 1] := by
    funext i
    unfold accelerate
    have hno : ¬ ∃ a ∈ [![NatOmega.fin 1, NatOmega.fin 0]],
        a ≤ ![NatOmega.fin 0, NatOmega.fin 1] ∧
        a i < (![NatOmega.fin 0, NatOmega.fin 1] : OmegaVec 2) i := by
      rintro ⟨a, ha, hle, _⟩
      rcases List.mem_singleton.mp ha with rfl
      have h0 := hle 0
      simp at h0
    simp only [hno, ↓reduceIte]
  have hnot1 : ![(NatOmega.fin 0), NatOmega.fin 1] ∉ [![NatOmega.fin 1, NatOmega.fin 0]] := by
    intro hmem
    rcases List.mem_singleton.mp hmem with heq
    have h0 := congrFun heq 0
    cases h0
  have he01_1 : ¬ OmegaEnabled ![NatOmega.fin 0, NatOmega.fin 1] ![(-1 : ℤ), 1] := by
    intro h; have h0 := h 0; simp [NatOmega.enabled] at h0
  have he01_2 : OmegaEnabled ![NatOmega.fin 0, NatOmega.fin 1] ![(1 : ℤ), -1] := by
    intro i; fin_cases i <;> decide
  have hstep2 : omegaStep ![NatOmega.fin 0, NatOmega.fin 1] ![(1 : ℤ), -1] =
      ![NatOmega.fin 1, NatOmega.fin 0] := by
    funext i; fin_cases i <;> rfl
  have hacc2 : accelerate
      [![NatOmega.fin 0, NatOmega.fin 1], ![NatOmega.fin 1, NatOmega.fin 0]]
      ![NatOmega.fin 1, NatOmega.fin 0] = ![NatOmega.fin 1, NatOmega.fin 0] := by
    funext i
    unfold accelerate
    have hno : ¬ ∃ a ∈ [![NatOmega.fin 0, NatOmega.fin 1], ![NatOmega.fin 1, NatOmega.fin 0]],
        a ≤ ![NatOmega.fin 1, NatOmega.fin 0] ∧
        a i < (![NatOmega.fin 1, NatOmega.fin 0] : OmegaVec 2) i := by
      rintro ⟨a, ha, hle, hlt⟩
      rcases List.mem_cons.mp ha with rfl | ha'
      · have h1 := hle 1; simp at h1
      · rcases List.mem_singleton.mp ha' with rfl
        exact lt_irrefl _ hlt
    simp only [hno, ↓reduceIte]
  have hdup2 : ![NatOmega.fin 1, NatOmega.fin 0] ∈
      [![NatOmega.fin 0, NatOmega.fin 1], ![NatOmega.fin 1, NatOmega.fin 0]] :=
    List.mem_cons_of_mem _ List.mem_cons_self
  simp only [kmTreeFuel, tokenRing2D, List.not_mem_nil, ↓reduceIte, kmEdgesFuel, he10_1, he10_2,
    hstep1, hacc1, hnot1, he01_1, he01_2, hstep2, hacc2, hdup2, Option.map_some, tokenRing2DTree]

/-- `tokenRing2D` is globally bounded (`ω`-free 3-node tree) yet non-terminating (`hasCycle = true`). -/
theorem tokenRing2D_witness :
    (kmTree tokenRing2D.W tokenRing2D.v₀).size = 3 ∧
    IsBounded tokenRing2D.W tokenRing2D.v₀ ∧
    ¬ Terminates tokenRing2D.W tokenRing2D.v₀ := by
  have htree := tokenRing2D_kmTree_eq
  have hnodes : (kmTree tokenRing2D.W tokenRing2D.v₀).nodes =
      [![NatOmega.fin 1, NatOmega.fin 0],
       ![NatOmega.fin 0, NatOmega.fin 1],
       ![NatOmega.fin 1, NatOmega.fin 0]] := by
    rw [htree]; rfl
  have hsize : (kmTree tokenRing2D.W tokenRing2D.v₀).size = 3 := by
    unfold KMTree.size; rw [hnodes]; rfl
  have hbd : IsBounded tokenRing2D.W tokenRing2D.v₀ := by
    rw [km69_bounded_iff_no_omega, hnodes]
    intro m hm i
    rcases List.mem_cons.mp hm with rfl | hm'
    · fin_cases i <;> decide
    · rcases List.mem_cons.mp hm' with rfl | hm''
      · fin_cases i <;> decide
      · rcases List.mem_singleton.mp hm'' with rfl
        fin_cases i <;> decide
  have hcyc : (kmTree tokenRing2D.W tokenRing2D.v₀).hasCycle = true := by
    rw [htree]
    have hmem : (![NatOmega.fin 1, NatOmega.fin 0] : OmegaVec 2) ∈
        [![NatOmega.fin 0, NatOmega.fin 1], ![NatOmega.fin 1, NatOmega.fin 0]] :=
      List.mem_cons_of_mem _ List.mem_cons_self
    simp [KMTree.hasCycle, KMTree.hasCycleAux, KMTree.hasCycleAux.hasCycleList,
      tokenRing2DTree, hmem]
  have hnt : ¬ Terminates tokenRing2D.W tokenRing2D.v₀ := by
    intro ht
    have hfalse := ((km69_terminates_iff_no_omega_and_no_cycle _ _).mp ht).2
    rw [hcyc] at hfalse
    cases hfalse
  exact ⟨hsize, hbd, hnt⟩

/-- Explicit bounded and terminating 2D draining net: `v₀ = (2, 0)` with transition `(-1, +1)`.
Its coverability tree `(2, 0) → (1, 1) → (0, 2)` is `ω`-free and acyclic. -/
def drainingNet2D : KMVAS 2 where
  W := [![(-1 : ℤ), 1]]
  v₀ := ![2, 0]

/-- Expected 3-node acyclic coverability tree of `drainingNet2D`. -/
def drainingNet2DTree : KMTree 2 :=
  KMTree.node ![NatOmega.fin 2, NatOmega.fin 0]
    [(![(-1 : ℤ), 1],
      KMTree.node ![NatOmega.fin 1, NatOmega.fin 1]
        [(![(-1 : ℤ), 1],
          KMTree.node ![NatOmega.fin 0, NatOmega.fin 2] [])])]

/-- Helper showing `embed drainingNet2D.v₀ = ![fin 2, fin 0]`. -/
private theorem drainingNet2D_embed_v0 :
    embed drainingNet2D.v₀ = ![NatOmega.fin 2, NatOmega.fin 0] := by
  funext i; fin_cases i <;> rfl

/-- Exact kernel-checked execution trace of `kmTree` on `drainingNet2D`. -/
theorem drainingNet2D_kmTree_eq :
    kmTree drainingNet2D.W drainingNet2D.v₀ = drainingNet2DTree := by
  apply kmTree_eq_of_fuel (fuel := 4)
  rw [drainingNet2D_embed_v0]
  have he20 : OmegaEnabled ![NatOmega.fin 2, NatOmega.fin 0] ![(-1 : ℤ), 1] := by
    intro i; fin_cases i <;> decide
  have hstep1 : omegaStep ![NatOmega.fin 2, NatOmega.fin 0] ![(-1 : ℤ), 1] =
      ![NatOmega.fin 1, NatOmega.fin 1] := by
    funext i; fin_cases i <;> rfl
  have hacc1 : accelerate [![NatOmega.fin 2, NatOmega.fin 0]]
      ![NatOmega.fin 1, NatOmega.fin 1] = ![NatOmega.fin 1, NatOmega.fin 1] := by
    funext i
    unfold accelerate
    have hno : ¬ ∃ a ∈ [![NatOmega.fin 2, NatOmega.fin 0]],
        a ≤ ![NatOmega.fin 1, NatOmega.fin 1] ∧
        a i < (![NatOmega.fin 1, NatOmega.fin 1] : OmegaVec 2) i := by
      rintro ⟨a, ha, hle, _⟩
      rcases List.mem_singleton.mp ha with rfl
      have h0 := hle 0; simp at h0
    simp only [hno, ↓reduceIte]
  have hnot1 : ![NatOmega.fin 1, NatOmega.fin 1] ∉ [![NatOmega.fin 2, NatOmega.fin 0]] := by
    intro hmem
    rcases List.mem_singleton.mp hmem with heq
    have h0 := congrFun heq 0; cases h0
  have he11 : OmegaEnabled ![NatOmega.fin 1, NatOmega.fin 1] ![(-1 : ℤ), 1] := by
    intro i; fin_cases i <;> decide
  have hstep2 : omegaStep ![NatOmega.fin 1, NatOmega.fin 1] ![(-1 : ℤ), 1] =
      ![NatOmega.fin 0, NatOmega.fin 2] := by
    funext i; fin_cases i <;> rfl
  have hacc2 : accelerate
      [![NatOmega.fin 1, NatOmega.fin 1], ![NatOmega.fin 2, NatOmega.fin 0]]
      ![NatOmega.fin 0, NatOmega.fin 2] = ![NatOmega.fin 0, NatOmega.fin 2] := by
    funext i
    unfold accelerate
    have hno : ¬ ∃ a ∈ [![NatOmega.fin 1, NatOmega.fin 1], ![NatOmega.fin 2, NatOmega.fin 0]],
        a ≤ ![NatOmega.fin 0, NatOmega.fin 2] ∧
        a i < (![NatOmega.fin 0, NatOmega.fin 2] : OmegaVec 2) i := by
      rintro ⟨a, ha, hle, _⟩
      rcases List.mem_cons.mp ha with rfl | ha'
      · have h0 := hle 0; simp at h0
      · rcases List.mem_singleton.mp ha' with rfl
        have h0 := hle 0; simp at h0
    simp only [hno, ↓reduceIte]
  have hnot2 : ![NatOmega.fin 0, NatOmega.fin 2] ∉
      [![NatOmega.fin 1, NatOmega.fin 1], ![NatOmega.fin 2, NatOmega.fin 0]] := by
    intro hmem
    rcases List.mem_cons.mp hmem with heq | hmem'
    · have h0 := congrFun heq 0; cases h0
    · rcases List.mem_singleton.mp hmem' with heq
      have h0 := congrFun heq 0; cases h0
  have he02 : ¬ OmegaEnabled ![NatOmega.fin 0, NatOmega.fin 2] ![(-1 : ℤ), 1] := by
    intro h; have h0 := h 0; simp [NatOmega.enabled] at h0
  simp only [kmTreeFuel, drainingNet2D, List.not_mem_nil, ↓reduceIte, kmEdgesFuel, he20, hstep1,
    hacc1, hnot1, he11, hstep2, hacc2, hnot2, he02, Option.map_some, drainingNet2DTree]

/-- `drainingNet2D` is both globally bounded and terminating (`ω`-free acyclic 3-node tree). -/
theorem drainingNet2D_witness :
    (kmTree drainingNet2D.W drainingNet2D.v₀).size = 3 ∧
    IsBounded drainingNet2D.W drainingNet2D.v₀ ∧
    Terminates drainingNet2D.W drainingNet2D.v₀ := by
  have htree := drainingNet2D_kmTree_eq
  have hnodes : (kmTree drainingNet2D.W drainingNet2D.v₀).nodes =
      [![NatOmega.fin 2, NatOmega.fin 0],
       ![NatOmega.fin 1, NatOmega.fin 1],
       ![NatOmega.fin 0, NatOmega.fin 2]] := by
    rw [htree]; rfl
  have hsize : (kmTree drainingNet2D.W drainingNet2D.v₀).size = 3 := by
    unfold KMTree.size; rw [hnodes]; rfl
  have hbd : IsBounded drainingNet2D.W drainingNet2D.v₀ := by
    rw [km69_bounded_iff_no_omega, hnodes]
    intro m hm i
    rcases List.mem_cons.mp hm with rfl | hm'
    · fin_cases i <;> decide
    · rcases List.mem_cons.mp hm' with rfl | hm''
      · fin_cases i <;> decide
      · rcases List.mem_singleton.mp hm'' with rfl
        fin_cases i <;> decide
  have hno_om : (kmTree drainingNet2D.W drainingNet2D.v₀).hasAnyOmega = false :=
    (km69_bounded_iff_hasAnyOmega_false _ _).mp hbd
  have hno_cyc : (kmTree drainingNet2D.W drainingNet2D.v₀).hasCycle = false := by
    rw [htree]
    have hnot1 : (![NatOmega.fin 1, NatOmega.fin 1] : OmegaVec 2) ∉
        [![NatOmega.fin 2, NatOmega.fin 0]] := by
      intro hmem; rcases List.mem_singleton.mp hmem with heq
      have h0 := congrFun heq 0; cases h0
    have hnot2 : (![NatOmega.fin 0, NatOmega.fin 2] : OmegaVec 2) ∉
        [![NatOmega.fin 1, NatOmega.fin 1], ![NatOmega.fin 2, NatOmega.fin 0]] := by
      intro hmem
      rcases List.mem_cons.mp hmem with heq | hmem'
      · have h0 := congrFun heq 0; cases h0
      · rcases List.mem_singleton.mp hmem' with heq
        have h0 := congrFun heq 0; cases h0
    simp [KMTree.hasCycle, KMTree.hasCycleAux, KMTree.hasCycleAux.hasCycleList,
      drainingNet2DTree, hnot1, hnot2]
  have hterm : Terminates drainingNet2D.W drainingNet2D.v₀ :=
    (km69_terminates_iff_no_omega_and_no_cycle _ _).mpr ⟨hno_om, hno_cyc⟩
  exact ⟨hsize, hbd, hterm⟩

/-! ## Section 6: Flagship Theorem 3 — Bundled Decidability & Sharpness Contrast -/

/-- **Sharpness Contrast (`km69_tree_non_elementary_vs_exact_reachability`):**
Packages the four concrete kernel-checked VAS regimes separating per-place boundedness,
global boundedness, termination, coverability, and exact reachability:
1. `pumpVAS2D`: place `0` bounded (`≤ 1`), place `1` unbounded (`(1, ω)`), 3-node tree;
2. `evenCounter1D`: `(ω)` covers `1` yet `1` is not exactly reachable (coverability ≠ exact
   reachability);
3. `tokenRing2D`: globally bounded (`ω`-free 3-node tree) yet non-terminating (cycle);
4. `drainingNet2D`: globally bounded AND terminating (`ω`-free acyclic 3-node tree). -/
theorem km69_tree_non_elementary_vs_exact_reachability :
    ((kmTree pumpVAS2D.W pumpVAS2D.v₀).size = 3 ∧
      PlaceBounded pumpVAS2D.W pumpVAS2D.v₀ 0 ∧
      ¬ PlaceBounded pumpVAS2D.W pumpVAS2D.v₀ 1 ∧
      ¬ IsBounded pumpVAS2D.W pumpVAS2D.v₀) ∧
    ((kmTree evenCounter1D.W evenCounter1D.v₀).size = 3 ∧
      Covers evenCounter1D.W evenCounter1D.v₀ ![1] ∧
      ¬ Reachable evenCounter1D.W evenCounter1D.v₀ ![1]) ∧
    ((kmTree tokenRing2D.W tokenRing2D.v₀).size = 3 ∧
      IsBounded tokenRing2D.W tokenRing2D.v₀ ∧
      ¬ Terminates tokenRing2D.W tokenRing2D.v₀) ∧
    ((kmTree drainingNet2D.W drainingNet2D.v₀).size = 3 ∧
      IsBounded drainingNet2D.W drainingNet2D.v₀ ∧
      Terminates drainingNet2D.W drainingNet2D.v₀) :=
  ⟨⟨pumpVAS2D_witness.1, pumpVAS2D_witness.2.1, pumpVAS2D_witness.2.2.1,
      pumpVAS2D_witness.2.2.2.1⟩,
   ⟨omega_cover_does_not_imply_exact_reach.1,
      omega_cover_does_not_imply_exact_reach.2.2.1,
      omega_cover_does_not_imply_exact_reach.2.2.2⟩,
   tokenRing2D_witness,
   drainingNet2D_witness⟩

/-- **Flagship Theorem 3 (`km69_decidability_and_sharpness_witnesses`):**
Unconditional decidability of Coverability, Per-Place Boundedness, Global Boundedness, and
Termination for arbitrary `k`-dimensional Vector Addition Systems via the finite Karp–Miller
coverability tree `kmTree W v₀`, paired with the four kernel-checked sharpness witnesses. -/
theorem km69_decidability_and_sharpness_witnesses :
    (∀ {k : ℕ} (W : List (Fin k → ℤ)) (v₀ t : Fin k → ℕ),
      decideCoverable W v₀ t = true ↔ Covers W v₀ t) ∧
    (∀ {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ) (i : Fin k),
      decidePlaceBounded W v₀ i = true ↔ PlaceBounded W v₀ i) ∧
    (∀ {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ),
      decideBounded W v₀ = true ↔ IsBounded W v₀) ∧
    (∀ {k : ℕ} (W : List (Fin k → ℤ)) (v₀ : Fin k → ℕ),
      decideTerminates W v₀ = true ↔ Terminates W v₀) ∧
    (((kmTree pumpVAS2D.W pumpVAS2D.v₀).size = 3 ∧
      PlaceBounded pumpVAS2D.W pumpVAS2D.v₀ 0 ∧
      ¬ PlaceBounded pumpVAS2D.W pumpVAS2D.v₀ 1 ∧
      ¬ IsBounded pumpVAS2D.W pumpVAS2D.v₀) ∧
    ((kmTree evenCounter1D.W evenCounter1D.v₀).size = 3 ∧
      Covers evenCounter1D.W evenCounter1D.v₀ ![1] ∧
      ¬ Reachable evenCounter1D.W evenCounter1D.v₀ ![1]) ∧
    ((kmTree tokenRing2D.W tokenRing2D.v₀).size = 3 ∧
      IsBounded tokenRing2D.W tokenRing2D.v₀ ∧
      ¬ Terminates tokenRing2D.W tokenRing2D.v₀) ∧
    ((kmTree drainingNet2D.W drainingNet2D.v₀).size = 3 ∧
      IsBounded drainingNet2D.W drainingNet2D.v₀ ∧
      Terminates drainingNet2D.W drainingNet2D.v₀)) :=
  ⟨fun W v₀ t => decideCoverable_eq_true_iff W v₀ t,
   fun W v₀ i => decidePlaceBounded_eq_true_iff W v₀ i,
   fun W v₀ => decideBounded_eq_true_iff W v₀,
   fun W v₀ => decideTerminates_eq_true_iff W v₀,
   km69_tree_non_elementary_vs_exact_reachability⟩

end PNP.KM69DecidabilityAndSharpnessTheorem
