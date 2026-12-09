/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.BigOperators
import PNP.Rossman19CriticalityCore
import PNP.Rossman19SizeDNFSwitchingAndAvgSensCore
import PNP.Rossman19CriticalityDTSizeCore

/-!
# Canonical Tree Serial Unpacking and Stage Partitions (Rossman 2019, Lemmas 24 & 26)

This module proves the deterministic structural unpacking lemmas for canonical decision trees of
regular depth-`d` formulas (`CanonTree` from `PNP.Rossman19CriticalityDTSizeCore`), corresponding
to Section 6 (Lemmas 24 and 26) of Benjamin Rossman, *Criticality of Regular Formulas*, 34th
Computational Complexity Conference (CCC 2019), LIPIcs Vol. 137, pp. 1:1–1:28
(`doi:10.4230/LIPIcs.CCC.2019.1`).

## Main Results

1. **Enumerative Helpers & Subtree Overwriting (`Section 1`):**
   - `boolLists`, `boolListsCard`, and exact binomial cardinalities (`2^k` and `C(t, s)`).
   - `ordFilter`, `mergeBits`, and bit-overwriting invariance along `CanonTree.follow`
     (`liftSubtree_follow_unpack` and `gate_follow_unpack_aux`).
2. **Serial Stage Partitions and Flattened Slots (`Section 1`, Lemmas 24 & 26):**
   - `SerialStep`, `SerialSat`, `FlatSlot`, `FlatChoice`, `allStagePartitions` (`≤ 2^s`),
     `buildFlatSlots`, and `FlatMatchRestr`.
   - `rossman19_lemma26_serial_unpack` and its `k = 1` specialization `rossman19_lemma24_unpack`.
3. **Depth-1 Partial Restriction Disintegration & Section 9 Refutation (`Section 2`):**
   - `constChain1`, `canonTree_depth1_cases`, `partialRestrictProb` (with monotonicity, zero, `≤ 1`,
     and single-coordinate split lemmas for `Lemma 28`).
   - `sec9Formula` and exact leaf counts `2^m + 3 < 2^{m + 1}` refuting Section 9 monotonicity.
-/

set_option autoImplicit false

namespace PNP.Rossman19CanonicalTreeUnpackCore

open scoped BigOperators
open PNP.Boppana97AverageSensitivityCore
open PNP.Boppana97DNFInfluenceBoundCore
open PNP.Boppana97AC0AvgSensTheorem
open PNP.Rossman19CriticalityCore
open PNP.Rossman19SizeDNFSwitchingAndAvgSensCore
open PNP.Rossman19CriticalityDTSizeCore

/-! ## Section 1: Serial Unpacking and Stage Partitions (`Lemmas 24 & 26`) -/

/-- Exact `Finset` of all Boolean lists of length `k`. -/
def boolLists : ℕ → Finset (List Bool)
  | 0 => {[]}
  | k + 1 => (boolLists k).image (false :: ·) ∪ (boolLists k).image (true :: ·)

/-- Membership in `boolLists k` characterizes length `k`. -/
theorem mem_boolLists {k : ℕ} {l : List Bool} : l ∈ boolLists k ↔ l.length = k := by
  induction k generalizing l with
  | zero => simp [boolLists]
  | succ k ih =>
      simp only [boolLists, Finset.mem_union, Finset.mem_image]
      cases l with
      | nil => simp
      | cons b rest =>
          cases b
          · simp [ih]
          · simp [ih]

/-- `(boolLists k).card = 2 ^ k`. -/
theorem card_boolLists (k : ℕ) : (boolLists k).card = 2 ^ k := by
  induction k with
  | zero => simp [boolLists]
  | succ k ih =>
      simp only [boolLists]
      have hdisj : Disjoint ((boolLists k).image (false :: ·)) ((boolLists k).image (true :: ·)) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, hc⟩ := Finset.mem_image.mp h2
        cases hc
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), ih, pow_succ']
      ring

/-- Exact `Finset` of length-`t` Boolean lists containing `s` copies of `true`. -/
def boolListsCard (t s : ℕ) : Finset (List Bool) :=
  (boolLists t).filter (fun q => q.count true = s)

/-- Membership in `boolListsCard t s`. -/
theorem mem_boolListsCard {t s : ℕ} {q : List Bool} :
    q ∈ boolListsCard t s ↔ q.length = t ∧ q.count true = s := by
  simp [boolListsCard, mem_boolLists]

/-- `(boolListsCard t s).card = t.choose s`. -/
theorem card_boolListsCard : ∀ (t s : ℕ), (boolListsCard t s).card = Nat.choose t s
  | 0, 0 => by
      have h : boolListsCard 0 0 = {[]} := by
        ext q
        simp only [mem_boolListsCard, List.length_eq_zero_iff, Finset.mem_singleton]
        exact ⟨fun ⟨hq, _⟩ => hq, fun hq => ⟨hq, by subst hq; simp⟩⟩
      rw [h]; simp
  | 0, s + 1 => by
      have h : boolListsCard 0 (s + 1) = ∅ := by
        ext q; simp only [mem_boolListsCard, List.length_eq_zero_iff, Finset.notMem_empty,
          iff_false, not_and]; intro hlen; subst hlen; simp
      rw [h]; simp
  | t + 1, s => by
      let S0 := ((boolLists t).filter (fun q => q.count true = s)).image (false :: ·)
      let S1 := ((boolLists t).filter (fun q => q.count true + 1 = s)).image (true :: ·)
      have hunion : boolListsCard (t + 1) s = S0 ∪ S1 := by
        ext q
        simp only [mem_boolListsCard, Finset.mem_union, S0, S1, Finset.mem_image,
          Finset.mem_filter, mem_boolLists]
        cases q with
        | nil => simp
        | cons b rest =>
            cases b
            · simp only [List.length_cons, Nat.succ_inj,
                List.count_cons_of_ne (by decide : false ≠ true)]
              constructor
              · intro ⟨hl, hc⟩; exact Or.inl ⟨rest, ⟨hl, hc⟩, rfl⟩
              · rintro (⟨r, ⟨hl, hc⟩, h⟩ | ⟨r, _, h⟩)
                · cases h; exact ⟨hl, hc⟩
                · cases h
            · simp only [List.length_cons, Nat.succ_inj, List.count_cons_self]
              constructor
              · intro ⟨hl, hc⟩; exact Or.inr ⟨rest, ⟨hl, hc⟩, rfl⟩
              · rintro (⟨r, _, h⟩ | ⟨r, ⟨hl, hc⟩, h⟩)
                · cases h
                · cases h; exact ⟨hl, hc⟩
      have hdisj : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]; intro x h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, hc⟩ := Finset.mem_image.mp h2
        cases hc
      rw [hunion, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
      change (boolListsCard t s).card +
          ((boolLists t).filter (fun q => q.count true + 1 = s)).card = Nat.choose (t + 1) s
      cases s with
      | zero =>
          have he : (boolLists t).filter (fun q => q.count true + 1 = 0) = ∅ := by
            ext q; simp
          rw [he, Finset.card_empty, Nat.add_zero, card_boolListsCard t 0]; simp
      | succ s' =>
          have h1 : (boolLists t).filter (fun q => q.count true + 1 = s' + 1) =
              boolListsCard t s' := by
            ext q; simp [boolListsCard]
          rw [h1, card_boolListsCard t (s' + 1), card_boolListsCard t s',
            Nat.choose_succ_succ t s', Nat.add_comm]

/-- `ordOverwrite` depends on `S` only via `p.1 ∈ S` on entries `p ∈ β`. -/
theorem ordOverwrite_congr {n : ℕ} {S₁ S₂ : Finset (Fin n)} :
    ∀ (β : OrdRestr n) (bits : List Bool),
      (∀ p ∈ β, p.1 ∈ S₁ ↔ p.1 ∈ S₂) →
      ordOverwrite S₁ β bits = ordOverwrite S₂ β bits
  | [], _, _ => rfl
  | (v, a) :: rest, bits, h => by
      have hv := h (v, a) (List.mem_cons_self ..)
      have hrest : ∀ p ∈ rest, p.1 ∈ S₁ ↔ p.1 ∈ S₂ :=
        fun p hp => h p (List.mem_cons_of_mem _ hp)
      simp only [ordOverwrite]
      by_cases hv1 : v ∈ S₁
      · have hv2 : v ∈ S₂ := hv.mp hv1
        simp only [hv1, hv2, ↓reduceIte]
        cases bits with
        | nil => simp [ordOverwrite_congr rest [] hrest]
        | cons c cs => simp [ordOverwrite_congr rest cs hrest]
      · have hv2 : v ∉ S₂ := fun hm => hv1 (hv.mpr hm)
        simp only [hv1, hv2, ↓reduceIte, ordOverwrite_congr rest bits hrest]

/-- `mergeBits` distributes across concatenation `(b₁ ++ b₂)` and `(q₁ ++ q₂)`. -/
theorem mergeBits_append :
    ∀ (b₁ b₂ q₁ q₂ a₁ a₂ : List Bool),
      q₁.length = b₁.length → a₁.length = q₁.count true →
      mergeBits (b₁ ++ b₂) (q₁ ++ q₂) (a₁ ++ a₂) = mergeBits b₁ q₁ a₁ ++ mergeBits b₂ q₂ a₂
  | [], b₂, [], q₂, [], a₂, _, _ => rfl
  | [], _, _ :: _, _, _, _, hq, _ => by simp at hq
  | _ :: _, _, [], _, _, _, hq, _ => by simp at hq
  | [], _, [], _, _ :: _, _, _, ha => by simp at ha
  | b0 :: bs, b₂, false :: qs, q₂, a₁, a₂, hq, ha => by
      simp only [List.cons_append, mergeBits, List.cons.injEq, true_and]
      exact mergeBits_append bs b₂ qs q₂ a₁ a₂ (by simpa using hq) (by simpa using ha)
  | _ :: bs, b₂, true :: qs, q₂, [], a₂, hq, ha => by simp at ha
  | b0 :: bs, b₂, true :: qs, q₂, a0 :: as', a₂, hq, ha => by
      simp only [List.cons_append, mergeBits, List.cons.injEq, true_and]
      exact mergeBits_append bs b₂ qs q₂ as' a₂ (by simpa using hq)
        (by simp [List.count_cons_self] at ha; exact ha)

/-- Repeated `mergeBits` with the same selector mask `q` is idempotent (`(b ←_q a) ←_q c = b ←_q c`). -/
theorem mergeBits_mergeBits_idem :
    ∀ (b q a c : List Bool),
      q.length = b.length → a.length = q.count true → c.length = q.count true →
      mergeBits (mergeBits b q a) q c = mergeBits b q c
  | [], [], [], [], _, _, _ => rfl
  | [], _ :: _, _, _, hq, _, _ => by simp at hq
  | _ :: _, [], _, _, hq, _, _ => by simp at hq
  | [], [], _ :: _, _, _, ha, _ => by simp at ha
  | [], [], [], _ :: _, _, _, hc => by simp at hc
  | b0 :: bs, false :: qs, a, c, hq, ha, hc => by
      simp only [mergeBits, List.cons.injEq, true_and]
      exact mergeBits_mergeBits_idem bs qs a c (by simpa using hq) (by simpa using ha)
        (by simpa using hc)
  | _ :: _, true :: _, [], _, _, ha, _ => by simp at ha
  | _ :: _, true :: _, _ :: _, [], _, _, hc => by simp at hc
  | b0 :: bs, true :: qs, a0 :: as', c0 :: cs', hq, ha, hc => by
      simp only [mergeBits, List.cons.injEq, true_and]
      exact mergeBits_mergeBits_idem bs qs as' cs' (by simpa using hq)
        (by simp [List.count_cons_self] at ha; exact ha)
        (by simp [List.count_cons_self] at hc; exact hc)

/-- Preserving `ordFilter (stars S₂)` bit values under `ordOverwrite S₁ β (mergeBits b q a)`. -/
theorem ordFilter_ordOverwrite_mergeBits {n : ℕ} {S₁ S₂ : Finset (Fin n)} (hsub : S₂ ⊆ S₁) :
    ∀ (β : OrdRestr n) (b q a : List Bool),
      b.length = (ordFilter S₁ β).length →
      q = (ordFilter S₁ β).map (fun p => decide (p.1 ∈ S₂)) →
      a.length = (ordFilter S₂ β).length →
      (ordFilter S₂ (ordOverwrite S₁ β (mergeBits b q a))).map Prod.snd = a
  | [], b, q, a, _, _, ha => by
      cases a with
      | nil => simp [ordOverwrite, ordFilter]
      | cons _ _ => simp [ordFilter] at ha
  | (v, val) :: rest, b, q, a, hb, hq, ha => by
      by_cases hv1 : v ∈ S₁
      · cases b with
        | nil => simp [ordFilter, hv1] at hb
        | cons b0 bs =>
            have hq' : q = decide (v ∈ S₂) :: (ordFilter S₁ rest).map (fun p => decide (p.1 ∈ S₂)) := by
              simpa [ordFilter, hv1] using hq
            rw [hq']
            by_cases hv2 : v ∈ S₂
            · cases a with
              | nil => simp [ordFilter, hv2] at ha
              | cons a0 as' =>
                  simp only [hv2, decide_true, ordFilter, hv1, List.filter_cons, ↓reduceIte,
                    mergeBits, ordOverwrite, List.map_cons, List.cons.injEq, true_and]
                  exact ordFilter_ordOverwrite_mergeBits hsub rest bs _ as'
                    (by simpa [ordFilter, hv1] using hb) rfl
                    (by simpa [ordFilter, hv2] using ha)
            · simp only [hv2, decide_false, mergeBits, ordOverwrite, ordFilter, hv1,
                List.filter_cons, ↓reduceIte, Bool.false_eq_true]
              exact ordFilter_ordOverwrite_mergeBits hsub rest bs _ a
                (by simpa [ordFilter, hv1] using hb) rfl
                (by simpa [ordFilter, hv2] using ha)
      · have hv2 : v ∉ S₂ := fun h => hv1 (hsub h)
        simp only [ordOverwrite, hv1, ↓reduceIte, ordFilter, hv2, List.filter_cons]
        exact ordFilter_ordOverwrite_mergeBits hsub rest b q a
          (by simpa [ordFilter, hv1] using hb) (by simpa [ordFilter, hv1] using hq)
          (by simpa [ordFilter, hv2] using ha)

/-- One stage `(formula, branchBits, prefixBits)` in a serial canonical-tree query sequence. -/
structure SerialStep (n d : ℕ) where
  formula : RegFormula n d
  branchBits : List Bool
  prefixBits : List Bool

/-- Well-formedness of a list of serial steps: each `branchBits` is nonempty and `prefixBits` has
length equal to the sum of preceding `branchBits` lengths. -/
def SerialStepsValid {n : ℕ} (d : ℕ) : List (SerialStep n d) → ℕ → Prop
  | [], _ => True
  | st :: rest, acc =>
      1 ≤ st.branchBits.length ∧ st.prefixBits.length = acc ∧
        SerialStepsValid d rest (acc + st.branchBits.length)

/-- Serial canonical-tree matching predicate `T^{(a_h)}_{ρ₁..ρ_d}(F_h ↾ ((α₁..α_{h-1}) ←_{Stars} c_h)) = α_h`. -/
def SerialSat {n d : ℕ} (δs : RestrChain n d) :
    OrdRestr n → List (SerialStep n d) → List (OrdRestr n) → Prop
  | _, [], [] => True
  | pref, st :: rest, α :: αs =>
      (canonTree δs (st.formula.restrict (ordToRestr
        (ordOverwrite (stars (chainCum δs)) pref st.prefixBits)))).follow st.branchBits = some α ∧
      SerialSat δs (pref ++ α) rest αs
  | _, _, _ => False

/-- Helper: `completeAssign (refineRestr ρ α)` agrees with `ρ`. -/
private theorem restrictBool_restrict_ord {n d : ℕ} {ρ : Restriction n} {δγ : OrdRestr n}
    (hc : ordConsistent ρ δγ) (H : RegFormula n d) (x : Fin n → Bool) :
    restrictBool (H.restrict (ordToRestr δγ)).eval ρ x =
      restrictBool H.eval (refineRestr ρ (ordToRestr δγ)) x := by
  rw [restrictBool, RegFormula.eval_restrict, restrictBool, ← completeAssign_refineRestr,
    refineRestr_ordToRestr_comm hc]
  rfl

/-- Helper: prepending `(v, val)` outside `ordDom δγ` equals restricting by `singleRestr v val` then `δγ`. -/
private theorem restrict_cons_eq_refineRestr {n d : ℕ} (G : RegFormula n d) (v : Fin n) (val : Bool)
    (δγ : OrdRestr n) (hv : v ∉ ordDom δγ) :
    G.restrict (ordToRestr ((v, val) :: δγ)) =
      (G.restrict (singleRestr v val)).restrict (ordToRestr δγ) := by
  rw [RegFormula.restrict_restrict]; congr 1; funext i
  by_cases hi : i = v
  · rw [hi]
    have hnone : ordToRestr δγ v = none := by
      by_contra hne; exact hv (restrDom_ordToRestr _ ▸ mem_restrDom.mpr hne)
    simp [ordToRestr, refineRestr, singleRestr]
  · simp [ordToRestr, refineRestr, singleRestr, emptyRestr, hi]

/-- Helper: invariance of `ordFilter` and `ordOverwrite` on `β'` when updating `ρ_prev` at `v ∉ ordDom β'`. -/
private theorem liftSubtree_update_congr {n : ℕ} (v : Fin n) (val : Bool)
    (ρ_prev ρ_d : Restriction n) (β' : OrdRestr n) (b a_h : List Bool)
    (hv_not_β' : v ∉ ordDom β') :
    ordFilter (stars (Function.update ρ_prev v (some val))) β' = ordFilter (stars ρ_prev) β' ∧
    ordOverwrite (stars (Function.update ρ_prev v (some val))) β'
      (mergeBits b ((ordFilter (stars (Function.update ρ_prev v (some val))) β').map
        (fun p => decide (p.1 ∈ stars ρ_d))) a_h) =
    ordOverwrite (stars ρ_prev) β'
      (mergeBits b ((ordFilter (stars ρ_prev) β').map
        (fun p => decide (p.1 ∈ stars ρ_d))) a_h) := by
  have hfilt : ordFilter (stars (Function.update ρ_prev v (some val))) β' =
      ordFilter (stars ρ_prev) β' := by
    unfold ordFilter; apply List.filter_congr; intro p hp
    have hne : p.1 ≠ v := fun he => hv_not_β' (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, he⟩))
    simp [stars, Function.update_of_ne hne]
  refine ⟨hfilt, ?_⟩
  rw [hfilt]; apply ordOverwrite_congr; intro p hp
  have hne : p.1 ≠ v := fun he => hv_not_β' (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, he⟩))
  simp [stars, Function.update_of_ne hne]

/-- Helper: wrap a recursive branch result for `.branch v lo hi` when `ρ_d v = some val`. -/
private theorem liftSubtree_branch_fixed {n d : ℕ} (isOr : Bool) (v : Fin n) (val : Bool)
    (lo hi : CanonTree n) (ρ_prev ρ_d : Restriction n) (G : RegFormula n d)
    (γ₀ : OrdRestr n) (cont : OrdRestr n → CanonTree n) (a : List Bool) (α' : OrdRestr n)
    (hvG : v ∈ G.supp) (hρpv : ρ_prev v = none) (hρdv : ρ_d v = some val)
    (b : List Bool) (β' : OrdRestr n) (a_h a_t : List Bool) (α_t : OrdRestr n)
    (ha : a = a_h ++ a_t)
    (hb : b.length = (ordFilter (stars (Function.update ρ_prev v (some val))) β').length)
    (hqa : a_h.length = ((ordFilter (stars (Function.update ρ_prev v (some val))) β').map
      (fun p => decide (p.1 ∈ stars ρ_d))).count true)
    (had : a_h.length = (ordFilter (stars ρ_d) β').length)
    (hfol : (if val then hi else lo).follow b = some β')
    (hcd_β : ordConsistent ρ_d β')
    (hcd_δ : ordConsistent ρ_d (ordOverwrite (stars (Function.update ρ_prev v (some val))) β'
      (mergeBits b ((ordFilter (stars (Function.update ρ_prev v (some val))) β').map
        (fun p => decide (p.1 ∈ stars ρ_d))) a_h)))
    (hdom : ordDom (ordOverwrite (stars (Function.update ρ_prev v (some val))) β'
      (mergeBits b ((ordFilter (stars (Function.update ρ_prev v (some val))) β').map
        (fun p => decide (p.1 ∈ stars ρ_d))) a_h)) = ordDom β')
    (hnd : ((ordOverwrite (stars (Function.update ρ_prev v (some val))) β'
      (mergeBits b ((ordFilter (stars (Function.update ρ_prev v (some val))) β').map
        (fun p => decide (p.1 ∈ stars ρ_d))) a_h)).map Prod.fst).Nodup)
    (hsub : ordDom (ordOverwrite (stars (Function.update ρ_prev v (some val))) β'
      (mergeBits b ((ordFilter (stars (Function.update ρ_prev v (some val))) β').map
        (fun p => decide (p.1 ∈ stars ρ_d))) a_h)) ⊆ (G.restrict (singleRestr v val)).supp)
    (hconst : ∀ x, restrictBool (G.restrict (singleRestr v val)).eval
      (refineRestr (Function.update ρ_prev v (some val)) (ordToRestr β')) x = isOr)
    (hbits : (ordFilter (stars ρ_d) (ordOverwrite (stars (Function.update ρ_prev v (some val))) β'
      (mergeBits b ((ordFilter (stars (Function.update ρ_prev v (some val))) β').map
        (fun p => decide (p.1 ∈ stars ρ_d))) a_h))).map Prod.snd = a_h)
    (hα' : α' = ordOverwrite (stars (Function.update ρ_prev v (some val))) β'
      (mergeBits b ((ordFilter (stars (Function.update ρ_prev v (some val))) β').map
        (fun p => decide (p.1 ∈ stars ρ_d))) a_h) ++ α_t)
    (hcont : (cont ((γ₀ ++ [(v, val)]) ++ ordOverwrite (stars (Function.update ρ_prev v (some val))) β'
      (mergeBits b ((ordFilter (stars (Function.update ρ_prev v (some val))) β').map
        (fun p => decide (p.1 ∈ stars ρ_d))) a_h))).follow a_t = some α_t)
    (hdich : (∀ x, restrictBool ((G.restrict (singleRestr v val)).restrict
        (ordToRestr (ordOverwrite (stars (Function.update ρ_prev v (some val))) β'
          (mergeBits b ((ordFilter (stars (Function.update ρ_prev v (some val))) β').map
            (fun p => decide (p.1 ∈ stars ρ_d))) a_h)))).eval ρ_d x = !isOr) ∨
      (∀ x, restrictBool ((G.restrict (singleRestr v val)).restrict
        (ordToRestr (ordOverwrite (stars (Function.update ρ_prev v (some val))) β'
          (mergeBits b ((ordFilter (stars (Function.update ρ_prev v (some val))) β').map
            (fun p => decide (p.1 ∈ stars ρ_d))) a_h)))).eval ρ_d x = isOr)) :
    ∃ (b' : List Bool) (β : OrdRestr n) (a_head a_tail : List Bool) (α_tail : OrdRestr n),
      let q := (ordFilter (stars ρ_prev) β).map (fun p => decide (p.1 ∈ stars ρ_d))
      let δγ := ordOverwrite (stars ρ_prev) β (mergeBits b' q a_head)
      a = a_head ++ a_tail ∧
      b'.length = (ordFilter (stars ρ_prev) β).length ∧
      a_head.length = q.count true ∧
      a_head.length = (ordFilter (stars ρ_d) β).length ∧
      (CanonTree.branch v lo hi).follow b' = some β ∧
      ordConsistent ρ_d β ∧ ordConsistent ρ_d δγ ∧
      ordDom δγ = ordDom β ∧ (δγ.map Prod.fst).Nodup ∧ ordDom δγ ⊆ G.supp ∧
      (∀ x, restrictBool G.eval (refineRestr ρ_prev (ordToRestr β)) x = isOr) ∧
      (ordFilter (stars ρ_d) δγ).map Prod.snd = a_head ∧
      (v, val) :: α' = δγ ++ α_tail ∧
      (cont (γ₀ ++ δγ)).follow a_tail = some α_tail ∧
      ((∀ x, restrictBool (G.restrict (ordToRestr δγ)).eval ρ_d x = !isOr) ∨
       (∀ x, restrictBool (G.restrict (ordToRestr δγ)).eval ρ_d x = isOr)) := by
  have hv_star_prev : v ∈ stars ρ_prev := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hρpv⟩
  have hv_not_star_d : v ∉ stars ρ_d := by simp [stars, hρdv]
  have hv_not_β' : v ∉ ordDom β' := by
    intro hm; rw [← hdom] at hm; have h1 := hsub hm
    rw [RegFormula.supp_restrict, restrDom_singleRestr, Finset.mem_sdiff,
      Finset.mem_singleton] at h1
    exact h1.2 rfl
  obtain ⟨hfilt_eq, hover_eq⟩ := liftSubtree_update_congr v val ρ_prev ρ_d β' b a_h hv_not_β'
  rw [hover_eq] at hcd_δ hdom hnd hsub hbits hα' hcont hdich
  rw [hfilt_eq] at hb hqa
  let q_tail := (ordFilter (stars ρ_prev) β').map (fun p => decide (p.1 ∈ stars ρ_d))
  let δγ_tail := ordOverwrite (stars ρ_prev) β' (mergeBits b q_tail a_h)
  have hq_eq : (ordFilter (stars ρ_prev) ((v, val) :: β')).map (fun p => decide (p.1 ∈ stars ρ_d)) =
      decide (v ∈ stars ρ_d) :: q_tail := by
    simp [ordFilter, hv_star_prev, q_tail]
  have hδ_head :
      ordOverwrite (stars ρ_prev) ((v, val) :: β')
        (mergeBits (val :: b) (decide (v ∈ stars ρ_d) :: q_tail) a_h) = (v, val) :: δγ_tail := by
    simp [ordOverwrite, hv_star_prev, hv_not_star_d, mergeBits, δγ_tail, q_tail]
  have hδγ_eq :
      ordOverwrite (stars ρ_prev) ((v, val) :: β')
        (mergeBits (val :: b) ((ordFilter (stars ρ_prev) ((v, val) :: β')).map
          (fun p => decide (p.1 ∈ stars ρ_d))) a_h) = (v, val) :: δγ_tail := by
    rw [hq_eq]; exact hδ_head
  have hv_not_δ : v ∉ ordDom δγ_tail := by rw [hdom]; exact hv_not_β'
  refine ⟨val :: b, (v, val) :: β', a_h, a_t, α_t, ha, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · simpa [ordFilter, hv_star_prev] using hb
  · rw [hq_eq]; simp [hv_not_star_d]; exact hqa
  · simpa [ordFilter, hv_not_star_d] using had
  · cases val <;> simp [CanonTree.follow] <;> exact hfol
  · intro p hp b' hρp; rcases List.mem_cons.mp hp with rfl | hp'
    · rw [hρdv] at hρp; exact Option.some.inj hρp
    · exact hcd_β p hp' b' hρp
  · rw [hδγ_eq]
    intro p hp b' hρp; rcases List.mem_cons.mp hp with rfl | hp'
    · rw [hρdv] at hρp; exact Option.some.inj hρp
    · exact hcd_δ p hp' b' hρp
  · rw [hδγ_eq]; simp only [ordDom, List.map_cons, List.toFinset_cons]
    exact congrArg (insert v) hdom
  · rw [hδγ_eq]; simp only [List.map_cons, List.nodup_cons]
    exact ⟨fun hm => hv_not_δ (List.mem_toFinset.mpr hm), hnd⟩
  · rw [hδγ_eq]; simp only [ordDom, List.map_cons, List.toFinset_cons]
    intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hvG
    · exact (Finset.mem_sdiff.mp (RegFormula.supp_restrict (singleRestr v val) G ▸ hsub hw')).1
  · intro x
    have h1 := hconst x
    rw [restrictBool, RegFormula.eval_restrict, restrictBool, ← completeAssign_refineRestr] at h1
    have hreq : refineRestr (singleRestr v val) (refineRestr (Function.update ρ_prev v (some val))
        (ordToRestr β')) = refineRestr ρ_prev (ordToRestr ((v, val) :: β')) := by
      funext i; by_cases hi : i = v
      · subst hi; simp [refineRestr, singleRestr, ordToRestr, hρpv]
      · simp [refineRestr, singleRestr, emptyRestr, ordToRestr, hi]
    rwa [hreq] at h1
  · rw [hδγ_eq]
    simp only [ordFilter, List.filter_cons, hv_not_star_d, decide_false, Bool.false_eq_true,
      ↓reduceIte]
    exact hbits
  · rw [hδγ_eq]; simp only [List.cons_append, List.cons.injEq, true_and]; exact hα'
  · rw [hδγ_eq]; simpa [List.append_assoc] using hcont
  · rw [hδγ_eq]
    have heq_rest : ∀ x, restrictBool (G.restrict (ordToRestr ((v, val) :: δγ_tail))).eval ρ_d x =
        restrictBool ((G.restrict (singleRestr v val)).restrict (ordToRestr δγ_tail)).eval ρ_d x :=
      fun x => congrArg (fun F' => restrictBool F'.eval ρ_d x)
        (restrict_cons_eq_refineRestr G v val δγ_tail hv_not_δ)
    rcases hdich with hd1 | hd2
    · exact Or.inl (fun x => (heq_rest x).trans (hd1 x))
    · exact Or.inr (fun x => (heq_rest x).trans (hd2 x))

/-- Helper: wrap a recursive branch result for `.branch v lo hi` when `ρ_d v = none`. -/
private theorem liftSubtree_branch_star {n d : ℕ} (isOr : Bool) (v : Fin n) (a0 bτ : Bool)
    (lo hi : CanonTree n) (ρ_prev ρ_d : Restriction n) (G : RegFormula n d)
    (γ₀ : OrdRestr n) (cont : OrdRestr n → CanonTree n) (a_rest : List Bool) (α' : OrdRestr n)
    (hvG : v ∈ G.supp) (hρpv : ρ_prev v = none) (hρdv : ρ_d v = none)
    (b : List Bool) (β' : OrdRestr n) (a_h a_t : List Bool) (α_t : OrdRestr n)
    (ha : a_rest = a_h ++ a_t)
    (hb : b.length = (ordFilter (stars (Function.update ρ_prev v (some bτ))) β').length)
    (hqa : a_h.length = ((ordFilter (stars (Function.update ρ_prev v (some bτ))) β').map
      (fun p => decide (p.1 ∈ stars ρ_d))).count true)
    (had : a_h.length = (ordFilter (stars ρ_d) β').length)
    (hfol : (if bτ then hi else lo).follow b = some β')
    (hcd_β : ordConsistent ρ_d β')
    (hcd_δ : ordConsistent ρ_d (ordOverwrite (stars (Function.update ρ_prev v (some bτ))) β'
      (mergeBits b ((ordFilter (stars (Function.update ρ_prev v (some bτ))) β').map
        (fun p => decide (p.1 ∈ stars ρ_d))) a_h)))
    (hdom : ordDom (ordOverwrite (stars (Function.update ρ_prev v (some bτ))) β'
      (mergeBits b ((ordFilter (stars (Function.update ρ_prev v (some bτ))) β').map
        (fun p => decide (p.1 ∈ stars ρ_d))) a_h)) = ordDom β')
    (hnd : ((ordOverwrite (stars (Function.update ρ_prev v (some bτ))) β'
      (mergeBits b ((ordFilter (stars (Function.update ρ_prev v (some bτ))) β').map
        (fun p => decide (p.1 ∈ stars ρ_d))) a_h)).map Prod.fst).Nodup)
    (hsub : ordDom (ordOverwrite (stars (Function.update ρ_prev v (some bτ))) β'
      (mergeBits b ((ordFilter (stars (Function.update ρ_prev v (some bτ))) β').map
        (fun p => decide (p.1 ∈ stars ρ_d))) a_h)) ⊆ (G.restrict (singleRestr v bτ)).supp)
    (hconst : ∀ x, restrictBool (G.restrict (singleRestr v bτ)).eval
      (refineRestr (Function.update ρ_prev v (some bτ)) (ordToRestr β')) x = isOr)
    (hbits : (ordFilter (stars ρ_d) (ordOverwrite (stars (Function.update ρ_prev v (some bτ))) β'
      (mergeBits b ((ordFilter (stars (Function.update ρ_prev v (some bτ))) β').map
        (fun p => decide (p.1 ∈ stars ρ_d))) a_h))).map Prod.snd = a_h)
    (hα' : α' = ordOverwrite (stars (Function.update ρ_prev v (some bτ))) β'
      (mergeBits b ((ordFilter (stars (Function.update ρ_prev v (some bτ))) β').map
        (fun p => decide (p.1 ∈ stars ρ_d))) a_h) ++ α_t)
    (hcont : (cont ((γ₀ ++ [(v, a0)]) ++ ordOverwrite (stars (Function.update ρ_prev v (some bτ))) β'
      (mergeBits b ((ordFilter (stars (Function.update ρ_prev v (some bτ))) β').map
        (fun p => decide (p.1 ∈ stars ρ_d))) a_h))).follow a_t = some α_t)
    (hdich : bτ ≠ a0 →
      ∀ x, restrictBool (G.restrict (singleRestr v a0)).eval ρ_d x = !isOr)
    (hdich_eq : bτ = a0 →
      ((∀ x, restrictBool ((G.restrict (singleRestr v bτ)).restrict
          (ordToRestr (ordOverwrite (stars (Function.update ρ_prev v (some bτ))) β'
            (mergeBits b ((ordFilter (stars (Function.update ρ_prev v (some bτ))) β').map
              (fun p => decide (p.1 ∈ stars ρ_d))) a_h)))).eval ρ_d x = !isOr) ∨
       (∀ x, restrictBool ((G.restrict (singleRestr v bτ)).restrict
          (ordToRestr (ordOverwrite (stars (Function.update ρ_prev v (some bτ))) β'
            (mergeBits b ((ordFilter (stars (Function.update ρ_prev v (some bτ))) β').map
              (fun p => decide (p.1 ∈ stars ρ_d))) a_h)))).eval ρ_d x = isOr))) :
    ∃ (b' : List Bool) (β : OrdRestr n) (a_head a_tail : List Bool) (α_tail : OrdRestr n),
      let q := (ordFilter (stars ρ_prev) β).map (fun p => decide (p.1 ∈ stars ρ_d))
      let δγ := ordOverwrite (stars ρ_prev) β (mergeBits b' q a_head)
      a0 :: a_rest = a_head ++ a_tail ∧
      b'.length = (ordFilter (stars ρ_prev) β).length ∧
      a_head.length = q.count true ∧
      a_head.length = (ordFilter (stars ρ_d) β).length ∧
      (CanonTree.branch v lo hi).follow b' = some β ∧
      ordConsistent ρ_d β ∧ ordConsistent ρ_d δγ ∧
      ordDom δγ = ordDom β ∧ (δγ.map Prod.fst).Nodup ∧ ordDom δγ ⊆ G.supp ∧
      (∀ x, restrictBool G.eval (refineRestr ρ_prev (ordToRestr β)) x = isOr) ∧
      (ordFilter (stars ρ_d) δγ).map Prod.snd = a_head ∧
      (v, a0) :: α' = δγ ++ α_tail ∧
      (cont (γ₀ ++ δγ)).follow a_tail = some α_tail ∧
      ((∀ x, restrictBool (G.restrict (ordToRestr δγ)).eval ρ_d x = !isOr) ∨
       (∀ x, restrictBool (G.restrict (ordToRestr δγ)).eval ρ_d x = isOr)) := by
  have hv_star_prev : v ∈ stars ρ_prev := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hρpv⟩
  have hv_star_d : v ∈ stars ρ_d := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hρdv⟩
  have hv_not_β' : v ∉ ordDom β' := by
    intro hm; rw [← hdom] at hm; have h1 := hsub hm
    rw [RegFormula.supp_restrict, restrDom_singleRestr, Finset.mem_sdiff,
      Finset.mem_singleton] at h1
    exact h1.2 rfl
  obtain ⟨hfilt_eq, hover_eq⟩ := liftSubtree_update_congr v bτ ρ_prev ρ_d β' b a_h hv_not_β'
  rw [hover_eq] at hcd_δ hdom hnd hsub hbits hα' hcont hdich_eq
  rw [hfilt_eq] at hb hqa
  let q_tail := (ordFilter (stars ρ_prev) β').map (fun p => decide (p.1 ∈ stars ρ_d))
  let δγ_tail := ordOverwrite (stars ρ_prev) β' (mergeBits b q_tail a_h)
  have hq_eq : (ordFilter (stars ρ_prev) ((v, bτ) :: β')).map (fun p => decide (p.1 ∈ stars ρ_d)) =
      decide (v ∈ stars ρ_d) :: q_tail := by
    simp [ordFilter, hv_star_prev, q_tail]
  have hδ_head :
      ordOverwrite (stars ρ_prev) ((v, bτ) :: β')
        (mergeBits (bτ :: b) (decide (v ∈ stars ρ_d) :: q_tail) (a0 :: a_h)) = (v, a0) :: δγ_tail := by
    simp [ordOverwrite, hv_star_prev, hv_star_d, mergeBits, δγ_tail, q_tail]
  have hδγ_eq :
      ordOverwrite (stars ρ_prev) ((v, bτ) :: β')
        (mergeBits (bτ :: b) ((ordFilter (stars ρ_prev) ((v, bτ) :: β')).map
          (fun p => decide (p.1 ∈ stars ρ_d))) (a0 :: a_h)) = (v, a0) :: δγ_tail := by
    rw [hq_eq]; exact hδ_head
  have hv_not_δ : v ∉ ordDom δγ_tail := by rw [hdom]; exact hv_not_β'
  refine ⟨bτ :: b, (v, bτ) :: β', a0 :: a_h, a_t, α_t, by simp [ha], ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [ordFilter, hv_star_prev] using hb
  · rw [hq_eq]; simp only [hv_star_d, decide_true, List.count_cons_self, List.length_cons,
      Nat.add_right_cancel_iff]; exact hqa
  · simpa [ordFilter, hv_star_d] using had
  · cases bτ <;> simp [CanonTree.follow] <;> exact hfol
  · intro p hp b' hρp; rcases List.mem_cons.mp hp with rfl | hp'
    · rw [hρdv] at hρp; cases hρp
    · exact hcd_β p hp' b' hρp
  · rw [hδγ_eq]
    intro p hp b' hρp; rcases List.mem_cons.mp hp with rfl | hp'
    · rw [hρdv] at hρp; cases hρp
    · exact hcd_δ p hp' b' hρp
  · rw [hδγ_eq]; simp only [ordDom, List.map_cons, List.toFinset_cons]
    exact congrArg (insert v) hdom
  · rw [hδγ_eq]; simp only [List.map_cons, List.nodup_cons]
    exact ⟨fun hm => hv_not_δ (List.mem_toFinset.mpr hm), hnd⟩
  · rw [hδγ_eq]; simp only [ordDom, List.map_cons, List.toFinset_cons]
    intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hvG
    · exact (Finset.mem_sdiff.mp (RegFormula.supp_restrict (singleRestr v bτ) G ▸ hsub hw')).1
  · intro x
    have h1 := hconst x
    rw [restrictBool, RegFormula.eval_restrict, restrictBool, ← completeAssign_refineRestr] at h1
    have hreq : refineRestr (singleRestr v bτ) (refineRestr (Function.update ρ_prev v (some bτ))
        (ordToRestr β')) = refineRestr ρ_prev (ordToRestr ((v, bτ) :: β')) := by
      funext i; by_cases hi : i = v
      · subst hi; simp [refineRestr, singleRestr, ordToRestr, hρpv]
      · simp [refineRestr, singleRestr, emptyRestr, ordToRestr, hi]
    rwa [hreq] at h1
  · rw [hδγ_eq]
    simp only [ordFilter, List.filter_cons, hv_star_d, decide_true, ↓reduceIte,
      List.map_cons, List.cons.injEq, true_and]
    exact hbits
  · rw [hδγ_eq]; simp only [List.cons_append, List.cons.injEq, true_and]; exact hα'
  · rw [hδγ_eq]; simpa [List.append_assoc] using hcont
  · rw [hδγ_eq]
    have heq_rest : ∀ (x : Fin n → Bool),
        restrictBool (G.restrict (ordToRestr ((v, a0) :: δγ_tail))).eval ρ_d x =
        restrictBool ((G.restrict (singleRestr v a0)).restrict (ordToRestr δγ_tail)).eval ρ_d x :=
      fun x => congrArg (fun F' => restrictBool F'.eval ρ_d x)
        (restrict_cons_eq_refineRestr G v a0 δγ_tail hv_not_δ)
    by_cases hba : bτ = a0
    · subst hba; rcases hdich_eq rfl with hd1 | hd2
      · exact Or.inl (fun x => (heq_rest x).trans (hd1 x))
      · exact Or.inr (fun x => (heq_rest x).trans (hd2 x))
    · refine Or.inl (fun x => ?_)
      rw [heq_rest x, restrictBool_restrict_ord hcd_δ, restrictBool, completeAssign_refineRestr]
      exact hdich hba _

/-- Helper: `liftSubtree` unpacking lemma (Definition 19 Case (iii)). -/
private theorem liftSubtree_follow_unpack {n d : ℕ} (isOr : Bool) :
    ∀ (τ : CanonTree n) (ρ_prev ρ_d : Restriction n) (G : RegFormula n d)
      (γ₀ : OrdRestr n) (cont : OrdRestr n → CanonTree n) (a : List Bool) (α : OrdRestr n),
      (∀ w ∈ G.supp, ∀ b, ρ_prev w = some b → ρ_d w = some b) →
      τ.Valid ρ_prev G →
      (∃ x : Fin n → Bool, restrictBool G.eval ρ_d x = isOr) →
      (liftSubtree ρ_d isOr τ G γ₀ cont).follow a = some α →
      ∃ (b : List Bool) (β : OrdRestr n) (a_head a_tail : List Bool) (α_tail : OrdRestr n),
        let q := (ordFilter (stars ρ_prev) β).map (fun p => decide (p.1 ∈ stars ρ_d))
        let δγ := ordOverwrite (stars ρ_prev) β (mergeBits b q a_head)
        a = a_head ++ a_tail ∧
        b.length = (ordFilter (stars ρ_prev) β).length ∧
        a_head.length = q.count true ∧
        a_head.length = (ordFilter (stars ρ_d) β).length ∧
        τ.follow b = some β ∧
        ordConsistent ρ_d β ∧
        ordConsistent ρ_d δγ ∧
        ordDom δγ = ordDom β ∧
        (δγ.map Prod.fst).Nodup ∧
        ordDom δγ ⊆ G.supp ∧
        (∀ x : Fin n → Bool, restrictBool G.eval (refineRestr ρ_prev (ordToRestr β)) x = isOr) ∧
        (ordFilter (stars ρ_d) δγ).map Prod.snd = a_head ∧
        α = δγ ++ α_tail ∧
        (cont (γ₀ ++ δγ)).follow a_tail = some α_tail ∧
        ((∀ x : Fin n → Bool, restrictBool (G.restrict (ordToRestr δγ)).eval ρ_d x = !isOr) ∨
         (∀ x : Fin n → Bool, restrictBool (G.restrict (ordToRestr δγ)).eval ρ_d x = isOr))
  | .leaf, ρ_prev, ρ_d, G, γ₀, cont, a, α, hprev_d, ⟨c, hc⟩, hsat, hf => by
      simp only [liftSubtree] at hf
      have hconst_d : ∀ x : Fin n → Bool, restrictBool G.eval ρ_d x = c := by
        intro x
        have heq : restrictBool G.eval ρ_d x =
            restrictBool G.eval ρ_prev (completeAssign ρ_d x) := by
          apply RegFormula.eval_eq_of_eq_on_supp G
          intro w hw
          cases hp : ρ_prev w with
          | none => simp [completeAssign, hp]
          | some b => simp [completeAssign, hp, hprev_d w hw b hp]
        rw [heq, hc]
      obtain ⟨xs, hxs⟩ := hsat
      have hcis : c = isOr := (hconst_d xs).symm.trans hxs
      subst hcis
      have heq_empty : refineRestr ρ_prev (ordToRestr ([] : OrdRestr n)) = ρ_prev := by
        funext i; cases h : ρ_prev i <;> simp [refineRestr, ordToRestr, emptyRestr, h]
      exact ⟨[], [], [], a, α, rfl, rfl, rfl, rfl, rfl,
        fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
        rfl, List.nodup_nil, Finset.empty_subset _,
        fun x => by rw [heq_empty]; exact hc x,
        rfl, rfl, by simpa [ordFilter, ordOverwrite, mergeBits] using hf,
        Or.inr fun x => by
          have hnil : ordOverwrite (stars ρ_prev) [] (mergeBits []
              ((ordFilter (stars ρ_prev) []).map (fun p => decide (p.1 ∈ stars ρ_d))) []) = [] := rfl
          have hord0 : ordToRestr ([] : OrdRestr n) = emptyRestr := rfl
          rw [hnil, hord0, RegFormula.restrict_emptyRestr]
          exact hconst_d x⟩
  | .fix v val next, ρ_prev, ρ_d, G, γ₀, cont, a, α, hprev_d,
      ⟨hvG, hρpv, hnext⟩, hsat, hf => by
      have hρdv : ρ_d v = some val := hprev_d v hvG val hρpv
      simp only [liftSubtree, CanonTree.follow, Option.map_eq_some_iff] at hf
      obtain ⟨α', hα', rfl⟩ := hf
      have hsat' : ∃ x, restrictBool (G.restrict (singleRestr v val)).eval ρ_d x = isOr := by
        obtain ⟨x, hx⟩ := hsat
        exact ⟨x, by rwa [restrictBool, eval_restrict_singleRestr_of_eq hρdv G x]⟩
      obtain ⟨b, β', a_h, a_t, α_t, ha, hb, hqa, had, hfol, hcd_β, hcd_δ, hdom,
        hnd, hsub, hconst, hbits, hα', hcont, hdich⟩ :=
        liftSubtree_follow_unpack isOr next ρ_prev ρ_d (G.restrict (singleRestr v val))
          (γ₀ ++ [(v, val)]) cont a α'
          (fun w hw => hprev_d w (by rw [RegFormula.supp_restrict] at hw; exact (Finset.mem_sdiff.mp hw).1))
          hnext hsat' hα'
      have hv_not_star_prev : v ∉ stars ρ_prev := by simp [stars, hρpv]
      have hv_not_star_d : v ∉ stars ρ_d := by simp [stars, hρdv]
      let q_tail := (ordFilter (stars ρ_prev) β').map (fun p => decide (p.1 ∈ stars ρ_d))
      let δγ_tail := ordOverwrite (stars ρ_prev) β' (mergeBits b q_tail a_h)
      have hv_not_dom : v ∉ ordDom δγ_tail := by
        intro hm
        have h1 := hsub hm
        rw [RegFormula.supp_restrict, restrDom_singleRestr, Finset.mem_sdiff,
          Finset.mem_singleton] at h1
        exact h1.2 rfl
      have hδ_eq :
          ordOverwrite (stars ρ_prev) ((v, val) :: β')
            (mergeBits b ((ordFilter (stars ρ_prev) ((v, val) :: β')).map
              (fun p => decide (p.1 ∈ stars ρ_d))) a_h) = (v, val) :: δγ_tail := by
        simp [ordFilter, hv_not_star_prev, ordOverwrite, δγ_tail, q_tail]
      refine ⟨b, (v, val) :: β', a_h, a_t, α_t, ha, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_⟩
      · simpa [ordFilter, hv_not_star_prev] using hb
      · simpa [ordFilter, hv_not_star_prev] using hqa
      · simpa [ordFilter, hv_not_star_d] using had
      · simp [CanonTree.follow, hfol]
      · intro p hp b' hρp; rcases List.mem_cons.mp hp with rfl | hp'
        · rw [hρdv] at hρp; exact Option.some.inj hρp
        · exact hcd_β p hp' b' hρp
      · rw [hδ_eq]
        intro p hp b' hρp; rcases List.mem_cons.mp hp with rfl | hp'
        · rw [hρdv] at hρp; exact Option.some.inj hρp
        · exact hcd_δ p hp' b' hρp
      · rw [hδ_eq]; simp only [ordDom, List.map_cons, List.toFinset_cons]
        exact congrArg (insert v) hdom
      · rw [hδ_eq]; simp only [List.map_cons, List.nodup_cons]
        exact ⟨fun hm => hv_not_dom (List.mem_toFinset.mpr hm), hnd⟩
      · rw [hδ_eq]; simp only [ordDom, List.map_cons, List.toFinset_cons]
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact hvG
        · exact (Finset.mem_sdiff.mp (RegFormula.supp_restrict (singleRestr v val) G ▸ hsub hw')).1
      · intro x
        have h1 := hconst x
        rw [restrictBool, RegFormula.eval_restrict, restrictBool, ← completeAssign_refineRestr] at h1
        have hreq : refineRestr (singleRestr v val) (refineRestr ρ_prev (ordToRestr β')) =
            refineRestr ρ_prev (ordToRestr ((v, val) :: β')) := by
          funext i; by_cases hi : i = v
          · subst hi; simp [refineRestr, singleRestr, hρpv]
          · simp [refineRestr, singleRestr, emptyRestr, ordToRestr, hi]
        rwa [hreq] at h1
      · rw [hδ_eq]
        simp only [ordFilter, List.filter_cons, hv_not_star_d, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        exact hbits
      · rw [hδ_eq]; simp only [List.cons_append, List.cons.injEq, true_and]; exact hα'
      · rw [hδ_eq]; simpa [List.append_assoc] using hcont
      · rw [hδ_eq]
        have heq_rest : ∀ x, restrictBool (G.restrict (ordToRestr ((v, val) :: δγ_tail))).eval ρ_d x =
            restrictBool ((G.restrict (singleRestr v val)).restrict (ordToRestr δγ_tail)).eval ρ_d x :=
          fun x => congrArg (fun F' => restrictBool F'.eval ρ_d x)
            (restrict_cons_eq_refineRestr G v val δγ_tail hv_not_dom)
        rcases hdich with hd1 | hd2
        · exact Or.inl (fun x => (heq_rest x).trans (hd1 x))
        · exact Or.inr (fun x => (heq_rest x).trans (hd2 x))
  | .branch v lo hi, ρ_prev, ρ_d, G, γ₀, cont, a, α, hprev_d,
      ⟨hvG, hρpv, hlo, hhi⟩, hsat, hf => by
      have hprev_sub : ∀ val : Bool, ∀ w ∈ (G.restrict (singleRestr v val)).supp, ∀ b,
          Function.update ρ_prev v (some val) w = some b → ρ_d w = some b := by
        intro val w hw b hup
        rw [RegFormula.supp_restrict, restrDom_singleRestr, Finset.mem_sdiff,
          Finset.mem_singleton] at hw
        rw [Function.update_of_ne hw.2] at hup; exact hprev_d w hw.1 b hup
      cases hρdv : ρ_d v with
      | some val =>
          have hsat' : ∃ x, restrictBool (G.restrict (singleRestr v val)).eval ρ_d x = isOr := by
            obtain ⟨x, hx⟩ := hsat
            exact ⟨x, by rwa [restrictBool, eval_restrict_singleRestr_of_eq hρdv G x]⟩
          cases val
          · simp only [liftSubtree, hρdv, CanonTree.follow, Option.map_eq_some_iff] at hf
            obtain ⟨α', hα', rfl⟩ := hf
            obtain ⟨b, β', a_h, a_t, α_t, ha, hb, hqa, had, hfol, hcd_β, hcd_δ, hdom,
              hnd, hsub, hconst, hbits, hα', hcont, hdich⟩ :=
              liftSubtree_follow_unpack isOr lo (Function.update ρ_prev v (some false)) ρ_d
                (G.restrict (singleRestr v false)) (γ₀ ++ [(v, false)]) cont a α'
                (hprev_sub false) hlo hsat' hα'
            exact liftSubtree_branch_fixed isOr v false lo hi ρ_prev ρ_d G γ₀ cont a α'
              hvG hρpv hρdv b β' a_h a_t α_t ha hb hqa had hfol hcd_β hcd_δ hdom hnd hsub
              hconst hbits hα' hcont hdich
          · simp only [liftSubtree, hρdv, CanonTree.follow, Option.map_eq_some_iff] at hf
            obtain ⟨α', hα', rfl⟩ := hf
            obtain ⟨b, β', a_h, a_t, α_t, ha, hb, hqa, had, hfol, hcd_β, hcd_δ, hdom,
              hnd, hsub, hconst, hbits, hα', hcont, hdich⟩ :=
              liftSubtree_follow_unpack isOr hi (Function.update ρ_prev v (some true)) ρ_d
                (G.restrict (singleRestr v true)) (γ₀ ++ [(v, true)]) cont a α'
                (hprev_sub true) hhi hsat' hα'
            exact liftSubtree_branch_fixed isOr v true lo hi ρ_prev ρ_d G γ₀ cont a α'
              hvG hρpv hρdv b β' a_h a_t α_t ha hb hqa had hfol hcd_β hcd_δ hdom hnd hsub
              hconst hbits hα' hcont hdich
      | none =>
          have hsat_alt : ∀ a0 : Bool,
              isConstFun (restrictBool (G.restrict (singleRestr v a0)).eval ρ_d) (!isOr) = true →
              ∃ x, restrictBool (G.restrict (singleRestr v (!a0))).eval ρ_d x = isOr := by
            intro a0 hcz
            have hnot_a := (isConstFun_eq_true _ _).mp hcz
            obtain ⟨x, hx⟩ := hsat
            refine ⟨x, ?_⟩
            have hxv : x v ≠ a0 := by
              intro hxa
              have h1 : restrictBool (G.restrict (singleRestr v a0)).eval ρ_d x =
                  restrictBool G.eval ρ_d x := by
                rw [restrictBool, RegFormula.eval_restrict, restrictBool]
                congr 1; funext i
                by_cases hi' : i = v
                · subst hi'; simp [completeAssign, singleRestr, hρdv, hxa]
                · simp [completeAssign, singleRestr, emptyRestr, hi']
              have hcontra := hnot_a x; rw [h1, hx] at hcontra
              cases isOr <;> simp at hcontra
            have hxna : x v = !a0 := by cases hxv' : x v <;> cases a0 <;> simp_all
            have h2 : restrictBool (G.restrict (singleRestr v (!a0))).eval ρ_d x =
                restrictBool G.eval ρ_d x := by
              rw [restrictBool, RegFormula.eval_restrict, restrictBool]
              congr 1; funext i
              by_cases hi' : i = v
              · subst hi'; simp [completeAssign, singleRestr, hρdv, hxna]
              · simp [completeAssign, singleRestr, emptyRestr, hi']
            rw [h2, hx]
          have hsat_same : ∀ a0 : Bool,
              isConstFun (restrictBool (G.restrict (singleRestr v a0)).eval ρ_d) (!isOr) ≠ true →
              ∃ x, restrictBool (G.restrict (singleRestr v a0)).eval ρ_d x = isOr := by
            intro a0 hcz
            by_contra hnone; push Not at hnone
            have hall : ∀ x, restrictBool (G.restrict (singleRestr v a0)).eval ρ_d x = !isOr := by
              intro x; have hx := hnone x
              cases hval : restrictBool (G.restrict (singleRestr v a0)).eval ρ_d x <;>
                cases isOr <;> simp_all
            exact hcz ((isConstFun_eq_true _ _).mpr hall)
          cases a with
          | nil => simp [liftSubtree, hρdv, CanonTree.follow] at hf
          | cons a0 a_rest =>
              cases a0
              · simp only [liftSubtree, hρdv, CanonTree.follow] at hf
                by_cases hcz : isConstFun (restrictBool
                    (G.restrict (singleRestr v false)).eval ρ_d) (!isOr) = true
                · simp only [hcz, ↓reduceIte, Option.map_eq_some_iff] at hf
                  obtain ⟨α', hα', rfl⟩ := hf
                  obtain ⟨b, β', a_h, a_t, α_t, ha, hb, hqa, had, hfol, hcd_β, hcd_δ, hdom,
                    hnd, hsub, hconst, hbits, hα', hcont, hdich⟩ :=
                    liftSubtree_follow_unpack isOr hi (Function.update ρ_prev v (some true)) ρ_d
                      (G.restrict (singleRestr v true)) (γ₀ ++ [(v, false)]) cont a_rest α'
                      (hprev_sub true) hhi (hsat_alt false hcz) hα'
                  exact liftSubtree_branch_star isOr v false true lo hi ρ_prev ρ_d G γ₀ cont
                    a_rest α' hvG hρpv hρdv b β' a_h a_t α_t ha hb hqa had hfol
                    hcd_β hcd_δ hdom hnd hsub hconst hbits hα' hcont
                    (fun _ => (isConstFun_eq_true _ _).mp hcz) (fun hc => by cases hc)
                · simp only [hcz, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hf
                  obtain ⟨α', hα', rfl⟩ := hf
                  obtain ⟨b, β', a_h, a_t, α_t, ha, hb, hqa, had, hfol, hcd_β, hcd_δ, hdom,
                    hnd, hsub, hconst, hbits, hα', hcont, hdich⟩ :=
                    liftSubtree_follow_unpack isOr lo (Function.update ρ_prev v (some false)) ρ_d
                      (G.restrict (singleRestr v false)) (γ₀ ++ [(v, false)]) cont a_rest α'
                      (hprev_sub false) hlo (hsat_same false hcz) hα'
                  exact liftSubtree_branch_star isOr v false false lo hi ρ_prev ρ_d G γ₀ cont
                    a_rest α' hvG hρpv hρdv b β' a_h a_t α_t ha hb hqa had hfol
                    hcd_β hcd_δ hdom hnd hsub hconst hbits hα' hcont
                    (fun hc => absurd rfl hc) (fun _ => hdich)
              · simp only [liftSubtree, hρdv, CanonTree.follow] at hf
                by_cases hcz : isConstFun (restrictBool
                    (G.restrict (singleRestr v true)).eval ρ_d) (!isOr) = true
                · simp only [hcz, ↓reduceIte, Option.map_eq_some_iff] at hf
                  obtain ⟨α', hα', rfl⟩ := hf
                  obtain ⟨b, β', a_h, a_t, α_t, ha, hb, hqa, had, hfol, hcd_β, hcd_δ, hdom,
                    hnd, hsub, hconst, hbits, hα', hcont, hdich⟩ :=
                    liftSubtree_follow_unpack isOr lo (Function.update ρ_prev v (some false)) ρ_d
                      (G.restrict (singleRestr v false)) (γ₀ ++ [(v, true)]) cont a_rest α'
                      (hprev_sub false) hlo (hsat_alt true hcz) hα'
                  exact liftSubtree_branch_star isOr v true false lo hi ρ_prev ρ_d G γ₀ cont
                    a_rest α' hvG hρpv hρdv b β' a_h a_t α_t ha hb hqa had hfol
                    hcd_β hcd_δ hdom hnd hsub hconst hbits hα' hcont
                    (fun _ => (isConstFun_eq_true _ _).mp hcz) (fun hc => by cases hc)
                · simp only [hcz, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at hf
                  obtain ⟨α', hα', rfl⟩ := hf
                  obtain ⟨b, β', a_h, a_t, α_t, ha, hb, hqa, had, hfol, hcd_β, hcd_δ, hdom,
                    hnd, hsub, hconst, hbits, hα', hcont, hdich⟩ :=
                    liftSubtree_follow_unpack isOr hi (Function.update ρ_prev v (some true)) ρ_d
                      (G.restrict (singleRestr v true)) (γ₀ ++ [(v, true)]) cont a_rest α'
                      (hprev_sub true) hhi (hsat_same true hcz) hα'
                  exact liftSubtree_branch_star isOr v true true lo hi ρ_prev ρ_d G γ₀ cont
                    a_rest α' hvG hρpv hρdv b β' a_h a_t α_t ha hb hqa had hfol
                    hcd_β hcd_δ hdom hnd hsub hconst hbits hα' hcont
                    (fun hc => absurd rfl hc) (fun _ => hdich)

/-- `ordConsistent` splits across list concatenation. -/
theorem ordConsistent_append {n : ℕ} (ρ : Restriction n) (α β : OrdRestr n) :
    ordConsistent ρ (α ++ β) ↔ ordConsistent ρ α ∧ ordConsistent ρ β := by
  simp only [ordConsistent, List.mem_append]
  constructor
  · intro h; exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩
  · rintro ⟨h1, h2⟩ p (hp | hp)
    · exact h1 p hp
    · exact h2 p hp

/-- Overwriting entries in `stars ρ_prev` preserves `ordConsistent ρ_d` when `stars ρ_d ⊆ stars ρ_prev`,
`ordConsistent ρ_d β`, and `b` records the `(stars ρ_prev)` bits of `β`. -/
theorem ordOverwrite_stars_consistent {n : ℕ} {ρ_prev ρ_d : Restriction n}
    (hsub : stars ρ_d ⊆ stars ρ_prev) :
    ∀ (β : OrdRestr n) (b q a : List Bool),
      ordConsistent ρ_d β →
      (ordFilter (stars ρ_prev) β).map Prod.snd = b →
      q = (ordFilter (stars ρ_prev) β).map (fun p => decide (p.1 ∈ stars ρ_d)) →
      ordConsistent ρ_d (ordOverwrite (stars ρ_prev) β (mergeBits b q a))
  | [], _, _, _, hcd, _, _ => hcd
  | (v, val) :: rest, b, q, a, hcd, hb, hq => by
      have hcd_r : ordConsistent ρ_d rest := fun p hp => hcd p (List.mem_cons_of_mem _ hp)
      by_cases hv1 : v ∈ stars ρ_prev
      · simp only [ordFilter, hv1, List.filter_cons, decide_true, ↓reduceIte,
          List.map_cons] at hb hq
        rw [← hb, hq]
        by_cases hv2 : v ∈ stars ρ_d
        · have hnone : ρ_d v = none := (Finset.mem_filter.mp hv2).2
          cases a with
          | nil =>
              simp only [hv2, decide_true, mergeBits, ordOverwrite, hv1, ↓reduceIte]
              intro p hp b' hρp
              rcases List.mem_cons.mp hp with rfl | hp'
              · rw [hnone] at hρp; cases hρp
              · exact ordOverwrite_stars_consistent hsub rest _ _ [] hcd_r rfl rfl p hp' b' hρp
          | cons a0 as' =>
              simp only [hv2, decide_true, mergeBits, ordOverwrite, hv1, ↓reduceIte]
              intro p hp b' hρp
              rcases List.mem_cons.mp hp with rfl | hp'
              · rw [hnone] at hρp; cases hρp
              · exact ordOverwrite_stars_consistent hsub rest _ _ as' hcd_r rfl rfl p hp' b' hρp
        · simp only [hv2, decide_false, mergeBits, ordOverwrite, hv1, ↓reduceIte]
          intro p hp b' hρp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hcd (v, val) (List.mem_cons_self ..) b' hρp
          · exact ordOverwrite_stars_consistent hsub rest _ _ a hcd_r rfl rfl p hp' b' hρp
      · have hfilt : ordFilter (stars ρ_prev) ((v, val) :: rest) =
            ordFilter (stars ρ_prev) rest := by simp [ordFilter, hv1]
        rw [hfilt] at hb hq
        simp only [ordOverwrite, hv1, ↓reduceIte]
        intro p hp b' hρp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hcd (v, val) (List.mem_cons_self ..) b' hρp
        · exact ordOverwrite_stars_consistent hsub rest b q a hcd_r hb hq p hp' b' hρp

/-- If `ordToRestr β v = some b`, then `(v, b) ∈ β`. -/
theorem mem_of_ordToRestr_eq_some {n : ℕ} :
    ∀ (β : OrdRestr n) (v : Fin n) (b : Bool), ordToRestr β v = some b → (v, b) ∈ β
  | [], _, _, h => by simp [ordToRestr, emptyRestr] at h
  | (w, a) :: rest, v, b, h => by
      simp only [ordToRestr] at h
      by_cases hw : v = w
      · subst hw; simp only [Function.update_self, Option.some.injEq] at h
        subst h; exact List.mem_cons_self ..
      · rw [Function.update_of_ne hw] at h
        exact List.mem_cons_of_mem _ (mem_of_ordToRestr_eq_some rest v b h)

/-- Helper: `mergeBits b q a` always has length `b.length`. -/
theorem length_mergeBits : ∀ (b q a : List Bool), (mergeBits b q a).length = b.length
  | [], _, _ => rfl
  | _ :: bs, [], a => by simp [mergeBits, length_mergeBits bs [] a]
  | _ :: bs, false :: qs, a => by simp [mergeBits, length_mergeBits bs qs a]
  | _ :: bs, true :: qs, [] => by simp [mergeBits, length_mergeBits bs qs []]
  | _ :: bs, true :: qs, _ :: as' => by simp [mergeBits, length_mergeBits bs qs as']

/-- Helper: `ordOverwrite S₂ (ordOverwrite S₁ α (mergeBits b q a)) c = ordOverwrite S₁ α (mergeBits b q c)`
for `S₂ ⊆ S₁`. -/
theorem ordOverwrite_stars_nested {n : ℕ} {S₁ S₂ : Finset (Fin n)} (hsub : S₂ ⊆ S₁)
    (α : OrdRestr n) (b q a c : List Bool)
    (hb : b.length = (ordFilter S₁ α).length)
    (hq : q = (ordFilter S₁ α).map (fun p => decide (p.1 ∈ S₂)))
    (ha : a.length = q.count true) (hc : c.length = q.count true) :
    ordOverwrite S₂ (ordOverwrite S₁ α (mergeBits b q a)) c =
      ordOverwrite S₁ α (mergeBits b q c) := by
  have hlen1 : (mergeBits b q a).length = (ordFilter S₁ α).length := by
    rw [length_mergeBits]; exact hb
  have hqlen : q.length = b.length := by rw [hq, List.length_map, hb]
  rw [ordOverwrite_nested hsub α (mergeBits b q a) q c hlen1 hq,
    mergeBits_mergeBits_idem b q a c hqlen ha hc]

/-- Helper: restricting `H` by `ρ_d`-consistent `δγ` preserves constant value `c` under `ρ_d`. -/
private theorem restrictBool_restrict_ord_const {n d : ℕ} {ρ : Restriction n} {δγ : OrdRestr n}
    {c : Bool} (hc : ordConsistent ρ δγ) (H : RegFormula n d)
    (hconst : ∀ x : Fin n → Bool, restrictBool H.eval ρ x = c) :
    ∀ x : Fin n → Bool, restrictBool (H.restrict (ordToRestr δγ)).eval ρ x = c := by
  intro x
  rw [restrictBool_restrict_ord hc H x, restrictBool, completeAssign_refineRestr]
  exact hconst (completeAssign (ordToRestr δγ) x)

/-- Helper: if `(G ↾ ρ_prev ∪ β) ≡ isOr` while `G ↾ ρ_d ≢ isOr`, then `β` queries at least
one `Stars(ρ_d)` variable (`1 ≤ a_head.length`). -/
private theorem liftSubtree_a_head_nonempty {n d : ℕ} {isOr : Bool}
    {ρ_prev ρ_d : Restriction n} {G : RegFormula n d} {β : OrdRestr n}
    (hprev_d : ∀ w ∈ G.supp, ∀ b, ρ_prev w = some b → ρ_d w = some b)
    (hcd_β : ordConsistent ρ_d β)
    (hconst : ∀ x : Fin n → Bool,
      restrictBool G.eval (refineRestr ρ_prev (ordToRestr β)) x = isOr)
    (hnot : ¬ ∀ x : Fin n → Bool, restrictBool G.eval ρ_d x = isOr) :
    1 ≤ (ordFilter (stars ρ_d) β).length := by
  by_contra hzero
  have hlen : (ordFilter (stars ρ_d) β).length = 0 := by omega
  have hfilt : ordFilter (stars ρ_d) β = [] := List.length_eq_zero_iff.mp hlen
  apply hnot
  intro x
  have h1 := hconst (completeAssign ρ_d x)
  rw [← h1]
  symm
  apply RegFormula.eval_eq_of_eq_on_supp G
  intro w hw
  cases hp : ρ_prev w with
  | some b =>
      have hdw := hprev_d w hw b hp
      simp [completeAssign, refineRestr, hp, hdw]
  | none =>
      cases hβ : ordToRestr β w with
      | none => simp [completeAssign, refineRestr, hp, hβ]
      | some b =>
          have hmem := mem_of_ordToRestr_eq_some β w b hβ
          have hw_not_star : w ∉ stars ρ_d := by
            intro hst
            have hm : (w, b) ∈ ordFilter (stars ρ_d) β := by
              simp [ordFilter, hmem, hst]
            rw [hfilt] at hm; cases hm
          cases hρw : ρ_d w with
          | none => exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hρw⟩) hw_not_star
          | some b' =>
              have hbb' : b = b' := hcd_β (w, b) hmem b' hρw
              simp [completeAssign, refineRestr, hp, hβ, hρw, hbb']

/-- If `(canonTree δs F).follow [] = some α` at depth `d + 1`, then `α = []`. -/
theorem canonTree_follow_nil {n d : ℕ} (δs : RestrChain n (d + 1)) :
    ∀ (F : RegFormula n (d + 1)) (α : OrdRestr n),
      (canonTree δs F).follow [] = some α → α = []
  | (isOr, cs), α, hf => by
      change (canonTree δs (RegFormula.gate isOr cs)).follow [] = some α at hf
      rw [canonTree_unfold_gate] at hf
      cases hfnz : firstNonZeroChild (chainCum δs) isOr cs with
      | none => simp [hfnz, CanonTree.follow] at hf; exact hf
      | some ℓ =>
          simp only [hfnz] at hf
          by_cases hct : isConstFun (restrictBool (cs.get ℓ).eval (chainCum δs)) isOr = true
          · simp only [hct, ↓reduceIte, CanonTree.follow, Option.some.injEq] at hf; exact hf.symm
          · simp only [hct, Bool.false_eq_true, ↓reduceIte] at hf
            have hspec := firstNonZeroChild_some_spec hfnz
            have hprev_valid := (rossman19_lemma20_canonTree_valid (Fin.init δs) (cs.get ℓ)).2
            have hprev_d : ∀ w ∈ (cs.get ℓ).supp, ∀ b,
                chainCum (Fin.init δs) w = some b → chainCum δs w = some b :=
              fun w _ b hp => by simp only [chainCum, refineRestr, hp]
            obtain ⟨_, β, a_h, _, _, ha, _, _, _, _, hcd_β, _, _, _, _, hconst, _, _, _, _⟩ :=
              liftSubtree_follow_unpack isOr (canonTree (Fin.init δs) (cs.get ℓ))
                (chainCum (Fin.init δs)) (chainCum δs) (cs.get ℓ) []
                (fun γ => canonTree δs ((RegFormula.gate isOr cs).restrict (ordToRestr γ)))
                [] α hprev_d hprev_valid hspec.2 hf
            have hne : ¬ ∀ x, restrictBool (cs.get ℓ).eval (chainCum δs) x = isOr :=
              fun hall => hct ((isConstFun_eq_true _ _).mpr hall)
            have hpos := liftSubtree_a_head_nonempty hprev_d hcd_β hconst hne
            have hlen := congrArg List.length ha
            simp at hlen
            omega

/-- Helper: `CanonTree.Valid` yields `ordConsistent ρ`, `ordDom β ⊆ F.supp`, and exact
`(ordFilter (stars ρ) β).map Prod.snd = b` along any followed path `b`. -/
theorem CanonTree.Valid.follow_props {n d : ℕ} :
    ∀ {τ : CanonTree n} {ρ : Restriction n} {F : RegFormula n d} {b : List Bool} {β : OrdRestr n},
      τ.Valid ρ F → τ.follow b = some β →
      ordConsistent ρ β ∧ ordDom β ⊆ F.supp ∧ (ordFilter (stars ρ) β).map Prod.snd = b
  | .leaf, _, _, [], _, _, hf => by
      simp only [CanonTree.follow, Option.some.injEq] at hf
      subst hf
      exact ⟨fun _ h => absurd h List.not_mem_nil, Finset.empty_subset _, rfl⟩
  | .leaf, _, _, _ :: _, _, _, hf => by simp [CanonTree.follow] at hf
  | .fix v val next, ρ, F, b, β, ⟨hv, hρv, hnext⟩, hf => by
      simp only [CanonTree.follow, Option.map_eq_some_iff] at hf
      obtain ⟨β', hβ', rfl⟩ := hf
      obtain ⟨hcd, hdom, hbits⟩ := CanonTree.Valid.follow_props hnext hβ'
      have hvn : v ∉ stars ρ := by simp [stars, hρv]
      refine ⟨?_, ?_, ?_⟩
      · intro p hp b' hρp
        rcases List.mem_cons.mp hp with rfl | hp'
        · rw [hρv] at hρp; exact Option.some.inj hρp
        · exact hcd p hp' b' hρp
      · intro w hw
        simp only [ordDom, List.map_cons, List.toFinset_cons, Finset.mem_insert] at hw
        rcases hw with rfl | hw'
        · exact hv
        · exact (Finset.mem_sdiff.mp (RegFormula.supp_restrict (singleRestr v val) F ▸ hdom hw')).1
      · simpa [ordFilter, hvn] using hbits
  | .branch v lo hi, ρ, F, [], _, _, hf => by simp [CanonTree.follow] at hf
  | .branch v lo hi, ρ, F, b0 :: rest, β, ⟨hv, hρv, hlo, hhi⟩, hf => by
      have hvs : v ∈ stars ρ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hρv⟩
      have hbody : ∀ val : Bool,
          (if val then hi else lo).Valid (Function.update ρ v (some val))
            (F.restrict (singleRestr v val)) →
          ∀ β' : OrdRestr n, (if val then hi else lo).follow rest = some β' →
          ordConsistent ρ ((v, val) :: β') ∧ ordDom ((v, val) :: β') ⊆ F.supp ∧
            (ordFilter (stars ρ) ((v, val) :: β')).map Prod.snd = val :: rest := by
        intro val hval β' hfol'
        obtain ⟨hcd, hdom, hbits⟩ := CanonTree.Valid.follow_props hval hfol'
        have hv_not : v ∉ ordDom β' := by
          intro hm; have h1 := hdom hm
          rw [RegFormula.supp_restrict, restrDom_singleRestr, Finset.mem_sdiff,
            Finset.mem_singleton] at h1
          exact h1.2 rfl
        have hfilt_eq : ordFilter (stars (Function.update ρ v (some val))) β' =
            ordFilter (stars ρ) β' := by
          unfold ordFilter; apply List.filter_congr; intro p hp
          have hne : p.1 ≠ v :=
            fun he => hv_not (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, he⟩))
          simp [stars, Function.update_of_ne hne]
        refine ⟨?_, ?_, ?_⟩
        · intro p hp b' hρp
          rcases List.mem_cons.mp hp with rfl | hp'
          · rw [hρv] at hρp; cases hρp
          · have hne : p.1 ≠ v :=
              fun he => hv_not (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp', he⟩))
            exact hcd p hp' b' (by simpa [Function.update_of_ne hne] using hρp)
        · intro w hw
          simp only [ordDom, List.map_cons, List.toFinset_cons, Finset.mem_insert] at hw
          rcases hw with rfl | hw'
          · exact hv
          · exact (Finset.mem_sdiff.mp (RegFormula.supp_restrict (singleRestr v val) F ▸ hdom hw')).1
        · simp only [ordFilter, List.filter_cons, hvs, decide_true, ↓reduceIte, List.map_cons,
            List.cons.injEq, true_and]
          change (ordFilter (stars ρ) β').map Prod.snd = rest
          rw [← hfilt_eq]; exact hbits
      cases b0 <;> simp only [CanonTree.follow, Option.map_eq_some_iff] at hf
      · obtain ⟨β', hβ', rfl⟩ := hf; exact hbody false hlo β' hβ'
      · obtain ⟨β', hβ', rfl⟩ := hf; exact hbody true hhi β' hβ'

/-- One unpacked child step inside a gate stage of `T_{ρ₁..ρ_{d+1}}(F)`. -/
private structure GateStep (n m : ℕ) where
  idx : Fin m
  aSub : List Bool
  bSub : List Bool
  qSub : List Bool
  βSub : OrdRestr n
  δγSub : OrdRestr n

/-- Recursive invariant for unpacked child steps within a gate `(isOr, cs)`. -/
private def ValidGateSteps {n d : ℕ} (δs : RestrChain n (d + 1)) (isOr : Bool)
    (cs : List (RegFormula n d)) :
    OrdRestr n → List (GateStep n cs.length) → Prop
  | _, [] => True
  | γ, st :: rest =>
      let G := (cs.get st.idx).restrict (ordToRestr γ)
      1 ≤ st.aSub.length ∧
      (∀ j : Fin cs.length, j.val < st.idx.val →
        ∀ x, restrictBool ((cs.get j).restrict (ordToRestr γ)).eval (chainCum δs) x = !isOr) ∧
      (¬ ∀ x, restrictBool G.eval (chainCum δs) x = !isOr) ∧
      (canonTree (Fin.init δs) G).follow st.bSub = some st.βSub ∧
      ordConsistent (chainCum δs) st.βSub ∧
      ordConsistent (chainCum δs) st.δγSub ∧
      (st.βSub.map Prod.fst).Nodup ∧
      ordDom st.βSub ⊆ G.supp ∧
      (∀ x, restrictBool G.eval (refineRestr (chainCum (Fin.init δs)) (ordToRestr st.βSub)) x = isOr) ∧
      (ordFilter (stars (chainCum (Fin.init δs))) st.βSub).map Prod.snd = st.bSub ∧
      st.qSub = (ordFilter (stars (chainCum (Fin.init δs))) st.βSub).map
        (fun p => decide (p.1 ∈ stars (chainCum δs))) ∧
      st.aSub.length = st.qSub.count true ∧
      st.δγSub = ordOverwrite (stars (chainCum (Fin.init δs))) st.βSub
        (mergeBits st.bSub st.qSub st.aSub) ∧
      ValidGateSteps δs isOr cs (γ ++ st.δγSub) rest

/-- Helper: fuel-bounded recursive unpacking of a single gate `(isOr, cs)`. -/
private theorem gate_follow_unpack_aux {n d : ℕ} (δs : RestrChain n (d + 1)) (isOr : Bool)
    (cs : List (RegFormula n d)) :
    ∀ (remFuel : ℕ) (γ_init : OrdRestr n) (minIdx : ℕ) (a : List Bool) (α : OrdRestr n),
      cs.length - minIdx ≤ remFuel →
      ordConsistent (chainCum δs) γ_init →
      (∀ j : Fin cs.length, j.val < minIdx →
        ∀ x, restrictBool ((cs.get j).restrict (ordToRestr γ_init)).eval (chainCum δs) x = !isOr) →
      1 ≤ a.length →
      (canonTree δs (RegFormula.gate isOr (cs.map (·.restrict (ordToRestr γ_init))))).follow a = some α →
      ∃ gs : List (GateStep n cs.length),
        gs ≠ [] ∧
        a = (gs.map (·.aSub)).flatten ∧
        α = (gs.map (·.δγSub)).flatten ∧
        ValidGateSteps δs isOr cs γ_init gs
  | 0, γ_init, minIdx, a, α, hrem, _, hbefore, hpos, hf => by
      have hmin : cs.length ≤ minIdx := by omega
      rw [canonTree_unfold_gate] at hf
      cases hfnz : firstNonZeroChild (chainCum δs) isOr (cs.map (·.restrict (ordToRestr γ_init))) with
      | none =>
          cases a with
          | nil => simp at hpos
          | cons _ _ => simp [hfnz, CanonTree.follow] at hf
      | some ℓm =>
          exfalso
          have hspec := firstNonZeroChild_some_spec hfnz
          let ℓ : Fin cs.length := ⟨ℓm.val, by simpa using ℓm.isLt⟩
          have heq : (cs.map (·.restrict (ordToRestr γ_init))).get ℓm =
              (cs.get ℓ).restrict (ordToRestr γ_init) := by simp [ℓ]
          rw [heq] at hspec
          obtain ⟨x, hx⟩ := hspec.2
          rw [hbefore ℓ (lt_of_lt_of_le ℓ.isLt hmin) x] at hx
          cases isOr <;> simp at hx
  | remFuel + 1, γ_init, minIdx, a, α, hrem, hcd_init, hbefore, hpos, hf => by
      rw [canonTree_unfold_gate] at hf
      cases hfnz : firstNonZeroChild (chainCum δs) isOr (cs.map (·.restrict (ordToRestr γ_init))) with
      | none =>
          cases a with
          | nil => simp at hpos
          | cons _ _ => simp [hfnz, CanonTree.follow] at hf
      | some ℓm =>
          simp only [hfnz] at hf
          by_cases hct : isConstFun (restrictBool
              ((cs.map (fun c : RegFormula n d => c.restrict (ordToRestr γ_init))).get ℓm).eval
              (chainCum δs)) isOr = true
          · cases a with
            | nil => simp at hpos
            | cons _ _ => simp only [hct, ↓reduceIte, CanonTree.follow] at hf; cases hf
          · simp only [hct, Bool.false_eq_true, ↓reduceIte] at hf
            let ℓ : Fin cs.length := ⟨ℓm.val, by simpa using ℓm.isLt⟩
            have hget_eq : (cs.map (·.restrict (ordToRestr γ_init))).get ℓm =
                (cs.get ℓ).restrict (ordToRestr γ_init) := by simp [ℓ]
            have hspec := firstNonZeroChild_some_spec hfnz
            have hmin_le : minIdx ≤ ℓ.val := by
              by_contra hlt
              obtain ⟨x, hx⟩ := hspec.2
              rw [hget_eq, hbefore ℓ (Nat.lt_of_not_le hlt) x] at hx
              cases isOr <;> simp at hx
            have hbefore_ℓ : ∀ j : Fin cs.length, j.val < ℓ.val →
                ∀ x, restrictBool ((cs.get j).restrict (ordToRestr γ_init)).eval
                  (chainCum δs) x = !isOr := by
              intro j hjl x
              have hj := hspec.1 ⟨j.val, by simp⟩ hjl x
              simp only [List.get_eq_getElem, List.getElem_map] at hj
              exact hj
            have hne_fals : ¬ ∀ x, restrictBool ((cs.get ℓ).restrict
                (ordToRestr γ_init)).eval (chainCum δs) x = !isOr := by
              intro hall
              obtain ⟨x, hx⟩ := hspec.2
              rw [hget_eq, hall x] at hx
              cases isOr <;> simp at hx
            have hne_const : ¬ ∀ x, restrictBool ((cs.get ℓ).restrict
                (ordToRestr γ_init)).eval (chainCum δs) x = isOr := by
              intro hall
              apply hct; rw [hget_eq]; exact (isConstFun_eq_true _ _).mpr hall
            let G := (cs.get ℓ).restrict (ordToRestr γ_init)
            have hprev_valid := (rossman19_lemma20_canonTree_valid (Fin.init δs) G).2
            have hprev_d : ∀ w ∈ G.supp, ∀ b,
                chainCum (Fin.init δs) w = some b → chainCum δs w = some b :=
              fun w _ b hp => by simp only [chainCum, refineRestr, hp]
            rw [hget_eq] at hf
            have hGex : ∃ x, restrictBool G.eval (chainCum δs) x = isOr := by
              simpa only [G, ← hget_eq] using hspec.2
            obtain ⟨b, β, a_h, a_t, α_t, ha, hb, hqa, had, hfol, hcd_β, hcd_δ, hdom, hnd, hsub,
              hconst, hbits, hα, hcont, hdich⟩ :=
              liftSubtree_follow_unpack isOr (canonTree (Fin.init δs) G)
                (chainCum (Fin.init δs)) (chainCum δs) G []
                (fun γ => canonTree δs ((RegFormula.gate isOr
                  (cs.map (·.restrict (ordToRestr γ_init)))).restrict (ordToRestr γ)))
                a α hprev_d hprev_valid hGex hf
            have ha_h_pos : 1 ≤ a_h.length := by
              have := liftSubtree_a_head_nonempty hprev_d hcd_β hconst hne_const
              omega
            have hnd_β : (β.map Prod.fst).Nodup := by
              rw [← ordOverwrite_map_fst (stars (chainCum (Fin.init δs))) β _]
              exact hnd
            have hdom_β : ordDom β ⊆ G.supp := by rw [← hdom]; exact hsub
            have hfbits := (CanonTree.Valid.follow_props hprev_valid hfol).2.2
            let δγ := ordOverwrite (stars (chainCum (Fin.init δs))) β
              (mergeBits b ((ordFilter (stars (chainCum (Fin.init δs))) β).map
                (fun p => decide (p.1 ∈ stars (chainCum δs)))) a_h)
            let st0 : GateStep n cs.length :=
              ⟨ℓ, a_h, b, (ordFilter (stars (chainCum (Fin.init δs))) β).map
                (fun p => decide (p.1 ∈ stars (chainCum δs))), β, δγ⟩
            have hcont_eq :
                (canonTree δs (RegFormula.gate isOr
                  (cs.map (·.restrict (ordToRestr (γ_init ++ δγ)))))).follow a_t = some α_t := by
              have hme :
                  (RegFormula.gate isOr (cs.map (·.restrict (ordToRestr γ_init)))).restrict
                    (ordToRestr δγ) =
                  RegFormula.gate isOr (cs.map (·.restrict (ordToRestr (γ_init ++ δγ)))) := by
                simp only [RegFormula.gate, RegFormula.restrict, List.map_map]
                congr 1; apply List.map_congr_left; intro c _
                simp only [Function.comp_apply, RegFormula.restrict_restrict, ordToRestr_append]
              rw [← hme]; simpa using hcont
            cases ha_t : a_t with
            | nil =>
                have hα_t : α_t = [] :=
                  canonTree_follow_nil δs _ α_t (by rw [← ha_t]; exact hcont_eq)
                refine ⟨[st0], by simp, ?_, ?_, ?_⟩
                · simp [st0, ha, ha_t]
                · simp [st0, δγ, hα, hα_t]
                · refine ⟨ha_h_pos, hbefore_ℓ, hne_fals, hfol, hcd_β, hcd_δ, hnd_β, hdom_β,
                    hconst, hfbits, rfl, hqa, rfl, trivial⟩
            | cons bt rt =>
                have hpos_t : 1 ≤ a_t.length := by simp [ha_t]
                have hres_eq : ∀ c : RegFormula n d,
                    c.restrict (ordToRestr (γ_init ++ δγ)) =
                    (c.restrict (ordToRestr γ_init)).restrict (ordToRestr δγ) := fun c => by
                  rw [RegFormula.restrict_restrict, ordToRestr_append]
                have hfals_ℓ : ∀ x, restrictBool ((cs.get ℓ).restrict
                    (ordToRestr (γ_init ++ δγ))).eval (chainCum δs) x = !isOr := by
                  rcases hdich with h1 | h1
                  · intro x; rw [hres_eq]; exact h1 x
                  · exfalso
                    have hbefore_new : ∀ j : Fin cs.length, j.val < ℓ.val →
                        ∀ x, restrictBool ((cs.get j).restrict
                          (ordToRestr (γ_init ++ δγ))).eval (chainCum δs) x = !isOr := by
                      intro j hjl x; rw [hres_eq]
                      exact restrictBool_restrict_ord_const hcd_δ _ (hbefore_ℓ j hjl) x
                    rw [canonTree_unfold_gate] at hcont_eq
                    cases hfnz2 : firstNonZeroChild (chainCum δs) isOr
                        (cs.map (·.restrict (ordToRestr (γ_init ++ δγ)))) with
                    | none => simp [hfnz2, CanonTree.follow, ha_t] at hcont_eq
                    | some ℓm2 =>
                        have hspec2 := firstNonZeroChild_some_spec hfnz2
                        have hne_lt : ¬ (ℓm2.val < ℓ.val) := by
                          intro hlt
                          obtain ⟨x, hx⟩ := hspec2.2
                          have h1x := hbefore_new ⟨ℓm2.val, by
                            have hl := ℓm2.isLt; simp only [List.length_map] at hl; exact hl⟩ hlt x
                          simp only [List.get_eq_getElem] at h1x
                          simp only [List.get_eq_getElem, List.getElem_map] at hx
                          rw [h1x] at hx; cases isOr <;> simp at hx
                        have hne_gt : ¬ (ℓ.val < ℓm2.val) := by
                          intro hlt
                          have hm1 := hspec2.1 ⟨ℓ.val, by simp⟩ hlt (fun _ => false)
                          simp only [List.get_eq_getElem, List.getElem_map] at hm1
                          have h1ℓ : restrictBool ((cs[ℓ.val]'ℓ.isLt).restrict
                              (ordToRestr (γ_init ++ δγ))).eval (chainCum δs) (fun _ => false) = isOr := by
                            rw [show (cs[ℓ.val]'ℓ.isLt).restrict (ordToRestr (γ_init ++ δγ)) =
                                ((cs.get ℓ).restrict (ordToRestr γ_init)).restrict (ordToRestr δγ)
                                from hres_eq _]
                            exact h1 _
                          rw [h1ℓ] at hm1; cases isOr <;> simp at hm1
                        have hℓeq : ℓm2.val = ℓ.val := by omega
                        have hct2 : isConstFun (restrictBool ((cs.map (fun c : RegFormula n d =>
                            c.restrict (ordToRestr (γ_init ++ δγ)))).get ℓm2).eval (chainCum δs))
                            isOr = true := by
                          apply (isConstFun_eq_true _ _).mpr; intro x
                          simp only [List.get_eq_getElem, List.getElem_map, hℓeq]
                          rw [show (cs[ℓ.val]'ℓ.isLt).restrict (ordToRestr (γ_init ++ δγ)) =
                              ((cs.get ℓ).restrict (ordToRestr γ_init)).restrict (ordToRestr δγ)
                              from hres_eq _]
                          exact h1 x
                        simp only [hfnz2, hct2, ↓reduceIte, CanonTree.follow, ha_t] at hcont_eq
                        cases hcont_eq
                have hcd_new : ordConsistent (chainCum δs) (γ_init ++ δγ) :=
                  (ordConsistent_append _ _ _).mpr ⟨hcd_init, hcd_δ⟩
                have hbefore_new : ∀ j : Fin cs.length, j.val < ℓ.val + 1 →
                    ∀ x, restrictBool ((cs.get j).restrict
                      (ordToRestr (γ_init ++ δγ))).eval (chainCum δs) x = !isOr := by
                  intro j hj x
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
                  · rw [hres_eq]
                    exact restrictBool_restrict_ord_const hcd_δ _ (hbefore_ℓ j hlt) x
                  · have hjℓ : j = ℓ := Fin.ext heq; subst hjℓ; exact hfals_ℓ x
                obtain ⟨rest, hr_ne, hra, hrα, hrval⟩ :=
                  gate_follow_unpack_aux δs isOr cs remFuel (γ_init ++ δγ) (ℓ.val + 1)
                    a_t α_t (by omega) hcd_new hbefore_new hpos_t hcont_eq
                refine ⟨st0 :: rest, by simp, ?_, ?_, ?_⟩
                · simp [st0, ha, hra]
                · simp [st0, δγ, hα, hrα]
                · exact ⟨ha_h_pos, hbefore_ℓ, hne_fals, hfol, hcd_β, hcd_δ, hnd_β, hdom_β,
                    hconst, hfbits, rfl, hqa, rfl, hrval⟩

/-- One flattened sub-slot descriptor generated statically from `(steps, part)` before choosing
child indices `~ℓ`, star counts `~t`, bits `~b`, or selectors `~q`. -/
structure FlatSlot (n d : ℕ) where
  isOr : Bool
  cs : List (RegFormula n d)
  sSub : ℕ
  aSub : List Bool
  effPrefix : List Bool

/-- Unpacked per-slot choice `(idx, t, b, q)` for Proposition 27. -/
structure FlatChoice where
  idx : ℕ
  t : ℕ
  b : List Bool
  q : List Bool
  deriving DecidableEq, Repr

/-- Finite set of all stage-wise positive integer partitions `(r_h, s_{h,1}, ..., s_{h,r_h})`
of the `branchBits` lengths of `steps`. -/
def allStagePartitions {n d : ℕ} : List (SerialStep n (d + 1)) → Finset (List (List ℕ))
  | [] => {[]}
  | st :: rest =>
      (compositions st.branchBits.length).biUnion fun sList =>
        (allStagePartitions rest).image (sList :: ·)

/-- Cardinality of `allStagePartitions steps` is at most `2 ^ s` where `s = ∑ st.branchBits.length`. -/
theorem card_allStagePartitions_le {n d : ℕ} :
    ∀ steps : List (SerialStep n (d + 1)),
      (allStagePartitions steps).card ≤ 2 ^ (steps.map (·.branchBits.length)).sum
  | [] => by simp [allStagePartitions]
  | st :: rest => by
      simp only [allStagePartitions, List.map_cons, List.sum_cons, pow_add]
      refine Finset.card_biUnion_le.trans ?_
      have h1 :
          ∑ u ∈ compositions st.branchBits.length, ((allStagePartitions rest).image (u :: ·)).card ≤
            ∑ _u ∈ compositions st.branchBits.length, (allStagePartitions rest).card :=
        Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      refine h1.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul (card_compositions_le st.branchBits.length)
        (card_allStagePartitions_le rest)

/-- Split one `SerialStep` stage along composition `sList` into static `FlatSlot` descriptors. -/
def splitStageSlots {n d : ℕ} (isOr : Bool) (cs : List (RegFormula n d)) :
    List ℕ → List Bool → List Bool → List (FlatSlot n d)
  | [], _, _ => []
  | s0 :: sr, remBits, effPref =>
      ⟨isOr, cs, s0, remBits.take s0, effPref⟩ ::
        splitStageSlots isOr cs sr (remBits.drop s0) (effPref ++ remBits.take s0)

/-- Concatenate `splitStageSlots` across all `(steps, part)` pairs. -/
def buildFlatSlots {n d : ℕ} :
    List (SerialStep n (d + 1)) → List (List ℕ) → List (FlatSlot n d)
  | [], _ => []
  | _, [] => []
  | st :: sRest, sList :: pRest =>
      splitStageSlots st.formula.1 st.formula.2 sList st.branchBits st.prefixBits ++
        buildFlatSlots sRest pRest

/-- Helper: slot invariants for `splitStageSlots`. -/
private theorem splitStageSlots_props {n d : ℕ} (isOr : Bool) (cs : List (RegFormula n d)) :
    ∀ (sList : List ℕ) (remBits effPref : List Bool),
      (∀ x ∈ sList, 1 ≤ x) → sList.sum = remBits.length →
      (∀ sl ∈ splitStageSlots isOr cs sList remBits effPref,
        1 ≤ sl.sSub ∧ sl.aSub.length = sl.sSub ∧ sl.cs = cs) ∧
      ((splitStageSlots isOr cs sList remBits effPref).map (·.sSub)).sum = sList.sum
  | [], _, _, _, _ => by simp [splitStageSlots]
  | s0 :: sr, remBits, effPref, hpos, hsum => by
      have hs0 : 1 ≤ s0 := hpos s0 List.mem_cons_self
      have hsle : s0 ≤ remBits.length := by simp only [List.sum_cons] at hsum; omega
      have hdrop : sr.sum = (remBits.drop s0).length := by
        simp only [List.sum_cons] at hsum; simp [List.length_drop]; omega
      obtain ⟨ihm, ihs⟩ :=
        splitStageSlots_props isOr cs sr (remBits.drop s0) (effPref ++ remBits.take s0)
          (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) hdrop
      refine ⟨fun sl hsl => ?_, ?_⟩
      · simp only [splitStageSlots, List.mem_cons] at hsl
        rcases hsl with rfl | hsl'
        · exact ⟨hs0, List.length_take_of_le hsle, rfl⟩
        · exact ihm sl hsl'
      · simp only [splitStageSlots, List.map_cons, List.sum_cons, ihs]

/-- Exact slot-property invariant for `buildFlatSlots`. -/
theorem buildFlatSlots_props {n d : ℕ} {m : ℕ} :
    ∀ (steps : List (SerialStep n (d + 1))) (part : List (List ℕ)) (acc : ℕ),
      part ∈ allStagePartitions steps →
      SerialStepsValid (d + 1) steps acc →
      (∀ st ∈ steps, st.formula.2.length ≤ m) →
      (steps ≠ [] → 1 ≤ (buildFlatSlots steps part).length) ∧
      ((buildFlatSlots steps part).map (·.sSub)).sum = (steps.map (·.branchBits.length)).sum ∧
      (∀ sl ∈ buildFlatSlots steps part,
        1 ≤ sl.sSub ∧ sl.aSub.length = sl.sSub ∧ sl.cs.length ≤ m)
  | [], part, _, hp, _, _ => by
      simp only [allStagePartitions, Finset.mem_singleton] at hp
      subst hp; simp [buildFlatSlots]
  | st :: sRest, part, acc, hp, ⟨hbp, hpref, hvalr⟩, hm => by
      simp only [allStagePartitions, Finset.mem_biUnion, Finset.mem_image] at hp
      obtain ⟨sList, hsList, partR, hpartR, rfl⟩ := hp
      obtain ⟨hpos, hsum⟩ := mem_compositions_spec st.branchBits.length sList hsList
      obtain ⟨ih_ne, ih_sum, ih_sl⟩ :=
        buildFlatSlots_props sRest partR (acc + st.branchBits.length) hpartR hvalr
          (fun x hx => hm x (List.mem_cons_of_mem _ hx))
      obtain ⟨hsp, hssum⟩ :=
        splitStageSlots_props st.formula.1 st.formula.2 sList st.branchBits st.prefixBits hpos hsum
      have hsL_ne : sList ≠ [] := by intro he; rw [he] at hsum; simp at hsum; omega
      have hsp_ne : 1 ≤ (splitStageSlots st.formula.1 st.formula.2 sList
          st.branchBits st.prefixBits).length := by
        cases sList with
        | nil => exact absurd rfl hsL_ne
        | cons _ _ => simp [splitStageSlots]
      refine ⟨fun _ => ?_, ?_, fun sl hsl => ?_⟩
      · simp only [buildFlatSlots, List.length_append]; omega
      · simp only [buildFlatSlots, List.map_append, List.sum_append, hssum, ih_sum, hsum]
        rfl
      · simp only [buildFlatSlots, List.mem_append] at hsl
        rcases hsl with h1 | h2
        · obtain ⟨ha, hb, hc⟩ := hsp sl h1
          exact ⟨ha, hb, hc.symm ▸ hm st List.mem_cons_self⟩
        · exact ih_sl sl h2

/-- Flattened canonical-tree matching predicate `(i)–(v)` (Lemma 26 / Proposition 27) over
static slot sequence `slots` and choice sequence `choices`. -/
def FlatMatchRestr {n d : ℕ} (δs : RestrChain n (d + 1)) :
    OrdRestr n → List Bool → List Bool → List (FlatSlot n d) → List FlatChoice → Prop
  | _, _, _, [], [] => True
  | βAcc, bAcc, qAcc, sl :: sRest, ch :: cRest =>
      ∃ (hl : ch.idx < sl.cs.length) (β : OrdRestr n),
        let γ := ordOverwrite (stars (chainCum (Fin.init δs))) βAcc
          (mergeBits bAcc qAcc sl.effPrefix)
        let G := (sl.cs[ch.idx]'hl).restrict (ordToRestr γ)
        (∀ j : Fin sl.cs.length, j.val < ch.idx →
          ∀ x, restrictBool ((sl.cs[j.val]'(j.isLt)).restrict (ordToRestr γ)).eval
            (chainCum δs) x = !sl.isOr) ∧
        (¬ ∀ x, restrictBool G.eval (chainCum δs) x = !sl.isOr) ∧
        (canonTree (Fin.init δs) G).follow ch.b = some β ∧
        ordConsistent (chainCum δs) β ∧
        (β.map Prod.fst).Nodup ∧
        ordDom β ⊆ G.supp ∧
        (∀ x, restrictBool G.eval (refineRestr (chainCum (Fin.init δs)) (ordToRestr β)) x = sl.isOr) ∧
        ch.t = (ordFilter (stars (chainCum (Fin.init δs))) β).length ∧
        1 ≤ ch.t ∧ ch.t ≤ n ∧
        ch.b ∈ boolLists ch.t ∧
        ch.q = (ordFilter (stars (chainCum (Fin.init δs))) β).map
          (fun p => decide (p.1 ∈ stars (chainCum δs))) ∧
        ch.q ∈ boolListsCard ch.t sl.sSub ∧
        FlatMatchRestr δs (βAcc ++ β) (bAcc ++ ch.b) (qAcc ++ ch.q) sRest cRest
  | _, _, _, _, _ => False

/-- Helper: accumulated stage invariants for `ValidGateSteps`. -/
private theorem validGateSteps_accum_props {n d : ℕ} (δs : RestrChain n (d + 1))
    (isOr : Bool) (cs : List (RegFormula n d)) :
    ∀ (gs : List (GateStep n cs.length)) (βPrev : OrdRestr n) (bPrev qPrev eff0 : List Bool),
      bPrev.length = (ordFilter (stars (chainCum (Fin.init δs))) βPrev).length →
      qPrev = (ordFilter (stars (chainCum (Fin.init δs))) βPrev).map
        (fun p => decide (p.1 ∈ stars (chainCum δs))) →
      eff0.length = qPrev.count true →
      ValidGateSteps δs isOr cs
        (ordOverwrite (stars (chainCum (Fin.init δs))) βPrev (mergeBits bPrev qPrev eff0)) gs →
      ordConsistent (chainCum δs) (gs.map (·.βSub)).flatten ∧
      ((ordFilter (stars (chainCum (Fin.init δs))) (gs.map (·.βSub)).flatten).map Prod.snd =
        (gs.map (·.bSub)).flatten) ∧
      ((gs.map (·.qSub)).flatten =
        (ordFilter (stars (chainCum (Fin.init δs))) (gs.map (·.βSub)).flatten).map
          (fun p => decide (p.1 ∈ stars (chainCum δs)))) ∧
      ((gs.map (·.aSub)).flatten.length = (gs.map (·.qSub)).flatten.count true) ∧
      ((gs.map (·.δγSub)).flatten =
        ordOverwrite (stars (chainCum (Fin.init δs))) (gs.map (·.βSub)).flatten
          (mergeBits (gs.map (·.bSub)).flatten (gs.map (·.qSub)).flatten
            (gs.map (·.aSub)).flatten))
  | [], _, _, _, _, _, _, _, _ => by
      refine ⟨fun _ h => absurd h List.not_mem_nil, ?_⟩
      simp [ordFilter, ordOverwrite]
  | st :: rest, βPrev, bPrev, qPrev, eff0, hbP, hqP, heffP, hval => by
      obtain ⟨_, _, _, _, hcd_β, _, _, _, _, hfbits, hq_eq, ha_len, hδγ_eq, hrval⟩ := hval
      have hb_len : st.bSub.length = (ordFilter (stars (chainCum (Fin.init δs))) st.βSub).length := by
        rw [← hfbits, List.length_map]
      have hb_next : (bPrev ++ st.bSub).length =
          (ordFilter (stars (chainCum (Fin.init δs))) (βPrev ++ st.βSub)).length := by
        simp [ordFilter, List.filter_append, hbP, hb_len]
      have hq_next : qPrev ++ st.qSub =
          (ordFilter (stars (chainCum (Fin.init δs))) (βPrev ++ st.βSub)).map
            (fun p => decide (p.1 ∈ stars (chainCum δs))) := by
        simp [ordFilter, List.filter_append, hqP, hq_eq]
      have heff_next : (eff0 ++ st.aSub).length = (qPrev ++ st.qSub).count true := by
        rw [List.length_append, List.count_append, heffP, ha_len]
      have hγ_next :
          ordOverwrite (stars (chainCum (Fin.init δs))) βPrev (mergeBits bPrev qPrev eff0) ++ st.δγSub =
          ordOverwrite (stars (chainCum (Fin.init δs))) (βPrev ++ st.βSub)
            (mergeBits (bPrev ++ st.bSub) (qPrev ++ st.qSub) (eff0 ++ st.aSub)) := by
        have hlen1 : (mergeBits bPrev qPrev eff0).length =
            (ordFilter (stars (chainCum (Fin.init δs))) βPrev).length := by
          rw [length_mergeBits]; exact hbP
        have hqlen : qPrev.length = bPrev.length := by rw [hqP, List.length_map, hbP]
        rw [hδγ_eq, ← ordOverwrite_append (stars (chainCum (Fin.init δs))) βPrev st.βSub _ _ hlen1,
          mergeBits_append bPrev st.bSub qPrev st.qSub eff0 st.aSub hqlen heffP]
      rw [hγ_next] at hrval
      obtain ⟨ih_cd, ih_b, ih_q, ih_a, ih_δ⟩ :=
        validGateSteps_accum_props δs isOr cs rest (βPrev ++ st.βSub) (bPrev ++ st.bSub)
          (qPrev ++ st.qSub) (eff0 ++ st.aSub) hb_next hq_next heff_next hrval
      refine ⟨(ordConsistent_append _ _ _).mpr ⟨hcd_β, ih_cd⟩, ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.flatten_cons, ordFilter, List.filter_append, List.map_append]
        rw [show (List.filter (fun p => decide (p.1 ∈ stars (chainCum (Fin.init δs)))) st.βSub).map Prod.snd =
            st.bSub from hfbits]
        rw [show (List.filter (fun p => decide (p.1 ∈ stars (chainCum (Fin.init δs))))
            (rest.map (·.βSub)).flatten).map Prod.snd = (rest.map (·.bSub)).flatten from ih_b]
      · simp only [List.map_cons, List.flatten_cons, ordFilter, List.filter_append, List.map_append]
        have hq1 : List.map (fun p => decide (p.1 ∈ stars (chainCum δs)))
            (List.filter (fun p => decide (p.1 ∈ stars (chainCum (Fin.init δs)))) st.βSub) = st.qSub :=
          hq_eq.symm
        have hq2 : List.map (fun p => decide (p.1 ∈ stars (chainCum δs)))
            (List.filter (fun p => decide (p.1 ∈ stars (chainCum (Fin.init δs))))
              (rest.map (·.βSub)).flatten) = (rest.map (·.qSub)).flatten := ih_q.symm
        rw [hq1, hq2]
      · simp [List.count_append, ha_len, ih_a]
      · simp only [List.map_cons, List.flatten_cons, ih_δ]
        have hlen1 : (mergeBits st.bSub st.qSub st.aSub).length =
            (ordFilter (stars (chainCum (Fin.init δs))) st.βSub).length := by
          rw [length_mergeBits]; exact hb_len
        have hqlen : st.qSub.length = st.bSub.length := by rw [hq_eq, List.length_map, hb_len]
        rw [hδγ_eq, ← ordOverwrite_append (stars (chainCum (Fin.init δs))) st.βSub _ _ _ hlen1,
          mergeBits_append st.bSub _ st.qSub _ st.aSub _ hqlen ha_len]

/-- Helper: convert `ValidGateSteps` for one stage into `FlatMatchRestr` prefix + tail. -/
private theorem validGateSteps_to_flatMatchRestr {n d : ℕ} (δs : RestrChain n (d + 1))
    (isOr : Bool) (cs : List (RegFormula n d)) :
    ∀ (gs : List (GateStep n cs.length)) (βPrev : OrdRestr n) (bPrev qPrev remBits effPref : List Bool)
      (sTail : List (FlatSlot n d)) (cTail : List FlatChoice),
      bPrev.length = (ordFilter (stars (chainCum (Fin.init δs))) βPrev).length →
      qPrev = (ordFilter (stars (chainCum (Fin.init δs))) βPrev).map
        (fun p => decide (p.1 ∈ stars (chainCum δs))) →
      effPref.length = qPrev.count true →
      remBits = (gs.map (·.aSub)).flatten →
      ValidGateSteps δs isOr cs
        (ordOverwrite (stars (chainCum (Fin.init δs))) βPrev (mergeBits bPrev qPrev effPref)) gs →
      FlatMatchRestr δs
        (βPrev ++ (gs.map (·.βSub)).flatten)
        (bPrev ++ (gs.map (·.bSub)).flatten)
        (qPrev ++ (gs.map (·.qSub)).flatten) sTail cTail →
      ∃ cStage : List FlatChoice,
        cStage.length = gs.length ∧
        FlatMatchRestr δs βPrev bPrev qPrev
          (splitStageSlots isOr cs (gs.map (fun g => g.aSub.length)) remBits effPref ++ sTail)
          (cStage ++ cTail)
  | [], _, _, _, _, _, sTail, cTail, _, _, _, _, _, htail => by
      simp only [List.map_nil, splitStageSlots, List.nil_append]
      exact ⟨[], rfl, by simpa using htail⟩
  | st :: gsRest, βPrev, bPrev, qPrev, remBits, effPref, sTail, cTail,
      hbPrev, hqPrev, heffLen, hrem, hval, htail => by
      obtain ⟨haPos, hbefore, hne, hfol, hcd_β, _, hnd_β, hdom_β, hconst,
        hfbits, hq_eq, ha_len, hδγ_eq, hrval⟩ := hval
      have hb_len : st.bSub.length = (ordFilter (stars (chainCum (Fin.init δs))) st.βSub).length := by
        rw [← hfbits, List.length_map]
      have htake : remBits.take st.aSub.length = st.aSub := by rw [hrem]; simp
      have hdrop : remBits.drop st.aSub.length = (gsRest.map (·.aSub)).flatten := by rw [hrem]; simp
      have hnd_filt : ((ordFilter (stars (chainCum (Fin.init δs))) st.βSub).map Prod.fst).Nodup :=
        hnd_β.sublist (List.Sublist.map _ List.filter_sublist)
      have ht_le_n : (ordFilter (stars (chainCum (Fin.init δs))) st.βSub).length ≤ n := by
        have hlen_f : ((ordFilter (stars (chainCum (Fin.init δs))) st.βSub).map Prod.fst).length =
            (ordFilter (stars (chainCum (Fin.init δs))) st.βSub).length := List.length_map _
        rw [← hlen_f]; simpa using hnd_filt.length_le_card
      have ht_pos : 1 ≤ (ordFilter (stars (chainCum (Fin.init δs))) st.βSub).length := by
        have h1 : st.qSub.count true ≤ (ordFilter (stars (chainCum (Fin.init δs))) st.βSub).length := by
          simpa [hq_eq, List.length_map] using (List.count_le_length : st.qSub.count true ≤ st.qSub.length)
        omega
      let t0 := (ordFilter (stars (chainCum (Fin.init δs))) st.βSub).length
      let ch0 : FlatChoice := ⟨st.idx.val, t0, st.bSub, st.qSub⟩
      have hb_mem : ch0.b ∈ boolLists ch0.t := mem_boolLists.mpr hb_len
      have hq_len : ch0.q.length = ch0.t := by
        change st.qSub.length = (ordFilter (stars (chainCum (Fin.init δs))) st.βSub).length
        rw [hq_eq, List.length_map]
      have hq_mem : ch0.q ∈ boolListsCard ch0.t st.aSub.length :=
        mem_boolListsCard.mpr ⟨hq_len, ha_len.symm⟩
      have hb_next : (bPrev ++ st.bSub).length =
          (ordFilter (stars (chainCum (Fin.init δs))) (βPrev ++ st.βSub)).length := by
        simp [ordFilter, List.filter_append, hbPrev, hb_len]
      have hq_next : qPrev ++ st.qSub =
          (ordFilter (stars (chainCum (Fin.init δs))) (βPrev ++ st.βSub)).map
            (fun p => decide (p.1 ∈ stars (chainCum δs))) := by
        simp [ordFilter, List.filter_append, hqPrev, hq_eq]
      have heff_next : (effPref ++ remBits.take st.aSub.length).length =
          (qPrev ++ st.qSub).count true := by
        rw [List.length_append, htake, List.count_append, heffLen, ha_len]
      have hγ_next :
          ordOverwrite (stars (chainCum (Fin.init δs))) βPrev (mergeBits bPrev qPrev effPref) ++ st.δγSub =
          ordOverwrite (stars (chainCum (Fin.init δs))) (βPrev ++ st.βSub)
            (mergeBits (bPrev ++ st.bSub) (qPrev ++ st.qSub) (effPref ++ remBits.take st.aSub.length)) := by
        have hlen1 : (mergeBits bPrev qPrev effPref).length =
            (ordFilter (stars (chainCum (Fin.init δs))) βPrev).length := by
          rw [length_mergeBits]; exact hbPrev
        have hqlen : qPrev.length = bPrev.length := by rw [hqPrev, List.length_map, hbPrev]
        rw [htake, hδγ_eq, ← ordOverwrite_append (stars (chainCum (Fin.init δs))) βPrev st.βSub _ _ hlen1,
          mergeBits_append bPrev st.bSub qPrev st.qSub effPref st.aSub hqlen heffLen]
      rw [hγ_next] at hrval
      obtain ⟨cRest, hcRest_len, hflat_rest⟩ :=
        validGateSteps_to_flatMatchRestr δs isOr cs gsRest (βPrev ++ st.βSub) (bPrev ++ st.bSub)
          (qPrev ++ st.qSub) (gsRest.map (·.aSub)).flatten
          (effPref ++ remBits.take st.aSub.length) sTail cTail
          hb_next hq_next heff_next rfl hrval (by simpa [List.append_assoc] using htail)
      refine ⟨ch0 :: cRest, by simp [hcRest_len], ?_⟩
      simp only [List.map_cons, splitStageSlots, List.cons_append]
      rw [htake, hdrop]
      rw [htake] at hflat_rest
      refine ⟨st.idx.isLt, st.βSub, hbefore, hne, hfol, hcd_β, hnd_β, hdom_β, hconst, rfl,
        ht_pos, ht_le_n, hb_mem, hq_eq, hq_mem, by simpa [ch0] using hflat_rest⟩

/-- Generalized stage-by-stage inductive unpacking helper for **Lemma 26**. -/
private theorem rossman19_lemma26_aux {n d : ℕ} (δs : RestrChain n (d + 1)) :
    ∀ (steps : List (SerialStep n (d + 1))) (acc : ℕ) (αs : List (OrdRestr n))
      (βPrev : OrdRestr n) (bPrev qPrev aPrev : List Bool),
      SerialStepsValid (d + 1) steps acc →
      ordConsistent (chainCum δs) βPrev →
      (ordFilter (stars (chainCum (Fin.init δs))) βPrev).map Prod.snd = bPrev →
      qPrev = (ordFilter (stars (chainCum (Fin.init δs))) βPrev).map
        (fun p => decide (p.1 ∈ stars (chainCum δs))) →
      aPrev.length = qPrev.count true →
      aPrev.length = acc →
      SerialSat δs (ordOverwrite (stars (chainCum (Fin.init δs))) βPrev (mergeBits bPrev qPrev aPrev))
        steps αs →
      ∃ part ∈ allStagePartitions steps, ∃ choices : List FlatChoice,
        FlatMatchRestr δs βPrev bPrev qPrev (buildFlatSlots steps part) choices
  | [], _, [], _, _, _, _, _, _, _, _, _, _, _ =>
      ⟨[], by simp [allStagePartitions], [], trivial⟩
  | [], _, _ :: _, _, _, _, _, _, _, _, _, _, _, hsat => by simp [SerialSat] at hsat
  | _ :: _, _, [], _, _, _, _, _, _, _, _, _, _, hsat => by simp [SerialSat] at hsat
  | st :: sRest, acc, α :: αRest, βPrev, bPrev, qPrev, aPrev,
      ⟨hbp, hpref, hvalr⟩, hcdPrev, hfbPrev, hqPrev, haPrev, haAcc, hsat => by
      let ρ_prev := chainCum (Fin.init δs)
      let ρ_d := chainCum δs
      let pref := ordOverwrite (stars ρ_prev) βPrev (mergeBits bPrev qPrev aPrev)
      obtain ⟨hfol_st, hsat_rest⟩ := hsat
      have hsub : stars ρ_d ⊆ stars ρ_prev := stars_chainCum_subset_init δs
      have hbPrev : bPrev.length = (ordFilter (stars ρ_prev) βPrev).length := by
        rw [← hfbPrev, List.length_map]
      have hpref_len : st.prefixBits.length = qPrev.count true := by rw [hpref, ← haAcc, haPrev]
      have hγ_eq :
          ordOverwrite (stars ρ_d) pref st.prefixBits =
            ordOverwrite (stars ρ_prev) βPrev (mergeBits bPrev qPrev st.prefixBits) :=
        ordOverwrite_stars_nested hsub βPrev bPrev qPrev aPrev st.prefixBits hbPrev hqPrev haPrev hpref_len
      let γ_init := ordOverwrite (stars ρ_prev) βPrev (mergeBits bPrev qPrev st.prefixBits)
      have hcd_γ : ordConsistent ρ_d γ_init :=
        ordOverwrite_stars_consistent hsub βPrev bPrev qPrev st.prefixBits hcdPrev hfbPrev hqPrev
      rcases st with ⟨⟨isOr, cs⟩, branchBits, prefixBits⟩
      have hfol_eq :
          (canonTree δs (RegFormula.gate isOr (cs.map (·.restrict (ordToRestr γ_init))))).follow
            branchBits = some α := by
        change (canonTree δs ((RegFormula.gate isOr cs).restrict
          (ordToRestr (ordOverwrite (stars ρ_d) pref prefixBits)))).follow branchBits = some α at hfol_st
        rw [hγ_eq] at hfol_st
        exact hfol_st
      obtain ⟨gs, hgs_ne, hbra, hα_eq, hval_gs⟩ :=
        gate_follow_unpack_aux δs isOr cs cs.length γ_init 0 branchBits α
          (Nat.sub_le _ _) hcd_γ (fun _ h => by omega) hbp hfol_eq
      obtain ⟨hcd_gs, hfb_gs, hq_gs, ha_gs, hδγ_gs⟩ :=
        validGateSteps_accum_props δs isOr cs gs βPrev bPrev qPrev prefixBits
          hbPrev hqPrev hpref_len hval_gs
      let sList := gs.map (fun g => g.aSub.length)
      have hsList_pos : ∀ x ∈ sList, 1 ≤ x := by
        intro x hx; simp only [sList, List.mem_map] at hx
        obtain ⟨g, _, rfl⟩ := hx
        have : ∀ (l : List (GateStep n cs.length)) (γ0 : OrdRestr n),
            ValidGateSteps δs isOr cs γ0 l → ∀ g' ∈ l, 1 ≤ g'.aSub.length := by
          intro l
          induction l with
          | nil => intro _ _ g' hg'; cases hg'
          | cons u us ih =>
              intro γ0 ⟨hu, _, _, _, _, _, _, _, _, _, _, _, _, hus⟩ g' hg'
              rcases List.mem_cons.mp hg' with rfl | hg''
              · exact hu
              · exact ih _ hus g' hg''
        exact this gs γ_init hval_gs g ‹_›
      have hsList_sum : sList.sum = branchBits.length := by
        have hlen := congrArg List.length hbra
        rw [List.length_flatten, List.map_map] at hlen
        exact hlen.symm
      have hsList_mem : sList ∈ compositions branchBits.length :=
        mem_compositions_of_sum branchBits.length sList hsList_pos hsList_sum
      let βNext := βPrev ++ (gs.map (·.βSub)).flatten
      let bNext := bPrev ++ (gs.map (·.bSub)).flatten
      let qNext := qPrev ++ (gs.map (·.qSub)).flatten
      let aNext := aPrev ++ branchBits
      have hpref_next :
          pref ++ α = ordOverwrite (stars ρ_prev) βNext (mergeBits bNext qNext aNext) := by
        have hlen1 : (mergeBits bPrev qPrev aPrev).length = (ordFilter (stars ρ_prev) βPrev).length := by
          rw [length_mergeBits]; exact hbPrev
        have hqlen : qPrev.length = bPrev.length := by rw [hqPrev, List.length_map, hbPrev]
        rw [hα_eq, hδγ_gs, ← hbra, show pref = ordOverwrite (stars ρ_prev) βPrev
          (mergeBits bPrev qPrev aPrev) from rfl,
          ← ordOverwrite_append (stars ρ_prev) βPrev _ _ _ hlen1,
          mergeBits_append bPrev _ qPrev _ aPrev _ hqlen haPrev]
      rw [hpref_next] at hsat_rest
      have hcdNext : ordConsistent ρ_d βNext := (ordConsistent_append _ _ _).mpr ⟨hcdPrev, hcd_gs⟩
      have hfbNext : (ordFilter (stars ρ_prev) βNext).map Prod.snd = bNext := by
        simp only [βNext, bNext, ordFilter, List.filter_append, List.map_append]
        rw [show (List.filter (fun p => decide (p.1 ∈ stars ρ_prev)) βPrev).map Prod.snd = bPrev from hfbPrev,
          show (List.filter (fun p => decide (p.1 ∈ stars ρ_prev)) (gs.map (·.βSub)).flatten).map Prod.snd =
            (gs.map (·.bSub)).flatten from hfb_gs]
      have hqNext : qNext = (ordFilter (stars ρ_prev) βNext).map
          (fun p => decide (p.1 ∈ stars ρ_d)) := by
        simp only [βNext, qNext, ordFilter, List.filter_append, List.map_append]
        have hq1 : List.map (fun p => decide (p.1 ∈ stars ρ_d))
            (List.filter (fun p => decide (p.1 ∈ stars ρ_prev)) βPrev) = qPrev := hqPrev.symm
        have hq2 : List.map (fun p => decide (p.1 ∈ stars ρ_d))
            (List.filter (fun p => decide (p.1 ∈ stars ρ_prev)) (gs.map (·.βSub)).flatten) =
            (gs.map (·.qSub)).flatten := hq_gs.symm
        rw [hq1, hq2]
      have haNext : aNext.length = qNext.count true := by
        rw [List.length_append, List.count_append, haPrev, hbra, ha_gs]
      have haAccNext : aNext.length = acc + branchBits.length := by
        rw [List.length_append, haAcc]
      obtain ⟨partR, hpartR, cTail, htail⟩ :=
        rossman19_lemma26_aux δs sRest (acc + branchBits.length) αRest βNext bNext qNext aNext
          hvalr hcdNext hfbNext hqNext haNext haAccNext hsat_rest
      obtain ⟨cStage, _, hflat_all⟩ :=
        validGateSteps_to_flatMatchRestr δs isOr cs gs βPrev bPrev qPrev branchBits prefixBits
          (buildFlatSlots sRest partR) cTail hbPrev hqPrev hpref_len hbra hval_gs htail
      refine ⟨sList :: partR, ?_, cStage ++ cTail, ?_⟩
      · simp only [allStagePartitions, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨sList, hsList_mem, partR, hpartR, rfl⟩
      · simpa [buildFlatSlots, sList] using hflat_all

/-- **Lemma 26 (Rossman 2019, Serial Unpacking):** Any simultaneous witness `α₁, ..., α_k` to
`SerialSat δs [] steps αs` unpacks into a valid stage partition `part ∈ allStagePartitions steps`
and choice sequence `choices` satisfying `FlatMatchRestr`. -/
theorem rossman19_lemma26_serial_unpack {n d : ℕ} (δs : RestrChain n (d + 1))
    (steps : List (SerialStep n (d + 1))) (αs : List (OrdRestr n))
    (hval : SerialStepsValid (d + 1) steps 0) (hsat : SerialSat δs [] steps αs) :
    ∃ part ∈ allStagePartitions steps, ∃ choices : List FlatChoice,
      FlatMatchRestr δs [] [] [] (buildFlatSlots steps part) choices :=
  rossman19_lemma26_aux δs steps 0 αs [] [] [] [] hval
    (fun _ h => absurd h List.not_mem_nil) rfl rfl rfl rfl hsat

/-- **Lemma 24 (Rossman 2019, `k = 1` Unpacking Specialization):** Specialization of Lemma 26
to a single depth-`(d + 1)` formula `F` and nonempty bitstring `a`. -/
theorem rossman19_lemma24_unpack {n d : ℕ} (δs : RestrChain n (d + 1)) (F : RegFormula n (d + 1))
    (a : List Bool) (ha : 1 ≤ a.length) (α : OrdRestr n) (hf : (canonTree δs F).follow a = some α) :
    ∃ part ∈ allStagePartitions [⟨F, a, []⟩], ∃ choices : List FlatChoice,
      FlatMatchRestr δs [] [] [] (buildFlatSlots [⟨F, a, []⟩] part) choices := by
  refine rossman19_lemma26_serial_unpack δs [⟨F, a, []⟩] [α] ⟨ha, rfl, trivial⟩ ⟨?_, trivial⟩
  have hord0 : ordToRestr ([] : OrdRestr n) = emptyRestr := rfl
  rw [ordOverwrite, hord0, RegFormula.restrict_emptyRestr]
  exact hf

/-! ## Section 2: Depth-1 Conditioning Helpers and Section 9 Monotonicity Refutation -/

/-- Constant depth-1 restriction chain whose single entry is `δ`. -/
def constChain1 {n : ℕ} (δ : Restriction n) : RestrChain n 1 := fun _ => δ

/-- Cumulative restriction of `constChain1 δ` equals `δ`. -/
theorem chainCum_constChain1 {n : ℕ} (δ : Restriction n) :
    chainCum (constChain1 δ) = δ := by
  funext i
  simp only [chainCum, constChain1, refineRestr, emptyRestr]

/-- `chainProb` on `Fin 1` reduces to `restrictProb` on the sole restriction `δs 0`. -/
theorem chainProb_fin1_eq_restrictProb {n : ℕ} (ps : Fin 1 → ℝ) (E : RestrChain n 1 → Prop) :
    chainProb ps E = restrictProb (ps 0) (fun δ => E (constChain1 δ)) := by
  classical
  let e : RestrChain n 1 ≃ Restriction n :=
    { toFun := fun δs => δs 0
      invFun := constChain1
      left_inv := fun δs => by funext i; exact congrArg δs (Subsingleton.elim 0 i)
      right_inv := fun _ => rfl }
  unfold chainProb restrictProb
  refine Fintype.sum_equiv e _ _ (fun δs => ?_)
  have hconst : constChain1 (δs 0) = δs := by
    funext i; exact congrArg δs (Subsingleton.elim 0 i)
  have hpmf : chainPMF ps δs = restrictPMF (ps 0) (δs 0) := by
    unfold chainPMF; simp
  change (if E δs then chainPMF ps δs else 0) =
    if E (constChain1 (δs 0)) then restrictPMF (ps 0) (δs 0) else 0
  rw [hconst, hpmf]

/-- Specification of `firstNonZeroChild ρ isOr cs = none`. -/
theorem firstNonZeroChild_none_spec' {n d : ℕ} {ρ : Restriction n} {isOr : Bool}
    {cs : List (RegFormula n d)} (h : firstNonZeroChild ρ isOr cs = none) :
    ∀ c ∈ cs, ∀ x : Fin n → Bool, restrictBool c.eval ρ x = !isOr := by
  intro c hc
  obtain ⟨ℓ, rfl⟩ := List.mem_iff_get.mp hc
  have hfind := List.find?_eq_none.mp h ℓ (List.mem_finRange ℓ)
  simpa [List.get_eq_getElem] using hfind

/-- A literal formula `.lit l` is constant `c` under `ρ` iff `ρ l.var` fixes `(if l.pos then b else !b) = c`. -/
theorem isConstFun_lit_iff {n : ℕ} (ρ : Restriction n) (l : Lit n) (c : Bool) :
    isConstFun (restrictBool (RegFormula.lit l).eval ρ) c = true ↔
      ∃ b : Bool, ρ l.var = some b ∧ (if l.pos then b else !b) = c := by
  rw [isConstFun_eq_true]
  constructor
  · intro hall
    cases hρ : ρ l.var with
    | some b =>
        refine ⟨b, rfl, ?_⟩
        simpa [restrictBool, RegFormula.eval, Lit.eval, completeAssign, hρ] using hall (fun _ => false)
    | none =>
        have ht := hall (fun _ => l.pos)
        have hf := hall (fun _ => !l.pos)
        simp only [restrictBool, RegFormula.eval, Lit.eval, completeAssign, hρ] at ht hf
        cases hc : l.pos <;> simp [hc] at ht hf <;> rw [ht] at hf <;> cases hf
  · rintro ⟨b, hρ, hb⟩ x
    simpa [restrictBool, RegFormula.eval, Lit.eval, completeAssign, hρ] using hb

/-- A constant formula `.const b` is constant `c` iff `b = c`. -/
theorem isConstFun_const_iff {n : ℕ} (ρ : Restriction n) (b c : Bool) :
    isConstFun (restrictBool (RegFormula.const b).eval ρ) c = true ↔ b = c := by
  simp [isConstFun_eq_true, restrictBool, RegFormula.eval]

/-- Identify `firstNonZeroChild` when all earlier children constantly evaluate to `!isOr`
and child `ℓ` does not. -/
theorem fnz_of_bef_and_nonconst {n d : ℕ} {δ : Restriction n} {isOr : Bool}
    {cs : List (RegFormula n d)} (ℓ : Fin cs.length)
    (hbef : ∀ ℓ' : Fin cs.length, ℓ'.val < ℓ.val →
      ∀ x : Fin n → Bool, restrictBool (cs.get ℓ').eval δ x = !isOr)
    (hnon : isConstFun (restrictBool (cs.get ℓ).eval δ) (!isOr) = false) :
    firstNonZeroChild δ isOr cs = some ℓ := by
  unfold firstNonZeroChild
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨?_, ℓ.val, by simp [ℓ.isLt], List.getElem_finRange _, fun j hjl => ?_⟩
  · simp only [List.get_eq_getElem] at hnon ⊢
    rw [hnon]; rfl
  · have hjlt : j < cs.length := Nat.lt_trans hjl ℓ.isLt
    have h1 := (isConstFun_eq_true _ _).mpr (hbef ⟨j, hjlt⟩ hjl)
    simp only [List.getElem_finRange, List.get_eq_getElem, Fin.val_cast, Bool.not_not] at h1 ⊢
    exact h1

/-- Exact `CanonTree` characterization at depth `1` under `constChain1 δ`. -/
theorem canonTree_depth1_cases {n : ℕ} (δ : Restriction n) (isOr : Bool)
    (cs : List (RegFormula n 0)) :
    (firstNonZeroChild δ isOr cs = none →
      canonTree (constChain1 δ) (RegFormula.gate isOr cs) = .leaf) ∧
    (∀ ℓ : Fin cs.length, firstNonZeroChild δ isOr cs = some ℓ →
      isConstFun (restrictBool (cs.get ℓ).eval δ) isOr = true →
      canonTree (constChain1 δ) (RegFormula.gate isOr cs) = .leaf) ∧
    (∀ (ℓ : Fin cs.length) (l : Lit n), firstNonZeroChild δ isOr cs = some ℓ →
      cs.get ℓ = RegFormula.lit l → δ l.var = none →
      canonTree (constChain1 δ) (RegFormula.gate isOr cs) =
        .branch l.var
          (canonTree (constChain1 δ) ((RegFormula.gate isOr cs).restrict (singleRestr l.var false)))
          (canonTree (constChain1 δ) ((RegFormula.gate isOr cs).restrict (singleRestr l.var true)))) := by
  have hcum : chainCum (constChain1 δ) = δ := chainCum_constChain1 δ
  refine ⟨?_, ?_, ?_⟩
  · intro hnone
    rw [canonTree_unfold_gate, hcum, hnone]
  · intro ℓ hsome hct
    rw [canonTree_unfold_gate, hcum, hsome]
    dsimp only
    simp only [List.get_eq_getElem] at hct ⊢
    rw [hct]; simp
  · intro ℓ l hsome hch hδnone
    have hct : isConstFun (restrictBool (cs.get ℓ).eval δ) isOr = false := by
      cases h : isConstFun (restrictBool (cs.get ℓ).eval δ) isOr with
      | false => rfl
      | true =>
          rw [hch, isConstFun_lit_iff] at h
          rcases h with ⟨b, hb, _⟩
          rw [hδnone] at hb; cases hb
    have hprev : canonTree (Fin.init (constChain1 δ)) (RegFormula.lit l) =
        .branch l.var .leaf .leaf := by
      simp [canonTree, canonTreeAux, RegFormula.lit]
    rw [canonTree_unfold_gate, hcum, hsome]
    dsimp only
    simp only [List.get_eq_getElem] at hct hch ⊢
    rw [hct]
    simp only [Bool.false_eq_true, ↓reduceIte, hch, hprev, liftSubtree, hδnone]
    have hord_f : ordToRestr [(l.var, false)] = singleRestr l.var false := rfl
    have hord_t : ordToRestr [(l.var, true)] = singleRestr l.var true := rfl
    congr 1 <;> split_ifs <;> simp [hord_f, hord_t]

/-- Partial restriction probability conditioned on fixing coordinates in `U` to `δ₀`. -/
noncomputable def partialRestrictProb {n : ℕ} (p : ℝ) (U : Finset (Fin n))
    (δ₀ : Restriction n) (E : Restriction n → Prop) : ℝ :=
  by classical exact
    ∑ δ ∈ Finset.univ.filter (fun δ : Restriction n => ∀ v ∈ U, δ v = δ₀ v),
      (∏ v ∈ Finset.univ \ U, coordPMF p (δ v)) * (if E δ then 1 else 0)

/-- At `U = ∅`, `partialRestrictProb` coincides with `restrictProb`. -/
theorem partialRestrictProb_empty {n : ℕ} (p : ℝ) (δ₀ : Restriction n)
    (E : Restriction n → Prop) :
    partialRestrictProb p ∅ δ₀ E = restrictProb p E := by
  classical
  unfold partialRestrictProb restrictProb restrictPMF
  have hf : Finset.univ.filter (fun δ : Restriction n => ∀ v ∈ (∅ : Finset (Fin n)), δ v = δ₀ v) =
      Finset.univ := by ext δ; simp
  have hs : Finset.univ \ (∅ : Finset (Fin n)) = Finset.univ := by ext v; simp
  rw [hf, hs]
  apply Finset.sum_congr rfl; intro δ _
  by_cases hE : E δ <;> simp [hE]

/-- Monotonicity of `partialRestrictProb` on extensions of `δ₀|_U`. -/
theorem partialRestrictProb_mono {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (U : Finset (Fin n)) (δ₀ : Restriction n) {E₁ E₂ : Restriction n → Prop}
    (h : ∀ δ : Restriction n, (∀ v ∈ U, δ v = δ₀ v) → E₁ δ → E₂ δ) :
    partialRestrictProb p U δ₀ E₁ ≤ partialRestrictProb p U δ₀ E₂ := by
  classical
  unfold partialRestrictProb
  apply Finset.sum_le_sum; intro δ hδ
  have hwt : 0 ≤ ∏ v ∈ Finset.univ \ U, coordPMF p (δ v) :=
    Finset.prod_nonneg (fun v _ => coordPMF_nonneg hp0 hp1 (δ v))
  refine mul_le_mul_of_nonneg_left ?_ hwt
  split_ifs with h1 h2
  · exact le_refl 1
  · exact absurd (h δ (Finset.mem_filter.mp hδ).2 h1) h2
  · norm_num
  · exact le_refl 0

/-- `partialRestrictProb` is zero when `E` never holds on extensions of `δ₀|_U`. -/
theorem partialRestrictProb_eq_zero {n : ℕ} (p : ℝ) (U : Finset (Fin n))
    (δ₀ : Restriction n) {E : Restriction n → Prop}
    (h : ∀ δ : Restriction n, (∀ v ∈ U, δ v = δ₀ v) → ¬ E δ) :
    partialRestrictProb p U δ₀ E = 0 := by
  classical
  unfold partialRestrictProb
  apply Finset.sum_eq_zero; intro δ hδ
  have hfalse := h δ (Finset.mem_filter.mp hδ).2
  simp [hfalse]

/-- `partialRestrictProb` is at most `1` for any `p ∈ [0, 1]`. -/
theorem partialRestrictProb_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (U : Finset (Fin n)) (δ₀ : Restriction n) (E : Restriction n → Prop) :
    partialRestrictProb p U δ₀ E ≤ 1 := by
  classical
  let S : Finset (Restriction n) := Finset.univ.filter (fun δ : Restriction n => ∀ v ∈ U, δ v = δ₀ v)
  let e : S ≃ ({v : Fin n // v ∉ U} → Option Bool) :=
    { toFun := fun ⟨δ, _⟩ ⟨v, _⟩ => δ v
      invFun := fun g =>
        ⟨fun v => if hv : v ∈ U then δ₀ v else g ⟨v, hv⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => by simp [hv]⟩⟩
      left_inv := fun ⟨δ, hδ⟩ => by
        apply Subtype.ext; funext v
        have hδ' := (Finset.mem_filter.mp hδ).2
        by_cases hv : v ∈ U
        · simp [hv, hδ' v hv]
        · simp [hv]
      right_inv := fun g => by funext ⟨v, hv⟩; simp [hv] }
  have hsum1 : ∑ δ ∈ S, ∏ v ∈ Finset.univ \ U, coordPMF p (δ v) = 1 := by
    rw [← Finset.sum_coe_sort S]
    have heq := Fintype.sum_equiv e
      (fun d => ∏ v ∈ Finset.univ \ U, coordPMF p (d.1 v))
      (fun g => ∏ v : {v : Fin n // v ∉ U}, coordPMF p (g v))
      (fun ⟨δ, _⟩ => by
        change ∏ v ∈ Finset.univ \ U, coordPMF p (δ v) =
          ∏ v : {v : Fin n // v ∉ U}, coordPMF p (δ v.1)
        exact Finset.prod_subtype (Finset.univ \ U)
          (fun _ => by simp : ∀ v : Fin n, v ∈ Finset.univ \ U ↔ v ∉ U)
          (fun v => coordPMF p (δ v)))
    rw [heq, ← Fintype.prod_sum (fun (_ : {v : Fin n // v ∉ U}) (o : Option Bool) => coordPMF p o)]
    exact Finset.prod_eq_one (fun _ _ => sum_coordPMF p)
  calc
    partialRestrictProb p U δ₀ E
        ≤ ∑ δ ∈ S, ∏ v ∈ Finset.univ \ U, coordPMF p (δ v) := by
          unfold partialRestrictProb
          apply Finset.sum_le_sum; intro δ _
          have hwt : 0 ≤ ∏ v ∈ Finset.univ \ U, coordPMF p (δ v) :=
            Finset.prod_nonneg (fun v _ => coordPMF_nonneg hp0 hp1 (δ v))
          split_ifs <;> linarith
    _ = 1 := hsum1

/-- Single-coordinate disintegration of `partialRestrictProb` on an unconditioned variable `w ∉ U`. -/
theorem partialRestrictProb_split {n : ℕ} (p : ℝ) (U : Finset (Fin n))
    (δ₀ : Restriction n) (E : Restriction n → Prop) {w : Fin n} (hw : w ∉ U) :
    partialRestrictProb p U δ₀ E =
      p * partialRestrictProb p (insert w U) (Function.update δ₀ w none) E +
      ((1 - p) / 2) * partialRestrictProb p (insert w U) (Function.update δ₀ w (some false)) E +
      ((1 - p) / 2) * partialRestrictProb p (insert w U) (Function.update δ₀ w (some true)) E := by
  classical
  let A := Finset.univ.filter (fun δ : Restriction n => ∀ v ∈ U, δ v = δ₀ v)
  let B (o : Option Bool) :=
    Finset.univ.filter (fun δ : Restriction n => ∀ v ∈ insert w U, δ v = Function.update δ₀ w o v)
  have hbranch : ∀ (o : Option Bool),
      coordPMF p o * partialRestrictProb p (insert w U) (Function.update δ₀ w o) E =
        ∑ δ ∈ B o, (∏ v ∈ Finset.univ \ U, coordPMF p (δ v)) * (if E δ then 1 else 0) := by
    intro o
    unfold partialRestrictProb
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro δ hδ
    have hδ_ins := (Finset.mem_filter.mp hδ).2
    have hδw : δ w = o := by
      have := hδ_ins w (Finset.mem_insert_self w U)
      simpa using this
    have hsplit : Finset.univ \ U = insert w (Finset.univ \ insert w U) := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hvw : v = w <;> simp [hvw, hw]
    have hnot : w ∉ Finset.univ \ insert w U := by simp
    rw [hsplit, Finset.prod_insert hnot, hδw]
    ring
  have hsum_part :
      ∑ δ ∈ A, (∏ v ∈ Finset.univ \ U, coordPMF p (δ v)) * (if E δ then 1 else 0) =
        ∑ o : Option Bool,
          ∑ δ ∈ B o, (∏ v ∈ Finset.univ \ U, coordPMF p (δ v)) * (if E δ then 1 else 0) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext δ
      simp only [A, B, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
        Finset.mem_insert]
      constructor
      · intro hδ
        refine ⟨δ w, fun v hv => ?_⟩
        rcases hv with rfl | hvU
        · simp
        · have hne : v ≠ w := fun h => hw (h ▸ hvU)
          rw [Function.update_of_ne hne]; exact hδ v hvU
      · rintro ⟨o, ho⟩ v hvU
        have hne : v ≠ w := fun h => hw (h ▸ hvU)
        simpa [hne] using ho v (Or.inr hvU)
    · intro o₁ _ o₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro δ h1 h2
      have h1w := (Finset.mem_filter.mp h1).2 w (Finset.mem_insert_self w U)
      have h2w := (Finset.mem_filter.mp h2).2 w (Finset.mem_insert_self w U)
      simp at h1w h2w
      exact hne (h1w.symm.trans h2w)
  have ho_all :
      (∑ o : Option Bool,
        ∑ δ ∈ B o, (∏ v ∈ Finset.univ \ U, coordPMF p (δ v)) * (if E δ then 1 else 0)) =
      (∑ δ ∈ B none, (∏ v ∈ Finset.univ \ U, coordPMF p (δ v)) * (if E δ then 1 else 0)) +
      (∑ δ ∈ B (some false), (∏ v ∈ Finset.univ \ U, coordPMF p (δ v)) * (if E δ then 1 else 0)) +
      (∑ δ ∈ B (some true), (∏ v ∈ Finset.univ \ U, coordPMF p (δ v)) * (if E δ then 1 else 0)) := by
    rw [Fintype.sum_option, Fintype.sum_bool]
    ring
  have hc0 : coordPMF p none = p := rfl
  have hcf : coordPMF p (some false) = (1 - p) / 2 := rfl
  have hct : coordPMF p (some true) = (1 - p) / 2 := rfl
  have hbr0 : p * partialRestrictProb p (insert w U) (Function.update δ₀ w none) E =
      ∑ δ ∈ B none, (∏ v ∈ Finset.univ \ U, coordPMF p (δ v)) * (if E δ then 1 else 0) :=
    hc0 ▸ hbranch none
  have hbrf : ((1 - p) / 2) * partialRestrictProb p (insert w U) (Function.update δ₀ w (some false)) E =
      ∑ δ ∈ B (some false), (∏ v ∈ Finset.univ \ U, coordPMF p (δ v)) * (if E δ then 1 else 0) :=
    hcf ▸ hbranch (some false)
  have hbrt : ((1 - p) / 2) * partialRestrictProb p (insert w U) (Function.update δ₀ w (some true)) E =
      ∑ δ ∈ B (some true), (∏ v ∈ Finset.univ \ U, coordPMF p (δ v)) * (if E δ then 1 else 0) :=
    hct ▸ hbranch (some true)
  rw [show partialRestrictProb p U δ₀ E =
      ∑ δ ∈ A, (∏ v ∈ Finset.univ \ U, coordPMF p (δ v)) * (if E δ then 1 else 0) from rfl,
    hsum_part, ho_all, ← hbr0, ← hbrf, ← hbrt]

/-- Constant depth-2 restriction chain whose every entry equals `δ`. -/
def constChain2 {n : ℕ} (δ : Restriction n) : RestrChain n 2 := fun _ => δ

/-- First `AND` clause of the Section 9 counterexample family: `x₁ ∧ x₀ ∧ ... ∧ x₀` (width `m + 2`). -/
def sec9Clause0 (m : ℕ) : RegFormula (m + 2) 1 :=
  RegFormula.gate false (RegFormula.lit ⟨1, true⟩ :: List.replicate (m + 1) (RegFormula.lit ⟨0, true⟩))

/-- `a`-th minterm (`a : Fin (2 ^ m)`) of the Section 9 family: `(⋀_{j < m} y_j^{a_j}) ∧ x₁ ∧ ¬x₀`
(width `m + 2`, variables `y_j = ⟨j + 2, _⟩`). -/
def sec9Minterm (m : ℕ) (a : Fin (2 ^ m)) : RegFormula (m + 2) 1 :=
  RegFormula.gate false
    ((List.finRange m).map (fun j => RegFormula.lit ⟨⟨j.val + 2, by omega⟩, a.val.testBit j.val⟩) ++
      [RegFormula.lit ⟨1, true⟩, RegFormula.lit ⟨0, false⟩])

/-- Explicit regular depth-2 formula family `sec9Formula m` of fan-in `![m + 2, 2 ^ m + 1]`
showing canonical tree size fails monotonicity under restriction `x₀ ↦ false`. -/
def sec9Formula (m : ℕ) : RegFormula (m + 2) 2 :=
  RegFormula.gate true (sec9Clause0 m :: (List.finRange (2 ^ m)).map (sec9Minterm m))

private theorem singleRestr_self {n : ℕ} (v : Fin n) (b : Bool) :
    singleRestr v b v = some b :=
  Function.update_self _ _ _

private theorem singleRestr_ne {n : ℕ} {v w : Fin n} (b : Bool) (h : w ≠ v) :
    singleRestr v b w = none := by
  unfold singleRestr
  rw [Function.update_of_ne h]
  rfl

private theorem chainCum_constChain2 {n : ℕ} :
    chainCum (constChain2 (emptyRestr : Restriction n)) = emptyRestr := by
  rw [chainCum, show Fin.init (constChain2 (emptyRestr : Restriction n)) = constChain1 emptyRestr from rfl,
    chainCum_constChain1]
  funext i
  simp [constChain2, refineRestr, emptyRestr]

private theorem canonTree_unfold_or {n d : ℕ} (δs : RestrChain n (d + 1))
    {F : RegFormula n (d + 1)} {cs : List (RegFormula n d)}
    (hF : F = RegFormula.gate true cs) :
    canonTree δs F =
      match firstNonZeroChild (chainCum δs) true cs with
      | none => CanonTree.leaf
      | some ℓ =>
          let child := cs.get ℓ
          if isConstFun (restrictBool child.eval (chainCum δs)) true then
            CanonTree.leaf
          else
            liftSubtree (chainCum δs) true (canonTree (Fin.init δs) child) child []
              (fun γ => canonTree δs (F.restrict (ordToRestr γ))) := by
  subst hF
  exact canonTree_unfold_gate δs true cs

private theorem sec9Formula_gate (m : ℕ) :
    sec9Formula m = RegFormula.gate true (sec9Formula m).2 := rfl

private theorem sec9Formula_restrict_gate (m : ℕ) (ρ : Restriction (m + 2)) :
    (sec9Formula m).restrict ρ = RegFormula.gate true ((sec9Formula m).restrict ρ).2 := rfl

private theorem sec9_child_get {m : ℕ} (ρ : Restriction (m + 2))
    (ℓ : Fin ((sec9Formula m).restrict ρ).2.length) :
    (ℓ.val = 0 → ((sec9Formula m).restrict ρ).2.get ℓ = (sec9Clause0 m).restrict ρ) ∧
    (∀ (hpos : 0 < ℓ.val),
      ((sec9Formula m).restrict ρ).2.get ℓ =
        (sec9Minterm m ⟨ℓ.val - 1, by
          have h := ℓ.isLt
          simp only [sec9Formula, RegFormula.restrict, List.length_map, List.length_cons,
            List.length_finRange] at h
          omega⟩).restrict ρ) := by
  refine ⟨fun h0 => ?_, fun hpos => ?_⟩
  · rw [List.get_eq_getElem]
    have hlt0 : 0 < ((sec9Formula m).restrict ρ).2.length := by
      simp [sec9Formula, RegFormula.restrict]
    have hℓ : ℓ = ⟨0, hlt0⟩ := Fin.ext h0
    subst hℓ
    rfl
  · rw [List.get_eq_getElem]
    have hl_eq : ((sec9Formula m).restrict ρ).2[ℓ.val]'ℓ.isLt =
        ((sec9Formula m).restrict ρ).2[(ℓ.val - 1) + 1]'(by omega) := by
      congr 1; omega
    rw [hl_eq]
    dsimp only [sec9Formula, RegFormula.restrict]
    simp only [List.map_cons, List.map_map, List.getElem_cons_succ, List.getElem_map,
      List.getElem_finRange]
    rfl

private theorem restrictBool_and_eq_false_of_mem_const_false {n : ℕ}
    {F : RegFormula n 1} {ρ : Restriction n} (hF : F.1 = false)
    (hmem : (RegFormula.const false : RegFormula n 0) ∈ (F.restrict ρ).2)
    (σ : Restriction n) (x : Fin n → Bool) :
    restrictBool (F.restrict ρ).eval σ x = false := by
  rcases F with ⟨isOr, cs⟩
  cases hF
  simp only [restrictBool, RegFormula.restrict, RegFormula.eval, Bool.false_eq_true,
    ↓reduceIte, List.all_eq_false]
  exact ⟨.const false, by simpa [RegFormula.restrict] using hmem, by simp [RegFormula.eval]⟩

/-- Regularity of `sec9Formula m` with exact fan-in vector `![m + 2, 2 ^ m + 1]`. -/
theorem sec9Formula_isRegular (m : ℕ) :
    (sec9Formula m).IsRegular ![m + 2, 2 ^ m + 1] := by
  refine ⟨by change (sec9Formula m).2.length = 2 ^ m + 1; dsimp [sec9Formula]; simp, fun c hc => ?_⟩
  dsimp only [sec9Formula] at hc
  simp only [List.mem_cons, List.mem_map] at hc
  rcases hc with rfl | ⟨a, _, rfl⟩
  · refine ⟨by change (sec9Clause0 m).2.length = m + 2; dsimp [sec9Clause0]; simp, fun _ _ => trivial⟩
  · refine ⟨by change (sec9Minterm m a).2.length = m + 2; dsimp [sec9Minterm]; simp, fun _ _ => trivial⟩

private def conjLits {n : ℕ} (p q : ℕ) (lits : List (Lit n)) : RegFormula n 1 :=
  RegFormula.gate false
    (List.replicate p (RegFormula.const true) ++ lits.map RegFormula.lit ++
      List.replicate q (RegFormula.const true))

private theorem conjLits_restrict_surv {n : ℕ} (p q : ℕ) (l₀ : Lit n) (rest : List (Lit n))
    (hnot : l₀.var ∉ rest.map (·.var)) :
    (conjLits p q (l₀ :: rest)).restrict (singleRestr l₀.var l₀.pos) = conjLits (p + 1) q rest := by
  have hrep : ∀ k : ℕ,
      (List.replicate k (RegFormula.const true : RegFormula n 0)).map
        (·.restrict (singleRestr l₀.var l₀.pos)) = List.replicate k (RegFormula.const true) :=
    fun k => by simp [RegFormula.restrict]
  have hlit : (RegFormula.lit l₀).restrict (singleRestr l₀.var l₀.pos) = RegFormula.const true := by
    simp only [RegFormula.restrict, singleRestr_self]
    cases l₀.pos <;> rfl
  have hrest : (rest.map RegFormula.lit).map (·.restrict (singleRestr l₀.var l₀.pos)) =
      rest.map RegFormula.lit := by
    rw [List.map_map]
    apply List.map_congr_left
    intro l hl
    have hne : l.var ≠ l₀.var := fun h => hnot (List.mem_map.mpr ⟨l, hl, h⟩)
    change (match singleRestr l₀.var l₀.pos l.var with
        | none => RegFormula.lit l
        | some b => RegFormula.const (if l.pos then b else !b)) = RegFormula.lit l
    rw [singleRestr_ne _ hne]
  change RegFormula.gate false
      ((List.replicate p (RegFormula.const true) ++ (RegFormula.lit l₀ :: rest.map RegFormula.lit) ++
        List.replicate q (RegFormula.const true)).map (RegFormula.restrict (singleRestr l₀.var l₀.pos))) =
    conjLits (p + 1) q rest
  rw [List.map_append, List.map_append, List.map_cons, hrep, hrep, hlit, hrest, conjLits,
    List.replicate_succ']
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem conjLits_restrict_kill_false {n : ℕ} (p q : ℕ) (l₀ : Lit n) (rest : List (Lit n)) :
    ∀ x : Fin n → Bool,
      restrictBool ((conjLits p q (l₀ :: rest)).restrict (singleRestr l₀.var (!l₀.pos))).eval
        emptyRestr x = false := by
  intro x
  have hmem : (RegFormula.const false : RegFormula n 0) ∈
      ((conjLits p q (l₀ :: rest)).restrict (singleRestr l₀.var (!l₀.pos))).2 := by
    simp only [conjLits, RegFormula.restrict, List.map_append, List.map_cons, List.mem_append,
      List.mem_cons, singleRestr_self]
    left; right; left
    cases l₀.pos <;> rfl
  exact restrictBool_and_eq_false_of_mem_const_false rfl hmem emptyRestr x

private theorem conjLits_not_const_false {n : ℕ} (p q : ℕ) :
    ∀ (lits : List (Lit n)), (lits.map (·.var)).Nodup →
      isConstFun (restrictBool (conjLits p q lits).eval emptyRestr) false = false := by
  intro lits hnd
  let x : Fin n → Bool := fun v =>
    match lits.find? (fun l => decide (l.var = v)) with
    | some l => l.pos
    | none => false
  have hfind : ∀ (ls : List (Lit n)), (ls.map (·.var)).Nodup → ∀ l ∈ ls,
      ∃ l', ls.find? (fun q => decide (q.var = l.var)) = some l' ∧ l'.pos = l.pos := by
    intro ls
    induction ls with
    | nil => intro _ l hl; cases hl
    | cons a t ih =>
        intro hnd_at l hl
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd_at
        rcases List.mem_cons.mp hl with rfl | ht
        · exact ⟨l, by simp [List.find?], rfl⟩
        · have hne : a.var ≠ l.var := fun h => hnd_at.1 ⟨l, ht, h.symm⟩
          simp only [List.find?, hne, decide_false]
          exact ih hnd_at.2 l ht
  have hx : restrictBool (conjLits p q lits).eval emptyRestr x = true := by
    simp only [restrictBool, RegFormula.eval, Bool.false_eq_true, ↓reduceIte, conjLits,
      List.all_append, List.all_replicate, List.all_map, Bool.and_eq_true, List.all_eq_true,
      Function.comp_apply]
    refine ⟨⟨by simp, fun l hl => ?_⟩, by simp⟩
    obtain ⟨l', hl', hpos⟩ := hfind lits hnd l hl
    simp only [Lit.eval, completeAssign, emptyRestr, x, hl']
    cases h1 : l.pos <;> simp [h1, hpos]
  rw [Bool.eq_false_iff]; intro h
  have := (isConstFun_eq_true _ _).mp h x
  rw [hx] at this; cases this

private theorem conjLits_canonTree_cons {n : ℕ} (p q : ℕ) (l₀ : Lit n) (rest : List (Lit n)) :
    canonTree (constChain1 emptyRestr) (conjLits p q (l₀ :: rest)) =
      .branch l₀.var
        (canonTree (constChain1 emptyRestr) ((conjLits p q (l₀ :: rest)).restrict (singleRestr l₀.var false)))
        (canonTree (constChain1 emptyRestr) ((conjLits p q (l₀ :: rest)).restrict (singleRestr l₀.var true))) := by
  have hlen : p < (conjLits p q (l₀ :: rest)).2.length := by simp [conjLits]
  have hp1 : p < (List.replicate p (RegFormula.const true : RegFormula n 0) ++
      (l₀ :: rest).map RegFormula.lit).length := by simp
  have hfnz : firstNonZeroChild (emptyRestr : Restriction n) false
      (conjLits p q (l₀ :: rest)).2 = some ⟨p, hlen⟩ := by
    refine fnz_of_bef_and_nonconst ⟨p, hlen⟩ (fun j hj x => ?_) ?_
    · have hj_lt : j.val < p := hj
      have hj1 : j.val < (List.replicate p (RegFormula.const true : RegFormula n 0) ++
          (l₀ :: rest).map RegFormula.lit).length := by simp; omega
      have hget : (conjLits p q (l₀ :: rest)).2.get j = RegFormula.const true := by
        rw [List.get_eq_getElem]
        change (List.replicate p (RegFormula.const true : RegFormula n 0) ++
            (l₀ :: rest).map RegFormula.lit ++ List.replicate q (RegFormula.const true))[j.val]'
            (by simpa [conjLits] using j.isLt) = RegFormula.const true
        rw [List.getElem_append_left hj1,
          List.getElem_append_left (by simpa using hj_lt), List.getElem_replicate]
      rw [restrictBool, hget]
      rfl
    · have hget : (conjLits p q (l₀ :: rest)).2.get ⟨p, hlen⟩ = RegFormula.lit l₀ := by
        simp only [conjLits, List.get_eq_getElem]
        rw [List.getElem_append_left hp1, List.getElem_append_right (by simp)]
        simp
      rw [hget, Bool.eq_false_iff]; intro hc
      have := (isConstFun_eq_true _ _).mp hc (fun _ => !l₀.pos)
      cases h : l₀.pos <;> simp [restrictBool, RegFormula.eval, Lit.eval, completeAssign, emptyRestr, h] at this
  have hget : (conjLits p q (l₀ :: rest)).2.get ⟨p, hlen⟩ = RegFormula.lit l₀ := by
    simp only [conjLits, List.get_eq_getElem]
    rw [List.getElem_append_left hp1, List.getElem_append_right (by simp)]
    simp
  exact (canonTree_depth1_cases emptyRestr false _).2.2 ⟨p, hlen⟩ l₀ hfnz hget rfl

private theorem liftSubtree_conj_branchCount {n : ℕ} :
    ∀ (lits : List (Lit n)) (p q : ℕ) (γ : OrdRestr n) (cont : OrdRestr n → CanonTree n),
      (lits.map (·.var)).Nodup →
      (liftSubtree (emptyRestr : Restriction n) true
          (canonTree (constChain1 emptyRestr) (conjLits p q lits))
          (conjLits p q lits) γ cont).branchCount =
        ∑ bits ∈ boolLists lits.length, (cont (γ ++ (lits.map (·.var)).zip bits)).branchCount
  | [], p, q, γ, cont, _ => by
      have hleaf : canonTree (constChain1 (emptyRestr : Restriction n)) (conjLits p q []) = .leaf := by
        refine (canonTree_depth1_cases emptyRestr false _).1 ?_
        unfold firstNonZeroChild
        rw [List.find?_eq_none]
        intro j _
        have hmem : (conjLits p q ([] : List (Lit n))).2.get j = RegFormula.const true := by
          have hmem2 := List.get_mem (conjLits p q ([] : List (Lit n))).2 j
          simp only [conjLits, List.map_nil, List.append_nil, List.mem_append,
            List.mem_replicate] at hmem2
          rcases hmem2 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
        have h1 : isConstFun (restrictBool ((conjLits p q ([] : List (Lit n))).2.get j).eval
            emptyRestr) true = true := by
          rw [hmem]; exact (isConstFun_const_iff emptyRestr true true).mpr rfl
        dsimp only [conjLits] at h1
        rw [show (!false) = true from rfl, h1]
        decide
      rw [hleaf, liftSubtree]
      simp [boolLists]
  | l₀ :: rest, p, q, γ, cont, hnd => by
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      have hnot : l₀.var ∉ rest.map (·.var) := fun h => hnd.1 (by simpa [List.mem_map] using h)
      have htree := conjLits_canonTree_cons p q l₀ rest
      rw [htree]
      simp only [liftSubtree, emptyRestr, CanonTree.branchCount]
      have hsurv := conjLits_restrict_surv p q l₀ rest hnot
      have hnon : isConstFun (restrictBool (conjLits (p + 1) q rest).eval emptyRestr) false = false :=
        conjLits_not_const_false (p + 1) q rest hnd.2
      have hkill : isConstFun (restrictBool
          ((conjLits p q (l₀ :: rest)).restrict (singleRestr l₀.var (!l₀.pos))).eval emptyRestr) false = true :=
        (isConstFun_eq_true _ _).mpr (conjLits_restrict_kill_false p q l₀ rest)
      have hsum_split :
          ∑ bits ∈ boolLists (l₀ :: rest).length,
              (cont (γ ++ ((l₀ :: rest).map (·.var)).zip bits)).branchCount =
            (∑ bits ∈ boolLists rest.length,
              (cont ((γ ++ [(l₀.var, false)]) ++ (rest.map (·.var)).zip bits)).branchCount) +
            (∑ bits ∈ boolLists rest.length,
              (cont ((γ ++ [(l₀.var, true)]) ++ (rest.map (·.var)).zip bits)).branchCount) := by
        simp only [List.length_cons, List.map_cons, boolLists]
        have hdisj : Disjoint ((boolLists rest.length).image (false :: ·))
            ((boolLists rest.length).image (true :: ·)) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨_, _, hc⟩ := Finset.mem_image.mp h2; cases hc
        rw [Finset.sum_union hdisj,
          Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2),
          Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
        congr 1 <;> refine Finset.sum_congr rfl (fun bits _ => by simp [List.append_assoc])
      cases hpos : l₀.pos
      · have hsurv' : (conjLits p q (l₀ :: rest)).restrict (singleRestr l₀.var false) =
            conjLits (p + 1) q rest := by simpa [hpos] using hsurv
        have hkill' : isConstFun (restrictBool
            ((conjLits p q (l₀ :: rest)).restrict (singleRestr l₀.var true)).eval emptyRestr) false = true := by
          simpa [hpos] using hkill
        simp only [Bool.not_true] at *
        rw [hsurv', hnon, hkill']
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [liftSubtree_conj_branchCount rest (p + 1) q (γ ++ [(l₀.var, false)]) cont hnd.2,
          liftSubtree_conj_branchCount rest (p + 1) q (γ ++ [(l₀.var, true)]) cont hnd.2, ← hsum_split]
      · have hsurv' : (conjLits p q (l₀ :: rest)).restrict (singleRestr l₀.var true) =
            conjLits (p + 1) q rest := by simpa [hpos] using hsurv
        have hkill' : isConstFun (restrictBool
            ((conjLits p q (l₀ :: rest)).restrict (singleRestr l₀.var false)).eval emptyRestr) false = true := by
          simpa [hpos] using hkill
        simp only [Bool.not_true] at *
        rw [hsurv', hnon, hkill']
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [liftSubtree_conj_branchCount rest (p + 1) q (γ ++ [(l₀.var, false)]) cont hnd.2,
          liftSubtree_conj_branchCount rest (p + 1) q (γ ++ [(l₀.var, true)]) cont hnd.2, ← hsum_split]

private def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

private theorem bitsToNat_lt : ∀ bs : List Bool, bitsToNat bs < 2 ^ bs.length
  | [] => by simp [bitsToNat]
  | b :: bs => by
      have ih := bitsToNat_lt bs
      cases b <;> simp [bitsToNat, pow_succ'] <;> omega

private theorem bitsToNat_testBit : ∀ (bs : List Bool) (j : Fin bs.length),
    (bitsToNat bs).testBit j.val = bs[j.val]
  | b :: bs, ⟨0, _⟩ => by cases b <;> simp [bitsToNat]
  | b :: bs, ⟨k + 1, hk⟩ => by
      have ih := bitsToNat_testBit bs ⟨k, by simp at hk; omega⟩
      cases b <;> simp [bitsToNat, Nat.testBit_succ, Nat.add_div, ih]

private def yVars (m : ℕ) : List (Fin (m + 2)) :=
  (List.finRange m).map (fun j => ⟨j.val + 2, by omega⟩)

private def yZeroLits (m : ℕ) : List (Lit (m + 2)) :=
  (List.finRange m).map (fun j => ⟨⟨j.val + 2, by omega⟩, false⟩)

private theorem yVars_nodup (m : ℕ) : (yVars m).Nodup := by
  refine List.Nodup.map ?_ (List.nodup_finRange m)
  intro a b h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

private theorem yZeroLits_map_var (m : ℕ) : (yZeroLits m).map (·.var) = yVars m := by
  simp [yZeroLits, yVars]

private theorem ordToRestr_zip_none_of_notMem {n : ℕ} :
    ∀ (vs : List (Fin n)) (bs : List Bool) (w : Fin n),
      w ∉ vs → ordToRestr (vs.zip bs) w = none
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | v :: vs, b :: bs, w, hw => by
      simp only [List.mem_cons, not_or] at hw
      rw [List.zip_cons_cons]; dsimp only [ordToRestr]; rw [Function.update_of_ne hw.1]
      exact ordToRestr_zip_none_of_notMem vs bs w hw.2

private theorem ordToRestr_zip_get {n : ℕ} :
    ∀ (vs : List (Fin n)) (bs : List Bool) (i : ℕ) (hi : i < vs.length),
      vs.Nodup → (hlen : bs.length = vs.length) →
      ordToRestr (vs.zip bs) (vs[i]'hi) = some (bs[i]'(by omega))
  | _ :: _, b :: _, 0, _, _, _ => by simp [ordToRestr]
  | v :: vs, b :: bs, k + 1, hk, hnd, hlen => by
      simp only [List.nodup_cons] at hnd
      have hne : vs[k]'(by simp at hk; omega) ≠ v :=
        fun h => hnd.1 (h ▸ List.getElem_mem _)
      simp only [List.zip_cons_cons, ordToRestr, Function.update_of_ne hne, List.getElem_cons_succ]
      exact ordToRestr_zip_get vs bs k (by simp at hk; omega) hnd.2 (by simp at hlen; omega)

private theorem sec9Formula_eval_after_assign (m : ℕ) (γ : OrdRestr (m + 2))
    (hx0 : ordToRestr γ 0 = some false) (hx1 : ∃ b₁, ordToRestr γ 1 = some b₁)
    (yBits : List Bool) (hy_len : yBits.length = m)
    (hy : ∀ j : Fin m, ordToRestr γ ⟨j.val + 2, by omega⟩ = some (yBits[j.val]'(by omega))) :
    (canonTree (constChain2 (emptyRestr : Restriction (m + 2)))
      ((sec9Formula m).restrict (ordToRestr γ))).branchCount = 1 := by
  obtain ⟨b₁, hb₁⟩ := hx1
  have hcum := chainCum_constChain2 (n := m + 2)
  have hclause0_false : ∀ x,
      restrictBool (sec9Clause0 m |>.restrict (ordToRestr γ)).eval emptyRestr x = false := by
    intro x
    have hmem : (RegFormula.const false : RegFormula (m + 2) 0) ∈
        (sec9Clause0 m |>.restrict (ordToRestr γ)).2 := by
      simp only [sec9Clause0, RegFormula.restrict, List.map_cons, List.mem_cons]
      right; simp only [List.mem_map, List.mem_replicate]
      exact ⟨.lit ⟨0, true⟩, ⟨by omega, rfl⟩, by simp [RegFormula.restrict, hx0]⟩
    exact restrictBool_and_eq_false_of_mem_const_false rfl hmem emptyRestr x
  have hminterm_eval : ∀ (a : Fin (2 ^ m)) (x : Fin (m + 2) → Bool),
      restrictBool ((sec9Minterm m a).restrict (ordToRestr γ)).eval emptyRestr x =
        (b₁ && ∀ j : Fin m, a.val.testBit j.val == yBits[j.val]'(by omega)) := by
    intro a x
    have hyl :
        ((List.map (RegFormula.restrict (ordToRestr γ))
          (List.map (fun j => RegFormula.lit ⟨⟨j.val + 2, by omega⟩, a.val.testBit j.val⟩)
            (List.finRange m))).all (fun c => c.eval (completeAssign emptyRestr x))) =
          decide (∀ j : Fin m, a.val.testBit j.val = yBits[j.val]'(by omega)) := by
      rw [List.map_map, List.all_map, Bool.eq_iff_iff]
      simp only [List.all_eq_true, Function.comp_apply, List.mem_finRange, true_implies,
        decide_eq_true_eq]
      constructor
      · intro h j
        have hj := h j
        simp only [RegFormula.restrict, hy j] at hj
        cases htb : a.val.testBit j.val <;> cases hyb : yBits[j.val] <;> simp_all [RegFormula.eval]
      · intro h j
        simp only [RegFormula.restrict, hy j, h j]
        cases yBits[j.val] <;> simp [RegFormula.eval]
    dsimp only [sec9Minterm, restrictBool, RegFormula.restrict]
    rw [RegFormula.eval]
    simp only [Bool.false_eq_true, ↓reduceIte, List.map_append, List.all_append]
    rw [hyl]
    simp only [List.map_cons, List.map_nil, RegFormula.restrict, List.all_cons, List.all_nil,
      hb₁, hx0, Bool.and_true]
    cases b₁ <;> simp [RegFormula.eval, Bool.and_comm]
  rw [canonTree_unfold_or _ (sec9Formula_restrict_gate m _), hcum]
  cases b₁ with
  | false =>
      have hnone : firstNonZeroChild (emptyRestr : Restriction (m + 2)) true
          ((sec9Formula m).restrict (ordToRestr γ)).2 = none := by
        unfold firstNonZeroChild
        rw [List.find?_eq_none]
        intro j _
        have hc : ∀ x, restrictBool (((sec9Formula m).restrict (ordToRestr γ)).2.get j).eval
            emptyRestr x = false := by
          intro x
          rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
          · rw [(sec9_child_get (ordToRestr γ) j).1 hj0]; exact hclause0_false x
          · rw [(sec9_child_get (ordToRestr γ) j).2 hjpos]; simpa using hminterm_eval _ x
        have h1 := (isConstFun_eq_true _ _).mpr hc
        rw [show (!true) = false from rfl, h1]; decide
      rw [hnone]; rfl
  | true =>
      let a0 : Fin (2 ^ m) := ⟨bitsToNat yBits, by rw [← hy_len]; exact bitsToNat_lt yBits⟩
      have hidx_lt : 1 + a0.val < ((sec9Formula m).restrict (ordToRestr γ)).2.length := by
        simp only [sec9Formula, RegFormula.restrict, List.length_map, List.length_cons,
          List.length_finRange]
        have := a0.isLt; omega
      have hmatch : ∀ j : Fin m, a0.val.testBit j.val = yBits[j.val]'(by omega) := fun j =>
        bitsToNat_testBit yBits ⟨j.val, by omega⟩
      have ha0_true : ∀ x, restrictBool
          (((sec9Formula m).restrict (ordToRestr γ)).2.get ⟨1 + a0.val, hidx_lt⟩).eval
          emptyRestr x = true := by
        intro x
        have hget := (sec9_child_get (ordToRestr γ) ⟨1 + a0.val, hidx_lt⟩).2 (by simp)
        rw [hget]
        change restrictBool ((sec9Minterm m ⟨(1 + a0.val) - 1, by simp [a0.isLt]⟩).restrict
          (ordToRestr γ)).eval emptyRestr x = true
        have ha_eq : (⟨(1 + a0.val) - 1, by simp [a0.isLt]⟩ : Fin (2 ^ m)) = a0 :=
          Fin.ext (by simp)
        rw [ha_eq, hminterm_eval]
        simp [hmatch]
      have hbef : ∀ ℓ' : Fin ((sec9Formula m).restrict (ordToRestr γ)).2.length,
          ℓ'.val < 1 + a0.val → ∀ x,
          restrictBool (((sec9Formula m).restrict (ordToRestr γ)).2.get ℓ').eval emptyRestr x = false := by
        intro ℓ' hlt x
        rcases Nat.eq_zero_or_pos ℓ'.val with h0 | hpos
        · rw [(sec9_child_get (ordToRestr γ) ℓ').1 h0]; exact hclause0_false x
        · have hget := (sec9_child_get (ordToRestr γ) ℓ').2 hpos
          let a' : Fin (2 ^ m) := ⟨ℓ'.val - 1, by
            have hll := ℓ'.isLt; simp [sec9Formula, RegFormula.restrict] at hll; omega⟩
          rw [hget]
          change restrictBool ((sec9Minterm m a').restrict (ordToRestr γ)).eval emptyRestr x = false
          rw [hminterm_eval]
          have hne : a'.val ≠ a0.val := by dsimp [a']; omega
          have hdiff : ∃ j : Fin m, a'.val.testBit j.val ≠ a0.val.testBit j.val := by
            by_contra hall
            push Not at hall
            apply hne
            apply Nat.eq_of_testBit_eq
            intro k
            by_cases hk : k < m
            · exact hall ⟨k, hk⟩
            · have ha'b : a'.val < 2 ^ k := lt_of_lt_of_le a'.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
              have ha0b : a0.val < 2 ^ k := lt_of_lt_of_le a0.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
              rw [Nat.testBit_lt_two_pow ha'b, Nat.testBit_lt_two_pow ha0b]
          obtain ⟨j, hj⟩ := hdiff
          simp only [Bool.true_and, beq_iff_eq]
          exact Bool.eq_false_iff.mpr (fun hall =>
            hj ((of_decide_eq_true hall j).trans (hmatch j).symm))
      have hfnz : firstNonZeroChild (emptyRestr : Restriction (m + 2)) true
          ((sec9Formula m).restrict (ordToRestr γ)).2 = some ⟨1 + a0.val, hidx_lt⟩ := by
        refine fnz_of_bef_and_nonconst ⟨1 + a0.val, hidx_lt⟩ hbef ?_
        rw [Bool.eq_false_iff]; intro h
        have := (isConstFun_eq_true _ _).mp h (fun _ => false)
        rw [ha0_true] at this; cases this
      have hct : isConstFun (restrictBool
          (((sec9Formula m).restrict (ordToRestr γ)).2.get ⟨1 + a0.val, hidx_lt⟩).eval
          emptyRestr) true = true := (isConstFun_eq_true _ _).mpr ha0_true
      rw [hfnz]
      dsimp only
      rw [hct]; rfl

/-- Exact canonical tree leaf count of unrestricted `sec9Formula m`: `2 ^ m + 3`. -/
theorem sec9_canonTree_branchCount (m : ℕ) :
    (canonTree (constChain2 (emptyRestr : Restriction (m + 2))) (sec9Formula m)).branchCount =
      2 ^ m + 3 := by
  have hcum := chainCum_constChain2 (n := m + 2)
  have hinit : Fin.init (constChain2 (emptyRestr : Restriction (m + 2))) = constChain1 emptyRestr := rfl
  have h01 : (0 : Fin (m + 2)) ≠ 1 := fun h => by
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 1 < m + 2)] at hv
  have h10 : (1 : Fin (m + 2)) ≠ 0 := fun h => h01 h.symm
  have hc0_fnz : firstNonZeroChild (emptyRestr : Restriction (m + 2)) true (sec9Formula m).2 =
      some ⟨0, by simp [sec9Formula]⟩ := by
    refine fnz_of_bef_and_nonconst ⟨0, by simp [sec9Formula]⟩ (fun j hj => by simp at hj) ?_
    rw [Bool.eq_false_iff]; intro h
    have := (isConstFun_eq_true _ _).mp h (fun _ => true)
    simp [sec9Formula, sec9Clause0, restrictBool, RegFormula.eval, Lit.eval, completeAssign, emptyRestr] at this
  have hc0_nct : isConstFun (restrictBool ((sec9Formula m).2.get ⟨0, by simp [sec9Formula]⟩).eval
      emptyRestr) true = false := by
    rw [Bool.eq_false_iff]; intro h
    have := (isConstFun_eq_true _ _).mp h (fun _ => false)
    simp [sec9Formula, sec9Clause0, restrictBool, RegFormula.eval, Lit.eval, completeAssign, emptyRestr] at this
  have hcl_tree : canonTree (constChain1 (emptyRestr : Restriction (m + 2))) (sec9Clause0 m) =
      .branch 1 .leaf (.branch 0 .leaf .leaf) := by
    let cl := sec9Clause0 m
    have hcl_fnz0 : firstNonZeroChild (emptyRestr : Restriction (m + 2)) false cl.2 =
        some ⟨0, by simp [cl, sec9Clause0]⟩ := by
      refine fnz_of_bef_and_nonconst ⟨0, by simp [cl, sec9Clause0]⟩ (fun j hj => by simp at hj) ?_
      rw [Bool.eq_false_iff]; intro h
      have := (isConstFun_eq_true _ _).mp h (fun _ => false)
      simp [cl, sec9Clause0, restrictBool, RegFormula.eval, Lit.eval, completeAssign, emptyRestr] at this
    have hcl_t0 := (canonTree_depth1_cases emptyRestr false cl.2).2.2
      ⟨0, by simp [cl, sec9Clause0]⟩ ⟨1, true⟩ hcl_fnz0 (by simp [cl, sec9Clause0]) rfl
    let cl_f := cl.restrict (singleRestr 1 false)
    have hlen_f : 0 < cl_f.2.length := by simp [cl_f, cl, sec9Clause0, RegFormula.restrict]
    have hcl_f_leaf : canonTree (constChain1 emptyRestr) cl_f = .leaf := by
      have hfnzf : firstNonZeroChild (emptyRestr : Restriction (m + 2)) false cl_f.2 =
          some ⟨0, hlen_f⟩ := by
        refine fnz_of_bef_and_nonconst ⟨0, hlen_f⟩ (fun j hj => by simp at hj) ?_
        rw [Bool.eq_false_iff]; intro h
        have := (isConstFun_eq_true _ _).mp h (fun _ => false)
        simp [cl_f, cl, sec9Clause0, restrictBool, RegFormula.restrict, RegFormula.eval,
          singleRestr_self] at this
      have hconst_f : isConstFun (restrictBool (cl_f.2.get ⟨0, hlen_f⟩).eval emptyRestr) false = true := by
        rw [isConstFun_eq_true]; intro x
        simp [cl_f, cl, sec9Clause0, RegFormula.restrict, singleRestr_self, restrictBool, RegFormula.eval]
      exact (canonTree_depth1_cases emptyRestr false cl_f.2).2.1 ⟨0, hlen_f⟩ hfnzf hconst_f
    let cl_t := cl.restrict (singleRestr 1 true)
    have hlen_t : 1 < cl_t.2.length := by simp [cl_t, cl, sec9Clause0, RegFormula.restrict]
    have hcl_t_tree : canonTree (constChain1 emptyRestr) cl_t = .branch 0 .leaf .leaf := by
      have hfnzt : firstNonZeroChild (emptyRestr : Restriction (m + 2)) false cl_t.2 =
          some ⟨1, hlen_t⟩ := by
        refine fnz_of_bef_and_nonconst ⟨1, hlen_t⟩ ?_ ?_
        · intro j hj x
          have : j = ⟨0, by simp [cl_t, cl, sec9Clause0, RegFormula.restrict]⟩ := Fin.ext (by simp at hj; omega)
          subst this
          simp [cl_t, cl, sec9Clause0, RegFormula.restrict, singleRestr_self, restrictBool, RegFormula.eval]
        · rw [Bool.eq_false_iff]; intro h
          have := (isConstFun_eq_true _ _).mp h (fun _ => false)
          simp [cl_t, cl, sec9Clause0, RegFormula.restrict, singleRestr_ne _ h01,
            restrictBool, RegFormula.eval, Lit.eval, completeAssign, emptyRestr] at this
      have hget1 : cl_t.2.get ⟨1, hlen_t⟩ = RegFormula.lit ⟨0, true⟩ := by
        simp [cl_t, cl, sec9Clause0, RegFormula.restrict, List.get_eq_getElem, singleRestr_ne _ h01]
      have h_t := (canonTree_depth1_cases emptyRestr false cl_t.2).2.2
        ⟨1, hlen_t⟩ ⟨0, true⟩ hfnzt hget1 rfl
      have hlen_tf : 1 < (cl_t.restrict (singleRestr 0 false)).2.length := by
        simp [cl_t, cl, sec9Clause0, RegFormula.restrict]
      have h_tf : canonTree (constChain1 emptyRestr) (cl_t.restrict (singleRestr 0 false)) = .leaf := by
        have hfnz_tf : firstNonZeroChild (emptyRestr : Restriction (m + 2)) false
            (cl_t.restrict (singleRestr 0 false)).2 = some ⟨1, hlen_tf⟩ := by
          refine fnz_of_bef_and_nonconst ⟨1, hlen_tf⟩ ?_ ?_
          · intro j hj x
            have hj' : j = ⟨0, by simp [cl_t, cl, sec9Clause0, RegFormula.restrict]⟩ := Fin.ext (by simp at hj; omega)
            subst hj'
            simp [cl_t, cl, sec9Clause0, RegFormula.restrict, singleRestr_self, restrictBool, RegFormula.eval]
          · rw [Bool.eq_false_iff]; intro h
            have := (isConstFun_eq_true _ _).mp h (fun _ => false)
            simp [cl_t, cl, sec9Clause0, RegFormula.restrict, singleRestr_ne _ h01, singleRestr_self,
              restrictBool, RegFormula.eval] at this
        have hct_tf : isConstFun (restrictBool
            ((cl_t.restrict (singleRestr 0 false)).2.get ⟨1, hlen_tf⟩).eval emptyRestr) false = true := by
          rw [isConstFun_eq_true]; intro x
          simp [cl_t, cl, sec9Clause0, RegFormula.restrict, singleRestr_ne _ h01, singleRestr_self,
            restrictBool, RegFormula.eval]
        exact (canonTree_depth1_cases emptyRestr false _).2.1 ⟨1, hlen_tf⟩ hfnz_tf hct_tf
      have h_tt : canonTree (constChain1 emptyRestr) (cl_t.restrict (singleRestr 0 true)) = .leaf := by
        refine (canonTree_depth1_cases emptyRestr false _).1 ?_
        unfold firstNonZeroChild
        rw [List.find?_eq_none]
        intro j _
        have hmem := List.get_mem (cl_t.restrict (singleRestr 0 true)).2 j
        simp only [cl_t, cl, sec9Clause0, RegFormula.restrict, List.map_cons, List.map_replicate,
          List.mem_cons, List.mem_replicate, singleRestr_self, singleRestr_ne _ h01] at hmem
        have hj_true : (cl_t.restrict (singleRestr 0 true)).2.get j = RegFormula.const true := by
          rcases hmem with h1 | ⟨_, h2⟩
          · exact h1
          · exact h2
        have h1 := (isConstFun_const_iff (emptyRestr : Restriction (m + 2)) true true).mpr rfl
        rw [← hj_true] at h1
        dsimp only [cl_t, cl, sec9Clause0, RegFormula.restrict] at h1
        rw [show (!false) = true from rfl, h1]
        decide
      rw [show cl_t = RegFormula.gate false cl_t.2 from rfl]
      rw [h_t, show RegFormula.gate false cl_t.2 = cl_t from rfl, h_tf, h_tt]
    rw [show sec9Clause0 m = RegFormula.gate false cl.2 from rfl]
    rw [hcl_t0, show RegFormula.gate false cl.2 = cl from rfl, hcl_f_leaf, hcl_t_tree]
  rw [canonTree_unfold_or _ (sec9Formula_gate m), hcum]
  rw [hc0_fnz]
  dsimp only
  rw [hc0_nct]
  simp only [Bool.false_eq_true, ↓reduceIte, hinit]
  have hc0_get : (sec9Formula m).2.get ⟨0, by simp [sec9Formula]⟩ = sec9Clause0 m := rfl
  rw [hc0_get, hcl_tree]
  have hc0_f : isConstFun (restrictBool ((sec9Clause0 m).restrict (singleRestr 1 false)).eval
      emptyRestr) false = true := by
    rw [isConstFun_eq_true]; intro x
    have hmem : (RegFormula.const false : RegFormula (m + 2) 0) ∈
        ((sec9Clause0 m).restrict (singleRestr 1 false)).2 := by
      simp [sec9Clause0, RegFormula.restrict, singleRestr_self]
    exact restrictBool_and_eq_false_of_mem_const_false rfl hmem emptyRestr x
  have hc0_t : isConstFun (restrictBool ((sec9Clause0 m).restrict (singleRestr 1 true)).eval
      emptyRestr) false = false := by
    rw [Bool.eq_false_iff]; intro h
    have := (isConstFun_eq_true _ _).mp h (fun _ => true)
    simp [sec9Clause0, RegFormula.restrict, restrictBool, RegFormula.eval, Lit.eval,
      completeAssign, emptyRestr, singleRestr_self, singleRestr_ne _ h01] at this
  have hc0_tf : isConstFun (restrictBool
      (((sec9Clause0 m).restrict (singleRestr 1 true)).restrict (singleRestr 0 false)).eval
      emptyRestr) false = true := by
    rw [isConstFun_eq_true]; intro x
    have hmem : (RegFormula.const false : RegFormula (m + 2) 0) ∈
        (((sec9Clause0 m).restrict (singleRestr 1 true)).restrict (singleRestr 0 false)).2 := by
      simp [sec9Clause0, RegFormula.restrict, singleRestr_ne _ h01, singleRestr_self]
    exact restrictBool_and_eq_false_of_mem_const_false rfl hmem emptyRestr x
  have hc0_tt : isConstFun (restrictBool
      (((sec9Clause0 m).restrict (singleRestr 1 true)).restrict (singleRestr 0 true)).eval
      emptyRestr) false = false := by
    rw [Bool.eq_false_iff]; intro h
    have := (isConstFun_eq_true _ _).mp h (fun _ => true)
    simp [sec9Clause0, RegFormula.restrict, restrictBool, RegFormula.eval,
      singleRestr_self, singleRestr_ne _ h01] at this
  simp only [liftSubtree, emptyRestr, Bool.not_true, hc0_f, hc0_t, hc0_tf, hc0_tt,
    Bool.false_eq_true, ↓reduceIte, CanonTree.branchCount]
  have hleaf_false : ∀ (γ : OrdRestr (m + 2)), ordToRestr γ 1 = some false →
      (canonTree (constChain2 (emptyRestr : Restriction (m + 2)))
        ((sec9Formula m).restrict (ordToRestr γ))).branchCount = 1 := by
    intro γ hγ1
    rw [canonTree_unfold_or _ (sec9Formula_restrict_gate m _), hcum]
    have hnone : firstNonZeroChild (emptyRestr : Restriction (m + 2)) true
        ((sec9Formula m).restrict (ordToRestr γ)).2 = none := by
      unfold firstNonZeroChild
      rw [List.find?_eq_none]
      intro j _
      have hc : ∀ x, restrictBool (((sec9Formula m).restrict (ordToRestr γ)).2.get j).eval
          emptyRestr x = false := by
        intro x
        rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
        · rw [(sec9_child_get (ordToRestr γ) j).1 hj0]
          have hcf : (RegFormula.const false : RegFormula (m + 2) 0) ∈
              ((sec9Clause0 m).restrict (ordToRestr γ)).2 := by
            simp [sec9Clause0, RegFormula.restrict, hγ1]
          exact restrictBool_and_eq_false_of_mem_const_false rfl hcf emptyRestr x
        · rw [(sec9_child_get (ordToRestr γ) j).2 hjpos]
          have hcf : (RegFormula.const false : RegFormula (m + 2) 0) ∈
              ((sec9Minterm m ⟨j.val - 1, by
                have h := j.isLt
                simp only [sec9Formula, RegFormula.restrict, List.length_map, List.length_cons,
                  List.length_finRange] at h
                omega⟩).restrict (ordToRestr γ)).2 := by
            simp [sec9Minterm, RegFormula.restrict, hγ1]
          exact restrictBool_and_eq_false_of_mem_const_false rfl hcf emptyRestr x
      have h1 := (isConstFun_eq_true _ _).mpr hc
      rw [show (!true) = false from rfl, h1]
      decide
    rw [hnone]; rfl
  have hb1 : (canonTree (constChain2 (emptyRestr : Restriction (m + 2)))
      ((sec9Formula m).restrict (ordToRestr [(1, false), (0, false)]))).branchCount = 1 :=
    hleaf_false _ (by simp [ordToRestr])
  have hb2 : (canonTree (constChain2 (emptyRestr : Restriction (m + 2)))
      ((sec9Formula m).restrict (ordToRestr [(1, false), (0, true)]))).branchCount = 1 :=
    hleaf_false _ (by simp [ordToRestr])
  have hb4 : (canonTree (constChain2 (emptyRestr : Restriction (m + 2)))
      ((sec9Formula m).restrict (ordToRestr [(1, true), (0, true)]))).branchCount = 1 := by
    rw [canonTree_unfold_or _ (sec9Formula_restrict_gate m _), hcum]
    have hidx0 : 0 < ((sec9Formula m).restrict (ordToRestr [(1, true), (0, true)])).2.length := by
      simp [sec9Formula, RegFormula.restrict]
    have hc0_t' : ∀ x, restrictBool (((sec9Formula m).restrict (ordToRestr [(1, true), (0, true)])).2.get
        ⟨0, hidx0⟩).eval emptyRestr x = true := by
      intro x
      have h0_eq : ((sec9Formula m).restrict (ordToRestr [(1, true), (0, true)])).2.get ⟨0, hidx0⟩ =
          (sec9Clause0 m).restrict (ordToRestr [(1, true), (0, true)]) := by
        rw [List.get_eq_getElem]; rfl
      rw [h0_eq]
      simp [sec9Clause0, RegFormula.restrict, restrictBool, RegFormula.eval, ordToRestr]
    have hfnz4 : firstNonZeroChild (emptyRestr : Restriction (m + 2)) true
        ((sec9Formula m).restrict (ordToRestr [(1, true), (0, true)])).2 = some ⟨0, hidx0⟩ := by
      refine fnz_of_bef_and_nonconst ⟨0, hidx0⟩ (fun j hj => by simp at hj) ?_
      rw [Bool.eq_false_iff]; intro h
      have := (isConstFun_eq_true _ _).mp h (fun _ => false)
      rw [hc0_t'] at this; cases this
    have hct4 : isConstFun (restrictBool
        (((sec9Formula m).restrict (ordToRestr [(1, true), (0, true)])).2.get
          ⟨0, hidx0⟩).eval emptyRestr) true = true :=
      (isConstFun_eq_true _ _).mpr hc0_t'
    rw [hfnz4]; dsimp only
    rw [hct4]; rfl
  have hb3 : (canonTree (constChain2 (emptyRestr : Restriction (m + 2)))
      ((sec9Formula m).restrict (ordToRestr [(1, true), (0, false)]))).branchCount = 2 ^ m := by
    let Ftf := (sec9Formula m).restrict (ordToRestr [(1, true), (0, false)])
    change (canonTree (constChain2 emptyRestr) Ftf).branchCount = 2 ^ m
    rw [canonTree_unfold_or _ (sec9Formula_restrict_gate m _), hcum]
    have hidx1 : 1 < Ftf.2.length := by
      simp only [Ftf, sec9Formula, RegFormula.restrict, List.length_map, List.length_cons,
        List.length_finRange]
      have : 0 < 2 ^ m := Nat.pow_pos (by norm_num)
      omega
    have h0_false : ∀ x, restrictBool (Ftf.2.get ⟨0, by simp [Ftf, sec9Formula, RegFormula.restrict]⟩).eval
        emptyRestr x = false := by
      intro x
      have hcf : (RegFormula.const false : RegFormula (m + 2) 0) ∈
          (Ftf.2.get ⟨0, by simp [Ftf, sec9Formula, RegFormula.restrict]⟩).2 := by
        rw [List.get_eq_getElem]
        change (RegFormula.const false : RegFormula (m + 2) 0) ∈
          ((sec9Clause0 m).restrict (ordToRestr [(1, true), (0, false)])).2
        simp [sec9Clause0, RegFormula.restrict, ordToRestr]
      exact restrictBool_and_eq_false_of_mem_const_false rfl hcf emptyRestr x
    have h1_eq : Ftf.2.get ⟨1, hidx1⟩ = conjLits 0 2 (yZeroLits m) := by
      have hmap : ((List.finRange m).map (fun j => RegFormula.lit ⟨⟨j.val + 2, by omega⟩, false⟩)).map
          (RegFormula.restrict (ordToRestr [(1, true), (0, false)])) =
          (yZeroLits m).map RegFormula.lit := by
        rw [List.map_map]
        simp only [yZeroLits, List.map_map]
        apply List.map_congr_left; intro j _
        dsimp only [Function.comp_apply, RegFormula.restrict]
        simp [ordToRestr, emptyRestr]
      have hget1 : Ftf.2.get ⟨1, hidx1⟩ =
          (sec9Minterm m ⟨0, Nat.pow_pos (by norm_num)⟩).restrict (ordToRestr [(1, true), (0, false)]) := by
        rw [List.get_eq_getElem]
        dsimp only [Ftf, sec9Formula, RegFormula.restrict]
        simp [List.getElem_cons_succ, List.getElem_finRange]
      rw [hget1]
      dsimp only [sec9Minterm, RegFormula.restrict, conjLits]
      congr 1
      simp only [Nat.zero_testBit]
      rw [List.map_append, hmap]
      simp [RegFormula.restrict, ordToRestr]
    by_cases hm0 : m = 0
    · subst hm0
      have hc1 : ∀ x, restrictBool (Ftf.2.get ⟨1, hidx1⟩).eval emptyRestr x = true := by
        intro x; rw [h1_eq]; simp [conjLits, yZeroLits, restrictBool, RegFormula.eval]
      have hfnz3 : firstNonZeroChild (emptyRestr : Restriction 2) true Ftf.2 = some ⟨1, hidx1⟩ := by
        refine fnz_of_bef_and_nonconst ⟨1, hidx1⟩ (fun j hj => by
          have : j = ⟨0, by simp [Ftf, sec9Formula, RegFormula.restrict]⟩ := Fin.ext (by simp at hj; omega)
          subst this; exact h0_false) ?_
        rw [Bool.eq_false_iff]; intro h
        have := (isConstFun_eq_true _ _).mp h (fun _ => false)
        rw [hc1] at this; cases this
      have hct3 : isConstFun (restrictBool (Ftf.2.get ⟨1, hidx1⟩).eval emptyRestr) true = true :=
        (isConstFun_eq_true _ _).mpr hc1
      rw [hfnz3]; dsimp only; rw [hct3]; rfl
    · have hfnz3 : firstNonZeroChild (emptyRestr : Restriction (m + 2)) true Ftf.2 = some ⟨1, hidx1⟩ := by
        refine fnz_of_bef_and_nonconst ⟨1, hidx1⟩ (fun j hj => by
          have : j = ⟨0, by simp [Ftf, sec9Formula, RegFormula.restrict]⟩ := Fin.ext (by simp at hj; omega)
          subst this; exact h0_false) ?_
        rw [h1_eq]; exact conjLits_not_const_false 0 2 (yZeroLits m) (by rw [yZeroLits_map_var]; exact yVars_nodup m)
      have hnct3 : isConstFun (restrictBool (Ftf.2.get ⟨1, hidx1⟩).eval emptyRestr) true = false := by
        rw [h1_eq, Bool.eq_false_iff]; intro h
        have := (isConstFun_eq_true _ _).mp h (fun _ => true)
        simp only [conjLits, restrictBool, RegFormula.eval, Bool.false_eq_true, ↓reduceIte,
          List.all_append, List.all_replicate, List.all_map, Bool.and_eq_true, List.all_eq_true,
          Function.comp_apply] at this
        have hmem : (⟨⟨2, by omega⟩, false⟩ : Lit (m + 2)) ∈ yZeroLits m := by
          simp only [yZeroLits, List.mem_map, List.mem_finRange]
          exact ⟨⟨0, Nat.pos_of_ne_zero hm0⟩, trivial, rfl⟩
        have hf := this.1.2 _ hmem
        simp [Lit.eval, completeAssign, emptyRestr] at hf
      rw [hfnz3]
      dsimp only
      rw [hnct3]
      simp only [Bool.false_eq_true, ↓reduceIte, hinit]
      dsimp only [Ftf] at h1_eq
      rw [h1_eq]
      have hlift := liftSubtree_conj_branchCount (yZeroLits m) 0 2 []
        (fun γ => canonTree (constChain2 emptyRestr)
          (((sec9Formula m).restrict (ordToRestr [(1, true), (0, false)])).restrict (ordToRestr γ)))
        (by rw [yZeroLits_map_var]; exact yVars_nodup m)
      rw [hlift]
      simp only [List.nil_append, yZeroLits_map_var]
      have hsum1 : ∑ bits ∈ boolLists (yZeroLits m).length,
          (canonTree (constChain2 emptyRestr)
            (((sec9Formula m).restrict (ordToRestr [(1, true), (0, false)])).restrict
              (ordToRestr ((yVars m).zip bits)))).branchCount =
          ∑ _bits ∈ boolLists (yZeroLits m).length, 1 := by
        apply Finset.sum_congr rfl; intro bits hbits
        have hlen_bits : bits.length = m := by simpa [yZeroLits] using mem_boolLists.mp hbits
        have hfeq :
            ((sec9Formula m).restrict (ordToRestr [(1, true), (0, false)])).restrict
              (ordToRestr ((yVars m).zip bits)) =
            (sec9Formula m).restrict (ordToRestr ([(1, true), (0, false)] ++ (yVars m).zip bits)) := by
          rw [RegFormula.restrict_restrict, ordToRestr_append]
        rw [hfeq]
        refine sec9Formula_eval_after_assign m _ ?_ ⟨true, ?_⟩ bits hlen_bits (fun j => ?_)
        · simp [ordToRestr]
        · simp [ordToRestr]
        · have hne1 : (⟨j.val + 2, by omega⟩ : Fin (m + 2)) ≠ 1 :=
            Fin.ne_of_val_ne (by simp)
          have hne0 : (⟨j.val + 2, by omega⟩ : Fin (m + 2)) ≠ 0 :=
            Fin.ne_of_val_ne (by simp)
          rw [ordToRestr_append]
          simp only [refineRestr, ordToRestr, emptyRestr,
            Function.update_of_ne hne0, Function.update_of_ne hne1]
          have hz := ordToRestr_zip_get (yVars m) bits j.val (by simp [yVars]) (yVars_nodup m)
            (by simp [yVars, hlen_bits])
          simpa [yVars] using hz
      rw [hsum1, Finset.sum_const, card_boolLists, nsmul_eq_mul, mul_one]
      simp [yZeroLits]
  simp only [List.nil_append, List.singleton_append]
  omega

/-- Exact canonical tree leaf count of restricted `sec9Formula m ↾ {x₀ ↦ false}`: `2 ^ (m + 1)`. -/
theorem sec9_restricted_canonTree_branchCount (m : ℕ) :
    (canonTree (constChain2 (emptyRestr : Restriction (m + 2)))
      ((sec9Formula m).restrict (singleRestr 0 false))).branchCount = 2 ^ (m + 1) := by
  have hcum := chainCum_constChain2 (n := m + 2)
  have hinit : Fin.init (constChain2 (emptyRestr : Restriction (m + 2))) = constChain1 emptyRestr := rfl
  let F₀ := (sec9Formula m).restrict (singleRestr 0 false)
  change (canonTree (constChain2 emptyRestr) F₀).branchCount = 2 ^ (m + 1)
  rw [canonTree_unfold_or _ (sec9Formula_restrict_gate m _), hcum]
  have hidx1 : 1 < F₀.2.length := by
    simp only [F₀, sec9Formula, RegFormula.restrict, List.length_map, List.length_cons,
      List.length_finRange]
    have : 0 < 2 ^ m := Nat.pow_pos (by norm_num)
    omega
  have h0_false : ∀ x, restrictBool (F₀.2.get ⟨0, by simp [F₀, sec9Formula, RegFormula.restrict]⟩).eval
      emptyRestr x = false := by
    intro x
    have hcf : (RegFormula.const false : RegFormula (m + 2) 0) ∈
        (F₀.2.get ⟨0, by simp [F₀, sec9Formula, RegFormula.restrict]⟩).2 := by
      rw [List.get_eq_getElem]
      change (RegFormula.const false : RegFormula (m + 2) 0) ∈
        ((sec9Clause0 m).restrict (singleRestr 0 false)).2
      simp [sec9Clause0, RegFormula.restrict, singleRestr_self]
    exact restrictBool_and_eq_false_of_mem_const_false rfl hcf emptyRestr x
  let lits₁ : List (Lit (m + 2)) := yZeroLits m ++ [⟨1, true⟩]
  have hnd₁ : (lits₁.map (·.var)).Nodup := by
    rw [List.map_append, List.map_singleton, yZeroLits_map_var, List.nodup_append]
    refine ⟨yVars_nodup m, List.nodup_singleton 1, fun v hv b hb => ?_⟩
    simp only [List.mem_singleton] at hb; subst hb
    simp only [yVars, List.mem_map, List.mem_finRange] at hv
    rcases hv with ⟨j, _, hj⟩
    intro heq
    have := congrArg Fin.val (hj.trans heq)
    simp [Nat.mod_eq_of_lt (by omega : 1 < m + 2)] at this
  have h10 : (1 : Fin (m + 2)) ≠ 0 := fun h => by
    have hv := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 1 < m + 2)] at hv
  have h1_eq : F₀.2.get ⟨1, hidx1⟩ = conjLits 0 1 lits₁ := by
    have hmap : ((List.finRange m).map (fun j => RegFormula.lit ⟨⟨j.val + 2, by omega⟩, false⟩)).map
        (RegFormula.restrict (singleRestr 0 false)) =
        (yZeroLits m).map RegFormula.lit := by
      rw [List.map_map]
      simp only [yZeroLits, List.map_map]
      apply List.map_congr_left; intro j _
      have hne0 : (⟨j.val + 2, by omega⟩ : Fin (m + 2)) ≠ 0 :=
        Fin.ne_of_val_ne (by simp)
      dsimp only [Function.comp_apply, RegFormula.restrict]
      rw [singleRestr_ne _ hne0]
    have hget1 : F₀.2.get ⟨1, hidx1⟩ =
        (sec9Minterm m ⟨0, Nat.pow_pos (by norm_num)⟩).restrict (singleRestr 0 false) := by
      rw [List.get_eq_getElem]
      dsimp only [F₀, sec9Formula, RegFormula.restrict]
      simp [List.getElem_cons_succ, List.getElem_finRange]
    rw [hget1]
    dsimp only [sec9Minterm, RegFormula.restrict, conjLits, lits₁]
    congr 1
    simp only [Nat.zero_testBit]
    rw [List.map_append, hmap]
    simp [RegFormula.restrict, singleRestr_self, singleRestr_ne _ h10, List.append_assoc]
  have hfnz : firstNonZeroChild (emptyRestr : Restriction (m + 2)) true F₀.2 = some ⟨1, hidx1⟩ := by
    refine fnz_of_bef_and_nonconst ⟨1, hidx1⟩ (fun j hj => by
      have : j = ⟨0, by simp [F₀, sec9Formula, RegFormula.restrict]⟩ := Fin.ext (by simp at hj; omega)
      subst this; exact h0_false) ?_
    rw [h1_eq]; exact conjLits_not_const_false 0 1 lits₁ hnd₁
  have hnct : isConstFun (restrictBool (F₀.2.get ⟨1, hidx1⟩).eval emptyRestr) true = false := by
    rw [h1_eq, Bool.eq_false_iff]; intro h
    have := (isConstFun_eq_true _ _).mp h (fun _ => false)
    simp [conjLits, lits₁, restrictBool, RegFormula.eval, Lit.eval, completeAssign, emptyRestr] at this
  rw [hfnz]
  dsimp only
  rw [hnct]
  simp only [Bool.false_eq_true, ↓reduceIte, hinit]
  dsimp only [F₀] at h1_eq
  rw [h1_eq]
  have hlift := liftSubtree_conj_branchCount lits₁ 0 1 []
    (fun γ => canonTree (constChain2 emptyRestr)
      (((sec9Formula m).restrict (singleRestr 0 false)).restrict (ordToRestr γ))) hnd₁
  rw [hlift]
  simp only [List.nil_append]
  have hsum1 : ∑ bits ∈ boolLists lits₁.length,
      (canonTree (constChain2 emptyRestr)
        (((sec9Formula m).restrict (singleRestr 0 false)).restrict
          (ordToRestr ((lits₁.map (·.var)).zip bits)))).branchCount =
      ∑ _bits ∈ boolLists lits₁.length, 1 := by
    apply Finset.sum_congr rfl; intro bits hbits
    have hlen_bits : bits.length = m + 1 := by
      simpa [lits₁, yZeroLits] using mem_boolLists.mp hbits
    have hfeq :
        ((sec9Formula m).restrict (singleRestr 0 false)).restrict
          (ordToRestr ((lits₁.map (·.var)).zip bits)) =
        (sec9Formula m).restrict (ordToRestr ([(0, false)] ++ (lits₁.map (·.var)).zip bits)) := by
      rw [RegFormula.restrict_restrict,
        show singleRestr (0 : Fin (m + 2)) false = ordToRestr [(0, false)] from rfl,
        ordToRestr_append]
    rw [hfeq]
    let yBits := bits.take m
    have hy_len : yBits.length = m := by simp [yBits, hlen_bits]
    have hmap_var : lits₁.map (·.var) = yVars m ++ [1] := by
      simp [lits₁, yZeroLits_map_var]
    have h0_mem : ordToRestr ([(0, false)] ++ (lits₁.map (·.var)).zip bits) 0 = some false := by
      simp [ordToRestr]
    have h1_mem : ∃ b₁, ordToRestr ([(0, false)] ++ (lits₁.map (·.var)).zip bits) 1 = some b₁ := by
      refine ⟨bits[m]'(by omega), ?_⟩
      rw [ordToRestr_append, hmap_var]
      simp only [ordToRestr, refineRestr, Function.update_of_ne h10, emptyRestr]
      have hz := ordToRestr_zip_get (yVars m ++ [1]) bits m (by simp [yVars]) (by
        rw [← hmap_var]; exact hnd₁) (by simp [yVars, hlen_bits])
      have hgetm : (yVars m ++ [1])[m]'(by simp [yVars]) = 1 := by simp [yVars]
      rw [hgetm] at hz
      simp [hz]
    refine sec9Formula_eval_after_assign m _ h0_mem h1_mem yBits hy_len (fun j => ?_)
    have hne0j : (⟨j.val + 2, by omega⟩ : Fin (m + 2)) ≠ 0 :=
      Fin.ne_of_val_ne (by simp)
    rw [ordToRestr_append, hmap_var]
    simp only [ordToRestr, refineRestr, Function.update_of_ne hne0j, emptyRestr]
    have hz := ordToRestr_zip_get (yVars m ++ [1]) bits j.val (by simp [yVars])
      (by rw [← hmap_var]; exact hnd₁) (by simp [yVars, hlen_bits])
    have hgetj : (yVars m ++ [1])[j.val]'(by simp [yVars]) = ⟨j.val + 2, by omega⟩ := by
      simp [yVars, List.getElem_append_left]
    rw [hgetj] at hz
    simp [yBits, hz, List.getElem_take]
  rw [hsum1, Finset.sum_const, card_boolLists, nsmul_eq_mul, mul_one]
  simp [lits₁, yZeroLits]

end PNP.Rossman19CanonicalTreeUnpackCore
