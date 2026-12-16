/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.HelmiHPW11TimestampModelCore

/-!
# Long-Lived and One-Shot Timestamp Space Lower Bounds (Helmi–Higham–Pacheco–Woelfel, 2011/2014)

Complete pure-`ℕ` formalization of the two covering lower bounds from Sections 3 and 4 of:
- Maryam Helmi, Lisa Higham, Eduardo Pacheco, and Philipp Woelfel,
  *The Space Complexity of Long-lived and One-Shot Timestamp Implementations*,
  PODC 2011 (`doi:10.1145/1993806.1993826`), *Journal of the ACM* 2014
  (`doi:10.1145/2559904`), full manuscript `arXiv:1103.5794v2`.

## Contents

1. **Covering Witnesses, Signatures, and First-Write Truncation (`CoveringWitness`,
   `exists_first_write_outside`):**
   - Concrete covering assignments assigning each covering process a single poised write `(r, ch)`
     together with its `ValidGetTSCount` budget preservation, yielding exact register cover counts,
     pairwise-disjoint block-write extraction, and prefix truncation at the earliest write outside
     a covered register set `R`.
2. **Long-Lived Lower Bound — Section 3 (`lemma_3_1`, `lemma_3_2`,
   `theorem_1_1_long_lived_lower_bound`):**
   - `(3, k)`-configurations, `4^m`-pigeonhole repetition of covering signatures (`Lemma 3.1`),
     inductive construction of `(3, k)`-configurations for all `0 ≤ k ≤ ⌊n / 2⌋` (`Lemma 3.2`),
     and `Theorem 1.1`: every non-deterministic solo-terminating long-lived unbounded timestamp
     implementation on `n` processes requires at least `⌈⌊n / 2⌋ / 3⌉ ≥ ⌊n / 6⌋` registers.
3. **Sorting-Free Stepped-Diagonal Invariants & Section 4 Refutations (`Constrained`,
   `StrictConstrained`, `section4_strict_ineq_refuted`):**
   - Exact finite-set characterization of `ℓ`-constrained covering counts without sorting or
     permutations, triangular sum upper bounds, one-step bump preservation, and explicit refutation
     of the published strict `<` / `>` inequalities at `ν_k = 1, ℓ_k = m` (repaired to weak `≤`/`≥`).
4. **One-Shot Lower Bound — Section 4 (`lemma_4_1`, `theorem_1_2_one_shot_lower_bound`):**
   - Inductive `Lemma 4.1` returning explicit block-structured solo schedules pausing `|U| - 1`
     idle processes outside `R` with `|σ| ≥ ⌊|U| / 2⌋ ≥ |σ'|`.
   - Full stepped-diagonal induction proving `|idle(C_last)| ≥ 2` via exact telescoping identity
     and `δ ≤ Nat.log 2 n - 1`, yielding `Theorem 1.2`: for every `n ≥ 3`, every non-deterministic
     solo-terminating one-shot unbounded timestamp implementation requires at least
     `Nat.sqrt (2 * n) - Nat.log 2 n - 1` registers.
-/

set_option autoImplicit false

namespace PNP.HelmiHPW11CoveringLowerBounds

open PNP.ChenWei16RegisterModelCore
open PNP.IRT22AnonElectionModelCore
open PNP.HelmiHPW11TimestampModelCore
open PNP.HelmiHPW11TimestampModelCore.TimestampSys

/-! ## Section 1: Covering Witnesses, Prefix Truncation, and Block-Write Extraction -/

/-- Prefix monotonicity of `ValidGetTSCount`: if `σ₁ ++ σ₂` is valid under `limit`, then its
prefix `σ₁` is also valid. -/
theorem validGetTSCount_prefix {n m : ℕ} {V S TS Choice : Type}
    (sys : TimestampSys n m V S TS Choice) {limit : Option ℕ}
    {σ₁ σ₂ : ResolvedSched n Choice}
    (h : sys.ValidGetTSCount limit (σ₁ ++ σ₂)) :
    sys.ValidGetTSCount limit σ₁ := by
  cases limit with
  | none => trivial
  | some k =>
      intro p
      have hp := h p
      change countInvokeGetTS (sys.trace sys.initConfig (σ₁ ++ σ₂)) p ≤ k at hp
      rw [trace_append, countInvokeGetTS_append] at hp
      change countInvokeGetTS (sys.trace sys.initConfig σ₁) p ≤ k
      omega

/-- Prefix truncation at the earliest write outside `R`: if `(C; σ)` does not write solely inside
`R`, then `σ = α ++ [st] ++ β` where `(C; α)` writes only in `R` and `st` is a poised write to
some register `r ∉ R` in `exec C α`. -/
theorem exists_first_write_outside {n m : ℕ} {V S TS Choice : Type}
    (sys : TimestampSys n m V S TS Choice) (C : Config n m V S)
    {R : Finset (Fin m)} {σ : ResolvedSched n Choice}
    (hnot : ¬ sys.WritesOnlyIn C R σ) :
    ∃ (α β : ResolvedSched n Choice) (st : SchedStep n Choice) (r : Fin m),
      σ = α ++ [st] ++ β ∧
      sys.WritesOnlyIn C R α ∧
      r ∉ R ∧
      sys.PoisedWrite (sys.exec C α) st.1 st.2 r := by
  induction σ generalizing C with
  | nil => exact False.elim (hnot (sys.WritesOnlyIn_nil C R))
  | cons st σ ih =>
      by_cases hhead : ∃ r, r ∉ R ∧ sys.PoisedWrite C st.1 st.2 r
      · obtain ⟨r, hr, hpw⟩ := hhead
        exact ⟨[], σ, st, r, rfl, sys.WritesOnlyIn_nil C R, hr, hpw⟩
      · have hhead_in : ∀ r v, (sys.step st.1 (C.state st.1) st.2).memOp = some (r, .write v) →
            r ∈ R := by
          intro r v hop
          by_contra hr
          exact hhead ⟨r, hr, v, hop⟩
        have htail_not : ¬ sys.WritesOnlyIn (sys.execOne C st) R σ := by
          intro htail
          apply hnot
          intro e he r v hop
          rcases List.mem_cons.1 he with rfl | he
          · exact hhead_in r v hop
          · exact htail e he r v hop
        obtain ⟨α, β, st', r, hEq, hwo, hr, hpw⟩ := ih (sys.execOne C st) htail_not
        refine ⟨st :: α, β, st', r, by simp [hEq], ?_, hr, ?_⟩
        · intro e he r' v' hop'
          rcases List.mem_cons.1 he with rfl | he
          · exact hhead_in r' v' hop'
          · exact hwo e he r' v' hop'
        · simpa [exec] using hpw

/-- A concrete covering witness at reachable schedule `σ₀` (configuration `C = exec initConfig σ₀`),
mapping each covering process in `P` to a single concrete poised write `(r, ch)` whose execution
respects the `getTS` budget `limit`. -/
structure CoveringWitness {n m : ℕ} {V S TS Choice : Type}
    (sys : TimestampSys n m V S TS Choice) (limit : Option ℕ)
    (σ₀ : ResolvedSched n Choice) (P : Finset (Fin n)) where
  -- Partial assignment of processes to `(register, choice)` poised write pairs.
  cov : Fin n → Option (Fin m × Choice)
  -- Only processes in `P` are assigned.
  dom_sub : ∀ p rc, cov p = some rc → p ∈ P
  -- Every assigned `(r, ch)` is a genuine poised write to `r` in `exec initConfig σ₀`.
  poised : ∀ p r ch, cov p = some (r, ch) →
    sys.PoisedWrite (sys.exec sys.initConfig σ₀) p ch r
  -- Executing `(p, ch)` respects the per-process `getTS` invocation limit.
  budget : ∀ p r ch, cov p = some (r, ch) →
    match limit with
    | none => True
    | some k =>
        countInvokeGetTS (sys.trace sys.initConfig σ₀) p +
          (if (sys.step p ((sys.exec sys.initConfig σ₀).state p) ch).event.isInvokeGetTS
           then 1 else 0) ≤ k

namespace CoveringWitness

variable {n m : ℕ} {V S TS Choice : Type}
variable {sys : TimestampSys n m V S TS Choice} {limit : Option ℕ}
variable {σ₀ : ResolvedSched n Choice} {P : Finset (Fin n)}

/-- Domain of processes assigned by a covering witness. -/
def dom (w : CoveringWitness sys limit σ₀ P) : Finset (Fin n) :=
  Finset.univ.filter (fun p => (w.cov p).isSome)

/-- Processes assigned by `w` to cover register `r`. -/
def coverers (w : CoveringWitness sys limit σ₀ P) (r : Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun p => (w.cov p).map Prod.fst = some r)

/-- Number of processes covering register `r` under witness `w`. -/
def coverCount (w : CoveringWitness sys limit σ₀ P) (r : Fin m) : ℕ :=
  (w.coverers r).card

/-- Membership in `dom` is equivalent to `cov p` being `some`. -/
theorem mem_dom_iff (w : CoveringWitness sys limit σ₀ P) (p : Fin n) :
    p ∈ w.dom ↔ ∃ r ch, w.cov p = some (r, ch) := by
  simp only [dom, Finset.mem_filter, Finset.mem_univ, true_and]
  cases h : w.cov p with
  | none => simp
  | some rc => rcases rc with ⟨r, ch⟩; simp

/-- Every process in `dom w` belongs to `P`. -/
theorem dom_subset (w : CoveringWitness sys limit σ₀ P) : w.dom ⊆ P := by
  intro p hp
  obtain ⟨r, ch, hcov⟩ := (w.mem_dom_iff p).1 hp
  exact w.dom_sub p (r, ch) hcov

/-- Membership in `coverers w r`. -/
theorem mem_coverers_iff (w : CoveringWitness sys limit σ₀ P) (r : Fin m) (p : Fin n) :
    p ∈ w.coverers r ↔ ∃ ch, w.cov p = some (r, ch) := by
  simp only [coverers, Finset.mem_filter, Finset.mem_univ, true_and]
  cases h : w.cov p with
  | none => simp
  | some rc =>
      rcases rc with ⟨r', ch⟩
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro rfl; exact ⟨ch, rfl, rfl⟩
      · rintro ⟨_, hr, _⟩; exact hr

/-- Coverers of distinct registers are disjoint. -/
theorem coverers_disjoint (w : CoveringWitness sys limit σ₀ P) {r₁ r₂ : Fin m} (hne : r₁ ≠ r₂) :
    Disjoint (w.coverers r₁) (w.coverers r₂) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  obtain ⟨ch₁, hc1⟩ := (w.mem_coverers_iff r₁ p).1 h1
  obtain ⟨ch₂, hc2⟩ := (w.mem_coverers_iff r₂ p).1 h2
  rw [hc1] at hc2
  exact hne (congrArg Prod.fst (Option.some.inj hc2))

/-- Decidable predicate testing whether `w.cov p` targets a register in `S`. -/
def targetsIn (w : CoveringWitness sys limit σ₀ P) (S : Finset (Fin m)) (p : Fin n) : Bool :=
  match w.cov p with
  | some (r, _) => decide (r ∈ S)
  | none => false

/-- The sets `coverers w r` over `r ∈ S` partition `{p | w.targetsIn S p = true}`. -/
theorem sum_coverCount_eq_card_filter (w : CoveringWitness sys limit σ₀ P) (S : Finset (Fin m)) :
    ∑ r ∈ S, w.coverCount r = (Finset.univ.filter (fun p => w.targetsIn S p = true)).card := by
  have hdisj : (S : Set (Fin m)).PairwiseDisjoint w.coverers := by
    intro r₁ _ r₂ _ hne
    exact w.coverers_disjoint hne
  have hunion : S.biUnion w.coverers = Finset.univ.filter (fun p => w.targetsIn S p = true) := by
    ext p
    rw [Finset.mem_biUnion, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, mem_coverers_iff, targetsIn]
    cases hcov : w.cov p with
    | none => simp
    | some rc =>
        rcases rc with ⟨r, ch⟩
        simp only [Option.some.injEq, Prod.mk.injEq, decide_eq_true_eq]
        constructor
        · rintro ⟨r', hr'S, _, rfl, _⟩; exact hr'S
        · intro hrS; exact ⟨r, hrS, ch, rfl, rfl⟩
  rw [← hunion, Finset.card_biUnion hdisj]
  rfl

/-- Total number of covering processes equals the sum of cover counts across all registers. -/
theorem sum_coverCount_univ (w : CoveringWitness sys limit σ₀ P) :
    ∑ r : Fin m, w.coverCount r = w.dom.card := by
  rw [w.sum_coverCount_eq_card_filter Finset.univ]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, targetsIn, dom]
  cases w.cov p with
  | none => simp
  | some rc => rcases rc with ⟨r, ch⟩; simp

/-- Extract `3` pairwise-disjoint block-writes covering a register set `R` whenever every register
in `R` has `coverCount ≥ 3`, with each block-write having `ValidGetTSCount` and size `|R|`. -/
theorem extract_three_blockWrites (w : CoveringWitness sys limit σ₀ P)
    (hv₀ : sys.ValidGetTSCount limit σ₀) {R : Finset (Fin m)}
    (hge3 : ∀ r ∈ R, 3 ≤ w.coverCount r) :
    ∃ (B₀ B₁ B₂ : Finset (Fin n)) (π₀ π₁ π₂ : ResolvedSched n Choice),
      B₀ ⊆ w.dom ∧ B₁ ⊆ w.dom ∧ B₂ ⊆ w.dom ∧
      Disjoint B₀ B₁ ∧ Disjoint B₀ B₂ ∧ Disjoint B₁ B₂ ∧
      B₀.card = R.card ∧ B₁.card = R.card ∧ B₂.card = R.card ∧
      (∀ r ∈ R, (w.coverers r ∩ B₀).card = 1 ∧ (w.coverers r ∩ B₁).card = 1 ∧
        (w.coverers r ∩ B₂).card = 1) ∧
      (∀ r, r ∉ R → Disjoint (w.coverers r) B₀ ∧ Disjoint (w.coverers r) B₁ ∧
        Disjoint (w.coverers r) B₂) ∧
      sys.IsBlockWrite (sys.exec sys.initConfig σ₀) B₀ R π₀ ∧
      sys.IsBlockWrite (sys.exec sys.initConfig σ₀) B₁ R π₁ ∧
      sys.IsBlockWrite (sys.exec sys.initConfig σ₀) B₂ R π₂ ∧
      sys.ValidGetTSCount limit (σ₀ ++ π₀) ∧
      sys.ValidGetTSCount limit (σ₀ ++ π₁) ∧
      sys.ValidGetTSCount limit (σ₀ ++ π₂) := by
  have hpick : ∀ r : Fin m, r ∈ R →
      ∃ p₀ p₁ p₂ : Fin n, ∃ ch₀ ch₁ ch₂ : Choice,
        p₀ ≠ p₁ ∧ p₀ ≠ p₂ ∧ p₁ ≠ p₂ ∧
        w.cov p₀ = some (r, ch₀) ∧ w.cov p₁ = some (r, ch₁) ∧ w.cov p₂ = some (r, ch₂) := by
    intro r hr
    have hc : 3 ≤ (w.coverers r).card := hge3 r hr
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.1 (by omega : 0 < (w.coverers r).card)
    have hc1 : 2 ≤ ((w.coverers r).erase p₀).card := by
      rw [Finset.card_erase_of_mem hp₀]; omega
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.1 (by omega : 0 < ((w.coverers r).erase p₀).card)
    have hc2 : 1 ≤ (((w.coverers r).erase p₀).erase p₁).card := by
      rw [Finset.card_erase_of_mem hp₁]; omega
    obtain ⟨p₂, hp₂⟩ := Finset.card_pos.1 (by omega : 0 < (((w.coverers r).erase p₀).erase p₁).card)
    have hp₁_ne : p₁ ≠ p₀ := (Finset.mem_erase.1 hp₁).1
    have hp₁_mem : p₁ ∈ w.coverers r := (Finset.mem_erase.1 hp₁).2
    have hp₂_ne1 : p₂ ≠ p₁ := (Finset.mem_erase.1 hp₂).1
    have hp₂_ne0 : p₂ ≠ p₀ := (Finset.mem_erase.1 (Finset.mem_erase.1 hp₂).2).1
    have hp₂_mem : p₂ ∈ w.coverers r := (Finset.mem_erase.1 (Finset.mem_erase.1 hp₂).2).2
    obtain ⟨ch₀, hc₀⟩ := (w.mem_coverers_iff r p₀).1 hp₀
    obtain ⟨ch₁, hc₁⟩ := (w.mem_coverers_iff r p₁).1 hp₁_mem
    obtain ⟨ch₂, hc₂⟩ := (w.mem_coverers_iff r p₂).1 hp₂_mem
    exact ⟨p₀, p₁, p₂, ch₀, ch₁, ch₂, hp₁_ne.symm, hp₂_ne0.symm, hp₂_ne1.symm, hc₀, hc₁, hc₂⟩
  have hbuild : ∀ (f : (r : Fin m) → r ∈ R → Fin n × Choice),
      (∀ r hr, w.cov (f r hr).1 = some (r, (f r hr).2)) →
      ∃ (B : Finset (Fin n)) (π : ResolvedSched n Choice),
        (∀ p, p ∈ B ↔ ∃ r hr, (f r hr).1 = p) ∧
        B ⊆ w.dom ∧ B.card = R.card ∧
        (∀ r ∈ R, (w.coverers r ∩ B).card = 1) ∧
        (∀ r, r ∉ R → Disjoint (w.coverers r) B) ∧
        sys.IsBlockWrite (sys.exec sys.initConfig σ₀) B R π ∧
        sys.ValidGetTSCount limit (σ₀ ++ π) := by
    intro f hf
    let B : Finset (Fin n) := R.attach.image (fun x => (f x.1 x.2).1)
    let π : ResolvedSched n Choice := R.attach.toList.map (fun x => f x.1 x.2)
    have hfinj : ∀ x y : {r // r ∈ R}, (f x.1 x.2).1 = (f y.1 y.2).1 → x = y := by
      intro x y heq
      have h1 := hf x.1 x.2
      have h2 := hf y.1 y.2
      rw [heq] at h1; rw [h1] at h2
      exact Subtype.ext (congrArg Prod.fst (Option.some.inj h2))
    have hmemB : ∀ p, p ∈ B ↔ ∃ r hr, (f r hr).1 = p := by
      intro p
      simp only [B, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    have hsub : B ⊆ w.dom := by
      intro p hp
      obtain ⟨r, hr, rfl⟩ := (hmemB p).1 hp
      exact (w.mem_dom_iff _).2 ⟨r, (f r hr).2, hf r hr⟩
    have hcardB : B.card = R.card := by
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_attach]
    have hinter : ∀ r ∈ R, (w.coverers r ∩ B).card = 1 := by
      intro r hr
      have heq : w.coverers r ∩ B = {(f r hr).1} := by
        ext p
        simp only [Finset.mem_inter, Finset.mem_singleton, hmemB, mem_coverers_iff]
        constructor
        · rintro ⟨⟨ch, hcov⟩, ⟨r', hr', rfl⟩⟩
          have h2 := hf r' hr'; rw [hcov] at h2
          have hrr : r = r' := congrArg Prod.fst (Option.some.inj h2)
          subst hrr; rfl
        · rintro rfl; exact ⟨⟨(f r hr).2, hf r hr⟩, ⟨r, hr, rfl⟩⟩
      rw [heq, Finset.card_singleton]
    have hdisj_out : ∀ r, r ∉ R → Disjoint (w.coverers r) B := by
      intro r hr
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨ch, hcov⟩ := (w.mem_coverers_iff r p).1 hp1
      obtain ⟨r', hr', rfl⟩ := (hmemB p).1 hp2
      have h2 := hf r' hr'; rw [hcov] at h2
      have hrr : r = r' := congrArg Prod.fst (Option.some.inj h2)
      exact hr (hrr ▸ hr')
    have hnd : (π.map Prod.fst).Nodup := by
      have hmap : π.map Prod.fst = R.attach.toList.map (fun x => (f x.1 x.2).1) := by
        simp [π, List.map_map]
      rw [hmap]
      exact (Finset.nodup_toList R.attach).map hfinj
    have hbw : sys.IsBlockWrite (sys.exec sys.initConfig σ₀) B R π := {
      onlyInB := fun st hst => by
        rcases List.mem_map.1 hst with ⟨x, _, rfl⟩
        exact (hmemB _).2 ⟨x.1, x.2, rfl⟩
      nodupProcs := hnd
      writesInR := fun st hst => by
        rcases List.mem_map.1 hst with ⟨x, _, rfl⟩
        exact ⟨x.1, x.2, w.poised (f x.1 x.2).1 x.1 (f x.1 x.2).2 (hf x.1 x.2)⟩
      coversR := fun r hr =>
        ⟨f r hr, List.mem_map.2 ⟨⟨r, hr⟩, Finset.mem_toList.2 (Finset.mem_attach _ _), rfl⟩,
          w.poised _ r _ (hf r hr)⟩
    }
    have hval : sys.ValidGetTSCount limit (σ₀ ++ π) := by
      cases limit with
      | none => trivial
      | some k =>
          intro p
          change countInvokeGetTS (sys.trace sys.initConfig (σ₀ ++ π)) p ≤ k
          rw [trace_append, countInvokeGetTS_append]
          have hcnt : ∀ (C' : Config n m V S) (l : ResolvedSched n Choice),
              (l.map Prod.fst).Nodup →
              (∀ st ∈ l, ∃ r, sys.PoisedWrite C' st.1 st.2 r) →
              (p ∉ l.map Prod.fst → countInvokeGetTS (sys.trace C' l) p = 0) ∧
              (∀ ch, (p, ch) ∈ l → countInvokeGetTS (sys.trace C' l) p =
                if (sys.step p (C'.state p) ch).event.isInvokeGetTS then 1 else 0) := by
            intro C' l
            induction l generalizing C' with
            | nil => intro _ _; exact ⟨fun _ => rfl, fun _ h => by cases h⟩
            | cons st l ih =>
                intro hnd' hpw'
                simp only [List.map_cons, List.nodup_cons] at hnd'
                have hpw_tail : ∀ x ∈ l, ∃ r, sys.PoisedWrite (sys.execOne C' st) x.1 x.2 r := by
                  intro x hx
                  have hne : x.1 ≠ st.1 := fun heq => hnd'.1 (heq ▸ List.mem_map_of_mem hx)
                  obtain ⟨r, v, hop⟩ := hpw' x (List.mem_cons_of_mem st hx)
                  exact ⟨r, v, by rwa [sys.execOne_state_ne C' st hne]⟩
                obtain ⟨hnot_t, hmem_t⟩ := ih (sys.execOne C' st) hnd'.2 hpw_tail
                constructor
                · intro hnot
                  simp only [List.map_cons, List.mem_cons, not_or] at hnot
                  have hbeq : (st.1 == p) = false := beq_eq_false_iff_ne.2 (Ne.symm hnot.1)
                  simp only [countInvokeGetTS, trace, List.filter_cons, traceOne, hbeq,
                    Bool.false_and]
                  exact hnot_t hnot.2
                · intro ch hmem
                  rcases List.mem_cons.1 hmem with heq | htail
                  · subst heq
                    have hbeq : (p == p) = true := beq_self_eq_true p
                    have htail0 : countInvokeGetTS (sys.trace (sys.execOne C' (p, ch)) l) p = 0 :=
                      hnot_t hnd'.1
                    simp only [countInvokeGetTS, trace, List.filter_cons, traceOne, hbeq,
                      Bool.true_and]
                    cases hev : (sys.step p (C'.state p) ch).event.isInvokeGetTS with
                    | false => simpa [countInvokeGetTS] using htail0
                    | true =>
                        simp only [↓reduceIte, List.length_cons]
                        have h0 : (List.filter (fun e => e.proc == p && e.event.isInvokeGetTS)
                            (sys.trace (sys.execOne C' (p, ch)) l)).length = 0 := htail0
                        omega
                  · have hne : st.1 ≠ p := fun heq =>
                      hnd'.1 (heq ▸ List.mem_map.2 ⟨(p, ch), htail, rfl⟩)
                    have hbeq : (st.1 == p) = false := beq_eq_false_iff_ne.2 hne
                    simp only [countInvokeGetTS, trace, List.filter_cons, traceOne, hbeq,
                      Bool.false_and]
                    have ht := hmem_t ch htail
                    rw [sys.execOne_state_ne C' st hne.symm] at ht
                    exact ht
          have hpw_π : ∀ st ∈ π, ∃ r, sys.PoisedWrite (sys.exec sys.initConfig σ₀) st.1 st.2 r :=
            fun st hst => let ⟨r, _, hpw⟩ := hbw.writesInR st hst; ⟨r, hpw⟩
          obtain ⟨hnot, hmem⟩ := hcnt (sys.exec sys.initConfig σ₀) π hnd hpw_π
          by_cases hp : p ∈ π.map Prod.fst
          · rcases List.mem_map.1 hp with ⟨st, hst, rfl⟩
            rcases List.mem_map.1 hst with ⟨x, _, rfl⟩
            have hcnt_p := hmem (f x.1 x.2).2 hst
            have hbud := w.budget (f x.1 x.2).1 x.1 (f x.1 x.2).2 (hf x.1 x.2)
            rw [hcnt_p]; exact hbud
          · rw [hnot hp]
            have hv0p := hv₀ p
            change countInvokeGetTS (sys.trace sys.initConfig σ₀) p ≤ k at hv0p
            omega
    exact ⟨B, π, hmemB, hsub, hcardB, hinter, hdisj_out, hbw, hval⟩
  choose p₀ p₁ p₂ ch₀ ch₁ ch₂ h01 h02 h12 hc0 hc1 hc2 using hpick
  obtain ⟨B₀, π₀, hm0, hsub0, hcard0, hi0, hd0, hbw0, hv0⟩ :=
    hbuild (fun r hr => (p₀ r hr, ch₀ r hr)) hc0
  obtain ⟨B₁, π₁, hm1, hsub1, hcard1, hi1, hd1, hbw1, hv1⟩ :=
    hbuild (fun r hr => (p₁ r hr, ch₁ r hr)) hc1
  obtain ⟨B₂, π₂, hm2, hsub2, hcard2, hi2, hd2, hbw2, hv2⟩ :=
    hbuild (fun r hr => (p₂ r hr, ch₂ r hr)) hc2
  have hdisj : ∀ (f₁ f₂ : (r : Fin m) → r ∈ R → Fin n) (B_a B_b : Finset (Fin n)),
      (∀ p, p ∈ B_a ↔ ∃ r hr, f₁ r hr = p) →
      (∀ p, p ∈ B_b ↔ ∃ r hr, f₂ r hr = p) →
      (∀ r hr, f₁ r hr ≠ f₂ r hr) →
      (∀ r hr, f₁ r hr ∈ w.coverers r) →
      (∀ r hr, f₂ r hr ∈ w.coverers r) →
      Disjoint B_a B_b := by
    intro f₁ f₂ B_a B_b hma hmb hne h1 h2
    rw [Finset.disjoint_left]
    intro p hpa hpb
    obtain ⟨r₁, hr₁, rfl⟩ := (hma p).1 hpa
    obtain ⟨r₂, hr₂, heq⟩ := (hmb _).1 hpb
    by_cases hrr : r₁ = r₂
    · subst hrr; exact hne r₁ hr₁ heq.symm
    · exact Finset.disjoint_left.1 (w.coverers_disjoint hrr) (h1 r₁ hr₁) (heq ▸ h2 r₂ hr₂)
  have hB01 : Disjoint B₀ B₁ := hdisj p₀ p₁ B₀ B₁ hm0 hm1 h01
    (fun r hr => (w.mem_coverers_iff r _).2 ⟨ch₀ r hr, hc0 r hr⟩)
    (fun r hr => (w.mem_coverers_iff r _).2 ⟨ch₁ r hr, hc1 r hr⟩)
  have hB02 : Disjoint B₀ B₂ := hdisj p₀ p₂ B₀ B₂ hm0 hm2 h02
    (fun r hr => (w.mem_coverers_iff r _).2 ⟨ch₀ r hr, hc0 r hr⟩)
    (fun r hr => (w.mem_coverers_iff r _).2 ⟨ch₂ r hr, hc2 r hr⟩)
  have hB12 : Disjoint B₁ B₂ := hdisj p₁ p₂ B₁ B₂ hm1 hm2 h12
    (fun r hr => (w.mem_coverers_iff r _).2 ⟨ch₁ r hr, hc1 r hr⟩)
    (fun r hr => (w.mem_coverers_iff r _).2 ⟨ch₂ r hr, hc2 r hr⟩)
  exact ⟨B₀, B₁, B₂, π₀, π₁, π₂, hsub0, hsub1, hsub2, hB01, hB02, hB12,
    hcard0, hcard1, hcard2, fun r hr => ⟨hi0 r hr, hi1 r hr, hi2 r hr⟩,
    fun r hr => ⟨hd0 r hr, hd1 r hr, hd2 r hr⟩, hbw0, hbw1, hbw2, hv0, hv1, hv2⟩

end CoveringWitness

/-! ## Section 2: Long-Lived Lower Bound (`Section 3`: `Lemma 3.1`, `Lemma 3.2`, `Theorem 1.1`) -/

/-- A `(3, k)`-covering witness assigns `k` processes in `P` to registers such that every register
is covered by at most `3` processes. -/
def IsThreeKWitness {n m : ℕ} {V S TS Choice : Type}
    {sys : TimestampSys n m V S TS Choice} {σ₀ : ResolvedSched n Choice} {P : Finset (Fin n)}
    (w : CoveringWitness sys none σ₀ P) (k : ℕ) : Prop :=
  w.dom.card = k ∧ ∀ r : Fin m, w.coverCount r ≤ 3

/-- The set `R₃(C)` of registers covered by exactly `3` processes in a `(3, k)`-witness. -/
def threeCoveredRegs {n m : ℕ} {V S TS Choice : Type}
    {sys : TimestampSys n m V S TS Choice} {σ₀ : ResolvedSched n Choice} {P : Finset (Fin n)}
    (w : CoveringWitness sys none σ₀ P) : Finset (Fin m) :=
  Finset.univ.filter (fun r => w.coverCount r = 3)

/-- The finite signature `sig(C) : Fin m → Fin 4` of a `(3, k)`-witness. -/
def threeKSignature {n m : ℕ} {V S TS Choice : Type}
    {sys : TimestampSys n m V S TS Choice} {σ₀ : ResolvedSched n Choice} {P : Finset (Fin n)}
    {w : CoveringWitness sys none σ₀ P} {k : ℕ} (hw : IsThreeKWitness w k) : Fin m → Fin 4 :=
  fun r => ⟨w.coverCount r, Nat.lt_succ_of_le (hw.2 r)⟩

/-- Any `(3, k)`-configuration requires at least `⌈k / 3⌉` (and hence `⌊k / 3⌋`) registers. -/
theorem threeK_space_bound {n m : ℕ} {V S TS Choice : Type}
    {sys : TimestampSys n m V S TS Choice} {σ₀ : ResolvedSched n Choice} {P : Finset (Fin n)}
    {w : CoveringWitness sys none σ₀ P} {k : ℕ} (hw : IsThreeKWitness w k) :
    k ≤ 3 * m ∧ ceilDiv k 3 ≤ m ∧ k / 3 ≤ m := by
  have hsum : k ≤ 3 * m := by
    calc
      k = w.dom.card := hw.1.symm
      _ = ∑ r : Fin m, w.coverCount r := w.sum_coverCount_univ.symm
      _ ≤ ∑ _r : Fin m, 3 := Finset.sum_le_sum fun r _ => hw.2 r
      _ = 3 * m := by simp [Nat.mul_comm]
  refine ⟨hsum, (ceilDiv_le_iff (by decide)).2 (by omega), by omega⟩

/-- Complete pending operations of all processes in `P` via iterated `solo_finish_pending`,
reaching a fully quiescent configuration whenever all processes outside `P` are already quiescent. -/
theorem quiescent_completion_P {n m : ℕ} {V S TS Choice : Type}
    (impl : LongLivedTimestampImpl n m V S TS Choice)
    (σ₀ : ResolvedSched n Choice) (P : Finset (Fin n))
    (hout : ∀ q, q ∉ P → impl.sys.isQuiescent ((impl.sys.exec impl.sys.initConfig σ₀).state q)) :
    ∃ α : ResolvedSched n Choice,
      OnlyIn P α ∧ impl.sys.IsQuiescent (impl.sys.exec impl.sys.initConfig (σ₀ ++ α)) := by
  have haux : ∀ (L : List (Fin n)), (∀ p ∈ L, p ∈ P) →
      ∃ α : ResolvedSched n Choice,
        OnlyIn P α ∧
        (∀ p ∈ L, impl.sys.isQuiescent ((impl.sys.exec impl.sys.initConfig (σ₀ ++ α)).state p)) ∧
        (∀ q, q ∉ P → impl.sys.isQuiescent ((impl.sys.exec impl.sys.initConfig (σ₀ ++ α)).state q)) := by
    intro L hLP
    induction L with
    | nil =>
        exact ⟨[], OnlyIn_nil P, (fun _ h => by cases h), by simpa using hout⟩
    | cons p L ih =>
        obtain ⟨α₁, hα₁P, hL_q, hout_q⟩ := ih (fun x hx => hLP x (List.mem_cons_of_mem p hx))
        obtain ⟨τ, hτp, _, hqp⟩ := impl.solo_finish_pending (σ₀ ++ α₁) trivial p
        have hpP : p ∈ P := hLP p List.mem_cons_self
        have hτP : OnlyIn P τ := OnlyIn_mono (Finset.singleton_subset_iff.2 hpP) hτp
        refine ⟨α₁ ++ τ, (OnlyIn_append P α₁ τ).2 ⟨hα₁P, hτP⟩, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · simpa [List.append_assoc] using hqp
          · by_cases hxp : x = p
            · subst hxp; simpa [List.append_assoc] using hqp
            · rw [← List.append_assoc, exec_append,
                  impl.sys.exec_state_of_not_mem _ hτp (by simpa using hxp)]
              exact hL_q x hx
        · intro q hq
          rw [← List.append_assoc, exec_append,
              impl.sys.exec_state_of_not_mem _ hτP hq]
          exact hout_q q hq
  obtain ⟨α, hαP, hPin, hPout⟩ := haux P.toList (fun p hp => Finset.mem_toList.1 hp)
  refine ⟨α, hαP, fun q => ?_⟩
  by_cases hq : q ∈ P
  · exact hPin q (Finset.mem_toList.2 hq)
  · exact hPout q hq

/-- Compact record for one node `E_i` in Lemma 3.1's `(3, k)`-chain. -/
private structure ThreeKNode {n m : ℕ} {V S TS Choice : Type}
    (impl : LongLivedTimestampImpl n m V S TS Choice) (σ_D : ResolvedSched n Choice)
    (P : Finset (Fin n)) (k : ℕ) where
  γ : ResolvedSched n Choice
  hγ : OnlyIn P γ
  w : CoveringWitness impl.sys none (σ_D ++ γ) P
  hw : IsThreeKWitness w k

/-- Compact record for one transition `E_i → E_{i+1}` in Lemma 3.1. -/
private structure ThreeKStep {n m : ℕ} {V S TS Choice : Type}
    {impl : LongLivedTimestampImpl n m V S TS Choice} {σ_D : ResolvedSched n Choice}
    {P : Finset (Fin n)} {k : ℕ} (cur : ThreeKNode impl σ_D P k) where
  B₀ : Finset (Fin n)
  B₁ : Finset (Fin n)
  B₂ : Finset (Fin n)
  π₀ : ResolvedSched n Choice
  π₁ : ResolvedSched n Choice
  π₂ : ResolvedSched n Choice
  tail : ResolvedSched n Choice
  htail : OnlyIn P tail
  hB0P : B₀ ⊆ P
  hB1P : B₁ ⊆ P
  hB2P : B₂ ⊆ P
  h01 : Disjoint B₀ B₁
  h02 : Disjoint B₀ B₂
  h12 : Disjoint B₁ B₂
  hbw0 : impl.sys.IsBlockWrite (impl.sys.exec impl.sys.initConfig (σ_D ++ cur.γ))
    B₀ (threeCoveredRegs cur.w) π₀
  hbw1 : impl.sys.IsBlockWrite (impl.sys.exec impl.sys.initConfig (σ_D ++ cur.γ))
    B₁ (threeCoveredRegs cur.w) π₁
  hbw2 : impl.sys.IsBlockWrite (impl.sys.exec impl.sys.initConfig (σ_D ++ cur.γ))
    B₂ (threeCoveredRegs cur.w) π₂
  nextNode : ThreeKNode impl σ_D P k
  hγ_next : nextNode.γ = cur.γ ++ (π₀ ++ π₁ ++ π₂ ++ tail)

-- Build one transition `ThreeKStep` from `cur`.
private noncomputable def makeThreeKStep {n m : ℕ} {V S TS Choice : Type}
    (impl : LongLivedTimestampImpl n m V S TS Choice)
    (P : Finset (Fin n)) (k : ℕ)
    (hreach : ∀ σ_D : ResolvedSched n Choice,
      impl.sys.IsQuiescent (impl.sys.exec impl.sys.initConfig σ_D) →
      ∃ (σ_P : ResolvedSched n Choice), OnlyIn P σ_P ∧
        ∃ w : CoveringWitness impl.sys none (σ_D ++ σ_P) P, IsThreeKWitness w k)
    (σ_D : ResolvedSched n Choice)
    (hD : impl.sys.IsQuiescent (impl.sys.exec impl.sys.initConfig σ_D))
    (cur : ThreeKNode impl σ_D P k) : ThreeKStep cur := by
  have hex : Nonempty (ThreeKStep cur) := by
    have hge3 : ∀ r ∈ threeCoveredRegs cur.w, 3 ≤ cur.w.coverCount r := fun r hr => by
      simp only [threeCoveredRegs, Finset.mem_filter, Finset.mem_univ, true_and] at hr; omega
    obtain ⟨B₀, B₁, B₂, π₀, π₁, π₂, hs0, hs1, hs2, h01, h02, h12, _, _, _, _, _,
      hbw0, hbw1, hbw2, _, _, _⟩ := cur.w.extract_three_blockWrites trivial hge3
    have hB0P : B₀ ⊆ P := Finset.Subset.trans hs0 cur.w.dom_subset
    have hB1P : B₁ ⊆ P := Finset.Subset.trans hs1 cur.w.dom_subset
    have hB2P : B₂ ⊆ P := Finset.Subset.trans hs2 cur.w.dom_subset
    have hpreP : OnlyIn P (cur.γ ++ π₀ ++ π₁ ++ π₂) := by
      simp only [OnlyIn_append]
      exact ⟨⟨⟨cur.hγ, OnlyIn_mono hB0P hbw0.onlyInB⟩, OnlyIn_mono hB1P hbw1.onlyInB⟩,
        OnlyIn_mono hB2P hbw2.onlyInB⟩
    have hout : ∀ q, q ∉ P → impl.sys.isQuiescent
        ((impl.sys.exec impl.sys.initConfig (σ_D ++ (cur.γ ++ π₀ ++ π₁ ++ π₂))).state q) := by
      intro q hq
      rw [exec_append, impl.sys.exec_state_of_not_mem _ hpreP hq]
      exact hD q
    obtain ⟨α, hαP, hquiesc⟩ := quiescent_completion_P impl (σ_D ++ (cur.γ ++ π₀ ++ π₁ ++ π₂)) P hout
    obtain ⟨δ, hδP, w', hw'⟩ := hreach _ hquiesc
    have hsched_eq : σ_D ++ (cur.γ ++ π₀ ++ π₁ ++ π₂) ++ α ++ δ =
        σ_D ++ (cur.γ ++ (π₀ ++ π₁ ++ π₂ ++ (α ++ δ))) := by
      simp [List.append_assoc]
    have hw'_tr : ∃ (w'' : CoveringWitness impl.sys none
        (σ_D ++ (cur.γ ++ (π₀ ++ π₁ ++ π₂ ++ (α ++ δ)))) P), IsThreeKWitness w'' k := by
      rw [← hsched_eq]; exact ⟨w', hw'⟩
    obtain ⟨w'', hw''⟩ := hw'_tr
    have hγ' : OnlyIn P (cur.γ ++ (π₀ ++ π₁ ++ π₂ ++ (α ++ δ))) := by
      simp only [OnlyIn_append]
      exact ⟨cur.hγ, ⟨⟨⟨OnlyIn_mono hB0P hbw0.onlyInB, OnlyIn_mono hB1P hbw1.onlyInB⟩,
        OnlyIn_mono hB2P hbw2.onlyInB⟩, ⟨hαP, hδP⟩⟩⟩
    exact ⟨{
      B₀ := B₀, B₁ := B₁, B₂ := B₂, π₀ := π₀, π₁ := π₁, π₂ := π₂, tail := α ++ δ
      htail := (OnlyIn_append P α δ).2 ⟨hαP, hδP⟩
      hB0P := hB0P, hB1P := hB1P, hB2P := hB2P, h01 := h01, h02 := h02, h12 := h12
      hbw0 := hbw0, hbw1 := hbw1, hbw2 := hbw2
      nextNode := ⟨cur.γ ++ (π₀ ++ π₁ ++ π₂ ++ (α ++ δ)), hγ', w'', hw''⟩
      hγ_next := rfl
    }⟩
  exact Classical.choice hex

/-- **Lemma 3.1 (HelmiHPW11 Section 3):** If from every reachable quiescent configuration `D`
there is a `P`-only schedule reaching a `(3, k)`-configuration, then from any reachable quiescent
configuration `D = exec initConfig σ_D` there exist `P`-only schedules `γ₀, η`, pairwise-disjoint
`B₀, B₁, B₂ ⊆ P`, and block-writes `π₀, π₁, π₂` covering `R₃(C₀)` in `C₀ = exec D γ₀` such that
`C₁ = exec C₀ (π₀ ++ π₁ ++ π₂ ++ η)` is also a `(3, k)`-configuration with `sig(C₀) = sig(C₁)`. -/
theorem lemma_3_1 {n m : ℕ} {V S TS Choice : Type}
    (impl : LongLivedTimestampImpl n m V S TS Choice)
    (P : Finset (Fin n)) (k : ℕ)
    (hreach : ∀ σ_D : ResolvedSched n Choice,
      impl.sys.IsQuiescent (impl.sys.exec impl.sys.initConfig σ_D) →
      ∃ (σ_P : ResolvedSched n Choice), OnlyIn P σ_P ∧
        ∃ w : CoveringWitness impl.sys none (σ_D ++ σ_P) P, IsThreeKWitness w k)
    (σ_D : ResolvedSched n Choice)
    (hD : impl.sys.IsQuiescent (impl.sys.exec impl.sys.initConfig σ_D)) :
    ∃ (γ₀ : ResolvedSched n Choice) (w₀ : CoveringWitness impl.sys none (σ_D ++ γ₀) P)
      (hw₀ : IsThreeKWitness w₀ k)
      (B₀ B₁ B₂ : Finset (Fin n)) (π₀ π₁ π₂ η : ResolvedSched n Choice)
      (w₁ : CoveringWitness impl.sys none (σ_D ++ γ₀ ++ (π₀ ++ π₁ ++ π₂ ++ η)) P)
      (hw₁ : IsThreeKWitness w₁ k),
      OnlyIn P γ₀ ∧ OnlyIn P η ∧
      B₀ ⊆ P ∧ B₁ ⊆ P ∧ B₂ ⊆ P ∧
      Disjoint B₀ B₁ ∧ Disjoint B₀ B₂ ∧ Disjoint B₁ B₂ ∧
      impl.sys.IsBlockWrite (impl.sys.exec impl.sys.initConfig (σ_D ++ γ₀))
        B₀ (threeCoveredRegs w₀) π₀ ∧
      impl.sys.IsBlockWrite (impl.sys.exec impl.sys.initConfig (σ_D ++ γ₀))
        B₁ (threeCoveredRegs w₀) π₁ ∧
      impl.sys.IsBlockWrite (impl.sys.exec impl.sys.initConfig (σ_D ++ γ₀))
        B₂ (threeCoveredRegs w₀) π₂ ∧
      threeKSignature hw₀ = threeKSignature hw₁ := by
  have hbase_ne : Nonempty (ThreeKNode impl σ_D P k) := by
    obtain ⟨γ0, hγ0, w0, hw0⟩ := hreach σ_D hD
    exact ⟨⟨γ0, hγ0, w0, hw0⟩⟩
  let baseNode : ThreeKNode impl σ_D P k := Classical.choice hbase_ne
  let seq : ℕ → ThreeKNode impl σ_D P k := fun i =>
    Nat.recOn i baseNode (fun _ cur => (makeThreeKStep impl P k hreach σ_D hD cur).nextNode)
  have hprefix : ∀ i d, ∃ δ : ResolvedSched n Choice,
      OnlyIn P δ ∧ (seq (i + d)).γ = (seq i).γ ++ δ := by
    intro i d
    induction d with
    | zero => exact ⟨[], OnlyIn_nil P, by simp⟩
    | succ d ih =>
        obtain ⟨δ₁, hδ₁, hEq1⟩ := ih
        let st := makeThreeKStep impl P k hreach σ_D hD (seq (i + d))
        have hstepP : OnlyIn P (st.π₀ ++ st.π₁ ++ st.π₂ ++ st.tail) := by
          simp only [OnlyIn_append]
          exact ⟨⟨⟨OnlyIn_mono st.hB0P st.hbw0.onlyInB, OnlyIn_mono st.hB1P st.hbw1.onlyInB⟩,
            OnlyIn_mono st.hB2P st.hbw2.onlyInB⟩, st.htail⟩
        refine ⟨δ₁ ++ (st.π₀ ++ st.π₁ ++ st.π₂ ++ st.tail), (OnlyIn_append P _ _).2 ⟨hδ₁, hstepP⟩, ?_⟩
        have hEq2 : (seq (i + d + 1)).γ = (seq (i + d)).γ ++ (st.π₀ ++ st.π₁ ++ st.π₂ ++ st.tail) :=
          st.hγ_next
        rw [Nat.add_succ, hEq2, hEq1, List.append_assoc]
  let N := Fintype.card (Fin m → Fin 4)
  let sigOf : Fin (N + 1) → (Fin m → Fin 4) := fun i => threeKSignature (seq i.1).hw
  have hnot_inj : ¬ Function.Injective sigOf := by
    intro hinj
    have h1 : (Finset.univ.image sigOf).card = N + 1 := by
      rw [Finset.card_image_of_injective _ hinj]; simp
    have h2 : (Finset.univ.image sigOf).card ≤ N := by
      calc (Finset.univ.image sigOf).card ≤ (Finset.univ : Finset (Fin m → Fin 4)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = N := rfl
    omega
  have hex_dup : ∃ a b : Fin (N + 1), a ≠ b ∧ sigOf a = sigOf b := by
    by_contra h; push Not at h
    exact hnot_inj fun a b hab => by by_contra hne; exact h a b hne hab
  obtain ⟨a, b, hne, hsig_eq⟩ := hex_dup
  have hordered : ∃ i j : ℕ, i < j ∧ threeKSignature (seq i).hw = threeKSignature (seq j).hw := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨a.1, b.1, hlt, hsig_eq⟩
    · exact ⟨b.1, a.1, hgt, hsig_eq.symm⟩
  obtain ⟨i, j, hij, hsig⟩ := hordered
  let st := makeThreeKStep impl P k hreach σ_D hD (seq i)
  obtain ⟨δ, hδP, hEq_tail⟩ := hprefix (i + 1) (j - (i + 1))
  have hj_eq : i + 1 + (j - (i + 1)) = j := by omega
  rw [hj_eq] at hEq_tail
  have hEq_step : (seq (i + 1)).γ = (seq i).γ ++ (st.π₀ ++ st.π₁ ++ st.π₂ ++ st.tail) := st.hγ_next
  rw [hEq_step] at hEq_tail
  have hEq_full : σ_D ++ (seq j).γ =
      σ_D ++ (seq i).γ ++ (st.π₀ ++ st.π₁ ++ st.π₂ ++ (st.tail ++ δ)) := by
    rw [hEq_tail]; simp [List.append_assoc]
  have htr_w₁ : ∃ (w₁ : CoveringWitness impl.sys none
      (σ_D ++ (seq i).γ ++ (st.π₀ ++ st.π₁ ++ st.π₂ ++ (st.tail ++ δ))) P)
      (hw₁ : IsThreeKWitness w₁ k),
      threeKSignature (seq i).hw = threeKSignature hw₁ := by
    rw [← hEq_full]; exact ⟨(seq j).w, (seq j).hw, hsig⟩
  obtain ⟨w₁, hw₁, hsig'⟩ := htr_w₁
  exact ⟨(seq i).γ, (seq i).w, (seq i).hw, st.B₀, st.B₁, st.B₂, st.π₀, st.π₁, st.π₂,
    st.tail ++ δ, w₁, hw₁, (seq i).hγ, (OnlyIn_append P st.tail δ).2 ⟨st.htail, hδP⟩,
    st.hB0P, st.hB1P, st.hB2P, st.h01, st.h02, st.h12, st.hbw0, st.hbw1, st.hbw2, hsig'⟩

/-- Prefix subset `P_t = {p : Fin n | p.1 < t}` of the first `t` processes. -/
def procPrefix (n t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun p : Fin n => p.1 < t)

/-- **Lemma 3.2 (HelmiHPW11 Section 3):** For every `0 ≤ k ≤ n / 2` and every reachable quiescent
configuration `D = exec initConfig σ_D` of a long-lived non-deterministic solo-terminating
timestamp implementation, there exists a `P_{2k}`-only schedule `σ_k` reaching a
`(3, k)`-configuration. -/
theorem lemma_3_2 {n m : ℕ} {V S TS Choice : Type}
    (impl : LongLivedTimestampImpl n m V S TS Choice) :
    ∀ k : ℕ, 2 * k ≤ n →
      ∀ σ_D : ResolvedSched n Choice,
        impl.sys.IsQuiescent (impl.sys.exec impl.sys.initConfig σ_D) →
        ∃ (σ_k : ResolvedSched n Choice), OnlyIn (procPrefix n (2 * k)) σ_k ∧
          ∃ w : CoveringWitness impl.sys none (σ_D ++ σ_k) (procPrefix n (2 * k)),
            IsThreeKWitness w k := by
  intro k
  induction k with
  | zero =>
      intro _ σ_D _
      refine ⟨[], OnlyIn_nil _, ?_, ?_⟩
      · exact {
          cov := fun _ => none
          dom_sub := fun _ _ h => by cases h
          poised := fun _ _ _ h => by cases h
          budget := fun _ _ _ h => by cases h
        }
      · refine ⟨?_, fun r => by simp [CoveringWitness.coverCount, CoveringWitness.coverers]⟩
        simp [CoveringWitness.dom]
  | succ k ih =>
      intro h2k σ_D hD
      have ih' : ∀ σ' : ResolvedSched n Choice,
          impl.sys.IsQuiescent (impl.sys.exec impl.sys.initConfig σ') →
          ∃ σ_P : ResolvedSched n Choice, OnlyIn (procPrefix n (2 * k)) σ_P ∧
            ∃ w : CoveringWitness impl.sys none (σ' ++ σ_P) (procPrefix n (2 * k)),
              IsThreeKWitness w k := ih (by omega)
      obtain ⟨γ₀, w₀, hw₀, B₀, B₁, B₂, π₀, π₁, π₂, η, w₁, hw₁,
        hγ₀P, hηP, hB0P, hB1P, hB2P, h01, h02, h12, hbw0, hbw1, hbw2, hsig_eq⟩ :=
        lemma_3_1 impl (procPrefix n (2 * k)) k ih' σ_D hD
      let pA : Fin n := ⟨2 * k, by omega⟩
      let pB : Fin n := ⟨2 * k + 1, by omega⟩
      have hpA_notP : pA ∉ procPrefix n (2 * k) := by simp [procPrefix, pA]
      have hpB_notP : pB ∉ procPrefix n (2 * k) := by simp [procPrefix, pB]
      have hpAB_ne : pA ≠ pB := by
        intro h; have := congrArg Fin.val h; simp [pA, pB] at this
      have hpA_in : pA ∈ procPrefix n (2 * (k + 1)) := by simp [procPrefix, pA]
      have hpB_in : pB ∈ procPrefix n (2 * (k + 1)) := by simp [procPrefix, pB]; omega
      have hPsub : procPrefix n (2 * k) ⊆ procPrefix n (2 * (k + 1)) := by
        intro q hq; simp only [procPrefix, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        omega
      have hq_after : ∀ (p : Fin n) (B : Finset (Fin n)) (π : ResolvedSched n Choice),
          p ∉ procPrefix n (2 * k) → B ⊆ procPrefix n (2 * k) → OnlyIn B π →
          impl.sys.isQuiescent ((impl.sys.exec impl.sys.initConfig (σ_D ++ γ₀ ++ π)).state p) := by
        intro p B π hpnot hBP hπB
        rw [exec_append, impl.sys.exec_state_of_not_mem _ (OnlyIn_mono hBP hπB) hpnot,
            exec_append, impl.sys.exec_state_of_not_mem _ hγ₀P hpnot]
        exact hD p
      obtain ⟨α₀, hα₀, _, hget₀⟩ := impl.solo_getTS (σ_D ++ γ₀ ++ π₀) trivial pA
        (hq_after pA B₀ π₀ hpA_notP hB0P hbw0.onlyInB) trivial
      obtain ⟨α₁, hα₁, _, hget₁⟩ := impl.solo_getTS (σ_D ++ γ₀ ++ π₁) trivial pB
        (hq_after pB B₁ π₁ hpB_notP hB1P hbw1.onlyInB) trivial
      have hdisj_p : ∀ {B : Finset (Fin n)} {p : Fin n}, B ⊆ procPrefix n (2 * k) →
          p ∉ procPrefix n (2 * k) → Disjoint B {p} := by
        intro B p hBP hpnot
        rw [Finset.disjoint_singleton_right]
        exact fun h => hpnot (hBP h)
      have h21 := lemma_2_1_covering_write_outside impl (σ₀ := σ_D ++ γ₀)
        (B₀ := B₀) (B₁ := B₁) (B₂ := B₂) (U₀ := {pA}) (U₁ := {pB})
        (R := threeCoveredRegs w₀) trivial h01 h02 (hdisj_p hB0P hpA_notP)
        (hdisj_p hB0P hpB_notP) h12 (hdisj_p hB1P hpA_notP) (hdisj_p hB1P hpB_notP)
        (hdisj_p hB2P hpA_notP) (hdisj_p hB2P hpB_notP)
        (Finset.disjoint_singleton.2 hpAB_ne) hbw0 hbw1 hbw2
      have hfinish : ∀ (p_win : Fin n) (hp_notP : p_win ∉ procPrefix n (2 * k))
          (hp_in : p_win ∈ procPrefix n (2 * (k + 1)))
          (Bi Bother : Finset (Fin n)) (πi πother : ResolvedSched n Choice)
          (hBiP : Bi ⊆ procPrefix n (2 * k)) (hBoP : Bother ⊆ procPrefix n (2 * k))
          (hio : Disjoint Bi Bother)
          (hbwi : impl.sys.IsBlockWrite (impl.sys.exec impl.sys.initConfig (σ_D ++ γ₀))
            Bi (threeCoveredRegs w₀) πi)
          (hbwo : impl.sys.IsBlockWrite (impl.sys.exec impl.sys.initConfig (σ_D ++ γ₀))
            Bother (threeCoveredRegs w₀) πother)
          (hcomm : impl.sys.exec (impl.sys.exec impl.sys.initConfig (σ_D ++ γ₀)) (πi ++ πother ++ π₂) =
            impl.sys.exec (impl.sys.exec impl.sys.initConfig (σ_D ++ γ₀)) (π₀ ++ π₁ ++ π₂))
          (α_win : ResolvedSched n Choice) (hα_only : OnlyIn {p_win} α_win)
          (hnot_in : ¬ impl.sys.WritesOnlyIn
            (impl.sys.exec impl.sys.initConfig (σ_D ++ γ₀ ++ πi)) (threeCoveredRegs w₀) α_win),
          ∃ σ_new : ResolvedSched n Choice, OnlyIn (procPrefix n (2 * (k + 1))) σ_new ∧
            ∃ w_new : CoveringWitness impl.sys none (σ_D ++ σ_new) (procPrefix n (2 * (k + 1))),
              IsThreeKWitness w_new (k + 1) := by
        intro p_win hp_notP hp_in Bi Bother πi πother hBiP hBoP hio
          hbwi hbwo hcomm α_win hα_only hnot_in
        obtain ⟨lamPre, _, st_w, r_new, hsplit, hwo_lam, hr_notR3, hpw_st⟩ :=
          exists_first_write_outside impl.sys _ hnot_in
        have hlam_only : OnlyIn {p_win} lamPre :=
          ((OnlyIn_append _ _ _).1 ((OnlyIn_append _ _ _).1 (hsplit ▸ hα_only)).1).1
        have hst_p : st_w.1 = p_win := by
          have hmem : st_w ∈ α_win := by rw [hsplit]; simp
          simpa using hα_only st_w hmem
        let C₀ := impl.sys.exec impl.sys.initConfig (σ_D ++ γ₀)
        have hwo_lam' : impl.sys.WritesOnlyIn (impl.sys.exec C₀ πi) (threeCoveredRegs w₀) lamPre := by
          simpa [C₀, exec_append] using hwo_lam
        have hind_pre : IndistOutside (procPrefix n (2 * k) ∪ Bother) (threeCoveredRegs w₀)
            (impl.sys.exec C₀ πi) (impl.sys.exec C₀ (πi ++ lamPre)) := by
          constructor
          · intro r hr
            rw [exec_append, impl.sys.exec_reg_of_writesOnlyIn _ hwo_lam' hr]
          · intro q hq
            have hq_ne : q ≠ p_win := by
              intro heq; subst heq
              rcases Finset.mem_union.1 hq with h1 | h2
              · exact hp_notP h1
              · exact hp_notP (hBoP h2)
            rw [exec_append, impl.sys.exec_state_of_not_mem _ hlam_only (by simpa using hq_ne)]
        have hbwo_after : impl.sys.IsBlockWrite (impl.sys.exec C₀ πi) Bother
            (threeCoveredRegs w₀) πother :=
          hbwo.of_state_eq fun q hq =>
            (impl.sys.exec_state_of_not_mem C₀ hbwi.onlyInB (Finset.disjoint_right.1 hio hq)).symm
        have hind_after_o : Indist (procPrefix n (2 * k) ∪ Bother)
            (impl.sys.exec C₀ (πi ++ πother))
            (impl.sys.exec C₀ (πi ++ lamPre ++ πother)) := by
          have h := (impl.sys.blockWrite_obliterates hind_pre hbwo_after).1
          simpa [exec_append] using h
        have hπ2_P : OnlyIn (procPrefix n (2 * k) ∪ Bother) π₂ :=
          OnlyIn_mono (Finset.Subset.trans hB2P Finset.subset_union_left) hbw2.onlyInB
        have hη_P : OnlyIn (procPrefix n (2 * k) ∪ Bother) η :=
          OnlyIn_mono Finset.subset_union_left hηP
        have hind_after_2 := (hind_after_o.exec_and_trace impl.sys hπ2_P).1
        have hind_after_η := (hind_after_2.exec_and_trace impl.sys hη_P).1
        have hC1_eq : impl.sys.exec (impl.sys.exec (impl.sys.exec C₀ (πi ++ πother)) π₂) η =
            impl.sys.exec impl.sys.initConfig (σ_D ++ γ₀ ++ (π₀ ++ π₁ ++ π₂ ++ η)) := by
          have h1 : impl.sys.exec (impl.sys.exec C₀ (πi ++ πother)) π₂ =
              impl.sys.exec C₀ (πi ++ πother ++ π₂) := by simp [exec_append]
          rw [h1, hcomm]; simp [exec_append]
        let σ_new : ResolvedSched n Choice := γ₀ ++ πi ++ lamPre ++ πother ++ π₂ ++ η
        have hσ_new_P : OnlyIn (procPrefix n (2 * (k + 1))) σ_new := by
          simp only [σ_new, OnlyIn_append]
          exact ⟨⟨⟨⟨⟨OnlyIn_mono hPsub hγ₀P,
            OnlyIn_mono (Finset.Subset.trans hBiP hPsub) hbwi.onlyInB⟩,
            OnlyIn_mono (Finset.singleton_subset_iff.2 hp_in) hlam_only⟩,
            OnlyIn_mono (Finset.Subset.trans hBoP hPsub) hbwo.onlyInB⟩,
            OnlyIn_mono (Finset.Subset.trans hB2P hPsub) hbw2.onlyInB⟩,
            OnlyIn_mono hPsub hηP⟩
        have hC_new_eq : impl.sys.exec impl.sys.initConfig (σ_D ++ σ_new) =
            impl.sys.exec (impl.sys.exec (impl.sys.exec C₀ (πi ++ lamPre ++ πother)) π₂) η := by
          simp [σ_new, C₀, exec_append]
        have hst_P : ∀ q ∈ procPrefix n (2 * k),
            (impl.sys.exec impl.sys.initConfig (σ_D ++ σ_new)).state q =
            (impl.sys.exec impl.sys.initConfig (σ_D ++ γ₀ ++ (π₀ ++ π₁ ++ π₂ ++ η))).state q := by
          intro q hq
          rw [hC_new_eq, ← hC1_eq]
          exact (hind_after_η.2 q (Finset.mem_union_left Bother hq)).symm
        have hp_state_new : (impl.sys.exec impl.sys.initConfig (σ_D ++ σ_new)).state p_win =
            (impl.sys.exec (impl.sys.exec impl.sys.initConfig (σ_D ++ γ₀ ++ πi)) lamPre).state p_win := by
          have h1 : σ_D ++ σ_new = (σ_D ++ γ₀ ++ πi ++ lamPre) ++ (πother ++ π₂ ++ η) := by
            simp [σ_new, List.append_assoc]
          have htailP : OnlyIn (procPrefix n (2 * k)) (πother ++ π₂ ++ η) := by
            simp only [OnlyIn_append]
            exact ⟨⟨OnlyIn_mono hBoP hbwo.onlyInB, OnlyIn_mono hB2P hbw2.onlyInB⟩, hηP⟩
          rw [h1, exec_append, impl.sys.exec_state_of_not_mem _ htailP hp_notP]
          simp [exec_append]
        have hpw_win : impl.sys.PoisedWrite
            (impl.sys.exec impl.sys.initConfig (σ_D ++ σ_new)) p_win st_w.2 r_new := by
          unfold PoisedWrite
          rw [hp_state_new, ← hst_p]
          exact hpw_st
        let w_new : CoveringWitness impl.sys none (σ_D ++ σ_new) (procPrefix n (2 * (k + 1))) := {
          cov := fun q => if q = p_win then some (r_new, st_w.2) else w₁.cov q
          dom_sub := fun q rc hq => by
            by_cases hqp : q = p_win
            · subst hqp; exact hp_in
            · simp only [hqp, ↓reduceIte] at hq
              exact hPsub (w₁.dom_sub q rc hq)
          poised := fun q r ch hq => by
            by_cases hqp : q = p_win
            · subst hqp
              simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hq
              rcases hq with ⟨rfl, rfl⟩
              exact hpw_win
            · simp only [hqp, ↓reduceIte] at hq
              have hqP : q ∈ procPrefix n (2 * k) := w₁.dom_sub q (r, ch) hq
              unfold PoisedWrite
              rw [hst_P q hqP]
              exact w₁.poised q r ch hq
          budget := fun _ _ _ _ => trivial
        }
        have hp_not_dom1 : p_win ∉ w₁.dom := fun h => hp_notP (w₁.dom_subset h)
        have hdom_new : w_new.dom = insert p_win w₁.dom := by
          ext q
          simp only [CoveringWitness.mem_dom_iff, Finset.mem_insert, w_new]
          by_cases hqp : q = p_win
          · subst hqp; simp
          · simp [hqp]
        have hcov_new : ∀ r : Fin m, w_new.coverCount r =
            w₁.coverCount r + if r = r_new then 1 else 0 := by
          intro r
          by_cases hrr : r = r_new
          · subst hrr
            have hset : w_new.coverers r = insert p_win (w₁.coverers r) := by
              ext q
              simp only [CoveringWitness.mem_coverers_iff, Finset.mem_insert, w_new]
              by_cases hqp : q = p_win
              · subst hqp; simp
              · simp [hqp]
            have hnot_c : p_win ∉ w₁.coverers r := fun h =>
              hp_not_dom1 ((w₁.mem_dom_iff p_win).2
                (let ⟨ch, hc⟩ := (w₁.mem_coverers_iff r p_win).1 h; ⟨r, ch, hc⟩))
            simp only [CoveringWitness.coverCount, hset, Finset.card_insert_of_notMem hnot_c, ↓reduceIte]
          · have hset : w_new.coverers r = w₁.coverers r := by
              ext q
              simp only [CoveringWitness.mem_coverers_iff, w_new]
              by_cases hqp : q = p_win
              · subst hqp
                simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq]
                constructor
                · rintro ⟨_, hr, _⟩; exact False.elim (hrr hr.symm)
                · rintro ⟨ch, hcov⟩
                  exact False.elim (hp_not_dom1 ((w₁.mem_dom_iff q).2 ⟨r, ch, hcov⟩))
              · simp [hqp]
            simp [CoveringWitness.coverCount, hset, hrr]
        have hr_le2 : w₁.coverCount r_new ≤ 2 := by
          have hsig_r := congrArg Fin.val (congrFun hsig_eq r_new)
          simp only [threeKSignature] at hsig_r
          have hne3 : w₀.coverCount r_new ≠ 3 := by
            intro h3; exact hr_notR3 (by simp [threeCoveredRegs, h3])
          have hle3 := hw₀.2 r_new
          omega
        refine ⟨σ_new, hσ_new_P, w_new, ?_, ?_⟩
        · rw [hdom_new, Finset.card_insert_of_notMem hp_not_dom1, hw₁.1]
        · intro r
          rw [hcov_new r]
          by_cases hrr : r = r_new
          · subst hrr; simp only [↓reduceIte]; omega
          · simp only [hrr, ↓reduceIte, add_zero]; exact hw₁.2 r
      rcases h21 with hleft | hright
      · exact hfinish pA hpA_notP hpA_in B₀ B₁ π₀ π₁ hB0P hB1P h01 hbw0 hbw1 rfl
          α₀ hα₀ (hleft α₀ hα₀ trivial hget₀)
      · exact hfinish pB hpB_notP hpB_in B₁ B₀ π₁ π₀ hB1P hB0P h01.symm hbw1 hbw0
          (impl.sys.three_blockWrites_commute h01.symm h12 h02 hbw1 hbw0 hbw2)
          α₁ hα₁ (hright α₁ hα₁ trivial hget₁)

/-- **Theorem 1.1 (Helmi–Higham–Pacheco–Woelfel, PODC 2011 / JACM 2014):**
Every non-deterministic solo-terminating long-lived unbounded timestamp implementation on `n`
processes and `m` atomic MWMR registers requires `m ≥ ⌈⌊n / 2⌋ / 3⌉` registers (and hence
`m ≥ ⌊n / 6⌋` and `6 * m + 5 ≥ n`). -/
theorem theorem_1_1_long_lived_lower_bound {n m : ℕ} {V S TS Choice : Type}
    (impl : LongLivedTimestampImpl n m V S TS Choice) :
    ceilDiv (n / 2) 3 ≤ m ∧ n / 6 ≤ m ∧ n ≤ 6 * m + 5 := by
  have hk : 2 * (n / 2) ≤ n := by omega
  obtain ⟨_, _, w, hw⟩ := lemma_3_2 impl (n / 2) hk [] impl.sys.initConfig_quiescent
  obtain ⟨h3m, hceil, _⟩ := threeK_space_bound hw
  have hdiv6 : n / 6 ≤ m := le_trans (div_six_le_ceilDiv_half_three n) hceil
  exact ⟨hceil, hdiv6, by omega⟩

/-! ## Section 3: Sorting-Free Stepped-Diagonal Invariants & Section 4 Refutations -/

/-- Exact doubled triangle-difference identity: `2 * (tri (a + ν) - tri a) = 2 * a * ν + ν * (ν - 1)`. -/
theorem two_mul_tri_add_sub (a ν : ℕ) :
    2 * (tri (a + ν) - tri a) = 2 * a * ν + ν * (ν - 1) := by
  induction ν with
  | zero => simp
  | succ k ih =>
      rw [← Nat.add_assoc, tri_sub_add_of_le (Nat.le_add_right a k), Nat.mul_add, ih]
      cases k with
      | zero => simp
      | succ k' =>
          have h1 : k' + 1 + 1 - 1 = k' + 1 := by omega
          have h2 : k' + 1 - 1 = k' := by omega
          rw [h1, h2]; ring

/-- Monotonicity of triangle slice `tri (x + ν) - tri x` in `x`. -/
theorem tri_slice_mono {a b : ℕ} (hab : a ≤ b) (ν : ℕ) :
    tri (a + ν) - tri a ≤ tri (b + ν) - tri b := by
  have h1 := two_mul_tri_add_sub a ν
  have h2 := two_mul_tri_add_sub b ν
  nlinarith

/-- Sorting-free characterization of `B`-constrained register cover counts on a register subset
`S ⊆ Fin m`: every nonempty subset `Q ⊆ S` of size `≤ B` contains a register with count
`≤ B - |Q|`. -/
def Constrained {m : ℕ} (cnt : Fin m → ℕ) (S : Finset (Fin m)) (B : ℕ) : Prop :=
  ∀ Q ⊆ S, 1 ≤ Q.card → Q.card ≤ B → ∃ r ∈ Q, cnt r ≤ B - Q.card

/-- Strict pre-threshold version of `Constrained` on `S`: every subset `Q ⊆ S` with
`1 ≤ |Q| < B` has a register with `cnt r + 1 ≤ B - |Q|`, and every subset of size `B` has a
register with count `0`. -/
def StrictConstrained {m : ℕ} (cnt : Fin m → ℕ) (S : Finset (Fin m)) (B : ℕ) : Prop :=
  (∀ Q ⊆ S, 1 ≤ Q.card → Q.card < B → ∃ r ∈ Q, cnt r + 1 ≤ B - Q.card) ∧
  (∀ Q ⊆ S, Q.card = B → ∃ r ∈ Q, cnt r = 0)

/-- Sum upper bound for `Constrained` with `1 ≤ B`: for any `T ⊆ S`,
`∑ r ∈ T, cnt r ≤ tri B - tri (B - |T|)`. -/
theorem sum_le_of_constrained_pos {m : ℕ} {cnt : Fin m → ℕ} {S : Finset (Fin m)} {B : ℕ}
    (hB : 1 ≤ B) (hc : Constrained cnt S B) (T : Finset (Fin m)) (hTS : T ⊆ S) :
    ∑ r ∈ T, cnt r ≤ tri B - tri (B - T.card) := by
  induction hcard : T.card using Nat.strong_induction_on generalizing T with
  | h k ih =>
      by_cases hk0 : k = 0
      · have hTe : T = ∅ := Finset.card_eq_zero.1 (hcard.trans hk0)
        subst hTe; simp
      · by_cases hkB : k ≤ B
        · obtain ⟨r, hrT, hcnt_r⟩ := hc T hTS (by omega) (by omega)
          have hcard_er : (T.erase r).card = k - 1 := by
            rw [Finset.card_erase_of_mem hrT, hcard]
          have hsub_er : T.erase r ⊆ S := Finset.Subset.trans (Finset.erase_subset r T) hTS
          have hih := ih (k - 1) (by omega) (T.erase r) hsub_er hcard_er
          rw [← Finset.add_sum_erase _ _ hrT]
          have hdiff : tri (B - (k - 1)) = tri (B - k) + (B - k) := by
            have heq : B - (k - 1) = (B - k) + 1 := by omega
            rw [heq, tri_succ]
          have hmono : tri (B - (k - 1)) ≤ tri B := tri_mono (by omega)
          rw [hcard] at hcnt_r
          omega
        · obtain ⟨Q, hQT, hQcard⟩ := Finset.exists_subset_card_eq (show B ≤ T.card by omega)
          obtain ⟨r, hrQ, hcnt_r⟩ := hc Q (Finset.Subset.trans hQT hTS) (by omega) (by omega)
          have hrT : r ∈ T := hQT hrQ
          have hcnt0 : cnt r = 0 := by omega
          have hcard_er : (T.erase r).card = k - 1 := by
            rw [Finset.card_erase_of_mem hrT, hcard]
          have hih := ih (k - 1) (by omega) (T.erase r)
            (Finset.Subset.trans (Finset.erase_subset r T) hTS) hcard_er
          rw [← Finset.add_sum_erase _ _ hrT, hcnt0, zero_add]
          have hsub1 : B - k = 0 := by omega
          have hsub2 : B - (k - 1) = 0 := by omega
          rw [hsub1]; rw [hsub2] at hih; exact hih

/-- Sum upper bound for `StrictConstrained`: if `2 ≤ B`, `StrictConstrained cnt S B` implies
`Constrained cnt S (B - 1)`. -/
theorem sum_le_of_strictConstrained {m : ℕ} {cnt : Fin m → ℕ} {S : Finset (Fin m)} {B : ℕ}
    (hB : 2 ≤ B) (hsc : StrictConstrained cnt S B) :
    Constrained cnt S (B - 1) := by
  intro Q hQS hQ1 hQle
  obtain ⟨r, hrQ, hle⟩ := hsc.1 Q hQS hQ1 (by omega)
  exact ⟨r, hrQ, by omega⟩

/-- One-step bump from `StrictConstrained`: incrementing one register `r*` preserves `Constrained`
provided every `B`-subset of `S` still has a zero-count register. -/
theorem constrained_of_strict_bump {m : ℕ} {cnt : Fin m → ℕ} {S : Finset (Fin m)} {B : ℕ}
    (hsc : StrictConstrained cnt S B) (rStar : Fin m)
    (hzero : ∀ Q ⊆ S, Q.card = B → ∃ r ∈ Q, (if r = rStar then cnt r + 1 else cnt r) = 0) :
    Constrained (fun r => if r = rStar then cnt r + 1 else cnt r) S B := by
  intro Q hQS hQ1 hQle
  rcases eq_or_lt_of_le hQle with hEq | hLt
  · obtain ⟨r, hrQ, hr0⟩ := hzero Q hQS hEq
    refine ⟨r, hrQ, ?_⟩
    dsimp only; omega
  · obtain ⟨r, hrQ, hle⟩ := hsc.1 Q hQS hQ1 hLt
    refine ⟨r, hrQ, ?_⟩
    dsimp only
    by_cases hrr : r = rStar
    · simp only [hrr, ↓reduceIte]; rw [← hrr]; omega
    · simp only [hrr, ↓reduceIte]; omega

/-- **Case 1 Removal Lemma:** If `Constrained cnt S B` and `Q ⊆ S` (`1 ≤ |Q| < B`) has every
`r ∈ Q` reaching `cnt r ≥ B - |Q|`, then `Constrained cnt (S \ Q) (B - |Q|)`. -/
theorem constrained_sdiff_of_full {m : ℕ} {cnt : Fin m → ℕ} {S Q : Finset (Fin m)} {B : ℕ}
    (hc : Constrained cnt S B) (hQS : Q ⊆ S) (hQ1 : 1 ≤ Q.card) (hQlt : Q.card < B)
    (hfull : ∀ r ∈ Q, B - Q.card ≤ cnt r) :
    Constrained cnt (S \ Q) (B - Q.card) := by
  intro T hT hT1 hTle
  have hdisj : Disjoint Q T := by
    rw [Finset.disjoint_right]
    intro r hrT hrQ
    exact (Finset.mem_sdiff.1 (hT hrT)).2 hrQ
  have hQT_sub : Q ∪ T ⊆ S :=
    Finset.union_subset hQS (Finset.Subset.trans hT Finset.sdiff_subset)
  have hQT_card : (Q ∪ T).card = Q.card + T.card := Finset.card_union_of_disjoint hdisj
  obtain ⟨r, hrQT, hle⟩ := hc (Q ∪ T) hQT_sub (by omega) (by omega)
  rcases Finset.mem_union.1 hrQT with hrQ | hrT
  · have hge := hfull r hrQ
    omega
  · exact ⟨r, hrT, by omega⟩

/-- **Case 2 Removal Lemma:** If `StrictConstrained cnt S B` (`B ≥ 3`), incrementing `r* ∈ S`
makes `cnt' r* ≥ B - 1`, then `Constrained cnt' (S \ {r*}) (B - 2)`. -/
theorem constrained_sdiff_case2 {m : ℕ} {cnt : Fin m → ℕ} {S : Finset (Fin m)} {B : ℕ}
    (hB : 3 ≤ B) (hsc : StrictConstrained cnt S B) {rStar : Fin m} (hrS : rStar ∈ S)
    (hreach : B - 1 ≤ cnt rStar + 1) :
    Constrained (fun r => if r = rStar then cnt r + 1 else cnt r) (S.erase rStar) (B - 2) := by
  intro T hT hT1 hTle
  have hnot : rStar ∉ T := fun h => (Finset.mem_erase.1 (hT h)).1 rfl
  have hsub : insert rStar T ⊆ S :=
    Finset.insert_subset_iff.2 ⟨hrS, Finset.Subset.trans hT (Finset.erase_subset rStar S)⟩
  have hcard : (insert rStar T).card = T.card + 1 := Finset.card_insert_of_notMem hnot
  obtain ⟨r, hrIT, hle⟩ := hsc.1 (insert rStar T) hsub (by omega) (by omega)
  rcases Finset.mem_insert.1 hrIT with rfl | hrT
  · omega
  · have hne : r ≠ rStar := fun heq => hnot (heq ▸ hrT)
    exact ⟨r, hrT, by simp only [hne, ↓reduceIte]; omega⟩

/-- **Section 4 Refutation Witness (`[HelmiHPW11-E4]`):** Refutes the published strict inequalities
`∑_{c=j+1}^{j+ν} (ℓ - c - 1) + 1 < ∑_{c=j+1}^{j+ν} (m - c)` at `ν = 1, ℓ = m` (both sides equal
`m - j - 1`), while proving the repaired weak `≤` holds unconditionally whenever `ℓ ≤ m, ν ≥ 1`. -/
theorem section4_strict_ineq_refuted (m j ℓ ν : ℕ) (hℓ : ℓ ≤ m) (hν : 1 ≤ ν) (hj : j + ν < ℓ) :
    ((m - (j + 1) - 1) + 1 = m - (j + 1) ∨ m ≤ j + 1) ∧
    (tri (ℓ - j - 1) - tri (ℓ - j - 1 - ν)) + 1 ≤ tri (m - j) - tri (m - j - ν) := by
  constructor
  · by_cases h : j + 2 ≤ m
    · left; omega
    · right; omega
  · let a := ℓ - j - 1 - ν
    let b := m - j - ν
    have ha1 : ℓ - j - 1 = a + ν := by omega
    have hb1 : m - j = b + ν := by omega
    have hab : a + 1 ≤ b := by omega
    have h1 := two_mul_tri_add_sub a ν
    have h2 := two_mul_tri_add_sub b ν
    rw [ha1, hb1]
    simp only [Nat.add_sub_cancel]
    have hmono1 : tri a ≤ tri (a + ν) := tri_mono (Nat.le_add_right a ν)
    have hmono2 : tri b ≤ tri (b + ν) := tri_mono (Nat.le_add_right b ν)
    have hstep : 2 * a * ν + 2 ≤ 2 * b * ν := by nlinarith
    omega

/-! ## Section 4: One-Shot Lower Bound (`Section 4`: `Lemma 4.1`, `Theorem 1.2`) -/

/-- A single solo pause-block from `Lemma 4.1`: process `proc` executes its solo schedule `sched`
(writing only inside `R`) and stops poised with choice `choice` to write register `reg ∉ R`. -/
structure PausedBlock (n m : ℕ) (Choice : Type) where
  -- Process executing this solo block.
  proc : Fin n
  -- Solo schedule executed by `proc` (writing only inside `R`).
  sched : ResolvedSched n Choice
  -- Register outside `R` covered at the end of `sched`.
  reg : Fin m
  -- Non-deterministic choice poised to write `reg`.
  choice : Choice

/-- Flatten a list of paused blocks into a single resolved schedule. -/
def flattenBlocks {n m : ℕ} {Choice : Type} (bs : List (PausedBlock n m Choice)) :
    ResolvedSched n Choice :=
  (bs.map PausedBlock.sched).flatten

/-- `flattenBlocks` on empty list is empty. -/
@[simp]
theorem flattenBlocks_nil {n m : ℕ} {Choice : Type} :
    flattenBlocks ([] : List (PausedBlock n m Choice)) = [] := rfl

/-- `flattenBlocks` distributes over list append. -/
@[simp]
theorem flattenBlocks_append {n m : ℕ} {Choice : Type}
    (bs₁ bs₂ : List (PausedBlock n m Choice)) :
    flattenBlocks (bs₁ ++ bs₂) = flattenBlocks bs₁ ++ flattenBlocks bs₂ := by
  simp [flattenBlocks]

/-- Helper: summing per-register block counts across `S` equals `bs.length` when every block
targets a register in `S`. -/
private theorem sum_filter_reg_length {n m : ℕ} {Choice : Type} (S : Finset (Fin m))
    (bs : List (PausedBlock n m Choice)) (hS : ∀ b ∈ bs, b.reg ∈ S) :
    ∑ r ∈ S, (bs.filter (fun b => b.reg == r)).length = bs.length := by
  induction bs with
  | nil => simp
  | cons b l ih =>
      have hbS : b.reg ∈ S := hS b List.mem_cons_self
      have ih' := ih (fun x hx => hS x (List.mem_cons_of_mem b hx))
      have hsplit : ∑ r ∈ S, ((b :: l).filter (fun x => x.reg == r)).length =
          (∑ r ∈ S, if b.reg = r then 1 else 0) +
          ∑ r ∈ S, (l.filter (fun x => x.reg == r)).length := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro r _
        simp only [List.filter_cons]
        by_cases hbr : b.reg = r
        · subst hbr; simp [Nat.add_comm]
        · have hbeq : (b.reg == r) = false := beq_eq_false_iff_ne.2 hbr
          simp [hbr, hbeq]
      rw [hsplit, ih']
      have h1 : ∑ r ∈ S, (if b.reg = r then 1 else 0) = 1 := by simp [hbS]
      rw [h1, List.length_cons, Nat.add_comm]

/-- Validity of a list of paused blocks `bs` starting from `σ_start` with forbidden register set
`R` and pool `U`. -/
structure ValidBlockList {n m : ℕ} {V S TS Choice : Type}
    (sys : TimestampSys n m V S TS Choice) (σ_start : ResolvedSched n Choice)
    (R : Finset (Fin m)) (U : Finset (Fin n)) (bs : List (PausedBlock n m Choice)) : Prop where
  nodupProcs : (bs.map PausedBlock.proc).Nodup
  procsInU : ∀ b ∈ bs, b.proc ∈ U
  soloBlocks : ∀ b ∈ bs, OnlyIn {b.proc} b.sched
  regsOutsideR : ∀ b ∈ bs, b.reg ∉ R
  writesInR : sys.WritesOnlyIn (sys.exec sys.initConfig σ_start) R (flattenBlocks bs)
  validCount : sys.ValidGetTSCount (some 1) (σ_start ++ flattenBlocks bs)
  allPoised : ∀ b ∈ bs,
    sys.PoisedWrite (sys.exec sys.initConfig (σ_start ++ flattenBlocks bs)) b.proc b.choice b.reg ∧
    countInvokeGetTS (sys.trace sys.initConfig (σ_start ++ flattenBlocks bs)) b.proc +
      (if (sys.step b.proc
          ((sys.exec sys.initConfig (σ_start ++ flattenBlocks bs)).state b.proc)
          b.choice).event.isInvokeGetTS then 1 else 0) ≤ 1

/-- Every step of `flattenBlocks bs` belongs to `(bs.map PausedBlock.proc).toFinset`. -/
theorem ValidBlockList.onlyIn_procs {n m : ℕ} {V S TS Choice : Type}
    {sys : TimestampSys n m V S TS Choice} {σ_start : ResolvedSched n Choice}
    {R : Finset (Fin m)} {U : Finset (Fin n)} {bs : List (PausedBlock n m Choice)}
    (hb : ValidBlockList sys σ_start R U bs) :
    OnlyIn (bs.map PausedBlock.proc).toFinset (flattenBlocks bs) := by
  intro st hst
  rcases List.mem_flatten.1 hst with ⟨s, hs, hsts⟩
  rcases List.mem_map.1 hs with ⟨b, hbmem, rfl⟩
  have heq : st.1 = b.proc := by simpa using hb.soloBlocks b hbmem st hsts
  rw [heq]
  exact List.mem_toFinset.2 (List.mem_map.2 ⟨b, hbmem, rfl⟩)

/-- Every prefix `bs.take t` of a `ValidBlockList` is itself a `ValidBlockList`. -/
theorem ValidBlockList.take {n m : ℕ} {V S TS Choice : Type}
    {sys : TimestampSys n m V S TS Choice} {σ_start : ResolvedSched n Choice}
    {R : Finset (Fin m)} {U : Finset (Fin n)} {bs : List (PausedBlock n m Choice)}
    (hb : ValidBlockList sys σ_start R U bs) (t : ℕ) :
    ValidBlockList sys σ_start R U (bs.take t) := by
  have hsplit : bs = bs.take t ++ bs.drop t := (List.take_append_drop t bs).symm
  have hflat : flattenBlocks bs = flattenBlocks (bs.take t) ++ flattenBlocks (bs.drop t) := by
    conv_lhs => rw [hsplit]; exact flattenBlocks_append _ _
  have hsub : ∀ b ∈ bs.take t, b ∈ bs := fun b h => List.mem_of_mem_take h
  have hnd : ((bs.take t).map PausedBlock.proc).Nodup := by
    have h1 := hb.nodupProcs; rw [hsplit, List.map_append] at h1
    exact (List.nodup_append.1 h1).1
  have hdisj_drop : ∀ b ∈ bs.take t, b.proc ∉ ((bs.drop t).map PausedBlock.proc).toFinset := by
    intro b hbt hbd
    have h1 := hb.nodupProcs; rw [hsplit, List.map_append] at h1
    exact (List.nodup_append.1 h1).2.2 b.proc (List.mem_map_of_mem hbt)
      b.proc (List.mem_toFinset.1 hbd) rfl
  have hdrop_only : OnlyIn ((bs.drop t).map PausedBlock.proc).toFinset
      (flattenBlocks (bs.drop t)) := by
    intro st hst
    rcases List.mem_flatten.1 hst with ⟨s, hs, hsts⟩
    rcases List.mem_map.1 hs with ⟨b, hbd, rfl⟩
    have heq : st.1 = b.proc := by simpa using hb.soloBlocks b (List.mem_of_mem_drop hbd) st hsts
    rw [heq]; exact List.mem_toFinset.2 (List.mem_map_of_mem hbd)
  have hwo : sys.WritesOnlyIn (sys.exec sys.initConfig σ_start) R (flattenBlocks (bs.take t)) := by
    have h := hb.writesInR; rw [hflat, WritesOnlyIn_append] at h; exact h.1
  have hvc : sys.ValidGetTSCount (some 1) (σ_start ++ flattenBlocks (bs.take t)) := by
    have h := hb.validCount; rw [hflat, ← List.append_assoc] at h
    exact validGetTSCount_prefix sys h
  refine {
    nodupProcs := hnd
    procsInU := fun b hbt => hb.procsInU b (hsub b hbt)
    soloBlocks := fun b hbt => hb.soloBlocks b (hsub b hbt)
    regsOutsideR := fun b hbt => hb.regsOutsideR b (hsub b hbt)
    writesInR := hwo
    validCount := hvc
    allPoised := fun b hbt => ?_
  }
  have hst_eq : (sys.exec sys.initConfig (σ_start ++ flattenBlocks bs)).state b.proc =
      (sys.exec sys.initConfig (σ_start ++ flattenBlocks (bs.take t))).state b.proc := by
    rw [hflat, ← List.append_assoc, exec_append]
    exact sys.exec_state_of_not_mem _ hdrop_only (hdisj_drop b hbt)
  have hcnt_eq : countInvokeGetTS (sys.trace sys.initConfig (σ_start ++ flattenBlocks bs)) b.proc =
      countInvokeGetTS (sys.trace sys.initConfig (σ_start ++ flattenBlocks (bs.take t))) b.proc := by
    rw [hflat, ← List.append_assoc, trace_append, countInvokeGetTS_append,
        sys.countInvokeGetTS_eq_zero_of_not_mem _ hdrop_only (hdisj_drop b hbt), add_zero]
  obtain ⟨hpw, hbud⟩ := hb.allPoised b (hsub b hbt)
  exact ⟨by unfold PoisedWrite at hpw ⊢; rwa [← hst_eq], by rw [← hcnt_eq, ← hst_eq]; exact hbud⟩

/-- Helper for `Lemma 4.1`: append one newly-paused solo block `(q, α, r, ch)` to a `ValidBlockList`. -/
private theorem validBlockList_push {n m : ℕ} {V S TS Choice : Type}
    (sys : TimestampSys n m V S TS Choice)
    {σ_start : ResolvedSched n Choice} {R : Finset (Fin m)} {U : Finset (Fin n)}
    {bs : List (PausedBlock n m Choice)} {q : Fin n} {τ : ResolvedSched n Choice}
    (hbs : ValidBlockList sys σ_start R U bs)
    (hqU : q ∈ U) (hqnot : q ∉ bs.map PausedBlock.proc) (hτq : OnlyIn {q} τ)
    (hvτ : sys.ValidGetTSCount (some 1) (σ_start ++ flattenBlocks bs ++ τ))
    (hnotw : ¬ sys.WritesOnlyIn (sys.exec sys.initConfig (σ_start ++ flattenBlocks bs)) R τ) :
    ∃ b : PausedBlock n m Choice,
      b.proc = q ∧ ValidBlockList sys σ_start R U (bs ++ [b]) := by
  obtain ⟨α, β, st, r, hsplit, hwo_α, hr_out, hpw_st⟩ :=
    exists_first_write_outside sys _ hnotw
  have hαq : OnlyIn {q} α :=
    ((OnlyIn_append _ _ _).1 ((OnlyIn_append _ _ _).1 (hsplit ▸ hτq)).1).1
  have hstq : st.1 = q := by
    have hmem : st ∈ τ := by rw [hsplit]; simp
    simpa using hτq st hmem
  let b : PausedBlock n m Choice := ⟨q, α, r, st.2⟩
  have hflat_new : flattenBlocks (bs ++ [b]) = flattenBlocks bs ++ α := by
    simp [flattenBlocks, b]
  have hvc_new : sys.ValidGetTSCount (some 1) (σ_start ++ flattenBlocks (bs ++ [b])) := by
    have hpre : σ_start ++ flattenBlocks bs ++ τ =
        (σ_start ++ flattenBlocks (bs ++ [b])) ++ ([st] ++ β) := by
      rw [hflat_new, hsplit]; simp [List.append_assoc]
    rw [hpre] at hvτ
    exact validGetTSCount_prefix sys hvτ
  have hbud_q : countInvokeGetTS
      (sys.trace sys.initConfig (σ_start ++ flattenBlocks (bs ++ [b]))) q +
      (if (sys.step q
          ((sys.exec sys.initConfig (σ_start ++ flattenBlocks (bs ++ [b]))).state q)
          st.2).event.isInvokeGetTS then 1 else 0) ≤ 1 := by
    have hpre : σ_start ++ flattenBlocks bs ++ τ =
        (σ_start ++ flattenBlocks (bs ++ [b]) ++ [st]) ++ β := by
      rw [hflat_new, hsplit]; simp [List.append_assoc]
    rw [hpre] at hvτ
    have hv_st := validGetTSCount_prefix sys hvτ q
    change countInvokeGetTS (sys.trace sys.initConfig
      (σ_start ++ flattenBlocks (bs ++ [b]) ++ [st])) q ≤ 1 at hv_st
    rw [trace_append, countInvokeGetTS_append] at hv_st
    have h1 : countInvokeGetTS (sys.trace
        (sys.exec sys.initConfig (σ_start ++ flattenBlocks (bs ++ [b]))) [st]) q =
        if (sys.step q
          ((sys.exec sys.initConfig (σ_start ++ flattenBlocks (bs ++ [b]))).state q)
          st.2).event.isInvokeGetTS then 1 else 0 := by
      simp only [countInvokeGetTS, trace, traceOne, hstq, beq_self_eq_true, Bool.true_and,
        List.filter_cons, List.filter_nil]
      cases (sys.step q _ st.2).event.isInvokeGetTS <;> rfl
    rw [← h1]; exact hv_st
  refine ⟨b, rfl, {
    nodupProcs := by
      rw [List.map_append, List.map_singleton]
      exact List.nodup_append.2 ⟨hbs.nodupProcs, List.nodup_singleton q,
        fun x hx y hy => by simp only [List.mem_singleton] at hy; subst hy; exact fun heq => hqnot (heq ▸ hx)⟩
    procsInU := fun b' hb' => by
      rcases List.mem_append.1 hb' with h1 | h2
      · exact hbs.procsInU b' h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hqU
    soloBlocks := fun b' hb' => by
      rcases List.mem_append.1 hb' with h1 | h2
      · exact hbs.soloBlocks b' h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hαq
    regsOutsideR := fun b' hb' => by
      rcases List.mem_append.1 hb' with h1 | h2
      · exact hbs.regsOutsideR b' h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hr_out
    writesInR := by
      rw [hflat_new, WritesOnlyIn_append]
      exact ⟨hbs.writesInR, by simpa [exec_append] using hwo_α⟩
    validCount := hvc_new
    allPoised := fun b' hb' => by
      rcases List.mem_append.1 hb' with h1 | h2
      · have hne : b'.proc ≠ q := fun heq => hqnot (heq ▸ List.mem_map_of_mem h1)
        have hst_eq : (sys.exec sys.initConfig (σ_start ++ flattenBlocks (bs ++ [b]))).state b'.proc =
            (sys.exec sys.initConfig (σ_start ++ flattenBlocks bs)).state b'.proc := by
          rw [hflat_new, ← List.append_assoc, exec_append]
          exact sys.exec_state_of_not_mem _ hαq (by simpa using hne)
        have hcnt_eq : countInvokeGetTS
            (sys.trace sys.initConfig (σ_start ++ flattenBlocks (bs ++ [b]))) b'.proc =
            countInvokeGetTS (sys.trace sys.initConfig (σ_start ++ flattenBlocks bs)) b'.proc := by
          rw [hflat_new, ← List.append_assoc, trace_append, countInvokeGetTS_append,
              sys.countInvokeGetTS_eq_zero_of_not_mem _ hαq (by simpa using hne), add_zero]
        obtain ⟨hpw', hbud'⟩ := hbs.allPoised b' h1
        exact ⟨by unfold PoisedWrite at hpw' ⊢; rwa [hst_eq], by rw [hcnt_eq, hst_eq]; exact hbud'⟩
      · simp only [List.mem_singleton] at h2; subst h2
        refine ⟨?_, hbud_q⟩
        unfold PoisedWrite at hpw_st ⊢
        simpa [b, hflat_new, ← hstq, exec_append, List.append_assoc, flattenBlocks] using hpw_st
  }⟩

/-- Helper for `Lemma 4.1`: transfer a `ValidBlockList` for `bsb` across `πa ++ flattenBlocks bsa ++ πb`
via block-write obliteration. -/
private theorem validBlockList_transfer {n m : ℕ} {V S TS Choice : Type}
    (sys : TimestampSys n m V S TS Choice)
    {σ₀ πa πb : ResolvedSched n Choice} {Ba Bb U : Finset (Fin n)} {R : Finset (Fin m)}
    {bsa bsb : List (PausedBlock n m Choice)}
    (hBab : Disjoint Ba Bb) (hBaU : Disjoint Ba U) (hBbU : Disjoint Bb U)
    (hdisj_ba : Disjoint (bsa.map PausedBlock.proc).toFinset (bsb.map PausedBlock.proc).toFinset)
    (hbwa : sys.IsBlockWrite (sys.exec sys.initConfig σ₀) Ba R πa)
    (hbwb : sys.IsBlockWrite (sys.exec sys.initConfig σ₀) Bb R πb)
    (hva : ValidBlockList sys (σ₀ ++ πa) R U bsa)
    (hvb_list : ValidBlockList sys (σ₀ ++ πb) R U bsb) :
    ValidBlockList sys (σ₀ ++ πa ++ flattenBlocks bsa ++ πb) R U bsb ∧
    sys.IsBlockWrite (sys.exec sys.initConfig (σ₀ ++ πa ++ flattenBlocks bsa)) Bb R πb ∧
    sys.ValidGetTSCount (some 1) (σ₀ ++ πa ++ flattenBlocks bsa ++ πb) := by
  let Sa := (bsa.map PausedBlock.proc).toFinset
  let Sb := (bsb.map PausedBlock.proc).toFinset
  have hSaU : Sa ⊆ U := by
    intro x hx; rcases List.mem_map.1 (List.mem_toFinset.1 hx) with ⟨b, hb, rfl⟩
    exact hva.procsInU b hb
  have hSbU : Sb ⊆ U := by
    intro x hx; rcases List.mem_map.1 (List.mem_toFinset.1 hx) with ⟨b, hb, rfl⟩
    exact hvb_list.procsInU b hb
  have hwo_a : sys.WritesOnlyIn (sys.exec sys.initConfig σ₀) R πa :=
    (sys.blockWrite_obliterates (P := ∅) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ hbwa).2
  have hind_out : IndistOutside (Sb ∪ Bb) R (sys.exec sys.initConfig σ₀)
      (sys.exec sys.initConfig (σ₀ ++ πa ++ flattenBlocks bsa)) := by
    constructor
    · intro r hr
      rw [exec_append, sys.exec_reg_of_writesOnlyIn _ hva.writesInR hr,
          exec_append, sys.exec_reg_of_writesOnlyIn _ hwo_a hr]
    · intro q hq
      rcases Finset.mem_union.1 hq with hqS | hqB
      · rw [exec_append,
            sys.exec_state_of_not_mem _ hva.onlyIn_procs (Finset.disjoint_right.1 hdisj_ba hqS),
            exec_append,
            sys.exec_state_of_not_mem _ hbwa.onlyInB (Finset.disjoint_right.1 hBaU (hSbU hqS))]
      · rw [exec_append,
            sys.exec_state_of_not_mem _ hva.onlyIn_procs
              (Finset.disjoint_right.1 (Disjoint.mono_left hSaU hBbU.symm) hqB),
            exec_append,
            sys.exec_state_of_not_mem _ hbwa.onlyInB (Finset.disjoint_right.1 hBab hqB)]
  have hbwb_after : sys.IsBlockWrite
      (sys.exec sys.initConfig (σ₀ ++ πa ++ flattenBlocks bsa)) Bb R πb :=
    hbwb.of_state_eq fun q hq => hind_out.2 q (Finset.mem_union_right Sb hq)
  have hind_after : Indist (Sb ∪ Bb)
      (sys.exec sys.initConfig (σ₀ ++ πb))
      (sys.exec sys.initConfig (σ₀ ++ πa ++ flattenBlocks bsa ++ πb)) := by
    have h := (sys.blockWrite_obliterates hind_out hbwb).1
    simpa [exec_append] using h
  have hex_bsb := hind_after.exec_and_trace sys
    (OnlyIn_mono Finset.subset_union_left hvb_list.onlyIn_procs)
  have htr_πb : sys.trace (sys.exec sys.initConfig σ₀) πb =
      sys.trace (sys.exec sys.initConfig (σ₀ ++ πa ++ flattenBlocks bsa)) πb := by
    have haux : ∀ {C₁ C₂ : Config n m V S} (l : ResolvedSched n Choice),
        (l.map Prod.fst).Nodup → OnlyIn Bb l →
        (∀ q ∈ Bb, C₁.state q = C₂.state q) →
        (∀ st ∈ l, ∃ r ∈ R, sys.PoisedWrite C₁ st.1 st.2 r) →
        sys.trace C₁ l = sys.trace C₂ l := by
      intro C₁ C₂ l
      induction l generalizing C₁ C₂ with
      | nil => intros; rfl
      | cons st l ih =>
          intro hnd hB hstB hpw
          simp only [List.map_cons, List.nodup_cons] at hnd
          rw [OnlyIn_cons] at hB
          obtain ⟨_, _, v₀, hop₀⟩ := hpw st List.mem_cons_self
          have hst1 := hstB st.1 hB.1
          have htr1 : sys.traceOne C₁ st = sys.traceOne C₂ st := by simp [traceOne, hst1]
          have hone := sys.execOne_poisedWrite_eq hst1 hop₀
          have hstB' : ∀ q ∈ Bb, (sys.execOne C₁ st).state q = (sys.execOne C₂ st).state q := by
            intro q hq
            by_cases hqs : q = st.1
            · subst hqs; exact hone.1
            · rw [sys.execOne_state_ne C₁ st hqs, sys.execOne_state_ne C₂ st hqs]; exact hstB q hq
          have hpw' : ∀ x ∈ l, ∃ r ∈ R, sys.PoisedWrite (sys.execOne C₁ st) x.1 x.2 r := by
            intro x hx
            have hne : x.1 ≠ st.1 := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem hx)
            obtain ⟨r, hr, v, hop⟩ := hpw x (List.mem_cons_of_mem st hx)
            exact ⟨r, hr, v, by rwa [sys.execOne_state_ne C₁ st hne]⟩
          simp [trace, htr1, ih hnd.2 hB.2 hstB' hpw']
    exact haux πb hbwb.nodupProcs hbwb.onlyInB
      (fun q hq => hind_out.2 q (Finset.mem_union_right Sb hq)) hbwb.writesInR
  have hvc_full : sys.ValidGetTSCount (some 1)
      (σ₀ ++ πa ++ flattenBlocks bsa ++ πb ++ flattenBlocks bsb) := by
    intro p
    change countInvokeGetTS _ p ≤ 1
    repeat rw [trace_append, countInvokeGetTS_append]
    rw [← htr_πb, ← hex_bsb.2]
    have h1 := hva.validCount p
    have h2 := hvb_list.validCount p
    change countInvokeGetTS _ p ≤ 1 at h1 h2
    repeat rw [trace_append, countInvokeGetTS_append] at h1 h2
    by_cases hpBa : p ∈ Ba
    · rw [sys.countInvokeGetTS_eq_zero_of_not_mem _ hbwb.onlyInB (Finset.disjoint_left.1 hBab hpBa),
          sys.countInvokeGetTS_eq_zero_of_not_mem _ hvb_list.onlyIn_procs
            (Finset.disjoint_left.1 (Disjoint.mono_right hSbU hBaU) hpBa)]
      omega
    · by_cases hpSa : p ∈ Sa
      · rw [sys.countInvokeGetTS_eq_zero_of_not_mem _ hbwb.onlyInB
              (Finset.disjoint_right.1 hBbU (hSaU hpSa)),
            sys.countInvokeGetTS_eq_zero_of_not_mem _ hvb_list.onlyIn_procs
              (Finset.disjoint_left.1 hdisj_ba hpSa)]
        omega
      · rw [sys.countInvokeGetTS_eq_zero_of_not_mem _ hbwa.onlyInB hpBa,
            sys.countInvokeGetTS_eq_zero_of_not_mem _ hva.onlyIn_procs hpSa]
        omega
  have hvc_pre : sys.ValidGetTSCount (some 1) (σ₀ ++ πa ++ flattenBlocks bsa ++ πb) :=
    validGetTSCount_prefix sys hvc_full
  refine ⟨{
    nodupProcs := hvb_list.nodupProcs
    procsInU := hvb_list.procsInU
    soloBlocks := hvb_list.soloBlocks
    regsOutsideR := hvb_list.regsOutsideR
    writesInR := by unfold WritesOnlyIn; rw [← hex_bsb.2]; exact hvb_list.writesInR
    validCount := hvc_full
    allPoised := fun b hb => by
      obtain ⟨hpw, hbud⟩ := hvb_list.allPoised b hb
      have hbSb : b.proc ∈ Sb := List.mem_toFinset.2 (List.mem_map_of_mem hb)
      have hst_eq : (sys.exec sys.initConfig (σ₀ ++ πb ++ flattenBlocks bsb)).state b.proc =
          (sys.exec sys.initConfig
            (σ₀ ++ πa ++ flattenBlocks bsa ++ πb ++ flattenBlocks bsb)).state b.proc := by
        have h := hex_bsb.1.2 b.proc (Finset.mem_union_left Bb hbSb)
        simpa [exec_append] using h
      have hcnt_eq : countInvokeGetTS
          (sys.trace sys.initConfig (σ₀ ++ πa ++ flattenBlocks bsa ++ πb ++ flattenBlocks bsb))
          b.proc =
          countInvokeGetTS (sys.trace sys.initConfig (σ₀ ++ πb ++ flattenBlocks bsb)) b.proc := by
        repeat rw [trace_append, countInvokeGetTS_append]
        rw [← htr_πb, ← hex_bsb.2,
            sys.countInvokeGetTS_eq_zero_of_not_mem _ hbwa.onlyInB
              (Finset.disjoint_right.1 hBaU (hSbU hbSb)),
            sys.countInvokeGetTS_eq_zero_of_not_mem _ hva.onlyIn_procs
              (Finset.disjoint_right.1 hdisj_ba hbSb)]
        omega
      exact ⟨by unfold PoisedWrite at hpw ⊢; rwa [← hst_eq], by rw [hcnt_eq, ← hst_eq]; exact hbud⟩
  }, hbwb_after, hvc_pre⟩

/-- Helper lifting `HasCompleteGetTS` past a prefix block list `flattenBlocks bs`. -/
private theorem hasCompleteGetTS_after_blocks {n m : ℕ} {V S TS Choice : Type}
    (sys : TimestampSys n m V S TS Choice)
    (σ₀ π : ResolvedSched n Choice) (bs : List (PausedBlock n m Choice))
    (τ : ResolvedSched n Choice)
    (hg : sys.HasCompleteGetTS (sys.exec sys.initConfig (σ₀ ++ π ++ flattenBlocks bs)) τ) :
    sys.HasCompleteGetTS (sys.exec sys.initConfig (σ₀ ++ π)) (flattenBlocks bs ++ τ) := by
  obtain ⟨g, hqg⟩ := hg
  have htr : sys.trace (sys.exec sys.initConfig (σ₀ ++ π)) (flattenBlocks bs ++ τ) =
      sys.trace (sys.exec sys.initConfig (σ₀ ++ π)) (flattenBlocks bs) ++
      sys.trace (sys.exec sys.initConfig (σ₀ ++ π ++ flattenBlocks bs)) τ := by
    simp [trace_append, exec_append]
  let g' := (g.shift (tr₁ := sys.trace (sys.exec sys.initConfig (σ₀ ++ π)) (flattenBlocks bs))
    (tr₃ := [])).cast (by rw [List.append_nil, ← htr])
  refine ⟨g', ?_⟩
  simpa [g', CompleteGetTS.cast, CompleteGetTS.shift, exec_append] using hqg

/-- Helper for `Lemma 4.1`: advance one side `(π, B, bs, q, τ)` by pausing `q` and running `p_new`. -/
private theorem lemma_4_1_advance_side {n m : ℕ} {V S TS Choice : Type}
    (impl : OneShotTimestampImpl n m V S TS Choice)
    {σ₀ π : ResolvedSched n Choice} {B U : Finset (Fin n)} {R : Finset (Fin m)}
    {bs : List (PausedBlock n m Choice)} {q p_new : Fin n} {τ : ResolvedSched n Choice}
    (hBU : Disjoint B U) (hU_untouched : ∀ p ∈ U, p ∉ σ₀.map Prod.fst)
    (hbw : impl.sys.IsBlockWrite (impl.sys.exec impl.sys.initConfig σ₀) B R π)
    (hq_not : q ∉ bs.map PausedBlock.proc) (hqU : q ∈ U) (hp_newU : p_new ∈ U)
    (hp_notS : p_new ∉ insert q (bs.map PausedBlock.proc).toFinset)
    (hvbl : ValidBlockList impl.sys (σ₀ ++ π) R U bs)
    (hτ : OnlyIn {q} τ)
    (hv : impl.sys.ValidGetTSCount (some 1) (σ₀ ++ π ++ flattenBlocks bs ++ τ))
    (hnw : ¬ impl.sys.WritesOnlyIn (impl.sys.exec impl.sys.initConfig (σ₀ ++ π)) R
      (flattenBlocks bs ++ τ)) :
    ∃ (b : PausedBlock n m Choice) (τ_new : ResolvedSched n Choice),
      b.proc = q ∧
      ((bs ++ [b]).map PausedBlock.proc).toFinset = insert q (bs.map PausedBlock.proc).toFinset ∧
      p_new ∉ (bs ++ [b]).map PausedBlock.proc ∧
      ValidBlockList impl.sys (σ₀ ++ π) R U (bs ++ [b]) ∧
      OnlyIn {p_new} τ_new ∧
      impl.sys.ValidGetTSCount (some 1) (σ₀ ++ π ++ flattenBlocks (bs ++ [b]) ++ τ_new) ∧
      impl.sys.HasCompleteGetTS
        (impl.sys.exec impl.sys.initConfig (σ₀ ++ π ++ flattenBlocks (bs ++ [b]))) τ_new := by
  let Sx := insert q (bs.map PausedBlock.proc).toFinset
  have hnw_τ : ¬ impl.sys.WritesOnlyIn
      (impl.sys.exec impl.sys.initConfig (σ₀ ++ π ++ flattenBlocks bs)) R τ := by
    intro hwτ; apply hnw; rw [WritesOnlyIn_append]
    exact ⟨hvbl.writesInR, by simpa [exec_append] using hwτ⟩
  obtain ⟨b, hbp, hvbl'⟩ := validBlockList_push impl.sys hvbl hqU hq_not hτ hv hnw_τ
  have hprocs : ((bs ++ [b]).map PausedBlock.proc).toFinset = Sx := by
    ext x; simp [Sx, hbp]
  have hP_only : OnlyIn (B ∪ Sx) (π ++ flattenBlocks (bs ++ [b])) :=
    (OnlyIn_append _ _ _).2
      ⟨OnlyIn_mono Finset.subset_union_left hbw.onlyInB,
       OnlyIn_mono (hprocs ▸ Finset.subset_union_right) hvbl'.onlyIn_procs⟩
  have hnotBS : p_new ∉ B ∪ Sx := by
    rw [Finset.mem_union]; push Not
    exact ⟨Finset.disjoint_right.1 hBU hp_newU, hp_notS⟩
  have hO0 : OnlyIn (σ₀.map Prod.fst).toFinset σ₀ := fun st hst =>
    List.mem_toFinset.2 (List.mem_map_of_mem hst)
  have hp0 : p_new ∉ (σ₀.map Prod.fst).toFinset := by simpa using hU_untouched p_new hp_newU
  have hq_ready : impl.sys.isQuiescent
      ((impl.sys.exec impl.sys.initConfig (σ₀ ++ (π ++ flattenBlocks (bs ++ [b])))).state p_new) := by
    rw [exec_append, impl.sys.exec_state_of_not_mem _ hP_only hnotBS,
        impl.sys.exec_state_of_not_mem _ hO0 hp0]
    exact impl.sys.init_quiescent p_new
  have hcnt_zero : countInvokeGetTS
      (impl.sys.trace impl.sys.initConfig (σ₀ ++ (π ++ flattenBlocks (bs ++ [b])))) p_new = 0 := by
    rw [trace_append, countInvokeGetTS_append,
        impl.sys.countInvokeGetTS_eq_zero_of_not_mem _ hO0 hp0,
        impl.sys.countInvokeGetTS_eq_zero_of_not_mem _ hP_only hnotBS]
  have hv_pre : impl.sys.ValidGetTSCount (some 1) (σ₀ ++ (π ++ flattenBlocks (bs ++ [b]))) := by
    simpa [List.append_assoc] using hvbl'.validCount
  obtain ⟨τ_new, hτn, hvn, hgn⟩ := impl.solo_getTS _ hv_pre p_new hq_ready
    (by change countInvokeGetTS _ p_new < 1; omega)
  refine ⟨b, τ_new, hbp, hprocs,
    fun hmem => hp_notS (by change p_new ∈ Sx; rw [← hprocs]; exact List.mem_toFinset.2 hmem),
    hvbl', hτn, by simpa [List.append_assoc] using hvn, by simpa [List.append_assoc] using hgn⟩

/-- Inductive partition builder for `Lemma 4.1`. -/
private theorem lemma_4_1_ind {n m : ℕ} {V S TS Choice : Type}
    (impl : OneShotTimestampImpl n m V S TS Choice)
    {σ₀ π₀ π₁ π₂ : ResolvedSched n Choice}
    {B₀ B₁ B₂ U : Finset (Fin n)} {R : Finset (Fin m)}
    (hv_π0 : impl.sys.ValidGetTSCount (some 1) (σ₀ ++ π₀))
    (hv_π1 : impl.sys.ValidGetTSCount (some 1) (σ₀ ++ π₁))
    (hv_π2 : impl.sys.ValidGetTSCount (some 1) (σ₀ ++ π₂))
    (hB0B1 : Disjoint B₀ B₁) (hB0B2 : Disjoint B₀ B₂) (hB1B2 : Disjoint B₁ B₂)
    (hB0U : Disjoint B₀ U) (hB1U : Disjoint B₁ U) (hB2U : Disjoint B₂ U)
    (hU_untouched : ∀ p ∈ U, p ∉ σ₀.map Prod.fst)
    (hbw₀ : impl.sys.IsBlockWrite (impl.sys.exec impl.sys.initConfig σ₀) B₀ R π₀)
    (hbw₁ : impl.sys.IsBlockWrite (impl.sys.exec impl.sys.initConfig σ₀) B₁ R π₁)
    (hbw₂ : impl.sys.IsBlockWrite (impl.sys.exec impl.sys.initConfig σ₀) B₂ R π₂)
    {p₀ p₁ : Fin n} (hp0U : p₀ ∈ U) (hp1U : p₁ ∈ U) (hp01 : p₀ ≠ p₁) :
    ∀ (pref : List (Fin n)), pref.Nodup → (∀ x ∈ pref, x ∈ U) → p₀ ∉ pref → p₁ ∉ pref →
      ∃ (bs₀ bs₁ : List (PausedBlock n m Choice)) (q₀ q₁ : Fin n) (τ₀ τ₁ : ResolvedSched n Choice),
        let S₀ := insert q₀ (bs₀.map PausedBlock.proc).toFinset
        let S₁ := insert q₁ (bs₁.map PausedBlock.proc).toFinset
        q₀ ∉ bs₀.map PausedBlock.proc ∧ q₁ ∉ bs₁.map PausedBlock.proc ∧
        q₀ ∈ U ∧ q₁ ∈ U ∧ Disjoint S₀ S₁ ∧ S₀ ∪ S₁ = {p₀, p₁} ∪ pref.toFinset ∧
        ValidBlockList impl.sys (σ₀ ++ π₀) R U bs₀ ∧
        ValidBlockList impl.sys (σ₀ ++ π₁) R U bs₁ ∧
        OnlyIn {q₀} τ₀ ∧ OnlyIn {q₁} τ₁ ∧
        impl.sys.ValidGetTSCount (some 1) (σ₀ ++ π₀ ++ flattenBlocks bs₀ ++ τ₀) ∧
        impl.sys.ValidGetTSCount (some 1) (σ₀ ++ π₁ ++ flattenBlocks bs₁ ++ τ₁) ∧
        impl.sys.HasCompleteGetTS
          (impl.sys.exec impl.sys.initConfig (σ₀ ++ π₀ ++ flattenBlocks bs₀)) τ₀ ∧
        impl.sys.HasCompleteGetTS
          (impl.sys.exec impl.sys.initConfig (σ₀ ++ π₁ ++ flattenBlocks bs₁)) τ₁ := by
  intro pref
  induction pref with
  | nil =>
      intro _ _ _ _
      have hready : ∀ (p : Fin n) (B : Finset (Fin n)) (π : ResolvedSched n Choice),
          p ∈ U → Disjoint B U → OnlyIn B π →
          impl.sys.isQuiescent ((impl.sys.exec impl.sys.initConfig (σ₀ ++ π)).state p) ∧
          countInvokeGetTS (impl.sys.trace impl.sys.initConfig (σ₀ ++ π)) p = 0 := by
        intro p B π hpU hBU hO
        have hO0 : OnlyIn (σ₀.map Prod.fst).toFinset σ₀ := fun st hst =>
          List.mem_toFinset.2 (List.mem_map_of_mem hst)
        have hp0 : p ∉ (σ₀.map Prod.fst).toFinset := by simpa using hU_untouched p hpU
        have hpB : p ∉ B := Finset.disjoint_right.1 hBU hpU
        exact ⟨by rw [exec_append, impl.sys.exec_state_of_not_mem _ hO hpB,
            impl.sys.exec_state_of_not_mem _ hO0 hp0]; exact impl.sys.init_quiescent p,
          by rw [trace_append, countInvokeGetTS_append,
            impl.sys.countInvokeGetTS_eq_zero_of_not_mem _ hO0 hp0,
            impl.sys.countInvokeGetTS_eq_zero_of_not_mem _ hO hpB]⟩
      have hr0 := hready p₀ B₀ π₀ hp0U hB0U hbw₀.onlyInB
      have hr1 := hready p₁ B₁ π₁ hp1U hB1U hbw₁.onlyInB
      obtain ⟨τ₀, hτ₀, hvτ0, hg0⟩ :=
        impl.solo_getTS (σ₀ ++ π₀) hv_π0 p₀ hr0.1 (by change countInvokeGetTS _ p₀ < 1; omega)
      obtain ⟨τ₁, hτ₁, hvτ1, hg1⟩ :=
        impl.solo_getTS (σ₀ ++ π₁) hv_π1 p₁ hr1.1 (by change countInvokeGetTS _ p₁ < 1; omega)
      have hvbl0 : ValidBlockList impl.sys (σ₀ ++ π₀) R U [] := {
        nodupProcs := List.nodup_nil
        procsInU := fun _ h => False.elim (List.not_mem_nil h)
        soloBlocks := fun _ h => False.elim (List.not_mem_nil h)
        regsOutsideR := fun _ h => False.elim (List.not_mem_nil h)
        writesInR := impl.sys.WritesOnlyIn_nil _ R
        validCount := by simpa [flattenBlocks] using hv_π0
        allPoised := fun _ h => False.elim (List.not_mem_nil h)
      }
      have hvbl1 : ValidBlockList impl.sys (σ₀ ++ π₁) R U [] := {
        nodupProcs := List.nodup_nil
        procsInU := fun _ h => False.elim (List.not_mem_nil h)
        soloBlocks := fun _ h => False.elim (List.not_mem_nil h)
        regsOutsideR := fun _ h => False.elim (List.not_mem_nil h)
        writesInR := impl.sys.WritesOnlyIn_nil _ R
        validCount := by simpa [flattenBlocks] using hv_π1
        allPoised := fun _ h => False.elim (List.not_mem_nil h)
      }
      refine ⟨[], [], p₀, p₁, τ₀, τ₁, by simp, by simp, hp0U, hp1U,
        by simp [hp01], by ext x; simp, hvbl0, hvbl1, hτ₀, hτ₁,
        by simpa [flattenBlocks] using hvτ0, by simpa [flattenBlocks] using hvτ1,
        by simpa [flattenBlocks] using hg0, by simpa [flattenBlocks] using hg1⟩
  | cons p_new pref ih =>
      intro hndP hPU hp0P hp1P
      simp only [List.nodup_cons] at hndP
      simp only [List.mem_cons, not_or] at hp0P hp1P
      obtain ⟨bs₀, bs₁, q₀, q₁, τ₀, τ₁, hq0_not, hq1_not, hq0U, hq1U, hdisjS, hunionS,
        hvbl0, hvbl1, hτ0, hτ1, hv0, hv1, hg0, hg1⟩ :=
        ih hndP.2 (fun x hx => hPU x (List.mem_cons_of_mem p_new hx)) hp0P.2 hp1P.2
      let S₀ := insert q₀ (bs₀.map PausedBlock.proc).toFinset
      let S₁ := insert q₁ (bs₁.map PausedBlock.proc).toFinset
      have hS0U : S₀ ⊆ U := Finset.insert_subset hq0U (fun x hx => by
        rcases List.mem_map.1 (List.mem_toFinset.1 hx) with ⟨b, hb, rfl⟩; exact hvbl0.procsInU b hb)
      have hS1U : S₁ ⊆ U := Finset.insert_subset hq1U (fun x hx => by
        rcases List.mem_map.1 (List.mem_toFinset.1 hx) with ⟨b, hb, rfl⟩; exact hvbl1.procsInU b hb)
      have hp_newU : p_new ∈ U := hPU p_new List.mem_cons_self
      have hp_notS : p_new ∉ S₀ ∪ S₁ := by
        rw [hunionS]; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          List.mem_toFinset, not_or]; exact ⟨⟨Ne.symm hp0P.1, Ne.symm hp1P.1⟩, hndP.1⟩
      have hp_notS0 : p_new ∉ S₀ := fun h => hp_notS (Finset.mem_union_left S₁ h)
      have hp_notS1 : p_new ∉ S₁ := fun h => hp_notS (Finset.mem_union_right S₀ h)
      have h21 := lemma_2_1_covering_write_outside impl (σ₀ := σ₀)
        (B₀ := B₀) (B₁ := B₁) (B₂ := B₂) (U₀ := S₀) (U₁ := S₁) (R := R)
        hv_π2 hB0B1 hB0B2 (Disjoint.mono_right hS0U hB0U) (Disjoint.mono_right hS1U hB0U)
        hB1B2 (Disjoint.mono_right hS0U hB1U) (Disjoint.mono_right hS1U hB1U)
        (Disjoint.mono_right hS0U hB2U) (Disjoint.mono_right hS1U hB2U) hdisjS
        hbw₀ hbw₁ hbw₂
      have hO0 : OnlyIn S₀ (flattenBlocks bs₀ ++ τ₀) := (OnlyIn_append S₀ _ _).2
        ⟨OnlyIn_mono (Finset.subset_insert _ _) hvbl0.onlyIn_procs,
         OnlyIn_mono (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)) hτ0⟩
      have hO1 : OnlyIn S₁ (flattenBlocks bs₁ ++ τ₁) := (OnlyIn_append S₁ _ _).2
        ⟨OnlyIn_mono (Finset.subset_insert _ _) hvbl1.onlyIn_procs,
         OnlyIn_mono (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)) hτ1⟩
      rcases h21 with hleft | hright
      · have hnw := hleft (flattenBlocks bs₀ ++ τ₀) hO0
          (by simpa [List.append_assoc] using hv0)
          (hasCompleteGetTS_after_blocks impl.sys σ₀ π₀ bs₀ τ₀ hg0)
        obtain ⟨b₀, τ_new, _, hprocs0, hpnot0, hvbl0', hτn, hvn, hgn⟩ :=
          lemma_4_1_advance_side impl hB0U hU_untouched hbw₀ hq0_not hq0U hp_newU
            hp_notS0 hvbl0 hτ0 hv0 hnw
        refine ⟨bs₀ ++ [b₀], bs₁, p_new, q₁, τ_new, τ₁, hpnot0, hq1_not, hp_newU, hq1U,
          by rw [hprocs0]; exact Finset.disjoint_insert_left.2 ⟨hp_notS1, hdisjS⟩,
          by rw [hprocs0, Finset.insert_union, hunionS, List.toFinset_cons, Finset.union_insert],
          hvbl0', hvbl1, hτn, hτ1, hvn, hv1, hgn, hg1⟩
      · have hnw := hright (flattenBlocks bs₁ ++ τ₁) hO1
          (by simpa [List.append_assoc] using hv1)
          (hasCompleteGetTS_after_blocks impl.sys σ₀ π₁ bs₁ τ₁ hg1)
        obtain ⟨b₁, τ_new, _, hprocs1, hpnot1, hvbl1', hτn, hvn, hgn⟩ :=
          lemma_4_1_advance_side impl hB1U hU_untouched hbw₁ hq1_not hq1U hp_newU
            hp_notS1 hvbl1 hτ1 hv1 hnw
        refine ⟨bs₀, bs₁ ++ [b₁], q₀, p_new, τ₀, τ_new, hq0_not, hpnot1, hq0U, hp_newU,
          by rw [hprocs1]; exact Finset.disjoint_insert_right.2 ⟨hp_notS0, hdisjS⟩,
          by rw [hprocs1, Finset.union_insert, hunionS, List.toFinset_cons, Finset.union_insert],
          hvbl0, hvbl1', hτ0, hτn, hv0, hvn, hg0, hgn⟩

/-- **Lemma 4.1 (HelmiHPW11 Section 4):** Given a reachable valid one-shot execution `σ₀`,
pairwise-disjoint block-writes `π₀, π₁, π₂` by `B₀, B₁, B₂` covering `R`, and a set `U` of at
least `2` untouched (idle) processes disjoint from `B₀ ∪ B₁ ∪ B₂`, there exist `{β, β'} = {π₀, π₁}`
and two disjoint valid paused-block lists `bs, bs'` of processes in `U` with
`bs.length + bs'.length = U.card - 1` and `bs.length ≥ U.card / 2 ≥ bs'.length`. -/
theorem lemma_4_1 {n m : ℕ} {V S TS Choice : Type}
    (impl : OneShotTimestampImpl n m V S TS Choice)
    {σ₀ π₀ π₁ π₂ : ResolvedSched n Choice}
    {B₀ B₁ B₂ U : Finset (Fin n)} {R : Finset (Fin m)}
    (hv_π0 : impl.sys.ValidGetTSCount (some 1) (σ₀ ++ π₀))
    (hv_π1 : impl.sys.ValidGetTSCount (some 1) (σ₀ ++ π₁))
    (hv_π2 : impl.sys.ValidGetTSCount (some 1) (σ₀ ++ π₂))
    (hB0B1 : Disjoint B₀ B₁) (hB0B2 : Disjoint B₀ B₂) (hB1B2 : Disjoint B₁ B₂)
    (hB0U : Disjoint B₀ U) (hB1U : Disjoint B₁ U) (hB2U : Disjoint B₂ U)
    (hU_untouched : ∀ p ∈ U, p ∉ σ₀.map Prod.fst)
    (hU2 : 2 ≤ U.card)
    (hbw₀ : impl.sys.IsBlockWrite (impl.sys.exec impl.sys.initConfig σ₀) B₀ R π₀)
    (hbw₁ : impl.sys.IsBlockWrite (impl.sys.exec impl.sys.initConfig σ₀) B₁ R π₁)
    (hbw₂ : impl.sys.IsBlockWrite (impl.sys.exec impl.sys.initConfig σ₀) B₂ R π₂) :
    ∃ (isSwapped : Bool) (bs bs' : List (PausedBlock n m Choice)),
      let β := if isSwapped then π₁ else π₀
      let β' := if isSwapped then π₀ else π₁
      let B_b := if isSwapped then B₀ else B₁
      bs.length + bs'.length = U.card - 1 ∧
      U.card / 2 ≤ bs.length ∧
      bs'.length ≤ U.card / 2 ∧
      Disjoint (bs.map PausedBlock.proc).toFinset (bs'.map PausedBlock.proc).toFinset ∧
      ValidBlockList impl.sys (σ₀ ++ β) R U bs ∧
      ValidBlockList impl.sys (σ₀ ++ β ++ flattenBlocks bs ++ β') R U bs' ∧
      impl.sys.IsBlockWrite (impl.sys.exec impl.sys.initConfig (σ₀ ++ β ++ flattenBlocks bs))
        B_b R β' ∧
      impl.sys.ValidGetTSCount (some 1) (σ₀ ++ β ++ flattenBlocks bs ++ β') := by
  have hlenU : 2 ≤ U.toList.length := by simpa [Finset.length_toList] using hU2
  have hndU : U.toList.Nodup := Finset.nodup_toList U
  cases hUlist : U.toList with
  | nil => rw [hUlist] at hlenU; simp at hlenU
  | cons p₀ tl₁ =>
    cases htl1 : tl₁ with
    | nil => rw [hUlist, htl1] at hlenU; simp at hlenU
    | cons p₁ rest =>
      rw [hUlist, htl1] at hndU
      simp only [List.nodup_cons, List.mem_cons, not_or] at hndU
      have hp0U : p₀ ∈ U := Finset.mem_toList.1 (by rw [hUlist]; simp)
      have hp1U : p₁ ∈ U := Finset.mem_toList.1 (by rw [hUlist, htl1]; simp)
      have hrestU : ∀ x ∈ rest, x ∈ U := fun x hx =>
        Finset.mem_toList.1 (by rw [hUlist, htl1]; simp [hx])
      obtain ⟨bs₀, bs₁, q₀, q₁, τ₀, τ₁, hq0_not, hq1_not, hq0U, hq1U, hdisjS, hunionS,
        hvbl0, hvbl1, hτ0, hτ1, hv0, hv1, hg0, hg1⟩ :=
        lemma_4_1_ind impl hv_π0 hv_π1 hv_π2 hB0B1 hB0B2 hB1B2 hB0U hB1U hB2U hU_untouched
          hbw₀ hbw₁ hbw₂ hp0U hp1U hndU.1.1 rest hndU.2.2 hrestU hndU.1.2 hndU.2.1
      let S₀ := insert q₀ (bs₀.map PausedBlock.proc).toFinset
      let S₁ := insert q₁ (bs₁.map PausedBlock.proc).toFinset
      have hunionU : S₀ ∪ S₁ = U := by
        rw [hunionS]; ext x
        have hmem : x ∈ U ↔ x ∈ U.toList := (Finset.mem_toList).symm
        rw [hmem, hUlist, htl1]; simp
      have hS0U : S₀ ⊆ U := by rw [← hunionU]; exact Finset.subset_union_left
      have hS1U : S₁ ⊆ U := by rw [← hunionU]; exact Finset.subset_union_right
      have h21 := lemma_2_1_covering_write_outside impl (σ₀ := σ₀)
        (B₀ := B₀) (B₁ := B₁) (B₂ := B₂) (U₀ := S₀) (U₁ := S₁) (R := R)
        hv_π2 hB0B1 hB0B2 (Disjoint.mono_right hS0U hB0U) (Disjoint.mono_right hS1U hB0U)
        hB1B2 (Disjoint.mono_right hS0U hB1U) (Disjoint.mono_right hS1U hB1U)
        (Disjoint.mono_right hS0U hB2U) (Disjoint.mono_right hS1U hB2U) hdisjS
        hbw₀ hbw₁ hbw₂
      have hO0 : OnlyIn S₀ (flattenBlocks bs₀ ++ τ₀) :=
        (OnlyIn_append S₀ _ _).2
          ⟨OnlyIn_mono (Finset.subset_insert _ _) hvbl0.onlyIn_procs,
           OnlyIn_mono (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)) hτ0⟩
      have hO1 : OnlyIn S₁ (flattenBlocks bs₁ ++ τ₁) :=
        (OnlyIn_append S₁ _ _).2
          ⟨OnlyIn_mono (Finset.subset_insert _ _) hvbl1.onlyIn_procs,
           OnlyIn_mono (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)) hτ1⟩
      have hpair : ∃ (bsA bsB : List (PausedBlock n m Choice)),
          bsA.length + bsB.length = U.card - 1 ∧
          Disjoint (bsA.map PausedBlock.proc).toFinset (bsB.map PausedBlock.proc).toFinset ∧
          ValidBlockList impl.sys (σ₀ ++ π₀) R U bsA ∧
          ValidBlockList impl.sys (σ₀ ++ π₁) R U bsB := by
        have hsum_card : S₀.card + S₁.card = U.card := by
          rw [← Finset.card_union_of_disjoint hdisjS, hunionU]
        have hS0_c : S₀.card = bs₀.length + 1 := by
          rw [Finset.card_insert_of_notMem (by simpa using hq0_not),
              List.toFinset_card_of_nodup hvbl0.nodupProcs, List.length_map]
        have hS1_c : S₁.card = bs₁.length + 1 := by
          rw [Finset.card_insert_of_notMem (by simpa using hq1_not),
              List.toFinset_card_of_nodup hvbl1.nodupProcs, List.length_map]
        rcases h21 with hleft | hright
        · have hnw := hleft (flattenBlocks bs₀ ++ τ₀) hO0
            (by simpa [List.append_assoc] using hv0)
            (hasCompleteGetTS_after_blocks impl.sys σ₀ π₀ bs₀ τ₀ hg0)
          have hnw_τ0 : ¬ impl.sys.WritesOnlyIn
              (impl.sys.exec impl.sys.initConfig (σ₀ ++ π₀ ++ flattenBlocks bs₀)) R τ₀ := by
            intro hwτ; apply hnw; rw [WritesOnlyIn_append]
            exact ⟨hvbl0.writesInR, by simpa [exec_append] using hwτ⟩
          obtain ⟨b₀, hb₀p, hvbl0'⟩ :=
            validBlockList_push impl.sys hvbl0 hq0U hq0_not hτ0 hv0 hnw_τ0
          have hprocs0 : ((bs₀ ++ [b₀]).map PausedBlock.proc).toFinset = S₀ := by
            ext x; simp [S₀, hb₀p]
          refine ⟨bs₀ ++ [b₀], bs₁, by simp; omega, ?_, hvbl0', hvbl1⟩
          rw [hprocs0]; exact Disjoint.mono_right (Finset.subset_insert _ _) hdisjS
        · have hnw := hright (flattenBlocks bs₁ ++ τ₁) hO1
            (by simpa [List.append_assoc] using hv1)
            (hasCompleteGetTS_after_blocks impl.sys σ₀ π₁ bs₁ τ₁ hg1)
          have hnw_τ1 : ¬ impl.sys.WritesOnlyIn
              (impl.sys.exec impl.sys.initConfig (σ₀ ++ π₁ ++ flattenBlocks bs₁)) R τ₁ := by
            intro hwτ; apply hnw; rw [WritesOnlyIn_append]
            exact ⟨hvbl1.writesInR, by simpa [exec_append] using hwτ⟩
          obtain ⟨b₁, hb₁p, hvbl1'⟩ :=
            validBlockList_push impl.sys hvbl1 hq1U hq1_not hτ1 hv1 hnw_τ1
          have hprocs1 : ((bs₁ ++ [b₁]).map PausedBlock.proc).toFinset = S₁ := by
            ext x; simp [S₁, hb₁p]
          refine ⟨bs₀, bs₁ ++ [b₁], by simp; omega, ?_, hvbl0, hvbl1'⟩
          rw [hprocs1]; exact Disjoint.mono_left (Finset.subset_insert _ _) hdisjS
      obtain ⟨bsA, bsB, hsum_ab, hdisj_ab, hvA, hvB⟩ := hpair
      by_cases hcmp : bsB.length ≤ bsA.length
      · obtain ⟨hvB', hbw1', hvc'⟩ :=
          validBlockList_transfer impl.sys hB0B1 hB0U hB1U hdisj_ab hbw₀ hbw₁ hvA hvB
        exact ⟨false, bsA, bsB, hsum_ab, by omega, by omega, hdisj_ab, hvA, hvB', hbw1', hvc'⟩
      · obtain ⟨hvA', hbw0', hvc'⟩ :=
          validBlockList_transfer impl.sys hB0B1.symm hB1U hB0U hdisj_ab.symm hbw₁ hbw₀ hvB hvA
        exact ⟨true, bsB, bsA, by omega, by omega, by omega, hdisj_ab.symm, hvB, hvA', hbw0', hvc'⟩

/-- State packaged by one iteration of the Section 4 stepped-diagonal construction. -/
structure SteppedDiagState {n m : ℕ} {V S TS Choice : Type}
    (impl : OneShotTimestampImpl n m V S TS Choice) (mTarget : ℕ) where
  sched : ResolvedSched n Choice
  hvalid : impl.sys.ValidGetTSCount (some 1) sched
  idle : Finset (Fin n)
  huntouched : ∀ p ∈ idle, p ∉ sched.map Prod.fst
  R : Finset (Fin m)
  j : ℕ
  hj_card : R.card = j
  ℓ : ℕ
  δ : ℕ
  hℓδ : ℓ + δ = mTarget
  hj_lt_ℓ : j < ℓ
  w : CoveringWitness impl.sys (some 1) sched idleᶜ
  hinv_c : (∑ r ∈ Rᶜ, w.coverCount r) + idle.card - 1 ≥ tri (mTarget - j)
  htelescope : n - idle.card ≤ (tri mTarget - tri (mTarget - j)) + ∑ r ∈ Rᶜ, w.coverCount r
  hinv_d : 2 ^ δ * idle.card ≤ n
  hinv_e : ∀ r ∈ R, ℓ - j ≤ w.coverCount r
  hinv_f : Constrained w.coverCount Rᶜ (ℓ - j)

/-- In any `SteppedDiagState` with `mTarget = Nat.sqrt (2 * n)` and `n ≥ 3`, the number of idle
processes satisfies `2 ≤ st.idle.card` (refuting `|idle| ≤ 1`). -/
theorem SteppedDiagState.two_le_idle {n m : ℕ} {V S TS Choice : Type}
    {impl : OneShotTimestampImpl n m V S TS Choice}
    (hn : 3 ≤ n) (st : SteppedDiagState impl (Nat.sqrt (2 * n))) :
    2 ≤ st.idle.card := by
  have hpos : 1 ≤ st.ℓ - st.j := by have := st.hj_lt_ℓ; omega
  have hsum_Rc : ∑ r ∈ st.Rᶜ, st.w.coverCount r ≤ tri (st.ℓ - st.j) := by
    have h := sum_le_of_constrained_pos hpos st.hinv_f st.Rᶜ Finset.Subset.rfl
    omega
  have htri_le : tri (st.ℓ - st.j) ≤ tri (Nat.sqrt (2 * n) - st.j) :=
    tri_mono (by have := st.hℓδ; omega)
  have htri_lt : tri (Nat.sqrt (2 * n)) < n - 1 := tri_sqrt_two_mul_lt hn
  have hmono : tri (Nat.sqrt (2 * n) - st.j) ≤ tri (Nat.sqrt (2 * n)) := tri_mono (by omega)
  have htel := st.htelescope
  omega

/-- Helper: extend a `CoveringWitness` across `σ_pre ++ flattenBlocks bs`, removing `consumed`
block-write processes from `R` and adding all `bs` processes onto `Rᶜ`. -/
private theorem extend_witness_with_blocks {n m : ℕ} {V S TS Choice : Type}
    {sys : TimestampSys n m V S TS Choice}
    {σ_old : ResolvedSched n Choice} {idle : Finset (Fin n)}
    {w : CoveringWitness sys (some 1) σ_old idleᶜ}
    {R : Finset (Fin m)} {σ_pre : ResolvedSched n Choice} {consumed : Finset (Fin n)}
    (hpre_only : OnlyIn consumed σ_pre)
    (hcons_disj_Rc : ∀ r ∈ Rᶜ, Disjoint (w.coverers r) consumed)
    {bs : List (PausedBlock n m Choice)}
    (hbs : ValidBlockList sys (σ_old ++ σ_pre) R idle bs) :
    let idle' := idle \ (bs.map PausedBlock.proc).toFinset
    ∃ w' : CoveringWitness sys (some 1) (σ_old ++ σ_pre ++ flattenBlocks bs) idle'ᶜ,
      (∀ r ∈ R, w'.coverers r = w.coverers r \ consumed) ∧
      (∀ r ∈ R, w'.coverCount r = (w.coverers r \ consumed).card) ∧
      (∀ r ∈ Rᶜ, w'.coverCount r =
        w.coverCount r + (bs.filter (fun b => b.reg == r)).length) := by
  intro idle'
  let Sbs := (bs.map PausedBlock.proc).toFinset
  have hSbs_sub_idle : Sbs ⊆ idle := by
    intro p hp; rcases List.mem_map.1 (List.mem_toFinset.1 hp) with ⟨b, hb, rfl⟩
    exact hbs.procsInU b hb
  have hnot_step : ∀ p ∈ w.dom \ consumed, p ∉ consumed ∧ p ∉ Sbs := by
    intro p hp
    rcases Finset.mem_sdiff.1 hp with ⟨hpdom, hpnc⟩
    have hp_not_idle : p ∉ idle := Finset.mem_compl.1 (w.dom_subset hpdom)
    exact ⟨hpnc, fun h => hp_not_idle (hSbs_sub_idle h)⟩
  let findBlock : Fin n → Option (PausedBlock n m Choice) :=
    fun p => bs.find? (fun b => b.proc == p)
  have hfind_some : ∀ p b, findBlock p = some b → b ∈ bs ∧ b.proc = p := fun p b hf =>
    ⟨List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩
  have hblock_uniq : ∀ (l : List (PausedBlock n m Choice)), (l.map PausedBlock.proc).Nodup →
      ∀ b₁ ∈ l, ∀ b₂ ∈ l, b₁.proc = b₂.proc → b₁ = b₂ := by
    intro l
    induction l with
    | nil => intro _ _ h; cases h
    | cons a l ih =>
        intro hnd b₁ hb₁ b₂ hb₂ heq
        simp only [List.map_cons, List.nodup_cons] at hnd
        rcases List.mem_cons.1 hb₁ with rfl | h1 <;> rcases List.mem_cons.1 hb₂ with rfl | h2
        · rfl
        · exact False.elim (hnd.1 (heq ▸ List.mem_map_of_mem h2))
        · exact False.elim (hnd.1 (heq.symm ▸ List.mem_map_of_mem h1))
        · exact ih hnd.2 b₁ h1 b₂ h2 heq
  have hfind_eq_some_of_mem : ∀ b ∈ bs, findBlock b.proc = some b := by
    intro b hb
    have hex : (findBlock b.proc).isSome :=
      List.find?_isSome.2 ⟨b, hb, beq_self_eq_true b.proc⟩
    rcases Option.isSome_iff_exists.1 hex with ⟨b', hb'⟩
    obtain ⟨hb'_mem, hb'_proc⟩ := hfind_some b.proc b' hb'
    have heq := hblock_uniq bs hbs.nodupProcs b' hb'_mem b hb hb'_proc
    rwa [heq] at hb'
  let w' : CoveringWitness sys (some 1) (σ_old ++ σ_pre ++ flattenBlocks bs) idle'ᶜ := {
    cov := fun p =>
      match findBlock p with
      | some b => some (b.reg, b.choice)
      | none => if p ∈ consumed then none else w.cov p
    dom_sub := fun p rc hcov => by
      simp only [Finset.mem_compl, idle', Finset.mem_sdiff]
      cases hf : findBlock p with
      | some b =>
          obtain ⟨hb, hbp⟩ := hfind_some p b hf
          intro h; exact h.2 (List.mem_toFinset.2 (hbp ▸ List.mem_map_of_mem hb))
      | none =>
          simp only [hf] at hcov
          by_cases hpc : p ∈ consumed
          · simp [hpc] at hcov
          · simp only [hpc, ↓reduceIte] at hcov
            intro h; exact (Finset.mem_compl.1 (w.dom_sub p rc hcov)) h.1
    poised := fun p r ch hcov => by
      cases hf : findBlock p with
      | some b =>
          simp only [hf, Option.some.injEq, Prod.mk.injEq] at hcov
          rcases hcov with ⟨rfl, rfl⟩
          obtain ⟨hb, hbp⟩ := hfind_some p b hf; subst hbp
          exact (hbs.allPoised b hb).1
      | none =>
          simp only [hf] at hcov
          by_cases hpc : p ∈ consumed
          · simp [hpc] at hcov
          · simp only [hpc, ↓reduceIte] at hcov
            have hpdom : p ∈ w.dom := (w.mem_dom_iff p).2 ⟨r, ch, hcov⟩
            obtain ⟨hpnc, hpns⟩ := hnot_step p (Finset.mem_sdiff.2 ⟨hpdom, hpc⟩)
            have hst_eq : (sys.exec sys.initConfig (σ_old ++ σ_pre ++ flattenBlocks bs)).state p =
                (sys.exec sys.initConfig σ_old).state p := by
              rw [exec_append, sys.exec_state_of_not_mem _ hbs.onlyIn_procs hpns,
                  exec_append, sys.exec_state_of_not_mem _ hpre_only hpnc]
            unfold PoisedWrite; rw [hst_eq]; exact w.poised p r ch hcov
    budget := fun p r ch hcov => by
      cases hf : findBlock p with
      | some b =>
          simp only [hf, Option.some.injEq, Prod.mk.injEq] at hcov
          rcases hcov with ⟨rfl, rfl⟩
          obtain ⟨hb, hbp⟩ := hfind_some p b hf; subst hbp
          exact (hbs.allPoised b hb).2
      | none =>
          simp only [hf] at hcov
          by_cases hpc : p ∈ consumed
          · simp [hpc] at hcov
          · simp only [hpc, ↓reduceIte] at hcov
            have hpdom : p ∈ w.dom := (w.mem_dom_iff p).2 ⟨r, ch, hcov⟩
            obtain ⟨hpnc, hpns⟩ := hnot_step p (Finset.mem_sdiff.2 ⟨hpdom, hpc⟩)
            have hst_eq : (sys.exec sys.initConfig (σ_old ++ σ_pre ++ flattenBlocks bs)).state p =
                (sys.exec sys.initConfig σ_old).state p := by
              rw [exec_append, sys.exec_state_of_not_mem _ hbs.onlyIn_procs hpns,
                  exec_append, sys.exec_state_of_not_mem _ hpre_only hpnc]
            have hcnt_eq : countInvokeGetTS
                (sys.trace sys.initConfig (σ_old ++ σ_pre ++ flattenBlocks bs)) p =
                countInvokeGetTS (sys.trace sys.initConfig σ_old) p := by
              rw [trace_append, countInvokeGetTS_append,
                  sys.countInvokeGetTS_eq_zero_of_not_mem _ hbs.onlyIn_procs hpns, add_zero,
                  trace_append, countInvokeGetTS_append,
                  sys.countInvokeGetTS_eq_zero_of_not_mem _ hpre_only hpnc, add_zero]
            rw [hcnt_eq, hst_eq]; exact w.budget p r ch hcov
  }
  have hcov_R_set : ∀ r ∈ R, w'.coverers r = w.coverers r \ consumed := by
    intro r hrR
    ext p
    simp only [CoveringWitness.mem_coverers_iff, Finset.mem_sdiff, w']
    cases hf : findBlock p with
    | some b =>
        obtain ⟨hb, hbp⟩ := hfind_some p b hf
        have hne : b.reg ≠ r := fun heq => hbs.regsOutsideR b hb (heq ▸ hrR)
        have hnot_dom : p ∉ w.dom := fun h =>
          (Finset.mem_compl.1 (w.dom_subset h)) (hbp ▸ hbs.procsInU b hb)
        constructor
        · rintro ⟨_, hEq⟩; exact False.elim (hne (congrArg Prod.fst (Option.some.inj hEq)))
        · rintro ⟨⟨ch, hcov⟩, _⟩; exact False.elim (hnot_dom ((w.mem_dom_iff p).2 ⟨r, ch, hcov⟩))
    | none =>
        by_cases hpc : p ∈ consumed <;> simp [hpc]
  refine ⟨w', hcov_R_set, fun r hrR => by simp [CoveringWitness.coverCount, hcov_R_set r hrR], ?_⟩
  intro r hrRc
  let B_r : Finset (Fin n) := ((bs.filter (fun b => b.reg == r)).map PausedBlock.proc).toFinset
  have hdisj_r : Disjoint (w.coverers r) B_r := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hp_not_idle : p ∉ idle := by
      obtain ⟨ch, hcov⟩ := (w.mem_coverers_iff r p).1 hp1
      exact Finset.mem_compl.1 (w.dom_sub p (r, ch) hcov)
    rcases List.mem_map.1 (List.mem_toFinset.1 hp2) with ⟨b, hb, rfl⟩
    exact hp_not_idle (hbs.procsInU b (List.mem_filter.1 hb).1)
  have hset : w'.coverers r = w.coverers r ∪ B_r := by
    ext p
    simp only [CoveringWitness.mem_coverers_iff, Finset.mem_union, w']
    cases hf : findBlock p with
    | some b =>
        obtain ⟨hb, hbp⟩ := hfind_some p b hf
        have hnot_w : ¬ ∃ ch, w.cov p = some (r, ch) := by
          rintro ⟨ch, hcov⟩
          exact (Finset.mem_compl.1 (w.dom_sub p (r, ch) hcov)) (hbp ▸ hbs.procsInU b hb)
        constructor
        · rintro ⟨_, hEq⟩
          have hbr : b.reg = r := congrArg Prod.fst (Option.some.inj hEq)
          right
          exact List.mem_toFinset.2 (List.mem_map.2
            ⟨b, List.mem_filter.2 ⟨hb, by simp [hbr]⟩, hbp⟩)
        · rintro (hw | hBr)
          · exact False.elim (hnot_w hw)
          · rcases List.mem_map.1 (List.mem_toFinset.1 hBr) with ⟨b', hb', hb'p⟩
            have hb'm := (List.mem_filter.1 hb').1
            have hb'r : b'.reg = r := by simpa using (List.mem_filter.1 hb').2
            have hf' := hfind_eq_some_of_mem b' hb'm
            rw [hb'p, hf] at hf'
            have hbb : b = b' := Option.some.inj hf'
            exact ⟨b.choice, by simp only [hbb, hb'r]⟩
    | none =>
        have hpnot_B : p ∉ B_r := by
          intro hpB
          rcases List.mem_map.1 (List.mem_toFinset.1 hpB) with ⟨b, hb, rfl⟩
          have hf' := hfind_eq_some_of_mem b (List.mem_filter.1 hb).1
          rw [hf] at hf'; cases hf'
        have hpnc_of_w : (∃ ch, w.cov p = some (r, ch)) → p ∉ consumed := by
          rintro ⟨ch, hcov⟩
          exact Finset.disjoint_left.1 (hcons_disj_Rc r hrRc)
            ((w.mem_coverers_iff r p).2 ⟨ch, hcov⟩)
        by_cases hpc : p ∈ consumed
        · simp only [hpc, ↓reduceIte, reduceCtorEq, exists_false, hpnot_B, or_false, false_iff]
          intro hw; exact hpnc_of_w hw hpc
        · simp [hpc, hpnot_B]
  have hnd_r : ((bs.filter (fun b => b.reg == r)).map PausedBlock.proc).Nodup :=
    hbs.nodupProcs.sublist (List.Sublist.map PausedBlock.proc (List.filter_sublist))
  have hcard_Br : B_r.card = (bs.filter (fun b => b.reg == r)).length := by
    rw [List.toFinset_card_of_nodup hnd_r, List.length_map]
  simp only [CoveringWitness.coverCount, hset, Finset.card_union_of_disjoint hdisj_r, hcard_Br]

/-- Subcase A of `steppedDiag_advance`: when `StrictConstrained` ALREADY fails in `st` (0 block-writes). -/
private theorem steppedDiag_advance_subcaseA {n m : ℕ} {V S TS Choice : Type}
    (impl : OneShotTimestampImpl n m V S TS Choice)
    (st : SteppedDiagState impl (Nat.sqrt (2 * n)))
    (hgap : 3 ≤ st.ℓ - st.j)
    (hsc : ¬ StrictConstrained st.w.coverCount st.Rᶜ (st.ℓ - st.j)) :
    ∃ st' : SteppedDiagState impl (Nat.sqrt (2 * n)), st.j < st'.j := by
  let mT := Nat.sqrt (2 * n)
  let B := st.ℓ - st.j
  have hzero_st : ∀ Q ⊆ st.Rᶜ, Q.card = B → ∃ r ∈ Q, st.w.coverCount r = 0 := by
    intro Q hQ hQc
    obtain ⟨r, hrQ, hle⟩ := st.hinv_f Q hQ (by omega) (by omega)
    exact ⟨r, hrQ, by omega⟩
  have hQ_ex : ∃ Q ⊆ st.Rᶜ, 1 ≤ Q.card ∧ Q.card < B ∧
      ∀ r ∈ Q, B - Q.card ≤ st.w.coverCount r := by
    by_contra hnone; push Not at hnone; apply hsc
    refine ⟨fun Q hQ hQ1 hQlt => ?_, hzero_st⟩
    obtain ⟨r, hrQ, hlt⟩ := hnone Q hQ hQ1 hQlt
    exact ⟨r, hrQ, by omega⟩
  obtain ⟨Q, hQRc, hQ1, hQlt, hQfull⟩ := hQ_ex
  have hdisj_RQ : Disjoint st.R Q := by
    rw [Finset.disjoint_right]; intro r hrQ; exact Finset.mem_compl.1 (hQRc hrQ)
  let R' := st.R ∪ Q
  have hR'_card : R'.card = st.j + Q.card := by
    rw [Finset.card_union_of_disjoint hdisj_RQ, st.hj_card]
  have hR'c_eq : R'ᶜ = st.Rᶜ \ Q := by
    ext r; simp only [Finset.mem_compl, Finset.mem_sdiff, Finset.mem_union, R']; tauto
  have hsum_Q : ∑ r ∈ Q, st.w.coverCount r ≤
      tri (Nat.sqrt (2 * n) - st.j) - tri (Nat.sqrt (2 * n) - (st.j + Q.card)) := by
    have h1 := sum_le_of_constrained_pos (by omega : 1 ≤ B) st.hinv_f Q hQRc
    have h2 : tri B - tri (B - Q.card) ≤
        tri (Nat.sqrt (2 * n) - st.j) - tri (Nat.sqrt (2 * n) - st.j - Q.card) := by
      have ha : B = (B - Q.card) + Q.card := by omega
      have hb : Nat.sqrt (2 * n) - st.j = (Nat.sqrt (2 * n) - st.j - Q.card) + Q.card := by
        have := st.hℓδ; omega
      have hab : B - Q.card ≤ Nat.sqrt (2 * n) - st.j - Q.card := by have := st.hℓδ; omega
      have hsm := tri_slice_mono hab Q.card
      rw [← ha, ← hb] at hsm
      exact hsm
    have hsub_eq : Nat.sqrt (2 * n) - st.j - Q.card = Nat.sqrt (2 * n) - (st.j + Q.card) := by omega
    rw [← hsub_eq]
    exact le_trans h1 h2
  have hdisj_QRc' : Disjoint Q R'ᶜ := by
    rw [Finset.disjoint_right]; intro r hr hrQ
    exact (Finset.mem_compl.1 hr) (Finset.mem_union_right st.R hrQ)
  have hsum_split : ∑ r ∈ st.Rᶜ, st.w.coverCount r =
      (∑ r ∈ Q, st.w.coverCount r) + ∑ r ∈ R'ᶜ, st.w.coverCount r := by
    have hRc_split : st.Rᶜ = Q ∪ R'ᶜ := by
      ext r; simp only [Finset.mem_compl, Finset.mem_union, R']
      constructor
      · intro hr; by_cases hrQ : r ∈ Q
        · exact Or.inl hrQ
        · exact Or.inr (by tauto)
      · rintro (hrQ | hr)
        · exact Finset.mem_compl.1 (hQRc hrQ)
        · tauto
    rw [hRc_split, Finset.sum_union hdisj_QRc']
  have htri_mono_j : tri (Nat.sqrt (2 * n) - (st.j + Q.card)) ≤ tri (Nat.sqrt (2 * n) - st.j) :=
    tri_mono (by omega)
  have htri_mono_m : tri (Nat.sqrt (2 * n) - st.j) ≤ tri (Nat.sqrt (2 * n)) := tri_mono (by omega)
  exact ⟨{
    sched := st.sched, hvalid := st.hvalid, idle := st.idle, huntouched := st.huntouched
    R := R', j := st.j + Q.card, hj_card := hR'_card, ℓ := st.ℓ, δ := st.δ
    hℓδ := st.hℓδ, hj_lt_ℓ := by omega, w := st.w
    hinv_c := by have := st.hinv_c; omega
    htelescope := by have := st.htelescope; omega
    hinv_d := st.hinv_d
    hinv_e := fun r hr => by
      rcases Finset.mem_union.1 hr with hrR | hrQ
      · have := st.hinv_e r hrR; omega
      · have := hQfull r hrQ; omega
    hinv_f := by
      rw [hR'c_eq]
      simpa [Nat.sub_sub] using constrained_sdiff_of_full st.hinv_f hQRc hQ1 hQlt hQfull
  }, by dsimp only; omega⟩

/-- Helper realizing the concrete configuration and `CoveringWitness` at prefix `t` of `bs ++ bs'`. -/
private theorem steppedDiag_realize_prefix {n m : ℕ} {V S TS Choice : Type}
    (impl : OneShotTimestampImpl n m V S TS Choice)
    (st : SteppedDiagState impl (Nat.sqrt (2 * n)))
    {B_a B_b : Finset (Fin n)} {β β' : ResolvedSched n Choice}
    {bs bs' : List (PausedBlock n m Choice)}
    (hBa_idle : Disjoint B_a st.idle)
    (hBa_inter : ∀ r ∈ st.R, (st.w.coverers r ∩ B_a).card = 1)
    (hBa_out : ∀ r, r ∉ st.R → Disjoint (st.w.coverers r) B_a)
    (hbwa : impl.sys.IsBlockWrite (impl.sys.exec impl.sys.initConfig st.sched) B_a st.R β)
    (hBb_dom : B_b ⊆ st.w.dom) (hBb_idle : Disjoint B_b st.idle) (hBab : Disjoint B_a B_b)
    (hBb_inter : ∀ r ∈ st.R, (st.w.coverers r ∩ B_b).card = 1)
    (hBb_out : ∀ r, r ∉ st.R → Disjoint (st.w.coverers r) B_b)
    (hdisj_bs : Disjoint (bs.map PausedBlock.proc).toFinset (bs'.map PausedBlock.proc).toFinset)
    (hv_bs : ValidBlockList impl.sys (st.sched ++ β) st.R st.idle bs)
    (hv_bs' : ValidBlockList impl.sys (st.sched ++ β ++ flattenBlocks bs ++ β') st.R st.idle bs')
    (hbw_b : impl.sys.IsBlockWrite (impl.sys.exec impl.sys.initConfig (st.sched ++ β ++ flattenBlocks bs))
      B_b st.R β')
    {t : ℕ} (htle : t ≤ (bs ++ bs').length) :
    ∃ (σ_t : ResolvedSched n Choice) (_hv_t : impl.sys.ValidGetTSCount (some 1) σ_t)
      (idle_t : Finset (Fin n)) (_hu_t : ∀ p ∈ idle_t, p ∉ σ_t.map Prod.fst)
      (w_t : CoveringWitness impl.sys (some 1) σ_t idle_tᶜ),
      idle_t.card = st.idle.card - t ∧
      (∀ r ∈ st.Rᶜ, w_t.coverCount r =
        st.w.coverCount r + (((bs ++ bs').take t).filter (fun b => b.reg == r)).length) ∧
      (t ≤ bs.length → ∀ r ∈ st.R, st.ℓ - st.j - 1 ≤ w_t.coverCount r) ∧
      (bs.length < t → ∀ r ∈ st.R, st.ℓ - st.j - 2 ≤ w_t.coverCount r) := by
  by_cases ht_le_bs : t ≤ bs.length
  · have hv_take := hv_bs.take t
    obtain ⟨w_t, _, hR_t, hRc_t⟩ := extend_witness_with_blocks (w := st.w) (R := st.R)
      hbwa.onlyInB (fun r hr => hBa_out r (Finset.mem_compl.1 hr)) hv_take
    let idle_t := st.idle \ ((bs.take t).map PausedBlock.proc).toFinset
    have hsub_t : ((bs.take t).map PausedBlock.proc).toFinset ⊆ st.idle := by
      intro p hp; rcases List.mem_map.1 (List.mem_toFinset.1 hp) with ⟨b, hb, rfl⟩
      exact hv_take.procsInU b hb
    have hcard_t : idle_t.card = st.idle.card - t := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub_t,
          List.toFinset_card_of_nodup hv_take.nodupProcs,
          List.length_map, List.length_take, Nat.min_eq_left ht_le_bs]
    have htake_eq : (bs ++ bs').take t = bs.take t := List.take_append_of_le_length ht_le_bs
    have hu_t : ∀ p ∈ idle_t, p ∉ (st.sched ++ β ++ flattenBlocks (bs.take t)).map Prod.fst := by
      intro p hp
      rcases Finset.mem_sdiff.1 hp with ⟨hp_idle, hp_not_bs⟩
      simp only [List.map_append, List.mem_append, not_or]
      refine ⟨⟨st.huntouched p hp_idle, ?_⟩, ?_⟩
      · intro hmem; rcases List.mem_map.1 hmem with ⟨x, hx, rfl⟩
        exact Finset.disjoint_right.1 hBa_idle hp_idle (hbwa.onlyInB x hx)
      · intro hmem; rcases List.mem_map.1 hmem with ⟨x, hx, rfl⟩
        exact hp_not_bs (hv_take.onlyIn_procs x hx)
    refine ⟨st.sched ++ β ++ flattenBlocks (bs.take t), hv_take.validCount, idle_t, hu_t, w_t,
      hcard_t, fun r hr => by rw [hRc_t r hr, htake_eq], fun _ r hr => ?_, fun hlt => by omega⟩
    rw [hR_t r hr]
    have hcov_r := st.hinv_e r hr
    have hint_r := hBa_inter r hr
    have hsdiff := Finset.card_sdiff_add_card_inter (st.w.coverers r) B_a
    simp only [CoveringWitness.coverCount] at hcov_r ⊢
    omega
  · let t' := t - bs.length
    have ht'_le : t' ≤ bs'.length := by simp only [List.length_append] at htle; omega
    have hv_take' := hv_bs'.take t'
    obtain ⟨w_mid, hRset_mid, hR_mid, hRc_mid⟩ := extend_witness_with_blocks (w := st.w) (R := st.R)
      hbwa.onlyInB (fun r hr => hBa_out r (Finset.mem_compl.1 hr)) hv_bs
    let idle_mid := st.idle \ (bs.map PausedBlock.proc).toFinset
    have hv_take'_mid : ValidBlockList impl.sys (st.sched ++ β ++ flattenBlocks bs ++ β')
        st.R idle_mid (bs'.take t') := {
      nodupProcs := hv_take'.nodupProcs
      procsInU := fun b hb => Finset.mem_sdiff.2 ⟨hv_take'.procsInU b hb,
        Finset.disjoint_right.1 hdisj_bs
          (List.mem_toFinset.2 (List.mem_map_of_mem (List.mem_of_mem_take hb)))⟩
      soloBlocks := hv_take'.soloBlocks
      regsOutsideR := hv_take'.regsOutsideR
      writesInR := hv_take'.writesInR
      validCount := hv_take'.validCount
      allPoised := hv_take'.allPoised
    }
    have hBb_disj_Rc_mid : ∀ r ∈ st.Rᶜ, Disjoint (w_mid.coverers r) B_b := by
      intro r hrRc
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨r', ch', hcov'⟩ := (st.w.mem_dom_iff p).1 (hBb_dom hp2)
      have hr'R : r' ∈ st.R := by
        by_contra hnotR
        exact Finset.disjoint_left.1 (hBb_out r' hnotR)
          ((st.w.mem_coverers_iff r' p).2 ⟨ch', hcov'⟩) hp2
      have hp_not_Ba : p ∉ B_a := Finset.disjoint_right.1 hBab hp2
      have hp_mid_r' : p ∈ w_mid.coverers r' := by
        rw [hRset_mid r' hr'R]
        exact Finset.mem_sdiff.2 ⟨(st.w.mem_coverers_iff r' p).2 ⟨ch', hcov'⟩, hp_not_Ba⟩
      have hne : r ≠ r' := fun heq => Finset.mem_compl.1 hrRc (heq ▸ hr'R)
      exact Finset.disjoint_left.1 (w_mid.coverers_disjoint hne) hp1 hp_mid_r'
    obtain ⟨w_t, _, hR_t, hRc_t⟩ := extend_witness_with_blocks (w := w_mid) (R := st.R)
      hbw_b.onlyInB hBb_disj_Rc_mid hv_take'_mid
    let idle_t := idle_mid \ ((bs'.take t').map PausedBlock.proc).toFinset
    have hsub_bs : (bs.map PausedBlock.proc).toFinset ⊆ st.idle := by
      intro p hp; rcases List.mem_map.1 (List.mem_toFinset.1 hp) with ⟨b, hb, rfl⟩
      exact hv_bs.procsInU b hb
    have hsub_t' : ((bs'.take t').map PausedBlock.proc).toFinset ⊆ idle_mid := by
      intro p hp; rcases List.mem_map.1 (List.mem_toFinset.1 hp) with ⟨b, hb, rfl⟩
      exact hv_take'_mid.procsInU b hb
    have hcard_t : idle_t.card = st.idle.card - t := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub_t',
          Finset.card_sdiff, Finset.inter_eq_left.2 hsub_bs,
          List.toFinset_card_of_nodup hv_take'.nodupProcs,
          List.toFinset_card_of_nodup hv_bs.nodupProcs,
          List.length_map, List.length_map, List.length_take, Nat.min_eq_left ht'_le]
      omega
    have htake_eq : (bs ++ bs').take t = bs ++ bs'.take t' := by
      rw [List.take_append, List.take_of_length_le (by omega)]
    have hu_t : ∀ p ∈ idle_t,
        p ∉ (st.sched ++ β ++ flattenBlocks bs ++ β' ++ flattenBlocks (bs'.take t')).map Prod.fst := by
      intro p hp
      rcases Finset.mem_sdiff.1 hp with ⟨hp_mid, hp_not_bs'⟩
      rcases Finset.mem_sdiff.1 hp_mid with ⟨hp_idle, hp_not_bs⟩
      simp only [List.map_append, List.mem_append, not_or]
      refine ⟨⟨⟨⟨st.huntouched p hp_idle, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · intro hmem; rcases List.mem_map.1 hmem with ⟨x, hx, rfl⟩
        exact Finset.disjoint_right.1 hBa_idle hp_idle (hbwa.onlyInB x hx)
      · intro hmem; rcases List.mem_map.1 hmem with ⟨x, hx, rfl⟩
        exact hp_not_bs (hv_bs.onlyIn_procs x hx)
      · intro hmem; rcases List.mem_map.1 hmem with ⟨x, hx, rfl⟩
        exact Finset.disjoint_right.1 hBb_idle hp_idle (hbw_b.onlyInB x hx)
      · intro hmem; rcases List.mem_map.1 hmem with ⟨x, hx, rfl⟩
        exact hp_not_bs' (hv_take'.onlyIn_procs x hx)
    refine ⟨st.sched ++ β ++ flattenBlocks bs ++ β' ++ flattenBlocks (bs'.take t'),
      hv_take'.validCount, idle_t, hu_t, w_t, hcard_t, ?_, fun hle => by omega, fun _ r hr => ?_⟩
    · intro r hr
      rw [hRc_t r hr, hRc_mid r hr, htake_eq, List.filter_append, List.length_append, Nat.add_assoc]
    · rw [hR_t r hr]
      have h1 := hR_mid r hr
      have hsdiff1 := Finset.card_sdiff_add_card_inter (w_mid.coverers r) B_b
      have hsdiff2 := Finset.card_sdiff_add_card_inter (st.w.coverers r) B_a
      have hinter_b : (w_mid.coverers r ∩ B_b).card ≤ 1 := by
        rw [hRset_mid r hr]
        have hsub : (st.w.coverers r \ B_a) ∩ B_b ⊆ st.w.coverers r ∩ B_b :=
          Finset.inter_subset_inter Finset.sdiff_subset Finset.Subset.rfl
        have hle := Finset.card_le_card hsub
        rw [hBb_inter r hr] at hle
        exact hle
      have hcov_r := st.hinv_e r hr
      have hinter_a := hBa_inter r hr
      simp only [CoveringWitness.coverCount] at hcov_r h1 ⊢
      omega

/-- Helper for `steppedDiag_advance`: given a prefix threshold `t` in `bs ++ bs'` where
`StrictConstrained` fails for the first time while `hzero_end` still holds, build the next
`SteppedDiagState` (Case 1 or Case 2). -/
private theorem steppedDiag_advance_hit_threshold {n m : ℕ} {V S TS Choice : Type}
    (impl : OneShotTimestampImpl n m V S TS Choice)
    (st : SteppedDiagState impl (Nat.sqrt (2 * n)))
    (hgap : 3 ≤ st.ℓ - st.j)
    (hsc : StrictConstrained st.w.coverCount st.Rᶜ (st.ℓ - st.j))
    {B_a B_b : Finset (Fin n)} {β β' : ResolvedSched n Choice}
    {bs bs' : List (PausedBlock n m Choice)}
    (hsum_len : bs.length + bs'.length = st.idle.card - 1)
    (hbs_ge : st.idle.card / 2 ≤ bs.length)
    (hBa_idle : Disjoint B_a st.idle)
    (hBa_inter : ∀ r ∈ st.R, (st.w.coverers r ∩ B_a).card = 1)
    (hBa_out : ∀ r, r ∉ st.R → Disjoint (st.w.coverers r) B_a)
    (hbwa : impl.sys.IsBlockWrite (impl.sys.exec impl.sys.initConfig st.sched) B_a st.R β)
    (hBb_dom : B_b ⊆ st.w.dom) (hBb_idle : Disjoint B_b st.idle) (hBab : Disjoint B_a B_b)
    (hBb_inter : ∀ r ∈ st.R, (st.w.coverers r ∩ B_b).card = 1)
    (hBb_out : ∀ r, r ∉ st.R → Disjoint (st.w.coverers r) B_b)
    (hdisj_bs : Disjoint (bs.map PausedBlock.proc).toFinset (bs'.map PausedBlock.proc).toFinset)
    (hv_bs : ValidBlockList impl.sys (st.sched ++ β) st.R st.idle bs)
    (hv_bs' : ValidBlockList impl.sys (st.sched ++ β ++ flattenBlocks bs ++ β') st.R st.idle bs')
    (hbw_b : impl.sys.IsBlockWrite (impl.sys.exec impl.sys.initConfig (st.sched ++ β ++ flattenBlocks bs))
      B_b st.R β')
    (hzero_end : ∀ Q ⊆ st.Rᶜ, Q.card = st.ℓ - st.j →
      ∃ r ∈ Q, st.w.coverCount r + ((bs ++ bs').filter (fun b => b.reg == r)).length = 0) :
    ∃ st' : SteppedDiagState impl (Nat.sqrt (2 * n)), st.j < st'.j := by
  let allBs := bs ++ bs'
  let cntAt : ℕ → Fin m → ℕ := fun t r =>
    st.w.coverCount r + ((allBs.take t).filter (fun b => b.reg == r)).length
  have hcnt0 : cntAt 0 = st.w.coverCount := by funext r; simp [cntAt]
  have hcnt_step : ∀ t (ht : t < allBs.length),
      cntAt (t + 1) = fun r => if r = (allBs[t]'ht).reg then cntAt t r + 1 else cntAt t r := by
    intro t ht; funext r
    simp only [cntAt, List.take_succ_eq_append_getElem ht, List.filter_append,
      List.length_append, List.filter_cons, List.filter_nil]
    by_cases hr : r = (allBs[t]'ht).reg
    · subst hr; simp [Nat.add_assoc]
    · have hbeq : ((allBs[t]'ht).reg == r) = false := beq_eq_false_iff_ne.2 (Ne.symm hr)
      simp [hr, hbeq]
  have hall_Rc : ∀ b ∈ allBs, b.reg ∈ st.Rᶜ := by
    intro b hb; simp only [Finset.mem_compl]
    rcases List.mem_append.1 hb with h1 | h2
    · exact hv_bs.regsOutsideR b h1
    · exact hv_bs'.regsOutsideR b h2
  have hsum_end : ∑ r ∈ st.Rᶜ, cntAt allBs.length r =
      (∑ r ∈ st.Rᶜ, st.w.coverCount r) + allBs.length := by
    simp only [cntAt, List.take_length, Finset.sum_add_distrib]
    rw [sum_filter_reg_length st.Rᶜ allBs hall_Rc]
  have hzero_all : ∀ t ≤ allBs.length, ∀ Q ⊆ st.Rᶜ, Q.card = st.ℓ - st.j →
      ∃ r ∈ Q, cntAt t r = 0 := by
    intro t ht Q hQ hQc
    obtain ⟨r, hrQ, hr0⟩ := hzero_end Q hQ hQc
    refine ⟨r, hrQ, ?_⟩
    have hlen := ((List.take_sublist t allBs).filter (fun b => b.reg == r)).length_le
    dsimp only [cntAt, allBs] at hlen ⊢
    omega
  have hfail_end : ¬ StrictConstrained (cntAt allBs.length) st.Rᶜ (st.ℓ - st.j) := by
    intro hsc_end
    have hc_end := sum_le_of_strictConstrained (by omega) hsc_end
    have hle := sum_le_of_constrained_pos (by omega : 1 ≤ st.ℓ - st.j - 1) hc_end st.Rᶜ Finset.Subset.rfl
    have htri_lt : tri (st.ℓ - st.j - 1) < tri (Nat.sqrt (2 * n) - st.j) := by
      have h1 : tri (st.ℓ - st.j - 1) < tri (st.ℓ - st.j) := by
        have hB1 : st.ℓ - st.j = (st.ℓ - st.j - 1) + 1 := by omega
        conv_rhs => rw [hB1, tri_succ]
        omega
      exact lt_of_lt_of_le h1 (tri_mono (by have := st.hℓδ; omega))
    have hall_len : allBs.length = st.idle.card - 1 := by simp only [allBs, List.length_append]; omega
    have hinv := st.hinv_c
    rw [hsum_end, hall_len] at hle
    omega
  have hfirst : ∃ t, 1 ≤ t ∧ t ≤ allBs.length ∧
      StrictConstrained (cntAt (t - 1)) st.Rᶜ (st.ℓ - st.j) ∧
      ¬ StrictConstrained (cntAt t) st.Rᶜ (st.ℓ - st.j) := by
    have haux : ∀ k, k ≤ allBs.length → ¬ StrictConstrained (cntAt k) st.Rᶜ (st.ℓ - st.j) →
        ∃ t, 1 ≤ t ∧ t ≤ k ∧
          StrictConstrained (cntAt (t - 1)) st.Rᶜ (st.ℓ - st.j) ∧
          ¬ StrictConstrained (cntAt t) st.Rᶜ (st.ℓ - st.j) := by
      intro k
      induction k with
      | zero => intro _ h0; rw [hcnt0] at h0; exact False.elim (h0 hsc)
      | succ k ih =>
          intro hk hnotk
          by_cases hprev : StrictConstrained (cntAt k) st.Rᶜ (st.ℓ - st.j)
          · exact ⟨k + 1, by omega, le_rfl, hprev, hnotk⟩
          · obtain ⟨t, ht1, htk, h1, h2⟩ := ih (by omega) hprev
            exact ⟨t, ht1, by omega, h1, h2⟩
    exact haux allBs.length le_rfl hfail_end
  obtain ⟨t, ht1, htle, hsc_prev, hnot_curr⟩ := hfirst
  have ht_lt : t - 1 < allBs.length := by omega
  let rStar := (allBs[t - 1]'ht_lt).reg
  have hcnt_t : cntAt t = fun r => if r = rStar then cntAt (t - 1) r + 1 else cntAt (t - 1) r := by
    have h := hcnt_step (t - 1) ht_lt
    have heq : t - 1 + 1 = t := by omega
    rwa [heq] at h
  have hcon_t : Constrained (cntAt t) st.Rᶜ (st.ℓ - st.j) := by
    rw [hcnt_t]
    exact constrained_of_strict_bump hsc_prev rStar (fun Q hQ hQc => by
      obtain ⟨r, hrQ, hr0⟩ := hzero_all t htle Q hQ hQc
      rw [hcnt_t] at hr0; exact ⟨r, hrQ, hr0⟩)
  have hQ_ex : ∃ Q ⊆ st.Rᶜ, 1 ≤ Q.card ∧ Q.card < st.ℓ - st.j ∧
      ∀ r ∈ Q, st.ℓ - st.j - Q.card ≤ cntAt t r := by
    by_contra hnone; push Not at hnone; apply hnot_curr
    refine ⟨fun Q hQ hQ1 hQlt => ?_, hzero_all t htle⟩
    obtain ⟨r, hrQ, hlt⟩ := hnone Q hQ hQ1 hQlt
    exact ⟨r, hrQ, by omega⟩
  obtain ⟨Q, hQRc, hQ1, hQlt, hQfull⟩ := hQ_ex
  have hrStar_Q : rStar ∈ Q := by
    by_contra hnot_r
    obtain ⟨r, hrQ, hle⟩ := hsc_prev.1 Q hQRc hQ1 hQlt
    have hne : r ≠ rStar := fun heq => hnot_r (heq ▸ hrQ)
    have hge := hQfull r hrQ; rw [hcnt_t] at hge; simp only [hne, ↓reduceIte] at hge
    omega
  have hsum_Q : ∑ r ∈ Q, cntAt t r ≤
      tri (Nat.sqrt (2 * n) - st.j) - tri (Nat.sqrt (2 * n) - (st.j + Q.card)) := by
    have hsum_prev : ∑ r ∈ Q, cntAt (t - 1) r ≤
        tri (st.ℓ - st.j - 1) - tri (st.ℓ - st.j - 1 - Q.card) :=
      sum_le_of_constrained_pos (by omega : 1 ≤ st.ℓ - st.j - 1)
        (sum_le_of_strictConstrained (by omega) hsc_prev) Q hQRc
    have hsum_bump : ∑ r ∈ Q, cntAt t r = (∑ r ∈ Q, cntAt (t - 1) r) + 1 := by
      rw [hcnt_t, ← Finset.add_sum_erase _ _ hrStar_Q, ← Finset.add_sum_erase _ _ hrStar_Q]
      simp only [↓reduceIte]
      have hrest : ∑ x ∈ Q.erase rStar,
          (if x = rStar then cntAt (t - 1) x + 1 else cntAt (t - 1) x) =
          ∑ x ∈ Q.erase rStar, cntAt (t - 1) x :=
        Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_erase.1 hx).1]
      rw [hrest]; omega
    have hineq := (section4_strict_ineq_refuted (Nat.sqrt (2 * n)) st.j st.ℓ Q.card
      (by have := st.hℓδ; omega) hQ1 (by omega)).2
    have hsub_eq : Nat.sqrt (2 * n) - st.j - Q.card = Nat.sqrt (2 * n) - (st.j + Q.card) := by omega
    rw [hsub_eq] at hineq
    omega
  obtain ⟨σ_t, hv_t, idle_t, hu_t, w_t, hcard_t, hRc_t, hR_case1, hR_case2⟩ :=
    steppedDiag_realize_prefix impl st hBa_idle hBa_inter hBa_out hbwa
      hBb_dom hBb_idle hBab hBb_inter hBb_out hdisj_bs hv_bs hv_bs' hbw_b htle
  have hdisj_RQ : Disjoint st.R Q := by
    rw [Finset.disjoint_right]; intro r hrQ; exact Finset.mem_compl.1 (hQRc hrQ)
  let R' := st.R ∪ Q
  have hR'_card : R'.card = st.j + Q.card := by
    rw [Finset.card_union_of_disjoint hdisj_RQ, st.hj_card]
  have hRc_split : st.Rᶜ = Q ∪ R'ᶜ := by
    ext r; simp only [Finset.mem_compl, Finset.mem_union, R']
    constructor
    · intro hr; by_cases hrQ : r ∈ Q
      · exact Or.inl hrQ
      · exact Or.inr (by tauto)
    · rintro (hrQ | hr)
      · exact Finset.mem_compl.1 (hQRc hrQ)
      · tauto
  have hdisj_QRc' : Disjoint Q R'ᶜ := by
    rw [Finset.disjoint_right]; intro r hr hrQ
    exact (Finset.mem_compl.1 hr) (Finset.mem_union_right st.R hrQ)
  have hsum_Rc_t : ∑ r ∈ st.Rᶜ, w_t.coverCount r = (∑ r ∈ st.Rᶜ, st.w.coverCount r) + t := by
    have heq1 : ∑ r ∈ st.Rᶜ, w_t.coverCount r = ∑ r ∈ st.Rᶜ, cntAt t r :=
      Finset.sum_congr rfl hRc_t
    rw [heq1]
    simp only [cntAt, Finset.sum_add_distrib]
    rw [sum_filter_reg_length st.Rᶜ (allBs.take t)
          (fun b hb => hall_Rc b (List.mem_of_mem_take hb)),
        List.length_take, Nat.min_eq_left htle]
  have hsum_split_R' : ∑ r ∈ st.Rᶜ, w_t.coverCount r =
      (∑ r ∈ Q, cntAt t r) + ∑ r ∈ R'ᶜ, w_t.coverCount r := by
    rw [hRc_split, Finset.sum_union hdisj_QRc']
    congr 1; exact Finset.sum_congr rfl fun r hr => hRc_t r (hQRc hr)
  have htri_mono_j : tri (Nat.sqrt (2 * n) - (st.j + Q.card)) ≤ tri (Nat.sqrt (2 * n) - st.j) :=
    tri_mono (by omega)
  have htri_mono_m : tri (Nat.sqrt (2 * n) - st.j) ≤ tri (Nat.sqrt (2 * n)) := tri_mono (by omega)
  have ht_le_idle : t ≤ st.idle.card - 1 := by
    simp only [allBs, List.length_append] at htle; omega
  have hinv_c' : (∑ r ∈ R'ᶜ, w_t.coverCount r) + idle_t.card - 1 ≥
      tri (Nat.sqrt (2 * n) - (st.j + Q.card)) := by
    have h1 := st.hinv_c; omega
  have htel' : n - idle_t.card ≤
      (tri (Nat.sqrt (2 * n)) - tri (Nat.sqrt (2 * n) - (st.j + Q.card))) +
        ∑ r ∈ R'ᶜ, w_t.coverCount r := by
    have h1 := st.htelescope; omega
  by_cases hcase1 : t ≤ bs.length ∨ 2 ≤ Q.card
  · have hR'_full : ∀ r ∈ R', st.ℓ - (st.j + Q.card) ≤ w_t.coverCount r := by
      intro r hr
      rcases Finset.mem_union.1 hr with hrR | hrQ
      · rcases hcase1 with ht1 | hQ2
        · have := hR_case1 ht1 r hrR; omega
        · by_cases htb : t ≤ bs.length
          · have := hR_case1 htb r hrR; omega
          · have := hR_case2 (by omega) r hrR; omega
      · have h1 := hRc_t r (hQRc hrQ)
        have h2 := hQfull r hrQ
        dsimp only [cntAt, allBs] at h2
        omega
    have hR'c_eq : R'ᶜ = st.Rᶜ \ Q := by
      ext r; simp only [Finset.mem_compl, Finset.mem_sdiff, Finset.mem_union, R']; tauto
    have hinv_f' : Constrained w_t.coverCount R'ᶜ (st.ℓ - (st.j + Q.card)) := by
      intro T hT hT1 hTle
      have hcon_sdiff := constrained_sdiff_of_full hcon_t hQRc hQ1 hQlt hQfull
      rw [← hR'c_eq] at hcon_sdiff
      obtain ⟨r, hrT, hle⟩ := hcon_sdiff T hT hT1 (by omega)
      refine ⟨r, hrT, ?_⟩
      have hrRc : r ∈ st.Rᶜ := by rw [hR'c_eq] at hT; exact (Finset.mem_sdiff.1 (hT hrT)).1
      have h1 := hRc_t r hrRc
      dsimp only [cntAt, allBs] at hle
      omega
    have hinv_d' : 2 ^ st.δ * idle_t.card ≤ n :=
      le_trans (Nat.mul_le_mul_left _ (by omega : idle_t.card ≤ st.idle.card)) st.hinv_d
    exact ⟨{
      sched := σ_t, hvalid := hv_t, idle := idle_t, huntouched := hu_t
      R := R', j := st.j + Q.card, hj_card := hR'_card, ℓ := st.ℓ, δ := st.δ
      hℓδ := st.hℓδ, hj_lt_ℓ := by omega, w := w_t
      hinv_c := hinv_c', htelescope := htel', hinv_d := hinv_d', hinv_e := hR'_full
      hinv_f := hinv_f'
    }, by dsimp only; omega⟩
  · push Not at hcase1
    have htb : bs.length < t := hcase1.1
    have hQ1_eq : Q.card = 1 := by omega
    have hQ_sing : Q = {rStar} := by
      rcases Finset.card_eq_one.1 hQ1_eq with ⟨x, hx⟩
      rw [hx] at hrStar_Q; rw [hx, Finset.mem_singleton.1 hrStar_Q]
    have hR'_full : ∀ r ∈ R', (st.ℓ - 1) - (st.j + 1) ≤ w_t.coverCount r := by
      intro r hr
      rcases Finset.mem_union.1 hr with hrR | hrQ
      · have := hR_case2 htb r hrR; omega
      · have h1 := hRc_t r (hQRc hrQ)
        have h2 := hQfull r hrQ
        dsimp only [cntAt, allBs] at h2
        omega
    have hR'c_eq : R'ᶜ = st.Rᶜ.erase rStar := by
      ext r; simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_union, R', hQ_sing,
        Finset.mem_singleton]; tauto
    have hreach_rStar : (st.ℓ - st.j) - 1 ≤ cntAt (t - 1) rStar + 1 := by
      have h := hQfull rStar hrStar_Q; rw [hcnt_t, hQ1_eq] at h; simpa using h
    have hinv_f' : Constrained w_t.coverCount R'ᶜ ((st.ℓ - 1) - (st.j + 1)) := by
      intro T hT hT1 hTle
      have hcon2 := constrained_sdiff_case2 (B := st.ℓ - st.j) hgap hsc_prev (hQRc hrStar_Q) hreach_rStar
      rw [← hR'c_eq] at hcon2
      obtain ⟨r, hrT, hle⟩ := hcon2 T hT hT1 (by omega)
      refine ⟨r, hrT, ?_⟩
      have hrRc : r ∈ st.Rᶜ := by rw [hR'c_eq] at hT; exact (Finset.mem_erase.1 (hT hrT)).2
      have h1 := hRc_t r hrRc
      have h2 : cntAt t r = (if r = rStar then cntAt (t - 1) r + 1 else cntAt (t - 1) r) :=
        congrFun hcnt_t r
      dsimp only [cntAt, allBs] at hle h2
      omega
    have hhalf : 2 * idle_t.card ≤ st.idle.card := by omega
    have hinv_d' : 2 ^ (st.δ + 1) * idle_t.card ≤ n := by
      calc
        2 ^ (st.δ + 1) * idle_t.card = 2 ^ st.δ * (2 * idle_t.card) := by ring
        _ ≤ 2 ^ st.δ * st.idle.card := Nat.mul_le_mul_left _ hhalf
        _ ≤ n := st.hinv_d
    exact ⟨{
      sched := σ_t, hvalid := hv_t, idle := idle_t, huntouched := hu_t
      R := R', j := st.j + 1, hj_card := by rw [hR'_card, hQ1_eq]
      ℓ := st.ℓ - 1, δ := st.δ + 1, hℓδ := by have := st.hℓδ; omega, hj_lt_ℓ := by omega
      w := w_t, hinv_c := by simpa [hQ1_eq] using hinv_c'
      htelescope := by simpa [hQ1_eq] using htel', hinv_d := hinv_d'
      hinv_e := hR'_full, hinv_f := hinv_f'
    }, by dsimp only; omega⟩

/-- **Section 4 One-Step Advance:** Either `st.ℓ ≤ m` (early win) or we advance to `st'` with
`st.j < st'.j`. -/
private theorem steppedDiag_advance {n m : ℕ} {V S TS Choice : Type}
    (impl : OneShotTimestampImpl n m V S TS Choice)
    (hn : 3 ≤ n) (st : SteppedDiagState impl (Nat.sqrt (2 * n)))
    (hgap : 3 ≤ st.ℓ - st.j) :
    st.ℓ ≤ m ∨ ∃ st' : SteppedDiagState impl (Nat.sqrt (2 * n)), st.j < st'.j := by
  by_cases hsc : StrictConstrained st.w.coverCount st.Rᶜ (st.ℓ - st.j)
  · have hidle2 : 2 ≤ st.idle.card := st.two_le_idle hn
    have hge3 : ∀ r ∈ st.R, 3 ≤ st.w.coverCount r := fun r hr => le_trans hgap (st.hinv_e r hr)
    obtain ⟨B₀, B₁, B₂, π₀, π₁, π₂, hs0, hs1, hs2, h01, h02, h12, _, _, _, hinter, hdout,
      hbw0, hbw1, hbw2, hv0, hv1, hv2⟩ :=
      st.w.extract_three_blockWrites st.hvalid hge3
    have hB0_idle : Disjoint B₀ st.idle := by
      rw [Finset.disjoint_left]; intro p hp; exact Finset.mem_compl.1 (st.w.dom_subset (hs0 hp))
    have hB1_idle : Disjoint B₁ st.idle := by
      rw [Finset.disjoint_left]; intro p hp; exact Finset.mem_compl.1 (st.w.dom_subset (hs1 hp))
    have hB2_idle : Disjoint B₂ st.idle := by
      rw [Finset.disjoint_left]; intro p hp; exact Finset.mem_compl.1 (st.w.dom_subset (hs2 hp))
    obtain ⟨isSwapped, bs, bs', hsum_len, hbs_ge, _, hdisj_bs, hv_bs, hv_bs', hbw_b, _⟩ :=
      lemma_4_1 impl hv0 hv1 hv2 h01 h02 h12 hB0_idle hB1_idle hB2_idle
        st.huntouched hidle2 hbw0 hbw1 hbw2
    let β := if isSwapped then π₁ else π₀
    let β' := if isSwapped then π₀ else π₁
    let B_a := if isSwapped then B₁ else B₀
    let B_b := if isSwapped then B₀ else B₁
    have hBa_props : Disjoint B_a st.idle ∧
        (∀ r ∈ st.R, (st.w.coverers r ∩ B_a).card = 1) ∧
        (∀ r, r ∉ st.R → Disjoint (st.w.coverers r) B_a) ∧
        impl.sys.IsBlockWrite (impl.sys.exec impl.sys.initConfig st.sched) B_a st.R β := by
      cases isSwapped <;> simp only [B_a, β, Bool.false_eq_true, ↓reduceIte]
      · exact ⟨hB0_idle, fun r hr => (hinter r hr).1, fun r hr => (hdout r hr).1, hbw0⟩
      · exact ⟨hB1_idle, fun r hr => (hinter r hr).2.1, fun r hr => (hdout r hr).2.1, hbw1⟩
    have hBb_props : B_b ⊆ st.w.dom ∧ Disjoint B_b st.idle ∧ Disjoint B_a B_b ∧
        (∀ r ∈ st.R, (st.w.coverers r ∩ B_b).card = 1) ∧
        (∀ r, r ∉ st.R → Disjoint (st.w.coverers r) B_b) := by
      cases isSwapped <;> simp only [B_a, B_b, Bool.false_eq_true, ↓reduceIte]
      · exact ⟨hs1, hB1_idle, h01, fun r hr => (hinter r hr).2.1, fun r hr => (hdout r hr).2.1⟩
      · exact ⟨hs0, hB0_idle, h01.symm, fun r hr => (hinter r hr).1, fun r hr => (hdout r hr).1⟩
    by_cases hzero_end : ∀ Q ⊆ st.Rᶜ, Q.card = st.ℓ - st.j →
        ∃ r ∈ Q, st.w.coverCount r + ((bs ++ bs').filter (fun b => b.reg == r)).length = 0
    · exact Or.inr (steppedDiag_advance_hit_threshold impl st hgap hsc hsum_len hbs_ge
        hBa_props.1 hBa_props.2.1 hBa_props.2.2.1 hBa_props.2.2.2
        hBb_props.1 hBb_props.2.1 hBb_props.2.2.1 hBb_props.2.2.2.1 hBb_props.2.2.2.2
        hdisj_bs hv_bs hv_bs' hbw_b hzero_end)
    · left
      push Not at hzero_end
      obtain ⟨Q, hQRc, hQcard, _⟩ := hzero_end
      have hdisj : Disjoint st.R Q := by
        rw [Finset.disjoint_right]; intro r hrQ; exact Finset.mem_compl.1 (hQRc hrQ)
      have hcard : (st.R ∪ Q).card ≤ m := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (st.R ∪ Q)
      rw [Finset.card_union_of_disjoint hdisj, st.hj_card, hQcard] at hcard
      omega
  · exact Or.inr (steppedDiag_advance_subcaseA impl st hgap hsc)

/-- **Theorem 1.2 (Helmi–Higham–Pacheco–Woelfel, PODC 2011 / JACM 2014):**
For every `n ≥ 3`, every non-deterministic solo-terminating one-shot unbounded timestamp
implementation on `n` processes and `m` atomic MWMR registers requires
`Nat.sqrt (2 * n) - Nat.log 2 n - 1 ≤ m` registers. -/
theorem theorem_1_2_one_shot_lower_bound {n m : ℕ} {V S TS Choice : Type}
    (hn : 3 ≤ n) (impl : OneShotTimestampImpl n m V S TS Choice) :
    Nat.sqrt (2 * n) - Nat.log 2 n - 1 ≤ m := by
  let mT := Nat.sqrt (2 * n)
  let w₀ : CoveringWitness impl.sys (some 1) [] (Finset.univᶜ) := {
    cov := fun _ => none
    dom_sub := fun _ _ h => by cases h
    poised := fun _ _ _ h => by cases h
    budget := fun _ _ _ h => by cases h
  }
  have hcov0 : ∀ r : Fin m, w₀.coverCount r = 0 := fun r => by
    simp [CoveringWitness.coverCount, CoveringWitness.coverers, w₀]
  have hst₀ : SteppedDiagState impl (Nat.sqrt (2 * n)) := {
    sched := []
    hvalid := fun p => by simp [trace]
    idle := Finset.univ
    huntouched := fun _ _ h => by cases h
    R := ∅, j := 0, hj_card := rfl, ℓ := mT, δ := 0, hℓδ := rfl
    hj_lt_ℓ := by have hm2 : 2 ≤ mT := (Nat.le_sqrt).2 (by omega); omega
    w := w₀
    hinv_c := by
      have htri : tri (Nat.sqrt (2 * n)) < n - 1 := tri_sqrt_two_mul_lt hn
      simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_zero, hcov0, Finset.sum_const_zero,
        zero_add]
      omega
    htelescope := by simp [Fintype.card_fin]
    hinv_d := by simp [Fintype.card_fin]
    hinv_e := fun _ h => by cases h
    hinv_f := fun Q _ hQ1 hQle => by
      obtain ⟨r, hrQ⟩ := Finset.card_pos.1 (by omega : 0 < Q.card)
      exact ⟨r, hrQ, by rw [hcov0 r]; exact Nat.zero_le _⟩
  }
  have hbound : ∀ d (st : SteppedDiagState impl (Nat.sqrt (2 * n))),
      Nat.sqrt (2 * n) - st.j = d → Nat.sqrt (2 * n) - Nat.log 2 n - 1 ≤ m := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro st hd
        have hδ_bound : 2 ≤ st.idle.card → st.δ + 1 ≤ Nat.log 2 n := by
          intro hidle2
          have hpow : 2 ^ (st.δ + 1) ≤ n := by
            calc
              2 ^ (st.δ + 1) = 2 ^ st.δ * 2 := by ring
              _ ≤ 2 ^ st.δ * st.idle.card := Nat.mul_le_mul_left _ hidle2
              _ ≤ n := st.hinv_d
          exact Nat.le_log_of_pow_le (by decide) hpow
        by_cases hgap : 3 ≤ st.ℓ - st.j
        · rcases steppedDiag_advance impl hn st hgap with hearly | ⟨st', hlt⟩
          · have hidle2 : 2 ≤ st.idle.card := st.two_le_idle hn
            have hδ := hδ_bound hidle2
            have hℓδ := st.hℓδ
            omega
          · exact ih (Nat.sqrt (2 * n) - st'.j)
              (by have := st'.hj_lt_ℓ; have := st'.hℓδ; omega) st' rfl
        · have hj_le_m : st.j ≤ m := by
            rw [← st.hj_card]
            simpa [Fintype.card_fin] using Finset.card_le_univ st.R
          have hidle2 : 2 ≤ st.idle.card := st.two_le_idle hn
          have hδ := hδ_bound hidle2
          have hℓδ := st.hℓδ
          omega
  exact hbound (Nat.sqrt (2 * n) - hst₀.j) hst₀ rfl

end PNP.HelmiHPW11CoveringLowerBounds
