/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ResolutionBlackboardSpaceCore

/-!
# Slice Decompositions and Random-Restriction Snapshot Narrowing for Blackboard Resolution

This module develops the proof-structural framework behind the time–space trade-offs of
Beame, Beck, and Impagliazzo (*Time–space trade-offs in resolution: superpolynomial lower bounds
for superlinear space*, SIAM J. Comput. 45(4), 2016; STOC 2012), working over the weakening-free
blackboard model `ResConfigProof` of `PNP.ResolutionBlackboardSpaceCore`, which records the exact
length `L` (`π.length`), clause space `s` (`π.clauseSpace`), total literal space `ts`
(`π.totalSpace`), and maximum width `w` (`π.maxWidth`) of a refutation.

**Snapshots and slices (Section 1–3).** For every `T ≥ 1`, a length-`L` refutation splits into
`T` contiguous slices of at most `⌈L / T⌉` steps each (`sliceLen`, `sliceBdry`). The `T + 1`
memory snapshots `M_0 = ∅, M_1, …, M_T ∋ ⊥` at the slice boundaries each hold at most `s`
distinct clauses, so all snapshots together hold at most `(T + 1) · s` distinct clauses. Each
snapshot `M_{i+1}` is semantically implied by `M_i` together with the at most `⌈L / T⌉` axioms
downloaded during slice `i` (`bbi_slice_decomp`).

**`q`-way random restrictions (Section 4–5).** A restriction assigns each variable a symbol of a
finite alphabet `R` of size `q`, decoded to `some true`, `some false`, or `none` (unset). If each
truth value is produced by at least `a` symbols, then a clause of width `≥ W` survives (is not
satisfied by) at most a `((q - a) / q) ^ W` fraction of restrictions (`card_bad_mul_pow_le`).
A union bound over the `(T + 1) · s` snapshot clauses then gives a restriction under which
every snapshot clause is either satisfied or has width `< W`, provided
`(T + 1) · s · (q - a) ^ W < q ^ W` (`bbi_restriction_kills_wide_clauses`). For the standard
three-valued restriction this reads `(T + 1) · s · 2 ^ W < 3 ^ W`.

**Narrow slice chains (Section 6).** Combining both parts, every refutation of clause space
`≤ s` yields a `NarrowSliceChain`: `T + 1` narrow snapshots linked by short slices
(`bbi_narrow_slice_chain`). Consequently, if a formula has no such chain for any restriction,
every refutation of clause space `≤ s` has length `> T · ℓ` (`bbi_length_lb_of_no_chain`).
Each link of a chain is a link of width-`< W` memories for the restricted formula
(`narrowSliceChain_restricted_link`). Chains also accumulate at most `i · ℓ` axioms by
snapshot `i` (`narrowSliceChain_cumulative`), which recovers the elementary bound
"length `≥` minimum unsatisfiable-core size" as a sanity instantiation (`bbi_length_lb_of_core`).

**Scope.** This module formalizes the generic decomposition and restriction steps only. The
formula-specific "narrow progress" lemmas of Beame–Beck–Impagliazzo for Tseitin formulas on
grid-like graphs are not formalized here.
-/

namespace PNP.BBIKWaySubspaceAndTotalSpaceCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore

/-! ## Section 1: Memory Snapshots of a Blackboard Refutation -/

/-- Memory configuration of `π` after executing its first `t` steps. -/
def snapshot {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) (t : Nat) : List (Clause n) :=
  resConfigRun [] (π.steps.take t)

/-- Running any prefix of a step list lands on a configuration of the full trace. -/
theorem resConfigRun_take_mem_trace {n : Nat} (cfg : List (Clause n))
    (ss : List (ResConfigStep n)) (t : Nat) :
    resConfigRun cfg (ss.take t) ∈ resConfigTrace cfg ss := by
  induction ss generalizing cfg t with
  | nil => simp [resConfigRun, resConfigTrace]
  | cons s ss ih =>
      cases t with
      | zero => simp [resConfigRun, resConfigTrace]
      | succ k => exact List.mem_cons_of_mem _ (ih (s.next cfg) k)

/-- Every snapshot is one of the configurations of the trace of `π`. -/
theorem snapshot_mem_trace {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) (t : Nat) :
    snapshot π t ∈ resConfigTrace [] π.steps :=
  resConfigRun_take_mem_trace [] π.steps t

/-- The initial snapshot is the empty memory. -/
@[simp] theorem snapshot_zero {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) :
    snapshot π 0 = [] := by
  simp [snapshot, resConfigRun]

/-- The final snapshot (at time `π.length`) contains the empty clause. -/
theorem nil_mem_snapshot_length {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) :
    [] ∈ snapshot π π.length := by
  simpa [snapshot, ResConfigProof.length] using π.derives_nil

/-- Each snapshot holds at most `π.clauseSpace` distinct clauses. -/
theorem snapshot_clauseSpace_le {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) (t : Nat) :
    cfgResClauseSpace (snapshot π t) ≤ π.clauseSpace :=
  cfgResClauseSpace_le_resConfig_clauseSpace π (snapshot_mem_trace π t)

/-- Each snapshot has total literal space at most `π.totalSpace`. -/
theorem snapshot_totalSpace_le {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) (t : Nat) :
    cfgResTotalSpace (snapshot π t) ≤ π.totalSpace :=
  cfgResTotalSpace_le_resConfig_totalSpace π (snapshot_mem_trace π t)

/-- Each snapshot has maximum clause width at most `π.maxWidth`. -/
theorem snapshot_maxWidth_le {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) (t : Nat) :
    cfgMaxWidth (snapshot π t) ≤ π.maxWidth :=
  cfgMaxWidth_le_resConfig_maxWidth π (snapshot_mem_trace π t)

/-- Advancing from time `t` by `d` steps runs exactly the corresponding segment of `π.steps`,
and that segment is valid from the time-`t` snapshot. -/
theorem snapshot_add {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) (t d : Nat) :
    resConfigValid cnf (snapshot π t) ((π.steps.drop t).take d) = true ∧
    snapshot π (t + d) = resConfigRun (snapshot π t) ((π.steps.drop t).take d) := by
  have htake : π.steps.take (t + d) = π.steps.take t ++ (π.steps.drop t).take d :=
    List.take_add
  have hsplit : π.steps = π.steps.take (t + d) ++ π.steps.drop (t + d) :=
    (List.take_append_drop (t + d) π.steps).symm
  have hval := π.valid
  rw [hsplit, resConfigValid_append, htake, resConfigValid_append] at hval
  simp only [Bool.and_eq_true] at hval
  refine ⟨hval.1.2, ?_⟩
  simp only [snapshot]
  rw [htake, resConfigRun_append]

/-! ## Section 2: Slice Boundaries -/

/-- Slice length `⌈L / T⌉` used to cut a length-`L` refutation into `T` slices. -/
def sliceLen (L T : Nat) : Nat :=
  (L + T - 1) / T

/-- The `i`-th slice boundary `min (i * ⌈L / T⌉) L`. -/
def sliceBdry (L T i : Nat) : Nat :=
  min (i * sliceLen L T) L

/-- `T` slices of length `⌈L / T⌉` cover all `L` steps. -/
theorem le_mul_sliceLen {L T : Nat} (hT : 1 ≤ T) : L ≤ T * sliceLen L T := by
  have h1 := Nat.div_add_mod (L + T - 1) T
  have h2 := Nat.mod_lt (L + T - 1) (show 0 < T by omega)
  simp only [sliceLen]
  omega

/-- If `L ≤ T * ℓ` then `⌈L / T⌉ ≤ ℓ`. -/
theorem sliceLen_le_of_le_mul {L T ℓ : Nat} (hT : 1 ≤ T) (h : L ≤ T * ℓ) : sliceLen L T ≤ ℓ := by
  simp only [sliceLen]
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  omega

/-- The zeroth boundary is time `0`. -/
@[simp] theorem sliceBdry_zero (L T : Nat) : sliceBdry L T 0 = 0 := by
  simp [sliceBdry]

/-- The `T`-th boundary is time `L`. -/
theorem sliceBdry_last {L T : Nat} (hT : 1 ≤ T) : sliceBdry L T T = L := by
  simp only [sliceBdry]
  have := le_mul_sliceLen (L := L) hT
  omega

/-- Slice boundaries are non-decreasing. -/
theorem sliceBdry_le_succ (L T i : Nat) : sliceBdry L T i ≤ sliceBdry L T (i + 1) := by
  simp only [sliceBdry, Nat.succ_mul]
  omega

/-- Each slice spans at most `⌈L / T⌉` steps. -/
theorem sliceBdry_succ_sub_le (L T i : Nat) :
    sliceBdry L T (i + 1) - sliceBdry L T i ≤ sliceLen L T := by
  simp only [sliceBdry, Nat.succ_mul]
  omega

/-- Steps executed during slice `i`. -/
def sliceSteps {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) (T i : Nat) :
    List (ResConfigStep n) :=
  (π.steps.drop (sliceBdry π.length T i)).take
    (sliceBdry π.length T (i + 1) - sliceBdry π.length T i)

/-- Snapshot at slice boundary `i`. -/
def sliceSnap {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) (T i : Nat) : List (Clause n) :=
  snapshot π (sliceBdry π.length T i)

/-- Slice `i` has at most `⌈L / T⌉` steps. -/
theorem sliceSteps_length_le {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) (T i : Nat) :
    (sliceSteps π T i).length ≤ sliceLen π.length T := by
  simp only [sliceSteps, List.length_take]
  exact le_trans (Nat.min_le_left _ _) (sliceBdry_succ_sub_le _ _ _)

/-- Slice `i` is a valid step sequence from snapshot `i` and lands on snapshot `i + 1`. -/
theorem sliceSteps_spec {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) (T i : Nat) :
    resConfigValid cnf (sliceSnap π T i) (sliceSteps π T i) = true ∧
    sliceSnap π T (i + 1) = resConfigRun (sliceSnap π T i) (sliceSteps π T i) := by
  have hle := sliceBdry_le_succ π.length T i
  obtain ⟨hv, hr⟩ := snapshot_add π (sliceBdry π.length T i)
    (sliceBdry π.length T (i + 1) - sliceBdry π.length T i)
  rw [Nat.add_sub_cancel' hle] at hr
  exact ⟨hv, hr⟩

/-! ## Section 3: Axiom Downloads and Slice Semantics -/

/-- Axiom clauses downloaded by a step sequence (in order). -/
def stepDownloads {n : Nat} : List (ResConfigStep n) → List (Clause n)
  | [] => []
  | .download c :: ss => c :: stepDownloads ss
  | .resolve _ _ _ :: ss => stepDownloads ss
  | .erase _ :: ss => stepDownloads ss

/-- A step sequence downloads at most one axiom per step. -/
theorem stepDownloads_length_le {n : Nat} (ss : List (ResConfigStep n)) :
    (stepDownloads ss).length ≤ ss.length := by
  induction ss with
  | nil => simp [stepDownloads]
  | cons s ss ih =>
      cases s <;> simp only [stepDownloads, List.length_cons] <;> omega

/-- Validity of a single resolution or erasure step does not depend on the formula. -/
private theorem isValid_indep {n : Nat} (cnf cnf' : CNF n) (cfg : List (Clause n))
    (s : ResConfigStep n) (hs : ∀ c, s ≠ .download c) :
    s.isValid cnf cfg = s.isValid cnf' cfg := by
  cases s with
  | download c => exact absurd rfl (hs c)
  | resolve v iL iR => rfl
  | erase keep => rfl

/-- Every clause downloaded by a valid step sequence is an axiom of the formula. -/
theorem stepDownloads_mem {n : Nat} {cnf : CNF n} {cfg : List (Clause n)}
    {ss : List (ResConfigStep n)} (hv : resConfigValid cnf cfg ss = true) :
    ∀ c ∈ stepDownloads ss, c ∈ cnf := by
  induction ss generalizing cfg with
  | nil => simp [stepDownloads]
  | cons s ss ih =>
      simp only [resConfigValid, Bool.and_eq_true] at hv
      cases s with
      | download c₀ =>
          intro c hc
          simp only [stepDownloads, List.mem_cons] at hc
          rcases hc with rfl | hc
          · exact of_decide_eq_true hv.1
          · exact ih hv.2 c hc
      | resolve v iL iR => exact ih hv.2
      | erase keep => exact ih hv.2

/-- **Slice semantics.** If an assignment satisfies the starting memory `cfg` and every axiom
downloaded by a valid step sequence `ss`, then it satisfies the final memory. -/
theorem resConfigRun_sound_of_downloads {n : Nat} {cnf : CNF n} {cfg : List (Clause n)}
    {ss : List (ResConfigStep n)} (hv : resConfigValid cnf cfg ss = true) (a : Assignment n)
    (hcfg : ∀ c ∈ cfg, c.eval a = true) (hD : ∀ c ∈ stepDownloads ss, c.eval a = true) :
    ∀ c ∈ resConfigRun cfg ss, c.eval a = true := by
  induction ss generalizing cfg with
  | nil => simpa [resConfigRun] using hcfg
  | cons s ss ih =>
      simp only [resConfigValid, Bool.and_eq_true] at hv
      simp only [resConfigRun]
      cases s with
      | download c₀ =>
          have hc₀ : c₀.eval a = true := hD c₀ (by simp [stepDownloads])
          have hs : (ResConfigStep.download c₀).isValid [c₀] cfg = true := by
            simp [ResConfigStep.isValid]
          have hcnf : CNF.eval [c₀] a = true := by simp [CNF.eval, hc₀]
          exact ih hv.2 (resConfigStep_sound hs hcnf hcfg)
            (fun c hc => hD c (by simp [stepDownloads, hc]))
      | resolve v iL iR =>
          have hs : (ResConfigStep.resolve v iL iR).isValid ([] : CNF n) cfg = true := by
            rw [isValid_indep _ cnf _ _ (fun c h => by cases h)]; exact hv.1
          exact ih hv.2 (resConfigStep_sound hs (by simp [CNF.eval]) hcfg)
            (fun c hc => hD c (by simpa [stepDownloads] using hc))
      | erase keep =>
          have hs : (ResConfigStep.erase keep).isValid ([] : CNF n) cfg = true := by
            rw [isValid_indep _ cnf _ _ (fun c h => by cases h)]; exact hv.1
          exact ih hv.2 (resConfigStep_sound hs (by simp [CNF.eval]) hcfg)
            (fun c hc => hD c (by simpa [stepDownloads] using hc))

/-! ## Section 4: The BBI Slice Decomposition -/

/-- Distinct clause sets appearing in the `T + 1` slice-boundary snapshots of `π`. -/
def snapshotClauseSets {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) (T : Nat) :
    Finset (Finset (Lit n)) :=
  (Finset.range (T + 1)).biUnion fun i => ((sliceSnap π T i).map clauseSet).toFinset

/-- All `T + 1` snapshots together hold at most `(T + 1) · s` distinct clauses. -/
theorem card_snapshotClauseSets_le {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) (T : Nat) :
    (snapshotClauseSets π T).card ≤ (T + 1) * π.clauseSpace := by
  refine le_trans Finset.card_biUnion_le ?_
  have h : ∀ i ∈ Finset.range (T + 1),
      ((sliceSnap π T i).map clauseSet).toFinset.card ≤ π.clauseSpace :=
    fun i _ => snapshot_clauseSpace_le π _
  refine le_trans (Finset.sum_le_sum h) ?_
  simp

/-- Membership of a snapshot clause's literal set in `snapshotClauseSets`. -/
theorem clauseSet_mem_snapshotClauseSets {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf)
    {T i : Nat} (hi : i ≤ T) {c : Clause n} (hc : c ∈ sliceSnap π T i) :
    clauseSet c ∈ snapshotClauseSets π T := by
  simp only [snapshotClauseSets, Finset.mem_biUnion, Finset.mem_range]
  exact ⟨i, by omega, List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)⟩

/-- **BBI slice decomposition (`bbi_slice_decomp`).** For every refutation `π` of length `L` and
every `T ≥ 1`, the slice-boundary snapshots `M_i = sliceSnap π T i` satisfy:
1. `M_0 = ∅` and `⊥ ∈ M_T`;
2. every `M_i` has clause space `≤ s`, total space `≤ ts`, and width `≤ w`;
3. each slice has at most `⌈L / T⌉` steps, and `M_{i+1}` is implied by `M_i` together with at most
   `⌈L / T⌉` axioms of the formula;
4. all snapshots together contain at most `(T + 1) · s` distinct clauses. -/
theorem bbi_slice_decomp {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf) {T : Nat} (hT : 1 ≤ T) :
    sliceSnap π T 0 = [] ∧
    [] ∈ sliceSnap π T T ∧
    (∀ i, cfgResClauseSpace (sliceSnap π T i) ≤ π.clauseSpace ∧
      cfgResTotalSpace (sliceSnap π T i) ≤ π.totalSpace ∧
      cfgMaxWidth (sliceSnap π T i) ≤ π.maxWidth) ∧
    (∀ i, (sliceSteps π T i).length ≤ sliceLen π.length T ∧
      resConfigValid cnf (sliceSnap π T i) (sliceSteps π T i) = true ∧
      sliceSnap π T (i + 1) = resConfigRun (sliceSnap π T i) (sliceSteps π T i)) ∧
    (∀ i, ∃ D : List (Clause n), D.length ≤ sliceLen π.length T ∧ (∀ c ∈ D, c ∈ cnf) ∧
      ∀ a : Assignment n, (∀ c ∈ sliceSnap π T i, c.eval a = true) →
        (∀ c ∈ D, c.eval a = true) → ∀ c ∈ sliceSnap π T (i + 1), c.eval a = true) ∧
    (snapshotClauseSets π T).card ≤ (T + 1) * π.clauseSpace := by
  refine ⟨by simp [sliceSnap], ?_, fun i => ⟨snapshot_clauseSpace_le π _,
    snapshot_totalSpace_le π _, snapshot_maxWidth_le π _⟩,
    fun i => ⟨sliceSteps_length_le π T i, sliceSteps_spec π T i⟩, fun i => ?_,
    card_snapshotClauseSets_le π T⟩
  · simp only [sliceSnap, sliceBdry_last hT]
    exact nil_mem_snapshot_length π
  · obtain ⟨hv, hr⟩ := sliceSteps_spec π T i
    refine ⟨stepDownloads (sliceSteps π T i),
      le_trans (stepDownloads_length_le _) (sliceSteps_length_le π T i),
      stepDownloads_mem hv, fun a hM hD => ?_⟩
    rw [hr]
    exact resConfigRun_sound_of_downloads hv a hM hD

/-! ## Section 5: `q`-Way Random Restrictions and the Killing Lemma -/

section Restrictions

variable {R : Type}

/-- A restriction `ρ` (with decoding `dec`) satisfies literal `l` when `l.var` is decoded to
`some l.sign`. -/
def HitsLit (dec : R → Option Bool) {n : Nat} (ρ : Fin n → R) (l : Lit n) : Prop :=
  dec (ρ l.var) = some l.sign

/-- A restriction satisfies a literal set when it satisfies one of its literals. -/
def HitsSet (dec : R → Option Bool) {n : Nat} (ρ : Fin n → R) (S : Finset (Lit n)) : Prop :=
  ∃ l ∈ S, HitsLit dec ρ l

/-- Satisfaction of a literal set by a restriction is decidable. -/
instance (dec : R → Option Bool) {n : Nat} (ρ : Fin n → R) (S : Finset (Lit n)) :
    Decidable (HitsSet dec ρ S) := by
  unfold HitsSet HitsLit
  infer_instance

/-- A restriction satisfies a clause when it satisfies one of its literals. -/
def HitsClause (dec : R → Option Bool) {n : Nat} (ρ : Fin n → R) (c : Clause n) : Prop :=
  ∃ l ∈ c, HitsLit dec ρ l

/-- Satisfying a clause is the same as satisfying its literal set. -/
theorem hitsClause_iff_hitsSet (dec : R → Option Bool) {n : Nat} (ρ : Fin n → R) (c : Clause n) :
    HitsClause dec ρ c ↔ HitsSet dec ρ (clauseSet c) := by
  simp [HitsClause, HitsSet, clauseSet]

/-- Restricted clause: the literals of `c` whose variable is left unset by `ρ`. -/
def restrictClause (dec : R → Option Bool) {n : Nat} (ρ : Fin n → R) (c : Clause n) : Clause n :=
  c.filter fun l => decide (dec (ρ l.var) = none)

/-- Restriction never increases width. -/
theorem clauseWidth_restrictClause_le (dec : R → Option Bool) {n : Nat} (ρ : Fin n → R)
    (c : Clause n) : clauseWidth (restrictClause dec ρ c) ≤ clauseWidth c :=
  clauseWidth_filter_le c _

/-- **Restriction semantics.** For an assignment `a` extending `ρ` (agreeing with every set
variable), a clause not satisfied by `ρ` evaluates as its restriction. -/
theorem eval_restrictClause (dec : R → Option Bool) {n : Nat} (ρ : Fin n → R) (c : Clause n)
    (a : Assignment n) (ha : ∀ v b, dec (ρ v) = some b → a v = b)
    (hnot : ¬ HitsClause dec ρ c) :
    c.eval a = (restrictClause dec ρ c).eval a := by
  cases hce : c.eval a with
  | false =>
      symm
      rw [Bool.eq_false_iff]
      intro h
      obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff _ a).mp h
      have hl' : l ∈ c := (List.mem_filter.mp hl).1
      have : c.eval a = true := (Clause.eval_eq_true_iff _ a).mpr ⟨l, hl', hle⟩
      rw [hce] at this; cases this
  | true =>
      symm
      obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff _ a).mp hce
      refine (Clause.eval_eq_true_iff _ a).mpr ⟨l, List.mem_filter.mpr ⟨hl, ?_⟩, hle⟩
      cases hd : dec (ρ l.var) with
      | none => simp
      | some b =>
          exfalso
          have hab : a l.var = b := ha _ _ hd
          have hsign : a l.var = l.sign := by
            simpa [Lit.eval] using hle
          exact hnot ⟨l, hl, by simp [HitsLit, hd, ← hab, hsign]⟩

/-- Symbols decoding to a given truth value. -/
def symbolsFor [Fintype R] (dec : R → Option Bool) (b : Bool) : Finset R :=
  Finset.univ.filter fun r => dec r = some b

/-- Allowed symbols at variable `v` for restrictions that do not satisfy `S`. -/
def allowedAt [Fintype R] (dec : R → Option Bool) {n : Nat} (S : Finset (Lit n)) (v : Fin n) : Finset R :=
  Finset.univ.filter fun r => ∀ l ∈ S, l.var = v → dec r ≠ some l.sign

/-- Number of literals of `S` over variable `v` (`0`, `1`, or `2`). -/
def litCountAt {n : Nat} (S : Finset (Lit n)) (v : Fin n) : Nat :=
  (S.filter fun l => l.var = v).card

/-- Literals over `v` are among `⟨v, true⟩` and `⟨v, false⟩`. -/
private theorem filter_var_subset {n : Nat} (S : Finset (Lit n)) (v : Fin n) :
    S.filter (fun l => l.var = v) ⊆ {⟨v, true⟩, ⟨v, false⟩} := by
  intro l hl
  obtain ⟨_, hv⟩ := Finset.mem_filter.mp hl
  obtain ⟨lv, ls⟩ := l
  simp only at hv
  subst hv
  cases ls <;> simp

/-- A literal set has at most two literals per variable. -/
theorem litCountAt_le_two {n : Nat} (S : Finset (Lit n)) (v : Fin n) : litCountAt S v ≤ 2 :=
  le_trans (Finset.card_le_card (filter_var_subset S v)) (Finset.card_le_two)

/-- Per-variable literal counts sum to the size of `S`. -/
theorem sum_litCountAt {n : Nat} (S : Finset (Lit n)) :
    ∑ v : Fin n, litCountAt S v = S.card := by
  simp only [litCountAt]
  exact (Finset.card_eq_sum_card_fiberwise (fun l _ => Finset.mem_univ l.var)).symm

/-- Removing the symbols forbidden by the literals over `v` leaves at most `q - a · w` symbols,
where `w = litCountAt S v` and every truth value is produced by at least `a` symbols. -/
theorem card_allowedAt_add_le [Fintype R] (dec : R → Option Bool) {n : Nat} (S : Finset (Lit n)) (v : Fin n)
    (a : Nat) (ha : ∀ b, a ≤ (symbolsFor dec b).card) :
    (allowedAt dec S v).card + a * litCountAt S v ≤ Fintype.card R := by
  classical
  -- the symbols excluded by the literals over `v` form a disjoint union over those literals
  let F := S.filter fun l => l.var = v
  let E := F.biUnion fun l => symbolsFor dec l.sign
  have hdisj : (allowedAt dec S v) ∩ E = ∅ := by
    ext r
    simp only [allowedAt, E, F, symbolsFor, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.notMem_empty, iff_false, not_and]
    intro hr ⟨l, ⟨hlS, hlv⟩, hdec⟩
    exact hr l hlS hlv hdec
  have hcardE : E.card = ∑ l ∈ F, (symbolsFor dec l.sign).card := by
    apply Finset.card_biUnion
    intro l₁ hl₁ l₂ hl₂ hne
    simp only [F, Finset.mem_coe, Finset.mem_filter] at hl₁ hl₂
    have hs : l₁.sign ≠ l₂.sign := by
      intro hs
      apply hne
      obtain ⟨v₁, s₁⟩ := l₁
      obtain ⟨v₂, s₂⟩ := l₂
      simp only at hs hl₁ hl₂
      rw [hl₁.2, hl₂.2, hs]
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    simp only [symbolsFor, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
    rw [hr₁] at hr₂
    exact hs (Option.some.inj hr₂)
  have hsumE : a * litCountAt S v ≤ E.card := by
    rw [hcardE]
    have : ∑ _l ∈ F, a ≤ ∑ l ∈ F, (symbolsFor dec l.sign).card :=
      Finset.sum_le_sum fun l _ => ha l.sign
    simpa [litCountAt, F, Nat.mul_comm] using this
  have hunion : ((allowedAt dec S v) ∪ E).card ≤ Fintype.card R := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hdisj)] at hunion
  omega

/-- Elementary inequality behind the killing lemma: `(q - a w) · q ^ w ≤ (q - a) ^ w · q`
for `w ≤ 2` and `2 a ≤ q`. -/
private theorem pow_ineq {q a w : Nat} (hw : w ≤ 2) (h2a : 2 * a ≤ q) :
    (q - a * w) * q ^ w ≤ (q - a) ^ w * q := by
  interval_cases w
  · simp
  · simp [Nat.mul_comm]
  · have hqa : a ≤ q := by omega
    obtain ⟨b, rfl⟩ : ∃ b, q = 2 * a + b := ⟨q - 2 * a, by omega⟩
    have e1 : 2 * a + b - a * 2 = b := by omega
    have e2 : 2 * a + b - a = a + b := by omega
    rw [e1, e2]
    ring_nf
    nlinarith [Nat.zero_le a, Nat.zero_le b, Nat.zero_le (a * b), Nat.zero_le (a * a)]

/-- Restrictions failing to satisfy `S`. -/
def badRestrictions [Fintype R] (dec : R → Option Bool) {n : Nat} (S : Finset (Lit n)) : Finset (Fin n → R) :=
  Finset.univ.filter fun ρ => ¬ HitsSet dec ρ S

/-- **`q`-way killing lemma.** If each truth value is produced by at least `a` of the
`q = |R|` symbols (`2 a ≤ q`), then the restrictions not satisfying a literal set `S` number at
most `((q - a) / q) ^ |S| · q ^ n`, i.e. `|bad S| · q ^ |S| ≤ (q - a) ^ |S| · q ^ n`. -/
theorem card_bad_mul_pow_le [Fintype R] (dec : R → Option Bool) {n : Nat} (S : Finset (Lit n)) (a : Nat)
    (ha : ∀ b, a ≤ (symbolsFor dec b).card) (h2a : 2 * a ≤ Fintype.card R) :
    (badRestrictions dec S).card * Fintype.card R ^ S.card ≤
      (Fintype.card R - a) ^ S.card * Fintype.card R ^ n := by
  classical
  set q := Fintype.card R
  have hsub : badRestrictions dec S ⊆ Fintype.piFinset (allowedAt dec S) := by
    intro ρ hρ
    simp only [badRestrictions, Finset.mem_filter, Finset.mem_univ, true_and, HitsSet,
      not_exists, not_and] at hρ
    rw [Fintype.mem_piFinset]
    intro v
    simp only [allowedAt, Finset.mem_filter, Finset.mem_univ, true_and]
    intro l hl hlv hdec
    exact hρ l hl (by simpa [HitsLit, hlv] using hdec)
  have hcard := Finset.card_le_card hsub
  rw [Fintype.card_piFinset] at hcard
  have hper : ∀ v : Fin n, (allowedAt dec S v).card * q ^ litCountAt S v ≤
      (q - a) ^ litCountAt S v * q := by
    intro v
    have h1 := card_allowedAt_add_le dec S v a ha
    have h2 : (allowedAt dec S v).card ≤ q - a * litCountAt S v := by omega
    exact le_trans (Nat.mul_le_mul_right _ h2) (pow_ineq (litCountAt_le_two S v) h2a)
  have hprod : ∏ v : Fin n, ((allowedAt dec S v).card * q ^ litCountAt S v) ≤
      ∏ v : Fin n, ((q - a) ^ litCountAt S v * q) :=
    Finset.prod_le_prod fun v _ => hper v
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, sum_litCountAt, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hprod
  exact le_trans (Nat.mul_le_mul_right _ hcard) hprod

/-- Width-`W` form of the killing lemma: for `W ≤ |S|`,
`|bad S| · q ^ W ≤ (q - a) ^ W · q ^ n`. -/
theorem card_bad_mul_pow_le_of_le [Fintype R] (dec : R → Option Bool) {n : Nat} (S : Finset (Lit n))
    (a W : Nat) (ha : ∀ b, a ≤ (symbolsFor dec b).card) (h2a : 2 * a ≤ Fintype.card R)
    (hW : W ≤ S.card) (hq : 1 ≤ Fintype.card R) :
    (badRestrictions dec S).card * Fintype.card R ^ W ≤
      (Fintype.card R - a) ^ W * Fintype.card R ^ n := by
  set q := Fintype.card R
  obtain ⟨e, he⟩ : ∃ e, S.card = W + e := ⟨S.card - W, by omega⟩
  have h := card_bad_mul_pow_le dec S a ha h2a
  rw [he, pow_add, pow_add] at h
  have hqe : (q - a) ^ e ≤ q ^ e := Nat.pow_le_pow_left (Nat.sub_le _ _) e
  have hpos : 0 < q ^ e := Nat.pow_pos (by omega)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc (badRestrictions dec S).card * q ^ W * q ^ e
      = (badRestrictions dec S).card * (q ^ W * q ^ e) := by ring
    _ ≤ (q - a) ^ W * (q - a) ^ e * q ^ n := h
    _ ≤ (q - a) ^ W * q ^ e * q ^ n := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hqe)
    _ = (q - a) ^ W * q ^ n * q ^ e := by ring

/-- **Union bound.** If a family `F` of literal sets satisfies `|F| · (q - a) ^ W < q ^ W`, then
some restriction satisfies every member of `F` of size `≥ W`. -/
theorem exists_restriction_hitting_wide [Fintype R] (dec : R → Option Bool) {n : Nat}
    (F : Finset (Finset (Lit n))) (a W : Nat) (ha : ∀ b, a ≤ (symbolsFor dec b).card)
    (h2a : 2 * a ≤ Fintype.card R) (hq : 1 ≤ Fintype.card R)
    (hF : F.card * (Fintype.card R - a) ^ W < Fintype.card R ^ W) :
    ∃ ρ : Fin n → R, ∀ S ∈ F, W ≤ S.card → HitsSet dec ρ S := by
  classical
  set q := Fintype.card R
  let U := (F.filter fun S => W ≤ S.card).biUnion fun S => badRestrictions dec S
  have hU : U.card * q ^ W ≤ F.card * ((q - a) ^ W * q ^ n) := by
    have h1 : U.card ≤ ∑ S ∈ F.filter (fun S => W ≤ S.card), (badRestrictions dec S).card :=
      Finset.card_biUnion_le
    have h2 : (∑ S ∈ F.filter (fun S => W ≤ S.card), (badRestrictions dec S).card) * q ^ W ≤
        ∑ _S ∈ F.filter (fun S => W ≤ S.card), (q - a) ^ W * q ^ n := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun S hS =>
        card_bad_mul_pow_le_of_le dec S a W ha h2a (Finset.mem_filter.mp hS).2 hq
    have h3 : ∑ _S ∈ F.filter (fun S => W ≤ S.card), (q - a) ^ W * q ^ n ≤
        F.card * ((q - a) ^ W * q ^ n) := by
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    exact le_trans (Nat.mul_le_mul_right _ h1) (le_trans h2 h3)
  have hlt : U.card < q ^ n := by
    by_contra hge
    have hge := Nat.le_of_not_lt hge
    have : q ^ n * q ^ W ≤ F.card * ((q - a) ^ W * q ^ n) :=
      le_trans (Nat.mul_le_mul_right _ hge) hU
    have hpos : 0 < q ^ n := Nat.pow_pos (by omega)
    have : q ^ W * q ^ n ≤ F.card * (q - a) ^ W * q ^ n := by
      calc q ^ W * q ^ n = q ^ n * q ^ W := Nat.mul_comm _ _
        _ ≤ F.card * ((q - a) ^ W * q ^ n) := this
        _ = F.card * (q - a) ^ W * q ^ n := by ring
    have := Nat.le_of_mul_le_mul_right this hpos
    omega
  have hcardU : U.card < (Finset.univ : Finset (Fin n → R)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    exact hlt
  obtain ⟨ρ, -, hρ⟩ := Finset.exists_mem_notMem_of_card_lt_card hcardU
  refine ⟨ρ, fun S hS hW => ?_⟩
  by_contra hnot
  apply hρ
  simp only [U, Finset.mem_biUnion, Finset.mem_filter]
  exact ⟨S, ⟨hS, hW⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩⟩

/-- **BBI random-restriction killing lemma (`bbi_restriction_kills_wide_clauses`).** If
`(T + 1) · s · (q - a) ^ W < q ^ W` (where `s = π.clauseSpace`), then some `q`-way restriction
`ρ` satisfies every clause of width `≥ W` in all `T + 1` slice-boundary snapshots of `π`
simultaneously; hence every surviving snapshot clause, and its restriction, has width `< W`. -/
theorem bbi_restriction_kills_wide_clauses [Fintype R] (dec : R → Option Bool) {n : Nat} {cnf : CNF n}
    (π : ResConfigProof cnf) (T a W : Nat) (ha : ∀ b, a ≤ (symbolsFor dec b).card)
    (h2a : 2 * a ≤ Fintype.card R) (hq : 1 ≤ Fintype.card R)
    (hcount : (T + 1) * π.clauseSpace * (Fintype.card R - a) ^ W < Fintype.card R ^ W) :
    ∃ ρ : Fin n → R, ∀ i ≤ T, ∀ c ∈ sliceSnap π T i,
      HitsClause dec ρ c ∨ (clauseWidth c < W ∧ clauseWidth (restrictClause dec ρ c) < W) := by
  have hF : (snapshotClauseSets π T).card * (Fintype.card R - a) ^ W < Fintype.card R ^ W :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (card_snapshotClauseSets_le π T)) hcount
  obtain ⟨ρ, hρ⟩ := exists_restriction_hitting_wide dec (snapshotClauseSets π T) a W ha h2a hq hF
  refine ⟨ρ, fun i hi c hc => ?_⟩
  by_cases hw : W ≤ clauseWidth c
  · left
    rw [hitsClause_iff_hitsSet]
    exact hρ _ (clauseSet_mem_snapshotClauseSets π hi hc) (by rwa [card_clauseSet_eq_clauseWidth])
  · right
    exact ⟨by omega, lt_of_le_of_lt (clauseWidth_restrictClause_le dec ρ c) (by omega)⟩

end Restrictions

/-! ### The standard three-valued restriction -/

/-- Three-valued restrictions decode each variable to `some true`, `some false`, or `none`. -/
def stdDec : Option Bool → Option Bool := id

/-- Each truth value is produced by exactly one of the three symbols. -/
theorem one_le_symbolsFor_stdDec (b : Bool) : 1 ≤ (symbolsFor stdDec b).card := by
  apply Finset.card_pos.mpr
  exact ⟨some b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

/-- Under the uniform three-valued restriction, every clause of width `≥ W` survives with
at most `(2 / 3) ^ W` probability: `|bad S| · 3 ^ W ≤ 2 ^ W · 3 ^ n`. -/
theorem std_card_bad_le {n : Nat} (S : Finset (Lit n)) (W : Nat) (hW : W ≤ S.card) :
    (badRestrictions stdDec S).card * 3 ^ W ≤ 2 ^ W * 3 ^ n := by
  have h := card_bad_mul_pow_le_of_le stdDec S 1 W one_le_symbolsFor_stdDec (by simp) hW (by simp)
  simpa using h

/-- **Three-valued BBI killing lemma.** If `(T + 1) · s · 2 ^ W < 3 ^ W` then some three-valued
restriction leaves every clause of all `T + 1` slice-boundary snapshots satisfied or of width `< W`. -/
theorem bbi_std_restriction_kills_wide_clauses {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf)
    (T W : Nat) (hcount : (T + 1) * π.clauseSpace * 2 ^ W < 3 ^ W) :
    ∃ ρ : Fin n → Option Bool, ∀ i ≤ T, ∀ c ∈ sliceSnap π T i,
      HitsClause stdDec ρ c ∨ (clauseWidth c < W ∧ clauseWidth (restrictClause stdDec ρ c) < W) :=
  bbi_restriction_kills_wide_clauses stdDec π T 1 W one_le_symbolsFor_stdDec (by simp) (by simp)
    (by simpa using hcount)

/-! ## Section 6: Narrow Slice Chains and the Reduction to Formula-Specific Progress -/

section Chains

variable {R : Type}

/-- A **narrow slice chain** for `cnf` under restriction `ρ`: memories `M_0 = ∅, …, M_T ∋ ⊥` of
at most `s` distinct clauses each, whose clauses are all satisfied by `ρ` or of width `< W`, where
each `M_{i+1}` is implied by `M_i` together with at most `ℓ` axioms. -/
structure NarrowSliceChain (dec : R → Option Bool) {n : Nat} (cnf : CNF n) (ρ : Fin n → R)
    (T ℓ s W : Nat) where
  -- Memory at boundary `i`.
  M : Nat → List (Clause n)
  -- The chain starts from empty memory.
  start : M 0 = []
  -- The final memory contains the empty clause.
  finish : [] ∈ M T
  -- Each memory holds at most `s` distinct clauses.
  space : ∀ i ≤ T, cfgResClauseSpace (M i) ≤ s
  -- Each memory clause is satisfied by `ρ` or narrow.
  narrow : ∀ i ≤ T, ∀ c ∈ M i, HitsClause dec ρ c ∨ clauseWidth c < W
  -- Consecutive memories are linked by at most `ℓ` axioms.
  link : ∀ i < T, ∃ D : List (Clause n), D.length ≤ ℓ ∧ (∀ c ∈ D, c ∈ cnf) ∧
    ∀ a : Assignment n, (∀ c ∈ M i, c.eval a = true) → (∀ c ∈ D, c.eval a = true) →
      ∀ c ∈ M (i + 1), c.eval a = true

/-- Chains are monotone in the per-slice axiom budget. -/
def NarrowSliceChain.mono (dec : R → Option Bool) {n : Nat} {cnf : CNF n} {ρ : Fin n → R}
    {T ℓ ℓ' s W : Nat} (C : NarrowSliceChain dec cnf ρ T ℓ s W) (h : ℓ ≤ ℓ') :
    NarrowSliceChain dec cnf ρ T ℓ' s W where
  M := C.M
  start := C.start
  finish := C.finish
  space := C.space
  narrow := C.narrow
  link := fun i hi => by
    obtain ⟨D, hD, hDc, hsem⟩ := C.link i hi
    exact ⟨D, le_trans hD h, hDc, hsem⟩

/-- **BBI narrow-chain extraction (`bbi_narrow_slice_chain`).** Every refutation `π` with
`(T + 1) · s · (q - a) ^ W < q ^ W` (`s = π.clauseSpace`, `T ≥ 1`) yields a restriction `ρ` and a
narrow slice chain with `T` slices of at most `⌈L / T⌉` axioms each. -/
theorem bbi_narrow_slice_chain [Fintype R] (dec : R → Option Bool) {n : Nat} {cnf : CNF n}
    (π : ResConfigProof cnf) {T : Nat} (hT : 1 ≤ T) (a W : Nat)
    (ha : ∀ b, a ≤ (symbolsFor dec b).card) (h2a : 2 * a ≤ Fintype.card R)
    (hq : 1 ≤ Fintype.card R)
    (hcount : (T + 1) * π.clauseSpace * (Fintype.card R - a) ^ W < Fintype.card R ^ W) :
    ∃ ρ : Fin n → R,
      Nonempty (NarrowSliceChain dec cnf ρ T (sliceLen π.length T) π.clauseSpace W) := by
  obtain ⟨ρ, hρ⟩ := bbi_restriction_kills_wide_clauses dec π T a W ha h2a hq hcount
  obtain ⟨h0, hT', hsp, -, hlink, -⟩ := bbi_slice_decomp π hT
  exact ⟨ρ, ⟨{ M := sliceSnap π T
               start := h0
               finish := hT'
               space := fun i _ => (hsp i).1
               narrow := fun i hi c hc => (hρ i hi c hc).imp id (fun h => h.1)
               link := fun i _ => hlink i }⟩⟩

/-- **BBI length lower-bound engine (`bbi_length_lb_of_no_chain`).** If no restriction has a
narrow slice chain with `T` slices of at most `ℓ` axioms (clause space `s`, width `< W`), then every
refutation of clause space `≤ s` with `(T + 1) · s · (q - a) ^ W < q ^ W` has length `> T · ℓ`. -/
theorem bbi_length_lb_of_no_chain [Fintype R] (dec : R → Option Bool) {n : Nat} {cnf : CNF n}
    {T ℓ s W a : Nat} (hT : 1 ≤ T) (ha : ∀ b, a ≤ (symbolsFor dec b).card)
    (h2a : 2 * a ≤ Fintype.card R) (hq : 1 ≤ Fintype.card R)
    (hcount : (T + 1) * s * (Fintype.card R - a) ^ W < Fintype.card R ^ W)
    (hno : ∀ ρ : Fin n → R, IsEmpty (NarrowSliceChain dec cnf ρ T ℓ s W))
    (π : ResConfigProof cnf) (hs : π.clauseSpace ≤ s) :
    T * ℓ < π.length := by
  by_contra hle
  have hle := Nat.le_of_not_lt hle
  have hcount' : (T + 1) * π.clauseSpace * (Fintype.card R - a) ^ W < Fintype.card R ^ W :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)) hcount
  obtain ⟨ρ, ⟨C⟩⟩ := bbi_narrow_slice_chain dec π hT a W ha h2a hq hcount'
  have hℓ : sliceLen π.length T ≤ ℓ := sliceLen_le_of_le_mul hT hle
  let C' : NarrowSliceChain dec cnf ρ T ℓ s W :=
    { M := C.M
      start := C.start
      finish := C.finish
      space := fun i hi => le_trans (C.space i hi) hs
      narrow := C.narrow
      link := (C.mono dec hℓ).link }
  exact (hno ρ).false C'

/-- **Restricted view of a chain link (`narrowSliceChain_restricted_link`).** For every assignment
`a` extending `ρ`, if the restrictions of all clauses of `M_i` not satisfied by `ρ` (each of width
`< W`) hold under `a`, and the slice's axioms hold under `a`, then the restrictions of all clauses of
`M_{i+1}` not satisfied by `ρ` hold under `a`. Thus a narrow slice chain is a chain of width-`< W`
memories for the restricted formula. -/
theorem narrowSliceChain_restricted_link (dec : R → Option Bool) {n : Nat} {cnf : CNF n}
    {ρ : Fin n → R} {T ℓ s W : Nat} (C : NarrowSliceChain dec cnf ρ T ℓ s W) {i : Nat}
    (hi : i < T) :
    ∃ D : List (Clause n), D.length ≤ ℓ ∧ (∀ c ∈ D, c ∈ cnf) ∧
      ∀ a : Assignment n, (∀ v b, dec (ρ v) = some b → a v = b) →
        (∀ c ∈ C.M i, ¬ HitsClause dec ρ c → (restrictClause dec ρ c).eval a = true) →
        (∀ c ∈ D, c.eval a = true) →
        ∀ c ∈ C.M (i + 1), ¬ HitsClause dec ρ c →
          clauseWidth (restrictClause dec ρ c) < W ∧ (restrictClause dec ρ c).eval a = true := by
  obtain ⟨D, hD, hDc, hsem⟩ := C.link i hi
  refine ⟨D, hD, hDc, fun a ha hM hDa c hc hnot => ⟨?_, ?_⟩⟩
  · rcases C.narrow (i + 1) (by omega) c hc with h | h
    · exact absurd h hnot
    · exact lt_of_le_of_lt (clauseWidth_restrictClause_le dec ρ c) h
  · have hall : ∀ c ∈ C.M i, c.eval a = true := by
      intro c' hc'
      by_cases hh : HitsClause dec ρ c'
      · obtain ⟨l, hl, hlit⟩ := hh
        refine (Clause.eval_eq_true_iff _ a).mpr ⟨l, hl, ?_⟩
        have := ha _ _ hlit
        simp [Lit.eval, this]
      · rw [eval_restrictClause dec ρ c' a ha hh]
        exact hM c' hc' hh
    rw [← eval_restrictClause dec ρ c a ha hnot]
    exact hsem a hall hDa c hc

/-- **Cumulative slice progress (`narrowSliceChain_cumulative`).** In a narrow slice chain, the
memory at boundary `i ≤ T` is implied by at most `i · ℓ` axioms of the formula. -/
theorem narrowSliceChain_cumulative (dec : R → Option Bool) {n : Nat} {cnf : CNF n}
    {ρ : Fin n → R} {T ℓ s W : Nat} (C : NarrowSliceChain dec cnf ρ T ℓ s W) :
    ∀ i ≤ T, ∃ D : List (Clause n), D.length ≤ i * ℓ ∧ (∀ c ∈ D, c ∈ cnf) ∧
      ∀ a : Assignment n, (∀ c ∈ D, c.eval a = true) → ∀ c ∈ C.M i, c.eval a = true := by
  intro i
  induction i with
  | zero =>
      intro _
      exact ⟨[], by simp, by simp, fun a _ c hc => by rw [C.start] at hc; cases hc⟩
  | succ i ih =>
      intro hi
      obtain ⟨D₀, hD₀, hD₀c, hsem₀⟩ := ih (by omega)
      obtain ⟨D₁, hD₁, hD₁c, hsem₁⟩ := C.link i (by omega)
      refine ⟨D₀ ++ D₁, ?_, ?_, ?_⟩
      · rw [List.length_append, Nat.succ_mul]; omega
      · intro c hc
        rcases List.mem_append.mp hc with h | h
        · exact hD₀c c h
        · exact hD₁c c h
      · intro a ha
        exact hsem₁ a (hsem₀ a fun c hc => ha c (List.mem_append_left _ hc))
          (fun c hc => ha c (List.mem_append_right _ hc))

/-- A chain exhibits an unsatisfiable sub-list of at most `T · ℓ` axioms. -/
theorem narrowSliceChain_core (dec : R → Option Bool) {n : Nat} {cnf : CNF n}
    {ρ : Fin n → R} {T ℓ s W : Nat} (C : NarrowSliceChain dec cnf ρ T ℓ s W) :
    ∃ D : List (Clause n), D.length ≤ T * ℓ ∧ (∀ c ∈ D, c ∈ cnf) ∧
      ∀ a : Assignment n, ∃ c ∈ D, c.eval a = false := by
  obtain ⟨D, hD, hDc, hsem⟩ := narrowSliceChain_cumulative dec C T le_rfl
  refine ⟨D, hD, hDc, fun a => ?_⟩
  by_contra hall
  have hall' : ∀ c ∈ D, c.eval a = true := fun c hc => by
    cases h : c.eval a
    · exact absurd ⟨c, hc, h⟩ hall
    · rfl
  have := hsem a hall' [] C.finish
  simp at this

/-- **Sanity instantiation (`bbi_length_lb_of_core`).** If every sub-list of at most `r - 1`
axioms of `cnf` is satisfiable, then the engine yields: every refutation of clause space `≤ s`
with `(T + 1) · s · 2 ^ W < 3 ^ W` and `T · ℓ < r` has length `> T · ℓ`. -/
theorem bbi_length_lb_of_core {n : Nat} {cnf : CNF n} {r T ℓ s W : Nat} (hT : 1 ≤ T)
    (hcore : ∀ D : List (Clause n), D.length < r → (∀ c ∈ D, c ∈ cnf) →
      ∃ a : Assignment n, ∀ c ∈ D, c.eval a = true)
    (hTr : T * ℓ < r) (hcount : (T + 1) * s * 2 ^ W < 3 ^ W)
    (π : ResConfigProof cnf) (hs : π.clauseSpace ≤ s) :
    T * ℓ < π.length := by
  refine bbi_length_lb_of_no_chain stdDec (a := 1) hT one_le_symbolsFor_stdDec (by simp) (by simp)
    (by simpa using hcount) (fun ρ => ⟨fun C => ?_⟩) π hs
  obtain ⟨D, hD, hDc, hunsat⟩ := narrowSliceChain_core stdDec C
  obtain ⟨a, ha⟩ := hcore D (lt_of_le_of_lt hD hTr) hDc
  obtain ⟨c, hc, hf⟩ := hunsat a
  rw [ha c hc] at hf
  cases hf

end Chains

end PNP.BBIKWaySubspaceAndTotalSpaceCore
