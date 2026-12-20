/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HelmiHW16RenamingLowerBoundsCore

/-!
# Space Lower Bounds for One-Shot Additive Loose Adaptive Renaming (Helmi-Higham-Woelfel 2014/2016)

This module formalizes the full space lower bound for non-deterministic solo-terminating one-shot
additive loose adaptive renaming from Section 4 (`OneShotLB.tex`) of:

- Maryam Helmi, Lisa Higham, and Philipp Woelfel,
  *"Space Bounds for Adaptive Renaming"*,
  *DISC 2014* (`doi:10.1007/978-3-662-45174-8_21`), full version `arXiv:1603.04067v6`.

## Main Results

1. **Domain Shrinking (Section 1 / Lemma 4.1):**
   - `shrinkName`, `shrinkName_bounds`, `shrinkName_strictMono`: pure-`Nat` order-preserving
     rank compression `x - T.rank x`.
   - `shrinkRenamingAlg`, `IsForbidRenamingSpec`, and `lemma_4_1_domain_shrink` (Lemma 4.1 /
     `lem:domain-shrink`): operational register-preserving reduction from `[(k + c) \ T]`-renaming
     to `(k + (c - |T|))`-renaming preserving one-shotness and solo-termination.
2. **Forbidden-Name-Set Invariant and Covering Amplification (Section 2 / Lemmas 4.2--4.5):**
   - `ForbidQuietState`: forbidden-name-set invariant `(D, P', U, c)` tracking a reachable
     configuration `D`, available idle pool `P'`, and `Nodup` forbidden name set `U` in
     `{1, ..., |U| + c}`.
   - `lemma_4_2_forbid` and `lemma_4_2_quiet` (Lemma 4.2 / `lemma:add-help`): among `c + 1`
     startable processes in a quiet configuration with at least `c + 2` startable processes, at
     least one writes to a shared register during its solo `getName()`.
   - `lemma_4_3_forbid` and `lemma_4_3_reachable` (Lemma 4.3 / `lemma:add-main`): amplifies an
     `l`-register cover with `c + 1` silent covering processes to an `(l + 1)`-register cover
     using `c + 1` disjoint startable processes.
   - `lemma_4_4_forbid` and `lemma_4_4_reachable` (Lemma 4.4 / `cor:one-shot`): iterates
     Lemma 4.3 to cover `l + (n' - c) / (c + 1)` distinct registers.
   - `lemma_4_5_forbid` and `lemma_4_5_tight_quiet` (Lemma 4.5 / `lemma:tight`): one-shot
     adaptive tight renaming (`c = 0`) from a quiet configuration with `n' >= 2` startable
     processes requires at least `n'` registers.
3. **Inductive Lower Bound and Sharpness (Section 3 / Lemma 4.6, Theorem 4.7, Corollary 4.1):**
   - `lemma_4_6_arith_caseA` and `lemma_4_6_arith_caseB`: pure-`Nat` elimination of `l` via
     `2 * (b1 + 1) + c * (b2 + 1)` without real arithmetic.
   - `lemma_4_6_forbid` and `lemma_4_6_quiet` (Lemma 4.6 / `lemma:final`): inductive lower bound
     `(2 * (n' - c)) / (c + 2)` from any quiet configuration with `n' >= 2 * c + 2` startable
     processes.
   - `theorem_4_7_oneShot_lower_bound` (Theorem 4.7 / `theorem:one-shot`): for all `n >= 2` and
     all `c : Nat`, one-shot `(k + c)`-adaptive renaming requires at least
     `(2 * (n - c)) / (c + 2)` shared registers (closing both `n >= 2 * c + 2` via Lemma 4.6 and
     the `n < 2 * c + 2` regime via Lemma 4.2).
   - `corollary_4_1_oneShot_tight` (Corollary 4.1): tight one-shot renaming (`c = 0`) requires
     at least `n` registers for all `n >= 2`.
   - `theorem_4_7_sharpness_ce_n1`: explicit `0`-register deterministic one-shot tight renaming
     object at `n = 1, c = 0`, showing `n >= 2` is sharp.
-/

set_option autoImplicit false

namespace PNP.HelmiHW16OneShotLowerBoundCore

open PNP.HelmiHW16RenamingModelCore
open PNP.HelmiHW16RenamingLowerBoundsCore

/-! ## Section 1: Domain Shrinking (Paper Lemma 4.1) -/

/-- Rank-compressed name `x - |{t in T | t <= x}|` used in Lemma 4.1 (`lem:domain-shrink`). -/
def shrinkName (T : NatSet) (x : Nat) : Nat := x - T.rank x

/-- Upper bound on `T.rank x` when `T` contains only positive integers and `x` is not in `T`. -/
theorem rank_lt_of_not_mem {T : NatSet} {x : Nat}
    (hpos : forall t, T.mem t -> 1 <= t) (hx1 : 1 <= x) (hnot : Not (T.mem x)) :
    T.rank x < x := by
  have hle : (T.elems.filter (fun y => decide (y <= x))).length <= (posRange (x - 1)).length := by
    apply nodup_subset_length_le (T.nodup.filter _)
    intro t ht
    have ht' := List.mem_filter.mp ht
    have htle : t <= x := of_decide_eq_true ht'.2
    have htne : Not (t = x) := fun heq => by subst heq; exact hnot ht'.1
    have htpos := hpos t ht'.1
    exact mem_posRange.mpr (And.intro htpos (by omega))
  rw [length_posRange] at hle; unfold NatSet.rank; omega

/-- Bounds on `shrinkName T x`: if `T` is contained in `{1, ..., B}` and `x in {1, ..., B} \ T`,
then `1 <= shrinkName T x <= B - T.card`. -/
theorem shrinkName_bounds {T : NatSet} {B x : Nat}
    (hT : forall t, T.mem t -> 1 <= t /\ t <= B)
    (hx1 : 1 <= x) (hxB : x <= B) (hnot : Not (T.mem x)) :
    1 <= shrinkName T x /\ shrinkName T x <= B - T.card := by
  have hlt := rank_lt_of_not_mem (fun t ht => (hT t ht).1) hx1 hnot
  have hsplit := list_filter_partition_length T.elems (fun y => decide (y <= x))
  let gtList := (List.range (B - x)).map (fun i => x + 1 + i)
  have hgt_le : (T.elems.filter (fun y => !decide (y <= x))).length <= gtList.length := by
    apply nodup_subset_length_le (T.nodup.filter _)
    intro t ht
    have ht' := List.mem_filter.mp ht
    have hc := ht'.2; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc
    have htB := (hT t ht'.1).2
    exact List.mem_map.mpr
      (Exists.intro (t - (x + 1)) (And.intro (List.mem_range.mpr (by omega)) (by omega)))
  have hgt_len : gtList.length = B - x := by simp [gtList]
  unfold NatSet.rank at hlt
  unfold shrinkName NatSet.rank NatSet.card
  omega

/-- Strict monotonicity of `shrinkName T` on positive integers outside `T`. -/
theorem shrinkName_strictMono {T : NatSet} {x y : Nat}
    (hpos : forall t, T.mem t -> 1 <= t)
    (hx1 : 1 <= x) (hxy : x < y) (hnotx : Not (T.mem x)) (hnoty : Not (T.mem y)) :
    shrinkName T x < shrinkName T y := by
  have hrlt_x := rank_lt_of_not_mem hpos hx1 hnotx
  have hmid : (T.elems.filter (fun t => decide (t <= y))).length <=
      (T.elems.filter (fun t => decide (t <= x))).length +
      (T.elems.filter (fun t => decide (x < t /\ t < y))).length := by
    have hgen : forall (xs : List Nat),
        (xs.filter (fun t => decide (t <= y))).length <=
        (xs.filter (fun t => decide (t <= x))).length +
        (xs.filter (fun t => decide (x < t /\ t < y))).length \/ Membership.mem xs y := by
      intro xs
      induction xs with
      | nil => exact Or.inl (Nat.le_refl 0)
      | cons a rest ih =>
        cases ih with
        | inr hmem => exact Or.inr (List.mem_cons_of_mem a hmem)
        | inl hle =>
          by_cases hay : a = y
          . subst hay; exact Or.inr List.mem_cons_self
          . left
            by_cases hax : a <= x
            . have h1 : decide (a <= y) = true := decide_eq_true (by omega)
              have h2 : decide (a <= x) = true := decide_eq_true hax
              have h3 : decide (x < a /\ a < y) = false := decide_eq_false (by omega)
              simp only [List.filter_cons, h1, h2, h3, Bool.false_eq_true, ite_true, ite_false,
                List.length_cons]
              omega
            . by_cases ha_y : a <= y
              . have h1 : decide (a <= y) = true := decide_eq_true ha_y
                have h2 : decide (a <= x) = false := decide_eq_false hax
                have h3 : decide (x < a /\ a < y) = true := decide_eq_true (by omega)
                simp only [List.filter_cons, h1, h2, h3, Bool.false_eq_true, ite_true, ite_false,
                  List.length_cons]
                omega
              . have h1 : decide (a <= y) = false := decide_eq_false ha_y
                have h2 : decide (a <= x) = false := decide_eq_false hax
                have h3 : decide (x < a /\ a < y) = false := decide_eq_false (by omega)
                simp only [List.filter_cons, h1, h2, h3, Bool.false_eq_true, ite_false]
                exact hle
    cases hgen T.elems with | inl hle => exact hle | inr hy => exact False.elim (hnoty hy)
  let betList := (List.range (y - x - 1)).map (fun i => x + 1 + i)
  have hbet_le :
      (T.elems.filter (fun t => decide (x < t /\ t < y))).length <= betList.length := by
    apply nodup_subset_length_le (T.nodup.filter _)
    intro t ht
    have hcond := of_decide_eq_true (List.mem_filter.mp ht).2
    exact List.mem_map.mpr
      (Exists.intro (t - (x + 1)) (And.intro (List.mem_range.mpr (by omega)) (by omega)))
  have hbet_len : betList.length = y - x - 1 := by simp [betList]
  unfold shrinkName NatSet.rank at hrlt_x |-; omega

/-- Relabeling a process phase by applying `shrinkName T` to owned names. -/
def shrinkPhase (T : NatSet) : ProcPhase -> ProcPhase
  | .idle => ProcPhase.idle
  | .inGetName => ProcPhase.inGetName
  | .ownsName x => ProcPhase.ownsName (shrinkName T x)
  | .inRelName => ProcPhase.inRelName

/-- Operational algorithm transformation for Lemma 4.1 (`lem:domain-shrink`), reusing the exact
same `m` shared registers and actions while compressing returned names via `shrinkName T`. -/
def shrinkRenamingAlg {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (T : NatSet) :
    SharedMemAlg n m State Val Choice where
  initState := A.initState
  initReg := A.initReg
  phase := fun s => shrinkPhase T (A.phase s)
  action := A.action
  init_idle := fun p => by simp [shrinkPhase, A.init_idle p]
  idle_action := fun p s h => by
    cases hph : A.phase s <;> simp [shrinkPhase, hph] at h
    exact A.idle_action p s hph
  invokeGetName_phase := fun p s next tau ha => by
    cases A.invokeGetName_phase p s next tau ha with
    | inl h => exact Or.inl (by simp [shrinkPhase, h])
    | inr h =>
      cases h with
      | intro x hx => exact Or.inr (Exists.intro (shrinkName T x) (by simp [shrinkPhase, hx]))
  inGetName_action := fun p s h => by
    cases hph : A.phase s <;> simp [shrinkPhase, hph] at h
    exact A.inGetName_action p s hph
  inGetName_read_phase := fun p s r next v tau h ha => by
    cases hph : A.phase s <;> simp [shrinkPhase, hph] at h
    cases A.inGetName_read_phase p s r next v tau hph ha with
    | inl h1 => exact Or.inl (by simp [shrinkPhase, h1])
    | inr h2 =>
      cases h2 with
      | intro x hx => exact Or.inr (Exists.intro (shrinkName T x) (by simp [shrinkPhase, hx]))
  inGetName_write_phase := fun p s r v next tau h ha => by
    cases hph : A.phase s <;> simp [shrinkPhase, hph] at h
    cases A.inGetName_write_phase p s r v next tau hph ha with
    | inl h1 => exact Or.inl (by simp [shrinkPhase, h1])
    | inr h2 =>
      cases h2 with
      | intro x hx => exact Or.inr (Exists.intro (shrinkName T x) (by simp [shrinkPhase, hx]))
  ownsName_action := fun p s _ h => by
    cases hph : A.phase s <;> simp [shrinkPhase, hph] at h
    exact A.ownsName_action p s _ hph
  invokeRelName_phase := fun p s next tau ha => by
    cases A.invokeRelName_phase p s next tau ha with
    | inl h => exact Or.inl (by simp [shrinkPhase, h])
    | inr h => exact Or.inr (by simp [shrinkPhase, h])
  inRelName_action := fun p s h => by
    cases hph : A.phase s <;> simp [shrinkPhase, hph] at h
    exact A.inRelName_action p s hph
  inRelName_read_phase := fun p s r next v tau h ha => by
    cases hph : A.phase s <;> simp [shrinkPhase, hph] at h
    cases A.inRelName_read_phase p s r next v tau hph ha with
    | inl h1 => exact Or.inl (by simp [shrinkPhase, h1])
    | inr h2 => exact Or.inr (by simp [shrinkPhase, h2])
  inRelName_write_phase := fun p s r v next tau h ha => by
    cases hph : A.phase s <;> simp [shrinkPhase, hph] at h
    cases A.inRelName_write_phase p s r v next tau hph ha with
    | inl h1 => exact Or.inl (by simp [shrinkPhase, h1])
    | inr h2 => exact Or.inr (by simp [shrinkPhase, h2])

/-- Specification of `[(k + c) \ T]`-renaming (Section 4, before Lemma 4.1). -/
structure IsForbidRenamingSpec {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (b c : Nat) (T : NatSet) : Prop where
  -- Underlying `b`-bounded `(k + c)`-adaptive renaming specification.
  baseSpec : IsRenamingSpec A b (fun k => k + c)
  -- Every forbidden name in `T` lies in `{1, ..., 1 + c}`.
  forbid_range : forall t, T.mem t -> 1 <= t /\ t <= 1 + c
  -- No process owns any name in `T` in any reachable configuration.
  avoids_forbid : forall C p x, Reachable A C -> OwnsName A C p x -> Not (T.mem x)

/-- Execution equivalence between `A` and `shrinkRenamingAlg A T`. -/
theorem shrinkRenamingAlg_exec {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (T : NatSet)
    (C : Config n m State Val) (sigma : Schedule n Choice) :
    exec (shrinkRenamingAlg A T) C sigma = exec A C sigma := by
  induction sigma generalizing C with
  | nil => rfl
  | cons st _ ih => exact ih (stepCfg A C st)

/-- Lemma 4.1 (`lem:domain-shrink`): any `[(k + c) \ T]`-renaming implementation `A` yields a
`[(k + (c - |T|)) \ empty]`-renaming implementation `shrinkRenamingAlg A T` using the exact
same `m` registers, preserving one-shotness and solo-termination. -/
theorem lemma_4_1_domain_shrink {n m b c : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (T : NatSet)
    (hspec : IsForbidRenamingSpec A b c T) :
    let A' := shrinkRenamingAlg A T
    IsRenamingSpec A' b (fun k => k + (c - T.card)) /\
    (IsOneShot A -> IsOneShot A') /\
    (IsSoloTerminatingGetName A -> IsSoloTerminatingGetName A') := by
  have hreach_iff : forall C, Reachable (shrinkRenamingAlg A T) C <-> Reachable A C := fun C =>
    Iff.intro
      (fun h => by
        cases h with | intro s hs => exact Exists.intro s (by rw [<- shrinkRenamingAlg_exec]; exact hs))
      (fun h => by
        cases h with | intro s hs => exact Exists.intro s (by rw [shrinkRenamingAlg_exec]; exact hs))
  have hpart_eq : forall C p, participates (shrinkRenamingAlg A T) C p = participates A C p :=
    fun C p => by
      unfold participates; dsimp only [shrinkRenamingAlg]; cases A.phase (C.proc p) <;> rfl
  have hmax_eq : forall C sigma,
      maxParticipants (shrinkRenamingAlg A T) C sigma = maxParticipants A C sigma := by
    intro C sigma
    induction sigma generalizing C with
    | nil =>
      unfold maxParticipants numParticipants
      rw [show (fun p => participates (shrinkRenamingAlg A T) C p) = (fun p => participates A C p)
        from funext (hpart_eq C)]
    | cons st rest ih =>
      simp only [maxParticipants]
      have hnum : numParticipants (shrinkRenamingAlg A T) C = numParticipants A C := by
        unfold numParticipants
        rw [show (fun p => participates (shrinkRenamingAlg A T) C p) = (fun p => participates A C p)
          from funext (hpart_eq C)]
      rw [hnum]; exact congrArg (Nat.max _) (ih (stepCfg A C st))
  have hT_card_le : T.card <= 1 + c := by
    have hle :=
      nodup_subset_length_le T.nodup (fun t ht => mem_posRange.mpr (hspec.forbid_range t ht))
    rw [length_posRange] at hle; exact hle
  have howns_inv : forall C p y, OwnsName (shrinkRenamingAlg A T) C p y ->
      Exists fun x => OwnsName A C p x /\ y = shrinkName T x := fun C p y h => by
    unfold OwnsName at h; dsimp only [shrinkRenamingAlg] at h
    cases hph : A.phase (C.proc p) <;> simp [shrinkPhase, hph] at h
    exact Exists.intro _ (And.intro hph h.symm)
  refine And.intro (IsRenamingSpec.mk ?_ ?_ ?_) (And.intro ?_ ?_)
  . intro C p q y1 y2 hC hp hq hne heq
    have hCA := (hreach_iff C).mp hC
    cases howns_inv C p y1 hp with | intro x1 hx1 =>
      cases howns_inv C q y2 hq with | intro x2 hx2 =>
        have hne_x := hspec.baseSpec.unique_names C p q x1 x2 hCA hx1.1 hx2.1 hne
        have h1 := hspec.baseSpec.pos_names C p x1 hCA hx1.1
        have h2 := hspec.baseSpec.pos_names C q x2 hCA hx2.1
        have ha1 := hspec.avoids_forbid C p x1 hCA hx1.1
        have ha2 := hspec.avoids_forbid C q x2 hCA hx2.1
        have hlt_or : x1 < x2 \/ x2 < x1 := by omega
        cases hlt_or with
        | inl hlt =>
          have hsm :=
            shrinkName_strictMono (fun t ht => (hspec.forbid_range t ht).1) h1 hlt ha1 ha2
          omega
        | inr hlt =>
          have hsm :=
            shrinkName_strictMono (fun t ht => (hspec.forbid_range t ht).1) h2 hlt ha2 ha1
          omega
  . intro C p y hC hp
    have hCA := (hreach_iff C).mp hC
    cases howns_inv C p y hp with | intro x hx =>
      have hrlt := rank_lt_of_not_mem (fun t ht => (hspec.forbid_range t ht).1)
        (hspec.baseSpec.pos_names C p x hCA hx.1) (hspec.avoids_forbid C p x hCA hx.1)
      rw [hx.2]; unfold shrinkName; omega
  . intro C_start sigma p y hC_start hsingle hmax
    have hCA := (hreach_iff C_start).mp hC_start
    rw [hmax_eq] at hmax |-
    cases hsingle.2 with | intro st h1 => cases h1 with | intro rest h2 =>
      have howns_end := h2.2.2.1; rw [shrinkRenamingAlg_exec] at howns_end
      cases howns_inv (exec A C_start sigma) p y howns_end with | intro x hx =>
        have hidleA : IsIdle A C_start p := by
          have h := hsingle.1; unfold IsIdle at h |-; dsimp only [shrinkRenamingAlg] at h
          cases hph : A.phase (C_start.proc p) <;> simp [shrinkPhase, hph] at h; rfl
        have hsingleA : SingleGetNameExec A C_start sigma p x := by
          refine And.intro hidleA (Exists.intro st (Exists.intro rest
            (And.intro h2.1 (And.intro h2.2.1 (And.intro hx.1 ?_)))))
          intro s1 s2 hsp hs2
          have hm := h2.2.2.2 s1 s2 hsp hs2
          have hsteq : stepCfg (shrinkRenamingAlg A T) C_start st = stepCfg A C_start st := rfl
          rw [hsteq, shrinkRenamingAlg_exec] at hm
          dsimp only [shrinkRenamingAlg] at hm
          cases hph : A.phase ((exec A (stepCfg A C_start st) s1).proc p) <;>
            simp [shrinkPhase, hph] at hm
          rfl
        have hmax_pos : 1 <= maxParticipants A C_start sigma := by
          rw [h2.1, maxParticipants]
          have hstep_part : participates A (stepCfg A C_start st) p = true := by
            cases A.idle_action p (C_start.proc p) hidleA with | intro next ha =>
              unfold participates; simp only [stepCfg, h2.2.1, ha, updateFn_same]
              cases A.invokeGetName_phase p (C_start.proc p) next st.2 ha with
              | inl h1' => rw [h1']; rfl
              | inr h2' => cases h2' with | intro _ hx' => rw [hx']; rfl
          exact Nat.le_trans (length_filter_pos _ (List.mem_finRange p) hstep_part)
            (Nat.le_trans (numParticipants_le_maxParticipants A _ rest) (Nat.le_max_right _ _))
        have hsb := shrinkName_bounds
          (fun t ht =>
            And.intro (hspec.forbid_range t ht).1 (by have h := (hspec.forbid_range t ht).2; omega))
          (hspec.baseSpec.pos_names (exec A C_start sigma) p x (reachable_exec A hCA sigma) hx.1)
          (hspec.baseSpec.adaptive_names C_start sigma p x hCA hsingleA hmax)
          (hspec.avoids_forbid (exec A C_start sigma) p x (reachable_exec A hCA sigma) hx.1)
        rw [hx.2]; omega
  . intro hos p s _ hph
    dsimp only [shrinkRenamingAlg] at hph |-
    cases hphA : A.phase s <;> simp [shrinkPhase, hphA] at hph
    exact hos p s _ hphA
  . intro hsolo C p hC hph
    have hphA : IsIdle A C p \/ A.phase (C.proc p) = ProcPhase.inGetName := by
      cases hph with
      | inl hi =>
        left; unfold IsIdle at hi |-; dsimp only [shrinkRenamingAlg] at hi
        cases h0 : A.phase (C.proc p) <;> simp [shrinkPhase, h0] at hi; rfl
      | inr hin =>
        right; dsimp only [shrinkRenamingAlg] at hin
        cases h0 : A.phase (C.proc p) <;> simp [shrinkPhase, h0] at hin; rfl
    cases hsolo C p ((hreach_iff C).mp hC) hphA with | intro sigma hs =>
      cases hs with | intro x hx =>
        exact Exists.intro sigma (Exists.intro (shrinkName T x) (And.intro hx.1
          (by
            unfold OwnsName; rw [shrinkRenamingAlg_exec]
            dsimp only [shrinkRenamingAlg]; rw [hx.2]; rfl)))

/-! ## Section 2: Forbidden-Name-Set Invariant and Covering Amplification (Lemmas 4.2--4.5) -/

/-- Forbidden-name-set quiet-state invariant `(D, P', U, c)` for one-shot additive loose renaming. -/
structure ForbidQuietState {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice)
    (D : Config n m State Val) (P' : List (Fin n)) (U : List Nat) (c : Nat) : Prop where
  -- Configuration `D` is reachable from `initCfg A`.
  reachable : Reachable A D
  -- Available startable pool `P'` has no duplicate processes.
  pool_nodup : P'.Nodup
  -- Every process in `P'` is idle (startable) in `D`.
  pool_idle : forall p, Membership.mem P' p -> IsIdle A D p
  -- Forbidden name list `U` has no duplicates.
  forbid_nodup : U.Nodup
  -- Every forbidden name in `U` lies in `{1, ..., U.length + c}`.
  forbid_range : forall u, Membership.mem U u -> 1 <= u /\ u <= U.length + c
  -- Any `P'`-only schedule `tau` from `D` gives owning processes in `P'` valid names outside `U`
  -- bounded by `U.length + (procsOf tau).length + c`.
  pool_names : forall tau p x,
    IsSetOnly (fun q => Membership.mem P' q) tau ->
    Membership.mem P' p ->
    OwnsName A (exec A D tau) p x ->
    1 <= x /\ x <= U.length + (procsOf tau).length + c /\ Not (Membership.mem U x)

/-- Witness that some `P`-only schedule from `D` reaches a configuration covering at least `target`
distinct registers. -/
inductive CoverLowerBoundWitness {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (D : Config n m State Val)
    (P : List (Fin n)) (target : Nat) : Prop where
  -- `P`-only schedule `sched` reaching a configuration where `procs` covers `regs` (`>= target`).
  | mk (sched : Schedule n Choice) (procs : List (Fin n)) (regs : List (Fin m))
      (sched_only : IsSetOnly (fun p => Membership.mem P p) sched)
      (regs_nodup : regs.Nodup)
      (regs_len : target <= regs.length)
      (covers : CoversSet A (exec A D sched) procs regs) :
      CoverLowerBoundWitness A D P target

/-- List of startable (idle) processes in configuration `D`. -/
def startableProcs {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (D : Config n m State Val) : List (Fin n) :=
  (List.finRange n).filter (fun p => !participates A D p)

/-- Membership in `startableProcs A D` is equivalent to `IsIdle A D p`. -/
theorem mem_startableProcs {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (D : Config n m State Val) (p : Fin n) :
    Membership.mem (startableProcs A D) p <-> IsIdle A D p := by
  unfold startableProcs IsIdle participates
  simp only [List.mem_filter, List.mem_finRange, true_and, Bool.not_eq_true']
  cases A.phase (D.proc p) <;> simp [ProcPhase.participates]

/-- Any reachable quiet configuration `D` of a one-shot `(k + c)`-adaptive renaming algorithm
induces a `ForbidQuietState` with pool `startableProcs A D`. -/
theorem forbidQuietState_of_quiet {n m c : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice)
    (hos : IsOneShot A)
    (hspec : IsRenamingSpec A n (fun k => k + c))
    {D : Config n m State Val} (hD : Reachable A D) (hqui : IsQuiet A D) :
    Exists fun U => ForbidQuietState A D (startableProcs A D) U c := by
  let X := (List.finRange n).filter (fun p => participates A D p)
  have hX_nd : X.Nodup := (List.nodup_finRange n).filter _
  have hX_own : forall p, Membership.mem X p -> Exists fun x => OwnsName A D p x := fun p hp => by
    have hpart := (List.mem_filter.mp hp).2
    cases hqui p with
    | inl hi => have hf := participates_false_of_isIdle hi; rw [hf] at hpart; cases hpart
    | inr ho => exact ho
  let nameX : { p : Fin n // Membership.mem X p } -> Nat :=
    fun p => Classical.choose (hX_own p.1 p.2)
  have hnameX_spec : forall p : { p : Fin n // Membership.mem X p }, OwnsName A D p.1 (nameX p) :=
    fun p => Classical.choose_spec (hX_own p.1 p.2)
  let U := X.attach.map nameX
  have hU_nd : U.Nodup := nodup_map_of_inj nameX (nodup_attach_of_nodup hX_nd) (fun a b hab =>
    Subtype.ext (Classical.byContradiction (fun hne =>
      hspec.unique_names D a.1 b.1 (nameX a) (nameX b) hD
        (hnameX_spec a) (hnameX_spec b) hne hab)))
  have hU_len : U.length = X.length := by simp [U]
  have hU_range : forall u, Membership.mem U u -> 1 <= u /\ u <= U.length + c := fun u hu => by
    cases List.mem_map.mp hu with | intro p hp =>
      rw [<- hp.2, hU_len]
      exact oneShot_adaptive_at_end A (fun k => k + c) hos hspec
        (fun _ _ h => by omega) hD (hnameX_spec p)
  refine Exists.intro U (ForbidQuietState.mk hD ((List.nodup_finRange n).filter _)
    (fun p hp => (mem_startableProcs A D p).mp hp) hU_nd hU_range ?_)
  intro tau p x _ hp howns
  have hreach_tau := reachable_exec A hD tau
  have hres := oneShot_adaptive_at_end A (fun k => k + c) hos hspec
    (fun _ _ h => by omega) hreach_tau howns
  have hnum_le : numParticipants A (exec A D tau) <= U.length + (procsOf tau).length := by
    rw [hU_len]
    have hsub : forall q, Membership.mem ((List.finRange n).filter
        (fun r => participates A (exec A D tau) r)) q -> Membership.mem (X ++ procsOf tau) q := by
      intro q hq
      have hq_part := (List.mem_filter.mp hq).2
      by_cases hqD : participates A D q = true
      . exact List.mem_append_left _ (List.mem_filter.mpr (And.intro (List.mem_finRange q) hqD))
      . by_cases hqm : Membership.mem (procsOf tau) q
        . exact List.mem_append_right _ hqm
        . exfalso
          have hproc := exec_proc_unaffected A D (q := q) (fun st hst heq =>
            hqm (mem_procsOf.mpr (Exists.intro st (And.intro hst heq))))
          simp only [participates, hproc] at hq_part; exact hqD hq_part
    have hle := nodup_subset_length_le ((List.nodup_finRange n).filter _) hsub
    rw [List.length_append] at hle; exact hle
  refine And.intro hres.1 (And.intro (by omega) ?_)
  intro hxU
  cases List.mem_map.mp hxU with | intro q hq =>
    have hq_owns_end : OwnsName A (exec A D tau) q.1 x := by
      rw [<- hq.2]; exact oneShot_ownsName_persist A hos D tau q.1 (nameX q) (hnameX_spec q)
    have hpq : Not (p = q.1) := fun heq => by
      have hq_part := (List.mem_filter.mp q.2).2
      have hf := participates_false_of_isIdle ((mem_startableProcs A D p).mp hp)
      rw [heq] at hf; rw [hf] at hq_part; cases hq_part
    exact hspec.unique_names (exec A D tau) p q.1 x x hreach_tau howns hq_owns_end hpq rfl

/-- The initial configuration `initCfg A` satisfies
`ForbidQuietState A (initCfg A) (List.finRange n) [] c`. -/
theorem forbidQuietState_of_init {n m c : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice)
    (hos : IsOneShot A)
    (hspec : IsRenamingSpec A n (fun k => k + c)) :
    ForbidQuietState A (initCfg A) (List.finRange n) [] c := by
  refine ForbidQuietState.mk (reachable_init A) (List.nodup_finRange n)
    (fun p _ => A.init_idle p) List.nodup_nil (fun _ h => by cases h) ?_
  intro tau p x _ _ howns
  have hres := oneShot_adaptive_at_end A (fun k => k + c) hos hspec
    (fun _ _ h => by omega) (reachable_exec A (reachable_init A) tau) howns
  have hnum_le : numParticipants A (exec A (initCfg A) tau) <= (procsOf tau).length := by
    apply nodup_subset_length_le ((List.nodup_finRange n).filter _)
    intro q hq
    have hq_part := (List.mem_filter.mp hq).2
    exact Classical.byContradiction (fun hnot => by
      have hproc := exec_proc_unaffected A (initCfg A) (q := q) (fun st hst heq =>
        hnot (mem_procsOf.mpr (Exists.intro st (And.intro hst heq))))
      have hf := participates_false_of_isIdle (C := initCfg A) (A.init_idle q)
      unfold participates at hq_part hf; rw [hproc] at hq_part; rw [hf] at hq_part; cases hq_part)
  simp only [List.length_nil, Nat.zero_add]
  exact And.intro hres.1 (And.intro (by omega) (fun h => by cases h))

/-- In a one-shot algorithm, any process that starts idle in `D0` and steps in `rho` participates
in `exec A D0 rho`. -/
theorem oneShot_participates_of_mem_procsOf {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (hos : IsOneShot A)
    {D0 : Config n m State Val} (hD0 : Reachable A D0)
    (rho : Schedule n Choice) {p : Fin n}
    (hidle : IsIdle A D0 p) (hmem : Membership.mem (procsOf rho) p) :
    participates A (exec A D0 rho) p = true := by
  cases mem_procsOf.mp hmem with | intro st hst =>
    have hgen : forall (C : Config n m State Val) (s : Schedule n Choice),
        Reachable A C -> IsIdle A C p ->
        (Exists fun st' => Membership.mem s st' /\ st'.1 = p) ->
        participates A (exec A C s) p = true := by
      intro C s
      induction s generalizing C with
      | nil => intro _ _ hex; cases hex with | intro _ h => cases h.1
      | cons a rest ih =>
        intro hC hi hex
        by_cases hap : a.1 = p
        . have hpart1 : participates A (stepCfg A C a) p = true := by
            cases A.idle_action p (C.proc p) hi with | intro next ha =>
              unfold participates; simp only [stepCfg, hap, ha, updateFn_same]
              cases A.invokeGetName_phase p (C.proc p) next a.2 ha with
              | inl h1 => rw [h1]; rfl
              | inr h2 => cases h2 with | intro _ hx => rw [hx]; rfl
          exact oneShot_participates_exec A hos (reachable_exec A hC [a]) rest p hpart1
        . have hi' : IsIdle A (stepCfg A C a) p := by
            unfold IsIdle; rw [stepCfg_proc_other A C a (fun h => hap h.symm)]; exact hi
          apply ih (stepCfg A C a) (reachable_exec A hC [a]) hi'
          cases hex with | intro st' hst' =>
            cases hst'.1 with
            | head => exact False.elim (hap hst'.2)
            | tail _ hm => exact Exists.intro st' (And.intro hm hst'.2)
    exact hgen D0 rho hD0 hidle (Exists.intro st hst)

/-- Concatenating silent solo `getName()` schedules of a `Nodup` list `Q` keeps all registers
unchanged and preserves each process's solo-returned name. -/
theorem concat_silent_solo_runs {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice) (D : Config n m State Val)
    (Q : List (Fin n)) (hQ : Q.Nodup)
    (sigmaOf : Fin n -> Schedule n Choice) (nameOf : Fin n -> Nat)
    (hspecQ : forall q, Membership.mem Q q ->
      IsProcOnly q (sigmaOf q) /\ WritesOnlyIn A [] D (sigmaOf q) /\
      OwnsName A (exec A D (sigmaOf q)) q (nameOf q)) :
    Exists fun tau =>
      IsSetOnly (fun p => Membership.mem Q p) tau /\
      WritesOnlyIn A [] D tau /\
      forall q, Membership.mem Q q -> OwnsName A (exec A D tau) q (nameOf q) := by
  induction Q with
  | nil =>
    exact Exists.intro [] (And.intro (isSetOnly_nil _) (And.intro trivial (fun _ h => by cases h)))
  | cons a rest ih =>
    have hc := List.nodup_cons.mp hQ
    have ha := hspecQ a List.mem_cons_self
    cases ih hc.2 (fun q hq => hspecQ q (List.mem_cons_of_mem a hq)) with
    | intro tau_r htr =>
      have hind_a := noWrite_indist A ha.1 ha.2.1
      have htr_not_a : IsSetOnly (fun p => Not (p = a)) tau_r := fun st hst heq => by
        have hm := htr.1 st hst; rw [heq] at hm; exact hc.1 hm
      have hnw_tr : WritesOnlyIn A [] (exec A D (sigmaOf a)) tau_r := by
        suffices hgen : forall (C1 C2 : Config n m State Val) (s : Schedule n Choice),
            IndistTo (fun p => Not (p = a)) C1 C2 -> IsSetOnly (fun p => Not (p = a)) s ->
            WritesOnlyIn A [] C2 s -> WritesOnlyIn A [] C1 s by
          exact hgen (exec A D (sigmaOf a)) D tau_r hind_a htr_not_a htr.2.1
        intro C1 C2 s
        induction s generalizing C1 C2 with
        | nil => intro _ _ _; trivial
        | cons st _ ihs =>
          intro hind hso hnw
          have hst_na := hso st List.mem_cons_self
          refine And.intro (fun r hwr => hnw.1 r ?_) (ihs (stepCfg A C1 st) (stepCfg A C2 st)
            (indist_step_of_mem A hind st hst_na)
            (fun s' hs' => hso s' (List.mem_cons_of_mem st hs')) hnw.2)
          unfold StepWritesReg at hwr |-; rw [<- hind.1 st.1 hst_na]; exact hwr
      refine Exists.intro (sigmaOf a ++ tau_r) (And.intro
        (isSetOnly_append
          (isSetOnly_mono ha.1 (fun _ h => by subst h; exact List.mem_cons_self))
          (isSetOnly_mono htr.1 (fun _ h => List.mem_cons_of_mem a h)))
        (And.intro (writesOnlyIn_append A ha.2.1 hnw_tr) ?_))
      intro q hq; rw [exec_append]
      cases hq with
      | head =>
        have hproc := exec_proc_unaffected A (exec A D (sigmaOf a)) (q := a)
          (fun st hst heq => htr_not_a st hst heq)
        unfold OwnsName; rw [hproc]; exact ha.2.2
      | tail _ hqr =>
        have hqa : Not (q = a) := fun h => by subst h; exact hc.1 hqr
        have hind_end := indist_exec_of_setOnly A hind_a htr_not_a
        unfold OwnsName; rw [hind_end.1 q hqa]; exact htr.2.2 q hqr

/-- Lemma 4.2 (`lemma:add-help`, forbidden-set generalization): under `ForbidQuietState A D P' U c`
with `P'.length >= c + 2`, among any `c + 1` processes in `P'`, at least one writes to a register
in its solo `getName()` run from `D`. -/
theorem lemma_4_2_forbid {n m c : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice)
    (hunique : forall C p q x y, Reachable A C ->
      OwnsName A C p x -> OwnsName A C q y -> Not (p = q) -> Not (x = y))
    (hsolo : IsSoloTerminatingGetName A)
    {D : Config n m State Val} {P' : List (Fin n)} {U : List Nat}
    (hfq : ForbidQuietState A D P' U c)
    (hP'_len : c + 2 <= P'.length)
    (Q : List (Fin n)) (hQ_nd : Q.Nodup) (hQ_len : Q.length = c + 1)
    (hQ_sub : forall q, Membership.mem Q q -> Membership.mem P' q)
    (sigmaOf : Fin n -> Schedule n Choice) (nameOf : Fin n -> Nat)
    (hsigmaQ : forall q, Membership.mem Q q ->
      IsProcOnly q (sigmaOf q) /\ OwnsName A (exec A D (sigmaOf q)) q (nameOf q)) :
    Exists fun q => Membership.mem Q q /\ Not (WritesOnlyIn A [] D (sigmaOf q)) := by
  apply Classical.byContradiction
  intro hnone
  have hall_nw : forall q, Membership.mem Q q -> WritesOnlyIn A [] D (sigmaOf q) := fun q hq =>
    Classical.byContradiction (fun hnw => hnone (Exists.intro q (And.intro hq hnw)))
  have hq'_ex : Exists fun q' => Membership.mem P' q' /\ Not (Membership.mem Q q') :=
    Classical.byContradiction (fun hall => by
      have hle := nodup_subset_length_le hfq.pool_nodup (fun p hp =>
        Classical.byContradiction (fun hnot => hall (Exists.intro p (And.intro hp hnot))))
      omega)
  cases hq'_ex with | intro q' hq' =>
    cases hsolo D q' hfq.reachable (Or.inl (hfq.pool_idle q' hq'.1)) with | intro sig' hsig' =>
      cases hsig' with | intro x' hx' =>
        cases concat_silent_solo_runs A D Q hQ_nd sigmaOf nameOf
            (fun q hq => And.intro (hsigmaQ q hq).1 (And.intro (hall_nw q hq) (hsigmaQ q hq).2)) with
        | intro tau htau =>
          let E := exec A (exec A D tau) sig'
          have hE_reach := reachable_exec A (reachable_exec A hfq.reachable tau) sig'
          have hq'_owns_E : OwnsName A E q' x' := by
            have hind_end := indist_exec_of_setOnly A (noWrite_indist A htau.1 htau.2.1)
              (isSetOnly_mono hx'.1 (fun _ h => by subst h; exact hq'.2))
            unfold OwnsName; rw [hind_end.1 q' hq'.2]; exact hx'.2
          let f_name : Fin n -> Nat := fun p => if p = q' then x' else nameOf p
          have hf_owns : forall p, Membership.mem (q' :: Q) p -> OwnsName A E p (f_name p) :=
            fun p hp => by
              cases hp with
              | head => simp only [f_name, ite_true]; exact hq'_owns_E
              | tail _ hqQ =>
                have hne : Not (p = q') := fun h => by subst h; exact hq'.2 hqQ
                simp only [f_name, hne, ite_false]
                have hproc := exec_proc_unaffected A (exec A D tau) (q := p) (fun st hst heq =>
                  hne (heq.symm.trans (hx'.1 st hst)))
                unfold OwnsName; rw [hproc]; exact htau.2.2 p hqQ
          have hf_bound : forall p, Membership.mem (q' :: Q) p ->
              1 <= f_name p /\ f_name p <= U.length + 1 + c /\ Not (Membership.mem U (f_name p)) :=
            fun p hp => by
              cases hp with
              | head =>
                simp only [f_name, ite_true]
                have hpl := procsOf_length_le_of_isSetOnly (S := [q'])
                  (isSetOnly_mono hx'.1 (fun _ h => by subst h; exact List.mem_cons_self))
                have hres := hfq.pool_names sig' q' x'
                  (isSetOnly_mono hx'.1 (fun _ h => by subst h; exact hq'.1)) hq'.1 hx'.2
                simp only [List.length_cons, List.length_nil] at hpl
                exact And.intro hres.1 (And.intro (by omega) hres.2.2)
              | tail _ hqQ =>
                have hne : Not (p = q') := fun h => by subst h; exact hq'.2 hqQ
                simp only [f_name, hne, ite_false]
                have hpl := procsOf_length_le_of_isSetOnly (S := [p])
                  (isSetOnly_mono (hsigmaQ p hqQ).1 (fun _ h => by subst h; exact List.mem_cons_self))
                have hres := hfq.pool_names (sigmaOf p) p (nameOf p)
                  (isSetOnly_mono (hsigmaQ p hqQ).1 (fun _ h => by rw [h]; exact hQ_sub p hqQ))
                  (hQ_sub p hqQ) (hsigmaQ p hqQ).2
                simp only [List.length_cons, List.length_nil] at hpl
                exact And.intro hres.1 (And.intro (by omega) hres.2.2)
          have hpig := pigeonhole_nat_range_forbid (P := q' :: Q) (U := U) (B := U.length + 1 + c)
            f_name (List.nodup_cons.mpr (And.intro hq'.2 hQ_nd)) hfq.forbid_nodup
            (fun u hu =>
              And.intro (hfq.forbid_range u hu).1 (by have h := (hfq.forbid_range u hu).2; omega))
            (fun p hp => And.intro (hf_bound p hp).1 (hf_bound p hp).2.1)
            (fun p hp => (hf_bound p hp).2.2)
            (fun p1 p2 hp1 hp2 heq => Classical.byContradiction (fun hne =>
              hunique E p1 p2 (f_name p1) (f_name p2) hE_reach
                (hf_owns p1 hp1) (hf_owns p2 hp2) hne heq))
          simp only [List.length_cons, hQ_len] at hpig; omega

/-- Lemma 4.2 (`lemma:add-help`, quiet-configuration statement). -/
theorem lemma_4_2_quiet {n m c : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice)
    (hos : IsOneShot A) (hspec : IsRenamingSpec A n (fun k => k + c))
    (hsolo : IsSoloTerminatingGetName A)
    {D : Config n m State Val} (hD : Reachable A D) (hqui : IsQuiet A D)
    (hstart_len : c + 2 <= (startableProcs A D).length)
    (Q : List (Fin n)) (hQ_nd : Q.Nodup) (hQ_len : Q.length = c + 1)
    (hQ_idle : forall q, Membership.mem Q q -> IsIdle A D q)
    (sigmaOf : Fin n -> Schedule n Choice) (nameOf : Fin n -> Nat)
    (hsigmaQ : forall q, Membership.mem Q q ->
      IsProcOnly q (sigmaOf q) /\ OwnsName A (exec A D (sigmaOf q)) q (nameOf q)) :
    Exists fun q => Membership.mem Q q /\ Not (WritesOnlyIn A [] D (sigmaOf q)) := by
  cases forbidQuietState_of_quiet A hos hspec hD hqui with | intro _ hfq =>
    exact lemma_4_2_forbid A hspec.unique_names hsolo hfq hstart_len Q hQ_nd hQ_len
      (fun q hq => (mem_startableProcs A D q).mpr (hQ_idle q hq)) sigmaOf nameOf hsigmaQ

/-- Lemma 4.3 (`lemma:add-main`, unified forbidden-set form): amplifies a cover of `L` by `Q`
(containing `c + 1` silent processes `Q'`) to a cover of `r :: L` by `Q ++ P` using `c + 1`
idle processes `P` disjoint from `Q`. -/
theorem lemma_4_3_forbid {n m c : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice)
    (hos : IsOneShot A)
    (hunique : forall C p q x y, Reachable A C ->
      OwnsName A C p x -> OwnsName A C q y -> Not (p = q) -> Not (x = y))
    (hsolo : IsSoloTerminatingGetName A)
    {D0 : Config n m State Val} {P0 : List (Fin n)} {U : List Nat}
    (hfq : ForbidQuietState A D0 P0 U c)
    {rho : Schedule n Choice} (hrho_only : IsSetOnly (fun p => Membership.mem P0 p) rho)
    {Q Q' P : List (Fin n)} {L : List (Fin m)}
    (hQ_nd : Q.Nodup) (hQ_sub : forall p, Membership.mem Q p -> Membership.mem P0 p)
    (hQ'_nd : Q'.Nodup) (hQ'_len : Q'.length = c + 1)
    (hQ'_sub : forall p, Membership.mem Q' p -> Membership.mem Q p)
    (hQ'_sil : SilentProcs A (fun p => Membership.mem Q' p) D0 rho)
    (hP_nd : P.Nodup) (hP_len : P.length = c + 1)
    (hP_sub : forall p, Membership.mem P p -> Membership.mem P0 p)
    (hPQ_disj : forall p, Membership.mem P p -> Not (Membership.mem Q p))
    (hP_idle : forall p, Membership.mem P p -> IsIdle A (exec A D0 rho) p)
    (hpart_D : forall p, Membership.mem P0 p -> participates A (exec A D0 rho) p = true ->
      (Exists fun x => OwnsName A (exec A D0 rho) p x) \/ Membership.mem Q p)
    (hL_nd : L.Nodup) (_hL_pos : 1 <= L.length)
    (hcov : CoversSet A (exec A D0 rho) Q L) :
    Exists fun sigma_P => Exists fun r =>
      IsSetOnly (fun p => Membership.mem P p) sigma_P /\
      Not (Membership.mem L r) /\
      CoversSet A (exec A (exec A D0 rho) sigma_P) (Q ++ P) (r :: L) := by
  let D := exec A D0 rho
  have hD_reach := reachable_exec A hfq.reachable rho
  have hn_pos : 0 < n := by
    cases P with
    | nil => simp at hP_len
    | cons p _ => exact Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt
  cases choice_of_soloTerminating A hsolo hn_pos with | intro tau0 =>
    cases batchSoloCompleteGetName A hsolo hD_reach P hP_nd (fun p hp => Or.inl (hP_idle p hp)) with
    | intro hat_sig hhat =>
      by_cases hwL : WritesOnlyIn A L D hat_sig
      . exfalso
        let X0 := P0.filter (fun p => !decide (Membership.mem Q p) && participates A D p)
        have hX0_nd : X0.Nodup := hfq.pool_nodup.filter _
        have hX0_notQ : forall p, Membership.mem X0 p -> Not (Membership.mem Q p) := fun _ hp => by
          have hc := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hp).2).1
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc; exact hc
        have hX0_owns : forall p, Membership.mem X0 p -> Exists fun x => OwnsName A D p x :=
          fun p hp => by
            have hm := List.mem_filter.mp hp
            cases hpart_D p hm.1 (Bool.and_eq_true_iff.mp hm.2).2 with
            | inl ho => exact ho | inr hmQ => exact False.elim (hX0_notQ p hp hmQ)
        have hX0_notP : forall p, Membership.mem X0 p -> Not (Membership.mem P p) :=
          fun p hp hpP => by
            have hpart := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hp).2).2
            have hf := participates_false_of_isIdle (hP_idle p hpP)
            rw [hf] at hpart; cases hpart
        have hrho_sub : forall p, Membership.mem (procsOf rho) p ->
            Membership.mem X0 p \/ Membership.mem Q p := fun p hp => by
          have hpP0 : Membership.mem P0 p := by
            cases mem_procsOf.mp hp with | intro st hst => rw [<- hst.2]; exact hrho_only st hst.1
          have hpart := oneShot_participates_of_mem_procsOf A hos hfq.reachable rho
            (hfq.pool_idle p hpP0) hp
          by_cases hmQ : Membership.mem Q p
          . exact Or.inr hmQ
          . exact Or.inl (List.mem_filter.mpr (And.intro hpP0
              (Bool.and_eq_true_iff.mpr (And.intro (by simp [hmQ]) hpart))))
        let rho_noQ' := rho.filter (fun st => !decide (Membership.mem Q' st.1))
        have hind_P_end := indist_exec_of_setOnly A (filterSilentProcs_indist A Q' D0 rho hQ'_sil)
          (isSetOnly_mono hhat.1 (fun p hp hmQ' => hPQ_disj p hp (hQ'_sub p hmQ')))
        have hprocs_noQ'_P : (procsOf (rho_noQ' ++ hat_sig)).length <= X0.length + Q.length := by
          let Qrem := Q.filter (fun p => !decide (Membership.mem Q' p))
          have hle := nodup_subset_length_le (nodup_procsOf (rho_noQ' ++ hat_sig))
            (ys := X0 ++ Qrem ++ P) (fun p hp => by
              cases mem_procsOf.mp hp with | intro st hst =>
                cases List.mem_append.mp hst.1 with
                | inl hm1 =>
                  have hm1' := List.mem_filter.mp hm1
                  have hnotQ' : Not (Membership.mem Q' p) := by
                    have hc := hm1'.2; rw [hst.2] at hc
                    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc; exact hc
                  cases hrho_sub p (mem_procsOf.mpr (Exists.intro st (And.intro hm1'.1 hst.2))) with
                  | inl hX => exact List.mem_append_left _ (List.mem_append_left _ hX)
                  | inr hQm => exact List.mem_append_left _ (List.mem_append_right _
                      (List.mem_filter.mpr (And.intro hQm (by simp [hnotQ']))))
                | inr hm2 => exact List.mem_append_right _ (by rw [<- hst.2]; exact hhat.1 st hm2))
          rw [List.length_append, List.length_append] at hle
          have hQrem_def : Qrem.length =
              (Q.filter (fun p => !decide (Membership.mem Q' p))).length := rfl
          have hQrem_len := length_filter_not_mem_subset hQ_nd hQ'_nd hQ'_sub
          omega
        have hrho_noQ'_P0 : IsSetOnly (fun p => Membership.mem P0 p) (rho_noQ' ++ hat_sig) :=
          isSetOnly_append (fun st hst => hrho_only st (List.mem_filter.mp hst).1)
            (isSetOnly_mono hhat.1 hP_sub)
        cases extractExactCover A D hL_nd hcov with | intro Q'' hQ'' =>
          let D_P := exec A D hat_sig
          let pi := blockWriteSched Q'' tau0
          have hpeq_Q : forall q, Membership.mem Q q -> D.proc q = D_P.proc q := fun q hq =>
            (exec_proc_unaffected A D (q := q) (fun st hst heq =>
              hPQ_disj st.1 (hhat.1 st hst) (by rw [heq]; exact hq))).symm
          have hind_Q_pi : IndistTo (fun q => Membership.mem Q q) (exec A D pi) (exec A D_P pi) :=
            indistTo_mono (blockWrite_obliterate A tau0 hQ''.2 (fun q hq => hpeq_Q q (hQ''.1 q hq))
              (fun r hr => (exec_reg_outside_writesOnlyIn A hwL hr).symm)) hpeq_Q
          cases batchSoloCompleteGetName A hsolo (reachable_exec A hD_reach pi) Q hQ_nd
              (fun q _ => oneShot_all_ready A hos (reachable_exec A hD_reach pi) q) with
          | intro sigQ hsigQ =>
            have hpi_Q := isSetOnly_mono (blockWriteSched_setOnly Q'' tau0) hQ''.1
            have hprocs_Q : (procsOf (rho ++ (pi ++ sigQ))).length <= X0.length + Q.length := by
              have hle := nodup_subset_length_le (nodup_procsOf (rho ++ (pi ++ sigQ)))
                (ys := X0 ++ Q) (fun p hp => by
                  cases mem_procsOf.mp hp with | intro st hst =>
                    cases List.mem_append.mp hst.1 with
                    | inl hm1 =>
                      cases hrho_sub p (mem_procsOf.mpr (Exists.intro st (And.intro hm1 hst.2))) with
                      | inl hX => exact List.mem_append_left _ hX
                      | inr hQm => exact List.mem_append_right _ hQm
                    | inr hm2 =>
                      exact List.mem_append_right _
                        (by rw [<- hst.2]; exact (isSetOnly_append hpi_Q hsigQ.1) st hm2))
              rw [List.length_append] at hle; exact hle
            let E_final := exec A D_P (pi ++ sigQ)
            have hE_reach := reachable_exec A (reachable_exec A hD_reach hat_sig) (pi ++ sigQ)
            have hAll_nd : (X0 ++ Q ++ P).Nodup := List.nodup_append.mpr (And.intro
              (List.nodup_append.mpr (And.intro hX0_nd (And.intro hQ_nd
                (fun a ha b hb hab => by subst hab; exact hX0_notQ a ha hb))))
              (And.intro hP_nd (fun a ha b hb hab => by
                subst hab
                cases List.mem_append.mp ha with
                | inl hX => exact hX0_notP a hX hb
                | inr hQm => exact hPQ_disj a hb hQm)))
            have hall_owns : forall p, Membership.mem (X0 ++ Q ++ P) p ->
                Exists fun x => OwnsName A E_final p x /\
                  1 <= x /\ x <= U.length + (X0.length + Q.length) + c /\
                  Not (Membership.mem U x) := by
              intro p hp
              cases List.mem_append.mp hp with
              | inl hXQ =>
                cases List.mem_append.mp hXQ with
                | inl hX =>
                  cases hX0_owns p hX with | intro x hx =>
                    have hx_end : OwnsName A E_final p x := by
                      have h := oneShot_ownsName_persist A hos D (hat_sig ++ (pi ++ sigQ)) p x hx
                      simpa [E_final, D_P, exec_append] using h
                    have hrho_procs : (procsOf rho).length <= X0.length + Q.length := by
                      have hle := nodup_subset_length_le (nodup_procsOf rho) (ys := X0 ++ Q)
                        (fun r hr => by
                          cases hrho_sub r hr with
                          | inl h1 => exact List.mem_append_left _ h1
                          | inr h2 => exact List.mem_append_right _ h2)
                      rw [List.length_append] at hle; exact hle
                    have hres := hfq.pool_names rho p x hrho_only (List.mem_filter.mp hX).1 hx
                    exact Exists.intro x (And.intro hx_end (And.intro hres.1
                      (And.intro (by omega) hres.2.2)))
                | inr hQm =>
                  cases hsigQ.2 p hQm with | intro y hy =>
                    have hind_Q_end := indist_exec_of_setOnly A hind_Q_pi hsigQ.1
                    have hy_E : OwnsName A E_final p y := by
                      simp only [E_final, exec_append]
                      unfold OwnsName; rw [<- hind_Q_end.1 p hQm]; exact hy
                    have hres := hfq.pool_names (rho ++ (pi ++ sigQ)) p y
                      (isSetOnly_append hrho_only
                        (isSetOnly_mono (isSetOnly_append hpi_Q hsigQ.1) hQ_sub))
                      (hQ_sub p hQm) (by simpa [D, exec_append] using hy)
                    exact Exists.intro y (And.intro hy_E (And.intro hres.1
                      (And.intro (by omega) hres.2.2)))
              | inr hPm =>
                cases hhat.2 p hPm with | intro x hx =>
                  have hx_E := oneShot_ownsName_persist A hos D_P (pi ++ sigQ) p x hx
                  have hx_noQ' : OwnsName A (exec A D0 (rho_noQ' ++ hat_sig)) p x := by
                    rw [exec_append]; unfold OwnsName
                    rw [<- hind_P_end.1 p (fun h => hPQ_disj p hPm (hQ'_sub p h))]; exact hx
                  have hres := hfq.pool_names (rho_noQ' ++ hat_sig) p x hrho_noQ'_P0
                    (hP_sub p hPm) hx_noQ'
                  exact Exists.intro x (And.intro hx_E (And.intro hres.1
                    (And.intro (by omega) hres.2.2)))
            let nameOf : { p : Fin n // Membership.mem (X0 ++ Q ++ P) p } -> Nat :=
              fun p => Classical.choose (hall_owns p.1 p.2)
            have hns : forall p : { p : Fin n // Membership.mem (X0 ++ Q ++ P) p },
                OwnsName A E_final p.1 (nameOf p) /\ 1 <= nameOf p /\
                nameOf p <= U.length + (X0.length + Q.length) + c /\
                Not (Membership.mem U (nameOf p)) :=
              fun p => Classical.choose_spec (hall_owns p.1 p.2)
            have hpig := pigeonhole_nat_range_forbid (P := (X0 ++ Q ++ P).attach) (U := U)
              (B := U.length + (X0.length + Q.length) + c)
              nameOf (nodup_attach_of_nodup hAll_nd) hfq.forbid_nodup
              (fun u hu =>
                And.intro (hfq.forbid_range u hu).1 (by have h := (hfq.forbid_range u hu).2; omega))
              (fun p _ => And.intro (hns p).2.1 (hns p).2.2.1) (fun p _ => (hns p).2.2.2)
              (fun p1 p2 _ _ heq => Subtype.ext (Classical.byContradiction (fun hne =>
                hunique E_final p1.1 p2.1 (nameOf p1) (nameOf p2) hE_reach
                  (hns p1).1 (hns p2).1 hne heq)))
            simp only [List.length_attach, List.length_append, hP_len] at hpig; omega
      . cases firstWriteOutside A hwL with
        | mk pre st r hsub hmem _ hr hcov_st =>
          have hpre_P : IsSetOnly (fun p => Membership.mem P p) pre :=
            fun s hs => hhat.1 s (hsub s hs)
          refine Exists.intro pre (Exists.intro r (And.intro hpre_P (And.intro hr ?_)))
          intro reg hreg
          cases hreg with
          | head =>
            exact Exists.intro st.1 (And.intro (List.mem_append_right Q (hhat.1 st hmem)) hcov_st)
          | tail _ hregL =>
            cases hcov reg hregL with | intro q hq =>
              have hproc := exec_proc_unaffected A D (q := q) (fun s hs heq =>
                hPQ_disj s.1 (hpre_P s hs) (by rw [heq]; exact hq.1))
              exact Exists.intro q
                (And.intro (List.mem_append_left P hq.1) (by unfold Covers; rw [hproc]; exact hq.2))

/-- Lemma 4.3 (`lemma:add-main`, paper statement from `initCfg A`). -/
theorem lemma_4_3_reachable {n m c : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice)
    (hos : IsOneShot A) (hspec : IsRenamingSpec A n (fun k => k + c))
    (hsolo : IsSoloTerminatingGetName A) (rho : Schedule n Choice)
    {Q Q' P : List (Fin n)} {L : List (Fin m)}
    (hQ_nd : Q.Nodup) (hQ'_nd : Q'.Nodup) (hQ'_len : Q'.length = c + 1)
    (hQ'_sub : forall p, Membership.mem Q' p -> Membership.mem Q p)
    (hQ'_sil : SilentProcs A (fun p => Membership.mem Q' p) (initCfg A) rho)
    (hP_nd : P.Nodup) (hP_len : P.length = c + 1)
    (hPQ_disj : forall p, Membership.mem P p -> Not (Membership.mem Q p))
    (hP_idle : forall p, Membership.mem P p -> IsIdle A (exec A (initCfg A) rho) p)
    (hpart_D : forall p, participates A (exec A (initCfg A) rho) p = true ->
      (Exists fun x => OwnsName A (exec A (initCfg A) rho) p x) \/ Membership.mem Q p)
    (hL_nd : L.Nodup) (hL_pos : 1 <= L.length)
    (hcov : CoversSet A (exec A (initCfg A) rho) Q L) :
    Exists fun sigma_P => Exists fun r =>
      IsSetOnly (fun p => Membership.mem P p) sigma_P /\ Not (Membership.mem L r) /\
      CoversSet A (exec A (exec A (initCfg A) rho) sigma_P) (Q ++ P) (r :: L) :=
  lemma_4_3_forbid A hos hspec.unique_names hsolo (forbidQuietState_of_init A hos hspec)
    (fun _ _ => List.mem_finRange _) hQ_nd (fun p _ => List.mem_finRange p)
    hQ'_nd hQ'_len hQ'_sub hQ'_sil hP_nd hP_len (fun p _ => List.mem_finRange p)
    hPQ_disj hP_idle (fun p _ hp => hpart_D p hp) hL_nd hL_pos hcov

/-- Lemma 4.4 (`cor:one-shot`, forbidden-set generalization): iterates Lemma 4.3 to reach a
configuration covering at least `L.length + (Pidle.length - c) / (c + 1)` distinct registers. -/
theorem lemma_4_4_forbid {n m c : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice)
    (hos : IsOneShot A)
    (hunique : forall C p q x y, Reachable A C ->
      OwnsName A C p x -> OwnsName A C q y -> Not (p = q) -> Not (x = y))
    (hsolo : IsSoloTerminatingGetName A)
    {D0 : Config n m State Val} {P0 : List (Fin n)} {U : List Nat}
    (hfq : ForbidQuietState A D0 P0 U c)
    {rho : Schedule n Choice} (hrho_only : IsSetOnly (fun p => Membership.mem P0 p) rho)
    {Pcov Pidle : List (Fin n)} {L : List (Fin m)}
    (hPcov_sub : forall p, Membership.mem Pcov p -> Membership.mem P0 p)
    (hex : ExactCover A (exec A D0 rho) Pcov L) (hL_pos : 1 <= L.length)
    (q : Fin n) (hq_mem : Membership.mem Pcov q)
    (hq_sil : SilentProcs A (fun r => r = q) D0 rho)
    (hpart_D : forall p, Membership.mem P0 p -> participates A (exec A D0 rho) p = true ->
      (Exists fun x => OwnsName A (exec A D0 rho) p x) \/ Membership.mem Pcov p)
    (hPidle_nd : Pidle.Nodup) (hPidle_sub : forall p, Membership.mem Pidle p -> Membership.mem P0 p)
    (hPidle_disj : forall p, Membership.mem Pidle p -> Not (Membership.mem Pcov p))
    (hPidle_idle : forall p, Membership.mem Pidle p -> IsIdle A (exec A D0 rho) p)
    (hc_le : c <= Pidle.length) :
    CoverLowerBoundWitness A (exec A D0 rho) Pidle (L.length + (Pidle.length - c) / (c + 1)) := by
  let Q0 := Pidle.take c
  let R0 := Pidle.drop c
  have htake := take_nodup_length (k := c) hPidle_nd hc_le
  have hsplit : Pidle = Q0 ++ R0 := (List.take_append_drop c Pidle).symm
  have hR0_nd : R0.Nodup := by
    have h := hPidle_nd; rw [hsplit] at h; exact (List.nodup_append.mp h).2.1
  have hQ0R0_disj : forall p, Membership.mem R0 p -> Not (Membership.mem Q0 p) := fun p hpR hpQ => by
    have h := hPidle_nd; rw [hsplit] at h; exact (List.nodup_append.mp h).2.2 p hpQ p hpR rfl
  let Qinit := Q0 ++ Pcov
  have hQinit_nd : Qinit.Nodup := List.nodup_append.mpr
    (And.intro htake.1 (And.intro hex.1
      (fun a ha b hb hab => by subst hab; exact hPidle_disj a (htake.2.2 a ha) hb)))
  let Q' := q :: Q0
  have hQ'_nd : Q'.Nodup :=
    List.nodup_cons.mpr (And.intro (fun h => hPidle_disj q (htake.2.2 q h) hq_mem) htake.1)
  have hQ'_len : Q'.length = c + 1 := by simp [Q', Q0, htake.2.1]
  have hQ'_sil : SilentProcs A (fun p => Membership.mem Q' p) D0 rho := by
    have hgen : forall (C : Config n m State Val) (s : Schedule n Choice),
        SilentProcs A (fun r => r = q) C s ->
        (forall st, Membership.mem s st -> Not (Membership.mem Q0 st.1)) ->
        SilentProcs A (fun r => Membership.mem Q' r) C s := by
      intro C s
      induction s generalizing C with
      | nil => intro _ _; trivial
      | cons st _ ih =>
        intro hs hnoQ0
        refine And.intro (fun hmem r hwr => ?_)
          (ih (stepCfg A C st) hs.2 (fun s' hs' => hnoQ0 s' (List.mem_cons_of_mem st hs')))
        dsimp only [Q'] at hmem
        cases hmem with
        | head => exact hs.1 rfl r hwr
        | tail _ hQ0m => exact hnoQ0 st List.mem_cons_self hQ0m
    apply hgen D0 rho hq_sil
    intro st hst hQ0m
    have hst_Pidle := htake.2.2 st.1 hQ0m
    have hpart := oneShot_participates_of_mem_procsOf A hos hfq.reachable rho
      (hfq.pool_idle st.1 (hPidle_sub st.1 hst_Pidle))
      (mem_procsOf.mpr (Exists.intro st (And.intro hst rfl)))
    have hf := participates_false_of_isIdle (hPidle_idle st.1 hst_Pidle)
    rw [hf] at hpart; cases hpart
  suffices hiter : forall (k : Nat) (R Qcur : List (Fin n)) (Lcur : List (Fin m))
      (rho_cur : Schedule n Choice),
      k * (c + 1) <= R.length -> IsSetOnly (fun p => Membership.mem P0 p) rho_cur ->
      Qcur.Nodup -> (forall p, Membership.mem Qcur p -> Membership.mem P0 p) ->
      (forall p, Membership.mem Q' p -> Membership.mem Qcur p) ->
      SilentProcs A (fun p => Membership.mem Q' p) D0 rho_cur ->
      R.Nodup -> (forall p, Membership.mem R p -> Membership.mem Pidle p) ->
      (forall p, Membership.mem R p -> Not (Membership.mem Qcur p)) ->
      (forall p, Membership.mem R p -> IsIdle A (exec A D0 rho_cur) p) ->
      (forall p, Membership.mem P0 p -> participates A (exec A D0 rho_cur) p = true ->
        (Exists fun x => OwnsName A (exec A D0 rho_cur) p x) \/ Membership.mem Qcur p) ->
      Lcur.Nodup -> 1 <= Lcur.length -> CoversSet A (exec A D0 rho_cur) Qcur Lcur ->
      CoverLowerBoundWitness A (exec A D0 rho_cur) R (Lcur.length + k) by
    have hk_le : ((Pidle.length - c) / (c + 1)) * (c + 1) <= R0.length := by
      have hl : R0.length = Pidle.length - c := List.length_drop
      rw [hl, Nat.mul_comm]; exact Nat.mul_div_le (Pidle.length - c) (c + 1)
    cases hiter ((Pidle.length - c) / (c + 1)) R0 Qinit L rho hk_le hrho_only hQinit_nd
      (fun p hp => by
        cases List.mem_append.mp hp with
        | inl h1 => exact hPidle_sub p (htake.2.2 p h1)
        | inr h2 => exact hPcov_sub p h2)
      (fun p hp => by
        dsimp only [Q'] at hp
        cases hp with
        | head => exact List.mem_append_right Q0 hq_mem
        | tail _ h => exact List.mem_append_left Pcov h)
      hQ'_sil hR0_nd (fun p hp => by rw [hsplit]; exact List.mem_append_right Q0 hp)
      (fun p hp hm => by
        cases List.mem_append.mp hm with
        | inl h1 => exact hQ0R0_disj p hp h1
        | inr h2 => exact hPidle_disj p (by rw [hsplit]; exact List.mem_append_right Q0 hp) h2)
      (fun p hp => hPidle_idle p (by rw [hsplit]; exact List.mem_append_right Q0 hp))
      (fun p hpP0 hpart => by
        cases hpart_D p hpP0 hpart with
        | inl ho => exact Or.inl ho
        | inr hm => exact Or.inr (List.mem_append_right Q0 hm))
      hex.2.1 hL_pos
      (fun r hr => by
        cases hex.2.2.2 r hr with
        | intro p hp => exact Exists.intro p (And.intro (List.mem_append_right Q0 hp.1) hp.2)) with
    | mk sig Qfin Lfin hso hnd hlen hcov =>
      exact CoverLowerBoundWitness.mk sig Qfin Lfin
        (isSetOnly_mono hso (fun p hp => by rw [hsplit]; exact List.mem_append_right Q0 hp))
        hnd hlen hcov
  intro k
  induction k with
  | zero =>
    intro R Qcur Lcur _ _ _ _ _ _ _ _ _ _ _ _ hLnd _ hcov
    exact CoverLowerBoundWitness.mk [] Qcur Lcur (isSetOnly_nil _) hLnd (Nat.le_refl _) hcov
  | succ k' ih =>
    intro R Qcur Lcur rho_cur hk_le hrho_c hQ_nd hQ_sub hQ'_s hQ'_silc hR_nd hR_Pidle hRQ_disj
      hR_idle hpart_c hLnd hLpos hcov_c
    have hc1_le : c + 1 <= R.length := by
      have h1 : 1 * (c + 1) <= (k' + 1) * (c + 1) := Nat.mul_le_mul_right (c + 1) (by omega)
      omega
    let Pbatch := R.take (c + 1)
    let Rrest := R.drop (c + 1)
    have htb := take_nodup_length (k := c + 1) hR_nd hc1_le
    have hR_sp : R = Pbatch ++ Rrest := (List.take_append_drop (c + 1) R).symm
    have hRrest_nd : Rrest.Nodup := by
      have h := hR_nd; rw [hR_sp] at h; exact (List.nodup_append.mp h).2.1
    have hPR_disj : forall p, Membership.mem Rrest p -> Not (Membership.mem Pbatch p) :=
      fun p hpR hpB => by
        have h := hR_nd; rw [hR_sp] at h; exact (List.nodup_append.mp h).2.2 p hpB p hpR rfl
    cases lemma_4_3_forbid A hos hunique hsolo hfq hrho_c hQ_nd hQ_sub hQ'_nd hQ'_len hQ'_s hQ'_silc
        htb.1 htb.2.1 (fun p hp => hPidle_sub p (hR_Pidle p (htb.2.2 p hp)))
        (fun p hp => hRQ_disj p (htb.2.2 p hp)) (fun p hp => hR_idle p (htb.2.2 p hp))
        hpart_c hLnd hLpos hcov_c with
    | intro sigP hstep1 =>
      cases hstep1 with | intro r_new hstep2 =>
        have hQnext_nd : (Qcur ++ Pbatch).Nodup := List.nodup_append.mpr
          (And.intro hQ_nd (And.intro htb.1
            (fun a ha b hb hab => by subst hab; exact hRQ_disj a (htb.2.2 a hb) ha)))
        have hRrest_len : k' * (c + 1) <= Rrest.length := by
          have hl : Rrest.length = R.length - (c + 1) := List.length_drop
          have hmul : (k' + 1) * (c + 1) = k' * (c + 1) + (c + 1) := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        cases ih Rrest (Qcur ++ Pbatch) (r_new :: Lcur) (rho_cur ++ sigP) hRrest_len
          (isSetOnly_append hrho_c
            (isSetOnly_mono hstep2.1 (fun p hp => hPidle_sub p (hR_Pidle p (htb.2.2 p hp)))))
          hQnext_nd
          (fun p hp => by
            cases List.mem_append.mp hp with
            | inl h1 => exact hQ_sub p h1
            | inr h2 => exact hPidle_sub p (hR_Pidle p (htb.2.2 p h2)))
          (fun p hp => List.mem_append_left Pbatch (hQ'_s p hp))
          (silentProcs_append A hQ'_silc (silentProcs_of_disjoint A _ (fun st hst hQ'm =>
            hRQ_disj st.1 (htb.2.2 st.1 (hstep2.1 st hst)) (hQ'_s st.1 hQ'm))))
          hRrest_nd (fun p hp => hR_Pidle p (by rw [hR_sp]; exact List.mem_append_right Pbatch hp))
          (fun p hp hm => by
            cases List.mem_append.mp hm with
            | inl h1 =>
              exact hRQ_disj p (by rw [hR_sp]; exact List.mem_append_right Pbatch hp) h1
            | inr h2 => exact hPR_disj p hp h2)
          (fun p hp => by
            rw [exec_append]
            have hproc := exec_proc_unaffected A (exec A D0 rho_cur) (q := p) (fun st hst heq =>
              hPR_disj p hp (by rw [<- heq]; exact hstep2.1 st hst))
            unfold IsIdle; rw [hproc]
            exact hR_idle p (by rw [hR_sp]; exact List.mem_append_right Pbatch hp))
          (fun p hpP0 hpart => by
            by_cases hmP : Membership.mem Pbatch p
            . exact Or.inr (List.mem_append_right Qcur hmP)
            . have hproc := exec_proc_unaffected A (exec A D0 rho_cur) (q := p) (fun st hst heq =>
                hmP (by rw [<- heq]; exact hstep2.1 st hst))
              rw [exec_append] at hpart; simp only [participates, hproc] at hpart
              cases hpart_c p hpP0 hpart with
              | inl ho => cases ho with | intro x hx =>
                  exact Or.inl (Exists.intro x
                    (by rw [exec_append]; unfold OwnsName; rw [hproc]; exact hx))
              | inr hmQ => exact Or.inr (List.mem_append_left Pbatch hmQ))
          (List.nodup_cons.mpr (And.intro hstep2.2.1 hLnd)) (by simp)
          (by rw [exec_append]; exact hstep2.2.2) with
        | mk sigR Qfin Lfin hso hnd hlen hcov =>
          refine CoverLowerBoundWitness.mk (sigP ++ sigR) Qfin Lfin
            (isSetOnly_append (isSetOnly_mono hstep2.1 (fun p hp => htb.2.2 p hp))
              (isSetOnly_mono hso (fun p hp => by rw [hR_sp]; exact List.mem_append_right Pbatch hp)))
            hnd (by simp only [List.length_cons] at hlen; omega) ?_
          rw [exec_append]; rw [exec_append] at hcov; exact hcov

/-- Lemma 4.4 (`cor:one-shot`, paper statement from `initCfg A`). -/
theorem lemma_4_4_reachable {n m c : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice)
    (hos : IsOneShot A) (hspec : IsRenamingSpec A n (fun k => k + c))
    (hsolo : IsSoloTerminatingGetName A) (rho : Schedule n Choice)
    {Pcov Pidle : List (Fin n)} {L : List (Fin m)}
    (hex : ExactCover A (exec A (initCfg A) rho) Pcov L) (hL_pos : 1 <= L.length)
    (q : Fin n) (hq_mem : Membership.mem Pcov q)
    (hq_sil : SilentProcs A (fun r => r = q) (initCfg A) rho)
    (hpart_D : forall p, participates A (exec A (initCfg A) rho) p = true ->
      (Exists fun x => OwnsName A (exec A (initCfg A) rho) p x) \/ Membership.mem Pcov p)
    (hPidle_nd : Pidle.Nodup)
    (hPidle_disj : forall p, Membership.mem Pidle p -> Not (Membership.mem Pcov p))
    (hPidle_idle : forall p, Membership.mem Pidle p -> IsIdle A (exec A (initCfg A) rho) p)
    (hc_le : c <= Pidle.length) :
    CoverLowerBoundWitness A (exec A (initCfg A) rho) Pidle
      (L.length + (Pidle.length - c) / (c + 1)) :=
  lemma_4_4_forbid A hos hspec.unique_names hsolo (forbidQuietState_of_init A hos hspec)
    (fun _ _ => List.mem_finRange _) (fun p _ => List.mem_finRange p)
    hex hL_pos q hq_mem hq_sil (fun p _ hp => hpart_D p hp)
    hPidle_nd (fun p _ => List.mem_finRange p) hPidle_disj hPidle_idle hc_le

/-- Lemma 4.5 (`lemma:tight`, forbidden-set generalization): under `ForbidQuietState A D P' U 0`
with `P'.length >= 2`, some `P'`-only schedule reaches a configuration covering `P'.length`
distinct registers. -/
theorem lemma_4_5_forbid {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice)
    (hos : IsOneShot A)
    (hunique : forall C p q x y, Reachable A C ->
      OwnsName A C p x -> OwnsName A C q y -> Not (p = q) -> Not (x = y))
    (hsolo : IsSoloTerminatingGetName A)
    {D : Config n m State Val} {P' : List (Fin n)} {U : List Nat}
    (hfq : ForbidQuietState A D P' U 0) (hP'_len : 2 <= P'.length) :
    CoverLowerBoundWitness A D P' P'.length := by
  cases hP'_eq : P' with
  | nil => rw [hP'_eq] at hP'_len; simp at hP'_len
  | cons q rest =>
    rw [hP'_eq] at hfq hP'_len
    cases hsolo D q hfq.reachable (Or.inl (hfq.pool_idle q List.mem_cons_self)) with
    | intro sq hsq =>
      cases hsq with | intro xq hxq =>
        have hq_writes : Not (WritesOnlyIn A [] D sq) := by
          cases lemma_4_2_forbid A hunique hsolo hfq hP'_len [q] (nodup_singleton q) rfl
              (fun _ hp => by cases hp with | head => exact List.mem_cons_self | tail _ h => cases h)
              (fun _ => sq) (fun _ => xq)
              (fun _ hp => by cases hp with | head => exact hxq | tail _ h => cases h) with
          | intro _ hp => cases hp.1 with | head => exact hp.2 | tail _ h => cases h
        cases firstWriteOutside A hq_writes with
        | mk pre st r0 hsub hmem hpre_w _ hcov_st =>
          have hpre_q : IsProcOnly q pre := fun s hs => hxq.1 s (hsub s hs)
          have hst_q : st.1 = q := hxq.1 st hmem
          rw [hst_q] at hcov_st
          have hpc := List.nodup_cons.mp hfq.pool_nodup
          have hex0 : ExactCover A (exec A D pre) [q] [r0] :=
            And.intro (nodup_singleton q) (And.intro (nodup_singleton r0) (And.intro rfl
              (fun _ hr => by
                cases hr with
                | head => exact Exists.intro q (And.intro List.mem_cons_self hcov_st)
                | tail _ h => cases h)))
          cases lemma_4_4_forbid A hos hunique hsolo hfq
            (isSetOnly_mono hpre_q (fun _ h => by subst h; exact List.mem_cons_self))
            (fun _ hp => by cases hp with | head => exact List.mem_cons_self | tail _ h => cases h)
            hex0 (Nat.le_refl 1) q List.mem_cons_self (silentProcs_of_noWrite A _ hpre_w)
            (fun p hp hpart => by
              by_cases hpq : p = q
              . subst hpq; exact Or.inr List.mem_cons_self
              . exfalso
                have hproc := exec_proc_unaffected A D (q := p)
                  (fun s hs heq => hpq (heq.symm.trans (hpre_q s hs)))
                have hf := participates_false_of_isIdle (hfq.pool_idle p hp)
                unfold participates at hpart hf; rw [hproc] at hpart; rw [hf] at hpart; cases hpart)
            hpc.2 (fun _ hp => List.mem_cons_of_mem q hp)
            (fun _ hp hm => by cases hm with | head => exact hpc.1 hp | tail _ h => cases h)
            (fun p hp => by
              have hne : Not (p = q) := fun h => by subst h; exact hpc.1 hp
              have hproc := exec_proc_unaffected A D (q := p)
                (fun s hs heq => hne (heq.symm.trans (hpre_q s hs)))
              unfold IsIdle; rw [hproc]; exact hfq.pool_idle p (List.mem_cons_of_mem q hp))
            (Nat.zero_le _) with
          | mk sigR Qfin Lfin hso hnd hlen hcov =>
            refine CoverLowerBoundWitness.mk (pre ++ sigR) Qfin Lfin
              (isSetOnly_append
                (isSetOnly_mono hpre_q (fun _ h => by subst h; exact List.mem_cons_self))
                (isSetOnly_mono hso (fun _ h => List.mem_cons_of_mem q h)))
              hnd ?_ (by rw [exec_append]; exact hcov)
            simp only [List.length_cons, List.length_nil, Nat.sub_zero, Nat.zero_add,
              Nat.div_one] at hlen |-
            omega

/-- Lemma 4.5 (`lemma:tight`, quiet-configuration statement). -/
theorem lemma_4_5_tight_quiet {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice)
    (hos : IsOneShot A) (hspec : IsRenamingSpec A n (fun k => k))
    (hsolo : IsSoloTerminatingGetName A)
    {D : Config n m State Val} (hD : Reachable A D) (hqui : IsQuiet A D)
    (hstart_len : 2 <= (startableProcs A D).length) :
    (startableProcs A D).length <= m := by
  have hspec0 : IsRenamingSpec A n (fun k => k + 0) := by simpa [Nat.add_zero] using hspec
  cases forbidQuietState_of_quiet A hos hspec0 hD hqui with | intro _ hfq =>
    cases lemma_4_5_forbid A hos hspec0.unique_names hsolo hfq hstart_len with
    | mk _ _ _ _ hnd hlen hcov => exact Nat.le_trans hlen (coversSet_card_le_m hcov hnd)

/-! ## Section 3: Inductive One-Shot Lower Bound and Sharpness (Lemma 4.6, Theorem 4.7, Corollary 4.1) -/

/-- Pure-`Nat` arithmetic helper for Lemma 4.6, Case A (`n' - l < 2 * c`): the Lemma 4.4 bound
alone already meets `(2 * (n' - c)) / (c + 2)`. -/
theorem lemma_4_6_arith_caseA {c n' l : Nat}
    (hc : 1 <= c) (hn' : 2 * c + 2 <= n') (hl : n' - l < 2 * c) :
    (2 * (n' - c)) / (c + 2) <= (l - 1) + (n' - l + 1 - c) / (c + 1) := by
  have hmul : 2 * (n' - c) <= (n' - 2 * c) * (c + 2) := by
    have hstep1 := Nat.mul_add (n' - 2 * c) c 2
    have hstep2 : 2 * c <= (n' - 2 * c) * c := Nat.mul_le_mul_right c (by omega)
    omega
  have hdiv : (2 * (n' - c)) / (c + 2) <= n' - 2 * c :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm (c + 2) (n' - 2 * c)]; exact hmul)
  have hl1 : n' - 2 * c <= l - 1 := by omega
  exact Nat.le_trans hdiv (Nat.le_trans hl1 (Nat.le_add_right _ _))

/-- Pure-`Nat` arithmetic helper for Lemma 4.6, Case B (`n' - l >= 2 * c`): eliminates `l` via
`2 * (b1 + 1) + c * (b2 + 1)` to prove `(2 * (n' - c)) / (c + 2) <= b1 \/ <= b2`. -/
theorem lemma_4_6_arith_caseB {c n' l : Nat}
    (hc : 1 <= c) (hn' : 2 * c + 2 <= n') (hl2 : 2 <= l) (hrem : 2 * c <= n' - l) :
    let b1 := (l - 1) + (n' - l + 1 - c) / (c + 1)
    let b2 := (2 * (n' - l - c + 1)) / (c + 1)
    (2 * (n' - c)) / (c + 2) <= b1 \/ (2 * (n' - c)) / (c + 2) <= b2 := by
  intro b1 b2
  let T := (2 * (n' - c)) / (c + 2)
  by_cases h1 : T <= b1
  . exact Or.inl h1
  . by_cases h2 : T <= b2
    . exact Or.inr h2
    . exfalso
      have hb1_lt : b1 + 1 <= T := by omega
      have hb2_lt : b2 + 1 <= T := by omega
      have hlin_ub : 2 * (b1 + 1) + c * (b2 + 1) <= (c + 2) * T := by
        have hm1 := Nat.mul_le_mul_left 2 hb1_lt
        have hm2 := Nat.mul_le_mul_left c hb2_lt
        have hs := Nat.add_mul c 2 T; omega
      have hub : (c + 1) * (2 * (b1 + 1) + c * (b2 + 1)) <= (c + 1) * (2 * (n' - c)) :=
        Nat.mul_le_mul_left (c + 1) (Nat.le_trans hlin_ub (Nat.mul_div_le (2 * (n' - c)) (c + 2)))
      have hdiv1 : n' - l + 1 - c < ((n' - l + 1 - c) / (c + 1) + 1) * (c + 1) := by
        have h := Nat.lt_div_mul_add (a := n' - l + 1 - c) (b := c + 1) (by omega)
        rw [Nat.add_mul, Nat.one_mul]; exact h
      have hlb1 : c * l + n' + 1 <= (c + 1) * (b1 + 1) + 2 * c := by
        have hmul_b1 : (c + 1) * (b1 + 1) =
            (c + 1) * (l - 1) + (c + 1) * ((n' - l + 1 - c) / (c + 1) + 1) := by
          have hb1_eq : b1 + 1 = (l - 1) + ((n' - l + 1 - c) / (c + 1) + 1) := by omega
          rw [hb1_eq, Nat.mul_add]
        have hcomm1 : (c + 1) * ((n' - l + 1 - c) / (c + 1) + 1) =
            ((n' - l + 1 - c) / (c + 1) + 1) * (c + 1) := Nat.mul_comm _ _
        have hmul_l : (c + 1) * (l - 1) + (c + 1) = c * l + l := by
          have hl_eq : (l - 1) + 1 = l := by omega
          have h1' : (c + 1) * (l - 1) + (c + 1) = (c + 1) * l := by
            have ha := Nat.mul_add (c + 1) (l - 1) 1
            rw [Nat.mul_one, hl_eq] at ha
            exact ha.symm
          rw [h1', Nat.add_mul, Nat.one_mul]
        omega
      have hdiv2 : 2 * (n' - l - c + 1) < (b2 + 1) * (c + 1) := by
        have h := Nat.lt_div_mul_add (a := 2 * (n' - l - c + 1)) (b := c + 1) (by omega)
        rw [Nat.add_mul, Nat.one_mul]; exact h
      have hlb2 : 2 * (n' - l - c + 1) + 1 <= (c + 1) * (b2 + 1) := by
        rw [Nat.mul_comm (c + 1) (b2 + 1)]; omega
      have hcomb1 := Nat.mul_le_mul_left 2 hlb1
      have hcomb2 := Nat.mul_le_mul_left c hlb2
      have hleft_eq : (c + 1) * (2 * (b1 + 1) + c * (b2 + 1)) =
          2 * ((c + 1) * (b1 + 1)) + c * ((c + 1) * (b2 + 1)) := by
        have h1' : (c + 1) * (2 * (b1 + 1)) = 2 * ((c + 1) * (b1 + 1)) := by
          rw [<- Nat.mul_assoc, Nat.mul_comm (c + 1) 2, Nat.mul_assoc]
        have h2' : (c + 1) * (c * (b2 + 1)) = c * ((c + 1) * (b2 + 1)) := by
          rw [<- Nat.mul_assoc, Nat.mul_comm (c + 1) c, Nat.mul_assoc]
        rw [Nat.mul_add, h1', h2']
      have h_rhs_cancel : 2 * (c * l) + c * (2 * (n' - l - c + 1)) = c * (2 * (n' - c + 1)) := by
        have h1' : 2 * (c * l) = c * (2 * l) := by
          rw [<- Nat.mul_assoc, Nat.mul_comm 2 c, Nat.mul_assoc]
        rw [h1', <- Nat.mul_add]; congr 1; omega
      have hexp1 : 2 * (c * l + n' + 1) = 2 * (c * l) + 2 * n' + 2 := by
        rw [Nat.mul_add, Nat.mul_add]
      have hexp2 : c * (2 * (n' - l - c + 1) + 1) = c * (2 * (n' - l - c + 1)) + c := by
        rw [Nat.mul_add, Nat.mul_one]
      have hexp_ub : (c + 1) * (2 * (n' - c)) = c * (2 * (n' - c)) + 2 * (n' - c) := by
        rw [Nat.add_mul, Nat.one_mul]
      have hexp_c1 : c * (2 * (n' - c + 1)) = c * (2 * (n' - c)) + 2 * c := by
        have hsub : 2 * (n' - c + 1) = 2 * (n' - c) + 2 := by omega
        rw [hsub, Nat.mul_add, Nat.mul_comm c 2]
      rw [Nat.mul_add] at hcomb1
      omega

/-- Helper constructing the reduced `c'` `ForbidQuietState` after obliterating `p`'s trace with a
block-write by `Pcov = q :: Ptail` in Lemma 4.6. -/
theorem lemma_4_6_reduce_forbidState {n m c' : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice)
    (hos : IsOneShot A)
    (hunique : forall C p q x y, Reachable A C ->
      OwnsName A C p x -> OwnsName A C q y -> Not (p = q) -> Not (x = y))
    (hsolo : IsSoloTerminatingGetName A)
    {D : Config n m State Val} {P' Ptail P'' : List (Fin n)} {U : List Nat}
    {L : List (Fin m)} {q p : Fin n} {delta1 deltaTail gamma : Schedule n Choice}
    {x : Nat} (tau0 : Choice)
    (hfq : ForbidQuietState A D P' U (c' + 1))
    (hd1_only : IsProcOnly q delta1) (hd1_nw : WritesOnlyIn A [] D delta1)
    (htail_only : IsSetOnly (fun z => Membership.mem Ptail z) deltaTail)
    (hPsub : forall z, Membership.mem (q :: Ptail) z -> Membership.mem P' z)
    (hex : ExactCover A (exec A D (delta1 ++ deltaTail)) (q :: Ptail) L)
    (hp_P' : Membership.mem P' p) (hp_notP : Not (Membership.mem (q :: Ptail) p))
    (hgam_only : IsProcOnly p gamma)
    (hgam_wL : WritesOnlyIn A L (exec A D (delta1 ++ deltaTail)) gamma)
    (hx_own : OwnsName A (exec A (exec A D (delta1 ++ deltaTail)) gamma) p x)
    (hP''_nd : P''.Nodup) (hP''_sub : forall z, Membership.mem P'' z -> Membership.mem P' z)
    (hP''_notP : forall z, Membership.mem P'' z -> Not (Membership.mem (q :: Ptail) z))
    (hP''_notp : forall z, Membership.mem P'' z -> Not (z = p)) :
    Exists fun rho_nop => Exists fun U1 =>
      IsSetOnly (fun z => Membership.mem P' z) rho_nop /\
      ForbidQuietState A (exec A D rho_nop) P'' U1 c' := by
  let Pcov := q :: Ptail
  let rho_cur := delta1 ++ deltaTail
  let Ccur := exec A D rho_cur
  let pi := blockWriteSched Pcov tau0
  let Cpost := exec A Ccur gamma
  have hPnd := hex.1
  have hp_ne_q : Not (p = q) := fun h => hp_notP (by subst h; exact List.mem_cons_self)
  have hrho_Pcov : IsSetOnly (fun z => Membership.mem Pcov z) rho_cur :=
    isSetOnly_append (isSetOnly_mono hd1_only (fun _ h => by subst h; exact List.mem_cons_self))
      (isSetOnly_mono htail_only (fun _ h => List.mem_cons_of_mem q h))
  have hCcur_reach := reachable_exec A hfq.reachable rho_cur
  have hind_pi := blockWrite_erase_proc A tau0 hex hp_notP hgam_only hgam_wL
  cases batchSoloCompleteGetName A hsolo (reachable_exec A hCcur_reach pi) Pcov hPnd
      (fun z _ => oneShot_all_ready A hos (reachable_exec A hCcur_reach pi) z) with
  | intro sigCov hsigCov =>
    let rho_nop := rho_cur ++ (pi ++ sigCov)
    let D_no_p := exec A D rho_nop
    let D_with_p := exec A (exec A Cpost pi) sigCov
    have hD_no_p_eq : D_no_p = exec A (exec A Ccur pi) sigCov := by
      simp only [D_no_p, rho_nop, Ccur, exec_append]
    have hind_D : IndistTo (fun z => Not (z = p)) D_no_p D_with_p := by
      rw [hD_no_p_eq]
      exact indist_exec_of_setOnly A hind_pi
        (isSetOnly_mono hsigCov.1 (fun z hz hzp => hp_notP (by rw [<- hzp]; exact hz)))
    have hrho_nop_Pcov : IsSetOnly (fun z => Membership.mem Pcov z) rho_nop :=
      isSetOnly_append hrho_Pcov (isSetOnly_append (blockWriteSched_setOnly Pcov tau0) hsigCov.1)
    have hrho_nop_P' : IsSetOnly (fun z => Membership.mem P' z) rho_nop :=
      isSetOnly_mono hrho_nop_Pcov hPsub
    have hD_with_p_reach :=
      reachable_exec A (reachable_exec A (reachable_exec A hCcur_reach gamma) pi) sigCov
    have hp_owns_with : OwnsName A D_with_p p x := by
      have h := oneShot_ownsName_persist A hos Cpost (pi ++ sigCov) p x hx_own
      simpa [D_with_p, exec_append] using h
    let nameCov : { z : Fin n // Membership.mem Pcov z } -> Nat :=
      fun z => Classical.choose (hsigCov.2 z.1 z.2)
    have hnameCov_no_p : forall z : { z : Fin n // Membership.mem Pcov z },
        OwnsName A D_no_p z.1 (nameCov z) :=
      fun z => by rw [hD_no_p_eq]; exact Classical.choose_spec (hsigCov.2 z.1 z.2)
    have hnameCov_with_p : forall z : { z : Fin n // Membership.mem Pcov z },
        OwnsName A D_with_p z.1 (nameCov z) := fun z => by
      have hzp : Not (z.1 = p) := fun h => hp_notP (by rw [<- h]; exact z.2)
      unfold OwnsName; rw [<- hind_D.1 z.1 hzp]; exact hnameCov_no_p z
    let covNames := Pcov.attach.map nameCov
    let U1 := U ++ (x :: covNames)
    have hU1_len : U1.length = U.length + (Pcov.length + 1) := by
      simp only [U1, covNames, List.length_append, List.length_cons, List.length_map,
        List.length_attach]
    have hx_bound : 1 <= x /\ x <= U1.length + c' /\ Not (Membership.mem U x) := by
      have hdt_gam_notq : IsSetOnly (fun z => Not (z = q)) (deltaTail ++ gamma) :=
        isSetOnly_append
          (fun st hst heq => (List.nodup_cons.mp hPnd).1 (by rw [<- heq]; exact htail_only st hst))
          (fun st hst heq => hp_ne_q ((hgam_only st hst).symm.trans heq))
      have hind_Cpost := indist_exec_of_setOnly A (noWrite_indist A hd1_only hd1_nw) hdt_gam_notq
      have hx_noq : OwnsName A (exec A D (deltaTail ++ gamma)) p x := by
        unfold OwnsName
        have h1 : (exec A (exec A D delta1) (deltaTail ++ gamma)).proc p = Cpost.proc p := by
          simp only [Cpost, Ccur, rho_cur, exec_append]
        rw [<- hind_Cpost.1 p hp_ne_q, h1]; exact hx_own
      have hdt_gam_set : IsSetOnly (fun z => Membership.mem (p :: Ptail) z) (deltaTail ++ gamma) :=
        isSetOnly_append (isSetOnly_mono htail_only (fun _ h => List.mem_cons_of_mem p h))
          (isSetOnly_mono hgam_only (fun _ h => by subst h; exact List.mem_cons_self))
      have hpl := procsOf_length_le_of_isSetOnly hdt_gam_set
      have hres := hfq.pool_names (deltaTail ++ gamma) p x
        (isSetOnly_mono hdt_gam_set (fun z hz => by
          cases hz with
          | head => exact hp_P'
          | tail _ h => exact hPsub z (List.mem_cons_of_mem q h)))
        hp_P' hx_noq
      simp only [Pcov, List.length_cons] at hpl hU1_len
      exact And.intro hres.1 (And.intro (by omega) hres.2.2)
    have hcov_bound : forall z : { z : Fin n // Membership.mem Pcov z },
        1 <= nameCov z /\ nameCov z <= U1.length + c' /\ Not (Membership.mem U (nameCov z)) :=
      fun z => by
        have hpl := procsOf_length_le_of_isSetOnly hrho_nop_Pcov
        have hres := hfq.pool_names rho_nop z.1 (nameCov z)
          hrho_nop_P' (hPsub z.1 z.2) (hnameCov_no_p z)
        exact And.intro hres.1 (And.intro (by omega) hres.2.2)
    have hcovNames_nd : covNames.Nodup := nodup_map_of_inj nameCov (nodup_attach_of_nodup hPnd)
      (fun a b hab => Subtype.ext (Classical.byContradiction (fun hne =>
        hunique D_no_p a.1 b.1 (nameCov a) (nameCov b) (reachable_exec A hfq.reachable rho_nop)
          (hnameCov_no_p a) (hnameCov_no_p b) hne hab)))
    have hx_not_cov : Not (Membership.mem covNames x) := fun hm => by
      cases List.mem_map.mp hm with | intro z hz =>
        have hzp : Not (p = z.1) := fun h => hp_notP (by rw [h]; exact z.2)
        exact hunique D_with_p p z.1 x (nameCov z) hD_with_p_reach
          hp_owns_with (hnameCov_with_p z) hzp hz.2.symm
    have hU1_nd : U1.Nodup := List.nodup_append.mpr (And.intro hfq.forbid_nodup
      (And.intro (List.nodup_cons.mpr (And.intro hx_not_cov hcovNames_nd)) (fun a ha b hb hab => by
        subst hab
        cases hb with
        | head => exact hx_bound.2.2 ha
        | tail _ hbc =>
          cases List.mem_map.mp hbc with
          | intro z hz => rw [<- hz.2] at ha; exact (hcov_bound z).2.2 ha)))
    have hU1_range : forall u, Membership.mem U1 u -> 1 <= u /\ u <= U1.length + c' := fun u hu => by
      cases List.mem_append.mp hu with
      | inl hU =>
        have h := hfq.forbid_range u hU
        exact And.intro h.1 (by simp only [Pcov, List.length_cons] at hU1_len; omega)
      | inr hr =>
        cases hr with
        | head => exact And.intro hx_bound.1 hx_bound.2.1
        | tail _ hcm =>
          cases List.mem_map.mp hcm with
          | intro z hz => rw [<- hz.2]; exact And.intro (hcov_bound z).1 (hcov_bound z).2.1
    refine Exists.intro rho_nop (Exists.intro U1 (And.intro hrho_nop_P'
      (ForbidQuietState.mk (reachable_exec A hfq.reachable rho_nop) hP''_nd ?_ hU1_nd hU1_range ?_)))
    . intro z hz
      have hproc := exec_proc_unaffected A D (q := z) (fun st hst heq =>
        hP''_notP z hz (by rw [<- heq]; exact hrho_nop_Pcov st hst))
      unfold IsIdle; rw [hproc]; exact hfq.pool_idle z (hP''_sub z hz)
    . intro tau w y htau hw howns_y
      have hpl_comb : (procsOf (rho_nop ++ tau)).length <= Pcov.length + (procsOf tau).length := by
        have hle := nodup_subset_length_le (nodup_procsOf (rho_nop ++ tau))
          (ys := Pcov ++ procsOf tau) (fun z hz => by
            cases mem_procsOf.mp hz with | intro st hst =>
              cases List.mem_append.mp hst.1 with
              | inl h1 => exact List.mem_append_left _ (by rw [<- hst.2]; exact hrho_nop_Pcov st h1)
              | inr h2 =>
                exact List.mem_append_right _ (mem_procsOf.mpr (Exists.intro st (And.intro h2 hst.2))))
        rw [List.length_append] at hle; exact hle
      have hres := hfq.pool_names (rho_nop ++ tau) w y
        (isSetOnly_append hrho_nop_P' (isSetOnly_mono htau hP''_sub))
        (hP''_sub w hw) (by rw [exec_append]; exact howns_y)
      refine And.intro hres.1 (And.intro (by omega) ?_)
      intro hyU1
      cases List.mem_append.mp hyU1 with
      | inl hyU => exact hres.2.2 hyU
      | inr hyrest =>
        cases hyrest with
        | head =>
          have hind_tau := indist_exec_of_setOnly A hind_D (isSetOnly_mono htau hP''_notp)
          have hy_with : OwnsName A (exec A D_with_p tau) w x := by
            unfold OwnsName; rw [<- hind_tau.1 w (hP''_notp w hw)]; exact howns_y
          exact hunique (exec A D_with_p tau) w p x x (reachable_exec A hD_with_p_reach tau)
            hy_with (oneShot_ownsName_persist A hos D_with_p tau p x hp_owns_with)
            (hP''_notp w hw) rfl
        | tail _ hycov =>
          cases List.mem_map.mp hycov with | intro z hz =>
            have hwz : Not (w = z.1) := fun h => hP''_notP w hw (by rw [h]; exact z.2)
            exact hunique (exec A D_no_p tau) w z.1 y (nameCov z)
              (reachable_exec A (reachable_exec A hfq.reachable rho_nop) tau)
              howns_y (oneShot_ownsName_persist A hos D_no_p tau z.1 (nameCov z) (hnameCov_no_p z))
              hwz hz.2.symm

/-- Lemma 4.6 (`lemma:final`, forbidden-set generalization): for every `c : Nat` and every
`ForbidQuietState A D P' U c` with `P'.length >= 2 * c + 2`, some `P'`-only schedule reaches a
configuration covering at least `(2 * (P'.length - c)) / (c + 2)` distinct registers. -/
theorem lemma_4_6_forbid {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice)
    (hos : IsOneShot A)
    (hsolo : IsSoloTerminatingGetName A)
    (hunique : forall C p q x y, Reachable A C ->
      OwnsName A C p x -> OwnsName A C q y -> Not (p = q) -> Not (x = y)) :
    forall (c : Nat) (D : Config n m State Val) (P' : List (Fin n)) (U : List Nat),
      ForbidQuietState A D P' U c -> 2 * c + 2 <= P'.length ->
      CoverLowerBoundWitness A D P' ((2 * (P'.length - c)) / (c + 2)) := by
  intro c
  induction c with
  | zero =>
    intro D P' U hfq hlen
    cases lemma_4_5_forbid A hos hunique hsolo hfq hlen with
    | mk sig Qfin Lfin hso hnd hl hcov =>
      exact CoverLowerBoundWitness.mk sig Qfin Lfin hso hnd (by omega) hcov
  | succ c' ih =>
    intro D P' U hfq hlen
    have hc1 : 1 <= c' + 1 := Nat.succ_le_succ (Nat.zero_le c')
    have hn_pos : 0 < n := by
      cases P' with
      | nil => simp at hlen
      | cons p _ => exact Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt
    cases choice_of_soloTerminating A hsolo hn_pos with | intro tau0 =>
      let Qcand := P'.take (c' + 2)
      have hQc := take_nodup_length (k := c' + 2) hfq.pool_nodup (by omega)
      have hsolo_P' : forall p, Membership.mem P' p ->
          Exists fun sp => Exists fun xp => IsProcOnly p sp /\ OwnsName A (exec A D sp) p xp :=
        fun p hp => hsolo D p hfq.reachable (Or.inl (hfq.pool_idle p hp))
      let sigmaOf : Fin n -> Schedule n Choice := fun p =>
        if h : Membership.mem P' p then Classical.choose (hsolo_P' p h) else []
      let nameOf : Fin n -> Nat := fun p =>
        if h : Membership.mem P' p then
          Classical.choose (Classical.choose_spec (hsolo_P' p h))
        else 0
      have hsigmaQ : forall p, Membership.mem Qcand p ->
          IsProcOnly p (sigmaOf p) /\ OwnsName A (exec A D (sigmaOf p)) p (nameOf p) :=
        fun p hp => by
          have hp' := hQc.2.2 p hp; simp only [sigmaOf, nameOf, hp', dite_true]
          exact Classical.choose_spec (Classical.choose_spec (hsolo_P' p hp'))
      cases lemma_4_2_forbid A hunique hsolo hfq (by omega) Qcand hQc.1 hQc.2.1 hQc.2.2
          sigmaOf nameOf hsigmaQ with
      | intro q hq_w =>
        have hq_P' := hQc.2.2 q hq_w.1
        cases firstWriteOutside A hq_w.2 with
        | mk delta1 st0 r0 hd1_sub hd1_mem hd1_nw _ hcov_r0 =>
          have hd1_only : IsProcOnly q delta1 := fun s hs => (hsigmaQ q hq_w.1).1 s (hd1_sub s hs)
          have hst0_q : st0.1 = q := (hsigmaQ q hq_w.1).1 st0 hd1_mem
          rw [hst0_q] at hcov_r0
          let Pnoq := P'.erase q
          have hPnoq_nd : Pnoq.Nodup := hfq.pool_nodup.erase q
          have hPnoq_len : Pnoq.length = P'.length - 1 := List.length_erase_of_mem hq_P'
          have hPnoq_notq : Not (Membership.mem Pnoq q) := by
            suffices hgen : forall (xs : List (Fin n)), xs.Nodup -> Not (Membership.mem (xs.erase q) q) by
              exact hgen P' hfq.pool_nodup
            intro xs
            induction xs with
            | nil => intro _ h; cases h
            | cons a rest ihr =>
              intro hnd
              have hrc := List.nodup_cons.mp hnd
              by_cases haq : a = q
              . subst haq; simp only [List.erase_cons_head]; exact hrc.1
              . have hbeq : (a == q) = false := beq_false_of_ne haq
                simp only [List.erase_cons, hbeq]
                intro hm
                cases hm with
                | head => exact haq rfl
                | tail _ hm' => exact ihr hrc.2 hm'
          have hPnoq_sub : forall z, Membership.mem Pnoq z -> Membership.mem P' z :=
            fun _ hz => List.mem_of_mem_erase hz
          let Q := Pnoq.take (c' + 1)
          let W0 := Pnoq.drop (c' + 1)
          have hQ_tk := take_nodup_length (k := c' + 1) hPnoq_nd (by omega)
          have hPnoq_sp : Pnoq = Q ++ W0 := (List.take_append_drop (c' + 1) Pnoq).symm
          have hW0_nd : W0.Nodup := by
            have h := hPnoq_nd; rw [hPnoq_sp] at h; exact (List.nodup_append.mp h).2.1
          have hQW0_disj : forall z, Membership.mem W0 z -> Not (Membership.mem Q z) :=
            fun z hzW hzQ => by
              have h := hPnoq_nd; rw [hPnoq_sp] at h
              exact (List.nodup_append.mp h).2.2 z hzQ z hzW rfl
          have hW0_len : W0.length = P'.length - 1 - (c' + 1) := by
            rw [List.length_drop, hPnoq_len]
          suffices hloop : forall (Wrem Ptail : List (Fin n)) (L : List (Fin m))
              (deltaTail : Schedule n Choice),
              (q :: Ptail).Nodup -> (forall z, Membership.mem (q :: Ptail) z -> Membership.mem P' z) ->
              (forall z, Membership.mem (q :: Ptail) z -> Not (Membership.mem Q z)) ->
              Wrem.Nodup -> (forall z, Membership.mem Wrem z -> Membership.mem P' z) ->
              (forall z, Membership.mem Wrem z -> Not (Membership.mem Q z)) ->
              (forall z, Membership.mem Wrem z -> Not (Membership.mem (q :: Ptail) z)) ->
              (q :: Ptail).length + Q.length + Wrem.length = P'.length ->
              L.Nodup -> L.length = Ptail.length + 1 ->
              IsSetOnly (fun z => Membership.mem Ptail z) deltaTail ->
              ExactCover A (exec A D (delta1 ++ deltaTail)) (q :: Ptail) L ->
              CoverLowerBoundWitness A D P' ((2 * (P'.length - (c' + 1))) / (c' + 1 + 2)) by
            have hex0 : ExactCover A (exec A D (delta1 ++ [])) [q] [r0] := by
              simp only [List.append_nil]
              exact And.intro (nodup_singleton q) (And.intro (nodup_singleton r0) (And.intro rfl
                (fun _ hr => by
                  cases hr with
                  | head => exact Exists.intro q (And.intro List.mem_cons_self hcov_r0)
                  | tail _ h => cases h)))
            exact hloop W0 [] [r0] [] (nodup_singleton q)
              (fun _ hz => by cases hz with | head => exact hq_P' | tail _ h => cases h)
              (fun _ hz hmQ => by
                cases hz with
                | head => exact hPnoq_notq (hQ_tk.2.2 q hmQ)
                | tail _ h => cases h)
              hW0_nd (fun z hz => hPnoq_sub z (by rw [hPnoq_sp]; exact List.mem_append_right Q hz))
              hQW0_disj
              (fun z hz hm => by
                cases hm with
                | head => exact hPnoq_notq (by rw [hPnoq_sp]; exact List.mem_append_right Q hz)
                | tail _ h => cases h)
              (by
                have hQl : Q.length = c' + 1 := hQ_tk.2.1
                simp only [List.length_cons, List.length_nil]
                omega)
              (nodup_singleton r0) rfl (isSetOnly_nil _) hex0
          intro Wrem
          induction Wrem with
          | nil =>
            intro Ptail L deltaTail _ hPsub _ _ _ _ _ hsum hLnd hLlen htail_only hex
            have hQl : Q.length = c' + 1 := hQ_tk.2.1
            have hL_eq : L.length = P'.length - (c' + 1) := by
              simp only [List.length_cons, List.length_nil] at hsum; omega
            have hdiv_le : (2 * (P'.length - (c' + 1))) / (c' + 1 + 2) <= L.length := by
              apply Nat.div_le_of_le_mul
              rw [hL_eq]
              have hm := Nat.mul_le_mul_right (P'.length - (c' + 1)) (show 2 <= c' + 1 + 2 by omega)
              omega
            exact CoverLowerBoundWitness.mk (delta1 ++ deltaTail) (q :: Ptail) L
              (isSetOnly_append (isSetOnly_mono hd1_only (fun _ h => by subst h; exact hq_P'))
                (isSetOnly_mono htail_only (fun z hz => hPsub z (List.mem_cons_of_mem q hz))))
              hLnd hdiv_le hex.2.2.2
          | cons p Wrest ihW =>
            intro Ptail L deltaTail hPnd hPsub hPQ_disj hWnd hWsub hWQ_disj hWP_disj hsum
              hLnd hLlen htail_only hex
            have hWc := List.nodup_cons.mp hWnd
            have hp_P' := hWsub p List.mem_cons_self
            have hp_notQ := hWQ_disj p List.mem_cons_self
            have hp_notP := hWP_disj p List.mem_cons_self
            let Pcov := q :: Ptail
            let rho_cur := delta1 ++ deltaTail
            let Ccur := exec A D rho_cur
            have hrho_Pcov : IsSetOnly (fun z => Membership.mem Pcov z) rho_cur :=
              isSetOnly_append (isSetOnly_mono hd1_only (fun _ h => by subst h; exact List.mem_cons_self))
                (isSetOnly_mono htail_only (fun _ h => List.mem_cons_of_mem q h))
            have hrho_P' := isSetOnly_mono hrho_Pcov hPsub
            have hp_idle : IsIdle A Ccur p := by
              have hproc := exec_proc_unaffected A D (q := p)
                (fun st hst heq => hp_notP (by rw [<- heq]; exact hrho_Pcov st hst))
              unfold IsIdle; rw [hproc]; exact hfq.pool_idle p hp_P'
            cases hsolo Ccur p (reachable_exec A hfq.reachable rho_cur) (Or.inl hp_idle) with
            | intro sp hsp =>
              cases hsp with | intro xp hxp =>
                cases soloStopBeforeNewWrite A Ccur p L sp xp (Or.inl hp_idle) hxp.1 hxp.2 with
                | intro gamma hgam =>
                  have hgam_only := hgam.1; have hgam_wL := hgam.2.1
                  cases hgam.2.2 with
                  | inr hcov_new =>
                    cases hcov_new.2 with | intro r' hr' =>
                      have hex' := exactCover_extend A hex hp_notP hr'.1 hgam_only hr'.2
                      have hceq : exec A D (delta1 ++ (deltaTail ++ gamma)) = exec A Ccur gamma := by
                        simp only [Ccur, rho_cur, exec_append]
                      rw [<- hceq] at hex'
                      exact ihW (p :: Ptail) (r' :: L) (deltaTail ++ gamma) hex'.1
                        (fun z hz => by
                          cases hz with
                          | head => exact hq_P'
                          | tail _ h1 =>
                            cases h1 with
                            | head => exact hp_P'
                            | tail _ h2 => exact hPsub z (List.mem_cons_of_mem q h2))
                        (fun z hz => by
                          cases hz with
                          | head => exact hPQ_disj q List.mem_cons_self
                          | tail _ h1 =>
                            cases h1 with
                            | head => exact hp_notQ
                            | tail _ h2 => exact hPQ_disj z (List.mem_cons_of_mem q h2))
                        hWc.2 (fun z hz => hWsub z (List.mem_cons_of_mem p hz))
                        (fun z hz => hWQ_disj z (List.mem_cons_of_mem p hz))
                        (fun z hz hm => by
                          cases hm with
                          | head => exact hWP_disj q (List.mem_cons_of_mem p hz) List.mem_cons_self
                          | tail _ h1 =>
                            cases h1 with
                            | head => exact hWc.1 hz
                            | tail _ h2 =>
                              exact hWP_disj z (List.mem_cons_of_mem p hz)
                                (List.mem_cons_of_mem q h2))
                        (by simp only [List.length_cons] at hsum |-; omega)
                        hex'.2.1 (by simp only [List.length_cons]; omega)
                        (isSetOnly_append (isSetOnly_mono htail_only (fun _ h => List.mem_cons_of_mem p h))
                          (isSetOnly_mono hgam_only (fun _ h => by subst h; exact List.mem_cons_self)))
                        hex'
                  | inl hfin_p =>
                    cases hfin_p with | intro x hx_own =>
                      let l := Ptail.length + 2
                      have hl2 : 2 <= l := by omega
                      have hQl : Q.length = c' + 1 := hQ_tk.2.1
                      let Pidle1 := Q ++ (p :: Wrest)
                      have hPidle1_nd : Pidle1.Nodup := List.nodup_append.mpr
                        (And.intro hQ_tk.1 (And.intro hWnd
                          (fun a ha b hb hab => by subst hab; exact hWQ_disj a hb ha)))
                      have hPidle1_len : Pidle1.length = P'.length - l + 1 := by
                        have hl_def : l = Ptail.length + 2 := rfl
                        have hpl1 : Pidle1.length = Q.length + (p :: Wrest).length :=
                          List.length_append
                        simp only [List.length_cons] at hsum hpl1
                        omega
                      have hPidle1_sub : forall z, Membership.mem Pidle1 z -> Membership.mem P' z :=
                        fun z hz => by
                          cases List.mem_append.mp hz with
                          | inl h1 => exact hPnoq_sub z (hQ_tk.2.2 z h1)
                          | inr h2 => exact hWsub z h2
                      have hPidle1_disj : forall z, Membership.mem Pidle1 z ->
                          Not (Membership.mem Pcov z) := fun z hz hm => by
                        cases List.mem_append.mp hz with
                        | inl h1 => exact hPQ_disj z hm h1
                        | inr h2 => exact hWP_disj z h2 hm
                      have hcov1 := lemma_4_4_forbid A hos hunique hsolo hfq hrho_P' hPsub hex
                        (by omega) q List.mem_cons_self
                        (silentProcs_append A (silentProcs_of_noWrite A _ hd1_nw)
                          (silentProcs_of_disjoint A _ (fun st hst heq =>
                            (List.nodup_cons.mp hPnd).1 (by rw [<- heq]; exact htail_only st hst))))
                        (fun z hz hpart => by
                          by_cases hm : Membership.mem Pcov z
                          . exact Or.inr hm
                          . exfalso
                            have hproc := exec_proc_unaffected A D (q := z)
                              (fun st hst heq => hm (by rw [<- heq]; exact hrho_Pcov st hst))
                            have hf := participates_false_of_isIdle (hfq.pool_idle z hz)
                            unfold participates at hpart hf; rw [hproc] at hpart; rw [hf] at hpart
                            cases hpart)
                        hPidle1_nd hPidle1_sub hPidle1_disj
                        (fun z hz => by
                          have hproc := exec_proc_unaffected A D (q := z)
                            (fun st hst heq => hPidle1_disj z hz (by rw [<- heq]; exact hrho_Pcov st hst))
                          unfold IsIdle; rw [hproc]; exact hfq.pool_idle z (hPidle1_sub z hz))
                        (by
                          have hpl1 : Pidle1.length = Q.length + (p :: Wrest).length :=
                            List.length_append
                          omega)
                      cases hcov1 with | mk sig1 Q1 L1 hso1 hnd1 hl1 hcv1 =>
                        have hL1_lb :
                            (l - 1) + (P'.length - l + 1 - (c' + 1)) / (c' + 1 + 1) <= L1.length := by
                          rw [hPidle1_len] at hl1
                          have hl_def : l = Ptail.length + 2 := rfl
                          omega
                        have hsig1_P' := isSetOnly_append hrho_P' (isSetOnly_mono hso1 hPidle1_sub)
                        by_cases hrem_lt : P'.length - l < 2 * (c' + 1)
                        . have hA := lemma_4_6_arith_caseA hc1 hlen hrem_lt
                          exact CoverLowerBoundWitness.mk (rho_cur ++ sig1) Q1 L1 hsig1_P' hnd1
                            (Nat.le_trans hA hL1_lb) (by rw [exec_append]; exact hcv1)
                        . cases lemma_4_6_arith_caseB hc1 hlen hl2 (by omega) with
                          | inl hb1_ok =>
                            exact CoverLowerBoundWitness.mk (rho_cur ++ sig1) Q1 L1 hsig1_P' hnd1
                              (Nat.le_trans hb1_ok hL1_lb) (by rw [exec_append]; exact hcv1)
                          | inr hb2_ok =>
                            let P'' := Q ++ Wrest
                            have hP''_nd : P''.Nodup := List.nodup_append.mpr (And.intro hQ_tk.1
                              (And.intro hWc.2 (fun a ha b hb hab => by
                                subst hab; exact hWQ_disj a (List.mem_cons_of_mem p hb) ha)))
                            have hP''_len : P''.length = P'.length - l := by
                              have hl_def : l = Ptail.length + 2 := rfl
                              have hp2 : P''.length = Q.length + Wrest.length := List.length_append
                              simp only [List.length_cons] at hsum; omega
                            have hP''_sub : forall z, Membership.mem P'' z -> Membership.mem P' z :=
                              fun z hz => by
                                cases List.mem_append.mp hz with
                                | inl h1 => exact hPnoq_sub z (hQ_tk.2.2 z h1)
                                | inr h2 => exact hWsub z (List.mem_cons_of_mem p h2)
                            have hP''_notP : forall z, Membership.mem P'' z ->
                                Not (Membership.mem Pcov z) := fun z hz hm => by
                              cases List.mem_append.mp hz with
                              | inl h1 => exact hPQ_disj z hm h1
                              | inr h2 => exact hWP_disj z (List.mem_cons_of_mem p h2) hm
                            have hP''_notp : forall z, Membership.mem P'' z -> Not (z = p) :=
                              fun z hz heq => by
                                subst heq
                                cases List.mem_append.mp hz with
                                | inl h1 => exact hp_notQ h1
                                | inr h2 => exact hWc.1 h2
                            cases lemma_4_6_reduce_forbidState A hos hunique hsolo tau0 hfq hd1_only
                                hd1_nw htail_only hPsub hex hp_P' hp_notP hgam_only hgam_wL hx_own
                                hP''_nd hP''_sub hP''_notP hP''_notp with
                            | intro rho_nop hr1 =>
                              cases hr1 with | intro U1 hr2 =>
                                cases ih (exec A D rho_nop) P'' U1 hr2.2 (by omega) with
                                | mk sig2 Q2 L2 hso2 hnd2 hl2' hcv2 =>
                                  refine CoverLowerBoundWitness.mk (rho_nop ++ sig2) Q2 L2
                                    (isSetOnly_append hr2.1 (isSetOnly_mono hso2 hP''_sub)) hnd2 ?_
                                    (by rw [exec_append]; exact hcv2)
                                  rw [hP''_len] at hl2'
                                  have heq_n : P'.length - l - c' = P'.length - l - (c' + 1) + 1 := by
                                    omega
                                  have heq_d : c' + 2 = c' + 1 + 1 := by omega
                                  rw [heq_n, heq_d] at hl2'
                                  exact Nat.le_trans hb2_ok hl2'

/-- Lemma 4.6 (`lemma:final`, quiet-configuration statement). -/
theorem lemma_4_6_quiet {n m c : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice)
    (hos : IsOneShot A) (hspec : IsRenamingSpec A n (fun k => k + c))
    (hsolo : IsSoloTerminatingGetName A)
    {D : Config n m State Val} (hD : Reachable A D) (hqui : IsQuiet A D)
    (hstart_len : 2 * c + 2 <= (startableProcs A D).length) :
    (2 * ((startableProcs A D).length - c)) / (c + 2) <= m := by
  cases forbidQuietState_of_quiet A hos hspec hD hqui with | intro U hfq =>
    cases lemma_4_6_forbid A hos hsolo hspec.unique_names c D (startableProcs A D) U hfq hstart_len with
    | mk _ _ _ _ hnd hlen hcov => exact Nat.le_trans hlen (coversSet_card_le_m hcov hnd)

/-- Theorem 4.7 (`theorem:one-shot`): for all `n >= 2` and all `c : Nat`, every non-deterministic
solo-terminating one-shot `(k + c)`-adaptive renaming algorithm requires at least
`(2 * (n - c)) / (c + 2)` shared registers (handling both `n >= 2 * c + 2` via Lemma 4.6 and
`n < 2 * c + 2` via Lemma 4.2). -/
theorem theorem_4_7_oneShot_lower_bound {n m c : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice)
    (hos : IsOneShot A) (hspec : IsRenamingSpec A n (fun k => k + c))
    (hsolo : IsSoloTerminatingGetName A) (hn : 2 <= n) :
    (2 * (n - c)) / (c + 2) <= m := by
  by_cases hbig : 2 * c + 2 <= n
  . have hfq := forbidQuietState_of_init A hos hspec
    cases lemma_4_6_forbid A hos hsolo hspec.unique_names c (initCfg A) (List.finRange n) [] hfq
        (by rw [List.length_finRange]; exact hbig) with
    | mk _ _ _ _ hnd hlen hcov =>
      rw [List.length_finRange] at hlen
      exact Nat.le_trans hlen (coversSet_card_le_m hcov hnd)
  . by_cases hzero : 2 * (n - c) < c + 2
    . rw [Nat.div_eq_of_lt hzero]; exact Nat.zero_le m
    . have hlt2 : (2 * (n - c)) / (c + 2) < 2 :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have hc2_le : c + 2 <= n := by omega
      have hfq := forbidQuietState_of_init A hos hspec
      let Qcand := (List.finRange n).take (c + 1)
      have hQc := take_nodup_length (k := c + 1) (List.nodup_finRange n)
        (by rw [List.length_finRange]; omega)
      have hsolo_all : forall p : Fin n,
          Exists fun sp => Exists fun xp =>
            IsProcOnly p sp /\ OwnsName A (exec A (initCfg A) sp) p xp :=
        fun p => hsolo (initCfg A) p (reachable_init A) (Or.inl (A.init_idle p))
      let sigmaOf : Fin n -> Schedule n Choice := fun p => Classical.choose (hsolo_all p)
      let nameOf : Fin n -> Nat := fun p => Classical.choose (Classical.choose_spec (hsolo_all p))
      cases lemma_4_2_forbid A hspec.unique_names hsolo hfq
          (by rw [List.length_finRange]; exact hc2_le)
          Qcand hQc.1 hQc.2.1 hQc.2.2 sigmaOf nameOf
          (fun p _ => Classical.choose_spec (Classical.choose_spec (hsolo_all p))) with
      | intro _ hq_w =>
        cases firstWriteOutside A hq_w.2 with | mk _ _ r _ _ _ _ _ =>
          have hm_pos : 1 <= m := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
          omega

/-- Corollary 4.1 (tight one-shot renaming lower bound): for all `n >= 2`, every non-deterministic
solo-terminating one-shot adaptive tight (`k`-adaptive) renaming algorithm requires at least `n`
shared registers. -/
theorem corollary_4_1_oneShot_tight {n m : Nat} {State Val Choice : Type}
    (A : SharedMemAlg n m State Val Choice)
    (hos : IsOneShot A) (hspec : IsRenamingSpec A n (fun k => k))
    (hsolo : IsSoloTerminatingGetName A) (hn : 2 <= n) :
    n <= m := by
  have hspec0 : IsRenamingSpec A n (fun k => k + 0) := by simpa [Nat.add_zero] using hspec
  have hlb := theorem_4_7_oneShot_lower_bound A hos hspec0 hsolo hn
  have hdiv : (2 * (n - 0)) / (0 + 2) = n := by omega
  omega

/-- Sharpness witness for Theorem 4.7 and Corollary 4.1 at `n = 1, c = 0`: `trivialZeroRegAlg 1 false`
is a `0`-register deterministic one-shot tight renaming algorithm for `n = 1` process, whereas
`(2 * (1 - 0)) / (0 + 2) = 1 > 0 = m`, showing that `n >= 2` is sharp. -/
theorem theorem_4_7_sharpness_ce_n1 :
    let A := trivialZeroRegAlg 1 false
    IsOneShot A /\
    IsRenamingSpec A 1 (fun k => k) /\
    IsObstructionFreeGetName A /\
    IsSoloTerminatingGetName A /\
    (0 : Nat) < (2 * (1 - 0)) / (0 + 2) := by
  have hspec0 : IsRenamingSpec (trivialZeroRegAlg 1 false) 1 (fun k => k) := by
    simpa using trivialZeroRegAlg_spec 1 1 false (Nat.le_refl 1)
  refine And.intro ?_ (And.intro hspec0
    (And.intro (trivialZeroRegAlg_obsFree_getName 1 false)
      (And.intro (obsFree_imp_soloTerminating _ (trivialZeroRegAlg_obsFree_getName 1 false))
        (by omega))))
  intro _ s _ hph
  cases s with | none => cases hph | some _ => rfl

end PNP.HelmiHW16OneShotLowerBoundCore
