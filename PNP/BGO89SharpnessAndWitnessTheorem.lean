/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BGO89NonspeedupAndCardinalityCore

/-!
# Beigel–Gasarch–Owings (1989) Sharpness Contrasts and Executable Finite Witnesses

This module proves the structural sharpness theorems and finite executable (`decide`-checked)
witnesses complementing the nondeterministic bounded-query collapse and hierarchy theorems of
Richard Beigel, William I. Gasarch, and James C. Owings (1989),
*"Nondeterministic bounded query reducibilities"*, *Annals of Pure and Applied Logic*
**41**(2):107–118 (`doi:10.1016/0168-0072(89)90010-9`).

## Main Components

1. **Unbounded Disjunction Sharpness (`bgo89_or_unbounded_in_np_1_query`, `Section 1`):**
   Proves that both the variable-arity disjunction `orListLang A` (`OR_m^A`) and every fixed-arity
   disjunction `orTupleLang A m` belong to `NP^{A[1]}` and `NP^{A[1]}_{||}` for every oracle `A`
   — demonstrating that purely positive existential queries collapse to `1` nondeterministic query,
   so negative / parity information is what drives the infinite `NP^{A[k]} ⊊ NP^{A[k+1]}` hierarchy.
2. **Conjunction Query Lower Bound (`bgo89_and_needs_k_plus_1_queries`, `Section 2`):**
   Proves directly via the all-`true` unqueried-coordinate flip adversary that `AND_{k+1}^A`
   requires all `k + 1` queries in `NP^A` (both uniformly across oracles and relative to the
   unified oracle `diagOracle`), sharply contrasting `AND_{k+1}^A ∉ NP^{A[k]}` with
   `OR_{k+1}^A ∈ NP^{A[1]}`.
3. **Failure of Adaptive = Parallel for Deterministic `P^{A[2]}` vs `P^{A[2]}_{||}` (`Section 3`):**
   Proves both:
   - the census-threshold contrast at `k = 2`: `2` adaptive queries to `censusThreshOracle A`
     decide `Odd_3^A` (`2^2 - 1 = 3` parallel queries), strictly exceeding `2` parallel queries;
   - an exact same-oracle separation `∃ A, InPQuery A 2 (adaptive2Lang A) ∧ ¬ InPParQuery A 2
     (adaptive2Lang A)` alongside `∀ L, InNPQuery A 2 L ↔ InNPParQuery A 2 L`, via a stage-by-stage
     diagonalization against all `DetParOracleMach 2` machines using the 2-step pointer-chasing
     language `adaptive2Lang A x := A (pairWord x [A x])`.
4. **Executable `decide`-Checked Finite Witnesses (`Section 4`):**
   Provides five executable `decide`-verified finite witnesses:
   1. Exact `k = 2` adaptive-to-parallel guess-and-verify simulation equivalence on a 2-query
      branching oracle machine over `Fin 8`;
   2. Exact pigeonhole unqueried-string flip witness breaking `Odd_3` and `AND_3` for any 2-query
      path on `Fin 3`;
   3. Exact `OR_4 ∈ NP^{A[1]}` single-query nondeterministic witness on `Fin 4`;
   4. Exact deterministic 2-adaptive vs 3-parallel binary-search census recovery on `{0, 1}³`;
   5. Exact finite `k = 2` pointer-chasing separation showing no 2-parallel query pair on `Fin 3`
      computes `A (1 + A 0)` across all `2^3 = 8` oracles.
-/

set_option autoImplicit false

namespace PNP.BGO89

open PNP.HeytingRefutationLattice (Word pairWord fstWord sndWord pairWord_length
  fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge

/-! ## Section 1: Unbounded Disjunction in `NP^{A[1]}` (`bgo89_or_unbounded_in_np_1_query`) -/

private theorem core_tupleProj_by_len (m : Nat) :
    CorePolyTimeFn (fun z : Word =>
      if (sndWord z).length < m then tupleProj (sndWord z).length (fstWord z) else []) := by
  induction m with
  | zero =>
      exact (core_const []).of_eq fun _ => by simp
  | succ m ih =>
      have hlast : CorePolyTimeFn (fun z : Word => tupleProj m (fstWord z)) :=
        core_tupleProj_of core_fst m
      refine (core_iteBool (inP_len_eq_const core_snd m) hlast ih).of_eq fun z => ?_
      by_cases heq : (sndWord z).length = m
      · simp [heq]
      · by_cases hlt : (sndWord z).length < m
        · have hlt' : (sndWord z).length < m + 1 := by omega
          simp [heq, hlt, hlt']
        · have hnot : ¬ (sndWord z).length < m + 1 := by omega
          simp [heq, hlt, hnot]

/-- Fixed-arity disjunction `orTupleLang A m` belongs to `NP^{A[1]}` for every oracle `A` and
every arity `m : Nat` (witness = unary index `List.replicate i.val true`, issuing a single query
`A (tupleProj i.val z)`). -/
theorem orTupleLang_in_npQuery_one (A : Oracle) (m : Nat) :
    InNPQuery A 1 (orTupleLang A m) := by
  obtain ⟨pInit, hpInit⟩ := ClockedProg.ofCorePolyTimeFn (core_const [])
  obtain ⟨pQ, hpQ⟩ := ClockedProg.ofCorePolyTimeFn
    (core_comp (core_tupleProj_by_len m) core_fst)
  obtain ⟨pStep, hpStep⟩ := ClockedProg.ofCorePolyTimeFn core_snd
  have hLt : InP (fun u => decide ((sndWord (fstWord u)).length < m)) := by
    refine inP_of_eq (inP_not (inP_leLen (core_const (List.replicate m false))
      (core_snd_of core_fst))) fun u => ?_
    apply Bool.eq_iff_iff.mpr
    simp
  have hAns : InP (fun u => (sndWord u).headD false) := inP_headD_false core_snd
  obtain ⟨pOut, hpOut⟩ := ClockedProg.ofCorePolyTimeFn (inP_and hLt hAns)
  let M : NPOracleMach := ⟨⟨pInit, pQ, pStep, pOut⟩, m, 0⟩
  refine ⟨M, fun z => ?_⟩
  have hrun : ∀ w : Word, M.mach.run A 1 (pairWord z w) =
      (decide (w.length < m) &&
        A (if w.length < m then tupleProj w.length z else [])) := by
    intro w
    simp [M, DetOracleMach.run, DetOracleMach.runState, hpInit, hpQ, hpStep, hpOut,
      fstWord_pairWord, sndWord_pairWord]
  constructor
  · intro hor
    simp only [orTupleLang, decide_eq_true_eq] at hor
    rcases hor with ⟨i, hiA⟩
    refine ⟨List.replicate i.val true, ?_, ?_⟩
    · simp only [M, NPOracleMach.witBound, List.length_replicate, Nat.pow_zero, Nat.mul_one]
      exact Nat.le_of_lt i.isLt
    · rw [hrun]
      simp [i.isLt, hiA]
  · rintro ⟨w, _, hacc⟩
    rw [hrun] at hacc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
    rcases hacc with ⟨hlt, hAw⟩
    simp only [hlt, ↓reduceIte] at hAw
    simp only [orTupleLang, decide_eq_true_eq]
    exact ⟨⟨w.length, hlt⟩, hAw⟩

/-- **Sharpness Theorem 1 (`bgo89_or_unbounded_in_np_1_query`):**
Unlike `AND_{k+1}^A` or `Odd_{k+1}^A`, positive disjunction of arbitrary arity requires only `1`
nondeterministic query:
1. For every oracle `A`, unbounded-arity `orListLang A` lies in `NP^{A[1]}` and `NP^{A[1]}_{||}`.
2. For every oracle `A` and every fixed arity `m : Nat`, `orTupleLang A m` lies in `NP^{A[1]}` and
   `NP^{A[1]}_{||}`.
3. Relative to `diagOracle`, `orListLang diagOracle ∈ NP^{diagOracle[1]}` escapes every
   deterministic class `P^{diagOracle[k]}`, while its complement `norListLang diagOracle ∈
   co-NP^{diagOracle[1]}` escapes every nondeterministic class `NP^{diagOracle[k]}` — proving that
   negative / parity information drives the strict `NP^{A[k]} ⊊ NP^{A[k+1]}` hierarchy. -/
theorem bgo89_or_unbounded_in_np_1_query :
    (∀ A : Oracle, InNPQuery A 1 (orListLang A) ∧ InNPParQuery A 1 (orListLang A)) ∧
    (∀ (A : Oracle) (m : Nat),
      InNPQuery A 1 (orTupleLang A m) ∧ InNPParQuery A 1 (orTupleLang A m)) ∧
    (∀ k : Nat, ¬ InPQuery diagOracle k (orListLang diagOracle)) ∧
    (InCoNPQuery diagOracle 1 (norListLang diagOracle) ∧
      ∀ k : Nat, ¬ InNPQuery diagOracle k (norListLang diagOracle)) := by
  refine ⟨fun A => ⟨orListLang_in_npQuery_one A,
      bgo89_np_adaptive_subset_parallel A 1 _ (orListLang_in_npQuery_one A)⟩,
    fun A m => ⟨orTupleLang_in_npQuery_one A m,
      bgo89_np_adaptive_subset_parallel A 1 _ (orTupleLang_in_npQuery_one A m)⟩,
    orListLang_not_in_pQuery_diagOracle,
    ⟨norListLang_in_coNPQuery_one diagOracle, norListLang_not_in_npQuery_diagOracle⟩⟩

/-! ## Section 2: Conjunction Lower Bound (`bgo89_and_needs_k_plus_1_queries`) -/

/-- **Sharpness Theorem 2 (`bgo89_and_needs_k_plus_1_queries`):**
For every `k : Nat`, computing the `(k + 1)`-fold conjunction `AND_{k+1}^A` requires all `k + 1`
nondeterministic queries:
1. **Direct All-`true` Flip Adversary:** On any injective `(k + 1)`-tuple `ws`, if a `k`-query
   `NPOracleMach` accepts `z = encodeTuple (List.ofFn ws)` under the all-`true` oracle
   `A_all = setAllOn (fun _ => false) ws true`, then some coordinate `j : Fin (k + 1)` is
   unqueried along an accepting path, so flipping `ws j` to `false` keeps `M` accepting `z` while
   falsifying `AND_{k+1}` on `z`.
2. **Relativized Separation:** Relative to `diagOracle`, `AND_{k+1}^{diagOracle}` lies in
   `P^{diagOracle[k+1]}_{||} ⊆ NP^{diagOracle[k+1]}` yet lies strictly outside `NP^{diagOracle[k]}`.
3. **Polarity Sharpness:** Meanwhile, on the exact same arity `k + 1`, `OR_{k+1}^{diagOracle}`
   lies in `NP^{diagOracle[1]}`. -/
theorem bgo89_and_needs_k_plus_1_queries (k : Nat) :
    (∀ (ws : Fin (k + 1) → Word), Function.Injective ws →
      ∀ M : NPOracleMach,
        let z := encodeTuple (List.ofFn ws)
        let Aall := setAllOn (fun _ => false) ws true
        M.accepts Aall k z →
        ∃ j : Fin (k + 1),
          M.accepts (updateOracle Aall (ws j) false) k z ∧
          andTupleLang (updateOracle Aall (ws j) false) (k + 1) z = false) ∧
    (InPParQuery diagOracle (k + 1) (andTupleLang diagOracle (k + 1)) ∧
      InNPQuery diagOracle (k + 1) (andTupleLang diagOracle (k + 1)) ∧
      ¬ InNPQuery diagOracle k (andTupleLang diagOracle (k + 1))) ∧
    InNPQuery diagOracle 1 (orTupleLang diagOracle (k + 1)) := by
  refine ⟨fun ws hinj M => ?_,
    ⟨andTupleLang_in_pParQuery diagOracle (k + 1),
      andTupleLang_in_npQuery diagOracle (k + 1),
      andTupleLang_not_in_npQuery_diagOracle k⟩,
    orTupleLang_in_npQuery_one diagOracle (k + 1)⟩
  intro z Aall ⟨w, hw, hrun⟩
  obtain ⟨j, hj⟩ := bgo89_pigeonhole_unqueried_index ws hinj
    (M.mach.queries Aall (pairWord z w) k) (by simp)
  refine ⟨j, M.accepts_updateOracle_of_not_mem Aall z w (ws j) k false ⟨hw, hrun⟩ hj, ?_⟩
  simp only [andTupleLang, decide_eq_false_iff_not, not_forall]
  refine ⟨j, ?_⟩
  rw [tupleProj_encodeTuple_ofFn]
  simp

/-! ## Section 3: Deterministic `P^{A[2]}` vs `P^{A[2]}_{||}` Separation Contrast -/

/-- Two-step adaptive pointer-chasing language `adaptive2Lang A x := A (pairWord x [A x])`. -/
def adaptive2Lang (A : Oracle) (x : Word) : Bool :=
  A (pairWord x [A x])

/-- For every oracle `A`, `adaptive2Lang A` belongs to deterministic 2-adaptive `P^{A[2]}`. -/
theorem adaptive2Lang_in_pQuery_two (A : Oracle) :
    InPQuery A 2 (adaptive2Lang A) := by
  obtain ⟨pInit, hpInit⟩ := ClockedProg.ofCorePolyTimeFn (core_const [])
  have hQFn : CorePolyTimeFn (fun z : Word =>
      if (sndWord z).isEmpty then fstWord z else pairWord (fstWord z) (sndWord z)) :=
    core_iteBool (inP_isEmpty core_snd) core_fst (core_pair core_fst core_snd)
  obtain ⟨pQ, hpQ⟩ := ClockedProg.ofCorePolyTimeFn hQFn
  obtain ⟨pStep, hpStep⟩ := ClockedProg.ofCorePolyTimeFn core_snd
  obtain ⟨pOut, hpOut⟩ := ClockedProg.ofCorePolyTimeFn (inP_headD_false core_snd)
  let M : DetOracleMach := ⟨pInit, pQ, pStep, pOut⟩
  refine ⟨M, fun x => ?_⟩
  have hst1 : M.runState A x 1 = [A x] := by
    simp [M, DetOracleMach.runState, hpInit, hpQ, hpStep, fstWord_pairWord, sndWord_pairWord]
  have hst2 : M.runState A x 2 = [A (pairWord x [A x])] := by
    change M.stepProg.eval (pairWord (pairWord x (M.runState A x 1))
      [A (M.queryProg.eval (pairWord x (M.runState A x 1)))]) = _
    rw [hst1]
    simp [M, hpQ, hpStep, fstWord_pairWord, sndWord_pairWord]
  simp [DetOracleMach.run, hst2, M, hpOut, sndWord_pairWord, adaptive2Lang]

/-- The three adaptive probe strings `{x, pairWord x [false], pairWord x [true]}` are pairwise
distinct for every word `x`. -/
theorem adaptive2_probes_pairwise_ne (x : Word) :
    pairWord x [false] ≠ x ∧
    pairWord x [true] ≠ x ∧
    pairWord x [false] ≠ pairWord x [true] := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hl := congrArg List.length h
    rw [pairWord_length, List.length_singleton] at hl
    omega
  · intro h
    have hl := congrArg List.length h
    rw [pairWord_length, List.length_singleton] at hl
    omega
  · intro h
    have hs := congrArg sndWord h
    simp only [sndWord_pairWord] at hs
    cases hs

/-- Injective Gödel code for a deterministic 2-parallel oracle machine `DetParOracleMach 2`. -/
def detPar2ToNat (M : DetParOracleMach 2) : Nat :=
  Nat.pair (Nat.pair (progToNat (M.queryProgs 0)) (progToNat (M.queryProgs 1)))
    (progToNat M.outProg)

/-- `detPar2ToNat` is injective on `DetParOracleMach 2`. -/
theorem detPar2ToNat_injective : Function.Injective detPar2ToNat := by
  intro M₁ M₂ h
  unfold detPar2ToNat at h
  have hL := congrArg (fun n => (Nat.unpair n).1) h
  have hR := congrArg (fun n => (Nat.unpair n).2) h
  simp only [Nat.unpair_pair] at hL hR
  have h0 := congrArg (fun n => (Nat.unpair n).1) hL
  have h1 := congrArg (fun n => (Nat.unpair n).2) hL
  simp only [Nat.unpair_pair] at h0 h1
  have hp0 := progToNat_injective h0
  have hp1 := progToNat_injective h1
  have hpo := progToNat_injective hR
  have hq : M₁.queryProgs = M₂.queryProgs := by
    funext i
    rcases i with ⟨v, hv⟩
    match v with
    | 0 => exact hp0
    | 1 => exact hp1
  cases M₁; cases M₂
  simp only at hq hpo
  subst hq; subst hpo
  rfl

section Par2SepConstruction

open Classical

/-- Stage-wise diagonalization step against `DetParOracleMach 2` on `adaptive2Lang`: modifies
`A` only within `{x, pairWord x [false], pairWord x [true]}` where `x = List.replicate (B + 1)
true`, leaving all words of length `≤ B` and `> B'` untouched. -/
noncomputable def par2DiagStep (s : Nat) (A : Oracle) (B : Nat) : Oracle × Nat :=
  if hM : ∃ M : DetParOracleMach 2, detPar2ToNat M = s then
    let M := Classical.choose hM
    let x := List.replicate (B + 1) true
    let pF := pairWord x [false]
    let pT := pairWord x [true]
    let q0 := M.queries x 0
    let q1 := M.queries x 1
    let B' := max (2 * (B + 1) + 2) (max q0.length q1.length)
    if pF ≠ q0 ∧ pF ≠ q1 then
      if M.run A x = true then (A, B') else (updateOracle A pF true, B')
    else if pT ≠ q0 ∧ pT ≠ q1 then
      let A1 := updateOracle A x true
      if M.run A1 x = true then (A1, B') else (updateOracle A1 pT true, B')
    else
      let A1 := updateOracle A pT true
      if M.run A1 x = true then (A1, B') else (updateOracle A1 x true, B')
  else
    (A, B + 1)

/-- Recursive stage-`t` state `(A_t, B_t)` for the `P^{A[2]}_{||} ⊊ P^{A[2]}` separation oracle. -/
noncomputable def par2DiagStage : Nat → Oracle × Nat
  | 0 => (fun _ => false, 0)
  | s + 1 =>
      let prev := par2DiagStage s
      par2DiagStep s prev.1 prev.2

/-- Limit oracle separating deterministic `P^{A[2]}_{||}` from deterministic `P^{A[2]}` via
`adaptive2Lang`. -/
noncomputable def par2SepOracle (w : Word) : Bool :=
  (par2DiagStage w.length).1 w

private theorem par2DiagStep_props (s : Nat) (A : Oracle) (B : Nat) :
    B + 1 ≤ (par2DiagStep s A B).2 ∧
    (∀ u : Word, u.length ≤ B → (par2DiagStep s A B).1 u = A u) ∧
    (∀ u : Word, (par2DiagStep s A B).2 < u.length → (par2DiagStep s A B).1 u = A u) := by
  have hxlen : (List.replicate (B + 1) true).length = B + 1 := List.length_replicate
  have hpFlen : (pairWord (List.replicate (B + 1) true) [false]).length = 2 * (B + 1) + 2 := by
    rw [pairWord_length, hxlen, List.length_singleton]
  have hpTlen : (pairWord (List.replicate (B + 1) true) [true]).length = 2 * (B + 1) + 2 := by
    rw [pairWord_length, hxlen, List.length_singleton]
  have hne_of_len : ∀ {u v : Word}, u.length ≠ v.length → u ≠ v := fun h heq => h (heq ▸ rfl)
  dsimp only [par2DiagStep]
  split_ifs with hM hF hrunF hT hrunT hrunX
  · exact ⟨by omega, fun _ _ => rfl, fun _ _ => rfl⟩
  · refine ⟨by omega, fun u hu => ?_, fun u hu => ?_⟩
    · exact updateOracle_ne _ (hne_of_len (by omega)) true
    · exact updateOracle_ne _ (hne_of_len (by omega)) true
  · refine ⟨by omega, fun u hu => ?_, fun u hu => ?_⟩
    · exact updateOracle_ne _ (hne_of_len (by omega)) true
    · exact updateOracle_ne _ (hne_of_len (by omega)) true
  · refine ⟨by omega, fun u hu => ?_, fun u hu => ?_⟩
    · dsimp only
      rw [updateOracle_ne _ (hne_of_len (by omega)), updateOracle_ne _ (hne_of_len (by omega))]
    · dsimp only
      rw [updateOracle_ne _ (hne_of_len (by omega)), updateOracle_ne _ (hne_of_len (by omega))]
  · refine ⟨by omega, fun u hu => ?_, fun u hu => ?_⟩
    · exact updateOracle_ne _ (hne_of_len (by omega)) true
    · exact updateOracle_ne _ (hne_of_len (by omega)) true
  · refine ⟨by omega, fun u hu => ?_, fun u hu => ?_⟩
    · dsimp only
      rw [updateOracle_ne _ (hne_of_len (by omega)), updateOracle_ne _ (hne_of_len (by omega))]
    · dsimp only
      rw [updateOracle_ne _ (hne_of_len (by omega)), updateOracle_ne _ (hne_of_len (by omega))]
  · exact ⟨le_rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem par2DiagStage_bound_ge (t : Nat) : t ≤ (par2DiagStage t).2 := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
      have h := (par2DiagStep_props t (par2DiagStage t).1 (par2DiagStage t).2).1
      change t + 1 ≤ (par2DiagStep t (par2DiagStage t).1 (par2DiagStage t).2).2
      omega

private theorem par2DiagStage_bound_mono {t₁ t₂ : Nat} (h : t₁ ≤ t₂) :
    (par2DiagStage t₁).2 ≤ (par2DiagStage t₂).2 := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
      have hstep := (par2DiagStep_props m (par2DiagStage m).1 (par2DiagStage m).2).1
      change (par2DiagStage t₁).2 ≤ (par2DiagStep m (par2DiagStage m).1 (par2DiagStage m).2).2
      omega

private theorem par2DiagStage_false_above (t : Nat) {u : Word} (hu : (par2DiagStage t).2 < u.length) :
    (par2DiagStage t).1 u = false := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have hprops := par2DiagStep_props t (par2DiagStage t).1 (par2DiagStage t).2
      have hgt : (par2DiagStage t).2 < u.length := by
        change (par2DiagStep t (par2DiagStage t).1 (par2DiagStage t).2).2 < u.length at hu
        omega
      change (par2DiagStep t (par2DiagStage t).1 (par2DiagStage t).2).1 u = false
      rw [hprops.2.2 u hu]
      exact ih hgt

private theorem par2DiagStage_stable {t₁ t₂ : Nat} (h : t₁ ≤ t₂) {u : Word}
    (hu : u.length ≤ (par2DiagStage t₁).2) :
    (par2DiagStage t₂).1 u = (par2DiagStage t₁).1 u := by
  induction h with
  | refl => rfl
  | @step m hm ih =>
      have hprops := par2DiagStep_props m (par2DiagStage m).1 (par2DiagStage m).2
      have hle : u.length ≤ (par2DiagStage m).2 := le_trans hu (par2DiagStage_bound_mono hm)
      change (par2DiagStep m (par2DiagStage m).1 (par2DiagStage m).2).1 u = (par2DiagStage t₁).1 u
      rw [hprops.2.1 u hle]
      exact ih

/-- On every string of length at most `(par2DiagStage t).2`, `par2SepOracle` agrees identically
with `(par2DiagStage t).1`. -/
theorem par2SepOracle_eq_stage (t : Nat) {u : Word} (hu : u.length ≤ (par2DiagStage t).2) :
    par2SepOracle u = (par2DiagStage t).1 u := by
  unfold par2SepOracle
  by_cases hle : u.length ≤ t
  · exact (par2DiagStage_stable hle (par2DiagStage_bound_ge u.length)).symm
  · exact par2DiagStage_stable (Nat.le_of_not_ge hle) hu

/-- Every `DetParOracleMach 2` fails to decide `adaptive2Lang par2SepOracle`. -/
theorem par2SepOracle_spoils_detPar2 (M : DetParOracleMach 2) :
    ∃ x : Word, M.run par2SepOracle x ≠ adaptive2Lang par2SepOracle x := by
  let s := detPar2ToNat M
  let A := (par2DiagStage s).1
  let B := (par2DiagStage s).2
  let x := List.replicate (B + 1) true
  let pF := pairWord x [false]
  let pT := pairWord x [true]
  let q0 := M.queries x 0
  let q1 := M.queries x 1
  let B' := max (2 * (B + 1) + 2) (max q0.length q1.length)
  have hxlen : x.length = B + 1 := List.length_replicate
  have hpFlen : pF.length = 2 * (B + 1) + 2 := by
    rw [pairWord_length, hxlen, List.length_singleton]
  have hpTlen : pT.length = 2 * (B + 1) + 2 := by
    rw [pairWord_length, hxlen, List.length_singleton]
  have hAx : A x = false := par2DiagStage_false_above s (by omega)
  have hApF : A pF = false := par2DiagStage_false_above s (by omega)
  have hApT : A pT = false := par2DiagStage_false_above s (by omega)
  obtain ⟨hpFx, hpTx, hpFT⟩ := adaptive2_probes_pairwise_ne x
  have hstep : par2DiagStage (s + 1) =
      (if pF ≠ q0 ∧ pF ≠ q1 then
          if M.run A x = true then (A, B') else (updateOracle A pF true, B')
        else if pT ≠ q0 ∧ pT ≠ q1 then
          let A1 := updateOracle A x true
          if M.run A1 x = true then (A1, B') else (updateOracle A1 pT true, B')
        else
          let A1 := updateOracle A pT true
          if M.run A1 x = true then (A1, B') else (updateOracle A1 x true, B')) := by
    change par2DiagStep s A B = _
    dsimp only [par2DiagStep]
    have hM' : ∃ M' : DetParOracleMach 2, detPar2ToNat M' = s := ⟨M, rfl⟩
    have hch' : Classical.choose hM' = M := detPar2ToNat_injective (Classical.choose_spec hM')
    simp only [hM', ↓reduceDIte, hch']
    rfl
  have hB' : B' = (par2DiagStage (s + 1)).2 := by
    rw [hstep]; dsimp only; split_ifs <;> rfl
  have hagree_x : par2SepOracle x = (par2DiagStage (s + 1)).1 x :=
    par2SepOracle_eq_stage (s + 1) (by rw [← hB']; omega)
  have hagree_pF : par2SepOracle pF = (par2DiagStage (s + 1)).1 pF :=
    par2SepOracle_eq_stage (s + 1) (by rw [← hB']; omega)
  have hagree_pT : par2SepOracle pT = (par2DiagStage (s + 1)).1 pT :=
    par2SepOracle_eq_stage (s + 1) (by rw [← hB']; omega)
  have hrun_eq : M.run par2SepOracle x = M.run (par2DiagStage (s + 1)).1 x := by
    refine M.run_congr fun i => ?_
    rcases i with ⟨v, hv⟩
    match v with
    | 0 => exact par2SepOracle_eq_stage (s + 1) (by rw [← hB']; exact le_trans (le_max_left _ _) (le_max_right _ _))
    | 1 => exact par2SepOracle_eq_stage (s + 1) (by rw [← hB']; exact le_trans (le_max_right _ _) (le_max_right _ _))
  have had_eq : adaptive2Lang par2SepOracle x = adaptive2Lang (par2DiagStage (s + 1)).1 x := by
    unfold adaptive2Lang
    rw [hagree_x]
    cases (par2DiagStage (s + 1)).1 x
    · exact hagree_pF
    · exact hagree_pT
  have hcongr_not_q : ∀ (C : Oracle) (u : Word) (b : Bool), u ≠ q0 → u ≠ q1 →
      M.run (updateOracle C u b) x = M.run C x := by
    intro C u b h0 h1
    refine M.run_congr fun i => ?_
    rcases i with ⟨v, hv⟩
    match v with
    | 0 => exact updateOracle_ne C h0.symm b
    | 1 => exact updateOracle_ne C h1.symm b
  refine ⟨x, ?_⟩
  rw [hrun_eq, had_eq]
  by_cases hF : pF ≠ q0 ∧ pF ≠ q1
  · by_cases hrun : M.run A x = true
    · have hA' : (par2DiagStage (s + 1)).1 = A := by rw [hstep]; simp [hF, hrun]
      rw [hA', hrun]
      have had0 : adaptive2Lang A x = false := by
        unfold adaptive2Lang; rw [hAx]; exact hApF
      rw [had0]; decide
    · have hA' : (par2DiagStage (s + 1)).1 = updateOracle A pF true := by
        rw [hstep]; simp [hF, hrun]
      rw [hA', hcongr_not_q A pF true hF.1 hF.2]
      have had' : adaptive2Lang (updateOracle A pF true) x = true := by
        unfold adaptive2Lang
        rw [updateOracle_ne A hpFx.symm true, hAx]
        exact updateOracle_self A pF true
      rw [had']
      exact hrun
  · by_cases hT : pT ≠ q0 ∧ pT ≠ q1
    · let A1 := updateOracle A x true
      by_cases hrun : M.run A1 x = true
      · have hA' : (par2DiagStage (s + 1)).1 = A1 := by rw [hstep]; simp [hF, hT, hrun, A1]
        rw [hA', hrun]
        have had0 : adaptive2Lang A1 x = false := by
          unfold adaptive2Lang
          have h1 : A1 x = true := updateOracle_self A x true
          rw [h1]
          change updateOracle A x true pT = false
          rw [updateOracle_ne A hpTx true]
          exact hApT
        rw [had0]; decide
      · have hA' : (par2DiagStage (s + 1)).1 = updateOracle A1 pT true := by
          rw [hstep]; simp [hF, hT, hrun, A1]
        rw [hA', hcongr_not_q A1 pT true hT.1 hT.2]
        have had' : adaptive2Lang (updateOracle A1 pT true) x = true := by
          unfold adaptive2Lang
          rw [updateOracle_ne A1 hpTx.symm true]
          have h1 : A1 x = true := updateOracle_self A x true
          rw [h1]
          exact updateOracle_self A1 pT true
        rw [had']
        exact hrun
    · have hx_ne : x ≠ q0 ∧ x ≠ q1 := by
        have hFmem : pF = q0 ∨ pF = q1 := by
          by_cases h0 : pF = q0
          · exact Or.inl h0
          · by_cases h1 : pF = q1
            · exact Or.inr h1
            · exact absurd ⟨h0, h1⟩ hF
        have hTmem : pT = q0 ∨ pT = q1 := by
          by_cases h0 : pT = q0
          · exact Or.inl h0
          · by_cases h1 : pT = q1
            · exact Or.inr h1
            · exact absurd ⟨h0, h1⟩ hT
        rcases hFmem with hFq | hFq <;> rcases hTmem with hTq | hTq
        · exact absurd (hFq.trans hTq.symm) hpFT
        · rw [← hFq, ← hTq]; exact ⟨hpFx.symm, hpTx.symm⟩
        · rw [← hTq, ← hFq]; exact ⟨hpTx.symm, hpFx.symm⟩
        · exact absurd (hFq.trans hTq.symm) hpFT
      let A1 := updateOracle A pT true
      by_cases hrun : M.run A1 x = true
      · have hA' : (par2DiagStage (s + 1)).1 = A1 := by rw [hstep]; simp [hF, hT, hrun, A1]
        rw [hA', hrun]
        have had0 : adaptive2Lang A1 x = false := by
          unfold adaptive2Lang
          have h1 : A1 x = false := by
            change updateOracle A pT true x = false
            rw [updateOracle_ne A hpTx.symm true]; exact hAx
          rw [h1]
          change updateOracle A pT true pF = false
          rw [updateOracle_ne A hpFT true]; exact hApF
        rw [had0]; decide
      · have hA' : (par2DiagStage (s + 1)).1 = updateOracle A1 x true := by
          rw [hstep]; simp [hF, hT, hrun, A1]
        rw [hA', hcongr_not_q A1 x true hx_ne.1 hx_ne.2]
        have had' : adaptive2Lang (updateOracle A1 x true) x = true := by
          unfold adaptive2Lang
          rw [updateOracle_self A1 x true]
          change updateOracle A1 x true pT = true
          rw [updateOracle_ne A1 hpTx true]
          exact updateOracle_self A pT true
        rw [had']
        exact hrun

/-- Under `par2SepOracle`, `adaptive2Lang par2SepOracle` lies outside `P^{par2SepOracle[2]}_{||}`. -/
theorem adaptive2Lang_not_in_pParQuery_two :
    ¬ InPParQuery par2SepOracle 2 (adaptive2Lang par2SepOracle) := by
  rintro ⟨M, hM⟩
  obtain ⟨x, hx⟩ := par2SepOracle_spoils_detPar2 M
  exact hx (hM x)

end Par2SepConstruction

/-- **Sharpness Theorem 3 (`bgo89_det_adaptive_vs_parallel_at_two`):**
At `k = 2`, the nondeterministic collapse `NP^{A[2]} = NP^{A[2]}_{||}` strictly fails for
deterministic bounded queries, witnessed in two complementary ways:
1. **Same-Oracle Separation (`P^{A[2]}_{||} ⊊ P^{A[2]}` vs `NP^{A[2]}_{||} = NP^{A[2]}`):**
   Relative to `par2SepOracle`, `adaptive2Lang` lies in `P^{A[2]}` but NOT in `P^{A[2]}_{||}`,
   whereas `NP^{A[2]}` and `NP^{A[2]}_{||}` coincide identically for the exact same oracle.
2. **Exponential Census Advantage (`2^2 - 1 = 3 > 2`):**
   `2` adaptive queries to `censusThreshOracle A` decide `Odd_3^A` (resolving `3` parallel queries
   via binary search), whereas relative to `diagOracle`, `Odd_3^{diagOracle}` lies outside
   `P^{diagOracle[2]}_{||}` (and even outside `NP^{diagOracle[2]}`). -/
theorem bgo89_det_adaptive_vs_parallel_at_two :
    (∃ A : Oracle,
      (∀ L : Lang, InPParQuery A 2 L → InPQuery A 2 L) ∧
      (InPQuery A 2 (adaptive2Lang A) ∧ ¬ InPParQuery A 2 (adaptive2Lang A)) ∧
      (∀ L : Lang, InNPQuery A 2 L ↔ InNPParQuery A 2 L)) ∧
    (∀ A : Oracle, InPQuery (censusThreshOracle A) 2 (oddTupleLang A 3)) ∧
    ¬ InPParQuery diagOracle 2 (oddTupleLang diagOracle 3) := by
  refine ⟨⟨par2SepOracle,
      fun _ hL => inPParQuery_subset_inPQuery hL,
      ⟨adaptive2Lang_in_pQuery_two par2SepOracle, adaptive2Lang_not_in_pParQuery_two⟩,
      bgo89_np_parallel_vs_adaptive par2SepOracle 2⟩,
    fun A => bgo89_det_k_adaptive_decides_odd_2powk_minus_1 A 2,
    fun hPar => oddTupleLang_not_in_npQuery_diagOracle 2
      (inPQuery_subset_inNPQuery (inPParQuery_subset_inPQuery hPar))⟩

/-! ## Section 4: Executable `decide`-Checked Finite Witnesses -/

/-- Finite 2-query branching adaptive machine over `Fin 8`:
reads a 1-bit witness `w : Bool`, queries `q₀(w) := if w then 1 else 0`, then adaptively queries
`q₁(w, b₀) := 2 + 2 * (if w then 1 else 0) + (if b₀ then 1 else 0)`, and accepts iff
`b₀ != b₁` (XOR of the two oracle answers). -/
def finAdaptiveQuery0 (w : Bool) : Fin 8 :=
  if w then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- Second (adaptive) query of the finite 2-query branching machine over `Fin 8`. -/
def finAdaptiveQuery1 (w b0 : Bool) : Fin 8 :=
  match w, b0 with
  | false, false => ⟨2, by decide⟩
  | false, true => ⟨3, by decide⟩
  | true, false => ⟨4, by decide⟩
  | true, true => ⟨5, by decide⟩

/-- Exact adaptive 2-query `NP` acceptance predicate over `Fin 8` for a finite oracle `O`. -/
def finAdaptiveAccepts (O : Fin 8 → Bool) : Bool :=
  decide (∃ w : Bool,
    let b0 := O (finAdaptiveQuery0 w)
    let b1 := O (finAdaptiveQuery1 w b0)
    xor b0 b1 = true)

/-- Exact non-adaptive 2-parallel guess-and-verify `NP` acceptance predicate over `Fin 8`:
guesses `(w, g0, g1)`, computes the two queries `(q0, q1)` upfront without reading `O`, verifies
both answers in parallel, and checks `xor g0 g1 = true`. -/
def finParallelGuessAccepts (O : Fin 8 → Bool) : Bool :=
  decide (∃ w g0 g1 : Bool,
    O (finAdaptiveQuery0 w) = g0 ∧
    O (finAdaptiveQuery1 w g0) = g1 ∧
    xor g0 g1 = true)

/-- Helper constructing an explicit `Fin 8 → Bool` finite oracle from 8 Boolean answers. -/
def mkFin8Oracle (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Fin 8 → Bool
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1
  | ⟨2, _⟩ => b2
  | ⟨3, _⟩ => b3
  | ⟨4, _⟩ => b4
  | ⟨5, _⟩ => b5
  | ⟨6, _⟩ => b6
  | ⟨7, _⟩ => b7

/-- **Executable Witness 1 (`bgo89_witness1_adaptive_eq_parallel_fin8`):**
On the 2-query adaptive branching machine over `Fin 8`, adaptive `NP^{O[2]}` acceptance and
non-adaptive guess-and-verify `NP^{O[2]}_{||}` acceptance agree identically across ALL
`2^8 = 256` finite oracles `O : Fin 8 → Bool` (verified by `decide`). -/
theorem bgo89_witness1_adaptive_eq_parallel_fin8 :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      let O := mkFin8Oracle b0 b1 b2 b3 b4 b5 b6 b7
      finAdaptiveAccepts O = finParallelGuessAccepts O := by
  decide

/-- Finite parity predicate `Odd_3` on `Fin 3`. -/
def finOdd3 (O : Fin 3 → Bool) : Bool :=
  xor (O ⟨0, by decide⟩) (xor (O ⟨1, by decide⟩) (O ⟨2, by decide⟩))

/-- Finite conjunction predicate `AND_3` on `Fin 3`. -/
def finAnd3 (O : Fin 3 → Bool) : Bool :=
  O ⟨0, by decide⟩ && O ⟨1, by decide⟩ && O ⟨2, by decide⟩

/-- Finite single-coordinate flip on `Fin 3`. -/
def finFlip3 (O : Fin 3 → Bool) (j : Fin 3) : Fin 3 → Bool :=
  fun i => if i = j then !O i else O i

/-- **Executable Witness 2 (`bgo89_witness2_pigeonhole_flip_fin3`):**
For EVERY 2-query path `(q0, q1) : Fin 3 × Fin 3` and EVERY finite oracle `O : Fin 3 → Bool`
(checked over all `3 × 3 × 8 = 72` cases by `decide`), there exists an unqueried index `j : Fin 3`
(`j ≠ q0 ∧ j ≠ q1`) such that flipping `O` at `j` preserves `O` on both queries `q0, q1`,
strictly flips `Odd_3`, and (when `O` is all-`true`) breaks `AND_3` from `true` to `false`. -/
theorem bgo89_witness2_pigeonhole_flip_fin3 :
    ∀ (q0 q1 : Fin 3) (mask : Fin 8),
      let O : Fin 3 → Bool := fun i => Nat.testBit mask.val i.val
      ∃ j : Fin 3,
        j ≠ q0 ∧ j ≠ q1 ∧
        finFlip3 O j q0 = O q0 ∧
        finFlip3 O j q1 = O q1 ∧
        finOdd3 (finFlip3 O j) = !finOdd3 O ∧
        (finAnd3 O = true → finAnd3 (finFlip3 O j) = false) := by
  decide

/-- **Executable Witness 3 (`bgo89_witness3_or4_one_query_fin4`):**
Across ALL `2^4 = 16` finite oracles `O : Fin 4 → Bool`, 4-way disjunction `OR_4(O)` is decided
identically by a single-query `NP^{O[1]}` machine that guesses `i : Fin 4` and queries `O i`
(verified by `decide`). -/
theorem bgo89_witness3_or4_one_query_fin4 :
    ∀ mask : Fin 16,
      let O : Fin 4 → Bool := fun i => Nat.testBit mask.val i.val
      (O ⟨0, by decide⟩ || O ⟨1, by decide⟩ || O ⟨2, by decide⟩ || O ⟨3, by decide⟩) =
        decide (∃ i : Fin 4, O i = true) := by
  decide

/-- Finite 3-bit census count `C_3(O) ∈ {0, 1, 2, 3}` on `Fin 3`. -/
def finCensus3 (O : Fin 3 → Bool) : Nat :=
  (if O ⟨0, by decide⟩ then 1 else 0) +
  (if O ⟨1, by decide⟩ then 1 else 0) +
  (if O ⟨2, by decide⟩ then 1 else 0)

/-- Executable 2-adaptive binary search querying `C_3(O) ≥ 2` first, then `C_3(O) ≥ 3` (if `true`)
or `C_3(O) ≥ 1` (if `false`), recovering the exact 2-bit integer value `C_3(O) ∈ {0, 1, 2, 3}`. -/
def finBinSearch2Adaptive (O : Fin 3 → Bool) : Nat :=
  let b0 := decide (finCensus3 O ≥ 2)
  let t1 := if b0 then 3 else 1
  let b1 := decide (finCensus3 O ≥ t1)
  (if b0 then 2 else 0) + (if b1 then 1 else 0)

/-- **Executable Witness 4 (`bgo89_witness4_binsearch_2adaptive_3parallel`):**
Across ALL `2^3 = 8` truth assignments on `{0, 1}³`, 2 adaptive census-threshold queries recover
the exact 3-query census count `C_3(O)` and parity `Odd_3(O)` (verified by `decide`). -/
theorem bgo89_witness4_binsearch_2adaptive_3parallel :
    ∀ mask : Fin 8,
      let O : Fin 3 → Bool := fun i => Nat.testBit mask.val i.val
      finBinSearch2Adaptive O = finCensus3 O ∧
      decide (finBinSearch2Adaptive O % 2 = 1) = finOdd3 O := by
  decide

/-- Finite 2-adaptive pointer-chasing function on `Fin 3`: query `0`, then query `1` (if `false`)
or `2` (if `true`). -/
def finPointerChase2 (O : Fin 3 → Bool) : Bool :=
  if O ⟨0, by decide⟩ then O ⟨2, by decide⟩ else O ⟨1, by decide⟩

/-- **Executable Witness 5 (`bgo89_witness5_pointer_chase_separates_2par_fin3`):**
For EVERY static pair of parallel queries `(q0, q1) : Fin 3 × Fin 3` and EVERY post-processing
truth table `f : Bool → Bool → Bool`, there exists a finite oracle `O : Fin 3 → Bool` on which
`f (O q0) (O q1) ≠ finPointerChase2 O` — directly witnessing the finite combinatorial core of
`P^{A[2]}_{||} ⊊ P^{A[2]}` (verified by `decide`). -/
theorem bgo89_witness5_pointer_chase_separates_2par_fin3 :
    ∀ (q0 q1 : Fin 3) (fmask : Fin 16),
      let f : Bool → Bool → Bool := fun a b =>
        Nat.testBit fmask.val ((if a then 2 else 0) + (if b then 1 else 0))
      ∃ mask : Fin 8,
        let O : Fin 3 → Bool := fun i => Nat.testBit mask.val i.val
        f (O q0) (O q1) ≠ finPointerChase2 O := by
  decide

end PNP.BGO89
