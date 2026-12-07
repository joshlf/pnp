/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BCEIPBlackBoxLonelyCore

/-!
# Black-Box `PLS ⊈ PPP` Separation via Split-Activity Sink-of-DAG (`SoD`)

This module formalizes an unconditional black-box separation `PLS ⊈ PPP` (and hence `PLS ⊈ PPADS`,
`PLS ⊈ PPAD`, `PLS ⊈ PWPP`) in the decision-tree `QueryTFNP` model (Göös–Hollender–Jain–Maystre–
Pires–Robere–Tao *FOCS* 2022 / *JACM* 2024 Theorem 1 & Section 8.2; Bonacina–Thapen *ECCC*
TR22-089, 2022):

1. **Split-Activity Sink-of-DAG Family (`sodProblem n`) & `InPLS` Witness (`sod_in_pls`):**
   Defines `sodProblem n` on the `sodSide n × sodSide n` grid (`sodSide n = (sodSub n)²`,
   `sodSub n = n + 32`), separating each node's activity query `(r, c, true)` (`= 1` iff active)
   from its successor-column query `(r, c, false)`. Row-major embedding into `iterProblem` yields a
   depth-2 reduction (`sod_in_pls : InPLS sodProblem`).
2. **`SAQueryDomain` with `NoJunta` (`sodSAQueryDomain`):**
   Constructs `sodSAAxioms n` (one-hot query totality, mutual-exclusion conflicts, and non-sink
   polynomial inequalities) and a choice-free `SAQueryDomain` satisfying `NoJunta`.
3. **Purely Rational `Ω(√sub)` `1/2-NS` Bound & `1.4^{sub}` Iterative Stage Lower Bound:**
   Via swap-involution averaging over row permutations (`SoPL_sub`), Minsky–Papert symmetrization
   over `ℚ`, and quadratic-node Lagrange interpolation (`poly_lagrange_or_bound`), establishes
   that every `SAPolyProof (sodSAAxioms n)` of polylogarithmic degree requires conical junta sum
   at least `(7 / 5) ^ (sodSub n) - 1`.
4. **GHJMPRT Lemma 13 Glueability Compiler (`sod_glueable_to_sinkOfLine`) & `sod_not_in_ppp`:**
   Completes any `Pigeon` reduction of `sodProblem n` to satisfy `GlueablePigeonSpec`, compiles it
   to `SinkOfLine` via `glueable_pigeon_to_sinkOfLine` and `SAPolyProof` via
   `queryRed_to_sinkOfLine_yields_bounded_saPoly`, and derives `sod_not_in_ppp : ¬ InPPP sodProblem`.
-/

set_option maxHeartbeats 1600000

namespace PNP.BCEIPTFNP

open PNP.QueryTFNP
open PNP.QueryTFNPBridge
open PNP.FiniteSearch
open PNP.SATCertificate
open PNP.PigeonholeTreeResolution
open PNP.SheraliAdamsCore
open PNP.SheraliAdamsPHPLowerBound
open PNP.PolynomialCalculusPHP
open PNP.IdealProofSystem
open PNP.DAGResolutionWidthSize
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append)

/-! ## Section 1: Split-Activity Sink-of-DAG (`sodProblem`) & `InPLS` Witness -/

/-- Subgrid dimension `n + 32` for `sodProblem n`. -/
def sodSub (n : Nat) : Nat := n + 32

/-- Full grid side length `(sodSub n) * (sodSub n)` for `sodProblem n`. -/
def sodSide (n : Nat) : Nat := sodSub n * sodSub n

/-- Lower bound `32 ≤ sodSub n`. -/
theorem sodSub_ge (n : Nat) : 32 ≤ sodSub n := by
  dsimp only [sodSub]; omega

/-- Lower bound `1024 ≤ sodSide n`. -/
theorem sodSide_ge (n : Nat) : 1024 ≤ sodSide n := by
  have hs := sodSub_ge n
  dsimp only [sodSide]
  nlinarith

/-- Queries of `sodProblem n`: `(r, c, true)` queries activity bit; `(r, c, false)` queries
the successor column `Fin (sodSide n)`. -/
abbrev sodQ (n : Nat) := Fin (sodSide n) × Fin (sodSide n) × Bool

/-- Answer alphabet `Fin (sodSide n)` of `sodProblem n` (`1` means active for `act` queries). -/
abbrev sodAns (n : Nat) := Fin (sodSide n)

/-- Activity predicate on node `(r, c)` of `sodProblem n`: active iff query `(r, c, true)` returns
`1`. -/
def sodAct {n : Nat} (x : sodQ n → sodAns n) (r c : Fin (sodSide n)) : Bool :=
  decide ((x (r, c, true)).val = 1)

/-- Successor column of node `(r, c)` in `sodProblem n`. -/
def sodSucc {n : Nat} (x : sodQ n → sodAns n) (r c : Fin (sodSide n)) : Fin (sodSide n) :=
  x (r, c, false)

/-- Verification predicate for a candidate sink `(r, c)` in `sodProblem n`:
either `(0, 0)` is inactive, or `(r, c)` is active on the last row, or `(r, c)` is active and its
successor `(r + 1, sodSucc x r c)` is inactive. -/
def sodVerify (n : Nat) (x : sodQ n → sodAns n) (u : Fin (sodSide n) × Fin (sodSide n)) : Bool :=
  let r := u.1
  let c := u.2
  let srcDead := decide (r.val = 0 ∧ c.val = 0) && !sodAct x r c
  let sink :=
    if hr : r.val + 1 < sodSide n then
      sodAct x r c && !sodAct x ⟨r.val + 1, hr⟩ (sodSucc x r c)
    else
      sodAct x r c
  srcDead || sink

private theorem sod_walk_sink (n : Nat) (x : sodQ n → sodAns n) :
    ∀ (k : Nat) (r c : Fin (sodSide n)),
      sodSide n - 1 - r.val ≤ k → sodAct x r c = true →
      ∃ u : Fin (sodSide n) × Fin (sodSide n), sodVerify n x u = true := by
  intro k
  induction k with
  | zero =>
    intro r c hk ha
    have hlast : r.val + 1 = sodSide n := by
      have := r.isLt
      omega
    have hnot : ¬ (r.val + 1 < sodSide n) := by omega
    refine ⟨(r, c), ?_⟩
    simp [sodVerify, hnot, ha]
  | succ k ih =>
    intro r c hk ha
    by_cases hr : r.val + 1 < sodSide n
    · cases hnext : sodAct x ⟨r.val + 1, hr⟩ (sodSucc x r c) with
      | false =>
        refine ⟨(r, c), ?_⟩
        simp [sodVerify, hr, ha, hnext]
      | true =>
        exact ih ⟨r.val + 1, hr⟩ (sodSucc x r c) (by dsimp; omega) hnext
    · refine ⟨(r, c), ?_⟩
      simp [sodVerify, hr, ha]

/-- Every total oracle for `sodProblem n` admits a verified sink. -/
theorem sod_total (n : Nat) (x : sodQ n → sodAns n) :
    ∃ u : Fin (sodSide n) × Fin (sodSide n), sodVerify n x u = true := by
  have hpos : 0 < sodSide n := lt_of_lt_of_le (by omega) (sodSide_ge n)
  let z : Fin (sodSide n) := ⟨0, hpos⟩
  cases ha : sodAct x z z with
  | false =>
    refine ⟨(z, z), ?_⟩
    simp [sodVerify, z, ha]
  | true =>
    exact sod_walk_sink n x (sodSide n) z z (by omega) ha

/-- Canonical split-activity Sink-of-DAG total search problem `sodProblem n`. -/
def sodProblem (n : Nat) : QueryTFNPProblem where
  Q := sodQ n
  Ans := sodAns n
  Sol := Fin (sodSide n) × Fin (sodSide n)
  Verify x u := sodVerify n x u = true
  total := sod_total n

instance (n : Nat) : DecidableEq (sodProblem n).Q := inferInstanceAs (DecidableEq (sodQ n))
instance (n : Nat) : DecidableEq (sodProblem n).Ans := inferInstanceAs (DecidableEq (sodAns n))

private def sodIterIdx (n : Nat) (r c : Fin (sodSide n)) : Fin (sodSide n * sodSide n + 1) :=
  ⟨r.val * sodSide n + c.val, by
    have hr := r.isLt; have hc := c.isLt
    nlinarith⟩

private def sodToIterQueryDT (n : Nat) (v : Fin (sodSide n * sodSide n + 1)) :
    QueryDT (sodQ n) (sodAns n) (Fin (sodSide n * sodSide n + 1)) :=
  let S := sodSide n
  let hS : 0 < S := lt_of_lt_of_le (by omega) (sodSide_ge n)
  if hv : v.val < S * S then
    let r : Fin S := ⟨v.val / S, Nat.div_lt_of_lt_mul (by simpa [S] using hv)⟩
    let c : Fin S := ⟨v.val % S, Nat.mod_lt v.val hS⟩
    .branch (r, c, true) fun actAns =>
      if actAns.val = 1 then
        if hr : r.val + 1 < S then
          .branch (r, c, false) fun c' => .leaf (sodIterIdx n ⟨r.val + 1, hr⟩ c')
        else
          .leaf ⟨S * S, Nat.lt_succ_self _⟩
      else
        .leaf v
  else
    .leaf v

private theorem sodToIterQueryDT_depth (n : Nat) (v : Fin (sodSide n * sodSide n + 1)) :
    (sodToIterQueryDT n v).DepthLe 2 := by
  dsimp only [sodToIterQueryDT]
  by_cases hv : v.val < sodSide n * sodSide n
  · simp only [hv, ↓reduceDIte]
    intro a
    by_cases ha : a.val = 1
    · simp only [ha, ↓reduceIte]
      by_cases hr : v.val / sodSide n + 1 < sodSide n
      · simp only [hr, ↓reduceDIte]
        intro _; trivial
      · simp only [hr, ↓reduceDIte]; trivial
    · simp only [ha, ↓reduceIte]; trivial
  · simp only [hv, ↓reduceDIte]; trivial

private theorem sodToIterQueryDT_eval (n : Nat) (x : sodQ n → sodAns n)
    (v : Fin (sodSide n * sodSide n + 1)) :
    (sodToIterQueryDT n v).eval x =
      if hv : v.val < sodSide n * sodSide n then
        let S := sodSide n
        let hS : 0 < S := lt_of_lt_of_le (by omega) (sodSide_ge n)
        let r : Fin S := ⟨v.val / S, Nat.div_lt_of_lt_mul (by simpa [S] using hv)⟩
        let c : Fin S := ⟨v.val % S, Nat.mod_lt v.val hS⟩
        if (x (r, c, true)).val = 1 then
          if hr : r.val + 1 < S then
            sodIterIdx n ⟨r.val + 1, hr⟩ (x (r, c, false))
          else
            ⟨S * S, Nat.lt_succ_self _⟩
        else v
      else v := by
  dsimp only [sodToIterQueryDT]
  by_cases hv : v.val < sodSide n * sodSide n
  · simp only [hv, ↓reduceDIte, QueryDT.eval]
    split_ifs <;> rfl
  · simp only [hv, ↓reduceDIte, QueryDT.eval]

private theorem sodSide_pos (n : Nat) : 0 < sodSide n :=
  lt_of_lt_of_le (by omega) (sodSide_ge n)

private theorem sodIterIdx_div_mod (n : Nat) (r c : Fin (sodSide n)) :
    (sodIterIdx n r c).val < sodSide n * sodSide n ∧
    (sodIterIdx n r c).val / sodSide n = r.val ∧
    (sodIterIdx n r c).val % sodSide n = c.val := by
  have hS := sodSide_pos n
  dsimp only [sodIterIdx]
  have hlt : r.val * sodSide n + c.val < sodSide n * sodSide n := by
    have hr := r.isLt; have hc := c.isLt
    calc r.val * sodSide n + c.val < r.val * sodSide n + sodSide n := Nat.add_lt_add_left hc _
      _ = (r.val + 1) * sodSide n := by ring
      _ ≤ sodSide n * sodSide n := Nat.mul_le_mul_right (sodSide n) hr
  have hdiv : (r.val * sodSide n + c.val) / sodSide n = r.val := by
    rw [show r.val * sodSide n + c.val = c.val + sodSide n * r.val by ring,
      Nat.add_mul_div_left _ _ hS, Nat.div_eq_of_lt c.isLt, Nat.zero_add]
  have hmod : (r.val * sodSide n + c.val) % sodSide n = c.val := by
    rw [show r.val * sodSide n + c.val = c.val + sodSide n * r.val by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.isLt]
  exact ⟨hlt, hdiv, hmod⟩

private theorem sodToIterQueryDT_eval_idx (n : Nat) (x : sodQ n → sodAns n)
    (r c : Fin (sodSide n)) :
    (sodToIterQueryDT n (sodIterIdx n r c)).eval x =
      if (x (r, c, true)).val = 1 then
        if hr : r.val + 1 < sodSide n then
          sodIterIdx n ⟨r.val + 1, hr⟩ (x (r, c, false))
        else
          ⟨sodSide n * sodSide n, Nat.lt_succ_self _⟩
      else sodIterIdx n r c := by
  obtain ⟨hv, hdiv, hmod⟩ := sodIterIdx_div_mod n r c
  rw [sodToIterQueryDT_eval]
  simp only [hv, ↓reduceDIte]
  have hr_eq : (⟨(sodIterIdx n r c).val / sodSide n, Nat.div_lt_of_lt_mul hv⟩ : Fin (sodSide n)) = r :=
    Fin.ext hdiv
  have hc_eq : (⟨(sodIterIdx n r c).val % sodSide n, Nat.mod_lt _ (sodSide_pos n)⟩ :
      Fin (sodSide n)) = c :=
    Fin.ext hmod
  have hqT : (⟨(sodIterIdx n r c).val / sodSide n, Nat.div_lt_of_lt_mul hv⟩,
      ⟨(sodIterIdx n r c).val % sodSide n, Nat.mod_lt _ (sodSide_pos n)⟩, true) =
      ((r, c, true) : sodQ n) := by
    rw [hr_eq, hc_eq]
  have hqF : (⟨(sodIterIdx n r c).val / sodSide n, Nat.div_lt_of_lt_mul hv⟩,
      ⟨(sodIterIdx n r c).val % sodSide n, Nat.mod_lt _ (sodSide_pos n)⟩, false) =
      ((r, c, false) : sodQ n) := by
    rw [hr_eq, hc_eq]
  rw [hqT, hqF]
  by_cases h1 : (x (r, c, true)).val = 1
  · simp only [h1, ↓reduceIte]
    by_cases hr : r.val + 1 < sodSide n
    · have hr' : (⟨(sodIterIdx n r c).val / sodSide n, Nat.div_lt_of_lt_mul hv⟩ : Fin (sodSide n)).val + 1 <
          sodSide n := by
        simpa [hdiv] using hr
      simp only [hr, hr', ↓reduceDIte]
      refine Fin.ext ?_
      dsimp only [sodIterIdx]
      dsimp only [sodIterIdx] at hdiv
      rw [hdiv]
    · have hr' : ¬ ((⟨(sodIterIdx n r c).val / sodSide n, Nat.div_lt_of_lt_mul hv⟩ :
          Fin (sodSide n)).val + 1 < sodSide n) := by
        simpa [hdiv] using hr
      simp only [hr, hr', ↓reduceDIte]
  · simp only [h1, ↓reduceIte]

private theorem sodToIterQueryDT_eval_ge (n : Nat) (x : sodQ n → sodAns n)
    (v : Fin (sodSide n * sodSide n + 1)) (hv : ¬ v.val < sodSide n * sodSide n) :
    (sodToIterQueryDT n v).eval x = v := by
  rw [sodToIterQueryDT_eval]
  simp only [hv, ↓reduceDIte]

private theorem sod_iter_sound_aux (n : Nat) (x : sodQ n → sodAns n)
    (vFin : Fin (sodSide n * sodSide n + 1))
    (hverify : iterVerify (fun w => (sodToIterQueryDT n w).eval x) vFin = true) :
    sodVerify n x ((if hv : vFin.val < sodSide n * sodSide n then
      QueryDT.leaf (⟨vFin.val / sodSide n, Nat.div_lt_of_lt_mul hv⟩,
        ⟨vFin.val % sodSide n, Nat.mod_lt vFin.val (sodSide_pos n)⟩)
      else QueryDT.leaf ((⟨0, sodSide_pos n⟩, ⟨0, sodSide_pos n⟩) :
        Fin (sodSide n) × Fin (sodSide n))).eval x) = true := by
  have hS : 0 < sodSide n := sodSide_pos n
  let f : Fin (sodSide n * sodSide n + 1) → Fin (sodSide n * sodSide n + 1) :=
    fun w => (sodToIterQueryDT n w).eval x
  unfold iterVerify at hverify
  rcases of_decide_eq_true hverify with ⟨hv0, hf0⟩ | ⟨hlt, hle⟩
  · have hvlt : vFin.val < sodSide n * sodSide n := by
      rw [hv0]; exact Nat.mul_pos hS hS
    let z : Fin (sodSide n) := ⟨0, hS⟩
    have h0idx : (0 : Fin (sodSide n * sodSide n + 1)) = sodIterIdx n z z :=
      Fin.ext (by simp [sodIterIdx, z])
    have hsol_eval : ((if hv : vFin.val < sodSide n * sodSide n then
        QueryDT.leaf (⟨vFin.val / sodSide n, Nat.div_lt_of_lt_mul hv⟩,
          ⟨vFin.val % sodSide n, Nat.mod_lt vFin.val hS⟩)
        else QueryDT.leaf ((z, z) : Fin (sodSide n) × Fin (sodSide n))) :
        QueryDT (sodQ n) (sodAns n) (Fin (sodSide n) × Fin (sodSide n))).eval x = (z, z) := by
      simp only [hvlt, ↓reduceDIte, QueryDT.eval]
      ext <;> simp [hv0, z]
    rw [hsol_eval]
    have hact0 : (x (z, z, true)).val ≠ 1 := by
      intro h1
      have hf0_ev : f 0 = _ := h0idx ▸ sodToIterQueryDT_eval_idx n x z z
      have hr1 : z.val + 1 < sodSide n := by have := sodSide_ge n; dsimp only [z]; omega
      have hf0_val : (f 0).val = 0 := congrArg Fin.val hf0
      rw [hf0_ev] at hf0_val
      simp only [h1, hr1, ↓reduceIte, ↓reduceDIte, sodIterIdx, z] at hf0_val
      omega
    have hs0 : sodAct x z z = false := by simp [sodAct, hact0]
    simp [sodVerify, z, hs0]
  · have hvlt : vFin.val < sodSide n * sodSide n := by
      by_contra hge
      have hfv : f vFin = vFin := sodToIterQueryDT_eval_ge n x vFin hge
      change vFin.val < (f vFin).val at hlt
      rw [hfv] at hlt
      exact Nat.lt_irrefl _ hlt
    let r0 : Fin (sodSide n) := ⟨vFin.val / sodSide n, Nat.div_lt_of_lt_mul hvlt⟩
    let c0 : Fin (sodSide n) := ⟨vFin.val % sodSide n, Nat.mod_lt vFin.val hS⟩
    have hv_idx : vFin = sodIterIdx n r0 c0 := by
      refine Fin.ext ?_
      dsimp only [sodIterIdx, r0, c0]
      rw [Nat.mul_comm (vFin.val / sodSide n) (sodSide n)]
      exact (Nat.div_add_mod vFin.val (sodSide n)).symm
    have hsol_eval : ((if hv : vFin.val < sodSide n * sodSide n then
        QueryDT.leaf (r0, c0) else QueryDT.leaf ((⟨0, hS⟩, ⟨0, hS⟩) :
          Fin (sodSide n) × Fin (sodSide n))) :
        QueryDT (sodQ n) (sodAns n) (Fin (sodSide n) × Fin (sodSide n))).eval x = (r0, c0) := by
      simp [hvlt, r0, c0, QueryDT.eval]
    rw [hsol_eval]
    have hact0 : (x (r0, c0, true)).val = 1 := by
      by_contra hne
      have hfv : f vFin = vFin := by
        have h := hv_idx ▸ sodToIterQueryDT_eval_idx n x r0 c0
        change f vFin = _ at h
        rw [h]
        simp only [hne, ↓reduceIte]
      change vFin.val < (f vFin).val at hlt
      rw [hfv] at hlt
      exact Nat.lt_irrefl _ hlt
    have hsa0 : sodAct x r0 c0 = true := by simp [sodAct, hact0]
    by_cases hr1 : r0.val + 1 < sodSide n
    · let c' := x (r0, c0, false)
      let nextIdx := sodIterIdx n ⟨r0.val + 1, hr1⟩ c'
      have hfv : f vFin = nextIdx := by
        have h := hv_idx ▸ sodToIterQueryDT_eval_idx n x r0 c0
        change f vFin = _ at h
        rw [h]
        simp only [hact0, hr1, ↓reduceIte, ↓reduceDIte]
        rfl
      have hact1 : (x (⟨r0.val + 1, hr1⟩, c', true)).val ≠ 1 := by
        intro h1
        have hnext_ev : f nextIdx = _ := sodToIterQueryDT_eval_idx n x ⟨r0.val + 1, hr1⟩ c'
        have hle' : (f (f vFin)).val ≤ (f vFin).val := hle
        rw [hfv, hnext_ev] at hle'
        simp only [h1, ↓reduceIte] at hle'
        by_cases hr2 : (⟨r0.val + 1, hr1⟩ : Fin (sodSide n)).val + 1 < sodSide n
        · simp only [hr2, ↓reduceDIte, nextIdx, sodIterIdx] at hle'
          have hc' := c'.isLt
          have : (r0.val + 1) * sodSide n + c'.val <
              ((r0.val + 1) + 1) * sodSide n + (x (⟨r0.val + 1, hr1⟩, c', false)).val := by
            calc (r0.val + 1) * sodSide n + c'.val
                < (r0.val + 1) * sodSide n + sodSide n := Nat.add_lt_add_left hc' _
              _ = (r0.val + 1 + 1) * sodSide n := by ring
              _ ≤ (r0.val + 1 + 1) * sodSide n + _ := Nat.le_add_right _ _
          omega
        · simp only [hr2, ↓reduceDIte, nextIdx, sodIterIdx] at hle'
          have hc' := c'.isLt
          have : (r0.val + 1) * sodSide n + c'.val < sodSide n * sodSide n := by
            calc (r0.val + 1) * sodSide n + c'.val
                < (r0.val + 1) * sodSide n + sodSide n := Nat.add_lt_add_left hc' _
              _ = (r0.val + 2) * sodSide n := by ring
              _ ≤ sodSide n * sodSide n := Nat.mul_le_mul_right (sodSide n) hr1
          omega
      have hsa1 : sodAct x ⟨r0.val + 1, hr1⟩ c' = false := by simp [sodAct, hact1]
      dsimp only [sodVerify]
      simp [hr1, hsa0, hsa1, sodSucc, c']
    · dsimp only [sodVerify]
      simp [hr1, hsa0]

private theorem sod_reduces_to_iter (n : Nat) :
    Nonempty (QueryReduces 2 0 (sodProblem n) (iterProblem (sodSide n * sodSide n))) := by
  let S := sodSide n
  have hS : 0 < S := lt_of_lt_of_le (by omega) (sodSide_ge n)
  let r : QueryReduces 2 0 (sodProblem n) (iterProblem (S * S)) :=
    { queryMap := sodToIterQueryDT n
      queryDepth := sodToIterQueryDT_depth n
      solMap := fun v =>
        if hv : v.val < S * S then
          .leaf (⟨v.val / S, Nat.div_lt_of_lt_mul hv⟩, ⟨v.val % S, Nat.mod_lt v.val hS⟩)
        else
          .leaf (⟨0, hS⟩, ⟨0, hS⟩)
      solDepth := fun v => by
        by_cases hv : v.val < S * S
        · simp only [hv, ↓reduceDIte]; trivial
        · simp only [hv, ↓reduceDIte]; trivial
      sound := fun x v hverify => sod_iter_sound_aux n x v hverify }
  exact ⟨r⟩

/-- `sodProblem` lies unconditionally in black-box `PLS` (`InPLS sodProblem`). -/
theorem sod_in_pls : InPLS sodProblem := by
  refine ⟨20, 1, fun n => ⟨sodSide n * sodSide n, ?_, ?_⟩⟩
  · have hsub_lt : sodSub n < 2 ^ (Nat.log 2 (n + 2) + 5) := by
      have hlog : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) :=
        Nat.lt_pow_succ_log_self (by omega : 1 < 2) (n + 2)
      have hp5 : 2 ^ (Nat.log 2 (n + 2) + 5) = 16 * 2 ^ (Nat.log 2 (n + 2) + 1) := by
        rw [show Nat.log 2 (n + 2) + 5 = (Nat.log 2 (n + 2) + 1) + 4 by omega, Nat.pow_add]
        ring
      have hmin : 2 ^ 1 ≤ 2 ^ (Nat.log 2 (n + 2) + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_add_left 1 _)
      dsimp only [sodSub]
      omega
    have hside_lt : sodSide n < 2 ^ (2 * (Nat.log 2 (n + 2) + 5)) := by
      dsimp only [sodSide]
      rw [show 2 * (Nat.log 2 (n + 2) + 5) = (Nat.log 2 (n + 2) + 5) + (Nat.log 2 (n + 2) + 5)
        by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt hsub_lt hsub_lt
    have hsq : sodSide n * sodSide n ≤ 2 ^ (4 * (Nat.log 2 (n + 2) + 5)) := by
      rw [show 4 * (Nat.log 2 (n + 2) + 5) =
        2 * (Nat.log 2 (n + 2) + 5) + 2 * (Nat.log 2 (n + 2) + 5) by omega, Nat.pow_add]
      exact Nat.mul_le_mul (Nat.le_of_lt hside_lt) (Nat.le_of_lt hside_lt)
    refine le_trans hsq (Nat.pow_le_pow_right (by omega) ?_)
    have hL : 1 ≤ Nat.log 2 (n + 2) + 1 := Nat.le_add_left 1 _
    rw [Nat.pow_one]
    nlinarith
  · obtain ⟨r⟩ := sod_reduces_to_iter n
    have hb : 2 ≤ 20 * (Nat.log 2 (n + 2) + 1) ^ 1 := by
      have hL : 1 ≤ Nat.log 2 (n + 2) + 1 := Nat.le_add_left 1 _
      rw [Nat.pow_one]
      omega
    exact ⟨QueryReduces.mono hb (Nat.zero_le _) r⟩

/-! ## Section 2: `sodSAAxioms` & Choice-Free `SAQueryDomain` with `NoJunta` -/

/-- Variable count `sodSide n * sodSide n * 2 * sodSide n` for 1-hot query indicators of
`sodProblem n`. -/
def sodVarCount (n : Nat) : Nat := sodSide n * sodSide n * 2 * sodSide n

/-- Variable index encoding query observation `q = (r, c, b)` returning `a : Fin (sodSide n)`. -/
def sodVar (n : Nat) (q : sodQ n) (a : sodAns n) : Fin (sodVarCount n) :=
  let S := sodSide n
  let r := q.1.val
  let c := q.2.1.val
  let b : Nat := if q.2.2 then 1 else 0
  let qIdx := (r * S + c) * 2 + b
  ⟨qIdx * S + a.val, by
    have hr := q.1.isLt; have hc := q.2.1.isLt; have ha := a.isLt
    have hb : b < 2 := by dsimp only [b]; split_ifs <;> omega
    have hq : qIdx < S * S * 2 := by
      dsimp only [qIdx]
      calc (r * S + c) * 2 + b < (r * S + c) * 2 + 2 := Nat.add_lt_add_left hb _
        _ = (r * S + c + 1) * 2 := by ring
        _ ≤ (r * S + S) * 2 := by nlinarith
        _ = ((r + 1) * S) * 2 := by ring
        _ ≤ (S * S) * 2 := by nlinarith
    dsimp only [sodVarCount]
    calc qIdx * S + a.val < qIdx * S + S := Nat.add_lt_add_left ha _
      _ = (qIdx + 1) * S := by ring
      _ ≤ (S * S * 2) * S := Nat.mul_le_mul_right S hq⟩

/-- Decode a variable index back to `(q, a)`. -/
def decodeSodVar (n : Nat) (w : Fin (sodVarCount n)) : sodQ n × sodAns n :=
  let S := sodSide n
  have hS : 0 < S := lt_of_lt_of_le (by omega) (sodSide_ge n)
  let qIdx := w.val / S
  let aVal := w.val % S
  have hqIdx : qIdx < S * S * 2 := Nat.div_lt_of_lt_mul (by
    have hlt := w.isLt
    dsimp only [sodVarCount] at hlt
    rw [Nat.mul_comm S (S * S * 2)]
    exact hlt)
  let bVal := qIdx % 2
  let rc := qIdx / 2
  have hrc : rc < S * S := Nat.div_lt_of_lt_mul (by
    rw [Nat.mul_comm 2 (S * S)]
    exact hqIdx)
  let rVal := rc / S
  let cVal := rc % S
  have hrVal : rVal < S := Nat.div_lt_of_lt_mul (by simpa [rVal] using hrc)
  ((⟨rVal, hrVal⟩, ⟨cVal, Nat.mod_lt rc hS⟩, decide (bVal = 1)),
    ⟨aVal, Nat.mod_lt w.val hS⟩)

/-- Left-inverse property `decodeSodVar n (sodVar n q a) = (q, a)`. -/
@[simp] theorem decodeSodVar_sodVar (n : Nat) (q : sodQ n) (a : sodAns n) :
    decodeSodVar n (sodVar n q a) = (q, a) := by
  let S := sodSide n
  have hS : 0 < S := lt_of_lt_of_le (by omega) (sodSide_ge n)
  have ha := a.isLt
  let b : Nat := if q.2.2 then 1 else 0
  have hb : b < 2 := by dsimp only [b]; split_ifs <;> omega
  let qIdx := (q.1.val * S + q.2.1.val) * 2 + b
  have hqdiv : (qIdx * S + a.val) / S = qIdx := by
    rw [show qIdx * S + a.val = a.val + S * qIdx by ring,
      Nat.add_mul_div_left _ _ hS, Nat.div_eq_of_lt ha, Nat.zero_add]
  have hqmod : (qIdx * S + a.val) % S = a.val := by
    rw [show qIdx * S + a.val = a.val + S * qIdx by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have hbdiv : qIdx / 2 = q.1.val * S + q.2.1.val := by
    dsimp only [qIdx]
    rw [show (q.1.val * S + q.2.1.val) * 2 + b = b + 2 * (q.1.val * S + q.2.1.val) by ring,
      Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.div_eq_of_lt hb, Nat.zero_add]
  have hbmod : qIdx % 2 = b := by
    dsimp only [qIdx]
    rw [show (q.1.val * S + q.2.1.val) * 2 + b = b + 2 * (q.1.val * S + q.2.1.val) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  have hc := q.2.1.isLt
  have hrdiv : (q.1.val * S + q.2.1.val) / S = q.1.val := by
    rw [show q.1.val * S + q.2.1.val = q.2.1.val + S * q.1.val by ring,
      Nat.add_mul_div_left _ _ hS, Nat.div_eq_of_lt hc, Nat.zero_add]
  have hcmod : (q.1.val * S + q.2.1.val) % S = q.2.1.val := by
    rw [show q.1.val * S + q.2.1.val = q.2.1.val + S * q.1.val by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  dsimp only [decodeSodVar, sodVar]
  refine Prod.ext (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) ?_)) (Fin.ext ?_)
  · change ((qIdx * S + a.val) / S / 2) / S = q.1.val
    rw [hqdiv, hbdiv, hrdiv]
  · change ((qIdx * S + a.val) / S / 2) % S = q.2.1.val
    rw [hqdiv, hbdiv, hcmod]
  · change decide ((qIdx * S + a.val) / S % 2 = 1) = q.2.2
    rw [hqdiv, hbmod]
    cases hb_eq : q.2.2 <;> simp [b, hb_eq]
  · exact hqmod

/-- Injectivity of `sodVar n` in `(q, a)`. -/
theorem sodVar_inj (n : Nat) {q₁ q₂ : sodQ n} {a₁ a₂ : sodAns n}
    (h : sodVar n q₁ a₁ = sodVar n q₂ a₂) : q₁ = q₂ ∧ a₁ = a₂ := by
  have h' := congrArg (decodeSodVar n) h
  rw [decodeSodVar_sodVar, decodeSodVar_sodVar] at h'
  exact Prod.ext_iff.mp h'

/-- Index `1` in `Fin (sodSide n)`. -/
def sodFin1 (n : Nat) : Fin (sodSide n) :=
  ⟨1, lt_of_lt_of_le (by omega) (sodSide_ge n)⟩

/-- Index `0` in `Fin (sodSide n)`. -/
def sodFin0 (n : Nat) : Fin (sodSide n) :=
  ⟨0, lt_of_lt_of_le (by omega) (sodSide_ge n)⟩

private def sodAllQueries (n : Nat) : List (sodQ n) :=
  (List.finRange (sodSide n)).flatMap fun r =>
    (List.finRange (sodSide n)).flatMap fun c => [(r, c, false), (r, c, true)]

private theorem sodAllQueries_mem (n : Nat) (q : sodQ n) : q ∈ sodAllQueries n := by
  rcases q with ⟨r, c, b⟩
  refine List.mem_flatMap.mpr ⟨r, List.mem_finRange r, List.mem_flatMap.mpr ⟨c, List.mem_finRange c, ?_⟩⟩
  cases b <;> simp

private def sodTotSum (n : Nat) (q : sodQ n) : MLPoly (sodVarCount n) :=
  (List.finRange (sodSide n)).foldr (fun a acc => (MLPoly.var (sodVar n q a)).add acc)
    (MLPoly.zero (sodVarCount n))

/-- One-hot completeness axiom `(∑_a x_{q, a}) - 1 ≥ 0`. -/
def sodPartPosAx (n : Nat) (q : sodQ n) : MLPoly (sodVarCount n) :=
  (sodTotSum n q).add (MLPoly.const (sodVarCount n) (-1))

/-- One-hot at-most-one axiom `1 - (∑_a x_{q, a}) ≥ 0`. -/
def sodPartNegAx (n : Nat) (q : sodQ n) : MLPoly (sodVarCount n) :=
  (MLPoly.const (sodVarCount n) 1).add (sodTotSum n q).neg

/-- Mutual-exclusion conflict axiom `- x_{q, a₁} * x_{q, a₂} ≥ 0` for `a₁ ≠ a₂`. -/
def sodConflictAx (n : Nat) (q : sodQ n) (a₁ a₂ : sodAns n) : MLPoly (sodVarCount n) :=
  ((MLPoly.var (sodVar n q a₁)).mul (MLPoly.var (sodVar n q a₂))).neg

/-- Distinguished source active axiom `x_{(0, 0, true), 1} - 1 ≥ 0`. -/
def sodStartAx (n : Nat) : MLPoly (sodVarCount n) :=
  (MLPoly.var (sodVar n (sodFin0 n, sodFin0 n, true) (sodFin1 n))).add
    (MLPoly.const (sodVarCount n) (-1))

/-- Last-row inactive axiom `- x_{(S - 1, c, true), 1} ≥ 0`. -/
def sodBotAx (n : Nat) (c : Fin (sodSide n)) : MLPoly (sodVarCount n) :=
  let last : Fin (sodSide n) := ⟨sodSide n - 1, Nat.sub_lt (lt_of_lt_of_le (by omega) (sodSide_ge n)) Nat.zero_lt_one⟩
  (MLPoly.var (sodVar n (last, c, true) (sodFin1 n))).neg

/-- Row-0 specialized non-sink axiom `- x_{(0, 0, false), c'} * (1 - x_{(1, c', true), 1}) ≥ 0`
(degree 2, sound on every valid assignment without `(0, 0)` inactive). -/
def sodRow0EdgeAx (n : Nat) (c' : Fin (sodSide n)) : MLPoly (sodVarCount n) :=
  let r0 := sodFin0 n
  let r1 := sodFin1 n
  let y := MLPoly.var (sodVar n (r0, r0, false) c')
  let x1' := MLPoly.var (sodVar n (r1, c', true) (sodFin1 n))
  (y.mul ((MLPoly.const (sodVarCount n) 1).add x1'.neg)).neg

/-- General proper non-sink axiom `- x_{(r, c, true), 1} * x_{(r, c, false), c'} * (1 - x_{(r + 1, c', true), 1}) ≥ 0`
(degree 3). -/
def sodEdgeAx (n : Nat) (r : Fin (sodSide n - 1)) (c c' : Fin (sodSide n)) :
    MLPoly (sodVarCount n) :=
  have hr : r.val < sodSide n := lt_of_lt_of_le r.isLt (Nat.sub_le _ 1)
  have hr1 : r.val + 1 < sodSide n := by
    have := r.isLt; have := sodSide_ge n; omega
  let rFin : Fin (sodSide n) := ⟨r.val, hr⟩
  let rNext : Fin (sodSide n) := ⟨r.val + 1, hr1⟩
  let xAct := MLPoly.var (sodVar n (rFin, c, true) (sodFin1 n))
  let ySucc := MLPoly.var (sodVar n (rFin, c, false) c')
  let xNext := MLPoly.var (sodVar n (rNext, c', true) (sodFin1 n))
  ((xAct.mul ySucc).mul ((MLPoly.const (sodVarCount n) 1).add xNext.neg)).neg

/-- Complete axiom list for `sodProblem n`. -/
def sodSAAxioms (n : Nat) : List (MLPoly (sodVarCount n)) :=
  (sodAllQueries n).map (sodPartPosAx n) ++
  (sodAllQueries n).map (sodPartNegAx n) ++
  ((sodAllQueries n).flatMap fun q =>
    (List.finRange (sodSide n)).flatMap fun a₁ =>
      (List.finRange (sodSide n)).flatMap fun a₂ =>
        if a₁ = a₂ then [] else [sodConflictAx n q a₁ a₂]) ++
  [sodStartAx n] ++
  (List.finRange (sodSide n)).map (sodBotAx n) ++
  (List.finRange (sodSide n)).map (sodRow0EdgeAx n) ++
  ((List.finRange (sodSide n - 1)).flatMap fun r =>
    (List.finRange (sodSide n)).flatMap fun c =>
      (List.finRange (sodSide n)).map fun c' => sodEdgeAx n r c c')

private noncomputable def findSodAxIdx {V : Nat} (axioms : List (MLPoly V)) (ax : MLPoly V) : Nat :=
  (List.finRange axioms.length).find? (fun i => decide (axioms[i.val] = ax)) |>.map Fin.val |>.getD 0

private theorem findSodAxIdx_spec {V : Nat} {axioms : List (MLPoly V)} {ax : MLPoly V}
    (hax : ax ∈ axioms) :
    findSodAxIdx axioms ax < axioms.length ∧
      axioms.getD (findSodAxIdx axioms ax) (MLPoly.zero V) = ax := by
  dsimp only [findSodAxIdx]
  have hex : ∃ i ∈ List.finRange axioms.length, decide (axioms[i.val] = ax) = true := by
    obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hax
    exact ⟨⟨k, hk⟩, List.mem_finRange _, decide_eq_true heq⟩
  cases hfind : (List.finRange axioms.length).find? (fun i => decide (axioms[i.val] = ax)) with
  | none =>
    obtain ⟨i, hi, hdi⟩ := hex
    exfalso
    exact (List.find?_eq_none.mp hfind i hi) hdi
  | some i =>
    have hpred := List.find?_some hfind
    have heq : axioms[i.val] = ax := of_decide_eq_true hpred
    simp only [Option.map_some, Option.getD_some]
    refine ⟨i.isLt, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some, heq]


private theorem sodPartPosAx_mem (n : Nat) (q : sodQ n) :
    sodPartPosAx n q ∈ sodSAAxioms n := by
  dsimp only [sodSAAxioms]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨q, sodAllQueries_mem n q, rfl⟩))))))

private theorem sodPartNegAx_mem (n : Nat) (q : sodQ n) :
    sodPartNegAx n q ∈ sodSAAxioms n := by
  dsimp only [sodSAAxioms]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨q, sodAllQueries_mem n q, rfl⟩))))))

private theorem sodConflictAx_mem (n : Nat) (q : sodQ n) {a₁ a₂ : sodAns n}
    (hne : a₁ ≠ a₂) : sodConflictAx n q a₁ a₂ ∈ sodSAAxioms n := by
  dsimp only [sodSAAxioms]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ ?_))))
  refine List.mem_flatMap.mpr ⟨q, sodAllQueries_mem n q,
    List.mem_flatMap.mpr ⟨a₁, List.mem_finRange a₁,
      List.mem_flatMap.mpr ⟨a₂, List.mem_finRange a₂, ?_⟩⟩⟩
  simp [hne]

private theorem sodStartAx_mem (n : Nat) : sodStartAx n ∈ sodSAAxioms n := by
  dsimp only [sodSAAxioms]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_singleton.mpr rfl))))

private theorem sodBotAx_mem (n : Nat) (c : Fin (sodSide n)) :
    sodBotAx n c ∈ sodSAAxioms n := by
  dsimp only [sodSAAxioms]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩)))

private theorem sodRow0EdgeAx_mem (n : Nat) (c' : Fin (sodSide n)) :
    sodRow0EdgeAx n c' ∈ sodSAAxioms n := by
  dsimp only [sodSAAxioms]
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨c', List.mem_finRange c', rfl⟩))

private theorem sodEdgeAx_mem (n : Nat) (r : Fin (sodSide n - 1)) (c c' : Fin (sodSide n)) :
    sodEdgeAx n r c c' ∈ sodSAAxioms n := by
  dsimp only [sodSAAxioms]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange r,
    List.mem_flatMap.mpr ⟨c, List.mem_finRange c,
      List.mem_map.mpr ⟨c', List.mem_finRange c', rfl⟩⟩⟩)

/-- Every axiom in `sodSAAxioms n` belongs to one of the seven `sodProblem n` axiom families. -/
theorem mem_sodSAAxioms_cases {n : Nat} {ax : MLPoly (sodVarCount n)}
    (hax : ax ∈ sodSAAxioms n) :
    (∃ q, ax = sodPartPosAx n q) ∨
    (∃ q, ax = sodPartNegAx n q) ∨
    (∃ q a₁ a₂, a₁ ≠ a₂ ∧ ax = sodConflictAx n q a₁ a₂) ∨
    ax = sodStartAx n ∨
    (∃ c, ax = sodBotAx n c) ∨
    (∃ c', ax = sodRow0EdgeAx n c') ∨
    (∃ r c c', ax = sodEdgeAx n r c c') := by
  dsimp only [sodSAAxioms] at hax
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_singleton] at hax
  rcases hax with (((((⟨q, _, rfl⟩ | ⟨q, _, rfl⟩) |
      ⟨q, _, a₁, _, a₂, _, hax'⟩) | rfl) | ⟨c, _, rfl⟩) | ⟨c', _, rfl⟩) |
      ⟨r, _, c, _, c', _, rfl⟩
  · exact Or.inl ⟨q, rfl⟩
  · exact Or.inr (Or.inl ⟨q, rfl⟩)
  · by_cases heq : a₁ = a₂
    · simp [heq] at hax'
    · simp only [heq, ↓reduceIte, List.mem_singleton] at hax'
      exact Or.inr (Or.inr (Or.inl ⟨q, a₁, a₂, heq, hax'⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c', rfl⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨r, c, c', rfl⟩)))))

private theorem mlpoly_var_maxDeg_le {V : Nat} (w : Fin V) : (MLPoly.var w).maxDeg ≤ 1 := by
  rw [MLPoly.maxDeg_le_iff]
  intro mc hmc
  obtain rfl := List.mem_singleton.mp hmc
  simp [Monomial.var, Monomial.deg]

private theorem mlpoly_const_maxDeg {V : Nat} (c : Int) : (MLPoly.const V c).maxDeg = 0 := by
  apply Nat.le_zero.mp
  rw [MLPoly.maxDeg_le_iff]
  intro mc hmc
  dsimp only [MLPoly.const] at hmc
  split_ifs at hmc with hc
  · cases hmc
  · obtain rfl := List.mem_singleton.mp hmc
    simp [Monomial.one, Monomial.deg]

private theorem mlpoly_neg_maxDeg_le {V : Nat} (p : MLPoly V) : p.neg.maxDeg ≤ p.maxDeg :=
  MLPoly.maxDeg_scale_le (-1) p

private theorem mlpoly_var_eval {V : Nat} (w : Fin V) (a : Assignment V) :
    (MLPoly.var w).eval a = if a w then 1 else 0 := by
  dsimp only [MLPoly.var, MLPoly.eval]
  rw [intSum_cons, intSum_nil, Int.add_zero, Monomial.eval_var]

private theorem mlpoly_neg_eval {V : Nat} (p : MLPoly V) (a : Assignment V) :
    p.neg.eval a = - p.eval a := by
  dsimp only [MLPoly.neg]
  rw [MLPoly.eval_scale]
  ring

private theorem sodTotSum_eval (n : Nat) (q : sodQ n) (a : Assignment (sodVarCount n)) :
    (sodTotSum n q).eval a =
      ((List.finRange (sodSide n)).map fun ans => if a (sodVar n q ans) then (1 : Int) else 0).sum := by
  dsimp only [sodTotSum]
  induction List.finRange (sodSide n) with
  | nil => simp [MLPoly.eval_zero]
  | cons ans rest ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, MLPoly.eval_add, ih, mlpoly_var_eval]

private theorem sodTotSum_maxDeg_le_one (n : Nat) (q : sodQ n) :
    (sodTotSum n q).maxDeg ≤ 1 := by
  dsimp only [sodTotSum]
  induction List.finRange (sodSide n) with
  | nil =>
    refine le_trans (Nat.le_of_eq (Nat.le_zero.mp ?_)) (Nat.zero_le 1)
    rw [MLPoly.maxDeg_le_iff]
    intro _ h; cases h
  | cons ans rest ih =>
    dsimp only [List.foldr_cons]
    exact le_trans (MLPoly.maxDeg_add_le _ _) (max_le (mlpoly_var_maxDeg_le _) ih)

private theorem sodPartPosAx_maxDeg (n : Nat) (q : sodQ n) :
    (sodPartPosAx n q).maxDeg ≤ 1 := by
  dsimp only [sodPartPosAx]
  exact le_trans (MLPoly.maxDeg_add_le _ _)
    (max_le (sodTotSum_maxDeg_le_one n q) (by rw [mlpoly_const_maxDeg]; exact Nat.zero_le _))

private theorem sodPartNegAx_maxDeg (n : Nat) (q : sodQ n) :
    (sodPartNegAx n q).maxDeg ≤ 1 := by
  dsimp only [sodPartNegAx]
  exact le_trans (MLPoly.maxDeg_add_le _ _)
    (max_le (by rw [mlpoly_const_maxDeg]; exact Nat.zero_le _)
      (le_trans (mlpoly_neg_maxDeg_le _) (sodTotSum_maxDeg_le_one n q)))

private theorem sodConflictAx_maxDeg (n : Nat) (q : sodQ n) (a₁ a₂ : sodAns n) :
    (sodConflictAx n q a₁ a₂).maxDeg ≤ 2 := by
  dsimp only [sodConflictAx]
  refine le_trans (mlpoly_neg_maxDeg_le _) (le_trans (MLPoly.maxDeg_mul_le _ _) ?_)
  have h1 := mlpoly_var_maxDeg_le (sodVar n q a₁)
  have h2 := mlpoly_var_maxDeg_le (sodVar n q a₂)
  omega

private theorem sodStartAx_maxDeg (n : Nat) : (sodStartAx n).maxDeg ≤ 1 := by
  dsimp only [sodStartAx]
  exact le_trans (MLPoly.maxDeg_add_le _ _)
    (max_le (mlpoly_var_maxDeg_le _) (by rw [mlpoly_const_maxDeg]; exact Nat.zero_le _))

private theorem sodBotAx_maxDeg (n : Nat) (c : Fin (sodSide n)) :
    (sodBotAx n c).maxDeg ≤ 1 := by
  dsimp only [sodBotAx]
  exact le_trans (mlpoly_neg_maxDeg_le _) (mlpoly_var_maxDeg_le _)

private theorem sodRow0EdgeAx_maxDeg (n : Nat) (c' : Fin (sodSide n)) :
    (sodRow0EdgeAx n c').maxDeg ≤ 2 := by
  dsimp only [sodRow0EdgeAx]
  refine le_trans (mlpoly_neg_maxDeg_le _) (le_trans (MLPoly.maxDeg_mul_le _ _) ?_)
  have h1 := mlpoly_var_maxDeg_le (sodVar n (sodFin0 n, sodFin0 n, false) c')
  have h2 : ((MLPoly.const (sodVarCount n) 1).add
      (MLPoly.var (sodVar n (sodFin1 n, c', true) (sodFin1 n))).neg).maxDeg ≤ 1 := by
    refine le_trans (MLPoly.maxDeg_add_le _ _) (max_le ?_ ?_)
    · rw [mlpoly_const_maxDeg]; exact Nat.zero_le _
    · exact le_trans (mlpoly_neg_maxDeg_le _) (mlpoly_var_maxDeg_le _)
  omega

private theorem sodEdgeAx_maxDeg (n : Nat) (r : Fin (sodSide n - 1)) (c c' : Fin (sodSide n)) :
    (sodEdgeAx n r c c').maxDeg ≤ 3 := by
  have hr : r.val < sodSide n := lt_of_lt_of_le r.isLt (Nat.sub_le _ 1)
  have hr1 : r.val + 1 < sodSide n := by have := r.isLt; have := sodSide_ge n; omega
  dsimp only [sodEdgeAx]
  refine le_trans (mlpoly_neg_maxDeg_le _) (le_trans (MLPoly.maxDeg_mul_le _ _) ?_)
  have h12 : ((MLPoly.var (sodVar n (⟨r.val, hr⟩, c, true) (sodFin1 n))).mul
      (MLPoly.var (sodVar n (⟨r.val, hr⟩, c, false) c'))).maxDeg ≤ 2 := by
    refine le_trans (MLPoly.maxDeg_mul_le _ _) ?_
    have ha := mlpoly_var_maxDeg_le (sodVar n (⟨r.val, hr⟩, c, true) (sodFin1 n))
    have hb := mlpoly_var_maxDeg_le (sodVar n (⟨r.val, hr⟩, c, false) c')
    omega
  have h3 : ((MLPoly.const (sodVarCount n) 1).add
      (MLPoly.var (sodVar n (⟨r.val + 1, hr1⟩, c', true) (sodFin1 n))).neg).maxDeg ≤ 1 := by
    refine le_trans (MLPoly.maxDeg_add_le _ _) (max_le ?_ ?_)
    · rw [mlpoly_const_maxDeg]; exact Nat.zero_le _
    · exact le_trans (mlpoly_neg_maxDeg_le _) (mlpoly_var_maxDeg_le _)
  omega

/-- Evaluation formula for `sodPartPosAx`. -/
theorem sodPartPosAx_eval (n : Nat) (q : sodQ n) (x : Assignment (sodVarCount n)) :
    (sodPartPosAx n q).eval x =
      ((List.finRange (sodSide n)).map fun a => if x (sodVar n q a) then (1 : Int) else 0).sum - 1 := by
  dsimp only [sodPartPosAx]
  rw [MLPoly.eval_add, sodTotSum_eval, MLPoly.eval_const]
  ring

/-- Evaluation formula for `sodPartNegAx`. -/
theorem sodPartNegAx_eval (n : Nat) (q : sodQ n) (x : Assignment (sodVarCount n)) :
    (sodPartNegAx n q).eval x =
      1 - ((List.finRange (sodSide n)).map fun a => if x (sodVar n q a) then (1 : Int) else 0).sum := by
  dsimp only [sodPartNegAx]
  rw [MLPoly.eval_add, MLPoly.eval_const, mlpoly_neg_eval, sodTotSum_eval]
  ring

/-- Evaluation formula for `sodConflictAx`. -/
theorem sodConflictAx_eval (n : Nat) (q : sodQ n) (a₁ a₂ : sodAns n)
    (x : Assignment (sodVarCount n)) :
    (sodConflictAx n q a₁ a₂).eval x =
      - ((if x (sodVar n q a₁) then (1 : Int) else 0) *
         (if x (sodVar n q a₂) then (1 : Int) else 0)) := by
  dsimp only [sodConflictAx]
  rw [mlpoly_neg_eval, MLPoly.eval_mul, mlpoly_var_eval, mlpoly_var_eval]

/-- Evaluation formula for `sodStartAx`. -/
theorem sodStartAx_eval (n : Nat) (x : Assignment (sodVarCount n)) :
    (sodStartAx n).eval x =
      (if x (sodVar n (sodFin0 n, sodFin0 n, true) (sodFin1 n)) then (1 : Int) else 0) - 1 := by
  dsimp only [sodStartAx]
  rw [MLPoly.eval_add, mlpoly_var_eval, MLPoly.eval_const]
  ring

/-- Evaluation formula for `sodBotAx`. -/
theorem sodBotAx_eval (n : Nat) (c : Fin (sodSide n)) (x : Assignment (sodVarCount n)) :
    (sodBotAx n c).eval x =
      - (if x (sodVar n (⟨sodSide n - 1, Nat.sub_lt (lt_of_lt_of_le (by omega) (sodSide_ge n))
        Nat.zero_lt_one⟩, c, true) (sodFin1 n)) then (1 : Int) else 0) := by
  dsimp only [sodBotAx]
  rw [mlpoly_neg_eval, mlpoly_var_eval]

/-- Evaluation formula for `sodRow0EdgeAx`. -/
theorem sodRow0EdgeAx_eval (n : Nat) (c' : Fin (sodSide n)) (x : Assignment (sodVarCount n)) :
    (sodRow0EdgeAx n c').eval x =
      - ((if x (sodVar n (sodFin0 n, sodFin0 n, false) c') then (1 : Int) else 0) *
         (1 - (if x (sodVar n (sodFin1 n, c', true) (sodFin1 n)) then (1 : Int) else 0))) := by
  dsimp only [sodRow0EdgeAx]
  rw [mlpoly_neg_eval, MLPoly.eval_mul, MLPoly.eval_add, MLPoly.eval_const, mlpoly_neg_eval,
    mlpoly_var_eval, mlpoly_var_eval]
  ring

/-- Evaluation formula for `sodEdgeAx`. -/
theorem sodEdgeAx_eval (n : Nat) (r : Fin (sodSide n - 1)) (c c' : Fin (sodSide n))
    (x : Assignment (sodVarCount n)) :
    (sodEdgeAx n r c c').eval x =
      - (((if x (sodVar n (⟨r.val, lt_of_lt_of_le r.isLt (Nat.sub_le _ 1)⟩, c, true) (sodFin1 n))
            then (1 : Int) else 0) *
          (if x (sodVar n (⟨r.val, lt_of_lt_of_le r.isLt (Nat.sub_le _ 1)⟩, c, false) c')
            then (1 : Int) else 0)) *
         (1 - (if x (sodVar n (⟨r.val + 1, by have := r.isLt; have := sodSide_ge n; omega⟩, c', true)
            (sodFin1 n)) then (1 : Int) else 0))) := by
  dsimp only [sodEdgeAx]
  rw [mlpoly_neg_eval, MLPoly.eval_mul, MLPoly.eval_mul, MLPoly.eval_add, MLPoly.eval_const,
    mlpoly_neg_eval, mlpoly_var_eval, mlpoly_var_eval, mlpoly_var_eval]
  ring

private noncomputable def sodAxComb (n : Nat) (J : JuntaTerm (sodVarCount n))
    (ax : MLPoly (sodVarCount n)) (hax : ax ∈ sodSAAxioms n) : SAAlgComb (sodSAAxioms n) :=
  SAAlgComb.ofAxiom (sodSAAxioms n) J (findSodAxIdx (sodSAAxioms n) ax)
    (findSodAxIdx_spec hax).1

private theorem sodAxComb_eval {n : Nat} (J : JuntaTerm (sodVarCount n))
    {ax : MLPoly (sodVarCount n)} (hax : ax ∈ sodSAAxioms n) (x : Assignment (sodVarCount n)) :
    (sodAxComb n J ax hax).eval x = J.toMLPoly.eval x * ax.eval x := by
  dsimp only [sodAxComb]
  rw [SAAlgComb.eval_ofAxiom, (findSodAxIdx_spec hax).2]

private theorem sodAxComb_degBound {n : Nat} (J : JuntaTerm (sodVarCount n))
    {ax : MLPoly (sodVarCount n)} (hax : ax ∈ sodSAAxioms n) {d : Nat}
    (hd : J.deg + ax.maxDeg ≤ d) : (sodAxComb n J ax hax).degBound d :=
  SAAlgComb.degBound_ofAxiom _ _ (by rw [(findSodAxIdx_spec hax).2]; exact hd)

private theorem sodAxComb_jw {n : Nat} (J : JuntaTerm (sodVarCount n))
    {ax : MLPoly (sodVarCount n)} (hax : ax ∈ sodSAAxioms n) :
    (sodAxComb n J ax hax).juntaWeight = 0 :=
  SAAlgComb.juntaWeight_ofAxiom _ _ _ _

/-- Positive literal junta `x_{q, a}` in `JuntaTerm (sodVarCount n)`. -/
def sodLitJunta (n : Nat) (q : sodQ n) (a : sodAns n) : JuntaTerm (sodVarCount n) :=
  JuntaTerm.ofLit ⟨sodVar n q a, true⟩

/-- Degree bound `(sodLitJunta n q a).deg ≤ 1`. -/
theorem sodLitJunta_deg_le (n : Nat) (q : sodQ n) (a : sodAns n) :
    (sodLitJunta n q a).deg ≤ 1 :=
  (JuntaTerm.deg_ofLit _).le

private theorem sodJuntaTerm_mul_eval {V : Nat} (j₁ j₂ : JuntaTerm V) (x : Assignment V) :
    (j₁.mul j₂).toMLPoly.eval x = j₁.toMLPoly.eval x * j₂.toMLPoly.eval x := by
  rw [JuntaTerm.toMLPoly_eval, JuntaTerm.toMLPoly_eval, JuntaTerm.toMLPoly_eval]
  have hmul : (j₁.mul j₂).evalBool x = (j₁.evalBool x && j₂.evalBool x) := by
    simp [JuntaTerm.evalBool, JuntaTerm.mul, List.all_append]
  rw [hmul]
  cases j₁.evalBool x <;> cases j₂.evalBool x <;> simp

/-- Evaluation formula for `sodLitJunta`. -/
theorem sodLitJunta_eval (n : Nat) (q : sodQ n) (a : sodAns n)
    (x : Assignment (sodVarCount n)) :
    (sodLitJunta n q a).toMLPoly.eval x = if x (sodVar n q a) then 1 else 0 := by
  dsimp only [sodLitJunta]
  rw [MLPoly.eval_eq_of_equiv (JuntaTerm.toMLPoly_ofLit_equiv _), litPoly_eval]
  cases h : x (sodVar n q a) <;> simp [Lit.eval, h]

/-- Conjunction junta for a partial assignment list `ρ` of `(q, a)` pairs. -/
def sodPathJunta (n : Nat) : List (sodQ n × sodAns n) → JuntaTerm (sodVarCount n)
  | [] => JuntaTerm.one (sodVarCount n)
  | (q, a) :: rest => (sodLitJunta n q a).mul (sodPathJunta n rest)

/-- Degree bound `(sodPathJunta n ρ).deg ≤ ρ.length`. -/
theorem sodPathJunta_deg_le (n : Nat) (ρ : List (sodQ n × sodAns n)) :
    (sodPathJunta n ρ).deg ≤ ρ.length := by
  induction ρ with
  | nil => simp [sodPathJunta, JuntaTerm.deg_one]
  | cons p rest ih =>
    rcases p with ⟨q, a⟩
    dsimp only [sodPathJunta, List.length_cons]
    have hm := JuntaTerm.deg_mul_le (sodLitJunta n q a) (sodPathJunta n rest)
    have hl : (sodLitJunta n q a).deg ≤ 1 := (JuntaTerm.deg_ofLit _).le
    omega

private theorem sodPathJunta_eval_cons (n : Nat) (q : sodQ n) (a : sodAns n)
    (ρ : List (sodQ n × sodAns n)) (x : Assignment (sodVarCount n)) :
    (sodPathJunta n ((q, a) :: ρ)).toMLPoly.eval x =
      (sodLitJunta n q a).toMLPoly.eval x * (sodPathJunta n ρ).toMLPoly.eval x := by
  rw [sodPathJunta, JuntaTerm.toMLPoly_eval, JuntaTerm.toMLPoly_eval, JuntaTerm.toMLPoly_eval]
  have hmul : ((sodLitJunta n q a).mul (sodPathJunta n ρ)).evalBool x =
      ((sodLitJunta n q a).evalBool x && (sodPathJunta n ρ).evalBool x) := by
    simp [JuntaTerm.evalBool, JuntaTerm.mul, List.all_append]
  rw [hmul]
  cases (sodLitJunta n q a).evalBool x <;> cases (sodPathJunta n ρ).evalBool x <;> simp

private def sodEraseQuery (n : Nat) (q : sodQ n) :
    List (sodQ n × sodAns n) → Option (sodAns n × List (sodQ n × sodAns n))
  | [] => none
  | (q₀, a₀) :: rest =>
    if q₀ = q then some (a₀, rest)
    else match sodEraseQuery n q rest with
      | none => none
      | some (a, rem) => some (a, (q₀, a₀) :: rem)

private theorem sodEraseQuery_of_mem (n : Nat) {q : sodQ n} {a : sodAns n}
    {ρ : List (sodQ n × sodAns n)} (hnd : NodupKeys ρ) (hmem : (q, a) ∈ ρ) :
    ∃ rem : List (sodQ n × sodAns n), sodEraseQuery n q ρ = some (a, rem) ∧
      NodupKeys rem ∧ q ∉ rem.map Prod.fst ∧ rem.length + 1 = ρ.length ∧
      (∀ p ∈ rem, p ∈ ρ) ∧ (∀ q' a', q' ≠ q → (q', a') ∈ ρ → (q', a') ∈ rem) ∧
      ∀ x : Assignment (sodVarCount n), (sodPathJunta n ρ).toMLPoly.eval x =
        (sodLitJunta n q a).toMLPoly.eval x * (sodPathJunta n rem).toMLPoly.eval x := by
  induction ρ with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨q₀, a₀⟩
    have hnd_rest : NodupKeys rest := (List.nodup_cons.mp hnd).2
    have hq0 : q₀ ∉ rest.map Prod.fst := (List.nodup_cons.mp hnd).1
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead
      refine ⟨rest, by simp [sodEraseQuery], hnd_rest, hq0, rfl,
        fun _ hp => List.mem_cons_of_mem _ hp, ?_, fun x => sodPathJunta_eval_cons n q a rest x⟩
      intro q' a' hne hmem'
      rcases List.mem_cons.mp hmem' with h0 | ht
      · cases h0; exact False.elim (hne rfl)
      · exact ht
    · have hne : q₀ ≠ q := by
        intro heq
        rw [heq] at hq0
        exact hq0 (List.mem_map.mpr ⟨(q, a), htail, rfl⟩)
      obtain ⟨rem', her, hndRem, hnq, hlen, hsub, hkeep, hev⟩ := ih hnd_rest htail
      have hq0_rem : q₀ ∉ rem'.map Prod.fst := fun hm =>
        let ⟨p, hp, hpf⟩ := List.mem_map.mp hm
        hq0 (List.mem_map.mpr ⟨p, hsub p hp, hpf⟩)
      refine ⟨(q₀, a₀) :: rem', by simp [sodEraseQuery, hne, her],
        List.nodup_cons.mpr ⟨hq0_rem, hndRem⟩, ?_, by simp [hlen], ?_, ?_, fun x => ?_⟩
      · simp only [List.map_cons, List.mem_cons, not_or]
        exact ⟨hne.symm, hnq⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hr
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub p hr)
      · intro q' a' hne' hmem'
        rcases List.mem_cons.mp hmem' with h0 | ht
        · rw [h0]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hkeep q' a' hne' ht)
      · rw [sodPathJunta_eval_cons, hev x, sodPathJunta_eval_cons]
        ring

private noncomputable def sodKillRow0SomeComb (n : Nat) (rem₂ : List (sodQ n × sodAns n))
    (c' a' : sodAns n) (hne : a' ≠ sodFin1 n) : SAAlgComb (sodSAAxioms n) :=
  let k2 : sodQ n := (sodFin0 n, sodFin0 n, false)
  let k3 : sodQ n := (sodFin1 n, c', true)
  let c1 := sodAxComb n ((sodPathJunta n rem₂).mul (sodLitJunta n k3 a'))
    (sodRow0EdgeAx n c') (sodRow0EdgeAx_mem n c')
  let c2 := sodAxComb n ((sodPathJunta n rem₂).mul (sodLitJunta n k2 c'))
    (sodConflictAx n k3 a' (sodFin1 n)) (sodConflictAx_mem n k3 hne)
  c1.add c2

private noncomputable def sodKillEdgeSomeComb (n : Nat) (r : Fin (sodSide n))
    (hr_lt : r.val + 1 < sodSide n) (c c' a' : sodAns n)
    (rem₂ : List (sodQ n × sodAns n)) (hne : a' ≠ sodFin1 n) : SAAlgComb (sodSAAxioms n) :=
  let rSub : Fin (sodSide n - 1) := ⟨r.val, by omega⟩
  let rNext : Fin (sodSide n) := ⟨r.val + 1, hr_lt⟩
  let k1 : sodQ n := (r, c, true)
  let k2 : sodQ n := (r, c, false)
  let k3 : sodQ n := (rNext, c', true)
  let c1 := sodAxComb n ((sodPathJunta n rem₂).mul (sodLitJunta n k3 a'))
    (sodEdgeAx n rSub c c') (sodEdgeAx_mem n rSub c c')
  let c2 := sodAxComb n (((sodPathJunta n rem₂).mul (sodLitJunta n k1 (sodFin1 n))).mul (sodLitJunta n k2 c'))
    (sodConflictAx n k3 a' (sodFin1 n)) (sodConflictAx_mem n k3 hne)
  c1.add c2

private theorem sod_mem_of_lookup_some {Q Ans : Type*} [BEq Q] [LawfulBEq Q]
    {ρ : List (Q × Ans)} {q : Q} {a : Ans} (h : ρ.lookup q = some a) : (q, a) ∈ ρ := by
  induction ρ with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨q₀, a₀⟩
    dsimp only [List.lookup] at h
    cases heq : q == q₀
    · simp only [heq] at h
      exact List.mem_cons_of_mem _ (ih h)
    · simp only [heq] at h
      injection h with ha
      subst ha
      have hqq : q = q₀ := beq_iff_eq.mp heq
      subst hqq
      exact List.mem_cons_self

private theorem sod_lookup_eq_some_of_mem {Q Ans : Type*} [BEq Q] [LawfulBEq Q]
    {ρ : List (Q × Ans)} (hnd : NodupKeys ρ) {q : Q} {a : Ans} (hmem : (q, a) ∈ ρ) :
    ρ.lookup q = some a := by
  induction ρ with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨q₀, a₀⟩
    have hnd_rest : NodupKeys rest := (List.nodup_cons.mp hnd).2
    have hnq₀ : q₀ ∉ rest.map Prod.fst := (List.nodup_cons.mp hnd).1
    rcases List.mem_cons.mp hmem with hpair | hrest
    · cases hpair
      simp [List.lookup]
    · have hne : q ≠ q₀ := by
        intro heq; subst heq
        exact hnq₀ (List.mem_map.mpr ⟨(q, a), hrest, rfl⟩)
      have hbf : (q == q₀) = false := beq_false_of_ne hne
      dsimp only [List.lookup]
      rw [hbf, ih hnd_rest hrest]

private theorem sod_not_mem_fst_of_lookup_none {Q Ans : Type*} [BEq Q] [LawfulBEq Q]
    {ρ : List (Q × Ans)} {q : Q} (h : ρ.lookup q = none) : q ∉ ρ.map Prod.fst := by
  induction ρ with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨q₀, a₀⟩
    dsimp only [List.lookup] at h
    cases heq : q == q₀
    · simp only [heq] at h
      have hne : q ≠ q₀ := fun hqq => by rw [beq_iff_eq.mpr hqq] at heq; cases heq
      intro hmem
      simp only [List.map_cons, List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · exact hne rfl
      · exact ih h hrest
    · simp only [heq] at h; cases h

private theorem sod_lookup_act_last_of_sound (n : Nat) (ρ : List (sodQ n × sodAns n))
    (hnd : NodupKeys ρ) (c : Fin (sodSide n)) (r : Fin (sodSide n)) (hr : r.val + 1 = sodSide n)
    (hsound : ∀ f : sodQ n → sodAns n, (∀ p ∈ ρ, f p.1 = p.2) → sodVerify n f (r, c) = true) :
    ((r, c, true), sodFin1 n) ∈ ρ := by
  have hrc0 : ¬ (r.val = 0 ∧ c.val = 0) := by have := sodSide_ge n; omega
  have hnr : ¬ (r.val + 1 < sodSide n) := by omega
  cases hlu : ρ.lookup (r, c, true) with
  | none =>
    exfalso
    let f : sodQ n → sodAns n := fun q => if q = (r, c, true) then sodFin0 n else (ρ.lookup q).getD (sodFin0 n)
    have hf : ∀ p ∈ ρ, f p.1 = p.2 := fun p hp => by
      have hne : p.1 ≠ (r, c, true) := fun h =>
        sod_not_mem_fst_of_lookup_none hlu (h ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
      simp [f, hne, sod_lookup_eq_some_of_mem hnd hp]
    have hv := hsound f hf
    have hact : sodAct f r c = false := by simp [sodAct, f, sodFin0]
    simp [sodVerify, hrc0, hnr, hact] at hv
  | some a =>
    by_cases ha1 : a = sodFin1 n
    · subst ha1; exact sod_mem_of_lookup_some hlu
    · exfalso
      let f : sodQ n → sodAns n := fun q => (ρ.lookup q).getD (sodFin0 n)
      have hf : ∀ p ∈ ρ, f p.1 = p.2 := fun p hp => by
        simp [f, sod_lookup_eq_some_of_mem hnd hp]
      have hv := hsound f hf
      have hfa : f (r, c, true) = a := by simp [f, hlu]
      have hane : a.val ≠ 1 := fun h => ha1 (Fin.ext h)
      have hact : sodAct f r c = false := by simp [sodAct, hfa, hane]
      simp [sodVerify, hrc0, hnr, hact] at hv

private theorem sod_lookup_act_mid_of_sound (n : Nat) (ρ : List (sodQ n × sodAns n))
    (hnd : NodupKeys ρ) (r c : Fin (sodSide n)) (hnot0 : ¬ (r.val = 0 ∧ c.val = 0))
    (hr : r.val + 1 < sodSide n)
    (hsound : ∀ f : sodQ n → sodAns n, (∀ p ∈ ρ, f p.1 = p.2) → sodVerify n f (r, c) = true) :
    ((r, c, true), sodFin1 n) ∈ ρ := by
  cases hlu : ρ.lookup (r, c, true) with
  | none =>
    exfalso
    let f : sodQ n → sodAns n := fun q => if q = (r, c, true) then sodFin0 n else (ρ.lookup q).getD (sodFin0 n)
    have hf : ∀ p ∈ ρ, f p.1 = p.2 := fun p hp => by
      have hne : p.1 ≠ (r, c, true) := fun h =>
        sod_not_mem_fst_of_lookup_none hlu (h ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
      simp [f, hne, sod_lookup_eq_some_of_mem hnd hp]
    have hv := hsound f hf
    have hact : sodAct f r c = false := by simp [sodAct, f, sodFin0]
    simp [sodVerify, hnot0, hr, hact] at hv
  | some a =>
    by_cases ha1 : a = sodFin1 n
    · subst ha1; exact sod_mem_of_lookup_some hlu
    · exfalso
      let f : sodQ n → sodAns n := fun q => (ρ.lookup q).getD (sodFin0 n)
      have hf : ∀ p ∈ ρ, f p.1 = p.2 := fun p hp => by
        simp [f, sod_lookup_eq_some_of_mem hnd hp]
      have hv := hsound f hf
      have hfa : f (r, c, true) = a := by simp [f, hlu]
      have hane : a.val ≠ 1 := fun h => ha1 (Fin.ext h)
      have hact : sodAct f r c = false := by simp [sodAct, hfa, hane]
      simp [sodVerify, hnot0, hr, hact] at hv

private theorem sod_lookup_next_inactive_of_some (n : Nat) (ρ : List (sodQ n × sodAns n))
    (hnd : NodupKeys ρ) (r c c' : Fin (sodSide n)) (hr : r.val + 1 < sodSide n)
    (h0 : ρ.lookup (r, c, true) = none ∨ ρ.lookup (r, c, true) = some (sodFin1 n))
    (hs2 : ρ.lookup (r, c, false) = some c')
    (hsound : ∀ f : sodQ n → sodAns n, (∀ p ∈ ρ, f p.1 = p.2) → sodVerify n f (r, c) = true) :
    ∃ a' : sodAns n, a' ≠ sodFin1 n ∧ ((⟨r.val + 1, hr⟩, c', true), a') ∈ ρ := by
  cases hlu : ρ.lookup (⟨r.val + 1, hr⟩, c', true) with
  | none =>
    exfalso
    let f : sodQ n → sodAns n := fun q =>
      if q = (r, c, true) then sodFin1 n
      else if q = (⟨r.val + 1, hr⟩, c', true) then sodFin1 n
      else (ρ.lookup q).getD (sodFin0 n)
    have hf : ∀ p ∈ ρ, f p.1 = p.2 := fun p hp => by
      have hlu_p := sod_lookup_eq_some_of_mem hnd hp
      by_cases hp1 : p.1 = (r, c, true)
      · rcases h0 with hnone | hsome
        · exact False.elim (sod_not_mem_fst_of_lookup_none hnone (hp1 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
        · have heq := hp1 ▸ hlu_p
          rw [hsome] at heq
          injection heq with hp2
          simp [f, hp1, hp2]
      · by_cases hp2 : p.1 = (⟨r.val + 1, hr⟩, c', true)
        · exact False.elim (sod_not_mem_fst_of_lookup_none hlu (hp2 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
        · simp [f, hp1, hp2, hlu_p]
    have hv := hsound f hf
    have hact1 : sodAct f r c = true := by simp [sodAct, f, sodFin1]
    have hne12 : (⟨r.val + 1, hr⟩, c', true) ≠ (r, c, true) := by
      intro h; have := congrArg (fun x : sodQ n => x.1.val) h; dsimp at this; omega
    have hact2 : sodAct f ⟨r.val + 1, hr⟩ c' = true := by simp [sodAct, f, hne12, sodFin1]
    have hne_s : (r, c, false) ≠ (r, c, true) := by intro h; cases h
    have hne_s2 : (r, c, false) ≠ (⟨r.val + 1, hr⟩, c', true) := by intro h; cases h
    have hsucc : sodSucc f r c = c' := by simp [sodSucc, f, hne_s, hne_s2, hs2]
    simp [sodVerify, hr, hact1, hsucc, hact2] at hv
  | some a' =>
    by_cases ha1 : a' = sodFin1 n
    · subst ha1
      exfalso
      let f : sodQ n → sodAns n := fun q =>
        if q = (r, c, true) then sodFin1 n else (ρ.lookup q).getD (sodFin0 n)
      have hf : ∀ p ∈ ρ, f p.1 = p.2 := fun p hp => by
        have hlu_p := sod_lookup_eq_some_of_mem hnd hp
        by_cases hp1 : p.1 = (r, c, true)
        · rcases h0 with hnone | hsome
          · exact False.elim (sod_not_mem_fst_of_lookup_none hnone (hp1 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
          · have heq := hp1 ▸ hlu_p
            rw [hsome, Option.some.injEq] at heq
            simp [f, hp1, heq]
        · simp [f, hp1, hlu_p]
      have hv := hsound f hf
      have hact1 : sodAct f r c = true := by simp [sodAct, f, sodFin1]
      have hne12 : (⟨r.val + 1, hr⟩, c', true) ≠ (r, c, true) := by
        intro h; have := congrArg (fun x : sodQ n => x.1.val) h; dsimp at this; omega
      have hact2 : sodAct f ⟨r.val + 1, hr⟩ c' = true := by simp [sodAct, f, hne12, hlu, sodFin1]
      have hne_s : (r, c, false) ≠ (r, c, true) := by intro h; cases h
      have hsucc : sodSucc f r c = c' := by simp [sodSucc, f, hne_s, hs2]
      simp [sodVerify, hr, hact1, hsucc, hact2] at hv
    · exact ⟨a', ha1, sod_mem_of_lookup_some hlu⟩

private theorem sod_lookup_next_inactive_of_none (n : Nat) (ρ : List (sodQ n × sodAns n))
    (hnd : NodupKeys ρ) (r c : Fin (sodSide n)) (hr : r.val + 1 < sodSide n)
    (h0 : ρ.lookup (r, c, true) = none ∨ ρ.lookup (r, c, true) = some (sodFin1 n))
    (hs2 : ρ.lookup (r, c, false) = none)
    (hsound : ∀ f : sodQ n → sodAns n, (∀ p ∈ ρ, f p.1 = p.2) → sodVerify n f (r, c) = true) :
    ∀ c' : Fin (sodSide n), ∃ a' : sodAns n, a' ≠ sodFin1 n ∧ ((⟨r.val + 1, hr⟩, c', true), a') ∈ ρ := by
  intro c'
  cases hlu : ρ.lookup (⟨r.val + 1, hr⟩, c', true) with
  | none =>
    exfalso
    let f : sodQ n → sodAns n := fun q =>
      if q = (r, c, false) then c'
      else if q = (r, c, true) then sodFin1 n
      else if q = (⟨r.val + 1, hr⟩, c', true) then sodFin1 n
      else (ρ.lookup q).getD (sodFin0 n)
    have hf : ∀ p ∈ ρ, f p.1 = p.2 := fun p hp => by
      have hlu_p := sod_lookup_eq_some_of_mem hnd hp
      by_cases hpf : p.1 = (r, c, false)
      · exact False.elim (sod_not_mem_fst_of_lookup_none hs2 (hpf ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
      · by_cases hp1 : p.1 = (r, c, true)
        · rcases h0 with hnone | hsome
          · exact False.elim (sod_not_mem_fst_of_lookup_none hnone (hp1 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
          · have heq := hp1 ▸ hlu_p
            rw [hsome, Option.some.injEq] at heq
            simp [f, hp1, heq]
        · by_cases hp2 : p.1 = (⟨r.val + 1, hr⟩, c', true)
          · exact False.elim (sod_not_mem_fst_of_lookup_none hlu (hp2 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
          · simp [f, hpf, hp1, hp2, hlu_p]
    have hv := hsound f hf
    have hne_ft : (r, c, true) ≠ (r, c, false) := by intro h; cases h
    have hne_nxt_f : (⟨r.val + 1, hr⟩, c', true) ≠ (r, c, false) := by intro h; cases h
    have hne_nxt_t : (⟨r.val + 1, hr⟩, c', true) ≠ (r, c, true) := by
      intro h; have := congrArg (fun x : sodQ n => x.1.val) h; dsimp at this; omega
    have hact1 : sodAct f r c = true := by simp [sodAct, f, hne_ft, sodFin1]
    have hsucc : sodSucc f r c = c' := by simp [sodSucc, f]
    have hact2 : sodAct f ⟨r.val + 1, hr⟩ c' = true := by
      simp [sodAct, f, hne_nxt_f, hne_nxt_t, sodFin1]
    simp [sodVerify, hr, hact1, hsucc, hact2] at hv
  | some a' =>
    by_cases ha1 : a' = sodFin1 n
    · subst ha1
      exfalso
      let f : sodQ n → sodAns n := fun q =>
        if q = (r, c, false) then c'
        else if q = (r, c, true) then sodFin1 n
        else (ρ.lookup q).getD (sodFin0 n)
      have hf : ∀ p ∈ ρ, f p.1 = p.2 := fun p hp => by
        have hlu_p := sod_lookup_eq_some_of_mem hnd hp
        by_cases hpf : p.1 = (r, c, false)
        · exact False.elim (sod_not_mem_fst_of_lookup_none hs2 (hpf ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
        · by_cases hp1 : p.1 = (r, c, true)
          · rcases h0 with hnone | hsome
            · exact False.elim (sod_not_mem_fst_of_lookup_none hnone (hp1 ▸ List.mem_map.mpr ⟨p, hp, rfl⟩))
            · have heq := hp1 ▸ hlu_p
              rw [hsome, Option.some.injEq] at heq
              simp [f, hp1, heq]
          · simp [f, hpf, hp1, hlu_p]
      have hv := hsound f hf
      have hne_ft : (r, c, true) ≠ (r, c, false) := by intro h; cases h
      have hne_nxt_f : (⟨r.val + 1, hr⟩, c', true) ≠ (r, c, false) := by intro h; cases h
      have hne_nxt_t : (⟨r.val + 1, hr⟩, c', true) ≠ (r, c, true) := by
        intro h; have := congrArg (fun x : sodQ n => x.1.val) h; dsimp at this; omega
      have hact1 : sodAct f r c = true := by simp [sodAct, f, hne_ft, sodFin1]
      have hsucc : sodSucc f r c = c' := by simp [sodSucc, f]
      have hact2 : sodAct f ⟨r.val + 1, hr⟩ c' = true := by
        simp [sodAct, f, hne_nxt_f, hne_nxt_t, hlu, sodFin1]
      simp [sodVerify, hr, hact1, hsucc, hact2] at hv
    · exact ⟨a', ha1, sod_mem_of_lookup_some hlu⟩

private theorem sodPartCombs_spec (n : Nat) (q : sodQ n) :
    let cp := sodAxComb n (JuntaTerm.one (sodVarCount n)) (sodPartPosAx n q) (sodPartPosAx_mem n q)
    let cn := sodAxComb n (JuntaTerm.one (sodVarCount n)) (sodPartNegAx n q) (sodPartNegAx_mem n q)
    (cp.degBound 1 ∧ cp.juntaWeight = 0 ∧
      ∀ x : Assignment (sodVarCount n),
        cp.eval x = ((List.finRange (sodSide n)).map fun a =>
          (sodLitJunta n q a).toMLPoly.eval x).sum - 1) ∧
    (cn.degBound 1 ∧ cn.juntaWeight = 0 ∧
      ∀ x : Assignment (sodVarCount n),
        cn.eval x = 1 - ((List.finRange (sodSide n)).map fun a =>
          (sodLitJunta n q a).toMLPoly.eval x).sum) := by
  refine ⟨⟨sodAxComb_degBound _ _ (by simp [JuntaTerm.deg_one]; exact sodPartPosAx_maxDeg n q),
    sodAxComb_jw _ _, fun x => ?_⟩,
    ⟨sodAxComb_degBound _ _ (by simp [JuntaTerm.deg_one]; exact sodPartNegAx_maxDeg n q),
      sodAxComb_jw _ _, fun x => ?_⟩⟩
  · rw [sodAxComb_eval, JuntaTerm.toMLPoly_eval]
    simp only [JuntaTerm.one, JuntaTerm.evalBool, List.all_nil, ↓reduceIte, Int.one_mul,
      sodPartPosAx_eval]
    congr 1; congr 1
    apply List.map_congr_left; intro a _
    exact (sodLitJunta_eval n q a x).symm
  · rw [sodAxComb_eval, JuntaTerm.toMLPoly_eval]
    simp only [JuntaTerm.one, JuntaTerm.evalBool, List.all_nil, ↓reduceIte, Int.one_mul,
      sodPartNegAx_eval]
    congr 1; congr 1
    apply List.map_congr_left; intro a _
    exact (sodLitJunta_eval n q a x).symm

private theorem sodRow0EdgeTerm (n : Nat) (ρ : List (sodQ n × sodAns n))
    (hnd : NodupKeys ρ) (hr_lt : (sodFin0 n).val + 1 < sodSide n) (c' : Fin (sodSide n))
    (hc : ∃ a' : sodAns n, a' ≠ sodFin1 n ∧ ((⟨(sodFin0 n).val + 1, hr_lt⟩, c', true), a') ∈ ρ) :
    ∃ t : SAAlgComb (sodSAAxioms n),
      t.degBound (ρ.length + 2) ∧ t.juntaWeight = 0 ∧
      ∀ x : Assignment (sodVarCount n),
        t.eval x = - ((sodPathJunta n ρ).toMLPoly.eval x *
          (sodLitJunta n (sodFin0 n, sodFin0 n, false) c').toMLPoly.eval x) := by
  let S := sodSide n
  let fin0 := sodFin0 n
  let fin1 := sodFin1 n
  have h1eq : (⟨fin0.val + 1, hr_lt⟩ : Fin S) = fin1 := Fin.ext (by simp [fin0, fin1, sodFin0, sodFin1])
  obtain ⟨a', hne', hmem3⟩ := hc
  have hmem3' : ((fin1, c', true), a') ∈ ρ := h1eq ▸ hmem3
  obtain ⟨rem, _, _, _, hlen, _, _, hev⟩ := sodEraseQuery_of_mem n hnd hmem3'
  let c1 := sodAxComb n ((sodPathJunta n rem).mul (sodLitJunta n (fin1, c', true) a'))
    (sodRow0EdgeAx n c') (sodRow0EdgeAx_mem n c')
  let c2 := sodAxComb n ((sodPathJunta n rem).mul (sodLitJunta n (fin0, fin0, false) c'))
    (sodConflictAx n (fin1, c', true) a' fin1) (sodConflictAx_mem n _ hne')
  refine ⟨c1.add c2, ?_, ?_, fun x => ?_⟩
  · refine SAAlgComb.degBound_add (sodAxComb_degBound _ _ ?_) (sodAxComb_degBound _ _ ?_)
    · have hd := sodPathJunta_deg_le n rem
      have hl : (sodLitJunta n (fin1, c', true) a').deg ≤ 1 := (JuntaTerm.deg_ofLit _).le
      have hm := JuntaTerm.deg_mul_le (sodPathJunta n rem) (sodLitJunta n (fin1, c', true) a')
      have ha := sodRow0EdgeAx_maxDeg n c'
      omega
    · have hd := sodPathJunta_deg_le n rem
      have hl : (sodLitJunta n (fin0, fin0, false) c').deg ≤ 1 := (JuntaTerm.deg_ofLit _).le
      have hm := JuntaTerm.deg_mul_le (sodPathJunta n rem) (sodLitJunta n (fin0, fin0, false) c')
      have ha := sodConflictAx_maxDeg n (fin1, c', true) a' fin1
      omega
  · simp only [c1, c2, SAAlgComb.juntaWeight_add, sodAxComb_jw]
  · dsimp only [c1, c2]
    rw [SAAlgComb.eval_add, sodAxComb_eval, sodAxComb_eval, sodRow0EdgeAx_eval, sodConflictAx_eval,
      sodJuntaTerm_mul_eval, sodJuntaTerm_mul_eval, hev x]
    simp only [sodLitJunta_eval]
    ring

private theorem sod_map_neg_mul_sum {α : Type*} (l : List α) (K : Int) (f : α → Int) :
    (l.map fun a => - (K * f a)).sum = - (K * (l.map f).sum) := by
  induction l with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem sodKillByPartition (n : Nat) (ρ : List (sodQ n × sodAns n)) (q : sodQ n)
    (hbranch : ∀ c' : Fin (sodSide n), ∃ t : SAAlgComb (sodSAAxioms n),
      t.degBound (ρ.length + 2) ∧ t.juntaWeight = 0 ∧
      ∀ x : Assignment (sodVarCount n), t.eval x =
        - ((sodPathJunta n ρ).toMLPoly.eval x * (sodLitJunta n q c').toMLPoly.eval x)) :
    ∃ c : SAAlgComb (sodSAAxioms n),
      c.degBound (ρ.length + 2) ∧ c.juntaWeight = 0 ∧
      ∀ x : Assignment (sodVarCount n), c.eval x = - ((sodPathJunta n ρ).toMLPoly.eval x) := by
  let posComb := SAAlgComb.mulJunta (sodPathJunta n ρ)
    (sodAxComb n (JuntaTerm.one (sodVarCount n)) (sodPartPosAx n q) (sodPartPosAx_mem n q))
  let termOf : Fin (sodSide n) → SAAlgComb (sodSAAxioms n) := fun c' => (hbranch c').choose
  refine ⟨posComb.add (SAAlgComb.sumList (sodSAAxioms n) ((List.finRange (sodSide n)).map termOf)),
    ?_, ?_, fun x => ?_⟩
  · refine SAAlgComb.degBound_add ?_ (SAAlgComb.degBound_sumList _ fun t ht => ?_)
    · have hp := (sodPartCombs_spec n q).1.1
      have hd := sodPathJunta_deg_le n ρ
      exact SAAlgComb.degBound_mono (by omega) (SAAlgComb.degBound_mulJunta _ hp)
    · obtain ⟨c', _, rfl⟩ := List.mem_map.mp ht
      exact (hbranch c').choose_spec.1
  · have hpjw : posComb.juntaWeight = 0 := by
      dsimp only [posComb]; rw [SAAlgComb.juntaWeight_mulJunta]
      exact (sodPartCombs_spec n q).1.2.1
    simp only [SAAlgComb.juntaWeight_add, hpjw, Nat.zero_add, SAAlgComb.juntaWeight_sumList,
      List.map_map]
    apply List.sum_eq_zero; intro k hk
    obtain ⟨c', _, rfl⟩ := List.mem_map.mp hk
    exact (hbranch c').choose_spec.2.1
  · have hpe := (sodPartCombs_spec n q).1.2.2 x
    have hpos_ev : posComb.eval x =
        (sodPathJunta n ρ).toMLPoly.eval x *
          (((List.finRange (sodSide n)).map fun c' =>
            (sodLitJunta n q c').toMLPoly.eval x).sum - 1) := by
      dsimp only [posComb]
      rw [SAAlgComb.eval_mulJunta, hpe]
    have hsum_ev : (SAAlgComb.sumList (sodSAAxioms n) ((List.finRange (sodSide n)).map termOf)).eval x =
        ((List.finRange (sodSide n)).map fun c' =>
          - ((sodPathJunta n ρ).toMLPoly.eval x * (sodLitJunta n q c').toMLPoly.eval x)).sum := by
      rw [SAAlgComb.eval_sumList, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun c' _ => (hbranch c').choose_spec.2.2 x)
    rw [SAAlgComb.eval_add, hpos_ev, hsum_ev, sod_map_neg_mul_sum]
    ring

private theorem sodPathKillsRow0Branch (n : Nat) (ρ : List (sodQ n × sodAns n))
    (hnd : NodupKeys ρ) (hr_lt : (sodFin0 n).val + 1 < sodSide n)
    (h0 : ρ.lookup (sodFin0 n, sodFin0 n, true) = none ∨
      ρ.lookup (sodFin0 n, sodFin0 n, true) = some (sodFin1 n))
    (hsound : ∀ f : sodQ n → sodAns n, (∀ p ∈ ρ, f p.1 = p.2) →
      sodVerify n f (sodFin0 n, sodFin0 n) = true) :
    ∃ c : SAAlgComb (sodSAAxioms n),
      c.degBound (ρ.length + 2) ∧ c.juntaWeight = 0 ∧
      ∀ x : Assignment (sodVarCount n), c.eval x = - ((sodPathJunta n ρ).toMLPoly.eval x) := by
  let S := sodSide n
  let fin0 := sodFin0 n
  let fin1 := sodFin1 n
  have h1eq : (⟨fin0.val + 1, hr_lt⟩ : Fin S) = fin1 := Fin.ext (by simp [fin0, fin1, sodFin0, sodFin1])
  cases hlu2 : ρ.lookup (fin0, fin0, false) with
  | some c' =>
    obtain ⟨a', hne', hmem3⟩ := sod_lookup_next_inactive_of_some n ρ hnd fin0 fin0 c' hr_lt
      h0 hlu2 hsound
    rw [h1eq] at hmem3
    have hmem2 := sod_mem_of_lookup_some hlu2
    obtain ⟨rem1, _, hnd1, _, hlen1, _, hkeep1, hev1⟩ := sodEraseQuery_of_mem n hnd hmem2
    have hne32 : (fin1, c', true) ≠ (fin0, fin0, false) := by
      intro h; exact Bool.noConfusion (congrArg (fun x : sodQ n => x.2.2) h)
    obtain ⟨rem2, _, _, _, hlen2, _, _, hev2⟩ :=
      sodEraseQuery_of_mem n hnd1 (hkeep1 _ _ hne32 hmem3)
    refine ⟨sodKillRow0SomeComb n rem2 c' a' hne', ?_, ?_, fun x => ?_⟩
    · dsimp only [sodKillRow0SomeComb, fin0, fin1] at hlen1 hlen2 ⊢
      refine SAAlgComb.degBound_add (sodAxComb_degBound _ _ ?_) (sodAxComb_degBound _ _ ?_)
      · have hd := sodPathJunta_deg_le n rem2
        have hl := sodLitJunta_deg_le n (sodFin1 n, c', true) a'
        have hm := JuntaTerm.deg_mul_le (sodPathJunta n rem2)
          (sodLitJunta n (sodFin1 n, c', true) a')
        have ha := sodRow0EdgeAx_maxDeg n c'
        omega
      · have hd := sodPathJunta_deg_le n rem2
        have hl := sodLitJunta_deg_le n (sodFin0 n, sodFin0 n, false) c'
        have hm := JuntaTerm.deg_mul_le (sodPathJunta n rem2)
          (sodLitJunta n (sodFin0 n, sodFin0 n, false) c')
        have ha := sodConflictAx_maxDeg n (sodFin1 n, c', true) a' (sodFin1 n)
        omega
    · simp only [sodKillRow0SomeComb, SAAlgComb.juntaWeight_add, sodAxComb_jw, Nat.add_zero]
    · dsimp only [sodKillRow0SomeComb, fin0, fin1] at hev1 hev2 ⊢
      rw [SAAlgComb.eval_add, sodAxComb_eval, sodAxComb_eval, sodRow0EdgeAx_eval, sodConflictAx_eval,
        sodJuntaTerm_mul_eval, sodJuntaTerm_mul_eval, hev1 x, hev2 x]
      simp only [sodLitJunta_eval]
      ring
  | none =>
    have hall := sod_lookup_next_inactive_of_none n ρ hnd fin0 fin0 hr_lt h0 hlu2 hsound
    exact sodKillByPartition n ρ (fin0, fin0, false) fun c' =>
      sodRow0EdgeTerm n ρ hnd hr_lt c' (hall c')

private theorem sodMidEdgeTerm (n : Nat) (ρ rem0 : List (sodQ n × sodAns n))
    (r c : Fin (sodSide n)) (hnd0 : NodupKeys rem0) (hr_lt : r.val + 1 < sodSide n)
    (hlen0 : rem0.length + 1 = ρ.length)
    (hkeep0 : ∀ q' a', q' ≠ (r, c, true) → (q', a') ∈ ρ → (q', a') ∈ rem0)
    (hev0 : ∀ x : Assignment (sodVarCount n), (sodPathJunta n ρ).toMLPoly.eval x =
      (sodLitJunta n (r, c, true) (sodFin1 n)).toMLPoly.eval x * (sodPathJunta n rem0).toMLPoly.eval x)
    (c' : Fin (sodSide n))
    (hc : ∃ a' : sodAns n, a' ≠ sodFin1 n ∧ ((⟨r.val + 1, hr_lt⟩, c', true), a') ∈ ρ) :
    ∃ t : SAAlgComb (sodSAAxioms n),
      t.degBound (ρ.length + 2) ∧ t.juntaWeight = 0 ∧
      ∀ x : Assignment (sodVarCount n),
        t.eval x = - ((sodPathJunta n ρ).toMLPoly.eval x *
          (sodLitJunta n (r, c, false) c').toMLPoly.eval x) := by
  let S := sodSide n
  let fin1 := sodFin1 n
  let rSub : Fin (S - 1) := ⟨r.val, by omega⟩
  obtain ⟨a', hne', hmem3⟩ := hc
  have hne31 : (⟨r.val + 1, hr_lt⟩, c', true) ≠ (r, c, true) := by
    intro h; have := congrArg (fun x : sodQ n => x.1.val) h; dsimp at this; omega
  obtain ⟨rem, _, _, _, hlen, _, _, hev⟩ :=
    sodEraseQuery_of_mem n hnd0 (hkeep0 _ _ hne31 hmem3)
  let c1 := sodAxComb n ((sodPathJunta n rem).mul (sodLitJunta n (⟨r.val + 1, hr_lt⟩, c', true) a'))
    (sodEdgeAx n rSub c c') (sodEdgeAx_mem n rSub c c')
  let c2 := sodAxComb n
    (((sodPathJunta n rem).mul (sodLitJunta n (r, c, true) fin1)).mul (sodLitJunta n (r, c, false) c'))
    (sodConflictAx n (⟨r.val + 1, hr_lt⟩, c', true) a' fin1) (sodConflictAx_mem n _ hne')
  refine ⟨c1.add c2, ?_, ?_, fun x => ?_⟩
  · refine SAAlgComb.degBound_add (sodAxComb_degBound _ _ ?_) (sodAxComb_degBound _ _ ?_)
    · have hd := sodPathJunta_deg_le n rem
      have hl := sodLitJunta_deg_le n (⟨r.val + 1, hr_lt⟩, c', true) a'
      have hm := JuntaTerm.deg_mul_le (sodPathJunta n rem)
        (sodLitJunta n (⟨r.val + 1, hr_lt⟩, c', true) a')
      have ha := sodEdgeAx_maxDeg n rSub c c'
      omega
    · have hd := sodPathJunta_deg_le n rem
      have hl1 := sodLitJunta_deg_le n (r, c, true) fin1
      have hl2 := sodLitJunta_deg_le n (r, c, false) c'
      have hm1 := JuntaTerm.deg_mul_le (sodPathJunta n rem) (sodLitJunta n (r, c, true) fin1)
      have hm2 := JuntaTerm.deg_mul_le ((sodPathJunta n rem).mul (sodLitJunta n (r, c, true) fin1))
        (sodLitJunta n (r, c, false) c')
      have ha := sodConflictAx_maxDeg n (⟨r.val + 1, hr_lt⟩, c', true) a' fin1
      omega
  · simp only [c1, c2, SAAlgComb.juntaWeight_add, sodAxComb_jw, Nat.add_zero]
  · dsimp only [c1, c2, fin1, rSub] at hr_lt ⊢
    have hrEta : (⟨(⟨r.val, by omega⟩ : Fin (sodSide n - 1)).val,
        lt_of_lt_of_le (⟨r.val, by omega⟩ : Fin (sodSide n - 1)).isLt (Nat.sub_le _ 1)⟩ :
        Fin (sodSide n)) = r := Fin.ext rfl
    have hrNext : (⟨(⟨r.val, by omega⟩ : Fin (sodSide n - 1)).val + 1,
        by have := (⟨r.val, by omega⟩ : Fin (sodSide n - 1)).isLt; have := sodSide_ge n; omega⟩ :
        Fin (sodSide n)) = ⟨r.val + 1, hr_lt⟩ := Fin.ext rfl
    rw [SAAlgComb.eval_add, sodAxComb_eval, sodAxComb_eval, sodEdgeAx_eval, sodConflictAx_eval,
      hrEta, hrNext, sodJuntaTerm_mul_eval, sodJuntaTerm_mul_eval, sodJuntaTerm_mul_eval,
      hev0 x, hev x]
    simp only [sodLitJunta_eval]
    ring

private theorem sodPathKillsImpl (n : Nat) (ρ : List (sodQ n × sodAns n))
    (s : Fin (sodSide n) × Fin (sodSide n)) (hnd : NodupKeys ρ)
    (hsound : ∀ f : sodQ n → sodAns n, (∀ p ∈ ρ, f p.1 = p.2) → sodVerify n f s = true) :
    ∃ c : SAAlgComb (sodSAAxioms n),
      c.degBound (ρ.length + 2) ∧ c.juntaWeight = 0 ∧
      ∀ x : Assignment (sodVarCount n), c.eval x = - ((sodPathJunta n ρ).toMLPoly.eval x) := by
  rcases s with ⟨r, c⟩
  let S := sodSide n
  let fin0 := sodFin0 n
  let fin1 := sodFin1 n
  by_cases hr_last : r.val + 1 = S
  · have hmem := sod_lookup_act_last_of_sound n ρ hnd c r hr_last hsound
    obtain ⟨rem, _, _, _, hlen, _, _, hev⟩ := sodEraseQuery_of_mem n hnd hmem
    have hr' : r = ⟨sodSide n - 1,
        Nat.sub_lt (lt_of_lt_of_le (by omega) (sodSide_ge n)) Nat.zero_lt_one⟩ :=
      Fin.ext (by dsimp only; dsimp only [S] at hr_last; omega)
    refine ⟨sodAxComb n (sodPathJunta n rem) (sodBotAx n c) (sodBotAx_mem n c), ?_,
      sodAxComb_jw _ _, fun x => ?_⟩
    · refine sodAxComb_degBound _ _ ?_
      have hd := sodPathJunta_deg_le n rem
      have hb := sodBotAx_maxDeg n c
      omega
    · rw [sodAxComb_eval, sodBotAx_eval, hev x, ← hr']
      simp only [sodLitJunta_eval]
      ring
  · have hr_lt : r.val + 1 < sodSide n := by have := r.isLt; dsimp only [S] at hr_last; omega
    by_cases h00 : r.val = 0 ∧ c.val = 0
    · have hr0 : r = fin0 := Fin.ext h00.1
      have hc0 : c = fin0 := Fin.ext h00.2
      subst hr0 hc0
      cases hlu1 : ρ.lookup (fin0, fin0, true) with
      | none => exact sodPathKillsRow0Branch n ρ hnd hr_lt (Or.inl hlu1) hsound
      | some a =>
        by_cases ha1 : a = fin1
        · subst ha1
          exact sodPathKillsRow0Branch n ρ hnd hr_lt (Or.inr hlu1) hsound
        · have hmem1 := sod_mem_of_lookup_some hlu1
          obtain ⟨rem, _, _, _, hlen, _, _, hev⟩ := sodEraseQuery_of_mem n hnd hmem1
          let k1 : sodQ n := (fin0, fin0, true)
          let c1 := sodAxComb n ((sodPathJunta n rem).mul (sodLitJunta n k1 a))
            (sodStartAx n) (sodStartAx_mem n)
          let c2 := sodAxComb n (sodPathJunta n rem) (sodConflictAx n k1 a fin1)
            (sodConflictAx_mem n k1 ha1)
          refine ⟨c1.add c2, ?_, ?_, fun x => ?_⟩
          · refine SAAlgComb.degBound_add (sodAxComb_degBound _ _ ?_) (sodAxComb_degBound _ _ ?_)
            · have hd := sodPathJunta_deg_le n rem
              have hl := sodLitJunta_deg_le n k1 a
              have hm := JuntaTerm.deg_mul_le (sodPathJunta n rem) (sodLitJunta n k1 a)
              have hs := sodStartAx_maxDeg n
              omega
            · have hd := sodPathJunta_deg_le n rem
              have hc := sodConflictAx_maxDeg n k1 a fin1
              omega
          · simp only [c1, c2, SAAlgComb.juntaWeight_add, sodAxComb_jw]
          · dsimp only [c1, c2]
            rw [SAAlgComb.eval_add, sodAxComb_eval, sodAxComb_eval, sodStartAx_eval,
              sodConflictAx_eval, sodJuntaTerm_mul_eval, hev x]
            simp only [sodLitJunta_eval]
            ring
    · have hmem1 := sod_lookup_act_mid_of_sound n ρ hnd r c h00 hr_lt hsound
      obtain ⟨rem0, _, hnd0, _, hlen0, _, hkeep0, hev0⟩ := sodEraseQuery_of_mem n hnd hmem1
      let rSub : Fin (sodSide n - 1) := ⟨r.val, by omega⟩
      cases hlu2 : ρ.lookup (r, c, false) with
      | some c' =>
        obtain ⟨a', hne', hmem3⟩ := sod_lookup_next_inactive_of_some n ρ hnd r c c' hr_lt
          (Or.inr (sod_lookup_eq_some_of_mem hnd hmem1)) hlu2 hsound
        have hmem2 := sod_mem_of_lookup_some hlu2
        have hne21 : (r, c, false) ≠ (r, c, true) := by intro h; cases h
        obtain ⟨rem1, _, hnd1, _, hlen1, _, hkeep1, hev1⟩ :=
          sodEraseQuery_of_mem n hnd0 (hkeep0 _ _ hne21 hmem2)
        have hne31 : (⟨r.val + 1, hr_lt⟩, c', true) ≠ (r, c, true) := by
          intro h; have := congrArg (fun x : sodQ n => x.1.val) h; dsimp at this; omega
        have hne32 : (⟨r.val + 1, hr_lt⟩, c', true) ≠ (r, c, false) := by intro h; cases h
        obtain ⟨rem2, _, _, _, hlen2, _, _, hev2⟩ :=
          sodEraseQuery_of_mem n hnd1 (hkeep1 _ _ hne32 (hkeep0 _ _ hne31 hmem3))
        refine ⟨sodKillEdgeSomeComb n r hr_lt c c' a' rem2 hne', ?_, ?_, fun x => ?_⟩
        · dsimp only [sodKillEdgeSomeComb, fin1] at hlen0 hlen1 hlen2 ⊢
          refine SAAlgComb.degBound_add (sodAxComb_degBound _ _ ?_) (sodAxComb_degBound _ _ ?_)
          · have hd := sodPathJunta_deg_le n rem2
            have hl := sodLitJunta_deg_le n (⟨r.val + 1, hr_lt⟩, c', true) a'
            have hm := JuntaTerm.deg_mul_le (sodPathJunta n rem2)
              (sodLitJunta n (⟨r.val + 1, hr_lt⟩, c', true) a')
            have ha := sodEdgeAx_maxDeg n ⟨r.val, by omega⟩ c c'
            omega
          · have hd := sodPathJunta_deg_le n rem2
            have hl1 := sodLitJunta_deg_le n (r, c, true) (sodFin1 n)
            have hl2 := sodLitJunta_deg_le n (r, c, false) c'
            have hm1 := JuntaTerm.deg_mul_le (sodPathJunta n rem2) (sodLitJunta n (r, c, true) (sodFin1 n))
            have hm2 := JuntaTerm.deg_mul_le ((sodPathJunta n rem2).mul (sodLitJunta n (r, c, true) (sodFin1 n)))
              (sodLitJunta n (r, c, false) c')
            have ha := sodConflictAx_maxDeg n (⟨r.val + 1, hr_lt⟩, c', true) a' (sodFin1 n)
            omega
        · simp only [sodKillEdgeSomeComb, SAAlgComb.juntaWeight_add, sodAxComb_jw, Nat.add_zero]
        · dsimp only [sodKillEdgeSomeComb, fin1] at hev0 hev1 hev2 ⊢
          have hrEta : (⟨(⟨r.val, by omega⟩ : Fin (sodSide n - 1)).val,
              lt_of_lt_of_le (⟨r.val, by omega⟩ : Fin (sodSide n - 1)).isLt (Nat.sub_le _ 1)⟩ :
              Fin (sodSide n)) = r := Fin.ext rfl
          have hrNext : (⟨(⟨r.val, by omega⟩ : Fin (sodSide n - 1)).val + 1,
              by have := (⟨r.val, by omega⟩ : Fin (sodSide n - 1)).isLt; have := sodSide_ge n; omega⟩ :
              Fin (sodSide n)) = ⟨r.val + 1, hr_lt⟩ := Fin.ext rfl
          rw [SAAlgComb.eval_add, sodAxComb_eval, sodAxComb_eval, sodEdgeAx_eval,
            sodConflictAx_eval, hrEta, hrNext, sodJuntaTerm_mul_eval, sodJuntaTerm_mul_eval,
            sodJuntaTerm_mul_eval, hev0 x, hev1 x, hev2 x]
          simp only [sodLitJunta_eval]
          ring
      | none =>
        have hall := sod_lookup_next_inactive_of_none n ρ hnd r c hr_lt
          (Or.inr (sod_lookup_eq_some_of_mem hnd hmem1)) hlu2 hsound
        exact sodKillByPartition n ρ (r, c, false) fun c' =>
          sodMidEdgeTerm n ρ rem0 r c hnd0 hr_lt hlen0 hkeep0 hev0 c' (hall c')

/-- Equivalence between `List.foldr` over `sodLitJunta` and `sodPathJunta`. -/
theorem sodPathJunta_eq_foldr (n : Nat) (ρ : List (sodQ n × sodAns n)) :
    ρ.foldr (fun p acc => (sodLitJunta n p.1 p.2).mul acc) (JuntaTerm.one (sodVarCount n)) =
      sodPathJunta n ρ := by
  induction ρ with
  | nil => rfl
  | cons p rest ih => dsimp only [List.foldr_cons, sodPathJunta]; rw [ih]

/-- Evaluation formula for `sodPathJunta n ρ` on a query-answer assignment `x`. -/
theorem sodPathJunta_eval_eq_one_iff (n : Nat) (ρ : List (sodQ n × sodAns n))
    (x : Assignment (sodVarCount n)) :
    (sodPathJunta n ρ).toMLPoly.eval x = 1 ↔ ∀ p ∈ ρ, x (sodVar n p.1 p.2) = true := by
  induction ρ with
  | nil =>
    simp [sodPathJunta, JuntaTerm.toMLPoly_eval, JuntaTerm.evalBool, JuntaTerm.one]
  | cons p rest ih =>
    rcases p with ⟨q, a⟩
    rw [sodPathJunta, sodJuntaTerm_mul_eval, sodLitJunta_eval,
      JuntaTerm.toMLPoly_eval (sodPathJunta n rest)]
    by_cases hq : x (sodVar n q a) = true
    · simp only [hq, ↓reduceIte, Int.one_mul]
      rw [← JuntaTerm.toMLPoly_eval (sodPathJunta n rest) x, ih]
      simp [hq]
    · have h0 : (sodLitJunta n q a).toMLPoly.eval x = 0 := by simp [sodLitJunta_eval, hq]
      simp only [hq, Bool.false_eq_true, ↓reduceIte, Int.zero_mul, zero_ne_one, false_iff,
        not_forall]
      exact ⟨(q, a), List.mem_cons_self, hq⟩

/-- Boolean `0`/`1` evaluation formula for `sodPathJunta n ρ`. -/
theorem sodPathJunta_eval_zero_or_one (n : Nat) (ρ : List (sodQ n × sodAns n))
    (x : Assignment (sodVarCount n)) :
    (sodPathJunta n ρ).toMLPoly.eval x = 0 ∨ (sodPathJunta n ρ).toMLPoly.eval x = 1 := by
  rw [JuntaTerm.toMLPoly_eval]
  cases (sodPathJunta n ρ).evalBool x <;> simp

private noncomputable def sodPathKillsDom (n : Nat) (ρ : List (sodQ n × sodAns n))
    (s : Fin (sodSide n) × Fin (sodSide n)) (hnd : NodupKeys ρ)
    (hsound : ∀ f : sodQ n → sodAns n, (∀ p ∈ ρ, f p.1 = p.2) → sodVerify n f s = true) :
    Σ' c : SAAlgComb (sodSAAxioms n),
      c.degBound (ρ.length + 2) ∧
      ∀ x : Assignment (sodVarCount n),
        c.eval x = - ((ρ.foldr (fun p acc => (sodLitJunta n p.1 p.2).mul acc)
          (JuntaTerm.one (sodVarCount n))).toMLPoly.eval x) :=
  let hex := sodPathKillsImpl n ρ s hnd hsound
  ⟨hex.choose, hex.choose_spec.1, fun x => by
    rw [hex.choose_spec.2.2 x, sodPathJunta_eq_foldr]⟩

/-- Choice-free `SAQueryDomain` for `sodProblem n`. -/
noncomputable def sodSAQueryDomain (n : Nat) : SAQueryDomain (sodSAAxioms n) (sodProblem n) where
  ansList := List.finRange (sodSide n)
  ansComplete := List.mem_finRange
  litJunta := sodLitJunta n
  litDeg q a := (JuntaTerm.deg_ofLit _).le
  partPos q := sodAxComb n (JuntaTerm.one (sodVarCount n)) (sodPartPosAx n q) (sodPartPosAx_mem n q)
  partPosDeg q := (sodPartCombs_spec n q).1.1
  partPos_eq q x := (sodPartCombs_spec n q).1.2.2 x
  partNeg q := sodAxComb n (JuntaTerm.one (sodVarCount n)) (sodPartNegAx n q) (sodPartNegAx_mem n q)
  partNegDeg q := (sodPartCombs_spec n q).2.1
  partNeg_eq q x := (sodPartCombs_spec n q).2.2.2 x
  conflictNeg J q a₁ a₂ hne := sodAxComb n J (sodConflictAx n q a₁ a₂) (sodConflictAx_mem n q hne)
  conflictNegDeg J q a₁ a₂ hne :=
    sodAxComb_degBound J (sodConflictAx_mem n q hne) (by have := sodConflictAx_maxDeg n q a₁ a₂; omega)
  conflictNeg_eq J q a₁ a₂ hne x := by
    dsimp only [sodProblem] at q a₁ a₂
    rw [sodAxComb_eval, sodConflictAx_eval, sodLitJunta_eval, sodLitJunta_eval]
    ring
  extendTotal ρ hnd := by
    dsimp only [sodProblem] at ρ hnd ⊢
    exact ⟨fun q => (ρ.lookup q).getD (sodFin0 n), fun p hp => by
      simp [sod_lookup_eq_some_of_mem hnd hp]⟩
  pathKills := sodPathKillsDom n

/-- `sodSAQueryDomain n` satisfies `SAQueryDomain.NoJunta` (`juntaWeight = 0`). -/
theorem sodSAQueryDomain_noJunta (n : Nat) : (sodSAQueryDomain n).NoJunta where
  partPos_jw q := sodAxComb_jw _ (sodPartPosAx_mem n q)
  partNeg_jw q := sodAxComb_jw _ (sodPartNegAx_mem n q)
  conflictNeg_jw J q _ _ hne := sodAxComb_jw J (sodConflictAx_mem n q hne)
  pathKills_jw ρ s hnd hsound := (sodPathKillsImpl n ρ s hnd hsound).choose_spec.2.1

/-! ## Section 3: GHJMPRT Lemma 13 Glueability Compiler (`SoD → SinkOfLine`) -/

private theorem sod_nodup_length_le_of_subset {α : Type*} [DecidableEq α] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: rest, l₂, hnd, hsub => by
    have ha : a ∈ l₂ := hsub a List.mem_cons_self
    have hnd' := (List.nodup_cons.mp hnd).2
    have hna : a ∉ rest := (List.nodup_cons.mp hnd).1
    have hsub' : ∀ x ∈ rest, x ∈ l₂.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun heq => hna (by rw [← heq]; exact hx))).mpr
        (hsub x (List.mem_cons_of_mem _ hx))
    have ih := sod_nodup_length_le_of_subset hnd' hsub'
    have hlen : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha]
      exact Nat.sub_add_cancel (List.length_pos_of_mem ha)
    dsimp only [List.length_cons]
    omega

private theorem sod_find?_spec {α : Type*} {p : α → Bool} :
    ∀ {l : List α} {a : α}, l.find? p = some a → a ∈ l ∧ p a = true
  | [], _, h => by cases h
  | x :: rest, a, h => by
    dsimp only [List.find?] at h
    cases hx : p x
    · rw [hx] at h
      obtain ⟨hm, hp⟩ := sod_find?_spec h
      exact ⟨List.mem_cons_of_mem _ hm, hp⟩
    · rw [hx] at h
      injection h with hxa
      subst hxa
      exact ⟨List.mem_cons_self, hx⟩

private theorem sod_pigeonhole_fresh_col (n : Nat) (σ : List (sodQ n × sodAns n))
    (r : Fin (sodSide n)) (hlen : σ.length < sodSide n) :
    ∃ c : Fin (sodSide n), ∀ p ∈ σ, p.1.1 = r → p.1.2.1 ≠ c := by
  let used : List (Fin (sodSide n)) := σ.filterMap fun p => if p.1.1 = r then some p.1.2.1 else none
  have hused_len_aux : ∀ l : List (sodQ n × sodAns n),
      (l.filterMap fun p => if p.1.1 = r then some p.1.2.1 else none).length ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons p rest ih =>
      dsimp only [List.filterMap_cons, List.length_cons]
      by_cases hr' : p.1.1 = r
      · simp only [hr', ↓reduceIte, List.length_cons]; omega
      · simp only [hr', ↓reduceIte]; omega
  have hused_len : used.length ≤ σ.length := hused_len_aux σ
  have hnot_all : ¬ ∀ c ∈ List.finRange (sodSide n), c ∈ used := by
    intro hall
    have hle := sod_nodup_length_le_of_subset (List.nodup_finRange (sodSide n)) hall
    rw [List.length_finRange] at hle
    omega
  cases hfind : (List.finRange (sodSide n)).find? (fun c => decide (c ∉ used)) with
  | none =>
    exfalso
    apply hnot_all
    intro c hc
    have hfalse := List.find?_eq_none.mp hfind c hc
    by_contra hnu
    exact hfalse (decide_eq_true hnu)
  | some c =>
    obtain ⟨_, hpc⟩ := sod_find?_spec hfind
    have hc_not : c ∉ used := of_decide_eq_true hpc
    refine ⟨c, fun p hp hr heq => hc_not ?_⟩
    exact List.mem_filterMap.mpr ⟨p, hp, by simp [hr, heq]⟩

/-- Witness a `sodVerify n` solution directly from a partial assignment list `ρ` if possible. -/
def sodWitSol (n : Nat) (ρ : List (sodQ n × sodAns n)) :
    Option (Fin (sodSide n) × Fin (sodSide n)) :=
  if ρ.any (fun p => decide (p.1 = (sodFin0 n, sodFin0 n, true) ∧ p.2 ≠ sodFin1 n)) then
    some (sodFin0 n, sodFin0 n)
  else
    match ρ.find? fun p =>
        decide (p.1.1.val + 1 = sodSide n ∧ p.1.2.2 = true ∧ p.2 = sodFin1 n) with
    | some p => some (p.1.1, p.1.2.1)
    | none =>
      match ρ.find? fun p =>
          if hr : p.1.1.val + 1 < sodSide n then
            p.1.2.2 == false &&
              ρ.any (fun p₁ => decide (p₁ = ((p.1.1, p.1.2.1, true), sodFin1 n))) &&
              ρ.any (fun p₂ => decide (p₂.1 = (⟨p.1.1.val + 1, hr⟩, p.2, true) ∧ p₂.2 ≠ sodFin1 n))
          else false with
      | some p => some (p.1.1, p.1.2.1)
      | none => none

/-- Soundness of `sodWitSol`: `sodWitSol n ρ = some s` forces `sodVerify n x s = true`. -/
theorem sodWitSol_sound (n : Nat) (ρ : List (sodQ n × sodAns n))
    (s : Fin (sodSide n) × Fin (sodSide n)) (x : sodQ n → sodAns n)
    (hw : sodWitSol n ρ = some s) (hx : ∀ p ∈ ρ, x p.1 = p.2) :
    sodVerify n x s = true := by
  dsimp only [sodWitSol] at hw
  split_ifs at hw with hany
  · injection hw with hs
    subst hs
    obtain ⟨p, hp, hdp⟩ := List.any_eq_true.mp hany
    obtain ⟨hp1, hp2⟩ := of_decide_eq_true hdp
    have hxv : x (sodFin0 n, sodFin0 n, true) = p.2 := hp1 ▸ hx p hp
    have hne1 : (x (sodFin0 n, sodFin0 n, true)).val ≠ 1 := fun h =>
      hp2 (Fin.ext (by rw [hxv] at h; simp [sodFin1, h]))
    have hact : sodAct x (sodFin0 n) (sodFin0 n) = false := by simp [sodAct, hne1]
    dsimp only [sodVerify]
    refine Bool.or_eq_true_iff.mpr (Or.inl (Bool.and_eq_true_iff.mpr ⟨by simp [sodFin0], ?_⟩))
    simp [hact]
  · cases hf1 : ρ.find? (fun p =>
        decide (p.1.1.val + 1 = sodSide n ∧ p.1.2.2 = true ∧ p.2 = sodFin1 n)) with
    | some p =>
      rw [hf1] at hw
      injection hw with hs
      subst hs
      obtain ⟨hp, hdp⟩ := sod_find?_spec hf1
      obtain ⟨hr_last, hbool, ha1⟩ := of_decide_eq_true hdp
      have hq : (p.1.1, p.1.2.1, true) = p.1 := by
        rcases p with ⟨⟨r, c, b⟩, a⟩; dsimp only at hbool ⊢; subst hbool; rfl
      have hx1 : x (p.1.1, p.1.2.1, true) = sodFin1 n := by rw [hq, hx p hp, ha1]
      have hact : sodAct x p.1.1 p.1.2.1 = true := by simp [sodAct, hx1, sodFin1]
      have hnot : ¬ (p.1.1.val + 1 < sodSide n) := by omega
      dsimp only [sodVerify]
      simp [hnot, hact]
    | none =>
      rw [hf1] at hw
      cases hf2 : ρ.find? (fun p =>
          if hr : p.1.1.val + 1 < sodSide n then
            p.1.2.2 == false &&
              ρ.any (fun p₁ => decide (p₁ = ((p.1.1, p.1.2.1, true), sodFin1 n))) &&
              ρ.any (fun p₂ => decide (p₂.1 = (⟨p.1.1.val + 1, hr⟩, p.2, true) ∧ p₂.2 ≠ sodFin1 n))
          else false) with
      | none => rw [hf2] at hw; cases hw
      | some p =>
        rw [hf2] at hw
        injection hw with hs
        subst hs
        obtain ⟨hp, hdp⟩ := sod_find?_spec hf2
        by_cases hr : p.1.1.val + 1 < sodSide n
        · simp only [hr, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hdp
          rcases hdp with ⟨⟨hb, hany1⟩, hany2⟩
          obtain ⟨p₁, hp₁, hdp₁⟩ := List.any_eq_true.mp hany1
          obtain ⟨p₂, hp₂, hdp₂⟩ := List.any_eq_true.mp hany2
          have hp1_eq := of_decide_eq_true hdp₁
          obtain ⟨hp2_q, hp2_a⟩ := of_decide_eq_true hdp₂
          have hqF : (p.1.1, p.1.2.1, false) = p.1 := by
            rcases p with ⟨⟨r', c', b'⟩, a'⟩; dsimp only at hb ⊢; subst hb; rfl
          have hx_act : sodAct x p.1.1 p.1.2.1 = true := by
            have h1 : x (p.1.1, p.1.2.1, true) = sodFin1 n := by
              have := hx p₁ hp₁; rw [hp1_eq] at this; exact this
            simp [sodAct, h1, sodFin1]
          have hx_succ : sodSucc x p.1.1 p.1.2.1 = p.2 := by
            dsimp only [sodSucc]; rw [hqF, hx p hp]
          have hx_next : sodAct x ⟨p.1.1.val + 1, hr⟩ p.2 = false := by
            have h2 : x (⟨p.1.1.val + 1, hr⟩, p.2, true) = p₂.2 := by rw [← hp2_q]; exact hx p₂ hp₂
            have hne : (x (⟨p.1.1.val + 1, hr⟩, p.2, true)).val ≠ 1 := fun h =>
              hp2_a (Fin.ext (by rw [h2] at h; simp [sodFin1, h]))
            simp [sodAct, hne]
          dsimp only [sodVerify]
          simp [hr, hx_act, hx_succ, hx_next]
        · simp only [hr, ↓reduceDIte] at hdp; cases hdp

/-- Consequences of `sodWitSol n ρ = none` for partial assignment consistency. -/
theorem sodWitSol_none_props (n : Nat) (ρ : List (sodQ n × sodAns n))
    (hnone : sodWitSol n ρ = none) :
    (∀ a, ((sodFin0 n, sodFin0 n, true), a) ∈ ρ → a = sodFin1 n) ∧
    (∀ r c, ((r, c, true), sodFin1 n) ∈ ρ → r.val + 1 < sodSide n) ∧
    (∀ r c c' (hr : r.val + 1 < sodSide n) a',
      ((r, c, false), c') ∈ ρ → ((r, c, true), sodFin1 n) ∈ ρ →
      ((⟨r.val + 1, hr⟩, c', true), a') ∈ ρ → a' = sodFin1 n) := by
  dsimp only [sodWitSol] at hnone
  cases hany : ρ.any (fun p => decide (p.1 = (sodFin0 n, sodFin0 n, true) ∧ p.2 ≠ sodFin1 n)) with
  | true => simp only [hany, ↓reduceIte] at hnone; cases hnone
  | false =>
    simp only [hany, Bool.false_eq_true, ↓reduceIte] at hnone
    cases hf1 : ρ.find? (fun p =>
        decide (p.1.1.val + 1 = sodSide n ∧ p.1.2.2 = true ∧ p.2 = sodFin1 n)) with
    | some p => rw [hf1] at hnone; cases hnone
    | none =>
      rw [hf1] at hnone
      cases hf2 : ρ.find? (fun p =>
          if hr : p.1.1.val + 1 < sodSide n then
            p.1.2.2 == false &&
              ρ.any (fun p₁ => decide (p₁ = ((p.1.1, p.1.2.1, true), sodFin1 n))) &&
              ρ.any (fun p₂ => decide (p₂.1 = (⟨p.1.1.val + 1, hr⟩, p.2, true) ∧ p₂.2 ≠ sodFin1 n))
          else false) with
      | some p => rw [hf2] at hnone; cases hnone
      | none =>
        refine ⟨fun a ha => ?_, fun r c hrc => ?_, fun r c c' hr a' hF hT hN => ?_⟩
        · by_contra hne
          have ht : ρ.any (fun p => decide (p.1 = (sodFin0 n, sodFin0 n, true) ∧ p.2 ≠ sodFin1 n)) =
              true := List.any_eq_true.mpr ⟨((sodFin0 n, sodFin0 n, true), a), ha,
                decide_eq_true ⟨rfl, hne⟩⟩
          rw [ht] at hany; cases hany
        · have hfalse := List.find?_eq_none.mp hf1 ((r, c, true), sodFin1 n) hrc
          have hne_last : r.val + 1 ≠ sodSide n := fun hlast => by
            have heq : decide (r.val + 1 = sodSide n ∧ (true : Bool) = true ∧ sodFin1 n = sodFin1 n) =
                true := decide_eq_true ⟨hlast, rfl, rfl⟩
            dsimp only at hfalse
            rw [heq] at hfalse
            exact hfalse rfl
          have := r.isLt
          omega
        · by_contra hne
          have hfalse := List.find?_eq_none.mp hf2 ((r, c, false), c') hF
          have hany1 : ρ.any (fun p₁ => decide (p₁ = ((r, c, true), sodFin1 n))) = true :=
            List.any_eq_true.mpr ⟨_, hT, decide_eq_true rfl⟩
          have hany2 : ρ.any (fun p₂ =>
              decide (p₂.1 = (⟨r.val + 1, hr⟩, c', true) ∧ p₂.2 ≠ sodFin1 n)) = true :=
            List.any_eq_true.mpr ⟨_, hN, decide_eq_true ⟨rfl, hne⟩⟩
          simp only [hr, ↓reduceDIte, beq_self_eq_true, Bool.true_and, hany1, hany2] at hfalse
          exact hfalse trivial

private theorem sod_partialLeaves_branch_elim {Q Ans Out : Type*} [DecidableEq Q]
    (ansList : List Ans) (q : Q) (k : Ans → QueryDT Q Ans Out)
    (ρ₀ ρ : List (Q × Ans)) (out : Out) (hnd : NodupKeys ρ₀)
    (hmem : (ρ, out) ∈ partialLeaves ansList (.branch q k) ρ₀) :
    ∃ a ρ₁, (q, a) ∈ ρ₁ ∧ ρ₁ ⊆ ρ ∧ NodupKeys ρ₁ ∧
      (∀ p ∈ ρ₀, p ∈ ρ₁) ∧ (∀ p ∈ ρ₁, p = (q, a) ∨ p ∈ ρ₀) ∧
      (ρ, out) ∈ partialLeaves ansList (k a) ρ₁ := by
  unfold partialLeaves at hmem
  cases hlu : ρ₀.lookup q with
  | some a =>
    rw [hlu] at hmem
    have hq : (q, a) ∈ ρ₀ := mem_of_lookup_some hlu
    exact ⟨a, ρ₀, hq, partialLeaves_subset ansList (k a) hmem, hnd,
      fun _ hp => hp, fun _ hp => Or.inr hp, hmem⟩
  | none =>
    rw [hlu] at hmem
    obtain ⟨a, _, ha_mem⟩ := List.mem_flatMap.mp hmem
    have hnq : q ∉ ρ₀.map Prod.fst := not_mem_fst_of_lookup_none hlu
    have hnd₁ : NodupKeys ((q, a) :: ρ₀) := List.nodup_cons.mpr ⟨hnq, hnd⟩
    refine ⟨a, (q, a) :: ρ₀, List.mem_cons_self, partialLeaves_subset ansList (k a) ha_mem,
      hnd₁, fun _ hp => List.mem_cons_of_mem _ hp, fun p hp => List.mem_cons.mp hp, ha_mem⟩

private def sodWalkDownDT (n : Nat) {Out : Type*} :
    Nat → Fin (sodSide n) → Fin (sodSide n) → Out → QueryDT (sodQ n) (sodAns n) Out
  | 0, _, _, out => .leaf out
  | fuel' + 1, r, c, out =>
    if hr : r.val + 1 < sodSide n then
      .branch (r, c, false) fun c' =>
        .branch (⟨r.val + 1, hr⟩, c', true) fun a₁ =>
          if a₁ = sodFin1 n then sodWalkDownDT n fuel' ⟨r.val + 1, hr⟩ c' out
          else .leaf out
    else .leaf out

private theorem sodWalkDownDT_depth (n : Nat) {Out : Type*} :
    ∀ (fuel : Nat) (r c : Fin (sodSide n)) (out : Out),
      (sodWalkDownDT n fuel r c out).DepthLe (2 * fuel)
  | 0, _, _, _ => trivial
  | fuel' + 1, r, c, out => by
    dsimp only [sodWalkDownDT]
    by_cases hr : r.val + 1 < sodSide n
    · simp only [hr, ↓reduceDIte]
      intro c' a₁
      by_cases ha : a₁ = sodFin1 n
      · simp only [ha, ↓reduceIte]
        exact sodWalkDownDT_depth n fuel' ⟨r.val + 1, hr⟩ c' out
      · simp only [ha, ↓reduceIte]
        exact QueryDT.depthLe_mono (Nat.zero_le _) (show QueryDT.DepthLe 0 (.leaf out) from trivial)
    · simp only [hr, ↓reduceDIte]
      exact QueryDT.depthLe_mono (Nat.zero_le _) (show QueryDT.DepthLe 0 (.leaf out) from trivial)

private theorem sodWalkDownDT_eval (n : Nat) {Out : Type*} :
    ∀ (fuel : Nat) (r c : Fin (sodSide n)) (out : Out) (x : sodQ n → sodAns n),
      (sodWalkDownDT n fuel r c out).eval x = out
  | 0, _, _, _, _ => rfl
  | fuel' + 1, r, c, out, x => by
    dsimp only [sodWalkDownDT]
    by_cases hr : r.val + 1 < sodSide n
    · simp only [hr, ↓reduceDIte, QueryDT.eval]
      by_cases ha : x (⟨r.val + 1, hr⟩, x (r, c, false), true) = sodFin1 n
      · simp only [ha, ↓reduceIte]
        exact sodWalkDownDT_eval n fuel' ⟨r.val + 1, hr⟩ (x (r, c, false)) out x
      · simp only [ha, ↓reduceIte]; rfl
    · simp only [hr, ↓reduceDIte]; rfl

private theorem sodWalkDownDT_witnesses (n : Nat) {Out : Type*} :
    ∀ (fuel : Nat) (r c : Fin (sodSide n)) (out out' : Out) (ρ₀ ρ : List (sodQ n × sodAns n)),
      sodSide n - 1 - r.val ≤ fuel → NodupKeys ρ₀ →
      ((r, c, true), sodFin1 n) ∈ ρ₀ →
      (ρ, out') ∈ partialLeaves (List.finRange (sodSide n)) (sodWalkDownDT n fuel r c out) ρ₀ →
      sodWitSol n ρ ≠ none
  | 0, r, c, out, out', ρ₀, ρ, hfuel, hnd₀, hact, hmem => by
    have hnot : ¬ (r.val + 1 < sodSide n) := by omega
    have hr_last : r.val + 1 = sodSide n := by have := r.isLt; omega
    dsimp only [sodWalkDownDT, partialLeaves] at hmem
    simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, _⟩
    intro hnone
    have hw := (sodWitSol_none_props n ρ hnone).2.1 r c hact
    omega
  | fuel' + 1, r, c, out, out', ρ₀, ρ, hfuel, hnd₀, hact, hmem => by
    dsimp only [sodWalkDownDT] at hmem
    by_cases hr : r.val + 1 < sodSide n
    · simp only [hr, ↓reduceDIte] at hmem
      obtain ⟨c', ρ₁, hF, hsub₁, hnd₁, hsub₁₀, _, hmem₁⟩ :=
        sod_partialLeaves_branch_elim _ (r, c, false) _ ρ₀ ρ out' hnd₀ hmem
      obtain ⟨a₁, ρ₂, hN, hsub₂, hnd₂, hsub₂₁, _, hmem₂⟩ :=
        sod_partialLeaves_branch_elim _ (⟨r.val + 1, hr⟩, c', true) _ ρ₁ ρ out' hnd₁ hmem₁
      by_cases ha : a₁ = sodFin1 n
      · subst ha
        simp only [↓reduceIte] at hmem₂
        exact sodWalkDownDT_witnesses n fuel' ⟨r.val + 1, hr⟩ c' out out' ρ₂ ρ
          (by dsimp only; omega) hnd₂ hN hmem₂
      · simp only [ha, ↓reduceIte, partialLeaves, List.mem_singleton, Prod.mk.injEq] at hmem₂
        rcases hmem₂ with ⟨rfl, _⟩
        have hact' : ((r, c, true), sodFin1 n) ∈ ρ := hsub₂₁ _ (hsub₁₀ _ hact)
        have hF' : ((r, c, false), c') ∈ ρ := hsub₂₁ _ hF
        intro hnone
        exact ha ((sodWitSol_none_props n ρ hnone).2.2 r c c' hr a₁ hF' hact' hN)
    · simp only [hr, ↓reduceDIte, partialLeaves, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, _⟩
      intro hnone
      exact hr ((sodWitSol_none_props n ρ hnone).2.1 r c hact)

private def sodFindLowActive (n K : Nat) (acc : List (sodQ n × sodAns n)) :
    Option (Fin (sodSide n) × Fin (sodSide n)) :=
  match acc.find? fun p =>
      decide (p.1.2.2 = true ∧ p.2 = sodFin1 n ∧ sodSide n - K ≤ p.1.1.val) with
  | some p => some (p.1.1, p.1.2.1)
  | none => none

private def sodWalkLowActiveDT (n K : Nat) {Out : Type*} (acc : List (sodQ n × sodAns n)) (out : Out) :
    QueryDT (sodQ n) (sodAns n) Out :=
  match sodFindLowActive n K acc with
  | some (r, c) => sodWalkDownDT n K r c out
  | none => .leaf out

private theorem sodWalkLowActiveDT_depth (n K : Nat) {Out : Type*} (acc : List (sodQ n × sodAns n)) (out : Out) :
    (sodWalkLowActiveDT n K acc out).DepthLe (2 * K) := by
  dsimp only [sodWalkLowActiveDT]
  cases sodFindLowActive n K acc with
  | none => exact QueryDT.depthLe_mono (Nat.zero_le _) (show QueryDT.DepthLe 0 (.leaf out) from trivial)
  | some rc => exact sodWalkDownDT_depth n K rc.1 rc.2 out

private theorem sodWalkLowActiveDT_eval (n K : Nat) {Out : Type*} (acc : List (sodQ n × sodAns n))
    (out : Out) (x : sodQ n → sodAns n) :
    (sodWalkLowActiveDT n K acc out).eval x = out := by
  dsimp only [sodWalkLowActiveDT]
  cases sodFindLowActive n K acc with
  | none => rfl
  | some rc => exact sodWalkDownDT_eval n K rc.1 rc.2 out x

/-- Transform a `QueryDT` to make every non-witnessing leaf 1-step-closed and keep active rows `< S - K`. -/
def sodCloseSubtree (n K : Nat) {Out : Type*} :
    QueryDT (sodQ n) (sodAns n) Out → List (sodQ n × sodAns n) →
    QueryDT (sodQ n) (sodAns n) Out
  | .leaf out, acc => sodWalkLowActiveDT n K acc out
  | .branch q k, acc =>
    if _h : q.2.2 = true then
      .branch q fun a => sodCloseSubtree n K (k a) ((q, a) :: acc)
    else
      .branch q fun c' =>
        .branch (q.1, q.2.1, true) fun a₀ =>
          if hr : q.1.val + 1 < sodSide n then
            .branch (⟨q.1.val + 1, hr⟩, c', true) fun a₁ =>
              sodCloseSubtree n K (k c')
                (((⟨q.1.val + 1, hr⟩, c', true), a₁) :: ((q.1, q.2.1, true), a₀) :: (q, c') :: acc)
          else
            sodCloseSubtree n K (k c') (((q.1, q.2.1, true), a₀) :: (q, c') :: acc)

/-- Depth bound `(sodCloseSubtree n K t acc).DepthLe (3 * d + 2 * K)`. -/
theorem sodCloseSubtree_depth (n K : Nat) {Out : Type*} :
    ∀ {d : Nat} (t : QueryDT (sodQ n) (sodAns n) Out) (acc : List (sodQ n × sodAns n)),
      t.DepthLe d → (sodCloseSubtree n K t acc).DepthLe (3 * d + 2 * K)
  | _, .leaf out, acc, _ =>
    QueryDT.depthLe_mono (Nat.le_add_left _ _) (sodWalkLowActiveDT_depth n K acc out)
  | 0, .branch _ _, _, ht => False.elim ht
  | d' + 1, .branch q k, acc, ht => by
    dsimp only [sodCloseSubtree]
    by_cases hq : q.2.2 = true
    · rw [dite_eq_left_of_eq_true (eq_true hq)]
      refine QueryDT.depthLe_mono (show (3 * d' + 2 * K) + 1 ≤ 3 * (d' + 1) + 2 * K by omega) fun a => ?_
      exact sodCloseSubtree_depth n K (k a) ((q, a) :: acc) (ht a)
    · rw [dite_eq_right_of_eq_false (eq_false hq)]
      refine QueryDT.depthLe_mono (show ((3 * d' + 2 * K + 1) + 1) + 1 ≤ 3 * (d' + 1) + 2 * K by omega)
        fun c' a₀ => ?_
      dsimp only
      by_cases hr : q.1.val + 1 < sodSide n
      · rw [dite_eq_left_of_eq_true (eq_true hr)]
        exact fun _a₁ => sodCloseSubtree_depth n K (k c') _ (ht c')
      · rw [dite_eq_right_of_eq_false (eq_false hr)]
        exact QueryDT.depthLe_mono (Nat.le_succ _) (sodCloseSubtree_depth n K (k c') _ (ht c'))

/-- Evaluation preservation for `sodCloseSubtree`. -/
theorem sodCloseSubtree_eval (n K : Nat) {Out : Type*} :
    ∀ (t : QueryDT (sodQ n) (sodAns n) Out) (acc : List (sodQ n × sodAns n))
      (x : sodQ n → sodAns n),
      (sodCloseSubtree n K t acc).eval x = t.eval x
  | .leaf out, acc, x => sodWalkLowActiveDT_eval n K acc out x
  | .branch q k, acc, x => by
    dsimp only [sodCloseSubtree]
    by_cases hq : q.2.2 = true
    · rw [dite_eq_left_of_eq_true (eq_true hq)]
      exact sodCloseSubtree_eval n K (k (x q)) ((q, x q) :: acc) x
    · rw [dite_eq_right_of_eq_false (eq_false hq)]
      dsimp only [QueryDT.eval]
      by_cases hr : q.1.val + 1 < sodSide n
      · rw [dite_eq_left_of_eq_true (eq_true hr)]
        exact sodCloseSubtree_eval n K (k (x q)) _ x
      · rw [dite_eq_right_of_eq_false (eq_false hr)]
        exact sodCloseSubtree_eval n K (k (x q)) _ x

/-- One-step closure: every edge query `((r, c, false), c')` in `ρ` has both endpoints active-queried. -/
def sodClosed1Step (n : Nat) (ρ : List (sodQ n × sodAns n)) : Prop :=
  ∀ r c c' (hr : r.val + 1 < sodSide n), ((r, c, false), c') ∈ ρ →
    (∃ a₀, ((r, c, true), a₀) ∈ ρ) ∧ ∃ a₁, ((⟨r.val + 1, hr⟩, c', true), a₁) ∈ ρ

/-- Leaf invariants preserved by `sodCloseSubtree` on non-witnessing leaves. -/
theorem sodCloseSubtree_leaf_props (n K : Nat) {Out : Type*} :
    ∀ (t : QueryDT (sodQ n) (sodAns n) Out) (acc ρ₀ ρ : List (sodQ n × sodAns n)) (out : Out),
      NodupKeys ρ₀ → (∀ p, p ∈ acc ↔ p ∈ ρ₀) → sodClosed1Step n ρ₀ →
      (ρ, out) ∈ partialLeaves (List.finRange (sodSide n)) (sodCloseSubtree n K t acc) ρ₀ →
      sodWitSol n ρ = none →
      sodClosed1Step n ρ ∧
        ∀ r c, ((r, c, true), sodFin1 n) ∈ ρ → r.val < sodSide n - K
  | .leaf out, acc, ρ₀, ρ, out', hnd₀, hacc, hcl₀, hmem, hnone => by
    dsimp only [sodCloseSubtree, sodWalkLowActiveDT] at hmem
    cases hfind : sodFindLowActive n K acc with
    | some rc =>
      rw [hfind] at hmem
      rcases rc with ⟨r, c⟩
      dsimp only at hmem
      dsimp only [sodFindLowActive] at hfind
      cases hf : acc.find? (fun p =>
          decide (p.1.2.2 = true ∧ p.2 = sodFin1 n ∧ sodSide n - K ≤ p.1.1.val)) with
      | none => rw [hf] at hfind; cases hfind
      | some p =>
        rw [hf] at hfind
        injection hfind with hrc
        obtain ⟨hp_acc, hdp⟩ := sod_find?_spec hf
        obtain ⟨hb, ha1, hrow⟩ := of_decide_eq_true hdp
        have hp_ρ₀ : ((r, c, true), sodFin1 n) ∈ ρ₀ := by
          have hp0 := (hacc p).mp hp_acc
          rcases p with ⟨⟨r', c', b'⟩, a'⟩
          dsimp only at hb ha1 hrc ⊢
          subst hb ha1
          cases hrc
          exact hp0
        exact False.elim (sodWalkDownDT_witnesses n K r c out out' ρ₀ ρ
          (by have : sodSide n - K ≤ r.val := by
                rcases p with ⟨⟨r', c', b'⟩, a'⟩; dsimp only at hrow hrc ⊢; cases hrc; exact hrow
              omega)
          hnd₀ hp_ρ₀ hmem hnone)
    | none =>
      rw [hfind] at hmem
      dsimp only at hmem
      simp only [partialLeaves, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, _⟩
      refine ⟨hcl₀, fun r c hact => ?_⟩
      dsimp only [sodFindLowActive] at hfind
      cases hf : acc.find? (fun p =>
          decide (p.1.2.2 = true ∧ p.2 = sodFin1 n ∧ sodSide n - K ≤ p.1.1.val)) with
      | some p => rw [hf] at hfind; cases hfind
      | none =>
        have hfalse := List.find?_eq_none.mp hf ((r, c, true), sodFin1 n) ((hacc _).mpr hact)
        by_contra hge
        have hlow : sodSide n - K ≤ r.val := by omega
        have hd : decide (((true : Bool) = true) ∧ (sodFin1 n = sodFin1 n) ∧ (sodSide n - K ≤ r.val)) = true :=
          decide_eq_true ⟨rfl, rfl, hlow⟩
        dsimp only at hfalse
        rw [hd] at hfalse
        exact hfalse rfl
  | .branch q k, acc, ρ₀, ρ, out', hnd₀, hacc, hcl₀, hmem, hnone => by
    dsimp only [sodCloseSubtree] at hmem
    by_cases hq : q.2.2 = true
    · simp only [hq, ↓reduceDIte] at hmem
      obtain ⟨a, ρ₁, hqa, _, hnd₁, hsub₁₀, hor₁, hmem₁⟩ :=
        sod_partialLeaves_branch_elim _ q _ ρ₀ ρ out' hnd₀ hmem
      have hacc₁ : ∀ p, p ∈ ((q, a) :: acc) ↔ p ∈ ρ₁ := fun p => by
        constructor
        · intro hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hqa
          · exact hsub₁₀ p ((hacc p).mp hp')
        · intro hp
          rcases hor₁ p hp with rfl | hp₀
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ ((hacc p).mpr hp₀)
      have hcl₁ : sodClosed1Step n ρ₁ := fun r c c' hr hmemF => by
        rcases hor₁ _ hmemF with heq | hmemF₀
        · have hb : q.2.2 = false := by have := congrArg (fun p : sodQ n × sodAns n => p.1.2.2) heq; exact this.symm
          rw [hb] at hq; cases hq
        · obtain ⟨⟨a₀, ha₀⟩, ⟨a₁, ha₁⟩⟩ := hcl₀ r c c' hr hmemF₀
          exact ⟨⟨a₀, hsub₁₀ _ ha₀⟩, ⟨a₁, hsub₁₀ _ ha₁⟩⟩
      exact sodCloseSubtree_leaf_props n K (k a) ((q, a) :: acc) ρ₁ ρ out'
        hnd₁ hacc₁ hcl₁ hmem₁ hnone
    · rw [dite_eq_right_of_eq_false (eq_false hq)] at hmem
      have hbf : q.2.2 = false := by cases hb : q.2.2 <;> simp_all
      have hqeq : q = (q.1, q.2.1, false) := by
        rcases q with ⟨r₀, c₀, b₀⟩; dsimp only at hbf ⊢; subst hbf; rfl
      obtain ⟨c', ρ₁, hc', _, hnd₁, hsub₁₀, hor₁, hmem₁⟩ :=
        sod_partialLeaves_branch_elim _ q _ ρ₀ ρ out' hnd₀ hmem
      obtain ⟨a₀, ρ₂, ha₀, _, hnd₂, hsub₂₁, hor₂, hmem₂⟩ :=
        sod_partialLeaves_branch_elim _ (q.1, q.2.1, true) _ ρ₁ ρ out' hnd₁ hmem₁
      by_cases hr : q.1.val + 1 < sodSide n
      · simp only [hr, ↓reduceDIte] at hmem₂
        obtain ⟨a₁, ρ₃, ha₁, _, hnd₃, hsub₃₂, hor₃, hmem₃⟩ :=
          sod_partialLeaves_branch_elim _ (⟨q.1.val + 1, hr⟩, c', true) _ ρ₂ ρ out' hnd₂ hmem₂
        have hacc₃ : ∀ p, p ∈ (((⟨q.1.val + 1, hr⟩, c', true), a₁) :: ((q.1, q.2.1, true), a₀) ::
            (q, c') :: acc) ↔ p ∈ ρ₃ := fun p => by
          constructor
          · intro hp
            rcases List.mem_cons.mp hp with rfl | hp1
            · exact ha₁
            · rcases List.mem_cons.mp hp1 with rfl | hp2
              · exact hsub₃₂ _ ha₀
              · rcases List.mem_cons.mp hp2 with rfl | hp3
                · exact hsub₃₂ _ (hsub₂₁ _ hc')
                · exact hsub₃₂ _ (hsub₂₁ _ (hsub₁₀ _ ((hacc p).mp hp3)))
          · intro hp
            rcases hor₃ p hp with rfl | hp2
            · exact List.mem_cons_self
            · rcases hor₂ p hp2 with rfl | hp1
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases hor₁ p hp1 with rfl | hp0
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    ((hacc p).mpr hp0)))
        have hcl₃ : sodClosed1Step n ρ₃ := fun r c c₂ hr₂ hmemF => by
          have hp2 : ((r, c, false), c₂) ∈ ρ₂ := by
            rcases hor₃ _ hmemF with heq | hp2
            · have := congrArg (fun p : sodQ n × sodAns n => p.1.2.2) heq; simp at this
            · exact hp2
          have hp1 : ((r, c, false), c₂) ∈ ρ₁ := by
            rcases hor₂ _ hp2 with heq | hp1
            · have := congrArg (fun p : sodQ n × sodAns n => p.1.2.2) heq; simp at this
            · exact hp1
          rcases hor₁ _ hp1 with heq | hp0
          · have hqr : (r, c, false) = q := (congrArg Prod.fst heq).trans rfl
            have hc2 : c₂ = c' := congrArg Prod.snd heq
            rw [hqeq] at hqr
            injection hqr with hrr hcc
            have hrc : r = q.1 ∧ c = q.2.1 := by
              refine ⟨hrr, ?_⟩
              exact congrArg Prod.fst hcc
            rcases hrc with ⟨rfl, rfl⟩
            subst hc2
            exact ⟨⟨a₀, hsub₃₂ _ ha₀⟩, ⟨a₁, ha₁⟩⟩
          · obtain ⟨⟨b₀, hb₀⟩, ⟨b₁, hb₁⟩⟩ := hcl₀ r c c₂ hr₂ hp0
            exact ⟨⟨b₀, hsub₃₂ _ (hsub₂₁ _ (hsub₁₀ _ hb₀))⟩,
              ⟨b₁, hsub₃₂ _ (hsub₂₁ _ (hsub₁₀ _ hb₁))⟩⟩
        exact sodCloseSubtree_leaf_props n K (k c') _ ρ₃ ρ out' hnd₃ hacc₃ hcl₃ hmem₃ hnone
      · simp only [hr, ↓reduceDIte] at hmem₂
        have hacc₂ : ∀ p, p ∈ (((q.1, q.2.1, true), a₀) :: (q, c') :: acc) ↔ p ∈ ρ₂ := fun p => by
          constructor
          · intro hp
            rcases List.mem_cons.mp hp with rfl | hp1
            · exact ha₀
            · rcases List.mem_cons.mp hp1 with rfl | hp2
              · exact hsub₂₁ _ hc'
              · exact hsub₂₁ _ (hsub₁₀ _ ((hacc p).mp hp2))
          · intro hp
            rcases hor₂ p hp with rfl | hp1
            · exact List.mem_cons_self
            · rcases hor₁ p hp1 with rfl | hp0
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((hacc p).mpr hp0))
        have hcl₂ : sodClosed1Step n ρ₂ := fun r c c₂ hr₂ hmemF => by
          have hp1 : ((r, c, false), c₂) ∈ ρ₁ := by
            rcases hor₂ _ hmemF with heq | hp1
            · have := congrArg (fun p : sodQ n × sodAns n => p.1.2.2) heq; simp at this
            · exact hp1
          rcases hor₁ _ hp1 with heq | hp0
          · exfalso
            have hqr : (r, c, false) = q := congrArg Prod.fst heq
            rw [hqeq] at hqr
            injection hqr with hrr _
            rw [hrr] at hr₂
            exact hr hr₂
          · obtain ⟨⟨b₀, hb₀⟩, ⟨b₁, hb₁⟩⟩ := hcl₀ r c c₂ hr₂ hp0
            exact ⟨⟨b₀, hsub₂₁ _ (hsub₁₀ _ hb₀)⟩, ⟨b₁, hsub₂₁ _ (hsub₁₀ _ hb₁)⟩⟩
        exact sodCloseSubtree_leaf_props n K (k c') _ ρ₂ ρ out' hnd₂ hacc₂ hcl₂ hmem₂ hnone

private def sodCompleteDT (n K : Nat) {Out : Type*} (t : QueryDT (sodQ n) (sodAns n) Out) :
    QueryDT (sodQ n) (sodAns n) Out :=
  .branch (sodFin0 n, sodFin0 n, true) fun a₀ =>
    sodCloseSubtree n K t [((sodFin0 n, sodFin0 n, true), a₀)]

private theorem sodCompleteDT_depth (n K d : Nat) {Out : Type*}
    (t : QueryDT (sodQ n) (sodAns n) Out) (ht : t.DepthLe d) :
    (sodCompleteDT n K t).DepthLe (3 * d + 2 * K + 1) := by
  dsimp only [sodCompleteDT]
  intro a₀
  exact sodCloseSubtree_depth n K t [((sodFin0 n, sodFin0 n, true), a₀)] ht

private theorem sodCompleteDT_eval (n K : Nat) {Out : Type*}
    (t : QueryDT (sodQ n) (sodAns n) Out) (x : sodQ n → sodAns n) :
    (sodCompleteDT n K t).eval x = t.eval x :=
  sodCloseSubtree_eval n K t _ x

private theorem sodCompleteDT_nonwit_props (n K d : Nat) {Out : Type*}
    (t : QueryDT (sodQ n) (sodAns n) Out) (ht : t.DepthLe d)
    (ρ : List (sodQ n × sodAns n)) (out : Out)
    (hmem : (ρ, out) ∈ partialLeaves (List.finRange (sodSide n)) (sodCompleteDT n K t) [])
    (hnone : sodWitSol n ρ = none) :
    NodupKeys ρ ∧ ρ.length ≤ 3 * d + 2 * K + 1 ∧
      ((sodFin0 n, sodFin0 n, true), sodFin1 n) ∈ ρ ∧
      sodClosed1Step n ρ ∧
      ∀ r c, ((r, c, true), sodFin1 n) ∈ ρ → r.val < sodSide n - K := by
  have hnd := partialLeaves_nodupKeys (List.finRange (sodSide n)) (sodCompleteDT n K t)
    (show NodupKeys ([] : List (sodQ n × sodAns n)) from List.nodup_nil) hmem
  have hlen := partialLeaves_length_le (List.finRange (sodSide n)) (sodCompleteDT_depth n K d t ht) hmem
  simp only [List.length_nil, Nat.zero_add] at hlen
  dsimp only [sodCompleteDT] at hmem
  obtain ⟨a₀, ρ₀, ha₀, hsub₀, hnd₀, hsub₀', hor₀, hmem₀⟩ :=
    sod_partialLeaves_branch_elim _ (sodFin0 n, sodFin0 n, true) _ [] ρ out List.nodup_nil hmem
  have hacc₀ : ∀ p, p ∈ [((sodFin0 n, sodFin0 n, true), a₀)] ↔ p ∈ ρ₀ := fun p => by
    constructor
    · intro hp; rw [List.mem_singleton.mp hp]; exact ha₀
    · intro hp
      rcases hor₀ p hp with rfl | hnil
      · exact List.mem_singleton.mpr rfl
      · cases hnil
  have hcl₀ : sodClosed1Step n ρ₀ := fun r c c' hr hmemF => by
    exfalso
    rcases hor₀ _ hmemF with heq | hnil
    · have := congrArg (fun p : sodQ n × sodAns n => p.1.2.2) heq; simp at this
    · cases hnil
  have ha₀_eq : a₀ = sodFin1 n :=
    (sodWitSol_none_props n ρ hnone).1 a₀ (hsub₀ ha₀)
  have hfin : ((sodFin0 n, sodFin0 n, true), sodFin1 n) ∈ ρ := ha₀_eq ▸ hsub₀ ha₀
  obtain ⟨hcl, hrow⟩ := sodCloseSubtree_leaf_props n K t _ ρ₀ ρ out hnd₀ hacc₀ hcl₀ hmem₀ hnone
  exact ⟨hnd, hlen, hfin, hcl, hrow⟩

private def sodUnionNodup (n : Nat) (ρ₁ ρ₂ : List (sodQ n × sodAns n)) : List (sodQ n × sodAns n) :=
  ρ₁ ++ ρ₂.filter (fun p => !(ρ₁.any fun p' => decide (p'.1 = p.1)))

private theorem sodUnionNodup_nodupKeys (n : Nat) {ρ₁ ρ₂ : List (sodQ n × sodAns n)}
    (h1 : NodupKeys ρ₁) (h2 : NodupKeys ρ₂) :
    NodupKeys (sodUnionNodup n ρ₁ ρ₂) := by
  dsimp only [sodUnionNodup, NodupKeys]
  rw [List.map_append, List.nodup_append]
  have hf_nd : (List.map Prod.fst (ρ₂.filter fun p => !(ρ₁.any fun p' => decide (p'.1 = p.1)))).Nodup :=
    (List.Sublist.map _ List.filter_sublist).nodup h2
  refine ⟨h1, hf_nd, fun q hq1 q' hq2 heq => ?_⟩
  subst heq
  obtain ⟨p₂, hp2, rfl⟩ := List.mem_map.mp hq2
  rw [List.mem_filter] at hp2
  obtain ⟨p₁, hp1, hp1_eq⟩ := List.mem_map.mp hq1
  have hany : (ρ₁.any fun p' => decide (p'.1 = p₂.1)) = true :=
    List.any_eq_true.mpr ⟨p₁, hp1, decide_eq_true hp1_eq⟩
  simp [hany] at hp2

private theorem sodUnionNodup_length_le (n : Nat) (ρ₁ ρ₂ : List (sodQ n × sodAns n)) :
    (sodUnionNodup n ρ₁ ρ₂).length ≤ ρ₁.length + ρ₂.length := by
  dsimp only [sodUnionNodup]
  rw [List.length_append]
  exact Nat.add_le_add_left (List.length_filter_le _ _) _

private theorem sodUnionNodup_mem_left (n : Nat) {ρ₁ ρ₂ : List (sodQ n × sodAns n)} {p}
    (hp : p ∈ ρ₁) : p ∈ sodUnionNodup n ρ₁ ρ₂ :=
  List.mem_append_left _ hp

private theorem sodUnionNodup_mem_right (n : Nat) {ρ₁ ρ₂ : List (sodQ n × sodAns n)}
    (hcons : ∀ q a₁ a₂, (q, a₁) ∈ ρ₁ → (q, a₂) ∈ ρ₂ → a₁ = a₂)
    {p} (hp : p ∈ ρ₂) : p ∈ sodUnionNodup n ρ₁ ρ₂ := by
  dsimp only [sodUnionNodup]
  by_cases hany : (ρ₁.any fun p' => decide (p'.1 = p.1)) = true
  · obtain ⟨p₁, hp₁, hdp₁⟩ := List.any_eq_true.mp hany
    have heq1 := of_decide_eq_true hdp₁
    have ha := hcons p.1 p₁.2 p.2 (by rcases p₁ with ⟨q₁, a₁⟩; dsimp only at heq1 ⊢; rw [← heq1]; exact hp₁) hp
    have hp_eq : p = p₁ := Prod.ext heq1.symm ha.symm
    rw [hp_eq]
    exact List.mem_append_left _ hp₁
  · refine List.mem_append_right _ (List.mem_filter.mpr ⟨hp, ?_⟩)
    simp [hany]

private theorem sodUnionNodup_mem_or (n : Nat) {ρ₁ ρ₂ : List (sodQ n × sodAns n)} {p}
    (hp : p ∈ sodUnionNodup n ρ₁ ρ₂) : p ∈ ρ₁ ∨ p ∈ ρ₂ := by
  dsimp only [sodUnionNodup] at hp
  rcases List.mem_append.mp hp with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (List.mem_filter.mp h2).1

private def SodAdvInv (n dt : Nat) (σ : List (sodQ n × sodAns n)) : Prop :=
  NodupKeys σ ∧
  σ.length + 2 * dt + 3 ≤ sodSide n ∧
  ((sodFin0 n, sodFin0 n, true), sodFin1 n) ∈ σ ∧
  (∀ r c, ((r, c, true), sodFin1 n) ∈ σ → r.val + dt + 2 < sodSide n) ∧
  ∀ r c c' (hr : r.val + 1 < sodSide n),
    ((r, c, false), c') ∈ σ → ((r, c, true), sodFin1 n) ∈ σ →
    ((⟨r.val + 1, hr⟩, c', true), sodFin1 n) ∈ σ

private theorem sodAdvInv_mono (n : Nat) {dt₁ dt₂ : Nat} (hle : dt₁ ≤ dt₂)
    {σ : List (sodQ n × sodAns n)} (hinv : SodAdvInv n dt₂ σ) :
    SodAdvInv n dt₁ σ :=
  ⟨hinv.1, by have := hinv.2.1; omega, hinv.2.2.1, fun r c h => by have := hinv.2.2.2.1 r c h; omega,
    hinv.2.2.2.2⟩

private theorem sod_lookup_mem_of_any {n : Nat} {σ : List (sodQ n × sodAns n)} {q : sodQ n}
    (h : σ.any (fun p => decide (p.1 = q)) = true) : ∃ a, (q, a) ∈ σ := by
  obtain ⟨p, hp, hdp⟩ := List.any_eq_true.mp h
  have hpq := of_decide_eq_true hdp
  exact ⟨p.2, by rcases p with ⟨q₀, a₀⟩; dsimp only at hpq; subst hpq; exact hp⟩

private theorem sod_not_mem_fst_of_any_false {n : Nat} {σ : List (sodQ n × sodAns n)} {q : sodQ n}
    (h : σ.any (fun p => decide (p.1 = q)) = false) : q ∉ σ.map Prod.fst := by
  intro hm
  obtain ⟨p, hp, hpq⟩ := List.mem_map.mp hm
  have htrue : σ.any (fun p => decide (p.1 = q)) = true :=
    List.any_eq_true.mpr ⟨p, hp, decide_eq_true hpq⟩
  rw [htrue] at h
  cases h

private theorem sodSimAdversary (n : Nat) :
    ∀ (dt : Nat) (t : QueryDT (sodQ n) (sodAns n) (Fin (sodSide n) × Fin (sodSide n)))
      (σ : List (sodQ n × sodAns n)),
      t.DepthLe dt → SodAdvInv n dt σ →
      ∃ σ' : List (sodQ n × sodAns n), (∀ p ∈ σ, p ∈ σ') ∧ SodAdvInv n 0 σ' ∧
        ∀ x : sodQ n → sodAns n, (∀ p ∈ σ', x p.1 = p.2) → t.eval x = t.eval fun q =>
          (σ'.lookup q).getD (sodFin0 n)
  | _, .leaf u, σ, _, hinv =>
    ⟨σ, fun _ hp => hp, sodAdvInv_mono n (Nat.zero_le _) hinv, fun _ _ => rfl⟩
  | 0, .branch _ _, _, ht, _ => False.elim ht
  | dt' + 1, .branch q k, σ, ht, hinv => by
    by_cases hany : σ.any (fun p => decide (p.1 = q)) = true
    · obtain ⟨a, ha⟩ := sod_lookup_mem_of_any hany
      obtain ⟨σ', hsub, hinv0, hev⟩ := sodSimAdversary n dt' (k a) σ (ht a)
        (sodAdvInv_mono n (Nat.le_succ _) hinv)
      refine ⟨σ', hsub, hinv0, fun x hx => ?_⟩
      have hxa : x q = a := hx (q, a) (hsub _ ha)
      have hla : (σ'.lookup q).getD (sodFin0 n) = a := by
        rw [sod_lookup_eq_some_of_mem hinv0.1 (hsub _ ha)]; rfl
      dsimp only [QueryDT.eval]
      rw [hxa, hla]
      exact hev x hx
    · have hf : σ.any (fun p => decide (p.1 = q)) = false := by
        cases h : σ.any (fun p => decide (p.1 = q)) <;> simp_all
      have hnq : q ∉ σ.map Prod.fst := sod_not_mem_fst_of_any_false hf
      rcases hinv with ⟨hnd, hlen, h0, hrow, hclosed⟩
      by_cases hb : q.2.2 = true
      · let σ₁ := (q, sodFin0 n) :: σ
        have hnd₁ : NodupKeys σ₁ := List.nodup_cons.mpr ⟨hnq, hnd⟩
        have hinv₁ : SodAdvInv n dt' σ₁ := by
          refine ⟨hnd₁, by dsimp only [σ₁, List.length_cons]; omega,
            List.mem_cons_of_mem _ h0, fun r c hrc => ?_, fun r c c' hr hF hT => ?_⟩
          · rcases List.mem_cons.mp hrc with heq | hmem
            · have ha := congrArg Prod.snd heq; exfalso; simp [sodFin0, sodFin1] at ha
            · have := hrow r c hmem; omega
          · have hF₀ : ((r, c, false), c') ∈ σ := by
              rcases List.mem_cons.mp hF with heq | hmem
              · have hb' : false = q.2.2 := congrArg (fun p : sodQ n × sodAns n => p.1.2.2) heq
                rw [hb] at hb'; cases hb'
              · exact hmem
            have hT₀ : ((r, c, true), sodFin1 n) ∈ σ := by
              rcases List.mem_cons.mp hT with heq | hmem
              · have ha : sodFin1 n = sodFin0 n := congrArg Prod.snd heq
                exfalso; have := congrArg Fin.val ha; simp [sodFin0, sodFin1] at this
              · exact hmem
            exact List.mem_cons_of_mem _ (hclosed r c c' hr hF₀ hT₀)
        obtain ⟨σ', hsub, hinv0, hev⟩ := sodSimAdversary n dt' (k (sodFin0 n)) σ₁ (ht (sodFin0 n)) hinv₁
        refine ⟨σ', fun p hp => hsub p (List.mem_cons_of_mem _ hp), hinv0, fun x hx => ?_⟩
        have hx₀ : x q = sodFin0 n := hx (q, sodFin0 n) (hsub _ List.mem_cons_self)
        have hl₀ : (σ'.lookup q).getD (sodFin0 n) = sodFin0 n := by
          rw [sod_lookup_eq_some_of_mem hinv0.1 (hsub _ List.mem_cons_self)]; rfl
        dsimp only [QueryDT.eval]
        rw [hx₀, hl₀]
        exact hev x hx
      · have hbf : q.2.2 = false := by cases h : q.2.2 <;> simp_all
        rcases q with ⟨r, c, b⟩
        dsimp only at hbf hb ⊢
        subst hbf
        by_cases hact : ((r, c, true), sodFin1 n) ∈ σ
        · have hrm := hrow r c hact
          have hr : r.val + 1 < sodSide n := by omega
          have hσ_lt : σ.length < sodSide n := by omega
          obtain ⟨c_fresh, hfresh⟩ := sod_pigeonhole_fresh_col n σ ⟨r.val + 1, hr⟩ hσ_lt
          let qN : sodQ n := (⟨r.val + 1, hr⟩, c_fresh, true)
          let σ₁ := (qN, sodFin1 n) :: ((r, c, false), c_fresh) :: σ
          have hnqN : qN ∉ (((r, c, false), c_fresh) :: σ).map Prod.fst := by
            intro hm
            simp only [List.map_cons, List.mem_cons] at hm
            rcases hm with heq | hmσ
            · exact Bool.noConfusion (congrArg (fun x : sodQ n => x.2.2) heq)
            · obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hmσ
              have hpr : p.1.1 = ⟨r.val + 1, hr⟩ := congrArg (fun q : sodQ n => q.1) hpf
              have hpc : p.1.2.1 = c_fresh := congrArg (fun q : sodQ n => q.2.1) hpf
              exact hfresh p hp hpr hpc
          have hnd₁ : NodupKeys σ₁ := List.nodup_cons.mpr ⟨hnqN, List.nodup_cons.mpr ⟨hnq, hnd⟩⟩
          have hinv₁ : SodAdvInv n dt' σ₁ := by
            refine ⟨hnd₁, by dsimp only [σ₁, List.length_cons]; omega,
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h0), fun r₂ c₂ hrc => ?_,
              fun r₂ c₂ c₂' hr₂ hF hT => ?_⟩
            · rcases List.mem_cons.mp hrc with heq | hmem
              · have hr2 : r₂ = ⟨r.val + 1, hr⟩ :=
                  congrArg (fun p : sodQ n × sodAns n => p.1.1) heq
                rw [hr2]; dsimp only; omega
              · rcases List.mem_cons.mp hmem with heq | hmem₀
                · exact False.elim (Bool.noConfusion
                    (congrArg (fun p : sodQ n × sodAns n => p.1.2.2) heq))
                · have := hrow r₂ c₂ hmem₀; omega
            · rcases List.mem_cons.mp hF with heq | hF1
              · exact False.elim (Bool.noConfusion
                  (congrArg (fun p : sodQ n × sodAns n => p.1.2.2) heq))
              · rcases List.mem_cons.mp hF1 with heq | hF₀
                · have hr2 : r₂ = r := congrArg (fun p : sodQ n × sodAns n => p.1.1) heq
                  have hc2' : c₂' = c_fresh := congrArg Prod.snd heq
                  have heq_sub : (⟨r₂.val + 1, hr₂⟩ : Fin (sodSide n)) = ⟨r.val + 1, hr⟩ :=
                    Fin.ext (by dsimp only; exact congrArg (· + 1) (congrArg Fin.val hr2))
                  rw [heq_sub, hc2']
                  exact List.mem_cons_self
                · have hT₀ : ((r₂, c₂, true), sodFin1 n) ∈ σ := by
                    rcases List.mem_cons.mp hT with heq | hT1
                    · exfalso
                      have hr2 : r₂ = ⟨r.val + 1, hr⟩ := congrArg (fun p : sodQ n × sodAns n => p.1.1) heq
                      have hc2 : c₂ = c_fresh := congrArg (fun p : sodQ n × sodAns n => p.1.2.1) heq
                      exact hfresh _ hF₀ hr2 hc2
                    · rcases List.mem_cons.mp hT1 with heq | hT₀
                      · exact False.elim (Bool.noConfusion
                          (congrArg (fun p : sodQ n × sodAns n => p.1.2.2) heq))
                      · exact hT₀
                  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hclosed r₂ c₂ c₂' hr₂ hF₀ hT₀))
          obtain ⟨σ', hsub, hinv0, hev⟩ := sodSimAdversary n dt' (k c_fresh) σ₁ (ht c_fresh) hinv₁
          refine ⟨σ', fun p hp => hsub p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)),
            hinv0, fun x hx => ?_⟩
          have hmem_cf : ((r, c, false), c_fresh) ∈ σ₁ := List.mem_cons_of_mem _ List.mem_cons_self
          have hx_cf : x (r, c, false) = c_fresh := hx _ (hsub _ hmem_cf)
          have hl_cf : (σ'.lookup (r, c, false)).getD (sodFin0 n) = c_fresh := by
            rw [sod_lookup_eq_some_of_mem hinv0.1 (hsub _ hmem_cf)]; rfl
          dsimp only [QueryDT.eval]
          rw [hx_cf, hl_cf]
          exact hev x hx
        · let σ₁ := ((r, c, false), sodFin0 n) :: σ
          have hnd₁ : NodupKeys σ₁ := List.nodup_cons.mpr ⟨hnq, hnd⟩
          have hinv₁ : SodAdvInv n dt' σ₁ := by
            refine ⟨hnd₁, by dsimp only [σ₁, List.length_cons]; omega,
              List.mem_cons_of_mem _ h0, fun r₂ c₂ hrc => ?_, fun r₂ c₂ c₂' hr₂ hF hT => ?_⟩
            · rcases List.mem_cons.mp hrc with heq | hmem₀
              · exact False.elim (Bool.noConfusion
                  (congrArg (fun p : sodQ n × sodAns n => p.1.2.2) heq))
              · have := hrow r₂ c₂ hmem₀; omega
            · have hT₀ : ((r₂, c₂, true), sodFin1 n) ∈ σ := by
                rcases List.mem_cons.mp hT with heq | hmem₀
                · exact False.elim (Bool.noConfusion
                    (congrArg (fun p : sodQ n × sodAns n => p.1.2.2) heq))
                · exact hmem₀
              rcases List.mem_cons.mp hF with heq | hF₀
              · exfalso
                have hr2 : r₂ = r := congrArg (fun p : sodQ n × sodAns n => p.1.1) heq
                have hc2 : c₂ = c := congrArg (fun p : sodQ n × sodAns n => p.1.2.1) heq
                rw [hr2, hc2] at hT₀
                exact hact hT₀
              · exact List.mem_cons_of_mem _ (hclosed r₂ c₂ c₂' hr₂ hF₀ hT₀)
          obtain ⟨σ', hsub, hinv0, hev⟩ := sodSimAdversary n dt' (k (sodFin0 n)) σ₁ (ht (sodFin0 n)) hinv₁
          refine ⟨σ', fun p hp => hsub p (List.mem_cons_of_mem _ hp), hinv0, fun x hx => ?_⟩
          have hx₀ : x (r, c, false) = sodFin0 n := hx _ (hsub _ List.mem_cons_self)
          have hl₀ : (σ'.lookup (r, c, false)).getD (sodFin0 n) = sodFin0 n := by
            rw [sod_lookup_eq_some_of_mem hinv0.1 (hsub _ List.mem_cons_self)]; rfl
          dsimp only [QueryDT.eval]
          rw [hx₀, hl₀]
          exact hev x hx

private theorem sod_extend_falsify_node (n : Nat) (σ : List (sodQ n × sodAns n))
    (u : Fin (sodSide n) × Fin (sodSide n)) (hinv : SodAdvInv n 0 σ) :
    ∃ x : sodQ n → sodAns n, (∀ p ∈ σ, x p.1 = p.2) ∧ sodVerify n x u = false := by
  rcases hinv with ⟨hnd, hlen, h0, hrow, hclosed⟩
  rcases u with ⟨r, c⟩
  by_cases hact : ((r, c, true), sodFin1 n) ∈ σ
  · have hrm := hrow r c hact
    have hr : r.val + 1 < sodSide n := by omega
    by_cases hhasF : σ.any (fun p => decide (p.1 = (r, c, false))) = true
    · obtain ⟨c', hc'⟩ := sod_lookup_mem_of_any hhasF
      have hN := hclosed r c c' hr hc' hact
      let x : sodQ n → sodAns n := fun q => (σ.lookup q).getD (sodFin0 n)
      refine ⟨x, fun p hp => by simp [x, sod_lookup_eq_some_of_mem hnd hp], ?_⟩
      have hx1 : sodAct x r c = true := by
        simp [sodAct, x, sod_lookup_eq_some_of_mem hnd hact, sodFin1]
      have hx_succ : sodSucc x r c = c' := by
        simp [sodSucc, x, sod_lookup_eq_some_of_mem hnd hc']
      have hx2 : sodAct x ⟨r.val + 1, hr⟩ c' = true := by
        simp [sodAct, x, sod_lookup_eq_some_of_mem hnd hN, sodFin1]
      dsimp only [sodVerify]
      simp [hr, hx1, hx_succ, hx2]
    · have hf : σ.any (fun p => decide (p.1 = (r, c, false))) = false := by
        cases h : σ.any (fun p => decide (p.1 = (r, c, false))) <;> simp_all
      have hnq : (r, c, false) ∉ σ.map Prod.fst := sod_not_mem_fst_of_any_false hf
      have hσ_lt : σ.length < sodSide n := by omega
      obtain ⟨c_fresh, hfresh⟩ := sod_pigeonhole_fresh_col n σ ⟨r.val + 1, hr⟩ hσ_lt
      let qN : sodQ n := (⟨r.val + 1, hr⟩, c_fresh, true)
      let σ' := (qN, sodFin1 n) :: ((r, c, false), c_fresh) :: σ
      have hnqN : qN ∉ (((r, c, false), c_fresh) :: σ).map Prod.fst := by
        intro hm
        simp only [List.map_cons, List.mem_cons] at hm
        rcases hm with heq | hmσ
        · exact Bool.noConfusion (congrArg (fun x : sodQ n => x.2.2) heq)
        · obtain ⟨p, hp, hpf⟩ := List.mem_map.mp hmσ
          exact hfresh p hp (congrArg (fun q : sodQ n => q.1) hpf)
            (congrArg (fun q : sodQ n => q.2.1) hpf)
      have hnd' : NodupKeys σ' := List.nodup_cons.mpr ⟨hnqN, List.nodup_cons.mpr ⟨hnq, hnd⟩⟩
      let x : sodQ n → sodAns n := fun q => (σ'.lookup q).getD (sodFin0 n)
      refine ⟨x, fun p hp => ?_, ?_⟩
      · have hp' : p ∈ σ' := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)
        simp [x, sod_lookup_eq_some_of_mem hnd' hp']
      · have hx1 : sodAct x r c = true := by
          have hp1 : ((r, c, true), sodFin1 n) ∈ σ' :=
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hact)
          simp [sodAct, x, sod_lookup_eq_some_of_mem hnd' hp1, sodFin1]
        have hx_succ : sodSucc x r c = c_fresh := by
          have hp2 : ((r, c, false), c_fresh) ∈ σ' := List.mem_cons_of_mem _ List.mem_cons_self
          simp [sodSucc, x, sod_lookup_eq_some_of_mem hnd' hp2]
        have hx2 : sodAct x ⟨r.val + 1, hr⟩ c_fresh = true := by
          have hp3 : (qN, sodFin1 n) ∈ σ' := List.mem_cons_self
          simp [sodAct, x, sod_lookup_eq_some_of_mem hnd' hp3, qN, sodFin1]
        dsimp only [sodVerify]
        simp [hr, hx1, hx_succ, hx2]
  · let x : sodQ n → sodAns n := fun q => (σ.lookup q).getD (sodFin0 n)
    refine ⟨x, fun p hp => by simp [x, sod_lookup_eq_some_of_mem hnd hp], ?_⟩
    have hnot00 : ¬ (r.val = 0 ∧ c.val = 0) := by
      rintro ⟨hr0, hc0⟩
      have heq : (r, c, true) = (sodFin0 n, sodFin0 n, true) := by
        ext <;> simp [sodFin0, hr0, hc0]
      exact hact (heq ▸ h0)
    have hne1 : (x (r, c, true)).val ≠ 1 := by
      dsimp only [x]
      cases hlu : σ.lookup (r, c, true) with
      | none => simp [sodFin0]
      | some a =>
        have hmem := sod_mem_of_lookup_some hlu
        have ha : a ≠ sodFin1 n := fun heq => hact (heq ▸ hmem)
        intro h1; exact ha (Fin.ext (by simpa [sodFin1] using h1))
    have hx_inact : sodAct x r c = false := by simp [sodAct, hne1]
    dsimp only [sodVerify]
    simp [hnot00, hx_inact]

/-- Constructive GHJMPRT Lemma 13 glueability specification for `sodProblem n`. -/
noncomputable def sod_glueable_spec {n qd sd m : Nat}
    (hsmall : 6 * qd + 6 * sd + 25 ≤ sodSide n)
    (r : QueryReduces qd sd (sodProblem n) (pigeonProblem m)) :
    GlueablePigeonSpec r where
  ansList := List.finRange (sodSide n)
  ansComplete := List.mem_finRange
  d := 3 * qd + 2 * (sd + 4) + 1
  d_pos := by omega
  T' i := sodCompleteDT n (sd + 4) (r.queryMap i)
  T'_depth i := sodCompleteDT_depth n (sd + 4) qd (r.queryMap i) (r.queryDepth i)
  T'_eval i x := sodCompleteDT_eval n (sd + 4) (r.queryMap i) x
  witSol _ ρ := sodWitSol n ρ
  wit_sound _ ρ s x hw hx := sodWitSol_sound n ρ s x hw hx
  glue_inconsistent {i₁ i₂ ρ₁ ρ₂ j} hne h1 h2 hw1 hw2 hcons := by
    have hp₁ := sodCompleteDT_nonwit_props n (sd + 4) qd (r.queryMap i₁) (r.queryDepth i₁) ρ₁ j h1 hw1
    have hp₂ := sodCompleteDT_nonwit_props n (sd + 4) qd (r.queryMap i₂) (r.queryDepth i₂) ρ₂ j h2 hw2
    rcases hp₁ with ⟨hnd₁, hlen₁, h0₁, hcl₁, hrow₁⟩
    rcases hp₂ with ⟨hnd₂, hlen₂, _, hcl₂, hrow₂⟩
    let σ := sodUnionNodup n ρ₁ ρ₂
    have hσ_nd : NodupKeys σ := sodUnionNodup_nodupKeys n hnd₁ hnd₂
    have hu : σ.length ≤ ρ₁.length + ρ₂.length := sodUnionNodup_length_le n ρ₁ ρ₂
    have hlen₁' : (ρ₁ : List (sodQ n × sodAns n)).length ≤ 3 * qd + 2 * (sd + 4) + 1 := hlen₁
    have hlen₂' : (ρ₂ : List (sodQ n × sodAns n)).length ≤ 3 * qd + 2 * (sd + 4) + 1 := hlen₂
    have hσ_len : σ.length + 2 * sd + 3 ≤ sodSide n := by omega
    have hσ_row : ∀ r' c', ((r', c', true), sodFin1 n) ∈ σ → r'.val + sd + 2 < sodSide n := by
      intro r' c' hrc
      rcases sodUnionNodup_mem_or n hrc with hm₁ | hm₂
      · have := hrow₁ r' c' hm₁; omega
      · have := hrow₂ r' c' hm₂; omega
    have hσ_closed : ∀ r' c' c₂ (hr' : r'.val + 1 < sodSide n),
        ((r', c', false), c₂) ∈ σ → ((r', c', true), sodFin1 n) ∈ σ →
        ((⟨r'.val + 1, hr'⟩, c₂, true), sodFin1 n) ∈ σ := by
      have keyEq : ∀ {ρ : List (sodQ n × sodAns n)} {q a₁ a₂},
          NodupKeys ρ → (q, a₁) ∈ ρ → (q, a₂) ∈ ρ → a₁ = a₂ := fun hnd h₁ h₂ => by
        have l1 := sod_lookup_eq_some_of_mem hnd h₁
        have l2 := sod_lookup_eq_some_of_mem hnd h₂
        rw [l1] at l2; exact Option.some.inj l2
      intro r' c' c₂ hr' hF hT
      rcases sodUnionNodup_mem_or n hF with hF₁ | hF₂
      · obtain ⟨⟨a₀, ha₀⟩, ⟨a₁, ha₁⟩⟩ := hcl₁ r' c' c₂ hr' hF₁
        have ha₀_eq : a₀ = sodFin1 n := by
          rcases sodUnionNodup_mem_or n hT with hT₁ | hT₂
          · exact keyEq hnd₁ ha₀ hT₁
          · exact hcons (r', c', true) a₀ (sodFin1 n) ha₀ hT₂
        have ha₁_eq : a₁ = sodFin1 n :=
          (sodWitSol_none_props n ρ₁ hw1).2.2 r' c' c₂ hr' a₁ hF₁ (ha₀_eq ▸ ha₀) ha₁
        exact sodUnionNodup_mem_left n (ha₁_eq ▸ ha₁)
      · obtain ⟨⟨a₀, ha₀⟩, ⟨a₁, ha₁⟩⟩ := hcl₂ r' c' c₂ hr' hF₂
        have ha₀_eq : a₀ = sodFin1 n := by
          rcases sodUnionNodup_mem_or n hT with hT₁ | hT₂
          · exact (hcons (r', c', true) (sodFin1 n) a₀ hT₁ ha₀).symm
          · exact keyEq hnd₂ ha₀ hT₂
        have ha₁_eq : a₁ = sodFin1 n :=
          (sodWitSol_none_props n ρ₂ hw2).2.2 r' c' c₂ hr' a₁ hF₂ (ha₀_eq ▸ ha₀) ha₁
        exact sodUnionNodup_mem_right n hcons (ha₁_eq ▸ ha₁)
    have hinv : SodAdvInv n sd σ :=
      ⟨hσ_nd, hσ_len, sodUnionNodup_mem_left n h0₁, hσ_row, hσ_closed⟩
    let qt : Fin (m + 1) → QueryDT (sodQ n) (sodAns n) (Fin m) := fun i => r.queryMap i
    let solDT : QueryDT (sodQ n) (sodAns n) (Fin (sodSide n) × Fin (sodSide n)) := r.solMap (i₁, i₂)
    obtain ⟨σ', hsub, hinv0, hev⟩ := sodSimAdversary n sd solDT σ (r.solDepth (i₁, i₂)) hinv
    let xσ' : sodQ n → sodAns n := fun q => (σ'.lookup q).getD (sodFin0 n)
    let u' : Fin (sodSide n) × Fin (sodSide n) := solDT.eval xσ'
    obtain ⟨x, hxσ', hbad⟩ := sod_extend_falsify_node n σ' u' hinv0
    have hxj₁ : (qt i₁).eval x = j := by
      have hev1 : (sodCompleteDT n (sd + 4) (qt i₁)).eval x = j :=
        partialLeaves_eval (List.finRange (sodSide n)) (sodCompleteDT n (sd + 4) (qt i₁))
          x h1 (fun p hp => hxσ' p (hsub p (sodUnionNodup_mem_left n hp)))
      rwa [sodCompleteDT_eval] at hev1
    have hxj₂ : (qt i₂).eval x = j := by
      have hev2 : (sodCompleteDT n (sd + 4) (qt i₂)).eval x = j :=
        partialLeaves_eval (List.finRange (sodSide n)) (sodCompleteDT n (sd + 4) (qt i₂))
          x h2 (fun p hp => hxσ' p (hsub p (sodUnionNodup_mem_right n hcons hp)))
      rwa [sodCompleteDT_eval] at hev2
    have hvalid_pigeon : (pigeonProblem m).Verify (fun i => (r.queryMap i).eval x) (i₁, i₂) :=
      ⟨hne, hxj₁.trans hxj₂.symm⟩
    have hsound := r.sound x (i₁, i₂) hvalid_pigeon
    have hev_eq : solDT.eval x = u' := hev x hxσ'
    dsimp only [sodProblem] at hsound
    change sodVerify n x (solDT.eval x) = true at hsound
    rw [hev_eq, hbad] at hsound
    cases hsound

/-- **GHJMPRT Lemma 13 (`SoD` Glueability Compiler):**
Any small-depth reduction `r : QueryReduces qd sd (sodProblem n) (pigeonProblem m)` compiles
to a bounded-depth reduction into `sinkOfLineProblem (2 * m)` (with `M = 0` impossible via
`Fin.elim0`). -/
noncomputable def sod_glueable_to_sinkOfLine {n qd sd m : Nat}
    (hm : 1 ≤ m) (hsmall : 6 * qd + 6 * sd + 25 ≤ sodSide n)
    (r : QueryReduces qd sd (sodProblem n) (pigeonProblem m)) :
    QueryReduces ((3 * qd + 2 * (sd + 4) + 1) ^ 2) (max sd (3 * qd + 2 * (sd + 4) + 1))
      (sodProblem n) (sinkOfLineProblem (2 * m)) :=
  QueryReduces.mono (by dsimp only [sod_glueable_spec]; rw [Nat.pow_two]) (le_refl _)
    (glueable_pigeon_to_sinkOfLine hm ⟨sodFin0 n⟩ r (sod_glueable_spec hsmall r))

