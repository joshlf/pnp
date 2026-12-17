/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import PNP.EllenGS16SyncHierarchyCore

/-!
# Max-Registers, Fetch-and-Increment Impossibility, and Logarithmic Space Lifting (EGSZ 2016/2020)

This module formalizes Sections 4–5 of Ellen–Gelashvili–Shavit–Zhu (`PODC 2016`, *Distributed
Computing* 2020, `arXiv:1607.06139v2`) atop `PNP.EllenGS16SyncHierarchyCore`:

1. **Max-Registers (`Section 4`, `Theorems 4.1–4.2`, `[EllenGS16-E1]`):**
   - `theorem41_one_maxReg_no_of_consensus`: impossibility of solving obstruction-free binary
     consensus for `n ≥ 2` processes using a single `maxRegObjSpec` register (`SP ≥ 2`).
   - `erratum_E1_base_n_collision`: published base-`n` formula `(x + 1) * n ^ r` collides between
     `(r, n - 1)` and `(r + 1, 0)`; repaired prime-free base-`(n + 1)` encoding `maxRegCode` with
     verified rank decoder `maxRegRank` and strict lexicographic monotonicity.
   - Shared `monoPairAlgo` double-collect 2-counter binary consensus engine (`MonoCounterSpec`),
     instantiated on `maxRegObjSpec` to prove `theorem42_maxReg_sp2` (`SP = 2` for `n ≥ 2`).
2. **Increment, Fetch-and-Increment, and Round Lifting (`Section 5`, `Theorem 5.1`, `Lemma 5.2`,
   `Theorem 5.3`, `[EllenGS16-E2]`):**
   - Impossibility of solving obstruction-free binary consensus for `n ≥ 2` processes on a single
     `readWriteFaiObjSpec` location (`[EllenGS16-E2]`), parameterized binary-to-`m`-valued consensus
     round lifting via `DesignatedSlotImpl`, and `O(log n)` space upper bound for `{read, write,
     increment}`.
-/

set_option autoImplicit false

namespace PNP.EllenGS16MaxRegAndIncTheorem

open PNP.Ovens23SwapModelCore
open PNP.EllenGS16SyncHierarchyCore

/-! ## Section 4: Max-Registers (`Theorems 4.1–4.2`, `[EllenGS16-E1]`) -/

section MaxRegisterHierarchy

/-- **Theorem 4.1 (Lower Bound for Max-Registers):** `n ≥ 2` processes cannot solve
obstruction-free binary consensus using a single `maxRegObjSpec` memory location (`SP ≥ 2`). -/
theorem theorem41_one_maxReg_no_of_consensus (n : ℕ) (hn : 2 ≤ n) :
    ¬ ∃ A : DetAlgo n 1 (fun _ => maxRegObjSpec) Bool Bool, A.SolvesOFBinaryConsensus := by
  rintro ⟨A, hA⟩
  let p₀ : Fin n := ⟨0, by omega⟩
  let p₁ : Fin n := ⟨1, by omega⟩
  have hpne : p₀ ≠ p₁ := fun h => by
    have h01 : p₀.val = p₁.val := congrArg Fin.val h; dsimp [p₀, p₁] at h01; omega
  have hno : ∀ m : ℕ, ∀ C : DetConfig A, A.Reachable C → ∀ t₀ t₁ : ℕ, t₀ + t₁ = m →
      A.decided ((A.exec C (List.replicate t₀ p₀)).procState p₀) = some false →
      A.decided ((A.exec C (List.replicate t₁ p₁)).procState p₁) = some true → False := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro C hC t₀ t₁ hsum hd₀ hd₁
      have hcontra : ∀ {pa pb : Fin n} {ba bb : Bool} {tb}, pa ≠ pb → ba ≠ bb →
          (ba = false → bb = true → A.decided (C.procState pa) = some ba →
            A.decided ((A.exec C (List.replicate tb pb)).procState pb) = some bb → False) := by
        intro pa pb ba bb tb hne hne_b _ _ hca hdb
        let C' := A.exec C (List.replicate tb pb)
        have hnot : pa ∉ List.replicate tb pb := fun h => hne (List.mem_replicate.mp h).2
        exact hne_b (hA.agreement C' (det_reachable_exec hC _) pa pb ba bb
          (by rw [A.exec_procState_of_not_mem C _ hnot]; exact hca) hdb)
      have hcontra0 : A.decided (C.procState p₀) = some false → False :=
        fun h => hcontra hpne Bool.false_ne_true rfl rfl h hd₁
      have hcontra1 : A.decided (C.procState p₁) = some true → False := fun h =>
        Bool.false_ne_true (hA.agreement (A.exec C (List.replicate t₀ p₀)) (det_reachable_exec hC _) p₀ p₁
          false true hd₀ (by
            rw [A.exec_procState_of_not_mem C _ (fun h' => hpne (List.mem_replicate.mp h').2.symm)]; exact h))
      cases t₀ with
      | zero => exact hcontra0 (by simpa using hd₀)
      | succ t₀' =>
        cases t₁ with
        | zero => exact hcontra1 (by simpa using hd₁)
        | succ t₁' =>
          have hdec_none : ∀ {p b t}, A.decided ((A.exec C (List.replicate (t + 1) p)).procState p) = some b →
              (A.decided (C.procState p) = some b → False) → A.decided (C.procState p) = none := by
            intro p b t hd hcf; cases hc : A.decided (C.procState p) with
            | none => rfl
            | some v =>
              have hmono := A.exec_decided_mono C (List.replicate (t + 1) p) hc
              rw [hd] at hmono; cases Option.some.inj hmono; exact False.elim (hcf hc)
          have hdec0 : A.decided (C.procState p₀) = none := hdec_none hd₀ hcontra0
          have hdec1 : A.decided (C.procState p₁) = none := hdec_none hd₁ hcontra1
          have hsame_obj : ∀ {pa pb : Fin n}, pa ≠ pb → (t' : ℕ) → (A.step C pa).objVal = C.objVal →
              (A.exec (A.step C pa) (List.replicate t' pb)).procState pb =
                (A.exec C (List.replicate t' pb)).procState pb := fun {pa pb} hne t' hobj =>
            (A.exec_indist_all_obj (P := fun q => q = pb) (A.step C pa) C (List.replicate t' pb)
              (fun q hq => by subst hq; exact A.step_procState_ne C pa hne.symm) hobj
              (fun q hq => (List.mem_replicate.mp hq).2)).1 pb rfl
          have hstep_same_obj_p0 : (A.step C p₀).objVal = C.objVal → False := fun hobj =>
            ih (t₀' + (t₁' + 1)) (by omega) (A.step C p₀) (det_reachable_step hC p₀) t₀' (t₁' + 1) rfl
              (by simpa [List.replicate_succ] using hd₀)
              (by rw [hsame_obj hpne (t₁' + 1) hobj]; exact hd₁)
          have hstep_same_obj_p1 : (A.step C p₁).objVal = C.objVal → False := fun hobj =>
            ih ((t₀' + 1) + t₁') (by omega) (A.step C p₁) (det_reachable_step hC p₁) (t₀' + 1) t₁' rfl
              (by rw [hsame_obj hpne.symm (t₀' + 1) hobj]; exact hd₀)
              (by simpa [List.replicate_succ] using hd₁)
          cases hact0 : A.nextAct p₀ (C.procState p₀) with
          | none => exact hstep_same_obj_p0 (by unfold DetAlgo.step; rw [hdec0, hact0])
          | some act0 =>
            rcases act0 with ⟨o₀, op₀⟩; have ho₀ := Fin.eq_zero o₀; subst ho₀
            cases hact1 : A.nextAct p₁ (C.procState p₁) with
            | none => exact hstep_same_obj_p1 (by unfold DetAlgo.step; rw [hdec1, hact1])
            | some act1 =>
              rcases act1 with ⟨o₁, op₁⟩; have ho₁ := Fin.eq_zero o₁; subst ho₁
              cases op₀ with
              | readMax =>
                exact hstep_same_obj_p0 (by
                  ext o; rw [Fin.eq_zero o]; unfold DetAlgo.step; simp [hdec0, hact0, maxRegObjSpec])
              | writeMax x₀ =>
                cases op₁ with
                | readMax =>
                  exact hstep_same_obj_p1 (by
                    ext o; rw [Fin.eq_zero o]; unfold DetAlgo.step; simp [hdec1, hact1, maxRegObjSpec])
                | writeMax x₁ =>
                  have hstep_dom : ∀ {pa pb : Fin n} (hne : pa ≠ pb) {xa xb : ℕ}, xa ≤ xb →
                      A.decided (C.procState pa) = none → A.decided (C.procState pb) = none →
                      A.nextAct pa (C.procState pa) = some ⟨0, .writeMax xa⟩ →
                      A.nextAct pb (C.procState pb) = some ⟨0, .writeMax xb⟩ →
                      ∀ t', (A.exec (A.step (A.step C pa) pb) (List.replicate t' pb)).procState pb =
                        (A.exec (A.step C pb) (List.replicate t' pb)).procState pb := by
                    intro pa pb hne xa xb hle ha hb hactA hactB t'
                    set C' := A.step C pa; set C'' := A.step C' pb
                    have hc'b : C'.procState pb = C.procState pb := A.step_procState_ne C pa hne.symm
                    have hpsb : C''.procState pb = (A.step C pb).procState pb := by
                      change (A.step C' pb).procState pb = (A.step C pb).procState pb
                      unfold DetAlgo.step; rw [hc'b, hb, hactB]; simp [maxRegObjSpec]
                    have hobb : C''.objVal = (A.step C pb).objVal := by
                      ext o; rw [Fin.eq_zero o]; change (A.step C' pb).objVal 0 = (A.step C pb).objVal 0
                      unfold DetAlgo.step; rw [hc'b, hb, hactB]
                      have hc'a : C'.objVal 0 = max (C.objVal 0) xa := by
                        change (A.step C pa).objVal 0 = _; unfold DetAlgo.step; rw [ha, hactA]; simp [maxRegObjSpec]
                      simp only [maxRegObjSpec, ↓reduceDIte, hc'a]; omega
                    exact (A.exec_indist_all_obj (P := fun q => q = pb) C'' (A.step C pb)
                      (List.replicate t' pb) (fun q hq => by subst hq; exact hpsb) hobb
                      (fun q hq => (List.mem_replicate.mp hq).2)).1 pb rfl
                  rcases le_total x₀ x₁ with hle | hle
                  · refine ih (t₀' + (t₁' + 1)) (by omega) (A.step C p₀) (det_reachable_step hC p₀) t₀' (t₁' + 1) rfl
                      (by simpa [List.replicate_succ] using hd₀) ?_
                    rw [List.replicate_succ, DetAlgo.exec_cons, hstep_dom hpne hle hdec0 hdec1 hact0 hact1 t₁']
                    simpa [List.replicate_succ] using hd₁
                  · refine ih ((t₀' + 1) + t₁') (by omega) (A.step C p₁) (det_reachable_step hC p₁) (t₀' + 1) t₁' rfl ?_
                      (by simpa [List.replicate_succ] using hd₁)
                    rw [List.replicate_succ, DetAlgo.exec_cons, hstep_dom hpne.symm hle hdec1 hdec0 hact1 hact0 t₀']
                    simpa [List.replicate_succ] using hd₀
  obtain ⟨t₀, ht₀⟩ := solo_validity_outcome A hA p₀ false
  obtain ⟨t₁, ht₁⟩ := solo_validity_outcome A hA p₁ true
  let inpMixed : Fin n → Bool := fun q => if q = p₀ then false else true
  let Imix := A.initConfig inpMixed
  have hind0 := A.exec_indist_all_obj (P := fun q => q = p₀) Imix (A.initConfig (fun _ => false))
    (List.replicate t₀ p₀) (fun q hq => by subst hq; simp [Imix, DetAlgo.initConfig, inpMixed]) rfl
    (fun q hq => (List.mem_replicate.mp hq).2)
  have hind1 := A.exec_indist_all_obj (P := fun q => q = p₁) Imix (A.initConfig (fun _ => true))
    (List.replicate t₁ p₁) (fun q hq => by subst hq; simp [Imix, DetAlgo.initConfig, inpMixed, hpne.symm]) rfl
    (fun q hq => (List.mem_replicate.mp hq).2)
  exact hno (t₀ + t₁) Imix ⟨inpMixed, [], rfl⟩ t₀ t₁ rfl
    (by rw [hind0.1 p₀ rfl]; exact ht₀) (by rw [hind1.1 p₁ rfl]; exact ht₁)

/-- Published base-`n` formula `(x + 1) * y ^ r` for encoding `(r, x)` into a max-register. -/
def paperMaxRegCode (y r x : ℕ) : ℕ :=
  (x + 1) * y ^ r

/-- **Erratum `[EllenGS16-E1]`:** Setting `y = n` in `paperMaxRegCode` causes `(r, n - 1)` and
`(r + 1, 0)` to collide identically, destroying round recovery without a larger radix. -/
theorem erratum_E1_base_n_collision (n r : ℕ) (hn : 1 ≤ n) :
    paperMaxRegCode n r (n - 1) = paperMaxRegCode n (r + 1) 0 := by
  simp [paperMaxRegCode, Nat.sub_add_cancel hn, pow_succ']

/-- Repaired prime-free base-`n + 1` lexicographic encoding `(r, x) ↦ (x + 1) * (n + 1) ^ r`. -/
def maxRegCode (n r x : ℕ) : ℕ :=
  (x + 1) * (n + 1) ^ r

/-- `maxRegCode n r x` is strictly positive for all `n, r, x`. -/
lemma maxRegCode_pos (n r x : ℕ) : 0 < maxRegCode n r x := by
  unfold maxRegCode
  positivity

private lemma maxRegCode_lt_pow_succ {n r x : ℕ} (hx : x < n) :
    maxRegCode n r x < (n + 1) ^ (r + 1) := by
  unfold maxRegCode
  calc (x + 1) * (n + 1) ^ r
      < (n + 1) * (n + 1) ^ r := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = (n + 1) ^ (r + 1) := by rw [pow_succ']

/-- Exact lexicographic order preservation of `maxRegCode n r x` for `x < n`. -/
theorem maxRegCode_lt_iff {n r₁ r₂ x₁ x₂ : ℕ} (hx₁ : x₁ < n) (hx₂ : x₂ < n) :
    maxRegCode n r₁ x₁ < maxRegCode n r₂ x₂ ↔ r₁ < r₂ ∨ (r₁ = r₂ ∧ x₁ < x₂) := by
  constructor
  · intro hlt
    rcases lt_trichotomy r₁ r₂ with hlt_r | rfl | hgt_r
    · exact Or.inl hlt_r
    · right; refine ⟨rfl, ?_⟩
      unfold maxRegCode at hlt
      have hmul := Nat.lt_of_mul_lt_mul_right hlt
      omega
    · exfalso
      have h1 : maxRegCode n r₂ x₂ < (n + 1) ^ (r₂ + 1) := maxRegCode_lt_pow_succ hx₂
      have h2 : (n + 1) ^ (r₂ + 1) ≤ (n + 1) ^ r₁ :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : (n + 1) ^ r₁ ≤ maxRegCode n r₁ x₁ := by
        unfold maxRegCode
        exact Nat.le_mul_of_pos_left _ (Nat.succ_pos x₁)
      omega
  · intro h
    rcases h with hlt_r | ⟨rfl, hlt_x⟩
    · have h1 : maxRegCode n r₁ x₁ < (n + 1) ^ (r₁ + 1) := maxRegCode_lt_pow_succ hx₁
      have h2 : (n + 1) ^ (r₁ + 1) ≤ (n + 1) ^ r₂ :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : (n + 1) ^ r₂ ≤ maxRegCode n r₂ x₂ := by
        unfold maxRegCode
        exact Nat.le_mul_of_pos_left _ (Nat.succ_pos x₂)
      omega
    · unfold maxRegCode
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)

private def maxRegRankAux (n : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | 0, _ => 0
  | fuel + 1, v => if v % (n + 1) = 0 then 1 + maxRegRankAux n fuel (v / (n + 1)) else 0

/-- Extract the round number `r` encoded in a valid `maxRegCode n r x` value (`0 ↦ 0`). -/
def maxRegRank (n v : ℕ) : ℕ :=
  maxRegRankAux n v v

/-- Round rank of initial max-register value `0` is `0`. -/
@[simp]
lemma maxRegRank_zero (n : ℕ) : maxRegRank n 0 = 0 := rfl

private lemma maxRegRankAux_code (n r x fuel : ℕ) (hn : 1 ≤ n) (hx : x < n) (hf : r ≤ fuel) :
    maxRegRankAux n fuel (maxRegCode n r x) = r := by
  induction r generalizing fuel with
  | zero =>
    cases fuel with
    | zero => rfl
    | succ fuel' =>
      have hpos : maxRegCode n 0 x ≠ 0 := Nat.ne_of_gt (maxRegCode_pos n 0 x)
      have hmod : maxRegCode n 0 x % (n + 1) ≠ 0 := by
        unfold maxRegCode
        rw [pow_zero, mul_one, Nat.mod_eq_of_lt (by omega)]
        omega
      cases hval : maxRegCode n 0 x with
      | zero => exact absurd hval hpos
      | succ k => simp [maxRegRankAux, ← hval, hmod]
  | succ r' ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hpos : maxRegCode n (r' + 1) x ≠ 0 := Nat.ne_of_gt (maxRegCode_pos n (r' + 1) x)
      have hmul : maxRegCode n (r' + 1) x = maxRegCode n r' x * (n + 1) := by
        simp [maxRegCode, pow_succ, mul_assoc]
      have hmod : maxRegCode n (r' + 1) x % (n + 1) = 0 := by
        rw [hmul, Nat.mul_mod_left]
      have hdiv : maxRegCode n (r' + 1) x / (n + 1) = maxRegCode n r' x := by
        rw [hmul, Nat.mul_div_left _ (by omega)]
      cases hval : maxRegCode n (r' + 1) x with
      | zero => exact absurd hval hpos
      | succ k =>
        simp [maxRegRankAux, ← hval, hmod, hdiv, ih fuel' (by omega)]
        omega

/-- `maxRegRank n` recovers `r` from `maxRegCode n r x` whenever `1 ≤ n` and `x < n`. -/
theorem maxRegRank_code {n r x : ℕ} (hn : 1 ≤ n) (hx : x < n) :
    maxRegRank n (maxRegCode n r x) = r := by
  have hr : r ≤ maxRegCode n r x := by
    have hpow : r ≤ (n + 1) ^ r := by
      induction r with
      | zero => simp
      | succ r' ih =>
        have h1 : 1 ≤ (n + 1) ^ r' := Nat.one_le_pow _ _ (by omega)
        rw [pow_succ']
        nlinarith
    unfold maxRegCode
    nlinarith
  exact maxRegRankAux_code n r x (maxRegCode n r x) hn hx hr

/-- Subset of `ℕ` reachable in a `maxRegObjSpec` register under `maxRegCode n r x`. -/
def ValidMaxReg (n v : ℕ) : Prop :=
  v = 0 ∨ ∃ r x, 1 ≤ r ∧ x < n ∧ v = maxRegCode n r x

/-- `maxRegRank n` is monotone on `ValidMaxReg n`. -/
lemma maxRegRank_mono {n : ℕ} (hn : 1 ≤ n) {v₁ v₂ : ℕ}
    (hv₁ : ValidMaxReg n v₁) (hv₂ : ValidMaxReg n v₂) (hle : v₁ ≤ v₂) :
    maxRegRank n v₁ ≤ maxRegRank n v₂ := by
  rcases hv₁ with rfl | ⟨r₁, x₁, _, hx₁, rfl⟩
  · simp
  · rcases hv₂ with rfl | ⟨r₂, x₂, _, hx₂, rfl⟩
    · exfalso; have := maxRegCode_pos n r₁ x₁; omega
    · rw [maxRegRank_code hn hx₁, maxRegRank_code hn hx₂]
      by_contra hgt
      have hlt : maxRegCode n r₂ x₂ < maxRegCode n r₁ x₁ :=
        (maxRegCode_lt_iff hx₂ hx₁).mpr (Or.inl (by omega))
      omega

/-- Shared abstraction of a 2-counter monotone object pair (`Theorem 4.2` & `Theorem 5.3`). -/
structure MonoCounterSpec (n : ℕ) where
  -- Underlying uniform shared object specification.
  obj : ObjSpec
  -- Monotonically non-decreasing integer rank extracted from object state.
  rank : obj.Dom → ℕ
  -- Reachable object domain invariant.
  Valid : obj.Dom → Prop
  -- Non-mutating read primitive returning an encoded object state.
  readOp : obj.Op
  -- Monotone increment primitive for process `p` targeting at least rank `t`.
  incOp : Fin n → ℕ → obj.Op
  -- Rank extraction from read responses.
  respRank : obj.Resp → ℕ
  -- Expected read response on state `v`.
  readResp : obj.Dom → obj.Resp
  -- Initial object value satisfies `Valid`.
  valid_init : Valid obj.init
  -- Initial object value has rank `0`.
  rank_init : rank obj.init = 0
  -- Reading leaves state unchanged and returns `readResp v`.
  spec_read : ∀ v, obj.spec v readOp = (v, readResp v)
  -- Rank of `readResp v` equals `rank v`.
  respRank_read : ∀ v, respRank (readResp v) = rank v
  -- Incrementing preserves `Valid`.
  valid_inc : ∀ p t v, Valid v → Valid (obj.spec v (incOp p t)).1
  -- Incrementing never decreases `rank`.
  rank_inc_mono : ∀ p t v, Valid v → rank v ≤ rank (obj.spec v (incOp p t)).1
  -- Incrementing towards `t ≤ rank v + 1` raises `rank` by at most `1`.
  rank_inc_step : ∀ p t v, Valid v → t ≤ rank v + 1 → rank (obj.spec v (incOp p t)).1 ≤ rank v + 1
  -- Incrementing towards `t = rank v + 1` advances `rank` by exactly `1`.
  rank_inc_progress : ∀ p v, Valid v → rank (obj.spec v (incOp p (rank v + 1))).1 = rank v + 1

/-- Local phase of the shared double-collect 2-counter consensus engine (`MonoPair2`). -/
inductive MonoPhase where
  | collect0 (inp : Bool)
  | collect1 (inp : Bool) (r0 : ℕ)
  | check0 (inp : Bool) (r0 r1 : ℕ)
  | check1 (inp : Bool) (r0 r1 : ℕ)
  | poisedInc (inp : Bool) (c : Fin 2) (target : ℕ)
  | done (out : Bool)
  deriving DecidableEq

private def MonoPhase.isDanger (b : Bool) : MonoPhase → Bool
  | .poisedInc _ c _ => decide (c = finBool (!b))
  | .check1 _ r0 r1 => if b then false else decide (r0 ≤ r1)
  | _ => false

/-- Decision rule on snapshot ranks `(r0, r1)` matching `unboundedCounterScanRule`. -/
def monoScanRule (n : ℕ) (inp : Bool) (r0 r1 : ℕ) : MonoPhase :=
  if r1 + n + 1 ≤ r0 then .done false
  else if r0 + n + 1 ≤ r1 then .done true
  else if r1 < r0 then .poisedInc inp 0 (r0 + 1)
  else if r0 < r1 then .poisedInc inp 1 (r1 + 1)
  else .poisedInc inp (finBool inp) (if inp then r1 + 1 else r0 + 1)

/-- Generic `2`-object double-collect binary consensus algorithm over any `MonoCounterSpec n`. -/
def monoPairAlgo {n : ℕ} (S : MonoCounterSpec n) :
    DetAlgo n 2 (fun _ => S.obj) Bool Bool where
  State := MonoPhase
  initState := fun _ b => .collect0 b
  decided := fun | .done out => some out | _ => none
  nextAct := fun p s =>
    match s with
    | .collect0 _ => some ⟨0, S.readOp⟩
    | .collect1 _ _ => some ⟨1, S.readOp⟩
    | .check0 _ _ _ => some ⟨0, S.readOp⟩
    | .check1 _ _ _ => some ⟨1, S.readOp⟩
    | .poisedInc _ c target => some ⟨c, S.incOp p target⟩
    | .done _ => none
  stepLocal := fun _ s => s
  stepObj := fun _ s _ resp =>
    match s with
    | .collect0 inp => .collect1 inp (S.respRank resp)
    | .collect1 inp r0 => .check0 inp r0 (S.respRank resp)
    | .check0 inp r0 r1 =>
      if S.respRank resp = r0 then .check1 inp r0 r1 else .collect0 inp
    | .check1 inp r0 r1 =>
      if S.respRank resp = r1 then monoScanRule n inp r0 r1 else .collect0 inp
    | .poisedInc inp _ _ => .collect0 inp
    | .done out => .done out
  stepLocal_decided_mono := fun _ _ _ hv => hv
  stepObj_decided_mono := fun _ s _ _ _ hv => by
    cases s <;> (simp at hv ⊢; try exact hv)

private lemma countPred_step_proc {n : ℕ} {S : MonoCounterSpec n}
    (P : MonoPhase → Bool) (C C' : DetConfig (monoPairAlgo S))
    (q : Fin n) (s' : MonoPhase) (hq : C'.procState q = s')
    (hne : ∀ p, p ≠ q → C'.procState p = C.procState p) :
    countPred P (C'.procState : Fin n → MonoPhase) + (if P (C.procState q) then 1 else 0) =
      countPred P (C.procState : Fin n → MonoPhase) + (if P s' then 1 else 0) := by
  have heq : (C'.procState : Fin n → MonoPhase) =
      Function.update (C.procState : Fin n → MonoPhase) q s' := by
    ext p; by_cases h : p = q
    · rw [h, hq]; exact (Function.update_self q s' (C.procState : Fin n → MonoPhase)).symm
    · rw [hne p h]; exact (Function.update_of_ne h s' (C.procState : Fin n → MonoPhase)).symm
  rw [heq]; exact countPred_update P C.procState q s'

private lemma mono_step_read {n : ℕ} (S : MonoCounterSpec n) (C : DetConfig (monoPairAlgo S))
    (q : Fin n) (s nxt : MonoPhase) (c : Fin 2)
    (hs : C.procState q = s) (hdec : (monoPairAlgo S).decided s = none)
    (hact : (monoPairAlgo S).nextAct q s = some ⟨c, S.readOp⟩)
    (hnxt : (monoPairAlgo S).stepObj q s c (S.readResp (C.objVal c)) = nxt) :
    ((monoPairAlgo S).step C q).objVal = C.objVal ∧
    ((monoPairAlgo S).step C q).procState q = nxt ∧
    (∀ p, p ≠ q → ((monoPairAlgo S).step C q).procState p = C.procState p) := by
  refine ⟨?_, ?_, ?_⟩
  · ext o'; unfold DetAlgo.step; rw [hs, hdec, hact]
    simp only [S.spec_read]; split_ifs with h <;> simp [h]
  · unfold DetAlgo.step; rw [hs, hdec, hact]
    simp only [S.spec_read, hnxt]
    dsimp only [monoPairAlgo]
    exact Function.update_self q _ _
  · intro p hpq; exact (monoPairAlgo S).step_procState_ne C q hpq

private lemma mono_step_inc {n : ℕ} (S : MonoCounterSpec n) (C : DetConfig (monoPairAlgo S))
    (q : Fin n) (inp : Bool) (c : Fin 2) (target : ℕ)
    (hs : C.procState q = .poisedInc inp c target) :
    ((monoPairAlgo S).step C q).objVal =
      Function.update C.objVal c (S.obj.spec (C.objVal c) (S.incOp q target)).1 ∧
    ((monoPairAlgo S).step C q).procState q = .collect0 inp ∧
    (∀ p, p ≠ q → ((monoPairAlgo S).step C q).procState p = C.procState p) := by
  refine ⟨?_, ?_, ?_⟩
  · ext o'; unfold DetAlgo.step; rw [hs]; simp only [monoPairAlgo]
    by_cases h : o' = c <;> simp [h]
  · unfold DetAlgo.step; rw [hs]; simp [monoPairAlgo]
  · intro p hpq; exact (monoPairAlgo S).step_procState_ne C q hpq

private structure MonoStateInv {n : ℕ} (S : MonoCounterSpec n)
    (C : DetConfig (monoPairAlgo S)) : Prop where
  valid0 : S.Valid (C.objVal 0)
  valid1 : S.Valid (C.objVal 1)
  check0_r1 : ∀ p inp r0 r1, C.procState p = .check0 inp r0 r1 → r1 ≤ S.rank (C.objVal 1)
  check1_bounds : ∀ p inp r0 r1, C.procState p = .check1 inp r0 r1 →
    r0 ≤ S.rank (C.objVal 0) ∧ r1 ≤ S.rank (C.objVal 1)
  poised_bound : ∀ p inp c target, C.procState p = .poisedInc inp c target →
    target ≤ S.rank (C.objVal c) + 1

private lemma mono_valid_c {n : ℕ} (S : MonoCounterSpec n) (C : DetConfig (monoPairAlgo S))
    (hInv : MonoStateInv S C) (c : Fin 2) : S.Valid (C.objVal c) := by
  rcases fin2_cases c with rfl | rfl
  · exact hInv.valid0
  · exact hInv.valid1

private lemma monoStateInv_init {n : ℕ} (S : MonoCounterSpec n) (inp : Fin n → Bool) :
    MonoStateInv S ((monoPairAlgo S).initConfig inp) where
  valid0 := S.valid_init
  valid1 := S.valid_init
  check0_r1 := fun _ _ _ _ h => by simp [DetAlgo.initConfig, monoPairAlgo] at h
  check1_bounds := fun _ _ _ _ h => by simp [DetAlgo.initConfig, monoPairAlgo] at h
  poised_bound := fun _ _ _ _ h => by simp [DetAlgo.initConfig, monoPairAlgo] at h

private lemma monoStateInv_step {n : ℕ} (S : MonoCounterSpec n) (C : DetConfig (monoPairAlgo S))
    (hInv : MonoStateInv S C) (q : Fin n) : MonoStateInv S ((monoPairAlgo S).step C q) := by
  have mk_read_inv : ∀ nxt : MonoPhase,
      ((monoPairAlgo S).step C q).objVal = C.objVal → ((monoPairAlgo S).step C q).procState q = nxt →
      (∀ p, p ≠ q → ((monoPairAlgo S).step C q).procState p = C.procState p) →
      (∀ i a b, nxt = .check0 i a b → b ≤ S.rank (C.objVal 1)) →
      (∀ i a b, nxt = .check1 i a b → a ≤ S.rank (C.objVal 0) ∧ b ≤ S.rank (C.objVal 1)) →
      (∀ i c tgt, nxt = .poisedInc i c tgt → tgt ≤ S.rank (C.objVal c) + 1) →
      MonoStateInv S ((monoPairAlgo S).step C q) := by
    intro nxt hobj hq hpne hc0 hc1 hp
    refine ⟨by rw [hobj]; exact hInv.valid0, by rw [hobj]; exact hInv.valid1, ?_, ?_, ?_⟩
    · intro p i a b h; rw [hobj]
      by_cases hpq : p = q
      · rw [hpq, hq] at h; exact hc0 i a b h
      · rw [hpne p hpq] at h; exact hInv.check0_r1 p i a b h
    · intro p i a b h; rw [hobj]
      by_cases hpq : p = q
      · rw [hpq, hq] at h; exact hc1 i a b h
      · rw [hpne p hpq] at h; exact hInv.check1_bounds p i a b h
    · intro p i c tgt h; rw [hobj]
      by_cases hpq : p = q
      · rw [hpq, hq] at h; exact hp i c tgt h
      · rw [hpne p hpq] at h; exact hInv.poised_bound p i c tgt h
  cases hsq : C.procState q with
  | collect0 inp =>
    have hst := mono_step_read S C q _ (.collect1 inp (S.rank (C.objVal 0))) 0 hsq rfl rfl
      (by simp [monoPairAlgo, S.respRank_read])
    exact mk_read_inv _ hst.1 hst.2.1 hst.2.2 (fun _ _ _ h => by cases h)
      (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
  | collect1 inp r0 =>
    have hst := mono_step_read S C q _ (.check0 inp r0 (S.rank (C.objVal 1))) 1 hsq rfl rfl
      (by simp [monoPairAlgo, S.respRank_read])
    exact mk_read_inv _ hst.1 hst.2.1 hst.2.2 (fun _ _ _ h => by cases h; exact le_rfl)
      (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h)
  | check0 inp r0 r1 =>
    have hst := mono_step_read S C q _
      (if S.rank (C.objVal 0) = r0 then .check1 inp r0 r1 else .collect0 inp) 0 hsq rfl rfl
      (by simp [monoPairAlgo, S.respRank_read])
    exact mk_read_inv _ hst.1 hst.2.1 hst.2.2 (fun _ _ _ h => by split_ifs at h)
      (fun _ _ _ h => by split_ifs at h with hok; cases h; exact ⟨le_of_eq hok.symm, hInv.check0_r1 q inp r0 r1 hsq⟩)
      (fun _ _ _ h => by split_ifs at h)
  | check1 inp r0 r1 =>
    have hst := mono_step_read S C q _
      (if S.rank (C.objVal 1) = r1 then monoScanRule n inp r0 r1 else .collect0 inp) 1 hsq rfl rfl
      (by simp [monoPairAlgo, S.respRank_read])
    have hbd := hInv.check1_bounds q inp r0 r1 hsq
    exact mk_read_inv _ hst.1 hst.2.1 hst.2.2
      (fun _ _ _ h => by split_ifs at h; unfold monoScanRule at h; split_ifs at h)
      (fun _ _ _ h => by split_ifs at h; unfold monoScanRule at h; split_ifs at h)
      (fun i c tgt h => by
        split_ifs at h; unfold monoScanRule at h
        split_ifs at h with h0 h1 hgt hlt hi <;> cases h
        · exact Nat.add_le_add_right hbd.1 1
        · exact Nat.add_le_add_right hbd.2 1
        · simp only [hi, finBool]; exact Nat.add_le_add_right hbd.2 1
        · simp only [Bool.eq_false_iff.mpr hi, finBool]; exact Nat.add_le_add_right hbd.1 1)
  | poisedInc inp c target =>
    have hst := mono_step_inc S C q inp c target hsq
    have hmono : ∀ d : Fin 2, S.rank (C.objVal d) ≤ S.rank (((monoPairAlgo S).step C q).objVal d) := fun d => by
      rw [hst.1]; by_cases hdc : d = c
      · subst hdc; rw [Function.update_self]; exact S.rank_inc_mono q target _ (mono_valid_c S C hInv d)
      · rw [Function.update_of_ne hdc]
    refine ⟨?_, ?_, fun p i a b hp => ?_, fun p i a b hp => ?_, fun p i d tgt hp => ?_⟩
    · rw [hst.1]; by_cases h0 : (0 : Fin 2) = c
      · rw [h0, Function.update_self]; exact S.valid_inc q target _ (mono_valid_c S C hInv c)
      · rw [Function.update_of_ne h0]; exact hInv.valid0
    · rw [hst.1]; by_cases h1 : (1 : Fin 2) = c
      · rw [h1, Function.update_self]; exact S.valid_inc q target _ (mono_valid_c S C hInv c)
      · rw [Function.update_of_ne h1]; exact hInv.valid1
    · by_cases hpq : p = q
      · rw [hpq, hst.2.1] at hp; cases hp
      · rw [hst.2.2 p hpq] at hp; exact le_trans (hInv.check0_r1 p i a b hp) (hmono 1)
    · by_cases hpq : p = q
      · rw [hpq, hst.2.1] at hp; cases hp
      · rw [hst.2.2 p hpq] at hp; have hbd := hInv.check1_bounds p i a b hp
        exact ⟨le_trans hbd.1 (hmono 0), le_trans hbd.2 (hmono 1)⟩
    · by_cases hpq : p = q
      · rw [hpq, hst.2.1] at hp; cases hp
      · rw [hst.2.2 p hpq] at hp; exact le_trans (hInv.poised_bound p i d tgt hp) (Nat.add_le_add_right (hmono d) 1)
  | done _ =>
    have hstep : (monoPairAlgo S).step C q = C := by unfold DetAlgo.step; rw [hsq]; rfl
    rw [hstep]; exact hInv

private def MonoLocked {n : ℕ} (S : MonoCounterSpec n)
    (C : DetConfig (monoPairAlgo S)) (b : Bool) : Prop :=
  S.rank (C.objVal (finBool (!b))) + countPred (MonoPhase.isDanger b) C.procState + 1 ≤
    S.rank (C.objVal (finBool b))

private lemma monoLocked_step {n : ℕ} (S : MonoCounterSpec n) (C : DetConfig (monoPairAlgo S))
    (hInv : MonoStateInv S C) (b : Bool) (hlock : MonoLocked S C b) (q : Fin n) :
    MonoLocked S ((monoPairAlgo S).step C q) b := by
  dsimp only [MonoLocked] at hlock ⊢
  cases hsq : C.procState q with
  | collect0 inp =>
    have hst := mono_step_read S C q _ (.collect1 inp (S.rank (C.objVal 0))) 0 hsq rfl rfl
      (by simp [monoPairAlgo, S.respRank_read])
    have hc := countPred_step_proc (MonoPhase.isDanger b) C ((monoPairAlgo S).step C q) q _ hst.2.1 hst.2.2
    rw [hst.1]; simp only [hsq, MonoPhase.isDanger, Bool.false_eq_true, ↓reduceIte] at hc; omega
  | collect1 inp r0 =>
    have hst := mono_step_read S C q _ (.check0 inp r0 (S.rank (C.objVal 1))) 1 hsq rfl rfl
      (by simp [monoPairAlgo, S.respRank_read])
    have hc := countPred_step_proc (MonoPhase.isDanger b) C ((monoPairAlgo S).step C q) q _ hst.2.1 hst.2.2
    rw [hst.1]; simp only [hsq, MonoPhase.isDanger, Bool.false_eq_true, ↓reduceIte] at hc; omega
  | check0 inp r0 r1 =>
    have hst := mono_step_read S C q _
      (if S.rank (C.objVal 0) = r0 then .check1 inp r0 r1 else .collect0 inp) 0 hsq rfl rfl
      (by simp [monoPairAlgo, S.respRank_read])
    have hr1 := hInv.check0_r1 q inp r0 r1 hsq
    have hc := countPred_step_proc (MonoPhase.isDanger b) C ((monoPairAlgo S).step C q) q _ hst.2.1 hst.2.2
    rw [hst.1]; cases b
    · simp only [finBool, Bool.not_false] at hlock hc ⊢
      have hn0 : MonoPhase.isDanger false (if S.rank (C.objVal 0) = r0 then .check1 inp r0 r1 else .collect0 inp) =
          false := by
        split_ifs with hok
        · simp only [MonoPhase.isDanger, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]; omega
        · rfl
      rw [hn0] at hc; simp only [hsq, MonoPhase.isDanger, Bool.false_eq_true, ↓reduceIte] at hc; omega
    · simp only [finBool, Bool.not_true] at hlock hc ⊢
      have hn1 : MonoPhase.isDanger true (if S.rank (C.objVal 0) = r0 then .check1 inp r0 r1 else .collect0 inp) =
          false := by split_ifs <;> rfl
      rw [hn1] at hc; simp only [hsq, MonoPhase.isDanger, Bool.false_eq_true, ↓reduceIte] at hc; omega
  | check1 inp r0 r1 =>
    have hst := mono_step_read S C q _
      (if S.rank (C.objVal 1) = r1 then monoScanRule n inp r0 r1 else .collect0 inp) 1 hsq rfl rfl
      (by simp [monoPairAlgo, S.respRank_read])
    have hbd := hInv.check1_bounds q inp r0 r1 hsq
    have hc := countPred_step_proc (MonoPhase.isDanger b) C ((monoPairAlgo S).step C q) q _ hst.2.1 hst.2.2
    rw [hst.1]; cases b
    · simp only [finBool, Bool.not_false] at hlock ⊢
      by_cases hok : S.rank (C.objVal 1) = r1
      · by_cases h01 : r0 ≤ r1
        · have hp : MonoPhase.isDanger false (C.procState q) = true := by simp [MonoPhase.isDanger, hsq, h01]
          rw [hp] at hc
          by_cases hnew : MonoPhase.isDanger false
              (if S.rank (C.objVal 1) = r1 then monoScanRule n inp r0 r1 else .collect0 inp) = true
          · rw [hnew] at hc; simp only [↓reduceIte] at hc; omega
          · rw [Bool.eq_false_iff.mpr hnew] at hc; simp only [Bool.false_eq_true, ↓reduceIte] at hc; omega
        · have hn : MonoPhase.isDanger false
              (if S.rank (C.objVal 1) = r1 then monoScanRule n inp r0 r1 else .collect0 inp) = false := by
            simp only [hok, ↓reduceIte]; unfold monoScanRule; split_ifs <;> simp [MonoPhase.isDanger, finBool] <;> omega
          rw [hn, show MonoPhase.isDanger false (C.procState q) = false by simp [MonoPhase.isDanger, hsq, h01]] at hc
          simp only [Bool.false_eq_true, ↓reduceIte] at hc; omega
      · have hn : MonoPhase.isDanger false
            (if S.rank (C.objVal 1) = r1 then monoScanRule n inp r0 r1 else .collect0 inp) = false := by
          simp only [hok, ↓reduceIte]; rfl
        rw [hn] at hc; cases hp : MonoPhase.isDanger false (C.procState q) <;> (simp [hp] at hc; omega)
    · simp only [finBool, Bool.not_true] at hlock ⊢
      have hn : MonoPhase.isDanger true
          (if S.rank (C.objVal 1) = r1 then monoScanRule n inp r0 r1 else .collect0 inp) = false := by
        split_ifs with hok
        · have hlt : r0 < r1 := by omega
          unfold monoScanRule; split_ifs <;> simp [MonoPhase.isDanger, finBool]; omega
        · rfl
      rw [hn] at hc; simp only [hsq, MonoPhase.isDanger, Bool.false_eq_true, ↓reduceIte] at hc; omega
  | poisedInc inp c target =>
    have hst := mono_step_inc S C q inp c target hsq
    have hbd := hInv.poised_bound q inp c target hsq
    have hc := countPred_step_proc (MonoPhase.isDanger b) C ((monoPairAlgo S).step C q) q _ hst.2.1 hst.2.2
    rw [hst.1]; rcases fin2_cases c with rfl | rfl
    · have _ := S.rank_inc_step q target _ hInv.valid0 hbd; have _ := S.rank_inc_mono q target _ hInv.valid0
      cases b <;> (simp [finBool, hsq, MonoPhase.isDanger] at hlock hc ⊢; omega)
    · have _ := S.rank_inc_step q target _ hInv.valid1 hbd; have _ := S.rank_inc_mono q target _ hInv.valid1
      cases b <;> (simp [finBool, hsq, MonoPhase.isDanger] at hlock hc ⊢; omega)
  | done _ =>
    have hstep : (monoPairAlgo S).step C q = C := by unfold DetAlgo.step; rw [hsq]; rfl
    rw [hstep]; exact hlock

private def MonoCheck1TrueInv {n : ℕ} (S : MonoCounterSpec n)
    (C : DetConfig (monoPairAlgo S)) : Prop :=
  ∀ p inp r0 r1, C.procState p = .check1 inp r0 r1 → r0 + n + 1 ≤ r1 → MonoLocked S C true

private lemma monoCheck1TrueInv_init {n : ℕ} (S : MonoCounterSpec n) (inp : Fin n → Bool) :
    MonoCheck1TrueInv S ((monoPairAlgo S).initConfig inp) := fun _ _ _ _ h => by
  simp [DetAlgo.initConfig, monoPairAlgo] at h

private lemma monoCheck1TrueInv_step {n : ℕ} (S : MonoCounterSpec n)
    (C : DetConfig (monoPairAlgo S)) (hInv : MonoStateInv S C)
    (hC1 : MonoCheck1TrueInv S C) (q : Fin n) :
    MonoCheck1TrueInv S ((monoPairAlgo S).step C q) := by
  intro p inp r0 r1 hp hgap
  by_cases hpq : p = q
  · rw [hpq] at hp
    cases hsq : C.procState q with
    | check0 i0 a b =>
      have hst := mono_step_read S C q _
        (if S.rank (C.objVal 0) = a then .check1 i0 a b else .collect0 i0) 0 hsq rfl rfl
        (by simp [monoPairAlgo, S.respRank_read])
      rw [hst.2.1] at hp
      split_ifs at hp with hok
      · cases hp
        have hr1 : r1 ≤ S.rank (C.objVal 1) := hInv.check0_r1 q inp r0 r1 hsq
        have hcnt := (countPred_le (MonoPhase.isDanger true) C.procState q).2.2
          (by simp [MonoPhase.isDanger, hsq])
        have hlockC : MonoLocked S C true := by
          unfold MonoLocked; simp only [finBool, Bool.not_true]; omega
        exact monoLocked_step S C hInv true hlockC q
    | collect0 i =>
      have hst := mono_step_read S C q _ (.collect1 i (S.rank (C.objVal 0))) 0 hsq rfl rfl
        (by simp [monoPairAlgo, S.respRank_read])
      rw [hst.2.1] at hp; cases hp
    | collect1 i r0' =>
      have hst := mono_step_read S C q _ (.check0 i r0' (S.rank (C.objVal 1))) 1 hsq rfl rfl
        (by simp [monoPairAlgo, S.respRank_read])
      rw [hst.2.1] at hp; cases hp
    | check1 i a b =>
      have hst := mono_step_read S C q _
        (if S.rank (C.objVal 1) = b then monoScanRule n i a b else .collect0 i) 1 hsq rfl rfl
        (by simp [monoPairAlgo, S.respRank_read])
      rw [hst.2.1] at hp
      split_ifs at hp
      · unfold monoScanRule at hp; split_ifs at hp
    | poisedInc i c tgt =>
      have hst := mono_step_inc S C q i c tgt hsq
      rw [hst.2.1] at hp; cases hp
    | done out =>
      have hst : ((monoPairAlgo S).step C q) = C := by unfold DetAlgo.step; rw [hsq]; rfl
      rw [hst, hsq] at hp; cases hp
  · rw [(monoPairAlgo S).step_procState_ne C q hpq] at hp
    exact monoLocked_step S C hInv true (hC1 p inp r0 r1 hp hgap) q

private lemma mono_agreement {n : ℕ} (S : MonoCounterSpec n) :
    (monoPairAlgo S).BinaryAgreement := by
  let A := monoPairAlgo S
  intro C hC p q u v hp hq
  rcases hC with ⟨inp, α, rfl⟩
  have hLock_step : ∀ C b, (MonoStateInv S C ∧ MonoCheck1TrueInv S C) → MonoLocked S C b →
      ∀ x, MonoLocked S (A.step C x) b := fun C b hI hL x => monoLocked_step S C hI.1 b hL x
  have hDec_lock : ∀ C x b, (MonoStateInv S C ∧ MonoCheck1TrueInv S C) →
      A.decided (C.procState x) = none → A.decided ((A.step C x).procState x) = some b →
      MonoLocked S (A.step C x) b := by
    intro C x b hI hnone hdec
    cases hsx : C.procState x with
    | check1 i r0 r1 =>
      have hst := mono_step_read S C x _
        (if S.rank (C.objVal 1) = r1 then monoScanRule n i r0 r1 else .collect0 i) 1 hsx rfl rfl
        (by simp [monoPairAlgo, S.respRank_read])
      change A.decided ((A.step C x).procState x) = some b at hdec
      rw [hst.2.1] at hdec
      split_ifs at hdec with hok
      · unfold monoScanRule at hdec
        split_ifs at hdec with h0 h1
        · dsimp [A, monoPairAlgo] at hdec; cases hdec
          have hfalse : MonoPhase.isDanger false (C.procState x) = false := by
            simp [MonoPhase.isDanger, hsx]; omega
          have hcnt := (countPred_le (MonoPhase.isDanger false) C.procState x).2.2 hfalse
          have hbd := hI.1.check1_bounds x i r0 r1 hsx
          have hc := countPred_step_proc (MonoPhase.isDanger false) C (A.step C x) x (.done false)
            (by rw [hst.2.1]; simp [hok, monoScanRule, h0]; rfl)
            hst.2.2
          rw [hfalse] at hc
          unfold MonoLocked
          simp only [finBool, Bool.not_false] at ⊢
          rw [hst.1]; simp [MonoPhase.isDanger] at hc; omega
        · dsimp [A, monoPairAlgo] at hdec; cases hdec
          exact monoLocked_step S C hI.1 true (hI.2 x i r0 r1 hsx h1) x
        · dsimp [A, monoPairAlgo] at hdec; cases hdec
        · dsimp [A, monoPairAlgo] at hdec; cases hdec
        · dsimp [A, monoPairAlgo] at hdec; cases hdec
        · dsimp [A, monoPairAlgo] at hdec; cases hdec
      · dsimp [A, monoPairAlgo] at hdec; cases hdec
    | check0 _ _ _ =>
      exfalso; unfold A DetAlgo.step at hdec; simp [monoPairAlgo, hsx] at hdec
      split_ifs at hdec
    | done out =>
      exfalso; dsimp [A, monoPairAlgo] at hnone; rw [hsx] at hnone; cases hnone
    | collect0 _ | collect1 _ _ | poisedInc _ _ _ =>
      exfalso; unfold A DetAlgo.step at hdec; simp [monoPairAlgo, hsx] at hdec
  have hL : ∀ p v, A.decided ((A.exec (A.initConfig inp) α).procState p) = some v →
      MonoLocked S (A.exec (A.initConfig inp) α) v := fun x v hv =>
    prefix_lock_of_step A (fun C => MonoStateInv S C ∧ MonoCheck1TrueInv S C) (MonoLocked S)
      (fun C hI r => ⟨monoStateInv_step S C hI.1 r, monoCheck1TrueInv_step S C hI.1 hI.2 r⟩)
      hLock_step hDec_lock (A.initConfig inp) ⟨monoStateInv_init S inp, monoCheck1TrueInv_init S inp⟩ α x v
      (by simp [A, DetAlgo.initConfig, monoPairAlgo]) hv
  have hL_p := hL p u hp; have hL_q := hL q v hq
  by_contra hne; have hv_eq : v = !u := by cases u <;> cases v <;> simp at hne ⊢
  subst hv_eq; simp only [MonoLocked, Bool.not_not] at hL_p hL_q; omega

private def MonoAllNotInv {n : ℕ} (S : MonoCounterSpec n)
    (C : DetConfig (monoPairAlgo S)) (b : Bool) : Prop :=
  S.rank (C.objVal (finBool b)) = 0 ∧
  ∀ p : Fin n, match C.procState p with
    | .collect0 i => i = !b | .collect1 i r0 => i = !b ∧ (b = false → r0 = 0)
    | .check0 i r0 r1 | .check1 i r0 r1 => i = !b ∧ (b = false → r0 = 0) ∧ (b = true → r1 = 0)
    | .poisedInc i c _ => i = !b ∧ c = finBool (!b) | .done out => out = !b

private lemma mono_validity {n : ℕ} (S : MonoCounterSpec n) : (monoPairAlgo S).Validity := by
  let A := monoPairAlgo S
  intro inp α p v hdec; by_contra hno
  have hall : ∀ q, inp q = !v := fun q => by cases hq : inp q <;> cases hv : v <;> simp_all
  have hinv : MonoAllNotInv S (A.exec (A.initConfig inp) α) v := by
    suffices h : ∀ C₀, MonoAllNotInv S C₀ v → ∀ β, MonoAllNotInv S (A.exec C₀ β) v from
      h _ ⟨S.rank_init, fun q => by simp [A, DetAlgo.initConfig, monoPairAlgo, hall q]⟩ α
    intro C₀ h0 β; induction β generalizing C₀ with
    | nil => exact h0
    | cons q β ih =>
      apply ih; rcases h0 with ⟨hr0, hp0⟩; have hqp := hp0 q
      cases hsq : C₀.procState q with
      | collect0 i =>
        rw [hsq] at hqp
        have hst := mono_step_read S C₀ q _ (.collect1 i (S.rank (C₀.objVal 0))) 0 hsq rfl rfl
          (by simp [monoPairAlgo, S.respRank_read])
        refine ⟨by rw [hst.1]; exact hr0, fun x => ?_⟩
        by_cases hxq : x = q
        · rw [hxq, hst.2.1]; exact ⟨hqp, fun hb => by subst hb; exact hr0⟩
        · rw [hst.2.2 x hxq]; exact hp0 x
      | collect1 i r0 =>
        rw [hsq] at hqp
        have hst := mono_step_read S C₀ q _ (.check0 i r0 (S.rank (C₀.objVal 1))) 1 hsq rfl rfl
          (by simp [monoPairAlgo, S.respRank_read])
        refine ⟨by rw [hst.1]; exact hr0, fun x => ?_⟩
        by_cases hxq : x = q
        · rw [hxq, hst.2.1]; exact ⟨hqp.1, hqp.2, fun hb => by subst hb; exact hr0⟩
        · rw [hst.2.2 x hxq]; exact hp0 x
      | check0 i r0 r1 =>
        rw [hsq] at hqp
        have hst := mono_step_read S C₀ q _
          (if S.rank (C₀.objVal 0) = r0 then .check1 i r0 r1 else .collect0 i) 0 hsq rfl rfl
          (by simp [monoPairAlgo, S.respRank_read])
        refine ⟨by rw [hst.1]; exact hr0, fun x => ?_⟩
        by_cases hxq : x = q
        · rw [hxq, hst.2.1]; split_ifs <;> first | exact hqp.1 | exact hqp
        · rw [hst.2.2 x hxq]; exact hp0 x
      | check1 i r0 r1 =>
        rw [hsq] at hqp
        have hst := mono_step_read S C₀ q _
          (if S.rank (C₀.objVal 1) = r1 then monoScanRule n i r0 r1 else .collect0 i) 1 hsq rfl rfl
          (by simp [monoPairAlgo, S.respRank_read])
        refine ⟨by rw [hst.1]; exact hr0, fun x => ?_⟩
        by_cases hxq : x = q
        · rw [hxq, hst.2.1]; split_ifs
          · rcases hqp with ⟨hi, hf, ht⟩; unfold monoScanRule; cases v
            · have hrz := hf rfl; subst hrz; simp only [hi, Bool.not_false]
              split_ifs <;> simp [finBool] <;> omega
            · have hrz := ht rfl; subst hrz; simp only [hi, Bool.not_true]
              split_ifs <;> simp [finBool] <;> omega
          · exact hqp.1
        · rw [hst.2.2 x hxq]; exact hp0 x
      | poisedInc i c tgt =>
        rw [hsq] at hqp; have hst := mono_step_inc S C₀ q i c tgt hsq
        refine ⟨by rw [hst.1, Function.update_of_ne (by rw [hqp.2]; exact (finBool_not_ne v).symm)]; exact hr0,
          fun x => by
            by_cases hxq : x = q
            · rw [hxq, hst.2.1]; exact hqp.1
            · rw [hst.2.2 x hxq]; exact hp0 x⟩
      | done _ =>
        have hstep : A.step C₀ q = C₀ := by unfold A DetAlgo.step; rw [hsq]; rfl
        rw [hstep]; exact ⟨hr0, hp0⟩
  have hst := hinv.2 p
  cases hdp : ((A.exec (A.initConfig inp) α).procState p) with
  | collect0 _ | collect1 _ _ | check0 _ _ _ | check1 _ _ _ | poisedInc _ _ _ =>
    change A.decided ((A.exec (A.initConfig inp) α).procState p) = some v at hdec; rw [hdp] at hdec; cases hdec
  | done out =>
    change A.decided ((A.exec (A.initConfig inp) α).procState p) = some v at hdec
    rw [hdp] at hdec hst; rw [Option.some.inj hdec] at hst; cases v <;> simp at hst

private def monoSoloGap (n r0 r1 : ℕ) : ℕ :=
  if r1 + n + 1 ≤ r0 then 0 else if r0 + n + 1 ≤ r1 then 0
  else if r1 < r0 then (r1 + n + 1) - r0 else if r0 < r1 then (r0 + n + 1) - r1 else n + 1

private lemma mono_exec_4_from_collect0 {n : ℕ} (S : MonoCounterSpec n)
    (C : DetConfig (monoPairAlgo S)) (p : Fin n) (inp : Bool) (hpc : C.procState p = .collect0 inp) :
    ((monoPairAlgo S).exec C (List.replicate 4 p)).objVal = C.objVal ∧
    ((monoPairAlgo S).exec C (List.replicate 4 p)).procState p =
      monoScanRule n inp (S.rank (C.objVal 0)) (S.rank (C.objVal 1)) := by
  have h1 := mono_step_read S C p _ (.collect1 inp (S.rank (C.objVal 0))) 0 hpc rfl rfl
    (by simp [monoPairAlgo, S.respRank_read])
  have h2 := mono_step_read S ((monoPairAlgo S).step C p) p _
    (.check0 inp (S.rank (C.objVal 0)) (S.rank (C.objVal 1))) 1 h1.2.1 rfl rfl
    (by rw [h1.1]; simp [monoPairAlgo, S.respRank_read])
  have h3 := mono_step_read S ((monoPairAlgo S).step ((monoPairAlgo S).step C p) p) p _
    (.check1 inp (S.rank (C.objVal 0)) (S.rank (C.objVal 1))) 0 h2.2.1 rfl rfl
    (by rw [h2.1, h1.1]; simp [monoPairAlgo, S.respRank_read])
  have h4 := mono_step_read S ((monoPairAlgo S).step ((monoPairAlgo S).step ((monoPairAlgo S).step C p) p) p) p _
    (monoScanRule n inp (S.rank (C.objVal 0)) (S.rank (C.objVal 1))) 1 h3.2.1 rfl rfl
    (by rw [h3.1, h2.1, h1.1]; simp [monoPairAlgo, S.respRank_read])
  exact ⟨by change ((monoPairAlgo S).step ((monoPairAlgo S).step ((monoPairAlgo S).step
      ((monoPairAlgo S).step C p) p) p) p).objVal = _; rw [h4.1, h3.1, h2.1, h1.1],
    by change ((monoPairAlgo S).step ((monoPairAlgo S).step ((monoPairAlgo S).step
      ((monoPairAlgo S).step C p) p) p) p).procState p = _; exact h4.2.1⟩

private lemma mono_obstructionFree {n : ℕ} (S : MonoCounterSpec n) :
    (monoPairAlgo S).ObstructionFree := by
  let A := monoPairAlgo S
  have hdone4 : ∀ (C : DetConfig A) (p : Fin n) (inp : Bool), C.procState p = .collect0 inp →
      (S.rank (C.objVal 1) + n + 1 ≤ S.rank (C.objVal 0) ∨
        S.rank (C.objVal 0) + n + 1 ≤ S.rank (C.objVal 1)) →
      ∃ t : ℕ, (A.decided ((A.exec C (List.replicate t p)).procState p)).isSome := by
    intro C p inp hpc hgap0
    refine ⟨4, ?_⟩
    rw [(mono_exec_4_from_collect0 S C p inp hpc).2]; unfold monoScanRule
    rcases hgap0 with h | h
    · simp [h, A, monoPairAlgo]
    · by_cases h0 : S.rank (C.objVal 1) + n + 1 ≤ S.rank (C.objVal 0) <;> simp [h0, h, A, monoPairAlgo]
  have hFromCollect0 : ∀ k C p inp, MonoStateInv S C → C.procState p = .collect0 inp →
      monoSoloGap n (S.rank (C.objVal 0)) (S.rank (C.objVal 1)) ≤ k →
      ∃ t : ℕ, (A.decided ((A.exec C (List.replicate t p)).procState p)).isSome := by
    intro k; induction k with
    | zero =>
      intro C p inp _ hpc hk
      refine hdone4 C p inp hpc ?_
      dsimp only [monoSoloGap] at hk
      by_cases h0 : S.rank (C.objVal 1) + n + 1 ≤ S.rank (C.objVal 0); · exact Or.inl h0
      by_cases h1 : S.rank (C.objVal 0) + n + 1 ≤ S.rank (C.objVal 1); · exact Or.inr h1
      exfalso; simp only [h0, h1, ↓reduceIte] at hk; split_ifs at hk <;> omega
    | succ k ih =>
      intro C p inp hInv hpc hk
      by_cases hgap0 : S.rank (C.objVal 1) + n + 1 ≤ S.rank (C.objVal 0) ∨
          S.rank (C.objVal 0) + n + 1 ≤ S.rank (C.objVal 1)
      · exact hdone4 C p inp hpc hgap0
      · let C4 := A.exec C (List.replicate 4 p); let C5 := A.step C4 p
        have hInv4 := monoStateInv_step S _ (monoStateInv_step S _ (monoStateInv_step S _
          (monoStateInv_step S C hInv p) p) p) p
        have h4 := mono_exec_4_from_collect0 S C p inp hpc
        have h0n : ¬(S.rank (C.objVal 1) + n + 1 ≤ S.rank (C.objVal 0)) := fun h => hgap0 (Or.inl h)
        have h1n : ¬(S.rank (C.objVal 0) + n + 1 ≤ S.rank (C.objVal 1)) := fun h => hgap0 (Or.inr h)
        have hc_choice : ∃ c : Fin 2, C4.procState p = .poisedInc inp c (S.rank (C.objVal c) + 1) ∧
            monoSoloGap n (if c = 0 then S.rank (C.objVal 0) + 1 else S.rank (C.objVal 0))
              (if c = 1 then S.rank (C.objVal 1) + 1 else S.rank (C.objVal 1)) ≤ k := by
          dsimp only [C4]; rw [h4.2]; unfold monoScanRule; simp only [h0n, h1n, ↓reduceIte]
          dsimp only [monoSoloGap] at hk ⊢; simp only [h0n, h1n, ↓reduceIte] at hk
          by_cases hgt : S.rank (C.objVal 1) < S.rank (C.objVal 0)
          · refine ⟨0, by simp [hgt]; rfl, by simp only [hgt, ↓reduceIte] at hk ⊢; split_ifs at hk ⊢ <;> omega⟩
          · by_cases hlt : S.rank (C.objVal 0) < S.rank (C.objVal 1)
            · refine ⟨1, by simp [hgt, hlt]; rfl, by
                simp only [hgt, hlt, ↓reduceIte] at hk ⊢; split_ifs at hk ⊢ <;> omega⟩
            · cases inp
              · exact ⟨0, by simp [hgt, hlt, finBool]; rfl, by
                  simp only [hgt, hlt, ↓reduceIte] at hk ⊢; split_ifs at ⊢ <;> omega⟩
              · exact ⟨1, by simp [hgt, hlt, finBool]; rfl, by
                  simp only [hgt, hlt, ↓reduceIte] at hk ⊢; split_ifs at ⊢ <;> omega⟩
        rcases hc_choice with ⟨c, hpoised, hnewGap⟩
        have h5 := mono_step_inc S C4 p inp c (S.rank (C.objVal c) + 1) hpoised
        have hC5gap : monoSoloGap n (S.rank (C5.objVal 0)) (S.rank (C5.objVal 1)) ≤ k := by
          change monoSoloGap n (S.rank (((monoPairAlgo S).step C4 p).objVal 0))
            (S.rank (((monoPairAlgo S).step C4 p).objVal 1)) ≤ k
          rw [h5.1, h4.1]
          rcases fin2_cases c with rfl | rfl
          · simpa [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
              S.rank_inc_progress p (C.objVal 0) hInv.valid0] using hnewGap
          · simpa [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
              S.rank_inc_progress p (C.objVal 1) hInv.valid1] using hnewGap
        rcases ih C5 p inp (monoStateInv_step S C4 hInv4 p) h5.2.1 hC5gap with ⟨t, ht⟩
        exact ⟨t + 5, by
          rw [show t + 5 = 4 + (t + 1) by omega, List.replicate_add, A.exec_append,
            List.replicate_succ, DetAlgo.exec_cons]; exact ht⟩
  intro C hC p; rcases hC with ⟨inp, α, rfl⟩
  have hInv : MonoStateInv S (A.exec (A.initConfig inp) α) := by
    suffices h : ∀ C₀, MonoStateInv S C₀ → MonoStateInv S (A.exec C₀ α) from h _ (monoStateInv_init S inp)
    intro C₀ h0; induction α generalizing C₀ with
    | nil => exact h0
    | cons q α ih => exact ih _ (monoStateInv_step S C₀ h0 q)
  let C₀ := A.exec (A.initConfig inp) α
  have hstep_to_collect0 : ∀ (C' : DetConfig A) (s' : MonoPhase),
      C'.procState p = s' → ∃ t : ℕ, (A.decided ((A.exec C' (List.replicate t p)).procState p)).isSome ∨
        ∃ i, (A.exec C' (List.replicate t p)).procState p = .collect0 i := by
    have h_rule : ∀ (C₁ : DetConfig A) j r0 r1, C₁.procState p = monoScanRule n j r0 r1 →
        ∃ t : ℕ, (A.decided ((A.exec C₁ (List.replicate t p)).procState p)).isSome ∨
          ∃ i, (A.exec C₁ (List.replicate t p)).procState p = .collect0 i := by
      intro C₁ j r0 r1 hr
      cases hrule : monoScanRule n j r0 r1 with
      | done _ => exact ⟨0, Or.inl (by
          rw [List.replicate_zero, DetAlgo.exec_nil]; change ((monoPairAlgo S).decided (C₁.procState p)).isSome
          rw [hr, hrule]; rfl)⟩
      | poisedInc k c tgt =>
        have hi := mono_step_inc S C₁ p k c tgt (by rw [hr, hrule])
        exact ⟨1, Or.inr ⟨k, by simpa [A, List.replicate] using hi.2.1⟩⟩
      | collect0 _ | collect1 _ _ | check0 _ _ _ | check1 _ _ _ =>
        exfalso; unfold monoScanRule at hrule; split_ifs at hrule
    have h_shift : ∀ (C' : DetConfig A) (t' : ℕ),
        (∃ t, (A.decided ((A.exec (A.exec C' (List.replicate t' p)) (List.replicate t p)).procState p)).isSome ∨
          ∃ i, (A.exec (A.exec C' (List.replicate t' p)) (List.replicate t p)).procState p = .collect0 i) →
        ∃ t, (A.decided ((A.exec C' (List.replicate t p)).procState p)).isSome ∨
          ∃ i, (A.exec C' (List.replicate t p)).procState p = .collect0 i := fun C' t' ⟨t, ht⟩ =>
      ⟨t' + t, by rwa [List.replicate_add, A.exec_append]⟩
    have h_chk1 : ∀ (C₁ : DetConfig A) i r0 r1, C₁.procState p = .check1 i r0 r1 →
        ∃ t : ℕ, (A.decided ((A.exec C₁ (List.replicate t p)).procState p)).isSome ∨
          ∃ i, (A.exec C₁ (List.replicate t p)).procState p = .collect0 i := by
      intro C₁ i r0 r1 hcs
      by_cases he1 : S.rank (C₁.objVal 1) = r1
      · have h1 := mono_step_read S C₁ p _ (monoScanRule n i r0 r1) 1 hcs rfl rfl
          (by simp [monoPairAlgo, he1, S.respRank_read])
        exact h_shift C₁ 1 (h_rule _ i r0 r1 (by simpa [A, List.replicate] using h1.2.1))
      · have h1 := mono_step_read S C₁ p _ (.collect0 i) 1 hcs rfl rfl (by simp [monoPairAlgo, he1, S.respRank_read])
        exact ⟨1, Or.inr ⟨i, by simpa [A, List.replicate] using h1.2.1⟩⟩
    have h_chk0 : ∀ (C₁ : DetConfig A) i r0 r1, C₁.procState p = .check0 i r0 r1 →
        ∃ t : ℕ, (A.decided ((A.exec C₁ (List.replicate t p)).procState p)).isSome ∨
          ∃ i, (A.exec C₁ (List.replicate t p)).procState p = .collect0 i := by
      intro C₁ i r0 r1 hcs
      by_cases he0 : S.rank (C₁.objVal 0) = r0
      · have h1 := mono_step_read S C₁ p _ (.check1 i r0 r1) 0 hcs rfl rfl
          (by simp [monoPairAlgo, he0, S.respRank_read])
        exact h_shift C₁ 1 (h_chk1 _ i r0 r1 (by simpa [A, List.replicate] using h1.2.1))
      · have h1 := mono_step_read S C₁ p _ (.collect0 i) 0 hcs rfl rfl (by simp [monoPairAlgo, he0, S.respRank_read])
        exact ⟨1, Or.inr ⟨i, by simpa [A, List.replicate] using h1.2.1⟩⟩
    intro C' s' hs'
    cases s' with
    | collect0 i => exact ⟨0, Or.inr ⟨i, by simpa using hs'⟩⟩
    | collect1 i r0 =>
      have h1 := mono_step_read S C' p _ (.check0 i r0 (S.rank (C'.objVal 1))) 1 hs' rfl rfl
        (by simp [monoPairAlgo, S.respRank_read])
      exact h_shift C' 1 (h_chk0 _ i r0 _ (by simpa [A, List.replicate] using h1.2.1))
    | check0 i r0 r1 => exact h_chk0 C' i r0 r1 hs'
    | check1 i r0 r1 => exact h_chk1 C' i r0 r1 hs'
    | poisedInc i c tgt =>
      have h1 := mono_step_inc S C' p i c tgt hs'
      exact ⟨1, Or.inr ⟨i, by simpa [A, List.replicate] using h1.2.1⟩⟩
    | done _ => exact ⟨0, Or.inl (by
        rw [List.replicate_zero, DetAlgo.exec_nil]; change ((monoPairAlgo S).decided (C'.procState p)).isSome
        rw [hs']; rfl)⟩
  rcases hstep_to_collect0 C₀ (C₀.procState p) rfl with ⟨t₀, hdone | ⟨i, hcol⟩⟩
  · exact ⟨t₀, hdone⟩
  · have hInv1 : MonoStateInv S (A.exec C₀ (List.replicate t₀ p)) := by
      clear hcol
      have hgen : ∀ t C', MonoStateInv S C' → MonoStateInv S (A.exec C' (List.replicate t p)) := by
        intro t
        induction t with
        | zero => intro C' h; exact h
        | succ t ih => intro C' h; rw [List.replicate_succ, DetAlgo.exec_cons]; exact ih _ (monoStateInv_step S C' h p)
      exact hgen t₀ C₀ hInv
    rcases hFromCollect0 (monoSoloGap n (S.rank ((A.exec C₀ (List.replicate t₀ p)).objVal 0))
      (S.rank ((A.exec C₀ (List.replicate t₀ p)).objVal 1))) _ p i hInv1 hcol le_rfl with ⟨t₁, ht₁⟩
    exact ⟨t₀ + t₁, by rw [List.replicate_add, A.exec_append]; exact ht₁⟩

/-- Shared theorem: `monoPairAlgo S` solves obstruction-free binary consensus on `2` objects for any
valid `MonoCounterSpec n`. -/
theorem monoPairAlgo_solvesOFBinaryConsensus {n : ℕ} (S : MonoCounterSpec n) :
    (monoPairAlgo S).SolvesOFBinaryConsensus where
  agreement := mono_agreement S
  validity := mono_validity S
  obstructionFree := mono_obstructionFree S

/-- Instantiate `MonoCounterSpec n` on `maxRegObjSpec` using prime-free `maxRegCode` (`[EllenGS16-E1]`). -/
def maxRegCounterSpec (n : ℕ) (hn : 1 ≤ n) : MonoCounterSpec n where
  obj := maxRegObjSpec
  rank := maxRegRank n
  Valid := ValidMaxReg n
  readOp := .readMax
  incOp := fun p t => .writeMax (maxRegCode n (max 1 t) p.val)
  respRank := maxRegRank n
  readResp := id
  valid_init := Or.inl rfl
  rank_init := rfl
  spec_read := fun _ => rfl
  respRank_read := fun _ => rfl
  valid_inc := fun p t v hv => by
    rcases le_total v (maxRegCode n (max 1 t) p.val) with hle | hle
    · change ValidMaxReg n (max v (maxRegCode n (max 1 t) p.val))
      rw [max_eq_right hle]
      exact Or.inr ⟨max 1 t, p.val, by omega, p.isLt, rfl⟩
    · change ValidMaxReg n (max v (maxRegCode n (max 1 t) p.val))
      rw [max_eq_left hle]; exact hv
  rank_inc_mono := fun p t v hv => by
    rcases le_total v (maxRegCode n (max 1 t) p.val) with hle | hle
    · change maxRegRank n v ≤ maxRegRank n (max v (maxRegCode n (max 1 t) p.val))
      rw [max_eq_right hle]
      exact maxRegRank_mono hn hv (Or.inr ⟨max 1 t, p.val, by omega, p.isLt, rfl⟩) hle
    · change maxRegRank n v ≤ maxRegRank n (max v (maxRegCode n (max 1 t) p.val))
      rw [max_eq_left hle]
  rank_inc_step := fun p t v hv ht => by
    rcases le_total v (maxRegCode n (max 1 t) p.val) with hle | hle
    · change maxRegRank n (max v (maxRegCode n (max 1 t) p.val)) ≤ maxRegRank n v + 1
      rw [max_eq_right hle, maxRegRank_code hn p.isLt]
      omega
    · change maxRegRank n (max v (maxRegCode n (max 1 t) p.val)) ≤ maxRegRank n v + 1
      rw [max_eq_left hle]; omega
  rank_inc_progress := fun p v hv => by
    change maxRegRank n (max v (maxRegCode n (max 1 (maxRegRank n v + 1)) p.val)) = maxRegRank n v + 1
    have hm : max 1 (maxRegRank n v + 1) = maxRegRank n v + 1 := by omega
    rw [hm]
    have hlt : v < maxRegCode n (maxRegRank n v + 1) p.val := by
      rcases hv with rfl | ⟨r, x, _, hx, rfl⟩
      · exact maxRegCode_pos n _ _
      · rw [maxRegRank_code hn hx]
        exact (maxRegCode_lt_iff hx p.isLt).mpr (Or.inl (by omega))
    rw [max_eq_right (le_of_lt hlt), maxRegRank_code hn p.isLt]

/-- **Theorem 4.2 (Upper Bound for Max-Registers):** For all `n ≥ 1` (hence `SP = 2` together with
`Theorem 4.1` for `n ≥ 2`), `n` processes solve obstruction-free binary consensus using `2`
`maxRegObjSpec` memory locations via the repaired `y = n + 1` lexicographic double-collect protocol
(`[EllenGS16-E1]`). -/
theorem theorem42_maxReg_sp2 (n : ℕ) (hn : 1 ≤ n) :
    ∃ A : DetAlgo n 2 (fun _ => maxRegObjSpec) Bool Bool, A.SolvesOFBinaryConsensus :=
  ⟨monoPairAlgo (maxRegCounterSpec n hn), monoPairAlgo_solvesOFBinaryConsensus _⟩

end MaxRegisterHierarchy

/-! ## Section 5: Increment, Fetch-and-Increment, and Round Lifting (`Theorem 5.1`, `Lemma 5.2`,
`Theorem 5.3`, `[E2]`) -/

section BoundedSpaceHierarchy

private def faiCountFrom {n : ℕ} (A : DetAlgo n 1 (fun _ => readWriteFaiObjSpec) Bool Bool)
    (p : Fin n) : DetConfig A → ℕ → ℕ
  | _, 0 => 0
  | C, t + 1 =>
    let here := match A.decided (C.procState p), A.nextAct p (C.procState p) with
      | none, some ⟨_, .fai⟩ => 1
      | _, _ => 0
    here + faiCountFrom A p (A.step C p) t

private def hasWriteBefore {n : ℕ} (A : DetAlgo n 1 (fun _ => readWriteFaiObjSpec) Bool Bool)
    (p : Fin n) : DetConfig A → ℕ → Bool
  | _, 0 => false
  | C, t + 1 =>
    let here := match A.decided (C.procState p), A.nextAct p (C.procState p) with
      | none, some ⟨_, .write _⟩ => true
      | _, _ => false
    here || hasWriteBefore A p (A.step C p) t

private lemma fai_exec_objVal {n : ℕ} (A : DetAlgo n 1 (fun _ => readWriteFaiObjSpec) Bool Bool)
    (p : Fin n) (C : DetConfig A) (t : ℕ) (hw : hasWriteBefore A p C t = false) :
    (A.exec C (List.replicate t p)).objVal 0 = C.objVal 0 + faiCountFrom A p C t := by
  induction t generalizing C with
  | zero => simp [faiCountFrom]
  | succ t ih =>
    simp only [hasWriteBefore, Bool.or_eq_false_iff] at hw
    rw [List.replicate_succ, DetAlgo.exec_cons, ih (A.step C p) hw.2]
    dsimp only [faiCountFrom]
    have hw1 := hw.1
    cases hdec : A.decided (C.procState p) with
    | some _ =>
      have hst : (A.step C p).objVal 0 = C.objVal 0 := by unfold DetAlgo.step; rw [hdec]
      rw [hst]; dsimp only; omega
    | none =>
      cases hact : A.nextAct p (C.procState p) with
      | none =>
        have hst : (A.step C p).objVal 0 = C.objVal 0 := by unfold DetAlgo.step; rw [hdec, hact]
        rw [hst]; dsimp only; omega
      | some act =>
        rcases act with ⟨o, op⟩
        have ho : o = 0 := Fin.eq_zero o
        subst ho
        cases op with
        | read =>
          have hst : (A.step C p).objVal 0 = C.objVal 0 := by
            unfold DetAlgo.step; simp [hdec, hact, readWriteFaiObjSpec]
          rw [hst]; simp
        | fai =>
          have hst : (A.step C p).objVal 0 = C.objVal 0 + 1 := by
            unfold DetAlgo.step; simp [hdec, hact, readWriteFaiObjSpec]
          rw [hst]; dsimp only; omega
        | write x =>
          simp [hdec, hact] at hw1

private lemma fai_exact_prefix {n : ℕ} (A : DetAlgo n 1 (fun _ => readWriteFaiObjSpec) Bool Bool)
    (p : Fin n) (C : DetConfig A) (T : ℕ) (hw : hasWriteBefore A p C T = false) :
    ∀ k ≤ faiCountFrom A p C T, ∃ t ≤ T, hasWriteBefore A p C t = false ∧ faiCountFrom A p C t = k := by
  induction T generalizing C with
  | zero =>
    intro k hk; simp [faiCountFrom] at hk; subst hk; exact ⟨0, le_rfl, rfl, rfl⟩
  | succ T ih =>
    intro k hk
    cases k with
    | zero => exact ⟨0, Nat.zero_le _, rfl, rfl⟩
    | succ k' =>
      simp only [hasWriteBefore, Bool.or_eq_false_iff] at hw
      dsimp only [faiCountFrom] at hk
      by_cases hhere : (match A.decided (C.procState p), A.nextAct p (C.procState p) with
          | none, some ⟨_, .fai⟩ => 1 | _, _ => 0) = 1
      · rw [hhere] at hk
        rcases ih (A.step C p) hw.2 k' (by omega) with ⟨t', ht', hw', hf'⟩
        refine ⟨t' + 1, by omega, ?_, ?_⟩
        · simp [hasWriteBefore, hw.1, hw']
        · dsimp only [faiCountFrom]; rw [hhere, hf']; omega
      · have h0 : (match A.decided (C.procState p), A.nextAct p (C.procState p) with
            | none, some ⟨_, .fai⟩ => 1 | _, _ => 0) = 0 := by
          cases hd : A.decided (C.procState p) with
          | some _ => rfl
          | none =>
            cases ha : A.nextAct p (C.procState p) with
            | none => rfl
            | some a =>
              rcases a with ⟨_, op⟩
              cases op with
              | read | write _ => rfl
              | fai => exfalso; exact hhere (by simp [hd, ha])
        rw [h0] at hk
        rcases ih (A.step C p) hw.2 (k' + 1) (by omega) with ⟨t', ht', hw', hf'⟩
        refine ⟨t' + 1, by omega, ?_, ?_⟩
        · simp [hasWriteBefore, hw.1, hw']
        · dsimp only [faiCountFrom]; rw [h0, hf']; omega

private lemma fai_writeFree_or_poised {n : ℕ}
    (A : DetAlgo n 1 (fun _ => readWriteFaiObjSpec) Bool Bool)
    (p : Fin n) (C : DetConfig A) (T : ℕ) :
    hasWriteBefore A p C T = false ∨
      ∃ t < T, hasWriteBefore A p C t = false ∧ ∃ x,
        A.decided ((A.exec C (List.replicate t p)).procState p) = none ∧
        A.nextAct p ((A.exec C (List.replicate t p)).procState p) = some ⟨0, .write x⟩ := by
  induction T generalizing C with
  | zero => exact Or.inl rfl
  | succ T ih =>
    cases hw0 : (match A.decided (C.procState p), A.nextAct p (C.procState p) with
        | none, some ⟨_, .write _⟩ => true | _, _ => false) with
    | true =>
      right
      cases hdec : A.decided (C.procState p) with
      | some _ => simp [hdec] at hw0
      | none =>
        cases hact : A.nextAct p (C.procState p) with
        | none => simp [hdec, hact] at hw0
        | some act =>
          rcases act with ⟨o, op⟩
          have ho : o = 0 := Fin.eq_zero o
          subst ho
          cases op with
          | read | fai => simp [hdec, hact] at hw0
          | write x => exact ⟨0, Nat.zero_lt_succ T, rfl, x, by simpa using hdec, by simpa using hact⟩
    | false =>
      rcases ih (A.step C p) with h | ⟨t', ht', hwf', x, hd', ha'⟩
      · left; simp [hasWriteBefore, hw0, h]
      · right; exact ⟨t' + 1, Nat.succ_lt_succ ht', by simp [hasWriteBefore, hw0, hwf'],
          x, by simpa [List.replicate_succ] using hd', by simpa [List.replicate_succ] using ha'⟩

private lemma fai_contra_dir {n : ℕ}
    (A : DetAlgo n 1 (fun _ => readWriteFaiObjSpec) Bool Bool)
    (hA : A.SolvesOFBinaryConsensus) (p₀ p₁ : Fin n) (hpne : p₀ ≠ p₁)
    (b₀ b₁ : Bool) (hb : b₀ ≠ b₁)
    (T₀ t₀ : ℕ) (ht₀le : t₀ ≤ T₀)
    (hd₀ : A.decided ((A.exec (A.initConfig (fun _ => b₀)) (List.replicate T₀ p₀)).procState p₀) =
      some b₀)
    (ht₀wf : hasWriteBefore A p₀ (A.initConfig (fun _ => b₀)) t₀ = false)
    (hstop₀ : t₀ = T₀ ∨ (t₀ < T₀ ∧ ∃ x,
      A.decided ((A.exec (A.initConfig (fun _ => b₀)) (List.replicate t₀ p₀)).procState p₀) = none ∧
      A.nextAct p₀ ((A.exec (A.initConfig (fun _ => b₀)) (List.replicate t₀ p₀)).procState p₀) =
        some ⟨0, .write x⟩))
    (t₁ : ℕ) (ht₁wf : hasWriteBefore A p₀ (A.initConfig (fun _ => b₁)) t₁ = false)
    (hk : faiCountFrom A p₀ (A.initConfig (fun _ => b₀)) t₀ ≤
      faiCountFrom A p₀ (A.initConfig (fun _ => b₁)) t₁) : False := by
  let I₀ := A.initConfig (fun _ => b₀)
  let I₁ := A.initConfig (fun _ => b₁)
  let inpMixed : Fin n → Bool := fun q => if q = p₀ then b₀ else b₁
  let Imix := A.initConfig inpMixed
  let k₀ := faiCountFrom A p₀ I₀ t₀
  rcases fai_exact_prefix A p₀ I₁ t₁ ht₁wf k₀ hk with ⟨t₁', _, ht₁'wf, hk₁'⟩
  let C' := A.exec I₁ (List.replicate t₁' p₀)
  have hC'reach : A.Reachable C' := ⟨fun _ => b₁, List.replicate t₁' p₀, rfl⟩
  obtain ⟨s, hs⟩ := hA.obstructionFree C' hC'reach p₁
  obtain ⟨v₁, hv₁⟩ := Option.isSome_iff_exists.mp hs
  have hv₁_eq : v₁ = b₁ := by
    have hv := hv₁
    change A.decided ((A.exec (A.exec (A.initConfig (fun _ => b₁)) (List.replicate t₁' p₀))
      (List.replicate s p₁)).procState p₁) = some v₁ at hv
    rw [← A.exec_append] at hv
    obtain ⟨q, hq⟩ := hA.validity (fun _ => b₁) _ p₁ v₁ hv
    exact hq.symm
  have hv₁' : A.decided ((A.exec I₁ (List.replicate t₁' p₀ ++ List.replicate s p₁)).procState p₁) =
      some b₁ := by
    rw [← hv₁_eq, A.exec_append]; exact hv₁
  let C := A.exec Imix (List.replicate t₀ p₀)
  have hCreach : A.Reachable C := ⟨inpMixed, List.replicate t₀ p₀, rfl⟩
  have hindMix0 := A.exec_indist_all_obj (P := fun q => q = p₀) Imix I₀ (List.replicate t₀ p₀)
    (fun q hq => by subst hq; simp [Imix, I₀, DetAlgo.initConfig, inpMixed]) rfl
    (fun q hq => (List.mem_replicate.mp hq).2)
  have hCobj : C.objVal = C'.objVal := by
    ext o; rw [Fin.eq_zero o]
    have h1 : C.objVal 0 = 0 + k₀ := by
      rw [show C.objVal 0 = (A.exec I₀ (List.replicate t₀ p₀)).objVal 0 from congrFun hindMix0.2 0]
      exact fai_exec_objVal A p₀ I₀ t₀ ht₀wf
    have h2 : C'.objVal 0 = 0 + k₀ := by
      have h1eq := fai_exec_objVal A p₀ I₁ t₁' ht₁'wf
      change C'.objVal 0 = I₁.objVal 0 + faiCountFrom A p₀ I₁ t₁' at h1eq; rw [hk₁'] at h1eq; exact h1eq
    rw [h1, h2]
  have hCp1 : C.procState p₁ = C'.procState p₁ := by
    rw [show C.procState p₁ = Imix.procState p₁ from A.exec_procState_of_not_mem _ _
        (fun h => hpne (List.mem_replicate.mp h).2.symm),
      show C'.procState p₁ = I₁.procState p₁ from A.exec_procState_of_not_mem _ _
        (fun h => hpne (List.mem_replicate.mp h).2.symm)]
    simp [Imix, I₁, DetAlgo.initConfig, inpMixed, hpne.symm]
  let Cγ := A.exec C (List.replicate s p₁)
  have hCγreach : A.Reachable Cγ := det_reachable_exec hCreach _
  have hindCp1 := A.exec_indist_all_obj (P := fun q => q = p₁) C C' (List.replicate s p₁)
    (fun q hq => by subst hq; exact hCp1) hCobj (fun q hq => (List.mem_replicate.mp hq).2)
  have hp1_dec : A.decided (Cγ.procState p₁) = some b₁ := by
    change A.decided ((A.exec C (List.replicate s p₁)).procState p₁) = some b₁
    rw [hindCp1.1 p₁ rfl, ← hv₁_eq]; exact hv₁
  rcases hstop₀ with rfl | ⟨hltT, x, hdecN, hactW⟩
  · have hp0_C : A.decided (C.procState p₀) = some b₀ := by rw [hindMix0.1 p₀ rfl]; exact hd₀
    exact hb (hA.agreement Cγ hCγreach p₀ p₁ b₀ b₁ (A.exec_decided_mono C _ hp0_C) hp1_dec)
  · have hCγp0 : Cγ.procState p₀ = C.procState p₀ :=
      A.exec_procState_of_not_mem C _ (fun h => hpne (List.mem_replicate.mp h).2)
    let C₀ := A.exec I₀ (List.replicate t₀ p₀)
    have hp0_eq : C.procState p₀ = C₀.procState p₀ := hindMix0.1 p₀ rfl
    let C1γ := A.step Cγ p₀; let C1₀ := A.step C₀ p₀
    have hstep_obj : C1γ.objVal = C1₀.objVal := by
      ext o; rw [Fin.eq_zero o]; unfold C1γ C1₀ DetAlgo.step; rw [hCγp0, hp0_eq, hdecN, hactW]
      simp [readWriteFaiObjSpec]
    have hstep_ps : C1γ.procState p₀ = C1₀.procState p₀ := by
      unfold C1γ C1₀ DetAlgo.step; rw [hCγp0, hp0_eq, hdecN, hactW]; simp [readWriteFaiObjSpec]
    have hindFin := A.exec_indist_all_obj (P := fun q => q = p₀) C1γ C1₀ (List.replicate (T₀ - t₀ - 1) p₀)
      (fun q hq => by subst hq; exact hstep_ps) hstep_obj (fun q hq => (List.mem_replicate.mp hq).2)
    have hC10_exec : A.exec C1₀ (List.replicate (T₀ - t₀ - 1) p₀) = A.exec I₀ (List.replicate T₀ p₀) := by
      have hsplit : T₀ = t₀ + (1 + (T₀ - t₀ - 1)) := by omega
      change A.exec (A.step C₀ p₀) (List.replicate (T₀ - t₀ - 1) p₀) = _
      conv_rhs => rw [hsplit]
      rw [List.replicate_add, A.exec_append, List.replicate_add, A.exec_append,
        List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil]
    have hp0_fin : A.decided ((A.exec Cγ (p₀ :: List.replicate (T₀ - t₀ - 1) p₀)).procState p₀) = some b₀ := by
      rw [DetAlgo.exec_cons]; change A.decided ((A.exec C1γ (List.replicate (T₀ - t₀ - 1) p₀)).procState p₀) = some b₀
      rw [hindFin.1 p₀ rfl, hC10_exec]; exact hd₀
    exact hb (hA.agreement _ (det_reachable_exec hCγreach _) p₀ p₁ b₀ b₁
      hp0_fin (A.exec_decided_mono Cγ _ hp1_dec))

/-- **Theorem 5.1 (`[EllenGS16-E2]`):** For all `n ≥ 2`, `n` processes cannot solve
obstruction-free binary consensus using a single `{read, write, fetch-and-increment}` memory
location (`readWriteFaiObjSpec`). -/
theorem theorem51_one_readWriteFai_no_of_consensus (n : ℕ) (hn : 2 ≤ n) :
    ¬ ∃ A : DetAlgo n 1 (fun _ => readWriteFaiObjSpec) Bool Bool, A.SolvesOFBinaryConsensus := by
  rintro ⟨A, hA⟩
  let p₀ : Fin n := ⟨0, by omega⟩; let p₁ : Fin n := ⟨1, by omega⟩
  have hpne : p₀ ≠ p₁ := fun h => by have h01 := congrArg Fin.val h; dsimp [p₀, p₁] at h01; omega
  obtain ⟨T₀, hT₀⟩ := solo_validity_outcome A hA p₀ false
  obtain ⟨T₁, hT₁⟩ := solo_validity_outcome A hA p₀ true
  have hpre : ∀ (b : Bool) T, ∃ t ≤ T, hasWriteBefore A p₀ (A.initConfig (fun _ => b)) t = false ∧
      (t = T ∨ (t < T ∧ ∃ x,
        A.decided ((A.exec (A.initConfig (fun _ => b)) (List.replicate t p₀)).procState p₀) = none ∧
        A.nextAct p₀ ((A.exec (A.initConfig (fun _ => b)) (List.replicate t p₀)).procState p₀) =
          some ⟨0, .write x⟩)) := fun b T => by
    rcases fai_writeFree_or_poised A p₀ (A.initConfig (fun _ => b)) T with hwf | ⟨t, hlt, hwf, x, hd, ha⟩
    · exact ⟨T, le_rfl, hwf, Or.inl rfl⟩
    · exact ⟨t, Nat.le_of_lt hlt, hwf, Or.inr ⟨hlt, x, hd, ha⟩⟩
  rcases hpre false T₀ with ⟨t₀, ht₀le, ht₀wf, hstop₀⟩
  rcases hpre true T₁ with ⟨t₁, ht₁le, ht₁wf, hstop₁⟩
  rcases le_total (faiCountFrom A p₀ (A.initConfig (fun _ => false)) t₀)
      (faiCountFrom A p₀ (A.initConfig (fun _ => true)) t₁) with hle | hle
  · exact fai_contra_dir A hA p₀ p₁ hpne false true (by decide) T₀ t₀ ht₀le hT₀ ht₀wf hstop₀
      t₁ ht₁wf hle
  · exact fai_contra_dir A hA p₀ p₁ hpne true false (by decide) T₁ t₁ ht₁le hT₁ ht₁wf hstop₁
      t₀ ht₀wf hle

/-- Bit `i` of natural number `v`, defined arithmetically via `(v / 2 ^ i) % 2 = 1`. -/
def natBit (v i : ℕ) : Bool :=
  decide ((v / 2 ^ i) % 2 = 1)

private lemma natBit_div_two (v i : ℕ) : natBit (v / 2) i = natBit v (i + 1) := by
  simp only [natBit, Nat.div_div_eq_div_mul, pow_succ']

/-- Two naturals below `2 ^ k` agreeing on all bits `i < k` are equal. -/
lemma natBit_eq_of_all_lt : ∀ (k a b : ℕ), a < 2 ^ k → b < 2 ^ k →
    (∀ i < k, natBit a i = natBit b i) → a = b := by
  intro k; induction k with
  | zero => intro a b ha hb _; simp at ha hb; omega
  | succ k ih =>
    intro a b ha hb hall
    have ha2 : a / 2 < 2 ^ k := by rw [pow_succ'] at ha; omega
    have hb2 : b / 2 < 2 ^ k := by rw [pow_succ'] at hb; omega
    have hdiv : a / 2 = b / 2 := ih (a / 2) (b / 2) ha2 hb2 fun i hi => by
      rw [natBit_div_two, natBit_div_two]; exact hall (i + 1) (by omega)
    have h0 := hall 0 (Nat.zero_lt_succ k)
    simp only [natBit, pow_zero, Nat.div_one] at h0
    have hmod : a % 2 = b % 2 := by
      have ha_m : a % 2 < 2 := Nat.mod_lt a (by omega)
      have hb_m : b % 2 < 2 := Nat.mod_lt b (by omega)
      by_cases ha1 : a % 2 = 1
      · have h1 : decide (b % 2 = 1) = true := by rw [← h0, ha1]; rfl
        have hb1 : b % 2 = 1 := of_decide_eq_true h1
        omega
      · have h0b : decide (b % 2 = 1) = false := by
          rw [← h0, decide_eq_false_iff_not]; exact ha1
        have hb1 : b % 2 ≠ 1 := of_decide_eq_false h0b
        omega
    omega

private lemma natBit_mod_pow {v i r : ℕ} (hi : i < r) : natBit (v % 2 ^ r) i = natBit v i := by
  have hdiv : (v % 2 ^ r) / 2 ^ i = (v / 2 ^ i) % 2 ^ (r - i) := by
    have h1 : 2 ^ r = 2 ^ i * 2 ^ (r - i) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hi)]
    rw [h1, Nat.mod_mul_right_div_self]
  have hmod2 : ((v / 2 ^ i) % 2 ^ (r - i)) % 2 = (v / 2 ^ i) % 2 := by
    have h2 : 2 ∣ 2 ^ (r - i) := dvd_pow_self 2 (by omega)
    exact Nat.mod_mod_of_dvd _ h2
  simp only [natBit, hdiv, hmod2]

private lemma nat_eq_zero_of_lt_two_ne_one {q : ℕ} (hq : q < 2) (hne : q ≠ 1) : q = 0 := by
  omega

/-- Flipping only bit `r` (`r + 1 = k`) of `a < 2 ^ k` matches `b < 2 ^ k` whenever their bits
`0 .. r - 1` match and `natBit b r = bit`. -/
lemma natBit_reconstruct {r a b : ℕ} {bit : Bool}
    (ha : a < 2 ^ (r + 1)) (hb : b < 2 ^ (r + 1))
    (hpre : ∀ i < r, natBit a i = natBit b i) (hbr : natBit b r = bit) :
    (if bit == natBit a r then a else if bit then a + 2 ^ r else a - 2 ^ r) = b := by
  have hmod : a % 2 ^ r = b % 2 ^ r := natBit_eq_of_all_lt r (a % 2 ^ r) (b % 2 ^ r)
    (Nat.mod_lt a (by positivity)) (Nat.mod_lt b (by positivity))
    (fun i hi => by rw [natBit_mod_pow hi, natBit_mod_pow hi]; exact hpre i hi)
  have ha_q : a / 2 ^ r < 2 := by rw [pow_succ] at ha; exact Nat.div_lt_of_lt_mul ha
  have hb_q : b / 2 ^ r < 2 := by rw [pow_succ] at hb; exact Nat.div_lt_of_lt_mul hb
  have ha_div : a = 2 ^ r * (a / 2 ^ r) + a % 2 ^ r := (Nat.div_add_mod a (2 ^ r)).symm
  have hb_div : b = 2 ^ r * (b / 2 ^ r) + b % 2 ^ r := (Nat.div_add_mod b (2 ^ r)).symm
  cases ha_b : natBit a r <;> cases hbit : bit
  · have hne_a : a / 2 ^ r ≠ 1 := by rw [← Nat.mod_eq_of_lt ha_q]; exact of_decide_eq_false ha_b
    have hne_b : b / 2 ^ r ≠ 1 := by
      rw [← Nat.mod_eq_of_lt hb_q]; exact of_decide_eq_false (by simpa [natBit, hbit] using hbr)
    have ha0 : a / 2 ^ r = 0 := nat_eq_zero_of_lt_two_ne_one ha_q hne_a
    have hb0 : b / 2 ^ r = 0 := nat_eq_zero_of_lt_two_ne_one hb_q hne_b
    rw [ha0, Nat.mul_zero, Nat.zero_add] at ha_div
    rw [hb0, Nat.mul_zero, Nat.zero_add] at hb_div
    simp only [beq_self_eq_true, ↓reduceIte]; omega
  · have hne_a : a / 2 ^ r ≠ 1 := by rw [← Nat.mod_eq_of_lt ha_q]; exact of_decide_eq_false ha_b
    have heq_b : b / 2 ^ r = 1 := by
      rw [← Nat.mod_eq_of_lt hb_q]; exact of_decide_eq_true (by simpa [natBit, hbit] using hbr)
    have ha0 : a / 2 ^ r = 0 := nat_eq_zero_of_lt_two_ne_one ha_q hne_a
    rw [ha0, Nat.mul_zero, Nat.zero_add] at ha_div
    rw [heq_b, Nat.mul_one] at hb_div
    simp only [beq_iff_eq, Bool.true_eq_false, ↓reduceIte]; omega
  · have heq_a : a / 2 ^ r = 1 := by rw [← Nat.mod_eq_of_lt ha_q]; exact of_decide_eq_true ha_b
    have hne_b : b / 2 ^ r ≠ 1 := by
      rw [← Nat.mod_eq_of_lt hb_q]; exact of_decide_eq_false (by simpa [natBit, hbit] using hbr)
    have hb0 : b / 2 ^ r = 0 := nat_eq_zero_of_lt_two_ne_one hb_q hne_b
    rw [heq_a, Nat.mul_one] at ha_div
    rw [hb0, Nat.mul_zero, Nat.zero_add] at hb_div
    simp only [beq_iff_eq, Bool.false_eq_true, ↓reduceIte]; omega
  · have heq_a : a / 2 ^ r = 1 := by rw [← Nat.mod_eq_of_lt ha_q]; exact of_decide_eq_true ha_b
    have heq_b : b / 2 ^ r = 1 := by
      rw [← Nat.mod_eq_of_lt hb_q]; exact of_decide_eq_true (by simpa [natBit, hbit] using hbr)
    rw [heq_a, Nat.mul_one] at ha_div
    rw [heq_b, Nat.mul_one] at hb_div
    simp only [beq_self_eq_true, ↓reduceIte]; omega

/-- Computable operations for a designated `Val`-valued read/write slot implemented over `d`
shared objects of `slotObj` (used to parameterize `Lemma 5.2` across `d = 1` and `d = n`). -/
structure SlotOps (n : ℕ) (Val : Type) (d : ℕ) (slotObj : ObjSpec) where
  -- Local state while writing a candidate value into the slot.
  WState : Type
  -- Local state while reading a value from the slot.
  RState : Type
  -- Initialize a writer with candidate `val`.
  initWrite : Fin n → Val → WState
  -- Next shared-object operation during writing (`none` = local step).
  nextWriteAct : Fin n → WState → Option (Σ _j : Fin d, slotObj.Op)
  -- Local write transition.
  stepWriteLocal : Fin n → WState → WState
  -- Object-response write transition.
  stepWriteObj : Fin n → WState → Fin d → slotObj.Resp → WState
  -- Completion predicate for the write subroutine.
  writeDone : WState → Bool
  -- Candidate value carried by a write state.
  writeVal : WState → Val
  -- Initialize a reader.
  initRead : Fin n → RState
  -- Next shared-object operation during reading (`none` = local step).
  nextReadAct : Fin n → RState → Option (Σ _j : Fin d, slotObj.Op)
  -- Local read transition.
  stepReadLocal : Fin n → RState → RState
  -- Object-response read transition.
  stepReadObj : Fin n → RState → Fin d → slotObj.Resp → RState
  -- Write-once output extracted when reading completes.
  readOut : RState → Option Val

/-- Single solo write step on `(s, mem)` for `SlotOps`. -/
def SlotOps.writeStep {n : ℕ} {Val : Type} {d : ℕ} {slotObj : ObjSpec}
    (ops : SlotOps n Val d slotObj) (p : Fin n)
    (st : ops.WState × (Fin d → slotObj.Dom)) : ops.WState × (Fin d → slotObj.Dom) :=
  if ops.writeDone st.1 then st
  else match ops.nextWriteAct p st.1 with
  | none => (ops.stepWriteLocal p st.1, st.2)
  | some ⟨j, op⟩ =>
    let res := slotObj.spec (st.2 j) op
    (ops.stepWriteObj p st.1 j res.2, Function.update st.2 j res.1)

/-- Single solo read step on `(s, mem)` for `SlotOps`. -/
def SlotOps.readStep {n : ℕ} {Val : Type} {d : ℕ} {slotObj : ObjSpec}
    (ops : SlotOps n Val d slotObj) (p : Fin n)
    (st : ops.RState × (Fin d → slotObj.Dom)) : ops.RState × (Fin d → slotObj.Dom) :=
  match ops.readOut st.1 with
  | some _ => st
  | none => match ops.nextReadAct p st.1 with
    | none => (ops.stepReadLocal p st.1, st.2)
    | some ⟨j, op⟩ =>
      let res := slotObj.spec (st.2 j) op
      (ops.stepReadObj p st.1 j res.2, Function.update st.2 j res.1)

/-- Full verified contract for a designated `Val`-valued slot over `d` `slotObj` objects. -/
structure DesignatedSlotImpl (n : ℕ) (Val : Type) (d : ℕ) (slotObj : ObjSpec) where
  -- Underlying local/shared transitions.
  ops : SlotOps n Val d slotObj
  -- Slot invariant parameterized by the writer predicate `P` and completed-write flag `hw`.
  SlotInv : (Val → Prop) → (Fin d → slotObj.Dom) → Bool → Prop
  -- Initial reader has not produced an output.
  readOut_init : ∀ p, ops.readOut (ops.initRead p) = none
  -- Reading output is preserved across local steps.
  readOut_mono_local : ∀ p s v, ops.readOut s = some v → ops.readOut (ops.stepReadLocal p s) = some v
  -- Reading output is preserved across object steps.
  readOut_mono_obj : ∀ p s j resp v,
    ops.readOut s = some v → ops.readOut (ops.stepReadObj p s j resp) = some v
  -- Initial writer has not yet completed writing.
  writeDone_init : ∀ p val, ops.writeDone (ops.initWrite p val) = false
  -- Initial write state tracks the input `val`.
  writeVal_init : ∀ p val, ops.writeVal (ops.initWrite p val) = val
  -- Local write transitions preserve `writeVal`.
  writeVal_local : ∀ p s, ops.writeVal (ops.stepWriteLocal p s) = ops.writeVal s
  -- Object write transitions preserve `writeVal`.
  writeVal_obj : ∀ p s j resp, ops.writeVal (ops.stepWriteObj p s j resp) = ops.writeVal s
  -- Initial memory satisfies `SlotInv P` with `hw = false`.
  slotInv_init : ∀ P, SlotInv P (fun _ => slotObj.init) false
  -- Strengthening/weakening the predicate preserves `SlotInv`.
  slotInv_mono : ∀ {P Q : Val → Prop} {mem hw},
    (∀ v, P v → Q v) → SlotInv P mem hw → SlotInv Q mem hw
  -- Local write step preserves `SlotInv` and marks `hw = true` upon completion.
  slotInv_write_local : ∀ {P mem hw p s},
    P (ops.writeVal s) → SlotInv P mem hw →
    SlotInv P mem (hw || ops.writeDone (ops.stepWriteLocal p s))
  -- Shared-object write step preserves `SlotInv` and marks `hw = true` upon completion.
  slotInv_write_obj : ∀ {P mem hw p s j op},
    P (ops.writeVal s) → SlotInv P mem hw → ops.nextWriteAct p s = some ⟨j, op⟩ →
    let res := slotObj.spec (mem j) op
    SlotInv P (Function.update mem j res.1) (hw || ops.writeDone (ops.stepWriteObj p s j res.2))
  -- Shared-object read step preserves `SlotInv P mem true` and guarantees `P v` if it finishes.
  slotInv_read_obj : ∀ {P mem p s j op},
    SlotInv P mem true → ops.nextReadAct p s = some ⟨j, op⟩ →
    let res := slotObj.spec (mem j) op
    SlotInv P (Function.update mem j res.1) true ∧
      (∀ v, ops.readOut (ops.stepReadObj p s j res.2) = some v → P v)
  -- Local read step guarantees `P v` if it finishes from an undecided state under `SlotInv P mem true`.
  slotInv_read_local : ∀ {P mem p s},
    SlotInv P mem true → ops.readOut s = none → ∀ v, ops.readOut (ops.stepReadLocal p s) = some v → P v
  -- Any writer running solo from `SlotInv P mem hw` eventually completes (`writeDone = true`).
  write_solo_term : ∀ (P : Val → Prop) (p : Fin n) (s : ops.WState) (mem : Fin d → slotObj.Dom)
    (hw : Bool), P (ops.writeVal s) → SlotInv P mem hw →
    ∃ t : ℕ, ops.writeDone ((ops.writeStep p)^[t] (s, mem)).1 = true
  -- Any reader running solo from `SlotInv P mem true` eventually returns a value (`readOut = some _`).
  read_solo_term : ∀ (P : Val → Prop) (p : Fin n) (s : ops.RState) (mem : Fin d → slotObj.Dom),
    SlotInv P mem true → ∃ t : ℕ, (ops.readOut ((ops.readStep p)^[t] (s, mem)).1).isSome

/-- Shared-object layout for round lifting (`Lemma 5.2`): `c * k` objects for `k` binary
consensus rounds and `2 * d * (k - 1)` objects for designated value slots in rounds `0 .. k - 2`. -/
def liftObjSpec (k c d : ℕ) (binObj : Fin c → ObjSpec) (slotObj : ObjSpec) :
    Fin ((c + 2 * d) * k - 2 * d) → ObjSpec :=
  fun o =>
    if h : o.val < c * k then
      have hc : 0 < c := Nat.pos_of_ne_zero (fun hc0 => by subst hc0; simp at h)
      binObj ⟨o.val % c, Nat.mod_lt _ hc⟩
    else slotObj

/-- Object index of `binAlgo` coordinate `i` inside round `r`. -/
def liftBinIdx (k c d : ℕ) (r : Fin k) (i : Fin c) : Fin ((c + 2 * d) * k - 2 * d) :=
  ⟨r.val * c + i.val, by
    have hk : 1 ≤ k := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 r)
    have h1 : r.val * c + i.val < c * k := by nlinarith [r.isLt, i.isLt]
    have h2 : c * k ≤ (c + 2 * d) * k - 2 * d := by
      rw [show (c + 2 * d) * k = c * k + 2 * d * k by ring]
      have : 2 * d ≤ 2 * d * k := Nat.le_mul_of_pos_right _ hk
      omega
    omega⟩

/-- Object index of designated-slot coordinate `j` for `(round r, bit b)`. -/
def liftSlotIdx (k c d : ℕ) (r : Fin (k - 1)) (b : Bool) (j : Fin d) :
    Fin ((c + 2 * d) * k - 2 * d) :=
  ⟨c * k + ((r.val * 2 + if b then 1 else 0) * d + j.val), by
    have hk : 1 ≤ k := by have := r.isLt; omega
    have h1 : (r.val * 2 + if b then 1 else 0) * d + j.val < 2 * d * (k - 1) := by
      have hb : (if b then 1 else 0) ≤ 1 := by split_ifs <;> omega
      nlinarith [r.isLt, j.isLt]
    have h2 : (c + 2 * d) * k - 2 * d = c * k + 2 * d * (k - 1) := by
      cases k with
      | zero => omega
      | succ k' => simp [Nat.add_mul, Nat.mul_succ]; omega
    omega⟩

/-- Lifted object specification at a binary-consensus index coincides with `binObj i`. -/
lemma liftObjSpec_bin (k c d : ℕ) (binObj : Fin c → ObjSpec) (slotObj : ObjSpec)
    (r : Fin k) (i : Fin c) :
    liftObjSpec k c d binObj slotObj (liftBinIdx k c d r i) = binObj i := by
  have h : (liftBinIdx k c d r i).val < c * k := by dsimp [liftBinIdx]; nlinarith [r.isLt, i.isLt]
  simp only [liftObjSpec, h, ↓reduceDIte]
  congr 1; apply Fin.ext
  have hc : 0 < c := Fin.pos i
  dsimp [liftBinIdx]
  rw [Nat.add_comm (r.val * c) i.val, Nat.mul_comm r.val c, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt i.isLt]

/-- Lifted object specification at a designated-slot index coincides with `slotObj`. -/
lemma liftObjSpec_slot (k c d : ℕ) (binObj : Fin c → ObjSpec) (slotObj : ObjSpec)
    (r : Fin (k - 1)) (b : Bool) (j : Fin d) :
    liftObjSpec k c d binObj slotObj (liftSlotIdx k c d r b j) = slotObj := by
  have h : ¬ (liftSlotIdx k c d r b j).val < c * k := by dsimp [liftSlotIdx]; omega
  simp only [liftObjSpec, h, ↓reduceDIte]

/-- Binary-consensus indices and designated-slot indices are disjoint in `liftConsensusAlgo`. -/
lemma liftBinIdx_ne_slotIdx (k c d : ℕ) (r₁ : Fin k) (i : Fin c) (r₂ : Fin (k - 1))
    (b : Bool) (j : Fin d) :
    liftBinIdx k c d r₁ i ≠ liftSlotIdx k c d r₂ b j := by
  intro h
  have hv := congrArg Fin.val h
  have h1 : (liftBinIdx k c d r₁ i).val < c * k := by dsimp [liftBinIdx]; nlinarith [r₁.isLt, i.isLt]
  dsimp [liftSlotIdx] at hv; omega

/-- Binary-consensus index embedding `(r, i) ↦ liftBinIdx k c d r i` is injective. -/
lemma liftBinIdx_inj {k c d : ℕ} {r₁ r₂ : Fin k} {i₁ i₂ : Fin c}
    (h : liftBinIdx k c d r₁ i₁ = liftBinIdx k c d r₂ i₂) : r₁ = r₂ ∧ i₁ = i₂ := by
  have hv := congrArg Fin.val h; dsimp [liftBinIdx] at hv
  have hc : 0 < c := Fin.pos i₁
  have hmod : (i₁.val + c * r₁.val) % c = (i₂.val + c * r₂.val) % c := by
    rw [Nat.add_comm i₁.val, Nat.mul_comm c r₁.val, hv, Nat.add_comm (r₂.val * c),
      Nat.mul_comm r₂.val c]
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i₁.isLt,
    Nat.mod_eq_of_lt i₂.isLt] at hmod
  have hr : r₁.val = r₂.val := by nlinarith
  exact ⟨Fin.ext hr, Fin.ext hmod⟩

/-- Designated-slot index embedding `(r, b, j) ↦ liftSlotIdx k c d r b j` is injective. -/
lemma liftSlotIdx_inj {k c d : ℕ} {r₁ r₂ : Fin (k - 1)} {b₁ b₂ : Bool} {j₁ j₂ : Fin d}
    (h : liftSlotIdx k c d r₁ b₁ j₁ = liftSlotIdx k c d r₂ b₂ j₂) :
    r₁ = r₂ ∧ b₁ = b₂ ∧ j₁ = j₂ := by
  have hv := congrArg Fin.val h; dsimp [liftSlotIdx] at hv
  have hv' : (r₁.val * 2 + if b₁ then 1 else 0) * d + j₁.val =
      (r₂.val * 2 + if b₂ then 1 else 0) * d + j₂.val := by omega
  have hd : 0 < d := Fin.pos j₁
  have hjmod := congrArg (· % d) hv'
  rw [Nat.add_comm ((r₁.val * 2 + _) * d), Nat.mul_comm _ d, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt j₁.isLt, Nat.add_comm ((r₂.val * 2 + _) * d), Nat.mul_comm _ d,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j₂.isLt] at hjmod
  have hslot : r₁.val * 2 + (if b₁ then 1 else 0) = r₂.val * 2 + (if b₂ then 1 else 0) := by
    nlinarith
  have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp at hslot ⊢ <;> omega
  subst hb
  exact ⟨Fin.ext (by omega), rfl, Fin.ext hjmod⟩

private def castDom {A B : ObjSpec} (h : A = B) (v : A.Dom) : B.Dom :=
  cast (congrArg ObjSpec.Dom h) v

private def castOp {A B : ObjSpec} (h : A = B) (op : A.Op) : B.Op :=
  cast (congrArg ObjSpec.Op h) op

private def castResp {A B : ObjSpec} (h : A = B) (r : A.Resp) : B.Resp :=
  cast (congrArg ObjSpec.Resp h) r

private lemma obj_spec_cast {A B : ObjSpec} (h : B = A) (v : B.Dom) (op : A.Op) :
    castDom h (B.spec v (castOp h.symm op)).1 = (A.spec (castDom h v) op).1 ∧
    castResp h (B.spec v (castOp h.symm op)).2 = (A.spec (castDom h v) op).2 := by
  subst h; exact ⟨rfl, rfl⟩

/-- Local phases of the `Lemma 5.2` round-lifting protocol for `2 ≤ m` (`k = ⌈log₂ m⌉ ≥ 1`). -/
inductive LiftPhase (n m c d : ℕ) {binObj : Fin c → ObjSpec} {slotObj : ObjSpec}
    (binAlgo : DetAlgo n c binObj Bool Bool) (slotImpl : DesignatedSlotImpl n (Fin m) d slotObj) where
  | writeSlot (r : ℕ) (hr : r + 1 < Nat.clog 2 m) (val : Fin m) (ws : slotImpl.ops.WState)
  | runBin (r : ℕ) (hr : r < Nat.clog 2 m) (val : Fin m) (bs : binAlgo.State)
  | readSlot (r : ℕ) (hr : r + 1 < Nat.clog 2 m) (bit : Bool) (rs : slotImpl.ops.RState)
  | done (out : Fin m)

private def liftEnterRound {n m c d : ℕ} {binObj : Fin c → ObjSpec} {slotObj : ObjSpec}
    (binAlgo : DetAlgo n c binObj Bool Bool) (slotImpl : DesignatedSlotImpl n (Fin m) d slotObj)
    (p : Fin n) (r : ℕ) (hr : r < Nat.clog 2 m) (val : Fin m) :
    LiftPhase n m c d binAlgo slotImpl :=
  if hr1 : r + 1 < Nat.clog 2 m then
    .writeSlot r hr1 val (slotImpl.ops.initWrite p val)
  else
    .runBin r hr val (binAlgo.initState p (natBit val.val r))

private def liftAfterBin {n m c d : ℕ} {binObj : Fin c → ObjSpec} {slotObj : ObjSpec}
    (binAlgo : DetAlgo n c binObj Bool Bool) (slotImpl : DesignatedSlotImpl n (Fin m) d slotObj)
    (p : Fin n) (r : ℕ) (_hr : r < Nat.clog 2 m) (val : Fin m) (bit : Bool) :
    LiftPhase n m c d binAlgo slotImpl :=
  if hr1 : r + 1 < Nat.clog 2 m then
    if bit == natBit val.val r then
      liftEnterRound binAlgo slotImpl p (r + 1) hr1 val
    else
      .readSlot r hr1 bit (slotImpl.ops.initRead p)
  else
    let cand : ℕ :=
      if bit == natBit val.val r then val.val
      else if bit then val.val + 2 ^ r else val.val - 2 ^ r
    if hc : cand < m then .done ⟨cand, hc⟩ else .done val

private def liftBinStepNext {n m c d : ℕ} {binObj : Fin c → ObjSpec} {slotObj : ObjSpec}
    (binAlgo : DetAlgo n c binObj Bool Bool) (slotImpl : DesignatedSlotImpl n (Fin m) d slotObj)
    (p : Fin n) (r : ℕ) (hr : r < Nat.clog 2 m) (val : Fin m) (bs' : binAlgo.State) :
    LiftPhase n m c d binAlgo slotImpl :=
  match binAlgo.decided bs' with
  | some bit => liftAfterBin binAlgo slotImpl p r hr val bit
  | none => .runBin r hr val bs'

/-- Lifted `m`-valued obstruction-free consensus algorithm (`Lemma 5.2`) for `2 ≤ m`. -/
def liftConsensusAlgo (n m c d : ℕ) (hm : 2 ≤ m) {binObj : Fin c → ObjSpec} {slotObj : ObjSpec}
    (binAlgo : DetAlgo n c binObj Bool Bool) (slotImpl : DesignatedSlotImpl n (Fin m) d slotObj) :
    DetAlgo n ((c + 2 * d) * Nat.clog 2 m - 2 * d)
      (liftObjSpec (Nat.clog 2 m) c d binObj slotObj) (Fin m) (Fin m) where
  State := LiftPhase n m c d binAlgo slotImpl
  initState := fun p inp =>
    have hk : 0 < Nat.clog 2 m := by
      by_contra h0
      have hz : Nat.clog 2 m = 0 := by omega
      have hle := Nat.le_pow_clog (by decide : 1 < 2) m
      rw [hz, pow_zero] at hle; omega
    liftEnterRound binAlgo slotImpl p 0 hk inp
  decided := fun | .done out => some out | _ => none
  nextAct := fun p s =>
    let k := Nat.clog 2 m
    match s with
    | .writeSlot r hr val ws =>
      if slotImpl.ops.writeDone ws then none
      else match slotImpl.ops.nextWriteAct p ws with
      | none => none
      | some ⟨j, op⟩ =>
        some ⟨liftSlotIdx k c d ⟨r, Nat.lt_sub_of_add_lt hr⟩ (natBit val.val r) j,
          castOp (liftObjSpec_slot k c d binObj slotObj ⟨r, Nat.lt_sub_of_add_lt hr⟩
            (natBit val.val r) j).symm op⟩
    | .runBin r hr _ bs =>
      match binAlgo.decided bs with
      | some _ => none
      | none => match binAlgo.nextAct p bs with
        | none => none
        | some ⟨i, op⟩ =>
          some ⟨liftBinIdx k c d ⟨r, hr⟩ i,
            castOp (liftObjSpec_bin k c d binObj slotObj ⟨r, hr⟩ i).symm op⟩
    | .readSlot r hr bit rs =>
      match slotImpl.ops.readOut rs with
      | some _ => none
      | none => match slotImpl.ops.nextReadAct p rs with
        | none => none
        | some ⟨j, op⟩ =>
          some ⟨liftSlotIdx k c d ⟨r, Nat.lt_sub_of_add_lt hr⟩ bit j,
            castOp (liftObjSpec_slot k c d binObj slotObj ⟨r, Nat.lt_sub_of_add_lt hr⟩ bit j).symm op⟩
    | .done _ => none
  stepLocal := fun p s =>
    match s with
    | .writeSlot r hr val ws =>
      if slotImpl.ops.writeDone ws then
        .runBin r (Nat.lt_of_succ_lt hr) val (binAlgo.initState p (natBit val.val r))
      else
        let ws' := slotImpl.ops.stepWriteLocal p ws
        if slotImpl.ops.writeDone ws' then
          .runBin r (Nat.lt_of_succ_lt hr) val (binAlgo.initState p (natBit val.val r))
        else .writeSlot r hr val ws'
    | .runBin r hr val bs =>
      match binAlgo.decided bs with
      | some bit => liftAfterBin binAlgo slotImpl p r hr val bit
      | none => liftBinStepNext binAlgo slotImpl p r hr val (binAlgo.stepLocal p bs)
    | .readSlot r hr bit rs =>
      match slotImpl.ops.readOut rs with
      | some v => liftEnterRound binAlgo slotImpl p (r + 1) hr v
      | none =>
        let rs' := slotImpl.ops.stepReadLocal p rs
        match slotImpl.ops.readOut rs' with
        | some v => liftEnterRound binAlgo slotImpl p (r + 1) hr v
        | none => .readSlot r hr bit rs'
    | .done out => .done out
  stepObj := fun p s o resp =>
    let k := Nat.clog 2 m
    match s with
    | .writeSlot r hr val ws =>
      match slotImpl.ops.nextWriteAct p ws with
      | some ⟨j, _⟩ =>
        if h : o = liftSlotIdx k c d ⟨r, Nat.lt_sub_of_add_lt hr⟩ (natBit val.val r) j then
          let ws' := slotImpl.ops.stepWriteObj p ws j
            (castResp (h ▸ liftObjSpec_slot k c d binObj slotObj ⟨r, Nat.lt_sub_of_add_lt hr⟩
              (natBit val.val r) j) resp)
          if slotImpl.ops.writeDone ws' then
            .runBin r (Nat.lt_of_succ_lt hr) val (binAlgo.initState p (natBit val.val r))
          else .writeSlot r hr val ws'
        else .writeSlot r hr val ws
      | none => .writeSlot r hr val ws
    | .runBin r hr val bs =>
      match binAlgo.nextAct p bs with
      | some ⟨i, _⟩ =>
        if h : o = liftBinIdx k c d ⟨r, hr⟩ i then
          let bs' := binAlgo.stepObj p bs i
            (castResp (h ▸ liftObjSpec_bin k c d binObj slotObj ⟨r, hr⟩ i) resp)
          liftBinStepNext binAlgo slotImpl p r hr val bs'
        else .runBin r hr val bs
      | none => .runBin r hr val bs
    | .readSlot r hr bit rs =>
      match slotImpl.ops.nextReadAct p rs with
      | some ⟨j, _⟩ =>
        if h : o = liftSlotIdx k c d ⟨r, Nat.lt_sub_of_add_lt hr⟩ bit j then
          let rs' := slotImpl.ops.stepReadObj p rs j
            (castResp (h ▸ liftObjSpec_slot k c d binObj slotObj ⟨r, Nat.lt_sub_of_add_lt hr⟩ bit j) resp)
          match slotImpl.ops.readOut rs' with
          | some v => liftEnterRound binAlgo slotImpl p (r + 1) hr v
          | none => .readSlot r hr bit rs'
        else .readSlot r hr bit rs
      | none => .readSlot r hr bit rs
    | .done out => .done out
  stepLocal_decided_mono := fun _ s _ hv => by
    cases s <;> (simp at hv ⊢; try exact hv)
  stepObj_decided_mono := fun _ s _ _ _ hv => by
    cases s <;> (simp at hv ⊢; try exact hv)

private def liftBinMem {n m c d : ℕ} {hm : 2 ≤ m} {binObj : Fin c → ObjSpec} {slotObj : ObjSpec}
    {binAlgo : DetAlgo n c binObj Bool Bool} {slotImpl : DesignatedSlotImpl n (Fin m) d slotObj}
    (C : DetConfig (liftConsensusAlgo n m c d hm binAlgo slotImpl))
    (r : Fin (Nat.clog 2 m)) (i : Fin c) : (binObj i).Dom :=
  castDom (liftObjSpec_bin (Nat.clog 2 m) c d binObj slotObj r i)
    (C.objVal (liftBinIdx (Nat.clog 2 m) c d r i))

private def liftSlotMem {n m c d : ℕ} {hm : 2 ≤ m} {binObj : Fin c → ObjSpec} {slotObj : ObjSpec}
    {binAlgo : DetAlgo n c binObj Bool Bool} {slotImpl : DesignatedSlotImpl n (Fin m) d slotObj}
    (C : DetConfig (liftConsensusAlgo n m c d hm binAlgo slotImpl))
    (r : Fin (Nat.clog 2 m - 1)) (b : Bool) (j : Fin d) : slotObj.Dom :=
  castDom (liftObjSpec_slot (Nat.clog 2 m) c d binObj slotObj r b j)
    (C.objVal (liftSlotIdx (Nat.clog 2 m) c d r b j))

private lemma liftBinMem_update_bin {n m c d : ℕ} {hm : 2 ≤ m} {binObj : Fin c → ObjSpec}
    {slotObj : ObjSpec} {binAlgo : DetAlgo n c binObj Bool Bool}
    {slotImpl : DesignatedSlotImpl n (Fin m) d slotObj}
    (C : DetConfig (liftConsensusAlgo n m c d hm binAlgo slotImpl))
    (ps : Fin n → LiftPhase n m c d binAlgo slotImpl)
    (r₀ : Fin (Nat.clog 2 m)) (i₀ : Fin c)
    (v : (liftObjSpec (Nat.clog 2 m) c d binObj slotObj (liftBinIdx (Nat.clog 2 m) c d r₀ i₀)).Dom) :
    let C' : DetConfig (liftConsensusAlgo n m c d hm binAlgo slotImpl) :=
      { procState := ps
        objVal := Function.update C.objVal (liftBinIdx (Nat.clog 2 m) c d r₀ i₀) v }
    (liftBinMem C' r₀ i₀ =
      castDom (liftObjSpec_bin (Nat.clog 2 m) c d binObj slotObj r₀ i₀) v) ∧
    (∀ r i, r ≠ r₀ → liftBinMem C' r i = liftBinMem C r i) ∧
    (∀ i, i ≠ i₀ → liftBinMem C' r₀ i = liftBinMem C r₀ i) ∧
    (∀ r b, liftSlotMem C' r b = liftSlotMem C r b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [liftBinMem]
  · intro r i hne
    have hidx : liftBinIdx (Nat.clog 2 m) c d r i ≠ liftBinIdx (Nat.clog 2 m) c d r₀ i₀ :=
      fun h => hne (liftBinIdx_inj h).1
    simp [liftBinMem, Function.update_of_ne hidx]
  · intro i hne
    have hidx : liftBinIdx (Nat.clog 2 m) c d r₀ i ≠ liftBinIdx (Nat.clog 2 m) c d r₀ i₀ :=
      fun h => hne (liftBinIdx_inj h).2
    simp [liftBinMem, Function.update_of_ne hidx]
  · intro r b; funext j
    have hidx : liftSlotIdx (Nat.clog 2 m) c d r b j ≠ liftBinIdx (Nat.clog 2 m) c d r₀ i₀ :=
      (liftBinIdx_ne_slotIdx (Nat.clog 2 m) c d r₀ i₀ r b j).symm
    simp [liftSlotMem, Function.update_of_ne hidx]

private lemma liftSlotMem_update_slot {n m c d : ℕ} {hm : 2 ≤ m} {binObj : Fin c → ObjSpec}
    {slotObj : ObjSpec} {binAlgo : DetAlgo n c binObj Bool Bool}
    {slotImpl : DesignatedSlotImpl n (Fin m) d slotObj}
    (C : DetConfig (liftConsensusAlgo n m c d hm binAlgo slotImpl))
    (ps : Fin n → LiftPhase n m c d binAlgo slotImpl)
    (r₀ : Fin (Nat.clog 2 m - 1)) (b₀ : Bool) (j₀ : Fin d)
    (v : (liftObjSpec (Nat.clog 2 m) c d binObj slotObj (liftSlotIdx (Nat.clog 2 m) c d r₀ b₀ j₀)).Dom) :
    let C' : DetConfig (liftConsensusAlgo n m c d hm binAlgo slotImpl) :=
      { procState := ps
        objVal := Function.update C.objVal (liftSlotIdx (Nat.clog 2 m) c d r₀ b₀ j₀) v }
    (liftSlotMem C' r₀ b₀ =
      Function.update (liftSlotMem C r₀ b₀) j₀
        (castDom (liftObjSpec_slot (Nat.clog 2 m) c d binObj slotObj r₀ b₀ j₀) v)) ∧
    (∀ r b, (r ≠ r₀ ∨ b ≠ b₀) → liftSlotMem C' r b = liftSlotMem C r b) ∧
    (∀ r i, liftBinMem C' r i = liftBinMem C r i) := by
  refine ⟨?_, ?_, ?_⟩
  · funext j
    by_cases hj : j = j₀
    · subst hj; simp [liftSlotMem]
    · have hidx : liftSlotIdx (Nat.clog 2 m) c d r₀ b₀ j ≠
          liftSlotIdx (Nat.clog 2 m) c d r₀ b₀ j₀ :=
        fun h => hj (liftSlotIdx_inj h).2.2
      simp [liftSlotMem, Function.update_of_ne hidx, Function.update_of_ne hj]
  · intro r b hne; funext j
    have hidx : liftSlotIdx (Nat.clog 2 m) c d r b j ≠ liftSlotIdx (Nat.clog 2 m) c d r₀ b₀ j₀ := by
      intro h
      have hinj := liftSlotIdx_inj h
      rcases hne with hr | hb
      · exact hr hinj.1
      · exact hb hinj.2.1
    simp [liftSlotMem, Function.update_of_ne hidx]
  · intro r i
    have hidx : liftBinIdx (Nat.clog 2 m) c d r i ≠ liftSlotIdx (Nat.clog 2 m) c d r₀ b₀ j₀ :=
      liftBinIdx_ne_slotIdx (Nat.clog 2 m) c d r i r₀ b₀ j₀
    simp [liftBinMem, Function.update_of_ne hidx]

private lemma binAlgo_initState_decided_none_of_ne {n c : ℕ} {binObj : Fin c → ObjSpec}
    {binAlgo : DetAlgo n c binObj Bool Bool} (hA : binAlgo.SolvesOFBinaryConsensus)
    {u p : Fin n} (hne : u ≠ p) (b : Bool) :
    binAlgo.decided (binAlgo.initState p b) = none := by
  by_cases hnone : binAlgo.decided (binAlgo.initState p b) = none
  · exact hnone
  · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hnone
    have hv_eq : v = b :=
      (hA.validity (fun _ => b) [] p v hv).choose_spec.symm
    let inp' : Fin n → Bool := fun x => if x = p then b else !b
    obtain ⟨t, ht⟩ := hA.obstructionFree (binAlgo.initConfig inp') ⟨inp', [], rfl⟩ u
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ht
    let C₁ := binAlgo.exec (binAlgo.initConfig (fun _ => !b)) (List.replicate t u)
    let C₂ := binAlgo.exec (binAlgo.initConfig inp') (List.replicate t u)
    have hnot : p ∉ List.replicate t u := fun h => hne (List.mem_replicate.mp h).2.symm
    have hind := binAlgo.exec_indist_all_obj (P := fun q => q ≠ p)
      (binAlgo.initConfig (fun _ => !b)) (binAlgo.initConfig inp') (List.replicate t u)
      (fun q hq => by simp [DetAlgo.initConfig, inp', hq]) rfl
      (fun q hq => by rw [(List.mem_replicate.mp hq).2]; exact hne)
    have hw1 : binAlgo.decided (C₁.procState u) = some w := by
      dsimp [C₁]; rw [hind.1 u hne]; exact hw
    have hw_eq : w = !b :=
      (hA.validity (fun _ => !b) (List.replicate t u) u w hw1).choose_spec.symm
    have hp2 : C₂.procState p = binAlgo.initState p b := by
      dsimp [C₂]; rw [binAlgo.exec_procState_of_not_mem _ _ hnot]; simp [DetAlgo.initConfig, inp']
    have hpdec : binAlgo.decided (C₂.procState p) = some v := by rw [hp2]; exact hv
    have hag := hA.agreement C₂ ⟨inp', List.replicate t u, rfl⟩ p u v w hpdec hw
    cases b <;> simp_all

private lemma binAlgo_exec_update_unentered {n c : ℕ} {binObj : Fin c → ObjSpec}
    (binAlgo : DetAlgo n c binObj Bool Bool) (inp : Fin n → Bool) (β : List (Fin n))
    (p : Fin n) (b : Bool) (hnot : p ∉ β) :
    let inp' := Function.update inp p b
    let C := binAlgo.exec (binAlgo.initConfig inp) β
    let C' := binAlgo.exec (binAlgo.initConfig inp') β
    (∀ q, p ≠ q → C'.procState q = C.procState q) ∧
    C'.objVal = C.objVal ∧
    C'.procState p = binAlgo.initState p b := by
  dsimp only
  have hind := binAlgo.exec_indist_all_obj (P := fun q => q ≠ p)
    (binAlgo.initConfig (Function.update inp p b)) (binAlgo.initConfig inp) β
    (fun q hq => by simp [DetAlgo.initConfig, Function.update_of_ne hq]) rfl
    (fun q hq hqp => hnot (hqp ▸ hq))
  refine ⟨fun q hpq => hind.1 q hpq.symm, hind.2, ?_⟩
  rw [binAlgo.exec_procState_of_not_mem _ _ hnot]
  simp [DetAlgo.initConfig]

private def ValidRoundVal {n m c : ℕ} {binObj : Fin c → ObjSpec}
    (binAlgo : DetAlgo n c binObj Bool Bool) (inp : Fin n → Fin m)
    (binCfg : Fin (Nat.clog 2 m) → DetConfig binAlgo) (r : ℕ) (val : Fin m) : Prop :=
  (∃ q₀, inp q₀ = val) ∧
  ∀ j (hj : j < Nat.clog 2 m), j < r →
    (∃ p_j, binAlgo.decided ((binCfg ⟨j, hj⟩).procState p_j) = some (natBit val.val j)) ∧
    (∀ p_j b_j, binAlgo.decided ((binCfg ⟨j, hj⟩).procState p_j) = some b_j → natBit val.val j = b_j)

private lemma validRoundVal_le {n m c : ℕ} {binObj : Fin c → ObjSpec}
    {binAlgo : DetAlgo n c binObj Bool Bool} {inp : Fin n → Fin m}
    {binCfg : Fin (Nat.clog 2 m) → DetConfig binAlgo} {r₁ r₂ : ℕ} {val : Fin m}
    (hle : r₁ ≤ r₂) (hv : ValidRoundVal binAlgo inp binCfg r₂ val) :
    ValidRoundVal binAlgo inp binCfg r₁ val :=
  ⟨hv.1, fun j hj hj1 => hv.2 j hj (lt_of_lt_of_le hj1 hle)⟩

private lemma validRoundVal_succ {n m c : ℕ} {binObj : Fin c → ObjSpec}
    {binAlgo : DetAlgo n c binObj Bool Bool} (hA : binAlgo.SolvesOFBinaryConsensus)
    {inp : Fin n → Fin m} {binCfg : Fin (Nat.clog 2 m) → DetConfig binAlgo}
    (hreach : ∀ j, binAlgo.Reachable (binCfg j))
    {r : ℕ} (hr : r < Nat.clog 2 m) {val : Fin m}
    (hv : ValidRoundVal binAlgo inp binCfg r val)
    {p_r : Fin n} (hdec : binAlgo.decided ((binCfg ⟨r, hr⟩).procState p_r) = some (natBit val.val r)) :
    ValidRoundVal binAlgo inp binCfg (r + 1) val := by
  refine ⟨hv.1, fun j hj hjr => ?_⟩
  by_cases hjlt : j < r
  · exact hv.2 j hj hjlt
  · have hjeq : j = r := by omega
    subst hjeq
    refine ⟨⟨p_r, hdec⟩, fun p' b' hp' => ?_⟩
    exact hA.agreement _ (hreach ⟨j, hr⟩) p_r p' _ b' hdec hp'

private lemma validRoundVal_step_other {n m c : ℕ} {binObj : Fin c → ObjSpec}
    {binAlgo : DetAlgo n c binObj Bool Bool} (hA : binAlgo.SolvesOFBinaryConsensus)
    (inp : Fin n → Fin m) (binCfg : Fin (Nat.clog 2 m) → DetConfig binAlgo)
    (hreach : ∀ j, binAlgo.Reachable (binCfg j))
    (j₀ : Fin (Nat.clog 2 m)) (q₀ : Fin n) {r : ℕ} {val : Fin m}
    (hv : ValidRoundVal binAlgo inp binCfg r val) :
    ValidRoundVal binAlgo inp (Function.update binCfg j₀ (binAlgo.step (binCfg j₀) q₀)) r val := by
  refine ⟨hv.1, fun j hj hjr => ?_⟩
  rcases hv.2 j hj hjr with ⟨⟨p_j, hpj⟩, huniq⟩
  by_cases hjj : (⟨j, hj⟩ : Fin (Nat.clog 2 m)) = j₀
  · rw [hjj, Function.update_self]
    have hpj' : binAlgo.decided ((binCfg j₀).procState p_j) = some (natBit val.val j) := by
      rw [← hjj]; exact hpj
    refine ⟨⟨p_j, binAlgo.step_decided_mono (binCfg j₀) q₀ hpj'⟩, fun p' b' hp' => ?_⟩
    exact hA.agreement _ (det_reachable_step (hreach j₀) q₀) p_j p' _ b'
      (binAlgo.step_decided_mono (binCfg j₀) q₀ hpj') hp'
  · rw [Function.update_of_ne hjj]; exact ⟨⟨p_j, hpj⟩, huniq⟩

private lemma validRoundVal_step_unentered {n m c : ℕ} {binObj : Fin c → ObjSpec}
    {binAlgo : DetAlgo n c binObj Bool Bool} (hA : binAlgo.SolvesOFBinaryConsensus)
    (inp : Fin n → Fin m) (binCfg : Fin (Nat.clog 2 m) → DetConfig binAlgo)
    (j₀ : Fin (Nat.clog 2 m)) (inp' : Fin n → Bool) (β' : List (Fin n)) (p' : Fin n)
    (hno : ∀ q, p' ≠ q → (binAlgo.exec (binAlgo.initConfig inp') β').procState q = (binCfg j₀).procState q)
    (hnone : binAlgo.decided ((binCfg j₀).procState p') = none)
    {r : ℕ} {val : Fin m} (hv : ValidRoundVal binAlgo inp binCfg r val) :
    ValidRoundVal binAlgo inp
      (Function.update binCfg j₀ (binAlgo.exec (binAlgo.initConfig inp') β')) r val := by
  refine ⟨hv.1, fun j hj hjr => ?_⟩
  rcases hv.2 j hj hjr with ⟨⟨p_j, hpj⟩, _⟩
  by_cases hjj : (⟨j, hj⟩ : Fin (Nat.clog 2 m)) = j₀
  · rw [hjj, Function.update_self]
    have hpj' : binAlgo.decided ((binCfg j₀).procState p_j) = some (natBit val.val j) := by
      rw [← hjj]; exact hpj
    have hpne : p' ≠ p_j := fun h => by
      have hpj'' : binAlgo.decided ((binCfg j₀).procState p') = some (natBit val.val j) := by
        rw [h]; exact hpj'
      rw [hpj''] at hnone; cases hnone
    have heq : (binAlgo.exec (binAlgo.initConfig inp') β').procState p_j = (binCfg j₀).procState p_j :=
      hno p_j hpne
    refine ⟨⟨p_j, by rw [heq]; exact hpj'⟩, fun q b hq => ?_⟩
    exact hA.agreement _ ⟨inp', β', rfl⟩ p_j q _ b (by rw [heq]; exact hpj') hq
  · rw [Function.update_of_ne hjj]; exact ⟨⟨p_j, hpj⟩, fun p_j' b' hp' => (hv.2 j hj hjr).2 p_j' b' hp'⟩

private lemma validRoundVal_update_ge {n m c : ℕ} {binObj : Fin c → ObjSpec}
    {binAlgo : DetAlgo n c binObj Bool Bool}
    (inp : Fin n → Fin m) (binCfg : Fin (Nat.clog 2 m) → DetConfig binAlgo)
    (j₀ : Fin (Nat.clog 2 m)) (cfg' : DetConfig binAlgo)
    {r : ℕ} (hle : r ≤ j₀.val) {val : Fin m} (hv : ValidRoundVal binAlgo inp binCfg r val) :
    ValidRoundVal binAlgo inp (Function.update binCfg j₀ cfg') r val := by
  refine ⟨hv.1, fun j hj hjr => ?_⟩
  have hne : (⟨j, hj⟩ : Fin (Nat.clog 2 m)) ≠ j₀ := fun h => by
    have : j = j₀.val := congrArg Fin.val h
    omega
  rw [Function.update_of_ne hne]
  exact hv.2 j hj hjr

private structure LiftInv {n m c d : ℕ} {hm : 2 ≤ m} {binObj : Fin c → ObjSpec}
    {slotObj : ObjSpec} {binAlgo : DetAlgo n c binObj Bool Bool}
    {slotImpl : DesignatedSlotImpl n (Fin m) d slotObj}
    (inp : Fin n → Fin m) (C : DetConfig (liftConsensusAlgo n m c d hm binAlgo slotImpl)) where
  binCfg : Fin (Nat.clog 2 m) → DetConfig binAlgo
  binInp : Fin (Nat.clog 2 m) → (Fin n → Bool)
  binSched : Fin (Nat.clog 2 m) → List (Fin n)
  witness : Fin (Nat.clog 2 m) → Fin n → Option (Fin m)
  slotHW : Fin (Nat.clog 2 m - 1) → Bool → Bool
  bin_exec : ∀ r, binCfg r = binAlgo.exec (binAlgo.initConfig (binInp r)) (binSched r)
  bin_obj : ∀ r i, liftBinMem C r i = (binCfg r).objVal i
  unentered : ∀ r q, witness r q = none → q ∉ binSched r ∧
    (binCfg r).procState q = binAlgo.initState q (binInp r q)
  witness_input : ∀ r q val, witness r q = some val → binInp r q = natBit val.val r.val
  inp_source : ∀ r q, (∃ u, witness r u ≠ none) →
    ∃ u val_u, witness r u = some val_u ∧ binInp r q = natBit val_u.val r.val
  witness_valid : ∀ r q val, witness r q = some val → ValidRoundVal binAlgo inp binCfg r.val val
  round_witness : ∀ r₁ r₂ : Fin (Nat.clog 2 m), r₁.val < r₂.val →
    (∃ u, witness r₂ u ≠ none) → ∃ u, witness r₁ u ≠ none
  slot_inv : ∀ r b, slotImpl.SlotInv
    (fun val => ValidRoundVal binAlgo inp binCfg r.val val ∧ natBit val.val r.val = b)
    (liftSlotMem C r b) (slotHW r b)
  slot_unwritten : ∀ (r' : Fin (Nat.clog 2 m - 1)) b (r₁ : Fin (Nat.clog 2 m)),
    r₁.val < r'.val → (∀ u, witness r₁ u = none) →
    liftSlotMem C r' b = (fun _ => slotObj.init) ∧ slotHW r' b = false
  hw_of_witness : ∀ (r : Fin (Nat.clog 2 m)) (hr1 : r.val + 1 < Nat.clog 2 m) q val,
    witness r q = some val → slotHW ⟨r.val, Nat.lt_sub_of_add_lt hr1⟩ (natBit val.val r.val) = true
  proc_inv : ∀ p : Fin n,
    match C.procState p with
    | .writeSlot r hr val ws =>
      ValidRoundVal binAlgo inp binCfg r val ∧ slotImpl.ops.writeVal ws = val ∧
      slotImpl.ops.writeDone ws = false ∧
      witness ⟨r, Nat.lt_of_succ_lt hr⟩ p = none ∧
      (∀ r₁ : Fin (Nat.clog 2 m), r₁.val < r → ∃ u, witness r₁ u ≠ none) ∧
      (∀ r' : Fin (Nat.clog 2 m), r < r'.val → witness r' p = none)
    | .runBin r hr val bs =>
      ValidRoundVal binAlgo inp binCfg r val ∧ witness ⟨r, hr⟩ p = some val ∧
      bs = (binCfg ⟨r, hr⟩).procState p ∧
      (∀ r₁ : Fin (Nat.clog 2 m), r₁.val < r → ∃ u, witness r₁ u ≠ none) ∧
      (∀ r' : Fin (Nat.clog 2 m), r < r'.val → witness r' p = none)
    | .readSlot r hr bit rs =>
      (∃ p_b, binAlgo.decided ((binCfg ⟨r, Nat.lt_of_succ_lt hr⟩).procState p_b) = some bit) ∧
      (∃ u, witness ⟨r, Nat.lt_of_succ_lt hr⟩ u ≠ none) ∧
      (∀ r₁ : Fin (Nat.clog 2 m), r₁.val ≤ r → ∃ u, witness r₁ u ≠ none) ∧
      slotImpl.ops.readOut rs = none ∧
      (∀ r' : Fin (Nat.clog 2 m), r < r'.val → witness r' p = none)
    | .done out =>
      ValidRoundVal binAlgo inp binCfg (Nat.clog 2 m) out ∧
      (∀ r₁ : Fin (Nat.clog 2 m), ∃ u, witness r₁ u ≠ none)

private lemma liftInv_bin_reach {n m c d : ℕ} {hm : 2 ≤ m} {binObj : Fin c → ObjSpec}
    {slotObj : ObjSpec} {binAlgo : DetAlgo n c binObj Bool Bool}
    {slotImpl : DesignatedSlotImpl n (Fin m) d slotObj}
    {inp : Fin n → Fin m} {C : DetConfig (liftConsensusAlgo n m c d hm binAlgo slotImpl)}
    (hI : LiftInv inp C) (r : Fin (Nat.clog 2 m)) : binAlgo.Reachable (hI.binCfg r) :=
  ⟨hI.binInp r, hI.binSched r, (hI.bin_exec r).symm⟩

private lemma liftInv_slot_hw_of_decided {n m c d : ℕ} {hm : 2 ≤ m} {binObj : Fin c → ObjSpec}
    {slotObj : ObjSpec} {binAlgo : DetAlgo n c binObj Bool Bool}
    {slotImpl : DesignatedSlotImpl n (Fin m) d slotObj} (hA : binAlgo.SolvesOFBinaryConsensus)
    {inp : Fin n → Fin m} {C : DetConfig (liftConsensusAlgo n m c d hm binAlgo slotImpl)}
    (hI : LiftInv inp C) (r : ℕ) (hr1 : r + 1 < Nat.clog 2 m) {bit : Bool}
    (hdec : ∃ p_b, binAlgo.decided ((hI.binCfg ⟨r, Nat.lt_of_succ_lt hr1⟩).procState p_b) = some bit)
    (hwit : ∃ u, hI.witness ⟨r, Nat.lt_of_succ_lt hr1⟩ u ≠ none) :
    hI.slotHW ⟨r, Nat.lt_sub_of_add_lt hr1⟩ bit = true := by
  rcases hdec with ⟨p_b, hp_b⟩
  rw [hI.bin_exec ⟨r, Nat.lt_of_succ_lt hr1⟩] at hp_b
  obtain ⟨q, hq⟩ := hA.validity (hI.binInp ⟨r, Nat.lt_of_succ_lt hr1⟩)
    (hI.binSched ⟨r, Nat.lt_of_succ_lt hr1⟩) p_b bit hp_b
  rcases hI.inp_source ⟨r, Nat.lt_of_succ_lt hr1⟩ q hwit with ⟨u, val_u, hu, hbit⟩
  have heq : natBit val_u.val r = bit := hbit.symm.trans hq
  rw [← heq]
  exact hI.hw_of_witness ⟨r, Nat.lt_of_succ_lt hr1⟩ hr1 u val_u hu

private lemma liftInv_witness_val_of_decided {n m c d : ℕ} {hm : 2 ≤ m} {binObj : Fin c → ObjSpec}
    {slotObj : ObjSpec} {binAlgo : DetAlgo n c binObj Bool Bool}
    {slotImpl : DesignatedSlotImpl n (Fin m) d slotObj} (hA : binAlgo.SolvesOFBinaryConsensus)
    {inp : Fin n → Fin m} {C : DetConfig (liftConsensusAlgo n m c d hm binAlgo slotImpl)}
    (hI : LiftInv inp C) (r : Fin (Nat.clog 2 m)) {bit : Bool}
    (hdec : ∃ p_b, binAlgo.decided ((hI.binCfg r).procState p_b) = some bit)
    (hwit : ∃ u, hI.witness r u ≠ none) :
    ∃ u val_u, hI.witness r u = some val_u ∧ natBit val_u.val r.val = bit := by
  rcases hdec with ⟨p_b, hp_b⟩
  rw [hI.bin_exec r] at hp_b
  obtain ⟨q, hq⟩ := hA.validity (hI.binInp r) (hI.binSched r) p_b bit hp_b
  rcases hI.inp_source r q hwit with ⟨u, val_u, hu, hbit⟩
  exact ⟨u, val_u, hu, hbit.symm.trans hq⟩

private lemma liftAfterBin_valid {n m c d : ℕ} {hm : 2 ≤ m} {binObj : Fin c → ObjSpec}
    {slotObj : ObjSpec} {binAlgo : DetAlgo n c binObj Bool Bool}
    {slotImpl : DesignatedSlotImpl n (Fin m) d slotObj} (hA : binAlgo.SolvesOFBinaryConsensus)
    {inp : Fin n → Fin m} {C : DetConfig (liftConsensusAlgo n m c d hm binAlgo slotImpl)}
    (hI : LiftInv inp C) (p : Fin n) {r : ℕ} (hr : r < Nat.clog 2 m)
    {val : Fin m} (hv : ValidRoundVal binAlgo inp hI.binCfg r val)
    (hwit : ∃ u, hI.witness ⟨r, hr⟩ u ≠ none)
    {bit : Bool} (hdec : binAlgo.decided ((hI.binCfg ⟨r, hr⟩).procState p) = some bit)
    (hnxt : ¬ r + 1 < Nat.clog 2 m) :
    ∃ out : Fin m,
      liftAfterBin binAlgo slotImpl p r hr val bit = .done out ∧
      ValidRoundVal binAlgo inp hI.binCfg (Nat.clog 2 m) out := by
  obtain ⟨u, val_u, hu, hbit⟩ :=
    liftInv_witness_val_of_decided hA hI ⟨r, hr⟩ ⟨p, hdec⟩ hwit
  have hvu : ValidRoundVal binAlgo inp hI.binCfg r val_u := hI.witness_valid ⟨r, hr⟩ u val_u hu
  have hk_eq : Nat.clog 2 m = r + 1 := by omega
  have hpow : m ≤ 2 ^ (r + 1) := by
    rw [← hk_eq]; exact Nat.le_pow_clog (by decide : 1 < 2) m
  have ha_lt : val.val < 2 ^ (r + 1) := lt_of_lt_of_le val.isLt hpow
  have hb_lt : val_u.val < 2 ^ (r + 1) := lt_of_lt_of_le val_u.isLt hpow
  have hpre : ∀ j < r, natBit val.val j = natBit val_u.val j := by
    intro j hj
    have hj_k : j < Nat.clog 2 m := by omega
    obtain ⟨⟨p_j, hp_j⟩, _⟩ := hv.2 j hj_k hj
    exact (hvu.2 j hj_k hj).2 p_j (natBit val.val j) hp_j ▸ rfl
  have hrec := natBit_reconstruct ha_lt hb_lt hpre hbit
  have hc_lt : (if bit == natBit val.val r then val.val
      else if bit then val.val + 2 ^ r else val.val - 2 ^ r) < m := by
    rw [hrec]; exact val_u.isLt
  have hfin : (⟨_, hc_lt⟩ : Fin m) = val_u := Fin.ext hrec
  have hv_succ : ValidRoundVal binAlgo inp hI.binCfg (Nat.clog 2 m) val_u := by
    rw [hk_eq]
    exact validRoundVal_succ hA (liftInv_bin_reach hI) hr hvu (by rw [hbit]; exact hdec)
  refine ⟨val_u, ?_, hv_succ⟩
  simp only [liftAfterBin, hnxt, ↓reduceDIte, hc_lt, hfin]

private lemma castDom_init {A B : ObjSpec} (h : A = B) : castDom h A.init = B.init := by
  subst h; rfl

private lemma liftInv_init {n m c d : ℕ} (hm : 2 ≤ m) {binObj : Fin c → ObjSpec}
    {slotObj : ObjSpec} (binAlgo : DetAlgo n c binObj Bool Bool)
    (slotImpl : DesignatedSlotImpl n (Fin m) d slotObj) (inp : Fin n → Fin m) :
    Nonempty (LiftInv inp ((liftConsensusAlgo n m c d hm binAlgo slotImpl).initConfig inp)) := by
  have hk : 0 < Nat.clog 2 m := by
    by_contra h0; have hz : Nat.clog 2 m = 0 := by omega
    have hle := Nat.le_pow_clog (by decide : 1 < 2) m; rw [hz, pow_zero] at hle; omega
  have hbo : ∀ r i, liftBinMem ((liftConsensusAlgo n m c d hm binAlgo slotImpl).initConfig inp) r i =
      (binAlgo.initConfig fun _ => false).objVal i := fun r i => by
    simp [liftBinMem, DetAlgo.initConfig]
    exact castDom_init (liftObjSpec_bin (Nat.clog 2 m) c d binObj slotObj r i)
  by_cases hk1 : 0 + 1 < Nat.clog 2 m
  · have hsm : ∀ r b, liftSlotMem ((liftConsensusAlgo n m c d hm binAlgo slotImpl).initConfig inp) r b =
        fun _ => slotObj.init := fun r b => by
      funext j; simp [liftSlotMem, DetAlgo.initConfig]
      exact castDom_init (liftObjSpec_slot (Nat.clog 2 m) c d binObj slotObj r b j)
    refine ⟨{
      binCfg := fun _ => binAlgo.initConfig (fun _ => false), binInp := fun _ _ => false
      binSched := fun _ => [], witness := fun _ _ => none, slotHW := fun _ _ => false
      bin_exec := fun _ => rfl, bin_obj := hbo
      unentered := fun _ _ _ => ⟨List.not_mem_nil, rfl⟩
      witness_input := fun _ _ _ h => by cases h
      inp_source := fun _ _ ⟨u, hu⟩ => absurd rfl hu
      witness_valid := fun _ _ _ h => by cases h
      round_witness := fun _ _ _ ⟨u, hu⟩ => absurd rfl hu
      slot_inv := fun r b => by rw [hsm r b]; exact slotImpl.slotInv_init _
      slot_unwritten := fun r' b _ _ _ => ⟨hsm r' b, rfl⟩
      hw_of_witness := fun _ _ _ _ h => by cases h
      proc_inv := fun p => by
        simp only [DetAlgo.initConfig, liftConsensusAlgo, liftEnterRound, hk1, ↓reduceDIte]
        exact ⟨⟨⟨p, rfl⟩, fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩,
          slotImpl.writeVal_init p (inp p), slotImpl.writeDone_init p (inp p),
          trivial, fun r₁ hr₁ => absurd hr₁ (Nat.not_lt_zero _), fun _ _ => trivial⟩ }⟩
  · have hkeq : Nat.clog 2 m = 1 := by omega
    refine ⟨{
      binCfg := fun _ => binAlgo.initConfig (fun p => natBit (inp p).val 0)
      binInp := fun _ p => natBit (inp p).val 0
      binSched := fun _ => [], witness := fun _ p => some (inp p)
      slotHW := fun r => Fin.elim0 ⟨r.val, by omega⟩
      bin_exec := fun _ => rfl, bin_obj := hbo
      unentered := fun _ _ h => by cases h
      witness_input := fun r _ _ h => by injection h with hv; rw [← hv, show r.val = 0 by omega]
      inp_source := fun r q _ => ⟨q, inp q, rfl, by rw [show r.val = 0 by omega]⟩
      witness_valid := fun r q _ h => by
        injection h with hv; rw [← hv, show r.val = 0 by omega]
        exact ⟨⟨q, rfl⟩, fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩
      round_witness := fun _ _ _ _ => by omega
      slot_inv := fun r => Fin.elim0 ⟨r.val, by omega⟩
      slot_unwritten := fun r' => Fin.elim0 ⟨r'.val, by omega⟩
      hw_of_witness := fun r _ => by omega
      proc_inv := fun p => by
        simp only [DetAlgo.initConfig, liftConsensusAlgo, liftEnterRound, hk1, ↓reduceDIte]
        exact ⟨⟨⟨p, rfl⟩, fun j _ hj => absurd hj (Nat.not_lt_zero _)⟩, trivial, trivial,
          fun r₁ hr₁ => absurd hr₁ (Nat.not_lt_zero _), fun _ _ => by omega⟩ }⟩

private lemma liftState_update_self {n m c d : ℕ} {hm : 2 ≤ m} {binObj : Fin c → ObjSpec}
    {slotObj : ObjSpec} {binAlgo : DetAlgo n c binObj Bool Bool}
    {slotImpl : DesignatedSlotImpl n (Fin m) d slotObj}
    (ps : Fin n → (liftConsensusAlgo n m c d hm binAlgo slotImpl).State)
    (p : Fin n) (s : LiftPhase n m c d binAlgo slotImpl) :
    Function.update ps p s p = s :=
  Function.update_self _ _ _

private lemma liftState_update_ne {n m c d : ℕ} {hm : 2 ≤ m} {binObj : Fin c → ObjSpec}
    {slotObj : ObjSpec} {binAlgo : DetAlgo n c binObj Bool Bool}
    {slotImpl : DesignatedSlotImpl n (Fin m) d slotObj}
    (ps : Fin n → (liftConsensusAlgo n m c d hm binAlgo slotImpl).State)
    (p : Fin n) (s : LiftPhase n m c d binAlgo slotImpl) {q : Fin n} (hqp : q ≠ p) :
    Function.update ps p s q = ps q :=
  Function.update_of_ne hqp s ps

private lemma liftInv_enterRunBin {n m c d : ℕ} {hm : 2 ≤ m} {binObj : Fin c → ObjSpec}
    {slotObj : ObjSpec} {binAlgo : DetAlgo n c binObj Bool Bool}
    {slotImpl : DesignatedSlotImpl n (Fin m) d slotObj} (hA : binAlgo.SolvesOFBinaryConsensus)
    {inp : Fin n → Fin m} {C : DetConfig (liftConsensusAlgo n m c d hm binAlgo slotImpl)}
    (hI : LiftInv inp C) (p₀ : Fin n) (r₀ : ℕ) (hr₀ : r₀ < Nat.clog 2 m) (val : Fin m)
    (hv : ValidRoundVal binAlgo inp hI.binCfg r₀ val)
    (hw_none : hI.witness ⟨r₀, hr₀⟩ p₀ = none)
    (hprev_wit : ∀ r₁ : Fin (Nat.clog 2 m), r₁.val < r₀ → ∃ u, hI.witness r₁ u ≠ none)
    (hrgt : ∀ r' : Fin (Nat.clog 2 m), r₀ < r'.val → hI.witness r' p₀ = none)
    (hp₀_other : ∀ q, q ≠ p₀ → match C.procState q with
      | .writeSlot r hr val ws =>
        ValidRoundVal binAlgo inp hI.binCfg r val ∧ slotImpl.ops.writeVal ws = val ∧
        slotImpl.ops.writeDone ws = false ∧
        hI.witness ⟨r, Nat.lt_of_succ_lt hr⟩ q = none ∧
        (∀ r₁ : Fin (Nat.clog 2 m), r₁.val < r → ∃ u, hI.witness r₁ u ≠ none) ∧
        (∀ r' : Fin (Nat.clog 2 m), r < r'.val → hI.witness r' q = none)
      | .runBin r hr val bs =>
        ValidRoundVal binAlgo inp hI.binCfg r val ∧ hI.witness ⟨r, hr⟩ q = some val ∧
        bs = (hI.binCfg ⟨r, hr⟩).procState q ∧
        (∀ r₁ : Fin (Nat.clog 2 m), r₁.val < r → ∃ u, hI.witness r₁ u ≠ none) ∧
        (∀ r' : Fin (Nat.clog 2 m), r < r'.val → hI.witness r' q = none)
      | .readSlot r hr bit rs =>
        (∃ p_b, binAlgo.decided ((hI.binCfg ⟨r, Nat.lt_of_succ_lt hr⟩).procState p_b) = some bit) ∧
        (∃ u, hI.witness ⟨r, Nat.lt_of_succ_lt hr⟩ u ≠ none) ∧
        (∀ r₁ : Fin (Nat.clog 2 m), r₁.val ≤ r → ∃ u, hI.witness r₁ u ≠ none) ∧
        slotImpl.ops.readOut rs = none ∧
        (∀ r' : Fin (Nat.clog 2 m), r < r'.val → hI.witness r' q = none)
      | .done out =>
        ValidRoundVal binAlgo inp hI.binCfg (Nat.clog 2 m) out ∧
        (∀ r₁ : Fin (Nat.clog 2 m), ∃ u, hI.witness r₁ u ≠ none))
    (hhw_ready : ∀ hr1 : r₀ + 1 < Nat.clog 2 m,
      hI.slotHW ⟨r₀, Nat.lt_sub_of_add_lt hr1⟩ (natBit val.val r₀) = true) :
    let C' : DetConfig (liftConsensusAlgo n m c d hm binAlgo slotImpl) :=
      { procState := Function.update C.procState p₀
          (.runBin r₀ hr₀ val (binAlgo.initState p₀ (natBit val.val r₀)))
        objVal := C.objVal }
    Nonempty (LiftInv inp C') := by
  dsimp only
  let j₀ : Fin (Nat.clog 2 m) := ⟨r₀, hr₀⟩
  let wit' := Function.update hI.witness j₀ (Function.update (hI.witness j₀) p₀ (some val))
  have hw_p_lt : ∀ {p : Fin n} {r_l : ℕ}, p ≠ p₀ →
      (∀ r' : Fin (Nat.clog 2 m), r_l < r'.val → hI.witness r' p = none) →
      ∀ r' : Fin (Nat.clog 2 m), r_l < r'.val → wit' r' p = none := fun hpp hw_f r' hr' => by
    by_cases hrj : r' = j₀
    · subst hrj; simp only [wit', Function.update_self, Function.update_of_ne hpp]; exact hw_f j₀ hr'
    · simp only [wit', Function.update_of_ne hrj]; exact hw_f r' hr'
  have hex_p : ∀ r₁ : Fin (Nat.clog 2 m), (∃ u, hI.witness r₁ u ≠ none) → ∃ u, wit' r₁ u ≠ none :=
    fun r₁ h_ex => by
      by_cases hrj : r₁ = j₀
      · subst hrj; exact ⟨p₀, by simp [wit', Function.update_self]⟩
      · simp only [wit', Function.update_of_ne hrj]; exact h_ex
  have mkInv : ∀ (inp' : Fin n → Bool) (cfg' : DetConfig binAlgo),
      let binCfg' := Function.update hI.binCfg j₀ cfg'
      cfg' = binAlgo.exec (binAlgo.initConfig inp') (hI.binSched j₀) →
      (∀ i, cfg'.objVal i = (hI.binCfg j₀).objVal i) →
      binAlgo.initState p₀ (natBit val.val r₀) = cfg'.procState p₀ →
      (∀ q, q ≠ p₀ → hI.witness j₀ q = none →
        q ∉ hI.binSched j₀ ∧ cfg'.procState q = binAlgo.initState q (inp' q)) →
      (∀ q v, hI.witness j₀ q = some v → inp' q = natBit v.val r₀) → inp' p₀ = natBit val.val r₀ →
      (∀ q, ∃ w val_w, Function.update (hI.witness j₀) p₀ (some val) w = some val_w ∧
        inp' q = natBit val_w.val r₀) →
      (∀ (r : Fin (Nat.clog 2 m)) q v, hI.witness r q = some v → ValidRoundVal binAlgo inp binCfg' r.val v) →
      ValidRoundVal binAlgo inp binCfg' r₀ val →
      (∀ r b, slotImpl.SlotInv (fun v => ValidRoundVal binAlgo inp binCfg' r.val v ∧
        natBit v.val r.val = b) (liftSlotMem C r b) (hI.slotHW r b)) →
      (∀ p (_ : p ≠ p₀),
        (∀ r hr val_q ws, C.procState p = .writeSlot r hr val_q ws → ValidRoundVal binAlgo inp binCfg' r val_q) ∧
        (∀ r hr val_q bs, C.procState p = .runBin r hr val_q bs →
          ValidRoundVal binAlgo inp binCfg' r val_q ∧ (⟨r, hr⟩ = j₀ → bs = cfg'.procState p)) ∧
        (∀ r hr bit rs, C.procState p = .readSlot r hr bit rs →
          ∃ p_b, binAlgo.decided ((binCfg' ⟨r, Nat.lt_of_succ_lt hr⟩).procState p_b) = some bit) ∧
        (∀ out, C.procState p = .done out → ValidRoundVal binAlgo inp binCfg' (Nat.clog 2 m) out)) →
      Nonempty (LiftInv inp {
        procState := Function.update C.procState p₀
          (.runBin r₀ hr₀ val (binAlgo.initState p₀ (natBit val.val r₀)))
        objVal := C.objVal }) := by
    intro inp' cfg' binCfg' h_exec h_obj h_cfg0 h_unent h_inp_wit h_inp0 h_inp_src
      h_vr_wit h_vr_hv h_slot h_proc_ne
    refine ⟨{
      binCfg := binCfg', binInp := Function.update hI.binInp j₀ inp', binSched := hI.binSched
      witness := wit', slotHW := hI.slotHW
      bin_exec := fun r => by
        by_cases hrj : r = j₀
        · subst hrj; simp only [binCfg', Function.update_self]; exact h_exec
        · simp only [binCfg', Function.update_of_ne hrj]; exact hI.bin_exec r
      bin_obj := fun r i => by
        change liftBinMem C r i = (binCfg' r).objVal i
        by_cases hrj : r = j₀
        · subst hrj; simp only [binCfg', Function.update_self, h_obj]; exact hI.bin_obj _ i
        · simp only [binCfg', Function.update_of_ne hrj]; exact hI.bin_obj r i
      unentered := fun r q hq => by
        by_cases hrj : r = j₀
        · subst hrj; have hqp : q ≠ p₀ := fun h => by subst h; simp [wit', Function.update_self] at hq
          simp only [wit', Function.update_self, Function.update_of_ne hqp] at hq
          simp only [binCfg', Function.update_self]; exact h_unent q hqp hq
        · simp only [wit', binCfg', Function.update_of_ne hrj] at hq ⊢; exact hI.unentered r q hq
      witness_input := fun r q v hq => by
        by_cases hrj : r = j₀
        · subst hrj; simp only [wit', Function.update_self] at hq ⊢
          by_cases hqp : q = p₀
          · subst hqp; simp only [Function.update_self] at hq; injection hq with hve; subst hve; exact h_inp0
          · simp only [Function.update_of_ne hqp] at hq; exact h_inp_wit q v hq
        · simp only [wit', Function.update_of_ne hrj] at hq ⊢; exact hI.witness_input r q v hq
      inp_source := fun r q hq => by
        by_cases hrj : r = j₀
        · subst hrj; simp only [wit', Function.update_self]; exact h_inp_src q
        · simp only [wit', Function.update_of_ne hrj] at hq ⊢; exact hI.inp_source r q hq
      witness_valid := fun r q v hq => by
        by_cases hrj : r = j₀
        · subst hrj; simp only [wit', Function.update_self] at hq
          by_cases hqp : q = p₀
          · subst hqp; simp only [Function.update_self] at hq; injection hq with hve; subst hve; exact h_vr_hv
          · simp only [Function.update_of_ne hqp] at hq; exact h_vr_wit j₀ q v hq
        · simp only [wit', Function.update_of_ne hrj] at hq; exact h_vr_wit r q v hq
      round_witness := fun r₁ r₂ hlt ⟨u, hu⟩ => by
        by_cases hr₂ : r₂ = j₀
        · subst hr₂; have hne1 : r₁ ≠ j₀ := fun h => by subst h; exact Nat.lt_irrefl _ hlt
          simp only [wit', Function.update_of_ne hne1]; exact hprev_wit r₁ hlt
        · simp only [wit', Function.update_of_ne hr₂] at hu
          by_cases hr₁ : r₁ = j₀
          · subst hr₁; exact ⟨p₀, by simp [wit', Function.update_self]⟩
          · simp only [wit', Function.update_of_ne hr₁]; exact hI.round_witness r₁ r₂ hlt ⟨u, hu⟩
      slot_inv := h_slot
      slot_unwritten := fun r' b r₁ hr_lt hall => by
        have hne : r₁ ≠ j₀ := fun h => by subst h; have h1 := hall p₀; simp [wit', Function.update_self] at h1
        simp only [wit', Function.update_of_ne hne] at hall; exact hI.slot_unwritten r' b r₁ hr_lt hall
      hw_of_witness := fun r hr1 q val' hq => by
        by_cases hrj : r = j₀
        · subst hrj; simp only [wit', Function.update_self] at hq
          by_cases hqp : q = p₀
          · subst hqp; simp only [Function.update_self] at hq; injection hq with hve; subst hve
            exact hhw_ready hr1
          · simp only [Function.update_of_ne hqp] at hq; exact hI.hw_of_witness j₀ hr1 q val' hq
        · simp only [wit', Function.update_of_ne hrj] at hq; exact hI.hw_of_witness r hr1 q val' hq
      proc_inv := fun p => by
        by_cases hpp : p = p₀
        · subst hpp; dsimp only; rw [liftState_update_self]
          refine ⟨h_vr_hv, by simp [wit', j₀, Function.update_self], by
            change binAlgo.initState p (natBit val.val r₀) = (binCfg' j₀).procState p
            simp [binCfg', h_cfg0], fun r₁ hlt => ?_, fun r' hr' => ?_⟩
          · have hne : r₁ ≠ j₀ := fun h => by rw [h] at hlt; dsimp [j₀] at hlt; omega
            simp only [wit', Function.update_of_ne hne]; exact hprev_wit r₁ hlt
          · have hne : r' ≠ j₀ := fun h => by rw [h] at hr'; dsimp [j₀] at hr'; omega
            simp only [wit', Function.update_of_ne hne]; exact hrgt r' hr'
        · dsimp only; rw [liftState_update_ne _ _ _ hpp]
          have hq := hp₀_other p hpp; rcases h_proc_ne p hpp with ⟨hp_w, hp_b, hp_r, hp_d⟩
          cases hps : C.procState p with
          | writeSlot r hr val_q ws =>
            rw [hps] at hq
            refine ⟨hp_w r hr val_q ws hps, hq.2.1, hq.2.2.1, ?_,
              fun r₁ hr₁ => hex_p r₁ (hq.2.2.2.2.1 r₁ hr₁), hw_p_lt hpp hq.2.2.2.2.2⟩
            · by_cases hrj : (⟨r, Nat.lt_of_succ_lt hr⟩ : Fin (Nat.clog 2 m)) = j₀
              · rw [hrj]; simp only [wit', Function.update_self, Function.update_of_ne hpp, ← hrj]; exact hq.2.2.2.1
              · simp only [wit', Function.update_of_ne hrj]; exact hq.2.2.2.1
          | runBin r hr val_q bs =>
            rw [hps] at hq
            refine ⟨(hp_b r hr val_q bs hps).1, ?_, ?_,
              fun r₁ hr₁ => hex_p r₁ (hq.2.2.2.1 r₁ hr₁), hw_p_lt hpp hq.2.2.2.2⟩
            · by_cases hrj : (⟨r, hr⟩ : Fin (Nat.clog 2 m)) = j₀
              · rw [hrj]; simp only [wit', Function.update_self, Function.update_of_ne hpp, ← hrj]; exact hq.2.1
              · simp only [wit', Function.update_of_ne hrj]; exact hq.2.1
            · by_cases hrj : (⟨r, hr⟩ : Fin (Nat.clog 2 m)) = j₀
              · dsimp only [binCfg']; rw [hrj, Function.update_self]; exact (hp_b r hr val_q bs hps).2 hrj
              · simp only [binCfg', Function.update_of_ne hrj]; exact hq.2.2.1
          | readSlot r hr bit rs =>
            rw [hps] at hq; refine ⟨hp_r r hr bit rs hps, hex_p _ hq.2.1,
              fun r₁ hr₁ => hex_p r₁ (hq.2.2.1 r₁ hr₁), hq.2.2.2.1, hw_p_lt hpp hq.2.2.2.2⟩
          | done out => rw [hps] at hq; exact ⟨hp_d out hps, fun r₁ => hex_p r₁ (hq.2 r₁)⟩ }⟩
  by_cases hAllNone : ∀ u, hI.witness j₀ u = none
  · have hSchedNil : hI.binSched j₀ = [] := by
      cases hs : hI.binSched j₀ with
      | nil => rfl
      | cons u _ => exact absurd (hs ▸ List.mem_cons_self) (hI.unentered j₀ u (hAllNone u)).1
    let inp' : Fin n → Bool := fun _ => natBit val.val r₀; let cfg' := binAlgo.initConfig inp'
    have hvr_upd : ∀ {r' : ℕ} {v : Fin m}, r' ≤ r₀ → ValidRoundVal binAlgo inp hI.binCfg r' v →
        ValidRoundVal binAlgo inp (Function.update hI.binCfg j₀ cfg') r' v :=
      fun hle => validRoundVal_update_ge inp hI.binCfg j₀ cfg' hle
    have hnone_gt : ∀ r' : Fin (Nat.clog 2 m), r₀ < r'.val → ∀ u, hI.witness r' u = none := fun r' hr' u => by
      by_cases hu : hI.witness r' u = none
      · exact hu
      · obtain ⟨w, hw⟩ := hI.round_witness j₀ r' hr' ⟨u, hu⟩; exact absurd (hAllNone w) hw
    have hgt_abs : ∀ r_x, r₀ < r_x →
        ¬ (∀ r₁ : Fin (Nat.clog 2 m), r₁.val < r_x → ∃ u, hI.witness r₁ u ≠ none) :=
      fun r_x hgt hh => by obtain ⟨w, hw⟩ := hh j₀ (by dsimp [j₀]; omega); exact hw (hAllNone w)
    refine mkInv inp' cfg' (by rw [hSchedNil, DetAlgo.exec_nil])
      (fun i => by rw [hI.bin_exec j₀, hSchedNil, DetAlgo.exec_nil]; rfl) rfl
      (fun _ _ _ => ⟨by rw [hSchedNil]; exact List.not_mem_nil, rfl⟩)
      (fun q _ hq => absurd hq (by rw [hAllNone q]; simp)) rfl
      (fun _ => ⟨p₀, val, Function.update_self _ _ _, rfl⟩)
      (fun r q v hq => hvr_upd (by by_contra hgt; exact absurd hq (by rw [hnone_gt r (by omega) q]; simp))
        (hI.witness_valid r q v hq))
      (hvr_upd le_rfl hv) (fun r b => by
        by_cases hle : r.val ≤ r₀
        · exact slotImpl.slotInv_mono (fun v ⟨hv', hb⟩ => ⟨hvr_upd hle hv', hb⟩) (hI.slot_inv r b)
        · obtain ⟨hm', hhw⟩ := hI.slot_unwritten r b j₀ (by dsimp [j₀]; omega) hAllNone
          rw [hm', hhw]; exact slotImpl.slotInv_init _)
      (fun p hpp =>
        have hq := hp₀_other p hpp
        ⟨fun r _ _ _ hps => by
          rw [hps] at hq; exact hvr_upd (by by_contra hgt; exact hgt_abs r (by omega) hq.2.2.2.2.1) hq.1,
         fun r hr _ _ hps => by
          rw [hps] at hq
          have hlt : r < r₀ := by
            by_contra hge; by_cases heq : r = r₀
            · subst heq; exact absurd hq.2.1 (by rw [hAllNone p]; simp)
            · exact hgt_abs r (by omega) hq.2.2.2.1
          exact ⟨hvr_upd (le_of_lt hlt) hq.1, fun hrj => absurd (congrArg Fin.val hrj) (by dsimp [j₀]; omega)⟩,
         fun r hr _ _ hps => by
          rw [hps] at hq
          have hlt : r < r₀ := by
            by_contra hge; exact hgt_abs (r + 1) (by omega) (fun r₁ hr₁ => hq.2.2.1 r₁ (by omega))
          have hne : (⟨r, Nat.lt_of_succ_lt hr⟩ : Fin (Nat.clog 2 m)) ≠ j₀ :=
            fun h => absurd (congrArg Fin.val h) (by dsimp [j₀]; omega)
          simp only [Function.update_of_ne hne]; exact hq.1,
         fun out hps => by rw [hps] at hq; exfalso; obtain ⟨w, hw⟩ := hq.2 j₀; exact hw (hAllNone w)⟩)
  · push Not at hAllNone; rcases hAllNone with ⟨u₀, hu₀⟩
    have hup₀ : u₀ ≠ p₀ := fun h => by subst h; exact hu₀ hw_none
    let inp' : Fin n → Bool := Function.update (hI.binInp j₀) p₀ (natBit val.val r₀)
    let cfg' := binAlgo.exec (binAlgo.initConfig inp') (hI.binSched j₀)
    have hex := binAlgo_exec_update_unentered binAlgo (hI.binInp j₀) (hI.binSched j₀) p₀
      (natBit val.val r₀) (hI.unentered j₀ p₀ hw_none).1
    have hno : ∀ q, p₀ ≠ q → cfg'.procState q = (hI.binCfg j₀).procState q := fun q hqp => by
      have := hex.1 q hqp; rw [← hI.bin_exec j₀] at this; exact this
    have hnone_dec : binAlgo.decided ((hI.binCfg j₀).procState p₀) = none := by
      rw [(hI.unentered j₀ p₀ hw_none).2]; exact binAlgo_initState_decided_none_of_ne hA hup₀ (hI.binInp j₀ p₀)
    have hvr_upd : ∀ {r' : ℕ} {v : Fin m}, ValidRoundVal binAlgo inp hI.binCfg r' v →
        ValidRoundVal binAlgo inp (Function.update hI.binCfg j₀ cfg') r' v :=
      fun hv' => validRoundVal_step_unentered hA inp hI.binCfg j₀ inp' (hI.binSched j₀) p₀ hno hnone_dec hv'
    refine mkInv inp' cfg' rfl
      (fun i => by have := hex.2.1; rw [← hI.bin_exec j₀] at this; exact congrFun this i) hex.2.2.symm
      (fun q hqp hq => ⟨(hI.unentered j₀ q hq).1, by
        rw [hno q hqp.symm, (hI.unentered j₀ q hq).2]; simp [inp', Function.update_of_ne hqp]⟩)
      (fun q v hq => by
        have hqp : q ≠ p₀ := fun h => by subst h; rw [hw_none] at hq; cases hq
        simp only [inp', Function.update_of_ne hqp]; exact hI.witness_input j₀ q v hq)
      (by simp [inp', Function.update_self])
      (fun q => by
        by_cases hqp : q = p₀
        · exact ⟨p₀, val, by simp [Function.update_self], by rw [hqp]; simp [inp', Function.update_self]⟩
        · obtain ⟨val_u, hval_u⟩ := Option.ne_none_iff_exists'.mp hu₀
          have _ := hI.witness_input j₀ u₀ val_u hval_u
          obtain ⟨w, val_w, hw, hbw⟩ := hI.inp_source j₀ q ⟨u₀, hu₀⟩
          have hwp : w ≠ p₀ := fun h => by subst h; rw [hw_none] at hw; cases hw
          exact ⟨w, val_w, by simp only [Function.update_of_ne hwp]; exact hw,
            by simp only [inp', Function.update_of_ne hqp]; exact hbw⟩)
      (fun r q v hq => hvr_upd (hI.witness_valid r q v hq)) (hvr_upd hv)
      (fun r b => slotImpl.slotInv_mono (fun v ⟨hv', hb⟩ => ⟨hvr_upd hv', hb⟩) (hI.slot_inv r b))
      (fun p hpp =>
        have hq := hp₀_other p hpp
        ⟨fun r _ _ _ hps => by rw [hps] at hq; exact hvr_upd hq.1,
         fun r hr _ _ hps => by
          rw [hps] at hq; exact ⟨hvr_upd hq.1, fun hrj => by rw [hno p (Ne.symm hpp), ← hrj]; exact hq.2.2.1⟩,
         fun r hr bit _ hps => by
          rw [hps] at hq; rcases hq.1 with ⟨p_b, hp_b⟩
          by_cases hrj : (⟨r, Nat.lt_of_succ_lt hr⟩ : Fin (Nat.clog 2 m)) = j₀
          · rw [hrj, Function.update_self]
            have hpb_j0 : binAlgo.decided ((hI.binCfg j₀).procState p_b) = some bit := by rw [← hrj]; exact hp_b
            exact ⟨p_b, by rw [hno p_b (fun h => by rw [h, hpb_j0] at hnone_dec; cases hnone_dec)]; exact hpb_j0⟩
          · simp only [Function.update_of_ne hrj]; exact ⟨p_b, hp_b⟩,
         fun out hps => by rw [hps] at hq; exact hvr_upd hq.1⟩)

private def LiftInv.withProc {n m c d : ℕ} {hm : 2 ≤ m} {binObj : Fin c → ObjSpec}
    {slotObj : ObjSpec} {binAlgo : DetAlgo n c binObj Bool Bool}
    {slotImpl : DesignatedSlotImpl n (Fin m) d slotObj}
    {inp : Fin n → Fin m} {C : DetConfig (liftConsensusAlgo n m c d hm binAlgo slotImpl)}
    (hI : LiftInv inp C) (ps' : Fin n → (liftConsensusAlgo n m c d hm binAlgo slotImpl).State)
    (hp' : ∀ p : Fin n, match ps' p with
      | .writeSlot r hr val ws =>
        ValidRoundVal binAlgo inp hI.binCfg r val ∧ slotImpl.ops.writeVal ws = val ∧
        slotImpl.ops.writeDone ws = false ∧ hI.witness ⟨r, Nat.lt_of_succ_lt hr⟩ p = none ∧
        (∀ r₁ : Fin (Nat.clog 2 m), r₁.val < r → ∃ u, hI.witness r₁ u ≠ none) ∧
        (∀ r' : Fin (Nat.clog 2 m), r < r'.val → hI.witness r' p = none)
      | .runBin r hr val bs =>
        ValidRoundVal binAlgo inp hI.binCfg r val ∧ hI.witness ⟨r, hr⟩ p = some val ∧
        bs = (hI.binCfg ⟨r, hr⟩).procState p ∧
        (∀ r₁ : Fin (Nat.clog 2 m), r₁.val < r → ∃ u, hI.witness r₁ u ≠ none) ∧
        (∀ r' : Fin (Nat.clog 2 m), r < r'.val → hI.witness r' p = none)
      | .readSlot r hr bit rs =>
        (∃ p_b, binAlgo.decided ((hI.binCfg ⟨r, Nat.lt_of_succ_lt hr⟩).procState p_b) = some bit) ∧
        (∃ u, hI.witness ⟨r, Nat.lt_of_succ_lt hr⟩ u ≠ none) ∧
        (∀ r₁ : Fin (Nat.clog 2 m), r₁.val ≤ r → ∃ u, hI.witness r₁ u ≠ none) ∧
        slotImpl.ops.readOut rs = none ∧ (∀ r' : Fin (Nat.clog 2 m), r < r'.val → hI.witness r' p = none)
      | .done out =>
        ValidRoundVal binAlgo inp hI.binCfg (Nat.clog 2 m) out ∧
        (∀ r₁ : Fin (Nat.clog 2 m), ∃ u, hI.witness r₁ u ≠ none)) :
    LiftInv inp { C with procState := ps' } :=
  { hI with
    bin_obj := fun r i => hI.bin_obj r i
    slot_inv := fun r b => hI.slot_inv r b
    slot_unwritten := fun r' b r₁ hlt hall => hI.slot_unwritten r' b r₁ hlt hall
    proc_inv := hp' }

private def LiftInv.withSlotMem {n m c d : ℕ} {hm : 2 ≤ m} {binObj : Fin c → ObjSpec}
    {slotObj : ObjSpec} {binAlgo : DetAlgo n c binObj Bool Bool}
    {slotImpl : DesignatedSlotImpl n (Fin m) d slotObj}
    {inp : Fin n → Fin m} {C C_m : DetConfig (liftConsensusAlgo n m c d hm binAlgo slotImpl)}
    (hI : LiftInv inp C) (r_s : Fin (Nat.clog 2 m - 1)) (b₀ hw' : Bool)
    (hps : C_m.procState = C.procState)
    (hbo : ∀ r' i, liftBinMem C_m r' i = (hI.binCfg r').objVal i)
    (hs_eq : slotImpl.SlotInv (fun v => ValidRoundVal binAlgo inp hI.binCfg r_s.val v ∧
      natBit v.val r_s.val = b₀) (liftSlotMem C_m r_s b₀) hw')
    (hs_ne : ∀ r' b, (r' ≠ r_s ∨ b ≠ b₀) → liftSlotMem C_m r' b = liftSlotMem C r' b)
    (h_hw_keep : hI.slotHW r_s b₀ = true → hw' = true)
    (h_unw : ∀ r₁ : Fin (Nat.clog 2 m), r₁.val < r_s.val → ∃ u, hI.witness r₁ u ≠ none) :
    LiftInv inp C_m :=
  let slotHW' := Function.update hI.slotHW r_s (Function.update (hI.slotHW r_s) b₀ hw')
  { hI with
    slotHW := slotHW'
    bin_obj := hbo
    slot_inv := fun r' b => by
      by_cases hr' : r' = r_s
      · by_cases hb : b = b₀
        · rw [hr', hb]; simp only [slotHW', Function.update_self]; exact hs_eq
        · rw [hr']; simp only [slotHW', Function.update_self, Function.update_of_ne hb]
          rw [hs_ne r_s b (Or.inr hb)]; exact hI.slot_inv r_s b
      · simp only [slotHW', Function.update_of_ne hr']
        rw [hs_ne r' b (Or.inl hr')]; exact hI.slot_inv r' b
    slot_unwritten := fun r' b r₁ hlt hall => by
      have hne : r' ≠ r_s := fun h => by obtain ⟨u, hu⟩ := h_unw r₁ (h ▸ hlt); exact hu (hall u)
      rw [hs_ne r' b (Or.inl hne)]
      simpa only [slotHW', Function.update_of_ne hne] using hI.slot_unwritten r' b r₁ hlt hall
    hw_of_witness := fun r' hr1 q v hq => by
      by_cases hr'eq : (⟨r'.val, Nat.lt_sub_of_add_lt hr1⟩ : Fin (Nat.clog 2 m - 1)) = r_s
      · by_cases hbv : natBit v.val r'.val = b₀
        · have hw_old := hI.hw_of_witness r' hr1 q v hq
          rw [hr'eq, hbv] at hw_old ⊢
          simp only [slotHW', Function.update_self]; exact h_hw_keep hw_old
        · rw [hr'eq]; simp only [slotHW', Function.update_self, Function.update_of_ne hbv]
          exact hr'eq ▸ hI.hw_of_witness r' hr1 q v hq
      · simp only [slotHW', Function.update_of_ne hr'eq]; exact hI.hw_of_witness r' hr1 q v hq
    proc_inv := fun p => by rw [hps]; exact hI.proc_inv p }

private lemma liftInv_enterRound {n m c d : ℕ} {hm : 2 ≤ m} {binObj : Fin c → ObjSpec}
    {slotObj : ObjSpec} {binAlgo : DetAlgo n c binObj Bool Bool}
    {slotImpl : DesignatedSlotImpl n (Fin m) d slotObj} (hA : binAlgo.SolvesOFBinaryConsensus)
    {inp : Fin n → Fin m} {C : DetConfig (liftConsensusAlgo n m c d hm binAlgo slotImpl)}
    (hI : LiftInv inp C) (p₀ : Fin n) {r1 : ℕ} (hr1 : r1 < Nat.clog 2 m) (v : Fin m)
    (hv : ValidRoundVal binAlgo inp hI.binCfg r1 v) (hnone : hI.witness ⟨r1, hr1⟩ p₀ = none)
    (hprev : ∀ r₁ : Fin (Nat.clog 2 m), r₁.val < r1 → ∃ u, hI.witness r₁ u ≠ none)
    (hrgt : ∀ r' : Fin (Nat.clog 2 m), r1 < r'.val → hI.witness r' p₀ = none) :
    let ps' := Function.update C.procState p₀ (liftEnterRound binAlgo slotImpl p₀ r1 hr1 v)
    Nonempty (LiftInv inp { C with procState := ps' }) := by
  dsimp only
  let ps' := Function.update C.procState p₀ (liftEnterRound binAlgo slotImpl p₀ r1 hr1 v)
  by_cases hr2 : r1 + 1 < Nat.clog 2 m
  · have hent : liftEnterRound binAlgo slotImpl p₀ r1 hr1 v =
        .writeSlot r1 hr2 v (slotImpl.ops.initWrite p₀ v) := by simp [liftEnterRound, hr2]
    refine ⟨hI.withProc ps' fun p => by
      by_cases hpp : p = p₀
      · rw [hpp]; dsimp only [ps']; rw [liftState_update_self, hent]
        exact ⟨hv, slotImpl.writeVal_init _ _, slotImpl.writeDone_init _ _, hnone, hprev, hrgt⟩
      · dsimp only [ps']; rw [liftState_update_ne _ _ _ hpp]; exact hI.proc_inv p⟩
  · have hent : liftEnterRound binAlgo slotImpl p₀ r1 hr1 v =
        .runBin r1 hr1 v (binAlgo.initState p₀ (natBit v.val r1)) := by simp [liftEnterRound, hr2]
    let ps_run := Function.update C.procState p₀ (.runBin r1 hr1 v (binAlgo.initState p₀ (natBit v.val r1)))
    have heq : ({ C with procState := ps' } : DetConfig (liftConsensusAlgo n m c d hm binAlgo slotImpl)) =
        { procState := ps_run, objVal := C.objVal } := by
      congr 1; exact funext fun q => by simp only [ps', ps_run, hent]
    change Nonempty (LiftInv inp { C with procState := ps' })
    rw [heq]
    exact liftInv_enterRunBin hA hI p₀ r1 hr1 v hv hnone hprev hrgt (fun q _ => hI.proc_inv q) (fun h => absurd h hr2)

private lemma liftAfterBin_inv {n m c d : ℕ} {hm : 2 ≤ m} {binObj : Fin c → ObjSpec}
    {slotObj : ObjSpec} {binAlgo : DetAlgo n c binObj Bool Bool}
    {slotImpl : DesignatedSlotImpl n (Fin m) d slotObj} (hA : binAlgo.SolvesOFBinaryConsensus)
    {inp : Fin n → Fin m} {C : DetConfig (liftConsensusAlgo n m c d hm binAlgo slotImpl)}
    (hI : LiftInv inp C) (p₀ : Fin n) {r : ℕ} (hr : r < Nat.clog 2 m)
    {val : Fin m} {bs : binAlgo.State} (hps : C.procState p₀ = .runBin r hr val bs)
    {bit : Bool} (hdec : binAlgo.decided bs = some bit) :
    let ps' := Function.update C.procState p₀ (liftAfterBin binAlgo slotImpl p₀ r hr val bit)
    Nonempty (LiftInv inp { C with procState := ps' }) := by
  dsimp only
  rcases (hps ▸ hI.proc_inv p₀) with ⟨hv, hwit_p, hbs_eq, hprev, hrgt⟩
  have hdec_cfg : binAlgo.decided ((hI.binCfg ⟨r, hr⟩).procState p₀) = some bit := hbs_eq ▸ hdec
  have hwit_p' : hI.witness ⟨r, hr⟩ p₀ ≠ none := by rw [hwit_p]; simp
  have hprev_r : ∀ r₁ : Fin (Nat.clog 2 m), r₁.val < r + 1 → ∃ u, hI.witness r₁ u ≠ none := fun r₁ hr₁ => by
    by_cases hlt : r₁.val < r
    · exact hprev r₁ hlt
    · exact (Fin.ext (by show r₁.val = r; omega) : r₁ = ⟨r, hr⟩) ▸ ⟨p₀, hwit_p'⟩
  by_cases hr1 : r + 1 < Nat.clog 2 m
  · by_cases hbit : bit == natBit val.val r
    · have haft : liftAfterBin binAlgo slotImpl p₀ r hr val bit =
          liftEnterRound binAlgo slotImpl p₀ (r + 1) hr1 val := by simp [liftAfterBin, hr1, hbit]
      simp only [haft]
      exact liftInv_enterRound hA hI p₀ hr1 val
        (validRoundVal_succ hA (liftInv_bin_reach hI) hr hv ((beq_iff_eq.mp hbit) ▸ hdec_cfg))
        (hrgt ⟨r + 1, hr1⟩ (by show r < r + 1; omega)) hprev_r (fun r' hr' => hrgt r' (by omega))
    · let ps' := Function.update C.procState p₀ (liftAfterBin binAlgo slotImpl p₀ r hr val bit)
      have haft : liftAfterBin binAlgo slotImpl p₀ r hr val bit =
          .readSlot r hr1 bit (slotImpl.ops.initRead p₀) := by simp [liftAfterBin, hr1, hbit]
      refine ⟨hI.withProc ps' fun p => by
        by_cases hpp : p = p₀
        · rw [hpp]; dsimp only [ps']; rw [liftState_update_self, haft]
          exact ⟨⟨p₀, hdec_cfg⟩, ⟨p₀, hwit_p'⟩, fun r₁ hr₁ => hprev_r r₁ (Nat.lt_succ_of_le hr₁),
            slotImpl.readOut_init p₀, hrgt⟩
        · dsimp only [ps']; rw [liftState_update_ne _ _ _ hpp]; exact hI.proc_inv p⟩
  · obtain ⟨out, hout_eq, hv_out⟩ := liftAfterBin_valid hA hI p₀ hr hv ⟨p₀, hwit_p'⟩ hdec_cfg hr1
    let ps' := Function.update C.procState p₀ (liftAfterBin binAlgo slotImpl p₀ r hr val bit)
    refine ⟨hI.withProc ps' fun p => by
      by_cases hpp : p = p₀
      · rw [hpp]; dsimp only [ps']; rw [liftState_update_self, hout_eq]
        exact ⟨hv_out, fun r₁ => hprev_r r₁ (by have := r₁.isLt; omega)⟩
      · dsimp only [ps']; rw [liftState_update_ne _ _ _ hpp]; exact hI.proc_inv p⟩

private lemma liftInv_after_readSlot_val {n m c d : ℕ} {hm : 2 ≤ m} {binObj : Fin c → ObjSpec}
    {slotObj : ObjSpec} {binAlgo : DetAlgo n c binObj Bool Bool}
    {slotImpl : DesignatedSlotImpl n (Fin m) d slotObj} (hA : binAlgo.SolvesOFBinaryConsensus)
    {inp : Fin n → Fin m} {C : DetConfig (liftConsensusAlgo n m c d hm binAlgo slotImpl)}
    (hI : LiftInv inp C) (p₀ : Fin n) {r : ℕ} (hr1 : r + 1 < Nat.clog 2 m)
    {bit : Bool} {rs : slotImpl.ops.RState} (hps : C.procState p₀ = .readSlot r hr1 bit rs)
    {v : Fin m} (hv_succ : ValidRoundVal binAlgo inp hI.binCfg (r + 1) v) :
    let ps' := Function.update C.procState p₀ (liftEnterRound binAlgo slotImpl p₀ (r + 1) hr1 v)
    Nonempty (LiftInv inp { C with procState := ps' }) := by
  rcases (hps ▸ hI.proc_inv p₀) with ⟨_, _, hprev_le, _, hrgt⟩
  exact liftInv_enterRound hA hI p₀ hr1 v hv_succ (hrgt ⟨r + 1, hr1⟩ (by show r < r + 1; omega))
    (fun r₁ h => hprev_le r₁ (by omega)) (fun r' h => hrgt r' (by omega))

private lemma liftInv_step {n m c d : ℕ} {hm : 2 ≤ m} {binObj : Fin c → ObjSpec}
    {slotObj : ObjSpec} {binAlgo : DetAlgo n c binObj Bool Bool}
    {slotImpl : DesignatedSlotImpl n (Fin m) d slotObj} (hA : binAlgo.SolvesOFBinaryConsensus)
    {inp : Fin n → Fin m} {C : DetConfig (liftConsensusAlgo n m c d hm binAlgo slotImpl)}
    (hI : LiftInv inp C) (p₀ : Fin n) :
    Nonempty (LiftInv inp ((liftConsensusAlgo n m c d hm binAlgo slotImpl).step C p₀)) := by
  let A := liftConsensusAlgo n m c d hm binAlgo slotImpl
  change Nonempty (LiftInv inp (A.step C p₀))
  let k := Nat.clog 2 m
  have hp := hI.proc_inv p₀
  cases hps : C.procState p₀ with
  | done out => rw [show A.step C p₀ = C by simp [A, DetAlgo.step, liftConsensusAlgo, hps]; rfl]; exact ⟨hI⟩
  | writeSlot r hr val ws =>
    rcases (hps ▸ hp) with ⟨hv, hval_ws, hdone_ws, hw_none, hprev, hrgt⟩
    let r_s : Fin (k - 1) := ⟨r, Nat.lt_sub_of_add_lt hr⟩
    let b₀ : Bool := natBit val.val r
    let P : Fin m → Prop := fun v => ValidRoundVal binAlgo inp hI.binCfg r v ∧ natBit v.val r = b₀
    have finish : ∀ (C_m : DetConfig A) (ws' : slotImpl.ops.WState),
        C_m.procState = C.procState →
        (∀ r' i, liftBinMem C_m r' i = (hI.binCfg r').objVal i) →
        (∀ r' b, (r' ≠ r_s ∨ b ≠ b₀) → liftSlotMem C_m r' b = liftSlotMem C r' b) →
        slotImpl.ops.writeVal ws' = val →
        slotImpl.SlotInv P (liftSlotMem C_m r_s b₀) (hI.slotHW r_s b₀ || slotImpl.ops.writeDone ws') →
        let st' := if slotImpl.ops.writeDone ws' then
          .runBin r (Nat.lt_of_succ_lt hr) val (binAlgo.initState p₀ b₀) else .writeSlot r hr val ws'
        Nonempty (LiftInv inp { C_m with procState := Function.update C.procState p₀ st' }) := by
      intro C_m ws' hps_m hbo_m hs_ne hwval hs_eq
      dsimp only
      let hI_m := hI.withSlotMem r_s b₀ (hI.slotHW r_s b₀ || slotImpl.ops.writeDone ws')
        hps_m hbo_m hs_eq hs_ne (fun h => by simp [h]) hprev
      by_cases hdw : slotImpl.ops.writeDone ws' = false
      · simp only [hdw, Bool.false_eq_true, ↓reduceIte]
        rw [← hps_m]
        let ps_w : Fin n → (liftConsensusAlgo n m c d hm binAlgo slotImpl).State :=
          Function.update C_m.procState p₀ (.writeSlot r hr val ws')
        refine ⟨hI_m.withProc ps_w fun p => by
          by_cases hpp : p = p₀
          · subst hpp; dsimp only [ps_w]; rw [liftState_update_self]
            exact ⟨hv, hwval, hdw, hw_none, hprev, hrgt⟩
          · dsimp only [ps_w]; rw [liftState_update_ne _ _ _ hpp]; exact hI_m.proc_inv p⟩
      · have hdwT : slotImpl.ops.writeDone ws' = true := Bool.eq_true_of_not_eq_false hdw
        simp only [hdwT, ↓reduceIte]
        let ps_run : Fin n → (liftConsensusAlgo n m c d hm binAlgo slotImpl).State :=
          Function.update C_m.procState p₀
            (LiftPhase.runBin r (Nat.lt_of_succ_lt hr) val (binAlgo.initState p₀ (natBit val.val r)))
        let ps_b : Fin n → (liftConsensusAlgo n m c d hm binAlgo slotImpl).State :=
          Function.update C.procState p₀
            (LiftPhase.runBin r (Nat.lt_of_succ_lt hr) val (binAlgo.initState p₀ b₀))
        rw [show ({ C_m with procState := ps_b } : DetConfig (liftConsensusAlgo n m c d hm binAlgo slotImpl)) =
          { procState := ps_run, objVal := C_m.objVal } from by simp [ps_b, ps_run, hps_m, b₀]]
        exact liftInv_enterRunBin hA hI_m p₀ r (Nat.lt_of_succ_lt hr) val hv hw_none hprev hrgt
          (fun q _ => hI_m.proc_inv q) (fun _ => by
            simp only [hI_m, LiftInv.withSlotMem, r_s, b₀, hdwT, Bool.or_true, Function.update_self])
    cases hact : slotImpl.ops.nextWriteAct p₀ ws with
    | none =>
      let ws' := slotImpl.ops.stepWriteLocal p₀ ws
      let ps_n := Function.update C.procState p₀ (if slotImpl.ops.writeDone ws' then
        LiftPhase.runBin r (Nat.lt_of_succ_lt hr) val (binAlgo.initState p₀ b₀) else LiftPhase.writeSlot r hr val ws')
      rw [show A.step C p₀ = { C with procState := ps_n } by
        simp [A, DetAlgo.step, liftConsensusAlgo, hps, hdone_ws, hact, ws', b₀, ps_n]]
      exact finish C ws' rfl hI.bin_obj (fun _ _ _ => rfl) (by rw [slotImpl.writeVal_local, hval_ws])
        (slotImpl.slotInv_write_local (P := P) (by rw [hval_ws]; exact ⟨hv, rfl⟩) (hI.slot_inv r_s b₀))
    | some act =>
      rcases act with ⟨j, op⟩; let o := liftSlotIdx k c d r_s b₀ j
      have hSpec := liftObjSpec_slot k c d binObj slotObj r_s b₀ j
      let res := (liftObjSpec k c d binObj slotObj o).spec (C.objVal o) (castOp hSpec.symm op)
      let resS := slotObj.spec (liftSlotMem C r_s b₀ j) op
      have hRes1 := (obj_spec_cast hSpec (C.objVal o) op).1; have hRes2 := (obj_spec_cast hSpec (C.objVal o) op).2
      let ws' := slotImpl.ops.stepWriteObj p₀ ws j resS.2
      let C_m : DetConfig A := { procState := C.procState, objVal := Function.update C.objVal o res.1 }
      have hMem := liftSlotMem_update_slot C C.procState r_s b₀ j res.1
      let ps_obj : Fin n → (liftConsensusAlgo n m c d hm binAlgo slotImpl).State :=
        Function.update C.procState p₀ (A.stepObj p₀ (.writeSlot r hr val ws) o res.2)
      have hna : A.nextAct p₀ (.writeSlot r hr val ws) = some ⟨o, castOp hSpec.symm op⟩ := by
        dsimp only [A, liftConsensusAlgo]; rw [hdone_ws]; simp only [Bool.false_eq_true, ↓reduceIte, hact]; rfl
      have hC' : A.step C p₀ = { C_m with procState := ps_obj } := by
        unfold DetAlgo.step; rw [hps, show A.decided (.writeSlot r hr val ws) = none from rfl, hna]; rfl
      have hObj_step : A.stepObj p₀ (.writeSlot r hr val ws) o res.2 = if slotImpl.ops.writeDone ws' then
          .runBin r (Nat.lt_of_succ_lt hr) val (binAlgo.initState p₀ b₀) else .writeSlot r hr val ws' := by
        dsimp only [A, liftConsensusAlgo]; rw [hact]; dsimp only [o, k, r_s, b₀, ws']
        simp only [↓reduceDIte]; rw [show castResp _ res.2 = resS.2 from hRes2]
      rw [hC']; dsimp only [ps_obj]; rw [hObj_step]
      have hsInv := slotImpl.slotInv_write_obj (P := P) (by rw [hval_ws]; exact ⟨hv, rfl⟩) (hI.slot_inv r_s b₀) hact
      dsimp only at hsInv
      have hsMem_eq : liftSlotMem C_m r_s b₀ = Function.update (liftSlotMem C r_s b₀) j resS.1 :=
        hMem.1.trans (by rw [hRes1]; rfl)
      rw [← hsMem_eq] at hsInv
      exact finish C_m ws' rfl (fun r' i => by rw [hMem.2.2 r' i]; exact hI.bin_obj r' i)
        hMem.2.1 (by rw [slotImpl.writeVal_obj, hval_ws]) hsInv
  | runBin r hr val bs =>
    rcases (hps ▸ hp) with ⟨hv, hwit_p, hbs_eq, hprev, hrgt⟩
    let j₀ : Fin k := ⟨r, hr⟩
    cases hdec : binAlgo.decided bs with
    | some bit =>
      let ps' := Function.update C.procState p₀ (liftAfterBin binAlgo slotImpl p₀ r hr val bit)
      rw [show A.step C p₀ = { C with procState := ps' } by simp [A, DetAlgo.step, liftConsensusAlgo, hps, hdec, ps']]
      exact liftAfterBin_inv hA hI p₀ hr hps hdec
    | none =>
      let C_bin' := binAlgo.step (hI.binCfg j₀) p₀
      let binCfg' := Function.update hI.binCfg j₀ C_bin'
      let binSched' := Function.update hI.binSched j₀ (hI.binSched j₀ ++ [p₀])
      have hexec' : C_bin' = binAlgo.exec (binAlgo.initConfig (hI.binInp j₀)) (hI.binSched j₀ ++ [p₀]) := by
        rw [binAlgo.exec_append, DetAlgo.exec_cons, DetAlgo.exec_nil, ← hI.bin_exec j₀]
      have hvr_upd : ∀ {r' : ℕ} {v : Fin m}, ValidRoundVal binAlgo inp hI.binCfg r' v →
          ValidRoundVal binAlgo inp binCfg' r' v :=
        fun hv' => validRoundVal_step_other hA inp hI.binCfg (liftInv_bin_reach hI) j₀ p₀ hv'
      have hrun_mid : ∀ {bs' : binAlgo.State} {C_obj : DetConfig A},
          C_obj.procState = C.procState →
          (∀ i, liftBinMem C_obj j₀ i = C_bin'.objVal i) →
          (∀ r' i, r' ≠ j₀ → liftBinMem C_obj r' i = liftBinMem C r' i) →
          (∀ r' b, liftSlotMem C_obj r' b = liftSlotMem C r' b) →
          bs' = C_bin'.procState p₀ →
          let ps_m := Function.update C.procState p₀ (.runBin r hr val bs')
          Nonempty (LiftInv inp { C_obj with procState := ps_m }) := by
        intro bs' C_obj hps_eq hbo_eq hbo_ne hso_eq hbs'_eq
        dsimp only
        refine ⟨{ hI with
          binCfg := binCfg', binSched := binSched'
          bin_exec := fun r' => by
            by_cases hr' : r' = j₀
            · subst hr'; simp only [binCfg', binSched', Function.update_self]; exact hexec'
            · simp only [binCfg', binSched', Function.update_of_ne hr']; exact hI.bin_exec r'
          bin_obj := fun r' i => by
            change liftBinMem C_obj r' i = (binCfg' r').objVal i
            by_cases hr' : r' = j₀
            · subst hr'; simp only [binCfg', Function.update_self]; exact hbo_eq i
            · simp only [binCfg', Function.update_of_ne hr']; rw [hbo_ne r' i hr']; exact hI.bin_obj r' i
          unentered := fun r' q hq => by
            by_cases hr' : r' = j₀
            · subst hr'; have hqp : q ≠ p₀ := fun h => by subst h; rw [hwit_p] at hq; cases hq
              have hun := hI.unentered j₀ q hq
              simp only [binCfg', binSched', Function.update_self]
              exact ⟨by simp [hun.1, hqp], by rw [binAlgo.step_procState_ne _ p₀ hqp, hun.2]⟩
            · simp only [binCfg', binSched', Function.update_of_ne hr']; exact hI.unentered r' q hq
          witness_valid := fun r' q v hq => hvr_upd (hI.witness_valid r' q v hq)
          slot_inv := fun r' b => by
            change slotImpl.SlotInv _ (liftSlotMem C_obj r' b) (hI.slotHW r' b)
            rw [hso_eq r' b]
            exact slotImpl.slotInv_mono (fun v ⟨hv', hb⟩ => ⟨hvr_upd hv', hb⟩) (hI.slot_inv r' b)
          slot_unwritten := fun r' b r₁ hlt hall => by
            change liftSlotMem C_obj r' b = _ ∧ _; rw [hso_eq r' b]; exact hI.slot_unwritten r' b r₁ hlt hall
          proc_inv := fun p => by
            by_cases hpp : p = p₀
            · rw [hpp]; dsimp only; rw [liftState_update_self]
              refine ⟨hvr_upd hv, hwit_p, ?_, hprev, hrgt⟩
              rw [show (⟨r, hr⟩ : Fin k) = j₀ from rfl]; simp only [binCfg', Function.update_self]; exact hbs'_eq
            · dsimp only; rw [liftState_update_ne _ _ _ hpp]
              have hq := hI.proc_inv p
              cases hqp : C.procState p with
              | writeSlot _ _ _ _ =>
                rw [hqp] at hq
                exact ⟨hvr_upd hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2⟩
              | runBin r' hr' _ _ =>
                rw [hqp] at hq; refine ⟨hvr_upd hq.1, hq.2.1, ?_, hq.2.2.2.1, hq.2.2.2.2⟩
                by_cases hr'j : (⟨r', hr'⟩ : Fin k) = j₀
                · rw [hr'j]; simp only [binCfg', Function.update_self]
                  rw [binAlgo.step_procState_ne _ p₀ hpp, ← hr'j]; exact hq.2.2.1
                · simp only [binCfg', Function.update_of_ne hr'j]; exact hq.2.2.1
              | readSlot r' hr' _ _ =>
                rw [hqp] at hq; refine ⟨?_, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2⟩
                rcases hq.1 with ⟨p_b, hp_b⟩
                by_cases hr'j : (⟨r', Nat.lt_of_succ_lt hr'⟩ : Fin k) = j₀
                · rw [hr'j]; simp only [binCfg', Function.update_self]
                  exact ⟨p_b, binAlgo.step_decided_mono _ p₀ (hr'j ▸ hp_b)⟩
                · simp only [binCfg', Function.update_of_ne hr'j]; exact ⟨p_b, hp_b⟩
              | done _ => rw [hqp] at hq; exact ⟨hvr_upd hq.1, hq.2⟩ }⟩
      have hfin_bin : ∀ (C_obj : DetConfig A) (bs' : binAlgo.State),
          Nonempty (LiftInv inp { C_obj with procState := Function.update C.procState p₀ (.runBin r hr val bs') }) →
          C_obj.procState = C.procState →
          let ps_n := Function.update C.procState p₀ (liftBinStepNext binAlgo slotImpl p₀ r hr val bs')
          Nonempty (LiftInv inp { C_obj with procState := ps_n }) := by
        rintro C_obj bs' ⟨hI_mid⟩ hps_eq
        dsimp only
        cases hdec' : binAlgo.decided bs' with
        | none =>
          have hns : liftBinStepNext binAlgo slotImpl p₀ r hr val bs' = .runBin r hr val bs' := by
            simp [liftBinStepNext, hdec']
          simpa only [hns] using ⟨hI_mid⟩
        | some bit =>
          have hns : liftBinStepNext binAlgo slotImpl p₀ r hr val bs' =
              liftAfterBin binAlgo slotImpl p₀ r hr val bit := by
            simp [liftBinStepNext, hdec']
          let C_mid : DetConfig A := { C_obj with procState := Function.update C.procState p₀ (.runBin r hr val bs') }
          let ps_step := Function.update C.procState p₀ (liftBinStepNext binAlgo slotImpl p₀ r hr val bs')
          let ps_after := Function.update C_mid.procState p₀ (liftAfterBin binAlgo slotImpl p₀ r hr val bit)
          have hcon : ({ C_obj with procState := ps_step } : DetConfig A) =
              { C_mid with procState := ps_after } := by
            congr 1; funext q; by_cases hqp : q = p₀
            · subst hqp; simp [C_mid, ps_step, ps_after, hns, Function.update]; rfl
            · simp [C_mid, ps_step, ps_after, hns, Function.update, hqp]
          rw [hcon]
          exact liftAfterBin_inv hA hI_mid p₀ hr
            (by dsimp only [C_mid, A, liftConsensusAlgo]; rw [Function.update_self]) hdec'
      cases hact : binAlgo.nextAct p₀ bs with
      | none =>
        have hna : A.nextAct p₀ (C.procState p₀) = none := by simp [A, liftConsensusAlgo, hps, hdec, hact]
        let bs' := binAlgo.stepLocal p₀ bs
        let ps_n := Function.update C.procState p₀ (liftBinStepNext binAlgo slotImpl p₀ r hr val bs')
        rw [show A.step C p₀ = { C with procState := ps_n } by
          simp [A, DetAlgo.step, liftConsensusAlgo, hps, hdec, hact, bs', ps_n]]
        have hdec' : binAlgo.decided ((hI.binCfg j₀).procState p₀) = none := hbs_eq ▸ hdec
        have hact' : binAlgo.nextAct p₀ ((hI.binCfg j₀).procState p₀) = none := hbs_eq ▸ hact
        exact hfin_bin C bs' (hrun_mid rfl (fun i => by
          rw [hI.bin_obj j₀ i]; simp [C_bin', DetAlgo.step, hdec', hact'])
          (fun _ _ _ => rfl) (fun _ _ => rfl)
          (by simp [C_bin', DetAlgo.step, hdec', hact', bs', j₀, k, hbs_eq])) rfl
      | some act =>
        rcases act with ⟨i, op⟩
        let o := liftBinIdx k c d j₀ i
        have hBin := liftObjSpec_bin k c d binObj slotObj j₀ i
        let res := (liftObjSpec k c d binObj slotObj o).spec (C.objVal o) (castOp hBin.symm op)
        let resB := (binObj i).spec ((hI.binCfg j₀).objVal i) op
        have hRes1 : castDom hBin res.1 = resB.1 := by
          dsimp only [resB]; rw [← hI.bin_obj j₀ i]; exact (obj_spec_cast hBin _ op).1
        have hR2 : castResp hBin res.2 = resB.2 := by
          dsimp only [resB]; rw [← hI.bin_obj j₀ i]; exact (obj_spec_cast hBin _ op).2
        let bs' := binAlgo.stepObj p₀ bs i resB.2
        let C_obj : DetConfig A := { procState := C.procState, objVal := Function.update C.objVal o res.1 }
        have hMem := liftBinMem_update_bin C C.procState j₀ i res.1
        have hdec' : binAlgo.decided ((hI.binCfg j₀).procState p₀) = none := hbs_eq ▸ hdec
        have hact' : binAlgo.nextAct p₀ ((hI.binCfg j₀).procState p₀) = some ⟨i, op⟩ := hbs_eq ▸ hact
        let ps_o : Fin n → (liftConsensusAlgo n m c d hm binAlgo slotImpl).State :=
          Function.update C.procState p₀ (A.stepObj p₀ (.runBin r hr val bs) o res.2)
        have hna : A.nextAct p₀ (.runBin r hr val bs) = some ⟨o, castOp hBin.symm op⟩ := by
          dsimp only [A, liftConsensusAlgo]; rw [hdec, hact]
        have hC' : A.step C p₀ = { C_obj with procState := ps_o } := by
          unfold DetAlgo.step; rw [hps]
          rw [show A.decided (.runBin r hr val bs) = none from rfl, hna]; rfl
        have hObj_step : A.stepObj p₀ (.runBin r hr val bs) o res.2 =
            liftBinStepNext binAlgo slotImpl p₀ r hr val bs' := by
          dsimp only [A, liftConsensusAlgo]; rw [hact]; dsimp only [o, k, j₀, bs']
          simp only [↓reduceDIte]
          rw [show castResp _ res.2 = resB.2 from hR2]
        rw [hC']; dsimp only [ps_o]; rw [hObj_step]
        exact hfin_bin C_obj bs' (hrun_mid rfl (fun i' => by
          by_cases hii : i' = i
          · subst hii
            rw [hMem.1, hRes1]; simp [C_bin', DetAlgo.step, hdec', hact', resB]
          · rw [hMem.2.2.1 i' hii, hI.bin_obj j₀ i']
            simp [C_bin', DetAlgo.step, hdec', hact']
            exact fun h => absurd h hii)
          hMem.2.1 hMem.2.2.2 (by simp [C_bin', DetAlgo.step, hdec', hact', bs', resB, hbs_eq, j₀, k])) rfl
  | readSlot r hr bit rs =>
    rcases (hps ▸ hp) with ⟨hdec_r, hwit_r, hprev_le, hro_none, hrgt⟩
    let r_s : Fin (k - 1) := ⟨r, Nat.lt_sub_of_add_lt hr⟩
    have hhw : hI.slotHW r_s bit = true := liftInv_slot_hw_of_decided hA hI r hr hdec_r hwit_r
    let P : Fin m → Prop := fun v => ValidRoundVal binAlgo inp hI.binCfg r v ∧ natBit v.val r = bit
    have hsInv_true : slotImpl.SlotInv P (liftSlotMem C r_s bit) true := by simpa [hhw] using hI.slot_inv r_s bit
    have finish_read : ∀ (C_m : DetConfig A) (rs' : slotImpl.ops.RState),
        C_m.procState = C.procState →
        ∀ (hI_m : LiftInv inp C_m), hI_m.binCfg = hI.binCfg → hI_m.witness = hI.witness →
        (∀ v, slotImpl.ops.readOut rs' = some v → P v) →
        Nonempty (LiftInv inp {
          objVal := C_m.objVal
          procState := Function.update C.procState p₀ (match slotImpl.ops.readOut rs' with
            | none => .readSlot r hr bit rs' | some v => liftEnterRound binAlgo slotImpl p₀ (r + 1) hr v) }) := by
      intro C_m rs' hps_m hI_m hcfg_m hwit_m hv_read
      cases hro' : slotImpl.ops.readOut rs' with
      | none =>
        rw [← hps_m]
        let ps_r : Fin n → (liftConsensusAlgo n m c d hm binAlgo slotImpl).State :=
          Function.update C_m.procState p₀ (.readSlot r hr bit rs')
        refine ⟨hI_m.withProc ps_r fun p => by
          by_cases hpp : p = p₀
          · subst hpp; dsimp only [ps_r]; rw [liftState_update_self]
            exact ⟨hcfg_m ▸ hdec_r, hwit_m ▸ hwit_r, fun r₁ hr₁ => hwit_m ▸ hprev_le r₁ hr₁, hro',
              fun r' hr' => hwit_m ▸ hrgt r' hr'⟩
          · dsimp only [ps_r]; rw [liftState_update_ne _ _ _ hpp]; exact hI_m.proc_inv p⟩
      | some v =>
        have hv_bit := hv_read v hro'; rcases hdec_r with ⟨p_b, hp_b⟩
        rw [← hps_m]
        exact liftInv_after_readSlot_val hA hI_m p₀ hr (by rw [hps_m, hps]) (by
          simpa [hcfg_m] using validRoundVal_succ hA (liftInv_bin_reach hI) (Nat.lt_of_succ_lt hr)
            hv_bit.1 (hv_bit.2 ▸ hp_b))
    cases hact : slotImpl.ops.nextReadAct p₀ rs with
    | none =>
      let rs' := slotImpl.ops.stepReadLocal p₀ rs
      let ps_n := Function.update C.procState p₀ (match slotImpl.ops.readOut rs' with
        | none => .readSlot r hr bit rs' | some v => liftEnterRound binAlgo slotImpl p₀ (r + 1) hr v)
      rw [show A.step C p₀ = { C with procState := ps_n } by
        simp [A, DetAlgo.step, liftConsensusAlgo, hps, hro_none, hact, rs', ps_n]
        cases slotImpl.ops.readOut (slotImpl.ops.stepReadLocal p₀ rs) <;> rfl]
      exact finish_read C rs' rfl hI rfl rfl (slotImpl.slotInv_read_local hsInv_true hro_none)
    | some act =>
      rcases act with ⟨j, op⟩; let o := liftSlotIdx k c d r_s bit j
      have hSpec := liftObjSpec_slot k c d binObj slotObj r_s bit j
      let res := (liftObjSpec k c d binObj slotObj o).spec (C.objVal o) (castOp hSpec.symm op)
      let resS := slotObj.spec (liftSlotMem C r_s bit j) op
      have hRes1 := (obj_spec_cast hSpec (C.objVal o) op).1; have hRes2 := (obj_spec_cast hSpec (C.objVal o) op).2
      let rs' := slotImpl.ops.stepReadObj p₀ rs j resS.2
      let C_m : DetConfig A := { procState := C.procState, objVal := Function.update C.objVal o res.1 }
      have hMem := liftSlotMem_update_slot C C.procState r_s bit j res.1
      have hsObj := slotImpl.slotInv_read_obj hsInv_true hact; dsimp only at hsObj
      have hsInv' : slotImpl.SlotInv P (liftSlotMem C_m r_s bit) true := by
        rw [hMem.1.trans (by rw [hRes1])]; exact hsObj.1
      let hI_m : LiftInv inp C_m := hI.withSlotMem r_s bit true rfl
        (fun r' i => by rw [hMem.2.2 r' i]; exact hI.bin_obj r' i)
        hsInv' hMem.2.1 (fun _ => rfl) (fun r₁ hr₁ => hprev_le r₁ (Nat.le_of_lt hr₁))
      let ps_o : Fin n → (liftConsensusAlgo n m c d hm binAlgo slotImpl).State :=
        Function.update C.procState p₀ (A.stepObj p₀ (.readSlot r hr bit rs) o res.2)
      have hna : A.nextAct p₀ (.readSlot r hr bit rs) = some ⟨o, castOp hSpec.symm op⟩ := by
        dsimp only [A, liftConsensusAlgo]; rw [hro_none, hact]
      have hC' : A.step C p₀ = { C_m with procState := ps_o } := by
        unfold DetAlgo.step; rw [hps, show A.decided (.readSlot r hr bit rs) = none from rfl, hna]; rfl
      have hObj_step : A.stepObj p₀ (.readSlot r hr bit rs) o res.2 =
          match slotImpl.ops.readOut rs' with
          | none => .readSlot r hr bit rs' | some v => liftEnterRound binAlgo slotImpl p₀ (r + 1) hr v := by
        dsimp only [A, liftConsensusAlgo]; rw [hact]; dsimp only [o, k, r_s, rs']; simp only [↓reduceDIte]
        rw [show castResp _ res.2 = resS.2 from hRes2]
        cases slotImpl.ops.readOut (slotImpl.ops.stepReadObj p₀ rs j resS.2) <;> rfl
      rw [hC']; dsimp only [ps_o]; rw [hObj_step]
      exact finish_read C_m rs' rfl hI_m rfl rfl (fun v hv => hsObj.2 v (by simpa [rs', resS] using hv))

private lemma liftInv_exec {n m c d : ℕ} {hm : 2 ≤ m} {binObj : Fin c → ObjSpec}
    {slotObj : ObjSpec} {binAlgo : DetAlgo n c binObj Bool Bool}
    {slotImpl : DesignatedSlotImpl n (Fin m) d slotObj} (hA : binAlgo.SolvesOFBinaryConsensus)
    (inp : Fin n → Fin m) (α : List (Fin n)) :
    Nonempty (LiftInv inp ((liftConsensusAlgo n m c d hm binAlgo slotImpl).exec
      ((liftConsensusAlgo n m c d hm binAlgo slotImpl).initConfig inp) α)) := by
  suffices h : ∀ C, Nonempty (LiftInv inp C) →
      Nonempty (LiftInv inp ((liftConsensusAlgo n m c d hm binAlgo slotImpl).exec C α)) from
    h _ (liftInv_init hm binAlgo slotImpl inp)
  induction α with
  | nil => intro C hC; simpa [DetAlgo.exec_nil] using hC
  | cons q α ih => intro C ⟨hC⟩; rw [DetAlgo.exec_cons]; exact ih _ (liftInv_step hA hC q)

private lemma lift_writeSlot_solo {n m c d : ℕ} {hm : 2 ≤ m} {binObj : Fin c → ObjSpec}
    {slotObj : ObjSpec} {binAlgo : DetAlgo n c binObj Bool Bool}
    {slotImpl : DesignatedSlotImpl n (Fin m) d slotObj}
    (p : Fin n) {r : ℕ} (hr : r + 1 < Nat.clog 2 m) (val : Fin m) :
    ∀ t (C : DetConfig (liftConsensusAlgo n m c d hm binAlgo slotImpl)) (ws : slotImpl.ops.WState),
      C.procState p = .writeSlot r hr val ws →
      let st := (slotImpl.ops.writeStep p)^[t] (ws, liftSlotMem C ⟨r, Nat.lt_sub_of_add_lt hr⟩ (natBit val.val r))
      (∃ t' ≤ t, ((liftConsensusAlgo n m c d hm binAlgo slotImpl).exec C (List.replicate t' p)).procState p =
        .runBin r (Nat.lt_of_succ_lt hr) val (binAlgo.initState p (natBit val.val r))) ∨
      (((liftConsensusAlgo n m c d hm binAlgo slotImpl).exec C (List.replicate t p)).procState p =
        .writeSlot r hr val st.1 ∧
        liftSlotMem ((liftConsensusAlgo n m c d hm binAlgo slotImpl).exec C (List.replicate t p))
          ⟨r, Nat.lt_sub_of_add_lt hr⟩ (natBit val.val r) = st.2) := by
  intro t; induction t with
  | zero => intro C ws hps; exact Or.inr ⟨by simpa using hps, rfl⟩
  | succ t ih =>
    intro C ws hps; let A := liftConsensusAlgo n m c d hm binAlgo slotImpl
    let r_s : Fin (Nat.clog 2 m - 1) := ⟨r, Nat.lt_sub_of_add_lt hr⟩; let b₀ := natBit val.val r
    by_cases hdone : slotImpl.ops.writeDone ws = true
    · exact Or.inl ⟨1, by omega, by
        rw [List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil]
        simp [DetAlgo.step, liftConsensusAlgo, hps, hdone]⟩
    · have hdF : slotImpl.ops.writeDone ws = false := Bool.eq_false_of_not_eq_true hdone
      let C₁ := A.step C p
      have hstep : (∃ ws₁, C₁.procState p = .writeSlot r hr val ws₁ ∧
          (ws₁, liftSlotMem C₁ r_s b₀) = slotImpl.ops.writeStep p (ws, liftSlotMem C r_s b₀)) ∨
          C₁.procState p = .runBin r (Nat.lt_of_succ_lt hr) val (binAlgo.initState p b₀) := by
        cases hact : slotImpl.ops.nextWriteAct p ws with
        | none =>
          let ws₁ := slotImpl.ops.stepWriteLocal p ws
          have hc1 : C₁ = { C with procState := Function.update C.procState p (A.stepLocal p (C.procState p)) } := by
            simp [C₁, A, DetAlgo.step, liftConsensusAlgo, hps, hdF, hact]
          by_cases hdw₁ : slotImpl.ops.writeDone ws₁ = false
          · exact Or.inl ⟨ws₁, by simp [hc1, A, liftConsensusAlgo, hps, hdF, hdw₁, ws₁],
              by rw [hc1]; simp [SlotOps.writeStep, hdF, hact, ws₁]; rfl⟩
          · exact Or.inr (by simp [hc1, A, liftConsensusAlgo, hps, hdF, Bool.eq_true_of_not_eq_false hdw₁, ws₁, b₀])
        | some act =>
          rcases act with ⟨j, op⟩; let k := Nat.clog 2 m; let o := liftSlotIdx k c d r_s b₀ j
          have hSpec := liftObjSpec_slot k c d binObj slotObj r_s b₀ j
          let res := (liftObjSpec k c d binObj slotObj o).spec (C.objVal o) (castOp hSpec.symm op)
          let resS := slotObj.spec (liftSlotMem C r_s b₀ j) op
          have hRes1 := (obj_spec_cast hSpec (C.objVal o) op).1; have hRes2 := (obj_spec_cast hSpec (C.objVal o) op).2
          let ws₁ := slotImpl.ops.stepWriteObj p ws j resS.2
          let ps₁ := Function.update C.procState p (A.stepObj p (.writeSlot r hr val ws) o res.2)
          have hna : A.nextAct p (.writeSlot r hr val ws) = some ⟨o, castOp hSpec.symm op⟩ := by
            dsimp only [A, liftConsensusAlgo]; rw [hdF]; simp only [Bool.false_eq_true, ↓reduceIte, hact]; rfl
          have hc1 : C₁ = { procState := ps₁, objVal := Function.update C.objVal o res.1 } := by
            dsimp only [C₁, ps₁]; unfold DetAlgo.step; rw [hps]
            rw [show A.decided (.writeSlot r hr val ws) = none from rfl, hna]; rfl
          have hobj_w : A.stepObj p (.writeSlot r hr val ws) o res.2 = if slotImpl.ops.writeDone ws₁ then
              .runBin r (Nat.lt_of_succ_lt hr) val (binAlgo.initState p b₀) else .writeSlot r hr val ws₁ := by
            dsimp only [A, liftConsensusAlgo]; rw [hact]; dsimp only [o, k, r_s, b₀, ws₁]
            simp only [↓reduceDIte]; rw [show castResp _ res.2 = resS.2 from hRes2]
          by_cases hdw₁ : slotImpl.ops.writeDone ws₁ = false
          · exact Or.inl ⟨ws₁, by rw [hc1]; dsimp only [ps₁]; rw [Function.update_self, hobj_w]; simp [hdw₁]; rfl, by
              simp [SlotOps.writeStep, hdF, hact, ws₁, resS]
              have hR1 : castDom hSpec res.1 = (slotObj.spec (liftSlotMem C r_s b₀ j) op).1 := hRes1
              rw [hc1]; dsimp only [o, k]
              simpa [r_s, b₀, ← hR1] using (liftSlotMem_update_slot C ps₁ r_s b₀ j res.1).1⟩
          · exact Or.inr (by
              rw [hc1]; dsimp only [ps₁]; rw [Function.update_self, hobj_w]
              simp [Bool.eq_true_of_not_eq_false hdw₁, b₀]; rfl)
      rcases hstep with ⟨ws₁, hc1_ps, hstep_eq⟩ | hc1_run
      · rcases ih C₁ ws₁ hc1_ps with ⟨t', ht', hrun⟩ | ⟨hend_ps, hend_mem⟩
        · exact Or.inl ⟨t' + 1, by omega, by rw [List.replicate_succ, DetAlgo.exec_cons]; exact hrun⟩
        · exact Or.inr ⟨by
            rw [List.replicate_succ, DetAlgo.exec_cons, Function.iterate_succ_apply, ← hstep_eq]; exact hend_ps, by
            rw [List.replicate_succ, DetAlgo.exec_cons, Function.iterate_succ_apply, ← hstep_eq]; exact hend_mem⟩
      · exact Or.inl ⟨1, by omega, by rw [List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil]; exact hc1_run⟩

private lemma lift_runBin_solo {n m c d : ℕ} {hm : 2 ≤ m} {binObj : Fin c → ObjSpec}
    {slotObj : ObjSpec} {binAlgo : DetAlgo n c binObj Bool Bool}
    {slotImpl : DesignatedSlotImpl n (Fin m) d slotObj}
    (p : Fin n) {r : ℕ} (hr : r < Nat.clog 2 m) (val : Fin m) :
    ∀ t (C : DetConfig (liftConsensusAlgo n m c d hm binAlgo slotImpl)) (C_b : DetConfig binAlgo),
      C.procState p = .runBin r hr val (C_b.procState p) → (∀ i, liftBinMem C ⟨r, hr⟩ i = C_b.objVal i) →
      (∃ t' ≤ t, ∃ bit,
        ((liftConsensusAlgo n m c d hm binAlgo slotImpl).exec C (List.replicate t' p)).procState p =
          liftAfterBin binAlgo slotImpl p r hr val bit) ∨
      (((liftConsensusAlgo n m c d hm binAlgo slotImpl).exec C (List.replicate t p)).procState p =
        .runBin r hr val ((binAlgo.exec C_b (List.replicate t p)).procState p) ∧
        ∀ i, liftBinMem ((liftConsensusAlgo n m c d hm binAlgo slotImpl).exec C (List.replicate t p))
          ⟨r, hr⟩ i = (binAlgo.exec C_b (List.replicate t p)).objVal i) := by
  intro t; induction t with
  | zero => intro C C_b hps hobj; exact Or.inr ⟨by simpa using hps, fun i => by simpa using hobj i⟩
  | succ t ih =>
    intro C C_b hps hobj
    let A := liftConsensusAlgo n m c d hm binAlgo slotImpl; let j₀ : Fin (Nat.clog 2 m) := ⟨r, hr⟩
    cases hdec : binAlgo.decided (C_b.procState p) with
    | some bit =>
      exact Or.inl ⟨1, by omega, bit, by
        rw [List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil]; simp [DetAlgo.step, liftConsensusAlgo, hps, hdec]⟩
    | none =>
      let C₁ := A.step C p; let C_b1 := binAlgo.step C_b p
      have hC1 : (∀ i, liftBinMem C₁ j₀ i = C_b1.objVal i) ∧
          ((∃ bit, C₁.procState p = liftAfterBin binAlgo slotImpl p r hr val bit) ∨
          C₁.procState p = .runBin r hr val (C_b1.procState p)) := by
        cases hact : binAlgo.nextAct p (C_b.procState p) with
        | none =>
          let bs' := binAlgo.stepLocal p (C_b.procState p)
          have hc1 : C₁ = { C with procState := Function.update C.procState p (A.stepLocal p (C.procState p)) } := by
            simp [C₁, A, DetAlgo.step, liftConsensusAlgo, hps, hdec, hact]
          have hc1_st : C₁.procState p = liftBinStepNext binAlgo slotImpl p r hr val bs' := by
            simp [C₁, A, DetAlgo.step, liftConsensusAlgo, hps, hdec, hact, bs']
          have hbs' : C_b1.procState p = bs' := by simp [C_b1, DetAlgo.step, hdec, hact, bs']
          refine ⟨fun i => by
              rw [hc1]; change liftBinMem C j₀ i = _; rw [hobj i]; simp [C_b1, DetAlgo.step, hdec, hact], ?_⟩
          cases hdec' : binAlgo.decided bs' with
          | none => exact Or.inr (by rw [hbs', hc1_st]; simp [liftBinStepNext, hdec']; rfl)
          | some bit => exact Or.inl ⟨bit, by rw [hc1_st]; simp [liftBinStepNext, hdec']; rfl⟩
        | some act =>
          rcases act with ⟨i₀, op⟩; let o := liftBinIdx (Nat.clog 2 m) c d j₀ i₀
          have hBin := liftObjSpec_bin (Nat.clog 2 m) c d binObj slotObj j₀ i₀
          let res := (liftObjSpec (Nat.clog 2 m) c d binObj slotObj o).spec (C.objVal o) (castOp hBin.symm op)
          have hRes1 : castDom hBin res.1 = ((binObj i₀).spec (C_b.objVal i₀) op).1 := by
            rw [← hobj i₀]; exact (obj_spec_cast hBin _ op).1
          have hRes2 : castResp hBin res.2 = ((binObj i₀).spec (C_b.objVal i₀) op).2 := by
            rw [← hobj i₀]; exact (obj_spec_cast hBin _ op).2
          let bs' := binAlgo.stepObj p (C_b.procState p) i₀ ((binObj i₀).spec (C_b.objVal i₀) op).2
          let ps₁ := Function.update C.procState p (A.stepObj p (.runBin r hr val (C_b.procState p)) o res.2)
          have hna : A.nextAct p (.runBin r hr val (C_b.procState p)) = some ⟨o, castOp hBin.symm op⟩ := by
            dsimp only [A, liftConsensusAlgo]; rw [hdec, hact]
          have hc1 : C₁ = { procState := ps₁, objVal := Function.update C.objVal o res.1 } := by
            dsimp only [C₁, ps₁]; unfold DetAlgo.step; rw [hps]
            rw [show A.decided (.runBin r hr val (C_b.procState p)) = none from rfl, hna]; rfl
          have hMem := liftBinMem_update_bin C ps₁ j₀ i₀ res.1
          have hc1_st : C₁.procState p = liftBinStepNext binAlgo slotImpl p r hr val bs' := by
            rw [hc1]; dsimp only [ps₁, A, liftConsensusAlgo]; rw [Function.update_self, hact]
            dsimp only [o, j₀, bs']; simp only [↓reduceDIte]
            rw [show castResp _ res.2 = ((binObj i₀).spec (C_b.objVal i₀) op).2 from hRes2]
          have hbs' : C_b1.procState p = bs' := by simp [C_b1, DetAlgo.step, hdec, hact, bs']
          refine ⟨fun i => by
            by_cases hii : i = i₀
            · subst hii; rw [hc1, hMem.1, hRes1]; simp [C_b1, DetAlgo.step, hdec, hact]
            · rw [hc1, hMem.2.2.1 i hii, hobj i]; simp [C_b1, DetAlgo.step, hdec, hact]
              exact fun h => absurd h hii, ?_⟩
          cases hdec' : binAlgo.decided bs' with
          | none => exact Or.inr (by rw [hbs', hc1_st]; simp [liftBinStepNext, hdec']; rfl)
          | some bit => exact Or.inl ⟨bit, by rw [hc1_st]; simp [liftBinStepNext, hdec']; rfl⟩
      rcases hC1.2 with ⟨bit, hc1_aft⟩ | hc1_run
      · exact Or.inl ⟨1, by omega, bit, by rw [List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil]; exact hc1_aft⟩
      · rcases ih C₁ C_b1 hc1_run hC1.1 with ⟨t', ht', bit, haft⟩ | ⟨hend_ps, hend_mem⟩
        · exact Or.inl ⟨t' + 1, by omega, bit, by rw [List.replicate_succ, DetAlgo.exec_cons]; exact haft⟩
        · exact Or.inr ⟨(by rw [List.replicate_succ, DetAlgo.exec_cons, DetAlgo.exec_cons]; exact hend_ps), fun i => by
            rw [List.replicate_succ, DetAlgo.exec_cons, DetAlgo.exec_cons]; exact hend_mem i⟩

private lemma lift_readSlot_solo {n m c d : ℕ} {hm : 2 ≤ m} {binObj : Fin c → ObjSpec}
    {slotObj : ObjSpec} {binAlgo : DetAlgo n c binObj Bool Bool}
    {slotImpl : DesignatedSlotImpl n (Fin m) d slotObj}
    (p : Fin n) {r : ℕ} (hr1 : r + 1 < Nat.clog 2 m) (bit : Bool) :
    ∀ t (C : DetConfig (liftConsensusAlgo n m c d hm binAlgo slotImpl)) (rs : slotImpl.ops.RState),
      C.procState p = .readSlot r hr1 bit rs →
      let st := (slotImpl.ops.readStep p)^[t] (rs, liftSlotMem C ⟨r, Nat.lt_sub_of_add_lt hr1⟩ bit)
      (∃ t' ≤ t, ∃ v : Fin m,
        ((liftConsensusAlgo n m c d hm binAlgo slotImpl).exec C (List.replicate t' p)).procState p =
          liftEnterRound binAlgo slotImpl p (r + 1) hr1 v) ∨
      (((liftConsensusAlgo n m c d hm binAlgo slotImpl).exec C (List.replicate t p)).procState p =
        .readSlot r hr1 bit st.1 ∧
        liftSlotMem ((liftConsensusAlgo n m c d hm binAlgo slotImpl).exec C (List.replicate t p))
          ⟨r, Nat.lt_sub_of_add_lt hr1⟩ bit = st.2) := by
  intro t; induction t with
  | zero => intro C rs hps; exact Or.inr ⟨by simpa using hps, rfl⟩
  | succ t ih =>
    intro C rs hps
    let A := liftConsensusAlgo n m c d hm binAlgo slotImpl
    let r_s : Fin (Nat.clog 2 m - 1) := ⟨r, Nat.lt_sub_of_add_lt hr1⟩
    cases hro : slotImpl.ops.readOut rs with
    | some v =>
      exact Or.inl ⟨1, by omega, v, by
        rw [List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil]; simp [DetAlgo.step, liftConsensusAlgo, hps, hro]⟩
    | none =>
      let C₁ := A.step C p
      have hstep : (∃ rs₁, C₁.procState p = .readSlot r hr1 bit rs₁ ∧
          (rs₁, liftSlotMem C₁ r_s bit) = slotImpl.ops.readStep p (rs, liftSlotMem C r_s bit)) ∨
          (∃ v, C₁.procState p = liftEnterRound binAlgo slotImpl p (r + 1) hr1 v) := by
        cases hact : slotImpl.ops.nextReadAct p rs with
        | none =>
          let rs₁ := slotImpl.ops.stepReadLocal p rs
          have hc1 : C₁ = { C with procState := Function.update C.procState p (A.stepLocal p (C.procState p)) } := by
            simp [C₁, A, DetAlgo.step, liftConsensusAlgo, hps, hro, hact]
          cases hro₁ : slotImpl.ops.readOut rs₁ with
          | none => exact Or.inl ⟨rs₁, by simp [hc1, A, liftConsensusAlgo, hps, hro, hro₁, rs₁],
              by rw [hc1]; simp [SlotOps.readStep, hro, hact, rs₁]; rfl⟩
          | some v => exact Or.inr ⟨v, by simp [hc1, A, liftConsensusAlgo, hps, hro, hro₁, rs₁]⟩
        | some act =>
          rcases act with ⟨j, op⟩
          let k := Nat.clog 2 m; let o := liftSlotIdx k c d r_s bit j
          have hSpec := liftObjSpec_slot k c d binObj slotObj r_s bit j
          let res := (liftObjSpec k c d binObj slotObj o).spec (C.objVal o) (castOp hSpec.symm op)
          let resS := slotObj.spec (liftSlotMem C r_s bit j) op
          have hRes1 := (obj_spec_cast hSpec (C.objVal o) op).1
          have hRes2 := (obj_spec_cast hSpec (C.objVal o) op).2
          let rs₁ := slotImpl.ops.stepReadObj p rs j resS.2
          let ps₁ := Function.update C.procState p (A.stepObj p (.readSlot r hr1 bit rs) o res.2)
          have hna : A.nextAct p (.readSlot r hr1 bit rs) = some ⟨o, castOp hSpec.symm op⟩ := by
            dsimp only [A, liftConsensusAlgo]; rw [hro, hact]
          have hc1 : C₁ = { procState := ps₁, objVal := Function.update C.objVal o res.1 } := by
            dsimp only [C₁]; unfold DetAlgo.step; rw [hps]
            rw [show A.decided (.readSlot r hr1 bit rs) = none from rfl, hna]; rfl
          have hobj_r : A.stepObj p (.readSlot r hr1 bit rs) o res.2 =
              match slotImpl.ops.readOut rs₁ with
              | some v => liftEnterRound binAlgo slotImpl p (r + 1) hr1 v
              | none => .readSlot r hr1 bit rs₁ := by
            dsimp only [A, liftConsensusAlgo]; rw [hact]; dsimp only [o, k, r_s, rs₁]
            simp only [↓reduceDIte]
            rw [show castResp _ res.2 = resS.2 from hRes2]
          cases hro₁ : slotImpl.ops.readOut rs₁ with
          | none =>
            refine Or.inl ⟨rs₁, ?_, ?_⟩
            · rw [hc1]; dsimp only [ps₁]; rw [Function.update_self, hobj_r, hro₁]
            · simp [SlotOps.readStep, hro, hact, rs₁, resS]
              have hR1 : castDom hSpec res.1 = (slotObj.spec (liftSlotMem C r_s bit j) op).1 := hRes1
              rw [hc1]; dsimp only [o, k]
              simpa [r_s, ← hR1] using (liftSlotMem_update_slot C ps₁ r_s bit j res.1).1
          | some v =>
            exact Or.inr ⟨v, by
              rw [hc1]; dsimp only [ps₁]; rw [Function.update_self, hobj_r, hro₁]⟩
      rcases hstep with ⟨rs₁, hc1_ps, hstep_eq⟩ | ⟨v, hc1_ent⟩
      · rcases ih C₁ rs₁ hc1_ps with ⟨t', ht', v, hent⟩ | ⟨hend_ps, hend_mem⟩
        · exact Or.inl ⟨t' + 1, by omega, v, by rw [List.replicate_succ, DetAlgo.exec_cons]; exact hent⟩
        · exact Or.inr ⟨by
            rw [List.replicate_succ, DetAlgo.exec_cons, Function.iterate_succ_apply, ← hstep_eq]; exact hend_ps, by
            rw [List.replicate_succ, DetAlgo.exec_cons, Function.iterate_succ_apply, ← hstep_eq]; exact hend_mem⟩
      · exact Or.inl ⟨1, by omega, v, by rw [List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil]; exact hc1_ent⟩

/-- `liftConsensusAlgo` solves obstruction-free `m`-valued consensus (`Lemma 5.2`). -/
theorem liftConsensusAlgo_solvesOFConsensus {n m c d : ℕ} (hm : 2 ≤ m) {binObj : Fin c → ObjSpec}
    {slotObj : ObjSpec} (binAlgo : DetAlgo n c binObj Bool Bool)
    (slotImpl : DesignatedSlotImpl n (Fin m) d slotObj) (hA : binAlgo.SolvesOFBinaryConsensus) :
    SolvesOFConsensus (liftConsensusAlgo n m c d hm binAlgo slotImpl) := by
  let A := liftConsensusAlgo n m c d hm binAlgo slotImpl
  have h_done : ∀ {C : DetConfig A} {q out}, A.decided (C.procState q) = some out → C.procState q = .done out := by
    intro C q out hq; cases hst : C.procState q with
    | writeSlot _ _ _ _ | runBin _ _ _ _ | readSlot _ _ _ _ =>
      exfalso; rw [hst] at hq; simp [A, liftConsensusAlgo] at hq
    | done v => rw [hst] at hq; simp [A, liftConsensusAlgo] at hq; exact congrArg _ hq
  refine ⟨fun inp α => ?_, fun inp α p out hdec => ?_, fun C hC p => ?_⟩
  · by_cases hne : (A.decidedSet (A.exec (A.initConfig inp) α)).Nonempty
    · obtain ⟨u, hu⟩ := hne; rw [A.mem_decidedSet_iff] at hu; rcases hu with ⟨p_u, hpu⟩
      obtain ⟨hI⟩ := liftInv_exec hA inp α
      have hv_u := (h_done hpu ▸ hI.proc_inv p_u).1
      have hsub : A.decidedSet (A.exec (A.initConfig inp) α) ⊆ {u} := fun v hv => Finset.mem_singleton.mpr (by
        rw [A.mem_decidedSet_iff] at hv; rcases hv with ⟨p_v, hpv⟩
        have hv_v := (h_done hpv ▸ hI.proc_inv p_v).1
        have hpow := Nat.le_pow_clog (by decide : 1 < 2) m
        exact Fin.ext (natBit_eq_of_all_lt (Nat.clog 2 m) v.val u.val
          (lt_of_lt_of_le v.isLt hpow) (lt_of_lt_of_le u.isLt hpow) fun j hj => by
            obtain ⟨⟨q, hq⟩, _⟩ := hv_u.2 j hj hj; exact (hv_v.2 j hj hj).2 q _ hq))
      exact le_trans (Finset.card_le_card hsub) (by simp)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
  · obtain ⟨hI⟩ := liftInv_exec hA inp α; exact (h_done hdec ▸ hI.proc_inv p).1.1
  · rcases hC with ⟨inp, α, rfl⟩; obtain ⟨hI⟩ := liftInv_exec hA inp α
    have hrem : ∀ (rem : ℕ) (C' : DetConfig A), LiftInv inp C' →
        (match C'.procState p with
        | .writeSlot r _ _ _ | .runBin r _ _ _ | .readSlot r _ _ _ => Nat.clog 2 m - r ≤ rem | .done _ => True) →
        ∃ t : ℕ, (A.decided ((A.exec C' (List.replicate t p)).procState p)).isSome := by
      intro rem; induction rem with
      | zero =>
        intro C' _ hle; cases hps : C'.procState p with
        | writeSlot _ hr _ _ | runBin _ hr _ _ | readSlot _ hr _ _ => rw [hps] at hle; omega
        | done _ => exact ⟨0, by rw [List.replicate_zero, DetAlgo.exec_nil, hps]; simp [A, liftConsensusAlgo]⟩
      | succ rem ih =>
        have h_exec_lift : ∀ C' t', LiftInv inp C' → LiftInv inp (A.exec C' (List.replicate t' p)) :=
          fun C' t' hI' => by
            induction t' generalizing C' with
            | zero => simpa using hI'
            | succ t' iht =>
              rw [List.replicate_succ, DetAlgo.exec_cons]; exact iht _ (Classical.choice (liftInv_step hA hI' p))
        have h_enter_ih : ∀ (C' : DetConfig A) (t₁ : ℕ) (hI' : LiftInv inp C') {r1} (hr1 : r1 < Nat.clog 2 m) v,
            (A.exec C' (List.replicate t₁ p)).procState p = liftEnterRound binAlgo slotImpl p r1 hr1 v →
            Nat.clog 2 m - r1 ≤ rem →
            ∃ t : ℕ, (A.decided ((A.exec C' (List.replicate t p)).procState p)).isSome := by
          intro C' t₁ hI' r1 hr1 v hv hle
          obtain ⟨t₂, ht₂⟩ := ih _ (h_exec_lift C' t₁ hI') (by
            rw [hv]; by_cases hr2 : r1 + 1 < Nat.clog 2 m <;> simp [liftEnterRound, hr2] <;> omega)
          exact ⟨t₁ + t₂, by rw [List.replicate_add, A.exec_append]; exact ht₂⟩
        have h_from_read : ∀ (C' : DetConfig A) (hI' : LiftInv inp C') {r : ℕ}
            (hr1 : r + 1 < Nat.clog 2 m) {bit : Bool} {rs : slotImpl.ops.RState},
            C'.procState p = .readSlot r hr1 bit rs → Nat.clog 2 m - r ≤ rem + 1 →
            ∃ t : ℕ, (A.decided ((A.exec C' (List.replicate t p)).procState p)).isSome := by
          intro C' hI' r hr1 bit rs hps hle
          rcases (hps ▸ hI'.proc_inv p) with ⟨hdec_r, hwit_r, _, _, _⟩
          have hhw := liftInv_slot_hw_of_decided hA hI' r hr1 hdec_r hwit_r
          let r_s : Fin (Nat.clog 2 m - 1) := ⟨r, Nat.lt_sub_of_add_lt hr1⟩
          obtain ⟨t₀, ht₀⟩ := slotImpl.read_solo_term _ p rs (liftSlotMem C' r_s bit)
            (by simpa [r_s, hhw] using hI'.slot_inv r_s bit)
          rcases lift_readSlot_solo p hr1 bit t₀ C' rs hps with ⟨t₁, _, v, hv⟩ | ⟨hend_ps, _⟩
          · exact h_enter_ih C' t₁ hI' hr1 v hv (by omega)
          · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ht₀
            exact h_enter_ih C' (t₀ + 1) hI' hr1 v (by
              rw [List.replicate_add, A.exec_append, List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil]
              unfold DetAlgo.step; rw [hend_ps]; simp [A, liftConsensusAlgo, hv, r_s]) (by omega)
        have h_from_run : ∀ (C' : DetConfig A) (hI' : LiftInv inp C') {r : ℕ}
            (hr : r < Nat.clog 2 m) {val : Fin m} {bs : binAlgo.State},
            C'.procState p = .runBin r hr val bs → Nat.clog 2 m - r ≤ rem + 1 →
            ∃ t : ℕ, (A.decided ((A.exec C' (List.replicate t p)).procState p)).isSome := by
          intro C' hI' r hr val bs hps hle
          have hp' := hps ▸ hI'.proc_inv p
          obtain ⟨t₀, ht₀⟩ := hA.obstructionFree (hI'.binCfg ⟨r, hr⟩) (liftInv_bin_reach hI' ⟨r, hr⟩) p
          obtain ⟨t₁, bit, hbit⟩ : ∃ t₁ bit, (A.exec C' (List.replicate t₁ p)).procState p =
              liftAfterBin binAlgo slotImpl p r hr val bit := by
            rcases lift_runBin_solo p hr val t₀ C' (hI'.binCfg ⟨r, hr⟩) (by rw [hps, hp'.2.2.1])
                (hI'.bin_obj ⟨r, hr⟩) with ⟨t₁, _, bit, hbit⟩ | ⟨hend_ps, _⟩
            · exact ⟨t₁, bit, hbit⟩
            · obtain ⟨bit, hbit⟩ := Option.isSome_iff_exists.mp ht₀
              exact ⟨t₀ + 1, bit, by
                rw [List.replicate_add, A.exec_append, List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil]
                unfold DetAlgo.step; rw [hend_ps]; simp [A, liftConsensusAlgo, hbit]⟩
          let C'' := A.exec C' (List.replicate t₁ p); have hI'' := h_exec_lift C' t₁ hI'
          by_cases hr1 : r + 1 < Nat.clog 2 m
          · by_cases hb : bit == natBit val.val r
            · exact h_enter_ih C' t₁ hI' hr1 val
                (by rw [hbit]; unfold liftAfterBin; simp only [hr1, ↓reduceDIte, hb, ↓reduceIte]; rfl) (by omega)
            · have hread : C''.procState p = .readSlot r hr1 bit (slotImpl.ops.initRead p) := by
                rw [hbit]; unfold liftAfterBin; simp only [hr1, ↓reduceDIte, hb, Bool.false_eq_true, ↓reduceIte]; rfl
              obtain ⟨t₂, ht₂⟩ := h_from_read C'' hI'' hr1 hread hle
              exact ⟨t₁ + t₂, by rw [List.replicate_add, A.exec_append]; exact ht₂⟩
          · obtain ⟨out, hout⟩ : ∃ out, C''.procState p = .done out := by
              rw [hbit]; unfold liftAfterBin; simp only [hr1, ↓reduceDIte]; split_ifs <;> exact ⟨_, rfl⟩
            exact ⟨t₁, by
              rw [show (A.exec C' (List.replicate t₁ p)).procState p = C''.procState p from rfl, hout]
              simp [A, liftConsensusAlgo]⟩
        intro C' hI' hle
        cases hps : C'.procState p with
        | done _ => exact ⟨0, by rw [List.replicate_zero, DetAlgo.exec_nil, hps]; simp [A, liftConsensusAlgo]⟩
        | readSlot r hr1 _ _ => exact h_from_read C' hI' hr1 hps (by rw [hps] at hle; exact hle)
        | runBin r hr _ _ => exact h_from_run C' hI' hr hps (by rw [hps] at hle; exact hle)
        | writeSlot r hr val ws =>
          have hp' := hps ▸ hI'.proc_inv p
          let r_s : Fin (Nat.clog 2 m - 1) := ⟨r, Nat.lt_sub_of_add_lt hr⟩; let b₀ := natBit val.val r
          obtain ⟨t₀, ht₀⟩ := slotImpl.write_solo_term _ p ws (liftSlotMem C' r_s b₀) (hI'.slotHW r_s b₀)
            (by rw [hp'.2.1]; exact ⟨hp'.1, rfl⟩) (hI'.slot_inv r_s b₀)
          obtain ⟨t₁, hrun⟩ : ∃ t₁, (A.exec C' (List.replicate t₁ p)).procState p =
              .runBin r (Nat.lt_of_succ_lt hr) val (binAlgo.initState p b₀) := by
            rcases lift_writeSlot_solo p hr val t₀ C' ws hps with ⟨t₁, _, hrun⟩ | ⟨hend_ps, _⟩
            · exact ⟨t₁, hrun⟩
            · exact ⟨t₀ + 1, by
                rw [List.replicate_add, A.exec_append, List.replicate_one, DetAlgo.exec_cons, DetAlgo.exec_nil]
                unfold DetAlgo.step; rw [hend_ps]; simp [A, liftConsensusAlgo, ht₀, r_s, b₀]⟩
          obtain ⟨t₂, ht₂⟩ := h_from_run _ (h_exec_lift C' t₁ hI') (Nat.lt_of_succ_lt hr) hrun
            (by rw [hps] at hle; exact hle)
          exact ⟨t₁ + t₂, by rw [List.replicate_add, A.exec_append]; exact ht₂⟩
    exact hrem (Nat.clog 2 m) _ hI (by cases (A.exec (A.initConfig inp) α).procState p <;> simp)

/-- **Lemma 5.2 (Bit-by-bit round lifting):** Given an `n`-process obstruction-free binary consensus
algorithm over `c` objects (`binObj`) and an obstruction-free designated `Fin m`-valued slot
implementation over `d` objects (`slotObj`), `n` processes can solve obstruction-free `m`-valued
consensus using `(c + 2 * d) * ⌈log₂ m⌉ - 2 * d` objects (or `0` when `m = 1`). -/
theorem lemma52_binary_to_m_valued_lift (n m c d : ℕ) (hm : 1 ≤ m) {binObj : Fin c → ObjSpec}
    {slotObj : ObjSpec} (binAlgo : DetAlgo n c binObj Bool Bool)
    (slotImpl : DesignatedSlotImpl n (Fin m) d slotObj) (hA : binAlgo.SolvesOFBinaryConsensus) :
    ∃ algo : DetAlgo n ((c + 2 * d) * Nat.clog 2 m - 2 * d)
      (liftObjSpec (Nat.clog 2 m) c d binObj slotObj) (Fin m) (Fin m),
      SolvesOFConsensus algo := by
  by_cases hm1 : m = 1
  · subst hm1
    let A0 : DetAlgo n ((c + 2 * d) * Nat.clog 2 1 - 2 * d)
        (liftObjSpec (Nat.clog 2 1) c d binObj slotObj) (Fin 1) (Fin 1) :=
      { State := Fin 1, initState := fun _ v => v, decided := fun v => some v
        nextAct := fun _ _ => none, stepLocal := fun _ v => v, stepObj := fun _ v _ _ => v
        stepLocal_decided_mono := fun _ _ _ hv => hv, stepObj_decided_mono := fun _ _ _ _ _ hv => hv }
    refine ⟨A0, ⟨fun inp α => ?_, fun inp α p v _ => ⟨p, by simp [Fin.eq_zero (inp p), Fin.eq_zero v]⟩,
      fun C _ p => ⟨0, by simp [A0]⟩⟩⟩
    exact le_trans (Finset.card_le_one.mpr (fun a _ b _ => by rw [Fin.eq_zero a, Fin.eq_zero b])) (by simp)
  · exact ⟨liftConsensusAlgo n m c d (by omega) binAlgo slotImpl,
      liftConsensusAlgo_solvesOFConsensus (by omega) binAlgo slotImpl hA⟩

/-- Recast a deterministic algorithm along a pointwise equality of shared-object specs. -/
def recastDetAlgo {n s : ℕ} {obj₁ obj₂ : Fin s → ObjSpec} {Inp Out : Type}
    (A : DetAlgo n s obj₁ Inp Out) (hObj : ∀ i, obj₁ i = obj₂ i) :
    DetAlgo n s obj₂ Inp Out where
  State := A.State
  initState := A.initState
  decided := A.decided
  nextAct := fun p st => match A.nextAct p st with | none => none | some ⟨i, op⟩ => some ⟨i, castOp (hObj i) op⟩
  stepLocal := A.stepLocal
  stepObj := fun p st i resp => A.stepObj p st i (castResp (hObj i).symm resp)
  stepLocal_decided_mono := A.stepLocal_decided_mono
  stepObj_decided_mono := fun p st i _ v hv => A.stepObj_decided_mono p st i _ v hv

private lemma castObj_spec_eq {o₁ o₂ : ObjSpec} (h : o₁ = o₂) (d : o₁.Dom) (op : o₁.Op) :
    o₂.spec (castDom h d) (castOp h op) =
      (castDom h (o₁.spec d op).1, castResp h (o₁.spec d op).2) ∧
    castResp h.symm (castResp h (o₁.spec d op).2) = (o₁.spec d op).2 := by
  cases h; exact ⟨rfl, rfl⟩

private lemma recastDetAlgo_solvesOFConsensus {n s : ℕ} {obj₁ obj₂ : Fin s → ObjSpec}
    {Val : Type} [DecidableEq Val] {A : DetAlgo n s obj₁ Val Val} (hObj : ∀ i, obj₁ i = obj₂ i)
    (hA : SolvesOFConsensus A) : SolvesOFConsensus (recastDetAlgo A hObj) := by
  let castCfg : DetConfig A → DetConfig (recastDetAlgo A hObj) := fun C =>
    { procState := C.procState, objVal := fun i => castDom (hObj i) (C.objVal i) }
  have hInit : ∀ inp, (recastDetAlgo A hObj).initConfig inp = castCfg (A.initConfig inp) := fun inp => by
    unfold DetAlgo.initConfig recastDetAlgo; simp only [castCfg]; congr 1
    exact funext fun i => (castDom_init (hObj i)).symm
  have hStep : ∀ C p, (recastDetAlgo A hObj).step (castCfg C) p = castCfg (A.step C p) := fun C p => by
    unfold DetAlgo.step recastDetAlgo; dsimp only [castCfg]
    cases hdec : A.decided (C.procState p) with
    | some _ => rfl
    | none =>
      cases hact : A.nextAct p (C.procState p) with
      | none => rfl
      | some act =>
        rcases act with ⟨i, op⟩
        obtain ⟨hspec, hresp⟩ := castObj_spec_eq (hObj i) (C.objVal i) op
        dsimp only; rw [hspec, hresp]; congr 1; exact funext fun j => by
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
  have hExec : ∀ C α, (recastDetAlgo A hObj).exec (castCfg C) α = castCfg (A.exec C α) := fun C α => by
    induction α generalizing C with | nil => rfl | cons p α ih => rw [DetAlgo.exec_cons, hStep, ih, DetAlgo.exec_cons]
  refine ⟨fun inp α => by rw [hInit, hExec]; exact hA.agreement inp α,
    fun inp α p v hv => by rw [hInit, hExec] at hv; exact hA.validity inp α p v hv,
    fun C ⟨inp, α, hC⟩ p => by
      rw [← hC, hInit, hExec]
      obtain ⟨t, ht⟩ := hA.obstructionFree (A.exec (A.initConfig inp) α) ⟨inp, α, rfl⟩ p
      exact ⟨t, by rw [hExec]; exact ht⟩⟩

/-- `MonoCounterSpec n` instantiated over `{read, write, increment}` (`readWriteIncObjSpec`) for
`Theorem 5.3`. -/
def incCounterSpec (n : ℕ) : MonoCounterSpec n where
  obj := readWriteIncObjSpec; rank := id; Valid := fun _ => True
  readOp := .read; incOp := fun _ _ => .inc; respRank := id; readResp := id
  valid_init := trivial; rank_init := rfl; spec_read := fun _ => rfl; respRank_read := fun _ => rfl
  valid_inc := fun _ _ _ _ => trivial; rank_inc_mono := fun _ _ _ _ => Nat.le_succ _
  rank_inc_step := fun _ _ _ _ _ => le_rfl; rank_inc_progress := fun _ _ _ => rfl

private structure IncSlotWState (Val : Type) where
  val : Val
  done : Bool

/-- `1`-location designated-slot operations over `{read, write, increment}` encoding `v : Fin m` as
`v.val + 1 : ℕ` so `0` cleanly distinguishes an unwritten slot. -/
def incSlotOps (n m : ℕ) : SlotOps n (Fin m) 1 readWriteIncObjSpec where
  WState := IncSlotWState (Fin m); RState := Option (Fin m)
  initWrite := fun _ v => ⟨v, false⟩
  nextWriteAct := fun _ ws => if ws.done then none else some ⟨0, .write (ws.val.val + 1)⟩
  stepWriteLocal := fun _ ws => ⟨ws.val, false⟩; stepWriteObj := fun _ ws _ _ => ⟨ws.val, true⟩
  writeDone := fun ws => ws.done; writeVal := fun ws => ws.val
  initRead := fun _ => none
  nextReadAct := fun _ rs => match rs with | none => some ⟨0, .read⟩ | some _ => none
  stepReadLocal := fun _ rs => rs
  stepReadObj := fun _ rs _ resp => match rs with
    | some v => some v
    | none => if resp = 0 then none else if h : resp - 1 < m then some ⟨resp - 1, h⟩ else none
  readOut := id

/-- Verified `1`-location designated slot over `readWriteIncObjSpec` (`Theorem 5.3`). -/
def incSlotImpl (n m : ℕ) : DesignatedSlotImpl n (Fin m) 1 readWriteIncObjSpec where
  ops := incSlotOps n m
  SlotInv := fun P mem hw => if hw then ∃ v : Fin m, mem 0 = v.val + 1 ∧ P v else mem 0 = 0
  readOut_init := fun _ => rfl; readOut_mono_local := fun _ _ _ h => h
  readOut_mono_obj := fun _ s _ _ _ h => by cases s <;> simp_all [incSlotOps]
  writeDone_init := fun _ _ => rfl; writeVal_init := fun _ _ => rfl
  writeVal_local := fun _ _ => rfl; writeVal_obj := fun _ _ _ _ => rfl
  slotInv_init := fun _ => rfl
  slotInv_mono := fun {_ _ _ hw} hp hinv => by
    cases hw; exact hinv; rcases hinv with ⟨v, hv, hpv⟩; exact ⟨v, hv, hp v hpv⟩
  slotInv_write_local := fun {_ _ _ _ _} _ hinv => by simp only [incSlotOps, Bool.or_false]; exact hinv
  slotInv_write_obj := fun {_ _ _ _ s _ _} hp _ hact => by
    dsimp [incSlotOps] at hact ⊢; split_ifs at hact; injection hact with hsig; cases hsig
    dsimp [readWriteIncObjSpec]; simp only [Bool.or_true, ↓reduceIte]; exact ⟨s.val, Function.update_self _ _ _, hp⟩
  slotInv_read_obj := fun {_ _ _ s _ _} hinv hact => by
    dsimp [incSlotOps] at hact ⊢; cases s with
    | some _ => simp at hact
    | none =>
      injection hact with hsig; cases hsig; dsimp [readWriteIncObjSpec]; rcases hinv with ⟨v, hv, hpv⟩
      refine ⟨⟨v, by rw [Function.update_self, hv], hpv⟩, fun w hw => ?_⟩
      rw [hv] at hw; have hlt : v.val + 1 - 1 < m := by omega
      simp only [Nat.succ_ne_zero _, ↓reduceIte, hlt, ↓reduceDIte] at hw
      injection hw with hwe; exact hwe ▸ hpv
  slotInv_read_local := fun {_ _ _ s} _ hnone v hv => by simp [incSlotOps] at hnone hv; rw [hnone] at hv; cases hv
  write_solo_term := fun _ _ s _ _ _ _ => by
    by_cases hd : s.done = true
    · exact ⟨0, by simpa [incSlotOps] using hd⟩
    · exact ⟨1, by simp [SlotOps.writeStep, incSlotOps, Bool.eq_false_of_not_eq_true hd]⟩
  read_solo_term := fun _ _ s _ hinv => by
    cases s with
    | some _ => exact ⟨0, by simp [incSlotOps]⟩
    | none =>
      rcases hinv with ⟨v, hv, _⟩
      exact ⟨1, by simp [SlotOps.readStep, incSlotOps, readWriteIncObjSpec, hv, v.isLt]⟩

/-- **Theorem 5.3 (Exact lifted count):** For all `n ≥ 1` and `m ≥ 1`, `n` processes solve
obstruction-free `m`-valued consensus using `4 * ⌈log₂ m⌉ - 2` (or `0` when `m = 1`)
`{read, write, increment}` locations. -/
theorem theorem53_readWriteInc_exact (n m : ℕ) (hm : 1 ≤ m) :
    ∃ algo : DetAlgo n ((2 + 2 * 1) * Nat.clog 2 m - 2 * 1)
      (fun _ => readWriteIncObjSpec) (Fin m) (Fin m), SolvesOFConsensus algo := by
  obtain ⟨algo, hA⟩ := lemma52_binary_to_m_valued_lift n m 2 1 hm
    (monoPairAlgo (incCounterSpec n)) (incSlotImpl n m)
    (monoPairAlgo_solvesOFBinaryConsensus (incCounterSpec n))
  have hObj : ∀ i : Fin ((2 + 2 * 1) * Nat.clog 2 m - 2 * 1),
      liftObjSpec (Nat.clog 2 m) 2 1 (fun _ => readWriteIncObjSpec) readWriteIncObjSpec i =
        readWriteIncObjSpec := fun i => by dsimp [liftObjSpec]; split_ifs <;> rfl
  exact ⟨recastDetAlgo algo hObj, recastDetAlgo_solvesOFConsensus hObj hA⟩

/-- **Theorem 5.3 (`O(log n)` upper bound):** There exists a uniform constant `C` (`C = 4`) such
that for all `n ≥ 1`, `n` processes solve obstruction-free `n`-valued consensus using at most
`C * ⌈log₂ n⌉` shared `{read, write, increment}` locations. -/
theorem theorem53_readWriteInc_o_log_n :
    ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      ∃ (s : ℕ) (algo : DetAlgo n s (fun _ => readWriteIncObjSpec) (Fin n) (Fin n)),
        s ≤ C * Nat.clog 2 n ∧ SolvesOFConsensus algo := by
  refine ⟨4, fun n hn => ?_⟩
  obtain ⟨algo, hA⟩ := theorem53_readWriteInc_exact n n hn
  exact ⟨(2 + 2 * 1) * Nat.clog 2 n - 2 * 1, algo, by omega, hA⟩

end BoundedSpaceHierarchy

end PNP.EllenGS16MaxRegAndIncTheorem
