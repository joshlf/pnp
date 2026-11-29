/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RRefReflectionCore
import PNP.ResKCoreAndHierarchy
import PNP.ResKSwitchingAndSeparations
import PNP.ResKVerifierCore

/-!
# Garlík Multi-Copy `(k + 1)`-XOR Relativized Reflection Formula & Satisfiable Upper Bound

Constructs Michal Garlík's (*CCC 2024* / `arXiv:2003.10230`) `k`-DNF-hard relativized reflection
formula `garlikRRefKCNF F w k` as a multi-copy `(k + 1)`-XOR relativization `multiCopyRefCNF F r B k`
of Atserias–Müller's `refCNF F r`, together with its constructive polynomial-size `DAGRes` and
`Res(k)` refutations when `F` is satisfiable:

- **Section 1 (Parameters, Variable Codec, & `multiCopyRefCNF` / `garlikRRefKCNF`):**
  Defines `multiCopyVarCount`, round-trip variable decoding `decodeMCSym_encodeMCSym`, owner pairs
  `mcVarOwner : Fin (multiCopyVarCount n m r B k) → Fin r × Fin B`, multi-copy `(k + 1)`-XOR clause
  relativization `mcRelativizeRefClause`, prefix-OR totality chains `mcChainClauses`, and explicit
  polynomial variable-count and clause-size bounds.
- **Section 2 (Satisfiable Upper Bound — `multiCopyRef_sat_dagRes` & `garlikRRefK_sat_poly_bound`):**
  Builds generic `DAGRes` combinators (`resolveXorList`, `elimCopyChain`, `cutPosList`) and proves
  by induction on `u : Fin r` that whenever `F.eval α = true`, `multiCopyRefCNF F r B k` admits an
  explicit polynomial-size `DAGResProof` (hence `ResKProof k` and `resKVerifier k` proof word).
- **Section 3 (Equisatisfiability with `refCNF F r` & Unsatisfiability):**
  Proves `multiCopyRefCNF_unsat_iff` (`CNF.Unsatisfiable (multiCopyRefCNF F r B k) ↔
  CNF.Unsatisfiable (refCNF F r)` for `B > 0`) and `garlikRRefKCNF_unsat` whenever `F` is
  satisfiable (or `refCNF F r` is unsatisfiable).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PNP.ResKGarlikFormulaAndUB

open PNP.SATCertificate
open PNP.FiniteSearch (Formula Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.DAGResolutionWidthSize
open PNP.RRefReflectionCore
open PNP.BussFregePHP
open PNP.ResKCoreAndHierarchy
open PNP.ResKSwitchingAndSeparations (xorBlockClauses xorBlockClauses_spec)
open PNP.ResKVerifierCore

/-! ## Section 1: Parameters, Multi-Copy Variable Codec, & `garlikRRefKCNF` -/

/-- Target index-width threshold `3 * w + k + 3` for the underlying `REF(F, r)` instance. -/
def garlikRefW (w k : Nat) : Nat :=
  3 * w + k + 3

/-- Underlying reflection line count `r = 6 * n * (3 * w + k + 3)`. -/
def garlikR (n w k : Nat) : Nat :=
  6 * n * garlikRefW w k

/-- Number of unlifted payload variables owned by a single `(u, c)` copy slot. -/
def garlikSlotVars (n m r : Nat) : Nat :=
  2 * n + (n + 1) + (m + 1) + 2 * (r + 1)

/-- Total variables (payload plus `P` and `CP` `(k + 1)`-XOR blocks) owned by one `(u, c)` pair. -/
def garlikPairVars (n m r k : Nat) : Nat :=
  garlikSlotVars n m r + 2 * (k + 1)

/-- Upper bound on the number of canonical sub-terms of width `≤ k` on a fixed pair-core of size `≤ k`. -/
def garlikCorePatterns (n m r k : Nat) : Nat :=
  (2 * k * garlikPairVars n m r k + 1) ^ k

/-- Inactive-petal count `2 ^ (k + 1) * (2 * w + k + 4)` guaranteeing `2 ^ (-(2 * w + k + 4))` failure. -/
def garlikP0 (w k : Nat) : Nat :=
  2 ^ (k + 1) * (2 * w + k + 4)

/-- Total pair-sunflower petal threshold `r + p₀ + 1` (at most `r` disjoint petals can be active). -/
def garlikPSun (n w k : Nat) : Nat :=
  garlikR n w k + garlikP0 w k + 1

/-- Erdős–Rado upper bound on the total number of `(u, c)` pairs touched by a plucked `k`-DNF kernel. -/
def garlikKernelPairs (n m w k : Nat) : Nat :=
  k * (garlikPSun n w k * garlikCorePatterns n m (garlikR n w k) k * k + 1) ^ k

/-- Copy-pool size `B = 8 * (r + 1) * (K_pairs + 1)` ensuring active-hit probability `≤ 1 / 8` per index. -/
def garlikCopyCount (n m w k : Nat) : Nat :=
  8 * (garlikR n w k + 1) * (garlikKernelPairs n m w k + 1)

/-- `garlikCopyCount` is always strictly positive (`≥ 8`). -/
theorem garlikCopyCount_pos (n m w k : Nat) : 0 < garlikCopyCount n m w k := by
  dsimp only [garlikCopyCount]
  exact Nat.mul_pos (Nat.mul_pos (by decide : 0 < 8) (Nat.succ_pos _)) (Nat.succ_pos _)

/-- Total number of propositional variables in `multiCopyRefCNF F r B k`. -/
def multiCopyVarCount (n m r B k : Nat) : Nat :=
  B * refVarCount n m r + 2 * (r * B * (k + 1))

/-- Total number of propositional variables in `garlikRRefKCNF F w k`. -/
def garlikVarCount (n m w k : Nat) : Nat :=
  multiCopyVarCount n m (garlikR n w k) (garlikCopyCount n m w k) k

private theorem mul_add_lt_mul {i A j B : Nat} (hi : i < A) (hj : j < B) :
    i * B + j < A * B := by
  calc i * B + j < i * B + B := Nat.add_lt_add_left hj _
    _ = (i + 1) * B := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ A * B := Nat.mul_le_mul_right B hi

private theorem ite_pos_eq {α : Type} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun hn => absurd h hn

private theorem ite_neg_eq {α : Type} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun hp => absurd hp h

/-- Symbolic variable tag for `multiCopyVarCount n m r B k`. -/
inductive MCSym (n m r B k : Nat) where
  | payload (c : Fin B) (x : Fin (refVarCount n m r))
  | pShare (u : Fin r) (c : Fin B) (q : Fin (k + 1))
  | cpShare (u : Fin r) (c : Fin B) (q : Fin (k + 1))
  deriving DecidableEq, Repr

/-- Copy `c` payload variable corresponding to `x : Fin (refVarCount n m r)`. -/
def mcPayloadVar {n m r B k : Nat} (c : Fin B) (x : Fin (refVarCount n m r)) :
    Fin (multiCopyVarCount n m r B k) :=
  ⟨c.val * refVarCount n m r + x.val, by
    have h := mul_add_lt_mul c.isLt x.isLt
    dsimp only [multiCopyVarCount]; omega⟩

/-- Share `q : Fin (k + 1)` of the `(k + 1)`-XOR selector block `P[u, c]`. -/
def mcPVar {n m r B k : Nat} (u : Fin r) (c : Fin B) (q : Fin (k + 1)) :
    Fin (multiCopyVarCount n m r B k) :=
  ⟨B * refVarCount n m r + ((u.val * B + c.val) * (k + 1) + q.val), by
    have huc := mul_add_lt_mul u.isLt c.isLt
    have hq := mul_add_lt_mul huc q.isLt
    dsimp only [multiCopyVarCount]; omega⟩

/-- Share `q : Fin (k + 1)` of the `(k + 1)`-XOR prefix-OR chain block `CP[u, c]`. -/
def mcCPVar {n m r B k : Nat} (u : Fin r) (c : Fin B) (q : Fin (k + 1)) :
    Fin (multiCopyVarCount n m r B k) :=
  ⟨B * refVarCount n m r + r * B * (k + 1) + ((u.val * B + c.val) * (k + 1) + q.val), by
    have huc := mul_add_lt_mul u.isLt c.isLt
    have hq := mul_add_lt_mul huc q.isLt
    dsimp only [multiCopyVarCount]; omega⟩

/-- Encode an `MCSym` tag into `Fin (multiCopyVarCount n m r B k)`. -/
def encodeMCSym {n m r B k : Nat} : MCSym n m r B k → Fin (multiCopyVarCount n m r B k)
  | .payload c x => mcPayloadVar c x
  | .pShare u c q => mcPVar u c q
  | .cpShare u c q => mcCPVar u c q

/-- Decode any `Fin (multiCopyVarCount n m r B k)` back to its unique `MCSym` tag. -/
def decodeMCSym {n m r B k : Nat} (v : Fin (multiCopyVarCount n m r B k)) : MCSym n m r B k :=
  let M_ref := refVarCount n m r
  if h0 : v.val < B * M_ref then
    have hM : 0 < M_ref := by
      rcases Nat.eq_zero_or_pos M_ref with heq | hp
      · rw [heq, Nat.mul_zero] at h0; exact absurd h0 (Nat.not_lt_zero _)
      · exact hp
    .payload ⟨v.val / M_ref, (Nat.div_lt_iff_lt_mul hM).mpr h0⟩
      ⟨v.val % M_ref, Nat.mod_lt _ hM⟩
  else if h1 : v.val < B * M_ref + r * B * (k + 1) then
    let rem := v.val - B * M_ref
    have hrem : rem < r * B * (k + 1) := by dsimp only [rem]; omega
    let uc := rem / (k + 1)
    have huc : uc < r * B := (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mpr hrem
    have hB : 0 < B := by
      rcases Nat.eq_zero_or_pos B with rfl | hp
      · simp at huc
      · exact hp
    .pShare ⟨uc / B, (Nat.div_lt_iff_lt_mul hB).mpr huc⟩
      ⟨uc % B, Nat.mod_lt _ hB⟩
      ⟨rem % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
  else
    let rem := v.val - (B * M_ref + r * B * (k + 1))
    have hrem : rem < r * B * (k + 1) := by
      have hv : v.val < B * M_ref + 2 * (r * B * (k + 1)) := v.isLt
      rw [Nat.two_mul] at hv
      dsimp only [rem]
      omega
    let uc := rem / (k + 1)
    have huc : uc < r * B := (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mpr hrem
    have hB : 0 < B := by
      rcases Nat.eq_zero_or_pos B with rfl | hp
      · simp at huc
      · exact hp
    .cpShare ⟨uc / B, (Nat.div_lt_iff_lt_mul hB).mpr huc⟩
      ⟨uc % B, Nat.mod_lt _ hB⟩
      ⟨rem % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩

/-- Exact round-trip identity `decodeMCSym (encodeMCSym s) = s`. -/
theorem decodeMCSym_encodeMCSym {n m r B k : Nat} (s : MCSym n m r B k) :
    decodeMCSym (encodeMCSym s) = s := by
  cases s with
  | payload c x =>
      have hM : 0 < refVarCount n m r := Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
      have h0 : c.val * refVarCount n m r + x.val < B * refVarCount n m r :=
        mul_add_lt_mul c.isLt x.isLt
      have hdiv : (c.val * refVarCount n m r + x.val) / refVarCount n m r = c.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt x.isLt, Nat.add_zero]
      have hmod : (c.val * refVarCount n m r + x.val) % refVarCount n m r = x.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt x.isLt]
      dsimp only [encodeMCSym, decodeMCSym, mcPayloadVar]
      rw [dite_eq_left_of_eq_true (eq_true h0)]
      congr 1
      · exact Fin.ext hdiv
      · exact Fin.ext hmod
  | pShare u c q =>
      have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
      have huc := mul_add_lt_mul u.isLt c.isLt
      have hq := mul_add_lt_mul huc q.isLt
      let idx := (u.val * B + c.val) * (k + 1) + q.val
      have hn0 : ¬ (B * refVarCount n m r + idx < B * refVarCount n m r) := by omega
      have h1 : B * refVarCount n m r + idx < B * refVarCount n m r + r * B * (k + 1) := by
        dsimp only [idx]; omega
      have hsub : B * refVarCount n m r + idx - B * refVarCount n m r = idx := by omega
      have hdiv1 : idx / (k + 1) = u.val * B + c.val := by
        dsimp only [idx]
        rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos k), Nat.div_eq_of_lt q.isLt, Nat.add_zero]
      have hmod1 : idx % (k + 1) = q.val := by
        dsimp only [idx]
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]
      have hdiv2 : (u.val * B + c.val) / B = u.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
      have hmod2 : (u.val * B + c.val) % B = c.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
      dsimp only [encodeMCSym, decodeMCSym, mcPVar]
      change (if h0 : B * refVarCount n m r + idx < B * refVarCount n m r then _
        else if h1 : B * refVarCount n m r + idx < B * refVarCount n m r + r * B * (k + 1) then _
        else _) = _
      rw [dite_eq_right_of_eq_false (eq_false hn0), dite_eq_left_of_eq_true (eq_true h1)]
      congr 1
      · apply Fin.ext; dsimp only; rw [hsub, hdiv1, hdiv2]
      · apply Fin.ext; dsimp only; rw [hsub, hdiv1, hmod2]
      · apply Fin.ext; dsimp only; rw [hsub, hmod1]
  | cpShare u c q =>
      have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
      have huc := mul_add_lt_mul u.isLt c.isLt
      have hq := mul_add_lt_mul huc q.isLt
      let idx := (u.val * B + c.val) * (k + 1) + q.val
      let base := B * refVarCount n m r + r * B * (k + 1)
      have hn0 : ¬ (base + idx < B * refVarCount n m r) := by dsimp only [base]; omega
      have hn1 : ¬ (base + idx < base) := by omega
      have hsub : base + idx - base = idx := by omega
      have hdiv1 : idx / (k + 1) = u.val * B + c.val := by
        dsimp only [idx]
        rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos k), Nat.div_eq_of_lt q.isLt, Nat.add_zero]
      have hmod1 : idx % (k + 1) = q.val := by
        dsimp only [idx]
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]
      have hdiv2 : (u.val * B + c.val) / B = u.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
      have hmod2 : (u.val * B + c.val) % B = c.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
      dsimp only [encodeMCSym, decodeMCSym, mcCPVar]
      change (if h0 : base + idx < B * refVarCount n m r then _
        else if h1 : base + idx < base then _
        else _) = _
      rw [dite_eq_right_of_eq_false (eq_false hn0), dite_eq_right_of_eq_false (eq_false hn1)]
      congr 1
      · apply Fin.ext; dsimp only; rw [hsub, hdiv1, hdiv2]
      · apply Fin.ext; dsimp only; rw [hsub, hdiv1, hmod2]
      · apply Fin.ext; dsimp only; rw [hsub, hmod1]

/-- Surjectivity of `encodeMCSym`: `encodeMCSym (decodeMCSym v) = v`. -/
theorem encodeMCSym_decodeMCSym {n m r B k : Nat} (v : Fin (multiCopyVarCount n m r B k)) :
    encodeMCSym (decodeMCSym v) = v := by
  dsimp only [decodeMCSym]
  split_ifs with h0 h1
  · dsimp only [encodeMCSym, mcPayloadVar]
    apply Fin.ext; dsimp only
    have hM : 0 < refVarCount n m r := by
      rcases Nat.eq_zero_or_pos (refVarCount n m r) with heq | hp
      · rw [heq, Nat.mul_zero] at h0; exact absurd h0 (Nat.not_lt_zero _)
      · exact hp
    have := Nat.div_add_mod v.val (refVarCount n m r)
    rw [Nat.mul_comm] at this; exact this
  · dsimp only [encodeMCSym, mcPVar]
    apply Fin.ext; dsimp only
    let rem := v.val - B * refVarCount n m r
    let uc := rem / (k + 1)
    have hdiv_uc := Nat.div_add_mod uc B
    have hdiv_rem := Nat.div_add_mod rem (k + 1)
    have h1' : (uc / B * B + uc % B) = uc := by rw [Nat.mul_comm]; exact hdiv_uc
    have h2' : uc * (k + 1) + rem % (k + 1) = rem := by
      dsimp only [uc]; rw [Nat.mul_comm]; exact hdiv_rem
    rw [h1', h2']; dsimp only [rem]; omega
  · dsimp only [encodeMCSym, mcCPVar]
    apply Fin.ext; dsimp only
    let base := B * refVarCount n m r + r * B * (k + 1)
    let rem := v.val - base
    let uc := rem / (k + 1)
    have hdiv_uc := Nat.div_add_mod uc B
    have hdiv_rem := Nat.div_add_mod rem (k + 1)
    have h1' : (uc / B * B + uc % B) = uc := by rw [Nat.mul_comm]; exact hdiv_uc
    have h2' : uc * (k + 1) + rem % (k + 1) = rem := by
      dsimp only [uc]; rw [Nat.mul_comm]; exact hdiv_rem
    rw [h1', h2']; dsimp only [rem, base]; omega

/-- Injectivity of `encodeMCSym`. -/
theorem encodeMCSym_inj {n m r B k : Nat} {a b : MCSym n m r B k}
    (h : encodeMCSym a = encodeMCSym b) : a = b := by
  have hc := congrArg decodeMCSym h
  rwa [decodeMCSym_encodeMCSym, decodeMCSym_encodeMCSym] at hc

/-- Owner `(u, c) : Fin r × Fin B` of any variable in `multiCopyVarCount n m r B k`. -/
def mcVarOwner {n m r B k : Nat} (v : Fin (multiCopyVarCount n m r B k)) : Fin r × Fin B :=
  match decodeMCSym v with
  | .payload c x => (refMentionIndex x, c)
  | .pShare u c _ => (u, c)
  | .cpShare u c _ => (u, c)

/-- List of the `k + 1` share variables for `P[u, c]`. -/
def mcPList (n m r B k : Nat) (u : Fin r) (c : Fin B) :
    List (Fin (multiCopyVarCount n m r B k)) :=
  (List.finRange (k + 1)).map (mcPVar u c)

/-- List of the `k + 1` share variables for `CP[u, c]`. -/
def mcCPList (n m r B k : Nat) (u : Fin r) (c : Fin B) :
    List (Fin (multiCopyVarCount n m r B k)) :=
  (List.finRange (k + 1)).map (mcCPVar u c)

/-- `mcPList` has length `k + 1` and duplicate-free elements. -/
theorem mcPList_spec (n m r B k : Nat) (u : Fin r) (c : Fin B) :
    (mcPList n m r B k u c).length = k + 1 ∧ (mcPList n m r B k u c).Nodup := by
  refine ⟨by simp [mcPList], (List.nodup_finRange (k + 1)).map fun q₁ q₂ h => ?_⟩
  have hinj := encodeMCSym_inj (a := .pShare u c q₁) (b := .pShare u c q₂) h
  injection hinj

/-- `mcCPList` has length `k + 1` and duplicate-free elements. -/
theorem mcCPList_spec (n m r B k : Nat) (u : Fin r) (c : Fin B) :
    (mcCPList n m r B k u c).length = k + 1 ∧ (mcCPList n m r B k u c).Nodup := by
  refine ⟨by simp [mcCPList], (List.nodup_finRange (k + 1)).map fun q₁ q₂ h => ?_⟩
  have hinj := encodeMCSym_inj (a := .cpShare u c q₁) (b := .cpShare u c q₂) h
  injection hinj

/-- Cartesian clause product `A × B ↦ { c₁ ++ c₂ | c₁ ∈ A, c₂ ∈ B }`. -/
def cnfCartAppend {N : Nat} (A B : CNF N) : CNF N :=
  A.flatMap fun c₁ => B.map fun c₂ => c₁ ++ c₂

/-- Semantic characterization of `cnfCartAppend`: evaluates to `A.eval α || B.eval α`. -/
theorem cnfCartAppend_eval {N : Nat} (A B : CNF N) (α : Assignment N) :
    (cnfCartAppend A B).eval α = (A.eval α || B.eval α) := by
  dsimp only [cnfCartAppend, CNF.eval]
  rw [List.all_flatMap]
  cases hB : B.all (fun c₂ => c₂.eval α) with
  | true =>
      rw [Bool.or_true]
      refine List.all_eq_true.mpr fun c₁ _ => ?_
      rw [List.all_map]
      refine List.all_eq_true.mpr fun c₂ hc₂ => ?_
      have h2 := List.all_eq_true.mp hB c₂ hc₂
      dsimp only [Function.comp_def, Clause.eval] at h2 ⊢
      rw [List.any_append, h2, Bool.or_true]
  | false =>
      rw [Bool.or_false]
      obtain ⟨c₂, hc₂, hfalse⟩ := List.all_eq_false.mp hB
      have hc₂f : c₂.eval α = false := Bool.eq_false_iff.mpr hfalse
      apply Bool.eq_iff_iff.mpr
      rw [List.all_eq_true, List.all_eq_true]
      constructor
      · intro h c₁ hc₁
        have h1 := List.all_eq_true.mp (h c₁ hc₁)
        have hm := h1 (c₁ ++ c₂) (List.mem_map_of_mem hc₂)
        dsimp only [Clause.eval] at hm hc₂f ⊢
        rw [List.any_append, hc₂f, Bool.or_false] at hm
        exact hm
      · intro h c₁ hc₁
        rw [List.all_map]
        refine List.all_eq_true.mpr fun c₂' _ => ?_
        have h1 := h c₁ hc₁
        dsimp only [Function.comp_def, Clause.eval] at h1 ⊢
        rw [List.any_append, h1, Bool.true_or]

/-- Semantic parity characterization of `xorBlockClauses zs sgn`. -/
theorem xorBlockClauses_eval {N : Nat} :
    ∀ (zs : List (Fin N)) (sgn : Bool) (α : Assignment N),
      (xorBlockClauses zs sgn).eval α =
        ((zs.foldl (fun b z => xor b (α z)) false) == sgn)
  | [], false, _ => by simp [xorBlockClauses, CNF.eval]
  | [], true, _ => by simp [xorBlockClauses, CNF.eval, Clause.eval]
  | [z], sgn, α => by
      cases sgn <;> cases h : α z <;> simp [xorBlockClauses, CNF.eval, Clause.eval, Lit.eval, h]
  | z :: z₂ :: zs, sgn, α => by
      have ih1 := xorBlockClauses_eval (z₂ :: zs) sgn α
      have ih2 := xorBlockClauses_eval (z₂ :: zs) (!sgn) α
      have hfold_flip : ∀ (xs : List (Fin N)) (init : Bool),
          xs.foldl (fun b x => xor b (α x)) init =
            xor init (xs.foldl (fun b x => xor b (α x)) false) := by
        intro xs
        induction xs with
        | nil => intro init; simp
        | cons x xs' ihx =>
            intro init
            simp only [List.foldl_cons, Bool.false_xor]
            rw [ihx (xor init (α x)), ihx (α x)]
            cases init <;> cases α x <;> cases xs'.foldl (fun b y => xor b (α y)) false <;> rfl
      dsimp only [xorBlockClauses, CNF.eval]
      rw [List.all_append, List.all_map, List.all_map]
      cases hz : α z with
      | true =>
          have hL : (xorBlockClauses (z₂ :: zs) sgn).all
              ((fun c => Clause.eval c α) ∘ fun x => ⟨z, true⟩ :: x) = true :=
            List.all_eq_true.mpr fun c _ => by simp [Clause.eval, Lit.eval, hz]
          have hR : (xorBlockClauses (z₂ :: zs) (!sgn)).all
              ((fun c => Clause.eval c α) ∘ fun x => ⟨z, false⟩ :: x) =
              (xorBlockClauses (z₂ :: zs) (!sgn)).eval α := by
            dsimp only [CNF.eval]
            congr 1; funext c
            simp [Clause.eval, Lit.eval, hz]
          rw [hL, Bool.true_and, hR, ih2]
          conv_rhs => rw [List.foldl_cons, hz, Bool.false_xor, hfold_flip (z₂ :: zs) true]
          cases (z₂ :: zs).foldl (fun b x => xor b (α x)) false <;> cases sgn <;> rfl
      | false =>
          have hR : (xorBlockClauses (z₂ :: zs) (!sgn)).all
              ((fun c => Clause.eval c α) ∘ fun x => ⟨z, false⟩ :: x) = true :=
            List.all_eq_true.mpr fun c _ => by simp [Clause.eval, Lit.eval, hz]
          have hL : (xorBlockClauses (z₂ :: zs) sgn).all
              ((fun c => Clause.eval c α) ∘ fun x => ⟨z, true⟩ :: x) =
              (xorBlockClauses (z₂ :: zs) sgn).eval α := by
            dsimp only [CNF.eval]
            congr 1; funext c
            simp [Clause.eval, Lit.eval, hz]
          rw [hR, Bool.and_true, hL, ih1]
          conv_rhs => rw [List.foldl_cons, hz, Bool.false_xor]

/-- Map a literal of `refCNF F r` into copy `c : Fin B`. -/
def mcLiftLitSingle {n m r B k : Nat} (c : Fin B) (lt : Lit (refVarCount n m r)) :
    Lit (multiCopyVarCount n m r B k) :=
  ⟨mcPayloadVar c lt.var, lt.sign⟩

/-- Map a literal of a 2-index clause `(a, b)` into copy `ca` if its index is `a`, else `cb`. -/
def mcLiftLitPair {n m r B k : Nat} (a : Fin r) (ca cb : Fin B) (lt : Lit (refVarCount n m r)) :
    Lit (multiCopyVarCount n m r B k) :=
  ⟨mcPayloadVar (if refMentionIndex lt.var = a then ca else cb) lt.var, lt.sign⟩

/-- Multi-copy `(k + 1)`-XOR relativization of a single `refCNF F r` clause `cl`. -/
def mcRelativizeRefClause {n m r B k : Nat} (cl : Clause (refVarCount n m r)) :
    CNF (multiCopyVarCount n m r B k) :=
  match refClauseIndices cl with
  | [] => [[]]
  | [u] =>
      (List.finRange B).flatMap fun c =>
        (xorBlockClauses (mcPList n m r B k u c) false).map fun g =>
          g ++ cl.map (mcLiftLitSingle c)
  | [a, b] =>
      (mkPairs B B).flatMap fun cc =>
        (cnfCartAppend
          (xorBlockClauses (mcPList n m r B k a cc.1) false)
          (xorBlockClauses (mcPList n m r B k b cc.2) false)).map fun g =>
          g ++ cl.map (mcLiftLitPair a cc.1 cc.2)
  | _ => []

/-- Prefix-OR chain clauses at index `u : Fin r` asserting `⋁_{c : Fin B} P[u, c]`. -/
def mcChainClauses (n m r B k : Nat) (hB : 0 < B) (u : Fin r) :
    CNF (multiCopyVarCount n m r B k) :=
  let base0 := cnfCartAppend
    (xorBlockClauses (mcCPList n m r B k u ⟨0, hB⟩) false)
    (xorBlockClauses (mcPList n m r B k u ⟨0, hB⟩) true)
  let steps := (List.finRange B).flatMap fun c =>
    if hc : c.val + 1 < B then
      cnfCartAppend
        (cnfCartAppend
          (xorBlockClauses (mcCPList n m r B k u ⟨c.val + 1, hc⟩) false)
          (xorBlockClauses (mcCPList n m r B k u c) true))
        (xorBlockClauses (mcPList n m r B k u ⟨c.val + 1, hc⟩) true)
    else []
  let topC : Fin B := ⟨B - 1, Nat.sub_lt hB Nat.zero_lt_one⟩
  let top := xorBlockClauses (mcCPList n m r B k u topC) true
  base0 ++ steps ++ top

/-- Multi-copy `(k + 1)`-XOR relativized reflection CNF `multiCopyRefCNF F r B k`. -/
def multiCopyRefCNF {n : Nat} (F : CNF n) (r B k : Nat) :
    CNF (multiCopyVarCount n F.length r B k) :=
  if hr : 0 < r then
    if hB : 0 < B then
      ((refCNF F r).flatMap mcRelativizeRefClause) ++
        ((List.finRange r).flatMap (mcChainClauses n F.length r B k hB))
    else [[]]
  else [[]]

/-- **Garlík's `k`-DNF-Hard Relativized Reflection Formula (`garlikRRefKCNF F w k`):**
Instantiates `multiCopyRefCNF` at `r = garlikR n w k` and `B = garlikCopyCount n F.length w k`. -/
def garlikRRefKCNF {n : Nat} (F : CNF n) (w k : Nat) :
    CNF (garlikVarCount n F.length w k) :=
  multiCopyRefCNF F (garlikR n w k) (garlikCopyCount n F.length w k) k

/-! ### Exact Index-Structure of `refCNF F r` Clauses -/

private theorem refMentionIndex_refVarD_local {n m s : Nat} (u : Fin s) (i : Fin n) (b : Bool) :
    refMentionIndex (refVarD (m := m) u i b) = u := by
  simp only [refMentionIndex, rrefMentionIndex, liftRefVar]
  change (decodeRRefSym (encodeRRefSym (RRefSym.d (m := m) u i b))).idx = u
  rw [decodeRRefSym_encodeRRefSym]; rfl

private theorem refMentionIndex_refVarR_local {n m s : Nat} (u : Fin s) (v : Fin (s + 1)) :
    refMentionIndex (refVarR (n := n) (m := m) u v) = u := by
  simp only [refMentionIndex, rrefMentionIndex, liftRefVar]
  change (decodeRRefSym (encodeRRefSym (RRefSym.r (n := n) (m := m) u v))).idx = u
  rw [decodeRRefSym_encodeRRefSym]; rfl

private theorem dedup_const_nonempty {α : Type} [DecidableEq α] (u : α) :
    ∀ {xs : List α}, xs ≠ [] → (∀ x ∈ xs, x = u) → xs.dedup = [u]
  | [], hne, _ => False.elim (hne rfl)
  | x :: xs, _, hall => by
      have hx : x = u := hall x List.mem_cons_self
      cases xs with
      | nil => simp [hx]
      | cons y ys =>
          have ih := dedup_const_nonempty u (List.cons_ne_nil y ys)
            (fun z hz => hall z (List.mem_cons_of_mem _ hz))
          have hmem : x ∈ y :: ys := by
            rw [hx, ← hall y (List.mem_cons_of_mem _ List.mem_cons_self)]
            exact List.mem_cons_self
          rw [List.dedup_cons_of_mem hmem, ih]

/-- Every single-line clause `cl` (`cl ≠ []`, all variables mentioning `u`) has
`refClauseIndices cl = [u]`. -/
theorem refClauseIndices_eq_singleton {n m r : Nat} {cl : Clause (refVarCount n m r)} {u : Fin r}
    (hne : cl ≠ []) (hall : ∀ lt ∈ cl, refMentionIndex lt.var = u) :
    refClauseIndices cl = [u] := by
  dsimp only [refClauseIndices]
  refine dedup_const_nonempty u (fun h => hne (List.map_eq_nil_iff.mp h)) fun x hx => ?_
  obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hx
  exact hall lt hlt

/-- Every clause `cl ∈ refCNF F r` (`0 < r`) has `refClauseIndices cl` of length `1` or `2`. -/
theorem refClauseIndices_mem_refCNF_cases {n : Nat} {F : CNF n} {r : Nat} (hr : 0 < r)
    {cl : Clause (refVarCount n F.length r)} (hcl : cl ∈ refCNF F r) :
    (∃ u : Fin r, refClauseIndices cl = [u]) ∨
    (∃ a b : Fin r, a ≠ b ∧ refClauseIndices cl = [a, b]) := by
  dsimp only [refCNF] at hcl
  rw [dite_eq_left_of_eq_true (eq_true hr)] at hcl
  obtain ⟨kb, _, hblk⟩ := List.mem_flatMap.mp hcl
  have hsingle : ∀ u : Fin r, cl ≠ [] → (∀ lt ∈ cl, refMentionIndex lt.var = u) →
      (∃ u' : Fin r, refClauseIndices cl = [u']) ∨
      (∃ a b : Fin r, a ≠ b ∧ refClauseIndices cl = [a, b]) :=
    fun u hne hall => Or.inl ⟨u, refClauseIndices_eq_singleton hne hall⟩
  have hpair : ∀ u v : Fin r, cl ≠ [] →
      (∃ l₁ ∈ cl, refMentionIndex l₁.var = u) →
      (∃ l₂ ∈ cl, refMentionIndex l₂.var = v) →
      (∀ lt ∈ cl, refMentionIndex lt.var = u ∨ refMentionIndex lt.var = v) →
      (∃ u' : Fin r, refClauseIndices cl = [u']) ∨
      (∃ a b : Fin r, a ≠ b ∧ refClauseIndices cl = [a, b]) := by
    intro u v hne ⟨l₁, hl₁, hm₁⟩ ⟨l₂, hl₂, hm₂⟩ hall
    by_cases huv : u = v
    · subst huv
      exact hsingle u hne fun lt hlt => (hall lt hlt).elim id id
    · right
      have hu_in : u ∈ refClauseIndices cl := refClauseIndices_mem.mpr ⟨l₁, hl₁, hm₁⟩
      have hv_in : v ∈ refClauseIndices cl := refClauseIndices_mem.mpr ⟨l₂, hl₂, hm₂⟩
      have hnd : (refClauseIndices cl).Nodup := List.nodup_dedup _
      have hsub : ∀ w ∈ refClauseIndices cl, w = u ∨ w = v := fun w hw => by
        obtain ⟨lt, hlt, rfl⟩ := refClauseIndices_mem.mp hw
        exact hall lt hlt
      rcases hxs : refClauseIndices cl with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩
      · rw [hxs] at hu_in; cases hu_in
      · rw [hxs] at hu_in hv_in
        rw [List.mem_singleton.mp hu_in, List.mem_singleton.mp hv_in] at huv
        exact False.elim (huv rfl)
      · rw [hxs] at hnd
        exact ⟨a, b, (List.nodup_cons.mp hnd).1 ∘ fun h => List.mem_singleton.mpr h, rfl⟩
      · rw [hxs] at hnd
        have h1 := (List.nodup_cons.mp hnd).1
        have h2 := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
        rcases hsub a (by rw [hxs]; simp) with rfl | rfl <;>
          rcases hsub b (by rw [hxs]; simp) with rfl | rfl <;>
          rcases hsub c (by rw [hxs]; simp) with rfl | rfl <;>
          simp_all
  fin_cases kb <;> simp only [refBlock] at hblk
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hblk
    refine hsingle u (by simp [List.finRange_succ]) fun lt hlt => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hlt; exact refMentionIndex_refVarV u i
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hblk
    refine hsingle u (by simp [List.finRange_succ]) fun lt hlt => ?_
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hlt; exact refMentionIndex_refVarI u j
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hblk
    refine hsingle u (by simp [List.finRange_succ]) fun lt hlt => ?_
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hlt; exact refMentionIndex_refVarL u v
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hblk
    refine hsingle u (by simp [List.finRange_succ]) fun lt hlt => ?_
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hlt; exact refMentionIndex_refVarR_local u v
  · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hblk
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hu
    split_ifs at hp; injection hp with hp; subst hp
    refine hsingle u (by simp) fun lt hlt => ?_
    rcases List.mem_cons.mp hlt with rfl | h2
    · exact refMentionIndex_refVarV u p.1
    · obtain rfl := List.mem_singleton.mp h2; exact refMentionIndex_refVarV u p.2
  · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hblk
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hu
    split_ifs at hp; injection hp with hp; subst hp
    refine hsingle u (by simp) fun lt hlt => ?_
    rcases List.mem_cons.mp hlt with rfl | h2
    · exact refMentionIndex_refVarI u p.1
    · obtain rfl := List.mem_singleton.mp h2; exact refMentionIndex_refVarI u p.2
  · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hblk
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hu
    split_ifs at hp; injection hp with hp; subst hp
    refine hsingle u (by simp) fun lt hlt => ?_
    rcases List.mem_cons.mp hlt with rfl | h2
    · exact refMentionIndex_refVarL u p.1
    · obtain rfl := List.mem_singleton.mp h2; exact refMentionIndex_refVarL u p.2
  · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hblk
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hu
    split_ifs at hp; injection hp with hp; subst hp
    refine hsingle u (by simp) fun lt hlt => ?_
    rcases List.mem_cons.mp hlt with rfl | h2
    · exact refMentionIndex_refVarR_local u p.1
    · obtain rfl := List.mem_singleton.mp h2; exact refMentionIndex_refVarR_local u p.2
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hblk
    refine hsingle u (by simp) fun lt hlt => ?_
    rcases List.mem_cons.mp hlt with rfl | h2
    · exact refMentionIndex_refVarI u 0
    · obtain rfl := List.mem_singleton.mp h2; exact refMentionIndex_refVarV u 0
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hblk
    refine hsingle u (by simp) fun lt hlt => ?_
    rcases List.mem_cons.mp hlt with rfl | h2
    · exact refMentionIndex_refVarI u 0
    · obtain rfl := List.mem_singleton.mp h2; exact refMentionIndex_refVarV u 0
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hblk
    refine hsingle u (by simp) fun lt hlt => ?_
    rcases List.mem_cons.mp hlt with rfl | h2
    · exact refMentionIndex_refVarI u 0
    · obtain rfl := List.mem_singleton.mp h2; exact refMentionIndex_refVarL u 0
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hblk
    refine hsingle u (by simp) fun lt hlt => ?_
    rcases List.mem_cons.mp hlt with rfl | h2
    · exact refMentionIndex_refVarI u 0
    · obtain rfl := List.mem_singleton.mp h2; exact refMentionIndex_refVarR_local u 0
  · obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hblk
    split_ifs at hp; injection hp with hp; subst hp
    refine hsingle p.1 (by simp) fun lt hlt => ?_
    obtain rfl := List.mem_singleton.mp hlt; exact refMentionIndex_refVarL p.1 _
  · obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hblk
    split_ifs at hp; injection hp with hp; subst hp
    refine hsingle p.1 (by simp) fun lt hlt => ?_
    obtain rfl := List.mem_singleton.mp hlt; exact refMentionIndex_refVarR_local p.1 _
  · obtain ⟨uv, _, huv⟩ := List.mem_flatMap.mp hblk
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp huv
    refine hpair uv.1 uv.2 (by simp)
      ⟨_, List.mem_cons_self, refMentionIndex_refVarL uv.1 _⟩
      ⟨⟨refVarD uv.2 i false, true⟩, by simp, refMentionIndex_refVarD_local uv.2 i false⟩
      fun lt hlt => ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlt
    rcases hlt with rfl | rfl | rfl
    · exact Or.inl (refMentionIndex_refVarL uv.1 _)
    · exact Or.inl (refMentionIndex_refVarV uv.1 _)
    · exact Or.inr (refMentionIndex_refVarD_local uv.2 i false)
  · obtain ⟨uv, _, huv⟩ := List.mem_flatMap.mp hblk
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp huv
    refine hpair uv.1 uv.2 (by simp)
      ⟨_, List.mem_cons_self, refMentionIndex_refVarR_local uv.1 _⟩
      ⟨⟨refVarD uv.2 i true, true⟩, by simp, refMentionIndex_refVarD_local uv.2 i true⟩
      fun lt hlt => ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlt
    rcases hlt with rfl | rfl | rfl
    · exact Or.inl (refMentionIndex_refVarR_local uv.1 _)
    · exact Or.inl (refMentionIndex_refVarV uv.1 _)
    · exact Or.inr (refMentionIndex_refVarD_local uv.2 i true)
  · obtain ⟨uv, _, huv⟩ := List.mem_flatMap.mp hblk
    obtain ⟨ii', _, hii⟩ := List.mem_flatMap.mp huv
    by_cases hne_ii : ii'.1 ≠ ii'.2
    · rw [ite_pos_eq hne_ii] at hii
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hii
      refine hpair uv.1 uv.2 (by simp)
        ⟨_, List.mem_cons_self, refMentionIndex_refVarL uv.1 _⟩
        ⟨⟨refVarD uv.2 ii'.2 b, false⟩, by simp, refMentionIndex_refVarD_local uv.2 ii'.2 b⟩
        fun lt hlt => ?_
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with rfl | rfl | rfl | rfl
      · exact Or.inl (refMentionIndex_refVarL uv.1 _)
      · exact Or.inl (refMentionIndex_refVarV uv.1 _)
      · exact Or.inr (refMentionIndex_refVarD_local uv.2 ii'.2 b)
      · exact Or.inl (refMentionIndex_refVarD_local uv.1 ii'.2 b)
    · rw [ite_neg_eq hne_ii] at hii; cases hii
  · obtain ⟨uv, _, huv⟩ := List.mem_flatMap.mp hblk
    obtain ⟨ii', _, hii⟩ := List.mem_flatMap.mp huv
    by_cases hne_ii : ii'.1 ≠ ii'.2
    · rw [ite_pos_eq hne_ii] at hii
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hii
      refine hpair uv.1 uv.2 (by simp)
        ⟨_, List.mem_cons_self, refMentionIndex_refVarR_local uv.1 _⟩
        ⟨⟨refVarD uv.2 ii'.2 b, false⟩, by simp, refMentionIndex_refVarD_local uv.2 ii'.2 b⟩
        fun lt hlt => ?_
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with rfl | rfl | rfl | rfl
      · exact Or.inl (refMentionIndex_refVarR_local uv.1 _)
      · exact Or.inl (refMentionIndex_refVarV uv.1 _)
      · exact Or.inr (refMentionIndex_refVarD_local uv.2 ii'.2 b)
      · exact Or.inl (refMentionIndex_refVarD_local uv.1 ii'.2 b)
    · rw [ite_neg_eq hne_ii] at hii; cases hii
  · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hblk
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hu
    obtain ⟨lt0, _, rfl⟩ := List.mem_map.mp hj
    refine hsingle u (by simp) fun lt hlt => ?_
    rcases List.mem_cons.mp hlt with rfl | h2
    · exact refMentionIndex_refVarI u _
    · obtain rfl := List.mem_singleton.mp h2; exact refMentionIndex_refVarD_local u _ _
  · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hblk
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    refine hsingle u (by simp) fun lt hlt => ?_
    rcases List.mem_cons.mp hlt with rfl | h2
    · exact refMentionIndex_refVarD_local u i false
    · obtain rfl := List.mem_singleton.mp h2; exact refMentionIndex_refVarD_local u i true
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hblk
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hi
    refine hsingle ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ (by simp) fun lt hlt => ?_
    obtain rfl := List.mem_singleton.mp hlt; exact refMentionIndex_refVarD_local _ i b

/-! ## Section 2: `DAGRes` Combinators & Polynomial-Size Satisfiable Refutation -/

/-- Monotonic `DAGRes` step accumulator over `cnf`. -/
structure MCDeriv {N : Nat} (cnf : CNF N) where
  steps : List (DAGResStep N)
  valid : dagStepsValid cnf [] steps = true

/-- Clause `C` appears as a derived line in `d : MCDeriv cnf`. -/
def HasMCClause {N : Nat} {cnf : CNF N} (d : MCDeriv cnf) (C : Clause N) : Prop :=
  ∃ idx : Nat, (d.steps[idx]?).map DAGResStep.clause = some C

private theorem mc_dagStepsValid_append {N : Nat} (cnf : CNF N) :
    ∀ (prev : List (Clause N)) (a b : List (DAGResStep N)),
      dagStepsValid cnf prev (a ++ b) =
        (dagStepsValid cnf prev a && dagStepsValid cnf (prev ++ a.map DAGResStep.clause) b)
  | prev, [], b => by simp [dagStepsValid]
  | prev, st :: as, b => by
      simp only [List.cons_append, List.map_cons, dagStepsValid, Bool.and_assoc]
      rw [mc_dagStepsValid_append cnf (prev ++ [st.clause]) as b, List.append_assoc,
        List.singleton_append]

private theorem hasMCClause_mono {N : Nat} {cnf : CNF N} {d₁ d₂ : MCDeriv cnf}
    (hext : ∃ ext, d₂.steps = d₁.steps ++ ext) {C : Clause N} (h : HasMCClause d₁ C) :
    HasMCClause d₂ C := by
  obtain ⟨ext, heq⟩ := hext
  obtain ⟨idx, hidx⟩ := h
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp (Option.map_eq_some_iff.mp hidx).choose_spec.1
  refine ⟨idx, ?_⟩
  rw [heq, List.getElem?_append_left hlt]
  exact hidx

private def mcPushStep {N : Nat} {cnf : CNF N} (d : MCDeriv cnf) (st : DAGResStep N)
    (hst : st.isValid cnf (d.steps.map DAGResStep.clause) = true) :
    { d' : MCDeriv cnf //
      d'.steps.length = d.steps.length + 1 ∧
      (∃ ext, d'.steps = d.steps ++ ext) ∧
      HasMCClause d' st.clause } := by
  let d' : MCDeriv cnf :=
    { steps := d.steps ++ [st]
      valid := by
        rw [mc_dagStepsValid_append, List.nil_append, Bool.and_eq_true]
        exact ⟨d.valid, by dsimp only [dagStepsValid]; rw [hst]; rfl⟩ }
  refine ⟨d', by simp [d'], ⟨[st], rfl⟩, d.steps.length, ?_⟩
  simp only [d', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getElem?_cons_zero, Option.map_some]

private theorem mcEmitAxiom {N : Nat} {cnf : CNF N} (d : MCDeriv cnf) (C : Clause N)
    (hc : C ∈ cnf) :
    ∃ d' : MCDeriv cnf,
      d'.steps.length = d.steps.length + 1 ∧
      (∃ ext, d'.steps = d.steps ++ ext) ∧
      HasMCClause d' C := by
  obtain ⟨d', hl, he, hh⟩ := mcPushStep d (.axiomClause C)
    (by simp [DAGResStep.isValid, hc])
  exact ⟨d', hl, he, hh⟩

private theorem mcEmitWeaken {N : Nat} {cnf : CNF N} (d : MCDeriv cnf) {C₀ : Clause N}
    (C : Clause N) (h₀ : HasMCClause d C₀) (hsub : ∀ lt ∈ C₀, lt ∈ C) :
    ∃ d' : MCDeriv cnf,
      d'.steps.length = d.steps.length + 1 ∧
      (∃ ext, d'.steps = d.steps ++ ext) ∧
      HasMCClause d' C := by
  obtain ⟨idx, hidx⟩ := h₀
  obtain ⟨st₀, hget, hcl⟩ := Option.map_eq_some_iff.mp hidx
  have hv : (DAGResStep.weaken idx C).isValid cnf (d.steps.map DAGResStep.clause) = true := by
    dsimp only [DAGResStep.isValid]
    rw [List.getElem?_map, hget, Option.map_some, hcl]
    exact List.all_eq_true.mpr fun lt hlt => decide_eq_true (hsub lt hlt)
  obtain ⟨d', hl, he, hh⟩ := mcPushStep d (.weaken idx C) hv
  exact ⟨d', hl, he, hh⟩

private theorem mcEmitResolve {N : Nat} {cnf : CNF N} (d : MCDeriv cnf) (v : Fin N)
    {CL CR : Clause N} (C : Clause N)
    (hL : HasMCClause d CL) (hR : HasMCClause d CR)
    (hpL : ⟨v, true⟩ ∈ CL) (hpR : ⟨v, false⟩ ∈ CR)
    (hsL : ∀ lt ∈ CL, lt = ⟨v, true⟩ ∨ lt ∈ C)
    (hsR : ∀ lt ∈ CR, lt = ⟨v, false⟩ ∨ lt ∈ C) :
    ∃ d' : MCDeriv cnf,
      d'.steps.length = d.steps.length + 1 ∧
      (∃ ext, d'.steps = d.steps ++ ext) ∧
      HasMCClause d' C := by
  obtain ⟨iL, hiL⟩ := hL
  obtain ⟨iR, hiR⟩ := hR
  obtain ⟨stL, hgL, hcL⟩ := Option.map_eq_some_iff.mp hiL
  obtain ⟨stR, hgR, hcR⟩ := Option.map_eq_some_iff.mp hiR
  have hv : (DAGResStep.resolve v iL iR C).isValid cnf (d.steps.map DAGResStep.clause) = true := by
    dsimp only [DAGResStep.isValid]
    rw [List.getElem?_map, List.getElem?_map, hgL, hgR, Option.map_some, Option.map_some,
      hcL, hcR]
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨decide_eq_true hpL, decide_eq_true hpR⟩, ?_⟩, ?_⟩
    · exact List.all_eq_true.mpr fun lt hlt => by
        rcases hsL lt hlt with rfl | hinc
        · simp
        · simp [hinc]
    · exact List.all_eq_true.mpr fun lt hlt => by
        rcases hsR lt hlt with rfl | hinc
        · simp
        · simp [hinc]
  obtain ⟨d', hl, he, hh⟩ := mcPushStep d (.resolve v iL iR C) hv
  exact ⟨d', hl, he, hh⟩

private theorem mcAdmitFamily {N : Nat} {cnf : CNF N} :
    ∀ (cls : List (Clause N)) (d : MCDeriv cnf),
      (∀ C ∈ cls, ∃ A ∈ cnf, ∀ lt ∈ A, lt ∈ C) →
      ∃ d' : MCDeriv cnf,
        d'.steps.length ≤ d.steps.length + 2 * cls.length ∧
        (∃ ext, d'.steps = d.steps ++ ext) ∧
        (∀ C ∈ cls, HasMCClause d' C)
  | [], d, _ => ⟨d, by simp, ⟨[], (List.append_nil _).symm⟩, fun _ h => by cases h⟩
  | C :: rest, d, hall => by
      obtain ⟨A, hA, hsub⟩ := hall C List.mem_cons_self
      obtain ⟨d₁, hl₁, ⟨e₁, he₁⟩, hCA⟩ := mcEmitAxiom d A hA
      obtain ⟨d₂, hl₂, ⟨e₂, he₂⟩, hCC⟩ := mcEmitWeaken d₁ C hCA hsub
      obtain ⟨d₃, hl₃, ⟨e₃, he₃⟩, hrest⟩ :=
        mcAdmitFamily rest d₂ fun C' hC' => hall C' (List.mem_cons_of_mem _ hC')
      refine ⟨d₃, ?_, ⟨e₁ ++ e₂ ++ e₃, by rw [he₃, he₂, he₁]; simp only [List.append_assoc]⟩,
        fun C' hC' => ?_⟩
      · simp only [List.length_cons]; omega
      · rcases List.mem_cons.mp hC' with rfl | hr
        · exact hasMCClause_mono ⟨e₃, he₃⟩ hCC
        · exact hrest C' hr

/-- Resolve a full `(k + 1)`-XOR `true`-bundle (`g ++ rest`) against a `false`-bundle
(`g ++ rest`), deriving `rest` in at most `4 * 2 ^ zs.length` `DAGRes` steps. -/
theorem resolveXorList {N : Nat} {cnf : CNF N} :
    ∀ (zs : List (Fin N)), zs ≠ [] →
      ∀ (rest : Clause N) (d : MCDeriv cnf),
        (∀ g ∈ xorBlockClauses zs true, HasMCClause d (g ++ rest)) →
        (∀ g ∈ xorBlockClauses zs false, HasMCClause d (g ++ rest)) →
        ∃ d' : MCDeriv cnf,
          d'.steps.length ≤ d.steps.length + 4 * 2 ^ zs.length ∧
          (∃ ext, d'.steps = d.steps ++ ext) ∧
          HasMCClause d' rest
  | [], hne, _, _, _, _ => False.elim (hne rfl)
  | [z], _, rest, d, hT, hF => by
      have ht := hT [⟨z, true⟩] (by simp [xorBlockClauses])
      have hf := hF [⟨z, false⟩] (by simp [xorBlockClauses])
      obtain ⟨d', hl, he, hh⟩ := mcEmitResolve d z rest ht hf
        List.mem_cons_self List.mem_cons_self
        (fun lt hlt => (List.mem_cons.mp hlt).elim Or.inl Or.inr)
        (fun lt hlt => (List.mem_cons.mp hlt).elim Or.inl Or.inr)
      exact ⟨d', by simp only [List.length_singleton]; omega, he, hh⟩
  | z :: z₂ :: tail, _, rest, d, hT, hF => by
      let zs' := z₂ :: tail
      have hpair_list : ∀ (b : Bool) (gs : List (Clause N)) (d_in : MCDeriv cnf),
          (∀ g' ∈ gs, HasMCClause d_in ((⟨z, true⟩ :: g') ++ rest)) →
          (∀ g' ∈ gs, HasMCClause d_in ((⟨z, false⟩ :: g') ++ rest)) →
          ∃ d_out : MCDeriv cnf,
            d_out.steps.length ≤ d_in.steps.length + gs.length ∧
            (∃ ext, d_out.steps = d_in.steps ++ ext) ∧
            (∀ g' ∈ gs, HasMCClause d_out (g' ++ rest)) := by
        intro _ gs
        induction gs with
        | nil => intro d_in _ _; exact ⟨d_in, by simp, ⟨[], (List.append_nil _).symm⟩, fun _ h => by cases h⟩
        | cons g₀ gs' ihg =>
            intro d_in h1 h2
            obtain ⟨d₁, hl₁, ⟨e₁, he₁⟩, hg₀⟩ := mcEmitResolve d_in z (g₀ ++ rest)
              (h1 g₀ List.mem_cons_self) (h2 g₀ List.mem_cons_self)
              List.mem_cons_self List.mem_cons_self
              (fun lt hlt => (List.mem_cons.mp hlt).elim Or.inl Or.inr)
              (fun lt hlt => (List.mem_cons.mp hlt).elim Or.inl Or.inr)
            obtain ⟨d₂, hl₂, ⟨e₂, he₂⟩, hgs'⟩ := ihg d₁
              (fun g' hg' => hasMCClause_mono ⟨e₁, he₁⟩ (h1 g' (List.mem_cons_of_mem _ hg')))
              (fun g' hg' => hasMCClause_mono ⟨e₁, he₁⟩ (h2 g' (List.mem_cons_of_mem _ hg')))
            refine ⟨d₂, by simp only [List.length_cons]; omega,
              ⟨e₁ ++ e₂, by rw [he₂, he₁, List.append_assoc]⟩, fun g' hg' => ?_⟩
            rcases List.mem_cons.mp hg' with rfl | hr
            · exact hasMCClause_mono ⟨e₂, he₂⟩ hg₀
            · exact hgs' g' hr
      obtain ⟨d₁, hl₁, ⟨e₁, he₁⟩, hT'⟩ := hpair_list true (xorBlockClauses zs' true) d
        (fun g' hg' => hT (⟨z, true⟩ :: g') (List.mem_append_left _ (List.mem_map_of_mem hg')))
        (fun g' hg' => hF (⟨z, false⟩ :: g') (List.mem_append_right _ (List.mem_map_of_mem hg')))
      obtain ⟨d₂, hl₂, ⟨e₂, he₂⟩, hF'⟩ := hpair_list false (xorBlockClauses zs' false) d₁
        (fun g' hg' => hasMCClause_mono ⟨e₁, he₁⟩
          (hF (⟨z, true⟩ :: g') (List.mem_append_left _ (List.mem_map_of_mem hg'))))
        (fun g' hg' => hasMCClause_mono ⟨e₁, he₁⟩
          (hT (⟨z, false⟩ :: g') (List.mem_append_right _ (List.mem_map_of_mem hg'))))
      obtain ⟨d₃, hl₃, ⟨e₃, he₃⟩, hfin⟩ :=
        resolveXorList zs' (List.cons_ne_nil _ _) rest d₂
          (fun g' hg' => hasMCClause_mono ⟨e₂, he₂⟩ (hT' g' hg')) hF'
      have hspT := (xorBlockClauses_spec zs' true).1
      have hspF := (xorBlockClauses_spec zs' false).1
      refine ⟨d₃, ?_, ⟨e₁ ++ e₂ ++ e₃, by rw [he₃, he₂, he₁]; simp only [List.append_assoc]⟩,
        hfin⟩
      have hpow : 2 ^ (z :: zs').length = 2 * 2 ^ zs'.length := by
        rw [List.length_cons, Nat.pow_succ, Nat.mul_comm]
      dsimp only [zs'] at hpow hl₁ hl₂ hl₃ hspT hspF
      omega

private theorem resolveXorOverPrefix {N : Nat} {cnf : CNF N}
    (zs : List (Fin N)) (hne : zs ≠ []) (prefs : List (Clause N)) (rest : Clause N)
    (d : MCDeriv cnf)
    (hT : ∀ p ∈ prefs, ∀ g ∈ xorBlockClauses zs true, HasMCClause d (g ++ (p ++ rest)))
    (hF : ∀ p ∈ prefs, ∀ g ∈ xorBlockClauses zs false, HasMCClause d (g ++ (p ++ rest))) :
    ∃ d' : MCDeriv cnf,
      d'.steps.length ≤ d.steps.length + prefs.length * (4 * 2 ^ zs.length) ∧
      (∃ ext, d'.steps = d.steps ++ ext) ∧
      (∀ p ∈ prefs, HasMCClause d' (p ++ rest)) := by
  induction prefs generalizing d with
  | nil => exact ⟨d, by simp, ⟨[], (List.append_nil _).symm⟩, fun _ h => by cases h⟩
  | cons p₀ ps ih =>
      obtain ⟨d₁, hl₁, ⟨e₁, he₁⟩, hp₀⟩ := resolveXorList zs hne (p₀ ++ rest) d
        (hT p₀ List.mem_cons_self) (hF p₀ List.mem_cons_self)
      obtain ⟨d₂, hl₂, ⟨e₂, he₂⟩, hps⟩ := ih d₁
        (fun p hp g hg => hasMCClause_mono ⟨e₁, he₁⟩ (hT p (List.mem_cons_of_mem _ hp) g hg))
        (fun p hp g hg => hasMCClause_mono ⟨e₁, he₁⟩ (hF p (List.mem_cons_of_mem _ hp) g hg))
      refine ⟨d₂, ?_, ⟨e₁ ++ e₂, by rw [he₂, he₁, List.append_assoc]⟩, fun p hp => ?_⟩
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · rcases List.mem_cons.mp hp with rfl | hr
        · exact hasMCClause_mono ⟨e₂, he₂⟩ hp₀
        · exact hps p hr

/-- Eliminate `(P[u, 0..B-1], CP[u, 0..B-1])` along the prefix-OR chain at line `u : Fin r`,
deriving `base` from `∀ c : Fin B, P[u, c] → base` in `O_k(B)` `DAGRes` steps. -/
theorem elimCopyChain {n : Nat} {F : CNF n} {r B k : Nat} (hr : 0 < r) (hB : 0 < B)
    (u : Fin r) (base : Clause (multiCopyVarCount n F.length r B k))
    (d : MCDeriv (multiCopyRefCNF F r B k))
    (hP : ∀ (c : Fin B) (g : Clause _),
      g ∈ xorBlockClauses (mcPList n F.length r B k u c) false → HasMCClause d (g ++ base)) :
    ∃ d' : MCDeriv (multiCopyRefCNF F r B k),
      d'.steps.length ≤ d.steps.length + 16 * (8 ^ (k + 1)) * B ∧
      (∃ ext, d'.steps = d.steps ++ ext) ∧
      HasMCClause d' base := by
  let m := F.length
  let K2 := 2 ^ (k + 1)
  have hK2_pos : 1 ≤ K2 := Nat.one_le_pow _ 2 (by decide)
  have h8k : K2 * K2 * K2 = 8 ^ (k + 1) := by
    dsimp only [K2]
    calc 2 ^ (k + 1) * 2 ^ (k + 1) * 2 ^ (k + 1)
        = (2 * 2 * 2) ^ (k + 1) := by rw [Nat.mul_pow, Nat.mul_pow]
      _ = 8 ^ (k + 1) := rfl
  have hmc_chain_mem : ∀ A ∈ mcChainClauses n m r B k hB u, A ∈ multiCopyRefCNF F r B k := by
    intro A hA
    dsimp only [multiCopyRefCNF]
    rw [dite_eq_left_of_eq_true (eq_true hr), dite_eq_left_of_eq_true (eq_true hB)]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, List.mem_finRange u, hA⟩)
  -- Base step c = 0: derive CP[u, 0] → base
  let c0 : Fin B := ⟨0, hB⟩
  let cp0 := mcCPList n m r B k u c0
  let p0 := mcPList n m r B k u c0
  have hcp0_len : cp0.length = k + 1 := (mcCPList_spec n m r B k u c0).1
  have hp0_len : p0.length = k + 1 := (mcPList_spec n m r B k u c0).1
  have hp0_ne : p0 ≠ [] := fun h => by rw [h, List.length_nil] at hp0_len; omega
  let ax0List := (xorBlockClauses cp0 false).flatMap fun gcp =>
    (xorBlockClauses p0 true).map fun gp => gp ++ (gcp ++ base)
  obtain ⟨d₀_ax, hl₀_ax, ⟨e₀_ax, he₀_ax⟩, h₀_ax⟩ := mcAdmitFamily ax0List d fun C hC => by
    obtain ⟨gcp, hgcp, h1⟩ := List.mem_flatMap.mp hC
    obtain ⟨gp, hgp, rfl⟩ := List.mem_map.mp h1
    refine ⟨gcp ++ gp, hmc_chain_mem _ ?_, fun lt hlt => ?_⟩
    · dsimp only [mcChainClauses]
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨gcp, hgcp, List.mem_map_of_mem hgp⟩))
    · rcases List.mem_append.mp hlt with hL | hR
      · exact List.mem_append_right _ (List.mem_append_left _ hL)
      · exact List.mem_append_left _ hR
  -- Weaken P[u, 0] → base to gp ++ (gcp ++ base)
  let wk0List := (xorBlockClauses cp0 false).flatMap fun gcp =>
    (xorBlockClauses p0 false).map fun gp => gp ++ (gcp ++ base)
  have hwk_gen : ∀ {N' : Nat} {cnf' : CNF N'} (cls : List (Clause N')) (d_in : MCDeriv cnf')
      (h : ∀ C ∈ cls, ∃ C₀, HasMCClause d_in C₀ ∧ ∀ lt ∈ C₀, lt ∈ C),
      ∃ d_out : MCDeriv cnf',
        d_out.steps.length ≤ d_in.steps.length + cls.length ∧
        (∃ ext, d_out.steps = d_in.steps ++ ext) ∧
        (∀ C ∈ cls, HasMCClause d_out C) := by
    intro _ _ cls
    induction cls with
    | nil => intro d_in _; exact ⟨d_in, by simp, ⟨[], (List.append_nil _).symm⟩, fun _ h => by cases h⟩
    | cons C cs ihc =>
        intro d_in h
        obtain ⟨C₀, hC₀, hsub⟩ := h C List.mem_cons_self
        obtain ⟨d₁, hl₁, ⟨e₁, he₁⟩, hC⟩ := mcEmitWeaken d_in C hC₀ hsub
        obtain ⟨d₂, hl₂, ⟨e₂, he₂⟩, hcs⟩ := ihc d₁ fun C' hC' => by
          obtain ⟨C₀', h0', hs'⟩ := h C' (List.mem_cons_of_mem _ hC')
          exact ⟨C₀', hasMCClause_mono ⟨e₁, he₁⟩ h0', hs'⟩
        refine ⟨d₂, by simp only [List.length_cons]; omega,
          ⟨e₁ ++ e₂, by rw [he₂, he₁, List.append_assoc]⟩, fun C' hC' => ?_⟩
        rcases List.mem_cons.mp hC' with rfl | hr
        · exact hasMCClause_mono ⟨e₂, he₂⟩ hC
        · exact hcs C' hr
  obtain ⟨d₀_wk, hl₀_wk, ⟨e₀_wk, he₀_wk⟩, h₀_wk⟩ := hwk_gen wk0List d₀_ax fun C hC => by
    obtain ⟨gcp, _, h1⟩ := List.mem_flatMap.mp hC
    obtain ⟨gp, hgp, rfl⟩ := List.mem_map.mp h1
    refine ⟨gp ++ base, hasMCClause_mono ⟨e₀_ax, he₀_ax⟩ (hP c0 gp hgp), fun lt hlt => ?_⟩
    rcases List.mem_append.mp hlt with hL | hR
    · exact List.mem_append_left _ hL
    · exact List.mem_append_right _ (List.mem_append_right _ hR)
  obtain ⟨d₀, hl₀, ⟨e₀, he₀⟩, hcp0_done⟩ :=
    resolveXorOverPrefix p0 hp0_ne (xorBlockClauses cp0 false) base d₀_wk
      (fun gcp hgcp gp hgp => hasMCClause_mono ⟨e₀_wk, he₀_wk⟩
        (h₀_ax _ (List.mem_flatMap.mpr ⟨gcp, hgcp, List.mem_map_of_mem hgp⟩)))
      (fun gcp hgcp gp hgp =>
        h₀_wk _ (List.mem_flatMap.mpr ⟨gcp, hgcp, List.mem_map_of_mem hgp⟩))
  have hfl_len : ∀ {α β : Type} (xs : List α) (f : α → List β) (M : Nat),
      (∀ x ∈ xs, (f x).length ≤ M) → (xs.flatMap f).length ≤ xs.length * M := by
    intro _ _ xs f M hf
    induction xs with
    | nil => simp
    | cons x xs ihx =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
        have hx := hf x List.mem_cons_self
        have hxs := ihx fun y hy => hf y (List.mem_cons_of_mem _ hy)
        omega
  have h₀_steps : d₀.steps.length ≤ d.steps.length + 8 * (8 ^ (k + 1)) := by
    have hc1 : (xorBlockClauses cp0 false).length ≤ K2 := by
      simpa [hcp0_len, K2] using (xorBlockClauses_spec cp0 false).1
    have hpT : (xorBlockClauses p0 true).length ≤ K2 := by
      simpa [hp0_len, K2] using (xorBlockClauses_spec p0 true).1
    have hpF : (xorBlockClauses p0 false).length ≤ K2 := by
      simpa [hp0_len, K2] using (xorBlockClauses_spec p0 false).1
    have hax0_l : ax0List.length ≤ K2 * K2 :=
      Nat.le_trans (hfl_len _ _ K2 fun _ _ => by rw [List.length_map]; exact hpT)
        (Nat.mul_le_mul_right K2 hc1)
    have hwk0_l : wk0List.length ≤ K2 * K2 :=
      Nat.le_trans (hfl_len _ _ K2 fun _ _ => by rw [List.length_map]; exact hpF)
        (Nat.mul_le_mul_right K2 hc1)
    have hr0_l : (xorBlockClauses cp0 false).length * (4 * 2 ^ p0.length) ≤ 4 * (K2 * K2) := by
      rw [hp0_len]
      calc (xorBlockClauses cp0 false).length * (4 * K2) ≤ K2 * (4 * K2) :=
            Nat.mul_le_mul_right _ hc1
        _ = 4 * (K2 * K2) := by ring
    have hK2_le_K3 : K2 * K2 ≤ 8 ^ (k + 1) := by
      rw [← h8k]; exact Nat.le_mul_of_pos_right (K2 * K2) hK2_pos
    omega
  -- Inductive step from j = 0 to B - 1
  have hchain_ind : ∀ (j : Nat) (hj : j < B) (d_cur : MCDeriv (multiCopyRefCNF F r B k)),
      (∀ (c : Fin B) (g : Clause _),
        g ∈ xorBlockClauses (mcPList n m r B k u c) false → HasMCClause d_cur (g ++ base)) →
      (∀ g ∈ xorBlockClauses (mcCPList n m r B k u ⟨0, hB⟩) false, HasMCClause d_cur (g ++ base)) →
      ∃ d_nx : MCDeriv (multiCopyRefCNF F r B k),
        d_nx.steps.length ≤ d_cur.steps.length + 13 * (8 ^ (k + 1)) * j ∧
        (∃ ext, d_nx.steps = d_cur.steps ++ ext) ∧
        (∀ g ∈ xorBlockClauses (mcCPList n m r B k u ⟨j, hj⟩) false,
          HasMCClause d_nx (g ++ base)) := by
    intro j
    induction j with
    | zero =>
        intro _ d_cur _ h0_in
        exact ⟨d_cur, by simp, ⟨[], (List.append_nil _).symm⟩, h0_in⟩
    | succ j ih =>
        intro hj1 d_cur hP_cur h0_cur
        have hj : j < B := Nat.lt_of_succ_lt hj1
        obtain ⟨d₁, hl₁, ⟨e₁, he₁⟩, hcp_j⟩ := ih hj d_cur hP_cur h0_cur
        let cj : Fin B := ⟨j, hj⟩
        let cj1 : Fin B := ⟨j + 1, hj1⟩
        let cpj := mcCPList n m r B k u cj
        let cpj1 := mcCPList n m r B k u cj1
        let pj1 := mcPList n m r B k u cj1
        have hcpj_len : cpj.length = k + 1 := (mcCPList_spec n m r B k u cj).1
        have hcpj1_len : cpj1.length = k + 1 := (mcCPList_spec n m r B k u cj1).1
        have hpj1_len : pj1.length = k + 1 := (mcPList_spec n m r B k u cj1).1
        have hcpj_ne : cpj ≠ [] := fun h => by rw [h, List.length_nil] at hcpj_len; omega
        have hpj1_ne : pj1 ≠ [] := fun h => by rw [h, List.length_nil] at hpj1_len; omega
        let pairsCP := cnfCartAppend (xorBlockClauses cpj1 false) (xorBlockClauses cpj true)
        -- Admit 3-XOR chain axioms rearranged as gp ++ ((gcp1 ++ gcp) ++ base)
        let axSList := pairsCP.flatMap fun p =>
          (xorBlockClauses pj1 true).map fun gp => gp ++ (p ++ base)
        obtain ⟨d₂, hl₂, ⟨e₂, he₂⟩, h₂_ax⟩ := mcAdmitFamily axSList d₁ fun C hC => by
          obtain ⟨p, hp_in, h1⟩ := List.mem_flatMap.mp hC
          obtain ⟨gp, hgp, rfl⟩ := List.mem_map.mp h1
          refine ⟨p ++ gp, hmc_chain_mem _ ?_, fun lt hlt => ?_⟩
          · dsimp only [mcChainClauses]
            apply List.mem_append_left
            apply List.mem_append_right
            refine List.mem_flatMap.mpr ⟨cj, List.mem_finRange cj, ?_⟩
            simp only [cj, hj1, ↓reduceDIte]
            exact List.mem_flatMap.mpr ⟨p, hp_in, List.mem_map_of_mem hgp⟩
          · rcases List.mem_append.mp hlt with hL | hR
            · exact List.mem_append_right _ (List.mem_append_left _ hL)
            · exact List.mem_append_left _ hR
        -- Weaken P[u, j+1] → base to gp ++ (p ++ base)
        let wkPList := pairsCP.flatMap fun p =>
          (xorBlockClauses pj1 false).map fun gp => gp ++ (p ++ base)
        obtain ⟨d₃, hl₃, ⟨e₃, he₃⟩, h₃_wk⟩ := hwk_gen wkPList d₂ fun C hC => by
          obtain ⟨p, _, h1⟩ := List.mem_flatMap.mp hC
          obtain ⟨gp, hgp, rfl⟩ := List.mem_map.mp h1
          refine ⟨gp ++ base,
            hasMCClause_mono ⟨e₁ ++ e₂, by rw [he₂, he₁, List.append_assoc]⟩ (hP_cur cj1 gp hgp),
            fun lt hlt => ?_⟩
          rcases List.mem_append.mp hlt with hL | hR
          · exact List.mem_append_left _ hL
          · exact List.mem_append_right _ (List.mem_append_right _ hR)
        -- Resolve out pj1 to get p ++ base for all p ∈ pairsCP
        obtain ⟨d₄, hl₄, ⟨e₄, he₄⟩, h₄_pairs⟩ :=
          resolveXorOverPrefix pj1 hpj1_ne pairsCP base d₃
            (fun p hp gp hgp => hasMCClause_mono ⟨e₃, he₃⟩
              (h₂_ax _ (List.mem_flatMap.mpr ⟨p, hp, List.mem_map_of_mem hgp⟩)))
            (fun p hp gp hgp =>
              h₃_wk _ (List.mem_flatMap.mpr ⟨p, hp, List.mem_map_of_mem hgp⟩))
        -- Rearrange (gcp1 ++ gcp) ++ base to gcp ++ (gcp1 ++ base) via weakening
        let reCPList := (xorBlockClauses cpj1 false).flatMap fun gcp1 =>
          (xorBlockClauses cpj true).map fun gcp => gcp ++ (gcp1 ++ base)
        obtain ⟨d₅, hl₅, ⟨e₅, he₅⟩, h₅_re⟩ := hwk_gen reCPList d₄ fun C hC => by
          obtain ⟨gcp1, hgcp1, h1⟩ := List.mem_flatMap.mp hC
          obtain ⟨gcp, hgcp, rfl⟩ := List.mem_map.mp h1
          have hp_mem : gcp1 ++ gcp ∈ pairsCP :=
            List.mem_flatMap.mpr ⟨gcp1, hgcp1, List.mem_map_of_mem hgcp⟩
          refine ⟨(gcp1 ++ gcp) ++ base, h₄_pairs _ hp_mem, fun lt hlt => ?_⟩
          rcases List.mem_append.mp hlt with hL | hR
          · rcases List.mem_append.mp hL with h1' | h2'
            · exact List.mem_append_right _ (List.mem_append_left _ h1')
            · exact List.mem_append_left _ h2'
          · exact List.mem_append_right _ (List.mem_append_right _ hR)
        -- Weaken CP[u, j] → base (`hcp_j`) to gcp ++ (gcp1 ++ base)
        let wkCPList := (xorBlockClauses cpj1 false).flatMap fun gcp1 =>
          (xorBlockClauses cpj false).map fun gcp => gcp ++ (gcp1 ++ base)
        obtain ⟨d₆, hl₆, ⟨e₆, he₆⟩, h₆_wk⟩ := hwk_gen wkCPList d₅ fun C hC => by
          obtain ⟨gcp1, _, h1⟩ := List.mem_flatMap.mp hC
          obtain ⟨gcp, hgcp, rfl⟩ := List.mem_map.mp h1
          refine ⟨gcp ++ base,
            hasMCClause_mono
              ⟨e₂ ++ e₃ ++ e₄ ++ e₅, by
                rw [he₅, he₄, he₃, he₂]; simp only [List.append_assoc]⟩
              (hcp_j gcp hgcp),
            fun lt hlt => ?_⟩
          rcases List.mem_append.mp hlt with hL | hR
          · exact List.mem_append_left _ hL
          · exact List.mem_append_right _ (List.mem_append_right _ hR)
        -- Resolve out cpj to get gcp1 ++ base for all gcp1 ∈ xorBlockClauses cpj1 false
        obtain ⟨d₇, hl₇, ⟨e₇, he₇⟩, h₇_done⟩ :=
          resolveXorOverPrefix cpj hcpj_ne (xorBlockClauses cpj1 false) base d₆
            (fun gcp1 hgcp1 gcp hgcp => hasMCClause_mono ⟨e₆, he₆⟩
              (h₅_re _ (List.mem_flatMap.mpr ⟨gcp1, hgcp1, List.mem_map_of_mem hgcp⟩)))
            (fun gcp1 hgcp1 gcp hgcp =>
              h₆_wk _ (List.mem_flatMap.mpr ⟨gcp1, hgcp1, List.mem_map_of_mem hgcp⟩))
        have hstep_bd : d₇.steps.length ≤ d₁.steps.length + 13 * (8 ^ (k + 1)) := by
          have hc1F : (xorBlockClauses cpj1 false).length ≤ K2 := by
            simpa [hcpj1_len, K2] using (xorBlockClauses_spec cpj1 false).1
          have hcT : (xorBlockClauses cpj true).length ≤ K2 := by
            simpa [hcpj_len, K2] using (xorBlockClauses_spec cpj true).1
          have hcF : (xorBlockClauses cpj false).length ≤ K2 := by
            simpa [hcpj_len, K2] using (xorBlockClauses_spec cpj false).1
          have hpT : (xorBlockClauses pj1 true).length ≤ K2 := by
            simpa [hpj1_len, K2] using (xorBlockClauses_spec pj1 true).1
          have hpF : (xorBlockClauses pj1 false).length ≤ K2 := by
            simpa [hpj1_len, K2] using (xorBlockClauses_spec pj1 false).1
          have hpairs_l : pairsCP.length ≤ K2 * K2 :=
            Nat.le_trans (hfl_len _ _ K2 fun _ _ => by rw [List.length_map]; exact hcT)
              (Nat.mul_le_mul_right K2 hc1F)
          have haxS_l : axSList.length ≤ K2 * K2 * K2 :=
            Nat.le_trans (hfl_len _ _ K2 fun _ _ => by rw [List.length_map]; exact hpT)
              (Nat.mul_le_mul_right K2 hpairs_l)
          have hwkP_l : wkPList.length ≤ K2 * K2 * K2 :=
            Nat.le_trans (hfl_len _ _ K2 fun _ _ => by rw [List.length_map]; exact hpF)
              (Nat.mul_le_mul_right K2 hpairs_l)
          have hr4_l : pairsCP.length * (4 * 2 ^ pj1.length) ≤ 4 * (K2 * K2 * K2) := by
            rw [hpj1_len]
            calc pairsCP.length * (4 * K2) ≤ (K2 * K2) * (4 * K2) := Nat.mul_le_mul_right _ hpairs_l
              _ = 4 * (K2 * K2 * K2) := by ring
          have hre_l : reCPList.length ≤ K2 * K2 :=
            Nat.le_trans (hfl_len _ _ K2 fun _ _ => by rw [List.length_map]; exact hcT)
              (Nat.mul_le_mul_right K2 hc1F)
          have hwkC_l : wkCPList.length ≤ K2 * K2 :=
            Nat.le_trans (hfl_len _ _ K2 fun _ _ => by rw [List.length_map]; exact hcF)
              (Nat.mul_le_mul_right K2 hc1F)
          have hr7_l : (xorBlockClauses cpj1 false).length * (4 * 2 ^ cpj.length) ≤ 4 * (K2 * K2) := by
            rw [hcpj_len]
            calc (xorBlockClauses cpj1 false).length * (4 * K2) ≤ K2 * (4 * K2) :=
                  Nat.mul_le_mul_right _ hc1F
              _ = 4 * (K2 * K2) := by ring
          have hK2_le_K3 : K2 * K2 ≤ 8 ^ (k + 1) := by
            rw [← h8k]; exact Nat.le_mul_of_pos_right (K2 * K2) hK2_pos
          have hre_8 : reCPList.length ≤ 8 ^ (k + 1) := Nat.le_trans hre_l hK2_le_K3
          have hwkC_8 : wkCPList.length ≤ 8 ^ (k + 1) := Nat.le_trans hwkC_l hK2_le_K3
          have hr7_8 : (xorBlockClauses cpj1 false).length * (4 * 2 ^ cpj.length) ≤
              4 * (8 ^ (k + 1)) := Nat.le_trans hr7_l (Nat.mul_le_mul_left 4 hK2_le_K3)
          rw [h8k] at haxS_l hwkP_l hr4_l
          omega
        refine ⟨d₇, ?_,
          ⟨e₁ ++ e₂ ++ e₃ ++ e₄ ++ e₅ ++ e₆ ++ e₇, by
            rw [he₇, he₆, he₅, he₄, he₃, he₂, he₁]
            simp only [List.append_assoc]⟩,
          h₇_done⟩
        rw [Nat.mul_add, Nat.mul_one]
        omega
  let e0_tot := e₀_ax ++ e₀_wk ++ e₀
  have he0_tot : d₀.steps = d.steps ++ e0_tot := by
    dsimp only [e0_tot]
    rw [he₀, he₀_wk, he₀_ax]
    simp only [List.append_assoc]
  obtain ⟨d_top, hl_top, ⟨e_top, he_top⟩, hcp_last⟩ :=
    hchain_ind (B - 1) (Nat.sub_lt hB Nat.zero_lt_one) d₀
      (fun c g hg => hasMCClause_mono ⟨e0_tot, he0_tot⟩ (hP c g hg))
      hcp0_done
  -- Admit top axiom xorBlockClauses (mcCPList u topC) true weakened with `+ base`
  let topC : Fin B := ⟨B - 1, Nat.sub_lt hB Nat.zero_lt_one⟩
  let cpTop := mcCPList n m r B k u topC
  have hcpTop_len : cpTop.length = k + 1 := (mcCPList_spec n m r B k u topC).1
  have hcpTop_ne : cpTop ≠ [] := fun h => by rw [h, List.length_nil] at hcpTop_len; omega
  let topAxList := (xorBlockClauses cpTop true).map (· ++ base)
  obtain ⟨d_tAx, hl_tAx, ⟨e_tAx, he_tAx⟩, h_tAx⟩ := mcAdmitFamily topAxList d_top fun C hC => by
    obtain ⟨gt, hgt, rfl⟩ := List.mem_map.mp hC
    refine ⟨gt, hmc_chain_mem _ ?_, fun lt hlt => List.mem_append_left _ hlt⟩
    dsimp only [mcChainClauses]
    exact List.mem_append_right _ hgt
  obtain ⟨d_fin, hl_fin, ⟨e_fin, he_fin⟩, hbase_done⟩ :=
    resolveXorList cpTop hcpTop_ne base d_tAx
      (fun gt hgt => h_tAx _ (List.mem_map_of_mem hgt))
      (fun gf hgf => hasMCClause_mono ⟨e_tAx, he_tAx⟩ (hcp_last gf hgf))
  refine ⟨d_fin, ?_,
    ⟨e0_tot ++ e_top ++ e_tAx ++ e_fin, by
      rw [he_fin, he_tAx, he_top, he0_tot]
      simp only [List.append_assoc]⟩,
    hbase_done⟩
  have htT : topAxList.length ≤ K2 := by
    rw [List.length_map]; simpa [hcpTop_len, K2] using (xorBlockClauses_spec cpTop true).1
  have hK2_le_8 : K2 ≤ 8 ^ (k + 1) :=
    Nat.pow_le_pow_left (by decide : 2 ≤ 8) (k + 1)
  have hr_fin : 4 * 2 ^ cpTop.length ≤ 4 * (8 ^ (k + 1)) := by
    rw [hcpTop_len]; exact Nat.mul_le_mul_left 4 hK2_le_8
  have h16B : 8 * (8 ^ (k + 1)) + 13 * (8 ^ (k + 1)) * (B - 1) + 6 * (8 ^ (k + 1)) ≤
      16 * (8 ^ (k + 1)) * B := by
    have hB1 : B = (B - 1) + 1 := (Nat.sub_add_cancel hB).symm
    calc 8 * (8 ^ (k + 1)) + 13 * (8 ^ (k + 1)) * (B - 1) + 6 * (8 ^ (k + 1))
        = 13 * (8 ^ (k + 1)) * (B - 1) + 14 * (8 ^ (k + 1)) := by ring
      _ ≤ 16 * (8 ^ (k + 1)) * (B - 1) + 16 * (8 ^ (k + 1)) :=
          Nat.add_le_add
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
            (Nat.mul_le_mul_right _ (by decide))
      _ = 16 * (8 ^ (k + 1)) * ((B - 1) + 1) := by ring
      _ = 16 * (8 ^ (k + 1)) * B := by rw [← hB1]
  omega


/-! ### Section 2B: `refCNF` Multi-Copy Axiom Helpers & Constructive `DAGRes` Satisfiable Proof -/

private theorem mcMapSteps {N : Nat} {cnf : CNF N} {α_idx : Type}
    (goalC : α_idx → Clause N) (stepBd : Nat) :
    ∀ (xs : List α_idx) (d : MCDeriv cnf),
      (∀ x ∈ xs, ∀ d_in : MCDeriv cnf,
        (∃ ext, d_in.steps = d.steps ++ ext) →
        ∃ d_out : MCDeriv cnf,
          d_out.steps.length ≤ d_in.steps.length + stepBd ∧
          (∃ ext, d_out.steps = d_in.steps ++ ext) ∧
          HasMCClause d_out (goalC x)) →
      ∃ d' : MCDeriv cnf,
        d'.steps.length ≤ d.steps.length + xs.length * stepBd ∧
        (∃ ext, d'.steps = d.steps ++ ext) ∧
        (∀ x ∈ xs, HasMCClause d' (goalC x))
  | [], d, _ => ⟨d, by simp, ⟨[], (List.append_nil _).symm⟩, fun _ h => by cases h⟩
  | x :: xs, d, hstep => by
      obtain ⟨d₁, hl₁, ⟨e₁, he₁⟩, hx⟩ :=
        hstep x List.mem_cons_self d ⟨[], (List.append_nil _).symm⟩
      obtain ⟨d₂, hl₂, ⟨e₂, he₂⟩, hxs⟩ :=
        mcMapSteps goalC stepBd xs d₁ fun y hy d_in ⟨e_in, he_in⟩ =>
          hstep y (List.mem_cons_of_mem _ hy) d_in
            ⟨e₁ ++ e_in, by rw [he_in, he₁, List.append_assoc]⟩
      refine ⟨d₂, ?_, ⟨e₁ ++ e₂, by rw [he₂, he₁, List.append_assoc]⟩, fun y hy => ?_⟩
      · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · rcases List.mem_cons.mp hy with rfl | hr
        · exact hasMCClause_mono ⟨e₂, he₂⟩ hx
        · exact hxs y hr

private theorem cutPosList {N : Nat} {cnf : CNF N} {α_idx : Type}
    (varFn : α_idx → Fin N) (base : Clause N) :
    ∀ (xs : List α_idx) (d : MCDeriv cnf),
      HasMCClause d (xs.map (fun x => ⟨varFn x, true⟩) ++ base) →
      (∀ x ∈ xs, HasMCClause d (⟨varFn x, false⟩ :: base)) →
      ∃ d' : MCDeriv cnf,
        d'.steps.length ≤ d.steps.length + xs.length ∧
        (∃ ext, d'.steps = d.steps ++ ext) ∧
        HasMCClause d' base
  | [], d, hcur, _ => ⟨d, by simp, ⟨[], (List.append_nil _).symm⟩, hcur⟩
  | x :: xs, d, hcur, hpart => by
      let nextC := xs.map (fun y => ⟨varFn y, true⟩) ++ base
      obtain ⟨d₁, hl₁, ⟨e₁, he₁⟩, hnext⟩ := mcEmitResolve d (varFn x) nextC
        hcur (hpart x List.mem_cons_self)
        List.mem_cons_self List.mem_cons_self
        (fun lt hlt => (List.mem_cons.mp hlt).elim Or.inl Or.inr)
        (fun lt hlt => by
          rcases List.mem_cons.mp hlt with rfl | htl
          · exact Or.inl rfl
          · exact Or.inr (List.mem_append_right _ htl))
      obtain ⟨d₂, hl₂, ⟨e₂, he₂⟩, hfin⟩ := cutPosList varFn base xs d₁ hnext
        fun y hy => hasMCClause_mono ⟨e₁, he₁⟩ (hpart y (List.mem_cons_of_mem _ hy))
      refine ⟨d₂, ?_, ⟨e₁ ++ e₂, by rw [he₂, he₁, List.append_assoc]⟩, hfin⟩
      simp only [List.length_cons]; omega

private theorem mcRelativize_mem {n : Nat} {F : CNF n} {r B k : Nat}
    (hr : 0 < r) (hB : 0 < B) {cl : Clause (refVarCount n F.length r)}
    (hcl : cl ∈ refCNF F r) {C : Clause (multiCopyVarCount n F.length r B k)}
    (hC : C ∈ mcRelativizeRefClause (B := B) (k := k) cl) :
    C ∈ multiCopyRefCNF F r B k := by
  dsimp only [multiCopyRefCNF]
  rw [dite_eq_left_of_eq_true (eq_true hr), dite_eq_left_of_eq_true (eq_true hB)]
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨cl, hcl, hC⟩)

private theorem mcAdmitSingleRefAxiom {n : Nat} {F : CNF n} {r B k : Nat}
    (hr : 0 < r) (hB : 0 < B) {cl : Clause (refVarCount n F.length r)}
    (hcl : cl ∈ refCNF F r) (hne : cl ≠ []) (u : Fin r)
    (hall : ∀ lt ∈ cl, refMentionIndex lt.var = u)
    (cu : Fin B) {gu : Clause (multiCopyVarCount n F.length r B k)}
    (hgu : gu ∈ xorBlockClauses (mcPList n F.length r B k u cu) false)
    (tgt : Clause (multiCopyVarCount n F.length r B k))
    (hsub_g : ∀ lt ∈ gu, lt ∈ tgt)
    (hsub_c : ∀ lt ∈ cl, mcLiftLitSingle cu lt ∈ tgt)
    (d : MCDeriv (multiCopyRefCNF F r B k)) :
    ∃ d' : MCDeriv (multiCopyRefCNF F r B k),
      d'.steps.length ≤ d.steps.length + 2 ∧
      (∃ ext, d'.steps = d.steps ++ ext) ∧
      HasMCClause d' tgt := by
  have hidx : refClauseIndices cl = [u] := refClauseIndices_eq_singleton hne hall
  let A := gu ++ cl.map (mcLiftLitSingle cu)
  have hA_rel : A ∈ mcRelativizeRefClause (B := B) (k := k) cl := by
    dsimp only [mcRelativizeRefClause]
    rw [hidx]
    exact List.mem_flatMap.mpr ⟨cu, List.mem_finRange cu, List.mem_map_of_mem hgu⟩
  obtain ⟨d₁, hl₁, ⟨e₁, he₁⟩, h₁⟩ := mcEmitAxiom d A (mcRelativize_mem hr hB hcl hA_rel)
  obtain ⟨d₂, hl₂, ⟨e₂, he₂⟩, h₂⟩ := mcEmitWeaken d₁ tgt h₁ fun lt hlt => by
    rcases List.mem_append.mp hlt with hL | hR
    · exact hsub_g lt hL
    · obtain ⟨lt₀, hlt₀, rfl⟩ := List.mem_map.mp hR
      exact hsub_c lt₀ hlt₀
  exact ⟨d₂, by omega, ⟨e₁ ++ e₂, by rw [he₂, he₁, List.append_assoc]⟩, h₂⟩


private theorem mcAdmitPairRefAxiom {n : Nat} {F : CNF n} {r B k : Nat}
    (hr : 0 < r) (hB : 0 < B) {cl : Clause (refVarCount n F.length r)}
    (hcl : cl ∈ refCNF F r) {u v : Fin r} (huv : u ≠ v)
    (hex_u : ∃ l₁ ∈ cl, refMentionIndex l₁.var = u)
    (hex_v : ∃ l₂ ∈ cl, refMentionIndex l₂.var = v)
    (hall : ∀ lt ∈ cl, refMentionIndex lt.var = u ∨ refMentionIndex lt.var = v)
    (cu cv : Fin B) {gu gv : Clause (multiCopyVarCount n F.length r B k)}
    (hgu : gu ∈ xorBlockClauses (mcPList n F.length r B k u cu) false)
    (hgv : gv ∈ xorBlockClauses (mcPList n F.length r B k v cv) false)
    (tgt : Clause (multiCopyVarCount n F.length r B k))
    (hsub_gu : ∀ lt ∈ gu, lt ∈ tgt)
    (hsub_gv : ∀ lt ∈ gv, lt ∈ tgt)
    (hsub_c : ∀ lt ∈ cl, mcLiftLitPair u cu cv lt ∈ tgt)
    (d : MCDeriv (multiCopyRefCNF F r B k)) :
    ∃ d' : MCDeriv (multiCopyRefCNF F r B k),
      d'.steps.length ≤ d.steps.length + 2 ∧
      (∃ ext, d'.steps = d.steps ++ ext) ∧
      HasMCClause d' tgt := by
  obtain ⟨l₁, hl₁, hm₁⟩ := hex_u
  obtain ⟨l₂, hl₂, hm₂⟩ := hex_v
  have hu_in : u ∈ refClauseIndices cl := refClauseIndices_mem.mpr ⟨l₁, hl₁, hm₁⟩
  have hv_in : v ∈ refClauseIndices cl := refClauseIndices_mem.mpr ⟨l₂, hl₂, hm₂⟩
  have hnd : (refClauseIndices cl).Nodup := List.nodup_dedup _
  have hsub_idx : ∀ w ∈ refClauseIndices cl, w = u ∨ w = v := fun w hw => by
    obtain ⟨lt, hlt, rfl⟩ := refClauseIndices_mem.mp hw
    exact hall lt hlt
  have htwo : refClauseIndices cl = [u, v] ∨ refClauseIndices cl = [v, u] := by
    rcases hxs : refClauseIndices cl with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩
    · rw [hxs] at hu_in; cases hu_in
    · rw [hxs] at hu_in hv_in
      rw [List.mem_singleton.mp hu_in, List.mem_singleton.mp hv_in] at huv
      exact False.elim (huv rfl)
    · rw [hxs] at hnd
      have hab : a ≠ b := (List.nodup_cons.mp hnd).1 ∘ List.mem_singleton.mpr
      rcases hsub_idx a (by rw [hxs]; simp) with rfl | rfl <;>
        rcases hsub_idx b (by rw [hxs]; simp) with rfl | rfl
      · exact False.elim (hab rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (hab rfl)
    · rw [hxs] at hnd
      have h1 := (List.nodup_cons.mp hnd).1
      have h2 := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
      rcases hsub_idx a (by rw [hxs]; simp) with rfl | rfl <;>
        rcases hsub_idx b (by rw [hxs]; simp) with rfl | rfl <;>
        rcases hsub_idx c (by rw [hxs]; simp) with rfl | rfl <;>
        simp_all
  rcases htwo with hidx | hidx
  · let A := (gu ++ gv) ++ cl.map (mcLiftLitPair u cu cv)
    have hA_rel : A ∈ mcRelativizeRefClause (B := B) (k := k) cl := by
      dsimp only [mcRelativizeRefClause]
      rw [hidx]
      refine List.mem_flatMap.mpr ⟨(cu, cv), mem_mkPairs (cu, cv), ?_⟩
      exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨gu, hgu, List.mem_map_of_mem hgv⟩)
    obtain ⟨d₁, hl₁, ⟨e₁, he₁⟩, h₁⟩ := mcEmitAxiom d A (mcRelativize_mem hr hB hcl hA_rel)
    obtain ⟨d₂, hl₂, ⟨e₂, he₂⟩, h₂⟩ := mcEmitWeaken d₁ tgt h₁ fun lt hlt => by
      rcases List.mem_append.mp hlt with hL | hR
      · rcases List.mem_append.mp hL with hgu' | hgv'
        · exact hsub_gu lt hgu'
        · exact hsub_gv lt hgv'
      · obtain ⟨lt₀, hlt₀, rfl⟩ := List.mem_map.mp hR
        exact hsub_c lt₀ hlt₀
    exact ⟨d₂, by omega, ⟨e₁ ++ e₂, by rw [he₂, he₁, List.append_assoc]⟩, h₂⟩
  · let A := (gv ++ gu) ++ cl.map (mcLiftLitPair v cv cu)
    have hA_rel : A ∈ mcRelativizeRefClause (B := B) (k := k) cl := by
      dsimp only [mcRelativizeRefClause]
      rw [hidx]
      refine List.mem_flatMap.mpr ⟨(cv, cu), mem_mkPairs (cv, cu), ?_⟩
      exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨gv, hgv, List.mem_map_of_mem hgu⟩)
    obtain ⟨d₁, hl₁, ⟨e₁, he₁⟩, h₁⟩ := mcEmitAxiom d A (mcRelativize_mem hr hB hcl hA_rel)
    obtain ⟨d₂, hl₂, ⟨e₂, he₂⟩, h₂⟩ := mcEmitWeaken d₁ tgt h₁ fun lt hlt => by
      rcases List.mem_append.mp hlt with hL | hR
      · rcases List.mem_append.mp hL with hgv' | hgu'
        · exact hsub_gv lt hgv'
        · exact hsub_gu lt hgu'
      · obtain ⟨lt₀, hlt₀, rfl⟩ := List.mem_map.mp hR
        have heq : mcLiftLitPair (B := B) (k := k) v cv cu lt₀ =
            mcLiftLitPair (B := B) (k := k) u cu cv lt₀ := by
          dsimp only [mcLiftLitPair]
          rcases hall lt₀ hlt₀ with hmu | hmv
          · rw [ite_neg_eq (by rw [hmu]; exact huv), ite_pos_eq hmu]
          · rw [ite_pos_eq hmv, ite_neg_eq (by rw [hmv]; exact Ne.symm huv)]
        rw [heq]
        exact hsub_c lt₀ hlt₀
    exact ⟨d₂, by omega, ⟨e₁ ++ e₂, by rw [he₂, he₁, List.append_assoc]⟩, h₂⟩

private theorem mcExistsSatLit {n : Nat} (α : Assignment n) :
    ∀ {c : Clause n}, c.eval α = true → ∃ lt ∈ c, lt.eval α = true
  | [], hc => by simp [Clause.eval] at hc
  | lt :: lts, hc => by
      by_cases hlt : lt.eval α = true
      · exact ⟨lt, List.mem_cons_self, hlt⟩
      · have hf : lt.eval α = false := Bool.eq_false_iff.mpr hlt
        simp only [Clause.eval, List.any_cons, hf, Bool.false_or] at hc
        obtain ⟨lt', hm, he⟩ := mcExistsSatLit α hc
        exact ⟨lt', List.mem_cons_of_mem _ hm, he⟩

/-- Copy-`cu` unlifted `D[u, cu, i, α i]` positive literal list at line `u : Fin r`. -/
def mcTrueLits {n : Nat} (m r B k : Nat) (α : Assignment n) (u : Fin r) (cu : Fin B) :
    Clause (multiCopyVarCount n m r B k) :=
  (List.finRange n).map fun i => ⟨mcPayloadVar cu (refVarD (m := m) u i (α i)), true⟩

private theorem mem_mcTrueLits {n m r B k : Nat} (α : Assignment n) (u : Fin r) (cu : Fin B)
    (i : Fin n) :
    ⟨mcPayloadVar cu (refVarD (m := m) u i (α i)), true⟩ ∈ mcTrueLits m r B k α u cu :=
  List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

private def mcAllFalseXorPairs (n m r B k : Nat) (u : Fin r) :
    List { p : Fin B × Clause (multiCopyVarCount n m r B k) //
      p.2 ∈ xorBlockClauses (mcPList n m r B k u p.1) false } :=
  (List.finRange B).flatMap fun c =>
    (xorBlockClauses (mcPList n m r B k u c) false).attach.map fun ⟨g, hg⟩ =>
      ⟨(c, g), hg⟩

private theorem mem_mcAllFalseXorPairs {n m r B k : Nat} (u : Fin r) (c : Fin B)
    {g : Clause (multiCopyVarCount n m r B k)}
    (hg : g ∈ xorBlockClauses (mcPList n m r B k u c) false) :
    ⟨(c, g), hg⟩ ∈ mcAllFalseXorPairs n m r B k u := by
  dsimp only [mcAllFalseXorPairs]
  refine List.mem_flatMap.mpr ⟨c, List.mem_finRange c, ?_⟩
  exact List.mem_map.mpr ⟨⟨g, hg⟩, List.mem_attach _ ⟨g, hg⟩, rfl⟩

private theorem mcAllFalseXorPairs_length_le (n m r B k : Nat) (u : Fin r) :
    (mcAllFalseXorPairs n m r B k u).length ≤ B * 2 ^ (k + 1) := by
  dsimp only [mcAllFalseXorPairs]
  let f : Fin B → List { p : Fin B × Clause _ //
      p.2 ∈ xorBlockClauses (mcPList n m r B k u p.1) false } := fun c =>
    (xorBlockClauses (mcPList n m r B k u c) false).attach.map fun ⟨g, hg⟩ => ⟨(c, g), hg⟩
  have hfl : ∀ cs : List (Fin B), (cs.flatMap f).length ≤ cs.length * 2 ^ (k + 1) := by
    intro cs
    induction cs with
    | nil => simp
    | cons c cs' ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
        have hfc : (f c).length ≤ 2 ^ (k + 1) := by
          dsimp only [f]
          rw [List.length_map, List.length_attach, ← (mcPList_spec n m r B k u c).1]
          exact (xorBlockClauses_spec (mcPList n m r B k u c) false).1
        omega
  simpa only [List.length_finRange] using hfl (List.finRange B)

private theorem mcDeriveA0AndFinishI0 {n : Nat} {F : CNF n} {r B k : Nat}
    (hr : 0 < r) (hB : 0 < B) (α : Assignment n) (hsat : F.eval α = true)
    (u : Fin r) (cu : Fin B) {gu : Clause (multiCopyVarCount n F.length r B k)}
    (hgu : gu ∈ xorBlockClauses (mcPList n F.length r B k u cu) false)
    (d : MCDeriv (multiCopyRefCNF F r B k))
    (hi0 : HasMCClause d
      (⟨mcPayloadVar cu (refVarI u 0), false⟩ :: (gu ++ mcTrueLits F.length r B k α u cu))) :
    ∃ d' : MCDeriv (multiCopyRefCNF F r B k),
      d'.steps.length ≤ d.steps.length + 3 * F.length + 4 ∧
      (∃ ext, d'.steps = d.steps ++ ext) ∧
      HasMCClause d' (gu ++ mcTrueLits F.length r B k α u cu) := by
  let m := F.length
  let base := gu ++ mcTrueLits m r B k α u cu
  obtain ⟨d₁, hl₁, ⟨e₁, he₁⟩, ha0⟩ := mcMapSteps
    (fun j : Fin m => ⟨mcPayloadVar cu (refVarI u ⟨j.val + 1, by omega⟩), false⟩ :: base)
    2 (List.finRange m) d fun j _ d_in _ => by
      have hce : (F[j]).eval α = true :=
        (List.all_eq_true.mp hsat) (F[j]) (List.getElem_mem j.isLt)
      obtain ⟨wit, hwit_mem, hwit_ev⟩ := mcExistsSatLit α hce
      have hpol : wit.sign = α wit.var := by
        cases hw : wit.sign <;> cases ha : α wit.var <;> simp_all [Lit.eval]
      let axC : Clause (refVarCount n m r) :=
        [⟨refVarI u ⟨j.val + 1, by omega⟩, false⟩, ⟨refVarD (m := m) u wit.var wit.sign, true⟩]
      have hax : axC ∈ refCNF F r :=
        mem_refCNF_of_block hr 18 (List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
          List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_map_of_mem hwit_mem⟩⟩)
      exact mcAdmitSingleRefAxiom hr hB hax (by simp [axC]) u
        (fun lt hlt => by
          rcases List.mem_cons.mp hlt with rfl | h2
          · exact refMentionIndex_refVarI u _
          · obtain rfl := List.mem_singleton.mp h2; exact refMentionIndex_refVarD u _ _)
        cu hgu _
        (fun lt hlt => List.mem_cons_of_mem _ (List.mem_append_left _ hlt))
        (fun lt hlt => by
          rcases List.mem_cons.mp hlt with rfl | h2
          · exact List.mem_cons_self
          · obtain rfl := List.mem_singleton.mp h2
            dsimp only [mcLiftLitSingle]
            rw [hpol]
            exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_mcTrueLits α u cu wit.var)))
        d_in
  let axI : Clause (refVarCount n m r) :=
    (List.finRange (m + 1)).map fun j => ⟨refVarI u j, true⟩
  have haxI : axI ∈ refCNF F r :=
    mem_refCNF_of_block hr 1 (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)
  let posI := (List.finRange m).map fun j : Fin m =>
    (⟨mcPayloadVar cu (refVarI u ⟨j.val + 1, by omega⟩), true⟩ :
      Lit (multiCopyVarCount n m r B k))
  let tgtI := ⟨mcPayloadVar cu (refVarI u 0), true⟩ :: (posI ++ base)
  obtain ⟨d₂, hl₂, ⟨e₂, he₂⟩, hI_all⟩ := mcAdmitSingleRefAxiom hr hB haxI
    (by simp [axI, List.finRange_succ]) u
    (fun lt hlt => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hlt; exact refMentionIndex_refVarI u j)
    cu hgu tgtI
    (fun lt hlt => List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hlt)))
    (fun lt hlt => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hlt
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
        exact List.mem_map.mpr ⟨j', List.mem_finRange j', rfl⟩)
    d₁
  obtain ⟨d₃, hl₃, ⟨e₃, he₃⟩, hposI⟩ := mcEmitResolve d₂ (mcPayloadVar cu (refVarI u 0))
    (posI ++ base) hI_all
    (hasMCClause_mono ⟨e₁ ++ e₂, by rw [he₂, he₁, List.append_assoc]⟩ hi0)
    List.mem_cons_self List.mem_cons_self
    (fun lt hlt => (List.mem_cons.mp hlt).elim Or.inl Or.inr)
    (fun lt hlt => by
      rcases List.mem_cons.mp hlt with rfl | htl
      · exact Or.inl rfl
      · exact Or.inr (List.mem_append_right _ htl))
  obtain ⟨d₄, hl₄, ⟨e₄, he₄⟩, hfin⟩ := cutPosList
    (fun j : Fin m => mcPayloadVar cu (refVarI u ⟨j.val + 1, by omega⟩)) base
    (List.finRange m) d₃ hposI
    (fun j hj => hasMCClause_mono ⟨e₂ ++ e₃, by rw [he₃, he₂, List.append_assoc]⟩ (ha0 j hj))
  refine ⟨d₄, ?_,
    ⟨e₁ ++ e₂ ++ e₃ ++ e₄, by
      rw [he₄, he₃, he₂, he₁]; simp only [List.append_assoc]⟩,
    hfin⟩
  simp only [List.length_finRange] at hl₁ hl₄
  omega

private theorem mcDeriveTrueZeroForGu {n : Nat} {F : CNF n} {r B k : Nat}
    (hr : 0 < r) (hB : 0 < B) (α : Assignment n) (hsat : F.eval α = true)
    (cu : Fin B) {gu : Clause (multiCopyVarCount n F.length r B k)}
    (hgu : gu ∈ xorBlockClauses (mcPList n F.length r B k ⟨0, hr⟩ cu) false)
    (d : MCDeriv (multiCopyRefCNF F r B k)) :
    ∃ d' : MCDeriv (multiCopyRefCNF F r B k),
      d'.steps.length ≤ d.steps.length + 3 * r + 3 * F.length + 12 ∧
      (∃ ext, d'.steps = d.steps ++ ext) ∧
      HasMCClause d' (gu ++ mcTrueLits F.length r B k α ⟨0, hr⟩ cu) := by
  let m := F.length
  let u0 : Fin r := ⟨0, hr⟩
  let base := gu ++ mcTrueLits m r B k α u0 cu
  let r0Base := ⟨mcPayloadVar cu (refVarR (n := n) (m := m) u0 0), true⟩ :: base
  obtain ⟨d₁, hl₁, ⟨e₁, he₁⟩, hR_neg⟩ := mcMapSteps
    (fun v : Fin r =>
      ⟨mcPayloadVar cu (refVarR (n := n) (m := m) u0 ⟨v.val + 1, by omega⟩), false⟩ :: r0Base)
    2 (List.finRange r) d fun v _ d_in _ => by
      let axR : Clause (refVarCount n m r) :=
        [⟨refVarR (n := n) (m := m) u0 ⟨v.val + 1, by omega⟩, false⟩]
      have haxR : axR ∈ refCNF F r :=
        mem_refCNF_of_block hr 13
          (List.mem_filterMap.mpr ⟨(u0, v), mem_mkPairs (u0, v),
            by dsimp only; rw [ite_pos_eq (Nat.zero_le v.val)]⟩)
      exact mcAdmitSingleRefAxiom hr hB haxR (by simp [axR]) u0
        (fun lt hlt => by
          obtain rfl := List.mem_singleton.mp hlt; exact refMentionIndex_refVarR u0 _)
        cu hgu _
        (fun lt hlt => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hlt)))
        (fun lt hlt => by obtain rfl := List.mem_singleton.mp hlt; exact List.mem_cons_self)
        d_in
  let axAllR : Clause (refVarCount n m r) :=
    (List.finRange (r + 1)).map fun v => ⟨refVarR (n := n) (m := m) u0 v, true⟩
  have haxAllR : axAllR ∈ refCNF F r :=
    mem_refCNF_of_block hr 3 (List.mem_map.mpr ⟨u0, List.mem_finRange u0, rfl⟩)
  let posR := (List.finRange r).map fun v : Fin r =>
    (⟨mcPayloadVar cu (refVarR (n := n) (m := m) u0 ⟨v.val + 1, by omega⟩), true⟩ :
      Lit (multiCopyVarCount n m r B k))
  obtain ⟨d₂, hl₂, ⟨e₂, he₂⟩, hR_pos⟩ := mcAdmitSingleRefAxiom hr hB haxAllR
    (by simp [axAllR, List.finRange_succ]) u0
    (fun lt hlt => by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hlt; exact refMentionIndex_refVarR u0 v)
    cu hgu (posR ++ r0Base)
    (fun lt hlt => List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hlt)))
    (fun lt hlt => by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hlt
      rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨v', rfl⟩
      · exact List.mem_append_right _ List.mem_cons_self
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨v', List.mem_finRange v', rfl⟩))
    d₁
  obtain ⟨d₃, hl₃, ⟨e₃, he₃⟩, hr0⟩ := cutPosList
    (fun v : Fin r => mcPayloadVar cu (refVarR (n := n) (m := m) u0 ⟨v.val + 1, by omega⟩))
    r0Base (List.finRange r) d₂ hR_pos
    (fun v hv => hasMCClause_mono ⟨e₂, he₂⟩ (hR_neg v hv))
  let ax11 : Clause (refVarCount n m r) :=
    [⟨refVarI u0 0, false⟩, ⟨refVarR (n := n) (m := m) u0 0, false⟩]
  have hax11 : ax11 ∈ refCNF F r :=
    mem_refCNF_of_block hr 11 (List.mem_map.mpr ⟨u0, List.mem_finRange u0, rfl⟩)
  let i0Tgt := ⟨mcPayloadVar cu (refVarI u0 0), false⟩ :: base
  obtain ⟨d₄, hl₄, ⟨e₄, he₄⟩, hc11⟩ := mcAdmitSingleRefAxiom hr hB hax11 (by simp [ax11]) u0
    (fun lt hlt => by
      rcases List.mem_cons.mp hlt with rfl | h2
      · exact refMentionIndex_refVarI u0 0
      · obtain rfl := List.mem_singleton.mp h2; exact refMentionIndex_refVarR u0 0)
    cu hgu (⟨mcPayloadVar cu (refVarR (n := n) (m := m) u0 0), false⟩ :: i0Tgt)
    (fun lt hlt => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hlt)))
    (fun lt hlt => by
      rcases List.mem_cons.mp hlt with rfl | h2
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp h2; exact List.mem_cons_self)
    d₃
  obtain ⟨d₅, hl₅, ⟨e₅, he₅⟩, hi0⟩ := mcEmitResolve d₄
    (mcPayloadVar cu (refVarR (n := n) (m := m) u0 0)) i0Tgt
    (hasMCClause_mono ⟨e₄, he₄⟩ hr0) hc11 List.mem_cons_self List.mem_cons_self
    (fun lt hlt => by
      rcases List.mem_cons.mp hlt with rfl | htl
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ htl))
    (fun lt hlt => (List.mem_cons.mp hlt).elim Or.inl Or.inr)
  obtain ⟨d₆, hl₆, ⟨e₆, he₆⟩, hfin⟩ := mcDeriveA0AndFinishI0 hr hB α hsat u0 cu hgu d₅ hi0
  refine ⟨d₆, ?_,
    ⟨e₁ ++ e₂ ++ e₃ ++ e₄ ++ e₅ ++ e₆, by
      rw [he₆, he₅, he₄, he₃, he₂, he₁]; simp only [List.append_assoc]⟩,
    hfin⟩
  simp only [List.length_finRange] at hl₁ hl₃
  omega

private theorem mcDeriveEdgePairForGv {n : Nat} {F : CNF n} {r B k : Nat}
    (hr : 0 < r) (hB : 0 < B) (α : Assignment n)
    {u v : Fin r} (hvu : v.val < u.val) (i : Fin n)
    (cu cv : Fin B) {gu gv : Clause (multiCopyVarCount n F.length r B k)}
    (hgu : gu ∈ xorBlockClauses (mcPList n F.length r B k u cu) false)
    (hgv : gv ∈ xorBlockClauses (mcPList n F.length r B k v cv) false)
    (d : MCDeriv (multiCopyRefCNF F r B k))
    (htrue_v : HasMCClause d (gv ++ mcTrueLits F.length r B k α v cv)) :
    let eRefVar : Fin (refVarCount n F.length r) :=
      if α i then refVarL u ⟨v.val + 1, by omega⟩ else refVarR u ⟨v.val + 1, by omega⟩
    let edgeBase : Clause (multiCopyVarCount n F.length r B k) :=
      ⟨mcPayloadVar cu eRefVar, false⟩ ::
        ⟨mcPayloadVar cu (refVarV u ⟨i.val + 1, by omega⟩), false⟩ ::
        (gu ++ mcTrueLits F.length r B k α u cu)
    ∃ d' : MCDeriv (multiCopyRefCNF F r B k),
      d'.steps.length ≤ d.steps.length + 3 * n + 8 ∧
      (∃ ext, d'.steps = d.steps ++ ext) ∧
      HasMCClause d' (gv ++ edgeBase) := by
  classical
  let m := F.length
  have huv : u ≠ v := fun heq => by rw [heq] at hvu; exact Nat.lt_irrefl _ hvu
  let eRefVar : Fin (refVarCount n m r) :=
    if α i then refVarL u ⟨v.val + 1, by omega⟩ else refVarR u ⟨v.val + 1, by omega⟩
  have he_idx : refMentionIndex eRefVar = u := by
    dsimp only [eRefVar]
    cases α i
    · exact refMentionIndex_refVarR u _
    · exact refMentionIndex_refVarL u _
  let edgeBase : Clause (multiCopyVarCount n m r B k) :=
    ⟨mcPayloadVar cu eRefVar, false⟩ ::
      ⟨mcPayloadVar cu (refVarV u ⟨i.val + 1, by omega⟩), false⟩ ::
      (gu ++ mcTrueLits m r B k α u cu)
  let targetGv := gv ++ edgeBase
  have hgu_in : ∀ lt ∈ gu, lt ∈ targetGv := fun lt hlt =>
    List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hlt)))
  have hgv_in : ∀ lt ∈ gv, lt ∈ targetGv := fun lt hlt => List.mem_append_left _ hlt
  let axMain : Clause (refVarCount n m r) :=
    [⟨eRefVar, false⟩, ⟨refVarV u ⟨i.val + 1, by omega⟩, false⟩, ⟨refVarD v i (!(α i)), true⟩]
  have haxMain : axMain ∈ refCNF F r := by
    dsimp only [axMain, eRefVar]
    cases hα : α i
    · exact mem_refCNF_of_block hr 15 (List.mem_flatMap.mpr ⟨(u, v), mem_mkPairs (u, v),
        List.mem_map.mpr ⟨i, List.mem_finRange i, by simp⟩⟩)
    · exact mem_refCNF_of_block hr 14 (List.mem_flatMap.mpr ⟨(u, v), mem_mkPairs (u, v),
        List.mem_map.mpr ⟨i, List.mem_finRange i, by simp⟩⟩)
  obtain ⟨d₁, hl₁, ⟨e₁, he₁⟩, hmain⟩ := mcAdmitPairRefAxiom hr hB haxMain huv
    ⟨⟨eRefVar, false⟩, List.mem_cons_self, he_idx⟩
    ⟨⟨refVarD v i (!(α i)), true⟩, by simp [axMain], refMentionIndex_refVarD v i _⟩
    (fun lt hlt => by
      simp only [axMain, List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with rfl | rfl | rfl
      · exact Or.inl he_idx
      · exact Or.inl (refMentionIndex_refVarV u _)
      · exact Or.inr (refMentionIndex_refVarD v i _))
    cu cv hgu hgv (⟨mcPayloadVar cv (refVarD v i (!(α i))), true⟩ :: targetGv)
    (fun lt hlt => List.mem_cons_of_mem _ (hgu_in lt hlt))
    (fun lt hlt => List.mem_cons_of_mem _ (hgv_in lt hlt))
    (fun lt hlt => by
      simp only [axMain, List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with rfl | rfl | rfl
      · dsimp only [mcLiftLitPair]; rw [ite_pos_eq he_idx]
        exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
      · dsimp only [mcLiftLitPair]; rw [ite_pos_eq (refMentionIndex_refVarV u _)]
        exact List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · dsimp only [mcLiftLitPair]
        rw [ite_neg_eq (by rw [refMentionIndex_refVarD]; exact Ne.symm huv)]
        exact List.mem_cons_self)
    d
  let ax19 : Clause (refVarCount n m r) :=
    [⟨refVarD v i false, false⟩, ⟨refVarD v i true, false⟩]
  have hax19 : ax19 ∈ refCNF F r :=
    mem_refCNF_of_block hr 19 (List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
      List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩)
  let flipTgt := ⟨mcPayloadVar cv (refVarD v i (α i)), false⟩ :: targetGv
  obtain ⟨d₂, hl₂, ⟨e₂, he₂⟩, hc19⟩ := mcAdmitSingleRefAxiom hr hB hax19 (by simp [ax19]) v
    (fun lt hlt => by
      rcases List.mem_cons.mp hlt with rfl | h2
      · exact refMentionIndex_refVarD v i false
      · obtain rfl := List.mem_singleton.mp h2; exact refMentionIndex_refVarD v i true)
    cv hgv (⟨mcPayloadVar cv (refVarD v i (!(α i))), false⟩ :: flipTgt)
    (fun lt hlt => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hgv_in lt hlt)))
    (fun lt hlt => by
      rcases List.mem_cons.mp hlt with rfl | h2
      · cases hα : α i
        · simp only [flipTgt, hα]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · simp only [hα, Bool.not_true]; exact List.mem_cons_self
      · obtain rfl := List.mem_singleton.mp h2
        cases hα : α i
        · simp only [hα, Bool.not_false]; exact List.mem_cons_self
        · simp only [flipTgt, hα]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    d₁
  obtain ⟨d₃, hl₃, ⟨e₃, he₃⟩, hflip⟩ := mcEmitResolve d₂
    (mcPayloadVar cv (refVarD v i (!(α i)))) flipTgt
    (hasMCClause_mono ⟨e₂, he₂⟩ hmain) hc19 List.mem_cons_self List.mem_cons_self
    (fun lt hlt => by
      rcases List.mem_cons.mp hlt with rfl | htl
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ htl))
    (fun lt hlt => (List.mem_cons.mp hlt).elim Or.inl Or.inr)
  let restI := (List.finRange n).filter (· != i)
  let posRest := restI.map fun i' =>
    (⟨mcPayloadVar cv (refVarD v i' (α i')), true⟩ : Lit (multiCopyVarCount n m r B k))
  obtain ⟨d₄, hl₄, ⟨e₄, he₄⟩, hpost⟩ := mcEmitResolve d₃
    (mcPayloadVar cv (refVarD v i (α i))) (posRest ++ targetGv)
    (hasMCClause_mono ⟨e₁ ++ e₂ ++ e₃, by rw [he₃, he₂, he₁]; simp only [List.append_assoc]⟩ htrue_v)
    hflip
    (List.mem_append_right _ (mem_mcTrueLits α v cv i))
    List.mem_cons_self
    (fun lt hlt => by
      rcases List.mem_append.mp hlt with hL | hR
      · exact Or.inr (List.mem_append_right _ (hgv_in lt hL))
      · obtain ⟨i', _, rfl⟩ := List.mem_map.mp hR
        by_cases heq : i' = i
        · subst heq; exact Or.inl rfl
        · refine Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨i', ?_, rfl⟩))
          simp [restI, heq])
    (fun lt hlt => by
      rcases List.mem_cons.mp hlt with rfl | htl
      · exact Or.inl rfl
      · exact Or.inr (List.mem_append_right _ htl))
  obtain ⟨d₅, hl₅, ⟨e₅, he₅⟩, htrs⟩ := mcMapSteps
    (fun i' : Fin n => ⟨mcPayloadVar cv (refVarD v i' (α i')), false⟩ :: targetGv)
    2 restI d₄ fun i' hi' d_in _ => by
      have hne_i : i ≠ i' := by
        simp only [restI, List.mem_filter, bne_iff_ne] at hi'
        exact Ne.symm hi'.2
      let axT : Clause (refVarCount n m r) :=
        [⟨eRefVar, false⟩, ⟨refVarV u ⟨i.val + 1, by omega⟩, false⟩,
          ⟨refVarD v i' (α i'), false⟩, ⟨refVarD u i' (α i'), true⟩]
      have haxT : axT ∈ refCNF F r := by
        dsimp only [axT, eRefVar]
        cases hα : α i
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine mem_refCNF_of_block hr 17 (List.mem_flatMap.mpr ⟨(u, v), mem_mkPairs (u, v),
            List.mem_flatMap.mpr ⟨(i, i'), mem_mkPairs (i, i'), ?_⟩⟩)
          rw [ite_pos_eq hne_i]
          exact List.mem_map.mpr ⟨α i', by cases α i' <;> simp, rfl⟩
        · simp only [↓reduceIte]
          refine mem_refCNF_of_block hr 16 (List.mem_flatMap.mpr ⟨(u, v), mem_mkPairs (u, v),
            List.mem_flatMap.mpr ⟨(i, i'), mem_mkPairs (i, i'), ?_⟩⟩)
          rw [ite_pos_eq hne_i]
          exact List.mem_map.mpr ⟨α i', by cases α i' <;> simp, rfl⟩
      exact mcAdmitPairRefAxiom hr hB haxT huv
        ⟨⟨eRefVar, false⟩, List.mem_cons_self, he_idx⟩
        ⟨⟨refVarD v i' (α i'), false⟩, by simp [axT], refMentionIndex_refVarD v i' _⟩
        (fun lt hlt => by
          simp only [axT, List.mem_cons, List.mem_nil_iff, or_false] at hlt
          rcases hlt with rfl | rfl | rfl | rfl
          · exact Or.inl he_idx
          · exact Or.inl (refMentionIndex_refVarV u _)
          · exact Or.inr (refMentionIndex_refVarD v i' _)
          · exact Or.inl (refMentionIndex_refVarD u i' _))
        cu cv hgu hgv _
        (fun lt hlt => List.mem_cons_of_mem _ (hgu_in lt hlt))
        (fun lt hlt => List.mem_cons_of_mem _ (hgv_in lt hlt))
        (fun lt hlt => by
          simp only [axT, List.mem_cons, List.mem_nil_iff, or_false] at hlt
          rcases hlt with rfl | rfl | rfl | rfl
          · dsimp only [mcLiftLitPair]; rw [ite_pos_eq he_idx]
            exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
          · dsimp only [mcLiftLitPair]; rw [ite_pos_eq (refMentionIndex_refVarV u _)]
            exact List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
          · dsimp only [mcLiftLitPair]
            rw [ite_neg_eq (by rw [refMentionIndex_refVarD]; exact Ne.symm huv)]
            exact List.mem_cons_self
          · dsimp only [mcLiftLitPair]; rw [ite_pos_eq (refMentionIndex_refVarD u i' _)]
            exact List.mem_cons_of_mem _ (List.mem_append_right _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_append_right _ (mem_mcTrueLits α u cu i'))))))
        d_in
  obtain ⟨d₆, hl₆, ⟨e₆, he₆⟩, hfin⟩ := cutPosList
    (fun i' : Fin n => mcPayloadVar cv (refVarD v i' (α i'))) targetGv
    restI d₅ (hasMCClause_mono ⟨e₅, he₅⟩ hpost) htrs
  have hrest_len : restI.length ≤ n :=
    Nat.le_trans (List.length_filter_le _ _) (by simp)
  refine ⟨d₆, ?_,
    ⟨e₁ ++ e₂ ++ e₃ ++ e₄ ++ e₅ ++ e₆, by
      rw [he₆, he₅, he₄, he₃, he₂, he₁]; simp only [List.append_assoc]⟩,
    hfin⟩
  omega

private theorem mcDeriveTrueForGu {n : Nat} {F : CNF n} {r B k : Nat}
    (hr : 0 < r) (hB : 0 < B) (α : Assignment n) (hsat : F.eval α = true)
    (u : Fin r) (cu : Fin B) {gu : Clause (multiCopyVarCount n F.length r B k)}
    (hgu : gu ∈ xorBlockClauses (mcPList n F.length r B k u cu) false)
    (d : MCDeriv (multiCopyRefCNF F r B k))
    (hprev : ∀ (v : Fin r), v.val < u.val → ∀ (cv : Fin B) (gv : Clause _),
      gv ∈ xorBlockClauses (mcPList n F.length r B k v cv) false →
      HasMCClause d (gv ++ mcTrueLits F.length r B k α v cv)) :
    ∃ d' : MCDeriv (multiCopyRefCNF F r B k),
      d'.steps.length ≤
        d.steps.length +
          (32 * (8 ^ (k + 1)) * (r + 1) * (B + 1) * (n + 1) ^ 2 + 3 * (F.length + 1)) ∧
      (∃ ext, d'.steps = d.steps ++ ext) ∧
      HasMCClause d' (gu ++ mcTrueLits F.length r B k α u cu) := by
  let m := F.length
  let K2 := 2 ^ (k + 1)
  let K8 := 8 ^ (k + 1)
  have hK8_ge8 : 8 ≤ K8 := by
    dsimp only [K8]
    calc 8 = 8 ^ 1 := by simp
      _ ≤ 8 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hK2_le_K8 : K2 ≤ K8 := Nat.pow_le_pow_left (by decide : 2 ≤ 8) (k + 1)
  by_cases hu0 : u.val = 0
  · have hueq : u = ⟨0, hr⟩ := Fin.ext hu0
    subst hueq
    obtain ⟨d', hl', he', hfin⟩ := mcDeriveTrueZeroForGu hr hB α hsat cu hgu d
    refine ⟨d', ?_, he', hfin⟩
    have h1 : 3 * r + 12 ≤ 12 * (r + 1) := by omega
    have h2 : 12 * (r + 1) ≤ 32 * K8 * (r + 1) * (B + 1) * (n + 1) ^ 2 := by
      have hp : 1 ≤ K8 * (B + 1) * (n + 1) ^ 2 :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos (Nat.succ_pos n))
      calc 12 * (r + 1) ≤ 32 * (r + 1) * 1 := by omega
        _ ≤ 32 * (r + 1) * (K8 * (B + 1) * (n + 1) ^ 2) := Nat.mul_le_mul_left _ hp
        _ = 32 * K8 * (r + 1) * (B + 1) * (n + 1) ^ 2 := by ring
    dsimp only [K8] at h2
    have h3F : 3 * (F.length + 1) = 3 * F.length + 3 := by ring
    omega
  · let base := gu ++ mcTrueLits m r B k α u cu
    let v0Base : Clause (multiCopyVarCount n m r B k) :=
      ⟨mcPayloadVar cu (refVarV u 0), true⟩ ::
        ⟨mcPayloadVar cu (refVarL u 0), true⟩ ::
        ⟨mcPayloadVar cu (refVarR u 0), true⟩ :: base
    let stepPerV := B * K8 * (3 * n + 25)
    let stepPerI := r * stepPerV + r + 3
    obtain ⟨d₁, hl₁, ⟨e₁, he₁⟩, hvBranches⟩ := mcMapSteps
      (fun i : Fin n => ⟨mcPayloadVar cu (refVarV u ⟨i.val + 1, by omega⟩), false⟩ :: v0Base)
      stepPerI (List.finRange n) d fun i _ d_in ⟨e_in, he_in⟩ => by
        let eRef0 : Fin (refVarCount n m r) :=
          if α i then refVarL u 0 else refVarR u 0
        let midBase : Clause (multiCopyVarCount n m r B k) :=
          ⟨mcPayloadVar cu eRef0, true⟩ ::
            ⟨mcPayloadVar cu (refVarV u ⟨i.val + 1, by omega⟩), false⟩ :: base
        let eRefFn : Fin r → Fin (refVarCount n m r) := fun v =>
          if α i then refVarL u ⟨v.val + 1, by omega⟩ else refVarR u ⟨v.val + 1, by omega⟩
        obtain ⟨dv₁, hlv₁, ⟨ev₁, hev₁⟩, hedges⟩ := mcMapSteps
          (fun v : Fin r => ⟨mcPayloadVar cu (eRefFn v), false⟩ :: midBase)
          stepPerV (List.finRange r) d_in fun v _ d_v ⟨e_v, he_v⟩ => by
            by_cases hvu : v.val < u.val
            · let edgeBase : Clause (multiCopyVarCount n m r B k) :=
                ⟨mcPayloadVar cu (eRefFn v), false⟩ ::
                  ⟨mcPayloadVar cu (refVarV u ⟨i.val + 1, by omega⟩), false⟩ :: base
              obtain ⟨dc₁, hlc₁, ⟨ec₁, hec₁⟩, hall_cg⟩ := mcMapSteps
                (fun x : { p : Fin B × Clause _ //
                    p.2 ∈ xorBlockClauses (mcPList n m r B k v p.1) false } =>
                  x.1.2 ++ edgeBase)
                (3 * n + 8) (mcAllFalseXorPairs n m r B k v) d_v
                fun ⟨⟨cv, gv⟩, hgv⟩ _ d_cg ⟨e_cg, he_cg⟩ =>
                  mcDeriveEdgePairForGv hr hB α hvu i cu cv hgu hgv d_cg
                    (hasMCClause_mono
                      ⟨e_in ++ e_v ++ e_cg, by
                        rw [he_cg, he_v, he_in]; simp only [List.append_assoc]⟩
                      (hprev v hvu cv gv hgv))
              obtain ⟨dc₂, hlc₂, ⟨ec₂, hec₂⟩, hedgeB⟩ := elimCopyChain hr hB v edgeBase dc₁
                fun cv gv hgv => hall_cg ⟨(cv, gv), hgv⟩ (mem_mcAllFalseXorPairs v cv hgv)
              obtain ⟨dc₃, hlc₃, ⟨ec₃, hec₃⟩, hmid_v⟩ := mcEmitWeaken dc₂
                (⟨mcPayloadVar cu (eRefFn v), false⟩ :: midBase) hedgeB fun lt hlt => by
                  rcases List.mem_cons.mp hlt with rfl | htl
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htl)
              refine ⟨dc₃, ?_,
                ⟨ec₁ ++ ec₂ ++ ec₃, by rw [hec₃, hec₂, hec₁]; simp only [List.append_assoc]⟩,
                hmid_v⟩
              have hpair_bd := mcAllFalseXorPairs_length_le n m r B k v
              have hm1 : (mcAllFalseXorPairs n m r B k v).length * (3 * n + 8) ≤
                  B * K8 * (3 * n + 8) := by
                calc (mcAllFalseXorPairs n m r B k v).length * (3 * n + 8)
                    ≤ (B * K2) * (3 * n + 8) := Nat.mul_le_mul_right _ hpair_bd
                  _ ≤ (B * K8) * (3 * n + 8) :=
                      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left B hK2_le_K8)
              have hm2 : B * K8 * (3 * n + 8) + 16 * K8 * B + 1 ≤ stepPerV := by
                have hBK8 : 1 ≤ B * K8 := Nat.mul_pos hB (by omega)
                dsimp only [stepPerV]
                calc B * K8 * (3 * n + 8) + 16 * K8 * B + 1
                    = B * K8 * (3 * n + 24) + 1 := by ring
                  _ ≤ B * K8 * (3 * n + 24) + B * K8 := Nat.add_le_add_left hBK8 _
                  _ = B * K8 * (3 * n + 25) := by ring
              dsimp only [K8] at hm1 hm2
              omega
            · have hle_uv : u.val ≤ v.val := Nat.le_of_not_lt hvu
              let axO : Clause (refVarCount n m r) := [⟨eRefFn v, false⟩]
              have haxO : axO ∈ refCNF F r := by
                dsimp only [axO, eRefFn]
                cases hα : α i
                · exact mem_refCNF_of_block hr 13
                    (List.mem_filterMap.mpr ⟨(u, v), mem_mkPairs (u, v), by simp [hle_uv]⟩)
                · exact mem_refCNF_of_block hr 12
                    (List.mem_filterMap.mpr ⟨(u, v), mem_mkPairs (u, v), by simp [hle_uv]⟩)
              obtain ⟨dc₁, hlc₁, hec₁, hmid_v⟩ := mcAdmitSingleRefAxiom hr hB haxO
                (by simp [axO]) u
                (fun lt hlt => by
                  obtain rfl := List.mem_singleton.mp hlt
                  dsimp only [eRefFn]
                  cases α i
                  · exact refMentionIndex_refVarR u _
                  · exact refMentionIndex_refVarL u _)
                cu hgu (⟨mcPayloadVar cu (eRefFn v), false⟩ :: midBase)
                (fun lt hlt => List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hlt))))
                (fun lt hlt => by obtain rfl := List.mem_singleton.mp hlt; exact List.mem_cons_self)
                d_v
              refine ⟨dc₁, ?_, hec₁, hmid_v⟩
              have h2_le : 2 ≤ stepPerV := by
                have hBK8 : 8 ≤ B * K8 := by
                  calc 8 = 1 * 8 := by simp
                    _ ≤ B * K8 := Nat.mul_le_mul hB hK8_ge8
                dsimp only [stepPerV]
                calc 2 ≤ 8 * 25 := by decide
                  _ ≤ (B * K8) * (3 * n + 25) := Nat.mul_le_mul hBK8 (by omega)
              omega
        -- Admit Block 2/3: ⋁_{v=0}^r eRef(u, v)
        let axEdgeAll : Clause (refVarCount n m r) :=
          (List.finRange (r + 1)).map fun v =>
            ⟨if α i then refVarL u v else refVarR u v, true⟩
        have haxEdgeAll : axEdgeAll ∈ refCNF F r := by
          dsimp only [axEdgeAll]
          cases hα : α i
          · exact mem_refCNF_of_block hr 3 (List.mem_map.mpr ⟨u, List.mem_finRange u, by simp⟩)
          · exact mem_refCNF_of_block hr 2 (List.mem_map.mpr ⟨u, List.mem_finRange u, by simp⟩)
        let posE := (List.finRange r).map fun v : Fin r =>
          (⟨mcPayloadVar cu (eRefFn v), true⟩ : Lit (multiCopyVarCount n m r B k))
        obtain ⟨dv₂, hlv₂, ⟨ev₂, hev₂⟩, hE_pos⟩ := mcAdmitSingleRefAxiom hr hB haxEdgeAll
          (by simp [axEdgeAll, List.finRange_succ]) u
          (fun lt hlt => by
            obtain ⟨v, _, rfl⟩ := List.mem_map.mp hlt
            cases α i
            · exact refMentionIndex_refVarR u v
            · exact refMentionIndex_refVarL u v)
          cu hgu (posE ++ midBase)
          (fun lt hlt => List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hlt))))
          (fun lt hlt => by
            obtain ⟨v, _, rfl⟩ := List.mem_map.mp hlt
            rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨v', rfl⟩
            · exact List.mem_append_right _ List.mem_cons_self
            · refine List.mem_append_left _ (List.mem_map.mpr ⟨v', List.mem_finRange v', ?_⟩)
              have hv_eq : (⟨v'.val + 1, by omega⟩ : Fin (r + 1)) = v'.succ := Fin.ext rfl
              dsimp only [eRefFn, mcLiftLitSingle]
              rw [hv_eq])
          dv₁
        obtain ⟨dv₃, hlv₃, ⟨ev₃, hev₃⟩, hmid⟩ := cutPosList
          (fun v : Fin r => mcPayloadVar cu (eRefFn v)) midBase
          (List.finRange r) dv₂ hE_pos
          (fun v hv => hasMCClause_mono ⟨ev₂, hev₂⟩ (hedges v hv))
        obtain ⟨dv₄, hlv₄, ⟨ev₄, hev₄⟩, hvb⟩ := mcEmitWeaken dv₃
          (⟨mcPayloadVar cu (refVarV u ⟨i.val + 1, by omega⟩), false⟩ :: v0Base) hmid
          fun lt hlt => by
            rcases List.mem_cons.mp hlt with rfl | htl
            · dsimp only [eRef0, v0Base]
              cases α i <;> simp
            · rcases List.mem_cons.mp htl with rfl | htl'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htl')))
        refine ⟨dv₄, ?_,
          ⟨ev₁ ++ ev₂ ++ ev₃ ++ ev₄, by
            rw [hev₄, hev₃, hev₂, hev₁]; simp only [List.append_assoc]⟩,
          hvb⟩
        simp only [List.length_finRange] at hlv₁ hlv₃
        dsimp only [stepPerI]
        omega
    -- Admit Block 0: ⋁_{i=0}^n V[u, i], cut V[u, 1..n] to get v0Base
    let axAllV : Clause (refVarCount n m r) :=
      (List.finRange (n + 1)).map fun i => ⟨refVarV (m := m) u i, true⟩
    have haxAllV : axAllV ∈ refCNF F r :=
      mem_refCNF_of_block hr 0 (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)
    let posV := (List.finRange n).map fun i : Fin n =>
      (⟨mcPayloadVar cu (refVarV u ⟨i.val + 1, by omega⟩), true⟩ :
        Lit (multiCopyVarCount n m r B k))
    obtain ⟨d₂, hl₂, ⟨e₂, he₂⟩, hV_pos⟩ := mcAdmitSingleRefAxiom hr hB haxAllV
      (by simp [axAllV, List.finRange_succ]) u
      (fun lt hlt => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hlt; exact refMentionIndex_refVarV u i)
      cu hgu (posV ++ v0Base)
      (fun lt hlt => List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hlt)))))
      (fun lt hlt => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hlt
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · exact List.mem_append_right _ List.mem_cons_self
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨i', List.mem_finRange i', rfl⟩))
      d₁
    obtain ⟨d₃, hl₃, ⟨e₃, he₃⟩, hv0⟩ := cutPosList
      (fun i : Fin n => mcPayloadVar cu (refVarV u ⟨i.val + 1, by omega⟩)) v0Base
      (List.finRange n) d₂ hV_pos
      (fun i hi => hasMCClause_mono ⟨e₂, he₂⟩ (hvBranches i hi))
    -- Cut V[u, 0] via Block 8, L[u, 0] via Block 10, R[u, 0] via Block 11
    let i0Base := ⟨mcPayloadVar cu (refVarI u 0), false⟩ :: base
    let l0Base := ⟨mcPayloadVar cu (refVarL u 0), true⟩ ::
      ⟨mcPayloadVar cu (refVarR u 0), true⟩ :: i0Base
    let r0Base := ⟨mcPayloadVar cu (refVarR u 0), true⟩ :: i0Base
    let ax8 : Clause (refVarCount n m r) := [⟨refVarI u 0, false⟩, ⟨refVarV u 0, false⟩]
    have hax8 : ax8 ∈ refCNF F r :=
      mem_refCNF_of_block hr 8 (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)
    obtain ⟨d₄, hl₄, ⟨e₄, he₄⟩, hc8⟩ := mcAdmitSingleRefAxiom hr hB hax8 (by simp [ax8]) u
      (fun lt hlt => by
        rcases List.mem_cons.mp hlt with rfl | h2
        · exact refMentionIndex_refVarI u 0
        · obtain rfl := List.mem_singleton.mp h2; exact refMentionIndex_refVarV u 0)
      cu hgu (⟨mcPayloadVar cu (refVarV u 0), false⟩ :: l0Base)
      (fun lt hlt => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hlt)))))
      (fun lt hlt => by
        rcases List.mem_cons.mp hlt with rfl | h2
        · exact List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        · obtain rfl := List.mem_singleton.mp h2; exact List.mem_cons_self)
      d₃
    obtain ⟨d₅, hl₅, ⟨e₅, he₅⟩, hl0⟩ := mcEmitResolve d₄ (mcPayloadVar cu (refVarV u 0)) l0Base
      (hasMCClause_mono ⟨e₄, he₄⟩ hv0) hc8 List.mem_cons_self List.mem_cons_self
      (fun lt hlt => by
        rcases List.mem_cons.mp hlt with rfl | htl
        · exact Or.inl rfl
        · rcases List.mem_cons.mp htl with rfl | htl'
          · exact Or.inr List.mem_cons_self
          · rcases List.mem_cons.mp htl' with rfl | htl''
            · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
            · exact Or.inr (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htl''))))
      (fun lt hlt => (List.mem_cons.mp hlt).elim Or.inl Or.inr)
    let ax10 : Clause (refVarCount n m r) := [⟨refVarI u 0, false⟩, ⟨refVarL u 0, false⟩]
    have hax10 : ax10 ∈ refCNF F r :=
      mem_refCNF_of_block hr 10 (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)
    obtain ⟨d₆, hl₆, ⟨e₆, he₆⟩, hc10⟩ := mcAdmitSingleRefAxiom hr hB hax10 (by simp [ax10]) u
      (fun lt hlt => by
        rcases List.mem_cons.mp hlt with rfl | h2
        · exact refMentionIndex_refVarI u 0
        · obtain rfl := List.mem_singleton.mp h2; exact refMentionIndex_refVarL u 0)
      cu hgu (⟨mcPayloadVar cu (refVarL u 0), false⟩ :: r0Base)
      (fun lt hlt => List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hlt))))
      (fun lt hlt => by
        rcases List.mem_cons.mp hlt with rfl | h2
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · obtain rfl := List.mem_singleton.mp h2; exact List.mem_cons_self)
      d₅
    obtain ⟨d₇, hl₇, ⟨e₇, he₇⟩, hr0⟩ := mcEmitResolve d₆ (mcPayloadVar cu (refVarL u 0)) r0Base
      (hasMCClause_mono ⟨e₆, he₆⟩ hl0) hc10 List.mem_cons_self List.mem_cons_self
      (fun lt hlt => (List.mem_cons.mp hlt).elim Or.inl Or.inr)
      (fun lt hlt => (List.mem_cons.mp hlt).elim Or.inl Or.inr)
    let ax11 : Clause (refVarCount n m r) := [⟨refVarI u 0, false⟩, ⟨refVarR u 0, false⟩]
    have hax11 : ax11 ∈ refCNF F r :=
      mem_refCNF_of_block hr 11 (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)
    obtain ⟨d₈, hl₈, ⟨e₈, he₈⟩, hc11⟩ := mcAdmitSingleRefAxiom hr hB hax11 (by simp [ax11]) u
      (fun lt hlt => by
        rcases List.mem_cons.mp hlt with rfl | h2
        · exact refMentionIndex_refVarI u 0
        · obtain rfl := List.mem_singleton.mp h2; exact refMentionIndex_refVarR u 0)
      cu hgu (⟨mcPayloadVar cu (refVarR u 0), false⟩ :: i0Base)
      (fun lt hlt => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hlt)))
      (fun lt hlt => by
        rcases List.mem_cons.mp hlt with rfl | h2
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · obtain rfl := List.mem_singleton.mp h2; exact List.mem_cons_self)
      d₇
    obtain ⟨d₉, hl₉, ⟨e₉, he₉⟩, hi0⟩ := mcEmitResolve d₈ (mcPayloadVar cu (refVarR u 0)) i0Base
      (hasMCClause_mono ⟨e₈, he₈⟩ hr0) hc11 List.mem_cons_self List.mem_cons_self
      (fun lt hlt => (List.mem_cons.mp hlt).elim Or.inl Or.inr)
      (fun lt hlt => (List.mem_cons.mp hlt).elim Or.inl Or.inr)
    obtain ⟨d₁₀, hl₁₀, ⟨e₁₀, he₁₀⟩, hfin⟩ := mcDeriveA0AndFinishI0 hr hB α hsat u cu hgu d₉ hi0
    refine ⟨d₁₀, ?_,
      ⟨e₁ ++ e₂ ++ e₃ ++ e₄ ++ e₅ ++ e₆ ++ e₇ ++ e₈ ++ e₉ ++ e₁₀, by
        rw [he₁₀, he₉, he₈, he₇, he₆, he₅, he₄, he₃, he₂, he₁]
        simp only [List.append_assoc]⟩,
      hfin⟩
    simp only [List.length_finRange] at hl₁ hl₃
    have h_quad : n * stepPerI + n + 12 ≤ 32 * K8 * (r + 1) * (B + 1) * (n + 1) ^ 2 := by
      dsimp only [stepPerI, stepPerV]
      have h3n25 : 3 * n + 25 ≤ 25 * (n + 1) := by omega
      have hB1 : B ≤ B + 1 := Nat.le_succ B
      have hr1 : r ≤ r + 1 := Nat.le_succ r
      have hn1 : n ≤ n + 1 := Nat.le_succ n
      have hmain_t : n * (r * (B * K8 * (3 * n + 25))) ≤
          25 * K8 * (r + 1) * (B + 1) * (n + 1) ^ 2 := by
        calc n * (r * (B * K8 * (3 * n + 25)))
            ≤ (n + 1) * ((r + 1) * ((B + 1) * K8 * (25 * (n + 1)))) :=
              Nat.mul_le_mul hn1
                (Nat.mul_le_mul hr1
                  (Nat.mul_le_mul (Nat.mul_le_mul_right K8 hB1) h3n25))
          _ = 25 * K8 * (r + 1) * (B + 1) * (n + 1) ^ 2 := by ring
      have hrem_t : n * (r + 3) + n + 12 ≤ 7 * K8 * (r + 1) * (B + 1) * (n + 1) ^ 2 := by
        have hKB : 16 ≤ K8 * (B + 1) := by
          calc 16 = 8 * 2 := by decide
            _ ≤ K8 * (B + 1) := Nat.mul_le_mul hK8_ge8 (by omega)
        let Z := (r + 1) * ((n + 1) * (n + 1))
        have hZ1 : 1 ≤ Z := Nat.mul_pos (Nat.succ_pos r) (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n))
        have hnr_Z : n * r ≤ Z := by
          dsimp only [Z]
          calc n * r = r * n := Nat.mul_comm n r
            _ ≤ (r + 1) * ((n + 1) * (n + 1)) :=
                Nat.mul_le_mul (Nat.le_succ r)
                  (Nat.le_trans (Nat.le_succ n) (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)))
        have hn_Z : n ≤ Z := by
          dsimp only [Z]
          calc n ≤ 1 * ((n + 1) * 1) := by omega
            _ ≤ (r + 1) * ((n + 1) * (n + 1)) :=
                Nat.mul_le_mul (Nat.succ_pos r) (Nat.mul_le_mul_left _ (Nat.succ_pos n))
        calc n * (r + 3) + n + 12
            = n * r + 4 * n + 12 := by ring
          _ ≤ Z + 4 * Z + 12 * Z := by omega
          _ = Z * 17 := by ring
          _ ≤ Z * (7 * (K8 * (B + 1))) := Nat.mul_le_mul_left Z (by omega)
          _ = 7 * K8 * (r + 1) * (B + 1) * (n + 1) ^ 2 := by dsimp only [Z]; ring
      have hexp : n * (r * (B * K8 * (3 * n + 25)) + r + 3) + n + 12 =
          n * (r * (B * K8 * (3 * n + 25))) + (n * (r + 3) + n + 12) := by ring
      have hsum32 : 25 * K8 * (r + 1) * (B + 1) * (n + 1) ^ 2 +
          7 * K8 * (r + 1) * (B + 1) * (n + 1) ^ 2 =
          32 * K8 * (r + 1) * (B + 1) * (n + 1) ^ 2 := by ring
      omega
    dsimp only [K8, m] at h_quad hl₁₀ ⊢
    have h3F : 3 * (F.length + 1) = 3 * F.length + 3 := by ring
    omega

/-- **Constructive Polynomial-Size `DAGRes` Refutation of `multiCopyRefCNF F r B k` (`F ∈ SAT`):**
Whenever `F.eval α = true`, `multiCopyRefCNF F r B k` admits an explicit `DAGResProof` of length
at most `64 * 16 ^ (k + 1) * (r + 1) ^ 2 * (B + 1) ^ 2 * (n + 1) ^ 2 +
8 * 2 ^ (k + 1) * (r + 1) * (B + 1) * (F.length + 1)`. -/
theorem multiCopyRef_sat_dagRes {n : Nat} (F : CNF n) (α : Assignment n)
    (hsat : F.eval α = true) (r B k : Nat) :
    ∃ δ : DAGResProof (multiCopyRefCNF F r B k),
      δ.size ≤
        64 * (16 ^ (k + 1)) * (r + 1) ^ 2 * (B + 1) ^ 2 * (n + 1) ^ 2 +
          8 * (2 ^ (k + 1)) * (r + 1) * (B + 1) * (F.length + 1) := by
  by_cases hr : 0 < r
  · by_cases hB : 0 < B
    · let m := F.length
      let K2 := 2 ^ (k + 1)
      let K8 := 8 ^ (k + 1)
      let K16 := 16 ^ (k + 1)
      have hK2_pos : 1 ≤ K2 := Nat.one_le_pow _ 2 (by decide)
      have hK16_eq : K2 * K8 = K16 := by
        dsimp only [K2, K8, K16]
        rw [← Nat.mul_pow]
      let stepGu := 32 * K8 * (r + 1) * (B + 1) * (n + 1) ^ 2 + 3 * (m + 1)
      let stepU := B * K2 * stepGu
      -- Inductively derive True(u, cu) for u < uBound
      have hallU : ∀ uBound : Nat, uBound ≤ r →
          ∃ d_u : MCDeriv (multiCopyRefCNF F r B k),
            d_u.steps.length ≤ uBound * stepU ∧
            (∀ (u : Fin r), u.val < uBound → ∀ (cu : Fin B) (gu : Clause _),
              gu ∈ xorBlockClauses (mcPList n m r B k u cu) false →
              HasMCClause d_u (gu ++ mcTrueLits m r B k α u cu)) := by
        intro uBound
        induction uBound with
        | zero =>
            intro _
            exact ⟨⟨[], rfl⟩, by simp, fun _ h => absurd h (Nat.not_lt_zero _)⟩
        | succ ub ih =>
            intro hub1
            obtain ⟨d_prev, hl_prev, hprev⟩ := ih (Nat.le_of_succ_le hub1)
            let uCur : Fin r := ⟨ub, hub1⟩
            obtain ⟨d_nx, hl_nx, ⟨e_nx, he_nx⟩, hcur⟩ := mcMapSteps
              (fun x : { p : Fin B × Clause _ //
                  p.2 ∈ xorBlockClauses (mcPList n m r B k uCur p.1) false } =>
                x.1.2 ++ mcTrueLits m r B k α uCur x.1.1)
              stepGu (mcAllFalseXorPairs n m r B k uCur) d_prev
              fun ⟨⟨cu, gu⟩, hgu⟩ _ d_in ⟨e_in, he_in⟩ => by
                dsimp only
                exact mcDeriveTrueForGu hr hB α hsat uCur cu hgu d_in
                  fun v hv cv gv hgv =>
                    hasMCClause_mono ⟨e_in, he_in⟩ (hprev v hv cv gv hgv)
            refine ⟨d_nx, ?_, fun u hu cu gu hgu => ?_⟩
            · have hp_bd := mcAllFalseXorPairs_length_le n m r B k uCur
              have hmul : (mcAllFalseXorPairs n m r B k uCur).length * stepGu ≤ stepU :=
                Nat.mul_le_mul_right stepGu hp_bd
              rw [Nat.add_mul, Nat.one_mul]
              omega
            · by_cases heq : u = uCur
              · subst heq
                exact hcur ⟨(cu, gu), hgu⟩ (mem_mcAllFalseXorPairs uCur cu hgu)
              · have hlt_ub : u.val < ub := by
                  have hne_v : u.val ≠ ub := fun h => heq (Fin.ext h)
                  omega
                exact hasMCClause_mono ⟨e_nx, he_nx⟩ (hprev u hlt_ub cu gu hgu)
      obtain ⟨d_all, hl_all, h_all_true⟩ := hallU r (Nat.le_refl r)
      -- At lastU = r - 1, cut D[lastU, cu, i, α i] via Block 20 and eliminate P[lastU, *]
      let lastU : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩
      obtain ⟨d_gu, hl_gu, ⟨e_gu, he_gu⟩, h_last_gu⟩ := mcMapSteps
        (fun x : { p : Fin B × Clause _ //
            p.2 ∈ xorBlockClauses (mcPList n m r B k lastU p.1) false } =>
          x.1.2 ++ ([] : Clause _))
        (3 * n + 1) (mcAllFalseXorPairs n m r B k lastU) d_all
        fun ⟨⟨cu, gu⟩, hgu⟩ _ d_in ⟨e_in, he_in⟩ => by
          let guNil := gu ++ ([] : Clause _)
          obtain ⟨db₁, hlb₁, ⟨eb₁, heb₁⟩, hb20⟩ := mcMapSteps
            (fun i : Fin n => ⟨mcPayloadVar cu (refVarD lastU i (α i)), false⟩ :: guNil)
            2 (List.finRange n) d_in fun i _ d_i _ => by
              let ax20 : Clause (refVarCount n m r) := [⟨refVarD (m := m) lastU i (α i), false⟩]
              have hax20 : ax20 ∈ refCNF F r := by
                refine mem_refCNF_of_block hr 20 (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩)
                exact List.mem_map.mpr ⟨α i, by cases α i <;> simp, rfl⟩
              exact mcAdmitSingleRefAxiom hr hB hax20 (by simp [ax20]) lastU
                (fun lt hlt => by
                  obtain rfl := List.mem_singleton.mp hlt; exact refMentionIndex_refVarD lastU i _)
                cu hgu _
                (fun lt hlt => List.mem_cons_of_mem _ (List.mem_append_left _ hlt))
                (fun lt hlt => by obtain rfl := List.mem_singleton.mp hlt; exact List.mem_cons_self)
                d_i
          obtain ⟨db₂, hlb₂, ⟨eb₂, heb₂⟩, hwk_t⟩ := mcEmitWeaken db₁
            (mcTrueLits m r B k α lastU cu ++ guNil)
            (hasMCClause_mono ⟨e_in ++ eb₁, by rw [heb₁, he_in, List.append_assoc]⟩
              (h_all_true lastU lastU.isLt cu gu hgu))
            fun lt hlt => by
              rcases List.mem_append.mp hlt with hL | hR
              · exact List.mem_append_right _ (List.mem_append_left _ hL)
              · exact List.mem_append_left _ hR
          obtain ⟨db₃, hlb₃, ⟨eb₃, heb₃⟩, hgu_fin⟩ := cutPosList
            (fun i : Fin n => mcPayloadVar cu (refVarD (m := m) lastU i (α i))) guNil
            (List.finRange n) db₂ hwk_t
            (fun i hi => hasMCClause_mono ⟨eb₂, heb₂⟩ (hb20 i hi))
          refine ⟨db₃, ?_,
            ⟨eb₁ ++ eb₂ ++ eb₃, by rw [heb₃, heb₂, heb₁]; simp only [List.append_assoc]⟩,
            hgu_fin⟩
          simp only [List.length_finRange] at hlb₁ hlb₃
          omega
      obtain ⟨d_emp, hl_emp, _, h_emp⟩ := elimCopyChain hr hB lastU [] d_gu
        fun cu gu hgu => h_last_gu ⟨(cu, gu), hgu⟩ (mem_mcAllFalseXorPairs lastU cu hgu)
      -- Append one final weakening step to `[]` so `getLast` is syntactically `[]`
      obtain ⟨d_end, hl_end, ⟨e_end, he_end⟩, _⟩ :=
        mcEmitWeaken d_emp [] h_emp (fun _ h => h)
      -- Construct `DAGResProof` directly from `mcPushStep` on `[]`
      obtain ⟨idx_e, hidx_e⟩ := h_emp
      obtain ⟨st_e, hget_e, hcl_e⟩ := Option.map_eq_some_iff.mp hidx_e
      have hv_end : (DAGResStep.weaken idx_e []).isValid (multiCopyRefCNF F r B k)
          (d_emp.steps.map DAGResStep.clause) = true := by
        dsimp only [DAGResStep.isValid]
        rw [List.getElem?_map, hget_e, Option.map_some, hcl_e]
        rfl
      let finalSteps := d_emp.steps ++ [DAGResStep.weaken idx_e []]
      have hvalid_fin : dagStepsValid (multiCopyRefCNF F r B k) [] finalSteps = true := by
        dsimp only [finalSteps]
        rw [mc_dagStepsValid_append, List.nil_append, Bool.and_eq_true]
        exact ⟨d_emp.valid, by dsimp only [dagStepsValid]; rw [hv_end]; rfl⟩
      have hne_fin : finalSteps ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      have hlast_fin : (finalSteps.getLast hne_fin).clause = [] := by
        dsimp only [finalSteps]
        rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
        rfl
      refine ⟨⟨finalSteps, hvalid_fin, hne_fin, hlast_fin⟩, ?_⟩
      dsimp only [DAGResProof.size, finalSteps]
      rw [List.length_append, List.length_singleton]
      have hp_last := mcAllFalseXorPairs_length_le n m r B k lastU
      have h_main_bd : r * stepU ≤
          32 * K16 * (r + 1) ^ 2 * (B + 1) ^ 2 * (n + 1) ^ 2 +
            3 * K2 * (r + 1) * (B + 1) * (m + 1) := by
        dsimp only [stepU, stepGu]
        calc r * (B * K2 * (32 * K8 * (r + 1) * (B + 1) * (n + 1) ^ 2 + 3 * (m + 1)))
            ≤ (r + 1) * ((B + 1) * K2 * (32 * K8 * (r + 1) * (B + 1) * (n + 1) ^ 2 + 3 * (m + 1))) :=
              Nat.mul_le_mul (Nat.le_succ r)
                (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right K2 (Nat.le_succ B)))
          _ = 32 * (K2 * K8) * (r + 1) ^ 2 * (B + 1) ^ 2 * (n + 1) ^ 2 +
                3 * K2 * (r + 1) * (B + 1) * (m + 1) := by ring
          _ = 32 * K16 * (r + 1) ^ 2 * (B + 1) ^ 2 * (n + 1) ^ 2 +
                3 * K2 * (r + 1) * (B + 1) * (m + 1) := by rw [hK16_eq]
      have h_tail_bd : (mcAllFalseXorPairs n m r B k lastU).length * (3 * n + 1) +
          16 * K8 * B + 1 ≤
          32 * K16 * (r + 1) ^ 2 * (B + 1) ^ 2 * (n + 1) ^ 2 := by
        have hK8_le_K16 : K8 ≤ K16 := Nat.pow_le_pow_left (by decide : 8 ≤ 16) (k + 1)
        have hK2_le_K16 : K2 ≤ K16 := Nat.pow_le_pow_left (by decide : 2 ≤ 16) (k + 1)
        have h1 : (mcAllFalseXorPairs n m r B k lastU).length * (3 * n + 1) ≤
            (B + 1) * K16 * (3 * (n + 1)) := by
          calc (mcAllFalseXorPairs n m r B k lastU).length * (3 * n + 1)
              ≤ (B * K2) * (3 * n + 1) := Nat.mul_le_mul_right _ hp_last
            _ ≤ ((B + 1) * K16) * (3 * (n + 1)) :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ B) hK2_le_K16) (by omega)
            _ = (B + 1) * K16 * (3 * (n + 1)) := by ring
        have h2 : (B + 1) * K16 * (3 * (n + 1)) + 16 * K8 * B + 1 ≤
            32 * K16 * (r + 1) ^ 2 * (B + 1) ^ 2 * (n + 1) ^ 2 := by
          have h16B : 16 * K8 * B + 1 ≤ 17 * K16 * (B + 1) := by
            have hK16_pos : 1 ≤ K16 := Nat.one_le_pow _ 16 (by decide)
            calc 16 * K8 * B + 1 ≤ 16 * K16 * (B + 1) + K16 * (B + 1) :=
                  Nat.add_le_add
                    (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hK8_le_K16) (Nat.le_succ B))
                    (Nat.mul_pos hK16_pos (Nat.succ_pos B))
              _ = 17 * K16 * (B + 1) := by ring
          have hgrow : (B + 1) * (n + 1) ≤ (r + 1) ^ 2 * (B + 1) ^ 2 * (n + 1) ^ 2 := by
            have hr_pos : 1 ≤ (r + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos r)
            have hB_sq : B + 1 ≤ (B + 1) ^ 2 := Nat.le_self_pow (by decide) (B + 1)
            have hn_sq : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by decide) (n + 1)
            calc (B + 1) * (n + 1) = 1 * ((B + 1) * (n + 1)) := by ring
              _ ≤ (r + 1) ^ 2 * ((B + 1) ^ 2 * (n + 1) ^ 2) :=
                  Nat.mul_le_mul hr_pos (Nat.mul_le_mul hB_sq hn_sq)
              _ = (r + 1) ^ 2 * (B + 1) ^ 2 * (n + 1) ^ 2 := by ring
          calc (B + 1) * K16 * (3 * (n + 1)) + 16 * K8 * B + 1
              ≤ 3 * K16 * ((B + 1) * (n + 1)) + 17 * K16 * ((B + 1) * (n + 1)) := by
                have h3 : (B + 1) * K16 * (3 * (n + 1)) = 3 * K16 * ((B + 1) * (n + 1)) := by ring
                have h17 : 17 * K16 * (B + 1) ≤ 17 * K16 * ((B + 1) * (n + 1)) := by
                  calc 17 * K16 * (B + 1) = 17 * K16 * ((B + 1) * 1) := by ring
                    _ ≤ 17 * K16 * ((B + 1) * (n + 1)) :=
                        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.succ_pos n))
                omega
            _ = 20 * K16 * ((B + 1) * (n + 1)) := by ring
            _ ≤ 32 * K16 * ((r + 1) ^ 2 * (B + 1) ^ 2 * (n + 1) ^ 2) :=
                Nat.mul_le_mul (Nat.mul_le_mul_right K16 (by decide : 20 ≤ 32)) hgrow
            _ = 32 * K16 * (r + 1) ^ 2 * (B + 1) ^ 2 * (n + 1) ^ 2 := by ring
        omega
      have h1_extra : 1 ≤ 5 * K2 * (r + 1) * (B + 1) * (m + 1) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hK2_pos)
          (Nat.succ_pos r)) (Nat.succ_pos B)) (Nat.succ_pos m)
      have h64_sum :
          32 * K16 * (r + 1) ^ 2 * (B + 1) ^ 2 * (n + 1) ^ 2 +
          32 * K16 * (r + 1) ^ 2 * (B + 1) ^ 2 * (n + 1) ^ 2 =
          64 * K16 * (r + 1) ^ 2 * (B + 1) ^ 2 * (n + 1) ^ 2 := by ring
      have h8_sum :
          3 * K2 * (r + 1) * (B + 1) * (m + 1) +
          5 * K2 * (r + 1) * (B + 1) * (m + 1) =
          8 * K2 * (r + 1) * (B + 1) * (m + 1) := by ring
      dsimp only [K2, K8, K16, m] at hl_all hl_gu hl_emp h_main_bd h_tail_bd h1_extra h64_sum h8_sum ⊢
      omega
    · have hmem : ([] : Clause _) ∈ multiCopyRefCNF F r B k := by
        dsimp only [multiCopyRefCNF]
        rw [dite_eq_left_of_eq_true (eq_true hr), dite_eq_right_of_eq_false (eq_false hB)]
        exact List.mem_singleton_self _
      refine ⟨⟨[.axiomClause []], by simp [dagStepsValid, DAGResStep.isValid, hmem],
        List.cons_ne_nil _ _, rfl⟩, ?_⟩
      dsimp only [DAGResProof.size, List.length_singleton]
      have hp : 1 ≤ 8 * (2 ^ (k + 1)) * (r + 1) * (B + 1) * (F.length + 1) :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
          (Nat.one_le_pow _ 2 (by decide))) (Nat.succ_pos r)) (Nat.succ_pos B)) (Nat.succ_pos _)
      omega
  · have hmem : ([] : Clause _) ∈ multiCopyRefCNF F r B k := by
      dsimp only [multiCopyRefCNF]
      rw [dite_eq_right_of_eq_false (eq_false hr)]
      exact List.mem_singleton_self _
    refine ⟨⟨[.axiomClause []], by simp [dagStepsValid, DAGResStep.isValid, hmem],
      List.cons_ne_nil _ _, rfl⟩, ?_⟩
    dsimp only [DAGResProof.size, List.length_singleton]
    have hp : 1 ≤ 8 * (2 ^ (k + 1)) * (r + 1) * (B + 1) * (F.length + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
        (Nat.one_le_pow _ 2 (by decide))) (Nat.succ_pos r)) (Nat.succ_pos B)) (Nat.succ_pos _)
    omega

/-! ### Section 2C: Explicit CNF Size Bound & `Res(k)` / `resKVerifier k` Satisfiable Upper Bound -/

private theorem cnfSize_eq_sum_len {N : Nat} :
    ∀ cnf : CNF N, (cnf.map List.length).sum + cnf.length = cnfSize cnf
  | [] => rfl
  | c :: cs => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, cnfSize]
      have ih := cnfSize_eq_sum_len cs
      omega

private theorem cnfSize_le_of_bounds {N : Nat} :
    ∀ (cnf : CNF N) (W : Nat),
      (∀ c ∈ cnf, c.length ≤ W) →
      cnfSize cnf ≤ cnf.length * (W + 1)
  | [], _, _ => by simp [cnfSize]
  | c :: cs, W, hW => by
      dsimp only [cnfSize, List.length_cons]
      have hc := hW c List.mem_cons_self
      have hcs := cnfSize_le_of_bounds cs W fun c' hc' => hW c' (List.mem_cons_of_mem _ hc')
      rw [Nat.add_mul, Nat.one_mul]
      omega

private theorem list_flatMap_len_le {α β : Type} {xs : List α} {f : α → List β} (M : Nat) :
    (∀ x ∈ xs, (f x).length ≤ M) → (xs.flatMap f).length ≤ xs.length * M := by
  induction xs with
  | nil => intro _; simp
  | cons x xs' ih =>
      intro hf
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hx := hf x List.mem_cons_self
      have hxs := ih fun y hy => hf y (List.mem_cons_of_mem _ hy)
      omega

private theorem length_mkPairs_eq (a b : Nat) : (mkPairs a b).length = a * b := by
  dsimp only [mkPairs]
  let f : Fin a → List (Fin a × Fin b) := fun i => (List.finRange b).map fun j => (i, j)
  have h : ∀ xs : List (Fin a), (xs.flatMap f).length = xs.length * b := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs' ih =>
        rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.add_mul, Nat.one_mul]
        have hfb : (f x).length = b := by simp [f]
        omega
  simpa only [List.length_finRange] using h (List.finRange a)

private theorem refCNF_len_and_width_le {n : Nat} (F : CNF n) (r : Nat) :
    (refCNF F r).length ≤ 84 * (r + 1) ^ 3 * (n + cnfSize F + 2) ^ 2 ∧
    ∀ cl ∈ refCNF F r, cl.length ≤ n + F.length + r + 4 := by
  by_cases hr : 0 < r
  · let Q := n + cnfSize F + 2
    have hF_len : F.length ≤ cnfSize F := by
      rw [← cnfSize_eq_sum_len F]; omega
    have hblk_bd : ∀ kb : Fin 21,
        (refBlock F r hr kb).length ≤ 4 * (r + 1) ^ 3 * Q ^ 2 ∧
        ∀ cl ∈ refBlock F r hr kb, cl.length ≤ n + F.length + r + 4 := by
      intro kb
      have hr1 : 1 ≤ (r + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos r)
      have hQ1 : 4 ≤ Q ^ 2 := by
        have h2Q : 2 ≤ Q := by dsimp only [Q]; omega
        rw [Nat.pow_two]; exact Nat.mul_le_mul h2Q h2Q
      have hmkP : ∀ a b, (mkPairs a b).length = a * b := length_mkPairs_eq
      have hr_le_r3 : r ≤ 4 * (r + 1) ^ 3 * Q ^ 2 := by
        have h1 : r ≤ (r + 1) ^ 3 :=
          Nat.le_trans (Nat.le_succ r) (Nat.le_self_pow (by decide) (r + 1))
        calc r ≤ 1 * (r + 1) ^ 3 * 1 := by omega
          _ ≤ 4 * (r + 1) ^ 3 * Q ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (by omega)
      have hr_c : r ≤ 4 * (r + 1) ^ 3 := by
        have := Nat.le_self_pow (n := 3) (by decide) (r + 1); omega
      have hr2_c : r * r ≤ 4 * (r + 1) ^ 3 := by
        have h0 : r * r ≤ (r + 1) ^ 3 := by
          calc r * r ≤ (r + 1) * (r + 1) * (r + 1) :=
                Nat.le_trans (Nat.mul_le_mul (Nat.le_succ r) (Nat.le_succ r))
                  (Nat.le_mul_of_pos_right _ (Nat.succ_pos r))
            _ = (r + 1) ^ 3 := by ring
        omega
      have hnQ : n ≤ Q ^ 2 := by
        dsimp only [Q]; exact Nat.le_trans (by omega : n ≤ n + cnfSize F + 2)
          (Nat.le_self_pow (by decide) _)
      rcases kb with ⟨kval, hklt⟩
      interval_cases kval <;> simp only [refBlock]
      · refine ⟨by rw [List.length_map, List.length_finRange]; exact hr_le_r3, fun cl hcl => ?_⟩
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hcl
        simp only [List.length_cons, List.length_nil, List.length_map, List.length_finRange]
        omega
      · refine ⟨by rw [List.length_map, List.length_finRange]; exact hr_le_r3, fun cl hcl => ?_⟩
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hcl
        simp only [List.length_cons, List.length_nil, List.length_map, List.length_finRange]
        omega
      · refine ⟨by rw [List.length_map, List.length_finRange]; exact hr_le_r3, fun cl hcl => ?_⟩
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hcl
        simp only [List.length_cons, List.length_nil, List.length_map, List.length_finRange]
        omega
      · refine ⟨by rw [List.length_map, List.length_finRange]; exact hr_le_r3, fun cl hcl => ?_⟩
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hcl
        simp only [List.length_cons, List.length_nil, List.length_map, List.length_finRange]
        omega
      · refine ⟨?_, fun cl hcl => ?_⟩
        · refine Nat.le_trans (list_flatMap_len_le ((n + 1) * (n + 1)) fun u _ =>
            Nat.le_trans (List.length_filterMap_le _ _) (by rw [hmkP])) ?_
          rw [List.length_finRange]
          have hnQ2 : (n + 1) * (n + 1) ≤ Q ^ 2 := by
            dsimp only [Q]; rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
          exact Nat.mul_le_mul hr_c hnQ2
        · obtain ⟨_, _, hu⟩ := List.mem_flatMap.mp hcl
          obtain ⟨_, _, hp⟩ := List.mem_filterMap.mp hu
          split_ifs at hp; injection hp with hp; subst hp
          simp only [List.length_cons, List.length_nil, List.length_map, List.length_finRange]
          omega
      · refine ⟨?_, fun cl hcl => ?_⟩
        · refine Nat.le_trans (list_flatMap_len_le ((F.length + 1) * (F.length + 1)) fun u _ =>
            Nat.le_trans (List.length_filterMap_le _ _) (by rw [hmkP])) ?_
          rw [List.length_finRange]
          have hmQ2 : (F.length + 1) * (F.length + 1) ≤ Q ^ 2 := by
            dsimp only [Q]; rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
          exact Nat.mul_le_mul hr_c hmQ2
        · obtain ⟨_, _, hu⟩ := List.mem_flatMap.mp hcl
          obtain ⟨_, _, hp⟩ := List.mem_filterMap.mp hu
          split_ifs at hp; injection hp with hp; subst hp
          simp only [List.length_cons, List.length_nil, List.length_map, List.length_finRange]
          omega
      · refine ⟨?_, fun cl hcl => ?_⟩
        · refine Nat.le_trans (list_flatMap_len_le ((r + 1) * (r + 1)) fun u _ =>
            Nat.le_trans (List.length_filterMap_le _ _) (by rw [hmkP])) ?_
          rw [List.length_finRange]
          calc r * ((r + 1) * (r + 1)) ≤ (r + 1) * ((r + 1) * (r + 1)) :=
                Nat.mul_le_mul_right _ (Nat.le_succ r)
            _ = 1 * (r + 1) ^ 3 * 1 := by ring
            _ ≤ 4 * (r + 1) ^ 3 * Q ^ 2 :=
                Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (by omega)
        · obtain ⟨_, _, hu⟩ := List.mem_flatMap.mp hcl
          obtain ⟨_, _, hp⟩ := List.mem_filterMap.mp hu
          split_ifs at hp; injection hp with hp; subst hp
          simp only [List.length_cons, List.length_nil, List.length_map, List.length_finRange]
          omega
      · refine ⟨?_, fun cl hcl => ?_⟩
        · refine Nat.le_trans (list_flatMap_len_le ((r + 1) * (r + 1)) fun u _ =>
            Nat.le_trans (List.length_filterMap_le _ _) (by rw [hmkP])) ?_
          rw [List.length_finRange]
          calc r * ((r + 1) * (r + 1)) ≤ (r + 1) * ((r + 1) * (r + 1)) :=
                Nat.mul_le_mul_right _ (Nat.le_succ r)
            _ = 1 * (r + 1) ^ 3 * 1 := by ring
            _ ≤ 4 * (r + 1) ^ 3 * Q ^ 2 :=
                Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (by omega)
        · obtain ⟨_, _, hu⟩ := List.mem_flatMap.mp hcl
          obtain ⟨_, _, hp⟩ := List.mem_filterMap.mp hu
          split_ifs at hp; injection hp with hp; subst hp
          simp only [List.length_cons, List.length_nil, List.length_map, List.length_finRange]
          omega
      · refine ⟨by rw [List.length_map, List.length_finRange]; exact hr_le_r3, fun cl hcl => ?_⟩
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hcl
        simp only [List.length_cons, List.length_nil, List.length_map, List.length_finRange]
        omega
      · refine ⟨by rw [List.length_map, List.length_finRange]; exact hr_le_r3, fun cl hcl => ?_⟩
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hcl
        simp only [List.length_cons, List.length_nil, List.length_map, List.length_finRange]
        omega
      · refine ⟨by rw [List.length_map, List.length_finRange]; exact hr_le_r3, fun cl hcl => ?_⟩
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hcl
        simp only [List.length_cons, List.length_nil, List.length_map, List.length_finRange]
        omega
      · refine ⟨by rw [List.length_map, List.length_finRange]; exact hr_le_r3, fun cl hcl => ?_⟩
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hcl
        simp only [List.length_cons, List.length_nil, List.length_map, List.length_finRange]
        omega
      · refine ⟨?_, fun cl hcl => ?_⟩
        · refine Nat.le_trans (List.length_filterMap_le _ _) ?_
          rw [hmkP]
          calc r * r = (r * r) * 1 := by ring
            _ ≤ 4 * (r + 1) ^ 3 * Q ^ 2 := Nat.mul_le_mul hr2_c (by omega)
        · obtain ⟨_, _, hp⟩ := List.mem_filterMap.mp hcl
          split_ifs at hp; injection hp with hp; subst hp
          simp only [List.length_cons, List.length_nil, List.length_map, List.length_finRange]
          omega
      · refine ⟨?_, fun cl hcl => ?_⟩
        · refine Nat.le_trans (List.length_filterMap_le _ _) ?_
          rw [hmkP]
          calc r * r = (r * r) * 1 := by ring
            _ ≤ 4 * (r + 1) ^ 3 * Q ^ 2 := Nat.mul_le_mul hr2_c (by omega)
        · obtain ⟨_, _, hp⟩ := List.mem_filterMap.mp hcl
          split_ifs at hp; injection hp with hp; subst hp
          simp only [List.length_cons, List.length_nil, List.length_map, List.length_finRange]
          omega
      · refine ⟨?_, fun cl hcl => ?_⟩
        · refine Nat.le_trans (list_flatMap_len_le n fun _ _ => by simp) ?_
          rw [hmkP]; exact Nat.mul_le_mul hr2_c hnQ
        · obtain ⟨_, _, huv⟩ := List.mem_flatMap.mp hcl
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp huv
          simp only [List.length_cons, List.length_nil, List.length_map, List.length_finRange]
          omega
      · refine ⟨?_, fun cl hcl => ?_⟩
        · refine Nat.le_trans (list_flatMap_len_le n fun _ _ => by simp) ?_
          rw [hmkP]; exact Nat.mul_le_mul hr2_c hnQ
        · obtain ⟨_, _, huv⟩ := List.mem_flatMap.mp hcl
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp huv
          simp only [List.length_cons, List.length_nil, List.length_map, List.length_finRange]
          omega
      · refine ⟨?_, fun cl hcl => ?_⟩
        · refine Nat.le_trans (list_flatMap_len_le (n * n * 2) fun _ _ => ?_) ?_
          · refine Nat.le_trans (list_flatMap_len_le 2 fun _ _ => by split_ifs <;> simp) ?_
            rw [hmkP]
          · rw [hmkP]
            have hr2_2 : 2 * (r * r) ≤ 4 * (r + 1) ^ 3 := by
              have h0 : r * r ≤ (r + 1) ^ 3 := by
                calc r * r ≤ (r + 1) * (r + 1) * (r + 1) :=
                      Nat.le_trans (Nat.mul_le_mul (Nat.le_succ r) (Nat.le_succ r))
                        (Nat.le_mul_of_pos_right _ (Nat.succ_pos r))
                  _ = (r + 1) ^ 3 := by ring
              omega
            have hn2 : n * n ≤ Q ^ 2 := by
              dsimp only [Q]; rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
            calc r * r * (n * n * 2) = (2 * (r * r)) * (n * n) := by ring
              _ ≤ 4 * (r + 1) ^ 3 * Q ^ 2 := Nat.mul_le_mul hr2_2 hn2
        · obtain ⟨_, _, huv⟩ := List.mem_flatMap.mp hcl
          obtain ⟨ii', _, hii⟩ := List.mem_flatMap.mp huv
          by_cases hne_ii : ii'.1 ≠ ii'.2
          · rw [ite_pos_eq hne_ii] at hii
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hii
            simp only [List.length_cons, List.length_nil, List.length_map, List.length_finRange]
            omega
          · rw [ite_neg_eq hne_ii] at hii; cases hii
      · refine ⟨?_, fun cl hcl => ?_⟩
        · refine Nat.le_trans (list_flatMap_len_le (n * n * 2) fun _ _ => ?_) ?_
          · refine Nat.le_trans (list_flatMap_len_le 2 fun _ _ => by split_ifs <;> simp) ?_
            rw [hmkP]
          · rw [hmkP]
            have hr2_2 : 2 * (r * r) ≤ 4 * (r + 1) ^ 3 := by
              have h0 : r * r ≤ (r + 1) ^ 3 := by
                calc r * r ≤ (r + 1) * (r + 1) * (r + 1) :=
                      Nat.le_trans (Nat.mul_le_mul (Nat.le_succ r) (Nat.le_succ r))
                        (Nat.le_mul_of_pos_right _ (Nat.succ_pos r))
                  _ = (r + 1) ^ 3 := by ring
              omega
            have hn2 : n * n ≤ Q ^ 2 := by
              dsimp only [Q]; rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
            calc r * r * (n * n * 2) = (2 * (r * r)) * (n * n) := by ring
              _ ≤ 4 * (r + 1) ^ 3 * Q ^ 2 := Nat.mul_le_mul hr2_2 hn2
        · obtain ⟨_, _, huv⟩ := List.mem_flatMap.mp hcl
          obtain ⟨ii', _, hii⟩ := List.mem_flatMap.mp huv
          by_cases hne_ii : ii'.1 ≠ ii'.2
          · rw [ite_pos_eq hne_ii] at hii
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hii
            simp only [List.length_cons, List.length_nil, List.length_map, List.length_finRange]
            omega
          · rw [ite_neg_eq hne_ii] at hii; cases hii
      · refine ⟨?_, fun cl hcl => ?_⟩
        · refine Nat.le_trans (list_flatMap_len_le (cnfSize F * Q) fun u _ => ?_) ?_
          · refine Nat.le_trans (list_flatMap_len_le (cnfSize F) fun j _ => ?_) ?_
            · rw [List.length_map]
              have hlt : (F[j]).length < cnfSize F := length_lt_cnfSize (List.getElem_mem j.isLt)
              exact Nat.le_of_lt hlt
            · rw [List.length_finRange, Nat.mul_comm]
              exact Nat.mul_le_mul_left _ (by dsimp only [Q]; omega)
          · rw [List.length_finRange]
            have hFQ : cnfSize F * Q ≤ Q ^ 2 := by
              dsimp only [Q]; rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
            exact Nat.mul_le_mul hr_c hFQ
        · obtain ⟨_, _, hu⟩ := List.mem_flatMap.mp hcl
          obtain ⟨_, _, hj⟩ := List.mem_flatMap.mp hu
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hj
          simp only [List.length_cons, List.length_nil, List.length_map, List.length_finRange]
          omega
      · refine ⟨?_, fun cl hcl => ?_⟩
        · refine Nat.le_trans (list_flatMap_len_le n fun _ _ => by simp) ?_
          rw [List.length_finRange]; exact Nat.mul_le_mul hr_c hnQ
        · obtain ⟨_, _, hu⟩ := List.mem_flatMap.mp hcl
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
          simp only [List.length_cons, List.length_nil, List.length_map, List.length_finRange]
          omega
      · refine ⟨?_, fun cl hcl => ?_⟩
        · refine Nat.le_trans (list_flatMap_len_le 2 fun _ _ => by simp) ?_
          rw [List.length_finRange]
          have hn2 : n * 2 ≤ Q ^ 2 := by
            dsimp only [Q]; rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
          calc n * 2 = 1 * (n * 2) := by ring
            _ ≤ 4 * (r + 1) ^ 3 * Q ^ 2 := Nat.mul_le_mul (by omega) hn2
        · obtain ⟨_, _, hi⟩ := List.mem_flatMap.mp hcl
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi
          simp only [List.length_cons, List.length_nil, List.length_map, List.length_finRange]
          omega
    dsimp only [refCNF]
    rw [dite_eq_left_of_eq_true (eq_true hr)]
    refine ⟨?_, fun cl hcl => ?_⟩
    · refine Nat.le_trans (list_flatMap_len_le (4 * (r + 1) ^ 3 * Q ^ 2) fun kb _ => (hblk_bd kb).1) ?_
      rw [List.length_finRange]; exact le_of_eq (by ring)
    · obtain ⟨kb, _, hkb⟩ := List.mem_flatMap.mp hcl
      exact (hblk_bd kb).2 cl hkb
  · dsimp only [refCNF]
    rw [dite_eq_right_of_eq_false (eq_false hr)]
    refine ⟨?_, fun cl hcl => ?_⟩
    · simp only [List.length_singleton]
      exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos r)))
        (Nat.pow_pos (by omega))
    · obtain rfl := List.mem_singleton.mp hcl; simp

/-- Explicit polynomial upper bound on `cnfSize (multiCopyRefCNF F r B k)`. -/
theorem multiCopyRefCNF_cnfSize_le {n : Nat} (F : CNF n) (r B k : Nat) :
    cnfSize (multiCopyRefCNF F r B k) ≤
      512 * (8 ^ (k + 1)) * (r + 1) ^ 4 * (B + 1) ^ 2 * (n + cnfSize F + k + 6) ^ 3 := by
  let Q := n + cnfSize F + k + 6
  let K2 := 2 ^ (k + 1)
  let K8 := 8 ^ (k + 1)
  have hK2_pos : 1 ≤ K2 := Nat.one_le_pow _ 2 (by decide)
  have hK8_eq : K2 * K2 * K2 = K8 := by
    dsimp only [K2, K8]; rw [← Nat.mul_pow, ← Nat.mul_pow]
  have hK22_le_K8 : K2 * K2 ≤ K8 := by
    rw [← hK8_eq]; exact Nat.le_mul_of_pos_right _ hK2_pos
  have hF_len : F.length ≤ cnfSize F := by rw [← cnfSize_eq_sum_len F]; omega
  by_cases hr : 0 < r
  · by_cases hB : 0 < B
    · obtain ⟨href_len, href_w⟩ := refCNF_len_and_width_le F r
      let W := 3 * (k + 1) + (n + F.length + r + 4)
      have hW_rel : ∀ cl ∈ refCNF F r,
          (mcRelativizeRefClause (B := B) (k := k) cl).length ≤ B * B * K8 ∧
          ∀ C ∈ mcRelativizeRefClause (B := B) (k := k) cl, C.length ≤ W := by
        intro cl hcl
        have hcw := href_w cl hcl
        rcases refClauseIndices_mem_refCNF_cases hr hcl with ⟨u, hidx⟩ | ⟨a, b, _, hidx⟩
        · dsimp only [mcRelativizeRefClause]
          rw [hidx]
          refine ⟨?_, fun C hC => ?_⟩
          · refine Nat.le_trans (list_flatMap_len_le K2 fun c _ => by
              rw [List.length_map]
              dsimp only [K2]
              rw [← (mcPList_spec n F.length r B k u c).1]
              exact (xorBlockClauses_spec (mcPList n F.length r B k u c) false).1
            ) ?_
            rw [List.length_finRange]
            calc B * K2 = B * 1 * K2 := by ring
              _ ≤ B * B * K8 :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left B hB)
                    (Nat.pow_le_pow_left (by decide : 2 ≤ 8) (k + 1))
          · obtain ⟨c, _, hc⟩ := List.mem_flatMap.mp hC
            obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
            have hgl : g.length ≤ k + 1 := by
              have hp := (mcPList_spec n F.length r B k u c).1
              have hsp := (xorBlockClauses_spec (mcPList n F.length r B k u c) false).2 g hg
              omega
            rw [List.length_append, List.length_map]
            dsimp only [W]; omega
        · dsimp only [mcRelativizeRefClause]
          rw [hidx]
          refine ⟨?_, fun C hC => ?_⟩
          · refine Nat.le_trans (list_flatMap_len_le (K2 * K2) fun cc _ => ?_) ?_
            · rw [List.length_map]
              have hb1 : (xorBlockClauses (mcPList n F.length r B k a cc.1) false).length ≤ K2 := by
                dsimp only [K2]
                rw [← (mcPList_spec n F.length r B k a cc.1).1]
                exact (xorBlockClauses_spec (mcPList n F.length r B k a cc.1) false).1
              have hb2 : (xorBlockClauses (mcPList n F.length r B k b cc.2) false).length ≤ K2 := by
                dsimp only [K2]
                rw [← (mcPList_spec n F.length r B k b cc.2).1]
                exact (xorBlockClauses_spec (mcPList n F.length r B k b cc.2) false).1
              dsimp only [cnfCartAppend]
              exact Nat.le_trans
                (list_flatMap_len_le K2 fun _ _ => by rw [List.length_map]; exact hb2)
                (Nat.mul_le_mul_right K2 hb1)
            · rw [length_mkPairs_eq B B]
              exact Nat.mul_le_mul_left _ hK22_le_K8
          · obtain ⟨cc, _, hcc⟩ := List.mem_flatMap.mp hC
            obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hcc
            obtain ⟨g1, hg1, hg2⟩ := List.mem_flatMap.mp hg
            obtain ⟨g2, hg2_m, rfl⟩ := List.mem_map.mp hg2
            have hgl1 : g1.length ≤ k + 1 := by
              have hp := (mcPList_spec n F.length r B k a cc.1).1
              have hsp := (xorBlockClauses_spec _ false).2 g1 hg1
              omega
            have hgl2 : g2.length ≤ k + 1 := by
              have hp := (mcPList_spec n F.length r B k b cc.2).1
              have hsp := (xorBlockClauses_spec _ false).2 g2 hg2_m
              omega
            rw [List.length_append, List.length_append, List.length_map]
            dsimp only [W]; omega
      have hW_chain : ∀ u : Fin r,
          (mcChainClauses n F.length r B k hB u).length ≤ (B + 2) * K8 ∧
          ∀ C ∈ mcChainClauses n F.length r B k hB u, C.length ≤ W := by
        intro u
        dsimp only [mcChainClauses]
        refine ⟨?_, fun C hC => ?_⟩
        · rw [List.length_append, List.length_append]
          have hb0 : (cnfCartAppend
              (xorBlockClauses (mcCPList n F.length r B k u ⟨0, hB⟩) false)
              (xorBlockClauses (mcPList n F.length r B k u ⟨0, hB⟩) true)).length ≤ K8 := by
            have h1 : (xorBlockClauses (mcCPList n F.length r B k u ⟨0, hB⟩) false).length ≤ K2 := by
              dsimp only [K2]
              rw [← (mcCPList_spec n F.length r B k u ⟨0, hB⟩).1]
              exact (xorBlockClauses_spec (mcCPList n F.length r B k u ⟨0, hB⟩) false).1
            have h2 : (xorBlockClauses (mcPList n F.length r B k u ⟨0, hB⟩) true).length ≤ K2 := by
              dsimp only [K2]
              rw [← (mcPList_spec n F.length r B k u ⟨0, hB⟩).1]
              exact (xorBlockClauses_spec (mcPList n F.length r B k u ⟨0, hB⟩) true).1
            dsimp only [cnfCartAppend]
            exact Nat.le_trans
              (Nat.le_trans (list_flatMap_len_le K2 fun _ _ => by rw [List.length_map]; exact h2)
                (Nat.mul_le_mul_right K2 h1))
              hK22_le_K8
          have hst : ((List.finRange B).flatMap fun c : Fin B =>
              if hc : c.val + 1 < B then
                cnfCartAppend
                  (cnfCartAppend
                    (xorBlockClauses (mcCPList n F.length r B k u ⟨c.val + 1, hc⟩) false)
                    (xorBlockClauses (mcCPList n F.length r B k u c) true))
                  (xorBlockClauses (mcPList n F.length r B k u ⟨c.val + 1, hc⟩) true)
              else []).length ≤ B * K8 := by
            refine Nat.le_trans (list_flatMap_len_le K8 fun c _ => ?_) (by simp)
            split_ifs with hc
            · have h1 : (xorBlockClauses
                  (mcCPList n F.length r B k u ⟨c.val + 1, hc⟩) false).length ≤ K2 := by
                dsimp only [K2]
                rw [← (mcCPList_spec n F.length r B k u ⟨c.val + 1, hc⟩).1]
                exact (xorBlockClauses_spec _ false).1
              have h2 : (xorBlockClauses (mcCPList n F.length r B k u c) true).length ≤ K2 := by
                dsimp only [K2]
                rw [← (mcCPList_spec n F.length r B k u c).1]
                exact (xorBlockClauses_spec _ true).1
              have h3 : (xorBlockClauses
                  (mcPList n F.length r B k u ⟨c.val + 1, hc⟩) true).length ≤ K2 := by
                dsimp only [K2]
                rw [← (mcPList_spec n F.length r B k u ⟨c.val + 1, hc⟩).1]
                exact (xorBlockClauses_spec _ true).1
              have h12 : (cnfCartAppend
                  (xorBlockClauses (mcCPList n F.length r B k u ⟨c.val + 1, hc⟩) false)
                  (xorBlockClauses (mcCPList n F.length r B k u c) true)).length ≤ K2 * K2 := by
                dsimp only [cnfCartAppend]
                exact Nat.le_trans
                  (list_flatMap_len_le K2 fun _ _ => by rw [List.length_map]; exact h2)
                  (Nat.mul_le_mul_right K2 h1)
              have h123 : (cnfCartAppend
                  (cnfCartAppend
                    (xorBlockClauses (mcCPList n F.length r B k u ⟨c.val + 1, hc⟩) false)
                    (xorBlockClauses (mcCPList n F.length r B k u c) true))
                  (xorBlockClauses (mcPList n F.length r B k u ⟨c.val + 1, hc⟩) true)).length ≤
                  K2 * K2 * K2 := by
                dsimp only [cnfCartAppend]
                exact Nat.le_trans
                  (list_flatMap_len_le K2 fun _ _ => by rw [List.length_map]; exact h3)
                  (Nat.mul_le_mul_right K2 h12)
              rwa [hK8_eq] at h123
            · simp
          have htop : (xorBlockClauses
              (mcCPList n F.length r B k u ⟨B - 1, Nat.sub_lt hB Nat.zero_lt_one⟩) true).length ≤ K8 := by
            let topCu : Fin B := ⟨B - 1, Nat.sub_lt hB Nat.zero_lt_one⟩
            have h1 : (xorBlockClauses (mcCPList n F.length r B k u topCu) true).length ≤ K2 := by
              dsimp only [K2]
              rw [← (mcCPList_spec n F.length r B k u topCu).1]
              exact (xorBlockClauses_spec _ true).1
            exact Nat.le_trans h1 (Nat.pow_le_pow_left (by decide : 2 ≤ 8) (k + 1))
          rw [Nat.add_mul]
          omega
        · rcases List.mem_append.mp hC with hBS | hT
          · rcases List.mem_append.mp hBS with hB0 | hSt
            · obtain ⟨g1, hg1, h1⟩ := List.mem_flatMap.mp hB0
              obtain ⟨g2, hg2, rfl⟩ := List.mem_map.mp h1
              have hl1 : g1.length ≤ k + 1 := by
                have hp := (mcCPList_spec n F.length r B k u ⟨0, hB⟩).1
                have hsp := (xorBlockClauses_spec _ false).2 g1 hg1; omega
              have hl2 : g2.length ≤ k + 1 := by
                have hp := (mcPList_spec n F.length r B k u ⟨0, hB⟩).1
                have hsp := (xorBlockClauses_spec _ true).2 g2 hg2; omega
              rw [List.length_append]; dsimp only [W]; omega
            · obtain ⟨c, _, hc_m⟩ := List.mem_flatMap.mp hSt
              by_cases hc : c.val + 1 < B
              · simp only [hc, ↓reduceDIte] at hc_m
                obtain ⟨p12, hp12, h3⟩ := List.mem_flatMap.mp hc_m
                obtain ⟨g3, hg3, rfl⟩ := List.mem_map.mp h3
                obtain ⟨g1, hg1, h2⟩ := List.mem_flatMap.mp hp12
                obtain ⟨g2, hg2, rfl⟩ := List.mem_map.mp h2
                have hl1 : g1.length ≤ k + 1 := by
                  have hp := (mcCPList_spec n F.length r B k u ⟨c.val + 1, hc⟩).1
                  have hsp := (xorBlockClauses_spec _ false).2 g1 hg1; omega
                have hl2 : g2.length ≤ k + 1 := by
                  have hp := (mcCPList_spec n F.length r B k u c).1
                  have hsp := (xorBlockClauses_spec _ true).2 g2 hg2; omega
                have hl3 : g3.length ≤ k + 1 := by
                  have hp := (mcPList_spec n F.length r B k u ⟨c.val + 1, hc⟩).1
                  have hsp := (xorBlockClauses_spec _ true).2 g3 hg3; omega
                rw [List.length_append, List.length_append]; dsimp only [W]; omega
              · simp only [hc, ↓reduceDIte] at hc_m; cases hc_m
          · have hlT : C.length ≤ k + 1 := by
              have hp := (mcCPList_spec n F.length r B k u ⟨B - 1, Nat.sub_lt hB Nat.zero_lt_one⟩).1
              have hsp := (xorBlockClauses_spec _ true).2 C hT; omega
            dsimp only [W]; omega
      have htot_w : ∀ C ∈ multiCopyRefCNF F r B k, C.length ≤ W := by
        intro C hC
        dsimp only [multiCopyRefCNF] at hC
        rw [dite_eq_left_of_eq_true (eq_true hr), dite_eq_left_of_eq_true (eq_true hB)] at hC
        rcases List.mem_append.mp hC with hL | hR
        · obtain ⟨cl, hcl, hCm⟩ := List.mem_flatMap.mp hL
          exact (hW_rel cl hcl).2 C hCm
        · obtain ⟨u, _, hCm⟩ := List.mem_flatMap.mp hR
          exact (hW_chain u).2 C hCm
      have htot_len : (multiCopyRefCNF F r B k).length ≤
          86 * K8 * (r + 1) ^ 3 * (B + 1) ^ 2 * Q ^ 2 := by
        dsimp only [multiCopyRefCNF]
        rw [dite_eq_left_of_eq_true (eq_true hr), dite_eq_left_of_eq_true (eq_true hB),
          List.length_append]
        have hL_len : ((refCNF F r).flatMap (mcRelativizeRefClause (B := B) (k := k))).length ≤
            (refCNF F r).length * (B * B * K8) :=
          list_flatMap_len_le (B * B * K8) fun cl hcl => (hW_rel cl hcl).1
        have hR_len : ((List.finRange r).flatMap (mcChainClauses n F.length r B k hB)).length ≤
            (List.finRange r).length * ((B + 2) * K8) :=
          list_flatMap_len_le ((B + 2) * K8) fun u _ => (hW_chain u).1
        simp only [List.length_finRange] at hR_len
        have hQ_sub : n + cnfSize F + 2 ≤ Q := by dsimp only [Q]; omega
        have href_Q : (refCNF F r).length ≤ 84 * (r + 1) ^ 3 * Q ^ 2 :=
          Nat.le_trans href_len (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQ_sub 2))
        have hBB : B * B ≤ (B + 1) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.mul_le_mul (Nat.le_succ B) (Nat.le_succ B)
        have hL_bd : ((refCNF F r).flatMap (mcRelativizeRefClause (B := B) (k := k))).length ≤
            84 * K8 * (r + 1) ^ 3 * (B + 1) ^ 2 * Q ^ 2 := by
          calc ((refCNF F r).flatMap (mcRelativizeRefClause (B := B) (k := k))).length
              ≤ (84 * (r + 1) ^ 3 * Q ^ 2) * ((B + 1) ^ 2 * K8) :=
                Nat.le_trans hL_len (Nat.mul_le_mul href_Q (Nat.mul_le_mul_right K8 hBB))
            _ = 84 * K8 * (r + 1) ^ 3 * (B + 1) ^ 2 * Q ^ 2 := by ring
        have hR_bd : ((List.finRange r).flatMap (mcChainClauses n F.length r B k hB)).length ≤
            2 * K8 * (r + 1) ^ 3 * (B + 1) ^ 2 * Q ^ 2 := by
          have hB2 : B + 2 ≤ 2 * (B + 1) ^ 2 := by
            rw [Nat.pow_two]
            have : (B + 1) * (B + 1) = B * B + 2 * B + 1 := by ring
            omega
          have hr_r3 : r ≤ (r + 1) ^ 3 :=
            Nat.le_trans (Nat.le_succ r) (Nat.le_self_pow (by decide) (r + 1))
          have h1_Q2 : 1 ≤ Q ^ 2 := Nat.pow_pos (by dsimp only [Q]; omega)
          calc ((List.finRange r).flatMap (mcChainClauses n F.length r B k hB)).length
              ≤ r * ((B + 2) * K8) := hR_len
            _ ≤ (r + 1) ^ 3 * ((2 * (B + 1) ^ 2) * K8) * Q ^ 2 := by
                have hm := Nat.mul_le_mul hr_r3 (Nat.mul_le_mul_right K8 hB2)
                calc r * ((B + 2) * K8) = (r * ((B + 2) * K8)) * 1 := by ring
                  _ ≤ ((r + 1) ^ 3 * (2 * (B + 1) ^ 2 * K8)) * Q ^ 2 := Nat.mul_le_mul hm h1_Q2
                  _ = (r + 1) ^ 3 * ((2 * (B + 1) ^ 2) * K8) * Q ^ 2 := by ring
            _ = 2 * K8 * (r + 1) ^ 3 * (B + 1) ^ 2 * Q ^ 2 := by ring
        have h86 : 84 * K8 * (r + 1) ^ 3 * (B + 1) ^ 2 * Q ^ 2 +
            2 * K8 * (r + 1) ^ 3 * (B + 1) ^ 2 * Q ^ 2 =
            86 * K8 * (r + 1) ^ 3 * (B + 1) ^ 2 * Q ^ 2 := by ring
        omega
      have hcs := cnfSize_le_of_bounds (multiCopyRefCNF F r B k) W htot_w
      have hW_bd : W + 1 ≤ 4 * (r + 1) * Q := by
        have h1 : W + 1 ≤ 4 * r + 4 * Q := by dsimp only [W, Q]; omega
        have h2 : 4 * r ≤ 4 * r * Q :=
          Nat.le_mul_of_pos_right (4 * r) (by dsimp only [Q]; omega)
        calc W + 1 ≤ 4 * r * Q + 4 * Q := by omega
          _ = 4 * (r + 1) * Q := by ring
      calc cnfSize (multiCopyRefCNF F r B k)
          ≤ (86 * K8 * (r + 1) ^ 3 * (B + 1) ^ 2 * Q ^ 2) * (4 * (r + 1) * Q) :=
            Nat.le_trans hcs (Nat.mul_le_mul htot_len hW_bd)
        _ = 344 * K8 * (r + 1) ^ 4 * (B + 1) ^ 2 * Q ^ 3 := by ring
        _ ≤ 512 * K8 * (r + 1) ^ 4 * (B + 1) ^ 2 * Q ^ 3 :=
            Nat.mul_le_mul_right _
              (Nat.mul_le_mul_right _
                (Nat.mul_le_mul_right _
                  (Nat.mul_le_mul_right _ (by decide : 344 ≤ 512))))
    · dsimp only [multiCopyRefCNF]
      rw [dite_eq_left_of_eq_true (eq_true hr), dite_eq_right_of_eq_false (eq_false hB)]
      dsimp only [cnfSize, List.length_nil]
      have hp : 1 ≤ 512 * K8 * (r + 1) ^ 4 * (B + 1) ^ 2 * Q ^ 3 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
          (Nat.one_le_pow _ 8 (by decide))) (Nat.pow_pos (Nat.succ_pos r)))
          (Nat.pow_pos (Nat.succ_pos B))) (Nat.pow_pos (by dsimp only [Q]; omega))
      dsimp only [K8, Q] at hp
      omega
  · dsimp only [multiCopyRefCNF]
    rw [dite_eq_right_of_eq_false (eq_false hr)]
    dsimp only [cnfSize, List.length_nil]
    have hp : 1 ≤ 512 * K8 * (r + 1) ^ 4 * (B + 1) ^ 2 * Q ^ 3 :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide)
        (Nat.one_le_pow _ 8 (by decide))) (Nat.pow_pos (Nat.succ_pos r)))
        (Nat.pow_pos (Nat.succ_pos B))) (Nat.pow_pos (by dsimp only [Q]; omega))
    dsimp only [K8, Q] at hp
    omega

/-- **YES-Case Polynomial-Size `Res(k)` & `resKVerifier k` Refutation (`garlikRRefK_sat_poly_bound`):**
For every `k ≥ 1` and satisfiable `F : CNF n` (`F.eval α = true`), `garlikRRefKCNF F w k` admits
both an explicit polynomial-size `ResKProof k` refutation and an explicit canonical proof word `pf`
accepted by `resKVerifier k` on `encodeFormula (garlikRRefKCNF F w k).toFormula`. -/
theorem garlikRRefK_sat_poly_bound {n : Nat} (F : CNF n) (α : Assignment n)
    (hsat : F.eval α = true) (w k : Nat) (hk : 1 ≤ k) :
    let r := garlikR n w k
    let B := garlikCopyCount n F.length w k
    let N := garlikVarCount n F.length w k
    let S_dag := 64 * (16 ^ (k + 1)) * (r + 1) ^ 2 * (B + 1) ^ 2 * (n + 1) ^ 2 +
      8 * (2 ^ (k + 1)) * (r + 1) * (B + 1) * (F.length + 1)
    let S_cnf := 512 * (8 ^ (k + 1)) * (r + 1) ^ 4 * (B + 1) ^ 2 * (n + cnfSize F + k + 6) ^ 3
    let S_resk := S_dag * (2 * S_cnf + 8 * N + 2) + 1
    (∃ π : ResKProof k (garlikRRefKCNF F w k), π.symbolSize ≤ S_resk) ∧
    (∃ pf : List Bool,
      pf.length ≤ 4096 * (N + 5) * (k + 1) * (S_resk + S_cnf + 1) ^ 2 ∧
      (resKVerifier k).accepts (encodeFormula (garlikRRefKCNF F w k).toFormula) pf = true) := by
  dsimp only
  let r := garlikR n w k
  let B := garlikCopyCount n F.length w k
  let N := garlikVarCount n F.length w k
  let S_dag := 64 * (16 ^ (k + 1)) * (r + 1) ^ 2 * (B + 1) ^ 2 * (n + 1) ^ 2 +
    8 * (2 ^ (k + 1)) * (r + 1) * (B + 1) * (F.length + 1)
  let S_cnf := 512 * (8 ^ (k + 1)) * (r + 1) ^ 4 * (B + 1) ^ 2 * (n + cnfSize F + k + 6) ^ 3
  let S_resk := S_dag * (2 * S_cnf + 8 * N + 2) + 1
  obtain ⟨δ₀, hδ₀⟩ := multiCopyRef_sat_dagRes F α hsat r B k
  let δ : DAGResProof (garlikRRefKCNF F w k) := δ₀
  have hδ : δ.size ≤ S_dag := hδ₀
  let pi1 : ResKProof 1 (garlikRRefKCNF F w k) := dagRes_to_res1_poly δ
  let piK : ResKProof k (garlikRRefKCNF F w k) := resK_embed_le hk pi1
  have hcs : cnfSize (garlikRRefKCNF F w k) ≤ S_cnf :=
    multiCopyRefCNF_cnfSize_le F r B k
  have hpi_sz : piK.symbolSize ≤ S_resk := by
    dsimp only [piK, pi1]
    rw [(resK_embed_le_size hk (dagRes_to_res1_poly δ)).2]
    calc (dagRes_to_res1_poly δ).symbolSize
        ≤ δ.size * (2 * cnfSize (garlikRRefKCNF F w k) + 8 * N + 2) + 1 :=
          dagRes_to_res1_poly_symbolSize δ
      _ ≤ S_dag * (2 * S_cnf + 8 * N + 2) + 1 :=
          Nat.add_le_add_right
            (Nat.mul_le_mul hδ (Nat.add_le_add_right (Nat.add_le_add_right
              (Nat.mul_le_mul_left 2 hcs) _) _)) 1
  refine ⟨⟨piK, hpi_sz⟩, ?_⟩
  obtain ⟨pf, hpf_len, hpf_acc⟩ := resKVerifier_complete_cnf hk (garlikRRefKCNF F w k) piK
  refine ⟨pf, ?_, hpf_acc⟩
  rw [Nat.add_assoc piK.symbolSize, cnfSize_eq_sum_len] at hpf_len
  have hM_le : piK.symbolSize + cnfSize (garlikRRefKCNF F w k) + 1 ≤ S_resk + S_cnf + 1 := by omega
  exact Nat.le_trans hpf_len
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM_le 2))

/-! ## Section 3: Equisatisfiability with `refCNF F r` & Unsatisfiability Theorems -/

private def mcXorParity {N : Nat} (zs : List (Fin N)) (α : Assignment N) : Bool :=
  zs.foldl (fun b z => xor b (α z)) false

private theorem mcXorParity_mcPList_zero {n m r B k : Nat} (u : Fin r) (c : Fin B)
    (α : Assignment (multiCopyVarCount n m r B k)) (b₀ : Bool)
    (h0 : α (mcPVar u c 0) = b₀)
    (hrest : ∀ q : Fin (k + 1), q.val ≠ 0 → α (mcPVar u c q) = false) :
    mcXorParity (mcPList n m r B k u c) α = b₀ := by
  dsimp only [mcXorParity, mcPList]
  rw [List.finRange_succ, List.map_cons, List.foldl_cons, h0, Bool.false_xor]
  have htail : ∀ (qs : List (Fin k)) (acc : Bool),
      (qs.map (fun q => mcPVar u c q.succ)).foldl (fun b z => xor b (α z)) acc = acc := by
    intro qs
    induction qs with
    | nil => intro acc; rfl
    | cons q qs' ih =>
        intro acc
        simp only [List.map_cons, List.foldl_cons]
        rw [hrest q.succ (Nat.succ_ne_zero q.val), Bool.xor_false]
        exact ih acc
  rw [List.map_map]
  exact htail (List.finRange k) b₀

private theorem mcXorParity_mcCPList_zero {n m r B k : Nat} (u : Fin r) (c : Fin B)
    (α : Assignment (multiCopyVarCount n m r B k)) (b₀ : Bool)
    (h0 : α (mcCPVar u c 0) = b₀)
    (hrest : ∀ q : Fin (k + 1), q.val ≠ 0 → α (mcCPVar u c q) = false) :
    mcXorParity (mcCPList n m r B k u c) α = b₀ := by
  dsimp only [mcXorParity, mcCPList]
  rw [List.finRange_succ, List.map_cons, List.foldl_cons, h0, Bool.false_xor]
  have htail : ∀ (qs : List (Fin k)) (acc : Bool),
      (qs.map (fun q => mcCPVar u c q.succ)).foldl (fun b z => xor b (α z)) acc = acc := by
    intro qs
    induction qs with
    | nil => intro acc; rfl
    | cons q qs' ih =>
        intro acc
        simp only [List.map_cons, List.foldl_cons]
        rw [hrest q.succ (Nat.succ_ne_zero q.val), Bool.xor_false]
        exact ih acc
  rw [List.map_map]
  exact htail (List.finRange k) b₀

private theorem decodeMCSym_mcPayloadVar {n m r B k : Nat} (c : Fin B)
    (x : Fin (refVarCount n m r)) :
    decodeMCSym (mcPayloadVar (k := k) c x) = MCSym.payload c x :=
  decodeMCSym_encodeMCSym (MCSym.payload c x)

private theorem decodeMCSym_mcPVar {n m r B k : Nat} (u : Fin r) (c : Fin B) (q : Fin (k + 1)) :
    decodeMCSym (mcPVar (n := n) (m := m) u c q) = MCSym.pShare u c q :=
  decodeMCSym_encodeMCSym (MCSym.pShare u c q)

private theorem decodeMCSym_mcCPVar {n m r B k : Nat} (u : Fin r) (c : Fin B) (q : Fin (k + 1)) :
    decodeMCSym (mcCPVar (n := n) (m := m) u c q) = MCSym.cpShare u c q :=
  decodeMCSym_encodeMCSym (MCSym.cpShare u c q)

private def mcFindActiveCopy {B : Nat} (pred : Fin B → Bool) : List (Fin B) → Option (Fin B)
  | [] => none
  | c :: cs => if pred c then some c else mcFindActiveCopy pred cs

private theorem mcFindActiveCopy_spec {B : Nat} (pred : Fin B → Bool) :
    ∀ cs : List (Fin B),
      (∃ cw ∈ cs, pred cw = true) →
      ∃ cf, mcFindActiveCopy pred cs = some cf ∧ pred cf = true
  | [], ⟨_, hm, _⟩ => by cases hm
  | c :: cs, ⟨cw, hcw_m, hcw_t⟩ => by
      dsimp only [mcFindActiveCopy]
      cases hp : pred c with
      | true => exact ⟨c, rfl, hp⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rcases List.mem_cons.mp hcw_m with rfl | htl
          · rw [hp] at hcw_t; cases hcw_t
          · exact mcFindActiveCopy_spec pred cs ⟨cw, htl, hcw_t⟩

/-- **Exact Equisatisfiability (`multiCopyRefCNF_unsat_iff`):**
For every `B > 0`, `multiCopyRefCNF F r B k` is unsatisfiable if and only if `refCNF F r` is
unsatisfiable. -/
theorem multiCopyRefCNF_unsat_iff {n : Nat} (F : CNF n) (r B k : Nat) (hB : 0 < B) :
    CNF.Unsatisfiable (multiCopyRefCNF F r B k) ↔ CNF.Unsatisfiable (refCNF F r) := by
  let m := F.length
  constructor
  · intro hunsat_mc β
    cases hβ : (refCNF F r).eval β with
    | false => rfl
    | true =>
        exfalso
        have hr : 0 < r := by
          rcases Nat.eq_zero_or_pos r with rfl | hp
          · simp [refCNF, CNF.eval, Clause.eval] at hβ
          · exact hp
        let α : Assignment (multiCopyVarCount n m r B k) := fun v =>
          match decodeMCSym v with
          | .payload _ x => β x
          | .pShare _ c q => decide (c.val = 0) && decide (q.val = 0)
          | .cpShare _ _ q => decide (q.val = 0)
        have hα_pay : ∀ (c : Fin B) (x : Fin (refVarCount n m r)),
            α (mcPayloadVar c x) = β x := fun c x => by
          dsimp only [α]; rw [decodeMCSym_mcPayloadVar]
        have hα_p : ∀ (u : Fin r) (c : Fin B),
            mcXorParity (mcPList n m r B k u c) α = decide (c.val = 0) := fun u c =>
          mcXorParity_mcPList_zero u c α (decide (c.val = 0))
            (by dsimp only [α]; rw [decodeMCSym_mcPVar]; simp)
            (fun q hq => by dsimp only [α]; rw [decodeMCSym_mcPVar]; simp [hq])
        have hα_cp : ∀ (u : Fin r) (c : Fin B),
            mcXorParity (mcCPList n m r B k u c) α = true := fun u c =>
          mcXorParity_mcCPList_zero u c α true
            (by dsimp only [α]; rw [decodeMCSym_mcCPVar]; simp)
            (fun q hq => by dsimp only [α]; rw [decodeMCSym_mcCPVar]; simp [hq])
        have hmc_sat : (multiCopyRefCNF F r B k).eval α = true := by
          dsimp only [multiCopyRefCNF, CNF.eval]
          rw [dite_eq_left_of_eq_true (eq_true hr), dite_eq_left_of_eq_true (eq_true hB),
            List.all_append, Bool.and_eq_true]
          refine ⟨List.all_eq_true.mpr fun C hC => ?_, List.all_eq_true.mpr fun C hC => ?_⟩
          · obtain ⟨cl, hcl, hCm⟩ := List.mem_flatMap.mp hC
            have hcl_ev : cl.eval β = true := List.all_eq_true.mp hβ cl hcl
            obtain ⟨lt, hlt_m, hlt_e⟩ := mcExistsSatLit β hcl_ev
            rcases refClauseIndices_mem_refCNF_cases hr hcl with ⟨u, hidx⟩ | ⟨a, b, _, hidx⟩
            · dsimp only [mcRelativizeRefClause] at hCm
              rw [hidx] at hCm
              obtain ⟨c, _, hc_m⟩ := List.mem_flatMap.mp hCm
              obtain ⟨g, _, rfl⟩ := List.mem_map.mp hc_m
              dsimp only [Clause.eval]
              rw [List.any_append]
              rw [Bool.or_eq_true]; right
              refine List.any_eq_true.mpr ⟨mcLiftLitSingle c lt, List.mem_map_of_mem hlt_m, ?_⟩
              dsimp only [mcLiftLitSingle, Lit.eval] at hlt_e ⊢
              rw [hα_pay c lt.var]; exact hlt_e
            · dsimp only [mcRelativizeRefClause] at hCm
              rw [hidx] at hCm
              obtain ⟨cc, _, hcc_m⟩ := List.mem_flatMap.mp hCm
              obtain ⟨g, _, rfl⟩ := List.mem_map.mp hcc_m
              dsimp only [Clause.eval]
              rw [List.any_append]
              rw [Bool.or_eq_true]; right
              refine List.any_eq_true.mpr
                ⟨mcLiftLitPair a cc.1 cc.2 lt, List.mem_map_of_mem hlt_m, ?_⟩
              dsimp only [mcLiftLitPair, Lit.eval] at hlt_e ⊢
              rw [hα_pay _ lt.var]; exact hlt_e
          · obtain ⟨u, _, hu_m⟩ := List.mem_flatMap.mp hC
            dsimp only [mcChainClauses] at hu_m
            rcases List.mem_append.mp hu_m with hBS | hT
            · rcases List.mem_append.mp hBS with hB0 | hSt
              · have hev : (cnfCartAppend
                    (xorBlockClauses (mcCPList n m r B k u ⟨0, hB⟩) false)
                    (xorBlockClauses (mcPList n m r B k u ⟨0, hB⟩) true)).eval α = true := by
                  rw [cnfCartAppend_eval, xorBlockClauses_eval, xorBlockClauses_eval]
                  change (mcXorParity _ α == false || mcXorParity _ α == true) = true
                  rw [hα_p u ⟨0, hB⟩]; simp
                exact List.all_eq_true.mp hev C hB0
              · obtain ⟨c, _, hc_m⟩ := List.mem_flatMap.mp hSt
                by_cases hc : c.val + 1 < B
                · simp only [hc, ↓reduceDIte] at hc_m
                  have hev : (cnfCartAppend
                      (cnfCartAppend
                        (xorBlockClauses (mcCPList n m r B k u ⟨c.val + 1, hc⟩) false)
                        (xorBlockClauses (mcCPList n m r B k u c) true))
                      (xorBlockClauses (mcPList n m r B k u ⟨c.val + 1, hc⟩) true)).eval α = true := by
                    rw [cnfCartAppend_eval, cnfCartAppend_eval, xorBlockClauses_eval,
                      xorBlockClauses_eval, xorBlockClauses_eval]
                    change ((mcXorParity _ α == false || mcXorParity _ α == true) ||
                      mcXorParity _ α == true) = true
                    rw [hα_cp u c]; simp
                  exact List.all_eq_true.mp hev C hc_m
                · simp only [hc, ↓reduceDIte] at hc_m; cases hc_m
            · have hev : (xorBlockClauses
                  (mcCPList n m r B k u ⟨B - 1, Nat.sub_lt hB Nat.zero_lt_one⟩) true).eval α = true := by
                rw [xorBlockClauses_eval]
                change (mcXorParity _ α == true) = true
                rw [hα_cp u _]; rfl
              exact List.all_eq_true.mp hev C hT
        rw [hunsat_mc α] at hmc_sat
        cases hmc_sat
  · intro hunsat_ref α
    cases hα : (multiCopyRefCNF F r B k).eval α with
    | false => rfl
    | true =>
        exfalso
        have hr : 0 < r := by
          rcases Nat.eq_zero_or_pos r with rfl | hp
          · simp [multiCopyRefCNF, CNF.eval, Clause.eval] at hα
          · exact hp
        dsimp only [multiCopyRefCNF, CNF.eval] at hα
        rw [dite_eq_left_of_eq_true (eq_true hr), dite_eq_left_of_eq_true (eq_true hB),
          List.all_append, Bool.and_eq_true] at hα
        obtain ⟨hα_rel, hα_ch⟩ := hα
        have hch_u : ∀ u : Fin r, (mcChainClauses n m r B k hB u).eval α = true := fun u =>
          List.all_eq_true.mpr fun C hC =>
            List.all_eq_true.mp hα_ch C (List.mem_flatMap.mpr ⟨u, List.mem_finRange u, hC⟩)
        have hex_P : ∀ u : Fin r, ∃ c : Fin B, mcXorParity (mcPList n m r B k u c) α = true := by
          intro u
          have hcu := hch_u u
          dsimp only [mcChainClauses, CNF.eval] at hcu
          rw [List.all_append, List.all_append, Bool.and_eq_true, Bool.and_eq_true] at hcu
          obtain ⟨⟨hb0, hst⟩, htop⟩ := hcu
          have hind : ∀ (j : Nat) (hj : j < B),
              mcXorParity (mcCPList n m r B k u ⟨j, hj⟩) α = true →
              ∃ c : Fin B, mcXorParity (mcPList n m r B k u c) α = true := by
            intro j
            induction j with
            | zero =>
                intro hj hcp0
                have hev0 : (cnfCartAppend
                    (xorBlockClauses (mcCPList n m r B k u ⟨0, hB⟩) false)
                    (xorBlockClauses (mcPList n m r B k u ⟨0, hB⟩) true)).eval α = true := hb0
                rw [cnfCartAppend_eval, xorBlockClauses_eval, xorBlockClauses_eval] at hev0
                change (mcXorParity (mcCPList n m r B k u ⟨0, hB⟩) α == false ||
                  mcXorParity (mcPList n m r B k u ⟨0, hB⟩) α == true) = true at hev0
                have hj_eq : (⟨0, hj⟩ : Fin B) = ⟨0, hB⟩ := rfl
                rw [hj_eq] at hcp0
                rw [hcp0] at hev0
                exact ⟨⟨0, hB⟩, by simpa using hev0⟩
            | succ j ih =>
                intro hj1 hcp1
                have hj : j < B := Nat.lt_of_succ_lt hj1
                have hst_j : ∀ C ∈ cnfCartAppend
                    (cnfCartAppend
                      (xorBlockClauses (mcCPList n m r B k u ⟨j + 1, hj1⟩) false)
                      (xorBlockClauses (mcCPList n m r B k u ⟨j, hj⟩) true))
                    (xorBlockClauses (mcPList n m r B k u ⟨j + 1, hj1⟩) true),
                    C.eval α = true := fun C hC =>
                  List.all_eq_true.mp hst C (List.mem_flatMap.mpr ⟨⟨j, hj⟩, List.mem_finRange _, by
                    simp [hj1, hC]⟩)
                have hevj : (cnfCartAppend
                    (cnfCartAppend
                      (xorBlockClauses (mcCPList n m r B k u ⟨j + 1, hj1⟩) false)
                      (xorBlockClauses (mcCPList n m r B k u ⟨j, hj⟩) true))
                    (xorBlockClauses (mcPList n m r B k u ⟨j + 1, hj1⟩) true)).eval α = true :=
                  List.all_eq_true.mpr hst_j
                rw [cnfCartAppend_eval, cnfCartAppend_eval, xorBlockClauses_eval,
                  xorBlockClauses_eval, xorBlockClauses_eval] at hevj
                change ((mcXorParity (mcCPList n m r B k u ⟨j + 1, hj1⟩) α == false ||
                    mcXorParity (mcCPList n m r B k u ⟨j, hj⟩) α == true) ||
                  mcXorParity (mcPList n m r B k u ⟨j + 1, hj1⟩) α == true) = true at hevj
                rw [hcp1] at hevj
                cases hp1 : mcXorParity (mcPList n m r B k u ⟨j + 1, hj1⟩) α with
                | true => exact ⟨⟨j + 1, hj1⟩, hp1⟩
                | false =>
                    rw [hp1] at hevj
                    cases hcp_prev : mcXorParity (mcCPList n m r B k u ⟨j, hj⟩) α with
                    | true => exact ih hj hcp_prev
                    | false => rw [hcp_prev] at hevj; cases hevj
          have htop_ev : (xorBlockClauses
              (mcCPList n m r B k u ⟨B - 1, Nat.sub_lt hB Nat.zero_lt_one⟩) true).eval α = true :=
            htop
          rw [xorBlockClauses_eval] at htop_ev
          change (mcXorParity _ α == true) = true at htop_ev
          exact hind (B - 1) (Nat.sub_lt hB Nat.zero_lt_one) (beq_iff_eq.mp htop_ev)
        -- Computably select the first active copy cSel u : Fin B
        let cSel : Fin r → Fin B := fun u =>
          (mcFindActiveCopy (fun c => mcXorParity (mcPList n m r B k u c) α)
            (List.finRange B)).getD ⟨0, hB⟩
        have hcSel_spec : ∀ u : Fin r, mcXorParity (mcPList n m r B k u (cSel u)) α = true := by
          intro u
          obtain ⟨cw, hcw⟩ := hex_P u
          obtain ⟨cf, hcf_eq, hcf_t⟩ :=
            mcFindActiveCopy_spec (fun c => mcXorParity (mcPList n m r B k u c) α)
              (List.finRange B) ⟨cw, List.mem_finRange cw, hcw⟩
          dsimp only [cSel]
          rw [hcf_eq, Option.getD_some]
          exact hcf_t
        let β : Assignment (refVarCount n m r) := fun x =>
          α (mcPayloadVar (cSel (refMentionIndex x)) x)
        have href_sat : (refCNF F r).eval β = true := by
          refine List.all_eq_true.mpr fun cl hcl => ?_
          have hrel_ev : ∀ C ∈ mcRelativizeRefClause (B := B) (k := k) cl, C.eval α = true :=
            fun C hC => List.all_eq_true.mp hα_rel C (List.mem_flatMap.mpr ⟨cl, hcl, hC⟩)
          rcases refClauseIndices_mem_refCNF_cases hr hcl with ⟨u, hidx⟩ | ⟨a, b, hab, hidx⟩
          · have hpf : (xorBlockClauses (mcPList n m r B k u (cSel u)) false).eval α = false := by
              rw [xorBlockClauses_eval]
              change (mcXorParity (mcPList n m r B k u (cSel u)) α == false) = false
              rw [hcSel_spec u]; rfl
            obtain ⟨gu, hgu_m, hgu_f⟩ := List.all_eq_false.mp hpf
            have hgu_ev : gu.eval α = false := Bool.eq_false_iff.mpr hgu_f
            have hC_in : gu ++ cl.map (mcLiftLitSingle (cSel u)) ∈
                mcRelativizeRefClause (B := B) (k := k) cl := by
              dsimp only [mcRelativizeRefClause]; rw [hidx]
              exact List.mem_flatMap.mpr ⟨cSel u, List.mem_finRange _, List.mem_map_of_mem hgu_m⟩
            have hC_ev := hrel_ev _ hC_in
            dsimp only [Clause.eval] at hC_ev hgu_ev
            rw [List.any_append, hgu_ev, Bool.false_or] at hC_ev
            obtain ⟨lt', hlt'_m, hlt'_e⟩ := List.any_eq_true.mp hC_ev
            obtain ⟨lt, hlt_m, rfl⟩ := List.mem_map.mp hlt'_m
            have hmu : refMentionIndex lt.var = u := by
              have hin : refMentionIndex lt.var ∈ refClauseIndices cl :=
                refClauseIndices_mem.mpr ⟨lt, hlt_m, rfl⟩
              rw [hidx] at hin; exact List.mem_singleton.mp hin
            refine List.any_eq_true.mpr ⟨lt, hlt_m, ?_⟩
            dsimp only [mcLiftLitSingle, Lit.eval, β] at hlt'_e ⊢
            rwa [hmu]
          · have hpfa : (xorBlockClauses (mcPList n m r B k a (cSel a)) false).eval α = false := by
              rw [xorBlockClauses_eval]
              change (mcXorParity (mcPList n m r B k a (cSel a)) α == false) = false
              rw [hcSel_spec a]; rfl
            have hpfb : (xorBlockClauses (mcPList n m r B k b (cSel b)) false).eval α = false := by
              rw [xorBlockClauses_eval]
              change (mcXorParity (mcPList n m r B k b (cSel b)) α == false) = false
              rw [hcSel_spec b]; rfl
            obtain ⟨ga, hga_m, hga_f⟩ := List.all_eq_false.mp hpfa
            obtain ⟨gb, hgb_m, hgb_f⟩ := List.all_eq_false.mp hpfb
            have hga_ev : ga.eval α = false := Bool.eq_false_iff.mpr hga_f
            have hgb_ev : gb.eval α = false := Bool.eq_false_iff.mpr hgb_f
            have hC_in : (ga ++ gb) ++ cl.map (mcLiftLitPair a (cSel a) (cSel b)) ∈
                mcRelativizeRefClause (B := B) (k := k) cl := by
              dsimp only [mcRelativizeRefClause]; rw [hidx]
              refine List.mem_flatMap.mpr ⟨(cSel a, cSel b), mem_mkPairs _, ?_⟩
              exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨ga, hga_m, List.mem_map_of_mem hgb_m⟩)
            have hC_ev := hrel_ev _ hC_in
            dsimp only [Clause.eval] at hC_ev hga_ev hgb_ev
            rw [List.any_append, List.any_append, hga_ev, hgb_ev,
              Bool.false_or, Bool.false_or] at hC_ev
            obtain ⟨lt', hlt'_m, hlt'_e⟩ := List.any_eq_true.mp hC_ev
            obtain ⟨lt, hlt_m, rfl⟩ := List.mem_map.mp hlt'_m
            have hm_ab : refMentionIndex lt.var = a ∨ refMentionIndex lt.var = b := by
              have hin : refMentionIndex lt.var ∈ refClauseIndices cl :=
                refClauseIndices_mem.mpr ⟨lt, hlt_m, rfl⟩
              rw [hidx] at hin
              rcases List.mem_cons.mp hin with rfl | h2
              · exact Or.inl rfl
              · exact Or.inr (List.mem_singleton.mp h2)
            refine List.any_eq_true.mpr ⟨lt, hlt_m, ?_⟩
            dsimp only [mcLiftLitPair, Lit.eval, β] at hlt'_e ⊢
            rcases hm_ab with hma | hmb
            · rw [ite_pos_eq hma] at hlt'_e; rwa [hma]
            · rw [ite_neg_eq (by rw [hmb]; exact Ne.symm hab)] at hlt'_e; rwa [hmb]
        rw [hunsat_ref β] at href_sat
        cases href_sat

/-- **Equisatisfiability of `garlikRRefKCNF F w k` with `refCNF F (garlikR n w k)`.** -/
theorem garlikRRefKCNF_unsat_iff {n : Nat} (F : CNF n) (w k : Nat) :
    CNF.Unsatisfiable (garlikRRefKCNF F w k) ↔
    CNF.Unsatisfiable (refCNF F (garlikR n w k)) :=
  multiCopyRefCNF_unsat_iff F (garlikR n w k) (garlikCopyCount n F.length w k) k
    (garlikCopyCount_pos n F.length w k)

/-- **Unsatisfiability of `garlikRRefKCNF F w k` on Satisfiable Formulas (`F ∈ SAT`):**
Whenever `F.eval α = true`, `garlikRRefKCNF F w k` is unconditionally unsatisfiable. -/
theorem garlikRRefKCNF_unsat_of_sat {n : Nat} (F : CNF n) (α : Assignment n)
    (hsat : F.eval α = true) (w k : Nat) :
    CNF.Unsatisfiable (garlikRRefKCNF F w k) := by
  obtain ⟨δ, _⟩ :=
    multiCopyRef_sat_dagRes F α hsat (garlikR n w k) (garlikCopyCount n F.length w k) k
  exact resK_sound (dagRes_to_res1_exact δ)

/-- **Unsatisfiability of `garlikRRefKCNF F w k` (`garlikRRefKCNF_unsat`):**
`garlikRRefKCNF F w k` is unsatisfiable whenever `F` is satisfiable or `refCNF F (garlikR n w k)`
is unsatisfiable (i.e., `F` admits no `garlikR n w k`-line Resolution refutation). -/
theorem garlikRRefKCNF_unsat {n : Nat} (F : CNF n) (w k : Nat)
    (h : (∃ α : Assignment n, F.eval α = true) ∨
      CNF.Unsatisfiable (refCNF F (garlikR n w k))) :
    CNF.Unsatisfiable (garlikRRefKCNF F w k) := by
  rcases h with ⟨α, hsat⟩ | hunsat_ref
  · exact garlikRRefKCNF_unsat_of_sat F α hsat w k
  · exact (garlikRRefKCNF_unsat_iff F w k).mpr hunsat_ref

end PNP.ResKGarlikFormulaAndUB
