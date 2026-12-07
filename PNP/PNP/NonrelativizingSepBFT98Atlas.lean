/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.Ring
import PNP.BFTMAExpNotInPPolyTheorem
import PNP.OracleCircuitBounds
import PNP.OracleComplexityClasses
import PNP.KannanTheorem
import PNP.CircuitClosureCollapse
import PNP.AlgebrizationBarrier
import PNP.BeigelOraclePNPvPPTheorem
/-!
# Buhrman–Fortnow–Thierauf (1998) Separation Atlas and a Deterministic Relativized Collapse
Unifies the unconditional `MA_EXP ⊄ P/poly` theorem (`PNP.BFTMAExpNotInPPolyTheorem`), a relativized
collapse oracle `B` for deterministic classes (`EXP^B ⊆ P^B/poly` and `PSPACE^B ⊆ P^B/poly`),
and the classical complexity-theoretic barriers from `PNP`:
1. **Oracle Classes (`Section 1`):** `HasOracleCircuitOfBitSize`, `InPPolyOracle`, `InBM_EXPOracle`,
   `InBM_PSPACEOracle`, with exact bridges `inPPolyOracle_emptyOracle_iff` and
   `inBM_PSPACEOracle_subset_inBM_EXPOracle`.
2. **Deterministic Collapse Oracle (`Section 2`):** Prefix-separated stage-pigeonhole
   oracle `B` (`bft_collapse_oracle_exp_and_pspace_in_ppoly`) collapsing both `EXP^B ⊆ P^B/poly` and
   `PSPACE^B ⊆ P^B/poly` via polynomial-size oracle-query circuits.
3. **Barrier Atlas (`Section 3`):** `bft98_unconditional_maexp_separation_and_pspace_collapse` and
   `bft98_separation_vs_classical_barriers_atlas`, uniting `BFT98` with `KannanTheorem`,
   `CircuitClosureCollapse`, `AlgebrizationBarrier`, and `BeigelOraclePNPvPPTheorem`.

**Scope boundary (what is and is not proved about relativization):**
`OracleTapeMachine.evalCode` models single-trace deterministic clocked two-tape oracle Turing
machines relative to a fixed Boolean oracle `B : Word → Bool`. Section 2 proves a collapse only for the
deterministic classes `InBM_EXPOracle B` and `InBM_PSPACEOracle B`, by a pigeonhole key-coding argument
for single-trace machines (compare Wilson 1985). The oracle of the 1998 paper with
`MA_EXP^B ⊆ P^B/poly`, which is what shows that `MA_EXP ⊄ P/poly` does not relativize, is not
formalized here: no relativized Merlin–Arthur class is defined, and the deterministic collapse does not
by itself imply that the separation is non-relativizing. Likewise,
`KannanTheorem.kannan_sigma2_circuit_lower_bound` is cited verbatim with its published predicate
`KannanTheorem.InPolySigma2` without claiming non-vacuity beyond its module contract.
-/
set_option autoImplicit false
namespace PNP.NonrelativizingSepBFT98Atlas
open PNP.OracleCircuit PNP.OracleTapeMachine PNP.ConstructiveKarpLipton
open PNP.BFTNonrelativizingMAExpCore PNP.BFTHierarchyAndCheckableExpCore PNP.BFTMAExpNotInPPolyTheorem
/-! ## Section 1: Oracle Circuit Classes and Relativized `EXP` / `PSPACE` -/
/-- Relativized `n`-slice bit-size circuit bound: `C` is well-formed, takes `n` inputs, has
encoding bit-length `≤ S`, and decides `L` on `{0,1}^n` using oracle `A`. -/
def HasOracleCircuitOfBitSize (A L : OracleCircuit.Word → Bool) (n S : Nat) : Prop :=
  ∃ C : OracleCircuit.Circuit, C.WellFormed ∧ C.varCount = n ∧
    (OracleCircuit.encode C).length ≤ S ∧ ∀ z : OracleCircuit.Word, z.length = n → evaluate A C z = L z
/-- Relativized non-uniform polynomial-size circuit complexity `P^A/poly` in exact `OracleCircuit.encode` length. -/
def InPPolyOracle (A L : OracleCircuit.Word → Bool) : Prop :=
  ∃ c k : Nat, ∀ n : Nat, HasOracleCircuitOfBitSize A L n (c * (n + 1) ^ k)
/-- `InPPolyOracle emptyOracle L` coincides identically with pure non-uniform `ConstructiveKarpLipton.InPPoly L`. -/
theorem inPPolyOracle_emptyOracle_iff (L : OracleCircuit.Word → Bool) :
    InPPolyOracle emptyOracle L ↔ ConstructiveKarpLipton.InPPoly L := by
  rw [ConstructiveKarpLipton.inPPoly_iff_hasCircuitOfBitSize]; constructor
  · rintro ⟨c, k, h⟩; refine ⟨c, k, fun n => ?_⟩; obtain ⟨C, hwf, hvc, hlen, hev⟩ := h n
    exact ⟨C, hlen, hwf, hvc, hev⟩
  · rintro ⟨c, k, h⟩; refine ⟨c, k, fun n => ?_⟩; obtain ⟨C, hlen, hwf, hvc, hev⟩ := h n
    exact ⟨C, hwf, hvc, hlen, hev⟩
/-- Deterministic exponential time `EXP^B` (`DTIME(2^{poly(n)})`) over charged two-tape `OracleTapeMachine`s. -/
def InBM_EXPOracle (B L : OracleCircuit.Word → Bool) : Prop :=
  ∃ e c k : Nat, ∀ x : OracleCircuit.Word, evalCode e B x (2 ^ (c * (x.length + 1) ^ k)) = some (L x)
/-- Explicit half-tape space bound `≤ S` on both work and query tapes of an `OracleTapeMachine.Config`. -/
def OracleSpaceBounded (S : Nat) (st : OracleTapeMachine.Config) : Prop :=
  st.2.1.1.length ≤ S ∧ st.2.1.2.2.length ≤ S ∧ st.2.2.1.length ≤ S ∧ st.2.2.2.2.length ≤ S
/-- Deterministic polynomial space `PSPACE^B` over charged two-tape `OracleTapeMachine`s. -/
def InBM_PSPACEOracle (B L : OracleCircuit.Word → Bool) : Prop :=
  ∃ e cS dS tC : Nat, ∀ x : OracleCircuit.Word,
    let S := cS * (x.length + 1) ^ dS + x.length + 1
    ∃ t ≤ 2 ^ (tC * S), evalCode e B x t = some (L x) ∧
      ∀ k ≤ t, OracleSpaceBounded S (OracleTapeMachine.run (decodeProgram e) B k (initial x))
private theorem run_add (p : OracleTapeMachine.Program) (A : OracleCircuit.Word → Bool)
    (t₁ t₂ : Nat) (s : OracleTapeMachine.Config) :
    OracleTapeMachine.run p A (t₁ + t₂) s = OracleTapeMachine.run p A t₂ (OracleTapeMachine.run p A t₁ s) := by
  induction t₁ generalizing s with
  | zero => simp [OracleTapeMachine.run]
  | succ t₁ ih =>
    simp only [Nat.succ_add, OracleTapeMachine.run]; cases hm : OracleTapeMachine.machine p s with
    | halt _ =>
      induction t₂ with
      | zero => rfl
      | succ t₂ _ => simp [OracleTapeMachine.run, hm]
    | step d => exact ih d
    | query q next => exact ih (next (A q))
private theorem run_halt_stable (p : OracleTapeMachine.Program) (A : OracleCircuit.Word → Bool)
    (s : OracleTapeMachine.Config) (b : Bool) (ho : OracleFuel.output (OracleTapeMachine.machine p) s = some b) :
    ∀ k : Nat, OracleTapeMachine.run p A k s = s
  | 0 => rfl
  | k + 1 => by
    unfold OracleFuel.output at ho
    cases hm : OracleTapeMachine.machine p s <;> simp [hm] at ho
    subst ho; simp [OracleTapeMachine.run, hm]
private theorem evalCode_mono {e : Nat} {A : OracleCircuit.Word → Bool} {x : OracleCircuit.Word} {t₁ t₂ : Nat}
    {b : Bool} (hle : t₁ ≤ t₂) (he : evalCode e A x t₁ = some b) : evalCode e A x t₂ = some b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  unfold evalCode OracleTapeMachine.evaluate at he ⊢
  rw [run_add, run_halt_stable _ _ _ b he d]; exact he
/-- Every relativized `PSPACE^B` language lies in `EXP^B` (`InBM_PSPACEOracle B L → InBM_EXPOracle B L`). -/
theorem inBM_PSPACEOracle_subset_inBM_EXPOracle (B L : OracleCircuit.Word → Bool) :
    InBM_PSPACEOracle B L → InBM_EXPOracle B L := by
  rintro ⟨e, cS, dS, tC, hspec⟩; refine ⟨e, tC * (cS + 1), dS + 1, fun x => ?_⟩
  obtain ⟨t, ht, hev, _⟩ := hspec x
  have h1 : 1 ≤ x.length + 1 := Nat.succ_pos _
  have hpow1 : x.length + 1 ≤ (x.length + 1) ^ (dS + 1) :=
    Nat.le_self_pow (Nat.succ_ne_zero dS) (x.length + 1)
  have hpow2 : (x.length + 1) ^ dS ≤ (x.length + 1) ^ (dS + 1) :=
    Nat.pow_le_pow_right h1 (Nat.le_succ dS)
  have hS : cS * (x.length + 1) ^ dS + x.length + 1 ≤ (cS + 1) * (x.length + 1) ^ (dS + 1) := by
    have hm := Nat.mul_le_mul_left cS hpow2; rw [Nat.add_mul, Nat.one_mul]; omega
  have ht' : t ≤ 2 ^ (tC * (cS + 1) * (x.length + 1) ^ (dS + 1)) :=
    le_trans ht (Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left tC hS))
  exact evalCode_mono ht' hev
/-! ## Section 2: Prefix-Separated Level-Ordered Collapse Oracle `B` (`EXP^B ⊆ P^B/poly`) -/
section CollapseOracle
private def quadLevel (q : Nat × Nat × Nat × Nat) : Nat :=
  (q.2.1 + 1) * (q.2.2.2 + 1) ^ q.2.2.1 + q.1 + q.2.1 + q.2.2.1 + q.2.2.2 + 1
private theorem quadLevel_bounds (q : Nat × Nat × Nat × Nat) :
    2 ≤ quadLevel q ∧ q.1 < quadLevel q ∧ q.2.1 < quadLevel q ∧ q.2.2.1 < quadLevel q ∧ q.2.2.2 < quadLevel q ∧
      q.2.1 * (q.2.2.2 + 1) ^ q.2.2.1 ≤ quadLevel q := by
  have h1 : 1 ≤ (q.2.2.2 + 1) ^ q.2.2.1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h2 : q.2.1 * (q.2.2.2 + 1) ^ q.2.2.1 ≤ (q.2.1 + 1) * (q.2.2.2 + 1) ^ q.2.2.1 :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  have h3 : q.2.1 + 1 ≤ (q.2.1 + 1) * (q.2.2.2 + 1) ^ q.2.2.1 := Nat.le_mul_of_pos_right _ h1
  dsimp only [quadLevel]; omega
private def quadsOfLevel (m : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range m).flatMap fun e => (List.range m).flatMap fun c => (List.range m).flatMap fun k =>
    (List.range m).filterMap fun n => if quadLevel (e, c, k, n) = m then some (e, c, k, n) else none
private theorem mem_quadsOfLevel_iff (m : Nat) (q : Nat × Nat × Nat × Nat) :
    q ∈ quadsOfLevel m ↔ quadLevel q = m := by
  rcases q with ⟨e, c, k, n⟩; constructor
  · intro hm; simp only [quadsOfLevel, List.mem_flatMap, List.mem_filterMap, List.mem_range] at hm
    rcases hm with ⟨e', _, c', _, k', _, n', _, h⟩; split_ifs at h with hq
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact hq
  · intro hm; obtain ⟨_, h1, h2, h3, h4, _⟩ := quadLevel_bounds (e, c, k, n)
    simp only [quadsOfLevel, List.mem_flatMap, List.mem_filterMap, List.mem_range]
    exact ⟨e, h1.trans_eq hm, c, h2.trans_eq hm, k, h3.trans_eq hm, n, h4.trans_eq hm, by simp [hm]⟩
private theorem filterMap_nodup {α β : Type} (f : α → Option β) (l : List α) (hnd : l.Nodup)
    (hinj : ∀ a b x, f a = some x → f b = some x → a = b) : (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd; simp only [List.filterMap_cons]
    cases hf : f a with
    | none => exact ih hnd.2
    | some y =>
      rw [List.nodup_cons]; refine ⟨fun hm => ?_, ih hnd.2⟩
      obtain ⟨b, hb, hfb⟩ := List.mem_filterMap.mp hm
      exact hnd.1 ((hinj a b y hf hfb) ▸ hb)
private theorem quadsOfLevel_nodup (m : Nat) : (quadsOfLevel m).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun e _ => List.nodup_flatMap.mpr ⟨fun c _ =>
    List.nodup_flatMap.mpr ⟨fun k _ => ?_, ?_⟩, ?_⟩, ?_⟩
  · refine filterMap_nodup _ (List.range m) (List.nodup_range) fun a b x ha hb => ?_
    split_ifs at ha hb; cases ha.trans hb.symm; rfl
  · exact (List.nodup_range (n := m)).imp fun hne a ha hb => by
      simp only [List.mem_filterMap, List.mem_range] at ha hb
      rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩; (split_ifs at ha; split_ifs at hb)
      have he := Option.some.inj (ha.trans hb.symm); cases he; exact hne rfl
  · exact (List.nodup_range (n := m)).imp fun hne a ha hb => by
      simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range] at ha hb
      rcases ha with ⟨_, _, _, _, ha⟩; rcases hb with ⟨_, _, _, _, hb⟩
      (split_ifs at ha; split_ifs at hb); have he := Option.some.inj (ha.trans hb.symm); cases he; exact hne rfl
  · exact (List.nodup_range (n := m)).imp fun hne a ha hb => by
      simp only [List.mem_flatMap, List.mem_range] at ha hb
      rcases ha with ⟨_, _, _, _, ha⟩; rcases hb with ⟨_, _, _, _, hb⟩
      simp only [List.mem_filterMap, List.mem_range] at ha hb
      rcases ha with ⟨_, _, ha⟩; rcases hb with ⟨_, _, hb⟩; (split_ifs at ha; split_ifs at hb)
      have he := Option.some.inj (ha.trans hb.symm); cases he; exact hne rfl
private theorem quadsOfLevel_length_le (m : Nat) : (quadsOfLevel m).length ≤ m ^ 4 := by
  have hfm : ∀ (f : Nat → Option (Nat × Nat × Nat × Nat)), ((List.range m).filterMap f).length ≤ m := fun f =>
    (List.length_filterMap_le _ _).trans (by simp)
  have hlen : ∀ {α : Type} (f : α → List (Nat × Nat × Nat × Nat)) (l : List α) (B : Nat),
      (∀ x ∈ l, (f x).length ≤ B) → (l.flatMap f).length ≤ l.length * B := fun f l B hb => by
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have h1' := hb a List.mem_cons_self
      have h2' := ih fun x hx => hb x (List.mem_cons_of_mem a hx); omega
  refine le_trans (hlen _ (List.range m) (m * (m * m)) fun e _ => le_trans (hlen _ (List.range m) (m * m)
    fun c _ => le_trans (hlen _ (List.range m) m fun k _ => hfm _) (by simp)) (by simp)) ?_
  simp only [List.length_range]; rw [show m * (m * (m * m)) = m ^ 4 by ring]
private theorem quadsOfLevel_pos {m : Nat} (hm : 2 ≤ m) : 0 < (quadsOfLevel m).length :=
  List.length_pos_of_ne_nil (List.ne_nil_of_mem ((mem_quadsOfLevel_iff m (m - 2, 0, 0, 0)).mpr
    (by dsimp only [quadLevel]; omega)))
private def allQuadsUpTo (M : Nat) : List (Nat × Nat × Nat × Nat) := (List.range (M + 1)).flatMap quadsOfLevel
private theorem allQuadsUpTo_step (M : Nat) : allQuadsUpTo (M + 1) = allQuadsUpTo M ++ quadsOfLevel (M + 1) := by
  simp [allQuadsUpTo, List.range_succ]
private theorem allQuadsUpTo_mono {M₁ M₂ : Nat} (h : M₁ ≤ M₂) : ∃ rest, allQuadsUpTo M₂ = allQuadsUpTo M₁ ++ rest := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; clear h
  induction d with
  | zero => exact ⟨[], by simp⟩
  | succ d ih =>
    obtain ⟨r, hr⟩ := ih; rw [Nat.add_succ, allQuadsUpTo_step, hr, List.append_assoc]
    exact ⟨r ++ quadsOfLevel (M₁ + d + 1), rfl⟩
private theorem mem_allQuadsUpTo_iff (M : Nat) (q : Nat × Nat × Nat × Nat) :
    q ∈ allQuadsUpTo M ↔ quadLevel q ≤ M := by
  simp only [allQuadsUpTo, List.mem_flatMap, List.mem_range, mem_quadsOfLevel_iff]
  exact ⟨fun ⟨m, hm, hq⟩ => hq ▸ Nat.lt_succ_iff.mp hm, fun hq => ⟨quadLevel q, Nat.lt_succ_of_le hq, rfl⟩⟩
private theorem allQuadsUpTo_nodup (M : Nat) : (allQuadsUpTo M).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun m _ => quadsOfLevel_nodup m, (List.nodup_range (n := M + 1)).imp ?_⟩
  intro m₁ m₂ hne q h1 h2; rw [mem_quadsOfLevel_iff] at h1 h2; exact hne (h1.symm.trans h2)
private theorem allQuadsUpTo_length_le (M : Nat) : (allQuadsUpTo M).length ≤ (M + 1) ^ 5 := by
  induction M with
  | zero => simp [allQuadsUpTo, quadsOfLevel]
  | succ M ih =>
    rw [allQuadsUpTo_step, List.length_append]
    have hq := quadsOfLevel_length_le (M + 1)
    have hpow : (M + 1) ^ 4 ≤ (M + 2) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ _) 4
    have hpow5 : (M + 1) ^ 5 ≤ (M + 2) ^ 5 := Nat.pow_le_pow_left (Nat.le_succ _) 5
    have hsub : (M + 1) ^ 5 + (M + 1) ^ 4 ≤ (M + 2) ^ 5 := by
      have : (M + 2) ^ 5 = (M + 2) * (M + 2) ^ 4 := by ring
      nlinarith [show (M + 1) ^ 5 = (M + 1) * (M + 1) ^ 4 by ring]
    rw [show M + 1 + 1 = M + 2 by ring]; omega
private theorem allQuadsUpTo_length_ge (t : Nat) : t + 1 ≤ (allQuadsUpTo (t + 2)).length := by
  induction t with
  | zero =>
    rw [allQuadsUpTo_step, List.length_append]; exact Nat.le_add_left_of_le (quadsOfLevel_pos (by decide))
  | succ t ih =>
    rw [show t + 1 + 2 = (t + 2) + 1 by omega, allQuadsUpTo_step, List.length_append]
    have hp := quadsOfLevel_pos (by omega : 2 ≤ t + 2 + 1); omega
private def stageOfQuad (q : Nat × Nat × Nat × Nat) : Nat := (allQuadsUpTo (quadLevel q)).idxOf q
private def quadOfStage (t : Nat) : Nat × Nat × Nat × Nat := let l := allQuadsUpTo (t + 2); l[t]?.getD (0, 0, 0, 0)
private theorem stageOfQuad_lt (q : Nat × Nat × Nat × Nat) : stageOfQuad q < (allQuadsUpTo (quadLevel q)).length :=
  List.idxOf_lt_length_of_mem ((mem_allQuadsUpTo_iff _ _).mpr le_rfl)
private theorem getElem?_allQuadsUpTo_stageOfQuad (q : Nat × Nat × Nat × Nat) :
    let l := allQuadsUpTo (quadLevel q); l[stageOfQuad q]? = some q := by
  have hlt := stageOfQuad_lt q
  dsimp only [stageOfQuad] at hlt ⊢
  rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf]
private theorem quadOfStage_stageOfQuad (q : Nat × Nat × Nat × Nat) : quadOfStage (stageOfQuad q) = q := by
  dsimp only [quadOfStage]
  have hlt1 : stageOfQuad q < (allQuadsUpTo (stageOfQuad q + 2)).length :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (allQuadsUpTo_length_ge _)
  have hlt2 := stageOfQuad_lt q
  obtain ⟨r₁, hr₁⟩ := allQuadsUpTo_mono (Nat.le_max_left (stageOfQuad q + 2) (quadLevel q))
  obtain ⟨r₂, hr₂⟩ := allQuadsUpTo_mono (Nat.le_max_right (stageOfQuad q + 2) (quadLevel q))
  let l1 := allQuadsUpTo (stageOfQuad q + 2); let l2 := allQuadsUpTo (quadLevel q)
  have heq : l1[stageOfQuad q]? = l2[stageOfQuad q]? := by
    have h1 := List.getElem?_append_left hlt1 (l₂ := r₁)
    have h2 := List.getElem?_append_left hlt2 (l₂ := r₂)
    rw [← hr₁] at h1; rw [← hr₂] at h2; exact h1.symm.trans h2
  rw [show l1 = allQuadsUpTo (stageOfQuad q + 2) from rfl] at heq
  rw [heq, getElem?_allQuadsUpTo_stageOfQuad]; rfl
private theorem quadOfStage_mem_allQuads (s : Nat) :
    let l := allQuadsUpTo (s + 2); l[s]? = some (quadOfStage s) := by
  dsimp only; have hlt : s < (allQuadsUpTo (s + 2)).length :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (allQuadsUpTo_length_ge s)
  rw [quadOfStage, List.getElem?_eq_getElem hlt]; rfl
private theorem stageOfQuad_quadOfStage (s : Nat) : stageOfQuad (quadOfStage s) = s := by
  have hmem : quadOfStage s ∈ allQuadsUpTo (s + 2) := List.mem_of_getElem? (quadOfStage_mem_allQuads s)
  have hle : quadLevel (quadOfStage s) ≤ s + 2 := (mem_allQuadsUpTo_iff _ _).mp hmem
  obtain ⟨r, hr⟩ := allQuadsUpTo_mono hle
  have hlt_l : stageOfQuad (quadOfStage s) < (allQuadsUpTo (s + 2)).length := by
    rw [hr, List.length_append]; exact Nat.lt_of_lt_of_le (stageOfQuad_lt _) (Nat.le_add_right _ _)
  have h1 := List.getElem?_append_left (stageOfQuad_lt (quadOfStage s)) (l₂ := r)
  rw [← hr, getElem?_allQuadsUpTo_stageOfQuad] at h1
  have h2 := quadOfStage_mem_allQuads s
  exact ((allQuadsUpTo_nodup (s + 2)).getElem?_inj hlt_l).mp (h1.trans h2.symm)
private theorem quadLevel_le_of_stage_le {s t : Nat} (hst : s ≤ t) :
    quadLevel (quadOfStage s) ≤ quadLevel (quadOfStage t) := by
  have hlt_t : t < (allQuadsUpTo (quadLevel (quadOfStage t))).length := by
    have h := stageOfQuad_lt (quadOfStage t); rwa [stageOfQuad_quadOfStage] at h
  generalize hS : quadLevel (quadOfStage t) = S at hlt_t ⊢
  have hlt_s : s < (allQuadsUpTo S).length := Nat.lt_of_le_of_lt hst hlt_t
  obtain ⟨r₁, hr₁⟩ := allQuadsUpTo_mono (Nat.le_max_left (s + 2) S)
  obtain ⟨r₂, hr₂⟩ := allQuadsUpTo_mono (Nat.le_max_right (s + 2) S)
  have h1 := List.getElem?_append_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (allQuadsUpTo_length_ge s)) (l₂ := r₁)
  have h2 := List.getElem?_append_left hlt_s (l₂ := r₂)
  rw [← hr₁, quadOfStage_mem_allQuads] at h1; rw [← hr₂] at h2
  have hmem : quadOfStage s ∈ allQuadsUpTo S := List.mem_of_getElem? (h2.symm.trans h1)
  exact (mem_allQuadsUpTo_iff S (quadOfStage s)).mp hmem
private theorem stage_le_two_pow {s t : Nat} (hst : s ≤ t) :
    s + 1 ≤ 2 ^ (5 * quadLevel (quadOfStage t)) := by
  set S := quadLevel (quadOfStage t)
  have ht_lt : t < (allQuadsUpTo S).length := by simpa [stageOfQuad_quadOfStage] using stageOfQuad_lt (quadOfStage t)
  have hle1 : t + 1 ≤ (S + 1) ^ 5 := le_trans ht_lt (allQuadsUpTo_length_le S)
  have hS1 : S + 1 ≤ 2 ^ S := by
    clear hst ht_lt hle1; induction S with
    | zero => decide
    | succ k ih => have := @Nat.one_le_two_pow k; rw [Nat.pow_succ]; omega
  calc s + 1 ≤ t + 1 := Nat.succ_le_succ hst
    _ ≤ (S + 1) ^ 5 := hle1
    _ ≤ (2 ^ S) ^ 5 := Nat.pow_le_pow_left hS1 5
    _ = 2 ^ (5 * S) := by rw [← Nat.pow_mul, Nat.mul_comm]
private def headerWord (e c k : Nat) : OracleCircuit.Word :=
  OracleCircuit.unary e ++ OracleCircuit.unary c ++ OracleCircuit.unary k
private def oracleKey (e c k : Nat) (x z : OracleCircuit.Word) : OracleCircuit.Word :=
  OracleComplexityClasses.pairWord (OracleComplexityClasses.pairWord (headerWord e c k) x) z
private def parseKey (w : OracleCircuit.Word) :
    Option ((Nat × Nat × Nat × Nat) × OracleCircuit.Word × OracleCircuit.Word) :=
  (OracleComplexityClasses.unpairWord w).bind fun p1 =>
    (OracleComplexityClasses.unpairWord p1.1).bind fun p2 =>
      (_root_.PNP.OracleCircuit.parseUnary p2.1).bind fun p3 =>
        (_root_.PNP.OracleCircuit.parseUnary p3.2).bind fun p4 =>
          (_root_.PNP.OracleCircuit.parseUnary p4.2).bind fun p5 =>
            if p5.2 = [] then some ((p3.1, p4.1, p5.1, p2.2.length), p2.2, p1.2) else none
private theorem parseKey_oracleKey (e c k : Nat) (x z : OracleCircuit.Word) :
    parseKey (oracleKey e c k x z) = some ((e, c, k, x.length), x, z) := by
  simp only [parseKey, oracleKey, headerWord, OracleComplexityClasses.unpairWord_pairWord, Option.bind_some,
    List.append_assoc, _root_.PNP.OracleCircuit.parseUnary_append]
  rw [← List.append_nil (_root_.PNP.OracleCircuit.unary k), _root_.PNP.OracleCircuit.parseUnary_append]; rfl
private theorem parseKey_sound {w : OracleCircuit.Word} {q : Nat × Nat × Nat × Nat}
    {x z : OracleCircuit.Word} (h : parseKey w = some (q, x, z)) :
    x.length = q.2.2.2 ∧ w = oracleKey q.1 q.2.1 q.2.2.1 x z ∧
      (OracleComplexityClasses.unpairWord w).map Prod.snd = some z := by
  unfold parseKey at h
  obtain ⟨⟨px, z'⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨hdr, x'⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨e, r1⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨c, r2⟩, h4, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨k, r3⟩, h5, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h h2 h3 h4 h5; split_ifs at h with hr3
  obtain ⟨rfl, rfl, rfl⟩ := by simpa using h
  rw [hr3] at h5
  have hhdr : hdr = headerWord e c k := by
    rw [_root_.PNP.OracleCircuit.parseUnary_sound _ _ _ h3, _root_.PNP.OracleCircuit.parseUnary_sound _ _ _ h4,
      _root_.PNP.OracleCircuit.parseUnary_sound _ _ _ h5]; simp [headerWord, List.append_assoc]
  have hw1 := (OracleComplexityClasses.unpairWord_eq_some_iff _ _ _).mp h1
  have hpx : px = OracleComplexityClasses.pairWord (headerWord e c k) x' :=
    hhdr ▸ (OracleComplexityClasses.unpairWord_eq_some_iff _ _ _).mp h2
  refine ⟨rfl, ?_, by simp [h1]⟩; rw [hw1, hpx, oracleKey]
private def padLen (t : Nat) : Nat := 8 * quadLevel (quadOfStage t) + 3
private def stageBadSufs (t : Nat) (oracleAt : Nat → OracleCircuit.Word → Bool) : List OracleCircuit.Word :=
  ((List.range (t + 1)).flatMap fun s =>
    let q := quadOfStage s
    (wordsOfLen q.2.2.2).flatMap fun x =>
      transcriptCode q.1 (oracleAt s) x (2 ^ (q.2.1 * (q.2.2.2 + 1) ^ q.2.2.1))).filterMap
    fun w => (OracleComplexityClasses.unpairWord w).map Prod.snd
private theorem stageBadSufs_length_lt (t : Nat) (oracleAt : Nat → OracleCircuit.Word → Bool) :
    (stageBadSufs t oracleAt).length < 2 ^ padLen t := by
  set S := quadLevel (quadOfStage t)
  have hS_pos : 1 ≤ S := by have := (quadLevel_bounds (quadOfStage t)).1; omega
  have hlen : ∀ {α : Type} (f : α → List OracleCircuit.Word) (l : List α) (B : Nat),
      (∀ a ∈ l, (f a).length ≤ B) → (l.flatMap f).length ≤ l.length * B := fun f l B hb => by
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have := hb a List.mem_cons_self; have := ih fun x hx => hb x (List.mem_cons_of_mem a hx); omega
  have hstage : ∀ s ∈ List.range (t + 1),
      ((wordsOfLen (quadOfStage s).2.2.2).flatMap fun x =>
        transcriptCode (quadOfStage s).1 (oracleAt s) x
          (2 ^ ((quadOfStage s).2.1 * ((quadOfStage s).2.2.2 + 1) ^ (quadOfStage s).2.2.1))).length ≤ 2 ^ (2 * S) := by
    intro s hs; have hst : s ≤ t := Nat.lt_succ_iff.mp (List.mem_range.mp hs)
    have hqS := quadLevel_le_of_stage_le hst; obtain ⟨_, _, _, _, hn, hc⟩ := quadLevel_bounds (quadOfStage s)
    refine le_trans (hlen _ _ (2 ^ S) fun x _ => le_trans (transcriptCode_length_le _ _ _ _)
      (Nat.pow_le_pow_right (by decide) (le_trans hc hqS))) ?_
    rw [wordsOfLen_length]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (le_trans hn.le hqS)))
      (by rw [← Nat.pow_add, show S + S = 2 * S by ring])
  dsimp only [stageBadSufs]
  have h1 : ((List.range (t + 1)).flatMap fun s =>
      let q := quadOfStage s
      (wordsOfLen q.2.2.2).flatMap fun x =>
        transcriptCode q.1 (oracleAt s) x (2 ^ (q.2.1 * (q.2.2.2 + 1) ^ q.2.2.1))).length ≤ 2 ^ (7 * S) := by
    refine le_trans (hlen _ (List.range (t + 1)) (2 ^ (2 * S)) hstage) ?_
    simp only [List.length_range]
    have hst : t + 1 ≤ 2 ^ (5 * S) := stage_le_two_pow le_rfl
    have hmul := Nat.mul_le_mul_right (2 ^ (2 * S)) hst
    rw [← Nat.pow_add, show 5 * S + 2 * S = 7 * S by ring] at hmul; exact hmul
  exact lt_of_le_of_lt (le_trans (List.length_filterMap_le _ _) h1)
    (Nat.pow_lt_pow_right (by decide) (by dsimp only [padLen]; omega))
private theorem nodup_length_le_of_subset : ∀ {l₁ l₂ : List OracleCircuit.Word},
    l₁.Nodup → l₁ ⊆ l₂ → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, l₂, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have hx : x ∈ l₂ := hsub List.mem_cons_self
    have hsub' : xs ⊆ l₂.erase x := fun y hy =>
      (List.mem_erase_of_ne (fun he => hnd.1 (by subst he; exact hy))).mpr (hsub (List.mem_cons_of_mem x hy))
    have ih := nodup_length_le_of_subset hnd.2 hsub'
    rw [List.length_erase_of_mem hx] at ih
    have hl : 1 ≤ l₂.length := List.length_pos_of_mem hx
    simp only [List.length_cons]; omega
private theorem exists_fresh_key (n : Nat) (bad : List OracleCircuit.Word) (hbad : bad.length < 2 ^ n) :
    ∃ z : OracleCircuit.Word, z.length = n ∧ z ∉ bad := by
  have hlen : bad.length < (wordsOfLen n).length := by rw [wordsOfLen_length]; exact hbad
  by_contra hnone; push Not at hnone
  have hsub : wordsOfLen n ⊆ bad := fun z hz => hnone z ((mem_wordsOfLen_iff _ _).mp hz)
  exact absurd (nodup_length_le_of_subset (wordsOfLen_nodup n) hsub) (Nat.not_le_of_gt hlen)
private noncomputable def chooseFreshKey (n : Nat) (bad : List OracleCircuit.Word) (h : bad.length < 2 ^ n) :
    OracleCircuit.Word := Classical.choose (exists_fresh_key n bad h)
private theorem chooseFreshKey_spec (n : Nat) (bad : List OracleCircuit.Word) (h : bad.length < 2 ^ n) :
    (chooseFreshKey n bad h).length = n ∧ chooseFreshKey n bad h ∉ bad :=
  Classical.choose_spec (exists_fresh_key n bad h)
private theorem stageBadSufs_congr (t : Nat) {o₁ o₂ : Nat → OracleCircuit.Word → Bool}
    (h : ∀ s ≤ t, o₁ s = o₂ s) : stageBadSufs t o₁ = stageBadSufs t o₂ := by
  simp only [stageBadSufs]; congr 1; apply List.flatMap_congr; intro s hs
  rw [h s (Nat.lt_succ_iff.mp (List.mem_range.mp hs))]
private noncomputable def stageOracle : Nat → OracleCircuit.Word → Bool
  | 0 => fun _ => false
  | t + 1 =>
      let prev : Nat → OracleCircuit.Word → Bool := fun s => if _ : s ≤ t then stageOracle s else fun _ => false
      let key := chooseFreshKey (padLen t) (stageBadSufs t prev) (stageBadSufs_length_lt t prev)
      fun w => match parseKey w with
        | some (q, x, z) =>
            if q = quadOfStage t ∧ z = key then
              decide (evalCode q.1 (stageOracle t) x (2 ^ (q.2.1 * (q.2.2.2 + 1) ^ q.2.2.1)) = some true)
            else stageOracle t w
        | none => stageOracle t w
termination_by t => t
private noncomputable def stageKey (t : Nat) : OracleCircuit.Word :=
  chooseFreshKey (padLen t) (stageBadSufs t stageOracle) (stageBadSufs_length_lt t stageOracle)
private theorem stageKey_length (t : Nat) : (stageKey t).length = padLen t :=
  (chooseFreshKey_spec (padLen t) (stageBadSufs t stageOracle) (stageBadSufs_length_lt t stageOracle)).1
private theorem stageKey_not_mem (t : Nat) : stageKey t ∉ stageBadSufs t stageOracle :=
  (chooseFreshKey_spec (padLen t) (stageBadSufs t stageOracle) (stageBadSufs_length_lt t stageOracle)).2
private theorem stageOracle_zero (w : OracleCircuit.Word) : stageOracle 0 w = false := by rw [stageOracle]
private theorem stageOracle_succ (t : Nat) (w : OracleCircuit.Word) :
    stageOracle (t + 1) w = match parseKey w with
      | some (q, x, z) =>
          if q = quadOfStage t ∧ z = stageKey t then
            decide (evalCode q.1 (stageOracle t) x (2 ^ (q.2.1 * (q.2.2.2 + 1) ^ q.2.2.1)) = some true)
          else stageOracle t w
      | none => stageOracle t w := by
  have hcongr : stageBadSufs t (fun s => if _ : s ≤ t then stageOracle s else fun _ => false) =
      stageBadSufs t stageOracle := stageBadSufs_congr t fun s hs => by simp [hs]
  have hkey : chooseFreshKey (padLen t)
      (stageBadSufs t (fun s => if _ : s ≤ t then stageOracle s else fun _ => false))
      (stageBadSufs_length_lt t _) = stageKey t := by
    dsimp only [stageKey, chooseFreshKey]; simp only [hcongr]
  conv_lhs => rw [stageOracle]
  dsimp only; rw [hkey]
private noncomputable def limitB (w : OracleCircuit.Word) : Bool :=
  match parseKey w with
  | some (q, _, _) => stageOracle (stageOfQuad q + 1) w
  | none => false
private theorem stageOracle_of_parse_none {w : OracleCircuit.Word} (hn : parseKey w = none) :
    ∀ m : Nat, stageOracle m w = false
  | 0 => stageOracle_zero w
  | m + 1 => by rw [stageOracle_succ, hn]; exact stageOracle_of_parse_none hn m
private theorem stageOracle_stabilize {w : OracleCircuit.Word} {q : Nat × Nat × Nat × Nat} {x z : OracleCircuit.Word}
    (hp : parseKey w = some (q, x, z)) :
    (∀ m ≤ stageOfQuad q, stageOracle m w = false) ∧
      (∀ m, stageOfQuad q + 1 ≤ m → stageOracle m w = stageOracle (stageOfQuad q + 1) w) := by
  have hlo : ∀ m ≤ stageOfQuad q, stageOracle m w = false := by
    intro m hm; induction m with
    | zero => exact stageOracle_zero w
    | succ m ih =>
      rw [stageOracle_succ, hp]
      have hne : q ≠ quadOfStage m := fun he => by
        have := congrArg stageOfQuad he; rw [stageOfQuad_quadOfStage] at this; omega
      simp [hne, ih (Nat.le_of_succ_le hm)]
  have hhi : ∀ m, stageOfQuad q + 1 ≤ m → stageOracle m w = stageOracle (stageOfQuad q + 1) w := by
    intro m hm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm; clear hm
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [Nat.add_succ, stageOracle_succ, hp]
      have hne : q ≠ quadOfStage (stageOfQuad q + 1 + d) := fun he => by
        have := congrArg stageOfQuad he; rw [stageOfQuad_quadOfStage] at this; omega
      simp [hne, ih]
  exact ⟨hlo, hhi⟩
private theorem limitB_agree_transcript (s : Nat) (x : OracleCircuit.Word) (hx : x.length = (quadOfStage s).2.2.2)
    {w : OracleCircuit.Word}
    (hw : w ∈ transcriptCode (quadOfStage s).1 (stageOracle s) x
      (2 ^ ((quadOfStage s).2.1 * ((quadOfStage s).2.2.2 + 1) ^ (quadOfStage s).2.2.1))) :
    limitB w = stageOracle s w := by
  cases hp : parseKey w with
  | none => rw [limitB, hp, stageOracle_of_parse_none hp]
  | some p =>
    rcases p with ⟨q, x', z⟩; set u := stageOfQuad q
    rcases le_or_gt (u + 1) s with hle | hgt
    · simp only [limitB, hp]; exact ((stageOracle_stabilize hp).2 s hle).symm
    · have hsu : s ≤ u := Nat.lt_succ_iff.mp hgt
      have hunp := (parseKey_sound hp).2.2
      have hbad : z ∈ stageBadSufs u stageOracle := by
        simp only [stageBadSufs, List.mem_filterMap, List.mem_flatMap, List.mem_range]
        exact ⟨w, ⟨s, Nat.lt_succ_of_le hsu, x, (mem_wordsOfLen_iff _ _).mpr hx, hw⟩, hunp⟩
      have hzne : z ≠ stageKey u := fun he => stageKey_not_mem u (by rw [← he]; exact hbad)
      have h0 : stageOracle (u + 1) w = false := by
        rw [stageOracle_succ, hp]; simp [hzne, (stageOracle_stabilize hp).1 u le_rfl]
      simp only [limitB, hp]; change stageOracle (u + 1) w = stageOracle s w
      rw [h0, (stageOracle_stabilize hp).1 s hsu]
private theorem evalCode_limitB_eq_stage (e c k : Nat) (x : OracleCircuit.Word) :
    evalCode e limitB x (2 ^ (c * (x.length + 1) ^ k)) =
      evalCode e (stageOracle (stageOfQuad (e, c, k, x.length))) x (2 ^ (c * (x.length + 1) ^ k)) := by
  set t := stageOfQuad (e, c, k, x.length)
  rw [evalCode_corresponds, evalCode_corresponds]
  refine OracleFuel.eval_eq_of_transcript_agreement _ _ _ _ _ fun w hw => ?_
  rw [← transcriptCode_corresponds] at hw
  have hx : x.length = (quadOfStage t).2.2.2 := by simp [t, quadOfStage_stageOfQuad]
  have heq : (quadOfStage t).1 = e ∧ (quadOfStage t).2.1 = c ∧ (quadOfStage t).2.2.1 = k := by
    simp [t, quadOfStage_stageOfQuad]
  have hw' : w ∈ transcriptCode (quadOfStage t).1 (stageOracle t) x
      (2 ^ ((quadOfStage t).2.1 * ((quadOfStage t).2.2.2 + 1) ^ (quadOfStage t).2.2.1)) := by
    simpa only [heq.1, heq.2.1, heq.2.2, ← hx] using hw
  exact limitB_agree_transcript t x hx hw'
private noncomputable def queryCircuit (e c k n : Nat) : OracleCircuit.Circuit :=
  let hdr := headerWord e c k
  let pref := OracleCircuit.unary (2 * hdr.length + n + 1) ++ OracleCircuit.unary hdr.length ++ hdr
  let suf := stageKey (stageOfQuad (e, c, k, n))
  let idxs := pref.map (fun b => if b then n + 1 else n) ++ List.range n ++ suf.map (fun b => if b then n + 1 else n)
  ⟨n, (List.range n).map OracleCircuit.Gate.input ++ [.falsum, .verum, .oracle idxs], n + 2⟩
private theorem queryCircuit_wellFormed (e c k n : Nat) : (queryCircuit e c k n).WellFormed := by
  constructor
  · simp [queryCircuit]
  · intro i; by_cases hi : i.val < n
    · simp [queryCircuit, hi, OracleCircuit.Gate.valid]
    · have hin : i.val < n + 3 := by simpa [queryCircuit] using i.isLt
      rcases show i.val = n ∨ i.val = n + 1 ∨ i.val = n + 2 by omega with h | h | h
      · simp [queryCircuit, h, OracleCircuit.Gate.valid]
      · simp [queryCircuit, h, OracleCircuit.Gate.valid]
      · simp only [queryCircuit, h]
        rw [List.getElem_append_right (by simp)]
        simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left,
          List.getElem_cons_succ, List.getElem_cons_zero, OracleCircuit.Gate.valid,
          List.all_eq_true, decide_eq_true_eq, List.mem_append, List.mem_map, List.mem_range]
        rintro j ((⟨b, _, rfl⟩ | hj) | ⟨b, _, rfl⟩)
        · cases b <;> simp
        · omega
        · cases b <;> simp
private theorem queryCircuit_evaluate (e c k n : Nat) (z : OracleCircuit.Word) (hz : z.length = n) :
    OracleCircuit.evaluate limitB (queryCircuit e c k n) z =
      decide (evalCode e limitB z (2 ^ (c * (n + 1) ^ k)) = some true) := by
  set hdr := headerWord e c k
  set pref := OracleCircuit.unary (2 * hdr.length + n + 1) ++ OracleCircuit.unary hdr.length ++ hdr
  set suf := stageKey (stageOfQuad (e, c, k, n))
  have hi : (List.range n).map (OracleCircuit.lookup z) = z := by simpa [hz] using OracleCircuit.lookup_range z
  have hmap (xs tl : OracleCircuit.Word) :
      (xs.map (fun b => if b then n + 1 else n)).map (OracleCircuit.lookup (z ++ false :: true :: tl)) = xs := by
    induction xs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.map_cons, List.map_cons]; congr 1
      cases b <;> simp [OracleCircuit.lookup, hz]
  have hrng (tl : OracleCircuit.Word) : (List.range n).map (OracleCircuit.lookup (z ++ false :: true :: tl)) = z := by
    conv_rhs => rw [← hi]
    refine List.map_congr_left fun j hj => ?_
    have hlt : j < z.length := by simpa [hz] using List.mem_range.mp hj
    rw [OracleCircuit.lookup, OracleCircuit.lookup, List.getElem?_append_left hlt]
  have hkey : pref ++ z ++ suf = oracleKey e c k z suf := by
    dsimp only [oracleKey, OracleComplexityClasses.pairWord, pref, hdr]
    simp only [List.length_append, OracleCircuit.unary_length, hz, List.append_assoc]
    rw [show hdr.length + 1 + (hdr.length + n) = 2 * hdr.length + n + 1 by omega]
  have hev : OracleCircuit.evaluate limitB (queryCircuit e c k n) z = limitB (oracleKey e c k z suf) := by
    rw [OracleCircuit.evaluate, queryCircuit, OracleCircuit.evalGates_append, OracleCircuit.evalGates_inputs, hi]
    simp only [OracleCircuit.evalGates, OracleCircuit.Gate.eval, List.map_append, List.append_assoc,
      List.cons_append, List.nil_append]
    rw [hmap _ [], hmap _ [], hmap _ [], hrng [], hmap _ []]
    rw [OracleCircuit.lookup, List.getElem?_append_right (by simp [hz])]
    simp [hz]
    congr 1
    simpa [← List.append_assoc, pref, hdr, suf] using hkey
  rw [hev]
  set t := stageOfQuad (e, c, k, n)
  have hp : parseKey (oracleKey e c k z suf) = some ((e, c, k, n), z, suf) := by
    simpa [hz] using parseKey_oracleKey e c k z suf
  have hqt : quadOfStage t = (e, c, k, n) := quadOfStage_stageOfQuad _
  simp only [limitB, hp]
  rw [show stageOfQuad (e, c, k, n) = t from rfl, ← hz, evalCode_limitB_eq_stage, stageOracle_succ, hp]
  simp [hqt, suf, t, hz]
private theorem queryCircuit_encode_length (e c k n : Nat) :
    (OracleCircuit.encode (queryCircuit e c k n)).length ≤ (64 * (e + c + k + 4) + 120) * (n + 1) ^ (k + 2) := by
  set hdr := headerWord e c k; set suf := stageKey (stageOfQuad (e, c, k, n))
  have hhdr : hdr.length = e + c + k + 3 := by simp [hdr, headerWord, OracleCircuit.unary_length]; omega
  have h1 : 1 ≤ n + 1 := Nat.succ_pos _; have hP1 : 1 ≤ (n + 1) ^ (k + 1) := Nat.one_le_pow _ _ h1
  have hnpow : n + 1 ≤ (n + 1) ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) (n + 1)
  have hsuf : suf.length ≤ 8 * ((2 * (c + e + k + 2)) * (n + 1) ^ (k + 1)) + 3 := by
    rw [show suf.length = padLen (stageOfQuad (e, c, k, n)) from stageKey_length _]
    rw [padLen, quadOfStage_stageOfQuad]; dsimp only [quadLevel]
    have hpowk : (n + 1) ^ k ≤ (n + 1) ^ (k + 1) := Nat.pow_le_pow_right h1 (Nat.le_succ k)
    have hle1 : (c + 1) * (n + 1) ^ k ≤ (c + 1) * (n + 1) ^ (k + 1) := Nat.mul_le_mul_left _ hpowk
    have hle2 : e + c + k + n + 1 ≤ (e + c + k + 1) * (n + 1) ^ (k + 1) := by
      have hm := Nat.le_mul_of_pos_right (e + c + k) hP1
      rw [Nat.add_mul, Nat.one_mul, show e + c + k + n + 1 = (e + c + k) + (n + 1) by omega]
      exact Nat.add_le_add hm hnpow
    have hsum : (c + 1) * (n + 1) ^ k + e + c + k + n + 1 ≤ (2 * (c + e + k + 2)) * (n + 1) ^ (k + 1) := by
      calc (c + 1) * (n + 1) ^ k + e + c + k + n + 1
          = (c + 1) * (n + 1) ^ k + (e + c + k + n + 1) := by omega
        _ ≤ (c + 1) * (n + 1) ^ (k + 1) + (e + c + k + 1) * (n + 1) ^ (k + 1) := Nat.add_le_add hle1 hle2
        _ ≤ (2 * (c + e + k + 2)) * (n + 1) ^ (k + 1) := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hfields : ∀ (l : List Nat), (∀ i ∈ l, i ≤ n + 1) → (OracleCircuit.fields l).length ≤ l.length * (n + 2) := by
    intro l hl; induction l with
    | nil => simp [OracleCircuit.fields]
    | cons a as ih =>
      unfold OracleCircuit.fields at ih ⊢
      simp only [List.flatMap_cons, List.length_append, List.length_cons, OracleCircuit.unary_length, Nat.succ_mul]
      have ha := hl a List.mem_cons_self; have hb := ih fun x hx => hl x (List.mem_cons_of_mem a hx)
      rw [Nat.add_comm (as.length * (n + 2)) (n + 2)]; omega
  set idxsL := (OracleCircuit.unary (2 * hdr.length + n + 1) ++ OracleCircuit.unary hdr.length ++ hdr).map
      (fun b => if b then n + 1 else n) ++ List.range n ++ suf.map (fun b => if b then n + 1 else n)
  have hidx_mem : ∀ i ∈ idxsL, i ≤ n + 1 := by
    intro i hi; simp only [idxsL, List.mem_append, List.mem_map, List.mem_range] at hi
    rcases hi with (⟨b, _, rfl⟩ | hi) | ⟨b, _, rfl⟩ <;> [cases b <;> simp; omega; cases b <;> simp]
  have hidx_len : idxsL.length ≤ (4 * (e + c + k + 1) + 16 * (c + e + k + 2) + 24) * (n + 1) ^ (k + 1) := by
    simp only [idxsL, List.length_append, List.length_map, List.length_range, OracleCircuit.unary_length, hhdr]
    have hp1 : 4 * (e + c + k + 3) + 9 ≤ (4 * (e + c + k + 3) + 9) * (n + 1) ^ (k + 1) :=
      Nat.le_mul_of_pos_right _ hP1
    have hp2 : 2 * n ≤ 2 * (n + 1) ^ (k + 1) := by omega
    have hp3 : 4 * (e + c + k + 3) + 2 * n + 9 ≤ (4 * (e + c + k + 1) + 24) * (n + 1) ^ (k + 1) := by
      calc 4 * (e + c + k + 3) + 2 * n + 9
          = (4 * (e + c + k + 3) + 9) + 2 * n := by omega
        _ ≤ (4 * (e + c + k + 3) + 9) * (n + 1) ^ (k + 1) + 2 * (n + 1) ^ (k + 1) := Nat.add_le_add hp1 hp2
        _ ≤ (4 * (e + c + k + 1) + 24) * (n + 1) ^ (k + 1) := by
            rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have hpre : 2 * (e + c + k + 3) + n + 1 + 1 + (e + c + k + 3 + 1) + (e + c + k + 3) + n + suf.length ≤
        (4 * (e + c + k + 3) + 2 * n + 9) + 8 * ((2 * (c + e + k + 2)) * (n + 1) ^ (k + 1)) := by omega
    refine le_trans hpre (le_trans (Nat.add_le_add_right hp3 _) ?_)
    rw [show 8 * ((2 * (c + e + k + 2)) * (n + 1) ^ (k + 1)) = (16 * (c + e + k + 2)) * (n + 1) ^ (k + 1) by ring]
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hen_in :
      (OracleCircuit.encodeGates ((List.range n).map OracleCircuit.Gate.input)).length ≤ n ^ 2 + 4 * n := by
    have := OracleCircuit.input_and_argument_length n; omega
  have h_orac : (OracleCircuit.encodeGate (.oracle idxsL)).length ≤ 4 + idxsL.length * (n + 3) := by
    simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons, List.length_nil,
      OracleCircuit.unary_length]
    have hf := hfields idxsL hidx_mem
    have hmul : idxsL.length + idxsL.length * (n + 2) = idxsL.length * (n + 3) := by ring
    omega
  have henc : (OracleCircuit.encode (queryCircuit e c k n)).length ≤
      n ^ 2 + 12 * n + 40 + idxsL.length * (n + 3) := by
    rw [OracleCircuit.encode, queryCircuit]
    simp only [OracleCircuit.encodeGates, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append, List.length_map, List.length_range,
      OracleCircuit.unary_length]
    change n + 1 + (n + 3 + 1) + (n + 2 + 1) + ((OracleCircuit.encodeGates ((List.range n).map
      OracleCircuit.Gate.input)).length + ((OracleCircuit.encodeGate .falsum).length +
      ((OracleCircuit.encodeGate .verum).length + (OracleCircuit.encodeGate (.oracle idxsL)).length))) ≤ _
    have hf : (OracleCircuit.encodeGate .falsum).length = 3 := rfl
    have hv : (OracleCircuit.encodeGate .verum).length = 3 := rfl
    generalize hG : (OracleCircuit.encodeGates ((List.range n).map OracleCircuit.Gate.input)).length = gIn at hen_in ⊢
    generalize hO : (OracleCircuit.encodeGate (.oracle idxsL)).length = gOr at h_orac ⊢
    generalize hI : idxsL.length = ilen at h_orac ⊢
    omega
  have hmul_n : idxsL.length * (n + 3) ≤
      (3 * (4 * (e + c + k + 1) + 16 * (c + e + k + 2) + 24)) * (n + 1) ^ (k + 2) := by
    have hn3 : n + 3 ≤ 3 * (n + 1) := by omega
    calc idxsL.length * (n + 3)
        ≤ ((4 * (e + c + k + 1) + 16 * (c + e + k + 2) + 24) * (n + 1) ^ (k + 1)) * (3 * (n + 1)) :=
          Nat.mul_le_mul hidx_len hn3
      _ = (3 * (4 * (e + c + k + 1) + 16 * (c + e + k + 2) + 24)) * (n + 1) ^ (k + 2) := by
          rw [Nat.pow_succ]; ring
  have hnsq : n ^ 2 + 12 * n + 40 ≤ 40 * (n + 1) ^ (k + 2) := by
    have hsq : (n + 1) ^ 2 ≤ (n + 1) ^ (k + 2) := Nat.pow_le_pow_right h1 (by omega)
    nlinarith [show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring]
  have htot : (OracleCircuit.encode (queryCircuit e c k n)).length ≤
      (40 + 3 * (4 * (e + c + k + 1) + 16 * (c + e + k + 2) + 24)) * (n + 1) ^ (k + 2) := by
    have ha := Nat.add_le_add hnsq hmul_n; rw [← Nat.add_mul] at ha; exact le_trans henc ha
  exact le_trans htot (Nat.mul_le_mul_right _ (by omega))
end CollapseOracle
/-- **Deterministic Relativized Collapse Oracle (`bft_collapse_oracle_exp_and_pspace_in_ppoly`):**
There exists a fixed Boolean oracle `B : Word → Bool` relative to which both deterministic exponential
time (`InBM_EXPOracle B`) and deterministic polynomial space (`InBM_PSPACEOracle B`) collapse into
relativized polynomial-size circuits (`InPPolyOracle B`). This is weaker than the `MA_EXP^B ⊆ P^B/poly`
oracle of the 1998 paper and does not by itself show that `MA_EXP ⊄ P/poly` is non-relativizing. -/
theorem bft_collapse_oracle_exp_and_pspace_in_ppoly :
    ∃ B : OracleCircuit.Word → Bool,
      (∀ L : OracleCircuit.Word → Bool, InBM_EXPOracle B L → InPPolyOracle B L) ∧
      (∀ L : OracleCircuit.Word → Bool, InBM_PSPACEOracle B L → InPPolyOracle B L) := by
  refine ⟨limitB, fun L ⟨e, c, k, he⟩ => ?_, fun L hP => ?_⟩
  · refine ⟨64 * (e + c + k + 4) + 120, k + 2, fun n => ?_⟩
    refine ⟨queryCircuit e c k n, queryCircuit_wellFormed e c k n, rfl, queryCircuit_encode_length e c k n,
      fun z hz => ?_⟩
    rw [queryCircuit_evaluate e c k n z hz, ← hz, he z]; simp
  · obtain ⟨e, c, k, he⟩ := inBM_PSPACEOracle_subset_inBM_EXPOracle limitB L hP
    refine ⟨64 * (e + c + k + 4) + 120, k + 2, fun n => ?_⟩
    refine ⟨queryCircuit e c k n, queryCircuit_wellFormed e c k n, rfl, queryCircuit_encode_length e c k n,
      fun z hz => ?_⟩
    rw [queryCircuit_evaluate e c k n z hz, ← hz, he z]; simp
/-! ## Section 3: Unconditional BFT (`1998`) and Classical Barriers Atlas -/
/-- **BFT (`1998`) Synthesis:** Unconditional `MA_EXP ⊄ P/poly`, `EXPSPACE ⊄ P/poly`, `tvQBF ∈ PSPACE`,
`tvQBF ∈ P/poly → PSPACE ⊆ MA`, and a deterministic relativized collapse oracle `B` placing
`EXP^B ⊆ P^B/poly` and `PSPACE^B ⊆ P^B/poly`. -/
theorem bft98_unconditional_maexp_separation_and_pspace_collapse :
    (∃ L : OracleCircuit.Word → Bool, InBM_MAExp L ∧ ¬ BFTNonrelativizingMAExpCore.InPPoly L) ∧
    (∀ k : Nat, ∃ L : OracleCircuit.Word → Bool, InBM_MAExp L ∧ ¬ InFixedPolySize L k) ∧
    (∃ L : OracleCircuit.Word → Bool, InBM_EXPSPACE L ∧ ¬ BFTNonrelativizingMAExpCore.InPPoly L) ∧
    InBM_PSPACE SanthanamMA1LowerBound.tvQBF ∧
    (BFTNonrelativizingMAExpCore.InPPoly SanthanamMA1LowerBound.tvQBF →
      ∀ L : OracleCircuit.Word → Bool, InBM_PSPACE L → InBM_MA L) ∧
    (∃ B : OracleCircuit.Word → Bool,
      (∀ L : OracleCircuit.Word → Bool, InBM_EXPOracle B L → InPPolyOracle B L) ∧
      (∀ L : OracleCircuit.Word → Bool, InBM_PSPACEOracle B L → InPPolyOracle B L)) :=
  ⟨bft_1998_maexp_not_subset_ppoly, bft_1998_maexp_not_subset_fixed_poly_size,
    expspace_not_subset_ppoly, tvQBF_inBM_PSPACE,
    pspace_subset_ppoly_implies_pspace_subset_ma, bft_collapse_oracle_exp_and_pspace_in_ppoly⟩
/-- **Classical Complexity Barriers & BFT (`1998`) Atlas:** Combines unconditional
`MA_EXP ⊄ P/poly` (`bft_1998_maexp_not_subset_ppoly`) and the deterministic relativized collapse (`EXP^B,
PSPACE^B ⊆ P^B/poly`) with Kannan's circuit lower-bound predicate, collapsing oracle non-uniformity
(`CircuitClosureCollapse`), Beigel's `P^{NP^A} ⊈ PP^A` relativization barrier, and bidirectional
algebrization barriers (`AlgebrizationBarrier`). -/
theorem bft98_separation_vs_classical_barriers_atlas :
    (∃ L : OracleCircuit.Word → Bool, InBM_MAExp L ∧ ¬ BFTNonrelativizingMAExpCore.InPPoly L) ∧
    (∃ B : OracleCircuit.Word → Bool,
      (∀ L : OracleCircuit.Word → Bool, InBM_EXPOracle B L → InPPolyOracle B L) ∧
      (∀ L : OracleCircuit.Word → Bool, InBM_PSPACEOracle B L → InPPolyOracle B L)) ∧
    (∀ c k : Nat, ∃ L : OracleCircuit.Word → Bool,
      PNP.KannanTheorem.InPolySigma2 L ∧
      ∀ N₀ : Nat, ∃ n ≥ N₀, ¬ ConstructiveKarpLipton.HasCircuitOfBitSize L n (c * (n + 1) ^ k)) ∧
    (PNP.CircuitClosureCollapse.CollapsingOracle PNP.CircuitClosureOracle.bstar ∧
      ¬ ∃ e : Nat, ∀ A : OracleCircuit.Word → Bool, PNP.CircuitClosureCollapse.CollapsingOracle A →
        ∃ c k : Nat, ∀ x : OracleCircuit.Word, ∃ b : Bool,
          evalCode e A x (c * (x.length + 1) ^ k) = some b ∧ (b = true ↔ OracleCircuit.Sat A x)) ∧
    (∀ Ms : Nat → PNP.BeigelOraclePNPvPPTheorem.PPOracleMachine,
      ¬ ∀ A : PNP.BeigelOraclePNPvPPTheorem.Orc, ∃ e, ∀ n,
        (Ms e).accepts A n = PNP.BeigelOraclePNPvPPTheorem.lomb A n) ∧
    ((∀ L : List Bool → Bool,
        OracleComplexityClasses.InNPA (AlgebrizationBarrier.algExtOracle AlgebrizationBarrier.algFixOracle) L →
        OracleComplexityClasses.InPA (AlgebrizationBarrier.algExtOracle AlgebrizationBarrier.algFixOracle) L) ∧
      (OracleComplexityClasses.InNPA AlgebrizationBarrier.sepOracle
          (CircuitClosureOracle.satBool AlgebrizationBarrier.sepOracle) ∧
        ¬ OracleComplexityClasses.InPA (AlgebrizationBarrier.algExtOracle AlgebrizationBarrier.sepOracle)
          (CircuitClosureOracle.satBool AlgebrizationBarrier.sepOracle))) :=
  ⟨bft_1998_maexp_not_subset_ppoly, bft_collapse_oracle_exp_and_pspace_in_ppoly,
    fun c k => PNP.KannanTheorem.kannan_sigma2_circuit_lower_bound c k,
    ⟨PNP.CircuitClosureCollapse.bstar_collapsing, PNP.CircuitClosureCollapse.no_uniform_collapsing_solver⟩,
    fun Ms => PNP.BeigelOraclePNPvPPTheorem.no_relativizing_PNP_in_PP Ms,
    ⟨PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.1.1,
      PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.2.1.1⟩⟩
/-- **Unified Three-Barriers Companion:** Packages BFT (`1998`) alongside `three_barriers_p_vs_np_synthesis`
(relativization, natural proofs, and algebrization). -/
theorem bft98_with_three_barriers_synthesis :
    (∃ L : OracleCircuit.Word → Bool, InBM_MAExp L ∧ ¬ BFTNonrelativizingMAExpCore.InPPoly L) ∧
    (∃ B : OracleCircuit.Word → Bool,
      (∀ L : OracleCircuit.Word → Bool, InBM_EXPOracle B L → InPPolyOracle B L) ∧
      (∀ L : OracleCircuit.Word → Bool, InBM_PSPACEOracle B L → InPPolyOracle B L)) ∧
    ((∀ L : List Bool → Bool,
        OracleComplexityClasses.InNPA CircuitClosureOracle.bstar L →
        OracleComplexityClasses.InPA CircuitClosureOracle.bstar L) ∧
      (OracleComplexityClasses.InNPA AlgebrizationBarrier.sepOracle
          (CircuitClosureOracle.satBool AlgebrizationBarrier.sepOracle) ∧
        ¬ OracleComplexityClasses.InPA AlgebrizationBarrier.sepOracle
          (CircuitClosureOracle.satBool AlgebrizationBarrier.sepOracle))) :=
  ⟨bft_1998_maexp_not_subset_ppoly, bft_collapse_oracle_exp_and_pspace_in_ppoly,
    ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.1,
      PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.2.1⟩⟩
end PNP.NonrelativizingSepBFT98Atlas
