/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import PNP.DvorakKoucky21CardModelCore
import PNP.DvorakKoucky21BarringtonSimTheorem
import PNP.CF91A5CommutatorAndSafeStorageCore
/-!
# Dvořák–Koucký (STACS 2021): Branching Programs, Register Engine, and Bit-Vector Combinators
Formalizes Theorems 2 and 7 together with the composable oblivious register engine, bit-vector
`CardProg` combinators, and `[DK21-E4]` `SEL`-polarity repair from Pavel Dvořák and Michal Koucký,
*"Barrington Plays Cards: The Complexity of Card-Based Protocols"*, *STACS 2021*, LIPIcs Vol. 187,
Art. 26, pp. 26:1–26:17 (`doi:10.4230/LIPIcs.STACS.2021.26`, `arXiv:2010.08445v1`):
1. **Theorem 7 (`SP ⊆ PB`), `[DK21-E2, E3]` Negative Controls, and Theorem 2 (`SP = NC¹`):**
   Schedule-oblivious read-only simulation (`protocolToLayeredBP`), explicit failure witnesses when
   `InputScheduleOblivious` or `n ≥ 1` is omitted, `SP = NC¹`, and `Nat.clog 2` polynomial bounds.
2. **Composable Oblivious Register Engine (`CardOp`, `CardProg`, `castWorkProto`):**
   Reusable constant-card `const2SubProto`, `copy0to1SubProto`, `selArena16SubProto`, workspace-cast
   transport, and compiled read-only / read-write register programs with `StageOK` and `RWStageOK`.
3. **Bit-Vector `CardProg` Combinators and `[DK21-E4]` Refutation:**
   `flatRange`, binary bit extraction (`bitOfNat`), read-only `CardProg` combinators (`progConstBits`,
   `progCopyBits`, `progCondConstBits`, `progSelBits`, `progEqConstBits`, `progMuxReadInp`), and
   literal refutation of `[DK21-E4]`'s `SEL` inversion (`dk21_e4_sel_inversion_refutation`).
-/
set_option autoImplicit false
namespace PNP.DvorakKoucky21TMSimAndEncodingsTheorem
open PNP.DvorakKoucky21CardModelCore PNP.DvorakKoucky21BarringtonSimTheorem
open PNP.CF91A5CommutatorAndSafeStorageCore
/-! ## Section 1: Theorem 7 (`SP ⊆ PB`), `[DK21-E2, E3]`, Theorem 2 (`SP = NC¹`), and `Nat.clog` Bounds -/
/-- Reconstructs input slot `i` from its publicly visible status and original card under `IsReadOnly`. -/
def reconstructInpSlot {c : ℕ} (v : VisSlot c) (orig : Slot c) : Slot c :=
  match v with | .empty => none | .faceDown => orig | .faceUp s => some ⟨s, true⟩
private theorem reconstructInpSlot_eq {c inSlots w : ℕ} {α : Type}
    {proto : ObliviousProtocol c inSlots w} {encode : α → Fin inSlots → Slot c}
    (hro : IsReadOnly proto encode) {x : α} {t : ℕ} {st : TableState c inSlots w}
    (hr : ReachableAt proto.toSubProto ⟨encode x, proto.initDeck⟩ t st) (i : Fin inSlots) :
    st.inp i = reconstructInpSlot (st.vis.inpVis i) (encode x i) := by
  simp only [TableState.vis, reconstructInpSlot]
  cases h : st.inp i with
  | none => rfl
  | some card => have heq := hro x t st hr i card h; rcases card with ⟨_, fu⟩; cases fu <;> simp [Slot.vis, heq]
/-- Canonical equivalence encoding `(done, workspace)` as `Fin (2 * (2 * c + 1) ^ (2 * s))`. -/
noncomputable def workPairEquiv (c s : ℕ) :
    (Bool × (Fin (2 * s) → Slot c)) ≃ Fin (2 * (2 * c + 1) ^ (2 * s)) :=
  let eqW := (Fintype.equivFin (Fin (2 * s) → Slot c)).trans (finCongr (card_workspace c (2 * s)))
  (Equiv.prodCongr (Equiv.refl Bool) eqW).trans ((Fintype.equivFin _).trans
    (finCongr (by rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin])))
/-- Helper applying one workspace step of a protocol given input visibility `inpVis` and queried bit. -/
def simProtoWorkStep {c n s : ℕ} (hc : 2 ≤ c) (inpVis : Fin (2 * n) → VisSlot c)
    (act : Action (2 * n) (2 * s)) (k : Fin n) (bit : Bool) (done : Bool)
    (w : Fin (2 * s) → Slot c) : Bool × (Fin (2 * s) → Slot c) :=
  let nextDone : Bool := !(decide (k.val + 1 = n))
  if done then (nextDone, w)
  else match act with
    | .move _ (.inl i) (.inr j) =>
      if i.val / 2 = k.val then
        let orig : Slot c := faceDownSlot ⟨(if i.val % 2 = 0 then bitSuit bit else bitSuit (!bit)).val, by omega⟩
        (nextDone, match w j with
          | some _ => w | none => fun j' => if j' = j then reconstructInpSlot (inpVis i) orig else w j')
      else (false, w)
    | .move _ (.inr j) (.inl i) =>
      (nextDone, match inpVis i with | .empty => fun j' => if j' = j then none else w j' | _ => w)
    | .move _ (.inr j₁) (.inr j₂) =>
      (nextDone, (TableState.moveSlot (⟨fun _ => none, w⟩ : TableState c 0 (2 * s)) (.inr j₁) (.inr j₂)).work)
    | .move _ (.inl _) (.inl _) => (nextDone, w)
    | .turn _ (.inr j) => (nextDone, (TableState.turnAt (⟨fun _ => none, w⟩ : TableState c 0 (2 * s)) (.inr j)).work)
    | .turn _ (.inl _) => (nextDone, w)
    | .shuffle _ spec =>
      (nextDone, (TableState.permWork (⟨fun _ => none, w⟩ : TableState c 0 (2 * s))
        (spec.perms.head spec.nonempty)).work)
/-- **Theorem 7 Construction:** Translates any read-only, schedule-oblivious (`[DK21-E2]`),
workspace-output `c`-suit card protocol on `n ≥ 1` (`[DK21-E3]`) bits into a `LayeredBP` of width
`2 * (2 * c + 1) ^ (2 * s)` and length `proto.steps * n`. -/
noncomputable def protocolToLayeredBP {c n s : ℕ} (hc : 2 ≤ c) (hn : 1 ≤ n)
    (proto : ObliviousProtocol c (2 * n) (2 * s)) (sched : Fin proto.steps → Fin (2 * n) → VisSlot c) :
    LayeredBP n (2 * (2 * c + 1) ^ (2 * s)) :=
  let eqPair := workPairEquiv c s
  let edge (bit : Bool) (idx : Fin (proto.steps * n)) (u : Fin (2 * (2 * c + 1) ^ (2 * s))) :=
    let t : Fin proto.steps := ⟨idx.val / n, Nat.div_lt_of_lt_mul (Nat.mul_comm proto.steps n ▸ idx.isLt)⟩
    let k : Fin n := ⟨idx.val % n, Nat.mod_lt _ hn⟩; let (d, w) := eqPair.symm u
    eqPair (simProtoWorkStep hc (sched t) (proto.action t ⟨sched t, fun j => (w j).vis⟩) k bit d w)
  { len := proto.steps * n, var := fun idx => ⟨idx.val % n, Nat.mod_lt _ hn⟩
    edge0 := edge false, edge1 := edge true, start := eqPair (false, proto.initDeck)
    accept := fun u => proto.outputOf ⟨fun _ => none, (eqPair.symm u).2⟩ }
private def actThr {inSlots w : ℕ} : Action inSlots w → ℕ | .move _ (.inl i) (.inr _) => i.val / 2 | _ => 0
private theorem actThr_lt {n w : ℕ} (hn : 1 ≤ n) (a : Action (2 * n) w) : actThr a < n := by
  cases a with
  | move _ src dst =>
    rcases src with i | _ <;> rcases dst with _ | _ <;> first | exact hn | (have := i.isLt; dsimp [actThr]; omega)
  | turn _ _ => exact hn | shuffle _ _ => exact hn
private theorem actThr_eq_zero {n w : ℕ} (a : Action (2 * n) w)
    (hnr : ∀ p i j, a ≠ .move p (.inl i) (.inr j)) : actThr a = 0 := by
  cases a with
  | move p src dst => rcases src with i | _ <;> rcases dst with _ | j <;> first | rfl | exact absurd rfl (hnr p i j)
  | turn _ _ => rfl | shuffle _ _ => rfl
/-- **Theorem 7 (Exact Evaluation Equivalence):** Simulates every read-only, schedule-oblivious
(`[DK21-E2]`), workspace-output protocol on `n ≥ 1` (`[DK21-E3]`) inputs. -/
theorem theorem7_protocolToLayeredBP_eval {c n s : ℕ} (hc : 2 ≤ c) (hn : 1 ≤ n)
    (proto : ObliviousProtocol c (2 * n) (2 * s)) (f : (Fin n → Bool) → Bool)
    (hcomp : Computes proto (encodeInput2CardC hc) f) (hro : IsReadOnly proto (encodeInput2CardC hc))
    (hwo : WorkOutputOnly proto) (sched : Fin proto.steps → Fin (2 * n) → VisSlot c)
    (hsched : ∀ x (t : Fin proto.steps) st,
      ReachableAt proto.toSubProto ⟨encodeInput2CardC hc x, proto.initDeck⟩ t.val st → st.vis.inpVis = sched t)
    (x : Fin n → Bool) : (protocolToLayeredBP hc hn proto sched).eval x = f x := by
  let B := protocolToLayeredBP hc hn proto sched; let eqPair := workPairEquiv c s
  have hstep_sim : ∀ (t : ℕ) (ht : t ≤ proto.steps), ∃ st : TableState c (2 * n) (2 * s),
      ReachableAt proto.toSubProto ⟨encodeInput2CardC hc x, proto.initDeck⟩ t st ∧
      B.evalRange 0 (t * n) (by simp only [Nat.zero_add, B, protocolToLayeredBP]; exact Nat.mul_le_mul_right n ht)
        B.start x = eqPair (false, st.work) := by
    intro t; induction t with
    | zero => intro _; exact ⟨⟨encodeInput2CardC hc x, proto.initDeck⟩, .zero,
        by simp [LayeredBP.evalRange, B, protocolToLayeredBP, eqPair]⟩
    | succ t ih =>
      intro ht; obtain ⟨st, hr, hev⟩ := ih (by omega); have hlt : t < proto.steps := by omega
      have hvis_eq : st.vis = ⟨sched ⟨t, hlt⟩, fun j => (st.work j).vis⟩ :=
        VisState.ext (hsched x ⟨t, hlt⟩ st hr) rfl
      let act := proto.action ⟨t, hlt⟩ st.vis; let st' := detStep act st
      have hactStep : ActionStep act st st' := by
        dsimp only [st', detStep]; cases act with
        | move p a d => exact .move p a d st | turn p pos => exact .turn p pos st
        | shuffle p spec => exact .shuffle p spec _ (List.head_mem spec.nonempty) st
      refine ⟨st', ReachableAt.step hlt hr hactStep, ?_⟩
      have hBn : B.len = proto.steps * n := rfl
      have hc0 : ∀ k₁ k₂ (hk₁ : 0 + k₁ ≤ B.len) (hk₂ : 0 + k₂ ≤ B.len), k₁ = k₂ →
          B.evalRange 0 k₁ hk₁ B.start x = B.evalRange 0 k₂ hk₂ B.start x := fun _ _ _ _ e => by subst e; rfl
      rw [hc0 ((t + 1) * n) (t * n + n) _ (by rw [hBn]; nlinarith) (by ring),
          B.evalRange_add 0 (t * n) n (by rw [hBn]; nlinarith) B.start x, hev]
      have hnonRead : (∀ p i j, act ≠ .move p (.inl i) (.inr j)) → ∀ k bit,
          simProtoWorkStep hc (sched ⟨t, hlt⟩) act k bit false st.work =
            (!(decide (k.val + 1 = n)), st'.work) := fun hnr k bit => by
        cases hA : act with
        | move p src dst =>
          rcases src with i | j₁ <;> rcases dst with i₂ | j₂
          · simp only [simProtoWorkStep, Bool.false_eq_true, ↓reduceIte, st', detStep, hA, TableState.moveSlot,
              TableState.set]; congr 1; by_cases h12 : (Sum.inl i : Pos (2 * n) (2 * s)) = Sum.inl i₂
            · simp [h12]
            · simp only [h12, ↓reduceIte]; cases st.get (.inl i₂) <;> rfl
          · exact absurd hA (hnr p i j₂)
          · have hsc : (st.inp i₂).vis = sched ⟨t, hlt⟩ i₂ := congrFun (hsched x ⟨t, hlt⟩ st hr) i₂
            have hne_ji : (Sum.inr j₁ : Pos (2 * n) (2 * s)) ≠ Sum.inl i₂ := fun h => by cases h
            simp only [simProtoWorkStep, Bool.false_eq_true, ← hsc, st', detStep, hA, TableState.moveSlot,
              TableState.get, TableState.set, hne_ji, ↓reduceIte]
            congr 1; cases st.inp i₂ with | none => rfl | some cd => rcases cd with ⟨_, fu⟩; cases fu <;> rfl
          · simp only [simProtoWorkStep, Bool.false_eq_true, ↓reduceIte, st', detStep, hA,
              TableState.moveSlot, TableState.get, TableState.set]
            congr 1; by_cases h12 : j₁ = j₂; · subst h12; simp
            have hne_b : (Sum.inr j₁ : Pos (2 * n) (2 * s)) ≠ Sum.inr j₂ := fun h => h12 (Sum.inr.inj h)
            have hne_0 : (Sum.inr j₁ : Pos 0 (2 * s)) ≠ Sum.inr j₂ := fun h => h12 (Sum.inr.inj h)
            simp only [hne_b, hne_0, ↓reduceIte]; cases st.work j₂ <;> rfl
        | turn _ pos => rcases pos with _ | _ <;>
            simp [simProtoWorkStep, st', detStep, hA, TableState.turnAt, TableState.get, TableState.set]
        | shuffle _ _ => simp [simProtoWorkStep, st', detStep, hA, TableState.permWork]
      have hthr_lt : actThr act < n := actThr_lt hn act
      have hsub : ∀ (m : ℕ) (hm : m ≤ n), B.evalRange (t * n) m (by rw [hBn]; nlinarith)
          (eqPair (false, st.work)) x = eqPair (if actThr act < m then (decide (m < n), st'.work)
          else (false, st.work)) := by
        intro m; induction m with | zero => intro _; simp [LayeredBP.evalRange] | succ m ihm =>
          intro hm; rw [B.evalRange_add (t * n) m 1 (by rw [hBn]; nlinarith) _ x, ihm (by omega)]
          have hdiv : (t * n + m) / n = t := by
            rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hmod : (t * n + m) % n = m := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hstep1 : ∀ (d : Bool) (w : Fin (2 * s) → Slot c),
              B.evalRange (t * n + m) 1 (by rw [hBn]; nlinarith) (eqPair (d, w)) x =
              eqPair (simProtoWorkStep hc (sched ⟨t, hlt⟩)
                (proto.action ⟨t, hlt⟩ ⟨sched ⟨t, hlt⟩, fun j => (w j).vis⟩)
                ⟨m, by omega⟩ (x ⟨m, by omega⟩) d w) := fun d w => by
            simp only [LayeredBP.evalRange, B, protocolToLayeredBP, eqPair, hdiv, hmod, Equiv.symm_apply_apply]
            cases x ⟨m, by omega⟩ <;> rfl
          have hbd : (!(decide (m + 1 = n))) = decide (m + 1 < n) := by
            by_cases hlt' : m + 1 < n <;> simp [hlt', show (m + 1 = n) ↔ ¬(m + 1 < n) by omega]
          by_cases hmv : ∃ p i j, act = .move p (.inl i) (.inr j)
          · rcases hmv with ⟨p, i, j, hA⟩; rw [show actThr act = i.val / 2 by rw [hA]; rfl]
            by_cases hilt : i.val / 2 < m
            · simp only [hilt, show i.val / 2 < m + 1 by omega, show m < n by omega, ↓reduceIte, decide_true]
              rw [hstep1]; simp only [simProtoWorkStep, ↓reduceIte, hbd]
            by_cases hieq : i.val / 2 = m
            · simp only [hilt, show i.val / 2 < m + 1 by omega, ↓reduceIte]; rw [hstep1, ← hvis_eq]
              change eqPair (simProtoWorkStep hc (sched ⟨t, hlt⟩) act ⟨m, by omega⟩ (x ⟨m, by omega⟩) false st.work) = _
              rw [hA]; simp only [simProtoWorkStep, Bool.false_eq_true, ↓reduceIte, hieq, hbd]; congr 2
              have hrec := reconstructInpSlot_eq hro hr i; rw [congrFun (hsched x ⟨t, hlt⟩ st hr) i] at hrec
              have horig : encodeInput2CardC hc x i = faceDownSlot ⟨(if i.val % 2 = 0 then bitSuit (x ⟨m, by omega⟩)
                  else bitSuit (!(x ⟨m, by omega⟩))).val, by omega⟩ := by
                simp [encodeInput2CardC, encodeInput2Card, faceDownSlot,
                  show (⟨i.val / 2, by omega⟩ : Fin n) = ⟨m, by omega⟩ from Fin.ext hieq]
              rw [horig] at hrec
              have hne_ij : (Sum.inl i : Pos (2 * n) (2 * s)) ≠ Sum.inr j := fun h => by cases h
              simp only [st', detStep, hA, TableState.moveSlot, TableState.get, TableState.set, hne_ij, ↓reduceIte]
              cases st.work j with | some _ => rfl | none => funext j'; simp [hrec]
            · simp only [hilt, show ¬(i.val / 2 < m + 1) by omega, ↓reduceIte]; rw [hstep1, ← hvis_eq]
              change eqPair (simProtoWorkStep hc (sched ⟨t, hlt⟩) act ⟨m, by omega⟩ (x ⟨m, by omega⟩) false st.work) = _
              rw [hA]; simp only [simProtoWorkStep, Bool.false_eq_true, ↓reduceIte, hieq]
          · have hnr : ∀ p i j, act ≠ .move p (.inl i) (.inr j) := fun p i j he => hmv ⟨p, i, j, he⟩
            rw [actThr_eq_zero act hnr]
            by_cases hm0 : 0 < m
            · simp only [hm0, show m < n by omega, Nat.zero_lt_succ, ↓reduceIte, decide_true]
              rw [hstep1]; simp only [simProtoWorkStep, ↓reduceIte, hbd]
            · simp only [hm0, Nat.zero_lt_succ, ↓reduceIte]; rw [hstep1, ← hvis_eq]
              have hm_eq : m = 0 := by omega
              subst hm_eq
              change eqPair (simProtoWorkStep hc (sched ⟨t, hlt⟩) act ⟨0, hn⟩ (x ⟨0, hn⟩) false st.work) = _
              rw [hnonRead hnr ⟨0, hn⟩ (x ⟨0, hn⟩), hbd]
      simp only [Nat.zero_add]; rw [hsub n (Nat.le_refl n)]; simp [hthr_lt]
  obtain ⟨stFin, hrFin, hevFin⟩ := hstep_sim proto.steps (Nat.le_refl _)
  change B.accept (B.evalRange 0 (proto.steps * n) _ B.start x) = f x
  rw [hevFin]; dsimp only [B, protocolToLayeredBP, eqPair]; rw [Equiv.symm_apply_apply]
  exact (hwo ⟨fun _ => none, stFin.work⟩ stFin rfl).trans (hcomp x stFin hrFin)
/-- **Theorem 7 (`SP ⊆ PB`):** Constant-auxiliary-card read-only schedule-oblivious protocols lie in `PB`. -/
theorem theorem7_sp_subset_pb {L : BoolLang} (hSP : InCardSPConst L) : InPB L := by
  obtain ⟨s, c, hc, proto, hlen, hcomp, _, hro, hsched, hwo⟩ := hSP
  have hpos : 0 < 2 * (2 * c + 1) ^ (2 * s) := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  refine ⟨2 * (2 * c + 1) ^ (2 * s), hpos, fun n =>
    if hn : 1 ≤ n then protocolToLayeredBP hc hn (proto n) (Classical.choose (hsched n))
    else ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      ⟨0, hpos⟩, fun _ => L n (fun i => False.elim (hn (Nat.succ_le_of_lt i.pos)))⟩, ?_, fun n x => ?_⟩
  · refine polyBounded_mono (polyBounded_mul hlen polyBounded_id) fun n => ?_
    by_cases hn : 1 ≤ n <;> simp [hn, protocolToLayeredBP]
  · by_cases hn : 1 ≤ n
    · simp only [hn, ↓reduceDIte]
      exact theorem7_protocolToLayeredBP_eval hc hn (proto n) (L n) (hcomp n) (hro n) (hwo n) _
        (Classical.choose_spec (hsched n)) x
    · have hn0 : n = 0 := by omega
      subst hn0; simp only [Nat.not_le.mpr (by decide : 0 < 1), ↓reduceDIte, LayeredBP.eval, LayeredBP.evalRange]
      congr 1; funext i; exact Fin.elim0 i
/-- **Negative Control (`[DK21-E2]`):** A 4-step strictly read-only protocol moving input slot `1`
conditionally on the turned value of slot `0` satisfies `IsReadOnly` yet violates `InputScheduleOblivious`. -/
theorem dk21_e2_non_schedule_oblivious_counterexample :
    ∃ proto : ObliviousProtocol 2 2 2,
      IsReadOnly proto (encodeInput2Card (m := 1)) ∧ ¬ InputScheduleOblivious proto (encodeInput2Card (m := 1)) := by
  let proto : ObliviousProtocol 2 2 2 :=
    { steps := 4
      action := fun t vis => match t with
        | ⟨0, _⟩ => .move .alice (.inl 0) (.inr 0) | ⟨1, _⟩ => .turn .alice (.inr 0)
        | ⟨2, _⟩ => if vis.workVis 0 = .faceUp heartSuit then .move .alice (.inl 1) (.inr 1)
                    else .move .alice (.inr 1) (.inr 1)
        | ⟨3, _⟩ => .move .alice (.inr 1) (.inr 1)
      initDeck := fun _ => none, outputOf := fun _ => false }
  have hdet : IsDetSubProto proto.toSubProto := fun k _ _ _ h => by
    fin_cases k <;> dsimp [proto] at h <;> first | cases h | split_ifs at h
  refine ⟨proto, fun x t st hr i card hcard => ?_, fun ⟨sched, hsched⟩ => ?_⟩
  · have ht : t ≤ 4 := reachableAt_le_steps hr
    rw [reachableAt_detExecFrom proto.toSubProto hdet ht hr] at hcard
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4) with rfl | rfl | rfl | rfl | rfl <;>
      rcases Bool.eq_false_or_eq_true (x 0) with hx | hx <;> fin_cases i <;>
        simp [detExecFrom, detStep, proto, TableState.moveSlot, TableState.turnAt, TableState.set, TableState.get,
          encodeInput2Card, hx, turnSlotVal, faceDownSlot, bitSuit, heartSuit, clubSuit, Fin.eq_zero] at hcard ⊢ <;>
        cases hcard <;> rfl
  · have hreach3 : ∀ x : Fin 1 → Bool, ReachableAt proto.toSubProto ⟨encodeInput2Card x, proto.initDeck⟩ 3
          (detExecFrom proto.toSubProto 3 (by decide) ⟨encodeInput2Card x, proto.initDeck⟩) := fun x =>
      ReachableAt.step (by decide) (ReachableAt.step (by decide) (ReachableAt.step (by decide) ReachableAt.zero
        (.move .alice (.inl 0) (.inr 0) _)) (.turn .alice (.inr 0) _)) (by
          dsimp only [detExecFrom, detStep, proto]; split_ifs <;> exact .move .alice _ _ _)
    have heq := congrFun ((hsched (fun _ => false) ⟨3, by decide⟩ _ (hreach3 (fun _ => false))).trans
      (hsched (fun _ => true) ⟨3, by decide⟩ _ (hreach3 (fun _ => true))).symm) 1
    simp [detExecFrom, detStep, proto, TableState.vis, TableState.moveSlot, TableState.turnAt, TableState.set,
      TableState.get, encodeInput2Card, turnSlotVal, faceDownSlot, bitSuit, Slot.vis, heartSuit, clubSuit] at heq
/-- **Negative Control (`[DK21-E3]`):** When `n = 0`, `Fin 0` is empty so no input variable `x₁`
exists to label shuffle edges without the `n ≥ 1` guard. -/
theorem dk21_e3_n_zero_empty_vars : IsEmpty (Fin 0) := inferInstance
/-- **Theorem 2 (`SP = NC¹`):** Constant-auxiliary-card read-only oblivious protocols compute
precisely `NC¹`, and `15` auxiliary cards already suffice for every language in `NC¹`. -/
theorem theorem2_sp_eq_nc1 (L : BoolLang) :
    (InCardSPConst L ↔ InNC1 L) ∧ (InCardSP (fun _ => 15) L ↔ InNC1 L) :=
  ⟨⟨fun h => barrington_pb_subset_nc1 (theorem7_sp_subset_pb h),
    fun h => ⟨15, theorem6_pbp5_subset_sp (barrington_nc1_subset_5pbp h)⟩⟩,
   ⟨fun h => barrington_pb_subset_nc1 (theorem7_sp_subset_pb ⟨15, h⟩),
    fun h => theorem6_pbp5_subset_sp (barrington_nc1_subset_5pbp h)⟩⟩
/-- Pure-`ℕ` ceiling-log upper bound `2 ^ Nat.clog 2 m ≤ 2 * m` for `m ≥ 2`. -/
theorem two_pow_clog2_le (m : ℕ) (hm : 2 ≤ m) : 2 ^ Nat.clog 2 m ≤ 2 * m := by
  cases h : Nat.clog 2 m with
  | zero => have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (by rw [h]); omega
  | succ r =>
    have hnot : ¬ (m ≤ 2 ^ r) := fun hle => by have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hle; omega
    rw [pow_succ']; omega
/-- Every polynomially bounded `f` satisfies `Nat.clog 2 (f n + 2) ≤ a * Nat.clog 2 (n + 2) + b`. -/
theorem clog2_polyBounded_le (f : ℕ → ℕ) (hf : PolyBounded f) :
    ∃ a b : ℕ, ∀ n, Nat.clog 2 (f n + 2) ≤ a * Nat.clog 2 (n + 2) + b := by
  obtain ⟨c, k, hck⟩ := hf; refine ⟨k, Nat.clog 2 (c + 2), fun n => ?_⟩
  have h1 : f n + 2 ≤ (c + 2) * (n + 2) ^ k := le_trans (Nat.add_le_add_right (hck n) 2) (by
    have := Nat.one_le_pow k (n + 2) (by omega)
    have := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega : n + 1 ≤ n + 2) k); nlinarith)
  have h2 : (n + 2) ^ k ≤ 2 ^ (k * Nat.clog 2 (n + 2)) := by
    rw [Nat.mul_comm, pow_mul]; exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) (n + 2)) k
  exact (Nat.clog_le_iff_le_pow (by decide)).mpr (by
    rw [pow_add]; exact le_trans h1 (by rw [Nat.mul_comm]; exact Nat.mul_le_mul h2 (Nat.le_pow_clog (by decide) _)))
/-- Any constant base raised to `O(Nat.clog 2 (n + 2))` is `PolyBounded` (`0`-`Real`). -/
theorem polyBounded_const_pow_clog2 (c a b : ℕ) : PolyBounded (fun n => c ^ (a * Nat.clog 2 (n + 2) + b)) := by
  let k := Nat.clog 2 (c + 1); refine ⟨c ^ b * 4 ^ (k * a), k * a, fun n => ?_⟩
  have hpow : c ^ (a * Nat.clog 2 (n + 2)) ≤ (4 * (n + 1)) ^ (k * a) := calc
    c ^ (a * Nat.clog 2 (n + 2)) ≤ (2 ^ k) ^ (a * Nat.clog 2 (n + 2)) :=
      Nat.pow_le_pow_left (le_trans (Nat.le_succ c) (Nat.le_pow_clog (by decide) (c + 1))) _
    _ = (2 ^ Nat.clog 2 (n + 2)) ^ (k * a) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ (4 * (n + 1)) ^ (k * a) := Nat.pow_le_pow_left (le_trans (two_pow_clog2_le (n + 2) (by omega)) (by omega)) _
  calc c ^ (a * Nat.clog 2 (n + 2) + b) = c ^ b * c ^ (a * Nat.clog 2 (n + 2)) := by rw [pow_add, Nat.mul_comm]
    _ ≤ c ^ b * (4 * (n + 1)) ^ (k * a) := Nat.mul_le_mul_left _ hpow
    _ = c ^ b * 4 ^ (k * a) * (n + 1) ^ (k * a) := by rw [mul_pow]; ring
/-- `n ↦ Nat.clog 2 (n + 2)` is polynomially bounded (`Nat.clog 2 (n + 2) ≤ n + 2`). -/
theorem polyBounded_clog2_add : PolyBounded (fun n => Nat.clog 2 (n + 2)) := by
  have hle : ∀ m : ℕ, m ≤ 2 ^ m := fun m => by
    induction m with | zero => decide | succ m ih => rw [pow_succ']; have := Nat.one_le_pow m 2 (by decide); omega
  exact ⟨2, 1, fun n => by
    have h := (Nat.clog_le_iff_le_pow (by decide)).mpr (hle (n + 2)); dsimp; rw [Nat.pow_one]; omega⟩

/-! ## Section 2: `SEL` Gadget and Composable Oblivious Register Engine (`CardOp`, `CardProg`) -/
/-- Read-write analogue of `StageOK`: final determinism, exact `ℚ` trace security, and schedule obliviousness. -/
structure RWStageOK {c inSlots workSlots : ℕ} {α : Type} (P : SubProto c inSlots workSlots)
    (inSt outSt : α → TableState c inSlots workSlots) : Prop where
  -- Final determinism, trace equivalence, and input-schedule obliviousness.
  final_eq : ∀ a st, ReachableAt P (inSt a) P.steps st → st = outSt a
  trace_equiv : ∀ a a', FinDist.Equiv ((runSubProto P (inSt a)).map Prod.snd)
    ((runSubProto P (inSt a')).map Prod.snd)
  sched : ∃ sc : Fin P.steps → Fin inSlots → VisSlot c,
    ∀ a (t : Fin P.steps) st, ReachableAt P (inSt a) t.val st → st.vis.inpVis = sc t
/-- Any `StageOK` subprotocol satisfies `RWStageOK`. -/
theorem stageOK_toRW {c inSlots w : ℕ} {α : Type} {P : SubProto c inSlots w}
    {enc : α → Fin inSlots → Slot c} {inSt outSt : α → TableState c inSlots w}
    (h : StageOK P enc inSt outSt) : RWStageOK P inSt outSt := ⟨h.final_eq, h.trace_equiv, h.sched⟩
private theorem stageOK_congr_out {c i w : ℕ} {α : Type} {P : SubProto c i w} {enc : α → Fin i → Slot c}
    {s₀ s₁ : α → TableState c i w} (s₁' : α → TableState c i w) (h : StageOK P enc s₀ s₁)
    (h₁ : ∀ a, s₁ a = s₁' a) : StageOK P enc s₀ s₁' :=
  ⟨fun a st hr => (h.final_eq a st hr).trans (h₁ a), h.trace_equiv, h.read_only, h.sched⟩
/-- Sequential composition preserves `RWStageOK`. -/
theorem rwStageOK_seq {c inSlots w : ℕ} {α : Type} {P₁ P₂ : SubProto c inSlots w}
    {s₀ s₁ s₂ : α → TableState c inSlots w}
    (h₁ : RWStageOK P₁ s₀ s₁) (h₂ : RWStageOK P₂ s₁ s₂) : RWStageOK (P₁.seq P₂) s₀ s₂ := by
  refine ⟨fun a st hr => ?_, fun a a' => ?_, ?_⟩
  · obtain ⟨m, hm1, hm2⟩ := (reachableAt_seq_suffix P₁ P₂ (s₀ a) (Nat.le_refl _)).mp hr
    exact h₂.final_eq a st (h₁.final_eq a m hm1 ▸ hm2)
  · exact subProto_seq_trace_equiv P₁ P₂ (fun s => ∃ b, s = s₁ b) (s₀ a) (s₀ a')
      (fun p hp => ⟨a, h₁.final_eq a p.1.1
        (mem_runSubProto_reachable P₁ _ P₁.steps (Nat.le_refl _) _ (by simpa using ReachableAt.zero) p hp)⟩)
      (fun p hp => ⟨a', h₁.final_eq a' p.1.1
        (mem_runSubProto_reachable P₁ _ P₁.steps (Nat.le_refl _) _ (by simpa using ReachableAt.zero) p hp)⟩)
      (h₁.trace_equiv a a') ((runSubProto P₂ (s₁ a)).map Prod.snd) (fun _ ⟨b, hb⟩ => hb ▸ h₂.trace_equiv b a)
  · obtain ⟨sc₁, hsc₁⟩ := h₁.sched; obtain ⟨sc₂, hsc₂⟩ := h₂.sched
    refine ⟨fun t => if h : t.val < P₁.steps then sc₁ ⟨t.val, h⟩
        else sc₂ ⟨t.val - P₁.steps, by have := t.isLt; dsimp [SubProto.seq] at this; omega⟩, fun a t st hr => ?_⟩
    by_cases ht : t.val < P₁.steps
    · simp only [ht, ↓reduceDIte]; exact hsc₁ a ⟨t.val, ht⟩ st ((reachableAt_seq_prefix P₁ P₂ (s₀ a) (by omega)).mp hr)
    · simp only [ht, ↓reduceDIte]; rw [show t.val = P₁.steps + (t.val - P₁.steps) by omega] at hr
      have hlt := t.isLt; dsimp [SubProto.seq] at hlt
      obtain ⟨m, hm1, hm2⟩ := (reachableAt_seq_suffix P₁ P₂ (s₀ a) (by omega)).mp hr
      exact hsc₂ a ⟨t.val - P₁.steps, by omega⟩ st (h₁.final_eq a m hm1 ▸ hm2)
/-- Single deterministic step satisfies `RWStageOK`. -/
theorem rwStageOK_detSingle {c inSlots w : ℕ} {α : Type} [Inhabited α]
    (act : Action inSlots w) (hdet : ∀ p spec, act = .shuffle p spec → spec.perms.length = 1)
    (inSt outSt : α → TableState c inSlots w) (hstep : ∀ a, detStep act (inSt a) = outSt a)
    (hvisOut : ∀ a a', (outSt a).vis = (outSt a').vis)
    (hvisInp : ∀ a a', (inSt a).vis.inpVis = (inSt a').vis.inpVis) :
    RWStageOK (SubProto.single act) inSt outSt := by
  have hD : IsDetSubProto (SubProto.single (c := c) act) := fun _ _ p spec h => hdet p spec h
  refine ⟨fun a st hr => by rw [reachableAt_detExecFrom _ hD (Nat.le_refl _) hr]; exact hstep a,
    fun a a' => runSubProto_det_trace_equiv _ hD (by simp only [detTraceFrom, SubProto.single, hstep, hvisOut a a']),
    ⟨fun _ => (inSt default).vis.inpVis, fun a t st hr => by
      have ht0 : t.val = 0 := by have := t.isLt; dsimp [SubProto.single] at this; omega
      rw [ht0] at hr; cases hr; exact hvisInp a default⟩⟩
@[simp] private theorem seq_steps {c i w : ℕ} (P₁ P₂ : SubProto c i w) : (P₁.seq P₂).steps = P₁.steps + P₂.steps := rfl
@[simp] private theorem single_steps {c i w : ℕ} (a : Action i w) : (SubProto.single (c := c) a).steps = 1 := rfl
@[simp] private theorem lift_steps {c i wL wB : ℕ} (emb : Fin wL ↪ Fin wB) (P : SubProto c 0 wL) :
    (liftSubProto emb P : SubProto c i wB).steps = P.steps := rfl
/-- Oblivious 8-step constant-reset subprotocol setting a 2-card bit to `b`. -/
def const2SubProto (b : Bool) : SubProto 2 0 2 :=
  discard2SubProto.seq ((SubProto.single (.turn .alice (.inr 0))).seq
    ((SubProto.single (.turn .alice (.inr 1))).seq
      (if b then SubProto.single (.shuffle .alice (detPermSpec 1)) else not2SubProto)))
@[simp] private theorem const2SubProto_steps (b : Bool) : (const2SubProto b).steps = 8 := by cases b <;> rfl
private theorem stageOK0_of {w : ℕ} {α : Type} {P : SubProto 2 0 w} {s₀ s₁ : α → TableState 2 0 w}
    (hf : ∀ a st, ReachableAt P (s₀ a) P.steps st → st = s₁ a)
    (ht : ∀ a b, ((runSubProto P (s₀ a)).map Prod.snd).Equiv ((runSubProto P (s₀ b)).map Prod.snd)) :
    StageOK P (fun _ => Fin.elim0) s₀ s₁ :=
  ⟨hf, ht, fun _ _ _ _ i => Fin.elim0 i, ⟨fun _ => Fin.elim0, fun _ _ _ _ => funext fun i => Fin.elim0 i⟩⟩
private theorem perm0_stageOK {w : ℕ} {α : Type} [Inhabited α] (π : Equiv.Perm (Fin w))
    (s₀ s₁ : α → TableState 2 0 w) (hs : ∀ a, (s₀ a).permWork π = s₁ a) (hv : ∀ a b, (s₁ a).vis = (s₁ b).vis) :
    StageOK (.single (.shuffle .alice (detPermSpec π))) (fun _ => Fin.elim0) s₀ s₁ :=
  stageOK_detSingle (.shuffle .alice (detPermSpec π)) (fun _ _ h => by cases h; rfl) s₀ s₁ hs hv
    (fun _ _ => funext fun i => Fin.elim0 i) (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i)
private theorem turn0_stageOK {w : ℕ} {α : Type} [Inhabited α] (j : Fin w) (s₀ s₁ : α → TableState 2 0 w)
    (hs : ∀ a, (s₀ a).turnAt (.inr j) = s₁ a) (hv : ∀ a b, (s₁ a).vis = (s₁ b).vis) :
    StageOK (.single (.turn .alice (.inr j))) (fun _ => Fin.elim0) s₀ s₁ :=
  stageOK_detSingle (.turn .alice (.inr j)) (fun _ _ h => nomatch h) s₀ s₁ hs hv
    (fun _ _ => funext fun i => Fin.elim0 i) (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i)
/-- `not2SubProto` satisfies `StageOK`. -/
theorem not2_stageOK : StageOK not2SubProto (fun _ => Fin.elim0) bit2Init (fun b => bit2Init (!b)) :=
  stageOK0_of not2SubProto_correct fun a b => by
    cases a <;> cases b <;> first | exact .refl _ | exact not2SubProto_secure | exact not2SubProto_secure.symm
/-- `discard2SubProto` satisfies `StageOK`. -/
theorem discard2_stageOK : StageOK discard2SubProto (fun _ => Fin.elim0) bit2Init (fun _ => discard2Final) :=
  stageOK0_of discard2SubProto_correct fun a b => by
    cases a <;> cases b <;> first | exact .refl _ | exact discard2SubProto_secure | exact discard2SubProto_secure.symm
/-- `const2SubProto b` satisfies `StageOK`. -/
theorem const2_stageOK (b : Bool) : StageOK (const2SubProto b) (fun _ => Fin.elim0) bit2Init (fun _ => bit2Init b) := by
  let S1 : Bool → TableState 2 0 2 := fun _ => discard2Final
  let S2 : Bool → TableState 2 0 2 := fun _ => discard2Final.turnAt (.inr 0)
  let S3 : Bool → TableState 2 0 2 := fun _ => bit2Init true
  have stg4 : StageOK (if b then SubProto.single (.shuffle .alice (detPermSpec 1)) else not2SubProto)
      (fun _ => Fin.elim0) S3 (fun _ => bit2Init b) := by
    cases b
    · exact stageOK0_of (fun _ st hr => not2SubProto_correct true st hr) (fun _ _ => .refl _)
    · exact perm0_stageOK 1 S3 (fun _ => bit2Init true) (fun _ => TableState.permWork_one _) (fun _ _ => rfl)
  exact stageOK_seq discard2_stageOK (stageOK_seq (turn0_stageOK 0 S1 S2 (fun _ => rfl) (fun _ _ => rfl))
    (stageOK_seq (turn0_stageOK 1 S2 S3 (fun _ => TableState.ext rfl (funext fun j => by fin_cases j <;> rfl))
      (fun _ _ => rfl)) stg4))
/-- Prefix embedding `Fin w ↪ Fin M` for `w ≤ M`. -/
def finCastEmb (w M : ℕ) (hw : w ≤ M) : Fin w ↪ Fin M := ⟨Fin.castLE hw, Fin.castLE_injective hw⟩
/-- Contiguous 2-slot embedding `[off, off + 1] ↪ Fin w`. -/
def emb2 (w off : ℕ) (h : off + 1 < w) : Fin 2 ↪ Fin w :=
  ⟨fun k => ⟨off + k.val, by omega⟩, fun _ _ e => Fin.ext (by have := congrArg Fin.val e; dsimp at this; omega)⟩
private def not_emb2 {w off : ℕ} {ho : off + 1 < w} {α : Sort _} (j : Fin w) (h1 : off ≤ j.val)
    (h2 : j.val ≤ off + 1) (hj : ∀ k : Fin 2, emb2 w off ho k ≠ j) : α :=
  False.elim (hj ⟨j.val - off, by omega⟩ (Fin.ext (show off + (j.val - off) = j.val by omega)))
private def not_finCast {w M : ℕ} {hw : w ≤ M} {α : Sort _} (j : Fin M) (h : j.val < w)
    (hj : ∀ k : Fin w, finCastEmb w M hw k ≠ j) : α := False.elim (hj ⟨j.val, h⟩ (Fin.ext rfl))
private def mkPerm (m : ℕ) (f g : ℕ → ℕ) (hf : ∀ j : Fin m, f j.val < m) (hg : ∀ j : Fin m, g j.val < m)
    (hl : ∀ j : Fin m, g (f j.val) = j.val) (hr : ∀ j : Fin m, f (g j.val) = j.val) : Equiv.Perm (Fin m) :=
  ⟨fun j => ⟨f j.val, hf j⟩, fun j => ⟨g j.val, hg j⟩, fun j => Fin.ext (hl j), fun j => Fin.ext (hr j)⟩
/-- Pointwise extensionality criterion for `patchState`. -/
theorem eq_patchState_split {c inSlots wL wB : ℕ} (emb : Fin wL ↪ Fin wB)
    (base target : TableState c inSlots wB) (loc : TableState c 0 wL) (hinp : target.inp = base.inp)
    (hEmb : ∀ k : Fin wL, target.work (emb k) = loc.work k)
    (hOut : ∀ j : Fin wB, (∀ k : Fin wL, emb k ≠ j) → target.work j = base.work j) :
    patchState emb base loc = target := by
  refine TableState.ext hinp.symm (funext fun j => ?_)
  by_cases hmem : ∃ k : Fin wL, j = emb k
  · rcases hmem with ⟨k, rfl⟩; rw [patchState_work_emb, hEmb k]
  · rw [patchState_work_of_not_range _ _ _ j fun k e => hmem ⟨k, e.symm⟩, hOut j fun k e => hmem ⟨k, e.symm⟩]
/-- Pullback of a workspace-only `StageOK` along a state map `g`. -/
theorem stageOK0_comap {w : ℕ} {α β : Type} {P : SubProto 2 0 w} {s₀ s₁ : β → TableState 2 0 w}
    (h : StageOK P (fun _ => Fin.elim0) s₀ s₁) (g : α → β) :
    StageOK P (fun _ => Fin.elim0) (fun a => s₀ (g a)) (fun a => s₁ (g a)) :=
  stageOK0_of (fun a loc hr => h.final_eq (g a) loc hr) (fun p q => h.trace_equiv (g p) (g q))
/-- `copy8SubProto` satisfies `StageOK`. -/
theorem copy8_stageOK : StageOK copy8SubProto (fun _ => Fin.elim0) copy8Init copy8Final :=
  stageOK0_of theorem3_copy8_correct fun a b => by
    cases a <;> cases b <;> first | exact .refl _ | exact theorem3_copy8_secure | exact theorem3_copy8_secure.symm
/-- 3-step deterministic reset of face-up `(♣, ♡)` to face-down `bit2Init true`. -/
def resetTC2SubProto : SubProto 2 0 2 :=
  (SubProto.single (.turn .alice (.inr 0))).seq ((SubProto.single (.turn .alice (.inr 1))).seq not2SubProto)
private theorem resetTC2SubProto_steps : resetTC2SubProto.steps = 3 := rfl
/-- Face-up `(♣, ♡)` local state produced by `condSwapFinal`. -/
def chPairInit : TableState 2 0 2 :=
  ⟨Fin.elim0, fun | ⟨0, _⟩ => faceUpSlot clubSuit | ⟨1, _⟩ => faceUpSlot heartSuit⟩
/-- `resetTC2SubProto` satisfies `StageOK`. -/
theorem resetTC2_stageOK : StageOK (α := Unit) resetTC2SubProto (fun _ => Fin.elim0)
    (fun _ => chPairInit) (fun _ => bit2Init true) :=
  stageOK_seq (turn0_stageOK 0 (fun _ : Unit => chPairInit) (fun _ => chPairInit.turnAt (.inr 0))
      (fun _ => rfl) (fun _ _ => rfl))
    (stageOK_seq (turn0_stageOK 1 (fun _ : Unit => chPairInit.turnAt (.inr 0)) (fun _ => bit2Init false)
        (fun _ => TableState.ext rfl (funext fun j => by fin_cases j <;> rfl)) (fun _ _ => rfl))
      (stageOK0_comap not2_stageOK (fun _ : Unit => false)))
/-- 21-step oblivious subprotocol copying 2-card bit `0..1` into `6..7` on an 8-slot workspace. -/
def copy0to1SubProto : SubProto 2 0 8 :=
  (liftSubProto (emb2 8 6 (by decide)) discard2SubProto).seq
    (copy8SubProto.seq (SubProto.single (.shuffle .alice
      (detPermSpec (Equiv.swap (⟨0, by decide⟩ : Fin 8) ⟨4, by decide⟩ *
        Equiv.swap (⟨1, by decide⟩ : Fin 8) ⟨5, by decide⟩)))))
/-- Step count of `copy0to1SubProto` is `21`. -/
theorem copy0to1_steps : copy0to1SubProto.steps = 21 := rfl
/-- Canonical 8-slot state for `copy0to1SubProto`. -/
def copy0to1State (a b : Bool) : TableState 2 0 8 :=
  ⟨Fin.elim0, fun j => match j.val with
    | 0 => faceDownSlot (bitSuit a) | 1 => faceDownSlot (bitSuit (!a))
    | 2 => faceUpSlot heartSuit | 3 => faceUpSlot clubSuit
    | 4 => faceUpSlot heartSuit | 5 => faceUpSlot clubSuit
    | 6 => faceDownSlot (bitSuit b) | _ => faceDownSlot (bitSuit (!b))⟩
private theorem vis_fin_eq {w : ℕ} (s₁ s₂ : TableState 2 0 w) (h : ∀ j, (s₁.work j).vis = (s₂.work j).vis) :
    s₁.vis = s₂.vis := VisState.ext (funext fun i => Fin.elim0 i) (funext h)
/-- `copy0to1SubProto` satisfies `StageOK`. -/
theorem copy0to1_stageOK :
    StageOK copy0to1SubProto (fun _ => Fin.elim0) (fun p : Bool × Bool => copy0to1State p.1 p.2)
      (fun p => copy0to1State p.1 p.1) := by
  let S0 (p : Bool × Bool) := copy0to1State p.1 p.2
  have st1 := stageOK_lift (emb2 8 6 (by decide)) discard2SubProto (enc := fun _ => Fin.elim0) S0
    (fun p => bit2Init p.2) (fun _ => discard2Final) (stageOK0_comap discard2_stageOK Prod.snd).final_eq
    (stageOK0_comap discard2_stageOK Prod.snd).trace_equiv
    (fun _ _ => vis_fin_eq _ _ fun j => by fin_cases j <;> rfl) (fun _ i => Fin.elim0 i)
  rw [show (fun p => patchState (emb2 8 6 (by decide)) (S0 p) (bit2Init p.2)) = S0 from funext fun p =>
        eq_patchState_split _ _ _ _ rfl (fun k => by fin_cases k <;> rfl) (fun _ _ => rfl),
      show (fun p => patchState (emb2 8 6 (by decide)) (S0 p) discard2Final) = (fun p => copy8Init p.1) from
        funext fun p => eq_patchState_split _ _ _ _ rfl (fun k => by fin_cases k <;> rfl)
          (fun j hj => by fin_cases j <;> (first | rfl | exact not_emb2 _ (by decide) (by decide) hj))] at st1
  have st2 := stageOK0_comap copy8_stageOK (fun p : Bool × Bool => p.1)
  have st3 := perm0_stageOK (Equiv.swap (⟨0, by decide⟩ : Fin 8) ⟨4, by decide⟩ *
      Equiv.swap (⟨1, by decide⟩ : Fin 8) ⟨5, by decide⟩)
    (fun p : Bool × Bool => copy8Final p.1) (fun p => copy0to1State p.1 p.1)
    (fun p => TableState.ext rfl (funext fun j => by cases p.1 <;> fin_cases j <;> decide))
    (fun _ _ => vis_fin_eq _ _ fun j => by fin_cases j <;> rfl)
  exact stageOK_seq st1 (stageOK_seq st2 st3)
/-- Canonical 16-slot scratch arena holding 4 register-bit slots `(t0..t3)`, markers, and 2-slot buffer. -/
def stdArena (t0 t1 t2 t3 : Bool) (ob : Option Bool) : Fin 16 → Slot 2 := fun j => match j.val with
  | 0 => faceDownSlot (bitSuit t0) | 1 => faceDownSlot (bitSuit (!t0))
  | 2 => faceUpSlot heartSuit | 3 => faceUpSlot clubSuit
  | 4 => faceUpSlot heartSuit | 5 => faceUpSlot clubSuit
  | 6 => faceDownSlot (bitSuit t1) | 7 => faceDownSlot (bitSuit (!t1))
  | 8 => faceDownSlot (bitSuit t2) | 9 => faceDownSlot (bitSuit (!t2))
  | 10 => faceDownSlot (bitSuit t3) | 11 => faceDownSlot (bitSuit (!t3))
  | 12 => faceUpSlot clubSuit | 13 => faceUpSlot clubSuit
  | 14 => match ob with | none => none | some b => faceDownSlot (bitSuit b)
  | _ => match ob with | none => none | some b => faceDownSlot (bitSuit (!b))
/-- Slots `0..13` of `stdArena` do not depend on the 2-slot buffer `ob`. -/
theorem stdArena_lt14 (a0 a1 a2 a3 : Bool) (o1 o2 : Option Bool) (j : Fin 16) (hj : j.val < 14) :
    stdArena a0 a1 a2 a3 o1 j = stdArena a0 a1 a2 a3 o2 j := by
  fin_cases j <;> first | rfl | simp at hj
private def selPackF : ℕ → ℕ
  | 0 => 12 | 1 => 10 | 2 => 6 | 3 => 7 | 4 => 13 | 5 => 11 | 6 => 8 | 7 => 9
  | 8 => 2 | 9 => 3 | 10 => 1 | 11 => 5 | 12 => 0 | 13 => 4 | i => i
private def selPackG : ℕ → ℕ
  | 12 => 0 | 10 => 1 | 6 => 2 | 7 => 3 | 13 => 4 | 11 => 5 | 8 => 6 | 9 => 7
  | 2 => 8 | 3 => 9 | 1 => 10 | 5 => 11 | 0 => 12 | 4 => 13 | i => i
private def selPack16Perm : Equiv.Perm (Fin 16) :=
  mkPerm 16 selPackG selPackF (fun j => by fin_cases j <;> decide) (fun j => by fin_cases j <;> decide)
    (fun j => by fin_cases j <;> decide) (fun j => by fin_cases j <;> decide)
/-- 18-step oblivious `SEL` subprotocol computing `selBool t3 t2 t1` in arena slot `t1` and resetting `t2, t3`. -/
def selArena16SubProto : SubProto 2 0 16 :=
  (SubProto.single (.shuffle .alice (detPermSpec selPack16Perm))).seq
    ((liftSubProto (finCastEmb 8 16 (by decide)) (condSwapSubProto 2)).seq
      ((SubProto.single (.shuffle .alice (detPermSpec selPack16Perm⁻¹))).seq
        ((liftSubProto (emb2 16 10 (by decide)) resetTC2SubProto).seq
          (liftSubProto (emb2 16 8 (by decide)) (const2SubProto true)))))
/-- Step count of `selArena16SubProto` is `18`. -/
theorem selArena16_steps : selArena16SubProto.steps = 18 := rfl
/-- `selArena16SubProto` satisfies `StageOK`. -/
theorem selArena16_stageOK :
    StageOK selArena16SubProto (fun _ => Fin.elim0)
      (fun q : Bool × Bool × Bool × Bool => ⟨Fin.elim0, stdArena q.1 q.2.1 q.2.2.1 q.2.2.2 none⟩)
      (fun q => ⟨Fin.elim0, stdArena q.1 (selBool q.2.2.2 q.2.2.1 q.2.1) true true none⟩) := by
  let Q := Bool × Bool × Bool × Bool
  let S0 (q : Q) : TableState 2 0 16 := ⟨Fin.elim0, stdArena q.1 q.2.1 q.2.2.1 q.2.2.2 none⟩
  let αF (q : Q) : Fin 2 → Fin 2 := fun k => if k.val = 0 then bitSuit q.2.1 else bitSuit (!q.2.1)
  let βF (q : Q) : Fin 2 → Fin 2 := fun k => if k.val = 0 then bitSuit q.2.2.1 else bitSuit (!q.2.2.1)
  let csIn (q : Q) := condSwapInit 2 q.2.2.2 (αF q) (βF q)
  let csOut (q : Q) := condSwapFinal 2 q.2.2.2 (αF q) (βF q)
  let S1 (q : Q) := (S0 q).permWork selPack16Perm
  let S2 (q : Q) := patchState (finCastEmb 8 16 (by decide)) (S1 q) (csOut q)
  let S3 (q : Q) : TableState 2 0 16 := ⟨Fin.elim0, fun j => match j.val with
    | 10 => faceUpSlot clubSuit | 11 => faceUpSlot heartSuit
    | _ => stdArena q.1 (selBool q.2.2.2 q.2.2.1 q.2.1) (if q.2.2.2 then q.2.1 else q.2.2.1) true none j⟩
  let S4 (q : Q) : TableState 2 0 16 :=
    ⟨Fin.elim0, stdArena q.1 (selBool q.2.2.2 q.2.2.1 q.2.1) (if q.2.2.2 then q.2.1 else q.2.2.1) true none⟩
  let S5 (q : Q) : TableState 2 0 16 :=
    ⟨Fin.elim0, stdArena q.1 (selBool q.2.2.2 q.2.2.1 q.2.1) true true none⟩
  have hvisS1 : ∀ p q, (S1 p).vis = (S1 q).vis := fun _ _ => vis_fin_eq _ _ fun j => by
    dsimp [S1, S0, TableState.permWork, selPack16Perm, mkPerm]
    fin_cases j <;> simp [selPackF, stdArena, faceDownSlot, Slot.vis]
  have h1 := perm0_stageOK selPack16Perm S0 S1 (fun _ => rfl) hvisS1
  have h2 := stageOK_lift (finCastEmb 8 16 (by decide)) (condSwapSubProto 2) (enc := fun _ => Fin.elim0) S1 csIn csOut
    (fun q loc hr => theorem4_condSwap_correct 2 (by decide) q.2.2.2 (αF q) (βF q) loc hr)
    (fun p q => theorem4_condSwap_secure 2 (by decide) p.2.2.2 q.2.2.2 (αF p) (βF p) (αF q) (βF q))
    hvisS1 (fun _ i => Fin.elim0 i)
  rw [show (fun q => patchState (finCastEmb 8 16 (by decide)) (S1 q) (csIn q)) = S1 from funext fun q =>
    eq_patchState_split _ _ _ _ rfl (fun k => by fin_cases k <;> simp [S1, S0, TableState.permWork, selPack16Perm,
      mkPerm, selPackF, csIn, condSwapInit, stdArena, αF, βF, finCastEmb]) (fun _ _ => rfl)] at h2
  have hPatch : ∀ (st : TableState 2 0 16) (loc : TableState 2 0 8) (m : Fin 16),
      (patchState (finCastEmb 8 16 (by decide)) st loc).work m =
        if h : m.val < 8 then loc.work ⟨m.val, h⟩ else st.work m := fun st loc m => by
    by_cases h : m.val < 8
    · simp only [h, ↓reduceDIte]
      exact (congrArg (patchState (finCastEmb 8 16 (by decide)) st loc).work (Fin.ext rfl)).trans
        (patchState_work_emb (finCastEmb 8 16 (by decide)) st loc ⟨m.val, h⟩)
    · simp only [h, ↓reduceDIte]; exact patchState_work_of_not_range _ _ _ m fun k hk => h (by
        have := congrArg Fin.val hk; dsimp [finCastEmb] at this; rw [← this]; exact k.isLt)
  have h3 := perm0_stageOK selPack16Perm⁻¹ S2 S3 (fun q => TableState.ext rfl (funext fun j => by
    dsimp [TableState.permWork, S2]
    change (patchState (finCastEmb 8 16 (by decide)) (S1 q) (csOut q)).work (selPack16Perm j) = _
    rw [hPatch]; rcases q with ⟨b0, b1, b2, b3⟩; cases b3 <;> fin_cases j <;> rfl))
    (fun _ _ => vis_fin_eq _ _ fun j => by fin_cases j <;> rfl)
  have h4 := stageOK_lift (emb2 16 10 (by decide)) resetTC2SubProto (enc := fun _ => Fin.elim0) S3
    (fun _ => chPairInit) (fun _ => bit2Init true) (fun _ loc hr => resetTC2_stageOK.final_eq () loc hr)
    (fun _ _ => .refl _) (fun _ _ => vis_fin_eq _ _ fun j => by fin_cases j <;> rfl) (fun _ i => Fin.elim0 i)
  rw [show (fun q => patchState (emb2 16 10 (by decide)) (S3 q) chPairInit) = S3 from funext fun q =>
    eq_patchState_split _ _ _ _ rfl (fun k => by fin_cases k <;> rfl) (fun _ _ => rfl),
    show (fun q => patchState (emb2 16 10 (by decide)) (S3 q) (bit2Init true)) = S4 from funext fun q =>
    eq_patchState_split _ _ _ _ rfl (fun k => by fin_cases k <;> rfl)
      (fun j hj => by fin_cases j <;> (first | rfl | exact not_emb2 _ (by decide) (by decide) hj))] at h4
  let t2F (q : Q) := if q.2.2.2 then q.2.1 else q.2.2.1
  have h5 := stageOK_lift (emb2 16 8 (by decide)) (const2SubProto true) (enc := fun _ => Fin.elim0) S4
    (fun q => bit2Init (t2F q)) (fun _ => bit2Init true) (stageOK0_comap (const2_stageOK true) t2F).final_eq
    (stageOK0_comap (const2_stageOK true) t2F).trace_equiv (fun _ _ => vis_fin_eq _ _ fun j => by fin_cases j <;> rfl)
    (fun _ i => Fin.elim0 i)
  rw [show (fun q => patchState (emb2 16 8 (by decide)) (S4 q) (bit2Init (t2F q))) = S4 from funext fun q =>
    eq_patchState_split _ _ _ _ rfl (fun k => by fin_cases k <;> rfl) (fun _ _ => rfl),
    show (fun q => patchState (emb2 16 8 (by decide)) (S4 q) (bit2Init true)) = S5 from funext fun q =>
    eq_patchState_split _ _ _ _ rfl (fun k => by fin_cases k <;> rfl)
      (fun j hj => by fin_cases j <;> (first | rfl | exact not_emb2 _ (by decide) (by decide) hj))] at h5
  exact stageOK_seq h1 (stageOK_seq h2 (stageOK_seq h3 (stageOK_seq h4 h5)))
/-- Workspace layout on `2 * R + 16` slots: fixed 16-slot scratch arena (`0..15`) followed by `R`
register pairs (`16 .. 16 + 2 * R - 1`). -/
def bankWorkState {R : ℕ} (arena : Fin 16 → Slot 2) (regs : Fin R → Bool) : Fin (2 * R + 16) → Slot 2 := fun j =>
  if hj : j.val < 16 then arena ⟨j.val, hj⟩
  else let r : Fin R := ⟨(j.val - 16) / 2, by have := j.isLt; omega⟩
    faceDownSlot (bitSuit (if (j.val - 16) % 2 = 0 then regs r else !(regs r)))
/-- Canonical boundary register-bank state on `2 * R + 16` slots (`t0..t3 = true`, empty buffer). -/
def regWorkState {R : ℕ} (regs : Fin R → Bool) : Fin (2 * R + 16) → Slot 2 :=
  bankWorkState (stdArena true true true true none) regs
/-- Visible state equality for `bankWorkState` on arbitrary `inSlots`. -/
theorem bankWorkState_vis {inSlots R : ℕ} {i₁ i₂ : Fin inSlots → Slot 2} (hi : ∀ k, (i₁ k).vis = (i₂ k).vis)
    {a₁ a₂ : Fin 16 → Slot 2} (ha : ∀ j, (a₁ j).vis = (a₂ j).vis) (r₁ r₂ : Fin R → Bool) :
    (⟨i₁, bankWorkState a₁ r₁⟩ : TableState 2 inSlots (2 * R + 16)).vis =
    (⟨i₂, bankWorkState a₂ r₂⟩ : TableState 2 inSlots (2 * R + 16)).vis :=
  VisState.ext (funext hi) (funext fun j => by
    dsimp [TableState.vis, bankWorkState]; by_cases hj : j.val < 16
    · simp only [hj, ↓reduceDIte]; exact ha ⟨j.val, hj⟩
    · simp [hj, faceDownSlot, Slot.vis])
/-- Visible state equality of `stdArena` whenever buffer occupancy matches. -/
theorem stdArena_vis (a0 a1 a2 a3 b0 b1 b2 b3 : Bool) (ob₁ ob₂ : Option Bool)
    (hob : ob₁.isSome = ob₂.isSome) (j : Fin 16) :
    (stdArena a0 a1 a2 a3 ob₁ j).vis = (stdArena b0 b1 b2 b3 ob₂ j).vis := by
  fin_cases j <;> first | rfl | (cases ob₁ <;> cases ob₂ <;> simp_all [stdArena, Slot.vis, faceDownSlot])
private theorem encode2_vis {n : ℕ} (x₁ x₂ : Fin n → Bool) (k : Fin (2 * n)) :
    (encodeInput2Card x₁ k).vis = (encodeInput2Card x₂ k).vis := rfl
/-- Visible state equality of `regWorkState` under 2-card input encodings. -/
theorem regWorkState_vis {n R : ℕ} (x₁ x₂ : Fin n → Bool) (r₁ r₂ : Fin R → Bool) :
    (⟨encodeInput2Card x₁, regWorkState r₁⟩ : TableState 2 (2 * n) (2 * R + 16)).vis =
    (⟨encodeInput2Card x₂, regWorkState r₂⟩ : TableState 2 (2 * n) (2 * R + 16)).vis :=
  bankWorkState_vis (encode2_vis x₁ x₂) (fun _ => rfl) r₁ r₂
private theorem table_bank_congr {inSlots R : ℕ} {i₁ i₂ : Fin inSlots → Slot 2}
    {t0 t0' t1 t1' t2 t2' t3 t3' : Bool} {ob ob' : Option Bool} {r₁ r₂ : Fin R → Bool}
    (hi : i₁ = i₂) (h0 : t0 = t0') (h1 : t1 = t1') (h2 : t2 = t2') (h3 : t3 = t3') (hb : ob = ob')
    (hr : ∀ u, r₁ u = r₂ u) :
    (⟨i₁, bankWorkState (stdArena t0 t1 t2 t3 ob) r₁⟩ : TableState 2 inSlots (2 * R + 16)) =
      ⟨i₂, bankWorkState (stdArena t0' t1' t2' t3' ob') r₂⟩ := by
  subst hi h0 h1 h2 h3 hb; congr 1; exact congrArg (bankWorkState _) (funext hr)
private theorem disjointSwap2_inv_apply {α : Type} [DecidableEq α] (a b c d x : α)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (Equiv.swap a b * Equiv.swap c d)⁻¹ x =
      if x = a then b else if x = b then a else if x = c then d else if x = d then c else x := by
  simp only [mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply]
  by_cases h1 : x = a
  · subst h1; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbc hbd]; simp
  by_cases h2 : x = b
  · subst h2; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac had]; simp [h1]
  by_cases h3 : x = c
  · subst h3; rw [Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_left]; simp [h1, h2]
  by_cases h4 : x = d
  · subst h4; rw [Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm, Equiv.swap_apply_right]; simp [h1, h2, h3]
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]; simp [h1, h2, h3, h4]
/-- Swaps adjacent slot pairs `(2p, 2p+1)` and `(2q, 2q+1)` inside the 16-slot arena. -/
def arenaSwapPerm (p q : ℕ) (hp : 2 * p + 1 < 16) (hq : 2 * q + 1 < 16) : Equiv.Perm (Fin 16) :=
  Equiv.swap ⟨2 * p, by omega⟩ ⟨2 * q, by omega⟩ * Equiv.swap ⟨2 * p + 1, by omega⟩ ⟨2 * q + 1, by omega⟩
/-- Explicit evaluation of `(arenaSwapPerm p q)⁻¹` for `p ≠ q`. -/
theorem arenaSwapPerm_inv_apply (p q : ℕ) (hp : 2 * p + 1 < 16) (hq : 2 * q + 1 < 16) (hpq : p ≠ q)
    (j : Fin 16) : (arenaSwapPerm p q hp hq)⁻¹ j =
      if j.val = 2 * p then ⟨2 * q, by omega⟩ else if j.val = 2 * q then ⟨2 * p, by omega⟩
      else if j.val = 2 * p + 1 then ⟨2 * q + 1, by omega⟩
      else if j.val = 2 * q + 1 then ⟨2 * p + 1, by omega⟩ else j := by
  rw [arenaSwapPerm, disjointSwap2_inv_apply _ _ _ _ j
    (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
    (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
    (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))]
  simp only [Fin.ext_iff]
/-- Swaps arena slot `0..1` with register pair `r` in a `2 * R + 16`-slot workspace. -/
def swapReg0Perm (R : ℕ) (r : Fin R) : Equiv.Perm (Fin (2 * R + 16)) :=
  Equiv.swap ⟨0, by omega⟩ ⟨16 + 2 * r.val, by have := r.isLt; omega⟩ *
    Equiv.swap ⟨1, by omega⟩ ⟨16 + 2 * r.val + 1, by have := r.isLt; omega⟩
/-- Lifts a local `w`-slot (`w ≤ 16`) arena subprotocol into `SubProto 2 inSlots (2 * R + 16)`. -/
def arenaStep {inSlots R w : ℕ} (hw : w ≤ 16) (P : SubProto 2 0 w) : SubProto 2 inSlots (2 * R + 16) :=
  liftSubProto (finCastEmb w (2 * R + 16) (by omega)) P
/-- Executes deterministic arena permutation `π` inside `SubProto 2 inSlots (2 * R + 16)`. -/
def arenaSwapStep {inSlots R : ℕ} (π : Equiv.Perm (Fin 16)) : SubProto 2 inSlots (2 * R + 16) :=
  arenaStep (le_refl 16) (SubProto.single (.shuffle .alice (detPermSpec π)))
/-- Executes `swapReg0Perm R r` inside `SubProto 2 inSlots (2 * R + 16)`. -/
def reg0SwapStep {inSlots R : ℕ} (r : Fin R) : SubProto 2 inSlots (2 * R + 16) :=
  SubProto.single (.shuffle .alice (detPermSpec (swapReg0Perm R r)))
/-- Copies register `r` into arena slot `t1` (`6..7`), preserving `t0 = true` and all registers. -/
def copyRegTo1 {inSlots R : ℕ} (r : Fin R) : SubProto 2 inSlots (2 * R + 16) :=
  (reg0SwapStep r).seq ((arenaStep (by decide : 8 ≤ 16) copy0to1SubProto).seq (reg0SwapStep r))
private def loadInpBuf2 {n R : ℕ} (i : ℕ) (hi : i < n) : SubProto 2 (2 * n) (2 * R + 16) :=
  (SubProto.single (.move .alice (.inl ⟨2 * i, by omega⟩) (.inr ⟨14, by omega⟩))).seq
    (SubProto.single (.move .alice (.inl ⟨2 * i + 1, by omega⟩) (.inr ⟨15, by omega⟩)))
private def storeInpBuf2 {n R : ℕ} (i : ℕ) (hi : i < n) : SubProto 2 (2 * n) (2 * R + 16) :=
  (SubProto.single (.move .alice (.inr ⟨14, by omega⟩) (.inl ⟨2 * i, by omega⟩))).seq
    (SubProto.single (.move .alice (.inr ⟨15, by omega⟩) (.inl ⟨2 * i + 1, by omega⟩)))
/-- Lifts a local arena `StageOK` proof to `bankWorkState` on arbitrary `inSlots`. -/
theorem arenaLift_stageOK {inSlots R w : ℕ} {α : Type} [Inhabited α] (hw : w ≤ 16) (P : SubProto 2 0 w)
    (enc inpF : α → Fin inSlots → Slot 2) (aIn aOut : α → Fin 16 → Slot 2) (rF : α → Fin R → Bool)
    (locIn locOut : α → TableState 2 0 w) (hP : StageOK P (fun _ => Fin.elim0) locIn locOut)
    (hIn : ∀ a, patchState (finCastEmb w 16 hw) ⟨Fin.elim0, aIn a⟩ (locIn a) = ⟨Fin.elim0, aIn a⟩)
    (hOut : ∀ a, patchState (finCastEmb w 16 hw) ⟨Fin.elim0, aIn a⟩ (locOut a) = ⟨Fin.elim0, aOut a⟩)
    (hvisInp : ∀ p q k, (inpF p k).vis = (inpF q k).vis) (hvisA : ∀ p q j, (aIn p j).vis = (aIn q j).vis)
    (hro : ∀ a i cd, inpF a i = some cd → enc a i = some cd) :
    StageOK (arenaStep hw P) enc (fun a => ⟨inpF a, bankWorkState (aIn a) (rF a)⟩)
      (fun a => ⟨inpF a, bankWorkState (aOut a) (rF a)⟩) := by
  have h := @stageOK_lift 2 inSlots w (2 * R + 16) α _ (finCastEmb w (2 * R + 16) (by omega)) P enc
    (fun a => ⟨inpF a, bankWorkState (aIn a) (rF a)⟩) locIn locOut hP.final_eq hP.trace_equiv
    (fun p q => bankWorkState_vis (hvisInp p q) (hvisA p q) (rF p) (rF q)) hro
  have hLift : ∀ a (loc : TableState 2 0 w) (aT : Fin 16 → Slot 2),
      patchState (finCastEmb w 16 hw) ⟨Fin.elim0, aIn a⟩ loc = ⟨Fin.elim0, aT⟩ →
      patchState (finCastEmb w (2 * R + 16) (by omega)) ⟨inpF a, bankWorkState (aIn a) (rF a)⟩ loc =
        ⟨inpF a, bankWorkState aT (rF a)⟩ := fun a loc aT hEq => TableState.ext rfl (funext fun j => by
    by_cases hwj : j.val < w
    · have hk1 : finCastEmb w (2 * R + 16) (by omega) ⟨j.val, hwj⟩ = j := Fin.ext rfl
      have hk2 : finCastEmb w 16 hw ⟨j.val, hwj⟩ = ⟨j.val, by omega⟩ := Fin.ext rfl
      conv_lhs => rw [← hk1, patchState_work_emb]
      have hwE := congrFun (congrArg TableState.work hEq) ⟨j.val, by omega⟩
      rw [← hk2, patchState_work_emb] at hwE
      simp only [bankWorkState, show j.val < 16 by omega, ↓reduceDIte]; exact hwE
    · have hnr : ∀ M (hM : w ≤ M) (m : Fin M), m.val = j.val → ∀ k : Fin w, finCastEmb w M hM k ≠ m :=
        fun _ _ _ hm k hk => hwj (by have := congrArg Fin.val hk; dsimp [finCastEmb] at this; omega)
      rw [patchState_work_of_not_range _ _ _ j (hnr _ _ j rfl)]
      by_cases h16 : j.val < 16
      · have hwE := congrFun (congrArg TableState.work hEq) ⟨j.val, h16⟩
        rw [patchState_work_of_not_range _ _ _ ⟨j.val, h16⟩ (hnr _ _ _ rfl)] at hwE
        simp only [bankWorkState, h16, ↓reduceDIte]; exact hwE
      · simp only [bankWorkState, h16, ↓reduceDIte])
  rw [show (fun a => patchState _ ⟨inpF a, bankWorkState (aIn a) (rF a)⟩ (locIn a)) = _ from
        funext fun a => hLift a (locIn a) (aIn a) (hIn a),
      show (fun a => patchState _ ⟨inpF a, bankWorkState (aIn a) (rF a)⟩ (locOut a)) = _ from
        funext fun a => hLift a (locOut a) (aOut a) (hOut a)] at h
  exact h
/-- `StageOK` wrapper for `arenaSwapStep (arenaSwapPerm p q)` on `stdArena`. -/
theorem arenaSwap_std {inSlots R : ℕ} {α : Type} [Inhabited α] (p q : ℕ) (hp : 2 * p + 1 < 16)
    (hq : 2 * q + 1 < 16) (enc inpF : α → Fin inSlots → Slot 2)
    (a0 a1 a2 a3 b0 b1 b2 b3 : α → Bool) (oa ob : α → Option Bool) (rF : α → Fin R → Bool)
    (hAct : ∀ a (j : Fin 16), stdArena (a0 a) (a1 a) (a2 a) (a3 a) (oa a) ((arenaSwapPerm p q hp hq)⁻¹ j) =
      stdArena (b0 a) (b1 a) (b2 a) (b3 a) (ob a) j)
    (hvisInp : ∀ x y k, (inpF x k).vis = (inpF y k).vis)
    (ho1 : ∀ x y, (oa x).isSome = (oa y).isSome) (ho2 : ∀ x y, (ob x).isSome = (ob y).isSome)
    (hro : ∀ a i cd, inpF a i = some cd → enc a i = some cd) :
    StageOK (arenaSwapStep (arenaSwapPerm p q hp hq)) enc
      (fun a => ⟨inpF a, bankWorkState (stdArena (a0 a) (a1 a) (a2 a) (a3 a) (oa a)) (rF a)⟩)
      (fun a => ⟨inpF a, bankWorkState (stdArena (b0 a) (b1 a) (b2 a) (b3 a) (ob a)) (rF a)⟩) :=
  arenaLift_stageOK (le_refl 16) (.single (.shuffle .alice (detPermSpec (arenaSwapPerm p q hp hq)))) enc inpF _ _ rF
    (fun a => ⟨Fin.elim0, stdArena (a0 a) (a1 a) (a2 a) (a3 a) (oa a)⟩)
    (fun a => ⟨Fin.elim0, stdArena (b0 a) (b1 a) (b2 a) (b3 a) (ob a)⟩)
    (perm0_stageOK _ _ _ (fun a => TableState.ext rfl (funext (hAct a)))
      (fun x y => vis_fin_eq _ _ (stdArena_vis _ _ _ _ _ _ _ _ _ _ (ho2 x y))))
    (fun _ => eq_patchState_split _ _ _ _ rfl (fun _ => rfl) (fun j hj => not_finCast j j.isLt hj))
    (fun _ => eq_patchState_split _ _ _ _ rfl (fun _ => rfl) (fun j hj => not_finCast j j.isLt hj))
    hvisInp (fun x y => stdArena_vis _ _ _ _ _ _ _ _ _ _ (ho1 x y)) hro
/-- `StageOK` wrapper for a 2-slot subprotocol acting on arena slot `t0`. -/
theorem arenaOp2_ok {inSlots R : ℕ} {α : Type} [Inhabited α] (P2 : SubProto 2 0 2)
    (enc inpF : α → Fin inSlots → Slot 2) (t0F t0Out t1F t2F t3F : α → Bool) (bufF : α → Option Bool)
    (rF : α → Fin R → Bool)
    (hP : StageOK P2 (fun _ => Fin.elim0) (fun a => bit2Init (t0F a)) (fun a => bit2Init (t0Out a)))
    (hvisInp : ∀ p q k, (inpF p k).vis = (inpF q k).vis) (hbuf : ∀ p q, (bufF p).isSome = (bufF q).isSome)
    (hro : ∀ a i cd, inpF a i = some cd → enc a i = some cd) :
    StageOK (arenaStep (by decide : 2 ≤ 16) P2) enc
      (fun a => ⟨inpF a, bankWorkState (stdArena (t0F a) (t1F a) (t2F a) (t3F a) (bufF a)) (rF a)⟩)
      (fun a => ⟨inpF a, bankWorkState (stdArena (t0Out a) (t1F a) (t2F a) (t3F a) (bufF a)) (rF a)⟩) :=
  arenaLift_stageOK (by decide : 2 ≤ 16) P2 enc inpF _ _ rF _ _ hP
    (fun _ => eq_patchState_split _ _ _ _ rfl (fun k => by fin_cases k <;> rfl) (fun _ _ => rfl))
    (fun _ => eq_patchState_split _ _ _ _ rfl (fun k => by fin_cases k <;> rfl)
      (fun j hj => by fin_cases j <;> (first | rfl | exact not_finCast _ (by decide) hj)))
    hvisInp (fun p q => stdArena_vis _ _ _ _ _ _ _ _ _ _ (hbuf p q)) hro
/-- `StageOK` proof for `reg0SwapStep r` on arbitrary `inSlots`. -/
theorem swapReg0_stageOK {inSlots R : ℕ} {α : Type} [Inhabited α] (r : Fin R)
    (enc inpF : α → Fin inSlots → Slot 2) (t0F t1F t2F t3F : α → Bool) (bufF : α → Option Bool)
    (rF : α → Fin R → Bool) (hvisInp : ∀ p q k, (inpF p k).vis = (inpF q k).vis)
    (hbuf : ∀ p q, (bufF p).isSome = (bufF q).isSome) (hro : ∀ a i cd, inpF a i = some cd → enc a i = some cd) :
    StageOK (reg0SwapStep r) enc
      (fun a => ⟨inpF a, bankWorkState (stdArena (t0F a) (t1F a) (t2F a) (t3F a) (bufF a)) (rF a)⟩)
      (fun a => ⟨inpF a, bankWorkState (stdArena (rF a r) (t1F a) (t2F a) (t3F a) (bufF a))
        (fun u => if u = r then t0F a else rF a u)⟩) := by
  let a0 : Fin (2 * R + 16) := ⟨0, by omega⟩; let a1 : Fin (2 * R + 16) := ⟨1, by omega⟩
  let r0 : Fin (2 * R + 16) := ⟨16 + 2 * r.val, by have := r.isLt; omega⟩
  let r1 : Fin (2 * R + 16) := ⟨16 + 2 * r.val + 1, by have := r.isLt; omega⟩
  refine stageOK_detSingle (.shuffle .alice (detPermSpec (swapReg0Perm R r))) (fun _ _ h => by cases h; rfl) _ _
    (fun a => TableState.ext rfl (funext fun j => ?_))
    (fun p q => bankWorkState_vis (hvisInp p q) (stdArena_vis _ _ _ _ _ _ _ _ _ _ (hbuf p q)) _ _)
    (fun p q => funext (hvisInp p q)) hro hro
  dsimp only [detStep, detPermSpec, TableState.permWork]; rw [List.head_cons]
  rw [swapReg0Perm, disjointSwap2_inv_apply a0 r0 a1 r1 j
    (Fin.ne_of_val_ne (by change 0 ≠ 16 + 2 * r.val; omega)) (Fin.ne_of_val_ne (by change 0 ≠ 1; omega))
    (Fin.ne_of_val_ne (by change 0 ≠ 16 + 2 * r.val + 1; omega))
    (Fin.ne_of_val_ne (by change 16 + 2 * r.val ≠ 1; omega))
    (Fin.ne_of_val_ne (by dsimp [r0, r1]; omega)) (Fin.ne_of_val_ne (by change 1 ≠ 16 + 2 * r.val + 1; omega))]
  by_cases hj0 : j = a0; · subst hj0; simp only [↓reduceIte]; simp [bankWorkState, a0, r0,
    show ¬(16 + 2 * r.val < 16) by omega, show (2 * r.val) / 2 = r.val by omega,
    show (2 * r.val) % 2 = 0 by omega, stdArena]
  by_cases hj1 : j = r0; · subst hj1; simp only [hj0, ↓reduceIte]; simp [bankWorkState, a0, r0,
    show ¬(16 + 2 * r.val < 16) by omega, show (2 * r.val) / 2 = r.val by omega,
    show (2 * r.val) % 2 = 0 by omega, stdArena]
  by_cases hj2 : j = a1; · subst hj2; simp only [hj0, hj1, ↓reduceIte]; simp [bankWorkState, a1, r1,
    show ¬(16 + 2 * r.val + 1 < 16) by omega, show (16 + 2 * r.val - 15) / 2 = r.val by omega,
    show (16 + 2 * r.val - 15) % 2 = 1 by omega, stdArena]
  by_cases hj3 : j = r1; · subst hj3; simp only [hj0, hj1, hj2, ↓reduceIte]; simp [bankWorkState, a1, r1,
    show ¬(16 + 2 * r.val + 1 < 16) by omega, show (16 + 2 * r.val - 15) / 2 = r.val by omega,
    show (16 + 2 * r.val - 15) % 2 = 1 by omega, stdArena]
  simp only [hj0, hj1, hj2, hj3, ↓reduceIte]
  by_cases hlt : j.val < 16
  · simp only [bankWorkState, hlt, ↓reduceDIte]
    have h2 : 2 ≤ j.val := by
      have : j.val ≠ 0 := fun e => hj0 (Fin.ext e); have : j.val ≠ 1 := fun e => hj2 (Fin.ext e); omega
    have hge2 : ∀ k : Fin 16, 2 ≤ k.val → stdArena (t0F a) (t1F a) (t2F a) (t3F a) (bufF a) k =
        stdArena (rF a r) (t1F a) (t2F a) (t3F a) (bufF a) k := fun k hk => by fin_cases k <;> first | rfl | simp at hk
    exact hge2 ⟨j.val, hlt⟩ h2
  · have hnr : (⟨(j.val - 16) / 2, by have := j.isLt; omega⟩ : Fin R) ≠ r := fun e => by
      have := congrArg Fin.val e; dsimp at this
      rcases (by omega : j.val = 16 + 2 * r.val ∨ j.val = 16 + 2 * r.val + 1) with hj | hj <;>
        [exact hj1 (Fin.ext hj); exact hj3 (Fin.ext hj)]
    simp [bankWorkState, hlt, hnr]
/-- Congruence wrapper for `swapReg0_stageOK`. -/
theorem swapReg0_congr_ok {inSlots R : ℕ} {α : Type} [Inhabited α] (r : Fin R)
    (enc inpF : α → Fin inSlots → Slot 2) (t0F t1F t2F t3F : α → Bool) (bufF : α → Option Bool)
    (rMid rOut : α → Fin R → Bool) (t0Out : α → Bool)
    (ht0 : ∀ a, rMid a r = t0Out a) (hr : ∀ a u, (if u = r then t0F a else rMid a u) = rOut a u)
    (hvisInp : ∀ p q k, (inpF p k).vis = (inpF q k).vis) (hbuf : ∀ p q, (bufF p).isSome = (bufF q).isSome)
    (hro : ∀ a i cd, inpF a i = some cd → enc a i = some cd) :
    StageOK (reg0SwapStep r) enc
      (fun a => ⟨inpF a, bankWorkState (stdArena (t0F a) (t1F a) (t2F a) (t3F a) (bufF a)) (rMid a)⟩)
      (fun a => ⟨inpF a, bankWorkState (stdArena (t0Out a) (t1F a) (t2F a) (t3F a) (bufF a)) (rOut a)⟩) :=
  stageOK_congr_out _ (swapReg0_stageOK r enc inpF t0F t1F t2F t3F bufF rMid hvisInp hbuf hro)
    fun a => table_bank_congr rfl (ht0 a) rfl rfl rfl rfl (hr a)
/-- Lifted `copy0to1SubProto` copying arena slot `t0` into `t1` on arbitrary `inSlots`. -/
theorem copy0to1Lift_ok {inSlots R : ℕ} {α : Type} [Inhabited α]
    (enc inpF : α → Fin inSlots → Slot 2) (t0F t1F t2F t3F : α → Bool) (bufF : α → Option Bool)
    (rF : α → Fin R → Bool) (hvisInp : ∀ p q k, (inpF p k).vis = (inpF q k).vis)
    (hbuf : ∀ p q, (bufF p).isSome = (bufF q).isSome) (hro : ∀ a i cd, inpF a i = some cd → enc a i = some cd) :
    StageOK (arenaStep (by decide : 8 ≤ 16) copy0to1SubProto) enc
      (fun a => ⟨inpF a, bankWorkState (stdArena (t0F a) (t1F a) (t2F a) (t3F a) (bufF a)) (rF a)⟩)
      (fun a => ⟨inpF a, bankWorkState (stdArena (t0F a) (t0F a) (t2F a) (t3F a) (bufF a)) (rF a)⟩) :=
  arenaLift_stageOK (by decide : 8 ≤ 16) copy0to1SubProto enc inpF _ _ rF
    (fun a => copy0to1State (t0F a) (t1F a)) (fun a => copy0to1State (t0F a) (t0F a))
    (stageOK0_comap copy0to1_stageOK fun a => (t0F a, t1F a))
    (fun _ => eq_patchState_split _ _ _ _ rfl (fun k => by fin_cases k <;> simp [finCastEmb, copy0to1State, stdArena])
      (fun _ _ => rfl))
    (fun _ => eq_patchState_split _ _ _ _ rfl (fun k => by fin_cases k <;> simp [finCastEmb, copy0to1State, stdArena])
      (fun j hj => by fin_cases j <;> (first | rfl | exact not_finCast _ (by decide) hj)))
    hvisInp (fun p q => stdArena_vis _ _ _ _ _ _ _ _ _ _ (hbuf p q)) hro
/-- `StageOK` proof for `copyRegTo1 r` on arbitrary `inSlots`. -/
theorem copyRegTo1_stageOK {inSlots R : ℕ} {α : Type} [Inhabited α] (r : Fin R)
    (enc inpF : α → Fin inSlots → Slot 2) (t1F t2F t3F : α → Bool) (rF : α → Fin R → Bool)
    (hvisInp : ∀ p q k, (inpF p k).vis = (inpF q k).vis) (hro : ∀ a i cd, inpF a i = some cd → enc a i = some cd) :
    StageOK (copyRegTo1 r) enc
      (fun a => ⟨inpF a, bankWorkState (stdArena true (t1F a) (t2F a) (t3F a) none) (rF a)⟩)
      (fun a => ⟨inpF a, bankWorkState (stdArena true (rF a r) (t2F a) (t3F a) none) (rF a)⟩) := by
  let rd (a : α) := fun u => if u = r then true else rF a u
  exact stageOK_seq (swapReg0_stageOK r enc inpF (fun _ => true) t1F t2F t3F (fun _ => none) rF hvisInp
      (fun _ _ => rfl) hro)
    (stageOK_seq (copy0to1Lift_ok enc inpF (fun a => rF a r) t1F t2F t3F (fun _ => none) rd hvisInp
        (fun _ _ => rfl) hro)
      (swapReg0_congr_ok r enc inpF (fun a => rF a r) (fun a => rF a r) t2F t3F (fun _ => none) rd rF
        (fun _ => true) (fun _ => by simp [rd]) (fun a u => by by_cases h : u = r <;> simp [rd, h])
        hvisInp (fun _ _ => rfl) hro))
private def bufInp {n : ℕ} (i : ℕ) (_ : i < n) (x : Fin n → Bool) : Fin (2 * n) → Slot 2 :=
  fun k => if k.val = 2 * i ∨ k.val = 2 * i + 1 then none else encodeInput2Card x k
private theorem bufInp_vis {n : ℕ} (i : ℕ) (hi : i < n) (x₁ x₂ : Fin n → Bool) (k : Fin (2 * n)) :
    (bufInp i hi x₁ k).vis = (bufInp i hi x₂ k).vis := by
  dsimp [bufInp]; split_ifs; exact rfl; exact encode2_vis x₁ x₂ k
private theorem loadInpBuf2_stageOK {n R : ℕ} (i : ℕ) (hi : i < n) :
    StageOK (loadInpBuf2 (R := R) i hi) (fun st : (Fin n → Bool) × (Fin R → Bool) => encodeInput2Card st.1)
      (fun st => ⟨encodeInput2Card st.1, regWorkState st.2⟩)
      (fun st => ⟨bufInp i hi st.1, bankWorkState (stdArena true true true true (some (st.1 ⟨i, hi⟩))) st.2⟩) := by
  let i0 : Fin (2 * n) := ⟨2 * i, by omega⟩; let i1 : Fin (2 * n) := ⟨2 * i + 1, by omega⟩
  let j0 : Fin (2 * R + 16) := ⟨14, by omega⟩; let j1 : Fin (2 * R + 16) := ⟨15, by omega⟩
  let S0 (st : (Fin n → Bool) × (Fin R → Bool)) : TableState 2 (2 * n) (2 * R + 16) :=
    ⟨encodeInput2Card st.1, regWorkState st.2⟩
  let S1 (st : (Fin n → Bool) × (Fin R → Bool)) := (S0 st).moveSlot (.inl i0) (.inr j0)
  let S2 (st : (Fin n → Bool) × (Fin R → Bool)) : TableState 2 (2 * n) (2 * R + 16) :=
    ⟨bufInp i hi st.1, bankWorkState (stdArena true true true true (some (st.1 ⟨i, hi⟩))) st.2⟩
  have hS1 : ∀ st, S1 st = ⟨fun k => if k = i0 then none else encodeInput2Card st.1 k,
      bankWorkState (fun j => if j.val = 14 then faceDownSlot (bitSuit (st.1 ⟨i, hi⟩))
        else stdArena true true true true none j) st.2⟩ := fun st =>
    (moveSlot_inp_to_work (S0 st) i0 j0 (by simp [S0, regWorkState, bankWorkState, stdArena, j0])).trans
      (TableState.ext rfl (funext fun j => by
        by_cases hj : j = j0
        · subst hj; simp [S0, i0, j0, encodeInput2Card, bankWorkState, show (2 * i) % 2 = 0 by omega]
        · by_cases h16 : j.val < 16 <;> simp [hj, S0, regWorkState, bankWorkState, h16,
            show j.val ≠ 14 from fun e => hj (Fin.ext e)]))
  have hS12 : ∀ st, (S1 st).moveSlot (.inl i1) (.inr j1) = S2 st := fun st => by
    have h := moveSlot_inp_to_work (S1 st) i1 j1 (by rw [hS1]; simp [bankWorkState, stdArena, j1])
    rw [hS1] at h ⊢; refine h.trans (TableState.ext (funext fun k => ?_) (funext fun j => ?_))
    · by_cases hk1 : k = i1; · subst hk1; simp [S2, bufInp, i1]
      by_cases hk0 : k = i0; · subst hk0; simp [S2, bufInp, i0]
      simp [S2, bufInp, hk1, hk0, show ¬(k.val = 2 * i ∨ k.val = 2 * i + 1) from fun e => by
        rcases e with h' | h' <;> [exact hk0 (Fin.ext h'); exact hk1 (Fin.ext h')]]
    · by_cases hj1 : j = j1
      · subst hj1; simp [S2, bankWorkState, stdArena, encodeInput2Card, i1, j1,
          show i1 ≠ i0 from Fin.ne_of_val_ne (by dsimp [i0, i1]; omega),
          show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega]
      · by_cases hlt : j.val < 16
        · dsimp only [S2]; simp only [hj1, ↓reduceIte, bankWorkState, hlt, ↓reduceDIte]
          by_cases hj14 : j.val = 14; · simp only [hj14, ↓reduceIte, stdArena]
          · simp only [hj14, ↓reduceIte]; have h15 : j.val ≠ 15 := fun e => hj1 (Fin.ext e)
            exact stdArena_lt14 true true true true none _ ⟨j.val, hlt⟩ (show j.val < 14 by omega)
        · simp [hj1, S2, bankWorkState, hlt]
  have hv0 : ∀ p q, (S0 p).vis = (S0 q).vis := fun p q => regWorkState_vis p.1 q.1 p.2 q.2
  have hv1 := fun p q => vis_moveSlot_congr (hv0 p q) (.inl i0) (.inr j0)
  have hro1 : ∀ st k cd, (S1 st).inp k = some cd → encodeInput2Card st.1 k = some cd := fun st k cd h => by
    rw [hS1] at h; dsimp at h; split_ifs at h; exact h
  have hro2 : ∀ st k cd, (S2 st).inp k = some cd → encodeInput2Card st.1 k = some cd := fun st k cd h => by
    dsimp [S2, bufInp] at h; split_ifs at h; exact h
  exact stageOK_seq (stageOK_detSingle (.move .alice (.inl i0) (.inr j0)) (fun _ _ h => nomatch h) S0 S1
      (fun _ => rfl) hv1 (fun p q => congrArg VisState.inpVis (hv0 p q)) (fun _ _ _ h => h) hro1)
    (stageOK_detSingle (.move .alice (.inl i1) (.inr j1)) (fun _ _ h => nomatch h) S1 S2 hS12
      (fun p q => bankWorkState_vis (bufInp_vis i hi p.1 q.1)
        (stdArena_vis true true true true true true true true (some (p.1 ⟨i, hi⟩)) (some (q.1 ⟨i, hi⟩)) rfl) p.2 q.2)
      (fun p q => congrArg VisState.inpVis (hv1 p q)) hro1 hro2)
private theorem storeInpBuf2_rwStageOK {n R : ℕ} {α : Type} [Inhabited α] (i : ℕ) (hi : i < n)
    (xF : α → Fin n → Bool) (t1F : α → Bool) (rF : α → Fin R → Bool) (bF : α → Bool) :
    RWStageOK (storeInpBuf2 (R := R) i hi)
      (fun a => ⟨bufInp i hi (xF a), bankWorkState (stdArena true (t1F a) true true (some (bF a))) (rF a)⟩)
      (fun a => ⟨encodeInput2Card (fun k => if k = ⟨i, hi⟩ then bF a else xF a k),
        bankWorkState (stdArena true (t1F a) true true none) (rF a)⟩) := by
  let i0 : Fin (2 * n) := ⟨2 * i, by omega⟩; let i1 : Fin (2 * n) := ⟨2 * i + 1, by omega⟩
  let j0 : Fin (2 * R + 16) := ⟨14, by omega⟩; let j1 : Fin (2 * R + 16) := ⟨15, by omega⟩
  let S0 (a : α) : TableState 2 (2 * n) (2 * R + 16) :=
    ⟨bufInp i hi (xF a), bankWorkState (stdArena true (t1F a) true true (some (bF a))) (rF a)⟩
  let S1 (a : α) := (S0 a).moveSlot (.inr j0) (.inl i0)
  let S2 (a : α) : TableState 2 (2 * n) (2 * R + 16) :=
    ⟨encodeInput2Card (fun k => if k = ⟨i, hi⟩ then bF a else xF a k),
      bankWorkState (stdArena true (t1F a) true true none) (rF a)⟩
  have hS1 : ∀ a, S1 a = ⟨fun k => if k = i0 then faceDownSlot (bitSuit (bF a)) else bufInp i hi (xF a) k,
      fun j => if j = j0 then none else (S0 a).work j⟩ := fun a => by
    simpa [S1, S0, bankWorkState, stdArena, j0, i0] using moveSlot_work_to_inp (S0 a) j0 i0 (by simp [S0, bufInp, i0])
  have hS12 : ∀ a, (S1 a).moveSlot (.inr j1) (.inl i1) = S2 a := fun a => by
    have h := moveSlot_work_to_inp (S1 a) j1 i1 (by
      rw [hS1]; simp [bufInp, i1, show i1 ≠ i0 from Fin.ne_of_val_ne (by dsimp [i0, i1]; omega)])
    rw [hS1] at h ⊢; refine h.trans (TableState.ext (funext fun k => ?_) (funext fun j => ?_))
    · by_cases hk1 : k = i1; · subst hk1; simp [S2, encodeInput2Card, i1,
        show j1 ≠ j0 from Fin.ne_of_val_ne (by dsimp [j0, j1]; omega),
        show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega, S0, bankWorkState, stdArena, j1]
      by_cases hk0 : k = i0; · subst hk0; simp [S2, encodeInput2Card, i0, show (2 * i) % 2 = 0 by omega, hk1]
      have hne : (⟨k.val / 2, by omega⟩ : Fin n) ≠ ⟨i, hi⟩ := fun e => by
        have := congrArg Fin.val e; simp at this
        rcases (by omega : k.val = 2 * i ∨ k.val = 2 * i + 1) with hk | hk <;>
          [exact hk0 (Fin.ext hk); exact hk1 (Fin.ext hk)]
      simp [S2, encodeInput2Card, bufInp, hk1, hk0, hne, show ¬(k.val = 2 * i ∨ k.val = 2 * i + 1) from fun e => by
        rcases e with h' | h' <;> [exact hk0 (Fin.ext h'); exact hk1 (Fin.ext h')]]
    · by_cases hj1 : j = j1; · subst hj1; simp [S2, bankWorkState, stdArena, j1]
      by_cases hj0 : j = j0; · subst hj0; simp [S2, bankWorkState, stdArena, j0]
      by_cases hlt : j.val < 16
      · simp only [hj1, hj0, ↓reduceIte, S0, S2, bankWorkState, hlt, ↓reduceDIte]
        have h14 : j.val ≠ 14 := fun e => hj0 (Fin.ext e); have h15 : j.val ≠ 15 := fun e => hj1 (Fin.ext e)
        exact stdArena_lt14 true (t1F a) true true _ _ ⟨j.val, hlt⟩ (show j.val < 14 by omega)
      · simp [hj1, hj0, S0, S2, bankWorkState, hlt]
  have hv0 : ∀ p q, (S0 p).vis = (S0 q).vis := fun p q =>
    bankWorkState_vis (bufInp_vis i hi (xF p) (xF q))
      (stdArena_vis true (t1F p) true true true (t1F q) true true (some (bF p)) (some (bF q)) rfl) (rF p) (rF q)
  have hv1 := fun p q => vis_moveSlot_congr (hv0 p q) (.inr j0) (.inl i0)
  exact rwStageOK_seq
    (rwStageOK_detSingle (.move .alice (.inr j0) (.inl i0)) (fun _ _ h => nomatch h) S0 S1 (fun _ => rfl) hv1
      (fun p q => congrArg VisState.inpVis (hv0 p q)))
    (rwStageOK_detSingle (.move .alice (.inr j1) (.inl i1)) (fun _ _ h => nomatch h) S1 S2 hS12
      (fun p q => bankWorkState_vis (encode2_vis _ _) (stdArena_vis _ _ _ _ _ _ _ _ none none rfl) (rF p) (rF q))
      (fun p q => congrArg VisState.inpVis (hv1 p q)))
private theorem storeInpBuf2_ro_stageOK {n R : ℕ} {α : Type} [Inhabited α] (i : ℕ) (hi : i < n)
    (xF : α → Fin n → Bool) (t1F : α → Bool) (rF : α → Fin R → Bool)
    (hroB : ∀ a k cd, bufInp i hi (xF a) k = some cd → encodeInput2Card (xF a) k = some cd) :
    StageOK (storeInpBuf2 (R := R) i hi) (fun a => encodeInput2Card (xF a))
      (fun a => ⟨bufInp i hi (xF a),
        bankWorkState (stdArena true (t1F a) true true (some (xF a ⟨i, hi⟩))) (rF a)⟩)
      (fun a => ⟨encodeInput2Card (xF a), bankWorkState (stdArena true (t1F a) true true none) (rF a)⟩) := by
  let i0 : Fin (2 * n) := ⟨2 * i, by omega⟩; let j0 : Fin (2 * R + 16) := ⟨14, by omega⟩
  let S0 (a : α) : TableState 2 (2 * n) (2 * R + 16) :=
    ⟨bufInp i hi (xF a), bankWorkState (stdArena true (t1F a) true true (some (xF a ⟨i, hi⟩))) (rF a)⟩
  have hrw := storeInpBuf2_rwStageOK i hi xF t1F rF (fun a => xF a ⟨i, hi⟩)
  have hout : ∀ a, (fun k => if k = ⟨i, hi⟩ then xF a ⟨i, hi⟩ else xF a k) = xF a := fun a =>
    funext fun k => by split_ifs with h; exact congrArg (xF a) h.symm; rfl
  refine ⟨fun a st hr => (hrw.final_eq a st hr).trans (by rw [hout]), hrw.trace_equiv, fun a t st hr k cd h => ?_,
    hrw.sched⟩
  rcases (by have := reachableAt_le_steps hr; change t ≤ 2 at this; omega : t = 0 ∨ t = 1 ∨ t = 2) with
    rfl | rfl | rfl
  · cases hr; exact hroB a k cd h
  · let P₁ : SubProto 2 (2 * n) (2 * R + 16) := SubProto.single (.move .alice (.inr j0) (.inl i0))
    let P₂ : SubProto 2 (2 * n) (2 * R + 16) :=
      SubProto.single (.move .alice (.inr ⟨15, by omega⟩) (.inl ⟨2 * i + 1, by omega⟩))
    have hr' : ReachableAt (P₁.seq P₂) (S0 a) (P₁.steps + 0) st := hr
    obtain ⟨s₁, hs₁, hs₂⟩ := (reachableAt_seq_suffix P₁ P₂ (S0 a) (by omega)).mp hr'; cases hs₂
    rw [reachableAt_detExecFrom P₁ (fun _ _ _ _ he => nomatch he) (Nat.le_refl _) hs₁] at h
    dsimp only [detExecFrom, detStep, P₁, SubProto.single] at h
    rw [moveSlot_work_to_inp (S0 a) j0 i0 (by simp [S0, bufInp, i0])] at h
    by_cases hk : k = i0
    · subst hk; simp [S0, bankWorkState, stdArena, j0, encodeInput2Card, i0, show (2 * i) % 2 = 0 by omega,
        show (2 * i) / 2 = i by omega] at h ⊢; exact h
    · dsimp only at h; simp only [hk, ↓reduceIte] at h; exact hroB a k cd h
  · have hf := hrw.final_eq a st hr; rw [hf, hout a] at h; exact h
/-- Primitive oblivious register instructions over `n` input bits (`2 * n` slots) and `R` registers. -/
inductive CardOp (n R : ℕ) where
  | const (dst : Fin R) (b : Bool) | not (r : Fin R) | copy (src dst : Fin R) (hne : src ≠ dst)
  | sel (dst c t f : Fin R) | readInp (i : ℕ) (hi : i < n) (dst : Fin R) | swapInp (i : ℕ) (hi : i < n) (r : Fin R)
/-- Boolean predicate selecting read-only `CardOp` instructions (`true` except `swapInp`). -/
def CardOp.isReadOnly {n R : ℕ} : CardOp n R → Bool | .swapInp _ _ _ => false | _ => true
/-- Evaluates one `CardOp` on `(inpBits, regs)`. -/
def evalCardOp {n R : ℕ} (op : CardOp n R) (st : (Fin n → Bool) × (Fin R → Bool)) :
    (Fin n → Bool) × (Fin R → Bool) := let (x, regs) := st; match op with
  | .const dst b => (x, fun r => if r = dst then b else regs r)
  | .not r₀ => (x, fun r => if r = r₀ then !(regs r₀) else regs r)
  | .copy src dst _ => (x, fun r => if r = dst then regs src else regs r)
  | .sel dst c t f => (x, fun r => if r = dst then selBool (regs c) (regs t) (regs f) else regs r)
  | .readInp i hi dst => (x, fun r => if r = dst then x ⟨i, hi⟩ else regs r)
  | .swapInp i hi r₀ => (fun k => if k = ⟨i, hi⟩ then regs r₀ else x k, fun r => if r = r₀ then x ⟨i, hi⟩ else regs r)
/-- Evaluates a sequence of `CardOp` instructions on `(inpBits, regs)`. -/
def evalCardProg {n R : ℕ} : List (CardOp n R) → (Fin n → Bool) × (Fin R → Bool) → (Fin n → Bool) × (Fin R → Bool)
  | [], st => st | op :: rest, st => evalCardProg rest (evalCardOp op st)
/-- Commits arena slot `t1` into register `dst` and resets `t0, t1` to `true` on arbitrary `inSlots`. -/
def commitT1SubProto {inSlots R : ℕ} (dst : Fin R) : SubProto 2 inSlots (2 * R + 16) :=
  (arenaSwapStep (arenaSwapPerm 0 3 (by decide) (by decide))).seq
    ((reg0SwapStep dst).seq (arenaStep (by decide) (const2SubProto true)))
/-- Compiles one `CardOp` into an oblivious card subprotocol on `2 * R + 16` workspace slots. -/
def compileCardOp {n R : ℕ} : CardOp n R → SubProto 2 (2 * n) (2 * R + 16)
  | .const dst b => (reg0SwapStep dst).seq ((arenaStep (by decide) (const2SubProto b)).seq (reg0SwapStep dst))
  | .not r => (reg0SwapStep r).seq ((arenaStep (by decide) not2SubProto).seq (reg0SwapStep r))
  | .copy src dst _ => (copyRegTo1 src).seq (commitT1SubProto dst)
  | .sel dst c t f =>
    (copyRegTo1 c).seq ((arenaSwapStep (arenaSwapPerm 3 5 (by decide) (by decide))).seq
      ((copyRegTo1 t).seq ((arenaSwapStep (arenaSwapPerm 3 4 (by decide) (by decide))).seq
        ((copyRegTo1 f).seq ((arenaStep (le_refl 16) selArena16SubProto).seq (commitT1SubProto dst))))))
  | .readInp i hi dst =>
    (loadInpBuf2 i hi).seq ((arenaSwapStep (arenaSwapPerm 0 7 (by decide) (by decide))).seq
      ((arenaStep (by decide : 8 ≤ 16) copy0to1SubProto).seq
        ((arenaSwapStep (arenaSwapPerm 0 7 (by decide) (by decide))).seq
          ((storeInpBuf2 i hi).seq (commitT1SubProto dst)))))
  | .swapInp i hi r =>
    (loadInpBuf2 i hi).seq ((arenaSwapStep (arenaSwapPerm 0 7 (by decide) (by decide))).seq
      ((reg0SwapStep r).seq ((arenaSwapStep (arenaSwapPerm 0 7 (by decide) (by decide))).seq (storeInpBuf2 i hi))))
/-- Compiles a `CardOp` list into a single oblivious subprotocol. -/
def compileCardProg {n R : ℕ} : List (CardOp n R) → SubProto 2 (2 * n) (2 * R + 16)
  | [] => SubProto.nil | op :: rest => (compileCardOp op).seq (compileCardProg rest)
private theorem compileCardOp_steps_le {n R : ℕ} (op : CardOp n R) : (compileCardOp op).steps ≤ 100 := by
  cases op <;> simp only [compileCardOp, commitT1SubProto, copyRegTo1, arenaStep, arenaSwapStep, reg0SwapStep,
    loadInpBuf2, storeInpBuf2, seq_steps, single_steps, lift_steps, not2SubProto, const2SubProto_steps,
    copy0to1_steps, selArena16_steps] <;> omega
/-- Total protocol steps of `compileCardProg prog` is at most `100 * prog.length`. -/
theorem compileCardProg_steps_le {n R : ℕ} (prog : List (CardOp n R)) :
    (compileCardProg prog).steps ≤ 100 * prog.length := by
  induction prog with
  | nil => simp [compileCardProg, SubProto.nil]
  | cons op rest ih =>
    have := compileCardOp_steps_le op; simp only [compileCardProg, seq_steps, List.length_cons]; omega
private abbrev St (n R : ℕ) := (Fin n → Bool) × (Fin R → Bool)
/-- `StageOK` wrapper for unary 2-card register updates on arbitrary `inSlots`. -/
theorem mkOp2_stageOK {inSlots R : ℕ} {α : Type} [Inhabited α] (r : Fin R) (P2 : SubProto 2 0 2)
    (outFn : Bool → Bool) (enc inpF : α → Fin inSlots → Slot 2) (rF : α → Fin R → Bool)
    (hP : StageOK P2 (fun _ => Fin.elim0) bit2Init (fun b => bit2Init (outFn b)))
    (hvis : ∀ p q k, (inpF p k).vis = (inpF q k).vis) (hro : ∀ a i cd, inpF a i = some cd → enc a i = some cd) :
    StageOK ((reg0SwapStep r).seq ((arenaStep (by decide : 2 ≤ 16) P2).seq (reg0SwapStep r))) enc
      (fun a => ⟨inpF a, regWorkState (rF a)⟩)
      (fun a => ⟨inpF a, regWorkState (fun u => if u = r then outFn (rF a r) else rF a u)⟩) :=
  stageOK_seq (swapReg0_stageOK r enc inpF (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true)
      (fun _ => none) rF hvis (fun _ _ => rfl) hro)
    (stageOK_seq (arenaOp2_ok P2 enc inpF (fun a => rF a r) (fun a => outFn (rF a r)) (fun _ => true) (fun _ => true)
        (fun _ => true) (fun _ => none) (fun a u => if u = r then true else rF a u)
        (stageOK0_comap hP fun a => rF a r) hvis (fun _ _ => rfl) hro)
      (swapReg0_congr_ok r enc inpF (fun a => outFn (rF a r)) (fun _ => true) (fun _ => true) (fun _ => true)
        (fun _ => none) (fun a u => if u = r then true else rF a u)
        (fun a u => if u = r then outFn (rF a r) else rF a u) (fun _ => true) (fun _ => by simp)
        (fun _ u => by by_cases h : u = r <;> simp [h]) hvis (fun _ _ => rfl) hro))
/-- `StageOK` proof for `commitT1SubProto dst` on arbitrary `inSlots`. -/
theorem commitT1_stageOK {inSlots R : ℕ} {α : Type} [Inhabited α] (dst : Fin R)
    (enc inpF : α → Fin inSlots → Slot 2) (vF : α → Bool) (rF : α → Fin R → Bool)
    (hvis : ∀ p q k, (inpF p k).vis = (inpF q k).vis) (hro : ∀ a i cd, inpF a i = some cd → enc a i = some cd) :
    StageOK (commitT1SubProto dst) enc
      (fun a => ⟨inpF a, bankWorkState (stdArena true (vF a) true true none) (rF a)⟩)
      (fun a => ⟨inpF a, regWorkState (fun u => if u = dst then vF a else rF a u)⟩) :=
  stageOK_seq (arenaSwap_std 0 3 (by decide) (by decide) enc inpF (fun _ => true) vF (fun _ => true) (fun _ => true)
      vF (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => none) (fun _ => none) rF
      (fun _ j => by rw [arenaSwapPerm_inv_apply 0 3 _ _ (by decide)]; fin_cases j <;> simp [stdArena])
      hvis (fun _ _ => rfl) (fun _ _ => rfl) hro)
    (stageOK_seq (swapReg0_congr_ok dst enc inpF vF (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => none)
        rF (fun a u => if u = dst then vF a else rF a u) (fun a => rF a dst) (fun _ => rfl) (fun _ _ => rfl)
        hvis (fun _ _ => rfl) hro)
      (arenaOp2_ok (const2SubProto true) enc inpF (fun a => rF a dst) (fun _ => true) (fun _ => true) (fun _ => true)
        (fun _ => true) (fun _ => none) (fun a u => if u = dst then vF a else rF a u)
        (stageOK0_comap (const2_stageOK true) fun a => rF a dst) hvis (fun _ _ => rfl) hro))
/-- `StageOK` proof for the pure-workspace `SEL` register sequence on arbitrary `inSlots`. -/
theorem selReg_stageOK {inSlots R : ℕ} {α : Type} [Inhabited α] (dst c t f : Fin R)
    (enc inpF : α → Fin inSlots → Slot 2) (rF : α → Fin R → Bool)
    (hvis : ∀ p q k, (inpF p k).vis = (inpF q k).vis) (hro : ∀ a i cd, inpF a i = some cd → enc a i = some cd) :
    StageOK ((copyRegTo1 c).seq ((arenaSwapStep (arenaSwapPerm 3 5 (by decide) (by decide))).seq
      ((copyRegTo1 t).seq ((arenaSwapStep (arenaSwapPerm 3 4 (by decide) (by decide))).seq
        ((copyRegTo1 f).seq ((arenaStep (le_refl 16) selArena16SubProto).seq (commitT1SubProto dst))))))) enc
      (fun a => ⟨inpF a, regWorkState (rF a)⟩)
      (fun a => ⟨inpF a, regWorkState (fun u => if u = dst then selBool (rF a c) (rF a t) (rF a f) else rF a u)⟩) :=
  stageOK_seq (copyRegTo1_stageOK c enc inpF (fun _ => true) (fun _ => true) (fun _ => true) rF hvis hro)
    (stageOK_seq (arenaSwap_std 3 5 (by decide) (by decide) enc inpF (fun _ => true) (fun a => rF a c) (fun _ => true)
        (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => true) (fun a => rF a c) (fun _ => none)
        (fun _ => none) rF
        (fun _ j => by rw [arenaSwapPerm_inv_apply 3 5 _ _ (by decide)]; fin_cases j <;> simp [stdArena])
        hvis (fun _ _ => rfl) (fun _ _ => rfl) hro)
      (stageOK_seq (copyRegTo1_stageOK t enc inpF (fun _ => true) (fun _ => true) (fun a => rF a c) rF hvis hro)
        (stageOK_seq (arenaSwap_std 3 4 (by decide) (by decide) enc inpF (fun _ => true) (fun a => rF a t)
            (fun _ => true) (fun a => rF a c) (fun _ => true) (fun _ => true) (fun a => rF a t) (fun a => rF a c)
            (fun _ => none) (fun _ => none) rF
            (fun _ j => by rw [arenaSwapPerm_inv_apply 3 4 _ _ (by decide)]; fin_cases j <;> simp [stdArena])
            hvis (fun _ _ => rfl) (fun _ _ => rfl) hro)
          (stageOK_seq (copyRegTo1_stageOK f enc inpF (fun _ => true) (fun a => rF a t) (fun a => rF a c) rF hvis hro)
            (stageOK_seq (arenaLift_stageOK (le_refl 16) selArena16SubProto enc inpF
                (fun a => stdArena true (rF a f) (rF a t) (rF a c) none)
                (fun a => stdArena true (selBool (rF a c) (rF a t) (rF a f)) true true none) rF
                (fun a => ⟨Fin.elim0, stdArena true (rF a f) (rF a t) (rF a c) none⟩)
                (fun a => ⟨Fin.elim0, stdArena true (selBool (rF a c) (rF a t) (rF a f)) true true none⟩)
                (stageOK0_comap selArena16_stageOK fun a => (true, rF a f, rF a t, rF a c))
                (fun _ => eq_patchState_split _ _ _ _ rfl (fun _ => rfl) (fun j hj => not_finCast j j.isLt hj))
                (fun _ => eq_patchState_split _ _ _ _ rfl (fun _ => rfl) (fun j hj => not_finCast j j.isLt hj))
                hvis (fun _ _ => stdArena_vis _ _ _ _ _ _ _ _ none none rfl) hro)
              (commitT1_stageOK dst enc inpF (fun a => selBool (rF a c) (rF a t) (rF a f)) rF hvis hro))))))
private theorem swap07_ok {n R : ℕ} (i : ℕ) (hi : i < n) (enc : St n R → Fin (2 * n) → Slot 2)
    (a0 a1 b : St n R → Bool) (rF : St n R → Fin R → Bool)
    (hroB : ∀ st k cd, bufInp i hi st.1 k = some cd → enc st k = some cd) :
    StageOK (arenaSwapStep (arenaSwapPerm 0 7 (by decide) (by decide))) enc
      (fun st => ⟨bufInp i hi st.1, bankWorkState (stdArena (a0 st) (a1 st) true true (some (b st))) (rF st)⟩)
      (fun st => ⟨bufInp i hi st.1, bankWorkState (stdArena (b st) (a1 st) true true (some (a0 st))) (rF st)⟩) :=
  arenaSwap_std 0 7 (by decide) (by decide) enc (fun st => bufInp i hi st.1) a0 a1 (fun _ => true) (fun _ => true)
    b a1 (fun _ => true) (fun _ => true) (fun st => some (b st)) (fun st => some (a0 st)) rF
    (fun _ j => by rw [arenaSwapPerm_inv_apply 0 7 _ _ (by decide)]; fin_cases j <;> simp [stdArena])
    (fun p q => bufInp_vis i hi p.1 q.1) (fun _ _ => rfl) (fun _ _ => rfl) hroB
private theorem compileCardOp_mid_stageOK {n R : ℕ} (op : CardOp n R) (hro : op.isReadOnly = true) :
    StageOK (compileCardOp op) (fun st : St n R => encodeInput2Card st.1)
      (fun st => ⟨encodeInput2Card st.1, regWorkState st.2⟩)
      (fun st => ⟨encodeInput2Card st.1, regWorkState (evalCardOp op st).2⟩) := by
  have hvis : ∀ p q : St n R, ∀ k, (encodeInput2Card p.1 k).vis = (encodeInput2Card q.1 k).vis :=
    fun p q => encode2_vis p.1 q.1
  have hro0 : ∀ st : St n R, ∀ i cd, encodeInput2Card st.1 i = some cd → encodeInput2Card st.1 i = some cd :=
    fun _ _ _ h => h
  cases op with
  | swapInp _ _ _ => simp [CardOp.isReadOnly] at hro
  | const dst b => exact mkOp2_stageOK dst (const2SubProto b) (fun _ => b) _ _ Prod.snd (const2_stageOK b) hvis hro0
  | not r => exact mkOp2_stageOK r not2SubProto Bool.not _ _ Prod.snd not2_stageOK hvis hro0
  | copy src dst _ =>
    exact stageOK_seq (copyRegTo1_stageOK src _ _ (fun _ => true) (fun _ => true) (fun _ => true) Prod.snd hvis hro0)
      (commitT1_stageOK dst _ _ (fun st => st.2 src) Prod.snd hvis hro0)
  | sel dst c t f => exact selReg_stageOK dst c t f _ _ Prod.snd hvis hro0
  | readInp i hi dst =>
    have hroB : ∀ st : St n R, ∀ k cd, bufInp i hi st.1 k = some cd → encodeInput2Card st.1 k = some cd :=
      fun st k cd h => by dsimp [bufInp] at h; split_ifs at h; exact h
    exact stageOK_seq (loadInpBuf2_stageOK (R := R) i hi)
      (stageOK_seq (swap07_ok i hi _ (fun _ => true) (fun _ => true) (fun st => st.1 ⟨i, hi⟩) Prod.snd hroB)
        (stageOK_seq (copy0to1Lift_ok _ (fun st : St n R => bufInp i hi st.1) (fun st : St n R => st.1 ⟨i, hi⟩)
            (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => some true) Prod.snd
            (fun p q => bufInp_vis i hi p.1 q.1) (fun _ _ => rfl) hroB)
          (stageOK_seq (swap07_ok i hi _ (fun st => st.1 ⟨i, hi⟩) (fun st => st.1 ⟨i, hi⟩)
              (fun _ => true) Prod.snd hroB)
            (stageOK_seq (storeInpBuf2_ro_stageOK i hi Prod.fst (fun st : St n R => st.1 ⟨i, hi⟩) Prod.snd hroB)
              (commitT1_stageOK dst _ _ (fun st => st.1 ⟨i, hi⟩) Prod.snd hvis hro0)))))
private theorem compileCardOp_rwStageOK {n R : ℕ} (op : CardOp n R) :
    RWStageOK (compileCardOp op) (fun st : St n R => ⟨encodeInput2Card st.1, regWorkState st.2⟩)
      (fun st => ⟨encodeInput2Card (evalCardOp op st).1, regWorkState (evalCardOp op st).2⟩) := by
  cases op with
  | const dst b => exact stageOK_toRW (compileCardOp_mid_stageOK (.const dst b) rfl)
  | not r => exact stageOK_toRW (compileCardOp_mid_stageOK (.not r) rfl)
  | copy src dst hne => exact stageOK_toRW (compileCardOp_mid_stageOK (.copy src dst hne) rfl)
  | sel dst c t f => exact stageOK_toRW (compileCardOp_mid_stageOK (.sel dst c t f) rfl)
  | readInp i hi dst => exact stageOK_toRW (compileCardOp_mid_stageOK (.readInp i hi dst) rfl)
  | swapInp i hi r =>
    have hroB : ∀ st : St n R, ∀ k cd, bufInp i hi st.1 k = some cd → bufInp i hi st.1 k = some cd := fun _ _ _ h => h
    let r1 (st : St n R) := fun u => if u = r then st.1 ⟨i, hi⟩ else st.2 u
    exact rwStageOK_seq (stageOK_toRW (loadInpBuf2_stageOK (R := R) i hi))
      (rwStageOK_seq (stageOK_toRW (swap07_ok i hi _ (fun _ => true) (fun _ => true) (fun st => st.1 ⟨i, hi⟩)
          Prod.snd hroB))
        (rwStageOK_seq (stageOK_toRW (swapReg0_stageOK r _ (fun st : St n R => bufInp i hi st.1)
            (fun st : St n R => st.1 ⟨i, hi⟩) (fun _ => true) (fun _ => true) (fun _ => true) (fun _ => some true)
            Prod.snd (fun p q => bufInp_vis i hi p.1 q.1) (fun _ _ => rfl) hroB))
          (rwStageOK_seq (stageOK_toRW (swap07_ok i hi _ (fun st => st.2 r) (fun _ => true) (fun _ => true) r1 hroB))
            (storeInpBuf2_rwStageOK i hi Prod.fst (fun _ => true) r1 (fun st => st.2 r)))))
/-- Every read-only `CardProg` satisfies full `StageOK` (`IsReadOnly`, `InputScheduleOblivious`,
exact `ℚ` `CommittedSecure`, and exact simulation of `evalCardProg`). -/
theorem compileCardProg_stageOK {n R : ℕ} (prog : List (CardOp n R)) (hro : prog.all CardOp.isReadOnly = true) :
    StageOK (compileCardProg prog) (fun st : (Fin n → Bool) × (Fin R → Bool) => encodeInput2Card st.1)
      (fun st => ⟨encodeInput2Card st.1, regWorkState st.2⟩)
      (fun st => ⟨encodeInput2Card st.1, regWorkState (evalCardProg prog st).2⟩) := by
  induction prog with
  | nil => exact stageOK_nil (fun _ _ _ h => h)
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hro
    have h1 := compileCardOp_mid_stageOK op hro.1; have h2 := ih hro.2
    have hfst : ∀ st : St n R, (evalCardOp op st).1 = st.1 := fun st => by
      cases op with
      | swapInp _ _ _ => simp [CardOp.isReadOnly] at hro
      | const _ _ | not _ | copy _ _ _ | sel _ _ _ _ | readInp _ _ _ => rfl
    refine stageOK_seq h1
      ⟨fun st s hr => by
          simpa [hfst st, evalCardProg] using
            h2.final_eq (evalCardOp op st) s (by simpa [hfst st] using hr),
       fun p q => by simpa [hfst p, hfst q] using h2.trace_equiv (evalCardOp op p) (evalCardOp op q),
       fun st t s hr => by
         have := h2.read_only (evalCardOp op st) t s (by simpa [hfst st] using hr); rwa [hfst st] at this,
       let ⟨sc, hsc⟩ := h2.sched
       ⟨sc, fun st t s hr => by
         simpa [hfst st] using hsc (evalCardOp op st) t s (by simpa [hfst st] using hr)⟩⟩
/-- Any `CardProg` (including read-write `swapInp`) satisfies `RWStageOK`. -/
theorem compileCardProg_rwStageOK {n R : ℕ} (prog : List (CardOp n R)) :
    RWStageOK (compileCardProg prog)
      (fun st : (Fin n → Bool) × (Fin R → Bool) => ⟨encodeInput2Card st.1, regWorkState st.2⟩)
      (fun st => ⟨encodeInput2Card (evalCardProg prog st).1, regWorkState (evalCardProg prog st).2⟩) := by
  induction prog with
  | nil => exact stageOK_toRW (stageOK_nil (fun _ _ _ h => h))
  | cons op rest ih =>
    exact rwStageOK_seq (compileCardOp_rwStageOK op)
      ⟨fun st s hr => ih.final_eq (evalCardOp op st) s hr,
       fun p q => ih.trace_equiv (evalCardOp op p) (evalCardOp op q),
       let ⟨sc, hsc⟩ := ih.sched; ⟨sc, fun st t s hr => hsc (evalCardOp op st) t s hr⟩⟩
/-- Packages a `CardProg` into an `ObliviousProtocol 2 (2 * n) (2 * R + 16)` outputting register `outR`. -/
def cardProgToProtocol {n R : ℕ} (prog : List (CardOp n R)) (initRegs : Fin R → Bool) (outR : Fin R) :
    ObliviousProtocol 2 (2 * n) (2 * R + 16) where
  toSubProto := compileCardProg prog
  initDeck := regWorkState initRegs
  outputOf st := decide (st.work ⟨16 + 2 * outR.val, by have := outR.isLt; omega⟩ = faceDownSlot heartSuit)
/-- Read-write protocol specification: step bound, `Computes`, `CommittedSecure`, `WorkOutputOnly`,
and deterministic final state (`IsInputRestoring` when `(evalCardProg prog (x, initRegs)).1 = x`). -/
theorem cardProgToProtocol_spec {n R : ℕ} (prog : List (CardOp n R)) (initRegs : Fin R → Bool) (outR : Fin R)
    (f : (Fin n → Bool) → Bool) (heval : ∀ x, (evalCardProg prog (x, initRegs)).2 outR = f x) :
    (cardProgToProtocol prog initRegs outR).steps ≤ 100 * prog.length ∧
    Computes (cardProgToProtocol prog initRegs outR) encodeInput2Card f ∧
    CommittedSecure (cardProgToProtocol prog initRegs outR) encodeInput2Card ∧
    WorkOutputOnly (cardProgToProtocol prog initRegs outR) ∧
    (∀ x st, ReachableAt (cardProgToProtocol prog initRegs outR).toSubProto
      ⟨encodeInput2Card x, (cardProgToProtocol prog initRegs outR).initDeck⟩
      (cardProgToProtocol prog initRegs outR).steps st →
      st = ⟨encodeInput2Card (evalCardProg prog (x, initRegs)).1,
        regWorkState (evalCardProg prog (x, initRegs)).2⟩) := by
  have hrw := compileCardProg_rwStageOK prog
  refine ⟨compileCardProg_steps_le prog, fun x st hr => ?_, fun x₁ x₂ => ?_, fun s₁ s₂ hw => ?_,
    fun x st hr => hrw.final_eq (x, initRegs) st hr⟩
  · rw [hrw.final_eq (x, initRegs) st hr, ← heval x]
    have hlt : ¬(16 + 2 * outR.val < 16) := by omega
    cases hval : (evalCardProg prog (x, initRegs)).2 outR <;>
      simp [hval, cardProgToProtocol, regWorkState, bankWorkState, hlt, bitSuit, faceDownSlot,
        heartSuit, clubSuit]
  · have hq : ∀ y, (runProtocol (cardProgToProtocol prog initRegs outR) (encodeInput2Card y)).map Prod.snd =
        ((runSubProto (compileCardProg prog) ⟨encodeInput2Card y, regWorkState initRegs⟩).map Prod.snd).map
          (List.cons (TableState.vis ⟨encodeInput2Card y, regWorkState initRegs⟩)) := fun _ => by
      simp [runProtocol, FinDist.map_map]; rfl
    rw [hq x₁, hq x₂, regWorkState_vis x₁ x₂ initRegs initRegs]
    exact FinDist.Equiv.pushforward _ (hrw.trace_equiv (x₁, initRegs) (x₂, initRegs))
  · simp [cardProgToProtocol, hw]
/-- Read-only specialization: additionally yields `IsReadOnly` and `InputScheduleOblivious`. -/
theorem cardProgToProtocol_ro_spec {n R : ℕ} (prog : List (CardOp n R)) (hro : prog.all CardOp.isReadOnly = true)
    (initRegs : Fin R → Bool) (outR : Fin R) (f : (Fin n → Bool) → Bool)
    (heval : ∀ x, (evalCardProg prog (x, initRegs)).2 outR = f x) :
    (cardProgToProtocol prog initRegs outR).steps ≤ 100 * prog.length ∧
    Computes (cardProgToProtocol prog initRegs outR) encodeInput2Card f ∧
    CommittedSecure (cardProgToProtocol prog initRegs outR) encodeInput2Card ∧
    IsReadOnly (cardProgToProtocol prog initRegs outR) encodeInput2Card ∧
    InputScheduleOblivious (cardProgToProtocol prog initRegs outR) encodeInput2Card ∧
    WorkOutputOnly (cardProgToProtocol prog initRegs outR) := by
  have hs := cardProgToProtocol_spec prog initRegs outR f heval
  have hst := compileCardProg_stageOK prog hro
  exact ⟨hs.1, hs.2.1, hs.2.2.1, fun x t st hr => hst.read_only (x, initRegs) t st hr,
    let ⟨sc, hsc⟩ := hst.sched; ⟨sc, fun x t st hr => hsc (x, initRegs) t st hr⟩, hs.2.2.2.1⟩
/-- Transports an `ObliviousProtocol` across an equality `hw : w₁ = w₂` of workspace slot counts. -/
def castWorkProto {c inSlots w₁ w₂ : ℕ} (hw : w₁ = w₂) (P : ObliviousProtocol c inSlots w₁) :
    ObliviousProtocol c inSlots w₂ := hw ▸ P
/-- `castWorkProto` preserves step count and every protocol specification predicate. -/
theorem castWorkProto_spec {c inSlots w₁ w₂ : ℕ} {α : Type} (hw : w₁ = w₂)
    (P : ObliviousProtocol c inSlots w₁) (enc : α → Fin inSlots → Slot c) (f : α → Bool) :
    (castWorkProto hw P).steps = P.steps ∧ (Computes (castWorkProto hw P) enc f ↔ Computes P enc f) ∧
    (CommittedSecure (castWorkProto hw P) enc ↔ CommittedSecure P enc) ∧
    (IsReadOnly (castWorkProto hw P) enc ↔ IsReadOnly P enc) ∧
    (InputScheduleOblivious (castWorkProto hw P) enc ↔ InputScheduleOblivious P enc) ∧
    (WorkOutputOnly (castWorkProto hw P) ↔ WorkOutputOnly P) ∧
    (IsInputRestoring (castWorkProto hw P) enc ↔ IsInputRestoring P enc) := by
  subst hw; exact ⟨rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

/-! ## Section 3: Bit-Vector `CardProg` Combinators and `[DK21-E4]` Refutation -/
/-- Sequential composition law for `evalCardProg`. -/
@[simp] theorem evalCardProg_append {n R : ℕ} (p₁ p₂ : List (CardOp n R)) (st : (Fin n → Bool) × (Fin R → Bool)) :
    evalCardProg (p₁ ++ p₂) st = evalCardProg p₂ (evalCardProg p₁ st) := by
  induction p₁ generalizing st with | nil => rfl | cons op rest ih => simp [evalCardProg, ih]
/-- Read-only `CardProg` leaves the input bit vector identically unchanged. -/
theorem evalCardProg_ro_fst {n R : ℕ} (prog : List (CardOp n R)) (hro : prog.all CardOp.isReadOnly = true)
    (st : (Fin n → Bool) × (Fin R → Bool)) : (evalCardProg prog st).1 = st.1 := by
  induction prog generalizing st with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hro
    have h1 : (evalCardOp op st).1 = st.1 := by
      cases op with | swapInp _ _ _ => simp [CardOp.isReadOnly] at hro | _ => rfl
    exact (ih hro.2 (evalCardOp op st)).trans h1
/-- Concatenates `f 0 ++ f 1 ++ ... ++ f (k - 1)` for `k` indexed chunks. -/
def flatRange {α : Type} : (k : ℕ) → ((i : ℕ) → i < k → List α) → List α
  | 0, _ => []
  | k + 1, f => flatRange k (fun i hi => f i (Nat.lt_succ_of_lt hi)) ++ f k (Nat.lt_succ_self k)
/-- Length upper bound for `flatRange` when every chunk has length at most `c`. -/
theorem flatRange_length_le {α : Type} (c : ℕ) : ∀ (k : ℕ) (f : (i : ℕ) → i < k → List α),
    (∀ i hi, (f i hi).length ≤ c) → (flatRange k f).length ≤ k * c
  | 0, _, _ => by simp [flatRange]
  | k + 1, f, hf => by
    simp only [flatRange, List.length_append, Nat.succ_mul]
    exact Nat.add_le_add (flatRange_length_le c k _ fun i hi => hf i (Nat.lt_succ_of_lt hi)) (hf k _)
/-- Predicate preservation for `List.all` over `flatRange`. -/
theorem flatRange_all {α : Type} (p : α → Bool) : ∀ (k : ℕ) (f : (i : ℕ) → i < k → List α),
    (∀ i hi, (f i hi).all p = true) → (flatRange k f).all p = true
  | 0, _, _ => rfl
  | k + 1, f, hf => by
    simp only [flatRange, List.all_append, Bool.and_eq_true]
    exact ⟨flatRange_all p k _ fun i hi => hf i (Nat.lt_succ_of_lt hi), hf k _⟩
/-- Extracts the `k`-th least-significant binary bit of `v`. -/
def bitOfNat (v k : ℕ) : Bool := (v / 2 ^ k) % 2 == 1
/-- `natToBits w v` agrees coordinatewise with `bitOfNat v`. -/
theorem natToBits_getElem_eq_bitOfNat : ∀ (w v k : ℕ) (hk : k < w),
    (natToBits w v)[k]'(by simp [hk]) = bitOfNat v k
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | w + 1, v, 0, _ => by simp [natToBits, bitOfNat]
  | w + 1, v, k + 1, hk => by
    simp only [natToBits, List.getElem_cons_succ, natToBits_getElem_eq_bitOfNat w (v / 2) k (by omega),
      bitOfNat, Nat.div_div_eq_div_mul, pow_succ']
/-- Two naturals below `2 ^ w` agree iff their first `w` binary bits coincide. -/
theorem eq_iff_bitOfNat_eq {w v₁ v₂ : ℕ} (h₁ : v₁ < 2 ^ w) (h₂ : v₂ < 2 ^ w) :
    (∀ k : Fin w, bitOfNat v₁ k.val = bitOfNat v₂ k.val) ↔ v₁ = v₂ := by
  refine ⟨fun h => ?_, fun h _ => by subst h; rfl⟩
  have hlist : natToBits w v₁ = natToBits w v₂ := List.ext_getElem (by simp) fun k hk _ => by
    have hkw : k < w := by simpa using hk
    rw [natToBits_getElem_eq_bitOfNat w v₁ k hkw, natToBits_getElem_eq_bitOfNat w v₂ k hkw]; exact h ⟨k, hkw⟩
  rw [← bitsToNat_natToBits_of_lt h₁, ← bitsToNat_natToBits_of_lt h₂, hlist]
/-- Writes a `w`-bit constant `v` into contiguous registers `[off, off + w)`. -/
def progConstBits {n R : ℕ} (off w : ℕ) (hw : off + w ≤ R) (v : Fin w → Bool) : List (CardOp n R) :=
  flatRange w fun i hi => [.const ⟨off + i, by omega⟩ (v ⟨i, hi⟩)]
/-- Exact evaluation, read-only status, and length bound of `progConstBits`. -/
theorem progConstBits_spec {n R : ℕ} (off w : ℕ) (hw : off + w ≤ R) (v : Fin w → Bool)
    (x : Fin n → Bool) (regs : Fin R → Bool) :
    (progConstBits (n := n) off w hw v).length ≤ w ∧
    (progConstBits (n := n) off w hw v).all CardOp.isReadOnly = true ∧
    evalCardProg (progConstBits off w hw v) (x, regs) =
      (x, fun r => if h : off ≤ r.val ∧ r.val < off + w then v ⟨r.val - off, by omega⟩ else regs r) := by
  refine ⟨by simpa [progConstBits] using flatRange_length_le 1 w _ fun _ _ => le_refl 1,
    flatRange_all _ w _ fun _ _ => rfl, ?_⟩
  have hgen : ∀ (k : ℕ) (hk : k ≤ w),
      evalCardProg (flatRange k fun i hi => [CardOp.const ⟨off + i, by omega⟩ (v ⟨i, by omega⟩)]) (x, regs) =
        (x, fun r => if h : off ≤ r.val ∧ r.val < off + k then v ⟨r.val - off, by omega⟩ else regs r) := by
    intro k; induction k with
    | zero => intro _; refine Prod.ext rfl (funext fun r => by simp [flatRange, evalCardProg])
    | succ k ih =>
      intro hk; rw [flatRange, evalCardProg_append, ih (by omega)]; simp only [evalCardProg, evalCardOp]
      refine Prod.ext rfl (funext fun r => ?_)
      by_cases he : r = ⟨off + k, by omega⟩
      · subst he; simp [show off ≤ off + k ∧ off + k < off + (k + 1) by omega]
      · have hne : r.val ≠ off + k := fun e => he (Fin.ext e)
        by_cases h1 : off ≤ r.val ∧ r.val < off + k
        · simp [he, h1, show off ≤ r.val ∧ r.val < off + (k + 1) by omega]
        · simp [he, h1, show ¬(off ≤ r.val ∧ r.val < off + (k + 1)) by omega]
  exact hgen w (Nat.le_refl w)
/-- Copies a `w`-bit slice `[srcOff, srcOff + w)` into disjoint `[dstOff, dstOff + w)`. -/
def progCopyBits {n R : ℕ} (srcOff dstOff w : ℕ) (hs : srcOff + w ≤ R) (hd : dstOff + w ≤ R)
    (hdisj : srcOff + w ≤ dstOff ∨ dstOff + w ≤ srcOff) : List (CardOp n R) :=
  flatRange w fun i hi =>
    [.copy ⟨srcOff + i, by omega⟩ ⟨dstOff + i, by omega⟩ (Fin.ne_of_val_ne (by dsimp; omega))]
/-- Exact evaluation, read-only status, and length bound of `progCopyBits`. -/
theorem progCopyBits_spec {n R : ℕ} (srcOff dstOff w : ℕ) (hs : srcOff + w ≤ R) (hd : dstOff + w ≤ R)
    (hdisj : srcOff + w ≤ dstOff ∨ dstOff + w ≤ srcOff) (x : Fin n → Bool) (regs : Fin R → Bool) :
    (progCopyBits (n := n) srcOff dstOff w hs hd hdisj).length ≤ w ∧
    (progCopyBits (n := n) srcOff dstOff w hs hd hdisj).all CardOp.isReadOnly = true ∧
    evalCardProg (progCopyBits srcOff dstOff w hs hd hdisj) (x, regs) =
      (x, fun r => if h : dstOff ≤ r.val ∧ r.val < dstOff + w then regs ⟨srcOff + (r.val - dstOff), by omega⟩
        else regs r) := by
  refine ⟨by simpa [progCopyBits] using flatRange_length_le 1 w _ fun _ _ => le_refl 1,
    flatRange_all _ w _ fun _ _ => rfl, ?_⟩
  have hgen : ∀ (k : ℕ) (hk : k ≤ w),
      evalCardProg (flatRange k fun i hi => [CardOp.copy ⟨srcOff + i, by omega⟩ ⟨dstOff + i, by omega⟩
          (Fin.ne_of_val_ne (by dsimp; omega))]) (x, regs) =
        (x, fun r => if h : dstOff ≤ r.val ∧ r.val < dstOff + k then regs ⟨srcOff + (r.val - dstOff), by omega⟩
          else regs r) := by
    intro k; induction k with
    | zero => intro _; refine Prod.ext rfl (funext fun r => by simp [flatRange, evalCardProg])
    | succ k ih =>
      intro hk; rw [flatRange, evalCardProg_append, ih (by omega)]; simp only [evalCardProg, evalCardOp]
      refine Prod.ext rfl (funext fun r => ?_)
      have hns : ¬(dstOff ≤ srcOff + k ∧ srcOff + k < dstOff + k) := by omega
      by_cases he : r = ⟨dstOff + k, by omega⟩
      · subst he; simp only [hns, ↓reduceDIte, show dstOff ≤ dstOff + k ∧ dstOff + k < dstOff + (k + 1) by omega]; simp
      · have hne : r.val ≠ dstOff + k := fun e => he (Fin.ext e)
        by_cases h1 : dstOff ≤ r.val ∧ r.val < dstOff + k
        · simp [he, h1, show dstOff ≤ r.val ∧ r.val < dstOff + (k + 1) by omega]
        · simp [he, h1, show ¬(dstOff ≤ r.val ∧ r.val < dstOff + (k + 1)) by omega]
  exact hgen w (Nat.le_refl w)
/-- Conditionally writes constant `w`-bit vector `v` into `[dstOff, dstOff + w)` when register `c` is `true`. -/
def progCondConstBits {n R : ℕ} (dstOff w : ℕ) (hd : dstOff + w ≤ R) (c tmp : Fin R)
    (v : Fin w → Bool) : List (CardOp n R) :=
  flatRange w fun i hi => [.const tmp (v ⟨i, hi⟩), .sel ⟨dstOff + i, by omega⟩ c tmp ⟨dstOff + i, by omega⟩]
/-- Exact evaluation, read-only status, and length bound of `progCondConstBits`. -/
theorem progCondConstBits_spec {n R : ℕ} (dstOff w : ℕ) (hd : dstOff + w ≤ R) (c tmp : Fin R)
    (v : Fin w → Bool) (hct : c ≠ tmp) (hc : c.val < dstOff ∨ dstOff + w ≤ c.val)
    (ht : tmp.val < dstOff ∨ dstOff + w ≤ tmp.val) (x : Fin n → Bool) (regs : Fin R → Bool) :
    (progCondConstBits (n := n) dstOff w hd c tmp v).length ≤ 2 * w ∧
    (progCondConstBits (n := n) dstOff w hd c tmp v).all CardOp.isReadOnly = true ∧
    (evalCardProg (progCondConstBits dstOff w hd c tmp v) (x, regs)).1 = x ∧
    (∀ r : Fin R, r ≠ tmp → (evalCardProg (progCondConstBits dstOff w hd c tmp v) (x, regs)).2 r =
      if h : dstOff ≤ r.val ∧ r.val < dstOff + w then selBool (regs c) (v ⟨r.val - dstOff, by omega⟩) (regs r)
      else regs r) := by
  have hro : (progCondConstBits (n := n) dstOff w hd c tmp v).all CardOp.isReadOnly = true :=
    flatRange_all _ w _ fun _ _ => rfl
  refine ⟨by simpa [progCondConstBits, Nat.mul_comm] using flatRange_length_le 2 w _ fun _ _ => le_refl 2, hro,
    evalCardProg_ro_fst _ hro _, ?_⟩
  have hgen : ∀ (k : ℕ) (hk : k ≤ w) (r : Fin R), r ≠ tmp →
      (evalCardProg (flatRange k fun i hi => [CardOp.const tmp (v ⟨i, by omega⟩),
        CardOp.sel ⟨dstOff + i, by omega⟩ c tmp ⟨dstOff + i, by omega⟩]) (x, regs)).2 r =
      if h : dstOff ≤ r.val ∧ r.val < dstOff + k then selBool (regs c) (v ⟨r.val - dstOff, by omega⟩) (regs r)
      else regs r := by
    intro k; induction k with
    | zero => intro _ r _; simp [flatRange, evalCardProg]
    | succ k ih =>
      intro hk r hr; rw [flatRange, evalCardProg_append]
      set st1 := evalCardProg (flatRange k fun i hi => [CardOp.const tmp (v ⟨i, by omega⟩),
        CardOp.sel ⟨dstOff + i, by omega⟩ c tmp ⟨dstOff + i, by omega⟩]) (x, regs)
      have hrc : st1.2 c = regs c := by
        simpa [show ¬(dstOff ≤ c.val ∧ c.val < dstOff + k) by omega] using ih (by omega) c hct
      have hkt : (⟨dstOff + k, by omega⟩ : Fin R) ≠ tmp := Fin.ne_of_val_ne (by dsimp; omega)
      have hrd : st1.2 ⟨dstOff + k, by omega⟩ = regs ⟨dstOff + k, by omega⟩ := by
        simpa [show ¬(dstOff ≤ dstOff + k ∧ dstOff + k < dstOff + k) by omega] using
          ih (by omega) ⟨dstOff + k, by omega⟩ hkt
      simp only [evalCardProg, evalCardOp, hct, hkt, hr, ↓reduceIte, hrc, hrd]
      by_cases he : r = ⟨dstOff + k, by omega⟩
      · subst he; simp [show dstOff ≤ dstOff + k ∧ dstOff + k < dstOff + (k + 1) by omega]
      · have hne : r.val ≠ dstOff + k := fun e => he (Fin.ext e)
        have hst1r := ih (by omega) r hr; change st1.2 r = _ at hst1r
        simp only [he, ↓reduceIte, hst1r]
        by_cases h1 : dstOff ≤ r.val ∧ r.val < dstOff + k
        · simp [h1, show dstOff ≤ r.val ∧ r.val < dstOff + (k + 1) by omega]
        · simp [h1, show ¬(dstOff ≤ r.val ∧ r.val < dstOff + (k + 1)) by omega]
  exact hgen w (Nat.le_refl w)
/-- Bitwise `SEL` selecting `[tOff, tOff+w)` or `[fOff, fOff+w)` into `[dstOff, dstOff+w)`. -/
def progSelBits {n R : ℕ} (dstOff tOff fOff w : ℕ) (hd : dstOff + w ≤ R) (ht : tOff + w ≤ R)
    (hf : fOff + w ≤ R) (c : Fin R) : List (CardOp n R) :=
  flatRange w fun i hi => [.sel ⟨dstOff + i, by omega⟩ c ⟨tOff + i, by omega⟩ ⟨fOff + i, by omega⟩]
/-- Tests whether register slice `[off, off + w)` equals constant `w`-bit vector `v`, storing result in `acc`. -/
def progEqConstBits {n R : ℕ} (acc tmp : Fin R) (off w : ℕ) (hw : off + w ≤ R)
    (v : Fin w → Bool) : List (CardOp n R) :=
  .const acc true :: flatRange w fun i hi =>
    [.const tmp false, .sel acc ⟨off + i, by omega⟩ (if v ⟨i, hi⟩ then acc else tmp) (if v ⟨i, hi⟩ then tmp else acc)]
/-- Exact evaluation, read-only status, and length bound of `progEqConstBits`. -/
theorem progEqConstBits_spec {n R : ℕ} (acc tmp : Fin R) (off w : ℕ) (hw : off + w ≤ R) (v : Fin w → Bool)
    (hat : acc ≠ tmp) (ha : acc.val < off ∨ off + w ≤ acc.val) (ht : tmp.val < off ∨ off + w ≤ tmp.val)
    (x : Fin n → Bool) (regs : Fin R → Bool) :
    (progEqConstBits (n := n) acc tmp off w hw v).length ≤ 2 * w + 1 ∧
    (progEqConstBits (n := n) acc tmp off w hw v).all CardOp.isReadOnly = true ∧
    (evalCardProg (progEqConstBits acc tmp off w hw v) (x, regs)).1 = x ∧
    (evalCardProg (progEqConstBits acc tmp off w hw v) (x, regs)).2 acc =
      decide (∀ j : Fin w, regs ⟨off + j.val, by omega⟩ = v j) ∧
    (∀ r : Fin R, r ≠ acc → r ≠ tmp → (evalCardProg (progEqConstBits acc tmp off w hw v) (x, regs)).2 r = regs r) := by
  have hro : (progEqConstBits (n := n) acc tmp off w hw v).all CardOp.isReadOnly = true := by
    simp only [progEqConstBits, List.all_cons, CardOp.isReadOnly, Bool.true_and]
    exact flatRange_all _ w _ fun _ _ => rfl
  have hlen : (progEqConstBits (n := n) acc tmp off w hw v).length ≤ 2 * w + 1 := by
    have := flatRange_length_le 2 w (fun i hi => [CardOp.const (n := n) tmp false,
      CardOp.sel acc ⟨off + i, by omega⟩ (if v ⟨i, hi⟩ then acc else tmp) (if v ⟨i, hi⟩ then tmp else acc)])
      (fun _ _ => le_refl 2)
    simp only [progEqConstBits, List.length_cons]; omega
  let stepE (k : ℕ) (hk : k ≤ w) : List (CardOp n R) := CardOp.const (n := n) acc true :: flatRange k fun i hi =>
    [CardOp.const tmp false, CardOp.sel acc ⟨off + i, by omega⟩
      (if v ⟨i, by omega⟩ then acc else tmp) (if v ⟨i, by omega⟩ then tmp else acc)]
  have hgen : ∀ (k : ℕ) (hk : k ≤ w),
      (evalCardProg (stepE k hk) (x, regs)).2 acc =
        decide (∀ j : Fin k, regs ⟨off + j.val, by omega⟩ = v ⟨j.val, by omega⟩) ∧
      (∀ r : Fin R, r ≠ acc → r ≠ tmp → (evalCardProg (stepE k hk) (x, regs)).2 r = regs r) := by
    intro k; induction k with
    | zero => intro _; exact ⟨by simp [stepE, flatRange, evalCardProg, evalCardOp],
        fun r hra _ => by simp [stepE, flatRange, evalCardProg, evalCardOp, hra]⟩
    | succ k ih =>
      intro hk; obtain ⟨ihA, ihR⟩ := ih (by omega)
      rw [show stepE (k + 1) hk = stepE k (by omega) ++ [CardOp.const tmp false, CardOp.sel acc ⟨off + k, by omega⟩
        (if v ⟨k, hk⟩ then acc else tmp) (if v ⟨k, hk⟩ then tmp else acc)] from rfl, evalCardProg_append]
      set st1 := evalCardProg (stepE k (by omega)) (x, regs)
      have hjkT : (⟨off + k, by omega⟩ : Fin R) ≠ tmp := Fin.ne_of_val_ne (by dsimp; omega)
      have hval : st1.2 ⟨off + k, by omega⟩ = regs ⟨off + k, by omega⟩ :=
        ihR _ (Fin.ne_of_val_ne (by dsimp; omega)) hjkT
      refine ⟨?_, fun r hra hrt => by simp only [evalCardProg, evalCardOp, hra, hrt, ↓reduceIte]; exact ihR r hra hrt⟩
      have heqS : (∀ j : Fin (k + 1), regs ⟨off + j.val, by omega⟩ = v ⟨j.val, by omega⟩) ↔
          (∀ j : Fin k, regs ⟨off + j.val, by omega⟩ = v ⟨j.val, by omega⟩) ∧ regs ⟨off + k, by omega⟩ = v ⟨k, hk⟩ :=
        ⟨fun h => ⟨fun j => h ⟨j.val, by omega⟩, h ⟨k, by omega⟩⟩, fun ⟨h1, h2⟩ j => by
          by_cases hj : j.val < k; · exact h1 ⟨j.val, hj⟩
          · have hjlt := j.isLt; have hjk : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (show j.val = k by omega)
            subst hjk; exact h2⟩
      simp only [evalCardProg, evalCardOp, ↓reduceIte, hjkT, hval]
      cases hv : v ⟨k, hk⟩ <;> cases hr : regs ⟨off + k, by omega⟩ <;> simp [selBool, hv, hr, hat, ihA, heqS]
  have hw' := hgen w (Nat.le_refl w)
  exact ⟨hlen, hro, evalCardProg_ro_fst _ hro _, hw'.1, hw'.2⟩
/-- Multiplexed input read (`[DK21-E4]`): reads `x[p]` for `w`-bit index `p` in `[pOff, pOff + w)`
using the repaired polarity `SEL(eq, b', b)` (`bReg := selBool eqReg b'Reg bReg`). -/
def progMuxReadInp {n R : ℕ} (pOff w : ℕ) (hw : pOff + w ≤ R) (bReg b'Reg eqReg tmp : Fin R) : List (CardOp n R) :=
  .const bReg false :: flatRange n fun i hi =>
    .readInp i hi b'Reg ::
      (progEqConstBits eqReg tmp pOff w hw (fun k => bitOfNat i k.val) ++ [.sel bReg eqReg b'Reg bReg])
/-- Exact evaluation, read-only status, and length bound of `progMuxReadInp` (`[DK21-E4]`). -/
theorem progMuxReadInp_spec {n R : ℕ} (pOff w : ℕ) (hw : pOff + w ≤ R) (bReg b'Reg eqReg tmp : Fin R)
    (hdist : bReg ≠ b'Reg ∧ bReg ≠ eqReg ∧ bReg ≠ tmp ∧ b'Reg ≠ eqReg ∧ b'Reg ≠ tmp ∧ eqReg ≠ tmp)
    (hout : (bReg.val < pOff ∨ pOff + w ≤ bReg.val) ∧ (b'Reg.val < pOff ∨ pOff + w ≤ b'Reg.val) ∧
      (eqReg.val < pOff ∨ pOff + w ≤ eqReg.val) ∧ (tmp.val < pOff ∨ pOff + w ≤ tmp.val))
    (x : Fin n → Bool) (regs : Fin R → Bool) (p : Fin n) (hp2 : p.val < 2 ^ w) (hn2 : n ≤ 2 ^ w)
    (hpEnc : ∀ k : Fin w, regs ⟨pOff + k.val, by omega⟩ = bitOfNat p.val k.val) :
    (progMuxReadInp (n := n) pOff w hw bReg b'Reg eqReg tmp).length ≤ n * (2 * w + 3) + 1 ∧
    (progMuxReadInp (n := n) pOff w hw bReg b'Reg eqReg tmp).all CardOp.isReadOnly = true ∧
    (evalCardProg (progMuxReadInp pOff w hw bReg b'Reg eqReg tmp) (x, regs)).1 = x ∧
    (evalCardProg (progMuxReadInp pOff w hw bReg b'Reg eqReg tmp) (x, regs)).2 bReg = x p ∧
    (∀ r : Fin R, r ≠ bReg → r ≠ b'Reg → r ≠ eqReg → r ≠ tmp →
      (evalCardProg (progMuxReadInp pOff w hw bReg b'Reg eqReg tmp) (x, regs)).2 r = regs r) := by
  have hro : (progMuxReadInp (n := n) pOff w hw bReg b'Reg eqReg tmp).all CardOp.isReadOnly = true := by
    simp only [progMuxReadInp, List.all_cons, CardOp.isReadOnly, Bool.true_and]
    refine flatRange_all _ n _ fun i hi => ?_
    simp only [List.all_cons, List.all_append, List.all_nil, CardOp.isReadOnly, Bool.true_and, Bool.and_true]
    exact (progEqConstBits_spec eqReg tmp pOff w hw _ hdist.2.2.2.2.2 hout.2.2.1 hout.2.2.2 x regs).2.1
  have hlen : (progMuxReadInp (n := n) pOff w hw bReg b'Reg eqReg tmp).length ≤ n * (2 * w + 3) + 1 := by
    have h1 := flatRange_length_le (2 * w + 3) n (fun i hi => CardOp.readInp i hi b'Reg ::
      (progEqConstBits eqReg tmp pOff w hw (fun k => bitOfNat i k.val) ++ [.sel bReg eqReg b'Reg bReg])) fun i _ => by
      have := (progEqConstBits_spec (n := n) eqReg tmp pOff w hw (fun k => bitOfNat i k.val)
        hdist.2.2.2.2.2 hout.2.2.1 hout.2.2.2 x regs).1
      simp only [List.length_cons, List.length_append, List.length_nil]; omega
    simp only [progMuxReadInp, List.length_cons]; omega
  let stepI (m : ℕ) (hm : m ≤ n) : List (CardOp n R) := CardOp.const (n := n) bReg false :: flatRange m fun i hi =>
    CardOp.readInp i (by omega) b'Reg ::
      (progEqConstBits eqReg tmp pOff w hw (fun k => bitOfNat i k.val) ++ [.sel bReg eqReg b'Reg bReg])
  have hgen : ∀ (m : ℕ) (hm : m ≤ n), (evalCardProg (stepI m hm) (x, regs)).1 = x ∧
      (evalCardProg (stepI m hm) (x, regs)).2 bReg = (if p.val < m then x p else false) ∧
      (∀ r : Fin R, r ≠ bReg → r ≠ b'Reg → r ≠ eqReg → r ≠ tmp →
        (evalCardProg (stepI m hm) (x, regs)).2 r = regs r) := by
    intro m; induction m with
    | zero => intro _; exact ⟨rfl, by simp [stepI, flatRange, evalCardProg, evalCardOp],
        fun r hr _ _ _ => by simp [stepI, flatRange, evalCardProg, evalCardOp, hr]⟩
    | succ m ih =>
      intro hm; obtain ⟨ihX, ihB, ihR⟩ := ih (by omega)
      rw [show stepI (m + 1) hm = stepI m (by omega) ++ (CardOp.readInp m (by omega) b'Reg ::
        (progEqConstBits eqReg tmp pOff w hw (fun k => bitOfNat m k.val) ++ [.sel bReg eqReg b'Reg bReg])) from rfl,
        evalCardProg_append]
      set st1 := evalCardProg (stepI m (by omega)) (x, regs); set st2 := evalCardOp (.readInp m (by omega) b'Reg) st1
      have hst2x : st2.1 = x := by simp [st2, evalCardOp, ihX]
      have hst2_eq := progEqConstBits_spec (n := n) eqReg tmp pOff w hw (fun k => bitOfNat m k.val)
        hdist.2.2.2.2.2 hout.2.2.1 hout.2.2.2 x st2.2
      have hst2_p : ∀ k : Fin w, st2.2 ⟨pOff + k.val, by omega⟩ = bitOfNat p.val k.val := fun k => by
        have hk := k.isLt; have hne2 : (⟨pOff + k.val, by omega⟩ : Fin R) ≠ b'Reg := Fin.ne_of_val_ne (by dsimp; omega)
        simp only [st2, evalCardOp, hne2, ↓reduceIte]
        exact (ihR _ (Fin.ne_of_val_ne (by dsimp; omega)) hne2
          (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))).trans (hpEnc k)
      have heq_iff : (∀ k : Fin w, st2.2 ⟨pOff + k.val, by omega⟩ = bitOfNat m k.val) ↔ p.val = m := by
        simpa [hst2_p] using eq_iff_bitOfNat_eq hp2 (by omega : m < 2 ^ w)
      have h2eq : evalCardOp (.readInp m (by omega) b'Reg) st1 = (x, st2.2) := Prod.ext hst2x rfl
      rw [show evalCardProg (.readInp m (by omega) b'Reg ::
          (progEqConstBits eqReg tmp pOff w hw (fun k => bitOfNat m k.val) ++ [.sel bReg eqReg b'Reg bReg])) st1 =
          evalCardOp (.sel bReg eqReg b'Reg bReg)
            (evalCardProg (progEqConstBits eqReg tmp pOff w hw (fun k => bitOfNat m k.val)) (x, st2.2)) by
        simp only [evalCardProg, evalCardProg_append, h2eq]]
      have hb'v : (evalCardProg (progEqConstBits eqReg tmp pOff w hw (fun k => bitOfNat m k.val)) (x, st2.2)).2 b'Reg =
          x ⟨m, by omega⟩ := by
        rw [hst2_eq.2.2.2.2 b'Reg hdist.2.2.2.1 hdist.2.2.2.2.1]; simp [st2, evalCardOp, ihX]
      have hbv : (evalCardProg (progEqConstBits eqReg tmp pOff w hw (fun k => bitOfNat m k.val)) (x, st2.2)).2 bReg =
          st1.2 bReg := by rw [hst2_eq.2.2.2.2 bReg hdist.2.1 hdist.2.2.1]; simp [st2, evalCardOp, hdist.1]
      refine ⟨by simp [evalCardOp, hst2_eq.2.2.1], ?_, fun r hr1 hr2 hr3 hr4 => by
        simp only [evalCardOp, hr1, ↓reduceIte]; rw [hst2_eq.2.2.2.2 r hr3 hr4]
        simp [st2, evalCardOp, hr2, ihR r hr1 hr2 hr3 hr4]⟩
      simp only [evalCardOp, ↓reduceIte, hst2_eq.2.2.2.1, hb'v, hbv, ihB]
      by_cases hpm : p.val = m
      · simp [selBool, heq_iff.mpr hpm, hpm, show (⟨m, by omega⟩ : Fin n) = p from Fin.ext hpm.symm]
      · simp [selBool, mt heq_iff.mp hpm, show p.val < m + 1 ↔ p.val < m by omega]
  have hfin := hgen n (Nat.le_refl n)
  exact ⟨hlen, hro, hfin.1, by simpa [progMuxReadInp, stepI, p.isLt] using hfin.2.1, hfin.2.2⟩
/-- **Negative Control (`[DK21-E4]`):** Literal `SEL(c, b, b')` fails on `x = [1,0,0], p = 0` and
`x = [0,1,0], p = 1`, whereas repaired `SEL(c, b', b)` matches `x p` on all inputs. -/
theorem dk21_e4_sel_inversion_refutation :
    let muxBad (x : Fin 3 → Bool) (p : Fin 3) : Bool :=
      (List.finRange 3).foldl (fun acc j => selBool (decide (p = j)) acc (x j)) false
    let muxGood (x : Fin 3 → Bool) (p : Fin 3) : Bool :=
      (List.finRange 3).foldl (fun acc j => selBool (decide (p = j)) (x j) acc) false
    let x₁ : Fin 3 → Bool := fun i => decide (i.val = 0)
    let x₂ : Fin 3 → Bool := fun i => decide (i.val = 1)
    muxBad x₁ 0 ≠ x₁ 0 ∧ muxBad x₂ 1 ≠ x₂ 1 ∧ ∀ (x : Fin 3 → Bool) (p : Fin 3), muxGood x p = x p := by decide
end PNP.DvorakKoucky21TMSimAndEncodingsTheorem
