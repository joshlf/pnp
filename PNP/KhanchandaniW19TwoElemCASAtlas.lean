/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Ovens23SwapModelCore
import PNP.KhanchandaniW19TwoElemCASCore
import PNP.KhanchandaniW19CASHistoryInv
import PNP.KhanchandaniW19CASPaperLemmas
import PNP.KhanchandaniW19CASLinearizabilityTheorem

/-!
# Khanchandani–Wattenhofer (2019/2020) Two-Elementary-Instruction `CAS` Atlas

Unified zero-Mathlib Atlas for the formalization of:
- Pankaj Khanchandani and Roger Wattenhofer, *"Reducing Compare-and-Swap to Consensus Number One
  Primitives"* / *"Two Elementary Instructions Make Compare-and-Swap"*, *IEEE IPDPS 2019*
  (`doi:10.1109/ipdps.2019.00046`), *Journal of Parallel and Distributed Computing* **145**:176–187
  (2020, `doi:10.1016/j.jpdc.2020.06.005`), `arXiv:1802.03844v3`.

Re-exports all headline theorems across the five-module stack:
1. `PNP.KhanchandaniW19TwoElemCASCore`: primitive specs (`rwMaxWriteObjSpec`,
   `rwHalfMaxObjSpec`, `fullRegObjSpec`, `strictMaxWriteObjSpec`, `casObjSpec`), standalone
   `ObjSpec` Herlihy–Wing linearizability, Algorithm 1 semantics (`2m + 2n` registers for `m`
   `CAS` objects), `O(1)` wait-freedom, `O(log T + log n + W)` bit-width bounds, and `Lemmas 2–4`.
2. `PNP.KhanchandaniW19CASHistoryInv`: lockstep provenance state (`AuxHist`, `HistInv`).
3. `PNP.KhanchandaniW19CASPaperLemmas`: repaired `Lemmas 5–13` (`[P2-1]`, `[E3]`, `[E4]`).
4. `PNP.KhanchandaniW19CASLinearizabilityTheorem`: complete Herlihy–Wing `Theorem 14` (`[E5]`,
   `[P2-3]`), deterministic wait-free `CN = 1` impossibility theorems (`cn_eq_1_maxWrite`,
   `cn_eq_1_halfMax`, including Case 5 `[E1]` over `Ovens23.DetAlgo` `[P2-2]`), and the
   2-step wait-free `CAS` consensus solver (`casConsensusAlgo`).
5. `PNP.KhanchandaniW19TwoElemCASAtlas`: Herlihy non-robustness separation and explicit negative
   controls (`strict_lt_not_linearizable` `[E1]`, `nonzero_pSeq_not_linearizable` `[E2]`).
-/

set_option autoImplicit false

namespace PNP.KhanchandaniW19TwoElemCASAtlas

open PNP.Ovens23SwapModelCore
open PNP.KhanchandaniW19TwoElemCASCore
open PNP.KhanchandaniW19CASHistoryInv
open PNP.KhanchandaniW19CASPaperLemmas
open PNP.KhanchandaniW19CASLinearizabilityTheorem

/-- Headline `Theorem 14`: Wait-free `O(1)`-time, Herlihy–Wing linearizable multi-`CAS` (`2m + 2n`
registers) implementation from `{read, write, half-max, max-write}`. -/
theorem alg1_waitFree_linearizable {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (sched : List (SchedAct m n Val)) :
    let finalState := execCfg (initCfg hn initVal defaultVal) sched
    regCount m n = 2 * m + 2 * n ∧
    (∀ (s : CASSimState m n Val) (p : Fin n) (o : Fin m),
      s.pc p = .idle → (stepCfg s (.invoke p o .read)).pc p = .idle) ∧
    (∀ (s : CASSimState m n Val) (p : Fin n) (o : Fin m) (a b : Val) (rest : List (SchedAct m n Val)),
      (∀ act ∈ rest, act.proc = p → act = .advance p) →
      9 ≤ rest.count (.advance p) →
      (execCfg (stepCfg s (.invoke p o (.cas a b))) rest).pc p = .idle) ∧
    IsLinearizable initVal finalState.calls :=
  theorem14_alg1_waitFree_linearizable hn initVal defaultVal sched

/-- Headline bit-width bound (`O(log T + log n + W)`): all register sequence numbers, process
counters, and process IDs stay logarithmically bounded along every execution. -/
theorem alg1_bitWidth_bounds {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (sched : List (SchedAct m n Val)) :
    let s := execCfg (initCfg hn initVal defaultVal) sched
    let T := sched.length
    (∀ o, (s.V o).seq ≤ 2 * T ∧ Nat.log 2 ((s.V o).seq + 1) ≤ Nat.log 2 (T + 1) + 1) ∧
    (∀ o, (s.P o).seq ≤ 2 * T + 2 ∧ Nat.log 2 ((s.P o).seq + 1) ≤ Nat.log 2 (T + 2) + 1) ∧
    (∀ o, (s.P o).cp ≤ T ∧ Nat.log 2 ((s.P o).cp + 1) ≤ Nat.log 2 (T + 1)) ∧
    (∀ p, (s.A p).c ≤ T ∧ (s.R p).c ≤ T ∧ Nat.log 2 ((s.A p).c + 1) ≤ Nat.log 2 (T + 1)) ∧
    (∀ o, Nat.log 2 ((s.P o).pid.val + 1) ≤ Nat.log 2 n) :=
  bitWidth_bounds_exec hn initVal defaultVal false sched

/-- Repaired global `P.seq` invariant (`[E4]`): `P[o].seq ≤ V[o].seq + 2` in every reachable state. -/
theorem alg1_pSeq_invariant {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (sched : List (SchedAct m n Val)) (o : Fin m) :
    ((execCfg (initCfg hn initVal defaultVal) sched).P o).seq ≤
      ((execCfg (initCfg hn initVal defaultVal) sched).V o).seq + 2 :=
  (simInv_exec hn initVal defaultVal false sched).pSeq_le_vSeq_add_two o

/-- Repaired `Lemma 5` (`[P2-1]`): stepping into `.casL20` yields `seq15 - seq15 % 2 ≤ V[o].seq`
and `seq5 + 2 ≤ V[o].seq`. -/
theorem alg1_repaired_lemma5 {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (useStrict : Bool)
    (sched : List (SchedAct m n Val)) :
    ∀ (t : ℕ) (ht : t < sched.length), ∀ p cid o seq5 ci,
      sched[t] = .advance p →
      (∃ seq15 pid15 cp15, (stAt hn initVal defaultVal useStrict sched t).1.pc p =
          .casL16 cid o seq5 ci seq15 pid15 cp15 ∧
          ¬ (seq15 % 2 = 0 ∧ cp15 = ((stAt hn initVal defaultVal useStrict sched t).1.A pid15).c)) ∨
        (∃ seq15 val16, (stAt hn initVal defaultVal useStrict sched t).1.pc p =
          .casL19 cid o seq5 ci seq15 val16) →
      let st' := stAt hn initVal defaultVal useStrict sched (t + 1)
      let seq15 := (st'.2.callHist cid).seq15Read
      seq15 - seq15 % 2 ≤ (st'.1.V o).seq ∧ seq5 + 2 ≤ (st'.1.V o).seq :=
  lemma5_vSeq_ge_after_L15 hn initVal defaultVal useStrict sched

/-- Repaired `Lemma 13` (`[E3]`): under `useStrict = false`, any finished slow-path `CAS` returns
`true` iff it won `vOwner o (seq5 + 2)`. -/
theorem alg1_repaired_lemma13 {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (sched : List (SchedAct m n Val))
    {k : ℕ} (hk : k ≤ sched.length) {i : ℕ}
    (hi : i < (stAt hn initVal defaultVal false sched k).1.calls.length)
    (hci : 1 ≤ ((stAt hn initVal defaultVal false sched k).2.callHist i).ci) :
    let st := stAt hn initVal defaultVal false sched k
    let c := st.1.calls[i]
    let e := st.2.callHist i
    (c.endStep.isSome = true →
      c.ret = some (.casAck (decide (i = st.2.vOwner c.obj (e.seq5 + 2))))) ∧
    (c.ret = some (.casAck true) ↔
      c.endStep.isSome = true ∧ e.seq5 + 2 ≤ (st.1.V c.obj).seq ∧
        i = st.2.vOwner c.obj (e.seq5 + 2)) :=
  cas_ret_true_iff_vOwner hn initVal defaultVal sched hk hi hci

/-- Headline `CN = 1` impossibility for both primitive sets `{read, write, max-write}` and
`{read, write, half-max}` over `Ovens23.DetAlgo`. -/
theorem cn_eq_1_primitives {numObj : ℕ} (First Second : Fin numObj → Type)
    [∀ o, LE (First o)] [∀ o, DecidableRel (· ≤ · : First o → First o → Prop)]
    (htotal : ∀ (o : Fin numObj) (x y : First o), x ≤ y ∨ y ≤ x)
    (init : (o : Fin numObj) → First o × Second o) :
    (∀ A : DetAlgo 2 numObj (fun o => rwMaxWriteObjSpec (First o) (Second o) (init o)) Bool Bool,
      ¬ SolvesWFBinaryConsensus A) ∧
    (∀ A : DetAlgo 2 numObj (fun o => rwHalfMaxObjSpec (First o) (Second o) (init o)) Bool Bool,
      ¬ SolvesWFBinaryConsensus A) :=
  ⟨cn_eq_1_maxWrite First Second htotal init, cn_eq_1_halfMax First Second htotal init⟩

/-- **Herlihy Non-Robustness Separation (`Ovens23.DetAlgo`):** Both `{read, write, max-write}`
and `{read, write, half-max}` have wait-free consensus number `1` (`cn_eq_1_maxWrite`,
`cn_eq_1_halfMax`), yet Algorithm 1 implements wait-free linearizable `CAS` (`theorem14_alg1_waitFree_linearizable`)
which solves wait-free and obstruction-free `n`-process consensus for every `n`. -/
theorem herlihy_nonrobustness_separation (n : ℕ) :
    (∀ A : DetAlgo 2 1 (fun _ => rwMaxWriteObjSpec ℕ ℕ (0, 0)) Bool Bool,
      ¬ SolvesWFBinaryConsensus A) ∧
    (∀ A : DetAlgo 2 1 (fun _ => rwHalfMaxObjSpec ℕ ℕ (0, 0)) Bool Bool,
      ¬ SolvesWFBinaryConsensus A) ∧
    SolvesWFBinaryConsensus (casConsensusAlgo n) ∧
    (casConsensusAlgo n).SolvesOFBinaryConsensus :=
  ⟨cn_eq_1_maxWrite (fun _ => ℕ) (fun _ => ℕ) (fun _ => Nat.le_total) (fun _ => (0, 0)),
   cn_eq_1_halfMax (fun _ => ℕ) (fun _ => ℕ) (fun _ => Nat.le_total) (fun _ => (0, 0)),
   casConsensus_solvesWF n, (casConsensus_solvesWF n).toSolvesOF⟩

private theorem not_linearizable_of_single_false_cas {initVal : Fin 1 → ℕ}
    {calls : List (CallRecord 1 1 ℕ)} {c : CallRecord 1 1 ℕ} {t : ℕ}
    (hcalls : calls = [c]) (hend : c.endStep = some t) (hop : c.op = .cas 0 1)
    (hret : c.ret = some (.casAck false)) (hinit : initVal 0 = 0) :
    ¬ IsLinearizable initVal calls := by
  rintro ⟨w⟩
  obtain ⟨r, hr⟩ := w.all_finished c (by simp [hcalls]) (by simp [hend])
  have hr_eq : r = .casAck false := by
    have h := (w.valid_members _ hr).2 (by simp [hend]); rw [hret] at h; exact (Option.some.inj h).symm
  subst hr_eq
  have hall : ∀ x ∈ w.seq, x.1 = c := fun x hx => by simpa [hcalls] using (w.valid_members x hx).1
  have hw_seq : w.seq = [(c, .casAck false)] := by
    cases hseq : w.seq with
    | nil => rw [hseq] at hr; cases hr
    | cons a tl =>
      cases tl with
      | nil =>
        have ha : (c, .casAck false) = a := List.mem_singleton.mp (by rw [hseq] at hr; exact hr)
        rw [← ha]
      | cons b _ =>
        have hnd := w.nodup_ids; rw [hseq, List.map_cons, List.map_cons, List.nodup_cons] at hnd
        exact False.elim (hnd.1 (by simp [hall a (by simp [hseq]), hall b (by simp [hseq])]))
  have hsv := w.seq_valid; rw [hw_seq] at hsv
  simp [seqCASExec, applyCASStep, casObjSpec, hop, Subsingleton.elim c.obj 0, hinit] at hsv

/-- **Negative Control `[E1]`:** Replacing `≤` with strict `<` on Line 18 (`useStrict = true`)
breaks Herlihy–Wing linearizability of Algorithm 1 on a 1-call execution. -/
theorem strict_lt_not_linearizable :
    let initVal : Fin 1 → ℕ := fun _ => 0
    let sched : List (SchedAct 1 1 ℕ) := [.invoke 0 0 (.cas 0 1)] ++ List.replicate 9 (.advance 0)
    ¬ IsLinearizable initVal (execCfgWith true (initCfg (by decide : 1 ≤ 1) initVal 0) sched).calls := by
  intro initVal sched
  let s := execCfgWith true (initCfg (by decide : 1 ≤ 1) initVal 0) sched
  have hmap : s.calls.map (fun c => (c.endStep, c.op, c.ret)) =
      [(some 9, .cas 0 1, some (.casAck false))] := by decide
  have hlen : s.calls.length = 1 := by
    have := congrArg List.length hmap; simp at this; exact this
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hlen
  rw [hc, List.map_singleton, List.cons.injEq] at hmap
  exact not_linearizable_of_single_false_cas hc (congrArg Prod.fst hmap.1)
    (congrArg (fun x => x.2.1) hmap.1) (congrArg (fun x => x.2.2) hmap.1) rfl

/-- **Negative Control `[E2]`:** Initializing `P.seq` non-zero (`initCfgWithP` with `P[0].seq = 2`)
breaks Herlihy–Wing linearizability of Algorithm 1 on a 1-call execution. -/
theorem nonzero_pSeq_not_linearizable :
    let initVal : Fin 1 → ℕ := fun _ => 0
    let initP : Fin 1 → PReg 1 := fun _ => ⟨2, ⟨0, by decide⟩, 0⟩
    let sched : List (SchedAct 1 1 ℕ) := [.invoke 0 0 (.cas 0 1)] ++ List.replicate 9 (.advance 0)
    ¬ IsLinearizable initVal (execCfgWith false (initCfgWithP initVal 0 initP) sched).calls := by
  intro initVal initP sched
  let s := execCfgWith false (initCfgWithP initVal 0 initP) sched
  have hmap : s.calls.map (fun c => (c.endStep, c.op, c.ret)) =
      [(some 7, .cas 0 1, some (.casAck false))] := by decide
  have hlen : s.calls.length = 1 := by
    have := congrArg List.length hmap; simp at this; exact this
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp hlen
  rw [hc, List.map_singleton, List.cons.injEq] at hmap
  exact not_linearizable_of_single_false_cas hc (congrArg Prod.fst hmap.1)
    (congrArg (fun x => x.2.1) hmap.1) (congrArg (fun x => x.2.2) hmap.1) rfl

end PNP.KhanchandaniW19TwoElemCASAtlas
