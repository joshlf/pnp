/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Qadri16AsyncObjectModelCore
import PNP.Qadri16TraceExtractionCore
import PNP.Qadri16CompositionalCore
import PNP.Qadri16ConsensusReductionCore
import PNP.Qadri16QrTournamentTheorem
import PNP.Qadri16CappedFAITheorem
import PNP.Qadri16QrCoreTheorem
import PNP.Qadri16QrImplementationTheorem
import PNP.Qadri16OmkImplCore
import PNP.Qadri16OmkLinearization
import PNP.Qadri16OmkHierarchyTheorem

/-!
# Atlas: *m-Consensus Objects Are Pretty Powerful* (Qadri 2016)

Entry point to the formalization of
- Ammar Qadri, *"m-Consensus Objects Are Pretty Powerful"*, OPODIS 2016, LIPIcs Vol. 70, Art. 27
  (`https://doi.org/10.4230/LIPIcs.OPODIS.2016.27`);
- Journal version, *"On the viability of the deterministic consensus hierarchy"*, *Theoretical
  Computer Science* 826–827 (2020), pp. 2–11 (`https://doi.org/10.1016/j.tcs.2018.02.004`).

## Module map

| Module | Content |
| --- | --- |
| `Qadri16AsyncObjectModelCore` | object specifications, Herlihy's bound, linearizability, wait-freedom |
| `Qadri16TraceExtractionCore` | execution traces and their step lemmas |
| `Qadri16CompositionalCore` | composition of implementations |
| `Qadri16ConsensusReductionCore` | bounded wait-free composition, consensus reduction |
| `Qadri16QrTournamentTheorem` | Algorithm 1 (Observation 1) and Lemma 2 for `Q_r` |
| `Qadri16CappedFAITheorem` | capped fetch-and-increment from `Q_0` objects |
| `Qadri16QrCoreTheorem` | Algorithm 2 (`Q_r` from `(r + 2)`-consensus) |
| `Qadri16QrImplementationTheorem` | composed `Q_r` implementation and Theorem 13 |
| `Qadri16OmkImplCore` | Algorithm 3 (`O_{m,k}`) and its trace invariant |
| `Qadri16OmkLinearization` | Algorithm 3 is bounded wait-free linearizable; Lemma 14 to Observation 19 |
| `Qadri16OmkHierarchyTheorem` | Theorem 20 and the consensus power of `O_{m,k}` |

## Scope

The Afek–Ellen–Gafni lower bound (that `O_{m,k}` is not implementable from `m`-consensus objects
and registers for some number of processes) comes from a different paper and is not formalized.
-/

set_option autoImplicit false

namespace PNP.Qadri16MConsensusAtlas

open PNP.Ovens23SwapModelCore
open PNP.Qadri16AsyncObjectModelCore
open PNP.Qadri16QrTournamentTheorem
open PNP.Qadri16QrImplementationTheorem
open PNP.Qadri16OmkImplCore
open PNP.Qadri16OmkLinearization
open PNP.Qadri16OmkHierarchyTheorem

/-- **Theorem 13 (Qadri 2016):** for every `r ≥ 1`, `Q_r` has consensus number exactly `r + 2`
and a bounded wait-free linearizable implementation from `M`-consensus objects (`M ≥ r + 2`) and
registers. -/
theorem qadri16_theorem13 (r : ℕ) (hr : 1 ≤ r) :
    (SolvesBoundedWaitFreeConsensus (alg1Consensus r Bool)) ∧
    (∀ (numBase : ℕ) (baseObj : Fin numBase → ObjSpec)
      (SubQ : ObjImpl (r + 2) numBase baseObj (qrObjSpec r (r + 2))),
      (∀ j, IsConsOrReg (r + 1) (baseObj j)) →
      LinearizableImpl SubQ validQrOp → BoundedWaitFreeImpl SubQ validQrOp → False) ∧
    (∀ (n numObj : ℕ) (_hn : r + 3 ≤ n) (obj : Fin numObj → ObjSpec),
      (∀ o, IsQrOrReg r n (obj o)) →
      ∀ (A : DetAlgo n numObj obj Bool Bool),
      (∀ p s o mop, A.nextAct p s = some ⟨o, mop⟩ →
        ∀ h : obj o = qrObjSpec r n, validQrOp p (cast (congrArg ObjSpec.Op h) mop)) →
      ¬ SolvesWaitFreeConsensus A) ∧
    (∀ (M n : ℕ) (_hrM : r + 2 ≤ M),
      (∀ idx, IsConsOrReg M (flatBaseObj (qrFullSubNum r n) (qrFullSubBase r M n) idx)) ∧
      BoundedWaitFreeLinImpl (qrImpl r M n) (validQrOp (n := n)) ∧
      WaitFreeLinImpl (qrImpl r M n) (validQrOp (n := n))) :=
  qr_exact_consensus_number_and_waitfree_impl r hr

/-- **Algorithm 3 (Qadri 2016, Section 4.4):** for `m, k ≥ 1`, Algorithm 3 is a bounded wait-free
linearizable implementation of `O_{m,k}` from `(m + 1)`-consensus objects, registers, `Q_1`
objects, and a `(k - 1)`-capped counter. -/
theorem qadri16_algorithm3 {m k n : ℕ} {V : Type} (hm : 0 < m) (hk : 0 < k) :
    BoundedWaitFreeLinImpl (omkImplCore m k n V) (fun _ _ => True) :=
  omkImplCore_boundedWaitFreeLinImpl hm hk

/-- **Theorem 20 (Qadri 2016):** for `m ≥ 2` and `k ≥ 1`, `O_{m,k}` has a bounded wait-free (hence
wait-free) linearizable implementation from `(m + 1)`-consensus objects and registers only. -/
theorem qadri16_theorem20 {m k n : ℕ} {V : Type} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    (∀ idx, IsConsOrReg (m + 1) (flatBaseObj (omkSubNum m k n) (omkSubBase m k n V) idx)) ∧
    BoundedWaitFreeLinImpl (omkImpl m k n V) (fun _ _ => True) ∧
    WaitFreeLinImpl (omkImpl m k n V) (fun _ _ => True) :=
  omk_waitfree_impl_from_m_succ_consensus hm hk

/-- **Consensus power of `O_{m,k}`:** for `m ≥ 2` and `k ≥ 1`, `O_{m,k}` solves bounded wait-free
consensus for `m` processes, and `O_{m,k}` objects with registers cannot solve wait-free binary
consensus for `m + 2` or more processes. -/
theorem qadri16_omk_consensus_power {m k : ℕ} {V : Type} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    SolvesBoundedWaitFreeConsensus (omkConsensusAlgo m k V) ∧
    ∀ (n numObj : ℕ), m + 2 ≤ n → ∀ (obj : Fin numObj → ObjSpec), (∀ o, IsOmkOrReg m k V (obj o)) →
      ∀ A : DetAlgo n numObj obj Bool Bool, ¬ SolvesWaitFreeConsensus A :=
  omk_consensus_power hm hk

/-- **Corollaries 15–16 (Qadri 2016):** in every execution of Algorithm 3, counter steps follow every
fill, the `j`-th winning `compete` fills `position[j]`, and positions fill in increasing order. -/
theorem qadri16_cor15_cor16 {m k n : ℕ} {V : Type} (hm : 0 < m) (hk : 0 < k)
    (sched : List (ImplAction n (omkObjSpec m k V)))
    (hs : ValidSched (omkImplCore m k n V) (fun _ _ => True) sched) :
    let st := execTrace (omkImplCore m k n V) sched
    ((omkFais st ≠ [] → (omkFills st).length = k * m) ∧
      ∀ f ∈ omkFills st, ∀ a ∈ omkFais st, f.t < a.t) ∧
    (omkFills st).map OmkFill.j = List.range (omkFills st).length :=
  ⟨omk_cor15 hm hk sched hs, (omk_cor16 hm hk sched hs).1⟩

/-- **Observations 17–18 (Qadri 2016):** the `i`-th counter step receives `min (i + 1) k`, and every
proposal to `cons[g]` returns the decision of `cons[g]`. -/
theorem qadri16_obs17_obs18 {m k n : ℕ} {V : Type} (hm : 0 < m) (hk : 0 < k)
    (sched : List (ImplAction n (omkObjSpec m k V)))
    (hs : ValidSched (omkImplCore m k n V) (fun _ _ => True) sched) :
    let st := execTrace (omkImplCore m k n V) sched
    (∀ i (a : OmkFai n V), (omkFais st)[i]? = some a → a.x = min (i + 1) k) ∧
    ∀ g, ∀ x ∈ omkProps st g, ∃ d, omkDecision st g = some d ∧ x.resp = some d :=
  ⟨omk_obs17 hm hk sched hs, omk_obs18 hm hk sched hs⟩

end PNP.Qadri16MConsensusAtlas
