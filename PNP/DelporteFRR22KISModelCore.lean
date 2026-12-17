/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic

/-!
# Crash-Prone Asynchronous Read/Write Model and `k`-Immediate Snapshot (Delporte et al. 2022)

Foundational specifications, combinatorial snapshot properties, and operational crash-prone
asynchronous Single-Writer Multi-Reader (`CARW_{n,t}`) execution semantics for:
- Carole Delporte, Hugues Fauconnier, Sergio Rajsbaum, and Michel Raynal,
  *"$t$-Resilient $k$-Immediate Snapshot and its Relation with Agreement Problems"*
  (`arXiv:2010.00096v1`), published as *"Distributed computability: Relating $k$-immediate
  snapshot and $x$-set agreement"*, *Information and Computation* **285**, Art. 104815, 2022,
  `doi:10.1016/j.ic.2021.104815` (and *SIROCCO 2016*, `doi:10.1007/978-3-319-48314-6_12`;
  *SSS 2020*, `doi:10.1007/978-3-030-64348-5_8`).

## Main Contents

1. **Abstract `IS`, `k`-IS, `x`-SA, and Consensus Specifications (`Sections 2.2, 2.3, 3.1`):**
   - `KISRun`, `IsValidIS`, `IsValidKIS`, `immediacy_iff_immediacySymm`, `XSARun`, `ConsAgreement`.
   - **Theorem 1** (`theorem1_minView_property`, `theorem1_nonvacuous`): Smallest-view structural
     lemma (`|S| = ℓ ≥ n - k`, every process in `S` obtains `min_view` or crashes inside `k`-IS,
     and all returned views contain `min_view`).
   - **Monotonicity Lemma** (`monotonicity_tIS_to_kIS`): `t ≤ k → IsValidKIS t r → IsValidKIS k r`.
2. **Operational `CARW_{n,t}[Oracles]` Asynchronous SWMR + Oracle Execution Semantics (`Section 2.1`):**
   - `CARWAlgo`, `CARWConfig`, `StepEvent`, `OracleSpec`, `stepConfig`, `applySched`, `InfRun`,
     `FairOn`, `ImplementsKIS`, `SolvesXSetAgree`, `SolvesConsensus`.
   - **Theorem 2** (`theorem2_k_lt_t_impossible`, `theorem2_cons_k_lt_t_impossible`): Impossibility
     of `k`-IS in `CARW_{n,t}[k < t]` (even enriched with Consensus oracles).
-/

set_option autoImplicit false

namespace PNP.DelporteFRR22KISModelCore

/-! ## Section 1: Abstract `k`-IS, `x`-SA, and Consensus Specifications -/

/-- Outcome record of a one-shot `IS` or `k`-IS object over `n` processes (`Fin n`) and input
value type `V`: `invoked i = some v` records that process `i` invoked `write_snapshot(v)`, and
`view i = some S` records that process `i` returned view `S`. -/
structure KISRun (n : ℕ) (V : Type) where
  -- Input value passed by process `i` when invoking the object, or `none` if never invoked.
  invoked : Fin n → Option V
  -- View returned to process `i`, or `none` if `i` crashed before returning or never invoked.
  view : Fin n → Option (Finset (Fin n × V))

/-- A process returns a view only if it invoked the object. -/
def KISRun.InvokedBeforeReturn {n : ℕ} {V : Type} (r : KISRun n V) : Prop :=
  ∀ i S, r.view i = some S → (r.invoked i).isSome

/-- **Self-inclusion (`Section 2.2`):** Any returned view contains the caller's own `(i, v)` pair. -/
def KISRun.SelfInclusion {n : ℕ} {V : Type} (r : KISRun n V) : Prop :=
  ∀ i v S, r.invoked i = some v → r.view i = some S → (i, v) ∈ S

/-- **Validity (`Section 2.2`):** Every pair `(j, v)` in any returned view came from an invocation
`write_snapshot(v)` by process `j`. -/
def KISRun.Validity {n : ℕ} {V : Type} (r : KISRun n V) : Prop :=
  ∀ i S j v, r.view i = some S → (j, v) ∈ S → r.invoked j = some v

/-- **Containment (`Section 2.2`):** Any two returned views are comparable by set inclusion. -/
def KISRun.Containment {n : ℕ} {V : Type} (r : KISRun n V) : Prop :=
  ∀ i j Si Sj, r.view i = some Si → r.view j = some Sj → Si ⊆ Sj ∨ Sj ⊆ Si

/-- **Immediacy (`Section 2.2`):** If `(i, v) ∈ view_j` and process `i` returns `view_i`, then
`view_i ⊆ view_j`. -/
def KISRun.Immediacy {n : ℕ} {V : Type} (r : KISRun n V) : Prop :=
  ∀ i j Si Sj v, r.view i = some Si → r.view j = some Sj → (i, v) ∈ Sj → Si ⊆ Sj

/-- Symmetric formulation of Immediacy (`Section 2.2`, footnote 1): if `i` appears in `view_j` and
`j` appears in `view_i`, then `view_i = view_j`. -/
def KISRun.ImmediacySymm {n : ℕ} {V : Type} (r : KISRun n V) : Prop :=
  ∀ i j Si Sj vi vj, r.view i = some Si → r.view j = some Sj →
    (i, vi) ∈ Sj → (j, vj) ∈ Si → Si = Sj

/-- **Output size (`Section 3.1`):** Every returned view of a `k`-IS object contains at least
`n - k` pairs. -/
def KISRun.OutputSize {n : ℕ} {V : Type} (k : ℕ) (r : KISRun n V) : Prop :=
  ∀ i S, r.view i = some S → n - k ≤ S.card

/-- **Termination (`Section 2.2`):** Every process in `correct` that invoked the object receives
a returned view. -/
def KISRun.Termination {n : ℕ} {V : Type} (correct : Finset (Fin n)) (r : KISRun n V) : Prop :=
  ∀ i ∈ correct, (r.invoked i).isSome → (r.view i).isSome

/-- Combined safety predicate for a one-shot Immediate Snapshot (`IS`) run. -/
def IsValidIS {n : ℕ} {V : Type} (r : KISRun n V) : Prop :=
  r.InvokedBeforeReturn ∧ r.SelfInclusion ∧ r.Validity ∧ r.Containment ∧ r.Immediacy

/-- Combined safety predicate for a one-shot `k`-Immediate Snapshot (`k`-IS) run. -/
def IsValidKIS {n : ℕ} {V : Type} (k : ℕ) (r : KISRun n V) : Prop :=
  IsValidIS r ∧ r.OutputSize k

/-- **Monotonicity Lemma (`t ≤ k ⇒ t-IS → k-IS`):** Every valid `t`-IS run is automatically a valid
`k`-IS run whenever `t ≤ k`, because `n - k ≤ n - t ≤ |view|`. -/
theorem monotonicity_tIS_to_kIS {n t k : ℕ} {V : Type} {r : KISRun n V}
    (htk : t ≤ k) (hValid : IsValidKIS t r) : IsValidKIS k r := by
  refine ⟨hValid.1, ?_⟩
  intro i S hS
  have h1 : n - t ≤ S.card := hValid.2 i S hS
  omega

/-- Equivalence between `Immediacy` and its symmetric footnote formulation (`Section 2.2`, footnote 1)
assuming `InvokedBeforeReturn`, `SelfInclusion`, and `Containment`. -/
theorem immediacy_iff_immediacySymm {n : ℕ} {V : Type} {r : KISRun n V}
    (hInv : r.InvokedBeforeReturn) (hSelf : r.SelfInclusion) (hCont : r.Containment) :
    r.Immediacy ↔ r.ImmediacySymm := by
  constructor
  · intro hImm i j Si Sj vi vj hSi hSj hi hj
    exact Finset.Subset.antisymm (hImm i j Si Sj vi hSi hSj hi) (hImm j i Sj Si vj hSj hSi hj)
  · intro hSymm i j Si Sj v hSi hSj hi
    rcases hCont i j Si Sj hSi hSj with hSub | hSup
    · exact hSub
    · obtain ⟨vj, hvj⟩ := Option.isSome_iff_exists.mp (hInv j Sj hSj)
      have hjSj : (j, vj) ∈ Sj := hSelf j vj Sj hvj hSj
      have hjSi : (j, vj) ∈ Si := hSup hjSj
      exact (hSymm i j Si Sj v vj hSi hSj hi hjSi).subset

/-- Process-identifier projection of a snapshot view `S`. -/
def viewPids {n : ℕ} {V : Type} (S : Finset (Fin n × V)) : Finset (Fin n) :=
  S.image Prod.fst

/-- Under `Validity`, each process identifier appears at most once in any returned view, so
`(viewPids S).card = S.card`. -/
theorem viewPids_card_eq {n : ℕ} {V : Type} {r : KISRun n V} (hVal : r.Validity)
    {i : Fin n} {S : Finset (Fin n × V)} (hS : r.view i = some S) :
    (viewPids S).card = S.card := by
  apply Finset.card_image_of_injOn
  intro p1 hp1 p2 hp2 hFst
  rcases p1 with ⟨j1, v1⟩
  rcases p2 with ⟨j2, v2⟩
  dsimp at hFst
  subst hFst
  have h1 := hVal i S j1 v1 hS hp1
  have h2 := hVal i S j1 v2 hS hp2
  rw [h1] at h2
  cases h2
  rfl

private theorem exists_min_card_view_aux {n : ℕ} {V : Type} (r : KISRun n V) :
    ∀ (m : ℕ), m ≤ n →
      (∃ i : Fin n, i.val < m ∧ ∃ S, r.view i = some S) →
      ∃ i0 : Fin n, ∃ minV, r.view i0 = some minV ∧
        ∀ j : Fin n, j.val < m → ∀ Vj, r.view j = some Vj → minV.card ≤ Vj.card
  | 0, _, ⟨i, hi, _⟩ => by omega
  | m + 1, hm, hEx => by
      by_cases hPrev : ∃ i : Fin n, i.val < m ∧ ∃ S, r.view i = some S
      · obtain ⟨i0, minV, h0, hMin0⟩ := exists_min_card_view_aux r m (by omega) hPrev
        let last : Fin n := ⟨m, hm⟩
        cases hLast : r.view last with
        | none =>
            refine ⟨i0, minV, h0, ?_⟩
            intro j hj Vj hVj
            by_cases hEq : j.val = m
            · have : j = last := Fin.ext hEq
              rw [this, hLast] at hVj
              cases hVj
            · exact hMin0 j (by omega) Vj hVj
        | some Slast =>
            by_cases hCmp : Slast.card ≤ minV.card
            · refine ⟨last, Slast, hLast, ?_⟩
              intro j hj Vj hVj
              by_cases hEq : j.val = m
              · have : j = last := Fin.ext hEq
                rw [this, hLast] at hVj
                cases hVj
                exact le_rfl
              · exact le_trans hCmp (hMin0 j (by omega) Vj hVj)
            · refine ⟨i0, minV, h0, ?_⟩
              intro j hj Vj hVj
              by_cases hEq : j.val = m
              · have : j = last := Fin.ext hEq
                rw [this, hLast] at hVj
                cases hVj
                omega
              · exact hMin0 j (by omega) Vj hVj
      · obtain ⟨i, hi, S, hS⟩ := hEx
        have him : i.val = m := by
          by_contra hne
          exact hPrev ⟨i, by omega, S, hS⟩
        refine ⟨i, S, hS, ?_⟩
        intro j hj Vj hVj
        have hjm : j.val = m := by
          by_contra hne
          exact hPrev ⟨j, by omega, Vj, hVj⟩
        have : j = i := Fin.ext (by omega)
        rw [this, hS] at hVj
        cases hVj
        exact le_rfl

/-- **Theorem 1 (`Section 3.1`):** In any valid `k`-IS run where at least one process returns a
view, let `minView` be a returned view of minimum size `ℓ = minView.card ≥ n - k`. There exists a
process set `S` of cardinality `ℓ` such that every `p ∈ S` invoked `write_snapshot_k` and either
obtained `minView` or crashed before returning, while every returned view contains `minView`. -/
theorem theorem1_minView_property {n k : ℕ} {V : Type} {r : KISRun n V}
    (hValid : IsValidKIS k r) (hSome : ∃ i S, r.view i = some S) :
    ∃ minView : Finset (Fin n × V), ∃ S : Finset (Fin n),
      (∃ i, r.view i = some minView) ∧
      n - k ≤ minView.card ∧
      S.card = minView.card ∧
      (∀ p ∈ S, (r.invoked p).isSome ∧ (r.view p = some minView ∨ r.view p = none)) ∧
      (∀ j Vj, r.view j = some Vj → minView ⊆ Vj) := by
  obtain ⟨i, Si, hSi⟩ := hSome
  obtain ⟨i0, minView, hMin0, hMinCard⟩ :=
    exists_min_card_view_aux r n le_rfl ⟨i, i.isLt, Si, hSi⟩
  have hCardAll : ∀ j Vj, r.view j = some Vj → minView.card ≤ Vj.card :=
    fun j Vj hVj => hMinCard j j.isLt Vj hVj
  have hSubAll : ∀ j Vj, r.view j = some Vj → minView ⊆ Vj := by
    intro j Vj hVj
    rcases hValid.1.2.2.2.1 i0 j minView Vj hMin0 hVj with hSub | hSup
    · exact hSub
    · have hEqCard : minView.card = Vj.card :=
        le_antisymm (hCardAll j Vj hVj) (Finset.card_le_card hSup)
      exact (Finset.eq_of_subset_of_card_le hSup (le_of_eq hEqCard)).symm.subset
  refine ⟨minView, viewPids minView, ⟨i0, hMin0⟩, hValid.2 i0 minView hMin0,
    viewPids_card_eq hValid.1.2.2.1 hMin0, ?_, hSubAll⟩
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨⟨q, v⟩, hqv, hFst⟩
  dsimp at hFst
  subst hFst
  have hInv : (r.invoked q).isSome := by
    rw [hValid.1.2.2.1 i0 minView q v hMin0 hqv]
    rfl
  refine ⟨hInv, ?_⟩
  cases hvp : r.view q with
  | none => exact Or.inr rfl
  | some Vq =>
      left
      have hImm := hValid.1.2.2.2.2 q i0 Vq minView v hvp hMin0 hqv
      have hEq : Vq = minView :=
        Finset.eq_of_subset_of_card_le hImm (hCardAll q Vq hvp)
      rw [hEq]

/-- Non-vacuous form of **Theorem 1** under `1 ≤ n - t` and `t ≤ k` when all `correct` processes
(`|correct| ≥ n - t`) invoke `write_snapshot_k` and terminate. -/
theorem theorem1_nonvacuous {n t k : ℕ} {V : Type} {r : KISRun n V}
    {correct : Finset (Fin n)} (hValid : IsValidKIS k r)
    (_htk : t ≤ k) (hNonVac : 1 ≤ n - t) (hCorrCard : n - t ≤ correct.card)
    (hInv : ∀ i ∈ correct, (r.invoked i).isSome)
    (hTerm : r.Termination correct) :
    ∃ minView : Finset (Fin n × V), ∃ S : Finset (Fin n),
      (∃ i, r.view i = some minView) ∧
      n - k ≤ minView.card ∧
      S.card = minView.card ∧
      (∀ p ∈ S, (r.invoked p).isSome ∧ (r.view p = some minView ∨ r.view p = none)) ∧
      (∀ j Vj, r.view j = some Vj → minView ⊆ Vj) := by
  have hCardPos : 0 < correct.card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hCardPos
  obtain ⟨Si, hSi⟩ := Option.isSome_iff_exists.mp (hTerm i hi (hInv i hi))
  exact theorem1_minView_property hValid ⟨i, Si, hSi⟩

/-- Outcome record of a one-shot `x`-set agreement (`x`-SA) execution. -/
structure XSARun (n : ℕ) (V : Type) where
  -- Input value proposed by process `i`, or `none` if `i` never invoked `propose`.
  invoked : Fin n → Option V
  -- Value decided by process `i`, or `none` if `i` crashed before deciding or never invoked.
  decided : Fin n → Option V

/-- **Validity (`Section 2.3`):** Every decided value was proposed by some process. -/
def XSARun.Validity {n : ℕ} {V : Type} (r : XSARun n V) : Prop :=
  ∀ i v, r.decided i = some v → ∃ j, r.invoked j = some v

/-- **`x`-Agreement (`Section 2.3`):** All decided values lie in some finite set of size `≤ x`. -/
def XSARun.Agreement {n : ℕ} {V : Type} (x : ℕ) (r : XSARun n V) : Prop :=
  ∃ S : Finset V, S.card ≤ x ∧ ∀ i v, r.decided i = some v → v ∈ S

/-- Pairwise consensus agreement (`x = 1`): any two decided values coincide. -/
def XSARun.ConsAgreement {n : ℕ} {V : Type} (r : XSARun n V) : Prop :=
  ∀ i j vi vj, r.decided i = some vi → r.decided j = some vj → vi = vj

/-- Pairwise consensus agreement is equivalent to `1`-set agreement. -/
theorem consAgreement_iff_agreement_one {n : ℕ} {V : Type} (r : XSARun n V) :
    r.ConsAgreement ↔ r.Agreement 1 := by
  constructor
  · intro hCons
    by_cases hEx : ∃ i v, r.decided i = some v
    · obtain ⟨i0, v0, h0⟩ := hEx
      refine ⟨{v0}, by simp, ?_⟩
      intro i v hi
      simp only [Finset.mem_singleton]
      exact hCons i i0 v v0 hi h0
    · refine ⟨∅, by simp, ?_⟩
      intro i v hi
      exfalso
      exact hEx ⟨i, v, hi⟩
  · intro ⟨S, hCard, hMem⟩ i j vi vj hi hj
    have hvi : vi ∈ S := hMem i vi hi
    have hvj : vj ∈ S := hMem j vj hj
    have hPos : 0 < S.card := Finset.card_pos.mpr ⟨vi, hvi⟩
    have hEq1 : S.card = 1 := le_antisymm hCard hPos
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hEq1
    rw [hw, Finset.mem_singleton] at hvi hvj
    rw [hvi, hvj]

/-! ## Section 2: `CARW_{n,t}[Oracles]` Operational Asynchronous SWMR Model -/

/-- Single-Writer Multi-Reader (`SWMR`) shared memory: register `(r, p)` can be written only by
process `p` and read by any process. -/
abbrev SWMRMem (n : ℕ) (RId RVal : Type) := RId → Fin n → RVal

/-- Atomic action issued by an active process in `CARW_{n,t}[Oracles]`. -/
inductive Action (n : ℕ) (RId RVal OId : Type) (OIn OOut : OId → Type) (State Out : Type) where
  -- Atomic read of SWMR register `(r, target)`.
  | readSWMR (r : RId) (target : Fin n) (cont : RVal → State)
  -- Atomic write to the caller's own SWMR register `(r, self)`.
  | writeSWMR (r : RId) (val : RVal) (next : State)
  -- One-shot invocation of shared oracle `oid` with argument `arg`.
  | invokeOracle (oid : OId) (arg : OIn oid) (cont : OOut oid → State)
  -- Record write-once output decision `out` and transition to `next`.
  | decide (out : Out) (next : State)
  -- Local computation transition (no shared-memory or oracle access).
  | localStep (next : State)
  -- Terminal idle state after finishing execution.
  | done

/-- Deterministic `n`-process asynchronous algorithm over SWMR registers `RId → Fin n → RVal` and
shared oracle objects `OId`. Notice `initMem` is independent of process inputs `In`. -/
structure CARWAlgo (n : ℕ) (RId RVal OId : Type) (OIn OOut : OId → Type) (State In Out : Type) where
  -- Input-independent initial value of every SWMR register.
  initMem : RId → Fin n → RVal
  -- Initial local state of process `p` given its private input.
  init : Fin n → In → State
  -- Next atomic action of process `p` in local state `s`.
  step : Fin n → State → Action n RId RVal OId OIn OOut State Out

/-- Write-once output register combinator. -/
def writeOnce {Out : Type} (cur : Option Out) (out : Out) : Option Out :=
  match cur with
  | some old => some old
  | none => some out

/-- Write-once preserves any previously decided value. -/
@[simp] theorem writeOnce_some {Out : Type} (old out : Out) :
    writeOnce (some old) out = some old := rfl

/-- Write-once records a newly decided value when previously `none`. -/
@[simp] theorem writeOnce_none {Out : Type} (out : Out) :
    writeOnce none out = some out := rfl

/-- Runtime status of a process inside a `CARWConfig`. -/
inductive ProcStatus (OId : Type) (OIn OOut : OId → Type) (State : Type) where
  -- Ready to execute its next local step in `State`.
  | running (s : State)
  -- Blocked inside one-shot oracle `oid` awaiting response.
  | waiting (oid : OId) (arg : OIn oid) (cont : OOut oid → State)
  -- Completed execution.
  | halted

/-- Per-object state tracking which processes invoked an oracle and what responses were returned. -/
structure OracleState (n : ℕ) (OInTy OOutTy : Type) where
  -- Value passed by process `p` when invoking the oracle.
  invoked : Fin n → Option OInTy
  -- Response delivered to process `p`, if any.
  resp : Fin n → Option OOutTy

/-- Empty initial state of a shared one-shot oracle object. -/
def OracleState.empty (n : ℕ) (OInTy OOutTy : Type) : OracleState n OInTy OOutTy where
  invoked := fun _ => none
  resp := fun _ => none

/-- Record an invocation `(p, arg)` in an `OracleState`. -/
def OracleState.withInvoked {n : ℕ} {OInTy OOutTy : Type}
    (os : OracleState n OInTy OOutTy) (p : Fin n) (arg : OInTy) :
    OracleState n OInTy OOutTy where
  invoked := fun q => if q = p then some arg else os.invoked q
  resp := os.resp

/-- Record a response `out` for process `p` in an `OracleState`. -/
def OracleState.withResp {n : ℕ} {OInTy OOutTy : Type}
    (os : OracleState n OInTy OOutTy) (p : Fin n) (out : OOutTy) :
    OracleState n OInTy OOutTy where
  invoked := os.invoked
  resp := fun q => if q = p then some out else os.resp q

/-- Global system configuration of `CARW_{n,t}[Oracles]`. -/
structure CARWConfig (n : ℕ) (RId RVal OId : Type) (OIn OOut : OId → Type)
    (State Out : Type) where
  -- SWMR register memory.
  mem : SWMRMem n RId RVal
  -- Per-process runtime status.
  proc : Fin n → ProcStatus OId OIn OOut State
  -- Per-process write-once decision register.
  decided : Fin n → Option Out
  -- Per-object oracle history.
  oracle : (oid : OId) → OracleState n (OIn oid) (OOut oid)

/-- Initial configuration for algorithm `A` on input assignment `inp : Fin n → In`. -/
def initCARWConfig {n : ℕ} {RId RVal OId : Type} {OIn OOut : OId → Type} {State In Out : Type}
    (A : CARWAlgo n RId RVal OId OIn OOut State In Out) (inp : Fin n → In) :
    CARWConfig n RId RVal OId OIn OOut State Out where
  mem := A.initMem
  proc := fun p => .running (A.init p (inp p))
  decided := fun _ => none
  oracle := fun oid => OracleState.empty n (OIn oid) (OOut oid)

/-- Atomic schedule event: either a process step `procStep p` or an oracle response
`oracleStep oid p out`. -/
inductive StepEvent (n : ℕ) (OId : Type) (OOut : OId → Type) where
  -- Process `p` takes its next atomic step (if running; no-op if waiting/halted).
  | procStep (p : Fin n)
  -- Oracle `oid` delivers response `out` to waiting process `p`.
  | oracleStep (oid : OId) (p : Fin n) (out : OOut oid)

/-- Safety, invariant preservation, and progress contract for a family of one-shot oracle
objects. -/
structure OracleSpec (n : ℕ) (OId : Type) (OIn OOut : OId → Type) where
  -- Reachable invariant maintained by every valid invocation and response.
  Inv : (oid : OId) → OracleState n (OIn oid) (OOut oid) → Prop
  -- Initial empty state satisfies `Inv`.
  init_inv : ∀ oid, Inv oid (OracleState.empty n (OIn oid) (OOut oid))
  -- Fresh invocation preserves `Inv`.
  invoke_inv : ∀ oid os p arg, Inv oid os → os.invoked p = none →
    Inv oid (os.withInvoked p arg)
  -- Safety condition allowing `oracleStep oid p out`.
  Allowed : (oid : OId) → OracleState n (OIn oid) (OOut oid) → Fin n → OOut oid → Prop
  -- Allowed responses preserve `Inv`.
  allowed_inv : ∀ oid os p out, Inv oid os → Allowed oid os p out →
    Inv oid (os.withResp p out)
  -- Progress condition guaranteeing a waiting process `p` can receive a response.
  ReadyToRespond : (oid : OId) → OracleState n (OIn oid) (OOut oid) → Fin n → Prop
  -- Whenever `Inv` and `ReadyToRespond` hold, some `out` satisfies `Allowed`.
  exists_allowed : ∀ oid os p, Inv oid os → ReadyToRespond oid os p →
    ∃ out, Allowed oid os p out

/-- Empty oracle specification for pure SWMR (`OId = Empty`) executions. -/
def emptyOracleSpec (n : ℕ) : OracleSpec n Empty Empty.elim Empty.elim where
  Inv oid _ := Empty.elim oid
  init_inv oid := Empty.elim oid
  invoke_inv oid _ _ _ := Empty.elim oid
  Allowed oid _ _ _ := Empty.elim oid
  allowed_inv oid _ _ _ := Empty.elim oid
  ReadyToRespond oid _ _ := Empty.elim oid
  exists_allowed oid _ _ _ := Empty.elim oid

/-- Convert a `k`-IS `OracleState` into an abstract `KISRun`. -/
def OracleState.toKISRun {n : ℕ} {V : Type}
    (os : OracleState n V (Finset (Fin n × V))) : KISRun n V where
  invoked := os.invoked
  view := os.resp

private theorem kis_withInvoked_valid {n k : ℕ} {V : Type}
    {os : OracleState n V (Finset (Fin n × V))}
    (hValid : IsValidKIS k os.toKISRun) {p : Fin n} (hpNone : os.invoked p = none) (arg : V) :
    IsValidKIS k (os.withInvoked p arg).toKISRun := by
  refine ⟨⟨?_, ?_, ?_, hValid.1.2.2.2.1, hValid.1.2.2.2.2⟩, hValid.2⟩
  · intro i S hS
    have hInv := hValid.1.1 i S hS
    have hNe : i ≠ p := by
      intro hEq
      subst hEq
      simp [OracleState.toKISRun, hpNone] at hInv
    simpa [OracleState.toKISRun, OracleState.withInvoked, hNe] using hInv
  · intro i v S hi hS
    have hInv := hValid.1.1 i S hS
    have hNe : i ≠ p := by
      intro hEq
      subst hEq
      simp [OracleState.toKISRun, hpNone] at hInv
    have hi' : os.invoked i = some v := by
      simpa [OracleState.toKISRun, OracleState.withInvoked, hNe] using hi
    exact hValid.1.2.1 i v S hi' hS
  · intro i S j v hS hj
    have hjOld : os.invoked j = some v := hValid.1.2.2.1 i S j v hS hj
    have hNe : j ≠ p := by
      intro hEq
      subst hEq
      rw [hpNone] at hjOld
      cases hjOld
    simpa [OracleState.toKISRun, OracleState.withInvoked, hNe] using hjOld

private theorem kis_exists_allowed_aux {n k : ℕ} {V : Type}
    {os : OracleState n V (Finset (Fin n × V))}
    (hValid : IsValidKIS k os.toKISRun) {p : Fin n}
    (hpInv : (os.invoked p).isSome) (hpNone : os.resp p = none)
    (hCard : n - k ≤ (Finset.univ.filter fun j => (os.invoked j).isSome).card) :
    ∃ out : Finset (Fin n × V), IsValidKIS k (os.withResp p out).toKISRun := by
  classical
  obtain ⟨vp, hvp⟩ := Option.isSome_iff_exists.mp hpInv
  have hSubInv : ∀ (out : Finset (Fin n × V)),
      (∀ q S, os.resp q = some S →
        (∀ x ∈ S, ∃ j v, x = (j, v) ∧ os.invoked j = some v)) →
      True := fun _ _ => trivial
  by_cases hExView : ∃ q S, os.resp q = some S ∧ (p, vp) ∈ S
  · -- Pick the smallest returned view containing `(p, vp)`.
    let rMin : KISRun n V :=
      { invoked := os.invoked
        view := fun q => match os.resp q with
          | some S => if (p, vp) ∈ S then some S else none
          | none => none }
    have hSome : ∃ q : Fin n, q.val < n ∧ ∃ S, rMin.view q = some S := by
      obtain ⟨q, S, hq, hpq⟩ := hExView
      exact ⟨q, q.isLt, S, by simp [rMin, hq, hpq]⟩
    obtain ⟨q0, minS, hq0, hMinCard⟩ := exists_min_card_view_aux rMin n le_rfl hSome
    have hq0Spec : os.resp q0 = some minS ∧ (p, vp) ∈ minS := by
      cases hResp : os.resp q0 with
      | none => simp [rMin, hResp] at hq0
      | some S =>
          by_cases hpS : (p, vp) ∈ S
          · simp [rMin, hResp, hpS] at hq0
            subst hq0
            exact ⟨rfl, hpS⟩
          · simp [rMin, hResp, hpS] at hq0
    refine ⟨minS, ?_⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i S hS
      by_cases hi : i = p
      · subst hi; exact hpInv
      · simp [OracleState.toKISRun, OracleState.withResp, hi] at hS
        exact hValid.1.1 i S hS
    · intro i v S hi hS
      by_cases hiEq : i = p
      · subst hiEq
        simp only [OracleState.toKISRun, OracleState.withResp, ↓reduceIte] at hS
        obtain rfl : minS = S := Option.some.inj hS
        simp only [OracleState.toKISRun, OracleState.withResp] at hi
        rw [hvp] at hi
        cases hi
        exact hq0Spec.2
      · simp only [OracleState.toKISRun, OracleState.withResp, hiEq, ↓reduceIte] at hS
        exact hValid.1.2.1 i v S hi hS
    · intro i S j v hS hj
      by_cases hiEq : i = p
      · subst hiEq
        simp only [OracleState.toKISRun, OracleState.withResp, ↓reduceIte] at hS
        cases hS
        exact hValid.1.2.2.1 q0 minS j v hq0Spec.1 hj
      · simp only [OracleState.toKISRun, OracleState.withResp, hiEq, ↓reduceIte] at hS
        exact hValid.1.2.2.1 i S j v hS hj
    · intro i j Si Sj hSi hSj
      by_cases hiEq : i = p <;> by_cases hjEq : j = p
      · subst hiEq; subst hjEq
        simp only [OracleState.toKISRun, OracleState.withResp, ↓reduceIte] at hSi hSj
        cases hSi; cases hSj; exact Or.inl Finset.Subset.rfl
      · subst hiEq
        simp only [OracleState.toKISRun, OracleState.withResp, ↓reduceIte] at hSi
        simp only [OracleState.toKISRun, OracleState.withResp, hjEq, ↓reduceIte] at hSj
        cases hSi
        exact hValid.1.2.2.2.1 q0 j minS Sj hq0Spec.1 hSj
      · subst hjEq
        simp only [OracleState.toKISRun, OracleState.withResp, hiEq, ↓reduceIte] at hSi
        simp only [OracleState.toKISRun, OracleState.withResp, ↓reduceIte] at hSj
        cases hSj
        exact hValid.1.2.2.2.1 i q0 Si minS hSi hq0Spec.1
      · simp only [OracleState.toKISRun, OracleState.withResp, hiEq, hjEq, ↓reduceIte] at hSi hSj
        exact hValid.1.2.2.2.1 i j Si Sj hSi hSj
    · intro i j Si Sj v hSi hSj hiInSj
      by_cases hiEq : i = p <;> by_cases hjEq : j = p
      · subst hiEq; subst hjEq
        simp only [OracleState.toKISRun, OracleState.withResp, ↓reduceIte] at hSi hSj
        obtain rfl : minS = Si := Option.some.inj hSi
        obtain rfl : minS = Sj := Option.some.inj hSj
        exact Finset.Subset.rfl
      · subst hiEq
        simp only [OracleState.toKISRun, OracleState.withResp, ↓reduceIte] at hSi
        simp only [OracleState.toKISRun, OracleState.withResp, hjEq, ↓reduceIte] at hSj
        cases hSi
        have hvEq : v = vp := by
          have hv1 := hValid.1.2.2.1 j Sj i v hSj hiInSj
          dsimp only [OracleState.toKISRun] at hv1
          rw [hvp] at hv1
          exact Option.some.inj hv1.symm
        subst hvEq
        have hrMinj : rMin.view j = some Sj := by simp [rMin, hSj, hiInSj]
        have hCardLe : minS.card ≤ Sj.card := hMinCard j j.isLt Sj hrMinj
        rcases hValid.1.2.2.2.1 q0 j minS Sj hq0Spec.1 hSj with hSub | hSup
        · exact hSub
        · exact (Finset.eq_of_subset_of_card_le hSup hCardLe).symm.subset
      · subst hjEq
        simp only [OracleState.toKISRun, OracleState.withResp, hiEq, ↓reduceIte] at hSi
        simp only [OracleState.toKISRun, OracleState.withResp, ↓reduceIte] at hSj
        cases hSj
        exact hValid.1.2.2.2.2 i q0 Si minS v hSi hq0Spec.1 hiInSj
      · simp only [OracleState.toKISRun, OracleState.withResp, hiEq, hjEq, ↓reduceIte] at hSi hSj
        exact hValid.1.2.2.2.2 i j Si Sj v hSi hSj hiInSj
    · intro i S hS
      by_cases hiEq : i = p
      · subst hiEq
        simp only [OracleState.toKISRun, OracleState.withResp, ↓reduceIte] at hS
        cases hS
        exact hValid.2 q0 minS hq0Spec.1
      · simp only [OracleState.toKISRun, OracleState.withResp, hiEq, ↓reduceIte] at hS
        exact hValid.2 i S hS
  · -- No existing view contains `(p, vp)`; return all currently invoked `(j, v)` pairs.
    let mkPair : Fin n → Fin n × V := fun j =>
      match os.invoked j with
      | some v => (j, v)
      | none => (p, vp)
    let invSet : Finset (Fin n) := Finset.univ.filter fun j => (os.invoked j).isSome
    let allPairs : Finset (Fin n × V) := invSet.image mkPair
    have hMemAll : ∀ j v, (j, v) ∈ allPairs ↔ os.invoked j = some v := by
      intro j v
      constructor
      · intro hjv
        rcases Finset.mem_image.mp hjv with ⟨q, hq, hEq⟩
        have hqSome : (os.invoked q).isSome := (Finset.mem_filter.mp hq).2
        obtain ⟨vq, hvq⟩ := Option.isSome_iff_exists.mp hqSome
        simp only [mkPair, hvq] at hEq
        cases hEq
        exact hvq
      · intro hjv
        refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [hjv]; rfl
        · simp [mkPair, hjv]
    have hCardAll : n - k ≤ allPairs.card := by
      have hInj : Set.InjOn mkPair invSet := by
        intro a ha b hb hEq
        have haSome := (Finset.mem_filter.mp ha).2
        have hbSome := (Finset.mem_filter.mp hb).2
        obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp haSome
        obtain ⟨vb, hvb⟩ := Option.isSome_iff_exists.mp hbSome
        simp only [mkPair, hva, hvb] at hEq
        exact congrArg Prod.fst hEq
      rw [Finset.card_image_of_injOn hInj]
      exact hCard
    refine ⟨allPairs, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i S hS
      by_cases hi : i = p
      · subst hi; exact hpInv
      · simp [OracleState.toKISRun, OracleState.withResp, hi] at hS
        exact hValid.1.1 i S hS
    · intro i v S hi hS
      by_cases hiEq : i = p
      · subst hiEq
        simp only [OracleState.toKISRun, OracleState.withResp, ↓reduceIte] at hS
        obtain rfl : allPairs = S := Option.some.inj hS
        exact (hMemAll i v).mpr hi
      · simp only [OracleState.toKISRun, OracleState.withResp, hiEq, ↓reduceIte] at hS
        exact hValid.1.2.1 i v S hi hS
    · intro i S j v hS hj
      by_cases hiEq : i = p
      · subst hiEq
        simp only [OracleState.toKISRun, OracleState.withResp, ↓reduceIte] at hS
        obtain rfl : allPairs = S := Option.some.inj hS
        exact (hMemAll j v).mp hj
      · simp only [OracleState.toKISRun, OracleState.withResp, hiEq, ↓reduceIte] at hS
        exact hValid.1.2.2.1 i S j v hS hj
    · intro i j Si Sj hSi hSj
      by_cases hiEq : i = p <;> by_cases hjEq : j = p
      · subst hiEq; subst hjEq
        simp only [OracleState.toKISRun, OracleState.withResp, ↓reduceIte] at hSi hSj
        obtain rfl : allPairs = Si := Option.some.inj hSi
        obtain rfl : allPairs = Sj := Option.some.inj hSj
        exact Or.inl Finset.Subset.rfl
      · subst hiEq
        simp only [OracleState.toKISRun, OracleState.withResp, ↓reduceIte] at hSi
        simp only [OracleState.toKISRun, OracleState.withResp, hjEq, ↓reduceIte] at hSj
        obtain rfl : allPairs = Si := Option.some.inj hSi
        right
        intro x hx
        rcases x with ⟨r, vr⟩
        exact (hMemAll r vr).mpr (hValid.1.2.2.1 j Sj r vr hSj hx)
      · subst hjEq
        simp only [OracleState.toKISRun, OracleState.withResp, hiEq, ↓reduceIte] at hSi
        simp only [OracleState.toKISRun, OracleState.withResp, ↓reduceIte] at hSj
        obtain rfl : allPairs = Sj := Option.some.inj hSj
        left
        intro x hx
        rcases x with ⟨r, vr⟩
        exact (hMemAll r vr).mpr (hValid.1.2.2.1 i Si r vr hSi hx)
      · simp only [OracleState.toKISRun, OracleState.withResp, hiEq, hjEq, ↓reduceIte] at hSi hSj
        exact hValid.1.2.2.2.1 i j Si Sj hSi hSj
    · intro i j Si Sj v hSi hSj hiInSj
      by_cases hiEq : i = p <;> by_cases hjEq : j = p
      · subst hiEq; subst hjEq
        simp only [OracleState.toKISRun, OracleState.withResp, ↓reduceIte] at hSi hSj
        obtain rfl : allPairs = Si := Option.some.inj hSi
        obtain rfl : allPairs = Sj := Option.some.inj hSj
        exact Finset.Subset.rfl
      · subst hiEq
        simp only [OracleState.toKISRun, OracleState.withResp, ↓reduceIte] at hSi
        simp only [OracleState.toKISRun, OracleState.withResp, hjEq, ↓reduceIte] at hSj
        obtain rfl : allPairs = Si := Option.some.inj hSi
        have hvEq : v = vp := by
          have hv1 := hValid.1.2.2.1 j Sj i v hSj hiInSj
          dsimp only [OracleState.toKISRun] at hv1
          rw [hvp] at hv1
          exact Option.some.inj hv1.symm
        subst hvEq
        exfalso
        exact hExView ⟨j, Sj, hSj, hiInSj⟩
      · subst hjEq
        simp only [OracleState.toKISRun, OracleState.withResp, hiEq, ↓reduceIte] at hSi
        simp only [OracleState.toKISRun, OracleState.withResp, ↓reduceIte] at hSj
        obtain rfl : allPairs = Sj := Option.some.inj hSj
        intro x hx
        rcases x with ⟨r, vr⟩
        exact (hMemAll r vr).mpr (hValid.1.2.2.1 i Si r vr hSi hx)
      · simp only [OracleState.toKISRun, OracleState.withResp, hiEq, hjEq, ↓reduceIte] at hSi hSj
        exact hValid.1.2.2.2.2 i j Si Sj v hSi hSj hiInSj
    · intro i S hS
      by_cases hiEq : i = p
      · subst hiEq
        simp only [OracleState.toKISRun, OracleState.withResp, ↓reduceIte] at hS
        obtain rfl : allPairs = S := Option.some.inj hS
        exact hCardAll
      · simp only [OracleState.toKISRun, OracleState.withResp, hiEq, ↓reduceIte] at hS
        exact hValid.2 i S hS

/-- `k`-IS oracle specification for an arbitrary object-identifier type `OId`. Safety ensures every
completed response preserves `IsValidKIS k`; progress triggers once at least `n - k` processes
have invoked `oid`. -/
noncomputable def kisOracleSpec (n k : ℕ) (OId V : Type) :
    OracleSpec n OId (fun _ => V) (fun _ => Finset (Fin n × V)) where
  Inv _ os := IsValidKIS k os.toKISRun
  init_inv _ := by
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
      simp [OracleState.toKISRun, OracleState.empty, KISRun.InvokedBeforeReturn,
        KISRun.SelfInclusion, KISRun.Validity, KISRun.Containment, KISRun.Immediacy,
        KISRun.OutputSize]
  invoke_inv _ os p arg hInv hpNone := kis_withInvoked_valid hInv hpNone arg
  Allowed _ os p out := (os.invoked p).isSome ∧ os.resp p = none ∧
    IsValidKIS k (os.withResp p out).toKISRun
  allowed_inv _ _ _ _ _ hAllow := hAllow.2.2
  ReadyToRespond _ os p := (os.invoked p).isSome ∧ os.resp p = none ∧
    n - k ≤ (Finset.univ.filter fun j => (os.invoked j).isSome).card
  exists_allowed _ os p hInv hReady := by
    obtain ⟨out, hOut⟩ := kis_exists_allowed_aux hInv hReady.1 hReady.2.1 hReady.2.2
    exact ⟨out, hReady.1, hReady.2.1, hOut⟩

/-- Wait-free Immediate Snapshot (`IS`) oracle specification (`IsValidIS` with unconditional
response readiness once invoked). -/
noncomputable def isOracleSpec (n : ℕ) (OId V : Type) :
    OracleSpec n OId (fun _ => V) (fun _ => Finset (Fin n × V)) where
  Inv _ os := IsValidIS os.toKISRun
  init_inv _ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [OracleState.toKISRun, OracleState.empty, KISRun.InvokedBeforeReturn,
        KISRun.SelfInclusion, KISRun.Validity, KISRun.Containment, KISRun.Immediacy]
  invoke_inv _ os p arg hInv hpNone := by
    have hK : IsValidKIS n os.toKISRun := ⟨hInv, fun _ _ _ => by simp⟩
    exact (kis_withInvoked_valid hK hpNone arg).1
  Allowed _ os p out := (os.invoked p).isSome ∧ os.resp p = none ∧
    IsValidIS (os.withResp p out).toKISRun
  allowed_inv _ _ _ _ _ hAllow := hAllow.2.2
  ReadyToRespond _ os p := (os.invoked p).isSome ∧ os.resp p = none
  exists_allowed _ os p hInv hReady := by
    have hK : IsValidKIS n os.toKISRun := ⟨hInv, fun _ _ _ => by simp⟩
    have hCard : n - n ≤ (Finset.univ.filter fun j => (os.invoked j).isSome).card := by simp
    obtain ⟨out, hOut⟩ := kis_exists_allowed_aux hK hReady.1 hReady.2 hCard
    exact ⟨out, hReady.1, hReady.2, hOut.1⟩

/-- Consensus (`CONS` = `1`-SA) oracle specification: safety enforces `Validity` and `Agreement`,
and any invoked process can immediately receive the decided value. -/
noncomputable def consOracleSpec (n : ℕ) (OId V : Type) :
    OracleSpec n OId (fun _ => V) (fun _ => V) where
  Inv _ os :=
    (∀ i v, os.resp i = some v → ∃ j, os.invoked j = some v) ∧
    (∀ i j vi vj, os.resp i = some vi → os.resp j = some vj → vi = vj)
  init_inv _ := by simp [OracleState.empty]
  invoke_inv _ os p _ hInv hpNone := by
    refine ⟨?_, hInv.2⟩
    intro i v hi
    obtain ⟨j, hj⟩ := hInv.1 i v hi
    refine ⟨j, ?_⟩
    have hNe : j ≠ p := by
      intro hEq
      subst hEq
      rw [hpNone] at hj
      cases hj
    simpa [OracleState.withInvoked, hNe] using hj
  Allowed _ os p out := (os.invoked p).isSome ∧ os.resp p = none ∧
    (∃ j, os.invoked j = some out) ∧
    (∀ q w, os.resp q = some w → w = out)
  allowed_inv _ os p out hInv hAllow := by
    refine ⟨?_, ?_⟩
    · intro i v hi
      by_cases hiEq : i = p
      · subst hiEq
        simp only [OracleState.withResp, ↓reduceIte] at hi
        cases hi
        exact hAllow.2.2.1
      · simp only [OracleState.withResp, hiEq, ↓reduceIte] at hi
        exact hInv.1 i v hi
    · intro i j vi vj hi hj
      by_cases hiEq : i = p <;> by_cases hjEq : j = p
      · subst hiEq; subst hjEq
        simp only [OracleState.withResp, ↓reduceIte] at hi hj
        cases hi; cases hj; rfl
      · subst hiEq
        simp only [OracleState.withResp, ↓reduceIte] at hi
        simp only [OracleState.withResp, hjEq, ↓reduceIte] at hj
        cases hi
        exact (hAllow.2.2.2 j vj hj).symm
      · subst hjEq
        simp only [OracleState.withResp, hiEq, ↓reduceIte] at hi
        simp only [OracleState.withResp, ↓reduceIte] at hj
        cases hj
        exact hAllow.2.2.2 i vi hi
      · simp only [OracleState.withResp, hiEq, hjEq, ↓reduceIte] at hi hj
        exact hInv.2 i j vi vj hi hj
  ReadyToRespond _ os p := (os.invoked p).isSome ∧ os.resp p = none
  exists_allowed _ os p hInv hReady := by
    by_cases hEx : ∃ q w, os.resp q = some w
    · obtain ⟨q0, w0, hq0⟩ := hEx
      refine ⟨w0, hReady.1, hReady.2, hInv.1 q0 w0 hq0, ?_⟩
      intro q w hq
      exact hInv.2 q q0 w w0 hq hq0
    · obtain ⟨vp, hvp⟩ := Option.isSome_iff_exists.mp hReady.1
      refine ⟨vp, hReady.1, hReady.2, ⟨p, hvp⟩, ?_⟩
      intro q w hq
      exfalso
      exact hEx ⟨q, w, hq⟩

/-- Disjoint union of two oracle specifications (`OId1 ⊕ OId2`). -/
def sumOracleSpec {n : ℕ} {OId1 OId2 : Type}
    {OIn1 OOut1 : OId1 → Type} {OIn2 OOut2 : OId2 → Type}
    (O1 : OracleSpec n OId1 OIn1 OOut1) (O2 : OracleSpec n OId2 OIn2 OOut2) :
    OracleSpec n (OId1 ⊕ OId2) (Sum.elim OIn1 OIn2) (Sum.elim OOut1 OOut2) where
  Inv oid := match oid with
    | .inl o1 => O1.Inv o1
    | .inr o2 => O2.Inv o2
  init_inv oid := match oid with
    | .inl o1 => O1.init_inv o1
    | .inr o2 => O2.init_inv o2
  invoke_inv oid := match oid with
    | .inl o1 => O1.invoke_inv o1
    | .inr o2 => O2.invoke_inv o2
  Allowed oid := match oid with
    | .inl o1 => O1.Allowed o1
    | .inr o2 => O2.Allowed o2
  allowed_inv oid := match oid with
    | .inl o1 => O1.allowed_inv o1
    | .inr o2 => O2.allowed_inv o2
  ReadyToRespond oid := match oid with
    | .inl o1 => O1.ReadyToRespond o1
    | .inr o2 => O2.ReadyToRespond o2
  exists_allowed oid := match oid with
    | .inl o1 => O1.exists_allowed o1
    | .inr o2 => O2.exists_allowed o2

/-- Execute a single atomic `StepEvent` on a `CARWConfig`. If a process attempts a duplicate
invocation of a one-shot oracle it enters `.halted`. -/
def stepConfig {n : ℕ} {RId RVal OId : Type} [DecidableEq RId] [DecidableEq OId]
    {OIn OOut : OId → Type} {State In Out : Type}
    (A : CARWAlgo n RId RVal OId OIn OOut State In Out)
    (C : CARWConfig n RId RVal OId OIn OOut State Out)
    (e : StepEvent n OId OOut) : CARWConfig n RId RVal OId OIn OOut State Out :=
  match e with
  | .procStep p =>
      match C.proc p with
      | .running s =>
          match A.step p s with
          | .readSWMR r target cont =>
              { C with proc := fun q => if q = p then .running (cont (C.mem r target)) else C.proc q }
          | .writeSWMR r val next =>
              { C with
                mem := fun r' q => if r' = r ∧ q = p then val else C.mem r' q
                proc := fun q => if q = p then .running next else C.proc q }
          | .invokeOracle oid arg cont =>
              if (C.oracle oid).invoked p = none then
                { C with
                  proc := fun q => if q = p then .waiting oid arg cont else C.proc q
                  oracle := fun o =>
                    if hO : o = oid then hO ▸ (C.oracle oid).withInvoked p arg else C.oracle o }
              else
                { C with proc := fun q => if q = p then .halted else C.proc q }
          | .decide out next =>
              { C with
                decided := fun q => if q = p then writeOnce (C.decided p) out else C.decided q
                proc := fun q => if q = p then .running next else C.proc q }
          | .localStep next =>
              { C with proc := fun q => if q = p then .running next else C.proc q }
          | .done =>
              { C with proc := fun q => if q = p then .halted else C.proc q }
      | .waiting _ _ _ => C
      | .halted => C
  | .oracleStep oid p out =>
      match C.proc p with
      | .waiting oid' _ cont =>
          if h : oid' = oid then
            { C with
              proc := fun q => if q = p then .running (cont (h ▸ out)) else C.proc q
              oracle := fun o =>
                if hO : o = oid then hO ▸ (C.oracle oid).withResp p out else C.oracle o }
          else C
      | .running _ => C
      | .halted => C

/-- Actor identifier of a `StepEvent`. -/
def StepEvent.actor {n : ℕ} {OId : Type} {OOut : OId → Type} :
    StepEvent n OId OOut → Fin n
  | .procStep p => p
  | .oracleStep _ p _ => p

/-- A step by actor `p'` leaves `C.proc p` unchanged whenever `p' ≠ p`. -/
theorem stepConfig_proc_of_ne {n : ℕ} {RId RVal OId : Type} [DecidableEq RId] [DecidableEq OId]
    {OIn OOut : OId → Type} {State In Out : Type}
    (A : CARWAlgo n RId RVal OId OIn OOut State In Out)
    (C : CARWConfig n RId RVal OId OIn OOut State Out)
    (e : StepEvent n OId OOut) {p : Fin n} (hne : e.actor ≠ p) :
    (stepConfig A C e).proc p = C.proc p := by
  cases e with
  | procStep p' =>
      dsimp only [StepEvent.actor] at hne
      dsimp only [stepConfig]
      generalize hp' : C.proc p' = st
      cases st with
      | running s =>
          dsimp only
          generalize hs : A.step p' s = act
          cases act with
          | readSWMR r target cont => simp [hne.symm]
          | writeSWMR r val next => simp [hne.symm]
          | invokeOracle oid arg cont =>
              dsimp only
              split_ifs <;> simp [hne.symm]
          | decide out next => simp [hne.symm]
          | localStep next => simp [hne.symm]
          | done => simp [hne.symm]
      | waiting _ _ _ => rfl
      | halted => rfl
  | oracleStep oid p' out =>
      dsimp only [StepEvent.actor] at hne
      dsimp only [stepConfig]
      generalize hp' : C.proc p' = st
      cases st with
      | waiting oid' arg cont =>
          dsimp only
          split_ifs <;> simp [hne.symm]
      | running _ => rfl
      | halted => rfl

/-- Validity predicate for executing `e` from `C` under oracle contract `O`. -/
def StepValid {n : ℕ} {RId RVal OId : Type} {OIn OOut : OId → Type} {State Out : Type}
    (O : OracleSpec n OId OIn OOut)
    (C : CARWConfig n RId RVal OId OIn OOut State Out)
    (e : StepEvent n OId OOut) : Prop :=
  match e with
  | .procStep _ => True
  | .oracleStep oid p out =>
      ∃ arg cont, C.proc p = .waiting oid arg cont ∧ O.Allowed oid (C.oracle oid) p out

/-- Apply a finite schedule `σ` starting from configuration `C`. -/
def applySched {n : ℕ} {RId RVal OId : Type} [DecidableEq RId] [DecidableEq OId]
    {OIn OOut : OId → Type} {State In Out : Type}
    (A : CARWAlgo n RId RVal OId OIn OOut State In Out)
    (C : CARWConfig n RId RVal OId OIn OOut State Out) :
    List (StepEvent n OId OOut) → CARWConfig n RId RVal OId OIn OOut State Out
  | [] => C
  | e :: rest => applySched A (stepConfig A C e) rest

/-- Predicate asserting every event in a finite schedule `σ` is valid under `O`. -/
def ValidSched {n : ℕ} {RId RVal OId : Type} [DecidableEq RId] [DecidableEq OId]
    {OIn OOut : OId → Type} {State In Out : Type}
    (A : CARWAlgo n RId RVal OId OIn OOut State In Out)
    (O : OracleSpec n OId OIn OOut)
    (C : CARWConfig n RId RVal OId OIn OOut State Out) :
    List (StepEvent n OId OOut) → Prop
  | [] => True
  | e :: rest => StepValid O C e ∧ ValidSched A O (stepConfig A C e) rest

/-- Configuration at step `m : ℕ` along an infinite schedule `sched : ℕ → StepEvent n OId OOut`. -/
def cfgAt {n : ℕ} {RId RVal OId : Type} [DecidableEq RId] [DecidableEq OId]
    {OIn OOut : OId → Type} {State In Out : Type}
    (A : CARWAlgo n RId RVal OId OIn OOut State In Out)
    (C0 : CARWConfig n RId RVal OId OIn OOut State Out)
    (sched : ℕ → StepEvent n OId OOut) : ℕ → CARWConfig n RId RVal OId OIn OOut State Out
  | 0 => C0
  | m + 1 => stepConfig A (cfgAt A C0 sched m) (sched m)

/-- Every `cfgAt` along a valid schedule preserves the oracle invariant `O.Inv`. -/
def ConfigInv {n : ℕ} {RId RVal OId : Type} {OIn OOut : OId → Type} {State Out : Type}
    (O : OracleSpec n OId OIn OOut) (C : CARWConfig n RId RVal OId OIn OOut State Out) : Prop :=
  ∀ oid, O.Inv oid (C.oracle oid)

/-- Initial configuration satisfies `ConfigInv`. -/
theorem init_configInv {n : ℕ} {RId RVal OId : Type} {OIn OOut : OId → Type} {State In Out : Type}
    (A : CARWAlgo n RId RVal OId OIn OOut State In Out) (O : OracleSpec n OId OIn OOut)
    (inp : Fin n → In) : ConfigInv O (initCARWConfig A inp) :=
  fun oid => O.init_inv oid

/-- Single valid step preserves `ConfigInv`. -/
theorem stepConfig_preserves_inv {n : ℕ} {RId RVal OId : Type} [DecidableEq RId] [DecidableEq OId]
    {OIn OOut : OId → Type} {State In Out : Type}
    (A : CARWAlgo n RId RVal OId OIn OOut State In Out) (O : OracleSpec n OId OIn OOut)
    {C : CARWConfig n RId RVal OId OIn OOut State Out} {e : StepEvent n OId OOut}
    (hInv : ConfigInv O C) (hStep : StepValid O C e) :
    ConfigInv O (stepConfig A C e) := by
  intro oid
  cases e with
  | procStep p =>
      dsimp only [stepConfig]
      generalize hp : C.proc p = st
      cases st with
      | running s =>
          dsimp only
          generalize hs : A.step p s = act
          cases act with
          | readSWMR r target cont => exact hInv oid
          | writeSWMR r val next => exact hInv oid
          | invokeOracle oid' arg cont =>
              dsimp only
              split_ifs with hNone
              · dsimp only
                split_ifs with hO
                · subst oid
                  exact O.invoke_inv oid' (C.oracle oid') p arg (hInv oid') hNone
                · exact hInv oid
              · exact hInv oid
          | decide out next => exact hInv oid
          | localStep next => exact hInv oid
          | done => exact hInv oid
      | waiting _ _ _ => exact hInv oid
      | halted => exact hInv oid
  | oracleStep oid' p out =>
      rcases hStep with ⟨arg, cont, hpWait, hAllow⟩
      dsimp only [stepConfig]
      rw [hpWait]
      dsimp only [↓reduceDIte]
      by_cases hO : oid = oid'
      · subst hO
        simpa using O.allowed_inv oid (C.oracle oid) p out (hInv oid) hAllow
      · simpa [hO] using hInv oid

/-- Valid infinite execution of `A` under oracle contract `O` starting from `C0`. -/
def ValidInfRun {n : ℕ} {RId RVal OId : Type} [DecidableEq RId] [DecidableEq OId]
    {OIn OOut : OId → Type} {State In Out : Type}
    (A : CARWAlgo n RId RVal OId OIn OOut State In Out) (O : OracleSpec n OId OIn OOut)
    (C0 : CARWConfig n RId RVal OId OIn OOut State Out)
    (sched : ℕ → StepEvent n OId OOut) : Prop :=
  ∀ m, StepValid O (cfgAt A C0 sched m) (sched m)

/-- Asynchronous fairness on `correct : Finset (Fin n)`: every `p ∈ correct` executes
`procStep p` infinitely often, and no `p ∈ correct` remains blocked forever waiting on an oracle
that is ready to respond. Faulty processes (`∉ correct`) take at most finitely many steps. -/
def FairOn {n : ℕ} {RId RVal OId : Type} [DecidableEq RId] [DecidableEq OId]
    {OIn OOut : OId → Type} {State In Out : Type}
    (A : CARWAlgo n RId RVal OId OIn OOut State In Out) (O : OracleSpec n OId OIn OOut)
    (C0 : CARWConfig n RId RVal OId OIn OOut State Out)
    (correct : Finset (Fin n)) (sched : ℕ → StepEvent n OId OOut) : Prop :=
  (∀ p ∈ correct, ∀ k, ∃ m ≥ k, sched m = .procStep p) ∧
  (∀ p ∈ correct, ∀ k, ∃ m ≥ k,
    match (cfgAt A C0 sched m).proc p with
    | .waiting oid _ _ => ¬ O.ReadyToRespond oid ((cfgAt A C0 sched m).oracle oid) p
    | _ => True) ∧
  (∀ q ∉ correct, ∃ K, ∀ m ≥ K, sched m ≠ .procStep q)

/-- Specification that `A` solves `t`-resilient `x`-set agreement (`x`-SA) in `CARW_{n,t}[O]`. -/
def SolvesXSetAgree {n : ℕ} {RId RVal OId : Type} [DecidableEq RId] [DecidableEq OId]
    {OIn OOut : OId → Type} {State V : Type}
    (A : CARWAlgo n RId RVal OId OIn OOut State V V) (O : OracleSpec n OId OIn OOut)
    (t x : ℕ) : Prop :=
  ∀ (inp : Fin n → V) (correct : Finset (Fin n)) (sched : ℕ → StepEvent n OId OOut),
    n - t ≤ correct.card →
    ValidInfRun A O (initCARWConfig A inp) sched →
    FairOn A O (initCARWConfig A inp) correct sched →
    (∀ p ∈ correct, ∃ m v, (cfgAt A (initCARWConfig A inp) sched m).decided p = some v) ∧
    (∀ m, XSARun.Validity
      { invoked := fun p => some (inp p)
        decided := (cfgAt A (initCARWConfig A inp) sched m).decided } ∧
      XSARun.Agreement x
      { invoked := fun p => some (inp p)
        decided := (cfgAt A (initCARWConfig A inp) sched m).decided })

/-- Specification that `A` solves `t`-resilient consensus (`1`-SA) in `CARW_{n,t}[O]`. -/
def SolvesConsensus {n : ℕ} {RId RVal OId : Type} [DecidableEq RId] [DecidableEq OId]
    {OIn OOut : OId → Type} {State V : Type}
    (A : CARWAlgo n RId RVal OId OIn OOut State V V) (O : OracleSpec n OId OIn OOut)
    (t : ℕ) : Prop :=
  SolvesXSetAgree A O t 1

/-- Whether process `p` took at least one `procStep p` strictly before step `m`. -/
noncomputable def hasTakenStepBefore {n : ℕ} {OId : Type} {OOut : OId → Type}
    (sched : ℕ → StepEvent n OId OOut) (m : ℕ) (p : Fin n) : Bool :=
  @decide (∃ j < m, sched j = .procStep p) (Classical.propDecidable _)

/-- Specification that `A` implements a `t`-resilient `k`-IS object in `CARW_{n,t}[O]`. -/
def ImplementsKIS {n : ℕ} {RId RVal OId : Type} [DecidableEq RId] [DecidableEq OId]
    {OIn OOut : OId → Type} {State V : Type}
    (A : CARWAlgo n RId RVal OId OIn OOut State V (Finset (Fin n × V)))
    (O : OracleSpec n OId OIn OOut) (t k : ℕ) : Prop :=
  ∀ (inp : Fin n → V) (correct : Finset (Fin n)) (sched : ℕ → StepEvent n OId OOut),
    n - t ≤ correct.card →
    ValidInfRun A O (initCARWConfig A inp) sched →
    FairOn A O (initCARWConfig A inp) correct sched →
    (∀ p ∈ correct, ∃ m S, (cfgAt A (initCARWConfig A inp) sched m).decided p = some S) ∧
    (∀ m, IsValidKIS k
      { invoked := fun p => if hasTakenStepBefore sched m p then some (inp p) else none
        view := (cfgAt A (initCARWConfig A inp) sched m).decided })

/-- Specification that `A` implements a wait-free Immediate Snapshot (`IS`) object in
`CARW_{n,t}[O]`. -/
def ImplementsIS {n : ℕ} {RId RVal OId : Type} [DecidableEq RId] [DecidableEq OId]
    {OIn OOut : OId → Type} {State V : Type}
    (A : CARWAlgo n RId RVal OId OIn OOut State V (Finset (Fin n × V)))
    (O : OracleSpec n OId OIn OOut) : Prop :=
  ∀ (inp : Fin n → V) (correct : Finset (Fin n)) (sched : ℕ → StepEvent n OId OOut),
    1 ≤ correct.card →
    ValidInfRun A O (initCARWConfig A inp) sched →
    FairOn A O (initCARWConfig A inp) correct sched →
    (∀ p ∈ correct, ∃ m S, (cfgAt A (initCARWConfig A inp) sched m).decided p = some S) ∧
    (∀ m, IsValidIS
      { invoked := fun p => if hasTakenStepBefore sched m p then some (inp p) else none
        view := (cfgAt A (initCARWConfig A inp) sched m).decided })

open Classical in
private noncomputable def rrEvent {n : ℕ} {RId RVal OId : Type} {OIn OOut : OId → Type}
    {State Out : Type}
    (O : OracleSpec n OId OIn OOut) (corrList : List (Fin n)) (hNonEmpty : 0 < corrList.length)
    (k : ℕ) (C : CARWConfig n RId RVal OId OIn OOut State Out) : StepEvent n OId OOut :=
  let p := corrList[k % corrList.length]'(Nat.mod_lt k hNonEmpty)
  match C.proc p with
  | .waiting oid _ _ =>
      if hReady : O.ReadyToRespond oid (C.oracle oid) p then
        if hInv : O.Inv oid (C.oracle oid) then
          .oracleStep oid p (Classical.choose (O.exists_allowed oid (C.oracle oid) p hInv hReady))
        else .procStep p
      else .procStep p
  | _ => .procStep p

private noncomputable def rrPair {n : ℕ} {RId RVal OId : Type} [DecidableEq RId] [DecidableEq OId]
    {OIn OOut : OId → Type} {State In Out : Type}
    (A : CARWAlgo n RId RVal OId OIn OOut State In Out) (O : OracleSpec n OId OIn OOut)
    (C0 : CARWConfig n RId RVal OId OIn OOut State Out)
    (corrList : List (Fin n)) (hNonEmpty : 0 < corrList.length) :
    ℕ → CARWConfig n RId RVal OId OIn OOut State Out × StepEvent n OId OOut
  | 0 => (C0, rrEvent O corrList hNonEmpty 0 C0)
  | m + 1 =>
      let prev := rrPair A O C0 corrList hNonEmpty m
      let nxtC := stepConfig A prev.1 prev.2
      (nxtC, rrEvent O corrList hNonEmpty (m + 1) nxtC)

/-- From any invariant-preserving configuration `C0` and any nonempty process set `correct`, there
exists a valid infinite execution `sched` in which only processes in `correct` act and every
process in `correct` advances fairly (`FairOn`). -/
theorem exists_fair_run_from {n : ℕ} {RId RVal OId : Type} [DecidableEq RId] [DecidableEq OId]
    {OIn OOut : OId → Type} {State In Out : Type}
    (A : CARWAlgo n RId RVal OId OIn OOut State In Out) (O : OracleSpec n OId OIn OOut)
    {C0 : CARWConfig n RId RVal OId OIn OOut State Out} (hInv0 : ConfigInv O C0)
    {correct : Finset (Fin n)} (hNonEmpty : correct.Nonempty) :
    ∃ sched : ℕ → StepEvent n OId OOut,
      ValidInfRun A O C0 sched ∧ FairOn A O C0 correct sched ∧
      ∀ m, (∀ q ∉ correct, sched m ≠ .procStep q) ∧
        (∀ oid q out, q ∉ correct → sched m ≠ .oracleStep oid q out) := by
  classical
  let corrList : List (Fin n) := correct.toList
  have hLen : 0 < corrList.length := by
    rw [List.length_pos_iff_ne_nil]
    intro hNil
    obtain ⟨p, hp⟩ := hNonEmpty
    have hpList : p ∈ corrList := Finset.mem_toList.mpr hp
    rw [hNil] at hpList
    cases hpList
  let sched : ℕ → StepEvent n OId OOut := fun m => (rrPair A O C0 corrList hLen m).2
  have hCfgEq : ∀ m, cfgAt A C0 sched m = (rrPair A O C0 corrList hLen m).1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
        change stepConfig A (cfgAt A C0 sched m) (sched m) =
          stepConfig A (rrPair A O C0 corrList hLen m).1 (rrPair A O C0 corrList hLen m).2
        rw [ih]
  have hShape : ∀ m, sched m = rrEvent O corrList hLen m (cfgAt A C0 sched m) := by
    intro m
    cases m with
    | zero => rfl
    | succ k =>
        change rrEvent O corrList hLen (k + 1)
          (stepConfig A (rrPair A O C0 corrList hLen k).1 (rrPair A O C0 corrList hLen k).2) = _
        rw [← hCfgEq k]
        rfl
  have hValidAndInv : ∀ m, StepValid O (cfgAt A C0 sched m) (sched m) ∧
      ConfigInv O (cfgAt A C0 sched m) := by
    intro m
    induction m with
    | zero =>
        refine ⟨?_, hInv0⟩
        change StepValid O C0 (rrEvent O corrList hLen 0 C0)
        dsimp only [rrEvent]
        generalize hProc : C0.proc (corrList[0 % corrList.length]'(Nat.mod_lt 0 hLen)) = st
        cases st with
        | running _ => trivial
        | halted => trivial
        | waiting oid arg cont =>
            dsimp only
            split_ifs with hReady hInv
            · refine ⟨arg, cont, hProc,
                Classical.choose_spec (O.exists_allowed oid (C0.oracle oid) _ hInv hReady)⟩
            · trivial
            · trivial
    | succ m ih =>
        have hInvSucc : ConfigInv O (cfgAt A C0 sched (m + 1)) :=
          stepConfig_preserves_inv A O ih.2 ih.1
        refine ⟨?_, hInvSucc⟩
        rw [hShape (m + 1)]
        dsimp only [rrEvent]
        generalize hProc : (cfgAt A C0 sched (m + 1)).proc
            (corrList[(m + 1) % corrList.length]'(Nat.mod_lt (m + 1) hLen)) = st
        cases st with
        | running _ => trivial
        | halted => trivial
        | waiting oid arg cont =>
            dsimp only
            split_ifs with hReady hInv
            · refine ⟨arg, cont, hProc,
                Classical.choose_spec
                  (O.exists_allowed oid ((cfgAt A C0 sched (m + 1)).oracle oid) _ hInv hReady)⟩
            · trivial
            · trivial
  have hOnlyCorr : ∀ m, (∀ q ∉ correct, sched m ≠ .procStep q) ∧
      (∀ oid q out, q ∉ correct → sched m ≠ .oracleStep oid q out) := by
    intro m
    let p := corrList[m % corrList.length]'(Nat.mod_lt m hLen)
    have hpMem : p ∈ correct := Finset.mem_toList.mp (List.getElem_mem ..)
    rw [hShape m]
    dsimp only [rrEvent]
    cases (cfgAt A C0 sched m).proc p with
    | running _ =>
        refine ⟨(fun q hq hEq => hq ?_), (fun _ _ _ _ h => by cases h)⟩
        cases hEq; exact hpMem
    | halted =>
        refine ⟨(fun q hq hEq => hq ?_), (fun _ _ _ _ h => by cases h)⟩
        cases hEq; exact hpMem
    | waiting oid _ _ =>
        dsimp only
        split_ifs
        · refine ⟨(fun _ _ h => by cases h), (fun _ q _ hq hEq => hq ?_)⟩
          cases hEq; exact hpMem
        · refine ⟨(fun q hq hEq => hq ?_), (fun _ _ _ _ h => by cases h)⟩
          cases hEq; exact hpMem
        · refine ⟨(fun q hq hEq => hq ?_), (fun _ _ _ _ h => by cases h)⟩
          cases hEq; exact hpMem
  refine ⟨sched, fun m => (hValidAndInv m).1, ?_, hOnlyCorr⟩
  refine ⟨?_, ?_, fun q hq => ⟨0, fun m _ => (hOnlyCorr m).1 q hq⟩⟩
  · intro p hp k
    have hpList : p ∈ corrList := Finset.mem_toList.mpr hp
    obtain ⟨idx, hIdxLt, hIdxEq⟩ := List.mem_iff_getElem.mp hpList
    let tStep := (k / corrList.length + 1) * corrList.length + idx
    have hmGe : k ≤ tStep := by
      have hMul : k < (k / corrList.length + 1) * corrList.length := by
        have := Nat.div_add_mod k corrList.length
        have hMod : k % corrList.length < corrList.length := Nat.mod_lt k hLen
        calc k = corrList.length * (k / corrList.length) + k % corrList.length := by omega
          _ < corrList.length * (k / corrList.length) + corrList.length := by omega
          _ = (k / corrList.length + 1) * corrList.length := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    have hModEq : tStep % corrList.length = idx := by
      dsimp only [tStep]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hIdxLt]
    have hTurnP : corrList[tStep % corrList.length]'(Nat.mod_lt tStep hLen) = p := by
      simp_rw [hModEq]
      exact hIdxEq
    cases hProc : (cfgAt A C0 sched tStep).proc p with
    | running _ =>
        refine ⟨tStep, hmGe, ?_⟩
        rw [hShape tStep]
        dsimp only [rrEvent]
        simp only [hTurnP]
        rw [hProc]
    | halted =>
        refine ⟨tStep, hmGe, ?_⟩
        rw [hShape tStep]
        dsimp only [rrEvent]
        simp only [hTurnP]
        rw [hProc]
    | waiting oid arg cont =>
        by_cases hReady : O.ReadyToRespond oid ((cfgAt A C0 sched tStep).oracle oid) p
        · have hInvT : O.Inv oid ((cfgAt A C0 sched tStep).oracle oid) :=
            (hValidAndInv tStep).2 oid
          let out := Classical.choose (O.exists_allowed oid
            ((cfgAt A C0 sched tStep).oracle oid) p hInvT hReady)
          have hOracleStep : sched tStep = .oracleStep oid p out := by
            rw [hShape tStep]
            dsimp only [rrEvent]
            simp only [hTurnP]
            rw [hProc]
            dsimp only
            simp only [hReady, hInvT, ↓reduceDIte]
            rfl
          have hNextProc : (cfgAt A C0 sched (tStep + 1)).proc p = .running (cont out) := by
            change (stepConfig A (cfgAt A C0 sched tStep) (sched tStep)).proc p = _
            rw [hOracleStep]
            dsimp only [stepConfig]
            rw [hProc]
            simp
          have hStable : ∀ d, 1 ≤ d → d ≤ corrList.length →
              (cfgAt A C0 sched (tStep + d)).proc p = .running (cont out) := by
            intro d hdGe hdLe
            induction d with
            | zero => omega
            | succ d' ihd =>
                by_cases hd0 : d' = 0
                · subst hd0; exact hNextProc
                · have hPrev := ihd (by omega) (by omega)
                  have hNoDup : corrList.Nodup := Finset.nodup_toList correct
                  have hNeP : corrList[(tStep + d') % corrList.length]'(Nat.mod_lt _ hLen) ≠ p := by
                    intro hEqP
                    have hEqIdx : (tStep + d') % corrList.length = idx :=
                      (List.Nodup.getElem_inj_iff hNoDup).mp (hEqP.trans hIdxEq.symm)
                    have hMod1 : (tStep + d') % corrList.length = (idx + d') % corrList.length := by
                      rw [Nat.add_mod tStep d', hModEq, Nat.add_mod idx d', Nat.mod_eq_of_lt hIdxLt]
                    have hSum : (idx + d') % corrList.length = idx := by rw [← hMod1, hEqIdx]
                    by_cases hLt : idx + d' < corrList.length
                    · rw [Nat.mod_eq_of_lt hLt] at hSum; omega
                    · have hLt2 : idx + d' - corrList.length < corrList.length := by omega
                      have hSub : (idx + d') % corrList.length = idx + d' - corrList.length := by
                        rw [← Nat.mod_eq_of_lt hLt2, Nat.mod_eq_sub_mod (by omega)]
                      rw [hSub] at hSum
                      omega
                  have hActorNe : (sched (tStep + d')).actor ≠ p := by
                    rw [hShape (tStep + d')]
                    dsimp only [rrEvent]
                    generalize hW : (cfgAt A C0 sched (tStep + d')).proc
                        (corrList[(tStep + d') % corrList.length]'(Nat.mod_lt _ hLen)) = stW
                    cases stW with
                    | running _ => exact hNeP
                    | halted => exact hNeP
                    | waiting _ _ _ =>
                        dsimp only
                        split_ifs <;> exact hNeP
                  change (stepConfig A (cfgAt A C0 sched (tStep + d'))
                    (sched (tStep + d'))).proc p = _
                  rw [stepConfig_proc_of_ne A _ _ hActorNe, hPrev]
          have hTurnNext : corrList[(tStep + corrList.length) % corrList.length]'(Nat.mod_lt _ hLen) = p := by
            simp_rw [Nat.add_mod_right]
            exact hTurnP
          have hAtNext := hStable corrList.length hLen (le_refl _)
          refine ⟨tStep + corrList.length, by omega, ?_⟩
          rw [hShape (tStep + corrList.length)]
          dsimp only [rrEvent]
          simp only [hTurnNext]
          rw [hAtNext]
        · refine ⟨tStep, hmGe, ?_⟩
          rw [hShape tStep]
          dsimp only [rrEvent]
          simp only [hTurnP]
          rw [hProc]
          dsimp only
          simp only [hReady, ↓reduceDIte]
  · intro p hp k
    have hpList : p ∈ corrList := Finset.mem_toList.mpr hp
    obtain ⟨idx, hIdxLt, hIdxEq⟩ := List.mem_iff_getElem.mp hpList
    let tStep := (k / corrList.length + 1) * corrList.length + idx
    have hmGe : k ≤ tStep := by
      have hMul : k < (k / corrList.length + 1) * corrList.length := by
        have := Nat.div_add_mod k corrList.length
        have hMod : k % corrList.length < corrList.length := Nat.mod_lt k hLen
        calc k = corrList.length * (k / corrList.length) + k % corrList.length := by omega
          _ < corrList.length * (k / corrList.length) + corrList.length := by omega
          _ = (k / corrList.length + 1) * corrList.length := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    have hModEq : tStep % corrList.length = idx := by
      dsimp only [tStep]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hIdxLt]
    have hTurnP : corrList[tStep % corrList.length]'(Nat.mod_lt tStep hLen) = p := by
      simp_rw [hModEq]
      exact hIdxEq
    cases hProc : (cfgAt A C0 sched tStep).proc p with
    | running _ => exact ⟨tStep, hmGe, by simp [hProc]⟩
    | halted => exact ⟨tStep, hmGe, by simp [hProc]⟩
    | waiting oid arg cont =>
        by_cases hReady : O.ReadyToRespond oid ((cfgAt A C0 sched tStep).oracle oid) p
        · have hInvT : O.Inv oid ((cfgAt A C0 sched tStep).oracle oid) :=
            (hValidAndInv tStep).2 oid
          let out := Classical.choose (O.exists_allowed oid
            ((cfgAt A C0 sched tStep).oracle oid) p hInvT hReady)
          have hOracleStep : sched tStep = .oracleStep oid p out := by
            rw [hShape tStep]
            dsimp only [rrEvent]
            simp only [hTurnP]
            rw [hProc]
            dsimp only
            simp only [hReady, hInvT, ↓reduceDIte]
            rfl
          have hNextProc : (cfgAt A C0 sched (tStep + 1)).proc p = .running (cont out) := by
            change (stepConfig A (cfgAt A C0 sched tStep) (sched tStep)).proc p = _
            rw [hOracleStep]
            dsimp only [stepConfig]
            rw [hProc]
            simp
          exact ⟨tStep + 1, by omega, by simp [hNextProc]⟩
        · exact ⟨tStep, hmGe, by simp [hProc, hReady]⟩

/-- **Theorem 2 (`Section 3.2`):** A `k`-IS object cannot be implemented in `CARW_{n,t}[k < t]`
under any oracle contract `O` (including pure SWMR and `CARW_{n,t}[k < t, CONS]`). When `t`
processes crash before taking any step (`|correct| = n - t ≥ 1`), at most `n - t < n - k`
processes ever invoke the implementation, contradicting `OutputSize` + `Validity`. -/
theorem theorem2_k_lt_t_impossible {n t k : ℕ} {RId RVal OId : Type}
    [DecidableEq RId] [DecidableEq OId] {OIn OOut : OId → Type} {State V : Type}
    [Nonempty V] (hkt : k < t) (htn : t < n)
    (A : CARWAlgo n RId RVal OId OIn OOut State V (Finset (Fin n × V)))
    (O : OracleSpec n OId OIn OOut) :
    ¬ ImplementsKIS A O t k := by
  classical
  intro hImpl
  have hExSubset : ∃ correct : Finset (Fin n), correct.card = n - t := by
    let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < n - t
    refine ⟨s, ?_⟩
    have hInj : Function.Injective (fun j : Fin (n - t) => (⟨j.val, by omega⟩ : Fin n)) := by
      intro a b hEq
      exact Fin.ext (Fin.mk.inj hEq)
    have hEqImg : s = Finset.univ.image (fun j : Fin (n - t) => (⟨j.val, by omega⟩ : Fin n)) := by
      ext i
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      · rintro ⟨j, hj⟩
        rw [← hj]
        exact j.isLt
    rw [hEqImg, Finset.card_image_of_injective _ hInj, Finset.card_fin]
  obtain ⟨correct, hCorrCard⟩ := hExSubset
  have hNonEmpty : correct.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hEmp
    rw [hEmp, Finset.card_empty] at hCorrCard
    omega
  let inp : Fin n → V := fun _ => Classical.arbitrary V
  obtain ⟨sched, hValidRun, hFairRun, hOnlyCorr⟩ :=
    exists_fair_run_from A O (init_configInv A O inp) hNonEmpty
  obtain ⟨hTerm, hKIS⟩ := hImpl inp correct sched (by omega) hValidRun hFairRun
  obtain ⟨p0, hp0⟩ := hNonEmpty
  obtain ⟨m, S, hDec⟩ := hTerm p0 hp0
  have hValidM := hKIS m
  have hSize : n - k ≤ S.card := hValidM.2 p0 S hDec
  have hPidsEq : (viewPids S).card = S.card := viewPids_card_eq hValidM.1.2.2.1 hDec
  have hSub : viewPids S ⊆ correct := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨r, vr⟩, hrv, hFst⟩
    dsimp at hFst
    subst hFst
    have hInvQ := hValidM.1.2.2.1 p0 S r vr hDec hrv
    dsimp only at hInvQ
    by_cases hStep : hasTakenStepBefore sched m r
    · simp only [hasTakenStepBefore, decide_eq_true_eq] at hStep
      obtain ⟨j, _, hj⟩ := hStep
      by_contra hNotCorr
      exact (hOnlyCorr j).1 r hNotCorr hj
    · simp [hStep] at hInvQ
  have hCardLe : S.card ≤ n - t := by
    rw [← hPidsEq, ← hCorrCard]
    exact Finset.card_le_card hSub
  omega

/-- Concrete specialization of **Theorem 2** to `CARW_{n,t}[k < t, CONS]`. -/
theorem theorem2_cons_k_lt_t_impossible {n t k : ℕ} {RId RVal OId : Type}
    [DecidableEq RId] [DecidableEq OId] {State V : Type}
    [Nonempty V] (hkt : k < t) (htn : t < n)
    (A : CARWAlgo n RId RVal OId (fun _ => V) (fun _ => V) State V (Finset (Fin n × V))) :
    ¬ ImplementsKIS A (consOracleSpec n OId V) t k :=
  theorem2_k_lt_t_impossible hkt htn A (consOracleSpec n OId V)

end PNP.DelporteFRR22KISModelCore
