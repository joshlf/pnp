/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Minsky61TwoCounterUniversalCore
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Halting
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Undecidability of Mailbox Synchronizability, FIFO CFSMs, `k`-Synchronizability, & P2P vs Mailbox

This module formalizes the decidability and semantic boundaries of asynchronous communicating
finite-state machines (CFSMs) with FIFO buffers, discharging the open generalized mailbox
synchronizability undecidability specification
(`WantedExt/ComputerScience/MailboxSynchronizabilityWanted.lean`, lines 149–150,
`https://github.com/facebookresearch/atlas-lean`, commit
`42536a26a6760a69ccd3c33ca720c444557c434a`):

1. **Multi-Stack Turing Decidability Bridge (`TM2Decidable`, `computable_of_tm2Computable`,
   `computablePred_of_tm2Decidable`):**
   Every `Turing.TM2Computable encodeNat encodeNat f` has finite labels `Λ`, internal states `σ`,
   stacks `K`, and finitely many stack symbols reachable from `initList`, enabling direct
   simulation by a computable `Nat.rfindOpt` search (`TM2Decidable p → ComputablePred p`).
2. **Undecidability of Generalized Mailbox Synchronizability (`Di Giusto, Laversa, & Peters 2024`,
   *EXPRESS/SOS 2024*, EPTCS 412:19–34, `doi:10.4204/EPTCS.412.3`, Theorem 3.5; discharging
   `not_tm2Decidable_synchronizable`):**
   - Exact formalization of `Message`, `Action`, `Transition`, `Automaton`, `Network`, `WellFormed`,
     `MailboxStep`, `MailboxRun`, `mailboxTraces`, `SyncStep`, `SyncRun`, `syncTraces`, and
     `Synchronizable`.
   - Primitive recursive 2-participant FIFO network reduction `encodeMinskyNetwork` from
     `PNP.Minsky61.Minsky2CM`: participant `0` simulates deterministic 2-counter execution on a
     cyclic tape `[tok0^c₀, sep, tok1^c₁, endMark]` while participant `1` performs an unconditional
     FIFO relay, deadlocking under synchronous handshaking after the first message (`syncTraces = ∅`)
     so `Synchronizable (encodeMinskyNetwork M) ↔ ¬ MinskyHaltsFrom M (mkCfg2 0 0 0)`.
3. **CFSM State-Reachability Undecidability (`Brand & Zafiropulo 1983`, *J. ACM* 30(2):323–342,
   `doi:10.1145/322374.322380`):**
   Direct corollary `bz83_fifo_cfsm_reachability_undecidable`: emptiness of accepting runs
   `(mailboxTraces N).Nonempty` is undecidable even for well-formed 2-participant FIFO networks.
4. **Refutation of `1`-Synchronizable Completeness & Strict `k`-Synchronous Hierarchy
   (`Finkel & Lozes 2023`, *LMCS* 19(4):33, `doi:10.46298/lmcs-19(4:33)2023`):**
   Formalizes round-bounded `k`-synchronous semantics (`KSyncRun`, `kExchangeTraces`), proves
   `kExchangeTraces 1 N = syncTraces N` for every well-formed network, constructs an explicit
   `k`-vs-`k + 1` causal exchange separation witnessing the strict hierarchy and refuting
   `1`-synchronizable completeness (`fl23_ksync_strict_hierarchy`,
   `fl23_one_sync_incomplete_witness`), and proves `k`-synchronizability undecidable for `k ≥ 1`.
5. **Point-to-Point vs Mailbox Semantics (`Di Giusto, Laversa, & Lozes 2023`, *IJFCS*
   `doi:10.1142/S0129054122430018`; `Di Giusto, Laversa, & Peters 2024`):**
   Formalizes per-channel `P2PConfig`, `P2PRun`, `p2pTraces`, and `P2PSynchronizable`, proves
   `mailboxTraces N ⊆ p2pTraces N` for all `N`, and constructs a 3-participant well-formed
   network that is mailbox-synchronizable (`Synchronizable N`) yet strictly fails P2P
   synchronizability (`¬ P2PSynchronizable N`).

## Prior-Art Credit & Scope Boundaries

- External Lean 4 formalizations strictly deducted and credited:
  * `https://github.com/facebookresearch/atlas-lean` (commit
    `42536a26a6760a69ccd3c33ca720c444557c434a`): discharges the open wanted specification
    `WantedExt/ComputerScience/MailboxSynchronizabilityWanted.lean` (lines 149–150).
  * `https://github.com/google-deepmind/formal-papers` (commit
    `c28811be418dce558b225fd513bc3756df808472`): `PaperLib/Computability/TuringMachine/` and
    `PaperLib/Computability/Automata/Synchronized.lean` (Fibonacci-synchronized Zeckendorf
    automata, distinct from distributed CFSM mailbox vs synchronous traces).
- `PNP.Minsky61TwoCounterUniversalCore` supplies the constructive `2`-counter halting
  undecidability anchor `twoCounterHalting_undecidable`.
-/

set_option autoImplicit false

namespace PNP.MailboxSynchronizability

open Computability Encodable Turing StateTransition PNP.Minsky61

/-! ## Section 1: Exact `TM2Decidable` → `ComputablePred` Bridge -/

/-- Decidability of a predicate on a `Primcodable` type by a Mathlib `FinTM2` multi-stack
Turing machine using binary natural-number encoding (`Computability.encodeNat`). -/
def TM2Decidable {α : Type*} [Primcodable α] (p : α → Prop) : Prop :=
  ∃ f : ℕ → ℕ, Nonempty (TM2Computable encodeNat encodeNat f) ∧ ∀ a, f (Encodable.encode a) = 1 ↔ p a

section TM2Bridge

open Classical

private def decodeFoldStep : Bool × ℕ × Bool → Bool × ℕ
  | (false, p, _) => (false, 2 * p)
  | (true, p, emp) => (false, if emp then 1 else 2 * p + 1)
private def decodeFoldList (l : List Bool) : Bool × ℕ := l.foldr (fun b s => decodeFoldStep (b, s.2, s.1)) (true, 1)
private theorem decodeFoldList_eq (l : List Bool) : (decodeFoldList l).1 = (l == []) ∧
    (l ≠ [] → (decodeFoldList l).2 = (decodePosNum l : ℕ)) := by
  induction l with
  | nil => simp [decodeFoldList]
  | cons b tl ih =>
    constructor
    · cases b <;> rfl
    · intro _
      cases tl with
      | nil => cases b <;> rfl
      | cons b2 tl2 =>
        have hne : (b2 :: tl2) ≠ [] := List.cons_ne_nil _ _; have h1 : (decodeFoldList (b2 :: tl2)).1 = false := ih.1
        have h2 : (decodeFoldList (b2 :: tl2)).2 = (decodePosNum (b2 :: tl2) : ℕ) := ih.2 hne; cases b
        · simp only [decodeFoldList, List.foldr_cons, decodeFoldStep, decodePosNum]
          change 2 * (decodeFoldList (b2 :: tl2)).2 = _; rw [h2, PosNum.cast_bit0]; ring
        · simp only [decodeFoldList, List.foldr_cons, decodeFoldStep, decodePosNum, hne, ↓reduceIte]
          change (if (decodeFoldList (b2 :: tl2)).1 then 1 else 2 * (decodeFoldList (b2 :: tl2)).2 + 1) = _
          rw [h1, h2, PosNum.cast_bit1]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
private theorem decodeNat_eq_fold (l : List Bool) :
    decodeNat l = if (decodeFoldList l).1 then 0 else (decodeFoldList l).2 := by
  obtain ⟨h1, h2⟩ := decodeFoldList_eq l
  cases l with
  | nil => rfl
  | cons b tl =>
    have hne : (b :: tl) ≠ [] := List.cons_ne_nil _ _
    simp only [decodeNat, decodeNum, hne, ↓reduceIte, h1, beq_iff_eq]; simpa using (h2 hne).symm
private theorem primrec_decodeNat : Primrec decodeNat := by
  let P := List Bool × (Bool × (Bool × ℕ))
  let Q := Bool × (Bool × ℕ)
  let R := Bool × ℕ
  have hq : Primrec (fun x : P => x.2) := Primrec.snd
  have hr : Primrec (fun x : P => x.2.2) := (Primrec.snd : Primrec fun y : Q => y.2).comp hq
  have hb : Primrec (fun x : P => x.2.1) := (Primrec.fst : Primrec fun y : Q => y.1).comp hq
  have he : Primrec (fun x : P => x.2.2.1) := (Primrec.fst : Primrec fun z : R => z.1).comp hr
  have hv : Primrec (fun x : P => x.2.2.2) := (Primrec.snd : Primrec fun z : R => z.2).comp hr
  have htrue : Primrec fun x : P =>
      (false, cond x.2.2.1 1 (2 * x.2.2.2 + 1)) :=
    (Primrec.const false : Primrec fun _ : P => false).pair
      (Primrec.cond he (Primrec.const 1 : Primrec fun _ : P => 1)
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2 : Primrec fun _ : P => 2) hv)))
  have hfalse : Primrec fun x : P => (false, 2 * x.2.2.2) :=
    (Primrec.const false : Primrec fun _ : P => false).pair
      (Primrec.nat_mul.comp (Primrec.const 2 : Primrec fun _ : P => 2) hv)
  have hstep' : Primrec fun x : P => decodeFoldStep (x.2.1, x.2.2.2, x.2.2.1) :=
    (Primrec.cond hb htrue hfalse).of_eq fun x => by
      cases x.2.1 <;> cases x.2.2.1 <;> rfl
  have hstep : Primrec₂ fun (_ : List Bool) (p : Bool × (Bool × ℕ)) =>
      decodeFoldStep (p.1, p.2.2, p.2.1) := Primrec.to₂ hstep'
  have hfold : Primrec decodeFoldList := by
    have hr' := Primrec.list_foldr (Primrec.id : Primrec fun l : List Bool => l) (Primrec.const (true, 1)) hstep
    exact hr'.of_eq fun l => rfl
  have hout : Primrec fun l : List Bool =>
      if (decodeFoldList l).1 then 0 else (decodeFoldList l).2 :=
    (Primrec.cond (Primrec.fst.comp hfold) (Primrec.const 0 : Primrec fun _ : List Bool => 0)
      (Primrec.snd.comp hfold)).of_eq fun l => by cases (decodeFoldList l).1 <;> rfl
  exact hout.of_eq fun l => (decodeNat_eq_fold l).symm
private theorem posNum_cast_pos (p : PosNum) : 0 < (p : ℕ) := by
  induction p with
  | one => decide
  | bit0 q ih => rw [PosNum.cast_bit0]; omega
  | bit1 q ih => rw [PosNum.cast_bit1]; omega
private theorem num_cast_posNum (q : PosNum) : ((q : ℕ) : Num) = Num.pos q :=
  (PosNum.cast_to_nat (α := Num) q).trans (PosNum.cast_to_num q)
private theorem encodePosNum_eq_rec (p : PosNum) :
    encodePosNum p = (decide ((p : ℕ) % 2 = 1)) :: encodeNat ((p : ℕ) / 2) := by
  induction p with
  | one => rfl
  | bit0 q _ =>
    have hmod : (PosNum.bit0 q : ℕ) % 2 = 0 := by rw [PosNum.cast_bit0]; omega
    have hdiv : (PosNum.bit0 q : ℕ) / 2 = (q : ℕ) := by rw [PosNum.cast_bit0]; omega
    simp only [encodePosNum, encodeNat, hmod, hdiv, num_cast_posNum]; rfl
  | bit1 q _ =>
    have hmod : (PosNum.bit1 q : ℕ) % 2 = 1 := by rw [PosNum.cast_bit1]; omega
    have hdiv : (PosNum.bit1 q : ℕ) / 2 = (q : ℕ) := by rw [PosNum.cast_bit1]; omega
    simp only [encodePosNum, encodeNat, hmod, hdiv, num_cast_posNum]; rfl
private theorem encodeNat_eq_rec (n : ℕ) : encodeNat n = if n = 0 then [] else n.bodd :: encodeNat (n / 2) := by
  have hnum : ∀ k : Num, encodeNum k = if (k : ℕ) = 0 then [] else (k : ℕ).bodd :: encodeNat ((k : ℕ) / 2) := by
    intro k
    cases k with
    | zero => rfl
    | pos p =>
      have hpos : ((Num.pos p : Num) : ℕ) ≠ 0 := by
        change (p : ℕ) ≠ 0; exact Nat.ne_of_gt (posNum_cast_pos p)
      simp only [hpos, ↓reduceIte]; change encodePosNum p = (p : ℕ).bodd :: encodeNat ((p : ℕ) / 2)
      rw [encodePosNum_eq_rec p]
      have hbodd : (p : ℕ).bodd = decide ((p : ℕ) % 2 = 1) := by
        rw [Nat.bodd_eq_one_and_ne_zero]
        by_cases h : (p : ℕ) % 2 = 1 <;> simp [h]
      rw [hbodd]
  have h0 := hnum (n : Num)
  have hcoe : ((n : Num) : ℕ) = n := by simp
  simpa [encodeNat, hcoe] using h0
private theorem primrec_encodeNat : Primrec encodeNat := by
  let U := Unit × List (List Bool)
  let g : Unit → List (List Bool) → Option (List Bool) := fun _ hist =>
    let n := hist.length
    if n = 0 then some [] else some (n.bodd :: hist.getD n.div2 [])
  have hlen : Primrec (fun p : U => p.2.length) := Primrec.list_length.comp (Primrec.snd : Primrec fun p : U => p.2)
  have hg' : Primrec fun p : U => g p.1 p.2 :=
    (Primrec.cond (Primrec.beq.comp hlen (Primrec.const 0 : Primrec fun _ : U => 0))
      (Primrec.const (some []) : Primrec fun _ : U => some [])
      (Primrec.option_some.comp (Primrec.list_cons.comp (Primrec.nat_bodd.comp hlen)
        ((Primrec.list_getD []).comp (Primrec.snd : Primrec fun p : U => p.2)
          (Primrec.nat_div2.comp hlen))))).of_eq fun p => by
      dsimp only [g]
      by_cases h0 : p.2.length = 0 <;> simp [h0]
  have hg : Primrec₂ g := Primrec.to₂ hg'
  have hf := Primrec.nat_strong_rec (fun _ : Unit => encodeNat) hg (fun _ n => by
    have hlen_eq : ((List.range n).map encodeNat).length = n := by simp
    dsimp only [g]; rw [hlen_eq]
    cases n with
    | zero => rfl
    | succ m =>
      have hdiv_lt : (m + 1).div2 < m + 1 := by rw [Nat.div2_val]; omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        List.getD_eq_getElem?_getD, List.getElem?_map, Nat.div2_val]
      rw [List.getElem?_range (by omega)]; simp only [Option.map_some, Option.getD_some]; congr 1
      have hrec := (encodeNat_eq_rec (m + 1)).symm; simpa using hrec)
  exact hf.comp (Primrec.const ()) Primrec.id
private noncomputable def stmtPushVals (tm : FinTM2) (k : tm.K) : tm.Stmt → List (tm.Γ k)
  | .push k' f q =>
    letI := tm.σFin
    (if h : k' = k then (Finset.univ : Finset tm.σ).toList.map fun v => h ▸ f v else []) ++ stmtPushVals tm k q
  | .peek _ _ q => stmtPushVals tm k q
  | .pop _ _ q => stmtPushVals tm k q
  | .load _ q => stmtPushVals tm k q
  | .branch _ q₁ q₂ => stmtPushVals tm k q₁ ++ stmtPushVals tm k q₂
  | .goto _ => []
  | .halt => []
private noncomputable def allSymList (hc : TM2ComputableAux Bool Bool) (k : hc.tm.K) : List (hc.tm.Γ k) :=
  letI := hc.tm.ΛFin
  (if h : k = hc.tm.k₀ then [hc.inputAlphabet.symm false, hc.inputAlphabet.symm true].map (fun x => h ▸ x) else []) ++
  (Finset.univ : Finset hc.tm.Λ).toList.flatMap fun lab => stmtPushVals hc.tm k (hc.tm.m lab)
private theorem mem_allSymList_input (hc : TM2ComputableAux Bool Bool) (b : Bool) :
    hc.inputAlphabet.symm b ∈ allSymList hc hc.tm.k₀ := by
  let _ := hc.tm.ΛFin
  simp only [allSymList, ↓reduceDIte, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]; left
  refine ⟨hc.inputAlphabet.symm b, ?_, rfl⟩
  cases b <;> simp
private theorem mem_stmtPushVals_push (tm : FinTM2) {k : tm.K} {f : tm.σ → tm.Γ k} {q : tm.Stmt} (v : tm.σ) :
    f v ∈ stmtPushVals tm k (.push k f q) := by
  let _ := tm.σFin
  simp only [stmtPushVals, ↓reduceDIte, List.mem_append, List.mem_map, Finset.mem_toList]; left
  exact ⟨v, Finset.mem_univ v, rfl⟩
private def StmtPushesIn (hc : TM2ComputableAux Bool Bool) : hc.tm.Stmt → Prop
  | .push k f q => (∀ v : hc.tm.σ, f v ∈ allSymList hc k) ∧ StmtPushesIn hc q
  | .peek _ _ q => StmtPushesIn hc q
  | .pop _ _ q => StmtPushesIn hc q
  | .load _ q => StmtPushesIn hc q
  | .branch _ q₁ q₂ => StmtPushesIn hc q₁ ∧ StmtPushesIn hc q₂
  | .goto _ => True
  | .halt => True
private theorem stmtPushesIn_of_mem_stmtPushVals (hc : TM2ComputableAux Bool Bool) (q : hc.tm.Stmt)
    (hmem : ∀ k (x : hc.tm.Γ k), x ∈ stmtPushVals hc.tm k q → x ∈ allSymList hc k) :
    StmtPushesIn hc q := by
  induction q with
  | push k' f q ih =>
    constructor
    · intro v; exact hmem k' (f v) (mem_stmtPushVals_push hc.tm v)
    · apply ih
      intro k x hx; apply hmem k x; simp only [stmtPushVals, List.mem_append]; exact Or.inr hx
  | peek _ _ q ih => exact ih hmem
  | pop _ _ q ih => exact ih hmem
  | load _ q ih => exact ih hmem
  | branch _ q₁ q₂ ih₁ ih₂ =>
    constructor
    · exact ih₁ fun k x hx => hmem k x (List.mem_append_left _ hx)
    · exact ih₂ fun k x hx => hmem k x (List.mem_append_right _ hx)
  | goto _ => trivial
  | halt => trivial
private theorem stmtPushesIn_prog (hc : TM2ComputableAux Bool Bool) (lab : hc.tm.Λ) :
    StmtPushesIn hc (hc.tm.m lab) := by
  let _ := hc.tm.ΛFin
  apply stmtPushesIn_of_mem_stmtPushVals
  intro k x hx; simp only [allSymList, List.mem_append, List.mem_flatMap, Finset.mem_toList]
  exact Or.inr ⟨lab, Finset.mem_univ lab, hx⟩
private def symIdx {α : Type*} [DecidableEq α] : List α → α → ℕ
  | [], _ => 0
  | y :: ys, x => if y = x then 0 else symIdx ys x + 1
private theorem getElem?_symIdx {α : Type*} [DecidableEq α] :
    ∀ (xs : List α) (x : α), x ∈ xs → xs[symIdx xs x]? = some x
  | [], _, h => by cases h
  | y :: ys, x, h => by
    by_cases hyx : y = x
    · subst hyx; simp [symIdx]
    · simp only [symIdx, hyx, ↓reduceIte]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact absurd rfl hyx
      · simpa using getElem?_symIdx ys x hmem
private def rawSetStk : ℕ → List ℕ → List (List ℕ) → List (List ℕ)
  | 0, x, _ :: xs => x :: xs
  | 0, _, [] => []
  | i + 1, x, y :: xs => y :: rawSetStk i x xs
  | _ + 1, _, [] => []
private theorem primrec_rawSetStk (i : ℕ) : Primrec (fun p : List ℕ × List (List ℕ) => rawSetStk i p.1 p.2) := by
  induction i with
  | zero =>
    let P := List ℕ × List (List ℕ)
    have hcons : Primrec₂ fun (p : P) (ql : List ℕ × List (List ℕ)) => p.1 :: ql.2 :=
      Primrec.to₂ (Primrec.list_cons.comp
        (Primrec.fst.comp (Primrec.fst : Primrec fun x : P × (List ℕ × List (List ℕ)) => x.1))
        (Primrec.snd.comp (Primrec.snd : Primrec fun x : P × (List ℕ × List (List ℕ)) => x.2)))
    refine (Primrec.list_casesOn (Primrec.snd : Primrec fun p : P => p.2) (Primrec.const []) hcons).of_eq fun p => ?_
    rcases p with ⟨x, S⟩; cases S <;> rfl
  | succ i ih =>
    let P := List ℕ × List (List ℕ)
    have hcons : Primrec₂ fun (p : P) (ql : List ℕ × List (List ℕ)) =>
        ql.1 :: rawSetStk i p.1 ql.2 :=
      Primrec.to₂ (Primrec.list_cons.comp
        (Primrec.fst.comp (Primrec.snd : Primrec fun x : P × (List ℕ × List (List ℕ)) => x.2))
        (ih.comp ((Primrec.fst.comp (Primrec.fst : Primrec fun x : P × (List ℕ × List (List ℕ)) => x.1)).pair
          (Primrec.snd.comp (Primrec.snd :
          Primrec fun x : P × (List ℕ × List (List ℕ)) => x.2)))))
    refine (Primrec.list_casesOn (Primrec.snd : Primrec fun p : P => p.2) (Primrec.const []) hcons).of_eq fun p => ?_
    rcases p with ⟨x, S⟩; cases S <;> rfl
private theorem rawSetStk_length : ∀ (i : ℕ) (x : List ℕ) (S : List (List ℕ)), (rawSetStk i x S).length = S.length
  | 0, _, [] => rfl
  | 0, _, _ :: _ => rfl
  | _ + 1, _, [] => rfl
  | i + 1, x, _ :: xs => by simp [rawSetStk, rawSetStk_length i x xs]
private theorem rawSetStk_getD_self :
    ∀ (i : ℕ) (x : List ℕ) (S : List (List ℕ)), i < S.length → (rawSetStk i x S).getD i [] = x
  | 0, _, [], h => by cases h
  | 0, x, _ :: _, _ => rfl
  | _ + 1, _, [], h => by cases h
  | i + 1, x, _ :: xs, h => by
    simp only [rawSetStk, List.getD_cons_succ]
    exact rawSetStk_getD_self i x xs (by simp only [List.length_cons] at h; omega)
private theorem rawSetStk_getD_ne :
    ∀ (i j : ℕ) (x : List ℕ) (S : List (List ℕ)), j ≠ i → (rawSetStk i x S).getD j [] = S.getD j []
  | 0, 0, _, _, h => absurd rfl h
  | 0, _ + 1, _, [], _ => rfl
  | 0, _ + 1, _, _ :: _, _ => rfl
  | _ + 1, 0, _, [], _ => rfl
  | _ + 1, 0, _, _ :: _, _ => rfl
  | _ + 1, _ + 1, _, [], _ => rfl
  | i + 1, j + 1, x, _ :: xs, h => by
    simp only [rawSetStk, List.getD_cons_succ]; exact rawSetStk_getD_ne i j x xs (fun hji => h (congrArg Nat.succ hji))
private def tabNat {σ : Type*} {nσ : ℕ} (eσ : σ ≃ Fin nσ) (g : σ → ℕ) : List ℕ :=
  List.ofFn fun v : Fin nσ => g (eσ.symm v)
private theorem tabNat_getD {σ : Type*} {nσ : ℕ} (eσ : σ ≃ Fin nσ) (g : σ → ℕ)
    (v : σ) : (tabNat eσ g).getD (eσ v).val 0 = g v := by
  simp only [tabNat, List.getD_eq_getElem?_getD, List.getElem?_ofFn, (eσ v).isLt, ↓reduceDIte,
    Fin.eta, Equiv.symm_apply_apply, Option.getD_some]
private def tabBool {σ : Type*} {nσ : ℕ} (eσ : σ ≃ Fin nσ) (p : σ → Bool) : List Bool :=
  List.ofFn fun v : Fin nσ => p (eσ.symm v)
private theorem tabBool_getD {σ : Type*} {nσ : ℕ} (eσ : σ ≃ Fin nσ) (p : σ → Bool)
    (v : σ) : (tabBool eσ p).getD (eσ v).val false = p v := by
  simp only [tabBool, List.getD_eq_getElem?_getD, List.getElem?_ofFn, (eσ v).isLt, ↓reduceDIte,
    Fin.eta, Equiv.symm_apply_apply, Option.getD_some]
private noncomputable def tabPeek {σ Γk : Type*} {nσ : ℕ} (eσ : σ ≃ Fin nσ) (syms : List Γk)
    (g : σ → Option Γk → σ) : List (List ℕ) :=
  List.ofFn fun v : Fin nσ =>
    List.ofFn fun c : Fin (syms.length + 1) =>
      let opt := Nat.casesOn c.val none fun j => syms[j]?
      (eσ (g (eσ.symm v) opt)).val
private theorem tabPeek_getD {σ Γk : Type*} {nσ : ℕ} (eσ : σ ≃ Fin nσ) (syms : List Γk)
    (g : σ → Option Γk → σ) (v : σ) (hd : Option ℕ) :
    let col := Option.casesOn hd 0 fun j => if j < syms.length then j + 1 else 0
    ((tabPeek eσ syms g).getD (eσ v).val []).getD col 0 = (eσ (g v (hd.bind fun j => syms[j]?))).val := by
  dsimp only
  simp only [tabPeek, List.getD_eq_getElem?_getD, List.getElem?_ofFn, (eσ v).isLt, ↓reduceDIte,
    Option.getD_some, Fin.eta, Equiv.symm_apply_apply]
  cases hd with
  | none => simp
  | some j =>
    dsimp only
    by_cases hj : j < syms.length
    · have hj1 : j + 1 < syms.length + 1 := Nat.succ_lt_succ hj
      simp only [hj, ↓reduceIte, hj1, ↓reduceDIte, Option.getD_some, Option.bind_some]
    · have hnone : syms[j]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hj)
      simp only [hj, ↓reduceIte, Nat.zero_lt_succ, ↓reduceDIte, Option.getD_some, Option.bind_some, hnone]; rfl
private noncomputable def simStmt (hc : TM2ComputableAux Bool Bool)
    {nK nΛ nσ : ℕ} (eK : hc.tm.K ≃ Fin nK) (eΛ : hc.tm.Λ ≃ Fin nΛ) (eσ : hc.tm.σ ≃ Fin nσ) :
    hc.tm.Stmt → ℕ × List (List ℕ) → ℕ × ℕ × List (List ℕ)
  | .push k f q, (v, S) =>
    let tbl := tabNat eσ fun s => symIdx (allSymList hc k) (f s)
    let j := tbl.getD v 0
    let idx := (eK k).val
    simStmt hc eK eΛ eσ q (v, rawSetStk idx (j :: S.getD idx []) S)
  | .peek k f q, (v, S) =>
    let tbl := tabPeek eσ (allSymList hc k) f
    let symsLen := (allSymList hc k).length
    let idx := (eK k).val
    let col := Option.casesOn (motive := fun _ => ℕ) (S.getD idx []).head? 0 fun j => if j < symsLen then j + 1 else 0
    let v' := (tbl.getD v []).getD col 0
    simStmt hc eK eΛ eσ q (v', S)
  | .pop k f q, (v, S) =>
    let tbl := tabPeek eσ (allSymList hc k) f
    let symsLen := (allSymList hc k).length
    let idx := (eK k).val
    let stk := S.getD idx []
    let col := Option.casesOn (motive := fun _ => ℕ) stk.head? 0 fun j => if j < symsLen then j + 1 else 0
    let v' := (tbl.getD v []).getD col 0
    simStmt hc eK eΛ eσ q (v', rawSetStk idx stk.tail S)
  | .load a q, (v, S) =>
    let tbl := tabNat eσ fun s => (eσ (a s)).val
    simStmt hc eK eΛ eσ q (tbl.getD v 0, S)
  | .branch p q₁ q₂, (v, S) =>
    let tbl := tabBool eσ p
    cond (tbl.getD v false) (simStmt hc eK eΛ eσ q₁ (v, S)) (simStmt hc eK eΛ eσ q₂ (v, S))
  | .goto l, (v, S) =>
    let tbl := tabNat eσ fun s => (eΛ (l s)).val + 1
    (tbl.getD v 0, v, S)
  | .halt, (v, S) => (0, v, S)
private theorem computable_simStmt (hc : TM2ComputableAux Bool Bool)
    {nK nΛ nσ : ℕ} (eK : hc.tm.K ≃ Fin nK) (eΛ : hc.tm.Λ ≃ Fin nΛ) (eσ : hc.tm.σ ≃ Fin nσ)
    (q : hc.tm.Stmt) :
    Computable (simStmt hc eK eΛ eσ q) := by
  have hpeek_fn : ∀ (k : hc.tm.K) (f : hc.tm.σ → Option (hc.tm.Γ k) → hc.tm.σ),
      Computable (fun p : ℕ × List (List ℕ) =>
        ((tabPeek eσ (allSymList hc k) f).getD p.1 []).getD
          (Option.casesOn (motive := fun _ => ℕ) (p.2.getD (eK k).val []).head? 0 fun j =>
            if j < (allSymList hc k).length then j + 1 else 0) 0) := by
    intro k f
    have hstk : Computable (fun p : ℕ × List (List ℕ) => p.2.getD (eK k).val []) :=
      (Primrec.list_getD []).to_comp.comp Computable.snd (Computable.const _)
    have hcol : Computable (fun p : ℕ × List (List ℕ) =>
        Option.casesOn (motive := fun _ => ℕ) (p.2.getD (eK k).val []).head? 0 fun j =>
          if j < (allSymList hc k).length then j + 1 else 0) := by
      refine Computable.option_casesOn (Primrec.list_head?.to_comp.comp hstk) (Computable.const 0) ?_
      let P := (ℕ × List (List ℕ)) × ℕ
      exact (Primrec.to₂ (Primrec.ite (PrimrecRel.comp Primrec.nat_lt
        (Primrec.snd : Primrec fun x : P => x.2) (Primrec.const (allSymList hc k).length))
        (Primrec.succ.comp (Primrec.snd : Primrec fun x : P => x.2)) (Primrec.const 0))).to_comp
    exact (Primrec.list_getD 0).to_comp.comp
      ((Primrec.list_getD []).to_comp.comp (Computable.const _) Computable.fst) hcol
  induction q with
  | push k f q ih =>
    dsimp only [simStmt]; refine ih.comp (Computable.fst.pair ?_)
    have hv : Computable (fun p : ℕ × List (List ℕ) =>
        (tabNat eσ fun s => symIdx (allSymList hc k) (f s)).getD p.1 0) :=
      (Primrec.list_getD 0).to_comp.comp (Computable.const _) Computable.fst
    have hstk : Computable (fun p : ℕ × List (List ℕ) => p.2.getD (eK k).val []) :=
      (Primrec.list_getD []).to_comp.comp Computable.snd (Computable.const _)
    exact (primrec_rawSetStk (eK k).val).to_comp.comp ((Computable.list_cons.comp hv hstk).pair Computable.snd)
  | peek k f q ih => exact ih.comp (Computable.pair (hpeek_fn k f) Computable.snd)
  | pop k f q ih =>
    have hstk : Computable (fun p : ℕ × List (List ℕ) => p.2.getD (eK k).val []) :=
      (Primrec.list_getD []).to_comp.comp Computable.snd (Computable.const _)
    exact ih.comp ((hpeek_fn k f).pair ((primrec_rawSetStk (eK k).val).to_comp.comp
      ((Primrec.list_tail.to_comp.comp hstk).pair Computable.snd)))
  | load a q ih =>
    exact ih.comp (((Primrec.list_getD 0).to_comp.comp
      (Computable.const (tabNat eσ fun s => (eσ (a s)).val)) Computable.fst).pair Computable.snd)
  | branch p q₁ q₂ ih₁ ih₂ =>
    exact Computable.cond ((Primrec.list_getD false).to_comp.comp
      (Computable.const (tabBool eσ p)) Computable.fst) ih₁ ih₂
  | goto l =>
    exact ((Primrec.list_getD 0).to_comp.comp
      (Computable.const (tabNat eσ fun s => (eΛ (l s)).val + 1)) Computable.fst).pair Computable.id
  | halt => exact (Computable.const 0).pair Computable.id
private theorem head?_bind_eq_of_map_eq {α β : Type*} (f : α → Option β) (xs : List α)
    (ys : List β) (h : xs.map f = ys.map some) :
    xs.head?.bind f = ys.head? := by
  cases xs with
  | nil => cases ys <;> simp_all
  | cons x xs' =>
    cases ys with
    | nil => simp at h
    | cons y ys' => simp only [List.map_cons, List.cons.injEq] at h; exact h.1
private def RawCfgInv (hc : TM2ComputableAux Bool Bool)
    {nK nΛ nσ : ℕ} (eK : hc.tm.K ≃ Fin nK) (eΛ : hc.tm.Λ ≃ Fin nΛ) (eσ : hc.tm.σ ≃ Fin nσ)
    (cfg : hc.tm.Cfg) (raw : ℕ × ℕ × List (List ℕ)) : Prop :=
  (match cfg.l with
    | none => raw.1 = 0
    | some lab => raw.1 = (eΛ lab).val + 1) ∧
  raw.2.1 = (eσ cfg.var).val ∧
  raw.2.2.length = nK ∧
  ∀ k : hc.tm.K, (raw.2.2.getD (eK k).val []).map (fun j => (allSymList hc k)[j]?) = (cfg.stk k).map some
private theorem simStmt_preserves_inv (hc : TM2ComputableAux Bool Bool)
    {nK nΛ nσ : ℕ} (eK : hc.tm.K ≃ Fin nK) (eΛ : hc.tm.Λ ≃ Fin nΛ) (eσ : hc.tm.σ ≃ Fin nσ)
    (q : hc.tm.Stmt) (hq : StmtPushesIn hc q)
    (v : hc.tm.σ) (stk : ∀ k, List (hc.tm.Γ k)) (S : List (List ℕ))
    (hSlen : S.length = nK)
    (hSstk : ∀ k, (S.getD (eK k).val []).map (fun j => (allSymList hc k)[j]?) = (stk k).map some) :
    RawCfgInv hc eK eΛ eσ (TM2.stepAux q v stk) (simStmt hc eK eΛ eσ q ((eσ v).val, S)) := by
  induction q generalizing v stk S with
  | push k f q ih =>
    rcases hq with ⟨hpush, hq_sub⟩; dsimp only [TM2.stepAux, simStmt]; rw [tabNat_getD]; apply ih hq_sub
    · rw [rawSetStk_length, hSlen]
    · intro k'
      by_cases hk : k' = k
      · subst hk; rw [rawSetStk_getD_self (eK k').val _ S (hSlen ▸ (eK k').isLt)]
        simp only [Function.update_self, List.map_cons]
        rw [getElem?_symIdx (allSymList hc k') (f v) (hpush v), hSstk k']
      · have hne : (eK k').val ≠ (eK k).val := fun heq =>
          hk (eK.injective (Fin.ext heq))
        rw [rawSetStk_getD_ne (eK k).val (eK k').val _ S hne, Function.update_of_ne hk, hSstk k']
  | peek k f q ih =>
    dsimp only [TM2.stepAux, simStmt]; rw [tabPeek_getD]
    rw [head?_bind_eq_of_map_eq _ _ _ (hSstk k)]; exact ih hq (f v (stk k).head?) stk S hSlen hSstk
  | pop k f q ih =>
    dsimp only [TM2.stepAux, simStmt]; rw [tabPeek_getD]; rw [head?_bind_eq_of_map_eq _ _ _ (hSstk k)]; apply ih hq
    · rw [rawSetStk_length, hSlen]
    · intro k'
      by_cases hk : k' = k
      · subst hk; rw [rawSetStk_getD_self (eK k').val _ S (hSlen ▸ (eK k').isLt)]
        simp only [Function.update_self]; have htl := congrArg List.tail (hSstk k'); simpa [List.map_tail] using htl
      · have hne : (eK k').val ≠ (eK k).val := fun heq =>
          hk (eK.injective (Fin.ext heq))
        rw [rawSetStk_getD_ne (eK k).val (eK k').val _ S hne, Function.update_of_ne hk, hSstk k']
  | load a q ih =>
    dsimp only [TM2.stepAux, simStmt]; rw [tabNat_getD]; exact ih hq (a v) stk S hSlen hSstk
  | branch p q₁ q₂ ih₁ ih₂ =>
    dsimp only [TM2.stepAux, simStmt]; rw [tabBool_getD]; cases p v
    · exact ih₂ hq.2 v stk S hSlen hSstk
    · exact ih₁ hq.1 v stk S hSlen hSstk
  | goto l =>
    dsimp only [TM2.stepAux, simStmt]; rw [tabNat_getD]; exact ⟨rfl, rfl, hSlen, hSstk⟩
  | halt => exact ⟨rfl, rfl, hSlen, hSstk⟩
private def dispatchSim {nΛ : ℕ} (f : Fin nΛ → ℕ × List (List ℕ) → ℕ × ℕ × List (List ℕ)) :
    ∀ m ≤ nΛ, ℕ → ℕ × List (List ℕ) → ℕ × ℕ × List (List ℕ)
  | 0, _, _, _ => (0, 0, [])
  | m + 1, hm, i, x =>
    if i == m then f ⟨m, by omega⟩ x else dispatchSim f m (Nat.le_of_succ_le hm) i x
private theorem computable_dispatchSim {nΛ : ℕ} (f : Fin nΛ → ℕ × List (List ℕ) → ℕ × ℕ × List (List ℕ))
    (hf : ∀ j : Fin nΛ, Computable (f j)) (m : ℕ) (hm : m ≤ nΛ) :
    Computable (fun p : ℕ × (ℕ × List (List ℕ)) => dispatchSim f m hm p.1 p.2) := by
  induction m with
  | zero => exact Computable.const (0, 0, [])
  | succ m ih =>
    have hc : Computable (fun p : ℕ × (ℕ × List (List ℕ)) => p.1 == m) :=
      Primrec.beq.to_comp.comp Computable.fst (Computable.const m)
    refine (Computable.cond hc ((hf ⟨m, by omega⟩).comp Computable.snd) (ih (Nat.le_of_succ_le hm))).of_eq fun p => ?_
    conv_rhs => unfold dispatchSim
    cases p.1 == m <;> simp
private theorem dispatchSim_eq {nΛ : ℕ} (f : Fin nΛ → ℕ × List (List ℕ) → ℕ × ℕ × List (List ℕ)) :
    ∀ (m : ℕ) (hm : m ≤ nΛ) {i : ℕ} (hi : i < m) (x : ℕ × List (List ℕ)),
      dispatchSim f m hm i x = f ⟨i, Nat.lt_of_lt_of_le hi hm⟩ x
  | 0, _, _, hi, _ => by cases hi
  | m + 1, hm, i, hi, x => by
    dsimp only [dispatchSim]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · have hne : (i == m) = false := beq_false_of_ne (Nat.ne_of_lt hlt)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact dispatchSim_eq f m (Nat.le_of_succ_le hm) hlt x
    · simp
private theorem computable_bind_iterate {σ : Type*} [Primcodable σ] (g : σ → Option σ) (hg : Computable g) :
    Computable₂ fun (x : σ) (t : ℕ) => (flip Option.bind g)^[t] (some x) := by
  let R := (σ × ℕ) × (ℕ × Option σ)
  have hstep : Computable₂ fun (_ : σ × ℕ) (p : ℕ × Option σ) => p.2.bind g :=
    Computable.to₂ (Computable.option_bind (Computable.snd.comp (Computable.snd : Computable fun r : R => r.2))
      (hg.comp (Computable.snd : Computable fun q : R × σ => q.2)).to₂)
  have hrec := Computable.nat_rec Computable.snd
    (Computable.option_some.comp (Computable.fst : Computable fun p : σ × ℕ => p.1)) hstep
  refine hrec.to₂.of_eq fun p => ?_
  rcases p with ⟨x, t⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Function.iterate_succ', Function.comp_apply] at ih ⊢
    exact congrArg (fun o : Option σ => Option.bind o g) ih
private noncomputable def simStepFn (aux : TM2ComputableAux Bool Bool)
    {nK nΛ nσ : ℕ} (eK : aux.tm.K ≃ Fin nK) (eΛ : aux.tm.Λ ≃ Fin nΛ) (eσ : aux.tm.σ ≃ Fin nσ) :
    ℕ × ℕ × List (List ℕ) → Option (ℕ × ℕ × List (List ℕ)) := fun raw =>
  if raw.1 = 0 then none
  else some (dispatchSim (fun i => simStmt aux eK eΛ eσ (aux.tm.m (eΛ.symm i))) nΛ le_rfl (raw.1 - 1) raw.2)
private noncomputable def rawInitOf (aux : TM2ComputableAux Bool Bool)
    {nK nΛ nσ : ℕ} (eK : aux.tm.K ≃ Fin nK) (eΛ : aux.tm.Λ ≃ Fin nΛ) (eσ : aux.tm.σ ≃ Fin nσ)
    (n : ℕ) : ℕ × ℕ × List (List ℕ) :=
  let encBoolTab : Bool → ℕ := fun b => symIdx (allSymList aux aux.tm.k₀) (aux.inputAlphabet.symm b)
  let inp := (encodeNat n).map encBoolTab
  let stks := rawSetStk (eK aux.tm.k₀).val inp (List.replicate nK [])
  ((eΛ aux.tm.main).val + 1, (eσ aux.tm.initialState).val, stks)
private noncomputable def decodeRawOutFn (aux : TM2ComputableAux Bool Bool)
    {nK : ℕ} (eK : aux.tm.K ≃ Fin nK) (stks : List (List ℕ)) : ℕ :=
  let outSymTab : List (Option Bool) := (allSymList aux aux.tm.k₁).map (fun x => some (aux.outputAlphabet x))
  decodeNat ((stks.getD (eK aux.tm.k₁).val []).filterMap fun j => outSymTab.getD j none)
private noncomputable def rawCheckFn (aux : TM2ComputableAux Bool Bool) {nK : ℕ} (eK : aux.tm.K ≃ Fin nK) :
    Option (ℕ × ℕ × List (List ℕ)) → Option ℕ
  | none => none
  | some raw => if raw.1 = 0 then some (decodeRawOutFn aux eK raw.2.2) else none
private theorem computable_simStepFn (aux : TM2ComputableAux Bool Bool)
    {nK nΛ nσ : ℕ} (eK : aux.tm.K ≃ Fin nK) (eΛ : aux.tm.Λ ≃ Fin nΛ) (eσ : aux.tm.σ ≃ Fin nσ) :
    Computable (simStepFn aux eK eΛ eσ) := by
  let Raw := ℕ × ℕ × List (List ℕ)
  have hdisp : Computable fun raw : Raw =>
      dispatchSim (fun i => simStmt aux eK eΛ eσ (aux.tm.m (eΛ.symm i))) nΛ le_rfl (raw.1 - 1) raw.2 :=
    (computable_dispatchSim _ (fun i => computable_simStmt aux eK eΛ eσ _) nΛ le_rfl).comp
      ((Primrec.pred.to_comp.comp (Computable.fst : Computable fun raw : Raw => raw.1)).pair
        (Computable.snd : Computable fun raw : Raw => raw.2))
  refine (Computable.cond (α := Raw)
    (Primrec.beq.to_comp.comp (Computable.fst : Computable fun raw : Raw => raw.1)
      (Computable.const 0 : Computable fun _ : Raw => 0))
    (Computable.const (none : Option Raw) : Computable fun _ : Raw => none)
    (Computable.option_some.comp hdisp)).of_eq fun raw => ?_
  by_cases h0 : raw.1 = 0 <;> simp [simStepFn, h0]
private theorem computable_rawInitOf (aux : TM2ComputableAux Bool Bool)
    {nK nΛ nσ : ℕ} (eK : aux.tm.K ≃ Fin nK) (eΛ : aux.tm.Λ ≃ Fin nΛ) (eσ : aux.tm.σ ≃ Fin nσ) :
    Computable (rawInitOf aux eK eΛ eσ) := by
  let encBoolTab : Bool → ℕ := fun b => symIdx (allSymList aux aux.tm.k₀) (aux.inputAlphabet.symm b)
  let B := ℕ × Bool
  have hencBool' : Primrec fun p : B => encBoolTab p.2 :=
    (Primrec.cond (Primrec.snd : Primrec fun x : B => x.2)
      (Primrec.const (encBoolTab true) : Primrec fun _ : B => encBoolTab true)
      (Primrec.const (encBoolTab false) : Primrec fun _ : B => encBoolTab false)).of_eq
      fun p => by cases p.2 <;> rfl
  have hinp : Computable fun n : ℕ => (encodeNat n).map encBoolTab :=
    (Primrec.list_map primrec_encodeNat (Primrec.to₂ hencBool')).to_comp
  have hstks : Computable fun n : ℕ =>
      rawSetStk (eK aux.tm.k₀).val ((encodeNat n).map encBoolTab) (List.replicate nK []) :=
    (primrec_rawSetStk (eK aux.tm.k₀).val).to_comp.comp (hinp.pair (Computable.const _))
  exact ((Computable.const ((eΛ aux.tm.main).val + 1)).pair
    ((Computable.const (eσ aux.tm.initialState).val).pair hstks)).of_eq fun _ => rfl
private theorem computable_rawCheckFn (aux : TM2ComputableAux Bool Bool) {nK : ℕ} (eK : aux.tm.K ≃ Fin nK) :
    Computable (rawCheckFn aux eK) := by
  let outSymTab : List (Option Bool) := (allSymList aux aux.tm.k₁).map (fun x => some (aux.outputAlphabet x))
  have hgetOpt : Primrec fun q : List (List ℕ) × ℕ => outSymTab.getD q.2 none :=
    (Primrec.list_getD (none : Option Bool)).comp
      (Primrec.const outSymTab : Primrec fun _ : List (List ℕ) × ℕ => outSymTab)
      (Primrec.snd : Primrec fun q : List (List ℕ) × ℕ => q.2)
  have hfilt : Computable fun stks : List (List ℕ) =>
      (stks.getD (eK aux.tm.k₁).val []).filterMap fun j => outSymTab.getD j none :=
    (Primrec.listFilterMap
      ((Primrec.list_getD []).comp (Primrec.id : Primrec fun stks : List (List ℕ) => stks)
        (Primrec.const (eK aux.tm.k₁).val))
      (Primrec.to₂ hgetOpt)).to_comp
  have hdec : Computable (decodeRawOutFn aux eK) := primrec_decodeNat.to_comp.comp hfilt
  let Raw := ℕ × ℕ × List (List ℕ)
  let Q := Option Raw × Raw
  have hbranch' : Computable fun q : Q =>
      if q.2.1 = 0 then some (decodeRawOutFn aux eK q.2.2.2) else none :=
    (Computable.cond (α := Q)
      (Primrec.beq.to_comp.comp (Computable.fst.comp (Computable.snd : Computable fun q : Q => q.2))
        (Computable.const 0 : Computable fun _ : Q => 0))
      (Computable.option_some.comp
        (hdec.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd : Computable fun q : Q => q.2)))))
      (Computable.const (none : Option ℕ) : Computable fun _ : Q => none)).of_eq fun q => by
      by_cases h0 : q.2.1 = 0 <;> simp [h0]
  refine (Computable.option_bind (Computable.id : Computable fun o : Option Raw => o)
    (Computable.to₂ hbranch')).of_eq fun o => ?_
  cases o <;> rfl
private theorem computable_of_tm2Computable_withEquiv {f : ℕ → ℕ} (hc : TM2Computable encodeNat encodeNat f)
    {nK nΛ nσ : ℕ} (eK : hc.tm.K ≃ Fin nK) (eΛ : hc.tm.Λ ≃ Fin nΛ) (eσ : hc.tm.σ ≃ Fin nσ) :
    Computable f := by
  let tm := hc.tm; let aux := hc.toTM2ComputableAux
  let simStep := simStepFn aux eK eΛ eσ; let rawInitFn := rawInitOf aux eK eΛ eσ
  let rawStepN : ℕ → ℕ → Option (ℕ × ℕ × List (List ℕ)) := fun n t =>
    (flip Option.bind simStep)^[t] (rawInitFn n)
  let Raw := ℕ × ℕ × List (List ℕ)
  have hbind : Computable fun q : Raw × ℕ => (flip Option.bind simStep)^[q.2] (some q.1) :=
    computable_bind_iterate simStep (computable_simStepFn aux eK eΛ eσ)
  have hrawStepN : Computable₂ rawStepN := Computable.to₂ (hbind.comp
    (((computable_rawInitOf aux eK eΛ eσ).comp (Computable.fst : Computable fun p : ℕ × ℕ => p.1)).pair
      (Computable.snd : Computable fun p : ℕ × ℕ => p.2)))
  have hsearch : Partrec fun n : ℕ => Nat.rfindOpt fun t => rawCheckFn aux eK (rawStepN n t) :=
    Partrec.rfindOpt ((computable_rawCheckFn aux eK).comp hrawStepN)
  refine hsearch.of_eq fun n => ?_
  obtain ⟨t₀, ht₀⟩ := hc.outputsFun n
  have ht₀' : (flip Option.bind tm.step)^[t₀] (some (initList tm (List.map hc.inputAlphabet.invFun (encodeNat n)))) =
      Option.map (haltList tm) (some (List.map hc.outputAlphabet.invFun (encodeNat (f n)))) := ht₀
  have hinit_inv : RawCfgInv aux eK eΛ eσ
      (initList tm (List.map hc.inputAlphabet.invFun (encodeNat n))) (rawInitFn n) := by
    refine ⟨rfl, rfl, by simp [rawInitFn, rawInitOf, rawSetStk_length], fun k => ?_⟩
    simp only [rawInitFn, rawInitOf, initList]
    by_cases hk : k = tm.k₀
    · subst hk; rw [rawSetStk_getD_self (eK tm.k₀).val _ _ (by rw [List.length_replicate]; exact (eK tm.k₀).isLt)]
      simp only [↓reduceDIte, eq_mpr_eq_cast, cast_eq, List.map_map]
      exact List.map_congr_left fun b _ =>
        getElem?_symIdx (allSymList aux tm.k₀) (hc.inputAlphabet.invFun b) (mem_allSymList_input aux b)
    · have hne : (eK k).val ≠ (eK tm.k₀).val := fun h => hk (eK.injective (Fin.ext h))
      rw [rawSetStk_getD_ne (eK tm.k₀).val (eK k).val _ _ hne]
      simp only [hk, ↓reduceDIte, List.getD_eq_getElem?_getD, List.getElem?_replicate,
        (eK k).isLt, ↓reduceIte, Option.getD_some, List.map_nil]
  have hstep_sim : ∀ t cfg, (flip Option.bind tm.step)^[t]
        (initList tm (List.map hc.inputAlphabet.invFun (encodeNat n))) = some cfg →
      ∃ raw, rawStepN n t = some raw ∧ RawCfgInv aux eK eΛ eσ cfg raw := by
    intro t; induction t with
    | zero => intro cfg hcfg; cases hcfg; exact ⟨rawInitFn n, rfl, hinit_inv⟩
    | succ t ih =>
      intro cfg' hcfg'; rw [Function.iterate_succ', Function.comp_apply] at hcfg'
      cases hprev : (flip Option.bind tm.step)^[t] (initList tm (List.map hc.inputAlphabet.invFun (encodeNat n))) with
      | none => rw [hprev] at hcfg'; cases hcfg'
      | some cfg =>
        rw [hprev] at hcfg'; change tm.step cfg = some cfg' at hcfg'; obtain ⟨raw, hraw, hinv⟩ := ih cfg hprev
        cases hlab : cfg.l with
        | none =>
          simp only [tm, FinTM2.step, TM2.step] at hcfg'; rcases cfg with ⟨l, var, stk⟩
          cases l <;> cases hlab; cases hcfg'
        | some lab =>
          have hc' : cfg' = TM2.stepAux (tm.m lab) cfg.var cfg.stk := by
            rcases cfg with ⟨l, var, stk⟩; dsimp only at hlab; subst hlab
            change TM2.step tm.m ⟨some lab, var, stk⟩ = some cfg' at hcfg'
            rw [TM2.step] at hcfg'; injection hcfg' with heq; exact heq.symm
          rcases hinv with ⟨hl, hv, hlen, hstk⟩; rw [hlab] at hl; dsimp only at hl
          have hl_ne : raw.1 ≠ 0 := by omega
          have hi_lt : raw.1 - 1 < nΛ := by rw [hl, Nat.add_sub_cancel]; exact (eΛ lab).isLt
          have hstep_raw : simStep raw = some (simStmt aux eK eΛ eσ (tm.m (eΛ.symm ⟨raw.1 - 1, hi_lt⟩)) raw.2) := by
            simp only [simStep, simStepFn, hl_ne, ↓reduceIte, dispatchSim_eq _ nΛ le_rfl hi_lt]; rfl
          have hlab_eq : eΛ.symm ⟨raw.1 - 1, hi_lt⟩ = lab := by
            rw [show (⟨raw.1 - 1, hi_lt⟩ : Fin nΛ) = eΛ lab from Fin.ext (by simp only; omega), Equiv.symm_apply_apply]
          have hraw_next : rawStepN n (t + 1) = some (simStmt aux eK eΛ eσ (tm.m lab) raw.2) := by
            simp only [rawStepN, Function.iterate_succ', Function.comp_apply]
            change (rawStepN n t).bind simStep = _; rw [hraw, Option.bind_some, hstep_raw, hlab_eq]
          refine ⟨simStmt aux eK eΛ eσ (tm.m lab) raw.2, hraw_next, ?_⟩; rw [hc']
          have hr' := simStmt_preserves_inv aux eK eΛ eσ (tm.m lab) (stmtPushesIn_prog aux lab)
            cfg.var cfg.stk raw.2.2 hlen hstk
          rwa [← hv] at hr'
  have hmin : ∀ m < t₀, rawCheckFn aux eK (rawStepN n m) = none := by
    intro m hm
    have hnone_iter : ∀ j, (flip Option.bind tm.step)^[j]
        (initList tm (List.map hc.inputAlphabet.invFun (encodeNat n))) = none →
        ∀ k, (flip Option.bind tm.step)^[j + k]
          (initList tm (List.map hc.inputAlphabet.invFun (encodeNat n))) = none := by
      intro j hj k; induction k with
      | zero => exact hj
      | succ k ih => rw [← Nat.add_assoc, Function.iterate_succ', Function.comp_apply, ih]; rfl
    have hsome : ∃ cfg, (flip Option.bind tm.step)^[m]
        (initList tm (List.map hc.inputAlphabet.invFun (encodeNat n))) = some cfg ∧ cfg.l.isSome := by
      cases hcm : (flip Option.bind tm.step)^[m] (initList tm (List.map hc.inputAlphabet.invFun (encodeNat n))) with
      | none =>
        have hsub := hnone_iter m hcm (t₀ - m)
        rw [Nat.add_sub_of_le (Nat.le_of_lt hm)] at hsub; rw [hsub] at ht₀'; cases ht₀'
      | some cfg =>
        refine ⟨cfg, rfl, ?_⟩
        cases hl : cfg.l with
        | some _ => rfl
        | none =>
          have hstep1 : (flip Option.bind tm.step)^[m + 1]
              (initList tm (List.map hc.inputAlphabet.invFun (encodeNat n))) = none := by
            rw [Function.iterate_succ', Function.comp_apply, hcm]; change tm.step cfg = none
            rcases cfg with ⟨l, var, stk⟩; cases l <;> cases hl; rfl
          have hsub := hnone_iter (m + 1) hstep1 (t₀ - (m + 1))
          rw [Nat.add_sub_of_le (by omega)] at hsub; rw [hsub] at ht₀'; cases ht₀'
    obtain ⟨cfg, hcfg, hsome_l⟩ := hsome; obtain ⟨raw, hraw, hl, _⟩ := hstep_sim m cfg hcfg
    cases hc_l : cfg.l with
    | none => rw [hc_l] at hsome_l; cases hsome_l
    | some lab =>
      rw [hc_l] at hl; dsimp only at hl; have hnz : raw.1 ≠ 0 := by omega
      simp [rawCheckFn, hraw, hnz]
  have hmatch : rawCheckFn aux eK (rawStepN n t₀) = some (f n) := by
    obtain ⟨raw, hraw, hl, _, _, hstk⟩ := hstep_sim t₀ _ ht₀'
    have hnone_l : (haltList tm (List.map hc.outputAlphabet.invFun (encodeNat (f n)))).l = none := rfl
    rw [hnone_l] at hl; dsimp only at hl; have hstk_out := hstk tm.k₁; dsimp only [haltList] at hstk_out
    split_ifs at hstk_out with hkeq
    · let outSymTab : List (Option Bool) := (allSymList aux tm.k₁).map (fun x => some (hc.outputAlphabet x))
      have haux : ∀ (xs : List ℕ) (ys : List Bool),
          xs.map (fun j => (allSymList aux tm.k₁)[j]?) = (ys.map hc.outputAlphabet.invFun).map some →
          xs.filterMap (fun j => outSymTab.getD j none) = ys := by
        intro xs; induction xs with
        | nil => intro ys hy; cases ys <;> simp_all
        | cons j xs ih =>
          intro ys hy; cases ys with
          | nil => simp at hy
          | cons b ys =>
            simp only [List.map_cons, List.cons.injEq] at hy
            have hout : outSymTab.getD j none = some b := by
              simp [outSymTab, List.getD_eq_getElem?_getD, hy.1]
            rw [List.filterMap_cons, hout]; exact congrArg (b :: ·) (ih ys hy.2)
      simp only [rawCheckFn, hraw, hl, ↓reduceIte, decodeRawOutFn]
      change some (decodeNat ((raw.2.2.getD (eK tm.k₁).val []).filterMap
        (fun j => outSymTab.getD j none))) = some (f n)
      rw [haux _ (encodeNat (f n)) hstk_out, decode_encodeNat]
    · exact absurd rfl hkeq
  have hrf : t₀ ∈ Nat.rfind fun t => (rawCheckFn aux eK (rawStepN n t)).isSome :=
    Nat.mem_rfind.mpr ⟨by simp [hmatch], fun {m} hm => by simp [hmin m hm]⟩
  exact Part.eq_some_iff.mpr (by rw [Nat.rfindOpt, Part.mem_bind_iff]; exact ⟨t₀, hrf, by simp [hmatch]⟩)
private theorem computable_of_tm2ComputableAux {f : ℕ → ℕ} (hc : TM2Computable encodeNat encodeNat f) : Computable f :=
  let _ := hc.tm.kFin
  let _ := hc.tm.ΛFin
  let _ := hc.tm.σFin
  computable_of_tm2Computable_withEquiv hc
    (Fintype.equivFin hc.tm.K) (Fintype.equivFin hc.tm.Λ) (Fintype.equivFin hc.tm.σ)

end TM2Bridge

/-- Any function computed by a Mathlib `FinTM2` multi-stack machine under `Computability.encodeNat`
is `Computable`. -/
theorem computable_of_tm2Computable {f : ℕ → ℕ}
    (hc : TM2Computable encodeNat encodeNat f) : Computable f :=
  computable_of_tm2ComputableAux hc

/-- Any `TM2Decidable` predicate on a `Primcodable` type is a Mathlib `ComputablePred`. -/
theorem computablePred_of_tm2Decidable {α : Type*} [Primcodable α] {p : α → Prop}
    (hp : TM2Decidable p) : ComputablePred p := by
  rcases hp with ⟨f, ⟨hc⟩, hiff⟩
  refine ComputablePred.computable_iff.mpr ⟨fun a => f (Encodable.encode a) == 1, ?_, ?_⟩
  · exact Primrec.beq.to_comp.comp ((computable_of_tm2Computable hc).comp Computable.encode) (Computable.const 1)
  · funext a
    simp [← hiff a]

/-! ## Section 2: Exact `MailboxSynchronizabilityWanted` Formal Specification -/

/-- Tagged directed message `(sender, receiver, payload)` between network participants. -/
abbrev Message := ℕ × ℕ × ℕ

/-- Communication action: `(isSend, message)` where `true` sends and `false` receives. -/
abbrev Action := Bool × Message

/-- Labeled transition `(srcState, action, dstState)` of a participant automaton. -/
abbrev Transition := ℕ × Action × ℕ

/-- Communicating finite-state automaton `(initialState, transitions, finalStates)`. -/
abbrev Automaton := ℕ × List Transition × List ℕ

/-- Network of communicating automata indexed by `ℕ` via `List.getD`. -/
abbrev Network := List Automaton

/-- Lookup automaton of participant `p` in network `N`, defaulting to an empty inert automaton.
-/
def automaton (N : Network) (p : ℕ) : Automaton :=
  N.getD p (0, [], [])
private theorem automaton_nil_of_ge {N : Network} {p : ℕ} (h : N.length ≤ p) : (automaton N p).2.1 = [] := by
  simp [automaton, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
private theorem automaton_init_of_ge {N : Network} {p : ℕ} (h : N.length ≤ p) : (automaton N p).1 = 0 := by
  simp [automaton, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

/-- Well-formedness of a CFSM network: every transition at valid index `p < N.length` involves
distinct valid endpoints `m.1 ≠ m.2.1` inside `N.length` with sender/receiver consistency. -/
def WellFormed (N : Network) : Prop :=
  ∀ p < N.length, ∀ (s : ℕ) (b : Bool) (m : Message) (s' : ℕ),
    (s, (b, m), s') ∈ (automaton N p).2.1 →
      m.1 ≠ m.2.1 ∧ m.1 < N.length ∧ m.2.1 < N.length ∧ (b = true → m.1 = p) ∧ (b = false → m.2.1 = p)

/-- Asynchronous mailbox configuration: per-participant local control state and per-receiver FIFO
incoming mailbox queue. -/
@[ext]
structure MailboxConfig where
  -- Control state of each participant `p`.
  state : ℕ → ℕ
  -- Incoming FIFO mailbox buffer at each receiver `q`.
  buffer : ℕ → List Message

/-- Asynchronous single-step mailbox semantics: sending appends to receiver `m.2.1`'s mailbox;
receiving consumes from the head of receiver `m.2.1`'s mailbox. -/
inductive MailboxStep (N : Network) : MailboxConfig → Action → MailboxConfig → Prop
  | send (c : MailboxConfig) (m : Message) (s' : ℕ) (h : (c.state m.1, (true, m), s') ∈ (automaton N m.1).2.1) :
      MailboxStep N c (true, m)
        ⟨Function.update c.state m.1 s', Function.update c.buffer m.2.1 (c.buffer m.2.1 ++ [m])⟩
  | receive (c : MailboxConfig) (m : Message) (s' : ℕ) (rest : List Message)
      (h : (c.state m.2.1, (false, m), s') ∈ (automaton N m.2.1).2.1)
      (hb : c.buffer m.2.1 = m :: rest) :
      MailboxStep N c (false, m) ⟨Function.update c.state m.2.1 s', Function.update c.buffer m.2.1 rest⟩

/-- Multi-step asynchronous mailbox execution trace. -/
inductive MailboxRun (N : Network) : MailboxConfig → List Action → MailboxConfig → Prop
  | nil (c : MailboxConfig) : MailboxRun N c [] c
  | cons {c c' c'' : MailboxConfig} {act : Action} {e : List Action} :
      MailboxStep N c act c' → MailboxRun N c' e c'' → MailboxRun N c (act :: e) c''

/-- Initial mailbox configuration with every participant at `(automaton N p).1` and empty queues.
-/
def mailboxInit (N : Network) : MailboxConfig :=
  ⟨fun p => (automaton N p).1, fun _ => []⟩

/-- Global finality predicate: every participant `p < N.length` sits in an accepting state of its
local automaton. -/
def IsFinal (N : Network) (st : ℕ → ℕ) : Prop :=
  ∀ p < N.length, st p ∈ (automaton N p).2.2

/-- Projected sequence of send messages extracted from an asynchronous action trace. -/
def sends (e : List Action) : List Message :=
  e.filterMap fun act => if act.1 then some act.2 else none

/-- Asynchronous mailbox send-trace language of network `N`. -/
def mailboxTraces (N : Network) : Set (List Message) :=
  {w | ∃ (e : List Action) (c : MailboxConfig), MailboxRun N (mailboxInit N) e c ∧ IsFinal N c.state ∧ sends e = w}

/-- Single synchronous rendezvous transition between sender `m.1` and receiver `m.2.1`. -/
inductive SyncStep (N : Network) : (ℕ → ℕ) → Message → (ℕ → ℕ) → Prop
  | mk (st : ℕ → ℕ) (m : Message) (s₁ s₂ : ℕ) (h₁ : (st m.1, (true, m), s₁) ∈ (automaton N m.1).2.1)
      (h₂ : (st m.2.1, (false, m), s₂) ∈ (automaton N m.2.1).2.1) :
      SyncStep N st m (Function.update (Function.update st m.1 s₁) m.2.1 s₂)

/-- Multi-step synchronous rendezvous execution trace. -/
inductive SyncRun (N : Network) : (ℕ → ℕ) → List Message → (ℕ → ℕ) → Prop
  | nil (st : ℕ → ℕ) : SyncRun N st [] st
  | cons {st st' st'' : ℕ → ℕ} {m : Message} {w : List Message} :
      SyncStep N st m st' → SyncRun N st' w st'' → SyncRun N st (m :: w) st''

/-- Synchronous rendezvous message-trace language of network `N`. -/
def syncTraces (N : Network) : Set (List Message) :=
  {w | ∃ st : ℕ → ℕ, SyncRun N (fun p => (automaton N p).1) w st ∧ IsFinal N st}

/-- **Mailbox Synchronizability (`MailboxSynchronizabilityWanted`):**
network `N` is synchronizable iff its asynchronous mailbox send-trace language equals its
synchronous rendezvous trace language. -/
def Synchronizable (N : Network) : Prop :=
  mailboxTraces N = syncTraces N

/-! ## Section 3: Exact Minsky `2`-Counter Reduction & Undecidability (`not_tm2Decidable_synchronizable`) -/

section MinskyReduction

/-- Canonical directed message `(0, 1, a)` from participant `0` to participant `1`. -/
def msg01 (a : ℕ) : Message := (0, 1, a)

/-- Canonical directed relay message `(1, 0, a)` from participant `1` back to participant `0`. -/
def msg10 (a : ℕ) : Message := (1, 0, a)

/-- Checks whether program counter `pc` halts `prog` immediately (`none` or `some .halt`). -/
def isHaltingPC (prog : List (MinskyInstr 2)) (pc : ℕ) : Bool :=
  match prog[pc]? with
  | none => true
  | some .halt => true
  | some _ => false

/-- Control state in automaton `0` implementing entry to instruction `pc`: halting state `2` or
gadget base `3 + 12 * pc`. -/
def targetState (prog : List (MinskyInstr 2)) (pc : ℕ) : ℕ :=
  if isHaltingPC prog pc then 2 else 3 + 12 * pc

/-- Transition gadget for instruction `ins` at program counter `pc`, updating the unary queue
encoding `0^c₀ ++ [1] ++ 2^c₁ ++ [3]` inside automaton `0`. -/
def instrEdges (prog : List (MinskyInstr 2)) (pc : ℕ) : MinskyInstr 2 → List Transition
  | .halt => []
  | .inc r next =>
    let base := 3 + 12 * pc
    if r.val = 0 then
      [ (base, (false, msg10 0), base + 1), (base + 1, (true, msg01 0), base), (base, (false, msg10 1), base + 2),
        (base + 2, (true, msg01 0), base + 3),
        (base + 3, (true, msg01 1), base + 4),
        (base + 4, (false, msg10 2), base + 5),
        (base + 5, (true, msg01 2), base + 4),
        (base + 4, (false, msg10 3), base + 6),
        (base + 6, (true, msg01 3), targetState prog next) ]
    else
      [ (base, (false, msg10 0), base + 1), (base + 1, (true, msg01 0), base), (base, (false, msg10 1), base + 2),
        (base + 2, (true, msg01 1), base + 3),
        (base + 3, (false, msg10 2), base + 4),
        (base + 4, (true, msg01 2), base + 3),
        (base + 3, (false, msg10 3), base + 5),
        (base + 5, (true, msg01 2), base + 6),
        (base + 6, (true, msg01 3), targetState prog next) ]
  | .decJump r nz ns =>
    let base := 3 + 12 * pc
    if r.val = 0 then
      [ (base, (false, msg10 1), base + 1), (base + 1, (true, msg01 1), base + 2),
        (base + 2, (false, msg10 2), base + 3),
        (base + 3, (true, msg01 2), base + 2),
        (base + 2, (false, msg10 3), base + 4),
        (base + 4, (true, msg01 3), targetState prog nz),
        (base, (false, msg10 0), base + 5),
        (base + 5, (false, msg10 0), base + 6),
        (base + 6, (true, msg01 0), base + 5),
        (base + 5, (false, msg10 1), base + 7),
        (base + 7, (true, msg01 1), base + 8),
        (base + 8, (false, msg10 2), base + 9),
        (base + 9, (true, msg01 2), base + 8),
        (base + 8, (false, msg10 3), base + 10),
        (base + 10, (true, msg01 3), targetState prog ns) ]
    else
      [ (base, (false, msg10 0), base + 1), (base + 1, (true, msg01 0), base), (base, (false, msg10 1), base + 2),
        (base + 2, (true, msg01 1), base + 3),
        (base + 3, (false, msg10 3), base + 4),
        (base + 4, (true, msg01 3), targetState prog nz),
        (base + 3, (false, msg10 2), base + 5),
        (base + 5, (false, msg10 2), base + 6),
        (base + 6, (true, msg01 2), base + 5),
        (base + 5, (false, msg10 3), base + 7),
        (base + 7, (true, msg01 3), targetState prog ns) ]

/-- Automaton `0` encoding the finite control of `M : Minsky2CM` plus initialization pushing `[1, 3]`.
-/
def minskyAut0 (M : Minsky2CM) : Automaton :=
  (0,
   [(0, (true, msg01 1), 1), (1, (true, msg01 3), targetState M.prog 0)] ++
     (List.range M.prog.length).flatMap (fun pc => instrEdges M.prog pc (M.prog.getD pc .halt)),
   [2])

/-- Stateless FIFO relay automaton `1`: echoes every symbol `a ∈ {0, 1, 2, 3}` received on `0→1`
back onto `1→0`. -/
def relayEdges : List Transition :=
  [ (0, (false, msg01 0), 1), (1, (true, msg10 0), 0), (0, (false, msg01 1), 2), (2, (true, msg10 1), 0),
    (0, (false, msg01 2), 3), (3, (true, msg10 2), 0),
    (0, (false, msg01 3), 4), (4, (true, msg10 3), 0) ]

/-- Relay automaton `1` with initial and unique accepting state `0`. -/
def minskyAut1 : Automaton :=
  (0, relayEdges, [0])

/-- Two-participant well-formed CFSM network simulating `M : Minsky2CM` (`Brand–Zafiropulo '83`
FIFO tape-rotation reduction). -/
def encodeMinskyNetwork (M : Minsky2CM) : Network :=
  [minskyAut0 M, minskyAut1]
private theorem trans_inj {s₁ s₂ : ℕ} {a₁ a₂ : Action} {t₁ t₂ : ℕ} (h : (s₁, a₁, t₁) = (s₂, a₂, t₂)) :
    s₁ = s₂ ∧ a₁.1 = a₂.1 ∧ a₁.2 = a₂.2 ∧ t₁ = t₂ := by
  rcases Prod.mk.inj h with ⟨h1, h2⟩
  rcases Prod.mk.inj h2 with ⟨h3, h4⟩
  rcases Prod.mk.inj h3 with ⟨h31, h32⟩; exact ⟨h1, h31, h32, h4⟩
private theorem instrEdges_wellFormed (prog : List (MinskyInstr 2)) (pc : ℕ)
    (ins : MinskyInstr 2) {s : ℕ} {b : Bool} {m : Message} {s' : ℕ}
    (h : (s, (b, m), s') ∈ instrEdges prog pc ins) :
    3 + 12 * pc ≤ s ∧ s < 3 + 12 * pc + 11 ∧
    m.1 ≠ m.2.1 ∧ m.1 < 2 ∧ m.2.1 < 2 ∧ (b = true → m.1 = 0) ∧ (b = false → m.2.1 = 0) ∧
    (∃ a ≤ 3, (b = true ∧ m = msg01 a) ∨ (b = false ∧ m = msg10 a)) := by
  have hdone : ∀ {b : Bool} {m : Message}, (∃ a ≤ 3, (b = true ∧ m = msg01 a) ∨ (b = false ∧ m = msg10 a)) →
      m.1 ≠ m.2.1 ∧ m.1 < 2 ∧ m.2.1 < 2 ∧ (b = true → m.1 = 0) ∧ (b = false → m.2.1 = 0) ∧
      (∃ a ≤ 3, (b = true ∧ m = msg01 a) ∨ (b = false ∧ m = msg10 a)) := by
    rintro b m ⟨a, ha, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      exact ⟨by simp [msg01, msg10], by simp [msg01, msg10], by simp [msg01, msg10],
        by intro h_; cases h_ <;> rfl, by intro h_; cases h_ <;> rfl, ⟨a, ha, by simp⟩⟩
  cases ins with
  | halt => simp [instrEdges] at h
  | inc r next =>
    dsimp only [instrEdges] at h; split_ifs at h with hr <;>
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h | h | h | h <;>
        obtain ⟨hs, hb, hm, _⟩ := trans_inj h <;> subst hs hb hm <;>
        exact ⟨by omega, by omega, hdone <| by
          first | exact ⟨0, by decide, Or.inl ⟨rfl, rfl⟩⟩ | exact ⟨0, by decide, Or.inr ⟨rfl, rfl⟩⟩ |
            exact ⟨1, by decide, Or.inl ⟨rfl, rfl⟩⟩ | exact ⟨1, by decide, Or.inr ⟨rfl, rfl⟩⟩ |
            exact ⟨2, by decide, Or.inl ⟨rfl, rfl⟩⟩ | exact ⟨2, by decide, Or.inr ⟨rfl, rfl⟩⟩ |
            exact ⟨3, by decide, Or.inl ⟨rfl, rfl⟩⟩ | exact ⟨3, by decide, Or.inr ⟨rfl, rfl⟩⟩⟩
  | decJump r nz ns =>
    dsimp only [instrEdges] at h; split_ifs at h with hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        obtain ⟨hs, hb, hm, _⟩ := trans_inj h <;> subst hs hb hm <;>
        exact ⟨by omega, by omega, hdone <| by
          first | exact ⟨0, by decide, Or.inl ⟨rfl, rfl⟩⟩ | exact ⟨0, by decide, Or.inr ⟨rfl, rfl⟩⟩ |
            exact ⟨1, by decide, Or.inl ⟨rfl, rfl⟩⟩ | exact ⟨1, by decide, Or.inr ⟨rfl, rfl⟩⟩ |
            exact ⟨2, by decide, Or.inl ⟨rfl, rfl⟩⟩ | exact ⟨2, by decide, Or.inr ⟨rfl, rfl⟩⟩ |
            exact ⟨3, by decide, Or.inl ⟨rfl, rfl⟩⟩ | exact ⟨3, by decide, Or.inr ⟨rfl, rfl⟩⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h | h | h | h | h | h | h | h <;>
        obtain ⟨hs, hb, hm, _⟩ := trans_inj h <;> subst hs hb hm <;>
        exact ⟨by omega, by omega, hdone <| by
          first | exact ⟨0, by decide, Or.inl ⟨rfl, rfl⟩⟩ | exact ⟨0, by decide, Or.inr ⟨rfl, rfl⟩⟩ |
            exact ⟨1, by decide, Or.inl ⟨rfl, rfl⟩⟩ | exact ⟨1, by decide, Or.inr ⟨rfl, rfl⟩⟩ |
            exact ⟨2, by decide, Or.inl ⟨rfl, rfl⟩⟩ | exact ⟨2, by decide, Or.inr ⟨rfl, rfl⟩⟩ |
            exact ⟨3, by decide, Or.inl ⟨rfl, rfl⟩⟩ | exact ⟨3, by decide, Or.inr ⟨rfl, rfl⟩⟩⟩

/-- Every encoded Minsky CFSM network is `WellFormed`. -/
theorem wellFormed_encodeMinskyNetwork (M : Minsky2CM) :
    WellFormed (encodeMinskyNetwork M) := by
  intro p hp s b m s' hmem; dsimp only [encodeMinskyNetwork, List.length_cons, List.length_nil] at hp
  interval_cases p
  · simp only [automaton, encodeMinskyNetwork, List.getD_cons_zero, minskyAut0,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_range] at hmem
    rcases hmem with (h | h) | ⟨pc, _, hpc⟩
    · obtain ⟨_, rfl, rfl, _⟩ := trans_inj h
      exact ⟨by decide, by simp [encodeMinskyNetwork, msg01],
        by simp [encodeMinskyNetwork, msg01], fun _ => rfl, by simp⟩
    · obtain ⟨_, rfl, rfl, _⟩ := trans_inj h
      exact ⟨by decide, by simp [encodeMinskyNetwork, msg01],
        by simp [encodeMinskyNetwork, msg01], fun _ => rfl, by simp⟩
    · obtain ⟨_, _, hne, h1, h2, hb1, hb2, _⟩ := instrEdges_wellFormed M.prog pc _ hpc; exact ⟨hne, h1, h2, hb1, hb2⟩
  · simp only [automaton, encodeMinskyNetwork, List.getD_cons_succ, List.getD_cons_zero,
      minskyAut1, relayEdges, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h <;>
      obtain ⟨_, rfl, rfl, _⟩ := trans_inj h <;>
      exact ⟨by decide, by simp [encodeMinskyNetwork, msg01, msg10],
        by simp [encodeMinskyNetwork, msg01, msg10],
        by intro h_; cases h_ <;> rfl, by intro h_; cases h_ <;> rfl⟩
private def instTemplateEdge (a : ℕ × ℕ × ℕ) (e : ℕ × Action × Bool × Bool × ℕ) : Transition :=
  (a.1 + e.1, e.2.1, cond e.2.2.1 (cond e.2.2.2.1 a.2.2 a.2.1) (a.1 + e.2.2.2.2))
private theorem primrec_instTemplateEdge :
    Primrec₂ (α := ℕ × ℕ × ℕ) (β := ℕ × Action × Bool × Bool × ℕ) instTemplateEdge := by
  let P := (ℕ × ℕ × ℕ) × (ℕ × Action × Bool × Bool × ℕ)
  have hdst : Primrec (fun p : P =>
      cond p.2.2.2.1 (cond p.2.2.2.2.1 p.1.2.2 p.1.2.1) (p.1.1 + p.2.2.2.2.2)) :=
    Primrec.cond (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.cond (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  exact Primrec.to₂ ((Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair hdst))
private def inc0Tbl : List (ℕ × Action × Bool × Bool × ℕ) :=
  [(0, (false, msg10 0), false, false, 1), (1, (true, msg01 0), false, false, 0),
   (0, (false, msg10 1), false, false, 2), (2, (true, msg01 0), false, false, 3),
   (3, (true, msg01 1), false, false, 4), (4, (false, msg10 2), false, false, 5),
   (5, (true, msg01 2), false, false, 4), (4, (false, msg10 3), false, false, 6),
   (6, (true, msg01 3), true, false, 0)]
private def inc1Tbl : List (ℕ × Action × Bool × Bool × ℕ) :=
  [(0, (false, msg10 0), false, false, 1), (1, (true, msg01 0), false, false, 0),
   (0, (false, msg10 1), false, false, 2), (2, (true, msg01 1), false, false, 3),
   (3, (false, msg10 2), false, false, 4), (4, (true, msg01 2), false, false, 3),
   (3, (false, msg10 3), false, false, 5), (5, (true, msg01 2), false, false, 6),
   (6, (true, msg01 3), true, false, 0)]
private def dec0Tbl : List (ℕ × Action × Bool × Bool × ℕ) :=
  [(0, (false, msg10 1), false, false, 1), (1, (true, msg01 1), false, false, 2),
   (2, (false, msg10 2), false, false, 3), (3, (true, msg01 2), false, false, 2),
   (2, (false, msg10 3), false, false, 4), (4, (true, msg01 3), true, false, 0),
   (0, (false, msg10 0), false, false, 5), (5, (false, msg10 0), false, false, 6),
   (6, (true, msg01 0), false, false, 5), (5, (false, msg10 1), false, false, 7),
   (7, (true, msg01 1), false, false, 8), (8, (false, msg10 2), false, false, 9),
   (9, (true, msg01 2), false, false, 8), (8, (false, msg10 3), false, false, 10),
   (10, (true, msg01 3), true, true, 0)]
private def dec1Tbl : List (ℕ × Action × Bool × Bool × ℕ) :=
  [(0, (false, msg10 0), false, false, 1), (1, (true, msg01 0), false, false, 0),
   (0, (false, msg10 1), false, false, 2), (2, (true, msg01 1), false, false, 3),
   (3, (false, msg10 3), false, false, 4), (4, (true, msg01 3), true, false, 0),
   (3, (false, msg10 2), false, false, 5), (5, (false, msg10 2), false, false, 6),
   (6, (true, msg01 2), false, false, 5), (5, (false, msg10 3), false, false, 7),
   (7, (true, msg01 3), true, true, 0)]

/-- `minskyAut0` is primitive recursive in `M : Minsky2CM`. -/
private theorem primrec_minskyAut0 : Primrec minskyAut0 := by
  have hprog : Primrec (fun M : Minsky2CM => M.prog) :=
    Primrec.of_equiv (α := List (MinskyInstr 2)) (e := minsky2CMEquiv)
  let L := List (MinskyInstr 2)
  have helem : Primrec (fun p : L × ℕ => p.1[p.2]?) := Primrec.list_getElem?.comp Primrec.fst Primrec.snd
  have hgetD : Primrec (fun p : L × ℕ => p.1.getD p.2 .halt) :=
    (Primrec.list_getD (.halt : MinskyInstr 2)).comp Primrec.fst Primrec.snd
  have hhaltPC : Primrec (fun p : L × ℕ => isHaltingPC p.1 p.2) := by
    have hcase : Primrec (fun q : (L × ℕ) × MinskyInstr 2 =>
        match minskyInstr2Equiv q.2 with | none => true | some _ => false) := by
      have hm := (Primrec.of_equiv (α := Option ((Bool × ℕ) ⊕ (Bool × ℕ × ℕ)))
        (e := minskyInstr2Equiv)).comp (Primrec.snd : Primrec fun q : (L × ℕ) × MinskyInstr 2 => q.2)
      exact (Primrec.option_casesOn hm (Primrec.const true) (Primrec.const false).to₂).of_eq
        fun q => by cases minskyInstr2Equiv q.2 <;> rfl
    exact (Primrec.option_casesOn helem (Primrec.const true) (Primrec.to₂ hcase)).of_eq fun p => by
      cases h : p.1[p.2]? with
      | none => simp [isHaltingPC, h]
      | some ins => cases ins <;> simp [isHaltingPC, h, minskyInstr2Equiv]
  have htarget : Primrec (fun p : L × ℕ => targetState p.1 p.2) :=
    (Primrec.cond hhaltPC (Primrec.const 2)
      (Primrec.nat_add.comp (Primrec.const 3) (Primrec.nat_mul.comp (Primrec.const 12) Primrec.snd))).of_eq fun p => by
      by_cases h : isHaltingPC p.1 p.2 <;> simp [targetState, h]
  have mapTbl : ∀ tbl : List (ℕ × Action × Bool × Bool × ℕ),
      Primrec (fun a : ℕ × ℕ × ℕ => tbl.map (instTemplateEdge a)) := fun tbl =>
    Primrec.list_map (Primrec.const tbl : Primrec fun _ : ℕ × ℕ × ℕ => tbl) primrec_instTemplateEdge
  let IncArg := (L × ℕ) × (Bool × ℕ)
  have hincArgs : Primrec (fun q : IncArg => (3 + 12 * q.1.2, targetState q.1.1 q.2.2, 0)) :=
    (Primrec.nat_add.comp (Primrec.const 3)
      (Primrec.nat_mul.comp (Primrec.const 12) (Primrec.snd.comp Primrec.fst))).pair
      ((htarget.comp ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp Primrec.snd))).pair (Primrec.const 0))
  have hincEdges : Primrec (fun q : IncArg =>
      cond q.2.1 (inc1Tbl.map (instTemplateEdge (3 + 12 * q.1.2, targetState q.1.1 q.2.2, 0)))
        (inc0Tbl.map (instTemplateEdge (3 + 12 * q.1.2, targetState q.1.1 q.2.2, 0)))) :=
    Primrec.cond (Primrec.fst.comp Primrec.snd) ((mapTbl inc1Tbl).comp hincArgs) ((mapTbl inc0Tbl).comp hincArgs)
  let DecArg := (L × ℕ) × (Bool × ℕ × ℕ)
  have hdecArgs : Primrec (fun q : DecArg =>
      (3 + 12 * q.1.2, targetState q.1.1 q.2.2.1, targetState q.1.1 q.2.2.2)) :=
    (Primrec.nat_add.comp (Primrec.const 3)
      (Primrec.nat_mul.comp (Primrec.const 12) (Primrec.snd.comp Primrec.fst))).pair
      ((htarget.comp ((Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))).pair
        (htarget.comp ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  have hdecEdges : Primrec (fun q : DecArg =>
      cond q.2.1 (dec1Tbl.map (instTemplateEdge
        (3 + 12 * q.1.2, targetState q.1.1 q.2.2.1, targetState q.1.1 q.2.2.2)))
        (dec0Tbl.map (instTemplateEdge (3 + 12 * q.1.2, targetState q.1.1 q.2.2.1, targetState q.1.1 q.2.2.2)))) :=
    Primrec.cond (Primrec.fst.comp Primrec.snd) ((mapTbl dec1Tbl).comp hdecArgs) ((mapTbl dec0Tbl).comp hdecArgs)
  have hinstr : Primrec₂ fun (prog : L) (pc : ℕ) => instrEdges prog pc (prog.getD pc .halt) := by
    have heq := (Primrec.of_equiv (α := Option ((Bool × ℕ) ⊕ (Bool × ℕ × ℕ))) (e := minskyInstr2Equiv)).comp hgetD
    let SumArg := (L × ℕ) × ((Bool × ℕ) ⊕ (Bool × ℕ × ℕ))
    have hg1 : Primrec₂ fun (a : SumArg) (x : Bool × ℕ) =>
        cond x.1 (inc1Tbl.map (instTemplateEdge (3 + 12 * a.1.2, targetState a.1.1 x.2, 0)))
          (inc0Tbl.map (instTemplateEdge (3 + 12 * a.1.2, targetState a.1.1 x.2, 0))) :=
      Primrec.to₂ (hincEdges.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
    have hg2 : Primrec₂ fun (a : SumArg) (x : Bool × ℕ × ℕ) =>
        cond x.1 (dec1Tbl.map (instTemplateEdge (3 + 12 * a.1.2, targetState a.1.1 x.2.1, targetState a.1.1 x.2.2)))
          (dec0Tbl.map (instTemplateEdge (3 + 12 * a.1.2, targetState a.1.1 x.2.1, targetState a.1.1 x.2.2))) :=
      Primrec.to₂ (hdecEdges.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
    have hsum := Primrec.sumCasesOn (Primrec.snd : Primrec fun q : SumArg => q.2) hg1 hg2
    have hfun : Primrec fun p : L × ℕ => instrEdges p.1 p.2 (p.1.getD p.2 .halt) :=
      (Primrec.option_casesOn heq (Primrec.const ([] : List Transition)) (Primrec.to₂ hsum)).of_eq fun p => by
        cases h : p.1.getD p.2 .halt with
        | halt => simp [minskyInstr2Equiv, instrEdges]
        | inc r next =>
          rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1) with rfl | rfl <;>
            simp [minskyInstr2Equiv, instrEdges, inc0Tbl, inc1Tbl, instTemplateEdge]
        | decJump r nz ns =>
          rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1) with rfl | rfl <;>
            simp [minskyInstr2Equiv, instrEdges, dec0Tbl, dec1Tbl, instTemplateEdge]
    exact Primrec.to₂ hfun
  have hflat := Primrec.list_flatMap (Primrec.list_range.comp Primrec.list_length) hinstr
  have hhead : Primrec (fun prog : L =>
      [(0, (true, msg01 1), 1), (1, (true, msg01 3), targetState prog 0)]) :=
    Primrec.list_cons.comp (Primrec.const (0, (true, msg01 1), 1))
      (Primrec.list_cons.comp
        ((Primrec.const 1).pair ((Primrec.const (true, msg01 3)).pair
          (htarget.comp (Primrec.id.pair (Primrec.const 0)))))
        (Primrec.const []))
  exact ((Primrec.const 0).pair ((Primrec.list_append.comp hhead hflat).pair (Primrec.const [2]))).comp hprog

/-- `encodeMinskyNetwork` is primitive recursive (`Primrec`). -/
theorem primrec_encodeMinskyNetwork : Primrec encodeMinskyNetwork :=
  Primrec.list_cons.comp primrec_minskyAut0 (Primrec.const [minskyAut1])

/-- Synchronous execution of `encodeMinskyNetwork M` deadlocks after at most 1 step (`(0,0) → (1,2)`),
so `syncTraces (encodeMinskyNetwork M) = ∅`. -/
theorem syncTraces_encodeMinskyNetwork_eq_empty (M : Minsky2CM) :
    syncTraces (encodeMinskyNetwork M) = ∅ := by
  ext w; simp only [syncTraces, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨st, hrun, hfin⟩
  cases hrun with
  | nil =>
    have hf0 := hfin 0 (by simp [encodeMinskyNetwork]); simp [automaton, encodeMinskyNetwork, minskyAut0] at hf0
  | @cons _ st₁ _ m w' hs hrest =>
    cases hs with
    | mk s₁ s₂ h₁ h₂ =>
      have hm1 : m.1 < 2 := by
        by_contra hge
        rw [automaton_nil_of_ge (by simp [encodeMinskyNetwork]; omega)] at h₁; cases h₁
      have hm0 : m.1 = 0 ∧ m = msg01 1 ∧ s₁ = 1 := by
        interval_cases h0 : m.1
        · simp only [automaton, encodeMinskyNetwork, List.getD_cons_zero, minskyAut0,
            List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_flatMap, List.mem_range] at h₁
          rcases h₁ with (h | h) | ⟨pc, _, hpc⟩
          · obtain ⟨_, _, rfl, rfl⟩ := trans_inj h; exact ⟨rfl, rfl, rfl⟩
          · exact absurd (trans_inj h).1 (by decide)
          · obtain ⟨hge3, _⟩ := instrEdges_wellFormed M.prog pc _ hpc; omega
        · simp only [automaton, encodeMinskyNetwork, List.getD_cons_succ, List.getD_cons_zero,
            minskyAut1, relayEdges, List.mem_cons, List.not_mem_nil, or_false] at h₁
          rcases h₁ with h | h | h | h | h | h | h | h <;>
            obtain ⟨hsrc, hb, _⟩ := trans_inj h <;> simp at hsrc hb
      rcases hm0 with ⟨_, rfl, rfl⟩
      have hs₂ : s₂ = 2 := by
        simp only [automaton, encodeMinskyNetwork, msg01, List.getD_cons_succ,
          List.getD_cons_zero, minskyAut1, relayEdges, List.mem_cons, List.not_mem_nil,
          or_false] at h₂
        rcases h₂ with h | h | h | h | h | h | h | h <;>
          obtain ⟨_, hb, hm_eq, hdst⟩ := trans_inj h <;>
          first | exact hdst | exact False.elim (Bool.noConfusion hb) |
            (have heq := congrArg (fun x : Message => x.2.2) hm_eq; simp at heq)
      subst hs₂
      cases hrest with
      | nil =>
        have hf0 := hfin 0 (by simp [encodeMinskyNetwork])
        simp [automaton, encodeMinskyNetwork, minskyAut0, Function.update, msg01] at hf0
      | @cons _ st₂ _ m₂ w'' hs₂ _ =>
        cases hs₂ with
        | mk t₁ t₂ _ g₂ =>
          dsimp only [msg01] at g₂
          have gm2 : m₂.2.1 < 2 := by
            by_contra hge
            rw [automaton_nil_of_ge (by simp [encodeMinskyNetwork]; omega)] at g₂; cases g₂
          interval_cases hm2 : m₂.2.1
          · rw [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), Function.update_self] at g₂
            simp only [automaton, encodeMinskyNetwork, List.getD_cons_zero, minskyAut0,
              List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
              List.mem_flatMap, List.mem_range] at g₂
            rcases g₂ with (h | h) | ⟨pc, _, hpc⟩
            · exact absurd (trans_inj h).1 (by decide)
            · exact False.elim (Bool.noConfusion (trans_inj h).2.1)
            · obtain ⟨hge3, _⟩ := instrEdges_wellFormed M.prog pc _ hpc; omega
          · rw [Function.update_self] at g₂
            simp only [automaton, encodeMinskyNetwork, List.getD_cons_succ, List.getD_cons_zero,
              minskyAut1, relayEdges, List.mem_cons, List.not_mem_nil, or_false] at g₂
            rcases g₂ with h | h | h | h | h | h | h | h <;>
              obtain ⟨hsrc, hb, _⟩ := trans_inj h <;> simp at hsrc hb
private theorem mailboxRun_trans {N : Network} {c₁ c₂ c₃ : MailboxConfig} {e₁ e₂ : List Action}
    (h₁ : MailboxRun N c₁ e₁ c₂) (h₂ : MailboxRun N c₂ e₂ c₃) :
    MailboxRun N c₁ (e₁ ++ e₂) c₃ := by
  induction h₁ with
  | nil => exact h₂
  | cons hs _ ih => exact MailboxRun.cons hs (ih h₂)
private theorem mailboxRun_single {N : Network} {c₁ c₂ : MailboxConfig} {act : Action}
    (h : MailboxStep N c₁ act c₂) : MailboxRun N c₁ [act] c₂ :=
  MailboxRun.cons h (MailboxRun.nil c₂)
private def streamTokens (c0 c1 : ℕ) : List ℕ := List.replicate c0 0 ++ [1] ++ List.replicate c1 2 ++ [3]
private theorem isHaltingPC_iff (M : Minsky2CM) (cfg : Minsky2Config) :
    isHaltingPC M.prog cfg.pc = true ↔ minskyStep M cfg = none := by
  unfold isHaltingPC minskyStep
  cases M.prog[cfg.pc]? with
  | none => simp
  | some ins => cases ins <;> simp; split_ifs <;> simp
private def mCfg (s0 : ℕ) (b0 b1 : List Message) : MailboxConfig :=
  ⟨fun p => if p = 0 then s0 else 0, fun p => if p = 0 then b0 else if p = 1 then b1 else []⟩
private theorem mCfg_eq {s0 s0' : ℕ} {b0 b0' b1 b1' : List Message}
    (hs : s0 = s0') (h0 : b0 = b0') (h1 : b1 = b1') : mCfg s0 b0 b1 = mCfg s0' b0' b1' := by
  subst hs h0 h1; rfl
private theorem mem_relayEdges_recv {M : Minsky2CM} {a : ℕ} (ha : a ≤ 3) :
    (0, (false, msg01 a), a + 1) ∈ (automaton (encodeMinskyNetwork M) 1).2.1 := by
  interval_cases a <;> simp [automaton, encodeMinskyNetwork, minskyAut1, relayEdges]
private theorem mem_relayEdges_send {M : Minsky2CM} {a : ℕ} (ha : a ≤ 3) :
    (a + 1, (true, msg10 a), 0) ∈ (automaton (encodeMinskyNetwork M) 1).2.1 := by
  interval_cases a <;> simp [automaton, encodeMinskyNetwork, minskyAut1, relayEdges]
private theorem mailboxRun_congr {N : Network} {c1 c1' c2 c2' : MailboxConfig} {e e' : List Action}
    (h1 : c1 = c1') (he : e = e') (h2 : c2 = c2') (hr : MailboxRun N c1 e c2) :
    MailboxRun N c1' e' c2' := h1 ▸ he ▸ h2 ▸ hr
private theorem relay_one (M : Minsky2CM) (st0 a : ℕ) (ha : a ≤ 3) (rest b0 : List Message) :
    ∃ e, MailboxRun (encodeMinskyNetwork M) (mCfg st0 b0 (msg01 a :: rest)) e (mCfg st0 (b0 ++ [msg10 a]) rest) := by
  let c0 := mCfg st0 b0 (msg01 a :: rest)
  let c1 : MailboxConfig := ⟨Function.update c0.state 1 (a + 1), Function.update c0.buffer 1 rest⟩
  let c2 : MailboxConfig := ⟨Function.update c1.state 1 0, Function.update c1.buffer 0 (c1.buffer 0 ++ [msg10 a])⟩
  have h1 : MailboxStep (encodeMinskyNetwork M) c0 (false, msg01 a) c1 :=
    MailboxStep.receive c0 (msg01 a) (a + 1) rest
      (by simpa [c0, mCfg, msg01] using mem_relayEdges_recv ha) (by simp [c0, mCfg, msg01])
  have h2 : MailboxStep (encodeMinskyNetwork M) c1 (true, msg10 a) c2 :=
    MailboxStep.send c1 (msg10 a) 0
      (by
        change (c1.state 1, (true, msg10 a), 0) ∈ (automaton (encodeMinskyNetwork M) 1).2.1
        have hst : c1.state 1 = a + 1 := by simp [c1, Function.update]
        rw [hst]; exact mem_relayEdges_send ha)
  have hc2 : c2 = mCfg st0 (b0 ++ [msg10 a]) rest := by
    dsimp only [c2, c1, c0, mCfg]; congr 1
    · funext p; by_cases hp0 : p = 0 <;> by_cases hp1 : p = 1 <;>
        simp [Function.update, hp0, hp1]
    · funext p; by_cases hp0 : p = 0 <;> by_cases hp1 : p = 1 <;>
        simp [Function.update, hp0, hp1]
  exact ⟨_, hc2 ▸ mailboxRun_trans (mailboxRun_single h1) (mailboxRun_single h2)⟩
private theorem relay_word (M : Minsky2CM) (st0 : ℕ) : ∀ (w : List ℕ), (∀ a ∈ w, a ≤ 3) → ∀ b0 rest : List Message,
    ∃ e, MailboxRun (encodeMinskyNetwork M) (mCfg st0 b0 (w.map msg01 ++ rest)) e (mCfg st0 (b0 ++ w.map msg10) rest)
  | [], _, b0, rest => ⟨[], by simpa using MailboxRun.nil _⟩
  | a :: w, hw, b0, rest => by
    obtain ⟨e1, h1⟩ := relay_one M st0 a (hw a (by simp)) (w.map msg01 ++ rest) b0
    obtain ⟨e2, h2⟩ := relay_word M st0 w (fun x hx => hw x (by simp [hx])) (b0 ++ [msg10 a]) rest
    exact ⟨_, mailboxRun_congr rfl rfl (by simp [mCfg, List.append_assoc]) (mailboxRun_trans h1 h2)⟩
private theorem aut0_send_step (M : Minsky2CM) (s s' a : ℕ)
    (he : (s, (true, msg01 a), s') ∈ (automaton (encodeMinskyNetwork M) 0).2.1)
    (b0 b1 : List Message) :
    MailboxStep (encodeMinskyNetwork M) (mCfg s b0 b1) (true, msg01 a) (mCfg s' b0 (b1 ++ [msg01 a])) := by
  have hs := MailboxStep.send (mCfg s b0 b1) (msg01 a) s' (by simpa [mCfg, msg01] using he)
  have heq : MailboxConfig.mk (Function.update (mCfg s b0 b1).state (msg01 a).1 s')
      (Function.update (mCfg s b0 b1).buffer (msg01 a).2.1 ((mCfg s b0 b1).buffer (msg01 a).2.1 ++ [msg01 a])) =
      mCfg s' b0 (b1 ++ [msg01 a]) := by
    dsimp only [mCfg, msg01]; congr 1
    · funext p; by_cases hp0 : p = 0 <;> simp [Function.update, hp0]
    · funext p; by_cases hp0 : p = 0 <;> by_cases hp1 : p = 1 <;>
        simp [Function.update, hp0, hp1]
  exact heq ▸ hs
private theorem aut0_recv_step (M : Minsky2CM) (s s' a : ℕ)
    (he : (s, (false, msg10 a), s') ∈ (automaton (encodeMinskyNetwork M) 0).2.1)
    (b0 b1 : List Message) :
    MailboxStep (encodeMinskyNetwork M) (mCfg s (msg10 a :: b0) b1) (false, msg10 a) (mCfg s' b0 b1) := by
  have hs := MailboxStep.receive (mCfg s (msg10 a :: b0) b1) (msg10 a) s' b0
    (by simpa [mCfg, msg10] using he) (by simp [mCfg, msg10])
  have heq : MailboxConfig.mk (Function.update (mCfg s (msg10 a :: b0) b1).state (msg10 a).2.1 s')
      (Function.update (mCfg s (msg10 a :: b0) b1).buffer (msg10 a).2.1 b0) = mCfg s' b0 b1 := by
    dsimp only [mCfg, msg10]; congr 1
    · funext p; by_cases hp0 : p = 0 <;> simp [Function.update, hp0]
    · funext p; by_cases hp0 : p = 0 <;> simp [Function.update, hp0]
  exact heq ▸ hs
private theorem aut0_copy_loop (M : Minsky2CM) (s_loop s_mid a : ℕ)
    (hr : (s_loop, (false, msg10 a), s_mid) ∈ (automaton (encodeMinskyNetwork M) 0).2.1)
    (hs : (s_mid, (true, msg01 a), s_loop) ∈ (automaton (encodeMinskyNetwork M) 0).2.1) :
    ∀ (k : ℕ) (b0 b1 : List Message), ∃ e,
      MailboxRun (encodeMinskyNetwork M) (mCfg s_loop ((List.replicate k a).map msg10 ++ b0) b1) e
        (mCfg s_loop b0 (b1 ++ (List.replicate k a).map msg01))
  | 0, b0, b1 => ⟨[], by simpa using MailboxRun.nil _⟩
  | k + 1, b0, b1 => by
    have h1 := aut0_recv_step M s_loop s_mid a hr ((List.replicate k a).map msg10 ++ b0) b1
    have h2 := aut0_send_step M s_mid s_loop a hs ((List.replicate k a).map msg10 ++ b0) b1
    obtain ⟨e3, h3⟩ := aut0_copy_loop M s_loop s_mid a hr hs k b0 (b1 ++ [msg01 a])
    exact ⟨_, mailboxRun_congr rfl rfl (by simp [mCfg, List.replicate_succ, List.append_assoc])
      (MailboxRun.cons h1 (MailboxRun.cons h2 h3))⟩
private theorem mem_aut0_of_instr (M : Minsky2CM) (pc : ℕ) (ins : MinskyInstr 2)
    (hpc : M.prog[pc]? = some ins) {t : Transition}
    (ht : t ∈ instrEdges M.prog pc ins) :
    t ∈ (automaton (encodeMinskyNetwork M) 0).2.1 := by
  have hlt : pc < M.prog.length := by
    by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hpc; cases hpc
  simp only [automaton, encodeMinskyNetwork, List.getD_cons_zero, minskyAut0,
    List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨pc, hlt, by simpa [List.getD_eq_getElem?_getD, hpc] using ht⟩
private theorem forward_step_sim (M : Minsky2CM) (cfg cfg' : Minsky2Config) (hstep : minskyStep M cfg = some cfg') :
    ∃ e, MailboxRun (encodeMinskyNetwork M)
      (mCfg (targetState M.prog cfg.pc) [] ((streamTokens (cfg.regs 0) (cfg.regs 1)).map msg01)) e
      (mCfg (targetState M.prog cfg'.pc) [] ((streamTokens (cfg'.regs 0) (cfg'.regs 1)).map msg01)) := by
  have hnot : isHaltingPC M.prog cfg.pc = false := by
    cases h : isHaltingPC M.prog cfg.pc with
    | false => rfl
    | true => rw [(isHaltingPC_iff M cfg).mp h] at hstep; cases hstep
  rw [show targetState M.prog cfg.pc = 3 + 12 * cfg.pc by simp [targetState, hnot]]
  have hstream_le : ∀ (c0 c1 : ℕ), ∀ a ∈ streamTokens c0 c1, a ≤ 3 := by
    intro c0 c1 a ha
    simp only [streamTokens, List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ((⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩) | rfl <;> decide
  obtain ⟨eR, hR⟩ := relay_word M (3 + 12 * cfg.pc) (streamTokens (cfg.regs 0) (cfg.regs 1)) (hstream_le _ _) [] []
  simp only [List.nil_append, List.append_nil] at hR; unfold minskyStep at hstep
  cases hpc : M.prog[cfg.pc]? with
  | none => rw [hpc] at hstep; cases hstep
  | some ins =>
    rw [hpc] at hstep
    let base := 3 + 12 * cfg.pc
    have hm : ∀ t ∈ instrEdges M.prog cfg.pc ins, t ∈ (automaton (encodeMinskyNetwork M) 0).2.1 :=
      fun t ht => mem_aut0_of_instr M cfg.pc ins hpc ht
    let r0m := (List.replicate (cfg.regs 0) 0).map msg01
    let r1m := (List.replicate (cfg.regs 1) 2).map msg01
    let r1i := (List.replicate (cfg.regs 1) 2).map msg10
    have hR_exp : MailboxRun (encodeMinskyNetwork M)
        (mCfg base [] ((streamTokens (cfg.regs 0) (cfg.regs 1)).map msg01)) eR
        (mCfg base ((List.replicate (cfg.regs 0) 0).map msg10 ++ msg10 1 :: (r1i ++ [msg10 3])) []) :=
      mailboxRun_congr rfl rfl (mCfg_eq rfl (by simp [streamTokens, r1i, List.append_assoc]) rfl) hR
    cases ins with
    | halt => cases hstep
    | inc r next =>
      injection hstep with hcfg'; subst hcfg'
      rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1) with rfl | rfl
      · obtain ⟨_, hA⟩ := aut0_copy_loop M base (base + 1) 0 (hm _ (by simp [instrEdges, base]))
          (hm _ (by simp [instrEdges, base])) (cfg.regs 0) (msg10 1 :: (r1i ++ [msg10 3])) []
        simp only [List.nil_append] at hA
        have s2 := aut0_recv_step M base (base + 2) 1 (hm _ (by simp [instrEdges, base])) (r1i ++ [msg10 3]) r0m
        have s3 := aut0_send_step M (base + 2) (base + 3) 0 (hm _ (by simp [instrEdges, base])) (r1i ++ [msg10 3]) r0m
        have s4 := aut0_send_step M (base + 3) (base + 4) 1 (hm _ (by simp [instrEdges, base]))
          (r1i ++ [msg10 3]) (r0m ++ [msg01 0])
        obtain ⟨_, hB⟩ := aut0_copy_loop M (base + 4) (base + 5) 2 (hm _ (by simp [instrEdges, base]))
          (hm _ (by simp [instrEdges, base])) (cfg.regs 1) [msg10 3] (r0m ++ [msg01 0] ++ [msg01 1])
        have s7 := aut0_recv_step M (base + 4) (base + 6) 3 (hm _ (by simp [instrEdges, base])) []
          (r0m ++ [msg01 0] ++ [msg01 1] ++ r1m)
        have s8 := aut0_send_step M (base + 6) (targetState M.prog next) 3 (hm _ (by simp [instrEdges, base])) []
          (r0m ++ [msg01 0] ++ [msg01 1] ++ r1m)
        exact ⟨_, mailboxRun_congr rfl rfl
          (mCfg_eq rfl rfl (by simp [Function.update, streamTokens, r0m, r1m, List.replicate_succ',
            List.append_assoc]))
          (mailboxRun_trans hR_exp (mailboxRun_trans hA (MailboxRun.cons s2 (MailboxRun.cons s3
            (MailboxRun.cons s4 (mailboxRun_trans hB (MailboxRun.cons s7 (mailboxRun_single s8))))))))⟩
      · obtain ⟨_, hA⟩ := aut0_copy_loop M base (base + 1) 0 (hm _ (by simp [instrEdges, base]))
          (hm _ (by simp [instrEdges, base])) (cfg.regs 0) (msg10 1 :: (r1i ++ [msg10 3])) []
        simp only [List.nil_append] at hA
        have s2 := aut0_recv_step M base (base + 2) 1 (hm _ (by simp [instrEdges, base])) (r1i ++ [msg10 3]) r0m
        have s3 := aut0_send_step M (base + 2) (base + 3) 1 (hm _ (by simp [instrEdges, base])) (r1i ++ [msg10 3]) r0m
        obtain ⟨_, hB⟩ := aut0_copy_loop M (base + 3) (base + 4) 2 (hm _ (by simp [instrEdges, base]))
          (hm _ (by simp [instrEdges, base])) (cfg.regs 1) [msg10 3] (r0m ++ [msg01 1])
        have s6 := aut0_recv_step M (base + 3) (base + 5) 3 (hm _ (by simp [instrEdges, base])) []
          (r0m ++ [msg01 1] ++ r1m)
        have s7 := aut0_send_step M (base + 5) (base + 6) 2 (hm _ (by simp [instrEdges, base])) []
          (r0m ++ [msg01 1] ++ r1m)
        have s8 := aut0_send_step M (base + 6) (targetState M.prog next) 3 (hm _ (by simp [instrEdges, base])) []
          (r0m ++ [msg01 1] ++ r1m ++ [msg01 2])
        exact ⟨_, mailboxRun_congr rfl rfl
          (mCfg_eq rfl rfl (by simp [Function.update, streamTokens, r0m, r1m, List.replicate_succ',
            List.append_assoc]))
          (mailboxRun_trans hR_exp (mailboxRun_trans hA (MailboxRun.cons s2 (MailboxRun.cons s3
            (mailboxRun_trans hB (MailboxRun.cons s6 (MailboxRun.cons s7 (mailboxRun_single s8))))))))⟩
    | decJump r nz ns =>
      rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1) with rfl | rfl
      · by_cases h0 : cfg.regs 0 = 0
        · simp only [h0, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
          have hR' : MailboxRun (encodeMinskyNetwork M)
              (mCfg base [] ((streamTokens (cfg.regs 0) (cfg.regs 1)).map msg01)) eR
              (mCfg base (msg10 1 :: (r1i ++ [msg10 3])) []) :=
            mailboxRun_congr rfl rfl (mCfg_eq rfl (by simp [h0]) rfl) hR_exp
          have s0 := aut0_recv_step M base (base + 1) 1 (hm _ (by simp [instrEdges, base])) (r1i ++ [msg10 3]) []
          have s1 := aut0_send_step M (base + 1) (base + 2) 1 (hm _ (by simp [instrEdges, base])) (r1i ++ [msg10 3]) []
          simp only [List.nil_append] at s1
          obtain ⟨_, hB⟩ := aut0_copy_loop M (base + 2) (base + 3) 2 (hm _ (by simp [instrEdges, base]))
            (hm _ (by simp [instrEdges, base])) (cfg.regs 1) [msg10 3] [msg01 1]
          have s4 := aut0_recv_step M (base + 2) (base + 4) 3 (hm _ (by simp [instrEdges, base])) [] ([msg01 1] ++ r1m)
          have s5 := aut0_send_step M (base + 4) (targetState M.prog nz) 3 (hm _ (by simp [instrEdges, base])) []
            ([msg01 1] ++ r1m)
          exact ⟨_, mailboxRun_congr rfl rfl (mCfg_eq rfl rfl (by simp [streamTokens, h0, r1m]))
            (mailboxRun_trans hR' (MailboxRun.cons s0 (MailboxRun.cons s1
              (mailboxRun_trans hB (MailboxRun.cons s4 (mailboxRun_single s5))))))⟩
        · simp only [h0, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
          obtain ⟨c0p, hc0p⟩ := Nat.exists_eq_succ_of_ne_zero h0
          let c0m := (List.replicate c0p 0).map msg01; let c0i := (List.replicate c0p 0).map msg10
          have hR' : MailboxRun (encodeMinskyNetwork M)
              (mCfg base [] ((streamTokens (cfg.regs 0) (cfg.regs 1)).map msg01)) eR
              (mCfg base (msg10 0 :: (c0i ++ (msg10 1 :: (r1i ++ [msg10 3])))) []) :=
            mailboxRun_congr rfl rfl (mCfg_eq rfl (by simp [hc0p, c0i, List.replicate_succ]) rfl) hR_exp
          have sDrop := aut0_recv_step M base (base + 5) 0 (hm _ (by simp [instrEdges, base]))
            (c0i ++ (msg10 1 :: (r1i ++ [msg10 3]))) []
          obtain ⟨_, hA⟩ := aut0_copy_loop M (base + 5) (base + 6) 0 (hm _ (by simp [instrEdges, base]))
            (hm _ (by simp [instrEdges, base])) c0p (msg10 1 :: (r1i ++ [msg10 3])) []
          simp only [List.nil_append] at hA
          have s9 := aut0_recv_step M (base + 5) (base + 7) 1 (hm _ (by simp [instrEdges, base])) (r1i ++ [msg10 3]) c0m
          have s10 := aut0_send_step M (base + 7) (base + 8) 1 (hm _ (by simp [instrEdges, base]))
            (r1i ++ [msg10 3]) c0m
          obtain ⟨_, hB⟩ := aut0_copy_loop M (base + 8) (base + 9) 2 (hm _ (by simp [instrEdges, base]))
            (hm _ (by simp [instrEdges, base])) (cfg.regs 1) [msg10 3] (c0m ++ [msg01 1])
          have s13 := aut0_recv_step M (base + 8) (base + 10) 3 (hm _ (by simp [instrEdges, base])) []
            (c0m ++ [msg01 1] ++ r1m)
          have s14 := aut0_send_step M (base + 10) (targetState M.prog ns) 3 (hm _ (by simp [instrEdges, base])) []
            (c0m ++ [msg01 1] ++ r1m)
          exact ⟨_, mailboxRun_congr rfl rfl
            (mCfg_eq rfl rfl (by simp [Function.update, hc0p, streamTokens, c0m, r1m, List.append_assoc]))
            (mailboxRun_trans hR' (MailboxRun.cons sDrop (mailboxRun_trans hA (MailboxRun.cons s9
              (MailboxRun.cons s10 (mailboxRun_trans hB (MailboxRun.cons s13 (mailboxRun_single s14))))))))⟩
      · by_cases h1 : cfg.regs 1 = 0
        · simp only [h1, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
          have hR' : MailboxRun (encodeMinskyNetwork M)
              (mCfg base [] ((streamTokens (cfg.regs 0) (cfg.regs 1)).map msg01)) eR
              (mCfg base ((List.replicate (cfg.regs 0) 0).map msg10 ++ [msg10 1, msg10 3]) []) :=
            mailboxRun_congr rfl rfl (mCfg_eq rfl (by simp [h1, r1i]) rfl) hR_exp
          obtain ⟨_, hA⟩ := aut0_copy_loop M base (base + 1) 0 (hm _ (by simp [instrEdges, base]))
            (hm _ (by simp [instrEdges, base])) (cfg.regs 0) [msg10 1, msg10 3] []
          simp only [List.nil_append] at hA
          have s2 := aut0_recv_step M base (base + 2) 1 (hm _ (by simp [instrEdges, base])) [msg10 3] r0m
          have s3 := aut0_send_step M (base + 2) (base + 3) 1 (hm _ (by simp [instrEdges, base])) [msg10 3] r0m
          have s4 := aut0_recv_step M (base + 3) (base + 4) 3 (hm _ (by simp [instrEdges, base])) [] (r0m ++ [msg01 1])
          have s5 := aut0_send_step M (base + 4) (targetState M.prog nz) 3 (hm _ (by simp [instrEdges, base])) []
            (r0m ++ [msg01 1])
          exact ⟨_, mailboxRun_congr rfl rfl (mCfg_eq rfl rfl (by simp [streamTokens, h1, r0m, List.append_assoc]))
            (mailboxRun_trans hR' (mailboxRun_trans hA
              (MailboxRun.cons s2 (MailboxRun.cons s3 (MailboxRun.cons s4 (mailboxRun_single s5))))))⟩
        · simp only [h1, ↓reduceIte, Option.some.injEq] at hstep; subst hstep
          obtain ⟨c1p, hc1p⟩ := Nat.exists_eq_succ_of_ne_zero h1
          let c1m := (List.replicate c1p 2).map msg01; let c1i := (List.replicate c1p 2).map msg10
          have hR' : MailboxRun (encodeMinskyNetwork M)
              (mCfg base [] ((streamTokens (cfg.regs 0) (cfg.regs 1)).map msg01)) eR
              (mCfg base ((List.replicate (cfg.regs 0) 0).map msg10 ++ msg10 1 :: msg10 2 :: (c1i ++ [msg10 3])) []) :=
            mailboxRun_congr rfl rfl (mCfg_eq rfl (by simp [hc1p, r1i, c1i, List.replicate_succ]) rfl) hR_exp
          obtain ⟨_, hA⟩ := aut0_copy_loop M base (base + 1) 0 (hm _ (by simp [instrEdges, base]))
            (hm _ (by simp [instrEdges, base])) (cfg.regs 0) (msg10 1 :: msg10 2 :: (c1i ++ [msg10 3])) []
          simp only [List.nil_append] at hA
          have s2 := aut0_recv_step M base (base + 2) 1 (hm _ (by simp [instrEdges, base]))
            (msg10 2 :: (c1i ++ [msg10 3])) r0m
          have s3 := aut0_send_step M (base + 2) (base + 3) 1 (hm _ (by simp [instrEdges, base]))
            (msg10 2 :: (c1i ++ [msg10 3])) r0m
          have sDrop := aut0_recv_step M (base + 3) (base + 5) 2 (hm _ (by simp [instrEdges, base]))
            (c1i ++ [msg10 3]) (r0m ++ [msg01 1])
          obtain ⟨_, hB⟩ := aut0_copy_loop M (base + 5) (base + 6) 2 (hm _ (by simp [instrEdges, base]))
            (hm _ (by simp [instrEdges, base])) c1p [msg10 3] (r0m ++ [msg01 1])
          have s9 := aut0_recv_step M (base + 5) (base + 7) 3 (hm _ (by simp [instrEdges, base])) []
            (r0m ++ [msg01 1] ++ c1m)
          have s10 := aut0_send_step M (base + 7) (targetState M.prog ns) 3 (hm _ (by simp [instrEdges, base])) []
            (r0m ++ [msg01 1] ++ c1m)
          exact ⟨_, mailboxRun_congr rfl rfl
            (mCfg_eq rfl rfl (by simp [Function.update, hc1p, streamTokens, r0m, c1m, List.append_assoc]))
            (mailboxRun_trans hR' (mailboxRun_trans hA (MailboxRun.cons s2 (MailboxRun.cons s3
              (MailboxRun.cons sDrop (mailboxRun_trans hB (MailboxRun.cons s9 (mailboxRun_single s10))))))))⟩
private theorem detStepN_succ_right {α : Type*} (f : α → Option α) :
    ∀ (t : ℕ) (a : α), detStepN f (t + 1) a = (detStepN f t a).bind f
  | 0, _ => by simp [detStepN]
  | t + 1, a => by
    change (f a).bind (detStepN f (t + 1)) = ((f a).bind (detStepN f t)).bind f
    rw [Option.bind_assoc]; congr 1; funext b; exact detStepN_succ_right f t b
private theorem forward_halting_to_mailbox (M : Minsky2CM) (hhalt : MinskyHaltsFrom M (mkCfg2 0 0 0)) :
    (mailboxTraces (encodeMinskyNetwork M)).Nonempty := by
  have hsteps : ∀ t cfg, minskyStepN M t (mkCfg2 0 0 0) = some cfg →
      ∃ e, MailboxRun (encodeMinskyNetwork M) (mailboxInit (encodeMinskyNetwork M)) e
        (mCfg (targetState M.prog cfg.pc) [] ((streamTokens (cfg.regs 0) (cfg.regs 1)).map msg01)) := by
    intro t
    induction t with
    | zero =>
      intro cfg hcfg; cases hcfg
      have h0 : (0, (true, msg01 1), 1) ∈ (automaton (encodeMinskyNetwork M) 0).2.1 := by
        simp [automaton, encodeMinskyNetwork, minskyAut0]
      have h1 : (1, (true, msg01 3), targetState M.prog 0) ∈ (automaton (encodeMinskyNetwork M) 0).2.1 := by
        simp [automaton, encodeMinskyNetwork, minskyAut0]
      have s0 := aut0_send_step M 0 1 1 h0 [] []
      have s1 := aut0_send_step M 1 (targetState M.prog 0) 3 h1 [] [msg01 1]
      exact ⟨_, mailboxRun_congr (by
        dsimp only [mailboxInit, mCfg]; congr 1
        · funext p; cases p with
          | zero => simp [automaton, encodeMinskyNetwork, minskyAut0]
          | succ p => cases p <;> simp [automaton, encodeMinskyNetwork, minskyAut1]
        · funext p; by_cases hp0 : p = 0 <;> by_cases hp1 : p = 1 <;> simp [hp0, hp1])
        rfl (mCfg_eq (by simp [mkCfg2]) rfl (by simp [mkCfg2, streamTokens]))
        (MailboxRun.cons s0 (mailboxRun_single s1))⟩
    | succ t ih =>
      intro cfg' hcfg'; rw [minskyStepN, detStepN_succ_right] at hcfg'
      cases hprev : minskyStepN M t (mkCfg2 0 0 0) with
      | none =>
        have hnone : detStepN (minskyStep M) t (mkCfg2 0 0 0) = none := hprev; rw [hnone] at hcfg'; cases hcfg'
      | some cfg =>
        have hsome : detStepN (minskyStep M) t (mkCfg2 0 0 0) = some cfg := hprev
        rw [hsome, Option.bind_some] at hcfg'; obtain ⟨e₁, hrun₁⟩ := ih cfg hprev
        obtain ⟨e₂, hrun₂⟩ := forward_step_sim M cfg cfg' hcfg'; exact ⟨e₁ ++ e₂, mailboxRun_trans hrun₁ hrun₂⟩
  obtain ⟨t, c_end, hrun_end, hnone⟩ := hhalt; obtain ⟨e, he⟩ := hsteps t c_end hrun_end
  have hhalt_pc : isHaltingPC M.prog c_end.pc = true := (isHaltingPC_iff M c_end).mpr hnone
  have htgt_eq : targetState M.prog c_end.pc = 2 := by simp [targetState, hhalt_pc]
  have hfin : IsFinal (encodeMinskyNetwork M)
      (mCfg (targetState M.prog c_end.pc) [] ((streamTokens (c_end.regs 0) (c_end.regs 1)).map msg01)).state := by
    intro p hp; dsimp only [encodeMinskyNetwork, List.length_cons, List.length_nil] at hp
    interval_cases p
    · simp [automaton, encodeMinskyNetwork, minskyAut0, mCfg, htgt_eq]
    · simp [automaton, encodeMinskyNetwork, minskyAut1, mCfg]
  exact ⟨sends e, e, _, he, hfin, rfl⟩
private def pending1Tokens : ℕ → List ℕ
  | 1 => [0]
  | 2 => [1]
  | 3 => [2]
  | 4 => [3]
  | _ => []
private def queueOf (c : MailboxConfig) : List ℕ :=
  (c.buffer 0).map (fun m => m.2.2) ++ pending1Tokens (c.state 1) ++ (c.buffer 1).map (fun m => m.2.2)
private def BufferValid (c : MailboxConfig) : Prop := c.state 1 ≤ 4 ∧ (∀ m ∈ c.buffer 0, ∃ a ≤ 3, m = msg10 a) ∧
  (∀ m ∈ c.buffer 1, ∃ a ≤ 3, m = msg01 a)
private theorem replicate_append_cons_eq {x y a : ℕ} :
    ∀ {n : ℕ} {tail rest : List ℕ}, List.replicate n x ++ y :: tail = a :: rest →
      (a = x ∧ ∃ n', n = n' + 1 ∧ rest = List.replicate n' x ++ y :: tail) ∨
      (a = y ∧ n = 0 ∧ rest = tail)
  | 0, tail, rest, h => by
    simp only [List.replicate_zero, List.nil_append, List.cons.injEq] at h; exact Or.inr ⟨h.1.symm, rfl, h.2.symm⟩
  | n + 1, tail, rest, h => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h; exact Or.inl ⟨h.1.symm, n, rfl, h.2.symm⟩
private theorem replicate_append_cons_ne {x y : ℕ} (hne : y ≠ x) {n : ℕ} {tail rest : List ℕ}
    (h : List.replicate n x ++ y :: tail = x :: rest) :
    ∃ n', n = n' + 1 ∧ rest = List.replicate n' x ++ y :: tail := by
  rcases replicate_append_cons_eq h with ⟨_, n', rfl, rfl⟩ | ⟨hy, _⟩
  · exact ⟨n', rfl, rfl⟩
  · exact absurd hy.symm hne
private theorem replicate_append_cons_head_eq {x y : ℕ} (hne : y ≠ x) {n : ℕ} {tail rest : List ℕ}
    (h : List.replicate n x ++ y :: tail = y :: rest) :
    n = 0 ∧ rest = tail := by
  rcases replicate_append_cons_eq h with ⟨hxy, _⟩ | ⟨_, rfl, rfl⟩
  · exact absurd hxy hne
  · exact ⟨rfl, rfl⟩
private def Inc0Inv (c0 c1 off : ℕ) (q : List ℕ) : Prop := match off with
  | 0 => ∃ i j, i + j = c0 ∧ q = List.replicate j 0 ++ 1 :: List.replicate c1 2 ++ 3 :: List.replicate i 0
  | 1 => ∃ i j, i + j + 1 = c0 ∧ q = List.replicate j 0 ++ 1 :: List.replicate c1 2 ++ 3 :: List.replicate i 0
  | 2 => q = List.replicate c1 2 ++ 3 :: List.replicate c0 0
  | 3 => q = List.replicate c1 2 ++ 3 :: List.replicate (c0 + 1) 0
  | 4 => ∃ k l, k + l = c1 ∧ q = List.replicate l 2 ++ 3 :: List.replicate (c0 + 1) 0 ++ 1 :: List.replicate k 2
  | 5 => ∃ k l, k + l + 1 = c1 ∧ q = List.replicate l 2 ++ 3 :: List.replicate (c0 + 1) 0 ++ 1 :: List.replicate k 2
  | 6 => q = List.replicate (c0 + 1) 0 ++ 1 :: List.replicate c1 2
  | _ => False
private def Inc1Inv (c0 c1 off : ℕ) (q : List ℕ) : Prop := match off with
  | 0 => ∃ i j, i + j = c0 ∧ q = List.replicate j 0 ++ 1 :: List.replicate c1 2 ++ 3 :: List.replicate i 0
  | 1 => ∃ i j, i + j + 1 = c0 ∧ q = List.replicate j 0 ++ 1 :: List.replicate c1 2 ++ 3 :: List.replicate i 0
  | 2 => q = List.replicate c1 2 ++ 3 :: List.replicate c0 0
  | 3 => ∃ k l, k + l = c1 ∧ q = List.replicate l 2 ++ 3 :: List.replicate c0 0 ++ 1 :: List.replicate k 2
  | 4 => ∃ k l, k + l + 1 = c1 ∧ q = List.replicate l 2 ++ 3 :: List.replicate c0 0 ++ 1 :: List.replicate k 2
  | 5 => q = List.replicate c0 0 ++ 1 :: List.replicate c1 2
  | 6 => q = List.replicate c0 0 ++ 1 :: List.replicate (c1 + 1) 2
  | _ => False
private def Dec0Inv (c0 c1 off : ℕ) (q : List ℕ) : Prop := match off with
  | 0 => q = streamTokens c0 c1
  | 1 => c0 = 0 ∧ q = List.replicate c1 2 ++ [3]
  | 2 => c0 = 0 ∧ ∃ k l, k + l = c1 ∧ q = List.replicate l 2 ++ 3 :: 1 :: List.replicate k 2
  | 3 => c0 = 0 ∧ ∃ k l, k + l + 1 = c1 ∧ q = List.replicate l 2 ++ 3 :: 1 :: List.replicate k 2
  | 4 => c0 = 0 ∧ q = 1 :: List.replicate c1 2
  | 5 => ∃ c0p, c0 = c0p + 1 ∧ ∃ i j, i + j = c0p ∧
      q = List.replicate j 0 ++ 1 :: List.replicate c1 2 ++ 3 :: List.replicate i 0
  | 6 => ∃ c0p, c0 = c0p + 1 ∧ ∃ i j, i + j + 1 = c0p ∧
      q = List.replicate j 0 ++ 1 :: List.replicate c1 2 ++ 3 :: List.replicate i 0
  | 7 => ∃ c0p, c0 = c0p + 1 ∧ q = List.replicate c1 2 ++ 3 :: List.replicate c0p 0
  | 8 => ∃ c0p, c0 = c0p + 1 ∧ ∃ k l, k + l = c1 ∧
      q = List.replicate l 2 ++ 3 :: List.replicate c0p 0 ++ 1 :: List.replicate k 2
  | 9 => ∃ c0p, c0 = c0p + 1 ∧ ∃ k l, k + l + 1 = c1 ∧
      q = List.replicate l 2 ++ 3 :: List.replicate c0p 0 ++ 1 :: List.replicate k 2
  | 10 => ∃ c0p, c0 = c0p + 1 ∧ q = List.replicate c0p 0 ++ 1 :: List.replicate c1 2
  | _ => False
private def Dec1Inv (c0 c1 off : ℕ) (q : List ℕ) : Prop := match off with
  | 0 => ∃ i j, i + j = c0 ∧ q = List.replicate j 0 ++ 1 :: List.replicate c1 2 ++ 3 :: List.replicate i 0
  | 1 => ∃ i j, i + j + 1 = c0 ∧ q = List.replicate j 0 ++ 1 :: List.replicate c1 2 ++ 3 :: List.replicate i 0
  | 2 => q = List.replicate c1 2 ++ 3 :: List.replicate c0 0
  | 3 => q = List.replicate c1 2 ++ 3 :: List.replicate c0 0 ++ [1]
  | 4 => c1 = 0 ∧ q = List.replicate c0 0 ++ [1]
  | 5 => ∃ c1p, c1 = c1p + 1 ∧ ∃ k l, k + l = c1p ∧
      q = List.replicate l 2 ++ 3 :: List.replicate c0 0 ++ 1 :: List.replicate k 2
  | 6 => ∃ c1p, c1 = c1p + 1 ∧ ∃ k l, k + l + 1 = c1p ∧
      q = List.replicate l 2 ++ 3 :: List.replicate c0 0 ++ 1 :: List.replicate k 2
  | 7 => ∃ c1p, c1 = c1p + 1 ∧ q = List.replicate c0 0 ++ 1 :: List.replicate c1p 2
  | _ => False
private def MinskyPhase (M : Minsky2CM) (st0 : ℕ) (q : List ℕ) (cfg : Minsky2Config) : Prop :=
  let c0 := cfg.regs 0
  let c1 := cfg.regs 1
  (st0 = 0 ∧ cfg = mkCfg2 0 0 0 ∧ q = []) ∨
  (st0 = 1 ∧ cfg = mkCfg2 0 0 0 ∧ q = [1]) ∨
  (st0 = 2 ∧ isHaltingPC M.prog cfg.pc = true ∧ q = streamTokens c0 c1) ∨
  (∃ (pc off : ℕ) (ins : MinskyInstr 2), cfg.pc = pc ∧ M.prog[pc]? = some ins ∧ st0 = 3 + 12 * pc + off ∧
    match ins with
    | .halt => False
    | .inc r _ => if r.val = 0 then off < 7 ∧ Inc0Inv c0 c1 off q else off < 7 ∧ Inc1Inv c0 c1 off q
    | .decJump r _ _ => if r.val = 0 then off < 11 ∧ Dec0Inv c0 c1 off q else off < 8 ∧ Dec1Inv c0 c1 off q)
private def ValidMinskyState (M : Minsky2CM) (c : MailboxConfig) : Prop := BufferValid c ∧
  ∃ cfg : Minsky2Config, (∃ t, minskyStepN M t (mkCfg2 0 0 0) = some cfg) ∧ MinskyPhase M (c.state 0) (queueOf c) cfg
private theorem enter_target_valid (M : Minsky2CM) (cfg' : Minsky2Config) {st0' : ℕ} {q' : List ℕ}
    (htgt : st0' = targetState M.prog cfg'.pc)
    (hq : q' = streamTokens (cfg'.regs 0) (cfg'.regs 1)) :
    MinskyPhase M st0' q' cfg' := by
  rw [hq]
  by_cases hhalt : isHaltingPC M.prog cfg'.pc = true
  · exact Or.inr (Or.inr (Or.inl ⟨by simp [htgt, targetState, hhalt], hhalt, rfl⟩))
  · have hfalse : isHaltingPC M.prog cfg'.pc = false := Bool.eq_false_iff.mpr hhalt
    have hst : st0' = 3 + 12 * cfg'.pc + 0 := by simp [htgt, targetState, hfalse]
    unfold isHaltingPC at hfalse
    cases hpc : M.prog[cfg'.pc]? with
    | none => simp [hpc] at hfalse
    | some ins =>
      rw [hpc] at hfalse; refine Or.inr (Or.inr (Or.inr ⟨cfg'.pc, 0, ins, rfl, hpc, hst, ?_⟩))
      cases ins with
      | halt => simp at hfalse
      | inc r _ =>
        rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1) with rfl | rfl <;>
          exact ⟨by decide, 0, cfg'.regs 0, Nat.zero_add _,
            by simp [streamTokens, List.append_assoc]⟩
      | decJump r _ _ =>
        rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1) with rfl | rfl
        · exact ⟨by decide, rfl⟩
        · exact ⟨by decide, 0, cfg'.regs 0, Nat.zero_add _,
            by simp [streamTokens, List.append_assoc]⟩
private theorem aut0_edge_lt3 (M : Minsky2CM) {s s' : ℕ} {act : Action} (hs : s < 3)
    (he : (s, act, s') ∈ (automaton (encodeMinskyNetwork M) 0).2.1) :
    (s = 0 ∧ act = (true, msg01 1) ∧ s' = 1) ∨ (s = 1 ∧ act = (true, msg01 3) ∧ s' = targetState M.prog 0) := by
  simp only [automaton, encodeMinskyNetwork, List.getD_cons_zero, minskyAut0, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at he
  rcases he with (h | h) | ⟨pc, _, hpc⟩
  · rcases Prod.mk.inj h with ⟨h1, h2⟩; rcases Prod.mk.inj h2 with ⟨h2, h3⟩; exact Or.inl ⟨h1, h2, h3⟩
  · rcases Prod.mk.inj h with ⟨h1, h2⟩; rcases Prod.mk.inj h2 with ⟨h2, h3⟩; exact Or.inr ⟨h1, h2, h3⟩
  · obtain ⟨hge3, _⟩ := instrEdges_wellFormed M.prog pc _ hpc; omega
private theorem aut0_edge_ge3 (M : Minsky2CM) {pc off s' : ℕ} {ins : MinskyInstr 2} {act : Action}
    (hpc : M.prog[pc]? = some ins) (hoff : off < 11)
    (he : (3 + 12 * pc + off, act, s') ∈ (automaton (encodeMinskyNetwork M) 0).2.1) :
    (3 + 12 * pc + off, act, s') ∈ instrEdges M.prog pc ins := by
  simp only [automaton, encodeMinskyNetwork, List.getD_cons_zero, minskyAut0, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at he
  rcases he with (h | h) | ⟨pc', _, hpc'⟩
  · have hsrc := (Prod.mk.inj h).1; omega
  · have hsrc := (Prod.mk.inj h).1; omega
  · obtain ⟨hge, hlt, _⟩ := instrEdges_wellFormed M.prog pc' _ hpc'
    have hpc_eq : pc' = pc := by omega
    subst hpc_eq; simpa [List.getD_eq_getElem?_getD, hpc] using hpc'
private theorem validMinskyState_step (M : Minsky2CM) {c c' : MailboxConfig} {act : Action}
    (hv : ValidMinskyState M c) (hs : MailboxStep (encodeMinskyNetwork M) c act c') :
    ValidMinskyState M c' := by
  rcases hv with ⟨⟨hs1, hb0, hb1⟩, cfg, ⟨t, hrun_cfg⟩, hphase⟩
  have hadvance : ∀ cfg', minskyStep M cfg = some cfg' →
      ∃ t', minskyStepN M t' (mkCfg2 0 0 0) = some cfg' := fun cfg' hst =>
    ⟨t + 1, by
      rw [minskyStepN, detStepN_succ_right]; change (minskyStepN M t (mkCfg2 0 0 0)).bind (minskyStep M) = some cfg'
      rw [hrun_cfg, Option.bind_some, hst]⟩
  cases hs with
  | @send m s' he =>
    have hm_lt : m.1 < 2 := by
      by_contra hge
      rw [automaton_nil_of_ge (by simp [encodeMinskyNetwork]; omega)] at he; cases he
    interval_cases hm1 : m.1
    · have ha_bound : ∃ a ≤ 3, m = msg01 a := by
        simp only [automaton, encodeMinskyNetwork, List.getD_cons_zero, minskyAut0,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_flatMap, List.mem_range] at he
        rcases he with (h | h) | ⟨pc, _, hpc⟩
        · obtain ⟨_, _, rfl, _⟩ := trans_inj h; exact ⟨1, by decide, rfl⟩
        · obtain ⟨_, _, rfl, _⟩ := trans_inj h; exact ⟨3, by decide, rfl⟩
        · obtain ⟨_, _, _, _, _, _, _, ⟨a, ha, hmeq⟩⟩ := instrEdges_wellFormed M.prog pc _ hpc
          rcases hmeq with ⟨_, rfl⟩ | ⟨hc, _⟩
          · exact ⟨a, ha, rfl⟩
          · cases hc
      rcases ha_bound with ⟨a, ha3, rfl⟩
      change ValidMinskyState M ⟨Function.update c.state 0 s', Function.update c.buffer 1 (c.buffer 1 ++ [msg01 a])⟩
      have hbuf_upd : BufferValid ⟨Function.update c.state 0 s',
          Function.update c.buffer 1 (c.buffer 1 ++ [msg01 a])⟩ := by
        refine ⟨by simpa [Function.update] using hs1,
          fun x hx => by simpa [Function.update] using hb0 x hx, fun x hx => ?_⟩
        dsimp only at hx; rw [Function.update_self, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hb1 x hx
        · exact ⟨a, ha3, rfl⟩
      have hq_upd : queueOf ⟨Function.update c.state 0 s',
          Function.update c.buffer 1 (c.buffer 1 ++ [msg01 a])⟩ = queueOf c ++ [a] := by
        simp [queueOf, Function.update, msg01, List.append_assoc]
      have hst0_upd : (Function.update c.state 0 s') 0 = s' := Function.update_self _ _ _
      refine ⟨hbuf_upd, ?_⟩; dsimp only; rw [hq_upd, hst0_upd]
      rcases hphase with ⟨hst0, hcfg, hq⟩ | ⟨hst0, hcfg, hq⟩ | ⟨hst0, _, _⟩ | ⟨pc, off, ins, rfl, hpc, hst0, hmatch⟩
      · rw [hst0] at he
        rcases aut0_edge_lt3 M (by decide) he with ⟨_, hact, rfl⟩ | ⟨h01, _⟩
        · have ha1 : a = 1 := congrArg (fun x : Action => x.2.2.2) hact; subst ha1
          exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr (Or.inl ⟨rfl, hcfg, by simp [hq]⟩)⟩
        · cases h01
      · rw [hst0] at he
        rcases aut0_edge_lt3 M (by decide) he with ⟨h10, _⟩ | ⟨_, hact, rfl⟩
        · cases h10
        · have ha3' : a = 3 := congrArg (fun x : Action => x.2.2.2) hact; subst ha3'
          exact ⟨cfg, ⟨t, hrun_cfg⟩,
            enter_target_valid M cfg (by rw [hcfg]; rfl) (by rw [hq, hcfg]; simp [streamTokens])⟩
      · rw [hst0] at he
        rcases aut0_edge_lt3 M (by decide) he with ⟨h20, _⟩ | ⟨h21, _⟩ <;> omega
      · have hoff_lt : off < 11 := by
          cases ins with
          | halt => cases hmatch
          | inc r _ => fin_cases r <;> simp at hmatch <;> omega
          | decJump r _ _ => fin_cases r <;> simp at hmatch <;> omega
        have he_ins := aut0_edge_ge3 M hpc hoff_lt (hst0 ▸ he)
        cases ins with
        | halt => cases hmatch
        | inc r next =>
          rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1) with rfl | rfl
          · rcases hmatch with ⟨_, hinc⟩
            let cfg' : Minsky2Config := ⟨next, Function.update cfg.regs 0 (cfg.regs 0 + 1)⟩
            have hreach' := hadvance cfg' (by simp [minskyStep, hpc, cfg'])
            have hc0' : cfg'.regs 0 = cfg.regs 0 + 1 := by simp [cfg', Function.update]
            have hc1' : cfg'.regs 1 = cfg.regs 1 := by simp [cfg', Function.update]
            simp only [instrEdges, Fin.val_zero, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at he_ins
            rcases he_ins with h | h | h | h | h | h | h | h | h <;>
              obtain ⟨hs_eq, hb, hm_eq, hs'_eq⟩ := trans_inj h <;>
              try exact False.elim (Bool.noConfusion hb)
            · have ha0 : a = 0 := congrArg (·.2.2) hm_eq; have hoff : off = 1 := (by omega); subst ha0 hs'_eq hoff
              rcases hinc with ⟨i, j, hij, hq⟩
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr ⟨cfg.pc, 0, .inc 0 next, rfl,
                hpc, rfl, by decide, i + 1, j, by omega,
                by rw [hq]; simp [List.replicate_succ', List.append_assoc]⟩⟩
            · have ha0 : a = 0 := congrArg (fun x => x.2.2) hm_eq
              have hoff : off = 2 := (by omega); subst ha0 hs'_eq hoff; dsimp only [Inc0Inv] at hinc
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr ⟨cfg.pc, 3, .inc 0 next, rfl,
                hpc, rfl, by decide, by rw [hinc]; simp [Inc0Inv, List.replicate_succ', List.append_assoc]⟩⟩
            · have ha1 : a = 1 := congrArg (fun x => x.2.2) hm_eq
              have hoff : off = 3 := (by omega); subst ha1 hs'_eq hoff; dsimp only [Inc0Inv] at hinc
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr ⟨cfg.pc, 4, .inc 0 next, rfl,
                hpc, rfl, by decide, 0, cfg.regs 1, Nat.zero_add _, by rw [hinc]; simp [List.append_assoc]⟩⟩
            · have ha2 : a = 2 := congrArg (·.2.2) hm_eq; have hoff : off = 5 := (by omega); subst ha2 hs'_eq hoff
              rcases hinc with ⟨k, l, hkl, hq⟩
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr ⟨cfg.pc, 4, .inc 0 next, rfl,
                hpc, rfl, by decide, k + 1, l, by omega,
                by rw [hq]; simp [List.replicate_succ', List.append_assoc]⟩⟩
            · have ha3 : a = 3 := congrArg (fun x => x.2.2) hm_eq
              have hoff : off = 6 := (by omega); subst ha3 hs'_eq hoff; dsimp only [Inc0Inv] at hinc
              exact ⟨cfg', hreach', enter_target_valid M cfg' rfl
                (by rw [hinc, hc0', hc1']; simp [streamTokens, List.append_assoc])⟩
          · rcases hmatch with ⟨_, hinc⟩
            let cfg' : Minsky2Config := ⟨next, Function.update cfg.regs 1 (cfg.regs 1 + 1)⟩
            have hreach' := hadvance cfg' (by simp [minskyStep, hpc, cfg'])
            have hc0' : cfg'.regs 0 = cfg.regs 0 := by simp [cfg', Function.update]
            have hc1' : cfg'.regs 1 = cfg.regs 1 + 1 := by simp [cfg', Function.update]
            simp only [instrEdges, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, List.mem_cons,
              List.not_mem_nil, or_false] at he_ins
            rcases he_ins with h | h | h | h | h | h | h | h | h <;>
              obtain ⟨hs_eq, hb, hm_eq, hs'_eq⟩ := trans_inj h <;>
              try exact False.elim (Bool.noConfusion hb)
            · have ha0 : a = 0 := congrArg (·.2.2) hm_eq; have hoff : off = 1 := (by omega); subst ha0 hs'_eq hoff
              rcases hinc with ⟨i, j, hij, hq⟩
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr ⟨cfg.pc, 0, .inc 1 next, rfl,
                hpc, rfl, by decide, i + 1, j, by omega,
                by rw [hq]; simp [List.replicate_succ', List.append_assoc]⟩⟩
            · have ha1 : a = 1 := congrArg (fun x => x.2.2) hm_eq
              have hoff : off = 2 := (by omega); subst ha1 hs'_eq hoff; dsimp only [Inc1Inv] at hinc
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr ⟨cfg.pc, 3, .inc 1 next, rfl,
                hpc, rfl, by decide, 0, cfg.regs 1, Nat.zero_add _, by rw [hinc]; simp [List.append_assoc]⟩⟩
            · have ha2 : a = 2 := congrArg (·.2.2) hm_eq; have hoff : off = 4 := (by omega); subst ha2 hs'_eq hoff
              rcases hinc with ⟨k, l, hkl, hq⟩
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr ⟨cfg.pc, 3, .inc 1 next, rfl,
                hpc, rfl, by decide, k + 1, l, by omega,
                by rw [hq]; simp [List.replicate_succ', List.append_assoc]⟩⟩
            · have ha2 : a = 2 := congrArg (fun x => x.2.2) hm_eq
              have hoff : off = 5 := (by omega); subst ha2 hs'_eq hoff; dsimp only [Inc1Inv] at hinc
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr ⟨cfg.pc, 6, .inc 1 next, rfl,
                hpc, rfl, by decide, by rw [hinc]; simp [Inc1Inv, List.replicate_succ', List.append_assoc]⟩⟩
            · have ha3 : a = 3 := congrArg (fun x => x.2.2) hm_eq
              have hoff : off = 6 := (by omega); subst ha3 hs'_eq hoff; dsimp only [Inc1Inv] at hinc
              exact ⟨cfg', hreach', enter_target_valid M cfg' rfl
                (by rw [hinc, hc0', hc1']; simp [streamTokens, List.append_assoc])⟩
        | decJump r nz ns =>
          rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1) with rfl | rfl
          · rcases hmatch with ⟨_, hdec⟩
            simp only [instrEdges, Fin.val_zero, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at he_ins
            rcases he_ins with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
              obtain ⟨hs_eq, hb, hm_eq, hs'_eq⟩ := trans_inj h <;>
              try exact False.elim (Bool.noConfusion hb)
            · have ha1 : a = 1 := congrArg (·.2.2) hm_eq; have hoff : off = 1 := (by omega); subst ha1 hs'_eq hoff
              rcases hdec with ⟨hc00, hq⟩
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr ⟨cfg.pc, 2, .decJump 0 nz ns,
                rfl, hpc, rfl, by decide, hc00, 0, cfg.regs 1, Nat.zero_add _,
                by rw [hq]; simp [List.append_assoc]⟩⟩
            · have ha2 : a = 2 := congrArg (·.2.2) hm_eq; have hoff : off = 3 := (by omega); subst ha2 hs'_eq hoff
              rcases hdec with ⟨hc00, k, l, hkl, hq⟩
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr ⟨cfg.pc, 2, .decJump 0 nz ns,
                rfl, hpc, rfl, by decide, hc00, k + 1, l, by omega,
                by rw [hq]; simp [List.replicate_succ', List.append_assoc]⟩⟩
            · have ha3 : a = 3 := congrArg (·.2.2) hm_eq; have hoff : off = 4 := (by omega); subst ha3 hs'_eq hoff
              rcases hdec with ⟨hc00, hq⟩
              let cfg' : Minsky2Config := ⟨nz, cfg.regs⟩
              exact ⟨cfg', hadvance cfg' (by simp [minskyStep, hpc, hc00, cfg']),
                enter_target_valid M cfg' rfl (by rw [hq]; simp [cfg', hc00, streamTokens])⟩
            · have ha0 : a = 0 := congrArg (·.2.2) hm_eq; have hoff : off = 6 := (by omega); subst ha0 hs'_eq hoff
              rcases hdec with ⟨c0p, hc0p, i, j, hij, hq⟩
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr ⟨cfg.pc, 5, .decJump 0 nz ns,
                rfl, hpc, rfl, by decide, c0p, hc0p, i + 1, j, by omega,
                by rw [hq]; simp [List.replicate_succ', List.append_assoc]⟩⟩
            · have ha1 : a = 1 := congrArg (·.2.2) hm_eq; have hoff : off = 7 := (by omega); subst ha1 hs'_eq hoff
              rcases hdec with ⟨c0p, hc0p, hq⟩
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr ⟨cfg.pc, 8, .decJump 0 nz ns,
                rfl, hpc, rfl, by decide, c0p, hc0p, 0, cfg.regs 1, Nat.zero_add _,
                by rw [hq]; simp [List.append_assoc]⟩⟩
            · have ha2 : a = 2 := congrArg (·.2.2) hm_eq; have hoff : off = 9 := (by omega); subst ha2 hs'_eq hoff
              rcases hdec with ⟨c0p, hc0p, k, l, hkl, hq⟩
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr ⟨cfg.pc, 8, .decJump 0 nz ns,
                rfl, hpc, rfl, by decide, c0p, hc0p, k + 1, l, by omega,
                by rw [hq]; simp [List.replicate_succ', List.append_assoc]⟩⟩
            · have ha3 : a = 3 := congrArg (·.2.2) hm_eq; have hoff : off = 10 := (by omega); subst ha3 hs'_eq hoff
              rcases hdec with ⟨c0p, hc0p, hq⟩
              let cfg' : Minsky2Config := ⟨ns, Function.update cfg.regs 0 (cfg.regs 0 - 1)⟩
              have hne : cfg.regs 0 ≠ 0 := by omega
              have hc0' : cfg'.regs 0 = c0p := by simp [cfg', hc0p, Function.update]
              have hc1' : cfg'.regs 1 = cfg.regs 1 := by simp [cfg', Function.update]
              exact ⟨cfg', hadvance cfg' (by simp [minskyStep, hpc, hne, cfg']),
                enter_target_valid M cfg' rfl (by rw [hq, hc0', hc1']; simp [streamTokens, List.append_assoc])⟩
          · rcases hmatch with ⟨_, hdec⟩
            simp only [instrEdges, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, List.mem_cons,
              List.not_mem_nil, or_false] at he_ins
            rcases he_ins with h | h | h | h | h | h | h | h | h | h | h <;>
              obtain ⟨hs_eq, hb, hm_eq, hs'_eq⟩ := trans_inj h <;>
              try exact False.elim (Bool.noConfusion hb)
            · have ha0 : a = 0 := congrArg (·.2.2) hm_eq; have hoff : off = 1 := (by omega); subst ha0 hs'_eq hoff
              rcases hdec with ⟨i, j, hij, hq⟩
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr ⟨cfg.pc, 0, .decJump 1 nz ns,
                rfl, hpc, rfl, by decide, i + 1, j, by omega,
                by rw [hq]; simp [List.replicate_succ', List.append_assoc]⟩⟩
            · have ha1 : a = 1 := congrArg (fun x => x.2.2) hm_eq
              have hoff : off = 2 := (by omega); subst ha1 hs'_eq hoff; dsimp only [Dec1Inv] at hdec
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr ⟨cfg.pc, 3, .decJump 1 nz ns,
                rfl, hpc, rfl, by decide, by rw [hdec]; simp [Dec1Inv, List.append_assoc]⟩⟩
            · have ha3 : a = 3 := congrArg (·.2.2) hm_eq; have hoff : off = 4 := (by omega); subst ha3 hs'_eq hoff
              rcases hdec with ⟨hc10, hq⟩
              let cfg' : Minsky2Config := ⟨nz, cfg.regs⟩
              exact ⟨cfg', hadvance cfg' (by simp [minskyStep, hpc, hc10, cfg']),
                enter_target_valid M cfg' rfl (by rw [hq]; simp [cfg', hc10, streamTokens, List.append_assoc])⟩
            · have ha2 : a = 2 := congrArg (·.2.2) hm_eq; have hoff : off = 6 := (by omega); subst ha2 hs'_eq hoff
              rcases hdec with ⟨c1p, hc1p, k, l, hkl, hq⟩
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr ⟨cfg.pc, 5, .decJump 1 nz ns,
                rfl, hpc, rfl, by decide, c1p, hc1p, k + 1, l, by omega,
                by rw [hq]; simp [List.replicate_succ', List.append_assoc]⟩⟩
            · have ha3 : a = 3 := congrArg (·.2.2) hm_eq; have hoff : off = 7 := (by omega); subst ha3 hs'_eq hoff
              rcases hdec with ⟨c1p, hc1p, hq⟩
              let cfg' : Minsky2Config := ⟨ns, Function.update cfg.regs 1 (cfg.regs 1 - 1)⟩
              have hne : cfg.regs 1 ≠ 0 := by omega
              have hc0' : cfg'.regs 0 = cfg.regs 0 := by simp [cfg', Function.update]
              have hc1' : cfg'.regs 1 = c1p := by simp [cfg', hc1p, Function.update]
              exact ⟨cfg', hadvance cfg' (by simp [minskyStep, hpc, hne, cfg']),
                enter_target_valid M cfg' rfl (by rw [hq, hc0', hc1']; simp [streamTokens, List.append_assoc])⟩
    · simp only [automaton, encodeMinskyNetwork, List.getD_cons_succ, List.getD_cons_zero,
        minskyAut1, relayEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      have ha_s : ∃ a ≤ 3, c.state 1 = a + 1 ∧ m = msg10 a ∧ s' = 0 := by
        rcases he with h | h | h | h | h | h | h | h <;>
          obtain ⟨hsrc, hb, hm_eq, hdst⟩ := trans_inj h <;>
          try exact False.elim (Bool.noConfusion hb)
        · exact ⟨0, by decide, hsrc, hm_eq, hdst⟩
        · exact ⟨1, by decide, hsrc, hm_eq, hdst⟩
        · exact ⟨2, by decide, hsrc, hm_eq, hdst⟩
        · exact ⟨3, by decide, hsrc, hm_eq, hdst⟩
      rcases ha_s with ⟨a, ha3, hs1_eq, rfl, rfl⟩
      change ValidMinskyState M ⟨Function.update c.state 1 0, Function.update c.buffer 0 (c.buffer 0 ++ [msg10 a])⟩
      have hq_eq : queueOf ⟨Function.update c.state 1 0,
          Function.update c.buffer 0 (c.buffer 0 ++ [msg10 a])⟩ = queueOf c := by
        have hp : pending1Tokens (c.state 1) = [a] := by rw [hs1_eq]; interval_cases a <;> rfl
        have hp0 : pending1Tokens 0 = [] := rfl; simp [queueOf, Function.update, hp, hp0, msg10]
      have hbuf_upd : BufferValid ⟨Function.update c.state 1 0,
          Function.update c.buffer 0 (c.buffer 0 ++ [msg10 a])⟩ := by
        refine ⟨by simp [Function.update], fun x hx => ?_, fun x hx => by simpa [Function.update] using hb1 x hx⟩
        dsimp only at hx; rw [Function.update_self, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hb0 x hx
        · exact ⟨a, ha3, rfl⟩
      refine ⟨hbuf_upd, cfg, ⟨t, hrun_cfg⟩, ?_⟩
      simpa [Function.update, hq_eq] using hphase
  | @receive m s' rest he hb =>
    have hm_lt : m.2.1 < 2 := by
      by_contra hge
      rw [automaton_nil_of_ge (by simp [encodeMinskyNetwork]; omega)] at he; cases he
    interval_cases hm2 : m.2.1
    · obtain ⟨a, ha3, rfl⟩ := hb0 m (by rw [hb]; simp)
      change ValidMinskyState M ⟨Function.update c.state 0 s', Function.update c.buffer 0 rest⟩
      have hbuf_upd : BufferValid ⟨Function.update c.state 0 s', Function.update c.buffer 0 rest⟩ :=
        ⟨by simpa [Function.update] using hs1, fun x hx => hb0 x (by
          dsimp only at hx; rw [Function.update_self] at hx; rw [hb]; exact List.mem_cons_of_mem _ hx),
         fun x hx => by simpa [Function.update] using hb1 x hx⟩
      have hq_head : queueOf c = a :: queueOf ⟨Function.update c.state 0 s',
          Function.update c.buffer 0 rest⟩ := by simp [queueOf, hb, msg10, Function.update]
      have hst0_upd : (Function.update c.state 0 s') 0 = s' := Function.update_self _ _ _
      let q' := queueOf ⟨Function.update c.state 0 s', Function.update c.buffer 0 rest⟩
      refine ⟨hbuf_upd, ?_⟩
      rcases hphase with ⟨hst0, _, _⟩ | ⟨hst0, _, _⟩ | ⟨hst0, _, _⟩ | ⟨pc, off, ins, rfl, hpc, hst0, hmatch⟩
      · rw [hst0] at he; rcases aut0_edge_lt3 M (by decide) he with ⟨_, h, _⟩ | ⟨h, _⟩ <;> cases h
      · rw [hst0] at he; rcases aut0_edge_lt3 M (by decide) he with ⟨h, _⟩ | ⟨_, h, _⟩ <;> cases h
      · rw [hst0] at he; rcases aut0_edge_lt3 M (by decide) he with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
      · have hoff_lt : off < 11 := by
          cases ins with
          | halt => cases hmatch
          | inc r _ => fin_cases r <;> simp at hmatch <;> omega
          | decJump r _ _ => fin_cases r <;> simp at hmatch <;> omega
        have he_ins := aut0_edge_ge3 M hpc hoff_lt (hst0 ▸ he)
        cases ins with
        | halt => cases hmatch
        | inc r next =>
          rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1) with rfl | rfl
          · rcases hmatch with ⟨_, hinc⟩
            simp only [instrEdges, Fin.val_zero, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at he_ins
            rcases he_ins with h | h | h | h | h | h | h | h | h <;>
              obtain ⟨hs_eq, hb', hm_eq, hs'_eq⟩ := trans_inj h <;>
              try exact False.elim (Bool.noConfusion hb')
            · have ha0 : a = 0 := congrArg (·.2.2) hm_eq; have hoff : off = 0 := (by omega); subst ha0 hs'_eq hoff
              rcases hinc with ⟨i, j, hij, hq⟩; rw [hq, List.append_assoc] at hq_head
              obtain ⟨j', rfl, hq'⟩ := replicate_append_cons_ne (by decide : (1 : ℕ) ≠ 0) hq_head
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr ⟨cfg.pc, 1, .inc 0 next, rfl,
                hpc, hst0_upd, by decide, i, j', by omega, by simpa [List.append_assoc] using hq'⟩⟩
            · have ha1 : a = 1 := congrArg (·.2.2) hm_eq; have hoff : off = 0 := (by omega); subst ha1 hs'_eq hoff
              rcases hinc with ⟨i, j, hij, hq⟩; rw [hq, List.append_assoc] at hq_head
              obtain ⟨rfl, hq'⟩ := replicate_append_cons_head_eq (by decide : (1 : ℕ) ≠ 0) hq_head
              have hi : i = cfg.regs 0 := (by omega); subst hi
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr
                ⟨cfg.pc, 2, .inc 0 next, rfl, hpc, hst0_upd, by decide, hq'⟩⟩
            · have ha2 : a = 2 := congrArg (·.2.2) hm_eq; have hoff : off = 4 := (by omega); subst ha2 hs'_eq hoff
              rcases hinc with ⟨k, l, hkl, hq⟩; rw [hq, List.append_assoc] at hq_head
              obtain ⟨l', rfl, hq'⟩ := replicate_append_cons_ne (by decide : (3 : ℕ) ≠ 2) hq_head
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr ⟨cfg.pc, 5, .inc 0 next, rfl,
                hpc, hst0_upd, by decide, k, l', by omega, by simpa [List.append_assoc] using hq'⟩⟩
            · have ha3 : a = 3 := congrArg (·.2.2) hm_eq; have hoff : off = 4 := (by omega); subst ha3 hs'_eq hoff
              rcases hinc with ⟨k, l, hkl, hq⟩; rw [hq, List.append_assoc] at hq_head
              obtain ⟨rfl, hq'⟩ := replicate_append_cons_head_eq (by decide : (3 : ℕ) ≠ 2) hq_head
              have hk : k = cfg.regs 1 := (by omega); subst hk
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr
                ⟨cfg.pc, 6, .inc 0 next, rfl, hpc, hst0_upd, by decide, hq'⟩⟩
          · rcases hmatch with ⟨_, hinc⟩
            simp only [instrEdges, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, List.mem_cons,
              List.not_mem_nil, or_false] at he_ins
            rcases he_ins with h | h | h | h | h | h | h | h | h <;>
              obtain ⟨hs_eq, hb', hm_eq, hs'_eq⟩ := trans_inj h <;>
              try exact False.elim (Bool.noConfusion hb')
            · have ha0 : a = 0 := congrArg (·.2.2) hm_eq; have hoff : off = 0 := (by omega); subst ha0 hs'_eq hoff
              rcases hinc with ⟨i, j, hij, hq⟩; rw [hq, List.append_assoc] at hq_head
              obtain ⟨j', rfl, hq'⟩ := replicate_append_cons_ne (by decide : (1 : ℕ) ≠ 0) hq_head
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr ⟨cfg.pc, 1, .inc 1 next, rfl,
                hpc, hst0_upd, by decide, i, j', by omega, by simpa [List.append_assoc] using hq'⟩⟩
            · have ha1 : a = 1 := congrArg (·.2.2) hm_eq; have hoff : off = 0 := (by omega); subst ha1 hs'_eq hoff
              rcases hinc with ⟨i, j, hij, hq⟩; rw [hq, List.append_assoc] at hq_head
              obtain ⟨rfl, hq'⟩ := replicate_append_cons_head_eq (by decide : (1 : ℕ) ≠ 0) hq_head
              have hi : i = cfg.regs 0 := (by omega); subst hi
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr
                ⟨cfg.pc, 2, .inc 1 next, rfl, hpc, hst0_upd, by decide, hq'⟩⟩
            · have ha2 : a = 2 := congrArg (·.2.2) hm_eq; have hoff : off = 3 := (by omega); subst ha2 hs'_eq hoff
              rcases hinc with ⟨k, l, hkl, hq⟩; rw [hq, List.append_assoc] at hq_head
              obtain ⟨l', rfl, hq'⟩ := replicate_append_cons_ne (by decide : (3 : ℕ) ≠ 2) hq_head
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr ⟨cfg.pc, 4, .inc 1 next, rfl,
                hpc, hst0_upd, by decide, k, l', by omega, by simpa [List.append_assoc] using hq'⟩⟩
            · have ha3 : a = 3 := congrArg (·.2.2) hm_eq; have hoff : off = 3 := (by omega); subst ha3 hs'_eq hoff
              rcases hinc with ⟨k, l, hkl, hq⟩; rw [hq, List.append_assoc] at hq_head
              obtain ⟨rfl, hq'⟩ := replicate_append_cons_head_eq (by decide : (3 : ℕ) ≠ 2) hq_head
              have hk : k = cfg.regs 1 := (by omega); subst hk
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr
                ⟨cfg.pc, 5, .inc 1 next, rfl, hpc, hst0_upd, by decide, hq'⟩⟩
        | decJump r nz ns =>
          rcases (by fin_cases r <;> simp : r = 0 ∨ r = 1) with rfl | rfl
          · rcases hmatch with ⟨_, hdec⟩
            simp only [instrEdges, Fin.val_zero, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at he_ins
            rcases he_ins with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
              obtain ⟨hs_eq, hb', hm_eq, hs'_eq⟩ := trans_inj h <;>
              try exact False.elim (Bool.noConfusion hb')
            · have ha1 : a = 1 := congrArg (·.2.2) hm_eq; have hoff : off = 0 := (by omega); subst ha1 hs'_eq hoff
              dsimp only [Dec0Inv] at hdec; rw [hdec] at hq_head
              have hs' : List.replicate (cfg.regs 0) 0 ++ 1 :: (List.replicate (cfg.regs 1) 2 ++ [3]) =
                  1 :: q' := by simpa [streamTokens, List.append_assoc] using hq_head
              obtain ⟨hc00, hq'⟩ := replicate_append_cons_head_eq (by decide : (1 : ℕ) ≠ 0) hs'
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr
                ⟨cfg.pc, 1, .decJump 0 nz ns, rfl, hpc, hst0_upd, by decide, hc00, hq'⟩⟩
            · have ha2 : a = 2 := congrArg (·.2.2) hm_eq; have hoff : off = 2 := (by omega); subst ha2 hs'_eq hoff
              rcases hdec with ⟨hc00, k, l, hkl, hq⟩; rw [hq] at hq_head
              obtain ⟨l', rfl, hq'⟩ := replicate_append_cons_ne (by decide : (3 : ℕ) ≠ 2) hq_head
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr
                ⟨cfg.pc, 3, .decJump 0 nz ns, rfl, hpc, hst0_upd, by decide, hc00, k, l', by omega, hq'⟩⟩
            · have ha3 : a = 3 := congrArg (·.2.2) hm_eq; have hoff : off = 2 := (by omega); subst ha3 hs'_eq hoff
              rcases hdec with ⟨hc00, k, l, hkl, hq⟩; rw [hq] at hq_head
              obtain ⟨rfl, hq'⟩ := replicate_append_cons_head_eq (by decide : (3 : ℕ) ≠ 2) hq_head
              have hk : k = cfg.regs 1 := (by omega); subst hk
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr
                ⟨cfg.pc, 4, .decJump 0 nz ns, rfl, hpc, hst0_upd, by decide, hc00, hq'⟩⟩
            · have ha0 : a = 0 := congrArg (·.2.2) hm_eq; have hoff : off = 0 := (by omega); subst ha0 hs'_eq hoff
              dsimp only [Dec0Inv] at hdec; rw [hdec] at hq_head
              have hs' : List.replicate (cfg.regs 0) 0 ++ 1 :: (List.replicate (cfg.regs 1) 2 ++ [3]) =
                  0 :: q' := by simpa [streamTokens, List.append_assoc] using hq_head
              obtain ⟨c0p, hc0p, hq'⟩ := replicate_append_cons_ne (by decide : (1 : ℕ) ≠ 0) hs'
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr ⟨cfg.pc, 5, .decJump 0 nz ns,
                rfl, hpc, hst0_upd, by decide, c0p, hc0p, 0, c0p, Nat.zero_add _,
                by simpa [List.append_assoc] using hq'⟩⟩
            · have ha0 : a = 0 := congrArg (·.2.2) hm_eq; have hoff : off = 5 := (by omega); subst ha0 hs'_eq hoff
              rcases hdec with ⟨c0p, hc0p, i, j, hij, hq⟩; rw [hq, List.append_assoc] at hq_head
              obtain ⟨j', rfl, hq'⟩ := replicate_append_cons_ne (by decide : (1 : ℕ) ≠ 0) hq_head
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr ⟨cfg.pc, 6, .decJump 0 nz ns,
                rfl, hpc, hst0_upd, by decide, c0p, hc0p, i, j', by omega,
                by simpa [List.append_assoc] using hq'⟩⟩
            · have ha1 : a = 1 := congrArg (·.2.2) hm_eq; have hoff : off = 5 := (by omega); subst ha1 hs'_eq hoff
              rcases hdec with ⟨c0p, hc0p, i, j, hij, hq⟩; rw [hq, List.append_assoc] at hq_head
              obtain ⟨rfl, hq'⟩ := replicate_append_cons_head_eq (by decide : (1 : ℕ) ≠ 0) hq_head
              have hi : i = c0p := (by omega); rw [hi] at hq'
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr
                ⟨cfg.pc, 7, .decJump 0 nz ns, rfl, hpc, hst0_upd, by decide, c0p, hc0p, hq'⟩⟩
            · have ha2 : a = 2 := congrArg (·.2.2) hm_eq; have hoff : off = 8 := (by omega); subst ha2 hs'_eq hoff
              rcases hdec with ⟨c0p, hc0p, k, l, hkl, hq⟩; rw [hq, List.append_assoc] at hq_head
              obtain ⟨l', rfl, hq'⟩ := replicate_append_cons_ne (by decide : (3 : ℕ) ≠ 2) hq_head
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr ⟨cfg.pc, 9, .decJump 0 nz ns,
                rfl, hpc, hst0_upd, by decide, c0p, hc0p, k, l', by omega,
                by simpa [List.append_assoc] using hq'⟩⟩
            · have ha3 : a = 3 := congrArg (·.2.2) hm_eq; have hoff : off = 8 := (by omega); subst ha3 hs'_eq hoff
              rcases hdec with ⟨c0p, hc0p, k, l, hkl, hq⟩; rw [hq, List.append_assoc] at hq_head
              obtain ⟨rfl, hq'⟩ := replicate_append_cons_head_eq (by decide : (3 : ℕ) ≠ 2) hq_head
              have hk : k = cfg.regs 1 := (by omega); subst hk
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr
                ⟨cfg.pc, 10, .decJump 0 nz ns, rfl, hpc, hst0_upd, by decide, c0p, hc0p, hq'⟩⟩
          · rcases hmatch with ⟨_, hdec⟩
            simp only [instrEdges, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, List.mem_cons,
              List.not_mem_nil, or_false] at he_ins
            rcases he_ins with h | h | h | h | h | h | h | h | h | h | h <;>
              obtain ⟨hs_eq, hb', hm_eq, hs'_eq⟩ := trans_inj h <;>
              try exact False.elim (Bool.noConfusion hb')
            · have ha0 : a = 0 := congrArg (·.2.2) hm_eq; have hoff : off = 0 := (by omega); subst ha0 hs'_eq hoff
              rcases hdec with ⟨i, j, hij, hq⟩; rw [hq, List.append_assoc] at hq_head
              obtain ⟨j', rfl, hq'⟩ := replicate_append_cons_ne (by decide : (1 : ℕ) ≠ 0) hq_head
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr ⟨cfg.pc, 1, .decJump 1 nz ns,
                rfl, hpc, hst0_upd, by decide, i, j', by omega, by simpa [List.append_assoc] using hq'⟩⟩
            · have ha1 : a = 1 := congrArg (·.2.2) hm_eq; have hoff : off = 0 := (by omega); subst ha1 hs'_eq hoff
              rcases hdec with ⟨i, j, hij, hq⟩; rw [hq, List.append_assoc] at hq_head
              obtain ⟨rfl, hq'⟩ := replicate_append_cons_head_eq (by decide : (1 : ℕ) ≠ 0) hq_head
              have hi : i = cfg.regs 0 := (by omega); subst hi
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr
                ⟨cfg.pc, 2, .decJump 1 nz ns, rfl, hpc, hst0_upd, by decide, hq'⟩⟩
            · have ha3 : a = 3 := congrArg (·.2.2) hm_eq; have hoff : off = 3 := (by omega); subst ha3 hs'_eq hoff
              dsimp only [Dec1Inv] at hdec; rw [hdec, List.append_assoc] at hq_head
              obtain ⟨hc10, hq'⟩ := replicate_append_cons_head_eq (by decide : (3 : ℕ) ≠ 2) hq_head
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr
                ⟨cfg.pc, 4, .decJump 1 nz ns, rfl, hpc, hst0_upd, by decide, hc10, hq'⟩⟩
            · have ha2 : a = 2 := congrArg (·.2.2) hm_eq; have hoff : off = 3 := (by omega); subst ha2 hs'_eq hoff
              dsimp only [Dec1Inv] at hdec; rw [hdec, List.append_assoc] at hq_head
              obtain ⟨c1p, hc1p, hq'⟩ := replicate_append_cons_ne (by decide : (3 : ℕ) ≠ 2) hq_head
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr ⟨cfg.pc, 5, .decJump 1 nz ns,
                rfl, hpc, hst0_upd, by decide, c1p, hc1p, 0, c1p, Nat.zero_add _,
                by simpa [List.append_assoc] using hq'⟩⟩
            · have ha2 : a = 2 := congrArg (·.2.2) hm_eq; have hoff : off = 5 := (by omega); subst ha2 hs'_eq hoff
              rcases hdec with ⟨c1p, hc1p, k, l, hkl, hq⟩; rw [hq, List.append_assoc] at hq_head
              obtain ⟨l', rfl, hq'⟩ := replicate_append_cons_ne (by decide : (3 : ℕ) ≠ 2) hq_head
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr ⟨cfg.pc, 6, .decJump 1 nz ns,
                rfl, hpc, hst0_upd, by decide, c1p, hc1p, k, l', by omega,
                by simpa [List.append_assoc] using hq'⟩⟩
            · have ha3 : a = 3 := congrArg (·.2.2) hm_eq; have hoff : off = 5 := (by omega); subst ha3 hs'_eq hoff
              rcases hdec with ⟨c1p, hc1p, k, l, hkl, hq⟩; rw [hq, List.append_assoc] at hq_head
              obtain ⟨rfl, hq'⟩ := replicate_append_cons_head_eq (by decide : (3 : ℕ) ≠ 2) hq_head
              have hk : k = c1p := (by omega); rw [hk] at hq'
              exact ⟨cfg, ⟨t, hrun_cfg⟩, Or.inr <| Or.inr <| Or.inr
                ⟨cfg.pc, 7, .decJump 1 nz ns, rfl, hpc, hst0_upd, by decide, c1p, hc1p, hq'⟩⟩
    · obtain ⟨a, ha3, rfl⟩ := hb1 m (by rw [hb]; simp)
      simp only [automaton, encodeMinskyNetwork, List.getD_cons_succ, List.getD_cons_zero,
        minskyAut1, relayEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      have ha_s : c.state 1 = 0 ∧ s' = a + 1 := by
        rcases he with h | h | h | h | h | h | h | h <;>
          obtain ⟨hsrc, hb', hm_eq, hdst⟩ := trans_inj h <;>
          try exact False.elim (Bool.noConfusion hb')
        · exact ⟨hsrc, by have : a = 0 := congrArg (fun x => x.2.2) hm_eq; subst this; exact hdst⟩
        · exact ⟨hsrc, by have : a = 1 := congrArg (fun x => x.2.2) hm_eq; subst this; exact hdst⟩
        · exact ⟨hsrc, by have : a = 2 := congrArg (fun x => x.2.2) hm_eq; subst this; exact hdst⟩
        · exact ⟨hsrc, by have : a = 3 := congrArg (fun x => x.2.2) hm_eq; subst this; exact hdst⟩
      rcases ha_s with ⟨hs1_0, rfl⟩
      change ValidMinskyState M ⟨Function.update c.state 1 (a + 1), Function.update c.buffer 1 rest⟩
      have hq_eq : queueOf ⟨Function.update c.state 1 (a + 1), Function.update c.buffer 1 rest⟩ = queueOf c := by
        have hp : pending1Tokens (a + 1) = [a] := by interval_cases a <;> rfl
        have hp0 : pending1Tokens (c.state 1) = [] := by rw [hs1_0]; rfl
        simp [queueOf, Function.update, hb, hp, hp0, msg01]
      have hbuf_upd : BufferValid ⟨Function.update c.state 1 (a + 1), Function.update c.buffer 1 rest⟩ :=
        ⟨by simp [Function.update]; omega, fun x hx => by simpa [Function.update] using hb0 x hx,
         fun x hx => hb1 x (by
           dsimp only at hx; rw [Function.update_self] at hx; rw [hb]; exact List.mem_cons_of_mem _ hx)⟩
      refine ⟨hbuf_upd, cfg, ⟨t, hrun_cfg⟩, ?_⟩
      simpa [Function.update, hq_eq] using hphase
private theorem state0_eq_two_implies_halting (M : Minsky2CM) {e : List Action} {c : MailboxConfig}
    (hrun : MailboxRun (encodeMinskyNetwork M) (mailboxInit (encodeMinskyNetwork M)) e c)
    (hc0 : c.state 0 = 2) :
    MinskyHaltsFrom M (mkCfg2 0 0 0) := by
  have hinit : ValidMinskyState M (mailboxInit (encodeMinskyNetwork M)) := by
    refine ⟨⟨by simp [mailboxInit, automaton, encodeMinskyNetwork, minskyAut1],
      fun _ h => by simp [mailboxInit] at h, fun _ h => by simp [mailboxInit] at h⟩,
      mkCfg2 0 0 0, ⟨0, rfl⟩, Or.inl ⟨by simp [mailboxInit, automaton, encodeMinskyNetwork, minskyAut0],
        rfl, by simp [queueOf, mailboxInit, pending1Tokens, automaton, encodeMinskyNetwork, minskyAut1]⟩⟩
  have hrun_pres : ∀ {c₁ c₂ : MailboxConfig} {e' : List Action},
      MailboxRun (encodeMinskyNetwork M) c₁ e' c₂ → ValidMinskyState M c₁ → ValidMinskyState M c₂ := by
    intro c₁ c₂ e' hr hv
    induction hr with
    | nil => exact hv
    | cons hs _ ih => exact ih (validMinskyState_step M hv hs)
  rcases hrun_pres hrun hinit with ⟨_, cfg, ⟨t, hrun_cfg⟩, hphase⟩
  rcases hphase with ⟨hst0, _⟩ | ⟨hst0, _⟩ | ⟨_, hhalt, _⟩ | ⟨pc, off, ins, _, _, hst0, _⟩
  · omega
  · omega
  · exact ⟨t, cfg, hrun_cfg, (isHaltingPC_iff M cfg).mp hhalt⟩
  · omega

/-- Exact halting-problem equivalence for `encodeMinskyNetwork`: `mailboxTraces` is non-empty iff
the `2`-counter Minsky machine halts from blank counters. -/
theorem mailboxTraces_encodeMinskyNetwork_nonempty_iff (M : Minsky2CM) :
    (mailboxTraces (encodeMinskyNetwork M)).Nonempty ↔ MinskyHaltsFrom M (mkCfg2 0 0 0) := by
  constructor
  · rintro ⟨_, e, c, hrun, hfin, _⟩; have hf0 := hfin 0 (by simp [encodeMinskyNetwork])
    simp only [automaton, encodeMinskyNetwork, List.getD_cons_zero, minskyAut0, List.mem_singleton] at hf0
    exact state0_eq_two_implies_halting M hrun hf0
  · exact forward_halting_to_mailbox M

/-- Exact synchronizability equivalence: `encodeMinskyNetwork M` is synchronizable iff `M` diverges
from `(0, 0, 0)`. -/
theorem synchronizable_encodeMinskyNetwork_iff (M : Minsky2CM) :
    Synchronizable (encodeMinskyNetwork M) ↔ ¬ MinskyHaltsFrom M (mkCfg2 0 0 0) := by
  rw [Synchronizable, syncTraces_encodeMinskyNetwork_eq_empty, ← Set.not_nonempty_iff_eq_empty,
    mailboxTraces_encodeMinskyNetwork_nonempty_iff]

end MinskyReduction
private theorem computablePred_of_iff_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → β} (hf : Computable f) {p : β → Prop} {q : α → Prop}
    (hp : ComputablePred p) (hiff : ∀ a, q a ↔ p (f a)) : ComputablePred q := by
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.mp hp
  refine ComputablePred.computable_iff.mpr ⟨fun a => g (f a), hg.comp hf, ?_⟩
  funext a; exact propext (hiff a)

/-- **Main Open Specification Discharge (`Brand & Zafiropulo 1983`, `MailboxSynchronizabilityWanted`
lines 149–150):**
there is no `TM2Decidable` decision procedure for `fun N : Network => WellFormed N ∧ Synchronizable N`. -/
theorem not_tm2Decidable_synchronizable :
    ¬TM2Decidable fun N : Network => WellFormed N ∧ Synchronizable N := by
  intro htm
  have hcomp : ComputablePred fun N : Network => WellFormed N ∧ Synchronizable N := computablePred_of_tm2Decidable htm
  have hnot_halt : ComputablePred fun M : Minsky2CM => ¬ MinskyHaltsFrom M (mkCfg2 0 0 0) :=
    computablePred_of_iff_comp primrec_encodeMinskyNetwork.to_comp hcomp fun M => by
      simp [wellFormed_encodeMinskyNetwork M, synchronizable_encodeMinskyNetwork_iff M]
  have hhalt : ComputablePred TwoCounterHalting := by
    obtain ⟨g, hg, hgp⟩ := ComputablePred.computable_iff.mp hnot_halt
    refine ComputablePred.computable_iff.mpr ⟨fun M => !g M, Primrec.not.to_comp.comp hg, ?_⟩
    funext M; apply propext
    have hm : (¬ MinskyHaltsFrom M (mkCfg2 0 0 0)) ↔ g M = true := iff_of_eq (congrFun hgp M)
    change MinskyHaltsFrom M (mkCfg2 0 0 0) ↔ (!g M) = true; cases hgm : g M <;> simp [hgm] at hm ⊢ <;> exact hm
  exact twoCounterHalting_undecidable.2.2 hhalt

/-! ## Section 4: Brand–Zafiropulo '83 Control-State Reachability, Finkel–Lozes '23 `k`-Sync Hierarchy,
& P2P vs. Mailbox Separation -/

/-- Asynchronous CFSM control-state reachability predicate: participant `p` can reach control state
`q` along some mailbox run from `mailboxInit N`. -/
def ControlStateReachable (N : Network) (p q : ℕ) : Prop :=
  ∃ e c, MailboxRun N (mailboxInit N) e c ∧ c.state p = q

/-- **`Brand & Zafiropulo (1983)` FIFO CFSM Control-State Reachability Undecidability (*J. ACM*,
`doi:10.1145/322374.322380`):**
control-state reachability in well-formed 2-party FIFO CFSMs is undecidable (`¬ ComputablePred`,
hence `¬ TM2Decidable`). -/
theorem bz83_fifo_cfsm_reachability_undecidable :
    (¬ ComputablePred fun N : Network => WellFormed N ∧ ControlStateReachable N 0 2) ∧
    (¬ TM2Decidable fun N : Network => WellFormed N ∧ ControlStateReachable N 0 2) := by
  have hiff : ∀ M : Minsky2CM,
      ControlStateReachable (encodeMinskyNetwork M) 0 2 ↔ MinskyHaltsFrom M (mkCfg2 0 0 0) := by
    intro M; constructor
    · rintro ⟨e, c, hrun, hst⟩; exact state0_eq_two_implies_halting M hrun hst
    · intro hh; obtain ⟨_, e, c, hrun, hfin, _⟩ := (mailboxTraces_encodeMinskyNetwork_nonempty_iff M).mpr hh
      have hf0 := hfin 0 (by simp [encodeMinskyNetwork])
      simp only [automaton, encodeMinskyNetwork, List.getD_cons_zero, minskyAut0, List.mem_singleton] at hf0
      exact ⟨e, c, hrun, hf0⟩
  have hnc : ¬ ComputablePred fun N : Network => WellFormed N ∧ ControlStateReachable N 0 2 := by
    intro hc
    have hhalt : ComputablePred TwoCounterHalting :=
      computablePred_of_iff_comp primrec_encodeMinskyNetwork.to_comp hc fun M => by
        change MinskyHaltsFrom M (mkCfg2 0 0 0) ↔ _; simp [wellFormed_encodeMinskyNetwork M, hiff M]
    exact twoCounterHalting_undecidable.2.2 hhalt
  exact ⟨hnc, fun htm => hnc (computablePred_of_tm2Decidable htm)⟩

/-- Single-round `k`-exchange execution block (`Finkel & Lozes 2023`, *LMCS*
`doi:10.46298/lmcs-19(4:33)2023`): starting from empty buffers, executes a non-empty send-only
batch `e_s` of length `1 ≤ e_s.length ≤ k`, followed by a receive-only draining batch `e_r`
returning all buffers to empty. -/
inductive ExchangeRoundStep (k : ℕ) (N : Network) :
    MailboxConfig → List Action → MailboxConfig → Prop
  | mk {c c_mid c' : MailboxConfig} {e_s e_r : List Action} (hc : ∀ q, c.buffer q = []) (hne : 1 ≤ e_s.length)
      (hle : e_s.length ≤ k)
      (hs : ∀ act ∈ e_s, act.1 = true)
      (hr : ∀ act ∈ e_r, act.1 = false)
      (hrun_s : MailboxRun N c e_s c_mid)
      (hrun_r : MailboxRun N c_mid e_r c')
      (hc' : ∀ q, c'.buffer q = []) :
      ExchangeRoundStep k N c (e_s ++ e_r) c'

/-- Multi-round `k`-exchange execution trace (`Finkel & Lozes 2023`). -/
inductive KExchangeRun (k : ℕ) (N : Network) : MailboxConfig → List Action → MailboxConfig → Prop
  | nil (c : MailboxConfig) : KExchangeRun k N c [] c
  | cons {c c' c'' : MailboxConfig} {e₁ e₂ : List Action} : ExchangeRoundStep k N c e₁ c' →
      KExchangeRun k N c' e₂ c'' →
      KExchangeRun k N c (e₁ ++ e₂) c''

/-- `k`-synchronous bounded-exchange trace language (`kExchangeTraces k N`). -/
def kExchangeTraces (k : ℕ) (N : Network) : Set (List Message) :=
  {w | ∃ (e : List Action) (c : MailboxConfig), KExchangeRun k N (mailboxInit N) e c ∧ IsFinal N c.state ∧ sends e = w}

/-- `k`-synchronizability predicate (`kExchangeTraces k N = mailboxTraces N`). -/
def KSynchronizable (k : ℕ) (N : Network) : Prop :=
  kExchangeTraces k N = mailboxTraces N
private theorem kExchangeRun_to_mailboxRun {k : ℕ} {N : Network} {c c' : MailboxConfig}
    {e : List Action} (h : KExchangeRun k N c e c') :
    MailboxRun N c e c' := by
  induction h with
  | nil => exact MailboxRun.nil _
  | cons hr _ ih =>
    rcases hr with ⟨_, _, _, _, _, hs, hr', _⟩; exact mailboxRun_trans (mailboxRun_trans hs hr') ih

/-- Every `k`-exchange trace is a valid asynchronous mailbox trace. -/
theorem kExchangeTraces_subset_mailboxTraces (k : ℕ) (N : Network) :
    kExchangeTraces k N ⊆ mailboxTraces N := by
  rintro w ⟨e, c, hrun, hfin, rfl⟩; exact ⟨e, c, kExchangeRun_to_mailboxRun hrun, hfin, rfl⟩
private theorem sends_append (e₁ e₂ : List Action) : sends (e₁ ++ e₂) = sends e₁ ++ sends e₂ := by
  unfold sends; rw [List.filterMap_append]
private theorem all_recv_empty_buf_stutter {N : Network} {c c' : MailboxConfig} {e : List Action}
    (hc : ∀ q, c.buffer q = []) (hr : ∀ act ∈ e, act.1 = false) (hrun : MailboxRun N c e c') :
    e = [] ∧ c' = c := by
  cases hrun with
  | nil => exact ⟨rfl, rfl⟩
  | @cons _ _ _ act _ hstep _ =>
    have hact : act.1 = false := hr act (by simp)
    cases hstep with
    | send => cases hact
    | @receive m s' rest _ hb => rw [hc m.2.1] at hb; cases hb
private theorem only_one_buf_drain {N : Network} {c c' : MailboxConfig} {m₀ : Message} {e : List Action}
    (hbuf : ∀ q, c.buffer q = if q = m₀.2.1 then [m₀] else [])
    (hr : ∀ act ∈ e, act.1 = false)
    (hrun : MailboxRun N c e c')
    (hc' : ∀ q, c'.buffer q = []) :
    ∃ s₂, (c.state m₀.2.1, (false, m₀), s₂) ∈ (automaton N m₀.2.1).2.1 ∧
      e = [(false, m₀)] ∧ c'.state = Function.update c.state m₀.2.1 s₂ := by
  cases hrun with
  | nil => have hc0 := hc' m₀.2.1; rw [hbuf m₀.2.1] at hc0; simp at hc0
  | @cons _ c₁ _ act rest hstep htail =>
    have hact : act.1 = false := hr act (by simp)
    have hrest : ∀ a ∈ rest, a.1 = false := fun a ha => hr a (by simp [ha])
    cases hstep with
    | send => cases hact
    | @receive m s₂ rem he hb =>
      have hq : m.2.1 = m₀.2.1 := by
        by_contra hne; rw [hbuf m.2.1] at hb; simp [hne] at hb
      have hrem : m = m₀ ∧ rem = [] := by
        rw [hbuf m.2.1, hq] at hb; simp at hb; exact ⟨hb.1.symm, hb.2⟩
      rcases hrem with ⟨rfl, rfl⟩
      have hemp₁ : ∀ q, (⟨Function.update c.state m.2.1 s₂,
          Function.update c.buffer m.2.1 []⟩ : MailboxConfig).buffer q = [] := by
        intro q; by_cases hqm : q = m.2.1
        · subst hqm; simp [Function.update]
        · simp [Function.update, hqm, hbuf q]
      obtain ⟨rfl, rfl⟩ := all_recv_empty_buf_stutter hemp₁ hrest htail; exact ⟨s₂, he, rfl, rfl⟩

/-- **Exact `1`-Exchange = Synchronous Semantics (`Finkel & Lozes 2023`):**
on every `WellFormed` network `N`, `kExchangeTraces 1 N = syncTraces N`. -/
theorem kExchangeTraces_one_eq_syncTraces (N : Network) (hWF : WellFormed N) :
    kExchangeTraces 1 N = syncTraces N := by
  ext w; constructor
  · rintro ⟨e, c, hrun, hfin, rfl⟩
    have hsync : ∀ {c₁ c₂ : MailboxConfig} {e' : List Action},
        KExchangeRun 1 N c₁ e' c₂ → ∃ w', SyncRun N c₁.state w' c₂.state ∧ sends e' = w' := by
      intro c₁ c₂ e' hr
      induction hr with
      | nil c => exact ⟨[], SyncRun.nil c.state, rfl⟩
      | @cons ca cb cc ea eb hround _ ih =>
        cases hround with
        | mk hca hge1 hle1 hst hrt hrun_s hrun_r hcb =>
          cases hrun_s with
          | nil => simp at hge1
          | @cons _ cmid₁ _ act rest hstep htail =>
            have hrest_nil : rest = [] := by cases rest <;> simp_all
            subst hrest_nil
            cases htail with
            | nil =>
              have hact : act.1 = true := hst act (by simp)
              rcases act with ⟨b, m⟩; dsimp only at hact; subst hact
              cases hstep with
              | @send _ s₁ he₁ =>
                have hm1_lt : m.1 < N.length := by
                  by_contra hge
                  rw [automaton_nil_of_ge (Nat.le_of_not_lt hge)] at he₁; cases he₁
                have hne : m.1 ≠ m.2.1 := (hWF m.1 hm1_lt (ca.state m.1) true m s₁ he₁).1
                have hbuf_mid : ∀ q,
                    (Function.update ca.buffer m.2.1 (ca.buffer m.2.1 ++ [m])) q = if q = m.2.1 then [m] else [] := by
                  intro q; by_cases hqm : q = m.2.1
                  · subst hqm; simp [Function.update, hca]
                  · simp [Function.update, hqm, hca]
                obtain ⟨s₂, he₂, rfl, hcb_st⟩ := only_one_buf_drain hbuf_mid hrt hrun_r hcb
                dsimp only at he₂; rw [Function.update_of_ne hne.symm] at he₂
                have hstep' : SyncStep N ca.state m cb.state := by
                  rw [hcb_st]; exact SyncStep.mk ca.state m s₁ s₂ he₁ he₂
                obtain ⟨w_tail, hrun_tail, hw_tail⟩ := ih; refine ⟨m :: w_tail, SyncRun.cons hstep' hrun_tail, ?_⟩
                rw [sends_append, sends_append, ← hw_tail]; simp [sends]
    obtain ⟨w', hsr, hsw⟩ := hsync hrun; exact ⟨c.state, hsw ▸ hsr, hfin⟩
  · rintro ⟨st, hrun, hfin⟩
    have hk : ∀ {st₁ st₂ : ℕ → ℕ} {w' : List Message}, SyncRun N st₁ w' st₂ →
        ∃ e, KExchangeRun 1 N ⟨st₁, fun _ => []⟩ e ⟨st₂, fun _ => []⟩ ∧ sends e = w' := by
      intro st₁ st₂ w' hr
      induction hr with
      | nil st => exact ⟨[], KExchangeRun.nil _, rfl⟩
      | @cons sta stb stc m w' hs _ ih =>
        cases hs with
        | mk s₁ s₂ h₁ h₂ =>
          have hm1_lt : m.1 < N.length := by
            by_contra hge; rw [automaton_nil_of_ge (Nat.le_of_not_lt hge)] at h₁; cases h₁
          have hne : m.1 ≠ m.2.1 := (hWF m.1 hm1_lt (sta m.1) true m s₁ h₁).1
          let cmid : MailboxConfig := ⟨Function.update sta m.1 s₁, Function.update (fun _ => []) m.2.1 [m]⟩
          let cend : MailboxConfig := ⟨Function.update (Function.update sta m.1 s₁) m.2.1 s₂, fun _ => []⟩
          have hs_step : MailboxStep N ⟨sta, fun _ => []⟩ (true, m) cmid := by
            simpa [cmid] using MailboxStep.send ⟨sta, fun _ => []⟩ m s₁ h₁
          have hr_step : MailboxStep N cmid (false, m) cend := by
            have hst_m2 : cmid.state m.2.1 = sta m.2.1 := by
              simp [cmid, Function.update_of_ne hne.symm]
            have hbuf_m2 : cmid.buffer m.2.1 = m :: [] := by simp [cmid, Function.update]
            have hstep' := MailboxStep.receive cmid m s₂ [] (by rwa [hst_m2]) hbuf_m2
            convert hstep' using 2
            funext q; by_cases hqm : q = m.2.1
            · subst hqm; simp [Function.update]
            · simp [cmid, Function.update, hqm]
          have hround : ExchangeRoundStep 1 N ⟨sta, fun _ => []⟩ ([(true, m)] ++ [(false, m)]) cend :=
            ExchangeRoundStep.mk (fun _ => rfl) (by simp) (by simp)
              (fun _ h => by simp at h; rw [h]) (fun _ h => by simp at h; rw [h])
              (mailboxRun_single hs_step) (mailboxRun_single hr_step) (fun _ => rfl)
          obtain ⟨eb, heb, hsb⟩ := ih; refine ⟨([(true, m)] ++ [(false, m)]) ++ eb, KExchangeRun.cons hround heb, ?_⟩
          rw [sends_append, sends_append, hsb]; simp [sends]
    obtain ⟨e, he, hse⟩ := hk hrun; exact ⟨e, ⟨st, fun _ => []⟩, he, hfin, hse⟩

/-- Transition witness `exchangeWitnessNetwork k`: `0` sends `k` messages `(0,1,0)..(0,1,k-1)` and
receives `(1,0,99)`, while `1` sends `(1,0,99)` and receives `(0,1,0)..(0,1,k-1)`. -/
def exchangeWitnessAut0 (k : ℕ) : Automaton :=
  (0, ((List.range k).map fun i => (i, (true, (0, 1, i)), i + 1)) ++ [(k, (false, (1, 0, 99)), k + 1)], [k + 1])

/-- Participant `1` of `exchangeWitnessNetwork k`. -/
def exchangeWitnessAut1 (k : ℕ) : Automaton :=
  (0, (0, (true, (1, 0, 99)), 1) :: ((List.range k).map fun i => (i + 1, (false, (0, 1, i)), i + 2)), [k + 1])

/-- Full two-party network separating `k`-synchronizability from `(k+1)`-synchronizability. -/
def exchangeWitnessNetwork (k : ℕ) : Network :=
  [exchangeWitnessAut0 k, exchangeWitnessAut1 k]

/-- Every `exchangeWitnessNetwork k` is `WellFormed`. -/
theorem wellFormed_exchangeWitnessNetwork (k : ℕ) :
    WellFormed (exchangeWitnessNetwork k) := by
  intro p hp s b m s' hmem; dsimp only [exchangeWitnessNetwork, List.length_cons, List.length_nil] at hp
  interval_cases p
  · simp only [automaton, exchangeWitnessNetwork, List.getD_cons_zero, exchangeWitnessAut0,
      List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hmem
    rcases hmem with ⟨i, _, h⟩ | h <;> obtain ⟨_, rfl, rfl, _⟩ := trans_inj h <;>
      exact ⟨by simp, by simp [exchangeWitnessNetwork], by simp [exchangeWitnessNetwork],
        by intro h_; cases h_ <;> rfl, by intro h_; cases h_ <;> rfl⟩
  · simp only [automaton, exchangeWitnessNetwork, List.getD_cons_succ, List.getD_cons_zero,
      exchangeWitnessAut1, List.mem_cons, List.mem_map, List.mem_range] at hmem
    rcases hmem with h | ⟨i, _, h⟩ <;> obtain ⟨_, rfl, rfl, _⟩ := trans_inj h <;>
      exact ⟨by simp, by simp [exchangeWitnessNetwork], by simp [exchangeWitnessNetwork],
        by intro h_; cases h_ <;> rfl, by intro h_; cases h_ <;> rfl⟩

/-- Unified `k`-exchange emptiness lemma for any 2-party network whose initial prefix requires
participant `0` to send `k` messages to `1` before receiving and participant `1` to send `1`
message to `0` before receiving. -/
private theorem prefixK_exchange_empty {k : ℕ} (_hk : 1 ≤ k) {N : Network} (hlen : N.length = 2)
    (hinit0 : (automaton N 0).1 = 0) (hinit1 : (automaton N 1).1 = 0)
    (hnotfin : 0 ∉ (automaton N 0).2.2)
    (hsend0 : ∀ s m s', s ≤ k → (s, (true, m), s') ∈ (automaton N 0).2.1 → s < k ∧ m.2.1 = 1 ∧ s' = s + 1)
    (hsend1 : ∀ s m s', s ≤ 1 → (s, (true, m), s') ∈ (automaton N 1).2.1 → s = 0 ∧ m.2.1 = 0 ∧ s' = 1)
    (hrecv0 : ∀ s m s', (s, (false, m), s') ∈ (automaton N 0).2.1 → k ≤ s)
    (hrecv1 : ∀ s m s', (s, (false, m), s') ∈ (automaton N 1).2.1 → 1 ≤ s) :
    kExchangeTraces k N = ∅ := by
  ext w; simp only [kExchangeTraces, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨e, c, hrun, hfin, _⟩
  cases hrun with
  | nil =>
    have hf0 := hfin 0 (by omega); simp only [mailboxInit, hinit0] at hf0; exact hnotfin hf0
  | @cons _ c₁ _ e₁ e₂ hround _ =>
    cases hround with
    | @mk c_mid _ e_s e_r hbuf0 hge1 hle_k hs hr hrun_s hrun_r hbuf1 =>
      have hsend_inv : ∀ {ca cc : MailboxConfig} {es : List Action}, ca.state 0 ≤ k → ca.state 1 ≤ 1 →
          (ca.buffer 1).length = ca.state 0 → (ca.buffer 0).length = ca.state 1 →
          (∀ act ∈ es, act.1 = true) → MailboxRun N ca es cc →
          cc.state 0 + cc.state 1 = ca.state 0 + ca.state 1 + es.length ∧
          cc.state 0 ≤ k ∧ cc.state 1 ≤ 1 ∧
          (cc.buffer 1).length = cc.state 0 ∧ (cc.buffer 0).length = cc.state 1 := by
        intro ca cc es h0 h1 hb1 hb0 hact hrun'
        induction hrun' with
        | nil => exact ⟨by simp, h0, h1, hb1, hb0⟩
        | @cons ca _ cc act rest hstep _ ih =>
          have ha : act.1 = true := hact act (by simp)
          have hrest : ∀ x ∈ rest, x.1 = true := fun x hx => hact x (by simp [hx])
          cases hstep with
          | receive => cases ha
          | @send m s' he =>
            have hm1 : m.1 < 2 := by
              by_contra hge; rw [automaton_nil_of_ge (by omega)] at he; cases he
            interval_cases hm : m.1
            · obtain ⟨hlt, hm2, rfl⟩ := hsend0 (ca.state 0) m s' h0 he
              have h := ih (by simp [Function.update]; omega) (by simpa [Function.update] using h1)
                (by simp [Function.update, hm2, hb1]) (by simp [Function.update, hm2, hb0]) hrest
              dsimp only at h; simp [Function.update] at h; exact ⟨by simp only [List.length_cons]; omega, h.2⟩
            · obtain ⟨hsrc, hm2, rfl⟩ := hsend1 (ca.state 1) m s' h1 he
              have h := ih (by simpa [Function.update] using h0) (by simp [Function.update])
                (by simp [Function.update, hm2, hb1]) (by simp [Function.update, hm2, hb0, hsrc]) hrest
              dsimp only at h; simp [Function.update] at h; exact ⟨by simp only [List.length_cons]; omega, h.2⟩
      have hrecv_inv : ∀ {ca cc : MailboxConfig} {er : List Action},
          (∀ act ∈ er, act.1 = false) → MailboxRun N ca er cc →
          (ca.state 0 < k → cc.buffer 0 = ca.buffer 0 ∧ cc.state 0 = ca.state 0) ∧
          (ca.state 1 = 0 → cc.buffer 1 = ca.buffer 1 ∧ cc.state 1 = 0) := by
        intro ca cc er hact hrun'
        induction hrun' with
        | nil => exact ⟨fun _ => ⟨rfl, rfl⟩, fun h0 => ⟨rfl, h0⟩⟩
        | @cons ca _ cc act rest hstep _ ih =>
          have ha : act.1 = false := hact act (by simp)
          have hrest : ∀ x ∈ rest, x.1 = false := fun x hx => hact x (by simp [hx])
          cases hstep with
          | send => cases ha
          | @receive m s' rem he _ =>
            have hm2 : m.2.1 < 2 := by
              by_contra hge; rw [automaton_nil_of_ge (by omega)] at he; cases he
            obtain ⟨ih0, ih1⟩ := ih hrest; refine ⟨fun hlt => ?_, fun h0 => ?_⟩
            · interval_cases hm : m.2.1
              · have := hrecv0 _ _ _ he; omega
              · obtain ⟨hb', hs'⟩ := ih0 (by simpa [Function.update] using hlt)
                exact ⟨by simpa [Function.update] using hb', by simpa [Function.update] using hs'⟩
            · interval_cases hm : m.2.1
              · obtain ⟨hb', hs'⟩ := ih1 (by simpa [Function.update] using h0)
                exact ⟨by simpa [Function.update] using hb', by simpa [Function.update] using hs'⟩
              · have := hrecv1 _ _ _ he; omega
      obtain ⟨hsum, _, hm1, hlen1, hlen0⟩ := hsend_inv (by simp [mailboxInit, hinit0]) (by simp [mailboxInit, hinit1])
        (by simp [mailboxInit, hinit0]) (by simp [mailboxInit, hinit1]) hs hrun_s
      obtain ⟨hblk0, hblk1⟩ := hrecv_inv hr hrun_r; simp only [mailboxInit, hinit0, hinit1, Nat.zero_add] at hsum
      by_cases hs1 : c_mid.state 1 = 0
      · have hb1_nil : c_mid.buffer 1 = [] := (hblk1 hs1).1 ▸ hbuf1 1; rw [hb1_nil] at hlen1; simp at hlen1; omega
      · have hlt0 : c_mid.state 0 < k := by omega
        have hb0_nil : c_mid.buffer 0 = [] := (hblk0 hlt0).1 ▸ hbuf1 0; rw [hb0_nil] at hlen0; simp at hlen0; omega
private theorem exchangeWitness_k_empty (k : ℕ) (hk : 1 ≤ k) : kExchangeTraces k (exchangeWitnessNetwork k) = ∅ := by
  refine prefixK_exchange_empty hk rfl rfl rfl (by simp [automaton, exchangeWitnessNetwork,
      exchangeWitnessAut0]) ?_ ?_ ?_ ?_
  · intro s m s' _ hmem
    simp only [automaton, exchangeWitnessNetwork, List.getD_cons_zero, exchangeWitnessAut0,
      List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hmem
    rcases hmem with ⟨i, hi, h⟩ | h
    · obtain ⟨h1, _, h3, h4⟩ := trans_inj h; subst h1 h3 h4; exact ⟨hi, rfl, rfl⟩
    · exact False.elim (Bool.noConfusion (trans_inj h).2.1)
  · intro s m s' _ hmem
    simp only [automaton, exchangeWitnessNetwork, List.getD_cons_succ, List.getD_cons_zero,
      exchangeWitnessAut1, List.mem_cons, List.mem_map, List.mem_range] at hmem
    rcases hmem with h | ⟨_, _, h⟩
    · obtain ⟨h1, _, h3, h4⟩ := trans_inj h; subst h1 h3 h4; exact ⟨rfl, rfl, rfl⟩
    · exact False.elim (Bool.noConfusion (trans_inj h).2.1)
  · intro s m s' hmem
    simp only [automaton, exchangeWitnessNetwork, List.getD_cons_zero, exchangeWitnessAut0,
      List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hmem
    rcases hmem with ⟨_, _, h⟩ | h
    · exact False.elim (Bool.noConfusion (trans_inj h).2.1)
    · have h1 := (trans_inj h).1; omega
  · intro s m s' hmem
    simp only [automaton, exchangeWitnessNetwork, List.getD_cons_succ, List.getD_cons_zero,
      exchangeWitnessAut1, List.mem_cons, List.mem_map, List.mem_range] at hmem
    rcases hmem with h | ⟨_, _, h⟩
    · exact False.elim (Bool.noConfusion (trans_inj h).2.1)
    · have h1 := (trans_inj h).1; omega
private theorem mailboxRun_snoc_ind {N : Network} {P : MailboxConfig → List Action → Prop}
    {c₀ cₙ : MailboxConfig} {e : List Action} (h0 : P c₀ [])
    (hstep : ∀ {ca cb : MailboxConfig} {act : Action} {pre : List Action},
      P ca pre → MailboxStep N ca act cb → P cb (pre ++ [act]))
    (hrun : MailboxRun N c₀ e cₙ) : P cₙ e := by
  have hgen : ∀ {c₁ c₂ : MailboxConfig} {e₁ e₂ : List Action}, MailboxRun N c₁ e₂ c₂ → P c₁ e₁ → P c₂ (e₁ ++ e₂) := by
    intro c₁ c₂ e₁ e₂ hr; induction hr generalizing e₁ with
    | nil => intro hp; simpa using hp
    | @cons ca cb cc act rest hs _ ih => intro hp; simpa [List.append_assoc] using ih (hstep hp hs)
  simpa using hgen hrun h0
private theorem list_interleave_single {α : Type*} (f : α → Bool) (y : α)
    {w L0 : List α} (hf : w.filter f = [y]) (hg : w.filter (fun x => !f x) = L0) :
    ∃ j ≤ L0.length, w = L0.take j ++ [y] ++ L0.drop j := by
  induction w generalizing L0 with
  | nil => simp at hf
  | cons a w ih =>
    cases hfa : f a
    · simp only [List.filter_cons, hfa, Bool.not_false, ↓reduceIte] at hf hg; obtain ⟨j, hj, hw⟩ := ih hf rfl
      refine ⟨j + 1, by rw [← hg]; exact Nat.succ_le_succ hj, ?_⟩
      rw [← hg, List.take_succ_cons, List.drop_succ_cons]; simp only [List.cons_append]; rw [← hw]
    · simp only [List.filter_cons, hfa, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hf hg
      rcases List.cons.inj hf with ⟨rfl, hf0⟩
      have hw_eq : w = L0 := by
        rw [← hg, List.filter_eq_self.mpr]; intro x hx; by_contra hxt
        have hfx : f x = true := Bool.eq_true_of_not_eq_false (by simpa using hxt)
        have hmem : x ∈ w.filter f := List.mem_filter.mpr ⟨hx, hfx⟩; rw [hf0] at hmem; cases hmem
      exact ⟨0, Nat.zero_le _, by simp [hw_eq]⟩
private def ewCfg (s0 s1 : ℕ) (b0 b1 : List Message) : MailboxConfig :=
  ⟨fun p => if p = 0 then s0 else if p = 1 then s1 else 0, fun q => if q = 0 then b0 else if q = 1 then b1 else []⟩
private theorem ewRunSend0 (k s1 : ℕ) (b0 : List Message) :
    ∀ a len, a + len ≤ k → ∀ b1,
      MailboxRun (exchangeWitnessNetwork k) (ewCfg a s1 b0 b1) ((List.range len).map fun i => (true, (0, 1, a + i)))
        (ewCfg (a + len) s1 b0 (b1 ++ (List.range len).map fun i => (0, 1, a + i)))
  | a, 0, _, b1 => by simpa [ewCfg] using MailboxRun.nil _
  | a, len + 1, hle, b1 => by
    have hstep : MailboxStep (exchangeWitnessNetwork k) (ewCfg a s1 b0 b1) (true, (0, 1, a))
        (ewCfg (a + 1) s1 b0 (b1 ++ [(0, 1, a)])) := by
      have he : (a, (true, (0, 1, a)), a + 1) ∈ (automaton (exchangeWitnessNetwork k) 0).2.1 := by
        simp only [automaton, exchangeWitnessNetwork, List.getD_cons_zero, exchangeWitnessAut0,
          List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl ⟨a, by omega, rfl⟩
      convert MailboxStep.send (ewCfg a s1 b0 b1) (0, 1, a) (a + 1) he using 2
      · funext p; by_cases hp : p = 0 <;> simp [ewCfg, Function.update, hp]
      · funext q; by_cases hq1 : q = 1 <;> simp [ewCfg, Function.update, hq1]
    have hrun := MailboxRun.cons hstep (ewRunSend0 k s1 b0 (a + 1) len (by omega) (b1 ++ [(0, 1, a)]))
    simpa [List.range_succ_eq_map, Function.comp_def, Nat.add_assoc, Nat.add_comm 1, List.append_assoc] using hrun
private theorem ewRunRecv0 (k s0 : ℕ) (b0 : List Message) :
    ∀ a len, a + len ≤ k → ∀ suf,
      MailboxRun (exchangeWitnessNetwork k)
        (ewCfg s0 (a + 1) b0 (((List.range len).map fun i => (0, 1, a + i)) ++ suf))
        ((List.range len).map fun i => (false, (0, 1, a + i)))
        (ewCfg s0 (a + len + 1) b0 suf)
  | a, 0, _, suf => by simpa [ewCfg] using MailboxRun.nil _
  | a, len + 1, hle, suf => by
    let tail := ((List.range len).map fun i => (0, 1, a + 1 + i)) ++ suf
    have hstep : MailboxStep (exchangeWitnessNetwork k) (ewCfg s0 (a + 1) b0 ((0, 1, a) :: tail)) (false, (0, 1, a))
        (ewCfg s0 (a + 1 + 1) b0 tail) := by
      have he : (a + 1, (false, (0, 1, a)), a + 2) ∈ (automaton (exchangeWitnessNetwork k) 1).2.1 := by
        simp only [automaton, exchangeWitnessNetwork, List.getD_cons_succ, List.getD_cons_zero,
          exchangeWitnessAut1, List.mem_cons, List.mem_map, List.mem_range]
        exact Or.inr ⟨a, by omega, rfl⟩
      convert MailboxStep.receive (ewCfg s0 (a + 1) b0 ((0, 1, a) :: tail)) (0, 1, a) (a + 2)
        tail (by simpa [ewCfg] using he) (by simp [ewCfg]) using 2
      · funext p; by_cases hp1 : p = 1 <;> by_cases hp0 : p = 0 <;>
          simp [ewCfg, Function.update, hp0, hp1]
      · funext q; by_cases hq1 : q = 1 <;> simp [ewCfg, Function.update, hq1]
    have hrun := MailboxRun.cons hstep (ewRunRecv0 k s0 b0 (a + 1) len (by omega) suf)
    simpa [tail, List.range_succ_eq_map, Function.comp_def, Nat.add_assoc, Nat.add_comm 1,
      Nat.add_left_comm] using hrun
private theorem exchangeWitness_trace_shape (k : ℕ) {w : List Message}
    (hw : w ∈ mailboxTraces (exchangeWitnessNetwork k)) :
    ∃ j ≤ k, w = ((List.range j).map fun i => (0, 1, i)) ++ [(1, 0, 99)] ++
      ((List.range (k - j)).map fun i => (0, 1, j + i)) := by
  rcases hw with ⟨e, c, hrun, hfin, rfl⟩
  let P (cfg : MailboxConfig) (pre : List Action) : Prop := cfg.state 0 ≤ k + 1 ∧ cfg.state 1 ≤ k + 1 ∧
    (∀ x ∈ sends pre, x.1 = 0 ∨ x.1 = 1) ∧
    (sends pre).filter (fun m => decide (m.1 = 0)) = (List.range (min (cfg.state 0) k)).map (fun i => (0, 1, i)) ∧
    (sends pre).filter (fun m => decide (m.1 = 1)) = (if cfg.state 1 = 0 then [] else [(1, 0, 99)])
  have hinv : P c e := by
    refine mailboxRun_snoc_ind ?_ ?_ hrun
    · simp [P, mailboxInit, automaton, exchangeWitnessNetwork, exchangeWitnessAut0, exchangeWitnessAut1, sends]
    · rintro ca cb act pre ⟨hs0, hs1, hmem, hf0, hf1⟩ hstep
      cases hstep with
      | @send m s' he =>
        have hm1 : m.1 < 2 := by
          by_contra hge
          rw [automaton_nil_of_ge (by simp [exchangeWitnessNetwork]; omega)] at he; cases he
        have hmem' : ∀ x ∈ sends (pre ++ [(true, m)]), x.1 = 0 ∨ x.1 = 1 := by
          intro x hx; rw [sends_append] at hx; simp only [sends, List.filterMap_cons,
            List.filterMap_nil, ↓reduceIte, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hmem x hx
          · omega
        interval_cases hm : m.1
        · simp only [automaton, exchangeWitnessNetwork, List.getD_cons_zero, exchangeWitnessAut0,
            List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at he
          rcases he with ⟨i, hi, heq⟩ | heq
          · obtain ⟨hsrc, _, rfl, hdst⟩ := trans_inj heq; subst hdst
            refine ⟨by simp [Function.update]; omega, by simpa [Function.update] using hs1, hmem', ?_, ?_⟩
            · dsimp only; rw [Function.update_self, sends_append, List.filter_append, hf0, ← hsrc,
                min_eq_left (Nat.le_of_lt hi), min_eq_left (Nat.succ_le_of_lt hi),
                List.range_succ, List.map_append, List.map_singleton]; congr 1
            · dsimp only; rw [sends_append, List.filter_append, hf1]; simp [sends, Function.update]
          · exact False.elim (Bool.noConfusion (trans_inj heq).2.1)
        · simp only [automaton, exchangeWitnessNetwork, List.getD_cons_succ, List.getD_cons_zero,
            exchangeWitnessAut1, List.mem_cons, List.mem_map, List.mem_range] at he
          rcases he with heq | ⟨_, _, heq⟩
          · obtain ⟨hsrc, _, rfl, hdst⟩ := trans_inj heq; subst hdst
            refine ⟨by simpa [Function.update] using hs0, by simp [Function.update], hmem', ?_, ?_⟩
            · dsimp only; rw [Function.update_of_ne Nat.zero_ne_one, sends_append,
                List.filter_append, hf0]; simp [sends]
            · dsimp only; rw [sends_append, List.filter_append, hf1, hsrc]; simp [sends, Function.update]
          · exact False.elim (Bool.noConfusion (trans_inj heq).2.1)
      | @receive m s' rest he _ =>
        have hm2 : m.2.1 < 2 := by
          by_contra hge
          rw [automaton_nil_of_ge (by simp [exchangeWitnessNetwork]; omega)] at he; cases he
        have hsends : sends (pre ++ [(false, m)]) = sends pre := by simp [sends]
        interval_cases hm : m.2.1
        · simp only [automaton, exchangeWitnessNetwork, List.getD_cons_zero, exchangeWitnessAut0,
            List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at he
          rcases he with ⟨_, _, heq⟩ | heq
          · exact False.elim (Bool.noConfusion (trans_inj heq).2.1)
          · obtain ⟨hsrc, _, _, hdst⟩ := trans_inj heq; subst hdst
            exact ⟨by simp [Function.update], by simpa [Function.update] using hs1,
              by simpa [hsends] using hmem, by simp [Function.update, hsends, hf0, hsrc],
              by simp [Function.update, hsends, hf1]⟩
        · simp only [automaton, exchangeWitnessNetwork, List.getD_cons_succ, List.getD_cons_zero,
            exchangeWitnessAut1, List.mem_cons, List.mem_map, List.mem_range] at he
          rcases he with heq | ⟨i, hi, heq⟩
          · exact False.elim (Bool.noConfusion (trans_inj heq).2.1)
          · obtain ⟨hsrc, _, _, hdst⟩ := trans_inj heq; subst hdst
            have hne : ca.state 1 ≠ 0 := by omega
            exact ⟨by simpa [Function.update] using hs0, by simp [Function.update]; omega,
              by simpa [hsends] using hmem, by simp [Function.update, hsends, hf0],
              by simp [Function.update, hsends, hf1, hne]⟩
  have hf0 := hfin 0 (by simp [exchangeWitnessNetwork]); have hf1 := hfin 1 (by simp [exchangeWitnessNetwork])
  simp only [automaton, exchangeWitnessNetwork, List.getD_cons_zero, List.getD_cons_succ,
    exchangeWitnessAut0, exchangeWitnessAut1, List.mem_singleton] at hf0 hf1
  rcases hinv with ⟨_, _, hmem, hfilt0, hfilt1⟩; rw [hf0, min_eq_right (Nat.le_succ k)] at hfilt0
  simp only [hf1, Nat.succ_ne_zero, ↓reduceIte] at hfilt1
  have hcomp : (sends e).filter (fun m => !decide (m.1 = 1)) = (sends e).filter (fun m => decide (m.1 = 0)) :=
    List.filter_congr fun m hm => by rcases hmem m hm with h | h <;> simp [h]
  rw [← hcomp] at hfilt0
  obtain ⟨j, hj, hw_eq⟩ := list_interleave_single (fun m : Message => decide (m.1 = 1)) (1, 0, 99) hfilt1 hfilt0
  have hj_le : j ≤ k := by simpa using hj
  refine ⟨j, hj_le, ?_⟩
  have hsplit : (List.range k).map (fun i => (0, 1, i)) =
      ((List.range j).map fun i => (0, 1, i)) ++ ((List.range (k - j)).map fun i => (0, 1, j + i)) := by
    rw [show ((List.range (k - j)).map fun i => (0, 1, j + i)) =
        ((List.range (k - j)).map (j + ·)).map (fun i => (0, 1, i)) by simp [List.map_map, Function.comp_def],
      ← List.map_append]; congr 1; rw [← List.range_add, Nat.add_sub_of_le hj_le]
  rw [hw_eq, hsplit, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
    List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp), List.nil_append]
private theorem exchangeWitness_realize_j (k j : ℕ) (hj : j ≤ k) :
    ((List.range j).map fun i => (0, 1, i)) ++ [(1, 0, 99)] ++
      ((List.range (k - j)).map fun i => (0, 1, j + i)) ∈ kExchangeTraces (k + 1) (exchangeWitnessNetwork k) := by
  let L0 := (List.range k).map fun i => (0, 1, i)
  let es := ((List.range j).map fun i => (true, (0, 1, i))) ++ [(true, (1, 0, 99))] ++
    ((List.range (k - j)).map fun i => (true, (0, 1, j + i)))
  let er := (false, (1, 0, 99)) :: (List.range k).map fun i => (false, (0, 1, i))
  have hinit_eq : mailboxInit (exchangeWitnessNetwork k) = ewCfg 0 0 [] [] := by
    refine MailboxConfig.ext (funext fun p => ?_) (funext fun q => ?_)
    · by_cases hp0 : p = 0
      · subst hp0; rfl
      · by_cases hp1 : p = 1
        · subst hp1; rfl
        · have h0 := automaton_init_of_ge (N := exchangeWitnessNetwork k) (p := p)
            (by simp [exchangeWitnessNetwork]; omega)
          simp [mailboxInit, ewCfg, h0]
    · simp [mailboxInit, ewCfg]
  have hr1 := ewRunSend0 k 0 [] 0 j (by omega) []; simp only [Nat.zero_add, List.nil_append] at hr1
  have hstep1 : MailboxStep (exchangeWitnessNetwork k)
      (ewCfg j 0 [] ((List.range j).map fun i => (0, 1, i))) (true, (1, 0, 99))
      (ewCfg j 1 [(1, 0, 99)] ((List.range j).map fun i => (0, 1, i))) := by
    have he : (0, (true, (1, 0, 99)), 1) ∈ (automaton (exchangeWitnessNetwork k) 1).2.1 := by
      simp [automaton, exchangeWitnessNetwork, exchangeWitnessAut1]
    convert MailboxStep.send (ewCfg j 0 [] ((List.range j).map fun i => (0, 1, i)))
      (1, 0, 99) 1 (by simpa [ewCfg] using he) using 2
    · funext p; by_cases hp1 : p = 1 <;> by_cases hp0 : p = 0 <;>
        simp [ewCfg, Function.update, hp0, hp1]
    · funext q; by_cases hq0 : q = 0 <;> simp [ewCfg, Function.update, hq0]
  have hr2 := ewRunSend0 k 1 [(1, 0, 99)] j (k - j) (by omega) ((List.range j).map fun i => (0, 1, i))
  have hL0_split : ((List.range j).map fun i => (0, 1, i)) ++
      ((List.range (k - j)).map fun i => (0, 1, j + i)) = L0 := by
    dsimp only [L0]
    rw [show ((List.range (k - j)).map fun i => (0, 1, j + i)) =
        ((List.range (k - j)).map (j + ·)).map (fun i => (0, 1, i)) by simp [List.map_map, Function.comp_def],
      ← List.map_append]; congr 1; rw [← List.range_add, Nat.add_sub_of_le hj]
  have hrun_s : MailboxRun (exchangeWitnessNetwork k) (mailboxInit (exchangeWitnessNetwork k)) es
      (ewCfg k 1 [(1, 0, 99)] L0) := by
    rw [hinit_eq]
    simpa [es, List.append_assoc, Nat.add_sub_of_le hj, hL0_split] using
      mailboxRun_trans hr1 (MailboxRun.cons hstep1 hr2)
  have hstep_r0 : MailboxStep (exchangeWitnessNetwork k) (ewCfg k 1 [(1, 0, 99)] L0)
      (false, (1, 0, 99)) (ewCfg (k + 1) 1 [] L0) := by
    have he : (k, (false, (1, 0, 99)), k + 1) ∈ (automaton (exchangeWitnessNetwork k) 0).2.1 := by
      simp [automaton, exchangeWitnessNetwork, exchangeWitnessAut0]
    convert MailboxStep.receive (ewCfg k 1 [(1, 0, 99)] L0) (1, 0, 99) (k + 1) []
      (by simpa [ewCfg] using he) (by simp [ewCfg]) using 2
    · funext p; by_cases hp0 : p = 0 <;> simp [ewCfg, Function.update, hp0]
    · funext q; by_cases hq0 : q = 0 <;> simp [ewCfg, Function.update, hq0]
  have hrun_r1 := ewRunRecv0 k (k + 1) [] 0 k (by omega) []; simp only [Nat.zero_add, List.append_nil] at hrun_r1
  have hround : ExchangeRoundStep (k + 1) (exchangeWitnessNetwork k)
      (mailboxInit (exchangeWitnessNetwork k)) (es ++ er) (ewCfg (k + 1) (k + 1) [] []) :=
    ExchangeRoundStep.mk (fun _ => rfl) (by simp [es]; omega) (by simp [es]; omega)
      (fun a ha => by
        simp only [es, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at ha
        rcases ha with (⟨_, _, rfl⟩ | rfl) | ⟨_, _, rfl⟩ <;> rfl)
      (fun a ha => by
        simp only [er, List.mem_cons, List.mem_map, List.mem_range] at ha
        rcases ha with rfl | ⟨_, _, rfl⟩ <;> rfl)
      hrun_s (MailboxRun.cons hstep_r0 hrun_r1) (fun q => by simp [ewCfg])
  refine ⟨(es ++ er) ++ [], ewCfg (k + 1) (k + 1) [] [], KExchangeRun.cons hround (KExchangeRun.nil _), ?_, ?_⟩
  · intro p hp; dsimp only [exchangeWitnessNetwork, List.length_cons, List.length_nil] at hp
    interval_cases p <;> simp [automaton, exchangeWitnessNetwork, exchangeWitnessAut0, exchangeWitnessAut1, ewCfg]
  · simp [es, er, sends, List.filterMap_map]

/-- **`Finkel & Lozes (2023)` Strict `k`-Synchronous Hierarchy & `1`-Synchronizable Refutation
(*LMCS* 19(4):33, `doi:10.46298/lmcs-19(4:33)2023`):**
1. For every `WellFormed` network `N`, `kExchangeTraces 1 N = syncTraces N`.
2. For every `k ≥ 1`, `exchangeWitnessNetwork k` is `WellFormed`, `(k + 1)`-synchronizable, and
   not `k`-synchronizable (`kExchangeTraces k = ∅ ⊊ kExchangeTraces (k + 1) = mailboxTraces`),
   with `fl23_one_sync_incomplete_witness` refuting `1`-synchronizable completeness at `k = 1`.
-/
theorem fl23_ksync_strict_hierarchy :
    (∀ N, WellFormed N → kExchangeTraces 1 N = syncTraces N) ∧
    (∀ k ≥ 1, WellFormed (exchangeWitnessNetwork k) ∧ ¬ KSynchronizable k (exchangeWitnessNetwork k) ∧
      KSynchronizable (k + 1) (exchangeWitnessNetwork k) ∧
      kExchangeTraces k (exchangeWitnessNetwork k) = ∅ ∧
      (mailboxTraces (exchangeWitnessNetwork k)).Nonempty) := by
  refine ⟨kExchangeTraces_one_eq_syncTraces, fun k hk => ?_⟩
  have hwf := wellFormed_exchangeWitnessNetwork k; have hemp := exchangeWitness_k_empty k hk
  have hne : (mailboxTraces (exchangeWitnessNetwork k)).Nonempty :=
    ⟨_, kExchangeTraces_subset_mailboxTraces (k + 1) _ (exchangeWitness_realize_j k 0 (Nat.zero_le k))⟩
  have hnks : ¬ KSynchronizable k (exchangeWitnessNetwork k) := by
    intro hks; rw [KSynchronizable, hemp] at hks
    rcases hne with ⟨w, hw⟩; rw [← hks] at hw; cases hw
  have hks_succ : KSynchronizable (k + 1) (exchangeWitnessNetwork k) := by
    apply Set.Subset.antisymm (kExchangeTraces_subset_mailboxTraces (k + 1) _)
    intro w hw; obtain ⟨j, hj, rfl⟩ := exchangeWitness_trace_shape k hw; exact exchangeWitness_realize_j k j hj
  exact ⟨hwf, hnks, hks_succ, hemp, hne⟩

/-- Explicit `k = 1` specialization refuting `1`-synchronizable completeness against `2`-exchange
traces (`Finkel & Lozes 2023`). -/
theorem fl23_one_sync_incomplete_witness :
    WellFormed (exchangeWitnessNetwork 1) ∧
    ¬ Synchronizable (exchangeWitnessNetwork 1) ∧
    KSynchronizable 2 (exchangeWitnessNetwork 1) ∧
    syncTraces (exchangeWitnessNetwork 1) = ∅ ∧
    (mailboxTraces (exchangeWitnessNetwork 1)).Nonempty := by
  have h := fl23_ksync_strict_hierarchy
  have h1 := h.1 (exchangeWitnessNetwork 1) (wellFormed_exchangeWitnessNetwork 1)
  rcases h.2 1 le_rfl with ⟨hwf, hnks, hks2, hemp, hne⟩; refine ⟨hwf, fun hsync => hnks ?_, hks2, h1 ▸ hemp, hne⟩
  rwa [KSynchronizable, h1, eq_comm]
private def shiftTrans (d : ℕ) (t : Transition) : Transition := (t.1 + d, t.2.1, t.2.2 + d)
private def aut0K (k : ℕ) (M : Minsky2CM) : Automaton :=
  (0, ((List.range k).map fun i => (i, (true, msg01 4), i + 1)) ++
      [(k, (false, msg10 99), k + 1)] ++ ((minskyAut0 M).2.1.map (shiftTrans (k + 1))), [k + 3])
private def aut1K (k : ℕ) : Automaton :=
  (0, (0, (true, msg10 99), 1) :: ((List.range k).map fun i => (i + 1, (false, msg01 4), i + 2)) ++
      (relayEdges.map (shiftTrans (k + 1))), [k + 1])
private def encodeMinskyNetworkK (k : ℕ) (M : Minsky2CM) : Network := [aut0K k M, aut1K k]
private theorem wellFormed_encodeMinskyNetworkK (k : ℕ) (M : Minsky2CM) : WellFormed (encodeMinskyNetworkK k M) := by
  intro p hp s b m s' hmem; dsimp only [encodeMinskyNetworkK, List.length_cons, List.length_nil] at hp
  interval_cases p
  · simp only [automaton, encodeMinskyNetworkK, List.getD_cons_zero, aut0K,
      List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hmem
    rcases hmem with (⟨i, _, h⟩ | h) | ⟨⟨es, ⟨eb, em⟩, et⟩, he, h⟩
    · obtain ⟨_, rfl, rfl, _⟩ := trans_inj h; simp [encodeMinskyNetworkK, msg01]
    · obtain ⟨_, rfl, rfl, _⟩ := trans_inj h; simp [encodeMinskyNetworkK, msg10]
    · obtain ⟨_, rfl, rfl, _⟩ := trans_inj h
      exact wellFormed_encodeMinskyNetwork M 0 (by simp [encodeMinskyNetwork]) es eb em et he
  · simp only [automaton, encodeMinskyNetworkK, List.getD_cons_succ, List.getD_cons_zero, aut1K,
      List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hmem
    rcases hmem with (h | ⟨i, _, h⟩) | ⟨⟨es, ⟨eb, em⟩, et⟩, he, h⟩
    · obtain ⟨_, rfl, rfl, _⟩ := trans_inj h; simp [encodeMinskyNetworkK, msg10]
    · obtain ⟨_, rfl, rfl, _⟩ := trans_inj h; simp [encodeMinskyNetworkK, msg01]
    · obtain ⟨_, rfl, rfl, _⟩ := trans_inj h
      exact wellFormed_encodeMinskyNetwork M 1 (by simp [encodeMinskyNetwork]) es eb em et he
private theorem primrec_encodeMinskyNetworkK (k : ℕ) : Primrec (encodeMinskyNetworkK k) := by
  have hshift : Primrec (shiftTrans (k + 1)) :=
    (Primrec.nat_add.comp Primrec.fst (Primrec.const (k + 1))).pair
      ((Primrec.fst.comp Primrec.snd).pair
        (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const (k + 1))))
  have he : Primrec (fun M : Minsky2CM => (minskyAut0 M).2.1.map (shiftTrans (k + 1))) :=
    Primrec.list_map ((Primrec.fst.comp Primrec.snd).comp primrec_minskyAut0) (hshift.comp Primrec.snd).to₂
  have haut0 : Primrec (aut0K k) := (Primrec.const 0).pair
    ((Primrec.list_append.comp (Primrec.const (((List.range k).map fun i => (i, (true, msg01 4), i + 1)) ++
      [(k, (false, msg10 99), k + 1)])) he).pair (Primrec.const [k + 3]))
  exact Primrec.list_cons.comp haut0 (Primrec.const [aut1K k])
private theorem kExchangeTraces_encodeMinskyNetworkK_empty (k : ℕ) (hk : 1 ≤ k) (M : Minsky2CM) :
    kExchangeTraces k (encodeMinskyNetworkK k M) = ∅ := by
  refine prefixK_exchange_empty hk rfl rfl rfl (by simp [automaton, encodeMinskyNetworkK, aut0K]) ?_ ?_ ?_ ?_
  · intro s m s' hs hmem
    simp only [automaton, encodeMinskyNetworkK, List.getD_cons_zero, aut0K,
      List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hmem
    rcases hmem with (⟨i, hi, h⟩ | h) | ⟨⟨ts, ta, tt⟩, _, h⟩
    · obtain ⟨h1, _, h3, h4⟩ := trans_inj h; subst h1 h3 h4; exact ⟨hi, rfl, rfl⟩
    · exact False.elim (Bool.noConfusion (trans_inj h).2.1)
    · have h1 := (trans_inj h).1; dsimp [shiftTrans] at h1; omega
  · intro s m s' hs hmem
    simp only [automaton, encodeMinskyNetworkK, List.getD_cons_succ, List.getD_cons_zero, aut1K,
      List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hmem
    rcases hmem with (h | ⟨_, _, h⟩) | ⟨⟨ts, ta, tt⟩, _, h⟩
    · obtain ⟨h1, _, h3, h4⟩ := trans_inj h; subst h1 h3 h4; exact ⟨rfl, rfl, rfl⟩
    · exact False.elim (Bool.noConfusion (trans_inj h).2.1)
    · have h1 := (trans_inj h).1; dsimp [shiftTrans] at h1; omega
  · intro s m s' hmem
    simp only [automaton, encodeMinskyNetworkK, List.getD_cons_zero, aut0K,
      List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hmem
    rcases hmem with (⟨_, _, h⟩ | h) | ⟨⟨ts, ta, tt⟩, _, h⟩
    · exact False.elim (Bool.noConfusion (trans_inj h).2.1)
    · have h1 := (trans_inj h).1; omega
    · have h1 := (trans_inj h).1; dsimp [shiftTrans] at h1; omega
  · intro s m s' hmem
    simp only [automaton, encodeMinskyNetworkK, List.getD_cons_succ, List.getD_cons_zero, aut1K,
      List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hmem
    rcases hmem with (h | ⟨_, _, h⟩) | ⟨⟨ts, ta, tt⟩, _, h⟩
    · exact False.elim (Bool.noConfusion (trans_inj h).2.1)
    · have h1 := (trans_inj h).1; omega
    · have h1 := (trans_inj h).1; dsimp [shiftTrans] at h1; omega
private def shiftCfg (d : ℕ) (c : MailboxConfig) : MailboxConfig :=
  ⟨fun p => if p < 2 then c.state p + d else c.state p, c.buffer⟩
private theorem encodeK_prefix_send0 (k : ℕ) (M : Minsky2CM) (b0 : List Message) :
    ∀ a len, a + len ≤ k → ∀ b1,
      MailboxRun (encodeMinskyNetworkK k M) (ewCfg a 0 b0 b1) (List.replicate len (true, msg01 4))
        (ewCfg (a + len) 0 b0 (b1 ++ List.replicate len (msg01 4)))
  | a, 0, _, b1 => by simpa [ewCfg] using MailboxRun.nil _
  | a, len + 1, hle, b1 => by
    have he : (a, (true, msg01 4), a + 1) ∈ (automaton (encodeMinskyNetworkK k M) 0).2.1 := by
      simp only [automaton, encodeMinskyNetworkK, List.getD_cons_zero, aut0K,
        List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl ⟨a, by omega, rfl⟩)
    have hstep : MailboxStep (encodeMinskyNetworkK k M) (ewCfg a 0 b0 b1) (true, msg01 4)
        (ewCfg (a + 1) 0 b0 (b1 ++ [msg01 4])) := by
      convert MailboxStep.send (N := encodeMinskyNetworkK k M) (ewCfg a 0 b0 b1) (msg01 4)
        (a + 1) (by simpa [ewCfg, msg01] using he) using 2
      · funext p; by_cases hp : p = 0
        · subst hp; simp [ewCfg, Function.update, msg01]
        · simp [ewCfg, Function.update, hp, msg01]
      · funext q; by_cases hq1 : q = 1
        · subst hq1; simp [ewCfg, Function.update, msg01]
        · simp [ewCfg, Function.update, hq1, msg01]
    simpa [List.replicate_succ, Nat.add_assoc, Nat.add_comm 1, List.append_assoc] using
      MailboxRun.cons hstep (encodeK_prefix_send0 k M b0 (a + 1) len (by omega) (b1 ++ [msg01 4]))
private theorem encodeK_prefix_recv1 (k : ℕ) (M : Minsky2CM) (b0 : List Message) :
    ∀ a len, a + len ≤ k → ∀ suf,
      MailboxRun (encodeMinskyNetworkK k M) (ewCfg (k + 1) (a + 1) b0 (List.replicate len (msg01 4) ++ suf))
        (List.replicate len (false, msg01 4))
        (ewCfg (k + 1) (a + len + 1) b0 suf)
  | a, 0, _, suf => by simpa [ewCfg] using MailboxRun.nil _
  | a, len + 1, hle, suf => by
    let tail := List.replicate len (msg01 4) ++ suf
    have he : (a + 1, (false, msg01 4), a + 2) ∈ (automaton (encodeMinskyNetworkK k M) 1).2.1 := by
      simp only [automaton, encodeMinskyNetworkK, List.getD_cons_succ, List.getD_cons_zero, aut1K,
        List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inr ⟨a, by omega, rfl⟩)
    have hstep : MailboxStep (encodeMinskyNetworkK k M) (ewCfg (k + 1) (a + 1) b0 (msg01 4 :: tail)) (false, msg01 4)
        (ewCfg (k + 1) (a + 2) b0 tail) := by
      convert MailboxStep.receive (N := encodeMinskyNetworkK k M)
        (ewCfg (k + 1) (a + 1) b0 (msg01 4 :: tail)) (msg01 4) (a + 2) tail
        (by simpa [ewCfg, msg01] using he) (by simp [ewCfg, msg01]) using 2
      · funext p; by_cases hp1 : p = 1
        · subst hp1; simp [ewCfg, Function.update, msg01]
        · by_cases hp0 : p = 0 <;> simp [ewCfg, Function.update, hp0, hp1, msg01]
      · funext q; by_cases hq1 : q = 1
        · subst hq1; simp [ewCfg, Function.update, msg01]
        · simp [ewCfg, Function.update, hq1, msg01]
    simpa [tail, List.replicate_succ, Nat.add_assoc, Nat.add_comm 1, Nat.add_left_comm] using
      MailboxRun.cons hstep (encodeK_prefix_recv1 k M b0 (a + 1) len (by omega) suf)
private theorem encodeK_shift_run {k : ℕ} {M : Minsky2CM} {c₁ c₂ : MailboxConfig} {e : List Action}
    (hrun : MailboxRun (encodeMinskyNetwork M) c₁ e c₂) :
    MailboxRun (encodeMinskyNetworkK k M) (shiftCfg (k + 1) c₁) e (shiftCfg (k + 1) c₂) := by
  induction hrun with
  | nil => exact MailboxRun.nil _
  | @cons ca cb cc act rest hs _ ih =>
    have hstep' : MailboxStep (encodeMinskyNetworkK k M) (shiftCfg (k + 1) ca) act (shiftCfg (k + 1) cb) := by
      cases hs with
      | @send m s' he =>
        have hm1 : m.1 < 2 := by
          by_contra hge
          rw [automaton_nil_of_ge (by simp [encodeMinskyNetwork]; omega)] at he; cases he
        have heK : (ca.state m.1 + (k + 1), (true, m), s' + (k + 1)) ∈
            (automaton (encodeMinskyNetworkK k M) m.1).2.1 := by
          interval_cases hm : m.1
          · simp only [automaton, encodeMinskyNetworkK, List.getD_cons_zero, aut0K, List.mem_append, List.mem_map]
            exact Or.inr ⟨_, by simpa [automaton, encodeMinskyNetwork] using he, rfl⟩
          · simp only [automaton, encodeMinskyNetworkK, List.getD_cons_succ, List.getD_cons_zero,
              aut1K, List.mem_cons, List.mem_append, List.mem_map]
            exact Or.inr ⟨_, by simpa [automaton, encodeMinskyNetwork, minskyAut1] using he, rfl⟩
        have hm1' : m.1 ≤ 1 := by omega
        convert MailboxStep.send (N := encodeMinskyNetworkK k M) (shiftCfg (k + 1) ca) m
          (s' + (k + 1)) (by simpa [shiftCfg, hm1'] using heK) using 2
        · funext p; by_cases hp : p = m.1
          · subst hp; simp [shiftCfg, Function.update, hm1']
          · by_cases hp2 : p ≤ 1 <;> simp [shiftCfg, Function.update, hp, hp2]
        · rfl
      | @receive m s' rest he hb =>
        have hm2 : m.2.1 < 2 := by
          by_contra hge
          rw [automaton_nil_of_ge (by simp [encodeMinskyNetwork]; omega)] at he; cases he
        have heK : (ca.state m.2.1 + (k + 1), (false, m), s' + (k + 1)) ∈
            (automaton (encodeMinskyNetworkK k M) m.2.1).2.1 := by
          interval_cases hm : m.2.1
          · simp only [automaton, encodeMinskyNetworkK, List.getD_cons_zero, aut0K, List.mem_append, List.mem_map]
            exact Or.inr ⟨_, by simpa [automaton, encodeMinskyNetwork] using he, rfl⟩
          · simp only [automaton, encodeMinskyNetworkK, List.getD_cons_succ, List.getD_cons_zero,
              aut1K, List.mem_cons, List.mem_append, List.mem_map]
            exact Or.inr ⟨_, by simpa [automaton, encodeMinskyNetwork, minskyAut1] using he, rfl⟩
        have hm2' : m.2.1 ≤ 1 := by omega
        convert MailboxStep.receive (N := encodeMinskyNetworkK k M) (shiftCfg (k + 1) ca) m
          (s' + (k + 1)) rest (by simpa [shiftCfg, hm2'] using heK) hb using 2
        · funext p; by_cases hp : p = m.2.1
          · subst hp; simp [shiftCfg, Function.update, hm2']
          · by_cases hp2 : p ≤ 1 <;> simp [shiftCfg, Function.update, hp, hp2]
        · rfl
    exact MailboxRun.cons hstep' ih
private theorem validMinskyState_congr {M : Minsky2CM} {c₁ c₂ : MailboxConfig}
    (hs0 : c₁.state 0 = c₂.state 0) (hs1 : c₁.state 1 = c₂.state 1)
    (hb0 : c₁.buffer 0 = c₂.buffer 0) (hb1 : c₁.buffer 1 = c₂.buffer 1)
    (hv : ValidMinskyState M c₁) : ValidMinskyState M c₂ := by
  have hq : queueOf c₁ = queueOf c₂ := by simp [queueOf, hs1, hb0, hb1]
  rcases hv with ⟨⟨h1, h2, h3⟩, cfg, hreach, hphase⟩; refine ⟨⟨hs1 ▸ h1, hb0 ▸ h2, hb1 ▸ h3⟩, cfg, hreach, ?_⟩
  rw [← hs0, ← hq]; exact hphase
private def ValidKState (M : Minsky2CM) (k : ℕ) (c : MailboxConfig) : Prop :=
  (c.state 0 ≤ k ∧ c.state 1 = 0 ∧ c.buffer 0 = [] ∧ c.buffer 1 = List.replicate (c.state 0) (msg01 4)) ∨
  (c.state 0 ≤ k ∧ 1 ≤ c.state 1 ∧ c.state 1 ≤ k + 1 ∧ c.buffer 0 = [msg10 99] ∧ c.state 1 - 1 ≤ c.state 0 ∧
    c.buffer 1 = List.replicate (c.state 0 - (c.state 1 - 1)) (msg01 4)) ∨
  (k + 1 ≤ c.state 0 ∧ 1 ≤ c.state 1 ∧ c.state 1 ≤ k ∧ c.buffer 0 = [] ∧ ∃ suf,
    c.buffer 1 = List.replicate (k - (c.state 1 - 1)) (msg01 4) ++ suf ∧
    ValidMinskyState M ⟨fun p => if p = 0 then c.state 0 - (k + 1) else 0, fun p => if p = 0 then [] else suf⟩) ∨
  (k + 1 ≤ c.state 0 ∧ k + 1 ≤ c.state 1 ∧ ValidMinskyState M ⟨fun p => c.state p - (k + 1), c.buffer⟩)
private theorem validKState_step {k : ℕ} (hk : 1 ≤ k) (M : Minsky2CM) {ca cb : MailboxConfig}
    {act : Action} (hv : ValidKState M k ca) (hs : MailboxStep (encodeMinskyNetworkK k M) ca act cb) :
    ValidKState M k cb := by
  have aut0_ge : ∀ {s : ℕ} {a : Action} {s' : ℕ}, k + 1 ≤ s → (s, a, s') ∈ (aut0K k M).2.1 →
      (s - (k + 1), a, s' - (k + 1)) ∈ (minskyAut0 M).2.1 ∧ k + 1 ≤ s' := by
    intro s a s' hle hmem; simp only [aut0K, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hmem
    rcases hmem with (⟨_, _, h⟩ | h) | ⟨⟨ts, ta, tt⟩, ht, h⟩
    · have := (trans_inj h).1; omega
    · have := (trans_inj h).1; omega
    · obtain ⟨h1, h2, h3, h4⟩ := trans_inj h; dsimp [shiftTrans] at h1 h2 h3 h4
      exact ⟨by rw [show a = ta from Prod.ext h2.symm h3.symm, (by omega : s - (k + 1) = ts),
        (by omega : s' - (k + 1) = tt)]; exact ht, by omega⟩
  have aut1_ge : ∀ {s : ℕ} {a : Action} {s' : ℕ}, k + 1 ≤ s → (s, a, s') ∈ (aut1K k).2.1 →
      (s - (k + 1), a, s' - (k + 1)) ∈ relayEdges ∧ k + 1 ≤ s' := by
    intro s a s' hle hmem; simp only [aut1K, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hmem
    rcases hmem with (h | ⟨_, _, h⟩) | ⟨⟨ts, ta, tt⟩, ht, h⟩
    · have := (trans_inj h).1; omega
    · have := (trans_inj h).1; omega
    · obtain ⟨h1, h2, h3, h4⟩ := trans_inj h; dsimp [shiftTrans] at h1 h2 h3 h4
      exact ⟨by rw [show a = ta from Prod.ext h2.symm h3.symm, (by omega : s - (k + 1) = ts),
        (by omega : s' - (k + 1) = tt)]; exact ht, by omega⟩
  have aut0_le : ∀ {s : ℕ} {b : Bool} {m : Message} {s' : ℕ}, s ≤ k → (s, (b, m), s') ∈ (aut0K k M).2.1 →
      (s < k ∧ b = true ∧ m = msg01 4 ∧ s' = s + 1) ∨ (s = k ∧ b = false ∧ m = msg10 99 ∧ s' = k + 1) := by
    intro s b m s' hle hmem
    simp only [aut0K, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hmem
    rcases hmem with (⟨i, hi, h⟩ | h) | ⟨⟨ts, ta, tt⟩, _, h⟩
    · obtain ⟨h1, h2, h3, h4⟩ := trans_inj h; subst h1 h2 h3 h4; exact Or.inl ⟨hi, rfl, rfl, rfl⟩
    · obtain ⟨h1, h2, h3, h4⟩ := trans_inj h; subst h1 h2 h3 h4; exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
    · have := (trans_inj h).1; dsimp [shiftTrans] at this; omega
  have aut1_le : ∀ {s : ℕ} {b : Bool} {m : Message} {s' : ℕ}, s ≤ k → (s, (b, m), s') ∈ (aut1K k).2.1 →
      (s = 0 ∧ b = true ∧ m = msg10 99 ∧ s' = 1) ∨ (1 ≤ s ∧ b = false ∧ m = msg01 4 ∧ s' = s + 1) := by
    intro s b m s' hle hmem; simp only [aut1K, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at hmem
    rcases hmem with (h | ⟨i, hi, h⟩) | ⟨⟨ts, ta, tt⟩, _, h⟩
    · obtain ⟨h1, h2, h3, h4⟩ := trans_inj h; subst h1 h2 h3 h4; exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨h1, h2, h3, h4⟩ := trans_inj h; subst h1 h2 h3 h4; exact Or.inr ⟨by omega, rfl, rfl, rfl⟩
    · have := (trans_inj h).1; dsimp [shiftTrans] at this; omega
  have hinit_minsky : ValidMinskyState M (mailboxInit (encodeMinskyNetwork M)) :=
    ⟨⟨by simp [mailboxInit, automaton, encodeMinskyNetwork, minskyAut1],
      fun _ h => by simp [mailboxInit] at h, fun _ h => by simp [mailboxInit] at h⟩,
      mkCfg2 0 0 0, ⟨0, rfl⟩, Or.inl ⟨by simp [mailboxInit, automaton, encodeMinskyNetwork, minskyAut0],
        rfl, by simp [queueOf, mailboxInit, pending1Tokens, automaton, encodeMinskyNetwork, minskyAut1]⟩⟩
  cases hs with
  | @send m s' he =>
    have hm1 : m.1 < 2 := by
      by_contra hge
      rw [automaton_nil_of_ge (by simp [encodeMinskyNetworkK]; omega)] at he; cases he
    interval_cases hm : m.1
    · rcases hv with ⟨hs0, hs1, hb0, hb1⟩ | ⟨hs0, hs1_ge, hs1_le, hb0, hle01, hb1⟩ |
          ⟨hs0, hs1_ge, hs1_le, hb0, suf, hb1, hvm⟩ | ⟨hs0, hs1, hvm⟩
      · rcases aut0_le hs0 he with ⟨hlt, _, rfl, rfl⟩ | ⟨_, h, _⟩
        · exact Or.inl ⟨by simp [Function.update]; omega, by simp [Function.update, hs1],
            by simp [Function.update, hb0, msg01],
            by simp [Function.update, List.replicate_succ', hb1, msg01]⟩
        · cases h
      · rcases aut0_le hs0 he with ⟨hlt, _, rfl, rfl⟩ | ⟨_, h, _⟩
        · refine Or.inr (Or.inl ⟨by simp [Function.update]; omega,
            by simpa [Function.update] using hs1_ge, by simpa [Function.update] using hs1_le,
            by simp [Function.update, hb0, msg01], by simp [Function.update]; omega, ?_⟩)
          have hsub : ca.state 0 + 1 - (ca.state 1 - 1) = (ca.state 0 - (ca.state 1 - 1)) + 1 := by omega
          simp [Function.update, msg01, hsub, List.replicate_succ', hb1]
        · cases h
      · obtain ⟨he_m, hs'_ge⟩ := aut0_ge hs0 he
        have ⟨hne, _, hm2, _, _⟩ := wellFormed_encodeMinskyNetwork M 0 (by simp [encodeMinskyNetwork])
          (ca.state 0 - (k + 1)) true m (s' - (k + 1)) he_m
        have hm2_eq : m.2.1 = 1 := by simp [encodeMinskyNetwork] at hm2; omega
        let cm₀ : MailboxConfig :=
          ⟨fun p => if p = 0 then ca.state 0 - (k + 1) else 0, fun p => if p = 0 then [] else suf⟩
        have hstep_m := MailboxStep.send (N := encodeMinskyNetwork M) cm₀ m (s' - (k + 1))
          (by simpa [cm₀, hm, automaton, encodeMinskyNetwork] using he_m)
        refine Or.inr (Or.inr (Or.inl ⟨by simp [Function.update, hs'_ge],
          by simpa [Function.update] using hs1_ge, by simpa [Function.update] using hs1_le,
          by simp [Function.update, hb0, hm2_eq], suf ++ [m],
          by simp [Function.update, hm2_eq, hb1, List.append_assoc], ?_⟩))
        exact validMinskyState_congr (by simp [Function.update, hm])
          (by simp [cm₀, Function.update, hm]) (by simp [cm₀, Function.update, hm2_eq])
          (by simp [cm₀, Function.update, hm2_eq]) (validMinskyState_step M hvm hstep_m)
      · obtain ⟨he_m, hs'_ge⟩ := aut0_ge hs0 he
        have hstep_m := MailboxStep.send (N := encodeMinskyNetwork M)
          ⟨fun p => ca.state p - (k + 1), ca.buffer⟩ m (s' - (k + 1))
          (by simpa [hm, automaton, encodeMinskyNetwork] using he_m)
        let cm' : MailboxConfig :=
          ⟨Function.update (fun p => ca.state p - (k + 1)) m.1 (s' - (k + 1)),
           Function.update ca.buffer m.2.1 (ca.buffer m.2.1 ++ [m])⟩
        have hv' : ValidMinskyState M cm' := validMinskyState_step M hvm hstep_m
        exact Or.inr (Or.inr (Or.inr ⟨by simp [Function.update, hs'_ge],
          by simpa [Function.update] using hs1,
          validMinskyState_congr (c₁ := cm') (by simp [cm', Function.update, hm])
            (by simp [cm', Function.update, hm]) rfl rfl hv'⟩))
    · rcases hv with ⟨hs0, hs1, hb0, hb1⟩ | ⟨hs0, hs1_ge, hs1_le, hb0, hle01, hb1⟩ |
          ⟨hs0, hs1_ge, hs1_le, hb0, suf, hb1, hvm⟩ | ⟨hs0, hs1, hvm⟩
      · rcases aut1_le (by omega) he with ⟨_, _, rfl, rfl⟩ | ⟨_, h, _⟩
        · exact Or.inr (Or.inl ⟨by simpa [Function.update] using hs0, by simp [Function.update],
            by simp [Function.update], by simp [Function.update, hb0, msg10],
            by simp [Function.update], by simpa [Function.update, msg10] using hb1⟩)
        · cases h
      · by_cases hs1_top : ca.state 1 = k + 1
        · obtain ⟨he_m, _⟩ := aut1_ge (by omega) he
          rw [hs1_top, Nat.sub_self] at he_m; simp only [relayEdges, List.mem_cons, List.not_mem_nil, or_false] at he_m
          rcases he_m with h | h | h | h | h | h | h | h <;>
            first | exact False.elim (Bool.noConfusion (trans_inj h).2.1) | (have hsrc := (trans_inj h).1; omega)
        · rcases aut1_le (by omega) he with ⟨h0, _⟩ | ⟨_, h, _⟩
          · omega
          · cases h
      · rcases aut1_le hs1_le he with ⟨h0, _⟩ | ⟨_, h, _⟩
        · omega
        · cases h
      · obtain ⟨he_m, hs'_ge⟩ := aut1_ge hs1 he
        have hstep_m := MailboxStep.send (N := encodeMinskyNetwork M)
          ⟨fun p => ca.state p - (k + 1), ca.buffer⟩ m (s' - (k + 1))
          (by simpa [hm, automaton, encodeMinskyNetwork, minskyAut1] using he_m)
        let cm' : MailboxConfig :=
          ⟨Function.update (fun p => ca.state p - (k + 1)) m.1 (s' - (k + 1)),
           Function.update ca.buffer m.2.1 (ca.buffer m.2.1 ++ [m])⟩
        have hv' : ValidMinskyState M cm' := validMinskyState_step M hvm hstep_m
        exact Or.inr (Or.inr (Or.inr ⟨by simpa [Function.update] using hs0,
          by simp [Function.update, hs'_ge],
          validMinskyState_congr (c₁ := cm') (by simp [cm', Function.update, hm])
            (by simp [cm', Function.update, hm]) rfl rfl hv'⟩))
  | @receive m s' rest he hb =>
    have hm2 : m.2.1 < 2 := by
      by_contra hge
      rw [automaton_nil_of_ge (by simp [encodeMinskyNetworkK]; omega)] at he; cases he
    interval_cases hm : m.2.1
    · rcases hv with ⟨hs0, hs1, hb0, hb1⟩ | ⟨hs0, hs1_ge, hs1_le, hb0, hle01, hb1⟩ |
          ⟨hs0, hs1_ge, hs1_le, hb0, suf, hb1, hvm⟩ | ⟨hs0, hs1, hvm⟩
      · rw [hb0] at hb; cases hb
      · rw [hb0] at hb; rcases List.cons.inj hb with ⟨rfl, rfl⟩
        rcases aut0_le hs0 he with ⟨_, h, _⟩ | ⟨hsrc, _, _, rfl⟩
        · cases h
        · by_cases hs1_top : ca.state 1 = k + 1
          · have hb1_nil : ca.buffer 1 = [] := by rw [hb1, hs1_top, hsrc]; simp
            exact Or.inr (Or.inr (Or.inr ⟨by simp [Function.update], by simp [Function.update, hs1_top],
              validMinskyState_congr (by simp [mailboxInit, automaton, encodeMinskyNetwork, minskyAut0,
                Function.update]) (by simp [mailboxInit, automaton, encodeMinskyNetwork, minskyAut1,
                Function.update, hs1_top]) (by simp [mailboxInit, Function.update])
                (by simp [mailboxInit, Function.update, hb1_nil]) hinit_minsky⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨by simp [Function.update],
              by simpa [Function.update] using hs1_ge, by simp [Function.update]; omega,
              by simp [Function.update], [], by simp [Function.update, hb1, hsrc],
              validMinskyState_congr (c₁ := mailboxInit (encodeMinskyNetwork M))
                (by simp [mailboxInit, automaton, encodeMinskyNetwork, minskyAut0, Function.update])
                (by simp [mailboxInit, automaton, encodeMinskyNetwork, minskyAut1])
                (by simp [mailboxInit]) (by simp [mailboxInit]) hinit_minsky⟩))
      · rw [hb0] at hb; cases hb
      · obtain ⟨he_m, hs'_ge⟩ := aut0_ge hs0 he
        have hstep_m := MailboxStep.receive (N := encodeMinskyNetwork M)
          ⟨fun p => ca.state p - (k + 1), ca.buffer⟩ m (s' - (k + 1)) rest
          (by simpa [hm, automaton, encodeMinskyNetwork] using he_m) (by simpa [hm] using hb)
        exact Or.inr (Or.inr (Or.inr ⟨by simp [Function.update, hs'_ge],
          by simpa [Function.update] using hs1,
          validMinskyState_congr (by simp [Function.update, hm]) (by simp [Function.update, hm])
            (by simp [Function.update, hm]) (by simp [Function.update, hm])
            (validMinskyState_step M hvm hstep_m)⟩))
    · rcases hv with ⟨hs0, hs1, hb0, hb1⟩ | ⟨hs0, hs1_ge, hs1_le, hb0, hle01, hb1⟩ |
          ⟨hs0, hs1_ge, hs1_le, hb0, suf, hb1, hvm⟩ | ⟨hs0, hs1, hvm⟩
      · rcases aut1_le (by omega) he with ⟨_, h, _⟩ | ⟨hge, _⟩
        · cases h
        · omega
      · by_cases hs1_top : ca.state 1 = k + 1
        · rw [hb1, hs1_top, (by omega : ca.state 0 - (k + 1 - 1) = 0)] at hb; cases hb
        · rcases aut1_le (by omega) he with ⟨_, h, _⟩ | ⟨_, _, rfl, rfl⟩
          · cases h
          · rw [hb1] at hb
            have hne : ca.state 0 - (ca.state 1 - 1) ≠ 0 := by intro hz; rw [hz] at hb; cases hb
            obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hne; rw [hd, List.replicate_succ, List.cons.injEq] at hb
            refine Or.inr (Or.inl ⟨by simpa [Function.update] using hs0, by simp [Function.update],
              by simp [Function.update]; omega, by simpa [Function.update, msg01] using hb0,
              by simp [Function.update]; omega, ?_⟩)
            have hd' : ca.state 0 - ca.state 1 = d := by omega
            simp [Function.update, msg01, ← hb.2, hd']
      · rcases aut1_le hs1_le he with ⟨_, h, _⟩ | ⟨_, _, rfl, rfl⟩
        · cases h
        · have hpos : k - (ca.state 1 - 1) = (k - ca.state 1) + 1 := by omega
          rw [hb1, hpos, List.replicate_succ, List.cons_append, List.cons.injEq] at hb
          by_cases hs1_k : ca.state 1 = k
          · have hrest_eq : rest = suf := by rw [← hb.2, hs1_k]; simp
            exact Or.inr (Or.inr (Or.inr ⟨by simpa [Function.update] using hs0,
              by simp [Function.update]; omega,
              validMinskyState_congr (by simp [Function.update])
                (by simp [Function.update, hs1_k]) (by simp [Function.update, hb0])
                (by simp [Function.update, hrest_eq]) hvm⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨by simpa [Function.update] using hs0,
              by simp [Function.update], by simp [Function.update]; omega,
              by simpa [Function.update] using hb0, suf,
              by simp [Function.update, ← hb.2],
              validMinskyState_congr (by simp [Function.update]) rfl rfl rfl hvm⟩))
      · obtain ⟨he_m, hs'_ge⟩ := aut1_ge hs1 he
        have hstep_m := MailboxStep.receive (N := encodeMinskyNetwork M)
          ⟨fun p => ca.state p - (k + 1), ca.buffer⟩ m (s' - (k + 1)) rest
          (by simpa [hm, automaton, encodeMinskyNetwork, minskyAut1] using he_m) (by simpa [hm] using hb)
        exact Or.inr (Or.inr (Or.inr ⟨by simpa [Function.update] using hs0,
          by simp [Function.update, hs'_ge],
          validMinskyState_congr (by simp [Function.update, hm]) (by simp [Function.update, hm])
            (by simp [Function.update, hm]) (by simp [Function.update, hm])
            (validMinskyState_step M hvm hstep_m)⟩))

/-- **`Finkel & Lozes (2023)` Undecidability of `KSynchronizable k` for Every `k ≥ 1`:**
for every `k ≥ 1`, `k`-synchronizability of well-formed CFSM networks is undecidable
(`¬ ComputablePred`, hence `¬ TM2Decidable`). -/
theorem fl23_ksync_undecidable (k : ℕ) (hk : 1 ≤ k) :
    (¬ ComputablePred fun N : Network => WellFormed N ∧ KSynchronizable k N) ∧
    (¬ TM2Decidable fun N : Network => WellFormed N ∧ KSynchronizable k N) := by
  have hiff : ∀ M : Minsky2CM, KSynchronizable k (encodeMinskyNetworkK k M) ↔ ¬ MinskyHaltsFrom M (mkCfg2 0 0 0) := by
    intro M
    rw [KSynchronizable, kExchangeTraces_encodeMinskyNetworkK_empty k hk M, eq_comm, ← Set.not_nonempty_iff_eq_empty]
    refine not_congr ⟨?_, fun hh => ?_⟩
    · rintro ⟨w, e, c, hrun, hfin, _⟩
      have hinit : ValidKState M k (mailboxInit (encodeMinskyNetworkK k M)) := Or.inl ⟨Nat.zero_le k, rfl, rfl, rfl⟩
      have hpres : ∀ {c₁ c₂ : MailboxConfig} {e' : List Action}, MailboxRun (encodeMinskyNetworkK k M) c₁ e' c₂ →
          ValidKState M k c₁ → ValidKState M k c₂ := by
        intro c₁ c₂ e' hr h0; induction hr with
        | nil => exact h0
        | cons hs _ ih => exact ih (validKState_step hk M h0 hs)
      have hf0 := hfin 0 (by simp [encodeMinskyNetworkK])
      simp only [automaton, encodeMinskyNetworkK, List.getD_cons_zero, aut0K, List.mem_singleton] at hf0
      have hv := hpres hrun hinit
      have hvm : ∃ cm : MailboxConfig, cm.state 0 = 2 ∧ ValidMinskyState M cm := by
        rcases hv with ⟨hs0, _⟩ | ⟨hs0, _⟩ | ⟨_, _, _, _, suf, _, hvm⟩ | ⟨_, _, hvm⟩
        · omega
        · omega
        · exact ⟨_, by simp [hf0], hvm⟩
        · exact ⟨_, by simp [hf0], hvm⟩
      rcases hvm with ⟨cm, hcm0, _, cfg, ⟨t, hrun_cfg⟩, hphase⟩
      rcases hphase with ⟨hst0, _⟩ | ⟨hst0, _⟩ | ⟨_, hhalt, _⟩ | ⟨_, _, _, _, _, hst0, _⟩
      · omega
      · omega
      · exact ⟨t, cfg, hrun_cfg, (isHaltingPC_iff M cfg).mp hhalt⟩
      · omega
    · obtain ⟨w, e, c, hrun, hfin, rfl⟩ := (mailboxTraces_encodeMinskyNetwork_nonempty_iff M).mpr hh
      have hinit_eq : mailboxInit (encodeMinskyNetworkK k M) = ewCfg 0 0 [] [] := by
        refine MailboxConfig.ext (funext fun p => ?_) (funext fun q => ?_)
        · by_cases hp0 : p = 0
          · subst hp0; rfl
          · by_cases hp1 : p = 1
            · subst hp1; rfl
            · have h0 := automaton_init_of_ge (N := encodeMinskyNetworkK k M) (p := p)
                (by simp [encodeMinskyNetworkK]; omega)
              simp [mailboxInit, ewCfg, h0]
        · simp [mailboxInit, ewCfg]
      have h1 := encodeK_prefix_send0 k M [] 0 k (by omega) []; simp only [Nat.zero_add, List.nil_append] at h1
      have h2 : MailboxStep (encodeMinskyNetworkK k M) (ewCfg k 0 [] (List.replicate k (msg01 4))) (true, msg10 99)
          (ewCfg k 1 [msg10 99] (List.replicate k (msg01 4))) := by
        convert MailboxStep.send (N := encodeMinskyNetworkK k M)
          (ewCfg k 0 [] (List.replicate k (msg01 4))) (msg10 99) 1
          (by simp [ewCfg, automaton, encodeMinskyNetworkK, aut1K, msg10]) using 2
        · funext p; by_cases hp1 : p = 1
          · subst hp1; simp [ewCfg, Function.update, msg10]
          · simp [ewCfg, Function.update, hp1, msg10]
        · funext q; by_cases hq0 : q = 0
          · subst hq0; simp [ewCfg, Function.update, msg10]
          · simp [ewCfg, Function.update, hq0, msg10]
      have h3 : MailboxStep (encodeMinskyNetworkK k M)
          (ewCfg k 1 [msg10 99] (List.replicate k (msg01 4))) (false, msg10 99)
          (ewCfg (k + 1) 1 [] (List.replicate k (msg01 4))) := by
        convert MailboxStep.receive (N := encodeMinskyNetworkK k M)
          (ewCfg k 1 [msg10 99] (List.replicate k (msg01 4))) (msg10 99) (k + 1) []
          (by simp [ewCfg, automaton, encodeMinskyNetworkK, aut0K, msg10])
          (by simp [ewCfg, msg10]) using 2
        · funext p; by_cases hp0 : p = 0
          · subst hp0; simp [ewCfg, Function.update, msg10]
          · simp [ewCfg, Function.update, hp0, msg10]
        · funext q; by_cases hq0 : q = 0
          · subst hq0; simp [ewCfg, Function.update, msg10]
          · simp [ewCfg, Function.update, hq0, msg10]
      have h4 := encodeK_prefix_recv1 k M [] 0 k (by omega) []; simp only [Nat.zero_add, List.append_nil] at h4
      have hshift_init : ewCfg (k + 1) (k + 1) [] [] = shiftCfg (k + 1) (mailboxInit (encodeMinskyNetwork M)) := by
        refine MailboxConfig.ext (funext fun p => ?_) (funext fun q => ?_)
        · by_cases hp0 : p = 0
          · subst hp0; simp [ewCfg, shiftCfg, mailboxInit, automaton, encodeMinskyNetwork, minskyAut0]
          · by_cases hp1 : p = 1
            · subst hp1; simp [ewCfg, shiftCfg, mailboxInit, automaton, encodeMinskyNetwork, minskyAut1]
            · have hle : ¬ p ≤ 1 := by omega
              have h0 := automaton_init_of_ge (N := encodeMinskyNetwork M) (p := p)
                (by simp [encodeMinskyNetwork]; omega)
              simp [ewCfg, shiftCfg, mailboxInit, hp0, hp1, hle, h0]
        · simp [ewCfg, shiftCfg, mailboxInit]
      have hpre := hinit_eq.symm ▸ mailboxRun_trans h1 (MailboxRun.cons h2 (MailboxRun.cons h3 h4))
      have hsuf := hshift_init ▸ encodeK_shift_run (k := k) hrun
      refine ⟨_, _, shiftCfg (k + 1) c, mailboxRun_trans hpre hsuf, ?_, rfl⟩
      intro p hp; dsimp only [encodeMinskyNetworkK, List.length_cons, List.length_nil] at hp
      interval_cases p
      · have hf0 := hfin 0 (by simp [encodeMinskyNetwork])
        simp only [automaton, encodeMinskyNetwork, List.getD_cons_zero, minskyAut0, List.mem_singleton] at hf0
        simp [automaton, encodeMinskyNetworkK, aut0K, shiftCfg, hf0]; omega
      · have hf1 := hfin 1 (by simp [encodeMinskyNetwork])
        simp only [automaton, encodeMinskyNetwork, List.getD_cons_succ, List.getD_cons_zero,
          minskyAut1, List.mem_singleton] at hf1
        simp [automaton, encodeMinskyNetworkK, aut1K, shiftCfg, hf1]
  have hnc : ¬ ComputablePred fun N : Network => WellFormed N ∧ KSynchronizable k N := by
    intro hc
    have hnot : ComputablePred fun M : Minsky2CM => ¬ MinskyHaltsFrom M (mkCfg2 0 0 0) :=
      computablePred_of_iff_comp (primrec_encodeMinskyNetworkK k).to_comp hc fun M => by
        simp [wellFormed_encodeMinskyNetworkK k M, hiff M]
    obtain ⟨g, hg, hgp⟩ := ComputablePred.computable_iff.mp hnot
    refine twoCounterHalting_undecidable.2.2
      (ComputablePred.computable_iff.mpr ⟨fun M => !g M, Primrec.not.to_comp.comp hg, ?_⟩)
    funext M; apply propext
    have hm : (¬ MinskyHaltsFrom M (mkCfg2 0 0 0)) ↔ g M = true := iff_of_eq (congrFun hgp M)
    change MinskyHaltsFrom M (mkCfg2 0 0 0) ↔ (!g M) = true; cases hgm : g M <;> simp [hgm] at hm ⊢ <;> exact hm
  exact ⟨hnc, fun htm => hnc (computablePred_of_tm2Decidable htm)⟩

/-- Point-to-point FIFO configuration (`Di Giusto, Laversa, & Lozes 2023`, *IJFCS*
`doi:10.1142/S0129054122430018`; `Di Giusto, Laversa, & Peters 2024`, *EPTCS 412*
`doi:10.4204/EPTCS.412.3`), buffering messages per ordered pair `(sender, receiver)` instead of per
receiver mailbox. -/
structure P2PConfig where
  -- Local control state of each participant.
  state : ℕ → ℕ
  -- Per-ordered-pair `(sender, receiver)` FIFO channel contents.
  chan : ℕ × ℕ → List Message

/-- Point-to-point single-step semantics. -/
inductive P2PStep (N : Network) : P2PConfig → Action → P2PConfig → Prop
  | send (c : P2PConfig) (m : Message) (s' : ℕ) (h : (c.state m.1, (true, m), s') ∈ (automaton N m.1).2.1) :
      P2PStep N c (true, m)
        ⟨Function.update c.state m.1 s', Function.update c.chan (m.1, m.2.1) (c.chan (m.1, m.2.1) ++ [m])⟩
  | receive (c : P2PConfig) (m : Message) (s' : ℕ) (rest : List Message)
      (h : (c.state m.2.1, (false, m), s') ∈ (automaton N m.2.1).2.1)
      (hb : c.chan (m.1, m.2.1) = m :: rest) :
      P2PStep N c (false, m) ⟨Function.update c.state m.2.1 s', Function.update c.chan (m.1, m.2.1) rest⟩

/-- Multi-step P2P execution trace. -/
inductive P2PRun (N : Network) : P2PConfig → List Action → P2PConfig → Prop
  | nil (c : P2PConfig) : P2PRun N c [] c
  | cons {c c' c'' : P2PConfig} {act : Action} {e : List Action} :
      P2PStep N c act c' → P2PRun N c' e c'' → P2PRun N c (act :: e) c''

/-- Initial P2P configuration. -/
def p2pInit (N : Network) : P2PConfig :=
  ⟨fun p => (automaton N p).1, fun _ => []⟩

/-- P2P asynchronous send-trace language of network `N`. -/
def p2pTraces (N : Network) : Set (List Message) :=
  {w | ∃ (e : List Action) (c : P2PConfig), P2PRun N (p2pInit N) e c ∧ IsFinal N c.state ∧ sends e = w}

/-- P2P synchronizability (`p2pTraces N = syncTraces N`). -/
def P2PSynchronizable (N : Network) : Prop :=
  p2pTraces N = syncTraces N

/-- Mailbox traces are always included in P2P traces (`mailboxTraces N ⊆ p2pTraces N`), because
splitting each receiver mailbox queue `buffer q` into per-sender subqueues `chan (p, q)` preserves
every dequeue order. -/
theorem mailboxTraces_subset_p2pTraces (N : Network) :
    mailboxTraces N ⊆ p2pTraces N := by
  let Rel (cm : MailboxConfig) (cp : P2PConfig) : Prop :=
    cm.state = cp.state ∧ ∀ p q, cp.chan (p, q) = (cm.buffer q).filter (fun m => decide (m.1 = p))
  have hsim : ∀ {cm₁ cm₂ : MailboxConfig} {e : List Action},
      MailboxRun N cm₁ e cm₂ → ∀ {cp₁ : P2PConfig}, Rel cm₁ cp₁ →
      ∃ cp₂, P2PRun N cp₁ e cp₂ ∧ Rel cm₂ cp₂ := by
    intro cm₁ cm₂ e hrun
    induction hrun with
    | nil cm => intro cp₁ hrel; exact ⟨cp₁, P2PRun.nil cp₁, hrel⟩
    | @cons ca _ cc act rest hs _ ih =>
      intro cp₁ ⟨hst_eq, hbuf_eq⟩
      cases hs with
      | @send m s' he =>
        let cp_mid : P2PConfig :=
          ⟨Function.update cp₁.state m.1 s', Function.update cp₁.chan (m.1, m.2.1) (cp₁.chan (m.1, m.2.1) ++ [m])⟩
        have hstep_p : P2PStep N cp₁ (true, m) cp_mid := P2PStep.send cp₁ m s' (by rwa [← hst_eq])
        have hrel_mid : Rel ⟨Function.update ca.state m.1 s',
            Function.update ca.buffer m.2.1 (ca.buffer m.2.1 ++ [m])⟩ cp_mid := by
          refine ⟨by simp [cp_mid, hst_eq], fun p q => ?_⟩
          dsimp only [cp_mid]
          by_cases hpq : (p, q) = (m.1, m.2.1)
          · rcases Prod.mk.inj hpq with ⟨rfl, rfl⟩; simp [Function.update, hbuf_eq m.1 m.2.1, List.filter_append]
          · rw [Function.update_of_ne hpq, hbuf_eq p q]
            by_cases hqm : q = m.2.1
            · subst hqm; have hpm : p ≠ m.1 := fun h => hpq (Prod.ext h rfl)
              simp [Function.update, List.filter_append, hpm.symm]
            · rw [Function.update_of_ne hqm]
        obtain ⟨cp₂, hrun_p, hrel₂⟩ := ih hrel_mid; exact ⟨cp₂, P2PRun.cons hstep_p hrun_p, hrel₂⟩
      | @receive m s' rrest he hb =>
        let rest_p := rrest.filter (fun x => decide (x.1 = m.1))
        let cp_mid : P2PConfig := ⟨Function.update cp₁.state m.2.1 s', Function.update cp₁.chan (m.1, m.2.1) rest_p⟩
        have hchan : cp₁.chan (m.1, m.2.1) = m :: rest_p := by
          rw [hbuf_eq m.1 m.2.1, hb]; simp [rest_p]
        have hstep_p : P2PStep N cp₁ (false, m) cp_mid := P2PStep.receive cp₁ m s' rest_p (by rwa [← hst_eq]) hchan
        have hrel_mid : Rel ⟨Function.update ca.state m.2.1 s', Function.update ca.buffer m.2.1 rrest⟩ cp_mid := by
          refine ⟨by simp [cp_mid, hst_eq], fun p q => ?_⟩
          dsimp only [cp_mid]
          by_cases hpq : (p, q) = (m.1, m.2.1)
          · rcases Prod.mk.inj hpq with ⟨rfl, rfl⟩; simp [Function.update, rest_p]
          · rw [Function.update_of_ne hpq, hbuf_eq p q]
            by_cases hqm : q = m.2.1
            · subst hqm; have hpm : p ≠ m.1 := fun h => hpq (Prod.ext h rfl); simp [Function.update, hb, hpm.symm]
            · rw [Function.update_of_ne hqm]
        obtain ⟨cp₂, hrun_p, hrel₂⟩ := ih hrel_mid; exact ⟨cp₂, P2PRun.cons hstep_p hrun_p, hrel₂⟩
  rintro w ⟨e, cm, hrun, hfin, rfl⟩
  obtain ⟨cp, hrun_p, hst_eq, _⟩ := hsim hrun (cp₁ := p2pInit N) ⟨rfl, fun _ _ => by simp [mailboxInit, p2pInit]⟩
  exact ⟨e, cp, hrun_p, hst_eq ▸ hfin, rfl⟩

/-- Three-participant separating network (`Di Giusto, Laversa, & Peters 2024`, *EPTCS 412*):
participant `0` sends `(0, 2, 0)`, participant `1` sends `(1, 2, 1)`, and receiver `2` must receive
`(1, 2, 1)` strictly before `(0, 2, 0)`. Mailbox order forces `1` to send first (`Synchronizable`),
whereas P2P FIFO queues allow `0` to send first (`¬ P2PSynchronizable`). -/
def threePartyP2PVsMailbox : Network :=
  [ (0, [(0, (true, (0, 2, 0)), 1)], [1]), (0, [(0, (true, (1, 2, 1)), 1)], [1]),
    (0, [(0, (false, (1, 2, 1)), 1), (1, (false, (0, 2, 0)), 2)], [2]) ]

/-- **Strict Mailbox vs. P2P Synchronizability Separation (`Di Giusto, Laversa, & Lozes 2023`;
`Di Giusto, Laversa, & Peters 2024`):**
`threePartyP2PVsMailbox` is well-formed and mailbox-synchronizable (`Synchronizable`), yet strictly
not P2P-synchronizable (`¬ P2PSynchronizable`), with `mailboxTraces ≠ p2pTraces`. -/
theorem dll23_dlp24_p2p_vs_mailbox_separation :
    WellFormed threePartyP2PVsMailbox ∧
    Synchronizable threePartyP2PVsMailbox ∧
    ¬ P2PSynchronizable threePartyP2PVsMailbox ∧
    mailboxTraces threePartyP2PVsMailbox ≠ p2pTraces threePartyP2PVsMailbox := by
  let m0 : Message := (0, 2, 0)
  let m1 : Message := (1, 2, 1)
  have hwf : WellFormed threePartyP2PVsMailbox := by
    intro p hp s b m s' hmem; dsimp only [threePartyP2PVsMailbox, List.length_cons, List.length_nil] at hp
    interval_cases p
    · simp only [automaton, threePartyP2PVsMailbox, List.getD_cons_zero, List.mem_singleton] at hmem
      obtain ⟨_, rfl, rfl, _⟩ := trans_inj hmem; simp [threePartyP2PVsMailbox]
    · simp only [automaton, threePartyP2PVsMailbox, List.getD_cons_succ, List.getD_cons_zero,
        List.mem_singleton] at hmem
      obtain ⟨_, rfl, rfl, _⟩ := trans_inj hmem; simp [threePartyP2PVsMailbox]
    · simp only [automaton, threePartyP2PVsMailbox, List.getD_cons_succ, List.getD_cons_zero,
        List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h <;> obtain ⟨_, rfl, rfl, _⟩ := trans_inj h <;>
        simp [threePartyP2PVsMailbox]
  have hsync_wit : [m1, m0] ∈ syncTraces threePartyP2PVsMailbox := by
    let st0 : ℕ → ℕ := fun p => (automaton threePartyP2PVsMailbox p).1
    have hs1 : SyncStep threePartyP2PVsMailbox st0 m1 (Function.update (Function.update st0 1 1) 2 1) :=
      SyncStep.mk st0 m1 1 1 (by simp [st0, automaton, threePartyP2PVsMailbox, m1])
        (by simp [st0, automaton, threePartyP2PVsMailbox, m1])
    have hs2 : SyncStep threePartyP2PVsMailbox (Function.update (Function.update st0 1 1) 2 1) m0
        (Function.update (Function.update (Function.update (Function.update st0 1 1) 2 1) 0 1) 2 2) :=
      SyncStep.mk _ m0 1 2 (by simp [st0, automaton, threePartyP2PVsMailbox, Function.update, m0])
        (by simp [Function.update, m0, automaton, threePartyP2PVsMailbox])
    refine ⟨_, SyncRun.cons hs1 (SyncRun.cons hs2 (SyncRun.nil _)), fun p hp => ?_⟩
    dsimp only [threePartyP2PVsMailbox, List.length_cons, List.length_nil] at hp
    interval_cases p <;> simp [automaton, threePartyP2PVsMailbox, Function.update]
  have hmb_unique : ∀ {w}, w ∈ mailboxTraces threePartyP2PVsMailbox → w = [m1, m0] := by
    rintro w ⟨e, c, hrun, hfin, rfl⟩
    let wRecv : ℕ → List Message | 0 => [] | 1 => [m1] | _ => [m1, m0]
    let Inv (cfg : MailboxConfig) (pre : List Action) : Prop := cfg.state 0 ≤ 1 ∧ cfg.state 1 ≤ 1 ∧ cfg.state 2 ≤ 2 ∧
      (sends pre).length = cfg.state 0 + cfg.state 1 ∧
      wRecv (cfg.state 2) ++ cfg.buffer 2 = sends pre
    have hinv : Inv c e := by
      refine mailboxRun_snoc_ind ⟨by decide, by decide, by decide, rfl, rfl⟩ ?_ hrun
      rintro ca _ act pre ⟨h0, h1, h2, hlen, hpre⟩ hstep
      cases hstep with
      | @send m s' he =>
        have hm3 : m.1 < 3 := by
          by_contra hge
          rw [automaton_nil_of_ge (by simp [threePartyP2PVsMailbox]; omega)] at he; cases he
        interval_cases hm : m.1
        · simp only [automaton, threePartyP2PVsMailbox, List.getD_cons_zero, List.mem_singleton] at he
          obtain ⟨hsrc, _, rfl, hdst⟩ := trans_inj he; subst hdst
          have hse : sends (pre ++ [(true, (0, 2, 0))]) = sends pre ++ [(0, 2, 0)] := by
            rw [sends_append]; rfl
          exact ⟨by simp [Function.update], by simpa [Function.update] using h1,
            by simpa [Function.update] using h2,
            by dsimp only; rw [hse, List.length_append, hlen, Function.update_self,
              Function.update_of_ne Nat.one_ne_zero, hsrc]; simp; omega,
            by dsimp only; rw [hse, ← hpre, Function.update_of_ne (by decide), Function.update_self,
              List.append_assoc]⟩
        · simp only [automaton, threePartyP2PVsMailbox, List.getD_cons_succ, List.getD_cons_zero,
            List.mem_singleton] at he
          obtain ⟨hsrc, _, rfl, hdst⟩ := trans_inj he; subst hdst
          have hse : sends (pre ++ [(true, (1, 2, 1))]) = sends pre ++ [(1, 2, 1)] := by
            rw [sends_append]; rfl
          exact ⟨by simpa [Function.update] using h0, by simp [Function.update],
            by simpa [Function.update] using h2,
            by dsimp only; rw [hse, List.length_append, hlen, Function.update_self,
              Function.update_of_ne Nat.zero_ne_one, hsrc]; simp,
            by dsimp only; rw [hse, ← hpre, Function.update_of_ne (by decide), Function.update_self,
              List.append_assoc]⟩
        · simp only [automaton, threePartyP2PVsMailbox, List.getD_cons_succ, List.getD_cons_zero,
            List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with h | h <;> exact False.elim (Bool.noConfusion (trans_inj h).2.1)
      | @receive m s' rest he hb =>
        have hm3 : m.2.1 < 3 := by
          by_contra hge
          rw [automaton_nil_of_ge (by simp [threePartyP2PVsMailbox]; omega)] at he; cases he
        have hsends : sends (pre ++ [(false, m)]) = sends pre := by simp [sends]
        interval_cases hm : m.2.1
        · simp only [automaton, threePartyP2PVsMailbox, List.getD_cons_zero, List.mem_singleton] at he
          exact False.elim (Bool.noConfusion (trans_inj he).2.1)
        · simp only [automaton, threePartyP2PVsMailbox, List.getD_cons_succ, List.getD_cons_zero,
            List.mem_singleton] at he
          exact False.elim (Bool.noConfusion (trans_inj he).2.1)
        · simp only [automaton, threePartyP2PVsMailbox, List.getD_cons_succ, List.getD_cons_zero,
            List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with heq | heq <;> obtain ⟨hsrc, _, rfl, hdst⟩ := trans_inj heq <;> subst hdst
          · exact ⟨by simpa [Function.update] using h0, by simpa [Function.update] using h1,
              by simp [Function.update], by simp [Function.update, hsends, hlen],
              by dsimp only; rw [hsends, ← hpre, hsrc, hb]; simp [Function.update, wRecv, m1]⟩
          · exact ⟨by simpa [Function.update] using h0, by simpa [Function.update] using h1,
              by simp [Function.update], by simp [Function.update, hsends, hlen],
              by dsimp only; rw [hsends, ← hpre, hsrc, hb]; simp [Function.update, wRecv, m0, m1]⟩
    have hf0 := hfin 0 (by decide); have hf1 := hfin 1 (by decide); have hf2 := hfin 2 (by decide)
    simp only [automaton, threePartyP2PVsMailbox, List.getD_cons_zero, List.getD_cons_succ,
      List.mem_singleton] at hf0 hf1 hf2
    rcases hinv with ⟨_, _, _, hlen, hpre⟩; rw [hf2] at hpre; rw [hf0, hf1] at hlen
    have hblen : (c.buffer 2).length = 0 := by
      have h := congrArg List.length hpre; simp [wRecv] at h; omega
    rw [List.eq_nil_of_length_eq_zero hblen] at hpre; simpa [wRecv] using hpre.symm
  have hsync : Synchronizable threePartyP2PVsMailbox :=
    Set.Subset.antisymm (fun w hw => by rw [hmb_unique hw]; exact hsync_wit)
      (kExchangeTraces_one_eq_syncTraces threePartyP2PVsMailbox hwf ▸
        kExchangeTraces_subset_mailboxTraces 1 threePartyP2PVsMailbox)
  have hp2p_wit : [m0, m1] ∈ p2pTraces threePartyP2PVsMailbox := by
    let cp0 := p2pInit threePartyP2PVsMailbox
    let cp1 : P2PConfig := ⟨Function.update cp0.state 0 1, Function.update cp0.chan (0, 2) [m0]⟩
    let cp2 : P2PConfig := ⟨Function.update cp1.state 1 1, Function.update cp1.chan (1, 2) [m1]⟩
    let cp3 : P2PConfig := ⟨Function.update cp2.state 2 1, Function.update cp2.chan (1, 2) []⟩
    let cp4 : P2PConfig := ⟨Function.update cp3.state 2 2, Function.update cp3.chan (0, 2) []⟩
    have hs1 : P2PStep threePartyP2PVsMailbox cp0 (true, m0) cp1 := by
      convert P2PStep.send (N := threePartyP2PVsMailbox) cp0 m0 1
        (by simp [cp0, p2pInit, automaton, threePartyP2PVsMailbox, m0]) using 2
      funext q; by_cases hq : q = (0, 2) <;> simp [cp0, p2pInit, Function.update, hq, m0]
    have hs2 : P2PStep threePartyP2PVsMailbox cp1 (true, m1) cp2 := by
      convert P2PStep.send (N := threePartyP2PVsMailbox) cp1 m1 1
        (by simp [cp1, cp0, p2pInit, Function.update, automaton, threePartyP2PVsMailbox, m1]) using 2
      funext q; by_cases hq : q = (1, 2) <;>
        simp [cp1, cp0, p2pInit, Function.update, hq, m1, Prod.ext_iff]
    have hs3 : P2PStep threePartyP2PVsMailbox cp2 (false, m1) cp3 :=
      P2PStep.receive cp2 m1 1 []
        (by simp [cp2, cp1, cp0, p2pInit, Function.update, automaton, threePartyP2PVsMailbox, m1])
        (by simp [cp2, Function.update, m1])
    have hs4 : P2PStep threePartyP2PVsMailbox cp3 (false, m0) cp4 :=
      P2PStep.receive cp3 m0 2 [] (by simp [cp3, Function.update, automaton, threePartyP2PVsMailbox, m0])
        (by simp [cp3, cp2, cp1, Function.update, m0, Prod.ext_iff])
    refine ⟨[(true, m0), (true, m1), (false, m1), (false, m0)], cp4,
      P2PRun.cons hs1 (P2PRun.cons hs2 (P2PRun.cons hs3 (P2PRun.cons hs4 (P2PRun.nil cp4)))),
      fun p hp => ?_, by simp [sends, m0, m1]⟩
    dsimp only [threePartyP2PVsMailbox, List.length_cons, List.length_nil] at hp
    interval_cases p <;> simp [cp4, cp3, cp2, cp1, Function.update, automaton, threePartyP2PVsMailbox]
  have hneq : mailboxTraces threePartyP2PVsMailbox ≠ p2pTraces threePartyP2PVsMailbox := by
    intro heq; have hbad := hmb_unique (heq ▸ hp2p_wit); simp [m0, m1] at hbad
  exact ⟨hwf, hsync, fun hp2p => hneq (hsync.trans hp2p.symm), hneq⟩

end PNP.MailboxSynchronizability
