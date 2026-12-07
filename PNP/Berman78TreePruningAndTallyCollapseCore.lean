/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.List.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Berman78TallyDensityAndSelfRedCore

/-!
# Berman (1978): Self-Reducibility Tree-Pruning and Tally Collapse (`SAT ≤_m^p T ⇒ P = NP`)

This module formalizes Flagship Theorem 1 of Piotr Berman, *"Relationship between density and
deterministic complexity of NP-complete languages"* (*Automata, Languages and Programming*,
5th ICALP '78, LNCS Vol. 62, pp. 63–71, 1978, `doi:10.1007/3-540-08860-1_6`), together with its
concrete instantiation on `CNF-SAT` and its conjunctive (Fortune 1979) and polynomial-image
generalizations.

## Main Components

1. **Concrete `DisjSelfReducible cnfSatLang` & `ConjSelfReducible (complLang cnfSatLang)`
   (`Section 1`):**
   - Polynomial-time variable-0 substitution on encoded binary clauses and `CNF` formulas
     (`substClauseRaw`, `substCNFRaw`, `cnfChild`), preserving satisfiability (`satCNF`) while
     strictly decreasing both variable count and encoded bit-length.
   - Complete instantiation `cnfSatLang_disjSelfReducible : DisjSelfReducible cnfSatLang` and
     its De Morgan dual `coCnfSatLang_conjSelfReducible : ConjSelfReducible (complLang cnfSatLang)`.
2. **Berman's Exact Frontier-Deduplication Tree-Pruning Algorithm (`Section 2`):**
   - Maintains a breadth-first frontier list `F` of subformulas of `x` with exact invariants:
     (a) `F.any L = L x` (disjunctive preservation), (b) every `φ ∈ F` satisfies `|φ| ≤ |x|`,
     (c) every `φ ∈ F` has `rank φ ≤ rank x - t`, (d) every `φ ∈ F` passes the polynomial-image
     filter `keep` (dropping non-tally nodes immediately), and (e) `(F.map f).Nodup`.
   - Crucially avoids the naive DFS ancestor-pruning trap for disjunctive trees: whenever two
     frontier nodes `φ₁, φ₂` collide (`f φ₁ = f φ₂`), `φ₁ ∈ L ↔ f φ₁ ∈ T ↔ f φ₂ ∈ T ↔ φ₂ ∈ L`,
     so keeping one representative preserves `∃ φ ∈ F, φ ∈ L` with exact equivalence while keeping
     `|F| ≤ p(|x|) + 1` at every round.
   - Compiles the entire frontier-deduplication algorithm `bermanPruneTree` into a concrete
     polynomial-time `WProg` (`berman78_disjSelfRed_polyImage_inP`), yielding:
     * `berman78_disjSelfRed_redM_tally_inP`: `DisjSelfReducible L → IsTally T → RedM L T → InP L`.
     * `berman78_cnfSat_redM_tally_inP`: `IsTally T → RedM cnfSatLang T → InP cnfSatLang`.
     * `berman78_np_collapse_of_sat_redM_tally`: `SAT ≤_m^p T` (tally) collapses `NP` to `P`.
3. **Conjunctive Self-Reducibility & Fortune (1979) Unified Companion (`Section 3`):**
   - Dual frontier-deduplication algorithm `bermanConjPruneTree` for `ConjSelfReducible L`,
     immediately returning `false` on any non-tally `f`-image and preserving `F.all L = L x`
     across deduplication.
   - Proves `berman78_conjSelfRed_redM_tally_inP` and
     `berman78_coCnfSat_redM_tally_inP : IsTally T → RedM (complLang cnfSatLang) T → InP cnfSatLang`.
-/

set_option autoImplicit false

namespace PNP.Berman78TreePruningAndTallyCollapseCore

open PNP.Berman78TallyDensityAndSelfRedCore

/-! ## Section 1: Concrete `DisjSelfReducible cnfSatLang` Instantiation -/

/-- Reversing a clause preserves `evalClauseWord`. -/
theorem evalClauseWord_reverse (w : Word) (cl : Clause) :
    evalClauseWord w cl.reverse = evalClauseWord w cl := by
  simp [evalClauseWord, List.any_reverse]

/-- Reversing a clause list preserves `evalCNFWord`. -/
theorem evalCNFWord_reverse (w : Word) (cls : List Clause) :
    evalCNFWord w cls.reverse = evalCNFWord w cls := by
  simp [evalCNFWord, List.all_reverse]

/-- `encodeWordList` of a reversed word list has identical bit-length. -/
theorem encodeWordList_reverse_length (ws : List Word) :
    (encodeWordList ws.reverse).length = (encodeWordList ws).length := by
  have h_app : ∀ l₁ l₂ : List Word,
      (encodeWordList (l₁ ++ l₂)).length =
        (encodeWordList l₁).length + (encodeWordList l₂).length := by
    intro l₁
    induction l₁ with
    | nil => intro l₂; simp
    | cons a as ih =>
        intro l₂
        simp only [List.cons_append, encodeWordList_cons, pairWord_length, ih]
        omega
  induction ws with
  | nil => rfl
  | cons w rest ih =>
      simp only [List.reverse_cons, h_app, encodeWordList_cons, encodeWordList_nil,
        pairWord_length, List.length_nil, ih]
      omega

/-- Tail-recursive (reversing) single-clause variable-0 substitution matching `listFoldRun`. -/
def substClauseRevAcc (b : Bool) : Clause → Option Clause → Option Clause
  | [], acc => acc
  | (pol, 0) :: rest, acc =>
      if pol == b then none else substClauseRevAcc b rest acc
  | (pol, i + 1) :: rest, acc =>
      substClauseRevAcc b rest (acc.map ((pol, i) :: ·))

/-- Reversing single-clause variable-0 substitution. -/
def substClauseRev (b : Bool) (cl : Clause) : Option Clause :=
  substClauseRevAcc b cl (some [])

/-- Exact semantic agreement between `substClauseRevAcc` and `substClause`. -/
theorem substClauseRevAcc_spec (b : Bool) (cl : Clause) :
    ∀ acc : Option Clause,
      substClauseRevAcc b cl acc =
        match acc, substClause b cl with
        | none, _ => none
        | _, none => none
        | some a, some r => some (r.reverse ++ a) := by
  induction cl with
  | nil =>
      intro acc
      cases acc <;> simp [substClauseRevAcc, substClause]
  | cons l rest ih =>
      intro acc
      rcases l with ⟨pol, idx⟩
      cases idx with
      | zero =>
          simp only [substClauseRevAcc, substClause]
          by_cases hpb : (pol == b) = true
          · simp only [hpb, ↓reduceIte]
            cases acc <;> rfl
          · simp only [hpb]
            exact ih acc
      | succ i =>
          simp only [substClauseRevAcc, substClause]
          rw [ih]
          cases acc with
          | none => rfl
          | some a =>
              cases substClause b rest with
              | none => rfl
              | some r => simp [List.reverse_cons, List.append_assoc]

/-- Exact relationship: `substClauseRev b cl = (substClause b cl).map List.reverse`. -/
theorem substClauseRev_eq_map_reverse (b : Bool) (cl : Clause) :
    substClauseRev b cl = (substClause b cl).map List.reverse := by
  unfold substClauseRev
  rw [substClauseRevAcc_spec]
  cases substClause b cl <;> simp

/-- Reversing `CNF` variable-0 substitution matching `listFoldRun`. -/
def substCNFRevAcc (b : Bool) : List Clause → List Clause → List Clause
  | [], acc => acc
  | cl :: rest, acc =>
      match substClauseRev b cl with
      | none => substCNFRevAcc b rest acc
      | some cl' => substCNFRevAcc b rest (cl' :: acc)

/-- Reversing `CNF` variable-0 substitution. -/
def substCNFRev (b : Bool) (cls : List Clause) : List Clause :=
  substCNFRevAcc b cls []

/-- Exact relationship between `substCNFRevAcc` and `substCNF`. -/
theorem substCNFRevAcc_spec (b : Bool) (cls : List Clause) :
    ∀ acc : List Clause,
      substCNFRevAcc b cls acc = ((substCNF b cls).map List.reverse).reverse ++ acc := by
  induction cls with
  | nil => intro acc; simp [substCNFRevAcc, substCNF]
  | cons cl rest ih =>
      intro acc
      simp only [substCNFRevAcc, substCNF, List.filterMap_cons, substClauseRev_eq_map_reverse]
      cases substClause b cl with
      | none => exact ih acc
      | some cl' =>
          simp only [Option.map_some, List.map_cons, List.reverse_cons, ih, List.append_assoc,
            List.singleton_append]
          rfl

/-- `substCNFRev b cls` equals `((substCNF b cls).map List.reverse).reverse`. -/
theorem substCNFRev_eq (b : Bool) (cls : List Clause) :
    substCNFRev b cls = ((substCNF b cls).map List.reverse).reverse := by
  simpa [substCNFRev] using substCNFRevAcc_spec b cls []

/-- `evalCNFWord w (substCNFRev b cls) = evalCNFWord w (substCNF b cls)`. -/
theorem evalCNFWord_substCNFRev (b : Bool) (w : Word) (cls : List Clause) :
    evalCNFWord w (substCNFRev b cls) = evalCNFWord w (substCNF b cls) := by
  rw [substCNFRev_eq, evalCNFWord_reverse]
  simp only [evalCNFWord, List.all_map]
  have hf : (evalClauseWord w ∘ List.reverse) = evalClauseWord w :=
    funext (evalClauseWord_reverse w)
  rw [hf]

/-- `satCNF n (substCNFRev b cls) = satCNF n (substCNF b cls)`. -/
theorem satCNF_substCNFRev (b : Bool) (n : Nat) (cls : List Clause) :
    satCNF n (substCNFRev b cls) = satCNF n (substCNF b cls) := by
  simp only [satCNF]
  have hf : (fun w => evalCNFWord w (substCNFRev b cls)) = fun w => evalCNFWord w (substCNF b cls) :=
    funext fun w => evalCNFWord_substCNFRev b w cls
  rw [hf]

/-- `encodeCNF n (substCNFRev b cls)` has identical bit-length to `encodeCNF n (substCNF b cls)`. -/
theorem encodeCNF_substCNFRev_length (b : Bool) (n : Nat) (cls : List Clause) :
    (encodeCNF n (substCNFRev b cls)).length = (encodeCNF n (substCNF b cls)).length := by
  have hcl_rev : ∀ cl : Clause, (encodeClause cl.reverse).length = (encodeClause cl).length := by
    intro cl
    simp only [encodeClause, List.map_reverse]
    exact encodeWordList_reverse_length _
  have hmap_len : ∀ cs : List Clause,
      (encodeWordList ((cs.map List.reverse).map encodeClause)).length =
        (encodeWordList (cs.map encodeClause)).length := by
    intro cs
    induction cs with
    | nil => rfl
    | cons cl rest ih =>
        simp only [List.map_cons, encodeWordList_cons, pairWord_length, hcl_rev, ih]
  rw [substCNFRev_eq]
  simp only [encodeCNF, pairWord_length, List.map_reverse]
  rw [encodeWordList_reverse_length, hmap_len]

/-- Step function for polynomial-time encoded clause substitution (`acc = pairWord [satFlag] outCl`). -/
def substClauseStep (b : Bool) (z : Word) : Word :=
  let lit := fstWord z
  let acc := fstWord (sndWord z)
  let satF := fstWord acc
  let outCl := sndWord acc
  if wordToBool satF then acc
  else if wordToBool [lit.tail.isEmpty] then
    if wordToBool [wordToBool lit == b] then pairWord [true] outCl else acc
  else
    let shifted := if wordToBool lit then true :: lit.tail.tail else false :: lit.tail.tail
    pairWord [false] (pairWord shifted outCl)

/-- `substClauseStep b` is computable in polynomial time. -/
theorem polyTimeFn_substClauseStep (b : Bool) : PolyTimeFn (substClauseStep b) := by
  have hlit := polyTimeFn_fst polyTimeFn_id
  have hacc := polyTimeFn_fst (polyTimeFn_snd polyTimeFn_id)
  have hsatF := polyTimeFn_fst hacc
  have hout := polyTimeFn_snd hacc
  have hlt := polyTimeFn_tailW hlit
  have hltt := polyTimeFn_tailW hlt
  have hpolEq : PolyTimeFn (fun z => [wordToBool (fstWord z) == b]) := by
    have he := polyTimeFn_eqWord (polyTimeFn_wordToBool hlit) (polyTimeFn_const [b])
    have heq : (fun z => [[wordToBool (fstWord z)] == [b]]) =
        fun z => [wordToBool (fstWord z) == b] := by
      funext z; cases wordToBool (fstWord z) <;> cases b <;> rfl
    rwa [heq] at he
  have hshift := polyTimeFn_ite hlit (polyTimeFn_consBit true hltt) (polyTimeFn_consBit false hltt)
  exact polyTimeFn_ite hsatF hacc
    (polyTimeFn_ite (polyTimeFn_isNil hlt)
      (polyTimeFn_ite hpolEq (polyTimeFn_pair (polyTimeFn_const [true]) hout) hacc)
      (polyTimeFn_pair (polyTimeFn_const [false]) (polyTimeFn_pair hshift hout)))

/-- Polynomial-time encoded clause variable-0 substitution returning `pairWord [satFlag] outCl`. -/
def substClauseRaw (b : Bool) (clW : Word) : Word :=
  (listFoldRun (substClauseStep b) clW clW.length clW (pairWord [false] [])).2

/-- Length invariant: `substClauseStep b` grows `acc` by at most `2 * |lit| + 1`. -/
private theorem substClauseStep_growth (b : Bool) (lit acc x : Word) :
    (substClauseStep b (pairWord lit (pairWord acc x))).length ≤
      acc.length + 2 * lit.length + 3 := by
  unfold substClauseStep
  simp only [fstWord_pairWord, sndWord_pairWord]
  split
  · omega
  · split
    · split
      · have hs := sndWord_length_le acc; simp only [pairWord_length, List.length_singleton]; omega
      · omega
    · next hne =>
      have hs := sndWord_length_le acc
      have ht : lit.tail.tail.length + 2 ≤ lit.length := by
        cases lit with
        | nil => simp [wordToBool] at hne
        | cons _ tl =>
            cases tl with
            | nil => simp [wordToBool] at hne
            | cons _ _ => simp
      simp only [pairWord_length, List.length_singleton]
      split <;> (simp only [List.length_cons]; omega)

/-- `substClauseRaw b` is computable in polynomial time. -/
theorem polyTimeFn_substClauseRaw (b : Bool) : PolyTimeFn (substClauseRaw b) := by
  have hrun_le : ∀ (x : Word) (k : Nat) (cur acc : Word),
      (listFoldRun (substClauseStep b) x k cur acc).2.length ≤ acc.length + 3 * cur.length := by
    intro x k
    induction k with
    | zero => intro cur acc; simp [listFoldRun]
    | succ k ih =>
        intro cur acc
        cases cur with
        | nil => simp [listFoldRun]
        | cons c cs =>
            simp only [listFoldRun]
            cases hu : unpairWord (c :: cs) with
            | none => simp
            | some p =>
                rcases p with ⟨w, rest⟩
                dsimp only
                have h1 := ih rest (substClauseStep b (pairWord w (pairWord acc x)))
                have h2 := substClauseStep_growth b w acc x
                have hs := unpairWord_sound hu
                have hlen : (c :: cs).length = 2 * w.length + rest.length + 1 := by
                  rw [hs, pairWord_length]
                omega
  have hf := polyTimeFn_listFold polyTimeFn_id (polyTimeFn_const (pairWord [false] []))
    (polyTimeFn_substClauseStep b) 6 1 (fun x k _ => by
      have h1 := hrun_le x k x (pairWord [false] [])
      simp only [pairWord_length, List.length_singleton, List.length_nil, pow_one] at h1 ⊢
      omega)
  have hs := polyTimeFn_snd hf
  have heq : (fun x => sndWord
      (let res := listFoldRun (substClauseStep b) x x.length x (pairWord [false] [])
       pairWord res.1 res.2)) = substClauseRaw b :=
    funext fun x => sndWord_pairWord _ _
  rwa [heq] at hs

/-- Exact specification of `substClauseRaw b (encodeClause cl)`. -/
theorem substClauseRaw_encodeClause (b : Bool) (cl : Clause) :
    substClauseRaw b (encodeClause cl) =
      match substClauseRev b cl with
      | none => pairWord [true] (sndWord (substClauseRaw b (encodeClause cl)))
      | some cl' => pairWord [false] (encodeClause cl') := by
  have hstep_sat : ∀ (l : Lit) (outCl : Word),
      substClauseStep b (pairWord (encodeLit l) (pairWord (pairWord [true] outCl) (encodeClause cl))) =
        pairWord [true] outCl := by
    intro l outCl
    simp [substClauseStep, wordToBool]
  have hfold_sat : ∀ (ls : List Lit) (outCl : Word),
      (ls.map encodeLit).foldl
        (fun a w => substClauseStep b (pairWord w (pairWord a (encodeClause cl))))
        (pairWord [true] outCl) = pairWord [true] outCl := by
    intro ls
    induction ls with
    | nil => intro _; rfl
    | cons l rest ih =>
        intro outCl
        simp only [List.map_cons, List.foldl_cons, hstep_sat, ih]
  have hfold_acc : ∀ (ls : List Lit) (accCl : Clause),
      let res := (ls.map encodeLit).foldl
        (fun a w => substClauseStep b (pairWord w (pairWord a (encodeClause cl))))
        (pairWord [false] (encodeClause accCl))
      match substClauseRevAcc b ls (some accCl) with
      | none => fstWord res = [true]
      | some cl' => res = pairWord [false] (encodeClause cl') := by
    intro ls
    induction ls with
    | nil => intro accCl; rfl
    | cons l rest ih =>
        intro accCl
        rcases l with ⟨pol, idx⟩
        cases idx with
        | zero =>
            have hstep0 : substClauseStep b (pairWord (encodeLit (pol, 0))
                (pairWord (pairWord [false] (encodeClause accCl)) (encodeClause cl))) =
                if pol == b then pairWord [true] (encodeClause accCl)
                else pairWord [false] (encodeClause accCl) := by
              cases pol <;> cases b <;>
                simp [substClauseStep, encodeLit, tallyWord, wordToBool]
            simp only [List.map_cons, List.foldl_cons, hstep0, substClauseRevAcc]
            cases pol <;> cases b
            · simp only [beq_self_eq_true, ↓reduceIte]; rw [hfold_sat, fstWord_pairWord]
            · simp only [show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
              exact ih accCl
            · simp only [show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte]
              exact ih accCl
            · simp only [beq_self_eq_true, ↓reduceIte]; rw [hfold_sat, fstWord_pairWord]
        | succ i =>
            have hstep : substClauseStep b (pairWord (encodeLit (pol, i + 1))
                (pairWord (pairWord [false] (encodeClause accCl)) (encodeClause cl))) =
                pairWord [false] (encodeClause ((pol, i) :: accCl)) := by
              simp only [substClauseStep, fstWord_pairWord, sndWord_pairWord, encodeLit,
                tallyWord, List.replicate_succ, List.tail_cons, List.isEmpty_cons,
                wordToBool, Bool.false_eq_true, ↓reduceIte, encodeClause, List.map_cons,
                encodeWordList_cons]
              cases pol <;> rfl
            simp only [List.map_cons, List.foldl_cons, hstep, substClauseRevAcc, Option.map_some]
            exact ih ((pol, i) :: accCl)
  unfold substClauseRaw
  have hrun := listFoldRun_encodeWordList (substClauseStep b) (encodeClause cl)
    (cl.map encodeLit) (encodeClause cl).length (pairWord [false] [])
    (list_length_le_encodeWordList _)
  have hgen := hfold_acc cl []
  simp only [encodeClause, List.map_nil, encodeWordList_nil] at hgen
  change (listFoldRun (substClauseStep b) (encodeClause cl) (encodeClause cl).length
      (encodeWordList (cl.map encodeLit)) (pairWord [false] [])).2 = _
  rw [hrun]
  unfold substClauseRev
  cases hs : substClauseRevAcc b cl (some []) with
  | none =>
      rw [hs] at hgen
      have hvalid : ∃ u v, unpairWord ((cl.map encodeLit).foldl
          (fun a w => substClauseStep b (pairWord w (pairWord a (encodeClause cl))))
          (pairWord [false] [])) = some (u, v) := by
        have hpair_all : ∀ (ws : List Word) (u v : Word),
            ∃ u' v', ws.foldl (fun a w => substClauseStep b (pairWord w (pairWord a (encodeClause cl))))
              (pairWord u v) = pairWord u' v' := by
          intro ws
          induction ws with
          | nil => intro u v; exact ⟨u, v, rfl⟩
          | cons w rest ih =>
              intro u v
              rw [List.foldl_cons]
              have hst : ∃ u₁ v₁, substClauseStep b (pairWord w (pairWord (pairWord u v) (encodeClause cl))) =
                  pairWord u₁ v₁ := by
                unfold substClauseStep
                simp only [fstWord_pairWord, sndWord_pairWord]
                split
                · exact ⟨u, v, rfl⟩
                · split
                  · split
                    · exact ⟨[true], v, rfl⟩
                    · exact ⟨u, v, rfl⟩
                  · exact ⟨[false], _, rfl⟩
              rcases hst with ⟨u₁, v₁, hst⟩
              rw [hst]; exact ih u₁ v₁
        obtain ⟨u', v', heq⟩ := hpair_all (cl.map encodeLit) [false] []
        exact ⟨u', v', by rw [heq, unpairWord_pairWord]⟩
      have hvp := (is_valid_pair_iff _).mp hvalid
      dsimp only at hgen ⊢
      have hraw : (listFoldRun (substClauseStep b) (encodeClause cl) (encodeClause cl).length
            (encodeClause cl) (pairWord [false] [])).2 =
          (cl.map encodeLit).foldl
            (fun a w => substClauseStep b (pairWord w (pairWord a (encodeClause cl))))
            (pairWord [false] []) := by
        change (listFoldRun (substClauseStep b) (encodeClause cl) (encodeClause cl).length
            (encodeWordList (cl.map encodeLit)) (pairWord [false] [])).2 = _
        rw [hrun]
      rw [hraw, ← hgen]; exact hvp.symm
  | some cl' =>
      rw [hs] at hgen
      exact hgen

/-- Step function for polynomial-time encoded `CNF` variable-0 substitution. -/
def substCNFStep (b : Bool) (z : Word) : Word :=
  let clW := fstWord z
  let acc := fstWord (sndWord z)
  let res := substClauseRaw b clW
  if wordToBool (fstWord res) then acc else pairWord (sndWord res) acc

/-- `substCNFStep b` is computable in polynomial time. -/
theorem polyTimeFn_substCNFStep (b : Bool) : PolyTimeFn (substCNFStep b) := by
  have hcl := polyTimeFn_fst polyTimeFn_id
  have hacc := polyTimeFn_fst (polyTimeFn_snd polyTimeFn_id)
  have hres := polyTimeFn_comp (polyTimeFn_substClauseRaw b) hcl
  exact polyTimeFn_ite (polyTimeFn_fst hres) hacc (polyTimeFn_pair (polyTimeFn_snd hres) hacc)

/-- Polynomial-time encoded `CNF` clause-list variable-0 substitution. -/
def substCNFRaw (b : Bool) (clsW : Word) : Word :=
  (listFoldRun (substCNFStep b) clsW clsW.length clsW []).2

/-- `substCNFRaw b` is computable in polynomial time. -/
theorem polyTimeFn_substCNFRaw (b : Bool) : PolyTimeFn (substCNFRaw b) := by
  obtain ⟨_, cr, dr, _, _, _, hlenr⟩ := (polyTimeFn_substClauseRaw b).exists_closed
  have hstep_le : ∀ (w acc x : Word),
      (substCNFStep b (pairWord w (pairWord acc x))).length ≤
        acc.length + 2 * (cr + 2) * (w.length + 1) ^ (dr + 1) + 1 := by
    intro w acc x
    unfold substCNFStep
    simp only [fstWord_pairWord, sndWord_pairWord]
    split
    · omega
    · have h1 := sndWord_length_le (substClauseRaw b w)
      have h2 := hlenr w
      have h3 : (cr + 1) * (w.length + 1) ^ (dr + 1) ≤ (cr + 2) * (w.length + 1) ^ (dr + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      have h4 : 2 * ((cr + 2) * (w.length + 1) ^ (dr + 1)) =
          2 * (cr + 2) * (w.length + 1) ^ (dr + 1) := by ring
      simp only [pairWord_length]; omega
  have hrun_le : ∀ (x : Word) (k : Nat) (cur acc : Word), cur.length ≤ x.length →
      (listFoldRun (substCNFStep b) x k cur acc).2.length ≤
        acc.length + k * (2 * (cr + 2) * (x.length + 1) ^ (dr + 1) + 1) := by
    intro x k
    induction k with
    | zero => intro _ _ _; simp [listFoldRun]
    | succ k ih =>
        intro cur acc hcur
        cases cur with
        | nil => simp [listFoldRun]
        | cons c cs =>
            simp only [listFoldRun]
            cases hu : unpairWord (c :: cs) with
            | none => simp
            | some p =>
                rcases p with ⟨w, rest⟩
                dsimp only
                have hs := unpairWord_sound hu
                have hw_le : w.length ≤ x.length := by rw [hs, pairWord_length] at hcur; omega
                have hrest_le : rest.length ≤ x.length := by rw [hs, pairWord_length] at hcur; omega
                have h1 := ih rest (substCNFStep b (pairWord w (pairWord acc x))) hrest_le
                have h2 := hstep_le w acc x
                have hpow : (w.length + 1) ^ (dr + 1) ≤ (x.length + 1) ^ (dr + 1) :=
                  Nat.pow_le_pow_left (by omega) _
                have hmul : 2 * (cr + 2) * (w.length + 1) ^ (dr + 1) ≤
                    2 * (cr + 2) * (x.length + 1) ^ (dr + 1) := Nat.mul_le_mul_left _ hpow
                have hsucc : (k + 1) * (2 * (cr + 2) * (x.length + 1) ^ (dr + 1) + 1) =
                    k * (2 * (cr + 2) * (x.length + 1) ^ (dr + 1) + 1) +
                      (2 * (cr + 2) * (x.length + 1) ^ (dr + 1) + 1) := by ring
                omega
  have hf := polyTimeFn_listFold polyTimeFn_id (polyTimeFn_const []) (polyTimeFn_substCNFStep b)
    (2 * (cr + 2) + 2) (dr + 2) (fun x k hk => by
      have h1 := hrun_le x k x [] (Nat.le_refl _)
      simp only [List.length_nil, Nat.zero_add] at h1
      have hpos : 1 ≤ (x.length + 1) ^ (dr + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hterm : 2 * (cr + 2) * (x.length + 1) ^ (dr + 1) + 1 ≤
          (2 * (cr + 2) + 2) * (x.length + 1) ^ (dr + 1) := by nlinarith
      have hmul : k * (2 * (cr + 2) * (x.length + 1) ^ (dr + 1) + 1) ≤
          (x.length + 1) * ((2 * (cr + 2) + 2) * (x.length + 1) ^ (dr + 1)) :=
        Nat.mul_le_mul (by omega) hterm
      have hrw : (x.length + 1) * ((2 * (cr + 2) + 2) * (x.length + 1) ^ (dr + 1)) =
          (2 * (cr + 2) + 2) * (x.length + 1) ^ (dr + 2) := by
        rw [show dr + 2 = (dr + 1) + 1 by omega, pow_succ]; ring
      omega)
  have hs := polyTimeFn_snd hf
  have heq : (fun x => sndWord
      (let res := listFoldRun (substCNFStep b) x x.length x []
       pairWord res.1 res.2)) = substCNFRaw b :=
    funext fun x => sndWord_pairWord _ _
  rwa [heq] at hs

/-- Exact specification of `substCNFRaw b` on an encoded clause list. -/
theorem substCNFRaw_encodeClauses (b : Bool) (cls : List Clause) :
    substCNFRaw b (encodeWordList (cls.map encodeClause)) =
      encodeWordList ((substCNFRev b cls).map encodeClause) := by
  have hfold : ∀ (cs acc : List Clause),
      (cs.map encodeClause).foldl
        (fun a c => substCNFStep b (pairWord c (pairWord a (encodeWordList (cls.map encodeClause)))))
        (encodeWordList (acc.map encodeClause)) =
        encodeWordList ((substCNFRevAcc b cs acc).map encodeClause) := by
    intro cs
    induction cs with
    | nil => intro acc; rfl
    | cons cl rest ih =>
        intro acc
        simp only [List.map_cons, List.foldl_cons, substCNFRevAcc]
        have hr := substClauseRaw_encodeClause b cl
        cases hs : substClauseRev b cl with
        | none =>
            rw [hs] at hr
            have hst : substCNFStep b (pairWord (encodeClause cl)
                (pairWord (encodeWordList (acc.map encodeClause)) (encodeWordList (cls.map encodeClause)))) =
                encodeWordList (acc.map encodeClause) := by
              unfold substCNFStep; dsimp only
              rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, hr, fstWord_pairWord]
              simp only [wordToBool, ↓reduceIte]
            rw [hst]
            exact ih acc
        | some cl' =>
            rw [hs] at hr
            have hst : substCNFStep b (pairWord (encodeClause cl)
                (pairWord (encodeWordList (acc.map encodeClause)) (encodeWordList (cls.map encodeClause)))) =
                encodeWordList ((cl' :: acc).map encodeClause) := by
              unfold substCNFStep
              simp only [fstWord_pairWord, sndWord_pairWord, hr, wordToBool, Bool.false_eq_true,
                ↓reduceIte, List.map_cons, encodeWordList_cons]
            rw [hst]
            exact ih (cl' :: acc)
  unfold substCNFRaw
  have hrun := listFoldRun_encodeWordList (substCNFStep b) (encodeWordList (cls.map encodeClause))
    (cls.map encodeClause) (encodeWordList (cls.map encodeClause)).length []
    (list_length_le_encodeWordList _)
  rw [hrun]
  simpa [substCNFRev] using hfold cls []

/-- Variable-count rank of a raw word under `decodeCNF` (`0` for base `0`-var or malformed words). -/
def cnfRank (xs : Word) : Nat :=
  match decodeCNF xs with
  | none => 0
  | some (n, _) => n

/-- Executable polynomial-time base predicate for `cnfSatLang`: `true` iff `cnfRank xs = 0`. -/
def cnfIsBase (xs : Word) : Bool :=
  let nW := fstWord xs
  let clsW := sndWord xs
  !((pairWord nW clsW == xs) && isTallyWord nW && !nW.isEmpty &&
      !(evalCNFRaw (pairWord clsW [])).isEmpty)

/-- Executable polynomial-time base decider for `cnfSatLang`: exact on `0`-variable or malformed words. -/
def cnfBaseDecide (xs : Word) : Bool :=
  let nW := fstWord xs
  let clsW := sndWord xs
  (pairWord nW clsW == xs) && nW.isEmpty && wordToBool (evalCNFRaw (pairWord clsW []))

/-- Polynomial-time single-variable child map `var 0 := b` for `cnfSatLang` (identity on base words). -/
def cnfChild (b : Bool) (xs : Word) : Word :=
  if cnfIsBase xs then xs else pairWord (fstWord xs).tail (substCNFRaw b (sndWord xs))

private theorem mapM_decodeClause_encodeClause (cls : List Clause) :
    List.mapM decodeClause (cls.map encodeClause) = some cls := by
  induction cls with
  | nil => rfl
  | cons cl rest ih => simp [List.mapM_cons, ih]

private theorem cnfIsBase_iff_rank_zero (x : Word) : cnfIsBase x = true ↔ cnfRank x = 0 := by
  unfold cnfIsBase cnfRank
  cases hd : decodeCNF x with
  | none =>
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false', iff_true]
      by_cases hp : (pairWord (fstWord x) (sndWord x) == x) = true
      · by_cases ht : isTallyWord (fstWord x) = true
        · by_cases hne : (fstWord x).isEmpty = true
          · exact Or.inl (Or.inr hne)
          · right
            rw [evalCNFRaw_spec]
            cases hcl : (decodeWordList (sndWord x)).bind (List.mapM decodeClause) with
            | none => rfl
            | some cls =>
                have hpair : pairWord (fstWord x) (sndWord x) = x := beq_iff_eq.mp hp
                have hdec : decodeCNF x = some ((fstWord x).length, cls) := by
                  unfold decodeCNF
                  have hu : unpairWord x = some (fstWord x, sndWord x) := by
                    conv_lhs => rw [← hpair]; exact unpairWord_pairWord _ _
                  rw [hu]; simp only [ht, ↓reduceIte]
                  cases hdw : decodeWordList (sndWord x) with
                  | none => rw [hdw] at hcl; cases hcl
                  | some clWs => rw [hdw] at hcl; simp only [Option.bind_some] at hcl ⊢; rw [hcl]; rfl
                rw [hdec] at hd; cases hd
        · exact Or.inl (Or.inl (Or.inr (Bool.eq_false_iff.mpr ht)))
      · exact Or.inl (Or.inl (Or.inl (Bool.eq_false_iff.mpr hp)))
  | some nc =>
      rcases nc with ⟨n, cls⟩
      rw [decodeCNF_sound hd]
      simp only [encodeCNF, fstWord_pairWord, sndWord_pairWord, beq_self_eq_true,
        isTallyWord_tallyWord, evalCNFRaw_spec, decodeWordList_encodeWordList, Option.bind_some,
        mapM_decodeClause_encodeClause]
      cases n with
      | zero => simp [tallyWord]
      | succ k => simp [tallyWord, List.replicate_succ]

private theorem cnfChild_encodeCNF_succ (b : Bool) (k : Nat) (cls : List Clause) :
    cnfChild b (encodeCNF (k + 1) cls) = encodeCNF k (substCNFRev b cls) := by
  have hnb : cnfIsBase (encodeCNF (k + 1) cls) = false := by
    rw [Bool.eq_false_iff]
    intro h
    have hr := (cnfIsBase_iff_rank_zero _).mp h
    simp [cnfRank] at hr
  unfold cnfChild
  rw [hnb]
  simp only [Bool.false_eq_true, ↓reduceIte, encodeCNF, fstWord_pairWord, sndWord_pairWord,
    tallyWord, List.replicate_succ, List.tail_cons, substCNFRaw_encodeClauses]

/-- Concrete disjunctive self-reducibility of `cnfSatLang` (`SAT`). -/
def cnfSatLang_disjSelfReducible : DisjSelfReducible cnfSatLang where
  rank := cnfRank
  left := cnfChild false
  right := cnfChild true
  isBase := cnfIsBase
  baseDecide := cnfBaseDecide
  left_poly := by
    have hBase : InP cnfIsBase := by
      have hnW := polyTimeFn_fst polyTimeFn_id
      have hclsW := polyTimeFn_snd polyTimeFn_id
      have h1 := polyTimeFn_eqWord (polyTimeFn_pair hnW hclsW) polyTimeFn_id
      have h2 := polyTimeFn_isTally hnW
      have h3 := polyTimeFn_notBool (polyTimeFn_isNil hnW)
      have h4 := polyTimeFn_notBool (polyTimeFn_isNil
        (polyTimeFn_comp polyTimeFn_evalCNFRaw (polyTimeFn_pair hclsW (polyTimeFn_const []))))
      exact polyTimeFn_notBool (polyTimeFn_andBool (polyTimeFn_andBool (polyTimeFn_andBool h1 h2) h3) h4)
    have hStep := polyTimeFn_pair (polyTimeFn_tailW (polyTimeFn_fst polyTimeFn_id))
      (polyTimeFn_comp (polyTimeFn_substCNFRaw false) (polyTimeFn_snd polyTimeFn_id))
    have h := polyTimeFn_ite hBase polyTimeFn_id hStep
    have heq : (fun x => if wordToBool [cnfIsBase x] then x else
        pairWord (fstWord x).tail (substCNFRaw false (sndWord x))) = cnfChild false := by
      funext x; unfold cnfChild; cases cnfIsBase x <;> rfl
    rwa [heq] at h
  right_poly := by
    have hBase : InP cnfIsBase := by
      have hnW := polyTimeFn_fst polyTimeFn_id
      have hclsW := polyTimeFn_snd polyTimeFn_id
      have h1 := polyTimeFn_eqWord (polyTimeFn_pair hnW hclsW) polyTimeFn_id
      have h2 := polyTimeFn_isTally hnW
      have h3 := polyTimeFn_notBool (polyTimeFn_isNil hnW)
      have h4 := polyTimeFn_notBool (polyTimeFn_isNil
        (polyTimeFn_comp polyTimeFn_evalCNFRaw (polyTimeFn_pair hclsW (polyTimeFn_const []))))
      exact polyTimeFn_notBool (polyTimeFn_andBool (polyTimeFn_andBool (polyTimeFn_andBool h1 h2) h3) h4)
    have hStep := polyTimeFn_pair (polyTimeFn_tailW (polyTimeFn_fst polyTimeFn_id))
      (polyTimeFn_comp (polyTimeFn_substCNFRaw true) (polyTimeFn_snd polyTimeFn_id))
    have h := polyTimeFn_ite hBase polyTimeFn_id hStep
    have heq : (fun x => if wordToBool [cnfIsBase x] then x else
        pairWord (fstWord x).tail (substCNFRaw true (sndWord x))) = cnfChild true := by
      funext x; unfold cnfChild; cases cnfIsBase x <;> rfl
    rwa [heq] at h
  isBase_inP := by
    have hnW := polyTimeFn_fst polyTimeFn_id
    have hclsW := polyTimeFn_snd polyTimeFn_id
    have h1 := polyTimeFn_eqWord (polyTimeFn_pair hnW hclsW) polyTimeFn_id
    have h2 := polyTimeFn_isTally hnW
    have h3 := polyTimeFn_notBool (polyTimeFn_isNil hnW)
    have h4 := polyTimeFn_notBool (polyTimeFn_isNil
      (polyTimeFn_comp polyTimeFn_evalCNFRaw (polyTimeFn_pair hclsW (polyTimeFn_const []))))
    exact polyTimeFn_notBool (polyTimeFn_andBool (polyTimeFn_andBool (polyTimeFn_andBool h1 h2) h3) h4)
  baseDecide_inP := by
    have hnW := polyTimeFn_fst polyTimeFn_id
    have hclsW := polyTimeFn_snd polyTimeFn_id
    have h1 := polyTimeFn_eqWord (polyTimeFn_pair hnW hclsW) polyTimeFn_id
    have h2 := polyTimeFn_isNil hnW
    have h3 := polyTimeFn_wordToBool
      (polyTimeFn_comp polyTimeFn_evalCNFRaw (polyTimeFn_pair hclsW (polyTimeFn_const [])))
    exact polyTimeFn_andBool (polyTimeFn_andBool h1 h2) h3
  rank_le := by
    intro x
    unfold cnfRank
    cases hd : decodeCNF x with
    | none => exact Nat.zero_le _
    | some nc =>
        rcases nc with ⟨n, cls⟩
        dsimp only
        have hlen := congrArg List.length (decodeCNF_sound hd)
        simp only [encodeCNF, pairWord_length, tallyWord_length] at hlen
        omega
  isBase_iff := cnfIsBase_iff_rank_zero
  base_correct := by
    intro x hrank
    unfold cnfBaseDecide cnfSatLang
    unfold cnfRank at hrank
    cases hd : decodeCNF x with
    | none =>
        rw [Bool.eq_false_iff]
        intro h
        simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
        obtain ⟨⟨hpair, hnil⟩, hev⟩ := h
        rw [evalCNFRaw_spec] at hev
        cases hcl : (decodeWordList (sndWord x)).bind (List.mapM decodeClause) with
        | none => rw [hcl] at hev; simp [wordToBool] at hev
        | some cls =>
            have hdec : decodeCNF x = some (0, cls) := by
              unfold decodeCNF
              have hu : unpairWord x = some (fstWord x, sndWord x) := by
                conv_lhs => rw [← hpair]; exact unpairWord_pairWord _ _
              rw [hu, hnil]
              simp only [isTallyWord, List.all_nil, ↓reduceIte, List.length_nil]
              cases hdw : decodeWordList (sndWord x) with
              | none => rw [hdw] at hcl; cases hcl
              | some clWs => rw [hdw] at hcl; simp only [Option.bind_some] at hcl ⊢; rw [hcl]; rfl
            rw [hdec] at hd; cases hd
    | some nc =>
        rcases nc with ⟨n, cls⟩
        simp only [hd] at hrank; subst hrank
        rw [decodeCNF_sound hd]
        simp only [encodeCNF, fstWord_pairWord, sndWord_pairWord, beq_self_eq_true,
          evalCNFRaw_spec, decodeWordList_encodeWordList, Option.bind_some,
          mapM_decodeClause_encodeClause, satCNF_zero, tallyWord, List.replicate_zero,
          List.isEmpty_nil, Bool.true_and]
        cases evalCNFWord [] cls <;> rfl
  step_disj := by
    intro x hpos
    unfold cnfRank at hpos
    cases hd : decodeCNF x with
    | none => simp [hd] at hpos
    | some nc =>
        rcases nc with ⟨n, cls⟩
        simp only [hd] at hpos
        cases n with
        | zero => omega
        | succ k =>
            rw [decodeCNF_sound hd, cnfChild_encodeCNF_succ, cnfChild_encodeCNF_succ]
            simp only [cnfSatLang_encodeCNF, satCNF_succ, satCNF_substCNFRev]
  rank_left_lt := by
    intro x hpos
    unfold cnfRank at hpos ⊢
    cases hd : decodeCNF x with
    | none => simp [hd] at hpos
    | some nc =>
        rcases nc with ⟨n, cls⟩
        simp only [hd] at hpos
        cases n with
        | zero => omega
        | succ k =>
            rw [decodeCNF_sound hd, cnfChild_encodeCNF_succ]
            simp only [decodeCNF_encodeCNF]; omega
  rank_right_lt := by
    intro x hpos
    unfold cnfRank at hpos ⊢
    cases hd : decodeCNF x with
    | none => simp [hd] at hpos
    | some nc =>
        rcases nc with ⟨n, cls⟩
        simp only [hd] at hpos
        cases n with
        | zero => omega
        | succ k =>
            rw [decodeCNF_sound hd, cnfChild_encodeCNF_succ]
            simp only [decodeCNF_encodeCNF]; omega
  len_left_le := by
    intro x
    cases hb : cnfIsBase x with
    | true => simp [cnfChild, hb]
    | false =>
        have hpos : 0 < cnfRank x := by
          by_contra h0
          have hr := (cnfIsBase_iff_rank_zero x).mpr (by omega)
          rw [hr] at hb; cases hb
        unfold cnfRank at hpos
        cases hd : decodeCNF x with
        | none => simp [hd] at hpos
        | some nc =>
            rcases nc with ⟨n, cls⟩; simp only [hd] at hpos
            cases n with
            | zero => omega
            | succ k =>
                rw [decodeCNF_sound hd, cnfChild_encodeCNF_succ, encodeCNF_substCNFRev_length]
                exact Nat.le_of_lt (encodeCNF_subst_length_lt false k cls)
  len_right_le := by
    intro x
    cases hb : cnfIsBase x with
    | true => simp [cnfChild, hb]
    | false =>
        have hpos : 0 < cnfRank x := by
          by_contra h0
          have hr := (cnfIsBase_iff_rank_zero x).mpr (by omega)
          rw [hr] at hb; cases hb
        unfold cnfRank at hpos
        cases hd : decodeCNF x with
        | none => simp [hd] at hpos
        | some nc =>
            rcases nc with ⟨n, cls⟩; simp only [hd] at hpos
            cases n with
            | zero => omega
            | succ k =>
                rw [decodeCNF_sound hd, cnfChild_encodeCNF_succ, encodeCNF_substCNFRev_length]
                exact Nat.le_of_lt (encodeCNF_subst_length_lt true k cls)

/-- Concrete conjunctive self-reducibility of `co-CNF-SAT` (`complLang cnfSatLang`). -/
def coCnfSatLang_conjSelfReducible : ConjSelfReducible (complLang cnfSatLang) :=
  cnfSatLang_disjSelfReducible.compl_conj

/-! ## Section 2: Berman's Exact Frontier-Deduplication Tree-Pruning Algorithm -/

/-- A polynomial-image filter for a reduction `f`: a polynomial-time predicate `keep` such that
any duplicate-free (`(F.map f).Nodup`) frontier `F` of words of length `≤ m` passing `keep` has
cardinality bounded by `cq * (m + 1) ^ dq`. -/
structure PolyImageFilter (f : Word → Word) (keep : Word → Bool) (cq dq : Nat) : Prop where
  -- `keep` is decidable in polynomial time.
  keep_inP : InP keep
  -- Polynomial cardinality bound on `f`-distinct frontiers passing `keep`.
  card_le : ∀ (m : Nat) (F : List Word),
    (∀ w ∈ F, w.length ≤ m ∧ keep w = true) → (F.map f).Nodup →
      F.length ≤ cq * (m + 1) ^ dq

/-- Any polynomial-time function `f` induces a `PolyImageFilter` with `keep w := isTallyWord (f w)`. -/
theorem polyImageFilter_of_tally {f : Word → Word} (hf : PolyTimeFn f) :
    ∃ cq dq : Nat, PolyImageFilter f (fun w => isTallyWord (f w)) cq dq := by
  obtain ⟨_, cf, df, _, _, _, hlenf⟩ := hf.exists_closed
  refine ⟨cf + 2, df + 1, polyTimeFn_isTally hf, fun m F hall hnd => ?_⟩
  have hlen_nd : (F.map (fun w => (f w).length)).Nodup := by
    have hinj : ∀ u ∈ F, ∀ v ∈ F, (f u).length = (f v).length → f u = f v := by
      intro u hu v hv heq
      rw [(isTallyWord_eq_true_iff (f u)).mp (hall u hu).2,
          (isTallyWord_eq_true_iff (f v)).mp (hall v hv).2, heq]
    have hFnd : F.Nodup := List.Nodup.of_map f hnd
    rw [List.nodup_map_iff_inj_on hFnd]
    intro u hu v hv hlen
    have hfuv := hinj u hu v hv hlen
    exact (List.nodup_map_iff_inj_on hFnd).mp hnd u hu v hv hfuv
  have hsub : ∀ k ∈ F.map (fun w => (f w).length),
      k ∈ List.range ((cf + 1) * (m + 1) ^ (df + 1) + 1) := by
    intro k hk
    rcases List.mem_map.mp hk with ⟨w, hw, rfl⟩
    have hwm := (hall w hw).1
    have hfw := hlenf w
    have hpow : (w.length + 1) ^ (df + 1) ≤ (m + 1) ^ (df + 1) :=
      Nat.pow_le_pow_left (by omega) _
    have hmul : (cf + 1) * (w.length + 1) ^ (df + 1) ≤ (cf + 1) * (m + 1) ^ (df + 1) :=
      Nat.mul_le_mul_left _ hpow
    rw [List.mem_range]; omega
  have hle := nodup_length_le_of_subset hlen_nd hsub
  simp only [List.length_map, List.length_range] at hle
  have hpos : 1 ≤ (m + 1) ^ (df + 1) := Nat.one_le_pow _ _ (Nat.succ_pos m)
  nlinarith

/-- Pure functional check: does any word `u ∈ acc` share the same `f`-image as `w`? -/
def hasSameImage (f : Word → Word) (y : Word) (acc : List Word) : Bool :=
  acc.any (fun u => f u == y)

/-- Pure Berman frontier insertion: keep `w` only if `keep w = true` and `f w` is not yet seen
in `acc`. -/
def bermanInsert (f : Word → Word) (keep : Word → Bool) (w : Word) (acc : List Word) : List Word :=
  if keep w && !hasSameImage f (f w) acc then w :: acc else acc

/-- One round of Berman's breadth-first frontier-deduplication tree-pruning algorithm:
base nodes are reinserted directly; non-base nodes are expanded into `left` and `right`,
dropping nodes failing `keep` and deduplicating by `f`-image. -/
def bermanRound {L : Lang} (d : DisjSelfReducible L) (f : Word → Word) (keep : Word → Bool)
    (F : List Word) : List Word :=
  F.foldl (fun acc φ =>
    if d.isBase φ then bermanInsert f keep φ acc
    else bermanInsert f keep (d.right φ) (bermanInsert f keep (d.left φ) acc)) []

/-- Full `k`-round Berman frontier-deduplication algorithm starting from `[x]` (filtered by `keep`). -/
def bermanPruneFrontier {L : Lang} (d : DisjSelfReducible L) (f : Word → Word)
    (keep : Word → Bool) (k : Nat) (x : Word) : List Word :=
  Nat.iterate (bermanRound d f keep) k (bermanInsert f keep x [])

/-- Berman's (1978) exact tree-pruning decision procedure: runs `x.length` rounds of frontier
deduplication and evaluates `d.baseDecide` disjunctively over the resulting base frontier. -/
def bermanPruneTree {L : Lang} (d : DisjSelfReducible L) (f : Word → Word)
    (keep : Word → Bool) (x : Word) : Bool :=
  (bermanPruneFrontier d f keep x.length x).any d.baseDecide

/-- `bermanInsert` preserves `(acc.map f).Nodup`. -/
theorem bermanInsert_nodup (f : Word → Word) (keep : Word → Bool) (w : Word) (acc : List Word)
    (hnd : (acc.map f).Nodup) : ((bermanInsert f keep w acc).map f).Nodup := by
  unfold bermanInsert
  split
  · next hcond =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, hnd⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨u, hu, heq⟩
      have hany : hasSameImage f (f w) acc = true :=
        List.any_eq_true.mpr ⟨u, hu, beq_iff_eq.mpr heq⟩
      rw [hany] at hcond; exact Bool.false_ne_true hcond.2.symm
  · exact hnd

/-- `bermanInsert` preserves membership invariants on `w` and `acc`. -/
theorem bermanInsert_mem_inv (f : Word → Word) (keep : Word → Bool) (P : Word → Prop)
    (w : Word) (acc : List Word)
    (hacc : ∀ u ∈ acc, P u) (hw : keep w = true → P w) :
    ∀ u ∈ bermanInsert f keep w acc, P u := by
  unfold bermanInsert
  split
  · next hcond =>
      simp only [Bool.and_eq_true] at hcond
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hmem
      · exact hw hcond.1
      · exact hacc u hmem
  · exact hacc

/-- Every element of `bermanInsert f keep w acc` satisfies `keep u = true` (assuming `acc` does). -/
theorem bermanInsert_keep (f : Word → Word) (keep : Word → Bool) (w : Word) (acc : List Word)
    (hacc : ∀ u ∈ acc, keep u = true) :
    ∀ u ∈ bermanInsert f keep w acc, keep u = true :=
  bermanInsert_mem_inv f keep (fun u => keep u = true) w acc hacc id

/-- Exact disjunctive invariance of `bermanInsert`: deduplicating colliding `f`-images and
dropping nodes with `keep w = false` preserves `F.any L` identically. -/
theorem bermanInsert_any_eq {L : Lang} (f : Word → Word) (keep : Word → Bool)
    (hresp : ∀ u v : Word, f u = f v → L u = L v)
    (hdrop : ∀ u : Word, keep u = false → L u = false)
    (w : Word) (acc : List Word) :
    (bermanInsert f keep w acc).any L = (L w || acc.any L) := by
  unfold bermanInsert
  cases hk : keep w with
  | false =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hdrop w hk, Bool.false_or]
  | true =>
      cases hs : hasSameImage f (f w) acc with
      | false =>
          simp [List.any_cons]
      | true =>
          simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨u, hu, heq⟩ := List.any_eq_true.mp hs
          have hLu : L u = L w := hresp u w (beq_iff_eq.mp heq)
          cases hLw : L w with
          | false => simp
          | true =>
              have haccT : acc.any L = true := List.any_eq_true.mpr ⟨u, hu, hLu.trans hLw⟩
              simp [haccT]

/-- Exact single-round invariants of `bermanRound`: preserves `F.any L`, `|φ| ≤ m`, `keep`,
`f`-uniqueness, and strictly decreases maximum rank from `r + 1` to `r` (or keeps `0` at `0`). -/
theorem bermanRound_invariants {L : Lang} (d : DisjSelfReducible L) (f : Word → Word)
    (keep : Word → Bool)
    (hresp : ∀ u v : Word, f u = f v → L u = L v)
    (hdrop : ∀ u : Word, keep u = false → L u = false)
    (m r : Nat) (F : List Word)
    (hlen : ∀ φ ∈ F, φ.length ≤ m)
    (hrank : ∀ φ ∈ F, d.rank φ ≤ r) :
    (bermanRound d f keep F).any L = F.any L ∧
    ((bermanRound d f keep F).map f).Nodup ∧
    (∀ ψ ∈ bermanRound d f keep F, ψ.length ≤ m ∧ keep ψ = true) ∧
    (∀ ψ ∈ bermanRound d f keep F, d.rank ψ ≤ r - 1) := by
  have hfold : ∀ (G acc : List Word),
      (∀ φ ∈ G, φ.length ≤ m) →
      (∀ φ ∈ G, d.rank φ ≤ r) →
      ((acc.map f).Nodup) →
      (∀ ψ ∈ acc, ψ.length ≤ m ∧ keep ψ = true) →
      (∀ ψ ∈ acc, d.rank ψ ≤ r - 1) →
      let out := G.foldl (fun a φ =>
        if d.isBase φ then bermanInsert f keep φ a
        else bermanInsert f keep (d.right φ) (bermanInsert f keep (d.left φ) a)) acc
      out.any L = (G.any L || acc.any L) ∧
      (out.map f).Nodup ∧
      (∀ ψ ∈ out, ψ.length ≤ m ∧ keep ψ = true) ∧
      (∀ ψ ∈ out, d.rank ψ ≤ r - 1) := by
    intro G
    induction G with
    | nil =>
        intro acc _ _ hnd hinv hr
        exact ⟨by simp, hnd, hinv, hr⟩
    | cons φ rest ih =>
        intro acc hlenG hrankG hnd hinv hr
        have hφ_len : φ.length ≤ m := hlenG φ List.mem_cons_self
        have hφ_rank : d.rank φ ≤ r := hrankG φ List.mem_cons_self
        have hrest_len : ∀ u ∈ rest, u.length ≤ m := fun u hu => hlenG u (List.mem_cons_of_mem φ hu)
        have hrest_rank : ∀ u ∈ rest, d.rank u ≤ r := fun u hu => hrankG u (List.mem_cons_of_mem φ hu)
        simp only [List.foldl_cons, List.any_cons]
        cases hb : d.isBase φ with
        | true =>
            simp only [↓reduceIte]
            have hr0 : d.rank φ = 0 := (d.isBase_iff φ).mp hb
            have h1 := ih (bermanInsert f keep φ acc) hrest_len hrest_rank
              (bermanInsert_nodup f keep φ acc hnd)
              (bermanInsert_mem_inv f keep (fun u => u.length ≤ m ∧ keep u = true) φ acc hinv
                (fun hk => ⟨hφ_len, hk⟩))
              (bermanInsert_mem_inv f keep (fun u => d.rank u ≤ r - 1) φ acc hr
                (fun _ => by omega))
            refine ⟨?_, h1.2.1, h1.2.2.1, h1.2.2.2⟩
            rw [h1.1, bermanInsert_any_eq f keep hresp hdrop φ acc]
            cases L φ <;> cases rest.any L <;> cases acc.any L <;> rfl
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hpos : 0 < d.rank φ := by
              by_contra h0
              have hr0 : d.rank φ = 0 := by omega
              rw [(d.isBase_iff φ).mpr hr0] at hb; cases hb
            have hL_len : (d.left φ).length ≤ m := le_trans (d.len_left_le φ) hφ_len
            have hR_len : (d.right φ).length ≤ m := le_trans (d.len_right_le φ) hφ_len
            have hL_rank : d.rank (d.left φ) ≤ r - 1 := by have := d.rank_left_lt φ hpos; omega
            have hR_rank : d.rank (d.right φ) ≤ r - 1 := by have := d.rank_right_lt φ hpos; omega
            let acc₁ := bermanInsert f keep (d.left φ) acc
            let acc₂ := bermanInsert f keep (d.right φ) acc₁
            have hnd₁ := bermanInsert_nodup f keep (d.left φ) acc hnd
            have hnd₂ := bermanInsert_nodup f keep (d.right φ) acc₁ hnd₁
            have hinv₁ := bermanInsert_mem_inv f keep (fun u => u.length ≤ m ∧ keep u = true)
              (d.left φ) acc hinv (fun hk => ⟨hL_len, hk⟩)
            have hinv₂ := bermanInsert_mem_inv f keep (fun u => u.length ≤ m ∧ keep u = true)
              (d.right φ) acc₁ hinv₁ (fun hk => ⟨hR_len, hk⟩)
            have hr₁ := bermanInsert_mem_inv f keep (fun u => d.rank u ≤ r - 1)
              (d.left φ) acc hr (fun _ => hL_rank)
            have hr₂ := bermanInsert_mem_inv f keep (fun u => d.rank u ≤ r - 1)
              (d.right φ) acc₁ hr₁ (fun _ => hR_rank)
            have h1 := ih acc₂ hrest_len hrest_rank hnd₂ hinv₂ hr₂
            refine ⟨?_, h1.2.1, h1.2.2.1, h1.2.2.2⟩
            rw [h1.1, bermanInsert_any_eq f keep hresp hdrop (d.right φ) acc₁,
              bermanInsert_any_eq f keep hresp hdrop (d.left φ) acc, d.step_disj φ hpos]
            cases L (d.left φ) <;> cases L (d.right φ) <;> cases rest.any L <;> cases acc.any L <;> rfl
  have hres := hfold F [] hlen hrank (by simp) (by simp) (by simp)
  simpa [bermanRound] using hres

/-- Exact multi-round invariants of `bermanPruneFrontier d f keep k x`: after `k` rounds,
`any L = L x`, every node has length `≤ |x|`, rank `≤ |x| - k`, passes `keep`, and `f`-images
are pairwise distinct. -/
theorem bermanPruneFrontier_invariants {L : Lang} (d : DisjSelfReducible L) (f : Word → Word)
    (keep : Word → Bool)
    (hresp : ∀ u v : Word, f u = f v → L u = L v)
    (hdrop : ∀ u : Word, keep u = false → L u = false)
    (x : Word) :
    ∀ k : Nat,
      let F := bermanPruneFrontier d f keep k x
      F.any L = L x ∧
      (F.map f).Nodup ∧
      (∀ ψ ∈ F, ψ.length ≤ x.length ∧ keep ψ = true) ∧
      (∀ ψ ∈ F, d.rank ψ ≤ x.length - k) := by
  intro k
  induction k with
  | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [bermanPruneFrontier, Function.iterate_zero, id_eq]
        simpa using bermanInsert_any_eq f keep hresp hdrop x []
      · exact bermanInsert_nodup f keep x [] (by simp)
      · exact bermanInsert_mem_inv f keep (fun u => u.length ≤ x.length ∧ keep u = true)
          x [] (by simp) (fun hk => ⟨Nat.le_refl _, hk⟩)
      · exact bermanInsert_mem_inv f keep (fun u => d.rank u ≤ x.length - 0)
          x [] (by simp) (fun _ => by simpa using d.rank_le x)
  | succ k ih =>
      rcases ih with ⟨hany, _, hinv, hr⟩
      have hstep := bermanRound_invariants d f keep hresp hdrop x.length (x.length - k)
        (bermanPruneFrontier d f keep k x) (fun φ hφ => (hinv φ hφ).1) hr
      have hsub : x.length - k - 1 = x.length - (k + 1) := by omega
      simp only [bermanPruneFrontier, Function.iterate_succ_apply']
      exact ⟨hstep.1.trans hany, hstep.2.1, hstep.2.2.1, fun ψ hψ => hsub ▸ hstep.2.2.2 ψ hψ⟩

/-- Exact correctness of Berman's tree-pruning algorithm: `bermanPruneTree d f keep x = L x`. -/
theorem bermanPruneTree_correct {L : Lang} (d : DisjSelfReducible L) (f : Word → Word)
    (keep : Word → Bool)
    (hresp : ∀ u v : Word, f u = f v → L u = L v)
    (hdrop : ∀ u : Word, keep u = false → L u = false)
    (x : Word) :
    bermanPruneTree d f keep x = L x := by
  have hinv := bermanPruneFrontier_invariants d f keep hresp hdrop x x.length
  unfold bermanPruneTree
  rw [← hinv.1]
  have hall : ∀ φ ∈ bermanPruneFrontier d f keep x.length x, d.baseDecide φ = L φ := by
    intro φ hφ
    have hr0 : d.rank φ = 0 := by have := hinv.2.2.2 φ hφ; omega
    exact d.base_correct φ hr0
  clear hinv
  generalize bermanPruneFrontier d f keep x.length x = F at hall ⊢
  induction F with
  | nil => rfl
  | cons φ rest ih =>
      simp only [List.any_cons, hall φ List.mem_cons_self,
        ih (fun u hu => hall u (List.mem_cons_of_mem φ hu))]

/-- Bit-length bound on an encoded word list whose entries all have length `≤ m`. -/
theorem encodeWordList_length_le_mul (ws : List Word) (m : Nat)
    (h : ∀ w ∈ ws, w.length ≤ m) :
    (encodeWordList ws).length ≤ ws.length * (2 * m + 1) := by
  induction ws with
  | nil => simp
  | cons w rest ih =>
      have hw := h w List.mem_cons_self
      have hr := ih (fun u hu => h u (List.mem_cons_of_mem w hu))
      simp only [encodeWordList_cons, pairWord_length, List.length_cons]
      have hdist : (rest.length + 1) * (2 * m + 1) = rest.length * (2 * m + 1) + (2 * m + 1) := by
        ring
      omega

/-- Polynomial-time encoded version of `hasSameImage f`. -/
def hasSameImageRaw (f : Word → Word) (z : Word) : Word :=
  let accW := sndWord z
  (listFoldRun (fun t =>
    let u := fstWord t
    let found := fstWord (sndWord t)
    let y' := fstWord (sndWord (sndWord t))
    [wordToBool found || (f u == y')]) z accW.length accW [false]).2

/-- `hasSameImageRaw f` is computable in polynomial time whenever `f` is `PolyTimeFn`. -/
theorem polyTimeFn_hasSameImageRaw {f : Word → Word} (hf : PolyTimeFn f) :
    PolyTimeFn (hasSameImageRaw f) := by
  have hu := polyTimeFn_fst polyTimeFn_id
  have hfound := polyTimeFn_fst (polyTimeFn_snd polyTimeFn_id)
  have hy := polyTimeFn_fst (polyTimeFn_snd (polyTimeFn_snd polyTimeFn_id))
  have hstep := polyTimeFn_orBool (polyTimeFn_wordToBool hfound)
    (polyTimeFn_eqWord (polyTimeFn_comp hf hu) hy)
  have hrun_le : ∀ x k cur acc, acc.length ≤ 1 →
      (listFoldRun (fun t =>
        [wordToBool (fstWord (sndWord t)) || (f (fstWord t) == fstWord (sndWord (sndWord t)))])
        x k cur acc).2.length ≤ 1 := by
    intro x k; induction k with
    | zero => intro _ _ h; exact h
    | succ k ih =>
        intro cur acc h; cases cur with
        | nil => exact h
        | cons c cs =>
            simp only [listFoldRun]; cases unpairWord (c :: cs) with
            | none => exact h | some q => exact ih q.2 _ (by simp)
  have hf' := polyTimeFn_listFold (polyTimeFn_snd polyTimeFn_id) (polyTimeFn_const [false])
    hstep 1 0 (fun x k _ => by simpa using hrun_le x k (sndWord x) [false] (by simp))
  have hs := polyTimeFn_snd hf'
  have heq : (fun x => sndWord
      (let res := listFoldRun (fun t =>
        [wordToBool (fstWord (sndWord t)) || (f (fstWord t) == fstWord (sndWord (sndWord t)))])
        x (sndWord x).length (sndWord x) [false]
       pairWord res.1 res.2)) = hasSameImageRaw f :=
    funext fun x => sndWord_pairWord _ _
  rwa [heq] at hs

/-- Exact specification of `hasSameImageRaw f` on encoded lists. -/
theorem hasSameImageRaw_spec (f : Word → Word) (y : Word) (acc : List Word) :
    hasSameImageRaw f (pairWord y (encodeWordList acc)) = [hasSameImage f y acc] := by
  have hfold : ∀ (l : List Word) (b : Bool),
      l.foldl (fun a u =>
        [wordToBool a || (f u == fstWord (pairWord y (encodeWordList acc)))]) [b] =
        [b || hasSameImage f y l] := by
    intro l; induction l with
    | nil => intro b; simp [hasSameImage]
    | cons u rest ih =>
        intro b
        rw [List.foldl_cons]
        have hst : [wordToBool [b] || (f u == fstWord (pairWord y (encodeWordList acc)))] =
            [b || (f u == y)] := by
          rw [fstWord_pairWord]; cases b <;> rfl
        rw [hst, ih]
        simp [hasSameImage, Bool.or_assoc]
  unfold hasSameImageRaw
  simp only [sndWord_pairWord]
  rw [listFoldRun_encodeWordList _ _ acc _ _ (list_length_le_encodeWordList acc)]
  simpa using hfold acc false

/-- Polynomial-time encoded version of `bermanInsert f keep`. -/
def bermanInsertRaw (f : Word → Word) (keep : Word → Bool) (z : Word) : Word :=
  let w := fstWord z
  let accW := sndWord z
  if keep w && !wordToBool (hasSameImageRaw f (pairWord (f w) accW)) then
    pairWord w accW
  else accW

/-- `bermanInsertRaw f keep` is computable in polynomial time. -/
theorem polyTimeFn_bermanInsertRaw {f : Word → Word} {keep : Word → Bool}
    (hf : PolyTimeFn f) (hkeep : InP keep) : PolyTimeFn (bermanInsertRaw f keep) := by
  have hw := polyTimeFn_fst polyTimeFn_id
  have hacc := polyTimeFn_snd polyTimeFn_id
  have hseen := polyTimeFn_wordToBool (polyTimeFn_comp (polyTimeFn_hasSameImageRaw hf)
    (polyTimeFn_pair (polyTimeFn_comp hf hw) hacc))
  have hkeep' : PolyTimeFn (fun z => [keep (fstWord z)]) := polyTimeFn_comp hkeep hw
  have hcond := polyTimeFn_andBool hkeep' (polyTimeFn_notBool hseen)
  have h := polyTimeFn_ite hcond (polyTimeFn_pair hw hacc) hacc
  have heq : (fun z => if wordToBool [keep (fstWord z) &&
        !wordToBool (hasSameImageRaw f (pairWord (f (fstWord z)) (sndWord z)))]
      then pairWord (fstWord z) (sndWord z) else sndWord z) = bermanInsertRaw f keep := by
    funext z; unfold bermanInsertRaw; dsimp only
    cases keep (fstWord z) <;> cases wordToBool (hasSameImageRaw f _) <;> simp [wordToBool]
  rwa [heq] at h

/-- Exact specification of `bermanInsertRaw f keep` on encoded lists. -/
theorem bermanInsertRaw_spec (f : Word → Word) (keep : Word → Bool) (w : Word) (acc : List Word) :
    bermanInsertRaw f keep (pairWord w (encodeWordList acc)) =
      encodeWordList (bermanInsert f keep w acc) := by
  unfold bermanInsertRaw bermanInsert
  simp only [fstWord_pairWord, sndWord_pairWord, hasSameImageRaw_spec]
  cases keep w <;> cases hasSameImage f (f w) acc <;> simp [wordToBool]

/-- Polynomial-time encoded version of one round `bermanRound d f keep`. -/
def bermanRoundRaw {L : Lang} (d : DisjSelfReducible L) (f : Word → Word)
    (keep : Word → Bool) (frontW : Word) : Word :=
  (listFoldRun (fun t =>
    let φ := fstWord t
    let accW := fstWord (sndWord t)
    if d.isBase φ then bermanInsertRaw f keep (pairWord φ accW)
    else bermanInsertRaw f keep (pairWord (d.right φ)
      (bermanInsertRaw f keep (pairWord (d.left φ) accW))))
    frontW frontW.length frontW []).2

/-- `bermanRoundRaw d f keep` is computable in polynomial time. -/
theorem polyTimeFn_bermanRoundRaw {L : Lang} (d : DisjSelfReducible L)
    {f : Word → Word} {keep : Word → Bool}
    (hf : PolyTimeFn f) (hkeep : InP keep) :
    PolyTimeFn (bermanRoundRaw d f keep) := by
  have hstepFn : PolyTimeFn (fun t =>
      if d.isBase (fstWord t) then
        bermanInsertRaw f keep (pairWord (fstWord t) (fstWord (sndWord t)))
      else
        bermanInsertRaw f keep (pairWord (d.right (fstWord t))
          (bermanInsertRaw f keep (pairWord (d.left (fstWord t)) (fstWord (sndWord t)))))) := by
    have hφ := polyTimeFn_fst polyTimeFn_id
    have hacc := polyTimeFn_fst (polyTimeFn_snd polyTimeFn_id)
    have hins := polyTimeFn_bermanInsertRaw hf hkeep
    have hT := polyTimeFn_comp hins (polyTimeFn_pair hφ hacc)
    have hL := polyTimeFn_comp hins (polyTimeFn_pair (polyTimeFn_comp d.left_poly hφ) hacc)
    have hF := polyTimeFn_comp hins (polyTimeFn_pair (polyTimeFn_comp d.right_poly hφ) hL)
    have h := polyTimeFn_ite (polyTimeFn_comp d.isBase_inP hφ) hT hF
    have heq : (fun t => if wordToBool [d.isBase (fstWord t)] then
        bermanInsertRaw f keep (pairWord (fstWord t) (fstWord (sndWord t)))
      else bermanInsertRaw f keep (pairWord (d.right (fstWord t))
        (bermanInsertRaw f keep (pairWord (d.left (fstWord t)) (fstWord (sndWord t)))))) =
      (fun t => if d.isBase (fstWord t) then
        bermanInsertRaw f keep (pairWord (fstWord t) (fstWord (sndWord t)))
      else bermanInsertRaw f keep (pairWord (d.right (fstWord t))
        (bermanInsertRaw f keep (pairWord (d.left (fstWord t)) (fstWord (sndWord t)))))) := by
      funext t; cases d.isBase (fstWord t) <;> rfl
    rwa [heq] at h
  have hins_grow : ∀ w acc, (bermanInsertRaw f keep (pairWord w acc)).length ≤
      acc.length + 2 * w.length + 1 := by
    intro w acc; unfold bermanInsertRaw; simp only [fstWord_pairWord, sndWord_pairWord]
    split
    · simp only [pairWord_length]; omega
    · omega
  have hrun_le : ∀ (x : Word) (k : Nat) (cur acc : Word), cur.length ≤ x.length →
      (listFoldRun (fun t =>
        if d.isBase (fstWord t) then
          bermanInsertRaw f keep (pairWord (fstWord t) (fstWord (sndWord t)))
        else
          bermanInsertRaw f keep (pairWord (d.right (fstWord t))
            (bermanInsertRaw f keep (pairWord (d.left (fstWord t)) (fstWord (sndWord t))))))
        x k cur acc).2.length ≤ acc.length + k * (4 * x.length + 2) := by
    intro x k; induction k with
    | zero => intro _ _ _; simp [listFoldRun]
    | succ k ih =>
        intro cur acc hcur; cases cur with
        | nil => simp [listFoldRun]
        | cons c cs =>
            simp only [listFoldRun]
            cases hu : unpairWord (c :: cs) with
            | none => simp
            | some p =>
                rcases p with ⟨w, rest⟩; dsimp only
                have hs := unpairWord_sound hu
                have hw_le : w.length ≤ x.length := by rw [hs, pairWord_length] at hcur; omega
                have hr_le : rest.length ≤ x.length := by rw [hs, pairWord_length] at hcur; omega
                have hstep_grow : (if d.isBase w then bermanInsertRaw f keep (pairWord w acc)
                    else bermanInsertRaw f keep (pairWord (d.right w)
                      (bermanInsertRaw f keep (pairWord (d.left w) acc)))).length ≤
                    acc.length + (4 * x.length + 2) := by
                  split
                  · have := hins_grow w acc; omega
                  · have h1 := hins_grow (d.left w) acc
                    have h2 := hins_grow (d.right w) (bermanInsertRaw f keep (pairWord (d.left w) acc))
                    have hL := d.len_left_le w
                    have hR := d.len_right_le w
                    omega
                have hnext := ih rest
                  (if d.isBase w then bermanInsertRaw f keep (pairWord w acc)
                   else bermanInsertRaw f keep (pairWord (d.right w)
                     (bermanInsertRaw f keep (pairWord (d.left w) acc)))) hr_le
                simp only [fstWord_pairWord, sndWord_pairWord]
                have hsucc : (k + 1) * (4 * x.length + 2) =
                    k * (4 * x.length + 2) + (4 * x.length + 2) := by ring
                omega
  have hfold := polyTimeFn_listFold polyTimeFn_id (polyTimeFn_const []) hstepFn 4 2 (fun x k hk => by
    have h1 := hrun_le x k x [] (Nat.le_refl _)
    simp only [List.length_nil, Nat.zero_add] at h1
    have hmul : k * (4 * x.length + 2) ≤ (x.length + 1) * (4 * (x.length + 1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hrw : (x.length + 1) * (4 * (x.length + 1)) = 4 * (x.length + 1) ^ 2 := by ring
    omega)
  have hs := polyTimeFn_snd hfold
  have heq : (fun x => sndWord
      (let res := listFoldRun (fun t =>
        if d.isBase (fstWord t) then
          bermanInsertRaw f keep (pairWord (fstWord t) (fstWord (sndWord t)))
        else
          bermanInsertRaw f keep (pairWord (d.right (fstWord t))
            (bermanInsertRaw f keep (pairWord (d.left (fstWord t)) (fstWord (sndWord t))))))
        x x.length x []
       pairWord res.1 res.2)) = bermanRoundRaw d f keep :=
    funext fun x => sndWord_pairWord _ _
  rwa [heq] at hs

/-- Exact specification of `bermanRoundRaw` on encoded frontier lists. -/
theorem bermanRoundRaw_spec {L : Lang} (d : DisjSelfReducible L) (f : Word → Word)
    (keep : Word → Bool) (F : List Word) :
    bermanRoundRaw d f keep (encodeWordList F) = encodeWordList (bermanRound d f keep F) := by
  have hfold : ∀ (G acc : List Word),
      G.foldl (fun a φ =>
        if d.isBase φ then bermanInsertRaw f keep (pairWord φ a)
        else bermanInsertRaw f keep (pairWord (d.right φ)
          (bermanInsertRaw f keep (pairWord (d.left φ) a)))) (encodeWordList acc) =
      encodeWordList (G.foldl (fun a φ =>
        if d.isBase φ then bermanInsert f keep φ a
        else bermanInsert f keep (d.right φ) (bermanInsert f keep (d.left φ) a)) acc) := by
    intro G; induction G with
    | nil => intro acc; rfl
    | cons φ rest ih =>
        intro acc
        simp only [List.foldl_cons]
        split
        · rw [bermanInsertRaw_spec, ih]
        · rw [bermanInsertRaw_spec, bermanInsertRaw_spec, ih]
  unfold bermanRoundRaw bermanRound
  rw [listFoldRun_encodeWordList _ _ F _ _ (list_length_le_encodeWordList F)]
  have hfun : (fun a φ =>
      if d.isBase (fstWord (pairWord φ (pairWord a (encodeWordList F)))) then
        bermanInsertRaw f keep (pairWord (fstWord (pairWord φ (pairWord a (encodeWordList F))))
          (fstWord (sndWord (pairWord φ (pairWord a (encodeWordList F))))))
      else bermanInsertRaw f keep (pairWord (d.right (fstWord (pairWord φ (pairWord a (encodeWordList F)))))
        (bermanInsertRaw f keep (pairWord (d.left (fstWord (pairWord φ (pairWord a (encodeWordList F)))))
          (fstWord (sndWord (pairWord φ (pairWord a (encodeWordList F))))))))) =
      (fun a φ =>
        if d.isBase φ then bermanInsertRaw f keep (pairWord φ a)
        else bermanInsertRaw f keep (pairWord (d.right φ)
          (bermanInsertRaw f keep (pairWord (d.left φ) a)))) := by
    funext a φ; simp only [fstWord_pairWord, sndWord_pairWord]
  dsimp only; rw [hfun]
  exact hfold F []

/-- **Berman (1978) General Polynomial-Image Self-Reducibility Theorem:**
Any disjunctively self-reducible language `L` admitting a `PolyTimeFn` `f` that respects `L` and
has a `PolyImageFilter` (`keep = false → L = false`) belongs to concrete `InP`. -/
theorem berman78_disjSelfRed_polyImage_inP {L : Lang} (d : DisjSelfReducible L)
    (f : Word → Word) (keep : Word → Bool) (cq dq : Nat)
    (hf : PolyTimeFn f) (hfilt : PolyImageFilter f keep cq dq)
    (hresp : ∀ u v : Word, f u = f v → L u = L v)
    (hdrop : ∀ u : Word, keep u = false → L u = false) :
    InP L := by
  have hinit : PolyTimeFn (fun x => bermanInsertRaw f keep (pairWord x [])) :=
    polyTimeFn_comp (polyTimeFn_bermanInsertRaw hf hfilt.keep_inP)
      (polyTimeFn_pair polyTimeFn_id (polyTimeFn_const []))
  have hstep : PolyTimeFn (fun t => bermanRoundRaw d f keep (fstWord (sndWord t))) :=
    polyTimeFn_comp (polyTimeFn_bermanRoundRaw d hf hfilt.keep_inP)
      (polyTimeFn_fst (polyTimeFn_snd polyTimeFn_id))
  have hfold_spec : ∀ (x : Word) (bs : Word),
      foldBitsWith (fun t => bermanRoundRaw d f keep (fstWord (sndWord t))) x bs
        (bermanInsertRaw f keep (pairWord x [])) =
        encodeWordList (bermanPruneFrontier d f keep bs.length x) := by
    intro x bs
    have hgen : ∀ (l : Word) (k : Nat),
        foldBitsWith (fun t => bermanRoundRaw d f keep (fstWord (sndWord t))) x l
          (encodeWordList (bermanPruneFrontier d f keep k x)) =
          encodeWordList (bermanPruneFrontier d f keep (k + l.length) x) := by
      intro l; induction l with
      | nil => intro k; simp [foldBitsWith]
      | cons _ tl ih =>
          intro k
          simp only [foldBitsWith, fstWord_pairWord, sndWord_pairWord, bermanRoundRaw_spec,
            List.length_cons]
          have h1 : bermanRound d f keep (bermanPruneFrontier d f keep k x) =
              bermanPruneFrontier d f keep (k + 1) x := by
            simp [bermanPruneFrontier, Function.iterate_succ_apply']
          rw [h1, ih (k + 1), show k + 1 + tl.length = k + (tl.length + 1) by omega]
    have h0 : bermanInsertRaw f keep (pairWord x []) =
        encodeWordList (bermanPruneFrontier d f keep 0 x) := by
      simpa [bermanPruneFrontier] using bermanInsertRaw_spec f keep x []
    rw [h0, hgen bs 0, Nat.zero_add]
  have hfront_poly : PolyTimeFn (fun x => encodeWordList (bermanPruneFrontier d f keep x.length x)) := by
    have hfb := polyTimeFn_foldBits polyTimeFn_id hinit hstep (2 * cq + 2) (dq + 1) (fun x k hk => by
      rw [hfold_spec, List.length_take, Nat.min_eq_left hk]
      have hinv := bermanPruneFrontier_invariants d f keep hresp hdrop x k
      have hcard := hfilt.card_le x.length (bermanPruneFrontier d f keep k x) hinv.2.2.1 hinv.2.1
      have hlen := encodeWordList_length_le_mul (bermanPruneFrontier d f keep k x) x.length
        (fun ψ hψ => (hinv.2.2.1 ψ hψ).1)
      have hmul : (bermanPruneFrontier d f keep k x).length * (2 * x.length + 1) ≤
          (cq * (x.length + 1) ^ dq) * (2 * (x.length + 1)) :=
        Nat.mul_le_mul hcard (by omega)
      have hpos : 1 ≤ (x.length + 1) ^ (dq + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hrw : (cq * (x.length + 1) ^ dq) * (2 * (x.length + 1)) =
          (2 * cq) * (x.length + 1) ^ (dq + 1) := by rw [pow_succ]; ring
      nlinarith)
    have heq : (fun x => foldBitsWith (fun t => bermanRoundRaw d f keep (fstWord (sndWord t)))
        x x (bermanInsertRaw f keep (pairWord x []))) =
        fun x => encodeWordList (bermanPruneFrontier d f keep x.length x) :=
      funext fun x => hfold_spec x x
    rwa [heq] at hfb
  -- Evaluate `d.baseDecide` disjunctively over the final base frontier in polynomial time.
  have heval_step : PolyTimeFn (fun t => [wordToBool (fstWord (sndWord t)) || d.baseDecide (fstWord t)]) :=
    polyTimeFn_orBool (polyTimeFn_wordToBool (polyTimeFn_fst (polyTimeFn_snd polyTimeFn_id)))
      (polyTimeFn_comp d.baseDecide_inP (polyTimeFn_fst polyTimeFn_id))
  have hrun_le : ∀ x k cur acc, acc.length ≤ 1 →
      (listFoldRun (fun t => [wordToBool (fstWord (sndWord t)) || d.baseDecide (fstWord t)])
        x k cur acc).2.length ≤ 1 := by
    intro x k; induction k with
    | zero => intro _ _ h; exact h
    | succ k ih =>
        intro cur acc h; cases cur with
        | nil => exact h
        | cons c cs =>
            simp only [listFoldRun]; cases unpairWord (c :: cs) with
            | none => exact h | some q => exact ih q.2 _ (by simp)
  have heval_poly := polyTimeFn_snd (polyTimeFn_listFold hfront_poly (polyTimeFn_const [false])
    heval_step 1 0 (fun x k _ => by
      simpa using hrun_le x k (encodeWordList (bermanPruneFrontier d f keep x.length x)) [false] (by simp)))
  have hfold_any : ∀ (F : List Word) (b : Bool),
      F.foldl (fun a φ => [wordToBool a || d.baseDecide φ]) [b] = [b || F.any d.baseDecide] := by
    intro F; induction F with
    | nil => intro b; simp
    | cons φ rest ih =>
        intro b
        rw [List.foldl_cons]
        have hst : [wordToBool [b] || d.baseDecide φ] = [b || d.baseDecide φ] := by cases b <;> rfl
        rw [hst, ih]
        simp [Bool.or_assoc]
  have hfinal : (fun x => sndWord
      (let res := listFoldRun (fun t => [wordToBool (fstWord (sndWord t)) || d.baseDecide (fstWord t)])
        x (encodeWordList (bermanPruneFrontier d f keep x.length x)).length
        (encodeWordList (bermanPruneFrontier d f keep x.length x)) [false]
      pairWord res.1 res.2)) = fun x => [L x] := by
    funext x
    simp only [sndWord_pairWord]
    rw [listFoldRun_encodeWordList _ _ _ _ _ (list_length_le_encodeWordList _)]
    dsimp only
    have hfun : (fun a φ =>
        [wordToBool (fstWord (sndWord (pairWord φ (pairWord a x)))) ||
          d.baseDecide (fstWord (pairWord φ (pairWord a x)))]) =
        fun a φ => [wordToBool a || d.baseDecide φ] := by
      funext a φ; simp only [fstWord_pairWord, sndWord_pairWord]
    rw [hfun, hfold_any, Bool.false_or]
    exact congrArg (fun b => [b]) (bermanPruneTree_correct d f keep hresp hdrop x)
  rwa [hfinal] at heval_poly

/-- **Berman (1978) Flagship Theorem 1A (`berman78_disjSelfRed_redM_tally_inP`):**
If a disjunctively self-reducible language `L` is `≤_m^p`-reducible to a tally set `T ⊆ 1^*`,
then `L ∈ InP`. -/
theorem berman78_disjSelfRed_redM_tally_inP {L T : Lang}
    (d : DisjSelfReducible L) (hT : IsTally T) (hred : RedM L T) : InP L := by
  rcases hred with ⟨f, hf, hfeq⟩
  obtain ⟨cq, dq, hfilt⟩ := polyImageFilter_of_tally hf
  exact berman78_disjSelfRed_polyImage_inP d f (fun w => isTallyWord (f w)) cq dq hf hfilt
    (fun u v huv => by rw [hfeq u, hfeq v, huv])
    (fun u hu => by
      rw [hfeq u]
      cases hTu : T (f u) with
      | false => rfl
      | true => exact absurd (hT (f u) hTu) (by rw [hu]; decide))

/-- **Berman (1978) Flagship Theorem 1B (`berman78_cnfSat_redM_tally_inP`):**
If concrete `CNF-SAT` (`cnfSatLang`) is `≤_m^p`-reducible to a tally set `T ⊆ 1^*`, then
`cnfSatLang ∈ InP`. -/
theorem berman78_cnfSat_redM_tally_inP {T : Lang}
    (hT : IsTally T) (hred : RedM cnfSatLang T) : InP cnfSatLang :=
  berman78_disjSelfRed_redM_tally_inP cnfSatLang_disjSelfReducible hT hred

/-- **Berman (1978) Flagship Theorem 1C (`berman78_np_collapse_of_sat_redM_tally`):**
If `SAT` (or any disjunctively self-reducible `NP`-hard language) reduces via `≤_m^p` to a tally
language `T`, then every language `≤_m^p`-reducible to `SAT` lies in `InP` (collapsing `NP` to
`P`). -/
theorem berman78_np_collapse_of_sat_redM_tally {T : Lang}
    (hT : IsTally T) (hred : RedM cnfSatLang T) :
    InP cnfSatLang ∧
    (∀ A : Lang, RedM A cnfSatLang → InP A) ∧
    (IsMHard InNP cnfSatLang → ∀ A : Lang, InNP A → InP A) := by
  have hP := berman78_cnfSat_redM_tally_inP hT hred
  exact ⟨hP, fun A hA => redM_inP_closed hA hP, fun hHard A hA => redM_inP_closed (hHard A hA) hP⟩

/-! ## Section 3: Conjunctive Self-Reducibility & Fortune (1979) Unified Companion -/

/-- **Berman (1978) + Fortune (1979) Unified Conjunctive Collapse Theorem:**
If a conjunctively self-reducible language `L` is `≤_m^p`-reducible to a tally set `T`, then
`L ∈ InP`. Proved cleanly by observing that `L` reduces to `T` implies `Lᶜ` is disjunctively
self-reducible with a `PolyTimeFn` `f` where non-tally outputs force `Lᶜ = true` (handled via
direct dual frontier deduplication where any non-tally frontier node immediately forces `L = false`). -/
theorem berman78_conjSelfRed_redM_tally_inP {L T : Lang}
    (c : ConjSelfReducible L) (hT : IsTally T) (hred : RedM L T) : InP L := by
  rcases hred with ⟨f, hf, hfeq⟩
  obtain ⟨cq, dq, hfilt⟩ := polyImageFilter_of_tally hf
  -- Frontier representation for conjunctive tree pruning:
  -- `Option (List Word)` encoded as `[]` (short-circuit `false`: a non-tally node was found) or
  -- `true :: encodeWordList F` (active frontier `F` where every `φ ∈ F` has `isTallyWord (f φ)`).
  let keep : Word → Bool := fun w => isTallyWord (f w)
  let insOpt : Word → Option (List Word) → Option (List Word) := fun w o =>
    match o with
    | none => none
    | some acc =>
        if keep w then
          if hasSameImage f (f w) acc then some acc else some (w :: acc)
        else none
  let roundOpt : Option (List Word) → Option (List Word) := fun o =>
    match o with
    | none => none
    | some F =>
        F.foldl (fun a φ =>
          if c.isBase φ then insOpt φ a
          else insOpt (c.right φ) (insOpt (c.left φ) a)) (some [])
  let evalOpt : Option (List Word) → Bool := fun o =>
    match o with
    | none => false
    | some F => F.all L
  have hins_eval : ∀ w o, evalOpt (insOpt w o) = (L w && evalOpt o) := by
    intro w o
    cases o with
    | none => simp [insOpt, evalOpt]
    | some acc =>
        simp only [insOpt, evalOpt]
        cases hk : keep w with
        | false =>
            have hLw : L w = false := by
              rw [hfeq w]
              cases hTw : T (f w) with
              | false => rfl
              | true =>
                  have ht := hT (f w) hTw
                  have hf_keep : isTallyWord (f w) = false := hk
                  rw [hf_keep] at ht; cases ht
            simp [hLw]
        | true =>
            cases hs : hasSameImage f (f w) acc with
            | false => simp [List.all_cons]
            | true =>
                simp only [↓reduceIte]
                obtain ⟨u, hu, heq⟩ := List.any_eq_true.mp hs
                have hLu : L u = L w := by rw [hfeq u, hfeq w, beq_iff_eq.mp heq]
                cases hLw : L w with
                | true => simp
                | false =>
                    have haccF : acc.all L = false := by
                      rw [Bool.eq_false_iff]; intro hall
                      have := List.all_eq_true.mp hall u hu
                      rw [hLu, hLw] at this; cases this
                    simp [haccF]
  have hins_inv : ∀ (P : Word → Prop) (w : Word) (o : Option (List Word)),
      (∀ F, o = some F → (F.map f).Nodup ∧ ∀ u ∈ F, P u ∧ keep u = true) →
      (keep w = true → P w) →
      ∀ F', insOpt w o = some F' → (F'.map f).Nodup ∧ ∀ u ∈ F', P u ∧ keep u = true := by
    intro P w o ho hw F' hF'
    cases o with
    | none => simp [insOpt] at hF'
    | some acc =>
        obtain ⟨hnd, hall⟩ := ho acc rfl
        simp only [insOpt] at hF'
        cases hk : keep w with
        | false => rw [hk] at hF'; simp at hF'
        | true =>
            rw [hk] at hF'; simp only [↓reduceIte] at hF'
            cases hs : hasSameImage f (f w) acc with
            | true =>
                rw [hs] at hF'; simp only [↓reduceIte, Option.some.injEq] at hF'; subst hF'
                exact ⟨hnd, hall⟩
            | false =>
                rw [hs] at hF'; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hF'
                subst hF'
                refine ⟨?_, ?_⟩
                · simp only [List.map_cons, List.nodup_cons]
                  refine ⟨fun hmem => ?_, hnd⟩
                  rcases List.mem_map.mp hmem with ⟨u, hu, heq⟩
                  have hany : hasSameImage f (f w) acc = true :=
                    List.any_eq_true.mpr ⟨u, hu, beq_iff_eq.mpr heq⟩
                  rw [hany] at hs; cases hs
                · intro u hu
                  rcases List.mem_cons.mp hu with rfl | hmem
                  · exact ⟨hw hk, hk⟩
                  · exact hall u hmem
  have hround_inv : ∀ (m r : Nat) (o : Option (List Word)),
      (∀ F, o = some F → ∀ φ ∈ F, φ.length ≤ m ∧ c.rank φ ≤ r) →
      evalOpt (roundOpt o) = evalOpt o ∧
      ∀ F', roundOpt o = some F' →
        (F'.map f).Nodup ∧ ∀ ψ ∈ F', (ψ.length ≤ m ∧ c.rank ψ ≤ r - 1) ∧ keep ψ = true := by
    intro m r o ho
    cases o with
    | none => exact ⟨rfl, fun _ h => by simp [roundOpt] at h⟩
    | some F =>
        have hfold : ∀ (G : List Word) (acc : Option (List Word)),
            (∀ φ ∈ G, φ.length ≤ m ∧ c.rank φ ≤ r) →
            (∀ A, acc = some A → (A.map f).Nodup ∧
              ∀ ψ ∈ A, (ψ.length ≤ m ∧ c.rank ψ ≤ r - 1) ∧ keep ψ = true) →
            let out := G.foldl (fun a φ =>
              if c.isBase φ then insOpt φ a else insOpt (c.right φ) (insOpt (c.left φ) a)) acc
            evalOpt out = (G.all L && evalOpt acc) ∧
            ∀ F', out = some F' → (F'.map f).Nodup ∧
              ∀ ψ ∈ F', (ψ.length ≤ m ∧ c.rank ψ ≤ r - 1) ∧ keep ψ = true := by
          intro G; induction G with
          | nil => intro acc _ hacc; exact ⟨by simp, hacc⟩
          | cons φ rest ih =>
              intro acc hG hacc
              have hφ := hG φ List.mem_cons_self
              have hrest : ∀ u ∈ rest, u.length ≤ m ∧ c.rank u ≤ r :=
                fun u hu => hG u (List.mem_cons_of_mem φ hu)
              simp only [List.foldl_cons, List.all_cons]
              cases hb : c.isBase φ with
              | true =>
                  simp only [↓reduceIte]
                  have hr0 : c.rank φ = 0 := (c.isBase_iff φ).mp hb
                  have h1 := ih (insOpt φ acc) hrest
                    (hins_inv (fun u => u.length ≤ m ∧ c.rank u ≤ r - 1) φ acc hacc
                      (fun _ => ⟨hφ.1, by omega⟩))
                  refine ⟨?_, h1.2⟩
                  rw [h1.1, hins_eval]
                  cases L φ <;> cases rest.all L <;> cases evalOpt acc <;> rfl
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hpos : 0 < c.rank φ := by
                    by_contra h0; have hr0 : c.rank φ = 0 := by omega
                    rw [(c.isBase_iff φ).mpr hr0] at hb; cases hb
                  have hL_inv : (c.left φ).length ≤ m ∧ c.rank (c.left φ) ≤ r - 1 :=
                    ⟨le_trans (c.len_left_le φ) hφ.1, by have := c.rank_left_lt φ hpos; omega⟩
                  have hR_inv : (c.right φ).length ≤ m ∧ c.rank (c.right φ) ≤ r - 1 :=
                    ⟨le_trans (c.len_right_le φ) hφ.1, by have := c.rank_right_lt φ hpos; omega⟩
                  have hacc₁ := hins_inv (fun u => u.length ≤ m ∧ c.rank u ≤ r - 1) (c.left φ) acc
                    hacc (fun _ => hL_inv)
                  have hacc₂ := hins_inv (fun u => u.length ≤ m ∧ c.rank u ≤ r - 1) (c.right φ)
                    (insOpt (c.left φ) acc) hacc₁ (fun _ => hR_inv)
                  have h1 := ih (insOpt (c.right φ) (insOpt (c.left φ) acc)) hrest hacc₂
                  refine ⟨?_, h1.2⟩
                  rw [h1.1, hins_eval, hins_eval, c.step_conj φ hpos]
                  cases L (c.left φ) <;> cases L (c.right φ) <;> cases rest.all L <;>
                    cases evalOpt acc <;> rfl
        have hres := hfold F (some []) (ho F rfl) (fun A hA => by
          injection hA with hA; subst hA; simp)
        exact ⟨by simpa [roundOpt, evalOpt] using hres.1, hres.2⟩
  -- Encode `Option (List Word)` as `[]` for `none` and `true :: encodeWordList F` for `some F`.
  let encOpt : Option (List Word) → Word
    | none => []
    | some F => true :: encodeWordList F
  let insOptRaw : Word → Word := fun z =>
    let w := fstWord z
    let oW := sndWord z
    if oW.isEmpty then []
    else if keep w then
      let accW := oW.tail
      if wordToBool (hasSameImageRaw f (pairWord (f w) accW)) then oW
      else true :: pairWord w accW
    else []
  have hinsOptRaw_poly : PolyTimeFn insOptRaw := by
    have hw := polyTimeFn_fst polyTimeFn_id
    have ho := polyTimeFn_snd polyTimeFn_id
    have hacc := polyTimeFn_tailW ho
    have hseen := polyTimeFn_wordToBool (polyTimeFn_comp (polyTimeFn_hasSameImageRaw hf)
      (polyTimeFn_pair (polyTimeFn_comp hf hw) hacc))
    have hkeepW := polyTimeFn_comp hfilt.keep_inP hw
    have hbody := polyTimeFn_ite hseen ho (polyTimeFn_consBit true (polyTimeFn_pair hw hacc))
    have h := polyTimeFn_ite (polyTimeFn_isNil ho) (polyTimeFn_const [])
      (polyTimeFn_ite hkeepW hbody (polyTimeFn_const []))
    have heq : (fun z => if wordToBool [(sndWord z).isEmpty] then []
        else if wordToBool [keep (fstWord z)] then
          if wordToBool [wordToBool (hasSameImageRaw f (pairWord (f (fstWord z)) (sndWord z).tail))]
          then sndWord z else true :: pairWord (fstWord z) (sndWord z).tail
        else []) = insOptRaw := by
      funext z; unfold insOptRaw; dsimp only
      cases (sndWord z).isEmpty <;> cases keep (fstWord z) <;>
        cases wordToBool (hasSameImageRaw f _) <;> simp [wordToBool]
    rwa [heq] at h
  have hinsOptRaw_spec : ∀ w o, insOptRaw (pairWord w (encOpt o)) = encOpt (insOpt w o) := by
    intro w o
    cases o with
    | none => simp [insOptRaw, encOpt, insOpt]
    | some acc =>
        simp only [insOptRaw, encOpt, insOpt, fstWord_pairWord, sndWord_pairWord,
          List.isEmpty_cons, List.tail_cons, Bool.false_eq_true, ↓reduceIte,
          hasSameImageRaw_spec]
        cases keep w with
        | false => rfl
        | true =>
            simp only [↓reduceIte]
            cases hasSameImage f (f w) acc <;> rfl
  let roundStep : Word → Word := fun t =>
    let φ := fstWord t
    let accW := fstWord (sndWord t)
    if c.isBase φ then insOptRaw (pairWord φ accW)
    else insOptRaw (pairWord (c.right φ) (insOptRaw (pairWord (c.left φ) accW)))
  have hroundStep_poly : PolyTimeFn roundStep := by
    have hφ := polyTimeFn_fst polyTimeFn_id
    have hacc := polyTimeFn_fst (polyTimeFn_snd polyTimeFn_id)
    have hT := polyTimeFn_comp hinsOptRaw_poly (polyTimeFn_pair hφ hacc)
    have hL := polyTimeFn_comp hinsOptRaw_poly (polyTimeFn_pair (polyTimeFn_comp c.left_poly hφ) hacc)
    have hF := polyTimeFn_comp hinsOptRaw_poly (polyTimeFn_pair (polyTimeFn_comp c.right_poly hφ) hL)
    have h := polyTimeFn_ite (polyTimeFn_comp c.isBase_inP hφ) hT hF
    have heq : (fun t => if wordToBool [c.isBase (fstWord t)] then
        insOptRaw (pairWord (fstWord t) (fstWord (sndWord t)))
      else insOptRaw (pairWord (c.right (fstWord t))
        (insOptRaw (pairWord (c.left (fstWord t)) (fstWord (sndWord t)))))) = roundStep := by
      funext t; unfold roundStep; dsimp only; cases c.isBase (fstWord t) <;> simp [wordToBool]
    rwa [heq] at h
  let roundOptRaw : Word → Word := fun oW =>
    if oW.isEmpty then []
    else (listFoldRun roundStep oW oW.tail.length oW.tail [true]).2
  have hins_grow : ∀ w acc, (insOptRaw (pairWord w acc)).length ≤ acc.length + 2 * w.length + 2 := by
    intro w acc; unfold insOptRaw; simp only [fstWord_pairWord, sndWord_pairWord]
    split
    · simp
    · split
      · split
        · omega
        · have ht : acc.tail.length ≤ acc.length := by cases acc <;> simp
          simp only [List.length_cons, pairWord_length]; omega
      · simp
  have hroundOptRaw_poly : PolyTimeFn roundOptRaw := by
    have hrun_le : ∀ (x : Word) (k : Nat) (cur acc : Word), cur.length ≤ x.length →
        (listFoldRun roundStep x k cur acc).2.length ≤ acc.length + k * (4 * x.length + 4) := by
      intro x k; induction k with
      | zero => intro _ _ _; simp [listFoldRun]
      | succ k ih =>
          intro cur acc hcur; cases cur with
          | nil => simp [listFoldRun]
          | cons a as =>
              simp only [listFoldRun]
              cases hu : unpairWord (a :: as) with
              | none => simp
              | some p =>
                  rcases p with ⟨w, rest⟩; dsimp only
                  have hs := unpairWord_sound hu
                  have hw_le : w.length ≤ x.length := by rw [hs, pairWord_length] at hcur; omega
                  have hr_le : rest.length ≤ x.length := by rw [hs, pairWord_length] at hcur; omega
                  have hsg : (roundStep (pairWord w (pairWord acc x))).length ≤
                      acc.length + (4 * x.length + 4) := by
                    unfold roundStep; simp only [fstWord_pairWord, sndWord_pairWord]
                    split
                    · have := hins_grow w acc; omega
                    · have h1 := hins_grow (c.left w) acc
                      have h2 := hins_grow (c.right w) (insOptRaw (pairWord (c.left w) acc))
                      have hL := c.len_left_le w
                      have hR := c.len_right_le w
                      omega
                  have hnext := ih rest (roundStep (pairWord w (pairWord acc x))) hr_le
                  have hsucc : (k + 1) * (4 * x.length + 4) =
                      k * (4 * x.length + 4) + (4 * x.length + 4) := by ring
                  omega
    have hlf := polyTimeFn_snd (polyTimeFn_listFold (polyTimeFn_tailW polyTimeFn_id)
      (polyTimeFn_const [true]) hroundStep_poly 5 2 (fun x k hk => by
        have ht : x.tail.length ≤ x.length := by cases x <;> simp
        have h1 := hrun_le x k x.tail [true] ht
        simp only [List.length_singleton] at h1
        have hmul : k * (4 * x.length + 4) ≤ (x.length + 1) * (4 * (x.length + 1)) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hpos : 1 ≤ (x.length + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hrw : 1 + (x.length + 1) * (4 * (x.length + 1)) ≤ 5 * (x.length + 1) ^ 2 := by nlinarith
        omega))
    have h := polyTimeFn_ite (polyTimeFn_isNil polyTimeFn_id) (polyTimeFn_const []) hlf
    have heq : (fun x => if wordToBool [x.isEmpty] then []
        else sndWord (let res := listFoldRun roundStep x x.tail.length x.tail [true]
          pairWord res.1 res.2)) = roundOptRaw := by
      funext x; unfold roundOptRaw; simp only [sndWord_pairWord]; cases x.isEmpty <;> rfl
    rwa [heq] at h
  have hroundOptRaw_spec : ∀ o, roundOptRaw (encOpt o) = encOpt (roundOpt o) := by
    intro o
    cases o with
    | none => simp [roundOptRaw, encOpt, roundOpt]
    | some F =>
        have hfold : ∀ (G : List Word) (acc : Option (List Word)),
            G.foldl (fun a φ => roundStep (pairWord φ (pairWord a (true :: encodeWordList F))))
              (encOpt acc) =
              encOpt (G.foldl (fun a φ =>
                if c.isBase φ then insOpt φ a else insOpt (c.right φ) (insOpt (c.left φ) a)) acc) := by
          intro G; induction G with
          | nil => intro acc; rfl
          | cons φ rest ih =>
              intro acc
              rw [List.foldl_cons, List.foldl_cons]
              have hst : roundStep (pairWord φ (pairWord (encOpt acc) (true :: encodeWordList F))) =
                  encOpt (if c.isBase φ then insOpt φ acc
                    else insOpt (c.right φ) (insOpt (c.left φ) acc)) := by
                unfold roundStep
                simp only [fstWord_pairWord, sndWord_pairWord]
                split
                · exact hinsOptRaw_spec φ acc
                · rw [hinsOptRaw_spec, hinsOptRaw_spec]
              rw [hst]
              exact ih _
        simp only [roundOptRaw, encOpt, roundOpt, List.isEmpty_cons, List.tail_cons,
          Bool.false_eq_true, ↓reduceIte]
        rw [listFoldRun_encodeWordList _ _ F _ _ (list_length_le_encodeWordList F)]
        simpa [encOpt] using hfold F (some [])
  -- Iterate `x.length` rounds in polynomial time and evaluate `c.baseDecide` conjunctively.
  have hiter_inv : ∀ (x : Word) (k : Nat),
      let o := Nat.iterate roundOpt k (insOpt x (some []))
      evalOpt o = L x ∧
      ∀ F, o = some F → (F.map f).Nodup ∧
        ∀ ψ ∈ F, (ψ.length ≤ x.length ∧ c.rank ψ ≤ x.length - k) ∧ keep ψ = true := by
    intro x k; induction k with
    | zero =>
        refine ⟨by simpa [evalOpt] using hins_eval x (some []), ?_⟩
        exact hins_inv (fun u => u.length ≤ x.length ∧ c.rank u ≤ x.length - 0) x (some [])
          (fun A hA => by injection hA with hA; subst hA; simp)
          (fun _ => ⟨Nat.le_refl _, by simpa using c.rank_le x⟩)
    | succ k ih =>
        have hstep := hround_inv x.length (x.length - k) (Nat.iterate roundOpt k (insOpt x (some [])))
          (fun F hF φ hφ => (ih.2 F hF).2 φ hφ |>.1)
        have hsub : x.length - k - 1 = x.length - (k + 1) := by omega
        simp only [Function.iterate_succ_apply']
        exact ⟨hstep.1.trans ih.1, fun F' hF' =>
          ⟨(hstep.2 F' hF').1, fun ψ hψ =>
            let h := (hstep.2 F' hF').2 ψ hψ; ⟨⟨h.1.1, hsub ▸ h.1.2⟩, h.2⟩⟩⟩
  have hfold_iter : ∀ (x bs : Word),
      foldBitsWith (fun t => roundOptRaw (fstWord (sndWord t))) x bs (insOptRaw (pairWord x [true])) =
        encOpt (Nat.iterate roundOpt bs.length (insOpt x (some []))) := by
    intro x bs
    have hgen : ∀ (l : Word) (k : Nat),
        foldBitsWith (fun t => roundOptRaw (fstWord (sndWord t))) x l
          (encOpt (Nat.iterate roundOpt k (insOpt x (some [])))) =
          encOpt (Nat.iterate roundOpt (k + l.length) (insOpt x (some []))) := by
      intro l; induction l with
      | nil => intro k; simp [foldBitsWith]
      | cons _ tl ih =>
          intro k
          simp only [foldBitsWith, fstWord_pairWord, sndWord_pairWord, hroundOptRaw_spec,
            List.length_cons]
          have h1 : roundOpt (Nat.iterate roundOpt k (insOpt x (some []))) =
              Nat.iterate roundOpt (k + 1) (insOpt x (some [])) := by
            rw [Function.iterate_succ_apply']
          rw [h1, ih (k + 1), show k + 1 + tl.length = k + (tl.length + 1) by omega]
    have h0 : insOptRaw (pairWord x [true]) = encOpt (Nat.iterate roundOpt 0 (insOpt x (some []))) := by
      simpa [encOpt] using hinsOptRaw_spec x (some [])
    rw [h0, hgen bs 0, Nat.zero_add]
  have hfront_poly : PolyTimeFn (fun x => encOpt (Nat.iterate roundOpt x.length (insOpt x (some [])))) := by
    have hfb := polyTimeFn_foldBits polyTimeFn_id
      (polyTimeFn_comp hinsOptRaw_poly (polyTimeFn_pair polyTimeFn_id (polyTimeFn_const [true])))
      (polyTimeFn_comp hroundOptRaw_poly (polyTimeFn_fst (polyTimeFn_snd polyTimeFn_id)))
      (2 * cq + 3) (dq + 1) (fun x k hk => by
        rw [hfold_iter, List.length_take, Nat.min_eq_left hk]
        cases ho : Nat.iterate roundOpt k (insOpt x (some [])) with
        | none => simp [encOpt]
        | some F =>
            have hinv := (hiter_inv x k).2 F ho
            have hcard := hfilt.card_le x.length F
              (fun ψ hψ => ⟨(hinv.2 ψ hψ).1.1, (hinv.2 ψ hψ).2⟩) hinv.1
            have hlen := encodeWordList_length_le_mul F x.length (fun ψ hψ => (hinv.2 ψ hψ).1.1)
            simp only [encOpt, List.length_cons]
            have hmul : F.length * (2 * x.length + 1) ≤ (cq * (x.length + 1) ^ dq) * (2 * (x.length + 1)) :=
              Nat.mul_le_mul hcard (by omega)
            have hpos : 1 ≤ (x.length + 1) ^ (dq + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
            have hrw : (cq * (x.length + 1) ^ dq) * (2 * (x.length + 1)) =
                (2 * cq) * (x.length + 1) ^ (dq + 1) := by rw [pow_succ]; ring
            nlinarith)
    have heq : (fun x => foldBitsWith (fun t => roundOptRaw (fstWord (sndWord t)))
        x x (insOptRaw (pairWord x [true]))) =
        fun x => encOpt (Nat.iterate roundOpt x.length (insOpt x (some []))) :=
      funext fun x => hfold_iter x x
    rwa [heq] at hfb
  -- Evaluate `c.baseDecide` conjunctively over the final frontier (returning `[false]` on `none`).
  have heval_step : PolyTimeFn (fun t => [wordToBool (fstWord (sndWord t)) && c.baseDecide (fstWord t)]) :=
    polyTimeFn_andBool (polyTimeFn_wordToBool (polyTimeFn_fst (polyTimeFn_snd polyTimeFn_id)))
      (polyTimeFn_comp c.baseDecide_inP (polyTimeFn_fst polyTimeFn_id))
  have hrun_le : ∀ x k cur acc, acc.length ≤ 1 →
      (listFoldRun (fun t => [wordToBool (fstWord (sndWord t)) && c.baseDecide (fstWord t)])
        x k cur acc).2.length ≤ 1 := by
    intro x k; induction k with
    | zero => intro _ _ h; exact h
    | succ k ih =>
        intro cur acc h; cases cur with
        | nil => exact h
        | cons a as =>
            simp only [listFoldRun]; cases unpairWord (a :: as) with
            | none => exact h | some q => exact ih q.2 _ (by simp)
  have heval_all := polyTimeFn_snd (polyTimeFn_listFold (polyTimeFn_tailW hfront_poly)
    (polyTimeFn_const [true]) heval_step 1 0 (fun x k _ => by
      simpa using hrun_le x k (encOpt (Nat.iterate roundOpt x.length (insOpt x (some [])))).tail
        [true] (by simp)))
  have hdec_poly := polyTimeFn_ite (polyTimeFn_isNil hfront_poly) (polyTimeFn_const [false]) heval_all
  have hfold_all : ∀ (F : List Word) (b : Bool),
      F.foldl (fun a φ => [wordToBool a && c.baseDecide φ]) [b] = [b && F.all c.baseDecide] := by
    intro F; induction F with
    | nil => intro b; simp
    | cons φ rest ih =>
        intro b
        rw [List.foldl_cons]
        have hst : [wordToBool [b] && c.baseDecide φ] = [b && c.baseDecide φ] := by cases b <;> rfl
        rw [hst, ih]
        simp [Bool.and_assoc]
  have hfinal : (fun x => if wordToBool [(encOpt (Nat.iterate roundOpt x.length (insOpt x (some [])))).isEmpty]
      then [false]
      else sndWord
        (let res := listFoldRun
          (fun t => [wordToBool (fstWord (sndWord t)) && c.baseDecide (fstWord t)])
          x (encOpt (Nat.iterate roundOpt x.length (insOpt x (some [])))).tail.length
          (encOpt (Nat.iterate roundOpt x.length (insOpt x (some [])))).tail [true]
         pairWord res.1 res.2)) = fun x => [L x] := by
    funext x
    have hinv := hiter_inv x x.length
    cases ho : Nat.iterate roundOpt x.length (insOpt x (some [])) with
    | none =>
        have hLx : L x = false := by simpa [evalOpt, ho] using hinv.1.symm
        simp [encOpt, wordToBool, hLx]
    | some F =>
        have hcond : wordToBool [(encOpt (some F)).isEmpty] = false := rfl
        simp only [hcond, Bool.false_eq_true, ↓reduceIte, encOpt, List.tail_cons, sndWord_pairWord]
        rw [listFoldRun_encodeWordList _ _ F _ _ (list_length_le_encodeWordList F)]
        dsimp only
        have hfun : (fun a φ =>
            [wordToBool (fstWord (sndWord (pairWord φ (pairWord a x)))) &&
              c.baseDecide (fstWord (pairWord φ (pairWord a x)))]) =
            fun a φ => [wordToBool a && c.baseDecide φ] := by
          funext a φ; simp only [fstWord_pairWord, sndWord_pairWord]
        rw [hfun, hfold_all, Bool.true_and]
        have hLx : F.all L = L x := by simpa [evalOpt, ho] using hinv.1
        have hagree : F.all c.baseDecide = F.all L := by
          have hall : ∀ φ ∈ F, c.baseDecide φ = L φ := fun φ hφ =>
            c.base_correct φ (by have := ((hinv.2 F ho).2 φ hφ).1.2; omega)
          clear hinv hLx ho hcond
          induction F with
          | nil => rfl
          | cons φ rest ih =>
              simp only [List.all_cons, hall φ List.mem_cons_self,
                ih (fun u hu => hall u (List.mem_cons_of_mem φ hu))]
        rw [hagree, hLx]
  rwa [hfinal] at hdec_poly

/-- **Fortune (1979) / Berman (1978) `co-SAT` Companion (`berman78_coCnfSat_redM_tally_inP`):**
If `co-CNF-SAT` (`complLang cnfSatLang`) is `≤_m^p`-reducible to a tally set `T ⊆ 1^*`, then
`cnfSatLang ∈ InP` (and `complLang cnfSatLang ∈ InP`). -/
theorem berman78_coCnfSat_redM_tally_inP {T : Lang}
    (hT : IsTally T) (hred : RedM (complLang cnfSatLang) T) :
    InP (complLang cnfSatLang) ∧ InP cnfSatLang := by
  have hco := berman78_conjSelfRed_redM_tally_inP coCnfSatLang_conjSelfReducible hT hred
  exact ⟨hco, by simpa using inP_compl hco⟩

end PNP.Berman78TreePruningAndTallyCollapseCore
