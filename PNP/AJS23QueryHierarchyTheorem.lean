/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.AJS23MonotoneDecisionTreeCore

/-!
# Monotone Query Hierarchy, Negation-Limited Circuits, & RMDT Collapse (`AJS23`)

Formalizes Sections 4–7 of Amireddy, Jayasurya, & Sarma,
*Power of Decision Trees with Monotone Queries* (`https://arxiv.org/abs/2301.00136`, *COCOON '20*):

1. **Negation-Limited Circuits & Inlined Fischer `[11]` Multi-Output Inverter:**
   - `CircuitGate`, `AndOrNegDAG`, `MultiAndOrNegDAG`, `pushDNF`, `buildThresholds`, and
     `fischerInverter m` inverting `m` bits with at most `Nat.clog 2 (m + 1)` negations.
2. **Adaptive Hierarchy & Circuit Negation Elimination (`Lemma 4.1–4.2`, `Thm 4.1–4.3`, `Thm 1.1`):**
   - `ajs23_lemma4_1` (`MDT` `k` leaves to valid `MDL` of length `k`) and `ajs23_lemma4_2`
     (valid `MDL` of length `k` to monotone `MDT` of height `≤ Nat.clog 2 k`).
   - `ajs23_thm4_1`, `ajs23_thm4_2`, `ajs23_thm1_1` (`DL_m = alt + 1` and `DT_m = ⌈log(alt + 1)⌉`),
     and `ajs23_thm4_3` (circuit with `k` negations yields monotone `MDT` of height `≤ k + 1`).
3. **Non-Adaptive Trees, Certificates, & NMDTs (`Thm 5.1`, `Prop 5.1–5.2`, `Thm 6.1` `[AJS23-E2]`):**
   - `ajs23_thm5_1` (`alt = k ↔ NonAdaptiveMDT` of height `k`), `ajs23_prop5_1` (`C_m(f) ≤ 2`),
     `ajs23_prop5_2` (`C_m^{na} = DT_m^{na} = alt`).
   - Repaired `ajs23_thm6_1_upper` / `ajs23_thm6_1_lower` (`(alt f + [f 0^n = true] + 1) / 2`
     exact optimal `1`-leaf count) and explicit `[AJS23-E2]` refutation `ajs23_e2_refutation`.
4. **Randomized Monotone Decision Trees (`Thm 7.1` `[AJS23-E1]`, `Thm 7.2`):**
   - Guarded `ajs23_thm7_1` (`h = 0` vs `1 ≤ h`, leaf-flip + Fischer `[11]` + `Thm 4.3` ⇒
     `DT_m(f) ≤ DT_m^r(f)`) and `ajs23_thm7_2` (`WRMDT` width `2^k` simulated by height
     `(1 + k) * h` `RMDT`).
-/

set_option autoImplicit false

namespace PNP.AJS23QueryHierarchyTheorem

open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (allAssignments)
open PNP.AJS23MonotoneDecisionTreeCore

/-! ## Section 1: Negation-Limited Circuits & Inlined Fischer `[11]` Inverter -/

section NegationLimitedCircuits

/-- Gate in a topologically sorted AND/OR/NOT circuit DAG over `n` Boolean inputs. -/
inductive CircuitGate (n : Nat) : Type where
  | const (b : Bool) : CircuitGate n
  | input (idx : Fin n) : CircuitGate n
  | notGate (src : Nat) : CircuitGate n
  | andList (ins : List Nat) : CircuitGate n
  | orList (ins : List Nat) : CircuitGate n
  deriving DecidableEq, Repr

/-- Local topological well-formedness: all referenced wire indices are strictly less than `k`. -/
def CircuitGate.RefsLt {n : Nat} (k : Nat) : CircuitGate n → Prop
  | .const _ => True
  | .input _ => True
  | .notGate src => src < k
  | .andList ins => ∀ w ∈ ins, w < k
  | .orList ins => ∀ w ∈ ins, w < k

/-- Predicate distinguishing negation gates for counting negations. -/
def CircuitGate.isNot {n : Nat} : CircuitGate n → Bool
  | .notGate _ => true
  | _ => false

/-- Topological well-formedness of a circuit gate list. -/
def GatesWellFormed {n : Nat} (gs : List (CircuitGate n)) : Prop :=
  ∀ (i : Nat) (hi : i < gs.length), gs[i].RefsLt i

/-- Evaluates a single gate given the Boolean values of all earlier wires. -/
def evalGate {n : Nat} (vals : List Bool) (x : Assignment n) : CircuitGate n → Bool
  | .const b => b
  | .input idx => x idx
  | .notGate src => !(vals.getD src false)
  | .andList ins => ins.all fun w => vals.getD w false
  | .orList ins => ins.any fun w => vals.getD w false

/-- Evaluates all gates in topological order, returning one Boolean per gate. -/
def evalWireList {n : Nat} (gs : List (CircuitGate n)) (x : Assignment n) : List Bool :=
  gs.foldl (fun vals g => vals ++ [evalGate vals x g]) []

/-- Evaluates wire index `w` in `gs` on input `x`. -/
def evalWire {n : Nat} (gs : List (CircuitGate n)) (x : Assignment n) (w : Nat) : Bool :=
  (evalWireList gs x).getD w false

/-- Number of negation gates in `gs`. -/
def negCount {n : Nat} (gs : List (CircuitGate n)) : Nat :=
  gs.countP CircuitGate.isNot

/-- Exact length invariant `(evalWireList gs x).length = gs.length`. -/
@[simp] theorem evalWireList_length {n : Nat} (gs : List (CircuitGate n)) (x : Assignment n) :
    (evalWireList gs x).length = gs.length := by
  dsimp only [evalWireList]
  suffices h : ∀ (l : List (CircuitGate n)) (init : List Bool),
      (l.foldl (fun vals g => vals ++ [evalGate vals x g]) init).length =
      init.length + l.length by
    simpa using h gs []
  intro l
  induction l with
  | nil => intro _; simp
  | cons _ _ ih =>
      intro init
      simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- Appending one gate appends one evaluated wire to `evalWireList`. -/
@[simp] theorem evalWireList_append_singleton {n : Nat} (gs : List (CircuitGate n))
    (g : CircuitGate n) (x : Assignment n) :
    evalWireList (gs ++ [g]) x = evalWireList gs x ++ [evalGate (evalWireList gs x) x g] := by
  dsimp only [evalWireList]
  rw [List.foldl_append]
  rfl

/-- Appending extra gates never alters earlier wire evaluations. -/
theorem evalWireList_append_left {n : Nat} (gs extra : List (CircuitGate n))
    (x : Assignment n) :
    ∃ suf : List Bool, evalWireList (gs ++ extra) x = evalWireList gs x ++ suf := by
  induction extra using List.reverseRecOn with
  | nil => exact ⟨[], by simp⟩
  | append_singleton ex g ih =>
      obtain ⟨suf, hsuf⟩ := ih
      refine ⟨suf ++ [evalGate (evalWireList gs x ++ suf) x g], ?_⟩
      rw [← List.append_assoc, evalWireList_append_singleton, hsuf, List.append_assoc]

/-- Earlier wires evaluate identically after appending extra gates. -/
theorem evalWire_append_left {n : Nat} (gs extra : List (CircuitGate n)) (x : Assignment n)
    {w : Nat} (hw : w < gs.length) :
    evalWire (gs ++ extra) x w = evalWire gs x w := by
  obtain ⟨suf, hsuf⟩ := evalWireList_append_left gs extra x
  dsimp only [evalWire]
  rw [hsuf, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  have hlen : w < (evalWireList gs x).length := by simp [hw]
  rw [List.getElem?_append_left hlen]

/-- Evaluation of the newly appended gate `gs.length`. -/
@[simp] theorem evalWire_append_singleton {n : Nat} (gs : List (CircuitGate n))
    (g : CircuitGate n) (x : Assignment n) :
    evalWire (gs ++ [g]) x gs.length = evalGate (evalWireList gs x) x g := by
  dsimp only [evalWire]
  rw [evalWireList_append_singleton]
  have hlen : (evalWireList gs x).length = gs.length := evalWireList_length gs x
  rw [← hlen, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
    Nat.sub_self]
  rfl

/-- Appending a single well-formed gate preserves `GatesWellFormed`. -/
theorem gatesWellFormed_append_singleton {n : Nat} {gs : List (CircuitGate n)}
    (hwf : GatesWellFormed gs) {g : CircuitGate n} (hg : g.RefsLt gs.length) :
    GatesWellFormed (gs ++ [g]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hilt : i < gs.length
  · rw [List.getElem_append_left hilt]
    exact hwf i hilt
  · have heq : i = gs.length := by omega
    subst heq
    simpa [List.getElem_append_right (le_refl _)] using hg

/-- Appending a gate list adds `negCount` additively. -/
@[simp] theorem negCount_append {n : Nat} (gs extra : List (CircuitGate n)) :
    negCount (gs ++ extra) = negCount gs + negCount extra :=
  List.countP_append

/-- A zero-negation well-formed gate list computes monotone Boolean functions at every wire. -/
theorem evalWire_isMonotoneFn_of_zero_neg {n : Nat} :
    ∀ (gs : List (CircuitGate n)),
      GatesWellFormed gs → negCount gs = 0 →
      ∀ (w : Nat), w < gs.length → IsMonotoneFn (fun x => evalWire gs x w) := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil => intro _ _ _ hw; simp at hw
  | append_singleton gs' g ih =>
      intro hwf hneg w hw
      have hwf' : GatesWellFormed gs' := by
        intro i hi
        have := hwf i (by simp; omega)
        simpa [List.getElem_append_left hi] using this
      have hneg' : negCount gs' = 0 := by
        rw [negCount_append] at hneg; omega
      have hg_not : g.isNot = false := by
        rw [negCount_append] at hneg
        simp only [negCount, List.countP_cons, List.countP_nil] at hneg
        cases hgn : g.isNot <;> simp_all
      have ih' := ih hwf' hneg'
      simp only [List.length_append, List.length_singleton] at hw
      by_cases hw_lt : w < gs'.length
      · intro x y hxy hwx
        dsimp only at hwx ⊢
        rw [evalWire_append_left gs' [g] x hw_lt] at hwx
        rw [evalWire_append_left gs' [g] y hw_lt]
        exact ih' w hw_lt x y hxy hwx
      · have heq : w = gs'.length := by omega
        subst heq
        intro x y hxy hx
        dsimp only at hx ⊢
        rw [evalWire_append_singleton] at hx ⊢
        cases g with
        | const _ => exact hx
        | input idx => exact isMonotoneFn_proj idx x y hxy hx
        | notGate _ => simp [CircuitGate.isNot] at hg_not
        | andList ins =>
            simp only [evalGate, List.all_eq_true] at hx ⊢
            intro v hv
            have hrl : (CircuitGate.andList (n := n) ins).RefsLt gs'.length := by
              simpa [List.getElem_append_right (le_refl _)] using hwf gs'.length (by simp)
            exact ih' v (hrl v hv) x y hxy (hx v hv)
        | orList ins =>
            simp only [evalGate, List.any_eq_true] at hx ⊢
            obtain ⟨v, hv, hvt⟩ := hx
            have hrl : (CircuitGate.orList (n := n) ins).RefsLt gs'.length := by
              simpa [List.getElem_append_right (le_refl _)] using hwf gs'.length (by simp)
            exact ⟨v, hv, ih' v (hrl v hv) x y hxy hvt⟩

/-- Single-output AND/OR/NOT circuit DAG. -/
structure AndOrNegDAG (n : Nat) : Type where
  -- Topologically ordered gates.
  gates : List (CircuitGate n)
  -- Designated output wire index.
  output : Nat

namespace AndOrNegDAG

/-- Well-formedness: gates satisfy topological ordering and `output` is a valid wire index. -/
def WellFormed {n : Nat} (C : AndOrNegDAG n) : Prop :=
  GatesWellFormed C.gates ∧ C.output < C.gates.length

/-- Evaluates the circuit output on assignment `x`. -/
def eval {n : Nat} (C : AndOrNegDAG n) (x : Assignment n) : Bool :=
  evalWire C.gates x C.output

/-- Number of negation gates in the circuit. -/
def negGates {n : Nat} (C : AndOrNegDAG n) : Nat :=
  negCount C.gates

end AndOrNegDAG

/-- Multi-output AND/OR/NOT circuit DAG (`m` outputs over `n` inputs). -/
structure MultiAndOrNegDAG (n m : Nat) : Type where
  -- Topologically ordered gates.
  gates : List (CircuitGate n)
  -- Designated wire indices for each output `i : Fin m`.
  outputs : Fin m → Nat

namespace MultiAndOrNegDAG

/-- Well-formedness: topological ordering and every output wire is in bounds. -/
def WellFormed {n m : Nat} (C : MultiAndOrNegDAG n m) : Prop :=
  GatesWellFormed C.gates ∧ ∀ i : Fin m, C.outputs i < C.gates.length

/-- Evaluates output wire `i` on assignment `x`. -/
def eval {n m : Nat} (C : MultiAndOrNegDAG n m) (x : Assignment n) (i : Fin m) : Bool :=
  evalWire C.gates x (C.outputs i)

/-- Number of negation gates in the multi-output circuit. -/
def negGates {n m : Nat} (C : MultiAndOrNegDAG n m) : Nat :=
  negCount C.gates

end MultiAndOrNegDAG

-- Bit `q` of natural number `a` (`(a / 2 ^ q) % 2 = 1`).
private def bitAt (a q : Nat) : Bool :=
  decide ((a / 2 ^ q) % 2 = 1)

private theorem bitAt_succ (a q : Nat) : bitAt a (q + 1) = bitAt (a / 2) q := by
  simp only [bitAt, Nat.pow_succ, Nat.mul_comm _ 2, Nat.div_div_eq_div_mul]

private theorem bitAt_div_pow (a k j : Nat) : bitAt (a / 2 ^ k) j = bitAt a (j + k) := by
  simp only [bitAt, Nat.pow_add, Nat.mul_comm (2 ^ j) (2 ^ k), Nat.div_div_eq_div_mul]

private theorem le_of_bitAt_subset :
    ∀ (r a b : Nat), a < 2 ^ r → b < 2 ^ r →
      (∀ q : Nat, q < r → bitAt a q = true → bitAt b q = true) → a ≤ b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | r + 1, a, b, ha, hb, hsub => by
      have ha' : a / 2 < 2 ^ r := by simp [Nat.pow_succ] at ha; omega
      have hb' : b / 2 < 2 ^ r := by simp [Nat.pow_succ] at hb; omega
      have hrec := le_of_bitAt_subset r (a / 2) (b / 2) ha' hb' (fun q hq hqa => by
        rw [← bitAt_succ] at hqa ⊢
        exact hsub (q + 1) (by omega) hqa)
      have h0 : bitAt a 0 = true → bitAt b 0 = true := hsub 0 (by omega)
      simp only [bitAt, Nat.pow_zero, Nat.div_one, decide_eq_true_eq] at h0
      omega

private theorem bitAt_compl_pow :
    ∀ (r a q : Nat), a < 2 ^ r → q < r → bitAt (2 ^ r - 1 - a) q = !(bitAt a q)
  | 0, _, _, _, hq => by omega
  | r + 1, a, 0, ha, _ => by
      have hle : a ≤ 2 ^ (r + 1) - 1 := by omega
      simp only [bitAt, Nat.pow_zero, Nat.div_one]
      have hp : 2 ^ (r + 1) = 2 * 2 ^ r := by simp [Nat.pow_succ, Nat.mul_comm]
      have h2p : 2 ≤ 2 ^ (r + 1) := by have := Nat.one_le_pow r 2 (by omega); omega
      by_cases hap : a % 2 = 0
      · have hmod : (2 ^ (r + 1) - 1 - a) % 2 = 1 := by omega
        simp [hap, hmod]
      · have hap1 : a % 2 = 1 := by omega
        have hmod : (2 ^ (r + 1) - 1 - a) % 2 = 0 := by omega
        simp [hap1, hmod]
  | r + 1, a, q + 1, ha, hq => by
      rw [bitAt_succ, bitAt_succ]
      have ha' : a / 2 < 2 ^ r := by simp [Nat.pow_succ] at ha; omega
      have hdiv : (2 ^ (r + 1) - 1 - a) / 2 = 2 ^ r - 1 - a / 2 := by
        simp [Nat.pow_succ]; omega
      rw [hdiv]
      exact bitAt_compl_pow r (a / 2) q ha' (by omega)

/-- Appends an `orList` over a list of conjunctions `clauses` (`DNF`) with zero negations. -/
def pushDNF {n : Nat} (gs : List (CircuitGate n)) (clauses : List (List Nat)) :
    List (CircuitGate n) × Nat :=
  let L := gs.length
  let gs1 := gs ++ clauses.map CircuitGate.andList
  let cw := (List.range clauses.length).map (L + ·)
  (gs1 ++ [.orList cw], gs1.length)

-- All sublists of `l` having length `t`.
private def sublistsOfLen : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | t + 1, a :: as => (sublistsOfLen t as).map (a :: ·) ++ sublistsOfLen (t + 1) as

private theorem sublistsOfLen_sub :
    ∀ (t : Nat) (l s : List Nat), s ∈ sublistsOfLen t l → ∀ v ∈ s, v ∈ l
  | 0, _, _, hs, _, hv => by simp [sublistsOfLen] at hs; subst hs; cases hv
  | _ + 1, [], _, hs, _, _ => by simp [sublistsOfLen] at hs
  | t + 1, a :: as, s, hs, v, hv => by
      simp only [sublistsOfLen, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨s', hs', rfl⟩ | hs
      · rcases List.mem_cons.mp hv with rfl | hv'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (sublistsOfLen_sub t as s' hs' v hv')
      · exact List.mem_cons_of_mem a (sublistsOfLen_sub (t + 1) as s hs v hv)

private theorem sublistsOfLen_spec (p : Nat → Bool) :
    ∀ (l : List Nat) (t : Nat),
      (∃ s ∈ sublistsOfLen t l, ∀ v ∈ s, p v = true) ↔ t ≤ l.countP p
  | l, 0 => ⟨fun _ => Nat.zero_le _, fun _ => ⟨[], by simp [sublistsOfLen], fun _ h => by cases h⟩⟩
  | [], t + 1 => ⟨fun ⟨_, hs, _⟩ => by simp [sublistsOfLen] at hs, fun h => by simp at h⟩
  | a :: as, t + 1 => by
      simp only [sublistsOfLen, List.mem_append, List.mem_map, List.countP_cons]
      have ih1 := sublistsOfLen_spec p as t
      have ih2 := sublistsOfLen_spec p as (t + 1)
      constructor
      · rintro ⟨s, (⟨s', hs', rfl⟩ | hs), hp⟩
        · have ha := hp a List.mem_cons_self
          have h1 := ih1.mp ⟨s', hs', fun v hv => hp v (List.mem_cons_of_mem a hv)⟩
          simp [ha]; omega
        · have h2 := ih2.mp ⟨s, hs, hp⟩
          cases p a <;> simp <;> omega
      · intro hle
        cases hpa : p a with
        | false =>
            simp [hpa] at hle
            obtain ⟨s', hs', hps'⟩ := ih2.mpr hle
            exact ⟨s', Or.inr hs', hps'⟩
        | true =>
            simp [hpa] at hle
            obtain ⟨s', hs', hps'⟩ := ih1.mpr (by omega)
            exact ⟨a :: s', Or.inl ⟨s', hs', rfl⟩, fun v hv => by
              rcases List.mem_cons.mp hv with rfl | hv'
              · exact hpa
              · exact hps' v hv'⟩

-- Recursive helper appending threshold wires `[Th_1, ..., Th_k]` over `inps`.
private def buildThresholdsAux {n : Nat} (inps : List Nat) :
    Nat → List (CircuitGate n) → List (CircuitGate n) × List Nat
  | 0, gs => (gs, [])
  | k + 1, gs =>
      let (gs1, ws1) := buildThresholdsAux inps k gs
      let res := pushDNF gs1 (sublistsOfLen (k + 1) inps)
      (res.1, ws1 ++ [res.2])

/-- Builds threshold wires `[Th_1, ..., Th_L]` over `inps` via monotone DNFs (`0` negations). -/
def buildThresholds {n : Nat} (gs : List (CircuitGate n)) (inps : List Nat) :
    List (CircuitGate n) × List Nat :=
  buildThresholdsAux inps inps.length gs

-- Reads threshold wire `t` (`wTrue` for `t = 0`, `th[t-1]` for `1 ≤ t ≤ th.length`, `wFalse`).
private def thWireAt (wTrue wFalse : Nat) (th : List Nat) (t : Nat) : Nat :=
  match t with
  | 0 => wTrue
  | t' + 1 => if h : t' < th.length then th[t'] else wFalse

private theorem thWireAt_lt {wTrue wFalse len : Nat} (th : List Nat)
    (ht : wTrue < len) (hf : wFalse < len) (hth : ∀ v ∈ th, v < len) (t : Nat) :
    thWireAt wTrue wFalse th t < len := by
  cases t with
  | zero => exact ht
  | succ t' =>
      dsimp only [thWireAt]
      split
      · exact hth _ (List.getElem_mem _)
      · exact hf

-- Builds negated weight bit `p = r - 1 - m` using `pushDNF` plus one `notGate`.
private def invBitsStep {n : Nat} (wTrue wFalse : Nat) (thAll : List Nat)
    (r m : Nat) (gs : List (CircuitGate n)) (high : List (Nat × Nat)) :
    List (CircuitGate n) × List (Nat × Nat) :=
  let p := r - 1 - m
  let conjList := (List.range (2 ^ m)).map fun u =>
    let zeros := high.filterMap fun (q, bq) =>
      if bitAt u (q - (p + 1)) == false then some bq else none
    thWireAt wTrue wFalse thAll (u * 2 ^ (p + 1) + 2 ^ p) :: zeros
  let (gs2, gp) := pushDNF gs conjList
  let gs3 := gs2 ++ [.notGate gp]
  let bp := gs2.length
  (gs3, (p, bp) :: high)

private theorem evalWireList_append_andLists {n : Nat} (gs : List (CircuitGate n))
    (clauses : List (List Nat)) (hcl : ∀ ins ∈ clauses, ∀ v ∈ ins, v < gs.length)
    (x : Assignment n) :
    evalWireList (gs ++ clauses.map CircuitGate.andList) x =
      evalWireList gs x ++ clauses.map (fun ins => ins.all fun v => evalWire gs x v) := by
  induction clauses using List.reverseRecOn with
  | nil => simp
  | append_singleton cs ins ih =>
      have hcs : ∀ ins' ∈ cs, ∀ v ∈ ins', v < gs.length :=
        fun ins' hi' => hcl ins' (by simp [hi'])
      have hins : ∀ v ∈ ins, v < gs.length := hcl ins (by simp)
      have hsplit : gs ++ (cs ++ [ins]).map CircuitGate.andList =
          (gs ++ cs.map CircuitGate.andList) ++ [CircuitGate.andList ins] := by
        simp [List.append_assoc]
      rw [hsplit, evalWireList_append_singleton, ih hcs, List.map_append, List.map_singleton,
        List.append_assoc]
      congr 2
      simp only [List.cons.injEq, and_true, evalGate]
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      constructor <;> intro h v hv
      · have hvv := h v hv
        have hv_lt : v < gs.length := hins v hv
        rwa [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hv_lt)] at hvv
      · have hv_lt : v < gs.length := hins v hv
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hv_lt)]
        exact h v hv

private theorem gatesWellFormed_append_andLists {n : Nat} (gs : List (CircuitGate n))
    (hwf : GatesWellFormed gs) (clauses : List (List Nat))
    (hcl : ∀ ins ∈ clauses, ∀ v ∈ ins, v < gs.length) :
    GatesWellFormed (gs ++ clauses.map CircuitGate.andList) := by
  intro i hi
  simp only [List.length_append, List.length_map] at hi
  by_cases hilt : i < gs.length
  · rw [List.getElem_append_left hilt]; exact hwf i hilt
  · rw [List.getElem_append_right (by omega), List.getElem_map]
    have hsub : i - gs.length < clauses.length := by omega
    intro v hv
    exact lt_of_lt_of_le (hcl clauses[i - gs.length] (List.getElem_mem hsub) v hv) (by omega)

/-- Topological well-formedness, zero-negation preservation, and exact DNF evaluation of
`pushDNF`. -/
theorem pushDNF_spec {n : Nat} (gs : List (CircuitGate n))
    (hwf : GatesWellFormed gs) (clauses : List (List Nat))
    (hcl : ∀ ins ∈ clauses, ∀ v ∈ ins, v < gs.length) :
    let res := pushDNF gs clauses
    (∃ suf, gs ++ suf = res.1) ∧
    GatesWellFormed res.1 ∧
    negCount res.1 = negCount gs ∧
    res.2 < res.1.length ∧
    ∀ (x : Assignment n),
      evalWire res.1 x res.2 = clauses.any (fun ins => ins.all fun v => evalWire gs x v) := by
  dsimp only [pushDNF]
  have hwf1 := gatesWellFormed_append_andLists gs hwf clauses hcl
  have hcw_bnd : ∀ w ∈ (List.range clauses.length).map (gs.length + ·),
      w < (gs ++ clauses.map CircuitGate.andList).length := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
    simp only [List.mem_range] at hk
    simp only [List.length_append, List.length_map]; omega
  have hwf2 := gatesWellFormed_append_singleton hwf1
    (show (CircuitGate.orList ((List.range clauses.length).map (gs.length + ·))).RefsLt _
      from hcw_bnd)
  have hneg1 : negCount (clauses.map (CircuitGate.andList (n := n))) = 0 := by
    rw [negCount, List.countP_map]
    exact List.countP_eq_zero.mpr fun _ _ => by simp [CircuitGate.isNot]
  refine ⟨⟨clauses.map CircuitGate.andList ++
      [.orList ((List.range clauses.length).map (gs.length + ·))],
      by simp [List.append_assoc]⟩,
    hwf2, by
      rw [negCount_append, negCount_append, hneg1]
      simp [negCount, CircuitGate.isNot], by simp, fun x => ?_⟩
  rw [evalWire_append_singleton, evalWireList_append_andLists gs clauses hcl x, Bool.eq_iff_iff]
  simp only [evalGate, List.any_eq_true]
  have hlen_ev : (evalWireList gs x).length = gs.length := evalWireList_length gs x
  constructor
  · rintro ⟨w, hw, hwt⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
    simp only [List.mem_range] at hk
    refine ⟨clauses[k], List.getElem_mem hk, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      show gs.length + k - (evalWireList gs x).length = k by omega, List.getElem?_map,
      List.getElem?_eq_getElem hk] at hwt
    exact hwt
  · rintro ⟨ins, hins, hall⟩
    rcases List.mem_iff_getElem.mp hins with ⟨k, hk, rfl⟩
    refine ⟨gs.length + k, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      show gs.length + k - (evalWireList gs x).length = k by omega, List.getElem?_map,
      List.getElem?_eq_getElem hk]
    exact hall

private theorem buildThresholdsAux_spec {n : Nat} (gs : List (CircuitGate n))
    (hwf : GatesWellFormed gs) (inps : List Nat) (hinps : ∀ v ∈ inps, v < gs.length) :
    ∀ k : Nat,
      let res := buildThresholdsAux inps k gs
      (∃ suf, gs ++ suf = res.1) ∧
      GatesWellFormed res.1 ∧
      negCount res.1 = negCount gs ∧
      res.2.length = k ∧
      (∀ v ∈ res.2, v < res.1.length) ∧
      (∀ (x : Assignment n) (j : Nat) (hj : j < res.2.length),
        evalWire res.1 x res.2[j] =
          decide (j + 1 ≤ inps.countP (fun v => evalWire gs x v)))
  | 0 => by
      dsimp only [buildThresholdsAux]
      exact ⟨⟨[], by simp⟩, hwf, rfl, rfl, fun _ h => absurd h List.not_mem_nil,
        fun _ j hj => by simp at hj⟩
  | k + 1 => by
      dsimp only [buildThresholdsAux]
      have ih := buildThresholdsAux_spec gs hwf inps hinps k
      obtain ⟨⟨s1, hs1⟩, wf1, neg1, len1, bnd1, eval1⟩ := ih
      set st1 := buildThresholdsAux inps k gs
      have hinps1 : ∀ v ∈ inps, v < st1.1.length := fun v hv => by
        rw [← hs1]; simp; exact lt_of_lt_of_le (hinps v hv) (Nat.le_add_right _ _)
      have hcl : ∀ ins ∈ sublistsOfLen (k + 1) inps, ∀ v ∈ ins, v < st1.1.length :=
        fun ins hins v hv => hinps1 v (sublistsOfLen_sub (k + 1) inps ins hins v hv)
      have hd := pushDNF_spec st1.1 wf1 (sublistsOfLen (k + 1) inps) hcl
      obtain ⟨⟨s2, hs2⟩, wf2, neg2, bnd2, eval2⟩ := hd
      refine ⟨⟨s1 ++ s2, by rw [← hs2, ← hs1, List.append_assoc]⟩, wf2, neg2.trans neg1,
        by simp [len1], fun v hv => ?_, fun x j hj => ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hv
        rcases hv with h | rfl
        · rw [← hs2]; simp; exact lt_of_lt_of_le (bnd1 v h) (Nat.le_add_right _ _)
        · exact bnd2
      · simp only [List.length_append, List.length_singleton] at hj
        by_cases hjk : j < k
        · have hj1 : j < st1.2.length := by rw [len1]; exact hjk
          simp only [List.getElem_append_left hj1]
          rw [← hs2, evalWire_append_left st1.1 s2 x (bnd1 _ (List.getElem_mem hj1)), eval1 x j hj1]
        · have heq : j = k := by omega
          subst heq
          simp only [List.getElem_append_right (by rw [len1]), len1, Nat.sub_self,
            List.getElem_cons_zero]
          rw [eval2 x]
          have hcnt : inps.countP (fun v => evalWire st1.1 x v) =
              inps.countP (fun v => evalWire gs x v) :=
            List.countP_congr fun v hv => by
              simp [← hs1, evalWire_append_left gs s1 x (hinps v hv)]
          rw [← hcnt]
          by_cases hle : j + 1 ≤ inps.countP (fun v => evalWire st1.1 x v)
          · rw [decide_eq_true hle, List.any_eq_true]
            obtain ⟨s', hs', hsp⟩ :=
              (sublistsOfLen_spec (fun v => evalWire st1.1 x v) inps (j + 1)).mpr hle
            exact ⟨s', hs', List.all_eq_true.mpr hsp⟩
          · rw [decide_eq_false hle]
            apply Bool.eq_false_iff.mpr
            intro htrue
            rw [List.any_eq_true] at htrue
            obtain ⟨s', hs', hsp⟩ := htrue
            exact hle ((sublistsOfLen_spec (fun v => evalWire st1.1 x v) inps (j + 1)).mp
              ⟨s', hs', List.all_eq_true.mp hsp⟩)

/-- Well-formedness, zero-negation preservation, and exact threshold semantics of
`buildThresholds`. -/
theorem buildThresholds_spec {n : Nat} (gs : List (CircuitGate n))
    (hwf : GatesWellFormed gs) (inps : List Nat) (hinps : ∀ v ∈ inps, v < gs.length) :
    let res := buildThresholds gs inps
    (∃ suf, gs ++ suf = res.1) ∧
    GatesWellFormed res.1 ∧
    negCount res.1 = negCount gs ∧
    res.2.length = inps.length ∧
    (∀ v ∈ res.2, v < res.1.length) ∧
    (∀ (x : Assignment n) (k : Nat) (hk : k < res.2.length),
      evalWire res.1 x res.2[k] =
        decide (k + 1 ≤ inps.countP (fun v => evalWire gs x v))) :=
  buildThresholdsAux_spec gs hwf inps hinps inps.length

-- Constructs `invBitsStep` for `m = 0..r-1` computing all `!bitAt (wtVec x) p`.
private def buildInvBits {n : Nat} (wTrue wFalse : Nat) (thAll : List Nat) (r : Nat) :
    Nat → List (CircuitGate n) → List (Nat × Nat) → List (CircuitGate n) × List (Nat × Nat)
  | 0, gs, high => (gs, high)
  | k + 1, gs, high =>
      let m := r - (k + 1)
      let step := invBitsStep wTrue wFalse thAll r m gs high
      buildInvBits wTrue wFalse thAll r k step.1 step.2

private theorem bitAt_of_block_threshold (w p : Nat) :
    ((w / 2 ^ (p + 1)) * 2 ^ (p + 1) + 2 ^ p ≤ w) ↔ bitAt w p = true := by
  have hdm := Nat.div_add_mod w (2 ^ (p + 1))
  have hm := Nat.mod_lt w (Nat.pow_pos (n := p + 1) (by omega : 0 < 2))
  have hpow_p : 2 ^ (p + 1) = 2 ^ p * 2 := by simp [Nat.pow_succ]
  have hdiv1 : w / 2 ^ p = 2 * (w / 2 ^ (p + 1)) + (w % 2 ^ (p + 1)) / 2 ^ p := by
    calc w / 2 ^ p
        = (2 ^ (p + 1) * (w / 2 ^ (p + 1)) + w % 2 ^ (p + 1)) / 2 ^ p := by rw [hdm]
      _ = (2 ^ p * (2 * (w / 2 ^ (p + 1))) + w % 2 ^ (p + 1)) / 2 ^ p := by
          rw [hpow_p]; ring_nf
      _ = 2 * (w / 2 ^ (p + 1)) + (w % 2 ^ (p + 1)) / 2 ^ p := by
          rw [Nat.mul_add_div (Nat.pow_pos (by omega : 0 < 2))]
  simp only [bitAt, decide_eq_true_eq]
  rw [hdiv1]
  constructor
  · intro hle
    rw [Nat.mul_comm (w / 2 ^ (p + 1)) (2 ^ (p + 1))] at hle
    have hrem_p : 2 ^ p ≤ w % 2 ^ (p + 1) := by omega
    have hlt1 : w % 2 ^ (p + 1) < 2 * 2 ^ p := by
      have : 2 ^ (p + 1) = 2 * 2 ^ p := by simp [hpow_p, Nat.mul_comm]
      omega
    have hq1 : (w % 2 ^ (p + 1)) / 2 ^ p = 1 :=
      Nat.div_eq_of_lt_le (by simpa using hrem_p) (by omega)
    omega
  · intro hmod
    have hm_le : 2 ^ p ≤ w % 2 ^ (p + 1) := by
      by_contra hlt_p
      have : (w % 2 ^ (p + 1)) / 2 ^ p = 0 := Nat.div_eq_of_lt (by omega)
      omega
    rw [Nat.mul_comm (w / 2 ^ (p + 1)) (2 ^ (p + 1))]
    omega

private theorem buildInvBits_spec {n : Nat} (wTrue wFalse : Nat) (thAll : List Nat)
    (r : Nat) (x : Assignment n) (hr : wtVec x < 2 ^ r) :
    ∀ (k : Nat) (_hk : k ≤ r) (gs : List (CircuitGate n)) (high : List (Nat × Nat)),
      GatesWellFormed gs →
      wTrue < gs.length → wFalse < gs.length →
      (∀ v ∈ thAll, v < gs.length) →
      (evalWire gs x wTrue = true ∧ evalWire gs x wFalse = false) →
      (∀ t : Nat, evalWire gs x (thWireAt wTrue wFalse thAll t) = decide (t ≤ wtVec x)) →
      high.length = r - k →
      (∀ j : Nat, j < r - k → ∃ bq, (r - 1 - j, bq) ∈ high ∧ bq < gs.length ∧
        evalWire gs x bq = !(bitAt (wtVec x) (r - 1 - j))) →
      (∀ p ∈ high, p.1 < r ∧ r - (r - k) ≤ p.1 ∧ p.2 < gs.length ∧
        evalWire gs x p.2 = !(bitAt (wtVec x) p.1)) →
      let res := buildInvBits wTrue wFalse thAll r k gs high
      (∃ suf, gs ++ suf = res.1) ∧
      GatesWellFormed res.1 ∧
      negCount res.1 = negCount gs + k ∧
      res.2.length = r ∧
      (∀ p ∈ res.2, p.1 < r ∧ p.2 < res.1.length ∧
        evalWire res.1 x p.2 = !(bitAt (wtVec x) p.1)) ∧
      (∀ q : Nat, q < r → ∃ bq, (q, bq) ∈ res.2 ∧ bq < res.1.length ∧
        evalWire res.1 x bq = !(bitAt (wtVec x) q)) := by
  intro k
  induction k with
  | zero =>
      intro _ gs high hwf _ _ _ _ _ _ hfind hall
      dsimp only [buildInvBits]
      refine ⟨⟨[], by simp⟩, hwf, by simp, ?_, ?_, ?_⟩
      · simp_all
      · intro p hp
        obtain ⟨h1, _, h3, h4⟩ := hall p hp
        exact ⟨h1, h3, h4⟩
      · intro q hq
        have hj : r - 1 - q < r - 0 := by omega
        obtain ⟨bq, hmem, hbnd, hev⟩ := hfind (r - 1 - q) hj
        have hqq : r - 1 - (r - 1 - q) = q := by omega
        rw [hqq] at hmem hev
        exact ⟨bq, hmem, hbnd, hev⟩
  | succ k ih =>
      intro hk gs high hwf hwt hwf_f hth hbnd_eval hth_eval hlen hfind hall
      dsimp only [buildInvBits, invBitsStep]
      set curM := r - (k + 1)
      set p := r - 1 - curM
      let conjList := (List.range (2 ^ curM)).map fun u =>
        let zeros := high.filterMap fun (q, bq) =>
          if bitAt u (q - (p + 1)) == false then some bq else none
        thWireAt wTrue wFalse thAll (u * 2 ^ (p + 1) + 2 ^ p) :: zeros
      have hconj_refs : ∀ ins ∈ conjList, ∀ v ∈ ins, v < gs.length := by
        intro ins hins v hv
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hins
        rcases List.mem_cons.mp hv with rfl | hzm
        · exact thWireAt_lt thAll hwt hwf_f hth _
        · rcases List.mem_filterMap.mp hzm with ⟨⟨q, bq⟩, hqbm, hsome⟩
          dsimp only at hsome
          split at hsome
          · have hbv : bq = v := Option.some.inj hsome
            subst hbv; exact (hall (q, bq) hqbm).2.2.1
          · cases hsome
      have hd := pushDNF_spec gs hwf conjList hconj_refs
      obtain ⟨⟨suf2, hsuf2⟩, wf2, neg2, bnd2, eval2⟩ := hd
      set st2 := pushDNF gs conjList
      let gs3 := st2.1 ++ [CircuitGate.notGate st2.2]
      let bp := st2.1.length
      have hwf3 := gatesWellFormed_append_singleton wf2
        (show (CircuitGate.notGate st2.2).RefsLt _ from bnd2)
      have hsuf3 : gs ++ (suf2 ++ [CircuitGate.notGate st2.2]) = gs3 := by
        dsimp only [gs3]; rw [← hsuf2, List.append_assoc]
      have hpres_gs : ∀ v : Nat, v < gs.length → evalWire gs3 x v = evalWire gs x v := by
        intro v hv; rw [← hsuf3]; exact evalWire_append_left gs _ x hv
      have hneg3 : negCount gs3 = negCount gs + 1 := by
        change negCount (st2.1 ++ [CircuitGate.notGate st2.2]) = negCount gs + 1
        rw [negCount_append, neg2]
        simp [negCount, CircuitGate.isNot]
      have hgp_eval : evalWire gs3 x st2.2 = bitAt (wtVec x) p := by
        rw [evalWire_append_left st2.1 [CircuitGate.notGate st2.2] x bnd2, eval2 x]
        let u0 := wtVec x / 2 ^ (p + 1)
        have hu0_lt : u0 < 2 ^ curM := by
          have hp_add : curM + (p + 1) = r := by omega
          have hpow : 2 ^ r = 2 ^ curM * 2 ^ (p + 1) := by rw [← hp_add, Nat.pow_add]
          rw [hpow] at hr
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hr)
        suffices hiff :
            (conjList.any (fun ins => ins.all fun v => evalWire gs x v) = true) ↔
              (bitAt (wtVec x) p = true) by
          by_cases hb1 : conjList.any (fun ins => ins.all fun v => evalWire gs x v) = true
          · rw [hb1, hiff.mp hb1]
          · have hb1f : conjList.any (fun ins => ins.all fun v => evalWire gs x v) = false :=
              Bool.eq_false_iff.mpr hb1
            have hb2f : bitAt (wtVec x) p = false :=
              Bool.eq_false_iff.mpr fun h => hb1 (hiff.mpr h)
            rw [hb1f, hb2f]
        rw [List.any_eq_true]
        constructor
        · rintro ⟨ins, hins, hall_v⟩
          obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hins
          have hidx' : idx < 2 ^ curM := List.mem_range.mp hidx
          simp only [List.all_cons, Bool.and_eq_true, List.all_eq_true] at hall_v
          obtain ⟨hth_v, hzeros_v⟩ := hall_v
          rw [hth_eval] at hth_v
          simp only [decide_eq_true_eq] at hth_v
          have hsub_bits : ∀ j : Nat, j < curM → bitAt u0 j = true → bitAt idx j = true := by
            intro j hj hu0j
            by_contra hidxj
            have hidx_f : bitAt idx j = false := Bool.eq_false_iff.mpr hidxj
            have hj_find : r - 1 - (p + 1 + j) < curM := by omega
            obtain ⟨bq, hbq_mem, _, hbq_ev⟩ := hfind (r - 1 - (p + 1 + j)) hj_find
            have hq_id : r - 1 - (r - 1 - (p + 1 + j)) = p + 1 + j := by omega
            rw [hq_id] at hbq_mem hbq_ev
            have hbq_in_z : bq ∈ (high.filterMap fun (q, bq') =>
                if bitAt idx (q - (p + 1)) == false then some bq' else none) := by
              rw [List.mem_filterMap]
              refine ⟨(p + 1 + j, bq), hbq_mem, ?_⟩
              have hsub_q : p + 1 + j - (p + 1) = j := by omega
              simp [hsub_q, hidx_f]
            have hb_true := hzeros_v bq hbq_in_z
            rw [hbq_ev] at hb_true
            have hwt_bit : bitAt (wtVec x) (p + 1 + j) = true := by
              rw [Nat.add_comm (p + 1) j, ← bitAt_div_pow (wtVec x) (p + 1) j]; exact hu0j
            rw [hwt_bit] at hb_true
            cases hb_true
          have hu0_le : u0 ≤ idx := le_of_bitAt_subset curM u0 idx hu0_lt hidx' hsub_bits
          have hu0_eq : u0 = idx := by
            by_contra hne
            have hlt : u0 + 1 ≤ idx := by omega
            have hmul : (u0 + 1) * 2 ^ (p + 1) ≤ idx * 2 ^ (p + 1) :=
              Nat.mul_le_mul_right _ hlt
            have hdm := Nat.div_add_mod (wtVec x) (2 ^ (p + 1))
            have hm := Nat.mod_lt (wtVec x) (Nat.pow_pos (n := p + 1) (by omega : 0 < 2))
            have hidx_le : idx * 2 ^ (p + 1) ≤ wtVec x := by
              have h2p : 0 < 2 ^ p := Nat.pow_pos (by omega : 0 < 2)
              omega
            rw [Nat.mul_comm (2 ^ (p + 1)) (wtVec x / 2 ^ (p + 1))] at hdm
            rw [Nat.add_mul, Nat.one_mul] at hmul
            change u0 * 2 ^ (p + 1) + wtVec x % 2 ^ (p + 1) = wtVec x at hdm
            omega
          subst hu0_eq
          exact (bitAt_of_block_threshold (wtVec x) p).mp hth_v
        · intro hbit
          refine ⟨_, List.mem_map.mpr ⟨u0, List.mem_range.mpr hu0_lt, rfl⟩, ?_⟩
          simp only [List.all_cons, Bool.and_eq_true, List.all_eq_true]
          refine ⟨by
            rw [hth_eval, decide_eq_true_eq]; exact (bitAt_of_block_threshold (wtVec x) p).mpr hbit,
            fun bq hbq_in => ?_⟩
          rcases List.mem_filterMap.mp hbq_in with ⟨⟨q, bq'⟩, hq_mem, hsome⟩
          dsimp only at hsome
          split at hsome
          · rename_i hbit_f
            have hbv : bq' = bq := Option.some.inj hsome
            subst hbv
            have hq_spec := hall (q, bq') hq_mem
            rw [hq_spec.2.2.2]
            have hwt_q : bitAt (wtVec x) q = bitAt u0 (q - (p + 1)) := by
              rw [show u0 = wtVec x / 2 ^ (p + 1) from rfl,
                bitAt_div_pow (wtVec x) (p + 1) (q - (p + 1))]
              congr 1; omega
            simp only [beq_iff_eq] at hbit_f
            rw [hwt_q, hbit_f]
            rfl
          · cases hsome
      have hst2_eval : evalWire st2.1 x st2.2 = bitAt (wtVec x) p := by
        rw [← evalWire_append_left st2.1 [CircuitGate.notGate st2.2] x bnd2]
        exact hgp_eval
      have hbp_eval : evalWire gs3 x bp = !(bitAt (wtVec x) p) := by
        change evalWire (st2.1 ++ [CircuitGate.notGate st2.2]) x st2.1.length = !(bitAt (wtVec x) p)
        rw [evalWire_append_singleton, evalGate]
        change (! (evalWire st2.1 x st2.2)) = (! (bitAt (wtVec x) p))
        rw [hst2_eval]
      have hgs_le_gs3 : gs.length ≤ gs3.length := by
        rw [← hsuf3, List.length_append]
        exact Nat.le_add_right _ _
      have hbp_lt_gs3 : bp < gs3.length := by
        change st2.1.length < (st2.1 ++ [CircuitGate.notGate st2.2]).length
        simp
      have hih := ih (by omega) gs3 ((p, bp) :: high) hwf3
        (lt_of_lt_of_le hwt hgs_le_gs3) (lt_of_lt_of_le hwf_f hgs_le_gs3)
        (fun v hv => lt_of_lt_of_le (hth v hv) hgs_le_gs3)
        ⟨by rw [hpres_gs _ hwt]; exact hbnd_eval.1,
         by rw [hpres_gs _ hwf_f]; exact hbnd_eval.2⟩
        (fun t => by
          rw [hpres_gs _ (thWireAt_lt thAll hwt hwf_f hth t)]
          exact hth_eval t)
        (by rw [List.length_cons, hlen]; omega)
        (fun j hj => by
          by_cases hjm : j = curM
          · subst hjm
            exact ⟨bp, List.mem_cons_self, hbp_lt_gs3, hbp_eval⟩
          · have hj_lt : j < r - (k + 1) := by omega
            obtain ⟨bq, hbq_m, hbq_b, hbq_e⟩ := hfind j hj_lt
            refine ⟨bq, List.mem_cons_of_mem _ hbq_m, lt_of_lt_of_le hbq_b hgs_le_gs3, ?_⟩
            rw [hpres_gs _ hbq_b, hbq_e])
        (fun qb hqb => by
          rcases List.mem_cons.mp hqb with rfl | hm
          · refine ⟨by omega, by omega, hbp_lt_gs3, hbp_eval⟩
          · obtain ⟨h1, h2, h3, h4⟩ := hall qb hm
            refine ⟨h1, by omega, lt_of_lt_of_le h3 hgs_le_gs3, ?_⟩
            rw [hpres_gs _ h3, h4])
      obtain ⟨⟨sufK, hsufK⟩, kwf, kneg, klen, khall, kfind⟩ := hih
      dsimp only [gs3, bp] at hsufK hsuf3 kneg klen khall kfind
      refine ⟨⟨suf2 ++ [CircuitGate.notGate st2.2] ++ sufK, ?_⟩, kwf, ?_, klen, khall, kfind⟩
      · calc
          gs ++ (suf2 ++ [CircuitGate.notGate st2.2] ++ sufK)
              = (gs ++ (suf2 ++ [CircuitGate.notGate st2.2])) ++ sufK := by
                simp only [List.append_assoc]
          _ = (st2.1 ++ [CircuitGate.notGate st2.2]) ++ sufK := by rw [hsuf3]
          _ = _ := hsufK
      · rw [kneg, hneg3]; omega

private def invTermsAux {n : Nat} (wTrue wFalse r : Nat) (thI : List Nat)
    (high : List (Nat × Nat)) : Nat → List (CircuitGate n) → List (CircuitGate n) × List Nat
  | 0, gs => (gs, [])
  | k + 1, gs =>
      let (gs1, ws1) := invTermsAux wTrue wFalse r thI high k gs
      let c := 2 ^ r - 1 - k
      let ts := (List.range (2 ^ r)).filter fun t => decide (c ≤ t)
      let conjList := ts.map fun t =>
        high.filterMap fun (q, bq) => if bitAt t q then some bq else none
      let (gOr, leWire) := pushDNF gs1 conjList
      let gAnd := gOr ++ [.andList [leWire, thWireAt wTrue wFalse thI k]]
      (gAnd, gOr.length :: ws1)

-- Builds output `i` for `fischerInverter` comparing `wtVec x ≤ w0` and `w0 ≤ wtVec_without_i x`.
private def buildInvOutput {n : Nat} (wTrue wFalse r m : Nat) (inWires : List Nat)
    (high : List (Nat × Nat)) (i : Nat) (gs : List (CircuitGate n)) :
    List (CircuitGate n) × Nat :=
  let withoutI := ((List.range m).filter fun j => decide (j ≠ i)).filterMap fun j => inWires[j]?
  let (gs1, thI) := buildThresholds gs withoutI
  let (gs2, eqWires) := invTermsAux wTrue wFalse r thI high m gs1
  (gs2 ++ [.orList eqWires], gs2.length)

private theorem invTermsAux_spec {n : Nat} (wTrue wFalse r m : Nat) (hmr : m < 2 ^ r)
    (x : Assignment n) (gs0 gs1 : List (CircuitGate n)) (inWires : List Nat)
    (high : List (Nat × Nat)) (thI : List Nat) (wtAll wtWo : Nat)
    (hsuf01 : ∃ sufT, gs0 ++ sufT = gs1)
    (hwf1 : GatesWellFormed gs1) (hwt1 : wTrue < gs1.length) (hwf_f1 : wFalse < gs1.length)
    (hth_bnd : ∀ v ∈ thI, v < gs1.length)
    (heval_tf : evalWire gs1 x wTrue = true ∧ evalWire gs1 x wFalse = false)
    (htheval : ∀ w0 < m, evalWire gs1 x (thWireAt wTrue wFalse thI w0) = decide (w0 ≤ wtWo))
    (hwt_lt : wtAll < 2 ^ r)
    (hhall : ∀ p ∈ high, p.1 < r ∧ p.2 < gs0.length ∧ evalWire gs0 x p.2 = !(bitAt wtAll p.1))
    (hhigh : ∀ q : Nat, q < r → ∃ bq, (q, bq) ∈ high ∧ bq < gs0.length ∧
      evalWire gs0 x bq = !(bitAt wtAll q)) :
    ∀ (k : Nat) (_hk : k ≤ m),
      let res := invTermsAux wTrue wFalse r thI high k gs1
      (∃ suf, gs1 ++ suf = res.1) ∧
      GatesWellFormed res.1 ∧
      negCount res.1 = negCount gs1 ∧
      (∀ w ∈ res.2, w < res.1.length) ∧
      ((∃ w ∈ res.2, evalWire res.1 x w = true) ↔ ∃ w0 < k, wtAll ≤ w0 ∧ w0 ≤ wtWo)
  | 0, _ => by
      dsimp only [invTermsAux]
      exact ⟨⟨[], by simp⟩, hwf1, rfl, fun _ h => absurd h List.not_mem_nil,
        ⟨fun ⟨_, h, _⟩ => absurd h List.not_mem_nil, fun ⟨_, hw0, _⟩ => by omega⟩⟩
  | k + 1, hk => by
      dsimp only [invTermsAux]
      obtain ⟨sT, hsT⟩ := hsuf01
      have hpres01 : ∀ v < gs0.length, evalWire gs1 x v = evalWire gs0 x v := fun v hv => by
        rw [← hsT]; exact evalWire_append_left gs0 sT x hv
      have ih := invTermsAux_spec wTrue wFalse r m hmr x gs0 gs1 inWires high thI wtAll wtWo
        ⟨sT, hsT⟩ hwf1 hwt1 hwf_f1 hth_bnd heval_tf htheval hwt_lt hhall hhigh k (by omega)
      obtain ⟨⟨s1, hs1⟩, wf1, neg1, bnd1, ev1⟩ := ih
      set st1 := invTermsAux wTrue wFalse r thI high k gs1
      let c := 2 ^ r - 1 - k
      let ts := (List.range (2 ^ r)).filter fun t => decide (c ≤ t)
      let conjList := ts.map fun t =>
        high.filterMap fun (q, bq) => if bitAt t q then some bq else none
      have hconj_refs : ∀ ins ∈ conjList, ∀ v ∈ ins, v < st1.1.length := by
        intro ins hins v hv
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hins
        rcases List.mem_filterMap.mp hv with ⟨⟨q, bq⟩, hqb, hsome⟩
        dsimp only at hsome
        split at hsome
        · have hbv : bq = v := Option.some.inj hsome
          subst hbv
          rw [← hs1, ← hsT]; simp; have := (hhall (q, bq) hqb).2.1; omega
        · cases hsome
      have hd := pushDNF_spec st1.1 wf1 conjList hconj_refs
      obtain ⟨⟨sD, hsD⟩, dwf, dneg, dbnd, deval⟩ := hd
      set pOr := pushDNF st1.1 conjList
      have hth_k_lt1 : thWireAt wTrue wFalse thI k < gs1.length :=
        thWireAt_lt thI hwt1 hwf_f1 hth_bnd k
      have hth_k_or : thWireAt wTrue wFalse thI k < pOr.1.length := by
        rw [← hsD, ← hs1]; simp; omega
      let gAnd := pOr.1 ++ [CircuitGate.andList [pOr.2, thWireAt wTrue wFalse thI k]]
      have hwfAnd := gatesWellFormed_append_singleton dwf
        (show (CircuitGate.andList [pOr.2, thWireAt wTrue wFalse thI k]).RefsLt _ from by
          intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl <;> assumption)
      have hsufD : st1.1 ++ (sD ++ [CircuitGate.andList [pOr.2, thWireAt wTrue wFalse thI k]]) =
          gAnd := by
        simp [gAnd, ← hsD, List.append_assoc]
      have hpres_gs0 : ∀ v < gs0.length, evalWire st1.1 x v = evalWire gs0 x v := fun v hv => by
        rw [← hs1, evalWire_append_left gs1 s1 x (by rw [← hsT]; simp; omega), hpres01 v hv]
      have heqWire_eval : evalWire gAnd x pOr.1.length = decide (wtAll ≤ k ∧ k ≤ wtWo) := by
        simp only [gAnd, evalWire_append_singleton, evalGate, List.all_cons, List.all_nil,
          Bool.and_true]
        have hle_part : (evalWireList pOr.1 x).getD pOr.2 false = decide (wtAll ≤ k) := by
          change evalWire pOr.1 x pOr.2 = decide (wtAll ≤ k)
          rw [deval x]
          have hc_equiv : wtAll ≤ k ↔ c ≤ 2 ^ r - 1 - wtAll := by dsimp only [c]; omega
          by_cases hle : wtAll ≤ k
          · rw [decide_eq_true hle, List.any_eq_true]
            let t0 := 2 ^ r - 1 - wtAll
            refine ⟨high.filterMap (fun (q, bq) => if bitAt t0 q then some bq else none),
              List.mem_map.mpr ⟨t0, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
                decide_eq_true (hc_equiv.mp hle)⟩, rfl⟩, ?_⟩
            rw [List.all_eq_true]
            intro v hv
            rcases List.mem_filterMap.mp hv with ⟨⟨q, bq⟩, hqb, hsome⟩
            dsimp only at hsome
            split at hsome
            · rename_i hbit1
              have hbv : bq = v := Option.some.inj hsome
              subst hbv
              have hspec := hhall (q, bq) hqb
              rw [hpres_gs0 bq hspec.2.1, hspec.2.2, ← bitAt_compl_pow r wtAll q hwt_lt hspec.1]
              exact hbit1
            · cases hsome
          · rw [decide_eq_false hle]
            apply Bool.eq_false_iff.mpr
            intro htrue
            rw [List.any_eq_true] at htrue
            obtain ⟨ins, hins, hall_v⟩ := htrue
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hins
            simp only [ts, List.mem_filter, List.mem_range, decide_eq_true_eq] at ht
            rw [List.all_eq_true] at hall_v
            have hsub_t : ∀ q : Nat, q < r → bitAt t q = true →
                bitAt (2 ^ r - 1 - wtAll) q = true := by
              intro q hq hbit_t
              obtain ⟨bq, hqb_m, hqb_b, hqb_e⟩ := hhigh q hq
              have hv_in : bq ∈ high.filterMap (fun (q', bq') =>
                  if bitAt t q' then some bq' else none) := by
                rw [List.mem_filterMap]; exact ⟨(q, bq), hqb_m, by simp [hbit_t]⟩
              have hb_true := hall_v bq hv_in
              rw [hpres_gs0 bq hqb_b, hqb_e, ← bitAt_compl_pow r wtAll q hwt_lt hq] at hb_true
              exact hb_true
            have hle_b := le_of_bitAt_subset r t (2 ^ r - 1 - wtAll) ht.1 (by omega) hsub_t
            exact hle (hc_equiv.mpr (le_trans ht.2 hle_b))
        have hwo_part : (evalWireList pOr.1 x).getD (thWireAt wTrue wFalse thI k) false =
            decide (k ≤ wtWo) := by
          change evalWire pOr.1 x (thWireAt wTrue wFalse thI k) = decide (k ≤ wtWo)
          rw [← hsD, evalWire_append_left st1.1 sD x (by rw [← hs1]; simp; omega),
            ← hs1, evalWire_append_left gs1 s1 x hth_k_lt1, htheval k (by omega)]
        rw [hle_part, hwo_part]
        by_cases h1 : wtAll ≤ k <;> by_cases h2 : k ≤ wtWo <;> simp [h1, h2]
      have hsD_neg : negCount sD = 0 := by
        have := dneg
        rw [← hsD, negCount_append] at this
        omega
      refine ⟨⟨s1 ++ sD ++ [CircuitGate.andList [pOr.2, thWireAt wTrue wFalse thI k]], by
          calc gs1 ++ (s1 ++ sD ++ [CircuitGate.andList [pOr.2, thWireAt wTrue wFalse thI k]])
              = (gs1 ++ s1) ++ (sD ++ [CircuitGate.andList [pOr.2, thWireAt wTrue wFalse thI k]]) := by
                simp only [List.append_assoc]
            _ = st1.1 ++ (sD ++ [CircuitGate.andList [pOr.2, thWireAt wTrue wFalse thI k]]) := by
                rw [hs1]
            _ = gAnd := hsufD⟩,
        hwfAnd, by
          change negCount gAnd = negCount gs1
          rw [← hsufD, negCount_append, negCount_append, neg1, hsD_neg]
          simp [negCount, CircuitGate.isNot], ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hwm
        · simp
        · change _ < gAnd.length
          rw [← hsufD]; simp; exact lt_of_lt_of_le (bnd1 w hwm) (Nat.le_add_right _ _)
      · simp only [List.mem_cons, exists_eq_or_imp]
        change (evalWire gAnd x pOr.1.length = true ∨ ∃ w ∈ st1.2, evalWire gAnd x w = true) ↔ _
        rw [heqWire_eval, decide_eq_true_eq]
        constructor
        · rintro (⟨hwt_k, hk_wo⟩ | ⟨w, hw, hwev⟩)
          · exact ⟨k, Nat.lt_succ_self k, hwt_k, hk_wo⟩
          · change evalWire gAnd x w = true at hwev
            rw [← hsufD, evalWire_append_left st1.1 _ x (bnd1 w hw)] at hwev
            obtain ⟨w0, hw0k, h1, h2⟩ := ev1.mp ⟨w, hw, hwev⟩
            exact ⟨w0, Nat.lt_succ_of_lt hw0k, h1, h2⟩
        · rintro ⟨w0, hw0k, h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hw0k with hlt | rfl
          · right
            obtain ⟨w, hw, hwev⟩ := ev1.mpr ⟨w0, hlt, h1, h2⟩
            refine ⟨w, hw, ?_⟩
            rw [← hsufD, evalWire_append_left st1.1 _ x (bnd1 w hw)]; exact hwev
          · exact Or.inl ⟨h1, h2⟩

private theorem buildInvOutput_spec {n : Nat} (wTrue wFalse r m i : Nat) (hi : i < m)
    (hmr : m < 2 ^ r) (x : Assignment n)
    (gs : List (CircuitGate n)) (inWires : List Nat) (high : List (Nat × Nat))
    (hwf : GatesWellFormed gs)
    (hwt : wTrue < gs.length) (hwf_f : wFalse < gs.length)
    (heval_tf : evalWire gs x wTrue = true ∧ evalWire gs x wFalse = false)
    (hinW_len : inWires.length = m)
    (hinW_bnd : ∀ v ∈ inWires, v < gs.length)
    (hhall : ∀ p ∈ high, p.1 < r ∧ p.2 < gs.length ∧
      evalWire gs x p.2 = !(bitAt (inWires.countP (fun v => evalWire gs x v)) p.1))
    (hhigh : ∀ q : Nat, q < r → ∃ bq, (q, bq) ∈ high ∧ bq < gs.length ∧
      evalWire gs x bq = !(bitAt (inWires.countP (fun v => evalWire gs x v)) q)) :
    let res := buildInvOutput wTrue wFalse r m inWires high i gs
    (∃ suf, gs ++ suf = res.1) ∧
    GatesWellFormed res.1 ∧
    negCount res.1 = negCount gs ∧
    res.2 < res.1.length ∧
    evalWire res.1 x res.2 = !(evalWire gs x (inWires[i]'(by omega))) := by
  dsimp only [buildInvOutput]
  set withoutI := ((List.range m).filter fun j => decide (j ≠ i)).filterMap fun j => inWires[j]?
  have hwo_bnd : ∀ v ∈ withoutI, v < gs.length := by
    intro v hv
    rw [List.mem_filterMap] at hv
    obtain ⟨j, _, hsome⟩ := hv
    exact hinW_bnd v (List.mem_of_getElem? hsome)
  have hth := buildThresholds_spec gs hwf withoutI hwo_bnd
  obtain ⟨⟨sufT, hsufT⟩, th_wf, th_neg, th_len, th_bnd, th_eval⟩ := hth
  set stT := buildThresholds gs withoutI
  have hpresT : ∀ v < gs.length, evalWire stT.1 x v = evalWire gs x v := by
    intro v hv; rw [← hsufT]; exact evalWire_append_left gs sufT x hv
  have hwo_count : withoutI.countP (fun v => evalWire gs x v) +
      (if evalWire gs x (inWires[i]'(by omega)) then 1 else 0) =
      inWires.countP (fun v => evalWire gs x v) := by
    have hin_range : inWires = (List.range m).filterMap (fun j => inWires[j]?) := by
      clear hsufT th_wf th_neg th_len th_bnd th_eval hwo_bnd
      have htake : ∀ k, k ≤ inWires.length →
          inWires.take k = (List.range k).filterMap (fun j => inWires[j]?) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
            rw [List.range_succ, List.filterMap_append,
              List.take_succ_eq_append_getElem (by omega), ih (by omega)]
            simp only [List.filterMap, List.getElem?_eq_getElem (by omega : k < inWires.length)]
      have hm := htake m (by omega)
      rwa [List.take_of_length_le (by omega)] at hm
    have aux : ∀ (l : List Nat), l.Nodup → i ∈ l →
        (l.filterMap fun j => inWires[j]?).countP (fun v => evalWire gs x v) =
        ((l.filter fun j => decide (j ≠ i)).filterMap fun j => inWires[j]?).countP
          (fun v => evalWire gs x v) +
        (if evalWire gs x (inWires[i]'(by omega)) then 1 else 0) := by
      intro l hnd hil
      induction l with
      | nil => cases hil
      | cons a as ih =>
          have hnd_a := List.nodup_cons.mp hnd
          rcases List.mem_cons.mp hil with rfl | hmem
          · have hf : ((i :: as).filter fun j => decide (j ≠ i)) = as := by
              rw [List.filter_cons, decide_eq_false (by omega : ¬ (i ≠ i))]
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact List.filter_eq_self.mpr fun j hj => by simp [ne_of_mem_of_not_mem hj hnd_a.1]
            rw [hf]
            simp only [List.filterMap, List.getElem?_eq_getElem (by omega : i < inWires.length),
              List.countP_cons]
          · have hne : a ≠ i := fun heq => hnd_a.1 (heq ▸ hmem)
            rw [List.filter_cons, decide_eq_true hne]
            simp only [↓reduceIte]
            cases hopt : inWires[a]? with
            | none =>
                simp only [List.filterMap, hopt]
                exact ih hnd_a.2 hmem
            | some v =>
                simp only [List.filterMap, hopt, List.countP_cons]
                rw [ih hnd_a.2 hmem]; omega
    have ha := (aux (List.range m) List.nodup_range (List.mem_range.mpr hi)).symm
    change withoutI.countP (fun v => evalWire gs x v) +
        (if evalWire gs x (inWires[i]'(by omega)) then 1 else 0) =
        ((List.range m).filterMap fun j => inWires[j]?).countP (fun v => evalWire gs x v) at ha
    rw [ha, ← hin_range]
  set wtAll := inWires.countP (fun v => evalWire gs x v)
  set wtWo := withoutI.countP (fun v => evalWire gs x v)
  have hwt_lt : wtAll < 2 ^ r := by
    have := List.countP_le_length (p := fun v => evalWire gs x v) (l := inWires)
    omega
  have hwtT : wTrue < stT.1.length := by rw [← hsufT]; simp; omega
  have hwfT : wFalse < stT.1.length := by rw [← hsufT]; simp; omega
  have hth_ev_all : ∀ w0 < m,
      evalWire stT.1 x (thWireAt wTrue wFalse stT.2 w0) = decide (w0 ≤ wtWo) := by
    intro w0 _
    cases hw0v : w0 with
    | zero => simp [thWireAt, hpresT wTrue hwt, heval_tf.1]
    | succ w0' =>
        dsimp only [thWireAt]
        by_cases hw_len : w0' < stT.2.length
        · simp only [hw_len, ↓reduceDIte]
          rw [th_eval x w0' hw_len]
        · have hwo_cap : wtWo ≤ withoutI.length := List.countP_le_length
          simp only [hw_len, ↓reduceDIte]
          rw [hpresT wFalse hwf_f, heval_tf.2]
          have hnot : ¬ (w0' + 1 ≤ wtWo) := by omega
          simp [hnot]
  have hit := invTermsAux_spec wTrue wFalse r m hmr x gs stT.1 inWires high stT.2 wtAll wtWo
    ⟨sufT, hsufT⟩ th_wf hwtT hwfT th_bnd ⟨by rw [hpresT _ hwt]; exact heval_tf.1,
     by rw [hpresT _ hwf_f]; exact heval_tf.2⟩ hth_ev_all hwt_lt hhall hhigh m (le_refl m)
  obtain ⟨⟨sufL, hsufL⟩, lwf, lneg, lbnd, leval⟩ := hit
  set stL := invTermsAux wTrue wFalse r stT.2 high m stT.1
  have hwfOut := gatesWellFormed_append_singleton lwf
    (show (CircuitGate.orList stL.2).RefsLt _ from lbnd)
  change gs ++ sufT = stT.1 at hsufT
  change stT.1 ++ sufL = stL.1 at hsufL
  refine ⟨⟨sufT ++ sufL ++ [CircuitGate.orList stL.2],
      calc gs ++ (sufT ++ sufL ++ [CircuitGate.orList stL.2])
          = (gs ++ sufT) ++ (sufL ++ [CircuitGate.orList stL.2]) := by
            simp only [List.append_assoc]
        _ = stT.1 ++ (sufL ++ [CircuitGate.orList stL.2]) := by rw [hsufT]
        _ = stL.1 ++ [CircuitGate.orList stL.2] := by rw [← List.append_assoc, hsufL]⟩,
    hwfOut, by rw [negCount_append, lneg, th_neg]; simp [negCount, CircuitGate.isNot],
    by simp, ?_⟩
  simp only [evalWire_append_singleton, evalGate]
  cases hxi : evalWire gs x (inWires[i]'(by omega)) with
  | false =>
      have hwt_eq : wtWo = wtAll := by
        dsimp only [wtWo, wtAll]
        have hwc := hwo_count
        simp only [hxi, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hwc
        exact hwc
      have hwt_lt_m : wtAll < m := by
        have hwo_len : withoutI.length ≤ m - 1 := by
          have aux : ∀ l : List Nat, l.Nodup → i ∈ l →
              (l.filter fun j => decide (j ≠ i)).length + 1 = l.length := by
            intro l hnd hil
            induction l with
            | nil => cases hil
            | cons a as iha =>
                have hnd_a := List.nodup_cons.mp hnd
                rcases List.mem_cons.mp hil with rfl | hm
                · have : ((i :: as).filter fun j => decide (j ≠ i)) = as := by
                    rw [List.filter_cons, decide_eq_false (by omega : ¬ (i ≠ i))]
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    exact List.filter_eq_self.mpr fun j hj => by
                      simp [ne_of_mem_of_not_mem hj hnd_a.1]
                  rw [this]; simp
                · have hne : a ≠ i := fun h => hnd_a.1 (h ▸ hm)
                  rw [List.filter_cons, decide_eq_true hne]
                  simp only [↓reduceIte, List.length_cons]
                  have := iha hnd_a.2 hm
                  omega
          have h1 := aux (List.range m) List.nodup_range (List.mem_range.mpr hi)
          have hfm := List.length_filterMap_le (fun j => inWires[j]?)
            ((List.range m).filter fun j => decide (j ≠ i))
          change withoutI.length ≤ ((List.range m).filter fun j => decide (j ≠ i)).length at hfm
          simp only [List.length_range] at h1
          omega
        have hwo_cnt := List.countP_le_length (p := fun v => evalWire gs x v) (l := withoutI)
        omega
      simp only [Bool.not_false]
      rw [List.any_eq_true]
      exact leval.mpr ⟨wtAll, hwt_lt_m, le_refl wtAll, by omega⟩
  | true =>
      have hwt_gt : wtWo + 1 = wtAll := by
        dsimp only [wtWo, wtAll]
        have hwc := hwo_count
        simp only [hxi, ↓reduceIte] at hwc
        exact hwc
      simp only [Bool.not_true]
      apply Bool.eq_false_iff.mpr
      intro htrue
      rw [List.any_eq_true] at htrue
      obtain ⟨w0, _, h1, h2⟩ := leval.mp htrue
      omega

private def buildOutWires {n : Nat} (wTrue wFalse r m : Nat) (inWires : List Nat)
    (high : List (Nat × Nat)) : Nat → List (CircuitGate n) → List (CircuitGate n) × List Nat
  | 0, gs => (gs, [])
  | k + 1, gs =>
      let (gs1, ws1) := buildOutWires wTrue wFalse r m inWires high k gs
      let res := buildInvOutput wTrue wFalse r m inWires high k gs1
      (res.1, ws1 ++ [res.2])

/-- **Inlined Fischer `[11]` (1975) Multi-Output Inverter:** builds a well-formed AND/OR/NOT circuit
inverting `m` input bits simultaneously using at most `Nat.clog 2 (m + 1)` negation gates. -/
def fischerInverter (m : Nat) : MultiAndOrNegDAG m m :=
  let r := Nat.clog 2 (m + 1)
  let gs0 := (List.finRange m).map CircuitGate.input ++ [.const true, .const false]
  let wTrue := m
  let wFalse := m + 1
  let inWires := List.range m
  let (gs1, thAll) := buildThresholds gs0 inWires
  let (gs2, high) := buildInvBits wTrue wFalse thAll r r gs1 []
  let (gs3, outWires) := buildOutWires wTrue wFalse r m inWires high m gs2
  { gates := gs3, outputs := fun i => outWires[i.1]! }

private theorem thWireAt_eq_of_build {n : Nat} (gs : List (CircuitGate n)) (wTrue wFalse : Nat)
    (inps th : List Nat) (x : Assignment n)
    (ht : evalWire gs x wTrue = true) (hf : evalWire gs x wFalse = false)
    (hlen : th.length = inps.length)
    (heval : ∀ (k : Nat) (hk : k < th.length),
      evalWire gs x th[k] = decide (k + 1 ≤ inps.countP (fun v => evalWire gs x v)))
    (t : Nat) :
    evalWire gs x (thWireAt wTrue wFalse th t) =
      decide (t ≤ inps.countP (fun v => evalWire gs x v)) := by
  cases t with
  | zero => simp [thWireAt, ht]
  | succ t' =>
      dsimp only [thWireAt]
      by_cases hlt : t' < th.length
      · simp only [hlt, ↓reduceDIte]; exact heval t' hlt
      · have hle : inps.countP (fun v => evalWire gs x v) ≤ inps.length := List.countP_le_length
        simp only [hlt, ↓reduceDIte, hf]
        have hnot : ¬ (t' + 1 ≤ inps.countP (fun v => evalWire gs x v)) := by omega
        simp [hnot]

/-- Correctness and negation bound (`≤ Nat.clog 2 (m + 1)`) for `fischerInverter`. -/
theorem fischerInverter_spec (m : Nat) :
    (fischerInverter m).WellFormed ∧
    (fischerInverter m).negGates ≤ Nat.clog 2 (m + 1) ∧
    ∀ (x : Assignment m) (i : Fin m), (fischerInverter m).eval x i = !x i := by
  dsimp only [fischerInverter, MultiAndOrNegDAG.WellFormed, MultiAndOrNegDAG.negGates,
    MultiAndOrNegDAG.eval]
  set r := Nat.clog 2 (m + 1)
  let gs0 : List (CircuitGate m) :=
    (List.finRange m).map CircuitGate.input ++ [.const true, .const false]
  have hgs0_len : gs0.length = m + 2 := by simp [gs0]
  have hwf0 : GatesWellFormed gs0 := by
    intro i hi
    rcases Nat.lt_or_ge i m with him | him
    · have : gs0[i] = CircuitGate.input ⟨i, him⟩ := by simp [gs0, List.getElem_append_left, him]
      rw [this]; trivial
    · have hi1 : i = m ∨ i = m + 1 := by simp [hgs0_len] at hi; omega
      rcases hi1 with rfl | rfl <;> simp [gs0, CircuitGate.RefsLt]
  have hneg0 : negCount gs0 = 0 := by
    simp only [gs0, negCount, List.countP_append, List.countP_map, List.countP_cons, List.countP_nil]
    have : (List.finRange m).countP (CircuitGate.isNot ∘ CircuitGate.input) = 0 :=
      List.countP_eq_zero.mpr fun _ _ => by simp [CircuitGate.isNot]
    simp [this, CircuitGate.isNot]
  have hinW_bnd : ∀ v ∈ List.range m, v < gs0.length := fun v hv => by
    have := List.mem_range.mp hv; omega
  have hth := buildThresholds_spec gs0 hwf0 (List.range m) hinW_bnd
  obtain ⟨⟨suf1, hsuf1⟩, wf1, neg1, len1, bnd1, eval1⟩ := hth
  set st1 := buildThresholds gs0 (List.range m)
  have hwt1 : m < st1.1.length := by rw [← hsuf1]; simp [hgs0_len]; omega
  have hwf1 : m + 1 < st1.1.length := by rw [← hsuf1]; simp [hgs0_len]; omega
  have hpres0 : ∀ x v, v < gs0.length → evalWire st1.1 x v = evalWire gs0 x v := fun x v hv => by
    rw [← hsuf1]; exact evalWire_append_left gs0 suf1 x hv
  have hwt_val0 : ∀ x, evalWire gs0 x m = true := fun x => by
    have hsplit : gs0 =
        (((List.finRange m).map CircuitGate.input) ++ [.const true]) ++ [.const false] := by
      simp [gs0, List.append_assoc]
    have hm_len : ((List.finRange m).map (CircuitGate.input (n := m))).length = m := by simp
    have hst := evalWire_append_singleton
      ((List.finRange m).map (CircuitGate.input (n := m))) (.const true) x
    rw [hm_len] at hst
    change evalWire gs0 x m = true
    rw [hsplit, evalWire_append_left _ [.const false] x (by simp), hst]
    rfl
  have hwf_val0 : ∀ x, evalWire gs0 x (m + 1) = false := fun x => by
    have hsplit : gs0 =
        ((List.finRange m).map CircuitGate.input ++ [(CircuitGate.const true : CircuitGate m)]) ++
          [.const false] := by
      simp [gs0, List.append_assoc]
    have hm1_len : ((List.finRange m).map (CircuitGate.input (n := m)) ++
        [(CircuitGate.const true : CircuitGate m)]).length = m + 1 := by simp
    have hst := evalWire_append_singleton
      ((List.finRange m).map (CircuitGate.input (n := m)) ++
        [(CircuitGate.const true : CircuitGate m)]) (.const false) x
    rw [hm1_len] at hst
    change evalWire gs0 x (m + 1) = false
    rw [hsplit, hst]
    rfl
  have hin_val0 : ∀ (x : Assignment m) (j : Nat) (hj : j < m), evalWire gs0 x j = x ⟨j, hj⟩ := by
    intro x j hj
    have hsplit : gs0 = ((List.finRange m).map CircuitGate.input) ++ [.const true, .const false] := rfl
    change evalWire gs0 x j = x ⟨j, hj⟩
    rw [hsplit, evalWire_append_left _ [.const true, .const false] x (by simp; exact hj)]
    have hex_inp : ∀ (l : List (Fin m)) (k : Nat) (hk : k < l.length),
        evalWire (l.map CircuitGate.input) x k = x l[k] := by
      intro l
      induction l using List.reverseRecOn with
      | nil => intro _ hk; simp at hk
      | append_singleton l' a ih =>
          intro k hk
          simp only [List.map_append, List.map_singleton, List.length_append,
            List.length_singleton] at hk ⊢
          by_cases hkl : k < l'.length
          · rw [evalWire_append_left _ [CircuitGate.input a] x (by simp; exact hkl), ih k hkl,
              List.getElem_append_left hkl]
          · have heq : k = l'.length := by omega
            subst heq
            have hl_len : (l'.map (CircuitGate.input (n := m))).length = l'.length := by simp
            have hst := evalWire_append_singleton
              (l'.map (CircuitGate.input (n := m))) (.input a) x
            rw [hl_len] at hst
            rw [hst]
            simp [evalGate]
    have he := hex_inp (List.finRange m) j (by simpa using hj)
    simp only [List.getElem_finRange] at he
    exact he
  have hcnt_wt : ∀ x : Assignment m, (List.range m).countP (fun v => evalWire gs0 x v) = wtVec x := by
    intro x
    clear hsuf1 wf1 neg1 len1 bnd1 eval1 hpres0 hwt1 hwf1
    rw [show List.range m = (List.finRange m).map Fin.val by
      refine List.ext_getElem (by simp) fun j h1 h2 => by simp]
    rw [List.countP_map]
    refine List.countP_congr ?_
    intro i _
    simp [hin_val0 x i.1 i.2]
  have hpow_r : m < 2 ^ r := by
    have hclog : m + 1 ≤ 2 ^ r := Nat.le_pow_clog (by omega : 1 < 2) (m + 1)
    omega
  have hinv : ∀ x : Assignment m,
      let st2 := buildInvBits m (m + 1) st1.2 r r st1.1 []
      (∃ suf, st1.1 ++ suf = st2.1) ∧
      GatesWellFormed st2.1 ∧
      negCount st2.1 = r ∧
      st2.2.length = r ∧
      (∀ p ∈ st2.2, p.1 < r ∧ p.2 < st2.1.length ∧
        evalWire st2.1 x p.2 = !(bitAt (wtVec x) p.1)) ∧
      (∀ q : Nat, q < r → ∃ bq, (q, bq) ∈ st2.2 ∧ bq < st2.1.length ∧
        evalWire st2.1 x bq = !(bitAt (wtVec x) q)) := by
    intro x
    have hb := buildInvBits_spec m (m + 1) st1.2 r x (lt_of_le_of_lt (wtVec_le x) hpow_r) r
      (le_refl r) st1.1 [] wf1 hwt1 hwf1 bnd1
      ⟨by rw [hpres0 x m (by omega)]; exact hwt_val0 x,
       by rw [hpres0 x (m + 1) (by omega)]; exact hwf_val0 x⟩
      (fun t => by
        rw [thWireAt_eq_of_build st1.1 m (m + 1) (List.range m) st1.2 x
          (by rw [hpres0 x m (by omega)]; exact hwt_val0 x)
          (by rw [hpres0 x (m + 1) (by omega)]; exact hwf_val0 x)
          len1
          (fun k hk => by
            rw [eval1 x k hk]
            have hc_eq : (List.range m).countP (fun v => evalWire st1.1 x v) =
                (List.range m).countP (fun v => evalWire gs0 x v) :=
              List.countP_congr fun v hv => by simp [hpres0 x v (hinW_bnd v hv)]
            rw [hc_eq])
          t]
        have hc_eq : (List.range m).countP (fun v => evalWire st1.1 x v) = wtVec x := by
          rw [← hcnt_wt x]
          refine List.countP_congr ?_
          intro v hv; simp [hpres0 x v (hinW_bnd v hv)]
        rw [hc_eq])
      (by simp) (fun _ h => by simp at h) (fun _ h => by cases h)
    simpa [neg1, hneg0] using hb
  set st2 := buildInvBits m (m + 1) st1.2 r r st1.1 []
  have hout_spec : ∀ (k : Nat) (hk : k ≤ m),
      let res := buildOutWires m (m + 1) r m (List.range m) st2.2 k st2.1
      (∃ suf, st2.1 ++ suf = res.1) ∧
      GatesWellFormed res.1 ∧
      negCount res.1 = r ∧
      res.2.length = k ∧
      (∀ w ∈ res.2, w < res.1.length) ∧
      (∀ (x : Assignment m) (j : Nat) (hj : j < k),
        evalWire res.1 x res.2[j]! = !x ⟨j, Nat.lt_of_lt_of_le hj hk⟩) := by
    intro k
    induction k with
    | zero =>
        intro _; dsimp only [buildOutWires]
        obtain ⟨_, wf2, neg2, _⟩ := hinv (fun _ => false)
        exact ⟨⟨[], by simp⟩, wf2, neg2, rfl, fun _ h => absurd h List.not_mem_nil, fun _ _ hj => by omega⟩
    | succ k ih =>
        intro hk; dsimp only [buildOutWires]
        obtain ⟨⟨s1, hs1⟩, wf_1, neg_1, len_1, bnd_1, ev_1⟩ := ih (by omega)
        set st_prev := buildOutWires m (m + 1) r m (List.range m) st2.2 k st2.1
        have hout_x : ∀ x : Assignment m,
            let rO := buildInvOutput m (m + 1) r m (List.range m) st2.2 k st_prev.1
            (∃ suf, st_prev.1 ++ suf = rO.1) ∧ GatesWellFormed rO.1 ∧
            negCount rO.1 = r ∧ rO.2 < rO.1.length ∧ evalWire rO.1 x rO.2 = !x ⟨k, by omega⟩ := by
          intro x
          obtain ⟨⟨s2, hs2⟩, _, _, _, hhall2, hhigh2⟩ := hinv x
          change st2.1 ++ s1 = st_prev.1 at hs1
          change st1.1 ++ s2 = st2.1 at hs2
          change gs0 ++ suf1 = st1.1 at hsuf1
          have hpres_acc : ∀ v < st2.1.length, evalWire st_prev.1 x v = evalWire st2.1 x v :=
            fun v hv => by rw [← hs1]; exact evalWire_append_left st2.1 s1 x hv
          have hpres_acc0 : ∀ v < gs0.length, evalWire st_prev.1 x v = evalWire gs0 x v := fun v hv => by
            rw [← hs1, ← hs2, ← hsuf1, List.append_assoc, List.append_assoc]
            exact evalWire_append_left gs0 _ x hv
          have hwt_acc : m < st_prev.1.length := by rw [← hs1, ← hs2, ← hsuf1]; simp [hgs0_len]; omega
          have hwf_acc : m + 1 < st_prev.1.length := by rw [← hs1, ← hs2, ← hsuf1]; simp [hgs0_len]; omega
          have hin_bnd : ∀ v ∈ List.range m, v < st_prev.1.length := fun v hv => by
            rw [← hs1, ← hs2, ← hsuf1]; simp
            exact lt_of_lt_of_le (hinW_bnd v hv) (Nat.le_add_right _ _)
          have hcnt_acc : (List.range m).countP (fun v => evalWire st_prev.1 x v) = wtVec x := by
            rw [← hcnt_wt x]; exact List.countP_congr fun v hv => by simp [hpres_acc0 v (hinW_bnd v hv)]
          have hb := buildInvOutput_spec m (m + 1) r m k (by omega) hpow_r x st_prev.1
            (List.range m) st2.2 wf_1 hwt_acc hwf_acc
            ⟨by rw [hpres_acc0 m (by omega)]; exact hwt_val0 x,
             by rw [hpres_acc0 (m + 1) (by omega)]; exact hwf_val0 x⟩
            (by simp) hin_bnd
            (fun p hp => by
              obtain ⟨h1, h2, h3⟩ := hhall2 p hp
              refine ⟨h1, by rw [← hs1]; simp; omega, ?_⟩; rw [hpres_acc p.2 h2, h3, hcnt_acc])
            (fun q hq => by
              obtain ⟨bq, hbm, hbb, hbe⟩ := hhigh2 q hq
              refine ⟨bq, hbm, by rw [← hs1]; simp; omega, ?_⟩; rw [hpres_acc bq hbb, hbe, hcnt_acc])
          obtain ⟨hsufO, wfO, negO, bndO, evalO⟩ := hb
          refine ⟨hsufO, wfO, by rw [negO, neg_1], bndO, ?_⟩
          rw [evalO]; simp only [List.getElem_range]; rw [hpres_acc0 k (by omega), hin_val0 x k (by omega)]
        obtain ⟨⟨sO, hsO⟩, wfO, negO, bndO, _⟩ := hout_x (fun _ => false)
        set rO := buildInvOutput m (m + 1) r m (List.range m) st2.2 k st_prev.1
        refine ⟨⟨s1 ++ sO, by rw [← hsO, ← hs1, List.append_assoc]⟩, wfO, negO,
          by simp [len_1], fun w hw => ?_, fun x j hj => ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hw
          rcases hw with h | rfl
          · rw [← hsO]; simp; exact lt_of_lt_of_le (bnd_1 w h) (Nat.le_add_right _ _)
          · exact bndO
        · by_cases hjk : j < k
          · have hj1 : j < st_prev.2.length := by rw [len_1]; exact hjk
            have hj2 : j < (st_prev.2 ++ [rO.2]).length := by simp; omega
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some,
              List.getElem_append_left hj1, ← hsO,
              evalWire_append_left st_prev.1 sO x (bnd_1 _ (List.getElem_mem hj1))]
            have hev := ev_1 x j hjk
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj1,
              Option.getD_some] at hev
            exact hev
          · have heq : j = k := by omega
            subst heq
            let ws := st_prev.2 ++ [rO.2]
            have hget_last : ws[j]? = some rO.2 := by simp [ws, len_1]
            change evalWire rO.1 x ws[j]! = !x ⟨j, _⟩
            rw [List.getElem!_eq_getElem?_getD, hget_last, Option.getD_some]
            exact (hout_x x).2.2.2.2
  have hf := hout_spec m (le_refl m)
  obtain ⟨_, wf3, neg3, len3, bnd3, eval3⟩ := hf
  refine ⟨⟨wf3, fun i => ?_⟩, by rw [neg3], fun x i => ?_⟩
  · have hi_lt : i.1 < (buildOutWires m (m + 1) r m (List.range m) st2.2 m st2.1).2.length := by
      rw [len3]; exact i.2
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
    exact bnd3 _ (List.getElem_mem hi_lt)
  · exact eval3 x i.1 i.2

end NegationLimitedCircuits

/-! ## Section 2: Decision Lists, Adaptive Hierarchy, & Circuit Negations (`Lemmas 4.1–4.2`, `Thms 4.1–4.3`) -/

section AdaptiveHierarchy

-- If no entry in `L₁` triggers on `x`, evaluating `L₁ ++ L₂` falls through to `L₂`.
private theorem mdl_eval_append_of_none {n : Nat} (L₁ L₂ : MDL n) (x : Assignment n)
    (h : ∀ p ∈ L₁, p.1 x = false) : (L₁ ++ L₂).eval x = L₂.eval x := by
  induction L₁ with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.cons_append, MDL.eval]
      rw [h p List.mem_cons_self]
      exact ih fun p' hp' => h p' (List.mem_cons_of_mem p hp')

-- If some entry in `L₁` triggers on `x`, `(L₁ ++ L₂).eval x = L₁.eval x`.
private theorem mdl_eval_append_of_some {n : Nat} (L₁ L₂ : MDL n) (x : Assignment n)
    (h : ∃ p ∈ L₁, p.1 x = true) : (L₁ ++ L₂).eval x = L₁.eval x := by
  induction L₁ with
  | nil => obtain ⟨_, hp, _⟩ := h; cases hp
  | cons p ps ih =>
      simp only [List.cons_append, MDL.eval]
      cases hp : p.1 x
      · apply ih
        obtain ⟨p', hp', hpt⟩ := h
        rcases List.mem_cons.mp hp' with rfl | hmem
        · rw [hp] at hpt; cases hpt
        · exact ⟨p', hmem, hpt⟩
      · rfl

/-- Converts a monotone decision tree `t : MDT n` with `k` leaves into a monotone decision list
of exact length `k` computing the same function (`Lemma 4.1`). -/
def mdtToMDL {n : Nat} : MDT n → MDL n
  | .leaf v => [(fun _ => true, v)]
  | .branch q lo hi =>
      ((mdtToMDL hi).map fun (r, v) => (fun x => q x && r x, v)) ++ mdtToMDL lo

/-- Correctness, validity, and exact leaf-to-length correspondence for `mdtToMDL` (`Lemma 4.1`). -/
theorem ajs23_lemma4_1 {n : Nat} :
    ∀ t : MDT n,
      (t.IsMonotone → (mdtToMDL t).IsValid) ∧
      (∀ x : Assignment n, (mdtToMDL t).eval x = t.eval x) ∧
      (mdtToMDL t).length = t.leafCount
  | .leaf v => ⟨fun _ => ⟨(fun _ hp => by
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact isMonotoneFn_const true
      · cases hmem),
      (fun _ => ⟨(fun _ => true, v), List.mem_cons_self, rfl⟩)⟩, fun _ => rfl, rfl⟩
  | .branch q lo hi => by
      have ilo := ajs23_lemma4_1 lo
      have ihi := ajs23_lemma4_1 hi
      refine ⟨fun ⟨hq, hlo, hhi⟩ => ⟨?_, ?_⟩, fun x => ?_, ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with h | h
        · obtain ⟨⟨r, v⟩, hr, rfl⟩ := List.mem_map.mp h
          exact isMonotoneFn_and hq ((ihi.1 hhi).1 (r, v) hr)
        · exact (ilo.1 hlo).1 p h
      · intro x
        cases hqx : q x
        · obtain ⟨p, hp, hpt⟩ := (ilo.1 hlo).2 x
          exact ⟨p, List.mem_append_right _ hp, hpt⟩
        · obtain ⟨⟨r, v⟩, hr, hrt⟩ := (ihi.1 hhi).2 x
          dsimp only at hrt
          refine ⟨(fun z => q z && r z, v), List.mem_append_left _ ?_, by simp [hqx, hrt]⟩
          exact List.mem_map.mpr ⟨(r, v), hr, rfl⟩
      · simp only [mdtToMDL, MDT.eval]
        have hmap_eval : ∀ (L : MDL n),
            MDL.eval (L.map fun (r, v) => (fun z => q z && r z, v)) x =
              if q x then L.eval x else false := by
          intro L
          induction L with
          | nil => simp [MDL.eval]
          | cons a as iha =>
              simp only [List.map_cons, MDL.eval]
              cases hq : q x <;> simp [hq] at iha ⊢
              · exact iha
              · cases a.1 x <;> simp [iha]
        by_cases hqx : q x = true
        · have hex : ∃ p ∈ (mdtToMDL hi).map fun (r, v) => (fun z => q z && r z, v),
              p.1 x = true := by
            have htot : ∀ t' : MDT n, ∃ p ∈ mdtToMDL t', p.1 x = true := by
              intro t'
              induction t' with
              | leaf v => exact ⟨_, List.mem_cons_self, rfl⟩
              | branch q' l' r' ihl' ihr' =>
                  cases hq' : q' x
                  · obtain ⟨p, hp, hpt⟩ := ihl'
                    exact ⟨p, List.mem_append_right _ hp, hpt⟩
                  · obtain ⟨⟨r', v'⟩, hr', hrt'⟩ := ihr'
                    dsimp only at hrt'
                    exact ⟨(fun z => q' z && r' z, v'),
                      List.mem_append_left _ (List.mem_map.mpr ⟨(r', v'), hr', rfl⟩),
                      by simp [hq', hrt']⟩
            obtain ⟨⟨r, v⟩, hr, hrt⟩ := htot hi
            dsimp only at hrt
            exact ⟨(fun z => q z && r z, v), List.mem_map.mpr ⟨(r, v), hr, rfl⟩, by simp [hqx, hrt]⟩
          rw [mdl_eval_append_of_some _ _ _ hex, hmap_eval]
          simp only [hqx, ↓reduceIte, ihi.2.1 x]
        · have hqf : q x = false := Bool.eq_false_iff.mpr hqx
          have hnone : ∀ p ∈ (mdtToMDL hi).map fun (r, v) => (fun z => q z && r z, v),
              p.1 x = false := by
            intro p hp
            obtain ⟨⟨r, v⟩, _, rfl⟩ := List.mem_map.mp hp
            simp [hqf]
          rw [mdl_eval_append_of_none _ _ _ hnone, ilo.2.1 x]
          simp [hqf]
      · simp [mdtToMDL, MDT.leafCount, ihi.2.2, ilo.2.2, Nat.add_comm]

-- Fuel-bounded binary search converter from a non-empty `MDL n` to an `MDT n`.
private def sliceToMDTAux {n : Nat} : Nat → MDL n → MDT n
  | 0, L => .leaf (L.headD (fun _ => false, false)).2
  | fuel + 1, L =>
      if L.length ≤ 1 then
        match L with
        | [] => .leaf false
        | (_, v) :: _ => .leaf v
      else
        let mid := L.length / 2
        .branch (fun x => (L.take mid).any fun p => p.1 x)
          (sliceToMDTAux fuel (L.drop mid)) (sliceToMDTAux fuel (L.take mid))

/-- Converts a monotone decision list `L` into a balanced monotone decision tree via binary
search over prefix disjunctions (`Lemma 4.2`). -/
def sliceToMDT {n : Nat} (L : MDL n) : MDT n :=
  sliceToMDTAux L.length L

private theorem sliceToMDTAux_spec {n : Nat} :
    ∀ (d fuel : Nat) (L : MDL n),
      1 ≤ L.length → L.length ≤ 2 ^ d → L.length ≤ fuel → L.AllQueries IsMonotoneFn →
      (sliceToMDTAux fuel L).IsMonotone ∧
      (sliceToMDTAux fuel L).height ≤ d ∧
      ∀ x : Assignment n, (∃ p ∈ L, p.1 x = true) → (sliceToMDTAux fuel L).eval x = L.eval x := by
  intro d
  induction d with
  | zero =>
      intro fuel L h1 hd hfl _
      have hlen1 : L.length = 1 := by simp at hd; omega
      cases fuel with
      | zero => omega
      | succ f =>
          match L with
          | [] => simp at hlen1
          | [(_, v)] =>
              refine ⟨trivial, le_refl 0, fun x ⟨p, hp, hpx⟩ => ?_⟩
              rcases List.mem_cons.mp hp with rfl | hmem
              · dsimp only at hpx; simp only [sliceToMDTAux, MDL.eval]; rw [hpx]; rfl
              · cases hmem
          | _ :: _ :: _ => simp at hlen1
  | succ d ih =>
      intro fuel L h1 hd hfl hmono
      cases fuel with
      | zero => omega
      | succ f =>
          dsimp only [sliceToMDTAux]
          by_cases hle1 : L.length ≤ 1
          · simp only [hle1, ↓reduceIte]
            match L with
            | [] => simp at h1
            | [(_, v)] =>
                refine ⟨trivial, Nat.zero_le _, fun x ⟨p, hp, hpx⟩ => ?_⟩
                rcases List.mem_cons.mp hp with rfl | hmem
                · dsimp only at hpx; simp only [MDL.eval]; rw [hpx]; rfl
                · cases hmem
            | _ :: _ :: _ => simp at hle1
          · simp only [hle1, ↓reduceIte]
            set mid := L.length / 2
            have hlt_len : 2 ≤ L.length := by omega
            have hL_take_len : (L.take mid).length = mid := by
              rw [List.length_take]; omega
            have hL_drop_len : (L.drop mid).length = L.length - mid := List.length_drop
            have hpow_d : 2 ^ (d + 1) = 2 * 2 ^ d := by simp [Nat.pow_succ, Nat.mul_comm]
            have ihR := ih f (L.drop mid) (by omega) (by rw [hL_drop_len]; omega)
              (by rw [hL_drop_len]; omega) (fun p hp => hmono p (List.mem_of_mem_drop hp))
            have ihL := ih f (L.take mid) (by omega) (by rw [hL_take_len]; omega)
              (by rw [hL_take_len]; omega) (fun p hp => hmono p (List.mem_of_mem_take hp))
            have hq_mono : IsMonotoneFn (fun x => (L.take mid).any fun p => p.1 x) := by
              intro x y hxy hax
              rw [List.any_eq_true] at hax ⊢
              obtain ⟨p, hp, hpx⟩ := hax
              exact ⟨p, hp, hmono p (List.mem_of_mem_take hp) x y hxy hpx⟩
            refine ⟨⟨hq_mono, ihR.1, ihL.1⟩, ?_, fun x ⟨p, hp, hpx⟩ => ?_⟩
            · simp only [MDT.height]
              have : max (sliceToMDTAux f (L.drop mid)).height
                  (sliceToMDTAux f (L.take mid)).height ≤ d :=
                max_le ihR.2.1 ihL.2.1
              omega
            · simp only [MDT.eval]
              have hsplit : L.take mid ++ L.drop mid = L := List.take_append_drop mid L
              by_cases hmid : ((L.take mid).any fun p => p.1 x) = true
              · simp only [hmid, ↓reduceIte]
                rw [List.any_eq_true] at hmid
                rw [ihL.2.2 x hmid]
                conv_rhs => rw [← hsplit]
                rw [mdl_eval_append_of_some _ _ _ hmid]
              · have hmid_f : ((L.take mid).any fun p => p.1 x) = false :=
                  Bool.eq_false_iff.mpr hmid
                simp only [hmid_f, Bool.false_eq_true, ↓reduceIte]
                have hnone : ∀ q ∈ L.take mid, q.1 x = false := by
                  intro q hq
                  by_contra hqt
                  exact hmid (List.any_eq_true.mpr ⟨q, hq, Bool.eq_true_of_not_eq_false hqt⟩)
                have hex_drop : ∃ q ∈ L.drop mid, q.1 x = true := by
                  rw [← hsplit, List.mem_append] at hp
                  rcases hp with h | h
                  · rw [hnone p h] at hpx; cases hpx
                  · exact ⟨p, h, hpx⟩
                rw [ihR.2.2 x hex_drop]
                conv_rhs => rw [← hsplit]
                rw [mdl_eval_append_of_none _ _ _ hnone]

/-- **`Lemma 4.2`:** Every valid monotone decision list of length `k` can be converted into a
monotone decision tree of height at most `Nat.clog 2 k` computing the exact same function. -/
theorem ajs23_lemma4_2 {n : Nat} (L : MDL n) (hval : L.IsValid) :
    (sliceToMDT L).IsMonotone ∧
    (sliceToMDT L).height ≤ Nat.clog 2 L.length ∧
    ∀ x : Assignment n, (sliceToMDT L).eval x = L.eval x := by
  have h1 : 1 ≤ L.length := by
    obtain ⟨p, hp, _⟩ := hval.2 zeroVec
    exact List.length_pos_iff_ne_nil.mpr (fun h => by subst h; cases hp)
  have hpow : L.length ≤ 2 ^ Nat.clog 2 L.length := Nat.le_pow_clog (by omega : 1 < 2) L.length
  obtain ⟨hm, hh, hev⟩ := sliceToMDTAux_spec (Nat.clog 2 L.length) L.length L h1 hpow (le_refl _) hval.1
  exact ⟨hm, hh, fun x => hev x (hval.2 x)⟩

-- Index of the first active entry in `L` on `x` (or `L.length` if none fires).
private def firstActiveIdx {n : Nat} : MDL n → Assignment n → Nat
  | [], _ => 0
  | (q, _) :: rest, x => if q x then 0 else firstActiveIdx rest x + 1

private theorem firstActiveIdx_spec {n : Nat} :
    ∀ (L : MDL n) (x : Assignment n),
      (∃ p ∈ L, p.1 x = true) →
      ∃ (hi : firstActiveIdx L x < L.length),
        L.eval x = L[firstActiveIdx L x].2
  | [], _, ⟨_, h, _⟩ => by cases h
  | (q, c) :: rest, x, hex => by
      dsimp only [firstActiveIdx, MDL.eval]
      cases hqx : q x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hex' : ∃ p ∈ rest, p.1 x = true := by
          obtain ⟨p, hp, hpt⟩ := hex
          rcases List.mem_cons.mp hp with rfl | hm
          · dsimp only at hpt; rw [hqx] at hpt; cases hpt
          · exact ⟨p, hm, hpt⟩
        obtain ⟨hi, hev⟩ := firstActiveIdx_spec rest x hex'
        exact ⟨by simp; omega, by rw [List.getElem_cons_succ]; exact hev⟩
      · simp only [↓reduceIte]
        exact ⟨by simp, rfl⟩

private theorem firstActiveIdx_anti {n : Nat} :
    ∀ (L : MDL n) (_hmono : MDL.AllQueries IsMonotoneFn L) {u v : Assignment n},
      leVec u v = true → firstActiveIdx L v ≤ firstActiveIdx L u
  | [], _, _, _, _ => le_refl 0
  | (q, _) :: rest, hmono, u, v, huv => by
      have hq : IsMonotoneFn q := hmono (q, _) List.mem_cons_self
      have hmono' : MDL.AllQueries IsMonotoneFn rest :=
        fun p hp => hmono p (List.mem_cons_of_mem _ hp)
      dsimp only [firstActiveIdx]
      cases hqu : q u
      · have ih := firstActiveIdx_anti rest hmono' huv
        cases hqv : q v
        · simp; omega
        · simp
      · have hqv : q v = true := hq u v huv hqu
        simp [hqv]

private theorem chainAlt_le_firstActiveIdx {n : Nat} (f : Assignment n → Bool) (L : MDL n)
    (hval : L.IsValid) (heval : ∀ x, L.eval x = f x) :
    ∀ xs : List (Assignment n), IsChain xs →
      chainAlt f xs ≤ match xs with | [] => 0 | a :: _ => firstActiveIdx L a
  | [], _ => Nat.zero_le _
  | [_], _ => Nat.zero_le _
  | a :: b :: rest, hch => by
      have ih := chainAlt_le_firstActiveIdx f L hval heval (b :: rest) hch.2
      dsimp only [chainAlt] at ih ⊢
      have hle := firstActiveIdx_anti L hval.1 (leVec_of_strictLeVec hch.1)
      by_cases hne : f a ≠ f b
      · have hne_b : (f a != f b) = true := by cases ha : f a <;> cases hb : f b <;> simp_all
        obtain ⟨hia, ha_eq⟩ := firstActiveIdx_spec L a (hval.2 a)
        obtain ⟨hib, hb_eq⟩ := firstActiveIdx_spec L b (hval.2 b)
        have hlt_idx : firstActiveIdx L b < firstActiveIdx L a := by
          by_contra hge
          have heq_idx : firstActiveIdx L a = firstActiveIdx L b := by omega
          have heval_eq : f a = f b := by
            rw [← heval a, ← heval b, ha_eq, hb_eq]; simp [heq_idx]
          exact hne heval_eq
        simp only [hne_b, ↓reduceIte]
        omega
      · have heq : (f a != f b) = false := by cases ha : f a <;> cases hb : f b <;> simp_all
        simp only [heq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        omega

/-- **MDL Length Lower Bound (`Theorem 4.2` lower bound):** Every valid monotone decision list
computing `f` has length at least `alt f + 1`. -/
theorem mdl_length_lower_bound {n : Nat} (f : Assignment n → Bool) (L : MDL n)
    (hval : L.IsValid) (heval : ∀ x, L.eval x = f x) :
    alt f + 1 ≤ L.length := by
  obtain ⟨xs, hch, halt⟩ := alt_exists_chain f
  have hbd := chainAlt_le_firstActiveIdx f L hval heval (zeroVec :: xs) hch
  dsimp only at hbd
  rw [halt] at hbd
  obtain ⟨hi, _⟩ := firstActiveIdx_spec L zeroVec (hval.2 zeroVec)
  omega

/-- Canonical optimal monotone decision list of exact length `alt f + 1` computing `f`. -/
def canonicalMDL {n : Nat} (f : Assignment n → Bool) : MDL n :=
  ((List.range (alt f)).map fun i =>
    (fun x => decide (suffixAlt f x < i + 1), xor (f zeroVec) (decide ((alt f - i) % 2 = 1)))) ++
  [(fun _ => true, f zeroVec)]

/-- Exact optimality, validity, and evaluation correctness of `canonicalMDL`. -/
theorem canonicalMDL_spec {n : Nat} (f : Assignment n → Bool) :
    (canonicalMDL f).IsValid ∧
    (canonicalMDL f).length = alt f + 1 ∧
    ∀ x : Assignment n, (canonicalMDL f).eval x = f x := by
  refine ⟨⟨?_, ?_⟩, by simp [canonicalMDL], fun x => ?_⟩
  · intro p hp
    simp only [canonicalMDL, List.mem_append, List.mem_map, List.mem_singleton] at hp
    rcases hp with ⟨i, _, rfl⟩ | rfl
    · intro x y hxy hx
      simp only [decide_eq_true_eq] at hx ⊢
      exact lt_of_le_of_lt (suffixAlt_mono f hxy) hx
    · exact isMonotoneFn_const true
  · intro x
    exact ⟨(fun _ => true, f zeroVec), by simp [canonicalMDL], rfl⟩
  · have hpre : ∀ (m : Nat), m ≤ alt f →
        ∀ x : Assignment n,
          MDL.eval (((List.range m).map fun i =>
              (fun z => decide (suffixAlt f z < i + 1),
                xor (f zeroVec) (decide ((alt f - i) % 2 = 1)))) ++
            [(fun _ => true, f zeroVec)]) x =
            if suffixAlt f x < m then
              xor (f zeroVec) (decide ((alt f - suffixAlt f x) % 2 = 1))
            else f zeroVec := by
      intro m hm x
      induction m with
      | zero => simp [MDL.eval]
      | succ m ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
          have hih := ih (by omega)
          by_cases hlt : suffixAlt f x < m
          · have hex : ∃ p ∈ ((List.range m).map fun i =>
                (fun z => decide (suffixAlt f z < i + 1),
                  xor (f zeroVec) (decide ((alt f - i) % 2 = 1)))), p.1 x = true := by
              refine ⟨_, List.mem_map.mpr ⟨suffixAlt f x, List.mem_range.mpr hlt, rfl⟩, ?_⟩
              simp
            rw [mdl_eval_append_of_some _ _ _ hex]
            have h1 : MDL.eval (((List.range m).map fun i =>
                (fun z => decide (suffixAlt f z < i + 1),
                  xor (f zeroVec) (decide ((alt f - i) % 2 = 1)))) ++
                [(fun _ => true, f zeroVec)]) x =
                MDL.eval ((List.range m).map fun i =>
                (fun z => decide (suffixAlt f z < i + 1),
                  xor (f zeroVec) (decide ((alt f - i) % 2 = 1)))) x :=
              mdl_eval_append_of_some _ _ _ hex
            rw [← h1, hih]
            simp only [hlt, ↓reduceIte, (by omega : suffixAlt f x < m + 1)]
          · have hnone : ∀ p ∈ ((List.range m).map fun i =>
                (fun z => decide (suffixAlt f z < i + 1),
                  xor (f zeroVec) (decide ((alt f - i) % 2 = 1)))), p.1 x = false := by
              intro p hp
              obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
              rw [List.mem_range] at hi
              simp only [decide_eq_false_iff_not]; omega
            rw [mdl_eval_append_of_none _ _ _ hnone]
            simp only [List.cons_append, List.nil_append, MDL.eval]
            by_cases heq : suffixAlt f x = m
            · simp [heq]
            · have hgt : ¬ (suffixAlt f x < m + 1) := by omega
              simp [hgt]
    rw [canonicalMDL, hpre (alt f) (le_refl _) x]
    have hbd := (ajs23_lemma3_1 f).2.1.2 x
    cases hf0 : f zeroVec
    · simp only [canonicalBoundaryDecomp, hf0, Bool.false_eq_true, ↓reduceIte,
        List.append_nil] at hbd
      rw [evalXor_boundaryFuncs] at hbd
      rw [← hbd]
      by_cases hlt : suffixAlt f x < alt f <;> simp [hlt]
    · simp only [canonicalBoundaryDecomp, hf0, ↓reduceIte] at hbd
      rw [evalXor_append, evalXor_cons, evalXor_nil, Bool.xor_false, evalXor_boundaryFuncs] at hbd
      have hx_eq : xor true (decide (suffixAlt f x < alt f ∧ (alt f - suffixAlt f x) % 2 = 1)) =
          f x := by
        simpa [Bool.xor_comm] using hbd
      rw [← hx_eq]
      by_cases hlt : suffixAlt f x < alt f <;> simp [hlt]

/-- **`Theorem 4.1`:** Minimum monotone decision tree height equals `⌈log₂ DL_m(f)⌉` (`Nat.clog 2`
of minimum valid monotone decision list length `alt f + 1`). -/
theorem ajs23_thm4_1 {n : Nat} (f : Assignment n → Bool) :
    (∃ t : MDT n, t.IsMonotone ∧ (∀ x, t.eval x = f x) ∧ t.height ≤ Nat.clog 2 (alt f + 1)) ∧
    ∀ t : MDT n, t.IsMonotone → (∀ x, t.eval x = f x) → Nat.clog 2 (alt f + 1) ≤ t.height := by
  constructor
  · have hmdl := canonicalMDL_spec f
    obtain ⟨hm, hh, hev⟩ := ajs23_lemma4_2 (canonicalMDL f) hmdl.1
    rw [hmdl.2.1] at hh
    exact ⟨sliceToMDT (canonicalMDL f), hm, fun x => (hev x).trans (hmdl.2.2 x), hh⟩
  · intro t hm hev
    have h1 := ajs23_lemma4_1 t
    have hlb := mdl_length_lower_bound f (mdtToMDL t) (h1.1 hm) fun x => (h1.2.1 x).trans (hev x)
    rw [h1.2.2] at hlb
    have hpow := le_trans hlb (MDT.leafCount_le_pow_height t)
    exact Nat.clog_le_iff_le_pow (by omega : 1 < 2) |>.mpr hpow

/-- **`Theorem 4.2`:** Exact alternation characterizations `DL_m(f) = alt f + 1` and
`DT_m(f) = ⌈log₂(alt f + 1)⌉`. -/
theorem ajs23_thm4_2 {n : Nat} (f : Assignment n → Bool) :
    ((∃ L : MDL n, L.IsValid ∧ (∀ x, L.eval x = f x) ∧ L.length = alt f + 1) ∧
      ∀ L : MDL n, L.IsValid → (∀ x, L.eval x = f x) → alt f + 1 ≤ L.length) ∧
    ((∃ t : MDT n, t.IsMonotone ∧ (∀ x, t.eval x = f x) ∧ t.height ≤ Nat.clog 2 (alt f + 1)) ∧
      ∀ t : MDT n, t.IsMonotone → (∀ x, t.eval x = f x) → Nat.clog 2 (alt f + 1) ≤ t.height) :=
  ⟨⟨⟨canonicalMDL f, (canonicalMDL_spec f).1, (canonicalMDL_spec f).2.2, (canonicalMDL_spec f).2.1⟩,
    mdl_length_lower_bound f⟩, ajs23_thm4_1 f⟩

/-- **`Theorem 1.1` (Adaptive Half):** `DT_m(f) = Nat.clog 2 (alt f + 1)`. -/
theorem ajs23_thm1_1_adaptive {n : Nat} (f : Assignment n → Bool) :
    (∃ t : MDT n, t.IsMonotone ∧ (∀ x, t.eval x = f x) ∧ t.height ≤ Nat.clog 2 (alt f + 1)) ∧
    ∀ t : MDT n, t.IsMonotone → (∀ x, t.eval x = f x) → Nat.clog 2 (alt f + 1) ≤ t.height :=
  ajs23_thm4_1 f

-- Finds the index `i` and input wire `src` of the first `notGate` in a gate list.
private def firstNotIdxAux {n : Nat} : List (CircuitGate n) → Option (Nat × Nat)
  | [] => none
  | .notGate src :: _ => some (0, src)
  | _ :: rest => (firstNotIdxAux rest).map fun p => (p.1 + 1, p.2)

private theorem firstNotIdxAux_none_iff {n : Nat} :
    ∀ gs : List (CircuitGate n), firstNotIdxAux gs = none ↔ negCount gs = 0
  | [] => by simp [firstNotIdxAux, negCount]
  | .const _ :: rest => by simp [firstNotIdxAux, negCount, firstNotIdxAux_none_iff rest, CircuitGate.isNot]
  | .input _ :: rest => by simp [firstNotIdxAux, negCount, firstNotIdxAux_none_iff rest, CircuitGate.isNot]
  | .notGate _ :: _ => by simp [firstNotIdxAux, negCount, CircuitGate.isNot]
  | .andList _ :: rest => by simp [firstNotIdxAux, negCount, firstNotIdxAux_none_iff rest, CircuitGate.isNot]
  | .orList _ :: rest => by simp [firstNotIdxAux, negCount, firstNotIdxAux_none_iff rest, CircuitGate.isNot]

private theorem negCount_cons_false {n : Nat} {g : CircuitGate n} (hg : g.isNot = false)
    (gs : List (CircuitGate n)) : negCount (g :: gs) = negCount gs := by
  simp [negCount, hg]

private theorem firstNotIdxAux_some_spec {n : Nat} :
    ∀ (gs : List (CircuitGate n)) (i src : Nat),
      firstNotIdxAux gs = some (i, src) →
      ∃ (hi : i < gs.length), gs[i] = CircuitGate.notGate src ∧ negCount (gs.take i) = 0
  | [], _, _, h => by simp [firstNotIdxAux] at h
  | .notGate s :: _, i, src, h => by
      simp only [firstNotIdxAux, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp, rfl, by simp [negCount]⟩
  | .const _ :: rest, i, src, h => by
      simp only [firstNotIdxAux, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨j, s⟩, hrec, hj, rfl⟩ := h
      obtain ⟨hjr, hget, hneg⟩ := firstNotIdxAux_some_spec rest j s hrec
      subst hj
      exact ⟨by simp; omega, by simpa using hget, by
        rw [List.take_succ_cons, negCount_cons_false rfl, hneg]⟩
  | .input _ :: rest, i, src, h => by
      simp only [firstNotIdxAux, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨j, s⟩, hrec, hj, rfl⟩ := h
      obtain ⟨hjr, hget, hneg⟩ := firstNotIdxAux_some_spec rest j s hrec
      subst hj
      exact ⟨by simp; omega, by simpa using hget, by
        rw [List.take_succ_cons, negCount_cons_false rfl, hneg]⟩
  | .andList _ :: rest, i, src, h => by
      simp only [firstNotIdxAux, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨j, s⟩, hrec, hj, rfl⟩ := h
      obtain ⟨hjr, hget, hneg⟩ := firstNotIdxAux_some_spec rest j s hrec
      subst hj
      exact ⟨by simp; omega, by simpa using hget, by
        rw [List.take_succ_cons, negCount_cons_false rfl, hneg]⟩
  | .orList _ :: rest, i, src, h => by
      simp only [firstNotIdxAux, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨j, s⟩, hrec, hj, rfl⟩ := h
      obtain ⟨hjr, hget, hneg⟩ := firstNotIdxAux_some_spec rest j s hrec
      subst hj
      exact ⟨by simp; omega, by simpa using hget, by
        rw [List.take_succ_cons, negCount_cons_false rfl, hneg]⟩

private theorem gatesWellFormed_take {n : Nat} {gs : List (CircuitGate n)}
    (hwf : GatesWellFormed gs) (k : Nat) : GatesWellFormed (gs.take k) := by
  intro i hi
  simp only [List.length_take] at hi
  rw [List.getElem_take]
  exact hwf i (by omega)

private theorem gatesWellFormed_set_const {n : Nat} {gs : List (CircuitGate n)}
    (hwf : GatesWellFormed gs) (i : Nat) (b : Bool) :
    GatesWellFormed (gs.set i (.const b)) := by
  intro j hj
  simp only [List.length_set] at hj
  by_cases hij : j = i
  · subst hij
    rw [List.getElem_set_self hj]
    trivial
  · rw [List.getElem_set_ne (Ne.symm hij)]
    exact hwf j hj

private theorem negCount_mem_pos {n : Nat} (g : CircuitGate n) (hg : g.isNot = true) :
    ∀ l : List (CircuitGate n), g ∈ l → 1 ≤ negCount l
  | [], hm => by cases hm
  | a :: as, hm => by
      simp only [negCount, List.countP_cons]
      rcases List.mem_cons.mp hm with rfl | h'
      · simp [hg]
      · have ih := negCount_mem_pos g hg as h'
        dsimp only [negCount] at ih
        cases ha : CircuitGate.isNot a
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact ih
        · simp only [↓reduceIte]; omega

private theorem negCount_set_const_of_not {n : Nat} :
    ∀ (gs : List (CircuitGate n)) (i src : Nat) (hi : i < gs.length),
      gs[i] = CircuitGate.notGate src → ∀ b : Bool,
      negCount (gs.set i (.const b)) = negCount gs - 1
  | [], _, _, hi, _, _ => by simp at hi
  | g :: gs, 0, src, _, hget, b => by
      simp only [List.getElem_cons_zero] at hget
      rw [hget, List.set_cons_zero, negCount_cons_false rfl]
      simp [negCount, List.countP_cons, CircuitGate.isNot]
  | g :: gs, i + 1, src, hi, hget, b => by
      simp only [List.getElem_cons_succ] at hget
      have ih := negCount_set_const_of_not gs i src (by simp at hi; omega) hget b
      have hpos : 1 ≤ negCount gs :=
        negCount_mem_pos (.notGate src) rfl gs (hget ▸ List.getElem_mem (by simp at hi; omega))
      simp only [List.set_cons_succ, negCount, List.countP_cons] at ih hpos ⊢
      cases g.isNot <;> simp <;> omega

private theorem list_set_append_left {α : Type*} :
    ∀ (l₁ l₂ : List α) (i : Nat) (a : α),
      i < l₁.length → (l₁ ++ l₂).set i a = l₁.set i a ++ l₂
  | [], _, i, _, hi => by simp at hi
  | _ :: _, _, 0, _, _ => rfl
  | x :: xs, l₂, i + 1, a, hi => by
      simp only [List.cons_append, List.set_cons_succ]
      exact congrArg (x :: ·) (list_set_append_left xs l₂ i a (by simp at hi; omega))

private theorem list_set_append_self_length {α : Type*} :
    ∀ (l₁ : List α) (b a : α), (l₁ ++ [b]).set l₁.length a = l₁ ++ [a]
  | [], _, _ => rfl
  | x :: xs, b, a => by
      simp only [List.cons_append, List.length_cons, List.set_cons_succ]
      exact congrArg (x :: ·) (list_set_append_self_length xs b a)

private theorem evalWireList_set_const_eq {n : Nat} :
    ∀ (gs : List (CircuitGate n)) (i src : Nat) (hi : i < gs.length),
      gs[i] = CircuitGate.notGate src → src < i →
      ∀ (x : Assignment n),
      evalWireList (gs.set i (.const !(evalWire gs x src))) x = evalWireList gs x := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil => intro i _ hi; simp at hi
  | append_singleton gs' g ih =>
      intro i src hi hget hsrc x
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hil : i < gs'.length
      · have hget' : gs'[i] = CircuitGate.notGate src := by
          simpa [List.getElem_append_left hil] using hget
        have hset : (gs' ++ [g]).set i (.const !(evalWire (gs' ++ [g]) x src)) =
            gs'.set i (.const !(evalWire gs' x src)) ++ [g] := by
          rw [list_set_append_left _ _ _ _ hil, evalWire_append_left gs' [g] x (by omega)]
        rw [hset, evalWireList_append_singleton, evalWireList_append_singleton,
          ih i src hil hget' hsrc x]
      · have heq : i = gs'.length := by omega
        subst heq
        have hget' : g = CircuitGate.notGate src := by
          simpa [List.getElem_append_right (le_refl _)] using hget
        subst hget'
        rw [list_set_append_self_length, evalWireList_append_singleton,
          evalWireList_append_singleton, evalWire_append_left gs' _ x hsrc]
        rfl

-- Converts a well-formed `AndOrNegDAG` with `negCount ≤ k` into a monotone `MDT` of height `≤ k + 1`.
private def dagToMDTAux {n : Nat} : Nat → List (CircuitGate n) → Nat → MDT n
  | 0, gs, out => .branch (fun x => evalWire gs x out) (.leaf false) (.leaf true)
  | k + 1, gs, out =>
      match firstNotIdxAux gs with
      | none => .branch (fun x => evalWire gs x out) (.leaf false) (.leaf true)
      | some (i, src) =>
          .branch (fun x => evalWire (gs.take i) x src)
            (dagToMDTAux k (gs.set i (.const true)) out)
            (dagToMDTAux k (gs.set i (.const false)) out)

private theorem dagToMDTAux_spec {n : Nat} :
    ∀ (k : Nat) (gs : List (CircuitGate n)) (out : Nat),
      GatesWellFormed gs → out < gs.length → negCount gs ≤ k →
      (dagToMDTAux k gs out).IsMonotone ∧
      (dagToMDTAux k gs out).height ≤ k + 1 ∧
      ∀ x : Assignment n, (dagToMDTAux k gs out).eval x = evalWire gs x out
  | 0, gs, out, hwf, hout, hneg => by
      have hneg0 : negCount gs = 0 := by omega
      have hm := evalWire_isMonotoneFn_of_zero_neg gs hwf hneg0 out hout
      refine ⟨⟨hm, trivial, trivial⟩, by simp [dagToMDTAux, MDT.height], fun x => ?_⟩
      simp [dagToMDTAux, MDT.eval]
  | k + 1, gs, out, hwf, hout, hneg => by
      dsimp only [dagToMDTAux]
      cases hfn : firstNotIdxAux gs with
      | none =>
          have hneg0 : negCount gs = 0 := (firstNotIdxAux_none_iff gs).mp hfn
          have hm := evalWire_isMonotoneFn_of_zero_neg gs hwf hneg0 out hout
          refine ⟨⟨hm, trivial, trivial⟩, by simp [MDT.height], fun x => ?_⟩
          simp [MDT.eval]
      | some p =>
          obtain ⟨i, src⟩ := p
          obtain ⟨hi, hget, hneg_take⟩ := firstNotIdxAux_some_spec gs i src hfn
          have hsrc : src < i := by
            have := hwf i hi; rw [hget] at this; exact this
          have hq_mono : IsMonotoneFn (fun x => evalWire (gs.take i) x src) :=
            evalWire_isMonotoneFn_of_zero_neg (gs.take i) (gatesWellFormed_take hwf i) hneg_take
              src (by simp [List.length_take]; omega)
          have hwfT := gatesWellFormed_set_const hwf i true
          have hwfF := gatesWellFormed_set_const hwf i false
          have hnegT : negCount (gs.set i (.const true)) ≤ k := by
            rw [negCount_set_const_of_not gs i src hi hget true]; omega
          have hnegF : negCount (gs.set i (.const false)) ≤ k := by
            rw [negCount_set_const_of_not gs i src hi hget false]; omega
          have ihT := dagToMDTAux_spec k (gs.set i (.const true)) out hwfT (by simp [hout]) hnegT
          have ihF := dagToMDTAux_spec k (gs.set i (.const false)) out hwfF (by simp [hout]) hnegF
          refine ⟨⟨hq_mono, ihT.1, ihF.1⟩, ?_, fun x => ?_⟩
          · simp only [MDT.height]
            have : max (dagToMDTAux k (gs.set i (.const true)) out).height
                (dagToMDTAux k (gs.set i (.const false)) out).height ≤ k + 1 :=
              max_le ihT.2.1 ihF.2.1
            omega
          · have hsplit : gs.take i ++ gs.drop i = gs := List.take_append_drop i gs
            have hsrc_eq : evalWire (gs.take i) x src = evalWire gs x src := by
              conv_rhs => rw [← hsplit]
              exact (evalWire_append_left (gs.take i) (gs.drop i) x
                (by simp [List.length_take]; omega)).symm
            have hset_eq := evalWireList_set_const_eq gs i src hi hget hsrc x
            simp only [MDT.eval, hsrc_eq]
            cases hs : evalWire gs x src
            · simp only [Bool.false_eq_true, ↓reduceIte, ihT.2.2 x]
              simp only [hs, Bool.not_false] at hset_eq
              simp [evalWire, hset_eq]
            · simp only [↓reduceIte, ihF.2.2 x]
              simp only [hs, Bool.not_true] at hset_eq
              simp [evalWire, hset_eq]

/-- **`Theorem 4.3`:** Any well-formed AND/OR/NOT circuit DAG with `k` negation gates can be
computed by a monotone decision tree of height at most `k + 1`. -/
theorem ajs23_thm4_3 {n : Nat} (C : AndOrNegDAG n) (hwf : C.WellFormed) :
    ∃ t : MDT n, t.IsMonotone ∧ t.height ≤ C.negGates + 1 ∧ ∀ x, t.eval x = C.eval x := by
  obtain ⟨hm, hh, hev⟩ := dagToMDTAux_spec C.negGates C.gates C.output hwf.1 hwf.2 (le_refl _)
  exact ⟨dagToMDTAux C.negGates C.gates C.output, hm, hh, hev⟩

end AdaptiveHierarchy

/-! ## Section 3: Non-Adaptive Trees, Certificates, & NMDTs (`Thm 5.1`, `Prop 5.1–5.2`, `Thm 6.1`) -/

section NonAdaptiveAndNMDT

private theorem map_eval_le_chain {n : Nat} (qs : List (Assignment n → Bool))
    (hmono : ∀ q ∈ qs, IsMonotoneFn q) :
    ∀ xs : List (Assignment n), IsChain xs →
      (xs.zip (xs.drop 1)).countP (fun p => qs.map (· p.1) != qs.map (· p.2)) ≤
        match xs with | [] => 0 | a :: _ => (qs.filter fun q => !q a).length
  | [], _ => Nat.zero_le _
  | [_], _ => Nat.zero_le _
  | a :: b :: rest, hch => by
      have ih := map_eval_le_chain qs hmono (b :: rest) hch.2
      dsimp only at ih ⊢
      have huv : leVec a b = true := leVec_of_strictLeVec hch.1
      have hcount_step : ∀ l : List (Assignment n → Bool), (∀ q ∈ l, IsMonotoneFn q) →
          (l.filter fun q => !q a).length =
            (l.filter fun q => !q b).length + (l.filter fun q => !q a && q b).length ∧
          ((l.map (· a) != l.map (· b)) = true → 1 ≤ (l.filter fun q => !q a && q b).length) := by
        intro l hl
        induction l with
        | nil => simp
        | cons g gs ihg =>
            have hg := hl g List.mem_cons_self
            obtain ⟨hl1, hl2⟩ := ihg fun g' hg' => hl g' (List.mem_cons_of_mem g hg')
            simp only [List.filter_cons, List.map_cons]
            cases hga : g a
            · cases hgb : g b
              · simp only [Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                  List.length_cons, bne_iff_ne, ne_eq, List.cons.injEq, true_and] at hl2 ⊢
                exact ⟨by omega, fun h => by have := hl2 h; omega⟩
              · simp only [Bool.not_false, Bool.not_true, Bool.and_true, ↓reduceIte,
                  Bool.false_eq_true, List.length_cons]
                exact ⟨by omega, fun _ => by omega⟩
            · have hgb : g b = true := hg a b huv hga
              simp only [hgb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_true,
                bne_iff_ne, ne_eq, List.cons.injEq, true_and] at hl2 ⊢
              exact ⟨hl1, hl2⟩
      obtain ⟨hstep, hdiff⟩ := hcount_step qs hmono
      have hzip : ((a :: b :: rest).zip (b :: rest)) =
          (a, b) :: ((b :: rest).zip rest) := rfl
      have hdrop : (a :: b :: rest).drop 1 = b :: rest := rfl
      have hdrop_b : (b :: rest).drop 1 = rest := rfl
      rw [hdrop, hzip, List.countP_cons]
      rw [hdrop_b] at ih
      by_cases hneq : (qs.map (· a) != qs.map (· b)) = true
      · have h1 := hdiff hneq
        simp only [hneq, ↓reduceIte]
        omega
      · have hnf : (qs.map (· a) != qs.map (· b)) = false := Bool.eq_false_iff.mpr hneq
        simp only [hnf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        omega

private theorem chainAlt_le_zip_diff {n : Nat} (f : Assignment n → Bool)
    (qs : List (Assignment n → Bool)) (cb : List Bool → Bool)
    (heval : ∀ x, cb (qs.map (· x)) = f x) :
    ∀ xs : List (Assignment n),
      chainAlt f xs ≤ (xs.zip (xs.drop 1)).countP (fun p => qs.map (· p.1) != qs.map (· p.2))
  | [] => Nat.zero_le _
  | [_] => Nat.zero_le _
  | a :: b :: rest => by
      have ih := chainAlt_le_zip_diff f qs cb heval (b :: rest)
      have hzip : ((a :: b :: rest).zip (b :: rest)) = (a, b) :: ((b :: rest).zip rest) := rfl
      have hdrop : (a :: b :: rest).drop 1 = b :: rest := rfl
      have hdrop_b : (b :: rest).drop 1 = rest := rfl
      dsimp only [chainAlt]; rw [hdrop, hzip, List.countP_cons]; rw [hdrop_b] at ih
      by_cases hmap : qs.map (· a) = qs.map (· b)
      · have hfeq : f a = f b := by rw [← heval a, ← heval b, hmap]
        have hbf : (f a != f b) = false := by simp [hfeq]
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; omega
      · have hne : (qs.map (· a) != qs.map (· b)) = true := bne_iff_ne.mpr hmap
        simp only [hne, ↓reduceIte]; by_cases hfd : (f a != f b) = true <;> simp [hfd] <;> omega

/-- **`Theorem 5.1`:** For every `f` and `k`, `alt f = k` iff `f` has an optimal non-adaptive
monotone decision tree of height `k` (and `k` is minimal). -/
theorem ajs23_thm5_1 {n : Nat} (f : Assignment n → Bool) (k : Nat) :
    (alt f = k → ∃ t : NonAdaptiveMDT n,
      (∀ q ∈ t.queries, IsMonotoneFn q) ∧ (∀ x, t.eval x = f x) ∧ t.queries.length = k) ∧
    (∀ t : NonAdaptiveMDT n,
      (∀ q ∈ t.queries, IsMonotoneFn q) → (∀ x, t.eval x = f x) → alt f ≤ t.queries.length) := by
  constructor
  · rintro rfl
    refine ⟨NonAdaptiveMDT.mk (boundaryFuncs f (alt f))
        (fun bs => xor (f zeroVec) (bs.foldl xor false)),
      (boundaryFuncs_isBoundaryChain f (alt f)).1, fun x => ?_, by simp [boundaryFuncs]⟩
    dsimp only [NonAdaptiveMDT.eval]
    have hfold : ((boundaryFuncs f (alt f)).map (· x)).foldl xor false =
        evalXor (boundaryFuncs f (alt f)) x := by
      have : ∀ (fs : List (Assignment n → Bool)) (init : Bool),
          (fs.map (· x)).foldl xor init = fs.foldl (fun acc g => xor acc (g x)) init := by
        intro fs; induction fs with | nil => intro _; rfl | cons _ _ ih => intro init; exact ih _
      exact this _ false
    rw [hfold]
    have hbd := (ajs23_lemma3_1 f).2.1.2 x
    cases hf0 : f zeroVec
    · simp only [canonicalBoundaryDecomp, hf0, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hbd
      simpa [hf0] using hbd
    · simp only [canonicalBoundaryDecomp, hf0, ↓reduceIte, evalXor_append, evalXor_cons,
        evalXor_nil, Bool.xor_false] at hbd
      simpa [hf0, Bool.xor_comm] using hbd
  · intro t hmono hev
    obtain ⟨xs, hch, halt⟩ := alt_exists_chain f
    have h1 := chainAlt_le_zip_diff f t.queries t.combine hev (zeroVec :: xs)
    have h2 := map_eval_le_chain t.queries hmono (zeroVec :: xs) hch
    dsimp only at h2; rw [halt] at h1
    exact le_trans h1 (le_trans h2 (List.length_filter_le _ _))

/-- Monotone certificate predicate at input `x` (`AJS23 §5`): agreeing on every `q ∈ S` fixes
`f y = f x`. -/
def HasMonotoneCert {n : Nat} (f : Assignment n → Bool) (x : Assignment n)
    (S : List (Assignment n → Bool)) : Prop :=
  (∀ q ∈ S, IsMonotoneFn q) ∧ ∀ y : Assignment n, (∀ q ∈ S, q y = q x) → f y = f x

/-- Non-adaptive monotone certificate set: `S` determines `f x` globally across all inputs. -/
def IsNonAdaptiveCertSet {n : Nat} (f : Assignment n → Bool)
    (S : List (Assignment n → Bool)) : Prop :=
  (∀ q ∈ S, IsMonotoneFn q) ∧ ∀ x y : Assignment n, (∀ q ∈ S, q x = q y) → f x = f y

private theorem suffixAlt_eq_same_parity_fx {n : Nat} (f : Assignment n → Bool)
    (x y : Assignment n) (hsa : suffixAlt f y = suffixAlt f x) : f y = f x := by
  have hx := suffixAlt_mod_two f x
  have hy := suffixAlt_mod_two f y
  rw [hsa] at hy
  cases hfx : f x <;> cases hfy : f y <;> cases hf1 : f oneVec <;> first | rfl |
    (exfalso; rw [hfx, hf1] at hx; rw [hfy, hf1] at hy
     by_cases hm : suffixAlt f x % 2 = 1 <;> simp [hm] at hx hy)

/-- **`Proposition 5.1` (`C_m(f) ≤ 2`):** Every Boolean function has monotone certificate size at
most `2` at every input `x`. -/
theorem ajs23_prop5_1 {n : Nat} (f : Assignment n → Bool) (x : Assignment n) :
    ∃ S : List (Assignment n → Bool), HasMonotoneCert f x S ∧ S.length ≤ 2 := by
  have hmono_lt : ∀ t : Nat, IsMonotoneFn fun z => decide (suffixAlt f z < t) :=
    fun _ _ _ huv hu => decide_eq_true (lt_of_le_of_lt (suffixAlt_mono f huv) (decide_eq_true_eq.mp hu))
  by_cases ha0 : alt f = 0
  · refine ⟨[], ⟨fun _ h => absurd h List.not_mem_nil, fun y _ => ?_⟩, by simp⟩
    have hx0 : suffixAlt f x = 0 := by
      have := suffixAlt_mono f (zeroVec_leVec x); change suffixAlt f x ≤ alt f at this; omega
    have hy0 : suffixAlt f y = 0 := by
      have := suffixAlt_mono f (zeroVec_leVec y); change suffixAlt f y ≤ alt f at this; omega
    exact suffixAlt_eq_same_parity_fx f x y (hy0.trans hx0.symm)
  · have ha_pos : 1 ≤ alt f := by omega
    by_cases htop : suffixAlt f x = alt f
    · let q : Assignment n → Bool := fun z => decide (suffixAlt f z < alt f)
      refine ⟨[q], ⟨fun g hg => by
        simp only [List.mem_singleton] at hg; subst hg; exact hmono_lt _, fun y hy => ?_⟩, by simp⟩
      have hyq := hy q List.mem_cons_self; have hqx : q x = false := by simp [q, htop]
      rw [hqx] at hyq; simp only [q, decide_eq_false_iff_not, not_lt] at hyq
      have hle := suffixAlt_mono f (zeroVec_leVec y); change suffixAlt f y ≤ alt f at hle
      exact suffixAlt_eq_same_parity_fx f x y (by omega)
    · by_cases hbot : suffixAlt f x = 0
      · let q : Assignment n → Bool := fun z => decide (suffixAlt f z < 1)
        refine ⟨[q], ⟨fun g hg => by
          simp only [List.mem_singleton] at hg; subst hg; exact hmono_lt _, fun y hy => ?_⟩, by simp⟩
        have hyq := hy q List.mem_cons_self; have hqx : q x = true := by simp [q, hbot]
        rw [hqx] at hyq; simp only [q, decide_eq_true_eq] at hyq
        exact suffixAlt_eq_same_parity_fx f x y (by omega)
      · let q₁ : Assignment n → Bool := fun z => decide (suffixAlt f z < suffixAlt f x)
        let q₂ : Assignment n → Bool := fun z => decide (suffixAlt f z < suffixAlt f x + 1)
        refine ⟨[q₁, q₂], ⟨fun g hg => ?_, fun y hy => ?_⟩, by simp⟩
        · rcases List.mem_cons.mp hg with rfl | hg'
          · exact hmono_lt _
          · simp only [List.mem_singleton] at hg'; subst hg'; exact hmono_lt _
        · have h1 := hy q₁ (by simp); have h2 := hy q₂ (by simp)
          have hx1 : q₁ x = false := by simp [q₁]
          have hx2 : q₂ x = true := by simp [q₂]
          rw [hx1] at h1; rw [hx2] at h2
          simp only [q₁, q₂, decide_eq_false_iff_not, decide_eq_true_eq, not_lt] at h1 h2
          exact suffixAlt_eq_same_parity_fx f x y (by omega)

/-- **`Proposition 5.2` (`C_m^{na}(f) = DT_m^{na}(f) = alt f`):** Optimal non-adaptive monotone
certificate complexity equals `alt f`. -/
theorem ajs23_prop5_2 {n : Nat} (f : Assignment n → Bool) :
    (∃ S : List (Assignment n → Bool), IsNonAdaptiveCertSet f S ∧ S.length = alt f) ∧
    ∀ S : List (Assignment n → Bool), IsNonAdaptiveCertSet f S → alt f ≤ S.length := by
  constructor
  · refine ⟨boundaryFuncs f (alt f), ⟨(boundaryFuncs_isBoundaryChain f (alt f)).1, fun x y hxy => ?_⟩,
      by simp [boundaryFuncs]⟩
    have hx := (ajs23_lemma3_1 f).2.1.2 x
    have hy := (ajs23_lemma3_1 f).2.1.2 y
    have hmap_eq : (boundaryFuncs f (alt f)).map (· x) = (boundaryFuncs f (alt f)).map (· y) :=
      List.map_congr_left hxy
    have hxor_eq : evalXor (boundaryFuncs f (alt f)) x = evalXor (boundaryFuncs f (alt f)) y := by
      have hconv : ∀ (gs : List (Assignment n → Bool)) (z : Assignment n) (init : Bool),
          (gs.map (· z)).foldl xor init = gs.foldl (fun acc g => xor acc (g z)) init := by
        intro gs z; induction gs with | nil => intro _; rfl | cons _ _ ih => intro _; exact ih _
      dsimp only [evalXor]; rw [← hconv _ x false, ← hconv _ y false, hmap_eq]
    cases hf0 : f zeroVec
    · simp only [canonicalBoundaryDecomp, hf0, Bool.false_eq_true, ↓reduceIte,
        List.append_nil] at hx hy
      rw [← hx, ← hy, hxor_eq]
    · simp only [canonicalBoundaryDecomp, hf0, ↓reduceIte, evalXor_append, evalXor_cons,
        evalXor_nil, Bool.xor_false] at hx hy
      rw [← hx, ← hy, hxor_eq]
  · intro S ⟨hmono, hdet⟩
    let combine : List Bool → Bool := fun bs =>
      match (allAssignments n).find? fun z => S.map (· z) == bs with
      | some z => f z
      | none => false
    have hev : ∀ x : Assignment n, combine (S.map (· x)) = f x := by
      intro x
      dsimp only [combine]
      cases hfind : (allAssignments n).find? (fun z => S.map (· z) == S.map (· x)) with
      | none =>
          exfalso
          have hmem := mem_allAssignments x
          have hno := List.find?_eq_none.mp hfind x hmem
          simp at hno
      | some z =>
          have hp := List.find?_some hfind
          simp only [beq_iff_eq] at hp
          have aux : ∀ (l : List (Assignment n → Bool)),
              l.map (· z) = l.map (· x) → ∀ q ∈ l, q z = q x := by
            intro l hl q hq
            induction l with
            | nil => cases hq
            | cons g gs ih =>
                simp only [List.map_cons, List.cons.injEq] at hl
                rcases List.mem_cons.mp hq with rfl | hm
                · exact hl.1
                · exact ih hl.2 hm
          exact hdet z x (aux S hp)
    exact (ajs23_thm5_1 f 0).2 { queries := S, combine := combine } hmono hev

-- Converts an even-length boundary chain into height-2 Model-1 NMDT edges computing `evalBoundaryDNF`.
private def boundaryDNFToNMDT1Edges {n : Nat} :
    List (Assignment n → Bool) → List (NMDT1Label n × NMDT1 n)
  | f₁ :: f₂ :: rest =>
      (⟨f₁, true⟩, .node [(⟨f₂, false⟩, .leaf true)]) :: boundaryDNFToNMDT1Edges rest
  | _ => []

private theorem boundaryDNFToNMDT1Edges_spec {n : Nat} :
    ∀ fs : List (Assignment n → Bool),
      (∀ g ∈ fs, IsMonotoneFn g) → fs.length % 2 = 0 →
      NMDT1.IsValidEdges (boundaryDNFToNMDT1Edges fs) ∧
      NMDT1.heightEdges (boundaryDNFToNMDT1Edges fs) ≤ 2 ∧
      NMDT1.oneLeafEdges (boundaryDNFToNMDT1Edges fs) = fs.length / 2 ∧
      ∀ x : Assignment n, NMDT1.evalEdges (boundaryDNFToNMDT1Edges fs) x = evalBoundaryDNF fs x
  | [], _, _ => ⟨trivial, Nat.zero_le 2, by
      simp [boundaryDNFToNMDT1Edges, NMDT1.oneLeafEdges], fun _ => rfl⟩
  | [_], _, he => by simp at he
  | f₁ :: f₂ :: rest, hm, he => by
      have hm_rest : ∀ g ∈ rest, IsMonotoneFn g := fun g hg => hm g (by simp [hg])
      have ih := boundaryDNFToNMDT1Edges_spec rest hm_rest (by simp at he; omega)
      refine ⟨⟨hm f₁ List.mem_cons_self, ⟨hm f₂ (by simp), trivial, trivial⟩, ih.1⟩, ?_, ?_, fun x => ?_⟩
      · simp only [boundaryDNFToNMDT1Edges, NMDT1.heightEdges, NMDT1.height]
        have hih_h : NMDT1.heightEdges (boundaryDNFToNMDT1Edges rest) ≤ 2 := ih.2.1
        omega
      · simp only [boundaryDNFToNMDT1Edges, NMDT1.oneLeafEdges, NMDT1.oneLeafCount, List.length_cons]
        have hih_l : NMDT1.oneLeafEdges (boundaryDNFToNMDT1Edges rest) = rest.length / 2 := ih.2.2.1
        omega
      · simp only [boundaryDNFToNMDT1Edges, NMDT1.evalEdges, NMDT1.eval, NMDT1Label.eval,
          evalBoundaryDNF, Bool.or_false, ih.2.2.2 x]
        cases f₁ x <;> cases f₂ x <;> simp

/-- **`Theorem 6.1` Upper Bound (Repaired `[AJS23-E2]`):** Every Boolean function `f` is
computed by a height-`≤ 2` valid `NMDT1` with `(alt f + [f 0^n = true] + 1) / 2` `1`-leaves. -/
theorem ajs23_thm6_1_upper {n : Nat} (f : Assignment n → Bool) :
    ∃ t : NMDT1 n,
      t.IsValid ∧ t.height ≤ 2 ∧
      t.oneLeafCount = (alt f + (if f zeroVec then 1 else 0) + 1) / 2 ∧
      ∀ x : Assignment n, t.eval x = f x := by
  let fs0 := canonicalBoundaryDecomp f
  have hL := ajs23_lemma3_1 f
  let fs := if fs0.length % 2 = 0 then fs0 else (fun _ => false) :: fs0
  have hbc : IsBoundaryChain fs := by
    dsimp only [fs]
    split
    · exact hL.1
    · exact isBoundaryChain_cons_const_false hL.1
  have heven : fs.length % 2 = 0 := by
    dsimp only [fs]
    split
    · assumption
    · simp; omega
  have hlen : fs.length / 2 = (alt f + (if f zeroVec then 1 else 0) + 1) / 2 := by
    by_cases hmod : fs0.length % 2 = 0
    · simp only [fs, hmod, ↓reduceIte]; dsimp only [fs0] at hmod ⊢; rw [hL.2.2] at hmod ⊢; omega
    · simp only [fs, hmod, ↓reduceIte, List.length_cons]; dsimp only [fs0]; rw [hL.2.2]
  have hspec := boundaryDNFToNMDT1Edges_spec fs hbc.1 heven
  refine ⟨.node (boundaryDNFToNMDT1Edges fs), hspec.1, hspec.2.1, hspec.2.2.1.trans hlen, fun x => ?_⟩
  change NMDT1.evalEdges (boundaryDNFToNMDT1Edges fs) x = f x
  rw [hspec.2.2.2 x, ← (ajs23_prop3_1 fs hbc heven x).2.1, ← (ajs23_prop3_1 fs hbc heven x).1]
  have heval_fs : evalXor fs x = evalXor fs0 x := by
    dsimp only [fs]
    split
    · rfl
    · simp [evalXor_cons]
  rw [heval_fs, hL.2.1.2 x]

-- Extracts path conjunctions `(Q, R)` (`Q && !R`) for every `1`-leaf in an `NMDT1`.
mutual
  private def nmdt1Terms {n : Nat} : NMDT1 n → List ((Assignment n → Bool) × (Assignment n → Bool))
    | .leaf true => [(fun _ => true, fun _ => false)]
    | .leaf false => []
    | .node edges => nmdt1EdgesTerms edges

  private def nmdt1EdgesTerms {n : Nat} :
      List (NMDT1Label n × NMDT1 n) → List ((Assignment n → Bool) × (Assignment n → Bool))
    | [] => []
    | (lbl, child) :: es =>
        let childT := nmdt1Terms child
        let mapped := if lbl.negated then
          childT.map fun (Q, R) => (Q, fun x => lbl.q x || R x)
        else
          childT.map fun (Q, R) => (fun x => lbl.q x && Q x, R)
        mapped ++ nmdt1EdgesTerms es
end

mutual
  private theorem nmdt1Terms_spec {n : Nat} :
      ∀ t : NMDT1 n,
        (nmdt1Terms t).length = t.oneLeafCount ∧
        (t.IsValid → ∀ p ∈ nmdt1Terms t, IsMonotoneFn p.1 ∧ IsMonotoneFn p.2) ∧
        ∀ x : Assignment n, t.eval x = (nmdt1Terms t).any fun p => p.1 x && !p.2 x
    | .leaf true => ⟨rfl, fun _ p hp => by simp [nmdt1Terms] at hp; subst hp; exact
        ⟨isMonotoneFn_const true, isMonotoneFn_const false⟩, fun _ => rfl⟩
    | .leaf false => ⟨rfl, fun _ _ h => by simp [nmdt1Terms] at h, fun _ => rfl⟩
    | .node edges => nmdt1EdgesTerms_spec edges

  private theorem nmdt1EdgesTerms_spec {n : Nat} :
      ∀ es : List (NMDT1Label n × NMDT1 n),
        (nmdt1EdgesTerms es).length = NMDT1.oneLeafEdges es ∧
        (NMDT1.IsValidEdges es → ∀ p ∈ nmdt1EdgesTerms es, IsMonotoneFn p.1 ∧ IsMonotoneFn p.2) ∧
        ∀ x : Assignment n, NMDT1.evalEdges es x = (nmdt1EdgesTerms es).any fun p => p.1 x && !p.2 x
    | [] => ⟨rfl, fun _ _ h => by simp [nmdt1EdgesTerms] at h, fun _ => rfl⟩
    | (lbl, child) :: es => by
        have hc := nmdt1Terms_spec child
        have he := nmdt1EdgesTerms_spec es
        refine ⟨?_, ?_, fun x => ?_⟩
        · simp only [nmdt1EdgesTerms, NMDT1.oneLeafEdges, List.length_append]
          cases lbl.negated <;> simp [hc.1, he.1]
        · intro ⟨hql, hvc, hves⟩ p hp
          simp only [nmdt1EdgesTerms, List.mem_append] at hp
          rcases hp with h | h
          · cases hneg : lbl.negated <;> simp only [hneg, Bool.false_eq_true, ↓reduceIte,
              List.mem_map] at h
            · obtain ⟨⟨Q, R⟩, hm, rfl⟩ := h
              exact ⟨isMonotoneFn_and hql (hc.2.1 hvc _ hm).1, (hc.2.1 hvc _ hm).2⟩
            · obtain ⟨⟨Q, R⟩, hm, rfl⟩ := h
              exact ⟨(hc.2.1 hvc _ hm).1, isMonotoneFn_or hql (hc.2.1 hvc _ hm).2⟩
          · exact he.2.1 hves p h
        · simp only [nmdt1EdgesTerms, NMDT1.evalEdges, NMDT1Label.eval, List.any_append,
            hc.2.2 x, he.2.2 x]
          congr 1
          cases lbl.negated <;> simp only [Bool.false_eq_true, ↓reduceIte, List.any_map]
          · cases hq : lbl.q x <;> simp [hq, Function.comp_def]
          · cases hq : lbl.q x <;> simp [hq, Function.comp_def]
end

-- Counts `0 → 1` transitions along a chain `xs`.
private def upTrans {n : Nat} (f : Assignment n → Bool) : List (Assignment n) → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if !f a && f b then 1 else 0) + upTrans f (b :: rest)

private theorem chainAlt_le_two_upTrans {n : Nat} (f : Assignment n → Bool) :
    ∀ xs : List (Assignment n),
      chainAlt f xs ≤ 2 * upTrans f xs + (if f (xs.headD zeroVec) then 1 else 0)
  | [] => Nat.zero_le _
  | [_] => Nat.zero_le _
  | a :: b :: rest => by
      have ih := chainAlt_le_two_upTrans f (b :: rest)
      dsimp only [chainAlt, upTrans, List.headD] at ih ⊢
      by_cases ha : f a = true <;> by_cases hb : f b = true <;> simp [ha, hb] at ih ⊢ <;> omega

private theorem upTrans_le_availUp {n : Nat}
    (terms : List ((Assignment n → Bool) × (Assignment n → Bool)))
    (hmono : ∀ p ∈ terms, IsMonotoneFn p.1 ∧ IsMonotoneFn p.2) :
    ∀ xs : List (Assignment n), IsChain xs →
      upTrans (fun x => terms.any fun p => p.1 x && !p.2 x) xs ≤
        (terms.filter fun p => !(p.1 (xs.headD zeroVec))).length
  | [], _ => Nat.zero_le _
  | [_], _ => Nat.zero_le _
  | a :: b :: rest, hch => by
      have ih := upTrans_le_availUp terms hmono (b :: rest) hch.2
      dsimp only [upTrans, List.headD] at ih ⊢
      have huv : leVec a b = true := leVec_of_strictLeVec hch.1
      have hcount : ∀ l : List ((Assignment n → Bool) × (Assignment n → Bool)),
          (∀ p ∈ l, IsMonotoneFn p.1 ∧ IsMonotoneFn p.2) →
          (l.filter fun p => !p.1 a).length =
            (l.filter fun p => !p.1 b).length + (l.filter fun p => !p.1 a && p.1 b).length ∧
          ((∃ p ∈ l, (p.1 a && !p.2 a) = false ∧ (p.1 b && !p.2 b) = true) →
            1 ≤ (l.filter fun p => !p.1 a && p.1 b).length) := by
        intro l hl
        induction l with
        | nil => simp
        | cons p ps ihp =>
            have hp := hl p List.mem_cons_self
            obtain ⟨hl1, hl2⟩ := ihp fun p' hp' => hl p' (List.mem_cons_of_mem p hp')
            simp only [List.filter_cons]
            cases hp1a : p.1 a
            · cases hp1b : p.1 b
              · simp only [Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
                refine ⟨by omega, fun ⟨q, hqm, hqa, hqb⟩ => ?_⟩
                rcases List.mem_cons.mp hqm with rfl | hm'
                · simp [hp1b] at hqb
                · have := hl2 ⟨q, hm', hqa, hqb⟩; omega
              · simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.false_eq_true,
                  ↓reduceIte, List.length_cons]
                exact ⟨by omega, fun _ => by omega⟩
            · have hp1b : p.1 b = true := hp.1 a b huv hp1a
              simp only [hp1b, Bool.not_true, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
              refine ⟨hl1, fun ⟨q, hqm, hqa, hqb⟩ => ?_⟩
              rcases List.mem_cons.mp hqm with rfl | hm'
              · have hp2b : q.2 b = false := by
                  simp only [hp1b, Bool.true_and, Bool.not_eq_true'] at hqb; exact hqb
                have hp2a : q.2 a = false := by
                  cases hp2av : q.2 a with
                  | false => rfl
                  | true => have := hp.2 a b huv hp2av; rw [this] at hp2b; cases hp2b
                simp [hp1a, hp2a] at hqa
              · exact hl2 ⟨q, hm', hqa, hqb⟩
      obtain ⟨hstep, hex_flip⟩ := hcount terms hmono
      by_cases hup : (!(terms.any fun p => p.1 a && !p.2 a) &&
          (terms.any fun p => p.1 b && !p.2 b)) = true
      · simp only [hup, ↓reduceIte]
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, List.any_eq_false] at hup
        obtain ⟨hfa, ⟨p, hp, hpb⟩⟩ := hup
        have hpa : (p.1 a && !p.2 a) = false :=
          Bool.eq_false_iff.mpr fun h => by
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact hfa p hp h
        have := hex_flip ⟨p, hp, hpa, by simp [hpb]⟩
        omega
      · have hupf : (!(terms.any fun p => p.1 a && !p.2 a) &&
            (terms.any fun p => p.1 b && !p.2 b)) = false := Bool.eq_false_iff.mpr hup
        simp only [hupf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        omega

/-- **`Theorem 6.1` Lower Bound (Repaired `[AJS23-E2]`):** Any valid `NMDT1` of arbitrary height
computing `f` must have at least `(alt f + [f 0^n = true] + 1) / 2` `1`-labeled leaves. -/
theorem ajs23_thm6_1_lower {n : Nat} (f : Assignment n → Bool) (t : NMDT1 n)
    (hval : t.IsValid) (hev : ∀ x, t.eval x = f x) :
    (alt f + (if f zeroVec then 1 else 0) + 1) / 2 ≤ t.oneLeafCount := by
  have ht := nmdt1Terms_spec t
  have hcongr : ∀ x, (nmdt1Terms t).any (fun p => p.1 x && !p.2 x) = f x :=
    fun x => (ht.2.2 x).symm.trans (hev x)
  obtain ⟨xs, hch, halt⟩ := alt_exists_chain f
  have hup := upTrans_le_availUp (nmdt1Terms t) (ht.2.1 hval) (zeroVec :: xs) hch
  have hch_eq : chainAlt (fun x => (nmdt1Terms t).any fun p => p.1 x && !p.2 x) (zeroVec :: xs) =
      alt f := by
    rw [← halt]
    clear hch halt hup
    induction (zeroVec :: xs) with
    | nil => rfl
    | cons a rs ih =>
        cases rs with
        | nil => rfl
        | cons b _ => simp only [chainAlt, hcongr a, hcongr b] at ih ⊢; rw [ih]
  have hup_eq : upTrans (fun x => (nmdt1Terms t).any fun p => p.1 x && !p.2 x) (zeroVec :: xs) =
      upTrans f (zeroVec :: xs) := by
    clear hch hch_eq halt hup
    induction (zeroVec :: xs) with
    | nil => rfl
    | cons a rs ih =>
        cases rs with
        | nil => rfl
        | cons b _ => simp only [upTrans, hcongr a, hcongr b] at ih ⊢; rw [ih]
  have h2 := chainAlt_le_two_upTrans f (zeroVec :: xs)
  rw [halt, ← hup_eq] at h2
  dsimp only [List.headD] at h2 hup
  cases hf0 : f zeroVec
  · have hlen := List.length_filter_le (fun p : (Assignment n → Bool) × (Assignment n → Bool) => !p.1 zeroVec)
      (nmdt1Terms t)
    simp only [hf0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h2 ⊢
    omega
  · have hex1 : ∃ p ∈ nmdt1Terms t, p.1 zeroVec = true := by
      have hne : (nmdt1Terms t).any (fun p => p.1 zeroVec && !p.2 zeroVec) = true := by
        rw [hcongr, hf0]
      obtain ⟨p, hp, hpt⟩ := List.any_eq_true.mp hne
      simp only [Bool.and_eq_true] at hpt
      exact ⟨p, hp, hpt.1⟩
    have hlt_f : ((nmdt1Terms t).filter fun p => !p.1 zeroVec).length < (nmdt1Terms t).length := by
      have hlen_lt : ∀ {α : Type} (l : List α) (pred : α → Bool),
          (∃ a ∈ l, pred a = false) → (l.filter pred).length < l.length := by
        intro α l pred ⟨a, ha, hfa⟩
        induction l with
        | nil => cases ha
        | cons x xs ih =>
            simp only [List.filter_cons, List.length_cons]
            rcases List.mem_cons.mp ha with rfl | hm
            · simp only [hfa, Bool.false_eq_true, ↓reduceIte]
              have := List.length_filter_le pred xs; omega
            · have ih' := ih hm
              cases hpx : pred x
              · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.lt_succ_of_lt ih'
              · simp only [↓reduceIte, List.length_cons]; omega
      obtain ⟨p₀, hp₀, hp0t⟩ := hex1
      exact hlen_lt (nmdt1Terms t) (fun p => !p.1 zeroVec) ⟨p₀, hp₀, by simp [hp0t]⟩
    simp only [hf0, ↓reduceIte] at h2 ⊢
    omega

/-- **`[AJS23-E2]` Explicit Witness Refuting `⌈alt(f) / 2⌉`:** for `f(x) := !x 0 || x 1` on
`n = 2` bits, `alt f = 2` (so `(alt f + 1) / 2 = 1`), yet `f 0^n = true` forces every valid
`NMDT1` computing `f` to have at least `2` `1`-leaves. -/
theorem ajs23_e2_refutation :
    let f : Assignment 2 → Bool := fun x => !x 0 || x 1
    alt f = 2 ∧ f zeroVec = true ∧ (alt f + 1) / 2 = 1 ∧
    ∀ t : NMDT1 2, t.IsValid → (∀ x, t.eval x = f x) → 2 ≤ t.oneLeafCount := by
  intro f
  let u₀ : Assignment 2 := fun _ => false
  let u₁ : Assignment 2 := fun i => decide (i.1 = 0)
  let u₂ : Assignment 2 := fun _ => true
  have h01 : strictLeVec u₀ u₁ = true := by decide
  have h12 : strictLeVec u₁ u₂ = true := by decide
  have hch : IsChain [u₀, u₁, u₂] := ⟨h01, h12, trivial⟩
  have hca : chainAlt f [u₀, u₁, u₂] = 2 := by decide
  have hge2 : 2 ≤ alt f := by
    have := chainAlt_le_alt f [u₀, u₁, u₂] hch
    omega
  have hle2 : alt f ≤ 2 := by
    obtain ⟨xs, hxs_ch, hxs_alt⟩ := alt_exists_chain f
    have hup : ∀ ys : List (Assignment 2), IsChain ys → chainAlt f ys ≤ 2 := by
      have aux : ∀ l : List (Assignment 2), IsChain l →
          ∀ a : Assignment 2, IsChain (a :: l) →
          chainAlt f (a :: l) ≤ (if !a 0 then 2 else if !a 1 then 1 else 0) := by
        intro l
        induction l with
        | nil => intro _ a _; cases a 0 <;> cases a 1 <;> simp [chainAlt]
        | cons b bs ih =>
            intro hbl a hal
            have hbl2 : IsChain bs := by cases bs with | nil => trivial | cons _ _ => exact hbl.2
            have ihb := ih hbl2 b hbl
            obtain ⟨hle, hne⟩ := (strictLeVec_iff a b).mp hal.1
            have ha0_le : a 0 = true → b 0 = true := fun h => hle 0 h
            have ha1_le : a 1 = true → b 1 = true := fun h => hle 1 h
            have hne_bit : a 0 ≠ b 0 ∨ a 1 ≠ b 1 := by
              by_contra hcon
              have hc : ¬ a 0 ≠ b 0 ∧ ¬ a 1 ≠ b 1 := not_or.mp hcon
              have h0 : a 0 = b 0 := Decidable.not_not.mp hc.1
              have h1 : a 1 = b 1 := Decidable.not_not.mp hc.2
              apply hne; funext ⟨i, hi⟩
              rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> assumption
            dsimp only [chainAlt]
            cases ha0v : a 0 <;> cases ha1v : a 1 <;> cases hb0v : b 0 <;> cases hb1v : b 1 <;>
              (simp_all [f]; all_goals omega)
      intro ys hys
      cases ys with
      | nil => simp [chainAlt]
      | cons a as =>
          have hys2 : IsChain as := by cases as with | nil => trivial | cons _ _ => exact hys.2
          have := aux as hys2 a hys
          cases ha0 : a 0 <;> cases ha1 : a 1 <;> simp [ha0, ha1] at this ⊢ <;> omega
    rw [← hxs_alt]
    exact hup (zeroVec :: xs) hxs_ch
  have halt_eq : alt f = 2 := by omega
  have hf0 : f zeroVec = true := rfl
  refine ⟨halt_eq, hf0, by rw [halt_eq], fun t hv hev => ?_⟩
  have hlb := ajs23_thm6_1_lower f t hv hev
  rw [halt_eq, hf0] at hlb
  simp at hlb
  omega

end NonAdaptiveAndNMDT

/-! ## Section 4: Randomized Monotone Decision Trees (`Thm 7.1` `[AJS23-E1]`, `Thm 7.2`) -/

section RandomizedCollapse

-- Shifts wire indices of a multi-output circuit DAG after `base` precomputed input wires.
private def shiftGate {n : Nat} (inWires : List Nat) (base : Nat) :
    CircuitGate inWires.length → CircuitGate n
  | .const b => .const b
  | .input j => .andList [inWires[j.1]'j.2]
  | .notGate src => .notGate (base + src)
  | .andList ins => .andList (ins.map (base + ·))
  | .orList ins => .orList (ins.map (base + ·))

private theorem embedDAG_spec {n : Nat} (gs : List (CircuitGate n)) (hwf : GatesWellFormed gs)
    (inWires : List Nat) (hin : ∀ w ∈ inWires, w < gs.length)
    (D : MultiAndOrNegDAG inWires.length inWires.length) (hDwf : D.WellFormed) :
    let shifted := gs ++ D.gates.map (shiftGate inWires gs.length)
    GatesWellFormed shifted ∧
    negCount shifted = negCount gs + D.negGates ∧
    (∀ i : Fin inWires.length, gs.length + D.outputs i < shifted.length) ∧
    ∀ (x : Assignment n) (i : Fin inWires.length),
      evalWire shifted x (gs.length + D.outputs i) =
        D.eval (fun j => evalWire gs x (inWires[j.1]'j.2)) i := by
  let shifted := gs ++ D.gates.map (shiftGate (n := n) inWires gs.length)
  have hbase_wf : ∀ (ds : List (CircuitGate inWires.length)),
      GatesWellFormed ds →
      (∀ (j : Nat) (hj : j < ds.length),
        (shiftGate (n := n) inWires gs.length ds[j]).RefsLt (gs.length + j)) ∧
      negCount (ds.map (shiftGate (n := n) inWires gs.length)) = negCount ds ∧
      ∀ (x : Assignment n),
        evalWireList (gs ++ ds.map (shiftGate (n := n) inWires gs.length)) x =
          evalWireList gs x ++
            evalWireList ds (fun j => evalWire gs x (inWires[j.1]'j.2)) := by
    intro ds hds
    induction ds using List.reverseRecOn with
    | nil =>
        refine ⟨fun _ h => by simp at h, by simp [negCount], fun x => ?_⟩
        simp [evalWireList]
    | append_singleton ds' d ih =>
        have hds' : GatesWellFormed ds' := fun j hj => by
          have hm := hds j (by simp; omega)
          rw [List.getElem_append_left hj] at hm; exact hm
        obtain ⟨ih_ref, ih_neg, ih_ev⟩ := ih hds'
        have hd_ref : d.RefsLt ds'.length := by
          simpa [List.getElem_append_right (le_refl _)] using hds ds'.length (by simp)
        have hshift_ref : (shiftGate (n := n) inWires gs.length d).RefsLt (gs.length + ds'.length) := by
          cases d with
          | const _ => trivial
          | input j =>
              intro w hw
              simp only [List.mem_singleton] at hw; subst hw
              exact lt_of_lt_of_le (hin _ (List.getElem_mem j.2)) (Nat.le_add_right _ _)
          | notGate s => exact Nat.add_lt_add_left hd_ref gs.length
          | andList ins =>
              intro w hw
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
              exact Nat.add_lt_add_left (hd_ref u hu) gs.length
          | orList ins =>
              intro w hw
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
              exact Nat.add_lt_add_left (hd_ref u hu) gs.length
        refine ⟨fun j hj => ?_, ?_, fun x => ?_⟩
        · simp only [List.length_append, List.length_singleton] at hj
          by_cases hjl : j < ds'.length
          · rw [List.getElem_append_left hjl]; exact ih_ref j hjl
          · have heq : j = ds'.length := by omega
            subst heq
            simpa [List.getElem_append_right (le_refl _)] using hshift_ref
        · have hnot_eq : (shiftGate (n := n) inWires gs.length d).isNot = d.isNot := by cases d <;> rfl
          unfold negCount at ih_neg ⊢
          rw [List.map_append, List.map_singleton, List.countP_append, List.countP_append,
            List.countP_singleton, List.countP_singleton, ih_neg, hnot_eq]
        · have hsplit : gs ++ (ds' ++ [d]).map (shiftGate (n := n) inWires gs.length) =
              (gs ++ ds'.map (shiftGate (n := n) inWires gs.length)) ++
                [shiftGate (n := n) inWires gs.length d] := by
            simp [List.append_assoc]
          rw [hsplit, evalWireList_append_singleton, ih_ev x, evalWireList_append_singleton,
            ← List.append_assoc]
          congr 1
          simp only [List.cons.injEq, and_true]
          have hlen_gs : (evalWireList gs x).length = gs.length := evalWireList_length gs x
          have hgate_eq : ∀ w : Nat,
              (evalWireList gs x ++
                evalWireList ds' (fun j => evalWire gs x (inWires[j.1]'j.2))).getD
                (gs.length + w) false =
              (evalWireList ds' (fun j => evalWire gs x (inWires[j.1]'j.2))).getD w false := by
            intro w
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen_gs,
              Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]
          cases d with
          | const _ => rfl
          | input j =>
              simp only [shiftGate, evalGate, List.all_cons, List.all_nil, Bool.and_true]
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left
                (by rw [hlen_gs]; exact hin _ (List.getElem_mem j.2))]
              rfl
          | notGate s => simp only [shiftGate, evalGate, hgate_eq]
          | andList ins =>
              simp only [shiftGate, evalGate, List.all_map, Function.comp_def, hgate_eq]
          | orList ins =>
              simp only [shiftGate, evalGate, List.any_map, Function.comp_def, hgate_eq]
  obtain ⟨href, hneg, hev⟩ := hbase_wf D.gates hDwf.1
  refine ⟨fun j hj => ?_, by rw [negCount_append, hneg]; rfl, fun i => ?_, fun x i => ?_⟩
  · simp only [List.length_append, List.length_map] at hj
    by_cases hjg : j < gs.length
    · rw [List.getElem_append_left hjg]; exact hwf j hjg
    · rw [List.getElem_append_right (by omega), List.getElem_map]
      have hj' : j - gs.length < D.gates.length := by omega
      have := href (j - gs.length) hj'
      rw [Nat.add_sub_cancel' (by omega : gs.length ≤ j)] at this
      exact this
  · simp only [List.length_append, List.length_map]
    exact Nat.add_lt_add_left (hDwf.2 i) gs.length
  · simp only [evalWire, MultiAndOrNegDAG.eval, hev x]
    have hlen_gs : (evalWireList gs x).length = gs.length := evalWireList_length gs x
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen_gs,
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]

-- Extracts `(posQ, negAny, weight)` for each `1`-leaf in an `RMDT n` with `r + height ≤ h`.
private def oneLeafItems {n : Nat} (h r : Nat) (pos neg : Assignment n → Bool) :
    RMDT n → List ((Assignment n → Bool) × (Assignment n → Bool) × Nat)
  | .leaf true => [(pos, neg, 2 ^ (h - r))]
  | .leaf false => []
  | .rand lo hi =>
      oneLeafItems h (r + 1) pos neg lo ++ oneLeafItems h (r + 1) pos neg hi
  | .branch q lo hi =>
      oneLeafItems h r pos (fun x => neg x || q x) lo ++
        oneLeafItems h r (fun x => pos x && q x) neg hi

private theorem foldl_items_append {n : Nat}
    (l₁ l₂ : List ((Assignment n → Bool) × (Assignment n → Bool) × Nat)) (x : Assignment n) :
    (l₁ ++ l₂).foldl (fun acc it => acc + if it.1 x && !it.2.1 x then (it.2.2 : Rat) else 0) 0 =
      l₁.foldl (fun acc it => acc + if it.1 x && !it.2.1 x then (it.2.2 : Rat) else 0) 0 +
      l₂.foldl (fun acc it => acc + if it.1 x && !it.2.1 x then (it.2.2 : Rat) else 0) 0 := by
  have hshift : ∀ (l : List ((Assignment n → Bool) × (Assignment n → Bool) × Nat)) (init : Rat),
      l.foldl (fun acc it => acc + if it.1 x && !it.2.1 x then (it.2.2 : Rat) else 0) init =
        init + l.foldl
          (fun acc it => acc + if it.1 x && !it.2.1 x then (it.2.2 : Rat) else 0) 0 := by
    intro l; induction l with
    | nil => intro _; simp
    | cons a as iha =>
        intro init; simp only [List.foldl_cons, zero_add]
        have h1 := iha (init + if (a.1 x && !a.2.1 x) = true then (a.2.2 : Rat) else 0)
        have h2 := iha (if (a.1 x && !a.2.1 x) = true then (a.2.2 : Rat) else 0)
        linarith
  rw [List.foldl_append, hshift l₂]

private theorem oneLeafItems_spec {n : Nat} :
    ∀ (t : RMDT n) (h r : Nat) (pos neg : Assignment n → Bool),
      t.IsMonotone → IsMonotoneFn pos → IsMonotoneFn neg → r + t.height ≤ h →
      (oneLeafItems h r pos neg t).length = t.oneLeafCount ∧
      (∀ item ∈ oneLeafItems h r pos neg t,
        IsMonotoneFn item.1 ∧ IsMonotoneFn item.2.1 ∧ 0 < item.2.2) ∧
      (t.rightmostLeaf = true → ∃ pref last,
        oneLeafItems h r pos neg t = pref ++ [last] ∧ last.2.1 = neg) ∧
      ∀ x : Assignment n,
        (oneLeafItems h r pos neg t).foldl
            (fun acc item => acc + if item.1 x && !item.2.1 x then (item.2.2 : Rat) else 0) 0 =
          ((if pos x && !neg x then (1 : Rat) else 0) * t.probOne x * (2 ^ (h - r) : Rat))
  | .leaf true, h, r, pos, neg, _, hp, hn, _ => by
      refine ⟨rfl, (fun _ hmem => by
        simp only [oneLeafItems, List.mem_singleton] at hmem; subst hmem
        exact ⟨hp, hn, Nat.pow_pos (by omega : 0 < 2)⟩),
        (fun _ => ⟨[], (pos, neg, 2 ^ (h - r)), rfl, rfl⟩), fun x => ?_⟩
      simp only [oneLeafItems, List.foldl_cons, List.foldl_nil, zero_add, RMDT.probOne]
      cases pos x <;> cases neg x <;> norm_num
  | .leaf false, _, _, _, _, _, _, _, _ => by
      refine ⟨rfl, (fun _ hmem => absurd hmem List.not_mem_nil),
        (fun hrm => absurd hrm Bool.false_ne_true), fun x => ?_⟩
      simp [oneLeafItems, RMDT.probOne]
  | .rand lo hi, h, r, pos, neg, ⟨hml, hmr⟩, hp, hn, hbd => by
      have hlo_bd : r + 1 + lo.height ≤ h := by
        simp only [RMDT.height] at hbd; have := Nat.le_max_left lo.height hi.height; omega
      have hhi_bd : r + 1 + hi.height ≤ h := by
        simp only [RMDT.height] at hbd; have := Nat.le_max_right lo.height hi.height; omega
      obtain ⟨l1, m1, rm1, ev1⟩ := oneLeafItems_spec lo h (r + 1) pos neg hml hp hn hlo_bd
      obtain ⟨l2, m2, rm2, ev2⟩ := oneLeafItems_spec hi h (r + 1) pos neg hmr hp hn hhi_bd
      refine ⟨by simp [oneLeafItems, RMDT.oneLeafCount, l1, l2], fun item hmem => ?_, fun hrm_t => ?_,
        fun x => ?_⟩
      · rcases List.mem_append.mp hmem with h1 | h2
        · exact m1 item h1
        · exact m2 item h2
      · obtain ⟨pref, last, heq, hlast⟩ := rm2 hrm_t
        exact ⟨oneLeafItems h (r + 1) pos neg lo ++ pref, last,
          by simp [oneLeafItems, heq, List.append_assoc], hlast⟩
      · simp only [oneLeafItems]; rw [foldl_items_append, ev1 x, ev2 x]
        have hpow_eq : (2 ^ (h - r) : Rat) = 2 * (2 ^ (h - (r + 1)) : Rat) := by
          have hexp : h - r = (h - (r + 1)) + 1 := by omega
          rw [hexp, pow_succ']
        simp only [RMDT.probOne, hpow_eq]; ring
  | .branch q lo hi, h, r, pos, neg, ⟨hmq, hml, hmr⟩, hp, hn, hbd => by
      have hlo_bd : r + lo.height ≤ h := by
        simp only [RMDT.height] at hbd; have := Nat.le_max_left lo.height hi.height; omega
      have hhi_bd : r + hi.height ≤ h := by
        simp only [RMDT.height] at hbd; have := Nat.le_max_right lo.height hi.height; omega
      obtain ⟨l1, m1, _, ev1⟩ := oneLeafItems_spec lo h r pos (fun z => neg z || q z)
        hml hp (isMonotoneFn_or hn hmq) hlo_bd
      obtain ⟨l2, m2, rm2, ev2⟩ := oneLeafItems_spec hi h r (fun z => pos z && q z) neg
        hmr (isMonotoneFn_and hp hmq) hn hhi_bd
      refine ⟨by simp [oneLeafItems, RMDT.oneLeafCount, l1, l2], fun item hmem => ?_, fun hrm_t => ?_,
        fun x => ?_⟩
      · rcases List.mem_append.mp hmem with h1 | h2
        · exact m1 item h1
        · exact m2 item h2
      · obtain ⟨pref, last, heq, hlast⟩ := rm2 hrm_t
        exact ⟨oneLeafItems h r pos (fun z => neg z || q z) lo ++ pref, last,
          by simp [oneLeafItems, heq, List.append_assoc], hlast⟩
      · simp only [oneLeafItems]; rw [foldl_items_append, ev1 x, ev2 x]
        simp only [RMDT.probOne]
        cases q x <;> simp

-- Zero-negation monotone DNF implementing any monotone Boolean function on `Assignment n`.
private def monotoneFnDNF {n : Nat} (gs : List (CircuitGate n)) (q : Assignment n → Bool) :
    List (CircuitGate n) × Nat :=
  let clauses := ((allAssignments n).filter q).map fun a =>
    ((List.finRange n).filter fun i => a i).map Fin.val
  pushDNF gs clauses

private theorem monotoneFnDNF_spec {n : Nat} (gs : List (CircuitGate n)) (hwf : GatesWellFormed gs)
    (hin : ∀ i : Fin n, i.1 < gs.length) (hin_eval : ∀ (x : Assignment n) (i : Fin n),
      evalWire gs x i.1 = x i) (q : Assignment n → Bool) (hq : IsMonotoneFn q) :
    let res := monotoneFnDNF gs q
    (∃ suf, gs ++ suf = res.1) ∧
    GatesWellFormed res.1 ∧
    negCount res.1 = negCount gs ∧
    res.2 < res.1.length ∧
    ∀ x : Assignment n, evalWire res.1 x res.2 = q x := by
  dsimp only [monotoneFnDNF]
  have hcl : ∀ ins ∈ ((allAssignments n).filter q).map
      (fun a => ((List.finRange n).filter fun i => a i).map Fin.val),
      ∀ v ∈ ins, v < gs.length := by
    intro ins hins v hv
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hins
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    exact hin i
  have hd := pushDNF_spec gs hwf _ hcl
  obtain ⟨hsuf, wf1, neg1, bnd1, eval1⟩ := hd
  refine ⟨hsuf, wf1, neg1, bnd1, fun x => ?_⟩
  rw [eval1 x]
  cases hqx : q x
  · apply Bool.eq_false_iff.mpr
    intro htrue
    rw [List.any_eq_true] at htrue
    obtain ⟨ins, hins, hall⟩ := htrue
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hins
    simp only [List.mem_filter, mem_allAssignments, true_and] at ha
    rw [List.all_eq_true] at hall
    have hle : leVec a x = true := by
      rw [leVec_iff]
      intro i hai
      have hmem : i.1 ∈ ((List.finRange n).filter fun j => a j).map Fin.val :=
        List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, hai⟩, rfl⟩
      have hwt := hall i.1 hmem
      simpa [hin_eval x i] using hwt
    have hqxt := hq a x hle ha
    rw [hqx] at hqxt; cases hqxt
  · rw [List.any_eq_true]
    refine ⟨((List.finRange n).filter fun i => x i).map Fin.val,
      List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨mem_allAssignments x, hqx⟩, rfl⟩, ?_⟩
    rw [List.all_eq_true]
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    simp only [List.mem_filter, List.mem_finRange, true_and] at hi
    rw [hin_eval x i, hi]

-- Sequentially builds monotone wires `q_0, ..., q_{m-1}` using `monotoneFnDNF`.
private def buildMonotoneWires {n : Nat} :
    List (Assignment n → Bool) → List (CircuitGate n) → List (CircuitGate n) × List Nat
  | [], gs => (gs, [])
  | q :: qs, gs =>
      let (gs1, w) := monotoneFnDNF gs q
      let (gs2, ws) := buildMonotoneWires qs gs1
      (gs2, w :: ws)

private theorem buildMonotoneWires_spec {n : Nat} :
    ∀ (qs : List (Assignment n → Bool)) (gs : List (CircuitGate n)),
      GatesWellFormed gs →
      (∀ i : Fin n, i.1 < gs.length) →
      (∀ (x : Assignment n) (i : Fin n), evalWire gs x i.1 = x i) →
      (∀ q ∈ qs, IsMonotoneFn q) →
      let res := buildMonotoneWires qs gs
      (∃ suf, gs ++ suf = res.1) ∧
      GatesWellFormed res.1 ∧
      negCount res.1 = negCount gs ∧
      res.2.length = qs.length ∧
      (∀ w ∈ res.2, w < res.1.length) ∧
      ∀ (x : Assignment n) (k : Nat) (hk : k < qs.length),
        evalWire res.1 x res.2[k]! = qs[k] x
  | [], gs, hwf, _, _, _ => by
      dsimp only [buildMonotoneWires]
      exact ⟨⟨[], by simp⟩, hwf, rfl, rfl, fun _ h => absurd h List.not_mem_nil,
        fun _ k hk => by simp at hk⟩
  | q :: qs, gs, hwf, hin, hin_ev, hq => by
      dsimp only [buildMonotoneWires]
      have hq0 := hq q List.mem_cons_self
      have hd := monotoneFnDNF_spec gs hwf hin hin_ev q hq0
      obtain ⟨⟨s1, hs1⟩, wf1, neg1, bnd1, ev1⟩ := hd
      set st1 := monotoneFnDNF gs q
      have hin1 : ∀ i : Fin n, i.1 < st1.1.length := fun i => by
        rw [← hs1]; simp; exact lt_of_lt_of_le (hin i) (Nat.le_add_right _ _)
      have hin_ev1 : ∀ (x : Assignment n) (i : Fin n), evalWire st1.1 x i.1 = x i := fun x i => by
        rw [← hs1, evalWire_append_left gs s1 x (hin i), hin_ev x i]
      have ih := buildMonotoneWires_spec qs st1.1 wf1 hin1 hin_ev1
        (fun q' hq' => hq q' (List.mem_cons_of_mem q hq'))
      obtain ⟨⟨s2, hs2⟩, wf2, neg2, len2, bnd2, ev2⟩ := ih
      refine ⟨⟨s1 ++ s2, by rw [← hs2, ← hs1, List.append_assoc]⟩, wf2, neg2.trans neg1,
        by simp [len2], fun w hw => ?_, fun x k hk => ?_⟩
      · rcases List.mem_cons.mp hw with rfl | hm
        · rw [← hs2]; simp; exact lt_of_lt_of_le bnd1 (Nat.le_add_right _ _)
        · exact bnd2 w hm
      · simp only [List.length_cons] at hk
        have hk_len : k < (st1.2 :: (buildMonotoneWires qs st1.1).2).length := by
          rw [List.length_cons, len2]; omega
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk_len, Option.getD_some]
        cases k with
        | zero => simp only [List.getElem_cons_zero]; rw [← hs2, evalWire_append_left st1.1 s2 x bnd1, ev1 x]
        | succ k' =>
            simp only [List.getElem_cons_succ]
            have hev := ev2 x k' (by omega)
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [len2]; omega),
              Option.getD_some] at hev
            exact hev

-- Helper separating rational probability rounding from local circuit definitions.
private theorem rmdt_decide_prob_ge {h : Nat} (S T : Nat) (p : Rat) (gx : Bool)
    (hS : (S : Rat) = p * (2 * (2 ^ (h - 1) : Rat))) (hT : (T : Rat) = (2 ^ (h - 1) : Rat))
    (hc : if gx = true then (2 : Rat) / 3 ≤ p else p ≤ 1 / 3) :
    decide (T ≤ S) = gx := by
  have hpow_pos : (0 : Rat) < (2 ^ (h - 1) : Rat) := pow_pos (by norm_num) _
  cases gx <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc
  · have hlt_rat : (S : Rat) < (T : Rat) := by rw [hS, hT]; nlinarith
    exact decide_eq_false (Nat.not_le_of_gt (by
      by_contra hge; have : (T : Rat) ≤ (S : Rat) := by exact_mod_cast Nat.le_of_not_lt hge
      linarith))
  · have hle_rat : (T : Rat) ≤ (S : Rat) := by rw [hS, hT]; nlinarith
    exact decide_eq_true (by
      by_contra hlt; have : (S : Rat) < (T : Rat) := by exact_mod_cast Nat.lt_of_not_le hlt
      linarith)

-- Turns an `RMDT` with `1 ≤ h` and `(oneLeafCount < 2^(h-1) ∨ (oneLeafCount = 2^(h-1) ∧ rightmostLeaf))`
-- into an `AndOrNegDAG` computing `g` with at most `h - 1` negations.
private theorem rmdt_to_circuit_core {n : Nat} (g : Assignment n → Bool) (t : RMDT n)
    (h : Nat) (hh : 1 ≤ h) (ht_h : t.height ≤ h) (htm : t.IsMonotone) (htc : t.Computes g)
    (hcap : t.oneLeafCount < 2 ^ (h - 1) ∨ (t.oneLeafCount = 2 ^ (h - 1) ∧ t.rightmostLeaf = true)) :
    ∃ C : AndOrNegDAG n, C.WellFormed ∧ C.negGates ≤ h - 1 ∧ ∀ x, C.eval x = g x := by
  let items := oneLeafItems h 0 (fun _ => true) (fun _ => false) t
  have his := oneLeafItems_spec t h 0 (fun _ => true) (fun _ => false) htm
    (isMonotoneFn_const true) (isMonotoneFn_const false) (by omega)
  let gs0 : List (CircuitGate n) := (List.finRange n).map CircuitGate.input ++ [.const true]
  have hwf0 : GatesWellFormed gs0 := by
    intro i hi
    rcases Nat.lt_or_ge i n with hin | hin
    · have : gs0[i] = CircuitGate.input ⟨i, hin⟩ := by
        simp [gs0, List.getElem_append_left, hin]
      rw [this]; trivial
    · have : i = n := by simp [gs0] at hi; omega
      subst this; simp [gs0, CircuitGate.RefsLt]
  have hneg0 : negCount gs0 = 0 := by
    simp only [gs0, negCount, List.countP_append, List.countP_map, List.countP_cons, List.countP_nil]
    have : (List.finRange n).countP (CircuitGate.isNot ∘ CircuitGate.input) = 0 :=
      List.countP_eq_zero.mpr fun _ _ => by simp [CircuitGate.isNot]
    simp [this, CircuitGate.isNot]
  have hin0 : ∀ i : Fin n, i.1 < gs0.length := fun i => by simp [gs0]
  have hin_ev0 : ∀ (x : Assignment n) (i : Fin n), evalWire gs0 x i.1 = x i := fun x i => by
    rw [show gs0 = ((List.finRange n).map CircuitGate.input) ++ [.const true] from rfl,
      evalWire_append_left _ [.const true] x (by simp)]
    have aux : ∀ (l : List (Fin n)) (k : Nat) (hk : k < l.length),
        evalWire (l.map CircuitGate.input) x k = x l[k] := by
      intro l; induction l using List.reverseRecOn with
      | nil => intro _ hk; simp at hk
      | append_singleton l' a ih =>
          intro k hk
          simp only [List.map_append, List.map_singleton, List.length_append,
            List.length_singleton] at hk ⊢
          by_cases hkl : k < l'.length
          · rw [evalWire_append_left _ [CircuitGate.input a] x (by simp; exact hkl),
              ih k hkl, List.getElem_append_left hkl]
          · obtain rfl : k = l'.length := by omega
            have hst := evalWire_append_singleton (l'.map (CircuitGate.input (n := n))) (.input a) x
            rw [show (l'.map (CircuitGate.input (n := n))).length = l'.length by simp] at hst; rw [hst]; simp [evalGate]
    simpa [List.getElem_finRange] using aux (List.finRange n) i.1 (by simp)
  have hwt0 : n < gs0.length := by simp [gs0]
  have hwt_ev0 : ∀ x, evalWire gs0 x n = true := fun x => by
    have hst := evalWire_append_singleton ((List.finRange n).map (CircuitGate.input (n := n))) (.const true) x
    rw [show ((List.finRange n).map (CircuitGate.input (n := n))).length = n by simp] at hst
    change evalWire (((List.finRange n).map CircuitGate.input) ++ [.const true]) x n = true; rw [hst]; rfl
  let posQs := items.map Prod.fst
  obtain ⟨⟨sP, hsP⟩, wfP, negP, lenP, bndP, evP⟩ := buildMonotoneWires_spec posQs gs0 hwf0 hin0 hin_ev0
    (fun q hq => by obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hq; exact (his.2.1 it hit).1)
  set stP := buildMonotoneWires posQs gs0
  have hinP : ∀ i : Fin n, i.1 < stP.1.length := fun i => by rw [← hsP]; simp; omega
  have hin_evP : ∀ (x : Assignment n) (i : Fin n), evalWire stP.1 x i.1 = x i := fun x i => by
    rw [← hsP, evalWire_append_left gs0 sP x (hin0 i), hin_ev0 x i]
  have hwtP : n < stP.1.length := by rw [← hsP]; simp; omega
  have hwt_evP : ∀ x, evalWire stP.1 x n = true := fun x => by
    rw [← hsP, evalWire_append_left gs0 sP x hwt0, hwt_ev0 x]
  let m : Nat := if t.oneLeafCount < 2 ^ (h - 1) then items.length else items.length - 1
  have hitems_len : items.length = t.oneLeafCount := his.1
  have hm_lt : m < 2 ^ (h - 1) := by
    dsimp only [m]
    rcases hcap with hlt | ⟨heq, _⟩
    · simp only [hlt, ↓reduceIte]; omega
    · have _ := Nat.pow_pos (a := 2) (n := h - 1) (by omega)
      by_cases hlt : t.oneLeafCount < 2 ^ (h - 1) <;> simp only [hlt, ↓reduceIte] <;> omega
  have hclog_m : Nat.clog 2 (m + 1) ≤ h - 1 :=
    Nat.clog_le_iff_le_pow (by omega : 1 < 2) |>.mpr (by omega)
  let negList := (items.take m).map (fun it => it.2.1)
  have hneg_build := buildMonotoneWires_spec negList stP.1 wfP hinP hin_evP
    (fun q hq => by
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hq; exact (his.2.1 it (List.mem_of_mem_take hit)).2.1)
  obtain ⟨⟨sN, hsN⟩, wfN, negN, lenN, bndN, evN⟩ := hneg_build
  set stN := buildMonotoneWires negList stP.1
  let invD := fischerInverter stN.2.length
  have hinv := fischerInverter_spec stN.2.length
  have hinv_ev : ∀ (a : Assignment stN.2.length) (i : Fin stN.2.length), invD.eval a i = !a i :=
    hinv.2.2
  have hemb := embedDAG_spec stN.1 wfN stN.2 bndN invD hinv.1
  set gsI := stN.1 ++ invD.gates.map (shiftGate stN.2 stN.1.length)
  have hm_le : m ≤ items.length := by dsimp only [m]; split <;> omega
  have hlen_stN : stN.2.length = m := by
    rw [lenN]; simp [negList, List.length_take]; omega
  have hnegI : negCount gsI ≤ h - 1 := by
    have hc_eq : Nat.clog 2 (stN.2.length + 1) = Nat.clog 2 (m + 1) := by rw [hlen_stN]
    have hinv_le : invD.negGates ≤ Nat.clog 2 (m + 1) := hc_eq ▸ hinv.2.1
    rw [hemb.2.1, negN, negP, hneg0]; omega
  let cGates : List (CircuitGate n) := (List.range items.length).map fun ℓ =>
    if hℓ : ℓ < m then
      CircuitGate.andList [stP.2[ℓ]!,
        stN.1.length + invD.outputs ⟨ℓ, by rw [lenN]; simp [negList, List.length_take]; omega⟩]
    else CircuitGate.andList [stP.2[ℓ]!, n]
  have hcGates_refs : ∀ g' ∈ cGates, g'.RefsLt gsI.length := by
    intro g' hg'
    obtain ⟨ℓ, hℓr, rfl⟩ := List.mem_map.mp hg'
    rw [List.mem_range] at hℓr
    have hℓ_p : ℓ < stP.2.length := by rw [lenP]; simp [posQs, hℓr]
    have hlen_stN_ge : stP.1.length ≤ stN.1.length := by rw [← hsN]; simp
    have hlen_gsI_ge : stN.1.length ≤ gsI.length := by simp [gsI]
    have hp_lt : stP.2[ℓ]! < stP.1.length := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hℓ_p, Option.getD_some]
      exact bndP _ (List.getElem_mem hℓ_p)
    split <;> intro w hw <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    · rcases hw with rfl | rfl <;> [omega; exact hemb.2.2.1 _]
    · rcases hw with rfl | rfl <;> omega
  let gsC := gsI ++ cGates
  have hwfC : GatesWellFormed gsC := fun i hi => by
    simp only [gsC, List.length_append] at hi
    by_cases hiI : i < gsI.length
    · rw [List.getElem_append_left hiI]; exact hemb.1 i hiI
    · have hlt_c : i - gsI.length < cGates.length := by omega
      rw [List.getElem_append_right (by omega)]
      have href := hcGates_refs _ (List.getElem_mem hlt_c)
      cases hg : cGates[i - gsI.length] with
      | const _ | input _ => trivial
      | notGate s => rw [hg] at href; exact lt_of_lt_of_le href (by omega)
      | andList ins | orList ins => rw [hg] at href; exact fun w hw => lt_of_lt_of_le (href w hw) (by omega)
  have hnegC : negCount gsC = negCount gsI := by
    have hc_neg : negCount cGates = 0 := by
      dsimp only [cGates]; rw [negCount, List.countP_map]
      exact List.countP_eq_zero.mpr fun ℓ _ => by
        dsimp only [Function.comp_def]; split <;> simp [CircuitGate.isNot]
    simp [gsC, hc_neg]
  let cWires := (List.range items.length).map (gsI.length + ·)
  let thresh := 2 ^ (h - 1)
  let subClauses :=
    (((cWires.zip (items.map fun it => it.2.2)).sublists).filter
      fun sub => decide (thresh ≤ (sub.map Prod.snd).sum)).map (List.map Prod.fst)
  have hsub_refs : ∀ ins ∈ subClauses, ∀ v ∈ ins, v < gsC.length := by
    intro ins hins v hv
    obtain ⟨sub, hsub_f, rfl⟩ := List.mem_map.mp hins
    obtain ⟨⟨v', wt⟩, hp, rfl⟩ := List.mem_map.mp hv
    have hp_sub := (List.mem_sublists.mp (List.mem_filter.mp hsub_f).1).subset hp
    have hp_w := List.of_mem_zip hp_sub
    obtain ⟨k, hk, hkw⟩ := List.mem_map.mp hp_w.1
    rw [List.mem_range] at hk
    rw [← hkw]
    simp [gsC, cGates, hk]
  have hres := pushDNF_spec gsC hwfC subClauses hsub_refs
  obtain ⟨⟨sF, hsF⟩, wfF, negF, bndF, evF⟩ := hres
  set stF := pushDNF gsC subClauses
  refine ⟨⟨stF.1, stF.2⟩, ⟨wfF, bndF⟩, by rw [AndOrNegDAG.negGates, negF, hnegC]; exact hnegI, fun x => ?_⟩
  change evalWire stF.1 x stF.2 = g x
  rw [evF x]
  -- Evaluate `cWires[ℓ]` on `x` equals `items[ℓ].1 x && !items[ℓ].2.1 x`.
  have hcWire_eval : ∀ ℓ (hℓ : ℓ < items.length),
      evalWire gsC x (gsI.length + ℓ) = (items[ℓ].1 x && !items[ℓ].2.1 x) := by
    intro ℓ hℓ
    have hpre_split : ∀ (cs : List (CircuitGate n)), (∀ g' ∈ cs, g'.RefsLt gsI.length) →
        evalWireList (gsI ++ cs) x = evalWireList gsI x ++ cs.map (evalGate (evalWireList gsI x) x) := by
      intro cs hcs; induction cs using List.reverseRecOn with
      | nil => simp
      | append_singleton cs' g' ihc =>
          rw [show gsI ++ (cs' ++ [g']) = (gsI ++ cs') ++ [g'] by simp [List.append_assoc],
            evalWireList_append_singleton, ihc (fun a ha => hcs a (by simp [ha])),
            List.map_append, List.map_singleton]
          simp only [List.append_assoc, List.append_right_inj, List.cons.injEq, and_true]
          have hg'_ref : g'.RefsLt gsI.length := hcs g' (by simp)
          have hlenI : (evalWireList gsI x).length = gsI.length := evalWireList_length gsI x
          cases g' with
          | const _ | input _ => rfl
          | notGate s =>
              simp only [evalGate]
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlenI]; exact hg'_ref)]
              rfl
          | andList ins =>
              have heq_ins : ∀ v ∈ ins,
                  (evalWireList gsI x ++ List.map (evalGate (evalWireList gsI x) x) cs').getD v false =
                    (evalWireList gsI x).getD v false := fun v hv => by
                rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by rw [hlenI]; exact hg'_ref v hv)]
              rw [evalGate, evalGate, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
              constructor <;> intro h v hv
              · rw [← heq_ins v hv]; exact h v hv
              · rw [heq_ins v hv]; exact h v hv
          | orList ins =>
              have heq_ins : ∀ v ∈ ins,
                  (evalWireList gsI x ++ List.map (evalGate (evalWireList gsI x) x) cs').getD v false =
                    (evalWireList gsI x).getD v false := fun v hv => by
                rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by rw [hlenI]; exact hg'_ref v hv)]
              rw [evalGate, evalGate, Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
              constructor <;> rintro ⟨v, hv, h1⟩ <;> refine ⟨v, hv, ?_⟩
              · rw [← heq_ins v hv]; exact h1
              · rw [heq_ins v hv]; exact h1
    have hevL := hpre_split cGates hcGates_refs
    have hlenI : (evalWireList gsI x).length = gsI.length := evalWireList_length gsI x
    have hget : evalWire gsC x (gsI.length + ℓ) =
        evalGate (evalWireList gsI x) x (cGates[ℓ]'(by simp [cGates, hℓ])) := by
      dsimp only [evalWire, gsC]
      rw [hevL, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlenI,
        Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem (by simp [cGates, hℓ])]
      rfl
    rw [hget]; dsimp only [cGates]; rw [List.getElem_map, List.getElem_range]
    have hpresP : evalWire gsI x stP.2[ℓ]! = items[ℓ].1 x := by
      have hℓ_p : ℓ < stP.2.length := by rw [lenP]; simp [posQs, hℓ]
      have hb1 : stP.2[ℓ]! < stP.1.length := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hℓ_p, Option.getD_some]
        exact bndP _ (List.getElem_mem hℓ_p)
      have hsufI : stP.1 ++ (sN ++ invD.gates.map (shiftGate stN.2 stN.1.length)) = gsI := by
        simp [gsI, ← hsN, List.append_assoc]
      rw [← hsufI, evalWire_append_left stP.1 _ x hb1]
      have h1 := evP x ℓ (by simp [posQs, hℓ])
      dsimp only [posQs] at h1; rw [List.getElem_map] at h1; exact h1
    split
    · rename_i hℓm
      simp only [evalGate, List.all_cons, List.all_nil, Bool.and_true]
      have hℓ_n : ℓ < stN.2.length := by rw [lenN]; simp [negList, List.length_take]; omega
      have hpresI := hemb.2.2.2 x ⟨ℓ, hℓ_n⟩
      have hneg_ev : (!items[ℓ].2.1 x) =
          evalWire gsI x (stN.1.length + invD.outputs ⟨ℓ, hℓ_n⟩) := by
        have h2 := evN x ℓ (by simp [negList, List.length_take]; omega)
        dsimp only [negList] at h2
        rw [List.getElem_map, List.getElem_take] at h2
        have hidx_eq : stN.2[ℓ]'hℓ_n = stN.2[ℓ]! := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hℓ_n]; rfl
        rw [hpresI, hinv_ev, hidx_eq, ← h2]
      dsimp only [evalWire] at hpresP hneg_ev
      change ((evalWireList gsI x).getD stP.2[ℓ]! false &&
        (evalWireList gsI x).getD (stN.1.length + invD.outputs ⟨ℓ, hℓ_n⟩) false) =
        (items[ℓ].1 x && !items[ℓ].2.1 x)
      rw [hpresP, ← hneg_ev]
    · rename_i hℓm
      have hneq_last : ℓ = items.length - 1 ∧ t.rightmostLeaf = true := by
        dsimp only [m] at hℓm hm_lt
        rcases hcap with hlt | ⟨heq, hrm⟩
        · simp [hlt] at hℓm; omega
        · rw [heq] at hℓm; simp at hℓm; exact ⟨by omega, hrm⟩
      obtain ⟨rfl, hrm⟩ := hneq_last
      obtain ⟨pref, last, heq_it, hlast_neg⟩ := his.2.2.1 hrm
      have hlast_eq : items[items.length - 1] = last := by
        have hidx : ∀ l : List ((Assignment n → Bool) × (Assignment n → Bool) × Nat),
            l = pref ++ [last] → (h0 : items.length - 1 < l.length) →
              l[items.length - 1]'h0 = last := by
          intro l hl h0; subst hl
          have hlen_p : pref.length = items.length - 1 := by
            have := congrArg List.length heq_it; simp at this; omega
          rw [← Option.some_inj, ← List.getElem?_eq_getElem h0,
            List.getElem?_append_right (le_of_eq hlen_p), ← hlen_p, Nat.sub_self]
          rfl
        exact hidx items heq_it (by omega)
      have hneg_false : items[items.length - 1].2.1 x = false := by rw [hlast_eq, hlast_neg]
      simp only [evalGate, List.all_cons, List.all_nil, Bool.and_true]
      have hpres_n : evalWire gsI x n = true := by
        have hlen_gsI_suf : stP.1 ++ (sN ++ invD.gates.map (shiftGate stN.2 stN.1.length)) = gsI := by
          simp [gsI, ← hsN, List.append_assoc]
        rw [← hlen_gsI_suf, evalWire_append_left stP.1 _ x hwtP, hwt_evP x]
      dsimp only [evalWire] at hpresP hpres_n ⊢
      rw [hpresP, hpres_n, hneg_false]
      rfl
  -- Now compare `subClauses.any` against weighted sum `≥ thresh`.
  let pairs := cWires.zip (items.map fun it => it.2.2)
  have hpairs_map : pairs.map (fun p => (evalWire gsC x p.1, p.2)) =
      items.map fun it => (it.1 x && !it.2.1 x, it.2.2) := by
    have htake : ∀ k, k ≤ items.length →
        ((cWires.take k).zip ((items.take k).map fun it => it.2.2)).map
          (fun p => (evalWire gsC x p.1, p.2)) =
        (items.take k).map fun it => (it.1 x && !it.2.1 x, it.2.2) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
          have hk_lt : k < items.length := by omega
          have hk_cw : k < cWires.length := by simp [cWires, hk_lt]
          have hct : cWires.take (k + 1) = cWires.take k ++ [gsI.length + k] := by
            rw [List.take_succ_eq_append_getElem hk_cw]; simp [cWires]
          have hit : items.take (k + 1) = items.take k ++ [items[k]] :=
            List.take_succ_eq_append_getElem hk_lt
          have hzip_app : ∀ (a₁ a₂ : List Nat) (b₁ b₂ : Nat), a₁.length = a₂.length →
              (a₁ ++ [b₁]).zip (a₂ ++ [b₂]) = a₁.zip a₂ ++ [(b₁, b₂)] := by
            intro a₁ a₂ b₁ b₂ hl
            induction a₁ generalizing a₂ with
            | nil => cases a₂ with | nil => rfl | cons _ _ => simp at hl
            | cons u us ihu => cases a₂ with
              | nil => simp at hl
              | cons v vs => simp only [List.cons_append, List.zip_cons_cons, ihu vs (by simp at hl; omega)]
          rw [hct, hit, List.map_append, List.map_singleton,
            hzip_app _ _ _ _ (by simp [cWires, List.length_take]),
            List.map_append, List.map_singleton, ih (by omega), hcWire_eval k hk_lt,
            List.map_append, List.map_singleton]
    have hfin := htake items.length (le_refl _)
    rw [List.take_of_length_le (by simp [cWires]), List.take_of_length_le (le_refl _)] at hfin
    exact hfin
  have hsub_sum : ∀ (s l : List (Bool × Nat)), List.Sublist s l → (∀ p ∈ s, p.1 = true) →
      (s.map Prod.snd).sum ≤ (l.map fun p => if p.1 then p.2 else 0).sum := by
    intro s l hsl
    induction hsl with
    | slnil => intro _; simp
    | cons _ _ ih => intro hs; simp only [List.map_cons, List.sum_cons]; have := ih hs; omega
    | cons_cons a _ ih =>
        intro hs
        have ha := hs a List.mem_cons_self
        have := ih fun p hp => hs p (List.mem_cons_of_mem a hp)
        simp only [List.map_cons, List.sum_cons, ha, ↓reduceIte]; omega
  have hany_eq : (subClauses.any fun ins => ins.all fun v => evalWire gsC x v) =
      decide (thresh ≤ (items.map fun it => if it.1 x && !it.2.1 x then it.2.2 else (0 : Nat)).sum) := by
    rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨ins, hins, hall⟩
      obtain ⟨sub, hsub, rfl⟩ := List.mem_map.mp hins
      simp only [List.mem_filter, List.mem_sublists, decide_eq_true_eq] at hsub
      rw [List.all_eq_true] at hall
      have hsub_t : ∀ p ∈ sub.map (fun p => (evalWire gsC x p.1, p.2)), p.1 = true := by
        intro q hq
        obtain ⟨⟨w, wt⟩, hw, rfl⟩ := List.mem_map.mp hq
        exact hall w (List.mem_map.mpr ⟨(w, wt), hw, rfl⟩)
      have hsl : List.Sublist (sub.map fun p => (evalWire gsC x p.1, p.2))
          (items.map fun it => (it.1 x && !it.2.1 x, it.2.2)) := by
        rw [← hpairs_map]; exact hsub.1.map _
      have hs := hsub_sum _ _ hsl hsub_t
      simp only [List.map_map, Function.comp_def] at hs
      have hcongr_rhs : (items.map fun it => if (it.1 x && !it.2.1 x) = true then it.2.2 else 0) =
          (items.map fun it => if it.1 x && !it.2.1 x then it.2.2 else (0 : Nat)) := by
        refine List.map_congr_left fun it _ => ?_; simp
      exact le_trans hsub.2 (hcongr_rhs ▸ hs)
    · intro hge
      let act := pairs.filter fun p => evalWire gsC x p.1
      have hact_sum : (act.map Prod.snd).sum =
          (items.map fun it => if it.1 x && !it.2.1 x then it.2.2 else (0 : Nat)).sum := by
        have hmap_f : act.map Prod.snd =
            ((pairs.map fun p => (evalWire gsC x p.1, p.2)).filter Prod.fst).map Prod.snd := by
          dsimp only [act]; clear * -
          induction pairs with
          | nil => simp
          | cons a as ih => simp only [List.filter_cons, List.map_cons]; cases evalWire gsC x a.1 <;> simp [ih]
        rw [hmap_f, hpairs_map]
        clear hge hmap_f act pairs hpairs_map hsub_sum hcWire_eval
        induction items with
        | nil => simp
        | cons it rest ih =>
            simp only [List.map_cons, List.filter_cons, List.sum_cons]
            cases hb : it.1 x && !it.2.1 x <;> simp [ih]
      refine ⟨act.map Prod.fst, List.mem_map.mpr ⟨act, List.mem_filter.mpr
        ⟨List.mem_sublists.mpr List.filter_sublist, decide_eq_true (hact_sum ▸ hge)⟩, rfl⟩, ?_⟩
      rw [List.all_eq_true]; intro v hv; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      exact (List.mem_filter.mp hp).2
  rw [hany_eq]; have hprob := his.2.2.2 x
  simp only [Nat.sub_zero, Bool.true_and, Bool.not_false, ↓reduceIte, one_mul] at hprob
  set sumNat := (items.map fun it => if it.1 x && !it.2.1 x then it.2.2 else (0 : Nat)).sum
  have hprob_nat : (sumNat : Rat) = t.probOne x * (2 ^ h : Rat) := by
    have hfold_eq : ∀ (l : List ((Assignment n → Bool) × (Assignment n → Bool) × Nat)) (accN : Nat),
        ((accN + (l.map fun it => if it.1 x && !it.2.1 x then it.2.2 else (0 : Nat)).sum : Nat) : Rat) =
        l.foldl (fun acc it => acc + if it.1 x && !it.2.1 x then (it.2.2 : Rat) else 0) (accN : Rat) := by
      intro l; induction l with
      | nil => intro accN; simp
      | cons a as ih =>
          intro accN; simp only [List.map_cons, List.sum_cons, List.foldl_cons]
          have hstep := ih (accN + if a.1 x && !a.2.1 x then a.2.2 else 0)
          push_cast at hstep ⊢; rw [add_assoc] at hstep
          cases hax : a.1 x && !a.2.1 x <;>
            simp only [hax, Bool.false_eq_true, ↓reduceIte, add_zero] at hstep ⊢ <;> exact hstep
    have hz := hfold_eq items 0; rw [Nat.zero_add] at hz; exact hz.trans hprob
  have h2pow : (2 ^ h : Rat) = 2 * (2 ^ (h - 1) : Rat) := by
    have hh1 : h = (h - 1) + 1 := by omega
    conv_lhs => rw [hh1, pow_succ']
  have hthresh_eq : (thresh : Rat) = (2 ^ (h - 1) : Rat) := by
    dsimp only [thresh]; rw [Nat.cast_pow, Nat.cast_ofNat]
  exact rmdt_decide_prob_ge sumNat thresh (t.probOne x) (g x)
    (by rw [hprob_nat, h2pow]) hthresh_eq (htc x)

private def flipMDTLeaves {n : Nat} : MDT n → MDT n
  | .leaf b => .leaf (!b)
  | .branch q lo hi => .branch q (flipMDTLeaves lo) (flipMDTLeaves hi)

private theorem flipMDTLeaves_spec {n : Nat} :
    ∀ t : MDT n,
      (flipMDTLeaves t).height = t.height ∧
      (∀ P, t.AllQueries P → (flipMDTLeaves t).AllQueries P) ∧
      ∀ x, (flipMDTLeaves t).eval x = !(t.eval x)
  | .leaf b => ⟨rfl, fun _ _ => trivial, fun _ => rfl⟩
  | .branch q lo hi => by
      have ilo := flipMDTLeaves_spec lo
      have ihi := flipMDTLeaves_spec hi
      refine ⟨by simp [flipMDTLeaves, MDT.height, ilo.1, ihi.1],
        fun P ⟨hq, hl, hr⟩ => ⟨hq, ilo.2.1 P hl, ihi.2.1 P hr⟩, fun x => ?_⟩
      simp only [flipMDTLeaves, MDT.eval, ilo.2.2 x, ihi.2.2 x]
      cases q x <;> rfl

/-- **`Theorem 7.1` (Guarded `[AJS23-E1]` Derandomization `DT_m(f) ≤ DT_m^r(f)`):**
Any height-`h` randomized monotone decision tree computing `f` yields a deterministic monotone
decision tree of height `≤ h` (guarding `h = 0` leaf vs `1 ≤ h` leaf-flip + Fischer `[11]` +
`Theorem 4.3`). -/
theorem ajs23_thm7_1 {n : Nat} (f : Assignment n → Bool) (t : RMDT n)
    (h : Nat) (ht_h : t.height ≤ h) (htm : t.IsMonotone) (htc : t.Computes f) :
    ∃ d : MDT n, d.IsMonotone ∧ d.height ≤ h ∧ ∀ x, d.eval x = f x := by
  by_cases hh0 : h = 0
  · subst hh0; have ht0 : t.height = 0 := by omega
    cases t with
    | leaf b =>
        refine ⟨.leaf b, trivial, by simp [MDT.height], fun x => ?_⟩
        have hc := htc x; cases hfx : f x <;> cases b <;> simp [hfx, RMDT.probOne] at hc ⊢ <;> first | rfl | linarith
    | rand _ _ | branch _ _ _ => simp [RMDT.height] at ht0
  · have hh : 1 ≤ h := by omega
    have hpow_le : t.oneLeafCount + t.zeroLeafCount ≤ 2 * 2 ^ (h - 1) := by
      have hsum := t.one_add_zero_leafCount
      have h2 := le_trans t.leafCount_le_pow_height (Nat.pow_le_pow_right (by omega) ht_h)
      have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := by
        conv_lhs => rw [show h = (h - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      omega
    by_cases hcap : t.oneLeafCount < 2 ^ (h - 1) ∨ (t.oneLeafCount = 2 ^ (h - 1) ∧ t.rightmostLeaf = true)
    · obtain ⟨C, hCwf, hCneg, hCev⟩ := rmdt_to_circuit_core f t h hh ht_h htm htc hcap
      obtain ⟨d, hd_m, hd_h, hd_ev⟩ := ajs23_thm4_3 C hCwf
      exact ⟨d, hd_m, by omega, fun x => (hd_ev x).trans (hCev x)⟩
    · have hfl := t.flipLeaves_spec
      have htc_flip : t.flipLeaves.Computes (fun x => !f x) := fun x => by
        have hc := htc x; rw [hfl.2.2.2.2.2.2 x]; cases hfx : f x <;> simp [hfx] at hc ⊢ <;> linarith
      have hcap_flip : t.flipLeaves.oneLeafCount < 2 ^ (h - 1) ∨
          (t.flipLeaves.oneLeafCount = 2 ^ (h - 1) ∧ t.flipLeaves.rightmostLeaf = true) := by
        rw [hfl.2.2.1, hfl.2.2.2.2.1]
        rcases Nat.lt_or_ge t.oneLeafCount (2 ^ (h - 1)) with h1 | h1
        · exact absurd (Or.inl h1) hcap
        · rcases Nat.eq_or_lt_of_le h1 with h1eq | h1gt
          · have hrm : t.rightmostLeaf = false := by
              by_contra hrt; exact hcap (Or.inr ⟨h1eq.symm, Bool.eq_true_of_not_eq_false hrt⟩)
            rcases Nat.lt_or_ge t.zeroLeafCount (2 ^ (h - 1)) with hz | hz
            · exact Or.inl hz
            · exact Or.inr ⟨by omega, by simp [hrm]⟩
          · exact Or.inl (by omega)
      obtain ⟨C, hCwf, hCneg, hCev⟩ :=
        rmdt_to_circuit_core (fun x => !f x) t.flipLeaves h hh
          (by rw [hfl.1]; exact ht_h) (hfl.2.2.2.2.2.1 IsMonotoneFn htm) htc_flip hcap_flip
      obtain ⟨d, hd_m, hd_h, hd_ev⟩ := ajs23_thm4_3 C hCwf
      have hd_flip := flipMDTLeaves_spec d
      refine ⟨flipMDTLeaves d, hd_flip.2.1 IsMonotoneFn hd_m, by rw [hd_flip.1]; omega, fun x => ?_⟩
      rw [hd_flip.2.2 x, hd_ev x, hCev x]
      simp

-- Uniformly dispatches over `2 ^ k` monotone queries using `k` random coin flips.
private def randDispatch {n : Nat} : Nat → List (Assignment n → Bool) → RMDT n → RMDT n → RMDT n
  | 0, qs, lo, hi =>
      match qs with
      | q :: _ => .branch q lo hi
      | [] => lo
  | k + 1, qs, lo, hi =>
      let half := qs.length / 2
      .rand (randDispatch k (qs.take half) lo hi) (randDispatch k (qs.drop half) lo hi)

private theorem randDispatch_spec {n : Nat} :
    ∀ (k : Nat) (qs : List (Assignment n → Bool)) (lo hi : RMDT n),
      qs.length = 2 ^ k →
      (∀ q ∈ qs, IsMonotoneFn q) → lo.IsMonotone → hi.IsMonotone →
      (randDispatch k qs lo hi).IsMonotone ∧
      (randDispatch k qs lo hi).height ≤ 1 + k + max lo.height hi.height ∧
      ∀ x : Assignment n,
        (randDispatch k qs lo hi).probOne x * (2 ^ k : Rat) =
          (qs.countP (fun q => !q x) : Nat) * lo.probOne x +
            (qs.countP (fun q => q x) : Nat) * hi.probOne x
  | 0, qs, lo, hi, hlen, hmq, hmlo, hmhi => by
      match qs with
      | [] => simp at hlen
      | [q] =>
          refine ⟨⟨hmq q List.mem_cons_self, hmlo, hmhi⟩, by simp [randDispatch, RMDT.height], fun x => ?_⟩
          simp only [randDispatch, RMDT.probOne, pow_zero, mul_one, List.countP_cons, List.countP_nil]
          cases q x <;> simp
      | _ :: _ :: _ => simp at hlen
  | k + 1, qs, lo, hi, hlen, hmq, hmlo, hmhi => by
      dsimp only [randDispatch]
      set half := qs.length / 2
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by simp [Nat.pow_succ, Nat.mul_comm]
      have hlenL : (qs.take half).length = 2 ^ k := by rw [List.length_take]; omega
      have hlenR : (qs.drop half).length = 2 ^ k := by rw [List.length_drop]; omega
      have ihL := randDispatch_spec k (qs.take half) lo hi hlenL
        (fun q hq => hmq q (List.mem_of_mem_take hq)) hmlo hmhi
      have ihR := randDispatch_spec k (qs.drop half) lo hi hlenR
        (fun q hq => hmq q (List.mem_of_mem_drop hq)) hmlo hmhi
      refine ⟨⟨ihL.1, ihR.1⟩, ?_, fun x => ?_⟩
      · simp only [RMDT.height]
        have := max_le ihL.2.1 ihR.2.1
        omega
      · have hsplit : qs.take half ++ qs.drop half = qs := List.take_append_drop half qs
        have hc_not : qs.countP (fun q => !q x) =
            (qs.take half).countP (fun q => !q x) + (qs.drop half).countP (fun q => !q x) := by
          conv_lhs => rw [← hsplit, List.countP_append]
        have hc_pos : qs.countP (fun q => q x) =
            (qs.take half).countP (fun q => q x) + (qs.drop half).countP (fun q => q x) := by
          conv_lhs => rw [← hsplit, List.countP_append]
        simp only [RMDT.probOne, pow_succ']
        have heq1 : ((randDispatch k (qs.take half) lo hi).probOne x +
            (randDispatch k (qs.drop half) lo hi).probOne x) / 2 * (2 * (2 ^ k : Rat)) =
            (randDispatch k (qs.take half) lo hi).probOne x * (2 ^ k : Rat) +
            (randDispatch k (qs.drop half) lo hi).probOne x * (2 ^ k : Rat) := by ring
        rw [heq1, ihL.2.2 x, ihR.2.2 x, hc_not, hc_pos]
        push_cast
        ring

/-- Simulates a uniform query-set `WRMDT` of width `2 ^ k` by a standard `RMDT` (`Theorem 7.2`). -/
def wrmdtToRMDT {n : Nat} (k : Nat) : WRMDT n → RMDT n
  | .leaf v => .leaf v
  | .node qs lo hi => randDispatch k qs (wrmdtToRMDT k lo) (wrmdtToRMDT k hi)

/-- **`Theorem 7.2`:** Any `WRMDT` of height `h` and uniform query-set width `2 ^ k` can be
simulated by a standard `RMDT` of height at most `(1 + k) * h`. -/
theorem ajs23_thm7_2 {n : Nat} (k : Nat) :
    ∀ t : WRMDT n,
      t.UniformWidth (2 ^ k) → t.IsMonotone →
      (wrmdtToRMDT k t).IsMonotone ∧
      (wrmdtToRMDT k t).height ≤ (1 + k) * t.height ∧
      ∀ x : Assignment n, (wrmdtToRMDT k t).probOne x = t.probOne x
  | .leaf v, _, _ => ⟨trivial, Nat.zero_le _, fun _ => by cases v <;> rfl⟩
  | .node qs lo hi, ⟨hlen, huL, huR⟩, ⟨hmq, hmL, hmR⟩ => by
      obtain ⟨mL, hL, eL⟩ := ajs23_thm7_2 k lo huL hmL
      obtain ⟨mR, hR, eR⟩ := ajs23_thm7_2 k hi huR hmR
      have hrd := randDispatch_spec k qs (wrmdtToRMDT k lo) (wrmdtToRMDT k hi) hlen hmq mL mR
      refine ⟨hrd.1, ?_, fun x => ?_⟩
      · simp only [wrmdtToRMDT, WRMDT.height]
        have h1 : (wrmdtToRMDT k lo).height ≤ (1 + k) * max lo.height hi.height :=
          le_trans hL (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))
        have h2 : (wrmdtToRMDT k hi).height ≤ (1 + k) * max lo.height hi.height :=
          le_trans hR (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))
        have hmax := max_le h1 h2; have hb := hrd.2.1; nlinarith
      · have hev := hrd.2.2 x
        have hpow_ne : (2 ^ k : Rat) ≠ 0 := pow_ne_zero k (by norm_num)
        have hpow0 : (2 ^ k : Nat) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by omega))
        simp only [eL x, eR x] at hev
        simp only [wrmdtToRMDT, WRMDT.probOne, hlen, hpow0, ↓reduceIte]
        push_cast at hev ⊢
        exact eq_div_of_mul_eq hpow_ne hev

end RandomizedCollapse

end PNP.AJS23QueryHierarchyTheorem
