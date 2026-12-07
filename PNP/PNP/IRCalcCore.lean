import PNP.LongDistanceQResCore
import PNP.OracleCircuit

/-!
# Instantiation-Resolution Calculi (`IR-calc`, `IR(M)-calc`) & Constructive Circuit Extraction

This module builds the instantiation-resolution family and polynomial-size Boolean circuit
strategy extraction on top of `PNP.LongDistanceQResCore`:

1. **`CBState` & `ldQRes_extracts_poly_circuit_strategy`:** A constructive, oracle-free Boolean
   gate-list builder compiling `extractLDQResStrategy` on prefix
   `embedExistentialPrefix n ++ (.univ, zVar) :: rest` into a well-formed `OracleCircuit.Circuit`
   with `O((n + 1) * (Φ.qprefix.length + 1) * π.size)` gates.
2. **`IRCalcProof` (`IR-calc`):** Beyersdorff–Chew–Janota instantiation-resolution over existential
   literals annotated with finite partial universal assignments, with constructive `p`-simulations
   `∀Exp+Res ≤_p IR-calc` (`irCalc_p_simulates_forallExpRes`) and `Q-Res ≤_p IR-calc`
   (`irCalc_p_simulates_qRes`).
3. **`IRMCalcProof` (`IR(M)-calc`), Soundness & Strategy Extraction:** Merged-annotation
   instantiation-resolution (`LDPol` annotations), with `p`-simulations `IR-calc ≤_p IR(M)-calc`
   (`irmCalc_p_simulates_irCalc`) and `LD-Q-Res ≤_p IR(M)-calc` (`irmCalc_p_simulates_ldQRes`),
   constructive round-by-round winning strategy extraction, unconditional soundness, and
   polynomial-size Boolean circuit extraction for both `IR(M)-calc` and `IR-calc`.
-/

namespace PNP.IRCalcCore

open PNP.QBFProofComplexityCore
open PNP.LongDistanceQResCore
open PNP.OracleCircuit
open PNP.DAGResolutionWidthSize

/-! ## Section 1: Pure-Boolean `CBState` Circuit Builder & `LD-Q-Res` Circuit Extraction -/

/-- Check whether every gate in `gs` uses only pure-Boolean primitives (`falsum`, `verum`, `input`,
`neg`, `conj` — zero oracle gates) and valid topological wire indices starting at offset
`offset`. -/
def pureGatesValid (varCount offset : Nat) : List Gate → Bool
  | [] => true
  | g :: gs =>
      let ok :=
        match g with
        | .falsum => true
        | .verum => true
        | .input k => decide (k < varCount)
        | .neg a => decide (a < offset)
        | .conj a b => decide (a < offset) && decide (b < offset)
        | .oracle _ => false
      ok && pureGatesValid varCount (offset + 1) gs

/-- Pure-Boolean gate-list accumulator with fixed input arity `varCount`. -/
structure CBState where
  -- Number of input bits (`0 .. varCount - 1`).
  varCount : Nat
  -- Accumulated topological gate list.
  gates : List Gate
  deriving DecidableEq, Repr

/-- Every gate in `st.gates` is pure-Boolean and topologically well-formed. -/
def CBState.Valid (st : CBState) : Prop :=
  pureGatesValid st.varCount 0 st.gates = true

/-- Evaluate wire `w` of `st` on Boolean assignment `x` relative to oracle `A`. -/
def CBState.evalAt (st : CBState) (A : Word → Bool) (x : Word) (w : Nat) : Bool :=
  lookup (evalGates A x st.gates []) w

/-- Initial `CBState` pre-populated with input gates `0 .. n - 1` (`st.gates[i] = .input i`). -/
def CBState.initInputs (n : Nat) : CBState where
  varCount := n
  gates := (List.range n).map Gate.input

/-- Append one gate to `st` and return the updated state together with the new wire index. -/
def CBState.addGate (st : CBState) (g : Gate) : CBState × Nat :=
  (⟨st.varCount, st.gates ++ [g]⟩, st.gates.length)

/-- Construct a constant Boolean gate (`true` or `false`). -/
def CBState.mkConst (st : CBState) (b : Bool) : CBState × Nat :=
  st.addGate (if b then .verum else .falsum)

/-- Construct a negation gate `!w`. -/
def CBState.mkNot (st : CBState) (w : Nat) : CBState × Nat :=
  st.addGate (.neg w)

/-- Construct a conjunction gate `w₁ && w₂`. -/
def CBState.mkAnd (st : CBState) (w₁ w₂ : Nat) : CBState × Nat :=
  st.addGate (.conj w₁ w₂)

/-- Construct a disjunction gate `w₁ || w₂ = !(!w₁ && !w₂)` (`4` gates). -/
def CBState.mkOr (st : CBState) (w₁ w₂ : Nat) : CBState × Nat :=
  let (s1, n1) := st.mkNot w₁
  let (s2, n2) := s1.mkNot w₂
  let (s3, n12) := s2.mkAnd n1 n2
  s3.mkNot n12

/-- Construct a multiplexer gate `if cond then wt else wf` (`6` gates). -/
def CBState.mkIte (st : CBState) (cond wt wf : Nat) : CBState × Nat :=
  let (s1, ct) := st.mkAnd cond wt
  let (s2, nc) := s1.mkNot cond
  let (s3, ncf) := s2.mkAnd nc wf
  s3.mkOr ct ncf

/-- Construct a conjunction over a list of wire indices (`0` elements gives `true`). -/
def CBState.mkAll (st : CBState) : List Nat → CBState × Nat
  | [] => st.mkConst true
  | w :: ws =>
      let (s1, r1) := st.mkAll ws
      s1.mkAnd w r1

/-- Construct a disjunction over a list of wire indices (`0` elements gives `false`). -/
def CBState.mkAny (st : CBState) : List Nat → CBState × Nat
  | [] => st.mkConst false
  | w :: ws =>
      let (s1, r1) := st.mkAny ws
      s1.mkOr w r1

private theorem evalGates_length (A : Word → Bool) (x : Word) (gs : List Gate) (acc : List Bool) :
    (evalGates A x gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [evalGates]
  | cons g gs ih =>
      rw [evalGates, ih]
      simp [List.length_append, List.length_cons]
      omega

private theorem lookup_evalGates_lt (A : Word → Bool) (x : Word) (gs : List Gate) (acc : List Bool)
    {w : Nat} (hw : w < acc.length) :
    lookup (evalGates A x gs acc) w = lookup acc w := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      have hw' : w < (acc ++ [g.eval A x acc]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      rw [evalGates, ih _ hw']
      simp only [lookup, List.getElem?_append_left hw]

private theorem lookup_append_right_self (xs : List Bool) (b : Bool) :
    lookup (xs ++ [b]) xs.length = b := by
  simp [lookup]

private theorem pureGatesValid_append {n off : Nat} {g₁ g₂ : List Gate} :
    pureGatesValid n off (g₁ ++ g₂) =
      (pureGatesValid n off g₁ && pureGatesValid n (off + g₁.length) g₂) := by
  induction g₁ generalizing off with
  | nil => simp [pureGatesValid]
  | cons g gs ih =>
      simp only [List.cons_append, pureGatesValid, ih, Bool.and_assoc, List.length_cons]
      rw [show off + (gs.length + 1) = off + 1 + gs.length by omega]

/-- Convert `pureGatesValid` to `Gate.valid` at every topological index. -/
theorem pureGatesValid_to_circuit_valid {n off : Nat} {gs : List Gate}
    (hv : pureGatesValid n off gs = true) (i : Fin gs.length) :
    (gs[i.val]).valid n (off + i.val) = true := by
  induction gs generalizing off with
  | nil => exact Fin.elim0 i
  | cons g gs ih =>
      simp only [pureGatesValid, Bool.and_eq_true] at hv
      rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero =>
          simp only [Nat.add_zero]
          cases g <;> simp_all [Gate.valid]
      | succ iv' =>
          have h1 := ih hv.2 ⟨iv', Nat.lt_of_succ_lt_succ hiv⟩
          simpa only [List.getElem_cons_succ, show off + 1 + iv' = off + (iv' + 1) by omega]
            using h1

/-- Initial `n`-input `CBState` is valid and evaluates wire `i < n` to `lookup x i`. -/
theorem cbState_initInputs_valid (n : Nat) :
    (CBState.initInputs n).Valid ∧
    (CBState.initInputs n).varCount = n ∧
    (CBState.initInputs n).gates.length = n ∧
    ∀ (A : Word → Bool) (x : Word) (i : Nat), i < n →
      (CBState.initInputs n).evalAt A x i = lookup x i := by
  have hvalid : pureGatesValid n 0 ((List.range n).map Gate.input) = true := by
    suffices h : ∀ (k : Nat), k ≤ n →
        pureGatesValid n 0 ((List.range k).map Gate.input) = true from h n (Nat.le_refl _)
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, pureGatesValid_append]
        have hlen : ((List.range k).map Gate.input).length = k := by simp
        rw [Nat.zero_add, hlen]
        simp only [pureGatesValid, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨ih (Nat.le_of_succ_le hk), hk⟩
  refine ⟨hvalid, rfl, by simp [CBState.initInputs], fun A x i hi => ?_⟩
  simp only [CBState.evalAt, CBState.initInputs, evalGates_inputs]
  simp only [lookup, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]

private theorem cbState_addGate_spec (st : CBState) (g : Gate)
    (hv : st.Valid) (hg : pureGatesValid st.varCount st.gates.length [g] = true) :
    let (s', r) := st.addGate g
    s'.varCount = st.varCount ∧
    s'.gates.length = st.gates.length + 1 ∧
    s'.Valid ∧
    r = st.gates.length ∧
    r < s'.gates.length ∧
    (∀ A x w, w < st.gates.length → s'.evalAt A x w = st.evalAt A x w) ∧
    (∀ A x, s'.evalAt A x r = g.eval A x (evalGates A x st.gates [])) := by
  refine ⟨rfl, by simp, ?_, rfl, by simp, ?_, ?_⟩
  · dsimp only [CBState.Valid, CBState.addGate]
    rw [pureGatesValid_append, hv, Bool.true_and, Nat.zero_add]
    exact hg
  · intro A x w hw
    dsimp only [CBState.evalAt, CBState.addGate]
    rw [evalGates_append]
    exact lookup_evalGates_lt A x [g] _ (by rw [evalGates_length]; simp; exact hw)
  · intro A x
    dsimp only [CBState.evalAt, CBState.addGate]
    rw [evalGates_append, evalGates, evalGates]
    have hlen : (evalGates A x st.gates []).length = st.gates.length := by
      rw [evalGates_length]; simp
    simpa only [← hlen] using lookup_append_right_self (evalGates A x st.gates [])
      (g.eval A x (evalGates A x st.gates []))

private structure CBExt (s₁ s₂ : CBState) : Prop where
  vc : s₂.varCount = s₁.varCount
  le : s₁.gates.length ≤ s₂.gates.length
  valid : s₂.Valid
  pres : ∀ A x w, w < s₁.gates.length → s₂.evalAt A x w = s₁.evalAt A x w

private theorem CBExt.refl (a : CBState) (hv : a.Valid) : CBExt a a :=
  ⟨rfl, Nat.le_refl _, hv, fun _ _ _ _ => rfl⟩

private theorem CBExt.trans {a b c : CBState} (h1 : CBExt a b) (h2 : CBExt b c) : CBExt a c :=
  ⟨h2.vc.trans h1.vc, Nat.le_trans h1.le h2.le, h2.valid,
    fun A x w hw => (h2.pres A x w (Nat.lt_of_lt_of_le hw h1.le)).trans (h1.pres A x w hw)⟩

private theorem CBExt.lt {a b : CBState} (e : CBExt a b) {w : Nat} (h : w < a.gates.length) :
    w < b.gates.length :=
  Nat.lt_of_lt_of_le h e.le

local infixr:65 " ▸c " => CBExt.trans
local macro "cbext" sp:ident : term =>
  `((⟨$sp.1, $sp.2.1, $sp.2.2.2.1, $sp.2.2.2.2.2.1⟩ : CBExt _ _))
local macro "cbext_m" sp:ident : term =>
  `((⟨$sp.1, $sp.2.1, $sp.2.2.2.1, $sp.2.2.2.2.2.2.1⟩ : CBExt _ _))

/-- Constant gate specification for `CBState.mkConst`. -/
theorem cbState_mkConst_spec (st : CBState) (b : Bool) (hv : st.Valid) :
    let (s', r) := st.mkConst b
    s'.varCount = st.varCount ∧
    st.gates.length ≤ s'.gates.length ∧
    s'.gates.length ≤ st.gates.length + 1 ∧
    s'.Valid ∧
    r < s'.gates.length ∧
    (∀ A x w, w < st.gates.length → s'.evalAt A x w = st.evalAt A x w) ∧
    (∀ A x, s'.evalAt A x r = b) := by
  have hg : pureGatesValid st.varCount st.gates.length [if b then Gate.verum else Gate.falsum] = true := by
    cases b <;> rfl
  obtain ⟨hvc, hlen, hval, _, hr, hmono, hev⟩ := cbState_addGate_spec st _ hv hg
  refine ⟨hvc, by omega, by omega, hval, hr, hmono, fun A x => ?_⟩
  rw [hev A x]; cases b <;> rfl

private theorem cbState_mkNot_spec (st : CBState) (a : Nat) (hv : st.Valid)
    (ha : a < st.gates.length) :
    let (s', r) := st.mkNot a
    s'.varCount = st.varCount ∧
    st.gates.length ≤ s'.gates.length ∧
    s'.gates.length ≤ st.gates.length + 1 ∧
    s'.Valid ∧
    r < s'.gates.length ∧
    (∀ A x w, w < st.gates.length → s'.evalAt A x w = st.evalAt A x w) ∧
    (∀ A x, s'.evalAt A x r = !st.evalAt A x a) := by
  have hg : pureGatesValid st.varCount st.gates.length [.neg a] = true := by
    simp [pureGatesValid, ha]
  obtain ⟨hvc, hlen, hval, _, hr, hmono, hev⟩ := cbState_addGate_spec st (.neg a) hv hg
  exact ⟨hvc, by omega, by omega, hval, hr, hmono, fun A x => hev A x⟩

private theorem cbState_mkAnd_spec (st : CBState) (a b : Nat) (hv : st.Valid)
    (ha : a < st.gates.length) (hb : b < st.gates.length) :
    let (s', r) := st.mkAnd a b
    s'.varCount = st.varCount ∧
    st.gates.length ≤ s'.gates.length ∧
    s'.gates.length ≤ st.gates.length + 1 ∧
    s'.Valid ∧
    r < s'.gates.length ∧
    (∀ A x w, w < st.gates.length → s'.evalAt A x w = st.evalAt A x w) ∧
    (∀ A x, s'.evalAt A x r = (st.evalAt A x a && st.evalAt A x b)) := by
  have hg : pureGatesValid st.varCount st.gates.length [.conj a b] = true := by
    simp [pureGatesValid, ha, hb]
  obtain ⟨hvc, hlen, hval, _, hr, hmono, hev⟩ := cbState_addGate_spec st (.conj a b) hv hg
  exact ⟨hvc, by omega, by omega, hval, hr, hmono, fun A x => hev A x⟩

private theorem cbState_mkOr_spec (st : CBState) (a b : Nat) (hv : st.Valid)
    (ha : a < st.gates.length) (hb : b < st.gates.length) :
    let (s', r) := st.mkOr a b
    s'.varCount = st.varCount ∧
    st.gates.length ≤ s'.gates.length ∧
    s'.gates.length ≤ st.gates.length + 4 ∧
    s'.Valid ∧
    r < s'.gates.length ∧
    (∀ A x w, w < st.gates.length → s'.evalAt A x w = st.evalAt A x w) ∧
    (∀ A x, s'.evalAt A x r = (st.evalAt A x a || st.evalAt A x b)) := by
  dsimp only [CBState.mkOr]
  rcases h1 : st.mkNot a with ⟨s1, r1⟩
  have sp1 := cbState_mkNot_spec st a hv ha; rw [h1] at sp1; dsimp only at sp1
  have e1 := cbext sp1
  rcases h2 : s1.mkNot b with ⟨s2, r2⟩
  have sp2 := cbState_mkNot_spec s1 b e1.valid (e1.lt hb); rw [h2] at sp2; dsimp only at sp2
  have e2 := cbext sp2
  rcases h3 : s2.mkAnd r1 r2 with ⟨s3, r3⟩
  have sp3 := cbState_mkAnd_spec s2 r1 r2 e2.valid (e2.lt sp1.2.2.2.2.1) sp2.2.2.2.2.1
  rw [h3] at sp3; dsimp only at sp3
  have e3 := cbext sp3
  rcases h4 : s3.mkNot r3 with ⟨s4, r4⟩
  have sp4 := cbState_mkNot_spec s3 r3 e3.valid sp3.2.2.2.2.1; rw [h4] at sp4; dsimp only at sp4
  have e04 := e1 ▸c e2 ▸c e3 ▸c cbext sp4
  dsimp only
  refine ⟨e04.vc, e04.le, by omega, e04.valid, sp4.2.2.2.2.1, e04.pres, fun A x => ?_⟩
  rw [sp4.2.2.2.2.2.2 A x, sp3.2.2.2.2.2.2 A x, e2.pres A x r1 sp1.2.2.2.2.1,
    sp1.2.2.2.2.2.2 A x, sp2.2.2.2.2.2.2 A x, e1.pres A x b hb]
  cases st.evalAt A x a <;> cases st.evalAt A x b <;> rfl

private theorem cbState_mkIte_spec (st : CBState) (c t f : Nat) (hv : st.Valid)
    (hc : c < st.gates.length) (ht : t < st.gates.length) (hf : f < st.gates.length) :
    let (s', r) := st.mkIte c t f
    s'.varCount = st.varCount ∧
    st.gates.length ≤ s'.gates.length ∧
    s'.gates.length ≤ st.gates.length + 7 ∧
    s'.Valid ∧
    r < s'.gates.length ∧
    (∀ A x w, w < st.gates.length → s'.evalAt A x w = st.evalAt A x w) ∧
    (∀ A x, s'.evalAt A x r = if st.evalAt A x c then st.evalAt A x t else st.evalAt A x f) := by
  dsimp only [CBState.mkIte]
  rcases h1 : st.mkAnd c t with ⟨s1, r1⟩
  have sp1 := cbState_mkAnd_spec st c t hv hc ht; rw [h1] at sp1; dsimp only at sp1
  have e1 := cbext sp1
  rcases h2 : s1.mkNot c with ⟨s2, r2⟩
  have sp2 := cbState_mkNot_spec s1 c e1.valid (e1.lt hc); rw [h2] at sp2; dsimp only at sp2
  have e2 := cbext sp2
  rcases h3 : s2.mkAnd r2 f with ⟨s3, r3⟩
  have sp3 := cbState_mkAnd_spec s2 r2 f e2.valid sp2.2.2.2.2.1 (e2.lt (e1.lt hf))
  rw [h3] at sp3; dsimp only at sp3
  have e3 := cbext sp3; have e13 := e2 ▸c e3
  rcases h4 : s3.mkOr r1 r3 with ⟨s4, r4⟩
  have sp4 := cbState_mkOr_spec s3 r1 r3 e3.valid (e13.lt sp1.2.2.2.2.1) sp3.2.2.2.2.1
  rw [h4] at sp4; dsimp only at sp4
  have e04 := e1 ▸c e13 ▸c cbext sp4
  dsimp only
  refine ⟨e04.vc, e04.le, by omega, e04.valid, sp4.2.2.2.2.1, e04.pres, fun A x => ?_⟩
  rw [sp4.2.2.2.2.2.2 A x, e13.pres A x r1 sp1.2.2.2.2.1, sp1.2.2.2.2.2.2 A x,
    sp3.2.2.2.2.2.2 A x, sp2.2.2.2.2.2.2 A x, e1.pres A x c hc, (e1 ▸c e2).pres A x f hf]
  cases st.evalAt A x c <;> cases st.evalAt A x t <;> cases st.evalAt A x f <;> rfl

private theorem cbState_mkAll_spec (st : CBState) (ws : List Nat) (hv : st.Valid)
    (hws : ∀ w ∈ ws, w < st.gates.length) :
    let (s', r) := st.mkAll ws
    s'.varCount = st.varCount ∧
    st.gates.length ≤ s'.gates.length ∧
    s'.gates.length ≤ st.gates.length + (ws.length + 1) ∧
    s'.Valid ∧
    r < s'.gates.length ∧
    (∀ A x w, w < st.gates.length → s'.evalAt A x w = st.evalAt A x w) ∧
    (∀ A x, s'.evalAt A x r = ws.all (fun w => st.evalAt A x w)) := by
  induction ws generalizing st with
  | nil =>
      dsimp only [CBState.mkAll]
      obtain ⟨hvc, hge, hle, hval, hr, hmono, hev⟩ := cbState_mkConst_spec st true hv
      exact ⟨hvc, hge, Nat.le_trans hle (by simp), hval, hr, hmono, hev⟩
  | cons w ws ih =>
      have hw0 : w < st.gates.length := hws w List.mem_cons_self
      dsimp only [CBState.mkAll]
      rcases h1 : st.mkAll ws with ⟨s1, r1⟩
      have sp1 := ih st hv (fun u hu => hws u (List.mem_cons_of_mem _ hu))
      rw [h1] at sp1; dsimp only at sp1
      rcases h2 : s1.mkAnd w r1 with ⟨s2, r2⟩
      have sp2 := cbState_mkAnd_spec s1 w r1 sp1.2.2.2.1 (by omega) sp1.2.2.2.2.1
      rw [h2] at sp2; dsimp only at sp2
      dsimp only
      refine ⟨sp2.1.trans sp1.1, by omega, by simp only [List.length_cons]; omega, sp2.2.2.2.1,
        sp2.2.2.2.2.1, fun A x u hu => ?_, fun A x => ?_⟩
      · rw [sp2.2.2.2.2.2.1 A x u (by omega), sp1.2.2.2.2.2.1 A x u hu]
      · rw [sp2.2.2.2.2.2.2 A x, sp1.2.2.2.2.2.1 A x w hw0, sp1.2.2.2.2.2.2 A x]
        rfl

private theorem cbState_mkAny_spec (st : CBState) (ws : List Nat) (hv : st.Valid)
    (hws : ∀ w ∈ ws, w < st.gates.length) :
    let (s', r) := st.mkAny ws
    s'.varCount = st.varCount ∧
    st.gates.length ≤ s'.gates.length ∧
    s'.gates.length ≤ st.gates.length + 4 * (ws.length + 1) ∧
    s'.Valid ∧
    r < s'.gates.length ∧
    (∀ A x w, w < st.gates.length → s'.evalAt A x w = st.evalAt A x w) ∧
    (∀ A x, s'.evalAt A x r = ws.any (fun w => st.evalAt A x w)) := by
  induction ws generalizing st with
  | nil =>
      dsimp only [CBState.mkAny]
      obtain ⟨hvc, hge, hle, hval, hr, hmono, hev⟩ := cbState_mkConst_spec st false hv
      exact ⟨hvc, hge, Nat.le_trans hle (by simp), hval, hr, hmono, hev⟩
  | cons w ws ih =>
      have hw0 : w < st.gates.length := hws w List.mem_cons_self
      dsimp only [CBState.mkAny]
      rcases h1 : st.mkAny ws with ⟨s1, r1⟩
      have sp1 := ih st hv (fun u hu => hws u (List.mem_cons_of_mem _ hu))
      rw [h1] at sp1; dsimp only at sp1
      rcases h2 : s1.mkOr w r1 with ⟨s2, r2⟩
      have sp2 := cbState_mkOr_spec s1 w r1 sp1.2.2.2.1 (by omega) sp1.2.2.2.2.1
      rw [h2] at sp2; dsimp only at sp2
      dsimp only
      refine ⟨sp2.1.trans sp1.1, by omega, by simp only [List.length_cons]; omega, sp2.2.2.2.1,
        sp2.2.2.2.2.1, fun A x u hu => ?_, fun A x => ?_⟩
      · rw [sp2.2.2.2.2.2.1 A x u (by omega), sp1.2.2.2.2.2.1 A x u hu]
      · rw [sp2.2.2.2.2.2.2 A x, sp1.2.2.2.2.2.1 A x w hw0, sp1.2.2.2.2.2.2 A x]
        rfl

/-- Per-variable Boolean wire representation `(wPos, wNeg, wStar)` for one literal variable inside
a symbolic `LDClause`. -/
structure LDWireLit where
  -- QBF variable index represented by this entry.
  var : Nat
  -- Wire index asserting `⟨var, .pos⟩ ∈ d`.
  wPos : Nat
  -- Wire index asserting `⟨var, .neg⟩ ∈ d`.
  wNeg : Nat
  -- Wire index asserting `⟨var, .star⟩ ∈ d`.
  wStar : Nat
  deriving DecidableEq, Repr

/-- Symbolic Boolean-circuit representation of a single `LDStepState` during rounds `0 .. n`. -/
structure LDWireStep where
  -- Wire index asserting `st.core.isSome = true`.
  wActive : Nat
  -- Wire index asserting `st.lock.isSome = true`.
  wLocked : Nat
  -- Wire index asserting `st.lock = some true` (when locked).
  wLockDir : Nat
  -- Per-variable `(pos, neg, star)` presence wires covering all variables in `steps[k].clause`.
  lits : List LDWireLit
  deriving DecidableEq, Repr

/-- All wire indices referenced by `ws` are strictly smaller than `len`. -/
def LDWireStep.InBounds (len : Nat) (ws : LDWireStep) : Prop :=
  ws.wActive < len ∧ ws.wLocked < len ∧ ws.wLockDir < len ∧
  ∀ wl ∈ ws.lits, wl.wPos < len ∧ wl.wNeg < len ∧ wl.wStar < len

private theorem ldWireStep_inBounds_mono {len₁ len₂ : Nat} (hle : len₁ ≤ len₂)
    {ws : LDWireStep} (hb : ws.InBounds len₁) : ws.InBounds len₂ :=
  ⟨Nat.lt_of_lt_of_le hb.1 hle, Nat.lt_of_lt_of_le hb.2.1 hle,
   Nat.lt_of_lt_of_le hb.2.2.1 hle, fun wl hw =>
    let h := hb.2.2.2 wl hw
    ⟨Nat.lt_of_lt_of_le h.1 hle, Nat.lt_of_lt_of_le h.2.1 hle, Nat.lt_of_lt_of_le h.2.2 hle⟩⟩

/-- Meaning invariant: `ws` faithfully encodes `sk : LDStepState` under `(cb, A, x)` whenever
`(sk.core.getD []).map LDLit.var` has `Nodup` and is a subset of `ws.lits.map LDWireLit.var`
(and `ws.lits` has unique `var` keys). -/
def LDWireStep.Represents (cb : CBState) (A : Word → Bool) (x : Word)
    (ws : LDWireStep) (sk : LDStepState) : Prop :=
  cb.evalAt A x ws.wActive = sk.core.isSome ∧
  cb.evalAt A x ws.wLocked = sk.lock.isSome ∧
  cb.evalAt A x ws.wLockDir = (sk.lock == some true) ∧
  ∀ wl ∈ ws.lits,
    (∀ d, sk.core = some d →
      cb.evalAt A x wl.wPos = decide (⟨wl.var, .pos⟩ ∈ d) ∧
      cb.evalAt A x wl.wNeg = decide (⟨wl.var, .neg⟩ ∈ d) ∧
      cb.evalAt A x wl.wStar = decide (⟨wl.var, .star⟩ ∈ d))

/-- Look up the `(wPos, wNeg, wStar)` wires for variable `v` in `ws.lits`, defaulting to `(wFalse,
wFalse, wFalse)`. -/
def LDWireStep.lookupWires (ws : LDWireStep) (wFalse v : Nat) : Nat × Nat × Nat :=
  match ws.lits.find? (fun wl => wl.var == v) with
  | some wl => (wl.wPos, wl.wNeg, wl.wStar)
  | none => (wFalse, wFalse, wFalse)

private theorem ldWireStep_lookupWires_spec {cb : CBState} {A : Word → Bool} {x : Word}
    {ws : LDWireStep} {sk : LDStepState} {wFalse : Nat}
    (hb : ws.InBounds cb.gates.length) (hwf : wFalse < cb.gates.length)
    (hf_ev : cb.evalAt A x wFalse = false)
    (hrep : ws.Represents cb A x sk)
    (hsub : ∀ d, sk.core = some d → ∀ l ∈ d, l.var ∈ ws.lits.map LDWireLit.var) (v : Nat) :
    let (wp, wn, ws') := ws.lookupWires wFalse v
    wp < cb.gates.length ∧ wn < cb.gates.length ∧ ws' < cb.gates.length ∧
    (∀ d, sk.core = some d →
      cb.evalAt A x wp = decide (⟨v, .pos⟩ ∈ d) ∧
      cb.evalAt A x wn = decide (⟨v, .neg⟩ ∈ d) ∧
      cb.evalAt A x ws' = decide (⟨v, .star⟩ ∈ d)) := by
  dsimp only [LDWireStep.lookupWires]
  cases hf : ws.lits.find? (fun wl => wl.var == v) with
  | some wl =>
      have hwl_in : wl ∈ ws.lits := List.mem_of_find?_eq_some hf
      have hbeq : (wl.var == v) = true := (List.find?_eq_some_iff_append.mp hf).1
      have hveq : wl.var = v := eq_of_beq hbeq
      have hwb := hb.2.2.2 wl hwl_in
      refine ⟨hwb.1, hwb.2.1, hwb.2.2, fun d hd => ?_⟩
      simpa only [hveq] using hrep.2.2.2 wl hwl_in d hd
  | none =>
      refine ⟨hwf, hwf, hwf, fun d hd => ?_⟩
      have hnin : v ∉ ws.lits.map LDWireLit.var := by
        intro hm
        rcases List.mem_map.mp hm with ⟨wl, hwl, rfl⟩
        exact absurd (List.find?_eq_none.mp hf wl hwl) (by simp)
      have hnot : ∀ pol, ⟨v, pol⟩ ∉ d := fun pol hmem => hnin (hsub d hd ⟨v, pol⟩ hmem)
      simp only [hnot .pos, hnot .neg, hnot .star, decide_false, hf_ev, and_self]

/-- Initialize the symbolic wire state for one step from round-`0` `LDStepState` `s0` using shared
constants `wTrue` and `wFalse`. -/
def initLDWireStep (cb : CBState) (wTrue wFalse : Nat) (s0 : LDStepState) (cK : LDClause) :
    CBState × LDWireStep :=
  let (c1, wa) := (cb, if s0.core.isSome then wTrue else wFalse)
  let (c2, wl) := (c1, if s0.lock.isSome then wTrue else wFalse)
  let (c3, wd) := (c2, if s0.lock == some true then wTrue else wFalse)
  let lits :=
    (cK.map LDLit.var).map fun v =>
      let (wp, wn, ws) :=
        match s0.core with
        | some d =>
            (if decide (⟨v, .pos⟩ ∈ d) then wTrue else wFalse,
             if decide (⟨v, .neg⟩ ∈ d) then wTrue else wFalse,
             if decide (⟨v, .star⟩ ∈ d) then wTrue else wFalse)
        | none => (wFalse, wFalse, wFalse)
      ⟨v, wp, wn, ws⟩
  (c3, ⟨wa, wl, wd, lits⟩)

private theorem initLDWireStep_spec {cb : CBState} {wTrue wFalse : Nat}
    (htb : wTrue < cb.gates.length) (hfb : wFalse < cb.gates.length)
    (ht_ev : ∀ A x, cb.evalAt A x wTrue = true)
    (hf_ev : ∀ A x, cb.evalAt A x wFalse = false)
    (s0 : LDStepState) (cK : LDClause) :
    let (cb', ws) := initLDWireStep cb wTrue wFalse s0 cK
    cb' = cb ∧
    ws.InBounds cb.gates.length ∧
    ws.lits.map LDWireLit.var = cK.map LDLit.var ∧
    ∀ A x, ws.Represents cb A x s0 := by
  dsimp only [initLDWireStep]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · refine ⟨by dsimp only; split <;> assumption,
      by dsimp only; split <;> assumption,
      by dsimp only; split <;> assumption, ?_⟩
    intro wl hwl
    rcases List.mem_map.mp hwl with ⟨v, _, rfl⟩
    cases s0.core <;> dsimp only
    · exact ⟨hfb, hfb, hfb⟩
    · refine ⟨by split <;> assumption, by split <;> assumption, by split <;> assumption⟩
  · simp [List.map_map, Function.comp_def]
  · intro A x
    refine ⟨?_, ?_, ?_, fun wl hwl d hd => ?_⟩
    · cases s0.core <;> simp [ht_ev, hf_ev]
    · cases s0.lock <;> simp [ht_ev, hf_ev]
    · cases h : (s0.lock == some true) <;> simp [ht_ev, hf_ev]
    · rcases List.mem_map.mp hwl with ⟨v, _, rfl⟩
      dsimp only
      rw [hd]
      refine ⟨?_, ?_, ?_⟩
      · by_cases hmem : ⟨v, LDPol.pos⟩ ∈ d <;> simp [hmem, ht_ev, hf_ev]
      · by_cases hmem : ⟨v, LDPol.neg⟩ ∈ d <;> simp [hmem, ht_ev, hf_ev]
      · by_cases hmem : ⟨v, LDPol.star⟩ ∈ d <;> simp [hmem, ht_ev, hf_ev]

/-- Build the round-`0` `LDWireStep` list across all steps of an `LD-Q-Res` proof. -/
def initLDWireState (P : Prefix) (steps : List LDStep) (cb : CBState) (wTrue wFalse : Nat) :
    List LDWireStep :=
  let st0 := initLDState P steps
  (steps.zip st0).map fun sp => (initLDWireStep cb wTrue wFalse sp.2 sp.1.clause).2

/-- Restrict one literal entry `wl` inside `.axiomClause` when restricting variable `v₀`. -/
def restrictWireLitAxiom (wFalse v₀ : Nat) (wl : LDWireLit) : LDWireLit :=
  if wl.var = v₀ then ⟨wl.var, wFalse, wFalse, wFalse⟩ else wl

/-- Restrict one literal entry `wl` inside `.univRed u₀` using mask `keep`. -/
def restrictWireLitUniv (P : Prefix) (wFalse u₀ : Nat) (wl : LDWireLit) : LDWireLit :=
  if !(isUnivVar P wl.var && decide (levelOf P u₀ ≤ levelOf P wl.var)) then wl
  else ⟨wl.var, wFalse, wFalse, wFalse⟩

/-- Build the updated `(wp, wn, ws)` merge wire entry for a single variable `v` in `.ldResolve piv`. -/
def buildMergeWireLit (cb : CBState) (wFalse piv : Nat)
    (wsL wsR : LDWireStep) (v : Nat) : CBState × LDWireLit :=
  if v = piv then
    (cb, ⟨v, wFalse, wFalse, wFalse⟩)
  else
    let (pL, nL, sL) := wsL.lookupWires wFalse v
    let (pR, nR, sR) := wsR.lookupWires wFalse v
    let (c1, pn) := cb.mkAnd pL nR
    let (c2, np) := c1.mkAnd nL pR
    let (c3, s0) := c2.mkOr sL sR
    let (c4, s1) := c3.mkOr pn np
    let (c5, wStar) := c4.mkOr s0 s1
    let (c6, notStar) := c5.mkNot wStar
    let (c7, pOr) := c6.mkOr pL pR
    let (c8, wPos) := c7.mkAnd notStar pOr
    let (c9, nOr) := c8.mkOr nL nR
    let (c10, wNeg) := c9.mkAnd notStar nOr
    (c10, ⟨v, wPos, wNeg, wStar⟩)

/-- Build updated merge wire entries across `vars : List Nat` for `.ldResolve piv`. -/
def buildMergeWireList (cb : CBState) (wFalse piv : Nat) (wsL wsR : LDWireStep) :
    List Nat → CBState × List LDWireLit
  | [] => (cb, [])
  | v :: vs =>
      let (c1, wl) := buildMergeWireLit cb wFalse piv wsL wsR v
      let (c2, rest) := buildMergeWireList c1 wFalse piv wsL wsR vs
      (c2, wl :: rest)

/-- Multiplex two lists of `LDWireLit`s sharing the same `vars` list by selector wire `cond`. -/
def muxWireLitList (cb : CBState) (wFalse cond : Nat) (wsT wsF : LDWireStep) :
    List Nat → CBState × List LDWireLit
  | [] => (cb, [])
  | v :: vs =>
      let (tP, tN, tS) := wsT.lookupWires wFalse v
      let (fP, fN, fS) := wsF.lookupWires wFalse v
      let (c1, wP) := cb.mkIte cond tP fP
      let (c2, wN) := c1.mkIte cond tN fN
      let (c3, wS) := c2.mkIte cond tS fS
      let (c4, rest) := muxWireLitList c3 wFalse cond wsT wsF vs
      (c4, ⟨v, wP, wN, wS⟩ :: rest)

/-- Intermediate Boolean wires produced in the first phase of symbolic `.ldResolve`. -/
structure LDResolveWirePrep where
  -- Active wire when `prev` is already locked.
  lockAct : Nat
  -- Literal wires when `prev` is already locked.
  litsLock : List LDWireLit
  -- Active wire when `piv = v₀`.
  pivAct : Nat
  -- Literal wires when `piv = v₀`.
  litsPiv : List LDWireLit
  -- Selector asserting left-parent lock.
  useLeft : Nat
  -- Selector asserting right-parent lock.
  useRight : Nat
  -- Selector asserting two-parent merge.
  doMerge : Nat
  -- Merged literal wires over `vars`.
  litsMerge : List LDWireLit

/-- First phase of symbolic `.ldResolve`: construct locked, pivot-restricted, and merged parent
wires (`≤ 67 * vars.length + 23` gates). -/
def ldWireResolvePrepare (cb : CBState) (wFalse piv wV₀ : Nat)
    (wsL wsR prev : LDWireStep) (vars : List Nat) : CBState × LDResolveWirePrep :=
  let (c1, lockAct) := cb.mkIte prev.wLockDir wsR.wActive wsL.wActive
  let (c2, litsLock) := muxWireLitList c1 wFalse prev.wLockDir wsR wsL vars
  let (c3, pivAct) := c2.mkIte wV₀ wsR.wActive wsL.wActive
  let (c4, litsPiv) := muxWireLitList c3 wFalse wV₀ wsR wsL vars
  let (pivPosL, _, _) := wsL.lookupWires wFalse piv
  let (_, pivNegR, _) := wsR.lookupWires wFalse piv
  let (c5, notPivL) := c4.mkNot pivPosL
  let (c6, notPivR) := c5.mkNot pivNegR
  let (c7, bothAct) := c6.mkAnd wsL.wActive wsR.wActive
  let (c8, useLeft) := c7.mkAnd wsL.wActive notPivL
  let (c9, notUseLeft) := c8.mkNot useLeft
  let (c10, missR) := c9.mkAnd notUseLeft notPivR
  let (c11, useRight) := c10.mkAnd wsR.wActive missR
  let (c12, doMerge0) := c11.mkAnd bothAct pivPosL
  let (c13, doMerge) := c12.mkAnd doMerge0 pivNegR
  let (c14, litsMerge) := buildMergeWireList c13 wFalse piv wsL wsR vars
  (c14, ⟨lockAct, litsLock, pivAct, litsPiv, useLeft, useRight, doMerge, litsMerge⟩)

/-- Second phase of symbolic `.ldResolve`: combine unlocked and locked cases and gate by
`prev.wActive` (`≤ 63 * vars.length + 37` gates). -/
def ldWireResolveFinish (cb : CBState) (wFalse v₀ wV₀ piv : Nat)
    (wsL wsR prev : LDWireStep) (vars : List Nat) (pr : LDResolveWirePrep) :
    CBState × LDWireStep :=
  let (c15, unAct) :=
    if piv = v₀ then (cb, pr.pivAct)
    else
      let (ca, a1) := cb.mkOr pr.useRight pr.doMerge
      ca.mkOr pr.useLeft a1
  let (c16, unLocked) :=
    if piv = v₀ then (c15, pr.pivAct)
    else c15.mkOr pr.useLeft pr.useRight
  let (c17, unDir) :=
    if piv = v₀ then c16.mkAnd pr.pivAct wV₀
    else (c16, pr.useRight)
  let (c18, litsNoPivA) :=
    muxWireLitList c17 wFalse pr.useLeft wsL ⟨wFalse, wFalse, wFalse, pr.litsMerge⟩ vars
  let (c19, litsNoPiv) :=
    muxWireLitList c18 wFalse pr.useRight wsR ⟨wFalse, wFalse, wFalse, litsNoPivA⟩ vars
  let unLits := if piv = v₀ then pr.litsPiv else litsNoPiv
  let (c20, rawAct) := c19.mkIte prev.wLocked pr.lockAct unAct
  let (c21, wAct) := c20.mkAnd prev.wActive rawAct
  let (c22, rawLocked) := c21.mkIte prev.wLocked prev.wLocked unLocked
  let (c23, wLocked) := c22.mkAnd wAct rawLocked
  let (c24, rawDir) := c23.mkIte prev.wLocked prev.wLockDir unDir
  let (c25, wDir) := c24.mkAnd wLocked rawDir
  let (c26, litsFin) :=
    muxWireLitList c25 wFalse prev.wLocked ⟨wFalse, wFalse, wFalse, pr.litsLock⟩
      ⟨wFalse, wFalse, wFalse, unLits⟩ vars
  (c26, ⟨wAct, wLocked, wDir, litsFin⟩)

/-- Advance one step's `LDWireStep` across a single restriction round `v₀ := wV₀` (mirroring
`stepRestrictLDState` identically on Boolean wires). -/
def stepRestrictLDWire (P : Prefix) (wFalse v₀ wV₀ : Nat) (cb : CBState)
    (acc : List LDWireStep) (s : LDStep) (prev : LDWireStep) : CBState × LDWireStep :=
  match s with
  | .axiomClause _ =>
      let (vp, vn, vs) := prev.lookupWires wFalse v₀
      let (c1, satP) := cb.mkAnd wV₀ vp
      let (c2, notV₀) := c1.mkNot wV₀
      let (c3, satN) := c2.mkAnd notV₀ vn
      let (c4, satPN) := c3.mkOr satP satN
      let (c5, satAny) := c4.mkOr satPN vs
      let (c6, notSat) := c5.mkNot satAny
      let (c7, wAct) := c6.mkAnd prev.wActive notSat
      let lits' := prev.lits.map (restrictWireLitAxiom wFalse v₀)
      (c7, ⟨wAct, wFalse, wFalse, lits'⟩)
  | .univRed u₀ idx _ =>
      match acc[idx]? with
      | none => (cb, ⟨wFalse, wFalse, wFalse, []⟩)
      | some ws₀ =>
          let lits' := ws₀.lits.map (restrictWireLitUniv P wFalse u₀)
          (cb, ⟨ws₀.wActive, wFalse, wFalse, lits'⟩)
  | .ldResolve piv iL iR qc =>
      match acc[iL]?, acc[iR]? with
      | some wsL, some wsR =>
          let vars := qc.map LDLit.var
          let (cb1, pr) := ldWireResolvePrepare cb wFalse piv wV₀ wsL wsR prev vars
          ldWireResolveFinish cb1 wFalse v₀ wV₀ piv wsL wsR prev vars pr
      | _, _ => (cb, ⟨wFalse, wFalse, wFalse, []⟩)

private theorem ldMergeClauses_lit_specs {dL dR : LDClause} {piv : Nat}
    (hndL : (dL.map LDLit.var).Nodup) (hndR : (dR.map LDLit.var).Nodup)
    {v : Nat} (hne : v ≠ piv) :
    let m := ldMergeClauses dL dR piv
    (⟨v, .star⟩ ∈ m ↔
      ⟨v, .star⟩ ∈ dL ∨ ⟨v, .star⟩ ∈ dR ∨
      (⟨v, .pos⟩ ∈ dL ∧ ⟨v, .neg⟩ ∈ dR) ∨
      (⟨v, .neg⟩ ∈ dL ∧ ⟨v, .pos⟩ ∈ dR)) ∧
    (⟨v, .pos⟩ ∈ m ↔ ⟨v, .star⟩ ∉ m ∧ (⟨v, .pos⟩ ∈ dL ∨ ⟨v, .pos⟩ ∈ dR)) ∧
    (⟨v, .neg⟩ ∈ m ↔ ⟨v, .star⟩ ∉ m ∧ (⟨v, .neg⟩ ∈ dL ∨ ⟨v, .neg⟩ ∈ dR)) := by
  intro m
  let raw := dL.filter (fun l => l.var != piv) ++ dR.filter (fun l => l.var != piv)
  have hsp := normLDClause_spec raw
  have hm_eq : m = normLDClause raw := rfl
  have hraw_mem : ∀ (p : LDPol), ⟨v, p⟩ ∈ raw ↔ ⟨v, p⟩ ∈ dL ∨ ⟨v, p⟩ ∈ dR := by
    intro p
    simp [raw, List.mem_append, List.mem_filter, bne_iff_ne, hne]
  have hstar : ⟨v, .star⟩ ∈ m ↔
      ⟨v, .star⟩ ∈ dL ∨ ⟨v, .star⟩ ∈ dR ∨
      (⟨v, .pos⟩ ∈ dL ∧ ⟨v, .neg⟩ ∈ dR) ∨
      (⟨v, .neg⟩ ∈ dL ∧ ⟨v, .pos⟩ ∈ dR) := by
    constructor
    · intro hm
      rw [hm_eq] at hm
      rcases (hsp.2.2 ⟨v, .star⟩ hm).2.2 rfl with ⟨a, ha, hav, hast⟩ | ⟨a, ha, b, hb, hav, hbv, hne⟩
      · have ha_eq : a = ⟨v, .star⟩ := by cases a; simp at hav hast; subst hav hast; rfl
        subst ha_eq
        rcases (hraw_mem .star).mp ha with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · have hfilt : ∀ x ∈ raw, x ∈ dL ∨ x ∈ dR := fun x hx => by
          rcases List.mem_append.mp hx with h | h
          · exact Or.inl (List.mem_filter.mp h).1
          · exact Or.inr (List.mem_filter.mp h).1
        rcases hfilt a ha with haL | haR <;> rcases hfilt b hb with hbL | hbR
        · exact absurd (congrArg LDLit.pol (eq_of_mem_ld_nodup hndL haL hbL (hav.trans hbv.symm))) hne
        · cases ha_p : a.pol with
          | star => exact Or.inl (by cases a; simp at hav ha_p; subst hav ha_p; exact haL)
          | pos =>
              cases hb_p : b.pol with
              | star => exact Or.inr (Or.inl (by cases b; simp at hbv hb_p; subst hbv hb_p; exact hbR))
              | pos => exact absurd (ha_p.trans hb_p.symm) (fun h => hne (by cases a; cases b; simp_all))
              | neg =>
                  exact Or.inr (Or.inr (Or.inl
                    ⟨by cases a; simp at hav ha_p; subst hav ha_p; exact haL,
                     by cases b; simp at hbv hb_p; subst hbv hb_p; exact hbR⟩))
          | neg =>
              cases hb_p : b.pol with
              | star => exact Or.inr (Or.inl (by cases b; simp at hbv hb_p; subst hbv hb_p; exact hbR))
              | neg => exact absurd (ha_p.trans hb_p.symm) (fun h => hne (by cases a; cases b; simp_all))
              | pos =>
                  exact Or.inr (Or.inr (Or.inr
                    ⟨by cases a; simp at hav ha_p; subst hav ha_p; exact haL,
                     by cases b; simp at hbv hb_p; subst hbv hb_p; exact hbR⟩))
        · cases ha_p : a.pol with
          | star => exact Or.inr (Or.inl (by cases a; simp at hav ha_p; subst hav ha_p; exact haR))
          | pos =>
              cases hb_p : b.pol with
              | star => exact Or.inl (by cases b; simp at hbv hb_p; subst hbv hb_p; exact hbL)
              | pos => exact absurd (ha_p.trans hb_p.symm) (fun h => hne (by cases a; cases b; simp_all))
              | neg =>
                  exact Or.inr (Or.inr (Or.inr
                    ⟨by cases b; simp at hbv hb_p; subst hbv hb_p; exact hbL,
                     by cases a; simp at hav ha_p; subst hav ha_p; exact haR⟩))
          | neg =>
              cases hb_p : b.pol with
              | star => exact Or.inl (by cases b; simp at hbv hb_p; subst hbv hb_p; exact hbL)
              | neg => exact absurd (ha_p.trans hb_p.symm) (fun h => hne (by cases a; cases b; simp_all))
              | pos =>
                  exact Or.inr (Or.inr (Or.inl
                    ⟨by cases b; simp at hbv hb_p; subst hbv hb_p; exact hbL,
                     by cases a; simp at hav ha_p; subst hav ha_p; exact haR⟩))
        · exact absurd (congrArg LDLit.pol (eq_of_mem_ld_nodup hndR haR hbR (hav.trans hbv.symm))) hne
    · intro h
      rw [hm_eq]
      rcases h with hL | hR | ⟨hL, hR⟩ | ⟨hL, hR⟩
      · obtain ⟨y, hy, hsub⟩ := hsp.2.1 ⟨v, .star⟩ ((hraw_mem .star).mpr (Or.inl hL))
        have hy_eq : y = ⟨v, .star⟩ := by
          cases y; rcases hsub with ⟨hv, hpol⟩
          simp only at hv; subst hv
          cases hpol with
          | inl h => simp at h; subst h; rfl
          | inr hs => simp at hs; subst hs; rfl
        exact hy_eq ▸ hy
      · obtain ⟨y, hy, hsub⟩ := hsp.2.1 ⟨v, .star⟩ ((hraw_mem .star).mpr (Or.inr hR))
        have hy_eq : y = ⟨v, .star⟩ := by
          cases y; rcases hsub with ⟨hv, hpol⟩
          simp only at hv; subst hv
          cases hpol with
          | inl h => simp at h; subst h; rfl
          | inr hs => simp at hs; subst hs; rfl
        exact hy_eq ▸ hy
      · obtain ⟨y₁, hy₁, hs₁⟩ := hsp.2.1 ⟨v, .pos⟩ ((hraw_mem .pos).mpr (Or.inl hL))
        obtain ⟨y₂, hy₂, hs₂⟩ := hsp.2.1 ⟨v, .neg⟩ ((hraw_mem .neg).mpr (Or.inr hR))
        have heq := eq_of_mem_ld_nodup hsp.1 hy₁ hy₂ (hs₁.1.symm.trans hs₂.1)
        subst heq
        cases y₁ with | mk yv yp =>
        have hyv : v = yv := hs₁.1
        subst hyv
        rcases hs₁.2 with h1 | h1 <;> rcases hs₂.2 with h2 | h2
        · rw [← h1] at h2; cases h2
        · cases h2; exact hy₁
        · cases h1; exact hy₁
        · cases h1; exact hy₁
      · obtain ⟨y₁, hy₁, hs₁⟩ := hsp.2.1 ⟨v, .neg⟩ ((hraw_mem .neg).mpr (Or.inl hL))
        obtain ⟨y₂, hy₂, hs₂⟩ := hsp.2.1 ⟨v, .pos⟩ ((hraw_mem .pos).mpr (Or.inr hR))
        have heq := eq_of_mem_ld_nodup hsp.1 hy₁ hy₂ (hs₁.1.symm.trans hs₂.1)
        subst heq
        cases y₁ with | mk yv yp =>
        have hyv : v = yv := hs₁.1
        subst hyv
        rcases hs₁.2 with h1 | h1 <;> rcases hs₂.2 with h2 | h2
        · rw [← h1] at h2; cases h2
        · cases h2; exact hy₁
        · cases h1; exact hy₁
        · cases h1; exact hy₁
  have hnonstar : ∀ (p : LDPol), p ≠ .star →
      (⟨v, p⟩ ∈ m ↔ ⟨v, .star⟩ ∉ m ∧ (⟨v, p⟩ ∈ dL ∨ ⟨v, p⟩ ∈ dR)) := by
    intro p hp
    constructor
    · intro hm
      refine ⟨fun hst => ?_, ?_⟩
      · have heq := eq_of_mem_ld_nodup hsp.1 hm hst rfl
        exact hp (congrArg LDLit.pol heq)
      · obtain ⟨a, ha, ha_eq⟩ := (hsp.2.2 ⟨v, p⟩ hm).2.1 hp
        rw [ha_eq] at ha
        exact (hraw_mem p).mp ha
    · rintro ⟨hnst, hmem⟩
      obtain ⟨y, hy, hsub⟩ := hsp.2.1 ⟨v, p⟩ ((hraw_mem p).mpr hmem)
      cases y with | mk yv yp =>
      rcases hsub with ⟨hv, hpol⟩
      simp only at hv; subst hv
      rcases hpol with h | hs
      · simp at h; subst h; exact hy
      · simp at hs; subst hs; exact absurd hy hnst
  exact ⟨hstar, hnonstar .pos (by decide), hnonstar .neg (by decide)⟩

private theorem buildMergeWireLit_spec {cb : CBState} (wFalse piv : Nat)
    {wsL wsR : LDWireStep} {stL stR : LDStepState} {dL dR : LDClause}
    (hv : cb.Valid) (hfb : wFalse < cb.gates.length)
    (hbL : wsL.InBounds cb.gates.length) (hbR : wsR.InBounds cb.gates.length)
    (hndL : (dL.map LDLit.var).Nodup) (hndR : (dR.map LDLit.var).Nodup)
    (hsubL : ∀ l ∈ dL, l.var ∈ wsL.lits.map LDWireLit.var)
    (hsubR : ∀ l ∈ dR, l.var ∈ wsR.lits.map LDWireLit.var)
    {A : Word → Bool} {x : Word}
    (hf_ev : cb.evalAt A x wFalse = false)
    (hrepL : wsL.Represents cb A x stL) (hrepR : wsR.Represents cb A x stR)
    (hcL : stL.core = some dL) (hcR : stR.core = some dR)
    (v : Nat) :
    let (cb', wl) := buildMergeWireLit cb wFalse piv wsL wsR v
    cb'.varCount = cb.varCount ∧
    cb.gates.length ≤ cb'.gates.length ∧
    cb'.gates.length ≤ cb.gates.length + 25 ∧
    cb'.Valid ∧
    wl.var = v ∧
    wl.wPos < cb'.gates.length ∧ wl.wNeg < cb'.gates.length ∧ wl.wStar < cb'.gates.length ∧
    (∀ A' x' w, w < cb.gates.length → cb'.evalAt A' x' w = cb.evalAt A' x' w) ∧
    (cb'.evalAt A x wl.wPos = decide (⟨v, .pos⟩ ∈ ldMergeClauses dL dR piv) ∧
     cb'.evalAt A x wl.wNeg = decide (⟨v, .neg⟩ ∈ ldMergeClauses dL dR piv) ∧
     cb'.evalAt A x wl.wStar = decide (⟨v, .star⟩ ∈ ldMergeClauses dL dR piv)) := by
  dsimp only [buildMergeWireLit]
  by_cases hvp : v = piv
  · split_ifs; dsimp only
    have hnot : ∀ pol, ⟨v, pol⟩ ∉ ldMergeClauses dL dR piv := by
      intro pol hm
      obtain ⟨⟨a, ha, hav⟩, _, _⟩ := (normLDClause_spec _).2.2 ⟨v, pol⟩ hm
      simp only [List.mem_append, List.mem_filter, bne_iff_ne] at ha
      rcases ha with ⟨_, hne⟩ | ⟨_, hne⟩ <;> exact hne (hvp ▸ hav)
    refine ⟨rfl, Nat.le_refl _, by omega, hv, rfl, hfb, hfb, hfb, fun _ _ _ _ => rfl, ?_⟩
    simp [hnot .pos, hnot .neg, hnot .star, hf_ev]
  · split_ifs; dsimp only
    have hL := ldWireStep_lookupWires_spec hbL hfb hf_ev hrepL
      (fun d hd l hl => by rw [hcL] at hd; injection hd with h; subst h; exact hsubL l hl) v
    have hR := ldWireStep_lookupWires_spec hbR hfb hf_ev hrepR
      (fun d hd l hl => by rw [hcR] at hd; injection hd with h; subst h; exact hsubR l hl) v
    rcases hpL : wsL.lookupWires wFalse v with ⟨pL, nL, sL⟩
    rcases hpR : wsR.lookupWires wFalse v with ⟨pR, nR, sR⟩
    rw [hpL] at hL; rw [hpR] at hR; dsimp only at hL hR
    have hLe := hL.2.2.2 dL hcL; have hRe := hR.2.2.2 dR hcR
    rcases h1 : cb.mkAnd pL nR with ⟨c1, pn⟩
    have sp1 := cbState_mkAnd_spec cb pL nR hv hL.1 hR.2.1; rw [h1] at sp1; dsimp only at sp1
    rcases h2 : c1.mkAnd nL pR with ⟨c2, np⟩
    have sp2 := cbState_mkAnd_spec c1 nL pR sp1.2.2.2.1 (by omega) (by omega); rw [h2] at sp2; dsimp only at sp2
    rcases h3 : c2.mkOr sL sR with ⟨c3, s0⟩
    have sp3 := cbState_mkOr_spec c2 sL sR sp2.2.2.2.1 (by omega) (by omega); rw [h3] at sp3; dsimp only at sp3
    rcases h4 : c3.mkOr pn np with ⟨c4, s1⟩
    have sp4 := cbState_mkOr_spec c3 pn np sp3.2.2.2.1 (by omega) (by omega); rw [h4] at sp4; dsimp only at sp4
    rcases h5 : c4.mkOr s0 s1 with ⟨c5, wStar⟩
    have sp5 := cbState_mkOr_spec c4 s0 s1 sp4.2.2.2.1 (by omega) sp4.2.2.2.2.1; rw [h5] at sp5; dsimp only at sp5
    rcases h6 : c5.mkNot wStar with ⟨c6, notStar⟩
    have sp6 := cbState_mkNot_spec c5 wStar sp5.2.2.2.1 sp5.2.2.2.2.1; rw [h6] at sp6; dsimp only at sp6
    rcases h7 : c6.mkOr pL pR with ⟨c7, pOr⟩
    have sp7 := cbState_mkOr_spec c6 pL pR sp6.2.2.2.1 (by omega) (by omega); rw [h7] at sp7; dsimp only at sp7
    rcases h8 : c7.mkAnd notStar pOr with ⟨c8, wPos⟩
    have sp8 := cbState_mkAnd_spec c7 notStar pOr sp7.2.2.2.1 (by omega) sp7.2.2.2.2.1
    rw [h8] at sp8; dsimp only at sp8
    rcases h9 : c8.mkOr nL nR with ⟨c9, nOr⟩
    have sp9 := cbState_mkOr_spec c8 nL nR sp8.2.2.2.1 (by omega) (by omega); rw [h9] at sp9; dsimp only at sp9
    rcases h10 : c9.mkAnd notStar nOr with ⟨c10, wNeg⟩
    have sp10 := cbState_mkAnd_spec c9 notStar nOr sp9.2.2.2.1 (by omega) sp9.2.2.2.2.1
    rw [h10] at sp10; dsimp only at sp10
    dsimp only
    have hvc : c10.varCount = cb.varCount :=
      sp10.1.trans (sp9.1.trans (sp8.1.trans (sp7.1.trans (sp6.1.trans (sp5.1.trans
        (sp4.1.trans (sp3.1.trans (sp2.1.trans sp1.1))))))))
    have hm10 : ∀ A' x' w, w < cb.gates.length → c10.evalAt A' x' w = cb.evalAt A' x' w := by
      intro A' x' w hw
      rw [sp10.2.2.2.2.2.1 A' x' w (by omega), sp9.2.2.2.2.2.1 A' x' w (by omega),
        sp8.2.2.2.2.2.1 A' x' w (by omega), sp7.2.2.2.2.2.1 A' x' w (by omega),
        sp6.2.2.2.2.2.1 A' x' w (by omega), sp5.2.2.2.2.2.1 A' x' w (by omega),
        sp4.2.2.2.2.2.1 A' x' w (by omega), sp3.2.2.2.2.2.1 A' x' w (by omega),
        sp2.2.2.2.2.2.1 A' x' w (by omega), sp1.2.2.2.2.2.1 A' x' w hw]
    have hspec := ldMergeClauses_lit_specs hndL hndR hvp
    have hwStar_ev : c5.evalAt A x wStar = decide (⟨v, .star⟩ ∈ ldMergeClauses dL dR piv) := by
      rw [sp5.2.2.2.2.2.2 A x, sp4.2.2.2.2.2.1 A x s0 (by omega), sp3.2.2.2.2.2.2 A x,
        sp2.2.2.2.2.2.1 A x sL (by omega), sp1.2.2.2.2.2.1 A x sL hL.2.2.1,
        sp2.2.2.2.2.2.1 A x sR (by omega), sp1.2.2.2.2.2.1 A x sR hR.2.2.1,
        sp4.2.2.2.2.2.2 A x, sp3.2.2.2.2.2.1 A x pn (by omega),
        sp2.2.2.2.2.2.1 A x pn sp1.2.2.2.2.1, sp1.2.2.2.2.2.2 A x,
        sp3.2.2.2.2.2.1 A x np sp2.2.2.2.2.1, sp2.2.2.2.2.2.2 A x,
        sp1.2.2.2.2.2.1 A x nL hL.2.1, sp1.2.2.2.2.2.1 A x pR hR.1,
        hLe.1, hLe.2.1, hLe.2.2, hRe.1, hRe.2.1, hRe.2.2]
      by_cases hsl : ⟨v, .star⟩ ∈ dL <;> by_cases hsr : ⟨v, .star⟩ ∈ dR <;>
        by_cases hpl : ⟨v, .pos⟩ ∈ dL <;> by_cases hnl : ⟨v, .neg⟩ ∈ dL <;>
        by_cases hpr : ⟨v, .pos⟩ ∈ dR <;> by_cases hnr : ⟨v, .neg⟩ ∈ dR <;>
        simp [hspec.1, hsl, hsr, hpl, hnl, hpr, hnr]
    have hnotStar_ev : c6.evalAt A x notStar = !decide (⟨v, .star⟩ ∈ ldMergeClauses dL dR piv) := by
      rw [sp6.2.2.2.2.2.2 A x, hwStar_ev]
    refine ⟨hvc, by omega, by omega, sp10.2.2.2.1, rfl, by omega, sp10.2.2.2.2.1, by omega, hm10, ?_⟩
    have hc10_st : c10.evalAt A x wStar = decide (⟨v, .star⟩ ∈ ldMergeClauses dL dR piv) := by
      rw [sp10.2.2.2.2.2.1 A x wStar (by omega), sp9.2.2.2.2.2.1 A x wStar (by omega),
        sp8.2.2.2.2.2.1 A x wStar (by omega), sp7.2.2.2.2.2.1 A x wStar (by omega),
        sp6.2.2.2.2.2.1 A x wStar sp5.2.2.2.2.1, hwStar_ev]
    have hc10_pos : c10.evalAt A x wPos = decide (⟨v, .pos⟩ ∈ ldMergeClauses dL dR piv) := by
      rw [sp10.2.2.2.2.2.1 A x wPos (by omega), sp9.2.2.2.2.2.1 A x wPos sp8.2.2.2.2.1,
        sp8.2.2.2.2.2.2 A x, sp7.2.2.2.2.2.1 A x notStar (by omega), hnotStar_ev,
        sp7.2.2.2.2.2.2 A x,
        sp6.2.2.2.2.2.1 A x pL (by omega), sp5.2.2.2.2.2.1 A x pL (by omega),
        sp4.2.2.2.2.2.1 A x pL (by omega), sp3.2.2.2.2.2.1 A x pL (by omega),
        sp2.2.2.2.2.2.1 A x pL (by omega), sp1.2.2.2.2.2.1 A x pL hL.1,
        sp6.2.2.2.2.2.1 A x pR (by omega), sp5.2.2.2.2.2.1 A x pR (by omega),
        sp4.2.2.2.2.2.1 A x pR (by omega), sp3.2.2.2.2.2.1 A x pR (by omega),
        sp2.2.2.2.2.2.1 A x pR (by omega), sp1.2.2.2.2.2.1 A x pR hR.1,
        hLe.1, hRe.1]
      by_cases hm : ⟨v, .star⟩ ∈ ldMergeClauses dL dR piv <;>
        by_cases hpl : ⟨v, .pos⟩ ∈ dL <;> by_cases hpr : ⟨v, .pos⟩ ∈ dR <;>
        simp [hspec.2.1, hm, hpl, hpr]
    have hc10_neg : c10.evalAt A x wNeg = decide (⟨v, .neg⟩ ∈ ldMergeClauses dL dR piv) := by
      rw [sp10.2.2.2.2.2.2 A x, sp9.2.2.2.2.2.1 A x notStar (by omega),
        sp8.2.2.2.2.2.1 A x notStar (by omega), sp7.2.2.2.2.2.1 A x notStar sp6.2.2.2.2.1,
        hnotStar_ev, sp9.2.2.2.2.2.2 A x]
      have hnL : c8.evalAt A x nL = cb.evalAt A x nL := by
        rw [sp8.2.2.2.2.2.1 A x nL (by omega), sp7.2.2.2.2.2.1 A x nL (by omega),
          sp6.2.2.2.2.2.1 A x nL (by omega), sp5.2.2.2.2.2.1 A x nL (by omega),
          sp4.2.2.2.2.2.1 A x nL (by omega), sp3.2.2.2.2.2.1 A x nL (by omega),
          sp2.2.2.2.2.2.1 A x nL (by omega), sp1.2.2.2.2.2.1 A x nL hL.2.1]
      have hnR : c8.evalAt A x nR = cb.evalAt A x nR := by
        rw [sp8.2.2.2.2.2.1 A x nR (by omega), sp7.2.2.2.2.2.1 A x nR (by omega),
          sp6.2.2.2.2.2.1 A x nR (by omega), sp5.2.2.2.2.2.1 A x nR (by omega),
          sp4.2.2.2.2.2.1 A x nR (by omega), sp3.2.2.2.2.2.1 A x nR (by omega),
          sp2.2.2.2.2.2.1 A x nR (by omega), sp1.2.2.2.2.2.1 A x nR hR.2.1]
      rw [hnL, hnR, hLe.2.1, hRe.2.1]
      by_cases hm : ⟨v, .star⟩ ∈ ldMergeClauses dL dR piv <;>
        by_cases hnl : ⟨v, .neg⟩ ∈ dL <;> by_cases hnr : ⟨v, .neg⟩ ∈ dR <;>
        simp [hspec.2.2, hm, hnl, hnr]
    exact ⟨hc10_pos, hc10_neg, hc10_st⟩

private theorem ldWireStep_represents_mono {cb₁ cb₂ : CBState} {A : Word → Bool} {x : Word}
    {ws : LDWireStep} {sk : LDStepState}
    (hb : ws.InBounds cb₁.gates.length)
    (hm : ∀ w, w < cb₁.gates.length → cb₂.evalAt A x w = cb₁.evalAt A x w)
    (hrep : ws.Represents cb₁ A x sk) :
    ws.Represents cb₂ A x sk := by
  refine ⟨(hm _ hb.1).trans hrep.1, (hm _ hb.2.1).trans hrep.2.1,
    (hm _ hb.2.2.1).trans hrep.2.2.1, fun wl hwl d hd => ?_⟩
  have hwb := hb.2.2.2 wl hwl
  have hr := hrep.2.2.2 wl hwl d hd
  exact ⟨(hm _ hwb.1).trans hr.1, (hm _ hwb.2.1).trans hr.2.1, (hm _ hwb.2.2).trans hr.2.2⟩

private theorem ldWireStep_lookupWires_bounds {ws : LDWireStep} {len wFalse : Nat}
    (hb : ws.InBounds len) (hfb : wFalse < len) (v : Nat) :
    let (wp, wn, ws') := ws.lookupWires wFalse v
    wp < len ∧ wn < len ∧ ws' < len := by
  dsimp only [LDWireStep.lookupWires]
  cases hf : ws.lits.find? (fun wl => wl.var == v) with
  | none => exact ⟨hfb, hfb, hfb⟩
  | some wl => exact hb.2.2.2 wl (List.mem_of_find?_eq_some hf)

private theorem lits_find_mem {lits : List LDWireLit} {wF v : Nat} (hv : v ∈ lits.map LDWireLit.var) :
    ∃ w ∈ lits, w.var = v ∧
      let p := (LDWireStep.mk wF wF wF lits).lookupWires wF v
      w.wPos = p.1 ∧ w.wNeg = p.2.1 ∧ w.wStar = p.2.2 := by
  dsimp only [LDWireStep.lookupWires]
  cases hf : lits.find? (fun u => u.var == v) with
  | some u =>
      exact ⟨u, List.mem_of_find?_eq_some hf, eq_of_beq (List.find?_eq_some_iff_append.mp hf).1,
        rfl, rfl, rfl⟩
  | none =>
      exfalso; rcases List.mem_map.mp hv with ⟨u, hu, huv⟩
      have := List.find?_eq_none.mp hf u hu; simp [huv] at this

private theorem buildMergeWireLit_bounds {cb : CBState} (wFalse piv : Nat)
    {wsL wsR : LDWireStep} (hv : cb.Valid) (hfb : wFalse < cb.gates.length)
    (hbL : wsL.InBounds cb.gates.length) (hbR : wsR.InBounds cb.gates.length) (v : Nat) :
    let (cb', wl) := buildMergeWireLit cb wFalse piv wsL wsR v
    cb'.varCount = cb.varCount ∧
    cb.gates.length ≤ cb'.gates.length ∧
    cb'.gates.length ≤ cb.gates.length + 25 ∧
    cb'.Valid ∧
    wl.var = v ∧
    wl.wPos < cb'.gates.length ∧ wl.wNeg < cb'.gates.length ∧ wl.wStar < cb'.gates.length ∧
    (∀ A' x' w, w < cb.gates.length → cb'.evalAt A' x' w = cb.evalAt A' x' w) := by
  dsimp only [buildMergeWireLit]
  by_cases hvp : v = piv
  · split_ifs; dsimp only
    exact ⟨rfl, Nat.le_refl _, by omega, hv, rfl, hfb, hfb, hfb, fun _ _ _ _ => rfl⟩
  · split_ifs; dsimp only
    have hL := ldWireStep_lookupWires_bounds hbL hfb v
    have hR := ldWireStep_lookupWires_bounds hbR hfb v
    rcases hpL : wsL.lookupWires wFalse v with ⟨pL, nL, sL⟩
    rcases hpR : wsR.lookupWires wFalse v with ⟨pR, nR, sR⟩
    rw [hpL] at hL; rw [hpR] at hR; dsimp only at hL hR
    rcases h1 : cb.mkAnd pL nR with ⟨c1, pn⟩
    have sp1 := cbState_mkAnd_spec cb pL nR hv hL.1 hR.2.1; rw [h1] at sp1; dsimp only at sp1
    rcases h2 : c1.mkAnd nL pR with ⟨c2, np⟩
    have sp2 := cbState_mkAnd_spec c1 nL pR sp1.2.2.2.1 (by omega) (by omega); rw [h2] at sp2; dsimp only at sp2
    rcases h3 : c2.mkOr sL sR with ⟨c3, s0⟩
    have sp3 := cbState_mkOr_spec c2 sL sR sp2.2.2.2.1 (by omega) (by omega); rw [h3] at sp3; dsimp only at sp3
    rcases h4 : c3.mkOr pn np with ⟨c4, s1⟩
    have sp4 := cbState_mkOr_spec c3 pn np sp3.2.2.2.1 (by omega) (by omega); rw [h4] at sp4; dsimp only at sp4
    rcases h5 : c4.mkOr s0 s1 with ⟨c5, wStar⟩
    have sp5 := cbState_mkOr_spec c4 s0 s1 sp4.2.2.2.1 (by omega) sp4.2.2.2.2.1; rw [h5] at sp5; dsimp only at sp5
    rcases h6 : c5.mkNot wStar with ⟨c6, notStar⟩
    have sp6 := cbState_mkNot_spec c5 wStar sp5.2.2.2.1 sp5.2.2.2.2.1; rw [h6] at sp6; dsimp only at sp6
    rcases h7 : c6.mkOr pL pR with ⟨c7, pOr⟩
    have sp7 := cbState_mkOr_spec c6 pL pR sp6.2.2.2.1 (by omega) (by omega); rw [h7] at sp7; dsimp only at sp7
    rcases h8 : c7.mkAnd notStar pOr with ⟨c8, wPos⟩
    have sp8 := cbState_mkAnd_spec c7 notStar pOr sp7.2.2.2.1 (by omega) sp7.2.2.2.2.1
    rw [h8] at sp8; dsimp only at sp8
    rcases h9 : c8.mkOr nL nR with ⟨c9, nOr⟩
    have sp9 := cbState_mkOr_spec c8 nL nR sp8.2.2.2.1 (by omega) (by omega); rw [h9] at sp9; dsimp only at sp9
    rcases h10 : c9.mkAnd notStar nOr with ⟨c10, wNeg⟩
    have sp10 := cbState_mkAnd_spec c9 notStar nOr sp9.2.2.2.1 (by omega) sp9.2.2.2.2.1
    rw [h10] at sp10; dsimp only at sp10
    dsimp only
    have hvc : c10.varCount = cb.varCount :=
      sp10.1.trans (sp9.1.trans (sp8.1.trans (sp7.1.trans (sp6.1.trans (sp5.1.trans
        (sp4.1.trans (sp3.1.trans (sp2.1.trans sp1.1))))))))
    refine ⟨hvc, by omega, by omega, sp10.2.2.2.1, rfl, by omega, sp10.2.2.2.2.1, by omega,
      fun A' x' w hw => ?_⟩
    rw [sp10.2.2.2.2.2.1 A' x' w (by omega), sp9.2.2.2.2.2.1 A' x' w (by omega),
      sp8.2.2.2.2.2.1 A' x' w (by omega), sp7.2.2.2.2.2.1 A' x' w (by omega),
      sp6.2.2.2.2.2.1 A' x' w (by omega), sp5.2.2.2.2.2.1 A' x' w (by omega),
      sp4.2.2.2.2.2.1 A' x' w (by omega), sp3.2.2.2.2.2.1 A' x' w (by omega),
      sp2.2.2.2.2.2.1 A' x' w (by omega), sp1.2.2.2.2.2.1 A' x' w hw]

private theorem buildMergeWireList_bounds {cb : CBState} (wFalse piv : Nat)
    {wsL wsR : LDWireStep} (hv : cb.Valid) (hfb : wFalse < cb.gates.length)
    (hbL : wsL.InBounds cb.gates.length) (hbR : wsR.InBounds cb.gates.length)
    (vars : List Nat) :
    let (cb', lits') := buildMergeWireList cb wFalse piv wsL wsR vars
    cb'.varCount = cb.varCount ∧
    cb.gates.length ≤ cb'.gates.length ∧
    cb'.gates.length ≤ cb.gates.length + 25 * vars.length ∧
    cb'.Valid ∧
    lits'.map LDWireLit.var = vars ∧
    (∀ wl ∈ lits', wl.wPos < cb'.gates.length ∧ wl.wNeg < cb'.gates.length ∧ wl.wStar < cb'.gates.length) ∧
    (∀ A' x' w, w < cb.gates.length → cb'.evalAt A' x' w = cb.evalAt A' x' w) := by
  induction vars generalizing cb with
  | nil =>
      exact ⟨rfl, Nat.le_refl _, by simp, hv, rfl, fun _ hm => (nomatch hm), fun _ _ _ _ => rfl⟩
  | cons v vs ih =>
      dsimp only [buildMergeWireList]
      rcases h1 : buildMergeWireLit cb wFalse piv wsL wsR v with ⟨c1, wl⟩
      have sp1 := buildMergeWireLit_bounds wFalse piv hv hfb hbL hbR v; rw [h1] at sp1; dsimp only at sp1
      rcases h2 : buildMergeWireList c1 wFalse piv wsL wsR vs with ⟨c2, rest⟩
      have sp2 := ih sp1.2.2.2.1 (by omega)
        (ldWireStep_inBounds_mono sp1.2.1 hbL) (ldWireStep_inBounds_mono sp1.2.1 hbR)
      rw [h2] at sp2; dsimp only at sp2
      dsimp only
      refine ⟨sp2.1.trans sp1.1, by omega, by simp only [List.length_cons]; omega, sp2.2.2.2.1,
        by simp [sp1.2.2.2.2.1, sp2.2.2.2.2.1], fun u hu => ?_, fun A' x' w hw => ?_⟩
      · rcases List.mem_cons.mp hu with rfl | hrest
        · exact ⟨Nat.lt_of_lt_of_le sp1.2.2.2.2.2.1 sp2.2.1,
            Nat.lt_of_lt_of_le sp1.2.2.2.2.2.2.1 sp2.2.1,
            Nat.lt_of_lt_of_le sp1.2.2.2.2.2.2.2.1 sp2.2.1⟩
        · exact sp2.2.2.2.2.2.1 u hrest
      · rw [sp2.2.2.2.2.2.2 A' x' w (by omega), sp1.2.2.2.2.2.2.2.2 A' x' w hw]

private theorem buildMergeWireList_spec {cb : CBState} {wFalse piv : Nat}
    {wsL wsR : LDWireStep} {stL stR : LDStepState} {dL dR : LDClause}
    (hv : cb.Valid) (hfb : wFalse < cb.gates.length)
    (hbL : wsL.InBounds cb.gates.length) (hbR : wsR.InBounds cb.gates.length)
    (hndL : (dL.map LDLit.var).Nodup) (hndR : (dR.map LDLit.var).Nodup)
    (hsubL : ∀ l ∈ dL, l.var ∈ wsL.lits.map LDWireLit.var)
    (hsubR : ∀ l ∈ dR, l.var ∈ wsR.lits.map LDWireLit.var)
    {A : Word → Bool} {x : Word}
    (hf_ev : cb.evalAt A x wFalse = false)
    (hrepL : wsL.Represents cb A x stL) (hrepR : wsR.Represents cb A x stR)
    (hcL : stL.core = some dL) (hcR : stR.core = some dR)
    (vars : List Nat) :
    let (cb', lits') := buildMergeWireList cb wFalse piv wsL wsR vars
    cb'.varCount = cb.varCount ∧
    cb.gates.length ≤ cb'.gates.length ∧
    cb'.gates.length ≤ cb.gates.length + 25 * vars.length ∧
    cb'.Valid ∧
    lits'.map LDWireLit.var = vars ∧
    (∀ wl ∈ lits', wl.wPos < cb'.gates.length ∧ wl.wNeg < cb'.gates.length ∧ wl.wStar < cb'.gates.length) ∧
    (∀ A' x' w, w < cb.gates.length → cb'.evalAt A' x' w = cb.evalAt A' x' w) ∧
    (∀ wl ∈ lits',
      cb'.evalAt A x wl.wPos = decide (⟨wl.var, .pos⟩ ∈ ldMergeClauses dL dR piv) ∧
      cb'.evalAt A x wl.wNeg = decide (⟨wl.var, .neg⟩ ∈ ldMergeClauses dL dR piv) ∧
      cb'.evalAt A x wl.wStar = decide (⟨wl.var, .star⟩ ∈ ldMergeClauses dL dR piv)) := by
  induction vars generalizing cb with
  | nil =>
      exact ⟨rfl, Nat.le_refl _, by simp, hv, rfl, fun _ hm => (nomatch hm),
        fun _ _ _ _ => rfl, fun _ hm => (nomatch hm)⟩
  | cons v vs ih =>
      dsimp only [buildMergeWireList]
      rcases h1 : buildMergeWireLit cb wFalse piv wsL wsR v with ⟨c1, wl⟩
      have sp1 := buildMergeWireLit_spec wFalse piv hv hfb hbL hbR hndL hndR hsubL hsubR
        hf_ev hrepL hrepR hcL hcR v
      rw [h1] at sp1; dsimp only at sp1
      rcases h2 : buildMergeWireList c1 wFalse piv wsL wsR vs with ⟨c2, rest⟩
      have hm1 := sp1.2.2.2.2.2.2.2.2.1 A x
      have sp2 := ih sp1.2.2.2.1 (by omega)
        (ldWireStep_inBounds_mono sp1.2.1 hbL) (ldWireStep_inBounds_mono sp1.2.1 hbR)
        ((hm1 wFalse hfb).trans hf_ev)
        (ldWireStep_represents_mono hbL hm1 hrepL)
        (ldWireStep_represents_mono hbR hm1 hrepR)
      rw [h2] at sp2; dsimp only at sp2
      dsimp only
      refine ⟨sp2.1.trans sp1.1, by omega, by simp only [List.length_cons]; omega, sp2.2.2.2.1,
        by simp [sp1.2.2.2.2.1, sp2.2.2.2.2.1], fun u hu => ?_, fun A' x' w hw => ?_, fun u hu => ?_⟩
      · rcases List.mem_cons.mp hu with rfl | hrest
        · exact ⟨Nat.lt_of_lt_of_le sp1.2.2.2.2.2.1 sp2.2.1,
            Nat.lt_of_lt_of_le sp1.2.2.2.2.2.2.1 sp2.2.1,
            Nat.lt_of_lt_of_le sp1.2.2.2.2.2.2.2.1 sp2.2.1⟩
        · exact sp2.2.2.2.2.2.1 u hrest
      · rw [sp2.2.2.2.2.2.2.1 A' x' w (by omega), sp1.2.2.2.2.2.2.2.2.1 A' x' w hw]
      · rcases List.mem_cons.mp hu with rfl | hrest
        · have he1 := sp1.2.2.2.2.2.2.2.2.2
          rw [sp1.2.2.2.2.1]
          refine ⟨(sp2.2.2.2.2.2.2.1 A x _ sp1.2.2.2.2.2.1).trans he1.1,
            (sp2.2.2.2.2.2.2.1 A x _ sp1.2.2.2.2.2.2.1).trans he1.2.1,
            (sp2.2.2.2.2.2.2.1 A x _ sp1.2.2.2.2.2.2.2.1).trans he1.2.2⟩
        · exact sp2.2.2.2.2.2.2.2 u hrest

private theorem muxWireLitList_spec {cb : CBState} (wFalse cond : Nat)
    {wsT wsF : LDWireStep} (hv : cb.Valid) (hfb : wFalse < cb.gates.length)
    (hc : cond < cb.gates.length)
    (hbT : wsT.InBounds cb.gates.length) (hbF : wsF.InBounds cb.gates.length)
    (vars : List Nat) :
    let (cb', lits') := muxWireLitList cb wFalse cond wsT wsF vars
    cb'.varCount = cb.varCount ∧
    cb.gates.length ≤ cb'.gates.length ∧
    cb'.gates.length ≤ cb.gates.length + 21 * vars.length ∧
    cb'.Valid ∧
    lits'.map LDWireLit.var = vars ∧
    (∀ wl ∈ lits', wl.wPos < cb'.gates.length ∧ wl.wNeg < cb'.gates.length ∧ wl.wStar < cb'.gates.length) ∧
    (∀ A x w, w < cb.gates.length → cb'.evalAt A x w = cb.evalAt A x w) ∧
    (∀ A x, ∀ wl ∈ lits',
      let (tP, tN, tS) := wsT.lookupWires wFalse wl.var
      let (fP, fN, fS) := wsF.lookupWires wFalse wl.var
      cb'.evalAt A x wl.wPos = (if cb.evalAt A x cond then cb.evalAt A x tP else cb.evalAt A x fP) ∧
      cb'.evalAt A x wl.wNeg = (if cb.evalAt A x cond then cb.evalAt A x tN else cb.evalAt A x fN) ∧
      cb'.evalAt A x wl.wStar = (if cb.evalAt A x cond then cb.evalAt A x tS else cb.evalAt A x fS)) := by
  induction vars generalizing cb with
  | nil =>
      exact ⟨rfl, Nat.le_refl _, by simp, hv, rfl, fun _ hm => (nomatch hm),
        fun _ _ _ _ => rfl, fun _ _ _ hm => (nomatch hm)⟩
  | cons v vs ih =>
      dsimp only [muxWireLitList]
      have hT := ldWireStep_lookupWires_bounds hbT hfb v
      have hF := ldWireStep_lookupWires_bounds hbF hfb v
      rcases hpT : wsT.lookupWires wFalse v with ⟨tP, tN, tS⟩
      rcases hpF : wsF.lookupWires wFalse v with ⟨fP, fN, fS⟩
      rw [hpT] at hT; rw [hpF] at hF; dsimp only at hT hF
      rcases h1 : cb.mkIte cond tP fP with ⟨c1, wP⟩
      have sp1 := cbState_mkIte_spec cb cond tP fP hv hc hT.1 hF.1; rw [h1] at sp1; dsimp only at sp1
      rcases h2 : c1.mkIte cond tN fN with ⟨c2, wN⟩
      have sp2 := cbState_mkIte_spec c1 cond tN fN sp1.2.2.2.1 (by omega) (by omega) (by omega)
      rw [h2] at sp2; dsimp only at sp2
      rcases h3 : c2.mkIte cond tS fS with ⟨c3, wS⟩
      have sp3 := cbState_mkIte_spec c2 cond tS fS sp2.2.2.2.1 (by omega) (by omega) (by omega)
      rw [h3] at sp3; dsimp only at sp3
      rcases h4 : muxWireLitList c3 wFalse cond wsT wsF vs with ⟨c4, rest⟩
      have sp4 := ih sp3.2.2.2.1 (by omega) (by omega)
        (ldWireStep_inBounds_mono (by omega) hbT) (ldWireStep_inBounds_mono (by omega) hbF)
      rw [h4] at sp4; dsimp only at sp4
      dsimp only
      have hm3 : ∀ A x w, w < cb.gates.length → c3.evalAt A x w = cb.evalAt A x w := by
        intro A x w hw
        rw [sp3.2.2.2.2.2.1 A x w (by omega), sp2.2.2.2.2.2.1 A x w (by omega),
          sp1.2.2.2.2.2.1 A x w hw]
      refine ⟨sp4.1.trans (sp3.1.trans (sp2.1.trans sp1.1)), by omega,
        by simp only [List.length_cons]; omega, sp4.2.2.2.1,
        by simp [sp4.2.2.2.2.1], fun u hu => ?_, fun A x w hw => ?_, fun A x u hu => ?_⟩
      · rcases List.mem_cons.mp hu with rfl | hrest
        · dsimp only; exact ⟨by omega, by omega, by omega⟩
        · exact sp4.2.2.2.2.2.1 u hrest
      · rw [sp4.2.2.2.2.2.2.1 A x w (by omega), hm3 A x w hw]
      · rcases List.mem_cons.mp hu with rfl | hrest
        · dsimp only
          rw [hpT, hpF]
          refine ⟨?_, ?_, ?_⟩
          · rw [sp4.2.2.2.2.2.2.1 A x wP (by omega), sp3.2.2.2.2.2.1 A x wP (by omega),
              sp2.2.2.2.2.2.1 A x wP sp1.2.2.2.2.1, sp1.2.2.2.2.2.2 A x]
          · rw [sp4.2.2.2.2.2.2.1 A x wN (by omega), sp3.2.2.2.2.2.1 A x wN sp2.2.2.2.2.1,
              sp2.2.2.2.2.2.2 A x, sp1.2.2.2.2.2.1 A x cond hc,
              sp1.2.2.2.2.2.1 A x tN hT.2.1, sp1.2.2.2.2.2.1 A x fN hF.2.1]
          · rw [sp4.2.2.2.2.2.2.1 A x wS sp3.2.2.2.2.1, sp3.2.2.2.2.2.2 A x,
              sp2.2.2.2.2.2.1 A x cond (by omega), sp1.2.2.2.2.2.1 A x cond hc,
              sp2.2.2.2.2.2.1 A x tS (by omega), sp1.2.2.2.2.2.1 A x tS hT.2.2,
              sp2.2.2.2.2.2.1 A x fS (by omega), sp1.2.2.2.2.2.1 A x fS hF.2.2]
        · have hs4 := sp4.2.2.2.2.2.2.2 A x u hrest
          have hT' := ldWireStep_lookupWires_bounds hbT hfb u.var
          have hF' := ldWireStep_lookupWires_bounds hbF hfb u.var
          rcases hpT' : wsT.lookupWires wFalse u.var with ⟨tp', tn', ts'⟩
          rcases hpF' : wsF.lookupWires wFalse u.var with ⟨fp', fn', fs'⟩
          rw [hpT'] at hT' hs4; rw [hpF'] at hF' hs4; dsimp only at hT' hF' hs4 ⊢
          rw [hm3 A x cond hc, hm3 A x tp' hT'.1, hm3 A x fp' hF'.1,
            hm3 A x tn' hT'.2.1, hm3 A x fn' hF'.2.1,
            hm3 A x ts' hT'.2.2, hm3 A x fs' hF'.2.2] at hs4
          exact hs4

private theorem stepRestrictLDWire_axiom_spec {P : Prefix} {cb : CBState}
    {wFalse v₀ wV₀ : Nat} {wsAcc : List LDWireStep} {c : QClause} {prev : LDWireStep}
    {prevSt : LDStepState}
    (hv : cb.Valid) (hfb : wFalse < cb.gates.length) (hwv : wV₀ < cb.gates.length)
    (hbPrev : prev.InBounds cb.gates.length)
    {A : Word → Bool} {x : Word} {b : Bool}
    (hf_ev : cb.evalAt A x wFalse = false) (hv₀_ev : cb.evalAt A x wV₀ = b)
    (hrepPrev : prev.Represents cb A x prevSt)
    (hsubPrev : ∀ d, prevSt.core = some d → ∀ l ∈ d, l.var ∈ prev.lits.map LDWireLit.var) :
    let (cb', ws') := stepRestrictLDWire P wFalse v₀ wV₀ cb wsAcc (.axiomClause c) prev
    let sk' := stepRestrictLDState P v₀ b [] (.axiomClause c) prevSt
    cb'.varCount = cb.varCount ∧
    cb.gates.length ≤ cb'.gates.length ∧
    cb'.gates.length ≤ cb.gates.length + 13 ∧
    cb'.Valid ∧
    ws'.InBounds cb'.gates.length ∧
    ws'.lits.map LDWireLit.var = prev.lits.map LDWireLit.var ∧
    (∀ A' x' w, w < cb.gates.length → cb'.evalAt A' x' w = cb.evalAt A' x' w) ∧
    ws'.Represents cb' A x sk' := by
  dsimp only [stepRestrictLDWire, stepRestrictLDState]
  have hlu := ldWireStep_lookupWires_spec hbPrev hfb hf_ev hrepPrev hsubPrev v₀
  rcases hplu : prev.lookupWires wFalse v₀ with ⟨vp, vn, vs⟩
  rw [hplu] at hlu; dsimp only at hlu
  rcases h1 : cb.mkAnd wV₀ vp with ⟨c1, satP⟩
  have sp1 := cbState_mkAnd_spec cb wV₀ vp hv hwv hlu.1; rw [h1] at sp1; dsimp only at sp1
  rcases h2 : c1.mkNot wV₀ with ⟨c2, notV₀⟩
  have sp2 := cbState_mkNot_spec c1 wV₀ sp1.2.2.2.1 (by omega); rw [h2] at sp2; dsimp only at sp2
  rcases h3 : c2.mkAnd notV₀ vn with ⟨c3, satN⟩
  have sp3 := cbState_mkAnd_spec c2 notV₀ vn sp2.2.2.2.1 sp2.2.2.2.2.1 (by omega)
  rw [h3] at sp3; dsimp only at sp3
  rcases h4 : c3.mkOr satP satN with ⟨c4, satPN⟩
  have sp4 := cbState_mkOr_spec c3 satP satN sp3.2.2.2.1 (by omega) sp3.2.2.2.2.1
  rw [h4] at sp4; dsimp only at sp4
  rcases h5 : c4.mkOr satPN vs with ⟨c5, satAny⟩
  have sp5 := cbState_mkOr_spec c4 satPN vs sp4.2.2.2.1 sp4.2.2.2.2.1 (by omega)
  rw [h5] at sp5; dsimp only at sp5
  rcases h6 : c5.mkNot satAny with ⟨c6, notSat⟩
  have sp6 := cbState_mkNot_spec c5 satAny sp5.2.2.2.1 sp5.2.2.2.2.1
  rw [h6] at sp6; dsimp only at sp6
  rcases h7 : c6.mkAnd prev.wActive notSat with ⟨c7, wAct⟩
  have sp7 := cbState_mkAnd_spec c6 prev.wActive notSat sp6.2.2.2.1
    (Nat.lt_of_lt_of_le hbPrev.1 (by omega)) sp6.2.2.2.2.1
  rw [h7] at sp7; dsimp only at sp7
  dsimp only
  have hvc : c7.varCount = cb.varCount :=
    sp7.1.trans (sp6.1.trans (sp5.1.trans (sp4.1.trans (sp3.1.trans (sp2.1.trans sp1.1)))))
  have hm7 : ∀ A' x' w, w < cb.gates.length → c7.evalAt A' x' w = cb.evalAt A' x' w := by
    intro A' x' w hw
    rw [sp7.2.2.2.2.2.1 A' x' w (by omega), sp6.2.2.2.2.2.1 A' x' w (by omega),
      sp5.2.2.2.2.2.1 A' x' w (by omega), sp4.2.2.2.2.2.1 A' x' w (by omega),
      sp3.2.2.2.2.2.1 A' x' w (by omega), sp2.2.2.2.2.2.1 A' x' w (by omega),
      sp1.2.2.2.2.2.1 A' x' w hw]
  have hb7 : LDWireStep.InBounds c7.gates.length
      ⟨wAct, wFalse, wFalse, prev.lits.map (restrictWireLitAxiom wFalse v₀)⟩ := by
    dsimp only [LDWireStep.InBounds]
    refine ⟨sp7.2.2.2.2.1, by omega, by omega, fun wl hwl => ?_⟩
    rcases List.mem_map.mp hwl with ⟨wl0, hwl0, rfl⟩
    dsimp only [restrictWireLitAxiom]
    split_ifs
    · dsimp only; exact ⟨by omega, by omega, by omega⟩
    · have hb0 := hbPrev.2.2.2 wl0 hwl0
      exact ⟨by omega, by omega, by omega⟩
  have hmap : (prev.lits.map (restrictWireLitAxiom wFalse v₀)).map LDWireLit.var =
      prev.lits.map LDWireLit.var := by
    simp only [List.map_map, Function.comp_def]
    congr 1; funext wl; dsimp only [restrictWireLitAxiom]; split_ifs <;> rfl
  refine ⟨hvc, by omega, by omega, sp7.2.2.2.1, hb7, hmap, hm7, ?_⟩
  have hfb_ev : c7.evalAt A x wFalse = false := (hm7 A x wFalse hfb).trans hf_ev
  have hsatP_ev : c1.evalAt A x satP = (b && cb.evalAt A x vp) := by
    rw [sp1.2.2.2.2.2.2 A x, hv₀_ev]
  have hsatN_ev : c3.evalAt A x satN = ((!b) && cb.evalAt A x vn) := by
    rw [sp3.2.2.2.2.2.2 A x, sp2.2.2.2.2.2.2 A x, sp1.2.2.2.2.2.1 A x wV₀ hwv, hv₀_ev,
      sp2.2.2.2.2.2.1 A x vn (by omega), sp1.2.2.2.2.2.1 A x vn hlu.2.1]
  have hsatPN_ev : c4.evalAt A x satPN =
      ((b && cb.evalAt A x vp) || ((!b) && cb.evalAt A x vn)) := by
    rw [sp4.2.2.2.2.2.2 A x, sp3.2.2.2.2.2.1 A x satP (by omega), sp2.2.2.2.2.2.1 A x satP sp1.2.2.2.2.1,
      hsatP_ev, hsatN_ev]
  have hsatAny_ev : c5.evalAt A x satAny =
      (((b && cb.evalAt A x vp) || ((!b) && cb.evalAt A x vn)) || cb.evalAt A x vs) := by
    rw [sp5.2.2.2.2.2.2 A x, hsatPN_ev, sp4.2.2.2.2.2.1 A x vs (by omega),
      sp3.2.2.2.2.2.1 A x vs (by omega), sp2.2.2.2.2.2.1 A x vs (by omega),
      sp1.2.2.2.2.2.1 A x vs hlu.2.2.1]
  have hact_ev : c7.evalAt A x wAct =
      (cb.evalAt A x prev.wActive &&
        !(((b && cb.evalAt A x vp) || ((!b) && cb.evalAt A x vn)) || cb.evalAt A x vs)) := by
    have hpa : prev.wActive < cb.gates.length := hbPrev.1
    have hpa1 : prev.wActive < c1.gates.length := Nat.lt_of_lt_of_le hpa sp1.2.1
    have hpa2 : prev.wActive < c2.gates.length := Nat.lt_of_lt_of_le hpa1 sp2.2.1
    have hpa3 : prev.wActive < c3.gates.length := Nat.lt_of_lt_of_le hpa2 sp3.2.1
    have hpa4 : prev.wActive < c4.gates.length := Nat.lt_of_lt_of_le hpa3 sp4.2.1
    have hpa5 : prev.wActive < c5.gates.length := Nat.lt_of_lt_of_le hpa4 sp5.2.1
    have hm6 : c6.evalAt A x prev.wActive = cb.evalAt A x prev.wActive := by
      rw [sp6.2.2.2.2.2.1 A x prev.wActive hpa5, sp5.2.2.2.2.2.1 A x prev.wActive hpa4,
        sp4.2.2.2.2.2.1 A x prev.wActive hpa3, sp3.2.2.2.2.2.1 A x prev.wActive hpa2,
        sp2.2.2.2.2.2.1 A x prev.wActive hpa1,
        sp1.2.2.2.2.2.1 A x prev.wActive hpa]
    rw [sp7.2.2.2.2.2.2 A x, hm6, sp6.2.2.2.2.2.2 A x, hsatAny_ev]
  cases hcPrev : prevSt.core with
  | none =>
      refine ⟨by rw [hact_ev, hrepPrev.1, hcPrev]; rfl,
        hfb_ev, hfb_ev, fun _ _ d hd => by cases hd⟩
  | some dPrev =>
      have hlu_d := hlu.2.2.2 dPrev hcPrev
      have hany_eq : dPrev.any (fun l => decide (l.var = v₀) && ldLitSat b l) =
          (((b && decide (⟨v₀, .pos⟩ ∈ dPrev)) ||
            ((!b) && decide (⟨v₀, .neg⟩ ∈ dPrev))) ||
            decide (⟨v₀, .star⟩ ∈ dPrev)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨l, hl, hlv, hls⟩
          cases l with | mk lv lp =>
          dsimp only at hlv; subst hlv
          cases lp with
          | pos => exact Or.inl (Or.inl ⟨by simpa [ldLitSat] using hls, hl⟩)
          | neg => exact Or.inl (Or.inr ⟨by simpa [ldLitSat] using hls, hl⟩)
          | star => exact Or.inr hl
        · rintro ((⟨hb, hp⟩ | ⟨hb, hn⟩) | hs)
          · exact ⟨⟨v₀, .pos⟩, hp, rfl, by simpa [ldLitSat] using hb⟩
          · exact ⟨⟨v₀, .neg⟩, hn, rfl, by simpa [ldLitSat] using hb⟩
          · exact ⟨⟨v₀, .star⟩, hs, rfl, rfl⟩
      rw [hlu_d.1, hlu_d.2.1, hlu_d.2.2, ← hany_eq] at hact_ev
      dsimp only
      by_cases hsat : dPrev.any (fun l => decide (l.var = v₀) && ldLitSat b l) = true
      · split_ifs
        refine ⟨by rw [hact_ev, hsat]; simp, hfb_ev, hfb_ev, fun _ _ d hd => by cases hd⟩
      · have hsat_f : dPrev.any (fun l => decide (l.var = v₀) && ldLitSat b l) = false :=
          Bool.eq_false_iff.mpr hsat
        split_ifs
        refine ⟨by rw [hact_ev, hsat_f, hrepPrev.1, hcPrev]; rfl, hfb_ev, hfb_ev, fun wl hwl d hd => ?_⟩
        injection hd with hd_eq; subst hd_eq
        rcases List.mem_map.mp hwl with ⟨wl0, hwl0, rfl⟩
        have hr0 := hrepPrev.2.2.2 wl0 hwl0 dPrev hcPrev
        have hb0 := hbPrev.2.2.2 wl0 hwl0
        dsimp only [restrictWireLitAxiom]
        by_cases hveq : wl0.var = v₀
        · split_ifs; dsimp only
          have hnin : ∀ pol, ⟨wl0.var, pol⟩ ∉ dPrev.filter (fun l => l.var != v₀) := fun pol hm => by
            have := (List.mem_filter.mp hm).2; simp [hveq] at this
          simp [hfb_ev, hnin .pos, hnin .neg, hnin .star]
        · split_ifs
          have hmem_iff : ∀ pol,
              (⟨wl0.var, pol⟩ ∈ dPrev.filter (fun l => l.var != v₀) ↔ ⟨wl0.var, pol⟩ ∈ dPrev) := by
            intro pol; simp [List.mem_filter, bne_iff_ne, hveq]
          rw [hm7 A x wl0.wPos hb0.1, hm7 A x wl0.wNeg hb0.2.1, hm7 A x wl0.wStar hb0.2.2,
            hr0.1, hr0.2.1, hr0.2.2]
          simp [hmem_iff .pos, hmem_iff .neg, hmem_iff .star]

private theorem stepRestrictLDWire_univRed_spec {P : Prefix} {cb : CBState}
    {wFalse v₀ wV₀ : Nat} {wsAcc : List LDWireStep} {stAcc : List LDStepState}
    {u₀ idx : Nat} {qc : LDClause} {prev : LDWireStep} {prevSt : LDStepState}
    (hv : cb.Valid) (hfb : wFalse < cb.gates.length)
    (hlen : wsAcc.length = stAcc.length)
    (hbAcc : ∀ j (hj : j < wsAcc.length), (wsAcc[j]'hj).InBounds cb.gates.length)
    {A : Word → Bool} {x : Word} {b : Bool}
    (hf_ev : cb.evalAt A x wFalse = false)
    (hrepAcc : ∀ j (hj : j < wsAcc.length),
      (wsAcc[j]'hj).Represents cb A x (stAcc[j]'(hlen ▸ hj))) :
    let (cb', ws') := stepRestrictLDWire P wFalse v₀ wV₀ cb wsAcc (.univRed u₀ idx qc) prev
    let sk' := stepRestrictLDState P v₀ b stAcc (.univRed u₀ idx qc) prevSt
    cb'.varCount = cb.varCount ∧
    cb.gates.length ≤ cb'.gates.length ∧
    cb'.gates.length ≤ cb.gates.length + 1 ∧
    cb'.Valid ∧
    ws'.InBounds cb'.gates.length ∧
    (∀ A' x' w, w < cb.gates.length → cb'.evalAt A' x' w = cb.evalAt A' x' w) ∧
    ws'.Represents cb' A x sk' ∧
    (∀ hidx : idx < wsAcc.length, ws'.lits.map LDWireLit.var = (wsAcc[idx]'hidx).lits.map LDWireLit.var) := by
  dsimp only [stepRestrictLDWire, stepRestrictLDState]
  by_cases hidx : idx < wsAcc.length
  · have hidx_st : idx < stAcc.length := hlen ▸ hidx
    rw [List.getElem?_eq_getElem hidx, List.getElem?_eq_getElem hidx_st]
    dsimp only [Option.bind_some]
    set ws₀ := wsAcc[idx]'hidx
    set st₀ := stAcc[idx]'hidx_st
    have hb₀ := hbAcc idx hidx
    have hr₀ := hrepAcc idx hidx
    have hb' : LDWireStep.InBounds cb.gates.length
        ⟨ws₀.wActive, wFalse, wFalse, ws₀.lits.map (restrictWireLitUniv P wFalse u₀)⟩ := by
      refine ⟨hb₀.1, hfb, hfb, fun wl hwl => ?_⟩
      rcases List.mem_map.mp hwl with ⟨wl0, hwl0, rfl⟩
      dsimp only [restrictWireLitUniv]
      split_ifs
      · exact hb₀.2.2.2 wl0 hwl0
      · exact ⟨hfb, hfb, hfb⟩
    have hmap : ∀ h : idx < wsAcc.length,
        (ws₀.lits.map (restrictWireLitUniv P wFalse u₀)).map LDWireLit.var =
          (wsAcc[idx]'h).lits.map LDWireLit.var := by
      intro _
      simp only [List.map_map, Function.comp_def]
      congr 1; funext wl; dsimp only [restrictWireLitUniv]; split_ifs <;> rfl
    refine ⟨rfl, Nat.le_refl _, by omega, hv, hb', fun _ _ _ _ => rfl, ?_, hmap⟩
    cases hc₀ : st₀.core with
    | none =>
        refine ⟨by rw [hr₀.1, hc₀], hf_ev, hf_ev, fun _ _ d hd => by cases hd⟩
    | some d₀ =>
        refine ⟨by rw [hr₀.1, hc₀]; rfl, hf_ev, hf_ev, fun wl hwl d hd => ?_⟩
        injection hd with hd_eq; subst hd_eq
        rcases List.mem_map.mp hwl with ⟨wl0, hwl0, rfl⟩
        have hrr := hr₀.2.2.2 wl0 hwl0 d₀ hc₀
        dsimp only [restrictWireLitUniv]
        by_cases hdrop : (isUnivVar P wl0.var && decide (levelOf P u₀ ≤ levelOf P wl0.var)) = true
        · have hneg : (!(isUnivVar P wl0.var && decide (levelOf P u₀ ≤ levelOf P wl0.var))) = false := by
            simp [hdrop]
          simp only [hneg, Bool.false_eq_true, ↓reduceIte]
          have hnin : ∀ pol, ⟨wl0.var, pol⟩ ∉ d₀.filter (fun l =>
              !(isUnivVar P l.var && decide (levelOf P u₀ ≤ levelOf P l.var))) := fun pol hm => by
            have := (List.mem_filter.mp hm).2; simp [hdrop] at this
          refine ⟨?_, ?_, ?_⟩
          · rw [decide_eq_false (hnin .pos)]; exact hf_ev
          · rw [decide_eq_false (hnin .neg)]; exact hf_ev
          · rw [decide_eq_false (hnin .star)]; exact hf_ev
        · have hdrop_f : (isUnivVar P wl0.var && decide (levelOf P u₀ ≤ levelOf P wl0.var)) = false :=
            Bool.eq_false_iff.mpr hdrop
          have hkeep : (!(isUnivVar P wl0.var && decide (levelOf P u₀ ≤ levelOf P wl0.var))) = true := by
            simp [hdrop_f]
          simp only [hkeep, ↓reduceIte]
          have hmf : ∀ pol, (⟨wl0.var, pol⟩ ∈ d₀.filter (fun l =>
              !(isUnivVar P l.var && decide (levelOf P u₀ ≤ levelOf P l.var))) ↔
              ⟨wl0.var, pol⟩ ∈ d₀) := by
            intro pol
            exact ⟨fun h => (List.mem_filter.mp h).1,
              fun h => List.mem_filter.mpr ⟨h, by simp [hdrop_f]⟩⟩
          refine ⟨?_, ?_, ?_⟩
          · rw [decide_eq_decide.mpr (hmf .pos)]; exact hrr.1
          · rw [decide_eq_decide.mpr (hmf .neg)]; exact hrr.2.1
          · rw [decide_eq_decide.mpr (hmf .star)]; exact hrr.2.2
  · have hidx_st : ¬ idx < stAcc.length := by omega
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hidx), List.getElem?_eq_none (Nat.le_of_not_lt hidx_st)]
    dsimp only [Option.bind_none]
    exact ⟨rfl, Nat.le_refl _, by omega, hv, ⟨hfb, hfb, hfb, fun _ hm => (nomatch hm)⟩,
      fun _ _ _ _ => rfl, ⟨hf_ev, hf_ev, hf_ev, fun _ hm => (nomatch hm)⟩,
      fun h => absurd h hidx⟩

/-- Wire-index bounds for `LDResolveWirePrep` relative to `len`. -/
def LDResolveWirePrep.InBounds (len : Nat) (pr : LDResolveWirePrep) : Prop :=
  pr.lockAct < len ∧ pr.pivAct < len ∧ pr.useLeft < len ∧ pr.useRight < len ∧ pr.doMerge < len ∧
  (∀ wl ∈ pr.litsLock, wl.wPos < len ∧ wl.wNeg < len ∧ wl.wStar < len) ∧
  (∀ wl ∈ pr.litsPiv, wl.wPos < len ∧ wl.wNeg < len ∧ wl.wStar < len) ∧
  (∀ wl ∈ pr.litsMerge, wl.wPos < len ∧ wl.wNeg < len ∧ wl.wStar < len)

private theorem ldWireResolvePrepare_spec {cb : CBState} (wFalse piv wV₀ : Nat)
    {wsL wsR prev : LDWireStep} {vars : List Nat}
    (hv : cb.Valid) (hfb : wFalse < cb.gates.length) (hwv : wV₀ < cb.gates.length)
    (hbL : wsL.InBounds cb.gates.length) (hbR : wsR.InBounds cb.gates.length)
    (hbPrev : prev.InBounds cb.gates.length)
    {A : Word → Bool} {x : Word} {stL stR : LDStepState}
    (hf_ev : cb.evalAt A x wFalse = false)
    (hrepL : wsL.Represents cb A x stL) (hrepR : wsR.Represents cb A x stR) :
    let (cb', pr) := ldWireResolvePrepare cb wFalse piv wV₀ wsL wsR prev vars
    cb'.varCount = cb.varCount ∧
    cb.gates.length ≤ cb'.gates.length ∧
    cb'.gates.length ≤ cb.gates.length + (67 * vars.length + 23) ∧
    cb'.Valid ∧
    pr.InBounds cb'.gates.length ∧
    pr.litsLock.map LDWireLit.var = vars ∧
    pr.litsPiv.map LDWireLit.var = vars ∧
    pr.litsMerge.map LDWireLit.var = vars ∧
    (∀ A' x' w, w < cb.gates.length → cb'.evalAt A' x' w = cb.evalAt A' x' w) ∧
    (let bL := cb.evalAt A x wsL.wActive
     let bR := cb.evalAt A x wsR.wActive
     let bDir := cb.evalAt A x prev.wLockDir
     let bV₀ := cb.evalAt A x wV₀
     let bPL := cb.evalAt A x (wsL.lookupWires wFalse piv).1
     let bNR := cb.evalAt A x (wsR.lookupWires wFalse piv).2.1
     cb'.evalAt A x pr.lockAct = (if bDir then bR else bL) ∧
     cb'.evalAt A x pr.pivAct = (if bV₀ then bR else bL) ∧
     cb'.evalAt A x pr.useLeft = (bL && !bPL) ∧
     cb'.evalAt A x pr.useRight = (bR && !(bL && !bPL) && !bNR) ∧
     cb'.evalAt A x pr.doMerge = (bL && bR && bPL && bNR) ∧
     (∀ wl ∈ pr.litsLock,
       let (rP, rN, rS) := wsR.lookupWires wFalse wl.var
       let (lP, lN, lS) := wsL.lookupWires wFalse wl.var
       cb'.evalAt A x wl.wPos = (if bDir then cb.evalAt A x rP else cb.evalAt A x lP) ∧
       cb'.evalAt A x wl.wNeg = (if bDir then cb.evalAt A x rN else cb.evalAt A x lN) ∧
       cb'.evalAt A x wl.wStar = (if bDir then cb.evalAt A x rS else cb.evalAt A x lS)) ∧
     (∀ wl ∈ pr.litsPiv,
       let (rP, rN, rS) := wsR.lookupWires wFalse wl.var
       let (lP, lN, lS) := wsL.lookupWires wFalse wl.var
       cb'.evalAt A x wl.wPos = (if bV₀ then cb.evalAt A x rP else cb.evalAt A x lP) ∧
       cb'.evalAt A x wl.wNeg = (if bV₀ then cb.evalAt A x rN else cb.evalAt A x lN) ∧
       cb'.evalAt A x wl.wStar = (if bV₀ then cb.evalAt A x rS else cb.evalAt A x lS)) ∧
     (∀ dL dR, stL.core = some dL → stR.core = some dR →
       (dL.map LDLit.var).Nodup → (dR.map LDLit.var).Nodup →
       (∀ l ∈ dL, l.var ∈ wsL.lits.map LDWireLit.var) →
       (∀ l ∈ dR, l.var ∈ wsR.lits.map LDWireLit.var) →
       ∀ wl ∈ pr.litsMerge,
         cb'.evalAt A x wl.wPos = decide (⟨wl.var, .pos⟩ ∈ ldMergeClauses dL dR piv) ∧
         cb'.evalAt A x wl.wNeg = decide (⟨wl.var, .neg⟩ ∈ ldMergeClauses dL dR piv) ∧
         cb'.evalAt A x wl.wStar = decide (⟨wl.var, .star⟩ ∈ ldMergeClauses dL dR piv))) := by
  dsimp only [ldWireResolvePrepare]
  rcases h1 : cb.mkIte prev.wLockDir wsR.wActive wsL.wActive with ⟨c1, lockAct⟩
  have sp1 := cbState_mkIte_spec cb prev.wLockDir wsR.wActive wsL.wActive hv hbPrev.2.2.1 hbR.1 hbL.1
  rw [h1] at sp1; dsimp only at sp1; have e1 := cbext sp1
  rcases h2 : muxWireLitList c1 wFalse prev.wLockDir wsR wsL vars with ⟨c2, litsLock⟩
  have sp2 := muxWireLitList_spec wFalse prev.wLockDir e1.valid (e1.lt hfb) (e1.lt hbPrev.2.2.1)
    (ldWireStep_inBounds_mono e1.le hbR) (ldWireStep_inBounds_mono e1.le hbL) vars
  rw [h2] at sp2; dsimp only at sp2; have e2 := cbext_m sp2; have e02 := e1 ▸c e2
  rcases h3 : c2.mkIte wV₀ wsR.wActive wsL.wActive with ⟨c3, pivAct⟩
  have sp3 := cbState_mkIte_spec c2 wV₀ wsR.wActive wsL.wActive e2.valid
    (e02.lt hwv) (e02.lt hbR.1) (e02.lt hbL.1)
  rw [h3] at sp3; dsimp only at sp3; have e3 := cbext sp3; have e03 := e02 ▸c e3
  rcases h4 : muxWireLitList c3 wFalse wV₀ wsR wsL vars with ⟨c4, litsPiv⟩
  have sp4 := muxWireLitList_spec wFalse wV₀ e3.valid (e03.lt hfb) (e03.lt hwv)
    (ldWireStep_inBounds_mono e03.le hbR) (ldWireStep_inBounds_mono e03.le hbL) vars
  rw [h4] at sp4; dsimp only at sp4; have e4 := cbext_m sp4; have e04 := e03 ▸c e4
  have hbPL := ldWireStep_lookupWires_bounds hbL hfb piv
  have hbNR := ldWireStep_lookupWires_bounds hbR hfb piv
  rcases hpL : wsL.lookupWires wFalse piv with ⟨pivPosL, pivNegL_u, pivStarL_u⟩
  rcases hpR : wsR.lookupWires wFalse piv with ⟨pivPosR_u, pivNegR, pivStarR_u⟩
  rw [hpL] at hbPL; rw [hpR] at hbNR; dsimp only at hbPL hbNR
  rcases h5 : c4.mkNot pivPosL with ⟨c5, notPivL⟩
  have sp5 := cbState_mkNot_spec c4 pivPosL e4.valid (e04.lt hbPL.1); rw [h5] at sp5; dsimp only at sp5
  have e5 := cbext sp5; have e05 := e04 ▸c e5
  rcases h6 : c5.mkNot pivNegR with ⟨c6, notPivR⟩
  have sp6 := cbState_mkNot_spec c5 pivNegR e5.valid (e05.lt hbNR.2.1); rw [h6] at sp6; dsimp only at sp6
  have e6 := cbext sp6; have e06 := e05 ▸c e6
  rcases h7 : c6.mkAnd wsL.wActive wsR.wActive with ⟨c7, bothAct⟩
  have sp7 := cbState_mkAnd_spec c6 wsL.wActive wsR.wActive e6.valid (e06.lt hbL.1) (e06.lt hbR.1)
  rw [h7] at sp7; dsimp only at sp7; have e7 := cbext sp7; have e47 := e5 ▸c e6 ▸c e7
  rcases h8 : c7.mkAnd wsL.wActive notPivL with ⟨c8, useLeft⟩
  have sp8 := cbState_mkAnd_spec c7 wsL.wActive notPivL e7.valid
    ((e06 ▸c e7).lt hbL.1) ((e6 ▸c e7).lt sp5.2.2.2.2.1)
  rw [h8] at sp8; dsimp only at sp8; have e8 := cbext sp8; have e48 := e47 ▸c e8; have e08 := e04 ▸c e48
  rcases h9 : c8.mkNot useLeft with ⟨c9, notUseLeft⟩
  have sp9 := cbState_mkNot_spec c8 useLeft e8.valid sp8.2.2.2.2.1; rw [h9] at sp9; dsimp only at sp9
  have e9 := cbext sp9
  rcases h10 : c9.mkAnd notUseLeft notPivR with ⟨c10, missR⟩
  have sp10 := cbState_mkAnd_spec c9 notUseLeft notPivR e9.valid sp9.2.2.2.2.1
    (((e7 ▸c e8) ▸c e9).lt sp6.2.2.2.2.1)
  rw [h10] at sp10; dsimp only at sp10; have e10 := cbext sp10; have e8_10 := e9 ▸c e10
  rcases h11 : c10.mkAnd wsR.wActive missR with ⟨c11, useRight⟩
  have sp11 := cbState_mkAnd_spec c10 wsR.wActive missR e10.valid ((e08 ▸c e8_10).lt hbR.1) sp10.2.2.2.2.1
  rw [h11] at sp11; dsimp only at sp11; have e11 := cbext sp11; have e8_11 := e8_10 ▸c e11
  rcases h12 : c11.mkAnd bothAct pivPosL with ⟨c12, doMerge0⟩
  have sp12 := cbState_mkAnd_spec c11 bothAct pivPosL e11.valid
    ((e8 ▸c e8_11).lt sp7.2.2.2.2.1) ((e08 ▸c e8_11).lt hbPL.1)
  rw [h12] at sp12; dsimp only at sp12; have e12 := cbext sp12; have e8_12 := e8_11 ▸c e12
  rcases h13 : c12.mkAnd doMerge0 pivNegR with ⟨c13, doMerge⟩
  have sp13 := cbState_mkAnd_spec c12 doMerge0 pivNegR e12.valid sp12.2.2.2.2.1
    ((e08 ▸c e8_12).lt hbNR.2.1)
  rw [h13] at sp13; dsimp only at sp13; have e13 := cbext sp13; have e8_13 := e8_12 ▸c e13
  have e4_13 := e48 ▸c e8_13; have e0_13 := e04 ▸c e4_13
  rcases h14 : buildMergeWireList c13 wFalse piv wsL wsR vars with ⟨c14, litsMerge⟩
  have sp14 := buildMergeWireList_bounds wFalse piv e13.valid (e0_13.lt hfb)
    (ldWireStep_inBounds_mono e0_13.le hbL) (ldWireStep_inBounds_mono e0_13.le hbR) vars
  rw [h14] at sp14; dsimp only at sp14
  have e14 : CBExt c13 c14 := ⟨sp14.1, sp14.2.1, sp14.2.2.2.1, sp14.2.2.2.2.2.2⟩
  have e8_14 := e8_13 ▸c e14; have e4_14 := e48 ▸c e8_14; have e3_14 := e4 ▸c e4_14
  have e2_14 := e3 ▸c e3_14; have e1_14 := e2 ▸c e2_14; have e0_14 := e1 ▸c e1_14
  dsimp only
  have hpr_ib : LDResolveWirePrep.InBounds c14.gates.length
      ⟨lockAct, litsLock, pivAct, litsPiv, useLeft, useRight, doMerge, litsMerge⟩ := by
    refine ⟨e1_14.lt sp1.2.2.2.2.1, e3_14.lt sp3.2.2.2.2.1, e8_14.lt sp8.2.2.2.2.1,
      (e12 ▸c e13 ▸c e14).lt sp11.2.2.2.2.1, e14.lt sp13.2.2.2.2.1, ?_, ?_, sp14.2.2.2.2.2.1⟩
    · intro wl hwl; have h := sp2.2.2.2.2.2.1 wl hwl; exact ⟨e2_14.lt h.1, e2_14.lt h.2.1, e2_14.lt h.2.2⟩
    · intro wl hwl; have h := sp4.2.2.2.2.2.1 wl hwl; exact ⟨e4_14.lt h.1, e4_14.lt h.2.1, e4_14.lt h.2.2⟩
  refine ⟨e0_14.vc, e0_14.le, by omega, e0_14.valid, hpr_ib, sp2.2.2.2.2.1, sp4.2.2.2.2.1,
    sp14.2.2.2.2.1, e0_14.pres, ?_⟩
  have hLockAct : c14.evalAt A x lockAct =
      if cb.evalAt A x prev.wLockDir then cb.evalAt A x wsR.wActive else cb.evalAt A x wsL.wActive := by
    rw [e1_14.pres A x lockAct sp1.2.2.2.2.1, sp1.2.2.2.2.2.2 A x]
  have hPivAct : c14.evalAt A x pivAct =
      if cb.evalAt A x wV₀ then cb.evalAt A x wsR.wActive else cb.evalAt A x wsL.wActive := by
    rw [e3_14.pres A x pivAct sp3.2.2.2.2.1, sp3.2.2.2.2.2.2 A x,
      e02.pres A x wV₀ hwv, e02.pres A x wsR.wActive hbR.1, e02.pres A x wsL.wActive hbL.1]
  have hUseLeft : c14.evalAt A x useLeft = (cb.evalAt A x wsL.wActive && !cb.evalAt A x pivPosL) := by
    rw [e8_14.pres A x useLeft sp8.2.2.2.2.1, sp8.2.2.2.2.2.2 A x,
      (e5 ▸c e6 ▸c e7).pres A x wsL.wActive (e04.lt hbL.1), e04.pres A x wsL.wActive hbL.1,
      (e6 ▸c e7).pres A x notPivL sp5.2.2.2.2.1, sp5.2.2.2.2.2.2 A x, e04.pres A x pivPosL hbPL.1]
  have hUseRight : c14.evalAt A x useRight =
      (cb.evalAt A x wsR.wActive && !(cb.evalAt A x wsL.wActive && !cb.evalAt A x pivPosL) &&
        !cb.evalAt A x pivNegR) := by
    have huL8 : c8.evalAt A x useLeft = (cb.evalAt A x wsL.wActive && !cb.evalAt A x pivPosL) := by
      rw [← hUseLeft, e8_14.pres A x useLeft sp8.2.2.2.2.1]
    rw [(e12 ▸c e13 ▸c e14).pres A x useRight sp11.2.2.2.2.1, sp11.2.2.2.2.2.2 A x,
      e8_10.pres A x wsR.wActive (e08.lt hbR.1), e08.pres A x wsR.wActive hbR.1,
      sp10.2.2.2.2.2.2 A x, sp9.2.2.2.2.2.2 A x, huL8,
      (e7 ▸c e8 ▸c e9).pres A x notPivR sp6.2.2.2.2.1, sp6.2.2.2.2.2.2 A x,
      e05.pres A x pivNegR hbNR.2.1]
    cases cb.evalAt A x wsR.wActive <;> cases (cb.evalAt A x wsL.wActive && !cb.evalAt A x pivPosL) <;>
      cases cb.evalAt A x pivNegR <;> rfl
  have hDoMerge : c14.evalAt A x doMerge =
      (cb.evalAt A x wsL.wActive && cb.evalAt A x wsR.wActive &&
        cb.evalAt A x pivPosL && cb.evalAt A x pivNegR) := by
    have hboth : c11.evalAt A x bothAct = (cb.evalAt A x wsL.wActive && cb.evalAt A x wsR.wActive) := by
      rw [(e8 ▸c e8_11).pres A x bothAct sp7.2.2.2.2.1, sp7.2.2.2.2.2.2 A x,
        e06.pres A x wsL.wActive hbL.1, e06.pres A x wsR.wActive hbR.1]
    rw [e14.pres A x doMerge sp13.2.2.2.2.1, sp13.2.2.2.2.2.2 A x, sp12.2.2.2.2.2.2 A x, hboth,
      (e08 ▸c e8_11).pres A x pivPosL hbPL.1, (e08 ▸c e8_12).pres A x pivNegR hbNR.2.1]
  refine ⟨hLockAct, hPivAct, hUseLeft, hUseRight, hDoMerge, ?_, ?_, ?_⟩
  · intro wl hwl
    have hwb := sp2.2.2.2.2.2.1 wl hwl; have h2e := sp2.2.2.2.2.2.2.2 A x wl hwl
    have hR := ldWireStep_lookupWires_bounds hbR hfb wl.var
    have hL := ldWireStep_lookupWires_bounds hbL hfb wl.var
    rcases hpR' : wsR.lookupWires wFalse wl.var with ⟨rP, rN, rS⟩
    rcases hpL' : wsL.lookupWires wFalse wl.var with ⟨lP, lN, lS⟩
    rw [hpR'] at hR h2e; rw [hpL'] at hL h2e; dsimp only at hR hL h2e ⊢
    rw [e2_14.pres A x wl.wPos hwb.1, h2e.1, e2_14.pres A x wl.wNeg hwb.2.1, h2e.2.1,
      e2_14.pres A x wl.wStar hwb.2.2, h2e.2.2,
      e1.pres A x prev.wLockDir hbPrev.2.2.1, e1.pres A x rP hR.1, e1.pres A x lP hL.1,
      e1.pres A x rN hR.2.1, e1.pres A x lN hL.2.1, e1.pres A x rS hR.2.2, e1.pres A x lS hL.2.2]
    exact ⟨rfl, rfl, rfl⟩
  · intro wl hwl
    have hwb := sp4.2.2.2.2.2.1 wl hwl; have h4e := sp4.2.2.2.2.2.2.2 A x wl hwl
    have hR := ldWireStep_lookupWires_bounds hbR hfb wl.var
    have hL := ldWireStep_lookupWires_bounds hbL hfb wl.var
    rcases hpR' : wsR.lookupWires wFalse wl.var with ⟨rP, rN, rS⟩
    rcases hpL' : wsL.lookupWires wFalse wl.var with ⟨lP, lN, lS⟩
    rw [hpR'] at hR h4e; rw [hpL'] at hL h4e; dsimp only at hR hL h4e ⊢
    rw [e4_14.pres A x wl.wPos hwb.1, h4e.1, e4_14.pres A x wl.wNeg hwb.2.1, h4e.2.1,
      e4_14.pres A x wl.wStar hwb.2.2, h4e.2.2,
      e03.pres A x wV₀ hwv, e03.pres A x rP hR.1, e03.pres A x lP hL.1,
      e03.pres A x rN hR.2.1, e03.pres A x lN hL.2.1, e03.pres A x rS hR.2.2, e03.pres A x lS hL.2.2]
    exact ⟨rfl, rfl, rfl⟩
  · intro dL dR hcL hcR hndL hndR hsubL hsubR
    have sp14s := buildMergeWireList_spec (wFalse := wFalse) (piv := piv) e13.valid (e0_13.lt hfb)
      (ldWireStep_inBounds_mono e0_13.le hbL) (ldWireStep_inBounds_mono e0_13.le hbR)
      hndL hndR hsubL hsubR ((e0_13.pres A x wFalse hfb).trans hf_ev)
      (ldWireStep_represents_mono hbL (e0_13.pres A x) hrepL)
      (ldWireStep_represents_mono hbR (e0_13.pres A x) hrepR) hcL hcR vars
    rw [h14] at sp14s; exact sp14s.2.2.2.2.2.2.2

private theorem ldWireResolveFinish_spec {cb : CBState} (wFalse v₀ wV₀ piv : Nat)
    {wsL wsR prev : LDWireStep} {vars : List Nat} {pr : LDResolveWirePrep}
    (hv : cb.Valid) (hfb : wFalse < cb.gates.length) (hwv : wV₀ < cb.gates.length)
    (hbL : wsL.InBounds cb.gates.length) (hbR : wsR.InBounds cb.gates.length)
    (hbPrev : prev.InBounds cb.gates.length) (hprB : pr.InBounds cb.gates.length) :
    let (cb', ws') := ldWireResolveFinish cb wFalse v₀ wV₀ piv wsL wsR prev vars pr
    cb'.varCount = cb.varCount ∧
    cb.gates.length ≤ cb'.gates.length ∧
    cb'.gates.length ≤ cb.gates.length + (63 * vars.length + 37) ∧
    cb'.Valid ∧
    ws'.InBounds cb'.gates.length ∧
    ws'.lits.map LDWireLit.var = vars ∧
    (∀ A' x' w, w < cb.gates.length → cb'.evalAt A' x' w = cb.evalAt A' x' w) ∧
    (∀ A' x',
      let bActP := cb.evalAt A' x' prev.wActive
      let bLocP := cb.evalAt A' x' prev.wLocked
      let bDirP := cb.evalAt A' x' prev.wLockDir
      let bV₀ := cb.evalAt A' x' wV₀
      let bLockAct := cb.evalAt A' x' pr.lockAct
      let bPivAct := cb.evalAt A' x' pr.pivAct
      let bUL := cb.evalAt A' x' pr.useLeft
      let bUR := cb.evalAt A' x' pr.useRight
      let bDM := cb.evalAt A' x' pr.doMerge
      let bUnAct := if piv = v₀ then bPivAct else bUL || (bUR || bDM)
      let bUnLoc := if piv = v₀ then bPivAct else bUL || bUR
      let bUnDir := if piv = v₀ then (bPivAct && bV₀) else bUR
      let bAct := bActP && (if bLocP then bLockAct else bUnAct)
      let bLoc := bAct && (if bLocP then bLocP else bUnLoc)
      let bDir := bLoc && (if bLocP then bDirP else bUnDir)
      cb'.evalAt A' x' ws'.wActive = bAct ∧
      cb'.evalAt A' x' ws'.wLocked = bLoc ∧
      cb'.evalAt A' x' ws'.wLockDir = bDir ∧
      ∀ wl ∈ ws'.lits,
        let wSrc :=
          if bLocP then (LDWireStep.mk wFalse wFalse wFalse pr.litsLock).lookupWires wFalse wl.var
          else if piv = v₀ then (LDWireStep.mk wFalse wFalse wFalse pr.litsPiv).lookupWires wFalse wl.var
          else if bUR then wsR.lookupWires wFalse wl.var
          else if bUL then wsL.lookupWires wFalse wl.var
          else (LDWireStep.mk wFalse wFalse wFalse pr.litsMerge).lookupWires wFalse wl.var
        cb'.evalAt A' x' wl.wPos = cb.evalAt A' x' wSrc.1 ∧
        cb'.evalAt A' x' wl.wNeg = cb.evalAt A' x' wSrc.2.1 ∧
        cb'.evalAt A' x' wl.wStar = cb.evalAt A' x' wSrc.2.2) := by
  dsimp only [ldWireResolveFinish]
  rcases h15 : (if piv = v₀ then (cb, pr.pivAct) else
      let (ca, a1) := cb.mkOr pr.useRight pr.doMerge
      ca.mkOr pr.useLeft a1) with ⟨c15, unAct⟩
  have h15_spec : CBExt cb c15 ∧ c15.gates.length ≤ cb.gates.length + 8 ∧ unAct < c15.gates.length ∧
      (∀ A' x', c15.evalAt A' x' unAct =
        if piv = v₀ then cb.evalAt A' x' pr.pivAct
        else cb.evalAt A' x' pr.useLeft || (cb.evalAt A' x' pr.useRight || cb.evalAt A' x' pr.doMerge)) := by
    by_cases hpv : piv = v₀
    · simp only [hpv, ↓reduceIte] at h15; cases h15
      exact ⟨CBExt.refl cb hv, by omega, hprB.2.1, fun A' x' => by simp [hpv]⟩
    · simp only [hpv, ↓reduceIte] at h15
      rcases ha : cb.mkOr pr.useRight pr.doMerge with ⟨ca, a1⟩
      have spa := cbState_mkOr_spec cb pr.useRight pr.doMerge hv hprB.2.2.2.1 hprB.2.2.2.2.1
      rw [ha] at spa h15; dsimp only at spa h15; have ea := cbext spa
      have spb := cbState_mkOr_spec ca pr.useLeft a1 ea.valid (ea.lt hprB.2.2.1) spa.2.2.2.2.1
      rw [h15] at spb; dsimp only at spb; have eb := cbext spb
      refine ⟨ea ▸c eb, by omega, spb.2.2.2.2.1, fun A' x' => ?_⟩
      simp only [hpv, ↓reduceIte]
      rw [spb.2.2.2.2.2.2 A' x', ea.pres A' x' pr.useLeft hprB.2.2.1, spa.2.2.2.2.2.2 A' x']
  rcases h15_spec with ⟨e15, hle15, hunAct_lt, he15⟩
  rcases h16 : (if piv = v₀ then (c15, pr.pivAct) else c15.mkOr pr.useLeft pr.useRight) with ⟨c16, unLocked⟩
  have h16_spec : CBExt c15 c16 ∧ c16.gates.length ≤ c15.gates.length + 4 ∧ unLocked < c16.gates.length ∧
      (∀ A' x', c16.evalAt A' x' unLocked =
        if piv = v₀ then cb.evalAt A' x' pr.pivAct
        else cb.evalAt A' x' pr.useLeft || cb.evalAt A' x' pr.useRight) := by
    by_cases hpv : piv = v₀
    · simp only [hpv, ↓reduceIte] at h16; cases h16
      exact ⟨CBExt.refl c15 e15.valid, by omega, e15.lt hprB.2.1,
        fun A' x' => by simp [hpv, e15.pres A' x' pr.pivAct hprB.2.1]⟩
    · simp only [hpv, ↓reduceIte] at h16
      have spb := cbState_mkOr_spec c15 pr.useLeft pr.useRight e15.valid (e15.lt hprB.2.2.1) (e15.lt hprB.2.2.2.1)
      rw [h16] at spb; dsimp only at spb
      refine ⟨cbext spb, by omega, spb.2.2.2.2.1, fun A' x' => ?_⟩
      simp only [hpv, ↓reduceIte]
      rw [spb.2.2.2.2.2.2 A' x', e15.pres A' x' pr.useLeft hprB.2.2.1, e15.pres A' x' pr.useRight hprB.2.2.2.1]
  rcases h16_spec with ⟨e16, hle16, hunLoc_lt, he16⟩
  rcases h17 : (if piv = v₀ then c16.mkAnd pr.pivAct wV₀ else (c16, pr.useRight)) with ⟨c17, unDir⟩
  have h17_spec : CBExt c16 c17 ∧ c17.gates.length ≤ c16.gates.length + 1 ∧ unDir < c17.gates.length ∧
      (∀ A' x', c17.evalAt A' x' unDir =
        if piv = v₀ then (cb.evalAt A' x' pr.pivAct && cb.evalAt A' x' wV₀)
        else cb.evalAt A' x' pr.useRight) := by
    have e0_16 := e15 ▸c e16
    by_cases hpv : piv = v₀
    · simp only [hpv, ↓reduceIte] at h17
      have spb := cbState_mkAnd_spec c16 pr.pivAct wV₀ e16.valid (e0_16.lt hprB.2.1) (e0_16.lt hwv)
      rw [h17] at spb; dsimp only at spb
      refine ⟨cbext spb, by omega, spb.2.2.2.2.1, fun A' x' => ?_⟩
      simp only [hpv, ↓reduceIte]
      rw [spb.2.2.2.2.2.2 A' x', e0_16.pres A' x' pr.pivAct hprB.2.1, e0_16.pres A' x' wV₀ hwv]
    · simp only [hpv, ↓reduceIte] at h17; cases h17
      exact ⟨CBExt.refl c16 e16.valid, by omega, e0_16.lt hprB.2.2.2.1,
        fun A' x' => by simp [hpv, e0_16.pres A' x' pr.useRight hprB.2.2.2.1]⟩
  rcases h17_spec with ⟨e17, hle17, hunDir_lt, he17⟩
  have e0_17 := e15 ▸c e16 ▸c e17
  have hbM17 : (LDWireStep.mk wFalse wFalse wFalse pr.litsMerge).InBounds c17.gates.length :=
    ldWireStep_inBounds_mono e0_17.le ⟨hfb, hfb, hfb, hprB.2.2.2.2.2.2.2⟩
  rcases h18 : muxWireLitList c17 wFalse pr.useLeft wsL ⟨wFalse, wFalse, wFalse, pr.litsMerge⟩ vars with
    ⟨c18, litsNoPivA⟩
  have sp18 := muxWireLitList_spec wFalse pr.useLeft e17.valid (e0_17.lt hfb) (e0_17.lt hprB.2.2.1)
    (ldWireStep_inBounds_mono e0_17.le hbL) hbM17 vars
  rw [h18] at sp18; dsimp only at sp18; have e18 := cbext_m sp18; have e0_18 := e0_17 ▸c e18
  have hbNPA18 : (LDWireStep.mk wFalse wFalse wFalse litsNoPivA).InBounds c18.gates.length :=
    ⟨e0_18.lt hfb, e0_18.lt hfb, e0_18.lt hfb, sp18.2.2.2.2.2.1⟩
  rcases h19 : muxWireLitList c18 wFalse pr.useRight wsR ⟨wFalse, wFalse, wFalse, litsNoPivA⟩ vars with
    ⟨c19, litsNoPiv⟩
  have sp19 := muxWireLitList_spec wFalse pr.useRight e18.valid (e0_18.lt hfb) (e0_18.lt hprB.2.2.2.1)
    (ldWireStep_inBounds_mono e0_18.le hbR) hbNPA18 vars
  rw [h19] at sp19; dsimp only at sp19; have e19 := cbext_m sp19
  have e17_19 := e18 ▸c e19; have e0_19 := e0_17 ▸c e17_19
  rcases h20 : c19.mkIte prev.wLocked pr.lockAct unAct with ⟨c20, rawAct⟩
  have sp20 := cbState_mkIte_spec c19 prev.wLocked pr.lockAct unAct e19.valid
    (e0_19.lt hbPrev.2.1) (e0_19.lt hprB.1) ((e16 ▸c e17 ▸c e17_19).lt hunAct_lt)
  rw [h20] at sp20; dsimp only at sp20; have e20 := cbext sp20; have e0_20 := e0_19 ▸c e20
  rcases h21 : c20.mkAnd prev.wActive rawAct with ⟨c21, wAct⟩
  have sp21 := cbState_mkAnd_spec c20 prev.wActive rawAct e20.valid (e0_20.lt hbPrev.1) sp20.2.2.2.2.1
  rw [h21] at sp21; dsimp only at sp21; have e21 := cbext sp21; have e0_21 := e0_20 ▸c e21
  rcases h22 : c21.mkIte prev.wLocked prev.wLocked unLocked with ⟨c22, rawLocked⟩
  have sp22 := cbState_mkIte_spec c21 prev.wLocked prev.wLocked unLocked e21.valid
    (e0_21.lt hbPrev.2.1) (e0_21.lt hbPrev.2.1) (((e17 ▸c e17_19) ▸c e20 ▸c e21).lt hunLoc_lt)
  rw [h22] at sp22; dsimp only at sp22; have e22 := cbext sp22; have e0_22 := e0_21 ▸c e22
  rcases h23 : c22.mkAnd wAct rawLocked with ⟨c23, wLocked⟩
  have sp23 := cbState_mkAnd_spec c22 wAct rawLocked e22.valid (e22.lt sp21.2.2.2.2.1) sp22.2.2.2.2.1
  rw [h23] at sp23; dsimp only at sp23; have e23 := cbext sp23; have e0_23 := e0_22 ▸c e23
  rcases h24 : c23.mkIte prev.wLocked prev.wLockDir unDir with ⟨c24, rawDir⟩
  have sp24 := cbState_mkIte_spec c23 prev.wLocked prev.wLockDir unDir e23.valid
    (e0_23.lt hbPrev.2.1) (e0_23.lt hbPrev.2.2.1) ((e17_19 ▸c e20 ▸c e21 ▸c e22 ▸c e23).lt hunDir_lt)
  rw [h24] at sp24; dsimp only at sp24; have e24 := cbext sp24; have e0_24 := e0_23 ▸c e24
  rcases h25 : c24.mkAnd wLocked rawDir with ⟨c25, wDir⟩
  have sp25 := cbState_mkAnd_spec c24 wLocked rawDir e24.valid (e24.lt sp23.2.2.2.2.1) sp24.2.2.2.2.1
  rw [h25] at sp25; dsimp only at sp25; have e25 := cbext sp25
  have e19_25 := e20 ▸c e21 ▸c e22 ▸c e23 ▸c e24 ▸c e25
  have e17_25 := e17_19 ▸c e19_25; have e0_25 := e0_19 ▸c e19_25
  have hbL25 : (LDWireStep.mk wFalse wFalse wFalse pr.litsLock).InBounds c25.gates.length :=
    ldWireStep_inBounds_mono e0_25.le ⟨hfb, hfb, hfb, hprB.2.2.2.2.2.1⟩
  have hbU25 : (LDWireStep.mk wFalse wFalse wFalse (if piv = v₀ then pr.litsPiv else litsNoPiv)).InBounds
      c25.gates.length := by
    by_cases hpv : piv = v₀
    · simp only [hpv, ↓reduceIte]
      exact ldWireStep_inBounds_mono e0_25.le ⟨hfb, hfb, hfb, hprB.2.2.2.2.2.2.1⟩
    · simp only [hpv, ↓reduceIte]
      exact ldWireStep_inBounds_mono e19_25.le ⟨e0_19.lt hfb, e0_19.lt hfb, e0_19.lt hfb, sp19.2.2.2.2.2.1⟩
  rcases h26 : muxWireLitList c25 wFalse prev.wLocked ⟨wFalse, wFalse, wFalse, pr.litsLock⟩
      ⟨wFalse, wFalse, wFalse, if piv = v₀ then pr.litsPiv else litsNoPiv⟩ vars with ⟨c26, litsFin⟩
  have sp26 := muxWireLitList_spec wFalse prev.wLocked e25.valid (e0_25.lt hfb) (e0_25.lt hbPrev.2.1) hbL25 hbU25 vars
  rw [h26] at sp26; dsimp only at sp26; have e26 := cbext_m sp26; have e0_26 := e0_25 ▸c e26
  have hb26 : LDWireStep.InBounds c26.gates.length ⟨wAct, wLocked, wDir, litsFin⟩ :=
    ⟨(e22 ▸c e23 ▸c e24 ▸c e25 ▸c e26).lt sp21.2.2.2.2.1, (e24 ▸c e25 ▸c e26).lt sp23.2.2.2.2.1,
      e26.lt sp25.2.2.2.2.1, sp26.2.2.2.2.2.1⟩
  dsimp only
  refine ⟨e0_26.vc, e0_26.le, by omega, e0_26.valid, hb26, sp26.2.2.2.2.1, e0_26.pres, ?_⟩
  intro A' x'
  have hwAct21 : c21.evalAt A' x' wAct =
      (cb.evalAt A' x' prev.wActive &&
        if cb.evalAt A' x' prev.wLocked then cb.evalAt A' x' pr.lockAct
        else if piv = v₀ then cb.evalAt A' x' pr.pivAct
        else cb.evalAt A' x' pr.useLeft || (cb.evalAt A' x' pr.useRight || cb.evalAt A' x' pr.doMerge)) := by
    rw [sp21.2.2.2.2.2.2 A' x', e20.pres A' x' prev.wActive (e0_19.lt hbPrev.1),
      e0_19.pres A' x' prev.wActive hbPrev.1, sp20.2.2.2.2.2.2 A' x',
      e0_19.pres A' x' prev.wLocked hbPrev.2.1, e0_19.pres A' x' pr.lockAct hprB.1,
      (e16 ▸c e17 ▸c e17_19).pres A' x' unAct hunAct_lt, he15 A' x']
  have hwLoc23 : c23.evalAt A' x' wLocked =
      (c21.evalAt A' x' wAct &&
        if cb.evalAt A' x' prev.wLocked then cb.evalAt A' x' prev.wLocked
        else if piv = v₀ then cb.evalAt A' x' pr.pivAct
        else cb.evalAt A' x' pr.useLeft || cb.evalAt A' x' pr.useRight) := by
    rw [sp23.2.2.2.2.2.2 A' x', e22.pres A' x' wAct sp21.2.2.2.2.1, sp22.2.2.2.2.2.2 A' x',
      (e20 ▸c e21).pres A' x' prev.wLocked (e0_19.lt hbPrev.2.1), e0_19.pres A' x' prev.wLocked hbPrev.2.1,
      ((e17 ▸c e17_19) ▸c e20 ▸c e21).pres A' x' unLocked hunLoc_lt, he16 A' x']
  have hwDir25 : c25.evalAt A' x' wDir =
      (c23.evalAt A' x' wLocked &&
        if cb.evalAt A' x' prev.wLocked then cb.evalAt A' x' prev.wLockDir
        else if piv = v₀ then (cb.evalAt A' x' pr.pivAct && cb.evalAt A' x' wV₀)
        else cb.evalAt A' x' pr.useRight) := by
    rw [sp25.2.2.2.2.2.2 A' x', e24.pres A' x' wLocked sp23.2.2.2.2.1, sp24.2.2.2.2.2.2 A' x',
      (e20 ▸c e21 ▸c e22 ▸c e23).pres A' x' prev.wLocked (e0_19.lt hbPrev.2.1),
      e0_19.pres A' x' prev.wLocked hbPrev.2.1,
      (e20 ▸c e21 ▸c e22 ▸c e23).pres A' x' prev.wLockDir (e0_19.lt hbPrev.2.2.1),
      e0_19.pres A' x' prev.wLockDir hbPrev.2.2.1,
      (e17_19 ▸c e20 ▸c e21 ▸c e22 ▸c e23).pres A' x' unDir hunDir_lt, he17 A' x']
  refine ⟨?_, ?_, ?_, fun wl hwl => ?_⟩
  · rw [(e22 ▸c e23 ▸c e24 ▸c e25 ▸c e26).pres A' x' wAct sp21.2.2.2.2.1, hwAct21]
  · rw [(e24 ▸c e25 ▸c e26).pres A' x' wLocked sp23.2.2.2.2.1, hwLoc23, hwAct21]
  · rw [e26.pres A' x' wDir sp25.2.2.2.2.1, hwDir25, hwLoc23, hwAct21]
  · have hs26 := sp26.2.2.2.2.2.2.2 A' x' wl hwl
    have hvar_in : wl.var ∈ vars := by rw [← sp26.2.2.2.2.1]; exact List.mem_map.mpr ⟨wl, hwl, rfl⟩
    rcases hpLk : (LDWireStep.mk wFalse wFalse wFalse pr.litsLock).lookupWires wFalse wl.var with ⟨lkP, lkN, lkS⟩
    rcases hpUn : (LDWireStep.mk wFalse wFalse wFalse
        (if piv = v₀ then pr.litsPiv else litsNoPiv)).lookupWires wFalse wl.var with ⟨unP, unN, unS⟩
    rw [hpLk, hpUn] at hs26; dsimp only at hs26 ⊢
    rw [e0_25.pres A' x' prev.wLocked hbPrev.2.1] at hs26
    have hlLk : c25.evalAt A' x' lkP = cb.evalAt A' x' lkP ∧ c25.evalAt A' x' lkN = cb.evalAt A' x' lkN ∧
        c25.evalAt A' x' lkS = cb.evalAt A' x' lkS := by
      have h0 := ldWireStep_lookupWires_bounds
        (⟨hfb, hfb, hfb, hprB.2.2.2.2.2.1⟩ :
          (LDWireStep.mk wFalse wFalse wFalse pr.litsLock).InBounds cb.gates.length) hfb wl.var
      rw [hpLk] at h0; exact ⟨e0_25.pres A' x' lkP h0.1, e0_25.pres A' x' lkN h0.2.1, e0_25.pres A' x' lkS h0.2.2⟩
    by_cases hloc : cb.evalAt A' x' prev.wLocked = true
    · simp only [hloc, ↓reduceIte] at hs26 ⊢
      rw [hs26.1, hs26.2.1, hs26.2.2, hlLk.1, hlLk.2.1, hlLk.2.2]; exact ⟨rfl, rfl, rfl⟩
    · have hloc_f : cb.evalAt A' x' prev.wLocked = false := Bool.eq_false_iff.mpr hloc
      simp only [hloc_f, Bool.false_eq_true, ↓reduceIte] at hs26 ⊢
      rw [hs26.1, hs26.2.1, hs26.2.2]
      by_cases hpv : piv = v₀
      · simp only [hpv, ↓reduceIte] at hpUn ⊢
        have h0 := ldWireStep_lookupWires_bounds
          (⟨hfb, hfb, hfb, hprB.2.2.2.2.2.2.1⟩ :
            (LDWireStep.mk wFalse wFalse wFalse pr.litsPiv).InBounds cb.gates.length) hfb wl.var
        rw [hpUn] at h0 ⊢; exact ⟨e0_25.pres A' x' unP h0.1, e0_25.pres A' x' unN h0.2.1, e0_25.pres A' x' unS h0.2.2⟩
      · simp only [hpv, ↓reduceIte] at hpUn ⊢
        have hmem_np := lits_find_mem (lits := litsNoPiv) (wF := wFalse) (sp19.2.2.2.2.1.symm ▸ hvar_in)
        rw [hpUn] at hmem_np; dsimp only at hmem_np
        rcases hmem_np with ⟨wnp, hwnp, hwnp_v, hwnp_p, hwnp_n, hwnp_s⟩
        have hb_wnp := sp19.2.2.2.2.2.1 wnp hwnp
        rw [hwnp_p, hwnp_n, hwnp_s] at hb_wnp
        have he19 := sp19.2.2.2.2.2.2.2 A' x' wnp hwnp
        rw [e19_25.pres A' x' unP hb_wnp.1, e19_25.pres A' x' unN hb_wnp.2.1,
          e19_25.pres A' x' unS hb_wnp.2.2, ← hwnp_p, ← hwnp_n, ← hwnp_s]
        rw [hwnp_v] at he19
        have hR := ldWireStep_lookupWires_bounds hbR hfb wl.var
        rcases hpR' : wsR.lookupWires wFalse wl.var with ⟨rP, rN, rS⟩
        rcases hpA' : (LDWireStep.mk wFalse wFalse wFalse litsNoPivA).lookupWires wFalse wl.var with ⟨aP, aN, aS⟩
        rw [hpR'] at he19 hR; rw [hpA'] at he19; dsimp only at he19 hR
        rw [e0_18.pres A' x' pr.useRight hprB.2.2.2.1, e0_18.pres A' x' rP hR.1,
          e0_18.pres A' x' rN hR.2.1, e0_18.pres A' x' rS hR.2.2] at he19
        by_cases hur : cb.evalAt A' x' pr.useRight = true
        · simp only [hur, ↓reduceIte] at he19 ⊢; rw [he19.1, he19.2.1, he19.2.2]; exact ⟨rfl, rfl, rfl⟩
        · have hur_f : cb.evalAt A' x' pr.useRight = false := Bool.eq_false_iff.mpr hur
          simp only [hur_f, Bool.false_eq_true, ↓reduceIte] at he19 ⊢
          have hmem_npa := lits_find_mem (lits := litsNoPivA) (wF := wFalse) (sp18.2.2.2.2.1.symm ▸ hvar_in)
          rw [hpA'] at hmem_npa; dsimp only at hmem_npa
          rcases hmem_npa with ⟨wnpa, hwnpa, hwnpa_v, hwnpa_p, hwnpa_n, hwnpa_s⟩
          have he18 := sp18.2.2.2.2.2.2.2 A' x' wnpa hwnpa
          rw [he19.1, he19.2.1, he19.2.2, ← hwnpa_p, ← hwnpa_n, ← hwnpa_s]
          rw [hwnpa_v] at he18
          have hL := ldWireStep_lookupWires_bounds hbL hfb wl.var
          rcases hpL' : wsL.lookupWires wFalse wl.var with ⟨lP, lN, lS⟩
          rcases hpM' : (LDWireStep.mk wFalse wFalse wFalse pr.litsMerge).lookupWires wFalse wl.var with ⟨mP, mN, mS⟩
          rw [hpL'] at he18 hL; rw [hpM'] at he18; dsimp only at he18 hL
          have h0M := ldWireStep_lookupWires_bounds
            (⟨hfb, hfb, hfb, hprB.2.2.2.2.2.2.2⟩ :
              (LDWireStep.mk wFalse wFalse wFalse pr.litsMerge).InBounds cb.gates.length) hfb wl.var
          rw [hpM'] at h0M; dsimp only at h0M
          rw [e0_17.pres A' x' pr.useLeft hprB.2.2.1, e0_17.pres A' x' lP hL.1, e0_17.pres A' x' mP h0M.1,
            e0_17.pres A' x' lN hL.2.1, e0_17.pres A' x' mN h0M.2.1,
            e0_17.pres A' x' lS hL.2.2, e0_17.pres A' x' mS h0M.2.2] at he18
          rw [he18.1, he18.2.1, he18.2.2]; cases cb.evalAt A' x' pr.useLeft <;> simp

private theorem ldResolve_side_direct {cb c14 c26 : CBState} {wFalse : Nat}
    {wsS wsFin : LDWireStep} {stS : LDStepState} {lockOut : Option Bool} {A : Word → Bool} {x : Word}
    (hbS : wsS.InBounds cb.gates.length) (hfb : wFalse < cb.gates.length)
    (hf_ev : cb.evalAt A x wFalse = false) (hrepS : wsS.Represents cb A x stS)
    (hsubS : ∀ d, stS.core = some d → ∀ l ∈ d, l.var ∈ wsS.lits.map LDWireLit.var)
    (hmP : ∀ w, w < cb.gates.length → c14.evalAt A x w = cb.evalAt A x w)
    (hAct : c26.evalAt A x wsFin.wActive = stS.core.isSome)
    (hLoc : c26.evalAt A x wsFin.wLocked = lockOut.isSome)
    (hDir : c26.evalAt A x wsFin.wLockDir = (lockOut == some true))
    (hLits : ∀ wl ∈ wsFin.lits,
      let w := wsS.lookupWires wFalse wl.var
      c26.evalAt A x wl.wPos = c14.evalAt A x w.1 ∧
      c26.evalAt A x wl.wNeg = c14.evalAt A x w.2.1 ∧
      c26.evalAt A x wl.wStar = c14.evalAt A x w.2.2) :
    wsFin.Represents c26 A x { core := stS.core, lock := lockOut } := by
  refine ⟨hAct, hLoc, hDir, fun wl hwl d hd => ?_⟩
  have hwl_spec := hLits wl hwl
  have hlu_w := ldWireStep_lookupWires_spec hbS hfb hf_ev hrepS hsubS wl.var
  have hSb := ldWireStep_lookupWires_bounds hbS hfb wl.var
  rcases hpS : wsS.lookupWires wFalse wl.var with ⟨sP, sN, sS⟩
  rw [hpS] at hlu_w hSb hwl_spec; dsimp only at hlu_w hSb hwl_spec
  rw [hwl_spec.1, hwl_spec.2.1, hwl_spec.2.2, hmP sP hSb.1, hmP sN hSb.2.1, hmP sS hSb.2.2]
  exact hlu_w.2.2.2 d hd

private theorem ldResolve_side_pr {cb c14 c26 : CBState} {wFalse : Nat} {vars : List Nat}
    {wsS wsFin : LDWireStep} {prLits : List LDWireLit} {stS : LDStepState} {lockOut : Option Bool}
    {A : Word → Bool} {x : Word}
    (hbS : wsS.InBounds cb.gates.length) (hfb : wFalse < cb.gates.length)
    (hf_ev : cb.evalAt A x wFalse = false) (hrepS : wsS.Represents cb A x stS)
    (hsubS : ∀ d, stS.core = some d → ∀ l ∈ d, l.var ∈ wsS.lits.map LDWireLit.var)
    (hmapFin : wsFin.lits.map LDWireLit.var = vars) (hmapPr : prLits.map LDWireLit.var = vars)
    (hprS : ∀ wpr ∈ prLits,
      let w := wsS.lookupWires wFalse wpr.var
      c14.evalAt A x wpr.wPos = cb.evalAt A x w.1 ∧
      c14.evalAt A x wpr.wNeg = cb.evalAt A x w.2.1 ∧
      c14.evalAt A x wpr.wStar = cb.evalAt A x w.2.2)
    (hAct : c26.evalAt A x wsFin.wActive = stS.core.isSome)
    (hLoc : c26.evalAt A x wsFin.wLocked = lockOut.isSome)
    (hDir : c26.evalAt A x wsFin.wLockDir = (lockOut == some true))
    (hLits : ∀ wl ∈ wsFin.lits,
      let w := (LDWireStep.mk wFalse wFalse wFalse prLits).lookupWires wFalse wl.var
      c26.evalAt A x wl.wPos = c14.evalAt A x w.1 ∧
      c26.evalAt A x wl.wNeg = c14.evalAt A x w.2.1 ∧
      c26.evalAt A x wl.wStar = c14.evalAt A x w.2.2) :
    wsFin.Represents c26 A x { core := stS.core, lock := lockOut } := by
  refine ⟨hAct, hLoc, hDir, fun wl hwl d hd => ?_⟩
  have hmem := lits_find_mem (lits := prLits) (wF := wFalse)
    (hmapPr.symm ▸ hmapFin.symm ▸ List.mem_map.mpr ⟨wl, hwl, rfl⟩)
  rcases hmem with ⟨wpr, hwpr, hwpr_v, hpr_p, hpr_n, hpr_s⟩
  have hpr_eq := hprS wpr hwpr; rw [hwpr_v] at hpr_eq
  have hwl_spec := hLits wl hwl
  have hlu_w := ldWireStep_lookupWires_spec hbS hfb hf_ev hrepS hsubS wl.var
  rcases hpS : wsS.lookupWires wFalse wl.var with ⟨sP, sN, sS⟩
  rw [hpS] at hlu_w hpr_eq; dsimp only at hpr_eq hlu_w hwl_spec
  rw [← hpr_p, ← hpr_n, ← hpr_s] at hwl_spec
  rw [hwl_spec.1, hwl_spec.2.1, hwl_spec.2.2, hpr_eq.1, hpr_eq.2.1, hpr_eq.2.2]
  exact hlu_w.2.2.2 d hd

private theorem stepRestrictLDWire_ldResolve_spec {P : Prefix} {cb : CBState}
    {wFalse v₀ wV₀ piv : Nat} {iL iR : Nat} {qc : LDClause}
    {wsAcc : List LDWireStep} {stAcc : List LDStepState}
    {prev : LDWireStep} {prevSt : LDStepState}
    (hv : cb.Valid) (hfb : wFalse < cb.gates.length) (hwv : wV₀ < cb.gates.length)
    (hlen : wsAcc.length = stAcc.length)
    (hiL : iL < wsAcc.length) (hiR : iR < wsAcc.length)
    (hbPrev : prev.InBounds cb.gates.length)
    (hbAcc : ∀ j (hj : j < wsAcc.length), (wsAcc[j]'hj).InBounds cb.gates.length)
    {A : Word → Bool} {x : Word} {b : Bool}
    (hf_ev : cb.evalAt A x wFalse = false) (hv₀_ev : cb.evalAt A x wV₀ = b)
    (hrepPrev : prev.Represents cb A x prevSt)
    (hrepAcc : ∀ j (hj : j < wsAcc.length),
      (wsAcc[j]'hj).Represents cb A x (stAcc[j]'(hlen ▸ hj)))
    (hndAcc : ∀ j (hj : j < stAcc.length), ∀ d, (stAcc[j]'hj).core = some d → (d.map LDLit.var).Nodup)
    (hsubAcc : ∀ j (hj : j < wsAcc.length), ∀ d, (stAcc[j]'(hlen ▸ hj)).core = some d →
      ∀ l ∈ d, l.var ∈ (wsAcc[j]'hj).lits.map LDWireLit.var) :
    let (cb', ws') := stepRestrictLDWire P wFalse v₀ wV₀ cb wsAcc (.ldResolve piv iL iR qc) prev
    let sk' := stepRestrictLDState P v₀ b stAcc (.ldResolve piv iL iR qc) prevSt
    cb'.varCount = cb.varCount ∧
    cb.gates.length ≤ cb'.gates.length ∧
    cb'.gates.length ≤ cb.gates.length + (130 * qc.length + 60) ∧
    cb'.Valid ∧
    ws'.InBounds cb'.gates.length ∧
    ws'.lits.map LDWireLit.var = qc.map LDLit.var ∧
    (∀ A' x' w, w < cb.gates.length → cb'.evalAt A' x' w = cb.evalAt A' x' w) ∧
    ws'.Represents cb' A x sk' := by
  dsimp only [stepRestrictLDWire, stepRestrictLDState]
  have hiL_st : iL < stAcc.length := hlen ▸ hiL
  have hiR_st : iR < stAcc.length := hlen ▸ hiR
  rw [List.getElem?_eq_getElem hiL, List.getElem?_eq_getElem hiR]
  dsimp only
  set wsL := wsAcc[iL]'hiL
  set wsR := wsAcc[iR]'hiR
  set stL := stAcc[iL]'hiL_st
  set stR := stAcc[iR]'hiR_st
  set vars := qc.map LDLit.var
  rcases hprep : ldWireResolvePrepare cb wFalse piv wV₀ wsL wsR prev vars with ⟨c14, pr⟩
  have spP := ldWireResolvePrepare_spec wFalse piv wV₀ hv hfb hwv
    (hbAcc iL hiL) (hbAcc iR hiR) hbPrev hf_ev (hrepAcc iL hiL) (hrepAcc iR hiR)
    (vars := vars)
  rw [hprep] at spP; dsimp only at spP
  rcases spP with ⟨hvcP, hgeP, hleP, hvalP, hprB, hmapLk, hmapPv, hmapMg, hmP, heP⟩
  have hc14_ge := hgeP
  rcases hfin : ldWireResolveFinish c14 wFalse v₀ wV₀ piv wsL wsR prev vars pr with ⟨c26, wsFin⟩
  have spF := ldWireResolveFinish_spec wFalse v₀ wV₀ piv hvalP (by omega) (by omega)
    (ldWireStep_inBounds_mono hc14_ge (hbAcc iL hiL))
    (ldWireStep_inBounds_mono hc14_ge (hbAcc iR hiR))
    (ldWireStep_inBounds_mono hc14_ge hbPrev) hprB (vars := vars)
  rw [hfin] at spF; dsimp only at spF
  rcases spF with ⟨hvcF, hgeF, hleF, hvalF, hwsB, hmapFin, hmF, heF⟩
  have hm26 : ∀ A' x' w, w < cb.gates.length → c26.evalAt A' x' w = cb.evalAt A' x' w :=
    fun A' x' w hw => (hmF A' x' w (by omega)).trans (hmP A' x' w hw)
  have hvars_len : vars.length = qc.length := List.length_map _
  have hle_tot : c26.gates.length ≤ cb.gates.length + (130 * qc.length + 60) := by
    have : vars.length = qc.length := List.length_map _
    omega
  refine ⟨hvcF.trans hvcP, Nat.le_trans hgeP hgeF, hle_tot, hvalF, hwsB, hmapFin, hm26, ?_⟩
  have heF_Ax := heF A x
  have hf_14 : c14.evalAt A x wFalse = false := (hmP A x wFalse hfb).trans hf_ev
  have hrepL14 : wsL.Represents c14 A x stL :=
    ldWireStep_represents_mono (hbAcc iL hiL) (hmP A x) (hrepAcc iL hiL)
  have hrepR14 : wsR.Represents c14 A x stR :=
    ldWireStep_represents_mono (hbAcc iR hiR) (hmP A x) (hrepAcc iR hiR)
  have hluL := ldWireStep_lookupWires_spec (hbAcc iL hiL) hfb hf_ev (hrepAcc iL hiL) (hsubAcc iL hiL) piv
  have hluR := ldWireStep_lookupWires_spec (hbAcc iR hiR) hfb hf_ev (hrepAcc iR hiR) (hsubAcc iR hiR) piv
  rcases hluL_eq : wsL.lookupWires wFalse piv with ⟨pPL, pNL, pSL⟩
  rcases hluR_eq : wsR.lookupWires wFalse piv with ⟨pPR, pNR, pSR⟩
  rw [hluL_eq] at hluL heP; rw [hluR_eq] at hluR heP; dsimp only at hluL hluR heP
  rw [hmP A x prev.wActive hbPrev.1, hmP A x prev.wLocked hbPrev.2.1,
    hmP A x prev.wLockDir hbPrev.2.2.1, hmP A x wV₀ hwv,
    heP.1, heP.2.1, heP.2.2.1, heP.2.2.2.1, heP.2.2.2.2.1,
    hrepPrev.1, hrepPrev.2.1, hrepPrev.2.2.1, hv₀_ev,
    (hrepAcc iL hiL).1, (hrepAcc iR hiR).1] at heF_Ax
  dsimp only at heF_Ax ⊢
  cases hcPrev : prevSt.core with
  | none =>
      rw [hcPrev] at heF_Ax
      dsimp only
      refine ⟨heF_Ax.1, heF_Ax.2.1, heF_Ax.2.2.1, fun _ _ d hd => by cases hd⟩
  | some dPrev =>
      rw [hcPrev] at heF_Ax
      dsimp only
      cases hlPrev : prevSt.lock with
      | some dir =>
          rw [hlPrev] at heF_Ax
          have htg : (stAcc[if dir then iR else iL]?).bind LDStepState.core =
              (if dir then stR.core else stL.core) := by cases dir <;> simp [stL, stR, hiL_st, hiR_st]
          dsimp only at htg ⊢; rw [htg]
          have hpr_lk_side : ∀ (bdir : Bool), dir = bdir → ∀ wlk ∈ pr.litsLock,
              let w := (if bdir then wsR else wsL).lookupWires wFalse wlk.var
              c14.evalAt A x wlk.wPos = cb.evalAt A x w.1 ∧ c14.evalAt A x wlk.wNeg = cb.evalAt A x w.2.1 ∧
              c14.evalAt A x wlk.wStar = cb.evalAt A x w.2.2 := by
            intro bdir hdir_eq wlk hwlk
            have hpr := heP.2.2.2.2.2.1 wlk hwlk; rw [hrepPrev.2.2.1, hlPrev, hdir_eq] at hpr
            cases bdir <;> simpa [Bool.false_eq_true] using hpr
          cases hdir : dir
          · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at heF_Ax ⊢
            cases hcL : stL.core with
            | none =>
                exact ⟨by simpa [hcL, stL] using heF_Ax.1, by simpa [hcL, stL] using heF_Ax.2.1,
                  by simpa [hcL, stL] using heF_Ax.2.2.1, fun _ _ d hd => by cases hd⟩
            | some dL =>
                dsimp only; rw [← hcL]
                exact ldResolve_side_pr (hbAcc iL hiL) hfb hf_ev (hrepAcc iL hiL) (hsubAcc iL hiL)
                  hmapFin hmapLk (by simpa [hdir] using hpr_lk_side false hdir)
                  (by simpa [Option.isSome_some, stL] using heF_Ax.1)
                  (by simpa [Option.isSome_some, hcL, stL] using heF_Ax.2.1)
                  (by simpa [Option.isSome_some, hcL, stL] using heF_Ax.2.2.1)
                  (fun wl hwl => by simpa [Option.isSome_some] using heF_Ax.2.2.2 wl hwl)
          · simp only [hdir, ↓reduceIte] at heF_Ax ⊢
            cases hcR : stR.core with
            | none =>
                exact ⟨by simpa [hcR, stR] using heF_Ax.1, by simpa [hcR, stR] using heF_Ax.2.1,
                  by simpa [hcR, stR] using heF_Ax.2.2.1, fun _ _ d hd => by cases hd⟩
            | some dR =>
                dsimp only; rw [← hcR]
                exact ldResolve_side_pr (hbAcc iR hiR) hfb hf_ev (hrepAcc iR hiR) (hsubAcc iR hiR)
                  hmapFin hmapLk (by simpa [hdir] using hpr_lk_side true hdir)
                  (by simpa [Option.isSome_some, stR] using heF_Ax.1)
                  (by simpa [Option.isSome_some, hcR, stR] using heF_Ax.2.1)
                  (by simpa [Option.isSome_some, hcR, stR] using heF_Ax.2.2.1)
                  (fun wl hwl => by simpa [Option.isSome_some] using heF_Ax.2.2.2 wl hwl)
      | none =>
          rw [hlPrev] at heF_Ax
          by_cases hpv : piv = v₀
          · simp only [hpv, ↓reduceIte] at heF_Ax ⊢
            have htg : (stAcc[if b then iR else iL]?).bind LDStepState.core =
                (if b then stR.core else stL.core) := by cases b <;> simp [stL, stR, hiL_st, hiR_st]
            rw [htg]
            have hpr_pv_side : ∀ (bdir : Bool), b = bdir → ∀ wpk ∈ pr.litsPiv,
                let w := (if bdir then wsR else wsL).lookupWires wFalse wpk.var
                c14.evalAt A x wpk.wPos = cb.evalAt A x w.1 ∧
                c14.evalAt A x wpk.wNeg = cb.evalAt A x w.2.1 ∧
                c14.evalAt A x wpk.wStar = cb.evalAt A x w.2.2 := by
              intro bdir hb_eq wpk hwpk
              have hpr := heP.2.2.2.2.2.2.1 wpk hwpk; rw [hv₀_ev, hb_eq] at hpr
              cases bdir <;> simpa [Bool.false_eq_true] using hpr
            cases hb_val : b
            · simp only [hb_val, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at heF_Ax ⊢
              cases hcL : stL.core with
              | none =>
                  exact ⟨by simpa [hcL, stL] using heF_Ax.1, by simpa [hcL, stL] using heF_Ax.2.1,
                    by simpa [hcL, stL] using heF_Ax.2.2.1, fun _ _ d hd => by cases hd⟩
              | some dL =>
                  dsimp only; rw [← hcL]
                  exact ldResolve_side_pr (hbAcc iL hiL) hfb hf_ev (hrepAcc iL hiL) (hsubAcc iL hiL)
                    hmapFin hmapPv (by simpa [hb_val] using hpr_pv_side false hb_val)
                    (by simpa [stL] using heF_Ax.1) (by simpa [hcL, stL] using heF_Ax.2.1)
                    (by simpa [hcL, stL] using heF_Ax.2.2.1)
                    (fun wl hwl => by simpa [Option.isSome_none, Bool.false_eq_true] using heF_Ax.2.2.2 wl hwl)
            · simp only [hb_val, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at heF_Ax ⊢
              cases hcR : stR.core with
              | none =>
                  exact ⟨by simpa [hcR, stR] using heF_Ax.1, by simpa [hcR, stR] using heF_Ax.2.1,
                    by simpa [hcR, stR] using heF_Ax.2.2.1, fun _ _ d hd => by cases hd⟩
              | some dR =>
                  dsimp only; rw [← hcR]
                  exact ldResolve_side_pr (hbAcc iR hiR) hfb hf_ev (hrepAcc iR hiR) (hsubAcc iR hiR)
                    hmapFin hmapPv (by simpa [hb_val] using hpr_pv_side true hb_val)
                    (by simpa [stR] using heF_Ax.1) (by simpa [hcR, stR] using heF_Ax.2.1)
                    (by simpa [hcR, stR] using heF_Ax.2.2.1)
                    (fun wl hwl => by simpa [Option.isSome_none, Bool.false_eq_true] using heF_Ax.2.2.2 wl hwl)
          · simp only [hpv, ↓reduceIte]
            have hstL_eq : (stAcc[iL]?).bind LDStepState.core = stL.core := by simp [stL, hiL_st]
            have hstR_eq : (stAcc[iR]?).bind LDStepState.core = stR.core := by simp [stR, hiR_st]
            rw [hstL_eq, hstR_eq]
            cases hcL : stL.core with
            | none =>
                cases hcR : stR.core with
                | none =>
                    rw [hcL, hcR] at heF_Ax
                    exact ⟨by simpa [hpv] using heF_Ax.1, by simpa [hpv] using heF_Ax.2.1,
                      by simpa [hpv] using heF_Ax.2.2.1, fun _ _ d hd => by cases hd⟩
                | some dR =>
                    have hRe := hluR.2.2.2 dR hcR; rw [hcL, hcR] at heF_Ax
                    simp only [Option.isSome_none, Option.isSome_some, hRe.2.1] at heF_Ax
                    by_cases hneg : ⟨piv, .neg⟩ ∈ dR
                    · simp only [hneg, decide_true, Bool.not_true, Bool.and_false, Bool.false_and,
                        Bool.false_or, hpv, ↓reduceIte, Bool.true_and, Bool.and_true] at heF_Ax ⊢
                      exact ⟨heF_Ax.1, heF_Ax.2.1, heF_Ax.2.2.1, fun _ _ d hd => by cases hd⟩
                    · simp only [hneg, decide_false, Bool.not_false, Bool.false_and, Bool.and_true,
                        Bool.true_and, hpv, ↓reduceIte] at heF_Ax ⊢
                      rw [← hcR]
                      exact ldResolve_side_direct (hbAcc iR hiR) hfb hf_ev (hrepAcc iR hiR) (hsubAcc iR hiR)
                        (hmP A x) (by simpa [hcR] using heF_Ax.1) heF_Ax.2.1 heF_Ax.2.2.1
                        (fun wl hwl => by simpa [Option.isSome_none, Bool.false_eq_true] using heF_Ax.2.2.2 wl hwl)
            | some dL =>
                have hLe := hluL.2.2.2 dL hcL
                cases hcR : stR.core with
                | none =>
                    rw [hcL, hcR] at heF_Ax
                    simp only [Option.isSome_none, Option.isSome_some, hLe.1] at heF_Ax
                    by_cases hpos : ⟨piv, .pos⟩ ∈ dL
                    · simp only [hpos, decide_true, Bool.not_true, Bool.and_false, Bool.false_and,
                        Bool.or_self, hpv, ↓reduceIte, Bool.true_and, Bool.and_true] at heF_Ax ⊢
                      exact ⟨heF_Ax.1, heF_Ax.2.1, heF_Ax.2.2.1, fun _ _ d hd => by cases hd⟩
                    · simp only [hpos, decide_false, Bool.not_false, Bool.true_and, Bool.false_and,
                        Bool.or_false, hpv, ↓reduceIte] at heF_Ax ⊢
                      rw [← hcL]
                      exact ldResolve_side_direct (hbAcc iL hiL) hfb hf_ev (hrepAcc iL hiL) (hsubAcc iL hiL)
                        (hmP A x) (by simpa [hcL] using heF_Ax.1) heF_Ax.2.1 heF_Ax.2.2.1
                        (fun wl hwl => by simpa [Option.isSome_none, Bool.false_eq_true] using heF_Ax.2.2.2 wl hwl)
                | some dR =>
                    have hRe := hluR.2.2.2 dR hcR; rw [hcL, hcR] at heF_Ax
                    simp only [Option.isSome_some, hLe.1, hRe.2.1] at heF_Ax
                    by_cases hpos : ⟨piv, .pos⟩ ∈ dL
                    · by_cases hneg : ⟨piv, .neg⟩ ∈ dR
                      · simp only [hpos, hneg, decide_true, Bool.not_true, Bool.and_false,
                          Bool.or_false, hpv, ↓reduceIte] at heF_Ax ⊢
                        refine ⟨by simpa using heF_Ax.1, by simpa using heF_Ax.2.1,
                          by simpa using heF_Ax.2.2.1, fun wl hwl d hd => ?_⟩
                        injection hd with hd_eq; subst hd_eq
                        have hwl_spec := heF_Ax.2.2.2 wl hwl
                        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hwl_spec
                        have hmg_mem := lits_find_mem (lits := pr.litsMerge) (wF := wFalse)
                          (hmapMg.symm ▸ hmapFin.symm ▸ List.mem_map.mpr ⟨wl, hwl, rfl⟩)
                        rcases hmg_mem with ⟨wmg, hwmg, hwmg_v, hmg_p, hmg_n, hmg_s⟩
                        have hmg_spec := heP.2.2.2.2.2.2.2 dL dR hcL hcR
                          (hndAcc iL hiL_st dL hcL) (hndAcc iR hiR_st dR hcR)
                          (hsubAcc iL hiL dL hcL) (hsubAcc iR hiR dR hcR) wmg hwmg
                        rw [hwmg_v] at hmg_spec
                        rw [hwl_spec.1, hwl_spec.2.1, hwl_spec.2.2, ← hmg_p, ← hmg_n, ← hmg_s]
                        exact hmg_spec
                      · simp only [hpos, hneg, decide_true, decide_false, Bool.not_true,
                          Bool.not_false, Bool.and_false, Bool.and_true, Bool.true_and,
                          hpv, ↓reduceIte] at heF_Ax ⊢
                        rw [← hcR]
                        exact ldResolve_side_direct (hbAcc iR hiR) hfb hf_ev (hrepAcc iR hiR) (hsubAcc iR hiR)
                          (hmP A x) (by simpa [hcR] using heF_Ax.1) (by simpa using heF_Ax.2.1)
                          (by simpa using heF_Ax.2.2.1)
                          (fun wl hwl => by simpa [Option.isSome_none, Bool.false_eq_true] using heF_Ax.2.2.2 wl hwl)
                    · simp only [hpos, decide_false, Bool.not_false, Bool.true_and, Bool.and_true,
                        Bool.not_true, Bool.false_and, Bool.or_false, hpv, ↓reduceIte] at heF_Ax ⊢
                      rw [← hcL]
                      exact ldResolve_side_direct (hbAcc iL hiL) hfb hf_ev (hrepAcc iL hiL) (hsubAcc iL hiL)
                        (hmP A x) (by simpa [hcL] using heF_Ax.1) (by simpa using heF_Ax.2.1)
                        (by simpa using heF_Ax.2.2.1)
                        (fun wl hwl => by simpa [Option.isSome_none, Bool.false_eq_true] using heF_Ax.2.2.2 wl hwl)

/-- Maximum literal count among all clauses derived in `steps`. -/
def ldMaxClauseLen (steps : List LDStep) : Nat :=
  (steps.map (fun s => s.clause.length)).foldl max 0

private theorem irCalc_foldl_max_ge_init (xs : List Nat) (init : Nat) :
    init ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
      exact Nat.le_trans (Nat.le_max_left _ _) (ih (max init x))

private theorem irCalc_mem_le_foldl_max {xs : List Nat} {k init : Nat} (hk : k ∈ xs) :
    k ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => cases hk
  | cons x xs ih =>
      rcases List.mem_cons.mp hk with rfl | hrest
      · exact Nat.le_trans (Nat.le_max_right _ _) (irCalc_foldl_max_ge_init xs _)
      · exact ih hrest

/-- Every step clause length is bounded by `ldMaxClauseLen steps`. -/
theorem clause_length_le_ldMaxClauseLen {steps : List LDStep} {s : LDStep}
    (hs : s ∈ steps) : s.clause.length ≤ ldMaxClauseLen steps :=
  irCalc_mem_le_foldl_max (List.mem_map.mpr ⟨s, hs, rfl⟩)

/-- Recursive helper advancing `LDWireStep` states along a list of `(LDStep, prevWireStep)` pairs. -/
def stepRestrictLDRoundWireAux (P : Prefix) (wFalse v₀ wV₀ : Nat) (cb : CBState)
    (acc : List LDWireStep) : List (LDStep × LDWireStep) → CBState × List LDWireStep
  | [] => (cb, acc)
  | sp :: rest =>
      let (c1, ws) := stepRestrictLDWire P wFalse v₀ wV₀ cb acc sp.1 sp.2
      stepRestrictLDRoundWireAux P wFalse v₀ wV₀ c1 (acc ++ [ws]) rest

/-- Advance all `LDWireStep` states across one restriction round `v₀ := wV₀`. -/
def stepRestrictLDRoundWire (P : Prefix) (wFalse v₀ wV₀ : Nat) (cb : CBState)
    (steps : List LDStep) (prev : List LDWireStep) : CBState × List LDWireStep :=
  stepRestrictLDRoundWireAux P wFalse v₀ wV₀ cb [] (steps.zip prev)

/-- Recursive helper mirroring `restrictLDRound` for prefix induction. -/
def restrictLDRoundAux (P : Prefix) (v₀ : Nat) (b : Bool) (acc : List LDStepState) :
    List (LDStep × LDStepState) → List LDStepState
  | [] => acc
  | sp :: rest => restrictLDRoundAux P v₀ b (acc ++ [stepRestrictLDState P v₀ b acc sp.1 sp.2]) rest

private theorem restrictLDRoundAux_eq_foldl (P : Prefix) (v₀ : Nat) (b : Bool)
    (acc : List LDStepState) (ps : List (LDStep × LDStepState)) :
    restrictLDRoundAux P v₀ b acc ps =
      ps.foldl (fun a sp => a ++ [stepRestrictLDState P v₀ b a sp.1 sp.2]) acc := by
  induction ps generalizing acc with
  | nil => rfl
  | cons sp rest ih => exact ih _

/-- Round invariant connecting symbolic `wsList : List LDWireStep` in `cb` with semantic
`st : List LDStepState` over `steps`. -/
def LDWireRoundInv (steps : List LDStep) (cb : CBState) (A : Word → Bool) (x : Word)
    (st : List LDStepState) (wsList : List LDWireStep) : Prop :=
  wsList.length = steps.length ∧
  st.length = steps.length ∧
  (∀ j (hj : j < wsList.length), (wsList[j]'hj).InBounds cb.gates.length) ∧
  (∀ j (hj : j < wsList.length), (wsList[j]'hj).lits.length ≤ ldMaxClauseLen steps) ∧
  (∀ j (hj : j < wsList.length) (hj' : j < steps.length),
    ∀ l ∈ (steps[j]'hj').clause, l.var ∈ (wsList[j]'hj).lits.map LDWireLit.var) ∧
  (∀ j (hj : j < wsList.length) (hj' : j < st.length),
    (wsList[j]'hj).Represents cb A x (st[j]'hj'))

/-- Monotonicity of `LDWireRoundInv` under gate-preserving `CBState` extensions. -/
theorem ldWireRoundInv_mono {steps : List LDStep} {cb₁ cb₂ : CBState}
    {A : Word → Bool} {x : Word} {st : List LDStepState} {wsList : List LDWireStep}
    (hle : cb₁.gates.length ≤ cb₂.gates.length)
    (hm : ∀ w, w < cb₁.gates.length → cb₂.evalAt A x w = cb₁.evalAt A x w)
    (hinv : LDWireRoundInv steps cb₁ A x st wsList) :
    LDWireRoundInv steps cb₂ A x st wsList :=
  ⟨hinv.1, hinv.2.1, fun j hj => ldWireStep_inBounds_mono hle (hinv.2.2.1 j hj),
   hinv.2.2.2.1, hinv.2.2.2.2.1,
   fun j hj hj' => ldWireStep_represents_mono (hinv.2.2.1 j hj) hm (hinv.2.2.2.2.2 j hj hj')⟩

/-- Round-0 invariant relating `initLDState` and `initLDWireState`. -/
theorem initLDWireState_inv {Φ : PCNF} {steps : List LDStep}
    {cb : CBState} {wTrue wFalse : Nat}
    (htb : wTrue < cb.gates.length) (hfb : wFalse < cb.gates.length)
    (ht_ev : ∀ A x, cb.evalAt A x wTrue = true)
    (hf_ev : ∀ A x, cb.evalAt A x wFalse = false) (A : Word → Bool) (x : Word) :
    LDWireRoundInv steps cb A x (initLDState Φ.qprefix steps)
      (initLDWireState Φ.qprefix steps cb wTrue wFalse) := by
  let st0 := initLDState Φ.qprefix steps
  have hlen_init : st0.length = steps.length := by
    dsimp only [st0, initLDState]
    suffices h : ∀ (ss : List LDStep) (acc : List LDStepState),
        (ss.foldl (fun a s => a ++ [stepInitLDState Φ.qprefix a s]) acc).length =
          acc.length + ss.length from by simpa using h steps []
    intro ss; induction ss with
    | nil => intro acc; simp
    | cons s rest ih =>
        intro acc
        simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
        omega
  change LDWireRoundInv steps cb A x st0 (initLDWireState Φ.qprefix steps cb wTrue wFalse)
  have hws_eq : initLDWireState Φ.qprefix steps cb wTrue wFalse =
      (steps.zip st0).map (fun sp => (initLDWireStep cb wTrue wFalse sp.2 sp.1.clause).2) := rfl
  rw [hws_eq]
  refine ⟨by simp [hlen_init], hlen_init, ?_, ?_, ?_, ?_⟩
  · intro j hj
    simp only [List.length_map, List.length_zip, hlen_init, Nat.min_self] at hj
    simp only [List.getElem_map, List.getElem_zip]
    exact (initLDWireStep_spec htb hfb ht_ev hf_ev _ _).2.1
  · intro j hj
    simp only [List.length_map, List.length_zip, hlen_init, Nat.min_self] at hj
    simp only [List.getElem_map, List.getElem_zip]
    simp only [initLDWireStep, List.length_map]
    exact clause_length_le_ldMaxClauseLen (List.getElem_mem hj)
  · intro j hj hj' l hl
    simp only [List.getElem_map, List.getElem_zip, initLDWireStep, List.map_map, Function.comp_def]
    exact List.mem_map.mpr ⟨l, hl, rfl⟩
  · intro j hj hj'
    simp only [List.getElem_map, List.getElem_zip]
    exact (initLDWireStep_spec htb hfb ht_ev hf_ev _ _).2.2.2 A x

private theorem restrictLDRoundAux_take_acc (P : Prefix) (v₀ : Nat) (b : Bool)
    (ps : List (LDStep × LDStepState)) (acc : List LDStepState) :
    (restrictLDRoundAux P v₀ b acc ps).take acc.length = acc := by
  induction ps generalizing acc with
  | nil => simp [restrictLDRoundAux]
  | cons p rest ih =>
      dsimp only [restrictLDRoundAux]
      have h1 := ih (acc ++ [stepRestrictLDState P v₀ b acc p.1 p.2])
      have hmin : min acc.length (acc ++ [stepRestrictLDState P v₀ b acc p.1 p.2]).length = acc.length := by
        simp
      have h2 := congrArg (List.take acc.length) h1
      rw [List.take_take, hmin, List.take_append_of_le_length (Nat.le_refl _)] at h2
      simpa using h2

private theorem roundStep_append_ok {cb cbk cb1 : CBState} {k M : Nat}
    {steps : List LDStep} {wsk : List LDWireStep} {stk : List LDStepState}
    {ws1 : LDWireStep} {st1 : LDStepState} {A : Word → Bool} {x : Word} {stepCost : Nat}
    (hk_lt : k < steps.length) (hlen_w : wsk.length = k) (hlen_s : stk.length = k)
    (hvc : cbk.varCount = cb.varCount) (hge : cb.gates.length ≤ cbk.gates.length)
    (hle : cbk.gates.length ≤ cb.gates.length + k * (130 * M + 60))
    (hm : ∀ A' x' w, w < cb.gates.length → cbk.evalAt A' x' w = cb.evalAt A' x' w)
    (hb_k : ∀ j (hj : j < wsk.length), (wsk[j]'hj).InBounds cbk.gates.length)
    (hlen_lits : ∀ j (hj : j < wsk.length), (wsk[j]'hj).lits.length ≤ M)
    (hcov_k : ∀ j (hj : j < wsk.length) (hj' : j < steps.length), ∀ l ∈ (steps[j]'hj').clause,
      l.var ∈ (wsk[j]'hj).lits.map LDWireLit.var)
    (hrep_k : ∀ j (hj : j < wsk.length) (hj' : j < stk.length),
      (wsk[j]'hj).Represents cbk A x (stk[j]'hj'))
    (hvc1 : cb1.varCount = cbk.varCount) (hge1 : cbk.gates.length ≤ cb1.gates.length)
    (hle1 : cb1.gates.length ≤ cbk.gates.length + stepCost) (hcost : stepCost ≤ 130 * M + 60)
    (hval1 : cb1.Valid) (hib1 : ws1.InBounds cb1.gates.length)
    (hm1 : ∀ A' x' w, w < cbk.gates.length → cb1.evalAt A' x' w = cbk.evalAt A' x' w)
    (hrep1 : ws1.Represents cb1 A x st1) (hlen1 : ws1.lits.length ≤ M)
    (hcov1 : ∀ l ∈ (steps[k]'hk_lt).clause, l.var ∈ ws1.lits.map LDWireLit.var) :
    let ws' := wsk ++ [ws1]
    let st' := stk ++ [st1]
    cb1.varCount = cb.varCount ∧
    cb.gates.length ≤ cb1.gates.length ∧
    cb1.gates.length ≤ cb.gates.length + (k + 1) * (130 * M + 60) ∧
    cb1.Valid ∧
    ws'.length = k + 1 ∧
    st'.length = k + 1 ∧
    (∀ A' x' w, w < cb.gates.length → cb1.evalAt A' x' w = cb.evalAt A' x' w) ∧
    (∀ j (hj : j < ws'.length), (ws'[j]'hj).InBounds cb1.gates.length) ∧
    (∀ j (hj : j < ws'.length), (ws'[j]'hj).lits.length ≤ M) ∧
    (∀ j (hj : j < ws'.length) (hj' : j < steps.length), ∀ l ∈ (steps[j]'hj').clause,
      l.var ∈ (ws'[j]'hj).lits.map LDWireLit.var) ∧
    (∀ j (hj : j < ws'.length) (hj' : j < st'.length),
      (ws'[j]'hj).Represents cb1 A x (st'[j]'hj')) := by
  have hw1 : (wsk ++ [ws1]).length = k + 1 := by simp [hlen_w]
  have hs1 : (stk ++ [st1]).length = k + 1 := by simp [hlen_s]
  refine ⟨hvc1.trans hvc, Nat.le_trans hge hge1, ?_, hval1, hw1, hs1,
    fun A' x' w hw => (hm1 A' x' w (Nat.lt_of_lt_of_le hw hge)).trans (hm A' x' w hw), ?_, ?_, ?_, ?_⟩
  · rw [Nat.succ_mul]; exact Nat.le_trans hle1 (by omega)
  · intro j hj
    by_cases hjk : j < k
    · rw [List.getElem_append_left (hlen_w ▸ hjk)]; exact ldWireStep_inBounds_mono hge1 (hb_k j (hlen_w ▸ hjk))
    · have : j = k := by rw [hw1] at hj; omega
      subst j; rw [List.getElem_append_right (by simp [hlen_w])]; simpa [hlen_w] using hib1
  · intro j hj
    by_cases hjk : j < k
    · rw [List.getElem_append_left (hlen_w ▸ hjk)]; exact hlen_lits j (hlen_w ▸ hjk)
    · have : j = k := by rw [hw1] at hj; omega
      subst j; rw [List.getElem_append_right (by simp [hlen_w])]; simpa [hlen_w] using hlen1
  · intro j hj hj' l hl
    by_cases hjk : j < k
    · rw [List.getElem_append_left (hlen_w ▸ hjk)]; exact hcov_k j (hlen_w ▸ hjk) hj' l hl
    · have : j = k := by rw [hw1] at hj; omega
      subst j; rw [List.getElem_append_right (by simp [hlen_w])]; simpa [hlen_w] using hcov1 l hl
  · intro j hj hj'
    by_cases hjk : j < k
    · have hjw : j < wsk.length := hlen_w ▸ hjk
      have hjs : j < stk.length := hlen_s ▸ hjk
      rw [List.getElem_append_left hjw, List.getElem_append_left hjs]
      exact ldWireStep_represents_mono (hb_k j hjw) (hm1 A x) (hrep_k j hjw hjs)
    · have : j = k := by rw [hw1] at hj; omega
      subst j; rw [List.getElem_append_right hlen_w.le, List.getElem_append_right hlen_s.le]
      simpa [hlen_w, hlen_s] using hrep1

/-- Round-transition invariant for `stepRestrictLDRoundWire` preserving `LDWireRoundInv` with
linear gate overhead per step. -/
theorem stepRestrictLDRoundWire_spec {Φ : PCNF} {steps : List LDStep}
    (hv : ldStepsValid Φ [] steps = true)
    {t t' : Nat} {a a' : QAssign} {b : Bool} {st : List LDStepState}
    (hst_inv : ldRoundInv Φ t a steps st)
    {cb : CBState} {wFalse v₀ wV₀ : Nat} {wsPrev : List LDWireStep}
    {A : Word → Bool} {x : Word}
    (hst'_inv : ldRoundInv Φ t' a' steps (restrictLDRound Φ.qprefix v₀ b steps st))
    (hcv : cb.Valid) (hfb : wFalse < cb.gates.length) (hwv : wV₀ < cb.gates.length)
    (hf_ev : cb.evalAt A x wFalse = false) (hv₀_ev : cb.evalAt A x wV₀ = b)
    (hwinv : LDWireRoundInv steps cb A x st wsPrev) :
    let (cb', ws') := stepRestrictLDRoundWire Φ.qprefix wFalse v₀ wV₀ cb steps wsPrev
    cb'.varCount = cb.varCount ∧
    cb.gates.length ≤ cb'.gates.length ∧
    cb'.gates.length ≤ cb.gates.length + steps.length * (130 * ldMaxClauseLen steps + 60) ∧
    cb'.Valid ∧
    (∀ A' x' w, w < cb.gates.length → cb'.evalAt A' x' w = cb.evalAt A' x' w) ∧
    LDWireRoundInv steps cb' A x (restrictLDRound Φ.qprefix v₀ b steps st) ws' := by
  have hval_at := ldStepsValid_indexed hv
  have hlen_zip : (steps.zip wsPrev).length = steps.length := by simp [hwinv.1]
  have hlen_st : st.length = steps.length := hwinv.2.1
  have hlen_zip_st : (steps.zip st).length = steps.length := by simp [hlen_st]
  have haux_app_w : ∀ ps xs c a₀,
      stepRestrictLDRoundWireAux Φ.qprefix wFalse v₀ wV₀ c a₀ (ps ++ xs) =
        let (c', a') := stepRestrictLDRoundWireAux Φ.qprefix wFalse v₀ wV₀ c a₀ ps
        stepRestrictLDRoundWireAux Φ.qprefix wFalse v₀ wV₀ c' a' xs := by
    intro ps; induction ps with
    | nil => intro xs c a₀; rfl
    | cons p ps ih' => intro xs c a₀; exact ih' xs _ _
  have haux_app_s : ∀ ps xs a₀,
      restrictLDRoundAux Φ.qprefix v₀ b a₀ (ps ++ xs) =
        restrictLDRoundAux Φ.qprefix v₀ b (restrictLDRoundAux Φ.qprefix v₀ b a₀ ps) xs := by
    intro ps; induction ps with
    | nil => intro xs a₀; rfl
    | cons p ps ih' => intro xs a₀; exact ih' xs _
  suffices hgen : ∀ (k : Nat) (hk : k ≤ steps.length),
      let (cbk, wsk) := stepRestrictLDRoundWireAux Φ.qprefix wFalse v₀ wV₀ cb []
        ((steps.zip wsPrev).take k)
      let stk := restrictLDRoundAux Φ.qprefix v₀ b [] ((steps.zip st).take k)
      cbk.varCount = cb.varCount ∧
      cb.gates.length ≤ cbk.gates.length ∧
      cbk.gates.length ≤ cb.gates.length + k * (130 * ldMaxClauseLen steps + 60) ∧
      cbk.Valid ∧
      wsk.length = k ∧
      stk.length = k ∧
      (∀ A' x' w, w < cb.gates.length → cbk.evalAt A' x' w = cb.evalAt A' x' w) ∧
      (∀ j (hj : j < wsk.length), (wsk[j]'hj).InBounds cbk.gates.length) ∧
      (∀ j (hj : j < wsk.length), (wsk[j]'hj).lits.length ≤ ldMaxClauseLen steps) ∧
      (∀ j (hj : j < wsk.length) (hj' : j < steps.length), ∀ l ∈ (steps[j]'hj').clause,
        l.var ∈ (wsk[j]'hj).lits.map LDWireLit.var) ∧
      (∀ j (hj : j < wsk.length) (hj' : j < stk.length),
        (wsk[j]'hj).Represents cbk A x (stk[j]'hj')) by
    have hfull := hgen steps.length (Nat.le_refl _)
    have ht1 : (steps.zip wsPrev).take steps.length = steps.zip wsPrev :=
      List.take_of_length_le (by omega)
    have ht2 : (steps.zip st).take steps.length = steps.zip st :=
      List.take_of_length_le (by omega)
    dsimp only [stepRestrictLDRoundWire]
    rw [ht1] at hfull
    rcases hfull with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    have hst_eq : restrictLDRound Φ.qprefix v₀ b steps st =
        restrictLDRoundAux Φ.qprefix v₀ b [] ((steps.zip st).take steps.length) := by
      dsimp only [restrictLDRound]
      rw [← restrictLDRoundAux_eq_foldl, ht2]
    rw [hst_eq]
    refine ⟨h1, h2, h3, h4, h7, h5, h6, h8, h9, h10, h11⟩
  intro k
  induction k with
  | zero =>
      intro _
      simp only [List.take_zero, stepRestrictLDRoundWireAux, restrictLDRoundAux, List.length_nil,
        Nat.zero_mul, Nat.add_zero]
      refine ⟨trivial, Nat.le_refl _, Nat.le_refl _, hcv, trivial, trivial, fun _ _ _ _ => trivial,
        fun _ hj => False.elim (Nat.not_lt_zero _ hj),
        fun _ hj => False.elim (Nat.not_lt_zero _ hj),
        fun _ hj => False.elim (Nat.not_lt_zero _ hj),
        fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | succ k ih =>
      intro hk
      have hk_lt : k < steps.length := hk
      have hk_le : k ≤ steps.length := Nat.le_of_lt hk
      rcases hprev : stepRestrictLDRoundWireAux Φ.qprefix wFalse v₀ wV₀ cb []
          ((steps.zip wsPrev).take k) with ⟨cbk, wsk⟩
      have spk := ih hk_le; rw [hprev] at spk; dsimp only at spk
      rcases spk with ⟨hvc, hge, hle, hval, hlen_w, hlen_s, hm, hb_k, hlen_lits, hcov_k, hrep_k⟩
      set stk := restrictLDRoundAux Φ.qprefix v₀ b [] ((steps.zip st).take k)
      set stNext := restrictLDRound Φ.qprefix v₀ b steps st
      have hstk_take : stNext.take k = stk := by
        have h1 : stNext = restrictLDRoundAux Φ.qprefix v₀ b stk ((steps.zip st).drop k) := by
          dsimp only [stNext, restrictLDRound]
          rw [← restrictLDRoundAux_eq_foldl]
          conv_lhs => rw [← List.take_append_drop k (steps.zip st)]
          rw [haux_app_s]
        rw [h1]
        have h2 := restrictLDRoundAux_take_acc Φ.qprefix v₀ b ((steps.zip st).drop k) stk
        simpa [hlen_s] using h2
      have htake_succ : ∀ {α : Type _} (xs : List α) {i : Nat} (hi : i < xs.length),
          xs.take (i + 1) = xs.take i ++ [xs[i]'hi] := by
        intro α xs
        induction xs with
        | nil => intro i hi; cases hi
        | cons x xs ih' =>
            intro i hi
            cases i with
            | zero => rfl
            | succ i' =>
                simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
                congr 1
                exact ih' (Nat.lt_of_succ_lt_succ hi)
      have h_take_ws : (steps.zip wsPrev).take (k + 1) =
          (steps.zip wsPrev).take k ++ [(steps[k]'hk_lt, wsPrev[k]'(hwinv.1 ▸ hk_lt))] := by
        rw [htake_succ (steps.zip wsPrev) (by omega)]
        simp [List.getElem_zip]
      have h_take_st : (steps.zip st).take (k + 1) =
          (steps.zip st).take k ++ [(steps[k]'hk_lt, st[k]'(hlen_st ▸ hk_lt))] := by
        rw [htake_succ (steps.zip st) (by omega)]
        simp [List.getElem_zip]
      dsimp only
      rw [h_take_ws, h_take_st, haux_app_w, haux_app_s, hprev]
      dsimp only [stepRestrictLDRoundWireAux, restrictLDRoundAux]
      have hm_k := hm A x
      have hf_k : cbk.evalAt A x wFalse = false := (hm A x wFalse hfb).trans hf_ev
      have hv_k : cbk.evalAt A x wV₀ = b := (hm A x wV₀ hwv).trans hv₀_ev
      have hfb_k : wFalse < cbk.gates.length := Nat.lt_of_lt_of_le hfb hge
      have hwv_k : wV₀ < cbk.gates.length := Nat.lt_of_lt_of_le hwv hge
      have hprev_ib : (wsPrev[k]'(hwinv.1 ▸ hk_lt)).InBounds cbk.gates.length :=
        ldWireStep_inBounds_mono hge (hwinv.2.2.1 k (hwinv.1 ▸ hk_lt))
      have hprev_rep : (wsPrev[k]'(hwinv.1 ▸ hk_lt)).Represents cbk A x (st[k]'(hlen_st ▸ hk_lt)) :=
        ldWireStep_represents_mono (hwinv.2.2.1 k (hwinv.1 ▸ hk_lt)) hm_k
          (hwinv.2.2.2.2.2 k (hwinv.1 ▸ hk_lt) (hlen_st ▸ hk_lt))
      have hprev_sub : ∀ d, (st[k]'(hlen_st ▸ hk_lt)).core = some d →
          ∀ l ∈ d, l.var ∈ (wsPrev[k]'(hwinv.1 ▸ hk_lt)).lits.map LDWireLit.var := by
        intro d hd l hl
        have happrox := (hst_inv.2.2 k hk_lt).2.2.2.1 d hd
        obtain ⟨l', hl'c, hll'⟩ := happrox.2.1 l hl
        rw [hll'.1]
        exact hwinv.2.2.2.2.1 k (hwinv.1 ▸ hk_lt) hk_lt l' hl'c
      have hlen_ws : wsk.length = stk.length := by omega
      have hnd_stk : ∀ j (hj : j < stk.length), ∀ d, (stk[j]'hj).core = some d →
          (d.map LDLit.var).Nodup := by
        intro j hj d hd
        have hj_st : j < steps.length := by omega
        have hj_inv : j < stNext.length := hst'_inv.1 ▸ hj_st
        have hget : stk[j]'hj = stNext[j]'hj_inv := by
          have htk := congrArg (fun l => l[j]?) hstk_take
          rw [List.getElem?_take_of_lt (show j < k by omega),
            List.getElem?_eq_getElem hj_inv, List.getElem?_eq_getElem hj] at htk
          exact Option.some.inj htk.symm
        rw [hget] at hd
        exact (hst'_inv.2.2 j hj_st).2.2.2.1 d hd |>.2.2.2.1
      have hsub_stk : ∀ j (hj : j < wsk.length), ∀ d,
          (stk[j]'(hlen_ws ▸ hj)).core = some d →
          ∀ l ∈ d, l.var ∈ (wsk[j]'hj).lits.map LDWireLit.var := by
        intro j hj d hd l hl
        have hj_st : j < steps.length := by omega
        have hj_inv : j < stNext.length := hst'_inv.1 ▸ hj_st
        have hget : stk[j]'(hlen_ws ▸ hj) = stNext[j]'hj_inv := by
          have htk := congrArg (fun l => l[j]?) hstk_take
          rw [List.getElem?_take_of_lt (show j < k by omega),
            List.getElem?_eq_getElem hj_inv, List.getElem?_eq_getElem (hlen_ws ▸ hj)] at htk
          exact Option.some.inj htk.symm
        rw [hget] at hd
        have happrox := (hst'_inv.2.2 j hj_st).2.2.2.1 d hd |>.2.1
        obtain ⟨l', hl'c, hll'⟩ := happrox l hl
        rw [hll'.1]
        exact hcov_k j (by omega) hj_st l' hl'c
      have hstep_val := hval_at k hk_lt
      cases hstep_eq : steps[k]'hk_lt with
      | axiomClause c =>
          have hsp := stepRestrictLDWire_axiom_spec (P := Φ.qprefix) (v₀ := v₀) (wsAcc := wsk) (c := c)
            hval hfb_k hwv_k hprev_ib hf_k hv_k hprev_rep hprev_sub
          rcases hstep_wire : stepRestrictLDWire Φ.qprefix wFalse v₀ wV₀ cbk wsk (.axiomClause c)
              (wsPrev[k]'(hwinv.1 ▸ hk_lt)) with ⟨cb1, ws1⟩
          rw [hstep_wire] at hsp; dsimp only at hsp
          rcases hsp with ⟨hvc1, hge1, hle1, hval1, hib1, hmap1, hm1, hrep1⟩
          have hlen1 : ws1.lits.length ≤ ldMaxClauseLen steps := by
            have := congrArg List.length hmap1; simp only [List.length_map] at this
            rw [this]; exact hwinv.2.2.2.1 k (hwinv.1 ▸ hk_lt)
          exact roundStep_append_ok hk_lt hlen_w hlen_s hvc hge hle hm hb_k hlen_lits hcov_k hrep_k
            hvc1 hge1 hle1 (by omega) hval1 hib1 hm1 hrep1 hlen1
            (fun l hl => by rw [hmap1]; exact hwinv.2.2.2.2.1 k (hwinv.1 ▸ hk_lt) hk_lt l hl)
      | univRed u₀ idx qc =>
          obtain ⟨hidx, _, _, _⟩ := (hst_inv.2.2 k hk_lt).2.1 u₀ idx qc hstep_eq
          have hidx_w : idx < wsk.length := hlen_w ▸ hidx
          rw [hstep_eq] at hstep_val; dsimp only [LDStep.isValid] at hstep_val
          set tcs := (steps.take k).map LDStep.clause
          have htake_idx : tcs[idx]? = some (steps[idx]'(Nat.lt_trans hidx hk_lt)).clause := by
            simp [tcs, List.getElem?_take_of_lt hidx, List.getElem?_eq_getElem (Nat.lt_trans hidx hk_lt)]
          rw [htake_idx] at hstep_val; simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep_val
          have hqc_eq : qc = ((steps[idx]'(Nat.lt_trans hidx hk_lt)).clause).filter (fun l => l.var != u₀) :=
            hstep_val.2
          have hsp := stepRestrictLDWire_univRed_spec (P := Φ.qprefix) (v₀ := v₀) (wV₀ := wV₀) (b := b)
            (u₀ := u₀) (idx := idx) (qc := qc)
            (prev := wsPrev[k]'(hwinv.1 ▸ hk_lt)) (prevSt := st[k]'(hlen_st ▸ hk_lt))
            hval hfb_k hlen_ws hb_k hf_k (fun j hj => hrep_k j hj (hlen_ws ▸ hj))
          rcases hstep_wire : stepRestrictLDWire Φ.qprefix wFalse v₀ wV₀ cbk wsk (.univRed u₀ idx qc)
              (wsPrev[k]'(hwinv.1 ▸ hk_lt)) with ⟨cb1, ws1⟩
          rw [hstep_wire] at hsp; dsimp only at hsp
          rcases hsp with ⟨hvc1, hge1, hle1, hval1, hib1, hm1, hrep1, hmap_fn⟩
          have hmap1 := hmap_fn hidx_w
          have hlen1 : ws1.lits.length ≤ ldMaxClauseLen steps := by
            have := congrArg List.length hmap1; simp only [List.length_map] at this
            rw [this]; exact hlen_lits idx hidx_w
          exact roundStep_append_ok hk_lt hlen_w hlen_s hvc hge hle hm hb_k hlen_lits hcov_k hrep_k
            hvc1 hge1 hle1 (by omega) hval1 hib1 hm1 hrep1 hlen1
            (fun l hl => by
              rw [hmap1]; rw [hstep_eq] at hl; dsimp only [LDStep.clause] at hl; rw [hqc_eq] at hl
              exact hcov_k idx hidx_w (Nat.lt_trans hidx hk_lt) l (List.mem_of_mem_filter hl))
      | ldResolve piv iL iR qc =>
          obtain ⟨hiL, hiR, _, _⟩ := (hst_inv.2.2 k hk_lt).2.2.1 piv iL iR qc hstep_eq
          have hiL_w : iL < wsk.length := hlen_w ▸ hiL; have hiR_w : iR < wsk.length := hlen_w ▸ hiR
          have hqc_len : qc.length ≤ ldMaxClauseLen steps := by
            have hcl : qc = (steps[k]'hk_lt).clause := by rw [hstep_eq]; rfl
            rw [hcl]; exact clause_length_le_ldMaxClauseLen (List.getElem_mem hk_lt)
          have hsp := stepRestrictLDWire_ldResolve_spec (P := Φ.qprefix) (v₀ := v₀) (piv := piv) (qc := qc)
            hval hfb_k hwv_k hlen_ws hiL_w hiR_w hprev_ib hb_k
            hf_k hv_k hprev_rep (fun j hj => hrep_k j hj (hlen_ws ▸ hj)) hnd_stk hsub_stk
          rcases hstep_wire : stepRestrictLDWire Φ.qprefix wFalse v₀ wV₀ cbk wsk (.ldResolve piv iL iR qc)
              (wsPrev[k]'(hwinv.1 ▸ hk_lt)) with ⟨cb1, ws1⟩
          rw [hstep_wire] at hsp; dsimp only at hsp
          rcases hsp with ⟨hvc1, hge1, hle1, hval1, hib1, hmap1, hm1, hrep1⟩
          have hlen1 : ws1.lits.length ≤ ldMaxClauseLen steps := by
            have := congrArg List.length hmap1; simp only [List.length_map] at this
            rw [this]; exact hqc_len
          exact roundStep_append_ok hk_lt hlen_w hlen_s hvc hge hle hm hb_k hlen_lits hcov_k hrep_k
            hvc1 hge1 hle1 (by omega) hval1 hib1 hm1 hrep1 hlen1
            (fun l hl => by rw [hmap1]; rw [hstep_eq] at hl; exact List.mem_map.mpr ⟨l, hl, rfl⟩)

/-- Test whether step `ws`'s active core represents the empty clause `some []`. -/
def isCoreEmptyWire (cb : CBState) (ws : LDWireStep) : CBState × Nat :=
  let (c1, wHasAny) := cb.mkAny (ws.lits.flatMap fun wl => [wl.wPos, wl.wNeg, wl.wStar])
  let (c2, wNoLit) := c1.mkNot wHasAny
  c2.mkAnd ws.wActive wNoLit

private theorem isCoreEmptyWire_spec {cb : CBState} {ws : LDWireStep} {sk : LDStepState}
    {A : Word → Bool} {x : Word}
    (hv : cb.Valid) (hb : ws.InBounds cb.gates.length)
    (hrep : ws.Represents cb A x sk)
    (hsub : ∀ d, sk.core = some d → ∀ l ∈ d, l.var ∈ ws.lits.map LDWireLit.var) :
    let (cb', wOut) := isCoreEmptyWire cb ws
    cb'.varCount = cb.varCount ∧
    cb.gates.length ≤ cb'.gates.length ∧
    cb'.gates.length ≤ cb.gates.length + (12 * ws.lits.length + 6) ∧
    cb'.Valid ∧
    wOut < cb'.gates.length ∧
    (∀ A' x' w, w < cb.gates.length → cb'.evalAt A' x' w = cb.evalAt A' x' w) ∧
    cb'.evalAt A x wOut = decide (sk.core = some []) := by
  dsimp only [isCoreEmptyWire]
  set wireList := ws.lits.flatMap fun wl => [wl.wPos, wl.wNeg, wl.wStar]
  have hwl_len : wireList.length = 3 * ws.lits.length := by
    dsimp only [wireList]
    clear hsub hrep hb hv
    induction ws.lits with
    | nil => rfl
    | cons wl wls ih => simp [List.flatMap_cons, ih]; omega
  have hwl_b : ∀ w ∈ wireList, w < cb.gates.length := by
    intro w hw
    rcases List.mem_flatMap.mp hw with ⟨wl, hwl, hw_in⟩
    have hwb := hb.2.2.2 wl hwl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw_in
    rcases hw_in with rfl | rfl | rfl <;> omega
  rcases h1 : cb.mkAny wireList with ⟨c1, wAny⟩
  have sp1 := cbState_mkAny_spec cb wireList hv hwl_b; rw [h1] at sp1; dsimp only at sp1
  rcases sp1 with ⟨hvc1, hge1, hle1, hval1, hw1, hm1, hev1⟩
  rcases h2 : c1.mkNot wAny with ⟨c2, wNo⟩
  have sp2 := cbState_mkNot_spec c1 wAny hval1 hw1; rw [h2] at sp2; dsimp only at sp2
  rcases sp2 with ⟨hvc2, hge2, hle2, hval2, hw2, hm2, hev2⟩
  rcases h3 : c2.mkAnd ws.wActive wNo with ⟨c3, wOut⟩
  have sp3 := cbState_mkAnd_spec c2 ws.wActive wNo hval2
    (by have := hb.1; omega) hw2
  rw [h3] at sp3; dsimp only at sp3
  rcases sp3 with ⟨hvc3, hge3, hle3, hval3, hw3, hm3, hev3⟩
  dsimp only
  refine ⟨hvc3.trans (hvc2.trans hvc1), by omega, ?_, hval3, hw3, fun A' x' w hw => ?_, ?_⟩
  · rw [hwl_len] at hle1; omega
  · rw [hm3 A' x' w (by omega), hm2 A' x' w (by omega), hm1 A' x' w hw]
  · rw [hev3 A x, hm2 A x ws.wActive (by have := hb.1; omega),
      hm1 A x ws.wActive hb.1, hev2 A x, hev1 A x, hrep.1]
    cases hc : sk.core with
    | none => simp
    | some d =>
        simp only [Option.isSome_some, Bool.true_and, Option.some.injEq]
        cases hd : d with
        | nil =>
            simp only [decide_true]
            suffices hfalse : wireList.any (fun w => cb.evalAt A x w) = false by simp [hfalse]
            rw [Bool.eq_false_iff]; intro htr
            rcases List.any_eq_true.mp htr with ⟨w, hw_in, hwe⟩
            rcases List.mem_flatMap.mp hw_in with ⟨wl, hwl, hw_mem⟩
            have hwl_spec := hrep.2.2.2 wl hwl d hc
            rw [hd] at hwl_spec
            simp only [List.not_mem_nil, decide_false] at hwl_spec
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw_mem
            rcases hw_mem with rfl | rfl | rfl <;>
              [rw [hwl_spec.1] at hwe; rw [hwl_spec.2.1] at hwe; rw [hwl_spec.2.2] at hwe] <;>
              cases hwe
        | cons l ls =>
            have hne : l :: ls ≠ [] := List.cons_ne_nil _ _
            simp only [decide_eq_false hne]
            suffices htrue : wireList.any (fun w => cb.evalAt A x w) = true by simp [htrue]
            refine List.any_eq_true.mpr ?_
            have hl_in : l ∈ d := by rw [hd]; exact List.mem_cons_self
            obtain ⟨wl, hwl, hwlv⟩ := List.mem_map.mp (hsub d hc l hl_in)
            have hwl_spec := hrep.2.2.2 wl hwl d hc
            rcases l with ⟨lv, lp⟩
            dsimp only at hwlv
            subst hwlv
            cases lp with
            | pos =>
                refine ⟨wl.wPos, List.mem_flatMap.mpr ⟨wl, hwl, by simp⟩, ?_⟩
                rw [hwl_spec.1]; exact decide_eq_true hl_in
            | neg =>
                refine ⟨wl.wNeg, List.mem_flatMap.mpr ⟨wl, hwl, by simp⟩, ?_⟩
                rw [hwl_spec.2.1]; exact decide_eq_true hl_in
            | star =>
                refine ⟨wl.wStar, List.mem_flatMap.mpr ⟨wl, hwl, by simp⟩, ?_⟩
                rw [hwl_spec.2.2]; exact decide_eq_true hl_in

/-- Multiplex a priority list of `(wCond, wVal)` pairs in order, defaulting to `wFalse`. -/
def evalFirstWireMux (cb : CBState) (wFalse : Nat) : List (Nat × Nat) → CBState × Nat
  | [] => (cb, wFalse)
  | p :: rest =>
      let (c1, wRest) := evalFirstWireMux cb wFalse rest
      c1.mkIte p.1 p.2 wRest

private theorem evalFirstWireMux_spec {cb : CBState} {wFalse : Nat}
    (hv : cb.Valid) (hfb : wFalse < cb.gates.length)
    (ps : List (Nat × Nat)) (hps : ∀ p ∈ ps, p.1 < cb.gates.length ∧ p.2 < cb.gates.length) :
    let (cb', wOut) := evalFirstWireMux cb wFalse ps
    cb'.varCount = cb.varCount ∧
    cb.gates.length ≤ cb'.gates.length ∧
    cb'.gates.length ≤ cb.gates.length + 7 * ps.length ∧
    cb'.Valid ∧
    wOut < cb'.gates.length ∧
    (∀ A' x' w, w < cb.gates.length → cb'.evalAt A' x' w = cb.evalAt A' x' w) ∧
    ∀ A x, cb'.evalAt A x wOut =
      match ps.find? (fun p => cb.evalAt A x p.1) with
      | some p => cb.evalAt A x p.2
      | none => cb.evalAt A x wFalse := by
  induction ps with
  | nil =>
      dsimp only [evalFirstWireMux]
      exact ⟨rfl, Nat.le_refl _, by omega, hv, hfb, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  | cons p rest ih =>
      have hp0 := hps p List.mem_cons_self
      have hsp1 := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
      dsimp only [evalFirstWireMux]
      rcases h1 : evalFirstWireMux cb wFalse rest with ⟨c1, wRest⟩
      rw [h1] at hsp1; dsimp only at hsp1
      rcases hsp1 with ⟨hvc1, hge1, hle1, hval1, hwR1, hm1, hev1⟩
      rcases h2 : c1.mkIte p.1 p.2 wRest with ⟨c2, wOut⟩
      have hsp2 := cbState_mkIte_spec c1 p.1 p.2 wRest hval1
        (by omega) (by omega) hwR1
      rw [h2] at hsp2; dsimp only at hsp2
      rcases hsp2 with ⟨hvc2, hge2, hle2, hval2, hwO2, hm2, hev2⟩
      dsimp only
      refine ⟨hvc2.trans hvc1, by omega, by simp only [List.length_cons]; omega,
        hval2, hwO2, fun A' x' w hw => ?_, fun A x => ?_⟩
      · rw [hm2 A' x' w (by omega), hm1 A' x' w hw]
      · rw [hev2 A x, hm1 A x p.1 hp0.1, hm1 A x p.2 hp0.2, hev1 A x]
        dsimp only [List.find?]
        cases cb.evalAt A x p.1 <;> rfl

/-- Construct the `(wCond, wDec)` decision pair for step `k` at universal variable `targetU`. -/
def buildLDDecisionPair (P : Prefix) (wFalse : Nat) (wsList : List LDWireStep) (targetU : Nat)
    (cb : CBState) (s : LDStep) (ws : LDWireStep) : CBState × (Nat × Nat) :=
  let (c1, wCond) := isCoreEmptyWire cb ws
  match s with
  | .univRed u₀ idx _ =>
      if levelOf P u₀ ≤ levelOf P targetU then
        let wsIdx := (wsList[idx]?).getD ⟨wFalse, wFalse, wFalse, []⟩
        let wPos := (wsIdx.lookupWires wFalse targetU).1
        let (c2, wNotPos) := c1.mkNot wPos
        let (c3, wDec) := c2.mkAnd wsIdx.wActive wNotPos
        (c3, (wCond, wDec))
      else
        (c1, (wCond, wFalse))
  | _ => (c1, (wCond, wFalse))

/-- Accumulate `(wCond, wDec)` pairs across steps `0 .. steps.length - 1`. -/
def buildLDDecisionPairs (P : Prefix) (wFalse : Nat) (wsList : List LDWireStep) (targetU : Nat)
    (cb : CBState) : List (LDStep × LDWireStep) → CBState × List (Nat × Nat)
  | [] => (cb, [])
  | sw :: rest =>
      let (c1, p) := buildLDDecisionPair P wFalse wsList targetU cb sw.1 sw.2
      let (c2, ps) := buildLDDecisionPairs P wFalse wsList targetU c1 rest
      (c2, p :: ps)

/-- Circuit gadget evaluating `evalLDQResDecision P steps st targetU` via wire priority muxing. -/
def evalLDWireDecision (P : Prefix) (wFalse : Nat) (cb : CBState)
    (steps : List LDStep) (wsList : List LDWireStep) (targetU : Nat) : CBState × Nat :=
  let (c1, ps) := buildLDDecisionPairs P wFalse wsList targetU cb (steps.zip wsList)
  evalFirstWireMux c1 wFalse ps

/-- Pure semantic decision value of a single `LDStep` at universal variable `targetU` under `st`. -/
def ldStepDecisionVal (P : Prefix) (st : List LDStepState) (targetU : Nat) : LDStep → Bool
  | .univRed u₀ idx _ =>
      if levelOf P u₀ ≤ levelOf P targetU then
        match st[idx]?.bind LDStepState.core with
        | some d₀ => !decide (⟨targetU, .pos⟩ ∈ d₀)
        | none => false
      else false
  | _ => false

private theorem buildLDDecisionPair_spec {P : Prefix} {wFalse targetU : Nat}
    {wsList : List LDWireStep} {stList : List LDStepState}
    {cb : CBState} {s : LDStep} {ws : LDWireStep} {sk : LDStepState}
    {A : Word → Bool} {x : Word}
    (hv : cb.Valid) (hfb : wFalse < cb.gates.length)
    (hf_ev : cb.evalAt A x wFalse = false)
    (hlen : wsList.length = stList.length)
    (hbList : ∀ j (hj : j < wsList.length), (wsList[j]'hj).InBounds cb.gates.length)
    (hrepList : ∀ j (hj : j < wsList.length),
      (wsList[j]'hj).Represents cb A x (stList[j]'(hlen ▸ hj)))
    (hsubList : ∀ j (hj : j < wsList.length), ∀ d, (stList[j]'(hlen ▸ hj)).core = some d →
      ∀ l ∈ d, l.var ∈ (wsList[j]'hj).lits.map LDWireLit.var)
    (hb : ws.InBounds cb.gates.length)
    (hrep : ws.Represents cb A x sk)
    (hsub : ∀ d, sk.core = some d → ∀ l ∈ d, l.var ∈ ws.lits.map LDWireLit.var)
    (hidx_lt : ∀ u₀ idx qc, s = .univRed u₀ idx qc → idx < wsList.length) :
    let (cb', p) := buildLDDecisionPair P wFalse wsList targetU cb s ws
    cb'.varCount = cb.varCount ∧
    cb.gates.length ≤ cb'.gates.length ∧
    cb'.gates.length ≤ cb.gates.length + (12 * ws.lits.length + 8) ∧
    cb'.Valid ∧
    p.1 < cb'.gates.length ∧
    p.2 < cb'.gates.length ∧
    (∀ A' x' w, w < cb.gates.length → cb'.evalAt A' x' w = cb.evalAt A' x' w) ∧
    cb'.evalAt A x p.1 = decide (sk.core = some []) ∧
    cb'.evalAt A x p.2 = ldStepDecisionVal P stList targetU s := by
  cases s with
  | axiomClause c =>
      dsimp only [buildLDDecisionPair, ldStepDecisionVal]
      rcases h1 : isCoreEmptyWire cb ws with ⟨c1, wCond⟩
      have sp1 := isCoreEmptyWire_spec hv hb hrep hsub; rw [h1] at sp1; dsimp only at sp1
      rcases sp1 with ⟨hvc1, hge1, hle1, hval1, hwC1, hm1, hevC1⟩
      dsimp only
      exact ⟨hvc1, hge1, by omega, hval1, hwC1, by omega, hm1, hevC1, (hm1 A x wFalse hfb).trans hf_ev⟩
  | ldResolve piv iL iR qc =>
      dsimp only [buildLDDecisionPair, ldStepDecisionVal]
      rcases h1 : isCoreEmptyWire cb ws with ⟨c1, wCond⟩
      have sp1 := isCoreEmptyWire_spec hv hb hrep hsub; rw [h1] at sp1; dsimp only at sp1
      rcases sp1 with ⟨hvc1, hge1, hle1, hval1, hwC1, hm1, hevC1⟩
      dsimp only
      exact ⟨hvc1, hge1, by omega, hval1, hwC1, by omega, hm1, hevC1, (hm1 A x wFalse hfb).trans hf_ev⟩
  | univRed u₀ idx qc =>
      dsimp only [buildLDDecisionPair, ldStepDecisionVal]
      rcases h1 : isCoreEmptyWire cb ws with ⟨c1, wCond⟩
      have sp1 := isCoreEmptyWire_spec hv hb hrep hsub; rw [h1] at sp1; dsimp only at sp1
      rcases sp1 with ⟨hvc1, hge1, hle1, hval1, hwC1, hm1, hevC1⟩
      dsimp only
      by_cases hlev : levelOf P u₀ ≤ levelOf P targetU
      · simp only [hlev, ↓reduceIte]
        have hidx := hidx_lt u₀ idx qc rfl
        have hidx_st : idx < stList.length := hlen ▸ hidx
        rw [List.getElem?_eq_getElem hidx, Option.getD_some]
        have hwb := ldWireStep_lookupWires_bounds (hbList idx hidx) hfb targetU
        have hw_spec := ldWireStep_lookupWires_spec (hbList idx hidx) hfb hf_ev
          (hrepList idx hidx) (hsubList idx hidx) targetU
        rcases hlu_eq : (wsList[idx]'hidx).lookupWires wFalse targetU with ⟨wPos, wNeg, wStar⟩
        rw [hlu_eq] at hwb hw_spec
        dsimp only at hwb hw_spec
        rcases h2 : c1.mkNot wPos with ⟨c2, wNotPos⟩
        have sp2 := cbState_mkNot_spec c1 wPos hval1 (by have := hwb.1; omega)
        rw [h2] at sp2; dsimp only at sp2
        rcases sp2 with ⟨hvc2, hge2, hle2, hval2, hwN2, hm2, hev2⟩
        rcases h3 : c2.mkAnd (wsList[idx]'hidx).wActive wNotPos with ⟨c3, wDec⟩
        have hwAct_b : (wsList[idx]'hidx).wActive < c2.gates.length := by
          have := (hbList idx hidx).1; omega
        have sp3 := cbState_mkAnd_spec c2 (wsList[idx]'hidx).wActive wNotPos hval2 hwAct_b hwN2
        rw [h3] at sp3; dsimp only at sp3
        rcases sp3 with ⟨hvc3, hge3, hle3, hval3, hwD3, hm3, hev3⟩
        dsimp only
        refine ⟨hvc3.trans (hvc2.trans hvc1), by omega, by omega, hval3,
          by omega, hwD3, fun A' x' w hw => ?_, ?_, ?_⟩
        · rw [hm3 A' x' w (by omega), hm2 A' x' w (by omega), hm1 A' x' w hw]
        · rw [hm3 A x wCond (by omega), hm2 A x wCond hwC1, hevC1]
        · rw [hev3 A x, hm2 A x (wsList[idx]'hidx).wActive (by have := (hbList idx hidx).1; omega),
            hm1 A x (wsList[idx]'hidx).wActive (hbList idx hidx).1, hev2 A x,
            hm1 A x wPos hwb.1, List.getElem?_eq_getElem hidx_st]
          dsimp only [Option.bind]
          rw [(hrepList idx hidx).1]
          cases hc₀ : (stList[idx]'hidx_st).core with
          | none => simp
          | some d₀ =>
              have hpos := (hw_spec.2.2.2 d₀ hc₀).1
              rw [hpos]
              rfl
      · simp only [hlev, ↓reduceIte]
        exact ⟨hvc1, hge1, by omega, hval1, hwC1, by omega, hm1, hevC1, (hm1 A x wFalse hfb).trans hf_ev⟩

/-- Circuit-level simulation theorem for `evalLDWireDecision`, matching `evalLDQResDecision`
in polynomial gate overhead `≤ steps.length * (12 * ldMaxClauseLen steps + 15)`. -/
theorem evalLDWireDecision_spec {Φ : PCNF} {steps : List LDStep}
    {t : Nat} {a : QAssign} {st : List LDStepState}
    (hst_inv : ldRoundInv Φ t a steps st)
    {cb : CBState} {wFalse targetU : Nat} {wsList : List LDWireStep}
    {A : Word → Bool} {x : Word}
    (hv : cb.Valid) (hfb : wFalse < cb.gates.length)
    (hf_ev : cb.evalAt A x wFalse = false)
    (hwinv : LDWireRoundInv steps cb A x st wsList) :
    let (cb', wOut) := evalLDWireDecision Φ.qprefix wFalse cb steps wsList targetU
    cb'.varCount = cb.varCount ∧
    cb.gates.length ≤ cb'.gates.length ∧
    cb'.gates.length ≤ cb.gates.length + steps.length * (12 * ldMaxClauseLen steps + 15) ∧
    cb'.Valid ∧
    wOut < cb'.gates.length ∧
    (∀ A' x' w, w < cb.gates.length → cb'.evalAt A' x' w = cb.evalAt A' x' w) ∧
    cb'.evalAt A x wOut = evalLDQResDecision Φ.qprefix steps st targetU := by
  have hlen_ws : wsList.length = steps.length := hwinv.1
  have hlen_st : st.length = steps.length := hwinv.2.1
  have hlen_wst : wsList.length = st.length := by omega
  have hsubList : ∀ j (hj : j < wsList.length), ∀ d, (st[j]'(hlen_wst ▸ hj)).core = some d →
      ∀ l ∈ d, l.var ∈ (wsList[j]'hj).lits.map LDWireLit.var := by
    intro j hj d hd l hl
    have hj_s : j < steps.length := hlen_ws ▸ hj
    have happrox := (hst_inv.2.2 j hj_s).2.2.2.1 d hd |>.2.1
    obtain ⟨l', hl'c, hll'⟩ := happrox l hl
    rw [hll'.1]
    exact hwinv.2.2.2.2.1 j hj hj_s l' hl'c
  suffices hgen : ∀ (k : Nat) (hk : k ≤ steps.length) (c0 : CBState),
      c0.varCount = cb.varCount →
      cb.gates.length ≤ c0.gates.length →
      c0.Valid →
      (∀ A' x' w, w < cb.gates.length → c0.evalAt A' x' w = cb.evalAt A' x' w) →
      let (c1, ps) := buildLDDecisionPairs Φ.qprefix wFalse wsList targetU c0
        ((steps.zip wsList).drop (steps.length - k))
      c1.varCount = c0.varCount ∧
      c0.gates.length ≤ c1.gates.length ∧
      c1.gates.length ≤ c0.gates.length + k * (12 * ldMaxClauseLen steps + 8) ∧
      c1.Valid ∧
      ps.length = k ∧
      (∀ p ∈ ps, p.1 < c1.gates.length ∧ p.2 < c1.gates.length) ∧
      (∀ A' x' w, w < c0.gates.length → c1.evalAt A' x' w = c0.evalAt A' x' w) ∧
      ∀ idx (hidx : idx < k) (p : Nat × Nat), ps[idx]? = some p →
        let j := steps.length - k + idx
        have hj_s : j < steps.length := by omega
        have hj_st : j < st.length := hlen_st ▸ hj_s
        c1.evalAt A x p.1 = decide ((st[j]'hj_st).core = some []) ∧
        c1.evalAt A x p.2 = ldStepDecisionVal Φ.qprefix st targetU (steps[j]'hj_s) by
    have hfull := hgen steps.length (Nat.le_refl _) cb rfl (Nat.le_refl _) hv (fun _ _ _ _ => rfl)
    have hdrop0 : (steps.zip wsList).drop (steps.length - steps.length) = steps.zip wsList := by
      simp
    rw [hdrop0] at hfull
    dsimp only [evalLDWireDecision]
    rcases h1 : buildLDDecisionPairs Φ.qprefix wFalse wsList targetU cb (steps.zip wsList) with ⟨c1, ps⟩
    rw [h1] at hfull; dsimp only at hfull
    rcases hfull with ⟨hvc1, hge1, hle1, hval1, hps_len, hps_b, hm1, hps_ev⟩
    rcases h2 : evalFirstWireMux c1 wFalse ps with ⟨c2, wOut⟩
    have sp2 := evalFirstWireMux_spec hval1 (Nat.lt_of_lt_of_le hfb hge1) ps hps_b
    rw [h2] at sp2; dsimp only at sp2
    rcases sp2 with ⟨hvc2, hge2, hle2, hval2, hwO2, hm2, hev2⟩
    dsimp only
    refine ⟨hvc2.trans hvc1, Nat.le_trans hge1 hge2, ?_, hval2, hwO2,
      fun A' x' w hw => (hm2 A' x' w (Nat.lt_of_lt_of_le hw hge1)).trans (hm1 A' x' w hw), ?_⟩
    · rw [hps_len] at hle2
      have hmul : steps.length * (12 * ldMaxClauseLen steps + 15) =
          steps.length * (12 * ldMaxClauseLen steps + 8) + 7 * steps.length := by ring
      omega
    rw [hev2 A x]
    dsimp only [evalLDQResDecision]
    have hfind_direct : ∀ (n : Nat) (hn : n ≤ steps.length),
        (match (ps.drop (steps.length - n)).find? (fun p => c1.evalAt A x p.1) with
          | some p => c1.evalAt A x p.2
          | none => c1.evalAt A x wFalse) =
        match ((List.range n).map (fun i => steps.length - n + i)).find?
            (fun k => match st[k]? with | some sk => decide (sk.core = some []) | none => false) with
        | some k =>
            match steps[k]? with
            | some s => ldStepDecisionVal Φ.qprefix st targetU s
            | none => false
        | none => false := by
      intro n
      induction n with
      | zero =>
          intro _
          rw [List.drop_of_length_le (by omega), List.range_zero, List.map_nil]
          exact (hm1 A x wFalse hfb).trans hf_ev
      | succ n ih =>
          intro hn
          set j := steps.length - (n + 1)
          have hj_s : j < steps.length := by omega
          have hj_ps : j < ps.length := by omega
          have hsub_eq : steps.length - n = j + 1 := by omega
          have hrange : (List.range (n + 1)).map (fun i => j + i) =
              j :: (List.range n).map (fun i => steps.length - n + i) := by
            rw [List.range_succ_eq_map, List.map_cons, List.map_map]
            simp only [Nat.add_zero, Function.comp_def]
            congr 1
            refine List.map_congr_left fun i _ => ?_
            omega
          rw [List.drop_eq_getElem_cons hj_ps, hrange]
          have hjev := hps_ev j (by omega) (ps[j]'hj_ps) (List.getElem?_eq_getElem hj_ps)
          simp only [Nat.sub_self, Nat.zero_add] at hjev
          have hj_st : j < st.length := hlen_st ▸ hj_s
          simp only [List.find?_cons, List.getElem?_eq_getElem hj_st, hjev.1]
          cases hc_j : decide ((st[j]'hj_st).core = some []) with
          | false =>
              dsimp only
              have ih_n := ih (Nat.le_of_lt hn)
              rw [← hsub_eq]
              exact ih_n
          | true =>
              dsimp only
              rw [hjev.2, List.getElem?_eq_getElem hj_s]
    have hfull_find := hfind_direct steps.length (Nat.le_refl _)
    have hdrop0_ps : ps.drop (steps.length - steps.length) = ps := by simp
    have hmap_id : (List.range steps.length).map (fun i => steps.length - steps.length + i) =
        List.range steps.length := by simp
    rw [hdrop0_ps, hmap_id] at hfull_find
    rw [hfull_find]
    cases (List.range steps.length).find?
        (fun k => match st[k]? with | some sk => decide (sk.core = some []) | none => false) with
    | none => rfl
    | some k =>
        dsimp only
        cases steps[k]? with
        | none => rfl
        | some s =>
            cases s with
            | axiomClause _ | ldResolve _ _ _ _ => rfl
            | univRed u₀ _ _ =>
                dsimp only [ldStepDecisionVal]
                by_cases hlev : levelOf Φ.qprefix u₀ ≤ levelOf Φ.qprefix targetU
                · simp [hlev]; rfl
                · simp [hlev]
  intro k
  induction k with
  | zero =>
      intro _ c0 _ _ hvc0 _
      have hlen_zip : (steps.zip wsList).length = steps.length := by simp [hlen_ws]
      have hdrop_nil : (steps.zip wsList).drop (steps.length - 0) = [] := by
        rw [Nat.sub_zero]; exact List.drop_of_length_le (by omega)
      rw [hdrop_nil]
      dsimp only [buildLDDecisionPairs]
      exact ⟨rfl, Nat.le_refl _, by omega, hvc0, rfl, fun _ hp => False.elim (List.not_mem_nil hp),
        fun _ _ _ _ => rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
      intro hk c0 hvc0 hge_c0 hval_c0 hm_c0
      have hk_le : k ≤ steps.length := Nat.le_of_lt hk
      set j := steps.length - (k + 1)
      have hj_s : j < steps.length := by omega
      have hj_ws : j < wsList.length := hlen_ws ▸ hj_s
      have hj_st : j < st.length := hlen_st ▸ hj_s
      have hzip_len : j < (steps.zip wsList).length := by simp [hlen_ws]; omega
      have hdrop_eq : (steps.zip wsList).drop (steps.length - (k + 1)) =
          (steps[j]'hj_s, wsList[j]'hj_ws) :: (steps.zip wsList).drop (steps.length - k) := by
        rw [show steps.length - (k + 1) = j from rfl, List.drop_eq_getElem_cons hzip_len, List.getElem_zip]
        congr 2; omega
      have hpair_eq : buildLDDecisionPairs Φ.qprefix wFalse wsList targetU c0
            ((steps.zip wsList).drop (steps.length - (k + 1))) =
          let (c1, p) := buildLDDecisionPair Φ.qprefix wFalse wsList targetU c0
            (steps[j]'hj_s) (wsList[j]'hj_ws)
          let (c2, ps) := buildLDDecisionPairs Φ.qprefix wFalse wsList targetU c1
            ((steps.zip wsList).drop (steps.length - k))
          (c2, p :: ps) := by
        rw [hdrop_eq]; rfl
      rcases h1 : buildLDDecisionPair Φ.qprefix wFalse wsList targetU c0
          (steps[j]'hj_s) (wsList[j]'hj_ws) with ⟨c1, p⟩
      have hidx_lt : ∀ u₀ idx qc, steps[j]'hj_s = .univRed u₀ idx qc → idx < wsList.length := by
        intro u₀ idx qc h
        have hlt := (hst_inv.2.2 j hj_s).2.1 u₀ idx qc h |>.1
        omega
      have hfb_c0 : wFalse < c0.gates.length := Nat.lt_of_lt_of_le hfb hge_c0
      have hf_c0 : c0.evalAt A x wFalse = false := (hm_c0 A x wFalse hfb).trans hf_ev
      have hwb_c0 : ∀ i (hi : i < wsList.length), (wsList[i]'hi).InBounds c0.gates.length :=
        fun i hi => ldWireStep_inBounds_mono hge_c0 (hwinv.2.2.1 i hi)
      have hrep_c0 : ∀ i (hi : i < wsList.length),
          (wsList[i]'hi).Represents c0 A x (st[i]'(hlen_wst ▸ hi)) :=
        fun i hi => ldWireStep_represents_mono (hwinv.2.2.1 i hi) (hm_c0 A x)
          (hwinv.2.2.2.2.2 i hi (hlen_wst ▸ hi))
      have hsp1 := buildLDDecisionPair_spec (P := Φ.qprefix) (targetU := targetU)
        hval_c0 hfb_c0 hf_c0 hlen_wst hwb_c0 hrep_c0 hsubList
        (hwb_c0 j hj_ws) (hrep_c0 j hj_ws) (fun d hd => hsubList j hj_ws d hd) hidx_lt
      rw [h1] at hsp1; dsimp only at hsp1
      rcases hsp1 with ⟨hvc1, hge1, hle1, hval1, hp1, hp2, hm1, hev1, hev2⟩
      have hlen_lits : (wsList[j]'hj_ws).lits.length ≤ ldMaxClauseLen steps :=
        hwinv.2.2.2.1 j hj_ws
      rcases h2 : buildLDDecisionPairs Φ.qprefix wFalse wsList targetU c1
          ((steps.zip wsList).drop (steps.length - k)) with ⟨c2, ps⟩
      have sp2 := ih hk_le c1 (hvc1.trans hvc0) (Nat.le_trans hge_c0 hge1) hval1
        (fun A' x' w hw => (hm1 A' x' w (Nat.lt_of_lt_of_le hw hge_c0)).trans (hm_c0 A' x' w hw))
      rw [h2] at sp2; dsimp only at sp2
      rcases sp2 with ⟨hvc2, hge2, hle2, hval2, hps_len, hps_b, hm2, hps_ev⟩
      have hm12 : ∀ A' x' w, w < c0.gates.length → c2.evalAt A' x' w = c0.evalAt A' x' w :=
        fun A' x' w hw => (hm2 A' x' w (Nat.lt_of_lt_of_le hw hge1)).trans (hm1 A' x' w hw)
      rw [hpair_eq, h1]; dsimp only; rw [h2]; dsimp only
      refine ⟨hvc2.trans hvc1, Nat.le_trans hge1 hge2, ?_, hval2, by simp [hps_len],
        ?_, hm12, ?_⟩
      · have hm_step : 12 * (wsList[j]'hj_ws).lits.length + 8 ≤ 12 * ldMaxClauseLen steps + 8 := by omega
        rw [Nat.succ_mul]
        exact Nat.le_trans hle2 (Nat.le_trans (Nat.add_le_add_right hle1 _) (by omega))
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq_rest
        · exact ⟨Nat.lt_of_lt_of_le hp1 hge2, Nat.lt_of_lt_of_le hp2 hge2⟩
        · exact hps_b q hq_rest
      · intro idx hidx q hq
        cases idx with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
            subst hq
            simp only [Nat.add_zero]
            rw [hm2 A x p.1 hp1, hm2 A x p.2 hp2, hev1, hev2]
            exact ⟨rfl, rfl⟩
        | succ idx' =>
            have hidx' : idx' < k := Nat.lt_of_succ_lt_succ hidx
            have hsub_j : steps.length - (k + 1) + (idx' + 1) = steps.length - k + idx' := by omega
            simp only [List.getElem?_cons_succ] at hq
            have hev_prev := hps_ev idx' hidx' q hq
            simpa only [hsub_j] using hev_prev

end PNP.IRCalcCore

