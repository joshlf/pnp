/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Roy06TwoSatHardnessCore
import PNP.Roy06AffineSatCore

/-!
# Fault-Tolerant Horn-SAT, Dual-Horn-SAT, Controls, and Master Atlas (`Roy 2006`)

Zero-Mathlib (`ml = 0`, `R = 0`) formalization of Section 4.2 of Amitabha Roy,
*"Fault Tolerant Boolean Satisfiability"* (*Journal of Artificial Intelligence Research* **25**,
pp. 503-527, 2006, `doi:10.1613/jair.1914`), plus all `[Roy06-P2-1..5]` falsification controls
and the capstone Schaefer fault-tolerance complexity atlas `roy06_master_atlas`.

## Main Components

1. **Horn, Dual-Horn, Polarity Duality (`flipPolCNF`), and Implication Chains (`Section 1`):**
   - Syntactic predicates `isDualHornClause`, `isDualHornCNF`, computable checkers `isHornB`
     and `isDualHornB`, polarity reversal `flipPolCNF` preserving `WF` and transporting
     `delta(r, s)`-models via `compVec`, and uniform implication chains `implChain` (covering
     both `s = 1` empty chains and `s >= 2` chains).
2. **XOR Implication Gadget `phi` (`Equation (4.2)`) and `Lemma 4.16` (`Section 2`):**
   - `gadgetPhi s hs` over `2 + 2 * s` variables for all `s >= 1`, embedded necessity helper
     `gadgetPhi_necessary_in_super`, and the exact `x <-> ~y` equivalence `lemma4_16_iff`.
3. **`NP`-Completeness of `delta(1, s)-Horn-SAT` for `s >= 1` (`Section 3`, `Theorem 4.17`):**
   - Repaired reduction `reduce3SatToHorn s hs T` (`X''(z_i) = false`, `s = 1` base case via
     `implChain`, no pure-literal assumption `[Roy06-P2-3]`) and `theorem4_17_horn_NP_complete`.
4. **`delta(1, s)-dual-Horn-SAT`, `[Roy06-P2-1..5]` Controls, and `roy06_master_atlas` (`Section 4`):**
   - Dual-Horn `NP`-completeness `theorem4_18_dualHorn_NP_complete` via `flipPolCNF`, explicit
     controls for `[Roy06-P2-1..5]`, and the master complexity atlas `roy06_master_atlas`.
-/

set_option autoImplicit false

namespace PNP.Roy06

open PNP.MakinoOno12
open PNP.BussK14

/-! ## Section 1: Horn, Dual-Horn, Polarity Duality, and Implication Chains -/

/-- A clause is dual-Horn iff it contains at most one negative literal (`|N(c)| <= 1`). -/
def isDualHornClause {n : Nat} (c : HClause n) : Prop :=
  c.neg.length <= 1

/-- A CNF formula is dual-Horn iff every clause in it is dual-Horn. -/
def isDualHornCNF {n : Nat} (phi : CNF n) : Prop :=
  forall d : HClause n, Membership.mem phi d -> isDualHornClause d

/-- Computable Boolean check for `CNF.IsHorn`. -/
def isHornB {n : Nat} (phi : CNF n) : Bool :=
  phi.all (fun c => decide (c.pos.length <= 1))

/-- Soundness and completeness of `isHornB`. -/
theorem isHornB_eq_true_iff {n : Nat} (phi : CNF n) :
    isHornB phi = true <-> phi.IsHorn := by
  dsimp only [isHornB, CNF.IsHorn, HClause.IsHorn]
  rw [List.all_eq_true]
  constructor
  . intro h d hd; exact of_decide_eq_true (h d hd)
  . intro h d hd; exact decide_eq_true (h d hd)

/-- Computable Boolean check for `isDualHornCNF`. -/
def isDualHornB {n : Nat} (phi : CNF n) : Bool :=
  phi.all (fun c => decide (c.neg.length <= 1))

/-- Soundness and completeness of `isDualHornB`. -/
theorem isDualHornB_eq_true_iff {n : Nat} (phi : CNF n) :
    isDualHornB phi = true <-> isDualHornCNF phi := by
  dsimp only [isDualHornB, isDualHornCNF, isDualHornClause]
  rw [List.all_eq_true]
  constructor
  . intro h d hd; exact of_decide_eq_true (h d hd)
  . intro h d hd; exact decide_eq_true (h d hd)

/-- Reverse literal polarities in a clause (`pos <-> neg`). -/
def flipPolClause {n : Nat} (c : HClause n) : HClause n :=
  { pos := c.neg, neg := c.pos }

/-- Reverse literal polarities across a CNF formula (Horn <-> Dual-Horn duality). -/
def flipPolCNF {n : Nat} (phi : CNF n) : CNF n :=
  phi.map flipPolClause

/-- Bitwise complement `~X` of a Boolean assignment `X : BoolVec n`. -/
def compVec {n : Nat} (X : BoolVec n) : BoolVec n :=
  fun i => !(X i)

/-- `compVec` is an involution. -/
@[simp] theorem compVec_compVec {n : Nat} (X : BoolVec n) :
    compVec (compVec X) = X :=
  funext fun i => Bool.not_not (X i)

/-- `compVec` commutes with `flipMask`. -/
theorem compVec_flipMask {n : Nat} (X : BoolVec n) (M : BoolMask n) :
    compVec (flipMask X M) = flipMask (compVec X) M :=
  funext fun i => by dsimp only [compVec, flipMask]; cases X i <;> cases M i <;> rfl

/-- `flipPolCNF` preserves well-formedness (`CNF.WF`). -/
theorem flipPolCNF_WF {n : Nat} {phi : CNF n} (hwf : phi.WF) :
    (flipPolCNF phi).WF := by
  intro d hd
  match List.mem_map.mp hd with
  | Exists.intro c (And.intro hc heq) =>
    subst heq
    have hcw := hwf c hc
    exact And.intro hcw.2.1 (And.intro hcw.1 (fun i hi hn => hcw.2.2 i hn hi))

/-- `flipPolCNF phi` is dual-Horn iff `phi` is Horn. -/
theorem flipPolCNF_isDualHorn_iff {n : Nat} (phi : CNF n) :
    isDualHornCNF (flipPolCNF phi) <-> phi.IsHorn := by
  dsimp only [flipPolCNF, isDualHornCNF, CNF.IsHorn, isDualHornClause, HClause.IsHorn]
  constructor
  . intro h c hc
    exact h (flipPolClause c) (List.mem_map.mpr (Exists.intro c (And.intro hc rfl)))
  . intro h d hd
    match List.mem_map.mp hd with
    | Exists.intro c (And.intro hc heq) => subst heq; exact h c hc

/-- Evaluating `flipPolClause c` at `compVec X` agrees with `c.eval X`. -/
theorem flipPolClause_eval {n : Nat} (c : HClause n) (X : BoolVec n) :
    (flipPolClause c).eval (compVec X) = c.eval X := by
  dsimp only [flipPolClause, HClause.eval, compVec]
  have hc : (fun i : Fin n => !(!(X i))) = X := funext fun i => Bool.not_not (X i)
  rw [hc, Bool.or_comm]

/-- Evaluating `flipPolCNF phi` at `compVec X` agrees with `phi.eval X`. -/
theorem flipPolCNF_eval {n : Nat} (phi : CNF n) (X : BoolVec n) :
    (flipPolCNF phi).eval (compVec X) = phi.eval X := by
  dsimp only [flipPolCNF, CNF.eval]
  induction phi with
  | nil => rfl
  | cons c cs ih => rw [List.map_cons, List.all_cons, List.all_cons, flipPolClause_eval, ih]

/-- `compVec X` is a `delta(r, s)`-model of `flipPolCNF phi` iff `X` is a `delta(r, s)`-model
of `phi`. -/
theorem flipPolCNF_deltaRS_iff {n r s : Nat} (phi : CNF n) (X : BoolVec n) :
    IsDeltaRSModel r s (modOf (flipPolCNF phi)) (compVec X) <->
      IsDeltaRSModel r s (modOf phi) X := by
  dsimp only [IsDeltaRSModel, modOf]
  rw [flipPolCNF_eval]
  constructor
  . intro h
    refine And.intro h.1 (fun B hB => ?_)
    match h.2 B hB with
    | Exists.intro R (And.intro hR (And.intro hdisj hMR)) =>
      rw [<- compVec_flipMask, <- compVec_flipMask, flipPolCNF_eval] at hMR
      exact Exists.intro R (And.intro hR (And.intro hdisj hMR))
  . intro h
    refine And.intro h.1 (fun B hB => ?_)
    match h.2 B hB with
    | Exists.intro R (And.intro hR (And.intro hdisj hMR)) =>
      refine Exists.intro R (And.intro hR (And.intro hdisj ?_))
      rw [<- compVec_flipMask, <- compVec_flipMask, flipPolCNF_eval]
      exact hMR

/-- `flipPolCNF phi` has a `delta(r, s)`-model iff `phi` has a `delta(r, s)`-model. -/
theorem flipPolCNF_exists_deltaRS_iff {n r s : Nat} (phi : CNF n) :
    (Exists fun X : BoolVec n => IsDeltaRSModel r s (modOf (flipPolCNF phi)) X) <->
      (Exists fun X : BoolVec n => IsDeltaRSModel r s (modOf phi) X) := by
  constructor
  . intro h
    cases h with
    | intro X hX =>
      rw [<- compVec_compVec X] at hX
      exact Exists.intro (compVec X) ((flipPolCNF_deltaRS_iff phi (compVec X)).mp hX)
  . intro h
    cases h with
    | intro X hX =>
      exact Exists.intro (compVec X) ((flipPolCNF_deltaRS_iff phi X).mpr hX)

/-- Single implication Horn clause `(a -> b) = (~a \/ b)`. -/
def implClause {n : Nat} (a b : Fin n) : HClause n :=
  { pos := [b], neg := [a] }

/-- Every `implClause` is syntactically Horn. -/
theorem implClause_isHorn {n : Nat} (a b : Fin n) : (implClause a b).IsHorn :=
  Nat.le_refl 1

/-- `implClause a b` is well-formed whenever `a != b`. -/
theorem implClause_WF {n : Nat} {a b : Fin n} (hne : Not (a = b)) : (implClause a b).WF := by
  refine And.intro (List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil))
    (And.intro (List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil)) ?_)
  intro i hi hm
  simp only [implClause, List.mem_singleton] at hi hm
  exact hne (hm.symm.trans hi)

/-- Semantic evaluation of `implClause a b`: `(X a = true -> X b = true)`. -/
theorem implClause_eval_iff {n : Nat} (a b : Fin n) (X : BoolVec n) :
    (implClause a b).eval X = true <-> (X a = true -> X b = true) := by
  dsimp only [implClause, HClause.eval]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  cases X a <;> cases X b <;> simp

/-- Directed implication chain `[v_0, v_1, ..., v_k] |-> (v_0 -> v_1) /\ ... /\ (v_{k-1} -> v_k)`,
cleanly yielding `[]` for length `<= 1` and `[v_0 -> v_1]` for length `2` (`s = 1` base case). -/
def implChain {n : Nat} : List (Fin n) -> CNF n
  | [] => []
  | [_] => []
  | a :: b :: rest => implClause a b :: implChain (b :: rest)

/-- Every clause generated by `implChain` is syntactically Horn. -/
theorem implChain_isHorn {n : Nat} : forall vs : List (Fin n), (implChain vs).IsHorn
  | [] => fun _ h => absurd h List.not_mem_nil
  | [_] => fun _ h => absurd h List.not_mem_nil
  | a :: b :: rest => fun d hd => by
    dsimp only [implChain] at hd
    cases List.mem_cons.mp hd with
    | inl heq => subst heq; exact implClause_isHorn a b
    | inr htail => exact implChain_isHorn (b :: rest) d htail

/-- `implChain vs` is well-formed whenever `vs` is duplicate-free (`vs.Nodup`). -/
theorem implChain_WF {n : Nat} : forall {vs : List (Fin n)}, vs.Nodup -> (implChain vs).WF
  | [], _ => fun _ h => absurd h List.not_mem_nil
  | [_], _ => fun _ h => absurd h List.not_mem_nil
  | a :: b :: rest, hnd => fun d hd => by
    have hnd1 := List.nodup_cons.mp hnd
    have hne : Not (a = b) := fun h => hnd1.1 (by rw [h]; exact List.mem_cons_self ..)
    dsimp only [implChain] at hd
    cases List.mem_cons.mp hd with
    | inl heq => subst heq; exact implClause_WF hne
    | inr htail => exact implChain_WF hnd1.2 d htail

/-- Constant-value assignments satisfy every implication in `implChain vs`. -/
theorem implChain_eval_const {n : Nat} (val : Bool) {X : BoolVec n} :
    forall {vs : List (Fin n)},
      (forall v : Fin n, Membership.mem vs v -> X v = val) ->
      (implChain vs).eval X = true
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, hval => by
    dsimp only [implChain, CNF.eval]
    rw [List.all_cons, Bool.and_eq_true]
    refine And.intro ((implClause_eval_iff a b X).mpr (fun ha => by
      rw [hval a (List.mem_cons_self ..)] at ha
      rw [hval b (List.mem_cons_of_mem _ (List.mem_cons_self ..))]; exact ha)) ?_
    exact implChain_eval_const val (fun v hv => hval v (List.mem_cons_of_mem _ hv))

/-- Every edge `(a, b)` between consecutive elements in `vs` holds when `implChain vs` holds. -/
theorem implChain_eval_iff {n : Nat} (X : BoolVec n) :
    forall vs : List (Fin n),
      (implChain vs).eval X = true <->
        forall (i : Nat) (hi : i + 1 < vs.length),
          X (vs.get (Fin.mk i (by omega))) = true ->
            X (vs.get (Fin.mk (i + 1) hi)) = true
  | [] => by
    constructor
    . intro _ i hi; cases hi
    . intro _; rfl
  | [a] => by
    constructor
    . intro _ i hi; simp at hi
    . intro _; rfl
  | a :: b :: rest => by
    have ih := implChain_eval_iff X (b :: rest)
    dsimp only [implChain, CNF.eval]
    rw [List.all_cons, Bool.and_eq_true, implClause_eval_iff]
    constructor
    . intro h i hi
      cases i with
      | zero => exact h.1
      | succ i' =>
        have hi' : i' + 1 < (b :: rest).length := by
          simp only [List.length_cons] at hi
          simp only [List.length_cons]
          exact Nat.lt_of_succ_lt_succ hi
        exact (ih.mp h.2) i' hi'
    . intro h
      refine And.intro (h 0 (by simp)) (ih.mpr (fun i hi => ?_))
      have hi1 : (i + 1) + 1 < (a :: b :: rest).length := by
        simp only [List.length_cons]; simp only [List.length_cons] at hi; omega
      exact h (i + 1) hi1

/-- Forward transitivity along `implChain vs`: if `i <= j < vs.length` and `X (vs[i]) = true`,
then `X (vs[j]) = true`. -/
theorem implChain_forward {n : Nat} {vs : List (Fin n)} {X : BoolVec n}
    (hch : (implChain vs).eval X = true) {i j : Nat} (hij : i <= j) (hj : j < vs.length)
    (hiT : X (vs.get (Fin.mk i (by omega))) = true) :
    X (vs.get (Fin.mk j hj)) = true := by
  have hgen : forall d : Nat, forall hd : i + d < vs.length,
      X (vs.get (Fin.mk (i + d) hd)) = true := by
    intro d
    induction d with
    | zero => intro _; exact hiT
    | succ d' ih =>
      intro hd
      have hd' : i + d' < vs.length := by omega
      have hres := (implChain_eval_iff X vs).mp hch (i + d') hd (ih hd')
      have heq1 : (Fin.mk (i + d' + 1) hd : Fin vs.length) = Fin.mk (i + (d' + 1)) hd :=
        Fin.ext (Nat.add_assoc i d' 1)
      rw [heq1] at hres
      exact hres
  have hij' : j = i + (j - i) := by omega
  have heq : (Fin.mk j hj : Fin vs.length) = Fin.mk (i + (j - i)) (by omega) := Fin.ext hij'
  rw [heq]
  exact hgen (j - i) (by omega)

/-- Backward contrapositive along `implChain vs`: if `i <= j < vs.length` and `X (vs[j]) = false`,
then `X (vs[i]) = false`. -/
theorem implChain_backward {n : Nat} {vs : List (Fin n)} {X : BoolVec n}
    (hch : (implChain vs).eval X = true) {i j : Nat} (hij : i <= j) (hj : j < vs.length)
    (hjF : X (vs.get (Fin.mk j hj)) = false) :
    X (vs.get (Fin.mk i (by omega))) = false := by
  cases hi : X (vs.get (Fin.mk i (by omega)))
  . rfl
  . have ht := implChain_forward hch hij hj hi
    rw [hjF] at ht; cases ht

/-- Evaluating an embedded clause `c.map emb` at `Y` agrees with evaluating `c` at `fun i => Y (emb i)`. -/
def embedHClause {m n : Nat} (emb : Fin m -> Fin n) (c : HClause m) : HClause n :=
  { pos := c.pos.map emb, neg := c.neg.map emb }

/-- `embedHClause` preserves Hornness (`|pos| <= 1`). -/
theorem embedHClause_isHorn {m n : Nat} (emb : Fin m -> Fin n) {c : HClause m} (hc : c.IsHorn) :
    (embedHClause emb c).IsHorn := by
  dsimp only [embedHClause, HClause.IsHorn] at hc
  dsimp only [embedHClause, HClause.IsHorn]
  rw [List.length_map]; exact hc

/-- Injective variable embedding preserves `HClause.WF`. -/
theorem embedHClause_WF {m n : Nat} {emb : Fin m -> Fin n} (hinj : Function.Injective emb)
    {c : HClause m} (hc : c.WF) :
    (embedHClause emb c).WF := by
  refine And.intro (nodup_map_of_inj (fun a b h => hinj h) hc.1)
    (And.intro (nodup_map_of_inj (fun a b h => hinj h) hc.2.1) ?_)
  intro z hzp hzn
  match List.mem_map.mp hzp with
  | Exists.intro a (And.intro ha heqa) =>
    match List.mem_map.mp hzn with
    | Exists.intro b (And.intro hb heqb) =>
      have hab := hinj (heqa.trans heqb.symm)
      subst hab
      exact hc.2.2 a ha hb

/-- Exact evaluation agreement for `embedHClause`. -/
theorem embedHClause_eval {m n : Nat} (emb : Fin m -> Fin n) (c : HClause m) (Y : BoolVec n) :
    (embedHClause emb c).eval Y = c.eval (fun i => Y (emb i)) := by
  dsimp only [embedHClause, HClause.eval]
  rw [List.any_map, List.any_map]; rfl

/-- Embed an entire `CNF m` into `CNF n` along `emb : Fin m -> Fin n`. -/
def embedCNF {m n : Nat} (emb : Fin m -> Fin n) (phi : CNF m) : CNF n :=
  phi.map (embedHClause emb)

/-- `embedCNF` preserves Hornness. -/
theorem embedCNF_isHorn {m n : Nat} (emb : Fin m -> Fin n) {phi : CNF m} (hH : phi.IsHorn) :
    (embedCNF emb phi).IsHorn := by
  intro d hd
  match List.mem_map.mp hd with
  | Exists.intro c (And.intro hc heq) => subst heq; exact embedHClause_isHorn emb (hH c hc)

/-- Injective embedding preserves `CNF.WF`. -/
theorem embedCNF_WF {m n : Nat} {emb : Fin m -> Fin n} (hinj : Function.Injective emb)
    {phi : CNF m} (hwf : phi.WF) :
    (embedCNF emb phi).WF := by
  intro d hd
  match List.mem_map.mp hd with
  | Exists.intro c (And.intro hc heq) => subst heq; exact embedHClause_WF hinj (hwf c hc)

/-- Exact evaluation agreement for `embedCNF`. -/
theorem embedCNF_eval {m n : Nat} (emb : Fin m -> Fin n) (phi : CNF m) (Y : BoolVec n) :
    (embedCNF emb phi).eval Y = phi.eval (fun i => Y (emb i)) := by
  dsimp only [embedCNF, CNF.eval]
  induction phi with
  | nil => rfl
  | cons c cs ih => rw [List.map_cons, List.all_cons, List.all_cons, embedHClause_eval, ih]

private theorem map_finRange_get {m n : Nat} (f : Fin m -> Fin n) (i : Nat)
    (hi : i < ((List.finRange m).map f).length) (hm : i < m) :
    ((List.finRange m).map f).get (Fin.mk i hi) = f (Fin.mk i hm) := by
  simp

/-- Exact evaluation characterization for `implChain ((List.finRange m).map f)`. -/
theorem implChain_map_finRange_iff {m n : Nat} (f : Fin m -> Fin n) (X : BoolVec n) :
    (implChain ((List.finRange m).map f)).eval X = true <->
      forall (i : Nat) (hi : i + 1 < m),
        X (f (Fin.mk i (by omega))) = true -> X (f (Fin.mk (i + 1) hi)) = true := by
  rw [implChain_eval_iff X ((List.finRange m).map f)]
  constructor
  . intro h i hi hcur
    have hi' : i + 1 < ((List.finRange m).map f).length := by simp; exact hi
    have hstep := h i hi' (by rw [map_finRange_get]; exact hcur)
    rw [map_finRange_get] at hstep; exact hstep
  . intro h i hi hcur
    have hm : i + 1 < m := by simp at hi; exact hi
    rw [map_finRange_get f i (by omega) (by omega)] at hcur
    rw [map_finRange_get f (i + 1) hi hm]
    exact h i hm hcur

/-- Forward transitivity along `implChain ((List.finRange m).map f)`. -/
theorem implChain_map_finRange_forward {m n : Nat} {f : Fin m -> Fin n} {X : BoolVec n}
    (hch : (implChain ((List.finRange m).map f)).eval X = true) {i j : Nat} (hij : i <= j)
    (hj : j < m) (hiT : X (f (Fin.mk i (by omega))) = true) :
    X (f (Fin.mk j hj)) = true := by
  have hj' : j < ((List.finRange m).map f).length := by simp; exact hj
  have hf := implChain_forward hch hij hj' (by rw [map_finRange_get]; exact hiT)
  rw [map_finRange_get] at hf; exact hf

/-- Backward contrapositive along `implChain ((List.finRange m).map f)`. -/
theorem implChain_map_finRange_backward {m n : Nat} {f : Fin m -> Fin n} {X : BoolVec n}
    (hch : (implChain ((List.finRange m).map f)).eval X = true) {i j : Nat} (hij : i <= j)
    (hj : j < m) (hjF : X (f (Fin.mk j hj)) = false) :
    X (f (Fin.mk i (by omega))) = false := by
  have hj' : j < ((List.finRange m).map f).length := by simp; exact hj
  have hb := implChain_backward hch hij hj' (by rw [map_finRange_get]; exact hjF)
  rw [map_finRange_get] at hb; exact hb

/-! ## Section 2: XOR Implication Gadget (`Equation (4.2)`) and `Lemma 4.16` -/

/-- Variable `x` in `gadgetPhi s` (`2 + 2 * s` variables). -/
def gX {s : Nat} : Fin (2 + 2 * s) := Fin.mk 0 (by omega)

/-- Variable `y` in `gadgetPhi s` (`2 + 2 * s` variables). -/
def gY {s : Nat} : Fin (2 + 2 * s) := Fin.mk 1 (by omega)

/-- Lower-chain variable `beta_{p+1}` (`0 <= p < s`) in `gadgetPhi s`. -/
def gBetaL {s : Nat} (p : Fin s) : Fin (2 + 2 * s) := Fin.mk (2 + p.val) (by omega)

/-- Upper-chain variable `beta_{s+1+p}` (`0 <= p < s`) in `gadgetPhi s`. -/
def gBetaU {s : Nat} (p : Fin s) : Fin (2 + 2 * s) := Fin.mk (2 + s + p.val) (by omega)

private theorem gX_ne_gY {s : Nat} : Not (gX (s := s) = gY) := by
  intro h; have hv := congrArg Fin.val h; cases hv

private theorem gX_ne_gBetaL {s : Nat} (p : Fin s) : Not (gX = gBetaL p) := by
  intro h; have hv := congrArg Fin.val h; dsimp only [gX, gBetaL] at hv; omega

private theorem gX_ne_gBetaU {s : Nat} (p : Fin s) : Not (gX = gBetaU p) := by
  intro h; have hv := congrArg Fin.val h; dsimp only [gX, gBetaU] at hv; omega

private theorem gY_ne_gBetaL {s : Nat} (p : Fin s) : Not (gY = gBetaL p) := by
  intro h; have hv := congrArg Fin.val h; dsimp only [gY, gBetaL] at hv; omega

private theorem gY_ne_gBetaU {s : Nat} (p : Fin s) : Not (gY = gBetaU p) := by
  intro h; have hv := congrArg Fin.val h; dsimp only [gY, gBetaU] at hv; omega

private theorem gBetaL_ne_gBetaU {s : Nat} (p q : Fin s) : Not (gBetaL p = gBetaU q) := by
  intro h; have hv := congrArg Fin.val h; dsimp only [gBetaL, gBetaU] at hv
  have hp := p.isLt; omega

private theorem gBetaL_inj {s : Nat} {p q : Fin s} (h : gBetaL p = gBetaL q) : p = q :=
  Fin.ext (by have hv := congrArg Fin.val h; dsimp only [gBetaL] at hv; omega)

private theorem gBetaU_inj {s : Nat} {p q : Fin s} (h : gBetaU p = gBetaU q) : p = q :=
  Fin.ext (by have hv := congrArg Fin.val h; dsimp only [gBetaU] at hv; omega)

private theorem gadget_fin_cases {s : Nat} (v : Fin (2 + 2 * s)) :
    v = gX \/ v = gY \/
      (Exists fun p : Fin s => v = gBetaL p) \/
      (Exists fun p : Fin s => v = gBetaU p) := by
  by_cases h0 : v.val = 0
  . exact Or.inl (Fin.ext h0)
  . by_cases h1 : v.val = 1
    . exact Or.inr (Or.inl (Fin.ext h1))
    . by_cases hl : v.val < 2 + s
      . right; right; left
        exact Exists.intro (Fin.mk (v.val - 2) (by omega)) (Fin.ext (by dsimp only [gBetaL]; omega))
      . right; right; right
        have hv := v.isLt
        exact Exists.intro (Fin.mk (v.val - (2 + s)) (by omega)) (Fin.ext (by dsimp only [gBetaU]; omega))

/-- The `Equation (4.2)` Horn gadget `phi(x, y, beta_1, ..., beta_{2s})` (`s >= 1`), encoding
`x <-> ~y` under `delta(1, s)` repairs. -/
def gadgetPhi (s : Nat) (hs : 1 <= s) : CNF (2 + 2 * s) :=
  let lower := (List.finRange s).map gBetaL
  let upper := (List.finRange s).map gBetaU
  let mid : CNF (2 + 2 * s) :=
    [implClause (gBetaL (Fin.mk (s - 1) (by omega))) gX,
     implClause (gBetaL (Fin.mk (s - 1) (by omega))) gY,
     implClause gX (gBetaU (Fin.mk 0 hs)),
     implClause gY (gBetaU (Fin.mk 0 hs))]
  implChain lower ++ mid ++ implChain upper

/-- `gadgetPhi s hs` is syntactically Horn for every `s >= 1`. -/
theorem gadgetPhi_isHorn (s : Nat) (hs : 1 <= s) : (gadgetPhi s hs).IsHorn := by
  intro c hc
  dsimp only [gadgetPhi] at hc
  simp only [List.mem_append] at hc
  rcases hc with (h1 | h2) | h3
  . exact implChain_isHorn _ c h1
  . simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl | rfl <;> exact implClause_isHorn _ _
  . exact implChain_isHorn _ c h3

/-- `gadgetPhi s hs` is well-formed (`CNF.WF`) for every `s >= 1`. -/
theorem gadgetPhi_WF (s : Nat) (hs : 1 <= s) : (gadgetPhi s hs).WF := by
  intro c hc
  dsimp only [gadgetPhi] at hc
  simp only [List.mem_append] at hc
  rcases hc with (h1 | h2) | h3
  . exact implChain_WF (nodup_map_of_inj (fun _ _ h => gBetaL_inj h) (List.nodup_finRange s)) c h1
  . simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl | rfl | rfl
    . exact implClause_WF (Ne.symm (gX_ne_gBetaL _))
    . exact implClause_WF (Ne.symm (gY_ne_gBetaL _))
    . exact implClause_WF (gX_ne_gBetaU _)
    . exact implClause_WF (gY_ne_gBetaU _)
  . exact implChain_WF (nodup_map_of_inj (fun _ _ h => gBetaU_inj h) (List.nodup_finRange s)) c h3

/-- Exact evaluation characterization of `gadgetPhi s hs`. -/
theorem gadgetPhi_eval_iff {s : Nat} (hs : 1 <= s) (X : BoolVec (2 + 2 * s)) :
    (gadgetPhi s hs).eval X = true <->
      (implChain ((List.finRange s).map gBetaL)).eval X = true /\
      (X (gBetaL (Fin.mk (s - 1) (by omega))) = true -> X gX = true /\ X gY = true) /\
      ((X gX = true \/ X gY = true) -> X (gBetaU (Fin.mk 0 hs)) = true) /\
      (implChain ((List.finRange s).map gBetaU)).eval X = true := by
  dsimp only [gadgetPhi, CNF.eval]
  simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    implClause_eval_iff]
  constructor
  . intro h
    refine And.intro h.1.1 (And.intro (fun hb => And.intro (h.1.2.1 hb) (h.1.2.2.1 hb))
      (And.intro (fun ho => by cases ho with | inl hx => exact h.1.2.2.2.1 hx | inr hy => exact h.1.2.2.2.2 hy) h.2))
  . intro h
    exact And.intro (And.intro h.1 (And.intro (fun hb => (h.2.1 hb).1)
      (And.intro (fun hb => (h.2.1 hb).2) (And.intro (fun hx => h.2.2.1 (Or.inl hx))
        (fun hy => h.2.2.1 (Or.inr hy)))))) h.2.2.2

private theorem gadgetPhi_lower_all_false_of_mid {s : Nat} {hs : 1 <= s} {X : BoolVec (2 + 2 * s)}
    (hX : (gadgetPhi s hs).eval X = true) (hmid : X gX = false \/ X gY = false) :
    forall p : Fin s, X (gBetaL p) = false := by
  have hev := (gadgetPhi_eval_iff hs X).mp hX
  have hlastF : X (gBetaL (Fin.mk (s - 1) (by omega))) = false := by
    cases hl : X (gBetaL (Fin.mk (s - 1) (by omega)))
    . rfl
    . have hm := hev.2.1 hl
      cases hmid with
      | inl hx => rw [hx] at hm; cases hm.1
      | inr hy => rw [hy] at hm; cases hm.2
  intro p
  exact implChain_map_finRange_backward hev.1 (i := p.val) (j := s - 1)
    (by have := p.isLt; omega) (by omega) hlastF

private theorem gadgetPhi_upper_all_true_of_mid {s : Nat} {hs : 1 <= s} {X : BoolVec (2 + 2 * s)}
    (hX : (gadgetPhi s hs).eval X = true) (hmid : X gX = true \/ X gY = true) :
    forall p : Fin s, X (gBetaU p) = true := by
  have hev := (gadgetPhi_eval_iff hs X).mp hX
  have h0T : X (gBetaU (Fin.mk 0 hs)) = true := hev.2.2.1 hmid
  intro p
  exact implChain_map_finRange_forward hev.2.2.2 (i := 0) (j := p.val)
    (Nat.zero_le _) p.isLt h0T

private theorem gadgetPhi_lower_all_true_of_zero {s : Nat} {hs : 1 <= s} {X : BoolVec (2 + 2 * s)}
    (hX : (gadgetPhi s hs).eval X = true) (h0T : X (gBetaL (Fin.mk 0 hs)) = true) :
    (forall p : Fin s, X (gBetaL p) = true) /\ X gX = true /\ X gY = true := by
  have hev := (gadgetPhi_eval_iff hs X).mp hX
  have hall : forall p : Fin s, X (gBetaL p) = true := fun p =>
    implChain_map_finRange_forward hev.1 (i := 0) (j := p.val) (Nat.zero_le _) p.isLt h0T
  exact And.intro hall (hev.2.1 (hall (Fin.mk (s - 1) (by omega))))

private theorem gadgetPhi_upper_all_false_of_last {s : Nat} {hs : 1 <= s} {X : BoolVec (2 + 2 * s)}
    (hX : (gadgetPhi s hs).eval X = true) (hlF : X (gBetaU (Fin.mk (s - 1) (by omega))) = false) :
    (forall p : Fin s, X (gBetaU p) = false) /\ X gX = false /\ X gY = false := by
  have hev := (gadgetPhi_eval_iff hs X).mp hX
  have hall : forall p : Fin s, X (gBetaU p) = false := fun p =>
    implChain_map_finRange_backward hev.2.2.2 (i := p.val) (j := s - 1)
      (by have := p.isLt; omega) (by omega) hlF
  have h0F : X (gBetaU (Fin.mk 0 hs)) = false := hall (Fin.mk 0 hs)
  have hxF : X gX = false := by
    cases hx : X gX
    . rfl
    . have ht := hev.2.2.1 (Or.inl hx); rw [h0F] at ht; cases ht
  have hyF : X gY = false := by
    cases hy : X gY
    . rfl
    . have ht := hev.2.2.1 (Or.inr hy); rw [h0F] at ht; cases ht
  exact And.intro hall (And.intro hxF hyF)

/-- Reusable embedded-gadget necessity theorem: whenever a `CNF N` contains an injectively
embedded copy of `gadgetPhi s hs`, any `delta(1, s)`-model `Y` of `psi` must satisfy
`Y (emb gX) = !(Y (emb gY))`, `Y (emb (gBetaL p)) = false`, and `Y (emb (gBetaU p)) = true`
for all `p : Fin s`. -/
theorem gadgetPhi_necessary_in_super {N s : Nat} (hs : 1 <= s) (psi : CNF N)
    (emb : Fin (2 + 2 * s) -> Fin N) (hinj : Function.Injective emb)
    (hsub : forall c : HClause (2 + 2 * s), Membership.mem (gadgetPhi s hs) c ->
      Membership.mem psi (embedHClause emb c))
    {Y : BoolVec N} (hdelta : IsDeltaRSModel 1 s (modOf psi) Y) :
    Y (emb gX) = !(Y (emb gY)) /\
      (forall p : Fin s, Y (emb (gBetaL p)) = false) /\
      (forall p : Fin s, Y (emb (gBetaU p)) = true) := by
  have hsat_emb : forall {Z : BoolVec N}, psi.eval Z = true ->
      (gadgetPhi s hs).eval (fun i => Z (emb i)) = true := by
    intro Z hZ
    rw [<- embedCNF_eval emb (gadgetPhi s hs) Z]
    dsimp only [embedCNF, CNF.eval]
    rw [List.all_eq_true]
    intro d hd
    match List.mem_map.mp hd with
    | Exists.intro c (And.intro hc heqd) =>
      subst heqd
      exact List.all_eq_true.mp hZ _ (hsub c hc)
  have hYg : (gadgetPhi s hs).eval (fun i => Y (emb i)) = true := hsat_emb hdelta.1
  have hnot_ff : Not (Y (emb gX) = false /\ Y (emb gY) = false) := by
    intro hff
    have hlowF := gadgetPhi_lower_all_false_of_mid hYg (Or.inl hff.1)
    let b : Fin N := emb (gBetaL (Fin.mk 0 hs))
    match hdelta.2 (singleMask b) (by rw [countFin_singleMask]; exact Nat.le_refl 1) with
    | Exists.intro R (And.intro hRle (And.intro hdisj hMR)) =>
      let Z := flipMask (flipMask Y (singleMask b)) R
      have hZg := hsat_emb hMR
      have hZb : Z b = true := by
        have hk := (disjointMask_iff_kept_flipped Y (singleMask b) R).mp hdisj b (by simp [singleMask])
        dsimp only [Z]; rw [hk, hlowF (Fin.mk 0 hs)]; rfl
      have hZall := gadgetPhi_lower_all_true_of_zero hZg hZb
      let Lf : List (Fin N) :=
        emb gX :: emb gY ::
          ((List.finRange (s - 1)).map (fun p => emb (gBetaL (Fin.mk (p.val + 1) (by omega)))))
      have hLf_nd : Lf.Nodup := by
        refine List.nodup_cons.mpr (And.intro ?_ (List.nodup_cons.mpr (And.intro ?_ ?_)))
        . intro hm
          cases List.mem_cons.mp hm with
          | inl h => exact gX_ne_gY (hinj h)
          | inr hm2 =>
            match List.mem_map.mp hm2 with
            | Exists.intro p (And.intro _ heq) => exact gX_ne_gBetaL _ (hinj heq.symm)
        . intro hm
          match List.mem_map.mp hm with
          | Exists.intro p (And.intro _ heq) => exact gY_ne_gBetaL _ (hinj heq.symm)
        . exact nodup_map_of_inj
            (f := fun p : Fin (s - 1) => emb (gBetaL (Fin.mk (p.val + 1) (by omega))))
            (fun a b hab => Fin.ext (by
              have h := congrArg Fin.val (gBetaL_inj (hinj hab))
              dsimp only at h; omega))
            (List.nodup_finRange (s - 1))
      have hLf_len : Lf.length = s + 1 := by
        dsimp only [Lf]; simp [List.length_map, List.length_finRange]; omega
      have hR_flip : forall z : Fin N, Not (z = b) -> Z z = !(Y z) -> R z = true :=
        fun z hne hdiff => by
          dsimp only [Z, flipMask, singleMask] at hdiff
          rw [decide_eq_false hne, Bool.xor_false] at hdiff
          cases hRz : R z
          . rw [hRz] at hdiff; cases Y z <;> simp at hdiff
          . rfl
      have hLf_sub : forall z : Fin N, Membership.mem Lf z -> R z = true := by
        intro z hz
        cases List.mem_cons.mp hz with
        | inl heq =>
          subst heq
          exact hR_flip (emb gX) (fun h => gX_ne_gBetaL _ (hinj h))
            (by dsimp only [Z]; rw [hZall.2.1, hff.1]; rfl)
        | inr hz2 =>
          cases List.mem_cons.mp hz2 with
          | inl heq =>
            subst heq
            exact hR_flip (emb gY) (fun h => gY_ne_gBetaL _ (hinj h))
              (by dsimp only [Z]; rw [hZall.2.2, hff.2]; rfl)
          | inr hm =>
            match List.mem_map.mp hm with
            | Exists.intro p (And.intro _ heq) =>
              subst heq
              have hne : Not (emb (gBetaL (Fin.mk (p.val + 1) (by omega))) = b) := fun h => by
                have hv := congrArg Fin.val (gBetaL_inj (hinj h))
                dsimp only at hv; omega
              exact hR_flip _ hne
                (by dsimp only [Z]; rw [hZall.1 _, hlowF _]; rfl)
      have hcard := nodup_length_le_of_subset hLf_nd (fun z hz =>
        List.mem_filter.mpr (And.intro (List.mem_finRange z) (hLf_sub z hz)))
      dsimp only [countFin] at hRle
      rw [List.countP_eq_length_filter] at hRle
      omega
  have hnot_tt : Not (Y (emb gX) = true /\ Y (emb gY) = true) := by
    intro htt
    have hupT := gadgetPhi_upper_all_true_of_mid hYg (Or.inl htt.1)
    let b : Fin N := emb (gBetaU (Fin.mk (s - 1) (by omega)))
    match hdelta.2 (singleMask b) (by rw [countFin_singleMask]; exact Nat.le_refl 1) with
    | Exists.intro R (And.intro hRle (And.intro hdisj hMR)) =>
      let Z := flipMask (flipMask Y (singleMask b)) R
      have hZg := hsat_emb hMR
      have hZb : Z b = false := by
        have hk := (disjointMask_iff_kept_flipped Y (singleMask b) R).mp hdisj b (by simp [singleMask])
        dsimp only [Z]; rw [hk, hupT (Fin.mk (s - 1) (by omega))]; rfl
      have hZall := gadgetPhi_upper_all_false_of_last hZg hZb
      let Lf : List (Fin N) :=
        emb gX :: emb gY ::
          ((List.finRange (s - 1)).map (fun p => emb (gBetaU (Fin.mk p.val (by have := p.isLt; omega)))))
      have hLf_nd : Lf.Nodup := by
        refine List.nodup_cons.mpr (And.intro ?_ (List.nodup_cons.mpr (And.intro ?_ ?_)))
        . intro hm
          cases List.mem_cons.mp hm with
          | inl h => exact gX_ne_gY (hinj h)
          | inr hm2 =>
            match List.mem_map.mp hm2 with
            | Exists.intro p (And.intro _ heq) => exact gX_ne_gBetaU _ (hinj heq.symm)
        . intro hm
          match List.mem_map.mp hm with
          | Exists.intro p (And.intro _ heq) => exact gY_ne_gBetaU _ (hinj heq.symm)
        . exact nodup_map_of_inj
            (f := fun p : Fin (s - 1) => emb (gBetaU (Fin.mk p.val (by have := p.isLt; omega))))
            (fun a b hab => Fin.ext (by
              have h := congrArg Fin.val (gBetaU_inj (hinj hab))
              dsimp only at h; omega))
            (List.nodup_finRange (s - 1))
      have hLf_len : Lf.length = s + 1 := by
        dsimp only [Lf]; simp [List.length_map, List.length_finRange]; omega
      have hR_flip : forall z : Fin N, Not (z = b) -> Z z = !(Y z) -> R z = true :=
        fun z hne hdiff => by
          dsimp only [Z, flipMask, singleMask] at hdiff
          rw [decide_eq_false hne, Bool.xor_false] at hdiff
          cases hRz : R z
          . rw [hRz] at hdiff; cases Y z <;> simp at hdiff
          . rfl
      have hLf_sub : forall z : Fin N, Membership.mem Lf z -> R z = true := by
        intro z hz
        cases List.mem_cons.mp hz with
        | inl heq =>
          subst heq
          exact hR_flip (emb gX) (fun h => gX_ne_gBetaU _ (hinj h))
            (by dsimp only [Z]; rw [hZall.2.1, htt.1]; rfl)
        | inr hz2 =>
          cases List.mem_cons.mp hz2 with
          | inl heq =>
            subst heq
            exact hR_flip (emb gY) (fun h => gY_ne_gBetaU _ (hinj h))
              (by dsimp only [Z]; rw [hZall.2.2, htt.2]; rfl)
          | inr hm =>
            match List.mem_map.mp hm with
            | Exists.intro p (And.intro _ heq) =>
              subst heq
              have hne : Not (emb (gBetaU (Fin.mk p.val (by have := p.isLt; omega))) = b) := fun h => by
                have hv := congrArg Fin.val (gBetaU_inj (hinj h))
                dsimp only at hv; have hp := p.isLt; omega
              exact hR_flip _ hne
                (by dsimp only [Z]; rw [hZall.1 _, hupT _]; rfl)
      have hcard := nodup_length_le_of_subset hLf_nd (fun z hz =>
        List.mem_filter.mpr (And.intro (List.mem_finRange z) (hLf_sub z hz)))
      dsimp only [countFin] at hRle
      rw [List.countP_eq_length_filter] at hRle
      omega
  have hneq : Y (emb gX) = !(Y (emb gY)) := by
    cases hx : Y (emb gX) <;> cases hy : Y (emb gY)
    . exact absurd (And.intro hx hy) hnot_ff
    . rfl
    . rfl
    . exact absurd (And.intro hx hy) hnot_tt
  have hlow : forall p : Fin s, Y (emb (gBetaL p)) = false :=
    gadgetPhi_lower_all_false_of_mid hYg (by cases hy : Y (emb gY) <;> simp [hneq, hy])
  have hup : forall p : Fin s, Y (emb (gBetaU p)) = true :=
    gadgetPhi_upper_all_true_of_mid hYg (by cases hy : Y (emb gY) <;> simp [hneq, hy])
  exact And.intro hneq (And.intro hlow hup)

/-- **Lemma 4.16 (`Roy06`, p. 521):** for every `s >= 1`, a model `X` of `gadgetPhi s hs` is
a `delta(1, s)`-model iff `X gX = !(X gY)` (`x <-> ~y`). -/
theorem lemma4_16_iff {s : Nat} (hs : 1 <= s) (X : BoolVec (2 + 2 * s))
    (hmod : (gadgetPhi s hs).eval X = true) :
    IsDeltaRSModel 1 s (modOf (gadgetPhi s hs)) X <-> X gX = !(X gY) := by
  constructor
  . intro hd
    have hev := gadgetPhi_necessary_in_super hs (gadgetPhi s hs) id (fun _ _ h => h)
      (fun c hc => by
        have hid : embedHClause id c = c := by
          dsimp only [embedHClause]
          cases c; simp
        rw [hid]; exact hc) hd
    exact hev.1
  . intro hneq
    have hlow : forall p : Fin s, X (gBetaL p) = false :=
      gadgetPhi_lower_all_false_of_mid hmod (by cases hy : X gY <;> simp [hneq, hy])
    have hup : forall p : Fin s, X (gBetaU p) = true :=
      gadgetPhi_upper_all_true_of_mid hmod (by cases hy : X gY <;> simp [hneq, hy])
    refine And.intro hmod (fun B hB => ?_)
    cases (countFin_le_one_iff B).mp hB with
    | inl hB0 =>
      subst hB0
      exact Exists.intro (emptyMask _) (And.intro (by rw [countFin_emptyMask]; exact Nat.zero_le s)
        (And.intro (disjointMask_empty_left _) (by
          dsimp only [modOf]; rw [flipMask_emptyMask, flipMask_emptyMask]; exact hmod)))
    | inr hBb =>
      cases hBb with
      | intro b hb =>
        subst hb
        rcases gadget_fin_cases b with hbx | hby | hbl | hbu
        . subst hbx
          refine Exists.intro (emptyMask _) (And.intro (by rw [countFin_emptyMask]; exact Nat.zero_le s)
            (And.intro (disjointMask_empty_right _) ?_))
          rw [flipMask_emptyMask]
          let Z := flipMask X (singleMask gX)
          refine (gadgetPhi_eval_iff hs Z).mpr (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
          . exact implChain_eval_const false (fun v hv => by
              match List.mem_map.mp hv with
              | Exists.intro p (And.intro _ heq) =>
                subst heq; dsimp only [Z, flipMask, singleMask]
                rw [decide_eq_false (Ne.symm (gX_ne_gBetaL p)), Bool.xor_false, hlow p])
          . intro hlast
            dsimp only [Z, flipMask, singleMask] at hlast
            rw [decide_eq_false (Ne.symm (gX_ne_gBetaL _)), Bool.xor_false, hlow _] at hlast
            cases hlast
          . intro _
            dsimp only [Z, flipMask, singleMask]
            rw [decide_eq_false (Ne.symm (gX_ne_gBetaU _)), Bool.xor_false, hup _]
          . exact implChain_eval_const true (fun v hv => by
              match List.mem_map.mp hv with
              | Exists.intro p (And.intro _ heq) =>
                subst heq; dsimp only [Z, flipMask, singleMask]
                rw [decide_eq_false (Ne.symm (gX_ne_gBetaU p)), Bool.xor_false, hup p])
        . subst hby
          refine Exists.intro (emptyMask _) (And.intro (by rw [countFin_emptyMask]; exact Nat.zero_le s)
            (And.intro (disjointMask_empty_right _) ?_))
          rw [flipMask_emptyMask]
          let Z := flipMask X (singleMask gY)
          refine (gadgetPhi_eval_iff hs Z).mpr (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
          . exact implChain_eval_const false (fun v hv => by
              match List.mem_map.mp hv with
              | Exists.intro p (And.intro _ heq) =>
                subst heq; dsimp only [Z, flipMask, singleMask]
                rw [decide_eq_false (Ne.symm (gY_ne_gBetaL p)), Bool.xor_false, hlow p])
          . intro hlast
            dsimp only [Z, flipMask, singleMask] at hlast
            rw [decide_eq_false (Ne.symm (gY_ne_gBetaL _)), Bool.xor_false, hlow _] at hlast
            cases hlast
          . intro _
            dsimp only [Z, flipMask, singleMask]
            rw [decide_eq_false (Ne.symm (gY_ne_gBetaU _)), Bool.xor_false, hup _]
          . exact implChain_eval_const true (fun v hv => by
              match List.mem_map.mp hv with
              | Exists.intro p (And.intro _ heq) =>
                subst heq; dsimp only [Z, flipMask, singleMask]
                rw [decide_eq_false (Ne.symm (gY_ne_gBetaU p)), Bool.xor_false, hup p])
        . cases hbl with
          | intro p hbp =>
            subst hbp
            let fxy : Fin (2 + 2 * s) := if X gX then gY else gX
            have hfxy_neL : forall q : Fin s, Not (fxy = gBetaL q) := fun q => by
              dsimp only [fxy]; cases hx : X gX
              . simp; exact gX_ne_gBetaL q
              . simp; exact gY_ne_gBetaL q
            have hfxy_neU : forall q : Fin s, Not (fxy = gBetaU q) := fun q => by
              dsimp only [fxy]; cases hx : X gX
              . simp; exact gX_ne_gBetaU q
              . simp; exact gY_ne_gBetaU q
            let L : List (Fin (2 + 2 * s)) :=
              fxy :: ((List.finRange s).filter (fun q => decide (p.val < q.val))).map gBetaL
            have hL_nd : L.Nodup := by
              refine List.nodup_cons.mpr (And.intro ?_ (nodup_map_of_inj (fun _ _ h => gBetaL_inj h)
                ((List.nodup_finRange s).filter _)))
              intro hm
              match List.mem_map.mp hm with
              | Exists.intro q (And.intro _ heq) => exact hfxy_neL q heq.symm
            have hL_len : L.length <= s := by
              have hsub : ((List.finRange s).filter (fun q => decide (p.val < q.val))).length <= s - 1 := by
                have hlt := nodup_length_lt_of_ssubset
                  ((List.nodup_finRange s).filter (fun q => decide (p.val < q.val)))
                  (fun z _ => List.mem_finRange z) (List.mem_finRange p)
                  (fun hm => by have hf := (List.mem_filter.mp hm).2; simp at hf)
                rw [List.length_finRange] at hlt; omega
              dsimp only [L]; rw [List.length_cons, List.length_map]; omega
            let R : BoolMask (2 + 2 * s) := fun z => L.contains z
            let Z := flipMask (flipMask X (singleMask (gBetaL p))) R
            have hR_L : forall q : Fin s, R (gBetaL q) = decide (p.val < q.val) := by
              intro q
              cases hd : decide (p.val < q.val)
              . cases hc : R (gBetaL q)
                . rfl
                . cases List.mem_cons.mp (contains_true_iff_mem.mp hc) with
                  | inl h => exact absurd h.symm (hfxy_neL q)
                  | inr hm =>
                    match List.mem_map.mp hm with
                    | Exists.intro q' (And.intro hqm heq) =>
                      have hqq := gBetaL_inj heq; subst hqq
                      have hf := (List.mem_filter.mp hqm).2; rw [hf] at hd; cases hd
              . exact contains_true_iff_mem.mpr (List.mem_cons_of_mem _ (List.mem_map.mpr
                  (Exists.intro q (And.intro (List.mem_filter.mpr
                    (And.intro (List.mem_finRange q) hd)) rfl))))
            have hR_U : forall q : Fin s, R (gBetaU q) = false := by
              intro q
              cases hc : R (gBetaU q)
              . rfl
              . cases List.mem_cons.mp (contains_true_iff_mem.mp hc) with
                | inl h => exact absurd h.symm (hfxy_neU q)
                | inr hm =>
                  match List.mem_map.mp hm with
                  | Exists.intro q' (And.intro _ heq) => exact absurd heq (gBetaL_ne_gBetaU q' q)
            have hZ_xy : Z gX = true /\ Z gY = true := by
              have hRf_xy : forall (v : Fin (2 + 2 * s)), Not (v = fxy) ->
                  (forall q : Fin s, Not (v = gBetaL q)) -> R v = false := by
                intro v hnf hnl
                cases hc : R v
                . rfl
                . cases List.mem_cons.mp (contains_true_iff_mem.mp hc) with
                  | inl h => exact absurd h hnf
                  | inr hm =>
                    match List.mem_map.mp hm with
                    | Exists.intro q (And.intro _ heq) => exact absurd heq.symm (hnl q)
              have hZx : Z gX = true := by
                dsimp only [Z, flipMask, singleMask]
                rw [decide_eq_false (gX_ne_gBetaL p), Bool.xor_false]
                cases hx : X gX
                . have hfxy : fxy = gX := by dsimp only [fxy]; rw [hx]; rfl
                  have hRt : R gX = true := contains_true_iff_mem.mpr (by rw [<- hfxy]; exact List.mem_cons_self ..)
                  rw [hRt]; rfl
                . have hnf : Not (gX = fxy) := by dsimp only [fxy]; rw [hx]; exact gX_ne_gY
                  rw [hRf_xy gX hnf gX_ne_gBetaL]; rfl
              have hZy : Z gY = true := by
                dsimp only [Z, flipMask, singleMask]
                rw [decide_eq_false (gY_ne_gBetaL p), Bool.xor_false]
                cases hx : X gX
                . have hnf : Not (gY = fxy) := by dsimp only [fxy]; rw [hx]; exact Ne.symm gX_ne_gY
                  have hyT : X gY = true := by cases hy : X gY <;> simp [hx, hy] at hneq; rfl
                  rw [hyT, hRf_xy gY hnf gY_ne_gBetaL]; rfl
                . have hfxy : fxy = gY := by dsimp only [fxy]; rw [hx]; rfl
                  have hyF : X gY = false := by cases hy : X gY <;> simp [hx, hy] at hneq; rfl
                  have hRt : R gY = true := contains_true_iff_mem.mpr (by rw [<- hfxy]; exact List.mem_cons_self ..)
                  rw [hyF, hRt]; rfl
              exact And.intro hZx hZy
            refine Exists.intro R (And.intro (by rw [countFin_contains_nodup hL_nd]; exact hL_len)
              (And.intro ?_ ?_))
            . intro z hz
              have hzb : z = gBetaL p := of_decide_eq_true hz
              subst hzb
              rw [hR_L p, decide_eq_false (Nat.lt_irrefl p.val)]
            . refine (gadgetPhi_eval_iff hs Z).mpr (And.intro ?_ (And.intro (fun _ => hZ_xy)
                (And.intro (fun _ => ?_) ?_)))
              . refine (implChain_map_finRange_iff gBetaL Z).mpr (fun i hi hcur => ?_)
                have hge : p.val <= i := Classical.byContradiction (fun hlt => by
                  have hlt' : i < p.val := by omega
                  have hne : Not (gBetaL (Fin.mk i (by omega)) = gBetaL p) := fun h => by
                    have hv := congrArg Fin.val (gBetaL_inj h); dsimp only at hv; omega
                  dsimp only [Z, flipMask, singleMask] at hcur
                  rw [decide_eq_false hne, Bool.xor_false, hR_L _,
                    decide_eq_false (by dsimp only; omega), Bool.xor_false, hlow _] at hcur
                  cases hcur)
                have hne : Not (gBetaL (Fin.mk (i + 1) hi) = gBetaL p) := fun h => by
                  have hv := congrArg Fin.val (gBetaL_inj h); dsimp only at hv; omega
                dsimp only [Z, flipMask, singleMask]
                rw [decide_eq_false hne, Bool.xor_false, hR_L _,
                  decide_eq_true (by dsimp only; omega), hlow _]; rfl
              . dsimp only [Z, flipMask, singleMask]
                rw [decide_eq_false (Ne.symm (gBetaL_ne_gBetaU p _)), Bool.xor_false,
                  hR_U _, Bool.xor_false, hup _]
              . exact implChain_eval_const true (fun v hv => by
                  match List.mem_map.mp hv with
                  | Exists.intro q (And.intro _ heq) =>
                    subst heq
                    dsimp only [Z, flipMask, singleMask]
                    rw [decide_eq_false (Ne.symm (gBetaL_ne_gBetaU p q)), Bool.xor_false,
                      hR_U q, Bool.xor_false, hup q])
        . cases hbu with
          | intro p hbp =>
            subst hbp
            let txy : Fin (2 + 2 * s) := if X gX then gX else gY
            have htxy_neL : forall q : Fin s, Not (txy = gBetaL q) := fun q => by
              dsimp only [txy]; cases hx : X gX
              . simp; exact gY_ne_gBetaL q
              . simp; exact gX_ne_gBetaL q
            have htxy_neU : forall q : Fin s, Not (txy = gBetaU q) := fun q => by
              dsimp only [txy]; cases hx : X gX
              . simp; exact gY_ne_gBetaU q
              . simp; exact gX_ne_gBetaU q
            let L : List (Fin (2 + 2 * s)) :=
              txy :: ((List.finRange s).filter (fun q => decide (q.val < p.val))).map gBetaU
            have hL_nd : L.Nodup := by
              refine List.nodup_cons.mpr (And.intro ?_ (nodup_map_of_inj (fun _ _ h => gBetaU_inj h)
                ((List.nodup_finRange s).filter _)))
              intro hm
              match List.mem_map.mp hm with
              | Exists.intro q (And.intro _ heq) => exact htxy_neU q heq.symm
            have hL_len : L.length <= s := by
              have hsub : ((List.finRange s).filter (fun q => decide (q.val < p.val))).length <= s - 1 := by
                have hlt := nodup_length_lt_of_ssubset
                  ((List.nodup_finRange s).filter (fun q => decide (q.val < p.val)))
                  (fun z _ => List.mem_finRange z) (List.mem_finRange p)
                  (fun hm => by have hf := (List.mem_filter.mp hm).2; simp at hf)
                rw [List.length_finRange] at hlt; omega
              dsimp only [L]; rw [List.length_cons, List.length_map]; omega
            let R : BoolMask (2 + 2 * s) := fun z => L.contains z
            let Z := flipMask (flipMask X (singleMask (gBetaU p))) R
            have hR_U : forall q : Fin s, R (gBetaU q) = decide (q.val < p.val) := by
              intro q
              cases hd : decide (q.val < p.val)
              . cases hc : R (gBetaU q)
                . rfl
                . cases List.mem_cons.mp (contains_true_iff_mem.mp hc) with
                  | inl h => exact absurd h.symm (htxy_neU q)
                  | inr hm =>
                    match List.mem_map.mp hm with
                    | Exists.intro q' (And.intro hqm heq) =>
                      have hqq := gBetaU_inj heq; subst hqq
                      have hf := (List.mem_filter.mp hqm).2; rw [hf] at hd; cases hd
              . exact contains_true_iff_mem.mpr (List.mem_cons_of_mem _ (List.mem_map.mpr
                  (Exists.intro q (And.intro (List.mem_filter.mpr
                    (And.intro (List.mem_finRange q) hd)) rfl))))
            have hR_L : forall q : Fin s, R (gBetaL q) = false := by
              intro q
              cases hc : R (gBetaL q)
              . rfl
              . cases List.mem_cons.mp (contains_true_iff_mem.mp hc) with
                | inl h => exact absurd h.symm (htxy_neL q)
                | inr hm =>
                  match List.mem_map.mp hm with
                  | Exists.intro q' (And.intro _ heq) => exact absurd heq.symm (gBetaL_ne_gBetaU q q')
            have hZ_xy : Z gX = false /\ Z gY = false := by
              have hRf_xy : forall (v : Fin (2 + 2 * s)), Not (v = txy) ->
                  (forall q : Fin s, Not (v = gBetaU q)) -> R v = false := by
                intro v hnf hnu
                cases hc : R v
                . rfl
                . cases List.mem_cons.mp (contains_true_iff_mem.mp hc) with
                  | inl h => exact absurd h hnf
                  | inr hm =>
                    match List.mem_map.mp hm with
                    | Exists.intro q (And.intro _ heq) => exact absurd heq.symm (hnu q)
              have hZx : Z gX = false := by
                dsimp only [Z, flipMask, singleMask]
                rw [decide_eq_false (gX_ne_gBetaU p), Bool.xor_false]
                cases hx : X gX
                . have hnf : Not (gX = txy) := by dsimp only [txy]; rw [hx]; exact gX_ne_gY
                  rw [hRf_xy gX hnf gX_ne_gBetaU]; rfl
                . have htxy : txy = gX := by dsimp only [txy]; rw [hx]; rfl
                  have hRt : R gX = true := contains_true_iff_mem.mpr (by rw [<- htxy]; exact List.mem_cons_self ..)
                  rw [hRt]; rfl
              have hZy : Z gY = false := by
                dsimp only [Z, flipMask, singleMask]
                rw [decide_eq_false (gY_ne_gBetaU p), Bool.xor_false]
                cases hx : X gX
                . have htxy : txy = gY := by dsimp only [txy]; rw [hx]; rfl
                  have hyT : X gY = true := by cases hy : X gY <;> simp [hx, hy] at hneq; rfl
                  have hRt : R gY = true := contains_true_iff_mem.mpr (by rw [<- htxy]; exact List.mem_cons_self ..)
                  rw [hyT, hRt]; rfl
                . have hnf : Not (gY = txy) := by dsimp only [txy]; rw [hx]; exact Ne.symm gX_ne_gY
                  have hyF : X gY = false := by cases hy : X gY <;> simp [hx, hy] at hneq; rfl
                  rw [hyF, hRf_xy gY hnf gY_ne_gBetaU]; rfl
              exact And.intro hZx hZy
            refine Exists.intro R (And.intro (by rw [countFin_contains_nodup hL_nd]; exact hL_len)
              (And.intro ?_ ?_))
            . intro z hz
              have hzb : z = gBetaU p := of_decide_eq_true hz
              subst hzb
              rw [hR_U p, decide_eq_false (Nat.lt_irrefl p.val)]
            . refine (gadgetPhi_eval_iff hs Z).mpr (And.intro ?_ (And.intro (fun hlast => ?_)
                (And.intro (fun ho => ?_) ?_)))
              . exact implChain_eval_const false (fun v hv => by
                  match List.mem_map.mp hv with
                  | Exists.intro q (And.intro _ heq) =>
                    subst heq
                    dsimp only [Z, flipMask, singleMask]
                    rw [decide_eq_false (gBetaL_ne_gBetaU q p), Bool.xor_false,
                      hR_L q, Bool.xor_false, hlow q])
              . dsimp only [Z, flipMask, singleMask] at hlast
                rw [decide_eq_false (gBetaL_ne_gBetaU _ p), Bool.xor_false,
                  hR_L _, Bool.xor_false, hlow _] at hlast
                cases hlast
              . exfalso
                cases ho with
                | inl h => rw [hZ_xy.1] at h; cases h
                | inr h => rw [hZ_xy.2] at h; cases h
              . refine (implChain_map_finRange_iff gBetaU Z).mpr (fun i hi hcur => ?_)
                have hgt : p.val < i + 1 := Classical.byContradiction (fun hle => by
                  have hlt : i < p.val := by omega
                  have hne : Not (gBetaU (Fin.mk i (by omega)) = gBetaU p) := fun h => by
                    have hv := congrArg Fin.val (gBetaU_inj h); dsimp only at hv; omega
                  dsimp only [Z, flipMask, singleMask] at hcur
                  rw [decide_eq_false hne, Bool.xor_false, hR_U _,
                    decide_eq_true (by dsimp only; omega), hup _] at hcur
                  cases hcur)
                have hne : Not (gBetaU (Fin.mk (i + 1) hi) = gBetaU p) := fun h => by
                  have hv := congrArg Fin.val (gBetaU_inj h); dsimp only at hv; omega
                dsimp only [Z, flipMask, singleMask]
                rw [decide_eq_false hne, Bool.xor_false, hR_U _,
                  decide_eq_false (by dsimp only; omega), Bool.xor_false, hup _]

/-! ## Section 3: `NP`-Completeness of `delta(1, s)-Horn-SAT` for `s >= 1` (`Theorem 4.17`, `[Roy06-P2-3]`) -/

/-- Total variable count in the repaired `Theorem 4.17` Horn reduction for `n` source variables,
`m` 3-SAT clauses, and repair budget `s >= 1`. -/
def thm417Vars (n m s : Nat) : Nat :=
  2 * n + (s + 1) + n * (2 * s) + m * (4 + 3 * (s - 1))

private def t417X {n m s : Nat} (k : Fin n) : Fin (thm417Vars n m s) :=
  Fin.mk k.val (by dsimp only [thm417Vars]; omega)

private def t417Xp {n m s : Nat} (k : Fin n) : Fin (thm417Vars n m s) :=
  Fin.mk (n + k.val) (by dsimp only [thm417Vars]; omega)

private def t417A {n m s : Nat} (p : Fin (s + 1)) : Fin (thm417Vars n m s) :=
  Fin.mk (2 * n + p.val) (by dsimp only [thm417Vars]; omega)

private def t417BetaL {n m s : Nat} (k : Fin n) (p : Fin s) : Fin (thm417Vars n m s) :=
  Fin.mk (2 * n + (s + 1) + k.val * (2 * s) + p.val) (by
    dsimp only [thm417Vars]
    have hk : (k.val + 1) * (2 * s) <= n * (2 * s) := Nat.mul_le_mul_right _ k.isLt
    rw [Nat.add_mul, Nat.one_mul] at hk
    have hp := p.isLt
    omega)

private def t417BetaU {n m s : Nat} (k : Fin n) (p : Fin s) : Fin (thm417Vars n m s) :=
  Fin.mk (2 * n + (s + 1) + k.val * (2 * s) + s + p.val) (by
    dsimp only [thm417Vars]
    have hk : (k.val + 1) * (2 * s) <= n * (2 * s) := Nat.mul_le_mul_right _ k.isLt
    rw [Nat.add_mul, Nat.one_mul] at hk
    have hp := p.isLt
    omega)

private def t417Z {n m s : Nat} (i : Fin m) : Fin (thm417Vars n m s) :=
  Fin.mk (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1))) (by
    dsimp only [thm417Vars]
    have hi : (i.val + 1) * (4 + 3 * (s - 1)) <= m * (4 + 3 * (s - 1)) :=
      Nat.mul_le_mul_right _ i.isLt
    rw [Nat.add_mul, Nat.one_mul] at hi
    omega)

private def t417W {n m s : Nat} (i : Fin m) (j : Fin 3) : Fin (thm417Vars n m s) :=
  Fin.mk (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) + 1 + j.val) (by
    dsimp only [thm417Vars]
    have hi : (i.val + 1) * (4 + 3 * (s - 1)) <= m * (4 + 3 * (s - 1)) :=
      Nat.mul_le_mul_right _ i.isLt
    rw [Nat.add_mul, Nat.one_mul] at hi
    have hj := j.isLt
    omega)

private def t417Alpha {n m s : Nat} (i : Fin m) (j : Fin 3) (p : Fin (s - 1)) :
    Fin (thm417Vars n m s) :=
  Fin.mk (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) + 4 + j.val * (s - 1) + p.val) (by
    dsimp only [thm417Vars]
    have hi : (i.val + 1) * (4 + 3 * (s - 1)) <= m * (4 + 3 * (s - 1)) :=
      Nat.mul_le_mul_right _ i.isLt
    rw [Nat.add_mul, Nat.one_mul] at hi
    have hj : (j.val + 1) * (s - 1) <= 3 * (s - 1) := Nat.mul_le_mul_right _ j.isLt
    rw [Nat.add_mul, Nat.one_mul] at hj
    have hp := p.isLt
    omega)

private theorem t417_block_inj {stride i1 r1 i2 r2 : Nat} (hr1 : r1 < stride) (hr2 : r2 < stride)
    (heq : i1 * stride + r1 = i2 * stride + r2) : i1 = i2 /\ r1 = r2 := by
  have hlt : Not (i1 < i2) /\ Not (i2 < i1) := by
    constructor
    . intro h
      have h1 : (i1 + 1) * stride <= i2 * stride := Nat.mul_le_mul_right _ h
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    . intro h
      have h1 : (i2 + 1) * stride <= i1 * stride := Nat.mul_le_mul_right _ h
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hi : i1 = i2 := by omega
  subst hi
  exact And.intro rfl (by omega)

private theorem t417X_inj {n m s : Nat} {k1 k2 : Fin n}
    (h : t417X (m := m) (s := s) k1 = t417X k2) : k1 = k2 :=
  Fin.ext (by have hv := congrArg Fin.val h; exact hv)

private theorem t417Xp_inj {n m s : Nat} {k1 k2 : Fin n}
    (h : t417Xp (m := m) (s := s) k1 = t417Xp k2) : k1 = k2 :=
  Fin.ext (by have hv := congrArg Fin.val h; dsimp only [t417Xp] at hv; omega)

private theorem t417A_inj {n m s : Nat} {p1 p2 : Fin (s + 1)}
    (h : t417A (n := n) (m := m) p1 = t417A p2) : p1 = p2 :=
  Fin.ext (by have hv := congrArg Fin.val h; dsimp only [t417A] at hv; omega)

private theorem t417BetaL_inj {n m s : Nat} {k1 k2 : Fin n} {p1 p2 : Fin s}
    (h : t417BetaL (m := m) k1 p1 = t417BetaL k2 p2) : k1 = k2 /\ p1 = p2 := by
  have hv := congrArg Fin.val h; dsimp only [t417BetaL] at hv
  have hb := t417_block_inj (stride := 2 * s) (i1 := k1.val) (r1 := p1.val)
    (i2 := k2.val) (r2 := p2.val) (by have := p1.isLt; omega) (by have := p2.isLt; omega) (by omega)
  exact And.intro (Fin.ext hb.1) (Fin.ext hb.2)

private theorem t417BetaU_inj {n m s : Nat} {k1 k2 : Fin n} {p1 p2 : Fin s}
    (h : t417BetaU (m := m) k1 p1 = t417BetaU k2 p2) : k1 = k2 /\ p1 = p2 := by
  have hv := congrArg Fin.val h; dsimp only [t417BetaU] at hv
  have hb := t417_block_inj (stride := 2 * s) (i1 := k1.val) (r1 := s + p1.val)
    (i2 := k2.val) (r2 := s + p2.val) (by have := p1.isLt; omega) (by have := p2.isLt; omega) (by omega)
  exact And.intro (Fin.ext hb.1) (Fin.ext (by omega))

private theorem t417Z_inj {n m s : Nat} {i1 i2 : Fin m}
    (h : t417Z (n := n) (s := s) i1 = t417Z i2) : i1 = i2 := by
  have hv := congrArg Fin.val h; dsimp only [t417Z] at hv
  have hb := t417_block_inj (stride := 4 + 3 * (s - 1)) (i1 := i1.val) (r1 := 0)
    (i2 := i2.val) (r2 := 0) (by omega) (by omega) (by omega)
  exact Fin.ext hb.1

private theorem t417W_inj {n m s : Nat} {i1 i2 : Fin m} {j1 j2 : Fin 3}
    (h : t417W (n := n) (s := s) i1 j1 = t417W i2 j2) : i1 = i2 /\ j1 = j2 := by
  have hv := congrArg Fin.val h; dsimp only [t417W] at hv
  have hj1 := j1.isLt; have hj2 := j2.isLt
  have hb := t417_block_inj (stride := 4 + 3 * (s - 1)) (i1 := i1.val) (r1 := 1 + j1.val)
    (i2 := i2.val) (r2 := 1 + j2.val) (by omega) (by omega) (by omega)
  exact And.intro (Fin.ext hb.1) (Fin.ext (by omega))

private theorem t417Alpha_inj {n m s : Nat} {i1 i2 : Fin m} {j1 j2 : Fin 3} {p1 p2 : Fin (s - 1)}
    (h : t417Alpha (n := n) i1 j1 p1 = t417Alpha i2 j2 p2) : i1 = i2 /\ j1 = j2 /\ p1 = p2 := by
  have hv := congrArg Fin.val h; dsimp only [t417Alpha] at hv
  have hj1 := j1.isLt; have hj2 := j2.isLt
  have hp1 := p1.isLt; have hp2 := p2.isLt
  have hr1 : 4 + j1.val * (s - 1) + p1.val < 4 + 3 * (s - 1) := by
    have h1 : (j1.val + 1) * (s - 1) <= 3 * (s - 1) := Nat.mul_le_mul_right _ hj1
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hr2 : 4 + j2.val * (s - 1) + p2.val < 4 + 3 * (s - 1) := by
    have h2 : (j2.val + 1) * (s - 1) <= 3 * (s - 1) := Nat.mul_le_mul_right _ hj2
    rw [Nat.add_mul, Nat.one_mul] at h2; omega
  have h1 : i1.val * (4 + 3 * (s - 1)) + (4 + j1.val * (s - 1) + p1.val) =
      i2.val * (4 + 3 * (s - 1)) + (4 + j2.val * (s - 1) + p2.val) := by omega
  have hb1 := t417_block_inj hr1 hr2 h1
  have hrem : j1.val * (s - 1) + p1.val = j2.val * (s - 1) + p2.val := by
    have ha := hb1.2
    rw [Nat.add_assoc] at ha
    have h1' : (4 + j1.val * (s - 1)) + p1.val = 4 + (j1.val * (s - 1) + p1.val) := by omega
    have h2' : (4 + j2.val * (s - 1)) + p2.val = 4 + (j2.val * (s - 1) + p2.val) := by omega
    omega
  have hb2 := t417_block_inj hp1 hp2 hrem
  exact And.intro (Fin.ext hb1.1) (And.intro (Fin.ext hb2.1) (Fin.ext hb2.2))

private def t417Zone {n m s : Nat} (b : Fin (thm417Vars n m s)) : Nat :=
  if b.val < n then 0
  else if b.val < 2 * n then 1
  else if b.val < 2 * n + (s + 1) then 2
  else if b.val < 2 * n + (s + 1) + n * (2 * s) then
    if ((b.val - (2 * n + (s + 1))) % (2 * s)) < s then 3 else 4
  else
    let rem := (b.val - (2 * n + (s + 1) + n * (2 * s))) % (4 + 3 * (s - 1))
    if rem = 0 then 5 else if rem < 4 then 6 else 7

private theorem t417Zone_X {n m s : Nat} (k : Fin n) :
    t417Zone (t417X (m := m) (s := s) k) = 0 := by
  dsimp only [t417Zone, t417X]; simp [k.isLt]

private theorem t417Zone_Xp {n m s : Nat} (k : Fin n) :
    t417Zone (t417Xp (m := m) (s := s) k) = 1 := by
  dsimp only [t417Zone, t417Xp]
  have h1 : Not (n + k.val < n) := by omega
  have h2 : n + k.val < 2 * n := by have := k.isLt; omega
  simp [h1, h2]

private theorem t417Zone_A {n m s : Nat} (p : Fin (s + 1)) :
    t417Zone (t417A (n := n) (m := m) p) = 2 := by
  dsimp only [t417Zone, t417A]
  have h1 : Not (2 * n + p.val < n) := by omega
  have h2 : Not (2 * n + p.val < 2 * n) := by omega
  have h3 : 2 * n + p.val < 2 * n + (s + 1) := by have := p.isLt; omega
  simp [h1, h2, h3]

private theorem t417Zone_BetaL {n m s : Nat} (k : Fin n) (p : Fin s) :
    t417Zone (t417BetaL (m := m) k p) = 3 := by
  dsimp only [t417Zone, t417BetaL]
  have hp := p.isLt
  have hk : (k.val + 1) * (2 * s) <= n * (2 * s) := Nat.mul_le_mul_right _ k.isLt
  rw [Nat.add_mul, Nat.one_mul] at hk
  have h1 : Not (2 * n + (s + 1) + k.val * (2 * s) + p.val < n) := by omega
  have h2 : Not (2 * n + (s + 1) + k.val * (2 * s) + p.val < 2 * n) := by omega
  have h3 : Not (2 * n + (s + 1) + k.val * (2 * s) + p.val < 2 * n + (s + 1)) := by omega
  have h4 : 2 * n + (s + 1) + k.val * (2 * s) + p.val < 2 * n + (s + 1) + n * (2 * s) := by omega
  have hsub : 2 * n + (s + 1) + k.val * (2 * s) + p.val - (2 * n + (s + 1)) =
      p.val + (2 * s) * k.val := by rw [Nat.mul_comm (2 * s) k.val]; omega
  have hmod : (2 * n + (s + 1) + k.val * (2 * s) + p.val - (2 * n + (s + 1))) % (2 * s) = p.val := by
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  simp [h1, h2, h3, h4, hmod, hp]

private theorem t417Zone_BetaU {n m s : Nat} (k : Fin n) (p : Fin s) :
    t417Zone (t417BetaU (m := m) k p) = 4 := by
  dsimp only [t417Zone, t417BetaU]
  have hp := p.isLt
  have hk : (k.val + 1) * (2 * s) <= n * (2 * s) := Nat.mul_le_mul_right _ k.isLt
  rw [Nat.add_mul, Nat.one_mul] at hk
  have h1 : Not (2 * n + (s + 1) + k.val * (2 * s) + s + p.val < n) := by omega
  have h2 : Not (2 * n + (s + 1) + k.val * (2 * s) + s + p.val < 2 * n) := by omega
  have h3 : Not (2 * n + (s + 1) + k.val * (2 * s) + s + p.val < 2 * n + (s + 1)) := by omega
  have h4 : 2 * n + (s + 1) + k.val * (2 * s) + s + p.val < 2 * n + (s + 1) + n * (2 * s) := by omega
  have hsub : 2 * n + (s + 1) + k.val * (2 * s) + s + p.val - (2 * n + (s + 1)) =
      (s + p.val) + (2 * s) * k.val := by rw [Nat.mul_comm (2 * s) k.val]; omega
  have hmod : (2 * n + (s + 1) + k.val * (2 * s) + s + p.val - (2 * n + (s + 1))) % (2 * s) =
      s + p.val := by
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hge : Not (s + p.val < s) := by omega
  simp [h1, h2, h3, h4, hmod, hge]

private theorem t417Zone_Z {n m s : Nat} (i : Fin m) :
    t417Zone (t417Z (n := n) (s := s) i) = 5 := by
  dsimp only [t417Zone, t417Z]
  have h1 : Not (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) < n) := by omega
  have h2 : Not (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) < 2 * n) := by omega
  have h3 : Not (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) < 2 * n + (s + 1)) := by omega
  have h4 : Not (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) <
      2 * n + (s + 1) + n * (2 * s)) := by omega
  have hsub : 2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) -
      (2 * n + (s + 1) + n * (2 * s)) = (4 + 3 * (s - 1)) * i.val := by
    rw [Nat.mul_comm (4 + 3 * (s - 1)) i.val]; omega
  have hmod : (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) -
      (2 * n + (s + 1) + n * (2 * s))) % (4 + 3 * (s - 1)) = 0 := by
    rw [hsub, Nat.mul_mod_right]
  simp [h1, h2, h3, h4]

private theorem t417Zone_W {n m s : Nat} (i : Fin m) (j : Fin 3) :
    t417Zone (t417W (n := n) (s := s) i j) = 6 := by
  dsimp only [t417Zone, t417W]
  have hj := j.isLt
  have h1 : Not (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) + 1 + j.val < n) := by omega
  have h2 : Not (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) + 1 + j.val < 2 * n) := by omega
  have h3 : Not (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) + 1 + j.val <
      2 * n + (s + 1)) := by omega
  have h4 : Not (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) + 1 + j.val <
      2 * n + (s + 1) + n * (2 * s)) := by omega
  have hsub : 2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) + 1 + j.val -
      (2 * n + (s + 1) + n * (2 * s)) = (1 + j.val) + (4 + 3 * (s - 1)) * i.val := by
    rw [Nat.mul_comm (4 + 3 * (s - 1)) i.val]; omega
  have hmod : (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) + 1 + j.val -
      (2 * n + (s + 1) + n * (2 * s))) % (4 + 3 * (s - 1)) = 1 + j.val := by
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hlt4 : 1 + j.val < 4 := by omega
  simp [h1, h2, h3, h4, hmod, hlt4]

private theorem t417Zone_Alpha {n m s : Nat} (i : Fin m) (j : Fin 3) (p : Fin (s - 1)) :
    t417Zone (t417Alpha (n := n) i j p) = 7 := by
  dsimp only [t417Zone, t417Alpha]
  have hj := j.isLt; have hp := p.isLt
  have hj3 : (j.val + 1) * (s - 1) <= 3 * (s - 1) := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at hj3
  have h1 : Not (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) +
      4 + j.val * (s - 1) + p.val < n) := by omega
  have h2 : Not (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) +
      4 + j.val * (s - 1) + p.val < 2 * n) := by omega
  have h3 : Not (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) +
      4 + j.val * (s - 1) + p.val < 2 * n + (s + 1)) := by omega
  have h4 : Not (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) +
      4 + j.val * (s - 1) + p.val < 2 * n + (s + 1) + n * (2 * s)) := by omega
  have hsub : 2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) +
      4 + j.val * (s - 1) + p.val - (2 * n + (s + 1) + n * (2 * s)) =
      (4 + j.val * (s - 1) + p.val) + (4 + 3 * (s - 1)) * i.val := by
    rw [Nat.mul_comm (4 + 3 * (s - 1)) i.val]; omega
  have hmod : (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) +
      4 + j.val * (s - 1) + p.val - (2 * n + (s + 1) + n * (2 * s))) % (4 + 3 * (s - 1)) =
      4 + j.val * (s - 1) + p.val := by
    rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hge4 : Not (4 + j.val * (s - 1) + p.val < 4) := by omega
  simp [h1, h2, h3, h4, hmod, hge4]

private theorem t417_fin_cases {n m s : Nat} (b : Fin (thm417Vars n m s)) :
    (Exists fun k : Fin n => b = t417X k) \/
    (Exists fun k : Fin n => b = t417Xp k) \/
    (Exists fun p : Fin (s + 1) => b = t417A p) \/
    (Exists fun k : Fin n => Exists fun p : Fin s => b = t417BetaL k p) \/
    (Exists fun k : Fin n => Exists fun p : Fin s => b = t417BetaU k p) \/
    (Exists fun i : Fin m => b = t417Z i) \/
    (Exists fun i : Fin m => Exists fun j : Fin 3 => b = t417W i j) \/
    (Exists fun i : Fin m => Exists fun j : Fin 3 => Exists fun p : Fin (s - 1) =>
      b = t417Alpha i j p) := by
  by_cases h0 : b.val < n
  . exact Or.inl (Exists.intro (Fin.mk b.val h0) (Fin.ext rfl))
  . by_cases h1 : b.val < 2 * n
    . refine Or.inr (Or.inl (Exists.intro (Fin.mk (b.val - n) (by omega)) (Fin.ext ?_)))
      dsimp only [t417Xp]; omega
    . by_cases h2 : b.val < 2 * n + (s + 1)
      . refine Or.inr (Or.inr (Or.inl (Exists.intro (Fin.mk (b.val - 2 * n) (by omega)) (Fin.ext ?_))))
        dsimp only [t417A]; omega
      . by_cases h3 : b.val < 2 * n + (s + 1) + n * (2 * s)
        . right; right; right
          let off := b.val - (2 * n + (s + 1))
          have hoff : off < n * (2 * s) := by omega
          have hs_pos : 0 < 2 * s := by
            cases s with
            | zero => simp [off] at hoff
            | succ s' => omega
          let k : Fin n := Fin.mk (off / (2 * s)) ((Nat.div_lt_iff_lt_mul hs_pos).mpr hoff)
          let r := off % (2 * s)
          have hr : r < 2 * s := Nat.mod_lt off hs_pos
          have hdiv : off = k.val * (2 * s) + r := by
            have h := (Nat.div_add_mod off (2 * s)).symm
            rw [Nat.mul_comm] at h; exact h
          by_cases hrs : r < s
          . left
            refine Exists.intro k (Exists.intro (Fin.mk r hrs) (Fin.ext ?_))
            dsimp only [t417BetaL]; dsimp only [off] at hdiv; omega
          . right; left
            refine Exists.intro k (Exists.intro (Fin.mk (r - s) (by omega)) (Fin.ext ?_))
            dsimp only [t417BetaU]; dsimp only [off] at hdiv; omega
        . right; right; right; right; right
          let off := b.val - (2 * n + (s + 1) + n * (2 * s))
          have hb_lt := b.isLt; dsimp only [thm417Vars] at hb_lt
          have hoff : off < m * (4 + 3 * (s - 1)) := by omega
          let stride := 4 + 3 * (s - 1)
          have hst_pos : 0 < stride := by dsimp only [stride]; omega
          let i : Fin m := Fin.mk (off / stride) ((Nat.div_lt_iff_lt_mul hst_pos).mpr hoff)
          let r := off % stride
          have hr : r < stride := Nat.mod_lt off hst_pos
          have hdiv : off = i.val * (4 + 3 * (s - 1)) + r := by
            have h := (Nat.div_add_mod off stride).symm
            rw [Nat.mul_comm] at h; exact h
          by_cases hr0 : r = 0
          . left
            refine Exists.intro i (Fin.ext ?_)
            dsimp only [t417Z]; dsimp only [off] at hdiv; omega
          . by_cases hr4 : r < 4
            . right; left
              refine Exists.intro i (Exists.intro (Fin.mk (r - 1) (by omega)) (Fin.ext ?_))
              dsimp only [t417W]; dsimp only [off] at hdiv; omega
            . right; right
              have hs1_pos : 0 < s - 1 := by
                cases hs1 : s - 1 with
                | zero => dsimp only [stride] at hr; rw [hs1] at hr; omega
                | succ s' => omega
              let r' := r - 4
              have hr' : r' < 3 * (s - 1) := by dsimp only [stride] at hr; omega
              let j : Fin 3 := Fin.mk (r' / (s - 1)) ((Nat.div_lt_iff_lt_mul hs1_pos).mpr hr')
              let p : Fin (s - 1) := Fin.mk (r' % (s - 1)) (Nat.mod_lt r' hs1_pos)
              have hjp : r - 4 = j.val * (s - 1) + p.val := by
                have h := (Nat.div_add_mod r' (s - 1)).symm
                rw [Nat.mul_comm] at h; exact h
              refine Exists.intro i (Exists.intro j (Exists.intro p (Fin.ext ?_)))
              dsimp only [t417Alpha]; dsimp only [off] at hdiv; omega

private def t417PhiEmb {n m s : Nat} (k : Fin n) :
    Fin (2 + 2 * s) -> Fin (thm417Vars n m s) := fun v =>
  if h0 : v.val = 0 then t417X k
  else if h1 : v.val = 1 then t417Xp k
  else if hl : v.val < 2 + s then t417BetaL k (Fin.mk (v.val - 2) (by omega))
  else t417BetaU k (Fin.mk (v.val - (2 + s)) (by have := v.isLt; omega))

private theorem t417PhiEmb_gX {n m s : Nat} (k : Fin n) :
    t417PhiEmb (m := m) (s := s) k gX = t417X k := rfl

private theorem t417PhiEmb_gY {n m s : Nat} (k : Fin n) :
    t417PhiEmb (m := m) (s := s) k gY = t417Xp k := rfl

private theorem t417PhiEmb_gBetaL {n m s : Nat} (k : Fin n) (p : Fin s) :
    t417PhiEmb (m := m) (s := s) k (gBetaL p) = t417BetaL k p := by
  dsimp only [t417PhiEmb, gBetaL]
  have h1 : Not (2 + p.val = 0) := by omega
  have h2 : Not (2 + p.val = 1) := by omega
  have h3 : 2 + p.val < 2 + s := by have := p.isLt; omega
  simp only [h1, h2, h3, dite_false, dite_true]
  exact congrArg (t417BetaL k) (Fin.ext (by simp))

private theorem t417PhiEmb_gBetaU {n m s : Nat} (k : Fin n) (p : Fin s) :
    t417PhiEmb (m := m) (s := s) k (gBetaU p) = t417BetaU k p := by
  dsimp only [t417PhiEmb, gBetaU]
  have h1 : Not (2 + s + p.val = 0) := by omega
  have h2 : Not (2 + s + p.val = 1) := by omega
  have h3 : Not (2 + s + p.val < 2 + s) := by omega
  simp only [h1, h2, h3, dite_false]
  exact congrArg (t417BetaU k) (Fin.ext (by simp))

private theorem t417PhiEmb_inj {n m s : Nat} (k : Fin n) :
    Function.Injective (t417PhiEmb (m := m) (s := s) k) := by
  intro v1 v2 heq
  rcases gadget_fin_cases v1 with h1 | h1 | h1 | h1
  . subst h1; rw [t417PhiEmb_gX] at heq
    rcases gadget_fin_cases v2 with h2 | h2 | h2 | h2
    . exact h2.symm
    . rw [h2, t417PhiEmb_gY] at heq
      have hz := congrArg t417Zone heq; rw [t417Zone_X, t417Zone_Xp] at hz; cases hz
    . cases h2 with | intro p2 hp2 =>
      rw [hp2, t417PhiEmb_gBetaL] at heq
      have hz := congrArg t417Zone heq; rw [t417Zone_X, t417Zone_BetaL] at hz; cases hz
    . cases h2 with | intro p2 hp2 =>
      rw [hp2, t417PhiEmb_gBetaU] at heq
      have hz := congrArg t417Zone heq; rw [t417Zone_X, t417Zone_BetaU] at hz; cases hz
  . subst h1; rw [t417PhiEmb_gY] at heq
    rcases gadget_fin_cases v2 with h2 | h2 | h2 | h2
    . rw [h2, t417PhiEmb_gX] at heq
      have hz := congrArg t417Zone heq; rw [t417Zone_Xp, t417Zone_X] at hz; cases hz
    . exact h2.symm
    . cases h2 with | intro p2 hp2 =>
      rw [hp2, t417PhiEmb_gBetaL] at heq
      have hz := congrArg t417Zone heq; rw [t417Zone_Xp, t417Zone_BetaL] at hz; cases hz
    . cases h2 with | intro p2 hp2 =>
      rw [hp2, t417PhiEmb_gBetaU] at heq
      have hz := congrArg t417Zone heq; rw [t417Zone_Xp, t417Zone_BetaU] at hz; cases hz
  . cases h1 with | intro p1 hp1 =>
    subst hp1; rw [t417PhiEmb_gBetaL] at heq
    rcases gadget_fin_cases v2 with h2 | h2 | h2 | h2
    . rw [h2, t417PhiEmb_gX] at heq
      have hz := congrArg t417Zone heq; rw [t417Zone_BetaL, t417Zone_X] at hz; cases hz
    . rw [h2, t417PhiEmb_gY] at heq
      have hz := congrArg t417Zone heq; rw [t417Zone_BetaL, t417Zone_Xp] at hz; cases hz
    . cases h2 with | intro p2 hp2 =>
      rw [hp2, t417PhiEmb_gBetaL] at heq
      have hp := (t417BetaL_inj heq).2; subst hp; exact hp2.symm
    . cases h2 with | intro p2 hp2 =>
      rw [hp2, t417PhiEmb_gBetaU] at heq
      have hz := congrArg t417Zone heq; rw [t417Zone_BetaL, t417Zone_BetaU] at hz; cases hz
  . cases h1 with | intro p1 hp1 =>
    subst hp1; rw [t417PhiEmb_gBetaU] at heq
    rcases gadget_fin_cases v2 with h2 | h2 | h2 | h2
    . rw [h2, t417PhiEmb_gX] at heq
      have hz := congrArg t417Zone heq; rw [t417Zone_BetaU, t417Zone_X] at hz; cases hz
    . rw [h2, t417PhiEmb_gY] at heq
      have hz := congrArg t417Zone heq; rw [t417Zone_BetaU, t417Zone_Xp] at hz; cases hz
    . cases h2 with | intro p2 hp2 =>
      rw [hp2, t417PhiEmb_gBetaL] at heq
      have hz := congrArg t417Zone heq; rw [t417Zone_BetaU, t417Zone_BetaL] at hz; cases hz
    . cases h2 with | intro p2 hp2 =>
      rw [hp2, t417PhiEmb_gBetaU] at heq
      have hp := (t417BetaU_inj heq).2; subst hp; exact hp2.symm

private def t417LitVar {n m s : Nat} (l : Lit2 n) : Fin (thm417Vars n m s) :=
  if l.pos then t417Xp l.var else t417X l.var

private def t417ClauseChain {n m s : Nat} (i : Fin m) (j : Fin 3) (l : Lit2 n) :
    List (Fin (thm417Vars n m s)) :=
  t417LitVar l :: ((List.finRange (s - 1)).map (t417Alpha i j)) ++ [t417W i j]

private def t417ZChain {n m s : Nat} (i : Fin m) : List (Fin (thm417Vars n m s)) :=
  t417Z i :: (List.finRange (s + 1)).map t417A

/-- Repaired polynomial-time Karp reduction from `3-SAT` (`DistinctKCNF n 3`) to `Horn-SAT`
for every `s >= 1` (`Theorem 4.17`, `[Roy06-P2-3]`): handles `s = 1` via `implChain` with
empty `alpha` list and drops any broad pure-literal assumption. -/
def reduce3SatToHorn {n : Nat} (s : Nat) (hs : 1 <= s) (T : DistinctKCNF n 3) :
    CNF (thm417Vars n T.length s) :=
  let clausePart : CNF (thm417Vars n T.length s) :=
    (List.finRange T.length).flatMap fun i =>
      let ci := T.get i
      [{ pos := [], neg := [t417Z i, t417W i 0, t417W i 1, t417W i 2] }] ++
      ((List.finRange 3).flatMap fun j => implChain (t417ClauseChain i j (ci.lits j))) ++
      implChain (t417ZChain i)
  let gadgetPart : CNF (thm417Vars n T.length s) :=
    (List.finRange n).flatMap fun k => embedCNF (t417PhiEmb k) (gadgetPhi s hs)
  clausePart ++ gadgetPart

/-- Every clause generated by `reduce3SatToHorn s hs T` is syntactically Horn (`|pos| <= 1`). -/
theorem reduce3SatToHorn_isHorn {n : Nat} (s : Nat) (hs : 1 <= s) (T : DistinctKCNF n 3) :
    (reduce3SatToHorn s hs T).IsHorn := by
  intro c hc
  dsimp only [reduce3SatToHorn] at hc
  rcases List.mem_append.mp hc with h1 | h2
  . match List.mem_flatMap.mp h1 with
    | Exists.intro i (And.intro _ hi) =>
      simp only [List.mem_append] at hi
      rcases hi with (hg1 | hg2) | hg3
      . simp only [List.mem_singleton] at hg1; subst hg1; exact Nat.zero_le 1
      . match List.mem_flatMap.mp hg2 with
        | Exists.intro j (And.intro _ hj) => exact implChain_isHorn _ c hj
      . exact implChain_isHorn _ c hg3
  . match List.mem_flatMap.mp h2 with
    | Exists.intro k (And.intro _ hk) =>
      exact embedCNF_isHorn (t417PhiEmb k) (gadgetPhi_isHorn s hs) c hk

/-- Every clause generated by `reduce3SatToHorn s hs T` is well-formed (`CNF.WF`). -/
theorem reduce3SatToHorn_WF {n : Nat} (s : Nat) (hs : 1 <= s) (T : DistinctKCNF n 3) :
    (reduce3SatToHorn s hs T).WF := by
  intro c hc
  dsimp only [reduce3SatToHorn] at hc
  rcases List.mem_append.mp hc with h1 | h2
  . match List.mem_flatMap.mp h1 with
    | Exists.intro i (And.intro _ hi) =>
      simp only [List.mem_append] at hi
      rcases hi with (hg1 | hg2) | hg3
      . simp only [List.mem_singleton] at hg1; subst hg1
        refine And.intro List.nodup_nil (And.intro ?_ (fun _ h _ => absurd h List.not_mem_nil))
        have h01 : Not (t417W (n := n) (s := s) i 0 = t417W i 1) := fun h => by
          have hv := congrArg Fin.val (t417W_inj h).2; cases hv
        have h02 : Not (t417W (n := n) (s := s) i 0 = t417W i 2) := fun h => by
          have hv := congrArg Fin.val (t417W_inj h).2; cases hv
        have h12 : Not (t417W (n := n) (s := s) i 1 = t417W i 2) := fun h => by
          have hv := congrArg Fin.val (t417W_inj h).2; cases hv
        have hzW : forall j : Fin 3, Not (t417Z (n := n) (s := s) i = t417W i j) := fun j h => by
          have hz := congrArg t417Zone h; rw [t417Zone_Z, t417Zone_W] at hz; cases hz
        refine List.nodup_cons.mpr (And.intro (fun hm => ?_)
          (List.nodup_cons.mpr (And.intro (fun hm => ?_)
            (List.nodup_cons.mpr (And.intro (fun hm => ?_)
              (List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil)))))))
        . simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h | h
          . exact hzW 0 h
          . exact hzW 1 h
          . exact hzW 2 h
        . simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with h | h
          . exact h01 h
          . exact h02 h
        . simp only [List.mem_singleton] at hm; exact h12 hm
      . match List.mem_flatMap.mp hg2 with
        | Exists.intro j (And.intro _ hj) =>
          refine implChain_WF ?_ c hj
          have hnd_a : ((List.finRange (s - 1)).map (t417Alpha (n := n) (m := T.length) (s := s) i j)).Nodup :=
            nodup_map_of_inj (fun _ _ h => (t417Alpha_inj h).2.2) (List.nodup_finRange (s - 1))
          have hl_ne_A : forall p : Fin (s - 1),
              Not (t417LitVar (m := T.length) (s := s) ((T.get i).lits j) = t417Alpha i j p) := fun p h => by
            have hz := congrArg t417Zone h
            dsimp only [t417LitVar] at hz
            cases hp : ((T.get i).lits j).pos <;> rw [hp] at hz
            . simp [t417Zone_X, t417Zone_Alpha] at hz
            . simp [t417Zone_Xp, t417Zone_Alpha] at hz
          have hl_ne_W : Not (t417LitVar (m := T.length) (s := s) ((T.get i).lits j) = t417W i j) := fun h => by
            have hz := congrArg t417Zone h
            dsimp only [t417LitVar] at hz
            cases hp : ((T.get i).lits j).pos <;> rw [hp] at hz
            . simp [t417Zone_X, t417Zone_W] at hz
            . simp [t417Zone_Xp, t417Zone_W] at hz
          have hA_ne_W : forall p : Fin (s - 1),
              Not (t417Alpha (n := n) (m := T.length) (s := s) i j p = t417W i j) := fun p h => by
            have hz := congrArg t417Zone h; rw [t417Zone_Alpha, t417Zone_W] at hz; cases hz
          dsimp only [t417ClauseChain]
          refine List.nodup_cons.mpr (And.intro (fun hm => ?_)
            (List.nodup_append.mpr (And.intro hnd_a
              (And.intro (List.nodup_cons.mpr (And.intro List.not_mem_nil List.nodup_nil)) ?_))))
          . rcases List.mem_append.mp hm with hma | hmw
            . match List.mem_map.mp hma with
              | Exists.intro p (And.intro _ heq) => exact hl_ne_A p heq.symm
            . simp only [List.mem_singleton] at hmw; exact hl_ne_W hmw
          . intro x hx y hy heq
            subst heq
            simp only [List.mem_singleton] at hy; subst hy
            match List.mem_map.mp hx with
            | Exists.intro p (And.intro _ heqp) => exact hA_ne_W p heqp
      . refine implChain_WF ?_ c hg3
        dsimp only [t417ZChain]
        refine List.nodup_cons.mpr (And.intro (fun hm => ?_)
          (nodup_map_of_inj (fun _ _ h => t417A_inj h) (List.nodup_finRange (s + 1))))
        match List.mem_map.mp hm with
        | Exists.intro p (And.intro _ heq) =>
          have hz := congrArg t417Zone heq; rw [t417Zone_A, t417Zone_Z] at hz; cases hz
  . match List.mem_flatMap.mp h2 with
    | Exists.intro k (And.intro _ hk) =>
      exact embedCNF_WF (t417PhiEmb_inj k) (gadgetPhi_WF s hs) c hk


private theorem implChain_eval_prefix_false {n : Nat} {X : BoolVec n} :
    forall (neg pos : List (Fin n)),
      (forall v : Fin n, Membership.mem neg v -> X v = false) ->
      (forall v : Fin n, Membership.mem pos v -> X v = true) ->
      (implChain (neg ++ pos)).eval X = true
  | [], pos, _, hpos => implChain_eval_const true hpos
  | [a], [], _, _ => rfl
  | [a], b :: ps, hneg, hpos => by
    dsimp only [List.singleton_append, implChain, CNF.eval]
    rw [List.all_cons, Bool.and_eq_true]
    have ha : X a = false := hneg a (List.mem_cons_self ..)
    exact And.intro ((implClause_eval_iff a b X).mpr (fun h => by rw [ha] at h; cases h))
      (implChain_eval_const true hpos)
  | a :: b :: ns, pos, hneg, hpos => by
    dsimp only [List.cons_append, implChain, CNF.eval]
    rw [List.all_cons, Bool.and_eq_true]
    have ha : X a = false := hneg a (List.mem_cons_self ..)
    refine And.intro ((implClause_eval_iff a b X).mpr (fun h => by rw [ha] at h; cases h)) ?_
    exact implChain_eval_prefix_false (b :: ns) pos
      (fun v hv => hneg v (List.mem_cons_of_mem _ hv)) hpos

private theorem implChain_eval_head_tail_true {n : Nat} (a : Fin n) (xs : List (Fin n))
    {X : BoolVec n} (htail : forall v : Fin n, Membership.mem xs v -> X v = true) :
    (implChain (a :: xs)).eval X = true := by
  cases xs with
  | nil => rfl
  | cons b bs =>
    dsimp only [implChain, CNF.eval]
    rw [List.all_cons, Bool.and_eq_true]
    exact And.intro ((implClause_eval_iff a b X).mpr (fun _ => htail b (List.mem_cons_self ..)))
      (implChain_eval_const true htail)

private theorem implChain_head_true_all {n : Nat} {X : BoolVec n} (a : Fin n) :
    forall xs : List (Fin n),
      (implChain (a :: xs)).eval X = true ->
      X a = true ->
      forall v : Fin n, Membership.mem xs v -> X v = true
  | [], _, _, v, hv => absurd hv List.not_mem_nil
  | b :: bs, hch, ha, v, hv => by
    dsimp only [implChain, CNF.eval] at hch
    rw [List.all_cons, Bool.and_eq_true, implClause_eval_iff] at hch
    have hb : X b = true := hch.1 ha
    cases List.mem_cons.mp hv with
    | inl heq => subst heq; exact hb
    | inr htail => exact implChain_head_true_all b bs hch.2 hb v htail

private theorem implChain_last_false_all {n : Nat} {X : BoolVec n} :
    forall (pre : List (Fin n)) (b : Fin n),
      (implChain (pre ++ [b])).eval X = true ->
      X b = false ->
      forall v : Fin n, Membership.mem pre v -> X v = false
  | [], _, _, _, v, hv => absurd hv List.not_mem_nil
  | [a], b, hch, hb, v, hv => by
    simp only [List.singleton_append, implChain, CNF.eval, List.all_cons, List.all_nil,
      Bool.and_true, implClause_eval_iff] at hch
    simp only [List.mem_singleton] at hv; subst hv
    cases ha : X v
    . rfl
    . have := hch ha; rw [hb] at this; cases this
  | a :: a2 :: ps, b, hch, hb, v, hv => by
    dsimp only [List.cons_append, implChain, CNF.eval] at hch
    rw [List.all_cons, Bool.and_eq_true, implClause_eval_iff] at hch
    have ha2 : X a2 = false := implChain_last_false_all (a2 :: ps) b hch.2 hb a2 (List.mem_cons_self ..)
    cases List.mem_cons.mp hv with
    | inl heq =>
      subst heq
      cases ha : X v
      . rfl
      . have := hch.1 ha; rw [ha2] at this; cases this
    | inr htail => exact implChain_last_false_all (a2 :: ps) b hch.2 hb v htail

private theorem t417_eval_iff {n : Nat} (s : Nat) (hs : 1 <= s) (T : DistinctKCNF n 3)
    (Y : BoolVec (thm417Vars n T.length s)) :
    (reduce3SatToHorn s hs T).eval Y = true <->
      (forall i : Fin T.length,
        (Y (t417Z i) = false \/ Y (t417W i 0) = false \/
          Y (t417W i 1) = false \/ Y (t417W i 2) = false) /\
        (forall j : Fin 3, (implChain (t417ClauseChain i j ((T.get i).lits j))).eval Y = true) /\
        (implChain (t417ZChain i)).eval Y = true) /\
      (forall k : Fin n, (gadgetPhi s hs).eval (fun v => Y (t417PhiEmb k v)) = true) := by
  dsimp only [reduce3SatToHorn, CNF.eval]
  rw [List.all_append, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  constructor
  . intro h
    constructor
    . intro i
      let g1c : HClause (thm417Vars n T.length s) :=
        { pos := [], neg := [t417Z i, t417W i 0, t417W i 1, t417W i 2] }
      have hmem1 : Membership.mem ((List.finRange T.length).flatMap fun i =>
          [{ pos := [], neg := [t417Z i, t417W i 0, t417W i 1, t417W i 2] }] ++
          ((List.finRange 3).flatMap fun j => implChain (t417ClauseChain i j ((T.get i).lits j))) ++
          implChain (t417ZChain i)) g1c := by
        refine List.mem_flatMap.mpr (Exists.intro i (And.intro (List.mem_finRange i) ?_))
        simp [g1c]
      have hg1 := h.1 g1c hmem1
      have hg1' : Y (t417Z i) = false \/ Y (t417W i 0) = false \/
          Y (t417W i 1) = false \/ Y (t417W i 2) = false := by
        cases HClause.eval_eq_true_iff.mp hg1 with
        | inl hp => exact absurd hp.choose_spec.1 List.not_mem_nil
        | inr hn =>
          match hn with
          | Exists.intro v (And.intro hvm hvF) =>
            dsimp only [g1c] at hvm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hvm
            rcases hvm with heq | heq | heq | heq
            . left; rw [<- heq]; exact hvF
            . right; left; rw [<- heq]; exact hvF
            . right; right; left; rw [<- heq]; exact hvF
            . right; right; right; rw [<- heq]; exact hvF
      refine And.intro hg1' (And.intro (fun j => ?_) ?_)
      . rw [List.all_eq_true]; intro c hc
        exact h.1 c (List.mem_flatMap.mpr (Exists.intro i (And.intro (List.mem_finRange i)
          (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
            (Exists.intro j (And.intro (List.mem_finRange j) hc))))))))
      . rw [List.all_eq_true]; intro c hc
        exact h.1 c (List.mem_flatMap.mpr (Exists.intro i (And.intro (List.mem_finRange i)
          (List.mem_append_right _ hc))))
    . intro k
      have hev_emb : (embedCNF (t417PhiEmb k) (gadgetPhi s hs)).eval Y = true := by
        dsimp only [embedCNF, CNF.eval]; rw [List.all_eq_true]; intro d hd
        exact h.2 d (List.mem_flatMap.mpr (Exists.intro k (And.intro (List.mem_finRange k) hd)))
      rw [embedCNF_eval (t417PhiEmb k) (gadgetPhi s hs) Y] at hev_emb
      exact hev_emb
  . intro h
    refine And.intro (fun c hc => ?_) (fun d hd => ?_)
    . match List.mem_flatMap.mp hc with
      | Exists.intro i (And.intro _ hi) =>
        simp only [List.mem_append] at hi
        rcases hi with (hg1 | hg2) | hg3
        . simp only [List.mem_singleton] at hg1; subst hg1
          apply HClause.eval_eq_true_iff.mpr; right
          rcases (h.1 i).1 with hz | hw0 | hw1 | hw2
          . exact Exists.intro (t417Z i) (And.intro List.mem_cons_self hz)
          . exact Exists.intro (t417W i 0) (And.intro (List.mem_cons_of_mem _ List.mem_cons_self) hw0)
          . exact Exists.intro (t417W i 1)
              (And.intro (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hw1)
          . exact Exists.intro (t417W i 2) (And.intro (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hw2)
        . match List.mem_flatMap.mp hg2 with
          | Exists.intro j (And.intro _ hj) =>
            exact List.all_eq_true.mp ((h.1 i).2.1 j) c hj
        . exact List.all_eq_true.mp (h.1 i).2.2 c hg3
    . match List.mem_flatMap.mp hd with
      | Exists.intro k (And.intro _ hk) =>
        have hev : (embedCNF (t417PhiEmb k) (gadgetPhi s hs)).eval Y = true := by
          rw [embedCNF_eval]; exact h.2 k
        exact List.all_eq_true.mp hev d hk

private theorem t417_backward_core {n : Nat} (s : Nat) (hs : 1 <= s) (T : DistinctKCNF n 3)
    {X2 : BoolVec (thm417Vars n T.length s)}
    (hdelta : IsDeltaRSModel 1 s (modOf (reduce3SatToHorn s hs T)) X2) :
    (forall k : Fin n, X2 (t417X k) = !(X2 (t417Xp k))) /\
    (forall (k : Fin n) (p : Fin s), X2 (t417BetaL k p) = false) /\
    (forall (k : Fin n) (p : Fin s), X2 (t417BetaU k p) = true) /\
    (forall (i : Fin T.length) (j : Fin 3), X2 (t417W i j) = true) /\
    (forall i : Fin T.length, X2 (t417Z i) = false) /\
    T.eval (fun k => X2 (t417X k)) = true := by
  have hPhi : forall k : Fin n,
      X2 (t417X k) = !(X2 (t417Xp k)) /\
      (forall p : Fin s, X2 (t417BetaL k p) = false) /\
      (forall p : Fin s, X2 (t417BetaU k p) = true) := by
    intro k
    have hnec := gadgetPhi_necessary_in_super hs (reduce3SatToHorn s hs T) (t417PhiEmb k)
      (t417PhiEmb_inj k) (fun c hc => by
        dsimp only [reduce3SatToHorn]
        exact List.mem_append_right _ (List.mem_flatMap.mpr (Exists.intro k
          (And.intro (List.mem_finRange k) (List.mem_map.mpr (Exists.intro c (And.intro hc rfl)))))))
      hdelta
    refine And.intro hnec.1 (And.intro (fun p => ?_) (fun p => ?_))
    . have h := hnec.2.1 p; rw [t417PhiEmb_gBetaL] at h; exact h
    . have h := hnec.2.2 p; rw [t417PhiEmb_gBetaU] at h; exact h
  have hev := (t417_eval_iff s hs T X2).mp hdelta.1
  have hW : forall (i : Fin T.length) (j : Fin 3), X2 (t417W i j) = true := by
    intro i j
    cases hw : X2 (t417W i j)
    . exfalso
      let l := (T.get i).lits j
      let k := l.var
      have hch := (hev.1 i).2.1 j
      have hlF : X2 (t417LitVar l) = false := by
        dsimp only [t417ClauseChain] at hch
        exact implChain_last_false_all _ (t417W i j) hch hw (t417LitVar l) List.mem_cons_self
      let b : Fin (thm417Vars n T.length s) := t417BetaL k (Fin.mk 0 hs)
      match hdelta.2 (singleMask b) (by rw [countFin_singleMask]; exact Nat.le_refl 1) with
      | Exists.intro R (And.intro hRle (And.intro hdisj hMR)) =>
        let Z := flipMask (flipMask X2 (singleMask b)) R
        have hZv := (t417_eval_iff s hs T Z).mp hMR
        have hZb : Z b = true := by
          have hk := (disjointMask_iff_kept_flipped X2 (singleMask b) R).mp hdisj b (by simp [singleMask])
          dsimp only [Z]; rw [hk, (hPhi k).2.1 (Fin.mk 0 hs)]; rfl
        have hZb' : Z (t417PhiEmb k (gBetaL (Fin.mk 0 hs))) = true := by
          rw [t417PhiEmb_gBetaL]; exact hZb
        have hZphi := hZv.2 k
        have hZlow := gadgetPhi_lower_all_true_of_zero hZphi hZb'
        have hZlit : Z (t417LitVar l) = true := by
          dsimp only [t417LitVar]
          cases l.pos
          . exact hZlow.2.1
          . exact hZlow.2.2
        have hZw : Z (t417W i j) = true := by
          have hZch := (hZv.1 i).2.1 j
          dsimp only [t417ClauseChain] at hZch
          exact implChain_head_true_all (t417LitVar l) _ hZch hZlit (t417W i j)
            (List.mem_append_right _ List.mem_cons_self)
        have hR_flip : forall z : Fin (thm417Vars n T.length s), Not (z = b) -> Z z = !(X2 z) -> R z = true :=
          fun z hne hdiff => by
            dsimp only [Z, flipMask, singleMask] at hdiff
            rw [decide_eq_false hne, Bool.xor_false] at hdiff
            cases hRz : R z
            . rw [hRz] at hdiff; cases X2 z <;> simp at hdiff
            . rfl
        let Lf : List (Fin (thm417Vars n T.length s)) :=
          t417LitVar l :: t417W i j ::
            ((List.finRange (s - 1)).map (fun p => t417BetaL k (Fin.mk (p.val + 1) (by omega))))
        have hLf_nd : Lf.Nodup := by
          have hne_l_W : Not (t417LitVar (m := T.length) (s := s) l = t417W i j) := fun h => by
            have hz := congrArg t417Zone h; dsimp only [t417LitVar] at hz
            cases hl : l.pos <;> rw [hl] at hz
            . simp [t417Zone_X, t417Zone_W] at hz
            . simp [t417Zone_Xp, t417Zone_W] at hz
          have hne_l_B : forall p : Fin (s - 1),
              Not (t417LitVar (m := T.length) (s := s) l = t417BetaL k (Fin.mk (p.val + 1) (by omega))) := fun p h => by
            have hz := congrArg t417Zone h; dsimp only [t417LitVar] at hz
            cases hl : l.pos <;> rw [hl] at hz
            . simp [t417Zone_X, t417Zone_BetaL] at hz
            . simp [t417Zone_Xp, t417Zone_BetaL] at hz
          have hne_W_B : forall p : Fin (s - 1),
              Not (t417W (n := n) (s := s) i j = t417BetaL k (Fin.mk (p.val + 1) (by omega))) := fun p h => by
            have hz := congrArg t417Zone h; rw [t417Zone_W, t417Zone_BetaL] at hz; cases hz
          refine List.nodup_cons.mpr (And.intro (fun hm => ?_) (List.nodup_cons.mpr (And.intro (fun hm => ?_) ?_)))
          . cases List.mem_cons.mp hm with
            | inl h => exact hne_l_W h
            | inr hm2 =>
              match List.mem_map.mp hm2 with
              | Exists.intro p (And.intro _ heq) => exact hne_l_B p heq.symm
          . match List.mem_map.mp hm with
            | Exists.intro p (And.intro _ heq) => exact hne_W_B p heq.symm
          . exact nodup_map_of_inj
              (f := fun p : Fin (s - 1) => t417BetaL k (Fin.mk (p.val + 1) (by omega)))
              (fun a b hab => Fin.ext (by
                have hv := congrArg Fin.val (t417BetaL_inj hab).2; dsimp only at hv; omega))
              (List.nodup_finRange (s - 1))
        have hLf_len : Lf.length = s + 1 := by
          dsimp only [Lf]; simp [List.length_map, List.length_finRange]; omega
        have hLf_sub : forall z : Fin (thm417Vars n T.length s), Membership.mem Lf z -> R z = true := by
          intro z hz
          cases List.mem_cons.mp hz with
          | inl heq =>
            subst heq
            have hne : Not (t417LitVar (m := T.length) (s := s) l = b) := fun h => by
              have hz' := congrArg t417Zone h; dsimp only [t417LitVar, b] at hz'
              cases hl : l.pos <;> rw [hl] at hz'
              . simp [t417Zone_X, t417Zone_BetaL] at hz'
              . simp [t417Zone_Xp, t417Zone_BetaL] at hz'
            exact hR_flip _ hne (by rw [hZlit, hlF]; rfl)
          | inr hz2 =>
            cases List.mem_cons.mp hz2 with
            | inl heq =>
              subst heq
              have hne : Not (t417W (n := n) (s := s) i j = b) := fun h => by
                have hz' := congrArg t417Zone h; dsimp only [b] at hz'
                rw [t417Zone_W, t417Zone_BetaL] at hz'; cases hz'
              exact hR_flip _ hne (by rw [hZw, hw]; rfl)
            | inr hm =>
              match List.mem_map.mp hm with
              | Exists.intro p (And.intro _ heq) =>
                subst heq
                have hne : Not (t417BetaL k (Fin.mk (p.val + 1) (by omega)) = b) := fun h => by
                  have hv := congrArg Fin.val (t417BetaL_inj h).2; dsimp only at hv; omega
                have hZbp := hZlow.1 (Fin.mk (p.val + 1) (by omega))
                rw [t417PhiEmb_gBetaL] at hZbp
                exact hR_flip _ hne (by
                  have hZbp' : Z (t417BetaL k (Fin.mk (p.val + 1) (by omega))) = true := hZbp
                  dsimp only [Z] at hZbp'
                  dsimp only [Z]
                  rw [hZbp', (hPhi k).2.1 _]; rfl)
        have hcard := nodup_length_le_of_subset hLf_nd (fun z hz =>
          List.mem_filter.mpr (And.intro (List.mem_finRange z) (hLf_sub z hz)))
        dsimp only [countFin] at hRle
        rw [List.countP_eq_length_filter] at hRle
        omega
    . rfl
  have hZ : forall i : Fin T.length, X2 (t417Z i) = false := by
    intro i
    rcases (hev.1 i).1 with hz | hw0 | hw1 | hw2
    . exact hz
    . rw [hW i 0] at hw0; cases hw0
    . rw [hW i 1] at hw1; cases hw1
    . rw [hW i 2] at hw2; cases hw2
  have hT : T.eval (fun k => X2 (t417X k)) = true := by
    dsimp only [DistinctKCNF.eval]
    rw [List.all_eq_true]
    intro c hc
    match List.mem_iff_get.mp hc with
    | Exists.intro i heqc =>
      subst heqc
      by_cases hsat : (T.get i).eval (fun k => X2 (t417X k)) = true
      . exact hsat
      . exfalso
        have hfalse : forall j : Fin 3, X2 (t417LitVar ((T.get i).lits j)) = true := by
          intro j
          have hjt : ((T.get i).lits j).eval (fun k => X2 (t417X k)) = false := by
            cases hj : ((T.get i).lits j).eval (fun k => X2 (t417X k))
            . rfl
            . exact absurd (List.any_eq_true.mpr (Exists.intro j (And.intro (List.mem_finRange j) hj))) hsat
          dsimp only [t417LitVar]
          cases hl : ((T.get i).lits j) with
          | mk vx px =>
            rw [hl] at hjt; dsimp only [Lit2.eval] at hjt
            cases px
            . simp at hjt; simp; exact hjt
            . simp at hjt; simp
              have hxp := (hPhi vx).1
              rw [hjt] at hxp
              cases hxv : X2 (t417Xp vx) <;> simp [hxv] at hxp; rfl
        let b : Fin (thm417Vars n T.length s) := t417Z i
        match hdelta.2 (singleMask b) (by rw [countFin_singleMask]; exact Nat.le_refl 1) with
        | Exists.intro R (And.intro hRle (And.intro hdisj hMR)) =>
          let Z := flipMask (flipMask X2 (singleMask b)) R
          have hZv := (t417_eval_iff s hs T Z).mp hMR
          have hZb : Z (t417Z i) = true := by
            have hk := (disjointMask_iff_kept_flipped X2 (singleMask b) R).mp hdisj b (by simp [singleMask])
            dsimp only [Z]; rw [hk, hZ i]; rfl
          have hZw_ex : Exists fun j : Fin 3 => Z (t417W i j) = false := by
            rcases (hZv.1 i).1 with hz | hw0 | hw1 | hw2
            . rw [hZb] at hz; cases hz
            . exact Exists.intro 0 hw0
            . exact Exists.intro 1 hw1
            . exact Exists.intro 2 hw2
          cases hZw_ex with
          | intro j hZw =>
            have hX2_all : forall p : Fin (s - 1), X2 (t417Alpha i j p) = true := fun p =>
              implChain_head_true_all (t417LitVar ((T.get i).lits j)) _ ((hev.1 i).2.1 j)
                (hfalse j) (t417Alpha i j p) (List.mem_append_left _ (List.mem_map.mpr
                  (Exists.intro p (And.intro (List.mem_finRange p) rfl))))
            have hZ_allF : Z (t417LitVar ((T.get i).lits j)) = false /\
                forall p : Fin (s - 1), Z (t417Alpha i j p) = false := by
              have hZch := (hZv.1 i).2.1 j
              dsimp only [t417ClauseChain] at hZch
              constructor
              . exact implChain_last_false_all _ (t417W i j) hZch hZw _ List.mem_cons_self
              . intro p
                exact implChain_last_false_all _ (t417W i j) hZch hZw _
                  (List.mem_cons_of_mem _ (List.mem_map.mpr (Exists.intro p (And.intro (List.mem_finRange p) rfl))))
            have hR_flip : forall z : Fin (thm417Vars n T.length s), Not (z = b) -> Z z = !(X2 z) -> R z = true :=
              fun z hne hdiff => by
                dsimp only [Z, flipMask, singleMask] at hdiff
                rw [decide_eq_false hne, Bool.xor_false] at hdiff
                cases hRz : R z
                . rw [hRz] at hdiff; cases X2 z <;> simp at hdiff
                . rfl
            let Lf : List (Fin (thm417Vars n T.length s)) :=
              t417LitVar ((T.get i).lits j) :: t417W i j ::
                ((List.finRange (s - 1)).map (t417Alpha i j))
            have hLf_nd : Lf.Nodup := by
              have hne_l_W : Not (t417LitVar (m := T.length) (s := s) ((T.get i).lits j) = t417W i j) :=
                fun h => by
                  have hz := congrArg t417Zone h; dsimp only [t417LitVar] at hz
                  cases hl : ((T.get i).lits j).pos <;> rw [hl] at hz
                  . simp [t417Zone_X, t417Zone_W] at hz
                  . simp [t417Zone_Xp, t417Zone_W] at hz
              have hne_l_A : forall p : Fin (s - 1),
                  Not (t417LitVar (m := T.length) (s := s) ((T.get i).lits j) = t417Alpha i j p) := fun p h => by
                have hz := congrArg t417Zone h; dsimp only [t417LitVar] at hz
                cases hl : ((T.get i).lits j).pos <;> rw [hl] at hz
                . simp [t417Zone_X, t417Zone_Alpha] at hz
                . simp [t417Zone_Xp, t417Zone_Alpha] at hz
              have hne_W_A : forall p : Fin (s - 1),
                  Not (t417W (n := n) (s := s) i j = t417Alpha i j p) := fun p h => by
                have hz := congrArg t417Zone h; rw [t417Zone_W, t417Zone_Alpha] at hz; cases hz
              refine List.nodup_cons.mpr (And.intro (fun hm => ?_) (List.nodup_cons.mpr (And.intro (fun hm => ?_) ?_)))
              . cases List.mem_cons.mp hm with
                | inl h => exact hne_l_W h
                | inr hm2 =>
                  match List.mem_map.mp hm2 with
                  | Exists.intro p (And.intro _ heq) => exact hne_l_A p heq.symm
              . match List.mem_map.mp hm with
                | Exists.intro p (And.intro _ heq) => exact hne_W_A p heq.symm
              . exact nodup_map_of_inj (fun _ _ h => (t417Alpha_inj h).2.2) (List.nodup_finRange (s - 1))
            have hLf_len : Lf.length = s + 1 := by
              dsimp only [Lf]; simp [List.length_map, List.length_finRange]; omega
            have hLf_sub : forall z : Fin (thm417Vars n T.length s), Membership.mem Lf z -> R z = true := by
              intro z hz
              cases List.mem_cons.mp hz with
              | inl heq =>
                subst heq
                have hne : Not (t417LitVar (m := T.length) (s := s) ((T.get i).lits j) = b) := fun h => by
                  have hz' := congrArg t417Zone h; dsimp only [t417LitVar, b] at hz'
                  cases hl : ((T.get i).lits j).pos <;> rw [hl] at hz'
                  . simp [t417Zone_X, t417Zone_Z] at hz'
                  . simp [t417Zone_Xp, t417Zone_Z] at hz'
                exact hR_flip _ hne (by rw [hZ_allF.1, hfalse j]; rfl)
              | inr hz2 =>
                cases List.mem_cons.mp hz2 with
                | inl heq =>
                  subst heq
                  have hne : Not (t417W (n := n) (s := s) i j = b) := fun h => by
                    have hz' := congrArg t417Zone h; dsimp only [b] at hz'
                    rw [t417Zone_W, t417Zone_Z] at hz'; cases hz'
                  exact hR_flip _ hne (by rw [hZw, hW i j]; rfl)
                | inr hm =>
                  match List.mem_map.mp hm with
                  | Exists.intro p (And.intro _ heq) =>
                    subst heq
                    have hne : Not (t417Alpha i j p = b) := fun h => by
                      have hz' := congrArg t417Zone h; dsimp only [b] at hz'
                      rw [t417Zone_Alpha, t417Zone_Z] at hz'; cases hz'
                    exact hR_flip _ hne (by rw [hZ_allF.2 p, hX2_all p]; rfl)
            have hcard := nodup_length_le_of_subset hLf_nd (fun z hz =>
              List.mem_filter.mpr (And.intro (List.mem_finRange z) (hLf_sub z hz)))
            dsimp only [countFin] at hRle
            rw [List.countP_eq_length_filter] at hRle
            omega
  exact And.intro (fun k => (hPhi k).1) (And.intro (fun k => (hPhi k).2.1)
    (And.intro (fun k => (hPhi k).2.2) (And.intro hW (And.intro hZ hT))))

/-- **Repaired `L1138` Sign Property (`[Roy06-P2-3]`):** in every `delta(1, s)`-model `X''` of
`reduce3SatToHorn s hs T`, every clause variable `z_i` must satisfy `X'' (t417Z i) = false`
(repairing the sign typo `X''(z_i) = 1` in the original text). -/
theorem theorem4_17_z_must_be_zero {n : Nat} (s : Nat) (hs : 1 <= s) (T : DistinctKCNF n 3)
    {X2 : BoolVec (thm417Vars n T.length s)}
    (hdelta : IsDeltaRSModel 1 s (modOf (reduce3SatToHorn s hs T)) X2) (i : Fin T.length) :
    X2 (t417Z i) = false :=
  (t417_backward_core s hs T hdelta).2.2.2.2.1 i

private theorem implChain_cons_false {n : Nat} (z : Fin n) (vs : List (Fin n)) {Z : BoolVec n}
    (hz : Z z = false) (hvs : (implChain vs).eval Z = true) :
    (implChain (z :: vs)).eval Z = true := by
  cases vs with
  | nil => rfl
  | cons a rest =>
    dsimp only [implChain, CNF.eval]
    rw [List.all_cons, Bool.and_eq_true, implClause_eval_iff]
    exact And.intro (fun h => by rw [hz] at h; cases h) hvs

private theorem implChain_append_last_true {n : Nat} (w : Fin n) {Z : BoolVec n}
    (hw : Z w = true) :
    forall xs : List (Fin n),
      (implChain xs).eval Z = true -> (implChain (xs ++ [w])).eval Z = true
  | [], _ => rfl
  | [a], _ => by
    simp only [List.singleton_append, implChain, CNF.eval, List.all_cons, List.all_nil,
      Bool.and_true, implClause_eval_iff]
    intro _; exact hw
  | a :: b :: rest, hch => by
    dsimp only [List.cons_append, implChain, CNF.eval] at hch
    dsimp only [List.cons_append, implChain, CNF.eval]
    rw [List.all_cons, Bool.and_eq_true] at hch
    rw [List.all_cons, Bool.and_eq_true]
    exact And.intro hch.1 (implChain_append_last_true w hw (b :: rest) hch.2)

private theorem finRange_filter_lt_length (m cut : Nat) :
    ((List.finRange m).filter (fun q => decide (q.val < cut))).length <= cut := by
  let xs := ((List.finRange m).filter (fun q => decide (q.val < cut))).map Fin.val
  have hnd : xs.Nodup :=
    nodup_map_of_inj (fun _ _ h => Fin.ext h) ((List.nodup_finRange m).filter _)
  have hcard := nodup_length_le_of_subset hnd (fun v hv => by
    match List.mem_map.mp hv with
    | Exists.intro q (And.intro hqm hqv) =>
      subst hqv
      exact List.mem_range.mpr (of_decide_eq_true (List.mem_filter.mp hqm).2))
  dsimp only [xs] at hcard
  rw [List.length_map, List.length_range] at hcard
  exact hcard

private theorem t417PhiEmb_zone_mem {n m s : Nat} (k : Fin n) (v : Fin (2 + 2 * s)) :
    t417Zone (t417PhiEmb (m := m) (s := s) k v) = 0 \/
      t417Zone (t417PhiEmb (m := m) (s := s) k v) = 1 \/
      t417Zone (t417PhiEmb (m := m) (s := s) k v) = 3 \/
      t417Zone (t417PhiEmb (m := m) (s := s) k v) = 4 := by
  rcases gadget_fin_cases v with h | h | h | h
  . rw [h, t417PhiEmb_gX, t417Zone_X]; exact Or.inl rfl
  . rw [h, t417PhiEmb_gY, t417Zone_Xp]; exact Or.inr (Or.inl rfl)
  . cases h with | intro p hp =>
    rw [hp, t417PhiEmb_gBetaL, t417Zone_BetaL]; exact Or.inr (Or.inr (Or.inl rfl))
  . cases h with | intro p hp =>
    rw [hp, t417PhiEmb_gBetaU, t417Zone_BetaU]; exact Or.inr (Or.inr (Or.inr rfl))

private theorem t417PhiEmb_ne_of_var_ne {n m s : Nat} {k k' : Fin n} (hne : Not (k' = k))
    (v u : Fin (2 + 2 * s)) :
    Not (t417PhiEmb (m := m) (s := s) k' v = t417PhiEmb k u) := by
  intro heq
  rcases gadget_fin_cases v with hv | hv | hv | hv <;>
    rcases gadget_fin_cases u with hu | hu | hu | hu
  . rw [hv, hu, t417PhiEmb_gX, t417PhiEmb_gX] at heq; exact hne (t417X_inj heq)
  . have hz := congrArg t417Zone heq
    rw [hv, hu, t417PhiEmb_gX, t417PhiEmb_gY, t417Zone_X, t417Zone_Xp] at hz; cases hz
  . cases hu with | intro p2 hp2 =>
    have hz := congrArg t417Zone heq
    rw [hv, hp2, t417PhiEmb_gX, t417PhiEmb_gBetaL, t417Zone_X, t417Zone_BetaL] at hz; cases hz
  . cases hu with | intro p2 hp2 =>
    have hz := congrArg t417Zone heq
    rw [hv, hp2, t417PhiEmb_gX, t417PhiEmb_gBetaU, t417Zone_X, t417Zone_BetaU] at hz; cases hz
  . have hz := congrArg t417Zone heq
    rw [hv, hu, t417PhiEmb_gY, t417PhiEmb_gX, t417Zone_Xp, t417Zone_X] at hz; cases hz
  . rw [hv, hu, t417PhiEmb_gY, t417PhiEmb_gY] at heq; exact hne (t417Xp_inj heq)
  . cases hu with | intro p2 hp2 =>
    have hz := congrArg t417Zone heq
    rw [hv, hp2, t417PhiEmb_gY, t417PhiEmb_gBetaL, t417Zone_Xp, t417Zone_BetaL] at hz; cases hz
  . cases hu with | intro p2 hp2 =>
    have hz := congrArg t417Zone heq
    rw [hv, hp2, t417PhiEmb_gY, t417PhiEmb_gBetaU, t417Zone_Xp, t417Zone_BetaU] at hz; cases hz
  . cases hv with | intro p1 hp1 =>
    have hz := congrArg t417Zone heq
    rw [hp1, hu, t417PhiEmb_gBetaL, t417PhiEmb_gX, t417Zone_BetaL, t417Zone_X] at hz; cases hz
  . cases hv with | intro p1 hp1 =>
    have hz := congrArg t417Zone heq
    rw [hp1, hu, t417PhiEmb_gBetaL, t417PhiEmb_gY, t417Zone_BetaL, t417Zone_Xp] at hz; cases hz
  . cases hv with | intro p1 hp1 => cases hu with | intro p2 hp2 =>
    rw [hp1, hp2, t417PhiEmb_gBetaL, t417PhiEmb_gBetaL] at heq
    exact hne (t417BetaL_inj heq).1
  . cases hv with | intro p1 hp1 => cases hu with | intro p2 hp2 =>
    have hz := congrArg t417Zone heq
    rw [hp1, hp2, t417PhiEmb_gBetaL, t417PhiEmb_gBetaU, t417Zone_BetaL, t417Zone_BetaU] at hz; cases hz
  . cases hv with | intro p1 hp1 =>
    have hz := congrArg t417Zone heq
    rw [hp1, hu, t417PhiEmb_gBetaU, t417PhiEmb_gX, t417Zone_BetaU, t417Zone_X] at hz; cases hz
  . cases hv with | intro p1 hp1 =>
    have hz := congrArg t417Zone heq
    rw [hp1, hu, t417PhiEmb_gBetaU, t417PhiEmb_gY, t417Zone_BetaU, t417Zone_Xp] at hz; cases hz
  . cases hv with | intro p1 hp1 => cases hu with | intro p2 hp2 =>
    have hz := congrArg t417Zone heq
    rw [hp1, hp2, t417PhiEmb_gBetaU, t417PhiEmb_gBetaL, t417Zone_BetaU, t417Zone_BetaL] at hz; cases hz
  . cases hv with | intro p1 hp1 => cases hu with | intro p2 hp2 =>
    rw [hp1, hp2, t417PhiEmb_gBetaU, t417PhiEmb_gBetaU] at heq
    exact hne (t417BetaU_inj heq).1

private theorem t417_forward_core {n : Nat} (s : Nat) (hs : 1 <= s) (T : DistinctKCNF n 3)
    (hsat : IsSatDistinctK T) :
    Exists fun X2 : BoolVec (thm417Vars n T.length s) =>
      IsDeltaRSModel 1 s (modOf (reduce3SatToHorn s hs T)) X2 := by
  cases hsat with
  | intro X hX =>
    let N := thm417Vars n T.length s
    let X2 : BoolVec N := fun b =>
      if hb : b.val < n then X (Fin.mk b.val hb)
      else if hb2 : b.val < 2 * n then !(X (Fin.mk (b.val - n) (by omega)))
      else if b.val < 2 * n + (s + 1) then true
      else if b.val < 2 * n + (s + 1) + n * (2 * s) then
        decide (s <= (b.val - (2 * n + (s + 1))) % (2 * s))
      else
        !decide ((b.val - (2 * n + (s + 1) + n * (2 * s))) % (4 + 3 * (s - 1)) = 0)
    have hX2_X : forall k : Fin n, X2 (t417X k) = X k := fun k => by
      dsimp only [X2, t417X]; simp [k.isLt]
    have hX2_Xp : forall k : Fin n, X2 (t417Xp k) = !(X k) := fun k => by
      dsimp only [X2, t417Xp]
      have h1 : Not (n + k.val < n) := by omega
      have h2 : n + k.val < 2 * n := by have := k.isLt; omega
      simp [h1, h2]
    have hX2_A : forall p : Fin (s + 1), X2 (t417A p) = true := fun p => by
      dsimp only [X2, t417A]
      have h1 : Not (2 * n + p.val < n) := by omega
      have h2 : Not (2 * n + p.val < 2 * n) := by omega
      have h3 : 2 * n + p.val < 2 * n + (s + 1) := by have := p.isLt; omega
      simp [h1, h2, h3]
    have hX2_BetaL : forall (k : Fin n) (p : Fin s), X2 (t417BetaL k p) = false := fun k p => by
      dsimp only [X2, t417BetaL]
      have hp := p.isLt
      have hk : (k.val + 1) * (2 * s) <= n * (2 * s) := Nat.mul_le_mul_right _ k.isLt
      rw [Nat.add_mul, Nat.one_mul] at hk
      have h1 : Not (2 * n + (s + 1) + k.val * (2 * s) + p.val < n) := by omega
      have h2 : Not (2 * n + (s + 1) + k.val * (2 * s) + p.val < 2 * n) := by omega
      have h3 : Not (2 * n + (s + 1) + k.val * (2 * s) + p.val < 2 * n + (s + 1)) := by omega
      have h4 : 2 * n + (s + 1) + k.val * (2 * s) + p.val < 2 * n + (s + 1) + n * (2 * s) := by omega
      have hsub : 2 * n + (s + 1) + k.val * (2 * s) + p.val - (2 * n + (s + 1)) =
          p.val + (2 * s) * k.val := by rw [Nat.mul_comm (2 * s) k.val]; omega
      have hmod : (2 * n + (s + 1) + k.val * (2 * s) + p.val - (2 * n + (s + 1))) % (2 * s) = p.val := by
        rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      simp [h1, h2, h3, h4, hmod]
    have hX2_BetaU : forall (k : Fin n) (p : Fin s), X2 (t417BetaU k p) = true := fun k p => by
      dsimp only [X2, t417BetaU]
      have hp := p.isLt
      have hk : (k.val + 1) * (2 * s) <= n * (2 * s) := Nat.mul_le_mul_right _ k.isLt
      rw [Nat.add_mul, Nat.one_mul] at hk
      have h1 : Not (2 * n + (s + 1) + k.val * (2 * s) + s + p.val < n) := by omega
      have h2 : Not (2 * n + (s + 1) + k.val * (2 * s) + s + p.val < 2 * n) := by omega
      have h3 : Not (2 * n + (s + 1) + k.val * (2 * s) + s + p.val < 2 * n + (s + 1)) := by omega
      have h4 : 2 * n + (s + 1) + k.val * (2 * s) + s + p.val < 2 * n + (s + 1) + n * (2 * s) := by omega
      have hsub : 2 * n + (s + 1) + k.val * (2 * s) + s + p.val - (2 * n + (s + 1)) =
          (s + p.val) + (2 * s) * k.val := by rw [Nat.mul_comm (2 * s) k.val]; omega
      have hmod : (2 * n + (s + 1) + k.val * (2 * s) + s + p.val - (2 * n + (s + 1))) % (2 * s) =
          s + p.val := by rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      simp [h1, h2, h3, h4, hmod]
    have hX2_Z : forall i : Fin T.length, X2 (t417Z i) = false := fun i => by
      dsimp only [X2, t417Z]
      have h1 : Not (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) < n) := by omega
      have h2 : Not (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) < 2 * n) := by omega
      have h3 : Not (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) < 2 * n + (s + 1)) := by omega
      have h4 : Not (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) <
          2 * n + (s + 1) + n * (2 * s)) := by omega
      simp [h1, h2, h3, h4]
    have hX2_W : forall (i : Fin T.length) (j : Fin 3), X2 (t417W i j) = true := fun i j => by
      dsimp only [X2, t417W]
      have hj := j.isLt
      have h1 : Not (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) + 1 + j.val < n) := by omega
      have h2 : Not (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) + 1 + j.val < 2 * n) := by omega
      have h3 : Not (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) + 1 + j.val <
          2 * n + (s + 1)) := by omega
      have h4 : Not (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) + 1 + j.val <
          2 * n + (s + 1) + n * (2 * s)) := by omega
      have hsub : 2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) + 1 + j.val -
          (2 * n + (s + 1) + n * (2 * s)) = (1 + j.val) + (4 + 3 * (s - 1)) * i.val := by
        rw [Nat.mul_comm (4 + 3 * (s - 1)) i.val]; omega
      have hmod : (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) + 1 + j.val -
          (2 * n + (s + 1) + n * (2 * s))) % (4 + 3 * (s - 1)) = 1 + j.val := by
        rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      simp [h1, h2, h3, h4, hmod]
    have hX2_Alpha : forall (i : Fin T.length) (j : Fin 3) (p : Fin (s - 1)),
        X2 (t417Alpha i j p) = true := fun i j p => by
      dsimp only [X2, t417Alpha]
      have hj := j.isLt; have hp := p.isLt
      have hj3 : (j.val + 1) * (s - 1) <= 3 * (s - 1) := Nat.mul_le_mul_right _ hj
      rw [Nat.add_mul, Nat.one_mul] at hj3
      have h1 : Not (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) +
          4 + j.val * (s - 1) + p.val < n) := by omega
      have h2 : Not (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) +
          4 + j.val * (s - 1) + p.val < 2 * n) := by omega
      have h3 : Not (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) +
          4 + j.val * (s - 1) + p.val < 2 * n + (s + 1)) := by omega
      have h4 : Not (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) +
          4 + j.val * (s - 1) + p.val < 2 * n + (s + 1) + n * (2 * s)) := by omega
      have hsub : 2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) +
          4 + j.val * (s - 1) + p.val - (2 * n + (s + 1) + n * (2 * s)) =
          (4 + j.val * (s - 1) + p.val) + (4 + 3 * (s - 1)) * i.val := by
        rw [Nat.mul_comm (4 + 3 * (s - 1)) i.val]; omega
      have hmod : (2 * n + (s + 1) + n * (2 * s) + i.val * (4 + 3 * (s - 1)) +
          4 + j.val * (s - 1) + p.val - (2 * n + (s + 1) + n * (2 * s))) % (4 + 3 * (s - 1)) =
          4 + j.val * (s - 1) + p.val := by
        rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      simp [h1, h2, h3, h4, hmod]
    have hX2_phi : forall k : Fin n,
        (gadgetPhi s hs).eval (fun v => X2 (t417PhiEmb k v)) = true := fun k => by
      refine (gadgetPhi_eval_iff hs _).mpr (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
      . exact implChain_eval_const false (fun v hv => by
          match List.mem_map.mp hv with
          | Exists.intro p (And.intro _ heq) =>
            subst heq; rw [t417PhiEmb_gBetaL, hX2_BetaL])
      . intro hlast; rw [t417PhiEmb_gBetaL, hX2_BetaL] at hlast; cases hlast
      . intro _; rw [t417PhiEmb_gBetaU, hX2_BetaU]
      . exact implChain_eval_const true (fun v hv => by
          match List.mem_map.mp hv with
          | Exists.intro p (And.intro _ heq) =>
            subst heq; rw [t417PhiEmb_gBetaU, hX2_BetaU])
    have hX2_mod : (reduce3SatToHorn s hs T).eval X2 = true := by
      refine (t417_eval_iff s hs T X2).mpr (And.intro (fun i => And.intro (Or.inl (hX2_Z i))
        (And.intro (fun j => ?_) ?_)) hX2_phi)
      . dsimp only [t417ClauseChain]
        refine implChain_eval_head_tail_true _ _ (fun v hv => ?_)
        rcases List.mem_append.mp hv with hma | hmw
        . match List.mem_map.mp hma with
          | Exists.intro p (And.intro _ heq) => subst heq; exact hX2_Alpha i j p
        . simp only [List.mem_singleton] at hmw; subst hmw; exact hX2_W i j
      . dsimp only [t417ZChain]
        refine implChain_eval_head_tail_true _ _ (fun v hv => ?_)
        match List.mem_map.mp hv with
        | Exists.intro p (And.intro _ heq) => subst heq; exact hX2_A p
    have hX2_lit : forall l : Lit2 n, X2 (t417LitVar l) = !(l.eval X) := fun l => by
      dsimp only [t417LitVar, Lit2.eval]
      cases l.pos
      . simp [hX2_X]
      . simp [hX2_Xp]
    have hphi_delta : forall k : Fin n,
        IsDeltaRSModel 1 s (modOf (gadgetPhi s hs)) (fun v => X2 (t417PhiEmb k v)) := fun k => by
      refine (lemma4_16_iff hs _ (hX2_phi k)).mpr ?_
      rw [t417PhiEmb_gX, t417PhiEmb_gY, hX2_X, hX2_Xp, Bool.not_not]
    have hlift_gadget : forall (k : Fin n) (vb : Fin (2 + 2 * s)),
        Exists fun R : BoolMask N =>
          countFin R <= s /\ DisjointMask (singleMask (t417PhiEmb k vb)) R /\
            (reduce3SatToHorn s hs T).eval
              (flipMask (flipMask X2 (singleMask (t417PhiEmb k vb))) R) = true := by
      intro k vb
      match (hphi_delta k).2 (singleMask vb) (by rw [countFin_singleMask]; exact Nat.le_refl 1) with
      | Exists.intro Rg (And.intro hRgle (And.intro hRgdisj hRgM)) =>
        let Lg : List (Fin (2 + 2 * s)) := (List.finRange (2 + 2 * s)).filter Rg
        have hLg_nd : Lg.Nodup := (List.nodup_finRange _).filter _
        let L : List (Fin N) := Lg.map (t417PhiEmb k)
        have hL_nd : L.Nodup := nodup_map_of_inj (fun _ _ h => t417PhiEmb_inj k h) hLg_nd
        have hL_len : L.length <= s := by
          dsimp only [L, Lg]
          rw [List.length_map, <- List.countP_eq_length_filter]
          exact hRgle
        let R : BoolMask N := fun z => L.contains z
        let Z := flipMask (flipMask X2 (singleMask (t417PhiEmb k vb))) R
        have hR_emb : forall v : Fin (2 + 2 * s), R (t417PhiEmb k v) = Rg v := by
          intro v
          cases hrv : Rg v
          . cases hc : R (t417PhiEmb k v)
            . rfl
            . match List.mem_map.mp (contains_true_iff_mem.mp hc) with
              | Exists.intro u (And.intro hum heq) =>
                have huv := t417PhiEmb_inj k heq; subst huv
                have hf := (List.mem_filter.mp hum).2; rw [hrv] at hf; cases hf
          . exact contains_true_iff_mem.mpr (List.mem_map.mpr (Exists.intro v
              (And.intro (List.mem_filter.mpr (And.intro (List.mem_finRange v) hrv)) rfl)))
        have hR_zone_off : forall z : Fin N,
            (t417Zone z = 2 \/ t417Zone z = 5 \/ t417Zone z = 6 \/ t417Zone z = 7) ->
            R z = false := by
          intro z hz
          cases hc : R z
          . rfl
          . match List.mem_map.mp (contains_true_iff_mem.mp hc) with
            | Exists.intro v (And.intro _ heq) =>
              subst heq
              rcases t417PhiEmb_zone_mem (m := T.length) (s := s) k v with hzm | hzm | hzm | hzm <;>
                omega
        have hne_zone_off : forall z : Fin N,
            (t417Zone z = 2 \/ t417Zone z = 5 \/ t417Zone z = 6 \/ t417Zone z = 7) ->
            Not (z = t417PhiEmb k vb) := by
          intro z hz heq
          subst heq
          rcases t417PhiEmb_zone_mem (m := T.length) (s := s) k vb with hzm | hzm | hzm | hzm <;>
            omega
        have hZ_emb : (fun v => Z (t417PhiEmb k v)) =
            flipMask (flipMask (fun u => X2 (t417PhiEmb k u)) (singleMask vb)) Rg := by
          funext v
          dsimp only [Z, flipMask, singleMask]
          rw [hR_emb v]
          by_cases hvb : v = vb
          . subst hvb; simp
          . have hne : Not (t417PhiEmb (m := T.length) (s := s) k v = t417PhiEmb k vb) :=
              fun h => hvb (t417PhiEmb_inj k h)
            simp [hvb, hne]
        refine Exists.intro R (And.intro (by rw [countFin_contains_nodup hL_nd]; exact hL_len)
          (And.intro ?_ ?_))
        . intro z hz
          have hzb : z = t417PhiEmb k vb := of_decide_eq_true hz
          subst hzb; rw [hR_emb vb]; exact hRgdisj vb (by simp [singleMask])
        . refine (t417_eval_iff s hs T Z).mpr (And.intro (fun i => And.intro ?_ (And.intro ?_ ?_)) ?_)
          . left
            have hne := hne_zone_off (t417Z i) (Or.inr (Or.inl (t417Zone_Z i)))
            have hRf := hR_zone_off (t417Z i) (Or.inr (Or.inl (t417Zone_Z i)))
            dsimp only [Z, flipMask, singleMask]
            rw [decide_eq_false hne, Bool.xor_false, hRf, Bool.xor_false, hX2_Z i]
          . intro j
            dsimp only [t417ClauseChain]
            refine implChain_eval_head_tail_true _ _ (fun v hv => ?_)
            rcases List.mem_append.mp hv with hma | hmw
            . match List.mem_map.mp hma with
              | Exists.intro p (And.intro _ heq) =>
                subst heq
                have hne := hne_zone_off (t417Alpha i j p) (Or.inr (Or.inr (Or.inr (t417Zone_Alpha i j p))))
                have hRf := hR_zone_off (t417Alpha i j p) (Or.inr (Or.inr (Or.inr (t417Zone_Alpha i j p))))
                dsimp only [Z, flipMask, singleMask]
                rw [decide_eq_false hne, Bool.xor_false, hRf, Bool.xor_false, hX2_Alpha i j p]
            . simp only [List.mem_singleton] at hmw; subst hmw
              have hne := hne_zone_off (t417W i j) (Or.inr (Or.inr (Or.inl (t417Zone_W i j))))
              have hRf := hR_zone_off (t417W i j) (Or.inr (Or.inr (Or.inl (t417Zone_W i j))))
              dsimp only [Z, flipMask, singleMask]
              rw [decide_eq_false hne, Bool.xor_false, hRf, Bool.xor_false, hX2_W i j]
          . dsimp only [t417ZChain]
            refine implChain_eval_head_tail_true _ _ (fun v hv => ?_)
            match List.mem_map.mp hv with
            | Exists.intro p (And.intro _ heq) =>
              subst heq
              have hne := hne_zone_off (t417A p) (Or.inl (t417Zone_A p))
              have hRf := hR_zone_off (t417A p) (Or.inl (t417Zone_A p))
              dsimp only [Z, flipMask, singleMask]
              rw [decide_eq_false hne, Bool.xor_false, hRf, Bool.xor_false, hX2_A p]
          . intro k'
            by_cases hkk' : k' = k
            . subst hkk'; rw [hZ_emb]; exact hRgM
            . have hZ_eq : (fun v => Z (t417PhiEmb k' v)) = (fun v => X2 (t417PhiEmb k' v)) := by
                funext v
                have hRf : R (t417PhiEmb k' v) = false := by
                  cases hc : R (t417PhiEmb k' v)
                  . rfl
                  . match List.mem_map.mp (contains_true_iff_mem.mp hc) with
                    | Exists.intro u (And.intro _ heq) =>
                      exact absurd heq.symm (t417PhiEmb_ne_of_var_ne hkk' v u)
                dsimp only [Z, flipMask, singleMask]
                rw [decide_eq_false (t417PhiEmb_ne_of_var_ne hkk' v vb), Bool.xor_false, hRf, Bool.xor_false]
              rw [hZ_eq]; exact hX2_phi k'
    have h_repair_chain_node : forall (i : Fin T.length) (j : Fin 3) (b : Fin N) (cut : Nat),
        cut <= s - 1 ->
        ((cut = s - 1 /\ b = t417W i j) \/
          (Exists fun p : Fin (s - 1) => cut = p.val /\ b = t417Alpha i j p)) ->
        Exists fun R : BoolMask N =>
          countFin R <= s /\ DisjointMask (singleMask b) R /\
            (reduce3SatToHorn s hs T).eval (flipMask (flipMask X2 (singleMask b)) R) = true := by
      intro i j b cut hcut hbshape
      let x := t417LitVar (m := T.length) (s := s) ((T.get i).lits j)
      have hx_zone : t417Zone x = 0 \/ t417Zone x = 1 := by
        dsimp only [x, t417LitVar]
        cases ((T.get i).lits j).pos <;> simp [t417Zone_X, t417Zone_Xp]
      have hb_zone : t417Zone b = 6 \/ t417Zone b = 7 := by
        cases hbshape with
        | inl hw => left; rw [hw.2, t417Zone_W]
        | inr ha => cases ha with | intro p hp => right; rw [hp.2, t417Zone_Alpha]
      have hxb : Not (x = b) := fun h => by
        have hz := congrArg t417Zone h; rcases hx_zone with hx | hx <;> rcases hb_zone with hb | hb <;> omega
      let alphaPre : List (Fin N) :=
        ((List.finRange (s - 1)).filter (fun q => decide (q.val < cut))).map (t417Alpha i j)
      have halphaPre_nd : alphaPre.Nodup :=
        nodup_map_of_inj (fun _ _ h => (t417Alpha_inj h).2.2) ((List.nodup_finRange _).filter _)
      have halphaPre_len : alphaPre.length <= s - 1 := by
        dsimp only [alphaPre]; rw [List.length_map]
        exact Nat.le_trans (finRange_filter_lt_length (s - 1) cut) hcut
      have halphaPre_mem : forall z : Fin N,
          Membership.mem alphaPre z ->
          Exists fun q : Fin (s - 1) => q.val < cut /\ z = t417Alpha i j q := by
        intro z hz
        match List.mem_map.mp hz with
        | Exists.intro q (And.intro hqm hqz) =>
          exact Exists.intro q (And.intro (of_decide_eq_true (List.mem_filter.mp hqm).2) hqz.symm)
      let L : List (Fin N) := (if X2 x then [x] else []) ++ alphaPre
      have hL_nd : L.Nodup := by
        cases hx2 : X2 x
        . dsimp only [L]; simp [hx2]; exact halphaPre_nd
        . dsimp only [L]; simp only [hx2, ite_true, List.singleton_append]
          refine List.nodup_cons.mpr (And.intro (fun hm => ?_) halphaPre_nd)
          match halphaPre_mem x hm with
          | Exists.intro q (And.intro _ hxq) =>
            have hz := congrArg t417Zone hxq; rw [t417Zone_Alpha] at hz
            cases hx_zone with | inl h0 => rw [h0] at hz; cases hz | inr h1 => rw [h1] at hz; cases hz
      have hL_len : L.length <= s := by
        cases hx2 : X2 x
        . simp only [L, hx2, Bool.false_eq_true, ite_false, List.nil_append]
          exact Nat.le_trans halphaPre_len (Nat.sub_le s 1)
        . simp only [L, hx2, ite_true, List.singleton_append, List.length_cons]
          exact Nat.le_trans (Nat.succ_le_succ halphaPre_len) (Nat.le_of_eq (Nat.sub_add_cancel hs))
      let R : BoolMask N := fun z => L.contains z
      let Z := flipMask (flipMask X2 (singleMask b)) R
      have hR_alpha : forall q : Fin (s - 1), R (t417Alpha i j q) = decide (q.val < cut) := by
        intro q
        cases hd : decide (q.val < cut)
        . cases hc : R (t417Alpha i j q)
          . rfl
          . dsimp only [R] at hc
            rcases List.mem_append.mp (contains_true_iff_mem.mp hc) with hxmem | hmem
            . exfalso
              have hqx : t417Alpha (n := n) i j q = x := by
                cases hx2 : X2 x
                . simp [hx2] at hxmem
                . simp [hx2] at hxmem; exact hxmem
              have hz := congrArg t417Zone hqx; rw [t417Zone_Alpha] at hz
              cases hx_zone with | inl h0 => rw [h0] at hz; cases hz | inr h1 => rw [h1] at hz; cases hz
            . match halphaPre_mem _ hmem with
              | Exists.intro q' (And.intro hq' heq) =>
                have hqq := (t417Alpha_inj heq).2.2; subst hqq
                rw [decide_eq_true hq'] at hd; cases hd
        . exact contains_true_iff_mem.mpr (List.mem_append_right _ (List.mem_map.mpr (Exists.intro q
            (And.intro (List.mem_filter.mpr (And.intro (List.mem_finRange q) hd)) rfl))))
      have hR_off : forall z : Fin N,
          Not (z = x) -> (forall q : Fin (s - 1), Not (z = t417Alpha i j q)) -> R z = false := by
        intro z hzx hza
        cases hc : R z
        . rfl
        . rcases List.mem_append.mp (contains_true_iff_mem.mp hc) with hxmem | hmem
          . exfalso
            cases hx2 : X2 x
            . simp [hx2] at hxmem
            . simp [hx2] at hxmem; exact hzx hxmem
          . match halphaPre_mem z hmem with
            | Exists.intro q (And.intro _ hzq) => exact absurd hzq (hza q)
      have hZ_eq_X2 : forall z : Fin N,
          Not (z = b) -> Not (z = x) -> (forall q : Fin (s - 1), Not (z = t417Alpha i j q)) ->
          Z z = X2 z := by
        intro z hzb hzx hza
        dsimp only [Z, flipMask, singleMask]
        rw [decide_eq_false hzb, Bool.xor_false, hR_off z hzx hza, Bool.xor_false]
      have hZ_zone : forall z : Fin N,
          (t417Zone z = 2 \/ t417Zone z = 3 \/ t417Zone z = 4 \/ t417Zone z = 5) -> Z z = X2 z :=
        fun z hzz => hZ_eq_X2 z
          (fun h => by
            have hz := congrArg t417Zone h
            rcases hb_zone with hb | hb <;> rcases hzz with h2 | h3 | h4 | h5 <;> omega)
          (fun h => by
            have hz := congrArg t417Zone h
            rcases hx_zone with hx | hx <;> rcases hzz with h2 | h3 | h4 | h5 <;> omega)
          (fun q h => by
            have hz := congrArg t417Zone h
            rw [t417Zone_Alpha] at hz
            rcases hzz with h2 | h3 | h4 | h5 <;> omega)
      have hRb : R b = false := by
        cases hbshape with
        | inl hw =>
          rw [hw.2]
          exact hR_off (t417W i j) (fun h => hxb (h.symm.trans hw.2.symm))
            (fun q h => by have hz := congrArg t417Zone h; rw [t417Zone_W, t417Zone_Alpha] at hz; cases hz)
        | inr ha =>
          cases ha with | intro p hp =>
          rw [hp.2, hR_alpha p, hp.1]; exact decide_eq_false (Nat.lt_irrefl p.val)
      refine Exists.intro R (And.intro (by rw [countFin_contains_nodup hL_nd]; exact hL_len)
        (And.intro (fun z hz => by have hzb : z = b := of_decide_eq_true hz; subst hzb; exact hRb) ?_))
      refine (t417_eval_iff s hs T Z).mpr (And.intro (fun i' => And.intro ?_ (And.intro ?_ ?_)) ?_)
      . left; rw [hZ_zone (t417Z i') (Or.inr (Or.inr (Or.inr (t417Zone_Z i')))), hX2_Z i']
      . intro j'
        by_cases hsame : i' = i /\ j' = j
        . rw [hsame.1, hsame.2]
          have hZx : Z x = false := by
            have hxa : forall q : Fin (s - 1), Not (x = t417Alpha i j q) := fun q h => by
              have hz := congrArg t417Zone h; rw [t417Zone_Alpha] at hz
              cases hx_zone with | inl h0 => rw [h0] at hz; cases hz | inr h1 => rw [h1] at hz; cases hz
            dsimp only [Z, flipMask, singleMask]
            rw [decide_eq_false hxb, Bool.xor_false]
            cases hx2 : X2 x
            . cases hc : R x
              . rfl
              . exfalso
                rcases List.mem_append.mp (contains_true_iff_mem.mp hc) with hxmem | hmem
                . simp [hx2] at hxmem
                . match halphaPre_mem x hmem with
                  | Exists.intro q (And.intro _ hxq) => exact hxa q hxq
            . have hRx : R x = true := contains_true_iff_mem.mpr (List.mem_append_left _
                (by simp [hx2]))
              rw [hRx]; rfl
          dsimp only [t417ClauseChain]
          refine implChain_cons_false x _ hZx ?_
          cases hbshape with
          | inl hw =>
            refine implChain_eval_const false (fun v hv => ?_)
            rcases List.mem_append.mp hv with hma | hmw
            . match List.mem_map.mp hma with
              | Exists.intro q (And.intro _ heq) =>
                subst heq
                have hne : Not (t417Alpha (n := n) i j q = b) := fun h => by
                  have hz := congrArg t417Zone h; rw [hw.2, t417Zone_Alpha, t417Zone_W] at hz; cases hz
                have hRq : R (t417Alpha i j q) = true := by
                  rw [hR_alpha q, hw.1]; exact decide_eq_true q.isLt
                dsimp only [Z, flipMask, singleMask]
                rw [decide_eq_false hne, Bool.xor_false, hRq, hX2_Alpha]; rfl
            . simp only [List.mem_singleton] at hmw; subst hmw
              have hRw : R (t417W i j) = false := by rw [<- hw.2]; exact hRb
              dsimp only [Z, flipMask, singleMask]
              rw [hw.2, decide_eq_true rfl, hRw, Bool.xor_false, hX2_W]; rfl
          | inr ha =>
            cases ha with | intro p hp =>
            have hZw : Z (t417W i j) = true := by
              rw [hZ_eq_X2 (t417W i j)
                (fun h => by have hz := congrArg t417Zone h; rw [hp.2, t417Zone_W, t417Zone_Alpha] at hz; cases hz)
                (fun h => by have hz := congrArg t417Zone h; rw [t417Zone_W] at hz; cases hx_zone <;> omega)
                (fun q h => by have hz := congrArg t417Zone h; rw [t417Zone_W, t417Zone_Alpha] at hz; cases hz),
                hX2_W i j]
            refine implChain_append_last_true (t417W i j) hZw _ ?_
            refine (implChain_map_finRange_iff (t417Alpha i j) Z).mpr (fun q hq hcur => ?_)
            have hZq : forall r : Fin (s - 1), Z (t417Alpha i j r) = decide (p.val < r.val) := by
              intro r
              dsimp only [Z, flipMask, singleMask]
              rw [hR_alpha r, hp.1, hX2_Alpha]
              by_cases hrp : r = p
              . subst hrp; rw [hp.2, decide_eq_true rfl, decide_eq_false (Nat.lt_irrefl _)]; rfl
              . have hne : Not (t417Alpha (n := n) i j r = b) := fun h => by
                  rw [hp.2] at h; exact hrp (t417Alpha_inj h).2.2
                rw [decide_eq_false hne, Bool.xor_false]
                cases hlt : decide (r.val < p.val)
                . rw [Bool.xor_false]
                  have hlt' : p.val < r.val := by
                    have hnr : Not (r.val < p.val) := fun h => by rw [decide_eq_true h] at hlt; cases hlt
                    have hne_val : Not (r.val = p.val) := fun h => hrp (Fin.ext h)
                    omega
                  exact (decide_eq_true hlt').symm
                . rw [Bool.xor_true]
                  have hlt' : r.val < p.val := of_decide_eq_true hlt
                  exact (decide_eq_false (by omega)).symm
            rw [hZq (Fin.mk q (by omega))] at hcur
            rw [hZq (Fin.mk (q + 1) hq)]
            exact decide_eq_true (by dsimp only; have := of_decide_eq_true hcur; dsimp only at this; omega)
        . dsimp only [t417ClauseChain]
          refine implChain_eval_head_tail_true _ _ (fun v hv => ?_)
          rcases List.mem_append.mp hv with hma | hmw
          . match List.mem_map.mp hma with
            | Exists.intro q (And.intro _ heq) =>
              subst heq
              rw [hZ_eq_X2 _
                (fun h => by
                  cases hbshape with
                  | inl hw => have hz := congrArg t417Zone h; rw [hw.2, t417Zone_Alpha, t417Zone_W] at hz; cases hz
                  | inr ha => cases ha with | intro p hp =>
                    have he := t417Alpha_inj (h.trans hp.2); exact hsame (And.intro he.1 he.2.1))
                (fun h => by have hz := congrArg t417Zone h; rw [t417Zone_Alpha] at hz; cases hx_zone <;> omega)
                (fun q2 h => by have he := t417Alpha_inj h; exact hsame (And.intro he.1 he.2.1)),
                hX2_Alpha i' j' q]
          . simp only [List.mem_singleton] at hmw; subst hmw
            rw [hZ_eq_X2 _
              (fun h => by
                cases hbshape with
                | inl hw => exact hsame (t417W_inj (h.trans hw.2))
                | inr ha => cases ha with | intro p hp =>
                  have hz := congrArg t417Zone h; rw [hp.2, t417Zone_W, t417Zone_Alpha] at hz; cases hz)
              (fun h => by have hz := congrArg t417Zone h; rw [t417Zone_W] at hz; cases hx_zone <;> omega)
              (fun q h => by have hz := congrArg t417Zone h; rw [t417Zone_W, t417Zone_Alpha] at hz; cases hz),
              hX2_W i' j']
      . dsimp only [t417ZChain]
        refine implChain_eval_head_tail_true _ _ (fun v hv => ?_)
        match List.mem_map.mp hv with
        | Exists.intro p (And.intro _ heq) =>
          subst heq; rw [hZ_zone (t417A p) (Or.inl (t417Zone_A p)), hX2_A p]
      . intro k
        refine (gadgetPhi_eval_iff hs _).mpr (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
        . exact implChain_eval_const false (fun v hv => by
            match List.mem_map.mp hv with
            | Exists.intro p (And.intro _ heq) =>
              subst heq; rw [t417PhiEmb_gBetaL, hZ_zone _ (Or.inr (Or.inl (t417Zone_BetaL k p))), hX2_BetaL])
        . intro hlast
          rw [t417PhiEmb_gBetaL, hZ_zone _ (Or.inr (Or.inl (t417Zone_BetaL _ _))), hX2_BetaL] at hlast
          cases hlast
        . intro _
          rw [t417PhiEmb_gBetaU, hZ_zone _ (Or.inr (Or.inr (Or.inl (t417Zone_BetaU _ _)))), hX2_BetaU]
        . exact implChain_eval_const true (fun v hv => by
            match List.mem_map.mp hv with
            | Exists.intro p (And.intro _ heq) =>
              subst heq; rw [t417PhiEmb_gBetaU, hZ_zone _ (Or.inr (Or.inr (Or.inl (t417Zone_BetaU k p)))), hX2_BetaU])
    refine Exists.intro X2 (And.intro hX2_mod (fun B hB => ?_))
    cases (countFin_le_one_iff B).mp hB with
    | inl hB0 =>
      subst hB0
      exact Exists.intro (emptyMask N) (And.intro (by rw [countFin_emptyMask]; exact Nat.zero_le s)
        (And.intro (disjointMask_empty_left _) (by
          dsimp only [modOf]; rw [flipMask_emptyMask, flipMask_emptyMask]; exact hX2_mod)))
    | inr hBb =>
      cases hBb with
      | intro b hb =>
        subst hb
        rcases t417_fin_cases b with hbx | hbxp | hba | hbbl | hbbu | hbz | hbw | hbalpha
        . cases hbx with | intro k hbk => subst hbk; exact hlift_gadget k gX
        . cases hbxp with | intro k hbk => subst hbk; exact hlift_gadget k gY
        . cases hba with
          | intro p hbp =>
            subst hbp
            let L : List (Fin N) := ((List.finRange (s + 1)).filter (fun q => decide (q.val < p.val))).map t417A
            have hL_nd : L.Nodup := nodup_map_of_inj (fun _ _ h => t417A_inj h) ((List.nodup_finRange _).filter _)
            have hL_len : L.length <= s := by
              have hlt := nodup_length_lt_of_ssubset
                ((List.nodup_finRange (s + 1)).filter (fun q => decide (q.val < p.val)))
                (fun z _ => List.mem_finRange z) (List.mem_finRange p)
                (fun hm => by have hf := (List.mem_filter.mp hm).2; simp at hf)
              rw [List.length_finRange] at hlt
              dsimp only [L]; rw [List.length_map]; omega
            let R : BoolMask N := fun z => L.contains z
            let Z := flipMask (flipMask X2 (singleMask (t417A p))) R
            have hR_A : forall q : Fin (s + 1), R (t417A q) = decide (q.val < p.val) := by
              intro q
              cases hd : decide (q.val < p.val)
              . cases hc : R (t417A q)
                . rfl
                . match List.mem_map.mp (contains_true_iff_mem.mp hc) with
                  | Exists.intro q' (And.intro hqm heq) =>
                    have hqq := t417A_inj heq; subst hqq
                    have hf := (List.mem_filter.mp hqm).2; rw [hf] at hd; cases hd
              . exact contains_true_iff_mem.mpr (List.mem_map.mpr (Exists.intro q
                  (And.intro (List.mem_filter.mpr (And.intro (List.mem_finRange q) hd)) rfl)))
            have hZ_nonA : forall z : Fin N, Not (t417Zone z = 2) -> Z z = X2 z := by
              intro z hz
              have hne : Not (z = t417A p) := fun h => hz (by rw [h, t417Zone_A])
              have hRf : R z = false := by
                cases hc : R z
                . rfl
                . match List.mem_map.mp (contains_true_iff_mem.mp hc) with
                  | Exists.intro q (And.intro _ heq) => exact absurd (by rw [<- heq, t417Zone_A]) hz
              dsimp only [Z, flipMask, singleMask]
              rw [decide_eq_false hne, Bool.xor_false, hRf, Bool.xor_false]
            refine Exists.intro R (And.intro (by rw [countFin_contains_nodup hL_nd]; exact hL_len)
              (And.intro ?_ ?_))
            . intro z hz
              have hzb : z = t417A p := of_decide_eq_true hz
              subst hzb; rw [hR_A p, decide_eq_false (Nat.lt_irrefl p.val)]
            . refine (t417_eval_iff s hs T Z).mpr (And.intro (fun i => And.intro ?_ (And.intro ?_ ?_)) ?_)
              . left; rw [hZ_nonA (t417Z i) (by rw [t417Zone_Z]; decide), hX2_Z i]
              . intro j; dsimp only [t417ClauseChain]
                refine implChain_eval_head_tail_true _ _ (fun v hv => ?_)
                rcases List.mem_append.mp hv with hma | hmw
                . match List.mem_map.mp hma with
                  | Exists.intro q (And.intro _ heq) =>
                    subst heq; rw [hZ_nonA _ (by rw [t417Zone_Alpha]; decide), hX2_Alpha]
                . simp only [List.mem_singleton] at hmw; subst hmw
                  rw [hZ_nonA _ (by rw [t417Zone_W]; decide), hX2_W]
              . dsimp only [t417ZChain]
                refine implChain_cons_false (t417Z i) _ (by rw [hZ_nonA _ (by rw [t417Zone_Z]; decide), hX2_Z i]) ?_
                refine (implChain_map_finRange_iff t417A Z).mpr (fun q hq hcur => ?_)
                have hZA : forall r : Fin (s + 1), Z (t417A r) = decide (p.val < r.val) := by
                  intro r
                  dsimp only [Z, flipMask, singleMask]
                  rw [hR_A r, hX2_A r]
                  by_cases hrp : r = p
                  . subst hrp; rw [decide_eq_true rfl, decide_eq_false (Nat.lt_irrefl _)]; rfl
                  . have hne : Not (t417A (n := n) (m := T.length) (s := s) r = t417A p) :=
                      fun h => hrp (t417A_inj h)
                    rw [decide_eq_false hne, Bool.xor_false]
                    cases hlt : decide (r.val < p.val)
                    . rw [Bool.xor_false]
                      have hnr : Not (r.val < p.val) := fun h => by rw [decide_eq_true h] at hlt; cases hlt
                      have hne_val : Not (r.val = p.val) := fun h => hrp (Fin.ext h)
                      exact (decide_eq_true (by omega)).symm
                    . rw [Bool.xor_true]
                      have hlt' : r.val < p.val := of_decide_eq_true hlt
                      exact (decide_eq_false (by omega)).symm
                rw [hZA (Fin.mk q (by omega))] at hcur
                rw [hZA (Fin.mk (q + 1) hq)]
                exact decide_eq_true (by dsimp only; have := of_decide_eq_true hcur; dsimp only at this; omega)
              . intro k
                have hZ_eq : (fun v => Z (t417PhiEmb k v)) = (fun v => X2 (t417PhiEmb k v)) := by
                  funext v
                  exact hZ_nonA _ (by
                    rcases t417PhiEmb_zone_mem (m := T.length) (s := s) k v with hzm | hzm | hzm | hzm <;>
                      omega)
                rw [hZ_eq]; exact hX2_phi k
        . cases hbbl with | intro k hk =>
          cases hk with | intro p hbp => subst hbp; rw [<- t417PhiEmb_gBetaL]; exact hlift_gadget k (gBetaL p)
        . cases hbbu with | intro k hk =>
          cases hk with | intro p hbp => subst hbp; rw [<- t417PhiEmb_gBetaU]; exact hlift_gadget k (gBetaU p)
        . cases hbz with
          | intro i hbi =>
            subst hbi
            have hci := List.all_eq_true.mp hX (T.get i) (List.get_mem T i)
            match List.any_eq_true.mp hci with
            | Exists.intro j (And.intro _ hj) =>
              let L : List (Fin N) := t417W i j :: (List.finRange (s - 1)).map (t417Alpha i j)
              have hL_nd : L.Nodup := by
                refine List.nodup_cons.mpr (And.intro (fun hm => ?_)
                  (nodup_map_of_inj (fun _ _ h => (t417Alpha_inj h).2.2) (List.nodup_finRange _)))
                match List.mem_map.mp hm with
                | Exists.intro p (And.intro _ heq) =>
                  have hz := congrArg t417Zone heq; rw [t417Zone_Alpha, t417Zone_W] at hz; cases hz
              have hL_len : L.length <= s := by
                dsimp only [L]; rw [List.length_cons, List.length_map, List.length_finRange]; omega
              let R : BoolMask N := fun z => L.contains z
              let Z := flipMask (flipMask X2 (singleMask (t417Z i))) R
              have hR_ij : R (t417W i j) = true /\
                  (forall p : Fin (s - 1), R (t417Alpha i j p) = true) :=
                And.intro (contains_true_iff_mem.mpr List.mem_cons_self) (fun p =>
                  contains_true_iff_mem.mpr (List.mem_cons_of_mem _ (List.mem_map.mpr
                    (Exists.intro p (And.intro (List.mem_finRange p) rfl)))))
              have hR_other : forall z : Fin N,
                  (forall q : Fin (s - 1), Not (z = t417Alpha i j q)) ->
                  Not (z = t417W i j) -> R z = false := by
                intro z hna hnw
                cases hc : R z
                . rfl
                . cases List.mem_cons.mp (contains_true_iff_mem.mp hc) with
                  | inl h => exact absurd h hnw
                  | inr hm =>
                    match List.mem_map.mp hm with
                    | Exists.intro q (And.intro _ heq) => exact absurd heq.symm (hna q)
              have hR_zone5 : forall z : Fin N, t417Zone z <= 5 ->
                  Not (z = t417Z i) -> Z z = X2 z := fun z hle hnz => by
                have hRf := hR_other z
                  (fun q h => by have hz := congrArg t417Zone h; rw [t417Zone_Alpha] at hz; omega)
                  (fun h => by have hz := congrArg t417Zone h; rw [t417Zone_W] at hz; omega)
                dsimp only [Z, flipMask, singleMask]
                rw [decide_eq_false hnz, Bool.xor_false, hRf, Bool.xor_false]
              have hZ_W : Z (t417W i j) = false := by
                have hne : Not (t417W (n := n) (s := s) i j = t417Z i) := fun h => by
                  have hz := congrArg t417Zone h; rw [t417Zone_W, t417Zone_Z] at hz; cases hz
                dsimp only [Z, flipMask, singleMask]
                rw [decide_eq_false hne, Bool.xor_false, hR_ij.1, hX2_W]; rfl
              refine Exists.intro R (And.intro (by rw [countFin_contains_nodup hL_nd]; exact hL_len)
                (And.intro ?_ ?_))
              . intro z hz
                have hzb : z = t417Z i := of_decide_eq_true hz
                subst hzb
                exact hR_other (t417Z i)
                  (fun q h => by have hz' := congrArg t417Zone h; rw [t417Zone_Z, t417Zone_Alpha] at hz'; cases hz')
                  (fun h => by have hz' := congrArg t417Zone h; rw [t417Zone_Z, t417Zone_W] at hz'; cases hz')
              . refine (t417_eval_iff s hs T Z).mpr (And.intro (fun i' => And.intro ?_ (And.intro ?_ ?_)) ?_)
                . by_cases hii' : i' = i
                  . subst hii'
                    cases j with
                    | mk jv hjlt =>
                      have hj012 : jv = 0 \/ jv = 1 \/ jv = 2 := by omega
                      rcases hj012 with rfl | rfl | rfl
                      . right; left; exact hZ_W
                      . right; right; left; exact hZ_W
                      . right; right; right; exact hZ_W
                  . left
                    rw [hR_zone5 (t417Z i') (by rw [t417Zone_Z]; decide)
                      (fun h => hii' (t417Z_inj h)), hX2_Z]
                . intro j'
                  by_cases hsame : i' = i /\ j' = j
                  . rw [hsame.1, hsame.2]
                    refine implChain_eval_const false (fun v hv => ?_)
                    dsimp only [t417ClauseChain] at hv
                    cases List.mem_cons.mp hv with
                    | inl heq =>
                      subst heq
                      let lv := t417LitVar (m := T.length) (s := s) ((T.get i).lits j)
                      have hlv_le : t417Zone lv <= 4 := by
                        dsimp only [lv, t417LitVar]
                        cases ((T.get i).lits j).pos <;> simp [t417Zone_X, t417Zone_Xp]
                      have hne : Not (lv = t417Z i) := fun h => by
                        have hz := congrArg t417Zone h; rw [t417Zone_Z] at hz; omega
                      rw [hR_zone5 lv (Nat.le_trans hlv_le (by decide)) hne, hX2_lit, hj]; rfl
                    | inr htail =>
                      rcases List.mem_append.mp htail with hma | hmw
                      . match List.mem_map.mp hma with
                        | Exists.intro q (And.intro _ heq) =>
                          subst heq
                          have hne : Not (t417Alpha (n := n) i j q = t417Z i) := fun h => by
                            have hz := congrArg t417Zone h; rw [t417Zone_Alpha, t417Zone_Z] at hz; cases hz
                          dsimp only [Z, flipMask, singleMask]
                          rw [decide_eq_false hne, Bool.xor_false, hR_ij.2 q, hX2_Alpha]; rfl
                      . simp only [List.mem_singleton] at hmw; subst hmw; exact hZ_W
                  . dsimp only [t417ClauseChain]
                    refine implChain_eval_head_tail_true _ _ (fun v hv => ?_)
                    rcases List.mem_append.mp hv with hma | hmw
                    . match List.mem_map.mp hma with
                      | Exists.intro q (And.intro _ heq) =>
                        subst heq
                        have hne : Not (t417Alpha (n := n) i' j' q = t417Z i) := fun h => by
                          have hz := congrArg t417Zone h; rw [t417Zone_Alpha, t417Zone_Z] at hz; cases hz
                        have hRf := hR_other (t417Alpha i' j' q)
                          (fun q2 h => by have he := t417Alpha_inj h; exact hsame (And.intro he.1 he.2.1))
                          (fun h => by have hz := congrArg t417Zone h; rw [t417Zone_Alpha, t417Zone_W] at hz; cases hz)
                        dsimp only [Z, flipMask, singleMask]
                        rw [decide_eq_false hne, Bool.xor_false, hRf, Bool.xor_false, hX2_Alpha]
                    . simp only [List.mem_singleton] at hmw; subst hmw
                      have hne : Not (t417W (n := n) (s := s) i' j' = t417Z i) := fun h => by
                        have hz := congrArg t417Zone h; rw [t417Zone_W, t417Zone_Z] at hz; cases hz
                      have hRf := hR_other (t417W i' j')
                        (fun q2 h => by have hz := congrArg t417Zone h; rw [t417Zone_W, t417Zone_Alpha] at hz; cases hz)
                        (fun h => by have he := t417W_inj h; exact hsame he)
                      dsimp only [Z, flipMask, singleMask]
                      rw [decide_eq_false hne, Bool.xor_false, hRf, Bool.xor_false, hX2_W]
                . dsimp only [t417ZChain]
                  refine implChain_eval_head_tail_true _ _ (fun v hv => ?_)
                  match List.mem_map.mp hv with
                  | Exists.intro p (And.intro _ heq) =>
                    subst heq
                    rw [hR_zone5 (t417A p) (by rw [t417Zone_A]; decide) (fun h => by
                      have hz := congrArg t417Zone h; rw [t417Zone_A, t417Zone_Z] at hz; cases hz), hX2_A]
                . intro k
                  have hZ_eq : (fun v => Z (t417PhiEmb k v)) = (fun v => X2 (t417PhiEmb k v)) := by
                    funext v
                    have hle : t417Zone (t417PhiEmb (m := T.length) (s := s) k v) <= 4 := by
                      rcases t417PhiEmb_zone_mem (m := T.length) (s := s) k v with hzm | hzm | hzm | hzm <;> omega
                    exact hR_zone5 (t417PhiEmb k v) (Nat.le_trans hle (by decide)) (fun h => by
                      have hz := congrArg t417Zone h; rw [t417Zone_Z] at hz; omega)
                  rw [hZ_eq]; exact hX2_phi k
        . cases hbw with | intro i hi => cases hi with | intro j hbj =>
          subst hbj
          exact h_repair_chain_node i j (t417W i j) (s - 1) (Nat.le_refl _) (Or.inl (And.intro rfl rfl))
        . cases hbalpha with | intro i hi => cases hi with | intro j hj => cases hj with | intro p hbp =>
          subst hbp
          exact h_repair_chain_node i j (t417Alpha i j p) p.val (Nat.le_of_lt p.isLt)
            (Or.inr (Exists.intro p (And.intro rfl rfl)))

/-- **Theorem 4.17 (`Roy06`, pp. 521-522, repaired `[Roy06-P2-3]`):** deciding whether a Horn
CNF `phi` admits a `delta(1, s)`-model is NP-complete for every `s >= 1`. Packages NP
verification (`isHornB && checkDeltaRSBool 1 s`), syntactic Horn & well-formedness preservation,
exact `3-SAT <-> delta(1, s)-Horn-SAT` reduction (`reduce3SatToHorn`, handling `s = 1` without broad
pure-literal assumptions), and the repaired `t417Z i = false` sign property. -/
theorem theorem4_17_horn_NP_complete {n : Nat} (s : Nat) (hs : 1 <= s) (T : DistinctKCNF n 3) :
    (forall (phi : CNF n) (X : BoolVec n),
      (isHornB phi && checkDeltaRSBool 1 s phi.eval X) = true <->
        phi.IsHorn /\ IsDeltaRSModel 1 s (modOf phi) X) /\
    ((reduce3SatToHorn s hs T).IsHorn /\ (reduce3SatToHorn s hs T).WF) /\
    (IsSatDistinctK T <-> Exists fun X2 : BoolVec (thm417Vars n T.length s) =>
      IsDeltaRSModel 1 s (modOf (reduce3SatToHorn s hs T)) X2) /\
    (forall X2 : BoolVec (thm417Vars n T.length s),
      IsDeltaRSModel 1 s (modOf (reduce3SatToHorn s hs T)) X2 ->
      forall i : Fin T.length, X2 (t417Z i) = false) := by
  refine And.intro (fun phi X => ?_) (And.intro (And.intro (reduce3SatToHorn_isHorn s hs T)
    (reduce3SatToHorn_WF s hs T)) (And.intro ?_ (fun X2 hdelta i => ?_)))
  . rw [Bool.and_eq_true, isHornB_eq_true_iff, checkDeltaRSBool_eq_true_iff]
    rfl
  . exact Iff.intro (fun hsat => t417_forward_core s hs T hsat)
      (fun hdelta => by
        cases hdelta with | intro X2 hX2 =>
          exact Exists.intro (fun k => X2 (t417X k)) (t417_backward_core s hs T hX2).2.2.2.2.2)
  . exact theorem4_17_z_must_be_zero s hs T hdelta i

/-- Polarity-flipped polynomial-time Karp reduction from `3-SAT` to `Dual-Horn-SAT`
(`Theorem 4.18`): flips all positive and negative literal occurrences in `reduce3SatToHorn`. -/
def reduce3SatToDualHorn {n : Nat} (s : Nat) (hs : 1 <= s) (T : DistinctKCNF n 3) :
    CNF (thm417Vars n T.length s) :=
  flipPolCNF (reduce3SatToHorn s hs T)

/-- **Theorem 4.18 (`Roy06`, p. 522):** deciding whether a dual-Horn CNF admits a
`delta(1, s)`-model is NP-complete for every `s >= 1`, via polarity reversal `flipPolCNF` applied
to `reduce3SatToHorn` (which flips the `L1138` sign constraint on `t417Z i` to `true`). -/
theorem theorem4_18_dualHorn_NP_complete {n : Nat} (s : Nat) (hs : 1 <= s) (T : DistinctKCNF n 3) :
    (forall (phi : CNF n) (X : BoolVec n),
      (isDualHornB phi && checkDeltaRSBool 1 s phi.eval X) = true <->
        isDualHornCNF phi /\ IsDeltaRSModel 1 s (modOf phi) X) /\
    (isDualHornCNF (reduce3SatToDualHorn s hs T) /\ (reduce3SatToDualHorn s hs T).WF) /\
    (IsSatDistinctK T <-> Exists fun X2 : BoolVec (thm417Vars n T.length s) =>
      IsDeltaRSModel 1 s (modOf (reduce3SatToDualHorn s hs T)) X2) /\
    (forall X2 : BoolVec (thm417Vars n T.length s),
      IsDeltaRSModel 1 s (modOf (reduce3SatToDualHorn s hs T)) X2 ->
      forall i : Fin T.length, X2 (t417Z i) = true) := by
  have h17 := theorem4_17_horn_NP_complete s hs T
  refine And.intro (fun phi X => ?_) (And.intro (And.intro ?_ ?_) (And.intro ?_ (fun X2 hdelta i => ?_)))
  . rw [Bool.and_eq_true, isDualHornB_eq_true_iff, checkDeltaRSBool_eq_true_iff]
    rfl
  . exact (flipPolCNF_isDualHorn_iff (reduce3SatToHorn s hs T)).mpr h17.2.1.1
  . exact flipPolCNF_WF h17.2.1.2
  . exact Iff.trans h17.2.2.1 (flipPolCNF_exists_deltaRS_iff (reduce3SatToHorn s hs T)).symm
  . rw [<- compVec_compVec X2] at hdelta
    have hcomp := (flipPolCNF_deltaRS_iff (reduce3SatToHorn s hs T) (compVec X2)).mp hdelta
    have hZ := h17.2.2.2 (compVec X2) hcomp i
    dsimp only [compVec] at hZ
    cases hx : X2 (t417Z i)
    . rw [hx] at hZ; cases hZ
    . rfl

/-! ## Section 4: Falsification Controls (`[Roy06-P2-1..5]`) & Master Atlas -/

/-- Minimal non-tautological `2-CNF` on `3` variables (`x0 != x1`, unused `x2`) demonstrating
why `[Roy06-P2-1]` restricts source/sink predicates in `Algo 1` to active variables. -/
def p2_1_phi : TwoCNF 3 :=
  [{ l1 := Lit2.mk (Fin.mk 0 (by decide)) true, l2 := Lit2.mk (Fin.mk 1 (by decide)) true },
   { l1 := Lit2.mk (Fin.mk 0 (by decide)) false, l2 := Lit2.mk (Fin.mk 1 (by decide)) false }]

/-- **`[Roy06-P2-1]` Control:** variable `x2` is inactive in `p2_1_phi` (zero in-edges and
out-edges), so it is neither an `ActiveSource` nor an `ActiveSink`, and `Algo 1` finds a
`delta(1, 1)`-model despite isolated variables. -/
theorem p2_1_algo1_active_var_control :
    p2_1_phi.NonTaut /\
      Not (IsActiveVar p2_1_phi (Fin.mk 2 (by decide))) /\
      Not (ActiveSource p2_1_phi (Lit2.mk (Fin.mk 2 (by decide)) true)) /\
      Not (ActiveSink p2_1_phi (Lit2.mk (Fin.mk 2 (by decide)) true)) /\
      Exists fun X : BoolVec 3 =>
        runAlgo1 p2_1_phi = some X /\ IsDelta11Model (modOfTwo p2_1_phi) X := by
  have hnt : p2_1_phi.NonTaut := by
    intro c hc
    simp only [p2_1_phi, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> intro h <;> exact absurd (congrArg (fun l : Lit2 3 => l.var.val) h) (by decide)
  have hX0 : IsDelta11Model (modOfTwo p2_1_phi) (fun i : Fin 3 => decide (i.val = 0)) := by
    refine (isDelta11Model_iff_deltaRS (modOfTwo p2_1_phi) _).mpr ?_
    exact (checkDeltaRSBool_eq_true_iff 1 1 p2_1_phi.eval _).mp (by decide)
  refine And.intro hnt (And.intro ?_ (And.intro ?_ (And.intro ?_
    ((theorem4_7_poly_twoSat hnt).mp (Exists.intro _ hX0)))))
  . intro h; dsimp only [IsActiveVar] at h
    rw [show isActiveVarB p2_1_phi (Fin.mk 2 (by decide)) = false by decide] at h; cases h
  . intro h; dsimp only [ActiveSource] at h
    rw [show activeSourceB p2_1_phi (Lit2.mk (Fin.mk 2 (by decide)) true) = false by decide] at h
    cases h
  . intro h; dsimp only [ActiveSink] at h
    rw [show activeSinkB p2_1_phi (Lit2.mk (Fin.mk 2 (by decide)) true) = false by decide] at h
    cases h

/-- Unguarded `Equation (4.1)` `TwoCNF` at `s = 2` built from the repeated-literal UNSAT
formula `(x0 \/ x0 \/ x0) /\ (~x0 \/ ~x0 \/ ~x0)` (`n = 1, m = 2, 15` vars). -/
def p2_2_unguarded_eq41_phi : TwoCNF 15 :=
  let clauseFor (i : Fin 2) (posLit : Bool) : TwoCNF 15 :=
    (List.finRange 3).flatMap fun j =>
      let zVar : Fin 15 := Fin.mk (1 + i.val) (by omega)
      let xVar : Fin 15 := Fin.mk 0 (by decide)
      let a0 : Fin 15 := Fin.mk (3 + 6 * i.val + 2 * j.val) (by have := i.isLt; have := j.isLt; omega)
      let a1 : Fin 15 := Fin.mk (4 + 6 * i.val + 2 * j.val) (by have := i.isLt; have := j.isLt; omega)
      [{ l1 := Lit2.mk zVar false, l2 := Lit2.mk xVar posLit },
       { l1 := Lit2.mk xVar (!posLit), l2 := Lit2.mk a0 true },
       { l1 := Lit2.mk a0 false, l2 := Lit2.mk a1 true }]
  clauseFor (Fin.mk 0 (by decide)) true ++ clauseFor (Fin.mk 1 (by decide)) false

/-- Witness assignment (`x0 = true, z0 = z1 = false, alpha = true`) for `p2_2_unguarded_eq41_phi`. -/
def p2_2_witness : BoolVec 15 := fun b =>
  decide (b.val = 0) || decide (3 <= b.val)

/-- Repair mask selector proving `p2_2_witness` is a `delta(1, 2)`-model of `p2_2_unguarded_eq41_phi`. -/
def p2_2_repFn (b : Fin 15) : BoolMask 15 :=
  if b.val = 2 then singleMask (Fin.mk 0 (by decide))
  else if 3 <= b.val /\ b.val < 9 then
    if b.val % 2 = 1 then singleMask (Fin.mk 0 (by decide))
    else fun z => decide (z.val = 0) || decide (z.val = b.val - 1)
  else if 9 <= b.val /\ b.val % 2 = 0 then
    singleMask (Fin.mk (b.val - 1) (by omega))
  else emptyMask 15

/-- **`[Roy06-P2-2]` Control:** without distinct-variable restriction (`DistinctKCNF`), the
unsatisfiable repeated-literal formula `(x0 \/ x0 \/ x0) /\ (~x0 \/ ~x0 \/ ~x0)` maps under
`Equation (4.1)` (`s = 2`) to `p2_2_unguarded_eq41_phi`, which erroneously admits a
`delta(1, 2)`-model; `Theorem 4.12` blocks this via `DistinctKCNF`. -/
theorem p2_2_thm412_repeated_var_control :
    (forall Y : BoolVec 1,
      Not (((Y (Fin.mk 0 (by decide)) || Y (Fin.mk 0 (by decide)) || Y (Fin.mk 0 (by decide))) &&
        (!(Y (Fin.mk 0 (by decide))) || !(Y (Fin.mk 0 (by decide))) ||
          !(Y (Fin.mk 0 (by decide))))) = true)) /\
      p2_2_unguarded_eq41_phi.NonTaut /\
      IsDeltaRSModel 1 2 (modOfTwo p2_2_unguarded_eq41_phi) p2_2_witness /\
      (forall {n : Nat} (T : DistinctKCNF n 3),
        IsSatDistinctK T <-> Exists fun Y : BoolVec (thm412Vars n T.length 2) =>
          IsDeltaRSModel 1 2 (modOfTwo (reduceDistinctKToTwoSAT 2 (by decide) T)) Y) := by
  have hunsat : forall Y : BoolVec 1,
      Not (((Y (Fin.mk 0 (by decide)) || Y (Fin.mk 0 (by decide)) || Y (Fin.mk 0 (by decide))) &&
        (!(Y (Fin.mk 0 (by decide))) || !(Y (Fin.mk 0 (by decide))) ||
          !(Y (Fin.mk 0 (by decide))))) = true) := by
    intro Y; cases hy : Y (Fin.mk 0 (by decide)) <;> simp
  have hnt : p2_2_unguarded_eq41_phi.NonTaut := by
    intro c hc
    have hall : p2_2_unguarded_eq41_phi.all (fun cl => !(cl.l1 == cl.l2.neg)) = true := by decide
    have hcl := List.all_eq_true.mp hall c hc
    intro heq
    simp [heq] at hcl
  have heval0 : p2_2_unguarded_eq41_phi.eval p2_2_witness = true := by decide
  have hallB : (List.finRange 15).all (fun b =>
      decide (countFin (p2_2_repFn b) <= 2) &&
      !(p2_2_repFn b b) &&
      p2_2_unguarded_eq41_phi.eval
        (flipMask (flipMask p2_2_witness (singleMask b)) (p2_2_repFn b))) = true := by
    decide
  have hdelta : IsDeltaRSModel 1 2 (modOfTwo p2_2_unguarded_eq41_phi) p2_2_witness := by
    refine And.intro heval0 (fun B hB => ?_)
    cases (countFin_le_one_iff B).mp hB with
    | inl h0 =>
      subst h0
      exact Exists.intro (emptyMask 15) (And.intro (by rw [countFin_emptyMask]; decide)
        (And.intro (disjointMask_empty_left _) (by
          dsimp only [modOfTwo, modOf]; rw [flipMask_emptyMask, flipMask_emptyMask]; exact heval0)))
    | inr hb1 =>
      cases hb1 with | intro b hb =>
      subst hb
      have hbi := List.all_eq_true.mp hallB b (List.mem_finRange b)
      rw [Bool.and_eq_true, Bool.and_eq_true] at hbi
      refine Exists.intro (p2_2_repFn b) (And.intro (of_decide_eq_true hbi.1.1) (And.intro ?_ hbi.2))
      intro z hz
      have hzb : z = b := of_decide_eq_true hz
      subst hzb
      cases hrf : p2_2_repFn z z
      . rfl
      . have hf := hbi.1.2; rw [hrf] at hf; cases hf
  exact And.intro hunsat (And.intro hnt (And.intro hdelta (fun T =>
    (theorem4_12_delta1s_2SAT_NP_complete 2 (by decide) T).2.2)))

/-- Concrete `1`-clause `DistinctKCNF 3 3` instance (`x0 \/ x1 \/ x2`) used as `[Roy06-P2-3]`
control witness at `s = 1`. -/
def p2_3_sample3Sat : DistinctKCNF 3 3 :=
  [{ lits := fun j => Lit2.mk (Fin.mk j.val j.isLt) true
     distinct := fun _ _ hne heq => hne (Fin.ext (congrArg Fin.val heq)) }]

/-- **`[Roy06-P2-3]` Control:** establishes (1) `Theorem 4.17` holds at `s = 1` on
`p2_3_sample3Sat`, (2) the `L1138` sign law forces `t417Z i = false` in every `delta(1, s)`-model
(NOT `1`), and (3) `reduce3SatToHorn 1 _ p2_3_sample3Sat` contains both a positive-only variable
(`t417A 1`) and a negative-only variable (`t417Z 0`), falsifying the broad `L235` mixed-polarity
assumption. -/
theorem p2_3_horn_sign_s1_and_pure_literal_control :
    (reduce3SatToHorn 1 (Nat.le_refl 1) p2_3_sample3Sat).IsHorn /\
      (reduce3SatToHorn 1 (Nat.le_refl 1) p2_3_sample3Sat).WF /\
      (Exists fun X2 : BoolVec (thm417Vars 3 1 1) =>
        IsDeltaRSModel 1 1 (modOf (reduce3SatToHorn 1 (Nat.le_refl 1) p2_3_sample3Sat)) X2) /\
      (forall (X2 : BoolVec (thm417Vars 3 1 1)),
        IsDeltaRSModel 1 1 (modOf (reduce3SatToHorn 1 (Nat.le_refl 1) p2_3_sample3Sat)) X2 ->
        X2 (t417Z (Fin.mk 0 (by decide))) = false) /\
      (Exists fun v : Fin (thm417Vars 3 1 1) =>
        (Exists fun c : HClause (thm417Vars 3 1 1) =>
          Membership.mem (reduce3SatToHorn 1 (Nat.le_refl 1) p2_3_sample3Sat) c /\
          Membership.mem c.pos v) /\
        (forall c : HClause (thm417Vars 3 1 1),
          Membership.mem (reduce3SatToHorn 1 (Nat.le_refl 1) p2_3_sample3Sat) c ->
          Not (Membership.mem c.neg v))) /\
      (Exists fun v : Fin (thm417Vars 3 1 1) =>
        (Exists fun c : HClause (thm417Vars 3 1 1) =>
          Membership.mem (reduce3SatToHorn 1 (Nat.le_refl 1) p2_3_sample3Sat) c /\
          Membership.mem c.neg v) /\
        (forall c : HClause (thm417Vars 3 1 1),
          Membership.mem (reduce3SatToHorn 1 (Nat.le_refl 1) p2_3_sample3Sat) c ->
          Not (Membership.mem c.pos v))) := by
  have h17 := theorem4_17_horn_NP_complete 1 (Nat.le_refl 1) p2_3_sample3Sat
  have hsat : IsSatDistinctK p2_3_sample3Sat :=
    Exists.intro (fun _ => true) (by decide)
  have hpos_any : (reduce3SatToHorn 1 (Nat.le_refl 1) p2_3_sample3Sat).any
      (fun c => c.pos.contains (t417A (Fin.mk 1 (by decide)))) = true := by decide
  have hpos_noneg : (reduce3SatToHorn 1 (Nat.le_refl 1) p2_3_sample3Sat).all
      (fun c => !(c.neg.contains (t417A (Fin.mk 1 (by decide))))) = true := by decide
  have hneg_any : (reduce3SatToHorn 1 (Nat.le_refl 1) p2_3_sample3Sat).any
      (fun c => c.neg.contains (t417Z (Fin.mk 0 (by decide)))) = true := by decide
  have hneg_nopos : (reduce3SatToHorn 1 (Nat.le_refl 1) p2_3_sample3Sat).all
      (fun c => !(c.pos.contains (t417Z (Fin.mk 0 (by decide))))) = true := by decide
  refine And.intro h17.2.1.1 (And.intro h17.2.1.2 (And.intro (h17.2.2.1.mp hsat)
    (And.intro (fun X2 hX2 => h17.2.2.2 X2 hX2 (Fin.mk 0 (by decide))) (And.intro ?_ ?_))))
  . match List.any_eq_true.mp hpos_any with
    | Exists.intro c (And.intro hc hmem) =>
      refine Exists.intro (t417A (Fin.mk 1 (by decide))) (And.intro (Exists.intro c (And.intro hc
        (contains_true_iff_mem.mp hmem))) (fun c' hc' hneg => ?_))
      have hf := List.all_eq_true.mp hpos_noneg c' hc'
      simp at hf
      exact hf hneg
  . match List.any_eq_true.mp hneg_any with
    | Exists.intro c (And.intro hc hmem) =>
      refine Exists.intro (t417Z (Fin.mk 0 (by decide))) (And.intro (Exists.intro c (And.intro hc
        (contains_true_iff_mem.mp hmem))) (fun c' hc' hpos => ?_))
      have hf := List.all_eq_true.mp hneg_nopos c' hc'
      simp at hf
      exact hf hpos

/-- **`[Roy06-P2-4]` Control Link:** connects `Theorems 4.19` and `4.20` (`r >= 1, s >= 1`) with
the `r = 0` vacuity counterexample `p2_4_zeroValid_r0_vacuity_control` on `unsat1VarCNF`. -/
theorem p2_4_zeroValid_control_link :
    (liftOrNegFreshVar unsat1VarCNF).WF /\
      IsZeroValid (liftOrNegFreshVar unsat1VarCNF) /\
      Not (IsSat unsat1VarCNF) /\
      IsDeltaRSModel 0 1 (modOf (liftOrNegFreshVar unsat1VarCNF)) (allZeros 2) /\
      (forall r s : Nat, 1 <= r -> 1 <= s ->
        Not (Exists fun X : BoolVec 2 => IsDeltaRSModel r s (modOf (liftOrNegFreshVar unsat1VarCNF)) X)) :=
  p2_4_zeroValid_r0_vacuity_control

/-- **`[Roy06-P2-5]` Control Link:** aggregates the reflexive variable-pair trap (`v = w`) and the
unused-variable non-example in `Affine-SAT` from `Roy06AffineSatCore`. -/
theorem p2_5_affine_control_link :
    (let sys : AffineSystem 1 := [{ coeffs := fun _ => true, rhs := true }]
     IsSatAffine sys /\
       Not (Exists fun X : BoolVec 1 => IsDelta11Model (modOfAffine sys) X)) /\
    (let sys3 : AffineSystem 3 := [{ coeffs := fun i => decide (i.val < 2), rhs := true }]
     Exists fun X : BoolVec 3 =>
       IsDelta11Model (modOfAffine sys3) X /\
         Not (affineVars sys3 (Fin.mk 2 (by decide)))) :=
  And.intro
    (And.intro p2_5_reflexive_pair_control.1 p2_5_reflexive_pair_control.2.2.1)
    (match p2_5_unused_var_control with
    | Exists.intro X hX => Exists.intro X (And.intro hX.1 hX.2.2.1))

/-- **Master Theorem Atlas for `[W179-A2]` (`Roy06` *JAIR* 25 (2006) `doi:10.1613/jair.1914`):**
unifies all formal results and `[Roy06-P2-1..5]` falsification controls across all five `Roy06`
`0`-Mathlib modules (`Roy06FaultTolerantModelsCore`, `Roy06TwoSatGraphCore`,
`Roy06TwoSatHardnessCore`, `Roy06AffineSatCore`, `Roy06HornHardnessTheorem`). -/
theorem roy06_master_atlas :
    (forall {n r s : Nat}, 1 <= r -> 1 <= s -> forall (phi : CNF n),
      IsSat phi <-> Exists fun X : BoolVec (n + 1) => IsDeltaRSModel r s (modOf (liftOrPosFreshVar phi)) X) /\
    (forall {n : Nat} (phi : CNF n),
      IsSat phi <-> Exists fun X : BoolVec (n + 1) => IsDeltaStar 1 1 (modOf (liftOrPosFreshVar phi)) X) /\
    (forall {n : Nat} (phi : CNF n) (k : Nat), 1 <= k ->
      (IsSat phi <-> Exists fun X : BoolVec (n + 1) => IsDeltaK 1 1 k (modOf (liftOrPosFreshVar phi)) X)) /\
    (forall {m : Nat}, 3 <= m ->
      IsDeltaK 1 1 2 (ex23Model m) (allZeros (2 * m)) /\
        Not (IsDeltaK 1 1 3 (ex23Model m) (allZeros (2 * m))) /\
        Not (IsDeltaStar 1 1 (ex23Model m) (allZeros (2 * m)))) /\
    (forall {n : Nat} {phi : TwoCNF n}, phi.NonTaut ->
      ((Exists fun X : BoolVec n => IsDelta11Model (modOfTwo phi) X) <->
        Exists fun X : BoolVec n => runAlgo1 phi = some X /\ IsDelta11Model (modOfTwo phi) X)) /\
    (example4_1_formula.NonTaut /\ IsSatTwo example4_1_formula /\
      Not (Exists fun X : BoolVec 5 => IsDelta11Model (modOfTwo example4_1_formula) X)) /\
    (forall {n : Nat} (s : Nat) (hs : 2 <= s) (T : DistinctKCNF n (s + 1)),
      (reduceDistinctKToTwoSAT s hs T).NonTaut /\
        (IsSatDistinctK T <-> Exists fun Y : BoolVec (thm412Vars n T.length s) =>
          IsDeltaRSModel 1 s (modOfTwo (reduceDistinctKToTwoSAT s hs T)) Y)) /\
    (forall {n : Nat} {phi : TwoCNF n}, phi.NonTaut ->
      (checkDeltaStarTwoSatB phi = true <->
        Exists fun X : BoolVec n => IsDeltaStar 1 1 (modOfTwo phi) X)) /\
    (forall (s : Nat) (hs : 1 <= s) (X : BoolVec (2 + 2 * s)),
      (gadgetPhi s hs).eval X = true ->
      (IsDeltaRSModel 1 s (modOf (gadgetPhi s hs)) X <-> X gX = !(X gY))) /\
    (forall {n : Nat} (s : Nat) (hs : 1 <= s) (T : DistinctKCNF n 3),
      (reduce3SatToHorn s hs T).IsHorn /\ (reduce3SatToHorn s hs T).WF /\
        (IsSatDistinctK T <-> Exists fun X2 : BoolVec (thm417Vars n T.length s) =>
          IsDeltaRSModel 1 s (modOf (reduce3SatToHorn s hs T)) X2)) /\
    (forall {n : Nat} (s : Nat) (hs : 1 <= s) (T : DistinctKCNF n 3),
      isDualHornCNF (reduce3SatToDualHorn s hs T) /\ (reduce3SatToDualHorn s hs T).WF /\
        (IsSatDistinctK T <-> Exists fun X2 : BoolVec (thm417Vars n T.length s) =>
          IsDeltaRSModel 1 s (modOf (reduce3SatToDualHorn s hs T)) X2)) /\
    (forall {n r s : Nat}, 1 <= r -> 1 <= s -> forall (phi : CNF n),
      IsOneValid (liftOrPosFreshVar phi) /\ IsZeroValid (liftOrNegFreshVar phi) /\
        (IsSat phi <-> Exists fun X : BoolVec (n + 1) => IsDeltaRSModel r s (modOf (liftOrPosFreshVar phi)) X) /\
        (IsSat phi <-> Exists fun X : BoolVec (n + 1) => IsDeltaRSModel r s (modOf (liftOrNegFreshVar phi)) X)) /\
    (forall {n : Nat} (sys : AffineSystem n),
      checkDelta11AffineB sys = true <-> Exists fun X : BoolVec n => IsDelta11Model (modOfAffine sys) X) /\
    (forall {n : Nat} (r s : Nat) (sys : AffineSystem n),
      checkDeltaRSAffineB r s sys = true <-> Exists fun X : BoolVec n => IsDeltaRSModel r s (modOfAffine sys) X) /\
    (forall {n : Nat} (sys : AffineSystem n),
      checkDelta11AffineB sys = true <-> Exists fun X : BoolVec n => IsDeltaStar 1 1 (modOfAffine sys) X) /\
    (Exists fun X : BoolVec 4 =>
      IsDelta11Model (modOfAffine example4_2_system) X /\
        IsDeltaStar 1 1 (modOfAffine example4_2_system) X) /\
    (Not (IsActiveVar p2_1_phi (Fin.mk 2 (by decide))) /\
      IsDeltaRSModel 1 2 (modOfTwo p2_2_unguarded_eq41_phi) p2_2_witness /\
      IsDeltaRSModel 0 1 (modOf (liftOrNegFreshVar unsat1VarCNF)) (allZeros 2)) :=
  And.intro (fun hr hs phi => theorem3_1_ginsberg98_reduction hr hs phi)
    (And.intro (fun phi => (theorem3_2_deltaStar_in_NEXP_and_NPHard phi).2)
    (And.intro (fun phi k hk => (theorem3_3_deltaK_NP_complete phi).2 k hk)
    (And.intro (fun hm => example2_3_degree_separation hm)
    (And.intro (fun hnt => theorem4_7_poly_twoSat hnt)
    (And.intro (And.intro example4_1_no_deltaModel.1 (And.intro example4_1_no_deltaModel.2.1
      example4_1_no_deltaModel.2.2.1))
    (And.intro (fun s hs T => (theorem4_12_delta1s_2SAT_NP_complete s hs T).2)
    (And.intro (fun hnt => (theorem4_15_deltaStar_twoSat_in_P hnt).1)
    (And.intro (fun _ hs X hX => lemma4_16_iff hs X hX)
    (And.intro (fun s hs T => (theorem4_17_horn_NP_complete s hs T).2.1.1 |> fun h1 =>
      And.intro h1 (And.intro (theorem4_17_horn_NP_complete s hs T).2.1.2
        (theorem4_17_horn_NP_complete s hs T).2.2.1))
    (And.intro (fun s hs T => And.intro (theorem4_18_dualHorn_NP_complete s hs T).2.1.1
      (And.intro (theorem4_18_dualHorn_NP_complete s hs T).2.1.2
        (theorem4_18_dualHorn_NP_complete s hs T).2.2.1))
    (And.intro (fun hr hs phi => And.intro (theorem4_20_oneValid_and_deltaStar hr hs phi).1.1
      (And.intro (theorem4_19_zeroValid_NP_complete hr hs phi).1
        (And.intro (theorem4_20_oneValid_and_deltaStar hr hs phi).1.2
          (theorem4_19_zeroValid_NP_complete hr hs phi).2.1)))
    (And.intro (fun sys => (theorem4_22_delta11_affine_in_P sys).1)
    (And.intro (fun r s sys => (theorem4_24_deltaRS_affine_in_P r s sys).1)
    (And.intro (fun sys => (theorem4_25_deltaStar_affine_in_P sys).2.1)
    (And.intro (Exists.intro example4_2_witness (And.intro example4_2_isDelta11_and_deltaStar.2.1
      example4_2_isDelta11_and_deltaStar.2.2.1))
    (And.intro p2_1_algo1_active_var_control.2.1
      (And.intro p2_2_thm412_repeated_var_control.2.2.1
        p2_4_zeroValid_control_link.2.2.2.1)))))))))))))))))

end PNP.Roy06
