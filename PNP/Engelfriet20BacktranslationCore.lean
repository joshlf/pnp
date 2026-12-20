/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Engelfriet20TransductionsCore

/-!
# MSO-to-MSO Backtranslation (`Engelfriet20BacktranslationCore`)

Self-contained zero-Mathlib, zero-black-box formalization of Section 7.2 (part 1:
variable shifting, substitution, and MSO-to-MSO backtranslation) of:
- Joost Engelfriet and Heiko Vogler, *"A Buechi-Elgot-Trakhtenbrot theorem for automata with MSO
  graph storage"*, *Discrete Mathematics and Theoretical Computer Science* (DMTCS) Vol. 22:4 #3
  (Aug 2020), `doi:10.23638/DMTCS-22-4-3` / `arXiv:1905.00559v4`.

## Contents

- **Variable Shifting, Substitution, and Backtranslation (`CE12 Corollary 7.12`):**
  - `shiftVars`, `BoundLt`, `AllFGe`, `substFMap`, capture-free substitution correctness
    `substFMap_eval_iff`, `SimpleNoncopyingTransducer`, `SimpleWellFormed`, `back`, `closed_back`,
    and `evalClosed_back_iff`.
-/

namespace PNP.Engelfriet20

open List

universe u v

/-! ### Section 1: Variable Shifting, FVar Substitution, and Backtranslation (`CE12 Cor 7.12`) -/

/-- Valuation extensionality helper. -/
theorem valuation_ext {Sigma Gamma : Type} {g : FinGraph Sigma Gamma}
    {r1 r2 : Valuation g} (hfn : r1.fn = r2.fn) (hfs : r1.fs = r2.fs) : r1 = r2 := by
  cases r1; cases r2; cases hfn; cases hfs; rfl

/-- Bound asserting all first-order variables bound by `.exNode` in a formula are `< k`. -/
def BoundLt {Sigma Gamma : Type} (k : Nat) : MSOFormula Sigma Gamma -> Prop
  | .lab _ _ => True
  | .edge _ _ _ => True
  | .mem _ _ => True
  | .neg p => BoundLt k p
  | .disj p q => BoundLt k p /\ BoundLt k q
  | .exNode z p => z < k /\ BoundLt k p
  | .exSet _ p => BoundLt k p

/-- Derive `BoundLt k p` from `maxAllF p < k`. -/
theorem boundLt_of_maxAllF_lt {Sigma Gamma : Type} (k : Nat) :
    forall (p : MSOFormula Sigma Gamma), maxAllF p < k -> BoundLt k p
  | .lab _ _, _ => True.intro
  | .edge _ _ _, _ => True.intro
  | .mem _ _, _ => True.intro
  | .neg p, h => boundLt_of_maxAllF_lt k p h
  | .disj p q, h => by
      simp only [maxAllF] at h
      exact And.intro
        (boundLt_of_maxAllF_lt k p (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h))
        (boundLt_of_maxAllF_lt k q (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h))
  | .exNode z p, h => by
      simp only [maxAllF] at h
      exact And.intro
        (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h)
        (boundLt_of_maxAllF_lt k p (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h))
  | .exSet _ p, h => boundLt_of_maxAllF_lt k p h

/-- Bound asserting every first-order variable appearing (free or bound) in a formula is `>= k`. -/
def AllFGe {Sigma Gamma : Type} (k : Nat) : MSOFormula Sigma Gamma -> Prop
  | .lab _ x => k <= x
  | .edge _ x y => k <= x /\ k <= y
  | .mem x _ => k <= x
  | .neg p => AllFGe k p
  | .disj p q => AllFGe k p /\ AllFGe k q
  | .exNode x p => k <= x /\ AllFGe k p
  | .exSet _ p => AllFGe k p

/-- Shift all first-order variables in a formula upward by `k`. -/
def shiftVars {Sigma Gamma : Type} (k : Nat) : MSOFormula Sigma Gamma -> MSOFormula Sigma Gamma
  | .lab s x => .lab s (x + k)
  | .edge c x y => .edge c (x + k) (y + k)
  | .mem x X => .mem (x + k) X
  | .neg p => .neg (shiftVars k p)
  | .disj p q => .disj (shiftVars k p) (shiftVars k q)
  | .exNode x p => .exNode (x + k) (shiftVars k p)
  | .exSet X p => .exSet X (shiftVars k p)

/-- Every first-order variable in `shiftVars k p` is `>= k`. -/
theorem allFGe_shiftVars {Sigma Gamma : Type} (k : Nat) :
    forall p : MSOFormula Sigma Gamma, AllFGe k (shiftVars k p)
  | .lab _ _ => Nat.le_add_left k _
  | .edge _ _ _ => And.intro (Nat.le_add_left k _) (Nat.le_add_left k _)
  | .mem _ _ => Nat.le_add_left k _
  | .neg p => allFGe_shiftVars k p
  | .disj p q => And.intro (allFGe_shiftVars k p) (allFGe_shiftVars k q)
  | .exNode _ p => And.intro (Nat.le_add_left k _) (allFGe_shiftVars k p)
  | .exSet _ p => allFGe_shiftVars k p

/-- Free first-order variables of `shiftVars k p` are shifted images of `FreeF p`. -/
theorem freeF_shiftVars {Sigma Gamma : Type} (k : Nat) :
    forall (p : MSOFormula Sigma Gamma) (z : FVar),
      Membership.mem (FreeF (shiftVars k p)) z -> exists w, Membership.mem (FreeF p) w /\ z = w + k
  | .lab _ x, z, hz => by
      simp only [shiftVars, FreeF, List.mem_singleton] at hz
      exact Exists.intro x (And.intro List.mem_cons_self hz)
  | .edge _ x y, z, hz => by
      simp only [shiftVars, FreeF, List.mem_cons, List.not_mem_nil, or_false] at hz
      cases hz with
      | inl hx => exact Exists.intro x (And.intro List.mem_cons_self hx)
      | inr hy => exact Exists.intro y (And.intro (List.mem_cons_of_mem x List.mem_cons_self) hy)
  | .mem x _, z, hz => by
      simp only [shiftVars, FreeF, List.mem_singleton] at hz
      exact Exists.intro x (And.intro List.mem_cons_self hz)
  | .neg p, z, hz => freeF_shiftVars k p z hz
  | .disj p q, z, hz => by
      simp only [shiftVars, FreeF, List.mem_append] at hz
      cases hz with
      | inl hp =>
          cases freeF_shiftVars k p z hp with
          | intro w hw => exact Exists.intro w (And.intro (List.mem_append_left _ hw.1) hw.2)
      | inr hq =>
          cases freeF_shiftVars k q z hq with
          | intro w hw => exact Exists.intro w (And.intro (List.mem_append_right _ hw.1) hw.2)
  | .exNode x p, z, hz => by
      simp only [shiftVars, FreeF, List.mem_filter] at hz
      cases freeF_shiftVars k p z hz.1 with
      | intro w hw =>
          have hne : w != x := by
            apply bne_iff_ne.mpr
            intro heq
            apply bne_iff_ne.mp hz.2
            rw [hw.2, heq]
          exact Exists.intro w (And.intro (List.mem_filter.mpr (And.intro hw.1 hne)) hw.2)
  | .exSet _ p, z, hz => freeF_shiftVars k p z hz

/-- Free second-order variables are invariant under `shiftVars`. -/
theorem freeS_shiftVars {Sigma Gamma : Type} (k : Nat) :
    forall p : MSOFormula Sigma Gamma, FreeS (shiftVars k p) = FreeS p
  | .lab _ _ => rfl
  | .edge _ _ _ => rfl
  | .mem _ _ => rfl
  | .neg p => freeS_shiftVars k p
  | .disj p q => by simp only [shiftVars, FreeS, freeS_shiftVars k p, freeS_shiftVars k q]
  | .exNode _ p => freeS_shiftVars k p
  | .exSet X p => by simp only [shiftVars, FreeS, freeS_shiftVars k p]

/-- Closedness is preserved by `shiftVars`. -/
theorem closed_shiftVars {Sigma Gamma : Type} (k : Nat) {p : MSOFormula Sigma Gamma}
    (hcl : Closed p) : Closed (shiftVars k p) := by
  refine And.intro ?_ (by rw [freeS_shiftVars k p]; exact hcl.2)
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro z hz
  cases freeF_shiftVars k p z hz with
  | intro w hw => rw [hcl.1] at hw; exact nomatch hw.1

/-- Evaluation lemma for `shiftVars`. -/
theorem eval_shiftVars_iff {Sigma Gamma : Type} {g : FinGraph Sigma Gamma} (k : Nat) :
    forall (p : MSOFormula Sigma Gamma) (rho : Valuation g),
      eval g rho (shiftVars k p) <->
        eval g { fn := fun z => rho.fn (z + k), fs := rho.fs } p := by
  intro p
  induction p with
  | lab _ _ => intro rho; exact Iff.rfl
  | edge _ _ _ => intro rho; exact Iff.rfl
  | mem _ _ => intro rho; exact Iff.rfl
  | neg p ih => intro rho; simp only [shiftVars, eval]; exact not_congr (ih rho)
  | disj p q ihp ihq => intro rho; simp only [shiftVars, eval]; exact or_congr (ihp rho) (ihq rho)
  | exNode x p ih =>
      intro rho
      simp only [shiftVars, eval]
      refine exists_congr (fun u => ?_)
      refine (ih (rho.updN (x + k) u)).trans ?_
      have heq : { fn := fun z => (rho.updN (x + k) u).fn (z + k), fs := (rho.updN (x + k) u).fs } =
          ({ fn := fun z => rho.fn (z + k), fs := rho.fs } : Valuation g).updN x u := by
        apply valuation_ext
        . funext z
          simp only [Valuation.updN]
          by_cases hzx : z = x
          . subst hzx; simp only [ite_true]
          . have hne : Not (z + k = x + k) := fun h => hzx (Nat.add_right_cancel h)
            simp only [hzx, hne, ite_false]
        . rfl
      rw [heq]
  | exSet X p ih =>
      intro rho
      simp only [shiftVars, eval]
      refine exists_congr (fun S => ?_)
      exact ih (rho.updS X S)

/-- Closed evaluation invariance for `shiftVars`. -/
theorem evalClosed_shiftVars_iff {Sigma Gamma : Type} {g : FinGraph Sigma Gamma} (k : Nat)
    {p : MSOFormula Sigma Gamma} (hcl : Closed p) :
    evalClosed (shiftVars k p) g <-> evalClosed p g := by
  dsimp only [evalClosed]
  refine (eval_shiftVars_iff k p (defaultValuation g)).trans ?_
  refine eval_congr_free p (fun z hz => by rw [hcl.1] at hz; exact nomatch hz)
    (fun Z _ _ => Iff.rfl)

/-- Capture-free first-order variable substitution avoiding variables `< k` via `if w = z then z else f w`. -/
def substFMap {Sigma Gamma : Type} (f : FVar -> FVar) :
    MSOFormula Sigma Gamma -> MSOFormula Sigma Gamma
  | .lab s z => .lab s (f z)
  | .edge c z1 z2 => .edge c (f z1) (f z2)
  | .mem z X => .mem (f z) X
  | .neg p => .neg (substFMap f p)
  | .disj p q => .disj (substFMap f p) (substFMap f q)
  | .exNode z p => .exNode z (substFMap (fun w => if w = z then z else f w) p)
  | .exSet X p => .exSet X (substFMap f p)

/-- Second-order free variables are invariant under `substFMap`. -/
theorem freeS_substFMap {Sigma Gamma : Type} :
    forall (p : MSOFormula Sigma Gamma) (f : FVar -> FVar), FreeS (substFMap f p) = FreeS p
  | .lab _ _, _ => rfl
  | .edge _ _ _, _ => rfl
  | .mem _ _, _ => rfl
  | .neg p, f => freeS_substFMap p f
  | .disj p q, f => by simp only [substFMap, FreeS, freeS_substFMap p f, freeS_substFMap q f]
  | .exNode _ p, f => freeS_substFMap p _
  | .exSet X p, f => by simp only [substFMap, FreeS, freeS_substFMap p f]

/-- First-order free variables of `substFMap f p` are `f`-images of `FreeF p`. -/
theorem freeF_substFMap {Sigma Gamma : Type} :
    forall (p : MSOFormula Sigma Gamma) (f : FVar -> FVar) (y : FVar),
      Membership.mem (FreeF (substFMap f p)) y ->
      exists z, Membership.mem (FreeF p) z /\ y = f z
  | .lab _ x, f, y, hy => by
      simp only [substFMap, FreeF, List.mem_singleton] at hy
      exact Exists.intro x (And.intro List.mem_cons_self hy)
  | .edge _ x1 x2, f, y, hy => by
      simp only [substFMap, FreeF, List.mem_cons, List.not_mem_nil, or_false] at hy
      cases hy with
      | inl h1 => exact Exists.intro x1 (And.intro List.mem_cons_self h1)
      | inr h2 => exact Exists.intro x2 (And.intro (List.mem_cons_of_mem x1 List.mem_cons_self) h2)
  | .mem x _, f, y, hy => by
      simp only [substFMap, FreeF, List.mem_singleton] at hy
      exact Exists.intro x (And.intro List.mem_cons_self hy)
  | .neg p, f, y, hy => freeF_substFMap p f y hy
  | .disj p q, f, y, hy => by
      simp only [substFMap, FreeF, List.mem_append] at hy
      cases hy with
      | inl hp =>
          cases freeF_substFMap p f y hp with
          | intro z hz => exact Exists.intro z (And.intro (List.mem_append_left _ hz.1) hz.2)
      | inr hq =>
          cases freeF_substFMap q f y hq with
          | intro z hz => exact Exists.intro z (And.intro (List.mem_append_right _ hz.1) hz.2)
  | .exNode x p, f, y, hy => by
      simp only [substFMap, FreeF, List.mem_filter] at hy
      cases freeF_substFMap p (fun w => if w = x then x else f w) y hy.1 with
      | intro z hz =>
          by_cases hzx : z = x
          . subst hzx; simp only [ite_true] at hz
            exfalso; exact bne_iff_ne.mp hy.2 hz.2
          . simp only [hzx, ite_false] at hz
            exact Exists.intro z (And.intro (List.mem_filter.mpr (And.intro hz.1 (bne_iff_ne.mpr hzx))) hz.2)
  | .exSet _ p, f, y, hy => freeF_substFMap p f y hy

/-- Capture-free evaluation theorem for `substFMap` when `BoundLt k p` and `forall w, f w = w \/ k <= f w`. -/
theorem substFMap_eval_iff {Sigma Gamma : Type} {g : FinGraph Sigma Gamma} (k : Nat)
    (p : MSOFormula Sigma Gamma) :
    forall (f : FVar -> FVar) (rho : Valuation g),
      BoundLt k p ->
      (forall w, f w = w \/ k <= f w) ->
      (eval g rho (substFMap f p) <-> eval g { fn := fun w => rho.fn (f w), fs := rho.fs } p) := by
  induction p with
  | lab _ _ => intro f rho _ _; exact Iff.rfl
  | edge _ _ _ => intro f rho _ _; exact Iff.rfl
  | mem _ _ => intro f rho _ _; exact Iff.rfl
  | neg p ih =>
      intro f rho hlt hf
      simp only [substFMap, eval]
      exact not_congr (ih f rho hlt hf)
  | disj p q ihp ihq =>
      intro f rho hlt hf
      simp only [substFMap, eval]
      exact or_congr (ihp f rho hlt.1 hf) (ihq f rho hlt.2 hf)
  | exNode z p ih =>
      intro f rho hlt hf
      have hz_lt : z < k := hlt.1
      have hp_lt : BoundLt k p := hlt.2
      let f' : FVar -> FVar := fun w => if w = z then z else f w
      have hf' : forall w, f' w = w \/ k <= f' w := by
        intro w
        dsimp only [f']
        by_cases hwz : w = z
        . subst hwz; exact Or.inl (by simp)
        . simp only [hwz, ite_false]; exact hf w
      simp only [substFMap, eval]
      refine exists_congr (fun u => ?_)
      refine (ih f' (rho.updN z u) hp_lt hf').trans ?_
      have heq : { fn := fun w => (rho.updN z u).fn (f' w), fs := (rho.updN z u).fs } =
          ({ fn := fun w => rho.fn (f w), fs := rho.fs } : Valuation g).updN z u := by
        apply valuation_ext
        . funext w
          simp only [Valuation.updN, f']
          by_cases hwz : w = z
          . subst hwz; simp only [ite_true]
          . have hfz : Not (f w = z) := by
              cases hf w with
              | inl hfw => rw [hfw]; exact hwz
              | inr hk => exact fun h => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hk (by rw [h]; exact hz_lt))
            simp only [hwz, hfz, ite_false]
        . rfl
      rw [heq]
  | exSet X p ih =>
      intro f rho hlt hf
      simp only [substFMap, eval]
      refine exists_congr (fun S => ?_)
      exact ih f (rho.updS X S) hlt hf

/-- Parameter-free noncopying MSO graph transduction from `(SigmaIn, GammaIn)` to `(SigmaOut, GammaOut)`. -/
structure SimpleNoncopyingTransducer (SigmaIn GammaIn SigmaOut GammaOut : Type) where
  -- Finite input node-label alphabet.
  finSigmaIn : FinAlpha SigmaIn
  -- Decidable input node-label equality.
  decSigmaIn : DecidableEq SigmaIn
  -- Finite input edge-label alphabet.
  finGammaIn : FinAlpha GammaIn
  -- Decidable input edge-label equality.
  decGammaIn : DecidableEq GammaIn
  -- Finite output node-label alphabet.
  finSigmaOut : FinAlpha SigmaOut
  -- Decidable output node-label equality.
  decSigmaOut : DecidableEq SigmaOut
  -- Finite output edge-label alphabet.
  finGammaOut : FinAlpha GammaOut
  -- Decidable output edge-label equality.
  decGammaOut : DecidableEq GammaOut
  -- Domain precondition sentence `chi` on the input graph.
  chi : MSOFormula SigmaIn GammaIn
  -- `chi` is closed.
  chi_closed : Closed chi
  -- Output node-domain formula `dom(0)`.
  dom : MSOFormula SigmaIn GammaIn
  -- Only `0` is free in `dom`.
  dom_freeF : forall z, Membership.mem (FreeF dom) z -> z = 0
  -- No free set variables in `dom`.
  dom_freeS : FreeS dom = []
  -- Output edge formula `phi_c(0, 1)` for `c : GammaOut`.
  phi : GammaOut -> MSOFormula SigmaIn GammaIn
  -- Only `0, 1` are free in `phi c`.
  phi_freeF : forall c z, Membership.mem (FreeF (phi c)) z -> z = 0 \/ z = 1
  -- No free set variables in `phi c`.
  phi_freeS : forall c, FreeS (phi c) = []
  -- Output node-label formula `psi_s(0)` for `s : SigmaOut`.
  psi : SigmaOut -> MSOFormula SigmaIn GammaIn
  -- Only `0` is free in `psi s`.
  psi_freeF : forall s z, Membership.mem (FreeF (psi s)) z -> z = 0
  -- No free set variables in `psi s`.
  psi_freeS : forall s, FreeS (psi s) = []

/-- Strict upper bound on all first-order variables in `T.dom`, `T.phi`, and `T.psi`. -/
def SimpleNoncopyingTransducer.varBound {SigmaIn GammaIn SigmaOut GammaOut : Type}
    (T : SimpleNoncopyingTransducer SigmaIn GammaIn SigmaOut GammaOut) : Nat :=
  letI := T.finSigmaOut
  letI := T.finGammaOut
  let mPhi := maxListNat (FinAlpha.univ : List GammaOut) (fun c => maxAllF (T.phi c))
  let mPsi := maxListNat (FinAlpha.univ : List SigmaOut) (fun s => maxAllF (T.psi s))
  max 2 (max (maxAllF T.dom) (max mPhi mPsi) + 1)

/-- Strict positivity `1 <= T.varBound`. -/
theorem SimpleNoncopyingTransducer.varBound_pos {SigmaIn GammaIn SigmaOut GammaOut : Type}
    (T : SimpleNoncopyingTransducer SigmaIn GammaIn SigmaOut GammaOut) : 1 <= T.varBound := by
  dsimp only [SimpleNoncopyingTransducer.varBound]
  omega

/-- All bound first-order variables in `T.dom` lie below `T.varBound`. -/
theorem SimpleNoncopyingTransducer.dom_boundLt {SigmaIn GammaIn SigmaOut GammaOut : Type}
    (T : SimpleNoncopyingTransducer SigmaIn GammaIn SigmaOut GammaOut) :
    BoundLt T.varBound T.dom := by
  apply boundLt_of_maxAllF_lt
  dsimp only [SimpleNoncopyingTransducer.varBound]
  omega

/-- All bound first-order variables in `T.phi c` lie below `T.varBound`. -/
theorem SimpleNoncopyingTransducer.phi_boundLt {SigmaIn GammaIn SigmaOut GammaOut : Type}
    (T : SimpleNoncopyingTransducer SigmaIn GammaIn SigmaOut GammaOut) (c : GammaOut) :
    BoundLt T.varBound (T.phi c) := by
  apply boundLt_of_maxAllF_lt
  letI := T.finGammaOut
  have h1 := mem_le_maxListNat (f := fun c => maxAllF (T.phi c)) (FinAlpha.mem_univ c)
  dsimp only [SimpleNoncopyingTransducer.varBound]
  omega

/-- All bound first-order variables in `T.psi s` lie below `T.varBound`. -/
theorem SimpleNoncopyingTransducer.psi_boundLt {SigmaIn GammaIn SigmaOut GammaOut : Type}
    (T : SimpleNoncopyingTransducer SigmaIn GammaIn SigmaOut GammaOut) (s : SigmaOut) :
    BoundLt T.varBound (T.psi s) := by
  apply boundLt_of_maxAllF_lt
  letI := T.finSigmaOut
  have h1 := mem_le_maxListNat (f := fun s => maxAllF (T.psi s)) (FinAlpha.mem_univ s)
  dsimp only [SimpleNoncopyingTransducer.varBound]
  omega

/-- Semantic well-formedness of a `SimpleNoncopyingTransducer` on `L(T.chi)`. -/
def SimpleWellFormed {SigmaIn GammaIn SigmaOut GammaOut : Type}
    (T : SimpleNoncopyingTransducer SigmaIn GammaIn SigmaOut GammaOut) : Prop :=
  forall g : FinGraph SigmaIn GammaIn, evalClosed T.chi g ->
    (exists x : g.V, eval g ((defaultValuation g).updN 0 x) T.dom) /\
    (forall x : g.V, eval g ((defaultValuation g).updN 0 x) T.dom ->
      exists s : SigmaOut, eval g ((defaultValuation g).updN 0 x) (T.psi s) /\
        forall s' : SigmaOut, eval g ((defaultValuation g).updN 0 x) (T.psi s') -> s' = s) /\
    (forall c (x y : g.V), eval g (((defaultValuation g).updN 0 x).updN 1 y) (T.phi c) ->
      Not (x = y) /\
      eval g ((defaultValuation g).updN 0 x) T.dom /\
      eval g ((defaultValuation g).updN 0 y) T.dom)

/-- Output `FinGraph SigmaOut GammaOut` produced by well-formed `T` on input `g` satisfying `T.chi`. -/
noncomputable def SimpleNoncopyingTransducer.outGraph {SigmaIn GammaIn SigmaOut GammaOut : Type}
    (T : SimpleNoncopyingTransducer SigmaIn GammaIn SigmaOut GammaOut)
    (hwf : SimpleWellFormed T) (g : FinGraph SigmaIn GammaIn) (hchi : evalClosed T.chi g) :
    FinGraph SigmaOut GammaOut where
  V := { x : g.V // eval g ((defaultValuation g).updN 0 x) T.dom }
  finV := g.finV.subtype (fun x => eval g ((defaultValuation g).updN 0 x) T.dom) (hwf g hchi).1
  edge u c v := eval g (((defaultValuation g).updN 0 u.1).updN 1 v.1) (T.phi c)
  loopless u c he := ((hwf g hchi).2.2 c u.1 u.1 he).1 rfl
  label u := Classical.choose ((hwf g hchi).2.1 u.1 u.2)

/-- Characterization of output labels for `SimpleNoncopyingTransducer.outGraph`. -/
theorem simpleTransducer_outGraph_label_iff {SigmaIn GammaIn SigmaOut GammaOut : Type}
    (T : SimpleNoncopyingTransducer SigmaIn GammaIn SigmaOut GammaOut)
    (hwf : SimpleWellFormed T) (g : FinGraph SigmaIn GammaIn) (hchi : evalClosed T.chi g)
    (u : (T.outGraph hwf g hchi).V) (s : SigmaOut) :
    (T.outGraph hwf g hchi).label u = s <->
      eval g ((defaultValuation g).updN 0 u.1) (T.psi s) := by
  have hspec := Classical.choose_spec ((hwf g hchi).2.1 u.1 u.2)
  change Classical.choose ((hwf g hchi).2.1 u.1 u.2) = s <-> _
  constructor
  . intro h; rw [<- h]; exact hspec.1
  . intro hev; exact (hspec.2 s hev).symm

/-- Inner backtranslation on shifted output formulas (all output variables `>= T.varBound`). -/
def backCore {SigmaIn GammaIn SigmaOut GammaOut : Type}
    (T : SimpleNoncopyingTransducer SigmaIn GammaIn SigmaOut GammaOut) :
    MSOFormula SigmaOut GammaOut -> MSOFormula SigmaIn GammaIn
  | .lab s x => substFMap (fun _ => x) (T.psi s)
  | .edge c x y => substFMap (fun z => if z = 0 then x else y) (T.phi c)
  | .mem x X => .mem x X
  | .neg p => .neg (backCore T p)
  | .disj p q => .disj (backCore T p) (backCore T q)
  | .exNode x p => .exNode x (conj (substFMap (fun _ => x) T.dom) (backCore T p))
  | .exSet X p => .exSet X (conj (allNode 0 (imp (.mem 0 X) T.dom)) (backCore T p))

/-- Syntactic backtranslation formula `back(T, alpha)` (`CE12 Cor 7.12`). -/
def back {SigmaIn GammaIn SigmaOut GammaOut : Type}
    (T : SimpleNoncopyingTransducer SigmaIn GammaIn SigmaOut GammaOut)
    (alpha : MSOFormula SigmaOut GammaOut) : MSOFormula SigmaIn GammaIn :=
  conj T.chi (backCore T (shiftVars T.varBound alpha))

/-- Free first-order variables of `backCore T p` are free in `p`. -/
theorem freeF_backCore {SigmaIn GammaIn SigmaOut GammaOut : Type}
    (T : SimpleNoncopyingTransducer SigmaIn GammaIn SigmaOut GammaOut) :
    forall (p : MSOFormula SigmaOut GammaOut) (z : FVar),
      Membership.mem (FreeF (backCore T p)) z -> Membership.mem (FreeF p) z
  | .lab s x, z, hz => by
      cases freeF_substFMap (T.psi s) (fun _ => x) z hz with
      | intro _ h => rw [h.2]; exact List.mem_cons_self
  | .edge c x y, z, hz => by
      cases freeF_substFMap (T.phi c) (fun w => if w = 0 then x else y) z hz with
      | intro w hw =>
          by_cases hw0 : w = 0
          . simp only [hw0, ite_true] at hw; rw [hw.2]; exact List.mem_cons_self
          . simp only [hw0, ite_false] at hw; rw [hw.2]
            exact List.mem_cons_of_mem x List.mem_cons_self
  | .mem _ _, _, hz => hz
  | .neg p, z, hz => freeF_backCore T p z hz
  | .disj p q, z, hz => by
      simp only [backCore, FreeF, List.mem_append] at hz
      cases hz with
      | inl hp => exact List.mem_append_left _ (freeF_backCore T p z hp)
      | inr hq => exact List.mem_append_right _ (freeF_backCore T q z hq)
  | .exNode x p, z, hz => by
      simp only [backCore, FreeF, List.mem_filter, mem_freeF_conj] at hz
      have hne : z != x := hz.2
      cases hz.1 with
      | inl hdom =>
          cases freeF_substFMap T.dom (fun _ => x) z hdom with
          | intro _ hw => exfalso; exact bne_iff_ne.mp hne hw.2
      | inr hp => exact List.mem_filter.mpr (And.intro (freeF_backCore T p z hp) hne)
  | .exSet _ p, z, hz => by
      simp only [backCore, FreeF, mem_freeF_conj] at hz
      cases hz with
      | inl hdom =>
          have h1 := mem_freeF_allNode.mp hdom
          cases mem_freeF_imp.mp h1.1 with
          | inl hm =>
              simp only [FreeF, List.mem_singleton] at hm
              subst hm; simp at h1
          | inr hd =>
              have hz0 := T.dom_freeF z hd
              subst hz0; simp at h1
      | inr hp => exact freeF_backCore T p z hp

/-- Free set variables of `backCore T p` are free in `p`. -/
theorem freeS_backCore {SigmaIn GammaIn SigmaOut GammaOut : Type}
    (T : SimpleNoncopyingTransducer SigmaIn GammaIn SigmaOut GammaOut) :
    forall (p : MSOFormula SigmaOut GammaOut) (Z : SVar),
      Membership.mem (FreeS (backCore T p)) Z -> Membership.mem (FreeS p) Z
  | .lab s _, Z, hZ => by
      dsimp only [backCore] at hZ; rw [freeS_substFMap, T.psi_freeS s] at hZ; exact nomatch hZ
  | .edge c _ _, Z, hZ => by
      dsimp only [backCore] at hZ; rw [freeS_substFMap, T.phi_freeS c] at hZ; exact nomatch hZ
  | .mem _ _, _, hZ => hZ
  | .neg p, Z, hZ => freeS_backCore T p Z hZ
  | .disj p q, Z, hZ => by
      simp only [backCore, FreeS, List.mem_append] at hZ
      cases hZ with
      | inl hp => exact List.mem_append_left _ (freeS_backCore T p Z hp)
      | inr hq => exact List.mem_append_right _ (freeS_backCore T q Z hq)
  | .exNode _ p, Z, hZ => by
      simp only [backCore, FreeS, mem_freeS_conj, freeS_substFMap, T.dom_freeS,
        List.not_mem_nil, false_or] at hZ
      exact freeS_backCore T p Z hZ
  | .exSet X p, Z, hZ => by
      simp only [backCore, FreeS, List.mem_filter, mem_freeS_conj] at hZ
      have hne : Z != X := hZ.2
      cases hZ.1 with
      | inl hdom =>
          simp only [mem_freeS_allNode, mem_freeS_imp, FreeS, T.dom_freeS,
            List.mem_singleton, List.not_mem_nil, or_false] at hdom
          subst hdom; simp at hne
      | inr hp => exact List.mem_filter.mpr (And.intro (freeS_backCore T p Z hp) hne)

/-- `back T alpha` is closed whenever `alpha` is closed. -/
theorem closed_back {SigmaIn GammaIn SigmaOut GammaOut : Type}
    (T : SimpleNoncopyingTransducer SigmaIn GammaIn SigmaOut GammaOut)
    {alpha : MSOFormula SigmaOut GammaOut} (hcl : Closed alpha) :
    Closed (back T alpha) := by
  have hsh := closed_shiftVars T.varBound hcl
  refine And.intro ?_ ?_
  . apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    simp only [back, mem_freeF_conj] at hz
    cases hz with
    | inl h1 => rw [T.chi_closed.1] at h1; exact nomatch h1
    | inr h2 =>
        have h3 := freeF_backCore T _ z h2
        rw [hsh.1] at h3; exact nomatch h3
  . apply List.eq_nil_iff_forall_not_mem.mpr
    intro Z hZ
    simp only [back, mem_freeS_conj] at hZ
    cases hZ with
    | inl h1 => rw [T.chi_closed.2] at h1; exact nomatch h1
    | inr h2 =>
        have h3 := freeS_backCore T _ Z h2
        rw [hsh.2] at h3; exact nomatch h3

private theorem dom_eval_congr {SigmaIn GammaIn SigmaOut GammaOut : Type}
    (T : SimpleNoncopyingTransducer SigmaIn GammaIn SigmaOut GammaOut)
    {g : FinGraph SigmaIn GammaIn} (rho1 rho2 : Valuation g) (h0 : rho1.fn 0 = rho2.fn 0) :
    eval g rho1 T.dom <-> eval g rho2 T.dom :=
  eval_congr_free T.dom
    (fun z hz => by have hz0 := T.dom_freeF z hz; subst hz0; exact h0)
    (fun Z hZ => by rw [T.dom_freeS] at hZ; exact nomatch hZ)

private theorem phi_eval_congr {SigmaIn GammaIn SigmaOut GammaOut : Type}
    (T : SimpleNoncopyingTransducer SigmaIn GammaIn SigmaOut GammaOut) (c : GammaOut)
    {g : FinGraph SigmaIn GammaIn} (rho1 rho2 : Valuation g)
    (h0 : rho1.fn 0 = rho2.fn 0) (h1 : rho1.fn 1 = rho2.fn 1) :
    eval g rho1 (T.phi c) <-> eval g rho2 (T.phi c) :=
  eval_congr_free (T.phi c)
    (fun z hz => by rcases T.phi_freeF c z hz with rfl | rfl <;> assumption)
    (fun Z hZ => by rw [T.phi_freeS c] at hZ; exact nomatch hZ)

private theorem psi_eval_congr {SigmaIn GammaIn SigmaOut GammaOut : Type}
    (T : SimpleNoncopyingTransducer SigmaIn GammaIn SigmaOut GammaOut) (s : SigmaOut)
    {g : FinGraph SigmaIn GammaIn} (rho1 rho2 : Valuation g) (h0 : rho1.fn 0 = rho2.fn 0) :
    eval g rho1 (T.psi s) <-> eval g rho2 (T.psi s) :=
  eval_congr_free (T.psi s)
    (fun z hz => by have hz0 := T.psi_freeF s z hz; subst hz0; exact h0)
    (fun Z hZ => by rw [T.psi_freeS s] at hZ; exact nomatch hZ)

private theorem backCore_eval_iff {SigmaIn GammaIn SigmaOut GammaOut : Type}
    (T : SimpleNoncopyingTransducer SigmaIn GammaIn SigmaOut GammaOut)
    (hwf : SimpleWellFormed T) (g : FinGraph SigmaIn GammaIn) (hchi : evalClosed T.chi g)
    (p : MSOFormula SigmaOut GammaOut) :
    forall (rhoIn : Valuation g) (rhoOut : Valuation (T.outGraph hwf g hchi)),
      AllFGe T.varBound p ->
      (forall x, Membership.mem (FreeF p) x -> rhoIn.fn x = (rhoOut.fn x).1) ->
      (forall X, Membership.mem (FreeS p) X ->
        (forall u, rhoIn.fs X u -> eval g ((defaultValuation g).updN 0 u) T.dom) /\
        (forall v : (T.outGraph hwf g hchi).V, rhoIn.fs X v.1 <-> rhoOut.fs X v)) ->
      (eval g rhoIn (backCore T p) <-> eval (T.outGraph hwf g hchi) rhoOut p) := by
  induction p with
  | lab s x =>
      intro rhoIn rhoOut hge hfn _
      have hx_ge : T.varBound <= x := hge
      have hs := substFMap_eval_iff T.varBound (T.psi s) (fun _ => x) rhoIn
        (T.psi_boundLt s) (fun _ => Or.inr hx_ge)
      have hc : eval g { fn := fun _ => rhoIn.fn x, fs := rhoIn.fs } (T.psi s) <->
          eval g ((defaultValuation g).updN 0 (rhoOut.fn x).1) (T.psi s) :=
        psi_eval_congr T s _ _ (by simp only [Valuation.updN, ite_true]; exact hfn x List.mem_cons_self)
      dsimp only [backCore, eval]
      exact hs.trans (hc.trans (simpleTransducer_outGraph_label_iff T hwf g hchi (rhoOut.fn x) s).symm)
  | edge c x y =>
      intro rhoIn rhoOut hge hfn _
      have hx_ge : T.varBound <= x := hge.1
      have hy_ge : T.varBound <= y := hge.2
      have hf : forall w, (if w = 0 then x else y) = w \/ T.varBound <= (if w = 0 then x else y) := by
        intro w; by_cases hw : w = 0 <;> simp only [hw, ite_true, ite_false]
        . exact Or.inr hx_ge
        . exact Or.inr hy_ge
      have hs := substFMap_eval_iff T.varBound (T.phi c) (fun w => if w = 0 then x else y) rhoIn
        (T.phi_boundLt c) hf
      have hc : eval g { fn := fun w => rhoIn.fn (if w = 0 then x else y), fs := rhoIn.fs } (T.phi c) <->
          eval g (((defaultValuation g).updN 0 (rhoOut.fn x).1).updN 1 (rhoOut.fn y).1) (T.phi c) := by
        refine phi_eval_congr T c _ _ ?_ ?_
        . simp only [Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)), ite_false]
          exact hfn x List.mem_cons_self
        . simp only [Valuation.updN, ite_true, (by decide : Not ((1 : FVar) = 0)), ite_false]
          exact hfn y (List.mem_cons_of_mem x List.mem_cons_self)
      dsimp only [backCore, eval]
      exact hs.trans hc
  | mem x X =>
      intro rhoIn rhoOut _ hfn hfs
      dsimp only [backCore, eval]
      have hx := hfn x List.mem_cons_self
      have hX := (hfs X List.mem_cons_self).2 (rhoOut.fn x)
      rw [hx]; exact hX
  | neg p ih =>
      intro rhoIn rhoOut hge hfn hfs
      simp only [backCore, eval]
      exact not_congr (ih rhoIn rhoOut hge hfn hfs)
  | disj p q ihp ihq =>
      intro rhoIn rhoOut hge hfn hfs
      simp only [backCore, eval]
      exact or_congr
        (ihp rhoIn rhoOut hge.1 (fun x hx => hfn x (List.mem_append_left _ hx))
          (fun X hX => hfs X (List.mem_append_left _ hX)))
        (ihq rhoIn rhoOut hge.2 (fun x hx => hfn x (List.mem_append_right _ hx))
          (fun X hX => hfs X (List.mem_append_right _ hX)))
  | exNode x p ih =>
      intro rhoIn rhoOut hge hfn hfs
      have hx_ge : T.varBound <= x := hge.1
      have hp_ge : AllFGe T.varBound p := hge.2
      simp only [backCore, eval, eval_conj]
      constructor
      . intro hex
        cases hex with | intro u hu =>
        have hdom_ev := (substFMap_eval_iff T.varBound T.dom (fun _ => x) (rhoIn.updN x u)
          T.dom_boundLt (fun _ => Or.inr hx_ge)).mp hu.1
        have hdom : eval g ((defaultValuation g).updN 0 u) T.dom := by
          refine (dom_eval_congr T _ _ ?_).mp hdom_ev
          simp only [Valuation.updN, ite_true]
        let ux : (T.outGraph hwf g hchi).V := Subtype.mk u hdom
        refine Exists.intro ux ((ih (rhoIn.updN x u) (rhoOut.updN x ux) hp_ge ?_ ?_).mp hu.2)
        . intro z hz
          simp only [Valuation.updN]
          by_cases hzx : z = x
          . subst hzx; simp only [ite_true]; rfl
          . simp only [hzx, ite_false]
            exact hfn z (List.mem_filter.mpr (And.intro hz (bne_iff_ne.mpr hzx)))
        . intro Z hZ; simp only [Valuation.updN]; exact hfs Z hZ
      . intro hex
        cases hex with | intro ux hux =>
        refine Exists.intro ux.1 (And.intro ?_ ?_)
        . refine (substFMap_eval_iff T.varBound T.dom (fun _ => x) (rhoIn.updN x ux.1)
            T.dom_boundLt (fun _ => Or.inr hx_ge)).mpr ?_
          exact (dom_eval_congr T _ _ (by simp only [Valuation.updN, ite_true])).mpr ux.2
        . refine (ih (rhoIn.updN x ux.1) (rhoOut.updN x ux) hp_ge ?_ ?_).mpr hux
          . intro z hz
            simp only [Valuation.updN]
            by_cases hzx : z = x
            . subst hzx; simp only [ite_true]
            . simp only [hzx, ite_false]
              exact hfn z (List.mem_filter.mpr (And.intro hz (bne_iff_ne.mpr hzx)))
          . intro Z hZ; simp only [Valuation.updN]; exact hfs Z hZ
  | exSet X p ih =>
      intro rhoIn rhoOut hge hfn hfs
      simp only [backCore, eval, eval_conj, eval_allNode, eval_imp, Valuation.updN, Valuation.updS]
      constructor
      . intro hex
        cases hex with | intro S hS =>
        have hS_sub : forall u, S u -> eval g ((defaultValuation g).updN 0 u) T.dom := by
          intro u hu
          have h1 := hS.1 u (by simp only [ite_true]; exact hu)
          exact (dom_eval_congr T _ _ (by simp only [Valuation.updN, ite_true])).mp h1
        let S' : (T.outGraph hwf g hchi).V -> Prop := fun v => S v.1
        refine Exists.intro S' ((ih (rhoIn.updS X S) (rhoOut.updS X S') hge ?_ ?_).mp hS.2)
        . intro z hz; simp only [Valuation.updS]; exact hfn z hz
        . intro Z hZ
          simp only [Valuation.updS]
          by_cases hZX : Z = X
          . subst hZX; simp only [ite_true]
            exact And.intro hS_sub (fun v => Iff.rfl)
          . simp only [hZX, ite_false]
            exact hfs Z (List.mem_filter.mpr (And.intro hZ (bne_iff_ne.mpr hZX)))
      . intro hex
        cases hex with | intro S' hS' =>
        let S : g.V -> Prop := fun u => exists hu : eval g ((defaultValuation g).updN 0 u) T.dom,
          S' (Subtype.mk u hu)
        refine Exists.intro S (And.intro ?_ ?_)
        . intro u hu
          simp only [ite_true] at hu
          exact (dom_eval_congr T _ _ (by simp only [Valuation.updN, ite_true])).mpr hu.1
        . refine (ih (rhoIn.updS X S) (rhoOut.updS X S') hge ?_ ?_).mpr hS'
          . intro z hz; simp only [Valuation.updS]; exact hfn z hz
          . intro Z hZ
            simp only [Valuation.updS]
            by_cases hZX : Z = X
            . subst hZX; simp only [ite_true]
              refine And.intro (fun u hu => hu.1) (fun v => ?_)
              constructor
              . intro hv; exact hv.2
              . intro hv; exact Exists.intro v.2 hv
            . simp only [hZX, ite_false]
              exact hfs Z (List.mem_filter.mpr (And.intro hZ (bne_iff_ne.mpr hZX)))

/-- Main correctness theorem for `back(T, alpha)` (`CE12 Cor 7.12`). -/
theorem evalClosed_back_iff {SigmaIn GammaIn SigmaOut GammaOut : Type}
    (T : SimpleNoncopyingTransducer SigmaIn GammaIn SigmaOut GammaOut)
    (hwf : SimpleWellFormed T)
    (alpha : MSOFormula SigmaOut GammaOut) (hcl : Closed alpha)
    (g : FinGraph SigmaIn GammaIn) :
    evalClosed (back T alpha) g <->
      exists hchi : evalClosed T.chi g, evalClosed alpha (T.outGraph hwf g hchi) := by
  have hsh_cl := closed_shiftVars T.varBound hcl
  have hsh_ge := allFGe_shiftVars T.varBound alpha
  constructor
  . intro hev
    simp only [back, evalClosed, eval_conj] at hev
    have hchi : evalClosed T.chi g := hev.1
    refine Exists.intro hchi ?_
    refine (evalClosed_shiftVars_iff T.varBound hcl).mp ?_
    refine (backCore_eval_iff T hwf g hchi (shiftVars T.varBound alpha)
      (defaultValuation g) (defaultValuation (T.outGraph hwf g hchi)) hsh_ge
      (fun x hx => by rw [hsh_cl.1] at hx; exact nomatch hx)
      (fun X hX => by rw [hsh_cl.2] at hX; exact nomatch hX)).mp hev.2
  . intro hex
    cases hex with | intro hchi halpha =>
    simp only [back, evalClosed, eval_conj]
    refine And.intro hchi ?_
    have hsh := (evalClosed_shiftVars_iff T.varBound hcl).mpr halpha
    refine (backCore_eval_iff T hwf g hchi (shiftVars T.varBound alpha)
      (defaultValuation g) (defaultValuation (T.outGraph hwf g hchi)) hsh_ge
      (fun x hx => by rw [hsh_cl.1] at hx; exact nomatch hx)
      (fun X hX => by rw [hsh_cl.2] at hX; exact nomatch hX)).mpr hsh


end PNP.Engelfriet20
