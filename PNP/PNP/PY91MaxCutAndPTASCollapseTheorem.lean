/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PY91MaxSNPAndLReductionCore
import PNP.PY91ConstantApproxAndAPXCore
import PNP.PY91MaxSNPCompletenessTheorem
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Papadimitriou–Yannakakis Completeness Web Continuation, PTAS Equivalence, and Witnesses

Completes Theorem 3 and its corollaries from Papadimitriou and Yannakakis (1991,
`doi:10.1016/0022-0000(91)90023-x`; STOC '88, `doi:10.1145/62212.62233`):

1. **`MAX-2SAT` Completeness (`py91_max3sat_to_max2sat`, `py91_max2sat_is_maxSNP_complete`):**
   `(13, 1)` `L`-reduction via Garey–Johnson–Stockmeyer's 10-clause `7`-vs.-`6` gadget.
2. **`MAX-NAE-3SAT` Completeness (`py91_max2sat_to_maxNAE3sat`, `py91_maxNAE3sat_is_maxSNP_complete`):**
   `(1, 1)` `L`-reduction adding a global polarity variable and exploiting negation invariance.
3. **`MAX-CUT` Completeness (`py91_maxNAE3sat_to_maxCut`, `py91_maxCut_is_maxSNP_complete`):**
   `(38, 1)` `L`-reduction from `maxNAE3SAT` to simple-graph `maxCut`, filtering tautologically
   unsatisfiable all-equal NAE clauses, bounding `m' ≤ 2 * OPT_NAE` via single-bit flips, and
   using disjoint `K₃` + even/odd parity-path blocks (`edges.Nodup`).
4. **PTAS Equivalence (`py91_ptas_collapse`), Verified Witnesses, & Sharpness:**
   Proves that a `PTAS` for any of `max3SAT`, `max3SATB`, `max2SAT`, `maxNAE3SAT`, `maxCut`, or
   `maxISB` yields a `PTAS` for all of `MAX SNP`, packages concrete `7`-vs.-`6` / `C₄` / `K₃`
   witnesses, and establishes the `IS ↔ VertexCover` complement and `(α, β, c)` gap sharpness
   counterexamples.
-/

namespace PNP.PY91

open Classical in
private def unitLReduction {A B : MaxOptProblem}
    (f : A.Inst → B.Inst) (hf : PolyTime A.instCodec B.instCodec f)
    (g : A.Inst → B.Sol → A.Sol)
    (hg : PolyTime (codecProd A.instCodec B.solCodec) A.solCodec (fun p => g p.1 p.2))
    (embed : A.Inst → A.Sol → B.Sol)
    (h1 : ∀ x y, B.valid (f x) y = true → A.valid x (g x y) = true ∧ B.val (f x) y ≤ A.val x (g x y))
    (h2 : ∀ x z, A.valid x z = true → B.valid (f x) (embed x z) = true ∧ A.val x z ≤ B.val (f x) (embed x z)) :
    LReduction A B 1 1 where
  alpha_pos := one_pos; beta_pos := one_pos; f := f; f_poly := hf; g := g; g_poly := hg
  g_valid x y hy := (h1 x y hy).1
  opt_bound x := by
    rcases B.optVal_attained (f x) with ⟨y, hy, hye⟩; have ⟨hgv, hge⟩ := h1 x y hy
    have hle : B.optVal (f x) ≤ A.optVal x := le_trans (by rw [← hye]; exact hge) (A.val_le_optVal hgv)
    simp only [one_mul]; exact Nat.cast_le.mpr hle
  gap_bound x y hy := by
    rcases A.optVal_attained x with ⟨z, hz, hze⟩; have ⟨hev, hee⟩ := h2 x z hz
    have hle1 : A.optVal x ≤ B.optVal (f x) := le_trans (by rw [← hze]; exact hee) (B.val_le_optVal hev)
    have ⟨_, hge⟩ := h1 x y hy
    have h1r : (A.optVal x : Rat) ≤ (B.optVal (f x) : Rat) := Nat.cast_le.mpr hle1
    have h2r : (B.val (f x) y : Rat) ≤ (A.val x (g x y) : Rat) := Nat.cast_le.mpr hge
    linarith

private def fstPoly {α β : Type} (ca : ValCodec α) (cb : ValCodec β) :
    PolyTime (codecProd ca cb) ca Prod.fst := ⟨.fst, fun _ => rfl⟩

private def sndPoly {α β : Type} (ca : ValCodec α) (cb : ValCodec β) :
    PolyTime (codecProd ca cb) cb Prod.snd := ⟨.snd, fun _ => rfl⟩

private def polyTime_mkLit {γ : Type} {cg : ValCodec γ} {vFn : γ → Nat} {bFn : γ → Bool}
    (hv : PolyTime cg codecNat vFn) (hb : PolyTime cg codecBool bFn) :
    PolyTime cg codecLit (fun e => ⟨vFn e, bFn e⟩) :=
  let h := polyTime_pair hv hb; ⟨h.prog, fun e => h.spec e⟩

private def polyTime_mkClause2Pair {γ : Type} {cg : ValCodec γ} {l1Fn l2Fn : γ → Lit}
    (h1 : PolyTime cg codecLit l1Fn) (h2 : PolyTime cg codecLit l2Fn) :
    PolyTime cg codecClause2 (fun e => ⟨l1Fn e, l2Fn e⟩) :=
  let h := polyTime_pair h1 h2; ⟨h.prog, fun e => h.spec e⟩

private def polyTime_mkCNF3 {γ : Type} {cg : ValCodec γ} (C D : Nat)
    {nvFn : γ → Nat} {clsFn : γ → List Clause3}
    (wf : ∀ e, ∀ cl ∈ clsFn e, ∀ l ∈ cl.lits, l.var < nvFn e)
    (hnv : PolyTime cg codecNat nvFn) (hcls : PolyTime cg (codecList codecClause3) clsFn)
    (hb : ∀ e, nvFn e ≤ C * ((cg.encode e).size + 1) ^ D) :
    PolyTime cg codecCNF3Inst (fun e => ⟨nvFn e, clsFn e, wf e⟩) :=
  let h := polyTime_pair (polyTime_replicate (ca := codecBool) C D false hnv hb) hcls
  ⟨h.prog, fun e => by
    have hs := h.spec e
    have henc_u : (codecList codecBool).encode (List.replicate (nvFn e) false) =
        codecUnaryNat.encode (nvFn e) := by simp [codecList, codecUnaryNat, codecBool]
    dsimp only [codecProd] at hs; change h.prog.eval (cg.encode e) = _ at hs
    rw [henc_u] at hs; simpa [codecCNF3Inst, codecUnaryNatList] using hs⟩

private def polyTime_mkCNF2 {γ : Type} {cg : ValCodec γ} (C D : Nat)
    {nvFn : γ → Nat} {clsFn : γ → List Clause2}
    (wf : ∀ e, ∀ cl ∈ clsFn e, cl.l1.var < nvFn e ∧ cl.l2.var < nvFn e)
    (hnv : PolyTime cg codecNat nvFn) (hcls : PolyTime cg (codecList codecClause2) clsFn)
    (hb : ∀ e, nvFn e ≤ C * ((cg.encode e).size + 1) ^ D) :
    PolyTime cg codecCNF2Inst (fun e => ⟨nvFn e, clsFn e, wf e⟩) :=
  let h := polyTime_pair (polyTime_replicate (ca := codecBool) C D false hnv hb) hcls
  ⟨h.prog, fun e => by
    have hs := h.spec e
    have henc_u : (codecList codecBool).encode (List.replicate (nvFn e) false) =
        codecUnaryNat.encode (nvFn e) := by simp [codecList, codecUnaryNat, codecBool]
    dsimp only [codecProd] at hs; change h.prog.eval (cg.encode e) = _ at hs
    rw [henc_u] at hs; simpa [codecCNF2Inst, codecUnaryNatList] using hs⟩

private def polyTime_mkMultiGraph {γ : Type} {cg : ValCodec γ} (C D : Nat)
    {nvFn : γ → Nat} {edgesFn : γ → List (Nat × Nat)}
    (wf : ∀ e, ∀ p ∈ edgesFn e, p.1 < p.2 ∧ p.2 < nvFn e)
    (hnv : PolyTime cg codecNat nvFn) (hedges : PolyTime cg (codecList (codecProd codecNat codecNat)) edgesFn)
    (hb : ∀ e, nvFn e ≤ C * ((cg.encode e).size + 1) ^ D) :
    PolyTime cg codecMultiGraphInst (fun e => ⟨nvFn e, edgesFn e, wf e⟩) :=
  let h := polyTime_pair (polyTime_replicate (ca := codecBool) C D false hnv hb) hedges
  ⟨h.prog, fun e => by
    have hs := h.spec e
    have henc_u : (codecList codecBool).encode (List.replicate (nvFn e) false) =
        codecUnaryNat.encode (nvFn e) := by simp [codecList, codecUnaryNat, codecBool]
    dsimp only [codecProd] at hs; change h.prog.eval (cg.encode e) = _ at hs
    rw [henc_u] at hs; simpa [codecMultiGraphInst, codecUnaryNatList, codecProd] using hs⟩

private lemma list_map_range_sum (k : Nat) (g : Nat → Nat) :
    ((List.range k).map g).sum = ∑ i ∈ Finset.range k, g i := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, Finset.sum_range_succ, ih]

private lemma countP_flatMap_eq_sum {α β : Type} (xs : List α) (f : α → List β) (p : β → Bool) :
    (xs.flatMap f).countP p = (xs.map fun a => (f a).countP p).sum := by
  induction xs with | nil => simp | cons a t ih => simp [List.flatMap_cons, List.countP_append, ih]

private lemma list_map_eq_range_getD {α : Type} (xs : List α) (d : α) (f : α → Bool) :
    xs.countP f = ((Finset.range xs.length).filter fun i => f (xs.getD i d) = true).card := by
  have hcp : xs.countP f = ((List.range xs.length).map fun i => (f (xs.getD i d)).toNat).sum := by
    have hm : ∀ (ys : List α), ys.countP f = ((List.range ys.length).map fun i => (f (ys.getD i d)).toNat).sum :=
      fun ys => by
        induction ys with | nil => simp | cons a t ih =>
          simp only [List.countP_cons, List.length_cons, List.range_succ_eq_map, List.map_cons,
            List.sum_cons, List.getD_cons_zero]
          have hsh : List.map (fun i => Bool.toNat (f ((a :: t).getD i d)))
              (List.map Nat.succ (List.range t.length)) =
              List.map (fun i => Bool.toNat (f (t.getD i d))) (List.range t.length) := by rw [List.map_map]; rfl
          rw [hsh, ← ih]; cases f a <;> simp [Nat.add_comm]
    exact hm xs
  rw [hcp, list_map_range_sum, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_; cases f (xs.getD i d) <;> rfl

/-! ## Section 1 (3B): Garey–Johnson–Stockmeyer `MAX-3SAT ≤_L MAX-2SAT` (`7` vs. `6`) -/

private def litFlip (l : Lit) : Lit := ⟨l.var, !l.neg⟩

private lemma litFlip_eval (l : Lit) (a : List Bool) : (litFlip l).eval a = !(l.eval a) := by
  dsimp only [Lit.eval, litFlip]; cases a.getD l.var false <;> cases l.neg <;> rfl

private def polyTime_litFlip {γ : Type} {cg : ValCodec γ} {f : γ → Lit} (hf : PolyTime cg codecLit f) :
    PolyTime cg codecLit (fun e => litFlip (f e)) :=
  polyTime_mkLit (polyTime_comp litVarPoly hf) (polyTime_boolNot (polyTime_comp litNegPoly hf))

/-- Garey–Johnson–Stockmeyer 10-clause `MAX-2SAT` gadget for literals `l1, l2, l3` and `z`. -/
def gjs10 (l1 l2 l3 z : Lit) : List Clause2 :=
  [⟨l1, l1⟩, ⟨l2, l2⟩, ⟨l3, l3⟩, ⟨z, z⟩, ⟨litFlip l1, litFlip l2⟩, ⟨litFlip l1, litFlip l3⟩,
   ⟨litFlip l2, litFlip l3⟩, ⟨l1, litFlip z⟩, ⟨l2, litFlip z⟩, ⟨l3, litFlip z⟩]

private lemma gjs10_bool_table (b1 b2 b3 bz : Bool) :
    ((b1 || b1).toNat + (b2 || b2).toNat + (b3 || b3).toNat + (bz || bz).toNat +
      (!b1 || !b2).toNat + (!b1 || !b3).toNat + (!b2 || !b3).toNat +
      (b1 || !bz).toNat + (b2 || !bz).toNat + (b3 || !bz).toNat ≤
        if b1 || b2 || b3 then 7 else 6) ∧
    (bz = (b1 && b2 && b3) →
      ((b1 || b1).toNat + (b2 || b2).toNat + (b3 || b3).toNat + (bz || bz).toNat +
        (!b1 || !b2).toNat + (!b1 || !b3).toNat + (!b2 || !b3).toNat +
        (b1 || !bz).toNat + (b2 || !bz).toNat + (b3 || !bz).toNat =
          if b1 || b2 || b3 then 7 else 6)) := by
  constructor <;> [skip; (intro h; subst h)] <;>
    cases b1 <;> cases b2 <;> cases b3 <;> first | decide | (cases bz <;> decide)

private lemma gjs10_bounds (l1 l2 l3 z : Lit) (a : List Bool) :
    (gjs10 l1 l2 l3 z).countP (Clause2.eval a) ≤ (if l1.eval a || l2.eval a || l3.eval a then 7 else 6) ∧
      (z.eval a = (l1.eval a && l2.eval a && l3.eval a) →
        (gjs10 l1 l2 l3 z).countP (Clause2.eval a) = if l1.eval a || l2.eval a || l3.eval a then 7 else 6) := by
  have hcp : ∀ (xs : List Clause2),
      xs.countP (Clause2.eval a) = (xs.map fun cl => (Clause2.eval a cl).toNat).sum := fun xs => by
    induction xs with | nil => simp | cons hd t ih =>
      simp only [List.countP_cons, List.map_cons, List.sum_cons, ih]
      cases Clause2.eval a hd <;> simp [Nat.add_comm]
  rw [hcp]
  simp only [gjs10, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Clause2.eval, litFlip_eval, Nat.add_zero]
  simpa only [Nat.add_assoc] using gjs10_bool_table (l1.eval a) (l2.eval a) (l3.eval a) (z.eval a)

private def sat3To2 (x : CNF3Inst) : CNF2Inst where
  numVars := x.numVars + x.clauses.length
  clauses := (List.range x.clauses.length).flatMap fun c =>
    let t := (x.clauses.getD c (.c1 ⟨0, false⟩)).toTriple
    gjs10 t.1 t.2.1 t.2.2 ⟨x.numVars + c, false⟩
  vars_lt cl hcl := by
    simp only [List.mem_flatMap, List.mem_range] at hcl
    rcases hcl with ⟨c, hc, hmem⟩
    have hm : x.clauses.getD c (.c1 ⟨0, false⟩) ∈ x.clauses := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]; exact List.getElem_mem hc
    have hlt : ∀ l ∈ (x.clauses.getD c (.c1 ⟨0, false⟩)).lits, l.var < x.numVars + x.clauses.length :=
      fun l hl => Nat.lt_of_lt_of_le (x.vars_lt _ hm l hl) (Nat.le_add_right _ _)
    have h123 : (x.clauses.getD c (.c1 ⟨0, false⟩)).toTriple.1.var < x.numVars + x.clauses.length ∧
        (x.clauses.getD c (.c1 ⟨0, false⟩)).toTriple.2.1.var < x.numVars + x.clauses.length ∧
        (x.clauses.getD c (.c1 ⟨0, false⟩)).toTriple.2.2.var < x.numVars + x.clauses.length := by
      cases hcl' : x.clauses.getD c (.c1 ⟨0, false⟩) with
      | c1 l => rw [hcl'] at hlt; have h := hlt l (by simp [Clause3.lits]); exact ⟨h, h, h⟩
      | c2 l1 l2 =>
          rw [hcl'] at hlt
          exact ⟨hlt l1 (by simp [Clause3.lits]), hlt l2 (by simp [Clause3.lits]), hlt l2 (by simp [Clause3.lits])⟩
      | c3 l1 l2 l3 =>
          rw [hcl'] at hlt
          exact ⟨hlt l1 (by simp [Clause3.lits]), hlt l2 (by simp [Clause3.lits]), hlt l3 (by simp [Clause3.lits])⟩
    simp only [gjs10, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [litFlip] <;>
      exact ⟨by first | exact h123.1 | exact h123.2.1 | exact h123.2.2 | omega,
        by first | exact h123.1 | exact h123.2.1 | exact h123.2.2 | omega⟩

private def sat3To2_poly : PolyTime codecCNF3Inst codecCNF2Inst sat3To2 :=
  let cXC := codecProd codecCNF3Inst codecNat
  let hx := fstPoly codecCNF3Inst codecNat; let hc := sndPoly codecCNF3Inst codecNat
  let htri := polyTime_comp clause3TriplePoly
    (polyTime_listGetD (.c1 ⟨0, false⟩) (polyTime_comp cnf3ClausesPoly hx) hc)
  let h1 := polyTime_fst htri; let h2 := polyTime_fst (polyTime_snd htri); let h3 := polyTime_snd (polyTime_snd htri)
  let hz := polyTime_mkLit (polyTime_natAdd (polyTime_comp cnf3NumVarsPoly hx) hc)
    (polyTime_const cXC codecBool false)
  let consC {f1 f2 : CNF3Inst × Nat → Lit} {fl : CNF3Inst × Nat → List Clause2}
      (ha : PolyTime cXC codecLit f1) (hb : PolyTime cXC codecLit f2)
      (tl : PolyTime cXC (codecList codecClause2) fl) :=
    polyTime_listCons (polyTime_mkClause2Pair ha hb) tl
  let hgjs := consC h1 h1 (consC h2 h2 (consC h3 h3 (consC hz hz
    (consC (polyTime_litFlip h1) (polyTime_litFlip h2)
      (consC (polyTime_litFlip h1) (polyTime_litFlip h3)
        (consC (polyTime_litFlip h2) (polyTime_litFlip h3)
          (consC h1 (polyTime_litFlip hz) (consC h2 (polyTime_litFlip hz)
            (consC h3 (polyTime_litFlip hz) (polyTime_const cXC (codecList codecClause2) []))))))))))
  let hCls := polyTime_listFlatMap (polyTime_rangeBounded 1 1 (polyTime_listLen cnf3ClausesPoly)
    fun x => by have := (cnf3Inst_size_bounds x).2; simp only [Nat.one_mul, Nat.pow_one]; omega) hgjs
  let hNV := polyTime_natAdd cnf3NumVarsPoly (polyTime_listLen cnf3ClausesPoly)
  polyTime_mkCNF2 2 1 (fun x => (sat3To2 x).vars_lt) hNV hCls fun x => by
    dsimp only [sat3To2]
    have ⟨h1, h2⟩ := cnf3Inst_size_bounds x
    simp only [Nat.pow_one]; omega

private def sat3To2Lift (x : CNF3Inst) (a : List Bool) : List Bool :=
  (List.range x.numVars).map (fun i => a.getD i false) ++
    (List.range x.clauses.length).map fun c =>
      let t := (x.clauses.getD c (.c1 ⟨0, false⟩)).toTriple
      t.1.eval a && t.2.1.eval a && t.2.2.eval a

private lemma clause3_toTriple_eval (c : Clause3) (a : List Bool) :
    (c.toTriple.1.eval a || c.toTriple.2.1.eval a || c.toTriple.2.2.eval a) = c.eval a := by
  cases c <;> simp [Clause3.toTriple, Clause3.eval, Bool.or_assoc, Bool.or_self]

private lemma clause3_eval_congr {c : Clause3} {a b : List Bool}
    (h : ∀ l ∈ c.lits, l.eval a = l.eval b) : c.eval a = c.eval b := by
  cases c with
  | c1 l => simp only [Clause3.eval, Clause3.toTriple, h l (by simp [Clause3.lits])]
  | c2 l1 l2 =>
    simp only [Clause3.eval, Clause3.toTriple, h l1 (by simp [Clause3.lits]), h l2 (by simp [Clause3.lits])]
  | c3 l1 l2 l3 =>
    simp only [Clause3.eval, Clause3.toTriple, h l1 (by simp [Clause3.lits]), h l2 (by simp [Clause3.lits]),
      h l3 (by simp [Clause3.lits])]

private lemma clause3_toTriple_and_congr {c : Clause3} {a b : List Bool}
    (h : ∀ l ∈ c.lits, l.eval a = l.eval b) :
    (c.toTriple.1.eval a && c.toTriple.2.1.eval a && c.toTriple.2.2.eval a) =
      (c.toTriple.1.eval b && c.toTriple.2.1.eval b && c.toTriple.2.2.eval b) := by
  cases c with
  | c1 l => simp [Clause3.toTriple, h l (by simp [Clause3.lits])]
  | c2 l1 l2 => simp [Clause3.toTriple, h l1 (by simp [Clause3.lits]), h l2 (by simp [Clause3.lits])]
  | c3 l1 l2 l3 =>
    simp [Clause3.toTriple, h l1 (by simp [Clause3.lits]), h l2 (by simp [Clause3.lits]),
      h l3 (by simp [Clause3.lits])]

private lemma gjs10_clause_le (cl : Clause3) (z : Lit) (y a : List Bool)
    (heq : ∀ l ∈ cl.lits, l.eval y = l.eval a) :
    (gjs10 cl.toTriple.1 cl.toTriple.2.1 cl.toTriple.2.2 z).countP (Clause2.eval y) ≤
      6 + if cl.eval a then 1 else 0 := by
  have h1 := (gjs10_bounds cl.toTriple.1 cl.toTriple.2.1 cl.toTriple.2.2 z y).1
  have h2 : (cl.toTriple.1.eval y || cl.toTriple.2.1.eval y || cl.toTriple.2.2.eval y) = cl.eval a :=
    (clause3_toTriple_eval cl y).trans (clause3_eval_congr heq)
  rw [h2] at h1
  cases hev : cl.eval a <;> rw [hev] at h1 <;> simpa using h1

private lemma gjs10_clause_eq (cl : Clause3) (z : Lit) (L a : List Bool)
    (heq : ∀ l ∈ cl.lits, l.eval L = l.eval a)
    (hz : z.eval L = (cl.toTriple.1.eval a && cl.toTriple.2.1.eval a && cl.toTriple.2.2.eval a)) :
    (gjs10 cl.toTriple.1 cl.toTriple.2.1 cl.toTriple.2.2 z).countP (Clause2.eval L) =
      6 + if cl.eval a then 1 else 0 := by
  have hz' : z.eval L = (cl.toTriple.1.eval L && cl.toTriple.2.1.eval L && cl.toTriple.2.2.eval L) :=
    hz.trans (clause3_toTriple_and_congr heq).symm
  have h1 := (gjs10_bounds cl.toTriple.1 cl.toTriple.2.1 cl.toTriple.2.2 z L).2 hz'
  have h2 : (cl.toTriple.1.eval L || cl.toTriple.2.1.eval L || cl.toTriple.2.2.eval L) = cl.eval a :=
    (clause3_toTriple_eval cl L).trans (clause3_eval_congr heq)
  rw [h2] at h1
  cases hev : cl.eval a <;> rw [hev] at h1 <;> simpa using h1

private lemma sat3To2_count_le (x : CNF3Inst) (y : List Bool) :
    (sat3To2 x).clauses.countP (Clause2.eval y) ≤
      6 * x.clauses.length + x.clauses.countP (Clause3.eval ((List.range x.numVars).map fun i => y.getD i false)) := by
  set a := (List.range x.numVars).map fun i => y.getD i false
  have hev_eq : ∀ c < x.clauses.length, ∀ l ∈ (x.clauses.getD c (.c1 ⟨0, false⟩)).lits, l.eval y = l.eval a := by
    intro c hc l hl
    have hm : x.clauses.getD c (.c1 ⟨0, false⟩) ∈ x.clauses := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]; exact List.getElem_mem hc
    have hvar : y.getD l.var false = a.getD l.var false := by
      dsimp only [a]
      rw [List.getD_eq_getElem?_getD (l := List.map _ _), List.getElem?_map,
        List.getElem?_range (x.vars_lt _ hm l hl)]; rfl
    simp only [Lit.eval, hvar]
  rw [sat3To2, countP_flatMap_eq_sum, list_map_range_sum, list_map_eq_range_getD x.clauses (.c1 ⟨0, false⟩)]
  calc ∑ c ∈ Finset.range x.clauses.length, (gjs10 _ _ _ _).countP (Clause2.eval y)
      ≤ ∑ c ∈ Finset.range x.clauses.length,
          (6 + if (x.clauses.getD c (.c1 ⟨0, false⟩)).eval a then 1 else 0) :=
        Finset.sum_le_sum fun c hc => gjs10_clause_le _ _ y a (hev_eq c (Finset.mem_range.mp hc))
    _ = 6 * x.clauses.length + ((Finset.range x.clauses.length).filter fun c =>
          (x.clauses.getD c (.c1 ⟨0, false⟩)).eval a = true).card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
          Finset.card_eq_sum_ones, Finset.sum_filter]
        congr 1; ring

/-- **Papadimitriou–Yannakakis `MAX-3SAT ≤_L MAX-2SAT` (`py91_max3sat_to_max2sat`):**
Via Garey–Johnson–Stockmeyer's 10-clause `7`-vs.-`6` gadget with `(α, β) = (13, 1)`. -/
def py91_max3sat_to_max2sat : LReduction max3SAT max2SAT 13 1 where
  alpha_pos := by decide
  beta_pos := one_pos
  f := sat3To2
  f_poly := sat3To2_poly
  g x y := (List.range x.numVars).map fun i => y.getD i false
  g_poly := polyTime_listMap (polyTime_rangeBounded 1 1 (polyTime_comp cnf3NumVarsPoly (fstPoly _ _))
    fun p => by
      dsimp only [max3SAT, max2SAT]
      have h1 := (cnf3Inst_size_bounds p.1).1
      have hsz : (codecCNF3Inst.encode p.1).size ≤
          ((codecProd codecCNF3Inst (codecList codecBool)).encode p).size := by
        simp [codecProd, Val.size]; omega
      simp only [Nat.one_mul, Nat.pow_one]; omega)
    (polyTime_listGetD false
      (polyTime_comp (sndPoly codecCNF3Inst (codecList codecBool)) (fstPoly _ _))
      (sndPoly (codecProd codecCNF3Inst (codecList codecBool)) codecNat))
  g_valid x _ _ := by simp [max3SAT]
  opt_bound x := by
    rcases max2SAT.optVal_attained (sat3To2 x) with ⟨y_opt, _, hy_eq⟩
    have hopt_le := sat3To2_count_le x y_opt
    have h3_le := max3SAT.val_le_optVal (x := x)
      (y := (List.range x.numVars).map fun i => y_opt.getD i false) (by simp [max3SAT])
    have hhalf := optVal_max3SAT_ge_half_clauses x
    have hnat : max2SAT.optVal (sat3To2 x) ≤ 13 * max3SAT.optVal x := by
      change (sat3To2 x).clauses.countP (Clause2.eval y_opt) ≤
        6 * x.clauses.length + max3SAT.val x ((List.range x.numVars).map fun i => y_opt.getD i false) at hopt_le
      change (sat3To2 x).clauses.countP (Clause2.eval y_opt) = max2SAT.optVal (sat3To2 x) at hy_eq
      omega
    exact_mod_cast hnat
  gap_bound x y _hy := by
    rcases max3SAT.optVal_attained x with ⟨a_opt, _, ha_eq⟩
    set L := sat3To2Lift x a_opt
    have hev_L : ∀ c < x.clauses.length, ∀ l ∈ (x.clauses.getD c (.c1 ⟨0, false⟩)).lits, l.eval L = l.eval a_opt := by
      intro c hc l hl
      have hm : x.clauses.getD c (.c1 ⟨0, false⟩) ∈ x.clauses := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]; exact List.getElem_mem hc
      have hv := x.vars_lt _ hm l hl
      dsimp only [Lit.eval, L, sat3To2Lift]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hv),
        List.getElem?_map, List.getElem?_range hv]; rfl
    have hL_sat : max2SAT.val (sat3To2 x) L = 6 * x.clauses.length + max3SAT.optVal x := by
      change (sat3To2 x).clauses.countP (Clause2.eval L) = 6 * x.clauses.length + _
      dsimp only [sat3To2]
      rw [countP_flatMap_eq_sum, list_map_range_sum, ← ha_eq,
        show max3SAT.val x a_opt = x.clauses.countP (Clause3.eval a_opt) from rfl,
        list_map_eq_range_getD x.clauses (.c1 ⟨0, false⟩)]
      have heq_sum : ∑ c ∈ Finset.range x.clauses.length, (gjs10 _ _ _ _).countP (Clause2.eval L) =
          ∑ c ∈ Finset.range x.clauses.length,
            (6 + if (x.clauses.getD c (.c1 ⟨0, false⟩)).eval a_opt then 1 else 0) :=
        Finset.sum_congr rfl fun c hc => by
          have hc' := Finset.mem_range.mp hc
          refine gjs10_clause_eq _ ⟨x.numVars + c, false⟩ L a_opt (hev_L c hc') ?_
          have hget : L.getD (x.numVars + c) false =
              ((x.clauses.getD c (.c1 ⟨0, false⟩)).toTriple.1.eval a_opt &&
                (x.clauses.getD c (.c1 ⟨0, false⟩)).toTriple.2.1.eval a_opt &&
                (x.clauses.getD c (.c1 ⟨0, false⟩)).toTriple.2.2.eval a_opt) := by
            dsimp only [L, sat3To2Lift]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.length_map,
              List.length_range, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range hc']; rfl
          simpa [Lit.eval] using hget
      rw [heq_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        Finset.card_eq_sum_ones, Finset.sum_filter]; ring
    have hopt_lb : 6 * x.clauses.length + max3SAT.optVal x ≤ max2SAT.optVal (sat3To2 x) :=
      hL_sat ▸ max2SAT.val_le_optVal (by simp [max2SAT, L, sat3To2Lift, sat3To2])
    have hy_ub : max2SAT.val (sat3To2 x) y ≤
        6 * x.clauses.length + max3SAT.val x ((List.range x.numVars).map fun i => y.getD i false) :=
      sat3To2_count_le x y
    have hnat : max3SAT.optVal x + max2SAT.val (sat3To2 x) y ≤
        max2SAT.optVal (sat3To2 x) + max3SAT.val x ((List.range x.numVars).map fun i => y.getD i false) := by omega
    have hq : (max3SAT.optVal x : Rat) + (max2SAT.val (sat3To2 x) y : Rat) ≤
        (max2SAT.optVal (sat3To2 x) : Rat) +
          (max3SAT.val x ((List.range x.numVars).map fun i => y.getD i false) : Rat) := by
      exact_mod_cast hnat
    linarith

/-- **`MAX-2SAT` Completeness (`py91_max2sat_is_maxSNP_complete`):**
`MAX-2SAT` is `MAX SNP`-complete under `L`-reductions. -/
def py91_max2sat_is_maxSNP_complete : MaxSNPComplete max2SAT :=
  maxSNPComplete_of_lReduction py91_max3sat_is_maxSNP_complete max2SAT_inMaxSNP py91_max3sat_to_max2sat

/-! ## Section 2 (3C): `MAX-2SAT ≤_L MAX-NAE-3SAT` -/

private def sat2ToNAE3 (x : CNF2Inst) : CNF3Inst where
  numVars := x.numVars + 1
  clauses := x.clauses.map fun cl => .c3 cl.l1 cl.l2 ⟨x.numVars, false⟩
  vars_lt cl hcl l hl := by
    rw [List.mem_map] at hcl; rcases hcl with ⟨c, hc, rfl⟩; have hlt := x.vars_lt c hc
    simp only [Clause3.lits, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact Nat.lt_succ_of_lt hlt.1
    · exact Nat.lt_succ_of_lt hlt.2
    · exact Nat.lt_succ_self _

private def polyTime_mkClause3C3 {γ : Type} {cg : ValCodec γ} {f1 f2 f3 : γ → Lit}
    (h1 : PolyTime cg codecLit f1) (h2 : PolyTime cg codecLit f2) (h3 : PolyTime cg codecLit f3) :
    PolyTime cg codecClause3 (fun x => Clause3.c3 (f1 x) (f2 x) (f3 x)) :=
  let hl := polyTime_listCons h1
    (polyTime_listCons h2 (polyTime_listCons h3 (polyTime_const cg (codecList codecLit) [])))
  ⟨hl.prog, fun x => by simpa [codecClause3, Clause3.lits] using hl.spec x⟩

private def sat2ToNAE3_poly : PolyTime codecCNF2Inst codecCNF3Inst sat2ToNAE3 :=
  let cXL := codecProd codecCNF2Inst codecClause2
  let hcl := polyTime_listMap cnf2ClausesPoly
    (polyTime_mkClause3C3 (polyTime_comp ⟨.fst, fun _ => rfl⟩ (sndPoly _ _))
      (polyTime_comp ⟨.snd, fun _ => rfl⟩ (sndPoly _ _))
      (polyTime_mkLit (polyTime_comp cnf2NumVarsPoly (fstPoly _ _)) (polyTime_const cXL codecBool false)))
  polyTime_mkCNF3 2 1 (fun x => (sat2ToNAE3 x).vars_lt)
    (polyTime_natAdd cnf2NumVarsPoly (polyTime_const _ codecNat 1)) hcl
    fun x => by dsimp only [sat2ToNAE3]; have := (cnf2Inst_size_bounds x).1; simp only [Nat.pow_one]; omega

private def sat2NAE3Pullback (x : CNF2Inst) (y : List Bool) : List Bool :=
  (List.range x.numVars).map fun i => xor (y.getD i false) (y.getD x.numVars false)

/-- **Papadimitriou–Yannakakis `MAX-2SAT ≤_L MAX-NAE-3SAT` (`py91_max2sat_to_maxNAE3sat`):**
Padding every 2-clause `(l1 ∨ l2)` with a global polarity anchor variable gives `(α, β) = (1, 1)`. -/
def py91_max2sat_to_maxNAE3sat : LReduction max2SAT maxNAE3SAT 1 1 :=
  let hg : PolyTime (codecProd codecCNF2Inst (codecList codecBool)) (codecList codecBool)
      (fun p => sat2NAE3Pullback p.1 p.2) :=
    let hR := polyTime_rangeBounded 1 1 (polyTime_comp cnf2NumVarsPoly (fstPoly _ _)) fun p => by
      have := (cnf2Inst_size_bounds p.1).1
      have hsz : (codecCNF2Inst.encode p.1).size ≤
          ((codecProd codecCNF2Inst (codecList codecBool)).encode p).size := by
        simp [codecProd, Val.size]; omega
      simp only [Nat.one_mul, Nat.pow_one]; omega
    let hY := polyTime_comp (sndPoly _ _) (fstPoly _ codecNat)
    polyTime_listMap hR (polyTime_boolXor (polyTime_listGetD false hY (sndPoly _ _))
      (polyTime_listGetD false hY
        (polyTime_comp cnf2NumVarsPoly (polyTime_comp (fstPoly _ _) (fstPoly _ codecNat)))))
  unitLReduction sat2ToNAE3 sat2ToNAE3_poly sat2NAE3Pullback hg
    (fun x a => (List.range x.numVars).map (fun i => a.getD i false) ++ [false])
    (fun x y _ => by
      refine ⟨by simp [max2SAT, sat2NAE3Pullback], le_of_eq ?_⟩
      change (sat2ToNAE3 x).clauses.countP (Clause3.evalNAE y) =
        x.clauses.countP (Clause2.eval (sat2NAE3Pullback x y))
      dsimp only [sat2ToNAE3]; rw [List.countP_map]; refine List.countP_congr fun cl hcl => ?_
      have hv := x.vars_lt cl hcl
      dsimp only [Function.comp, Clause3.evalNAE, Clause3.toTriple, Clause2.eval, Lit.eval, sat2NAE3Pullback]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv.1,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv.2]
      simp only [Option.map_some, Option.getD_some]
      cases y.getD cl.l1.var false <;> cases y.getD cl.l2.var false <;> cases y.getD x.numVars false <;>
        cases cl.l1.neg <;> cases cl.l2.neg <;> rfl)
    (fun x a _ => by
      refine ⟨by simp [maxNAE3SAT, sat2ToNAE3], le_of_eq ?_⟩
      change x.clauses.countP (Clause2.eval a) =
        (sat2ToNAE3 x).clauses.countP
          (Clause3.evalNAE ((List.range x.numVars).map (fun i => a.getD i false) ++ [false]))
      dsimp only [sat2ToNAE3]; rw [List.countP_map]; refine List.countP_congr fun cl hcl => ?_
      have hv := x.vars_lt cl hcl; dsimp only [Function.comp, Clause3.evalNAE, Clause3.toTriple, Clause2.eval, Lit.eval]
      have hget : ∀ v, v < x.numVars →
          ((List.range x.numVars).map (fun i => a.getD i false) ++ [false]).getD v false = a.getD v false :=
        fun v hv' => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hv'),
            List.getElem?_map, List.getElem?_range hv']; rfl
      have hlast : ((List.range x.numVars).map (fun i => a.getD i false) ++ [false]).getD x.numVars false =
          false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.length_map,
          List.length_range, Nat.sub_self]; rfl
      rw [hget _ hv.1, hget _ hv.2, hlast]
      cases a.getD cl.l1.var false <;> cases a.getD cl.l2.var false <;> cases cl.l1.neg <;> cases cl.l2.neg <;> rfl)

/-- **`MAX-NAE-3SAT` Completeness (`py91_maxNAE3sat_is_maxSNP_complete`):**
`MAX-NAE-3SAT` is `MAX SNP`-complete under `L`-reductions. -/
def py91_maxNAE3sat_is_maxSNP_complete : MaxSNPComplete maxNAE3SAT :=
  maxSNPComplete_of_lReduction py91_max2sat_is_maxSNP_complete maxNAE3SAT_inMaxSNP py91_max2sat_to_maxNAE3sat

/-! ## Section 3 (3D): `MAX-NAE-3SAT ≤_L MAX-CUT` (Simple-Graph Triangle + Path Gadget) -/

private def isTrivNAE (cl : Clause3) : Bool :=
  let t := cl.toTriple; decide (t.1 = t.2.1 && t.2.1 = t.2.2)

private lemma isTrivNAE_evalNAE_false (cl : Clause3) (h : isTrivNAE cl = true) (a : List Bool) :
    cl.evalNAE a = false := by
  dsimp only [isTrivNAE] at h; simp only [decide_eq_true_eq, Bool.and_eq_true] at h
  dsimp only [Clause3.evalNAE]; rw [h.1, h.2]; cases cl.toTriple.2.2.eval a <;> rfl

private def flipBit : Nat → List Bool → List Bool
  | _, [] => []
  | 0, b :: t => (!b) :: t
  | v + 1, b :: t => b :: flipBit v t

private lemma flipBit_len (v : Nat) (a : List Bool) : (flipBit v a).length = a.length := by
  induction a generalizing v with
  | nil => cases v <;> rfl
  | cons _ t ih => cases v <;> simp [flipBit, ih]

private lemma flipBit_getD (v u : Nat) (a : List Bool) (hv : v < a.length) :
    (flipBit v a).getD u false = if u = v then !(a.getD v false) else a.getD u false := by
  induction a generalizing v u with
  | nil => simp at hv
  | cons b t ih =>
      cases v with
      | zero => cases u <;> simp [flipBit]
      | succ v' => cases u with | zero => simp [flipBit] | succ u' =>
          simp only [flipBit, List.getD_cons_succ, Nat.succ.injEq]
          exact ih v' u' (by simpa using hv)

private lemma allBoolLists_flip_sum (nv v : Nat) (f : List Bool → Nat) :
    ((allBoolLists nv).map fun a => f (flipBit v a)).sum = ((allBoolLists nv).map f).sum := by
  induction nv generalizing v f with
  | zero => simp [allBoolLists, flipBit]
  | succ k ih =>
      simp only [allBoolLists, List.map_append, List.sum_append, List.map_map, Function.comp_def]
      cases v with
      | zero =>
          have h1 : (fun t : List Bool => f (flipBit 0 (false :: t))) = fun t => f (true :: t) := rfl
          have h2 : (fun t : List Bool => f (flipBit 0 (true :: t))) = fun t => f (false :: t) := rfl
          rw [h1, h2, Nat.add_comm]
      | succ v' =>
          have h1 := ih v' (fun t => f (false :: t))
          have h2 := ih v' (fun t => f (true :: t))
          simp only [flipBit] at h1 h2 ⊢; omega

private lemma triple_nae_flip (l1 l2 l3 : Lit) (nv : Nat)
    (h1 : l1.var < nv) (h2 : l2.var < nv) (h3 : l3.var < nv) (hnt : ¬(l1 = l2 ∧ l2 = l3)) :
    ∃ v < nv, ∀ a : List Bool, a.length = nv →
      let ev := fun (a : List Bool) =>
        (l1.eval a || l2.eval a || l3.eval a) && (!l1.eval a || !l2.eval a || !l3.eval a)
      (ev a || ev (flipBit v a)) = true := by
  have heval : ∀ (l : Lit) (a : List Bool) (v : Nat), v < a.length →
      l.eval (flipBit v a) = if l.var = v then !(l.eval a) else l.eval a := fun l a v hv => by
    dsimp only [Lit.eval]; rw [flipBit_getD v l.var a hv]
    by_cases h : l.var = v
    · subst h; simp only [↓reduceIte]; cases a.getD l.var false <;> cases l.neg <;> rfl
    · simp only [h, ↓reduceIte]
  by_cases h12 : l1 = l2
  · subst h12; refine ⟨l3.var, h3, fun a ha => ?_⟩
    have hne : l3 ≠ l1 := fun h => hnt ⟨rfl, h.symm⟩
    by_cases hv : l3.var = l1.var
    · have hneg : l3.neg ≠ l1.neg := fun hn => hne (by cases l1; cases l3; simp_all)
      have hc : l3.eval a = !(l1.eval a) := by
        dsimp only [Lit.eval]; rw [hv]
        cases a.getD l1.var false <;> cases hn1 : l1.neg <;> cases hn3 : l3.neg <;> simp_all
      dsimp only; rw [hc]; cases l1.eval a <;> rfl
    · have hne' : l1.var ≠ l3.var := Ne.symm hv
      dsimp only; rw [heval l1 a l3.var (by omega), heval l3 a l3.var (by omega)]
      simp only [hne', ↓reduceIte]; cases l1.eval a <;> cases l3.eval a <;> rfl
  · refine ⟨l1.var, h1, fun a ha => ?_⟩
    by_cases hv12 : l2.var = l1.var
    · have hneg : l2.neg ≠ l1.neg := fun hn => h12 (by cases l1; cases l2; simp_all)
      have hc : l2.eval a = !(l1.eval a) := by
        dsimp only [Lit.eval]; rw [hv12]
        cases a.getD l1.var false <;> cases hn1 : l1.neg <;> cases hn2 : l2.neg <;> simp_all
      dsimp only; rw [hc]; cases l1.eval a <;> cases l3.eval a <;> rfl
    · dsimp only
      rw [heval l1 a l1.var (by omega), heval l2 a l1.var (by omega), heval l3 a l1.var (by omega)]
      simp only [↓reduceIte, hv12]
      by_cases hv13 : l3.var = l1.var
      · simp only [hv13, ↓reduceIte]; cases l1.eval a <;> cases l2.eval a <;> cases l3.eval a <;> rfl
      · simp only [hv13, ↓reduceIte]; cases l1.eval a <;> cases l2.eval a <;> cases l3.eval a <;> rfl

private lemma nontrivialNAE_flip_pair (cl : Clause3) (hnt : isTrivNAE cl = false) (nv : Nat)
    (hvars : ∀ l ∈ cl.lits, l.var < nv) :
    ∃ v < nv, ∀ a : List Bool, a.length = nv → (cl.evalNAE a || cl.evalNAE (flipBit v a)) = true := by
  have h123 : cl.toTriple.1.var < nv ∧ cl.toTriple.2.1.var < nv ∧ cl.toTriple.2.2.var < nv := by
    cases cl with
    | c1 l => have h := hvars l (by simp [Clause3.lits]); exact ⟨h, h, h⟩
    | c2 l1 l2 => exact ⟨hvars l1 (by simp [Clause3.lits]), hvars l2 (by simp [Clause3.lits]),
        hvars l2 (by simp [Clause3.lits])⟩
    | c3 l1 l2 l3 => exact ⟨hvars l1 (by simp [Clause3.lits]), hvars l2 (by simp [Clause3.lits]),
        hvars l3 (by simp [Clause3.lits])⟩
  dsimp only [isTrivNAE] at hnt
  simp only [decide_eq_false_iff_not, Bool.and_eq_true, decide_eq_true_eq] at hnt
  exact triple_nae_flip cl.toTriple.1 cl.toTriple.2.1 cl.toTriple.2.2 nv h123.1 h123.2.1 h123.2.2 hnt

private lemma optVal_maxNAE3SAT_ge_half_nontriv (x : CNF3Inst) :
    (x.clauses.filter fun cl => !isTrivNAE cl).length ≤ 2 * maxNAE3SAT.optVal x := by
  let cls := x.clauses.filter fun cl => !isTrivNAE cl
  have hcl_sum : ∀ cl ∈ cls, (allBoolLists x.numVars).length ≤
      2 * ((allBoolLists x.numVars).map fun a => (cl.evalNAE a).toNat).sum := fun cl hcl => by
    have hmem := (List.mem_filter.mp hcl).1
    have hnt : isTrivNAE cl = false := by simpa using (List.mem_filter.mp hcl).2
    rcases nontrivialNAE_flip_pair cl hnt x.numVars (x.vars_lt cl hmem) with ⟨v, hv, hflip⟩
    have h1 : ∀ a ∈ allBoolLists x.numVars, 1 ≤ (cl.evalNAE a).toNat + (cl.evalNAE (flipBit v a)).toNat :=
      fun a ha => by
        have hp := hflip a (mem_allBoolLists_iff.mp ha)
        cases hca : cl.evalNAE a <;> cases hcb : cl.evalNAE (flipBit v a) <;> simp_all
    have hs1 : (allBoolLists x.numVars).length ≤
        ((allBoolLists x.numVars).map fun a => (cl.evalNAE a).toNat + (cl.evalNAE (flipBit v a)).toNat).sum := by
      have haux : ∀ (ys : List (List Bool)) (g : List Bool → Nat),
          (∀ y ∈ ys, 1 ≤ g y) → ys.length ≤ (ys.map g).sum := fun ys g hg => by
        induction ys with | nil => simp | cons y t ih =>
          have := hg y List.mem_cons_self
          have := ih fun z hz => hg z (List.mem_cons_of_mem _ hz); simp; omega
      exact haux _ _ h1
    have hadd : ∀ (ys : List (List Bool)) (f g : List Bool → Nat),
        (ys.map fun y => f y + g y).sum = (ys.map f).sum + (ys.map g).sum := fun ys f g => by
      induction ys with | nil => simp | cons _ _ ih => simp [ih]; omega
    have hfl := allBoolLists_flip_sum x.numVars v fun a => (cl.evalNAE a).toNat
    rw [hadd, hfl] at hs1; omega
  have hall_sum : cls.length * (allBoolLists x.numVars).length ≤
      2 * ((allBoolLists x.numVars).map fun a => cls.countP (Clause3.evalNAE a)).sum := by
    have hswap : (cls.map fun cl => ((allBoolLists x.numVars).map fun a => (cl.evalNAE a).toNat).sum).sum =
        ((allBoolLists x.numVars).map fun a => cls.countP (Clause3.evalNAE a)).sum := by
      clear hcl_sum
      induction cls with
      | nil => simp
      | cons c cs ih =>
          simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
          have hadd : ∀ (ys : List (List Bool)) (f g : List Bool → Nat),
              (ys.map fun y => g y + f y).sum = (ys.map g).sum + (ys.map f).sum := fun ys f g => by
            induction ys with | nil => simp | cons _ _ ih' => simp [ih']; omega
          rw [← Nat.add_comm _ ((allBoolLists x.numVars).map _).sum, ← hadd]
          congr 1; refine List.map_congr_left fun a _ => ?_
          cases c.evalNAE a <;> simp [Nat.add_comm]
    have hmul : cls.length * (allBoolLists x.numVars).length ≤
        2 * (cls.map fun cl => ((allBoolLists x.numVars).map fun a => (cl.evalNAE a).toNat).sum).sum := by
      have haux : ∀ (cs : List Clause3), (∀ c ∈ cs, (allBoolLists x.numVars).length ≤
            2 * ((allBoolLists x.numVars).map fun a => (c.evalNAE a).toNat).sum) →
          cs.length * (allBoolLists x.numVars).length ≤
            2 * (cs.map fun c => ((allBoolLists x.numVars).map fun a => (c.evalNAE a).toNat).sum).sum :=
        fun cs hcs => by
          induction cs with | nil => simp | cons c cs' ih =>
            have h1 := hcs c List.mem_cons_self
            have h2 := ih fun d hd => hcs d (List.mem_cons_of_mem _ hd)
            simp only [List.length_cons, Nat.succ_mul, List.map_cons, List.sum_cons]; omega
      exact haux cls hcl_sum
    rwa [hswap] at hmul
  have hle_opt : ((allBoolLists x.numVars).map fun a => cls.countP (Clause3.evalNAE a)).sum ≤
      (allBoolLists x.numVars).length * maxNAE3SAT.optVal x := by
    have haux : ∀ ys : List (List Bool), (∀ a ∈ ys, cls.countP (Clause3.evalNAE a) ≤ maxNAE3SAT.optVal x) →
        (ys.map fun a => cls.countP (Clause3.evalNAE a)).sum ≤ ys.length * maxNAE3SAT.optVal x := fun ys h => by
      induction ys with | nil => simp | cons a t ih =>
        have h1 := h a List.mem_cons_self; have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega
    refine haux _ fun a ha => ?_
    have heq : x.clauses.countP (Clause3.evalNAE a) = cls.countP (Clause3.evalNAE a) := by
      clear hall_sum hcl_sum ha; dsimp only [cls]
      induction x.clauses with | nil => simp | cons cl cs ih =>
        rw [List.filter_cons]
        by_cases ht : isTrivNAE cl = true
        · simp [ht, isTrivNAE_evalNAE_false cl ht a, ih]
        · have hnt : (!isTrivNAE cl) = true := by simp [Bool.eq_false_iff.mpr ht]
          simp [hnt, List.countP_cons, ih]
    rw [← heq]; exact maxNAE3SAT.val_le_optVal (by simp [maxNAE3SAT, mem_allBoolLists_iff.mp ha])
  have hpos : 0 < (allBoolLists x.numVars).length := List.length_pos_of_ne_nil (allBoolLists_nonempty _)
  exact Nat.le_of_mul_le_mul_right (le_trans hall_sum (by nlinarith)) hpos

private def litPathEdges (nv m' c k cp : Nat) (l : Lit) : List (Nat × Nat) :=
  let s := nv + 3 * c + k; let a := nv + 3 * m' + 2 * (6 * c + 2 * k + cp)
  if l.neg then [(l.var, a), (s, a + 1), (a, a + 1)] else [(l.var, a), (s, a)]

private def naeClauseCutEdges (nv m' c : Nat) (cl : Clause3) : List (Nat × Nat) :=
  let t := cl.toTriple; let s0 := nv + 3 * c; let s1 := s0 + 1; let s2 := s0 + 2
  [(s0, s1), (s0, s2), (s1, s2)] ++
    litPathEdges nv m' c 0 0 t.1 ++ litPathEdges nv m' c 0 1 t.1 ++
    litPathEdges nv m' c 1 0 t.2.1 ++ litPathEdges nv m' c 1 1 t.2.1 ++
    litPathEdges nv m' c 2 0 t.2.2 ++ litPathEdges nv m' c 2 1 t.2.2

private def nae3ToCutEdges (x : CNF3Inst) : List (Nat × Nat) :=
  let cls := x.clauses.filter fun cl => !isTrivNAE cl
  (List.range cls.length).flatMap fun c =>
    naeClauseCutEdges x.numVars cls.length c (cls.getD c (.c1 ⟨0, false⟩))

private lemma naeClauseCutEdges_wf (nv m' c : Nat) (hc : c < m') (cl : Clause3)
    (hv : ∀ l ∈ cl.lits, l.var < nv) :
    ∀ e ∈ naeClauseCutEdges nv m' c cl, e.1 < e.2 ∧ e.2 < nv + 15 * m' := by
  have h123 : ∀ l, (l = cl.toTriple.1 ∨ l = cl.toTriple.2.1 ∨ l = cl.toTriple.2.2) → l.var < nv := fun l hl => by
    apply hv; cases cl <;> simp [Clause3.toTriple, Clause3.lits] at hl ⊢ <;> tauto
  have hp : ∀ k cp l, k < 3 → cp < 2 → l.var < nv →
      ∀ e ∈ litPathEdges nv m' c k cp l, e.1 < e.2 ∧ e.2 < nv + 15 * m' := fun k cp l hk hcp hvl e he => by
    dsimp only [litPathEdges] at he; split_ifs at he <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he <;>
      rcases he with rfl | rfl | rfl <;> simp <;> omega
  intro e he
  simp only [naeClauseCutEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with (((((((rfl | rfl | rfl) | h) | h) | h) | h) | h) | h)
  · simp; omega
  · simp; omega
  · simp; omega
  · exact hp 0 0 _ (by omega) (by omega) (h123 _ (Or.inl rfl)) e h
  · exact hp 0 1 _ (by omega) (by omega) (h123 _ (Or.inl rfl)) e h
  · exact hp 1 0 _ (by omega) (by omega) (h123 _ (Or.inr (Or.inl rfl))) e h
  · exact hp 1 1 _ (by omega) (by omega) (h123 _ (Or.inr (Or.inl rfl))) e h
  · exact hp 2 0 _ (by omega) (by omega) (h123 _ (Or.inr (Or.inr rfl))) e h
  · exact hp 2 1 _ (by omega) (by omega) (h123 _ (Or.inr (Or.inr rfl))) e h

private lemma litPathEdges_tag {nv m' c k cp : Nat} {l : Lit} {e : Nat × Nat}
    (_hk : k < 3) (_hcp : cp < 2) (_hvl : l.var < nv) (he : e ∈ litPathEdges nv m' c k cp l) :
    nv + 3 * m' ≤ e.2 ∧ (e.2 - (nv + 3 * m')) / 2 = 6 * c + 2 * k + cp := by
  dsimp only [litPathEdges] at he; split_ifs at he <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he <;>
    rcases he with rfl | rfl | rfl <;> exact ⟨by omega, by dsimp only; omega⟩

private lemma litPathEdges_nodup (nv m' c k cp : Nat) (l : Lit)
    (hc : c < m') (hk : k < 3) (_hcp : cp < 2) (hvl : l.var < nv) :
    (litPathEdges nv m' c k cp l).Nodup := by
  dsimp only [litPathEdges]; split_ifs <;>
    simp [List.nodup_cons, Prod.ext_iff] <;> omega

private lemma nae3ToCutEdges_nodup (x : CNF3Inst) : (nae3ToCutEdges x).Nodup := by
  set cls := x.clauses.filter fun cl => !isTrivNAE cl; set m' := cls.length; set nv := x.numVars
  have hcl_nodup : ∀ c < m', (naeClauseCutEdges nv m' c (cls.getD c (.c1 ⟨0, false⟩))).Nodup := fun c hc => by
    have hm : cls.getD c (.c1 ⟨0, false⟩) ∈ x.clauses := by
      have hm' : cls.getD c (.c1 ⟨0, false⟩) ∈ cls := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]; exact List.getElem_mem hc
      exact (List.mem_filter.mp hm').1
    have h123 : ∀ l, (l = (cls.getD c (.c1 ⟨0, false⟩)).toTriple.1 ∨
        l = (cls.getD c (.c1 ⟨0, false⟩)).toTriple.2.1 ∨
        l = (cls.getD c (.c1 ⟨0, false⟩)).toTriple.2.2) → l.var < nv := fun l hl => by
      apply x.vars_lt _ hm; cases hcl' : cls.getD c (.c1 ⟨0, false⟩) <;> rw [hcl'] at hl <;>
        simp [Clause3.toTriple, Clause3.lits] at hl ⊢ <;> tauto
    have hdisj : ∀ (k1 cp1 k2 cp2 : Nat) (l1 l2 : Lit), k1 < 3 → cp1 < 2 → k2 < 3 → cp2 < 2 →
        l1.var < nv → l2.var < nv → 2 * k1 + cp1 ≠ 2 * k2 + cp2 →
        ∀ a ∈ litPathEdges nv m' c k1 cp1 l1, ∀ b ∈ litPathEdges nv m' c k2 cp2 l2, a ≠ b :=
      fun _ _ _ _ _ _ hk1 hcp1 hk2 hcp2 hl1 hl2 hne a he1 b he2 hab => by
        subst hab
        have t1 := litPathEdges_tag hk1 hcp1 hl1 he1; have t2 := litPathEdges_tag hk2 hcp2 hl2 he2; omega
    have hdisj_tri : ∀ (k cp : Nat) (l : Lit), k < 3 → cp < 2 → l.var < nv →
        ∀ a ∈ [(nv + 3 * c, nv + 3 * c + 1), (nv + 3 * c, nv + 3 * c + 2),
          (nv + 3 * c + 1, nv + 3 * c + 2)], ∀ b ∈ litPathEdges nv m' c k cp l, a ≠ b :=
      fun _ _ _ hk hcp hl a het b hep hab => by
        subst hab
        have tt := litPathEdges_tag hk hcp hl hep
        simp only [List.mem_cons, List.not_mem_nil, or_false] at het
        rcases het with rfl | rfl | rfl <;> simp at tt <;> omega
    have htri : ([(nv + 3 * c, nv + 3 * c + 1), (nv + 3 * c, nv + 3 * c + 2),
        (nv + 3 * c + 1, nv + 3 * c + 2)]).Nodup := by simp [List.nodup_cons, Prod.ext_iff]
    have hl0 := h123 _ (Or.inl rfl); have hl1 := h123 _ (Or.inr (Or.inl rfl))
    have hl2 := h123 _ (Or.inr (Or.inr rfl))
    set tri := [(nv + 3 * c, nv + 3 * c + 1), (nv + 3 * c, nv + 3 * c + 2), (nv + 3 * c + 1, nv + 3 * c + 2)]
    set p00 := litPathEdges nv m' c 0 0 (cls.getD c (.c1 ⟨0, false⟩)).toTriple.1
    set p01 := litPathEdges nv m' c 0 1 (cls.getD c (.c1 ⟨0, false⟩)).toTriple.1
    set p10 := litPathEdges nv m' c 1 0 (cls.getD c (.c1 ⟨0, false⟩)).toTriple.2.1
    set p11 := litPathEdges nv m' c 1 1 (cls.getD c (.c1 ⟨0, false⟩)).toTriple.2.1
    set p20 := litPathEdges nv m' c 2 0 (cls.getD c (.c1 ⟨0, false⟩)).toTriple.2.2
    set p21 := litPathEdges nv m' c 2 1 (cls.getD c (.c1 ⟨0, false⟩)).toTriple.2.2
    have h00 : (tri ++ p00).Nodup := List.nodup_append.mpr
      ⟨htri, litPathEdges_nodup nv m' c 0 0 _ hc (by omega) (by omega) hl0,
       hdisj_tri 0 0 _ (by omega) (by omega) hl0⟩
    have h01 : ((tri ++ p00) ++ p01).Nodup := List.nodup_append.mpr
      ⟨h00, litPathEdges_nodup nv m' c 0 1 _ hc (by omega) (by omega) hl0, fun a he b he' => by
        simp only [List.mem_append] at he; rcases he with h | h
        · exact hdisj_tri 0 1 _ (by omega) (by omega) hl0 a h b he'
        · exact hdisj 0 0 0 1 _ _ (by omega) (by omega) (by omega) (by omega) hl0 hl0 (by omega) a h b he'⟩
    have h10 : (((tri ++ p00) ++ p01) ++ p10).Nodup := List.nodup_append.mpr
      ⟨h01, litPathEdges_nodup nv m' c 1 0 _ hc (by omega) (by omega) hl1, fun a he b he' => by
        simp only [List.mem_append] at he; rcases he with (h | h) | h
        · exact hdisj_tri 1 0 _ (by omega) (by omega) hl1 a h b he'
        · exact hdisj 0 0 1 0 _ _ (by omega) (by omega) (by omega) (by omega) hl0 hl1 (by omega) a h b he'
        · exact hdisj 0 1 1 0 _ _ (by omega) (by omega) (by omega) (by omega) hl0 hl1 (by omega) a h b he'⟩
    have h11 : ((((tri ++ p00) ++ p01) ++ p10) ++ p11).Nodup := List.nodup_append.mpr
      ⟨h10, litPathEdges_nodup nv m' c 1 1 _ hc (by omega) (by omega) hl1, fun a he b he' => by
        simp only [List.mem_append] at he; rcases he with ((h | h) | h) | h
        · exact hdisj_tri 1 1 _ (by omega) (by omega) hl1 a h b he'
        · exact hdisj 0 0 1 1 _ _ (by omega) (by omega) (by omega) (by omega) hl0 hl1 (by omega) a h b he'
        · exact hdisj 0 1 1 1 _ _ (by omega) (by omega) (by omega) (by omega) hl0 hl1 (by omega) a h b he'
        · exact hdisj 1 0 1 1 _ _ (by omega) (by omega) (by omega) (by omega) hl1 hl1 (by omega) a h b he'⟩
    have h20 : (((((tri ++ p00) ++ p01) ++ p10) ++ p11) ++ p20).Nodup := List.nodup_append.mpr
      ⟨h11, litPathEdges_nodup nv m' c 2 0 _ hc (by omega) (by omega) hl2, fun a he b he' => by
        simp only [List.mem_append] at he; rcases he with (((h | h) | h) | h) | h
        · exact hdisj_tri 2 0 _ (by omega) (by omega) hl2 a h b he'
        · exact hdisj 0 0 2 0 _ _ (by omega) (by omega) (by omega) (by omega) hl0 hl2 (by omega) a h b he'
        · exact hdisj 0 1 2 0 _ _ (by omega) (by omega) (by omega) (by omega) hl0 hl2 (by omega) a h b he'
        · exact hdisj 1 0 2 0 _ _ (by omega) (by omega) (by omega) (by omega) hl1 hl2 (by omega) a h b he'
        · exact hdisj 1 1 2 0 _ _ (by omega) (by omega) (by omega) (by omega) hl1 hl2 (by omega) a h b he'⟩
    exact List.nodup_append.mpr
      ⟨h20, litPathEdges_nodup nv m' c 2 1 _ hc (by omega) (by omega) hl2, fun a he b he' => by
        simp only [List.mem_append] at he; rcases he with ((((h | h) | h) | h) | h) | h
        · exact hdisj_tri 2 1 _ (by omega) (by omega) hl2 a h b he'
        · exact hdisj 0 0 2 1 _ _ (by omega) (by omega) (by omega) (by omega) hl0 hl2 (by omega) a h b he'
        · exact hdisj 0 1 2 1 _ _ (by omega) (by omega) (by omega) (by omega) hl0 hl2 (by omega) a h b he'
        · exact hdisj 1 0 2 1 _ _ (by omega) (by omega) (by omega) (by omega) hl1 hl2 (by omega) a h b he'
        · exact hdisj 1 1 2 1 _ _ (by omega) (by omega) (by omega) (by omega) hl1 hl2 (by omega) a h b he'
        · exact hdisj 2 0 2 1 _ _ (by omega) (by omega) (by omega) (by omega) hl2 hl2 (by omega) a h b he'⟩
  have htag_c : ∀ c < m', ∀ e ∈ naeClauseCutEdges nv m' c (cls.getD c (.c1 ⟨0, false⟩)),
      (if e.2 < nv + 3 * m' then (e.1 - nv) / 3 else ((e.2 - (nv + 3 * m')) / 2) / 6) = c := fun c hc e he => by
    have hm : cls.getD c (.c1 ⟨0, false⟩) ∈ x.clauses := by
      have hm' : cls.getD c (.c1 ⟨0, false⟩) ∈ cls := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]; exact List.getElem_mem hc
      exact (List.mem_filter.mp hm').1
    have h123 : ∀ l, (l = (cls.getD c (.c1 ⟨0, false⟩)).toTriple.1 ∨
        l = (cls.getD c (.c1 ⟨0, false⟩)).toTriple.2.1 ∨
        l = (cls.getD c (.c1 ⟨0, false⟩)).toTriple.2.2) → l.var < nv := fun l hl => by
      apply x.vars_lt _ hm; cases hcl' : cls.getD c (.c1 ⟨0, false⟩) <;> rw [hcl'] at hl <;>
        simp [Clause3.toTriple, Clause3.lits] at hl ⊢ <;> tauto
    have hp : ∀ {k cp l}, k < 3 → cp < 2 → l.var < nv → e ∈ litPathEdges nv m' c k cp l →
        (if e.2 < nv + 3 * m' then (e.1 - nv) / 3 else ((e.2 - (nv + 3 * m')) / 2) / 6) = c :=
      fun {k cp l} hk hcp hl hep => by
        have tt := litPathEdges_tag hk hcp hl hep
        have hnot : ¬(e.2 < nv + 3 * m') := by omega
        rw [ite_eq_right_iff.mpr (fun h => False.elim (hnot h)), tt.2]; omega
    simp only [naeClauseCutEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (((((((rfl | rfl | rfl) | h) | h) | h) | h) | h) | h)
    · have hlt : nv + 3 * c + 1 < nv + 3 * m' := by omega
      rw [ite_eq_left_iff.mpr (fun h => False.elim (h hlt))]; dsimp only; omega
    · have hlt : nv + 3 * c + 2 < nv + 3 * m' := by omega
      rw [ite_eq_left_iff.mpr (fun h => False.elim (h hlt))]; dsimp only; omega
    · have hlt : nv + 3 * c + 2 < nv + 3 * m' := by omega
      rw [ite_eq_left_iff.mpr (fun h => False.elim (h hlt))]; dsimp only; omega
    · exact hp (by omega) (by omega) (h123 _ (Or.inl rfl)) h
    · exact hp (by omega) (by omega) (h123 _ (Or.inl rfl)) h
    · exact hp (by omega) (by omega) (h123 _ (Or.inr (Or.inl rfl))) h
    · exact hp (by omega) (by omega) (h123 _ (Or.inr (Or.inl rfl))) h
    · exact hp (by omega) (by omega) (h123 _ (Or.inr (Or.inr rfl))) h
    · exact hp (by omega) (by omega) (h123 _ (Or.inr (Or.inr rfl))) h
  dsimp only [nae3ToCutEdges]
  refine List.nodup_flatMap.mpr ⟨fun c hc => hcl_nodup c (List.mem_range.mp hc),
    List.nodup_range.pairwise_of_forall_ne fun c1 hc1 c2 hc2 hne e he1 he2 => ?_⟩
  have ht1 := htag_c c1 (List.mem_range.mp hc1) e he1
  have ht2 := htag_c c2 (List.mem_range.mp hc2) e he2
  exact hne (ht1.symm.trans ht2)

private def nae3ToCut (x : CNF3Inst) : GraphInst :=
  ⟨⟨x.numVars + 15 * (x.clauses.filter fun cl => !isTrivNAE cl).length, nae3ToCutEdges x, fun e he => by
      simp only [nae3ToCutEdges, List.mem_flatMap, List.mem_range] at he
      rcases he with ⟨c, hc, he'⟩
      have hm' : (x.clauses.filter fun cl => !isTrivNAE cl).getD c (.c1 ⟨0, false⟩) ∈ x.clauses := by
        have hm1 : (x.clauses.filter fun cl => !isTrivNAE cl).getD c (.c1 ⟨0, false⟩) ∈
            x.clauses.filter fun cl => !isTrivNAE cl := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]; exact List.getElem_mem hc
        exact (List.mem_filter.mp hm1).1
      exact naeClauseCutEdges_wf x.numVars _ c hc _ (x.vars_lt _ hm') e he'⟩,
    decide_eq_true (nae3ToCutEdges_nodup x)⟩

private def polyTime_isTrivNAE : PolyTime codecClause3 codecBool isTrivNAE :=
  let htri := clause3TriplePoly
  let h1 := polyTime_fst htri; let h2 := polyTime_fst (polyTime_snd htri); let h3 := polyTime_snd (polyTime_snd htri)
  let h := polyTime_boolAnd (polyTime_eq h1 h2) (polyTime_eq h2 h3)
  ⟨h.prog, fun cl => by simp [isTrivNAE, h.spec cl]⟩

private def litPathEdges_poly {γ : Type} {cg : ValCodec γ} (k cp : Nat) {nvFn mFn cFn : γ → Nat} {lFn : γ → Lit}
    (hnv : PolyTime cg codecNat nvFn) (hm : PolyTime cg codecNat mFn)
    (hc : PolyTime cg codecNat cFn) (hl : PolyTime cg codecLit lFn) :
    PolyTime cg (codecList (codecProd codecNat codecNat))
      (fun e => litPathEdges (nvFn e) (mFn e) (cFn e) k cp (lFn e)) :=
  let c3 := polyTime_const cg codecNat 3; let c2 := polyTime_const cg codecNat 2; let c6 := polyTime_const cg codecNat 6
  let hs := polyTime_natAdd (polyTime_natAdd hnv (polyTime_natMul c3 hc)) (polyTime_const cg codecNat k)
  let hidx := polyTime_natAdd (polyTime_natMul c6 hc) (polyTime_const cg codecNat (2 * k + cp))
  let ha := polyTime_natAdd (polyTime_natAdd hnv (polyTime_natMul c3 hm)) (polyTime_natMul c2 hidx)
  let hb := polyTime_natAdd ha (polyTime_const cg codecNat 1)
  let hvar := polyTime_comp litVarPoly hl; let hneg := polyTime_comp litNegPoly hl
  let ce := polyTime_const cg (codecList (codecProd codecNat codecNat)) []
  let hT := polyTime_listCons (polyTime_pair hvar ha) (polyTime_listCons (polyTime_pair hs hb)
    (polyTime_listCons (polyTime_pair ha hb) ce))
  let hF := polyTime_listCons (polyTime_pair hvar ha) (polyTime_listCons (polyTime_pair hs ha) ce)
  let h := polyTime_ite hneg hT hF
  ⟨h.prog, fun e => by simpa only [litPathEdges, Nat.add_assoc] using h.spec e⟩

private def nae3ToCut_poly : PolyTime codecCNF3Inst codecGraphInst nae3ToCut :=
  let hCls := polyTime_listFilter cnf3ClausesPoly
    (polyTime_boolNot (polyTime_comp polyTime_isTrivNAE (sndPoly _ _)))
  let hm := polyTime_listLen hCls
  let cXC := codecProd codecCNF3Inst codecNat
  let hx := fstPoly codecCNF3Inst codecNat; let hc := sndPoly codecCNF3Inst codecNat
  let hClsC := polyTime_comp hCls hx; let hmC := polyTime_listLen hClsC
  let hnvC := polyTime_comp cnf3NumVarsPoly hx
  let htri := polyTime_comp clause3TriplePoly (polyTime_listGetD (.c1 ⟨0, false⟩) hClsC hc)
  let hs0 := polyTime_natAdd hnvC (polyTime_natMul (polyTime_const cXC codecNat 3) hc)
  let hs1 := polyTime_natAdd hs0 (polyTime_const cXC codecNat 1)
  let hs2 := polyTime_natAdd hs0 (polyTime_const cXC codecNat 2)
  let hTri := polyTime_listCons (polyTime_pair hs0 hs1) (polyTime_listCons (polyTime_pair hs0 hs2)
    (polyTime_listCons (polyTime_pair hs1 hs2) (polyTime_const cXC (codecList (codecProd codecNat codecNat)) [])))
  let hBlock : PolyTime cXC (codecList (codecProd codecNat codecNat))
      (fun p => naeClauseCutEdges p.1.numVars (p.1.clauses.filter fun cl => !isTrivNAE cl).length p.2
        ((p.1.clauses.filter fun cl => !isTrivNAE cl).getD p.2 (.c1 ⟨0, false⟩))) :=
    polyTime_listAppend (polyTime_listAppend (polyTime_listAppend (polyTime_listAppend
      (polyTime_listAppend (polyTime_listAppend hTri (litPathEdges_poly 0 0 hnvC hmC hc (polyTime_fst htri)))
        (litPathEdges_poly 0 1 hnvC hmC hc (polyTime_fst htri)))
        (litPathEdges_poly 1 0 hnvC hmC hc (polyTime_fst (polyTime_snd htri))))
        (litPathEdges_poly 1 1 hnvC hmC hc (polyTime_fst (polyTime_snd htri))))
        (litPathEdges_poly 2 0 hnvC hmC hc (polyTime_snd (polyTime_snd htri))))
        (litPathEdges_poly 2 1 hnvC hmC hc (polyTime_snd (polyTime_snd htri)))
  let hRange := polyTime_rangeBounded 1 1 hm fun x => by
    have hfl : (x.clauses.filter fun cl => !isTrivNAE cl).length ≤ x.clauses.length := List.length_filter_le _ _
    have := (cnf3Inst_size_bounds x).2; simp only [Nat.one_mul, Nat.pow_one]; omega
  let hNV := polyTime_natAdd cnf3NumVarsPoly (polyTime_natMul (polyTime_const _ codecNat 15) hm)
  let hMG := polyTime_mkMultiGraph 16 1 (fun x => (nae3ToCut x).val.edges_wf) hNV
    (polyTime_listFlatMap hRange hBlock) fun x => by
      dsimp only [nae3ToCut]
      have hfl : (x.clauses.filter fun cl => !isTrivNAE cl).length ≤ x.clauses.length := List.length_filter_le _ _
      have ⟨_, _⟩ := cnf3Inst_size_bounds x; simp only [Nat.pow_one]; omega
  ⟨hMG.prog, fun x => hMG.spec x⟩

private lemma pathCut_bool_bounds (neg b_v b_s b_a b_b : Bool) :
    (if neg then ((b_v != b_a).toNat + (b_s != b_b).toNat + (b_a != b_b).toNat)
     else ((b_v != b_a).toNat + (b_s != b_a).toNat)) ≤
      (if neg then 3 else 2) - (if b_s == xor b_v neg then 0 else 1) := by
  cases neg <;> cases b_v <;> cases b_s <;> cases b_a <;> cases b_b <;> decide

private lemma triCut_plus_paths_le (e0 e1 e2 b0 b1 b2 : Bool) (p0 p1 p2 : Nat)
    (hp0 : 1 ≤ p0) (hp1 : 1 ≤ p1) (hp2 : 1 ≤ p2) :
    ((b0 != b1).toNat + (b0 != b2).toNat + (b1 != b2).toNat) +
      2 * (p0 - (if b0 == e0 then 0 else 1)) +
      2 * (p1 - (if b1 == e1 then 0 else 1)) +
      2 * (p2 - (if b2 == e2 then 0 else 1)) ≤
    2 * (p0 + p1 + p2) + (if (e0 || e1 || e2) && (!e0 || !e1 || !e2) then 2 else 0) := by
  cases e0 <;> cases e1 <;> cases e2 <;> cases b0 <;> cases b1 <;> cases b2 <;> simp <;> omega

private def naePathBase (cl : Clause3) : Nat :=
  let t := cl.toTriple
  2 * ((if t.1.neg then 3 else 2) + (if t.2.1.neg then 3 else 2) + (if t.2.2.neg then 3 else 2))

private lemma naeClauseCutEdges_ub (nv m' c : Nat) (cl : Clause3) (S : List Bool) :
    (naeClauseCutEdges nv m' c cl).countP (fun e => S.getD e.1 false != S.getD e.2 false) ≤
      naePathBase cl + if cl.evalNAE S then 2 else 0 := by
  have hcp : ∀ es : List (Nat × Nat), es.countP (fun e => S.getD e.1 false != S.getD e.2 false) =
      (es.map fun e => (S.getD e.1 false != S.getD e.2 false).toNat).sum := fun es => by
    induction es with
    | nil => simp
    | cons hd _ ih =>
      rw [List.countP_cons, List.map_cons, List.sum_cons, ih]
      cases (S.getD hd.1 false != S.getD hd.2 false) <;> simp [Nat.add_comm]
  have hp : ∀ k cp (l : Lit),
      (litPathEdges nv m' c k cp l).countP (fun e => S.getD e.1 false != S.getD e.2 false) ≤
        (if l.neg then 3 else 2) -
          (if S.getD (nv + 3 * c + k) false == l.eval S then 0 else 1) := fun k cp l => by
    rw [hcp]; dsimp only [litPathEdges]
    have hx : l.eval S = xor (S.getD l.var false) l.neg := by
      dsimp only [Lit.eval]; cases l.neg <;> cases S.getD l.var false <;> rfl
    rw [hx]
    cases l.neg <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero]
    · simpa only [Nat.add_assoc, ↓reduceIte, Bool.false_eq_true] using pathCut_bool_bounds false
        (S.getD l.var false) (S.getD (nv + 3 * c + k) false)
        (S.getD (nv + 3 * m' + 2 * (6 * c + 2 * k + cp)) false) false
    · simpa only [Nat.add_assoc, ↓reduceIte, Bool.false_eq_true] using pathCut_bool_bounds true
        (S.getD l.var false) (S.getD (nv + 3 * c + k) false)
        (S.getD (nv + 3 * m' + 2 * (6 * c + 2 * k + cp)) false)
        (S.getD (nv + 3 * m' + 2 * (6 * c + 2 * k + cp) + 1) false)
  dsimp only [naeClauseCutEdges]; repeat rw [List.countP_append]
  have htri : ([(nv + 3 * c, nv + 3 * c + 1), (nv + 3 * c, nv + 3 * c + 2),
        (nv + 3 * c + 1, nv + 3 * c + 2)] : List (Nat × Nat)).countP
        (fun e => S.getD e.1 false != S.getD e.2 false) =
      (S.getD (nv + 3 * c) false != S.getD (nv + 3 * c + 1) false).toNat +
      (S.getD (nv + 3 * c) false != S.getD (nv + 3 * c + 2) false).toNat +
      (S.getD (nv + 3 * c + 1) false != S.getD (nv + 3 * c + 2) false).toNat := by
    rw [hcp]; simp [Nat.add_assoc]
  have hb0 := le_trans (Nat.add_le_add (hp 0 0 cl.toTriple.1) (hp 0 1 cl.toTriple.1))
    (le_of_eq (Nat.two_mul _).symm)
  simp only [Nat.add_zero] at hb0
  have hb1 := le_trans (Nat.add_le_add (hp 1 0 cl.toTriple.2.1) (hp 1 1 cl.toTriple.2.1))
    (le_of_eq (Nat.two_mul _).symm)
  have hb2 := le_trans (Nat.add_le_add (hp 2 0 cl.toTriple.2.2) (hp 2 1 cl.toTriple.2.2))
    (le_of_eq (Nat.two_mul _).symm)
  have hcomb := triCut_plus_paths_le (cl.toTriple.1.eval S) (cl.toTriple.2.1.eval S) (cl.toTriple.2.2.eval S)
    (S.getD (nv + 3 * c) false) (S.getD (nv + 3 * c + 1) false) (S.getD (nv + 3 * c + 2) false)
    (if cl.toTriple.1.neg then 3 else 2) (if cl.toTriple.2.1.neg then 3 else 2)
    (if cl.toTriple.2.2.neg then 3 else 2)
    (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
  have hsum_ub : ([(nv + 3 * c, nv + 3 * c + 1), (nv + 3 * c, nv + 3 * c + 2),
        (nv + 3 * c + 1, nv + 3 * c + 2)] : List (Nat × Nat)).countP
        (fun e => S.getD e.1 false != S.getD e.2 false) +
      ((litPathEdges nv m' c 0 0 cl.toTriple.1).countP (fun e => S.getD e.1 false != S.getD e.2 false) +
        (litPathEdges nv m' c 0 1 cl.toTriple.1).countP (fun e => S.getD e.1 false != S.getD e.2 false)) +
      ((litPathEdges nv m' c 1 0 cl.toTriple.2.1).countP (fun e => S.getD e.1 false != S.getD e.2 false) +
        (litPathEdges nv m' c 1 1 cl.toTriple.2.1).countP (fun e => S.getD e.1 false != S.getD e.2 false)) +
      ((litPathEdges nv m' c 2 0 cl.toTriple.2.2).countP (fun e => S.getD e.1 false != S.getD e.2 false) +
        (litPathEdges nv m' c 2 1 cl.toTriple.2.2).countP (fun e => S.getD e.1 false != S.getD e.2 false)) ≤
      naePathBase cl + if cl.evalNAE S then 2 else 0 := by
    rw [htri]
    refine le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le_refl _) hb0) hb1) hb2) hcomb
  simpa only [Nat.add_assoc] using hsum_ub

private def nae3ToCutLift (x : CNF3Inst) (a : List Bool) : List Bool :=
  let cls := x.clauses.filter fun cl => !isTrivNAE cl; let m' := cls.length; let nv := x.numVars
  let litAt := fun c k =>
    let t := (cls.getD c (.c1 ⟨0, false⟩)).toTriple
    match k with | 0 => t.1 | 1 => t.2.1 | _ => t.2.2
  (List.range (nv + 15 * m')).map fun u =>
    if u < nv then a.getD u false
    else if u < nv + 3 * m' then (litAt ((u - nv) / 3) ((u - nv) % 3)).eval a
    else
      let d := u - (nv + 3 * m'); let idx := d / 2
      let l := litAt (idx / 6) ((idx % 6) / 2)
      if d % 2 = 0 then !(a.getD l.var false) else !(l.eval a)

/-- **Papadimitriou–Yannakakis `MAX-NAE-3SAT ≤_L MAX-CUT` (`py91_maxNAE3sat_to_maxCut`):**
`MAX-NAE-3SAT` `L`-reduces to simple-graph `MAX-CUT` with `(α, β) = (38, 1)`. -/
def py91_maxNAE3sat_to_maxCut : LReduction maxNAE3SAT maxCut 38 1 where
  alpha_pos := by decide
  beta_pos := one_pos
  f := nae3ToCut
  f_poly := nae3ToCut_poly
  g x S := (List.range x.numVars).map fun i => S.getD i false
  g_poly := polyTime_listMap (polyTime_rangeBounded 1 1 (polyTime_comp cnf3NumVarsPoly (fstPoly _ _))
    fun p => by
      dsimp only [maxNAE3SAT, maxCut, restrictProblem, maxCutMulti]
      have h1 := (cnf3Inst_size_bounds p.1).1
      have hsz : (codecCNF3Inst.encode p.1).size ≤
          ((codecProd codecCNF3Inst (codecList codecBool)).encode p).size := by
        simp [codecProd, Val.size]; omega
      simp only [Nat.one_mul, Nat.pow_one]; omega)
    (polyTime_listGetD false
      (polyTime_comp (sndPoly codecCNF3Inst (codecList codecBool)) (fstPoly _ _))
      (sndPoly (codecProd codecCNF3Inst (codecList codecBool)) codecNat))
  g_valid x _ _ := by simp [maxNAE3SAT]
  opt_bound x := by
    let cls := x.clauses.filter fun cl => !isTrivNAE cl
    have hub : ∀ S : List Bool, maxCut.val (nae3ToCut x) S ≤
        18 * cls.length + 2 * maxNAE3SAT.val x ((List.range x.numVars).map fun i => S.getD i false) := fun S => by
      set a := (List.range x.numVars).map fun i => S.getD i false
      have hev_a : ∀ c < cls.length, (cls.getD c (.c1 ⟨0, false⟩)).evalNAE S =
          (cls.getD c (.c1 ⟨0, false⟩)).evalNAE a := fun c hc => by
        have hm : cls.getD c (.c1 ⟨0, false⟩) ∈ x.clauses := by
          have hm1 : cls.getD c (.c1 ⟨0, false⟩) ∈ cls := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]; exact List.getElem_mem hc
          exact (List.mem_filter.mp hm1).1
        have hlt : ∀ l, (l = (cls.getD c (.c1 ⟨0, false⟩)).toTriple.1 ∨
            l = (cls.getD c (.c1 ⟨0, false⟩)).toTriple.2.1 ∨
            l = (cls.getD c (.c1 ⟨0, false⟩)).toTriple.2.2) → l.var < x.numVars := fun l hl => by
          apply x.vars_lt _ hm; cases hcl' : cls.getD c (.c1 ⟨0, false⟩) <;> rw [hcl'] at hl <;>
            simp [Clause3.toTriple, Clause3.lits] at hl ⊢ <;> tauto
        have he1 : ∀ l : Lit, l.var < x.numVars → l.eval S = l.eval a := fun l hl => by
          have hvar : S.getD l.var false = a.getD l.var false := by
            dsimp only [a]
            rw [List.getD_eq_getElem?_getD (l := List.map _ _), List.getElem?_map, List.getElem?_range hl]; rfl
          simp only [Lit.eval, hvar]
        dsimp only [Clause3.evalNAE]
        rw [he1 _ (hlt _ (Or.inl rfl)), he1 _ (hlt _ (Or.inr (Or.inl rfl))), he1 _ (hlt _ (Or.inr (Or.inr rfl)))]
      have hfilt_eq : cls.countP (Clause3.evalNAE a) = x.clauses.countP (Clause3.evalNAE a) := by
        dsimp only [cls]; induction x.clauses with | nil => simp | cons cl cs ih =>
          rw [List.filter_cons]; by_cases ht : isTrivNAE cl = true
          · simp [ht, isTrivNAE_evalNAE_false cl ht a, ih]
          · have hnt : (!isTrivNAE cl) = true := by simp [Bool.eq_false_iff.mpr ht]
            simp [hnt, List.countP_cons, ih]
      change (nae3ToCutEdges x).countP (fun e => S.getD e.1 false != S.getD e.2 false) ≤
        18 * cls.length + 2 * maxNAE3SAT.val x a
      dsimp only [nae3ToCutEdges]
      rw [countP_flatMap_eq_sum, list_map_range_sum,
        show maxNAE3SAT.val x a = x.clauses.countP (Clause3.evalNAE a) from rfl,
        ← hfilt_eq, list_map_eq_range_getD cls (.c1 ⟨0, false⟩)]
      calc ∑ c ∈ Finset.range cls.length,
              (naeClauseCutEdges x.numVars cls.length c (cls.getD c (.c1 ⟨0, false⟩))).countP _
          ≤ ∑ c ∈ Finset.range cls.length,
              (18 + if (cls.getD c (.c1 ⟨0, false⟩)).evalNAE a then 2 else 0) :=
            Finset.sum_le_sum fun c hc => by
              have hcl := naeClauseCutEdges_ub x.numVars cls.length c (cls.getD c (.c1 ⟨0, false⟩)) S
              have hbase : naePathBase (cls.getD c (.c1 ⟨0, false⟩)) ≤ 18 := by
                dsimp only [naePathBase]; split_ifs <;> omega
              rw [hev_a c (Finset.mem_range.mp hc)] at hcl; omega
        _ = 18 * cls.length + 2 * ((Finset.range cls.length).filter fun c =>
              (cls.getD c (.c1 ⟨0, false⟩)).evalNAE a = true).card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
              Nat.mul_comm cls.length 18, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
    rcases maxCut.optVal_attained (nae3ToCut x) with ⟨S_opt, _, hS_eq⟩
    have h1 := hub S_opt
    have h2 := maxNAE3SAT.val_le_optVal (x := x)
      (y := (List.range x.numVars).map fun i => S_opt.getD i false) (by simp [maxNAE3SAT])
    have h3 := optVal_maxNAE3SAT_ge_half_nontriv x
    have hnat : maxCut.optVal (nae3ToCut x) ≤ 38 * maxNAE3SAT.optVal x := by
      dsimp only [cls] at h1; rw [← hS_eq]; omega
    exact_mod_cast hnat
  gap_bound x S _ := by
    dsimp only [maxNAE3SAT] at x
    let cls := x.clauses.filter fun cl => !isTrivNAE cl; let m' := cls.length; let nv := x.numVars
    rcases maxNAE3SAT.optVal_attained x with ⟨a_opt, _, ha_eq⟩
    dsimp only [maxNAE3SAT] at a_opt
    set L := nae3ToCutLift x a_opt
    have hL_val : maxCut.valid (nae3ToCut x) L = true := by
      simp [maxCut, restrictProblem, maxCutMulti, L, nae3ToCutLift, nae3ToCut]
    have hL_get_v : ∀ v < nv, L.getD v false = a_opt.getD v false := fun v hv => by
      dsimp only [L, nae3ToCutLift]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by dsimp only [nv, m', cls] at hv ⊢; omega)]
      simp only [Option.map_some, Option.getD_some]
      have hv' : v < x.numVars := hv
      rw [ite_eq_left_iff]; intro h; exact False.elim (h hv')
    have hL_get_s : ∀ c < m', ∀ k < 3, L.getD (nv + 3 * c + k) false =
        (match k with
         | 0 => (cls.getD c (.c1 ⟨0, false⟩)).toTriple.1
         | 1 => (cls.getD c (.c1 ⟨0, false⟩)).toTriple.2.1
         | _ => (cls.getD c (.c1 ⟨0, false⟩)).toTriple.2.2).eval a_opt := fun c hc k hk => by
      dsimp only [L, nae3ToCutLift]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by dsimp only [nv, m', cls] at hc ⊢; omega)]
      simp only [Option.map_some, Option.getD_some]
      have hnot1 : ¬(nv + 3 * c + k < x.numVars) := by dsimp only [nv]; omega
      have hlt2 : nv + 3 * c + k < x.numVars + 3 * (x.clauses.filter fun cl => !isTrivNAE cl).length := by
        dsimp only [nv, m', cls] at hc ⊢; omega
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hnot1 h)),
        ite_eq_left_iff.mpr (fun h => False.elim (h hlt2))]
      have hd : (nv + 3 * c + k - x.numVars) / 3 = c := by dsimp only [nv]; omega
      have hm : (nv + 3 * c + k - x.numVars) % 3 = k := by dsimp only [nv]; omega
      rw [hd, hm]
    have hL_get_ab : ∀ c < m', ∀ k < 3, ∀ cp < 2, ∀ off < 2,
        let l := match k with
          | 0 => (cls.getD c (.c1 ⟨0, false⟩)).toTriple.1
          | 1 => (cls.getD c (.c1 ⟨0, false⟩)).toTriple.2.1
          | _ => (cls.getD c (.c1 ⟨0, false⟩)).toTriple.2.2
        L.getD (nv + 3 * m' + 2 * (6 * c + 2 * k + cp) + off) false =
          if off = 0 then !(a_opt.getD l.var false) else !(l.eval a_opt) := fun c hc k hk cp hcp off hoff => by
      dsimp only [L, nae3ToCutLift]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by dsimp only [nv, m', cls] at hc ⊢; omega)]
      simp only [Option.map_some, Option.getD_some]
      have hnot1 : ¬(nv + 3 * m' + 2 * (6 * c + 2 * k + cp) + off < x.numVars) := by dsimp only [nv, m', cls]; omega
      have hnot2 : ¬(nv + 3 * m' + 2 * (6 * c + 2 * k + cp) + off <
          x.numVars + 3 * (x.clauses.filter fun cl => !isTrivNAE cl).length) := by
        dsimp only [nv, m', cls]; omega
      rw [ite_eq_right_iff.mpr (fun h => False.elim (hnot1 h)),
        ite_eq_right_iff.mpr (fun h => False.elim (hnot2 h))]
      have hidx : (nv + 3 * m' + 2 * (6 * c + 2 * k + cp) + off -
          (x.numVars + 3 * (x.clauses.filter fun cl => !isTrivNAE cl).length)) / 2 = 6 * c + 2 * k + cp := by
        dsimp only [nv, m', cls] at hc ⊢; omega
      have hmod : (nv + 3 * m' + 2 * (6 * c + 2 * k + cp) + off -
          (x.numVars + 3 * (x.clauses.filter fun cl => !isTrivNAE cl).length)) % 2 = off := by
        dsimp only [nv, m', cls] at hc ⊢; omega
      have hc' : (6 * c + 2 * k + cp) / 6 = c := by omega
      have hk' : ((6 * c + 2 * k + cp) % 6) / 2 = k := by omega
      rw [hidx, hc', hk', hmod]
    have hL_block : ∀ c < m',
        (naeClauseCutEdges nv m' c (cls.getD c (.c1 ⟨0, false⟩))).countP
          (fun e => L.getD e.1 false != L.getD e.2 false) =
        naePathBase (cls.getD c (.c1 ⟨0, false⟩)) +
          if (cls.getD c (.c1 ⟨0, false⟩)).evalNAE a_opt then 2 else 0 := fun c hc => by
      have hm : cls.getD c (.c1 ⟨0, false⟩) ∈ x.clauses := by
        have hm1 : cls.getD c (.c1 ⟨0, false⟩) ∈ cls := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]; exact List.getElem_mem hc
        exact (List.mem_filter.mp hm1).1
      have hlt : ∀ l, (l = (cls.getD c (.c1 ⟨0, false⟩)).toTriple.1 ∨
          l = (cls.getD c (.c1 ⟨0, false⟩)).toTriple.2.1 ∨
          l = (cls.getD c (.c1 ⟨0, false⟩)).toTriple.2.2) → l.var < nv := fun l hl => by
        apply x.vars_lt _ hm; cases hcl' : cls.getD c (.c1 ⟨0, false⟩) <;> rw [hcl'] at hl <;>
          simp [Clause3.toTriple, Clause3.lits] at hl ⊢ <;> tauto
      have hp_eq : ∀ k < 3, ∀ cp < 2, ∀ l : Lit, l.var < nv →
          (l = match k with
            | 0 => (cls.getD c (.c1 ⟨0, false⟩)).toTriple.1
            | 1 => (cls.getD c (.c1 ⟨0, false⟩)).toTriple.2.1
            | _ => (cls.getD c (.c1 ⟨0, false⟩)).toTriple.2.2) →
          (litPathEdges nv m' c k cp l).countP (fun e => L.getD e.1 false != L.getD e.2 false) =
            if l.neg then 3 else 2 := fun k hk cp hcp l hl hl_eq => by
        have hs' := hL_get_s c hc k hk
        have ha' := hL_get_ab c hc k hk cp hcp 0 (by omega)
        have hb' := hL_get_ab c hc k hk cp hcp 1 (by omega)
        have hv' := hL_get_v l.var hl
        rw [← hl_eq] at hs' ha' hb'
        simp only [Nat.add_zero, ↓reduceIte] at ha'
        simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hb'
        cases hn : l.neg with
        | false =>
          simp only [litPathEdges, hn, Bool.false_eq_true, ↓reduceIte, List.countP_cons, List.countP_nil]
          rw [hv', hs', ha']; simp [Lit.eval, hn]
        | true =>
          simp only [litPathEdges, hn, ↓reduceIte, List.countP_cons, List.countP_nil]
          rw [hv', hs', ha', hb']; simp [Lit.eval, hn]
      dsimp only [naeClauseCutEdges]; repeat rw [List.countP_append]
      have htri : ([(nv + 3 * c, nv + 3 * c + 1), (nv + 3 * c, nv + 3 * c + 2),
          (nv + 3 * c + 1, nv + 3 * c + 2)] : List (Nat × Nat)).countP
          (fun e => L.getD e.1 false != L.getD e.2 false) =
          if (cls.getD c (.c1 ⟨0, false⟩)).evalNAE a_opt then 2 else 0 := by
        simp only [List.countP_cons, List.countP_nil, Nat.zero_add]
        have hs0 : L.getD (nv + 3 * c) false = (cls.getD c (.c1 ⟨0, false⟩)).toTriple.1.eval a_opt := by
          simpa using hL_get_s c hc 0 (by omega)
        have hs1 : L.getD (nv + 3 * c + 1) false = (cls.getD c (.c1 ⟨0, false⟩)).toTriple.2.1.eval a_opt := by
          simpa using hL_get_s c hc 1 (by omega)
        have hs2 : L.getD (nv + 3 * c + 2) false = (cls.getD c (.c1 ⟨0, false⟩)).toTriple.2.2.eval a_opt := by
          simpa using hL_get_s c hc 2 (by omega)
        rw [hs0, hs1, hs2]
        have htab : ∀ b1 b2 b3 : Bool,
            ((if (b2 != b3) = true then 1 else 0) +
                (if (b1 != b3) = true then 1 else 0) +
                (if (b1 != b2) = true then 1 else 0)) =
              if (b1 || b2 || b3) && (!b1 || !b2 || !b3) then 2 else 0 := by
          intro b1 b2 b3; cases b1 <;> cases b2 <;> cases b3 <;> rfl
        exact htab ((cls.getD c (.c1 ⟨0, false⟩)).toTriple.1.eval a_opt)
          ((cls.getD c (.c1 ⟨0, false⟩)).toTriple.2.1.eval a_opt)
          ((cls.getD c (.c1 ⟨0, false⟩)).toTriple.2.2.eval a_opt)
      rw [htri, hp_eq 0 (by omega) 0 (by omega) _ (hlt _ (Or.inl rfl)) rfl,
        hp_eq 0 (by omega) 1 (by omega) _ (hlt _ (Or.inl rfl)) rfl,
        hp_eq 1 (by omega) 0 (by omega) _ (hlt _ (Or.inr (Or.inl rfl))) rfl,
        hp_eq 1 (by omega) 1 (by omega) _ (hlt _ (Or.inr (Or.inl rfl))) rfl,
        hp_eq 2 (by omega) 0 (by omega) _ (hlt _ (Or.inr (Or.inr rfl))) rfl,
        hp_eq 2 (by omega) 1 (by omega) _ (hlt _ (Or.inr (Or.inr rfl))) rfl]
      dsimp only [naePathBase]; omega
    let baseSum := ∑ c ∈ Finset.range m', naePathBase (cls.getD c (.c1 ⟨0, false⟩))
    have hL_total : maxCut.val (nae3ToCut x) L = baseSum + 2 * maxNAE3SAT.optVal x := by
      have hfilt_eq : cls.countP (Clause3.evalNAE a_opt) = x.clauses.countP (Clause3.evalNAE a_opt) := by
        dsimp only [cls]; induction x.clauses with | nil => simp | cons cl cs ih =>
          rw [List.filter_cons]; by_cases ht : isTrivNAE cl = true
          · simp [ht, isTrivNAE_evalNAE_false cl ht a_opt, ih]
          · have hnt : (!isTrivNAE cl) = true := by simp [Bool.eq_false_iff.mpr ht]
            simp [hnt, List.countP_cons, ih]
      change (nae3ToCutEdges x).countP (fun e => L.getD e.1 false != L.getD e.2 false) =
        baseSum + 2 * maxNAE3SAT.optVal x
      dsimp only [nae3ToCutEdges]
      rw [countP_flatMap_eq_sum, list_map_range_sum, ← ha_eq,
        show maxNAE3SAT.val x a_opt = x.clauses.countP (Clause3.evalNAE a_opt) from rfl,
        ← hfilt_eq, list_map_eq_range_getD cls (.c1 ⟨0, false⟩)]
      calc ∑ c ∈ Finset.range m', (naeClauseCutEdges nv m' c (cls.getD c (.c1 ⟨0, false⟩))).countP _
          = ∑ c ∈ Finset.range m',
              (naePathBase (cls.getD c (.c1 ⟨0, false⟩)) +
                if (cls.getD c (.c1 ⟨0, false⟩)).evalNAE a_opt then 2 else 0) :=
            Finset.sum_congr rfl fun c hc => hL_block c (Finset.mem_range.mp hc)
        _ = baseSum + 2 * ((Finset.range m').filter fun c =>
              (cls.getD c (.c1 ⟨0, false⟩)).evalNAE a_opt = true).card := by
            rw [Finset.sum_add_distrib, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
    have hopt_lb : baseSum + 2 * maxNAE3SAT.optVal x ≤ maxCut.optVal (nae3ToCut x) :=
      hL_total ▸ maxCut.val_le_optVal hL_val
    have hS_ub : maxCut.val (nae3ToCut x) S ≤
        baseSum + 2 * maxNAE3SAT.val x ((List.range nv).map fun i => S.getD i false) := by
      set a := (List.range nv).map fun i => S.getD i false
      have hev_a : ∀ c < m', (cls.getD c (.c1 ⟨0, false⟩)).evalNAE S =
          (cls.getD c (.c1 ⟨0, false⟩)).evalNAE a := fun c hc => by
        have hm : cls.getD c (.c1 ⟨0, false⟩) ∈ x.clauses := by
          have hm1 : cls.getD c (.c1 ⟨0, false⟩) ∈ cls := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]; exact List.getElem_mem hc
          exact (List.mem_filter.mp hm1).1
        have hlt : ∀ l, (l = (cls.getD c (.c1 ⟨0, false⟩)).toTriple.1 ∨
            l = (cls.getD c (.c1 ⟨0, false⟩)).toTriple.2.1 ∨
            l = (cls.getD c (.c1 ⟨0, false⟩)).toTriple.2.2) → l.var < nv := fun l hl => by
          apply x.vars_lt _ hm
          cases hcl' : cls.getD c (.c1 ⟨0, false⟩) <;> rw [hcl'] at hl <;>
            simp [Clause3.toTriple, Clause3.lits] at hl ⊢ <;> tauto
        have he1 : ∀ l : Lit, l.var < nv → l.eval S = l.eval a := fun l hl => by
          have hvar : S.getD l.var false = a.getD l.var false := by
            dsimp only [a]
            rw [List.getD_eq_getElem?_getD (l := List.map _ _), List.getElem?_map, List.getElem?_range hl]; rfl
          simp only [Lit.eval, hvar]
        dsimp only [Clause3.evalNAE]
        rw [he1 _ (hlt _ (Or.inl rfl)), he1 _ (hlt _ (Or.inr (Or.inl rfl))), he1 _ (hlt _ (Or.inr (Or.inr rfl)))]
      have hfilt_eq : cls.countP (Clause3.evalNAE a) = x.clauses.countP (Clause3.evalNAE a) := by
        dsimp only [cls]; induction x.clauses with | nil => simp | cons cl cs ih =>
          rw [List.filter_cons]; by_cases ht : isTrivNAE cl = true
          · simp [ht, isTrivNAE_evalNAE_false cl ht a, ih]
          · have hnt : (!isTrivNAE cl) = true := by simp [Bool.eq_false_iff.mpr ht]
            simp [hnt, List.countP_cons, ih]
      change (nae3ToCutEdges x).countP (fun e => S.getD e.1 false != S.getD e.2 false) ≤
        baseSum + 2 * maxNAE3SAT.val x a
      dsimp only [nae3ToCutEdges]
      rw [countP_flatMap_eq_sum, list_map_range_sum,
        show maxNAE3SAT.val x a = x.clauses.countP (Clause3.evalNAE a) from rfl,
        ← hfilt_eq, list_map_eq_range_getD cls (.c1 ⟨0, false⟩)]
      calc ∑ c ∈ Finset.range m', (naeClauseCutEdges nv m' c (cls.getD c (.c1 ⟨0, false⟩))).countP _
          ≤ ∑ c ∈ Finset.range m', (naePathBase (cls.getD c (.c1 ⟨0, false⟩)) +
              if (cls.getD c (.c1 ⟨0, false⟩)).evalNAE a then 2 else 0) :=
            Finset.sum_le_sum fun c hc => by
              have hcl := naeClauseCutEdges_ub nv m' c (cls.getD c (.c1 ⟨0, false⟩)) S
              rwa [hev_a c (Finset.mem_range.mp hc)] at hcl
        _ = baseSum + 2 * ((Finset.range m').filter fun c =>
              (cls.getD c (.c1 ⟨0, false⟩)).evalNAE a = true).card := by
            rw [Finset.sum_add_distrib, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
    have hopt_a := maxNAE3SAT.val_le_optVal (x := x) (y := (List.range nv).map fun i => S.getD i false)
      (by dsimp only [maxNAE3SAT, nv]; simp)
    have hnat : maxNAE3SAT.optVal x - maxNAE3SAT.val x ((List.range nv).map fun i => S.getD i false) ≤
        maxCut.optVal (nae3ToCut x) - maxCut.val (nae3ToCut x) S := by omega
    have hsub1 : (maxNAE3SAT.optVal x : Rat) -
          (maxNAE3SAT.val x ((List.range nv).map fun i => S.getD i false) : Rat) =
        ((maxNAE3SAT.optVal x - maxNAE3SAT.val x ((List.range nv).map fun i => S.getD i false) : Nat) : Rat) := by
      rw [Nat.cast_sub hopt_a]
    have hvalS : maxCut.val (nae3ToCut x) S ≤ maxCut.optVal (nae3ToCut x) := by
      by_cases hvS : maxCut.valid (nae3ToCut x) S = true
      · exact maxCut.val_le_optVal hvS
      · exact Nat.le_trans hS_ub (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hopt_a) _) hopt_lb)
    have hsub2 : (maxCut.optVal (nae3ToCut x) : Rat) - (maxCut.val (nae3ToCut x) S : Rat) =
        ((maxCut.optVal (nae3ToCut x) - maxCut.val (nae3ToCut x) S : Nat) : Rat) := by
      rw [Nat.cast_sub hvalS]
    rw [hsub1, one_mul, hsub2]; exact Nat.cast_le.mpr hnat

/-- **`MAX-CUT` Completeness (`py91_maxCut_is_maxSNP_complete`):**
Simple-graph `MAX-CUT` is `MAX SNP`-complete under `L`-reductions. -/
def py91_maxCut_is_maxSNP_complete : MaxSNPComplete maxCut :=
  maxSNPComplete_of_lReduction py91_maxNAE3sat_is_maxSNP_complete maxCut_inMaxSNP py91_maxNAE3sat_to_maxCut

/-! ## Section 4: PTAS Equivalence Corollary, Verified Concrete Witnesses, and Sharpness -/

/-- **Papadimitriou–Yannakakis PTAS Equivalence Corollary (`py91_ptas_collapse`):**
If ANY of the six canonical `MAX SNP`-complete problems (`MAX-3SAT`, `MAX-3SAT(2377)`,
`MAX-2SAT`, `MAX-NAE-3SAT`, `MAX-CUT`, or `MAX-IS(7133)`) admits a polynomial-time
approximation scheme (`HasPTAS`), then EVERY problem in `MAX SNP` admits a `PTAS`. -/
def py91_ptas_collapse :
    (HasPTAS max3SAT → ∀ A : MaxOptProblem, InMaxSNP A → HasPTAS A) ×
    (HasPTAS (max3SATB ggSatBound) → ∀ A : MaxOptProblem, InMaxSNP A → HasPTAS A) ×
    (HasPTAS max2SAT → ∀ A : MaxOptProblem, InMaxSNP A → HasPTAS A) ×
    (HasPTAS maxNAE3SAT → ∀ A : MaxOptProblem, InMaxSNP A → HasPTAS A) ×
    (HasPTAS maxCut → ∀ A : MaxOptProblem, InMaxSNP A → HasPTAS A) ×
    (HasPTAS (maxISB (3 * ggSatBound + 2)) → ∀ A : MaxOptProblem, InMaxSNP A → HasPTAS A) :=
  ⟨fun hP _A hA => lReduction_preserves_ptas (maxSNP_reduces_to_of_complete hA py91_max3sat_is_maxSNP_complete).2.2 hP,
   fun hP _A hA => lReduction_preserves_ptas (maxSNP_reduces_to_of_complete hA py91_max3satB_is_maxSNP_complete).2.2 hP,
   fun hP _A hA => lReduction_preserves_ptas (maxSNP_reduces_to_of_complete hA py91_max2sat_is_maxSNP_complete).2.2 hP,
   fun hP _A hA => lReduction_preserves_ptas
     (maxSNP_reduces_to_of_complete hA py91_maxNAE3sat_is_maxSNP_complete).2.2 hP,
   fun hP _A hA => lReduction_preserves_ptas (maxSNP_reduces_to_of_complete hA py91_maxCut_is_maxSNP_complete).2.2 hP,
   fun hP _A hA => lReduction_preserves_ptas (maxSNP_reduces_to_of_complete hA py91_maxISB_is_maxSNP_complete).2.2 hP⟩

/-- Concrete GJS 10-clause `MAX-2SAT` gadget witness: when `(x₀ ∨ x₁ ∨ x₂)` is satisfied
(`a₀ = true`), `[true, false, false, false]` satisfies `7` clauses; when `(x₀ ∨ x₁ ∨ x₂)` is
unsatisfied (`a₀ = a₁ = a₂ = false`), every auxiliary bit `z ∈ Bool` satisfies at most `6`
clauses (`7` vs. `6`). -/
theorem py91_gjs10_seven_vs_six_witness :
    (gjs10 ⟨0, false⟩ ⟨1, false⟩ ⟨2, false⟩ ⟨3, false⟩).countP
        (Clause2.eval [true, false, false, false]) = 7 ∧
      ∀ b : Bool, (gjs10 ⟨0, false⟩ ⟨1, false⟩ ⟨2, false⟩ ⟨3, false⟩).countP
        (Clause2.eval [false, false, false, b]) ≤ 6 := by
  refine ⟨rfl, fun b => by cases b <;> decide⟩

/-- Explicit simple 4-cycle `C₄` instance for `MAX-CUT` and `MAX-IS-3`. -/
def cycleC4Graph : GraphInst :=
  ⟨⟨4, [(0, 1), (0, 3), (1, 2), (2, 3)], by decide⟩, by decide⟩

/-- Explicit simple triangle `K₃` instance for `MAX-CUT` and `MAX-IS-3`. -/
def triangleK3Graph : GraphInst :=
  ⟨⟨3, [(0, 1), (0, 2), (1, 2)], by decide⟩, by decide⟩

/-- Verified concrete `C₄` and `K₃` `MAX-CUT` / `MAX-IS` witnesses:
`C₄` has cut value `4` (and `4`-vertex independent set `[true, false, true, false]` of size `2`),
while `K₃` has maximum cut `2` and maximum independent set size `1`. -/
theorem py91_concrete_c4_k3_witnesses :
    maxCut.val cycleC4Graph [true, false, true, false] = 4 ∧
      isIndSetBool cycleC4Graph.val.edges [true, false, true, false] = true ∧
      maxCut.val triangleK3Graph [true, false, false] = 2 ∧
      (∀ s0 s1 s2 : Bool, maxCut.val triangleK3Graph [s0, s1, s2] ≤ 2) ∧
      (∀ s0 s1 s2 : Bool, isIndSetBool triangleK3Graph.val.edges [s0, s1, s2] = true →
        ([s0, s1, s2] : List Bool).countP (fun b => b) ≤ 1) := by
  refine ⟨rfl, rfl, rfl, fun s0 s1 s2 => ?_, fun s0 s1 s2 h => ?_⟩
  · cases s0 <;> cases s1 <;> cases s2 <;> decide
  · cases s0 <;> cases s1 <;> cases s2 <;> simp_all [isIndSetBool, triangleK3Graph]

/-- Simple complete graph `K_n` with ordered edge pairs `(u, v)` (`u < v < n`). -/
def completeGraph (n : Nat) : GraphInst :=
  ⟨⟨n, (List.range n).flatMap fun u => ((List.range n).filter fun v => decide (u < v)).map (u, ·), by
      intro e he
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at he
      rcases he with ⟨u, _, v, ⟨hv, huv⟩, rfl⟩; exact ⟨huv, hv⟩⟩,
    decide_eq_true (by
      refine List.nodup_flatMap.mpr ⟨fun _ _ =>
        (List.nodup_range.filter _).map fun _ _ h => (Prod.mk.inj h).2,
        List.nodup_range.pairwise_of_forall_ne fun _ _ _ _ hne _ hp1 hp2 => ?_⟩
      rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩; rcases List.mem_map.mp hp2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm)⟩

/-- **Sharpness Counterexample I (`IS ↔ VertexCover` Complement Ratio Failure):**
On the complete graph `K_n` (`n ≥ 2`), every independent set has size `≤ 1` (achieved by `{0}`)
whereas every valid vertex cover has size `≥ n - 1` (at most one vertex can be omitted), so
`OPT_VC(K_n) ≥ n - 1` while `OPT_IS(K_n) = 1`; consequently, NO constant `α : Rat` can satisfy
`OPT_VC(K_n) ≤ α · OPT_IS(K_n)` uniformly in `n`, and complementing even a factor-`2` vertex
cover on `K_n` (`V(K_n)` itself) yields an empty independent set (`0 < c · 1` for every `c > 0`). -/
theorem py91_is_vc_opt_ratio_sharpness :
    (∀ (n : Nat) (S : List Bool), isIndSetBool (completeGraph n).val.edges S = true →
      ((List.range n).countP fun u => S.getD u false) ≤ 1) ∧
    (∀ (n : Nat) (C : List Bool),
      ((completeGraph n).val.edges.all fun e => C.getD e.1 false || C.getD e.2 false) = true →
      n - 1 ≤ (List.range n).countP fun u => C.getD u false) ∧
    (∀ α : Rat, ∃ n : Nat, 2 ≤ n ∧ ¬ (((n - 1 : Nat) : Rat) ≤ α * (1 : Rat))) := by
  refine ⟨fun n S hS => ?_, fun n C hC => ?_, fun α => ?_⟩
  · have hno : ∀ u v, u < v → v < n → !(S.getD u false && S.getD v false) = true := fun u v huv hvn => by
      have hm : (u, v) ∈ (completeGraph n).val.edges := by
        simp only [completeGraph, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨u, by omega, v, ⟨hvn, huv⟩, rfl⟩
      simpa using List.all_eq_true.mp hS (u, v) hm
    rw [show ((List.range n).countP fun u => S.getD u false) =
        ((Finset.range n).filter fun i => S.getD i false = true).card by
      rw [list_map_eq_range_getD (List.range n) 0 fun u => S.getD u false, List.length_range]
      congr 1; ext i
      rw [Finset.mem_filter, Finset.mem_filter]
      refine and_congr_right fun hi => by
        rw [Finset.mem_range] at hi
        have hget : (List.range n).getD i 0 = i := by rw [List.getD_eq_getElem?_getD, List.getElem?_range hi]; rfl
        rw [hget]]
    exact Finset.card_le_one.mpr fun a ha b hb => by
      rw [Finset.mem_filter, Finset.mem_range] at ha hb
      rcases Nat.lt_trichotomy a b with h | rfl | h
      · have := hno a b h hb.1; rw [ha.2, hb.2] at this; cases this
      · rfl
      · have := hno b a h ha.1; rw [ha.2, hb.2] at this; cases this
  · have hcov : ∀ u v, u < v → v < n → C.getD u false = true ∨ C.getD v false = true := fun u v huv hvn => by
      have hm : (u, v) ∈ (completeGraph n).val.edges := by
        simp only [completeGraph, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨u, by omega, v, ⟨hvn, huv⟩, rfl⟩
      simpa [Bool.or_eq_true] using List.all_eq_true.mp hC (u, v) hm
    have hcompl : ((List.range n).countP fun u => C.getD u false) +
        ((List.range n).countP fun u => !(C.getD u false)) = n := by
      have haux : ∀ xs : List Nat, xs.countP (fun u => C.getD u false) +
          xs.countP (fun u => !(C.getD u false)) = xs.length := fun xs => by
        induction xs with
        | nil => simp
        | cons hd t ih =>
          rw [List.countP_cons, List.countP_cons]
          cases hb : C.getD hd false <;>
            simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
      simpa using haux (List.range n)
    have hzero_le : ((List.range n).countP fun u => !(C.getD u false)) ≤ 1 := by
      have heq : ((List.range n).countP fun u => !(C.getD u false)) =
          ((Finset.range n).filter fun i => C.getD i false = false).card := by
        rw [list_map_eq_range_getD (List.range n) 0 fun u => !(C.getD u false), List.length_range]
        congr 1; ext i; rw [Finset.mem_filter, Finset.mem_filter]
        refine and_congr_right fun hi => by
          rw [Finset.mem_range] at hi
          have hget : (List.range n).getD i 0 = i := by rw [List.getD_eq_getElem?_getD, List.getElem?_range hi]; rfl
          rw [hget]
          cases C.getD i false <;> simp
      rw [heq]
      exact Finset.card_le_one.mpr fun a ha b hb => by
        rw [Finset.mem_filter, Finset.mem_range] at ha hb
        rcases Nat.lt_trichotomy a b with h | rfl | h
        · rcases hcov a b h hb.1 with ht | ht <;> [rw [ha.2] at ht; rw [hb.2] at ht] <;> cases ht
        · rfl
        · rcases hcov b a h ha.1 with ht | ht <;> [rw [hb.2] at ht; rw [ha.2] at ht] <;> cases ht
    omega
  · rcases exists_nat_gt α with ⟨m, hm⟩
    refine ⟨m + 2, by omega, fun h => ?_⟩
    have hm' : (m : Rat) < ((m + 2 - 1 : Nat) : Rat) := by exact_mod_cast (by omega : m < m + 2 - 1)
    linarith

/-- **Sharpness Counterexample II (Exact Threshold `(α, β, c)` Failure):**
Re-exports `lReduction_const_approx_gap_sharpness`: whenever `α * β * (1 - c) = 1`, a
valid `c`-approximation for `B` can pull back under a genuine `(α, β)` `L`-reduction to value
`0 < c' * OPT_A` for every `c' > 0`. -/
theorem py91_lred_gap_threshold_sharpness (k : Nat) (hk : 2 ≤ k) :
    Nonempty (Σ' (red : LReduction (probGapA k) (probGapB k) 1 (k : Rat))
        (algB : ConstApprox (probGapB k) (((k : Rat) - 1) / (k : Rat))),
      PLift ((1 : Rat) * (k : Rat) * (1 - (((k : Rat) - 1) / (k : Rat))) = 1 ∧
        ∀ c : Rat, 0 < c →
          ((probGapA k).val (1 : Nat) (red.g (1 : Nat) (algB.alg (red.f (1 : Nat)))) : Rat) <
            c * ((probGapA k).optVal (1 : Nat) : Rat))) :=
  ⟨lReduction_const_approx_gap_sharpness k hk⟩

end PNP.PY91
