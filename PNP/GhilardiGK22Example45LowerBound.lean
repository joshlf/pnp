/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GhilardiGK22CompletionTheorem

/-!
# Ghilardi-Gianola-Kapur (2022) Example 4.5 Exponential Lower Bound

This module establishes the Example 4.5 exponential lower bound and Footnote 6 counter-witness
for the standalone zero-Mathlib formalization of:
- Silvio Ghilardi, Alessandro Gianola, and Deepak Kapur,
  *"Uniform Interpolants in EUF: Algorithms using DAG-representations"*,
  *Logical Methods in Computer Science* **18**(2:2), pp. 2:1-2:24 (2022),
  `doi:10.46298/lmcs-18(2:2)2022`, `arXiv:2002.09784v3`.

## Contents

- Parametric `K_N` family (`ex45Sig`, `Ex45Z`, `ex45Lits`) and structural closure invariant
  (`Ex45ClauseShape`, `ex45_condS3_shape`).
- Absence of conditional definitions (`ex45_zero_cond_dags`).
- Exact bijection between minimal `L_0`-clauses of `condS3 (ex45Lits N)` and simple `1 -> N`
  paths in `K_N` (`ex45_pathClause_mem_condS3`, `ex45_L0_clause_is_simplePath`,
  `ex45L0Clauses_length_eq`).
- Exponential lower bound `2 ^ (N - 2) <= (ex45L0Clauses N).length` (`ex45_exp_lower_bound`)
  and exact counts `1, 2, 5, 16` for `N = 2..5` (`ex45_exact_counts_2_to_5`).
- Negative Control `NC2` (`nc2_footnote6_clique_not_minimal`, `nc2_footnote6_concrete_n3`),
  proving that the Paper Footnote 6 clique clause is strictly subsumed for `|X| >= 3`.
-/

set_option autoImplicit false

namespace PNP.GhilardiGK22Example45LowerBound

open PNP.Huet80AbstractRewritingCore
open PNP.GhilardiGK22EUFSyntaxAndDagCore
open PNP.GhilardiGK22TableauxAlgorithmCore
open PNP.GhilardiGK22CondDagSaturationCore
open PNP.GhilardiGK22CompletionTheorem

/-! ## Section 1: Example 4.5 Exponential Lower Bound and Footnote 6 Counter-Witness -/

/-- Exact membership characterization for `List.range' s n`. -/
theorem mem_range'_iff (s n x : Nat) :
    Membership.mem (List.range' s n) x <-> s <= x /\ x < s + n := by
  rw [List.mem_range']
  constructor
  . intro h; cases h with | intro k hk => omega
  . intro h; exact Exists.intro (x - s) (by omega)

/-- Any singleton list `[x]` is `Nodup`. -/
theorem list_nodup_singleton {alpha : Type} (x : alpha) : [x].Nodup :=
  List.nodup_cons.mpr (And.intro (by simp) List.nodup_nil)

/-- Mapping an injective function over a `Nodup` list preserves `Nodup`. -/
theorem list_nodup_map_of_inj {alpha beta : Type} (f : alpha -> beta)
    (hinj : forall x y, f x = f y -> x = y) :
    (l : List alpha) -> l.Nodup -> (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: rest, hnd => by
    have hnc := List.nodup_cons.mp hnd
    refine List.nodup_cons.mpr (And.intro (fun hm => ?_) (list_nodup_map_of_inj f hinj rest hnc.2))
    cases List.mem_map.mp hm with
    | intro b hb => rw [hinj b a hb.2] at hb; exact hnc.1 hb.1

/-- `getLast?` of `l1 ++ l2` equals `l2.getLast?` whenever `l2` is non-empty. -/
theorem list_getLast?_append_of_ne_nil {alpha : Type} :
    (l1 l2 : List alpha) -> Not (l2 = []) -> (l1 ++ l2).getLast? = l2.getLast?
  | [], _, _ => rfl
  | a :: rest, l2, hne => by
    have hne' : Not (rest ++ l2 = []) := fun h => hne (List.append_eq_nil_iff.mp h).2
    simp only [List.cons_append, List.getLast?_cons_of_ne_nil hne']
    exact list_getLast?_append_of_ne_nil rest l2 hne

/-- Binary function symbols for Paper Example 4.5: `f` and `h_{i,j}` for edges `1 <= i < j <= N`. -/
inductive Ex45Sym : Type where
  -- Binary target symbol `f`.
  | f
  -- Edge gadget symbol `h_{i,j}`.
  | h (i j : Nat)
  deriving DecidableEq

/-- Functional signature for Paper Example 4.5 where every symbol has arity `2`. -/
def ex45Sig : Sig where
  Sym := Ex45Sym
  arity := fun _ => 2
  decEq := inferInstance

/-- Parameter variables for Paper Example 4.5: `z_0, z'_0` and edge pairs `z_{i,j}, z'_{i,j}`. -/
inductive Ex45Z : Type where
  -- Parameter `z_0`.
  | z0
  -- Parameter `z'_0`.
  | z0p
  -- Left edge parameter `z_{i,j}`.
  | zL (i j : Nat)
  -- Right edge parameter `z'_{i,j}`.
  | zR (i j : Nat)
  deriving DecidableEq

/-- Construct a binary `FlatApp` in `ex45Sig` from two variable arguments. -/
def mkEx45App (s : Ex45Sym) (a b : Sum Nat Ex45Z) : FlatApp ex45Sig (Sum Nat Ex45Z) :=
  FlatApp.mk s (fun idx => if idx.val = 0 then a else b)

/-- Ordered edge list `{(i, j) | 1 <= i < j <= N}` of the complete graph `K_N`. -/
def ex45Edges (N : Nat) : List (Prod Nat Nat) :=
  (List.range' 1 N).flatMap (fun i =>
    (List.range' (i + 1) (N - i)).map (fun j => (i, j)))

/-- Exact membership characterization for `ex45Edges N`. -/
theorem mem_ex45Edges_iff (N i j : Nat) :
    Membership.mem (ex45Edges N) (i, j) <-> 1 <= i /\ i < j /\ j <= N := by
  unfold ex45Edges
  simp only [List.mem_flatMap, List.mem_map, mem_range'_iff, Prod.mk.injEq]
  constructor
  . intro h
    cases h with | intro a ha => cases ha.2 with | intro b hb =>
      rw [<- hb.2.1, <- hb.2.2]
      have h1 := ha.1; have h2 := hb.1; omega
  . intro h
    cases h with | intro h1 h23 => cases h23 with | intro h2 h3 =>
      exact Exists.intro i (And.intro (by omega) (Exists.intro j (And.intro (by omega) (And.intro rfl rfl))))

/-- Flat constraint literals of Paper Example 4.5 for size parameter `N`:
`f(e_0, e_1) = z_0`, `f(e_0, e_N) = z'_0`, and `h_{i,j}(e_0, z_{i,j}) = e_i`,
`h_{i,j}(e_0, z'_{i,j}) = e_j` for all `1 <= i < j <= N`. -/
def ex45Lits (N : Nat) : List (FlatLit ex45Sig (Sum Nat Ex45Z)) :=
  [.appEq (mkEx45App .f (.inl 0) (.inl 1)) (.inr .z0),
   .appEq (mkEx45App .f (.inl 0) (.inl N)) (.inr .z0p)] ++
  (ex45Edges N).flatMap (fun e =>
    [.appEq (mkEx45App (.h e.1 e.2) (.inl 0) (.inr (.zL e.1 e.2))) (.inl e.1),
     .appEq (mkEx45App (.h e.1 e.2) (.inl 0) (.inr (.zR e.1 e.2))) (.inl e.2)])

/-- Canonical parameter equality pair `z_{i,j} = z'_{i,j}` for ordered edge `(i, j)`. -/
def ex45EdgePair (zPool : List Ex45Z) (i j : Nat) : Prod (Sum Nat Ex45Z) (Sum Nat Ex45Z) :=
  canonVarEq zPool (.inr (.zL i j)) (.inr (.zR i j))

/-- Canonical unordered edge equality pair for endpoints `u, v` (symmetric in `u, v`). -/
def ex45UndirEdge (zPool : List Ex45Z) (u v : Nat) : Prod (Sum Nat Ex45Z) (Sum Nat Ex45Z) :=
  ex45EdgePair zPool (min u v) (max u v)

/-- Symmetry of `ex45UndirEdge`. -/
theorem ex45UndirEdge_comm (zPool : List Ex45Z) (u v : Nat) :
    ex45UndirEdge zPool u v = ex45UndirEdge zPool v u := by
  unfold ex45UndirEdge; rw [Nat.min_comm, Nat.max_comm]

/-- Canonical target equality pair `z_0 = z'_0`. -/
def ex45Z0Pair (zPool : List Ex45Z) : Prod (Sum Nat Ex45Z) (Sum Nat Ex45Z) :=
  canonVarEq zPool (.inr .z0) (.inr .z0p)

/-- Injectivity of `ex45EdgePair zPool`: equal edge pairs come from the exact same ordered edge. -/
theorem ex45EdgePair_inj (zPool : List Ex45Z) {i1 j1 i2 j2 : Nat}
    (h : ex45EdgePair zPool i1 j1 = ex45EdgePair zPool i2 j2) :
    i1 = i2 /\ j1 = j2 := by
  unfold ex45EdgePair canonVarEq at h
  by_cases h1 : varRank zPool (.inr (.zR i1 j1)) < varRank zPool (.inr (.zL i1 j1))
  . by_cases h2 : varRank zPool (.inr (.zR i2 j2)) < varRank zPool (.inr (.zL i2 j2))
    . simp only [h1, h2, ite_true, Prod.mk.injEq, Sum.inr.injEq, Ex45Z.zL.injEq] at h; exact h.1
    . simp only [h1, h2, ite_true, ite_false, Prod.mk.injEq, Sum.inr.injEq] at h; cases h.1
  . by_cases h2 : varRank zPool (.inr (.zR i2 j2)) < varRank zPool (.inr (.zL i2 j2))
    . simp only [h1, h2, ite_false, ite_true, Prod.mk.injEq, Sum.inr.injEq] at h; cases h.1
    . simp only [h1, h2, ite_false, Prod.mk.injEq, Sum.inr.injEq, Ex45Z.zR.injEq] at h; exact h.1

/-- Every parameter `z_0, z'_0, z_{i,j}, z'_{i,j}` for `1 <= i < j <= N` lies in
`condZPool (ex45Lits N)`. -/
theorem ex45_params_in_zPool (N : Nat) :
    Membership.mem (condZPool (ex45Lits N)) .z0 /\
    Membership.mem (condZPool (ex45Lits N)) .z0p /\
    (forall i j, 1 <= i -> i < j -> j <= N ->
      Membership.mem (condZPool (ex45Lits N)) (.zL i j) /\
      Membership.mem (condZPool (ex45Lits N)) (.zR i j)) := by
  have hz0 : Membership.mem (condZPool (ex45Lits N)) .z0 :=
    varInPool_of_mem_lits (ex45Lits N) (l := .appEq (mkEx45App .f (.inl 0) (.inl 1)) (.inr .z0))
      (v := .inr .z0) (by simp [ex45Lits]) (by simp [FlatLit.varList])
  have hz0p : Membership.mem (condZPool (ex45Lits N)) .z0p :=
    varInPool_of_mem_lits (ex45Lits N) (l := .appEq (mkEx45App .f (.inl 0) (.inl N)) (.inr .z0p))
      (v := .inr .z0p) (by simp [ex45Lits]) (by simp [FlatLit.varList])
  refine And.intro hz0 (And.intro hz0p (fun i j hi hij hj => ?_))
  have hedge : Membership.mem (ex45Edges N) (i, j) := (mem_ex45Edges_iff N i j).mpr (And.intro hi (And.intro hij hj))
  have hl1 : Membership.mem (ex45Lits N)
      (.appEq (mkEx45App (.h i j) (.inl 0) (.inr (.zL i j))) (.inl i)) := by
    unfold ex45Lits; apply List.mem_append_right
    exact List.mem_flatMap.mpr (Exists.intro (i, j) (And.intro hedge (List.mem_cons_self ..)))
  have hl2 : Membership.mem (ex45Lits N)
      (.appEq (mkEx45App (.h i j) (.inl 0) (.inr (.zR i j))) (.inl j)) := by
    unfold ex45Lits; apply List.mem_append_right
    exact List.mem_flatMap.mpr (Exists.intro (i, j)
      (And.intro hedge (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  refine And.intro (varInPool_of_mem_lits (ex45Lits N) hl1 (v := .inr (.zL i j)) ?_)
    (varInPool_of_mem_lits (ex45Lits N) hl2 (v := .inr (.zR i j)) ?_)
  . simp only [FlatLit.varList, List.mem_cons, mem_finToList]
    exact Or.inr (Exists.intro (Fin.mk 1 (Nat.lt_succ_self 1)) rfl)
  . simp only [FlatLit.varList, List.mem_cons, mem_finToList]
    exact Or.inr (Exists.intro (Fin.mk 1 (Nat.lt_succ_self 1)) rfl)

/-- Every `ex45EdgePair` is a `ValidCanonPair` relative to `condZPool (ex45Lits N)`. -/
theorem ex45EdgePair_validCanon {N i j : Nat} (hi : 1 <= i) (hij : i < j) (hj : j <= N) :
    ValidCanonPair (condZPool (ex45Lits N)) (ex45EdgePair (condZPool (ex45Lits N)) i j) := by
  have hz := (ex45_params_in_zPool N).2.2 i j hi hij hj
  exact validCanonPair_canonVarEq _ hz.1 hz.2 (fun h => by cases h)

/-- Structural shape invariant for antecedent pairs in Paper Example 4.5. -/
def Ex45PairShape (N : Nat) (zPool : List Ex45Z) (p : Prod (Sum Nat Ex45Z) (Sum Nat Ex45Z)) : Prop :=
  (Exists fun i => Exists fun j => 1 <= i /\ i < j /\ j <= N /\ p = ex45EdgePair zPool i j) \/
  (Exists fun a => Exists fun b => 1 <= b /\ b < a /\ a <= N /\ p = (.inl a, .inl b))

/-- Structural shape invariant for clause heads in Paper Example 4.5. -/
def Ex45HeadShape (N : Nat) (zPool : List Ex45Z) (h : HornHead ex45Sig Ex45Z) : Prop :=
  (Exists fun t => Exists fun rhs =>
    h = .appEq t rhs /\ t.args (Fin.mk 0 (Nat.zero_lt_succ 1)) = .inl 0) \/
  (Exists fun a => Exists fun b => 1 <= b /\ b < a /\ a <= N /\ h = .varEq (.inl a) (.inl b)) \/
  (h = .varEq (ex45Z0Pair zPool).1 (ex45Z0Pair zPool).2)

/-- Combined structural clause invariant for Paper Example 4.5. -/
def Ex45ClauseShape (N : Nat) (zPool : List Ex45Z) (c : HornClause ex45Sig Ex45Z) : Prop :=
  (forall p, Membership.mem c.ant p -> Ex45PairShape N zPool p) /\ Ex45HeadShape N zPool c.head

/-- Every literal of `ex45Lits N` is one of the two `f`-literals or an `h_{i,j}` edge literal. -/
theorem mem_ex45Lits_cases {N : Nat} {l : FlatLit ex45Sig (Sum Nat Ex45Z)}
    (hl : Membership.mem (ex45Lits N) l) :
    l = .appEq (mkEx45App .f (.inl 0) (.inl 1)) (.inr .z0) \/
    l = .appEq (mkEx45App .f (.inl 0) (.inl N)) (.inr .z0p) \/
    Exists fun i => Exists fun j => 1 <= i /\ i < j /\ j <= N /\
      (l = .appEq (mkEx45App (.h i j) (.inl 0) (.inr (.zL i j))) (.inl i) \/
       l = .appEq (mkEx45App (.h i j) (.inl 0) (.inr (.zR i j))) (.inl j)) := by
  unfold ex45Lits at hl
  cases List.mem_append.mp hl with
  | inl h1 =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    cases h1 with | inl ha => exact Or.inl ha | inr hb => exact Or.inr (Or.inl hb)
  | inr h2 =>
    cases List.mem_flatMap.mp h2 with
    | intro e he =>
      have hed := (mem_ex45Edges_iff N e.1 e.2).mp he.1
      have hm := he.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      exact Or.inr (Or.inr (Exists.intro e.1 (Exists.intro e.2
        (And.intro hed.1 (And.intro hed.2.1 (And.intro hed.2.2 hm))))))

/-- Helper: compute `appPairClause` on two `mkEx45App` terms with equal first argument `e_0`. -/
theorem appPairClause_mkEx45App (zPool : List Ex45Z) (s : Ex45Sym)
    (b1 r1 b2 r2 : Sum Nat Ex45Z) (hr : Not (r1 = r2)) (hb : Not (b1 = b2)) :
    appPairClause zPool (mkEx45App s (.inl 0) b1) r1 (mkEx45App s (.inl 0) b2) r2 =
      some { ant := [canonVarEq zPool b1 b2],
             head := .varEq (canonVarEq zPool r1 r2).1 (canonVarEq zPool r1 r2).2 } := by
  unfold appPairClause; dsimp only [mkEx45App]
  cases hdec : @decEq ex45Sig.Sym (instDecidableEqSigSym ex45Sig) s s with
  | isFalse hne => exact False.elim (hne rfl)
  | isTrue _ =>
    simp only [hr, ite_false]
    have hraw : finToList (fun i : Fin 2 =>
        (if i.val = 0 then (Sum.inl 0 : Sum Nat Ex45Z) else b1,
         if i.val = 0 then (Sum.inl 0 : Sum Nat Ex45Z) else b2)) =
        [(.inl 0, .inl 0), (b1, b2)] := rfl
    change some (HornClause.mk (normAnt zPool (finToList (fun i : Fin 2 =>
        (if i.val = 0 then (Sum.inl 0 : Sum Nat Ex45Z) else b1,
         if i.val = 0 then (Sum.inl 0 : Sum Nat Ex45Z) else b2))))
        (.varEq (canonVarEq zPool r1 r2).1 (canonVarEq zPool r1 r2).2)) = _
    rw [hraw]; simp only [normAnt, ite_true, hb, ite_false, insertPair]

/-- Helper: `appPairClause` returns `none` when symbols differ. -/
theorem appPairClause_ne_sym (zPool : List Ex45Z) (t1 t2 : FlatApp ex45Sig (Sum Nat Ex45Z))
    (r1 r2 : Sum Nat Ex45Z) (hne : Not (t1.sym = t2.sym)) :
    appPairClause zPool t1 r1 t2 r2 = none := by
  unfold appPairClause
  cases hdec : decEq t1.sym t2.sym with
  | isFalse _ => rfl
  | isTrue h => exact False.elim (hne h)

/-- Helper: `appPairClause` returns `none` when right-hand sides coincide. -/
theorem appPairClause_eq_rhs (zPool : List Ex45Z) (t1 t2 : FlatApp ex45Sig (Sum Nat Ex45Z))
    (r : Sum Nat Ex45Z) : appPairClause zPool t1 r t2 r = none := by
  unfold appPairClause
  cases hdec : decEq t1.sym t2.sym with
  | isFalse _ => rfl
  | isTrue _ => simp

/-- Every Step 1 clause of `ex45Lits N` (`N >= 2`) satisfies `Ex45ClauseShape`. -/
theorem ex45_step1_shape {N : Nat} (hN : 2 <= N) :
    forall c, Membership.mem (step1Clauses (condZPool (ex45Lits N)) (ex45Lits N)) c ->
      Ex45ClauseShape N (condZPool (ex45Lits N)) c := by
  let zPool := condZPool (ex45Lits N)
  intro c hc
  unfold step1Clauses at hc; rw [mem_dedup, List.mem_append] at hc
  cases hc with
  | inl hbase =>
    cases List.mem_filterMap.mp hbase with
    | intro l hl =>
      cases mem_ex45Lits_cases hl.1 with
      | inl h1 =>
        rw [h1] at hl; unfold litToClause at hl; rw [<- Option.some.inj hl.2]
        exact And.intro (fun _ h => by cases h) (Or.inl (Exists.intro _ (Exists.intro _ (And.intro rfl rfl))))
      | inr h2 => cases h2 with
        | inl h3 =>
          rw [h3] at hl; unfold litToClause at hl; rw [<- Option.some.inj hl.2]
          exact And.intro (fun _ h => by cases h) (Or.inl (Exists.intro _ (Exists.intro _ (And.intro rfl rfl))))
        | inr h4 =>
          cases h4 with | intro i hi => cases hi with | intro j hj =>
            cases hj.2.2.2 with
            | inl h5 =>
              rw [h5] at hl; unfold litToClause at hl; rw [<- Option.some.inj hl.2]
              exact And.intro (fun _ h => by cases h) (Or.inl (Exists.intro _ (Exists.intro _ (And.intro rfl rfl))))
            | inr h6 =>
              rw [h6] at hl; unfold litToClause at hl; rw [<- Option.some.inj hl.2]
              exact And.intro (fun _ h => by cases h) (Or.inl (Exists.intro _ (Exists.intro _ (And.intro rfl rfl))))
  | inr hpairs =>
    cases List.mem_flatMap.mp hpairs with
    | intro l1 hl1 =>
      cases l1 with
      | varEq _ _ => cases hl1.2
      | varNeq _ _ => cases hl1.2
      | appEq t1 r1 =>
        cases List.mem_filterMap.mp hl1.2 with
        | intro l2 hl2 =>
          cases l2 with
          | varEq _ _ => cases hl2.2
          | varNeq _ _ => cases hl2.2
          | appEq t2 r2 =>
            dsimp only at hl2
            have h1 := mem_ex45Lits_cases hl1.1
            have h2 := mem_ex45Lits_cases hl2.1
            have h1N : 1 < N := by omega
            have hne1N : Not ((Sum.inl 1 : Sum Nat Ex45Z) = .inl N) := fun h => by have := Sum.inl.inj h; omega
            have hneN1 : Not ((Sum.inl N : Sum Nat Ex45Z) = .inl 1) := fun h => hne1N h.symm
            have hneZ0 : Not ((Sum.inr Ex45Z.z0 : Sum Nat Ex45Z) = .inr .z0p) := fun h => by cases h
            have hz0 := (ex45_params_in_zPool N).1
            have hz0p := (ex45_params_in_zPool N).2.1
            cases h1 with
            | inl hf1 =>
              cases hf1; cases h2 with
              | inl hf2 => cases hf2; rw [appPairClause_eq_rhs] at hl2; cases hl2.2
              | inr h2r => cases h2r with
                | inl hf2 =>
                  cases hf2
                  rw [appPairClause_mkEx45App zPool .f (.inl 1) (.inr .z0) (.inl N) (.inr .z0p) hneZ0 hne1N] at hl2
                  rw [<- Option.some.inj hl2.2, canonVarEq_inl_inl_lt zPool h1N]
                  refine And.intro (fun p hp => ?_) (Or.inr (Or.inr rfl))
                  simp only [List.mem_singleton] at hp
                  exact Or.inr (Exists.intro N (Exists.intro 1
                    (And.intro (Nat.le_refl 1) (And.intro h1N (And.intro (Nat.le_refl N) hp)))))
                | inr hh2 =>
                  cases hh2 with | intro i hi => cases hi with | intro j hj =>
                    cases hj.2.2.2 with
                    | inl h5 => cases h5; rw [appPairClause_ne_sym _ _ _ _ _ (fun h => by cases h)] at hl2; cases hl2.2
                    | inr h6 => cases h6; rw [appPairClause_ne_sym _ _ _ _ _ (fun h => by cases h)] at hl2; cases hl2.2
            | inr h1r => cases h1r with
              | inl hf1 =>
                cases hf1; cases h2 with
                | inl hf2 =>
                  cases hf2
                  rw [appPairClause_mkEx45App zPool .f (.inl N) (.inr .z0p) (.inl 1) (.inr .z0)
                    (fun h => hneZ0 h.symm) hneN1] at hl2
                  rw [<- Option.some.inj hl2.2, canonVarEq_inl_inl_gt zPool h1N]
                  refine And.intro (fun p hp => ?_) (Or.inr (Or.inr (by
                    unfold ex45Z0Pair
                    rw [canonVarEq_comm zPool (a := .inr .z0p) (b := .inr .z0) hz0p hz0])))
                  simp only [List.mem_singleton] at hp
                  exact Or.inr (Exists.intro N (Exists.intro 1
                    (And.intro (Nat.le_refl 1) (And.intro h1N (And.intro (Nat.le_refl N) hp)))))
                | inr h2r => cases h2r with
                  | inl hf2 => cases hf2; rw [appPairClause_eq_rhs] at hl2; cases hl2.2
                  | inr hh2 =>
                    cases hh2 with | intro i hi => cases hi with | intro j hj =>
                      cases hj.2.2.2 with
                      | inl h5 =>
                        cases h5; rw [appPairClause_ne_sym _ _ _ _ _ (fun h => by cases h)] at hl2; cases hl2.2
                      | inr h6 =>
                        cases h6; rw [appPairClause_ne_sym _ _ _ _ _ (fun h => by cases h)] at hl2; cases hl2.2
              | inr hh1 =>
                cases hh1 with | intro i1 hi1 => cases hi1 with | intro j1 hj1 =>
                  cases h2 with
                  | inl hf2 =>
                    cases hf2; cases hj1.2.2.2 with
                    | inl h5 => cases h5; rw [appPairClause_ne_sym _ _ _ _ _ (fun h => by cases h)] at hl2; cases hl2.2
                    | inr h6 => cases h6; rw [appPairClause_ne_sym _ _ _ _ _ (fun h => by cases h)] at hl2; cases hl2.2
                  | inr h2r => cases h2r with
                    | inl hf2 =>
                      cases hf2; cases hj1.2.2.2 with
                      | inl h5 =>
                        cases h5; rw [appPairClause_ne_sym _ _ _ _ _ (fun h => by cases h)] at hl2; cases hl2.2
                      | inr h6 =>
                        cases h6; rw [appPairClause_ne_sym _ _ _ _ _ (fun h => by cases h)] at hl2; cases hl2.2
                    | inr hh2 =>
                      cases hh2 with | intro i2 hi2 => cases hi2 with | intro j2 hj2 =>
                        by_cases hsym : Ex45Sym.h i1 j1 = Ex45Sym.h i2 j2
                        . cases hsym
                          have hz1 := (ex45_params_in_zPool N).2.2 i1 j1 hj1.1 hj1.2.1 hj1.2.2.1
                          have hneIJ : Not ((Sum.inl i1 : Sum Nat Ex45Z) = .inl j1) := fun h => by
                            have := Sum.inl.inj h; omega
                          have hneZLR : Not ((Sum.inr (Ex45Z.zL i1 j1) : Sum Nat Ex45Z) = .inr (.zR i1 j1)) :=
                            fun h => by cases h
                          cases hj1.2.2.2 with
                          | inl h1L => cases h1L; cases hj2.2.2.2 with
                            | inl h2L => cases h2L; rw [appPairClause_eq_rhs] at hl2; cases hl2.2
                            | inr h2R =>
                              cases h2R
                              rw [appPairClause_mkEx45App zPool (.h i1 j1) _ _ _ _ hneIJ hneZLR] at hl2
                              rw [<- Option.some.inj hl2.2, canonVarEq_inl_inl_lt zPool hj1.2.1]
                              refine And.intro (fun p hp => ?_) (Or.inr (Or.inl (Exists.intro j1 (Exists.intro i1
                                (And.intro hj1.1 (And.intro hj1.2.1 (And.intro hj1.2.2.1 rfl)))))))
                              simp only [List.mem_singleton] at hp
                              exact Or.inl (Exists.intro i1 (Exists.intro j1
                                (And.intro hj1.1 (And.intro hj1.2.1 (And.intro hj1.2.2.1 hp)))))
                          | inr h1R => cases h1R; cases hj2.2.2.2 with
                            | inr h2R => cases h2R; rw [appPairClause_eq_rhs] at hl2; cases hl2.2
                            | inl h2L =>
                              cases h2L
                              rw [appPairClause_mkEx45App zPool (.h i1 j1) _ _ _ _
                                (fun h => hneIJ h.symm) (fun h => hneZLR h.symm)] at hl2
                              rw [<- Option.some.inj hl2.2, canonVarEq_inl_inl_gt zPool hj1.2.1]
                              refine And.intro (fun p hp => ?_) (Or.inr (Or.inl (Exists.intro j1 (Exists.intro i1
                                (And.intro hj1.1 (And.intro hj1.2.1 (And.intro hj1.2.2.1 rfl)))))))
                              simp only [List.mem_singleton] at hp
                              rw [hp]
                              exact Or.inl (Exists.intro i1 (Exists.intro j1
                                (And.intro hj1.1 (And.intro hj1.2.1 (And.intro hj1.2.2.1
                                  (canonVarEq_comm zPool (a := .inr (.zR i1 j1)) (b := .inr (.zL i1 j1))
                                    hz1.2 hz1.1))))))
                        . cases hj1.2.2.2 with
                          | inl h1L => cases h1L; cases hj2.2.2.2 with
                            | inl h2L => cases h2L; rw [appPairClause_ne_sym _ _ _ _ _ hsym] at hl2; cases hl2.2
                            | inr h2R => cases h2R; rw [appPairClause_ne_sym _ _ _ _ _ hsym] at hl2; cases hl2.2
                          | inr h1R => cases h1R; cases hj2.2.2.2 with
                            | inl h2L => cases h2L; rw [appPairClause_ne_sym _ _ _ _ _ hsym] at hl2; cases hl2.2
                            | inr h2R => cases h2R; rw [appPairClause_ne_sym _ _ _ _ _ hsym] at hl2; cases hl2.2

/-- `Step2Rewrite` preserves `Ex45ClauseShape` (`e_0` is never rewritten because every oriented rule
`e_j = e_i` has `1 <= i < j <= N`, hence `j >= 2 > 0`). -/
theorem ex45_step2Rewrite_shape {N : Nat} {r C c' : HornClause ex45Sig Ex45Z}
    (hstep : Step2Rewrite (condZPool (ex45Lits N)) r C c')
    (hrS : Ex45ClauseShape N (condZPool (ex45Lits N)) r)
    (hCS : Ex45ClauseShape N (condZPool (ex45Lits N)) C) :
    Ex45ClauseShape N (condZPool (ex45Lits N)) c' := by
  let zPool := condZPool (ex45Lits N)
  have hPairNorm : forall p, Ex45PairShape N zPool p -> canonVarEq zPool p.1 p.2 = p := fun p hp => by
    cases hp with
    | inl he =>
      cases he with | intro i hi => cases hi with | intro j hj =>
        rw [hj.2.2.2]
        exact canonVarEq_of_validCanonPair zPool (ex45EdgePair_validCanon hj.1 hj.2.1 hj.2.2.1)
    | inr hv =>
      cases hv with | intro a ha => cases ha with | intro b hb =>
        rw [hb.2.2.2]; exact canonVarEq_inl_inl_gt zPool hb.2.1
  have hZ0_ne_inl : forall (a b : Sum Nat Ex45Z),
      ((Exists fun k => a = .inl k) \/ (Exists fun k => b = .inl k)) ->
      Not (HornHead.varEq (sig := ex45Sig) a b = .varEq (ex45Z0Pair zPool).1 (ex45Z0Pair zPool).2) := by
    intro a b hab heq
    unfold ex45Z0Pair canonVarEq at heq
    by_cases hc : varRank zPool (.inr .z0p) < varRank zPool (.inr .z0)
    . simp only [hc, ite_true] at heq
      cases heq
      cases hab with
      | inl h => cases h with | intro _ hk => cases hk
      | inr h => cases h with | intro _ hk => cases hk
    . simp only [hc, ite_false] at heq
      cases heq
      cases hab with
      | inl h => cases h with | intro _ hk => cases hk
      | inr h => cases h with | intro _ hk => cases hk
  have hRuleBounds : forall j i, r.head = .varEq (.inl j) (.inl i) ->
      1 <= i /\ i < j /\ j <= N := fun j i hr => by
    cases hrS.2 with
    | inl ha => cases ha with | intro _ ht => cases ht with | intro _ hh => rw [hr] at hh; cases hh.1
    | inr h2 => cases h2 with
      | inl hv =>
        cases hv with | intro a ha => cases ha with | intro b hb =>
          rw [hr] at hb; cases hb.2.2.2; exact And.intro hb.1 (And.intro hb.2.1 hb.2.2.1)
      | inr hz =>
        rw [hr] at hz
        exact False.elim (hZ0_ne_inl (.inl j) (.inl i) (Or.inl (Exists.intro j rfl)) hz)
  have hMergeAnt : forall x, Membership.mem (normAnt zPool (r.ant ++ C.ant)) x ->
      Ex45PairShape N zPool x := fun x hx => by
    cases (mem_normAnt_iff zPool _ x).mp hx with
    | intro p hp =>
      have hpS : Ex45PairShape N zPool p := match List.mem_append.mp hp.1 with
        | Or.inl h1 => hrS.1 p h1
        | Or.inr h2 => hCS.1 p h2
      rw [hp.2.2, hPairNorm p hpS]; exact hpS
  cases hstep with
  | @antPos j i hr hij q hq u v hquv =>
    have hji := hRuleBounds j i hr
    have hqS := hCS.1 q hq
    have hvB : Exists fun kv => v = .inl kv /\ 1 <= kv /\ kv <= N := by
      cases hqS with
      | inl he =>
        cases he with | intro a ha => cases ha with | intro b hb =>
          exfalso; have hqb := hb.2.2.2; unfold ex45EdgePair canonVarEq at hqb
          by_cases hc : varRank (condZPool (ex45Lits N)) (.inr (.zR a b)) <
              varRank (condZPool (ex45Lits N)) (.inr (.zL a b))
          . simp only [hc, ite_true] at hqb
            cases hquv with | inl h1 => rw [hqb] at h1; cases h1.1 | inr h2 => rw [hqb] at h2; cases h2.1
          . simp only [hc, ite_false] at hqb
            cases hquv with | inl h1 => rw [hqb] at h1; cases h1.1 | inr h2 => rw [hqb] at h2; cases h2.1
      | inr hv =>
        cases hv with | intro a ha => cases ha with | intro b hb =>
          cases hquv with
          | inl h1 =>
            rw [hb.2.2.2] at h1
            have hu : u = .inl b := (Prod.mk.inj h1.1).2.symm
            exact Exists.intro b (And.intro (h1.2.trans hu)
              (And.intro hb.1 (by have := hb.2.1; have := hb.2.2.1; omega)))
          | inr h2 =>
            rw [hb.2.2.2] at h2
            have hu : u = .inl a := (Prod.mk.inj h2.1).1.symm
            exact Exists.intro a (And.intro (h2.2.trans hu)
              (And.intro (by have := hb.1; have := hb.2.1; omega) hb.2.2.1))
    refine And.intro (fun x hx => ?_) hCS.2
    cases (mem_normAnt_iff zPool _ x).mp hx with
    | intro p hp =>
      cases List.mem_append.mp hp.1 with
      | inl h1 => rw [hp.2.2, hPairNorm p (hrS.1 p h1)]; exact hrS.1 p h1
      | inr h2 =>
        cases List.mem_cons.mp h2 with
        | inl heq =>
          cases hvB with | intro kv hkv =>
            rw [heq, hkv.1] at hp
            have hne : Not (i = kv) := fun h => hp.2.1 (congrArg Sum.inl h)
            by_cases hlt : i < kv
            . rw [hp.2.2, canonVarEq_inl_inl_lt zPool hlt]
              exact Or.inr (Exists.intro kv (Exists.intro i
                (And.intro hji.1 (And.intro hlt (And.intro hkv.2.2 rfl)))))
            . have hlt' : kv < i := by omega
              rw [hp.2.2, canonVarEq_inl_inl_gt zPool hlt']
              exact Or.inr (Exists.intro i (Exists.intro kv
                (And.intro hkv.2.1 (And.intro hlt' (And.intro (by have := hji.2.1; have := hji.2.2; omega) rfl)))))
        | inr hrm =>
          have h3 := ((mem_removePair_iff q C.ant p).mp hrm).1
          rw [hp.2.2, hPairNorm p (hCS.1 p h3)]; exact hCS.1 p h3
  | @headVarEq j i hr hij u hhead hne =>
    have hji := hRuleBounds j i hr
    refine And.intro hMergeAnt ?_
    cases hCS.2 with
    | inl ha =>
      cases ha with | intro _ ht => cases ht with | intro _ hh =>
        cases hhead with | inl h1 => rw [h1] at hh; cases hh.1 | inr h2 => rw [h2] at hh; cases hh.1
    | inr h2 => cases h2 with
      | inr hz =>
        cases hhead with
        | inl h1 => rw [h1] at hz; exact False.elim (hZ0_ne_inl (.inl j) u (Or.inl (Exists.intro j rfl)) hz)
        | inr h2 => rw [h2] at hz; exact False.elim (hZ0_ne_inl u (.inl j) (Or.inr (Exists.intro j rfl)) hz)
      | inl hv =>
        cases hv with | intro a ha => cases ha with | intro b hb =>
          have huB : Exists fun ku => u = .inl ku /\ 1 <= ku /\ ku <= N := by
            cases hhead with
            | inl h1 =>
              rw [h1] at hb; cases hb.2.2.2
              exact Exists.intro b (And.intro rfl (And.intro hb.1 (by have := hb.2.1; have := hb.2.2.1; omega)))
            | inr h2 =>
              rw [h2] at hb; cases hb.2.2.2
              exact Exists.intro a (And.intro rfl (And.intro (by have := hb.1; have := hb.2.1; omega) hb.2.2.1))
          cases huB with | intro ku hku =>
            rw [hku.1] at hne |-
            have hneN : Not (ku = i) := fun h => hne (congrArg Sum.inl h)
            by_cases hlt : i < ku
            . rw [canonVarEq_inl_inl_lt zPool hlt]
              exact Or.inr (Or.inl (Exists.intro ku (Exists.intro i
                (And.intro hji.1 (And.intro hlt (And.intro hku.2.2 rfl))))))
            . have hlt' : ku < i := by omega
              rw [canonVarEq_inl_inl_gt zPool hlt']
              exact Or.inr (Or.inl (Exists.intro i (Exists.intro ku
                (And.intro hku.2.1 (And.intro hlt' (And.intro (by have := hji.2.1; have := hji.2.2; omega) rfl))))))
  | @headAppArg j i hr hij t rhs hhead k harg =>
    have hji := hRuleBounds j i hr
    refine And.intro hMergeAnt (Or.inl (Exists.intro _ (Exists.intro rhs (And.intro rfl ?_))))
    cases hCS.2 with
    | inr h2 => cases h2 with
      | inl hv => cases hv with | intro _ ha => cases ha with | intro _ hb => rw [hhead] at hb; cases hb.2.2.2
      | inr hz => rw [hhead] at hz; cases hz
    | inl ha =>
      cases ha with | intro t0 ht0 => cases ht0 with | intro rhs0 hh0 =>
        rw [hhead] at hh0; cases hh0.1
        have hkne : Not ((Fin.mk 0 (Nat.zero_lt_succ 1) : Fin (ex45Sig.arity t.sym)) = k) := fun heq => by
          have harg0 : t.args (Fin.mk 0 (Nat.zero_lt_succ 1)) = .inl j := by rw [heq]; exact harg
          have h00 : t.args (Fin.mk 0 (Nat.zero_lt_succ 1)) = .inl 0 := hh0.2
          have := Sum.inl.inj (h00.symm.trans harg0); omega
        exact (finUpdate_ne t.args (.inl i) hkne).trans hh0.2
  | @headAppRhs j i hr hij t hhead =>
    refine And.intro hMergeAnt (Or.inl (Exists.intro t (Exists.intro (.inl i) (And.intro rfl ?_))))
    cases hCS.2 with
    | inr h2 => cases h2 with
      | inl hv => cases hv with | intro _ ha => cases ha with | intro _ hb => rw [hhead] at hb; cases hb.2.2.2
      | inr hz => rw [hhead] at hz; cases hz
    | inl ha =>
      cases ha with | intro t0 ht0 => cases ht0 with | intro rhs0 hh0 =>
        rw [hhead] at hh0; cases hh0.1; exact hh0.2

/-- Every clause in `condS3 (ex45Lits N)` (`N >= 2`) satisfies `Ex45ClauseShape`. -/
theorem ex45_condS3_shape {N : Nat} (hN : 2 <= N) :
    forall c, Membership.mem (condS3 (ex45Lits N)) c ->
      Ex45ClauseShape N (condZPool (ex45Lits N)) c := by
  intro c hc
  cases (condS3_isSaturatedS3 (ex45Lits N)).sub_deriv c hc with
  | intro d hd =>
    clear hc
    induction hd with
    | base hb => exact ex45_step1_shape hN _ hb
    | step _ _ hstep ihr ihC => exact ex45_step2Rewrite_shape hstep ihr ihC

/-- **Paper Example 4.5 (Part 1 - Zero Conditional Definitions):**
No clause in `condS3 (ex45Lits N)` yields a base conditional definition over `L_0`, so the only
conditional DAG extracted by Algorithm 2 is the empty DAG `[]`. -/
theorem ex45_zero_cond_dags {N : Nat} (hN : 2 <= N) :
    allCondDags (condS3 (ex45Lits N)) (condEPool (ex45Lits N)) = [[]] := by
  have hnoExt : forall e c, Membership.mem (condS3 (ex45Lits N)) c ->
      extractDefFor [] e c = none := by
    intro e c hc
    have hsh := ex45_condS3_shape hN c hc
    unfold extractDefFor
    by_cases hant : c.ant.all (fun p => inLangWBool [] p.1 && inLangWBool [] p.2) = true
    . simp only [hant, ite_true]
      cases hsh.2 with
      | inl ha =>
        cases ha with | intro t ht => cases ht with | intro rhs hh =>
          rw [hh.1]; cases rhs with
          | inr _ => rfl
          | inl kr =>
            have hfalse : (List.finRange 2).all (fun i => inLangWBool [] (t.args i)) = false := by
              cases hb : (List.finRange 2).all (fun i => inLangWBool [] (t.args i)) with
              | false => rfl
              | true =>
                have h0 := List.all_eq_true.mp hb (Fin.mk 0 (Nat.zero_lt_succ 1)) (List.mem_finRange _)
                have h0' : inLangWBool [] (t.args (Fin.mk 0 (Nat.zero_lt_succ 1))) = true := h0
                rw [hh.2] at h0'; cases h0'
            simp only [ex45Sig, hfalse, Bool.and_false, Bool.false_eq_true, ite_false]
      | inr h2 => cases h2 with
        | inl hv =>
          cases hv with | intro a ha => cases ha with | intro b hb =>
            rw [hb.2.2.2]; simp [inLangWBool]
        | inr hz =>
          rw [hz]; unfold ex45Z0Pair canonVarEq
          by_cases hc : varRank (condZPool (ex45Lits N)) (.inr .z0p) <
              varRank (condZPool (ex45Lits N)) (.inr .z0) <;> simp [hc]
    . have hf : c.ant.all (fun p => inLangWBool [] p.1 && inLangWBool [] p.2) = false := by
        cases h : c.ant.all (fun p => inLangWBool [] p.1 && inLangWBool [] p.2) with
        | false => rfl | true => exact False.elim (hant h)
      simp only [hf, Bool.false_eq_true, ite_false]
  unfold allCondDags
  cases hlen : (condEPool (ex45Lits N)).length with
  | zero => rfl
  | succ f =>
    unfold allCondDagsAux
    have hnil : forall rem : List Nat,
        rem.flatMap (fun e =>
          ((condS3 (ex45Lits N)).filterMap (extractDefFor [] e)).flatMap (fun d =>
            (allCondDagsAux (condS3 (ex45Lits N)) f [e] (rem.filter (fun k => !(decide (k = e))))).map
              (fun rest => d :: rest))) = [] := by
      intro rem
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      cases List.mem_flatMap.mp hx with
      | intro e he =>
        cases List.mem_flatMap.mp he.2 with
        | intro d hd =>
          cases List.mem_filterMap.mp hd.1 with
          | intro c hc => rw [hnoExt e c hc.1] at hc; cases hc.2
    rw [hnil]

/-- Raw sequence of undirected edge equalities along a vertex walk `vs`. -/
def pathRawAnt (zPool : List Ex45Z) : List Nat -> List (Prod (Sum Nat Ex45Z) (Sum Nat Ex45Z))
  | [] => []
  | [_] => []
  | u :: v :: rest => ex45UndirEdge zPool u v :: pathRawAnt zPool (v :: rest)

/-- Canonical normalized antecedent `Gamma_vs` along a vertex walk `vs`. -/
def pathAnt (zPool : List Ex45Z) (vs : List Nat) : List (Prod (Sum Nat Ex45Z) (Sum Nat Ex45Z)) :=
  normAnt zPool (pathRawAnt zPool vs)

/-- The `L_0`-clause `Gamma_vs -> z_0 = z'_0` associated with a vertex path `vs`. -/
def ex45PathClause (N : Nat) (vs : List Nat) : HornClause ex45Sig Ex45Z :=
  let zPool := condZPool (ex45Lits N)
  { ant := pathAnt zPool vs, head := .varEq (ex45Z0Pair zPool).1 (ex45Z0Pair zPool).2 }

/-- Predicate for a simple path starting at vertex `1` in `{1..N}` of length `>= 2`. -/
def IsSimplePathFrom1 (N : Nat) (vs : List Nat) : Prop :=
  vs.Nodup /\ vs.head? = some 1 /\ 2 <= vs.length /\
  (forall v, Membership.mem vs v -> 1 <= v /\ v <= N)

/-- Predicate for a simple `1 -> N` path in `K_N`. -/
def IsSimple1NPath (N : Nat) (vs : List Nat) : Prop :=
  IsSimplePathFrom1 N vs /\ vs.getLast? = some N

/-- Split any non-empty list into its prefix `init` and last element `last`. -/
theorem list_split_last {alpha : Type} : (l : List alpha) -> Not (l = []) ->
    Exists fun init => Exists fun last => l = init ++ [last]
  | [], h => False.elim (h rfl)
  | [a], _ => Exists.intro [] (Exists.intro a rfl)
  | a :: b :: rest, _ =>
    match list_split_last (b :: rest) (by simp) with
    | Exists.intro init (Exists.intro last heq) =>
      Exists.intro (a :: init) (Exists.intro last (by simp [heq]))

/-- Appending one step `v` after `w` appends `ex45UndirEdge zPool w v` to `pathRawAnt`. -/
theorem pathRawAnt_append_step (zPool : List Ex45Z) :
    (pre : List Nat) -> (w v : Nat) ->
    pathRawAnt zPool (pre ++ [w, v]) = pathRawAnt zPool (pre ++ [w]) ++ [ex45UndirEdge zPool w v]
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | a :: b :: rest, w, v => by
    have ih := pathRawAnt_append_step zPool (b :: rest) w v
    simp only [List.cons_append, pathRawAnt] at ih |-; rw [ih]

/-- Splitting `pathRawAnt` at an internal consecutive edge `(u, v)`. -/
theorem pathRawAnt_split_edge (zPool : List Ex45Z) :
    (pre : List Nat) -> (u v : Nat) -> (post : List Nat) ->
    pathRawAnt zPool (pre ++ u :: v :: post) =
      pathRawAnt zPool (pre ++ [u]) ++ ex45UndirEdge zPool u v :: pathRawAnt zPool (v :: post)
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl
  | a :: b :: rest, u, v, post => by
    have ih := pathRawAnt_split_edge zPool (b :: rest) u v post
    simp only [List.cons_append, pathRawAnt] at ih |-; rw [ih]

/-- Every pair in `pathRawAnt zPool vs` is an edge `ex45UndirEdge zPool a b` between consecutive
vertices of `vs`. -/
theorem mem_pathRawAnt_spec (zPool : List Ex45Z) :
    (vs : List Nat) -> forall p, Membership.mem (pathRawAnt zPool vs) p ->
      Exists fun a => Exists fun b =>
        Membership.mem vs a /\ Membership.mem vs b /\
        (Exists fun pre => Exists fun post => vs = pre ++ a :: b :: post) /\
        p = ex45UndirEdge zPool a b
  | [], _, h => by cases h
  | [_], _, h => by cases h
  | u :: v :: rest, p, hp => by
    unfold pathRawAnt at hp
    cases List.mem_cons.mp hp with
    | inl hpe =>
      exact Exists.intro u (Exists.intro v (And.intro (List.mem_cons_self ..)
        (And.intro (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          (And.intro (Exists.intro [] (Exists.intro rest rfl)) hpe))))
    | inr hr =>
      cases mem_pathRawAnt_spec zPool (v :: rest) p hr with
      | intro a ha => cases ha with | intro b hb =>
        cases hb.2.2.1 with | intro pre hpre => cases hpre with | intro post hpost =>
          exact Exists.intro a (Exists.intro b (And.intro (List.mem_cons_of_mem _ hb.1)
            (And.intro (List.mem_cons_of_mem _ hb.2.1)
              (And.intro (Exists.intro (u :: pre) (Exists.intro post (by simp [hpost]))) hb.2.2.2))))

/-- Every edge in `pathRawAnt` of a `Nodup` path inside `{1..N}` is a `ValidCanonPair`. -/
theorem pathRawAnt_validCanon {N : Nat} {vs : List Nat} (hnd : vs.Nodup)
    (hB : forall v, Membership.mem vs v -> 1 <= v /\ v <= N) :
    forall q, Membership.mem (pathRawAnt (condZPool (ex45Lits N)) vs) q ->
      ValidCanonPair (condZPool (ex45Lits N)) q := by
  intro q hq
  cases mem_pathRawAnt_spec (condZPool (ex45Lits N)) vs q hq with
  | intro a ha => cases ha with | intro b hb =>
    have habNe : Not (a = b) := by
      cases hb.2.2.1 with | intro pre hpre => cases hpre with | intro post hpost =>
        rw [hpost] at hnd
        have hnc := List.nodup_cons.mp (List.nodup_append.mp hnd).2.1
        exact fun heq => hnc.1 (by rw [heq]; exact List.mem_cons_self ..)
    have haB := hB a hb.1; have hbB := hB b hb.2.1
    rw [hb.2.2.2]; unfold ex45UndirEdge
    exact ex45EdgePair_validCanon (by omega) (by omega) (by omega)

/-- For any `Nodup` path `vs` inside `{1..N}`, `pathAnt` has the exact same members as `pathRawAnt`. -/
theorem mem_pathAnt_iff {N : Nat} {vs : List Nat} (hnd : vs.Nodup)
    (hB : forall v, Membership.mem vs v -> 1 <= v /\ v <= N) (p : Prod (Sum Nat Ex45Z) (Sum Nat Ex45Z)) :
    Membership.mem (pathAnt (condZPool (ex45Lits N)) vs) p <->
      Membership.mem (pathRawAnt (condZPool (ex45Lits N)) vs) p := by
  let zPool := condZPool (ex45Lits N)
  constructor
  . intro hp
    cases (mem_normAnt_iff zPool _ p).mp hp with
    | intro q hq =>
      rw [hq.2.2, canonVarEq_of_validCanonPair zPool (pathRawAnt_validCanon hnd hB q hq.1)]; exact hq.1
  . intro hp
    exact mem_normAnt_of_validCanon zPool hp (pathRawAnt_validCanon hnd hB p hp)

/-- `pathAnt` of any `Nodup` path inside `{1..N}` is `StrictSorted`. -/
theorem pathAnt_strictSorted {N : Nat} {vs : List Nat} (hnd : vs.Nodup)
    (hB : forall v, Membership.mem vs v -> 1 <= v /\ v <= N) :
    StrictSorted (condZPool (ex45Lits N)) (pathAnt (condZPool (ex45Lits N)) vs) :=
  normAnt_strictSorted _ _ (fun q hq => let hvc := pathRawAnt_validCanon hnd hB q hq; And.intro hvc.1 hvc.2.1)

/-- The direct edge clause `z_{i,j} = z'_{i,j} -> e_j = e_i` belongs to `step1Clauses`. -/
theorem ex45_edge_clause_mem_step1 {N i j : Nat} (hi : 1 <= i) (hij : i < j) (hj : j <= N) :
    Membership.mem (step1Clauses (condZPool (ex45Lits N)) (ex45Lits N))
      { ant := [ex45EdgePair (condZPool (ex45Lits N)) i j], head := .varEq (.inl j) (.inl i) } := by
  let zPool := condZPool (ex45Lits N)
  have hedge : Membership.mem (ex45Edges N) (i, j) := (mem_ex45Edges_iff N i j).mpr (And.intro hi (And.intro hij hj))
  have hl1 : Membership.mem (ex45Lits N)
      (.appEq (mkEx45App (.h i j) (.inl 0) (.inr (.zL i j))) (.inl i)) := by
    unfold ex45Lits; apply List.mem_append_right
    exact List.mem_flatMap.mpr (Exists.intro (i, j) (And.intro hedge (List.mem_cons_self ..)))
  have hl2 : Membership.mem (ex45Lits N)
      (.appEq (mkEx45App (.h i j) (.inl 0) (.inr (.zR i j))) (.inl j)) := by
    unfold ex45Lits; apply List.mem_append_right
    exact List.mem_flatMap.mpr (Exists.intro (i, j)
      (And.intro hedge (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  have hne : Not ((Sum.inl i : Sum Nat Ex45Z) = .inl j) := fun h => by have := Sum.inl.inj h; omega
  have hneZ : Not ((Sum.inr (Ex45Z.zL i j) : Sum Nat Ex45Z) = .inr (.zR i j)) := fun h => by cases h
  unfold step1Clauses; rw [mem_dedup, List.mem_append]; right
  refine List.mem_flatMap.mpr (Exists.intro _ (And.intro hl1
    (List.mem_filterMap.mpr (Exists.intro _ (And.intro hl2 ?_)))))
  dsimp only
  rw [appPairClause_mkEx45App zPool (.h i j) _ _ _ _ hne hneZ, canonVarEq_inl_inl_lt zPool hij]; rfl

/-- The target congruence clause `e_N = e_1 -> z_0 = z'_0` belongs to `step1Clauses` for `N >= 2`. -/
theorem ex45_target_clause_mem_step1 {N : Nat} (hN : 2 <= N) :
    Membership.mem (step1Clauses (condZPool (ex45Lits N)) (ex45Lits N))
      { ant := [(.inl N, .inl 1)],
        head := .varEq (ex45Z0Pair (condZPool (ex45Lits N))).1
          (ex45Z0Pair (condZPool (ex45Lits N))).2 } := by
  let zPool := condZPool (ex45Lits N)
  have hl1 : Membership.mem (ex45Lits N) (.appEq (mkEx45App .f (.inl 0) (.inl 1)) (.inr .z0)) := by
    simp [ex45Lits]
  have hl2 : Membership.mem (ex45Lits N) (.appEq (mkEx45App .f (.inl 0) (.inl N)) (.inr .z0p)) := by
    simp [ex45Lits]
  have h1N : 1 < N := by omega
  have hne : Not ((Sum.inr Ex45Z.z0 : Sum Nat Ex45Z) = .inr .z0p) := fun h => by cases h
  have hne1N : Not ((Sum.inl 1 : Sum Nat Ex45Z) = .inl N) := fun h => by have := Sum.inl.inj h; omega
  unfold step1Clauses; rw [mem_dedup, List.mem_append]; right
  refine List.mem_flatMap.mpr (Exists.intro _ (And.intro hl1
    (List.mem_filterMap.mpr (Exists.intro _ (And.intro hl2 ?_)))))
  dsimp only
  rw [appPairClause_mkEx45App zPool .f _ _ _ _ hne hne1N, canonVarEq_inl_inl_lt zPool h1N]; rfl

/-- Every simple path `vs` from `1` to `v` in `{1..N}` derives `pathAnt zPool vs -> e_v = e_1`
in Step 2. -/
theorem ex45_simplePath_deriv_e {N : Nat} :
    forall n vs v, vs.length = n -> IsSimplePathFrom1 N vs -> vs.getLast? = some v ->
      Step2Deriv (condZPool (ex45Lits N)) (step1Clauses (condZPool (ex45Lits N)) (ex45Lits N))
        { ant := pathAnt (condZPool (ex45Lits N)) vs, head := .varEq (.inl v) (.inl 1) } := by
  let zPool := condZPool (ex45Lits N)
  let S2 := step1Clauses zPool (ex45Lits N)
  intro n
  refine Nat.strongRecOn (motive := fun m => forall vs v, vs.length = m ->
    IsSimplePathFrom1 N vs -> vs.getLast? = some v ->
    Step2Deriv zPool S2 { ant := pathAnt zPool vs, head := .varEq (.inl v) (.inl 1) }) n
    (fun m ih vs v hlen hsp hlast => ?_)
  have hne : Not (vs = []) := fun h => by rw [h] at hsp; cases hsp.2.1
  cases list_split_last vs hne with
  | intro init hinit => cases hinit with | intro last hvs =>
    have hvLast : v = last := by
      rw [hvs, list_getLast?_append_of_ne_nil init [last] (by simp)] at hlast
      exact Option.some.inj hlast.symm
    subst hvLast
    have hinitNe : Not (init = []) := fun h => by
      rw [h] at hvs; rw [hvs] at hsp; have hl2 := hsp.2.2.1; simp at hl2
    have hnd := hsp.1; rw [hvs] at hnd
    have hvB := hsp.2.2.2 v (by rw [hvs]; simp)
    cases list_split_last init hinitNe with
    | intro pre hpre => cases hpre with | intro w hinitEq =>
      cases pre with
      | nil =>
        have hvs2 : vs = [1, v] := by
          rw [hinitEq] at hvs; simp only [List.nil_append, List.cons_append] at hvs
          have hhd := hsp.2.1; rw [hvs] at hhd; simp only [List.head?_cons, Option.some.injEq] at hhd
          rw [hhd] at hvs; exact hvs
        have h1lt : 1 < v := by
          rw [hvs2] at hsp
          have hnc := List.nodup_cons.mp hsp.1
          have hne1 : Not (1 = v) := fun h => hnc.1 (by rw [h]; exact List.mem_cons_self ..)
          omega
        have hant2 : pathAnt zPool vs = [ex45EdgePair zPool 1 v] := by
          rw [hvs2]; unfold pathAnt pathRawAnt ex45UndirEdge
          rw [Nat.min_eq_left (Nat.le_of_lt h1lt), Nat.max_eq_right (Nat.le_of_lt h1lt)]
          have hvc : ValidCanonPair zPool (ex45EdgePair zPool 1 v) :=
            ex45EdgePair_validCanon (Nat.le_refl 1) h1lt hvB.2
          unfold normAnt; simp only [hvc.2.2.1, ite_false]
          rw [canonVarEq_of_validCanonPair zPool hvc]; rfl
        rw [hant2]
        exact Exists.intro 0 (Step2DerivN.base (ex45_edge_clause_mem_step1 (Nat.le_refl 1) h1lt hvB.2))
      | cons a rest =>
        have hinitLen : init.length < m := by
          rw [<- hlen, hvs, List.length_append]; simp only [List.length_cons, List.length_nil]; omega
        have hinitSP : IsSimplePathFrom1 N init := by
          refine And.intro (List.nodup_append.mp hnd).1 (And.intro ?_ (And.intro ?_ ?_))
          . have hhd := hsp.2.1; rw [hvs] at hhd; rw [hinitEq] at hhd |-; exact hhd
          . rw [hinitEq, List.length_append]; simp
          . intro x hx; exact hsp.2.2.2 x (by rw [hvs]; exact List.mem_append_left _ hx)
        have hinitLast : init.getLast? = some w := by
          rw [hinitEq, list_getLast?_append_of_ne_nil (a :: rest) [w] (by simp)]; rfl
        cases ih init.length hinitLen init w rfl hinitSP hinitLast with
        | intro d1 hd1 =>
          have hwMem : Membership.mem init w := by rw [hinitEq]; simp
          have hwB := hinitSP.2.2.2 w hwMem
          have h1ltw : 1 < w := by
            have h1hd : a = 1 := by
              have hhd := hinitSP.2.1; rw [hinitEq] at hhd; exact Option.some.inj hhd
            rw [hinitEq, h1hd] at hinitSP
            have hnc := List.nodup_cons.mp hinitSP.1
            have hne1 : Not (1 = w) := fun h => hnc.1 (by rw [h]; simp)
            omega
          have h1ltv : 1 < v := by
            have h1mem : Membership.mem init 1 := by
              have hhd := hinitSP.2.1; cases init with | nil => cases hhd | cons x _ =>
                rw [Option.some.inj hhd]; exact List.mem_cons_self ..
            have hdisj := (List.nodup_append.mp hnd).2.2 1 h1mem v (List.mem_cons_self ..)
            omega
          have hwnev : Not (w = v) := (List.nodup_append.mp hnd).2.2 w hwMem v (List.mem_cons_self ..)
          have hedgeStep : Membership.mem S2
              { ant := [ex45UndirEdge zPool w v],
                head := .varEq (.inl (max w v)) (.inl (min w v)) } :=
            ex45_edge_clause_mem_step1 (by omega) (by omega) (by omega)
          have hvcEdge : ValidCanonPair zPool (ex45UndirEdge zPool w v) :=
            ex45EdgePair_validCanon (by omega) (by omega) (by omega)
          have hInitVC : forall q, Membership.mem (pathAnt zPool init) q -> ValidCanonPair zPool q :=
            fun q hq => pathRawAnt_validCanon hinitSP.1 hinitSP.2.2.2 q
              ((mem_pathAnt_iff hinitSP.1 hinitSP.2.2.2 q).mp hq)
          have hAntEqLR : normAnt zPool (pathAnt zPool init ++ [ex45UndirEdge zPool w v]) =
              pathAnt zPool vs := by
            apply strictSorted_eq_of_mem_iff zPool _ _
            . exact normAnt_strictSorted zPool _ (fun p hp => match List.mem_append.mp hp with
                | Or.inl h1 => let hvc := hInitVC p h1; And.intro hvc.1 hvc.2.1
                | Or.inr h2 => by simp only [List.mem_singleton] at h2; rw [h2]; exact And.intro hvcEdge.1 hvcEdge.2.1)
            . exact pathAnt_strictSorted hsp.1 hsp.2.2.2
            . intro p
              rw [mem_pathAnt_iff hsp.1 hsp.2.2.2 p]
              have hvsSplit : vs = (a :: rest) ++ [w, v] := by rw [hvs, hinitEq, List.append_assoc]; rfl
              rw [hvsSplit, pathRawAnt_append_step, List.mem_append, List.mem_singleton]
              rw [<- hinitEq, <- mem_pathAnt_iff hinitSP.1 hinitSP.2.2.2 p]
              constructor
              . intro hm
                cases (mem_normAnt_iff zPool _ p).mp hm with
                | intro q hq =>
                  cases List.mem_append.mp hq.1 with
                  | inl hq1 => rw [hq.2.2, canonVarEq_of_validCanonPair zPool (hInitVC q hq1)]; exact Or.inl hq1
                  | inr hq2 =>
                    simp only [List.mem_singleton] at hq2; rw [hq2] at hq
                    rw [hq.2.2, canonVarEq_of_validCanonPair zPool hvcEdge]; exact Or.inr rfl
              . intro hm
                cases hm with
                | inl h1 => exact mem_normAnt_of_validCanon zPool (List.mem_append_left _ h1) (hInitVC p h1)
                | inr h2 =>
                  rw [h2]
                  exact mem_normAnt_of_validCanon zPool
                    (List.mem_append_right _ (List.mem_cons_self ..)) hvcEdge
          by_cases hwl : w < v
          . have hmx : max w v = v := Nat.max_eq_right (Nat.le_of_lt hwl)
            have hmn : min w v = w := Nat.min_eq_left (Nat.le_of_lt hwl)
            rw [hmx, hmn] at hedgeStep
            have hstep : Step2Rewrite (sig := ex45Sig) zPool
                { ant := pathAnt zPool init, head := .varEq (.inl w) (.inl 1) }
                { ant := [ex45UndirEdge zPool w v], head := .varEq (.inl v) (.inl w) }
                { ant := normAnt zPool (pathAnt zPool init ++ [ex45UndirEdge zPool w v]),
                  head := .varEq (canonVarEq zPool (.inl 1) (.inl v)).1
                    (canonVarEq zPool (.inl 1) (.inl v)).2 } :=
              Step2Rewrite.headVarEq rfl h1ltw (Or.inr rfl) (fun h => by have := Sum.inl.inj h; omega)
            rw [hAntEqLR, canonVarEq_inl_inl_lt zPool h1ltv] at hstep
            exact Exists.intro 1 (Step2DerivN.step hd1 (Step2DerivN.base hedgeStep) hstep)
          . have hlw : v < w := by omega
            have hmx : max w v = w := Nat.max_eq_left (Nat.le_of_lt hlw)
            have hmn : min w v = v := Nat.min_eq_right (Nat.le_of_lt hlw)
            rw [hmx, hmn] at hedgeStep
            have hAntEqRL : normAnt zPool ([ex45UndirEdge zPool w v] ++ pathAnt zPool init) =
                pathAnt zPool vs := by
              rw [<- hAntEqLR]
              apply strictSorted_eq_of_mem_iff zPool _ _
              . exact normAnt_strictSorted zPool _ (fun p hp => match List.mem_append.mp hp with
                  | Or.inl h1 => by simp only [List.mem_singleton] at h1; rw [h1]; exact And.intro hvcEdge.1 hvcEdge.2.1
                  | Or.inr h2 => let hvc := hInitVC p h2; And.intro hvc.1 hvc.2.1)
              . rw [hAntEqLR]; exact pathAnt_strictSorted hsp.1 hsp.2.2.2
              . intro p; simp only [mem_normAnt_iff, List.mem_append]
                exact Iff.intro
                  (fun h => match h with | Exists.intro q hq => Exists.intro q (And.intro hq.1.symm hq.2))
                  (fun h => match h with | Exists.intro q hq => Exists.intro q (And.intro hq.1.symm hq.2))
            have hstep : Step2Rewrite (sig := ex45Sig) zPool
                { ant := [ex45UndirEdge zPool w v], head := .varEq (.inl w) (.inl v) }
                { ant := pathAnt zPool init, head := .varEq (.inl w) (.inl 1) }
                { ant := normAnt zPool ([ex45UndirEdge zPool w v] ++ pathAnt zPool init),
                  head := .varEq (canonVarEq zPool (.inl v) (.inl 1)).1
                    (canonVarEq zPool (.inl v) (.inl 1)).2 } :=
              Step2Rewrite.headVarEq rfl hlw (Or.inl rfl) (fun h => by have := Sum.inl.inj h; omega)
            rw [hAntEqRL, canonVarEq_inl_inl_gt zPool h1ltv] at hstep
            exact Exists.intro (d1 + 1) (Step2DerivN.step (Step2DerivN.base hedgeStep) hd1 hstep)

/-- Every simple `1 -> N` path `vs` yields a Step 2-derivable `L_0`-clause `ex45PathClause N vs`. -/
theorem ex45_pathClause_deriv {N : Nat} (hN : 2 <= N) {vs : List Nat} (hp : IsSimple1NPath N vs) :
    Step2Deriv (condZPool (ex45Lits N)) (step1Clauses (condZPool (ex45Lits N)) (ex45Lits N))
      (ex45PathClause N vs) := by
  let zPool := condZPool (ex45Lits N)
  cases ex45_simplePath_deriv_e vs.length vs N rfl hp.1 hp.2 with
  | intro d1 hd1 =>
    have h1N : 1 < N := by omega
    have htgt := ex45_target_clause_mem_step1 hN
    have hstep : Step2Rewrite (sig := ex45Sig) zPool
        { ant := pathAnt zPool vs, head := .varEq (.inl N) (.inl 1) }
        { ant := [(.inl N, .inl 1)], head := .varEq (ex45Z0Pair zPool).1 (ex45Z0Pair zPool).2 }
        { ant := normAnt zPool (pathAnt zPool vs ++
            (.inl 1, .inl 1) :: removePair (.inl N, .inl 1) [(.inl N, .inl 1)]),
          head := .varEq (ex45Z0Pair zPool).1 (ex45Z0Pair zPool).2 } :=
      Step2Rewrite.antPos rfl h1N (List.mem_cons_self ..) (Or.inl (And.intro rfl rfl))
    have hVsVC : forall q, Membership.mem (pathAnt zPool vs) q -> ValidCanonPair zPool q :=
      fun q hq => pathRawAnt_validCanon hp.1.1 hp.1.2.2.2 q ((mem_pathAnt_iff hp.1.1 hp.1.2.2.2 q).mp hq)
    have hantEq : normAnt zPool (pathAnt zPool vs ++
        (.inl 1, .inl 1) :: removePair (.inl N, .inl 1) [(.inl N, .inl 1)]) = pathAnt zPool vs := by
      have hrm : removePair (.inl N, .inl 1) [(.inl N, .inl 1)] =
          ([] : List (Prod (Sum Nat Ex45Z) (Sum Nat Ex45Z))) := by simp [removePair]
      rw [hrm]
      apply strictSorted_eq_of_mem_iff zPool _ _
      . exact normAnt_strictSorted zPool _ (fun p hp' => match List.mem_append.mp hp' with
          | Or.inl h1 => let hvc := hVsVC p h1; And.intro hvc.1 hvc.2.1
          | Or.inr h2 => by simp only [List.mem_singleton] at h2; rw [h2]; exact And.intro trivial trivial)
      . exact pathAnt_strictSorted hp.1.1 hp.1.2.2.2
      . intro p; constructor
        . intro hm
          cases (mem_normAnt_iff zPool _ p).mp hm with | intro q hq =>
            cases List.mem_append.mp hq.1 with
            | inr h2 => simp only [List.mem_singleton] at h2; rw [h2] at hq; exact False.elim (hq.2.1 rfl)
            | inl h1 => rw [hq.2.2, canonVarEq_of_validCanonPair zPool (hVsVC q h1)]; exact h1
        . intro hm
          exact mem_normAnt_of_validCanon zPool (List.mem_append_left _ hm) (hVsVC p hm)
    rw [hantEq] at hstep
    exact Exists.intro 1 (Step2DerivN.step hd1 (Step2DerivN.base htgt) hstep)

/-- Two-element `Bool` projection structure for Paper Example 4.5 cut lower bounds. -/
def ex45CutStruct : Struct ex45Sig where
  Carrier := Bool
  interp := fun _ args => args (Fin.mk 1 (Nat.lt_succ_self 1))
  nonempty := Nonempty.intro false

/-- Cut assignment over `ex45CutStruct` determined by a vertex bipartition `S : Nat -> Bool`. -/
def ex45CutEnv (S : Nat -> Bool) : Sum Nat Ex45Z -> Bool
  | .inl k => S k
  | .inr .z0 => true
  | .inr .z0p => false
  | .inr (.zL i _) => S i
  | .inr (.zR _ j) => S j

/-- Whenever `S 1 = true` and `S N = false`, `(ex45CutStruct, ex45CutEnv S)` satisfies every
clause in `condS3 (ex45Lits N)`. -/
theorem ex45CutModel_satisfies_condS3 {N : Nat} (S : Nat -> Bool)
    (hS1 : S 1 = true) (hSN : S N = false) :
    evalClauseList ex45CutStruct (ex45CutEnv S) (condS3 (ex45Lits N)) := by
  have hlits : evalFlatList ex45CutStruct (ex45CutEnv S) (ex45Lits N) := by
    intro l hl
    cases mem_ex45Lits_cases hl with
    | inl h1 => rw [h1]; exact hS1
    | inr h2 => cases h2 with
      | inl h3 => rw [h3]; exact hSN
      | inr h4 =>
        cases h4 with | intro i hi => cases hi with | intro j hj =>
          cases hj.2.2.2 with | inl h5 => rw [h5]; rfl | inr h6 => rw [h6]; rfl
  have hS2 := step1Clauses_sound (condZPool (ex45Lits N)) (ex45Lits N) ex45CutStruct (ex45CutEnv S) hlits
  intro c hc
  cases (condS3_isSaturatedS3 (ex45Lits N)).sub_deriv c hc with
  | intro _ hd => exact step2DerivN_sound hd ex45CutStruct (ex45CutEnv S) hS2

/-- No `.bot`-headed clause belongs to `condS3 (ex45Lits N)`. -/
theorem ex45_condS3_no_bot {N : Nat} {c : HornClause ex45Sig Ex45Z}
    (hc : Membership.mem (condS3 (ex45Lits N)) c) : Not (c.head = .bot) := by
  intro hbot
  let M1 : Struct ex45Sig := { Carrier := Unit, interp := fun _ _ => (), nonempty := Nonempty.intro () }
  have hlits : evalFlatList M1 (fun _ => ()) (ex45Lits N) := fun l hl => by
    cases mem_ex45Lits_cases hl with
    | inl h1 => rw [h1]; rfl
    | inr h2 => cases h2 with
      | inl h3 => rw [h3]; rfl
      | inr h4 => cases h4 with | intro _ hi => cases hi with | intro _ hj =>
          cases hj.2.2.2 with | inl h5 => rw [h5]; rfl | inr h6 => rw [h6]; rfl
  have hS2 := step1Clauses_sound (condZPool (ex45Lits N)) (ex45Lits N) M1 (fun _ => ()) hlits
  cases (condS3_isSaturatedS3 (ex45Lits N)).sub_deriv c hc with
  | intro _ hd =>
    have hev := step2DerivN_sound hd M1 (fun _ => ()) hS2 (fun _ _ => rfl)
    rw [hbot] at hev; exact hev

/-- Every simple `1 -> N` path clause `ex45PathClause N vs` is minimal and survives verbatim in
`condS3 (ex45Lits N)`. -/
theorem ex45_pathClause_mem_condS3 {N : Nat} (hN : 2 <= N) {vs : List Nat} (hp : IsSimple1NPath N vs) :
    Membership.mem (condS3 (ex45Lits N)) (ex45PathClause N vs) := by
  let zPool := condZPool (ex45Lits N)
  cases (condS3_isSaturatedS3 (ex45Lits N)).cov_deriv (ex45PathClause N vs) (ex45_pathClause_deriv hN hp) with
  | intro c0 hc0 =>
    have hc0Head : c0.head = (ex45PathClause N vs).head := match hc0.2.2 with
      | Or.inl hh => hh
      | Or.inr hb => False.elim (ex45_condS3_no_bot hc0.1 hb)
    have hsup : forall p, Membership.mem (ex45PathClause N vs).ant p -> Membership.mem c0.ant p := by
      intro p hpMem
      have hpr := (mem_pathAnt_iff hp.1.1 hp.1.2.2.2 p).mp hpMem
      cases mem_pathRawAnt_spec zPool vs p hpr with
      | intro u hu => cases hu with | intro v hv =>
        cases hv.2.2.1 with | intro pre hpre => cases hpre with | intro post hvs =>
          exact Classical.byContradiction (fun hnot => by
            let leftSide := pre ++ [u]
            let S : Nat -> Bool := fun x => leftSide.any (fun y => decide (y = x))
            have hS_iff : forall x, S x = true <-> Membership.mem leftSide x := fun x => by
              unfold S; simp only [List.any_eq_true, decide_eq_true_eq]
              exact Iff.intro (fun h => match h with | Exists.intro y hy => by rw [<- hy.2]; exact hy.1)
                (fun h => Exists.intro x (And.intro h rfl))
            have h1L : Membership.mem leftSide 1 := by
              have hhd := hp.1.2.1; rw [hvs] at hhd; unfold leftSide
              cases pre with
              | nil => simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hhd
                       rw [hhd]; exact List.mem_cons_self ..
              | cons a _ => simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhd
                            rw [hhd]; exact List.mem_cons_self ..
            have hS1 : S 1 = true := (hS_iff 1).mpr h1L
            have hNR : Membership.mem (v :: post) N := by
              have hlast := hp.2
              have hvs' : vs = leftSide ++ (v :: post) := by rw [hvs]; simp [leftSide]
              rw [hvs', list_getLast?_append_of_ne_nil leftSide (v :: post) (by simp)] at hlast
              exact List.mem_of_getLast? hlast
            have hndSplit : (leftSide ++ (v :: post)).Nodup := by
              have h1 := hp.1.1; rw [hvs] at h1
              have hEq : leftSide ++ (v :: post) = pre ++ u :: v :: post := by simp [leftSide]
              rw [hEq]; exact h1
            have hNnotL : Not (Membership.mem leftSide N) := fun hNL =>
              (List.nodup_append.mp hndSplit).2.2 N hNL N hNR rfl
            have hSN : S N = false := by
              cases h : S N with
              | false => rfl
              | true => exact False.elim (hNnotL ((hS_iff N).mp h))
            have hEv := ex45CutModel_satisfies_condS3 S hS1 hSN c0 hc0.1
            have hAntTrue : evalVarEqList (ex45CutEnv S) c0.ant := by
              intro q hq
              have hqInVs : Membership.mem (pathRawAnt zPool vs) q :=
                (mem_pathAnt_iff hp.1.1 hp.1.2.2.2 q).mp (hc0.2.1 q hq)
              have hqNeP : Not (q = p) := fun heq => hnot (by rw [<- heq]; exact hq)
              rw [hvs, pathRawAnt_split_edge zPool pre u v post, List.mem_append, List.mem_cons] at hqInVs
              have hqCases : Membership.mem (pathRawAnt zPool leftSide) q \/
                  Membership.mem (pathRawAnt zPool (v :: post)) q := by
                cases hqInVs with
                | inl h1 => exact Or.inl h1
                | inr h2 => cases h2 with
                  | inl h3 => exact False.elim (hqNeP (h3.trans hv.2.2.2.symm))
                  | inr h4 => exact Or.inr h4
              cases hqCases with
              | inl hL =>
                cases mem_pathRawAnt_spec zPool leftSide q hL with | intro a ha => cases ha with | intro b hb =>
                  rw [hb.2.2.2]; unfold ex45UndirEdge ex45EdgePair; rw [eval_canonVarEq]
                  have haT : S a = true := (hS_iff a).mpr hb.1
                  have hbT : S b = true := (hS_iff b).mpr hb.2.1
                  by_cases hle : a <= b
                  . rw [Nat.min_eq_left hle, Nat.max_eq_right hle]; simp [ex45CutEnv, haT, hbT]
                  . rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]; simp [ex45CutEnv, haT, hbT]
              | inr hR =>
                cases mem_pathRawAnt_spec zPool (v :: post) q hR with | intro a ha => cases ha with | intro b hb =>
                  rw [hb.2.2.2]; unfold ex45UndirEdge ex45EdgePair; rw [eval_canonVarEq]
                  have haF : S a = false := by
                    cases h : S a with | false => rfl | true =>
                      exact False.elim ((List.nodup_append.mp hndSplit).2.2 a ((hS_iff a).mp h) a hb.1 rfl)
                  have hbF : S b = false := by
                    cases h : S b with | false => rfl | true =>
                      exact False.elim ((List.nodup_append.mp hndSplit).2.2 b ((hS_iff b).mp h) b hb.2.1 rfl)
                  by_cases hle : a <= b
                  . rw [Nat.min_eq_left hle, Nat.max_eq_right hle]; simp [ex45CutEnv, haF, hbF]
                  . rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega)]; simp [ex45CutEnv, haF, hbF]
            have hHeadTrue := hEv hAntTrue
            rw [hc0Head] at hHeadTrue
            have htf := (eval_canonVarEq zPool (ex45CutEnv S) (.inr .z0) (.inr .z0p)).mp hHeadTrue
            cases htf)
    have hEq : c0 = ex45PathClause N vs := by
      have hss1 := (condS3_isSaturatedS3 (ex45Lits N)).norm c0 hc0.1
      have hss2 := pathAnt_strictSorted hp.1.1 hp.1.2.2.2
      have hantEq := strictSorted_eq_of_mem_iff zPool c0.ant (ex45PathClause N vs).ant hss1.1 hss2
        (fun p => Iff.intro (hc0.2.1 p) (hsup p))
      cases c0; simp only at hantEq hc0Head; cases hantEq; cases hc0Head; rfl
    rw [<- hEq]; exact hc0.1

/-- Boolean adjacency predicate induced by the edge pairs in an `L_0`-clause antecedent `ant`. -/
def ex45Adj (N : Nat) (zPool : List Ex45Z) (ant : List (Prod (Sum Nat Ex45Z) (Sum Nat Ex45Z)))
    (u v : Nat) : Bool :=
  decide (1 <= u /\ u <= N /\ 1 <= v /\ v <= N /\ Not (u = v)) &&
  ant.any (fun p => decide (p = ex45UndirEdge zPool u v))

/-- Bounded-step BFS reachability list starting from vertex `1` under `adj`. -/
def bfsReach (N : Nat) (adj : Nat -> Nat -> Bool) : Nat -> List Nat
  | 0 => [1]
  | k + 1 =>
    let cur := bfsReach N adj k
    cur ++ (List.range' 1 N).filter (fun v => cur.any (fun u => adj u v))

/-- Walk validity along a boolean adjacency relation `adj` inside `{1..N}`. -/
def IsAdjWalk (N : Nat) (adj : Nat -> Nat -> Bool) : List Nat -> Prop
  | [] => False
  | [x] => 1 <= x /\ x <= N
  | u :: v :: rest => 1 <= u /\ u <= N /\ adj u v = true /\ IsAdjWalk N adj (v :: rest)

/-- Loop-erasure on any valid walk produces a `Nodup` simple path with the same endpoints. -/
theorem walk_erase_loops {N : Nat} {adj : Nat -> Nat -> Bool} :
    forall n ws a b, ws.length = n -> IsAdjWalk N adj ws ->
      ws.head? = some a -> ws.getLast? = some b ->
      Exists fun vs : List Nat => vs.Nodup /\ IsAdjWalk N adj vs /\
        vs.head? = some a /\ vs.getLast? = some b := by
  intro n
  refine Nat.strongRecOn (motive := fun m => forall ws a b, ws.length = m -> IsAdjWalk N adj ws ->
    ws.head? = some a -> ws.getLast? = some b ->
    Exists fun vs : List Nat => vs.Nodup /\ IsAdjWalk N adj vs /\
      vs.head? = some a /\ vs.getLast? = some b) n (fun m ih ws a b hlen hwk hhd hlast => ?_)
  by_cases hnd : ws.Nodup
  . exact Exists.intro ws (And.intro hnd (And.intro hwk (And.intro hhd hlast)))
  . have hrep : Exists fun pre => Exists fun x => Exists fun mid => Exists fun post =>
        ws = pre ++ x :: mid ++ x :: post := by
      clear hlen hwk hhd hlast ih
      induction ws with
      | nil => exact False.elim (hnd List.nodup_nil)
      | cons y ys ihy =>
        by_cases hy : Membership.mem ys y
        . cases exists_split_of_mem hy with | intro mid hmid => cases hmid with | intro post hys =>
            exact Exists.intro [] (Exists.intro y (Exists.intro mid (Exists.intro post (by simp [hys]))))
        . have hndYs : Not ys.Nodup := fun h => hnd (List.nodup_cons.mpr (And.intro hy h))
          cases ihy hndYs with | intro pre h1 => cases h1 with | intro x h2 => cases h2 with
            | intro mid h3 => cases h3 with | intro post hys =>
              exact Exists.intro (y :: pre) (Exists.intro x (Exists.intro mid
                (Exists.intro post (by simp [hys]))))
    cases hrep with | intro pre h1 => cases h1 with | intro x h2 => cases h2 with
      | intro mid h3 => cases h3 with | intro post hws =>
        let ws' := pre ++ x :: post
        have hlen' : ws'.length < m := by
          rw [<- hlen, hws]; simp only [ws', List.length_append, List.length_cons]; omega
        have hhd' : ws'.head? = some a := by
          rw [hws] at hhd; cases pre with | nil => exact hhd | cons _ _ => exact hhd
        have hlast' : ws'.getLast? = some b := by
          rw [hws] at hlast
          have h1 : (pre ++ x :: mid ++ x :: post) = (pre ++ x :: mid) ++ (x :: post) := by
            simp [List.append_assoc]
          rw [h1, list_getLast?_append_of_ne_nil _ (x :: post) (by simp)] at hlast
          rw [list_getLast?_append_of_ne_nil pre (x :: post) (by simp)]; exact hlast
        have hwk' : IsAdjWalk N adj ws' := by
          have hcut : forall (p q r : List Nat), IsAdjWalk N adj (p ++ x :: q ++ x :: r) ->
              IsAdjWalk N adj (p ++ x :: r) := by
            intro p
            induction p with
            | nil =>
              intro q r h
              have hdrop : forall (l : List Nat), IsAdjWalk N adj (l ++ x :: r) ->
                  IsAdjWalk N adj (x :: r) := by
                intro l
                induction l with
                | nil => intro h0; exact h0
                | cons y ys ihl =>
                  intro h0
                  cases ys with | nil => exact h0.2.2.2 | cons _ _ => exact ihl h0.2.2.2
              exact hdrop (x :: q) (by simpa [List.append_assoc] using h)
            | cons y ys ihp =>
              intro q r h
              cases ys with
              | nil =>
                simp only [List.cons_append, List.nil_append] at h |-
                exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 (ihp q r h.2.2.2)))
              | cons z zs =>
                simp only [List.cons_append] at h |-
                exact And.intro h.1 (And.intro h.2.1 (And.intro h.2.2.1 (ihp q r h.2.2.2)))
          rw [hws] at hwk; exact hcut pre mid post hwk
        exact ih ws'.length hlen' ws' a b rfl hwk' hhd' hlast'

/-- Every vertex in `bfsReach N adj k` is connected from `1` by a valid `adj`-walk in `{1..N}`. -/
theorem bfsReach_has_walk {N : Nat} (hN : 1 <= N) (adj : Nat -> Nat -> Bool) :
    (k : Nat) -> forall x, Membership.mem (bfsReach N adj k) x ->
      Exists fun ws : List Nat => IsAdjWalk N adj ws /\ ws.head? = some 1 /\ ws.getLast? = some x
  | 0, x, hx => by
    simp only [bfsReach, List.mem_singleton] at hx; rw [hx]
    exact Exists.intro [1] (And.intro (And.intro (Nat.le_refl 1) hN) (And.intro rfl rfl))
  | k + 1, x, hx => by
    unfold bfsReach at hx
    cases List.mem_append.mp hx with
    | inl h1 => exact bfsReach_has_walk hN adj k x h1
    | inr h2 =>
      have hf := List.mem_filter.mp h2
      have hxB := (mem_range'_iff 1 N x).mp hf.1
      have hx1 : 1 <= x := hxB.1
      have hxN : x <= N := by have := hxB.2; omega
      cases List.any_eq_true.mp hf.2 with
      | intro u hu =>
        cases bfsReach_has_walk hN adj k u hu.1 with
        | intro ws hws =>
          refine Exists.intro (ws ++ [x]) (And.intro ?_ (And.intro ?_ ?_))
          . have hApp : forall (l : List Nat), IsAdjWalk N adj l -> l.getLast? = some u ->
                IsAdjWalk N adj (l ++ [x]) := by
              intro l
              induction l with
              | nil => intro h; cases h
              | cons a rest ihl =>
                intro hl hlu
                cases rest with
                | nil =>
                  simp only [List.getLast?_singleton, Option.some.injEq] at hlu
                  rw [hlu] at hl |-
                  exact And.intro hl.1 (And.intro hl.2 (And.intro hu.2 (And.intro hx1 hxN)))
                | cons b bs =>
                  simp only [List.cons_append]
                  exact And.intro hl.1 (And.intro hl.2.1 (And.intro hl.2.2.1
                    (ihl hl.2.2.2 (by simpa using hlu))))
            exact hApp ws hws.1 hws.2.2
          . cases ws with | nil => cases hws.1 | cons _ _ => exact hws.2.1
          . exact list_getLast?_append_of_ne_nil ws [x] (by simp)

/-- Every `L_0`-clause in `condS3 (ex45Lits N)` equals `ex45PathClause N vs` for some simple `1 -> N`
path `vs`. -/
theorem ex45_L0_clause_is_simplePath {N : Nat} (hN : 2 <= N) {c : HornClause ex45Sig Ex45Z}
    (hc : Membership.mem (condS3 (ex45Lits N)) c) (hL0 : ClauseInLangW [] c) :
    Exists fun vs : List Nat => IsSimple1NPath N vs /\ c = ex45PathClause N vs := by
  let zPool := condZPool (ex45Lits N)
  have hsh := ex45_condS3_shape hN c hc
  have hcHead : c.head = .varEq (ex45Z0Pair zPool).1 (ex45Z0Pair zPool).2 := by
    cases hsh.2 with
    | inl ha =>
      cases ha with | intro t ht => cases ht with | intro rhs hh =>
        have h0 := hL0.2; rw [hh.1] at h0
        have h00 := h0.1 (Fin.mk 0 (Nat.zero_lt_succ 1)); rw [hh.2] at h00; cases h00
    | inr h2 => cases h2 with
      | inl hv =>
        cases hv with | intro a ha => cases ha with | intro b hb =>
          have h0 := hL0.2; rw [hb.2.2.2] at h0; cases h0.1
      | inr hz => exact hz
  let adj := ex45Adj N zPool c.ant
  have hReachN : Membership.mem (bfsReach N adj N) N := by
    exact Classical.byContradiction (fun hnotN => by
      have hsubR : forall k x, Membership.mem (bfsReach N adj k) x ->
          Membership.mem (List.range' 1 N) x := by
        intro k; induction k with
        | zero =>
          intro x hx; simp only [bfsReach, List.mem_singleton] at hx; rw [hx]
          exact (mem_range'_iff 1 N 1).mpr (And.intro (Nat.le_refl 1) (by omega))
        | succ k ih =>
          intro x hx; unfold bfsReach at hx
          cases List.mem_append.mp hx with
          | inl h1 => exact ih x h1
          | inr h2 => exact (List.mem_filter.mp h2).1
      have hmono : forall k1 k2, k1 <= k2 -> forall x, Membership.mem (bfsReach N adj k1) x ->
          Membership.mem (bfsReach N adj k2) x := by
        intro k1 k2 hle
        induction hle with
        | refl => intro _ h; exact h
        | step _ ih => intro x hx; exact List.mem_append_left _ (ih x hx)
      have hstall : Exists fun k => k < N /\
          forall x, Membership.mem (bfsReach N adj (k + 1)) x -> Membership.mem (bfsReach N adj k) x := by
        exact Classical.byContradiction (fun hno => by
          have hgrow : forall k, k <= N -> k + 1 <= (dedup (bfsReach N adj k)).length := by
            intro k
            induction k with
            | zero => intro _; simp [bfsReach, dedup]
            | succ k ih =>
              intro hle
              have hklt : k < N := by omega
              have hex : Exists fun y => Membership.mem (bfsReach N adj (k + 1)) y /\
                  Not (Membership.mem (bfsReach N adj k) y) :=
                Classical.byContradiction (fun hnone => hno (Exists.intro k (And.intro hklt (fun y hy =>
                  Classical.byContradiction (fun hnk => hnone (Exists.intro y (And.intro hy hnk)))))))
              cases hex with | intro y hy =>
                have hlt := nodup_length_lt_of_ssubset (dedup (bfsReach N adj k)) (dedup (bfsReach N adj (k + 1)))
                  (nodup_dedup _)
                  (fun x hx => (mem_dedup _ x).mpr (List.mem_append_left _ ((mem_dedup _ x).mp hx)))
                  (Exists.intro y (And.intro ((mem_dedup _ y).mpr hy.1)
                    (fun hm => hy.2 ((mem_dedup _ y).mp hm))))
                have := ih (by omega); omega
          have hbound : (dedup (bfsReach N adj N)).length <= N := by
            have hle := nodup_length_le_of_subset (dedup (bfsReach N adj N)) (List.range' 1 N)
              (nodup_dedup _) (fun x hx => hsubR N x ((mem_dedup _ x).mp hx))
            simp only [List.length_range'] at hle; exact hle
          have := hgrow N (Nat.le_refl N); omega)
      cases hstall with | intro k hk =>
        let S : Nat -> Bool := fun x => (bfsReach N adj k).any (fun y => decide (y = x))
        have hS_iff : forall x, S x = true <-> Membership.mem (bfsReach N adj k) x := fun x => by
          unfold S; simp only [List.any_eq_true, decide_eq_true_eq]
          exact Iff.intro (fun h => match h with | Exists.intro y hy => by rw [<- hy.2]; exact hy.1)
            (fun h => Exists.intro x (And.intro h rfl))
        have hS1 : S 1 = true := (hS_iff 1).mpr (hmono 0 k (Nat.zero_le k) 1 (List.mem_cons_self ..))
        have hSN : S N = false := by
          cases h : S N with | false => rfl | true =>
            exact False.elim (hnotN (hmono k N (Nat.le_of_lt hk.1) N ((hS_iff N).mp h)))
        have hEv := ex45CutModel_satisfies_condS3 S hS1 hSN c hc
        have hAntTrue : evalVarEqList (ex45CutEnv S) c.ant := by
          intro p hp
          cases hsh.1 p hp with
          | inr hv =>
            cases hv with | intro a ha => cases ha with | intro b hb =>
              have h0 := (hL0.1 p hp).1; rw [hb.2.2.2] at h0; cases h0
          | inl he =>
            cases he with | intro i hi => cases hi with | intro j hj =>
              have hi1 := hj.1; have hij := hj.2.1; have hjN := hj.2.2.1
              rw [hj.2.2.2]; unfold ex45EdgePair; rw [eval_canonVarEq]
              have hadjIJ : adj i j = true := by
                unfold adj ex45Adj; simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
                refine And.intro (by omega) (Exists.intro p (And.intro hp ?_))
                rw [hj.2.2.2]; unfold ex45UndirEdge
                rw [Nat.min_eq_left (Nat.le_of_lt hij), Nat.max_eq_right (Nat.le_of_lt hij)]
              have hadjJI : adj j i = true := by
                unfold adj ex45Adj; simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
                refine And.intro (by omega) (Exists.intro p (And.intro hp ?_))
                rw [hj.2.2.2]; unfold ex45UndirEdge
                rw [Nat.min_eq_right (Nat.le_of_lt hij), Nat.max_eq_left (Nat.le_of_lt hij)]
              cases hSi : S i with
              | true =>
                have hjMem : Membership.mem (bfsReach N adj (k + 1)) j := by
                  unfold bfsReach; apply List.mem_append_right
                  exact List.mem_filter.mpr (And.intro
                    ((mem_range'_iff 1 N j).mpr (And.intro (by omega) (by omega)))
                    (List.any_eq_true.mpr (Exists.intro i (And.intro ((hS_iff i).mp hSi) hadjIJ))))
                have hSj : S j = true := (hS_iff j).mpr (hk.2 j hjMem)
                simp only [ex45CutEnv, hSi, hSj]
              | false =>
                cases hSj : S j with
                | false => simp only [ex45CutEnv, hSi, hSj]
                | true =>
                  have hiMem : Membership.mem (bfsReach N adj (k + 1)) i := by
                    unfold bfsReach; apply List.mem_append_right
                    exact List.mem_filter.mpr (And.intro
                      ((mem_range'_iff 1 N i).mpr (And.intro (by omega) (by omega)))
                      (List.any_eq_true.mpr (Exists.intro j (And.intro ((hS_iff j).mp hSj) hadjJI))))
                  have hSiT : S i = true := (hS_iff i).mpr (hk.2 i hiMem)
                  rw [hSiT] at hSi; cases hSi
        have hHead := hEv hAntTrue; rw [hcHead] at hHead
        have htf := (eval_canonVarEq zPool (ex45CutEnv S) (.inr .z0) (.inr .z0p)).mp hHead
        cases htf)
  cases bfsReach_has_walk (by omega) adj N N hReachN with
  | intro ws hws =>
    cases walk_erase_loops ws.length ws 1 N rfl hws.1 hws.2.1 hws.2.2 with
    | intro vs hvs =>
      have hvsB : forall v, Membership.mem vs v -> 1 <= v /\ v <= N := by
        have haux : forall l, IsAdjWalk N adj l -> forall v, Membership.mem l v -> 1 <= v /\ v <= N := by
          intro l
          induction l with
          | nil => intro h; cases h
          | cons a rest ihl =>
            intro hl v hv
            cases List.mem_cons.mp hv with
            | inl hva => rw [hva]; cases rest with | nil => exact hl | cons _ _ => exact And.intro hl.1 hl.2.1
            | inr hvr => cases rest with | nil => cases hvr | cons _ _ => exact ihl hl.2.2.2 v hvr
        exact haux vs hvs.2.1
      have hlen2 : 2 <= vs.length := by
        cases vs with
        | nil => cases hvs.2.2.1
        | cons a rest =>
          cases rest with
          | nil =>
            have h1 : a = 1 := Option.some.inj hvs.2.2.1
            have h2 : a = N := by
              have hl := hvs.2.2.2
              simp only [List.getLast?_singleton, Option.some.injEq] at hl
              exact hl
            omega
          | cons _ _ => simp
      have hsp : IsSimple1NPath N vs :=
        And.intro (And.intro hvs.1 (And.intro hvs.2.2.1 (And.intro hlen2 hvsB))) hvs.2.2.2
      have hsub : Subsumes (ex45PathClause N vs) c := by
        refine And.intro (fun p hp => ?_) (Or.inl hcHead.symm)
        have hraw := (mem_pathAnt_iff hsp.1.1 hsp.1.2.2.2 p).mp hp
        have haux : forall l, IsAdjWalk N adj l -> forall q, Membership.mem (pathRawAnt zPool l) q ->
            Membership.mem c.ant q := by
          intro l
          induction l with
          | nil => intro _ _ h; cases h
          | cons a rest ihl =>
            intro hl q hq
            cases rest with
            | nil => cases hq
            | cons b bs =>
              unfold pathRawAnt at hq
              cases List.mem_cons.mp hq with
              | inl heq =>
                have hadj := hl.2.2.1
                unfold adj ex45Adj at hadj
                simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hadj
                cases hadj.2 with | intro q0 hq0 => rw [heq, <- hq0.2]; exact hq0.1
              | inr hr => exact ihl hl.2.2.2 q hr
        exact haux vs hvs.2.1 p hraw
      have hmemP := ex45_pathClause_mem_condS3 hN hsp
      have hEq : ex45PathClause N vs = c :=
        Classical.byContradiction (fun hne => pruneSubsumed_irredundant _ hmemP hc hne hsub)
      exact Exists.intro vs (And.intro hsp hEq.symm)

/-- If vertex `cur` does not occur in `l`, no edge of `pathRawAnt zPool l` has `cur` as an endpoint. -/
theorem ex45UndirEdge_not_mem_pathRawAnt_of_not_mem (zPool : List Ex45Z) (cur x : Nat) :
    (l : List Nat) -> Not (Membership.mem l cur) ->
    Not (Membership.mem (pathRawAnt zPool l) (ex45UndirEdge zPool cur x)) := by
  intro l hnot hm
  cases mem_pathRawAnt_spec zPool l _ hm with
  | intro a ha => cases ha with | intro b hb =>
    have heq := ex45EdgePair_inj zPool hb.2.2.2
    have hcur : cur = a \/ cur = b := by have h1 := heq.1; have h2 := heq.2; omega
    cases hcur with
    | inl h1 => exact hnot (by rw [h1]; exact hb.1)
    | inr h2 => exact hnot (by rw [h2]; exact hb.2.1)

/-- Injectivity of `pathRawAnt` on `Nodup` paths sharing the same starting vertex. -/
theorem pathRawAnt_injective (zPool : List Ex45Z) :
    (vs1 vs2 : List Nat) -> (cur : Nat) ->
    vs1.Nodup -> vs2.Nodup -> vs1.head? = some cur -> vs2.head? = some cur ->
    (forall p, Membership.mem (pathRawAnt zPool vs1) p <-> Membership.mem (pathRawAnt zPool vs2) p) ->
    vs1 = vs2
  | [], _, _, _, _, h1, _, _ => by cases h1
  | [a], vs2, cur, _, _, h1, h2, hiff => by
    have ha : a = cur := Option.some.inj h1; subst a
    cases vs2 with
    | nil => cases h2
    | cons b rest =>
      have hb : b = cur := Option.some.inj h2; subst b
      cases rest with
      | nil => rfl
      | cons c _ =>
        exact False.elim (by cases (hiff (ex45UndirEdge zPool cur c)).mpr (List.mem_cons_self ..))
  | a :: x :: r1, vs2, cur, hnd1, hnd2, h1, h2, hiff => by
    have ha : a = cur := Option.some.inj h1; subst a
    cases vs2 with
    | nil => cases h2
    | cons b rest2 =>
      have hb : b = cur := Option.some.inj h2; subst b
      cases rest2 with
      | nil =>
        exact False.elim (by cases (hiff (ex45UndirEdge zPool cur x)).mp (List.mem_cons_self ..))
      | cons y r2 =>
        have hnc1 := List.nodup_cons.mp hnd1
        have hnc2 := List.nodup_cons.mp hnd2
        have hmem2 := (hiff (ex45UndirEdge zPool cur x)).mp (List.mem_cons_self ..)
        unfold pathRawAnt at hmem2
        have hxy : x = y := by
          cases List.mem_cons.mp hmem2 with
          | inl heq => have hinj := ex45EdgePair_inj zPool heq; have h1 := hinj.1; have h2 := hinj.2; omega
          | inr hr =>
            exact False.elim (ex45UndirEdge_not_mem_pathRawAnt_of_not_mem zPool cur x (y :: r2) hnc2.1 hr)
        subst hxy
        have hiffRest : forall p, Membership.mem (pathRawAnt zPool (x :: r1)) p <->
            Membership.mem (pathRawAnt zPool (x :: r2)) p := by
          intro p
          have hne1 : Membership.mem (pathRawAnt zPool (x :: r1)) p -> Not (p = ex45UndirEdge zPool cur x) :=
            fun hm heq => ex45UndirEdge_not_mem_pathRawAnt_of_not_mem zPool cur x (x :: r1) hnc1.1
              (by rw [<- heq]; exact hm)
          have hne2 : Membership.mem (pathRawAnt zPool (x :: r2)) p -> Not (p = ex45UndirEdge zPool cur x) :=
            fun hm heq => ex45UndirEdge_not_mem_pathRawAnt_of_not_mem zPool cur x (x :: r2) hnc2.1
              (by rw [<- heq]; exact hm)
          constructor
          . intro hm
            cases List.mem_cons.mp ((hiff p).mp (List.mem_cons_of_mem _ hm)) with
            | inl heq => exact False.elim (hne1 hm heq)
            | inr hr => exact hr
          . intro hm
            cases List.mem_cons.mp ((hiff p).mpr (List.mem_cons_of_mem _ hm)) with
            | inl heq => exact False.elim (hne2 hm heq)
            | inr hr => exact hr
        have htail := pathRawAnt_injective zPool (x :: r1) (x :: r2) x hnc1.2 hnc2.2 rfl rfl hiffRest
        rw [htail]

/-- Injectivity of `ex45PathClause N` on simple `1 -> N` paths. -/
theorem ex45PathClause_inj {N : Nat} {vs1 vs2 : List Nat}
    (hp1 : IsSimple1NPath N vs1) (hp2 : IsSimple1NPath N vs2)
    (heq : ex45PathClause N vs1 = ex45PathClause N vs2) : vs1 = vs2 := by
  have hant : pathAnt (condZPool (ex45Lits N)) vs1 = pathAnt (condZPool (ex45Lits N)) vs2 :=
    congrArg HornClause.ant heq
  exact pathRawAnt_injective (condZPool (ex45Lits N)) vs1 vs2 1 hp1.1.1 hp2.1.1 hp1.1.2.1 hp2.1.2.1
    (fun p => by
      rw [<- mem_pathAnt_iff hp1.1.1 hp1.1.2.2.2 p, <- mem_pathAnt_iff hp2.1.1 hp2.1.2.2.2 p, hant])

/-- The filtered list of all `L_0`-clauses belonging to `condS3 (ex45Lits N)`. -/
def ex45L0Clauses (N : Nat) : List (HornClause ex45Sig Ex45Z) :=
  (condS3 (ex45Lits N)).filter (clauseInLangWBool [])

/-- Length of `sublists l` is `2 ^ l.length`. -/
theorem sublists_length {alpha : Type} : (l : List alpha) -> (sublists l).length = 2 ^ l.length
  | [] => rfl
  | _ :: xs => by
    unfold sublists
    rw [List.length_append, List.length_map, sublists_length xs, List.length_cons, Nat.pow_succ]; omega

/-- Every member of `sublists l` is a `Nodup` subset of `l`. -/
theorem sublists_subset_nodup {alpha : Type} : (l : List alpha) -> l.Nodup ->
    forall s, Membership.mem (sublists l) s ->
      s.Nodup /\ (forall x, Membership.mem s x -> Membership.mem l x)
  | [], _, s, hs => by
    simp only [sublists, List.mem_singleton] at hs; rw [hs]
    exact And.intro List.nodup_nil (fun _ h => by cases h)
  | a :: xs, hnd, s, hs => by
    have hnc := List.nodup_cons.mp hnd
    unfold sublists at hs
    cases List.mem_append.mp hs with
    | inl h1 =>
      have ih := sublists_subset_nodup xs hnc.2 s h1
      exact And.intro ih.1 (fun x hx => List.mem_cons_of_mem _ (ih.2 x hx))
    | inr h2 =>
      cases List.mem_map.mp h2 with | intro t ht =>
        have ih := sublists_subset_nodup xs hnc.2 t ht.1
        rw [<- ht.2]
        refine And.intro (List.nodup_cons.mpr (And.intro (fun h => hnc.1 (ih.2 a h)) ih.1))
          (fun x hx => match List.mem_cons.mp hx with
            | Or.inl hxa => by rw [hxa]; exact List.mem_cons_self ..
            | Or.inr hxt => List.mem_cons_of_mem _ (ih.2 x hxt))

/-- `sublists l` is `Nodup` whenever `l` is `Nodup`. -/
theorem sublists_nodup {alpha : Type} : (l : List alpha) -> l.Nodup -> (sublists l).Nodup
  | [], _ => list_nodup_singleton []
  | a :: xs, hnd => by
    have hnc := List.nodup_cons.mp hnd
    have ih := sublists_nodup xs hnc.2
    unfold sublists
    refine List.nodup_append.mpr (And.intro ih
      (And.intro (list_nodup_map_of_inj (fun s => a :: s) (fun _ _ h => (List.cons.inj h).2) _ ih) ?_))
    intro s hs t ht heq
    cases List.mem_map.mp ht with | intro u hu =>
      rw [<- hu.2] at heq; rw [heq] at hs
      exact hnc.1 ((sublists_subset_nodup xs hnc.2 (a :: u) hs).2 a (List.mem_cons_self ..))

/-- `List.range' s n` is `Nodup`. -/
theorem range'_nodup : (s n : Nat) -> (List.range' s n).Nodup
  | _, 0 => List.nodup_nil
  | s, n + 1 =>
    List.nodup_cons.mpr (And.intro
      (fun h => by have hr := (mem_range'_iff (s + 1) n s).mp h; omega) (range'_nodup (s + 1) n))

/-- Every simple `1 -> N` path clause belongs to `ex45L0Clauses N`. -/
theorem ex45_pathClause_mem_L0Clauses {N : Nat} (hN : 2 <= N) {vs : List Nat} (hsp : IsSimple1NPath N vs) :
    Membership.mem (ex45L0Clauses N) (ex45PathClause N vs) := by
  have hmemS3 := ex45_pathClause_mem_condS3 hN hsp
  have hL0 : ClauseInLangW [] (ex45PathClause N vs) := by
    refine And.intro (fun p hp => ?_) ?_
    . have hraw := (mem_pathAnt_iff hsp.1.1 hsp.1.2.2.2 p).mp hp
      cases mem_pathRawAnt_spec _ _ p hraw with | intro a ha => cases ha with | intro b hb =>
        rw [hb.2.2.2]; unfold ex45UndirEdge ex45EdgePair canonVarEq
        by_cases hc : varRank (condZPool (ex45Lits N)) (.inr (.zR (min a b) (max a b))) <
            varRank (condZPool (ex45Lits N)) (.inr (.zL (min a b) (max a b))) <;>
          simp [hc, InLangW]
    . unfold ex45PathClause ex45Z0Pair canonVarEq
      by_cases hc : varRank (condZPool (ex45Lits N)) (.inr .z0p) <
          varRank (condZPool (ex45Lits N)) (.inr .z0) <;> simp [hc, InLangW]
  exact List.mem_filter.mpr (And.intro hmemS3 ((clauseInLangWBool_eq_true_iff [] _).mpr hL0))

/-- **Paper Example 4.5 (Part 2 - Exponential Lower Bound `>= 2^{N-2}`):**
For every `N >= 2`, `condS3 (ex45Lits N)` contains at least `2^{N-2}` distinct minimal `L_0`-clauses. -/
theorem ex45_exp_lower_bound {N : Nat} (hN : 2 <= N) :
    2 ^ (N - 2) <= (ex45L0Clauses N).length := by
  let mids := sublists (List.range' 2 (N - 2))
  let toPath : List Nat -> List Nat := fun mid => 1 :: (mid ++ [N])
  have hmidSP : forall mid, Membership.mem mids mid -> IsSimple1NPath N (toPath mid) := by
    intro mid hmid
    have hsn := sublists_subset_nodup (List.range' 2 (N - 2)) (range'_nodup 2 (N - 2)) mid hmid
    have hmidB : forall x, Membership.mem mid x -> 2 <= x /\ x < N := fun x hx => by
      have hr := (mem_range'_iff 2 (N - 2) x).mp (hsn.2 x hx); omega
    have hndApp : (mid ++ [N]).Nodup :=
      List.nodup_append.mpr (And.intro hsn.1 (And.intro (list_nodup_singleton N)
        (fun x hx y hy heq => by
          simp only [List.mem_singleton] at hy; rw [hy] at heq; have := hmidB x hx; omega)))
    have hnd : (toPath mid).Nodup :=
      List.nodup_cons.mpr (And.intro (fun h => by
        cases List.mem_append.mp h with
        | inl h1 => have := hmidB 1 h1; omega
        | inr h2 => simp only [List.mem_singleton] at h2; omega) hndApp)
    refine And.intro (And.intro hnd (And.intro rfl (And.intro (by simp [toPath]) ?_))) ?_
    . intro v hv
      cases List.mem_cons.mp hv with
      | inl h1 => rw [h1]; omega
      | inr hr => cases List.mem_append.mp hr with
        | inl h2 => have := hmidB v h2; omega
        | inr h3 => simp only [List.mem_singleton] at h3; rw [h3]; omega
    . unfold toPath
      have hne : Not (mid ++ [N] = []) := by simp
      rw [List.getLast?_cons_of_ne_nil hne, list_getLast?_append_of_ne_nil mid [N] (by simp)]; rfl
  let mapped := mids.map (fun mid => ex45PathClause N (toPath mid))
  have hndMapped : mapped.Nodup := by
    have haux : forall (l : List (List Nat)), l.Nodup ->
        (forall a, Membership.mem l a -> Membership.mem mids a) ->
        (l.map (fun mid => ex45PathClause N (toPath mid))).Nodup := by
      intro l
      induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons a rest ihl =>
        intro hndl hsubl
        have hnc := List.nodup_cons.mp hndl
        refine List.nodup_cons.mpr (And.intro (fun hm => ?_)
          (ihl hnc.2 (fun x hx => hsubl x (List.mem_cons_of_mem _ hx))))
        cases List.mem_map.mp hm with | intro b hb =>
          have hpEq := ex45PathClause_inj (hmidSP b (hsubl b (List.mem_cons_of_mem _ hb.1)))
            (hmidSP a (hsubl a (List.mem_cons_self ..))) hb.2
          rw [List.append_cancel_right (List.cons.inj hpEq).2] at hb; exact hnc.1 hb.1
    exact haux mids (sublists_nodup _ (range'_nodup 2 (N - 2))) (fun _ h => h)
  have hsub : forall c, Membership.mem mapped c -> Membership.mem (ex45L0Clauses N) c := fun c hc => by
    cases List.mem_map.mp hc with | intro mid hmid =>
      rw [<- hmid.2]; exact ex45_pathClause_mem_L0Clauses hN (hmidSP mid hmid.1)
  have hle := nodup_length_le_of_subset mapped (ex45L0Clauses N) hndMapped hsub
  have hmlen : mapped.length = 2 ^ (N - 2) := by
    simp only [mapped, List.length_map, mids, sublists_length, List.length_range']
  rw [hmlen] at hle; exact hle

/-- Exact DFS enumeration of all simple paths from `cur` to `N` using remaining internal vertices
from `rem` (bounded by `fuel`). -/
def allSimplePathsFrom (N : Nat) : Nat -> Nat -> List Nat -> List (List Nat)
  | 0, cur, _ => [[cur, N]]
  | fuel + 1, cur, rem =>
    [cur, N] :: rem.flatMap (fun next =>
      (allSimplePathsFrom N fuel next (rem.filter (fun x => !(decide (x = next))))).map
        (fun rest => cur :: rest))

/-- Complete finite list of all simple `1 -> N` paths in `K_N`. -/
def allSimple1NPaths (N : Nat) : List (List Nat) :=
  if N < 2 then [] else allSimplePathsFrom N (N - 2) 1 (List.range' 2 (N - 2))

/-- Soundness and `Nodup` of `allSimplePathsFrom`. -/
theorem allSimplePathsFrom_sound (N : Nat) :
    (fuel cur : Nat) -> (rem : List Nat) ->
    1 <= cur -> cur < N -> rem.Nodup -> Not (Membership.mem rem cur) ->
    (forall x, Membership.mem rem x -> 2 <= x /\ x < N) ->
    (allSimplePathsFrom N fuel cur rem).Nodup /\
    (forall vs, Membership.mem (allSimplePathsFrom N fuel cur rem) vs ->
      vs.Nodup /\ vs.head? = some cur /\ vs.getLast? = some N /\ 2 <= vs.length /\
      (forall v, Membership.mem vs v -> v = cur \/ v = N \/ Membership.mem rem v))
  | 0, cur, rem, _, hcurN, _, _, _ => by
    refine And.intro (list_nodup_singleton [cur, N]) (fun vs hvs => ?_)
    simp only [allSimplePathsFrom, List.mem_singleton] at hvs; rw [hvs]
    refine And.intro (List.nodup_cons.mpr (And.intro (by simp; omega) (list_nodup_singleton N)))
      (And.intro rfl (And.intro rfl (And.intro (Nat.le_refl 2) (fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        cases hv with | inl h1 => exact Or.inl h1 | inr h2 => exact Or.inr (Or.inl h2)))))
  | fuel + 1, cur, rem, hcur1, hcurN, hndR, hnotC, hremB => by
    unfold allSimplePathsFrom
    have hrec : forall next, Membership.mem rem next ->
        (allSimplePathsFrom N fuel next (rem.filter (fun x => !(decide (x = next))))).Nodup /\
        (forall vs, Membership.mem (allSimplePathsFrom N fuel next (rem.filter (fun x => !(decide (x = next))))) vs ->
          vs.Nodup /\ vs.head? = some next /\ vs.getLast? = some N /\ 2 <= vs.length /\
          (forall v, Membership.mem vs v -> v = next \/ v = N \/
            (Membership.mem rem v /\ Not (v = next)))) := fun next hnext => by
      have hnB := hremB next hnext
      have ih := allSimplePathsFrom_sound N fuel next (rem.filter (fun x => !(decide (x = next))))
        (by omega) hnB.2 (nodup_filter _ rem hndR)
        (fun h => by have := List.mem_filter.mp h; simp at this)
        (fun x hx => hremB x (List.mem_filter.mp hx).1)
      refine And.intro ih.1 (fun vs hvs => ?_)
      have hsp := ih.2 vs hvs
      refine And.intro hsp.1 (And.intro hsp.2.1 (And.intro hsp.2.2.1 (And.intro hsp.2.2.2.1 (fun v hv => ?_))))
      cases hsp.2.2.2.2 v hv with
      | inl h1 => exact Or.inl h1
      | inr h2 => cases h2 with
        | inl h3 => exact Or.inr (Or.inl h3)
        | inr h4 =>
          have hf := List.mem_filter.mp h4
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hf
          exact Or.inr (Or.inr hf)
    have hflatSpec : forall vs, Membership.mem (rem.flatMap (fun next =>
        (allSimplePathsFrom N fuel next (rem.filter (fun x => !(decide (x = next))))).map
          (fun rest => cur :: rest))) vs ->
        vs.Nodup /\ vs.head? = some cur /\ vs.getLast? = some N /\ 3 <= vs.length /\
        (forall v, Membership.mem vs v -> v = cur \/ v = N \/ Membership.mem rem v) := by
      intro vs hvs
      cases List.mem_flatMap.mp hvs with | intro next hnext =>
        cases List.mem_map.mp hnext.2 with | intro rest hrest =>
          have hsp := (hrec next hnext.1).2 rest hrest.1
          rw [<- hrest.2]
          have hcurNotRest : Not (Membership.mem rest cur) := fun hm =>
            match hsp.2.2.2.2 cur hm with
            | Or.inl h1 => hnotC (by rw [h1]; exact hnext.1)
            | Or.inr (Or.inl h2) => by omega
            | Or.inr (Or.inr h3) => hnotC h3.1
          refine And.intro (List.nodup_cons.mpr (And.intro hcurNotRest hsp.1))
            (And.intro rfl (And.intro ?_ (And.intro (by have := hsp.2.2.2.1; simp; omega) (fun v hv => ?_))))
          . have hne : Not (rest = []) := fun h => by rw [h] at hsp; cases hsp.2.1
            rw [List.getLast?_cons_of_ne_nil hne]; exact hsp.2.2.1
          . cases List.mem_cons.mp hv with
            | inl hvc => exact Or.inl hvc
            | inr hvr => cases hsp.2.2.2.2 v hvr with
              | inl h1 => rw [h1]; exact Or.inr (Or.inr hnext.1)
              | inr h2 => cases h2 with
                | inl h3 => exact Or.inr (Or.inl h3)
                | inr h4 => exact Or.inr (Or.inr h4.1)
    have hndFlat : (rem.flatMap (fun next =>
        (allSimplePathsFrom N fuel next (rem.filter (fun x => !(decide (x = next))))).map
          (fun rest => cur :: rest))).Nodup := by
      have haux : forall (l : List Nat), l.Nodup ->
          (forall x, Membership.mem l x -> Membership.mem rem x) ->
          (l.flatMap (fun next =>
            (allSimplePathsFrom N fuel next (rem.filter (fun x => !(decide (x = next))))).map
              (fun rest => cur :: rest))).Nodup := by
        intro l
        induction l with
        | nil => intro _ _; exact List.nodup_nil
        | cons next rest ihl =>
          intro hndl hsubl
          have hnc := List.nodup_cons.mp hndl
          have hnextR := hsubl next (List.mem_cons_self ..)
          simp only [List.flatMap_cons]
          refine List.nodup_append.mpr (And.intro
            (list_nodup_map_of_inj (fun s => cur :: s) (fun _ _ h => (List.cons.inj h).2) _ (hrec next hnextR).1)
            (And.intro (ihl hnc.2 (fun x hx => hsubl x (List.mem_cons_of_mem _ hx))) ?_))
          intro a ha b hb heq
          rw [heq] at ha
          cases List.mem_map.mp ha with | intro r1 hr1 =>
            cases List.mem_flatMap.mp hb with | intro next2 hnext2 =>
              cases List.mem_map.mp hnext2.2 with | intro r2 hr2 =>
                have hr12 : r1 = r2 := (List.cons.inj (hr1.2.trans hr2.2.symm)).2
                have hhd1 := ((hrec next hnextR).2 r1 hr1.1).2.1
                have hhd2 := ((hrec next2 (hsubl next2 (List.mem_cons_of_mem _ hnext2.1))).2 r2 hr2.1).2.1
                rw [hr12] at hhd1
                have hnn : next = next2 := Option.some.inj (hhd1.symm.trans hhd2)
                rw [hnn] at hnc; exact hnc.1 hnext2.1
      exact haux rem hndR (fun _ h => h)
    refine And.intro (List.nodup_cons.mpr (And.intro (fun hm => by
      have h3 := (hflatSpec [cur, N] hm).2.2.2.1; simp at h3) hndFlat)) (fun vs hvs => ?_)
    cases List.mem_cons.mp hvs with
    | inl hnil =>
      rw [hnil]
      refine And.intro (List.nodup_cons.mpr (And.intro (by simp; omega) (list_nodup_singleton N)))
        (And.intro rfl (And.intro rfl (And.intro (Nat.le_refl 2) (fun v hv => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          cases hv with | inl h1 => exact Or.inl h1 | inr h2 => exact Or.inr (Or.inl h2)))))
    | inr hfl =>
      have hs := hflatSpec vs hfl
      exact And.intro hs.1 (And.intro hs.2.1 (And.intro hs.2.2.1
        (And.intro (by have := hs.2.2.2.1; omega) hs.2.2.2.2)))

/-- Completeness of `allSimplePathsFrom`. -/
theorem mem_allSimplePathsFrom {N : Nat} :
    (fuel : Nat) -> (cur : Nat) -> (rem vs : List Nat) ->
    vs.Nodup -> vs.head? = some cur -> vs.getLast? = some N ->
    vs.length <= fuel + 2 -> 2 <= vs.length ->
    (forall v, Membership.mem vs v -> v = cur \/ v = N \/ Membership.mem rem v) ->
    Membership.mem (allSimplePathsFrom N fuel cur rem) vs
  | 0, cur, _, vs, _, hhd, hlast, hle, hge, _ => by
    cases vs with
    | nil => cases hhd
    | cons a rest =>
      cases rest with
      | nil => simp at hge
      | cons b rest2 =>
        cases rest2 with
        | cons _ _ => simp at hle
        | nil =>
          have ha : a = cur := Option.some.inj hhd
          have hb : b = N := Option.some.inj hlast
          rw [ha, hb]; exact List.mem_cons_self ..
  | fuel + 1, cur, rem, vs, hnd, hhd, hlast, hle, hge, hmem => by
    cases vs with
    | nil => cases hhd
    | cons a rest =>
      have ha : a = cur := Option.some.inj hhd; subst a
      cases rest with
      | nil => simp at hge
      | cons b rest2 =>
        cases rest2 with
        | nil =>
          have hb : b = N := Option.some.inj hlast; subst b
          exact List.mem_cons_self ..
        | cons c rest3 =>
          unfold allSimplePathsFrom; apply List.mem_cons_of_mem
          have hnc := List.nodup_cons.mp hnd
          have hbNotCur : Not (b = cur) := fun h => hnc.1 (by rw [h]; exact List.mem_cons_self ..)
          have hbNotN : Not (b = N) := fun h => by
            have hNmem : Membership.mem (c :: rest3) N := List.mem_of_getLast? (by simpa using hlast)
            have hnc2 := List.nodup_cons.mp hnc.2
            exact hnc2.1 (by rw [h]; exact hNmem)
          have hbRem : Membership.mem rem b :=
            match hmem b (List.mem_cons_of_mem _ (List.mem_cons_self ..)) with
            | Or.inl h1 => False.elim (hbNotCur h1)
            | Or.inr (Or.inl h2) => False.elim (hbNotN h2)
            | Or.inr (Or.inr h3) => h3
          refine List.mem_flatMap.mpr (Exists.intro b (And.intro hbRem
            (List.mem_map.mpr (Exists.intro (b :: c :: rest3) (And.intro ?_ rfl)))))
          refine mem_allSimplePathsFrom fuel b (rem.filter (fun x => !(decide (x = b))))
            (b :: c :: rest3) hnc.2 rfl (by simpa using hlast)
            (by simp only [List.length_cons] at hle |-; omega) (by simp) ?_
          intro v hv
          by_cases hvb : v = b
          . exact Or.inl hvb
          . cases hmem v (List.mem_cons_of_mem _ hv) with
            | inl hva => exact False.elim (hnc.1 (by rw [<- hva]; exact hv))
            | inr h2 => cases h2 with
              | inl hvN => exact Or.inr (Or.inl hvN)
              | inr hvR => exact Or.inr (Or.inr (List.mem_filter.mpr (And.intro hvR (by simp [hvb]))))

/-- **Exact Cardinality of Minimal `L_0`-Clauses (`ex45L0Clauses_length_eq`):**
For every `N >= 2`, the number of minimal `L_0`-clauses in `condS3 (ex45Lits N)` equals the exact
number of simple `1 -> N` paths in `K_N`. -/
theorem ex45L0Clauses_length_eq {N : Nat} (hN : 2 <= N) :
    (ex45L0Clauses N).length = (allSimple1NPaths N).length := by
  have hlt2 : Not (N < 2) := by omega
  have hallDef : allSimple1NPaths N = allSimplePathsFrom N (N - 2) 1 (List.range' 2 (N - 2)) := by
    unfold allSimple1NPaths; simp [hlt2]
  have hsound := allSimplePathsFrom_sound N (N - 2) 1 (List.range' 2 (N - 2))
    (Nat.le_refl 1) (by omega) (range'_nodup 2 (N - 2))
    (fun h => by have := (mem_range'_iff 2 (N - 2) 1).mp h; omega)
    (fun x hx => by have := (mem_range'_iff 2 (N - 2) x).mp hx; omega)
  have hallNd : (allSimple1NPaths N).Nodup := by rw [hallDef]; exact hsound.1
  have hallSP : forall vs, Membership.mem (allSimple1NPaths N) vs -> IsSimple1NPath N vs := fun vs hvs => by
    rw [hallDef] at hvs; have hs := hsound.2 vs hvs
    refine And.intro (And.intro hs.1 (And.intro hs.2.1 (And.intro hs.2.2.2.1 (fun v hv => ?_)))) hs.2.2.1
    cases hs.2.2.2.2 v hv with
    | inl h1 => rw [h1]; omega
    | inr h2 => cases h2 with
      | inl h3 => rw [h3]; omega
      | inr h4 => have := (mem_range'_iff 2 (N - 2) v).mp h4; omega
  have hSPMem : forall vs, IsSimple1NPath N vs -> Membership.mem (allSimple1NPaths N) vs := fun vs hsp => by
    rw [hallDef]
    have hlen : vs.length <= N := by
      have hle := nodup_length_le_of_subset vs (List.range' 1 N) hsp.1.1
        (fun v hv => (mem_range'_iff 1 N v).mpr (by have := hsp.1.2.2.2 v hv; omega))
      simp only [List.length_range'] at hle; exact hle
    exact mem_allSimplePathsFrom (N - 2) 1 (List.range' 2 (N - 2)) vs
      hsp.1.1 hsp.1.2.1 hsp.2 (by omega) hsp.1.2.2.1 (fun v hv => by
        have hvB := hsp.1.2.2.2 v hv
        by_cases h1 : v = 1
        . exact Or.inl h1
        . by_cases h2 : v = N
          . exact Or.inr (Or.inl h2)
          . exact Or.inr (Or.inr ((mem_range'_iff 2 (N - 2) v).mpr (And.intro (by omega) (by omega)))))
  let mapped := (allSimple1NPaths N).map (ex45PathClause N)
  have hndMapped : mapped.Nodup := by
    have haux : forall (l : List (List Nat)), l.Nodup ->
        (forall vs, Membership.mem l vs -> IsSimple1NPath N vs) ->
        (l.map (ex45PathClause N)).Nodup := by
      intro l
      induction l with
      | nil => intro _ _; exact List.nodup_nil
      | cons a rest ihl =>
        intro hndl hsl
        have hnc := List.nodup_cons.mp hndl
        refine List.nodup_cons.mpr (And.intro (fun hm => ?_)
          (ihl hnc.2 (fun x hx => hsl x (List.mem_cons_of_mem _ hx))))
        cases List.mem_map.mp hm with | intro b hb =>
          have hab := ex45PathClause_inj (hsl b (List.mem_cons_of_mem _ hb.1))
            (hsl a (List.mem_cons_self ..)) hb.2
          rw [hab] at hb; exact hnc.1 hb.1
    exact haux (allSimple1NPaths N) hallNd hallSP
  have hsub1 : forall c, Membership.mem mapped c -> Membership.mem (ex45L0Clauses N) c := fun c hc => by
    cases List.mem_map.mp hc with | intro vs hvs =>
      rw [<- hvs.2]; exact ex45_pathClause_mem_L0Clauses hN (hallSP vs hvs.1)
  have hsub2 : forall c, Membership.mem (ex45L0Clauses N) c -> Membership.mem mapped c := fun c hc => by
    have hf := List.mem_filter.mp hc
    cases ex45_L0_clause_is_simplePath hN hf.1 ((clauseInLangWBool_eq_true_iff [] c).mp hf.2) with
    | intro vs hvs =>
      rw [hvs.2]; exact List.mem_map.mpr (Exists.intro vs (And.intro (hSPMem vs hvs.1) rfl))
  have hle1 := nodup_length_le_of_subset mapped (ex45L0Clauses N) hndMapped hsub1
  have hle2 := nodup_length_le_of_subset (ex45L0Clauses N) mapped
    (nodup_filter _ (condS3 (ex45Lits N)) (pruneSubsumed_nodup _)) hsub2
  simp only [mapped, List.length_map] at hle1 hle2; omega

/-- **Paper Example 4.5 Exact Minimal `L_0`-Clause Counts for `N = 2, 3, 4, 5`:**
The counts equal `1, 2, 5, 16` (`sum_{k=0}^{N-2} P(N-2, k)`). -/
theorem ex45_exact_counts_2_to_5 :
    (ex45L0Clauses 2).length = 1 /\
    (ex45L0Clauses 3).length = 2 /\
    (ex45L0Clauses 4).length = 5 /\
    (ex45L0Clauses 5).length = 16 := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . rw [ex45L0Clauses_length_eq (by omega)]; rfl
  . rw [ex45L0Clauses_length_eq (by omega)]; rfl
  . rw [ex45L0Clauses_length_eq (by omega)]; rfl
  . rw [ex45L0Clauses_length_eq (by omega)]; rfl

/-- Clique clause suggested in Paper Footnote 6 for vertex subset `X` containing `1` and `N`. -/
def fn6CliqueClause (N : Nat) (X : List Nat) : HornClause ex45Sig Ex45Z :=
  let zPool := condZPool (ex45Lits N)
  let raw := X.flatMap (fun i => X.filterMap (fun j =>
    if i < j then some (ex45EdgePair zPool i j) else none))
  { ant := normAnt zPool raw, head := .varEq (ex45Z0Pair zPool).1 (ex45Z0Pair zPool).2 }

/-- **Negative Control NC2 (Footnote 6 Clique Non-Minimality Fix):**
For every `N >= 3` and any vertex subset `X` containing `1`, `m`, and `N` with `1 < m < N`,
`fn6CliqueClause N X` is strictly subsumed by `ex45PathClause N [1, N]` and excluded from
`condS3 (ex45Lits N)`. -/
theorem nc2_footnote6_clique_not_minimal {N m : Nat} {X : List Nat}
    (h1m : 1 < m) (hmN : m < N)
    (h1X : Membership.mem X 1) (hmX : Membership.mem X m) (hNX : Membership.mem X N) :
    Subsumes (ex45PathClause N [1, N]) (fn6CliqueClause N X) /\
    Not (ex45PathClause N [1, N] = fn6CliqueClause N X) /\
    Not (Membership.mem (condS3 (ex45Lits N)) (fn6CliqueClause N X)) := by
  let zPool := condZPool (ex45Lits N)
  have h1N : 1 < N := by omega
  have hsp1N : IsSimple1NPath N [1, N] :=
    And.intro (And.intro (List.nodup_cons.mpr (And.intro (by simp; omega) (list_nodup_singleton N)))
      (And.intro rfl (And.intro (Nat.le_refl 2) (fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        cases hv with | inl h1 => rw [h1]; omega | inr h2 => rw [h2]; omega)))) rfl
  have h1N_ant : (ex45PathClause N [1, N]).ant = [ex45EdgePair zPool 1 N] := by
    unfold ex45PathClause pathAnt pathRawAnt ex45UndirEdge
    rw [Nat.min_eq_left (Nat.le_of_lt h1N), Nat.max_eq_right (Nat.le_of_lt h1N)]
    have hvc := ex45EdgePair_validCanon (Nat.le_refl 1) h1N (Nat.le_refl N)
    unfold normAnt; simp only [hvc.2.2.1, ite_false]
    rw [canonVarEq_of_validCanonPair zPool hvc]; rfl
  have hmemEdge : forall a b, 1 <= a -> a < b -> b <= N ->
      Membership.mem X a -> Membership.mem X b ->
      Membership.mem (fn6CliqueClause N X).ant (ex45EdgePair zPool a b) := by
    intro a b ha hab hb haX hbX
    have hvc := ex45EdgePair_validCanon ha hab hb
    unfold fn6CliqueClause; dsimp only
    exact mem_normAnt_of_validCanon zPool
      (List.mem_flatMap.mpr (Exists.intro a (And.intro haX
        (List.mem_filterMap.mpr (Exists.intro b (And.intro hbX (by simp [zPool, hab]))))))) hvc
  have hsub : Subsumes (ex45PathClause N [1, N]) (fn6CliqueClause N X) := by
    refine And.intro (fun p hp => ?_) (Or.inl rfl)
    rw [h1N_ant, List.mem_singleton] at hp; rw [hp]
    exact hmemEdge 1 N (Nat.le_refl 1) h1N (Nat.le_refl N) h1X hNX
  have hne : Not (ex45PathClause N [1, N] = fn6CliqueClause N X) := by
    intro heq
    have h1mMem := hmemEdge 1 m (Nat.le_refl 1) h1m (Nat.le_of_lt hmN) h1X hmX
    rw [<- heq, h1N_ant, List.mem_singleton] at h1mMem
    have hinj := ex45EdgePair_inj zPool h1mMem; omega
  have hnotMem : Not (Membership.mem (condS3 (ex45Lits N)) (fn6CliqueClause N X)) := fun hmem =>
    pruneSubsumed_irredundant _ (ex45_pathClause_mem_condS3 (by omega) hsp1N) hmem hne hsub
  exact And.intro hsub (And.intro hne hnotMem)

/-- Concrete `NC2` witness at `N = 3, X = [1, 2, 3]`: the 3-edge clique clause is strictly subsumed
by the 1-edge path clause `[1, 3]` and excluded from `condS3 (ex45Lits 3)`. -/
theorem nc2_footnote6_concrete_n3 :
    Subsumes (ex45PathClause 3 [1, 3]) (fn6CliqueClause 3 [1, 2, 3]) /\
    Not (ex45PathClause 3 [1, 3] = fn6CliqueClause 3 [1, 2, 3]) /\
    Not (Membership.mem (condS3 (ex45Lits 3)) (fn6CliqueClause 3 [1, 2, 3])) :=
  nc2_footnote6_clique_not_minimal (by omega) (by omega)
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

end PNP.GhilardiGK22Example45LowerBound
