/-
Copyright (c) 2026 PNP Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.ResolutionBlackboardSpaceCore
import PNP.TreeCPDensityCore

/-!
# Pebbling DAGs, 2-XOR Substitution Formulas, and Black–White Tree Pebbling

Defines single-sink fan-in-2 pebbling DAGs (`PebDAG`), complete binary trees (`treePebDAG`),
pyramids (`pyrPebDAG`), 2-XOR substituted pebbling CNF formulas (`pebXorCNF`), and black–white
pebbling traces (`BWPebConfig`, `BWPebStep`, `BWPebTrace`, `bwPebCost`), culminating in the
unconditional binary-tree black–white pebbling lower bound `bwPeb_tree_lower_bound`.

Credit: prior propositional resolution clause-space formalizations include `cslib-frontier`
(`Logics/Propositional/Resolution/{Space,SpaceWidth,TreeLikeSpace,PigeonholeSpace,TseitinSpace}.lean`).
-/

namespace PNP

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.ResolutionBlackboardSpaceCore
open PNP.TreeCPDensityCore

/-! ## Section 1: Pebbling DAGs, Complete Binary Trees, Pyramids, and 2-XOR Formulas -/

/-- A fan-in-2 directed acyclic graph with topologically ordered vertices (`u, w < v`),
a designated sink vertex, and distinct predecessors at every internal vertex. -/
structure PebDAG where
  -- Total number of vertices in the DAG.
  numVerts : Nat
  -- Non-emptiness: at least one vertex exists.
  hasVert : 1 ≤ numVerts
  -- Designated sink vertex.
  sink : Fin numVerts
  -- Predecessor pair (`some (u, w)`) for internal vertices, or `none` for sources.
  parents : Fin numVerts → Option (Fin numVerts × Fin numVerts)
  -- Acyclicity via topological ordering: every predecessor has strictly smaller index.
  acyclic : ∀ v u w, parents v = some (u, w) → u.val < v.val ∧ w.val < v.val
  -- Distinct predecessors at every internal vertex.
  distinct_parents : ∀ v u w, parents v = some (u, w) → u ≠ w

/-- First XOR-pair variable `x_v` associated with vertex `v`. -/
def xorVarX {G : PebDAG} (v : Fin G.numVerts) : Fin (2 * G.numVerts) :=
  ⟨2 * v.val, by omega⟩

/-- Second XOR-pair variable `y_v` associated with vertex `v`. -/
def xorVarY {G : PebDAG} (v : Fin G.numVerts) : Fin (2 * G.numVerts) :=
  ⟨2 * v.val + 1, by omega⟩

/-- Injectivity of `xorVarX`. -/
theorem xorVarX_inj {G : PebDAG} {u v : Fin G.numVerts}
    (h : xorVarX u = xorVarX v) : u = v := by
  ext
  have hval := congrArg Fin.val h
  simp only [xorVarX] at hval
  omega

/-- Injectivity of `xorVarY`. -/
theorem xorVarY_inj {G : PebDAG} {u v : Fin G.numVerts}
    (h : xorVarY u = xorVarY v) : u = v := by
  ext
  have hval := congrArg Fin.val h
  simp only [xorVarY] at hval
  omega

/-- Equality characterization for even XOR-split variables `xorVarX`. -/
@[simp] theorem xorVarX_eq_iff {G : PebDAG} (u v : Fin G.numVerts) :
    xorVarX u = xorVarX v ↔ u = v :=
  ⟨xorVarX_inj, fun h => congrArg xorVarX h⟩

/-- Equality characterization for odd XOR-split variables `xorVarY`. -/
@[simp] theorem xorVarY_eq_iff {G : PebDAG} (u v : Fin G.numVerts) :
    xorVarY u = xorVarY v ↔ u = v :=
  ⟨xorVarY_inj, fun h => congrArg xorVarY h⟩

/-- Even XOR variable `xorVarX u` is always distinct from odd XOR variable `xorVarY v`. -/
@[simp] theorem xorVarX_ne_xorVarY {G : PebDAG} (u v : Fin G.numVerts) :
    xorVarX u ≠ xorVarY v := by
  intro h
  have hval := congrArg Fin.val h
  simp only [xorVarX, xorVarY] at hval
  omega

/-- Odd XOR variable `xorVarY u` is always distinct from even XOR variable `xorVarX v`. -/
@[simp] theorem xorVarY_ne_xorVarX {G : PebDAG} (u v : Fin G.numVerts) :
    xorVarY u ≠ xorVarX v :=
  fun h => xorVarX_ne_xorVarY v u h.symm

/-- Semantic XOR value `z_v = x_v ⊕ y_v` of vertex `v` under assignment `α`. -/
def xorVal {G : PebDAG} (α : Assignment (2 * G.numVerts)) (v : Fin G.numVerts) : Bool :=
  α (xorVarX v) != α (xorVarY v)

/-- Two 2-clauses encoding `z_v = true` (`x_v ⊕ y_v = 1`): `(x_v ∨ y_v) ∧ (¬x_v ∨ ¬y_v)`. -/
def pebXorTrueClauses (G : PebDAG) (v : Fin G.numVerts) : List (Clause (2 * G.numVerts)) :=
  [ [⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩],
    [⟨xorVarX v, false⟩, ⟨xorVarY v, false⟩] ]

/-- Two 2-clauses encoding `z_v = false` (`x_v ⊕ y_v = 0`): `(x_v ∨ ¬y_v) ∧ (¬x_v ∨ y_v)`. -/
def pebXorFalseClauses (G : PebDAG) (v : Fin G.numVerts) : List (Clause (2 * G.numVerts)) :=
  [ [⟨xorVarX v, true⟩, ⟨xorVarY v, false⟩],
    [⟨xorVarX v, false⟩, ⟨xorVarY v, true⟩] ]

/-- One of the 8 width-6 clauses encoding `(z_u ∧ z_w) → z_v` for polarity tuple `(au, aw, av)`. -/
def pebXorPropClause (G : PebDAG) (u w v : Fin G.numVerts) (au aw av : Bool) :
    Clause (2 * G.numVerts) :=
  [ ⟨xorVarX u, au⟩, ⟨xorVarY u, !au⟩,
    ⟨xorVarX w, aw⟩, ⟨xorVarY w, !aw⟩,
    ⟨xorVarX v, av⟩, ⟨xorVarY v, av⟩ ]

/-- All 8 clauses encoding `(z_u ∧ z_w) → z_v` at an internal vertex `v` with parents `(u, w)`. -/
def pebXorInternalClauses (G : PebDAG) (u w v : Fin G.numVerts) :
    List (Clause (2 * G.numVerts)) :=
  (List.product [false, true] (List.product [false, true] [false, true])).map
    (fun (au, aw, av) => pebXorPropClause G u w v au aw av)

/-- Clauses emitted for vertex `v`: source axiom (`z_v = 1`) or propagation axioms. -/
def pebXorVertexClauses (G : PebDAG) (v : Fin G.numVerts) : List (Clause (2 * G.numVerts)) :=
  match G.parents v with
  | none => pebXorTrueClauses G v
  | some (u, w) => pebXorInternalClauses G u w v

/-- The 2-XOR substituted pebbling CNF `pebXorCNF G` over `2 * G.numVerts` variables. -/
def pebXorCNF (G : PebDAG) : CNF (2 * G.numVerts) :=
  (List.finRange G.numVerts).flatMap (pebXorVertexClauses G) ++ pebXorFalseClauses G G.sink

/-- The deduplicated width of a clause is at most its list length. -/
theorem clauseWidth_le_length {n : Nat} (c : Clause n) : clauseWidth c ≤ c.length :=
  length_dedupLits_le c

/-- Every clause in `pebXorTrueClauses G v` has length `2`. -/
theorem pebXorTrueClauses_length {G : PebDAG} {v : Fin G.numVerts} {c : Clause (2 * G.numVerts)}
    (hc : c ∈ pebXorTrueClauses G v) : c.length = 2 := by
  simp only [pebXorTrueClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> rfl

/-- Every clause in `pebXorFalseClauses G v` has length `2`. -/
theorem pebXorFalseClauses_length {G : PebDAG} {v : Fin G.numVerts} {c : Clause (2 * G.numVerts)}
    (hc : c ∈ pebXorFalseClauses G v) : c.length = 2 := by
  simp only [pebXorFalseClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> rfl

/-- Every clause in `pebXorInternalClauses G u w v` has length `6`. -/
theorem pebXorInternalClauses_length {G : PebDAG} {u w v : Fin G.numVerts}
    {c : Clause (2 * G.numVerts)} (hc : c ∈ pebXorInternalClauses G u w v) : c.length = 6 := by
  simp only [pebXorInternalClauses, List.mem_map] at hc
  rcases hc with ⟨⟨au, aw, av⟩, _, rfl⟩
  rfl

/-- Every clause in `pebXorCNF G` has width at most `6`. -/
theorem cnfWidth_pebXorCNF_le_6 (G : PebDAG) : cnfWidth (pebXorCNF G) ≤ 6 := by
  apply cnfWidth_le_of_all
  intro c hc
  have hlen : c.length ≤ 6 := by
    simp only [pebXorCNF, List.mem_append, List.mem_flatMap] at hc
    rcases hc with ⟨v, _, hcv⟩ | hsink
    · unfold pebXorVertexClauses at hcv
      cases hpar : G.parents v with
      | none =>
          rw [hpar] at hcv
          have := pebXorTrueClauses_length hcv
          omega
      | some uw =>
          rw [hpar] at hcv
          have := pebXorInternalClauses_length hcv
          omega
    · have := pebXorFalseClauses_length hsink
      omega
  exact le_trans (clauseWidth_le_length c) hlen

private theorem length_flatMap_le_const {α β : Type} (f : α → List β) (B : Nat)
    (hf : ∀ a, (f a).length ≤ B) : ∀ xs : List α, (xs.flatMap f).length ≤ xs.length * B
  | [] => by simp
  | x :: xs => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hx := hf x
      have hxs := length_flatMap_le_const f B hf xs
      calc
        (f x).length + (xs.flatMap f).length ≤ B + xs.length * B := Nat.add_le_add hx hxs
        _ = (xs.length + 1) * B := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm B]

private theorem pebXorTrueClauses_list_len (G : PebDAG) (v : Fin G.numVerts) :
    (pebXorTrueClauses G v).length = 2 := rfl

private theorem pebXorFalseClauses_list_len (G : PebDAG) (v : Fin G.numVerts) :
    (pebXorFalseClauses G v).length = 2 := rfl

private theorem pebXorInternalClauses_list_len (G : PebDAG) (u w v : Fin G.numVerts) :
    (pebXorInternalClauses G u w v).length = 8 := rfl

/-- `pebXorCNF G` has at most `8 * G.numVerts + 2` clauses. -/
theorem pebXorCNF_length_le (G : PebDAG) :
    (pebXorCNF G).length ≤ 8 * G.numVerts + 2 := by
  have hbound : ∀ v : Fin G.numVerts, (pebXorVertexClauses G v).length ≤ 8 := by
    intro v
    unfold pebXorVertexClauses
    cases G.parents v with
    | none =>
        rw [pebXorTrueClauses_list_len]
        omega
    | some uw =>
        rw [pebXorInternalClauses_list_len]
  have hflat := length_flatMap_le_const (pebXorVertexClauses G) 8 hbound (List.finRange G.numVerts)
  have hflat' : ((List.finRange G.numVerts).flatMap (pebXorVertexClauses G)).length ≤ G.numVerts * 8 := by
    simpa [List.length_finRange] using hflat
  simp only [pebXorCNF, List.length_append, pebXorFalseClauses_list_len]
  omega

/-- Evaluating `pebXorTrueClauses G v` matches `xorVal α v = true`. -/
theorem pebXorTrueClauses_eval_iff {G : PebDAG} (α : Assignment (2 * G.numVerts))
    (v : Fin G.numVerts) :
    (∀ c ∈ pebXorTrueClauses G v, c.eval α = true) ↔ xorVal α v = true := by
  simp only [pebXorTrueClauses, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Clause.eval, Lit.eval, List.any_cons, List.any_nil,
    Bool.or_false, xorVal]
  cases α (xorVarX v) <;> cases α (xorVarY v) <;> decide

/-- Evaluating `pebXorFalseClauses G v` matches `xorVal α v = false`. -/
theorem pebXorFalseClauses_eval_iff {G : PebDAG} (α : Assignment (2 * G.numVerts))
    (v : Fin G.numVerts) :
    (∀ c ∈ pebXorFalseClauses G v, c.eval α = true) ↔ xorVal α v = false := by
  simp only [pebXorFalseClauses, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Clause.eval, Lit.eval, List.any_cons, List.any_nil,
    Bool.or_false, xorVal]
  cases α (xorVarX v) <;> cases α (xorVarY v) <;> decide

/-- Evaluating `pebXorInternalClauses G u w v` matches `(xorVal α u && xorVal α w) → xorVal α v`. -/
theorem pebXorInternalClauses_eval_iff {G : PebDAG} (α : Assignment (2 * G.numVerts))
    (u w v : Fin G.numVerts) :
    (∀ c ∈ pebXorInternalClauses G u w v, c.eval α = true) ↔
      ((xorVal α u && xorVal α w) = true → xorVal α v = true) := by
  constructor
  · intro hall huw
    have hu : xorVal α u = true := (Bool.and_eq_true _ _ |>.mp huw).1
    have hw : xorVal α w = true := (Bool.and_eq_true _ _ |>.mp huw).2
    by_contra hv
    have hvf : xorVal α v = false := by cases h : xorVal α v <;> simp_all
    let au : Bool := α (xorVarY u)
    let aw : Bool := α (xorVarY w)
    let av : Bool := !(α (xorVarX v))
    have hc : pebXorPropClause G u w v au aw av ∈ pebXorInternalClauses G u w v := by
      simp only [pebXorInternalClauses, List.mem_map]
      refine ⟨(au, aw, av), ?_, rfl⟩
      cases au <;> cases aw <;> cases av <;> simp
    have hev := hall _ hc
    simp only [pebXorPropClause, Clause.eval, Lit.eval, List.any_cons, List.any_nil,
      Bool.or_false] at hev
    simp only [xorVal, bne_iff_ne, ne_eq] at hu hw
    have hvf' : α (xorVarX v) = α (xorVarY v) := by
      simpa [xorVal] using hvf
    dsimp [au, aw, av] at hev
    cases hx : α (xorVarX u) <;> cases hy : α (xorVarY u) <;>
      cases hxw : α (xorVarX w) <;> cases hyw : α (xorVarY w) <;>
      cases hxv : α (xorVarX v) <;> cases hyv : α (xorVarY v) <;>
      simp_all
  · intro himp c hc
    simp only [pebXorInternalClauses, List.mem_map] at hc
    rcases hc with ⟨⟨au, aw, av⟩, _, rfl⟩
    simp only [pebXorPropClause, Clause.eval, Lit.eval, List.any_cons, List.any_nil,
      Bool.or_false]
    by_cases h1 : (α (xorVarX u) == au) = true
    · simp [h1]
    by_cases h2 : (α (xorVarY u) == !au) = true
    · simp [h2]
    by_cases h3 : (α (xorVarX w) == aw) = true
    · simp [h3]
    by_cases h4 : (α (xorVarY w) == !aw) = true
    · simp [h4]
    by_cases h5 : (α (xorVarX v) == av) = true
    · simp [h5]
    by_cases h6 : (α (xorVarY v) == av) = true
    · simp [h6]
    exfalso
    have hu : xorVal α u = true := by
      simp only [xorVal]
      cases hx : α (xorVarX u) <;> cases hy : α (xorVarY u) <;> cases au <;> simp_all
    have hw : xorVal α w = true := by
      simp only [xorVal]
      cases hx : α (xorVarX w) <;> cases hy : α (xorVarY w) <;> cases aw <;> simp_all
    have hv := himp (by simp [hu, hw])
    simp only [xorVal] at hv
    cases hx : α (xorVarX v) <;> cases hy : α (xorVarY v) <;> cases av <;> simp_all

/-- Any assignment satisfying `pebXorCNF G` forces `xorVal α v = true` at every vertex `v`,
hence `pebXorCNF G` is unsatisfiable. -/
theorem pebXorCNF_unsat (G : PebDAG) : CNF.Unsatisfiable (pebXorCNF G) := by
  intro α
  by_contra hne
  have hall : (pebXorCNF G).eval α = true := by
    cases h : (pebXorCNF G).eval α <;> simp_all
  rw [CNF.eval_eq_true_iff] at hall
  have hvert : ∀ k (hk : k < G.numVerts), xorVal α ⟨k, hk⟩ = true := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      let v : Fin G.numVerts := ⟨k, hk⟩
      have hvc : ∀ c ∈ pebXorVertexClauses G v, c.eval α = true := by
        intro c hc
        apply hall
        simp only [pebXorCNF, List.mem_append, List.mem_flatMap]
        exact Or.inl ⟨v, List.mem_finRange v, hc⟩
      unfold pebXorVertexClauses at hvc
      cases hpar : G.parents v with
      | none =>
          rw [hpar] at hvc
          exact (pebXorTrueClauses_eval_iff α v).mp hvc
      | some uw =>
          rw [hpar] at hvc
          rcases uw with ⟨u, w⟩
          have hac := G.acyclic v u w hpar
          have hu : xorVal α u = true := ih u.val hac.1 u.isLt
          have hw : xorVal α w = true := ih w.val hac.2 w.isLt
          exact ((pebXorInternalClauses_eval_iff α u w v).mp hvc) (by simp [hu, hw])
  have hsink_true : xorVal α G.sink = true := hvert G.sink.val G.sink.isLt
  have hsink_false : xorVal α G.sink = false := by
    apply (pebXorFalseClauses_eval_iff α G.sink).mp
    intro c hc
    apply hall
    simp only [pebXorCNF, List.mem_append]
    exact Or.inr hc
  rw [hsink_true] at hsink_false
  cases hsink_false

private theorem two_mul_pow2_pred {h : Nat} (hh : 1 ≤ h) : 2 ^ h = 2 * 2 ^ (h - 1) := by
  cases h with
  | zero => omega
  | succ h' => simp [Nat.pow_succ, Nat.mul_comm]

/-- Parent map for complete binary trees of height `h`. -/
def treeParents (h : Nat) (hh : 1 ≤ h) (v : Fin (2 ^ h - 1)) :
    Option (Fin (2 ^ h - 1) × Fin (2 ^ h - 1)) :=
  let N := 2 ^ h - 1
  let k := N - v.val
  if hk : k < 2 ^ (h - 1) then
    have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := two_mul_pow2_pred hh
    have hvlt : v.val < N := v.isLt
    some (⟨N - 2 * k, by omega⟩, ⟨N - (2 * k + 1), by omega⟩)
  else
    none

/-- Complete binary tree pebbling DAG `T_h` of height `h` (`2^h - 1` vertices).
Heap node `k ∈ {1, ..., 2^h - 1}` is stored at topological vertex index `(2^h - 1) - k`,
so leaves (`2^(h-1) ≤ k`) have smaller indices than internal nodes and the root (`k = 1`)
is `sink = 2^h - 2`. -/
def treePebDAG (h : Nat) (hh : 1 ≤ h) : PebDAG where
  numVerts := 2 ^ h - 1
  hasVert := by
    have hpow := two_mul_pow2_pred hh
    have hp := Nat.one_le_pow (h - 1) 2 (by omega)
    omega
  sink := ⟨2 ^ h - 2, by
    have hpow := two_mul_pow2_pred hh
    have hp := Nat.one_le_pow (h - 1) 2 (by omega)
    omega⟩
  parents := treeParents h hh
  acyclic := by
    intro v u w hp
    unfold treeParents at hp
    dsimp only at hp
    split at hp
    · next hk =>
      injection hp with hpair
      have hpow := two_mul_pow2_pred hh
      have hvlt := v.isLt
      have hu : u.val = (2 ^ h - 1) - 2 * ((2 ^ h - 1) - v.val) :=
        congrArg (fun p => p.1.val) hpair |>.symm
      have hw : w.val = (2 ^ h - 1) - (2 * ((2 ^ h - 1) - v.val) + 1) :=
        congrArg (fun p => p.2.val) hpair |>.symm
      omega
    · contradiction
  distinct_parents := by
    intro v u w hp
    unfold treeParents at hp
    dsimp only at hp
    split at hp
    · next hk =>
      injection hp with hpair
      have hpow := two_mul_pow2_pred hh
      have hvlt := v.isLt
      have hu : u.val = (2 ^ h - 1) - 2 * ((2 ^ h - 1) - v.val) :=
        congrArg (fun p => p.1.val) hpair |>.symm
      have hw : w.val = (2 ^ h - 1) - (2 * ((2 ^ h - 1) - v.val) + 1) :=
        congrArg (fun p => p.2.val) hpair |>.symm
      intro hEq
      have hEqVal : u.val = w.val := congrArg Fin.val hEq
      omega
    · contradiction

/-- Coordinate decoder mapping `p < tri h` back to `(r, c)` with `r < h`, `c ≤ r`,
and `tri r + c = p`. -/
def pyrCoords : (h p : Nat) → p < tri h → { rc : Nat × Nat // rc.1 < h ∧ rc.2 ≤ rc.1 ∧ tri rc.1 + rc.2 = p }
  | 0, p, hp => by simp [tri] at hp
  | h + 1, p, hp =>
    if hlt : p < tri h then
      let sub := pyrCoords h p hlt
      ⟨sub.val, by exact ⟨Nat.lt_succ_of_lt sub.2.1, sub.2.2.1, sub.2.2.2⟩⟩
    else
      have htri : tri (h + 1) = tri h + (h + 1) := by rw [tri_succ]
      ⟨(h, p - tri h), by simp; omega⟩

/-- Parent map for pyramid DAGs of height `h`. -/
def pyrParents (h : Nat) (hh : 1 ≤ h) (v : Fin (tri h)) :
    Option (Fin (tri h) × Fin (tri h)) :=
  let N := tri h
  have hpos : 1 ≤ N := tri_pos hh
  have hvlt : v.val < N := v.isLt
  let p := N - 1 - v.val
  have hp : p < N := by omega
  let dec := pyrCoords h p hp
  let r := dec.val.1
  let c := dec.val.2
  if hr : r + 1 < h then
    have hc : c ≤ r := dec.2.2.1
    have htri2 : tri (r + 2) = tri (r + 1) + (r + 2) := tri_succ (r + 1)
    have hmono : tri (r + 2) ≤ N := tri_mono (by omega)
    let q1 := tri (r + 1) + c
    let q2 := tri (r + 1) + (c + 1)
    some (⟨N - 1 - q1, by omega⟩, ⟨N - 1 - q2, by omega⟩)
  else
    none

/-- Pyramid pebbling DAG `Π_h` of height `h` (`tri h` vertices), topologically indexed
by `tri h - 1 - (tri r + c)` so base sources have smaller indices and apex `(0, 0)` is `sink`. -/
def pyrPebDAG (h : Nat) (hh : 1 ≤ h) : PebDAG where
  numVerts := tri h
  hasVert := tri_pos hh
  sink := ⟨tri h - 1, by have := tri_pos hh; omega⟩
  parents := pyrParents h hh
  acyclic := by
    intro v u w hp
    unfold pyrParents at hp
    dsimp only at hp
    split at hp
    · next hr =>
      injection hp with hpair
      have hpos : 1 ≤ tri h := tri_pos hh
      have hvlt := v.isLt
      set dec := pyrCoords h (tri h - 1 - v.val) (by omega)
      have hc := dec.2.2.1
      have hpeq := dec.2.2.2
      have htri1 := tri_succ dec.val.1
      have htri2 : tri (dec.val.1 + 2) = tri (dec.val.1 + 1) + (dec.val.1 + 2) :=
        tri_succ (dec.val.1 + 1)
      have hmono : tri (dec.val.1 + 2) ≤ tri h := tri_mono (by omega)
      have hu : u.val = tri h - 1 - (tri (dec.val.1 + 1) + dec.val.2) :=
        congrArg (fun x => x.1.val) hpair |>.symm
      have hw : w.val = tri h - 1 - (tri (dec.val.1 + 1) + (dec.val.2 + 1)) :=
        congrArg (fun x => x.2.val) hpair |>.symm
      change u.val < v.val ∧ w.val < v.val
      omega
    · contradiction
  distinct_parents := by
    intro v u w hp
    unfold pyrParents at hp
    dsimp only at hp
    split at hp
    · next hr =>
      injection hp with hpair
      have hpos : 1 ≤ tri h := tri_pos hh
      have hvlt := v.isLt
      set dec := pyrCoords h (tri h - 1 - v.val) (by omega)
      have hc := dec.2.2.1
      have htri2 : tri (dec.val.1 + 2) = tri (dec.val.1 + 1) + (dec.val.1 + 2) :=
        tri_succ (dec.val.1 + 1)
      have hmono : tri (dec.val.1 + 2) ≤ tri h := tri_mono (by omega)
      have hu : u.val = tri h - 1 - (tri (dec.val.1 + 1) + dec.val.2) :=
        congrArg (fun x => x.1.val) hpair |>.symm
      have hw : w.val = tri h - 1 - (tri (dec.val.1 + 1) + (dec.val.2 + 1)) :=
        congrArg (fun x => x.2.val) hpair |>.symm
      intro hEq
      have hEqVal : u.val = w.val := congrArg Fin.val hEq
      omega
    · contradiction


/-! ## Section 3: Black–White Pebbling and Binary-Tree Lower Bound -/

/-- A black–white pebble configuration on a single-sink DAG `G`, storing the current sets
of black pebbles (`black`) and white pebbles (`white`). -/
@[ext]
structure BWPebConfig (G : PebDAG) where
  -- Currently placed black pebbles.
  black : Finset (Fin G.numVerts)
  -- Currently placed white pebbles.
  white : Finset (Fin G.numVerts)

/-- The set of all pebbled vertices (`black ∪ white`) in a configuration. -/
def BWPebConfig.pebbles {G : PebDAG} (cfg : BWPebConfig G) : Finset (Fin G.numVerts) :=
  cfg.black ∪ cfg.white

/-- Total number of pebbled vertices `|black ∪ white|` in a configuration. -/
def BWPebConfig.card {G : PebDAG} (cfg : BWPebConfig G) : Nat :=
  cfg.pebbles.card

/-- Parents-pebbled precondition on vertex `v`: if `v` is internal with parents `(u, w)`,
both `u` and `w` belong to `cfg.pebbles` (sources hold no parent preconditions). -/
def BWPebConfig.ParentsPebbled {G : PebDAG} (cfg : BWPebConfig G)
    (v : Fin G.numVerts) : Prop :=
  ∀ u w, G.parents v = some (u, w) → u ∈ cfg.pebbles ∧ w ∈ cfg.pebbles

/-- One valid black–white pebbling transition from `c` to `c'` on `G`:
place black (requires `ParentsPebbled`), remove black (unconditional), place white
(unconditional), or remove white (requires `ParentsPebbled`). -/
inductive BWPebStep (G : PebDAG) (c : BWPebConfig G) : BWPebConfig G → Prop where
  | placeBlack (v : Fin G.numVerts) (hp : c.ParentsPebbled v) :
      BWPebStep G c { black := insert v c.black, white := c.white }
  | removeBlack (v : Fin G.numVerts) :
      BWPebStep G c { black := c.black.erase v, white := c.white }
  | placeWhite (v : Fin G.numVerts) :
      BWPebStep G c { black := c.black, white := insert v c.white }
  | removeWhite (v : Fin G.numVerts) (hp : c.ParentsPebbled v) :
      BWPebStep G c { black := c.black, white := c.white.erase v }

/-- A complete black–white pebbling refutation trace on `G`: starts at `(∅, ∅)`,
ends at `(∅, ∅)`, visits `G.sink` at some step, and takes only valid `BWPebStep` moves. -/
structure BWPebTrace (G : PebDAG) where
  -- Sequence of pebble configurations along the pebbling.
  cfgs : List (BWPebConfig G)
  -- Non-empty trace starting from the empty configuration `(∅, ∅)`.
  hnonempty : 0 < cfgs.length
  -- Initial configuration is empty.
  hstart : cfgs[0]'hnonempty = ⟨∅, ∅⟩
  -- Final configuration is empty.
  hend : cfgs[cfgs.length - 1]'(Nat.sub_lt hnonempty Nat.zero_lt_one) = ⟨∅, ∅⟩
  -- Every step `i → i + 1` is a valid black–white pebble move.
  hsteps : ∀ (i : Nat) (hi : i + 1 < cfgs.length),
      BWPebStep G (cfgs[i]'(Nat.lt_of_succ_lt hi)) (cfgs[i + 1]'hi)
  -- The sink `G.sink` is pebbled at some configuration along the trace.
  hsink : ∃ (i : Nat) (hi : i < cfgs.length), G.sink ∈ (cfgs[i]'hi).pebbles

/-- Peak pebble count along a black–white pebbling trace. -/
def BWPebTrace.peak {G : PebDAG} (tr : BWPebTrace G) : Nat :=
  tr.cfgs.foldl (fun acc c => max acc c.card) 0

/-- Minimum black–white pebbling space `BW-Peb(G)` over all valid `BWPebTrace G`. -/
noncomputable def bwPebCost (G : PebDAG) : Nat :=
  sInf { s : Nat | ∃ tr : BWPebTrace G, tr.peak ≤ s }

/-- Valid black–white pebble step sequence over a list of configurations. -/
def BWPebValidSeq (G : PebDAG) (cfgs : List (BWPebConfig G)) : Prop :=
  ∀ (i : Nat) (hi : i + 1 < cfgs.length),
    BWPebStep G (cfgs[i]'(Nat.lt_of_succ_lt hi)) (cfgs[i + 1]'hi)

private theorem BWPebTrace.validSeq {G : PebDAG} (tr : BWPebTrace G) :
    BWPebValidSeq G tr.cfgs :=
  tr.hsteps

private theorem foldl_max_card_le {G : PebDAG} (cfgs : List (BWPebConfig G)) :
    ∀ acc i (hi : i < cfgs.length),
      (cfgs[i]'hi).card ≤ cfgs.foldl (fun a c => max a c.card) acc := by
  induction cfgs with
  | nil => intro acc i hi; simp at hi
  | cons x xs ih =>
    intro acc i hi
    rcases i with _ | i
    · have hle : max acc x.card ≤ xs.foldl (fun a c => max a c.card) (max acc x.card) := by
        clear ih hi
        induction xs generalizing acc with
        | nil => exact le_rfl
        | cons y ys ih2 =>
          simp only [List.foldl_cons]
          exact le_trans (le_max_left _ _) (ih2 (max acc x.card) |> fun _ => by
            have : ∀ z (zs : List (BWPebConfig G)), z ≤ zs.foldl (fun a c => max a c.card) z := by
              intro z zs
              induction zs generalizing z with
              | nil => exact le_rfl
              | cons u us ihu =>
                exact le_trans (le_max_left z u.card) (ihu (max z u.card))
            exact this (max (max acc x.card) y.card) ys)
      simpa using le_trans (le_max_right acc x.card) hle
    · simpa using ih (max acc x.card) i (Nat.succ_lt_succ_iff.mp hi)

private theorem BWPebTrace.card_le_peak {G : PebDAG} (tr : BWPebTrace G) (i : Nat)
    (hi : i < tr.cfgs.length) : (tr.cfgs[i]'hi).card ≤ tr.peak :=
  foldl_max_card_le tr.cfgs 0 i hi

/-- If `v ∈ cfgs[t].black` and `v ∉ cfgs[a].black` (`a ≤ t`), there is a step `q`
(`a ≤ q < t`) placing `v` black with `parents(v) ⊆ cfgs[q].pebbles` and `v ∈ cfgs[j].pebbles`
for all `q + 1 ≤ j ≤ t`. -/
private theorem bw_black_entry {G : PebDAG} {cfgs : List (BWPebConfig G)}
    (hval : BWPebValidSeq G cfgs) {v : Fin G.numVerts} {a t : Nat}
    (hat : a ≤ t) (ht : t < cfgs.length)
    (ha_out : v ∉ (cfgs[a]'(Nat.lt_of_le_of_lt hat ht)).black)
    (ht_in : v ∈ (cfgs[t]'ht).black) :
    ∃ q, a ≤ q ∧ q < t ∧
      (∀ hq : q < cfgs.length, (cfgs[q]'hq).ParentsPebbled v) ∧
      (∀ hq1 : q + 1 < cfgs.length,
        (cfgs[q]'(Nat.lt_of_succ_lt hq1)).pebbles ⊆ (cfgs[q + 1]'hq1).pebbles) ∧
      (∀ j hj, q < j → j ≤ t → v ∈ (cfgs[j]'hj).pebbles) := by
  induction t generalizing a with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    exact absurd ht_in ha_out
  | succ t ih =>
    have hat_eq : a = t + 1 ∨ a ≤ t := by omega
    rcases hat_eq with rfl | hat'
    · exact absurd ht_in ha_out
    · have ht_lt : t < cfgs.length := by omega
      by_cases htm : v ∈ (cfgs[t]'ht_lt).black
      · obtain ⟨q, hqa, hqt, hqp, hqsub, hqj⟩ := ih hat' ht_lt ha_out htm
        refine ⟨q, hqa, Nat.lt_succ_of_lt hqt, hqp, hqsub, ?_⟩
        intro j hj hqj_lt hjt
        have hjt' : j = t + 1 ∨ j ≤ t := by omega
        rcases hjt' with rfl | hjt'
        · exact Finset.mem_union_left _ ht_in
        · exact hqj j hj hqj_lt hjt'
      · refine ⟨t, hat', Nat.lt_succ_self t, ?_, ?_, ?_⟩
        · intro hq
          have hstep := hval t ht
          generalize hnxt : (cfgs[t + 1]'ht) = c' at hstep
          have ht_in' : v ∈ c'.black := hnxt ▸ ht_in
          cases hstep with
          | placeBlack w hp =>
            by_cases hvw : v = w
            · subst hvw; exact hp
            · exfalso; apply htm
              simpa [Finset.mem_insert, hvw] using ht_in'
          | removeBlack w =>
            exfalso; apply htm
            exact Finset.mem_of_mem_erase (by simpa using ht_in')
          | placeWhite _ => exact absurd ht_in' htm
          | removeWhite _ _ => exact absurd ht_in' htm
        · intro hq1 z hz
          have hstep := hval t hq1
          generalize hnxt : (cfgs[t + 1]'hq1) = c' at hstep
          have ht_in' : v ∈ c'.black := hnxt ▸ (by simpa using ht_in)
          rw [← hnxt]
          rw [hnxt]
          cases hstep with
          | placeBlack w _ =>
            rcases Finset.mem_union.mp hz with hzB | hzW
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hzB)
            · exact Finset.mem_union_right _ hzW
          | removeBlack _ =>
            exfalso; apply htm
            exact Finset.mem_of_mem_erase (by simpa using ht_in')
          | placeWhite _ => exact absurd ht_in' htm
          | removeWhite _ _ => exact absurd ht_in' htm
        · intro j hj htj hjt
          have hjeq : j = t + 1 := by omega
          subst hjeq
          exact Finset.mem_union_left _ ht_in

/-- Symmetric white-pebble exit lemma: if `v ∈ cfgs[t].white` and `v ∉ cfgs[b].white`
(`t ≤ b`), there is a step `q` (`t ≤ q < b`) removing `v` white with `parents(v) ⊆ cfgs[q].pebbles`
and `v ∈ cfgs[j].pebbles` for all `t ≤ j ≤ q`. -/
private theorem bw_white_exit {G : PebDAG} {cfgs : List (BWPebConfig G)}
    (hval : BWPebValidSeq G cfgs) {v : Fin G.numVerts} {t b : Nat}
    (htb : t ≤ b) (hb : b < cfgs.length)
    (ht_in : v ∈ (cfgs[t]'(Nat.lt_of_le_of_lt htb hb)).white)
    (hb_out : v ∉ (cfgs[b]'hb).white) :
    ∃ q, t ≤ q ∧ q < b ∧
      (∀ hq : q < cfgs.length, (cfgs[q]'hq).ParentsPebbled v) ∧
      (∀ j hj, t ≤ j → j ≤ q → v ∈ (cfgs[j]'hj).pebbles) := by
  have haux : ∀ d t, t + d = b → t ≤ b →
      ∀ (ht' : t < cfgs.length), v ∈ (cfgs[t]'ht').white →
      ∃ q, t ≤ q ∧ q < b ∧
        (∀ hq : q < cfgs.length, (cfgs[q]'hq).ParentsPebbled v) ∧
        (∀ j hj, t ≤ j → j ≤ q → v ∈ (cfgs[j]'hj).pebbles) := by
    intro d
    induction d with
    | zero =>
      intro t htb_eq _ ht' htin
      have htb' : t = b := by omega
      subst htb'
      exact absurd htin hb_out
    | succ d ih =>
      intro t htb_eq htb' ht' htin
      have ht1_lt : t + 1 < cfgs.length := by omega
      by_cases ht1 : v ∈ (cfgs[t + 1]'ht1_lt).white
      · obtain ⟨q, ht1q, hqb, hqp, hqj⟩ := ih (t + 1) (by omega) (by omega) ht1_lt ht1
        refine ⟨q, by omega, hqb, hqp, ?_⟩
        intro j hj htj hjq
        have htj' : j = t ∨ t + 1 ≤ j := by omega
        rcases htj' with rfl | htj'
        · exact Finset.mem_union_right _ htin
        · exact hqj j hj htj' hjq
      · refine ⟨t, le_rfl, by omega, ?_, ?_⟩
        · intro hq
          have hstep := hval t ht1_lt
          generalize hnxt : (cfgs[t + 1]'ht1_lt) = c' at hstep
          have ht1' : v ∉ c'.white := hnxt ▸ ht1
          cases hstep with
          | placeBlack _ _ => exact absurd htin ht1'
          | removeBlack _ => exact absurd htin ht1'
          | placeWhite w =>
            exfalso; apply ht1'
            exact Finset.mem_insert_of_mem (by simpa using htin)
          | removeWhite w hp =>
            by_cases hvw : v = w
            · subst hvw; exact hp
            · exfalso; apply ht1'
              simpa [Finset.mem_erase, hvw] using htin
        · intro j hj htj hjq
          have hjeq : j = t := by omega
          subst hjeq
          exact Finset.mem_union_right _ htin
  exact haux (b - t) t (Nat.add_sub_of_le htb) htb (Nat.lt_of_le_of_lt htb hb) ht_in

/-- Vertex of `treePebDAG h` corresponding to 1-based heap node `k`. -/
def heapVert (h k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ h - 1) : Fin (2 ^ h - 1) :=
  ⟨2 ^ h - 1 - k, by omega⟩

/-- Recovers heap index `k` from `(heapVert h k ...).val`. -/
theorem heapVert_val_sub (h k : Nat) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ h - 1) :
    2 ^ h - 1 - (heapVert h k hk1 hk2).val = k := by
  simp only [heapVert]; omega

/-- Parents of heap node `k` in `treePebDAG h` are `2*k` and `2*k+1`. -/
theorem treeParents_heap (h : Nat) (hh : 1 ≤ h) (k : Nat) (hk1 : 1 ≤ k)
    (h2k : 2 * k + 1 ≤ 2 ^ h - 1) :
    treeParents h hh (heapVert h k hk1 (by omega)) =
      some (heapVert h (2 * k) (by omega) (by omega),
            heapVert h (2 * k + 1) (by omega) h2k) := by
  have hpow : 2 ^ h = 2 * 2 ^ (h - 1) := by
    cases h with
    | zero => omega
    | succ h' => simp [Nat.pow_succ]; omega
  unfold treeParents heapVert
  have h1 : 2 ^ h - 1 - (2 ^ h - 1 - k) = k := by omega
  simp only [h1]
  split_ifs with hlt
  · ext; simp
  · have hlt2 : k < 2 ^ (h - 1) := by omega
    exact absurd hlt2 hlt

/-- Computable membership in the heap subtree rooted at `k`. -/
def inHeapSubBool (k : Nat) : Nat → Bool
  | 0 => false
  | m + 1 =>
    if m + 1 == k then true
    else if m + 1 < k then false
    else inHeapSubBool k ((m + 1) / 2)

/-- Membership in heap subtree `k` implies `k ≤ m` and `1 ≤ m`. -/
theorem inHeapSubBool_le {k m : Nat} (hm : inHeapSubBool k m = true) :
    k ≤ m ∧ 1 ≤ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [inHeapSubBool] at hm
    | succ m' =>
      unfold inHeapSubBool at hm
      by_cases heq : m' + 1 == k
      · have : m' + 1 = k := beq_iff_eq.mp heq
        omega
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hm
        by_cases hlt : m' + 1 < k
        · simp [hlt] at hm
        · simp only [hlt, ↓reduceIte] at hm
          have hdiv := ih ((m' + 1) / 2) (by omega) hm
          omega

/-- Every positive heap index belongs to its own subtree. -/
theorem inHeapSubBool_self {k : Nat} (hk : 1 ≤ k) : inHeapSubBool k k = true := by
  cases k with
  | zero => omega
  | succ k' => simp [inHeapSubBool]

/-- Child heap subtrees `2*k` and `2*k+1` are contained in subtree `k`. -/
theorem inHeapSubBool_parent {k m : Nat} (hm : inHeapSubBool (2 * k) m = true ∨
    inHeapSubBool (2 * k + 1) m = true) (hk : 1 ≤ k) : inHeapSubBool k m = true := by
  have hbit : ∀ (b : Nat), b ≤ 1 → ∀ m, inHeapSubBool (2 * k + b) m = true →
      inHeapSubBool k m = true := by
    intro b hb m hm
    induction m using Nat.strong_induction_on with
    | h m ih =>
      obtain ⟨_, _⟩ := inHeapSubBool_le hm
      cases m with
      | zero => omega
      | succ m' =>
        unfold inHeapSubBool at hm ⊢
        by_cases heqK : m' + 1 == k
        · simp [heqK]
        · have hnltK : ¬ (m' + 1 < k) := by omega
          simp only [heqK, Bool.false_eq_true, ↓reduceIte, hnltK]
          by_cases heq2 : m' + 1 == 2 * k + b
          · have hmeq := beq_iff_eq.mp heq2
            have hdiv : (m' + 1) / 2 = k := by omega
            rw [hdiv]; exact inHeapSubBool_self hk
          · have hnlt2 : ¬ (m' + 1 < 2 * k + b) := by omega
            simp only [heq2, Bool.false_eq_true, ↓reduceIte, hnlt2] at hm
            exact ih ((m' + 1) / 2) (by omega) hm
  rcases hm with hmL | hmR
  · exact hbit 0 (by omega) m (by simpa using hmL)
  · exact hbit 1 (by omega) m hmR

/-- Sibling heap subtrees `2*k` and `2*k+1` are disjoint. -/
theorem inHeapSubBool_disj_children {k m : Nat} (hk : 1 ≤ k) :
    ¬ (inHeapSubBool (2 * k) m = true ∧ inHeapSubBool (2 * k + 1) m = true) := by
  intro ⟨hL, hR⟩
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · simp [inHeapSubBool] at hL
    · obtain ⟨hleL, _⟩ := inHeapSubBool_le hL
      obtain ⟨hleR, _⟩ := inHeapSubBool_le hR
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm1)
      unfold inHeapSubBool at hL hR
      by_cases heqL : m' + 1 == 2 * k
      · have : m' + 1 = 2 * k := beq_iff_eq.mp heqL
        omega
      · by_cases heqR : m' + 1 == 2 * k + 1
        · have hm_eq : m' + 1 = 2 * k + 1 := beq_iff_eq.mp heqR
          have hnltL : ¬ (m' + 1 < 2 * k) := by omega
          simp only [heqL, Bool.false_eq_true, ↓reduceIte, hnltL] at hL
          have hdiv := (inHeapSubBool_le hL).1
          rw [hm_eq] at hdiv
          have hdiv_lt : (2 * k + 1) / 2 < 2 * k := by omega
          exact absurd hdiv (Nat.not_le_of_lt hdiv_lt)
        · have hnltL : ¬ (m' + 1 < 2 * k) := by omega
          have hnltR : ¬ (m' + 1 < 2 * k + 1) := by omega
          simp only [heqL, Bool.false_eq_true, ↓reduceIte, hnltL] at hL
          simp only [heqR, Bool.false_eq_true, ↓reduceIte, hnltR] at hR
          exact ih ((m' + 1) / 2) (by omega) hL hR

/-- Finset of vertices in `treePebDAG h` belonging to the subtree rooted at heap node `k`. -/
def treeSub (h k : Nat) : Finset (Fin (2 ^ h - 1)) :=
  Finset.univ.filter (fun v => inHeapSubBool k (2 ^ h - 1 - v.val) = true)

/-- Characterization of membership in `treeSub h k` via `inHeapSubBool`. -/
theorem mem_treeSub_iff {h k : Nat} {v : Fin (2 ^ h - 1)} :
    v ∈ treeSub h k ↔ inHeapSubBool k (2 ^ h - 1 - v.val) = true := by
  simp [treeSub]

/-- The root `heapVert h k` lies in `treeSub h k`. -/
theorem heapVert_mem_treeSub {h k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ h - 1) :
    heapVert h k hk1 hk2 ∈ treeSub h k := by
  rw [mem_treeSub_iff, heapVert_val_sub]
  exact inHeapSubBool_self hk1

/-- Left and right child subtrees of heap node `k` are disjoint. -/
theorem treeSub_disj_children (h k : Nat) (hk : 1 ≤ k) :
    Disjoint (treeSub h (2 * k)) (treeSub h (2 * k + 1)) := by
  rw [Finset.disjoint_left]
  intro v hvL hvR
  rw [mem_treeSub_iff] at hvL hvR
  exact inHeapSubBool_disj_children hk ⟨hvL, hvR⟩

/-- Left child subtree `treeSub h (2*k)` is a subset of `treeSub h k`. -/
theorem treeSub_childL_sub (h k : Nat) (hk : 1 ≤ k) :
    treeSub h (2 * k) ⊆ treeSub h k := by
  intro v hv
  rw [mem_treeSub_iff] at hv ⊢
  exact inHeapSubBool_parent (Or.inl hv) hk

/-- Right child subtree `treeSub h (2*k+1)` is a subset of `treeSub h k`. -/
theorem treeSub_childR_sub (h k : Nat) (hk : 1 ≤ k) :
    treeSub h (2 * k + 1) ⊆ treeSub h k := by
  intro v hv
  rw [mem_treeSub_iff] at hv ⊢
  exact inHeapSubBool_parent (Or.inr hv) hk

/-- Heap node `k` belongs to neither of its proper child subtrees. -/
theorem heapVert_not_mem_children {h k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ h - 1) :
    heapVert h k hk1 hk2 ∉ treeSub h (2 * k) ∧
      heapVert h k hk1 hk2 ∉ treeSub h (2 * k + 1) := by
  rw [mem_treeSub_iff, mem_treeSub_iff, heapVert_val_sub]
  constructor
  · intro h0; have := (inHeapSubBool_le h0).1; omega
  · intro h0; have := (inHeapSubBool_le h0).1; omega

/-- Last index `e < q` (`a ≤ e`) where `S` is completely pebble-free in `cfgs[e]`. -/
private theorem bw_last_empty_before {G : PebDAG} {cfgs : List (BWPebConfig G)}
    (S : Finset (Fin G.numVerts)) {a q : Nat} (haq : a ≤ q) (hq : q < cfgs.length)
    (ha_emp : Disjoint S (cfgs[a]'(Nat.lt_of_le_of_lt haq hq)).pebbles)
    (hq_nonemp : ¬ Disjoint S (cfgs[q]'hq).pebbles) :
    ∃ e, a ≤ e ∧ e < q ∧
      (∀ he : e < cfgs.length, Disjoint S (cfgs[e]'he).pebbles) ∧
      (∀ j hj, e < j → j ≤ q → ¬ Disjoint S (cfgs[j]'hj).pebbles) := by
  induction q with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    exact absurd ha_emp hq_nonemp
  | succ q ih =>
    have haq' : a = q + 1 ∨ a ≤ q := by omega
    rcases haq' with rfl | haq'
    · exact absurd ha_emp hq_nonemp
    · have hq_lt : q < cfgs.length := by omega
      by_cases hq_emp : Disjoint S (cfgs[q]'hq_lt).pebbles
      · refine ⟨q, haq', Nat.lt_succ_self q, fun _ => hq_emp, ?_⟩
        intro j hj hqj hjq
        have hjeq : j = q + 1 := by omega
        subst hjeq
        exact hq_nonemp
      · obtain ⟨e, hae, heq, he_emp, he_non⟩ := ih haq' hq_lt ha_emp hq_emp
        refine ⟨e, hae, Nat.lt_succ_of_lt heq, he_emp, ?_⟩
        intro j hj hej hjq
        have hj' : j = q + 1 ∨ j ≤ q := by omega
        rcases hj' with rfl | hj'
        · exact hq_nonemp
        · exact he_non j hj hej hj'

/-- First index `f > q` (`f ≤ b`) where `S` is completely pebble-free in `cfgs[f]`. -/
private theorem bw_first_empty_after {G : PebDAG} {cfgs : List (BWPebConfig G)}
    (S : Finset (Fin G.numVerts)) {q b : Nat} (hqb : q ≤ b) (hb : b < cfgs.length)
    (hq_nonemp : ¬ Disjoint S (cfgs[q]'(Nat.lt_of_le_of_lt hqb hb)).pebbles)
    (hb_emp : Disjoint S (cfgs[b]'hb).pebbles) :
    ∃ f, q < f ∧ f ≤ b ∧
      (∀ hf : f < cfgs.length, Disjoint S (cfgs[f]'hf).pebbles) ∧
      (∀ j hj, q ≤ j → j < f → ¬ Disjoint S (cfgs[j]'hj).pebbles) := by
  have haux : ∀ d q, q + d = b → q ≤ b →
      ∀ (hq' : q < cfgs.length), ¬ Disjoint S (cfgs[q]'hq').pebbles →
      ∃ f, q < f ∧ f ≤ b ∧
        (∀ hf : f < cfgs.length, Disjoint S (cfgs[f]'hf).pebbles) ∧
        (∀ j hj, q ≤ j → j < f → ¬ Disjoint S (cfgs[j]'hj).pebbles) := by
    intro d
    induction d with
    | zero =>
      intro q hqb_eq _ hq' hq_non
      have hqb' : q = b := by omega
      subst hqb'
      exact absurd hb_emp hq_non
    | succ d ih =>
      intro q hqb_eq hqb' hq' hq_non
      have hq1_lt : q + 1 < cfgs.length := by omega
      by_cases hq1_emp : Disjoint S (cfgs[q + 1]'hq1_lt).pebbles
      · refine ⟨q + 1, Nat.lt_succ_self q, by omega, fun _ => hq1_emp, ?_⟩
        intro j hj hqj hjq1
        have hjeq : j = q := by omega
        subst hjeq
        exact hq_non
      · obtain ⟨f, hq1f, hfb, hf_emp, hf_non⟩ :=
          ih (q + 1) (by omega) (by omega) hq1_lt hq1_emp
        refine ⟨f, by omega, hfb, hf_emp, ?_⟩
        intro j hj hqj hjf
        have hj' : j = q ∨ q + 1 ≤ j := by omega
        rcases hj' with rfl | hj'
        · exact hq_non
        · exact hf_non j hj hj' hjf
  exact haux (b - q) q (Nat.add_sub_of_le hqb) hqb (Nat.lt_of_le_of_lt hqb hb) hq_nonemp

/-- Every visited vertex `v` starting and ending absent in `[a, b]` either enters black at some
`q < t` (remaining pebbled through `[q + 1, t]`, with `ParentsPebbled v` at `q` and
`{v} ∪ parents(v) ⊆ pebbles` at `q + 1`) or exits white at some `q ≥ t` (remaining pebbled
through `[t, q]`, with `{v} ∪ parents(v) ⊆ pebbles` at `q`). -/
private theorem bw_visit_parents_witness {G : PebDAG} {cfgs : List (BWPebConfig G)}
    (hval : BWPebValidSeq G cfgs) {v : Fin G.numVerts} {a t b : Nat}
    (hat : a ≤ t) (htb : t ≤ b) (hb : b < cfgs.length)
    (ha_out : v ∉ (cfgs[a]'(Nat.lt_of_le_of_lt (le_trans hat htb) hb)).pebbles)
    (ht_in : v ∈ (cfgs[t]'(Nat.lt_of_le_of_lt htb hb)).pebbles)
    (hb_out : v ∉ (cfgs[b]'hb).pebbles) :
    (∃ q, a ≤ q ∧ q < t ∧
      (∀ hq : q < cfgs.length, (cfgs[q]'hq).ParentsPebbled v) ∧
      (∀ u w, G.parents v = some (u, w) →
        ∀ hq1 : q + 1 < cfgs.length,
          v ∈ (cfgs[q + 1]'hq1).pebbles ∧
          u ∈ (cfgs[q + 1]'hq1).pebbles ∧ w ∈ (cfgs[q + 1]'hq1).pebbles) ∧
      (∀ j hj, q < j → j ≤ t → v ∈ (cfgs[j]'hj).pebbles)) ∨
    (∃ q, t ≤ q ∧ q < b ∧
      (∀ hq : q < cfgs.length, (cfgs[q]'hq).ParentsPebbled v) ∧
      (∀ u w, G.parents v = some (u, w) →
        ∀ hq : q < cfgs.length,
          v ∈ (cfgs[q]'hq).pebbles ∧
          u ∈ (cfgs[q]'hq).pebbles ∧ w ∈ (cfgs[q]'hq).pebbles) ∧
      (∀ j hj, t ≤ j → j ≤ q → v ∈ (cfgs[j]'hj).pebbles)) := by
  have ht_lt : t < cfgs.length := Nat.lt_of_le_of_lt htb hb
  rcases Finset.mem_union.mp ht_in with htB | htW
  · left
    have haB : v ∉ (cfgs[a]'(by omega)).black := fun h => ha_out (Finset.mem_union_left _ h)
    obtain ⟨q, haq, hqt, hqp, hqsub, hqj⟩ := bw_black_entry hval hat ht_lt haB htB
    refine ⟨q, haq, hqt, hqp, ?_, hqj⟩
    intro u w hpar hq1
    have hv1 : v ∈ (cfgs[q + 1]'hq1).pebbles := hqj (q + 1) hq1 (Nat.lt_succ_self q) (by omega)
    obtain ⟨hu, hw⟩ := hqp (by omega) u w hpar
    exact ⟨hv1, hqsub hq1 hu, hqsub hq1 hw⟩
  · right
    have hbW : v ∉ (cfgs[b]'hb).white := fun h => hb_out (Finset.mem_union_right _ h)
    obtain ⟨q, htq, hqb, hqp, hqj⟩ := bw_white_exit hval htb hb htW hbW
    refine ⟨q, htq, hqb, hqp, ?_, hqj⟩
    intro u w hpar hq
    have hvq : v ∈ (cfgs[q]'hq).pebbles := hqj q hq htq le_rfl
    obtain ⟨hu, hw⟩ := hqp hq u w hpar
    exact ⟨hvq, hu, hw⟩

/-- Height-`2` and height-`3` subtree lower bound (`3` simultaneous pebbles). -/
private theorem bwPeb_treeSub_lb_23 {h : Nat} (hh : 1 ≤ h)
    (cfgs : List (BWPebConfig (treePebDAG h hh))) (hval : BWPebValidSeq (treePebDAG h hh) cfgs)
    {k : Nat} (hk1 : 1 ≤ k) (h2k : 2 * k + 1 ≤ 2 ^ h - 1)
    {a b : Nat} (hab : a ≤ b) (hb : b < cfgs.length)
    (ha_emp : Disjoint (treeSub h k) (cfgs[a]'(Nat.lt_of_le_of_lt hab hb)).pebbles)
    (hb_emp : Disjoint (treeSub h k) (cfgs[b]'hb).pebbles)
    (hvis : ∃ t, a ≤ t ∧ t ≤ b ∧ ∃ ht : t < cfgs.length,
      heapVert h k hk1 (by omega) ∈ (cfgs[t]'ht).pebbles) :
    ∃ p, a ≤ p ∧ p ≤ b ∧ ∃ hp : p < cfgs.length,
      3 ≤ (treeSub h k ∩ (cfgs[p]'hp).pebbles).card := by
  obtain ⟨t, hat, htb, ht, hv_in⟩ := hvis
  have hk_le : k ≤ 2 ^ h - 1 := by omega
  have h2k0_le : 2 * k ≤ 2 ^ h - 1 := by omega
  let r := heapVert h k hk1 hk_le
  let cL := heapVert h (2 * k) (by omega) h2k0_le
  let cR := heapVert h (2 * k + 1) (by omega) h2k
  have hr_sub : r ∈ treeSub h k := heapVert_mem_treeSub hk1 hk_le
  have hcL_mem : cL ∈ treeSub h (2 * k) := heapVert_mem_treeSub (by omega) h2k0_le
  have hcR_mem : cR ∈ treeSub h (2 * k + 1) := heapVert_mem_treeSub (by omega) h2k
  have hcL_sub : cL ∈ treeSub h k := treeSub_childL_sub h k hk1 hcL_mem
  have hcR_sub : cR ∈ treeSub h k := treeSub_childR_sub h k hk1 hcR_mem
  have hpar : (treePebDAG h hh).parents r = some (cL, cR) := treeParents_heap h hh k hk1 h2k
  have hrcL : r ≠ cL := by
    intro heq
    have h0 := (heapVert_not_mem_children hk1 hk_le).1
    change r ∉ treeSub h (2 * k) at h0
    rw [heq] at h0
    exact h0 hcL_mem
  have hrcR : r ≠ cR := by
    intro heq
    have h0 := (heapVert_not_mem_children hk1 hk_le).2
    change r ∉ treeSub h (2 * k + 1) at h0
    rw [heq] at h0
    exact h0 hcR_mem
  have hcLR : cL ≠ cR := by
    intro heq
    exact Finset.disjoint_left.mp (treeSub_disj_children h k hk1) hcL_mem (heq ▸ hcR_mem)
  have ha_out : r ∉ (cfgs[a]'(Nat.lt_of_le_of_lt hab hb)).pebbles :=
    Finset.disjoint_left.mp ha_emp hr_sub
  have hb_out : r ∉ (cfgs[b]'hb).pebbles := Finset.disjoint_left.mp hb_emp hr_sub
  have hcommon : ∀ p (hp : p < cfgs.length),
      r ∈ (cfgs[p]'hp).pebbles → cL ∈ (cfgs[p]'hp).pebbles → cR ∈ (cfgs[p]'hp).pebbles →
      3 ≤ (treeSub h k ∩ (cfgs[p]'hp).pebbles).card := by
    intro p hp hrp hcLp hcRp
    have hsub : ({r, cL, cR} : Finset _) ⊆ treeSub h k ∩ (cfgs[p]'hp).pebbles := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hr_sub, hrp⟩
      · exact Finset.mem_inter.mpr ⟨hcL_sub, hcLp⟩
      · exact Finset.mem_inter.mpr ⟨hcR_sub, hcRp⟩
    have hcard : ({r, cL, cR} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using hcLR
      · simp [hrcL, hrcR]
    exact hcard ▸ Finset.card_le_card hsub
  rcases bw_visit_parents_witness hval hat htb hb ha_out hv_in hb_out with
    ⟨q, haq, hqt, _, hq1, _⟩ | ⟨q, htq, hqb, _, hq, _⟩
  · have hq1_lt : q + 1 < cfgs.length := by omega
    obtain ⟨hr1, hcL1, hcR1⟩ := hq1 cL cR hpar hq1_lt
    exact ⟨q + 1, by omega, by omega, hq1_lt, hcommon (q + 1) hq1_lt hr1 hcL1 hcR1⟩
  · have hq_lt : q < cfgs.length := by omega
    obtain ⟨hrq, hcLq, hcRq⟩ := hq cL cR hpar hq_lt
    exact ⟨q, by omega, by omega, hq_lt, hcommon q hq_lt hrq hcLq hcRq⟩

/-- If `(treeSub h k ∩ cfgs[p].pebbles).card ≤ m` while subtree `S ⊆ treeSub h k` has
`m ≤ (S ∩ cfgs[p].pebbles).card`, then `cfgs[p].pebbles` inside `treeSub h k` is confined to `S`,
so any disjoint subset `T ⊆ treeSub h k` is pebble-free at `p`. -/
private theorem bw_sub_full_disjoint {G : PebDAG} {K S T : Finset (Fin G.numVerts)}
    {P : Finset (Fin G.numVerts)} {m : Nat}
    (hSK : S ⊆ K) (hTK : T ⊆ K) (hST : Disjoint S T)
    (hKm : (K ∩ P).card ≤ m) (hSm : m ≤ (S ∩ P).card) : Disjoint T P := by
  have heq : S ∩ P = K ∩ P := by
    apply Finset.eq_of_subset_of_card_le (Finset.inter_subset_inter_right hSK)
    omega
  rw [Finset.disjoint_left]
  intro x hxT hxP
  have hxK : x ∈ S ∩ P := heq ▸ Finset.mem_inter.mpr ⟨hTK hxT, hxP⟩
  exact Finset.disjoint_left.mp hST (Finset.mem_inter.mp hxK).1 hxT

/-- If a black-pebbled vertex `vc ∈ K` enters black at `q < t` and stays pebbled on
`[q + 1, t]`, while disjoint child subtrees `SA, SB ⊆ K \ {vc}` are both non-empty at `q + 1`
and empty at `a, b`, then under capacity `≤ m` inside `K`, at least one of `SA, SB` attains
its `m`-peak at some `p > t` while remaining non-empty on `[q + 1, p]`. -/
private theorem bw_black_child_after {G : PebDAG} {cfgs : List (BWPebConfig G)}
    {K SA SB : Finset (Fin G.numVerts)} {vc : Fin G.numVerts} {m a q t b : Nat}
    (hm1 : 1 ≤ m)
    (hKA : SA ⊆ K) (hKB : SB ⊆ K) (hAB : Disjoint SA SB)
    (hvcK : vc ∈ K) (hvcA : Disjoint SA {vc}) (hvcB : Disjoint SB {vc})
    (haq : a ≤ q) (hqt : q < t) (htb : t ≤ b) (hb : b < cfgs.length)
    (haA : Disjoint SA (cfgs[a]'(by omega)).pebbles) (haB : Disjoint SB (cfgs[a]'(by omega)).pebbles)
    (hbA : Disjoint SA (cfgs[b]'hb).pebbles) (hbB : Disjoint SB (cfgs[b]'hb).pebbles)
    (hm_cap : ∀ p (hp : p < cfgs.length), a ≤ p → p ≤ b → (K ∩ (cfgs[p]'hp).pebbles).card ≤ m)
    (hA_non : ¬ Disjoint SA (cfgs[q + 1]'(by omega)).pebbles)
    (hB_non : ¬ Disjoint SB (cfgs[q + 1]'(by omega)).pebbles)
    (hc_stay : ∀ j hj, q < j → j ≤ t → vc ∈ (cfgs[j]'hj).pebbles)
    (hpeakA : ∀ u v, a ≤ u → u < q + 1 → q + 1 < v → v ≤ b →
      (∀ hu, Disjoint SA (cfgs[u]'hu).pebbles) → (∀ hv, Disjoint SA (cfgs[v]'hv).pebbles) →
      ∃ p, u ≤ p ∧ p ≤ v ∧ ∃ hp, m ≤ (SA ∩ (cfgs[p]'hp).pebbles).card)
    (hpeakB : ∀ u v, a ≤ u → u < q + 1 → q + 1 < v → v ≤ b →
      (∀ hu, Disjoint SB (cfgs[u]'hu).pebbles) → (∀ hv, Disjoint SB (cfgs[v]'hv).pebbles) →
      ∃ p, u ≤ p ∧ p ≤ v ∧ ∃ hp, m ≤ (SB ∩ (cfgs[p]'hp).pebbles).card) :
    (∃ p, t < p ∧ p ≤ b ∧ (∃ hp, m ≤ (SA ∩ (cfgs[p]'hp).pebbles).card) ∧
      ∀ j hj, q + 1 ≤ j → j ≤ p → ¬ Disjoint SA (cfgs[j]'hj).pebbles) ∨
    (∃ p, t < p ∧ p ≤ b ∧ (∃ hp, m ≤ (SB ∩ (cfgs[p]'hp).pebbles).card) ∧
      ∀ j hj, q + 1 ≤ j → j ≤ p → ¬ Disjoint SB (cfgs[j]'hj).pebbles) := by
  obtain ⟨eA, haeA, heAq1, heA_emp, heA_non⟩ :=
    bw_last_empty_before SA (by omega : a ≤ q + 1) (by omega) haA hA_non
  obtain ⟨eB, haeB, heBq1, heB_emp, heB_non⟩ :=
    bw_last_empty_before SB (by omega : a ≤ q + 1) (by omega) haB hB_non
  obtain ⟨fA, hq1fA, hfAb, hfA_emp, hfA_non⟩ :=
    bw_first_empty_after SA (by omega : q + 1 ≤ b) hb hA_non hbA
  obtain ⟨fB, hq1fB, hfBb, hfB_emp, hfB_non⟩ :=
    bw_first_empty_after SB (by omega : q + 1 ≤ b) hb hB_non hbB
  have hvc_sub : {vc} ⊆ K := Finset.singleton_subset_iff.mpr hvcK
  by_cases he : eA ≤ eB
  · right
    obtain ⟨p, hep, hpf, hp_lt, hpm⟩ := hpeakB eB fB haeB heBq1 hq1fB hfBb heB_emp hfB_emp
    have hp_ne_e : p ≠ eB := by
      intro hpe; subst hpe
      have := (Finset.disjoint_iff_inter_eq_empty.mp (heB_emp hp_lt))
      simp [this] at hpm; omega
    have hp_ne_f : p ≠ fB := by
      intro hpf'; subst hpf'
      have := (Finset.disjoint_iff_inter_eq_empty.mp (hfB_emp hp_lt))
      simp [this] at hpm; omega
    have hp_gt_q1 : q + 1 < p := by
      by_contra hle
      have hdisjA := bw_sub_full_disjoint hKB hKA hAB.symm (hm_cap p hp_lt (by omega) (by omega)) hpm
      exact heA_non p hp_lt (by omega) (by omega) hdisjA
    have hp_gt_t : t < p := by
      by_contra hle
      have hdisj_vc := bw_sub_full_disjoint hKB hvc_sub hvcB (hm_cap p hp_lt (by omega) (by omega)) hpm
      have hmem := hc_stay p hp_lt (by omega) (by omega)
      exact Finset.disjoint_right.mp hdisj_vc hmem (Finset.mem_singleton_self vc)
    refine ⟨p, hp_gt_t, by omega, ⟨hp_lt, hpm⟩, ?_⟩
    intro j hj hq1j hjp
    exact hfB_non j hj hq1j (by omega)
  · left
    obtain ⟨p, hep, hpf, hp_lt, hpm⟩ := hpeakA eA fA haeA heAq1 hq1fA hfAb heA_emp hfA_emp
    have hp_ne_e : p ≠ eA := by
      intro hpe; subst hpe
      have := (Finset.disjoint_iff_inter_eq_empty.mp (heA_emp hp_lt))
      simp [this] at hpm; omega
    have hp_ne_f : p ≠ fA := by
      intro hpf'; subst hpf'
      have := (Finset.disjoint_iff_inter_eq_empty.mp (hfA_emp hp_lt))
      simp [this] at hpm; omega
    have hp_gt_q1 : q + 1 < p := by
      by_contra hle
      have hdisjB := bw_sub_full_disjoint hKA hKB hAB (hm_cap p hp_lt (by omega) (by omega)) hpm
      exact heB_non p hp_lt (by omega) (by omega) hdisjB
    have hp_gt_t : t < p := by
      by_contra hle
      have hdisj_vc := bw_sub_full_disjoint hKA hvc_sub hvcA (hm_cap p hp_lt (by omega) (by omega)) hpm
      have hmem := hc_stay p hp_lt (by omega) (by omega)
      exact Finset.disjoint_right.mp hdisj_vc hmem (Finset.mem_singleton_self vc)
    refine ⟨p, hp_gt_t, by omega, ⟨hp_lt, hpm⟩, ?_⟩
    intro j hj hq1j hjp
    exact hfA_non j hj hq1j (by omega)

/-- Symmetric white-pebble child dichotomy: if `vc ∈ K` exits white at `q ≥ t` and stays
pebbled on `[t, q]` while disjoint child subtrees `SA, SB ⊆ K \ {vc}` are non-empty at `q`
and empty at `a, b`, then under capacity `≤ m` in `K`, one child hits its `m`-peak before
`t` (staying non-empty through `[p₁, q]`) and the other hits its `m`-peak after `q` (staying
non-empty through `[q, p₂]`). -/
private theorem bw_white_child_before {G : PebDAG} {cfgs : List (BWPebConfig G)}
    {K SA SB : Finset (Fin G.numVerts)} {vc : Fin G.numVerts} {m a t q b : Nat}
    (hm1 : 1 ≤ m)
    (hKA : SA ⊆ K) (hKB : SB ⊆ K) (hAB : Disjoint SA SB)
    (hvcK : vc ∈ K) (hvcA : Disjoint SA {vc}) (hvcB : Disjoint SB {vc})
    (hat : a ≤ t) (htq : t ≤ q) (hqb : q < b) (hb : b < cfgs.length)
    (haA : Disjoint SA (cfgs[a]'(by omega)).pebbles) (haB : Disjoint SB (cfgs[a]'(by omega)).pebbles)
    (hbA : Disjoint SA (cfgs[b]'hb).pebbles) (hbB : Disjoint SB (cfgs[b]'hb).pebbles)
    (hm_cap : ∀ p (hp : p < cfgs.length), a ≤ p → p ≤ b → (K ∩ (cfgs[p]'hp).pebbles).card ≤ m)
    (hA_non : ¬ Disjoint SA (cfgs[q]'(by omega)).pebbles)
    (hB_non : ¬ Disjoint SB (cfgs[q]'(by omega)).pebbles)
    (hc_stay : ∀ j hj, t ≤ j → j ≤ q → vc ∈ (cfgs[j]'hj).pebbles)
    (hpeakA : ∀ u v, a ≤ u → u ≤ q → q ≤ v → v ≤ b →
      (∀ hu, Disjoint SA (cfgs[u]'hu).pebbles) → (∀ hv, Disjoint SA (cfgs[v]'hv).pebbles) →
      ∃ p, u ≤ p ∧ p ≤ v ∧ ∃ hp, m ≤ (SA ∩ (cfgs[p]'hp).pebbles).card)
    (hpeakB : ∀ u v, a ≤ u → u ≤ q → q ≤ v → v ≤ b →
      (∀ hu, Disjoint SB (cfgs[u]'hu).pebbles) → (∀ hv, Disjoint SB (cfgs[v]'hv).pebbles) →
      ∃ p, u ≤ p ∧ p ≤ v ∧ ∃ hp, m ≤ (SB ∩ (cfgs[p]'hp).pebbles).card) :
    ((∃ p₁, a ≤ p₁ ∧ p₁ < t ∧ (∃ hp₁, m ≤ (SA ∩ (cfgs[p₁]'hp₁).pebbles).card) ∧
        ∀ j hj, p₁ ≤ j → j ≤ q → ¬ Disjoint SA (cfgs[j]'hj).pebbles) ∧
      (∃ p₂, q < p₂ ∧ p₂ ≤ b ∧ (∃ hp₂, m ≤ (SB ∩ (cfgs[p₂]'hp₂).pebbles).card) ∧
        ∀ j hj, q ≤ j → j ≤ p₂ → ¬ Disjoint SB (cfgs[j]'hj).pebbles)) ∨
    ((∃ p₁, a ≤ p₁ ∧ p₁ < t ∧ (∃ hp₁, m ≤ (SB ∩ (cfgs[p₁]'hp₁).pebbles).card) ∧
        ∀ j hj, p₁ ≤ j → j ≤ q → ¬ Disjoint SB (cfgs[j]'hj).pebbles) ∧
      (∃ p₂, q < p₂ ∧ p₂ ≤ b ∧ (∃ hp₂, m ≤ (SA ∩ (cfgs[p₂]'hp₂).pebbles).card) ∧
        ∀ j hj, q ≤ j → j ≤ p₂ → ¬ Disjoint SA (cfgs[j]'hj).pebbles)) := by
  obtain ⟨eA, haeA, heAq, heA_emp, heA_non⟩ := bw_last_empty_before SA (by omega) (by omega) haA hA_non
  obtain ⟨eB, haeB, heBq, heB_emp, heB_non⟩ := bw_last_empty_before SB (by omega) (by omega) haB hB_non
  obtain ⟨fA, hqfA, hfAb, hfA_emp, hfA_non⟩ := bw_first_empty_after SA (by omega) hb hA_non hbA
  obtain ⟨fB, hqfB, hfBb, hfB_emp, hfB_non⟩ := bw_first_empty_after SB (by omega) hb hB_non hbB
  have hvc_sub : {vc} ⊆ K := Finset.singleton_subset_iff.mpr hvcK
  have hclash : ∀ {S1 S2 : Finset (Fin G.numVerts)} {p1 p2 : Nat},
      S1 ⊆ K → S2 ⊆ K → Disjoint S1 S2 →
      a ≤ p1 → p1 ≤ q → a ≤ p2 → p2 ≤ q →
      (∃ hp1, m ≤ (S1 ∩ (cfgs[p1]'hp1).pebbles).card) →
      (∃ hp2, m ≤ (S2 ∩ (cfgs[p2]'hp2).pebbles).card) →
      (∀ j hj, p1 ≤ j → j ≤ q → ¬ Disjoint S1 (cfgs[j]'hj).pebbles) →
      (∀ j hj, p2 ≤ j → j ≤ q → ¬ Disjoint S2 (cfgs[j]'hj).pebbles) → False := by
    intro S1 S2 p1 p2 h1K h2K h12 hp1a hp1q hp2a hp2q ⟨hp1, hm1'⟩ ⟨hp2, hm2'⟩ hn1 hn2
    by_cases hord : p1 ≤ p2
    · exact hn1 p2 hp2 hord hp2q (bw_sub_full_disjoint h2K h1K h12.symm (hm_cap p2 hp2 hp2a (by omega)) hm2')
    · exact hn2 p1 hp1 (by omega) hp1q (bw_sub_full_disjoint h1K h2K h12 (hm_cap p1 hp1 hp1a (by omega)) hm1')
  by_cases hf : fA ≤ fB
  · left
    obtain ⟨pA, heA_le, hpA_le, hpA_lt, hmA⟩ := hpeakA eA fA haeA (by omega) (by omega) hfAb heA_emp hfA_emp
    have hpA_ne_e : pA ≠ eA := by
      intro h0; subst h0; simp [Finset.disjoint_iff_inter_eq_empty.mp (heA_emp hpA_lt)] at hmA; omega
    have hpA_ne_f : pA ≠ fA := by
      intro h0; subst h0; simp [Finset.disjoint_iff_inter_eq_empty.mp (hfA_emp hpA_lt)] at hmA; omega
    have hpA_lt_q : pA < q := by
      by_contra hge
      exact hfB_non pA hpA_lt (by omega) (by omega)
        (bw_sub_full_disjoint hKA hKB hAB (hm_cap pA hpA_lt (by omega) (by omega)) hmA)
    have hpA_lt_t : pA < t := by
      by_contra hge
      have hdisj_vc := bw_sub_full_disjoint hKA hvc_sub hvcA (hm_cap pA hpA_lt (by omega) (by omega)) hmA
      exact Finset.disjoint_right.mp hdisj_vc (hc_stay pA hpA_lt (by omega) (by omega)) (Finset.mem_singleton_self vc)
    have hA_stay : ∀ j hj, pA ≤ j → j ≤ q → ¬ Disjoint SA (cfgs[j]'hj).pebbles :=
      fun j hj hpj hjq => heA_non j hj (by omega) hjq
    obtain ⟨pB, heB_le, hpB_le, hpB_lt, hmB⟩ := hpeakB eB fB haeB (by omega) (by omega) hfBb heB_emp hfB_emp
    have hpB_ne_e : pB ≠ eB := by
      intro h0; subst h0; simp [Finset.disjoint_iff_inter_eq_empty.mp (heB_emp hpB_lt)] at hmB; omega
    have hpB_ne_f : pB ≠ fB := by
      intro h0; subst h0; simp [Finset.disjoint_iff_inter_eq_empty.mp (hfB_emp hpB_lt)] at hmB; omega
    have hpB_gt_q : q < pB := by
      by_contra hle
      have hpB_lt_t : pB < t := by
        by_contra hge
        have hdisj_vc := bw_sub_full_disjoint hKB hvc_sub hvcB (hm_cap pB hpB_lt (by omega) (by omega)) hmB
        exact Finset.disjoint_right.mp hdisj_vc (hc_stay pB hpB_lt (by omega) (by omega)) (Finset.mem_singleton_self vc)
      exact hclash hKA hKB hAB (by omega) (by omega) (by omega) (by omega) ⟨hpA_lt, hmA⟩ ⟨hpB_lt, hmB⟩ hA_stay
        (fun j hj hpj hjq => heB_non j hj (by omega) hjq)
    exact ⟨⟨pA, by omega, hpA_lt_t, ⟨hpA_lt, hmA⟩, hA_stay⟩,
      ⟨pB, hpB_gt_q, by omega, ⟨hpB_lt, hmB⟩, fun j hj hqj hjp => hfB_non j hj hqj (by omega)⟩⟩
  · right
    obtain ⟨pB, heB_le, hpB_le, hpB_lt, hmB⟩ := hpeakB eB fB haeB (by omega) (by omega) hfBb heB_emp hfB_emp
    have hpB_ne_e : pB ≠ eB := by
      intro h0; subst h0; simp [Finset.disjoint_iff_inter_eq_empty.mp (heB_emp hpB_lt)] at hmB; omega
    have hpB_ne_f : pB ≠ fB := by
      intro h0; subst h0; simp [Finset.disjoint_iff_inter_eq_empty.mp (hfB_emp hpB_lt)] at hmB; omega
    have hpB_lt_q : pB < q := by
      by_contra hge
      exact hfA_non pB hpB_lt (by omega) (by omega)
        (bw_sub_full_disjoint hKB hKA hAB.symm (hm_cap pB hpB_lt (by omega) (by omega)) hmB)
    have hpB_lt_t : pB < t := by
      by_contra hge
      have hdisj_vc := bw_sub_full_disjoint hKB hvc_sub hvcB (hm_cap pB hpB_lt (by omega) (by omega)) hmB
      exact Finset.disjoint_right.mp hdisj_vc (hc_stay pB hpB_lt (by omega) (by omega)) (Finset.mem_singleton_self vc)
    have hB_stay : ∀ j hj, pB ≤ j → j ≤ q → ¬ Disjoint SB (cfgs[j]'hj).pebbles :=
      fun j hj hpj hjq => heB_non j hj (by omega) hjq
    obtain ⟨pA, heA_le, hpA_le, hpA_lt, hmA⟩ := hpeakA eA fA haeA (by omega) (by omega) hfAb heA_emp hfA_emp
    have hpA_ne_e : pA ≠ eA := by
      intro h0; subst h0; simp [Finset.disjoint_iff_inter_eq_empty.mp (heA_emp hpA_lt)] at hmA; omega
    have hpA_ne_f : pA ≠ fA := by
      intro h0; subst h0; simp [Finset.disjoint_iff_inter_eq_empty.mp (hfA_emp hpA_lt)] at hmA; omega
    have hpA_gt_q : q < pA := by
      by_contra hle
      have hpA_lt_t : pA < t := by
        by_contra hge
        have hdisj_vc := bw_sub_full_disjoint hKA hvc_sub hvcA (hm_cap pA hpA_lt (by omega) (by omega)) hmA
        exact Finset.disjoint_right.mp hdisj_vc (hc_stay pA hpA_lt (by omega) (by omega)) (Finset.mem_singleton_self vc)
      exact hclash hKB hKA hAB.symm (by omega) (by omega) (by omega) (by omega) ⟨hpB_lt, hmB⟩ ⟨hpA_lt, hmA⟩ hB_stay
        (fun j hj hpj hjq => heA_non j hj (by omega) hjq)
    exact ⟨⟨pB, by omega, hpB_lt_t, ⟨hpB_lt, hmB⟩, hB_stay⟩,
      ⟨pA, hpA_gt_q, by omega, ⟨hpA_lt, hmA⟩, fun j hj hqj hjp => hfA_non j hj hqj (by omega)⟩⟩

/-- Inductive subtree lower bound: on any subtree `treeSub h k` of height `d ≥ 2`
(`(k + 1) * 2 ^ (d - 1) ≤ 2 ^ h`), any valid black–white pebble sequence starting and ending
empty on `treeSub h k` and visiting `k` attains at least `d / 2 + 2` simultaneous pebbles inside
`treeSub h k`. -/
private theorem bwPeb_treeSub_lb {h : Nat} (hh : 1 ≤ h)
    (cfgs : List (BWPebConfig (treePebDAG h hh))) (hval : BWPebValidSeq (treePebDAG h hh) cfgs) :
    ∀ d : Nat, 2 ≤ d → ∀ k : Nat, (hk1 : 1 ≤ k) → (hkd : (k + 1) * 2 ^ (d - 1) ≤ 2 ^ h) →
      ∀ a b : Nat, (hab : a ≤ b) → (hb : b < cfgs.length) →
      Disjoint (treeSub h k) (cfgs[a]'(Nat.lt_of_le_of_lt hab hb)).pebbles →
      Disjoint (treeSub h k) (cfgs[b]'hb).pebbles →
      (∃ t, a ≤ t ∧ t ≤ b ∧ ∃ ht : t < cfgs.length,
        heapVert h k hk1 (by
          have hpow1 : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
          have hmul : k + 1 ≤ (k + 1) * 2 ^ (d - 1) := Nat.le_mul_of_pos_right _ hpow1
          omega) ∈ (cfgs[t]'ht).pebbles) →
      ∃ p, a ≤ p ∧ p ≤ b ∧ ∃ hp : p < cfgs.length,
        d / 2 + 2 ≤ (treeSub h k ∩ (cfgs[p]'hp).pebbles).card := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd2 k hk1 hkd a b hab hb ha_emp hb_emp hvis
    have hpow_ge2 : 2 ≤ 2 ^ (d - 1) := by
      have : 1 ≤ d - 1 := by omega
      calc 2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by omega) this
    have hpow_ge1 : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by omega)
    have hmul2 : (k + 1) * 2 ≤ (k + 1) * 2 ^ (d - 1) := Nat.mul_le_mul_left _ hpow_ge2
    have h2k_le : 2 * k + 1 ≤ 2 ^ h - 1 := by omega
    have hk_le : k ≤ 2 ^ h - 1 := by omega
    by_cases hd4 : d < 4
    · have hdiv : d / 2 + 2 ≤ 3 := by omega
      obtain ⟨p, hap, hpb, hp, h3⟩ :=
        bwPeb_treeSub_lb_23 hh cfgs hval hk1 h2k_le hab hb ha_emp hb_emp hvis
      exact ⟨p, hap, hpb, hp, le_trans hdiv h3⟩
    · have hd_ge4 : 4 ≤ d := by omega
      set m := (d - 2) / 2 + 2
      have hm1 : 1 ≤ m := by omega
      have hdiv_eq : d / 2 + 2 = m + 1 := by omega
      rw [hdiv_eq]
      by_contra hno
      push Not at hno
      have hm_cap : ∀ p (hp : p < cfgs.length), a ≤ p → p ≤ b →
          (treeSub h k ∩ (cfgs[p]'hp).pebbles).card ≤ m := by
        intro p hp hap hpb
        exact Nat.le_of_lt_succ (hno p hap hpb hp)
      have h2k0_le : 2 * k ≤ 2 ^ h - 1 := by omega
      let r := heapVert h k hk1 hk_le
      let cL := heapVert h (2 * k) (by omega) h2k0_le
      let cR := heapVert h (2 * k + 1) (by omega) h2k_le
      have hpar_r : (treePebDAG h hh).parents r = some (cL, cR) := treeParents_heap h hh k hk1 h2k_le
      obtain ⟨t0, hat0, ht0b, ht0, hr0⟩ := hvis
      have hr_a : r ∉ (cfgs[a]'(Nat.lt_of_le_of_lt hab hb)).pebbles :=
        Finset.disjoint_left.mp ha_emp (heapVert_mem_treeSub hk1 hk_le)
      have hr_b : r ∉ (cfgs[b]'hb).pebbles :=
        Finset.disjoint_left.mp hb_emp (heapVert_mem_treeSub hk1 hk_le)
      have hmid : ∃ t1, a ≤ t1 ∧ t1 ≤ b ∧ ∃ ht1 : t1 < cfgs.length,
          cL ∈ (cfgs[t1]'ht1).pebbles ∧ cR ∈ (cfgs[t1]'ht1).pebbles := by
        rcases bw_visit_parents_witness hval hat0 ht0b hb hr_a hr0 hr_b with
          ⟨q, haq, hqt, _, hq1, _⟩ | ⟨q, htq, hqb, _, hq, _⟩
        · have hq1_lt : q + 1 < cfgs.length := by omega
          obtain ⟨_, hcL1, hcR1⟩ := hq1 cL cR hpar_r hq1_lt
          exact ⟨q + 1, by omega, by omega, hq1_lt, hcL1, hcR1⟩
        · have hq_lt : q < cfgs.length := by omega
          obtain ⟨_, hcLq, hcRq⟩ := hq cL cR hpar_r hq_lt
          exact ⟨q, by omega, by omega, hq_lt, hcLq, hcRq⟩
      obtain ⟨t1, hat1, ht1b, ht1, hcL1, hcR1⟩ := hmid
      have hpow4 : 2 ^ (d - 1) = 4 * 2 ^ (d - 3) := by
        have hdeq : d - 1 = (d - 3) + 2 := by omega
        rw [hdeq, Nat.pow_add]; ring
      have hg_bound : ∀ g, g ≤ 4 * k + 3 → (g + 1) * 2 ^ (d - 2 - 1) ≤ 2 ^ h := by
        intro g hg
        have : d - 2 - 1 = d - 3 := by omega
        rw [this]
        calc (g + 1) * 2 ^ (d - 3) ≤ (4 * k + 4) * 2 ^ (d - 3) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = (k + 1) * (4 * 2 ^ (d - 3)) := by ring
          _ ≤ 2 ^ h := by rw [← hpow4]; exact hkd
      have h2pow3 : 1 ≤ 2 ^ (d - 3) := Nat.one_le_pow _ _ (by omega)
      have h4k_le : ∀ g, 1 ≤ g → g ≤ 4 * k + 3 → g ≤ 2 ^ h - 1 := by
        intro g hg1 hg2
        have hbnd := hg_bound g hg2
        have h1 : g + 1 ≤ (g + 1) * 2 ^ (d - 2 - 1) := Nat.le_mul_of_pos_right _ (by
          have : d - 2 - 1 = d - 3 := by omega
          rw [this]; exact h2pow3)
        omega
      let g1 := heapVert h (4 * k) (by omega) (h4k_le _ (by omega) (by omega))
      let g2 := heapVert h (4 * k + 1) (by omega) (h4k_le _ (by omega) (by omega))
      let g3 := heapVert h (4 * k + 2) (by omega) (h4k_le _ (by omega) (by omega))
      let g4 := heapVert h (4 * k + 3) (by omega) (h4k_le _ (by omega) (by omega))
      have hsubL : treeSub h (2 * k) ⊆ treeSub h k := treeSub_childL_sub h k hk1
      have hsubR : treeSub h (2 * k + 1) ⊆ treeSub h k := treeSub_childR_sub h k hk1
      have hcLK : cL ∈ treeSub h k := hsubL (heapVert_mem_treeSub (by omega) h2k0_le)
      have hcRK : cR ∈ treeSub h k := hsubR (heapVert_mem_treeSub (by omega) h2k_le)
      have hcLR_disj := treeSub_disj_children h k hk1
      have heq40 : 2 * (2 * k) = 4 * k := by omega
      have heq41 : 2 * (2 * k) + 1 = 4 * k + 1 := by omega
      have heq42 : 2 * (2 * k + 1) = 4 * k + 2 := by omega
      have heq43 : 2 * (2 * k + 1) + 1 = 4 * k + 3 := by omega
      have hS1L : treeSub h (4 * k) ⊆ treeSub h (2 * k) :=
        heq40 ▸ treeSub_childL_sub h (2 * k) (by omega)
      have hS2L : treeSub h (4 * k + 1) ⊆ treeSub h (2 * k) :=
        heq41 ▸ treeSub_childR_sub h (2 * k) (by omega)
      have hS3R : treeSub h (4 * k + 2) ⊆ treeSub h (2 * k + 1) :=
        heq42 ▸ treeSub_childL_sub h (2 * k + 1) (by omega)
      have hS4R : treeSub h (4 * k + 3) ⊆ treeSub h (2 * k + 1) :=
        heq43 ▸ treeSub_childR_sub h (2 * k + 1) (by omega)
      have hparL : (treePebDAG h hh).parents cL = some (g1, g2) := by
        change treeParents h hh cL = some (g1, g2)
        rw [treeParents_heap h hh (2 * k) (by omega) (h4k_le _ (by omega) (by omega))]
        simp only [Option.some.injEq, Prod.mk.injEq]
        exact ⟨by ext; simp [g1, heapVert]; omega, by ext; simp [g2, heapVert]; omega⟩
      have hparR : (treePebDAG h hh).parents cR = some (g3, g4) := by
        change treeParents h hh cR = some (g3, g4)
        rw [treeParents_heap h hh (2 * k + 1) (by omega) (h4k_le _ (by omega) (by omega))]
        simp only [Option.some.injEq, Prod.mk.injEq]
        exact ⟨by ext; simp [g3, heapVert]; omega, by ext; simp [g4, heapVert]; omega⟩
      have hcLa : cL ∉ (cfgs[a]'(by omega)).pebbles := Finset.disjoint_left.mp ha_emp hcLK
      have hcLb : cL ∉ (cfgs[b]'hb).pebbles := Finset.disjoint_left.mp hb_emp hcLK
      have hcRa : cR ∉ (cfgs[a]'(by omega)).pebbles := Finset.disjoint_left.mp ha_emp hcRK
      have hcRb : cR ∉ (cfgs[b]'hb).pebbles := Finset.disjoint_left.mp hb_emp hcRK
      have hS1K : treeSub h (4 * k) ⊆ treeSub h k := Finset.Subset.trans hS1L hsubL
      have hS2K : treeSub h (4 * k + 1) ⊆ treeSub h k := Finset.Subset.trans hS2L hsubL
      have hS3K : treeSub h (4 * k + 2) ⊆ treeSub h k := Finset.Subset.trans hS3R hsubR
      have hS4K : treeSub h (4 * k + 3) ⊆ treeSub h k := Finset.Subset.trans hS4R hsubR
      have h12 : Disjoint (treeSub h (4 * k)) (treeSub h (4 * k + 1)) :=
        heq40 ▸ heq41 ▸ treeSub_disj_children h (2 * k) (by omega)
      have h34 : Disjoint (treeSub h (4 * k + 2)) (treeSub h (4 * k + 3)) :=
        heq42 ▸ heq43 ▸ treeSub_disj_children h (2 * k + 1) (by omega)
      have hdisj_cL_12 : Disjoint (treeSub h (4 * k)) {cL} ∧
          Disjoint (treeSub h (4 * k + 1)) {cL} := by
        have hcL_not := heapVert_not_mem_children (by omega : 1 ≤ 2 * k) h2k0_le
        refine ⟨Finset.disjoint_singleton_right.mpr ?_, Finset.disjoint_singleton_right.mpr ?_⟩
        · exact (heq40 ▸ hcL_not.1)
        · exact (heq41 ▸ hcL_not.2)
      have hdisj_cR_34 : Disjoint (treeSub h (4 * k + 2)) {cR} ∧
          Disjoint (treeSub h (4 * k + 3)) {cR} := by
        have hcR_not := heapVert_not_mem_children (by omega : 1 ≤ 2 * k + 1) h2k_le
        refine ⟨Finset.disjoint_singleton_right.mpr ?_, Finset.disjoint_singleton_right.mpr ?_⟩
        · exact (heq42 ▸ hcR_not.1)
        · exact (heq43 ▸ hcR_not.2)
      have hpeak_mk : ∀ (g : Nat) (hg1 : 1 ≤ g) (hg3 : g ≤ 4 * k + 3)
          (u v : Nat) (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
          (hu : ∀ hu', Disjoint (treeSub h g) (cfgs[u]'hu').pebbles)
          (hv : ∀ hv', Disjoint (treeSub h g) (cfgs[v]'hv').pebbles)
          (hvisg : ∃ tg, u ≤ tg ∧ tg ≤ v ∧ ∃ htg,
            heapVert h g hg1 (h4k_le g hg1 hg3) ∈ (cfgs[tg]'htg).pebbles),
          ∃ p, u ≤ p ∧ p ≤ v ∧ ∃ hp, m ≤ (treeSub h g ∩ (cfgs[p]'hp).pebbles).card := by
        intro g hg1 hg3 u v hau huv hvb hu hv hvisg
        exact ih (d - 2) (by omega) (by omega) g hg1 (hg_bound g hg3) u v huv (by omega)
          (hu (by omega)) (hv (by omega)) hvisg
      have hdisj_LR_clash : ∀ (SL SR : Finset (Fin (treePebDAG h hh).numVerts)),
          SL ⊆ treeSub h (2 * k) → SR ⊆ treeSub h (2 * k + 1) →
          ∀ (lo : Nat) {pL pR : Nat}, a ≤ lo → lo ≤ pL → pL ≤ b → lo ≤ pR → pR ≤ b →
          (∃ hpL, m ≤ (SL ∩ (cfgs[pL]'hpL).pebbles).card) →
          (∃ hpR, m ≤ (SR ∩ (cfgs[pR]'hpR).pebbles).card) →
          (∀ j hj, lo ≤ j → j ≤ pL → ¬ Disjoint SL (cfgs[j]'hj).pebbles) →
          (∀ j hj, lo ≤ j → j ≤ pR → ¬ Disjoint SR (cfgs[j]'hj).pebbles) → False := by
        intro SL SR hSLL hSRR lo pL pR hlo hpL hpbL hpR hpbR ⟨hpL', hmL⟩ ⟨hpR', hmR⟩ hnL hnR
        have hSLK : SL ⊆ treeSub h k := Finset.Subset.trans hSLL hsubL
        have hSRK : SR ⊆ treeSub h k := Finset.Subset.trans hSRR hsubR
        have hSLR : Disjoint SL SR :=
          Finset.disjoint_of_subset_left hSLL (Finset.disjoint_of_subset_right hSRR hcLR_disj)
        by_cases hord : pL ≤ pR
        · exact hnR pL hpL' hpL hord
            (bw_sub_full_disjoint hSLK hSRK hSLR (hm_cap pL hpL' (by omega) hpbL) hmL)
        · exact hnL pR hpR' hpR (by omega)
            (bw_sub_full_disjoint hSRK hSLK hSLR.symm (hm_cap pR hpR' (by omega) hpbR) hmR)
      have hdisj_LR_before : ∀ (SL SR : Finset (Fin (treePebDAG h hh).numVerts)),
          SL ⊆ treeSub h (2 * k) → SR ⊆ treeSub h (2 * k + 1) →
          ∀ (hi : Nat) {pL pR : Nat}, a ≤ pL → pL ≤ hi → a ≤ pR → pR ≤ hi → hi ≤ b →
          (∃ hpL, m ≤ (SL ∩ (cfgs[pL]'hpL).pebbles).card) →
          (∃ hpR, m ≤ (SR ∩ (cfgs[pR]'hpR).pebbles).card) →
          (∀ j hj, pL ≤ j → j ≤ hi → ¬ Disjoint SL (cfgs[j]'hj).pebbles) →
          (∀ j hj, pR ≤ j → j ≤ hi → ¬ Disjoint SR (cfgs[j]'hj).pebbles) → False := by
        intro SL SR hSLL hSRR hi pL pR hapL hpLhi hapR hpRhi hhib ⟨hpL', hmL⟩ ⟨hpR', hmR⟩ hnL hnR
        have hSLK : SL ⊆ treeSub h k := Finset.Subset.trans hSLL hsubL
        have hSRK : SR ⊆ treeSub h k := Finset.Subset.trans hSRR hsubR
        have hSLR : Disjoint SL SR :=
          Finset.disjoint_of_subset_left hSLL (Finset.disjoint_of_subset_right hSRR hcLR_disj)
        by_cases hord : pL ≤ pR
        · exact hnL pR hpR' hord hpRhi
            (bw_sub_full_disjoint hSRK hSLK hSLR.symm (hm_cap pR hpR' hapR (by omega)) hmR)
        · exact hnR pL hpL' (by omega) hpLhi
            (bw_sub_full_disjoint hSLK hSRK hSLR (hm_cap pL hpL' hapL (by omega)) hmL)
      have hha1 : Disjoint (treeSub h (4 * k)) (cfgs[a]'(by omega)).pebbles :=
        Finset.disjoint_of_subset_left hS1K ha_emp
      have hha2 : Disjoint (treeSub h (4 * k + 1)) (cfgs[a]'(by omega)).pebbles :=
        Finset.disjoint_of_subset_left hS2K ha_emp
      have hha3 : Disjoint (treeSub h (4 * k + 2)) (cfgs[a]'(by omega)).pebbles :=
        Finset.disjoint_of_subset_left hS3K ha_emp
      have hha4 : Disjoint (treeSub h (4 * k + 3)) (cfgs[a]'(by omega)).pebbles :=
        Finset.disjoint_of_subset_left hS4K ha_emp
      have hhb1 : Disjoint (treeSub h (4 * k)) (cfgs[b]'hb).pebbles :=
        Finset.disjoint_of_subset_left hS1K hb_emp
      have hhb2 : Disjoint (treeSub h (4 * k + 1)) (cfgs[b]'hb).pebbles :=
        Finset.disjoint_of_subset_left hS2K hb_emp
      have hhb3 : Disjoint (treeSub h (4 * k + 2)) (cfgs[b]'hb).pebbles :=
        Finset.disjoint_of_subset_left hS3K hb_emp
      have hhb4 : Disjoint (treeSub h (4 * k + 3)) (cfgs[b]'hb).pebbles :=
        Finset.disjoint_of_subset_left hS4K hb_emp
      rcases bw_visit_parents_witness hval hat1 ht1b hb hcLa hcL1 hcLb with
        ⟨qL, haqL, hqtL, _, hLq1, hLstay⟩ | ⟨qL, htqL, hqLb, _, hLq, hLstay⟩
      · have hqL1_lt : qL + 1 < cfgs.length := by omega
        obtain ⟨_, hg1_in, hg2_in⟩ := hLq1 g1 g2 hparL hqL1_lt
        have hg1_non : ¬ Disjoint (treeSub h (4 * k)) (cfgs[qL + 1]'hqL1_lt).pebbles :=
          fun hd => Finset.disjoint_left.mp hd (heapVert_mem_treeSub (by omega) (h4k_le _ (by omega) (by omega))) hg1_in
        have hg2_non : ¬ Disjoint (treeSub h (4 * k + 1)) (cfgs[qL + 1]'hqL1_lt).pebbles :=
          fun hd => Finset.disjoint_left.mp hd (heapVert_mem_treeSub (by omega) (h4k_le _ (by omega) (by omega))) hg2_in
        have hblkL := bw_black_child_after hm1 hS1K hS2K h12 hcLK hdisj_cL_12.1 hdisj_cL_12.2
          haqL hqtL ht1b hb hha1 hha2 hhb1 hhb2 hm_cap hg1_non hg2_non hLstay
          (fun u v hau huq hqv hvb hu hv => hpeak_mk (4 * k) (by omega) (by omega) u v hau (by omega) hvb hu hv
            ⟨qL + 1, by omega, by omega, hqL1_lt, hg1_in⟩)
          (fun u v hau huq hqv hvb hu hv => hpeak_mk (4 * k + 1) (by omega) (by omega) u v hau (by omega) hvb hu hv
            ⟨qL + 1, by omega, by omega, hqL1_lt, hg2_in⟩)
        rcases bw_visit_parents_witness hval hat1 ht1b hb hcRa hcR1 hcRb with
          ⟨qR, haqR, hqtR, _, hRq1, hRstay⟩ | ⟨qR, htqR, hqRb, _, hRq, hRstay⟩
        · have hqR1_lt : qR + 1 < cfgs.length := by omega
          obtain ⟨_, hg3_in, hg4_in⟩ := hRq1 g3 g4 hparR hqR1_lt
          have hg3_non : ¬ Disjoint (treeSub h (4 * k + 2)) (cfgs[qR + 1]'hqR1_lt).pebbles :=
            fun hd => Finset.disjoint_left.mp hd
              (heapVert_mem_treeSub (by omega) (h4k_le _ (by omega) (by omega))) hg3_in
          have hg4_non : ¬ Disjoint (treeSub h (4 * k + 3)) (cfgs[qR + 1]'hqR1_lt).pebbles :=
            fun hd => Finset.disjoint_left.mp hd
              (heapVert_mem_treeSub (by omega) (h4k_le _ (by omega) (by omega))) hg4_in
          have hblkR := bw_black_child_after hm1 hS3K hS4K h34 hcRK hdisj_cR_34.1 hdisj_cR_34.2
            haqR hqtR ht1b hb hha3 hha4 hhb3 hhb4 hm_cap hg3_non hg4_non hRstay
            (fun u v hau huq hqv hvb hu hv => hpeak_mk (4 * k + 2) (by omega) (by omega) u v hau (by omega) hvb hu hv
              ⟨qR + 1, by omega, by omega, hqR1_lt, hg3_in⟩)
            (fun u v hau huq hqv hvb hu hv => hpeak_mk (4 * k + 3) (by omega) (by omega) u v hau (by omega) hvb hu hv
              ⟨qR + 1, by omega, by omega, hqR1_lt, hg4_in⟩)
          rcases hblkL with ⟨pL, hpLt, hpLb, hmL, hnL⟩ | ⟨pL, hpLt, hpLb, hmL, hnL⟩ <;>
            rcases hblkR with ⟨pR, hpRt, hpRb, hmR, hnR⟩ | ⟨pR, hpRt, hpRb, hmR, hnR⟩ <;>
            exact hdisj_LR_clash _ _ (by first | exact hS1L | exact hS2L)
              (by first | exact hS3R | exact hS4R) t1 (by omega) (by omega) hpLb (by omega) hpRb hmL hmR
              (fun j hj _ h2 => hnL j hj (by omega) h2) (fun j hj _ h2 => hnR j hj (by omega) h2)
        · have hqR_lt : qR < cfgs.length := by omega
          obtain ⟨_, hg3_in, hg4_in⟩ := hRq g3 g4 hparR hqR_lt
          have hg3_non : ¬ Disjoint (treeSub h (4 * k + 2)) (cfgs[qR]'hqR_lt).pebbles :=
            fun hd => Finset.disjoint_left.mp hd
              (heapVert_mem_treeSub (by omega) (h4k_le _ (by omega) (by omega))) hg3_in
          have hg4_non : ¬ Disjoint (treeSub h (4 * k + 3)) (cfgs[qR]'hqR_lt).pebbles :=
            fun hd => Finset.disjoint_left.mp hd
              (heapVert_mem_treeSub (by omega) (h4k_le _ (by omega) (by omega))) hg4_in
          have hwhtR := bw_white_child_before hm1 hS3K hS4K h34 hcRK hdisj_cR_34.1 hdisj_cR_34.2
            hat1 htqR hqRb hb hha3 hha4 hhb3 hhb4 hm_cap hg3_non hg4_non hRstay
            (fun u v hau huq hqv hvb hu hv => hpeak_mk (4 * k + 2) (by omega) (by omega)
              u v hau (by omega) hvb hu hv ⟨qR, huq, hqv, hqR_lt, hg3_in⟩)
            (fun u v hau huq hqv hvb hu hv => hpeak_mk (4 * k + 3) (by omega) (by omega)
              u v hau (by omega) hvb hu hv ⟨qR, huq, hqv, hqR_lt, hg4_in⟩)
          have hblk_gt_qR : ∀ {SL : Finset (Fin (treePebDAG h hh).numVerts)} {pL : Nat},
              SL ⊆ treeSub h (2 * k) → t1 < pL → pL ≤ b →
              (∃ hpL, m ≤ (SL ∩ (cfgs[pL]'hpL).pebbles).card) → qR < pL := by
            intro SL pL hSLL hpLt hpLb ⟨hpL', hmL⟩; by_contra hle
            have hdisjR : Disjoint {cR} (cfgs[pL]'hpL').pebbles :=
              bw_sub_full_disjoint (Finset.Subset.trans hSLL hsubL) (Finset.singleton_subset_iff.mpr hcRK)
                (Finset.disjoint_of_subset_left hSLL (Finset.disjoint_singleton_right.mpr
                  (fun hc => Finset.disjoint_left.mp hcLR_disj hc
                    (heapVert_mem_treeSub (by omega) h2k_le))))
                (hm_cap pL hpL' (by omega) hpLb) hmL
            exact Finset.disjoint_left.mp hdisjR (Finset.mem_singleton_self cR)
              (hRstay pL hpL' (by omega) (by omega))
          rcases hblkL with ⟨pL, hpLt, hpLb, hmL, hnL⟩ | ⟨pL, hpLt, hpLb, hmL, hnL⟩ <;>
            rcases hwhtR with ⟨_, ⟨pR, hpRq, hpRb, hmR, hnR⟩⟩ | ⟨_, ⟨pR, hpRq, hpRb, hmR, hnR⟩⟩ <;>
            · have := hblk_gt_qR (by first | exact hS1L | exact hS2L) hpLt hpLb hmL
              exact hdisj_LR_clash _ _ (by first | exact hS1L | exact hS2L)
                (by first | exact hS3R | exact hS4R) (qR + 1) (by omega) (by omega) hpLb (by omega) hpRb hmL hmR
                (fun j hj _ h2 => hnL j hj (by omega) h2) (fun j hj _ h2 => hnR j hj (by omega) h2)
      · have hqL_lt : qL < cfgs.length := by omega
        obtain ⟨_, hg1_in, hg2_in⟩ := hLq g1 g2 hparL hqL_lt
        have hg1_non : ¬ Disjoint (treeSub h (4 * k)) (cfgs[qL]'hqL_lt).pebbles :=
          fun hd => Finset.disjoint_left.mp hd
            (heapVert_mem_treeSub (by omega) (h4k_le _ (by omega) (by omega))) hg1_in
        have hg2_non : ¬ Disjoint (treeSub h (4 * k + 1)) (cfgs[qL]'hqL_lt).pebbles :=
          fun hd => Finset.disjoint_left.mp hd
            (heapVert_mem_treeSub (by omega) (h4k_le _ (by omega) (by omega))) hg2_in
        have hwhtL := bw_white_child_before hm1 hS1K hS2K h12 hcLK hdisj_cL_12.1 hdisj_cL_12.2
          hat1 htqL hqLb hb hha1 hha2 hhb1 hhb2 hm_cap hg1_non hg2_non hLstay
          (fun u v hau huq hqv hvb hu hv => hpeak_mk (4 * k) (by omega) (by omega)
            u v hau (by omega) hvb hu hv ⟨qL, huq, hqv, hqL_lt, hg1_in⟩)
          (fun u v hau huq hqv hvb hu hv => hpeak_mk (4 * k + 1) (by omega) (by omega)
            u v hau (by omega) hvb hu hv ⟨qL, huq, hqv, hqL_lt, hg2_in⟩)
        rcases bw_visit_parents_witness hval hat1 ht1b hb hcRa hcR1 hcRb with
          ⟨qR, haqR, hqtR, _, hRq1, hRstay⟩ | ⟨qR, htqR, hqRb, _, hRq, hRstay⟩
        · have hqR1_lt : qR + 1 < cfgs.length := by omega
          obtain ⟨_, hg3_in, hg4_in⟩ := hRq1 g3 g4 hparR hqR1_lt
          have hg3_non : ¬ Disjoint (treeSub h (4 * k + 2)) (cfgs[qR + 1]'hqR1_lt).pebbles :=
            fun hd => Finset.disjoint_left.mp hd
              (heapVert_mem_treeSub (by omega) (h4k_le _ (by omega) (by omega))) hg3_in
          have hg4_non : ¬ Disjoint (treeSub h (4 * k + 3)) (cfgs[qR + 1]'hqR1_lt).pebbles :=
            fun hd => Finset.disjoint_left.mp hd
              (heapVert_mem_treeSub (by omega) (h4k_le _ (by omega) (by omega))) hg4_in
          have hblkR := bw_black_child_after hm1 hS3K hS4K h34 hcRK hdisj_cR_34.1 hdisj_cR_34.2
            haqR hqtR ht1b hb hha3 hha4 hhb3 hhb4 hm_cap hg3_non hg4_non hRstay
            (fun u v hau huq hqv hvb hu hv => hpeak_mk (4 * k + 2) (by omega) (by omega)
              u v hau (by omega) hvb hu hv ⟨qR + 1, by omega, by omega, hqR1_lt, hg3_in⟩)
            (fun u v hau huq hqv hvb hu hv => hpeak_mk (4 * k + 3) (by omega) (by omega)
              u v hau (by omega) hvb hu hv ⟨qR + 1, by omega, by omega, hqR1_lt, hg4_in⟩)
          have hblk_gt_qL : ∀ {SR : Finset (Fin (treePebDAG h hh).numVerts)} {pR : Nat},
              SR ⊆ treeSub h (2 * k + 1) → t1 < pR → pR ≤ b →
              (∃ hpR, m ≤ (SR ∩ (cfgs[pR]'hpR).pebbles).card) → qL < pR := by
            intro SR pR hSRR hpRt hpRb ⟨hpR', hmR⟩; by_contra hle
            have hdisjL : Disjoint {cL} (cfgs[pR]'hpR').pebbles :=
              bw_sub_full_disjoint (Finset.Subset.trans hSRR hsubR) (Finset.singleton_subset_iff.mpr hcLK)
                (Finset.disjoint_of_subset_left hSRR (Finset.disjoint_singleton_right.mpr
                  (fun hc => Finset.disjoint_left.mp hcLR_disj
                    (heapVert_mem_treeSub (by omega) h2k0_le) hc)))
                (hm_cap pR hpR' (by omega) hpRb) hmR
            exact Finset.disjoint_left.mp hdisjL (Finset.mem_singleton_self cL)
              (hLstay pR hpR' (by omega) (by omega))
          rcases hwhtL with ⟨_, ⟨pL, hpLq, hpLb, hmL, hnL⟩⟩ | ⟨_, ⟨pL, hpLq, hpLb, hmL, hnL⟩⟩ <;>
            rcases hblkR with ⟨pR, hpRt, hpRb, hmR, hnR⟩ | ⟨pR, hpRt, hpRb, hmR, hnR⟩ <;>
            · have := hblk_gt_qL (by first | exact hS3R | exact hS4R) hpRt hpRb hmR
              exact hdisj_LR_clash _ _ (by first | exact hS1L | exact hS2L)
                (by first | exact hS3R | exact hS4R) (qL + 1) (by omega) (by omega) hpLb (by omega) hpRb hmL hmR
                (fun j hj _ h2 => hnL j hj (by omega) h2) (fun j hj _ h2 => hnR j hj (by omega) h2)
        · have hqR_lt : qR < cfgs.length := by omega
          obtain ⟨_, hg3_in, hg4_in⟩ := hRq g3 g4 hparR hqR_lt
          have hg3_non : ¬ Disjoint (treeSub h (4 * k + 2)) (cfgs[qR]'hqR_lt).pebbles :=
            fun hd => Finset.disjoint_left.mp hd
              (heapVert_mem_treeSub (by omega) (h4k_le _ (by omega) (by omega))) hg3_in
          have hg4_non : ¬ Disjoint (treeSub h (4 * k + 3)) (cfgs[qR]'hqR_lt).pebbles :=
            fun hd => Finset.disjoint_left.mp hd
              (heapVert_mem_treeSub (by omega) (h4k_le _ (by omega) (by omega))) hg4_in
          have hwhtR := bw_white_child_before hm1 hS3K hS4K h34 hcRK hdisj_cR_34.1 hdisj_cR_34.2
            hat1 htqR hqRb hb hha3 hha4 hhb3 hhb4 hm_cap hg3_non hg4_non hRstay
            (fun u v hau huq hqv hvb hu hv => hpeak_mk (4 * k + 2) (by omega) (by omega)
              u v hau (by omega) hvb hu hv ⟨qR, huq, hqv, hqR_lt, hg3_in⟩)
            (fun u v hau huq hqv hvb hu hv => hpeak_mk (4 * k + 3) (by omega) (by omega)
              u v hau (by omega) hvb hu hv ⟨qR, huq, hqv, hqR_lt, hg4_in⟩)
          rcases hwhtL with ⟨⟨pL, hapL, hpLt, hmL, hnL⟩, _⟩ | ⟨⟨pL, hapL, hpLt, hmL, hnL⟩, _⟩ <;>
            rcases hwhtR with ⟨⟨pR, hapR, hpRt, hmR, hnR⟩, _⟩ | ⟨⟨pR, hapR, hpRt, hmR, hnR⟩, _⟩ <;>
            exact hdisj_LR_before _ _ (by first | exact hS1L | exact hS2L)
              (by first | exact hS3R | exact hS4R) t1 hapL (by omega) hapR (by omega) ht1b hmL hmR
              (fun j hj h1 _ => hnL j hj h1 (by omega)) (fun j hj h1 _ => hnR j hj h1 (by omega))

/-- Any single-sink DAG `G` admits a valid `BWPebTrace G` (placing all vertices black in
topological order `0, ..., G.numVerts - 1` and then removing them). -/
private theorem bwPeb_exists_trace (G : PebDAG) : ∃ tr : BWPebTrace G, tr.peak ≤ G.numVerts := by
  let cfgsUp : Nat → BWPebConfig G := fun k =>
    ⟨Finset.univ.filter (fun v : Fin G.numVerts => v.val < k), ∅⟩
  let cfgsDn : Nat → BWPebConfig G := fun k =>
    ⟨Finset.univ.filter (fun v : Fin G.numVerts => k ≤ v.val), ∅⟩
  let upList := (List.range G.numVerts).map cfgsUp
  let dnList := (List.range (G.numVerts + 1)).map cfgsDn
  let cfgs := upList ++ dnList
  have hup_len : upList.length = G.numVerts := by simp [upList]
  have hdn_len : dnList.length = G.numVerts + 1 := by simp [dnList]
  have hlen : cfgs.length = 2 * G.numVerts + 1 := by simp [cfgs, hup_len, hdn_len]; omega
  have hhas : 1 ≤ G.numVerts := G.hasVert
  have h0_eq : cfgs[0]'(by omega) = ⟨∅, ∅⟩ := by
    dsimp only [cfgs]
    rw [List.getElem_append_left (by omega : 0 < upList.length)]
    simp only [upList, List.getElem_map, List.getElem_range]
    ext x <;> simp [cfgsUp]
  have hlast_eq : cfgs[cfgs.length - 1]'(by omega) = ⟨∅, ∅⟩ := by
    have idx_eq : cfgs.length - 1 = upList.length + G.numVerts := by omega
    simp only [cfgs, List.getElem_append_right (by omega : upList.length ≤ cfgs.length - 1),
      hup_len, dnList, List.getElem_map, List.getElem_range]
    ext x <;> (simp [cfgsDn]; try omega)
  have hvalid : BWPebValidSeq G cfgs := by
    intro i hi
    by_cases hlt : i + 1 < G.numVerts
    · have hi1 : i < upList.length := by omega
      have hi2 : i + 1 < upList.length := by omega
      simp only [cfgs, List.getElem_append_left hi1, List.getElem_append_left hi2,
        upList, List.getElem_map, List.getElem_range]
      have hsub : cfgsUp (i + 1) =
          { black := insert ⟨i, by omega⟩ (cfgsUp i).black, white := (cfgsUp i).white } := by
        ext x <;> (simp [cfgsUp, Fin.ext_iff]; try omega)
      rw [hsub]
      apply BWPebStep.placeBlack ⟨i, by omega⟩
      intro u w hpar
      obtain ⟨hu, hw⟩ := G.acyclic ⟨i, by omega⟩ u w hpar
      exact ⟨Finset.mem_union_left _ (by simp [cfgsUp, hu]),
             Finset.mem_union_left _ (by simp [cfgsUp, hw])⟩
    · by_cases heq : i + 1 = G.numVerts
      · have hi1 : i < upList.length := by omega
        have hi2 : upList.length ≤ i + 1 := by omega
        simp only [cfgs, List.getElem_append_left hi1, List.getElem_append_right hi2,
          hup_len, upList, dnList, List.getElem_map, List.getElem_range]
        have hsub : cfgsDn (i + 1 - G.numVerts) =
            { black := insert ⟨i, by omega⟩ (cfgsUp i).black, white := (cfgsUp i).white } := by
          have : i + 1 - G.numVerts = 0 := by omega
          rw [this]
          ext x <;> (simp [cfgsUp, cfgsDn, Fin.ext_iff]; try omega)
        rw [hsub]
        apply BWPebStep.placeBlack ⟨i, by omega⟩
        intro u w hpar
        obtain ⟨hu, hw⟩ := G.acyclic ⟨i, by omega⟩ u w hpar
        exact ⟨Finset.mem_union_left _ (by simp [cfgsUp, hu]),
               Finset.mem_union_left _ (by simp [cfgsUp, hw])⟩
      · have hi1 : upList.length ≤ i := by omega
        have hi2 : upList.length ≤ i + 1 := by omega
        simp only [cfgs, List.getElem_append_right hi1, List.getElem_append_right hi2,
          hup_len, dnList, List.getElem_map, List.getElem_range]
        have hsub : cfgsDn (i + 1 - G.numVerts) =
            { black := (cfgsDn (i - G.numVerts)).black.erase ⟨i - G.numVerts, by omega⟩,
              white := (cfgsDn (i - G.numVerts)).white } := by
          ext x <;> (simp [cfgsDn, Fin.ext_iff]; try omega)
        rw [hsub]
        exact BWPebStep.removeBlack ⟨i - G.numVerts, by omega⟩
  have hsink : ∃ i, ∃ (hi : i < cfgs.length), G.sink ∈ (cfgs[i]'hi).pebbles := by
    refine ⟨G.numVerts, by omega, ?_⟩
    simp [cfgs, hup_len, dnList, cfgsDn, BWPebConfig.pebbles]
  refine ⟨⟨cfgs, by omega, h0_eq, hlast_eq, hvalid, hsink⟩, ?_⟩
  change cfgs.foldl (fun acc c => max acc c.card) 0 ≤ G.numVerts
  have hfold : ∀ (xs : List (BWPebConfig G)) acc, acc ≤ G.numVerts →
      xs.foldl (fun a c => max a c.card) acc ≤ G.numVerts := by
    intro xs
    induction xs with
    | nil => intro acc h; exact h
    | cons x xs ih =>
      intro acc h
      apply ih
      have hx : x.card ≤ G.numVerts := by
        simpa [BWPebConfig.card, Fintype.card_fin] using Finset.card_le_univ x.pebbles
      dsimp only
      omega
  exact hfold cfgs 0 (Nat.zero_le _)

/-- **Black–White Pebbling Lower Bound on Complete Binary Trees (`T_h`):**
for every height `h ≥ 2`, `h / 2 + 2 ≤ bwPebCost (treePebDAG h hh)`. -/
theorem bwPeb_tree_lower_bound (h : Nat) (hh : 1 ≤ h) (hh2 : 2 ≤ h) :
    h / 2 + 2 ≤ bwPebCost (treePebDAG h hh) := by
  apply le_csInf
  · obtain ⟨tr, htr⟩ := bwPeb_exists_trace (treePebDAG h hh)
    exact ⟨_, tr, htr⟩
  · rintro s ⟨tr, htr⟩
    have htr_len : 0 < tr.cfgs.length := tr.hnonempty
    have hpow_ge1 : 1 ≤ 2 ^ h := Nat.one_le_pow _ _ (by omega)
    have hpow_ge2 : 2 ≤ 2 ^ h := calc
      2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hh
    have hkd : (1 + 1) * 2 ^ (h - 1) ≤ 2 ^ h := by
      cases h with
      | zero => omega
      | succ h' => simp [Nat.pow_succ]; omega
    have h0_eq : tr.cfgs[0]'htr_len = ⟨∅, ∅⟩ := tr.hstart
    have hlast_eq : tr.cfgs[tr.cfgs.length - 1]'(Nat.sub_lt htr_len Nat.zero_lt_one) = ⟨∅, ∅⟩ :=
      tr.hend
    have ha_emp : Disjoint (treeSub h 1) (tr.cfgs[0]'htr_len).pebbles := by
      rw [h0_eq]; simp only [BWPebConfig.pebbles, Finset.empty_union]
      exact Finset.disjoint_empty_right _
    have hb_emp : Disjoint (treeSub h 1)
        (tr.cfgs[tr.cfgs.length - 1]'(Nat.sub_lt htr_len Nat.zero_lt_one)).pebbles := by
      rw [hlast_eq]; simp only [BWPebConfig.pebbles, Finset.empty_union]
      exact Finset.disjoint_empty_right _
    have hvis : ∃ t, 0 ≤ t ∧ t ≤ tr.cfgs.length - 1 ∧ ∃ ht : t < tr.cfgs.length,
        heapVert h 1 (by omega) (by omega) ∈ (tr.cfgs[t]'ht).pebbles := by
      obtain ⟨i, hi, his⟩ := tr.hsink
      refine ⟨i, Nat.zero_le i, by omega, hi, ?_⟩
      have hs_eq : (treePebDAG h hh).sink = heapVert h 1 (by omega) (by omega) := by
        ext; simp [treePebDAG, heapVert]; omega
      exact hs_eq ▸ his
    obtain ⟨p, _, _, hp, hcard⟩ :=
      bwPeb_treeSub_lb hh tr.cfgs tr.validSeq h hh2 1 (by omega) hkd
        0 (tr.cfgs.length - 1) (Nat.zero_le _) (Nat.sub_lt htr_len Nat.zero_lt_one)
        ha_emp hb_emp hvis
    have hle1 : (treeSub h 1 ∩ (tr.cfgs[p]'hp).pebbles).card ≤ (tr.cfgs[p]'hp).card :=
      Finset.card_le_card Finset.inter_subset_right
    have hle2 : (tr.cfgs[p]'hp).card ≤ tr.peak := tr.card_le_peak p hp
    omega


end PNP
