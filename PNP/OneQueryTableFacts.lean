import PNP.OneQueryNames

/-!
# Name Uniqueness and Table-Row Resolution for the One-Query Machine

This module lifts the label-disjointness theorems of `PNP.OneQueryNames` to the
full state list `PNP.OneQueryCandidate.nodes e a b` and its compiled instruction
table `PNP.OneQueryCandidate.program e a b`.

Its main results establish, for arbitrary parameters `e`, `a`, and `b`:
- `names_nodup`: all node names in `nodes e a b` are pairwise distinct;
- `named_range` and `named_lookup`: every node `z ∈ nodes e a b` compiles to an
  in-bounds table row whose nine `(work, query)` entries evaluate `z.instruction`
  with all target names resolved by `addr e a b`;
- `entry`: the initial state `"prefix0"` sits at address `0`; and
- membership lemmas (`emit_write_mem`, `emit_move_mem`, `exponent_pair_mem`)
  locating the generated emitter nodes inside `nodes e a b`.
-/
namespace PNP.OneQueryTableFacts
open PNP.OneQueryCandidate PNP.OneQueryNames
open PNP.BinaryMachine (Word Symbol)
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- Produces the write/right-move label pairs `indexed f i false`,
`indexed f i true` for each index `i` in `is`, in list-product order. -/
def pairs (f : Family) (is : List Nat) : List String :=
  (is.product [false,true]).map (fun z => indexed f z.1 z.2)

/-- Characterizes membership in `pairs f is` as having the form `indexed f i r`
for some `i ∈ is` and `r : Bool`. -/
theorem mem_pairs (f : Family) (is : List Nat) (x : String) :
    x∈pairs f is ↔ ∃ i∈is,∃ r,x=indexed f i r := by
  constructor
  · intro h
    obtain ⟨⟨i,r⟩,hi,he⟩ := List.mem_map.mp h
    exact ⟨i,(List.mem_product.mp hi).1,r,he.symm⟩
  · rintro ⟨i,hi,r,rfl⟩
    exact List.mem_map.mpr ⟨(i,r),List.mem_product.mpr ⟨hi,by cases r <;> simp⟩,rfl⟩

/-- If `is` has no duplicate indices, then `pairs f is` has no duplicate names. -/
theorem pairs_nodup (f : Family) (is : List Nat) (hi : is.Nodup) : (pairs f is).Nodup := by
  apply List.Nodup.map _ (hi.product (by decide))
  rintro ⟨i,r⟩ ⟨j,s⟩ he
  obtain ⟨rfl,rfl⟩ := (indexed_same f i j r s).mp he
  rfl

/-- Paired label lists from distinct families `f ≠ g` are disjoint. -/
theorem pairs_disjoint (f g : Family) (is js : List Nat) (hfg : f≠g) :
    List.Disjoint (pairs f is) (pairs g js) := by
  intro x hx hy
  obtain ⟨i,_,r,rfl⟩ := (mem_pairs _ _ _).mp hx
  obtain ⟨j,_,s,he⟩ := (mem_pairs _ _ _).mp hy
  exact hfg (indexed_family _ _ _ _ _ _ he)

/-- Every paired indexed label list is disjoint from the fixed control-state
catalog `fixed`. -/
theorem pairs_fixed (f : Family) (is : List Nat) : List.Disjoint (pairs f is) fixed := by
  intro x hx hy
  obtain ⟨i,_,r,rfl⟩ := (mem_pairs _ _ _).mp hx
  exact indexed_not_fixed _ _ _ hy

/-- The first 10 fixed control-state labels (`"count"` through `"restore2Scan"`),
which sit between the `"prefix"` and `"beta"` emitter blocks in `nodes`. -/
def coreNames : List String := fixed.take 10

/-- The final 7 fixed control-state labels (`"expEndR"` through `"halt"`),
which follow the `"exp"` block in `nodes`. -/
def tailNames : List String := fixed.drop 12

/-- Reassembling `coreNames`, `["exp", "expWR"]`, and `tailNames` preserves
uniqueness of all fixed labels. -/
theorem fixed_parts : (coreNames++["exp","expWR"]++tailNames).Nodup := by decide

/-- Every label in `coreNames` belongs to `fixed`. -/
theorem core_fixed : ∀ x∈coreNames,x∈fixed := by decide +kernel

/-- Every label in `tailNames` belongs to `fixed`. -/
theorem tail_fixed : ∀ x∈tailNames,x∈fixed := by decide +kernel

/-- Exact list of state names emitted by the `a`-parameterized `"exp"` block of
`nodes e a b`. -/
def expNames (a : Nat) : List String :=
  if a=0 then ["exp"] else
    ["exp",indexed .exponent 0 true]++pairs .exponent ((List.range (a-1)).map (·+1))++["expWR"]

/-- The positive-index `"exp"` label pairs (`1 .. n`) contain no duplicates. -/
theorem pairs_successor_nodup (n : Nat) :
    (pairs .exponent ((List.range n).map (·+1))).Nodup :=
  pairs_nodup _ _ (((List.nodup_range (n:=n))).map (fun _ _ h => by omega))

/-- The special `"exp0R"` label does not appear among the positive-index `"exp"`
label pairs. -/
theorem exp_zero_not_pair (n : Nat) : indexed .exponent 0 true∉
    pairs .exponent ((List.range n).map (·+1)) := by
  intro h
  obtain ⟨i,hi,r,he⟩ := (mem_pairs _ _ _).mp h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  have hh := ((indexed_same _ _ _ _ _).mp he).1
  omega

/-- All state names in the `"exp"` block `expNames a` are pairwise distinct for
every `a`. -/
theorem exp_nodup (a : Nat) : (expNames a).Nodup := by
  have hd := pairs_fixed .exponent ((List.range (a-1)).map (·+1))
  have h1 : "exp"∈fixed := by decide
  have h2 : "expWR"∈fixed := by decide
  have hn1 : "exp"∉pairs .exponent ((List.range (a-1)).map (·+1)) := fun h => hd h h1
  have hn2 : "expWR"∉pairs .exponent ((List.range (a-1)).map (·+1)) := fun h => hd h h2
  have hi1 : indexed .exponent 0 true≠"exp" := fun h => indexed_not_fixed _ _ _ (h ▸ h1)
  have hi2 : indexed .exponent 0 true≠"expWR" := fun h => indexed_not_fixed _ _ _ (h ▸ h2)
  by_cases ha : a=0
  · simp [expNames,ha]
  · simp only [expNames,ha,↓reduceIte]
    have hfirst : ["exp",indexed .exponent 0 true].Nodup := by simp [Ne.symm hi1]
    have hdis : List.Disjoint ["exp",indexed .exponent 0 true]
        (pairs .exponent ((List.range (a-1)).map (·+1))) := by
      intro x hx hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl
      · exact hn1 hy
      · exact exp_zero_not_pair _ hy
    apply (hfirst.append (pairs_successor_nodup _) hdis).append (by simp)
    intro x hx hy
    have he : x="expWR" := by simpa using hy
    subst x
    rcases List.mem_append.mp hx with hx|hx
    · simp [Ne.symm hi2] at hx
    · exact hn2 hx

/-- Classifies every label in `expNames a` as `"exp"`, `"expWR"`, or an
indexed `.exponent` name. -/
theorem exp_mem (a : Nat) (x : String) (h : x∈expNames a) :
    x="exp" ∨ x="expWR" ∨ ∃ i r,x=indexed .exponent i r := by
  simp only [expNames] at h
  split_ifs at h
  · exact Or.inl (by simpa using h)
  · simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with ((h|h)|h)|h
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨0,true,h⟩)
    · obtain ⟨i,_,r,he⟩ := (mem_pairs _ _ _).mp h
      exact Or.inr (Or.inr ⟨i,r,he⟩)
    · exact Or.inr (Or.inl h)

/-- Paired labels from any non-exponent family are disjoint from `expNames a`. -/
theorem pairs_exp (f : Family) (is : List Nat) (a : Nat) (hf : f≠.exponent) :
    List.Disjoint (pairs f is) (expNames a) := by
  intro x hx hy
  rcases exp_mem a x hy with rfl|rfl|⟨i,r,rfl⟩
  · exact pairs_fixed f is hx (by decide)
  · exact pairs_fixed f is hx (by decide)
  · obtain ⟨j,_,s,he⟩ := (mem_pairs _ _ _).mp hx
    exact hf (indexed_family _ _ _ _ _ _ he.symm)

/-- Decomposes the full list of state names in `nodes e a b` into its five
contiguous sections: prefix pairs, `coreNames`, beta pairs, `expNames a`, and
`tailNames`. -/
theorem names_eq (e a b : Nat) : (nodes e a b).map Node.name=
    pairs .front (List.range (e+2))++coreNames++pairs .beta (List.range b)++expNames a++tailNames := by
  by_cases ha : a=0 <;>
    simp [nodes,emit,ha,expNames,coreNames,tailNames,fixed,pairs,indexed,stem,jump,node,
      List.product,List.map_flatMap,List.append_assoc]
  constructor
  · rfl
  · simp only [List.flatMap_map]

/-- All symbolic state names in `nodes e a b` are pairwise distinct for all
parameters `e`, `a`, and `b`. -/
 theorem names_nodup (e a b : Nat) : ((nodes e a b).map Node.name).Nodup := by
  rw [names_eq]
  have hpf := pairs_fixed .front (List.range (e+2))
  have hbf := pairs_fixed .beta (List.range b)
  have hpb := pairs_disjoint .front .beta (List.range (e+2)) (List.range b) (by decide)
  have hpe := pairs_exp .front (List.range (e+2)) a (by decide)
  have hbe := pairs_exp .beta (List.range b) a (by decide)
  have hec : List.Disjoint (expNames a) coreNames := by
    intro x hx hy
    rcases exp_mem a x hx with rfl|rfl|⟨i,r,rfl⟩
    · change "exp"∈fixed.take 10 at hy; contradiction
    · change "expWR"∈fixed.take 10 at hy; contradiction
    · exact indexed_not_fixed _ _ _ (core_fixed _ hy)
  have het : List.Disjoint (expNames a) tailNames := by
    intro x hx hy
    rcases exp_mem a x hx with rfl|rfl|⟨i,r,rfl⟩
    · change "exp"∈fixed.drop 12 at hy; contradiction
    · change "expWR"∈fixed.drop 12 at hy; contradiction
    · exact indexed_not_fixed _ _ _ (tail_fixed _ hy)
  have hc : coreNames.Nodup := by decide
  have ht : tailNames.Nodup := by decide
  have hct : List.Disjoint coreNames tailNames := by
    simp [coreNames,tailNames,fixed,List.disjoint_left]
  have hpC : List.Disjoint (pairs .front (List.range (e+2))) coreNames :=
    fun _ hx hy => hpf hx (core_fixed _ hy)
  have hbC : List.Disjoint (pairs .beta (List.range b)) coreNames :=
    fun _ hx hy => hbf hx (core_fixed _ hy)
  have hpT : List.Disjoint (pairs .front (List.range (e+2))) tailNames :=
    fun _ hx hy => hpf hx (tail_fixed _ hy)
  have hbT : List.Disjoint (pairs .beta (List.range b)) tailNames :=
    fun _ hx hy => hbf hx (tail_fixed _ hy)
  simp only [List.nodup_append',pairs_nodup _ _ List.nodup_range,hc,ht,exp_nodup,
    true_and,List.disjoint_append_left ]
  exact ⟨⟨⟨hpC,⟨hpb,hbC.symm⟩⟩,⟨⟨hpe,hec.symm⟩,hbe⟩⟩,⟨⟨⟨hpT,hct⟩,hbT⟩,het⟩⟩

/-- When a node list has no duplicate names, `address ns z.name` points back to
`z` itself. -/
theorem address_get (ns : List Node) (hn : (ns.map Node.name).Nodup)
    (z : Node) (hz : z∈ns) : ns[address ns z.name]?=some z := by
  induction ns with
  | nil => simp at hz
  | cons v ns ih =>
    rcases List.mem_cons.mp hz with rfl|hz
    · simp [address]
    · have hh := List.nodup_cons.mp hn
      have hne : v.name≠z.name := by
        intro he
        exact hh.1 (he ▸ List.mem_map.mpr ⟨z,hz,rfl⟩)
      have ht := ih hh.2 hz
      simpa [address,hne] using ht

/-- Shorthand for resolving state name `n` inside `nodes e a b`. -/
def addr (e a b : Nat) (n : String) : Nat := address (nodes e a b) n

/-- Every node in `nodes e a b` resolves to a valid in-bounds row index in
`program e a b`. -/
theorem named_range (e a b : Nat) (z : Node) (hz : z∈nodes e a b) :
    addr e a b z.name<(program e a b).length := by
  have h := (List.getElem?_eq_some_iff.mp (address_get _ (names_nodup e a b) z hz)).1
  simpa only [program,List.length_map,addr] using h

/-- Table lookup in `program e a b` at state `addr e a b z.name` and arbitrary
work/query tapes `(W, Q)` returns `z.instruction W.2.1 Q.2.1` with both
successor labels resolved through `addr e a b`. -/
theorem named_lookup (e a b : Nat) (z : Node) (hz : z∈nodes e a b)
    (W Q : PNP.OracleTapeMachine.Tape) :
    PNP.OracleTapeMachine.lookup (program e a b) (addr e a b z.name,W,Q)=
      some (addr e a b (z.instruction W.2.1 Q.2.1).1,
        addr e a b (z.instruction W.2.1 Q.2.1).2.1,
        (z.instruction W.2.1 Q.2.1).2.2) := by
  have hn := address_get _ (names_nodup e a b) z hz
  simp only [PNP.OracleTapeMachine.lookup,program,List.getElem?_map,addr,hn,
    Option.map_some,Option.bind_some]
  rcases W with ⟨wl,w,wr⟩
  rcases Q with ⟨ql,q,qr⟩
  cases w with
  | none => cases q with
    | none => rfl
    | some q => cases q <;> rfl
  | some w => cases w <;> cases q with
    | none => rfl
    | some q => cases q <;> rfl

/-- The entry state `"prefix0"` always occupies row `0` of `program e a b`,
matching `PNP.OracleTapeMachine.initial`. -/
 theorem entry (e a b : Nat) : addr e a b "prefix0"=0 := by
  unfold addr address nodes emit
  simp only [List.length_append,List.length_cons,List.length_nil,List.length_replicate]
  rw [show 1+e+1=(e+1)+1 by omega,List.range_succ_eq_map]
  rfl

/-- For each in-range position `i < xs.length`, the bit-writing emitter node
for `xs[i]` belongs to `emit name xs out`. -/
theorem emit_write_mem (name : String) (xs : Word) (out : String) (i : Nat) (hi : i<xs.length) :
    jump (name++toString i) (name++toString i++"R")
      (if xs[i]?.getD false then 10 else 9)∈emit name xs out := by
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_range.mpr hi,?_⟩
  exact List.mem_cons_self

/-- For each in-range position `i < xs.length`, the companion query-head
right-move node belongs to `emit name xs out`. -/
theorem emit_move_mem (name : String) (xs : Word) (out : String) (i : Nat) (hi : i<xs.length) :
    jump (name++toString i++"R")
      (if i+1=xs.length then out else name++toString (i+1)) 7∈emit name xs out := by
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_range.mpr hi,?_⟩
  exact List.mem_cons_of_mem _ List.mem_cons_self

/-- For `0 < i < a`, both nodes of the `i`-th `"exp"` emitter pair belong to
`nodes e a b`. The `i = 0` write/move pair is handled separately by `"exp"` and
`"exp0R"`. -/
theorem exponent_pair_mem (e a b i : Nat) (hpos : 0<i) (hi : i<a) (z : Node)
    (hz : z∈[jump ("exp"++toString i) ("exp"++toString i++"R") 10,
      jump ("exp"++toString i++"R")
        (if i+1=a then "expWR" else "exp"++toString (i+1)) 7]) :
    z∈nodes e a b := by
  have hm : z∈(List.range (a-1)).flatMap (fun j =>
      let i := j+1
      let n := "exp"++toString i
      [jump n (n++"R") 10,
       jump (n++"R") (if i+1=a then "expWR" else "exp"++toString (i+1)) 7]) := by
    apply List.mem_flatMap.mpr
    refine ⟨i-1,List.mem_range.mpr (by omega),?_⟩
    simpa only [show i-1+1=i by omega] using hz
  simp only [nodes,show a≠0 by omega,↓reduceIte,List.mem_append,hm,or_true,true_or]

end PNP.OneQueryTableFacts
