/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Data.ZMod.Basic
import PNP.DeterministicQueryLiftingCore

/-!
# Critical Block Sensitivity of Total Search Problems

This module sets up the complexity measure at the heart of Mika Göös and Toniann Pitassi,
*"Communication Lower Bounds via Critical Block Sensitivity"*, *SIAM Journal on Computing*
47(5):1778–1806 (2018), `doi:10.1137/16m1082007` (conference version: *STOC 2014*,
pp. 847–856, `doi:10.1145/2591796.2591838`). The measure itself is due to Huynh and Nordström
(*STOC 2012*).

## Definitions

A search problem on `n` bits is a relation `R : Assignment n → O → Prop`; it is *total* when
every input has a feasible solution. An input `x` is *critical* when it has exactly one feasible
solution. For a function `f` that solves `R` (that is, `R x (f x)` for every `x`), the block
sensitivity `bs(f, x)` is the largest number of pairwise disjoint blocks `B₁, …, B_k` of
coordinates with `f (x ⊕ B_i) ≠ f x` for every `i`. Göös and Pitassi (Definition 1) set

`cbs(R) = min_{f solving R} max_{x critical} bs(f, x)`.

Here the statement `cbs(R) ≥ k` is the proposition `CbsGe R k`: every solver `f` has a critical
input with `k` disjoint sensitive blocks. The number `cbs R` is the largest `k ≤ n` with
`CbsGe R k`. The minimum over solvers is essential: the blocks may depend on `f`.

## Main results

- `cbsGe_le_dtDepth` and `cbs_le_of_hasRelDTDepth`: critical block sensitivity is a lower bound
  on deterministic decision-tree depth, the remark following Definition 1 in the paper. The proof
  shows that on a critical input the tree must read one variable from each sensitive block.
- `cbsGe_of_strong`: a *strong* witness (a critical input `x` with unique solution `o` such that
  `o` is infeasible after flipping any single block) certifies `cbs ≥ k` for every solver at once.
- `cnfSearch`: the falsified-clause search problem of a CNF, its totality criterion, and a
  sufficient condition for strong witnesses.
- Tseitin search problems on arbitrary multigraphs: totality for odd total charge
  (`tseitin_total`), the exact parity effect of flipping a block of edges (`vparity_flipBlock`),
  and the general strong-witness theorem `tseitin_cbsGe_of_odd_blocks`, which covers the
  "move the violation along disjoint paths" argument.
- Exact values on explicit families: `cbs` of the Tseitin problem on the `k`-edge star and on the
  `k`-edge dipole (two vertices joined by `k` parallel edges) equals the number of variables `k`
  (`tseitinStar_cbs`, `tseitinDipole_cbs`), and `cbs` of the pebbling problem on the fan-in-`k`
  DAG equals the number of variables `k + 1` (`pebFan_cbs`).

## Scope

The κ-routable lower bound `cbs(S(Tse_G)) = Ω(κ)` for bounded-degree graphs (Theorem 3 of the
paper) and the `Θ(√n)` pyramid-type pebbling bound (Theorem 4) are not formalized here. The
explicit families above have unbounded degree or fan-in; for them the critical block sensitivity
is as large as possible (equal to the number of variables), which is what the communication
lower bounds of the companion modules consume.
-/

namespace PNP.CriticalBlockSensitivityCore

open Finset
open PNP.FiniteSearch (Assignment)
open PNP.DeterministicQueryLiftingCore (QueryDT dtDepth dtSolvesRel HasRelDTDepth)

/-! ## Blocks, critical inputs, and solvers -/

section Basic

variable {n : ℕ} {O : Type}

/-- Flip the bits of `x` on the coordinates of the block `B` (the input `x^B` of the paper). -/
def flipBlock (x : Assignment n) (B : Finset (Fin n)) : Assignment n :=
  fun i => if i ∈ B then !x i else x i

/-- Flipping the empty block changes nothing. -/
@[simp] theorem flipBlock_empty (x : Assignment n) : flipBlock x ∅ = x := by
  funext i
  simp [flipBlock]

/-- Outside the block, `flipBlock` leaves bits unchanged. -/
theorem flipBlock_of_not_mem {x : Assignment n} {B : Finset (Fin n)} {i : Fin n}
    (h : i ∉ B) : flipBlock x B i = x i := by
  simp [flipBlock, h]

/-- Inside the block, `flipBlock` negates the bit. -/
theorem flipBlock_of_mem {x : Assignment n} {B : Finset (Fin n)} {i : Fin n}
    (h : i ∈ B) : flipBlock x B i = !x i := by
  simp [flipBlock, h]

/-- A search problem is total when every input has at least one feasible solution. -/
def IsTotal (R : Assignment n → O → Prop) : Prop :=
  ∀ x, ∃ o, R x o

/-- An input is critical when it has exactly one feasible solution. -/
def IsCritical (R : Assignment n → O → Prop) (x : Assignment n) : Prop :=
  ∃ o, R x o ∧ ∀ o', R x o' → o' = o

/-- A function `f` solves `R` when it always returns a feasible solution. -/
def Solves (R : Assignment n → O → Prop) (f : Assignment n → O) : Prop :=
  ∀ x, R x (f x)

/-- A family of `k` blocks is pairwise disjoint. -/
def BlocksDisjoint {k : ℕ} (B : Fin k → Finset (Fin n)) : Prop :=
  ∀ i j, i ≠ j → Disjoint (B i) (B j)

/-- `bs(f, x) ≥ k`: there are `k` pairwise disjoint blocks, each of which changes the value of
`f` when flipped at `x`. -/
def HasSensitiveBlocks (f : Assignment n → O) (x : Assignment n) (k : ℕ) : Prop :=
  ∃ B : Fin k → Finset (Fin n), BlocksDisjoint B ∧ ∀ i, f (flipBlock x (B i)) ≠ f x

/-- `cbs(R) ≥ k` in the sense of Göös–Pitassi Definition 1: every function solving `R` has a
critical input with `k` pairwise disjoint sensitive blocks. -/
def CbsGe (R : Assignment n → O → Prop) (k : ℕ) : Prop :=
  ∀ f, Solves R f → ∃ x, IsCritical R x ∧ HasSensitiveBlocks f x k

/-- The critical block sensitivity `cbs(R)`: the largest `k ≤ n` with `CbsGe R k`. -/
noncomputable def cbs (R : Assignment n → O → Prop) : ℕ := by
  classical
  exact Nat.findGreatest (fun k => CbsGe R k) n

/-- Sensitive blocks for `f` at `x` are nonempty. -/
theorem sensitive_block_nonempty {f : Assignment n → O} {x : Assignment n}
    {B : Finset (Fin n)} (h : f (flipBlock x B) ≠ f x) : B.Nonempty := by
  rcases B.eq_empty_or_nonempty with hB | hB
  · subst hB
    simp at h
  · exact hB

/-- At most `n` pairwise disjoint sensitive blocks fit into `n` coordinates. -/
theorem HasSensitiveBlocks.le {f : Assignment n → O} {x : Assignment n} {k : ℕ}
    (h : HasSensitiveBlocks f x k) : k ≤ n := by
  obtain ⟨B, hdisj, hsens⟩ := h
  have hne : ∀ i, (B i).Nonempty := fun i => sensitive_block_nonempty (hsens i)
  choose g hg using hne
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj i j hne) (hg i) (hij ▸ hg j)
  simpa using Fintype.card_le_of_injective g hinj

/-- Sensitive blocks can be discarded: `bs(f, x) ≥ k` implies `bs(f, x) ≥ k'` for `k' ≤ k`. -/
theorem HasSensitiveBlocks.mono {f : Assignment n → O} {x : Assignment n} {k k' : ℕ}
    (h : HasSensitiveBlocks f x k) (hk : k' ≤ k) : HasSensitiveBlocks f x k' := by
  obtain ⟨B, hdisj, hsens⟩ := h
  refine ⟨fun i => B (Fin.castLE hk i), fun i j hij => hdisj _ _ ?_, fun i => hsens _⟩
  intro heq
  exact hij (Fin.castLE_injective hk heq)

/-- `CbsGe` is downward closed. -/
theorem CbsGe.mono {R : Assignment n → O → Prop} {k k' : ℕ} (h : CbsGe R k) (hk : k' ≤ k) :
    CbsGe R k' := by
  intro f hf
  obtain ⟨x, hx, hb⟩ := h f hf
  exact ⟨x, hx, hb.mono hk⟩

/-- A total search problem has a solving function. -/
theorem exists_solver {R : Assignment n → O → Prop} (hR : IsTotal R) : ∃ f, Solves R f := by
  choose f hf using hR
  exact ⟨f, hf⟩

/-- For total problems, `CbsGe R k` forces `k ≤ n`. -/
theorem CbsGe.le_n {R : Assignment n → O → Prop} {k : ℕ} (hR : IsTotal R) (h : CbsGe R k) :
    k ≤ n := by
  obtain ⟨f, hf⟩ := exists_solver hR
  obtain ⟨x, -, hb⟩ := h f hf
  exact hb.le

/-- The defining property of `cbs`: any certified lower bound is at most `cbs R`. -/
theorem le_cbs {R : Assignment n → O → Prop} {k : ℕ} (hR : IsTotal R) (h : CbsGe R k) :
    k ≤ cbs R := by
  classical
  unfold cbs
  exact Nat.le_findGreatest (h.le_n hR) h

/-- `cbs R` never exceeds the number of variables. -/
theorem cbs_le_n (R : Assignment n → O → Prop) : cbs R ≤ n := by
  classical
  unfold cbs
  exact Nat.findGreatest_le n

/-- Either `cbs R = 0` or `cbs R` is itself certified by `CbsGe`. -/
theorem cbs_spec (R : Assignment n → O → Prop) : cbs R = 0 ∨ CbsGe R (cbs R) := by
  classical
  by_cases h0 : cbs R = 0
  · exact Or.inl h0
  · right
    have hdef : Nat.findGreatest (fun k => CbsGe R k) n = cbs R := by
      unfold cbs
      rfl
    exact Nat.findGreatest_of_ne_zero hdef h0

end Basic

/-! ## Critical block sensitivity lower-bounds decision-tree depth -/

section DecisionTrees

variable {n : ℕ} {α : Type}

/-- The set of coordinates that the decision tree `t` reads on input `x`. -/
def queried : QueryDT n α → Assignment n → Finset (Fin n)
  | .leaf _, _ => ∅
  | .branch q k, x => insert q (queried (k (x q)) x)

/-- A decision tree reads at most `dtDepth t` coordinates on any input. -/
theorem card_queried_le : ∀ (t : QueryDT n α) (x : Assignment n),
    (queried t x).card ≤ dtDepth t
  | .leaf _, _ => by simp [queried, dtDepth]
  | .branch q k, x => by
      have ih := card_queried_le (k (x q)) x
      have hmax : dtDepth (k (x q)) ≤ max (dtDepth (k false)) (dtDepth (k true)) := by
        cases x q
        · exact Nat.le_max_left _ _
        · exact Nat.le_max_right _ _
      calc (queried (.branch q k) x).card
          = (insert q (queried (k (x q)) x)).card := rfl
        _ ≤ (queried (k (x q)) x).card + 1 := Finset.card_insert_le _ _
        _ ≤ max (dtDepth (k false)) (dtDepth (k true)) + 1 := by omega
        _ = dtDepth (.branch q k) := rfl

/-- Two inputs that agree on the coordinates read by `t` on `x` get the same output. -/
theorem eval_eq_of_agree : ∀ (t : QueryDT n α) (x y : Assignment n),
    (∀ i ∈ queried t x, y i = x i) → t.eval y = t.eval x
  | .leaf _, _, _, _ => rfl
  | .branch q k, x, y, h => by
      have hq : y q = x q := h q (Finset.mem_insert_self _ _)
      have hrest : ∀ i ∈ queried (k (x q)) x, y i = x i :=
        fun i hi => h i (Finset.mem_insert_of_mem hi)
      show (k (y q)).eval y = (k (x q)).eval x
      rw [hq]
      exact eval_eq_of_agree (k (x q)) x y hrest

/-- A sensitive block must contain a coordinate that the tree reads. -/
theorem sensitive_block_meets_queried (t : QueryDT n α) (x : Assignment n)
    (B : Finset (Fin n)) (h : t.eval (flipBlock x B) ≠ t.eval x) :
    ∃ i ∈ B, i ∈ queried t x := by
  by_contra hcon
  push Not at hcon
  apply h
  apply eval_eq_of_agree
  intro i hi
  by_cases hiB : i ∈ B
  · exact absurd hi (hcon i hiB)
  · exact flipBlock_of_not_mem hiB

/-- **Critical block sensitivity lower-bounds decision-tree depth.** If `cbs(R) ≥ k` and the
decision tree `t` solves `R`, then `t` has depth at least `k`. -/
theorem cbsGe_le_dtDepth {R : Assignment n → α → Prop} {k : ℕ} (hk : CbsGe R k)
    (t : QueryDT n α) (ht : dtSolvesRel t R) : k ≤ dtDepth t := by
  obtain ⟨x, -, B, hdisj, hsens⟩ := hk (fun z => t.eval z) ht
  have hmeet : ∀ i, ∃ j ∈ B i, j ∈ queried t x :=
    fun i => sensitive_block_meets_queried t x (B i) (hsens i)
  choose g hgB hgQ using hmeet
  have hinj : Set.InjOn g (Finset.univ : Finset (Fin k)) := by
    intro i _ j _ hij
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj i j hne) (hgB i) (hij ▸ hgB j)
  have hcard := Finset.card_le_card_of_injOn g (fun i _ => hgQ i) hinj
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard.trans (card_queried_le t x)

/-- `cbs(R) ≤ D^{dt}(R)`: the numeric form of `cbsGe_le_dtDepth`. -/
theorem cbs_le_of_hasRelDTDepth {R : Assignment n → α → Prop} {d : ℕ}
    (h : HasRelDTDepth R d) : cbs R ≤ d := by
  obtain ⟨t, htd, hts⟩ := h
  rcases cbs_spec R with h0 | hc
  · omega
  · exact (cbsGe_le_dtDepth hc t hts).trans htd

end DecisionTrees

/-! ## Strong witnesses -/

section Strong

variable {n : ℕ} {O : Type}

/-- A strong critical-block witness of size `k` at `x`: `x` has a unique solution `o`, and `o`
becomes infeasible after flipping any one of `k` pairwise disjoint blocks. -/
def StrongCriticalBlocks (R : Assignment n → O → Prop) (x : Assignment n) (k : ℕ) : Prop :=
  ∃ o, R x o ∧ (∀ o', R x o' → o' = o) ∧
    ∃ B : Fin k → Finset (Fin n), BlocksDisjoint B ∧ ∀ i, ¬ R (flipBlock x (B i)) o

/-- A strong witness certifies `cbs(R) ≥ k` simultaneously for every solver. -/
theorem cbsGe_of_strong {R : Assignment n → O → Prop} {x : Assignment n} {k : ℕ}
    (h : StrongCriticalBlocks R x k) : CbsGe R k := by
  obtain ⟨o, hxo, huniq, B, hdisj, hbad⟩ := h
  intro f hf
  refine ⟨x, ⟨o, hxo, huniq⟩, B, hdisj, fun i heq => ?_⟩
  have hfx : f x = o := huniq _ (hf x)
  have hfi := hf (flipBlock x (B i))
  rw [heq, hfx] at hfi
  exact hbad i hfi

/-- Singleton blocks `{i}` indexed by an injective map are pairwise disjoint. -/
theorem blocksDisjoint_singleton {k : ℕ} (g : Fin k → Fin n) (hg : Function.Injective g) :
    BlocksDisjoint (fun i => ({g i} : Finset (Fin n))) := by
  intro i j hij
  simp only [Finset.disjoint_singleton_left, Finset.mem_singleton]
  exact fun h => hij (hg h)

/-- Flipping the singleton block `{i}` negates exactly bit `i`. -/
theorem flipBlock_singleton (x : Assignment n) (i j : Fin n) :
    flipBlock x {i} j = if j = i then !x j else x j := by
  simp [flipBlock]

end Strong

/-! ## CNF search problems -/

section CNF

variable {n : ℕ}

/-- A literal over `n` variables: the variable index and the polarity that makes it true. -/
abbrev Lit (n : ℕ) := Fin n × Bool

/-- A clause is falsified by `x` when every literal is false under `x`. -/
def ClauseFalsified (x : Assignment n) (C : List (Lit n)) : Prop :=
  ∀ l ∈ C, x l.1 ≠ l.2

/-- The falsified-clause search problem `Search(F)`: output the index of a clause of `F`
falsified by the input. -/
def cnfSearch (F : List (List (Lit n))) : Assignment n → Fin F.length → Prop :=
  fun x j => ClauseFalsified x (F.get j)

/-- `Search(F)` is total exactly when `F` is unsatisfiable. -/
theorem cnfSearch_total_iff (F : List (List (Lit n))) :
    IsTotal (cnfSearch F) ↔ ∀ x : Assignment n, ∃ C ∈ F, ClauseFalsified x C := by
  constructor
  · intro h x
    obtain ⟨j, hj⟩ := h x
    exact ⟨F.get j, List.get_mem F j, hj⟩
  · intro h x
    obtain ⟨C, hC, hfal⟩ := h x
    obtain ⟨j, hj⟩ := List.get_of_mem hC
    refine ⟨j, ?_⟩
    show ClauseFalsified x (F.get j)
    rw [hj]
    exact hfal

/-- Strong witnesses for CNF search: if `x` falsifies exactly the clause with index `j`, and
flipping each of `k` disjoint blocks satisfies that clause, then `cbs(Search(F)) ≥ k`. -/
theorem cbsGe_cnfSearch_of_unique (F : List (List (Lit n))) (x : Assignment n)
    (j : Fin F.length) (hj : ClauseFalsified x (F.get j))
    (huniq : ∀ j', ClauseFalsified x (F.get j') → j' = j) {k : ℕ}
    (B : Fin k → Finset (Fin n)) (hdisj : BlocksDisjoint B)
    (hsat : ∀ i, ¬ ClauseFalsified (flipBlock x (B i)) (F.get j)) :
    CbsGe (cnfSearch F) k :=
  cbsGe_of_strong ⟨j, hj, huniq, B, hdisj, hsat⟩

end CNF

/-! ## Tseitin search problems -/

section Tseitin

/-- A charged multigraph with vertex type `V` and `n` edges, each with two distinct endpoints.
The Boolean `charge v` is the parity that the edges at `v` must have. -/
structure TseitinGraph (V : Type) (n : ℕ) where
  -- First endpoint of each edge.
  src : Fin n → V
  -- Second endpoint of each edge.
  dst : Fin n → V
  -- Edges are not loops.
  src_ne_dst : ∀ e, src e ≠ dst e
  -- Required parity at each vertex.
  charge : V → Bool

namespace TseitinGraph

variable {V : Type} [DecidableEq V] {n : ℕ} (G : TseitinGraph V n)

/-- The edges incident to `v`. -/
def incident (v : V) : Finset (Fin n) :=
  Finset.univ.filter (fun e => G.src e = v ∨ G.dst e = v)

/-- A Boolean as an element of `ZMod 2`. -/
def bit (b : Bool) : ZMod 2 := if b then 1 else 0

/-- The parity of the edge values at `v`. -/
def vparity (x : Assignment n) (v : V) : ZMod 2 :=
  ∑ e ∈ G.incident v, bit (x e)

/-- The Tseitin constraint at `v` is violated by `x`. -/
def Violated (x : Assignment n) (v : V) : Prop :=
  G.vparity x v ≠ bit (G.charge v)

/-- The Tseitin search problem `S(Tse_G)`: find a vertex whose parity constraint is violated. -/
def tseitinSearch : Assignment n → V → Prop :=
  fun x v => G.Violated x v

/-- The number of edges of a block `B` at `v`, modulo `2`. -/
def blockDeg (B : Finset (Fin n)) (v : V) : ZMod 2 :=
  ∑ e ∈ G.incident v, bit (decide (e ∈ B))

/-- Each edge contributes twice to the total vertex parity. -/
theorem sum_vparity_eq_zero [Fintype V] (x : Assignment n) : ∑ v, G.vparity x v = 0 := by
  classical
  have hrw : ∀ v, G.vparity x v =
      ∑ e, ((if G.src e = v then bit (x e) else 0) + (if G.dst e = v then bit (x e) else 0)) := by
    intro v
    unfold vparity incident
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    by_cases hs : G.src e = v
    · have hd : G.dst e ≠ v := fun hd => G.src_ne_dst e (hs.trans hd.symm)
      simp [hs, hd]
    · by_cases hd : G.dst e = v
      · simp [hs, hd]
      · simp [hs, hd]
  simp_rw [hrw]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun e _ => ?_)
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ]
  unfold bit
  cases x e <;> decide

/-- **Totality of Tseitin search.** If the total charge is odd, every input violates some
constraint. -/
theorem tseitin_total [Fintype V] (hodd : ∑ v, bit (G.charge v) = 1) : IsTotal G.tseitinSearch := by
  intro x
  by_contra hcon
  push Not at hcon
  have hall : ∀ v, G.vparity x v = bit (G.charge v) := by
    intro v
    by_contra hv
    exact hcon v hv
  have h1 : ∑ v, G.vparity x v = 1 := by
    rw [Finset.sum_congr rfl (fun v _ => hall v)]
    exact hodd
  rw [G.sum_vparity_eq_zero x] at h1
  exact absurd h1 (by decide)

/-- **Flipping a block of edges.** The parity at `v` changes by the number of block edges
at `v`, modulo `2`. -/
theorem vparity_flipBlock (x : Assignment n) (B : Finset (Fin n)) (v : V) :
    G.vparity (flipBlock x B) v = G.vparity x v + G.blockDeg B v := by
  unfold vparity blockDeg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  unfold flipBlock bit
  by_cases he : e ∈ B
  · cases x e
    · simp [he]
    · simp [he]
      decide
  · simp [he]

/-- If an odd number of block edges meet `v`, flipping the block toggles whether the constraint
at `v` is violated. -/
theorem violated_flipBlock_iff_of_odd (x : Assignment n) (B : Finset (Fin n)) (v : V)
    (hB : G.blockDeg B v = 1) : G.Violated (flipBlock x B) v ↔ ¬ G.Violated x v := by
  unfold Violated
  rw [G.vparity_flipBlock x B v, hB]
  generalize G.vparity x v = p
  generalize bit (G.charge v) = c
  revert p c
  decide

/-- **Strong Tseitin witnesses.** Suppose `x` violates exactly the constraint at `v₀`, and each
of `k` pairwise disjoint edge blocks meets `v₀` in an odd number of edges (for example, edge
disjoint simple paths starting at `v₀`: flipping such a path moves the violation to its other
end). Then `cbs(S(Tse_G)) ≥ k`. -/
theorem tseitin_cbsGe_of_odd_blocks (x : Assignment n) (v₀ : V) (hv₀ : G.Violated x v₀)
    (huniq : ∀ v, G.Violated x v → v = v₀) {k : ℕ} (B : Fin k → Finset (Fin n))
    (hdisj : BlocksDisjoint B) (hodd : ∀ i, G.blockDeg (B i) v₀ = 1) :
    CbsGe G.tseitinSearch k := by
  refine cbsGe_of_strong ⟨v₀, hv₀, huniq, B, hdisj, fun i h => ?_⟩
  exact (G.violated_flipBlock_iff_of_odd x (B i) v₀ (hodd i)).mp h hv₀

end TseitinGraph

/-! ### The star -/

/-- The star with center `none` and leaves `some e`, one edge `e` per leaf. The center carries
charge `1` and every leaf charge `0`. -/
def tseitinStar (k : ℕ) : TseitinGraph (Option (Fin k)) k where
  src := fun _ => none
  dst := fun e => some e
  src_ne_dst := fun _ h => nomatch h
  charge := fun v => v.isNone

/-- Every edge of the star is incident to the center. -/
theorem tseitinStar_incident_none (k : ℕ) :
    (tseitinStar k).incident none = Finset.univ := by
  ext e
  simp [TseitinGraph.incident, tseitinStar]

/-- The only edge at leaf `some j` is `j`. -/
theorem tseitinStar_incident_some (k : ℕ) (j : Fin k) :
    (tseitinStar k).incident (some j) = {j} := by
  ext e
  simp [TseitinGraph.incident, tseitinStar, eq_comm]

/-- The star has odd total charge. -/
theorem tseitinStar_odd (k : ℕ) :
    ∑ v, TseitinGraph.bit ((tseitinStar k).charge v) = 1 := by
  rw [Fintype.sum_option]
  simp [tseitinStar, TseitinGraph.bit]

/-- The all-zero input violates exactly the center of the star. -/
theorem tseitinStar_zero_violated_iff (k : ℕ) (v : Option (Fin k)) :
    (tseitinStar k).Violated (fun _ => false) v ↔ v = none := by
  cases v with
  | none =>
      simp [TseitinGraph.Violated, TseitinGraph.vparity, TseitinGraph.bit, tseitinStar]
  | some j =>
      simp [TseitinGraph.Violated, TseitinGraph.vparity, TseitinGraph.bit, tseitinStar]

/-- `cbs(S(Tse_star)) ≥ k` on the `k`-edge star: flip one leaf edge at a time. -/
theorem tseitinStar_cbsGe (k : ℕ) : CbsGe (tseitinStar k).tseitinSearch k := by
  refine (tseitinStar k).tseitin_cbsGe_of_odd_blocks (fun _ => false) none
    ((tseitinStar_zero_violated_iff k none).mpr rfl)
    (fun v hv => (tseitinStar_zero_violated_iff k v).mp hv)
    (fun i => ({i} : Finset (Fin k))) (blocksDisjoint_singleton id Function.injective_id)
    (fun i => ?_)
  unfold TseitinGraph.blockDeg
  rw [tseitinStar_incident_none, Finset.sum_eq_single i]
  · simp [TseitinGraph.bit]
  · intro b _ hb
    simp [TseitinGraph.bit, hb]
  · simp

/-- **Exact value on the star.** The Tseitin problem on the `k`-edge star has critical block
sensitivity exactly `k`, the number of variables. -/
theorem tseitinStar_cbs (k : ℕ) : cbs (tseitinStar k).tseitinSearch = k :=
  le_antisymm (cbs_le_n _)
    (le_cbs ((tseitinStar k).tseitin_total (tseitinStar_odd k)) (tseitinStar_cbsGe k))

/-! ### The dipole -/

/-- The dipole: vertices `false` and `true` joined by `k` parallel edges, with charge `1` at
`false` and `0` at `true`. Its Tseitin formula is the parity contradiction
`x₁ ⊕ ⋯ ⊕ x_k = 1 ∧ x₁ ⊕ ⋯ ⊕ x_k = 0`. -/
def tseitinDipole (k : ℕ) : TseitinGraph Bool k where
  src := fun _ => false
  dst := fun _ => true
  src_ne_dst := fun _ h => nomatch h
  charge := fun v => !v

/-- Every edge of the dipole is incident to both vertices. -/
theorem tseitinDipole_incident (k : ℕ) (v : Bool) :
    (tseitinDipole k).incident v = Finset.univ := by
  ext e
  cases v <;> simp [TseitinGraph.incident, tseitinDipole]

/-- In `ZMod 2`, being nonzero is the same as being `1`. -/
theorem zmod2_ne_zero_iff : ∀ p : ZMod 2, p ≠ 0 ↔ p = 1 := by
  decide

/-- The parity of all `k` bits, as an element of `ZMod 2`. -/
def totalParity {k : ℕ} (x : Assignment k) : ZMod 2 :=
  ∑ e, TseitinGraph.bit (x e)

/-- On the dipole, the violated vertex is determined by the total parity: vertex `true` is
violated exactly when the parity is `1`, and vertex `false` exactly when it is `0`. -/
theorem tseitinDipole_violated_iff (k : ℕ) (x : Assignment k) (v : Bool) :
    (tseitinDipole k).Violated x v ↔ (v = true ↔ totalParity x = 1) := by
  unfold TseitinGraph.Violated TseitinGraph.vparity
  rw [tseitinDipole_incident]
  change totalParity x ≠ _ ↔ _
  generalize totalParity x = p
  revert p
  cases v
  · simp [tseitinDipole, TseitinGraph.bit]
  · simp only [tseitinDipole, TseitinGraph.bit]
    simpa using zmod2_ne_zero_iff

/-- The dipole has odd total charge. -/
theorem tseitinDipole_odd (k : ℕ) :
    ∑ v, TseitinGraph.bit ((tseitinDipole k).charge v) = 1 := by
  simp [tseitinDipole, TseitinGraph.bit]

/-- Every input of the dipole problem is critical: exactly one vertex is violated. -/
theorem tseitinDipole_critical (k : ℕ) (x : Assignment k) :
    IsCritical (tseitinDipole k).tseitinSearch x := by
  refine ⟨decide (totalParity x = 1), ?_, ?_⟩
  · show (tseitinDipole k).Violated x _
    rw [tseitinDipole_violated_iff]
    simp
  · intro v hv
    have := (tseitinDipole_violated_iff k x v).mp hv
    cases v <;> simp_all

/-- `cbs(S(Tse_dipole)) ≥ k`: flipping any single edge moves the violation. -/
theorem tseitinDipole_cbsGe (k : ℕ) : CbsGe (tseitinDipole k).tseitinSearch k := by
  obtain ⟨o, ho, huniq⟩ := tseitinDipole_critical k (fun _ => false)
  refine (tseitinDipole k).tseitin_cbsGe_of_odd_blocks (fun _ => false) o ho huniq
    (fun i => ({i} : Finset (Fin k))) (blocksDisjoint_singleton id Function.injective_id)
    (fun i => ?_)
  unfold TseitinGraph.blockDeg
  rw [tseitinDipole_incident, Finset.sum_eq_single i]
  · simp [TseitinGraph.bit]
  · intro b _ hb
    simp [TseitinGraph.bit, hb]
  · simp

/-- **Exact value on the dipole.** The Tseitin problem on the `k`-edge dipole has critical block
sensitivity exactly `k`. -/
theorem tseitinDipole_cbs (k : ℕ) : cbs (tseitinDipole k).tseitinSearch = k :=
  le_antisymm (cbs_le_n _)
    (le_cbs ((tseitinDipole k).tseitin_total (tseitinDipole_odd k)) (tseitinDipole_cbsGe k))

end Tseitin

/-! ## Pebbling search problems -/

section Pebbling

/-- The pebbling search problem of a DAG on vertices `Fin m` (one variable per vertex) with
sink `t` and predecessor sets `preds v`. The answer `none` names the sink axiom `¬x_t`; the answer
`some v` names the axiom `(⋀_{u ∈ preds v} x_u) → x_v`, which is a source axiom `x_v` when
`preds v = ∅`. A feasible answer is a falsified axiom. -/
def pebSearch {m : ℕ} (preds : Fin m → Finset (Fin m)) (t : Fin m) :
    Assignment m → Option (Fin m) → Prop
  | x, none => x t = true
  | x, some v => (∀ u ∈ preds v, x u = true) ∧ x v = false

/-- **Totality of pebbling search.** If every predecessor of `v` precedes `v`, then every input
falsifies some axiom: either the sink axiom, or the axiom of the first false vertex. -/
theorem pebSearch_total {m : ℕ} (preds : Fin m → Finset (Fin m)) (t : Fin m)
    (htopo : ∀ v, ∀ u ∈ preds v, u < v) : IsTotal (pebSearch preds t) := by
  classical
  intro x
  by_cases ht : x t = true
  · exact ⟨none, ht⟩
  · have hne : (Finset.univ.filter (fun v => x v = false)).Nonempty :=
      ⟨t, by simpa using ht⟩
    set v := (Finset.univ.filter (fun v => x v = false)).min' hne with hv
    have hvmem := Finset.min'_mem _ hne
    rw [← hv] at hvmem
    refine ⟨some v, fun u hu => ?_, by simpa using hvmem⟩
    by_contra hxu
    have hu' : u ∈ Finset.univ.filter (fun v => x v = false) := by simpa using hxu
    have hle := Finset.min'_le _ u hu'
    rw [← hv] at hle
    exact absurd (htopo v u hu) (not_lt.mpr hle)

/-- The fan-in-`k` DAG on `Fin (k + 1)`: sources `0, …, k - 1` all feed the sink `k`. -/
def pebFanPreds (k : ℕ) (v : Fin (k + 1)) : Finset (Fin (k + 1)) :=
  if v = Fin.last k then Finset.univ.erase (Fin.last k) else ∅

/-- The fan-in DAG is topologically ordered. -/
theorem pebFanPreds_topo (k : ℕ) : ∀ v, ∀ u ∈ pebFanPreds k v, u < v := by
  intro v u hu
  unfold pebFanPreds at hu
  split_ifs at hu with hv
  · subst hv
    exact lt_of_le_of_ne (Fin.le_last u) (Finset.ne_of_mem_erase hu)
  · simp at hu

/-- The pebbling search problem of the fan-in-`k` DAG. -/
def pebFan (k : ℕ) : Assignment (k + 1) → Option (Fin (k + 1)) → Prop :=
  pebSearch (pebFanPreds k) (Fin.last k)

/-- The critical input of the fan-in DAG: every source true, the sink false. -/
def pebFanCritical (k : ℕ) : Assignment (k + 1) :=
  fun v => decide (v ≠ Fin.last k)

/-- The critical input falsifies only the sink's implication axiom. -/
theorem pebFan_critical_iff (k : ℕ) (o : Option (Fin (k + 1))) :
    pebFan k (pebFanCritical k) o ↔ o = some (Fin.last k) := by
  cases o with
  | none => simp [pebFan, pebSearch, pebFanCritical]
  | some v =>
      by_cases hv : v = Fin.last k
      · subst hv
        simp [pebFan, pebSearch, pebFanCritical, pebFanPreds, Finset.mem_erase]
      · simp [pebFan, pebSearch, pebFanCritical, hv]

/-- `cbs(S(Peb_fan)) ≥ k + 1`: flipping any single vertex makes the sink axiom satisfied. -/
theorem pebFan_cbsGe (k : ℕ) : CbsGe (pebFan k) (k + 1) := by
  refine cbsGe_of_strong ⟨some (Fin.last k), (pebFan_critical_iff k _).mpr rfl,
    fun o ho => (pebFan_critical_iff k o).mp ho, fun i => ({i} : Finset (Fin (k + 1))),
    blocksDisjoint_singleton id Function.injective_id, fun i h => ?_⟩
  obtain ⟨hpre, hsink⟩ := h
  by_cases hi : i = Fin.last k
  · subst hi
    simp [flipBlock, pebFanCritical] at hsink
  · have hmem : i ∈ pebFanPreds (k) (Fin.last k) := by
      simp [pebFanPreds, hi]
    have := hpre i hmem
    simp [flipBlock, pebFanCritical, hi] at this

/-- **Exact value on the fan-in DAG.** The pebbling problem on the fan-in-`k` DAG has critical
block sensitivity exactly `k + 1`, the number of variables. -/
theorem pebFan_cbs (k : ℕ) : cbs (pebFan k) = k + 1 :=
  le_antisymm (cbs_le_n _)
    (le_cbs (pebSearch_total _ _ (pebFanPreds_topo k)) (pebFan_cbsGe k))

end Pebbling

end PNP.CriticalBlockSensitivityCore
