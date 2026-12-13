/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IdealProofSystemAndValiant
import PNP.WeaklySkewAndABPEquivCore
import PNP.MultDisjointCircuitEquivCore
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# CLV18 Spiked-Cycle & Alternating-Unary-Binary Block Trees (`§2–§3`)

This module establishes the graph-homomorphism polynomial framework, Valiant `p`-projection
preorder, spiked odd-cycle rigidity engine, and repaired `MAT_m` / `MBT_{m, s}` / `MAT^d_m` /
`MBT^d_{m, s}` families for Prasad Chaugule, Nutan Limaye, and Aditya Varre, *"Variants of
Homomorphism Polynomials Complete for Algebraic Complexity Classes"*, *COCOON 2019*
(`doi:10.1007/978-3-030-26176-4_8`) and *ACM ToCT* 13(4) (2021) (`doi:10.1145/3470858`;
full proof in *ECCC TR18-135*, https://eccc.weizmann.ac.il/report/2018/135/):

1. **Valiant `p`-Projections & Class Predicates Over `[CommRing R]` (`Section 1`):**
   - Formalizes `PProjAtom`, `IsPProjection` (`≤_p`), `IsPPolyEquiv` (`≡_p`), `Is*Hard` /
     `Is*Complete`, and preorder transitivity/reflexivity.
2. **Graph Homomorphism Polynomials (`Section 2`):**
   - Formalizes `UGraph`, `DGraph`, `uEdgeVar`, `dEdgeVar`, duplicate-free homomorphism lists,
     Yoneda-natural `PolyFamily R` constructors, and `dirHomPoly_eq_injDirHomPoly`.
3. **Spiked Odd Cycles, Rigidity, & Repaired `MAT` / `MBT` Families (`Section 3`):**
   - Implements Footnote 4 `atLayerSize` (`[CLV18-E8]`) and `repairedCycleLen` (`[CLV18-E1]`),
     proves `bipartite_spikedCycle_rigidity`, and builds `MAT`, `MBT`, `MATd`, and `MBTd`
     (`1 ≤ h`, `[CLV18-E7]`) via `quadVertList` with polynomial vertex bounds.
-/

set_option autoImplicit false

namespace PNP.CLV18SpikedBlockTreeCore

open scoped BigOperators
open PNP.FiniteSearch
open PNP.IdealProofSystem
open PNP.WeaklySkewAndABPEquivCore

/-! ## Section 1: Valiant `p`-Projections & Class Predicates Over `[CommRing R]` -/

/-- Atomic `p`-projection entry: scalar constant `c : R` or input variable `X_i`. -/
inductive PProjAtom (R : Type) (N : Nat) where | const (c : R) | var (i : Fin N) deriving DecidableEq, Repr

/-- Evaluate a `PProjAtom R N` in any commutative `R`-algebra `(S, ι)` at `x : Fin N → S`. -/
def PProjAtom.eval {R S : Type} [CommRing R] [CommRing S] {N : Nat}
    (ι : R →+* S) (x : Fin N → S) : PProjAtom R N → S
  | .const c => ι c
  | .var i => x i

/-- Valiant `p`-projection (`P ≤_p Q`). -/
def IsPProjection (R : Type) [CommRing R] (P Q : PolyFamily R) : Prop :=
  ∃ (m : Nat → Nat) (σ : (n : Nat) → Fin (Q.numVars (m n)) → PProjAtom R (P.numVars n)),
    IsPolyBounded m ∧
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (n : Nat) (x : Fin (P.numVars n) → S),
      Q.evalHom ι (m n) (fun j => (σ n j).eval ι x) = P.evalHom ι n x

/-- Mutual `p`-projection equivalence (`P ≡_p Q`). -/
def IsPPolyEquiv (R : Type) [CommRing R] (P Q : PolyFamily R) : Prop := IsPProjection R P Q ∧ IsPProjection R Q P

/-- Composition of two `IsPolyBounded` functions is `IsPolyBounded`. -/
theorem isPolyBounded_comp {f g : Nat → Nat} (hf : IsPolyBounded f) (hg : IsPolyBounded g) :
    IsPolyBounded (fun n => f (g n)) := by
  obtain ⟨cf, kf, hcf⟩ := hf; obtain ⟨cg, kg, hcg⟩ := hg
  refine ⟨cf * (cg + 2) ^ kf, kg * kf, fun n => ?_⟩
  have h1 : g n + 2 ≤ (cg + 2) * (n + 2) ^ kg := by
    have hp : 1 ≤ (n + 2) ^ kg := Nat.one_le_pow _ _ (by omega); have hgn := hcg n; rw [Nat.add_mul]; omega
  calc f (g n) ≤ cf * (g n + 2) ^ kf := hcf (g n)
    _ ≤ cf * ((cg + 2) * (n + 2) ^ kg) ^ kf := Nat.mul_le_mul_left cf (Nat.pow_le_pow_left h1 kf)
    _ = cf * (cg + 2) ^ kf * (n + 2) ^ (kg * kf) := by rw [Nat.mul_pow, ← Nat.pow_mul]; ring

/-- Reflexivity of `IsPProjection`. -/
theorem IsPProjection.refl (R : Type) [CommRing R] (P : PolyFamily R) : IsPProjection R P P :=
  ⟨id, fun _ j => .var j, ⟨1, 1, fun _ => by simp⟩, fun _ _ _ => rfl⟩

/-- Transitivity of `IsPProjection`. -/
theorem IsPProjection.trans {R : Type} [CommRing R] {P Q T : PolyFamily R}
    (hPQ : IsPProjection R P Q) (hQT : IsPProjection R Q T) : IsPProjection R P T := by
  obtain ⟨m₁, σ₁, hm₁, hev₁⟩ := hPQ; obtain ⟨m₂, σ₂, hm₂, hev₂⟩ := hQT
  refine ⟨fun n => m₂ (m₁ n), fun n j => match σ₂ (m₁ n) j with
    | .const c => .const c | .var k => σ₁ n k, isPolyBounded_comp hm₂ hm₁, fun {S} _ ι n x => ?_⟩
  have hsub : (fun j => (match σ₂ (m₁ n) j with
      | .const c => PProjAtom.const c | .var k => σ₁ n k).eval ι x) =
      fun j => (σ₂ (m₁ n) j).eval ι (fun k => (σ₁ n k).eval ι x) := by
    funext j; rcases h : σ₂ (m₁ n) j with c | k <;> rfl
  rw [hsub, hev₂ ι (m₁ n) (fun k => (σ₁ n k).eval ι x), hev₁ ι n x]

/-! ## Section 2: Graphs, Homomorphism Variants, & Yoneda `PolyFamily` Constructors -/

/-- Finite undirected graph on `numV` vertices (`0 .. numV - 1`). -/
structure UGraph where
  numV : Nat
  edges : List (Fin numV × Fin numV)
  deriving DecidableEq, Repr

/-- Finite directed graph on `numV` vertices (`0 .. numV - 1`). -/
structure DGraph where
  numV : Nat
  edges : List (Fin numV × Fin numV)
  deriving DecidableEq, Repr

/-- Symmetric undirected edge-variable index in `Fin (N * N)` for vertex pair `(a, b)`. -/
def uEdgeVar (N : Nat) (a b : Fin N) : Fin (N * N) :=
  ⟨min a.1 b.1 * N + max a.1 b.1, by
    have ha := a.isLt; have hb := b.isLt
    calc min a.1 b.1 * N + max a.1 b.1 < min a.1 b.1 * N + N := Nat.add_lt_add_left (max_lt ha hb) _
      _ = (min a.1 b.1 + 1) * N := by ring
      _ ≤ N * N := Nat.mul_le_mul_right N (by omega)⟩

/-- Symmetry of `uEdgeVar`. -/
theorem uEdgeVar_symm (N : Nat) (a b : Fin N) : uEdgeVar N a b = uEdgeVar N b a :=
  Fin.ext (by dsimp only [uEdgeVar]; rw [Nat.min_comm, Nat.max_comm])

private theorem div_mod_pair_eq {a b c d N : Nat} (hb : b < N) (hd : d < N) (h : a * N + b = c * N + d) :
    a = c ∧ b = d := by
  have hN : 0 < N := by omega
  have hdiv := congrArg (· / N) h; have hmod := congrArg (· % N) h
  rw [Nat.mul_comm a N, Nat.mul_add_div hN, Nat.div_eq_of_lt hb, Nat.add_zero,
    Nat.mul_comm c N, Nat.mul_add_div hN, Nat.div_eq_of_lt hd, Nat.add_zero] at hdiv
  rw [Nat.mul_comm a N, Nat.mul_add_mod, Nat.mod_eq_of_lt hb,
    Nat.mul_comm c N, Nat.mul_add_mod, Nat.mod_eq_of_lt hd] at hmod
  exact ⟨hdiv, hmod⟩

/-- Exact characterization of `uEdgeVar` equality (`{a, b} = {c, d}`). -/
theorem uEdgeVar_eq_iff (N : Nat) (a b c d : Fin N) :
    uEdgeVar N a b = uEdgeVar N c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := div_mod_pair_eq (max_lt a.isLt b.isLt) (max_lt c.isLt d.isLt) (congrArg Fin.val h)
    rcases Nat.le_total a.1 b.1 with _ | _ <;> rcases Nat.le_total c.1 d.1 with _ | _ <;>
      [left; right; right; left] <;> refine ⟨Fin.ext ?_, Fin.ext ?_⟩ <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [rfl; exact uEdgeVar_symm N a b]

/-- Directed edge-variable index in `Fin (N * N)` for ordered vertex pair `(a, b)`. -/
def dEdgeVar (N : Nat) (a b : Fin N) : Fin (N * N) :=
  ⟨a.1 * N + b.1, by calc a.1 * N + b.1 < a.1 * N + N := Nat.add_lt_add_left b.isLt _
    _ = (a.1 + 1) * N := by ring
    _ ≤ N * N := Nat.mul_le_mul_right N a.isLt⟩

/-- Injectivity of `dEdgeVar`. -/
theorem dEdgeVar_eq_iff (N : Nat) (a b c d : Fin N) : dEdgeVar N a b = dEdgeVar N c d ↔ a = c ∧ b = d :=
  ⟨fun h => let ⟨h1, h2⟩ := div_mod_pair_eq b.isLt d.isLt (congrArg Fin.val h); ⟨Fin.ext h1, Fin.ext h2⟩,
   fun ⟨h1, h2⟩ => by subst h1; subst h2; rfl⟩

/-- Symmetric undirected adjacency check on `H : UGraph`. -/
def UGraph.adj (H : UGraph) (a b : Fin H.numV) : Bool :=
  H.edges.any fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a)

/-- Directed adjacency check on `H : DGraph`. -/
def DGraph.adj (H : DGraph) (a b : Fin H.numV) : Bool := H.edges.any fun e => e.1 == a && e.2 == b

/-- Symmetry of `UGraph.adj`. -/
theorem UGraph.adj_symm (H : UGraph) (a b : Fin H.numV) : H.adj a b = H.adj b a := by
  unfold UGraph.adj; congr 1; funext e; exact Bool.or_comm _ _

/-- Exact membership characterization of `UGraph.adj`. -/
theorem UGraph.adj_eq_true_iff (H : UGraph) (a b : Fin H.numV) :
    H.adj a b = true ↔ (a, b) ∈ H.edges ∨ (b, a) ∈ H.edges := by
  simp only [UGraph.adj, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨⟨_, _⟩, h, hp⟩ => by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [left; right] <;> exact h,
    fun | Or.inl h => ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩ | Or.inr h => ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩⟩

/-- Exact membership characterization of `DGraph.adj`. -/
theorem DGraph.adj_eq_true_iff (H : DGraph) (a b : Fin H.numV) : H.adj a b = true ↔ (a, b) ∈ H.edges := by
  simp only [DGraph.adj, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨⟨_, _⟩, h, rfl, rfl⟩ => h, fun h => ⟨_, h, rfl, rfl⟩⟩

/-- Computable injectivity check on `Fin m → Fin n`. -/
def isInjectiveFinB {m n : Nat} (φ : Fin m → Fin n) : Bool :=
  (List.finRange m).all fun i => (List.finRange m).all fun j => decide (i = j ∨ φ i ≠ φ j)

/-- Exact equivalence `isInjectiveFinB φ = true ↔ Function.Injective φ`. -/
theorem isInjectiveFinB_eq_true_iff {m n : Nat} (φ : Fin m → Fin n) :
    isInjectiveFinB φ = true ↔ Function.Injective φ := by
  unfold isInjectiveFinB; simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
  exact ⟨fun h i j heq => by_contra fun hne => (h i j).resolve_left hne heq,
    fun hinj i j => if h : i = j then Or.inl h else Or.inr fun heq => h (hinj heq)⟩

/-- Computable undirected homomorphism test `G → H`. -/
def isUGraphHomB (G H : UGraph) (φ : Fin G.numV → Fin H.numV) : Bool := G.edges.all fun e => H.adj (φ e.1) (φ e.2)

/-- Computable injective undirected homomorphism test `G → H`. -/
def isInjUGraphHomB (G H : UGraph) (φ : Fin G.numV → Fin H.numV) : Bool := isUGraphHomB G H φ && isInjectiveFinB φ

/-- Computable directed homomorphism test `G → H`. -/
def isDGraphHomB (G H : DGraph) (φ : Fin G.numV → Fin H.numV) : Bool := G.edges.all fun e => H.adj (φ e.1) (φ e.2)

/-- Computable injective directed homomorphism test `G → H`. -/
def isInjDGraphHomB (G H : DGraph) (φ : Fin G.numV → Fin H.numV) : Bool := isDGraphHomB G H φ && isInjectiveFinB φ

/-- Duplicate-free list of all undirected homomorphisms `G → H`. -/
def homList (G H : UGraph) : List (Fin G.numV → Fin H.numV) := (allFinFns G.numV H.numV).filter (isUGraphHomB G H)

/-- Duplicate-free list of all injective undirected homomorphisms `G → H`. -/
def injHomList (G H : UGraph) : List (Fin G.numV → Fin H.numV) := (allFinFns G.numV H.numV).filter (isInjUGraphHomB G H)

/-- Duplicate-free list of all directed homomorphisms `G → H`. -/
def dirHomList (G H : DGraph) : List (Fin G.numV → Fin H.numV) := (allFinFns G.numV H.numV).filter (isDGraphHomB G H)

/-- Duplicate-free list of all injective directed homomorphisms `G → H`. -/
def injDirHomList (G H : DGraph) : List (Fin G.numV → Fin H.numV) :=
  (allFinFns G.numV H.numV).filter (isInjDGraphHomB G H)

/-- Membership and nodup characterization of `injHomList`. -/
theorem mem_injHomList_iff (G H : UGraph) (φ : Fin G.numV → Fin H.numV) :
    (φ ∈ injHomList G H ↔ isUGraphHomB G H φ = true ∧ Function.Injective φ) ∧ (injHomList G H).Nodup := by
  have hall := allFinFns_mem_and_nodup G.numV H.numV; refine ⟨?_, hall.2.filter _⟩; unfold injHomList
  rw [List.mem_filter, isInjUGraphHomB, Bool.and_eq_true, isInjectiveFinB_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨hall.1 φ, h⟩⟩

/-- Membership and nodup characterization of `dirHomList`. -/
theorem mem_dirHomList_iff (G H : DGraph) (φ : Fin G.numV → Fin H.numV) :
    (φ ∈ dirHomList G H ↔ isDGraphHomB G H φ = true) ∧ (dirHomList G H).Nodup := by
  have hall := allFinFns_mem_and_nodup G.numV H.numV
  exact ⟨⟨fun h => (List.mem_filter.mp h).2, fun h => List.mem_filter.mpr ⟨hall.1 φ, h⟩⟩, hall.2.filter _⟩

/-- Membership and nodup characterization of `injDirHomList`. -/
theorem mem_injDirHomList_iff (G H : DGraph) (φ : Fin G.numV → Fin H.numV) :
    (φ ∈ injDirHomList G H ↔ isDGraphHomB G H φ = true ∧ Function.Injective φ) ∧ (injDirHomList G H).Nodup := by
  have hall := allFinFns_mem_and_nodup G.numV H.numV; refine ⟨?_, hall.2.filter _⟩; unfold injDirHomList
  rw [List.mem_filter, isInjDGraphHomB, Bool.and_eq_true, isInjectiveFinB_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨hall.1 φ, h⟩⟩

/-- Edge-product monomial of an undirected map `φ`. -/
def uHomMonomial (G : UGraph) {HnumV : Nat} {S : Type} [CommRing S]
    (φ : Fin G.numV → Fin HnumV) (y : Fin (HnumV * HnumV) → S) : S :=
  (G.edges.map fun e => y (uEdgeVar HnumV (φ e.1) (φ e.2))).prod

/-- Edge-product monomial of a directed map `φ`. -/
def dHomMonomial (G : DGraph) {HnumV : Nat} {S : Type} [CommRing S]
    (φ : Fin G.numV → Fin HnumV) (y : Fin (HnumV * HnumV) → S) : S :=
  (G.edges.map fun e => y (dEdgeVar HnumV (φ e.1) (φ e.2))).prod

/-- Undirected homomorphism polynomial `f_{G, H, Hom}(Y)` over `S`. -/
def homPoly (S : Type) [CommRing S] (G H : UGraph) (y : Fin (H.numV * H.numV) → S) : S :=
  ((homList G H).map fun φ => uHomMonomial G φ y).sum

/-- Injective undirected homomorphism polynomial `f_{G, H, IH}(Y)` over `S`. -/
def injHomPoly (S : Type) [CommRing S] (G H : UGraph) (y : Fin (H.numV * H.numV) → S) : S :=
  ((injHomList G H).map fun φ => uHomMonomial G φ y).sum

/-- Directed homomorphism polynomial `f_{G, H, DH}(Y)` over `S`. -/
def dirHomPoly (S : Type) [CommRing S] (G H : DGraph) (y : Fin (H.numV * H.numV) → S) : S :=
  ((dirHomList G H).map fun φ => dHomMonomial G φ y).sum

/-- Injective directed homomorphism polynomial `f_{G, H, IDH}(Y)` over `S`. -/
def injDirHomPoly (S : Type) [CommRing S] (G H : DGraph) (y : Fin (H.numV * H.numV) → S) : S :=
  ((injDirHomList G H).map fun φ => dHomMonomial G φ y).sum

private theorem map_homSum_prod {S T α β : Type} [CommRing S] [CommRing T] (ψ : S →+* T) (hs : List α)
    (es : α → List β) (g : α → β → S) :
    ψ (hs.map fun h => (es h |>.map fun e => g h e).prod).sum =
      (hs.map fun h => (es h |>.map fun e => ψ (g h e)).prod).sum := by
  rw [map_list_sum, List.map_map]; refine congrArg List.sum (List.map_congr_left fun h _ => ?_)
  dsimp; rw [map_list_prod, List.map_map]; rfl

/-- Yoneda-natural `PolyFamily R` for undirected injective homomorphisms `(G n, H n)`. -/
def injHomPolyFamily (R : Type) [CommRing R] (G H : Nat → UGraph) : PolyFamily R where
  numVars n := (H n).numV * (H n).numV
  evalHom := fun _ n y => injHomPoly _ (G n) (H n) y
  map_evalHom := fun _ ψ n _ => map_homSum_prod ψ (injHomList (G n) (H n)) _ _

/-- Yoneda-natural `PolyFamily R` for directed homomorphisms `(G n, H n)`. -/
def dirHomPolyFamily (R : Type) [CommRing R] (G H : Nat → DGraph) : PolyFamily R where
  numVars n := (H n).numV * (H n).numV
  evalHom := fun _ n y => dirHomPoly _ (G n) (H n) y
  map_evalHom := fun _ ψ n _ => map_homSum_prod ψ (dirHomList (G n) (H n)) _ _

/-- Yoneda-natural `PolyFamily R` for directed injective homomorphisms `(G n, H n)`. -/
def injDirHomPolyFamily (R : Type) [CommRing R] (G H : Nat → DGraph) : PolyFamily R where
  numVars n := (H n).numV * (H n).numV
  evalHom := fun _ n y => injDirHomPoly _ (G n) (H n) y
  map_evalHom := fun _ ψ n _ => map_homSum_prod ψ (injDirHomList (G n) (H n)) _ _

/-- Whenever every directed homomorphism `G → H` is injective, `dirHomPoly = injDirHomPoly`. -/
theorem dirHomPoly_eq_injDirHomPoly (S : Type) [CommRing S] (G H : DGraph)
    (hinj : ∀ φ, isDGraphHomB G H φ = true → Function.Injective φ)
    (y : Fin (H.numV * H.numV) → S) : dirHomPoly S G H y = injDirHomPoly S G H y := by
  unfold dirHomPoly injDirHomPoly dirHomList injDirHomList
  have hf : (allFinFns G.numV H.numV).filter (isDGraphHomB G H) =
      (allFinFns G.numV H.numV).filter (isInjDGraphHomB G H) := List.filter_congr fun φ _ => by
    cases hd : isDGraphHomB G H φ
    · simp [isInjDGraphHomB, hd]
    · simp [isInjDGraphHomB, hd, (isInjectiveFinB_eq_true_iff φ).mpr (hinj φ hd)]
  rw [hf]

/-! ## Section 3: Spiked Odd Cycles, Rigidity, & Repaired `MAT` / `MBT` Families -/

/-- Layer size `2 ^ (j / 2)` for `0`-based layer `j` (repairing Footnote 4 `[CLV18-E8]`). -/
def atLayerSize (j : Nat) : Nat := 2 ^ (j / 2)

/-- Repaired `[CLV18-E1]` spiked-cycle length at `0`-based layer `j`: `3` at `j = 0`,
`2 * (j + 1) - 1` at left child, `2 * (j + 1) + 1` at right child. -/
def repairedCycleLen (j : Nat) (isRight : Bool) : Nat :=
  if j = 0 then 3 else if isRight then 2 * (j + 1) + 1 else 2 * (j + 1) - 1

/-- Every `repairedCycleLen` on an even `0`-based layer `j` is odd and at least `3`. -/
theorem repairedCycleLen_odd_ge3 (j : Nat) (hj : j % 2 = 0) (isRight : Bool) :
    3 ≤ repairedCycleLen j isRight ∧ repairedCycleLen j isRight % 2 = 1 := by
  unfold repairedCycleLen; by_cases h0 : j = 0
  · simp [h0]
  · have : 2 ≤ j := by omega
    cases isRight <;> simp only [h0, ↓reduceIte, Bool.false_eq_true] <;> omega

/-- Global injectivity `[CLV18-E1]` of `repairedCycleLen` across all even `0`-based layers `j`. -/
theorem repairedCycleLen_inj {j₁ j₂ : Nat} (hj₁ : j₁ % 2 = 0) (hj₂ : j₂ % 2 = 0)
    {r₁ r₂ : Bool} (heq : repairedCycleLen j₁ r₁ = repairedCycleLen j₂ r₂)
    (h1 : j₁ = 0 → r₁ = false) (h2 : j₂ = 0 → r₂ = false) : j₁ = j₂ ∧ r₁ = r₂ := by
  unfold repairedCycleLen at heq
  rcases Nat.eq_zero_or_pos j₁ with rfl | hj1 <;> rcases Nat.eq_zero_or_pos j₂ with rfl | hj2
  · exact ⟨rfl, (h1 rfl).trans (h2 rfl).symm⟩
  · have : 2 ≤ j₂ := (by omega); cases r₂ <;> simp at heq <;> omega
  · have : 2 ≤ j₁ := (by omega); cases r₁ <;> simp at heq <;> omega
  · have : 2 ≤ j₁ := (by omega); have : 2 ≤ j₂ := (by omega)
    cases r₁ <;> cases r₂ <;> simp [show j₁ ≠ 0 by omega, show j₂ ≠ 0 by omega] at heq <;>
      first | exact ⟨by omega, rfl⟩ | omega

private def indexOfMem' {α : Type} [DecidableEq α] : (xs : List α) → (x : α) → x ∈ xs → Fin xs.length
  | [], _, h => nomatch h
  | y :: ys, x, h => if hxy : x = y then ⟨0, Nat.succ_pos _⟩ else
      let sub := indexOfMem' ys x ((List.mem_cons.mp h).resolve_left hxy); ⟨sub.1 + 1, Nat.succ_lt_succ sub.2⟩

private theorem getElem_indexOfMem' {α : Type} [DecidableEq α] :
    ∀ (xs : List α) (x : α) (hx : x ∈ xs), xs[(indexOfMem' xs x hx).1]'(indexOfMem' xs x hx).2 = x
  | [], _, h => nomatch h
  | _ :: _, _, _ => by dsimp only [indexOfMem']; split_ifs with hxy; exact hxy.symm; exact getElem_indexOfMem' ..

/-- Constructive equivalence `V ≃ Fin xs.length` from a duplicate-free exhaustive listing `xs`. -/
def enumEquiv {V : Type} [DecidableEq V] (xs : List V) (hmem : ∀ v, v ∈ xs) (hnodup : xs.Nodup) :
    V ≃ Fin xs.length where
  toFun v := indexOfMem' xs v (hmem v); invFun i := xs[i.1]'i.isLt
  left_inv v := getElem_indexOfMem' xs v (hmem v)
  right_inv i := Fin.ext (hnodup.getElem_inj_iff.mp (getElem_indexOfMem' xs xs[i.1] (hmem _)))

/-- Build a `UGraph` from `e : V ≃ Fin N` and raw pairs `es`. -/
def mkUGraph {V : Type} {N : Nat} (e : V ≃ Fin N) (es : List (V × V)) : UGraph := ⟨N, es.map fun p => (e p.1, e p.2)⟩

/-- Build a `DGraph` from `e : V ≃ Fin N` and raw pairs `es`. -/
def mkDGraph {V : Type} {N : Nat} (e : V ≃ Fin N) (es : List (V × V)) : DGraph := ⟨N, es.map fun p => (e p.1, e p.2)⟩

/-- Exact adjacency characterization on `mkUGraph e es`. -/
theorem mkUGraph_adj_iff {V : Type} {N : Nat} (e : V ≃ Fin N) (es : List (V × V)) (u v : V) :
    (mkUGraph e es).adj (e u) (e v) = true ↔ (u, v) ∈ es ∨ (v, u) ∈ es := by
  unfold mkUGraph; rw [UGraph.adj_eq_true_iff]; simp only [List.mem_map, Prod.mk.injEq]; constructor
  · rintro (⟨⟨_, _⟩, hp, h1, h2⟩ | ⟨⟨_, _⟩, hp, h1, h2⟩) <;> dsimp only at h1 h2 <;>
      [left; right] <;> (rw [e.injective h1, e.injective h2] at hp; exact hp)
  · rintro (h | h) <;> [left; right] <;> exact ⟨_, h, rfl, rfl⟩

/-- Exact adjacency characterization on `mkDGraph e es`. -/
theorem mkDGraph_adj_iff {V : Type} {N : Nat} (e : V ≃ Fin N) (es : List (V × V)) (u v : V) :
    (mkDGraph e es).adj (e u) (e v) = true ↔ (u, v) ∈ es := by
  unfold mkDGraph; rw [DGraph.adj_eq_true_iff]; simp only [List.mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨⟨_, _⟩, hp, h1, h2⟩ => by dsimp only at h1 h2; rw [e.injective h1, e.injective h2] at hp; exact hp,
    fun h => ⟨_, h, rfl, rfl⟩⟩

/-- Build a `UGraph` from a vertex list and a Boolean adjacency predicate. -/
def mkUGraphFromAdj {V : Type} {N : Nat} (e : V ≃ Fin N) (vs : List V) (adjB : V → V → Bool) : UGraph :=
  mkUGraph e (vs.flatMap fun u => vs.filterMap fun v => if adjB u v then some (u, v) else none)

/-- Build a `DGraph` from a vertex list and a Boolean adjacency predicate. -/
def mkDGraphFromAdj {V : Type} {N : Nat} (e : V ≃ Fin N) (vs : List V) (adjB : V → V → Bool) : DGraph :=
  mkDGraph e (vs.flatMap fun u => vs.filterMap fun v => if adjB u v then some (u, v) else none)

/-- Adjacency characterization on `mkUGraphFromAdj`. -/
theorem mkUGraphFromAdj_adj_iff {V : Type} {N : Nat} (e : V ≃ Fin N) (vs : List V)
    (hmem : ∀ v, v ∈ vs) (adjB : V → V → Bool) (u v : V) :
    (mkUGraphFromAdj e vs adjB).adj (e u) (e v) = true ↔ adjB u v = true ∨ adjB v u = true := by
  unfold mkUGraphFromAdj; rw [mkUGraph_adj_iff]; simp [List.mem_flatMap, List.mem_filterMap, hmem u, hmem v]

/-- Adjacency characterization on `mkDGraphFromAdj`. -/
theorem mkDGraphFromAdj_adj_iff {V : Type} {N : Nat} (e : V ≃ Fin N) (vs : List V)
    (hmem : ∀ v, v ∈ vs) (adjB : V → V → Bool) (u v : V) :
    (mkDGraphFromAdj e vs adjB).adj (e u) (e v) = true ↔ adjB u v = true := by
  unfold mkDGraphFromAdj; rw [mkDGraph_adj_iff]; simp [List.mem_flatMap, List.mem_filterMap, hmem u, hmem v]

/-- Specification of a bipartite core with disjoint attached odd spiked cycles (`k ≥ 3` odd). -/
structure BipartiteSpikedSpec (H : UGraph) where
  color : Fin H.numV → Bool
  isCore : Fin H.numV → Bool
  cycleInfo : Fin H.numV → Option (Nat × Nat × Nat)
  attachVert : Nat → Fin H.numV
  cycleVert : Nat → Nat → Fin H.numV
  core_bipartite : ∀ u v, isCore u = true → isCore v = true → H.adj u v = true → color u ≠ color v
  nonCore_exists : ∀ x, isCore x = false → ∃ cid len pos, cycleInfo x = some (cid, len, pos)
  nonCore_spec : ∀ x cid len pos, cycleInfo x = some (cid, len, pos) →
    isCore x = false ∧ 3 ≤ len ∧ len % 2 = 1 ∧ pos ≠ 1 ∧ pos ≤ len ∧
    x = cycleVert cid pos ∧ (pos = len → ∀ w, H.adj x w = true → w = cycleVert cid 0) ∧
    (pos = 0 → ∀ w, H.adj x w = true →
      w = attachVert cid ∨ w = cycleVert cid (len - 1) ∨ w = cycleVert cid len) ∧
    (2 ≤ pos → pos < len → ∀ w, H.adj x w = true →
      w = (if pos = 2 then attachVert cid else cycleVert cid (pos - 1)) ∨
      w = (if pos + 1 = len then cycleVert cid 0 else cycleVert cid (pos + 1)))
  cycleVert_one : ∀ cid, cycleVert cid 1 = attachVert cid
  attachVert_core : ∀ cid, isCore (attachVert cid) = true
  cycleVert_zero : ∀ cid len pos x, cycleInfo x = some (cid, len, pos) → ∃ z, cycleInfo z = some (cid, len, 0)
  cycleVert_inj : ∀ cid len p₁ p₂, p₁ ≤ len → p₂ ≤ len →
    (∃ x, cycleInfo x = some (cid, len, 0)) → cycleVert cid p₁ = cycleVert cid p₂ → p₁ = p₂
  cycleVert_info : ∀ cid len p, (∃ x, cycleInfo x = some (cid, len, 0)) →
    p ≠ 1 → p ≤ len → cycleInfo (cycleVert cid p) = some (cid, len, p)
  cycle_adj_iff : ∀ cid len, (∃ x, cycleInfo x = some (cid, len, 0)) → ∀ p₁ p₂, p₁ < len → p₂ < len →
    (H.adj (cycleVert cid p₁) (cycleVert cid p₂) = true ↔ (p₁ + 1) % len = p₂ ∨ (p₂ + 1) % len = p₁)

private theorem first_step_eq (P : Nat → Bool) (target : Bool) :
    ∀ a b, a ≤ b → P a = !target → P b = target → ∃ j, a ≤ j ∧ j < b ∧ P j = !target ∧ P (j + 1) = target
  | a, 0, _, _, _ => by obtain rfl : a = 0 := (by omega); cases target <;> simp_all [Bool.not_true, Bool.not_false]
  | a, b + 1, _, ha, hb => if hlt : a = b + 1 then
        by subst hlt; cases target <;> simp_all [Bool.not_true, Bool.not_false]
      else if hpb : P b = !target then ⟨b, by omega, Nat.lt_succ_self b, hpb, hb⟩
      else let ⟨j, h1, h2, h3, h4⟩ := first_step_eq P target a b (by omega) ha
             (by cases target <;> simp_all [Bool.not_true, Bool.not_false])
           ⟨j, h1, Nat.lt_succ_of_lt h2, h3, h4⟩

private def finSucc {k : Nat} (hk : 0 < k) (i : Fin k) : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩

private theorem finSucc_walk {k : Nat} (hk : 0 < k) (t : Nat) :
    (⟨(t + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) = finSucc hk ⟨t % k, Nat.mod_lt _ hk⟩ :=
  Fin.ext (by simp [finSucc, Nat.add_mod])

private theorem cycle_bipartite_absurd {k : Nat} (_ : 3 ≤ k) (hk_odd : k % 2 = 1) {V : Type}
    (col : V → Bool) (f : Fin k → V) (hstep : ∀ i : Fin k, col (f (finSucc (by omega) i)) ≠ col (f i)) :
    False := by
  have hkpos : 0 < k := by omega
  have hind : ∀ t : Nat, col (f ⟨t % k, Nat.mod_lt t hkpos⟩) =
      if t % 2 = 1 then !col (f ⟨0, hkpos⟩) else col (f ⟨0, hkpos⟩) := fun t => by
    induction t with | zero => simp | succ t ih =>
      have hne := hstep ⟨t % k, Nat.mod_lt t hkpos⟩
      have heq : col (f (finSucc hkpos ⟨t % k, Nat.mod_lt t hkpos⟩)) = !col (f ⟨t % k, Nat.mod_lt t hkpos⟩) := by
        cases h1 : col (f (finSucc hkpos ⟨t % k, Nat.mod_lt t hkpos⟩)) <;>
          cases h2 : col (f ⟨t % k, Nat.mod_lt t hkpos⟩) <;> simp_all
      rw [finSucc_walk hkpos t, heq, ih]
      rcases Nat.mod_two_eq_zero_or_one t with ht | ht <;> simp [ht, Nat.add_mod]
  have hfin := hind k
  rw [show (⟨k % k, Nat.mod_lt k hkpos⟩ : Fin k) = ⟨0, hkpos⟩ from Fin.ext (Nat.mod_self k)] at hfin
  simp only [hk_odd, ↓reduceIte] at hfin; cases hc0 : col (f ⟨0, hkpos⟩) <;> simp [hc0] at hfin

private theorem mod_add_sub_cancel {x n : Nat} (hx : x < n) (hn : 1 ≤ n) : ((x + 1) % n + n - 1) % n = x := by
  rw [Nat.add_sub_assoc hn, Nat.mod_add_mod, show x + 1 + (n - 1) = x + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hx]

private theorem mod_sub_add_cancel {x n : Nat} (hx : x < n) (hn : 1 ≤ n) : ((x + n - 1) % n + 1) % n = x := by
  rw [Nat.add_sub_assoc hn, Nat.mod_add_mod, show x + (n - 1) + 1 = x + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hx]

private theorem cycleStep_const_dir {k len : Nat} (hk3 : 3 ≤ k) (hlen3 : 3 ≤ len)
    (g : Fin k → Nat) (hg_inj : Function.Injective g) (hg_lt : ∀ i, g i < len)
    (hg_step : ∀ i : Fin k, (g i + 1) % len = g (finSucc (by omega) i) ∨
      (g (finSucc (by omega) i) + 1) % len = g i) :
    len = k ∧ ((∀ i : Fin k, g (finSucc (by omega) i) = (g i + 1) % len) ∨
      (∀ i : Fin k, g (finSucc (by omega) i) = (g i + len - 1) % len)) := by
  have hkpos : 0 < k := by omega
  let fwd (i : Fin k) : Bool := decide ((g i + 1) % len = g (finSucc hkpos i))
  have hrev : ∀ i : Fin k, fwd i = false → g (finSucc hkpos i) = (g i + len - 1) % len := fun i hf => by
    rw [← (hg_step i).resolve_left (by simpa [fwd] using hf), mod_add_sub_cancel (hg_lt _) (by omega)]
  have hno_turn : ∀ i : Fin k, fwd (finSucc hkpos i) = fwd i := fun i => by
    let i1 := finSucc hkpos i; let i2 := finSucc hkpos i1
    have hi2_ne : i2 ≠ i := fun h => by
      have hv : (i.1 + 2) % k = i.1 := by
        simpa [i1, i2, finSucc, Nat.mod_add_mod, Nat.mod_eq_of_lt i.isLt] using congrArg Fin.val h
      rcases Nat.lt_or_ge (i.1 + 2) k with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hv; omega
    by_cases h0 : fwd i = true <;> by_cases h1 : fwd i1 = true
    · exact h1.trans h0.symm
    · exact absurd (hg_inj (by rw [hrev i1 (Bool.eq_false_iff.mpr h1),
        (of_decide_eq_true h0).symm, mod_add_sub_cancel (hg_lt i) (by omega)])) hi2_ne
    · exact absurd (hg_inj (by rw [(of_decide_eq_true h1).symm,
        hrev i (Bool.eq_false_iff.mpr h0), mod_sub_add_cancel (hg_lt i) (by omega)])) hi2_ne
    · exact (Bool.eq_false_iff.mpr h1).trans (Bool.eq_false_iff.mpr h0).symm
  have hconst : ∀ i : Fin k, fwd i = fwd ⟨0, hkpos⟩ := fun i => by
    have hall : ∀ t : Nat, fwd ⟨t % k, Nat.mod_lt _ hkpos⟩ = fwd ⟨0, hkpos⟩ := fun t => by
      induction t with | zero => rfl | succ t ih => rw [finSucc_walk hkpos t, hno_turn _, ih]
    simpa [Nat.mod_eq_of_lt i.isLt] using hall i.1
  have hle : k ≤ len := by
    simpa using Fintype.card_le_of_injective (fun i : Fin k => (⟨g i, hg_lt i⟩ : Fin len))
      (fun _ _ h => hg_inj (congrArg Fin.val h))
  have hdiv_len : ∀ step : Nat, (step = 1 ∨ step = len - 1) →
      (∀ i : Fin k, g (finSucc hkpos i) = (g i + step) % len) → len = k := fun step hst hstep => by
    have hwalk : ∀ t : Nat, g ⟨t % k, Nat.mod_lt _ hkpos⟩ = (g ⟨0, hkpos⟩ + t * step) % len := fun t => by
      induction t with | zero => simp [Nat.mod_eq_of_lt (hg_lt ⟨0, hkpos⟩)] | succ t ih =>
        rw [finSucc_walk hkpos t, hstep _, ih, Nat.mod_add_mod,
          show g ⟨0, hkpos⟩ + t * step + step = g ⟨0, hkpos⟩ + (t + 1) * step by ring]
    have hk_eq := hwalk k
    rw [show (⟨k % k, Nat.mod_lt _ hkpos⟩ : Fin k) = ⟨0, hkpos⟩ from Fin.ext (Nat.mod_self k)] at hk_eq
    have heq1 : (g ⟨0, hkpos⟩ + k * step) % len = g ⟨0, hkpos⟩ % len := by
      rw [← hk_eq, Nat.mod_eq_of_lt (hg_lt ⟨0, hkpos⟩)]
    have hdiv : len ∣ k * step := by
      have h := (Nat.modEq_iff_dvd' (Nat.le_add_right (g ⟨0, hkpos⟩) (k * step))).mp heq1.symm
      rwa [Nat.add_sub_cancel_left] at h
    have hcop : Nat.Coprime len step := by
      rcases hst with rfl | rfl; exact Nat.coprime_one_right len
      exact Nat.coprime_of_dvd fun p hp h1 h2 => Nat.Prime.not_dvd_one hp
        (by have hs := Nat.dvd_sub h1 h2; rwa [show len - (len - 1) = 1 by omega] at hs)
    exact Nat.le_antisymm (Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_right hdiv)) hle
  cases h0 : fwd ⟨0, hkpos⟩ with
  | true => have hst : ∀ i : Fin k, g (finSucc hkpos i) = (g i + 1) % len :=
              fun i => Eq.symm (of_decide_eq_true ((hconst i).trans h0))
            exact ⟨hdiv_len 1 (Or.inl rfl) hst, Or.inl hst⟩
  | false => have hst : ∀ i : Fin k, g (finSucc hkpos i) = (g i + len - 1) % len :=
               fun i => hrev i (by rw [hconst i, h0])
             exact ⟨hdiv_len (len - 1) (Or.inr rfl)
               (fun i => by simpa [Nat.add_sub_assoc (by omega : 1 ≤ len)] using hst i), Or.inr hst⟩

/-- **General Bipartite-Core + Distance-2 Spiked-Cycle Rigidity Theorem:**
Any injective map `c : Fin (k + 1) → Fin H.numV` (`k ≥ 3` odd, `0..k-1` a cycle, `k` a spike
on `0`) such that `c 1` has a non-leaf neighbor `w` outside `c` must map `c` bijectively onto a
spiked cycle `(cid, k)` anchored at `attachVert cid`. -/
theorem bipartite_spikedCycle_rigidity {H : UGraph} (spec : BipartiteSpikedSpec H)
    {k : Nat} (hk3 : 3 ≤ k) (hk_odd : k % 2 = 1)
    (c : Fin (k + 1) → Fin H.numV) (hc_inj : Function.Injective c)
    (hc_edge : ∀ i : Fin k, H.adj (c ⟨i.1, by omega⟩)
      (c ⟨(i.1 + 1) % k, Nat.lt_trans (Nat.mod_lt _ (by omega)) (Nat.lt_succ_self k)⟩) = true)
    (hc_spike : H.adj (c ⟨0, by omega⟩) (c ⟨k, Nat.lt_succ_self k⟩) = true)
    (w : Fin H.numV) (hw_adj : H.adj (c ⟨1, by omega⟩) w = true) (hw_out : ∀ i : Fin (k + 1), w ≠ c i)
    (hw_not_leaf : ∀ cid len, spec.cycleInfo w = some (cid, len, len) → False) :
    ∃ cid : Nat, (∃ x, spec.cycleInfo x = some (cid, k, 0)) ∧
      c ⟨1, by omega⟩ = spec.attachVert cid ∧ c ⟨0, by omega⟩ = spec.cycleVert cid 0 ∧
      c ⟨k, Nat.lt_succ_self k⟩ = spec.cycleVert cid k ∧
      ∀ i : Fin k, c ⟨i.1, by omega⟩ = spec.cycleVert cid i.1 := by
  let cf : Fin k → Fin H.numV := fun i => c ⟨i.1, by omega⟩
  have hcf_inj : Function.Injective cf := fun i j h => Fin.ext (by simpa using congrArg Fin.val (hc_inj h))
  have hcf_edge : ∀ i : Fin k, H.adj (cf i) (cf (finSucc (by omega) i)) = true := hc_edge
  have hcf_deg2 : ∀ i : Fin k, ∃ a b : Fin H.numV, a ≠ b ∧ H.adj (cf i) a = true ∧
      H.adj (cf i) b = true := fun i => by
    let nxt := finSucc (by omega) i; let prv : Fin k := ⟨(i.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩
    have hne_np : nxt ≠ prv := fun h => by
      have hi := i.isLt; have hv : (i.1 + 1) % k = (i.1 + k - 1) % k := congrArg Fin.val h
      have h1 : (i.1 + 1) % k = if i.1 + 1 < k then i.1 + 1 else 0 := by
        split_ifs with hlt <;> [exact Nat.mod_eq_of_lt hlt; rw [show i.1 + 1 = k by omega, Nat.mod_self]]
      have h2 : (i.1 + k - 1) % k = if i.1 = 0 then k - 1 else i.1 - 1 := by
        split_ifs with h0
        · rw [h0, show 0 + k - 1 = k - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        · rw [Nat.mod_eq_sub_mod (by omega), show i.1 + k - 1 - k = i.1 - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2] at hv; split_ifs at hv <;> omega
    refine ⟨cf nxt, cf prv, fun h => hne_np (hcf_inj h), hcf_edge i, ?_⟩
    rw [UGraph.adj_symm]; have hed := hcf_edge prv
    rwa [show finSucc (by omega) prv = i from Fin.ext (mod_sub_add_cancel i.isLt (by omega))] at hed
  have hex_nc : ∃ i₀ : Fin k, spec.isCore (cf i₀) = false := by
    by_contra hall
    have hcore : ∀ i : Fin k, spec.isCore (cf i) = true :=
      fun i => Bool.eq_true_of_not_eq_false (fun hf => hall ⟨i, hf⟩)
    exact cycle_bipartite_absurd hk3 hk_odd spec.color cf fun i =>
      spec.core_bipartite _ _ (hcore _) (hcore _) (by rw [UGraph.adj_symm]; exact hcf_edge i)
  obtain ⟨i₀, hi₀_nc⟩ := hex_nc
  obtain ⟨cid, len, p₀, hci₀⟩ := spec.nonCore_exists (cf i₀) hi₀_nc
  obtain ⟨_, hlen3, _, hp₀_ne1, hp₀_le, hcf₀_eq, hleaf, _, _⟩ := spec.nonCore_spec _ _ _ _ hci₀
  have hp₀_lt : p₀ < len := by
    rcases Nat.lt_or_eq_of_le hp₀_le with h | heq; exact h
    obtain ⟨a, b, hab, ha, hb⟩ := hcf_deg2 i₀; exact absurd ((hleaf heq a ha).trans (hleaf heq b hb).symm) hab
  obtain ⟨z₀, hz₀⟩ := spec.cycleVert_zero cid len p₀ (cf i₀) hci₀
  have hex₀ : ∃ x, spec.cycleInfo x = some (cid, len, 0) := ⟨z₀, hz₀⟩
  let inCB (v : Fin H.numV) : Bool := (List.range len).any fun p => decide (v = spec.cycleVert cid p)
  have hinCB_iff : ∀ v, inCB v = true ↔ ∃ p < len, v = spec.cycleVert cid p := fun v => by simp [inCB, List.any_eq_true]
  have hnbr_in : ∀ p, 2 ≤ p → p < len → ∀ u, H.adj (spec.cycleVert cid p) u = true →
      ∃ q < len, u = spec.cycleVert cid q := fun p hp2 hplt u hu => by
    obtain ⟨_, _, _, _, _, _, _, _, hi⟩ := spec.nonCore_spec _ _ _ _
      (spec.cycleVert_info cid len p hex₀ (by omega) (by omega))
    rcases hi hp2 hplt u hu with rfl | rfl
    · exact ⟨if p = 2 then 1 else p - 1, by split_ifs <;> omega,
        by split_ifs <;> [exact (spec.cycleVert_one cid).symm; rfl]⟩
    · exact ⟨if p + 1 = len then 0 else p + 1, by split_ifs <;> omega, by split_ifs <;> rfl⟩
  have hcut : ∀ {x y : Fin H.numV}, inCB x = true → H.adj x y = true →
      (∃ a b : Fin H.numV, a ≠ b ∧ H.adj y a = true ∧ H.adj y b = true) →
      inCB y = false → x = spec.attachVert cid := fun {x y} hx hxy ⟨a, b, hab, ha, hb⟩ hy => by
    obtain ⟨p, hplt, rfl⟩ := (hinCB_iff x).mp hx
    by_cases hp1 : p = 1; · rw [hp1, spec.cycleVert_one]
    exfalso; have hny : ¬ ∃ q < len, y = spec.cycleVert cid q :=
      fun hq => Bool.false_ne_true (hy.symm.trans ((hinCB_iff y).mpr hq))
    by_cases hp0 : p = 0
    · rcases (spec.nonCore_spec _ _ _ _ (spec.cycleVert_info cid len p hex₀ hp1 (by omega))).2.2.2.2.2.2.2.1 hp0 y
          hxy with rfl | rfl | rfl
      · exact hny ⟨1, by omega, (spec.cycleVert_one cid).symm⟩
      · exact hny ⟨len - 1, by omega, rfl⟩
      · have hlf := (spec.nonCore_spec _ _ _ _
          (spec.cycleVert_info cid len len hex₀ (by omega) le_rfl)).2.2.2.2.2.2.1 rfl
        exact hab ((hlf a ha).trans (hlf b hb).symm)
    · exact hny (hnbr_in p (by omega) hplt y hxy)
  let walk (t : Nat) : Fin k := ⟨(i₀.1 + t) % k, Nat.mod_lt _ (by omega)⟩
  have hwalk0 : walk 0 = i₀ := Fin.ext (by simp [walk, Nat.mod_eq_of_lt i₀.isLt])
  have hwalkk : walk k = i₀ := Fin.ext (by simp [walk, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt])
  have hwalk_adj : ∀ t, H.adj (cf (walk t)) (cf (walk (t + 1))) = true := fun t => by
    rw [show walk (t + 1) = finSucc (by omega) (walk t) from
      Fin.ext (by simp [walk, finSucc, Nat.mod_add_mod, Nat.add_assoc])]; exact hcf_edge (walk t)
  have h0in : inCB (cf (walk 0)) = true := (hinCB_iff _).mpr ⟨p₀, hp₀_lt, by rw [hwalk0]; exact hcf₀_eq⟩
  have hne_att0 : cf (walk 0) ≠ spec.attachVert cid := fun h => hp₀_ne1 (spec.cycleVert_inj cid len p₀ 1
    (by omega) (by omega) hex₀ ((hcf₀_eq.symm.trans (hwalk0 ▸ h)).trans (spec.cycleVert_one cid).symm))
  have hwalk_all : ∀ t ≤ k, inCB (cf (walk t)) = true := fun t _ => by
    by_contra hnf
    obtain ⟨t₁, _, _, ht1_in, ht1_out⟩ := first_step_eq (fun s => inCB (cf (walk s))) false 0 t (by omega)
      h0in (Bool.eq_false_iff.mpr hnf)
    have hatt1 := hcut ht1_in (hwalk_adj t₁) (hcf_deg2 (walk (t₁ + 1))) ht1_out
    have ht1_pos : 0 < t₁ := by by_contra h0; exact hne_att0 (by rw [show t₁ = 0 by omega] at hatt1; exact hatt1)
    obtain ⟨t₂, _, ht2_lt, ht2_out, ht2_in⟩ := first_step_eq (fun s => inCB (cf (walk s))) true (t₁ + 1) k
      (by omega) ht1_out (by rw [hwalkk, ← hwalk0]; exact h0in)
    have hatt2 := hcut ht2_in (by rw [UGraph.adj_symm]; exact hwalk_adj t₂) (hcf_deg2 (walk t₂)) ht2_out
    have ht2_ne : t₂ + 1 < k := by
      by_contra hge; rw [show t₂ + 1 = k by omega, hwalkk, ← hwalk0] at hatt2; exact hne_att0 hatt2
    have hmod : (i₀.1 + t₁) % k = (i₀.1 + (t₂ + 1)) % k := congrArg Fin.val (hcf_inj (hatt1.trans hatt2.symm))
    have hd : k ∣ t₂ + 1 - t₁ := by
      simpa [show i₀.1 + (t₂ + 1) - (i₀.1 + t₁) = t₂ + 1 - t₁ by omega] using
        (Nat.modEq_iff_dvd' (by omega : i₀.1 + t₁ ≤ i₀.1 + (t₂ + 1))).mp hmod
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  have hall_in : ∀ i : Fin k, ∃ p < len, cf i = spec.cycleVert cid p := fun i => by
    let step := (i.1 + k - i₀.1) % k
    have hw : walk step = i := Fin.ext (by
      have := i₀.isLt; simp only [walk, step]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i₀.1 + (i.1 + k - i₀.1) = i.1 + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
    exact hw ▸ (hinCB_iff _).mp (hwalk_all step (Nat.le_of_lt (Nat.mod_lt _ (by omega))))
  choose pos hpos_lt hpos_eq using hall_in
  have hpos_inj : Function.Injective pos := fun i j h => hcf_inj (by rw [hpos_eq i, hpos_eq j, h])
  have hpos_step : ∀ i : Fin k, (pos i + 1) % len = pos (finSucc (by omega) i) ∨
      (pos (finSucc (by omega) i) + 1) % len = pos i := fun i => by
    have he := hcf_edge i; rw [hpos_eq, hpos_eq] at he
    exact (spec.cycle_adj_iff cid len hex₀ _ _ (hpos_lt _) (hpos_lt _)).mp he
  obtain ⟨rfl, hdir⟩ := cycleStep_const_dir hk3 hlen3 pos hpos_inj hpos_lt hpos_step
  have hsurj : Function.Surjective (fun i : Fin len => (⟨pos i, hpos_lt i⟩ : Fin len)) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h => hpos_inj (congrArg Fin.val h), rfl⟩).2
  have hnot_in : ∀ v : Fin H.numV, (∀ i : Fin len, v ≠ cf i) → ∀ q < len, v ≠ spec.cycleVert cid q :=
    fun v hv q hq h => by
      obtain ⟨i, hi⟩ := hsurj ⟨q, hq⟩
      exact hv i ((h.trans (congrArg (spec.cycleVert cid) (congrArg Fin.val hi)).symm).trans (hpos_eq i).symm)
  have hnot_ck := hnot_in (c ⟨len, Nat.lt_succ_self len⟩) fun i h => by
    have := congrArg Fin.val (hc_inj h); dsimp [cf] at this; omega
  have hnot_w := hnot_in w fun i => hw_out ⟨i.1, by omega⟩
  have h0n := (spec.nonCore_spec _ _ _ _ (spec.cycleVert_info cid len 0 hex₀ (by omega) (by omega))).2.2.2.2.2.2.2.1 rfl
  have hc0_eq : c ⟨0, by omega⟩ = spec.cycleVert cid (pos ⟨0, by omega⟩) := hpos_eq ⟨0, by omega⟩
  have hpos0_zero : pos ⟨0, by omega⟩ = 0 := by
    by_contra hp0_ne; have hlt0 := hpos_lt ⟨0, by omega⟩
    by_cases hp0_1 : pos ⟨0, by omega⟩ = 1
    · have hc1_eq : c ⟨1, by omega⟩ = spec.cycleVert cid (pos ⟨1, by omega⟩) := hpos_eq ⟨1, by omega⟩
      have h1lt : (⟨1, by omega⟩ : Fin len) = finSucc (by omega) ⟨0, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < len)).symm
      have hc1_step : pos ⟨1, by omega⟩ = 2 ∨ pos ⟨1, by omega⟩ = 0 := by
        rcases hdir with hf | hr
        · left; have := hf ⟨0, by omega⟩; rw [hp0_1, ← h1lt] at this
          simpa [Nat.mod_eq_of_lt (by omega : 2 < len)] using this
        · right; have := hr ⟨0, by omega⟩; rw [hp0_1, ← h1lt] at this
          simpa [show (1 + len - 1) % len = 0 by rw [Nat.add_sub_cancel_left, Nat.mod_self]] using this
      rcases hc1_step with hp1_2 | hp1_0
      · rw [hp1_2] at hc1_eq; rw [hc1_eq] at hw_adj
        obtain ⟨q, hq, hwq⟩ := hnbr_in 2 (by omega) (by omega) w hw_adj; exact hnot_w q hq hwq
      · rw [hp1_0] at hc1_eq; rw [hc1_eq] at hw_adj
        rcases h0n w hw_adj with hw1 | hw2 | hw3
        · exact hnot_w 1 (by omega) (hw1.trans (spec.cycleVert_one cid).symm)
        · exact hnot_w (len - 1) (by omega) hw2
        · exact hw_not_leaf cid len (hw3 ▸ spec.cycleVert_info cid len len hex₀ (by omega) le_rfl)
    · rw [hc0_eq] at hc_spike; obtain ⟨q, hq, hcq⟩ := hnbr_in (pos ⟨0, by omega⟩) (by omega) hlt0 _ hc_spike
      exact hnot_ck q hq hcq
  have hck_eq : c ⟨len, Nat.lt_succ_self len⟩ = spec.cycleVert cid len := by
    rw [hpos0_zero] at hc0_eq; rw [hc0_eq] at hc_spike
    rcases h0n _ hc_spike with heq | heq | heq
    · exact absurd (heq.trans (spec.cycleVert_one cid).symm) (hnot_ck 1 (by omega))
    · exact absurd heq (hnot_ck (len - 1) (by omega))
    · exact heq
  have hfwd_only : ∀ i : Fin len, pos i = i.1 := by
    rcases hdir with hf | hr
    · intro ⟨i, hi⟩; induction i with | zero => exact hpos0_zero | succ i ih =>
        have hstep := hf ⟨i, by omega⟩
        rw [show finSucc (by omega) ⟨i, by omega⟩ = ⟨i + 1, hi⟩ from Fin.ext (Nat.mod_eq_of_lt hi),
          ih (by omega), Nat.mod_eq_of_lt hi] at hstep; exact hstep
    · exfalso; have h1 := hr ⟨0, by omega⟩
      have h1lt : finSucc (by omega) (⟨0, by omega⟩ : Fin len) = (⟨1, by omega⟩ : Fin len) :=
        Fin.ext (Nat.mod_eq_of_lt (by omega : 1 < len))
      rw [hpos0_zero, h1lt] at h1
      have hp1 : pos ⟨1, by omega⟩ = len - 1 := by simpa [Nat.mod_eq_of_lt (by omega : len - 1 < len)] using h1
      rw [show c ⟨1, by omega⟩ = spec.cycleVert cid (len - 1) by simpa [hp1] using hpos_eq ⟨1, by omega⟩] at hw_adj
      obtain ⟨q, hq, hwq⟩ := hnbr_in (len - 1) (by omega) (by omega) w hw_adj; exact hnot_w q hq hwq
  exact ⟨cid, hex₀, by simpa [cf, hfwd_only ⟨1, by omega⟩, spec.cycleVert_one] using hpos_eq ⟨1, by omega⟩,
    by simpa [hpos0_zero] using hc0_eq, hck_eq, fun i => by simpa [hfwd_only i] using hpos_eq i⟩

/-! ### Part 3A: Unified Repaired `MAT`, `MBT`, `MATd`, and `MBTd` Families -/

/-- Effective slot count at `0`-based layer `j` in `MBT` / `MBTd`: `1` at root, `max 1 s` else. -/
def mbtSlots (s j : Nat) : Nat := if j = 0 then 1 else max 1 s

/-- Undirected cycle length (`0` when `j % 2 = 1`, `repairedCycleLen` when `j % 2 = 0`). -/
def mbtUCycleLen (j idx : Nat) : Nat := if j % 2 = 0 then repairedCycleLen j (decide (idx % 2 = 1)) else 0

/-- Directed cycle length (`5, 7, 11, 13`) for `MATd` / `MBTd` (`[CLV18-E7]`). -/
def mbtdCycleLen (j idx : Nat) : Nat :=
  if j = 0 then 5 else if j % 2 = 1 then 7 else if idx % 2 = 0 then 11 else 13

/-- Shared 4-level block-cycle vertex list generator `(j, idx, slot, pos)`. -/
def quadVertList (nLayers : Nat) (nBlocks nSlots : Nat → Nat) (posList : Nat → Nat → List Nat) :
    List (Nat × Nat × Nat × Nat) :=
  (List.range nLayers).flatMap fun j => (List.range (nBlocks j)).flatMap fun idx =>
    (List.range (nSlots j)).flatMap fun slot => (posList j idx).map fun pos => (j, idx, slot, pos)

/-- Raw vertex tuple list for undirected `MBT h s`. -/
def mbtVertList (h s : Nat) : List (Nat × Nat × Nat × Nat) :=
  quadVertList (2 * h + 1) atLayerSize (mbtSlots s) fun j idx =>
    if j % 2 = 0 then List.range (mbtUCycleLen j idx + 1) else [1]

/-- Raw vertex tuple list for directed `MBTd h s`. -/
def mbtdVertList (h s : Nat) : List (Nat × Nat × Nat × Nat) :=
  quadVertList (2 * h + 1) atLayerSize (mbtSlots s) fun j idx => List.range (mbtdCycleLen j idx)

private theorem mem_quadVertList_iff (nLayers : Nat) (nBlocks nSlots : Nat → Nat)
    (posList : Nat → Nat → List Nat) (j idx slot pos : Nat) :
    (j, idx, slot, pos) ∈ quadVertList nLayers nBlocks nSlots posList ↔
      j < nLayers ∧ idx < nBlocks j ∧ slot < nSlots j ∧ pos ∈ posList j idx := by
  unfold quadVertList; simp only [List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  exact ⟨fun ⟨_, hj, _, hi, _, hs, _, hp, rfl, rfl, rfl, rfl⟩ => ⟨hj, hi, hs, hp⟩,
    fun ⟨hj, hi, hs, hp⟩ => ⟨j, hj, idx, hi, slot, hs, pos, hp, rfl, rfl, rfl, rfl⟩⟩

/-- Membership equivalence for `mbtVertList`. -/
theorem mem_mbtVertList_iff (h s j idx slot pos : Nat) :
    (j, idx, slot, pos) ∈ mbtVertList h s ↔ j < 2 * h + 1 ∧ idx < atLayerSize j ∧
      slot < mbtSlots s j ∧ if j % 2 = 0 then pos < mbtUCycleLen j idx + 1 else pos = 1 := by
  unfold mbtVertList; rw [mem_quadVertList_iff]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => by split_ifs <;> simp

/-- Membership equivalence for `mbtdVertList`. -/
theorem mem_mbtdVertList_iff (h s j idx slot pos : Nat) :
    (j, idx, slot, pos) ∈ mbtdVertList h s ↔
      j < 2 * h + 1 ∧ idx < atLayerSize j ∧ slot < mbtSlots s j ∧ pos < mbtdCycleLen j idx := by
  unfold mbtdVertList; rw [mem_quadVertList_iff]; simp

private theorem nodup_flatMap_range {α : Type} (n : Nat) (f : Nat → List α) (hf : ∀ i, (f i).Nodup)
    (hdisj : ∀ i₁ i₂ x, i₁ ≠ i₂ → x ∈ f i₁ → x ∈ f i₂ → False) : ((List.range n).flatMap f).Nodup :=
  List.nodup_flatMap.mpr ⟨fun i _ => hf i, List.nodup_range.pairwise_of_forall_ne
    fun i₁ _ i₂ _ hne => List.disjoint_left.mpr fun _ h1 h2 => hdisj i₁ i₂ _ hne h1 h2⟩

private theorem quadVertList_nodup (n1 : Nat) (n2 n3 : Nat → Nat) (l4 : Nat → Nat → List Nat)
    (hl4 : ∀ j idx, (l4 j idx).Nodup) : (quadVertList n1 n2 n3 l4).Nodup := by
  unfold quadVertList
  refine nodup_flatMap_range n1 _ (fun j => nodup_flatMap_range (n2 j) _ (fun idx =>
    nodup_flatMap_range (n3 j) _ (fun _ => (hl4 j idx).map fun a b h => by
      injection h with _ h; injection h with _ h; injection h) ?_) ?_) ?_
  · intro _ _ x hne h1 h2; simp only [List.mem_map] at h1 h2; obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h2⟩ := h2
    exact hne (by injection h2 with _ h; injection h with _ h; injection h with h; exact h.symm)
  · intro _ _ x hne h1 h2; simp only [List.mem_flatMap, List.mem_map] at h1 h2; obtain ⟨_, _, _, _, rfl⟩ := h1
    obtain ⟨_, _, _, _, h2⟩ := h2; exact hne (by injection h2 with _ h; injection h with h; exact h.symm)
  · intro _ _ x hne h1 h2; simp only [List.mem_flatMap, List.mem_map] at h1 h2; obtain ⟨_, _, _, _, _, _, rfl⟩ := h1
    obtain ⟨_, _, _, _, _, _, h2⟩ := h2; exact hne (by injection h2 with h; exact h.symm)

/-- `mbtVertList h s` is duplicate-free. -/
theorem mbtVertList_nodup (h s : Nat) : (mbtVertList h s).Nodup :=
  quadVertList_nodup (2 * h + 1) atLayerSize (mbtSlots s) _ fun j _ =>
    if hj : j % 2 = 0 then by simp [hj]; exact List.nodup_range else by simp [hj]

/-- `mbtdVertList h s` is duplicate-free. -/
theorem mbtdVertList_nodup (h s : Nat) : (mbtdVertList h s).Nodup :=
  quadVertList_nodup (2 * h + 1) atLayerSize (mbtSlots s) _ fun _ _ => List.nodup_range

private theorem length_flatMap_le {α β : Type} (xs : List α) (f : α → List β) (M : Nat)
    (hf : ∀ x ∈ xs, (f x).length ≤ M) : (xs.flatMap f).length ≤ xs.length * M := by
  induction xs with | nil => simp | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; rw [Nat.add_comm]
    exact Nat.add_le_add (ih fun y hy => hf y (List.mem_cons_of_mem _ hy)) (hf x (List.mem_cons_self ..))

private theorem quadVertList_length_le (n1 B2 B3 B4 : Nat) (n2 n3 : Nat → Nat) (l4 : Nat → Nat → List Nat)
    (h2 : ∀ j < n1, n2 j ≤ B2) (h3 : ∀ j < n1, n3 j ≤ B3) (h4 : ∀ j < n1, ∀ idx, (l4 j idx).length ≤ B4) :
    (quadVertList n1 n2 n3 l4).length ≤ n1 * B2 * B3 * B4 := by
  unfold quadVertList
  have hm : ((List.range n1).flatMap fun j => (List.range (n2 j)).flatMap fun idx =>
      (List.range (n3 j)).flatMap fun slot => (l4 j idx).map fun pos => (j, idx, slot, pos)).length ≤
      (List.range n1).length * (B2 * (B3 * B4)) :=
    length_flatMap_le _ _ _ fun j hj => by
      rw [List.mem_range] at hj
      have hm2 : ((List.range (n2 j)).flatMap fun idx => (List.range (n3 j)).flatMap fun slot =>
          (l4 j idx).map fun pos => (j, idx, slot, pos)).length ≤ (List.range (n2 j)).length * (B3 * B4) :=
        length_flatMap_le _ _ _ fun idx _ =>
          (length_flatMap_le (List.range (n3 j)) _ B4 fun _ _ => by rw [List.length_map]; exact h4 j hj idx).trans
            (by rw [List.length_range]; exact Nat.mul_le_mul_right _ (h3 j hj))
      rw [List.length_range] at hm2; exact hm2.trans (Nat.mul_le_mul_right _ (h2 j hj))
  rw [List.length_range] at hm; exact hm.trans (Nat.le_of_eq (by ring))

/-- Polynomial vertex bound on `mbtVertList h s`. -/
theorem mbtVertList_length_le (h s : Nat) : (mbtVertList h s).length ≤ (2 * h + 1) * 2 ^ h * max 1 s * (4 * h + 4) :=
  quadVertList_length_le (2 * h + 1) (2 ^ h) (max 1 s) (4 * h + 4) atLayerSize (mbtSlots s) _
    (fun j _ => Nat.pow_le_pow_right (by omega) (by omega)) (fun j _ => by unfold mbtSlots; split_ifs <;> omega)
    (fun _ _ _ => by
      split_ifs with h0
      · simp only [List.length_range, mbtUCycleLen, h0, ↓reduceIte]; unfold repairedCycleLen; split_ifs <;> omega
      · simp)

/-- Polynomial vertex bound on `mbtdVertList h s`. -/
theorem mbtdVertList_length_le (h s : Nat) : (mbtdVertList h s).length ≤ (2 * h + 1) * 2 ^ h * max 1 s * 13 :=
  quadVertList_length_le (2 * h + 1) (2 ^ h) (max 1 s) 13 atLayerSize (mbtSlots s) _
    (fun j _ => Nat.pow_le_pow_right (by omega) (by omega)) (fun j _ => by unfold mbtSlots; split_ifs <;> omega)
    (fun _ _ _ => by simp only [List.length_range]; unfold mbtdCycleLen; split_ifs <;> omega)

private def enumSub {V : Type} [DecidableEq V] (xs : List V) (hnodup : xs.Nodup) :
    { v : V // v ∈ xs } ≃ Fin xs.length :=
  (enumEquiv xs.attach (fun v => List.mem_attach _ v)
    (List.nodup_attach.mpr hnodup)).trans (finCongr List.length_attach)

/-- Computable equivalence between valid `MBT h s` tuples and `Fin (mbtVertList h s).length`. -/
def mbtEnum (h s : Nat) : { v : Nat × Nat × Nat × Nat // v ∈ mbtVertList h s } ≃ Fin (mbtVertList h s).length :=
  enumSub (mbtVertList h s) (mbtVertList_nodup h s)

/-- Computable equivalence between valid `MBTd h s` tuples and `Fin (mbtdVertList h s).length`. -/
def mbtdEnum (h s : Nat) : { v : Nat × Nat × Nat × Nat // v ∈ mbtdVertList h s } ≃ Fin (mbtdVertList h s).length :=
  enumSub (mbtdVertList h s) (mbtdVertList_nodup h s)

/-- Shared core tree-edge predicate for `MBT` (`corePos = 1`) and `MBTd` (`corePos = 0`). -/
def treeCoreAdjB (corePos : Nat) (u v : Nat × Nat × Nat × Nat) : Bool :=
  u.2.2.2 == corePos && v.2.2.2 == corePos && v.1 == u.1 + 1 &&
    ((u.1 % 2 == 0 && v.2.1 == u.2.1) ||
      (u.1 % 2 == 1 && (v.2.1 == 2 * u.2.1 || v.2.1 == 2 * u.2.1 + 1) && v.2.2.1 == u.2.2.1))
/-- Oriented raw adjacency predicate for undirected `MBT h s` (`MAT h` at `s = 1`). -/
def mbtAdjB (u v : Nat × Nat × Nat × Nat) : Bool :=
  treeCoreAdjB 1 u v || (u.1 % 2 == 0 && u.1 == v.1 && u.2.1 == v.2.1 && u.2.2.1 == v.2.2.1 &&
    (let L := mbtUCycleLen u.1 u.2.1
     (u.2.2.2 == 0 && v.2.2.2 == L) || (u.2.2.2 < L && v.2.2.2 == (u.2.2.2 + 1) % L)))

/-- Directed raw adjacency predicate for `MBTd h s` (`MATd h` at `s = 1`). -/
def mbtdAdjB (u v : Nat × Nat × Nat × Nat) : Bool :=
  treeCoreAdjB 0 u v ||
  (u.1 == v.1 && u.2.1 == v.2.1 && u.2.2.1 == v.2.2.1 && v.2.2.2 == (u.2.2.2 + 1) % mbtdCycleLen u.1 u.2.1)

/-- Repaired undirected Modified Block Tree `MBT_{2h+1, s}` (`[CLV18-E1]`, `[CLV18-E8]`). -/
def MBT (h s : Nat) : UGraph := mkUGraphFromAdj (mbtEnum h s) (mbtVertList h s).attach fun u v => mbtAdjB u.1 v.1

/-- Repaired undirected Modified Alternating-Unary-Binary Tree `MAT_{2h+1} = MBT_{2h+1, 1}`. -/
def MAT (h : Nat) : UGraph := MBT h 1

/-- Directed Modified Block Tree `MBT^d_{2h+1, s}` (`1 ≤ h`, `[CLV18-E7]`). -/
def MBTd (h s : Nat) : DGraph := mkDGraphFromAdj (mbtdEnum h s) (mbtdVertList h s).attach fun u v => mbtdAdjB u.1 v.1

/-- Directed Modified Alternating-Unary-Binary Tree `MAT^d_{2h+1} = MBT^d_{2h+1, 1}`. -/
def MATd (h : Nat) : DGraph := MBTd h 1

private theorem root_mem_mbtVertList (h s : Nat) : (0, 0, 0, 1) ∈ mbtVertList h s := (mem_mbtVertList_iff ..).mpr
  ⟨by omega, by simp [atLayerSize], by simp [mbtSlots], by simp [mbtUCycleLen, repairedCycleLen]⟩

private theorem root_mem_mbtdVertList (h s : Nat) : (0, 0, 0, 0) ∈ mbtdVertList h s := (mem_mbtdVertList_iff ..).mpr
  ⟨by omega, by simp [atLayerSize], by simp [mbtSlots], by simp [mbtdCycleLen]⟩

/-- Construct vertex index in `Fin (MBT h s).numV` from coordinates `(j, idx, slot, pos)`. -/
def mbtVertex (h s j idx slot pos : Nat) : Fin (MBT h s).numV :=
  if hv : (j, idx, slot, pos) ∈ mbtVertList h s then mbtEnum h s ⟨_, hv⟩
  else mbtEnum h s ⟨(0, 0, 0, 1), root_mem_mbtVertList h s⟩

/-- Decode `v : Fin (MBT h s).numV` to its canonical raw tuple `(j, idx, slot, pos)`. -/
def mbtDecode (h s : Nat) (v : Fin (MBT h s).numV) : Nat × Nat × Nat × Nat := ((mbtEnum h s).symm v).1

/-- Decoded tuple membership for `mbtDecode`. -/
theorem mbtDecode_mem (h s : Nat) (v : Fin (MBT h s).numV) :
    mbtDecode h s v ∈ mbtVertList h s := ((mbtEnum h s).symm v).2

/-- Exact decoding of valid `mbtVertex` coordinates. -/
theorem mbtDecode_mbtVertex {h s j idx slot pos : Nat} (hv : (j, idx, slot, pos) ∈ mbtVertList h s) :
    mbtDecode h s (mbtVertex h s j idx slot pos) = (j, idx, slot, pos) := by simp [mbtDecode, mbtVertex, hv]

/-- Exact adjacency characterization on `MBT h s`. -/
theorem MBT_adj_iff (h s : Nat) (u v : Fin (MBT h s).numV) : (MBT h s).adj u v = true ↔
    mbtAdjB (mbtDecode h s u) (mbtDecode h s v) = true ∨ mbtAdjB (mbtDecode h s v) (mbtDecode h s u) = true := by
  have hadj := mkUGraphFromAdj_adj_iff (mbtEnum h s) (mbtVertList h s).attach (fun x => List.mem_attach _ x)
    (fun a b => mbtAdjB a.1 b.1) ((mbtEnum h s).symm u) ((mbtEnum h s).symm v)
  rw [(mbtEnum h s).apply_symm_apply u, (mbtEnum h s).apply_symm_apply v] at hadj; exact hadj

/-- Construct vertex index in `Fin (MBTd h s).numV` from coordinates `(j, idx, slot, pos)`. -/
def mbtdVertex (h s j idx slot pos : Nat) : Fin (MBTd h s).numV :=
  if hv : (j, idx, slot, pos) ∈ mbtdVertList h s then mbtdEnum h s ⟨_, hv⟩
  else mbtdEnum h s ⟨(0, 0, 0, 0), root_mem_mbtdVertList h s⟩

/-- Decode `v : Fin (MBTd h s).numV` to its canonical raw tuple `(j, idx, slot, pos)`. -/
def mbtdDecode (h s : Nat) (v : Fin (MBTd h s).numV) : Nat × Nat × Nat × Nat := ((mbtdEnum h s).symm v).1

/-- Decoded tuple membership for `mbtdDecode`. -/
theorem mbtdDecode_mem (h s : Nat) (v : Fin (MBTd h s).numV) :
    mbtdDecode h s v ∈ mbtdVertList h s := ((mbtdEnum h s).symm v).2

/-- Exact decoding of valid `mbtdVertex` coordinates. -/
theorem mbtdDecode_mbtdVertex {h s j idx slot pos : Nat} (hv : (j, idx, slot, pos) ∈ mbtdVertList h s) :
    mbtdDecode h s (mbtdVertex h s j idx slot pos) = (j, idx, slot, pos) := by simp [mbtdDecode, mbtdVertex, hv]

/-- Exact adjacency characterization on `MBTd h s`. -/
theorem MBTd_adj_iff (h s : Nat) (u v : Fin (MBTd h s).numV) :
    (MBTd h s).adj u v = true ↔ mbtdAdjB (mbtdDecode h s u) (mbtdDecode h s v) = true := by
  have hadj := mkDGraphFromAdj_adj_iff (mbtdEnum h s) (mbtdVertList h s).attach (fun x => List.mem_attach _ x)
    (fun a b => mbtdAdjB a.1 b.1) ((mbtdEnum h s).symm u) ((mbtdEnum h s).symm v)
  rw [(mbtdEnum h s).apply_symm_apply u, (mbtdEnum h s).apply_symm_apply v] at hadj; exact hadj

end PNP.CLV18SpikedBlockTreeCore
