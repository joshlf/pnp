/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Krajicek97SemanticProofLBTheorem
import PNP.ResXorLinearAlgebraCore
import PNP.AC02FregeResXorSim

set_option autoImplicit false

/-!
# Krajíček (2018) & Krajíček–Oliveira (2018): Randomized Feasible Interpolation & Monotone `CLO`s

Formalizes Randomized Feasible Interpolation (Randomized FI), Monotone Circuits with a Local Oracle
(`CLO`), Clique–Coloring upper/lower bounds and depth-2 locality phase transitions, and explicit
Tseitin collapse scoping on `R(LIN/𝔽₂)`:

1. **Section 1 — Krajíček (2018) Randomized KW Games, Monotone `CLO`s, `ApproxMCC`, & Randomized FI:**
   `UnitFrac` (`μ ∈ [0, 1]`), `StepRandKWProtocol`/`RandKWProtocol` with error-pushing to leaves
   (`randKW_push_errors_to_leaves`, contrasted with deterministic `CommDAGProtocol` in
   `randKW_zero_err_vs_det_commDAG`), `MonotoneCLO` with fixed-oracle monotonicity, global/per-query
   `μ`-locality, and exact reduction to `MonotoneCircuit` at `μ = 0`, plus `ApproxMCC` and
   Randomized FI (`krajicek18_rand_fi_approx`, `krajicek18_rand_fi_to_clo`, `krajicek18_rr_to_clo`,
   `krajicek18_rand_cpStar_to_clo`).
2. **Section 2 — Krajíček–Oliveira (2018) Clique–Coloring `CLO` Phase Transitions & Lower Bounds:**
   Graph Clique–Coloring pair `U_{n,k}` vs. `V_{n,k}`, oracle-lifted `F^⋆` (`cloToLiftedCircuit`,
   `liftedStar_sep_iff`), exact depth-2 `μ` phase transitions on `U_{n,3}` vs. `V_{n,3}` (`O(1)` at
   large `μ`, exact `Θ(n^2)` on `1/2 ≤ μ < 1`, exact `Θ(n^3)` on `0 ≤ μ < 1/2`), `A_1` `n^{O(√k)}`
   upper bound, matching `A_d` depth-2 `n^{Ω(√k)}` lower bound, and approximate Alon–Boppana
   exponential (`2^{t - 1}`) and superpolynomial lower bounds for restricted-local-oracle
   `MonotoneCLO`s at `μ ≤ 1/50` bridging `alon_boppana_superpoly_clique_coloring_lb`.
3. **Section 3 — Explicit Tseitin Collapse Scoping on `R(LIN/𝔽₂)` & `AC⁰[2]`-Frege:**
   Bridges `PNP.ResXorLinearAlgebraCore` and `PNP.AC02FregeResXorSim` to prove polynomial
   `DAGResXorProof` refutations of dual-certified `𝔽₂` linear systems and `gridTseitinCNF`
   (`f2LinearSystem_dagResXor_poly_refutation`, `gridTseitin_dagResXor_poly_refutation`,
   `tseitin_collapse_vs_clique_coloring_clo_scoping`), scoping Randomized FI / `CLO` lower bounds
   to Clique–Coloring rather than Tseitin.

## Literature & Prior-Art Attribution
- **Jan Krajíček (2018):** *Randomized feasible interpolation and monotone circuits with a local
  oracle*, *J. Math. Logic* 18(2):1850012, `doi:10.1142/S0219061318500125`, `arXiv:1611.08680`.
- **Jan Krajíček & Igor C. Oliveira (2018):** *On monotone circuits with local oracles*, *CJTCS*,
  `arXiv:1704.06241`.
- **Jan Krajíček (1997):** *Interpolation Theorems, Lower Bounds for Proof Systems, and
  Independence Results for Bounded Arithmetic*, *J. Symb. Logic* 62(2):457–486, `doi:10.2307/2275541`.
- **Noga Alon & Ravi B. Boppana (1987):** *The Monotone Circuit Complexity of Boolean Functions*,
  *Combinatorica* 7(1):1–22, `doi:10.1007/BF02579196`.
- **Prior-art note:** `https://github.com/cslib-community/cslib-frontier`
  (`LinearEquationalCalculus/Interpolation.lean`) formalizes deterministic Krajíček (1997) feasible
  interpolation only; the randomized FI, error-pushing, monotone `CLO`, phase-transition, and
  Tseitin-scoping results here are mechanized independently in this repository.
-/

namespace PNP.KrajicekOliveiraRandFIAndCLOCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.MonotoneKWAndRazborovBarrier
open PNP.AlonBoppanaSunflowerApproxCore
open PNP.Krajicek97CommInterpCore
open PNP.Krajicek97MonotoneFeasInterpCore
open PNP.Krajicek97SemanticProofLBTheorem
open PNP.ResXorLinearAlgebraCore
open PNP.AC02FregeWRPBarrier

/-! ## Section 1: Krajíček (2018) Randomized KW Games, Monotone `CLO`s, `ApproxMCC`, & Randomized FI -/

/-- Constructive rational parameter `μ = num / den ∈ [0, 1]` for locality and error bounds. -/
structure UnitFrac where
  -- Numerator `num ≤ den`.
  num : Nat
  -- Strictly positive denominator `0 < den`.
  den : Nat
  -- Proof that `0 < den`.
  den_pos : 0 < den
  -- Proof that `num ≤ den` (so `μ ∈ [0, 1]`).
  num_le_den : num ≤ den
  deriving DecidableEq

/-- Zero parameter `0 / 1`. -/
def UnitFrac.zero : UnitFrac := ⟨0, 1, Nat.one_pos, Nat.zero_le 1⟩
/-- Unit parameter `1 / 1`. -/
def UnitFrac.one : UnitFrac := ⟨1, 1, Nat.one_pos, Nat.le_refl 1⟩
/-- Half parameter `1 / 2`. -/
def UnitFrac.half : UnitFrac := ⟨1, 2, by decide, by decide⟩
/-- Locality threshold `1 / 50` for monotone `CLO` lower bounds. -/
def UnitFrac.oneFiftieth : UnitFrac := ⟨1, 50, by decide, by decide⟩
/-- Cross-multiplied order `μ₁ ≤ μ₂` on `UnitFrac`. -/
def UnitFrac.le (μ₁ μ₂ : UnitFrac) : Prop := μ₁.num * μ₂.den ≤ μ₂.num * μ₁.den
/-- Strict cross-multiplied order `μ₁ < μ₂` on `UnitFrac`. -/
def UnitFrac.lt (μ₁ μ₂ : UnitFrac) : Prop := μ₁.num * μ₂.den < μ₂.num * μ₁.den

/-- Any counting ratio `a * μ₁.den ≤ μ₁.num * b` weakens monotonically along `μ₁ ≤ μ₂`. -/
theorem UnitFrac.ratio_mono {a b : Nat} {μ₁ μ₂ : UnitFrac}
    (hle : μ₁.le μ₂) (h : a * μ₁.den ≤ μ₁.num * b) : a * μ₂.den ≤ μ₂.num * b :=
  Nat.le_of_mul_le_mul_right (calc (a * μ₂.den) * μ₁.den = (a * μ₁.den) * μ₂.den := by ac_rfl
    _ ≤ (μ₁.num * b) * μ₂.den := Nat.mul_le_mul_right μ₂.den h
    _ = (μ₁.num * μ₂.den) * b := by ac_rfl
    _ ≤ (μ₂.num * μ₁.den) * b := Nat.mul_le_mul_right b hle
    _ = (μ₂.num * b) * μ₁.den := by ac_rfl) μ₁.den_pos

/-- Canonical finite-predicate counter on `Fin m` using `Classical.decPred` uniformly. -/
noncomputable def countFin {m : Nat} (p : Fin m → Prop) : Nat :=
  @Finset.card (Fin m) (@Finset.filter (Fin m) p (Classical.decPred p) Finset.univ)

private theorem countFin_eq_card {m : Nat} (p : Fin m → Prop) [DecidablePred p] :
    countFin p = ((Finset.univ : Finset (Fin m)).filter p).card := by dsimp only [countFin]; congr 1; ext r; simp

private theorem countFin_mono {m : Nat} {p q : Fin m → Prop} (h : ∀ r, p r → q r) : countFin p ≤ countFin q := by
  classical
  rw [countFin_eq_card, countFin_eq_card]
  exact Finset.card_le_card fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ r, h r (Finset.mem_filter.mp hr).2⟩

private theorem card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] : (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h => h.elim And.left And.left, fun h => ?_⟩
    by_cases hp : p x <;> [exact Or.inl ⟨h, hp⟩; exact Or.inr ⟨h, hp⟩]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-! ### Randomized Karchmer–Wigderson Protocols & Error-Pushing to Leaves -/

/-- A randomized DAG communication protocol (`StepRandKWProtocol α β n m`) over `m > 0` uniform
random coins `r : Fin m`, where each DAG node `k < S` runs a coin-indexed local protocol tree. -/
structure StepRandKWProtocol (α β : Type) (n m : Nat) where
  -- Strictly positive coin-space cardinality `m > 0`.
  m_pos : 0 < m
  -- Topologically ordered randomized local trees `0, …, S - 1`.
  nodes : List (Fin m → DetCommProto α β (CommDAGLeaf n))
  -- Designated start node index.
  root : Nat
  -- Root lies inside `nodes`.
  root_lt : root < nodes.length

/-- Number of DAG nodes `S` in a `StepRandKWProtocol`. -/
def StepRandKWProtocol.size {α β : Type} {n m : Nat} (P : StepRandKWProtocol α β n m) : Nat := P.nodes.length
/-- Every local tree in `P` communicates at most `c` bits on every coin outcome `r`. -/
def StepRandKWProtocol.MaxBits {α β : Type} {n m : Nat} (P : StepRandKWProtocol α β n m) (c : Nat) : Prop :=
  ∀ t ∈ P.nodes, ∀ r : Fin m, (t r).depth ≤ c
/-- Extract the deterministic `CommDAGProtocol` obtained by fixing coin outcome `r : Fin m`. -/
def StepRandKWProtocol.slice {α β : Type} {n m : Nat} (P : StepRandKWProtocol α β n m) (r : Fin m) :
    CommDAGProtocol α β n := ⟨P.nodes.map (fun t => t r), P.root, by simpa using P.root_lt⟩
/-- Every coin slice of `P` preserves DAG size. -/
theorem StepRandKWProtocol.slice_size {α β : Type} {n m : Nat} (P : StepRandKWProtocol α β n m) (r : Fin m) :
    (P.slice r).size = P.size := by simp [StepRandKWProtocol.slice, StepRandKWProtocol.size, CommDAGProtocol.size]
/-- Every coin slice of `P` preserves the bit bound `MaxBits c`. -/
theorem StepRandKWProtocol.slice_maxBits {α β : Type} {n m c : Nat} (P : StepRandKWProtocol α β n m)
    (hbits : P.MaxBits c) (r : Fin m) : (P.slice r).MaxBits c := by
  intro t ht; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp ht; exact hbits f hf r

/-- Single-step validity predicate at node `k` under coin `r` for input pair `(a, b)`. -/
def StepGood {α β : Type} {n : Nat} (pa : α → Assignment n) (pb : β → Assignment n)
    (X : Nat → α → Prop) (Y : Nat → β → Prop)
    (k : Nat) (t : DetCommProto α β (CommDAGLeaf n)) (a : α) (b : β) : Prop :=
  match t.run a b with
  | .out i => pa a i = true ∧ pb b i = false
  | .const _ => False
  | .goto j => j < k ∧ X j a ∧ Y j b

/-- Per-node internal-step error budget: invariants `(X, Y)` cover `U × V` at `P.root`, and at
every node `k < P.size` with `X k a ∧ Y k b`, at most `errPerNode` coins violate `StepGood`. -/
def StepRandKWProtocol.HasStepErrorBound {α β : Type} {n m : Nat}
    (P : StepRandKWProtocol α β n m) (pa : α → Assignment n) (pb : β → Assignment n)
    (U : α → Prop) (V : β → Prop) (errPerNode : Nat) : Prop :=
  ∃ (X : Nat → α → Prop) (Y : Nat → β → Prop),
    (∀ a, U a → X P.root a) ∧ (∀ b, V b → Y P.root b) ∧
    ∀ (k : Nat) (hk : k < P.nodes.length) (a : α) (b : β),
      X k a → Y k b →
      countFin (fun r : Fin m => ¬ StepGood pa pb X Y k ((P.nodes[k]'hk) r) a b) ≤ errPerNode

/-- **Leaf-Error-Only Randomized KW Protocol (`RandKWProtocol α β n m`):**
A uniform coin-indexed family of deterministic `CommDAGProtocol`s equipped with a fallback leaf
coordinate `fallback : Fin n` so that every execution terminates at a leaf and errors occur ONLY
at leaf outputs. -/
structure RandKWProtocol (α β : Type) (n m : Nat) where
  -- Strictly positive coin-space cardinality `m > 0`.
  m_pos : 0 < m
  -- Coin-indexed deterministic communication DAG protocols.
  protos : Fin m → CommDAGProtocol α β n
  -- Fallback leaf coordinate emitted if an internal transition aborts.
  fallback : Fin n

/-- Total leaf execution of `R` on coin `r` and inputs `(a, b)`: always returns a leaf `Fin n`. -/
def RandKWProtocol.execLeaf {α β : Type} {n m : Nat}
    (R : RandKWProtocol α β n m) (r : Fin m) (a : α) (b : β) : Fin n :=
  match (R.protos r).exec a b ((R.protos r).root + 1) (R.protos r).root with
  | some i => i
  | none => R.fallback

/-- Number of coins `r : Fin m` on which `R.execLeaf r a b` fails to witness `(pa a, pb b)`. -/
noncomputable def RandKWProtocol.leafErrCount {α β : Type} {n m : Nat}
    (R : RandKWProtocol α β n m)
    (pa : α → Assignment n) (pb : β → Assignment n) (a : α) (b : β) : Nat :=
  countFin fun r : Fin m => ¬ (pa a (R.execLeaf r a b) = true ∧ pb b (R.execLeaf r a b) = false)

/-- Leaf-error correctness specification for `RandKWProtocol`. -/
def RandKWProtocol.SolvesWithLeafErr {α β : Type} {n m : Nat}
    (R : RandKWProtocol α β n m) (pa : α → Assignment n) (pb : β → Assignment n)
    (U : α → Prop) (V : β → Prop) (errBound : Nat) : Prop :=
  ∀ a b, U a → V b → R.leafErrCount pa pb a b ≤ errBound

/-- Push internal errors to leaves by slicing `P` across coins and absorbing aborts into
`fallback`. -/
def StepRandKWProtocol.toLeafErrorProtocol {α β : Type} {n m : Nat}
    (P : StepRandKWProtocol α β n m) (fallback : Fin n) : RandKWProtocol α β n m :=
  ⟨P.m_pos, fun r => P.slice r, fallback⟩

private theorem slice_exec_of_all_good {α β : Type} {n m : Nat}
    (P : StepRandKWProtocol α β n m) (pa : α → Assignment n) (pb : β → Assignment n)
    (X : Nat → α → Prop) (Y : Nat → β → Prop) (r : Fin m) (a : α) (b : β) :
    ∀ (fuel k : Nat), k < fuel → k < P.nodes.length → X k a → Y k b →
      (∀ (j : Nat) (hj : j < P.nodes.length), j ≤ k → X j a → Y j b →
        StepGood pa pb X Y j ((P.nodes[j]'hj) r) a b) →
      ∃ i : Fin n, (P.slice r).exec a b fuel k = some i ∧ pa a i = true ∧ pb b i = false
  | 0, k, hk, _, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | fuel + 1, k, hkf, hklen, hXk, hYk, hgood => by
      dsimp only [CommDAGProtocol.exec, StepRandKWProtocol.slice]
      have hkmap : k < (P.nodes.map (fun t => t r)).length := by simpa using hklen
      rw [List.getElem?_eq_getElem hkmap, List.getElem_map]
      have hg := hgood k hklen (Nat.le_refl k) hXk hYk
      dsimp only [StepGood] at hg
      cases hres : ((P.nodes[k]'hklen) r).run a b with
      | out i => simp only [hres] at hg ⊢; exact ⟨i, rfl, hg.1, hg.2⟩
      | const _ => rw [hres] at hg; exact False.elim hg
      | goto j =>
          simp only [hres] at hg ⊢
          exact slice_exec_of_all_good P pa pb X Y r a b fuel j (by omega)
            (Nat.lt_trans hg.1 hklen) hg.2.1 hg.2.2
            (fun j' hj' hle => hgood j' hj' (Nat.le_trans hle (Nat.le_of_lt hg.1)))

/-- **Krajíček (2018) Error-Pushing to Leaves (`randKW_push_errors_to_leaves`):**
Every `StepRandKWProtocol` of DAG size `S` and per-node internal error count `≤ e` compiles into a
leaf-error-only `RandKWProtocol` preserving DAG size `S` and communication bound `c` on every coin,
whose total leaf error count on every `(a, b) ∈ U × V` is at most `(P.root + 1) * e ≤ P.size * e`. -/
theorem randKW_push_errors_to_leaves {α β : Type} {n m c e : Nat}
    (P : StepRandKWProtocol α β n m) (fallback : Fin n)
    {pa : α → Assignment n} {pb : β → Assignment n} {U : α → Prop} {V : β → Prop}
    (hbits : P.MaxBits c) (herr : P.HasStepErrorBound pa pb U V e) :
    let R := P.toLeafErrorProtocol fallback
    (∀ r : Fin m, (R.protos r).size = P.size ∧ (R.protos r).MaxBits c) ∧
    R.SolvesWithLeafErr pa pb U V ((P.root + 1) * e) ∧
    R.SolvesWithLeafErr pa pb U V (P.size * e) := by
  classical
  obtain ⟨X, Y, hU, hV, hnodes⟩ := herr
  have hleaf : (P.toLeafErrorProtocol fallback).SolvesWithLeafErr pa pb U V ((P.root + 1) * e) := by
    intro a b ha hb; rw [RandKWProtocol.leafErrCount, countFin_eq_card]
    let badAt : Fin (P.root + 1) → Finset (Fin m) := fun j =>
      if _ : X j.val a ∧ Y j.val b then
        (Finset.univ : Finset (Fin m)).filter (fun r =>
          ¬ StepGood pa pb X Y j.val ((P.nodes[j.val]'(Nat.lt_of_lt_of_le j.isLt P.root_lt)) r) a b)
      else ∅
    have hsub : (Finset.univ : Finset (Fin m)).filter (fun r =>
        ¬ (pa a ((P.toLeafErrorProtocol fallback).execLeaf r a b) = true ∧
           pb b ((P.toLeafErrorProtocol fallback).execLeaf r a b) = false)) ⊆
        (Finset.univ : Finset (Fin (P.root + 1))).biUnion badAt := by
      intro r hr; have hfail := (Finset.mem_filter.mp hr).2; by_contra hnot
      have hall : ∀ (j : Nat) (hj : j < P.nodes.length), j ≤ P.root → X j a → Y j b →
          StepGood pa pb X Y j ((P.nodes[j]'hj) r) a b := fun j hj hle hXj hYj => by
        by_contra hbad
        refine hnot (Finset.mem_biUnion.mpr ⟨⟨j, Nat.lt_succ_of_le hle⟩, Finset.mem_univ _, ?_⟩)
        dsimp only [badAt]; rw [dite_eq_left_iff.mpr (fun h => False.elim (h ⟨hXj, hYj⟩))]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hbad⟩
      obtain ⟨i, hexec, hpa, hpb⟩ := slice_exec_of_all_good P pa pb X Y r a b
        (P.root + 1) P.root (Nat.lt_succ_self _) P.root_lt (hU a ha) (hV b hb) hall
      have hleafEq : (P.toLeafErrorProtocol fallback).execLeaf r a b = i := by
        dsimp only [RandKWProtocol.execLeaf, StepRandKWProtocol.toLeafErrorProtocol]
        change (match (P.slice r).exec a b (P.root + 1) P.root with | some x => x | none => fallback) = i
        rw [hexec]
      exact hfail (hleafEq ▸ ⟨hpa, hpb⟩)
    have hcard_each : ∀ j ∈ (Finset.univ : Finset (Fin (P.root + 1))), (badAt j).card ≤ e := by
      intro j _; dsimp only [badAt]; split_ifs with hXY
      · rw [← countFin_eq_card]; exact hnodes j.val (Nat.lt_of_lt_of_le j.isLt P.root_lt) a b hXY.1 hXY.2
      · simp
    calc _ ≤ ((Finset.univ : Finset (Fin (P.root + 1))).biUnion badAt).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin (P.root + 1))).card * e := card_biUnion_le_mul _ _ e hcard_each
      _ = (P.root + 1) * e := by simp
  exact ⟨fun r => ⟨P.slice_size r, P.slice_maxBits hbits r⟩, hleaf,
    fun a b ha hb => Nat.le_trans (hleaf a b ha hb) (Nat.mul_le_mul_right e P.root_lt)⟩

/-- **Contrast with Deterministic Raz–Wigderson / Krajíček (1997) `CommDAGProtocol`:**
Any deterministic `CommDAGProtocol` solving `(U, V)` lifts to a `1`-coin zero-error
`RandKWProtocol` (`leafErrCount = 0`) and compiles directly to a single exact `MonotoneCircuit` of
size `≤ P.size * 2 ^ c`. -/
theorem randKW_zero_err_vs_det_commDAG {α β : Type} {n c : Nat}
    (P : CommDAGProtocol α β n) (fallback : Fin n)
    {pa : α → Assignment n} {pb : β → Assignment n} {U : α → Prop} {V : β → Prop}
    (hbits : P.MaxBits c) (hsol : P.SolvesDisjointMono pa pb U V) :
    let R : RandKWProtocol α β n 1 := ⟨Nat.one_pos, fun _ => P, fallback⟩
    R.SolvesWithLeafErr pa pb U V 0 ∧
    ∃ C : MonotoneCircuit n, C.WellFormed ∧ C.size ≤ P.size * 2 ^ c ∧
      (∀ a, U a → C.eval (pa a) = true) ∧ (∀ b, V b → C.eval (pb b) = false) := by
  classical
  refine ⟨fun a b ha hb => ?_, ?_⟩
  · rw [RandKWProtocol.leafErrCount, countFin_eq_card]
    have hempty : (Finset.univ : Finset (Fin 1)).filter (fun r =>
        ¬ (pa a ((⟨Nat.one_pos, fun _ => P, fallback⟩ : RandKWProtocol α β n 1).execLeaf r a b) = true ∧
           pb b ((⟨Nat.one_pos, fun _ => P, fallback⟩ : RandKWProtocol α β n 1).execLeaf r a b) = false)) = ∅ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_not]
      obtain ⟨i, hexec, hpa, hpb⟩ := P.exec_solves hsol ha hb
      have hleaf : (⟨Nat.one_pos, fun _ => P, fallback⟩ : RandKWProtocol α β n 1).execLeaf r a b = i := by
        dsimp only [RandKWProtocol.execLeaf]; rw [hexec]
      exact hleaf ▸ ⟨hpa, hpb⟩
    rw [hempty, Finset.card_empty]
  · obtain ⟨hwf, _, hsz, hU, hV⟩ := commDAGProtocol_to_monotoneCircuit hsol
    exact ⟨P.toMonotoneCircuit, hwf, hsz c hbits, hU, hV⟩

/-! ### Monotone Circuits with a Local Oracle (`MonotoneCLO`) -/

/-- Wire of a monotone circuit with `q` local-oracle query inputs over `n` Boolean variables. -/
inductive CLOWire (n q : Nat) where
  -- Constant Boolean wire.
  | const (b : Bool)
  -- Positive monotone input wire `x_v`.
  | var (v : Fin n)
  -- Local-oracle query input wire `y_j`.
  | oracle (j : Fin q)
  -- Wire referencing earlier gate `idx`.
  | gate (idx : Nat)
  deriving DecidableEq, Repr

/-- Monotone binary gate (`and` or `or`) over `CLOWire n q`. -/
inductive CLOGate (n q : Nat) where
  -- Monotone conjunction gate.
  | and (l r : CLOWire n q)
  -- Monotone disjunction gate.
  | or (l r : CLOWire n q)
  deriving DecidableEq, Repr

/-- **Monotone Circuit with a Local Oracle (`MonotoneCLO n q`):**
A negation-free monotone DAG circuit over `n` Boolean inputs augmented with `q` oracle query wires
supplied by a local oracle `O : Assignment n → Fin q → Bool`. -/
structure MonotoneCLO (n q : Nat) where
  -- Topologically ordered sequence of monotone gates.
  gates : List (CLOGate n q)
  -- Designated output wire.
  output : CLOWire n q
  deriving DecidableEq, Repr

/-- Gate count (`C.gates.length`) of a `MonotoneCLO`. -/
def MonotoneCLO.size {n q : Nat} (C : MonotoneCLO n q) : Nat := C.gates.length
/-- Check that a `CLOWire` references only gate indices `< bound`. -/
def CLOWire.valid {n q : Nat} (bound : Nat) : CLOWire n q → Bool
  | .const _ => true | .var _ => true | .oracle _ => true | .gate idx => decide (idx < bound)
/-- Check that both inputs of a `CLOGate` reference only gate indices `< bound`. -/
def CLOGate.valid {n q : Nat} (bound : Nat) : CLOGate n q → Bool
  | .and l r => l.valid bound && r.valid bound | .or l r => l.valid bound && r.valid bound
/-- Acyclicity well-formedness of a `MonotoneCLO`. -/
def MonotoneCLO.WellFormed {n q : Nat} (C : MonotoneCLO n q) : Prop :=
  C.output.valid C.gates.length = true ∧ ∀ (i : Nat) (hi : i < C.gates.length), C.gates[i].valid i = true
/-- Evaluate a `CLOWire` given input `z`, fixed oracle answer vector `a`, and prior gate values. -/
def CLOWire.eval {n q : Nat} (z : Assignment n) (a : Fin q → Bool) (vals : List Bool) : CLOWire n q → Bool
  | .const b => b | .var v => z v | .oracle j => a j | .gate idx => vals.getD idx false
/-- Evaluate a `CLOGate` given input `z`, fixed oracle answer vector `a`, and prior gate values. -/
def CLOGate.eval {n q : Nat} (z : Assignment n) (a : Fin q → Bool) (vals : List Bool) : CLOGate n q → Bool
  | .and l r => l.eval z a vals && r.eval z a vals | .or l r => l.eval z a vals || r.eval z a vals
/-- Sequentially evaluate a list of `CLOGate`s with fixed oracle answer vector `a`. -/
def evalCLOGates {n q : Nat} (z : Assignment n) (a : Fin q → Bool) (gs : List (CLOGate n q)) (acc : List Bool) :
    List Bool := gs.foldl (fun vals g => vals ++ [g.eval z a vals]) acc
/-- Evaluate `C : MonotoneCLO n q` on input `z` with fixed oracle answer vector `a`. -/
def MonotoneCLO.evalFixed {n q : Nat} (C : MonotoneCLO n q) (a : Fin q → Bool) (z : Assignment n) : Bool :=
  C.output.eval z a (evalCLOGates z a C.gates [])
/-- Evaluate `C : MonotoneCLO n q` on input `z` using local oracle `O : Assignment n → Fin q → Bool`. -/
def MonotoneCLO.eval {n q : Nat} (C : MonotoneCLO n q) (O : Assignment n → Fin q → Bool) (z : Assignment n) : Bool :=
  C.evalFixed (O z) z
/-- Specialize a `CLOWire` by fixing oracle bits to constant vector `a`. -/
def CLOWire.specialize {n q : Nat} (a : Fin q → Bool) : CLOWire n q → MonoWire n
  | .const b => .const b | .var v => .var v | .oracle j => .const (a j) | .gate idx => .gate idx
/-- Specialize a `CLOGate` by fixing oracle bits to constant vector `a`. -/
def CLOGate.specialize {n q : Nat} (a : Fin q → Bool) : CLOGate n q → MonoGate n
  | .and l r => .and (l.specialize a) (r.specialize a) | .or l r => .or (l.specialize a) (r.specialize a)
/-- Specialize a `MonotoneCLO n q` at a fixed oracle vector `a` to an ordinary `MonotoneCircuit n`. -/
def MonotoneCLO.specialize {n q : Nat} (C : MonotoneCLO n q) (a : Fin q → Bool) : MonotoneCircuit n :=
  ⟨C.gates.map (CLOGate.specialize a), C.output.specialize a⟩
/-- Specialization preserves circuit size identically. -/
theorem MonotoneCLO.specialize_size {n q : Nat} (C : MonotoneCLO n q) (a : Fin q → Bool) :
    (C.specialize a).size = C.size := by simp [MonotoneCLO.specialize, MonotoneCircuit.size, MonotoneCLO.size]

private theorem cloWire_specialize_valid {n q : Nat} (a : Fin q → Bool) (b : Nat) :
    ∀ w : CLOWire n q, (w.specialize a).valid b = w.valid b
  | .const _ => rfl | .var _ => rfl | .oracle _ => rfl | .gate _ => rfl

private theorem cloGate_specialize_valid {n q : Nat} (a : Fin q → Bool) (b : Nat) :
    ∀ g : CLOGate n q, (g.specialize a).valid b = g.valid b
  | .and _ _ => by simp [CLOGate.specialize, MonoGate.valid, CLOGate.valid, cloWire_specialize_valid]
  | .or _ _ => by simp [CLOGate.specialize, MonoGate.valid, CLOGate.valid, cloWire_specialize_valid]

/-- Specialization preserves acyclicity well-formedness. -/
theorem MonotoneCLO.specialize_wf {n q : Nat} {C : MonotoneCLO n q} (a : Fin q → Bool)
    (hwf : C.WellFormed) : (C.specialize a).WellFormed := by
  refine ⟨?_, ?_⟩
  · dsimp only [MonotoneCLO.specialize]; rw [List.length_map, cloWire_specialize_valid]; exact hwf.1
  · intro i hi; dsimp only [MonotoneCLO.specialize] at hi ⊢
    rw [List.length_map] at hi; rw [List.getElem_map, cloGate_specialize_valid]; exact hwf.2 i hi

private theorem cloWire_specialize_eval {n q : Nat} (z : Assignment n) (a : Fin q → Bool)
    (vals : List Bool) : ∀ w : CLOWire n q, (w.specialize a).eval z vals = w.eval z a vals
  | .const _ => rfl | .var _ => rfl | .oracle _ => rfl | .gate _ => rfl

private theorem evalCLOGates_specialize {n q : Nat} (z : Assignment n) (a : Fin q → Bool) :
    ∀ (gs : List (CLOGate n q)) (acc : List Bool),
      evalMonoGates z (gs.map (CLOGate.specialize a)) acc = evalCLOGates z a gs acc
  | [], _ => rfl
  | g :: gs, acc => by
      have hg : (g.specialize a).eval z acc = g.eval z a acc := by
        cases g <;> simp [CLOGate.specialize, MonoGate.eval, CLOGate.eval, cloWire_specialize_eval]
      simp only [List.map_cons, evalMonoGates, evalCLOGates, List.foldl_cons, hg]
      exact evalCLOGates_specialize z a gs (acc ++ [g.eval z a acc])

/-- Evaluating `C.specialize a` equals `C.evalFixed a` identically on every input `z`. -/
theorem MonotoneCLO.specialize_eval {n q : Nat} (C : MonotoneCLO n q)
    (a : Fin q → Bool) (z : Assignment n) : (C.specialize a).eval z = C.evalFixed a z := by
  dsimp only [MonotoneCircuit.eval, MonotoneCLO.evalFixed, MonotoneCLO.specialize]
  rw [evalCLOGates_specialize, cloWire_specialize_eval]

/-- **Sound Fixed-Oracle Monotonicity of `MonotoneCLO`:** for any fixed oracle answer vector `a`,
`C.evalFixed a` is monotone increasing in the input assignment `z`. -/
theorem MonotoneCLO.evalFixed_monotone {n q : Nat} (C : MonotoneCLO n q) (a : Fin q → Bool)
    {z₁ z₂ : Assignment n} (hz : assignLe z₁ z₂) (h1 : C.evalFixed a z₁ = true) :
    C.evalFixed a z₂ = true := by
  rw [← C.specialize_eval a] at h1 ⊢; exact (C.specialize a).eval_monotone hz h1

/-- **Global `μ`-Locality of a Local Oracle (`IsGlobalLocalOracle`):**
There exists a fixed baseline oracle vector `a₀ : Fin q → Bool` from which `O` deviates on at most
a `μ`-fraction of `U` and at most a `μ`-fraction of `V`. -/
def IsGlobalLocalOracle {n q : Nat}
    (U V : Finset (Assignment n)) (O : Assignment n → Fin q → Bool) (μ : UnitFrac) : Prop :=
  ∃ a₀ : Fin q → Bool,
    (U.filter (fun u => O u ≠ a₀)).card * μ.den ≤ μ.num * U.card ∧
    (V.filter (fun v => O v ≠ a₀)).card * μ.den ≤ μ.num * V.card

/-- **Per-Query `μ`-Locality of a Local Oracle (`IsPerQueryLocalOracle`):**
There exists a baseline vector `a₀ : Fin q → Bool` such that every individual oracle bit `j`
deviates from `a₀ j` on at most a `μ`-fraction of `U` and at most a `μ`-fraction of `V`. -/
def IsPerQueryLocalOracle {n q : Nat}
    (U V : Finset (Assignment n)) (O : Assignment n → Fin q → Bool) (μ : UnitFrac) : Prop :=
  ∃ a₀ : Fin q → Bool, ∀ j : Fin q,
    (U.filter (fun u => O u j ≠ a₀ j)).card * μ.den ≤ μ.num * U.card ∧
    (V.filter (fun v => O v j ≠ a₀ j)).card * μ.den ≤ μ.num * V.card

/-- Global `μ`-locality implies per-query `μ`-locality. -/
theorem isPerQueryLocalOracle_of_global {n q : Nat}
    {U V : Finset (Assignment n)} {O : Assignment n → Fin q → Bool} {μ : UnitFrac}
    (h : IsGlobalLocalOracle U V O μ) : IsPerQueryLocalOracle U V O μ := by
  obtain ⟨a₀, hU, hV⟩ := h
  refine ⟨a₀, fun j => ⟨?_, ?_⟩⟩
  · exact Nat.le_trans (Nat.mul_le_mul_right μ.den (Finset.card_le_card fun u hu => by
      have ⟨huU, hne⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨huU, fun heq => hne (congrFun heq j)⟩)) hU
  · exact Nat.le_trans (Nat.mul_le_mul_right μ.den (Finset.card_le_card fun v hv => by
      have ⟨hvV, hne⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨hvV, fun heq => hne (congrFun heq j)⟩)) hV

private theorem union_ne_card_le {n q : Nat} (S : Finset (Assignment n))
    (O : Assignment n → Fin q → Bool) (a₀ : Fin q → Bool) (μ : UnitFrac)
    (h : ∀ j : Fin q, (S.filter (fun z => O z j ≠ a₀ j)).card * μ.den ≤ μ.num * S.card) :
    (S.filter (fun z => O z ≠ a₀)).card * μ.den ≤ (q * μ.num) * S.card := by
  have hsub : S.filter (fun z => O z ≠ a₀) ⊆
      (Finset.univ : Finset (Fin q)).biUnion (fun j => S.filter (fun z => O z j ≠ a₀ j)) := fun z hz => by
    have ⟨hzS, hne⟩ := Finset.mem_filter.mp hz
    have hex : ∃ j : Fin q, O z j ≠ a₀ j := by
      by_contra hall; exact hne (funext fun j => Classical.byContradiction fun hnj => hall ⟨j, hnj⟩)
    obtain ⟨j, hnj⟩ := hex
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hzS, hnj⟩⟩
  calc (S.filter (fun z => O z ≠ a₀)).card * μ.den
      ≤ ((Finset.univ : Finset (Fin q)).biUnion _).card * μ.den := Nat.mul_le_mul_right μ.den (Finset.card_le_card hsub)
    _ ≤ (∑ j : Fin q, (S.filter (fun z => O z j ≠ a₀ j)).card) * μ.den :=
        Nat.mul_le_mul_right μ.den Finset.card_biUnion_le
    _ = ∑ j : Fin q, (S.filter (fun z => O z j ≠ a₀ j)).card * μ.den := Finset.sum_mul _ _ _
    _ ≤ ∑ _j : Fin q, μ.num * S.card := Finset.sum_le_sum fun j _ => h j
    _ = (q * μ.num) * S.card := by simp [Nat.mul_assoc]

/-- Union bound: per-query `μ`-locality over `q` queries implies global `(q * μ)`-locality. -/
theorem isGlobalLocalOracle_of_perQuery_union {n q : Nat}
    {U V : Finset (Assignment n)} {O : Assignment n → Fin q → Bool} {μ : UnitFrac}
    (hq : q * μ.num ≤ μ.den) (h : IsPerQueryLocalOracle U V O μ) :
    IsGlobalLocalOracle U V O ⟨q * μ.num, μ.den, μ.den_pos, hq⟩ := by
  obtain ⟨a₀, hj⟩ := h
  exact ⟨a₀, union_ne_card_le U O a₀ μ (fun j => (hj j).1), union_ne_card_le V O a₀ μ (fun j => (hj j).2)⟩

/-- **Exact Reduction to Ordinary `MonotoneCircuit` at `μ = 0`
(`monotoneCLO_zero_locality_to_monotoneCircuit`):**
Every well-formed `MonotoneCLO n q` separating `(U, V)` with a per-query `0`-local oracle collapses
to an ordinary well-formed `MonotoneCircuit n` of the exact same size separating `(U, V)`. -/
theorem monotoneCLO_zero_locality_to_monotoneCircuit {n q : Nat}
    {U V : Finset (Assignment n)} {C : MonotoneCLO n q} {O : Assignment n → Fin q → Bool}
    (hwf : C.WellFormed) (hloc : IsPerQueryLocalOracle U V O UnitFrac.zero)
    (hU : ∀ u ∈ U, C.eval O u = true) (hV : ∀ v ∈ V, C.eval O v = false) :
    ∃ M : MonotoneCircuit n, M.WellFormed ∧ M.size = C.size ∧
      (∀ u ∈ U, M.eval u = true) ∧ (∀ v ∈ V, M.eval v = false) := by
  obtain ⟨a₀, hzero⟩ := hloc
  refine ⟨C.specialize a₀, C.specialize_wf a₀ hwf, C.specialize_size a₀, fun u hu => ?_, fun v hv => ?_⟩
  · have hOu : O u = a₀ := funext fun j => by
      by_contra hne; have hcard := (hzero j).1
      have hpos : 0 < (U.filter (fun x => O x j ≠ a₀ j)).card :=
        Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hne⟩⟩
      dsimp only [UnitFrac.zero] at hcard; omega
    rw [C.specialize_eval, ← hOu]; exact hU u hu
  · have hOv : O v = a₀ := funext fun j => by
      by_contra hne; have hcard := (hzero j).2
      have hpos : 0 < (V.filter (fun x => O x j ≠ a₀ j)).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hne⟩⟩
      dsimp only [UnitFrac.zero] at hcard; omega
    rw [C.specialize_eval, ← hOv]; exact hV v hv

/-! ### Approximate Monotone Circuit Complexity (`ApproxMCC`) & Randomized Feasible Interpolation -/

/-- **Approximate Monotone Separation (`ApproxMonotoneSep`):**
A `MonotoneCircuit n` errs on at most an `εU`-fraction of `U` and at most an `εV`-fraction of `V`. -/
def ApproxMonotoneSep {n : Nat} (U V : Finset (Assignment n))
    (C : MonotoneCircuit n) (εU εV : UnitFrac) : Prop :=
  (U.filter (fun u => C.eval u = false)).card * εU.den ≤ εU.num * U.card ∧
  (V.filter (fun v => C.eval v = true)).card * εV.den ≤ εV.num * V.card

/-- **Approximate Monotone Circuit Complexity (`HasApproxMCC`):**
Existence of a well-formed `MonotoneCircuit n` of size `≤ s` achieving `(εU, εV)`-separation. -/
def HasApproxMCC {n : Nat} (U V : Finset (Assignment n)) (s : Nat) (εU εV : UnitFrac) : Prop :=
  ∃ C : MonotoneCircuit n, C.WellFormed ∧ C.size ≤ s ∧ ApproxMonotoneSep U V C εU εV

/-- Embed an ordinary `MonoWire n` into a `CLOWire n q`. -/
def monoWireToCLO {n q : Nat} : MonoWire n → CLOWire n q
  | .const b => .const b | .var v => .var v | .gate idx => .gate idx

/-- Embed an ordinary `MonoGate n` into a `CLOGate n q`. -/
def monoGateToCLO {n q : Nat} : MonoGate n → CLOGate n q
  | .and l r => .and (monoWireToCLO l) (monoWireToCLO r)
  | .or l r => .or (monoWireToCLO l) (monoWireToCLO r)

private theorem monoWireToCLO_valid {n q : Nat} (b : Nat) :
    ∀ w : MonoWire n, (monoWireToCLO (q := q) w).valid b = w.valid b
  | .const _ => rfl | .var _ => rfl | .gate _ => rfl

private theorem monoGateToCLO_valid {n q : Nat} (b : Nat) :
    ∀ g : MonoGate n, (monoGateToCLO (q := q) g).valid b = g.valid b
  | .and _ _ => by simp [monoGateToCLO, CLOGate.valid, MonoGate.valid, monoWireToCLO_valid]
  | .or _ _ => by simp [monoGateToCLO, CLOGate.valid, MonoGate.valid, monoWireToCLO_valid]

private theorem monoWireToCLO_eval {n q : Nat} (z : Assignment n) (a : Fin q → Bool)
    (vals : List Bool) : ∀ w : MonoWire n, (monoWireToCLO (q := q) w).eval z a vals = w.eval z vals
  | .const _ => rfl | .var _ => rfl | .gate _ => rfl

private theorem evalCLOGates_of_mono {n q : Nat} (z : Assignment n) (a : Fin q → Bool) :
    ∀ (gs : List (MonoGate n)) (acc : List Bool),
      evalCLOGates z a (gs.map (monoGateToCLO (q := q))) acc = evalMonoGates z gs acc
  | [], _ => rfl
  | g :: gs, acc => by
      have hg : (monoGateToCLO (q := q) g).eval z a acc = g.eval z acc := by
        cases g <;> simp [monoGateToCLO, CLOGate.eval, MonoGate.eval, monoWireToCLO_eval]
      simp only [List.map_cons, evalCLOGates, evalMonoGates, List.foldl_cons, hg]
      exact evalCLOGates_of_mono z a gs (acc ++ [g.eval z acc])

/-- Upgrade any `MonotoneCircuit n` to a `2`-query `MonotoneCLO n 2` computing
`(C ∧ oracle 0) ∨ oracle 1` with size `C.size + 2`. -/
def monoCircuitToPatchCLO {n : Nat} (C : MonotoneCircuit n) : MonotoneCLO n 2 where
  gates :=
    C.gates.map monoGateToCLO ++
    [.and (monoWireToCLO C.output) (.oracle ⟨0, by decide⟩),
     .or (.gate C.gates.length) (.oracle ⟨1, by decide⟩)]
  output := .gate (C.gates.length + 1)

/-- Well-formedness and exact evaluation of `monoCircuitToPatchCLO`. -/
theorem monoCircuitToPatchCLO_spec {n : Nat} (C : MonotoneCircuit n) (hwf : C.WellFormed) :
    (monoCircuitToPatchCLO C).WellFormed ∧ (monoCircuitToPatchCLO C).size = C.size + 2 ∧
    ∀ (a : Fin 2 → Bool) (z : Assignment n),
      (monoCircuitToPatchCLO C).evalFixed a z =
        ((C.eval z && a ⟨0, by decide⟩) || a ⟨1, by decide⟩) := by
  let g1 : CLOGate n 2 := .and (monoWireToCLO C.output) (.oracle ⟨0, by decide⟩)
  let g2 : CLOGate n 2 := .or (.gate C.gates.length) (.oracle ⟨1, by decide⟩)
  let pref : List (CLOGate n 2) := C.gates.map monoGateToCLO
  have hpref_len : pref.length = C.gates.length := List.length_map _
  have hgates_eq : (monoCircuitToPatchCLO C).gates = pref ++ [g1, g2] := rfl
  have hlen : (monoCircuitToPatchCLO C).gates.length = C.gates.length + 2 := by
    rw [hgates_eq, List.length_append, hpref_len]; rfl
  refine ⟨⟨?_, ?_⟩, hlen, ?_⟩
  · dsimp only [monoCircuitToPatchCLO, CLOWire.valid]
    rw [List.length_append, List.length_map]; exact decide_eq_true (by simp)
  · intro i hi; let gs := pref ++ [g1, g2]; have hi' : i < gs.length := hi
    change (gs[i]'hi').valid i = true; dsimp only [gs]
    by_cases h1 : i < C.gates.length
    · rw [List.getElem_append_left (hpref_len ▸ h1)]
      dsimp only [pref]; rw [List.getElem_map, monoGateToCLO_valid]; exact hwf.2 i h1
    · rw [List.getElem_append_right (by omega : pref.length ≤ i)]
      by_cases h2 : i = C.gates.length
      · subst h2; simp only [hpref_len, Nat.sub_self, List.getElem_cons_zero, g1, CLOGate.valid]
        rw [monoWireToCLO_valid]; simpa only [CLOWire.valid, Bool.and_true] using hwf.1
      · have h3 : i = C.gates.length + 1 := by rw [hlen] at hi; omega
        subst h3; simp only [hpref_len, Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero,
          g2, CLOGate.valid, CLOWire.valid, Bool.and_true]; exact decide_eq_true (Nat.lt_succ_self _)
  · intro a z; dsimp only [MonotoneCLO.evalFixed]
    change CLOWire.eval z a (evalCLOGates z a (pref ++ [g1, g2]) []) (.gate (C.gates.length + 1)) = _
    dsimp only [evalCLOGates]; rw [List.foldl_append]
    change CLOWire.eval z a (List.foldl (fun vals g => vals ++ [g.eval z a vals])
      (evalCLOGates z a pref []) [g1, g2]) (.gate (C.gates.length + 1)) = _
    rw [evalCLOGates_of_mono]; let vals0 := evalMonoGates z C.gates []
    have hvlen : vals0.length = C.gates.length := by
      dsimp only [vals0]; rw [evalMonoGates_length, List.length_nil, Nat.zero_add]
    have hstep1 : g1.eval z a vals0 = (C.eval z && a ⟨0, by decide⟩) := by
      dsimp only [g1, CLOGate.eval, MonotoneCircuit.eval, vals0]; rw [monoWireToCLO_eval]; rfl
    change CLOWire.eval z a (List.foldl (fun vals g => vals ++ [g.eval z a vals])
      vals0 [g1, g2]) (.gate (C.gates.length + 1)) = _
    simp only [List.foldl_cons, List.foldl_nil]; rw [hstep1]; simp only [CLOWire.eval, g2, CLOGate.eval]
    have hget0 : (vals0 ++ [C.eval z && a ⟨0, by decide⟩]).getD C.gates.length false =
        (C.eval z && a ⟨0, by decide⟩) := by
      rw [← hvlen, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    rw [hget0]
    have hlen1 : (vals0 ++ [C.eval z && a ⟨0, by decide⟩]).length = C.gates.length + 1 := by simp [hvlen]
    rw [← hlen1, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- **Bridge `ApproxMCC ↔ MonotoneCLO`:**
Any `μ`-approximate monotone separator `C` upgrades to an exact `MonotoneCLO n 2` of size
`C.size + 2` with a globally `μ`-local oracle `O`; conversely, any exact `MonotoneCLO n q` with a
globally `μ`-local oracle specializes to a `μ`-approximate `MonotoneCircuit n` of identical size. -/
theorem approxMCC_iff_global_clo {n : Nat} {U V : Finset (Assignment n)}
    (hdisj : Disjoint U V) (μ : UnitFrac) :
    (∀ C : MonotoneCircuit n, C.WellFormed → ApproxMonotoneSep U V C μ μ →
      ∃ (M : MonotoneCLO n 2) (O : Assignment n → Fin 2 → Bool),
        M.WellFormed ∧ M.size = C.size + 2 ∧ IsGlobalLocalOracle U V O μ ∧
        (∀ u ∈ U, M.eval O u = true) ∧ (∀ v ∈ V, M.eval O v = false)) ∧
    (∀ {q : Nat} (M : MonotoneCLO n q) (O : Assignment n → Fin q → Bool),
      M.WellFormed → IsGlobalLocalOracle U V O μ →
      (∀ u ∈ U, M.eval O u = true) → (∀ v ∈ V, M.eval O v = false) →
      ∃ C : MonotoneCircuit n, C.WellFormed ∧ C.size = M.size ∧ ApproxMonotoneSep U V C μ μ) := by
  classical
  constructor
  · intro C hwf ⟨hUerr, hVerr⟩
    let a₀ : Fin 2 → Bool := fun j => if j.val = 0 then true else false
    let O : Assignment n → Fin 2 → Bool := fun z =>
      if z ∈ U ∧ C.eval z = false then fun _ => true
      else if z ∈ V ∧ C.eval z = true then fun _ => false else a₀
    obtain ⟨hwf', hsz', hev'⟩ := monoCircuitToPatchCLO_spec C hwf
    refine ⟨monoCircuitToPatchCLO C, O, hwf', hsz', ⟨a₀, ?_, ?_⟩, ?_, ?_⟩
    · exact Nat.le_trans (Nat.mul_le_mul_right μ.den (Finset.card_le_card fun u hu => by
        have ⟨huU, hne⟩ := Finset.mem_filter.mp hu; refine Finset.mem_filter.mpr ⟨huU, ?_⟩
        cases hcu : C.eval u with
        | false => rfl
        | true => exact False.elim (hne (by
            dsimp only [O]; simp [huU, hcu, Finset.disjoint_left.mp hdisj huU])))) hUerr
    · exact Nat.le_trans (Nat.mul_le_mul_right μ.den (Finset.card_le_card fun v hv => by
        have ⟨hvV, hne⟩ := Finset.mem_filter.mp hv; refine Finset.mem_filter.mpr ⟨hvV, ?_⟩
        cases hcv : C.eval v with
        | true => rfl
        | false => exact False.elim (hne (by
            dsimp only [O]; simp [hvV, hcv, Finset.disjoint_right.mp hdisj hvV])))) hVerr
    · intro u hu; rw [MonotoneCLO.eval, hev']; have hunV := Finset.disjoint_left.mp hdisj hu
      cases hcu : C.eval u with
      | false => have hOu : O u = fun _ => true := by dsimp only [O]; simp [hu, hcu]
                 simp [hOu]
      | true => have hOu : O u = a₀ := by dsimp only [O]; simp [hu, hcu, hunV]
                simp [hOu, a₀]
    · intro v hv; rw [MonotoneCLO.eval, hev']; have hvnU := Finset.disjoint_right.mp hdisj hv
      cases hcv : C.eval v with
      | true => have hOv : O v = fun _ => false := by dsimp only [O]; simp [hv, hcv, hvnU]
                simp [hOv]
      | false => have hOv : O v = a₀ := by dsimp only [O]; simp [hv, hcv, hvnU]
                 simp [hOv, a₀]
  · intro q M O hwf ⟨a₀, hUloc, hVloc⟩ hU hV
    refine ⟨M.specialize a₀, M.specialize_wf a₀ hwf, M.specialize_size a₀, ?_, ?_⟩
    · exact Nat.le_trans (Nat.mul_le_mul_right μ.den (Finset.card_le_card fun u hu => by
        have ⟨huU, hF⟩ := Finset.mem_filter.mp hu; refine Finset.mem_filter.mpr ⟨huU, fun heq => ?_⟩
        rw [M.specialize_eval, ← heq] at hF; have hT := hU u huU
        rw [MonotoneCLO.eval] at hT; rw [hT] at hF; cases hF)) hUloc
    · exact Nat.le_trans (Nat.mul_le_mul_right μ.den (Finset.card_le_card fun v hv => by
        have ⟨hvV, hT⟩ := Finset.mem_filter.mp hv; refine Finset.mem_filter.mpr ⟨hvV, fun heq => ?_⟩
        rw [M.specialize_eval, ← heq] at hT; have hF := hV v hvV
        rw [MonotoneCLO.eval] at hF; rw [hF] at hT; cases hT)) hVloc

/-- **Randomized Semantic Refutation (`RandSemanticRefutation`):**
Models Random Resolution (`RR`), randomized `R(CP)` / `CP*`, randomized `R(LIN/𝔽₂)`, and arbitrary
randomized low-communication semantic proof systems over `m > 0` uniform random coins. -/
structure RandSemanticRefutation {n : Nat} {α β : Type}
    (U V : Finset (Assignment n)) (m S c c_ax eU eV : Nat) where
  -- Positive coin count `m > 0`.
  m_pos : 0 < m
  -- Coin-indexed split predicates.
  pred : Fin m → SplitPred n α β
  -- Coin-indexed semantic refutations of size `≤ S`.
  proof : (r : Fin m) → SemanticProof (pred r)
  -- Uniform size bound `≤ S` across all coins.
  size_le : ∀ r : Fin m, (proof r).size ≤ S
  -- Uniform `c`-bit line communication cost across all coins.
  comm_le : ∀ (r : Fin m) (k : Nat) (hk : k < (proof r).lines.length),
    HasCommCost ((proof r).lines[k]'hk) c
  -- Uniform `c_ax`-bit monotone KW leaf resolvers on `axA` steps across all coins.
  axA_le : ∀ (r : Fin m) (k : Nat) (hk : k < (proof r).lines.length),
    ((proof r).steps[k]'((proof r).len_eq.symm ▸ hk)) = .axA →
    HasMonoKWLeafResolver (pred r) ((proof r).lines[k]'hk) c_ax
  -- Every `u ∈ U` fails `(pred r).U u` on at most `eU` coins.
  errU_le : ∀ u ∈ U, countFin (fun r : Fin m => ¬ (pred r).U u) ≤ eU
  -- Every `v ∈ V` fails `(pred r).V v` on at most `eV` coins.
  errV_le : ∀ v ∈ V, countFin (fun r : Fin m => ¬ (pred r).V v) ≤ eV

/-- Constructive finite averaging lemma: if `∑_{r : Fin m} f r ≤ m * B` (`0 < m`), then there
exists `r₀ : Fin m` with `f r₀ ≤ B`. -/
theorem exists_fin_le_of_sum_le {m : Nat} (hm : 0 < m) (f : Fin m → Nat) (B : Nat)
    (hsum : ∑ r : Fin m, f r ≤ m * B) : ∃ r₀ : Fin m, f r₀ ≤ B := by
  by_contra hall
  have hlt : ∀ r : Fin m, B + 1 ≤ f r := fun r =>
    Nat.succ_le_of_lt (Nat.lt_of_not_ge fun hle => hall ⟨r, hle⟩)
  have h1 : m * (B + 1) ≤ ∑ r : Fin m, f r := by
    have hconst : ∑ _r : Fin m, (B + 1) = m * (B + 1) := by simp
    rw [← hconst]; exact Finset.sum_le_sum fun r _ => hlt r
  rw [Nat.mul_add, Nat.mul_one] at h1; omega

/-- Generic witness-domain Fubini averaging extraction from a coin-indexed family of monotone
circuits to a single coin `r₀ : Fin m` with simultaneous error bounds on `Uw` and `Vw`. -/
theorem rand_monotone_witness_averaging {n m eU eV : Nat} {γ δ : Type*}
    [DecidableEq γ] [DecidableEq δ]
    (Uw : Finset γ) (Vw : Finset δ) (pa : γ → Assignment n) (pb : δ → Assignment n)
    (hm : 0 < m) (hU_ne : Uw.Nonempty) (hV_ne : Vw.Nonempty)
    (C : Fin m → MonotoneCircuit n)
    (herrU : ∀ u ∈ Uw, countFin (fun r : Fin m => (C r).eval (pa u) = false) ≤ eU)
    (herrV : ∀ v ∈ Vw, countFin (fun r : Fin m => (C r).eval (pb v) = true) ≤ eV) :
    ∃ r₀ : Fin m,
      (Uw.filter (fun u => (C r₀).eval (pa u) = false)).card * m ≤ (eU + eV) * Uw.card ∧
      (Vw.filter (fun v => (C r₀).eval (pb v) = true)).card * m ≤ (eU + eV) * Vw.card := by
  let fU : Fin m → Nat := fun r => (Uw.filter (fun u => (C r).eval (pa u) = false)).card
  let fV : Fin m → Nat := fun r => (Vw.filter (fun v => (C r).eval (pb v) = true)).card
  have hsumU : ∑ r : Fin m, fU r ≤ eU * Uw.card := by
    calc ∑ r : Fin m, fU r = ∑ r : Fin m, ∑ u ∈ Uw, if (C r).eval (pa u) = false then 1 else 0 := by
          congr 1; ext r; dsimp only [fU]; rw [Finset.card_filter]
      _ = ∑ u ∈ Uw, countFin (fun r : Fin m => (C r).eval (pa u) = false) := by
          rw [Finset.sum_comm]; congr 1; ext u; rw [countFin_eq_card, Finset.card_filter]
      _ ≤ ∑ _u ∈ Uw, eU := Finset.sum_le_sum herrU
      _ = eU * Uw.card := by simp [Nat.mul_comm]
  have hsumV : ∑ r : Fin m, fV r ≤ eV * Vw.card := by
    calc ∑ r : Fin m, fV r = ∑ r : Fin m, ∑ v ∈ Vw, if (C r).eval (pb v) = true then 1 else 0 := by
          congr 1; ext r; dsimp only [fV]; rw [Finset.card_filter]
      _ = ∑ v ∈ Vw, countFin (fun r : Fin m => (C r).eval (pb v) = true) := by
          rw [Finset.sum_comm]; congr 1; ext v; rw [countFin_eq_card, Finset.card_filter]
      _ ≤ ∑ _v ∈ Vw, eV := Finset.sum_le_sum herrV
      _ = eV * Vw.card := by simp [Nat.mul_comm]
  let score : Fin m → Nat := fun r => fU r * Vw.card * m + fV r * Uw.card * m
  have hscore_sum : ∑ r : Fin m, score r ≤ m * ((eU + eV) * Uw.card * Vw.card) := by
    calc ∑ r : Fin m, (fU r * Vw.card * m + fV r * Uw.card * m)
        = (∑ r : Fin m, fU r) * Vw.card * m + (∑ r : Fin m, fV r) * Uw.card * m := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ (eU * Uw.card) * Vw.card * m + (eV * Vw.card) * Uw.card * m :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsumU))
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsumV))
      _ = m * ((eU + eV) * Uw.card * Vw.card) := by ring
  obtain ⟨r₀, hr₀⟩ := exists_fin_le_of_sum_le hm score ((eU + eV) * Uw.card * Vw.card) hscore_sum
  refine ⟨r₀, Nat.le_of_mul_le_mul_right ?_ (Finset.card_pos.mpr hV_ne),
    Nat.le_of_mul_le_mul_right ?_ (Finset.card_pos.mpr hU_ne)⟩
  · have := Nat.le_trans (Nat.le_add_right (fU r₀ * Vw.card * m) (fV r₀ * Uw.card * m)) hr₀
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using this
  · have := Nat.le_trans (Nat.le_add_left (fV r₀ * Uw.card * m) (fU r₀ * Vw.card * m)) hr₀
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using this

private theorem rand_pred_family_to_approxMCC {n m s eU eV : Nat} {α β : Type}
    {U V : Finset (Assignment n)} (hm : 0 < m) (hU_ne : U.Nonempty) (hV_ne : V.Nonempty)
    (he : eU + eV ≤ m) (pred : Fin m → SplitPred n α β)
    (hslice : ∀ r : Fin m, ∃ I : MonotoneCircuit n, I.WellFormed ∧ I.size ≤ s ∧
      (∀ p, (pred r).U p → I.eval p = true) ∧ (∀ p, (pred r).V p → I.eval p = false))
    (herrU : ∀ u ∈ U, countFin (fun r : Fin m => ¬ (pred r).U u) ≤ eU)
    (herrV : ∀ v ∈ V, countFin (fun r : Fin m => ¬ (pred r).V v) ≤ eV) :
    HasApproxMCC U V s ⟨eU + eV, m, hm, he⟩ ⟨eU + eV, m, hm, he⟩ := by
  let C : Fin m → MonotoneCircuit n := fun r => Classical.choose (hslice r)
  have hCspec := fun r => Classical.choose_spec (hslice r)
  obtain ⟨r₀, hU0, hV0⟩ := rand_monotone_witness_averaging U V id id hm hU_ne hV_ne C
    (fun u hu => Nat.le_trans (countFin_mono fun r hF hUu => by
      dsimp only [id] at hF; rw [(hCspec r).2.2.1 u hUu] at hF; cases hF) (herrU u hu))
    (fun v hv => Nat.le_trans (countFin_mono fun r hT hVv => by
      dsimp only [id] at hT; rw [(hCspec r).2.2.2 v hVv] at hT; cases hT) (herrV v hv))
  exact ⟨C r₀, (hCspec r₀).1, (hCspec r₀).2.1, hU0, hV0⟩

/-- **Krajíček (2018) Randomized Feasible Interpolation to `ApproxMCC`
(`krajicek18_rand_fi_approx`):**
Every randomized `S`-line semantic refutation (`R(CP)`, `R(LIN/𝔽₂)`, semantic `CP`, `RR`, etc.)
with `c`-bit line communication, `c_ax`-bit monotone KW leaf resolvers, and error `eU + eV ≤ m`
yields a single well-formed `MonotoneCircuit n` of size `≤ (S * 2 ^ c + 1) * 2 ^ (max (2 * c) c_ax)`
achieving `((eU + eV) / m)`-approximate separation of `U` and `V`. -/
theorem krajicek18_rand_fi_approx {n m S c c_ax eU eV : Nat} {α β : Type}
    {U V : Finset (Assignment n)} (hU_ne : U.Nonempty) (hV_ne : V.Nonempty) (he : eU + eV ≤ m)
    (R : RandSemanticRefutation (α := α) (β := β) U V m S c c_ax eU eV) :
    HasApproxMCC U V ((S * 2 ^ c + 1) * 2 ^ (max (2 * c) c_ax))
      ⟨eU + eV, m, R.m_pos, he⟩ ⟨eU + eV, m, R.m_pos, he⟩ :=
  rand_pred_family_to_approxMCC R.m_pos hU_ne hV_ne he R.pred (fun r => by
    obtain ⟨_, _, _, _, I, hwf, hsz, hU, hV⟩ :=
      krajicek_general_dag_semantic_to_monotoneCircuit (R.proof r) c c_ax (R.comm_le r) (R.axA_le r)
    exact ⟨I, hwf, Nat.le_trans hsz (Nat.mul_le_mul_right _
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (R.size_le r)) 1)), hU, hV⟩)
    R.errU_le R.errV_le

/-- **Krajíček (2018) Randomized Feasible Interpolation to Monotone `CLO`
(`krajicek18_rand_fi_to_clo`):**
Every randomized `S`-line semantic refutation (`R(CP)`, `R(LIN/𝔽₂)`, semantic `CP`, `RR`) with
error `μ = (eU + eV) / m` yields a well-formed `MonotoneCLO n 2` of size
`≤ (S * 2 ^ c + 1) * 2 ^ (max (2 * c) c_ax) + 2` with a globally `μ`-local oracle separating `U`
and `V` exactly. -/
theorem krajicek18_rand_fi_to_clo {n m S c c_ax eU eV : Nat} {α β : Type}
    {U V : Finset (Assignment n)} (hdisj : Disjoint U V)
    (hU_ne : U.Nonempty) (hV_ne : V.Nonempty) (he : eU + eV ≤ m)
    (R : RandSemanticRefutation (α := α) (β := β) U V m S c c_ax eU eV) :
    let μ : UnitFrac := ⟨eU + eV, m, R.m_pos, he⟩
    ∃ (M : MonotoneCLO n 2) (O : Assignment n → Fin 2 → Bool),
      M.WellFormed ∧ M.size ≤ (S * 2 ^ c + 1) * 2 ^ (max (2 * c) c_ax) + 2 ∧
      IsGlobalLocalOracle U V O μ ∧
      (∀ u ∈ U, M.eval O u = true) ∧ (∀ v ∈ V, M.eval O v = false) := by
  obtain ⟨C, hwf, hsz, hsep⟩ := krajicek18_rand_fi_approx hU_ne hV_ne he R
  obtain ⟨M, O, hwfM, hszM, hloc, hU, hV⟩ := (approxMCC_iff_global_clo hdisj _).1 C hwf hsep
  exact ⟨M, O, hwfM, by omega, hloc, hU, hV⟩

/-- **Random Resolution (`RR`) Specialization (`krajicek18_rr_to_clo`):**
A coin-indexed family of `DAGResProof`s of size `≤ S` over monotone split CNFs (`zPosOnlyInA`)
compiles directly into a `MonotoneCLO nZ 2` of linear size `≤ 2 * S + 2` with a globally
`((eU + eV) / m)`-local oracle. -/
theorem krajicek18_rr_to_clo {nA nB nZ m S eU eV : Nat}
    {U V : Finset (Assignment nZ)} (hdisj : Disjoint U V)
    (hU_ne : U.Nonempty) (hV_ne : V.Nonempty) (hm : 0 < m) (he : eU + eV ≤ m)
    (cnfs : Fin m → SplitCNF nA nB nZ) (hpos : ∀ r, (cnfs r).zPosOnlyInA)
    (proofs : ∀ r, DAGResProof (cnfs r).toCNF) (hsz : ∀ r, (proofs r).size ≤ S)
    (herrU : ∀ u ∈ U, countFin (fun r : Fin m => ¬ (splitCNFToPred (cnfs r)).U u) ≤ eU)
    (herrV : ∀ v ∈ V, countFin (fun r : Fin m => ¬ (splitCNFToPred (cnfs r)).V v) ≤ eV) :
    let μ : UnitFrac := ⟨eU + eV, m, hm, he⟩
    ∃ (M : MonotoneCLO nZ 2) (O : Assignment nZ → Fin 2 → Bool),
      M.WellFormed ∧ M.size ≤ 2 * S + 2 ∧ IsGlobalLocalOracle U V O μ ∧
      (∀ u ∈ U, M.eval O u = true) ∧ (∀ v ∈ V, M.eval O v = false) := by
  obtain ⟨C0, hwf0, hsz0, hsep0⟩ := rand_pred_family_to_approxMCC hm hU_ne hV_ne he
    (fun r => splitCNFToPred (cnfs r)) (fun r => by
      obtain ⟨_, _, _, _, _, I, hwf, hszI, hU, hV⟩ :=
        krajicek_dagRes_to_commDAG (cnfs r) (hpos r) (proofs r)
      exact ⟨I, hwf, Nat.le_trans hszI (Nat.mul_le_mul_left 2 (hsz r)), hU, hV⟩) herrU herrV
  obtain ⟨M, O, hwfM, hszM, hloc, hU, hV⟩ := (approxMCC_iff_global_clo hdisj _).1 C0 hwf0 hsep0
  exact ⟨M, O, hwfM, by omega, hloc, hU, hV⟩

/-- **Randomized Small-Weight Cutting Planes (`CP*` / `R(CP)`) Specialization
(`krajicek18_rand_cpStar_to_clo`):**
A coin-indexed family of weight-`W` Cutting Planes refutations of size `≤ S` over monotone split
CNFs compiles into a `MonotoneCLO nZ 2` of size `≤ S * (2 * (r + 1) * 2 ^ r + nZ) + 2` (where
`r = Nat.clog 2 (3 * (W * nA) + 1)`) with a globally `((eU + eV) / m)`-local oracle. -/
theorem krajicek18_rand_cpStar_to_clo {nA nB nZ m S W eU eV : Nat}
    {U V : Finset (Assignment nZ)} (hdisj : Disjoint U V)
    (hU_ne : U.Nonempty) (hV_ne : V.Nonempty) (hm : 0 < m) (he : eU + eV ≤ m)
    (cnfs : Fin m → SplitCNF nA nB nZ) (hpos : ∀ r, (cnfs r).zPosOnlyInA)
    (proofs : ∀ r, CPProof (cnfs r).toCNF) (hsz : ∀ r, (proofs r).size ≤ S)
    (hW : ∀ (r : Fin m) (k : Nat), k < (proofs r).steps.length →
      ∀ v : Fin (nA + nB + nZ),
        -(W : Int) ≤ ((cpRun [] (proofs r).steps).getD k (.zero _)).coeffs v ∧
        ((cpRun [] (proofs r).steps).getD k (.zero _)).coeffs v ≤ (W : Int))
    (herrU : ∀ u ∈ U, countFin (fun r : Fin m => ¬ (splitCNFToPred (cnfs r)).U u) ≤ eU)
    (herrV : ∀ v ∈ V, countFin (fun r : Fin m => ¬ (splitCNFToPred (cnfs r)).V v) ≤ eV) :
    let μ : UnitFrac := ⟨eU + eV, m, hm, he⟩
    let rPow := Nat.clog 2 (3 * (W * nA) + 1)
    ∃ (M : MonotoneCLO nZ 2) (O : Assignment nZ → Fin 2 → Bool),
      M.WellFormed ∧ M.size ≤ S * (2 * (rPow + 1) * 2 ^ rPow + nZ) + 2 ∧
      IsGlobalLocalOracle U V O μ ∧
      (∀ u ∈ U, M.eval O u = true) ∧ (∀ v ∈ V, M.eval O v = false) := by
  let rPow := Nat.clog 2 (3 * (W * nA) + 1)
  obtain ⟨C0, hwf0, hsz0, hsep0⟩ := rand_pred_family_to_approxMCC hm hU_ne hV_ne he
    (fun r => splitCNFToPred (cnfs r)) (fun r => by
      obtain ⟨I, hwf, hszI, hU, hV⟩ :=
        krajicek_cpStar_monotone_circuit (cnfs r) (hpos r) (proofs r) W (hW r)
      exact ⟨I, hwf, Nat.le_trans hszI (Nat.mul_le_mul_right _ (hsz r)), hU, hV⟩) herrU herrV
  obtain ⟨M, O, hwfM, hszM, hloc, hU, hV⟩ := (approxMCC_iff_global_clo hdisj _).1 C0 hwf0 hsep0
  exact ⟨M, O, hwfM, by omega, hloc, hU, hV⟩

/-! ## Section 2: Krajíček–Oliveira (2018) Clique–Coloring `CLO` Phase Transitions & Lower Bounds -/

/-- Canonical `k`-clique graph set `U_{n,k}` on `n * n` edge variables. -/
noncomputable def U_nk (n k : Nat) : Finset (Assignment (n * n)) := (allKCliques n k).image cliqueAssign
/-- Canonical `(k - 1)`-coloring graph set `V_{n,k}` on `n * n` edge variables. -/
noncomputable def V_nk (n k : Nat) : Finset (Assignment (n * n)) :=
  (Finset.univ : Finset (Fin n → Fin (k - 1))).image coloringAssign
/-- `U_{n,k}` and `V_{n,k}` are disjoint for every `1 ≤ k`. -/
theorem U_nk_disjoint_V_nk {n k : Nat} (hk : 1 ≤ k) : Disjoint (U_nk n k) (V_nk n k) := by
  rw [Finset.disjoint_left]; intro z hzU hzV
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hzU; obtain ⟨col, _, hcol⟩ := Finset.mem_image.mp hzV
  exact not_hasClique_of_isColorable (by omega)
    (hcol ▸ isColorable_coloringAssign col) (hasClique_cliqueAssign (Finset.mem_powersetCard.mp hS).2)
/-- Lifted input assignment `(z, a)` concatenating `n` graph bits and `q` oracle bits (`F^⋆`). -/
def liftedAssign {n q : Nat} (z : Assignment n) (a : Fin q → Bool) : Assignment (n + q) :=
  fun i => if hi : i.val < n then z ⟨i.val, hi⟩ else a ⟨i.val - n, by omega⟩
/-- Lift a `CLOWire n q` into an ordinary `MonoWire (n + q)` over the oracle-augmented domain `F^⋆`. -/
def CLOWire.toLifted {n q : Nat} : CLOWire n q → MonoWire (n + q)
  | .const b => .const b | .var v => .var ⟨v.val, Nat.lt_add_right q v.isLt⟩
  | .oracle j => .var ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩ | .gate idx => .gate idx
/-- Lift a `CLOGate n q` into an ordinary `MonoGate (n + q)`. -/
def CLOGate.toLifted {n q : Nat} : CLOGate n q → MonoGate (n + q)
  | .and l r => .and l.toLifted r.toLifted | .or l r => .or l.toLifted r.toLifted
/-- **Lifted Circuit Compilation (`cloToLiftedCircuit`, `F^⋆`):**
Turns any `MonotoneCLO n q` into an ordinary `MonotoneCircuit (n + q)` of identical size on `F^⋆`. -/
def cloToLiftedCircuit {n q : Nat} (C : MonotoneCLO n q) : MonotoneCircuit (n + q) :=
  ⟨C.gates.map CLOGate.toLifted, C.output.toLifted⟩

private theorem cloWire_toLifted_eval {n q : Nat} (z : Assignment n) (a : Fin q → Bool)
    (vals : List Bool) :
    ∀ w : CLOWire n q, w.toLifted.eval (liftedAssign z a) vals = w.eval z a vals
  | .const _ => rfl
  | .var v => by simp [CLOWire.toLifted, MonoWire.eval, CLOWire.eval, liftedAssign, v.isLt]
  | .oracle j => by
      have hna : ¬ (n + j.val < n) := by omega
      simp [CLOWire.toLifted, MonoWire.eval, CLOWire.eval, liftedAssign, hna]
  | .gate _ => rfl

private theorem evalMonoGates_toLifted {n q : Nat} (z : Assignment n) (a : Fin q → Bool) :
    ∀ (gs : List (CLOGate n q)) (acc : List Bool),
      evalMonoGates (liftedAssign z a) (gs.map CLOGate.toLifted) acc = evalCLOGates z a gs acc
  | [], _ => rfl
  | g :: gs, acc => by
      have hg : g.toLifted.eval (liftedAssign z a) acc = g.eval z a acc := by
        cases g <;> simp [CLOGate.toLifted, MonoGate.eval, CLOGate.eval, cloWire_toLifted_eval]
      simp only [List.map_cons, evalMonoGates, evalCLOGates, List.foldl_cons, hg]
      exact evalMonoGates_toLifted z a gs (acc ++ [g.eval z a acc])

/-- Exact equivalence between `MonotoneCLO` separation on `(U, V)` and ordinary `MonotoneCircuit`
separation on the lifted pair `F^⋆ = ({(u, O u)}, {(v, O v)})`. -/
theorem liftedStar_sep_iff {n q : Nat} (C : MonotoneCLO n q)
    (O : Assignment n → Fin q → Bool) (U V : Finset (Assignment n)) :
    (cloToLiftedCircuit C).size = C.size ∧
    ((∀ u ∈ U, C.eval O u = true) ∧ (∀ v ∈ V, C.eval O v = false) ↔
     (∀ u ∈ U, (cloToLiftedCircuit C).eval (liftedAssign u (O u)) = true) ∧
     (∀ v ∈ V, (cloToLiftedCircuit C).eval (liftedAssign v (O v)) = false)) := by
  have hev : ∀ z, (cloToLiftedCircuit C).eval (liftedAssign z (O z)) = C.eval O z := fun z => by
    dsimp only [cloToLiftedCircuit, MonotoneCircuit.eval, MonotoneCLO.eval, MonotoneCLO.evalFixed]
    rw [evalMonoGates_toLifted, cloWire_toLifted_eval]
  refine ⟨by simp [cloToLiftedCircuit, MonotoneCircuit.size, MonotoneCLO.size], ?_⟩
  simp only [hev]

/-! ### Depth-2 `A_d` Monotone `CLO`s and Exact `μ` Phase Transitions on `U_{n,3}` vs. `V_{n,3}` -/

/-- Monotone conjunction term over graph edges on `Fin n`. -/
structure Depth2Term (n : Nat) where
  -- Finite set of edge endpoints `(u, v)` required to be present.
  edges : Finset (Fin n × Fin n)
  deriving DecidableEq

/-- Evaluate a `Depth2Term n` on an edge assignment `z : Assignment (n * n)`. -/
def Depth2Term.eval {n : Nat} (T : Depth2Term n) (z : Assignment (n * n)) : Bool :=
  decide (∀ e ∈ T.edges, z (edgeVar n e.1 e.2) = true)

/-- Vertex support of a `Depth2Term n`. -/
def Depth2Term.verts {n : Nat} (T : Depth2Term n) : Finset (Fin n) :=
  T.edges.biUnion fun e => ({e.1, e.2} : Finset (Fin n))

/-- A `Depth2Term` accepts `cliqueAssign S` iff every edge in `T.edges` has distinct endpoints in `S`. -/
theorem Depth2Term.eval_cliqueAssign_iff {n : Nat} (T : Depth2Term n) (S : Finset (Fin n)) :
    T.eval (cliqueAssign S) = true ↔ ∀ e ∈ T.edges, e.1 ∈ S ∧ e.2 ∈ S ∧ e.1 ≠ e.2 := by
  simp only [Depth2Term.eval, decide_eq_true_eq, cliqueAssign_edgeVar]

/-- If `T` accepts `cliqueAssign S`, then `T.verts ⊆ S`. -/
theorem Depth2Term.verts_subset_of_clique {n : Nat} {T : Depth2Term n} {S : Finset (Fin n)}
    (h : T.eval (cliqueAssign S) = true) : T.verts ⊆ S := by
  intro w hw; obtain ⟨e, he, hwe⟩ := Finset.mem_biUnion.mp hw
  have hS := (T.eval_cliqueAssign_iff S).mp h e he
  rcases Finset.mem_insert.mp hwe with rfl | h2
  · exact hS.1
  · rw [Finset.mem_singleton.mp h2]; exact hS.2.1

/-- If `T.verts` is rainbow under `col : Fin n → Fin s` and `T` has no self-loops, then `T`
accepts `coloringAssign col`. -/
theorem Depth2Term.eval_coloringAssign_of_rainbow {n s : Nat} {T : Depth2Term n}
    (hnoloop : ∀ e ∈ T.edges, e.1 ≠ e.2) {col : Fin n → Fin s} (hrain : isRainbow col T.verts) :
    T.eval (coloringAssign col) = true :=
  decide_eq_true fun e he => (coloringAssign_edgeVar col e.1 e.2).mpr
    (hrain e.1 (Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_insert_self _ _⟩)
      e.2 (Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
      (hnoloop e he))

/-- **Depth-2 `A_d` Monotone `CLO` (`Depth2AdCLO n k d μ`):**
A depth-2 monotone DNF `⋁_{i < s} (T_i(x) ∧ O_{i, 0}(x) ∧ … ∧ O_{i, d - 1}(x))` separating
`U_{n,k}` from `V_{n,k}`, where each term `T_i` is gated by `d` `μ`-local oracle bits on `V_{n,k}`. -/
structure Depth2AdCLO (n k d : Nat) (μ : UnitFrac) where
  -- Conjunction terms `T_0, …, T_{s-1}`.
  terms : List (Depth2Term n)
  -- Per-term `d`-bit local oracle on `(k - 1)`-colorings.
  oracle : Fin terms.length → Fin d → (Fin n → Fin (k - 1)) → Bool
  -- Every oracle bit is `μ`-local on `V_{n,k}`.
  oracle_local : ∀ (i : Fin terms.length) (r : Fin d),
    ((Finset.univ : Finset (Fin n → Fin (k - 1))).filter (fun col => oracle i r col = false)).card *
      μ.den ≤ μ.num * (k - 1) ^ n
  -- Completeness on `U_{n,k}`.
  accepts_cliques : ∀ S ∈ allKCliques n k,
    ∃ i : Fin terms.length, (terms[i.val]'i.isLt).eval (cliqueAssign S) = true
  -- Soundness on `V_{n,k}`.
  rejects_colorings : ∀ (i : Fin terms.length) (col : Fin n → Fin (k - 1)),
    (terms[i.val]'i.isLt).eval (coloringAssign col) = true →
    ∃ r : Fin d, oracle i r col = false

/-- Term count (depth-2 DNF size `s`) of a `Depth2AdCLO`. -/
def Depth2AdCLO.size {n k d : Nat} {μ : UnitFrac} (D : Depth2AdCLO n k d μ) : Nat := D.terms.length

/-- In any `Depth2AdCLO`, each term accepts at most `d * μ * (k - 1) ^ n` colorings. -/
theorem Depth2AdCLO.term_coloring_card_le {n k d : Nat} {μ : UnitFrac}
    (D : Depth2AdCLO n k d μ) (i : Fin D.terms.length) :
    ((Finset.univ : Finset (Fin n → Fin (k - 1))).filter
      (fun col => (D.terms[i.val]'i.isLt).eval (coloringAssign col) = true)).card * μ.den ≤
      d * μ.num * (k - 1) ^ n := by
  have hsub : (Finset.univ : Finset (Fin n → Fin (k - 1))).filter
        (fun col => (D.terms[i.val]'i.isLt).eval (coloringAssign col) = true) ⊆
      (Finset.univ : Finset (Fin d)).biUnion (fun r =>
        (Finset.univ : Finset (Fin n → Fin (k - 1))).filter (fun col => D.oracle i r col = false)) := by
    intro col hcol; obtain ⟨r, hr⟩ := D.rejects_colorings i col (Finset.mem_filter.mp hcol).2
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, Finset.mem_filter.mpr ⟨Finset.mem_univ col, hr⟩⟩
  calc ((Finset.univ : Finset (Fin n → Fin (k - 1))).filter
          (fun col => (D.terms[i.val]'i.isLt).eval (coloringAssign col) = true)).card * μ.den
      ≤ ((Finset.univ : Finset (Fin d)).biUnion (fun r =>
          (Finset.univ : Finset (Fin n → Fin (k - 1))).filter
            (fun col => D.oracle i r col = false))).card * μ.den :=
        Nat.mul_le_mul_right μ.den (Finset.card_le_card hsub)
    _ ≤ (∑ r : Fin d, ((Finset.univ : Finset (Fin n → Fin (k - 1))).filter
          (fun col => D.oracle i r col = false)).card) * μ.den :=
        Nat.mul_le_mul_right μ.den Finset.card_biUnion_le
    _ = ∑ r : Fin d, ((Finset.univ : Finset (Fin n → Fin (k - 1))).filter
          (fun col => D.oracle i r col = false)).card * μ.den := Finset.sum_mul _ _ _
    _ ≤ ∑ _r : Fin d, μ.num * (k - 1) ^ n := Finset.sum_le_sum fun r _ => D.oracle_local i r
    _ = d * μ.num * (k - 1) ^ n := by simp [Nat.mul_assoc]

private theorem depth2_empty_edges_contra {n : Nat} {μ : UnitFrac}
    (hlt : μ.num < μ.den) (D : Depth2AdCLO n 3 1 μ) (i : Fin D.terms.length)
    (hemp : (D.terms[i.val]'i.isLt).edges = ∅) : False := by
  have hall : (Finset.univ : Finset (Fin n → Fin 2)).filter
      (fun col => (D.terms[i.val]'i.isLt).eval (coloringAssign col) = true) = Finset.univ := by
    ext col; simp [Depth2Term.eval, hemp]
  have hbd := D.term_coloring_card_le i
  change ((Finset.univ : Finset (Fin n → Fin 2)).filter
      (fun col => (D.terms[i.val]'i.isLt).eval (coloringAssign col) = true)).card * μ.den ≤
      1 * μ.num * 2 ^ n at hbd
  rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.one_mul] at hbd
  have hlt2 := Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by decide : 0 < 2) (n := n))
  have hcomm : 2 ^ n * μ.den = μ.den * 2 ^ n := Nat.mul_comm _ _
  omega

private theorem card_two_colorings_half_of_involution {n : Nat}
    (p : (Fin n → Fin 2) → Prop) [DecidablePred p]
    (flip : (Fin n → Fin 2) → (Fin n → Fin 2))
    (hinv : ∀ col, flip (flip col) = col) (hswap : ∀ col, p (flip col) ↔ ¬ p col) :
    2 * ((Finset.univ : Finset (Fin n → Fin 2)).filter p).card = 2 ^ n := by
  let A := (Finset.univ : Finset (Fin n → Fin 2)).filter p
  let B := (Finset.univ : Finset (Fin n → Fin 2)).filter (fun col => ¬ p col)
  have hcard_eq : A.card = B.card := by
    apply Finset.card_bij (fun col _ => flip col)
    · intro col hcol; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hp =>
        (hswap (flip col)).mp (by rw [hinv]; exact (Finset.mem_filter.mp hcol).2) hp⟩
    · intro c₁ _ c₂ _ heq; have := congrArg flip heq; rwa [hinv, hinv] at this
    · intro col hcol; exact ⟨flip col, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hswap col).mpr (Finset.mem_filter.mp hcol).2⟩, hinv col⟩
  have htot := card_filter_add_not (Finset.univ : Finset (Fin n → Fin 2)) p
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at htot
  dsimp only [A, B] at hcard_eq; omega

/-- Exact involution lemma: for distinct `u ≠ v : Fin n`, exactly half of all `2^n` 2-colorings
assign distinct colors to `u` and `v`. -/
theorem card_two_colorings_ne_edge {n : Nat} {u v : Fin n} (huv : u ≠ v) :
    2 * ((Finset.univ : Finset (Fin n → Fin 2)).filter (fun col => col u ≠ col v)).card = 2 ^ n := by
  let flip : (Fin n → Fin 2) → (Fin n → Fin 2) := fun col w => if w = u then ⟨1 - (col u).val, by omega⟩ else col w
  refine card_two_colorings_half_of_involution (fun col => col u ≠ col v) flip (fun col => by
    funext w; dsimp only [flip]; by_cases hw : w = u
    · subst hw; simp only [↓reduceIte]; ext; dsimp; have := (col w).isLt; omega
    · simp only [hw, ↓reduceIte]) (fun col => by
    have hvu : v ≠ u := huv.symm; dsimp only [flip]; simp only [↓reduceIte, hvu, not_not]
    refine ⟨fun hne => by ext; have := (col u).isLt; have := (col v).isLt
                          have : 1 - (col u).val ≠ (col v).val := fun h => hne (Fin.ext h); omega,
      fun heq hbad => by
        have h1 : 1 - (col u).val = (col v).val := congrArg Fin.val hbad
        have h2 : (col u).val = (col v).val := congrArg Fin.val heq
        have := (col u).isLt; omega⟩)

/-- **Regime 1 (Large `μ`, Trivial `O(1)` Size):**
At `μ = 1` for `A_1` (and for `A_2` whenever `1 ≤ n` and `1 / 2 ≤ μ`), `U_{n,3}` vs. `V_{n,3}` is
separated by a `1`-term (`O(1)`) depth-2 `CLO`. -/
theorem depth2_u3_v3_large_mu_O1 (n : Nat) :
    (∃ D : Depth2AdCLO n 3 1 UnitFrac.one, D.size = 1) ∧
    (1 ≤ n → ∀ μ : UnitFrac, UnitFrac.half.le μ → ∃ D : Depth2AdCLO n 3 2 μ, D.size = 1) := by
  constructor
  · exact ⟨⟨[⟨∅⟩], fun _ _ _ => false, fun _ _ => by simp [UnitFrac.one],
      fun _ _ => ⟨⟨0, by simp⟩, decide_eq_true fun _ h => False.elim (Finset.notMem_empty _ h)⟩,
      fun _ _ _ => ⟨⟨0, by decide⟩, rfl⟩⟩, rfl⟩
  · intro hn μ hμ; let v0 : Fin n := ⟨0, hn⟩
    let flip0 : (Fin n → Fin 2) → (Fin n → Fin 2) := fun col w => if w = v0 then ⟨1 - (col v0).val, by omega⟩ else col w
    have hhalf_val : ∀ b : Fin 2,
        2 * ((Finset.univ : Finset (Fin n → Fin 2)).filter (fun col => col v0 = b)).card = 2 ^ n :=
      fun b => card_two_colorings_half_of_involution (fun col => col v0 = b) flip0 (fun col => by
        funext w; dsimp only [flip0]; by_cases hw : w = v0
        · subst hw; simp only [↓reduceIte]; ext; dsimp; have := (col v0).isLt; omega
        · simp only [hw, ↓reduceIte]) (fun col => by
        dsimp only [flip0]; simp only [↓reduceIte]
        refine ⟨fun heq hbad => by
            have h1 : 1 - (col v0).val = b.val := congrArg Fin.val heq
            have h2 : (col v0).val = b.val := congrArg Fin.val hbad
            have := (col v0).isLt; omega,
          fun hne => by ext; dsimp; have := (col v0).isLt; have := b.isLt
                        have : (col v0).val ≠ b.val := fun h => hne (Fin.ext h); omega⟩)
    refine ⟨⟨[⟨∅⟩], fun _ r col => decide (col v0 ≠ r), fun _ r => ?_,
      fun _ _ => ⟨⟨0, by simp⟩, decide_eq_true fun _ h => False.elim (Finset.notMem_empty _ h)⟩,
      fun _ col _ => ⟨col v0, by simp⟩⟩, rfl⟩
    rw [show (Finset.univ : Finset (Fin n → Fin 2)).filter (fun col => decide (col v0 ≠ r) = false) =
      (Finset.univ : Finset (Fin n → Fin 2)).filter (fun col => col v0 = r) by ext col; simp]
    have h1 : ((Finset.univ : Finset (Fin n → Fin 2)).filter (fun col => col v0 = r)).card *
        UnitFrac.half.den ≤ UnitFrac.half.num * 2 ^ n := by
      have := hhalf_val r; dsimp only [UnitFrac.half]; omega
    exact UnitFrac.ratio_mono hμ h1

/-- **Regime 2 Upper Bound (Intermediate `1/2 ≤ μ`, `O(n^2)` Size):**
For `n ≥ 3` and any `μ` with `1 / 2 ≤ μ`, `U_{n,3}` vs. `V_{n,3}` is separated by an `A_1`
depth-2 `CLO` of exact size `n.choose 2`. -/
theorem depth2_u3_v3_mid_mu_upper {n : Nat} (_hn : 3 ≤ n) {μ : UnitFrac}
    (hμ : UnitFrac.half.le μ) : ∃ D : Depth2AdCLO n 3 1 μ, D.size = n.choose 2 := by
  classical
  let edgeSet : Finset (Fin n × Fin n) :=
    (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1.val < p.2.val)
  have hedgeCard : edgeSet.card = n.choose 2 := by
    rw [← card_allKCliques n 2]
    apply Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin n)))
    · intro p hp; have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp hp).2
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (fun h => by rw [h] at hlt; omega)⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1.val < p₁.2.val := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1.val < p₂.2.val := (Finset.mem_filter.mp hp₂).2
      have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
      have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
      · exfalso; rw [h11, h21] at h1; omega
      · exact Prod.ext h11 h22
      · exfalso; rw [h12, h21] at h1; omega
      · exfalso; rw [h12, h22] at h1; omega
    · intro S hS; obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
      by_cases hlt : a.val < b.val
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · have hgt : b.val < a.val := by have : a.val ≠ b.val := fun h => hab (Fin.ext h); omega
        exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
  let es : List (Fin n × Fin n) := edgeSet.toList
  have hes_len : es.length = n.choose 2 := by dsimp only [es]; rw [Finset.length_toList, hedgeCard]
  let terms : List (Depth2Term n) := es.map (fun e => ⟨{e}⟩)
  have hterms_len : terms.length = es.length := List.length_map _
  refine ⟨⟨terms, fun i _ col => let e := es[i.val]'(hterms_len ▸ i.isLt); decide (col e.1 = col e.2), ?_, ?_, ?_⟩,
    by rw [Depth2AdCLO.size, hterms_len, hes_len]⟩
  · intro i _; let e := es[i.val]'(hterms_len ▸ i.isLt)
    have he_mem : e ∈ edgeSet := Finset.mem_toList.mp (List.getElem_mem _)
    have hlt : e.1.val < e.2.val := (Finset.mem_filter.mp he_mem).2
    have hne : e.1 ≠ e.2 := fun h => by rw [h] at hlt; omega
    have hfilt : (Finset.univ : Finset (Fin n → Fin 2)).filter (fun col => decide (col e.1 = col e.2) = false) =
        (Finset.univ : Finset (Fin n → Fin 2)).filter (fun col => col e.1 ≠ col e.2) := by ext col; simp
    rw [hfilt]
    have h1 : ((Finset.univ : Finset (Fin n → Fin 2)).filter (fun col => col e.1 ≠ col e.2)).card *
        UnitFrac.half.den ≤ UnitFrac.half.num * 2 ^ n := by
      have := card_two_colorings_ne_edge hne; dsimp only [UnitFrac.half]; omega
    exact UnitFrac.ratio_mono hμ h1
  · intro S hS; have hSc : S.card = 3 := (Finset.mem_powersetCard.mp hS).2
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega : 0 < (S.erase a).card)
    have hab : b ≠ a := (Finset.mem_erase.mp hb).1; have hbS : b ∈ S := Finset.mem_of_mem_erase hb
    let p : Fin n × Fin n := if a.val < b.val then (a, b) else (b, a)
    have hp_mem : p ∈ edgeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      dsimp only [p]; split_ifs with hlt
      · exact hlt
      · dsimp only; have : a.val ≠ b.val := fun h => hab (Fin.ext h).symm; omega⟩
    obtain ⟨idx, hidx, hp_eq⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hp_mem)
    refine ⟨⟨idx, hterms_len.symm ▸ hidx⟩, ?_⟩
    have hterm_eq : terms[idx]'(hterms_len.symm ▸ hidx) = ⟨{p}⟩ := by dsimp only [terms]; rw [List.getElem_map, hp_eq]
    rw [hterm_eq, Depth2Term.eval_cliqueAssign_iff]; intro e he; rw [Finset.mem_singleton.mp he]; dsimp only [p]
    split_ifs <;> [exact ⟨ha, hbS, hab.symm⟩; exact ⟨hbS, ha, hab⟩]
  · intro i col hacc; refine ⟨⟨0, by decide⟩, ?_⟩
    let e := es[i.val]'(hterms_len ▸ i.isLt)
    have hterm_eq : terms[i.val]'i.isLt = ⟨{e}⟩ := by dsimp only [terms, e]; rw [List.getElem_map]
    rw [hterm_eq] at hacc
    exact decide_eq_false ((coloringAssign_edgeVar col e.1 e.2).mp
      ((of_decide_eq_true hacc) e (Finset.mem_singleton_self e)))

/-- **Regime 2 Lower Bound (Intermediate `μ < 1`, `Ω(n^2)` Size):**
For `n ≥ 3` and any `μ < 1`, every `A_1` depth-2 `CLO` separating `U_{n,3}` from `V_{n,3}` has
size `6 * D.size ≥ n * (n - 1)` (i.e., `Ω(n^2)`). -/
theorem depth2_u3_v3_mid_mu_lower {n : Nat} (hn : 3 ≤ n) {μ : UnitFrac}
    (hμ : μ.lt UnitFrac.one) (D : Depth2AdCLO n 3 1 μ) : n * (n - 1) ≤ 6 * D.size := by
  have hlt1 : μ.num < μ.den := by simpa [UnitFrac.lt, UnitFrac.one] using hμ
  have hcover : allKCliques n 3 ⊆ (Finset.univ : Finset (Fin D.terms.length)).biUnion (fun i =>
      (allKCliques n 3).filter (fun S => (D.terms[i.val]'i.isLt).eval (cliqueAssign S) = true)) := fun S hS => by
    obtain ⟨i, hi⟩ := D.accepts_cliques S hS
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hS, hi⟩⟩
  have hterm_le : ∀ i ∈ (Finset.univ : Finset (Fin D.terms.length)),
      ((allKCliques n 3).filter (fun S => (D.terms[i.val]'i.isLt).eval (cliqueAssign S) = true)).card ≤ n - 2 := by
    intro i _; let T := D.terms[i.val]'i.isLt
    by_cases hne : ((allKCliques n 3).filter (fun S => T.eval (cliqueAssign S) = true)).Nonempty
    · obtain ⟨S₀, hS₀⟩ := hne; have hS₀_acc : T.eval (cliqueAssign S₀) = true := (Finset.mem_filter.mp hS₀).2
      obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr (fun hemp => depth2_empty_edges_contra hlt1 D i hemp)
      have hv_ge2 : 2 ≤ T.verts.card := by
        calc 2 = ({e.1, e.2} : Finset (Fin n)).card :=
              (Finset.card_pair ((T.eval_cliqueAssign_iff S₀).mp hS₀_acc e he).2.2).symm
          _ ≤ T.verts.card := Finset.card_le_card fun w hw => Finset.mem_biUnion.mpr ⟨e, he, hw⟩
      calc ((allKCliques n 3).filter (fun S => T.eval (cliqueAssign S) = true)).card
          ≤ ((allKCliques n 3).filter (fun S => T.verts ⊆ S)).card := Finset.card_le_card fun S hS =>
            Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hS).1, T.verts_subset_of_clique (Finset.mem_filter.mp hS).2⟩
        _ ≤ (n - 2).choose (3 - 2) := card_kCliques_containing_le hn T.verts hv_ge2
        _ = n - 2 := by simp
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne, Finset.card_empty]; exact Nat.zero_le _
  have hchoose_le : n.choose 3 ≤ D.size * (n - 2) := by
    calc n.choose 3 = (allKCliques n 3).card := (card_allKCliques n 3).symm
      _ ≤ _ := Finset.card_le_card hcover
      _ ≤ (Finset.univ : Finset (Fin D.terms.length)).card * (n - 2) := card_biUnion_le_mul _ _ (n - 2) hterm_le
      _ = D.size * (n - 2) := by simp [Depth2AdCLO.size]
  have h6 : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
    have h1 := Nat.descFactorial_eq_factorial_mul_choose n 3
    have hdf : n.descFactorial 3 = n * (n - 1) * (n - 2) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.mul_one, Nat.sub_zero]; ac_rfl
    rw [show (3 : Nat).factorial = 6 by decide, hdf] at h1; exact h1.symm
  have hmul : (n * (n - 1)) * (n - 2) ≤ (6 * D.size) * (n - 2) := by
    calc (n * (n - 1)) * (n - 2) = 6 * n.choose 3 := h6.symm
      _ ≤ 6 * (D.size * (n - 2)) := Nat.mul_le_mul_left 6 hchoose_le
      _ = (6 * D.size) * (n - 2) := (Nat.mul_assoc 6 D.size (n - 2)).symm
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

/-- Build the clique conjunction `Depth2Term n` requiring all edges among vertices of `S`. -/
def cliqueDepth2Term {n : Nat} (S : Finset (Fin n)) : Depth2Term n :=
  ⟨(S ×ˢ S).filter (fun p => p.1 ≠ p.2)⟩

/-- `cliqueDepth2Term X` accepts `cliqueAssign S` iff `X ⊆ S` (when `2 ≤ X.card`). -/
theorem cliqueDepth2Term_eval_cliqueAssign {n : Nat} {X S : Finset (Fin n)} (hX : 2 ≤ X.card) :
    (cliqueDepth2Term X).eval (cliqueAssign S) = true ↔ X ⊆ S := by
  rw [Depth2Term.eval_cliqueAssign_iff]
  constructor
  · intro h u hu
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu]; omega : 0 < (X.erase u).card)
    exact (h (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_of_mem_erase hv⟩,
      (Finset.mem_erase.mp hv).1.symm⟩)).1
  · intro hXS e he
    have ⟨hprod, hne⟩ := Finset.mem_filter.mp he; have ⟨h1, h2⟩ := Finset.mem_product.mp hprod
    exact ⟨hXS h1, hXS h2, hne⟩

/-- `cliqueDepth2Term X` accepts `coloringAssign col` iff `X` is rainbow under `col`. -/
theorem cliqueDepth2Term_eval_coloringAssign {n s : Nat} (X : Finset (Fin n))
    (col : Fin n → Fin s) :
    (cliqueDepth2Term X).eval (coloringAssign col) = true ↔ isRainbow col X := by
  simp only [cliqueDepth2Term, Depth2Term.eval, decide_eq_true_eq, coloringAssign_edgeVar,
    Finset.mem_filter, Finset.mem_product, isRainbow]
  exact ⟨fun h u hu v hv huv => h (u, v) ⟨⟨hu, hv⟩, huv⟩,
    fun h e ⟨⟨h1, h2⟩, hne⟩ => h e.1 h1 e.2 h2 hne⟩

/-- **Regime 3 Upper Bound (Small `μ`, `O(n^3)` Size — works even at `μ = 0`):**
For `n ≥ 3` and ANY `μ : UnitFrac`, `U_{n,3}` vs. `V_{n,3}` is separated by an `A_1` depth-2 `CLO`
of size `n.choose 3` (all triangles, zero oracle rejections). -/
theorem depth2_u3_v3_small_mu_upper {n : Nat} (_hn : 3 ≤ n) (μ : UnitFrac) :
    ∃ D : Depth2AdCLO n 3 1 μ, D.size = n.choose 3 := by
  classical
  let tris : List (Finset (Fin n)) := (allKCliques n 3).toList
  have hlen : tris.length = n.choose 3 := by dsimp only [tris]; rw [Finset.length_toList, card_allKCliques]
  let terms : List (Depth2Term n) := tris.map cliqueDepth2Term
  have hterms_len : terms.length = tris.length := List.length_map _
  refine ⟨⟨terms, fun _ _ _ => true, fun _ _ => by simp, ?_, ?_⟩,
    by rw [Depth2AdCLO.size, hterms_len, hlen]⟩
  · intro S hS
    obtain ⟨idx, hidx, hSeq⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hS)
    refine ⟨⟨idx, hterms_len.symm ▸ hidx⟩, ?_⟩
    have hterm_eq : terms[idx]'(hterms_len.symm ▸ hidx) = cliqueDepth2Term S := by
      dsimp only [terms]; rw [List.getElem_map, hSeq]
    rw [hterm_eq]
    exact (cliqueDepth2Term_eval_cliqueAssign
      (by rw [(Finset.mem_powersetCard.mp hS).2]; decide)).mpr (Finset.Subset.refl S)
  · intro i col hacc; exfalso
    let S := tris[i.val]'(hterms_len ▸ i.isLt)
    have hSc : S.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.getElem_mem _))).2
    have hterm_eq : terms[i.val]'i.isLt = cliqueDepth2Term S := by dsimp only [terms, S]; rw [List.getElem_map]
    rw [hterm_eq, cliqueDepth2Term_eval_coloringAssign] at hacc
    have hinj : Set.InjOn col (S : Set (Fin n)) := fun u hu v hv heq => by
      by_contra hne; exact hacc u hu v hv hne heq
    have hle : S.card ≤ (Finset.univ : Finset (Fin 2)).card := by
      rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card (Finset.subset_univ _)
    rw [hSc, Finset.card_univ, Fintype.card_fin] at hle; omega

/-- **Regime 3 Lower Bound (Small `μ < 1/2`, Exact `Θ(n^3)` Size):**
For `n ≥ 3` and any `μ < 1 / 2`, every `A_1` depth-2 `CLO` separating `U_{n,3}` from `V_{n,3}`
requires at least `n.choose 3` terms. -/
theorem depth2_u3_v3_small_mu_lower {n : Nat} (hn : 3 ≤ n) {μ : UnitFrac}
    (hμ : μ.lt UnitFrac.half) (D : Depth2AdCLO n 3 1 μ) : n.choose 3 ≤ D.size := by
  classical
  have hlt_half : 2 * μ.num < μ.den := by
    have := hμ; dsimp only [UnitFrac.lt, UnitFrac.half] at this; omega
  have hverts_eq : ∀ (i : Fin D.terms.length) (S : Finset (Fin n)),
      S ∈ allKCliques n 3 → (D.terms[i.val]'i.isLt).eval (cliqueAssign S) = true →
      (D.terms[i.val]'i.isLt).verts = S := by
    intro i S hS hacc; let T := D.terms[i.val]'i.isLt
    have hsub : T.verts ⊆ S := T.verts_subset_of_clique hacc
    have hSc : S.card = 3 := (Finset.mem_powersetCard.mp hS).2
    have hnoloop : ∀ e ∈ T.edges, e.1 ≠ e.2 := fun e he => ((T.eval_cliqueAssign_iff S).mp hacc e he).2.2
    have hge3 : 3 ≤ T.verts.card := by
      by_contra hlt3
      obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr (fun hemp => depth2_empty_edges_contra (by omega) D i hemp)
      have hne : e.1 ≠ e.2 := hnoloop e he
      have hs2 : ({e.1, e.2} : Finset (Fin n)) ⊆ T.verts := fun w hw => Finset.mem_biUnion.mpr ⟨e, he, hw⟩
      have hcard2 : T.verts.card = 2 := by
        have : 2 ≤ T.verts.card := (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hs2); omega
      have heq_pair : T.verts = {e.1, e.2} :=
        (Finset.eq_of_subset_of_card_le hs2 (by rw [Finset.card_pair hne, hcard2])).symm
      have hsub_col : (Finset.univ : Finset (Fin n → Fin 2)).filter (fun col => col e.1 ≠ col e.2) ⊆
          (Finset.univ : Finset (Fin n → Fin 2)).filter (fun col => T.eval (coloringAssign col) = true) := by
        intro col hcol
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ col, T.eval_coloringAssign_of_rainbow hnoloop ?_⟩
        intro u hu v hv huv; rw [heq_pair] at hu hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact False.elim (huv rfl)
        · exact (Finset.mem_filter.mp hcol).2
        · exact (Finset.mem_filter.mp hcol).2.symm
        · exact False.elim (huv rfl)
      have hbd := D.term_coloring_card_le i
      change ((Finset.univ : Finset (Fin n → Fin 2)).filter
          (fun col => T.eval (coloringAssign col) = true)).card * μ.den ≤ 1 * μ.num * 2 ^ n at hbd
      have hmul : 2 ^ n * μ.den ≤ (2 * μ.num) * 2 ^ n := by
        calc 2 ^ n * μ.den = 2 * (((Finset.univ : Finset (Fin n → Fin 2)).filter
                (fun col => col e.1 ≠ col e.2)).card * μ.den) := by rw [← Nat.mul_assoc, card_two_colorings_ne_edge hne]
          _ ≤ 2 * (((Finset.univ : Finset (Fin n → Fin 2)).filter
                (fun col => T.eval (coloringAssign col) = true)).card * μ.den) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right μ.den (Finset.card_le_card hsub_col))
          _ ≤ 2 * (1 * μ.num * 2 ^ n) := Nat.mul_le_mul_left 2 hbd
          _ = (2 * μ.num) * 2 ^ n := by ring
      have hlt2 := Nat.mul_lt_mul_of_pos_right hlt_half (Nat.pow_pos (by decide : 0 < 2) (n := n))
      have hcomm : 2 ^ n * μ.den = μ.den * 2 ^ n := Nat.mul_comm _ _
      omega
    exact Finset.eq_of_subset_of_card_le hsub (by dsimp only [T] at hge3; omega)
  have hpos_len : 0 < D.terms.length := by
    obtain ⟨S₀, hS₀⟩ := Finset.card_pos.mp (by rw [card_allKCliques]; exact Nat.choose_pos hn)
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (Classical.choose (D.accepts_cliques S₀ hS₀)).isLt
  let witness : Finset (Fin n) → Fin D.terms.length := fun S =>
    if hS : S ∈ allKCliques n 3 then Classical.choose (D.accepts_cliques S hS) else ⟨0, hpos_len⟩
  have hinj : Set.InjOn witness (allKCliques n 3 : Set (Finset (Fin n))) := by
    intro S₁ hS₁ S₂ hS₂ heq
    have h1 : witness S₁ = Classical.choose (D.accepts_cliques S₁ hS₁) := by
      dsimp only [witness]; split_ifs with h
      · rfl
      · exact False.elim (h (Finset.mem_coe.mp hS₁))
    have h2 : witness S₂ = Classical.choose (D.accepts_cliques S₂ hS₂) := by
      dsimp only [witness]; split_ifs with h
      · rfl
      · exact False.elim (h (Finset.mem_coe.mp hS₂))
    rw [h1, h2] at heq
    rw [← hverts_eq _ S₁ hS₁ (Classical.choose_spec (D.accepts_cliques S₁ hS₁)), heq,
      hverts_eq _ S₂ hS₂ (Classical.choose_spec (D.accepts_cliques S₂ hS₂))]
  calc n.choose 3 = (allKCliques n 3).card := (card_allKCliques n 3).symm
    _ = ((allKCliques n 3).image witness).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin D.terms.length)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = D.size := by simp [Depth2AdCLO.size]

/-- **Krajíček–Oliveira (2018) Exact Depth-2 `μ` Phase Transitions on `U_{n,3}` vs. `V_{n,3}`
(`krajicekOliveira_depth2_u3_v3_phase_transitions`):**
Packages all three exact regimes for `n ≥ 3`:
1. Large `μ` (`μ = 1` for `A_1`, or `μ ≥ 1/2` for `A_2`): trivial `O(1)` (`size = 1`).
2. Intermediate `μ` (`1/2 ≤ μ < 1` for `A_1`): exact `Θ(n^2)` (`n(n-1)/6 ≤ s ≤ n.choose 2`).
3. Small `μ` (`0 ≤ μ < 1/2` for `A_1`): exact `Θ(n^3)` (`s = n.choose 3`). -/
theorem krajicekOliveira_depth2_u3_v3_phase_transitions {n : Nat} (hn : 3 ≤ n) :
    ((∃ D : Depth2AdCLO n 3 1 UnitFrac.one, D.size = 1) ∧
     (∀ μ : UnitFrac, UnitFrac.half.le μ → ∃ D : Depth2AdCLO n 3 2 μ, D.size = 1)) ∧
    (∀ μ : UnitFrac, UnitFrac.half.le μ → μ.lt UnitFrac.one →
      (∃ D : Depth2AdCLO n 3 1 μ, D.size = n.choose 2) ∧
      (∀ D : Depth2AdCLO n 3 1 μ, n * (n - 1) ≤ 6 * D.size)) ∧
    (∀ μ : UnitFrac, μ.lt UnitFrac.half →
      (∃ D : Depth2AdCLO n 3 1 μ, D.size = n.choose 3) ∧
      (∀ D : Depth2AdCLO n 3 1 μ, n.choose 3 ≤ D.size)) :=
  ⟨⟨(depth2_u3_v3_large_mu_O1 n).1, (depth2_u3_v3_large_mu_O1 n).2 (by omega)⟩,
   fun _ hlo hhi => ⟨depth2_u3_v3_mid_mu_upper hn hlo, depth2_u3_v3_mid_mu_lower hn hhi⟩,
   fun μ hlt => ⟨depth2_u3_v3_small_mu_upper hn μ, depth2_u3_v3_small_mu_lower hn hlt⟩⟩

/-! ### `A_1` `n^{O(√k)}` Upper Bound & `A_d` `n^{Ω(√k)}` Lower Bound on `U_{n,k}` vs. `V_{n,k}` -/

private theorem card_rainbow_insert_mul {n s : Nat} (hs : 0 < s) (a : Fin n) (X : Finset (Fin n))
    (ha : a ∉ X) :
    s * ((Finset.univ : Finset (Fin n → Fin s)).filter (fun col => isRainbow col (insert a X))).card =
      (s - X.card) * ((Finset.univ : Finset (Fin n → Fin s)).filter (fun col => isRainbow col X)).card := by
  classical
  let c0 : Fin s := ⟨0, hs⟩; let Rest := {x : Fin n // x ≠ a} → Fin s
  let ext : Rest → Fin s → (Fin n → Fin s) := fun g c x => if hx : x = a then c else g ⟨x, hx⟩
  have hext_eq : ∀ g c, ext g c a = c := fun g c => by simp [ext]
  have hext_ne : ∀ g c x (hx : x ≠ a), ext g c x = g ⟨x, hx⟩ := fun g c x hx => by simp [ext, hx]
  have hext_X : ∀ g c₁ c₂, isRainbow (ext g c₁) X ↔ isRainbow (ext g c₂) X := fun g c₁ c₂ =>
    ⟨fun hr u hu v hv huv => by
        have hua : u ≠ a := fun h => ha (h ▸ hu); have hva : v ≠ a := fun h => ha (h ▸ hv)
        have := hr u hu v hv huv; rwa [hext_ne g c₁ u hua, hext_ne g c₁ v hva,
          ← hext_ne g c₂ u hua, ← hext_ne g c₂ v hva] at this,
     fun hr u hu v hv huv => by
        have hua : u ≠ a := fun h => ha (h ▸ hu); have hva : v ≠ a := fun h => ha (h ▸ hv)
        have := hr u hu v hv huv; rwa [hext_ne g c₂ u hua, hext_ne g c₂ v hva,
          ← hext_ne g c₁ u hua, ← hext_ne g c₁ v hva] at this⟩
  have hbij : ∀ (P : (Fin n → Fin s) → Prop) [DecidablePred P]
      [DecidablePred fun gc : Rest × Fin s => P (ext gc.1 gc.2)],
      ((Finset.univ : Finset (Fin n → Fin s)).filter P).card =
        ((Finset.univ : Finset (Rest × Fin s)).filter (fun gc => P (ext gc.1 gc.2))).card := by
    intro P _ _; apply Finset.card_bij (fun col _ => (fun x : {x : Fin n // x ≠ a} => col x.1, col a))
    · intro col hcol; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have heq : ext (fun x : {x : Fin n // x ≠ a} => col x.1) (col a) = col := by
        funext x; dsimp only [ext]; split_ifs with hx <;> [subst hx; skip] <;> rfl
      rw [heq]; exact (Finset.mem_filter.mp hcol).2
    · intro col₁ _ col₂ _ heq; funext x; by_cases hx : x = a
      · subst hx; exact congrArg Prod.snd heq
      · exact congrFun (congrArg Prod.fst heq) ⟨x, hx⟩
    · intro ⟨g, c⟩ hgc; exact ⟨ext g c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hgc).2⟩,
        Prod.ext (funext fun x => hext_ne g c x.1 x.2) (hext_eq g c)⟩
  let G : Finset Rest := (Finset.univ : Finset Rest).filter (fun g => isRainbow (ext g c0) X)
  have hX_card : ((Finset.univ : Finset (Fin n → Fin s)).filter (fun col => isRainbow col X)).card = G.card * s := by
    rw [hbij (fun col => isRainbow col X)]
    have hprod : (Finset.univ : Finset (Rest × Fin s)).filter (fun gc => isRainbow (ext gc.1 gc.2) X) =
        G ×ˢ (Finset.univ : Finset (Fin s)) := by
      ext ⟨g, c⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true, G]
      exact hext_X g c c0
    rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hIns_card : ((Finset.univ : Finset (Fin n → Fin s)).filter
      (fun col => isRainbow col (insert a X))).card = G.card * (s - X.card) := by
    rw [hbij (fun col => isRainbow col (insert a X)), Finset.card_filter, Fintype.sum_prod_type]
    have hsumG : ∑ g : Rest, ∑ c : Fin s, (if isRainbow (ext g c) (insert a X) then 1 else 0) =
        ∑ g ∈ G, ((Finset.univ : Finset (Fin s)).filter (fun c => c ∉ X.image (ext g c0))).card := by
      calc _ = ∑ g ∈ G, ∑ c : Fin s, (if isRainbow (ext g c) (insert a X) then 1 else 0) := by
            symm; apply Finset.sum_subset (Finset.subset_univ G); intro g _ hg; apply Finset.sum_eq_zero; intro c _
            have hnot : ¬ isRainbow (ext g c) (insert a X) := fun hr =>
              hg (Finset.mem_filter.mpr ⟨Finset.mem_univ g, (hext_X g c c0).mp fun u hu v hv huv =>
                hr u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv) huv⟩)
            simp [hnot]
        _ = _ := Finset.sum_congr rfl fun g hg => by
            have hrX : isRainbow (ext g c0) X := (Finset.mem_filter.mp hg).2
            rw [Finset.card_filter]; refine Finset.sum_congr rfl fun c _ => ?_
            have hiff : isRainbow (ext g c) (insert a X) ↔ c ∉ X.image (ext g c0) := by
              constructor
              · intro hr hmem; obtain ⟨u, huX, hcu⟩ := Finset.mem_image.mp hmem
                have hua : u ≠ a := fun h => ha (h ▸ huX)
                have hne := hr a (Finset.mem_insert_self a X) u (Finset.mem_insert_of_mem huX) hua.symm
                rw [hext_eq, hext_ne g c u hua] at hne; rw [hext_ne g c0 u hua] at hcu; exact hne hcu.symm
              · intro hnot u hu v hv huv
                rcases Finset.mem_insert.mp hu with hua' | huX <;> rcases Finset.mem_insert.mp hv with hva' | hvX
                · exact False.elim (huv (hua'.trans hva'.symm))
                · rw [hua']; intro heq; have hva : v ≠ a := fun h => ha (h ▸ hvX)
                  rw [hext_eq, hext_ne g c v hva] at heq
                  exact hnot (Finset.mem_image.mpr ⟨v, hvX, by rw [hext_ne g c0 v hva, ← heq]⟩)
                · rw [hva']; intro heq; have hua : u ≠ a := fun h => ha (h ▸ huX)
                  rw [hext_eq, hext_ne g c u hua] at heq
                  exact hnot (Finset.mem_image.mpr ⟨u, huX, by rw [hext_ne g c0 u hua, heq]⟩)
                · exact (hext_X g c c0).mpr hrX u huX v hvX huv
            simp [hiff]
    rw [hsumG, Finset.sum_congr rfl fun g hg => by
      have hrX : isRainbow (ext g c0) X := (Finset.mem_filter.mp hg).2
      have hinj : Set.InjOn (ext g c0) (X : Set (Fin n)) := fun u hu v hv heq => by
        by_contra hne; exact hrX u hu v hv hne heq
      have hcompl : (Finset.univ : Finset (Fin s)).filter (fun c => c ∉ X.image (ext g c0)) =
          Finset.univ \ X.image (ext g c0) := by ext c; simp
      rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injOn hinj]]; simp
  rw [hIns_card, hX_card]; ring

/-- **Exact Descending-Factorial Rainbow Coloring Identity:**
For every `s > 0` and vertex subset `X ⊆ Fin n`,
`#{col : Fin n → Fin s | isRainbow col X} * s ^ X.card = s.descFactorial X.card * s ^ n`. -/
theorem card_rainbow_mul_pow_eq_descFactorial {n s : Nat} (hs : 0 < s) (X : Finset (Fin n)) :
    ((Finset.univ : Finset (Fin n → Fin s)).filter (fun col => isRainbow col X)).card *
      s ^ X.card = s.descFactorial X.card * s ^ n := by
  induction X using Finset.induction with
  | empty =>
      have hall : (Finset.univ : Finset (Fin n → Fin s)).filter (fun col => isRainbow col ∅) =
          Finset.univ := by ext col; simp [isRainbow]
      rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        Finset.card_empty, Nat.pow_zero, Nat.mul_one, Nat.descFactorial_zero, Nat.one_mul]
  | insert a X ha ih =>
      rw [Finset.card_insert_of_notMem ha, Nat.pow_succ, Nat.descFactorial_succ]
      calc ((Finset.univ : Finset (Fin n → Fin s)).filter
              (fun col => isRainbow col (insert a X))).card * (s ^ X.card * s)
          = (s * ((Finset.univ : Finset (Fin n → Fin s)).filter
              (fun col => isRainbow col (insert a X))).card) * s ^ X.card := by ac_rfl
        _ = ((s - X.card) * ((Finset.univ : Finset (Fin n → Fin s)).filter
              (fun col => isRainbow col X)).card) * s ^ X.card := by
            rw [card_rainbow_insert_mul hs a X ha]
        _ = (s - X.card) * (s.descFactorial X.card * s ^ n) := by rw [Nat.mul_assoc, ih]
        _ = (s - X.card) * s.descFactorial X.card * s ^ n := (Nat.mul_assoc _ _ _).symm

private theorem nat_bernoulli_two_term (a b : Nat) :
    ∀ m : Nat, 1 ≤ m → a ^ m + m * a ^ (m - 1) * b ≤ (a + b) ^ m
  | 0, hm => by omega
  | 1, _ => by simp
  | m + 2, _ => by
      have ih := nat_bernoulli_two_term a b (m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at ih ⊢
      have h1 := Nat.mul_le_mul_right (a + b) ih
      have h2 : (a ^ (m + 1) + (m + 1) * a ^ m * b) * (a + b) =
          a ^ (m + 2) + (m + 2) * a ^ (m + 1) * b + (m + 1) * a ^ m * b * b := by
        rw [Nat.pow_succ a (m + 1), Nat.pow_succ a m]; ring
      rw [Nat.pow_succ (a + b) (m + 1), show m + 2 - 1 = m + 1 by omega]; omega

private theorem descFactorial_add_local (s a : Nat) :
    ∀ b : Nat, s.descFactorial (a + b) = s.descFactorial a * (s - a).descFactorial b
  | 0 => by simp
  | b + 1 => by
      rw [← Nat.add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ,
        descFactorial_add_local s a b, Nat.sub_sub]; ac_rfl

/-- **Constructive Birthday-Paradox Bound (`bernoulli_descFactorial_bound`):**
For `s ≥ 1`, `m = Nat.sqrt s + 1`, and any `r : Nat`,
`2 ^ r * s.descFactorial ((r + 1) * m) ≤ s ^ ((r + 1) * m)`. -/
theorem bernoulli_descFactorial_bound {s : Nat} (_hs : 1 ≤ s) (r : Nat) :
    let m := Nat.sqrt s + 1
    2 ^ r * s.descFactorial ((r + 1) * m) ≤ s ^ ((r + 1) * m) := by
  intro m; by_cases hgt : s < (r + 1) * m
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt, Nat.mul_zero]; exact Nat.zero_le _
  · have hle : (r + 1) * m ≤ s := Nat.le_of_not_lt hgt
    have hm1 : 1 ≤ m := by dsimp only [m]; omega
    have hms : m ≤ s := Nat.le_trans (Nat.le_mul_of_pos_left m (Nat.succ_pos r)) hle
    have hlt_sq : s < m * m := Nat.lt_succ_sqrt s
    have hbern := nat_bernoulli_two_term (s - m) m m hm1; rw [Nat.sub_add_cancel hms] at hbern
    have htwo : 2 * (s - m) ^ m ≤ s ^ m := by
      have hpow_split : (s - m) ^ m = (s - m) ^ (m - 1) * (s - m) := by
        have hm_eq : m = (m - 1) + 1 := by omega
        conv_lhs => arg 2; rw [hm_eq]
        rw [Nat.pow_succ]
      have hle_term : (s - m) ^ m ≤ m * (s - m) ^ (m - 1) * m := by
        calc (s - m) ^ m = (s - m) ^ (m - 1) * (s - m) := hpow_split
          _ ≤ (s - m) ^ (m - 1) * (m * m) := Nat.mul_le_mul_left _ (by omega)
          _ = m * (s - m) ^ (m - 1) * m := by ac_rfl
      omega
    have htwo_r : 2 ^ r * (s - m) ^ (r * m) ≤ s ^ (r * m) := by
      calc 2 ^ r * (s - m) ^ (r * m) = (2 * (s - m) ^ m) ^ r := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm m r]
        _ ≤ (s ^ m) ^ r := Nat.pow_le_pow_left htwo r
        _ = s ^ (r * m) := by rw [← Nat.pow_mul, Nat.mul_comm m r]
    rw [show (r + 1) * m = m + r * m by ring, descFactorial_add_local, Nat.pow_add]
    calc 2 ^ r * (s.descFactorial m * (s - m).descFactorial (r * m))
        ≤ 2 ^ r * (s ^ m * (s - m) ^ (r * m)) := Nat.mul_le_mul_left _
            (Nat.mul_le_mul (Nat.descFactorial_le_pow s m) (Nat.descFactorial_le_pow (s - m) (r * m)))
      _ = s ^ m * (2 ^ r * (s - m) ^ (r * m)) := by ac_rfl
      _ ≤ s ^ m * s ^ (r * m) := Nat.mul_le_mul_left _ htwo_r

/-- **Krajíček–Oliveira (2018) `A_1` `n^{O(√k)}` Upper Bound (`krajicekOliveira_A1_upper_bound`):**
For any `2 ≤ k ≤ n`, positive `μ : UnitFrac`, `r := Nat.clog 2 μ.den`, and
`ℓ := (r + 1) * (Nat.sqrt (k - 1) + 1) ≤ k`, there exists `D : Depth2AdCLO n k 1 μ` with
`D.size = n.choose ℓ ≤ n ^ ℓ` (yielding `n ^ (7 * (Nat.sqrt (k - 1) + 1))` at `μ = 1/50`). -/
theorem krajicekOliveira_A1_upper_bound {n k : Nat} (hk : 2 ≤ k) (μ : UnitFrac) (hμ : 0 < μ.num)
    (hℓk : (Nat.clog 2 μ.den + 1) * (Nat.sqrt (k - 1) + 1) ≤ k) (_hkn : k ≤ n) :
    let ℓ := (Nat.clog 2 μ.den + 1) * (Nat.sqrt (k - 1) + 1)
    ∃ D : Depth2AdCLO n k 1 μ, D.size = n.choose ℓ ∧ D.size ≤ n ^ ℓ := by
  classical
  let r := Nat.clog 2 μ.den; let ℓ := (r + 1) * (Nat.sqrt (k - 1) + 1)
  have hℓ2 : 2 ≤ ℓ := Nat.le_trans (by have := Nat.le_sqrt.mpr (by omega : 1 * 1 ≤ k - 1); omega)
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos r))
  let sets : List (Finset (Fin n)) := (allKCliques n ℓ).toList
  have hlen : sets.length = n.choose ℓ := by dsimp only [sets]; rw [Finset.length_toList, card_allKCliques]
  let terms : List (Depth2Term n) := sets.map cliqueDepth2Term
  have hterms_len : terms.length = sets.length := List.length_map _
  refine ⟨⟨terms, fun i _ col => !decide (isRainbow col (sets[i.val]'(hterms_len ▸ i.isLt))), ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i _; let X := sets[i.val]'(hterms_len ▸ i.isLt)
    have hX_card : X.card = ℓ := (Finset.mem_powersetCard.mp (Finset.mem_toList.mp (List.getElem_mem _))).2
    have hfilt : (Finset.univ : Finset (Fin n → Fin (k - 1))).filter (fun col => (!decide (isRainbow col X)) = false) =
        (Finset.univ : Finset (Fin n → Fin (k - 1))).filter (fun col => isRainbow col X) := by ext col; simp
    change ((Finset.univ : Finset (Fin n → Fin (k - 1))).filter
        (fun col => (!decide (isRainbow col X)) = false)).card * μ.den ≤ μ.num * (k - 1) ^ n
    rw [hfilt]; have hs1 : 1 ≤ k - 1 := by omega
    have hmul : (((Finset.univ : Finset (Fin n → Fin (k - 1))).filter (fun col => isRainbow col X)).card * μ.den) *
        (k - 1) ^ ℓ ≤ (μ.num * (k - 1) ^ n) * (k - 1) ^ ℓ := by
      calc _ = (((Finset.univ : Finset (Fin n → Fin (k - 1))).filter
              (fun col => isRainbow col X)).card * (k - 1) ^ X.card) * μ.den := by rw [hX_card]; ac_rfl
        _ = (μ.den * (k - 1).descFactorial ℓ) * (k - 1) ^ n := by
            rw [card_rainbow_mul_pow_eq_descFactorial hs1 X, hX_card]; ac_rfl
        _ ≤ (2 ^ r * (k - 1).descFactorial ℓ) * (k - 1) ^ n :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) μ.den))
        _ ≤ (k - 1) ^ ℓ * (k - 1) ^ n := Nat.mul_le_mul_right _ (bernoulli_descFactorial_bound hs1 r)
        _ ≤ (μ.num * (k - 1) ^ n) * (k - 1) ^ ℓ := by
            have h1 := Nat.mul_le_mul_right ((k - 1) ^ n * (k - 1) ^ ℓ) hμ
            simpa only [Nat.one_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h1
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos hs1)
  · intro S hS; have hSc : S.card = k := (Finset.mem_powersetCard.mp hS).2
    obtain ⟨X, hXS, hXcard⟩ := Finset.exists_subset_card_eq (by dsimp only [ℓ, r]; omega : ℓ ≤ S.card)
    have hX_list : X ∈ sets := Finset.mem_toList.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hXcard⟩)
    obtain ⟨idx, hidx, hXeq⟩ := List.getElem_of_mem hX_list
    refine ⟨⟨idx, hterms_len.symm ▸ hidx⟩, ?_⟩
    have hterm_eq : terms[idx]'(hterms_len.symm ▸ hidx) = cliqueDepth2Term X := by
      dsimp only [terms]; rw [List.getElem_map, hXeq]
    rw [hterm_eq, cliqueDepth2Term_eval_cliqueAssign (hXcard.symm ▸ hℓ2)]; exact hXS
  · intro i col hacc; refine ⟨⟨0, by decide⟩, ?_⟩; let X := sets[i.val]'(hterms_len ▸ i.isLt)
    have hterm_eq : terms[i.val]'i.isLt = cliqueDepth2Term X := by dsimp only [terms, X]; rw [List.getElem_map]
    rw [hterm_eq, cliqueDepth2Term_eval_coloringAssign] at hacc
    simp only [Bool.not_eq_false', decide_eq_true_eq]; exact hacc
  · rw [Depth2AdCLO.size, hterms_len, hlen]
  · rw [Depth2AdCLO.size, hterms_len, hlen]
    calc n.choose ℓ ≤ n.descFactorial ℓ := by
          have := Nat.descFactorial_eq_factorial_mul_choose n ℓ
          have := Nat.mul_le_mul_right (n.choose ℓ) (Nat.factorial_pos ℓ); omega
      _ ≤ n ^ ℓ := Nat.descFactorial_le_pow n ℓ

/-- **Krajíček–Oliveira (2018) `A_d` Depth-2 `n^{Ω(√k)}` Lower Bound
(`krajicekOliveira_Ad_depth2_lower_bound`):**
For any `2 ≤ k ≤ n`, `w ≤ k`, `2 * w.choose 2 ≤ k - 1`, and `2 * d * μ.num < μ.den`, every
separating `Depth2AdCLO n k d μ` satisfies `n ^ w ≤ D.size * k ^ w`. -/
theorem krajicekOliveira_Ad_depth2_lower_bound {n k d w : Nat}
    (hk : 2 ≤ k) (hwk : w ≤ k) (hkn : k ≤ n) (h2w : 2 * w.choose 2 ≤ k - 1)
    {μ : UnitFrac} (hdμ : 2 * d * μ.num < μ.den) (D : Depth2AdCLO n k d μ) :
    n ^ w ≤ D.size * k ^ w := by
  have hcover : allKCliques n k ⊆ (Finset.univ : Finset (Fin D.terms.length)).biUnion (fun i =>
      (allKCliques n k).filter (fun S => (D.terms[i.val]'i.isLt).eval (cliqueAssign S) = true)) := fun S hS => by
    obtain ⟨i, hi⟩ := D.accepts_cliques S hS
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hS, hi⟩⟩
  have hterm_le : ∀ i ∈ (Finset.univ : Finset (Fin D.terms.length)),
      ((allKCliques n k).filter (fun S => (D.terms[i.val]'i.isLt).eval (cliqueAssign S) = true)).card ≤
      (n - w).choose (k - w) := by
    intro i _; let T := D.terms[i.val]'i.isLt
    by_cases hne : ((allKCliques n k).filter (fun S => T.eval (cliqueAssign S) = true)).Nonempty
    · obtain ⟨S₀, hS₀⟩ := hne; have hS₀_acc := (Finset.mem_filter.mp hS₀).2
      have hnoloop : ∀ e ∈ T.edges, e.1 ≠ e.2 := fun e he => ((T.eval_cliqueAssign_iff S₀).mp hS₀_acc e he).2.2
      have hw_le : w ≤ T.verts.card := by
        by_contra hlt
        have hrain_half := card_rainbow_ge_half (n := n) (c := k - 1) (ℓ := w) h2w T.verts (by omega)
        have hsub_col : (Finset.univ : Finset (Fin n → Fin (k - 1))).filter (fun col => isRainbow col T.verts) ⊆
            (Finset.univ : Finset (Fin n → Fin (k - 1))).filter (fun col => T.eval (coloringAssign col) = true) :=
          fun col hcol => Finset.mem_filter.mpr ⟨Finset.mem_univ col,
            T.eval_coloringAssign_of_rainbow hnoloop (Finset.mem_filter.mp hcol).2⟩
        have hbd := D.term_coloring_card_le i
        change ((Finset.univ : Finset (Fin n → Fin (k - 1))).filter
            (fun col => T.eval (coloringAssign col) = true)).card * μ.den ≤ d * μ.num * (k - 1) ^ n at hbd
        have hmul : (k - 1) ^ n * μ.den ≤ (2 * d * μ.num) * (k - 1) ^ n := by
          calc (k - 1) ^ n * μ.den ≤ 2 * (((Finset.univ : Finset (Fin n → Fin (k - 1))).filter
                  (fun col => isRainbow col T.verts)).card * μ.den) := by
                rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right μ.den hrain_half
            _ ≤ 2 * (((Finset.univ : Finset (Fin n → Fin (k - 1))).filter
                  (fun col => T.eval (coloringAssign col) = true)).card * μ.den) :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right μ.den (Finset.card_le_card hsub_col))
            _ ≤ 2 * (d * μ.num * (k - 1) ^ n) := Nat.mul_le_mul_left 2 hbd
            _ = (2 * d * μ.num) * (k - 1) ^ n := by ring
        have hlt2 := Nat.mul_lt_mul_of_pos_right hdμ (Nat.pow_pos (by omega : 0 < k - 1) (n := n))
        have hcomm : (k - 1) ^ n * μ.den = μ.den * (k - 1) ^ n := Nat.mul_comm _ _
        omega
      exact Nat.le_trans (Finset.card_le_card fun S hS => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hS).1, T.verts_subset_of_clique (Finset.mem_filter.mp hS).2⟩)
        (card_kCliques_containing_le hkn T.verts hw_le)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne, Finset.card_empty]; exact Nat.zero_le _
  have hchoose_le : n.choose k ≤ D.size * (n - w).choose (k - w) := by
    calc n.choose k = (allKCliques n k).card := (card_allKCliques n k).symm
      _ ≤ _ := Finset.card_le_card hcover
      _ ≤ (Finset.univ : Finset (Fin D.terms.length)).card * (n - w).choose (k - w) :=
          card_biUnion_le_mul _ _ _ hterm_le
      _ = D.size * (n - w).choose (k - w) := by simp [Depth2AdCLO.size]
  have hmul : n ^ w * n.choose k ≤ (D.size * k ^ w) * n.choose k := by
    calc n ^ w * n.choose k ≤ n ^ w * (D.size * (n - w).choose (k - w)) := Nat.mul_le_mul_left _ hchoose_le
      _ = D.size * (n ^ w * (n - w).choose (k - w)) := by ac_rfl
      _ ≤ D.size * (k ^ w * n.choose k) := Nat.mul_le_mul_left _ (pow_mul_choose_sub_le hwk hkn)
      _ = (D.size * k ^ w) * n.choose k := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hmul (Nat.choose_pos hkn)

/-! ### Approximate Alon–Boppana Master Bound & General Restricted-Local-Oracle Lower Bounds (`μ ≤ 1/50`) -/

private theorem evalMonoGates_approx_local {n k s ℓ p : Nat}
    (hp : 2 ≤ p) (hℓ : 2 ≤ ℓ) (hℓk : ℓ + 1 ≤ k) (hkn : k ≤ n) (h2l : 2 * ℓ.choose 2 ≤ s) :
    ∀ (gs : List (MonoGate (n * n))) (prev : List (Finset (Finset (Fin n))))
      (posErr : Finset (Finset (Fin n))) (negErr : Finset (Fin n → Fin s)),
      (∀ A ∈ prev, ValidApprox ℓ p A) →
      let m := sunflowerThreshold ℓ p
      ∃ (res : List (Finset (Finset (Fin n))))
        (posErr' : Finset (Finset (Fin n))) (negErr' : Finset (Fin n → Fin s)),
        res.length = prev.length + gs.length ∧ posErr ⊆ posErr' ∧ negErr ⊆ negErr' ∧
        (∀ A ∈ res, ValidApprox ℓ p A) ∧
        posErr'.card ≤ posErr.card + gs.length * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) ∧
        negErr'.card * 2 ^ p ≤ negErr.card * 2 ^ p + gs.length * m ^ 2 * s ^ n ∧
        (∀ S ∈ allKCliques n k, S ∉ posErr' → ∀ vals : List Bool, vals.length = prev.length →
          (∀ idx, idx < prev.length → vals.getD idx false = true →
            approxClique (prev.getD idx ∅) S = true) →
          ∀ idx, idx < res.length → (evalMonoGates (cliqueAssign S) gs vals).getD idx false = true →
            approxClique (res.getD idx ∅) S = true) ∧
        (∀ col : Fin n → Fin s, col ∉ negErr' → ∀ vals : List Bool, vals.length = prev.length →
          (∀ idx, idx < prev.length → approxColor (prev.getD idx ∅) col = true →
            vals.getD idx false = true) →
          ∀ idx, idx < res.length → approxColor (res.getD idx ∅) col = true →
            (evalMonoGates (coloringAssign col) gs vals).getD idx false = true) := by
  intro gs; induction gs with
  | nil =>
      intro prev posErr negErr hprev
      exact ⟨prev, posErr, negErr, by simp, Finset.Subset.refl _, Finset.Subset.refl _, hprev,
        by simp, by simp, fun _ _ _ _ _ h idx hi => h idx hi, fun _ _ _ _ h idx hi => h idx hi⟩
  | cons g gs ih =>
      intro prev posErr negErr hprev
      let m := sunflowerThreshold ℓ p
      let wL : MonoWire (n * n) := match g with | .and l _ => l | .or l _ => l
      let wR : MonoWire (n * n) := match g with | .and _ r => r | .or _ r => r
      let isOr : Bool := match g with | .and _ _ => false | .or _ _ => true
      obtain ⟨A', pe, ne, hA'val, hpeCard, hneCard, hpeSpec, hneSpec⟩ :=
        approx_gate_exists (c := s) hp hℓk hkn h2l
          (approxOfWire_valid hℓ hp prev hprev wL) (approxOfWire_valid hℓ hp prev hprev wR) isOr
      let prev1 := prev ++ [A']
      have hprev1_val : ∀ A ∈ prev1, ValidApprox ℓ p A := fun A hA =>
        (List.mem_append.mp hA).elim (hprev A) (fun h => List.mem_singleton.mp h ▸ hA'val)
      obtain ⟨res, posErr', negErr', hresLen, hposSub, hnegSub, hresVal,
        hposCard, hnegCard, hposInv, hnegInv⟩ := ih prev1 (posErr ∪ pe) (negErr ∪ ne) hprev1_val
      have hlen1 : prev1.length = prev.length + 1 := by simp [prev1]
      refine ⟨res, posErr', negErr', by rw [hresLen, hlen1, List.length_cons]; omega,
        Finset.Subset.trans Finset.subset_union_left hposSub,
        Finset.Subset.trans Finset.subset_union_left hnegSub, hresVal, ?_, ?_, ?_, ?_⟩
      · have hu := Finset.card_union_le posErr pe
        have hstep : (posErr ∪ pe).card ≤ posErr.card + m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) := by
          cases isOr <;> [exact Nat.le_trans hu (Nat.add_le_add_left hpeCard _);
            exact Nat.le_trans hu (Nat.add_le_add_left (by omega) _)]
        calc posErr'.card ≤ _ := hposCard
          _ ≤ posErr.card + (gs.length + 1) * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) := by
              dsimp only [m] at hstep ⊢; rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]; omega
      · have hu : (negErr ∪ ne).card * 2 ^ p ≤ negErr.card * 2 ^ p + ne.card * 2 ^ p := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (Finset.card_union_le negErr ne)
        calc negErr'.card * 2 ^ p ≤ _ := hnegCard
          _ ≤ negErr.card * 2 ^ p + (gs.length + 1) * m ^ 2 * s ^ n := by
              dsimp only [m] at hneCard ⊢; rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]; omega
      · intro S hSk hSnot vals hvalsLen hinv
        have hSnotPe : S ∉ pe := fun h => hSnot (hposSub (Finset.mem_union_right posErr h))
        have hinv' : ∀ idx, idx < vals.length → vals.getD idx false = true →
            approxClique (prev.getD idx ∅) S = true := fun idx hi => hinv idx (by omega)
        refine hposInv S hSk hSnot (vals ++ [g.eval (cliqueAssign S) vals])
          (by simp [prev1, hvalsLen]) fun idx hidx hval => ?_
        rw [hlen1] at hidx; by_cases hlt : idx < prev.length
        · rw [show (vals ++ [g.eval (cliqueAssign S) vals]).getD idx false = vals.getD idx false by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : idx < vals.length)]] at hval
          rw [show prev1.getD idx ∅ = prev.getD idx ∅ by
            simp [prev1, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]]
          exact hinv idx hlt hval
        · have heq : idx = prev.length := by omega
          subst heq
          rw [show (vals ++ [g.eval (cliqueAssign S) vals]).getD prev.length false =
            g.eval (cliqueAssign S) vals by rw [← hvalsLen]; simp [List.getD_eq_getElem?_getD]] at hval
          rw [show prev1.getD prev.length ∅ = A' by simp [prev1, List.getD_eq_getElem?_getD]]
          have hcomb : (if isOr then approxClique (approxOfWire prev wL) S || approxClique (approxOfWire prev wR) S
            else approxClique (approxOfWire prev wL) S && approxClique (approxOfWire prev wR) S) = true := by
            cases g with
            | and l r =>
                dsimp only [wL, wR, isOr]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
                have ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp hval
                exact ⟨approxOfWire_clique_exact prev vals S hvalsLen hinv' l hL,
                  approxOfWire_clique_exact prev vals S hvalsLen hinv' r hR⟩
            | or l r =>
                dsimp only [wL, wR, isOr]; simp only [↓reduceIte, Bool.or_eq_true]
                exact (Bool.or_eq_true_iff.mp hval).elim
                  (fun hL => Or.inl (approxOfWire_clique_exact prev vals S hvalsLen hinv' l hL))
                  (fun hR => Or.inr (approxOfWire_clique_exact prev vals S hvalsLen hinv' r hR))
          cases hA' : approxClique A' S with
          | true => rfl | false => exact False.elim (hSnotPe (hpeSpec S hSk hcomb hA'))
      · intro col hcolNot vals hvalsLen hinv
        have hcolNotNe : col ∉ ne := fun h => hcolNot (hnegSub (Finset.mem_union_right negErr h))
        have hinv' : ∀ idx, idx < vals.length → approxColor (prev.getD idx ∅) col = true →
            vals.getD idx false = true := fun idx hi => hinv idx (by omega)
        refine hnegInv col hcolNot (vals ++ [g.eval (coloringAssign col) vals])
          (by simp [prev1, hvalsLen]) fun idx hidx hcolT => ?_
        rw [hlen1] at hidx; by_cases hlt : idx < prev.length
        · rw [show prev1.getD idx ∅ = prev.getD idx ∅ by
            simp [prev1, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]] at hcolT
          rw [show (vals ++ [g.eval (coloringAssign col) vals]).getD idx false = vals.getD idx false by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : idx < vals.length)]]
          exact hinv idx hlt hcolT
        · have heq : idx = prev.length := by omega
          subst heq; rw [show prev1.getD prev.length ∅ = A' by simp [prev1, List.getD_eq_getElem?_getD]] at hcolT
          rw [show (vals ++ [g.eval (coloringAssign col) vals]).getD prev.length false =
            g.eval (coloringAssign col) vals by rw [← hvalsLen]; simp [List.getD_eq_getElem?_getD]]
          have hcomb : (if isOr then approxColor (approxOfWire prev wL) col || approxColor (approxOfWire prev wR) col
            else approxColor (approxOfWire prev wL) col && approxColor (approxOfWire prev wR) col) = true := by
            cases h : (if isOr then approxColor (approxOfWire prev wL) col || approxColor (approxOfWire prev wR) col
              else approxColor (approxOfWire prev wL) col && approxColor (approxOfWire prev wR) col) with
            | true => rfl | false => exact False.elim (hcolNotNe (hneSpec col hcolT h))
          cases g with
          | and l r =>
              dsimp only [wL, wR, isOr] at hcomb; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcomb
              simp [MonoGate.eval, approxOfWire_color_exact prev vals col hvalsLen hinv' l hcomb.1,
                approxOfWire_color_exact prev vals col hvalsLen hinv' r hcomb.2]
          | or l r =>
              dsimp only [wL, wR, isOr] at hcomb; simp only [↓reduceIte, Bool.or_eq_true] at hcomb
              rcases hcomb with hL' | hR'
              · simp [MonoGate.eval, approxOfWire_color_exact prev vals col hvalsLen hinv' l hL']
              · simp [MonoGate.eval, approxOfWire_color_exact prev vals col hvalsLen hinv' r hR']

/-- **Approximate Alon–Boppana Master Dichotomy (`approx_alon_boppana_master_bound`):**
Extends `alon_boppana_general_master_bound` to approximate monotone circuits erring on at most
`1/2` of `k`-cliques and at most `1/4` of `s`-colorings (in particular `≤ 1/50` on each). -/
theorem approx_alon_boppana_master_bound {n k s ℓ p : Nat}
    (hp : 2 ≤ p) (hℓ : 2 ≤ ℓ) (hℓk : ℓ + 1 ≤ k) (hkn : k ≤ n) (h2l : 2 * ℓ.choose 2 ≤ s)
    {C : MonotoneCircuit (n * n)}
    (hposErr : 2 * ((allKCliques n k).filter (fun S => C.eval (cliqueAssign S) = false)).card ≤
      n.choose k)
    (hnegErr : 4 * ((Finset.univ : Finset (Fin n → Fin s)).filter
      (fun col => C.eval (coloringAssign col) = true)).card ≤ s ^ n) :
    let m := sunflowerThreshold ℓ p
    n ^ (ℓ + 1) ≤ 2 * C.size * m ^ 2 * k ^ (ℓ + 1) ∨ 2 ^ (p - 2) ≤ C.size * m ^ 2 := by
  intro m
  obtain ⟨res, posErr, negErr, hresLen, _, _, hresVal, hposCard, hnegCard, hposInv, hnegInv⟩ :=
    evalMonoGates_approx_local (s := s) hp hℓ hℓk hkn h2l C.gates [] ∅ ∅ (fun _ h => by cases h)
  simp only [List.length_nil, Nat.zero_add, Finset.card_empty] at hresLen hposCard
  simp only [Nat.zero_add, Finset.card_empty, Nat.zero_mul] at hnegCard
  let Aout := approxOfWire res C.output
  have hAout_val : ValidApprox ℓ p Aout := approxOfWire_valid hℓ hp res hresVal C.output
  by_cases hAempty : Aout = ∅
  · left
    have hacc_sub : (allKCliques n k).filter (fun S => C.eval (cliqueAssign S) = true) ⊆ posErr := by
      intro S hS; have ⟨hSk, hCT⟩ := Finset.mem_filter.mp hS; by_contra hnot
      have hvals_len : (evalMonoGates (cliqueAssign S) C.gates []).length = res.length := by
        rw [evalMonoGates_length, List.length_nil, Nat.zero_add, hresLen]
      have hgate_ok := hposInv S hSk hnot [] rfl (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
      have hAoutT := approxOfWire_clique_exact res (evalMonoGates (cliqueAssign S) C.gates []) S
        hvals_len (fun idx hi => hgate_ok idx (by omega)) C.output hCT
      dsimp only [Aout] at hAempty; rw [hAempty] at hAoutT
      obtain ⟨X, hX, _⟩ := of_decide_eq_true hAoutT; exact Finset.notMem_empty X hX
    have hsplit := card_filter_add_not (allKCliques n k) (fun S => C.eval (cliqueAssign S) = true)
    have hneg_eq : (allKCliques n k).filter (fun S => ¬ C.eval (cliqueAssign S) = true) =
        (allKCliques n k).filter (fun S => C.eval (cliqueAssign S) = false) := by ext S; simp
    rw [hneg_eq, card_allKCliques] at hsplit
    have hchoose_le : n.choose k ≤ 2 * C.size * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) := by
      have hacc_le := Finset.card_le_card hacc_sub
      calc n.choose k ≤ 2 * posErr.card := by omega
        _ ≤ 2 * (C.size * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1))) := Nat.mul_le_mul_left 2 hposCard
        _ = 2 * C.size * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1)) := by ac_rfl
    have hmul : n ^ (ℓ + 1) * n.choose k ≤ (2 * C.size * m ^ 2 * k ^ (ℓ + 1)) * n.choose k := by
      calc n ^ (ℓ + 1) * n.choose k ≤ n ^ (ℓ + 1) * (2 * C.size * m ^ 2 * (n - (ℓ + 1)).choose (k - (ℓ + 1))) :=
            Nat.mul_le_mul_left _ hchoose_le
        _ = (2 * C.size * m ^ 2) * (n ^ (ℓ + 1) * (n - (ℓ + 1)).choose (k - (ℓ + 1))) := by ac_rfl
        _ ≤ (2 * C.size * m ^ 2) * (k ^ (ℓ + 1) * n.choose k) := Nat.mul_le_mul_left _ (pow_mul_choose_sub_le hℓk hkn)
        _ = (2 * C.size * m ^ 2 * k ^ (ℓ + 1)) * n.choose k := by ac_rfl
    exact Nat.le_of_mul_le_mul_right hmul (Nat.choose_pos hkn)
  · right
    obtain ⟨X, hXA⟩ := Finset.nonempty_iff_ne_empty.mpr hAempty
    let R := (Finset.univ : Finset (Fin n → Fin s)).filter (fun col => isRainbow col X)
    let E := (Finset.univ : Finset (Fin n → Fin s)).filter (fun col => C.eval (coloringAssign col) = true)
    have hsub : R \ E ⊆ negErr := fun col hcol => by
      have ⟨hcolR, hcolNotE⟩ := Finset.mem_sdiff.mp hcol
      have hCF : C.eval (coloringAssign col) = false := by
        cases h : C.eval (coloringAssign col) with
        | false => rfl | true => exact False.elim (hcolNotE (Finset.mem_filter.mpr ⟨Finset.mem_univ col, h⟩))
      by_contra hnot
      have hvals_len : (evalMonoGates (coloringAssign col) C.gates []).length = res.length := by
        rw [evalMonoGates_length, List.length_nil, Nat.zero_add, hresLen]
      have hgate_ok := hnegInv col hnot [] rfl (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
      have hCT : C.eval (coloringAssign col) = true := approxOfWire_color_exact res
        (evalMonoGates (coloringAssign col) C.gates []) col hvals_len (fun idx hi => hgate_ok idx (by omega))
        C.output (decide_eq_true ⟨X, hXA, (Finset.mem_filter.mp hcolR).2⟩)
      rw [hCF] at hCT; cases hCT
    have hR_le : R.card ≤ (R \ E).card + E.card := Nat.le_trans (Finset.card_le_card fun x hx => by
      by_cases hxE : x ∈ E <;> [exact Finset.mem_union_right _ hxE;
        exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxE⟩)]) (Finset.card_union_le _ _)
    have hhalf := card_rainbow_ge_half h2l X (hAout_val.2 X hXA)
    have hquarter : s ^ n ≤ 4 * negErr.card := by
      have h1 := Finset.card_le_card hsub; dsimp only [R, E] at hR_le h1; omega
    have hpow_split : 2 ^ p = 2 ^ (p - 2) * 4 := by
      have hp2 : p = (p - 2) + 2 := by omega
      conv_lhs => rw [hp2]
      rw [Nat.pow_add]
    have hs_pos : 0 < s := by
      have : 1 ≤ ℓ.choose 2 := by rw [Nat.choose_two_right]; have := Nat.mul_le_mul hℓ (by omega : 1 ≤ ℓ - 1); omega
      omega
    have hmul : 2 ^ (p - 2) * s ^ n ≤ (C.size * m ^ 2) * s ^ n := by
      calc 2 ^ (p - 2) * s ^ n ≤ 2 ^ (p - 2) * (4 * negErr.card) := Nat.mul_le_mul_left _ hquarter
        _ = negErr.card * 2 ^ p := by rw [hpow_split]; ac_rfl
        _ ≤ (C.size * m ^ 2) * s ^ n := hnegCard
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos hs_pos)

private theorem ko_factorial_le_pow (t : Nat) : t.factorial ≤ t ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Nat.factorial_succ, Nat.pow_succ']
      exact Nat.mul_le_mul_left (t + 1) (Nat.le_trans ih (Nat.pow_le_pow_left (Nat.le_succ t) t))

private theorem ko_le_two_pow_pred {r : Nat} (hr : 1 ≤ r) : r ≤ 2 ^ (r - 1) := by
  induction r with
  | zero => omega
  | succ r ih =>
      cases r with
      | zero => simp
      | succ r => have h := ih (by omega); simp only [Nat.add_sub_cancel] at h ⊢; rw [Nat.pow_succ']; omega

/-- **Exponential Approximate Alon–Boppana Lower Bound (`approx_alon_boppana_exp_lb`):**
For every `t ≥ 3`, `n ≥ abVertexThreshold t`, `k = t^2 + 1`, and `s ≥ t^2`, every monotone circuit
`C : MonotoneCircuit (n * n)` erring on at most `1/2` of `k`-cliques and at most `1/4` of
`s`-colorings has exponential size `2 ^ (t - 1) ≤ C.size`. -/
theorem approx_alon_boppana_exp_lb {t n s : Nat}
    (ht : 3 ≤ t) (hn : abVertexThreshold t ≤ n) (hs : t ^ 2 ≤ s)
    {C : MonotoneCircuit (n * n)}
    (hposErr : 2 * ((allKCliques n (t ^ 2 + 1)).filter
      (fun S => C.eval (cliqueAssign S) = false)).card ≤ n.choose (t ^ 2 + 1))
    (hnegErr : 4 * ((Finset.univ : Finset (Fin n → Fin s)).filter
      (fun col => C.eval (coloringAssign col) = true)).card ≤ s ^ n) :
    2 ^ (t - 1) ≤ C.size := by
  let k := t ^ 2 + 1; let ℓ := t; let r := Nat.log 2 t + 2; let p := 10 * t * r
  have hr_ge3 : 3 ≤ r := by have := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 1 ≤ t); omega
  have hp : 2 ≤ p := by have := Nat.mul_le_mul (by omega : 2 ≤ t) hr_ge3; dsimp only [p]; rw [Nat.mul_assoc]; omega
  have ht2 : 9 ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul ht ht
  have hℓk : ℓ + 1 ≤ k := by
    have : t ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right t (by omega)
    omega
  have hkt2 : k ≤ 2 * t ^ 2 := by omega
  have h2t2_le_thresh : 2 * t ^ 2 ≤ abVertexThreshold t := by
    dsimp only [abVertexThreshold]
    have ht_pow : t ^ 2 ≤ t ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.le_trans (by omega : 2 * t ^ 2 ≤ 512 * t ^ 6) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  have hkn : k ≤ n := Nat.le_trans hkt2 (Nat.le_trans h2t2_le_thresh hn)
  have h2l : 2 * ℓ.choose 2 ≤ s := by
    dsimp only [ℓ]; rw [Nat.choose_two_right]; have hdiv := Nat.mul_div_le (t * (t - 1)) 2
    have hmul : t * (t - 1) ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_left t (Nat.sub_le t 1)
    omega
  let m := sunflowerThreshold ℓ p; have hm_pos : 0 < m := Nat.mul_pos (Nat.factorial_pos ℓ) (Nat.pow_pos (by omega))
  have hm_le : m ≤ (10 * t ^ 2 * r) ^ t := by
    calc m = t.factorial * (p - 1) ^ t := rfl
      _ ≤ t ^ t * p ^ t := Nat.mul_le_mul (ko_factorial_le_pow t) (Nat.pow_le_pow_left (Nat.sub_le p 1) t)
      _ = (t * p) ^ t := (Nat.mul_pow t p t).symm
      _ = (10 * t ^ 2 * r) ^ t := by congr 1; dsimp only [p]; rw [Nat.pow_two]; ac_rfl
  have hm2_le : m ^ 2 ≤ (100 * t ^ 4 * r ^ 2) ^ t := by
    calc m ^ 2 ≤ ((10 * t ^ 2 * r) ^ t) ^ 2 := Nat.pow_le_pow_left hm_le 2
      _ = ((10 * t ^ 2 * r) ^ 2) ^ t := by rw [← Nat.pow_mul, Nat.mul_comm t 2, Nat.pow_mul]
      _ = (100 * t ^ 4 * r ^ 2) ^ t := by congr 1; rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul]
  rcases approx_alon_boppana_master_bound hp (by omega) hℓk hkn h2l hposErr hnegErr with hA | hB
  · have hbase : 2 * (100 * t ^ 4 * r ^ 2) * (2 * t ^ 2) ≤ abVertexThreshold t := by
      rw [show 2 * (100 * t ^ 4 * r ^ 2) * (2 * t ^ 2) = 400 * t ^ 6 * r ^ 2 by
        rw [show t ^ 6 = t ^ 4 * t ^ 2 from Nat.pow_add t 4 2]; ring]
      dsimp only [abVertexThreshold, r]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 400 ≤ 512))
    have hstep : 2 ^ t * (m ^ 2 * k ^ (t + 1)) ≤ n ^ (t + 1) := by
      calc 2 ^ t * (m ^ 2 * k ^ (t + 1)) ≤ 2 ^ t * ((100 * t ^ 4 * r ^ 2) ^ t * (2 * t ^ 2) ^ (t + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hm2_le (Nat.pow_le_pow_left hkt2 _))
        _ = (2 * t ^ 2) * (2 * (100 * t ^ 4 * r ^ 2) * (2 * t ^ 2)) ^ t := by
            rw [show (2 * t ^ 2) ^ (t + 1) = (2 * t ^ 2) * (2 * t ^ 2) ^ t from Nat.pow_succ']
            calc 2 ^ t * ((100 * t ^ 4 * r ^ 2) ^ t * ((2 * t ^ 2) * (2 * t ^ 2) ^ t))
                = (2 * t ^ 2) * (2 ^ t * (100 * t ^ 4 * r ^ 2) ^ t * (2 * t ^ 2) ^ t) := by ac_rfl
              _ = (2 * t ^ 2) * (2 * (100 * t ^ 4 * r ^ 2) * (2 * t ^ 2)) ^ t := by rw [← Nat.mul_pow, ← Nat.mul_pow]
        _ ≤ abVertexThreshold t * (abVertexThreshold t) ^ t :=
            Nat.mul_le_mul h2t2_le_thresh (Nat.pow_le_pow_left hbase t)
        _ = (abVertexThreshold t) ^ (t + 1) := Nat.pow_succ'.symm
        _ ≤ n ^ (t + 1) := Nat.pow_le_pow_left hn (t + 1)
    have h2split : 2 ^ t = 2 ^ (t - 1) * 2 := by
      have ht_eq : t = (t - 1) + 1 := by omega
      conv_lhs => rw [ht_eq]
      rw [Nat.pow_succ]
    have hA' : n ^ (t + 1) ≤ C.size * (2 * (m ^ 2 * k ^ (t + 1))) := by
      simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hA
    have hstep' : 2 ^ (t - 1) * (2 * (m ^ 2 * k ^ (t + 1))) ≤ n ^ (t + 1) := by
      rw [← Nat.mul_assoc, ← h2split]; exact hstep
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans hstep' hA')
      (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos hm_pos) (Nat.pow_pos (by omega))))
  · have ht_le : t ≤ 2 ^ (r - 1) := by
      rw [show r - 1 = Nat.log 2 t + 1 by dsimp only [r]; omega]
      exact Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) t)
    have hbase2 : 10 * t ^ 2 * r ≤ 2 ^ (4 * r) := by
      have ht2_le : t ^ 2 ≤ 2 ^ (2 * (r - 1)) :=
        (Nat.pow_le_pow_left ht_le 2).trans_eq (by rw [← Nat.pow_mul, Nat.mul_comm])
      calc 10 * t ^ 2 * r ≤ 2 ^ 4 * 2 ^ (2 * (r - 1)) * 2 ^ (r - 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by decide : 10 ≤ 2 ^ 4) ht2_le) (ko_le_two_pow_pred (by omega))
        _ = 2 ^ (4 + 2 * (r - 1) + (r - 1)) := by rw [← Nat.pow_add, ← Nat.pow_add]
        _ ≤ 2 ^ (4 * r) := Nat.pow_le_pow_right (by omega) (by omega)
    have hm2_pow2 : m ^ 2 ≤ 2 ^ (8 * r * t) := by
      have hm_pow2 : m ≤ 2 ^ (4 * r * t) :=
        hm_le.trans ((Nat.pow_le_pow_left hbase2 t).trans_eq (Nat.pow_mul 2 (4 * r) t).symm)
      exact (Nat.pow_le_pow_left hm_pow2 2).trans_eq (by rw [← Nat.pow_mul]; congr 1; ring)
    have hexp_le : (t - 1) + 8 * r * t ≤ p - 2 := by
      have hrt : 3 * t ≤ r * t := Nat.mul_le_mul_right t hr_ge3
      have h8 : 8 * r * t = 8 * (r * t) := by ring
      have hpr : p = 10 * (r * t) := by dsimp only [p]; ring
      omega
    have hmul : 2 ^ (t - 1) * m ^ 2 ≤ C.size * m ^ 2 := by
      calc 2 ^ (t - 1) * m ^ 2 ≤ 2 ^ ((t - 1) + 8 * r * t) := by rw [Nat.pow_add]; exact Nat.mul_le_mul_left _ hm2_pow2
        _ ≤ 2 ^ (p - 2) := Nat.pow_le_pow_right (by omega) hexp_le
        _ ≤ C.size * m ^ 2 := hB
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos hm_pos)

/-- Witness-domain global `μ`-locality on `(allKCliques n k, Fin n → Fin s)`. -/
def IsCliqueColoringLocalOracle (n k s q : Nat)
    (O : Assignment (n * n) → Fin q → Bool) (μ : UnitFrac) : Prop :=
  ∃ a₀ : Fin q → Bool,
    ((allKCliques n k).filter (fun S => O (cliqueAssign S) ≠ a₀)).card * μ.den ≤
      μ.num * n.choose k ∧
    ((Finset.univ : Finset (Fin n → Fin s)).filter
      (fun col => O (coloringAssign col) ≠ a₀)).card * μ.den ≤ μ.num * s ^ n

/-- **Krajíček–Oliveira (2018) Restricted-Local-Oracle Exponential `MonotoneCLO` Lower Bound at
`μ ≤ 1/50` (`krajicekOliveira_clo_mu_le_1_50_exp_lb`):**
For every `t ≥ 3`, `n ≥ abVertexThreshold t`, `k = t^2 + 1`, and any `μ ≤ 1 / 50`, every
`MonotoneCLO (n * n) q` separating `U_{n,k}` from `V_{n,k}` with a `μ`-local oracle has
exponential size `2 ^ (t - 1) ≤ M.size`. -/
theorem krajicekOliveira_clo_mu_le_1_50_exp_lb {t n q : Nat}
    (ht : 3 ≤ t) (hn : abVertexThreshold t ≤ n)
    {μ : UnitFrac} (hμ : μ.le UnitFrac.oneFiftieth)
    {M : MonotoneCLO (n * n) q} {O : Assignment (n * n) → Fin q → Bool}
    (hloc : IsCliqueColoringLocalOracle n (t ^ 2 + 1) (t ^ 2) q O μ)
    (hU : ∀ S ∈ allKCliques n (t ^ 2 + 1), M.eval O (cliqueAssign S) = true)
    (hV : ∀ col : Fin n → Fin (t ^ 2), M.eval O (coloringAssign col) = false) :
    2 ^ (t - 1) ≤ M.size := by
  obtain ⟨a₀, hUloc, hVloc⟩ := hloc; let C := M.specialize a₀
  have hU50 := UnitFrac.ratio_mono hμ hUloc; have hV50 := UnitFrac.ratio_mono hμ hVloc
  dsimp only [UnitFrac.oneFiftieth] at hU50 hV50
  have hposSub : (allKCliques n (t ^ 2 + 1)).filter (fun S => C.eval (cliqueAssign S) = false) ⊆
      (allKCliques n (t ^ 2 + 1)).filter (fun S => O (cliqueAssign S) ≠ a₀) := fun S hS => by
    have ⟨hSk, hCF⟩ := Finset.mem_filter.mp hS; refine Finset.mem_filter.mpr ⟨hSk, fun heq => ?_⟩
    dsimp only [C] at hCF; rw [M.specialize_eval, ← heq] at hCF
    have hT := hU S hSk; rw [MonotoneCLO.eval] at hT; rw [hT] at hCF; cases hCF
  have hnegSub : (Finset.univ : Finset (Fin n → Fin (t ^ 2))).filter (fun col => C.eval (coloringAssign col) = true) ⊆
      (Finset.univ : Finset (Fin n → Fin (t ^ 2))).filter (fun col => O (coloringAssign col) ≠ a₀) := fun col hcol => by
    have ⟨_, hCT⟩ := Finset.mem_filter.mp hcol; refine Finset.mem_filter.mpr ⟨Finset.mem_univ col, fun heq => ?_⟩
    dsimp only [C] at hCT; rw [M.specialize_eval, ← heq] at hCT
    have hF := hV col; rw [MonotoneCLO.eval] at hF; rw [hF] at hCT; cases hCT
  have hposErr : 2 * ((allKCliques n (t ^ 2 + 1)).filter (fun S => C.eval (cliqueAssign S) = false)).card ≤
      n.choose (t ^ 2 + 1) := by
    have := Nat.le_trans (Nat.mul_le_mul_right 50 (Finset.card_le_card hposSub)) hU50; omega
  have hnegErr : 4 * ((Finset.univ : Finset (Fin n → Fin (t ^ 2))).filter
      (fun col => C.eval (coloringAssign col) = true)).card ≤ (t ^ 2) ^ n := by
    have := Nat.le_trans (Nat.mul_le_mul_right 50 (Finset.card_le_card hnegSub)) hV50; omega
  have hlb := approx_alon_boppana_exp_lb ht hn (Nat.le_refl _) hposErr hnegErr
  rwa [M.specialize_size a₀] at hlb

private theorem ko_mul_pow_lt_two_pow_pred (e c : Nat) :
    ∃ T : Nat, ∀ t : Nat, T ≤ t → c * t ^ e < 2 ^ (t - 1) := by
  suffices ∀ (e' c' : Nat), ∃ T : Nat, ∀ u : Nat, T ≤ u → c' * (u + 1) ^ e' < 2 ^ u by
    obtain ⟨T, hT⟩ := this e c
    exact ⟨T + 1, fun t ht => by simpa [show t - 1 + 1 = t by omega] using hT (t - 1) (by omega)⟩
  intro e'; induction e' with
  | zero => intro c'; exact ⟨c' + 1, fun u hu => by
      simp only [Nat.pow_zero, Nat.mul_one]; exact Nat.lt_trans (by omega) Nat.lt_two_pow_self⟩
  | succ e' ih =>
      intro c'; obtain ⟨T₁, hT₁⟩ := ih (c' * 4 ^ (e' + 1))
      refine ⟨2 * max T₁ 1, fun u hu => ?_⟩; let v := u / 2
      have h1 : c' * (u + 1) ^ (e' + 1) ≤ (c' * 4 ^ (e' + 1)) * (v + 1) ^ (e' + 1) :=
        (Nat.mul_le_mul_left c' (Nat.pow_le_pow_left (by dsimp only [v]; omega : u + 1 ≤ 4 * (v + 1)) _)).trans_eq
          (by rw [Nat.mul_pow, Nat.mul_assoc])
      have h2 := hT₁ v (by dsimp only [v]; omega)
      have h3 : v + 1 ≤ 2 ^ v := by have := Nat.lt_two_pow_self (n := v); omega
      have h4 : (c' * 4 ^ (e' + 1)) * (v + 1) ^ (e' + 1) < 2 ^ v * 2 ^ v := by
        rw [Nat.pow_succ (v + 1) e', ← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_lt_of_le' h2 h3 (Nat.succ_pos v)
      have h5 : 2 ^ v * 2 ^ v ≤ 2 ^ u := by
        rw [← Nat.pow_add, show v + v = 2 * v by omega]
        exact Nat.pow_le_pow_right (by omega) (by dsimp only [v]; omega)
      exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h4 h5)

/-- **Superpolynomial Monotone `CLO` Lower Bound at `μ ≤ 1/50` (and Direct `μ = 0` Bridge to
`alon_boppana_superpoly_clique_coloring_lb`):**
For every polynomial `A * (n * n + 2) ^ d`, there exists `t ≥ 3` (`n = abVertexThreshold t`) such
that every `MonotoneCLO (n * n) q` separating `U_{n,k}` from `V_{n,k}` (`k = t^2 + 1`) with any
`μ ≤ 1 / 50` local oracle strictly exceeds `A * (n * n + 2) ^ d`; at `μ = 0` the bound reduces
directly to `alon_boppana_superpoly_clique_coloring_lb`. -/
theorem krajicekOliveira_clo_mu_le_1_50_superpoly_lb (A d : Nat) :
    (∃ t : Nat, 3 ≤ t ∧
      let n := abVertexThreshold t
      ∀ {q : Nat} (M : MonotoneCLO (n * n) q) (O : Assignment (n * n) → Fin q → Bool)
        (μ : UnitFrac), μ.le UnitFrac.oneFiftieth →
        IsCliqueColoringLocalOracle n (t ^ 2 + 1) (t ^ 2) q O μ →
        (∀ S ∈ allKCliques n (t ^ 2 + 1), M.eval O (cliqueAssign S) = true) →
        (∀ col : Fin n → Fin (t ^ 2), M.eval O (coloringAssign col) = false) →
        A * (n * n + 2) ^ d < M.size) ∧
    (∃ t : Nat, 2 ≤ t ∧
      let n := abVertexThreshold t
      ∀ {q : Nat} (M : MonotoneCLO (n * n) q) (O : Assignment (n * n) → Fin q → Bool),
        M.WellFormed →
        IsPerQueryLocalOracle (U_nk n (t ^ 2 + 1)) (V_nk n (t ^ 2 + 1)) O UnitFrac.zero →
        (∀ u ∈ U_nk n (t ^ 2 + 1), M.eval O u = true) →
        (∀ v ∈ V_nk n (t ^ 2 + 1), M.eval O v = false) →
        A * (n * n + 2) ^ d < M.size) := by
  constructor
  · obtain ⟨T, hT⟩ := ko_mul_pow_lt_two_pow_pred (16 * d) (A * 4096 ^ (2 * d))
    let t := max T 3; have ht3 : 3 ≤ t := le_max_right T 3
    refine ⟨t, ht3, fun M O μ hμ hloc hU hV => ?_⟩
    have hlb := krajicekOliveira_clo_mu_le_1_50_exp_lb ht3 (Nat.le_refl _) hμ hloc hU hV
    have hlog_le : Nat.log 2 t + 2 ≤ 2 * t := by have := Nat.log_lt_self 2 (by omega : t ≠ 0); omega
    have hn_le : abVertexThreshold t ≤ 2048 * t ^ 8 := by
      dsimp only [abVertexThreshold]
      have hsq : (Nat.log 2 t + 2) ^ 2 ≤ 4 * t ^ 2 := (Nat.pow_le_pow_left hlog_le 2).trans_eq (by rw [Nat.mul_pow])
      calc 512 * t ^ 6 * (Nat.log 2 t + 2) ^ 2 ≤ 512 * t ^ 6 * (4 * t ^ 2) := Nat.mul_le_mul_left _ hsq
        _ = 2048 * t ^ 8 := by rw [show t ^ 8 = t ^ 6 * t ^ 2 from Nat.pow_add t 6 2]; ring
    have hn2_le : abVertexThreshold t * abVertexThreshold t + 2 ≤ 4096 ^ 2 * t ^ 16 := by
      have hprod := Nat.mul_le_mul hn_le hn_le
      have hsq1 : (2048 * t ^ 8) * (2048 * t ^ 8) = 2048 ^ 2 * t ^ 16 := by
        rw [← Nat.pow_two, Nat.mul_pow, ← Nat.pow_mul]
      have ht16 : 1 ≤ t ^ 16 := Nat.pow_pos (by omega)
      rw [hsq1] at hprod; omega
    have hpoly : A * (abVertexThreshold t * abVertexThreshold t + 2) ^ d ≤ (A * 4096 ^ (2 * d)) * t ^ (16 * d) :=
      (Nat.mul_le_mul_left A (Nat.pow_le_pow_left hn2_le d)).trans_eq
        (by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_assoc])
    exact Nat.lt_of_le_of_lt hpoly (Nat.lt_of_lt_of_le (hT t (le_max_left T 3)) hlb)
  · obtain ⟨t, ht, hAB⟩ := alon_boppana_superpoly_clique_coloring_lb A d
    refine ⟨t, ht, fun M O hwf hloc hU hV => ?_⟩
    obtain ⟨C, _, hsz, hCU, hCV⟩ := monotoneCLO_zero_locality_to_monotoneCircuit hwf hloc hU hV
    rw [← hsz]; exact hAB C ⟨fun S hS => hCU _ (Finset.mem_image.mpr
        ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩, rfl⟩),
      fun col => hCV _ (Finset.mem_image.mpr ⟨col, Finset.mem_univ _, by simp⟩)⟩

private theorem scale_ratio_le {a b c e m : Nat} (hm : 0 < m)
    (h1 : a * m ≤ e * b) (h2 : c * e ≤ m) : c * a ≤ b :=
  Nat.le_of_mul_le_mul_right (calc (c * a) * m = c * (a * m) := Nat.mul_assoc _ _ _
    _ ≤ c * (e * b) := Nat.mul_le_mul_left c h1
    _ = (c * e) * b := (Nat.mul_assoc _ _ _).symm
    _ ≤ m * b := Nat.mul_le_mul_right b h2
    _ = b * m := Nat.mul_comm _ _) hm

/-- **End-to-End Randomized FI Lower Bound on Clique–Coloring (`krajicek18_rand_fi_clique_coloring_lb`):**
Any randomized `S`-line semantic refutation (`RR`, randomized `R(CP)`, randomized `c`-bit semantic
proofs) of Clique–Coloring at `k = t^2 + 1`, `n ≥ abVertexThreshold t`, `t ≥ 3`, with error
`50 * (eU + eV) ≤ m` satisfies `2 ^ (t - 1) ≤ (S * 2 ^ c + 1) * 2 ^ (max (2 * c) c_ax)`. -/
theorem krajicek18_rand_fi_clique_coloring_lb {t n m S c c_ax eU eV : Nat} {α β : Type}
    (ht : 3 ≤ t) (hn : abVertexThreshold t ≤ n) (hm : 0 < m) (he50 : 50 * (eU + eV) ≤ m)
    (pred : Fin m → SplitPred (n * n) α β) (proof : (r : Fin m) → SemanticProof (pred r))
    (hsz : ∀ r, (proof r).size ≤ S)
    (hcomm : ∀ (r : Fin m) (k : Nat) (hk : k < (proof r).lines.length), HasCommCost ((proof r).lines[k]'hk) c)
    (hax : ∀ (r : Fin m) (k : Nat) (hk : k < (proof r).lines.length),
      ((proof r).steps[k]'((proof r).len_eq.symm ▸ hk)) = .axA →
      HasMonoKWLeafResolver (pred r) ((proof r).lines[k]'hk) c_ax)
    (herrU : ∀ S ∈ allKCliques n (t ^ 2 + 1), countFin (fun r : Fin m => ¬ (pred r).U (cliqueAssign S)) ≤ eU)
    (herrV : ∀ col : Fin n → Fin (t ^ 2), countFin (fun r : Fin m => ¬ (pred r).V (coloringAssign col)) ≤ eV) :
    2 ^ (t - 1) ≤ (S * 2 ^ c + 1) * 2 ^ (max (2 * c) c_ax) := by
  let k := t ^ 2 + 1
  have hkn : k ≤ n := by
    have ht2 : 9 ≤ t ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul ht ht
    have h3 : 2 * t ^ 2 ≤ abVertexThreshold t := by
      dsimp only [abVertexThreshold]
      have ht_pow : t ^ 2 ≤ t ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.le_trans (by omega : 2 * t ^ 2 ≤ 512 * t ^ 6) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
    dsimp only [k]; omega
  have hslice : ∀ r : Fin m, ∃ I : MonotoneCircuit (n * n),
      I.size ≤ (S * 2 ^ c + 1) * 2 ^ (max (2 * c) c_ax) ∧
      (∀ p, (pred r).U p → I.eval p = true) ∧ (∀ p, (pred r).V p → I.eval p = false) := fun r => by
    obtain ⟨_, _, _, _, I, _, hszI, hU, hV⟩ :=
      krajicek_general_dag_semantic_to_monotoneCircuit (proof r) c c_ax (hcomm r) (hax r)
    exact ⟨I, Nat.le_trans hszI (Nat.mul_le_mul_right _
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hsz r)) 1)), hU, hV⟩
  let C : Fin m → MonotoneCircuit (n * n) := fun r => Classical.choose (hslice r)
  have hCspec := fun r => Classical.choose_spec (hslice r)
  have hU_ne : (allKCliques n k).Nonempty := Finset.card_pos.mp (by rw [card_allKCliques]; exact Nat.choose_pos hkn)
  have hV_ne : (Finset.univ : Finset (Fin n → Fin (t ^ 2))).Nonempty :=
    ⟨fun _ => ⟨0, Nat.pow_pos (by omega)⟩, Finset.mem_univ _⟩
  obtain ⟨r₀, hfU, hfV⟩ := rand_monotone_witness_averaging (allKCliques n k)
    (Finset.univ : Finset (Fin n → Fin (t ^ 2))) cliqueAssign coloringAssign hm hU_ne hV_ne C
    (fun S hS => Nat.le_trans (countFin_mono fun r hF hUu => by rw [(hCspec r).2.1 _ hUu] at hF; cases hF) (herrU S hS))
    (fun col _ => Nat.le_trans (countFin_mono fun r hT hVv => by rw [(hCspec r).2.2 _ hVv] at hT; cases hT) (herrV col))
  rw [card_allKCliques] at hfU; rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hfV
  exact Nat.le_trans (approx_alon_boppana_exp_lb ht hn (Nat.le_refl _)
    (scale_ratio_le hm hfU (by omega)) (scale_ratio_le hm hfV (by omega))) (hCspec r₀).1

/-! ## Section 3: Explicit Tseitin Collapse Scoping on `R(LIN/𝔽₂)` & `AC⁰[2]`-Frege -/

/-- **Polynomial `R(LIN/𝔽₂)` (`DAG-Res(⊕)`) Refutation of Inconsistent `𝔽₂` Linear Systems
(`f2LinearSystem_dagResXor_poly_refutation`):**
Composing `f2LinearSystem_resXor_refutation` with `parityExtended_to_dagResXor` gives an explicit
polynomial-size `DAGResXorProof` (sound via `dagResXor_sound`) for every dual-certified
unsatisfiable `𝔽₂` linear system `M · x = b`. -/
theorem f2LinearSystem_dagResXor_poly_refutation {m n : Nat}
    (M : PNP.ExtendedFregeTFNPWitnessing.F2Matrix m n) (b : Fin m → Bool) (u : Fin m → Bool)
    (hker : ∀ j : Fin n, PNP.ExtendedFregeTFNPWitnessing.f2Dot u (fun i => M i j) = false)
    (hrhs : PNP.ExtendedFregeTFNPWitnessing.f2Dot u b = true) :
    ∃ δ : DAGResXorProof (f2LinearSystemCNF M b),
      δ.size ≤ (10 * PNP.BussFregePHP.cnfSize (f2LinearSystemCNF M b) + 4) * (2 * m + 1) + 1 ∧
      (f2LinearSystemCNF M b).Unsatisfiable := by
  obtain ⟨π, hπ⟩ := f2LinearSystem_resXor_refutation M b u hker hrhs
  obtain ⟨δ, hδ⟩ := parityExtended_to_dagResXor π
  exact ⟨δ, Nat.le_trans hδ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hπ) 1), dagResXor_sound δ⟩

/-- **Polynomial `R(LIN/𝔽₂)` (`DAG-Res(⊕)`) Collapse of `gridTseitinCNF`
(`gridTseitin_dagResXor_poly_refutation`):**
For every `m ≥ 2`, `gridTseitinCNF m hm` admits an explicit polynomial-size `DAGResXorProof`
(`Res(⊕)` / `R(LIN/𝔽₂)` refutation) of size
`≤ (10 * cnfSize (gridTseitinCNF m hm) + 4) * (2 * m ^ 4 + 1) + 1`. -/
theorem gridTseitin_dagResXor_poly_refutation (m : Nat) (hm : 2 ≤ m) :
    ∃ δ : DAGResXorProof (gridTseitinCNF m hm),
      δ.size ≤ (10 * PNP.BussFregePHP.cnfSize (gridTseitinCNF m hm) + 4) * (2 * m ^ 4 + 1) + 1 ∧
      (gridTseitinCNF m hm).Unsatisfiable := by
  obtain ⟨π, hπ⟩ := gridTseitin_parity_refutation_linear m hm
  obtain ⟨δ, hδ⟩ := parityExtended_to_dagResXor π
  exact ⟨δ, Nat.le_trans hδ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hπ) 1), dagResXor_sound δ⟩

/-- **Master Sharpness & Scoping Theorem: Tseitin Collapse in `R(LIN/𝔽₂)` / `AC⁰[2]`-Frege vs.
Monotone `CLO` Lower Bounds on Clique–Coloring (`tseitin_collapse_vs_clique_coloring_clo_scoping`):**
Explicitly scopes Randomized FI and monotone `CLO` lower bounds away from Tseitin on `R(LIN/𝔽₂)`:
1. Every dual-certified inconsistent `𝔽₂` linear system (and bounded-width instance) collapses to
   polynomial-size `DAGResXorProof` (`R(LIN/𝔽₂)`) and depth-`6` `AC⁰[2]`-Frege refutations.
2. Every `gridTseitinCNF m hm` (`m ≥ 2`) collapses simultaneously in `DAGResXorProof` (`R(LIN/𝔽₂)`)
   and depth-`6` `AC⁰[2]`-Frege, even while remaining `2 ^ (m^2 / 4096)`-hard for `DAGResProof`.
3. In contrast, Clique–Coloring (`U_{n,k}` vs. `V_{n,k}`) exhibits superpolynomial and `2^(t-1)`
   monotone `CLO` lower bounds at `μ ≤ 1/50` (and `μ = 0` via Alon–Boppana / Krajíček '97),
   confirming Clique–Coloring as the genuine target of Randomized FI / monotone `CLO` lower bounds. -/
theorem tseitin_collapse_vs_clique_coloring_clo_scoping :
    (∀ {m n w : Nat} (M : PNP.ExtendedFregeTFNPWitnessing.F2Matrix m n) (b u : Fin m → Bool),
      (∀ j : Fin n, PNP.ExtendedFregeTFNPWitnessing.f2Dot u (fun i => M i j) = false) →
      PNP.ExtendedFregeTFNPWitnessing.f2Dot u b = true →
      (∀ i : Fin m, ((List.finRange n).filter fun j => M i j).length ≤ w) →
      (∃ δ : DAGResXorProof (f2LinearSystemCNF M b),
        δ.size ≤ (10 * PNP.BussFregePHP.cnfSize (f2LinearSystemCNF M b) + 4) * (2 * m + 1) + 1) ∧
      (∃ π : AC02BoundedProof (f2LinearSystemCNF M b) 6,
        let W := max w (2 * n)
        π.proof.stepCount ≤
          (2 * m + 1) * (2 ^ w * (8 * w ^ 2 + 46 * w + 20) + 20 * n + w + 8) + 6 ∧
        π.proof.symbolSize ≤
          ((2 * m + 1) * (2 ^ w * (8 * w ^ 2 + 46 * w + 20) + 20 * n + w + 8) + 6) *
            (32 * W + 280) + 1)) ∧
    ((∀ (m : Nat) (hm : 2 ≤ m),
      ∃ δ : DAGResXorProof (gridTseitinCNF m hm),
        δ.size ≤ (10 * PNP.BussFregePHP.cnfSize (gridTseitinCNF m hm) + 4) * (2 * m ^ 4 + 1) + 1) ∧
     (∀ (m : Nat) (hm : 2 ≤ m),
      ∃ π : AC02BoundedProof (gridTseitinCNF m hm) 6,
        π.proof.stepCount ≤ 500000 * m ^ 8 ∧
        π.proof.symbolSize ≤ 130000000000 * m ^ 12) ∧
     (∀ (m : Nat) (hm : 2 ≤ m) (π : DAGResProof (gridTseitinCNF m hm)),
      2 ^ (m ^ 2 / 4096) ≤ π.size)) ∧
    (∀ A d : Nat, ∃ t : Nat, 3 ≤ t ∧
      let n := abVertexThreshold t
      ∀ {q : Nat} (M : MonotoneCLO (n * n) q) (O : Assignment (n * n) → Fin q → Bool)
        (μ : UnitFrac), μ.le UnitFrac.oneFiftieth →
        IsCliqueColoringLocalOracle n (t ^ 2 + 1) (t ^ 2) q O μ →
        (∀ S ∈ allKCliques n (t ^ 2 + 1), M.eval O (cliqueAssign S) = true) →
        (∀ col : Fin n → Fin (t ^ 2), M.eval O (coloringAssign col) = false) →
        A * (n * n + 2) ^ d < M.size) := by
  refine ⟨?_, ?_, fun A d => (krajicekOliveira_clo_mu_le_1_50_superpoly_lb A d).1⟩
  · intro m n w M b u hker hrhs hw
    obtain ⟨δ, hδ, _⟩ := f2LinearSystem_dagResXor_poly_refutation M b u hker hrhs
    exact ⟨⟨δ, hδ⟩, f2LinearSystem_ac02_poly_refutation M b u hker hrhs hw⟩
  · refine ⟨fun m hm => ?_, gridTseitin_ac02_vs_dagRes_separation.1,
      gridTseitin_ac02_vs_dagRes_separation.2.1⟩
    obtain ⟨δ, hδ, _⟩ := gridTseitin_dagResXor_poly_refutation m hm
    exact ⟨δ, hδ⟩

end PNP.KrajicekOliveiraRandFIAndCLOCore
