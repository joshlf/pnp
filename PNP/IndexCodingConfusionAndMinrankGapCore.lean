/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.AlonUnionSuperadditivityCore
import PNP.ShannonZeroErrorFeedbackCore
import PNP.KornerHypergraphEntropyCore

/-!
# Index Coding Confusion Graphs, Minrank, Nonlinear Block Gaps, and Modulo-2 Sum Compression

Formalizes the confusion-graph chromatic characterization of zero-error index coding, algebraic
`minRk` over arbitrary fields, explicit nonlinear/block-vs-scalar-linear separations on `C_5`,
random-graph minrank counting lower bounds, and structured linear compression of modulo-2 sums:

1. **Confusion-graph index coding (`ALSW '08`):** Following Alon, Lubetzky, Stav, Weinstein, and
   Hassidim (*FOCS 2008*, `doi:10.1109/FOCS.2008.41`), defines side-information digraphs
   `SideInfoDigraph n`, `t`-block binary index codes `BlockIndexCode D t L`, and the `t`-block
   confusion graph `Γ_t(D)` (`confusionGraph D t`), proving the exact equivalence
   `Nonempty (BlockIndexCode D t L) ↔ Nonempty (ProperColoring (confusionGraph D t) (2 ^ L))` and
   exact optimal broadcast length `β_t(D) = ⌈log₂ χ(Γ_t(D))⌉` (`alsw08_beta_eq_clog_chromaticNum`),
   together with the independent-set lower bound `t * α(G) ≤ β_t(G)`.
2. **Scalar linear index coding and `minRk_𝔽(D)` (`BBJK '11`):** Following Bar-Yossef, Birk,
   Jayram, and Kol (*IEEE Trans. Inf. Theory* 57(3), 2011, `doi:10.1109/TIT.2010.2103753`),
   proves the exact rank characterization `Nonempty (LinearIndexCode D 𝔽 r) ↔ ∃ A, FitsDigraph D 𝔽 A
   ∧ A.rank ≤ r`, defines `minRank D 𝔽`, and proves `β_t(D) ≤ t * minRank D (ZMod 2)`.
3. **Block/nonlinear advantage over scalar linear codes on `C_5` (`Lubetzky–Stav '09`):** Following
   Lubetzky and Stav (*IEEE Trans. Inf. Theory* 55(8), 2009, `doi:10.1109/TIT.2009.2023702`), proves
   `minRank c5Digraph 𝔽 = 3` simultaneously over EVERY field `𝔽` (instantiated to `ZMod 2` and
   `ZMod 3`), constructs an explicit `2`-block `5`-bit XOR index code on `C_5` proving
   `β_2(C_5) ≤ 5 < 6 = 2 * minRank c5Digraph (ZMod 2) = 2 * minRank c5Digraph (ZMod 3)`, and
   pairs it with the `4`-bit lower bound `4 ≤ β_2(C_5)`.
4. **Random-graph linear minrank lower bound (`Haviv–Langberg '12`):** Following Haviv and Langberg
   (*IEEE ISIT 2012*, `doi:10.1109/ISIT.2012.6283850`), proves Turán's quadratic edge bound
   `n² ≤ r (n + 2 |E(H)|)` for `α(H) ≤ r`, counts matrices of rank `≤ r` over any finite field `𝔽_q`
   and the graphs they fit, and proves the exponential tail bound
   `#{G : minRk_{𝔽_q}(G) ≤ r} * 2^{⌊n(n-r)/(2r)⌋} ≤ q^{2nr} * 2^{C(n,2)}`, yielding unconditional
   existence of high-minrank graphs whenever `q^{2nr} < 2^{⌊n(n-r)/(2r)⌋}`.
5. **Distributed modulo-2 sum compression (`Körner–Marton '79`):** Following Körner and Marton
   (*IEEE Trans. Inf. Theory* 25(2), 1979, `doi:10.1109/TIT.1979.1056022`), formalizes the doubly
   symmetric binary source `DSBS(p)` on top of `PNP.HypergraphEntropy.{FinDist, shannonEntropy,
   binaryEntropy}`, proves `H(X) = H(Y) = 1`, `H(X ⊕ Y) = h₂(p)`, `H(X, Y) = 1 + h₂(p)`, finite-block
   linear syndrome recovery `(H x, H y) ↦ H (x + y)` over `ZMod 2`, strict advantage
   `2 h₂(p) < 1 + h₂(p)` for all `p ∈ (0, 1/2)`, and the explicit rational gap at `p = 1/8`:
   `2 h₂(1/8) < 11/10 < 3/2 < 1 + h₂(1/8)`.

## Attribution and Distinction from Prior External Formalizations

This module acknowledges and builds cleanly beyond prior public Lean 4 formalizations without
duplicating their definitions:
- `https://github.com/0thernes/zero-error-torus-frontier` (`HaemersParadox.lean`,
  `WorldRecords.lean`, `SeparationCalculus.lean`),
- `https://github.com/0thernes/coded-pir-mlwe-complexity-lab` (`ShannonCapacity.lean`),
- `https://github.com/google-deepmind/formal-papers` (`ShannonPower.lean`,
  `IndexCoding/{Basic,Generalized,MinRank,MAIS}.lean`,
  `Entropy/GraphEntropy/{Korner,AlonOrlitsky}.lean`,
  `Entropy/PolymatroidCone/AhlswedeKorner.lean`, `NetworkInformation/SlepianWolfMac.lean`),
- `https://github.com/facebookresearch/atlas-lean` (`CycleShannonBounds.lean`,
  `ShannonCapacityPentagon.lean`, `SlepianWolf.lean`),
- `https://github.com/cslib-community/cslib-frontier` (`LovaszTheta.lean`,
  `ShannonCapacity.lean`).
-/

namespace PNP.IndexCodingConfusionAndMinrankGapCore

open scoped BigOperators Matrix
open PNP.AlonUnionSuperadditivityCore
open PNP.ShannonZeroErrorFeedbackCore
open PNP.HypergraphEntropy

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-! ## Section 1: Side-Information Digraphs, Block Index Codes, and Confusion Graphs (`ALSW '08`) -/

section ConfusionGraphIndexCoding

/-- A loopless directed side-information graph on `n` receivers: `adj i j = true` means receiver `i`
knows the message of receiver `j` as side information. -/
structure SideInfoDigraph (n : ℕ) where
  -- Directed Boolean side-information predicate: `adj i j = true` means receiver `i` observes `x_j`.
  adj : Fin n → Fin n → Bool
  -- No receiver observes its own message as side information.
  loopless : ∀ i, adj i i = false

/-- Every undirected finite graph on `Fin n` induces a symmetric side-information digraph. -/
def SideInfoDigraph.ofFinGraph {n : ℕ} (G : FinGraph (Fin n)) : SideInfoDigraph n where
  adj := G.adj
  loopless := G.loopless

/-- The undirected `5`-cycle `C_5` as a symmetric side-information digraph. -/
def c5Digraph : SideInfoDigraph 5 :=
  SideInfoDigraph.ofFinGraph pentagonGraph

/-- A `t`-bit block message vector assigning a `t`-bit word to each of `n` receivers. -/
abbrev BlockMsg (n t : ℕ) := Fin n → Fin t → Bool

/-- Two block messages `x, y` agree on all side-information coordinates visible to receiver `i`. -/
def SideInfoAgree {n t : ℕ} (D : SideInfoDigraph n) (x y : BlockMsg n t) (i : Fin n) : Prop :=
  ∀ j, D.adj i j = true → x j = y j

/-- Two `t`-block messages `x, y` are confusable under side-information digraph `D` when some
receiver `i` wants distinct words (`x i ≠ y i`) while observing identical side information
(`SideInfoAgree D x y i`). -/
def IsConfusable {n t : ℕ} (D : SideInfoDigraph n) (x y : BlockMsg n t) : Prop :=
  ∃ i : Fin n, x i ≠ y i ∧ SideInfoAgree D x y i

/-- Decidability of `SideInfoAgree`. -/
instance instDecidableSideInfoAgree {n t : ℕ} (D : SideInfoDigraph n) (x y : BlockMsg n t)
    (i : Fin n) : Decidable (SideInfoAgree D x y i) := by
  unfold SideInfoAgree
  infer_instance

/-- Decidability of `IsConfusable`. -/
instance instDecidableIsConfusable {n t : ℕ} (D : SideInfoDigraph n) (x y : BlockMsg n t) :
    Decidable (IsConfusable D x y) := by
  unfold IsConfusable
  infer_instance

/-- Confusability is irreflexive. -/
theorem isConfusable_irrefl {n t : ℕ} (D : SideInfoDigraph n) (x : BlockMsg n t) :
    ¬ IsConfusable D x x := by
  rintro ⟨i, hne, _⟩
  exact hne rfl

/-- Confusability is symmetric. -/
theorem isConfusable_symm {n t : ℕ} (D : SideInfoDigraph n) {x y : BlockMsg n t}
    (h : IsConfusable D x y) : IsConfusable D y x := by
  rcases h with ⟨i, hne, hagree⟩
  exact ⟨i, hne.symm, fun j hij => (hagree j hij).symm⟩

/-- The `t`-block confusion graph `Γ_t(D)` on `BlockMsg n t` (`ALSW '08`). -/
def confusionGraph {n : ℕ} (D : SideInfoDigraph n) (t : ℕ) : FinGraph (BlockMsg n t) where
  adj x y := decide (IsConfusable D x y)
  symm x y := by
    by_cases h : IsConfusable D x y
    · simp [h, isConfusable_symm D h]
    · have h' : ¬ IsConfusable D y x := fun hyx => h (isConfusable_symm D hyx)
      simp [h, h']
  loopless x := by simp [isConfusable_irrefl D x]

/-- A proper `k`-coloring of a finite graph `G`. -/
structure ProperColoring {V : Type*} (G : FinGraph V) (k : ℕ) where
  -- Color assignment into `Fin k`.
  color : V → Fin k
  -- Adjacent vertices receive distinct colors.
  proper : ∀ u v, G.adj u v = true → color u ≠ color v

/-- Any finite graph on `V` admits a trivial `|V|`-coloring. -/
theorem exists_properColoring_card {V : Type*} [Fintype V] (G : FinGraph V) :
    Nonempty (ProperColoring G (Fintype.card V)) := by
  let e := Fintype.equivFin V
  refine ⟨⟨fun v => e v, fun u v huv heq => ?_⟩⟩
  have hEq : u = v := e.injective heq
  subst hEq
  rw [G.loopless u] at huv
  exact Bool.false_ne_true huv

/-- Proper colorings are monotone in the number of available colors. -/
def ProperColoring.mono {V : Type*} {G : FinGraph V} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (C : ProperColoring G k₁) : ProperColoring G k₂ where
  color v := Fin.castLE hle (C.color v)
  proper u v huv heq := C.proper u v huv (Fin.castLE_injective hle heq)

/-- The chromatic number `χ(G)` of a finite graph `G`. -/
noncomputable def chromaticNum {V : Type*} [Fintype V] (G : FinGraph V) : ℕ :=
  sInf {k : ℕ | Nonempty (ProperColoring G k)}

/-- Every proper `k`-coloring certifies `χ(G) ≤ k`. -/
theorem chromaticNum_le {V : Type*} [Fintype V] {G : FinGraph V} {k : ℕ}
    (h : Nonempty (ProperColoring G k)) : chromaticNum G ≤ k :=
  Nat.sInf_le h

/-- `G` admits a proper coloring with exactly `χ(G)` colors. -/
theorem exists_properColoring_chromaticNum {V : Type*} [Fintype V] (G : FinGraph V) :
    Nonempty (ProperColoring G (chromaticNum G)) := by
  unfold chromaticNum
  exact Nat.sInf_mem (s := {k : ℕ | Nonempty (ProperColoring G k)})
    ⟨Fintype.card V, exists_properColoring_card G⟩

/-- Characterization of proper `k`-colorability by `χ(G) ≤ k`. -/
theorem nonempty_properColoring_iff {V : Type*} [Fintype V] (G : FinGraph V) (k : ℕ) :
    Nonempty (ProperColoring G k) ↔ chromaticNum G ≤ k := by
  constructor
  · exact chromaticNum_le
  · intro hle
    rcases exists_properColoring_chromaticNum G with ⟨C⟩
    exact ⟨C.mono hle⟩

/-- Every nonempty finite graph has chromatic number at least `1`. -/
theorem one_le_chromaticNum {V : Type*} [Fintype V] [Nonempty V] (G : FinGraph V) :
    1 ≤ chromaticNum G := by
  rcases exists_properColoring_chromaticNum G with ⟨C⟩
  by_contra hlt
  have hz : chromaticNum G = 0 := by omega
  rcases ‹Nonempty V› with ⟨v⟩
  exact Fin.elim0 (hz ▸ C.color v)

/-- A `t`-block binary index code of broadcast length `L` bits for side-information digraph `D`. -/
structure BlockIndexCode {n : ℕ} (D : SideInfoDigraph n) (t L : ℕ) where
  -- Broadcast encoder mapping the full message vector to an `L`-bit codeword in `Fin (2 ^ L)`.
  enc : BlockMsg n t → Fin (2 ^ L)
  -- Receiver `i`'s decoder given the `L`-bit broadcast and the side-information restriction.
  dec : (i : Fin n) → Fin (2 ^ L) → ({j : Fin n // D.adj i j = true} → Fin t → Bool) →
    (Fin t → Bool)
  -- Zero-error recovery of every receiver's `t`-bit message.
  correct : ∀ (x : BlockMsg n t) (i : Fin n), dec i (enc x) (fun j => x j.1) = x i

/-- **ALSW (2008) Exact Confusion-Graph Equivalence (`alsw08_blockIndexCode_iff_coloring`):**
A `t`-block `L`-bit binary index code for `D` exists if and only if the confusion graph `Γ_t(D)`
admits a proper `2 ^ L`-coloring. -/
theorem alsw08_blockIndexCode_iff_coloring {n : ℕ} (D : SideInfoDigraph n) (t L : ℕ) :
    Nonempty (BlockIndexCode D t L) ↔ Nonempty (ProperColoring (confusionGraph D t) (2 ^ L)) := by
  constructor
  · rintro ⟨C⟩
    refine ⟨⟨C.enc, ?_⟩⟩
    intro x y hconf heq
    have hconf' : IsConfusable D x y := by
      simpa [confusionGraph] using hconf
    rcases hconf' with ⟨i, hne, hagree⟩
    have hside : (fun j : {j : Fin n // D.adj i j = true} => x j.1) =
        (fun j : {j : Fin n // D.adj i j = true} => y j.1) := by
      funext j
      exact hagree j.1 j.2
    have hx := C.correct x i
    have hy := C.correct y i
    rw [heq, hside] at hx
    exact hne (hx.symm.trans hy)
  · rintro ⟨col⟩
    classical
    refine ⟨⟨col.color, fun i c s =>
      if h : ∃ x : BlockMsg n t,
          col.color x = c ∧ ∀ j : {j : Fin n // D.adj i j = true}, x j.1 = s j
      then (Classical.choose h) i
      else fun _ => false, ?_⟩⟩
    intro x i
    have hex : ∃ y : BlockMsg n t,
        col.color y = col.color x ∧ ∀ j : {j : Fin n // D.adj i j = true}, y j.1 = x j.1 :=
      ⟨x, rfl, fun _ => rfl⟩
    simp only [hex, ↓reduceDIte]
    set y := Classical.choose hex
    have hy := Classical.choose_spec hex
    by_contra hne
    have hconf : (confusionGraph D t).adj y x = true := by
      simp only [confusionGraph, decide_eq_true_eq]
      exact ⟨i, hne, fun j hij => hy.2 ⟨j, hij⟩⟩
    exact col.proper y x hconf hy.1

/-- Every digraph on `n` vertices admits the trivial uncoded `n * t`-bit block index code. -/
theorem exists_blockIndexCode_trivial {n : ℕ} (D : SideInfoDigraph n) (t : ℕ) :
    Nonempty (BlockIndexCode D t (n * t)) := by
  rw [alsw08_blockIndexCode_iff_coloring]
  have hcard : Fintype.card (BlockMsg n t) = 2 ^ (n * t) := by
    calc
      Fintype.card (BlockMsg n t) = (2 ^ t) ^ n := by simp [BlockMsg]
      _ = 2 ^ (t * n) := (pow_mul 2 t n).symm
      _ = 2 ^ (n * t) := by rw [mul_comm]
  rcases exists_properColoring_card (confusionGraph D t) with ⟨C⟩
  exact ⟨C.mono (le_of_eq hcard)⟩

/-- Optimal `t`-block binary index-coding broadcast length `β_t(D)`. -/
noncomputable def minBlockIndexLength {n : ℕ} (D : SideInfoDigraph n) (t : ℕ) : ℕ :=
  sInf {L : ℕ | Nonempty (BlockIndexCode D t L)}

/-- Every `t`-block `L`-bit index code certifies `β_t(D) ≤ L`. -/
theorem minBlockIndexLength_le {n : ℕ} {D : SideInfoDigraph n} {t L : ℕ}
    (h : Nonempty (BlockIndexCode D t L)) : minBlockIndexLength D t ≤ L :=
  Nat.sInf_le h

/-- **ALSW (2008) Exact Rate-Chromatic Formula (`alsw08_beta_eq_clog_chromaticNum`):**
For every side-information digraph `D` and block length `t`,
`β_t(D) = ⌈log₂ χ(Γ_t(D))⌉`. -/
theorem alsw08_beta_eq_clog_chromaticNum {n : ℕ} (D : SideInfoDigraph n) (t : ℕ) :
    minBlockIndexLength D t = Nat.clog 2 (chromaticNum (confusionGraph D t)) := by
  have hiff : ∀ L : ℕ, Nonempty (BlockIndexCode D t L) ↔
      Nat.clog 2 (chromaticNum (confusionGraph D t)) ≤ L := by
    intro L
    rw [alsw08_blockIndexCode_iff_coloring, nonempty_properColoring_iff,
      Nat.clog_le_iff_le_pow one_lt_two]
  apply le_antisymm
  · exact Nat.sInf_le ((hiff _).mpr le_rfl)
  · exact le_csInf ⟨n * t, exists_blockIndexCode_trivial D t⟩ fun L hL => (hiff L).mp hL

/-- Any clique of size `m` in a finite graph forces `m ≤ χ(G)`. -/
theorem clique_card_le_chromaticNum {V : Type*} [Fintype V] {G : FinGraph V}
    {S : Finset V} (hclique : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.adj u v = true) :
    S.card ≤ chromaticNum G := by
  rcases exists_properColoring_chromaticNum G with ⟨C⟩
  have hinj : Set.InjOn C.color (S : Set V) := by
    intro u hu v hv heq
    by_contra hne
    exact C.proper u v (hclique u hu v hv hne) heq
  calc
    S.card = (S.image C.color).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin (chromaticNum G))).card := Finset.card_le_univ _
    _ = chromaticNum G := by simp

/-- **Independent-set (MAIS) lower bound for undirected index coding (`indepNum_mul_le_betaBlock`):**
Every independent set `I` of an undirected graph `G` yields a clique of size `2 ^ (t * |I|)` in
`Γ_t(G)`, certifying `t * α(G) ≤ β_t(G)`. -/
theorem indepNum_mul_le_betaBlock {n : ℕ} (G : FinGraph (Fin n)) (t : ℕ) :
    t * G.indepNum ≤ minBlockIndexLength (SideInfoDigraph.ofFinGraph G) t := by
  classical
  obtain ⟨I, hIindep, hIcard⟩ := G.exists_indepSet_card_eq
  -- Restrict messages to those supported inside `I` (`x j = fun _ => false` for `j ∉ I`).
  let f : (I → Fin t → Bool) → BlockMsg n t := fun g j =>
    if hj : j ∈ I then g ⟨j, hj⟩ else fun _ => false
  have hf_inj : Function.Injective f := by
    intro g₁ g₂ heq
    funext ⟨j, hj⟩
    have hj' := congrFun heq j
    simp only [f, hj, ↓reduceDIte] at hj'
    exact hj'
  let S : Finset (BlockMsg n t) := Finset.univ.image f
  have hScard : S.card = 2 ^ (t * G.indepNum) := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe, hIcard,
      ← pow_mul]
  have hSclique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (confusionGraph (SideInfoDigraph.ofFinGraph G) t).adj x y = true := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨gx, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨gy, _, rfl⟩
    have hdiff : ∃ i : Fin n, f gx i ≠ f gy i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    rcases hdiff with ⟨i, hi⟩
    have hiI : i ∈ I := by
      by_contra hni
      simp only [f, hni, ↓reduceDIte] at hi
      exact hi rfl
    simp only [confusionGraph, decide_eq_true_eq]
    refine ⟨i, hi, fun j hij => ?_⟩
    have hjI : j ∉ I := by
      intro hj
      have hfalse := hIindep i hiI j hj
      change G.adj i j = true at hij
      rw [hfalse] at hij
      exact Bool.false_ne_true hij
    simp only [f, hjI, ↓reduceDIte]
  have hχ : 2 ^ (t * G.indepNum) ≤ chromaticNum (confusionGraph (SideInfoDigraph.ofFinGraph G) t) := by
    rw [← hScard]
    exact clique_card_le_chromaticNum hSclique
  rw [alsw08_beta_eq_clog_chromaticNum]
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp
    (hχ.trans (Nat.le_pow_clog one_lt_two _))

end ConfusionGraphIndexCoding

/-! ## Section 2: Scalar Linear Index Codes and `BBJK '11` `minRk_𝔽(D)` -/

section LinearIndexCodingMinRank

/-- Matrix `A : Matrix (Fin n) (Fin n) 𝔽` fits side-information digraph `D` when its diagonal is
all `1`s and every non-edge entry `(i, j)` (`i ≠ j`, `D.adj i j = false`) vanishes (`BBJK '11`). -/
def FitsDigraph {n : ℕ} (D : SideInfoDigraph n) (𝔽 : Type*) [Zero 𝔽] [One 𝔽]
    (A : Matrix (Fin n) (Fin n) 𝔽) : Prop :=
  (∀ i, A i i = 1) ∧ (∀ i j, i ≠ j → D.adj i j = false → A i j = 0)

/-- A scalar linear index code over field `𝔽` of broadcast length `r` symbols for digraph `D`:
the sender transmits `c = enc *ᵥ x ∈ 𝔽^r`, and each receiver `i` recovers `x_i` as a linear
combination of `c` and its observed side-information coordinates `{x_j : D.adj i j = true}`. -/
structure LinearIndexCode {n : ℕ} (D : SideInfoDigraph n) (𝔽 : Type*) [Field 𝔽] (r : ℕ) where
  -- Linear broadcast encoder `G : 𝔽^{r × n}`.
  enc : Matrix (Fin r) (Fin n) 𝔽
  -- Linear broadcast weights `W : 𝔽^{n × r}` used by the receivers.
  dec : Matrix (Fin n) (Fin r) 𝔽
  -- Linear side-information weights `S : 𝔽^{n × n}` supported on `D.adj`.
  side : Matrix (Fin n) (Fin n) 𝔽
  -- Receiver `i` only reads coordinates `j` with `D.adj i j = true`.
  side_support : ∀ i j, D.adj i j = false → side i j = 0
  -- Exact linear recovery `W (G x) + S x = x` for every message vector `x : Fin n → 𝔽`.
  recover : ∀ (x : Fin n → 𝔽) (i : Fin n), (dec *ᵥ (enc *ᵥ x)) i + (side *ᵥ x) i = x i

/-- Helper: every matrix `A : Matrix (Fin n) (Fin n) 𝔽` with `A.rank ≤ r` factors as
`A = W * G` for `W : Matrix (Fin n) (Fin r) 𝔽` and `G : Matrix (Fin r) (Fin n) 𝔽`. -/
theorem matrix_factor_of_rank_le {n r : ℕ} {𝔽 : Type*} [Field 𝔽]
    (A : Matrix (Fin n) (Fin n) 𝔽) (hr : A.rank ≤ r) :
    ∃ (W : Matrix (Fin n) (Fin r) 𝔽) (G : Matrix (Fin r) (Fin n) 𝔽), A = W * G := by
  let R : Submodule 𝔽 (Fin n → 𝔽) := LinearMap.range A.toLin'
  let m := Module.finrank 𝔽 R
  have hm : m ≤ r := hr
  let b : Module.Basis (Fin m) 𝔽 R := Module.finBasis 𝔽 R
  let W : Matrix (Fin n) (Fin r) 𝔽 := fun i k =>
    if hk : k.val < m then (b ⟨k.val, hk⟩).1 i else 0
  let G : Matrix (Fin r) (Fin n) 𝔽 := fun k j =>
    if hk : k.val < m then
      (b.repr ⟨A.toLin' (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩) ⟨k.val, hk⟩
    else 0
  refine ⟨W, G, ?_⟩
  ext i j
  have hcol : A.toLin' (Pi.single j 1) i = A i j := by
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hrepr := b.sum_repr ⟨A.toLin' (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩
  have hcoord : (∑ k : Fin m,
      (b.repr ⟨A.toLin' (Pi.single j 1), ⟨Pi.single j 1, rfl⟩⟩ k) * (b k).1 i) = A i j := by
    have hval := congrArg (fun v : R => v.1 i) hrepr
    simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at hval
    exact hval.trans hcol
  rw [Matrix.mul_apply, ← hcoord]
  have hsum_split : (∑ k : Fin r, W i k * G k j) =
      ∑ k ∈ (Finset.univ : Finset (Fin r)).filter (fun k : Fin r => k.val < m), W i k * G k j := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hnot => ?_
    have hge : ¬ k.val < m := by simpa using hnot
    simp [W, G, hge]
  rw [hsum_split]
  refine Finset.sum_nbij (fun k : Fin m => Fin.castLE hm k) ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩
  · intro k₁ _ k₂ _ heq
    exact Fin.castLE_injective hm heq
  · intro k hk
    have hkm : k.val < m := (Finset.mem_filter.mp hk).2
    exact ⟨⟨k.val, hkm⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro k _
    simp only [W, G, Fin.val_castLE, Fin.eta, k.isLt, ↓reduceDIte]
    ring

/-- Helper: every factored matrix `W * G` with inner dimension `r` has rank at most `r`. -/
theorem matrix_rank_mul_le_inner {n r : ℕ} {𝔽 : Type*} [Field 𝔽]
    (W : Matrix (Fin n) (Fin r) 𝔽) (G : Matrix (Fin r) (Fin n) 𝔽) :
    (W * G).rank ≤ r := by
  have h1 : (W * G).rank ≤ W.rank := Matrix.rank_mul_le_left W G
  have h2 : W.rank ≤ r := by
    calc
      W.rank = Module.finrank 𝔽 (LinearMap.range W.toLin') := rfl
      _ ≤ Module.finrank 𝔽 (Fin r → 𝔽) := LinearMap.finrank_range_le W.toLin'
      _ = r := by simp
  exact h1.trans h2

/-- **BBJK (2011) Exact Minrank Characterization (`bbjk11_linearIndexCode_iff_fits_rank_le`):**
A scalar linear index code of length `r` over field `𝔽` exists for side-information digraph `D`
if and only if there exists a matrix `A ∈ 𝔽^{n × n}` fitting `D` with `rank(A) ≤ r`. -/
theorem bbjk11_linearIndexCode_iff_fits_rank_le {n : ℕ} (D : SideInfoDigraph n)
    (𝔽 : Type*) [Field 𝔽] (r : ℕ) :
    Nonempty (LinearIndexCode D 𝔽 r) ↔
    ∃ A : Matrix (Fin n) (Fin n) 𝔽, FitsDigraph D 𝔽 A ∧ A.rank ≤ r := by
  constructor
  · rintro ⟨C⟩
    refine ⟨C.dec * C.enc, ?_, matrix_rank_mul_le_inner C.dec C.enc⟩
    have hsum_id : C.dec * C.enc + C.side = 1 := by
      ext i j
      have hx := C.recover (Pi.single j 1) i
      rw [Matrix.mulVec_mulVec] at hx
      have hlhs : ((C.dec * C.enc + C.side) *ᵥ Pi.single j 1) i =
          (C.dec * C.enc + C.side) i j := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have hadd : ((C.dec * C.enc + C.side) *ᵥ Pi.single j 1) i =
          ((C.dec * C.enc) *ᵥ Pi.single j 1) i + (C.side *ᵥ Pi.single j 1) i := by
        simp
      rw [hadd, hx] at hlhs
      have h1 : (1 : Matrix (Fin n) (Fin n) 𝔽) i j = (Pi.single j (1 : 𝔽) : Fin n → 𝔽) i := by
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.one_apply_ne hij, Pi.single_eq_of_ne hij]
      rw [h1]
      exact hlhs.symm
    constructor
    · intro i
      have hij := congrFun (congrFun hsum_id i) i
      simp only [Matrix.add_apply, Matrix.one_apply_eq] at hij
      have hs : C.side i i = 0 := C.side_support i i (D.loopless i)
      rw [hs, add_zero] at hij
      exact hij
    · intro i j hij hnot
      have hmat := congrFun (congrFun hsum_id i) j
      simp only [Matrix.add_apply, Matrix.one_apply_ne hij] at hmat
      have hs : C.side i j = 0 := C.side_support i j hnot
      rw [hs, add_zero] at hmat
      exact hmat
  · rintro ⟨A, hfit, hrank⟩
    obtain ⟨W, G, hWG⟩ := matrix_factor_of_rank_le A hrank
    refine ⟨⟨G, W, 1 - A, ?_, ?_⟩⟩
    · intro i j hnot
      by_cases hij : i = j
      · subst hij
        simp [hfit.1 i]
      · simp [Matrix.one_apply_ne hij, hfit.2 i j hij hnot]
    · intro x i
      rw [Matrix.mulVec_mulVec, ← hWG]
      have hlin : (A *ᵥ x) i + ((1 - A) *ᵥ x) i = ((A + (1 - A)) *ᵥ x) i := by
        rw [Matrix.add_mulVec]; rfl
      rw [hlin, add_sub_cancel, Matrix.one_mulVec]

/-- The identity matrix fits every side-information digraph `D` and has rank at most `n`. -/
theorem exists_fitting_matrix_rank_le_n {n : ℕ} (D : SideInfoDigraph n) (𝔽 : Type*) [Field 𝔽] :
    ∃ A : Matrix (Fin n) (Fin n) 𝔽, FitsDigraph D 𝔽 A ∧ A.rank ≤ n := by
  refine ⟨1, ⟨fun i => Matrix.one_apply_eq i, fun i j hij _ => Matrix.one_apply_ne hij⟩, ?_⟩
  calc
    (1 : Matrix (Fin n) (Fin n) 𝔽).rank ≤ Module.finrank 𝔽 (Fin n → 𝔽) :=
      LinearMap.finrank_range_le _
    _ = n := by simp

/-- The `BBJK '11` minrank `minRk_𝔽(D)` of a side-information digraph `D` over field `𝔽`. -/
noncomputable def minRank {n : ℕ} (D : SideInfoDigraph n) (𝔽 : Type*) [Field 𝔽] : ℕ :=
  sInf {r : ℕ | ∃ A : Matrix (Fin n) (Fin n) 𝔽, FitsDigraph D 𝔽 A ∧ A.rank ≤ r}

/-- Every fitting matrix of rank `≤ r` certifies `minRank D 𝔽 ≤ r`. -/
theorem minRank_le_of_fits {n : ℕ} {D : SideInfoDigraph n} {𝔽 : Type*} [Field 𝔽]
    {A : Matrix (Fin n) (Fin n) 𝔽} (hfit : FitsDigraph D 𝔽 A) {r : ℕ} (hr : A.rank ≤ r) :
    minRank D 𝔽 ≤ r :=
  Nat.sInf_le ⟨A, hfit, hr⟩

/-- There exists a fitting matrix achieving exact rank `≤ minRank D 𝔽`. -/
theorem exists_fits_minRank {n : ℕ} (D : SideInfoDigraph n) (𝔽 : Type*) [Field 𝔽] :
    ∃ A : Matrix (Fin n) (Fin n) 𝔽, FitsDigraph D 𝔽 A ∧ A.rank ≤ minRank D 𝔽 := by
  unfold minRank
  exact Nat.sInf_mem (s := {r : ℕ | ∃ A : Matrix (Fin n) (Fin n) 𝔽, FitsDigraph D 𝔽 A ∧ A.rank ≤ r})
    ⟨n, exists_fitting_matrix_rank_le_n D 𝔽⟩

/-- Lower bound criterion for `minRank D 𝔽`: if every fitting matrix has rank `≥ r`, then
`r ≤ minRank D 𝔽`. -/
theorem le_minRank_of_forall {n : ℕ} {D : SideInfoDigraph n} {𝔽 : Type*} [Field 𝔽] {r : ℕ}
    (h : ∀ A : Matrix (Fin n) (Fin n) 𝔽, FitsDigraph D 𝔽 A → r ≤ A.rank) :
    r ≤ minRank D 𝔽 := by
  obtain ⟨A, hfit, hrank⟩ := exists_fits_minRank D 𝔽
  exact (h A hfit).trans hrank

/-- Any `𝔽₂`-linear scalar index code of length `r` induces a `t`-block binary index code of
length `t * r`, certifying `β_t(D) ≤ t * minRank D (ZMod 2)`. -/
theorem minBlockIndexLength_le_mul_minRank_f2 {n : ℕ} (D : SideInfoDigraph n) (t : ℕ) :
    minBlockIndexLength D t ≤ t * minRank D (ZMod 2) := by
  let r := minRank D (ZMod 2)
  obtain ⟨C⟩ := (bbjk11_linearIndexCode_iff_fits_rank_le D (ZMod 2) r).mpr
    (exists_fits_minRank D (ZMod 2))
  let toF2 : Bool → ZMod 2 := fun b => if b then 1 else 0
  let ofF2 : ZMod 2 → Bool := fun z => decide (z = 1)
  have hof_to : ∀ b : Bool, ofF2 (toF2 b) = b := by decide
  have hcard : Fintype.card (Fin t → Fin r → ZMod 2) = 2 ^ (t * r) := by
    calc
      Fintype.card (Fin t → Fin r → ZMod 2) = (2 ^ r) ^ t := by simp [ZMod.card]
      _ = 2 ^ (r * t) := (pow_mul 2 r t).symm
      _ = 2 ^ (t * r) := by rw [mul_comm]
  let eCode : (Fin t → Fin r → ZMod 2) ≃ Fin (2 ^ (t * r)) := Fintype.equivFinOfCardEq hcard
  refine minBlockIndexLength_le ⟨⟨
    fun x => eCode (fun s => C.enc *ᵥ (fun j => toF2 (x j s))),
    fun i c side s =>
      let cw := eCode.symm c s
      let sideVec : Fin n → ZMod 2 := fun j =>
        if h : D.adj i j = true then toF2 (side ⟨j, h⟩ s) else 0
      ofF2 ((C.dec *ᵥ cw) i + (C.side *ᵥ sideVec) i),
    ?_⟩⟩
  intro x i
  funext s
  simp only [Equiv.symm_apply_apply]
  have hside_eq : (C.side *ᵥ (fun j => if h : D.adj i j = true then toF2 (x j s) else 0)) i =
      (C.side *ᵥ (fun j => toF2 (x j s))) i := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases h : D.adj i j
    · simp [C.side_support i j h]
    · simp
  rw [hside_eq, C.recover (fun j => toF2 (x j s)) i, hof_to]

end LinearIndexCodingMinRank

/-! ## Section 3: `Lubetzky–Stav '09` `C_5` Nonlinear/Block vs. Scalar-Linear Separation -/

section LubetzkyStavPentagonGap

/-- Helper: if `P, Q : Matrix (Fin 2) (Fin 2) 𝔽` satisfy `P * Q = 1` over a field `𝔽`,
then `Q * P = 1`. -/
private theorem mat2_mul_eq_one_comm {𝔽 : Type*} [Field 𝔽]
    (P Q : Matrix (Fin 2) (Fin 2) 𝔽) (hPQ : P * Q = 1) : Q * P = 1 := by
  have h00 : P 0 0 * Q 0 0 + P 0 1 * Q 1 0 = 1 := by
    have := congrFun (congrFun hPQ 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h01 : P 0 0 * Q 0 1 + P 0 1 * Q 1 1 = 0 := by
    have := congrFun (congrFun hPQ 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h10 : P 1 0 * Q 0 0 + P 1 1 * Q 1 0 = 0 := by
    have := congrFun (congrFun hPQ 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h11 : P 1 0 * Q 0 1 + P 1 1 * Q 1 1 = 1 := by
    have := congrFun (congrFun hPQ 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  let detP : 𝔽 := P 0 0 * P 1 1 - P 0 1 * P 1 0
  let detQ : 𝔽 := Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0
  have hdet : detP * detQ = 1 := by
    calc
      detP * detQ
          = (P 0 0 * Q 0 0 + P 0 1 * Q 1 0) * (P 1 0 * Q 0 1 + P 1 1 * Q 1 1) -
            (P 0 0 * Q 0 1 + P 0 1 * Q 1 1) * (P 1 0 * Q 0 0 + P 1 1 * Q 1 0) := by
            dsimp only [detP, detQ]; ring
      _ = 1 * 1 - 0 * 0 := by rw [h00, h11, h01, h10]
      _ = 1 := by ring
  have hdetP_ne : detP ≠ 0 := fun hz => by rw [hz, zero_mul] at hdet; exact zero_ne_one hdet
  have hq00 : detP * Q 0 0 = P 1 1 := by
    calc
      detP * Q 0 0
          = P 1 1 * (P 0 0 * Q 0 0 + P 0 1 * Q 1 0) -
            P 0 1 * (P 1 0 * Q 0 0 + P 1 1 * Q 1 0) := by dsimp only [detP]; ring
      _ = P 1 1 * 1 - P 0 1 * 0 := by rw [h00, h10]
      _ = P 1 1 := by ring
  have hq01 : detP * Q 0 1 = -P 0 1 := by
    calc
      detP * Q 0 1
          = P 1 1 * (P 0 0 * Q 0 1 + P 0 1 * Q 1 1) -
            P 0 1 * (P 1 0 * Q 0 1 + P 1 1 * Q 1 1) := by dsimp only [detP]; ring
      _ = P 1 1 * 0 - P 0 1 * 1 := by rw [h01, h11]
      _ = -P 0 1 := by ring
  have hq10 : detP * Q 1 0 = -P 1 0 := by
    calc
      detP * Q 1 0
          = P 0 0 * (P 1 0 * Q 0 0 + P 1 1 * Q 1 0) -
            P 1 0 * (P 0 0 * Q 0 0 + P 0 1 * Q 1 0) := by dsimp only [detP]; ring
      _ = P 0 0 * 0 - P 1 0 * 1 := by rw [h10, h00]
      _ = -P 1 0 := by ring
  have hq11 : detP * Q 1 1 = P 0 0 := by
    calc
      detP * Q 1 1
          = P 0 0 * (P 1 0 * Q 0 1 + P 1 1 * Q 1 1) -
            P 1 0 * (P 0 0 * Q 0 1 + P 0 1 * Q 1 1) := by dsimp only [detP]; ring
      _ = P 0 0 * 1 - P 1 0 * 0 := by rw [h11, h01]
      _ = P 0 0 := by ring
  ext a b
  fin_cases a <;> fin_cases b <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · change Q 0 0 * P 0 0 + Q 0 1 * P 1 0 = 1
    apply mul_left_cancel₀ hdetP_ne
    calc
      detP * (Q 0 0 * P 0 0 + Q 0 1 * P 1 0)
          = (detP * Q 0 0) * P 0 0 + (detP * Q 0 1) * P 1 0 := by ring
      _ = P 1 1 * P 0 0 + (-P 0 1) * P 1 0 := by rw [hq00, hq01]
      _ = detP * 1 := by dsimp only [detP]; ring
  · change Q 0 0 * P 0 1 + Q 0 1 * P 1 1 = 0
    apply mul_left_cancel₀ hdetP_ne
    calc
      detP * (Q 0 0 * P 0 1 + Q 0 1 * P 1 1)
          = (detP * Q 0 0) * P 0 1 + (detP * Q 0 1) * P 1 1 := by ring
      _ = P 1 1 * P 0 1 + (-P 0 1) * P 1 1 := by rw [hq00, hq01]
      _ = detP * 0 := by ring
  · change Q 1 0 * P 0 0 + Q 1 1 * P 1 0 = 0
    apply mul_left_cancel₀ hdetP_ne
    calc
      detP * (Q 1 0 * P 0 0 + Q 1 1 * P 1 0)
          = (detP * Q 1 0) * P 0 0 + (detP * Q 1 1) * P 1 0 := by ring
      _ = (-P 1 0) * P 0 0 + P 0 0 * P 1 0 := by rw [hq10, hq11]
      _ = detP * 0 := by ring
  · change Q 1 0 * P 0 1 + Q 1 1 * P 1 1 = 1
    apply mul_left_cancel₀ hdetP_ne
    calc
      detP * (Q 1 0 * P 0 1 + Q 1 1 * P 1 1)
          = (detP * Q 1 0) * P 0 1 + (detP * Q 1 1) * P 1 1 := by ring
      _ = (-P 1 0) * P 0 1 + P 0 0 * P 1 1 := by rw [hq10, hq11]
      _ = detP * 1 := by dsimp only [detP]; ring

/-- Explicit `5 × 3` and `3 × 5` rank-`3` factorization fitting `C_5` over any field `𝔽`
(covering `C_5` by cliques `{0, 1}`, `{2, 3}`, `{4}`). -/
def c5Rank3W (𝔽 : Type*) [Zero 𝔽] [One 𝔽] : Matrix (Fin 5) (Fin 3) 𝔽 :=
  !![1, 0, 0;
     1, 0, 0;
     0, 1, 0;
     0, 1, 0;
     0, 0, 1]

/-- Companion `3 × 5` encoder matrix for `C_5` over any field `𝔽`. -/
def c5Rank3G (𝔽 : Type*) [Zero 𝔽] [One 𝔽] : Matrix (Fin 3) (Fin 5) 𝔽 :=
  !![1, 1, 0, 0, 0;
     0, 0, 1, 1, 0;
     0, 0, 0, 0, 1]

/-- **Universal Pentagon Minrank (`minRank_c5_eq_three`):**
Over EVERY field `𝔽` (of any characteristic, finite or infinite), the `BBJK '11` minrank of the
`5`-cycle `C_5` is exactly `3`. -/
theorem minRank_c5_eq_three (𝔽 : Type*) [Field 𝔽] : minRank c5Digraph 𝔽 = 3 := by
  have hadj_eq : ∀ i j : Fin 5, c5Digraph.adj i j = decide (j = i + 1 ∨ i = j + 1) := by
    intro i j
    exact pentagonGraph_eq_c5 i j
  apply le_antisymm
  · refine minRank_le_of_fits (A := c5Rank3W 𝔽 * c5Rank3G 𝔽) ?_
      (matrix_rank_mul_le_inner (c5Rank3W 𝔽) (c5Rank3G 𝔽))
    constructor
    · intro i
      fin_cases i <;> simp [c5Rank3W, c5Rank3G, Matrix.mul_apply, Fin.sum_univ_three]
    · intro i j hij hnot
      rw [hadj_eq] at hnot
      fin_cases i <;> fin_cases j <;> dsimp only at hij hnot ⊢ <;>
        first
        | exact absurd rfl hij
        | (exfalso; revert hnot; decide)
        | simp [c5Rank3W, c5Rank3G, Matrix.mul_apply, Fin.sum_univ_three]
  · refine le_minRank_of_forall fun A hfit => ?_
    by_contra hlt
    have hle2 : A.rank ≤ 2 := by omega
    obtain ⟨W, G, hWG⟩ := matrix_factor_of_rank_le A hle2
    have hA : ∀ i j : Fin 5, A i j = W i 0 * G 0 j + W i 1 * G 1 j := by
      intro i j
      rw [hWG, Matrix.mul_apply, Fin.sum_univ_two]
    have hzero : ∀ i j : Fin 5, i ≠ j → decide (j = i + 1 ∨ i = j + 1) = false → A i j = 0 := by
      intro i j hij hf
      exact hfit.2 i j hij (by rw [hadj_eq, hf])
    -- Non-edges of `C_5` used in the rank-2 contradiction.
    have h02 : A 0 2 = 0 := hzero 0 2 (by decide) (by decide)
    have h20 : A 2 0 = 0 := hzero 2 0 (by decide) (by decide)
    have h42 : A 4 2 = 0 := hzero 4 2 (by decide) (by decide)
    have h41 : A 4 1 = 0 := hzero 4 1 (by decide) (by decide)
    have h30 : A 3 0 = 0 := hzero 3 0 (by decide) (by decide)
    have h31 : A 3 1 = 0 := hzero 3 1 (by decide) (by decide)
    -- Extract the `2 × 2` sub-factorization on `{0, 2}`: `P * Q = I_2 ⇒ Q * P = I_2`.
    let P : Matrix (Fin 2) (Fin 2) 𝔽 := !![W 0 0, W 0 1; W 2 0, W 2 1]
    let Q : Matrix (Fin 2) (Fin 2) 𝔽 := !![G 0 0, G 0 2; G 1 0, G 1 2]
    have hPQ : P * Q = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp only [P, Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      · simpa [hA 0 0] using hfit.1 0
      · simpa [hA 0 2] using h02
      · simpa [hA 2 0] using h20
      · simpa [hA 2 2] using hfit.1 2
    have hQP := mat2_mul_eq_one_comm P Q hPQ
    have hq00 : G 0 0 * W 0 0 + G 0 2 * W 2 0 = 1 := by
      have := congrFun (congrFun hQP 0) 0
      simpa [P, Q, Matrix.mul_apply, Fin.sum_univ_two] using this
    have hq01 : G 0 0 * W 0 1 + G 0 2 * W 2 1 = 0 := by
      have := congrFun (congrFun hQP 0) 1
      simpa [P, Q, Matrix.mul_apply, Fin.sum_univ_two] using this
    have hq10 : G 1 0 * W 0 0 + G 1 2 * W 2 0 = 0 := by
      have := congrFun (congrFun hQP 1) 0
      simpa [P, Q, Matrix.mul_apply, Fin.sum_univ_two] using this
    have hq11 : G 1 0 * W 0 1 + G 1 2 * W 2 1 = 1 := by
      have := congrFun (congrFun hQP 1) 1
      simpa [P, Q, Matrix.mul_apply, Fin.sum_univ_two] using this
    -- Every entry `A i j` expands linearly in terms of rows `0` and `2`:
    -- `A i j = A i 0 * A 0 j + A i 2 * A 2 j`.
    have hexpand : ∀ i j : Fin 5, A i j = A i 0 * A 0 j + A i 2 * A 2 j := by
      intro i j
      rw [hA i j, hA i 0, hA 0 j, hA i 2, hA 2 j]
      calc
        W i 0 * G 0 j + W i 1 * G 1 j
            = W i 0 * G 0 j * 1 + W i 0 * G 1 j * 0 +
              W i 1 * G 0 j * 0 + W i 1 * G 1 j * 1 := by ring
        _ = W i 0 * G 0 j * (G 0 0 * W 0 0 + G 0 2 * W 2 0) +
            W i 0 * G 1 j * (G 0 0 * W 0 1 + G 0 2 * W 2 1) +
            W i 1 * G 0 j * (G 1 0 * W 0 0 + G 1 2 * W 2 0) +
            W i 1 * G 1 j * (G 1 0 * W 0 1 + G 1 2 * W 2 1) := by
            rw [hq00, hq01, hq10, hq11]
        _ = (W i 0 * G 0 0 + W i 1 * G 1 0) * (W 0 0 * G 0 j + W 0 1 * G 1 j) +
            (W i 0 * G 0 2 + W i 1 * G 1 2) * (W 2 0 * G 0 j + W 2 1 * G 1 j) := by ring
    -- Step 1: Row 4 forces `A 4 0 ≠ 0` and `A 0 1 = 0`.
    have h44 := hexpand 4 4
    rw [hfit.1 4, h42, zero_mul, add_zero] at h44
    have h40_ne : A 4 0 ≠ 0 := fun hz => by rw [hz, zero_mul] at h44; exact one_ne_zero h44
    have h41_eq := hexpand 4 1
    rw [h41, h42, zero_mul, add_zero] at h41_eq
    have h01_zero : A 0 1 = 0 := (mul_eq_zero.mp h41_eq.symm).resolve_left h40_ne
    -- Step 2: Row 3 forces `A 3 2 ≠ 0` and `A 2 1 = 0`.
    have h33 := hexpand 3 3
    rw [hfit.1 3, h30, zero_mul, zero_add] at h33
    have h32_ne : A 3 2 ≠ 0 := fun hz => by rw [hz, zero_mul] at h33; exact one_ne_zero h33
    have h31_eq := hexpand 3 1
    rw [h31, h30, zero_mul, zero_add] at h31_eq
    have h21_zero : A 2 1 = 0 := (mul_eq_zero.mp h31_eq.symm).resolve_left h32_ne
    -- Step 3: Row 1 yields `1 = A 1 1 = A 1 0 * 0 + A 1 2 * 0 = 0`, contradiction.
    have h11 := hexpand 1 1
    rw [hfit.1 1, h01_zero, h21_zero, mul_zero, mul_zero, add_zero] at h11
    exact one_ne_zero h11

/-- Specialization of `minRank_c5_eq_three` to `𝔽₂`. -/
theorem minRank_c5_zmod2 : minRank c5Digraph (ZMod 2) = 3 :=
  minRank_c5_eq_three (ZMod 2)

/-- Specialization of `minRank_c5_eq_three` to `𝔽₃`. -/
theorem minRank_c5_zmod3 : minRank c5Digraph (ZMod 3) = 3 :=
  minRank_c5_eq_three (ZMod 3)

/-- Pack `5` bits into `Fin 32` (`Fin (2 ^ 5)`). -/
def packBits5 (b : Fin 5 → Bool) : Fin (2 ^ 5) :=
  ⟨(if b 0 then 1 else 0) + 2 * (if b 1 then 1 else 0) + 4 * (if b 2 then 1 else 0) +
    8 * (if b 3 then 1 else 0) + 16 * (if b 4 then 1 else 0), by
      cases b 0 <;> cases b 1 <;> cases b 2 <;> cases b 3 <;> cases b 4 <;> decide⟩

/-- Extract bit `i` from a packed `5`-bit codeword in `Fin (2 ^ 5)`. -/
def unpackBit5 (c : Fin (2 ^ 5)) (i : Fin 5) : Bool :=
  (c.val / 2 ^ i.val) % 2 == 1

/-- Exact round-trip identity `unpackBit5 (packBits5 b) i = b i`. -/
theorem unpackBit5_packBits5 (b : Fin 5 → Bool) (i : Fin 5) :
    unpackBit5 (packBits5 b) i = b i := by
  have hall : ∀ (b0 b1 b2 b3 b4 : Bool) (i : Fin 5),
      unpackBit5 (packBits5 ![b0, b1, b2, b3, b4]) i = ![b0, b1, b2, b3, b4] i := by
    decide
  have hb : ![b 0, b 1, b 2, b 3, b 4] = b := by
    funext j; fin_cases j <;> rfl
  rw [← hb]
  exact hall (b 0) (b 1) (b 2) (b 3) (b 4) i

/-- Cyclic neighbor `+ 1` in `C_5` is always adjacent in `c5Digraph`. -/
theorem c5Digraph_adj_succ (i : Fin 5) : c5Digraph.adj i (i + 1) = true := by
  change pentagonGraph.adj i (i + 1) = true
  rw [pentagonGraph_eq_c5]
  fin_cases i <;> decide

/-- Cyclic neighbor `- 1` in `C_5` is always adjacent in `c5Digraph`. -/
theorem c5Digraph_adj_pred (i : Fin 5) : c5Digraph.adj i (i - 1) = true := by
  change pentagonGraph.adj i (i - 1) = true
  rw [pentagonGraph_eq_c5]
  fin_cases i <;> decide

/-- Explicit `2`-block `5`-bit XOR index code on `C_5`:
sends `c_i = xor (x_i,0) (x_{i+1,1})` for each `i ∈ Fin 5`. Receiver `i` uses neighbor `i + 1` to
decode `x_i,0 = xor c_i x_{i+1,1}` and neighbor `i - 1` to decode `x_i,1 = xor c_{i-1} x_{i-1,0}`. -/
def c5TwoBlockFiveBitCode : BlockIndexCode c5Digraph 2 5 where
  enc x := packBits5 (fun i => xor (x i 0) (x (i + 1) 1))
  dec i c side k :=
    match k with
    | ⟨0, _⟩ => xor (unpackBit5 c i) (side ⟨i + 1, c5Digraph_adj_succ i⟩ 1)
    | ⟨1, _⟩ => xor (unpackBit5 c (i - 1)) (side ⟨i - 1, c5Digraph_adj_pred i⟩ 0)
  correct x i := by
    funext k
    fin_cases k
    · change xor (unpackBit5 (packBits5 (fun j => xor (x j 0) (x (j + 1) 1))) i) (x (i + 1) 1) =
        x i 0
      rw [unpackBit5_packBits5]
      cases x i 0 <;> cases x (i + 1) 1 <;> rfl
    · change xor (unpackBit5 (packBits5 (fun j => xor (x j 0) (x (j + 1) 1))) (i - 1))
        (x (i - 1) 0) = x i 1
      rw [unpackBit5_packBits5]
      have hidx : (i - 1) + 1 = i := sub_add_cancel i 1
      rw [hidx]
      cases x (i - 1) 0 <;> cases x i 1 <;> rfl

/-- **Lubetzky–Stav (2009) Pentagon Block/Nonlinear vs. Scalar-Linear Separation
(`lubetzkyStav09_c5_block_vs_minrank_gap`):**
On `C_5`, scalar linear coding requires `minRk_𝔽(C_5) = 3` over EVERY field `𝔽` (`𝔽₂`, `𝔽₃`, ...),
so `2` scalar linear blocks cost `6` bits, whereas `2`-block vector coding achieves `5` bits
(`β_2(C_5) ≤ 5 < 6`), with `4 ≤ β_2(C_5)` from the independent-set lower bound. -/
theorem lubetzkyStav09_c5_block_vs_minrank_gap :
    (∀ (𝔽 : Type) [Field 𝔽], minRank c5Digraph 𝔽 = 3) ∧
    minRank c5Digraph (ZMod 2) = 3 ∧
    minRank c5Digraph (ZMod 3) = 3 ∧
    minBlockIndexLength c5Digraph 2 ≤ 5 ∧
    4 ≤ minBlockIndexLength c5Digraph 2 ∧
    minBlockIndexLength c5Digraph 2 < 2 * minRank c5Digraph (ZMod 2) ∧
    minBlockIndexLength c5Digraph 2 < 2 * minRank c5Digraph (ZMod 3) := by
  have hall : ∀ (𝔽 : Type) [Field 𝔽], minRank c5Digraph 𝔽 = 3 :=
    fun 𝔽 _ => minRank_c5_eq_three 𝔽
  have h2 : minRank c5Digraph (ZMod 2) = 3 := minRank_c5_zmod2
  have h3 : minRank c5Digraph (ZMod 3) = 3 := minRank_c5_zmod3
  have hub : minBlockIndexLength c5Digraph 2 ≤ 5 :=
    minBlockIndexLength_le ⟨c5TwoBlockFiveBitCode⟩
  have hlb : 4 ≤ minBlockIndexLength c5Digraph 2 := by
    have hα : 2 ≤ pentagonGraph.indepNum := by
      have hind : pentagonGraph.IsIndepSet ({(0 : Fin 5), (2 : Fin 5)} : Finset (Fin 5)) := by
        intro u hu v hv
        rw [pentagonGraph_eq_c5]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
      calc
        2 = ({(0 : Fin 5), (2 : Fin 5)} : Finset (Fin 5)).card := by decide
        _ ≤ pentagonGraph.indepNum := FinGraph.card_le_indepNum hind
    have hmais := indepNum_mul_le_betaBlock pentagonGraph 2
    change 2 * pentagonGraph.indepNum ≤ minBlockIndexLength c5Digraph 2 at hmais
    omega
  exact ⟨hall, h2, h3, hub, hlb, by omega, by omega⟩

end LubetzkyStavPentagonGap

/-! ## Section 4: `Haviv–Langberg '12` Random-Graph Minrank Counting Lower Bound -/

section HavivLangbergCounting

/-- **Turán Quadratic Degree-Sum Bound (`turan_subset_sq_le`):**
For any finite graph `H` on `V`, subset `S ⊆ V`, and integer `k`, if every independent set
`I ⊆ S` has `|I| ≤ k`, then `|S|² ≤ k * ∑ v ∈ S, (1 + deg_S(v))`. -/
theorem turan_subset_sq_le {V : Type*} [DecidableEq V] (H : FinGraph V) :
    ∀ (m : ℕ) (S : Finset V) (k : ℕ), S.card ≤ m →
      (∀ I : Finset V, I ⊆ S → H.IsIndepSet I → I.card ≤ k) →
      S.card ^ 2 ≤ k * ∑ v ∈ S, (1 + (S.filter (fun w => H.adj v w = true)).card) := by
  intro m
  induction m with
  | zero =>
    intro S k hcard _
    have hS : S.card = 0 := Nat.le_zero.mp hcard
    simp [hS]
  | succ m ih =>
    intro S k hcard hind
    by_cases hne : S.Nonempty
    · -- Pick a vertex `v₀ ∈ S` of minimum degree inside `S`.
      obtain ⟨v₀, hv₀S, hv₀min⟩ :=
        S.exists_min_image (fun v => (S.filter (fun w => H.adj v w = true)).card) hne
      have hk1 : 1 ≤ k := by
        have hsing : H.IsIndepSet {v₀} := H.isIndepSet_singleton v₀
        have hsub : ({v₀} : Finset V) ⊆ S := Finset.singleton_subset_iff.mpr hv₀S
        simpa using hind {v₀} hsub hsing
      let N : Finset V := S.filter (fun w => H.adj v₀ w = true)
      let T : Finset V := S.filter (fun w => w ≠ v₀ ∧ H.adj v₀ w = false)
      have hpart : S = insert v₀ (N ∪ T) := by
        ext w
        simp only [N, T, Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hw
          by_cases hEq : w = v₀
          · exact Or.inl hEq
          · cases hadj : H.adj v₀ w
            · exact Or.inr (Or.inr ⟨hw, hEq, rfl⟩)
            · exact Or.inr (Or.inl ⟨hw, rfl⟩)
        · rintro (rfl | ⟨hw, _⟩ | ⟨hw, _, _⟩) <;> assumption
      have hv₀_not : v₀ ∉ N ∪ T := by
        simp [N, T, H.loopless v₀]
      have hNT_disj : Disjoint N T := by
        rw [Finset.disjoint_left]
        intro w hwN hwT
        have h1 := (Finset.mem_filter.mp hwN).2
        have h2 := (Finset.mem_filter.mp hwT).2.2
        rw [h2] at h1
        exact Bool.false_ne_true h1
      have hScard : S.card = 1 + N.card + T.card := by
        rw [hpart, Finset.card_insert_of_notMem hv₀_not, Finset.card_union_of_disjoint hNT_disj]
        omega
      have hTcard : T.card ≤ m := by omega
      -- Every independent set inside `T` extends by `v₀`, so has size at most `k - 1`.
      have hTind : ∀ J : Finset V, J ⊆ T → H.IsIndepSet J → J.card ≤ k - 1 := by
        intro J hJT hJind
        have hv₀J : v₀ ∉ J := fun hv => (Finset.mem_filter.mp (hJT hv)).2.1 rfl
        have hsub : insert v₀ J ⊆ S := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hwJ
          · exact hv₀S
          · exact (Finset.mem_filter.mp (hJT hwJ)).1
        have hind' : H.IsIndepSet (insert v₀ J) := by
          intro u hu v hv
          rcases Finset.mem_insert.mp hu with rfl | huJ <;>
          rcases Finset.mem_insert.mp hv with rfl | hvJ
          · exact H.loopless _
          · exact (Finset.mem_filter.mp (hJT hvJ)).2.2
          · rw [H.symm]; exact (Finset.mem_filter.mp (hJT huJ)).2.2
          · exact hJind u huJ v hvJ
        have hle := hind (insert v₀ J) hsub hind'
        rw [Finset.card_insert_of_notMem hv₀J] at hle
        omega
      have hIH := ih T (k - 1) hTcard hTind
      -- Split the degree sum on `S` into `insert v₀ N` (each term `≥ 1 + N.card`) and `T`.
      have hsum_ge : (1 + N.card) * (1 + N.card) +
          ∑ v ∈ T, (1 + (T.filter (fun w => H.adj v w = true)).card) ≤
          ∑ v ∈ S, (1 + (S.filter (fun w => H.adj v w = true)).card) := by
        have hdisj : Disjoint (insert v₀ N) T := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          rcases Finset.mem_insert.mp hw1 with rfl | hwN
          · exact (Finset.mem_filter.mp hw2).2.1 rfl
          · have h1 := (Finset.mem_filter.mp hwN).2
            have h2 := (Finset.mem_filter.mp hw2).2.2
            rw [h2] at h1
            exact Bool.false_ne_true h1
        have hSunion : S = insert v₀ N ∪ T := by
          rw [hpart, Finset.insert_union]
        have hsplit : ∑ v ∈ S, (1 + (S.filter (fun w => H.adj v w = true)).card) =
            ∑ v ∈ insert v₀ N, (1 + (S.filter (fun w => H.adj v w = true)).card) +
            ∑ v ∈ T, (1 + (S.filter (fun w => H.adj v w = true)).card) := by
          conv_lhs => arg 1; rw [hSunion]
          exact Finset.sum_union hdisj
        rw [hsplit]
        have h1 : (1 + N.card) * (1 + N.card) ≤
            ∑ v ∈ insert v₀ N, (1 + (S.filter (fun w => H.adj v w = true)).card) := by
          have hv₀N : v₀ ∉ N := by simp [N, H.loopless v₀]
          have hcard1 : (insert v₀ N).card = 1 + N.card := by
            rw [Finset.card_insert_of_notMem hv₀N]; omega
          calc
            (1 + N.card) * (1 + N.card) = ∑ _v ∈ insert v₀ N, (1 + N.card) := by
              rw [Finset.sum_const, smul_eq_mul, hcard1]
            _ ≤ ∑ v ∈ insert v₀ N, (1 + (S.filter (fun w => H.adj v w = true)).card) := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hvS : v ∈ S := by
                rcases Finset.mem_insert.mp hv with rfl | hvN
                · exact hv₀S
                · exact (Finset.mem_filter.mp hvN).1
              exact Nat.add_le_add_left (hv₀min v hvS) 1
        have h2 : ∑ v ∈ T, (1 + (T.filter (fun w => H.adj v w = true)).card) ≤
            ∑ v ∈ T, (1 + (S.filter (fun w => H.adj v w = true)).card) := by
          refine Finset.sum_le_sum fun v _ => Nat.add_le_add_left ?_ 1
          exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
        exact Nat.add_le_add h1 h2
      -- Close with the exact integer quadratic identity `m * ((m+1)(a² + M) - (a + b)²) =
      -- (m a - b)² + (m+1)(m M - b²) ≥ 0` where `m = k - 1`, `a = 1 + N.card`, `b = T.card`.
      set a : ℕ := 1 + N.card
      set b : ℕ := T.card
      set M : ℕ := ∑ v ∈ T, (1 + (T.filter (fun w => H.adj v w = true)).card)
      set m0 : ℕ := k - 1
      have hk_eq : k = m0 + 1 := by omega
      have hIH' : b ^ 2 ≤ m0 * M := hIH
      have hquad : (a + b) ^ 2 ≤ (m0 + 1) * (a ^ 2 + M) := by
        cases hm0 : m0 with
        | zero =>
          rw [hm0, zero_mul] at hIH'
          have hb0 : b = 0 := by nlinarith
          rw [hb0]; nlinarith
        | succ m' =>
          rw [hm0] at hIH'
          have hpos : (0 : ℤ) < (m' + 1 : ℤ) := by positivity
          have hIH_z : (b : ℤ) ^ 2 ≤ (m' + 1 : ℤ) * (M : ℤ) := by exact_mod_cast hIH'
          have hdiff : ((m' + 1 : ℤ) * (((m' + 1 : ℤ) + 1) * ((a : ℤ) ^ 2 + (M : ℤ)) -
              ((a : ℤ) + (b : ℤ)) ^ 2)) =
              ((m' + 1 : ℤ) * (a : ℤ) - (b : ℤ)) ^ 2 +
              ((m' + 1 : ℤ) + 1) * ((m' + 1 : ℤ) * (M : ℤ) - (b : ℤ) ^ 2) := by ring
          have hnonneg : (0 : ℤ) ≤ (m' + 1 : ℤ) * (((m' + 1 : ℤ) + 1) * ((a : ℤ) ^ 2 + (M : ℤ)) -
              ((a : ℤ) + (b : ℤ)) ^ 2) := by
            rw [hdiff]
            nlinarith [sq_nonneg ((m' + 1 : ℤ) * (a : ℤ) - (b : ℤ))]
          have hinner : (0 : ℤ) ≤ ((m' + 1 : ℤ) + 1) * ((a : ℤ) ^ 2 + (M : ℤ)) -
              ((a : ℤ) + (b : ℤ)) ^ 2 := by nlinarith
          have hfinal : ((a : ℤ) + (b : ℤ)) ^ 2 ≤
              ((m' + 1 : ℤ) + 1) * ((a : ℤ) ^ 2 + (M : ℤ)) := by linarith
          exact_mod_cast hfinal
      rw [hScard, hk_eq]
      calc
        (a + b) ^ 2 ≤ (m0 + 1) * (a ^ 2 + M) := hquad
        _ ≤ (m0 + 1) * ∑ v ∈ S, (1 + (S.filter (fun w => H.adj v w = true)).card) := by
          have ha2 : a ^ 2 = a * a := sq a
          exact Nat.mul_le_mul_left _ (ha2 ▸ hsum_ge)
    · have hS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [hS]

/-- An upper-triangular unordered vertex pair `{i, j}` with `i < j` in `Fin n`. -/
abbrev UpperPair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- Cardinality of `UpperPair n` is `n * (n - 1) / 2`. -/
theorem card_upperPair (n : ℕ) : Fintype.card (UpperPair n) = n * (n - 1) / 2 := by
  have hbij : Fintype.card (UpperPair n) =
      ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
    rw [Fintype.card_subtype]
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hlt.ne⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
      have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
      have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
      have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
      · omega
      · exact Prod.ext h11 h22
      · omega
      · omega
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]

/-- An undirected simple graph on `Fin n` represented by its `C(n, 2)` upper-triangular edge bits. -/
abbrev UndirGraph (n : ℕ) := UpperPair n → Bool

/-- Convert an `UndirGraph n` bitvector into a `FinGraph (Fin n)`. -/
def UndirGraph.toFinGraph {n : ℕ} (G : UndirGraph n) : FinGraph (Fin n) where
  adj i j :=
    if h1 : i < j then G ⟨(i, j), h1⟩
    else if h2 : j < i then G ⟨(j, i), h2⟩
    else false
  symm i j := by
    by_cases h1 : i < j
    · have h2 : ¬ j < i := not_lt.mpr h1.le
      simp only [h1, h2, ↓reduceDIte]
    · by_cases h2 : j < i
      · simp only [h1, h2, ↓reduceDIte]
      · simp only [h1, h2, ↓reduceDIte]
  loopless i := by
    have hlt : ¬ i < i := lt_irrefl i
    simp only [hlt, ↓reduceDIte]

/-- Convert an `UndirGraph n` into a symmetric `SideInfoDigraph n`. -/
def UndirGraph.toDigraph {n : ℕ} (G : UndirGraph n) : SideInfoDigraph n :=
  SideInfoDigraph.ofFinGraph G.toFinGraph

/-- The undirected support graph of a square matrix `A ∈ 𝔽^{n × n}`: an edge `{i, j}` (`i < j`)
is present whenever `A i j ≠ 0 ∨ A j i ≠ 0`. -/
def matrixSuppGraph {n : ℕ} {𝔽 : Type*} [DecidableEq 𝔽] [Zero 𝔽]
    (A : Matrix (Fin n) (Fin n) 𝔽) : UndirGraph n :=
  fun p => decide (A p.1.1 p.1.2 ≠ 0 ∨ A p.1.2 p.1.1 ≠ 0)

/-- The set of upper-triangular edges present in `matrixSuppGraph A`. -/
def matrixSuppEdges {n : ℕ} {𝔽 : Type*} [DecidableEq 𝔽] [Zero 𝔽]
    (A : Matrix (Fin n) (Fin n) 𝔽) : Finset (UpperPair n) :=
  Finset.univ.filter fun p => matrixSuppGraph A p = true

/-- Double-counting: the sum of degrees in `G.toFinGraph` equals twice the number of upper edges. -/
theorem sum_degrees_eq_two_mul_edges {n : ℕ} (G : UndirGraph n) :
    (∑ v : Fin n, (Finset.univ.filter (fun w => G.toFinGraph.adj v w = true)).card) =
      2 * (Finset.univ.filter fun p : UpperPair n => G p = true).card := by
  let Eord : Finset (Fin n × Fin n) := Finset.univ.filter fun q => G.toFinGraph.adj q.1 q.2 = true
  have hsum : (∑ v : Fin n, (Finset.univ.filter (fun w => G.toFinGraph.adj v w = true)).card) =
      Eord.card := by
    have h1 : Eord = Finset.univ.biUnion (fun v : Fin n =>
        (Finset.univ.filter (fun w => G.toFinGraph.adj v w = true)).map
          ⟨fun w => (v, w), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨v, w⟩
      simp only [Eord, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      constructor
      · intro h; exact ⟨v, w, h, rfl⟩
      · rintro ⟨a, b, h, hEq⟩
        have ha : a = v := (Prod.mk.inj hEq).1
        have hb : b = w := (Prod.mk.inj hEq).2
        subst ha; subst hb; exact h
    rw [h1, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_map]
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hq1 hq2
      rcases hq1 with ⟨_, _, rfl⟩
      rcases hq2 with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  rw [hsum]
  let Elt : Finset (Fin n × Fin n) := Eord.filter fun q => q.1 < q.2
  let Egt : Finset (Fin n × Fin n) := Eord.filter fun q => q.2 < q.1
  have hdisj : Disjoint Elt Egt := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : Eord = Elt ∪ Egt := by
    ext ⟨i, j⟩
    simp only [Eord, Elt, Egt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hadj
      have hne : i ≠ j := by
        intro h; subst h; rw [G.toFinGraph.loopless i] at hadj; exact Bool.false_ne_true hadj
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hadj, hlt⟩
      · exact Or.inr ⟨hadj, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hcard_lt : Elt.card = (Finset.univ.filter fun p : UpperPair n => G p = true).card := by
    refine Finset.card_bij (fun q hq => ⟨q, (Finset.mem_filter.mp hq).2⟩) ?_ ?_ ?_
    · intro q hq
      have h1 := Finset.mem_filter.mp hq
      have hadj : G.toFinGraph.adj q.1 q.2 = true := (Finset.mem_filter.mp h1.1).2
      simp only [UndirGraph.toFinGraph, h1.2, ↓reduceDIte] at hadj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
    · intro q₁ _ q₂ _ heq
      exact congrArg Subtype.val heq
    · intro p hp
      have hG : G p = true := (Finset.mem_filter.mp hp).2
      refine ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, p.2⟩,
        Subtype.ext rfl⟩
      simp only [UndirGraph.toFinGraph, p.2, ↓reduceDIte]
      exact hG
  have hcard_gt : Egt.card = Elt.card := by
    refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
    · intro q hq
      have h1 := Finset.mem_filter.mp hq
      have hadj : G.toFinGraph.adj q.1 q.2 = true := (Finset.mem_filter.mp h1.1).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.toFinGraph.symm q.2 q.1).trans hadj⟩, h1.2⟩
    · intro q₁ _ q₂ _ heq
      exact Prod.ext (Prod.mk.inj heq).2 (Prod.mk.inj heq).1
    · intro q hq
      have h1 := Finset.mem_filter.mp hq
      have hadj : G.toFinGraph.adj q.1 q.2 = true := (Finset.mem_filter.mp h1.1).2
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.toFinGraph.symm q.2 q.1).trans hadj⟩, h1.2⟩,
        rfl⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_gt, hcard_lt, two_mul]

/-- Every independent set of `matrixSuppGraph A` has size at most `A.rank` whenever `A` has
all-`1` diagonal. -/
theorem matrixSuppGraph_indep_le_rank {n : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
    (A : Matrix (Fin n) (Fin n) 𝔽) (hdiag : ∀ i, A i i = 1)
    {I : Finset (Fin n)} (hI : (matrixSuppGraph A).toFinGraph.IsIndepSet I) :
    I.card ≤ A.rank := by
  let cols : I → LinearMap.range A.toLin' :=
    fun v => ⟨A.toLin' (Pi.single v.1 1), ⟨Pi.single v.1 1, rfl⟩⟩
  have hli : LinearIndependent 𝔽 cols := by
    rw [Fintype.linearIndependent_iff]
    intro g hg v
    have hval := congrArg (fun x : LinearMap.range A.toLin' => x.1 v.1) hg
    simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at hval
    have hterm : ∀ w : I, g w * (cols w).1 v.1 = if w = v then g v else 0 := by
      intro w
      have hcol : (cols w).1 v.1 = A v.1 w.1 := by
        simp [cols, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hcol]
      by_cases hwv : w = v
      · subst hwv; simp [hdiag]
      · have hne : v.1 ≠ w.1 := fun h => hwv (Subtype.ext h.symm)
        have hnotadj : (matrixSuppGraph A).toFinGraph.adj v.1 w.1 = false := hI v.1 v.2 w.1 w.2
        have hzero : A v.1 w.1 = 0 := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp only [UndirGraph.toFinGraph, hlt, ↓reduceDIte, matrixSuppGraph,
              decide_eq_false_iff_not] at hnotadj
            push Not at hnotadj
            exact hnotadj.1
          · have hnlt : ¬ v.1 < w.1 := not_lt.mpr hgt.le
            simp only [UndirGraph.toFinGraph, hnlt, hgt, ↓reduceDIte, matrixSuppGraph,
              decide_eq_false_iff_not] at hnotadj
            push Not at hnotadj
            exact hnotadj.2
        simp [hwv, hzero]
    simp_rw [hterm] at hval
    simpa using hval
  have hcard : Fintype.card I ≤ Module.finrank 𝔽 (LinearMap.range A.toLin') :=
    LinearIndependent.fintype_card_le_finrank hli
  have hcoe : Fintype.card I = I.card := Fintype.card_coe I
  rw [hcoe] at hcard
  exact hcard

/-- Turán edge lower bound for any unit-diagonal matrix `A` of rank `≤ r`:
`n * (n - r) ≤ 2 * r * |matrixSuppEdges A|`. -/
theorem matrixSuppEdges_turan_lb {n r : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
    (A : Matrix (Fin n) (Fin n) 𝔽) (hdiag : ∀ i, A i i = 1) (hr : A.rank ≤ r) :
    n * (n - r) ≤ 2 * r * (matrixSuppEdges A).card := by
  let G := matrixSuppGraph A
  have hturan := turan_subset_sq_le G.toFinGraph n Finset.univ r (by simp)
    (fun I _ hI => (matrixSuppGraph_indep_le_rank A hdiag hI).trans hr)
  have hdeg := sum_degrees_eq_two_mul_edges G
  have hsum : (∑ v : Fin n, (1 + (Finset.univ.filter (fun w => G.toFinGraph.adj v w = true)).card)) =
      n + 2 * (matrixSuppEdges A).card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin,
      mul_one]
    exact congrArg (n + ·) hdeg
  rw [Finset.card_univ, Fintype.card_fin, hsum] at hturan
  by_cases hnr : r ≤ n
  · have hmul : n * (n - r) + n * r = n ^ 2 := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hnr, sq]
    have hexp : r * (n + 2 * (matrixSuppEdges A).card) =
        n * r + 2 * r * (matrixSuppEdges A).card := by ring
    omega
  · have hz : n - r = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hnr)
    simp [hz]

/-- Every graph `G` that `A` fits contains all edges of `matrixSuppEdges A`. -/
theorem matrixSuppEdges_subset_of_fits {n : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
    {G : UndirGraph n} {A : Matrix (Fin n) (Fin n) 𝔽}
    (hfit : FitsDigraph G.toDigraph 𝔽 A) :
    ∀ p ∈ matrixSuppEdges A, G p = true := by
  intro p hp
  have hsupp : A p.1.1 p.1.2 ≠ 0 ∨ A p.1.2 p.1.1 ≠ 0 := by
    simpa [matrixSuppEdges, matrixSuppGraph] using (Finset.mem_filter.mp hp).2
  by_contra hG
  have hGfalse : G p = false := Bool.eq_false_iff.mpr hG
  have hnot1 : G.toDigraph.adj p.1.1 p.1.2 = false := by
    change G.toFinGraph.adj p.1.1 p.1.2 = false
    simp [UndirGraph.toFinGraph, p.2, hGfalse]
  have hnot2 : G.toDigraph.adj p.1.2 p.1.1 = false := by
    change G.toFinGraph.adj p.1.2 p.1.1 = false
    have hnlt : ¬ p.1.2 < p.1.1 := not_lt.mpr p.2.le
    simp [UndirGraph.toFinGraph, hnlt, p.2, hGfalse]
  rcases hsupp with h1 | h2
  · exact h1 (hfit.2 p.1.1 p.1.2 p.2.ne hnot1)
  · exact h2 (hfit.2 p.1.2 p.1.1 p.2.ne' hnot2)

/-- Counting graphs containing a prescribed edge subset `E ⊆ UpperPair n`:
`#{G : UndirGraph n | ∀ p ∈ E, G p = true} * 2 ^ |E| = 2 ^ (n * (n - 1) / 2)`. -/
theorem card_graphs_containing_edges {n : ℕ} (E : Finset (UpperPair n)) :
    (Finset.univ.filter fun G : UndirGraph n => ∀ p ∈ E, G p = true).card * 2 ^ E.card =
      2 ^ (n * (n - 1) / 2) := by
  let S := Finset.univ.filter fun G : UndirGraph n => ∀ p ∈ E, G p = true
  let compE : Finset (UpperPair n) := Finset.univ \ E
  have hbij : S.card = Fintype.card (compE → Bool) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun G _ p => G p.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro G₁ hG₁ G₂ hG₂ heq
      have h1 := (Finset.mem_filter.mp hG₁).2
      have h2 := (Finset.mem_filter.mp hG₂).2
      funext p
      by_cases hp : p ∈ E
      · rw [h1 p hp, h2 p hp]
      · have hpc : p ∈ compE := Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp⟩
        exact congrFun heq ⟨p, hpc⟩
    · intro f _
      refine ⟨fun p => if hp : p ∈ E then true else f ⟨p, Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ p, hp⟩⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp => by simp [hp]⟩
      · funext ⟨p, hp⟩
        have hnot : p ∉ E := (Finset.mem_sdiff.mp hp).2
        simp [hnot]
  rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, ← pow_add]
  have hsum : compE.card + E.card = n * (n - 1) / 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Nat.sub_add_cancel (Finset.card_le_univ E), card_upperPair]
  rw [hsum]

/-- Number of `n × n` matrices over a finite field `𝔽` of rank at most `r` is at most
`|𝔽| ^ (2 * n * r)`. -/
theorem card_matrices_rank_le {n r : ℕ} (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] :
    (Finset.univ.filter fun A : Matrix (Fin n) (Fin n) 𝔽 => A.rank ≤ r).card ≤
      (Fintype.card 𝔽) ^ (2 * n * r) := by
  let img := (Finset.univ : Finset (Matrix (Fin n) (Fin r) 𝔽 × Matrix (Fin r) (Fin n) 𝔽)).image
    (fun p => p.1 * p.2)
  have hsub : (Finset.univ.filter fun A : Matrix (Fin n) (Fin n) 𝔽 => A.rank ≤ r) ⊆ img := by
    intro A hA
    obtain ⟨W, G, hWG⟩ := matrix_factor_of_rank_le A (Finset.mem_filter.mp hA).2
    exact Finset.mem_image.mpr ⟨(W, G), Finset.mem_univ _, hWG.symm⟩
  calc
    (Finset.univ.filter fun A : Matrix (Fin n) (Fin n) 𝔽 => A.rank ≤ r).card
        ≤ img.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Matrix (Fin n) (Fin r) 𝔽 × Matrix (Fin r) (Fin n) 𝔽)).card :=
      Finset.card_image_le
    _ = (Fintype.card 𝔽) ^ (2 * n * r) := by
      rw [Finset.card_univ, Fintype.card_prod]
      have h1 : Fintype.card (Matrix (Fin n) (Fin r) 𝔽) = (Fintype.card 𝔽) ^ (n * r) := by
        calc
          Fintype.card (Matrix (Fin n) (Fin r) 𝔽) = Fintype.card (Fin n × Fin r → 𝔽) :=
            Fintype.card_congr (Equiv.curry (Fin n) (Fin r) 𝔽).symm
          _ = (Fintype.card 𝔽) ^ (n * r) := by simp [Fintype.card_prod]
      have h2 : Fintype.card (Matrix (Fin r) (Fin n) 𝔽) = (Fintype.card 𝔽) ^ (n * r) := by
        calc
          Fintype.card (Matrix (Fin r) (Fin n) 𝔽) = Fintype.card (Fin r × Fin n → 𝔽) :=
            Fintype.card_congr (Equiv.curry (Fin r) (Fin n) 𝔽).symm
          _ = (Fintype.card 𝔽) ^ (n * r) := by
            simp [Fintype.card_prod, mul_comm]
      rw [h1, h2, ← pow_add]
      congr 1
      ring

/-- **Haviv–Langberg (2012) Random-Graph Minrank Counting Bound
(`havivLangberg12_minRank_le_card_bound`):**
For every `n`, every `r`, and every finite field `𝔽` of order `q = |𝔽|`, the number of
`n`-vertex undirected graphs with `minRank G 𝔽 ≤ r` satisfies
`#{G : minRank G 𝔽 ≤ r} * 2 ^ (n * (n - r) / (2 * r)) ≤ q ^ (2 * n * r) * 2 ^ (n * (n - 1) / 2)`. -/
theorem havivLangberg12_minRank_le_card_bound {n r : ℕ}
    (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
    [DecidablePred (fun G : UndirGraph n => minRank G.toDigraph 𝔽 ≤ r)] :
    (Finset.univ.filter fun G : UndirGraph n => minRank G.toDigraph 𝔽 ≤ r).card *
      2 ^ (n * (n - r) / (2 * r)) ≤
      (Fintype.card 𝔽) ^ (2 * n * r) * 2 ^ (n * (n - 1) / 2) := by
  let GoodG := Finset.univ.filter fun G : UndirGraph n => minRank G.toDigraph 𝔽 ≤ r
  let GoodA := Finset.univ.filter fun A : Matrix (Fin n) (Fin n) 𝔽 =>
    (∀ i, A i i = 1) ∧ A.rank ≤ r
  let FitsSet (A : Matrix (Fin n) (Fin n) 𝔽) : Finset (UndirGraph n) :=
    Finset.univ.filter fun G : UndirGraph n => ∀ p ∈ matrixSuppEdges A, G p = true
  have hcover : GoodG ⊆ GoodA.biUnion FitsSet := by
    intro G hG
    have hle : minRank G.toDigraph 𝔽 ≤ r := (Finset.mem_filter.mp hG).2
    obtain ⟨A, hfit, hrank⟩ := exists_fits_minRank G.toDigraph 𝔽
    have hAr : A.rank ≤ r := hrank.trans hle
    exact Finset.mem_biUnion.mpr
      ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfit.1, hAr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, matrixSuppEdges_subset_of_fits hfit⟩⟩
  have hpow_le : ∀ A ∈ GoodA,
      (FitsSet A).card * 2 ^ (n * (n - r) / (2 * r)) ≤ 2 ^ (n * (n - 1) / 2) := by
    intro A hA
    rcases (Finset.mem_filter.mp hA).2 with ⟨hdiag, hAr⟩
    have hturan := matrixSuppEdges_turan_lb A hdiag hAr
    have hdiv : n * (n - r) / (2 * r) ≤ (matrixSuppEdges A).card := by
      exact Nat.div_le_of_le_mul (by linarith)
    calc
      (FitsSet A).card * 2 ^ (n * (n - r) / (2 * r))
          ≤ (FitsSet A).card * 2 ^ (matrixSuppEdges A).card :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hdiv)
      _ = 2 ^ (n * (n - 1) / 2) := card_graphs_containing_edges (matrixSuppEdges A)
  have hGoodA_le : GoodA.card ≤ (Fintype.card 𝔽) ^ (2 * n * r) := by
    calc
      GoodA.card ≤ (Finset.univ.filter fun A : Matrix (Fin n) (Fin n) 𝔽 => A.rank ≤ r).card :=
        Finset.card_le_card fun A hA =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA).2.2⟩
      _ ≤ (Fintype.card 𝔽) ^ (2 * n * r) := card_matrices_rank_le 𝔽
  calc
    GoodG.card * 2 ^ (n * (n - r) / (2 * r))
        ≤ (GoodA.biUnion FitsSet).card * 2 ^ (n * (n - r) / (2 * r)) :=
      Nat.mul_le_mul_right _ (Finset.card_le_card hcover)
    _ ≤ (∑ A ∈ GoodA, (FitsSet A).card) * 2 ^ (n * (n - r) / (2 * r)) :=
      Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ A ∈ GoodA, (FitsSet A).card * 2 ^ (n * (n - r) / (2 * r)) := Finset.sum_mul _ _ _
    _ ≤ ∑ _A ∈ GoodA, 2 ^ (n * (n - 1) / 2) := Finset.sum_le_sum hpow_le
    _ = GoodA.card * 2 ^ (n * (n - 1) / 2) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (Fintype.card 𝔽) ^ (2 * n * r) * 2 ^ (n * (n - 1) / 2) :=
      Nat.mul_le_mul_right _ hGoodA_le

/-- **Haviv–Langberg (2012) Unconditional Existence of High-Minrank Graphs
(`havivLangberg12_exists_high_minRank`):**
Whenever `|𝔽| ^ (2 * n * r) < 2 ^ (n * (n - r) / (2 * r))` (which holds for `r = o(√(n / log |𝔽|))`),
there exists an `n`-vertex undirected graph `G` with `r < minRank G.toDigraph 𝔽`. -/
theorem havivLangberg12_exists_high_minRank {n r : ℕ}
    (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]
    (hthresh : (Fintype.card 𝔽) ^ (2 * n * r) < 2 ^ (n * (n - r) / (2 * r))) :
    ∃ G : UndirGraph n, r < minRank G.toDigraph 𝔽 := by
  classical
  have hbound := havivLangberg12_minRank_le_card_bound (n := n) (r := r) 𝔽
  have htot : Fintype.card (UndirGraph n) = 2 ^ (n * (n - 1) / 2) := by
    simp [UndirGraph, card_upperPair]
  have hlt : (Finset.univ.filter fun G : UndirGraph n => minRank G.toDigraph 𝔽 ≤ r).card <
      Fintype.card (UndirGraph n) := by
    by_contra hge
    push Not at hge
    rw [htot] at hge
    have hmul : 2 ^ (n * (n - 1) / 2) * 2 ^ (n * (n - r) / (2 * r)) ≤
        (Fintype.card 𝔽) ^ (2 * n * r) * 2 ^ (n * (n - 1) / 2) :=
      (Nat.mul_le_mul_right _ hge).trans hbound
    have hpos : 0 < 2 ^ (n * (n - 1) / 2) := Nat.pow_pos (by decide)
    have hle : 2 ^ (n * (n - r) / (2 * r)) ≤ (Fintype.card 𝔽) ^ (2 * n * r) :=
      Nat.le_of_mul_le_mul_left (by simpa [mul_comm] using hmul) hpos
    omega
  have hne : ((Finset.univ : Finset (UndirGraph n)) \
      Finset.univ.filter (fun G : UndirGraph n => minRank G.toDigraph 𝔽 ≤ r)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (UndirGraph n)) ⊆
        Finset.univ.filter (fun G : UndirGraph n => minRank G.toDigraph 𝔽 ≤ r) :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hge := Finset.card_le_card hsub
    rw [Finset.card_univ] at hge
    omega
  obtain ⟨G, hG⟩ := hne
  have hnot : ¬ minRank G.toDigraph 𝔽 ≤ r := by
    simpa using (Finset.mem_sdiff.mp hG).2
  exact ⟨G, Nat.lt_of_not_ge hnot⟩

/-- Concrete instantiation of `havivLangberg12_exists_high_minRank` over `𝔽₂`:
for `n = 20, r = 2` (`2 ^ 80 < 2 ^ 90`), there exists a `20`-vertex graph with
`minRank G (ZMod 2) ≥ 3` (and in general for `n = 18 * r²`, `minRank > r` over `𝔽₂`). -/
theorem havivLangberg12_concrete_f2_high_minRank :
    (∃ G : UndirGraph 20, 2 < minRank G.toDigraph (ZMod 2)) ∧
    ∀ r : ℕ, 1 ≤ r → ∃ G : UndirGraph (18 * r ^ 2), r < minRank G.toDigraph (ZMod 2) := by
  constructor
  · refine havivLangberg12_exists_high_minRank (n := 20) (r := 2) (ZMod 2) ?_
    rw [ZMod.card]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  · intro r hr
    refine havivLangberg12_exists_high_minRank (n := 18 * r ^ 2) (r := r) (ZMod 2) ?_
    rw [ZMod.card]
    apply Nat.pow_lt_pow_right (by decide)
    have hsub : 18 * r ^ 2 - r = r * (18 * r - 1) := by
      have : 18 * r ^ 2 = r * (18 * r) := by ring
      rw [this, Nat.mul_sub_left_distrib, mul_one]
    have hlt : 2 * (18 * r ^ 2) * r < 18 * r ^ 2 * (18 * r ^ 2 - r) / (2 * r) := by
      have hnum : (2 * (18 * r ^ 2) * r + 1) * (2 * r) ≤ 18 * r ^ 2 * (18 * r ^ 2 - r) := by
        rw [hsub]
        have h17 : 17 * r ≤ 18 * r - 1 := by omega
        calc
          (2 * (18 * r ^ 2) * r + 1) * (2 * r)
              = 72 * r ^ 4 + 2 * r := by ring
          _ ≤ 18 * r ^ 2 * (r * (17 * r)) := by
              have hr2 : 1 ≤ r ^ 2 := one_le_pow₀ hr
              have hr3 : r ≤ r ^ 4 := by nlinarith
              nlinarith
          _ ≤ 18 * r ^ 2 * (r * (18 * r - 1)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h17)
      exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le (by omega)).mpr hnum)
    exact hlt

end HavivLangbergCounting

/-! ## Section 5: `Körner–Marton '79` Modulo-2 Sum Compression (`DSBS(p)`) -/

section KornerMartonMod2Sum

/-- The Doubly Symmetric Binary Source `DSBS(p)` on `Bool × Bool`:
`P(0, 0) = P(1, 1) = (1 - p) / 2` and `P(0, 1) = P(1, 0) = p / 2`. -/
noncomputable def dsbsDist (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinDist (Bool × Bool) where
  prob xy := if xy.1 == xy.2 then (1 - p) / 2 else p / 2
  nonneg xy := by
    cases xy.1 <;> cases xy.2 <;> simp <;> linarith
  sum_one := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num
    ring

/-- Both marginals of `DSBS(p)` are uniform (`1 / 2`), so `H(X) = H(Y) = 1`. -/
theorem dsbs_marginals_uniform (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ x : Bool, ∑ y : Bool, (dsbsDist p hp0 hp1).prob (x, y) = 1 / 2) ∧
    (∀ y : Bool, ∑ x : Bool, (dsbsDist p hp0 hp1).prob (x, y) = 1 / 2) := by
  constructor <;> intro b <;> cases b <;> simp [dsbsDist] <;> ring

/-- The modulo-2 sum `Z = X ⊕ Y` under `DSBS(p)` has distribution `Bernoulli(p)` and entropy
`H(X ⊕ Y) = h₂(p)`. -/
theorem dsbs_xor_marginal_and_entropy (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ xy : Bool × Bool, if xor xy.1 xy.2 = true then (dsbsDist p hp0 hp1).prob xy else 0) = p ∧
    (∑ xy : Bool × Bool, if xor xy.1 xy.2 = false then (dsbsDist p hp0 hp1).prob xy else 0) =
      1 - p ∧
    shannonEntropy
      ⟨fun b : Bool => ∑ xy : Bool × Bool,
        if xor xy.1 xy.2 = b then (dsbsDist p hp0 hp1).prob xy else 0,
       fun b => Finset.sum_nonneg fun xy _ => by
         split_ifs
         · exact (dsbsDist p hp0 hp1).nonneg xy
         · exact le_rfl,
       by
         simp only [Fintype.sum_bool, Fintype.sum_prod_type, dsbsDist]
         norm_num⟩ = binaryEntropy p := by
  have ht : (∑ xy : Bool × Bool,
      if xor xy.1 xy.2 = true then (dsbsDist p hp0 hp1).prob xy else 0) = p := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, dsbsDist]
    norm_num
  have hf : (∑ xy : Bool × Bool,
      if xor xy.1 xy.2 = false then (dsbsDist p hp0 hp1).prob xy else 0) = 1 - p := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, dsbsDist]
    norm_num
  refine ⟨ht, hf, ?_⟩
  rw [shannonEntropy, Fintype.sum_bool]
  dsimp only
  rw [ht, hf, binaryEntropy]
  ring

/-- Joint Shannon entropy of `DSBS(p)` equals `1 + h₂(p)`. -/
theorem dsbs_joint_entropy (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    shannonEntropy (dsbsDist p hp0 hp1) = 1 + binaryEntropy p := by
  rw [shannonEntropy, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, dsbsDist, beq_self_eq_true, ↓reduceIte, Bool.true_beq,
    Bool.false_beq, Bool.not_true, Bool.false_eq_true]
  have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one one_lt_two
  have hhalf_p : p / 2 * Real.logb 2 (p / 2) = (p * Real.logb 2 p - p) / 2 := by
    rcases eq_or_lt_of_le hp0 with rfl | hppos
    · simp
    · rw [Real.logb_div hppos.ne' (by norm_num), hlog2]
      ring
  have hhalf_q : (1 - p) / 2 * Real.logb 2 ((1 - p) / 2) =
      ((1 - p) * Real.logb 2 (1 - p) - (1 - p)) / 2 := by
    rcases eq_or_lt_of_le (sub_nonneg.mpr hp1) with hq0 | hqpos
    · have hp1' : p = 1 := by linarith
      subst hp1'; simp
    · rw [Real.logb_div hqpos.ne' (by norm_num), hlog2]
      ring
  rw [hhalf_p, hhalf_q, binaryEntropy]
  ring

/-- **Körner–Marton (1979) Finite-Block Linear Syndrome Compression
(`kornerMarton79_linear_syndrome_recovery`):**
Given a shared parity-check matrix `H : Matrix (Fin m) (Fin n) (ZMod 2)` and a syndrome decoder
`dec : (Fin m → ZMod 2) → (Fin n → ZMod 2)` that recovers every error vector `e ∈ T` from `H *ᵥ e`,
the distributed encoders `x ↦ H *ᵥ x` (`m` bits) and `y ↦ H *ᵥ y` (`m` bits) enable exact
reconstruction of `x + y` whenever `x + y ∈ T`, at total communication `2 * m` bits. -/
theorem kornerMarton79_linear_syndrome_recovery {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2))
    (dec : (Fin m → ZMod 2) → (Fin n → ZMod 2))
    (T : Set (Fin n → ZMod 2))
    (hdec : ∀ e ∈ T, dec (H *ᵥ e) = e) :
    ∀ x y : Fin n → ZMod 2, x + y ∈ T → dec (H *ᵥ x + H *ᵥ y) = x + y := by
  intro x y hxy
  rw [← Matrix.mulVec_add]
  exact hdec (x + y) hxy

/-- Strict upper bound `h₂(p) < 1` for every `p ∈ (0, 1 / 2)` (so `2 h₂(p) < 1 + h₂(p)`). -/
theorem binaryEntropy_lt_one_of_lt_half {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    binaryEntropy p < 1 := by
  have hq0 : 0 < 1 - p := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : Real.log (1 / (2 * p)) < 1 / (2 * p) - 1 :=
    Real.log_lt_sub_one_of_pos (by positivity) (by
      intro heq
      have hmul : 1 / (2 * p) * (2 * p) = 1 * (2 * p) := congrArg (· * (2 * p)) heq
      rw [one_div_mul_cancel (by positivity), one_mul] at hmul
      linarith)
  have h2 : Real.log (1 / (2 * (1 - p))) < 1 / (2 * (1 - p)) - 1 :=
    Real.log_lt_sub_one_of_pos (by positivity) (by
      intro heq
      have hmul : 1 / (2 * (1 - p)) * (2 * (1 - p)) = 1 * (2 * (1 - p)) :=
        congrArg (· * (2 * (1 - p))) heq
      rw [one_div_mul_cancel (by positivity), one_mul] at hmul
      linarith)
  have hsum : p * Real.log (1 / (2 * p)) + (1 - p) * Real.log (1 / (2 * (1 - p))) < 0 := by
    have hp1 : p * (1 / (2 * p) - 1) = 1 / 2 - p := by field_simp [hp0.ne']
    have hq1 : (1 - p) * (1 / (2 * (1 - p)) - 1) = 1 / 2 - (1 - p) := by
      field_simp [hq0.ne']
    nlinarith
  have hl1 : Real.log (1 / (2 * p)) = -Real.log 2 - Real.log p := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hp0.ne']
    ring
  have hl2 : Real.log (1 / (2 * (1 - p))) = -Real.log 2 - Real.log (1 - p) := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hq0.ne']
    ring
  rw [hl1, hl2] at hsum
  have hnum : -(p * Real.log p + (1 - p) * Real.log (1 - p)) < Real.log 2 := by linarith
  have hdiv : -(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2 < 1 :=
    (div_lt_one hlog2).mpr hnum
  have hbe : binaryEntropy p =
      -(p * Real.log p + (1 - p) * Real.log (1 - p)) / Real.log 2 := by
    rw [binaryEntropy, Real.logb, Real.logb]
    field_simp [hlog2.ne']
  rw [hbe]
  exact hdiv

/-- **Körner–Marton (1979) Strict Modulo-2 Sum Compression Advantage
(`kornerMarton79_strict_advantage`):**
For every `p ∈ (0, 1 / 2)`, structured linear encoding of `X ⊕ Y` achieves sum rate
`2 h₂(p) < 1 + h₂(p) = H(X, Y)` strictly below the Slepian–Wolf full-reconstruction barrier. -/
theorem kornerMarton79_strict_advantage {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    2 * binaryEntropy p < 1 + binaryEntropy p ∧
    1 + binaryEntropy p = shannonEntropy (dsbsDist p hp0.le (by linarith)) := by
  have hlt := binaryEntropy_lt_one_of_lt_half hp0 hp_half
  exact ⟨by linarith, (dsbs_joint_entropy p hp0.le (by linarith)).symm⟩

/-- Exact formula `h₂(1 / 8) = 3 - (7 / 8) * log₂ 7`. -/
theorem binaryEntropy_one_eighth_eq :
    binaryEntropy (1 / 8 : ℝ) = 3 - (7 / 8 : ℝ) * Real.logb 2 7 := by
  have hlog2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one one_lt_two
  have hlog8 : Real.logb 2 8 = 3 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_pow, hlog2]
    norm_num
  have h1 : (1 : ℝ) - 1 / 8 = 7 / 8 := by norm_num
  have hlog18 : Real.logb 2 (1 / 8 : ℝ) = -3 := by
    rw [one_div, Real.logb_inv, hlog8]
  have hlog78 : Real.logb 2 (7 / 8 : ℝ) = Real.logb 2 7 - 3 := by
    rw [Real.logb_div (by norm_num) (by norm_num), hlog8]
  rw [binaryEntropy, h1, hlog18, hlog78]
  ring

/-- **Körner–Marton (1979) Explicit Quantitative Gap at `p = 1 / 8`
(`kornerMarton79_explicit_one_eighth_gap`):**
Using `2¹⁴ = 16384 < 16807 = 7⁵` and `7⁷ = 823543 < 1048576 = 2²⁰`, proves
`1 / 2 < h₂(1 / 8) < 11 / 20`, certifying
`2 * h₂(1 / 8) < 11 / 10 < 3 / 2 < 1 + h₂(1 / 8) = H(DSBS(1 / 8))`. -/
theorem kornerMarton79_explicit_one_eighth_gap :
    (1 / 2 : ℝ) < binaryEntropy (1 / 8 : ℝ) ∧
    binaryEntropy (1 / 8 : ℝ) < 11 / 20 ∧
    2 * binaryEntropy (1 / 8 : ℝ) < 11 / 10 ∧
    (3 / 2 : ℝ) < 1 + binaryEntropy (1 / 8 : ℝ) ∧
    2 * binaryEntropy (1 / 8 : ℝ) < 1 + binaryEntropy (1 / 8 : ℝ) ∧
    shannonEntropy (dsbsDist (1 / 8 : ℝ) (by norm_num) (by norm_num)) =
      1 + binaryEntropy (1 / 8 : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlb_log7 : (14 / 5 : ℝ) < Real.logb 2 7 := by
    have hpow : (2 : ℝ) ^ (14 : ℕ) < (7 : ℝ) ^ (5 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [Real.logb, div_lt_div_iff₀ (by norm_num) hlog2]
    norm_num at hlog ⊢
    linarith
  have hub_log7 : Real.logb 2 7 < (20 / 7 : ℝ) := by
    have hpow : (7 : ℝ) ^ (7 : ℕ) < (2 : ℝ) ^ (20 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    rw [Real.logb, div_lt_div_iff₀ hlog2 (by norm_num)]
    norm_num at hlog ⊢
    linarith
  have heq := binaryEntropy_one_eighth_eq
  have hlb : (1 / 2 : ℝ) < binaryEntropy (1 / 8 : ℝ) := by linarith
  have hub : binaryEntropy (1 / 8 : ℝ) < 11 / 20 := by linarith
  have hjoint := dsbs_joint_entropy (1 / 8 : ℝ) (by norm_num) (by norm_num)
  exact ⟨hlb, hub, by linarith, by linarith, by linarith, hjoint⟩

end KornerMartonMod2Sum

end PNP.IndexCodingConfusionAndMinrankGapCore
