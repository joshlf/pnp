/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PNP.BISIndependentSetCNFCore
import PNP.BISIndependentSetWidthAndSizeLB
import PNP.BSWWidthSizeAndExpanderRes

/-!
# Beame–Impagliazzo–Sabharwal Random-Graph Extension & Restriction Core

Formalizes the local-extension properties, finite Erdős–Rényi `G(n, p)` probabilistic existence
theorems over `UGraph n := UndirEdge n → Bool`, explicit deterministic graph families, and the
partial-independent-set restriction operator underlying the Beame–Impagliazzo–Sabharwal
(*CCC 2001* / *Computational Complexity* 16(3):245–297, 2007) Resolution lower bounds:

1. **BIS `(s, t)`-Extension & `NoKIndSet` / `NoKClique` Properties (`Section 1`):**
   - Defines `NoKIndSet G k`, `NoKClique G k`, `HasIndSetExtension G s t`, and
     `HasCliqueExtension G s t`.
   - Proves exact closed-neighborhood equivalence (`hasIndSetExtension_iff_freeVerts`), complement
     duality (`hasCliqueExtension_iff_hasIndSetExtension_compl`), monotonicity, and the implication
     from bounded neighborhood sparsity (`isBISSparseGraph_implies_hasIndSetExtension`).

2. **Exact Finite Erdős–Rényi `G(n, p)` Counting & Existence over `UGraph n` (`Section 2`):**
   - Proves complement symmetry (`erProb_compl`), exact independent-set probability
     (`erProb_isIndSet_eq`), union bound for `HasIndSet` (`erProb_hasIndSet_le`), exact disjoint
     disjunction factorization (`bernoulliProb_forall_exists_disjoint`), and exact failure-probability
     bounds for `HasIndSetExtension` (`erProb_not_hasIndSetExtension_le`), `IsBISSparseGraph`
     (`erProb_not_bisSparse_le`), and edge-count Markov concentration (`erProb_edgeCount_gt_le`).
   - Proves **two unconditional finite-counting existence theorems over `UGraph n`**:
     - **Dense Ramsey `G(n, 1/2)` regime (`exists_ramsey_bis_graph_half`):** for `k = 2 ⌊log₂ n⌋ + 4`,
       both `NoKIndSet G k` and `NoKClique G k` hold simultaneously with `HasIndSetExtension G s t`
       and `HasCliqueExtension G s t` whenever `2 ^ (s - 1) * (s + t) * (Nat.log2 n + 2) ≤ n / 4`.
     - **Sparse `G(n, d/n)` BIS regime (`exists_sparse_bis_graph_erProb`):** for `d ≥ 64`,
       `Δ = 512 * d`, `n ≥ 8192 * Δ`, and `k = (4 * n * (Nat.log2 (3 * d) + 1)) / d + 2`,
       with probability `≥ 1 / 2` in `G(n, d/n)` a graph simultaneously satisfies
       `NoKIndSet G k`, `edgeCount G ≤ Δ * n`, `IsBISSparseGraph G (n / (512 * Δ)) 1 4`, and
       `HasIndSetExtension G (n / (512 * Δ) + 1) (n / 2)`.

3. **Explicit Deterministic Graph Families (`Section 3`):**
   - Proves that the disjoint clique union `cliqueUnionGraph n (k - 1)` satisfies both
     `NoKIndSet` and `HasIndSetExtension (k - 1) (n / (k - 1) - 1)`, and its complement
     `turanSimpleGraph n (k - 1)` satisfies `NoKClique` and `HasCliqueExtension`.
   - Defines modular quadratic-residue Paley-type graphs `paleyModGraph q` and verifies the
     self-complementary `5`-cycle witness `paleyModGraph 5` (`NoKIndSet 3`, `NoKClique 3`,
     `HasIndSetExtension 2 1`, `HasCliqueExtension 2 1`).

4. **BIS Partial-Assignment Restriction Method (`Section 4`):**
   - Defines `PartialISAssign G k`, `isRestrictVarMap`, `isRestrictClause`, `isRestrictCNF`, and
     `isRestrictDAGRes`, proving size- and width-nonincreasing restriction of any `DAGResProof`
     of `indSetCNF G k` and free-candidate preservation on `(s, t)`-extending graphs.

## References

- Paul Beame, Russell Impagliazzo, and Ashish Sabharwal (2007), *"The Resolution Complexity of
  Independent Sets and Vertex Covers in Random Graphs"*, *Computational Complexity*
  16(3):245–297 (`doi:10.1007/s00037-007-0230-0`; conf. *CCC 2001*,
  `doi:10.1109/ccc.2001.933872`).
- Paul Erdős (1947), *"Some remarks on the theory of graphs"*, *Bull. Amer. Math. Soc.*
  53(4):292–294 (`doi:10.1090/S0002-9904-1947-08785-1`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BISRandomGraphExtensionCore

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore hiding HasClique
open PNP.IndependentSetAndVertexCoverCNFCore
open PNP.BISIndependentSetWidthAndSizeLB
open PNP.RossmanThresholdGraphPatternCore
open PNP.BSWWidthSizeAndExpanderRes
open PNP.BISIndependentSetCNFCore

/-! ## Section 1: BIS `(s, t)`-Extension & `NoKIndSet` / `NoKClique` Properties -/

/-- `G` has no independent set of cardinality `k` (`α(G) < k`). -/
def NoKIndSet {n : Nat} (G : SimpleGraphSpec n) (k : Nat) : Prop :=
  ¬ HasIndSet G k

/-- `G` has no clique of cardinality `k` (`ω(G) < k`). -/
def NoKClique {n : Nat} (G : SimpleGraphSpec n) (k : Nat) : Prop :=
  ¬ HasClique G k

/-- Complement duality between `NoKClique G k` and `NoKIndSet (complGraph G) k`. -/
theorem noKClique_iff_noKIndSet_compl {n k : Nat} (G : SimpleGraphSpec n) :
    NoKClique G k ↔ NoKIndSet (complGraph G) k :=
  not_congr (hasClique_iff_hasIndSet_compl G)

/-- Complement duality between `NoKIndSet G k` and `NoKClique (complGraph G) k`. -/
theorem noKIndSet_iff_noKClique_compl {n k : Nat} (G : SimpleGraphSpec n) :
    NoKIndSet G k ↔ NoKClique (complGraph G) k :=
  not_congr (hasIndSet_iff_hasClique_compl G)

/-- **BIS `(s, t)`-Independent-Set Local-Extension Property (`HasIndSetExtension G s t`):**
for every independent set `S` of size `< s` and every forbidden vertex set `F` of size `≤ t`,
there exists a vertex `v ∉ S ∪ F` non-adjacent to every vertex in `S`. -/
def HasIndSetExtension {n : Nat} (G : SimpleGraphSpec n) (s t : Nat) : Prop :=
  ∀ (S F : Finset (Fin n)), IsIndSet G S → S.card < s → F.card ≤ t →
    ∃ v : Fin n, v ∉ S ∧ v ∉ F ∧ ∀ u ∈ S, G.adj u v = false

/-- **Clique `(s, t)`-Local-Extension Property (`HasCliqueExtension G s t`):**
for every clique `S` of size `< s` and every forbidden vertex set `F` of size `≤ t`, there exists
a vertex `v ∉ S ∪ F` adjacent to every vertex in `S`. -/
def HasCliqueExtension {n : Nat} (G : SimpleGraphSpec n) (s t : Nat) : Prop :=
  ∀ (S F : Finset (Fin n)), IsClique G S → S.card < s → F.card ≤ t →
    ∃ v : Fin n, v ∉ S ∧ v ∉ F ∧ ∀ u ∈ S, G.adj u v = true

/-- Exact complement duality between `HasCliqueExtension G s t` and
`HasIndSetExtension (complGraph G) s t`. -/
theorem hasCliqueExtension_iff_hasIndSetExtension_compl {n s t : Nat} (G : SimpleGraphSpec n) :
    HasCliqueExtension G s t ↔ HasIndSetExtension (complGraph G) s t := by
  constructor
  · intro h S F hI hS hF
    obtain ⟨v, hvS, hvF, hadj⟩ := h S F ((isClique_iff_isIndSet_compl G S).mpr hI) hS hF
    refine ⟨v, hvS, hvF, fun u hu => ?_⟩
    have hne : u ≠ v := fun heq => hvS (heq ▸ hu)
    simp [complGraph, hne, hadj u hu]
  · intro h S F hC hS hF
    obtain ⟨v, hvS, hvF, hadj⟩ := h S F ((isClique_iff_isIndSet_compl G S).mp hC) hS hF
    refine ⟨v, hvS, hvF, fun u hu => ?_⟩
    have hne : u ≠ v := fun heq => hvS (heq ▸ hu)
    have h0 := hadj u hu
    simp [complGraph, hne] at h0
    exact h0

/-- Exact closed-neighborhood characterization of `HasIndSetExtension G s t`:
every independent set `S` of size `< s` leaves at least `t + 1` vertices outside
`closedNbrs G S`. -/
theorem hasIndSetExtension_iff_freeVerts {n s t : Nat} (G : SimpleGraphSpec n) :
    HasIndSetExtension G s t ↔
      ∀ S : Finset (Fin n), IsIndSet G S → S.card < s →
        t + 1 ≤ (Finset.univ \ closedNbrs G S).card := by
  constructor
  · intro h S hI hS
    by_contra hlt
    have hle : (Finset.univ \ closedNbrs G S).card ≤ t := by omega
    obtain ⟨v, hvS, hvF, hadj⟩ := h S (Finset.univ \ closedNbrs G S) hI hS hle
    apply hvF
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ v, ?_⟩
    intro hcl
    rcases (mem_closedNbrs_iff G S v).mp hcl with hvIn | ⟨u, huS, huv⟩
    · exact hvS hvIn
    · have hf := hadj u huS
      rw [huv] at hf
      cases hf
  · intro h S F hI hS hF
    have hcard := h S hI hS
    have hne : ((Finset.univ \ closedNbrs G S) \ F).Nonempty := by
      rw [← Finset.card_pos]
      have hsdiff := Finset.card_sdiff_add_card_inter (Finset.univ \ closedNbrs G S) F
      have hinter : ((Finset.univ \ closedNbrs G S) ∩ F).card ≤ F.card :=
        Finset.card_le_card Finset.inter_subset_right
      omega
    obtain ⟨v, hv⟩ := hne
    rw [Finset.mem_sdiff, Finset.mem_sdiff] at hv
    refine ⟨v, ?_, hv.2, ?_⟩
    · intro hvS
      exact hv.1.2 ((mem_closedNbrs_iff G S v).mpr (Or.inl hvS))
    · intro u huS
      cases hadj : G.adj u v with
      | false => rfl
      | true =>
          exact False.elim (hv.1.2 ((mem_closedNbrs_iff G S v).mpr (Or.inr ⟨u, huS, hadj⟩)))

/-- Monotonicity of `HasIndSetExtension` in both parameters `(s, t)`. -/
theorem hasIndSetExtension_mono {n s₁ s₂ t₁ t₂ : Nat} {G : SimpleGraphSpec n}
    (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂) (h : HasIndSetExtension G s₂ t₂) :
    HasIndSetExtension G s₁ t₁ :=
  fun S F hI hS hF => h S F hI (lt_of_lt_of_le hS hs) (le_trans hF ht)

/-- Bounded BIS neighborhood sparsity (`IsBISSparseGraph G r a b`) implies
`HasIndSetExtension G (r + 1) t` whenever `b * (t + 1) ≤ (b - a) * n`. -/
theorem isBISSparseGraph_implies_hasIndSetExtension {n r a b t : Nat} {G : SimpleGraphSpec n}
    (hb : 0 < b) (hsp : IsBISSparseGraph G r a b) (ht : b * (t + 1) ≤ (b - a) * n) :
    HasIndSetExtension G (r + 1) t := by
  rw [hasIndSetExtension_iff_freeVerts]
  intro S _ hS
  have hnbr : b * (closedNbrs G S).card ≤ a * n := hsp S (by omega)
  have hfree : (Finset.univ \ closedNbrs G S).card = n - (closedNbrs G S).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hle_n : (closedNbrs G S).card ≤ n := by
    calc (closedNbrs G S).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  have hmul : b * (t + 1) ≤ b * (n - (closedNbrs G S).card) := by
    have h1 : b * (n - (closedNbrs G S).card) = b * n - b * (closedNbrs G S).card :=
      Nat.mul_sub_left_distrib b n (closedNbrs G S).card
    have h2 : (b - a) * n = b * n - a * n := Nat.sub_mul b a n
    omega
  rw [hfree]
  exact Nat.le_of_mul_le_mul_left hmul hb

/-! ## Section 2: Exact Finite Erdős–Rényi `G(n, p)` Counting & Existence over `UGraph n` -/

/-- Exact complement symmetry of `bernoulliProb`: flipping every coordinate maps `p` to `1 - p`. -/
theorem bernoulliProb_compl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (E : (ι → Bool) → Prop) :
    bernoulliProb p (fun x => E (fun i => !(x i))) = bernoulliProb (1 - p) E := by
  classical
  let φ : (ι → Bool) ≃ (ι → Bool) :=
    { toFun := fun x i => !(x i)
      invFun := fun x i => !(x i)
      left_inv := fun x => by funext i; simp
      right_inv := fun x => by funext i; simp }
  unfold bernoulliProb
  rw [← Equiv.sum_comp φ]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hwt : bernoulliWeight p (φ x) = bernoulliWeight (1 - p) x := by
    unfold bernoulliWeight
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hxi : x i <;> simp [φ, hxi]
  have hφ : (fun i => !φ x i) = x := by funext i; simp [φ]
  simp only [hφ, hwt]

/-- Exact complement symmetry of `erProb`: `G(n, p)` complement equals `G(n, 1 - p)`. -/
theorem erProb_compl (n : Nat) (p : ℝ) (E : UGraph n → Prop) :
    erProb n p (fun G => E (uGraphCompl G)) = erProb n (1 - p) E :=
  bernoulliProb_compl p E

/-- Exact probability in `G(n, p)` that a fixed vertex subset `S` is an independent set:
`Pr_{G ~ G(n, p)}[IsIndSet G S] = (1 - p) ^ C(|S|, 2)`. -/
theorem erProb_isIndSet_eq {n : Nat} (p : ℝ) (S : Finset (Fin n)) :
    erProb n p (fun G => IsIndSet (uGraphToSimple G) S) = (1 - p) ^ (S.card.choose 2) := by
  have heq : (fun G : UGraph n => IsIndSet (uGraphToSimple G) S) =
      (fun G : UGraph n => containsEdges (cliqueEdges S) (uGraphCompl G)) := by
    funext G
    apply propext
    constructor
    · intro hI e he
      have he' := Finset.mem_filter.mp he
      have hne : e.val.1 ≠ e.val.2 := Fin.ne_of_lt e.property
      have hf := hI e.val.1 he'.2.1 e.val.2 he'.2.2
      rw [uGraphToSimple_adj_iff G hne] at hf
      have hmk : mkUndirEdge e.val.1 e.val.2 hne = e := by
        apply Subtype.ext; simp [mkUndirEdge, e.property]
      rw [hmk] at hf
      simp [uGraphCompl, hf]
    · intro hC u hu v hv
      by_cases huv : u = v
      · subst huv; simp [uGraphToSimple]
      · rw [uGraphToSimple_adj_iff G huv]
        have hmem : mkUndirEdge u v huv ∈ cliqueEdges S := by
          simp only [cliqueEdges, Finset.mem_filter, Finset.mem_univ, true_and, mkUndirEdge]
          split_ifs <;> exact ⟨‹_›, ‹_›⟩
        have ht := hC (mkUndirEdge u v huv) hmem
        simp [uGraphCompl] at ht
        exact ht
  rw [heq, erProb_compl, erProb_containsEdges, card_cliqueEdges]

/-- First-moment union bound for `HasIndSet` in `G(n, p)`:
`Pr_{G ~ G(n, p)}[HasIndSet G k] ≤ C(n, k) * (1 - p) ^ C(k, 2)`. -/
theorem erProb_hasIndSet_le {n k : Nat} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    erProb n p (fun G => HasIndSet (uGraphToSimple G) k) ≤
      (n.choose k : ℝ) * (1 - p) ^ (k.choose 2) := by
  classical
  let slices : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  have himp : ∀ G : UGraph n, HasIndSet (uGraphToSimple G) k →
      ∃ S ∈ slices, IsIndSet (uGraphToSimple G) S := by
    intro G ⟨S, hcard, hI⟩
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hcard⟩, hI⟩
  calc erProb n p (fun G => HasIndSet (uGraphToSimple G) k)
      ≤ erProb n p (fun G => ∃ S ∈ slices, IsIndSet (uGraphToSimple G) S) :=
        bernoulliProb_mono hp0 hp1 himp
    _ ≤ ∑ S ∈ slices, erProb n p (fun G => IsIndSet (uGraphToSimple G) S) :=
        bernoulliProb_exists_le hp0 hp1 slices _
    _ = ∑ _S ∈ slices, (1 - p) ^ (k.choose 2) := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [erProb_isIndSet_eq, (Finset.mem_powersetCard.mp hS).2]
    _ = (n.choose k : ℝ) * (1 - p) ^ (k.choose 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin]

/-- Exact probability that at least one coordinate in `A` is `true` equals `1 - (1 - p) ^ |A|`. -/
theorem bernoulliProb_exists_true {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (A : Finset ι) :
    bernoulliProb p (fun x : ι → Bool => ∃ i ∈ A, x i = true) = 1 - (1 - p) ^ A.card := by
  have hnot : (fun x : ι → Bool => ∃ i ∈ A, x i = true) =
      (fun x : ι → Bool => ¬ (∀ i ∈ A, x i = false)) := by
    funext x
    apply propext
    constructor
    · rintro ⟨i, hi, hxt⟩ hall
      have := hall i hi; rw [hxt] at this; cases this
    · intro h
      by_contra hnone
      push Not at hnone
      exact h (fun i hi => Bool.eq_false_iff.mpr (hnone i hi))
  rw [hnot, bernoulliProb_not]
  have hfalse : bernoulliProb p (fun x : ι → Bool => ∀ i ∈ A, x i = false) =
      (1 - p) ^ A.card := by
    have heq : (fun x : ι → Bool => ∀ i ∈ A, x i = false) =
        (fun x : ι → Bool => (fun y : ι → Bool => ∀ i ∈ A, y i = true) (fun i => !(x i))) := by
      funext x; apply propext
      exact ⟨fun h i hi => by simp [h i hi],
        fun h i hi => by have := h i hi; cases hxi : x i <;> simp_all⟩
    rw [heq, bernoulliProb_compl p (fun y => ∀ i ∈ A, y i = true), bernoulliProb_contains]
  rw [hfalse]

/-- Exact product factorization over pairwise disjoint coordinate blocks:
if `B a` are pairwise disjoint across `a ∈ W`, then
`Pr[∀ a ∈ W, ∃ i ∈ B a, x i = true] = ∏ a ∈ W, (1 - (1 - p) ^ |B a|)`. -/
theorem bernoulliProb_forall_exists_disjoint {ι α : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (p : ℝ) (W : Finset α) (B : α → Finset ι)
    (hdisj : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → Disjoint (B a) (B b)) :
    bernoulliProb p (fun x : ι → Bool => ∀ a ∈ W, ∃ i ∈ B a, x i = true) =
      ∏ a ∈ W, (1 - (1 - p) ^ (B a).card) := by
  classical
  induction W using Finset.induction_on with
  | empty =>
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.prod_empty]
      exact bernoulliProb_true p
  | insert a s ha ih =>
      have hdisj_s : ∀ b ∈ s, ∀ c ∈ s, b ≠ c → Disjoint (B b) (B c) :=
        fun b hb c hc hbc => hdisj b (Finset.mem_insert_of_mem hb) c
          (Finset.mem_insert_of_mem hc) hbc
      have hdisj_a : ∀ b ∈ s, Disjoint (B a) (B b) :=
        fun b hb => hdisj a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
          (fun heq => ha (heq ▸ hb))
      let e : ι ≃ { i : ι // i ∈ B a } ⊕ { i : ι // i ∉ B a } :=
        (Equiv.sumCompl (· ∈ B a)).symm
      rw [bernoulliProb_sum_equiv e p]
      have hinner : ∀ x₁ : { i : ι // i ∈ B a } → Bool,
          bernoulliProb p (fun x₂ : { i : ι // i ∉ B a } → Bool =>
            ∀ b ∈ insert a s, ∃ i ∈ B b, Sum.elim x₁ x₂ (e i) = true) =
          (if (∃ j : { i : ι // i ∈ B a }, x₁ j = true) then 1 else 0) *
            bernoulliProb p (fun x₂ : { i : ι // i ∉ B a } → Bool =>
              ∀ b ∈ s, ∃ i ∈ B b,
                (if hi : i ∈ B a then x₁ ⟨i, hi⟩ else x₂ ⟨i, hi⟩) = true) := by
        intro x₁
        have hstep : ∀ x₂ : { i : ι // i ∉ B a } → Bool,
            (∀ b ∈ insert a s, ∃ i ∈ B b, Sum.elim x₁ x₂ (e i) = true) ↔
            ((∃ j : { i : ι // i ∈ B a }, x₁ j = true) ∧
             (∀ b ∈ s, ∃ i ∈ B b,
               (if hi : i ∈ B a then x₁ ⟨i, hi⟩ else x₂ ⟨i, hi⟩) = true)) := by
          intro x₂
          have hval : ∀ i : ι, Sum.elim x₁ x₂ (e i) =
              if hi : i ∈ B a then x₁ ⟨i, hi⟩ else x₂ ⟨i, hi⟩ := by
            intro i
            by_cases hi : i ∈ B a <;> simp [e, hi]
          simp_rw [hval]
          constructor
          · intro hall
            refine ⟨?_, fun b hb => hall b (Finset.mem_insert_of_mem hb)⟩
            obtain ⟨i, hi, ht⟩ := hall a (Finset.mem_insert_self a s)
            exact ⟨⟨i, hi⟩, by simpa [hi] using ht⟩
          · rintro ⟨⟨⟨i, hi⟩, ht⟩, hrest⟩ b hb
            rcases Finset.mem_insert.mp hb with rfl | hbs
            · exact ⟨i, hi, by simpa [hi] using ht⟩
            · exact hrest b hbs
        by_cases hx1 : ∃ j : { i : ι // i ∈ B a }, x₁ j = true
        · simp only [hx1, ↓reduceIte, one_mul]
          congr 1
          funext x₂
          exact propext (by simpa [hx1] using hstep x₂)
        · simp only [hx1, ↓reduceIte, zero_mul]
          trans bernoulliProb p (fun _ : { i : ι // i ∉ B a } → Bool => False)
          · congr 1
            funext x₂
            exact propext ⟨fun h => hx1 ((hstep x₂).mp h).1, False.elim⟩
          · exact bernoulliProb_false p
      simp_rw [hinner]
      -- The inner factor is independent of `x₁` because every `i ∈ B b` (`b ∈ s`) lies outside `B a`.
      have hindep : ∀ x₁ : { i : ι // i ∈ B a } → Bool,
          bernoulliProb p (fun x₂ : { i : ι // i ∉ B a } → Bool =>
            ∀ b ∈ s, ∃ i ∈ B b,
              (if hi : i ∈ B a then x₁ ⟨i, hi⟩ else x₂ ⟨i, hi⟩) = true) =
          bernoulliProb p (fun x : ι → Bool => ∀ b ∈ s, ∃ i ∈ B b, x i = true) := by
        intro x₁
        have hrhs := bernoulliProb_sum_equiv e p
          (fun x : ι → Bool => ∀ b ∈ s, ∃ i ∈ B b, x i = true)
        have hconst : ∀ y₁ : { i : ι // i ∈ B a } → Bool,
            bernoulliProb p (fun x₂ : { i : ι // i ∉ B a } → Bool =>
              ∀ b ∈ s, ∃ i ∈ B b, Sum.elim y₁ x₂ (e i) = true) =
            bernoulliProb p (fun x₂ : { i : ι // i ∉ B a } → Bool =>
              ∀ b ∈ s, ∃ i ∈ B b,
                (if hi : i ∈ B a then x₁ ⟨i, hi⟩ else x₂ ⟨i, hi⟩) = true) := by
          intro y₁
          congr 1
          funext x₂
          exact propext (forall₂_congr fun b hb => exists_congr fun i =>
            and_congr_right fun hi => by
              have hnotA : i ∉ B a := Finset.disjoint_right.mp (hdisj_a b hb) hi
              simp [e, hnotA])
        rw [hrhs]
        simp_rw [hconst]
        rw [← Finset.sum_mul, sum_bernoulliWeight, one_mul]
      simp_rw [hindep]
      have hfactor :
          (∑ x₁ : { i : ι // i ∈ B a } → Bool,
            bernoulliWeight p x₁ *
              ((if ∃ j : { i : ι // i ∈ B a }, x₁ j = true then (1 : ℝ) else 0) *
                bernoulliProb p (fun x : ι → Bool => ∀ b ∈ s, ∃ i ∈ B b, x i = true))) =
          (∑ x₁ : { i : ι // i ∈ B a } → Bool,
            if ∃ j : { i : ι // i ∈ B a }, x₁ j = true then bernoulliWeight p x₁ else 0) *
            bernoulliProb p (fun x : ι → Bool => ∀ b ∈ s, ∃ i ∈ B b, x i = true) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        split_ifs <;> ring
      rw [hfactor, ih hdisj_s, Finset.prod_insert ha]
      congr 1
      have hhead :
          (∑ x₁ : { i : ι // i ∈ B a } → Bool,
            if ∃ j : { i : ι // i ∈ B a }, x₁ j = true then bernoulliWeight p x₁ else 0) =
          bernoulliProb p (fun x₁ : { i : ι // i ∈ B a } → Bool =>
            ∃ j ∈ (Finset.univ : Finset { i : ι // i ∈ B a }), x₁ j = true) := by
        unfold bernoulliProb
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        simp
      rw [hhead, bernoulliProb_exists_true, Finset.card_univ, Fintype.card_coe]

/-- Exact probability in `G(n, p)` that every vertex `v ∈ W` has at least one neighbor in a
disjoint vertex set `S`: equals `(1 - (1 - p) ^ |S|) ^ |W|`. -/
theorem erProb_forall_hasNbr_eq {n : Nat} (p : ℝ) (S W : Finset (Fin n)) (hdisj : Disjoint S W) :
    erProb n p (fun G => ∀ v ∈ W, ∃ u ∈ S, (uGraphToSimple G).adj u v = true) =
      (1 - (1 - p) ^ S.card) ^ W.card := by
  classical
  let B : Fin n → Finset (UndirEdge n) := fun v =>
    (Finset.univ : Finset (UndirEdge n)).filter fun e =>
      (e.val.1 = v ∧ e.val.2 ∈ S) ∨ (e.val.2 = v ∧ e.val.1 ∈ S)
  have hBcard : ∀ v ∈ W, (B v).card = S.card := by
    intro v hv
    have hvnotS : v ∉ S := Finset.disjoint_right.mp hdisj hv
    refine Finset.card_bij
      (fun e he => if e.val.1 = v then e.val.2 else e.val.1)
      ?_ ?_ ?_
    · intro e he
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · simp [h1, h2]
      · have hne : e.val.1 ≠ v := by rw [← h2]; exact Fin.ne_of_lt e.property
        simp [hne, h1]
    · intro e₁ he₁ e₂ he₂ heq
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
      apply Subtype.ext
      rcases he₁ with ⟨h11, _⟩ | ⟨h12, _⟩ <;> rcases he₂ with ⟨h21, _⟩ | ⟨h22, _⟩
      · simp only [h11, h21, ↓reduceIte] at heq
        exact Prod.ext (h11.trans h21.symm) heq
      · have hne2 : e₂.val.1 ≠ v := by rw [← h22]; exact Fin.ne_of_lt e₂.property
        simp only [h11, hne2, ↓reduceIte] at heq
        have hlt1 := e₁.property
        have hlt2 := e₂.property
        rw [h11, heq] at hlt1
        rw [h22] at hlt2
        exact False.elim (lt_asymm hlt1 hlt2)
      · have hne1 : e₁.val.1 ≠ v := by rw [← h12]; exact Fin.ne_of_lt e₁.property
        simp only [hne1, h21, ↓reduceIte] at heq
        have hlt1 := e₁.property
        have hlt2 := e₂.property
        rw [h12] at hlt1
        rw [h21, ← heq] at hlt2
        exact False.elim (lt_asymm hlt1 hlt2)
      · have hne1 : e₁.val.1 ≠ v := by rw [← h12]; exact Fin.ne_of_lt e₁.property
        have hne2 : e₂.val.1 ≠ v := by rw [← h22]; exact Fin.ne_of_lt e₂.property
        simp only [hne1, hne2, ↓reduceIte] at heq
        exact Prod.ext heq (h12.trans h22.symm)
    · intro u hu
      have huv : u ≠ v := fun h => hvnotS (h ▸ hu)
      refine ⟨mkUndirEdge u v huv, ?_, ?_⟩
      · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, mkUndirEdge]
        split_ifs
        · exact Or.inr ⟨rfl, hu⟩
        · exact Or.inl ⟨rfl, hu⟩
      · by_cases hlt : u < v
        · simp [mkUndirEdge, hlt, huv]
        · simp [mkUndirEdge, hlt]
  have hBdisj : ∀ v₁ ∈ W, ∀ v₂ ∈ W, v₁ ≠ v₂ → Disjoint (B v₁) (B v₂) := by
    intro v₁ hv₁ v₂ hv₂ hne
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
    have hv1notS : v₁ ∉ S := Finset.disjoint_right.mp hdisj hv₁
    have hv2notS : v₂ ∉ S := Finset.disjoint_right.mp hdisj hv₂
    rcases he₁ with ⟨h11, h12⟩ | ⟨h12, h11⟩ <;> rcases he₂ with ⟨h21, h22⟩ | ⟨h22, h21⟩
    · exact hne (h11.symm.trans h21)
    · exact hv1notS (h11 ▸ h21)
    · exact hv2notS (h21 ▸ h11)
    · exact hne (h12.symm.trans h22)
  have hev : (fun G : UGraph n => ∀ v ∈ W, ∃ u ∈ S, (uGraphToSimple G).adj u v = true) =
      (fun G : UGraph n => ∀ v ∈ W, ∃ e ∈ B v, G e = true) := by
    funext G
    apply propext
    refine forall₂_congr fun v hv => ?_
    have hvnotS : v ∉ S := Finset.disjoint_right.mp hdisj hv
    constructor
    · rintro ⟨u, hu, hadj⟩
      have huv : u ≠ v := fun h => hvnotS (h ▸ hu)
      rw [uGraphToSimple_adj_iff G huv] at hadj
      refine ⟨mkUndirEdge u v huv, ?_, hadj⟩
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, mkUndirEdge]
      split_ifs
      · exact Or.inr ⟨rfl, hu⟩
      · exact Or.inl ⟨rfl, hu⟩
    · rintro ⟨e, he, hGe⟩
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at he
      have hne : e.val.1 ≠ e.val.2 := Fin.ne_of_lt e.property
      have hmk : mkUndirEdge e.val.1 e.val.2 hne = e := by
        apply Subtype.ext; simp [mkUndirEdge, e.property]
      rcases he with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · refine ⟨e.val.2, h2, ?_⟩
        rw [(uGraphToSimple G).symm, ← h1, uGraphToSimple_adj_iff G hne, hmk]
        exact hGe
      · refine ⟨e.val.1, h1, ?_⟩
        rw [← h2, uGraphToSimple_adj_iff G hne, hmk]
        exact hGe
  unfold erProb
  rw [hev, bernoulliProb_forall_exists_disjoint p W B hBdisj]
  calc ∏ v ∈ W, (1 - (1 - p) ^ (B v).card)
      = ∏ _v ∈ W, (1 - (1 - p) ^ S.card) := Finset.prod_congr rfl fun v hv => by rw [hBcard v hv]
    _ = (1 - (1 - p) ^ S.card) ^ W.card := Finset.prod_const _

/-- Helper: any subset `A` of a finite set `U` with `|A| ≤ m ≤ |U|` extends to a subset `A' ⊆ U`
of exact cardinality `m`. -/
private theorem exists_superset_card {α : Type*} [DecidableEq α] {A U : Finset α} {m : Nat}
    (hAU : A ⊆ U) (hAm : A.card ≤ m) (hmU : m ≤ U.card) :
    ∃ A' : Finset α, A ⊆ A' ∧ A' ⊆ U ∧ A'.card = m := by
  have hdiff : m - A.card ≤ (U \ A).card := by
    rw [Finset.card_sdiff_of_subset hAU]; omega
  obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hdiff
  refine ⟨A ∪ D, Finset.subset_union_left,
    Finset.union_subset hAU (hDsub.trans Finset.sdiff_subset), ?_⟩
  have hdisj : Disjoint A D :=
    Finset.disjoint_of_subset_right hDsub Finset.disjoint_sdiff
  rw [Finset.card_union_of_disjoint hdisj, hDcard]
  omega

/-- Exact union-bound upper estimate for failure of `HasIndSetExtension G s t` in `G(n, p)`:
`Pr[¬ HasIndSetExtension G s t] ≤ C(n, s - 1) * C(n, t) * (1 - (1 - p) ^ (s - 1)) ^ (n - (s - 1) - t)`. -/
theorem erProb_not_hasIndSetExtension_le {n s t : Nat} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : 1 ≤ s) (hsum : s - 1 + t ≤ n) :
    erProb n p (fun G => ¬ HasIndSetExtension (uGraphToSimple G) s t) ≤
      (n.choose (s - 1) : ℝ) * (n.choose t : ℝ) *
        (1 - (1 - p) ^ (s - 1)) ^ (n - (s - 1) - t) := by
  classical
  let sPairs : Finset (Finset (Fin n) × Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard (s - 1) ×ˢ
     (Finset.univ : Finset (Fin n)).powersetCard t).filter fun q => Disjoint q.1 q.2
  have himp : ∀ G : UGraph n, ¬ HasIndSetExtension (uGraphToSimple G) s t →
      ∃ q ∈ sPairs,
        ∀ v ∈ (Finset.univ \ (q.1 ∪ q.2)), ∃ u ∈ q.1, (uGraphToSimple G).adj u v = true := by
    intro G hnot
    unfold HasIndSetExtension at hnot
    push Not at hnot
    obtain ⟨S, F, _, hSlt, hFle, hno⟩ := hnot
    obtain ⟨S', hSS', _, hS'card⟩ :=
      exists_superset_card (U := (Finset.univ : Finset (Fin n))) (m := s - 1) (Finset.subset_univ S)
        (by omega) (by simp; omega)
    have hFsub : F \ S' ⊆ Finset.univ \ S' :=
      Finset.sdiff_subset_sdiff (Finset.subset_univ F) (Finset.Subset.refl S')
    have hFcard : (F \ S').card ≤ t := le_trans (Finset.card_le_card Finset.sdiff_subset) hFle
    have hUcard : t ≤ (Finset.univ \ S').card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S'), Finset.card_univ,
        Fintype.card_fin, hS'card]
      omega
    obtain ⟨F', hFF', hF'sub, hF'card⟩ := exists_superset_card hFsub hFcard hUcard
    have hdisj : Disjoint S' F' :=
      Finset.disjoint_of_subset_right hF'sub Finset.disjoint_sdiff
    refine ⟨(S', F'), ?_, ?_⟩
    · simp only [sPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      exact ⟨⟨hS'card, hF'card⟩, hdisj⟩
    · intro v hv
      rw [Finset.mem_sdiff, Finset.mem_union] at hv
      have hvNotS : v ∉ S := fun h => hv.2 (Or.inl (hSS' h))
      have hvNotF : v ∉ F := by
        intro h
        have hvFS : v ∈ F \ S' := Finset.mem_sdiff.mpr ⟨h, fun hs' => hv.2 (Or.inl hs')⟩
        exact hv.2 (Or.inr (hFF' hvFS))
      obtain ⟨u, huS, hadj⟩ := hno v hvNotS hvNotF
      exact ⟨u, hSS' huS, Bool.eq_true_of_not_eq_false hadj⟩
  have hcard_pairs : sPairs.card ≤ n.choose (s - 1) * n.choose t := by
    calc sPairs.card
        ≤ (((Finset.univ : Finset (Fin n)).powersetCard (s - 1)) ×ˢ
           ((Finset.univ : Finset (Fin n)).powersetCard t)).card :=
          Finset.card_filter_le _ _
      _ = n.choose (s - 1) * n.choose t := by
          rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin]
  have hbase_nn : 0 ≤ (1 - (1 - p) ^ (s - 1)) ^ (n - (s - 1) - t) := by
    have h1mp : 0 ≤ 1 - p := by linarith
    have h1mp1 : 1 - p ≤ 1 := by linarith
    have hpow : (1 - p) ^ (s - 1) ≤ 1 := pow_le_one₀ h1mp h1mp1
    exact pow_nonneg (by linarith) _
  calc erProb n p (fun G => ¬ HasIndSetExtension (uGraphToSimple G) s t)
      ≤ erProb n p (fun G => ∃ q ∈ sPairs,
          ∀ v ∈ Finset.univ \ (q.1 ∪ q.2), ∃ u ∈ q.1, (uGraphToSimple G).adj u v = true) :=
        bernoulliProb_mono hp0 hp1 himp
    _ ≤ ∑ q ∈ sPairs, erProb n p (fun G =>
          ∀ v ∈ Finset.univ \ (q.1 ∪ q.2), ∃ u ∈ q.1, (uGraphToSimple G).adj u v = true) :=
        bernoulliProb_exists_le hp0 hp1 sPairs _
    _ = ∑ _q ∈ sPairs, (1 - (1 - p) ^ (s - 1)) ^ (n - (s - 1) - t) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        simp only [sPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
          Finset.subset_univ, true_and] at hq
        have hdisjW : Disjoint q.1 (Finset.univ \ (q.1 ∪ q.2)) := by
          rw [Finset.disjoint_left]
          intro u hu hv
          exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ hu)
        rw [erProb_forall_hasNbr_eq p q.1 (Finset.univ \ (q.1 ∪ q.2)) hdisjW, hq.1.1]
        congr 1
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_union_of_disjoint hq.2, hq.1.1, hq.1.2, Nat.sub_add_eq]
    _ = (sPairs.card : ℝ) * (1 - (1 - p) ^ (s - 1)) ^ (n - (s - 1) - t) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n.choose (s - 1) * n.choose t : Nat) * (1 - (1 - p) ^ (s - 1)) ^ (n - (s - 1) - t) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_pairs) hbase_nn
    _ = (n.choose (s - 1) : ℝ) * (n.choose t : ℝ) *
          (1 - (1 - p) ^ (s - 1)) ^ (n - (s - 1) - t) := by
        push_cast; ring

/-- Exact union-bound upper estimate for failure of `IsBISSparseGraph G r 1 4` in `G(n, p)`:
whenever `8 * r ≤ n`,
`Pr[¬ IsBISSparseGraph G r 1 4] ≤ C(n, r) * C(n, n / 8) * (1 - (1 - p) ^ r) ^ (n / 8)`. -/
theorem erProb_not_bisSparse_le {n r : Nat} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr : 8 * r ≤ n) :
    erProb n p (fun G => ¬ IsBISSparseGraph (uGraphToSimple G) r 1 4) ≤
      (n.choose r : ℝ) * (n.choose (n / 8) : ℝ) * (1 - (1 - p) ^ r) ^ (n / 8) := by
  classical
  let sPairs : Finset (Finset (Fin n) × Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard r ×ˢ
     (Finset.univ : Finset (Fin n)).powersetCard (n / 8)).filter fun q => Disjoint q.1 q.2
  have himp : ∀ G : UGraph n, ¬ IsBISSparseGraph (uGraphToSimple G) r 1 4 →
      ∃ q ∈ sPairs, ∀ v ∈ q.2, ∃ u ∈ q.1, (uGraphToSimple G).adj u v = true := by
    intro G hnot
    unfold IsBISSparseGraph at hnot
    push Not at hnot
    obtain ⟨I, hIle, hbig⟩ := hnot
    obtain ⟨I', hII', _, hI'card⟩ :=
      exists_superset_card (U := (Finset.univ : Finset (Fin n))) (Finset.subset_univ I)
        hIle (by simp; omega)
    have hcl_sub : closedNbrs (uGraphToSimple G) I ⊆ closedNbrs (uGraphToSimple G) I' :=
      closedNbrs_mono (uGraphToSimple G) hII'
    have hI'_sub : I' ⊆ closedNbrs (uGraphToSimple G) I' :=
      subset_closedNbrs (uGraphToSimple G) I'
    have houter_card : n / 8 ≤ (closedNbrs (uGraphToSimple G) I' \ I').card := by
      have h1 : (closedNbrs (uGraphToSimple G) I).card ≤ (closedNbrs (uGraphToSimple G) I').card :=
        Finset.card_le_card hcl_sub
      rw [Finset.card_sdiff_of_subset hI'_sub, hI'card]
      omega
    obtain ⟨W, hWsub, hWcard⟩ := Finset.exists_subset_card_eq houter_card
    have hdisj : Disjoint I' W :=
      Finset.disjoint_of_subset_right hWsub Finset.disjoint_sdiff
    refine ⟨(I', W), ?_, ?_⟩
    · simp only [sPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      exact ⟨⟨hI'card, hWcard⟩, hdisj⟩
    · intro v hv
      have hv' := Finset.mem_sdiff.mp (hWsub hv)
      rcases (mem_closedNbrs_iff (uGraphToSimple G) I' v).mp hv'.1 with hvI' | ⟨u, huI', hadj⟩
      · exact False.elim (hv'.2 hvI')
      · exact ⟨u, huI', hadj⟩
  have hcard_pairs : sPairs.card ≤ n.choose r * n.choose (n / 8) := by
    calc sPairs.card
        ≤ (((Finset.univ : Finset (Fin n)).powersetCard r) ×ˢ
           ((Finset.univ : Finset (Fin n)).powersetCard (n / 8))).card :=
          Finset.card_filter_le _ _
      _ = n.choose r * n.choose (n / 8) := by
          rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin]
  have hbase_nn : 0 ≤ (1 - (1 - p) ^ r) ^ (n / 8) := by
    have h1mp : 0 ≤ 1 - p := by linarith
    have h1mp1 : 1 - p ≤ 1 := by linarith
    exact pow_nonneg (by linarith [pow_le_one₀ h1mp h1mp1 (n := r)]) _
  calc erProb n p (fun G => ¬ IsBISSparseGraph (uGraphToSimple G) r 1 4)
      ≤ erProb n p (fun G => ∃ q ∈ sPairs,
          ∀ v ∈ q.2, ∃ u ∈ q.1, (uGraphToSimple G).adj u v = true) :=
        bernoulliProb_mono hp0 hp1 himp
    _ ≤ ∑ q ∈ sPairs, erProb n p (fun G =>
          ∀ v ∈ q.2, ∃ u ∈ q.1, (uGraphToSimple G).adj u v = true) :=
        bernoulliProb_exists_le hp0 hp1 sPairs _
    _ = ∑ _q ∈ sPairs, (1 - (1 - p) ^ r) ^ (n / 8) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        simp only [sPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
          Finset.subset_univ, true_and] at hq
        rw [erProb_forall_hasNbr_eq p q.1 q.2 hq.2, hq.1.1, hq.1.2]
    _ = (sPairs.card : ℝ) * (1 - (1 - p) ^ r) ^ (n / 8) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n.choose r * n.choose (n / 8) : Nat) * (1 - (1 - p) ^ r) ^ (n / 8) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_pairs) hbase_nn
    _ = (n.choose r : ℝ) * (n.choose (n / 8) : ℝ) * (1 - (1 - p) ^ r) ^ (n / 8) := by
        push_cast; ring

/-- Exact expected number of edges in `G(n, p)`: `E[|E(G)|] = C(n, 2) * p`. -/
theorem erExpect_edgeCount (n : Nat) (p : ℝ) :
    erExpect n p (fun G => (edgeCount (uGraphToSimple G) : ℝ)) = (n.choose 2 : ℝ) * p := by
  classical
  have hrew : (fun G : UGraph n => (edgeCount (uGraphToSimple G) : ℝ)) =
      (fun G : UGraph n => ∑ e : UndirEdge n, if G e = true then (1 : ℝ) else 0) := by
    funext G
    rw [edgeCount_uGraphToSimple]
    simp [graphEdges]
  unfold erExpect bernoulliExpect
  rw [hrew]
  have hswap :
      (∑ G : UGraph n, bernoulliWeight p G * ∑ e : UndirEdge n, if G e = true then (1 : ℝ) else 0) =
      ∑ e : UndirEdge n, ∑ G : UGraph n,
        if G e = true then bernoulliWeight p G else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun G _ => ?_
    split_ifs <;> ring
  rw [hswap]
  have heach : ∀ e : UndirEdge n,
      (∑ G : UGraph n, if G e = true then bernoulliWeight p G else 0) = p := by
    intro e
    have h1 := bernoulliProb_contains p ({e} : Finset (UndirEdge n))
    simp only [Finset.card_singleton, pow_one] at h1
    trans bernoulliProb p (fun x : UGraph n => ∀ i ∈ ({e} : Finset (UndirEdge n)), x i = true)
    · unfold bernoulliProb
      refine Finset.sum_congr rfl fun G _ => ?_
      simp
    · exact h1
  simp_rw [heach]
  rw [Finset.sum_const, Finset.card_univ, card_undirEdge, nsmul_eq_mul]

/-- Markov upper bound on `edgeCount` in `G(n, p)`:
for every `M > 0`, `Pr[edgeCount G > M] ≤ C(n, 2) * p / M`. -/
theorem erProb_edgeCount_gt_le {n : Nat} {p M : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hM : 0 < M) :
    erProb n p (fun G => M < (edgeCount (uGraphToSimple G) : ℝ)) ≤
      ((n.choose 2 : ℝ) * p) / M := by
  classical
  rw [le_div_iff₀ hM]
  have hmul :
      erProb n p (fun G => M < (edgeCount (uGraphToSimple G) : ℝ)) * M ≤
      erExpect n p (fun G => (edgeCount (uGraphToSimple G) : ℝ)) := by
    unfold erProb erExpect bernoulliProb bernoulliExpect
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun G _ => ?_
    have hw := bernoulliWeight_nonneg hp0 hp1 G
    by_cases hgt : M < (edgeCount (uGraphToSimple G) : ℝ)
    · simp only [hgt, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left (le_of_lt hgt) hw
    · simp only [hgt, ↓reduceIte, zero_mul]
      exact mul_nonneg hw (Nat.cast_nonneg _)
  rwa [erExpect_edgeCount] at hmul

/-- Elementary Bernoulli inequality: `1 - r * p ≤ (1 - p) ^ r` for `0 ≤ p ≤ 1`. -/
private theorem one_sub_mul_le_one_sub_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : Nat) :
    1 - (r : ℝ) * p ≤ (1 - p) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
      push_cast
      rw [pow_succ]
      have h1mp : 0 ≤ 1 - p := by linarith
      have hmul : (1 - (r : ℝ) * p) * (1 - p) ≤ (1 - p) ^ r * (1 - p) :=
        mul_le_mul_of_nonneg_right ih h1mp
      have hrp : 0 ≤ (r : ℝ) * p * p := by positivity
      linarith

/-- Elementary inequality `n.choose k ≤ 2 ^ n`. -/
private theorem nat_choose_le_two_pow (n k : Nat) : n.choose k ≤ 2 ^ n := by
  have hsum := Nat.sum_range_choose n
  by_cases hkn : k ≤ n
  · have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    calc n.choose k ≤ ∑ i ∈ Finset.range (n + 1), n.choose i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      _ = 2 ^ n := hsum
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

/-- Elementary inequality `n.choose k ≤ n ^ k`. -/
private theorem nat_choose_le_pow (n k : Nat) : n.choose k ≤ n ^ k := by
  have h1 : n.choose k * k.factorial ≤ n ^ k := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n k
  have hf : 1 ≤ k.factorial := Nat.factorial_pos k
  calc n.choose k = n.choose k * 1 := (Nat.mul_one _).symm
    _ ≤ n.choose k * k.factorial := Nat.mul_le_mul_left _ hf
    _ ≤ n ^ k := h1

/-- Elementary inequality `n ≤ 2 ^ (Nat.log2 n + 1)` for all `n : Nat`. -/
private theorem le_two_pow_log2_succ (n : Nat) : n ≤ 2 ^ (Nat.log2 n + 1) := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hlt : n < 2 ^ (Nat.log2 n + 1) := (Nat.log2_lt hn).mp (Nat.lt_succ_self _)
    omega

/-- Elementary inequality `s ^ s ≤ 3 ^ s * s!` for all `s : Nat`. -/
private theorem pow_self_le_three_pow_mul_fact (s : Nat) :
    s ^ s ≤ 3 ^ s * Nat.factorial s := by
  induction s with
  | zero => simp
  | succ s ih =>
      rcases Nat.eq_zero_or_pos s with rfl | hs1
      · decide
      · have h3 : (s + 1) ^ s ≤ 3 * s ^ s := by
          have hreal : (((s + 1 : Nat) : ℝ) / (s : ℝ)) ^ s ≤ 3 := by
            have hspos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
            have h1 : ((s + 1 : Nat) : ℝ) / (s : ℝ) = 1 + 1 / (s : ℝ) := by
              push_cast; field_simp
            rw [h1]
            have hexp : (1 + 1 / (s : ℝ)) ^ s ≤ Real.exp 1 := by
              have hle : 1 + 1 / (s : ℝ) ≤ Real.exp (1 / (s : ℝ)) := by
                linarith [Real.add_one_le_exp (1 / (s : ℝ))]
              calc (1 + 1 / (s : ℝ)) ^ s
                  ≤ (Real.exp (1 / (s : ℝ))) ^ s :=
                    pow_le_pow_left₀ (by positivity) hle s
                _ = Real.exp ((s : ℝ) * (1 / (s : ℝ))) := (Real.exp_nat_mul _ s).symm
                _ = Real.exp 1 := by congr 1; field_simp
            have he3 : Real.exp 1 ≤ 3 := by
              have hneg : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
                linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
              have hinv : Real.exp (-(1 / 6 : ℝ)) * Real.exp (1 / 6 : ℝ) = 1 := by
                rw [← Real.exp_add]; simp
              have h16 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
                nlinarith [Real.exp_pos (1 / 6 : ℝ)]
              have hpow : (Real.exp (1 / 6 : ℝ)) ^ 6 ≤ (6 / 5 : ℝ) ^ 6 :=
                pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h16 6
              rw [← Real.exp_nat_mul] at hpow
              norm_num at hpow
              linarith
            linarith
          have hspos : (0 : ℝ) < ((s : ℝ) ^ s) := by positivity
          have hmul : (((s + 1 : Nat) : ℝ) ^ s) ≤ 3 * ((s : ℝ) ^ s) :=
            (div_le_iff₀ hspos).mp (by rwa [div_pow] at hreal)
          exact_mod_cast hmul
        calc (s + 1) ^ (s + 1)
            = (s + 1) * (s + 1) ^ s := by rw [Nat.pow_succ, Nat.mul_comm]
          _ ≤ (s + 1) * (3 * s ^ s) := Nat.mul_le_mul_left _ h3
          _ ≤ (s + 1) * (3 * (3 ^ s * Nat.factorial s)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
          _ = 3 ^ (s + 1) * Nat.factorial (s + 1) := by
              rw [Nat.pow_succ, Nat.factorial_succ]; ring

/-- Elementary binomial upper bound `C(N, s) * s ^ s ≤ (3 * N) ^ s`. -/
private theorem choose_mul_pow_le_three_mul_pow (N s : Nat) :
    Nat.choose N s * s ^ s ≤ (3 * N) ^ s := by
  have hdesc : Nat.choose N s * Nat.factorial s ≤ N ^ s := by
    rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow N s
  calc Nat.choose N s * s ^ s
      ≤ Nat.choose N s * (3 ^ s * Nat.factorial s) :=
        Nat.mul_le_mul_left _ (pow_self_le_three_pow_mul_fact s)
    _ = 3 ^ s * (Nat.choose N s * Nat.factorial s) := by ring
    _ ≤ 3 ^ s * N ^ s := Nat.mul_le_mul_left _ hdesc
    _ = (3 * N) ^ s := (Nat.mul_pow 3 N s).symm

/-- Elementary real bound: if `erProb n p E > 0`, then `∃ G : UGraph n, E G`. -/
theorem exists_of_erProb_pos {n : Nat} {p : ℝ}
    {E : UGraph n → Prop} (hpos : 0 < erProb n p E) : ∃ G : UGraph n, E G := by
  classical
  by_contra hnone
  push Not at hnone
  have hzero : erProb n p E = 0 := by
    unfold erProb bernoulliProb
    refine Finset.sum_eq_zero fun G _ => ?_
    simp [hnone G]
  linarith

/-- **Unconditional Dense Ramsey `G(n, 1/2)` Existence Theorem (`exists_ramsey_bis_graph_half`):**
for every `n ≥ 16`, `k = 2 * Nat.log2 n + 4`, `s ≥ 2`, `t ≥ 1` satisfying
`2 ^ (s - 1) * ((s + t) * (Nat.log2 n + 2) + 4) ≤ n - (s - 1) - t` (which holds e.g. for
`s = Θ(log n)` and `t = Θ(√n)`), a uniformly random graph `G ~ G(n, 1/2)` simultaneously has
`NoKIndSet G k`, `NoKClique G k`, `HasIndSetExtension G s t`, and `HasCliqueExtension G s t`
with strictly positive probability (at least `1 / 4`), hence such a graph `G : UGraph n` exists. -/
theorem exists_ramsey_bis_graph_half {n s t : Nat} (hn : 16 ≤ n) (hs : 2 ≤ s) (_ht : 1 ≤ t)
    (hsum : s - 1 + t ≤ n)
    (hreg : 2 ^ (s - 1) * ((s + t) * (Nat.log2 n + 2) + 4) ≤ n - (s - 1) - t) :
    let k := 2 * Nat.log2 n + 4
    (1 / 4 : ℝ) ≤ erProb n (1 / 2) (fun G =>
      NoKIndSet (uGraphToSimple G) k ∧
      NoKClique (uGraphToSimple G) k ∧
      HasIndSetExtension (uGraphToSimple G) s t ∧
      HasCliqueExtension (uGraphToSimple G) s t) ∧
    ∃ G : UGraph n,
      NoKIndSet (uGraphToSimple G) k ∧
      NoKClique (uGraphToSimple G) k ∧
      HasIndSetExtension (uGraphToSimple G) s t ∧
      HasCliqueExtension (uGraphToSimple G) s t := by
  intro k
  have hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hlog_ge : 4 ≤ Nat.log2 n := by
    have h16 : 2 ^ 4 ≤ n := by omega
    exact (Nat.le_log2 (by omega)).mpr h16
  -- Bound 1: `erProb n (1/2) (HasIndSet G k) ≤ 1 / 8`.
  have hIS_le : erProb n (1 / 2) (fun G => HasIndSet (uGraphToSimple G) k) ≤ 1 / 8 := by
    have h1 := erProb_hasIndSet_le (n := n) (k := k) hp0 hp1
    have hhalf : (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
    rw [hhalf] at h1
    have hch : (n.choose k : ℝ) ≤ ((2 ^ (Nat.log2 n + 1) : Nat) : ℝ) ^ k := by
      have hnat : n.choose k ≤ (2 ^ (Nat.log2 n + 1)) ^ k :=
        le_trans (nat_choose_le_pow n k) (Nat.pow_le_pow_left (le_two_pow_log2_succ n) k)
      exact_mod_cast hnat
    have hch2 : ((2 ^ (Nat.log2 n + 1) : Nat) : ℝ) ^ k = (2 : ℝ) ^ ((Nat.log2 n + 1) * k) := by
      push_cast; rw [← pow_mul]
    have hchoose2 : (Nat.log2 n + 1) * k + 3 ≤ k.choose 2 := by
      have hkc : k.choose 2 = k * (k - 1) / 2 := Nat.choose_two_right k
      have hk_even : k = 2 * (Nat.log2 n + 2) := by dsimp only [k]; omega
      rw [hkc, hk_even]
      have hdiv : 2 * (Nat.log2 n + 2) * (2 * (Nat.log2 n + 2) - 1) / 2 =
          (Nat.log2 n + 2) * (2 * (Nat.log2 n + 2) - 1) := by
        rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
      have hsub : 2 * (Nat.log2 n + 2) - 1 = 2 * Nat.log2 n + 3 := by omega
      rw [hdiv, hsub]
      nlinarith
    have hpow_le : (2 : ℝ) ^ ((Nat.log2 n + 1) * k) * (1 / 2 : ℝ) ^ (k.choose 2) ≤ 1 / 8 := by
      have h12 : (1 / 2 : ℝ) ^ (k.choose 2) = ((2 : ℝ) ^ (k.choose 2))⁻¹ := by
        rw [one_div, inv_pow]
      rw [h12, ← div_eq_mul_inv]
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
      have h8 : (2 : ℝ) ^ ((Nat.log2 n + 1) * k) * 8 = (2 : ℝ) ^ ((Nat.log2 n + 1) * k + 3) := by
        rw [pow_add]; norm_num
      rw [h8, one_mul]
      exact pow_le_pow_right₀ (by norm_num) hchoose2
    calc erProb n (1 / 2) (fun G => HasIndSet (uGraphToSimple G) k)
        ≤ (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k.choose 2) := h1
      _ ≤ (2 : ℝ) ^ ((Nat.log2 n + 1) * k) * (1 / 2 : ℝ) ^ (k.choose 2) := by
          rw [← hch2]
          exact mul_le_mul_of_nonneg_right hch (by positivity)
      _ ≤ 1 / 8 := hpow_le
  -- Bound 2: `erProb n (1/2) (HasClique G k) ≤ 1 / 8` by complement symmetry!
  have hCL_le : erProb n (1 / 2) (fun G => HasClique (uGraphToSimple G) k) ≤ 1 / 8 := by
    have heq : (fun G : UGraph n => HasClique (uGraphToSimple G) k) =
        (fun G : UGraph n => (fun H : UGraph n => HasIndSet (uGraphToSimple H) k) (uGraphCompl G)) := by
      funext G; apply propext
      dsimp only
      rw [uGraphToSimple_compl, hasClique_iff_hasIndSet_compl]
    rw [heq, erProb_compl n (1 / 2) (fun H => HasIndSet (uGraphToSimple H) k)]
    have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rwa [hhalf]
  -- Bound 3: `erProb n (1/2) (¬ HasIndSetExtension G s t) ≤ 1 / 4`.
  have hExt_le : erProb n (1 / 2) (fun G => ¬ HasIndSetExtension (uGraphToSimple G) s t) ≤ 1 / 4 := by
    have h1 := erProb_not_hasIndSetExtension_le (n := n) (s := s) (t := t) hp0 hp1 (by omega) hsum
    have hhalf : (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
    rw [hhalf] at h1
    set m : Nat := n - (s - 1) - t
    set q : ℝ := (1 / 2 : ℝ) ^ (s - 1)
    have hq_pos : 0 < q := by positivity
    have hq_le1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hexp : (1 - q) ^ m ≤ Real.exp (-(q * (m : ℝ))) := by
      have hstep : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
      calc (1 - q) ^ m ≤ (Real.exp (-q)) ^ m := pow_le_pow_left₀ (by linarith) hstep m
        _ = Real.exp ((m : ℝ) * (-q)) := (Real.exp_nat_mul (-q) m).symm
        _ = Real.exp (-(q * (m : ℝ))) := by ring_nf
    have hchoose_le : (n.choose (s - 1) : ℝ) * (n.choose t : ℝ) ≤
        (2 : ℝ) ^ ((s + t) * (Nat.log2 n + 1)) := by
      have hnat : n.choose (s - 1) * n.choose t ≤ (2 ^ (Nat.log2 n + 1)) ^ (s + t) := by
        calc n.choose (s - 1) * n.choose t
            ≤ n ^ (s - 1) * n ^ t :=
              Nat.mul_le_mul (nat_choose_le_pow n (s - 1)) (nat_choose_le_pow n t)
          _ = n ^ (s - 1 + t) := (Nat.pow_add n (s - 1) t).symm
          _ ≤ n ^ (s + t) := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ (2 ^ (Nat.log2 n + 1)) ^ (s + t) :=
              Nat.pow_le_pow_left (le_two_pow_log2_succ n) (s + t)
      have hreal : ((n.choose (s - 1) * n.choose t : Nat) : ℝ) ≤
          (((2 ^ (Nat.log2 n + 1)) ^ (s + t) : Nat) : ℝ) := by exact_mod_cast hnat
      push_cast at hreal
      rw [← pow_mul, mul_comm (Nat.log2 n + 1) (s + t)] at hreal
      exact hreal
    -- Use `2 ^ A ≤ exp A` (since `2 ≤ exp 1`), and `q * m ≥ (s + t) * (log2 n + 2) + 4`.
    have htwo_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow_exp : (2 : ℝ) ^ ((s + t) * (Nat.log2 n + 1)) ≤
        Real.exp (((s + t) * (Nat.log2 n + 1) : Nat) : ℝ) := by
      calc (2 : ℝ) ^ ((s + t) * (Nat.log2 n + 1))
          ≤ (Real.exp 1) ^ ((s + t) * (Nat.log2 n + 1)) :=
            pow_le_pow_left₀ (by norm_num) htwo_le_e _
        _ = Real.exp ((((s + t) * (Nat.log2 n + 1) : Nat) : ℝ) * 1) := (Real.exp_nat_mul 1 _).symm
        _ = Real.exp (((s + t) * (Nat.log2 n + 1) : Nat) : ℝ) := by rw [mul_one]
    have hqm : (((s + t) * (Nat.log2 n + 2) + 4 : Nat) : ℝ) ≤ q * (m : ℝ) := by
      have hregR : ((2 ^ (s - 1) * ((s + t) * (Nat.log2 n + 2) + 4) : Nat) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast hreg
      have hqeq : q * (m : ℝ) = (m : ℝ) / (2 : ℝ) ^ (s - 1) := by
        simp [q, one_div, inv_pow, div_eq_mul_inv, mul_comm]
      rw [hqeq, le_div_iff₀ (by positivity)]
      have hregR' : (((s + t) * (Nat.log2 n + 2) + 4 : Nat) : ℝ) * (2 : ℝ) ^ (s - 1) ≤ (m : ℝ) := by
        simpa [Nat.cast_mul, Nat.cast_pow, mul_comm] using hregR
      exact hregR'
    have hdiff : (((s + t) * (Nat.log2 n + 1) : Nat) : ℝ) - q * (m : ℝ) ≤ -4 := by
      have hle1 : ((s + t) * (Nat.log2 n + 1) : Nat) + 4 ≤ (s + t) * (Nat.log2 n + 2) + 4 := by
        have := Nat.mul_le_mul_left (s + t) (show Nat.log2 n + 1 ≤ Nat.log2 n + 2 by omega)
        omega
      have hle1R : (((s + t) * (Nat.log2 n + 1) : Nat) : ℝ) + 4 ≤
          (((s + t) * (Nat.log2 n + 2) + 4 : Nat) : ℝ) := by exact_mod_cast hle1
      linarith
    have hexp_m4 : Real.exp (-4 : ℝ) ≤ 1 / 4 := by
      have h4 : (4 : ℝ) ≤ Real.exp 4 := by
        have h1 := Real.add_one_le_exp (4 : ℝ)
        linarith
      have hm : Real.exp (-4 : ℝ) = (Real.exp 4)⁻¹ := Real.exp_neg 4
      rw [hm, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h4
    calc erProb n (1 / 2) (fun G => ¬ HasIndSetExtension (uGraphToSimple G) s t)
        ≤ (n.choose (s - 1) : ℝ) * (n.choose t : ℝ) * (1 - q) ^ m := h1
      _ ≤ Real.exp (((s + t) * (Nat.log2 n + 1) : Nat) : ℝ) * Real.exp (-(q * (m : ℝ))) := by
          exact mul_le_mul (le_trans hchoose_le hpow_exp) hexp (by positivity) (le_of_lt (Real.exp_pos _))
      _ = Real.exp ((((s + t) * (Nat.log2 n + 1) : Nat) : ℝ) - q * (m : ℝ)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-4 : ℝ) := Real.exp_le_exp.mpr hdiff
      _ ≤ 1 / 4 := hexp_m4
  -- Bound 4: `erProb n (1/2) (¬ HasCliqueExtension G s t) ≤ 1 / 4` by complement symmetry!
  have hCExt_le : erProb n (1 / 2) (fun G => ¬ HasCliqueExtension (uGraphToSimple G) s t) ≤ 1 / 4 := by
    have heq : (fun G : UGraph n => ¬ HasCliqueExtension (uGraphToSimple G) s t) =
        (fun G : UGraph n => (fun H : UGraph n => ¬ HasIndSetExtension (uGraphToSimple H) s t)
          (uGraphCompl G)) := by
      funext G; apply propext
      dsimp only
      rw [uGraphToSimple_compl, hasCliqueExtension_iff_hasIndSetExtension_compl]
    rw [heq, erProb_compl n (1 / 2) (fun H => ¬ HasIndSetExtension (uGraphToSimple H) s t)]
    have hhalf : (1 - (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    rwa [hhalf]
  -- Combine all 4 events via complement + union bound: `Pr[all 4] ≥ 1 - (1/8 + 1/8 + 1/4 + 1/4) = 1/4`!
  have hprob :
      (1 / 4 : ℝ) ≤ erProb n (1 / 2) (fun G =>
        NoKIndSet (uGraphToSimple G) k ∧
        NoKClique (uGraphToSimple G) k ∧
        HasIndSetExtension (uGraphToSimple G) s t ∧
        HasCliqueExtension (uGraphToSimple G) s t) := by
    have hcomp := bernoulliProb_not (1 / 2 : ℝ) (fun G : UGraph n =>
      NoKIndSet (uGraphToSimple G) k ∧
      NoKClique (uGraphToSimple G) k ∧
      HasIndSetExtension (uGraphToSimple G) s t ∧
      HasCliqueExtension (uGraphToSimple G) s t)
    have hbad : erProb n (1 / 2) (fun G =>
        ¬ (NoKIndSet (uGraphToSimple G) k ∧
           NoKClique (uGraphToSimple G) k ∧
           HasIndSetExtension (uGraphToSimple G) s t ∧
           HasCliqueExtension (uGraphToSimple G) s t)) ≤ 3 / 4 := by
      have hsub : ∀ G : UGraph n,
          ¬ (NoKIndSet (uGraphToSimple G) k ∧
             NoKClique (uGraphToSimple G) k ∧
             HasIndSetExtension (uGraphToSimple G) s t ∧
             HasCliqueExtension (uGraphToSimple G) s t) →
          (HasIndSet (uGraphToSimple G) k ∨ HasClique (uGraphToSimple G) k) ∨
          (¬ HasIndSetExtension (uGraphToSimple G) s t ∨
           ¬ HasCliqueExtension (uGraphToSimple G) s t) := by
        intro G h
        by_contra hnone
        push Not at hnone
        exact h ⟨hnone.1.1, hnone.1.2, hnone.2.1, hnone.2.2⟩
      calc erProb n (1 / 2) _
          ≤ erProb n (1 / 2) (fun G =>
              (HasIndSet (uGraphToSimple G) k ∨ HasClique (uGraphToSimple G) k) ∨
              (¬ HasIndSetExtension (uGraphToSimple G) s t ∨
               ¬ HasCliqueExtension (uGraphToSimple G) s t)) :=
            bernoulliProb_mono hp0 hp1 hsub
        _ ≤ erProb n (1 / 2) (fun G => HasIndSet (uGraphToSimple G) k ∨ HasClique (uGraphToSimple G) k) +
            erProb n (1 / 2) (fun G => ¬ HasIndSetExtension (uGraphToSimple G) s t ∨
              ¬ HasCliqueExtension (uGraphToSimple G) s t) :=
            bernoulliProb_or_le hp0 hp1 _ _
        _ ≤ (erProb n (1 / 2) (fun G => HasIndSet (uGraphToSimple G) k) +
             erProb n (1 / 2) (fun G => HasClique (uGraphToSimple G) k)) +
            (erProb n (1 / 2) (fun G => ¬ HasIndSetExtension (uGraphToSimple G) s t) +
             erProb n (1 / 2) (fun G => ¬ HasCliqueExtension (uGraphToSimple G) s t)) :=
            add_le_add (bernoulliProb_or_le hp0 hp1 _ _) (bernoulliProb_or_le hp0 hp1 _ _)
        _ ≤ (1 / 8 + 1 / 8) + (1 / 4 + 1 / 4) := by linarith
        _ = 3 / 4 := by norm_num
    unfold erProb at hbad ⊢
    linarith
  exact ⟨hprob, exists_of_erProb_pos (by linarith)⟩

/-- Helper: `1 ≤ Real.log (3 * d)` for `d ≥ 2`. -/
private theorem one_le_log_three_mul {d : Nat} (hd : 2 ≤ d) :
    (1 : ℝ) ≤ Real.log (3 * (d : ℝ)) := by
  have he4 : Real.exp 1 ≤ 4 := by
    have hneg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hinv : Real.exp (-(1 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add]; simp
    have h12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have h3d : (4 : ℝ) ≤ 3 * (d : ℝ) := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have := Real.log_le_log (Real.exp_pos 1) (le_trans he4 h3d)
  rwa [Real.log_exp] at this

/-- Helper: `Real.log (3 * d) ≤ Nat.log2 (3 * d) + 1` for `d ≥ 1`. -/
private theorem log_three_mul_le_log2_succ {d : Nat} (hd : 1 ≤ d) :
    Real.log (3 * (d : ℝ)) ≤ ((Nat.log2 (3 * d) + 1 : Nat) : ℝ) := by
  have h3d_pos : (0 : ℝ) < 3 * (d : ℝ) := by positivity
  have hle : (3 * (d : ℝ)) ≤ (2 : ℝ) ^ (Nat.log2 (3 * d) + 1) := by
    have hnat := le_two_pow_log2_succ (3 * d)
    have hreal : ((3 * d : Nat) : ℝ) ≤ ((2 ^ (Nat.log2 (3 * d) + 1) : Nat) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hreal
    exact hreal
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ (Nat.log2 (3 * d) + 1) ≤ Real.exp ((Nat.log2 (3 * d) + 1 : Nat) : ℝ) := by
    calc (2 : ℝ) ^ (Nat.log2 (3 * d) + 1)
        ≤ (Real.exp 1) ^ (Nat.log2 (3 * d) + 1) := pow_le_pow_left₀ (by norm_num) h2e _
      _ = Real.exp (((Nat.log2 (3 * d) + 1 : Nat) : ℝ) * 1) := (Real.exp_nat_mul 1 _).symm
      _ = Real.exp ((Nat.log2 (3 * d) + 1 : Nat) : ℝ) := by rw [mul_one]
  have := Real.log_le_log h3d_pos (le_trans hle hpow)
  rwa [Real.log_exp] at this

/-- Explicit sparse independence-number threshold `bisSparseK n d := (4 * n * (Nat.log2 (3 * d) + 1)) / d + 2`. -/
def bisSparseK (n d : Nat) : Nat :=
  (4 * n * (Nat.log2 (3 * d) + 1)) / d + 2

/-- Elementary window bounds for `bisSparseK n d`: `n / (512 * (512 * d)) ≤ bisSparseK n d ≤ n`. -/
private theorem bisSparseK_window {n d : Nat} (hd : 64 ≤ d) (hn : 8192 * (512 * d) ≤ n) :
    n / (512 * (512 * d)) ≤ bisSparseK n d ∧ bisSparseK n d ≤ n := by
  have hd_pos : 0 < d := by omega
  have hk_lo : n / (512 * (512 * d)) ≤ bisSparseK n d := by
    have h1 : n / (512 * (512 * d)) ≤ n / d := Nat.div_le_div_left (by omega) hd_pos
    have h2 : n / d ≤ (4 * n * (Nat.log2 (3 * d) + 1)) / d :=
      Nat.div_le_div_right (by nlinarith)
    dsimp only [bisSparseK]
    omega
  have hlog_small : 8 * (Nat.log2 (3 * d) + 1) ≤ d := by
    by_cases h86 : d < 86
    · have hlt256 : 3 * d < 2 ^ 8 := by omega
      have hlog7 : Nat.log2 (3 * d) < 8 := (Nat.log2_lt (by omega)).mpr hlt256
      omega
    · have hm8 : 8 ≤ Nat.log2 (3 * d) := (Nat.le_log2 (by omega)).mpr (by omega)
      have hlog_le : 2 ^ (Nat.log2 (3 * d)) ≤ 3 * d := Nat.log2_self_le (by omega)
      have hbound : ∀ m : Nat, 8 ≤ m → 24 * (m + 1) ≤ 2 ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
            by_cases h7 : m = 7
            · subst h7; decide
            · have ih' := ih (by omega)
              rw [Nat.pow_succ]
              omega
      have h24 := hbound (Nat.log2 (3 * d)) hm8
      omega
  have hk_hi : bisSparseK n d ≤ n := by
    set L := Nat.log2 (3 * d) + 1
    have hdiv : (4 * n * L) / d ≤ n / 2 + 1 := by
      rw [Nat.div_le_iff_le_mul_add_pred hd_pos]
      have h1 : 8 * L * (n / 2) ≤ d * (n / 2) := Nat.mul_le_mul_right (n / 2) hlog_small
      have h2 : n ≤ 2 * (n / 2) + 1 := by omega
      have h3 : 4 * n * L ≤ 4 * (2 * (n / 2) + 1) * L := by
        exact Nat.mul_le_mul_right L (Nat.mul_le_mul_left 4 h2)
      nlinarith
    dsimp only [bisSparseK]
    dsimp only [L] at hdiv
    omega
  exact ⟨hk_lo, hk_hi⟩

/-- Helper Event 1 in `G(n, d / n)`: probability of a `bisSparseK n d`-independent set is `≤ 1 / 8`. -/
private theorem erProb_hasIndSet_sparse_le {n d : Nat} (hd : 64 ≤ d) (hn : 8192 * (512 * d) ≤ n) :
    erProb n ((d : ℝ) / (n : ℝ)) (fun G => HasIndSet (uGraphToSimple G) (bisSparseK n d)) ≤ 1 / 8 := by
  set k := bisSparseK n d
  set p : ℝ := (d : ℝ) / (n : ℝ)
  have hd_pos : 0 < d := by omega
  have hn_pos : 0 < n := by omega
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]; rw [div_le_one (by positivity)]; exact_mod_cast (show d ≤ n by omega)
  have h1 := erProb_hasIndSet_le (n := n) (k := k) hp0 hp1
  have hk_ge_3 : 3 ≤ k := by
    have hdiv1 : 1 ≤ (4 * n * (Nat.log2 (3 * d) + 1)) / d :=
      (Nat.le_div_iff_mul_le hd_pos).mpr (by nlinarith)
    dsimp only [k, bisSparseK]
    omega
  have hch : (n.choose k : ℝ) ≤ ((3 * (n : ℝ)) / (k : ℝ)) ^ k := by
    have hnat := choose_mul_pow_le_three_mul_pow n k
    have hreal : (n.choose k : ℝ) * (k : ℝ) ^ k ≤ (3 * (n : ℝ)) ^ k := by
      have h' : ((n.choose k * k ^ k : Nat) : ℝ) ≤ (((3 * n) ^ k : Nat) : ℝ) := by
        exact_mod_cast hnat
      push_cast at h'
      exact h'
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact hreal
  have hnd_nat : n ≤ k * d := by
    have h4 : n ≤ 4 * n * (Nat.log2 (3 * d) + 1) := by nlinarith
    have hq := Nat.div_add_mod (4 * n * (Nat.log2 (3 * d) + 1)) d
    have hrem : (4 * n * (Nat.log2 (3 * d) + 1)) % d < d := Nat.mod_lt _ hd_pos
    dsimp only [k, bisSparseK]
    nlinarith
  have hndR : (n : ℝ) ≤ (k : ℝ) * (d : ℝ) := by exact_mod_cast hnd_nat
  have h3nk : (3 * (n : ℝ)) / (k : ℝ) ≤ 3 * (d : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hch_d : (n.choose k : ℝ) ≤ (3 * (d : ℝ)) ^ k :=
    le_trans hch (pow_le_pow_left₀ (by positivity) h3nk k)
  have hexp_is : (1 - p) ^ (k.choose 2) ≤ Real.exp (-(p * (k.choose 2 : ℝ))) := by
    have hstep : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    calc (1 - p) ^ (k.choose 2)
        ≤ (Real.exp (-p)) ^ (k.choose 2) := pow_le_pow_left₀ (by linarith) hstep _
      _ = Real.exp (((k.choose 2 : Nat) : ℝ) * (-p)) := (Real.exp_nat_mul (-p) _).symm
      _ = Real.exp (-(p * (k.choose 2 : ℝ))) := by ring_nf
  have hlog_bd : 2 * Real.log (3 * (d : ℝ)) ≤ p * ((k : ℝ) - 1) / 2 := by
    have hlog1 := log_three_mul_le_log2_succ (by omega : 1 ≤ d)
    have hnat : 4 * n * (Nat.log2 (3 * d) + 1) ≤ (k - 1) * d := by
      have hq := Nat.div_add_mod (4 * n * (Nat.log2 (3 * d) + 1)) d
      have hrem : (4 * n * (Nat.log2 (3 * d) + 1)) % d < d := Nat.mod_lt _ hd_pos
      have hk1 : k - 1 = (4 * n * (Nat.log2 (3 * d) + 1)) / d + 1 := by
        simp [k, bisSparseK]
      rw [hk1]
      nlinarith
    have hreal : 4 * (n : ℝ) * ((Nat.log2 (3 * d) + 1 : Nat) : ℝ) ≤ ((k : ℝ) - 1) * (d : ℝ) := by
      have h' : ((4 * n * (Nat.log2 (3 * d) + 1) : Nat) : ℝ) ≤ (((k - 1) * d : Nat) : ℝ) := by
        exact_mod_cast hnat
      have hkm1 : (((k - 1 : Nat) : ℝ)) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
      push_cast at h' ⊢
      rw [hkm1] at h'
      linarith
    have hpmul : 4 * ((Nat.log2 (3 * d) + 1 : Nat) : ℝ) ≤ p * ((k : ℝ) - 1) := by
      dsimp only [p]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    linarith
  have hch2_real : (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have heven : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
    rw [Nat.cast_div heven (by norm_num)]
    have hkm1 : (((k - 1 : Nat) : ℝ)) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; simp
    push_cast; rw [hkm1]
  have hpow_exp : (3 * (d : ℝ)) ^ k = Real.exp ((k : ℝ) * Real.log (3 * (d : ℝ))) := by
    rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (3 * (d : ℝ)) := one_le_log_three_mul (by omega)
  have hexp_neg3 : Real.exp (-3 : ℝ) ≤ 1 / 8 := by
    have h3 : (8 : ℝ) ≤ Real.exp 3 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2 : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      rw [← Real.exp_nat_mul] at h2
      norm_num at h2
      exact h2
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h3
  calc erProb n p (fun G => HasIndSet (uGraphToSimple G) k)
      ≤ (n.choose k : ℝ) * (1 - p) ^ (k.choose 2) := h1
    _ ≤ (3 * (d : ℝ)) ^ k * Real.exp (-(p * (k.choose 2 : ℝ))) :=
        mul_le_mul hch_d hexp_is (by positivity) (by positivity)
    _ = Real.exp ((k : ℝ) * Real.log (3 * (d : ℝ)) - p * (k.choose 2 : ℝ)) := by
        rw [hpow_exp, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-3 : ℝ) := by
        apply Real.exp_le_exp.mpr
        rw [hch2_real]
        have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_3
        have hmul : (k : ℝ) * (2 * Real.log (3 * (d : ℝ))) ≤
            (k : ℝ) * (p * ((k : ℝ) - 1) / 2) :=
          mul_le_mul_of_nonneg_left hlog_bd (by positivity)
        have hEq : p * ((k : ℝ) * ((k : ℝ) - 1) / 2) = (k : ℝ) * (p * ((k : ℝ) - 1) / 2) := by
          ring
        rw [hEq]
        nlinarith
    _ ≤ 1 / 8 := hexp_neg3

/-- Helper Event 2 in `G(n, d / n)`: probability that `edgeCount G > 512 * d * n` is `≤ 1 / 8`. -/
private theorem erProb_edgeCount_sparse_le {n d : Nat} (hd : 64 ≤ d) (hn : 8192 * (512 * d) ≤ n) :
    erProb n ((d : ℝ) / (n : ℝ)) (fun G => ¬ (edgeCount (uGraphToSimple G) ≤ (512 * d) * n)) ≤ 1 / 8 := by
  set Δ := 512 * d
  set p : ℝ := (d : ℝ) / (n : ℝ)
  have hd_pos : 0 < d := by omega
  have hn_pos : 0 < n := by omega
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]; rw [div_le_one (by positivity)]; exact_mod_cast (show d ≤ n by omega)
  have hMpos : (0 : ℝ) < ((Δ * n : Nat) : ℝ) := by positivity
  have h1 := erProb_edgeCount_gt_le (n := n) (p := p) (M := ((Δ * n : Nat) : ℝ)) hp0 hp1 hMpos
  have himp : ∀ G : UGraph n, ¬ (edgeCount (uGraphToSimple G) ≤ Δ * n) →
      ((Δ * n : Nat) : ℝ) < (edgeCount (uGraphToSimple G) : ℝ) := by
    intro G h; exact_mod_cast (Nat.lt_of_not_le h)
  have hmarkov : ((n.choose 2 : ℝ) * p) / ((Δ * n : Nat) : ℝ) ≤ 1 / 8 := by
    rw [div_le_iff₀ hMpos]
    have hch2 : (n.choose 2 : ℝ) ≤ (n : ℝ) * (n : ℝ) / 2 := by
      have hnat : 2 * n.choose 2 ≤ n * n := by
        rw [Nat.choose_two_right]
        have h1 : 2 * (n * (n - 1) / 2) ≤ n * (n - 1) := Nat.mul_div_le (n * (n - 1)) 2
        have h2 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
        exact le_trans h1 h2
      have hreal : (2 : ℝ) * (n.choose 2 : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast hnat
      linarith
    have hnp : (n.choose 2 : ℝ) * p ≤ (d : ℝ) * (n : ℝ) / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hch2 hp0
      dsimp only [p] at hmul ⊢
      have hnR : (n : ℝ) ≠ 0 := by positivity
      calc (n.choose 2 : ℝ) * ((d : ℝ) / (n : ℝ))
          ≤ (n : ℝ) * (n : ℝ) / 2 * ((d : ℝ) / (n : ℝ)) := hmul
        _ = (d : ℝ) * (n : ℝ) / 2 := by field_simp
    have hΔn : ((Δ * n : Nat) : ℝ) = 512 * (d : ℝ) * (n : ℝ) := by
      dsimp only [Δ]; push_cast; ring
    rw [hΔn]
    nlinarith
  exact le_trans (bernoulliProb_mono hp0 hp1 himp) (le_trans h1 hmarkov)

/-- Helper Event 3 in `G(n, d / n)`: probability that `IsBISSparseGraph G (n / (512 * (512 * d))) 1 4`
fails is `≤ 1 / 4`. -/
private theorem erProb_not_bisSparse_sparse_le {n d : Nat} (hd : 64 ≤ d) (hn : 8192 * (512 * d) ≤ n) :
    erProb n ((d : ℝ) / (n : ℝ))
      (fun G => ¬ IsBISSparseGraph (uGraphToSimple G) (n / (512 * (512 * d))) 1 4) ≤ 1 / 4 := by
  set Δ := 512 * d
  set p : ℝ := (d : ℝ) / (n : ℝ)
  set r : Nat := n / (512 * Δ)
  have hd_pos : 0 < d := by omega
  have hn_pos : 0 < n := by omega
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]; rw [div_le_one (by positivity)]; exact_mod_cast (show d ≤ n by omega)
  have hr8 : 8 * r ≤ n := by
    have h1 : 512 * Δ * r ≤ n := Nat.mul_div_le n (512 * Δ)
    have h2 : 8 ≤ 512 * Δ := by omega
    exact le_trans (Nat.mul_le_mul_right r h2) h1
  have h1 := erProb_not_bisSparse_le (n := n) (r := r) hp0 hp1 hr8
  have hrp : 1 - (1 - p) ^ r ≤ (1 / 262144 : ℝ) := by
    have hb := one_sub_mul_le_one_sub_pow hp0 hp1 r
    have hrp_le : (r : ℝ) * p ≤ (1 / 262144 : ℝ) := by
      dsimp only [p]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have hnat : 262144 * (r * d) ≤ n := by
        have hdiv : (512 * Δ) * r ≤ n := Nat.mul_div_le n (512 * Δ)
        have h512 : 262144 * (r * d) = (512 * Δ) * r := by dsimp only [Δ]; ring
        rw [h512]
        exact hdiv
      have hreal : ((262144 * (r * d) : Nat) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
      push_cast at hreal
      linarith
    linarith
  have hch1 : (n.choose r : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast nat_choose_le_two_pow n r
  have hch2 : (n.choose (n / 8) : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast nat_choose_le_two_pow n (n / 8)
  have hnn : 0 ≤ 1 - (1 - p) ^ r := by
    linarith [pow_le_one₀ (by linarith : 0 ≤ 1 - p) (by linarith) (n := r)]
  have hpow_le : (1 - (1 - p) ^ r) ^ (n / 8) ≤ ((2 : ℝ) ^ (18 * (n / 8)))⁻¹ := by
    have h218 : (1 / 262144 : ℝ) = ((2 : ℝ) ^ 18)⁻¹ := by norm_num
    calc (1 - (1 - p) ^ r) ^ (n / 8)
        ≤ (1 / 262144 : ℝ) ^ (n / 8) := pow_le_pow_left₀ hnn hrp (n / 8)
      _ = (((2 : ℝ) ^ 18)⁻¹) ^ (n / 8) := by rw [h218]
      _ = ((2 : ℝ) ^ (18 * (n / 8)))⁻¹ := by rw [← inv_pow, ← pow_mul, inv_pow]
  have hexp_cmp : 2 * n + 2 ≤ 18 * (n / 8) := by omega
  calc erProb n p (fun G => ¬ IsBISSparseGraph (uGraphToSimple G) r 1 4)
      ≤ (n.choose r : ℝ) * (n.choose (n / 8) : ℝ) * (1 - (1 - p) ^ r) ^ (n / 8) := h1
    _ ≤ ((2 : ℝ) ^ n * (2 : ℝ) ^ n) * ((2 : ℝ) ^ (18 * (n / 8)))⁻¹ := by
        exact mul_le_mul (mul_le_mul hch1 hch2 (by positivity) (by positivity))
          hpow_le (pow_nonneg hnn _) (by positivity)
    _ = (2 : ℝ) ^ (2 * n) / (2 : ℝ) ^ (18 * (n / 8)) := by
        rw [← pow_add, show n + n = 2 * n by omega, div_eq_mul_inv]
    _ ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
        have h4 : (2 : ℝ) ^ (2 * n) * 4 = (2 : ℝ) ^ (2 * n + 2) := by
          rw [pow_add]; norm_num
        rw [h4, one_mul]
        exact pow_le_pow_right₀ (by norm_num) hexp_cmp

/-- **Unconditional Sparse `G(n, d/n)` Existence Theorem over `UGraph n`
(`exists_sparse_bis_graph_erProb`):**
for every `d ≥ 64`, `Δ = 512 * d`, `n ≥ 8192 * Δ`, `k = bisSparseK n d`, and `p = d / n`:
1. `n / (512 * Δ) ≤ k ≤ n`;
2. With probability at least `1 / 2` in `G(n, p)` (`UGraph n`), a graph `G` simultaneously satisfies
   `NoKIndSet (uGraphToSimple G) k`, `edgeCount (uGraphToSimple G) ≤ Δ * n`,
   `IsBISSparseGraph (uGraphToSimple G) (n / (512 * Δ)) 1 4`, and
   `HasIndSetExtension (uGraphToSimple G) (n / (512 * Δ) + 1) (n / 2)`;
3. Hence such a graph `G : UGraph n` exists unconditionally. -/
theorem exists_sparse_bis_graph_erProb {n d : Nat} (hd : 64 ≤ d)
    (hn : 8192 * (512 * d) ≤ n) :
    let Δ := 512 * d
    let k := bisSparseK n d
    let p : ℝ := (d : ℝ) / (n : ℝ)
    n / (512 * Δ) ≤ k ∧ k ≤ n ∧
    (1 / 2 : ℝ) ≤ erProb n p (fun G =>
      NoKIndSet (uGraphToSimple G) k ∧
      edgeCount (uGraphToSimple G) ≤ Δ * n ∧
      IsBISSparseGraph (uGraphToSimple G) (n / (512 * Δ)) 1 4 ∧
      HasIndSetExtension (uGraphToSimple G) (n / (512 * Δ) + 1) (n / 2)) ∧
    ∃ G : UGraph n,
      NoKIndSet (uGraphToSimple G) k ∧
      edgeCount (uGraphToSimple G) ≤ Δ * n ∧
      IsBISSparseGraph (uGraphToSimple G) (n / (512 * Δ)) 1 4 ∧
      HasIndSetExtension (uGraphToSimple G) (n / (512 * Δ) + 1) (n / 2) := by
  intro Δ k p
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    dsimp only [p]; rw [div_le_one hn_posR]; exact_mod_cast (show d ≤ n by omega)
  obtain ⟨hk_lo, hk_hi⟩ := bisSparseK_window hd hn
  have hIS_le := erProb_hasIndSet_sparse_le hd hn
  have hEdge_le := erProb_edgeCount_sparse_le hd hn
  have hSparse_le := erProb_not_bisSparse_sparse_le hd hn
  set r : Nat := n / (512 * Δ)
  let Good : UGraph n → Prop := fun G =>
    NoKIndSet (uGraphToSimple G) k ∧
    edgeCount (uGraphToSimple G) ≤ Δ * n ∧
    IsBISSparseGraph (uGraphToSimple G) r 1 4 ∧
    HasIndSetExtension (uGraphToSimple G) (r + 1) (n / 2)
  have hExt_of_sparse : ∀ G : UGraph n,
      IsBISSparseGraph (uGraphToSimple G) r 1 4 →
      HasIndSetExtension (uGraphToSimple G) (r + 1) (n / 2) := fun G hsp =>
    isBISSparseGraph_implies_hasIndSetExtension (by omega : 0 < 4) hsp (by omega)
  have hbad : erProb n p (fun G => ¬ Good G) ≤ 1 / 2 := by
    have hsub : ∀ G : UGraph n, ¬ Good G →
        (HasIndSet (uGraphToSimple G) k ∨ ¬ (edgeCount (uGraphToSimple G) ≤ Δ * n)) ∨
        ¬ IsBISSparseGraph (uGraphToSimple G) r 1 4 := by
      intro G h
      by_contra hnone
      push Not at hnone
      exact h ⟨hnone.1.1, hnone.1.2, hnone.2, hExt_of_sparse G hnone.2⟩
    have h1 : erProb n p (fun G => ¬ Good G) ≤
        erProb n p (fun G =>
          (HasIndSet (uGraphToSimple G) k ∨ ¬ (edgeCount (uGraphToSimple G) ≤ Δ * n)) ∨
          ¬ IsBISSparseGraph (uGraphToSimple G) r 1 4) :=
      bernoulliProb_mono hp0 hp1 hsub
    have h2 : erProb n p (fun G =>
          (HasIndSet (uGraphToSimple G) k ∨ ¬ (edgeCount (uGraphToSimple G) ≤ Δ * n)) ∨
          ¬ IsBISSparseGraph (uGraphToSimple G) r 1 4) ≤
        (erProb n p (fun G => HasIndSet (uGraphToSimple G) k) +
         erProb n p (fun G => ¬ (edgeCount (uGraphToSimple G) ≤ Δ * n))) +
        erProb n p (fun G => ¬ IsBISSparseGraph (uGraphToSimple G) r 1 4) :=
      le_trans (bernoulliProb_or_le hp0 hp1 _ _)
        (add_le_add (bernoulliProb_or_le hp0 hp1 _ _) le_rfl)
    have h3 : (erProb n p (fun G => HasIndSet (uGraphToSimple G) k) +
         erProb n p (fun G => ¬ (edgeCount (uGraphToSimple G) ≤ Δ * n))) +
        erProb n p (fun G => ¬ IsBISSparseGraph (uGraphToSimple G) r 1 4) ≤ (1 / 8 + 1 / 8) + 1 / 4 :=
      add_le_add (add_le_add hIS_le hEdge_le) hSparse_le
    linarith
  have hcomp : erProb n p (fun G => ¬ Good G) = 1 - erProb n p Good :=
    bernoulliProb_not p Good
  have hprob : (1 / 2 : ℝ) ≤ erProb n p Good := by linarith
  exact ⟨hk_lo, hk_hi, hprob, exists_of_erProb_pos (by linarith)⟩

/-! ## Section 3: Explicit Deterministic Graph Families (Turán, Disjoint Cliques, Paley) -/

/-- Complete `m`-partite Turán graph on `Fin n` as a `SimpleGraphSpec n`, defined as the complement
of `cliqueUnionGraph n m`. -/
def turanSimpleGraph (n m : Nat) : SimpleGraphSpec n :=
  complGraph (cliqueUnionGraph n m)

/-- Every residue class mod `m` in `Fin n` has at least `n / m` elements. -/
private theorem card_residueClass_ge (n m : Nat) (hm : 1 ≤ m) (c : Fin m) :
    n / m ≤ ((Finset.univ : Finset (Fin n)).filter fun v => v.val % m = c.val).card := by
  let f : Fin (n / m) → Fin n := fun q =>
    ⟨q.val * m + c.val, by
      have h1 : (q.val + 1) * m ≤ (n / m) * m := Nat.mul_le_mul_right m (by omega)
      have h2 : (n / m) * m ≤ n := Nat.div_mul_le_self n m
      have hc : c.val < m := c.isLt
      nlinarith⟩
  have hinj : Function.Injective f := by
    intro q₁ q₂ h
    have hv : q₁.val * m + c.val = q₂.val * m + c.val := congrArg Fin.val h
    have hmul : q₁.val * m = q₂.val * m := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hm hmul)
  have hsub : (Finset.univ.image f) ⊆
      (Finset.univ : Finset (Fin n)).filter fun v => v.val % m = c.val := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨q, _, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.isLt]
  calc n / m = (Finset.univ : Finset (Fin (n / m))).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ((Finset.univ : Finset (Fin n)).filter fun v => v.val % m = c.val).card :=
        Finset.card_le_card hsub

/-- **Deterministic Disjoint-Cliques Family:** for `2 ≤ k` and `k - 1 ≤ n`,
`cliqueUnionGraph n (k - 1)` has `NoKIndSet` AND `HasIndSetExtension (k - 1) (n / (k - 1) - 1)`. -/
theorem cliqueUnionGraph_noKIndSet_and_extension {n k : Nat} (hk : 2 ≤ k) (hkn : k - 1 ≤ n) :
    NoKIndSet (cliqueUnionGraph n (k - 1)) k ∧
    HasIndSetExtension (cliqueUnionGraph n (k - 1)) (k - 1) (n / (k - 1) - 1) := by
  have hm : 1 ≤ k - 1 := by omega
  refine ⟨cliqueCover_no_indSet hk (cliqueUnionGraph_hasCliqueCover n (k - 1) hm), ?_⟩
  rw [hasIndSetExtension_iff_freeVerts]
  intro S hI hS
  let usedColors : Finset (Fin (k - 1)) := S.image (fun v => ⟨v.val % (k - 1), Nat.mod_lt v.val hm⟩)
  have hused_lt : usedColors.card < (Finset.univ : Finset (Fin (k - 1))).card := by
    calc usedColors.card ≤ S.card := Finset.card_image_le
      _ < k - 1 := hS
      _ = (Finset.univ : Finset (Fin (k - 1))).card := by simp
  have hne : (Finset.univ \ usedColors).Nonempty := by
    rw [← Finset.card_pos]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    omega
  obtain ⟨c, hc⟩ := hne
  have hc_not : c ∉ usedColors := (Finset.mem_sdiff.mp hc).2
  have hsub : ((Finset.univ : Finset (Fin n)).filter fun v => v.val % (k - 1) = c.val) ⊆
      Finset.univ \ closedNbrs (cliqueUnionGraph n (k - 1)) S := by
    intro v hv
    have hvmod : v.val % (k - 1) = c.val := (Finset.mem_filter.mp hv).2
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ v, ?_⟩
    intro hcl
    rcases (mem_closedNbrs_iff (cliqueUnionGraph n (k - 1)) S v).mp hcl with hvS | ⟨u, huS, hadj⟩
    · apply hc_not
      refine Finset.mem_image.mpr ⟨v, hvS, Fin.ext hvmod⟩
    · simp only [cliqueUnionGraph, decide_eq_true_eq] at hadj
      apply hc_not
      refine Finset.mem_image.mpr ⟨u, huS, Fin.ext (hadj.2.trans hvmod)⟩
  have hdiv_pos : 1 ≤ n / (k - 1) := (Nat.le_div_iff_mul_le hm).mpr (by omega)
  calc n / (k - 1) - 1 + 1 = n / (k - 1) := by omega
    _ ≤ ((Finset.univ : Finset (Fin n)).filter fun v => v.val % (k - 1) = c.val).card :=
        card_residueClass_ge n (k - 1) hm c
    _ ≤ (Finset.univ \ closedNbrs (cliqueUnionGraph n (k - 1)) S).card :=
        Finset.card_le_card hsub

/-- **Deterministic Turán `(k - 1)`-Partite Family:** for `2 ≤ k` and `k - 1 ≤ n`,
`turanSimpleGraph n (k - 1)` has `NoKClique` AND
`HasCliqueExtension (k - 1) (n / (k - 1) - 1)`. -/
theorem turanSimpleGraph_noKClique_and_extension {n k : Nat} (hk : 2 ≤ k) (hkn : k - 1 ≤ n) :
    NoKClique (turanSimpleGraph n (k - 1)) k ∧
    HasCliqueExtension (turanSimpleGraph n (k - 1)) (k - 1) (n / (k - 1) - 1) := by
  obtain ⟨hno, hext⟩ := cliqueUnionGraph_noKIndSet_and_extension hk hkn
  unfold turanSimpleGraph
  rw [noKClique_iff_noKIndSet_compl, hasCliqueExtension_iff_hasIndSetExtension_compl,
    complGraph_complGraph]
  exact ⟨hno, hext⟩

/-- Modular Paley-type graph on `Fin q`: two distinct vertices `u, v` are adjacent when both
`v - u` and `u - v` are nonzero quadratic residues modulo `q` (which equals the classical Paley
graph whenever `q` is a prime congruent to `1 (mod 4)`). -/
def paleyModGraph (q : Nat) : SimpleGraphSpec q where
  adj u v := decide (u ≠ v ∧
    (∃ a : Fin q, a.val ≠ 0 ∧ (u.val + a.val * a.val) % q = v.val) ∧
    (∃ b : Fin q, b.val ≠ 0 ∧ (v.val + b.val * b.val) % q = u.val))
  symm u v := by
    simp only [decide_eq_decide]
    constructor <;> rintro ⟨hne, h1, h2⟩ <;> exact ⟨hne.symm, h2, h1⟩
  irrefl u := by simp

/-- Concrete `5`-cycle Paley witness (`paleyModGraph 5`): has no `3`-independent set, no
`3`-clique, and satisfies both `(2, 1)`-independent-set and `(2, 1)`-clique extension. -/
theorem paleyModGraph_five_witness :
    NoKIndSet (paleyModGraph 5) 3 ∧
    NoKClique (paleyModGraph 5) 3 ∧
    HasIndSetExtension (paleyModGraph 5) 2 1 ∧
    HasCliqueExtension (paleyModGraph 5) 2 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold NoKIndSet HasIndSet; decide
  · unfold NoKClique HasClique; decide
  · rw [hasIndSetExtension_iff_freeVerts]
    intro S _ hS
    rcases Nat.lt_succ_iff.mp hS |> Nat.le_one_iff_eq_zero_or_eq_one.mp with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]; decide
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
      revert u; decide
  · rw [hasCliqueExtension_iff_hasIndSetExtension_compl, hasIndSetExtension_iff_freeVerts]
    intro S _ hS
    rcases Nat.lt_succ_iff.mp hS |> Nat.le_one_iff_eq_zero_or_eq_one.mp with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]; decide
    · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
      revert u; decide

/-! ## Section 4: BIS Partial-Assignment Restriction Method (`PartialISAssign`, `isRestrictDAGRes`) -/

/-- Valid partial independent-set assignment `ρ : Fin k → Option (Fin n)` assigning distinct,
mutually non-adjacent vertices to a subset of slots. -/
structure PartialISAssign {n : Nat} (G : SimpleGraphSpec n) (k : Nat) where
  -- Slot-to-vertex partial map.
  assign : Fin k → Option (Fin n)
  -- Distinct assigned slots receive distinct, non-adjacent vertices.
  valid : ∀ i j : Fin k, ∀ u v : Fin n,
    assign i = some u → assign j = some v → i ≠ j → u ≠ v ∧ G.adj u v = false

/-- Assigned slot domain `dom(ρ) : Finset (Fin k)`. -/
def PartialISAssign.dom {n k : Nat} {G : SimpleGraphSpec n} (ρ : PartialISAssign G k) :
    Finset (Fin k) :=
  Finset.univ.filter fun i => (ρ.assign i).isSome

/-- Assigned vertex image `img(ρ) : Finset (Fin n)`. -/
def PartialISAssign.img {n k : Nat} {G : SimpleGraphSpec n} (ρ : PartialISAssign G k) :
    Finset (Fin n) :=
  Finset.univ.filter fun v => ∃ i : Fin k, ρ.assign i = some v

/-- Remaining free candidate vertices outside `closedNbrs G ρ.img`. -/
def PartialISAssign.freeVerts {n k : Nat} {G : SimpleGraphSpec n} (ρ : PartialISAssign G k) :
    Finset (Fin n) :=
  Finset.univ \ closedNbrs G ρ.img

/-- The image of a `PartialISAssign` is an independent set of `G`. -/
theorem PartialISAssign.isIndSet_img {n k : Nat} {G : SimpleGraphSpec n}
    (ρ : PartialISAssign G k) : IsIndSet G ρ.img := by
  intro u hu v hv
  simp only [PartialISAssign.img, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := hv
  by_cases hij : i = j
  · subst hij
    rw [hi] at hj
    cases hj
    exact G.irrefl u
  · exact (ρ.valid i j u v hi hj hij).2

/-- The cardinality of `ρ.img` equals the cardinality of `ρ.dom`. -/
theorem PartialISAssign.card_img_eq_card_dom {n k : Nat} {G : SimpleGraphSpec n}
    (ρ : PartialISAssign G k) : ρ.img.card = ρ.dom.card := by
  refine Finset.card_bij
    (fun v hv =>
      have hex : ∃ i : Fin k, ρ.assign i = some v := by
        simpa [PartialISAssign.img] using hv
      Classical.choose hex)
    ?_ ?_ ?_
  · intro v hv
    have hex : ∃ i : Fin k, ρ.assign i = some v := by simpa [PartialISAssign.img] using hv
    have hspec := Classical.choose_spec hex
    simp [PartialISAssign.dom, hspec]
  · intro v₁ hv₁ v₂ hv₂ heq
    have hex₁ : ∃ i : Fin k, ρ.assign i = some v₁ := by simpa [PartialISAssign.img] using hv₁
    have hex₂ : ∃ i : Fin k, ρ.assign i = some v₂ := by simpa [PartialISAssign.img] using hv₂
    have h1 := Classical.choose_spec hex₁
    have h2 := Classical.choose_spec hex₂
    rw [heq] at h1
    rw [h1] at h2
    exact Option.some.inj h2
  · intro i hi
    simp only [PartialISAssign.dom, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases hval : ρ.assign i with
    | none => rw [hval] at hi; cases hi
    | some v =>
        have hv : v ∈ ρ.img := by simp [PartialISAssign.img]; exact ⟨i, hval⟩
        refine ⟨v, hv, ?_⟩
        have hex : ∃ j : Fin k, ρ.assign j = some v := ⟨i, hval⟩
        have hspec := Classical.choose_spec hex
        by_contra hne
        exact (ρ.valid _ i v v hspec hval hne).1 rfl

/-- On an `(s, t)`-extending graph `G`, any `PartialISAssign G k` of size `< s` preserves at least
`t + 1` free candidate vertices outside `closedNbrs G ρ.img`. -/
theorem partialISAssign_freeVerts_of_extension {n k s t : Nat} {G : SimpleGraphSpec n}
    (hext : HasIndSetExtension G s t) (ρ : PartialISAssign G k) (hdom : ρ.dom.card < s) :
    t + 1 ≤ ρ.freeVerts.card := by
  have himg_lt : ρ.img.card < s := by rw [ρ.card_img_eq_card_dom]; exact hdom
  exact (hasIndSetExtension_iff_freeVerts G).mp hext ρ.img ρ.isIndSet_img himg_lt

/-- Variable-projection map induced by a partial independent-set assignment `ρ`:
fixes `x_{i, v} = true` for `ρ.assign i = some v`, `x_{i, u} = false` for `u ≠ v`, prunes
`x_{j, w} = false` for every unassigned slot `j` and `w ∈ closedNbrs G ρ.img`, and leaves all
other variables free. -/
def isRestrictVarMap {n k : Nat} {G : SimpleGraphSpec n} (ρ : PartialISAssign G k) :
    Fin (k * n) → Sum Bool (Fin (k * n)) :=
  fun x =>
    let p := decodeIndVar x
    match ρ.assign p.1 with
    | some u => Sum.inl (decide (p.2 = u))
    | none => if p.2 ∈ closedNbrs G ρ.img then Sum.inl false else Sum.inr x

/-- Restricted CNF obtained by applying `isRestrictVarMap ρ` to `indSetCNF G k`. -/
def isRestrictCNF {n k : Nat} (G : SimpleGraphSpec n) (ρ : PartialISAssign G k) : CNF (k * n) :=
  ((indSetCNF G k).filter fun c => !clauseFixedTrue (isRestrictVarMap ρ) c).map
    (projClause (isRestrictVarMap ρ))

/-- **BIS Partial-Assignment Restriction of `DAGResProof` (`isRestrictDAGRes`):**
restricts any `DAGResProof (indSetCNF G k)` along `ρ` to a valid `DAGResProof (isRestrictCNF G ρ)`
without increasing proof size or width. -/
def isRestrictDAGRes {n k : Nat} (G : SimpleGraphSpec n) (ρ : PartialISAssign G k)
    (π : DAGResProof (indSetCNF G k)) : DAGResProof (isRestrictCNF G ρ) :=
  projectDAGResProof (isRestrictVarMap ρ)
    (fun c hc hfalse => by
      refine List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, ?_⟩, rfl⟩
      simp [hfalse])
    π

/-- `isRestrictDAGRes` never increases proof size or proof width. -/
theorem isRestrictDAGRes_size_and_width_le {n k : Nat} (G : SimpleGraphSpec n)
    (ρ : PartialISAssign G k) (π : DAGResProof (indSetCNF G k)) :
    (isRestrictDAGRes G ρ π).size ≤ π.size ∧
    (isRestrictDAGRes G ρ π).width ≤ π.width :=
  projectDAGResProof_size_and_width_le (isRestrictVarMap ρ) _ π

end PNP.BISRandomGraphExtensionCore
