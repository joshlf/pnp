/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Pairwise-Equality Comparison Query Trees, `1`-Extendability, & Blind-Player Bounds (`CC18`)
Formalizes Sections 2.2 & 3 of Amit Chakrabarti & Yining Chen, *"Time-Space Tradeoffs for the Memory
Game"*, Dartmouth CS `TR2018-860`, `arXiv:1712.01330v2` (`https://arxiv.org/abs/1712.01330`,
`https://doi.org/10.48550/arXiv.1712.01330`): `(2n - 1)!!`, `φ_M`, `1`-extendable `knowledgeGraph`,
sharp `Theorem 2` (`C(n, 2)` bipartite, `n(n - 1)` general) vs `2n - 1` value queries, Blind-Player
`Proposition 1` & `Theorem 2` (`∀ S ≥ 0`), and explicit `n = 3` (`K_6`, `K_{3,3}`) witnesses.
-/
set_option autoImplicit false
namespace PNP.CC18PairwiseEqualityAdversaryCore
open scoped BigOperators
open Finset
open Nat (choose clog factorial)
/-! ## Section 1: Card Pairs, Perfect Matchings, `(2n - 1)!!`, & Value-Class Involution `φ` -/
/-- Odd double factorial `doubleFact n = (2n - 1)!!` (`1, 1, 3, 15, ...`), counting matchings of `K_{2n}`. -/
def doubleFact : ℕ → ℕ | 0 => 1 | n + 1 => (2 * n + 1) * doubleFact n
/-- Positivity `0 < doubleFact n` for all `n`. -/
theorem doubleFact_pos : ∀ n : ℕ, 0 < doubleFact n
  | 0 => Nat.zero_lt_one | n + 1 => Nat.mul_pos (by omega) (doubleFact_pos n)
/-- Unordered pair of distinct card positions `{i, j} ⊆ Fin (2 * n)` encoded canonically with `i < j`. -/
abbrev CardPair (n : ℕ) := {p : Fin (2 * n) × Fin (2 * n) // p.1 < p.2}
namespace CardPair
/-- Canonical unordered pair constructed from two distinct card indices `i ≠ j`. -/
def mkOfNe {n : ℕ} {i j : Fin (2 * n)} (h : i ≠ j) : CardPair n :=
  if hlt : i < j then ⟨(i, j), hlt⟩ else ⟨(j, i), lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩
/-- Symmetry `mkOfNe h = mkOfNe h.symm`. -/
theorem mkOfNe_comm {n : ℕ} {i j : Fin (2 * n)} (h : i ≠ j) : mkOfNe h = mkOfNe h.symm := by
  unfold mkOfNe; by_cases h1 : i < j; · simp [h1, not_lt_of_gt h1]
  · simp [h1, lt_of_le_of_ne (not_lt.mp h1) h.symm]
/-- Equality of unordered pairs `mkOfNe h₁ = mkOfNe h₂` iff `{a, b} = {c, d}`. -/
theorem mkOfNe_eq_iff {n : ℕ} {a b c d : Fin (2 * n)} (h₁ : a ≠ b) (h₂ : c ≠ d) :
    mkOfNe h₁ = mkOfNe h₂ ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold mkOfNe; by_cases hlt1 : a < b <;> by_cases hlt2 : c < d <;>
    simp only [hlt1, hlt2, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq]
  · exact ⟨Or.inl, fun h => h.elim id fun ⟨ha, hb⟩ => by subst ha hb; exact (lt_asymm hlt1 hlt2).elim⟩
  · have h2' := lt_of_le_of_ne (not_lt.mp hlt2) h₂.symm
    exact ⟨Or.inr, fun h => h.elim (fun ⟨ha, hb⟩ => by subst ha hb; exact (lt_asymm hlt1 h2').elim) id⟩
  · have h1' := lt_of_le_of_ne (not_lt.mp hlt1) h₁.symm
    exact ⟨fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩, fun h => h.elim
      (fun ⟨ha, hb⟩ => by subst ha hb; exact (lt_asymm h1' hlt2).elim) fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  · have h1' := lt_of_le_of_ne (not_lt.mp hlt1) h₁.symm; have h2' := lt_of_le_of_ne (not_lt.mp hlt2) h₂.symm
    exact ⟨fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩, fun h => h.elim (fun ⟨h1, h2⟩ => ⟨h2, h1⟩)
      fun ⟨ha, hb⟩ => by subst ha hb; exact (lt_asymm h1' h2').elim⟩
/-- Predicate indicating a bipartite edge crossing `{0, ..., n - 1} × {n, ..., 2n - 1}`. -/
def isBipartite {n : ℕ} (e : CardPair n) : Prop := e.1.1.1 < n ∧ n ≤ e.1.2.1
/-- Decidability of `CardPair.isBipartite`. -/
instance {n : ℕ} (e : CardPair n) : Decidable e.isBipartite := by unfold isBipartite; infer_instance
/-- Exact edge count `|K_{2n}| = n * (2 * n - 1)`. -/
theorem card_univ_eq (n : ℕ) : (univ : Finset (CardPair n)).card = n * (2 * n - 1) := by
  let off := (univ : Finset (Fin (2 * n))).offDiag
  have hoff : off.card = (2 * n) * (2 * n - 1) := by
    rw [offDiag_card, card_univ, Fintype.card_fin]; rcases n with _ | n; · simp
    · rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]; zify [Nat.le_mul_self (2 * (n + 1))]; ring
  let lo := off.filter fun p => p.1 < p.2; let hi := off.filter fun p => p.2 < p.1
  have hsplit : lo.card + hi.card = off.card := by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun p h1 h2 => lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2)]
    congr 1; ext p; simp only [off, mem_union, mem_filter, mem_offDiag, mem_univ, true_and]
    exact ⟨fun h => h.elim (·.1) (·.1), fun hne => (lt_or_gt_of_ne hne).imp (⟨hne, ·⟩) (⟨hne, ·⟩)⟩
  have hlo_hi : lo.card = hi.card := card_bij (fun p _ => (p.2, p.1))
    (fun p hp => by rw [mem_filter] at hp ⊢; exact ⟨mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hp.2.ne.symm⟩, hp.2⟩)
    (fun _ _ _ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
    (fun p hp => ⟨(p.2, p.1), by
      rw [mem_filter] at hp ⊢; exact ⟨mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hp.2.ne⟩, hp.2⟩, rfl⟩)
  have hlo_cp : (univ : Finset (CardPair n)).card = lo.card := card_bij (fun e _ => e.1)
    (fun e _ => mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ _, mem_univ _, e.2.ne⟩, e.2⟩)
    (fun _ _ _ _ h => Subtype.ext h) (fun p hp => ⟨⟨p, (mem_filter.mp hp).2⟩, mem_univ _, rfl⟩)
  have : 2 * (n * (2 * n - 1)) = (2 * n) * (2 * n - 1) := by ring
  omega
/-- Exact bipartite edge count `|K_{n,n}| = n ^ 2`. -/
theorem card_bipartite_eq (n : ℕ) : (univ.filter fun e : CardPair n => e.isBipartite).card = n ^ 2 := by
  have hbij : (univ.filter fun e : CardPair n => e.isBipartite).card = (univ : Finset (Fin n × Fin n)).card :=
    card_bij (fun e he => have h := (mem_filter.mp he).2; (⟨e.1.1.1, h.1⟩, ⟨e.1.2.1 - n, by omega⟩))
      (fun _ _ => mem_univ _)
      (fun e₁ he₁ e₂ he₂ h => by
        have h1 := (mem_filter.mp he₁).2; have h2 := (mem_filter.mp he₂).2; dsimp [isBipartite] at h1 h2
        obtain ⟨ha, hb⟩ := Prod.mk.inj h
        have ha' : e₁.1.1.1 = e₂.1.1.1 := congrArg (Fin.val : Fin n → ℕ) ha
        have hb' : e₁.1.2.1 - n = e₂.1.2.1 - n := congrArg (Fin.val : Fin n → ℕ) hb
        exact Subtype.ext (Prod.ext (Fin.ext ha') (Fin.ext (by omega))))
      (fun ⟨a, b⟩ _ => ⟨⟨(⟨a.1, by omega⟩, ⟨n + b.1, by omega⟩), by show a.1 < n + b.1; omega⟩,
        mem_filter.mpr ⟨mem_univ _, ⟨a.2, by dsimp; omega⟩⟩, Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))⟩)
  rw [hbij, card_univ, Fintype.card_prod, Fintype.card_fin, sq]
end CardPair
/-- A perfect matching on `2 * n` cards represented as a fixed-point-free involution `mate`. -/
@[ext] structure PerfectMatching (n : ℕ) where
  mate : Fin (2 * n) → Fin (2 * n)
  invol : ∀ i, mate (mate i) = i
  no_fix : ∀ i, mate i ≠ i
namespace PerfectMatching
variable {n : ℕ}
/-- Decidable equality inherited from `mate`. -/
instance : DecidableEq (PerfectMatching n) := fun M₁ M₂ =>
  decidable_of_iff (M₁.mate = M₂.mate) ⟨fun h => PerfectMatching.ext h, fun h => congrArg PerfectMatching.mate h⟩
-- Finiteness of `PerfectMatching n` via injection into `Fin (2 * n) → Fin (2 * n)`.
noncomputable instance : Fintype (PerfectMatching n) :=
  Fintype.ofInjective (fun M : PerfectMatching n => M.mate) fun _ _ h => PerfectMatching.ext h
/-- `mate` is injective. -/
theorem mate_injective (M : PerfectMatching n) : Function.Injective M.mate :=
  fun _ _ h => by have := congrArg M.mate h; simpa [M.invol] using this
/-- Pairwise-equality oracle induced by `M`: `true` iff `i = j` or `M.mate i = j`. -/
def eqOracle (M : PerfectMatching n) (i j : Fin (2 * n)) : Bool := decide (i = j ∨ M.mate i = j)
/-- Edge set of `M` inside `CardPair n`. -/
def edges (M : PerfectMatching n) : Finset (CardPair n) := univ.filter fun e => M.mate e.1.1 = e.1.2
/-- Membership characterization `e ∈ M.edges ↔ M.mate e.1.1 = e.1.2`. -/
theorem mem_edges_iff (M : PerfectMatching n) (e : CardPair n) : e ∈ M.edges ↔ M.mate e.1.1 = e.1.2 := by simp [edges]
/-- Membership of `CardPair.mkOfNe h` in `M.edges` iff `M.mate i = j`. -/
theorem mkOfNe_mem_edges_iff (M : PerfectMatching n) {i j : Fin (2 * n)} (h : i ≠ j) :
    CardPair.mkOfNe h ∈ M.edges ↔ M.mate i = j := by
  rw [mem_edges_iff]; unfold CardPair.mkOfNe; split_ifs; · rfl
  · dsimp only; exact ⟨fun h' => by rw [← h', M.invol], fun h' => by rw [← h', M.invol]⟩
/-- Conjugate a matching by a coordinate permutation `σ`. -/
def conj (M : PerfectMatching n) (σ : Equiv.Perm (Fin (2 * n))) : PerfectMatching n where
  mate i := σ.symm (M.mate (σ i)); invol i := by simp [M.invol]
  no_fix i h := M.no_fix (σ i) (by have := congrArg σ h; simpa using this)
/-- Exact cardinality `M.edges.card = n`. -/
theorem card_edges (M : PerfectMatching n) : M.edges.card = n := by
  let lo := (univ : Finset (Fin (2 * n))).filter fun i => i < M.mate i
  let hi := (univ : Finset (Fin (2 * n))).filter fun i => M.mate i < i
  have hsplit : lo.card + hi.card = 2 * n := by
    rw [← card_union_of_disjoint (disjoint_left.mpr fun i h1 h2 => lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2),
      show lo ∪ hi = univ by ext i; simp [lo, hi, lt_or_gt_of_ne (M.no_fix i).symm], card_univ, Fintype.card_fin]
  have hlh : lo.card = hi.card := card_bij (fun i _ => M.mate i)
    (fun i hi => by rw [mem_filter] at hi ⊢; exact ⟨mem_univ _, by simpa [M.invol] using hi.2⟩)
    (fun _ _ _ _ h => M.mate_injective h)
    (fun j hj => ⟨M.mate j, by rw [mem_filter] at hj ⊢; exact ⟨mem_univ _, by simpa [M.invol] using hj.2⟩, M.invol j⟩)
  have hle : M.edges.card = lo.card := card_bij (fun e _ => e.1.1)
    (fun e he => by rw [mem_edges_iff] at he; exact mem_filter.mpr ⟨mem_univ _, he.symm ▸ e.2⟩)
    (fun e₁ he₁ e₂ he₂ h => by
      rw [mem_edges_iff] at he₁ he₂; exact Subtype.ext (Prod.ext h (he₁.symm.trans (h ▸ he₂))))
    (fun i hi => ⟨⟨(i, M.mate i), (mem_filter.mp hi).2⟩, (mem_edges_iff M _).mpr rfl, rfl⟩)
  omega
/-- Predicate that `M` is bipartite across `{0, ..., n - 1}` and `{n, ..., 2n - 1}`. -/
def IsBipartite (M : PerfectMatching n) : Prop := ∀ i : Fin (2 * n), i.1 < n ↔ n ≤ (M.mate i).1
/-- Decidability of `IsBipartite`. -/
instance (M : PerfectMatching n) : Decidable M.IsBipartite := by unfold IsBipartite; infer_instance
/-- Every edge of a bipartite matching satisfies `CardPair.isBipartite`. -/
theorem IsBipartite.mem_edges_isBipartite {M : PerfectMatching n} (hB : M.IsBipartite) {e : CardPair n}
    (he : e ∈ M.edges) : e.isBipartite := by
  rw [mem_edges_iff] at he; have h1 := hB e.1.1; rw [he] at h1; have : e.1.1.1 < e.1.2.1 := e.2
  exact ⟨by by_contra hc; omega, by by_contra hc; omega⟩
/-- Bipartite perfect matching induced by a permutation `π : Equiv.Perm (Fin n)`. -/
def ofPerm (π : Equiv.Perm (Fin n)) : PerfectMatching n where
  mate i := if hi : i.1 < n then ⟨n + (π ⟨i.1, hi⟩).1, by omega⟩ else ⟨(π.symm ⟨i.1 - n, by omega⟩).1, by omega⟩
  invol i := by
    by_cases hi : i.1 < n
    · have hge : ¬ (n + (π ⟨i.1, hi⟩).1 < n) := by omega
      simp only [hi, ↓reduceDIte, hge, add_tsub_cancel_left]; exact Fin.ext (by simp)
    · simp only [hi, ↓reduceDIte, (π.symm ⟨i.1 - n, by omega⟩).2]; exact Fin.ext (by simp; omega)
  no_fix i h := by
    by_cases hi : i.1 < n <;> simp only [hi, ↓reduceDIte] at h
    · have := congrArg Fin.val h; dsimp at this; omega
    · have := congrArg Fin.val h; dsimp at this; have := (π.symm ⟨i.1 - n, by omega⟩).2; omega
/-- `ofPerm π` is bipartite. -/
theorem ofPerm_isBipartite (π : Equiv.Perm (Fin n)) : (ofPerm π).IsBipartite := fun i => by
  by_cases hi : i.1 < n <;> simp [ofPerm, hi, Nat.not_le_of_lt (π.symm _).2]
/-- Fixed-point-free value-class involution `φ_M({i, j}) = {M.mate i, M.mate j}` on `CardPair n`. -/
def swapInvolution (M : PerfectMatching n) (e : CardPair n) : CardPair n :=
  CardPair.mkOfNe (fun h => e.2.ne (M.mate_injective h))
/-- `φ_M` is an involution: `φ_M (φ_M e) = e`. -/
theorem swapInvolution_invol (M : PerfectMatching n) (e : CardPair n) : M.swapInvolution (M.swapInvolution e) = e := by
  conv_rhs => rw [show e = CardPair.mkOfNe e.2.ne by unfold CardPair.mkOfNe; simp [e.2]]
  unfold swapInvolution; rw [CardPair.mkOfNe_eq_iff]; unfold CardPair.mkOfNe; split_ifs <;> simp [M.invol]
/-- `φ_M` has no fixed points outside `M.edges`. -/
theorem swapInvolution_ne_self (M : PerfectMatching n) {e : CardPair n} (he : e ∉ M.edges) :
    M.swapInvolution e ≠ e := fun h => by
  conv at h => rhs; rw [show e = CardPair.mkOfNe e.2.ne by unfold CardPair.mkOfNe; simp [e.2]]
  unfold swapInvolution at h; rw [CardPair.mkOfNe_eq_iff] at h
  exact h.elim (fun ⟨h1, _⟩ => M.no_fix e.1.1 h1) (fun ⟨h1, _⟩ => he ((mem_edges_iff M e).mpr h1))
/-- 4-cycle edge swap `M.swapPair he`: replaces `{i, M(i)}, {j, M(j)}` with `{i, j}, {M(i), M(j)}`. -/
def swapPair (M : PerfectMatching n) {e : CardPair n} (he : e ∉ M.edges) : PerfectMatching n where
  mate k := if k = e.1.1 then e.1.2 else if k = e.1.2 then e.1.1
    else if k = M.mate e.1.1 then M.mate e.1.2 else if k = M.mate e.1.2 then M.mate e.1.1 else M.mate k
  invol k := by
    have hij := e.2.ne; have hii' := (M.no_fix e.1.1).symm; have hjj' := (M.no_fix e.1.2).symm
    have hij' : e.1.1 ≠ M.mate e.1.2 := fun h => he ((mem_edges_iff M e).mpr (by rw [h, M.invol]))
    have hji' : e.1.2 ≠ M.mate e.1.1 := fun h => he ((mem_edges_iff M e).mpr h.symm)
    have hi'j' : M.mate e.1.1 ≠ M.mate e.1.2 := fun h => hij (M.mate_injective h)
    by_cases h1 : k = e.1.1; · subst h1; simp [hij.symm]
    · by_cases h2 : k = e.1.2; · subst h2; simp [h1]
      · by_cases h3 : k = M.mate e.1.1; · subst h3; simp [h1, h2, hij'.symm, hjj'.symm, hi'j'.symm]
        · by_cases h4 : k = M.mate e.1.2; · subst h4; simp [h1, h2, h3, hii'.symm, hji'.symm]
          · simp [h1, h2, h3, h4, M.invol, show M.mate k ≠ e.1.1 from fun h => h3 (by rw [← h, M.invol]),
              show M.mate k ≠ e.1.2 from fun h => h4 (by rw [← h, M.invol]),
              show M.mate k ≠ M.mate e.1.1 from fun h => h1 (M.mate_injective h),
              show M.mate k ≠ M.mate e.1.2 from fun h => h2 (M.mate_injective h)]
  no_fix k h := by
    have hij := e.2.ne; have hi'j' : M.mate e.1.1 ≠ M.mate e.1.2 := fun h' => hij (M.mate_injective h')
    by_cases h1 : k = e.1.1; · subst h1; simp [hij.symm] at h
    · by_cases h2 : k = e.1.2; · subst h2; simp [h1, hij] at h
      · by_cases h3 : k = M.mate e.1.1; · subst h3; simp [h1, h2, hi'j'.symm] at h
        · by_cases h4 : k = M.mate e.1.2; · subst h4; simp [h1, h2, h3, hi'j'] at h
          · simp only [h1, h2, h3, h4, ↓reduceIte] at h; exact M.no_fix k h
/-- The swapped edge `e` belongs to `(M.swapPair he).edges`. -/
theorem mem_edges_swapPair_self (M : PerfectMatching n) {e : CardPair n} (he : e ∉ M.edges) :
    e ∈ (M.swapPair he).edges := by rw [mem_edges_iff]; simp [swapPair]
/-- Every edge of `M.swapPair he` lies in `M.edges ∪ {e, φ_M e}`. -/
theorem edges_swapPair_subset (M : PerfectMatching n) {e : CardPair n} (he : e ∉ M.edges) :
    (M.swapPair he).edges ⊆ insert e (insert (M.swapInvolution e) M.edges) := by
  intro f hf; rw [mem_edges_iff] at hf; simp only [swapPair] at hf
  by_cases h1 : f.1.1 = e.1.1
  · simp only [h1, ↓reduceIte] at hf; rw [show f = e from Subtype.ext (Prod.ext h1 hf.symm)]; exact mem_insert_self _ _
  · simp only [h1, ↓reduceIte] at hf; by_cases h2 : f.1.1 = e.1.2
    · simp only [h2, ↓reduceIte] at hf; exact (lt_asymm f.2 (by rw [h2, ← hf]; exact e.2)).elim
    · simp only [h2, ↓reduceIte] at hf; by_cases h3 : f.1.1 = M.mate e.1.1
      · simp only [h3, ↓reduceIte] at hf
        have hfe : f = M.swapInvolution e := by
          unfold swapInvolution CardPair.mkOfNe; by_cases hlt : M.mate e.1.1 < M.mate e.1.2
          · simp only [hlt, ↓reduceDIte]; exact Subtype.ext (Prod.ext h3 hf.symm)
          · exact (hlt (by rw [← h3, hf]; exact f.2)).elim
        rw [hfe]; exact mem_insert_of_mem (mem_insert_self _ _)
      · simp only [h3, ↓reduceIte] at hf; by_cases h4 : f.1.1 = M.mate e.1.2
        · simp only [h4, ↓reduceIte] at hf
          have hfe : f = M.swapInvolution e := by
            unfold swapInvolution CardPair.mkOfNe; by_cases hlt : M.mate e.1.1 < M.mate e.1.2
            · exact (lt_asymm hlt (by rw [← h4, hf]; exact f.2)).elim
            · simp only [hlt, ↓reduceDIte]; exact Subtype.ext (Prod.ext h4 hf.symm)
          rw [hfe]; exact mem_insert_of_mem (mem_insert_self _ _)
        · simp only [h4, ↓reduceIte] at hf; exact mem_insert_of_mem (mem_insert_of_mem ((mem_edges_iff M f).mpr hf))
/-- Swapping a bipartite edge preserves bipartiteness of `M`. -/
theorem swapPair_isBipartite {M : PerfectMatching n} (hB : M.IsBipartite) {e : CardPair n}
    (he : e ∉ M.edges) (heb : e.isBipartite) : (M.swapPair he).IsBipartite := by
  dsimp [CardPair.isBipartite] at heb; have hi' := (hB e.1.1).mp heb.1
  have hj' : (M.mate e.1.2).1 < n := by have := (hB e.1.2).not; omega
  intro k; dsimp only [swapPair]
  by_cases h1 : k = e.1.1; · subst h1; simp [heb.1, heb.2]
  · simp only [h1, ↓reduceIte]; by_cases h2 : k = e.1.2; · subst h2; simp [not_lt_of_ge heb.2, not_le_of_gt heb.1]
    · simp only [h2, ↓reduceIte]; by_cases h3 : k = M.mate e.1.1; · subst h3; simp [not_lt_of_ge hi', not_le_of_gt hj']
      · simp only [h3, ↓reduceIte]; by_cases h4 : k = M.mate e.1.2; · subst h4; simp [hj', hi']
        · simp only [h4, ↓reduceIte]; exact hB k
/-- Counting lemma: any `D` hitting every `{x, φ x}` pair of an involution `φ` on `U` satisfies `|U| ≤ 2 |D|`. -/
theorem card_le_two_mul_of_involution_cover {α : Type*} [DecidableEq α] (U D : Finset α) (φ : α → α)
    (hinvol : ∀ x ∈ U, φ (φ x) = x) (hcover : ∀ x ∈ U, x ∈ D ∨ φ x ∈ D) : U.card ≤ 2 * D.card := by
  have h1 := card_le_card (s := U) (t := D ∪ D.image φ) fun x hx =>
    (hcover x hx).elim (mem_union_left _) fun hφ => mem_union_right _ (mem_image.mpr ⟨φ x, hφ, hinvol x hx⟩)
  have h2 := (card_union_le D (D.image φ)).trans (Nat.add_le_add_left card_image_le D.card); omega
/-- Family of all perfect matchings on `2 * n` cards (`K_{2n}`). -/
noncomputable def AllMatchings (n : ℕ) : Finset (PerfectMatching n) := univ
/-- Family of all bipartite perfect matchings across `Fin n × Fin n` (`K_{n,n}`). -/
noncomputable def BipartiteMatchings (n : ℕ) : Finset (PerfectMatching n) := univ.filter fun M => M.IsBipartite
/-- Exact count `|BipartiteMatchings n| = n!`. -/
theorem card_bipartiteMatchings (n : ℕ) : (BipartiteMatchings n).card = factorial n := by
  have hcard : (univ : Finset (Equiv.Perm (Fin n))).card = factorial n := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← hcard]; exact card_bij (fun M hM =>
      have hB := (mem_filter.mp hM).2
      Equiv.ofBijective
        (fun i : Fin n => ⟨(M.mate ⟨i.1, by omega⟩).1 - n, by have := (hB ⟨i.1, by omega⟩).mp i.2; omega⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h => Fin.ext (by
          have hi := (hB ⟨i.1, by omega⟩).mp i.2; have hj := (hB ⟨j.1, by omega⟩).mp j.2
          have hv : (M.mate ⟨i.1, by omega⟩).1 - n = (M.mate ⟨j.1, by omega⟩).1 - n := by
            simpa using congrArg (Fin.val : Fin n → ℕ) h
          have hmeq : M.mate ⟨i.1, by omega⟩ = M.mate ⟨j.1, by omega⟩ := Fin.ext (by omega)
          exact congrArg (Fin.val : Fin (2 * n) → ℕ) (M.mate_injective hmeq)), rfl⟩))
    (fun _ _ => mem_univ _)
    (fun M₁ h1 M₂ h2 h => by
      have hB1 := (mem_filter.mp h1).2; have hB2 := (mem_filter.mp h2).2
      have hL : ∀ i : Fin (2 * n), i.1 < n → M₁.mate i = M₂.mate i := fun i hi => by
        have hv := congrArg (fun π : Equiv.Perm (Fin n) => (π ⟨i.1, hi⟩).1) h; dsimp at hv
        have := (hB1 i).mp hi; have := (hB2 i).mp hi; exact Fin.ext (by omega)
      ext i; by_cases hi : i.1 < n; · exact congrArg Fin.val (hL i hi)
      · have h1' : (M₁.mate i).1 < n := by have := (hB1 i).not; omega
        have heq := hL (M₁.mate i) h1'; rw [M₁.invol] at heq
        exact congrArg Fin.val (by have := congrArg M₂.mate heq; simpa [M₂.invol] using this.symm))
    (fun π _ => ⟨ofPerm π, mem_filter.mpr ⟨mem_univ _, ofPerm_isBipartite π⟩,
      Equiv.ext fun i => Fin.ext (by simp [ofPerm])⟩)
/-- Fixing one matched edge `e ∈ M.edges` leaves a bijection with `AllMatchings n` (`(2n - 1)!!`). -/
theorem card_matchings_containing_edge {n : ℕ} (e : CardPair (n + 1)) :
    ((AllMatchings (n + 1)).filter fun M => e ∈ M.edges).card = (AllMatchings n).card := by
  let S : Finset (Fin (2 * (n + 1))) := {e.1.1, e.1.2}
  have hSc : Fintype.card {i : Fin (2 * (n + 1)) // i ∉ S} = Fintype.card (Fin (2 * n)) := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, card_pair e.2.ne]; omega
  let eqv := Fintype.equivOfCardEq hSc
  refine card_bij (fun M hM =>
      have he := (M.mem_edges_iff e).mp (mem_filter.mp hM).2
      have hcl : ∀ x : {i // i ∉ S}, M.mate x.1 ∉ S := fun ⟨x, hx⟩ hm => by
        simp only [S, mem_insert, mem_singleton] at hx hm
        exact hm.elim (fun h1 => hx (Or.inr (by rw [← M.invol x, h1, he])))
          (fun h2 => hx (Or.inl (by rw [← M.invol x, h2, ← he, M.invol])))
      { mate := fun k => eqv ⟨M.mate (eqv.symm k).1, hcl (eqv.symm k)⟩, invol := fun k => by simp [M.invol]
        no_fix := fun k h => M.no_fix (eqv.symm k).1
          (congrArg Subtype.val (eqv.injective (h.trans (eqv.apply_symm_apply k).symm))) })
    (fun _ _ => mem_univ _)
    (fun M₁ h1 M₂ h2 h => by
      have he1 := (M₁.mem_edges_iff e).mp (mem_filter.mp h1).2
      have he2 := (M₂.mem_edges_iff e).mp (mem_filter.mp h2).2
      ext i; by_cases hi : i ∈ S
      · simp only [S, mem_insert, mem_singleton] at hi; rcases hi with rfl | rfl; · rw [he1, he2]
        · rw [show M₁.mate e.1.2 = e.1.1 by rw [← he1, M₁.invol], show M₂.mate e.1.2 = e.1.1 by rw [← he2, M₂.invol]]
      · simpa using congrArg (fun M : PerfectMatching n => (eqv.symm (M.mate (eqv ⟨i, hi⟩))).1.1) h)
    (fun N _ =>
      let f : Fin (2 * (n + 1)) → Fin (2 * (n + 1)) := fun i =>
        if hi : i ∈ S then if i = e.1.1 then e.1.2 else e.1.1 else (eqv.symm (N.mate (eqv ⟨i, hi⟩))).1
      let M : PerfectMatching (n + 1) := {
        mate := f
        invol := fun i => by
          dsimp only [f]; by_cases hi : i ∈ S
          · simp only [hi, ↓reduceDIte]; by_cases h1 : i = e.1.1; · simp [S, e.2.ne.symm, h1]
            · simp [S, show i = e.1.2 by simp [S, h1] at hi; exact hi]
          · have hns : (eqv.symm (N.mate (eqv ⟨i, hi⟩))).1 ∉ S := (eqv.symm _).2; simp only [hi, hns, ↓reduceDIte]
            change (eqv.symm (N.mate (eqv (eqv.symm (N.mate (eqv ⟨i, hi⟩)))))).1 = i
            rw [eqv.apply_symm_apply, N.invol, eqv.symm_apply_apply]
        no_fix := fun i h => by
          dsimp only [f] at h; by_cases hi : i ∈ S
          · simp only [hi, ↓reduceDIte] at h; by_cases h1 : i = e.1.1 <;> simp only [h1, ↓reduceIte] at h
            · exact e.2.ne h.symm
            · exact h1 h.symm
          · simp only [hi, ↓reduceDIte] at h
            exact N.no_fix (eqv ⟨i, hi⟩) (eqv.symm.injective (Subtype.ext (by simpa using h))) }
      ⟨M, mem_filter.mpr ⟨mem_univ _, (M.mem_edges_iff e).mpr (by simp [M, f, S])⟩,
        by ext k; simp [M, f, (eqv.symm k).2]⟩)
/-- Exact matching count `|AllMatchings n| = (2n - 1)!!` (`doubleFact n`). -/
theorem card_allMatchings : ∀ n : ℕ, (AllMatchings n).card = doubleFact n
  | 0 => card_eq_one.mpr ⟨ofPerm (Equiv.refl (Fin 0)), by ext M; simp [AllMatchings]; ext i; exact Fin.elim0 i⟩
  | n + 1 => by
      let z : Fin (2 * (n + 1)) := ⟨0, by omega⟩
      rw [card_eq_sum_card_fiberwise (f := fun M : PerfectMatching (n + 1) => M.mate z) (t := univ.erase z)
          fun M _ => mem_erase.mpr ⟨M.no_fix z, mem_univ _⟩,
        sum_const_nat fun j hj => by
          have hne : z ≠ j := (mem_erase.mp hj).1.symm
          rw [show ((AllMatchings (n + 1)).filter fun M => M.mate z = j) = ((AllMatchings (n + 1)).filter fun M =>
            CardPair.mkOfNe hne ∈ M.edges) by ext M; simp [mkOfNe_mem_edges_iff],
            card_matchings_containing_edge, card_allMatchings n],
        card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin]
      simp [doubleFact, show 2 * (n + 1) - 1 = 2 * n + 1 by omega]
end PerfectMatching
open PerfectMatching
/-! ## Section 2: Pairwise-Equality Trees, `1`-Extendable Knowledge Graphs, & `Theorem 2` Lower Bound -/
/-- Adaptive pairwise-equality comparison decision tree over `2 * n` cards outputting `α`. -/
inductive EqQueryDT (n : ℕ) (α : Type*) where
  | leaf : α → EqQueryDT n α | query : CardPair n → EqQueryDT n α → EqQueryDT n α → EqQueryDT n α
namespace EqQueryDT
variable {n : ℕ} {α : Type*}
/-- Evaluate `EqQueryDT` on matching `M`: branch `tYes` on `e ∈ M.edges`, `tNo` otherwise. -/
def eval : EqQueryDT n α → PerfectMatching n → α
  | .leaf out, _ => out | .query e tYes tNo, M => if e ∈ M.edges then eval tYes M else eval tNo M
/-- Worst-case query depth of an `EqQueryDT`. -/
def depth : EqQueryDT n α → ℕ | .leaf _ => 0 | .query _ tYes tNo => 1 + max tYes.depth tNo.depth
/-- `T` solves `Memory` on matching family `ℱ` iff `T.eval M = M` for every `M ∈ ℱ`. -/
def SolvesOn (T : EqQueryDT n (PerfectMatching n)) (ℱ : Finset (PerfectMatching n)) : Prop := ∀ M ∈ ℱ, T.eval M = M
/-- Surviving matchings in `ℱ` avoiding every refused edge in `E_NO`. -/
def surviving (ℱ : Finset (PerfectMatching n)) (E_NO : Finset (CardPair n)) : Finset (PerfectMatching n) :=
  ℱ.filter fun M => Disjoint M.edges E_NO
/-- Knowledge graph `G(ℱ, E_NO)` after pruning useless edges: edges lying in `≥ 1` surviving matching. -/
def knowledgeGraph (ℱ : Finset (PerfectMatching n)) (E_NO : Finset (CardPair n)) : Finset (CardPair n) :=
  univ.filter fun e => ∃ M ∈ surviving ℱ E_NO, e ∈ M.edges
/-- Every edge of `knowledgeGraph ℱ E_NO` is `1`-extendable to a surviving perfect matching in `ℱ`. -/
theorem knowledgeGraph_one_extendable (ℱ : Finset (PerfectMatching n)) (E_NO : Finset (CardPair n))
    {e : CardPair n} (he : e ∈ knowledgeGraph ℱ E_NO) : ∃ M ∈ surviving ℱ E_NO, e ∈ M.edges := (mem_filter.mp he).2
/-- **Consistency-Preserving `NO`-Biased Adversary Walk:** Answers `NO` when avoidable, else `YES`. -/
def adversaryWalk (ℱ : Finset (PerfectMatching n)) : EqQueryDT n α → Finset (CardPair n) → α × Finset (CardPair n)
  | .leaf out, E_NO => (out, E_NO)
  | .query e tYes tNo, E_NO =>
      if (surviving ℱ (insert e E_NO)).Nonempty then adversaryWalk ℱ tNo (insert e E_NO) else adversaryWalk ℱ tYes E_NO
/-- Adversary invariant: `E_NO ⊆ E_NO'`, surviving nonempty, `|E_NO'| ≤ |E_NO| + depth`, & `YES`-redundancy. -/
theorem adversaryWalk_spec (ℱ : Finset (PerfectMatching n)) :
    ∀ (T : EqQueryDT n α) (E_NO : Finset (CardPair n)), (surviving ℱ E_NO).Nonempty →
      let res := adversaryWalk ℱ T E_NO
      E_NO ⊆ res.2 ∧ (surviving ℱ res.2).Nonempty ∧ res.2.card ≤ E_NO.card + T.depth ∧
        ∀ M ∈ surviving ℱ res.2, T.eval M = res.1
  | .leaf out, E_NO, hne => ⟨Subset.rfl, hne, by simp [adversaryWalk, depth], fun _ _ => rfl⟩
  | .query e tYes tNo, E_NO, hne => by
      dsimp only [adversaryWalk, depth]; split_ifs with hno
      · obtain ⟨hsub, hne', hcard, hev⟩ := adversaryWalk_spec ℱ tNo (insert e E_NO) hno
        refine ⟨(subset_insert e E_NO).trans hsub, hne',
          hcard.trans (by have := card_insert_le e E_NO; omega), fun M hM => ?_⟩
        have hnot : e ∉ M.edges := fun hm => (disjoint_left.mp (mem_filter.mp hM).2 hm) (hsub (mem_insert_self e E_NO))
        simp [eval, hnot, hev M hM]
      · obtain ⟨hsub, hne', hcard, hev⟩ := adversaryWalk_spec ℱ tYes E_NO hne
        refine ⟨hsub, hne', hcard.trans (by omega), fun M hM => ?_⟩
        have hmem : e ∈ M.edges := by by_contra hnot; exact hno ⟨M, mem_filter.mpr
          ⟨(mem_filter.mp hM).1, disjoint_insert_right.mpr ⟨hnot, (mem_filter.mp hM).2.mono_right hsub⟩⟩⟩
        simp [eval, hmem, hev M hM]
/-- Unified `1`-extendability involution bound: unique survival forces `|E_all| - n ≤ 2 |E_NO|`. -/
theorem unique_surviving_involution_lb {ℱ : Finset (PerfectMatching n)} {E_all E_NO : Finset (CardPair n)}
    {M : PerfectMatching n} (hM : M ∈ surviving ℱ E_NO) (hsubM : M.edges ⊆ E_all)
    (hswap : ∀ e ∈ E_all, (he : e ∉ M.edges) → M.swapPair he ∈ ℱ)
    (huniq : ∀ M' ∈ surviving ℱ E_NO, M' = M) : E_all.card - n ≤ 2 * E_NO.card := by
  have hdisj := (mem_filter.mp hM).2
  have hcov : ∀ e ∈ E_all \ M.edges, e ∈ E_NO ∨ M.swapInvolution e ∈ E_NO := fun e he => by
    by_contra hnone; push Not at hnone
    have heA := (mem_sdiff.mp he).1; have heN := (mem_sdiff.mp he).2
    have hM'surv : M.swapPair heN ∈ surviving ℱ E_NO := mem_filter.mpr ⟨hswap e heA heN,
      (M.edges_swapPair_subset heN |> Disjoint.mono_left)
        (disjoint_insert_left.mpr ⟨hnone.1, disjoint_insert_left.mpr ⟨hnone.2, hdisj⟩⟩)⟩
    exact heN (huniq _ hM'surv ▸ M.mem_edges_swapPair_self heN)
  have h2 := card_le_two_mul_of_involution_cover (E_all \ M.edges) E_NO M.swapInvolution
    (fun e _ => M.swapInvolution_invol e) hcov
  rwa [card_sdiff_of_subset hsubM, M.card_edges] at h2
/-- **Bipartite `1`-Extendability Bound (`K_{n,n} \ E_NO`):** Unique survival forces `C(n, 2) ≤ |E_NO|`. -/
theorem bipartite_unique_surviving_card_ge {M : PerfectMatching n} {E_NO : Finset (CardPair n)}
    (hM : M ∈ surviving (BipartiteMatchings n) E_NO)
    (huniq : ∀ M' ∈ surviving (BipartiteMatchings n) E_NO, M' = M) : choose n 2 ≤ E_NO.card := by
  have hB := (mem_filter.mp (mem_filter.mp hM).1).2
  have h2 := unique_surviving_involution_lb (E_all := univ.filter fun e : CardPair n => e.isBipartite) hM
    (fun e he => mem_filter.mpr ⟨mem_univ _, hB.mem_edges_isBipartite he⟩)
    (fun e he heN => mem_filter.mpr ⟨mem_univ _, swapPair_isBipartite hB heN (mem_filter.mp he).2⟩) huniq
  rw [CardPair.card_bipartite_eq] at h2; rw [Nat.choose_two_right]; rcases n with _ | n; · simp
  · rw [show (n + 1) ^ 2 = (n + 1) * n + (n + 1) by ring, Nat.add_sub_cancel] at h2
    rw [show n + 1 - 1 = n by omega]; omega
/-- **General `1`-Extendability Bound (`K_{2n} \ E_NO`):** Unique survival forces `n * (n - 1) ≤ |E_NO|`. -/
theorem general_unique_surviving_card_ge {M : PerfectMatching n} {E_NO : Finset (CardPair n)}
    (hM : M ∈ surviving (AllMatchings n) E_NO)
    (huniq : ∀ M' ∈ surviving (AllMatchings n) E_NO, M' = M) : n * (n - 1) ≤ E_NO.card := by
  have h2 := unique_surviving_involution_lb (E_all := univ) hM (subset_univ _) (fun _ _ _ => mem_univ _) huniq
  rw [CardPair.card_univ_eq] at h2; rcases n with _ | n; · simp
  · rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, show (n + 1) * (2 * n + 1) = 2 * ((n + 1) * n) + (n + 1) by ring,
      Nat.add_sub_cancel] at h2; rw [show n + 1 - 1 = n by omega]; omega
/-- **`Theorem 2` Bipartite Lower Bound:** Solving `BipartiteMatchings n` requires `≥ C(n, 2)` queries. -/
theorem cc18_thm2_eqQuery_bipartite_lb (T : EqQueryDT n (PerfectMatching n))
    (hSol : T.SolvesOn (BipartiteMatchings n)) : choose n 2 ≤ T.depth := by
  obtain ⟨_, ⟨M, hM⟩, hcard, hev⟩ := adversaryWalk_spec (BipartiteMatchings n) T ∅ ⟨ofPerm (Equiv.refl (Fin n)),
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ofPerm_isBipartite _⟩, disjoint_empty_right _⟩⟩
  exact (bipartite_unique_surviving_card_ge hM fun M' hM' => (hSol M' (mem_filter.mp hM').1).symm.trans
    ((hev M' hM').trans ((hev M hM).symm.trans (hSol M (mem_filter.mp hM).1)))).trans (by simpa using hcard)
/-- **`Theorem 2` General Lower Bound:** Solving `AllMatchings n` requires `≥ n * (n - 1)` queries. -/
theorem cc18_thm2_eqQuery_general_lb (T : EqQueryDT n (PerfectMatching n))
    (hSol : T.SolvesOn (AllMatchings n)) : n * (n - 1) ≤ T.depth := by
  obtain ⟨_, ⟨M, hM⟩, hcard, hev⟩ := adversaryWalk_spec (AllMatchings n) T ∅
    ⟨ofPerm (Equiv.refl (Fin n)), mem_filter.mpr ⟨mem_univ _, disjoint_empty_right _⟩⟩
  exact (general_unique_surviving_card_ge hM fun M' hM' => (hSol M' (mem_filter.mp hM').1).symm.trans
    ((hev M' hM').trans ((hev M hM).symm.trans (hSol M (mem_filter.mp hM).1)))).trans (by simpa using hcard)
/-! ## Section 3: Sharp `C(n, 2)` Upper Bound & `ValQueryDT` (`2n - 1`) Separation -/
/-- Reconstruct a `PerfectMatching n` from a candidate involution `f`, falling back to `ofPerm 1`. -/
def mkMatchingOrDefault (f : Fin (2 * n) → Fin (2 * n)) : PerfectMatching n :=
  if h : (∀ i, f (f i) = i) ∧ (∀ i, f i ≠ i) then ⟨f, h.1, h.2⟩ else ofPerm (Equiv.refl (Fin n))
private theorem mkMatchingOrDefault_eq (M : PerfectMatching n) : mkMatchingOrDefault M.mate = M := by
  simp [mkMatchingOrDefault, M.invol, M.no_fix]
private def assignPair (f : Fin (2 * n) → Fin (2 * n)) (a b : Fin (2 * n)) :=
  Function.update (Function.update f a b) b a
/-- Pair `l` against candidate list `cands` using `≤ cands.length - 1` queries, erasing match from `R0`. -/
def matchFromList (l : Fin (2 * n)) (R0 : List (Fin (2 * n)))
    (cont : Fin (2 * n) → List (Fin (2 * n)) → EqQueryDT n α) : List (Fin (2 * n)) → EqQueryDT n α
  | [] => cont l R0 | [r] => cont r (R0.erase r)
  | r :: r' :: rest => if h : l ≠ r then
      .query (CardPair.mkOfNe h) (cont r (R0.erase r)) (matchFromList l R0 cont (r' :: rest)) else cont r (R0.erase r)
private theorem matchFromList_depth_le (l : Fin (2 * n)) (R0 : List (Fin (2 * n)))
    (cont : Fin (2 * n) → List (Fin (2 * n)) → EqQueryDT n α) (d : ℕ) : ∀ cands : List (Fin (2 * n)),
      (∀ r ∈ cands, (cont r (R0.erase r)).depth ≤ d) →
      cands ≠ [] → (matchFromList l R0 cont cands).depth ≤ (cands.length - 1) + d
  | [], _, hne => (hne rfl).elim | [r], hc, _ => by simpa [matchFromList] using hc r List.mem_cons_self
  | r :: r' :: rest, hc, _ => by
      dsimp only [matchFromList]; split_ifs with h
      · have h1 := hc r List.mem_cons_self; simp only [depth, List.length_cons]
        have h2 := matchFromList_depth_le l R0 cont d (r' :: rest)
          (fun u hu => hc u (List.mem_cons_of_mem _ hu)) (List.cons_ne_nil _ _)
        simp only [List.length_cons] at h2; omega
      · have h1 := hc r List.mem_cons_self; simp only [List.length_cons]; omega
private theorem matchFromList_eval (l : Fin (2 * n)) (R0 : List (Fin (2 * n)))
    (cont : Fin (2 * n) → List (Fin (2 * n)) → EqQueryDT n α) (M : PerfectMatching n) :
    ∀ cands : List (Fin (2 * n)), M.mate l ∈ cands → (∀ r ∈ cands, l ≠ r) →
      (matchFromList l R0 cont cands).eval M = (cont (M.mate l) (R0.erase (M.mate l))).eval M
  | [], hm, _ => by simp at hm
  | [r], hm, _ => by rw [show M.mate l = r by simpa using hm]; rfl
  | r :: r' :: rest, hm, hne => by
      have hlr : l ≠ r := hne r List.mem_cons_self; by_cases hmr : M.mate l = r
      · simp [matchFromList, hlr, eval, (M.mkOfNe_mem_edges_iff hlr).mpr hmr, hmr]
      · have hnot : CardPair.mkOfNe hlr ∉ M.edges := mt (M.mkOfNe_mem_edges_iff hlr).mp hmr
        rw [show (matchFromList l R0 cont (r :: r' :: rest)).eval M = (matchFromList l R0 cont (r' :: rest)).eval M by
          simp [matchFromList, hlr, eval, hnot]]
        exact matchFromList_eval l R0 cont M (r' :: rest) ((List.mem_cons.mp hm).resolve_left hmr)
          fun u hu => hne u (List.mem_cons_of_mem _ hu)
/-- Constructive bipartite `EqQueryDT` matching `L` against `R` in `C(|L|, 2)` queries. -/
def bipartiteSolverAux : List (Fin (2 * n)) → List (Fin (2 * n)) → (Fin (2 * n) → Fin (2 * n)) →
    EqQueryDT n (PerfectMatching n)
  | [], _, f => .leaf (mkMatchingOrDefault f)
  | l :: ls, R, f => matchFromList l R (fun r rem => bipartiteSolverAux ls rem (assignPair f l r)) R
/-- Constructive `C(n, 2)`-query pairwise-equality tree solving `BipartiteMatchings n`. -/
def bipartiteSolverDT (n : ℕ) : EqQueryDT n (PerfectMatching n) :=
  bipartiteSolverAux ((List.finRange n).map fun i => ⟨i.1, by omega⟩)
    ((List.finRange n).map fun i => ⟨n + i.1, by omega⟩) id
private theorem bipartiteSolverAux_spec :
    ∀ (L R : List (Fin (2 * n))) (f : Fin (2 * n) → Fin (2 * n)), L.length = R.length →
      (bipartiteSolverAux L R f).depth ≤ choose L.length 2 ∧
      ∀ M : PerfectMatching n, L.Nodup → R.Nodup → (∀ l ∈ L, ∀ r ∈ R, l ≠ r) → (∀ l ∈ L, M.mate l ∈ R) →
        (∀ i, i ∉ L → i ∉ R → f i = M.mate i) → (bipartiteSolverAux L R f).eval M = M
  | [], R, f, hlen => by
      have hR := List.eq_nil_of_length_eq_zero hlen.symm; subst hR
      exact ⟨by simp [bipartiteSolverAux, depth], fun M _ _ _ _ hEq => by
        simp only [bipartiteSolverAux, eval]
        rw [show f = M.mate from funext fun i => hEq i (by simp) (by simp), mkMatchingOrDefault_eq]⟩
  | l :: ls, R, f, hlen => by
      have hRne : R ≠ [] := fun h => by subst h; simp at hlen
      refine ⟨(matchFromList_depth_le l R _ (choose ls.length 2) R (fun r hr =>
          (bipartiteSolverAux_spec ls (R.erase r) (assignPair f l r) (by
            rw [List.length_erase_of_mem hr]; simp at hlen; omega)).1) hRne).trans (by
          rw [← hlen, List.length_cons, Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]),
        fun M hndL hndR hdisj hmate hEq => ?_⟩
      obtain ⟨hl_not, hndLs⟩ := List.nodup_cons.mp hndL; dsimp only [bipartiteSolverAux]
      rw [matchFromList_eval l R _ M R (hmate l List.mem_cons_self) (fun r hr => hdisj l List.mem_cons_self r hr)]
      refine (bipartiteSolverAux_spec ls (R.erase (M.mate l)) (assignPair f l (M.mate l))
          (by rw [List.length_erase_of_mem (hmate l List.mem_cons_self)]; simp at hlen; omega)).2
        M hndLs (hndR.erase _) (fun u hu v hv => hdisj u (List.mem_cons_of_mem _ hu) v (List.mem_of_mem_erase hv))
        (fun u hu => (List.mem_erase_of_ne fun (he : M.mate u = M.mate l) => hl_not (M.mate_injective he ▸ hu)).mpr
          (hmate u (List.mem_cons_of_mem _ hu))) fun i hiL hiR => ?_
      by_cases hil : i = l; · subst hil; simp [assignPair, (M.no_fix i).symm]
      · by_cases him : i = M.mate l; · subst him; simp [assignPair, M.invol]
        · simp only [assignPair, Function.update_of_ne him, Function.update_of_ne hil]
          exact hEq i (by simp [hil, hiL]) fun hiR0 => hiR ((List.mem_erase_of_ne him).mpr hiR0)
/-- **Sharp `Theorem 2` Bipartite Upper Bound:** `bipartiteSolverDT n` solves `BipartiteMatchings n` in `≤ C(n, 2)`. -/
theorem cc18_thm2_eqQuery_bipartite_ub (n : ℕ) :
    (bipartiteSolverDT n).depth ≤ choose n 2 ∧ (bipartiteSolverDT n).SolvesOn (BipartiteMatchings n) := by
  let L : List (Fin (2 * n)) := (List.finRange n).map fun i => ⟨i.1, by omega⟩
  let R : List (Fin (2 * n)) := (List.finRange n).map fun i => ⟨n + i.1, by omega⟩
  have hspec := bipartiteSolverAux_spec L R id (by simp [L, R])
  refine ⟨by simpa [bipartiteSolverDT, L] using hspec.1, fun M hM => hspec.2 M
    ((List.nodup_finRange n).map fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    ((List.nodup_finRange n).map fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun l hl r hr h => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
      have := congrArg Fin.val h; dsimp at this; omega)
    (fun l hl => by
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hl; have h1 := ((mem_filter.mp hM).2 ⟨a.1, by omega⟩).mp a.2
      exact List.mem_map.mpr ⟨⟨(M.mate ⟨a.1, by omega⟩).1 - n, by omega⟩, List.mem_finRange _,
        Fin.ext (by dsimp; omega)⟩)
    (fun i hiL hiR => if hi : i.1 < n then
        (hiL (List.mem_map.mpr ⟨⟨i.1, hi⟩, List.mem_finRange _, Fin.ext rfl⟩)).elim
      else (hiR (List.mem_map.mpr ⟨⟨i.1 - n, by omega⟩, List.mem_finRange _, Fin.ext (by dsimp; omega)⟩)).elim)⟩
end EqQueryDT
/-- Adaptive value-query decision tree over `2 * n` cards taking values in `Fin R`. -/
inductive ValQueryDT (n R : ℕ) (α : Type*) where
  | leaf : α → ValQueryDT n R α | query : Fin (2 * n) → (Fin R → ValQueryDT n R α) → ValQueryDT n R α
namespace ValQueryDT
variable {n R : ℕ} {α : Type*}
/-- Evaluate a `ValQueryDT` on a card-value tuple `x : Fin (2 * n) → Fin R`. -/
def eval : ValQueryDT n R α → (Fin (2 * n) → Fin R) → α
  | .leaf out, _ => out | .query q k, x => eval (k (x q)) x
/-- Worst-case value-query depth. -/
def depth : ValQueryDT n R α → ℕ
  | .leaf _ => 0 | .query _ k => 1 + (univ : Finset (Fin R)).sup fun a => (k a).depth
/-- `x : Fin (2 * n) → Fin R` is a valid Memory deck realizing matching `M`. -/
def IsDeckOf (x : Fin (2 * n) → Fin R) (M : PerfectMatching n) : Prop :=
  ∀ i j : Fin (2 * n), x i = x j ↔ i = j ∨ M.mate i = j
/-- `T` solves `Memory` under value queries iff `T.eval x = M` on every valid deck `x` of `M`. -/
def SolvesVal (T : ValQueryDT n R (PerfectMatching n)) : Prop :=
  ∀ (M : PerfectMatching n) (x : Fin (2 * n) → Fin R), IsDeckOf x M → T.eval x = M
private theorem deck_unique_from_prefix (hn : 1 ≤ n) {M₁ M₂ : PerfectMatching n} {x₁ x₂ : Fin (2 * n) → Fin R}
    (h1 : IsDeckOf x₁ M₁) (h2 : IsDeckOf x₂ M₂) (hag : ∀ i : Fin (2 * n), i.1 < 2 * n - 1 → x₁ i = x₂ i) :
    M₁ = M₂ := by
  let last : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
  have hlt_eq : ∀ i : Fin (2 * n), i.1 < 2 * n - 1 → M₁.mate i = M₂.mate i := fun i hi => by
    by_cases hm1 : (M₁.mate i).1 < 2 * n - 1
    · exact ((h2 _ _).mp ((hag i hi).symm.trans (((h1 _ _).mpr (Or.inr rfl)).trans (hag _ hm1)))).resolve_left
        (M₁.no_fix i).symm |>.symm
    · have hm1e : M₁.mate i = last := Fin.ext (by have := (M₁.mate i).2; dsimp [last]; omega)
      by_cases hm2 : (M₂.mate i).1 < 2 * n - 1
      · have := congrArg Fin.val (((h1 _ _).mp ((hag i hi).trans (((h2 _ _).mpr (Or.inr rfl)).trans
          (hag _ hm2).symm))).resolve_left (M₂.no_fix i).symm); rw [hm1e] at this; dsimp [last] at this; omega
      · exact hm1e.trans (Fin.ext (by have := (M₂.mate i).2; dsimp [last]; omega)).symm
  ext i; by_cases hi : i.1 < 2 * n - 1; · exact congrArg Fin.val (hlt_eq i hi)
  · have hil : i = last := Fin.ext (by have := i.2; dsimp [last]; omega); subst hil
    have hu_lt : (M₁.mate last).1 < 2 * n - 1 := by
      have : (M₁.mate last).1 ≠ 2 * n - 1 := fun hc => M₁.no_fix last (Fin.ext hc); have := (M₁.mate last).2; omega
    have hu := hlt_eq (M₁.mate last) hu_lt; rw [M₁.invol] at hu
    exact congrArg Fin.val (by have := congrArg M₂.mate hu; simpa [M₂.invol] using this.symm)
private def queryPrefix (f : (Fin (2 * n) → Fin R) → α) : ℕ → (Fin (2 * n) → Fin R) → ValQueryDT n R α
  | 0, vals => .leaf (f vals)
  | k + 1, vals => if hk : k < 2 * n then .query ⟨k, hk⟩ fun v => queryPrefix f k (Function.update vals ⟨k, hk⟩ v)
      else .leaf (f vals)
private theorem queryPrefix_spec (f : (Fin (2 * n) → Fin R) → α) :
    ∀ (k : ℕ) (vals : Fin (2 * n) → Fin R), k ≤ 2 * n → (queryPrefix f k vals).depth ≤ k ∧
      ∀ x : Fin (2 * n) → Fin R, (queryPrefix f k vals).eval x = f (fun i => if i.1 < k then x i else vals i)
  | 0, vals, _ => ⟨le_rfl, fun _ => by simp [queryPrefix, eval]⟩
  | k + 1, vals, hkle => by
      have hk : k < 2 * n := by omega
      rw [queryPrefix]; simp only [hk, ↓reduceDIte]
      refine ⟨by simp only [depth]; have hs : ((univ : Finset (Fin R)).sup fun a =>
            (queryPrefix f k (Function.update vals ⟨k, hk⟩ a)).depth) ≤ k :=
          Finset.sup_le fun a _ => (queryPrefix_spec f k _ (by omega)).1; omega, fun x => ?_⟩
      dsimp only [eval]; rw [(queryPrefix_spec f k _ (by omega)).2 x]; congr 1; funext i
      by_cases hlt : i.1 < k; · simp [hlt, show i.1 < k + 1 by omega]
      · by_cases he : i.1 = k; · have hi : i = ⟨k, hk⟩ := Fin.ext he; subst hi; simp
        · simp [hlt, show i ≠ ⟨k, hk⟩ from fun hc => he (congrArg Fin.val hc), show ¬ i.1 < k + 1 by omega]
/-- **Sharp Value-Query Upper Bound (`cc18_valQuery_ub`):** `2 * n - 1` value queries suffice for `Memory`. -/
theorem cc18_valQuery_ub {n R : ℕ} (hn : 1 ≤ n) (hR : 1 ≤ R) :
    ∃ T : ValQueryDT n R (PerfectMatching n), T.depth ≤ 2 * n - 1 ∧ T.SolvesVal := by
  classical
  let v0 : Fin R := ⟨0, by omega⟩
  let dec (vals : Fin (2 * n) → Fin R) : PerfectMatching n :=
    if h : ∃ M : PerfectMatching n, ∃ x, IsDeckOf x M ∧ ∀ i : Fin (2 * n), i.1 < 2 * n - 1 → x i = vals i
    then h.choose else ofPerm (Equiv.refl (Fin n))
  refine ⟨queryPrefix dec (2 * n - 1) (fun _ => v0), (queryPrefix_spec dec _ _ (by omega)).1, fun M x hx => ?_⟩
  rw [(queryPrefix_spec dec _ _ (by omega)).2 x]; dsimp only [dec]
  have hex : ∃ M' : PerfectMatching n, ∃ x', IsDeckOf x' M' ∧
      ∀ i : Fin (2 * n), i.1 < 2 * n - 1 → x' i = if i.1 < 2 * n - 1 then x i else v0 :=
    ⟨M, x, hx, fun i hi => by simp [hi]⟩
  simp only [hex, ↓reduceDIte]; obtain ⟨x', hx', hag⟩ := hex.choose_spec
  exact deck_unique_from_prefix hn hx' hx fun i hi => by simpa [hi] using hag i hi
private def foldVal (hR : n ≤ R) (hn : 1 ≤ n) (idx : ℕ) : Fin R :=
  if h : idx < n then ⟨idx, by omega⟩ else if h2 : idx < 2 * n then ⟨idx - n, by omega⟩ else ⟨0, by omega⟩
/-- Permutation-based spread-first value adversary tracking `k` queried slots inside `e : Perm (Fin (2n))`. -/
def permWalk (hR : n ≤ R) (hn : 1 ≤ n) :
    ValQueryDT n R α → ℕ → Equiv.Perm (Fin (2 * n)) → α × ℕ × Equiv.Perm (Fin (2 * n))
  | .leaf out, k, e => (out, k, e)
  | .query q cont, k, e => if (e.symm q).1 < k then permWalk hR hn (cont (foldVal hR hn (e.symm q).1)) k e
      else if hk : k < 2 * n then permWalk hR hn (cont (foldVal hR hn k)) (k + 1)
        ((Equiv.swap ⟨k, hk⟩ (e.symm q)).trans e) else permWalk hR hn (cont (foldVal hR hn 0)) k e
private theorem permWalk_spec (hR : n ≤ R) (hn : 1 ≤ n) :
    ∀ (T : ValQueryDT n R α) (k : ℕ) (e : Equiv.Perm (Fin (2 * n))), k + T.depth ≤ 2 * n →
      let res := permWalk hR hn T k e
      k ≤ res.2.1 ∧ res.2.1 ≤ k + T.depth ∧ (∀ i : Fin (2 * n), i.1 < k → res.2.2 i = e i) ∧
        ∀ (x : Fin (2 * n) → Fin R), (∀ i : Fin (2 * n), i.1 < res.2.1 → x (res.2.2 i) = foldVal hR hn i.1) →
          T.eval x = res.1
  | .leaf out, k, e, _ => ⟨le_rfl, by simp [permWalk, depth], fun _ _ => rfl, fun _ _ => rfl⟩
  | .query q cont, k, e, hbd => by
      simp only [depth] at hbd
      have hsup : ∀ v : Fin R, (cont v).depth ≤ (univ : Finset (Fin R)).sup fun a => (cont a).depth :=
        fun v => le_sup (f := fun a => (cont a).depth) (mem_univ v)
      dsimp only [permWalk]; by_cases hlt : (e.symm q).1 < k
      · simp only [hlt, ↓reduceIte]; set v := foldVal hR hn (e.symm q).1; have hkv := hsup v
        obtain ⟨hk1, hk2, hfix, hev⟩ := permWalk_spec hR hn (cont v) k e (by omega)
        refine ⟨hk1, by simp only [depth]; omega, hfix, fun x hx => ?_⟩
        have hxq := hx (e.symm q) (lt_of_lt_of_le hlt hk1); rw [hfix (e.symm q) hlt, e.apply_symm_apply] at hxq
        simpa [eval, hxq] using hev x hx
      · have hk : k < 2 * n := by omega
        simp only [hlt, hk, ↓reduceIte, ↓reduceDIte]; set v := foldVal hR hn k; have hkv := hsup v
        set e1 := (Equiv.swap ⟨k, hk⟩ (e.symm q)).trans e
        obtain ⟨hk1, hk2, hfix, hev⟩ := permWalk_spec hR hn (cont v) (k + 1) e1 (by omega)
        refine ⟨by omega, by simp only [depth]; omega, fun i hi => (hfix i (by omega)).trans (by
          simp [e1, Equiv.swap_apply_of_ne_of_ne (show i ≠ ⟨k, hk⟩ from fun h => by
            have := congrArg Fin.val h; dsimp at this; omega) (show i ≠ e.symm q from fun h => by
            have := congrArg Fin.val h; omega)]), fun x hx => ?_⟩
        have hxq := hx ⟨k, hk⟩ (by dsimp; omega)
        rw [hfix ⟨k, hk⟩ (by dsimp; omega), show e1 ⟨k, hk⟩ = q by simp [e1]] at hxq; simpa [eval, hxq] using hev x hx
/-- **Sharp Value-Query Lower Bound (`cc18_valQuery_lb`):** For `n ≥ 2, R ≥ n`, solving `Memory` needs `≥ 2n - 1`. -/
theorem cc18_valQuery_lb {n R : ℕ} (hn : 2 ≤ n) (hR : n ≤ R) (T : ValQueryDT n R (PerfectMatching n))
    (hSol : T.SolvesVal) : 2 * n - 1 ≤ T.depth := by
  by_contra hlt; push Not at hlt; have hn1 : 1 ≤ n := by omega
  obtain ⟨_, hk2, _, hev⟩ := permWalk_spec hR hn1 T 0 (Equiv.refl _) (by omega)
  let res := permWalk hR hn1 T 0 (Equiv.refl _); let k' := res.2.1; let e := res.2.2
  have hk'_le : k' ≤ 2 * n - 2 := by dsimp only [k', res]; omega
  let M0 : PerfectMatching n := ofPerm (Equiv.refl (Fin n)); let x0 : Fin (2 * n) → Fin R := fun i => foldVal hR hn1 i.1
  have hx0_deck : IsDeckOf x0 M0 := fun i j => by
    have hi := i.2; have hj := j.2; dsimp only [x0, foldVal, M0, ofPerm]
    by_cases h1 : i.1 < n <;> by_cases h2 : j.1 < n <;>
      simp only [h1, h2, hi, hj, ↓reduceDIte, Fin.ext_iff, Equiv.refl_apply, Equiv.refl_symm] <;> omega
  have hdeck_conj : ∀ {M : PerfectMatching n} {x : Fin (2 * n) → Fin R} (π : Equiv.Perm (Fin (2 * n))),
      IsDeckOf x M → IsDeckOf (x ∘ π) (M.conj π) := fun π hd i j => (hd (π i) (π j)).trans
    ⟨fun h => h.elim (fun h1 => Or.inl (π.injective h1)) fun h2 => Or.inr (by simp [conj, h2]),
     fun h => h.elim (fun h1 => Or.inl (by rw [h1]))
       fun h2 => Or.inr (by simp only [conj] at h2; rw [← h2, π.apply_symm_apply])⟩
  let x₁ := x0 ∘ e.symm; let M₁ := M0.conj e.symm; let u := e ⟨2 * n - 2, by omega⟩; let v := e ⟨2 * n - 1, by omega⟩
  let τ : Equiv.Perm (Fin (2 * n)) := Equiv.swap u v; let x₂ := x₁ ∘ τ; let M₂ := M₁.conj τ
  have hne_uv : ∀ a : Fin (2 * n), a.1 < 2 * n - 2 → e a ≠ u ∧ e a ≠ v := fun a ha =>
    ⟨fun h => by have := congrArg Fin.val (e.injective h); dsimp at this; omega,
     fun h => by have := congrArg Fin.val (e.injective h); dsimp at this; omega⟩
  have hag1 : ∀ i : Fin (2 * n), i.1 < k' → x₁ (e i) = foldVal hR hn1 i.1 := fun i _ => by simp [x₁, x0]
  have hag2 : ∀ i : Fin (2 * n), i.1 < k' → x₂ (e i) = foldVal hR hn1 i.1 := fun i hi => by
    have ⟨h1, h2⟩ := hne_uv i (by omega); simpa [x₂, τ, Equiv.swap_apply_of_ne_of_ne h1 h2] using hag1 i hi
  have hMeq : M₁ = M₂ := (hSol M₁ x₁ (hdeck_conj e.symm hx0_deck)).symm.trans
    ((hev x₁ hag1).trans ((hev x₂ hag2).symm.trans (hSol M₂ x₂ (hdeck_conj τ (hdeck_conj e.symm hx0_deck)))))
  have hm1 : M₁.mate u = e ⟨n - 2, by omega⟩ := by
    simp [M₁, conj, u, M0, ofPerm, show ¬ (2 * n - 2 < n) by omega, show 2 * n - 2 - n = n - 2 by omega]
  have hm1v : M₁.mate v = e ⟨n - 1, by omega⟩ := by
    simp [M₁, conj, v, M0, ofPerm, show ¬ (2 * n - 1 < n) by omega, show 2 * n - 1 - n = n - 1 by omega]
  have hm2 : M₂.mate u = e ⟨n - 1, by omega⟩ :=
    have ⟨h1, h2⟩ := hne_uv ⟨n - 1, by omega⟩ (by dsimp; omega)
    by simp [M₂, conj, τ, hm1v, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have := congrArg (fun M : PerfectMatching n => (e.symm (M.mate u)).1) hMeq
  rw [hm1, hm2, e.symm_apply_apply, e.symm_apply_apply] at this; dsimp at this; omega
end ValQueryDT
/-! ## Section 4: Blind-Player `(S, T)` Model (`Proposition 1` & `[CC18-E3]` `Theorem 2`) -/
/-- Blind-Player `(s, T)` strategy remembering `≤ s` card indices and querying only equality with `memSet st`. -/
structure BlindPlayerStrategy (n s : ℕ) (St : Type*) where
  init : St
  memSet : St → Finset (Fin (2 * n))
  mem_card_le : ∀ st, (memSet st).card ≤ s
  chooseCard : ℕ → St → Fin (2 * n)
  step : ℕ → St → Finset (Fin (2 * n)) → St
  finish : St → PerfectMatching n
namespace BlindPlayerStrategy
variable {n s : ℕ} {St : Type*}
/-- Run `B` for `t` steps on matching `M`: at step `k`, oracle reveals `{w ∈ memSet st | M.eqOracle c w}`. -/
def run (B : BlindPlayerStrategy n s St) (M : PerfectMatching n) : ℕ → St
  | 0 => B.init
  | k + 1 => let st := B.run M k; B.step k st ((B.memSet st).filter fun w => M.eqOracle (B.chooseCard k st) w = true)
private def runFrom (B : BlindPlayerStrategy n s St) (M : PerfectMatching n) : ℕ → ℕ → St → St
  | _, 0, st => st
  | k, rem + 1, st =>
      B.runFrom M (k + 1) rem (B.step k st ((B.memSet st).filter fun w => M.eqOracle (B.chooseCard k st) w = true))
private theorem runFrom_run (B : BlindPlayerStrategy n s St) (M : PerfectMatching n) :
    ∀ rem k, B.runFrom M k rem (B.run M k) = B.run M (k + rem)
  | 0, _ => rfl
  | rem + 1, k => by rw [runFrom, ← run, runFrom_run B M rem (k + 1), show k + 1 + rem = k + (rem + 1) by omega]
/-- `B` solves `Memory` on family `ℱ` in `T` card examinations. -/
def SolvesIn (B : BlindPlayerStrategy n s St) (T : ℕ) (ℱ : Finset (PerfectMatching n)) : Prop :=
  ∀ M ∈ ℱ, B.finish (B.run M T) = M
private def scanMem {α : Type*} (c : Fin (2 * n)) (cont : Finset (Fin (2 * n)) → EqQueryDT n α) :
    List (Fin (2 * n)) → Finset (Fin (2 * n)) → EqQueryDT n α
  | [], hits => cont hits
  | w :: ws, hits => if h : c = w then scanMem c cont ws (insert w hits)
      else .query (CardPair.mkOfNe h) (scanMem c cont ws (insert w hits)) (scanMem c cont ws hits)
private theorem scanMem_spec {α : Type*} (c : Fin (2 * n)) (cont : Finset (Fin (2 * n)) → EqQueryDT n α) (d : ℕ)
    (hd : ∀ hits, (cont hits).depth ≤ d) : ∀ (ws : List (Fin (2 * n))) (hits : Finset (Fin (2 * n))),
      (scanMem c cont ws hits).depth ≤ ws.length + d ∧
      ∀ M : PerfectMatching n, (scanMem c cont ws hits).eval M =
        (cont (hits ∪ ws.toFinset.filter fun w => M.eqOracle c w = true)).eval M
  | [], hits => ⟨by simpa [scanMem] using hd hits, fun _ => by simp [scanMem]⟩
  | w :: ws, hits => by
      dsimp only [scanMem]; split_ifs with h
      · subst h; obtain ⟨hdp, hev⟩ := scanMem_spec c cont d hd ws (insert c hits)
        refine ⟨by simp; omega, fun M => (hev M).trans (congrArg (fun S => (cont S).eval M) ?_)⟩
        ext x; simp only [mem_union, mem_insert, mem_filter, List.toFinset_cons, PerfectMatching.eqOracle,
          decide_eq_true_eq]; tauto
      · obtain ⟨hd1, he1⟩ := scanMem_spec c cont d hd ws (insert w hits)
        obtain ⟨hd2, he2⟩ := scanMem_spec c cont d hd ws hits
        refine ⟨by simp [EqQueryDT.depth]; omega, fun M => ?_⟩
        dsimp only [EqQueryDT.eval]; by_cases hm : CardPair.mkOfNe h ∈ M.edges
        · simp only [hm, ↓reduceIte]; refine (he1 M).trans (congrArg (fun S => (cont S).eval M) ?_); ext x
          have hcw : M.eqOracle c w = true := by simp [PerfectMatching.eqOracle, (M.mkOfNe_mem_edges_iff h).mp hm]
          exact (eq_or_ne x w).elim (fun hxw => by subst hxw; simp [hcw]) (fun hxw => by simp [hxw])
        · simp only [hm, ↓reduceIte]; refine (he2 M).trans (congrArg (fun S => (cont S).eval M) ?_); ext x
          have hcw : M.eqOracle c w ≠ true := by
            simp [PerfectMatching.eqOracle, h]; exact mt (M.mkOfNe_mem_edges_iff h).mpr hm
          exact (eq_or_ne x w).elim (fun hxw => by subst hxw; simp [hcw]) (fun hxw => by simp [hxw])
/-- Compile `rem` remaining steps of `B` from `(k, st)` into an `EqQueryDT` of depth `≤ s * rem`. -/
noncomputable def compileFrom (B : BlindPlayerStrategy n s St) : ℕ → ℕ → St → EqQueryDT n (PerfectMatching n)
  | _, 0, st => .leaf (B.finish st)
  | k, rem + 1, st =>
      scanMem (B.chooseCard k st) (fun hits => B.compileFrom (k + 1) rem (B.step k st hits)) (B.memSet st).toList ∅
/-- Compile a `T`-step capacity-`s` Blind Player strategy into an `EqQueryDT` of depth `≤ s * T`. -/
noncomputable def compileToEqDT (B : BlindPlayerStrategy n s St) (T : ℕ) := B.compileFrom 0 T B.init
private theorem compileFrom_spec (B : BlindPlayerStrategy n s St) :
    ∀ (rem k : ℕ) (st : St), (B.compileFrom k rem st).depth ≤ s * rem ∧
      ∀ M : PerfectMatching n, (B.compileFrom k rem st).eval M = B.finish (B.runFrom M k rem st)
  | 0, _, _ => ⟨by simp [compileFrom, EqQueryDT.depth], fun _ => rfl⟩
  | rem + 1, k, st => by
      dsimp only [compileFrom]
      have hsc := scanMem_spec (B.chooseCard k st) (fun hits => B.compileFrom (k + 1) rem (B.step k st hits))
        (s * rem) (fun hits => (B.compileFrom_spec rem (k + 1) (B.step k st hits)).1) (B.memSet st).toList ∅
      have hlen : (B.memSet st).toList.length ≤ s := (length_toList _).symm ▸ B.mem_card_le st
      refine ⟨hsc.1.trans (by rw [Nat.mul_succ]; omega), fun M => ?_⟩
      rw [hsc.2 M, (B.compileFrom_spec rem (k + 1) _).2 M, runFrom,
        show (∅ ∪ (B.memSet st).toList.toFinset.filter fun w => M.eqOracle (B.chooseCard k st) w = true) =
          (B.memSet st).filter fun w => M.eqOracle (B.chooseCard k st) w = true by ext w; simp]
/-- Compilation guarantee: `(B.compileToEqDT T).depth ≤ s * T` and exact output equivalence. -/
theorem compileToEqDT_spec (B : BlindPlayerStrategy n s St) (T : ℕ) :
    (B.compileToEqDT T).depth ≤ s * T ∧ ∀ M : PerfectMatching n, (B.compileToEqDT T).eval M = B.finish (B.run M T) :=
  ⟨(B.compileFrom_spec T 0 B.init).1, fun M => ((B.compileFrom_spec T 0 B.init).2 M).trans
    (by rw [show B.init = B.run M 0 from rfl, B.runFrom_run M T 0, Nat.zero_add])⟩
/-- **`Theorem 2` Blind-Player Lower Bound (`[CC18-E3]`, ALL `S ≥ 0`):** `C(n, 2) ≤ s * T` (bipartite)
and `n * (n - 1) ≤ s * T` (general), yielding `(S + max 1 ⌈log₂ n⌉) · T = Ω(n² log n)`. -/
theorem cc18_thm2_blind_player_lb {n s S T : ℕ} {St : Type*} (B : BlindPlayerStrategy n s St)
    (hcap : s * max 1 (clog 2 n) ≤ S + max 1 (clog 2 n)) :
    (B.SolvesIn T (BipartiteMatchings n) →
      choose n 2 ≤ s * T ∧ choose n 2 * max 1 (clog 2 n) ≤ (S + max 1 (clog 2 n)) * T) ∧
    (B.SolvesIn T (AllMatchings n) →
      n * (n - 1) ≤ s * T ∧ n * (n - 1) * max 1 (clog 2 n) ≤ (S + max 1 (clog 2 n)) * T) := by
  have ⟨hdp, hev⟩ := B.compileToEqDT_spec T
  have hmul : ∀ m, m ≤ s * T → m * max 1 (clog 2 n) ≤ (S + max 1 (clog 2 n)) * T := fun m hm =>
    (Nat.mul_le_mul_right _ hm).trans
      ((by ring : s * T * max 1 (clog 2 n) = s * max 1 (clog 2 n) * T) ▸ Nat.mul_le_mul_right T hcap)
  refine ⟨fun hSol => let h1 := (EqQueryDT.cc18_thm2_eqQuery_bipartite_lb (B.compileToEqDT T) fun M hM =>
      (hev M).trans (hSol M hM)).trans hdp; ⟨h1, hmul _ h1⟩,
    fun hSol => let h1 := (EqQueryDT.cc18_thm2_eqQuery_general_lb (B.compileToEqDT T) fun M hM =>
      (hev M).trans (hSol M hM)).trans hdp; ⟨h1, hmul _ h1⟩⟩
/-- **`Proposition 1` Multi-Pass Blind-Player Upper Bound (`cc18_prop1_blind_player_ub`):**
For `n ≥ 1, 1 ≤ s ≤ 2n`, the `⌈2n/s⌉`-pass strategy solves `AllMatchings n` with `s · T ≤ 8 · n²`. -/
theorem cc18_prop1_blind_player_ub {n s : ℕ} (hn : 1 ≤ n) (hs1 : 1 ≤ s) (hs2 : s ≤ 2 * n) :
    ∃ (St : Type) (B : BlindPlayerStrategy n s St) (T : ℕ), B.SolvesIn T (AllMatchings n) ∧ s * T ≤ 8 * n ^ 2 := by
  classical
  let P : ℕ := (2 * n + s - 1) / s; let T : ℕ := P * (2 * n)
  let win (k : ℕ) : Finset (Fin (2 * n)) :=
    univ.filter fun c : Fin (2 * n) => (k / (2 * n)) * s ≤ c.1 ∧ c.1 < (k / (2 * n) + 1) * s
  have hwin_le : ∀ k, (win k).card ≤ s := fun k => by
    have hsub : win k ⊆ (Finset.range s).image fun i => ⟨min ((k / (2 * n)) * s + i) (2 * n - 1), by omega⟩ :=
      fun c hc => by
        have h := (mem_filter.mp hc).2; have hsm : (k / (2 * n) + 1) * s = (k / (2 * n)) * s + s := Nat.succ_mul _ _
        refine mem_image.mpr ⟨c.1 - (k / (2 * n)) * s, mem_range.mpr (by omega), Fin.ext ?_⟩
        change min ((k / (2 * n)) * s + (c.1 - (k / (2 * n)) * s)) (2 * n - 1) = c.1
        rw [Nat.add_sub_of_le h.1, min_eq_left (by have := c.2; omega)]
    exact (card_le_card hsub).trans (card_image_le.trans (by simp))
  let St := ℕ × (Fin (2 * n) → Fin (2 * n))
  let B : BlindPlayerStrategy n s St := {
    init := (0, id), memSet := fun st => win st.1, mem_card_le := fun st => hwin_le st.1
    chooseCard := fun k _ => ⟨k % (2 * n), Nat.mod_lt _ (by omega)⟩
    step := fun k st hits => let c : Fin (2 * n) := ⟨k % (2 * n), Nat.mod_lt _ (by omega)⟩
      (k + 1, fun i => if h : (hits.erase c).Nonempty then
        let w := h.choose; if i = c then w else if i = w then c else st.2 i else st.2 i)
    finish := fun st => EqQueryDT.mkMatchingOrDefault st.2 }
  have hrun_fst : ∀ M k, (B.run M k).1 = k := fun M k => by induction k with | zero => rfl | succ _ _ => rfl
  have hrun_mono : ∀ M {k₁ k₂} i, k₁ ≤ k₂ → (B.run M k₁).2 i = M.mate i → (B.run M k₂).2 i = M.mate i := by
    intro M k₁ k₂ i hle h; induction hle with | refl => exact h | step _ ih => ?_
    dsimp only [run, B]; split_ifs with hne h1 h2
    · have hm := mem_erase.mp hne.choose_spec; subst h1
      exact ((of_decide_eq_true (mem_filter.mp hm.2).2).resolve_left hm.1.symm).symm
    · have hm := mem_erase.mp hne.choose_spec; subst h2
      rw [← (of_decide_eq_true (mem_filter.mp hm.2).2).resolve_left hm.1.symm, M.invol]
    · exact ih
    · exact ih
  refine ⟨St, B, T, fun M _ => ?_, ?_⟩
  · have hall : (B.run M T).2 = M.mate := funext fun i => by
      let p := i.1 / s; let k₀ := p * (2 * n) + (M.mate i).1
      have hp_lt : p < P := (Nat.div_lt_iff_lt_mul (by omega : 0 < s)).mpr (by
        have := Nat.div_add_mod (2 * n + s - 1) s; have := Nat.mod_lt (2 * n + s - 1) (by omega : 0 < s)
        have := i.2; have hcm : s * P = P * s := mul_comm s P; dsimp [P] at *; omega)
      have hk₀_lt : k₀ < T := by dsimp only [k₀, T]; nlinarith [(M.mate i).2]
      have hkp : k₀ / (2 * n) = p := by
        dsimp [k₀]; rw [Nat.mul_comm p (2 * n), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (M.mate i).2, add_zero]
      have hkj : k₀ % (2 * n) = (M.mate i).1 := by
        dsimp [k₀]; rw [Nat.mul_comm p (2 * n), Nat.mul_add_mod, Nat.mod_eq_of_lt (M.mate i).2]
      let c0 : Fin (2 * n) := ⟨k₀ % (2 * n), Nat.mod_lt _ (by omega)⟩; have hcb : c0 = M.mate i := Fin.ext hkj
      let S0 := ((B.memSet (B.run M k₀)).filter fun w => M.eqOracle c0 w = true).erase c0
      have hne : S0.Nonempty := ⟨i, mem_erase.mpr ⟨fun h => M.no_fix i (hcb.symm.trans h.symm), mem_filter.mpr
        ⟨by simp only [B, hrun_fst, win, mem_filter, mem_univ, true_and, hkp]
            exact ⟨Nat.div_mul_le_self i.1 s, by
              dsimp [p]; nlinarith [Nat.div_add_mod i.1 s, Nat.mod_lt i.1 (by omega : 0 < s)]⟩,
         by simp only [PerfectMatching.eqOracle, decide_eq_true_eq, hcb, M.invol, or_true]⟩⟩⟩
      have hch_eq : hne.choose = i := by
        have hm := mem_erase.mp hne.choose_spec
        have hor := (of_decide_eq_true (mem_filter.mp hm.2).2).resolve_left hm.1.symm
        rw [hcb, M.invol] at hor; exact hor.symm
      exact hrun_mono M i (by omega : k₀ + 1 ≤ T) (by
        change (if h : S0.Nonempty then if i = c0 then h.choose else if i = h.choose then c0 else _ else _) = M.mate i
        simp only [hne, ↓reduceDIte, hch_eq, hcb, (M.no_fix i).symm, ↓reduceIte])
    simp only [B, hall, EqQueryDT.mkMatchingOrDefault_eq]
  · have hPs : s * P ≤ 4 * n := by have := Nat.mul_div_le (2 * n + s - 1) s; dsimp [P]; omega
    nlinarith [show s * T = (s * P) * (2 * n) by dsimp [T]; ring]
end BlindPlayerStrategy
/-! ## Section 5: Kernel-Checked `n = 3` (`K_6` & `K_{3,3}`) Concrete Witnesses -/
/-- **Kernel-Checked `n = 3` (`K_6` & `K_{3,3}`) Witness:** `|K_6| = 15`, `|K_{3,3}| = 6`,
`K_{3,3}` solver depth `≤ 3`, and `≥ 9` survivors after any `< 3` refused edges on `K_6`. -/
theorem cc18_thm2_k6_n3_witness :
    (AllMatchings 3).card = 15 ∧ (BipartiteMatchings 3).card = 6 ∧ (EqQueryDT.bipartiteSolverDT 3).depth ≤ 3 ∧
    ∀ E_NO : Finset (CardPair 3), E_NO.card < 3 → 9 ≤ (EqQueryDT.surviving (AllMatchings 3) E_NO).card := by
  have h15 : (AllMatchings 3).card = 15 := card_allMatchings 3
  refine ⟨h15, card_bipartiteMatchings 3, (EqQueryDT.cc18_thm2_eqQuery_bipartite_ub 3).1.trans (by decide),
    fun E_NO hE => ?_⟩
  let killed := (AllMatchings 3).filter fun M => ¬ Disjoint M.edges E_NO
  have hpart : (EqQueryDT.surviving (AllMatchings 3) E_NO).card + killed.card = 15 :=
    h15 ▸ card_filter_add_card_filter_not _
  have hk_le : killed.card ≤ 3 * E_NO.card :=
    (card_le_card (t := E_NO.biUnion fun e => (AllMatchings 3).filter fun M => e ∈ M.edges) fun M hM => by
      rw [mem_filter] at hM; obtain ⟨e, heM, heE⟩ := not_disjoint_iff.mp hM.2
      exact mem_biUnion.mpr ⟨e, heE, mem_filter.mpr ⟨hM.1, heM⟩⟩).trans (card_biUnion_le.trans (by
      rw [sum_const_nat fun e _ => (card_matchings_containing_edge e).trans (card_allMatchings 2), mul_comm]; rfl))
  omega
end PNP.CC18PairwiseEqualityAdversaryCore
