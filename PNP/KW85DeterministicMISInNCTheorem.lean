/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KW85SparseHighDegMISCore

/-!
# Deterministic `MIS ∈ NC²` Theorem, `LFMIS` Contrast, & Verified Graph Witnesses

Assembles the main results of Karp and Wigderson (*Journal of the ACM* 32(4):762–773, 1985,
`doi:10.1145/4221.4226`) together with Luby's (*SIAM J. Comput.* 15(4):1036–1048, 1986)
`2`-wise independent derandomization:

1. **Computable Deterministic Parallel `MIS` Algorithm & Correctness (`Section 1`):**
   - `kw85DetMIS G`: runs `kw85RoundBudget n = 286 * Nat.log2 n + 286` deterministic pairwise-
     independent edge-elimination rounds and unions the accumulated independent set with the
     remaining isolated active vertices.
   - `kw85_det_mis_correct`: proves `IsMIS G (kw85DetMIS G)` unconditionally for every finite
     undirected graph `G : SimpleGraph (Fin n)`.
   - `kw85_det_mis_polylog_rounds`: certifies `O(log n)` parallel rounds (`≤ 286 * (Nat.log2 n + 1)`)
     eliminating 100% of edges.

2. **Explicit Fan-In-2 De Morgan `NC²` Boolean Circuit Compilation (`Section 2`):**
   - Compiles `kw85DetMIS` on the `n × n` adjacency bit-matrix encoding `graphOfAdjBits n x` into
     an explicit multi-output fan-in-2 Boolean circuit family `kw85MISCircuit n : MultiOutBoolCircuit
     (n * n) n`.
   - Proves exact per-round `O(log n)` circuit depth and `O(n⁵)` gate count (`emitKW85Round_spec`),
     yielding the flagship `NC²` theorem `kw85_det_mis_in_NC2 : InNC2 (fun n => n * n) (fun n => n)
     kw85MISFunc` (`O(log² n)` depth, polynomial size, exact functional agreement on every graph).

3. **Sequential Lexicographically-First `MIS` (`LFMIS`) vs. Parallel `MIS` Contrast (`Section 3`):**
   - Formalizes sequential greedy `lfMIS G` and proves `lfMIS_isMIS` and `lfMIS_zero_mem`.
   - Proves infinite-family separation between `lfMIS` and `kw85DetMIS` on both star graphs
     `K_{1, k}` (`k ≥ 2`, where `lfMIS` returns the `k` leaves while `kw85DetMIS` returns the single
     high-degree center in 1 round) and complete graphs `K_n` (`n ≥ 2`, where `lfMIS` returns `{0}`
     while `kw85DetMIS` returns `{n - 1}` in 1 round), illustrating why abandoning lexicographical
     order enables `NC` parallelism despite Cook's `P`-completeness of `LFMIS`.

4. **Concrete Verified Graph Witnesses (`Section 4`):**
   - Verified executions and structural properties of `kw85DetMIS` on complete graphs `K_n`,
     complete bipartite graphs `K_{a, b}` (exact 1-round convergence for `a < b`), cycle graphs
     `C_n`, path graphs `P_n`, and the 10-vertex 3-regular Petersen graph.

## References

- Richard M. Karp and Avi Wigderson (1985), *"A fast parallel algorithm for the maximal independent
  set problem"*, *Journal of the ACM* 32(4):762–773 (`doi:10.1145/4221.4226`; preliminary version:
  *STOC 1984*).
- Stephen A. Cook (1985), *"A taxonomy of problems with fast parallel algorithms"*, *Information
  and Control* 64(1–3):2–22 (`doi:10.1016/S0019-9958(85)80041-3`).
- Michael Luby (1986), *"A simple parallel algorithm for the maximal independent set problem"*,
  *SIAM Journal on Computing* 15(4):1036–1048 (`doi:10.1137/0215074`).
-/

set_option autoImplicit false

namespace PNP.KW85DeterministicMISInNCTheorem

open PNP.KW85ParallelMISCore
open PNP.KW85SparseHighDegMISCore

/-! ## Section 1: Computable Deterministic Parallel `MIS` Algorithm & Correctness -/

/-- Explicit computable deterministic parallel Maximal Independent Set algorithm (`kw85DetMIS`):
executes `kw85RoundBudget n` deterministic pairwise-independent edge-elimination rounds and adds
all remaining isolated vertices. -/
def kw85DetMIS {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n) :=
  let res := kw85IterateRounds G (kw85RoundBudget n) Finset.univ
  res.1 ∪ res.2

/-- Flagship correctness theorem: `kw85DetMIS G` unconditionally outputs a verified Maximal
Independent Set on every finite undirected graph `G`. -/
theorem kw85_det_mis_correct {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    IsMIS G (kw85DetMIS G) := by
  unfold kw85DetMIS
  rw [← isMISOn_univ_iff]
  have hempty := kw85_det_mis_rounds_le G Finset.univ
  have hremMIS := isMISOn_of_dirEdgeFinset_empty G _ hempty
  exact kw85IterateRounds_isMISOn G (kw85RoundBudget n) Finset.univ _ hremMIS

/-- Alignment between `kw85DetMIS G` and the tail-recursive state machine `kw85IterState`. -/
theorem kw85DetMIS_eq_iterState {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    kw85DetMIS G =
      let st := kw85IterState G (kw85RoundBudget n) (∅, Finset.univ)
      st.1 ∪ st.2 := by
  unfold kw85DetMIS
  rw [kw85IterState_eq_iterateRounds]
  simp

/-- `O(log n)` deterministic round-complexity theorem: `kw85RoundBudget n ≤ 286 * (Nat.log2 n + 1)`
and after `kw85RoundBudget n` deterministic parallel rounds zero edges remain. -/
theorem kw85_det_mis_polylog_rounds {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    kw85RoundBudget n ≤ 286 * (Nat.log2 n + 1) ∧
      (dirEdgeFinset G (kw85IterateRounds G (kw85RoundBudget n) Finset.univ).2).card = 0 := by
  refine ⟨?_, kw85_det_mis_rounds_le G Finset.univ⟩
  unfold kw85RoundBudget
  omega

/-! ## Section 2: Explicit Fan-In-2 De Morgan `NC²` Boolean Circuit Compilation -/

/-- Linear index `u * n + v : Fin (n * n)` for an ordered vertex pair `(u, v) : Fin n × Fin n`. -/
def pairIdx (n : Nat) (u v : Fin n) : Fin (n * n) :=
  ⟨u.val * n + v.val, by
    have hle : u.val * n + v.val < (u.val + 1) * n := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le hle (Nat.mul_le_mul_right n (Nat.succ_le_of_lt u.isLt))⟩

/-- Decode an `n × n` Boolean adjacency matrix input `x : Fin (n * n) → Bool` into a symmetric,
irreflexive `SimpleGraph (Fin n)`. -/
def graphOfAdjBits (n : Nat) (x : Fin (n * n) → Bool) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (x (pairIdx n u v) = true ∨ x (pairIdx n v u) = true)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Decidability of adjacency for `graphOfAdjBits n x`. -/
instance instDecidableAdjGraphOfAdjBits (n : Nat) (x : Fin (n * n) → Bool) :
    DecidableRel (graphOfAdjBits n x).Adj := by
  intro u v
  unfold graphOfAdjBits
  dsimp only
  infer_instance

/-- Encode any `SimpleGraph (Fin n)` into its `n × n` Boolean adjacency matrix `Fin (n * n) → Bool`. -/
def graphAdjBits {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Fin (n * n) → Bool :=
  fun idx =>
    have hn : 0 < n := by
      by_contra h0
      have hz : n = 0 := by omega
      have hlt := idx.isLt
      simp [hz] at hlt
    let u : Fin n := ⟨idx.val / n, Nat.div_lt_of_lt_mul idx.isLt⟩
    let v : Fin n := ⟨idx.val % n, Nat.mod_lt idx.val hn⟩
    decide (G.Adj u v)

/-- Evaluating `graphAdjBits G` at `pairIdx n u v` recovers `decide (G.Adj u v)`. -/
theorem graphAdjBits_pairIdx {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) :
    graphAdjBits G (pairIdx n u v) = decide (G.Adj u v) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have huv_div : (u.val * n + v.val) / n = u.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
  have huv_mod : (u.val * n + v.val) % n = v.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
  unfold graphAdjBits pairIdx
  dsimp only
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have h1 : (⟨(u.val * n + v.val) / n, Nat.div_lt_of_lt_mul (pairIdx n u v).isLt⟩ : Fin n) = u :=
    Fin.ext huv_div
  have h2 : (⟨(u.val * n + v.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = v :=
    Fin.ext huv_mod
  rw [h1, h2]

/-- Round-trip fidelity: decoding `graphAdjBits G` recovers `G` identically. -/
theorem graphOfAdjBits_graphAdjBits {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphOfAdjBits n (graphAdjBits G) = G := by
  ext u v
  simp only [graphOfAdjBits, graphAdjBits_pairIdx, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact G.symm.symm _ _ h
  · intro h
    exact ⟨G.ne_of_adj h, Or.inl h⟩

/-- Multi-output Boolean function family computed by `kw85DetMIS` on `n × n` adjacency bit-matrices. -/
def kw85MISFunc (n : Nat) (x : Fin (n * n) → Bool) (v : Fin n) : Bool :=
  decide (v ∈ kw85DetMIS (graphOfAdjBits n x))

/-- Generic `Fin`-indexed parallel circuit-builder mapper: threads `b` through `m` independent
sub-circuits `f b i`. -/
private def emitFinMapAux {V m : Nat} {α : Type}
    (f : BoolCircuitBuilder V → Fin m → BoolCircuitBuilder V × α) :
    (k : Nat) → k ≤ m → BoolCircuitBuilder V → BoolCircuitBuilder V × (Fin k → α)
  | 0, _, b => (b, fun i => Fin.elim0 i)
  | k + 1, hk, b =>
    let r₁ := emitFinMapAux f k (by omega) b
    let r₂ := f r₁.1 ⟨k, hk⟩
    (r₂.1, fun i => if h : i.val < k then r₁.2 ⟨i.val, h⟩ else r₂.2)

/-- Build `m` independent sub-circuits in sequence, returning a prefix builder and an output array. -/
private def emitFinMap {V m : Nat} {α : Type}
    (f : BoolCircuitBuilder V → Fin m → BoolCircuitBuilder V × α)
    (b : BoolCircuitBuilder V) : BoolCircuitBuilder V × (Fin m → α) :=
  emitFinMapAux f m (le_refl m) b

private theorem emitFinMapAux_spec {V m : Nat} {α : Type}
    (f : BoolCircuitBuilder V → Fin m → BoolCircuitBuilder V × α)
    (P : BoolCircuitBuilder V → Fin m → α → Prop) (S : Nat)
    (hmono : ∀ {b₁ b₂ i a}, IsPrefix b₁ b₂ → P b₁ i a → P b₂ i a)
    (b₀ : BoolCircuitBuilder V)
    (hf : ∀ b' (i : Fin m), IsPrefix b₀ b' →
      IsPrefix b' (f b' i).1 ∧ (f b' i).1.size ≤ b'.size + S ∧ P (f b' i).1 i (f b' i).2) :
    ∀ (k : Nat) (hk : k ≤ m),
      let r := emitFinMapAux f k hk b₀
      IsPrefix b₀ r.1 ∧ r.1.size ≤ b₀.size + k * S ∧
        ∀ i : Fin k, P r.1 ⟨i.val, by omega⟩ (r.2 i) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨IsPrefix.refl b₀, by simp [emitFinMapAux], fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    dsimp only [emitFinMapAux]
    set r₁ := emitFinMapAux f k (by omega) b₀
    have hcur := hf r₁.1 ⟨k, hk⟩ hprev.1
    refine ⟨hprev.1.trans hcur.1, ?_, fun i => ?_⟩
    · have := hprev.2.1; have := hcur.2.1; rw [Nat.succ_mul]; omega
    · by_cases hi : i.val < k
      · simp only [hi, ↓reduceDIte]
        exact hmono hcur.1 (hprev.2.2 ⟨i.val, hi⟩)
      · simp only [hi, ↓reduceDIte]
        have heq : (⟨i.val, by omega⟩ : Fin m) = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
        rw [heq]
        exact hcur.2.2

private theorem emitFinMap_spec {V m : Nat} {α : Type}
    {f : BoolCircuitBuilder V → Fin m → BoolCircuitBuilder V × α}
    (P : BoolCircuitBuilder V → Fin m → α → Prop) (S : Nat)
    (hmono : ∀ {b₁ b₂ i a}, IsPrefix b₁ b₂ → P b₁ i a → P b₂ i a)
    (b₀ : BoolCircuitBuilder V)
    (hf : ∀ b' (i : Fin m), IsPrefix b₀ b' →
      IsPrefix b' (f b' i).1 ∧ (f b' i).1.size ≤ b'.size + S ∧ P (f b' i).1 i (f b' i).2) :
    let r := emitFinMap f b₀
    IsPrefix b₀ r.1 ∧ r.1.size ≤ b₀.size + m * S ∧ ∀ i : Fin m, P r.1 i (r.2 i) :=
  emitFinMapAux_spec f P S hmono b₀ hf m (le_refl m)

private abbrev WirePred {V : Nat} (b : BoolCircuitBuilder V) (D w : Nat)
    (f : (Fin V → Bool) → Bool) : Prop :=
  WireBounded b D w ∧ ∀ x, b.evalWire x w = f x

private abbrev AdjWires (n : Nat) (b : BoolCircuitBuilder (n * n))
    (adjW : Fin n → Fin n → Nat) : Prop :=
  ∀ u v, WirePred b 1 (adjW u v) (fun x => decide ((graphOfAdjBits n x).Adj u v))

private theorem wirePred_mono {V D : Nat} {b₁ b₂ : BoolCircuitBuilder V} {w : Nat}
    {f : (Fin V → Bool) → Bool} (hp : IsPrefix b₁ b₂) (hw : WirePred b₁ D w f) :
    WirePred b₂ D w f :=
  ⟨hw.1.mono hp (le_refl _), fun x => by rw [evalWire_of_isPrefix hp x hw.1.lt_size, hw.2 x]⟩

private theorem wirePred_mono_le {V D D' : Nat} {b₁ b₂ : BoolCircuitBuilder V} {w : Nat}
    {f : (Fin V → Bool) → Bool} (hp : IsPrefix b₁ b₂) (hD : D ≤ D') (hw : WirePred b₁ D w f) :
    WirePred b₂ D' w f :=
  ⟨hw.1.mono hp hD, fun x => by rw [evalWire_of_isPrefix hp x hw.1.lt_size, hw.2 x]⟩

private theorem bitVecPred_mono {V D k : Nat} {b₁ b₂ : BoolCircuitBuilder V} {vec : Fin k → Nat}
    {f : (Fin V → Bool) → Nat} (hp : IsPrefix b₁ b₂)
    (hv : BitVecBounded b₁ D vec ∧ ∀ x, evalBitVecWires b₁ x vec = f x) :
    BitVecBounded b₂ D vec ∧ ∀ x, evalBitVecWires b₂ x vec = f x :=
  ⟨hv.1.mono hp (le_refl _), fun x => by rw [evalBitVecWires_of_isPrefix hp x hv.1, hv.2 x]⟩

private theorem log2_two_pow : ∀ k : Nat, Nat.log2 (2 ^ k) = k
  | 0 => by simp [Nat.log2_def]
  | k + 1 => by
    rw [Nat.pow_succ, Nat.log2_def]
    have hge : 2 ≤ 2 ^ k * 2 := by have := @Nat.one_le_two_pow k; omega
    simp only [hge, ↓reduceIte]
    rw [Nat.mul_div_cancel (2 ^ k) (by omega), log2_two_pow k]

/-- Bit-width `Nat.log2 (n * n + 1) + 2` sufficient to hold all vertex degrees and directed-edge
counts `≤ n * n` without overflow. -/
def kw85BitWidth (n : Nat) : Nat :=
  Nat.log2 (n * n + 1) + 2

/-- `kw85BitWidth n` is at least `2`. -/
theorem kw85BitWidth_ge_two (n : Nat) : 2 ≤ kw85BitWidth n := by
  unfold kw85BitWidth; omega

/-- `n * n < 2 ^ kw85BitWidth n` for all `n : Nat`. -/
theorem sq_lt_two_pow_kw85BitWidth (n : Nat) : n * n < 2 ^ kw85BitWidth n := by
  unfold kw85BitWidth
  have h1 := lt_two_pow_log2_succ (n * n + 1)
  have h2 : 2 ^ (Nat.log2 (n * n + 1) + 1) ≤ 2 ^ (Nat.log2 (n * n + 1) + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- `n < 2 ^ kw85BitWidth n` for all `n : Nat`. -/
theorem n_lt_two_pow_kw85BitWidth (n : Nat) : n < 2 ^ kw85BitWidth n := by
  have hsq := sq_lt_two_pow_kw85BitWidth n
  cases n with
  | zero => exact Nat.pow_pos (by omega)
  | succ k =>
    have hle : k + 1 ≤ (k + 1) * (k + 1) := Nat.le_mul_self (k + 1)
    omega

/-- Logarithmic upper bound `kw85BitWidth n ≤ 2 * Nat.log2 n + 4`. -/
theorem kw85BitWidth_le (n : Nat) : kw85BitWidth n ≤ 2 * Nat.log2 n + 4 := by
  unfold kw85BitWidth
  have hlt := lt_two_pow_log2_succ n
  have hsq : n * n + 1 ≤ 2 ^ (2 * Nat.log2 n + 2) := by
    have hmul : n * n < 2 ^ (Nat.log2 n + 1) * 2 ^ (Nat.log2 n + 1) := Nat.mul_lt_mul'' hlt hlt
    have hpow : 2 ^ (Nat.log2 n + 1) * 2 ^ (Nat.log2 n + 1) = 2 ^ (2 * Nat.log2 n + 2) := by
      rw [← Nat.pow_add]; congr 1; omega
    omega
  have hle := nat_log2_mono hsq
  rw [log2_two_pow] at hle
  omega

/-- Single-cell helper for `emitAdjMatrix`. -/
private def emitAdjCell (n : Nat) (u : Fin n) (b₂ : BoolCircuitBuilder (n * n)) (v : Fin n) :
    BoolCircuitBuilder (n * n) × Nat :=
  if u = v then b₂.emit (.const false)
  else
    let r₁ := b₂.emit (.input (pairIdx n u v))
    let r₂ := r₁.1.emit (.input (pairIdx n v u))
    r₂.1.emit (.or r₁.2 r₂.2)

private theorem emitAdjCell_spec (n : Nat) (u : Fin n) (b'' : BoolCircuitBuilder (n * n))
    (v : Fin n) :
    let r := emitAdjCell n u b'' v
    IsPrefix b'' r.1 ∧ r.1.size ≤ b''.size + 3 ∧
      WirePred r.1 1 r.2 (fun x => decide ((graphOfAdjBits n x).Adj u v)) := by
  dsimp only [emitAdjCell]
  by_cases huv : u = v
  · simp only [huv, ↓reduceIte]
    have sc := emit_const_spec b'' false 1; dsimp only at sc
    exact ⟨sc.1, by have := sc.2.1; omega, sc.2.2.1, fun x => by
      rw [sc.2.2.2 x]; simp [graphOfAdjBits]⟩
  · simp only [huv, ↓reduceIte]
    have s1 := emit_input_spec b'' (pairIdx n u v) 0; dsimp only at s1
    set r₁ := b''.emit (.input (pairIdx n u v))
    have s2 := emit_input_spec r₁.1 (pairIdx n v u) 0; dsimp only at s2
    set r₂ := r₁.1.emit (.input (pairIdx n v u))
    have s3 := emit_or_spec r₂.1 (s1.2.2.1.mono s2.1 (le_refl 0)) s2.2.2.1; dsimp only at s3
    exact ⟨s1.1.trans (s2.1.trans s3.1),
      by have := s1.2.1; have := s2.2.1; have := s3.2.1; omega, s3.2.2.1, fun x => by
      rw [s3.2.2.2 x, evalWire_of_isPrefix s2.1 x s1.2.2.1.lt_size, s1.2.2.2 x, s2.2.2.2 x]
      simp [graphOfAdjBits, huv]⟩

/-- Row helper for `emitAdjMatrix`. -/
private def emitAdjRow (n : Nat) (b₁ : BoolCircuitBuilder (n * n)) (u : Fin n) :
    BoolCircuitBuilder (n * n) × (Fin n → Nat) :=
  emitFinMap (emitAdjCell n u) b₁

/-- Emit normalized undirected adjacency wires `adjW u v` evaluating to
`decide ((graphOfAdjBits n x).Adj u v)` at depth `≤ 1`. -/
private def emitAdjMatrix (n : Nat) (b : BoolCircuitBuilder (n * n)) :
    BoolCircuitBuilder (n * n) × (Fin n → Fin n → Nat) :=
  emitFinMap (emitAdjRow n) b

private theorem emitAdjMatrix_spec (n : Nat) (b : BoolCircuitBuilder (n * n)) :
    let r := emitAdjMatrix n b
    IsPrefix b r.1 ∧ r.1.size ≤ b.size + n * (n * 3) ∧ AdjWires n r.1 r.2 := by
  dsimp only [emitAdjMatrix]
  refine emitFinMap_spec (f := emitAdjRow n)
    (P := fun b' u (row : Fin n → Nat) =>
      ∀ v : Fin n, WirePred b' 1 (row v) (fun x => decide ((graphOfAdjBits n x).Adj u v)))
    (S := n * 3) (fun hp hrow v => wirePred_mono hp (hrow v)) b ?_
  intro b' u _
  exact emitFinMap_spec (f := emitAdjCell n u)
    (P := fun b'' v w => WirePred b'' 1 w (fun x => decide ((graphOfAdjBits n x).Adj u v)))
    (S := 3) (fun hp hw => wirePred_mono hp hw) b' (fun b'' v _ => emitAdjCell_spec n u b'' v)

/-- Helper connecting `List.countP` over `List.finRange m` to `Finset.card`. -/
private theorem countP_finRange_eq_card {m : Nat} (p : Fin m → Bool) :
    (List.finRange m).countP p = (Finset.univ.filter (fun i : Fin m => p i = true)).card := by
  rw [List.countP_eq_length_filter]
  have hnd : ((List.finRange m).filter p).Nodup := (List.nodup_finRange m).filter p
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext i; simp

/-- Helper connecting `List.all` over `List.finRange m` to universal quantification. -/
private theorem all_finRange_eq_decide {m : Nat} (p : Fin m → Bool) :
    (List.finRange m).all p = decide (∀ i : Fin m, p i = true) := by
  apply Bool.eq_iff_iff.mpr; simp [List.all_eq_true]

/-- Helper connecting `List.any` over `List.finRange m` to existential quantification. -/
private theorem any_finRange_eq_decide {m : Nat} (p : Fin m → Bool) :
    (List.finRange m).any p = decide (∃ i : Fin m, p i = true) := by
  apply Bool.eq_iff_iff.mpr; simp [List.any_eq_true]

/-- Equivalence `Fin (n * n) ≃ Fin n × Fin n` for directed edge counting. -/
private def finSqEquiv (n : Nat) : Fin (n * n) ≃ Fin n × Fin n where
  toFun e :=
    have hn : 0 < n := Nat.pos_of_ne_zero (fun hz => by subst hz; exact Nat.not_lt_zero _ e.isLt)
    (⟨e.val / n, Nat.div_lt_of_lt_mul e.isLt⟩, ⟨e.val % n, Nat.mod_lt e.val hn⟩)
  invFun p := pairIdx n p.1 p.2
  left_inv e := by
    have hn : 0 < n := Nat.pos_of_ne_zero (fun hz => by subst hz; exact Nat.not_lt_zero _ e.isLt)
    apply Fin.ext
    change e.val / n * n + e.val % n = e.val
    rw [Nat.mul_comm]
    exact Nat.div_add_mod e.val n
  right_inv p := by
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) p.1.isLt
    apply Prod.ext <;> apply Fin.ext
    · change (p.1.val * n + p.2.val) / n = p.1.val
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · change (p.1.val * n + p.2.val) % n = p.2.val
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]

/-- Per-vertex helper for `emitActiveDegrees`. -/
private def emitActiveDegStep (n : Nat) (adjW : Fin n → Fin n → Nat) (activeW : Fin n → Nat)
    (b₁ : BoolCircuitBuilder (n * n)) (v : Fin n) :
    BoolCircuitBuilder (n * n) × (Fin (kw85BitWidth n) → Nat) :=
  let w := kw85BitWidth n
  let rNb := emitFinMap (fun b₂ u => b₂.emit (.and (activeW u) (adjW v u))) b₁
  emitPopcount w rNb.1 ((List.finRange n).map rNb.2)

private theorem emitActiveDegStep_spec (n : Nat) (adjW : Fin n → Fin n → Nat)
    (activeW : Fin n → Nat) (b b' : BoolCircuitBuilder (n * n)) (v : Fin n) {D : Nat}
    (hD1 : 1 ≤ D) (hp0 : IsPrefix b b') (hadj : AdjWires n b adjW)
    (hact : ∀ v, WireBounded b D (activeW v)) :
    let w := kw85BitWidth n
    let r := emitActiveDegStep n adjW activeW b' v
    IsPrefix b' r.1 ∧ r.1.size ≤ b'.size + (n + (30 * w + 3) * (n + 1) + 15 * w + 1) ∧
      BitVecBounded r.1 (D + 1 + 12 * (Nat.log2 n + 1) + 6 * w) r.2 ∧
      ∀ x, evalBitVecWires r.1 x r.2 =
        activeDeg (graphOfAdjBits n x)
          (Finset.univ.filter (fun u => b.evalWire x (activeW u) = true)) v := by
  dsimp only [emitActiveDegStep]
  have hwPos : 1 ≤ kw85BitWidth n := by have := kw85BitWidth_ge_two n; omega
  let fNb : BoolCircuitBuilder (n * n) → Fin n → BoolCircuitBuilder (n * n) × Nat :=
    fun b₂ u => b₂.emit (.and (activeW u) (adjW v u))
  have hnb := emitFinMap_spec (f := fNb)
    (P := fun b₂ u wire => WirePred b₂ (D + 1) wire
      (fun x => b.evalWire x (activeW u) && decide ((graphOfAdjBits n x).Adj v u)))
    (S := 1) (fun hp hw => wirePred_mono hp hw) b'
    (fun b₂ u hp1 => by
      dsimp only [fNb]
      have hp := hp0.trans hp1
      have sa := emit_and_spec b₂ ((hact u).mono hp (le_refl D)) ((hadj v u).1.mono hp hD1)
      dsimp only at sa
      exact ⟨sa.1, by have := sa.2.1; omega, sa.2.2.1, fun x => by
        rw [sa.2.2.2 x, evalWire_of_isPrefix hp x (hact u).lt_size,
          evalWire_of_isPrefix hp x (hadj v u).1.lt_size, (hadj v u).2 x]⟩)
  dsimp only at hnb
  set rNb := emitFinMap fNb b'
  have hwsLen : ((List.finRange n).map rNb.2).length = n := by simp
  have hpop := emitPopcount_spec (kw85BitWidth n) hwPos rNb.1 ((List.finRange n).map rNb.2)
    (D := D + 1)
    (fun wire hw => by rcases List.mem_map.mp hw with ⟨u, _, rfl⟩; exact (hnb.2.2 u).1)
    (by rw [hwsLen]; exact n_lt_two_pow_kw85BitWidth n)
  dsimp only at hpop; rw [hwsLen] at hpop
  refine ⟨hnb.1.trans hpop.1, by have := hnb.2.1; have := hpop.2.1; omega, hpop.2.2.1, fun x => ?_⟩
  rw [hpop.2.2.2 x, List.countP_map]
  have hfn : ((fun wire => rNb.1.evalWire x wire) ∘ rNb.2) =
      (fun u => b.evalWire x (activeW u) && decide ((graphOfAdjBits n x).Adj v u)) := by
    funext u; exact (hnb.2.2 u).2 x
  rw [hfn, countP_finRange_eq_card]
  unfold activeDeg activeNbhd
  congr 1; ext u; simp

/-- Stage A: emit active degrees `degW v` (`kw85BitWidth n`-bit vectors) for all `v : Fin n`. -/
private def emitActiveDegrees (n : Nat) (adjW : Fin n → Fin n → Nat)
    (b : BoolCircuitBuilder (n * n)) (activeW : Fin n → Nat) :
    BoolCircuitBuilder (n * n) × (Fin n → Fin (kw85BitWidth n) → Nat) :=
  emitFinMap (emitActiveDegStep n adjW activeW) b

private theorem emitActiveDegrees_spec (n : Nat) (adjW : Fin n → Fin n → Nat)
    (b : BoolCircuitBuilder (n * n)) (activeW : Fin n → Nat) {D : Nat} (hD1 : 1 ≤ D)
    (hadj : AdjWires n b adjW) (hact : ∀ v, WireBounded b D (activeW v)) :
    let w := kw85BitWidth n
    let r := emitActiveDegrees n adjW b activeW
    IsPrefix b r.1 ∧
      r.1.size ≤ b.size + n * (n + (30 * w + 3) * (n + 1) + 15 * w + 1) ∧
      ∀ v : Fin n,
        BitVecBounded r.1 (D + 1 + 12 * (Nat.log2 n + 1) + 6 * w) (r.2 v) ∧
        ∀ x, evalBitVecWires r.1 x (r.2 v) =
          activeDeg (graphOfAdjBits n x)
            (Finset.univ.filter (fun u => b.evalWire x (activeW u) = true)) v :=
  emitFinMap_spec (f := emitActiveDegStep n adjW activeW)
    (P := fun b' v (vec : Fin (kw85BitWidth n) → Nat) =>
      BitVecBounded b' (D + 1 + 12 * (Nat.log2 n + 1) + 6 * kw85BitWidth n) vec ∧
      ∀ x, evalBitVecWires b' x vec =
        activeDeg (graphOfAdjBits n x)
          (Finset.univ.filter (fun u => b.evalWire x (activeW u) = true)) v)
    (S := n + (30 * kw85BitWidth n + 3) * (n + 1) + 15 * kw85BitWidth n + 1)
    (fun hp hvec => bitVecPred_mono hp hvec) b
    (fun b' v hp0 => emitActiveDegStep_spec n adjW activeW b b' v hD1 hp0 hadj hact)

/-- Single-cell helper for `emitPriorityMatrix`. -/
private def emitPrioCell (n : Nat) (degW : Fin n → Fin (kw85BitWidth n) → Nat) (v : Fin n)
    (b₂ : BoolCircuitBuilder (n * n)) (w : Fin n) : BoolCircuitBuilder (n * n) × Nat :=
  if v.val < w.val then
    let rLt := emitBitVecLt b₂ (degW v) (degW w)
    let rEq := emitBitVecEq rLt.1 (degW v) (degW w)
    rEq.1.emit (.or rLt.2 rEq.2)
  else
    emitBitVecLt b₂ (degW v) (degW w)

private theorem emitPrioCell_spec (n : Nat) (b b'' : BoolCircuitBuilder (n * n))
    (degW : Fin n → Fin (kw85BitWidth n) → Nat) {D : Nat} (hp : IsPrefix b b'')
    (hdeg : ∀ v, BitVecBounded b D (degW v))
    (Ufn : (Fin (n * n) → Bool) → Finset (Fin n))
    (hdegEval : ∀ x v, evalBitVecWires b x (degW v) = activeDeg (graphOfAdjBits n x) (Ufn x) v)
    (v u : Fin n) :
    let r := emitPrioCell n degW v b'' u
    IsPrefix b'' r.1 ∧ r.1.size ≤ b''.size + (15 * kw85BitWidth n + 3) ∧
      WirePred r.1 (D + 5 * kw85BitWidth n + 1) r.2
        (fun x => decide (degPriorityLt (graphOfAdjBits n x) (Ufn x) v u)) := by
  dsimp only [emitPrioCell]
  by_cases hvu : v.val < u.val
  · simp only [hvu, ↓reduceIte]
    have sLt := emitBitVecLt_spec b'' (degW v) (degW u)
      ((hdeg v).mono hp (le_refl D)) ((hdeg u).mono hp (le_refl D))
    dsimp only at sLt
    set rLt := emitBitVecLt b'' (degW v) (degW u)
    have sEq := emitBitVecEq_spec rLt.1 (degW v) (degW u)
      ((hdeg v).mono (hp.trans sLt.1) (le_refl D)) ((hdeg u).mono (hp.trans sLt.1) (le_refl D))
    dsimp only at sEq
    set rEq := emitBitVecEq rLt.1 (degW v) (degW u)
    have sOr := emit_or_spec rEq.1
      (sLt.2.2.1.mono sEq.1 (le_refl _)) (sEq.2.2.1.mono (IsPrefix.refl _) (by omega))
    dsimp only at sOr
    exact ⟨sLt.1.trans (sEq.1.trans sOr.1),
      by have := sLt.2.1; have := sEq.2.1; have := sOr.2.1; omega, sOr.2.2.1, fun x => by
      rw [sOr.2.2.2 x, evalWire_of_isPrefix sEq.1 x sLt.2.2.1.lt_size, sLt.2.2.2 x, sEq.2.2.2 x,
        evalBitVecWires_of_isPrefix hp x (hdeg v), evalBitVecWires_of_isPrefix hp x (hdeg u),
        evalBitVecWires_of_isPrefix (hp.trans sLt.1) x (hdeg v),
        evalBitVecWires_of_isPrefix (hp.trans sLt.1) x (hdeg u), hdegEval x v, hdegEval x u]
      exact Bool.eq_iff_iff.mpr (by simp [degPriorityLt, hvu])⟩
  · simp only [hvu, ↓reduceIte]
    have sLt := emitBitVecLt_spec b'' (degW v) (degW u)
      ((hdeg v).mono hp (le_refl D)) ((hdeg u).mono hp (le_refl D))
    dsimp only at sLt
    exact ⟨sLt.1, by have := sLt.2.1; omega, sLt.2.2.1.mono (IsPrefix.refl _) (by omega), fun x => by
      rw [sLt.2.2.2 x, evalBitVecWires_of_isPrefix hp x (hdeg v),
        evalBitVecWires_of_isPrefix hp x (hdeg u), hdegEval x v, hdegEval x u]
      exact Bool.eq_iff_iff.mpr (by simp [degPriorityLt, hvu])⟩

/-- Row helper for `emitPriorityMatrix`. -/
private def emitPrioRow (n : Nat) (degW : Fin n → Fin (kw85BitWidth n) → Nat)
    (b₁ : BoolCircuitBuilder (n * n)) (v : Fin n) : BoolCircuitBuilder (n * n) × (Fin n → Nat) :=
  emitFinMap (emitPrioCell n degW v) b₁

/-- Stage B: emit pairwise priority wires `prioW v w` evaluating to `decide (degPriorityLt G U v w)`. -/
private def emitPriorityMatrix (n : Nat) (b : BoolCircuitBuilder (n * n))
    (degW : Fin n → Fin (kw85BitWidth n) → Nat) :
    BoolCircuitBuilder (n * n) × (Fin n → Fin n → Nat) :=
  emitFinMap (emitPrioRow n degW) b

private theorem emitPriorityMatrix_spec (n : Nat) (b : BoolCircuitBuilder (n * n))
    (degW : Fin n → Fin (kw85BitWidth n) → Nat) {D : Nat}
    (hdeg : ∀ v, BitVecBounded b D (degW v))
    (Ufn : (Fin (n * n) → Bool) → Finset (Fin n))
    (hdegEval : ∀ x v, evalBitVecWires b x (degW v) = activeDeg (graphOfAdjBits n x) (Ufn x) v) :
    let w := kw85BitWidth n
    let r := emitPriorityMatrix n b degW
    IsPrefix b r.1 ∧ r.1.size ≤ b.size + n * (n * (15 * w + 3)) ∧
      ∀ v u : Fin n, WirePred r.1 (D + 5 * w + 1) (r.2 v u)
        (fun x => decide (degPriorityLt (graphOfAdjBits n x) (Ufn x) v u)) := by
  dsimp only [emitPriorityMatrix]
  refine emitFinMap_spec (f := emitPrioRow n degW)
    (P := fun b' v (row : Fin n → Nat) => ∀ u : Fin n,
      WirePred b' (D + 5 * kw85BitWidth n + 1) (row u)
        (fun x => decide (degPriorityLt (graphOfAdjBits n x) (Ufn x) v u)))
    (S := n * (15 * kw85BitWidth n + 3)) (fun hp hrow u => wirePred_mono hp (hrow u)) b ?_
  intro b' v hp0
  exact emitFinMap_spec (f := emitPrioCell n degW v)
    (P := fun b'' u wire => WirePred b'' (D + 5 * kw85BitWidth n + 1) wire
      (fun x => decide (degPriorityLt (graphOfAdjBits n x) (Ufn x) v u)))
    (S := 15 * kw85BitWidth n + 3) (fun hp hw => wirePred_mono hp hw) b'
    (fun b'' u hp1 => emitPrioCell_spec n b b'' degW (hp0.trans hp1) hdeg Ufn hdegEval v u)

/-- Exact arithmetic characterization of threshold membership `1 ≤ d ∧ h < kw85Threshold q d`
via compile-time upper bound `cap = min n (q / (2 * (h + 1)) + 1)` when `d < n`. -/
private theorem threshold_lt_iff_lt_cap {n q d h : Nat} (hdLt : d < n) :
    (1 ≤ d ∧ h < kw85Threshold q d) ↔ 0 < d ∧ d < min n (q / (2 * (h + 1)) + 1) := by
  have hcomm : (h + 1) * (2 * d) = d * (2 * (h + 1)) := by
    rw [Nat.mul_comm (h + 1), Nat.mul_comm 2 d, Nat.mul_assoc]
  constructor
  · rintro ⟨hd1, hh⟩
    have hd0 : d ≠ 0 := by omega
    simp only [kw85Threshold, hd0, ↓reduceIte] at hh
    have hmul : (h + 1) * (2 * d) ≤ q := (Nat.le_div_iff_mul_le (by omega)).mp hh
    have hdLe : d ≤ q / (2 * (h + 1)) := (Nat.le_div_iff_mul_le (by omega)).mpr (hcomm ▸ hmul)
    exact ⟨by omega, lt_min hdLt (by omega)⟩
  · rintro ⟨hdPos, hdCap⟩
    have hd0 : d ≠ 0 := by omega
    simp only [kw85Threshold, hd0, ↓reduceIte]
    have hdLe : d ≤ q / (2 * (h + 1)) := by
      have h1 : d < q / (2 * (h + 1)) + 1 := Nat.lt_of_lt_of_le hdCap (min_le_right _ _)
      omega
    have hmul : d * (2 * (h + 1)) ≤ q := (Nat.le_div_iff_mul_le (by omega)).mp hdLe
    exact ⟨by omega, (Nat.le_div_iff_mul_le (by omega)).mpr (hcomm.symm ▸ hmul)⟩

/-- Helper C1a: check `0 < degW v` and `degW v < cap` in two bounded bitvector comparisons. -/
private def emitDegPosCheck (n : Nat) (degW : Fin n → Fin (kw85BitWidth n) → Nat) (v : Fin n)
    (b₁ : BoolCircuitBuilder (n * n)) : BoolCircuitBuilder (n * n) × Nat :=
  let rZero := emitBitVecConst (kw85BitWidth n) b₁ 0
  emitBitVecLt rZero.1 rZero.2 (degW v)

private theorem emitDegPosCheck_spec (n : Nat) (degW : Fin n → Fin (kw85BitWidth n) → Nat)
    (v : Fin n) (b₁ : BoolCircuitBuilder (n * n)) {D : Nat}
    (hdeg : BitVecBounded b₁ D (degW v)) :
    let w := kw85BitWidth n
    let r := emitDegPosCheck n degW v b₁
    IsPrefix b₁ r.1 ∧ r.1.size ≤ b₁.size + (9 * w + 3) ∧
      WirePred r.1 (D + 5 * w) r.2 (fun x => decide (0 < evalBitVecWires b₁ x (degW v))) := by
  dsimp only [emitDegPosCheck]
  have sZ := emitBitVecConst_spec (kw85BitWidth n) b₁ 0 D (Nat.pow_pos (by omega)); dsimp only at sZ
  set rZ := emitBitVecConst (kw85BitWidth n) b₁ 0
  have sP := emitBitVecLt_spec rZ.1 rZ.2 (degW v) sZ.2.2.1 (hdeg.mono sZ.1 (le_refl D))
  dsimp only at sP
  exact ⟨sZ.1.trans sP.1, by have := sZ.2.1; have := sP.2.1; omega, sP.2.2.1, fun x => by
    rw [sP.2.2.2 x, sZ.2.2.2 x, evalBitVecWires_of_isPrefix sZ.1 x hdeg]⟩

/-- Helper C1b: check `degW v < cap` against compile-time constant `cap < 2 ^ kw85BitWidth n`. -/
private def emitDegLtCapCheck (n : Nat) (degW : Fin n → Fin (kw85BitWidth n) → Nat) (v : Fin n)
    (cap : Nat) (b₁ : BoolCircuitBuilder (n * n)) : BoolCircuitBuilder (n * n) × Nat :=
  let rCap := emitBitVecConst (kw85BitWidth n) b₁ cap
  emitBitVecLt rCap.1 (degW v) rCap.2

private theorem emitDegLtCapCheck_spec (n : Nat) (degW : Fin n → Fin (kw85BitWidth n) → Nat)
    (v : Fin n) (cap : Nat) (hcapLt : cap < 2 ^ kw85BitWidth n)
    (b₁ : BoolCircuitBuilder (n * n)) {D : Nat} (hdeg : BitVecBounded b₁ D (degW v)) :
    let w := kw85BitWidth n
    let r := emitDegLtCapCheck n degW v cap b₁
    IsPrefix b₁ r.1 ∧ r.1.size ≤ b₁.size + (9 * w + 3) ∧
      WirePred r.1 (D + 5 * w) r.2 (fun x => decide (evalBitVecWires b₁ x (degW v) < cap)) := by
  dsimp only [emitDegLtCapCheck]
  have sC := emitBitVecConst_spec (kw85BitWidth n) b₁ cap D hcapLt; dsimp only at sC
  set rC := emitBitVecConst (kw85BitWidth n) b₁ cap
  have sL := emitBitVecLt_spec rC.1 (degW v) rC.2 (hdeg.mono sC.1 (le_refl D)) sC.2.2.1
  dsimp only at sL
  exact ⟨sC.1.trans sL.1, by have := sC.2.1; have := sL.2.1; omega, sL.2.2.1, fun x => by
    rw [sL.2.2.2 x, sC.2.2.2 x, evalBitVecWires_of_isPrefix sC.1 x hdeg]⟩

/-- Per-vertex step for `emitSeedMarked`. -/
private def emitSeedMarkedStep (n : Nat) (activeW : Fin n → Nat)
    (degW : Fin n → Fin (kw85BitWidth n) → Nat) (s : Fin (kw85Prime n * kw85Prime n))
    (b₁ : BoolCircuitBuilder (n * n)) (v : Fin n) : BoolCircuitBuilder (n * n) × Nat :=
  let q := kw85Prime n
  let h := kw85SeedHash q s v.val
  let cap := min n (q / (2 * (h + 1)) + 1)
  let rPos := emitDegPosCheck n degW v b₁
  let rLt := emitDegLtCapCheck n degW v cap rPos.1
  let rDegOk := rLt.1.emit (.and rPos.2 rLt.2)
  rDegOk.1.emit (.and (activeW v) rDegOk.2)

private theorem emitSeedMarkedStep_spec (n : Nat) (activeW : Fin n → Nat)
    (degW : Fin n → Fin (kw85BitWidth n) → Nat) (s : Fin (kw85Prime n * kw85Prime n))
    (b b₁ : BoolCircuitBuilder (n * n)) (v : Fin n) {D : Nat} (hp0 : IsPrefix b b₁)
    (Ufn : (Fin (n * n) → Bool) → Finset (Fin n))
    (hact : ∀ v, WirePred b D (activeW v) (fun x => decide (v ∈ Ufn x)))
    (hdeg : ∀ v, BitVecBounded b D (degW v))
    (hdegEval : ∀ x v, evalBitVecWires b x (degW v) = activeDeg (graphOfAdjBits n x) (Ufn x) v) :
    let r := emitSeedMarkedStep n activeW degW s b₁ v
    IsPrefix b₁ r.1 ∧ r.1.size ≤ b₁.size + (18 * kw85BitWidth n + 8) ∧
      WirePred r.1 (D + 5 * kw85BitWidth n + 2) r.2
        (fun x => decide (v ∈ kw85MarkedSet (graphOfAdjBits n x) (Ufn x) (kw85Prime n) s)) := by
  dsimp only [emitSeedMarkedStep]
  set h := kw85SeedHash (kw85Prime n) s v.val
  set cap := min n (kw85Prime n / (2 * (h + 1)) + 1)
  have hcapLt : cap < 2 ^ kw85BitWidth n :=
    Nat.lt_of_le_of_lt (min_le_left _ _) (n_lt_two_pow_kw85BitWidth n)
  have sPos := emitDegPosCheck_spec n degW v b₁ ((hdeg v).mono hp0 (le_refl D)); dsimp only at sPos
  set rPos := emitDegPosCheck n degW v b₁
  have sLt := emitDegLtCapCheck_spec n degW v cap hcapLt rPos.1
    ((hdeg v).mono (hp0.trans sPos.1) (le_refl D))
  dsimp only at sLt
  set rLt := emitDegLtCapCheck n degW v cap rPos.1
  have sAnd1 := emit_and_spec rLt.1 (sPos.2.2.1.mono sLt.1 (le_refl _)) sLt.2.2.1
  dsimp only at sAnd1
  set rDegOk := rLt.1.emit (.and rPos.2 rLt.2)
  have p0A1 := hp0.trans (sPos.1.trans (sLt.1.trans sAnd1.1))
  have sAnd2 := emit_and_spec rDegOk.1 ((hact v).1.mono p0A1 (by omega)) sAnd1.2.2.1
  dsimp only at sAnd2
  refine ⟨sPos.1.trans (sLt.1.trans (sAnd1.1.trans sAnd2.1)),
    by have := sPos.2.1; have := sLt.2.1; have := sAnd1.2.1; have := sAnd2.2.1; omega,
    sAnd2.2.2.1.mono (IsPrefix.refl _) (by omega), fun x => ?_⟩
  rw [sAnd2.2.2.2 x, evalWire_of_isPrefix p0A1 x (hact v).1.lt_size, (hact v).2 x,
    sAnd1.2.2.2 x, evalWire_of_isPrefix sLt.1 x sPos.2.2.1.lt_size, sPos.2.2.2 x, sLt.2.2.2 x]
  dsimp only
  rw [evalBitVecWires_of_isPrefix hp0 x (hdeg v),
    evalBitVecWires_of_isPrefix (hp0.trans sPos.1) x (hdeg v), hdegEval x v]
  have hdLt := activeDeg_lt_n (graphOfAdjBits n x) (Ufn x) v
  have hiff := threshold_lt_iff_lt_cap (n := n) (q := kw85Prime n) (h := h) hdLt
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, kw85MarkedSet, Finset.mem_filter]
  rw [hiff]

/-- Helper C1: emit marked-vertex wires `markedW v` for seed `s`. -/
private def emitSeedMarked (n : Nat) (activeW : Fin n → Nat)
    (degW : Fin n → Fin (kw85BitWidth n) → Nat)
    (b : BoolCircuitBuilder (n * n)) (s : Fin (kw85Prime n * kw85Prime n)) :
    BoolCircuitBuilder (n * n) × (Fin n → Nat) :=
  emitFinMap (emitSeedMarkedStep n activeW degW s) b

private theorem emitSeedMarked_spec (n : Nat) (activeW : Fin n → Nat)
    (degW : Fin n → Fin (kw85BitWidth n) → Nat)
    (b : BoolCircuitBuilder (n * n)) (s : Fin (kw85Prime n * kw85Prime n)) {D : Nat}
    (Ufn : (Fin (n * n) → Bool) → Finset (Fin n))
    (hact : ∀ v, WirePred b D (activeW v) (fun x => decide (v ∈ Ufn x)))
    (hdeg : ∀ v, BitVecBounded b D (degW v))
    (hdegEval : ∀ x v, evalBitVecWires b x (degW v) =
      activeDeg (graphOfAdjBits n x) (Ufn x) v) :
    let q := kw85Prime n
    let w := kw85BitWidth n
    let r := emitSeedMarked n activeW degW b s
    IsPrefix b r.1 ∧ r.1.size ≤ b.size + n * (18 * w + 8) ∧
      ∀ v : Fin n, WirePred r.1 (D + 5 * w + 2) (r.2 v)
        (fun x => decide (v ∈ kw85MarkedSet (graphOfAdjBits n x) (Ufn x) q s)) :=
  emitFinMap_spec (f := emitSeedMarkedStep n activeW degW s)
    (P := fun b' v wire => WirePred b' (D + 5 * kw85BitWidth n + 2) wire
      (fun x => decide (v ∈ kw85MarkedSet (graphOfAdjBits n x) (Ufn x) (kw85Prime n) s)))
    (S := 18 * kw85BitWidth n + 8) (fun hp hw => wirePred_mono hp hw) b
    (fun b₁ v hp0 => emitSeedMarkedStep_spec n activeW degW s b b₁ v hp0 Ufn hact hdeg hdegEval)

/-- Per-neighbor conflict check helper for `emitSeedIndep`. -/
private def emitSeedIndepNbr (n : Nat) (adjW prioW : Fin n → Fin n → Nat)
    (markedW : Fin n → Nat) (v : Fin n) (b₂ : BoolCircuitBuilder (n * n)) (u : Fin n) :
    BoolCircuitBuilder (n * n) × Nat :=
  let r1 := b₂.emit (.and (adjW v u) (prioW v u))
  let r2 := r1.1.emit (.and r1.2 (markedW u))
  r2.1.emit (.not r2.2)

/-- Per-vertex step for `emitSeedIndep`. -/
private def emitSeedIndepStep (n : Nat) (adjW prioW : Fin n → Fin n → Nat)
    (markedW : Fin n → Nat) (b₁ : BoolCircuitBuilder (n * n)) (v : Fin n) :
    BoolCircuitBuilder (n * n) × Nat :=
  let rOk := emitFinMap (emitSeedIndepNbr n adjW prioW markedW v) b₁
  emitAndTree rOk.1 (markedW v :: (List.finRange n).map rOk.2)

/-- Helper C2: emit conflict-resolved independent-set wires `indepW v` from `markedW`. -/
private def emitSeedIndep (n : Nat) (adjW prioW : Fin n → Fin n → Nat)
    (markedW : Fin n → Nat) (b : BoolCircuitBuilder (n * n)) :
    BoolCircuitBuilder (n * n) × (Fin n → Nat) :=
  emitFinMap (emitSeedIndepStep n adjW prioW markedW) b

private theorem emitSeedIndep_spec (n : Nat) (adjW prioW : Fin n → Fin n → Nat)
    (markedW : Fin n → Nat) (b : BoolCircuitBuilder (n * n))
    (s : Fin (kw85Prime n * kw85Prime n)) {D : Nat} (hD1 : 1 ≤ D)
    (Ufn : (Fin (n * n) → Bool) → Finset (Fin n)) (hadj : AdjWires n b adjW)
    (hprio : ∀ v u, WirePred b D (prioW v u)
      (fun x => decide (degPriorityLt (graphOfAdjBits n x) (Ufn x) v u)))
    (hmark : ∀ v, WirePred b D (markedW v)
      (fun x => decide (v ∈ kw85MarkedSet (graphOfAdjBits n x) (Ufn x) (kw85Prime n) s))) :
    let r := emitSeedIndep n adjW prioW markedW b
    IsPrefix b r.1 ∧ r.1.size ≤ b.size + n * (n * 3 + n + 2) ∧
      ∀ v : Fin n, WirePred r.1 (D + 3 + Nat.log2 (n + 1) + 1) (r.2 v)
        (fun x => decide (v ∈ kw85IndepSet (graphOfAdjBits n x) (Ufn x) (kw85Prime n) s)) := by
  dsimp only [emitSeedIndep]
  refine emitFinMap_spec (f := emitSeedIndepStep n adjW prioW markedW)
    (P := fun b' v wire => WirePred b' (D + 3 + Nat.log2 (n + 1) + 1) wire
      (fun x => decide (v ∈ kw85IndepSet (graphOfAdjBits n x) (Ufn x) (kw85Prime n) s)))
    (S := n * 3 + n + 2) (fun hp hw => wirePred_mono hp hw) b (fun b₁ v hp1 => ?_)
  dsimp only [emitSeedIndepStep]
  have sOk := emitFinMap_spec (f := emitSeedIndepNbr n adjW prioW markedW v)
    (P := fun b₂ u wire => WirePred b₂ (D + 3) wire (fun x =>
      !(decide ((graphOfAdjBits n x).Adj v u) &&
        decide (degPriorityLt (graphOfAdjBits n x) (Ufn x) v u) &&
        decide (u ∈ kw85MarkedSet (graphOfAdjBits n x) (Ufn x) (kw85Prime n) s))))
    (S := 3) (fun hp hw => wirePred_mono hp hw) b₁
    (fun b₂ u hp2 => by
      dsimp only [emitSeedIndepNbr]
      have p02 := hp1.trans hp2
      have sa1 := emit_and_spec b₂ ((hadj v u).1.mono p02 hD1) ((hprio v u).1.mono p02 (le_refl D))
      dsimp only at sa1
      set r1 := b₂.emit (.and (adjW v u) (prioW v u))
      have sa2 := emit_and_spec r1.1 sa1.2.2.1 ((hmark u).1.mono (p02.trans sa1.1) (by omega))
      dsimp only at sa2
      set r2 := r1.1.emit (.and r1.2 (markedW u))
      have sn := emit_not_spec r2.1 sa2.2.2.1; dsimp only at sn
      exact ⟨sa1.1.trans (sa2.1.trans sn.1),
        by have := sa1.2.1; have := sa2.2.1; have := sn.2.1; omega,
        sn.2.2.1.mono (IsPrefix.refl _) (by omega), fun x => by
        rw [sn.2.2.2 x, sa2.2.2.2 x, sa1.2.2.2 x,
          evalWire_of_isPrefix p02 x (hadj v u).1.lt_size, (hadj v u).2 x,
          evalWire_of_isPrefix p02 x (hprio v u).1.lt_size, (hprio v u).2 x,
          evalWire_of_isPrefix (p02.trans sa1.1) x (hmark u).1.lt_size, (hmark u).2 x]⟩)
  dsimp only at sOk
  set rOk := emitFinMap (emitSeedIndepNbr n adjW prioW markedW v) b₁
  have hwsLen : (markedW v :: (List.finRange n).map rOk.2).length = n + 1 := by simp
  have sTree := emitAndTree_log2_spec rOk.1 (markedW v :: (List.finRange n).map rOk.2) (D := D + 3)
    (fun wire hw => by
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact (hmark v).1.mono (hp1.trans sOk.1) (by omega)
      · rcases List.mem_map.mp hw' with ⟨u, _, rfl⟩; exact (sOk.2.2 u).1)
  dsimp only at sTree; rw [hwsLen] at sTree
  refine ⟨sOk.1.trans sTree.1, by have := sOk.2.1; have := sTree.2.1; omega, sTree.2.2.1, fun x => ?_⟩
  rw [sTree.2.2.2 x, List.all_cons,
    evalWire_of_isPrefix (hp1.trans sOk.1) x (hmark v).1.lt_size, (hmark v).2 x, List.all_map]
  have hfn : ((fun wire => rOk.1.evalWire x wire) ∘ rOk.2) =
      (fun u => !(decide ((graphOfAdjBits n x).Adj v u) &&
        decide (degPriorityLt (graphOfAdjBits n x) (Ufn x) v u) &&
        decide (u ∈ kw85MarkedSet (graphOfAdjBits n x) (Ufn x) (kw85Prime n) s))) := by
    funext u; exact (sOk.2.2 u).2 x
  rw [hfn, all_finRange_eq_decide]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, kw85IndepSet, Finset.mem_filter, mem_activeNbhd]
  constructor
  · rintro ⟨hvM, hall⟩
    refine ⟨hvM, fun u ⟨_, hadj⟩ hprio huM => ?_⟩
    rcases hall u with (hnotAdj | hnotPrio) | hnotM
    · exact hnotAdj hadj
    · exact hnotPrio hprio
    · exact hnotM huM
  · rintro ⟨hvM, hall⟩
    refine ⟨hvM, fun u => ?_⟩
    by_cases huM : u ∈ kw85MarkedSet (graphOfAdjBits n x) (Ufn x) (kw85Prime n) s
    · by_cases hadj : (graphOfAdjBits n x).Adj v u
      · by_cases hpr : degPriorityLt (graphOfAdjBits n x) (Ufn x) v u
        · exact False.elim (hall u ⟨kw85MarkedSet_subset _ _ _ _ huM, hadj⟩ hpr huM)
        · exact Or.inl (Or.inr hpr)
      · exact Or.inl (Or.inl hadj)
    · exact Or.inr huM

/-- Per-vertex step for `emitSeedClosed`. -/
private def emitSeedClosedStep (n : Nat) (adjW : Fin n → Fin n → Nat)
    (activeW indepW : Fin n → Nat) (b₁ : BoolCircuitBuilder (n * n)) (v : Fin n) :
    BoolCircuitBuilder (n * n) × Nat :=
  let rHit := emitFinMap (fun b₂ u => b₂.emit (.and (adjW u v) (indepW u))) b₁
  let rAny := emitOrTree rHit.1 ((List.finRange n).map rHit.2)
  let rAct := rAny.1.emit (.and (activeW v) rAny.2)
  rAct.1.emit (.or (indepW v) rAct.2)

private theorem emitSeedClosedStep_spec (n : Nat) (adjW : Fin n → Fin n → Nat)
    (activeW indepW : Fin n → Nat) (b b₁ : BoolCircuitBuilder (n * n)) (v : Fin n)
    {D : Nat} (hD1 : 1 ≤ D) (hp1 : IsPrefix b b₁)
    (Ufn Ifn : (Fin (n * n) → Bool) → Finset (Fin n)) (hadj : AdjWires n b adjW)
    (hact : ∀ v, WirePred b D (activeW v) (fun x => decide (v ∈ Ufn x)))
    (hind : ∀ v, WirePred b D (indepW v) (fun x => decide (v ∈ Ifn x))) :
    let r := emitSeedClosedStep n adjW activeW indepW b₁ v
    IsPrefix b₁ r.1 ∧ r.1.size ≤ b₁.size + (n + n + 3) ∧
      WirePred r.1 (D + 1 + Nat.log2 n + 3) r.2
        (fun x => decide (v ∈ closedNbhdOn (graphOfAdjBits n x) (Ufn x) (Ifn x))) := by
  dsimp only [emitSeedClosedStep]
  let fHit : BoolCircuitBuilder (n * n) → Fin n → BoolCircuitBuilder (n * n) × Nat :=
    fun b₂ u => b₂.emit (.and (adjW u v) (indepW u))
  have sHit := emitFinMap_spec (f := fHit)
    (P := fun b₂ u wire => WirePred b₂ (D + 1) wire
      (fun x => decide ((graphOfAdjBits n x).Adj u v) && decide (u ∈ Ifn x)))
    (S := 1) (fun hp hw => wirePred_mono hp hw) b₁
    (fun b₂ u hp2 => by
      dsimp only [fHit]
      have p02 := hp1.trans hp2
      have sa := emit_and_spec b₂ ((hadj u v).1.mono p02 hD1) ((hind u).1.mono p02 (le_refl D))
      dsimp only at sa
      exact ⟨sa.1, by have := sa.2.1; omega, sa.2.2.1, fun x => by
        rw [sa.2.2.2 x, evalWire_of_isPrefix p02 x (hadj u v).1.lt_size, (hadj u v).2 x,
          evalWire_of_isPrefix p02 x (hind u).1.lt_size, (hind u).2 x]⟩)
  dsimp only at sHit
  set rHit := emitFinMap fHit b₁
  have hwsLen : ((List.finRange n).map rHit.2).length = n := by simp
  have sAny := emitOrTree_log2_spec rHit.1 ((List.finRange n).map rHit.2) (D := D + 1)
    (fun wire hw => by rcases List.mem_map.mp hw with ⟨u, _, rfl⟩; exact (sHit.2.2 u).1)
  dsimp only at sAny; rw [hwsLen] at sAny
  set rAny := emitOrTree rHit.1 ((List.finRange n).map rHit.2)
  have p0A := hp1.trans (sHit.1.trans sAny.1)
  have sAct := emit_and_spec rAny.1 ((hact v).1.mono p0A (by omega)) sAny.2.2.1; dsimp only at sAct
  set rAct := rAny.1.emit (.and (activeW v) rAny.2)
  have sOr := emit_or_spec rAct.1 ((hind v).1.mono (p0A.trans sAct.1) (by omega)) sAct.2.2.1
  dsimp only at sOr
  refine ⟨sHit.1.trans (sAny.1.trans (sAct.1.trans sOr.1)),
    by have := sHit.2.1; have := sAny.2.1; have := sAct.2.1; have := sOr.2.1; omega,
    sOr.2.2.1.mono (IsPrefix.refl _) (by omega), fun x => ?_⟩
  rw [sOr.2.2.2 x, evalWire_of_isPrefix (p0A.trans sAct.1) x (hind v).1.lt_size, (hind v).2 x,
    sAct.2.2.2 x, evalWire_of_isPrefix p0A x (hact v).1.lt_size, (hact v).2 x,
    sAny.2.2.2 x, List.any_map]
  have hfn : ((fun wire => rHit.1.evalWire x wire) ∘ rHit.2) =
      (fun u => decide ((graphOfAdjBits n x).Adj u v) && decide (u ∈ Ifn x)) := by
    funext u; exact (sHit.2.2 u).2 x
  rw [hfn, any_finRange_eq_decide]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, mem_closedNbhdOn]
  exact or_congr_right (and_congr_right fun _ => exists_congr fun _ => and_comm)

/-- Helper C3: emit closed-neighborhood wires `closedW v` from `indepW`. -/
private def emitSeedClosed (n : Nat) (adjW : Fin n → Fin n → Nat)
    (activeW indepW : Fin n → Nat) (b : BoolCircuitBuilder (n * n)) :
    BoolCircuitBuilder (n * n) × (Fin n → Nat) :=
  emitFinMap (emitSeedClosedStep n adjW activeW indepW) b

private theorem emitSeedClosed_spec (n : Nat) (adjW : Fin n → Fin n → Nat)
    (activeW indepW : Fin n → Nat) (b : BoolCircuitBuilder (n * n)) {D : Nat} (hD1 : 1 ≤ D)
    (Ufn Ifn : (Fin (n * n) → Bool) → Finset (Fin n)) (hadj : AdjWires n b adjW)
    (hact : ∀ v, WirePred b D (activeW v) (fun x => decide (v ∈ Ufn x)))
    (hind : ∀ v, WirePred b D (indepW v) (fun x => decide (v ∈ Ifn x))) :
    let r := emitSeedClosed n adjW activeW indepW b
    IsPrefix b r.1 ∧ r.1.size ≤ b.size + n * (n + n + 3) ∧
      ∀ v : Fin n, WirePred r.1 (D + 1 + Nat.log2 n + 3) (r.2 v)
        (fun x => decide (v ∈ closedNbhdOn (graphOfAdjBits n x) (Ufn x) (Ifn x))) :=
  emitFinMap_spec (f := emitSeedClosedStep n adjW activeW indepW)
    (P := fun b' v wire => WirePred b' (D + 1 + Nat.log2 n + 3) wire
      (fun x => decide (v ∈ closedNbhdOn (graphOfAdjBits n x) (Ufn x) (Ifn x))))
    (S := n + n + 3) (fun hp hw => wirePred_mono hp hw) b
    (fun b₁ v hp1 => emitSeedClosedStep_spec n adjW activeW indepW b b₁ v hD1 hp1 Ufn Ifn hadj hact hind)

/-- Per-edge indicator step for `emitSeedScore`. -/
private def emitSeedScoreEdge (n : Nat) (adjW : Fin n → Fin n → Nat)
    (activeW closedW : Fin n → Nat) (b₁ : BoolCircuitBuilder (n * n)) (e : Fin (n * n)) :
    BoolCircuitBuilder (n * n) × Nat :=
  let p := finSqEquiv n e
  let r1 := b₁.emit (.and (activeW p.1) (activeW p.2))
  let r2 := r1.1.emit (.and r1.2 (adjW p.1 p.2))
  let r3 := r2.1.emit (.or (closedW p.1) (closedW p.2))
  r3.1.emit (.and r2.2 r3.2)

private theorem emitSeedScoreEdge_spec (n : Nat) (adjW : Fin n → Fin n → Nat)
    (activeW closedW : Fin n → Nat) (b b₁ : BoolCircuitBuilder (n * n)) (e : Fin (n * n))
    {D : Nat} (hD1 : 1 ≤ D) (hp1 : IsPrefix b b₁)
    (Ufn Ifn : (Fin (n * n) → Bool) → Finset (Fin n)) (hadj : AdjWires n b adjW)
    (hact : ∀ v, WirePred b D (activeW v) (fun x => decide (v ∈ Ufn x)))
    (hclosed : ∀ v, WirePred b D (closedW v)
      (fun x => decide (v ∈ closedNbhdOn (graphOfAdjBits n x) (Ufn x) (Ifn x)))) :
    let r := emitSeedScoreEdge n adjW activeW closedW b₁ e
    IsPrefix b₁ r.1 ∧ r.1.size ≤ b₁.size + 4 ∧
      WirePred r.1 (D + 3) r.2
        (fun x => decide (finSqEquiv n e ∈ removedDirEdges (graphOfAdjBits n x) (Ufn x) (Ifn x))) := by
  dsimp only [emitSeedScoreEdge]
  set p := finSqEquiv n e
  have sa1 := emit_and_spec b₁ ((hact p.1).1.mono hp1 (le_refl D)) ((hact p.2).1.mono hp1 (le_refl D))
  dsimp only at sa1
  set r1 := b₁.emit (.and (activeW p.1) (activeW p.2))
  have sa2 := emit_and_spec r1.1 sa1.2.2.1 ((hadj p.1 p.2).1.mono (hp1.trans sa1.1) (by omega))
  dsimp only at sa2
  set r2 := r1.1.emit (.and r1.2 (adjW p.1 p.2))
  have p02 := hp1.trans (sa1.1.trans sa2.1)
  have so3 := emit_or_spec r2.1 ((hclosed p.1).1.mono p02 (le_refl D)) ((hclosed p.2).1.mono p02 (le_refl D))
  dsimp only at so3
  set r3 := r2.1.emit (.or (closedW p.1) (closedW p.2))
  have sa4 := emit_and_spec r3.1 (sa2.2.2.1.mono so3.1 (le_refl _)) (so3.2.2.1.mono (IsPrefix.refl _) (by omega))
  dsimp only at sa4
  refine ⟨sa1.1.trans (sa2.1.trans (so3.1.trans sa4.1)),
    by have := sa1.2.1; have := sa2.2.1; have := so3.2.1; have := sa4.2.1; omega,
    sa4.2.2.1.mono (IsPrefix.refl _) (by omega), fun x => ?_⟩
  rw [sa4.2.2.2 x, evalWire_of_isPrefix so3.1 x sa2.2.2.1.lt_size, sa2.2.2.2 x, sa1.2.2.2 x,
    evalWire_of_isPrefix hp1 x (hact p.1).1.lt_size, (hact p.1).2 x,
    evalWire_of_isPrefix hp1 x (hact p.2).1.lt_size, (hact p.2).2 x,
    evalWire_of_isPrefix (hp1.trans sa1.1) x (hadj p.1 p.2).1.lt_size, (hadj p.1 p.2).2 x,
    so3.2.2.2 x, evalWire_of_isPrefix p02 x (hclosed p.1).1.lt_size, (hclosed p.1).2 x,
    evalWire_of_isPrefix p02 x (hclosed p.2).1.lt_size, (hclosed p.2).2 x]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, removedDirEdges,
    Finset.mem_filter, mem_dirEdgeFinset]
  exact and_congr_left fun _ => and_assoc

/-- Helper C4: emit removed directed-edge count `scoreW` from `closedW`. -/
private def emitSeedScore (n : Nat) (adjW : Fin n → Fin n → Nat)
    (activeW closedW : Fin n → Nat) (b : BoolCircuitBuilder (n * n)) :
    BoolCircuitBuilder (n * n) × (Fin (kw85BitWidth n) → Nat) :=
  let w := kw85BitWidth n
  let rEdges := emitFinMap (emitSeedScoreEdge n adjW activeW closedW) b
  emitPopcount w rEdges.1 ((List.finRange (n * n)).map rEdges.2)

private theorem emitSeedScore_spec (n : Nat) (adjW : Fin n → Fin n → Nat)
    (activeW closedW : Fin n → Nat) (b : BoolCircuitBuilder (n * n)) {D : Nat} (hD1 : 1 ≤ D)
    (Ufn Ifn : (Fin (n * n) → Bool) → Finset (Fin n)) (hadj : AdjWires n b adjW)
    (hact : ∀ v, WirePred b D (activeW v) (fun x => decide (v ∈ Ufn x)))
    (hclosed : ∀ v, WirePred b D (closedW v)
      (fun x => decide (v ∈ closedNbhdOn (graphOfAdjBits n x) (Ufn x) (Ifn x)))) :
    let w := kw85BitWidth n
    let r := emitSeedScore n adjW activeW closedW b
    IsPrefix b r.1 ∧
      r.1.size ≤ b.size + n * n * 4 + (30 * w + 3) * (n * n + 1) + 15 * w + 1 ∧
      BitVecBounded r.1 (D + 3 + 12 * (Nat.log2 (n * n) + 1) + 6 * w) r.2 ∧
      ∀ x, evalBitVecWires r.1 x r.2 =
        (removedDirEdges (graphOfAdjBits n x) (Ufn x) (Ifn x)).card := by
  dsimp only [emitSeedScore]
  have hwPos : 1 ≤ kw85BitWidth n := by have := kw85BitWidth_ge_two n; omega
  have sEdges := emitFinMap_spec (f := emitSeedScoreEdge n adjW activeW closedW)
    (P := fun b' (e : Fin (n * n)) wire => WirePred b' (D + 3) wire
      (fun x => decide (finSqEquiv n e ∈ removedDirEdges (graphOfAdjBits n x) (Ufn x) (Ifn x))))
    (S := 4) (fun hp hw => wirePred_mono hp hw) b
    (fun b₁ e hp1 => emitSeedScoreEdge_spec n adjW activeW closedW b b₁ e hD1 hp1 Ufn Ifn hadj hact hclosed)
  dsimp only at sEdges
  set rEdges := emitFinMap (emitSeedScoreEdge n adjW activeW closedW) b
  have hELen : ((List.finRange (n * n)).map rEdges.2).length = n * n := by simp
  have sScore := emitPopcount_spec (kw85BitWidth n) hwPos rEdges.1 ((List.finRange (n * n)).map rEdges.2)
    (D := D + 3)
    (fun wire hw => by rcases List.mem_map.mp hw with ⟨e, _, rfl⟩; exact (sEdges.2.2 e).1)
    (by rw [hELen]; exact sq_lt_two_pow_kw85BitWidth n)
  dsimp only at sScore; rw [hELen] at sScore
  refine ⟨sEdges.1.trans sScore.1, by have := sEdges.2.1; have := sScore.2.1; omega,
    sScore.2.2.1, fun x => ?_⟩
  rw [sScore.2.2.2 x, List.countP_map]
  have hfn : ((fun wire => rEdges.1.evalWire x wire) ∘ rEdges.2) =
      (fun e => decide (finSqEquiv n e ∈ removedDirEdges (graphOfAdjBits n x) (Ufn x) (Ifn x))) := by
    funext e; exact (sEdges.2.2 e).2 x
  rw [hfn, countP_finRange_eq_card]
  refine Finset.card_bij (fun e _ => finSqEquiv n e) ?_ ?_ ?_
  · intro e he; exact decide_eq_true_eq.mp (Finset.mem_filter.mp he).2
  · intro e₁ _ e₂ _ hEq; exact (finSqEquiv n).injective hEq
  · intro p hp; exact ⟨(finSqEquiv n).symm p, by simp [hp], (finSqEquiv n).apply_symm_apply p⟩

/-- Stage C (per seed `s`): emit `(indepW, closedW, scoreW)` for a fixed seed `s : Fin (q * q)`. -/
private def emitSeedEval (n : Nat) (adjW prioW : Fin n → Fin n → Nat)
    (activeW : Fin n → Nat) (degW : Fin n → Fin (kw85BitWidth n) → Nat)
    (b : BoolCircuitBuilder (n * n)) (s : Fin (kw85Prime n * kw85Prime n)) :
    BoolCircuitBuilder (n * n) ×
      (Fin n → Nat) × (Fin n → Nat) × (Fin (kw85BitWidth n) → Nat) :=
  let rMarked := emitSeedMarked n activeW degW b s
  let rIndep := emitSeedIndep n adjW prioW rMarked.2 rMarked.1
  let rClosed := emitSeedClosed n adjW activeW rIndep.2 rIndep.1
  let rScore := emitSeedScore n adjW activeW rClosed.2 rClosed.1
  (rScore.1, rIndep.2, rClosed.2, rScore.2)

/-- Per-seed depth increment of `emitSeedEval`. -/
private def seedEvalDepthDelta (n : Nat) : Nat :=
  let w := kw85BitWidth n
  11 * w + 2 * (Nat.log2 (n + 1) + 1) + 12 * (Nat.log2 (n * n) + 1) + 16

/-- Per-seed size increment of `emitSeedEval`. -/
private def seedEvalSizeBound (n : Nat) : Nat :=
  let w := kw85BitWidth n
  n * (18 * w + 8) + n * (n * 3 + n + 2) + n * (n + n + 3) +
    n * n * 4 + (30 * w + 3) * (n * n + 1) + 15 * w + 1

private theorem emitSeedEval_spec (n : Nat) (adjW prioW : Fin n → Fin n → Nat)
    (activeW : Fin n → Nat) (degW : Fin n → Fin (kw85BitWidth n) → Nat)
    (b : BoolCircuitBuilder (n * n)) (s : Fin (kw85Prime n * kw85Prime n))
    {D : Nat} (hD1 : 1 ≤ D) (hadj : AdjWires n b adjW) (hact : ∀ v, WireBounded b D (activeW v))
    (hdeg : ∀ v, BitVecBounded b D (degW v))
    (hdegEval : ∀ x v, evalBitVecWires b x (degW v) =
      activeDeg (graphOfAdjBits n x)
        (Finset.univ.filter (fun u => b.evalWire x (activeW u) = true)) v)
    (hprio : ∀ v u, WirePred b D (prioW v u)
      (fun x => decide (degPriorityLt (graphOfAdjBits n x)
        (Finset.univ.filter (fun t => b.evalWire x (activeW t) = true)) v u))) :
    let q := kw85Prime n
    let r := emitSeedEval n adjW prioW activeW degW b s
    let D_out := D + seedEvalDepthDelta n
    IsPrefix b r.1 ∧ r.1.size ≤ b.size + seedEvalSizeBound n ∧
      (∀ v, WireBounded r.1 D_out (r.2.1 v)) ∧
      (∀ v, WireBounded r.1 D_out (r.2.2.1 v)) ∧
      BitVecBounded r.1 D_out r.2.2.2 ∧
      (∀ x v, r.1.evalWire x (r.2.1 v) =
        decide (v ∈ kw85IndepSet (graphOfAdjBits n x)
          (Finset.univ.filter (fun u => b.evalWire x (activeW u) = true)) q s)) ∧
      (∀ x v, r.1.evalWire x (r.2.2.1 v) =
        decide (v ∈ closedNbhdOn (graphOfAdjBits n x)
          (Finset.univ.filter (fun u => b.evalWire x (activeW u) = true))
          (kw85IndepSet (graphOfAdjBits n x)
            (Finset.univ.filter (fun u => b.evalWire x (activeW u) = true)) q s))) ∧
      (∀ x, evalBitVecWires r.1 x r.2.2.2 =
        kw85SeedScore (graphOfAdjBits n x)
          (Finset.univ.filter (fun u => b.evalWire x (activeW u) = true)) q s) := by
  dsimp only [emitSeedEval]
  let Ufn : (Fin (n * n) → Bool) → Finset (Fin n) :=
    fun x => Finset.univ.filter (fun u => b.evalWire x (activeW u) = true)
  let Ifn : (Fin (n * n) → Bool) → Finset (Fin n) :=
    fun x => kw85IndepSet (graphOfAdjBits n x) (Ufn x) (kw85Prime n) s
  have hactSpec : ∀ v, WirePred b D (activeW v) (fun x => decide (v ∈ Ufn x)) :=
    fun v => ⟨hact v, fun x => by simp [Ufn]⟩
  have sM := emitSeedMarked_spec n activeW degW b s Ufn hactSpec hdeg hdegEval; dsimp only at sM
  set rMarked := emitSeedMarked n activeW degW b s
  have sI := emitSeedIndep_spec n adjW prioW rMarked.2 rMarked.1 s
    (D := D + 5 * kw85BitWidth n + 2) (by omega) Ufn
    (fun u v => wirePred_mono sM.1 (hadj u v))
    (fun v u => wirePred_mono_le sM.1 (by omega) (hprio v u))
    sM.2.2
  dsimp only at sI
  set rIndep := emitSeedIndep n adjW prioW rMarked.2 rMarked.1
  have p0I := sM.1.trans sI.1
  have sC := emitSeedClosed_spec n adjW activeW rIndep.2 rIndep.1
    (D := D + 5 * kw85BitWidth n + 2 + 3 + Nat.log2 (n + 1) + 1) (by omega) Ufn Ifn
    (fun u v => wirePred_mono p0I (hadj u v))
    (fun v => wirePred_mono_le p0I (by omega) (hactSpec v))
    sI.2.2
  dsimp only at sC
  set rClosed := emitSeedClosed n adjW activeW rIndep.2 rIndep.1
  have p0C := p0I.trans sC.1
  have sS := emitSeedScore_spec n adjW activeW rClosed.2 rClosed.1
    (D := D + 5 * kw85BitWidth n + 2 + 3 + Nat.log2 (n + 1) + 1 + 1 + Nat.log2 n + 3) (by omega) Ufn Ifn
    (fun u v => wirePred_mono p0C (hadj u v))
    (fun v => wirePred_mono_le p0C (by omega) (hactSpec v))
    sC.2.2
  dsimp only at sS
  have hlogMono : Nat.log2 n ≤ Nat.log2 (n + 1) := nat_log2_mono (by omega)
  refine ⟨p0C.trans sS.1, ?_, ?_, ?_, ?_, ?_, ?_, sS.2.2.2⟩
  · dsimp only [seedEvalSizeBound]
    have := sM.2.1; have := sI.2.1; have := sC.2.1; have := sS.2.1; omega
  · intro v; exact (sI.2.2 v).1.mono (sC.1.trans sS.1) (by dsimp only [seedEvalDepthDelta]; omega)
  · intro v; exact (sC.2.2 v).1.mono sS.1 (by dsimp only [seedEvalDepthDelta]; omega)
  · exact sS.2.2.1.mono (IsPrefix.refl _) (by dsimp only [seedEvalDepthDelta]; omega)
  · intro x v; rw [evalWire_of_isPrefix (sC.1.trans sS.1) x (sI.2.2 v).1.lt_size, (sI.2.2 v).2 x]
  · intro x v; rw [evalWire_of_isPrefix sS.1 x (sC.2.2 v).1.lt_size, (sC.2.2 v).2 x]

/-- Per-pair comparison helper for `emitWinFlags`. -/
private def emitWinCond (n : Nat)
    (scoreW : Fin (kw85Prime n * kw85Prime n) → Fin (kw85BitWidth n) → Nat)
    (s : Fin (kw85Prime n * kw85Prime n)) (b₂ : BoolCircuitBuilder (n * n))
    (t : Fin (kw85Prime n * kw85Prime n)) : BoolCircuitBuilder (n * n) × Nat :=
  if t.val < s.val then
    emitBitVecLt b₂ (scoreW t) (scoreW s)
  else
    let rLt := emitBitVecLt b₂ (scoreW s) (scoreW t)
    rLt.1.emit (.not rLt.2)

/-- Per-seed step for `emitWinFlags`. -/
private def emitWinFlagStep (n : Nat)
    (scoreW : Fin (kw85Prime n * kw85Prime n) → Fin (kw85BitWidth n) → Nat)
    (b₁ : BoolCircuitBuilder (n * n)) (s : Fin (kw85Prime n * kw85Prime n)) :
    BoolCircuitBuilder (n * n) × Nat :=
  let q := kw85Prime n
  let rCond := emitFinMap (emitWinCond n scoreW s) b₁
  emitAndTree rCond.1 ((List.finRange (q * q)).map rCond.2)

/-- Helper D: emit parallel first-maximizer indicator wires `winW s` over all `q²` seeds. -/
private def emitWinFlags (n : Nat)
    (scoreW : Fin (kw85Prime n * kw85Prime n) → Fin (kw85BitWidth n) → Nat)
    (b : BoolCircuitBuilder (n * n)) :
    BoolCircuitBuilder (n * n) × (Fin (kw85Prime n * kw85Prime n) → Nat) :=
  emitFinMap (emitWinFlagStep n scoreW) b

private theorem emitWinFlags_spec (n : Nat)
    (scoreW : Fin (kw85Prime n * kw85Prime n) → Fin (kw85BitWidth n) → Nat)
    (b : BoolCircuitBuilder (n * n)) {D : Nat}
    (Ufn : (Fin (n * n) → Bool) → Finset (Fin n))
    (hscore : ∀ s, BitVecBounded b D (scoreW s) ∧
      ∀ x, evalBitVecWires b x (scoreW s) =
        kw85SeedScore (graphOfAdjBits n x) (Ufn x) (kw85Prime n) s) :
    let q := kw85Prime n
    let w := kw85BitWidth n
    let r := emitWinFlags n scoreW b
    IsPrefix b r.1 ∧ r.1.size ≤ b.size + q * q * (q * q * (9 * w + 2) + q * q + 1) ∧
      ∀ s : Fin (q * q), WirePred r.1 (D + 5 * w + 1 + Nat.log2 (q * q) + 1) (r.2 s)
        (fun x => decide (s = kw85FindGoodSeed (graphOfAdjBits n x) (Ufn x))) := by
  dsimp only [emitWinFlags]
  have hq2Pos : 0 < kw85Prime n * kw85Prime n :=
    Nat.mul_pos (kw85Prime_prime n).pos (kw85Prime_prime n).pos
  refine emitFinMap_spec (f := emitWinFlagStep n scoreW)
    (P := fun b' (s : Fin (kw85Prime n * kw85Prime n)) wire =>
      WirePred b' (D + 5 * kw85BitWidth n + 1 + Nat.log2 (kw85Prime n * kw85Prime n) + 1) wire
        (fun x => decide (s = kw85FindGoodSeed (graphOfAdjBits n x) (Ufn x))))
    (S := kw85Prime n * kw85Prime n * (9 * kw85BitWidth n + 2) + kw85Prime n * kw85Prime n + 1)
    (fun hp hw => wirePred_mono hp hw) b (fun b₁ s hp1 => ?_)
  dsimp only [emitWinFlagStep]
  have sCond := emitFinMap_spec (f := emitWinCond n scoreW s)
    (P := fun b₂ (t : Fin (kw85Prime n * kw85Prime n)) wire =>
      WirePred b₂ (D + 5 * kw85BitWidth n + 1) wire (fun x =>
        if t.val < s.val then
          decide (kw85SeedScore (graphOfAdjBits n x) (Ufn x) (kw85Prime n) t <
            kw85SeedScore (graphOfAdjBits n x) (Ufn x) (kw85Prime n) s)
        else
          decide (kw85SeedScore (graphOfAdjBits n x) (Ufn x) (kw85Prime n) t ≤
            kw85SeedScore (graphOfAdjBits n x) (Ufn x) (kw85Prime n) s)))
    (S := 9 * kw85BitWidth n + 2) (fun hp hw => wirePred_mono hp hw) b₁
    (fun b₂ t hp2 => by
      dsimp only [emitWinCond]
      have p02 := hp1.trans hp2
      by_cases hts : t.val < s.val
      · simp only [hts, ↓reduceIte]
        have sLt := emitBitVecLt_spec b₂ (scoreW t) (scoreW s)
          ((hscore t).1.mono p02 (le_refl D)) ((hscore s).1.mono p02 (le_refl D))
        dsimp only at sLt
        exact ⟨sLt.1, by have := sLt.2.1; omega, sLt.2.2.1.mono (IsPrefix.refl _) (by omega), fun x => by
          rw [sLt.2.2.2 x, evalBitVecWires_of_isPrefix p02 x (hscore t).1,
            evalBitVecWires_of_isPrefix p02 x (hscore s).1, (hscore t).2 x, (hscore s).2 x]⟩
      · simp only [hts, ↓reduceIte]
        have sLt := emitBitVecLt_spec b₂ (scoreW s) (scoreW t)
          ((hscore s).1.mono p02 (le_refl D)) ((hscore t).1.mono p02 (le_refl D))
        dsimp only at sLt
        set rLt := emitBitVecLt b₂ (scoreW s) (scoreW t)
        have sN := emit_not_spec rLt.1 sLt.2.2.1; dsimp only at sN
        exact ⟨sLt.1.trans sN.1, by have := sLt.2.1; have := sN.2.1; omega, sN.2.2.1, fun x => by
          rw [sN.2.2.2 x, sLt.2.2.2 x, evalBitVecWires_of_isPrefix p02 x (hscore s).1,
            evalBitVecWires_of_isPrefix p02 x (hscore t).1, (hscore s).2 x, (hscore t).2 x]
          exact Bool.eq_iff_iff.mpr (by
            simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Nat.not_lt])⟩)
  dsimp only at sCond
  set rCond := emitFinMap (emitWinCond n scoreW s) b₁
  have hCLen : ((List.finRange (kw85Prime n * kw85Prime n)).map rCond.2).length =
      kw85Prime n * kw85Prime n := by simp
  have sTree := emitAndTree_log2_spec rCond.1 ((List.finRange (kw85Prime n * kw85Prime n)).map rCond.2)
    (D := D + 5 * kw85BitWidth n + 1)
    (fun wire hw => by rcases List.mem_map.mp hw with ⟨t, _, rfl⟩; exact (sCond.2.2 t).1)
  dsimp only at sTree; rw [hCLen] at sTree
  refine ⟨sCond.1.trans sTree.1, by have := sCond.2.1; have := sTree.2.1; omega, sTree.2.2.1, fun x => ?_⟩
  rw [sTree.2.2.2 x, List.all_map]
  have hfn : ((fun wire => rCond.1.evalWire x wire) ∘ rCond.2) =
      (fun t => if t.val < s.val then
        decide (kw85SeedScore (graphOfAdjBits n x) (Ufn x) (kw85Prime n) t <
          kw85SeedScore (graphOfAdjBits n x) (Ufn x) (kw85Prime n) s)
      else
        decide (kw85SeedScore (graphOfAdjBits n x) (Ufn x) (kw85Prime n) t ≤
          kw85SeedScore (graphOfAdjBits n x) (Ufn x) (kw85Prime n) s)) := by
    funext t; exact (sCond.2.2 t).2 x
  rw [hfn, all_finRange_eq_decide]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro hall
    have hfm : IsFirstMax (kw85SeedScore (graphOfAdjBits n x) (Ufn x) (kw85Prime n)) s := by
      refine ⟨fun t hlt => ?_, fun t => ?_⟩
      · have ht := hall t; simp only [hlt, ↓reduceIte, decide_eq_true_eq] at ht; exact ht
      · by_cases hlt : t.val < s.val
        · have ht := hall t; simp only [hlt, ↓reduceIte, decide_eq_true_eq] at ht; exact le_of_lt ht
        · have ht := hall t; simp only [hlt, ↓reduceIte, decide_eq_true_eq] at ht; exact ht
    exact eq_firstArgMax_of_isFirstMax hq2Pos _ hfm
  · intro hEq t
    subst hEq
    have hfm := firstArgMax_isFirstMax hq2Pos (kw85SeedScore (graphOfAdjBits n x) (Ufn x) (kw85Prime n))
    split_ifs with hlt
    · exact decide_eq_true_eq.mpr (hfm.1 t hlt)
    · exact decide_eq_true_eq.mpr (hfm.2 t)

private def emitMuxOr {V m : Nat} (winW valW : Fin m → Nat) (b₁ : BoolCircuitBuilder V) :
    BoolCircuitBuilder V × Nat :=
  let rSel := emitFinMap (fun b₂ s => b₂.emit (.and (winW s) (valW s))) b₁
  emitOrTree rSel.1 ((List.finRange m).map rSel.2)

private theorem emitMuxOr_spec {V m D : Nat} (b b₁ : BoolCircuitBuilder V) (hp : IsPrefix b b₁)
    (winW valW : Fin m → Nat)
    (winFn : (Fin V → Bool) → Fin m) (valPred : (Fin V → Bool) → Fin m → Bool)
    (hwin : ∀ s, WirePred b D (winW s) (fun x => decide (s = winFn x)))
    (hval : ∀ s, WirePred b D (valW s) (fun x => valPred x s)) :
    let rOr := emitMuxOr winW valW b₁
    IsPrefix b₁ rOr.1 ∧ rOr.1.size ≤ b₁.size + (2 * m + 1) ∧
      WirePred rOr.1 (D + 1 + Nat.log2 m + 1) rOr.2 (fun x => valPred x (winFn x)) := by
  dsimp only [emitMuxOr]
  let fSel : BoolCircuitBuilder V → Fin m → BoolCircuitBuilder V × Nat :=
    fun b₂ s => b₂.emit (.and (winW s) (valW s))
  have sSel := emitFinMap_spec (f := fSel)
    (P := fun b₂ s wire => WirePred b₂ (D + 1) wire (fun x => decide (s = winFn x) && valPred x s))
    (S := 1) (fun hp' hw => wirePred_mono hp' hw) b₁
    (fun b₂ s hp2 => by
      dsimp only [fSel]
      have p02 := hp.trans hp2
      have sa := emit_and_spec b₂ ((hwin s).1.mono p02 (le_refl D)) ((hval s).1.mono p02 (le_refl D))
      dsimp only at sa
      exact ⟨sa.1, by have := sa.2.1; omega, sa.2.2.1, fun x => by
        rw [sa.2.2.2 x, evalWire_of_isPrefix p02 x (hwin s).1.lt_size, (hwin s).2 x,
          evalWire_of_isPrefix p02 x (hval s).1.lt_size, (hval s).2 x]⟩)
  dsimp only at sSel
  set rSel := emitFinMap fSel b₁
  have hLen : ((List.finRange m).map rSel.2).length = m := by simp
  have sOr := emitOrTree_log2_spec rSel.1 ((List.finRange m).map rSel.2) (D := D + 1)
    (fun wire hw => by rcases List.mem_map.mp hw with ⟨s, _, rfl⟩; exact (sSel.2.2 s).1)
  dsimp only at sOr; rw [hLen] at sOr
  refine ⟨sSel.1.trans sOr.1,
    by have h1 := sSel.2.1; rw [Nat.mul_one] at h1; have h2 := sOr.2.1; omega, sOr.2.2.1, fun x => ?_⟩
  rw [sOr.2.2.2 x, List.any_map]
  have hfn : ((fun wire => rSel.1.evalWire x wire) ∘ rSel.2) =
      (fun s => decide (s = winFn x) && valPred x s) := by
    funext s; exact (sSel.2.2 s).2 x
  rw [hfn, any_finRange_eq_decide]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  exact ⟨fun ⟨s, hs, hvs⟩ => hs ▸ hvs, fun hv => ⟨winFn x, rfl, hv⟩⟩

/-- Per-vertex update step for `emitRoundUpdate`. -/
private def emitRoundUpdateStep (n : Nat)
    (inMISW activeW : Fin n → Nat)
    (winW : Fin (kw85Prime n * kw85Prime n) → Nat)
    (indepW closedW : Fin (kw85Prime n * kw85Prime n) → Fin n → Nat)
    (b₁ : BoolCircuitBuilder (n * n)) (v : Fin n) : BoolCircuitBuilder (n * n) × (Nat × Nat) :=
  let rI := emitMuxOr winW (fun s => indepW s v) b₁
  let rC := emitMuxOr winW (fun s => closedW s v) rI.1
  let rNotC := rC.1.emit (.not rC.2)
  let rNewI := rNotC.1.emit (.or (inMISW v) rI.2)
  let rNewA := rNewI.1.emit (.and (activeW v) rNotC.2)
  (rNewA.1, (rNewI.2, rNewA.2))

/-- Helper E: mux the winning seed's `I(s*)` and `closedNbhd(I(s*))` and update `(inMISW, activeW)`. -/
private def emitRoundUpdate (n : Nat)
    (inMISW activeW : Fin n → Nat)
    (winW : Fin (kw85Prime n * kw85Prime n) → Nat)
    (indepW closedW : Fin (kw85Prime n * kw85Prime n) → Fin n → Nat)
    (b : BoolCircuitBuilder (n * n)) :
    BoolCircuitBuilder (n * n) × (Fin n → Nat) × (Fin n → Nat) :=
  let rUpd := emitFinMap (emitRoundUpdateStep n inMISW activeW winW indepW closedW) b
  (rUpd.1, fun v => (rUpd.2 v).1, fun v => (rUpd.2 v).2)

private theorem emitRoundUpdate_spec (n : Nat)
    (inMISW activeW : Fin n → Nat)
    (winW : Fin (kw85Prime n * kw85Prime n) → Nat)
    (indepW closedW : Fin (kw85Prime n * kw85Prime n) → Fin n → Nat)
    (b : BoolCircuitBuilder (n * n)) {D : Nat}
    (Ifn Ufn : (Fin (n * n) → Bool) → Finset (Fin n))
    (hin : ∀ v, WirePred b D (inMISW v) (fun x => decide (v ∈ Ifn x)))
    (hact : ∀ v, WirePred b D (activeW v) (fun x => decide (v ∈ Ufn x)))
    (hwin : ∀ s, WirePred b D (winW s)
      (fun x => decide (s = kw85FindGoodSeed (graphOfAdjBits n x) (Ufn x))))
    (hind : ∀ s v, WirePred b D (indepW s v)
      (fun x => decide (v ∈ kw85IndepSet (graphOfAdjBits n x) (Ufn x) (kw85Prime n) s)))
    (hclosed : ∀ s v, WirePred b D (closedW s v)
      (fun x => decide (v ∈ closedNbhdOn (graphOfAdjBits n x) (Ufn x)
        (kw85IndepSet (graphOfAdjBits n x) (Ufn x) (kw85Prime n) s)))) :
    let q := kw85Prime n
    let r := emitRoundUpdate n inMISW activeW winW indepW closedW b
    IsPrefix b r.1 ∧ r.1.size ≤ b.size + n * (4 * (q * q) + 5) ∧
      (∀ v, WireBounded r.1 (D + 1 + Nat.log2 (q * q) + 3) (r.2.1 v)) ∧
      (∀ v, WireBounded r.1 (D + 1 + Nat.log2 (q * q) + 3) (r.2.2 v)) ∧
      (∀ x v, r.1.evalWire x (r.2.1 v) =
        decide (v ∈ (kw85StepState (graphOfAdjBits n x) (Ifn x, Ufn x)).1)) ∧
      (∀ x v, r.1.evalWire x (r.2.2 v) =
        decide (v ∈ (kw85StepState (graphOfAdjBits n x) (Ifn x, Ufn x)).2)) := by
  dsimp only [emitRoundUpdate]
  have sUpd := emitFinMap_spec (f := emitRoundUpdateStep n inMISW activeW winW indepW closedW)
    (P := fun b' v (pair : Nat × Nat) =>
      WirePred b' (D + 1 + Nat.log2 (kw85Prime n * kw85Prime n) + 3) pair.1
        (fun x => decide (v ∈ (kw85StepState (graphOfAdjBits n x) (Ifn x, Ufn x)).1)) ∧
      WirePred b' (D + 1 + Nat.log2 (kw85Prime n * kw85Prime n) + 3) pair.2
        (fun x => decide (v ∈ (kw85StepState (graphOfAdjBits n x) (Ifn x, Ufn x)).2)))
    (S := 4 * (kw85Prime n * kw85Prime n) + 5)
    (fun hp hpair => ⟨wirePred_mono hp hpair.1, wirePred_mono hp hpair.2⟩) b (fun b₁ v hp1 => by
      dsimp only [emitRoundUpdateStep]
      have sI := emitMuxOr_spec b b₁ hp1 winW (fun s => indepW s v)
        (fun x => kw85FindGoodSeed (graphOfAdjBits n x) (Ufn x))
        (fun x s => decide (v ∈ kw85IndepSet (graphOfAdjBits n x) (Ufn x) (kw85Prime n) s))
        hwin (fun s => hind s v)
      dsimp only at sI
      set rI := emitMuxOr winW (fun s => indepW s v) b₁
      have p0I := hp1.trans sI.1
      have sC := emitMuxOr_spec b rI.1 p0I winW (fun s => closedW s v)
        (fun x => kw85FindGoodSeed (graphOfAdjBits n x) (Ufn x))
        (fun x s => decide (v ∈ closedNbhdOn (graphOfAdjBits n x) (Ufn x)
          (kw85IndepSet (graphOfAdjBits n x) (Ufn x) (kw85Prime n) s)))
        hwin (fun s => hclosed s v)
      dsimp only at sC
      set rC := emitMuxOr winW (fun s => closedW s v) rI.1
      have sNotC := emit_not_spec rC.1 sC.2.2.1; dsimp only at sNotC
      set rNotC := rC.1.emit (.not rC.2)
      have p0NC := p0I.trans (sC.1.trans sNotC.1)
      have pINC := sC.1.trans sNotC.1
      have sNewI := emit_or_spec rNotC.1 ((hin v).1.mono p0NC (by omega)) (sI.2.2.1.mono pINC (le_refl _))
      dsimp only at sNewI
      set rNewI := rNotC.1.emit (.or (inMISW v) rI.2)
      have sNewA := emit_and_spec rNewI.1 ((hact v).1.mono (p0NC.trans sNewI.1) (by omega))
        (sNotC.2.2.1.mono sNewI.1 (le_refl _))
      dsimp only at sNewA
      refine ⟨sI.1.trans (sC.1.trans (sNotC.1.trans (sNewI.1.trans sNewA.1))),
        by have := sI.2.1; have := sC.2.1; have := sNotC.2.1; have := sNewI.2.1; have := sNewA.2.1; omega,
        ⟨sNewI.2.2.1.mono sNewA.1 (by omega), fun x => ?_⟩,
        ⟨sNewA.2.2.1.mono (IsPrefix.refl _) (by omega), fun x => ?_⟩⟩
      · rw [evalWire_of_isPrefix sNewA.1 x sNewI.2.2.1.lt_size, sNewI.2.2.2 x,
          evalWire_of_isPrefix p0NC x (hin v).1.lt_size, (hin v).2 x,
          evalWire_of_isPrefix pINC x sI.2.2.1.lt_size, sI.2.2.2 x]
        apply Bool.eq_iff_iff.mpr; simp [kw85StepState, kw85RoundIndepSet]
      · rw [sNewA.2.2.2 x, evalWire_of_isPrefix (p0NC.trans sNewI.1) x (hact v).1.lt_size,
          (hact v).2 x, evalWire_of_isPrefix sNewI.1 x sNotC.2.2.1.lt_size,
          sNotC.2.2.2 x, sC.2.2.2 x]
        apply Bool.eq_iff_iff.mpr; simp [kw85StepState, kw85RoundIndepSet, removeClosedNbhd])
  dsimp only at sUpd
  exact ⟨sUpd.1, sUpd.2.1, fun v => (sUpd.2.2 v).1.1, fun v => (sUpd.2.2 v).2.1,
    fun x v => (sUpd.2.2 v).1.2 x, fun x v => (sUpd.2.2 v).2.2 x⟩

/-- Complete single deterministic parallel round circuit `emitKW85Round`: transforms `(inMISW, activeW)`
into `(inMISW', activeW')` in `O(log n)` depth and `poly(n)` gates. -/
private def emitKW85Round (n : Nat) (adjW : Fin n → Fin n → Nat)
    (b : BoolCircuitBuilder (n * n)) (inMISW activeW : Fin n → Nat) :
    BoolCircuitBuilder (n * n) × (Fin n → Nat) × (Fin n → Nat) :=
  let rDeg := emitActiveDegrees n adjW b activeW
  let rPrio := emitPriorityMatrix n rDeg.1 rDeg.2
  let rSeeds := emitFinMap (fun b₁ s =>
    emitSeedEval n adjW rPrio.2 activeW rDeg.2 b₁ s) rPrio.1
  let rWin := emitWinFlags n (fun s => (rSeeds.2 s).2.2) rSeeds.1
  emitRoundUpdate n inMISW activeW rWin.2
    (fun s => (rSeeds.2 s).1) (fun s => (rSeeds.2 s).2.1) rWin.1

/-- Per-round depth bound of `emitKW85Round`. -/
private def kw85RoundDepthDelta (n : Nat) : Nat :=
  let q := kw85Prime n
  let w := kw85BitWidth n
  1 + 12 * (Nat.log2 n + 1) + 6 * w + (5 * w + 1) + seedEvalDepthDelta n +
    (5 * w + 1 + Nat.log2 (q * q) + 1) + (1 + Nat.log2 (q * q) + 3)

/-- Per-round size bound of `emitKW85Round`. -/
private def kw85RoundSizeBound (n : Nat) : Nat :=
  let q := kw85Prime n
  let w := kw85BitWidth n
  n * (n + (30 * w + 3) * (n + 1) + 15 * w + 1) +
    n * (n * (15 * w + 3)) +
    q * q * seedEvalSizeBound n +
    q * q * (q * q * (9 * w + 2) + q * q + 1) +
    n * (4 * (q * q) + 5)

private theorem emitKW85RoundSeeds_spec (n : Nat) (adjW : Fin n → Fin n → Nat)
    (b bDeg bPrio : BoolCircuitBuilder (n * n)) (activeW : Fin n → Nat)
    (degW : Fin n → Fin (kw85BitWidth n) → Nat) (prioW : Fin n → Fin n → Nat)
    {D D_B : Nat} (hD1 : 1 ≤ D)
    (hDB : D + 1 + 12 * (Nat.log2 n + 1) + 6 * kw85BitWidth n + 5 * kw85BitWidth n + 1 = D_B)
    (pDeg : IsPrefix b bDeg) (pPrio : IsPrefix bDeg bPrio)
    (Ufn : (Fin (n * n) → Bool) → Finset (Fin n))
    (hU : ∀ x, Ufn x = Finset.univ.filter (fun u => b.evalWire x (activeW u) = true))
    (hadj : AdjWires n b adjW) (hact : ∀ v, WireBounded b D (activeW v))
    (hdeg : ∀ v, BitVecBounded bDeg (D + 1 + 12 * (Nat.log2 n + 1) + 6 * kw85BitWidth n) (degW v) ∧
      ∀ x, evalBitVecWires bDeg x (degW v) = activeDeg (graphOfAdjBits n x) (Ufn x) v)
    (hprio : ∀ v u, WirePred bPrio
      (D + 1 + 12 * (Nat.log2 n + 1) + 6 * kw85BitWidth n + 5 * kw85BitWidth n + 1) (prioW v u)
      (fun x => decide (degPriorityLt (graphOfAdjBits n x) (Ufn x) v u))) :
    let r := emitFinMap (fun b₁ s => emitSeedEval n adjW prioW activeW degW b₁ s) bPrio
    IsPrefix bPrio r.1 ∧ r.1.size ≤ bPrio.size + kw85Prime n * kw85Prime n * seedEvalSizeBound n ∧
      ∀ s : Fin (kw85Prime n * kw85Prime n),
        (∀ v, WireBounded r.1 (D_B + seedEvalDepthDelta n) ((r.2 s).1 v)) ∧
        (∀ v, WireBounded r.1 (D_B + seedEvalDepthDelta n) ((r.2 s).2.1 v)) ∧
        BitVecBounded r.1 (D_B + seedEvalDepthDelta n) (r.2 s).2.2 ∧
        (∀ x v, r.1.evalWire x ((r.2 s).1 v) =
          decide (v ∈ kw85IndepSet (graphOfAdjBits n x) (Ufn x) (kw85Prime n) s)) ∧
        (∀ x v, r.1.evalWire x ((r.2 s).2.1 v) =
          decide (v ∈ closedNbhdOn (graphOfAdjBits n x) (Ufn x)
            (kw85IndepSet (graphOfAdjBits n x) (Ufn x) (kw85Prime n) s))) ∧
        (∀ x, evalBitVecWires r.1 x (r.2 s).2.2 =
          kw85SeedScore (graphOfAdjBits n x) (Ufn x) (kw85Prime n) s) := by
  refine emitFinMap_spec (f := fun b₁ s => emitSeedEval n adjW prioW activeW degW b₁ s)
    (P := fun b' s out =>
      (∀ v, WireBounded b' (D_B + seedEvalDepthDelta n) (out.1 v)) ∧
      (∀ v, WireBounded b' (D_B + seedEvalDepthDelta n) (out.2.1 v)) ∧
      BitVecBounded b' (D_B + seedEvalDepthDelta n) out.2.2 ∧
      (∀ x v, b'.evalWire x (out.1 v) =
        decide (v ∈ kw85IndepSet (graphOfAdjBits n x) (Ufn x) (kw85Prime n) s)) ∧
      (∀ x v, b'.evalWire x (out.2.1 v) =
        decide (v ∈ closedNbhdOn (graphOfAdjBits n x) (Ufn x)
          (kw85IndepSet (graphOfAdjBits n x) (Ufn x) (kw85Prime n) s))) ∧
      (∀ x, evalBitVecWires b' x out.2.2 =
        kw85SeedScore (graphOfAdjBits n x) (Ufn x) (kw85Prime n) s))
    (S := seedEvalSizeBound n)
    (fun {b₁ b₂ s out} hp ho =>
      ⟨fun v => (ho.1 v).mono hp (le_refl _), fun v => (ho.2.1 v).mono hp (le_refl _),
       ho.2.2.1.mono hp (le_refl _),
       fun x v => by rw [evalWire_of_isPrefix hp x (ho.1 v).lt_size, ho.2.2.2.1 x v],
       fun x v => by rw [evalWire_of_isPrefix hp x (ho.2.1 v).lt_size, ho.2.2.2.2.1 x v],
       fun x => by rw [evalBitVecWires_of_isPrefix hp x ho.2.2.1, ho.2.2.2.2.2 x]⟩)
    bPrio ?_
  intro b₁ s hp1
  have p01 := (pDeg.trans pPrio).trans hp1
  have pDeg1 := pPrio.trans hp1
  have hUeq : ∀ x, Finset.univ.filter (fun u => b₁.evalWire x (activeW u) = true) = Ufn x := by
    intro x; rw [hU x]; ext u; simp [evalWire_of_isPrefix p01 x (hact u).lt_size]
  have se := emitSeedEval_spec n adjW prioW activeW degW b₁ s (D := D_B) (by omega)
    (fun u v => wirePred_mono p01 (hadj u v))
    (fun v => (hact v).mono p01 (by omega))
    (fun v => (hdeg v).1.mono pDeg1 (by omega))
    (fun x v => by rw [evalBitVecWires_of_isPrefix pDeg1 x (hdeg v).1, (hdeg v).2 x, hUeq x])
    (fun v u => ⟨(hprio v u).1.mono hp1 (by omega), fun x => by
      rw [evalWire_of_isPrefix hp1 x (hprio v u).1.lt_size, (hprio v u).2 x]; dsimp only; rw [hUeq x]⟩)
  dsimp only at se
  exact ⟨se.1, se.2.1, se.2.2.1, se.2.2.2.1, se.2.2.2.2.1,
    fun x v => by rw [se.2.2.2.2.2.1 x v, hUeq x],
    fun x v => by rw [se.2.2.2.2.2.2.1 x v, hUeq x],
    fun x => by rw [se.2.2.2.2.2.2.2 x, hUeq x]⟩

private theorem emitKW85Round_spec (n : Nat) (adjW : Fin n → Fin n → Nat)
    (b : BoolCircuitBuilder (n * n)) (inMISW activeW : Fin n → Nat)
    {D : Nat} (hD1 : 1 ≤ D) (hadj : AdjWires n b adjW)
    (hin : ∀ v, WireBounded b D (inMISW v)) (hact : ∀ v, WireBounded b D (activeW v)) :
    let r := emitKW85Round n adjW b inMISW activeW
    IsPrefix b r.1 ∧ r.1.size ≤ b.size + kw85RoundSizeBound n ∧
      (∀ v, WireBounded r.1 (D + kw85RoundDepthDelta n) (r.2.1 v)) ∧
      (∀ v, WireBounded r.1 (D + kw85RoundDepthDelta n) (r.2.2 v)) ∧
      (∀ x v, r.1.evalWire x (r.2.1 v) =
        decide (v ∈ (kw85StepState (graphOfAdjBits n x)
          (Finset.univ.filter (fun u => b.evalWire x (inMISW u) = true),
           Finset.univ.filter (fun u => b.evalWire x (activeW u) = true))).1)) ∧
      (∀ x v, r.1.evalWire x (r.2.2 v) =
        decide (v ∈ (kw85StepState (graphOfAdjBits n x)
          (Finset.univ.filter (fun u => b.evalWire x (inMISW u) = true),
           Finset.univ.filter (fun u => b.evalWire x (activeW u) = true))).2)) := by
  dsimp only [emitKW85Round]
  let Ifn : (Fin (n * n) → Bool) → Finset (Fin n) :=
    fun x => Finset.univ.filter (fun u => b.evalWire x (inMISW u) = true)
  let Ufn : (Fin (n * n) → Bool) → Finset (Fin n) :=
    fun x => Finset.univ.filter (fun u => b.evalWire x (activeW u) = true)
  have sDeg := emitActiveDegrees_spec n adjW b activeW hD1 hadj hact; dsimp only at sDeg
  set rDeg := emitActiveDegrees n adjW b activeW
  have sPrio := emitPriorityMatrix_spec n rDeg.1 rDeg.2 (fun v => (sDeg.2.2 v).1) Ufn
    (fun x v => (sDeg.2.2 v).2 x)
  dsimp only at sPrio
  set rPrio := emitPriorityMatrix n rDeg.1 rDeg.2
  have sSeeds := emitKW85RoundSeeds_spec n adjW b rDeg.1 rPrio.1 activeW rDeg.2 rPrio.2 hD1 rfl
    sDeg.1 sPrio.1 Ufn (fun _ => rfl) hadj hact sDeg.2.2 sPrio.2.2
  dsimp only at sSeeds
  set rSeeds := emitFinMap (fun b₁ s => emitSeedEval n adjW rPrio.2 activeW rDeg.2 b₁ s) rPrio.1
  have sWin := emitWinFlags_spec n (fun s => (rSeeds.2 s).2.2) rSeeds.1
    (D := D + 1 + 12 * (Nat.log2 n + 1) + 6 * kw85BitWidth n + 5 * kw85BitWidth n + 1 +
      seedEvalDepthDelta n) Ufn
    (fun s => ⟨(sSeeds.2.2 s).2.2.1, (sSeeds.2.2 s).2.2.2.2.2⟩)
  dsimp only at sWin
  set rWin := emitWinFlags n (fun s => (rSeeds.2 s).2.2) rSeeds.1
  have p0W := sDeg.1.trans (sPrio.1.trans (sSeeds.1.trans sWin.1))
  have sUpd := emitRoundUpdate_spec n inMISW activeW
    rWin.2 (fun s => (rSeeds.2 s).1) (fun s => (rSeeds.2 s).2.1) rWin.1
    (D := D + 1 + 12 * (Nat.log2 n + 1) + 6 * kw85BitWidth n + 5 * kw85BitWidth n + 1 +
      seedEvalDepthDelta n + 5 * kw85BitWidth n + 1 + Nat.log2 (kw85Prime n * kw85Prime n) + 1)
    Ifn Ufn
    (fun v => ⟨(hin v).mono p0W (by omega), fun x => by
      rw [evalWire_of_isPrefix p0W x (hin v).lt_size]; simp [Ifn]⟩)
    (fun v => ⟨(hact v).mono p0W (by omega), fun x => by
      rw [evalWire_of_isPrefix p0W x (hact v).lt_size]; simp [Ufn]⟩)
    sWin.2.2
    (fun s v => ⟨((sSeeds.2.2 s).1 v).mono sWin.1 (by omega), fun x => by
      rw [evalWire_of_isPrefix sWin.1 x ((sSeeds.2.2 s).1 v).lt_size, (sSeeds.2.2 s).2.2.2.1 x v]⟩)
    (fun s v => ⟨((sSeeds.2.2 s).2.1 v).mono sWin.1 (by omega), fun x => by
      rw [evalWire_of_isPrefix sWin.1 x ((sSeeds.2.2 s).2.1 v).lt_size,
        (sSeeds.2.2 s).2.2.2.2.1 x v]⟩)
  dsimp only at sUpd
  refine ⟨p0W.trans sUpd.1, ?_, fun v => ?_, fun v => ?_, sUpd.2.2.2.2.1, sUpd.2.2.2.2.2⟩
  · dsimp only [kw85RoundSizeBound]
    have := sDeg.2.1; have := sPrio.2.1; have := sSeeds.2.1; have := sWin.2.1; have := sUpd.2.1
    omega
  · exact (sUpd.2.2.1 v).mono (IsPrefix.refl _) (by dsimp only [kw85RoundDepthDelta]; omega)
  · exact (sUpd.2.2.2.1 v).mono (IsPrefix.refl _) (by dsimp only [kw85RoundDepthDelta]; omega)

/-- Iterate `emitKW85Round` for `R` rounds starting from `(inMISW, activeW)`. -/
private def emitKW85Rounds (n : Nat) (adjW : Fin n → Fin n → Nat) :
    Nat → BoolCircuitBuilder (n * n) → (Fin n → Nat) → (Fin n → Nat) →
      BoolCircuitBuilder (n * n) × (Fin n → Nat) × (Fin n → Nat)
  | 0, b, inMISW, activeW => (b, inMISW, activeW)
  | r + 1, b, inMISW, activeW =>
    let r₁ := emitKW85Rounds n adjW r b inMISW activeW
    emitKW85Round n adjW r₁.1 r₁.2.1 r₁.2.2

private theorem emitKW85Rounds_spec (n : Nat) (adjW : Fin n → Fin n → Nat)
    (b₀ : BoolCircuitBuilder (n * n)) (inMISW₀ activeW₀ : Fin n → Nat)
    {D₀ : Nat} (hD₀ : 1 ≤ D₀) (hadj : AdjWires n b₀ adjW)
    (hin₀ : ∀ v, WireBounded b₀ D₀ (inMISW₀ v)) (hact₀ : ∀ v, WireBounded b₀ D₀ (activeW₀ v)) :
    ∀ r : Nat,
      let res := emitKW85Rounds n adjW r b₀ inMISW₀ activeW₀
      IsPrefix b₀ res.1 ∧ res.1.size ≤ b₀.size + r * kw85RoundSizeBound n ∧
        (∀ v, WireBounded res.1 (D₀ + r * kw85RoundDepthDelta n) (res.2.1 v)) ∧
        (∀ v, WireBounded res.1 (D₀ + r * kw85RoundDepthDelta n) (res.2.2 v)) ∧
        (∀ x v, res.1.evalWire x (res.2.1 v) =
          decide (v ∈ (kw85IterState (graphOfAdjBits n x) r
            (Finset.univ.filter (fun u => b₀.evalWire x (inMISW₀ u) = true),
             Finset.univ.filter (fun u => b₀.evalWire x (activeW₀ u) = true))).1)) ∧
        (∀ x v, res.1.evalWire x (res.2.2 v) =
          decide (v ∈ (kw85IterState (graphOfAdjBits n x) r
            (Finset.univ.filter (fun u => b₀.evalWire x (inMISW₀ u) = true),
             Finset.univ.filter (fun u => b₀.evalWire x (activeW₀ u) = true))).2)) := by
  intro r
  induction r with
  | zero =>
    refine ⟨IsPrefix.refl b₀, by simp [emitKW85Rounds], by simpa [emitKW85Rounds] using hin₀,
      by simpa [emitKW85Rounds] using hact₀, fun x v => ?_, fun x v => ?_⟩ <;>
    simp [emitKW85Rounds, kw85IterState]
  | succ r ih =>
    dsimp only at ih
    dsimp only [emitKW85Rounds]
    set r₁ := emitKW85Rounds n adjW r b₀ inMISW₀ activeW₀
    have hstep := emitKW85Round_spec n adjW r₁.1 r₁.2.1 r₁.2.2
      (D := D₀ + r * kw85RoundDepthDelta n) (by omega)
      (fun u v => wirePred_mono ih.1 (hadj u v)) ih.2.2.1 ih.2.2.2.1
    dsimp only at hstep
    have hStEq : ∀ x,
        (Finset.univ.filter (fun u => r₁.1.evalWire x (r₁.2.1 u) = true),
         Finset.univ.filter (fun u => r₁.1.evalWire x (r₁.2.2 u) = true)) =
        kw85IterState (graphOfAdjBits n x) r
          (Finset.univ.filter (fun u => b₀.evalWire x (inMISW₀ u) = true),
           Finset.univ.filter (fun u => b₀.evalWire x (activeW₀ u) = true)) := by
      intro x; apply Prod.ext
      · ext u; simp [ih.2.2.2.2.1 x u]
      · ext u; simp [ih.2.2.2.2.2 x u]
    refine ⟨ih.1.trans hstep.1, ?_, fun v => ?_, fun v => ?_, fun x v => ?_, fun x v => ?_⟩
    · have := ih.2.1; have := hstep.2.1; rw [Nat.succ_mul]; omega
    · exact (hstep.2.2.1 v).mono (IsPrefix.refl _) (by rw [Nat.succ_mul]; omega)
    · exact (hstep.2.2.2.1 v).mono (IsPrefix.refl _) (by rw [Nat.succ_mul]; omega)
    · rw [hstep.2.2.2.2.1 x v, hStEq x]; rfl
    · rw [hstep.2.2.2.2.2 x v, hStEq x]; rfl

/-- Explicit multi-output fan-in-2 De Morgan Boolean circuit family `kw85MISCircuit n` computing
`kw85DetMIS` on every `n`-vertex graph encoded as an `n × n` adjacency bit-matrix. -/
def kw85MISCircuit (n : Nat) : MultiOutBoolCircuit (n * n) n :=
  let b₀ := BoolCircuitBuilder.empty (n * n)
  let rAdj := emitAdjMatrix n b₀
  let rF := rAdj.1.emit (.const false)
  let rT := rF.1.emit (.const true)
  let rLoop := emitKW85Rounds n rAdj.2 (kw85RoundBudget n) rT.1 (fun _ => rF.2) (fun _ => rT.2)
  let rOut := emitFinMap (fun b₁ v => b₁.emit (.or (rLoop.2.1 v) (rLoop.2.2 v))) rLoop.1
  rOut.1.toMultiOut rOut.2

/-- Exact logarithmic bound on per-round depth: `kw85RoundDepthDelta n ≤ 220 * (Nat.log2 n + 1)`. -/
private theorem kw85RoundDepthDelta_le (n : Nat) :
    kw85RoundDepthDelta n ≤ 220 * (Nat.log2 n + 1) := by
  unfold kw85RoundDepthDelta seedEvalDepthDelta
  have hw := kw85BitWidth_le n
  have hlog_succ : Nat.log2 (n + 1) ≤ Nat.log2 n + 1 := by
    have hlt := lt_two_pow_log2_succ n
    have hm := nat_log2_mono (by omega : n + 1 ≤ 2 ^ (Nat.log2 n + 1))
    rwa [log2_two_pow] at hm
  have hlog_sq : Nat.log2 (n * n) ≤ 2 * Nat.log2 n + 2 := by
    have h1 := nat_log2_mono (by omega : n * n ≤ n * n + 1)
    have h2 : Nat.log2 (n * n + 1) ≤ 2 * Nat.log2 n + 2 := by unfold kw85BitWidth at hw; omega
    omega
  have hlog_q2 : Nat.log2 (kw85Prime n * kw85Prime n) ≤ 2 * Nat.log2 n + 8 := by
    have hqLe := kw85Prime_le n
    have hlt := lt_two_pow_log2_succ n
    have hqBound : kw85Prime n ≤ 8 * 2 ^ (Nat.log2 n + 1) := by
      have hp : 1 ≤ 2 ^ (Nat.log2 n + 1) := Nat.one_le_two_pow; omega
    have hpow : 8 * 2 ^ (Nat.log2 n + 1) * (8 * 2 ^ (Nat.log2 n + 1)) =
        2 ^ (2 * Nat.log2 n + 8) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm (2 ^ (Nat.log2 n + 1)) 8, ← Nat.mul_assoc,
        show (8 : Nat) * 8 = 2 ^ 6 from rfl, ← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    have hm := nat_log2_mono ((Nat.mul_le_mul hqBound hqBound).trans (le_of_eq hpow))
    rwa [log2_two_pow] at hm
  dsimp only; omega

/-- Elementary polynomial bound `Nat.log2 n ≤ n` for all `n : Nat`. -/
private theorem nat_log2_le_self (n : Nat) : Nat.log2 n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h2 : n < 2
    · rw [Nat.log2_def]; simp [Nat.not_le.mpr h2]
    · have hge : 2 ≤ n := by omega
      rw [Nat.log2_def]; simp only [hge, ↓reduceIte]
      have hrec := ih (n / 2) (by omega)
      omega

private theorem nat_mul_coeff_pow_le {a b c1 c2 d k l : Nat}
    (ha : a ≤ c1 * b ^ k) (hd : d ≤ c2 * b ^ l) :
    a * d ≤ (c1 * c2) * b ^ (k + l) := by
  have h1 : a * d ≤ (c1 * b ^ k) * (c2 * b ^ l) := Nat.mul_le_mul ha hd
  have h2 : (c1 * b ^ k) * (c2 * b ^ l) = (c1 * c2) * b ^ (k + l) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm (b ^ k) c2, ← Nat.mul_assoc, ← Nat.pow_add]
  exact h1.trans (le_of_eq h2)

/-- Explicit polynomial bound on per-round gate count: `kw85RoundSizeBound n ≤ 500000 * (n + 1) ^ 5`. -/
private theorem kw85RoundSizeBound_le (n : Nat) :
    kw85RoundSizeBound n ≤ 500000 * (n + 1) ^ 5 := by
  unfold kw85RoundSizeBound seedEvalSizeBound
  set m := n + 1
  set q := kw85Prime n
  set w := kw85BitWidth n
  have hm1 : 1 ≤ m := by omega
  have hm_pow1 : m ^ 1 = m := Nat.pow_one m
  have hn1 : n ≤ 1 * m ^ 1 := by rw [Nat.one_mul, hm_pow1]; exact Nat.le_succ n
  have hmPow1 : m ≤ 1 * m ^ 1 := by rw [Nat.one_mul, hm_pow1]
  have h1m : 1 ≤ m ^ 1 := hm_pow1.symm ▸ hm1
  have hm2 : m ^ 1 ≤ m ^ 2 := Nat.pow_le_pow_right hm1 (by omega)
  have hm3 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hm1 (by omega)
  have hm4 : m ^ 3 ≤ m ^ 4 := Nat.pow_le_pow_right hm1 (by omega)
  have hm5 : m ^ 4 ≤ m ^ 5 := Nat.pow_le_pow_right hm1 (by omega)
  have hm1_5 : 1 ≤ m ^ 5 := Nat.one_le_pow 5 m hm1
  have hqLe : q ≤ 4 * m := by have := kw85Prime_le n; omega
  have hwLe : w ≤ 4 * m := by have := kw85BitWidth_le n; have := nat_log2_le_self n; omega
  have hq1 : q ≤ 4 * m ^ 1 := hm_pow1.symm ▸ hqLe
  have hnn : n * n ≤ 1 * m ^ 2 := nat_mul_coeff_pow_le hn1 hn1
  have hq2 : q * q ≤ 16 * m ^ 2 := nat_mul_coeff_pow_le hq1 hq1
  have ha : n * (18 * w + 8) ≤ 80 * m ^ 2 :=
    nat_mul_coeff_pow_le hn1 (hm_pow1.symm ▸ (by omega : 18 * w + 8 ≤ 80 * m))
  have hb : n * (n * 3 + n + 2) ≤ 6 * m ^ 2 :=
    nat_mul_coeff_pow_le hn1 (hm_pow1.symm ▸ (by omega : n * 3 + n + 2 ≤ 6 * m))
  have hc : n * (n + n + 3) ≤ 5 * m ^ 2 :=
    nat_mul_coeff_pow_le hn1 (hm_pow1.symm ▸ (by omega : n + n + 3 ≤ 5 * m))
  have hd : n * n * 4 ≤ 4 * m ^ 2 := by
    have h4 := Nat.mul_le_mul_right 4 hnn
    rw [Nat.one_mul, Nat.mul_comm (m ^ 2) 4] at h4; exact h4
  have he : (30 * w + 3) * (n * n + 1) ≤ 246 * m ^ 3 := by
    have h12 : 1 ≤ m ^ 2 := le_trans h1m hm2
    have hnn' : n * n ≤ m ^ 2 := by rw [Nat.one_mul] at hnn; exact hnn
    exact nat_mul_coeff_pow_le (hm_pow1.symm ▸ (by omega : 30 * w + 3 ≤ 123 * m))
      (by omega : n * n + 1 ≤ 2 * m ^ 2)
  have hf : 15 * w + 1 ≤ 61 * m := by omega
  set seed := n * (18 * w + 8) + n * (n * 3 + n + 2) + n * (n + n + 3) +
    n * n * 4 + (30 * w + 3) * (n * n + 1) + 15 * w + 1
  have hSeed : seed ≤ 410 * m ^ 3 := by
    have h61 : 61 * m ≤ 61 * m ^ 3 :=
      Nat.mul_le_mul_left 61 (le_trans hmPow1 (by rw [Nat.one_mul]; exact le_trans hm2 hm3))
    have h80 := Nat.mul_le_mul_left 80 hm3
    have h6 := Nat.mul_le_mul_left 6 hm3
    have h5 := Nat.mul_le_mul_left 5 hm3
    have h4 := Nat.mul_le_mul_left 4 hm3
    omega
  have hC : q * q * seed ≤ 6560 * m ^ 5 := nat_mul_coeff_pow_le hq2 hSeed
  have hinner1 : q * q * (9 * w + 2) ≤ 608 * m ^ 3 :=
    nat_mul_coeff_pow_le hq2 (hm_pow1.symm ▸ (by omega : 9 * w + 2 ≤ 38 * m))
  have hD : q * q * (q * q * (9 * w + 2) + q * q + 1) ≤ 15000 * m ^ 5 := by
    have hinner : q * q * (9 * w + 2) + q * q + 1 ≤ 625 * m ^ 3 := by
      have h16 := Nat.mul_le_mul_left 16 hm3
      have h13 : 1 ≤ m ^ 3 := le_trans h1m (le_trans hm2 hm3)
      omega
    have h10k := nat_mul_coeff_pow_le hq2 hinner
    rw [show m ^ (2 + 3) = m ^ 5 from rfl] at h10k
    omega
  have hA : n * (n + (30 * w + 3) * m + 15 * w + 1) ≤ 200 * m ^ 3 := by
    have h30m : (30 * w + 3) * m ≤ 123 * m ^ 2 :=
      nat_mul_coeff_pow_le (hm_pow1.symm ▸ (by omega : 30 * w + 3 ≤ 123 * m)) hmPow1
    have hm12 : m ≤ m ^ 2 := Nat.le_self_pow (by decide) m
    exact nat_mul_coeff_pow_le hn1 (by omega : n + (30 * w + 3) * m + 15 * w + 1 ≤ 200 * m ^ 2)
  have hB : n * (n * (15 * w + 3)) ≤ 63 * m ^ 3 :=
    nat_mul_coeff_pow_le hn1
      (nat_mul_coeff_pow_le hn1 (hm_pow1.symm ▸ (by omega : 15 * w + 3 ≤ 63 * m)))
  have hE : n * (4 * (q * q) + 5) ≤ 69 * m ^ 3 := by
    have h12 : 1 ≤ m ^ 2 := le_trans h1m hm2
    exact nat_mul_coeff_pow_le hn1 (by omega : 4 * (q * q) + 5 ≤ 69 * m ^ 2)
  have h35 : m ^ 3 ≤ m ^ 5 := le_trans hm4 hm5
  have hA5 := Nat.mul_le_mul_left 200 h35
  have hB5 := Nat.mul_le_mul_left 63 h35
  have hE5 := Nat.mul_le_mul_left 69 h35
  dsimp only
  change _ ≤ 500000 * m ^ 5
  omega

private theorem kw85_depth_arith (n : Nat) :
    1 + kw85RoundBudget n * kw85RoundDepthDelta n + 1 ≤ 70000 * (Nat.log2 n + 1) ^ 2 := by
  have hR : kw85RoundBudget n ≤ 286 * (Nat.log2 n + 1) := by unfold kw85RoundBudget; omega
  have hD := kw85RoundDepthDelta_le n
  have hpow1 : Nat.log2 n + 1 = (Nat.log2 n + 1) ^ 1 := (Nat.pow_one _).symm
  have hmul : kw85RoundBudget n * kw85RoundDepthDelta n ≤ 62920 * (Nat.log2 n + 1) ^ 2 :=
    nat_mul_coeff_pow_le (k := 1) (l := 1) (hpow1 ▸ hR) (hpow1 ▸ hD)
  have hsq : 1 ≤ (Nat.log2 n + 1) ^ 2 := Nat.one_le_pow 2 (Nat.log2 n + 1) (by omega)
  omega

private theorem kw85_size_arith (n : Nat) :
    n * (n * 3) + 1 + 1 + kw85RoundBudget n * kw85RoundSizeBound n + n + 1 ≤
      200000000 * (n + 1) ^ 6 := by
  have hR : kw85RoundBudget n ≤ 286 * (n + 1) := by
    unfold kw85RoundBudget; have := nat_log2_le_self n; omega
  have hS := kw85RoundSizeBound_le n
  have hp1 : n + 1 = (n + 1) ^ 1 := (Nat.pow_one (n + 1)).symm
  have hRS : kw85RoundBudget n * kw85RoundSizeBound n ≤ 143000000 * (n + 1) ^ 6 :=
    nat_mul_coeff_pow_le (k := 1) (l := 5) (hp1 ▸ hR) hS
  have hm1 : 1 ≤ (n + 1) ^ 6 := Nat.one_le_pow 6 (n + 1) (by omega)
  have h2 : (n + 1) ^ 2 ≤ (n + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have h1 : n + 1 ≤ (n + 1) ^ 6 := Nat.le_self_pow (by decide) (n + 1)
  have hnn : n * (n * 3) ≤ 3 * (n + 1) ^ 6 := by
    have hn1 : n ≤ 1 * (n + 1) ^ 1 := by rw [Nat.one_mul, Nat.pow_one]; exact Nat.le_succ n
    exact (nat_mul_coeff_pow_le (k := 1) (l := 1) hn1
      (hp1 ▸ (by omega : n * 3 ≤ 3 * (n + 1)))).trans (Nat.mul_le_mul_left 3 h2)
  omega

private theorem kw85CircuitOut_spec (n : Nat) (bL : BoolCircuitBuilder (n * n))
    (inL actL : Fin n → Nat) {D_loop : Nat}
    (hL : ∀ v, WireBounded bL D_loop (inL v))
    (hA : ∀ v, WireBounded bL D_loop (actL v))
    (hevalI : ∀ x v, bL.evalWire x (inL v) =
      decide (v ∈ (kw85IterState (graphOfAdjBits n x) (kw85RoundBudget n) (∅, Finset.univ)).1))
    (hevalA : ∀ x v, bL.evalWire x (actL v) =
      decide (v ∈ (kw85IterState (graphOfAdjBits n x) (kw85RoundBudget n) (∅, Finset.univ)).2)) :
    let fOut : BoolCircuitBuilder (n * n) → Fin n → BoolCircuitBuilder (n * n) × Nat :=
      fun b₁ v => b₁.emit (.or (inL v) (actL v))
    let r := emitFinMap fOut bL
    IsPrefix bL r.1 ∧ r.1.size ≤ bL.size + n * 1 ∧
      ∀ v : Fin n, WirePred r.1 (D_loop + 1) (r.2 v) (fun x => kw85MISFunc n x v) := by
  refine emitFinMap_spec
    (P := fun b' v wire => WirePred b' (D_loop + 1) wire (fun x => kw85MISFunc n x v))
    (S := 1) (fun hp hw => wirePred_mono hp hw) bL ?_
  intro b₁ v hp1
  have so := emit_or_spec b₁ ((hL v).mono hp1 (le_refl _)) ((hA v).mono hp1 (le_refl _))
  dsimp only at so
  refine ⟨so.1, by have := so.2.1; omega, so.2.2.1, fun x => ?_⟩
  rw [so.2.2.2 x, evalWire_of_isPrefix hp1 x (hL v).lt_size,
    evalWire_of_isPrefix hp1 x (hA v).lt_size, hevalI x v, hevalA x v]
  dsimp only; unfold kw85MISFunc; rw [kw85DetMIS_eq_iterState]
  exact Bool.eq_iff_iff.mpr (by simp)

/-- Exact specification of `kw85MISCircuit n`: `O(log² n)` depth, `O((n + 1) ^ 6)` gates, and
exact functional equivalence with `kw85MISFunc n` on every `n × n` adjacency bit-matrix. -/
theorem kw85MISCircuit_spec (n : Nat) :
    (kw85MISCircuit n).depth ≤ 70000 * (Nat.log2 n + 1) ^ 2 ∧
      (kw85MISCircuit n).size ≤ 200000000 * (n + 1) ^ 6 ∧
      ∀ (x : Fin (n * n) → Bool) (v : Fin n),
        (kw85MISCircuit n).eval x v = kw85MISFunc n x v := by
  dsimp only [kw85MISCircuit]
  set b₀ := BoolCircuitBuilder.empty (n * n)
  have sAdj := emitAdjMatrix_spec n b₀; dsimp only at sAdj
  set rAdj := emitAdjMatrix n b₀
  have sF := emit_const_spec rAdj.1 false 1; dsimp only at sF
  set rF := rAdj.1.emit (.const false)
  have sT := emit_const_spec rF.1 true 1; dsimp only at sT
  set rT := rF.1.emit (.const true)
  have pAdjT := sF.1.trans sT.1
  have sLoop := emitKW85Rounds_spec n rAdj.2 rT.1 (fun _ => rF.2) (fun _ => rT.2)
    (D₀ := 1) (le_refl 1)
    (fun u v => wirePred_mono pAdjT (sAdj.2.2 u v))
    (fun _ => sF.2.2.1.mono sT.1 (le_refl 1))
    (fun _ => sT.2.2.1)
    (kw85RoundBudget n)
  dsimp only at sLoop
  set rLoop := emitKW85Rounds n rAdj.2 (kw85RoundBudget n) rT.1 (fun _ => rF.2) (fun _ => rT.2)
  have hInitSets : ∀ x,
      (Finset.univ.filter (fun _ : Fin n => rT.1.evalWire x rF.2 = true),
       Finset.univ.filter (fun _ : Fin n => rT.1.evalWire x rT.2 = true)) = (∅, Finset.univ) := by
    intro x
    have hf : rT.1.evalWire x rF.2 = false := by
      rw [evalWire_of_isPrefix sT.1 x sF.2.2.1.lt_size, sF.2.2.2 x]
    have ht : rT.1.evalWire x rT.2 = true := sT.2.2.2 x
    simp [hf, ht]
  have hevalI : ∀ x v, rLoop.1.evalWire x (rLoop.2.1 v) =
      decide (v ∈ (kw85IterState (graphOfAdjBits n x) (kw85RoundBudget n) (∅, Finset.univ)).1) := by
    intro x v; rw [sLoop.2.2.2.2.1 x v, hInitSets x]
  have hevalA : ∀ x v, rLoop.1.evalWire x (rLoop.2.2 v) =
      decide (v ∈ (kw85IterState (graphOfAdjBits n x) (kw85RoundBudget n) (∅, Finset.univ)).2) := by
    intro x v; rw [sLoop.2.2.2.2.2 x v, hInitSets x]
  have sOut := kw85CircuitOut_spec n rLoop.1 rLoop.2.1 rLoop.2.2 sLoop.2.2.1 sLoop.2.2.2.1 hevalI hevalA
  dsimp only at sOut
  set rOut := emitFinMap (fun b₁ v => b₁.emit (.or (rLoop.2.1 v) (rLoop.2.2 v))) rLoop.1
  refine ⟨?_, ?_, fun x v => (sOut.2.2 v).2 x⟩
  · have hd := toMultiOut_depth_le rOut.1 rOut.2 (fun v => (sOut.2.2 v).1)
    exact hd.trans (kw85_depth_arith n)
  · unfold MultiOutBoolCircuit.size BoolCircuitBuilder.toMultiOut
    have hsz0 : b₀.size = 0 := rfl
    have := sAdj.2.1; have := sF.2.1; have := sT.2.1; have := sLoop.2.1; have := sOut.2.1
    have hbound := kw85_size_arith n
    change rOut.1.size + 1 ≤ 200000000 * (n + 1) ^ 6
    omega

/-- **Karp–Wigderson (1985) Flagship Theorem (`MIS ∈ Deterministic NC²`):**
The deterministic Maximal Independent Set search problem belongs to `InNC2`: there exists an
explicit family of fan-in-2 De Morgan Boolean circuits of depth `O(log² n)` and polynomial size
computing a verified `MIS` for every `n`-vertex undirected graph. -/
theorem kw85_det_mis_in_NC2 :
    InNC2 (fun n => n * n) (fun n => n) kw85MISFunc := by
  refine ⟨70000, 200000000, 6, kw85MISCircuit, kw85MISCircuit_spec⟩

/-- `kw85DetMIS` is independent of the `DecidableRel` instance on equal graphs. -/
private theorem kw85DetMIS_congr {n : Nat} {G₁ G₂ : SimpleGraph (Fin n)}
    (d₁ : DecidableRel G₁.Adj) (d₂ : DecidableRel G₂.Adj) (hG : G₁ = G₂) :
    @kw85DetMIS n G₁ d₁ = @kw85DetMIS n G₂ d₂ := by
  subst hG
  rw [Subsingleton.elim d₁ d₂]

/-- End-to-end graph corollary: evaluating `kw85MISCircuit n` on the adjacency bits of ANY
`G : SimpleGraph (Fin n)` produces the indicator vector of a kernel-verified `IsMIS G`. -/
theorem kw85MISCircuit_outputs_isMIS {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    IsMIS G (Finset.univ.filter (fun v => (kw85MISCircuit n).eval (graphAdjBits G) v = true)) := by
  have hEq : Finset.univ.filter (fun v => (kw85MISCircuit n).eval (graphAdjBits G) v = true) =
      kw85DetMIS G := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [(kw85MISCircuit_spec n).2.2 (graphAdjBits G) v]
    unfold kw85MISFunc
    rw [kw85DetMIS_congr _ _ (graphOfAdjBits_graphAdjBits G), decide_eq_true_eq]
  rw [hEq]
  exact kw85_det_mis_correct G

/-! ## Section 3: Sequential Lexicographically-First `MIS` (`LFMIS`) vs. Parallel `MIS` Contrast -/

/-- Sequential greedy prefix construction for the Lexicographically-First MIS (`LFMIS`):
visits vertices `0, 1, ..., k - 1` in order, inserting `v` iff no earlier selected vertex is
adjacent to `v`. -/
def lfMISAux {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (k : Nat) → k ≤ n → Finset (Fin n)
  | 0, _ => ∅
  | k + 1, hk =>
    let prev := lfMISAux G k (by omega)
    let v : Fin n := ⟨k, hk⟩
    if ∀ u ∈ prev, ¬G.Adj u v then insert v prev else prev

/-- Sequential greedy Lexicographically-First Maximal Independent Set (`LFMIS`). -/
def lfMIS {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n) :=
  lfMISAux G n (le_refl n)

private theorem lfMISAux_spec {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ (k : Nat) (hk : k ≤ n),
      let I := lfMISAux G k hk
      IsIndep G I ∧
        (∀ u ∈ I, u.val < k) ∧
        (∀ v : Fin n, v.val < k → v ∈ I ∨ ∃ u ∈ I, G.Adj u v) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun _ hu => False.elim (Finset.notMem_empty _ hu),
      fun _ hu => False.elim (Finset.notMem_empty _ hu), fun _ hv => by omega⟩
  | succ k ih =>
    intro hk
    have hprev := ih (by omega); dsimp only at hprev
    dsimp only [lfMISAux]
    set prev := lfMISAux G k (by omega)
    let v : Fin n := ⟨k, hk⟩
    split_ifs with hfree
    · refine ⟨?_, ?_, ?_⟩
      · intro a ha b hb
        simp only [Finset.mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact G.loopless.irrefl _
        · exact fun hadj => hfree b hb (G.symm.symm _ _ hadj)
        · exact hfree a ha
        · exact hprev.1 a ha b hb
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact Nat.lt_succ_self k
        · exact Nat.lt_succ_of_lt (hprev.2.1 u hu)
      · intro w hw
        by_cases hwk : w.val < k
        · rcases hprev.2.2 w hwk with hwP | ⟨u, huP, hadj⟩
          · exact Or.inl (Finset.mem_insert_of_mem hwP)
          · exact Or.inr ⟨u, Finset.mem_insert_of_mem huP, hadj⟩
        · have hwEq : w = v := Fin.ext (by dsimp only [v]; omega)
          rw [hwEq]
          exact Or.inl (Finset.mem_insert_self v prev)
    · push Not at hfree
      rcases hfree with ⟨u₀, hu₀P, hadj₀⟩
      refine ⟨hprev.1, fun u hu => Nat.lt_succ_of_lt (hprev.2.1 u hu), fun w hw => ?_⟩
      by_cases hwk : w.val < k
      · exact hprev.2.2 w hwk
      · have hwEq : w = v := Fin.ext (by dsimp only [v]; omega)
        rw [hwEq]
        exact Or.inr ⟨u₀, hu₀P, hadj₀⟩

/-- `lfMIS G` is always a valid Maximal Independent Set of `G`. -/
theorem lfMIS_isMIS {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    IsMIS G (lfMIS G) := by
  have h := lfMISAux_spec G n (le_refl n)
  dsimp only at h
  exact ⟨h.1, fun v => h.2.2 v v.isLt⟩

/-- Monotonicity of `lfMISAux`: once a vertex is placed in `lfMISAux G k`, it remains in `lfMIS G`. -/
private theorem lfMISAux_subset_succ {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : Nat) (hk : k + 1 ≤ n) :
    lfMISAux G k (by omega) ⊆ lfMISAux G (k + 1) hk := by
  dsimp only [lfMISAux]
  split_ifs
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.rfl

private theorem lfMISAux_subset_of_le {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ {k₁ k₂ : Nat} (h₁ : k₁ ≤ n) (h₂ : k₂ ≤ n), k₁ ≤ k₂ →
      lfMISAux G k₁ h₁ ⊆ lfMISAux G k₂ h₂ := by
  intro k₁ k₂ h₁ h₂ hle
  induction k₂ with
  | zero =>
    have h0 : k₁ = 0 := by omega
    subst h0
    exact Finset.Subset.rfl
  | succ k ih =>
    by_cases hEq : k₁ = k + 1
    · subst hEq; exact Finset.Subset.rfl
    · exact (ih (by omega) (by omega)).trans (lfMISAux_subset_succ G k h₂)

/-- Vertex `0` is ALWAYS included in `lfMIS G` whenever `n ≥ 1`. -/
theorem lfMIS_zero_mem {n : Nat} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (⟨0, hn⟩ : Fin n) ∈ lfMIS G := by
  have h1 : (⟨0, hn⟩ : Fin n) ∈ lfMISAux G 1 hn := by
    simp [lfMISAux]
  exact lfMISAux_subset_of_le G hn (le_refl n) hn h1

/-- Helper: `kw85IterateRounds G r ∅ = (∅, ∅)` for any number of rounds `r`. -/
private theorem kw85IterateRounds_empty {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ r : Nat, kw85IterateRounds G r ∅ = (∅, ∅) := by
  intro r
  induction r with
  | zero => rfl
  | succ r ih =>
    dsimp only [kw85IterateRounds]
    have hI0 : kw85RoundIndepSet G ∅ = ∅ :=
      Finset.subset_empty.mp (kw85RoundIndepSet_isIndepOn G ∅).1
    have hRem : removeClosedNbhd G ∅ (kw85RoundIndepSet G ∅) = ∅ := by
      simp [removeClosedNbhd]
    rw [hRem, ih, hI0]
    simp

/-- Helper: if Round 1 selects `I₀` whose closed neighborhood covers all of `Finset.univ`, then
`kw85DetMIS G = I₀` (exact 1-round termination!). -/
private theorem kw85DetMIS_eq_of_one_round_cover {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (hcover : closedNbhdOn G Finset.univ (kw85RoundIndepSet G Finset.univ) = Finset.univ) :
    kw85DetMIS G = kw85RoundIndepSet G Finset.univ := by
  unfold kw85DetMIS
  have hRpos : 1 ≤ kw85RoundBudget n := by unfold kw85RoundBudget; omega
  obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : kw85RoundBudget n ≠ 0)
  rw [hr']
  dsimp only [kw85IterateRounds]
  have hRem : removeClosedNbhd G Finset.univ (kw85RoundIndepSet G Finset.univ) = ∅ := by
    simp [removeClosedNbhd, hcover]
  rw [hRem, kw85IterateRounds_empty]
  simp

/-- Helper: if seed `0` has `closedNbhdOn G Finset.univ (I(0)) = Finset.univ`, then seed `0` is
selected by `kw85FindGoodSeed` and `kw85DetMIS G = kw85IndepSet G Finset.univ (kw85Prime n) 0`. -/
private theorem kw85DetMIS_eq_seed0_of_full_cover {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (hcover :
      let q := kw85Prime n
      let s0 : Fin (q * q) := ⟨0, Nat.mul_pos (kw85Prime_prime n).pos (kw85Prime_prime n).pos⟩
      closedNbhdOn G Finset.univ (kw85IndepSet G Finset.univ q s0) = Finset.univ) :
    let q := kw85Prime n
    let s0 : Fin (q * q) := ⟨0, Nat.mul_pos (kw85Prime_prime n).pos (kw85Prime_prime n).pos⟩
    kw85DetMIS G = kw85IndepSet G Finset.univ q s0 := by
  dsimp only at hcover ⊢
  set q := kw85Prime n
  have hq2Pos : 0 < q * q := Nat.mul_pos (kw85Prime_prime n).pos (kw85Prime_prime n).pos
  let s0 : Fin (q * q) := ⟨0, hq2Pos⟩
  change closedNbhdOn G Finset.univ (kw85IndepSet G Finset.univ q s0) = Finset.univ at hcover
  have hmax : IsFirstMax (kw85SeedScore G Finset.univ q) s0 := by
    refine ⟨fun t ht => by simp [s0] at ht, fun t => ?_⟩
    unfold kw85SeedScore
    have hEq : removedDirEdges G Finset.univ (kw85IndepSet G Finset.univ q s0) =
        dirEdgeFinset G Finset.univ := by
      ext e
      simp [removedDirEdges, hcover]
    rw [hEq]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hseed : kw85FindGoodSeed G Finset.univ = s0 :=
    (eq_firstArgMax_of_isFirstMax hq2Pos (kw85SeedScore G Finset.univ q) hmax).symm
  have hI0 : kw85RoundIndepSet G Finset.univ = kw85IndepSet G Finset.univ q s0 := by
    unfold kw85RoundIndepSet; rw [hseed]
  rw [← hI0]
  exact kw85DetMIS_eq_of_one_round_cover G (by rw [hI0]; exact hcover)

/-- Seed `0` marks EVERY non-isolated active vertex in `G`. -/
private theorem kw85MarkedSet_seed0 {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hminDeg : ∀ v : Fin n, 1 ≤ activeDeg G Finset.univ v) :
    let q := kw85Prime n
    let s0 : Fin (q * q) := ⟨0, Nat.mul_pos (kw85Prime_prime n).pos (kw85Prime_prime n).pos⟩
    kw85MarkedSet G Finset.univ q s0 = Finset.univ := by
  dsimp only
  set q := kw85Prime n
  have hq2Pos : 0 < q * q := Nat.mul_pos (kw85Prime_prime n).pos (kw85Prime_prime n).pos
  let s0 : Fin (q * q) := ⟨0, hq2Pos⟩
  have hqGt := kw85Prime_gt_two_mul n
  ext v
  simp only [kw85MarkedSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  refine ⟨hminDeg v, ?_⟩
  have hhash0 : kw85SeedHash q s0 v.val = 0 := by
    simp [kw85SeedHash, kw85Hash, seedA, seedB, s0]
  rw [hhash0]
  have hdPos := hminDeg v
  have hdLt := activeDeg_lt_n G Finset.univ v
  have hd0 : activeDeg G Finset.univ v ≠ 0 := by omega
  simp only [kw85Threshold, hd0, ↓reduceIte]
  exact Nat.div_pos (by omega) (by omega)

private theorem kw85DetMIS_eq_of_seed0_witness {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (I₀ : Finset (Fin n))
    (hI0 : kw85IndepSet G Finset.univ (kw85Prime n)
      ⟨0, Nat.mul_pos (kw85Prime_prime n).pos (kw85Prime_prime n).pos⟩ = I₀)
    (hcov : closedNbhdOn G Finset.univ I₀ = Finset.univ) :
    kw85DetMIS G = I₀ := by
  have hcov' : closedNbhdOn G Finset.univ (kw85IndepSet G Finset.univ (kw85Prime n)
      ⟨0, Nat.mul_pos (kw85Prime_prime n).pos (kw85Prime_prime n).pos⟩) = Finset.univ := by
    rw [hI0]; exact hcov
  rw [kw85DetMIS_eq_seed0_of_full_cover G hcov', hI0]

/-- Star graph `K_{1, k}` on `k + 1` vertices: leaves `0, ..., k - 1` adjacent exclusively to
the high-degree center `Fin.last k`. -/
def starGraph (k : Nat) : SimpleGraph (Fin (k + 1)) where
  Adj u v := (u = Fin.last k ∧ v ≠ Fin.last k) ∨ (v = Fin.last k ∧ u ≠ Fin.last k)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

/-- Decidability of adjacency for `starGraph k`. -/
instance instDecidableAdjStarGraph (k : Nat) : DecidableRel (starGraph k).Adj := by
  intro u v; unfold starGraph; dsimp only; infer_instance

/-- On `starGraph k` (`k ≥ 2`), `kw85DetMIS` selects ONLY the high-degree center `{Fin.last k}`
in a single parallel round. -/
theorem kw85DetMIS_starGraph (k : Nat) (hk : 2 ≤ k) :
    kw85DetMIS (starGraph k) = {Fin.last k} := by
  set G := starGraph k
  have hdegCenter : activeDeg G Finset.univ (Fin.last k) = k := by
    have hnb : activeNbhd G Finset.univ (Fin.last k) = Finset.univ.erase (Fin.last k) := by
      ext u; simp [activeNbhd, G, starGraph]
    rw [activeDeg, hnb, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
    omega
  have hdegLeaf : ∀ v : Fin (k + 1), v ≠ Fin.last k → activeDeg G Finset.univ v = 1 := by
    intro v hv
    have hnb : activeNbhd G Finset.univ v = {Fin.last k} := by
      ext u
      simp only [activeNbhd, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        G, starGraph]
      constructor
      · rintro (⟨h1, _⟩ | ⟨rfl, _⟩)
        · exact False.elim (hv h1)
        · rfl
      · rintro rfl; exact Or.inr ⟨rfl, hv⟩
    rw [activeDeg, hnb, Finset.card_singleton]
  have hminDeg : ∀ v : Fin (k + 1), 1 ≤ activeDeg G Finset.univ v := by
    intro v
    by_cases hv : v = Fin.last k
    · subst hv; rw [hdegCenter]; omega
    · rw [hdegLeaf v hv]
  refine kw85DetMIS_eq_of_seed0_witness G {Fin.last k} ?_ ?_
  · have hM := kw85MarkedSet_seed0 G hminDeg
    ext v
    simp only [kw85IndepSet, Finset.mem_filter, hM, Finset.mem_univ, true_and, Finset.mem_singleton,
      not_true_eq_false, imp_false]
    constructor
    · intro hno
      by_contra hv
      have hcn : Fin.last k ∈ activeNbhd G Finset.univ v := by
        simp [activeNbhd, G, starGraph, hv]
      have hpr : degPriorityLt G Finset.univ v (Fin.last k) := by
        left; rw [hdegLeaf v hv, hdegCenter]; omega
      exact hno (Fin.last k) hcn hpr
    · rintro rfl w hw hpr
      have hne : w ≠ Fin.last k := by
        intro hEq; subst hEq; exact not_mem_activeNbhd_self G Finset.univ _ hw
      unfold degPriorityLt at hpr
      rw [hdegCenter, hdegLeaf w hne] at hpr
      omega
  · ext v
    simp only [mem_closedNbhdOn, Finset.mem_singleton, Finset.mem_univ, true_and, iff_true]
    by_cases hv : v = Fin.last k
    · exact Or.inl hv
    · exact Or.inr ⟨Fin.last k, rfl, Or.inl ⟨rfl, hv⟩⟩

/-- On `starGraph k` (`k ≥ 1`), sequential `lfMIS` ALWAYS includes vertex `0` and excludes the
center `Fin.last k`, returning all `k` leaves. -/
theorem lfMIS_starGraph (k : Nat) (hk : 1 ≤ k) :
    lfMIS (starGraph k) = Finset.univ.erase (Fin.last k) := by
  have h0mem : (⟨0, by omega⟩ : Fin (k + 1)) ∈ lfMIS (starGraph k) :=
    lfMIS_zero_mem (by omega) (starGraph k)
  have hmis := lfMIS_isMIS (starGraph k)
  have h0ne : (⟨0, by omega⟩ : Fin (k + 1)) ≠ Fin.last k := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hcNot : Fin.last k ∉ lfMIS (starGraph k) := by
    intro hc
    exact hmis.1 _ h0mem _ hc (Or.inr ⟨rfl, h0ne⟩)
  ext v
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · intro hv hEq; subst hEq; exact hcNot hv
  · intro hv
    rcases hmis.2 v with hvIn | ⟨u, huIn, hadj⟩
    · exact hvIn
    · rcases hadj with ⟨rfl, _⟩ | ⟨hvc, _⟩
      · exact False.elim (hcNot huIn)
      · exact False.elim (hv hvc)

/-- **Karp–Wigderson Parallel `MIS` vs. Sequential `LFMIS` Infinite-Family Separation:**
For every `k ≥ 2`, `kw85DetMIS (starGraph k)` and `lfMIS (starGraph k)` are BOTH valid Maximal
Independent Sets of `K_{1, k}`, yet they are completely disjoint (`{Fin.last k}` of size `1` vs.
all `k` leaves of size `k`). -/
theorem kw85DetMIS_ne_lfMIS_starGraph (k : Nat) (hk : 2 ≤ k) :
    IsMIS (starGraph k) (kw85DetMIS (starGraph k)) ∧
      IsMIS (starGraph k) (lfMIS (starGraph k)) ∧
      kw85DetMIS (starGraph k) ≠ lfMIS (starGraph k) ∧
      Disjoint (kw85DetMIS (starGraph k)) (lfMIS (starGraph k)) := by
  refine ⟨kw85_det_mis_correct _, lfMIS_isMIS _, ?_, ?_⟩
  · rw [kw85DetMIS_starGraph k hk, lfMIS_starGraph k (by omega)]
    intro hEq
    have hc : Fin.last k ∈ ({Fin.last k} : Finset (Fin (k + 1))) := Finset.mem_singleton_self _
    rw [hEq] at hc
    exact (Finset.mem_erase.mp hc).1 rfl
  · rw [kw85DetMIS_starGraph k hk, lfMIS_starGraph k (by omega), Finset.disjoint_left]
    intro v hv1 hv2
    rw [Finset.mem_singleton.mp hv1] at hv2
    exact (Finset.mem_erase.mp hv2).1 rfl

/-! ## Section 4: Concrete Verified Graph Witnesses (`K_n`, `K_{a,b}`, `C_n`, `P_n`, & Petersen) -/

/-- Complete graph `K_n` on `Fin n`. -/
def completeGraph (n : Nat) : SimpleGraph (Fin n) := ⊤

/-- Decidability of adjacency for `completeGraph n`. -/
instance instDecidableAdjCompleteGraph (n : Nat) : DecidableRel (completeGraph n).Adj := by
  intro u v; unfold completeGraph; infer_instance

/-- On every complete graph `K_{k + 1}` (`k ≥ 1`), `kw85DetMIS` terminates in 1 round and outputs
`{Fin.last k}` (whereas `lfMIS` outputs `{0}`). -/
theorem kw85DetMIS_completeGraph (k : Nat) (hk : 1 ≤ k) :
    kw85DetMIS (completeGraph (k + 1)) = {Fin.last k} := by
  set G := completeGraph (k + 1)
  have hdegAll : ∀ v : Fin (k + 1), activeDeg G Finset.univ v = k := by
    intro v
    have hnb : activeNbhd G Finset.univ v = Finset.univ.erase v := by
      ext u; simp [activeNbhd, G, completeGraph, ne_comm]
    rw [activeDeg, hnb, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
      Fintype.card_fin]
    omega
  have hminDeg : ∀ v : Fin (k + 1), 1 ≤ activeDeg G Finset.univ v :=
    fun v => by rw [hdegAll v]; exact hk
  refine kw85DetMIS_eq_of_seed0_witness G {Fin.last k} ?_ ?_
  · have hM := kw85MarkedSet_seed0 G hminDeg
    ext v
    simp only [kw85IndepSet, Finset.mem_filter, hM, Finset.mem_univ, true_and, Finset.mem_singleton,
      not_true_eq_false, imp_false]
    constructor
    · intro hno
      by_contra hv
      have hne : v ≠ Fin.last k := hv
      have hcn : Fin.last k ∈ activeNbhd G Finset.univ v := by
        simp [activeNbhd, G, completeGraph, hne]
      have hvLt : v.val < (Fin.last k).val := by
        have := v.isLt
        have hvNe : v.val ≠ k := fun h => hv (Fin.ext h)
        simp only [Fin.val_last]; omega
      have hpr : degPriorityLt G Finset.univ v (Fin.last k) :=
        Or.inr ⟨by rw [hdegAll v, hdegAll (Fin.last k)], hvLt⟩
      exact hno (Fin.last k) hcn hpr
    · rintro rfl w _ hpr
      unfold degPriorityLt at hpr
      rw [hdegAll (Fin.last k), hdegAll w] at hpr
      have := w.isLt
      simp only [lt_self_iff_false, true_and, false_or, Fin.val_last] at hpr
      omega
  · ext v
    simp only [mem_closedNbhdOn, Finset.mem_singleton, Finset.mem_univ, true_and, iff_true]
    by_cases hv : v = Fin.last k
    · exact Or.inl hv
    · exact Or.inr ⟨Fin.last k, rfl, Ne.symm hv⟩

/-- Complete bipartite graph `K_{a, b}` on `Fin (a + b)`: left part `{v | v < a}` joined to right
part `{v | a ≤ v}`. -/
def completeBipartiteGraph (a b : Nat) : SimpleGraph (Fin (a + b)) where
  Adj u v := (u.val < a ∧ a ≤ v.val) ∨ (v.val < a ∧ a ≤ u.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

/-- Decidability of adjacency for `completeBipartiteGraph a b`. -/
instance instDecidableAdjCompleteBipartite (a b : Nat) :
    DecidableRel (completeBipartiteGraph a b).Adj := by
  intro u v; unfold completeBipartiteGraph; dsimp only; infer_instance

/-- On `K_{a, b}` with `1 ≤ a < b`, `kw85DetMIS` terminates in a SINGLE parallel round and selects
the entire left part `{v | v < a}` (all higher-degree vertices!). -/
theorem kw85DetMIS_completeBipartite (a b : Nat) (ha : 1 ≤ a) (hab : a < b) :
    kw85DetMIS (completeBipartiteGraph a b) =
      Finset.univ.filter (fun v : Fin (a + b) => v.val < a) := by
  set G := completeBipartiteGraph a b
  let L : Finset (Fin (a + b)) := Finset.univ.filter (fun v => v.val < a)
  let R : Finset (Fin (a + b)) := Finset.univ.filter (fun v => a ≤ v.val)
  have hLcard : L.card = a := by
    trans (Finset.univ : Finset (Fin a)).card
    · refine Finset.card_bij (fun (v : Fin (a + b)) (hv : v ∈ L) =>
        (⟨v.val, (Finset.mem_filter.mp hv).2⟩ : Fin a)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u _ v _ h; apply Fin.ext; exact congrArg (Fin.val : Fin a → Nat) h
      · intro i _
        refine ⟨⟨i.val, by omega⟩, by simp [L, i.isLt], Fin.ext rfl⟩
    · simp
  have hRcard : R.card = b := by
    have hdisj : Disjoint L R := by
      rw [Finset.disjoint_left]; intro v h1 h2; simp only [L, R, Finset.mem_filter] at h1 h2; omega
    have hunion : L ∪ R = Finset.univ := by
      ext v; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; omega
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hLcard] at hsum
    omega
  have hdegL : ∀ v : Fin (a + b), v.val < a → activeDeg G Finset.univ v = b := by
    intro v hv
    have hnb : activeNbhd G Finset.univ v = R := by
      ext u; simp only [activeNbhd, R, Finset.mem_filter, Finset.mem_univ, true_and, G,
        completeBipartiteGraph]; omega
    rw [activeDeg, hnb, hRcard]
  have hdegR : ∀ v : Fin (a + b), a ≤ v.val → activeDeg G Finset.univ v = a := by
    intro v hv
    have hnb : activeNbhd G Finset.univ v = L := by
      ext u; simp only [activeNbhd, L, Finset.mem_filter, Finset.mem_univ, true_and, G,
        completeBipartiteGraph]; omega
    rw [activeDeg, hnb, hLcard]
  have hminDeg : ∀ v : Fin (a + b), 1 ≤ activeDeg G Finset.univ v := by
    intro v
    by_cases hv : v.val < a
    · rw [hdegL v hv]; omega
    · rw [hdegR v (by omega)]; exact ha
  refine kw85DetMIS_eq_of_seed0_witness G L ?_ ?_
  · have hM := kw85MarkedSet_seed0 G hminDeg
    ext v
    simp only [kw85IndepSet, L, Finset.mem_filter, hM, Finset.mem_univ, true_and,
      not_true_eq_false, imp_false]
    constructor
    · intro hno
      by_contra hv
      have hvR : a ≤ v.val := by omega
      let u₀ : Fin (a + b) := ⟨0, by omega⟩
      have huNb : u₀ ∈ activeNbhd G Finset.univ v := by
        simp [activeNbhd, G, completeBipartiteGraph, u₀, hvR]; omega
      have hpr : degPriorityLt G Finset.univ v u₀ := by
        left; rw [hdegR v hvR, hdegL u₀ (by simp [u₀]; omega)]; exact hab
      exact hno u₀ huNb hpr
    · intro hvL w hw hpr
      have hwR : a ≤ w.val := by
        simp only [activeNbhd, Finset.mem_filter, Finset.mem_univ, true_and, G,
          completeBipartiteGraph] at hw
        omega
      unfold degPriorityLt at hpr
      rw [hdegL v hvL, hdegR w hwR] at hpr
      omega
  · ext v
    simp only [mem_closedNbhdOn, Finset.mem_univ, true_and, iff_true]
    by_cases hv : v.val < a
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
    · refine Or.inr ⟨⟨0, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
      exact Or.inl ⟨by dsimp only; omega, by omega⟩

/-- Path graph `P_n` on `Fin n`: `u` and `v` are adjacent iff `|u - v| = 1`. -/
def pathGraph (n : Nat) : SimpleGraph (Fin n) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

/-- Decidability of adjacency for `pathGraph n`. -/
instance instDecidableAdjPathGraph (n : Nat) : DecidableRel (pathGraph n).Adj := by
  intro u v; unfold pathGraph; dsimp only; infer_instance

/-- Cycle graph `C_n` (`n ≥ 3`) on `Fin n`: `u` and `v` are adjacent iff `(u + 1) % n = v` or
`(v + 1) % n = u`. -/
def cycleGraph (n : Nat) (hn : 3 ≤ n) : SimpleGraph (Fin n) where
  Adj u v := (u.val + 1) % n = v.val ∨ (v.val + 1) % n = u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => by
    have hv := v.isLt
    rcases h with h1 | h1 <;>
    · by_cases hlast : v.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlast] at h1; omega
      · have hEq : v.val + 1 = n := by omega
        rw [hEq, Nat.mod_self] at h1; omega⟩

/-- Decidability of adjacency for `cycleGraph n hn`. -/
instance instDecidableAdjCycleGraph (n : Nat) (hn : 3 ≤ n) :
    DecidableRel (cycleGraph n hn).Adj := by
  intro u v; unfold cycleGraph; dsimp only; infer_instance

/-- Explicit Boolean adjacency table for the 10-vertex 3-regular Petersen graph:
outer 5-cycle `0–1–2–3–4–0`, inner 5-star `5–7–9–6–8–5`, and 5 spokes `i ↔ i + 5`. -/
def petersenAdj (u v : Fin 10) : Bool :=
  let a := u.val
  let b := v.val
  -- Outer 5-cycle
  (a < 5 && b < 5 && ((a + 1) % 5 == b || (b + 1) % 5 == a)) ||
  -- Inner 5-star (step 2 mod 5)
  (5 ≤ a && 5 ≤ b && (((a - 5) + 2) % 5 == b - 5 || ((b - 5) + 2) % 5 == a - 5)) ||
  -- Spokes between outer `i` and inner `i + 5`
  (a < 5 && b == a + 5) ||
  (b < 5 && a == b + 5)

/-- The 10-vertex 3-regular Petersen graph as a `SimpleGraph (Fin 10)`. -/
def petersenGraph : SimpleGraph (Fin 10) where
  Adj u v := petersenAdj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Decidability of adjacency for `petersenGraph`. -/
instance instDecidableAdjPetersenGraph : DecidableRel petersenGraph.Adj := by
  intro u v; unfold petersenGraph; dsimp only; infer_instance

/-- The Petersen graph is 3-regular and has exactly `30` directed (`15` undirected) edges. -/
theorem petersenGraph_regular_and_edges :
    (∀ v : Fin 10, activeDeg petersenGraph Finset.univ v = 3) ∧
      (dirEdgeFinset petersenGraph Finset.univ).card = 30 ∧
      (undirEdgeFinset petersenGraph Finset.univ).card = 15 := by
  have hdeg : ∀ v : Fin 10, activeDeg petersenGraph Finset.univ v = 3 := by decide
  have hdir : (dirEdgeFinset petersenGraph Finset.univ).card = 30 := by
    rw [dirEdgeFinset_card_eq_sum_deg]
    simp [hdeg]
  have hundir : (undirEdgeFinset petersenGraph Finset.univ).card = 15 := by
    have h2 := dirEdgeFinset_card_eq_two_mul_undir petersenGraph Finset.univ
    omega
  exact ⟨hdeg, hdir, hundir⟩

/-- Verified concrete witness bundle across `K_5`, `K_{2, 4}`, `C_5`, `P_5`, and `petersenGraph`:
all produce verified `MIS` outputs with strict positive edge elimination on Round 1. -/
theorem kw85_concrete_graph_witnesses :
    IsMIS (completeGraph 5) (kw85DetMIS (completeGraph 5)) ∧
      kw85DetMIS (completeGraph 5) = {Fin.last 4} ∧
      IsMIS (completeBipartiteGraph 2 4) (kw85DetMIS (completeBipartiteGraph 2 4)) ∧
      (kw85DetMIS (completeBipartiteGraph 2 4)).card = 2 ∧
      IsMIS (cycleGraph 5 (by omega)) (kw85DetMIS (cycleGraph 5 (by omega))) ∧
      IsMIS (pathGraph 5) (kw85DetMIS (pathGraph 5)) ∧
      IsMIS petersenGraph (kw85DetMIS petersenGraph) ∧
      (dirEdgeFinset petersenGraph (kw85RoundNextActive petersenGraph Finset.univ)).card < 30 := by
  refine ⟨kw85_det_mis_correct _, kw85DetMIS_completeGraph 4 (by omega),
    kw85_det_mis_correct _, ?_, kw85_det_mis_correct _, kw85_det_mis_correct _,
    kw85_det_mis_correct _, ?_⟩
  · rw [kw85DetMIS_completeBipartite 2 4 (by omega) (by omega)]
    decide
  · have hdec := kw85_det_edge_decay_step petersenGraph Finset.univ
    have h30 := petersenGraph_regular_and_edges.2.1
    rw [h30] at hdec
    omega

end PNP.KW85DeterministicMISInNCTheorem
