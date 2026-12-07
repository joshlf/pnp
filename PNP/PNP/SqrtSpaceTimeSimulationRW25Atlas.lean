/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.WilliamsSqrtSpaceSimulationTheorem

/-!
# Atlas: Simulating Time with Square-Root Space

This module collects the four-module development of R. Ryan Williams's theorem
`DTIME(t) ⊆ DSPACE(O(√(t log t)))` (*Simulating Time with Square-Root Space*, STOC 2025,
pp. 13–23; *J. ACM* 73(3), 2026) into one statement per pillar and one combined theorem.

1. **Block-respecting computation graphs** (`PNP.WilliamsBlockRespectingTMCore`). Every head
   touches at most two adjacent blocks per phase, with no time overhead. Every base table
   induces an acyclic computation graph of in-degree at most `2k + 1`, and a candidate table
   for `B` phases is described by `O(k · B · log B)` bits (`pillar_block_respecting_graph`).
2. **Self-verifying reduction to `TreeEval`** (`PNP.WilliamsCompGraphToTreeEvalCore`). Unwinding
   a candidate graph gives a height-`B`, fan-in-`(2k + 1)` tree whose root is valid for the
   true graph, and for which every valid root describes the true run
   (`pillar_treeEval_reduction`).
3. **Catalytic evaluation and search** (`PNP.WilliamsCompGraphToTreeEvalCore` together with
   `PNP.TreeEvalCatalyticSpace`). Every root bit is computed by a reversible Cook–Mertz
   catalytic program, and searching all candidate graphs computes the state of the machine
   (`pillar_catalytic_search`).
4. **Space bounds** (`PNP.WilliamsSqrtSpaceSimulationTheorem`). The packed accounting gives
   `O(√(T log T))` and the unpacked accounting gives `O(√T · log T)`. Both are eventually
   below the Hopcroft–Paul–Valiant bound `T / log T` by any constant factor, and depth-first
   pebbling of the same tree costs at least `2T` bits (`pillar_space_bounds`).

`williams_sqrt_space_atlas` combines the four pillars, and `identityTM_williams_nonvacuous`
instantiates the decision theorem on a concrete machine, so its hypotheses can be met.

**Scope.** The space bounds are proved in an explicit accounting model of the evaluator,
not for a Turing-machine implementation of it. The packed `O(√(T log T))` bound assumes the
`O(L)`-bit register file from the space bound stated by Cook and Mertz. The register
compiler mechanized in `PNP.TreeEvalCatalyticSpace` stores one field element per summary
bit, which gives the unpacked `O(√T · log T)` bound.
-/

namespace PNP.SqrtSpaceTimeSimulationRW25Atlas

open PNP.WilliamsBlockRespectingTMCore
open PNP.WilliamsCompGraphToTreeEvalCore
open PNP.WilliamsSqrtSpaceSimulationTheorem
open PNP.TreeEvalCatalyticSpace

variable {k : ℕ} {Q Γ : Type}

/-- **Pillar 1 (block-respecting computation graphs).** For every machine, initial
configuration, block length `b ≥ 1`, base table `m`, and number of phases `B`:

1. every head touches at most two adjacent blocks per phase;
2. the true base table is respected by every phase;
3. every vertex of the computation graph of `m` has in-degree at most `2k + 1`;
4. every edge goes from an earlier phase to a later phase;
5. candidate tables are counted by `2 ^ compGraphBits k B`, and
   `compGraphBits k B ≤ 2k · B · (log₂(B + 2) + 1)`. -/
theorem pillar_block_respecting_graph (M : MultiTapeTM k Q Γ) (c₀ : Config k Q Γ) {b : ℕ}
    (hb : 0 < b) (m : ℕ → Fin k → ℤ) (B : ℕ) :
    (∀ (j : ℕ) (r : Fin k) (s s' : ℕ), s ≤ b → s' ≤ b →
      blockIdx b ((M.run c₀ (j * b + s)).head r) ≤
        blockIdx b ((M.run c₀ (j * b + s')).head r) + 1) ∧
    (∀ j, PhaseOK M c₀ b (trueBase M c₀ b) j) ∧
    (∀ j, (compGraphPreds b m j).card ≤ 2 * k + 1) ∧
    (∀ j j', j' ∈ compGraphPreds b m j → j' < j) ∧
    Fintype.card (CandTable k B) ≤ 2 ^ compGraphBits k B ∧
    compGraphBits k B ≤ 2 * k * B * (Nat.log 2 (B + 2) + 1) :=
  ⟨fun j r _ _ hs hs' => block_respecting_two_adj M c₀ hb j r hs hs',
    fun j => phaseOK_trueBase M c₀ hb j,
    fun j => compGraph_indeg_le b m j,
    fun _ _ h => compGraph_acyclic b m h,
    card_candTable_le k B,
    compGraphBits_le k B⟩

/-- **Pillar 2 (self-verifying reduction to `TreeEval`).** For every vertex `J`:

1. the unwound tree evaluates to the summary of `J`;
2. for the true base table the root is valid and its state is the true state at time
   `(J + 1) b`;
3. for every base table with a valid root, every phase respects the table and the state of
   the root is the true state at time `(J + 1) b`. -/
theorem pillar_treeEval_reduction (M : MultiTapeTM k Q Γ) (c₀ : Config k Q Γ) {b : ℕ}
    (hb : 0 < b) (J : ℕ) :
    (∀ m : ℕ → Fin k → ℤ, evalTree (unwind M c₀ hb m J) = val M c₀ hb m J) ∧
    ((evalTree (unwind M c₀ hb (trueBase M c₀ b) J)).valid = true ∧
      (evalTree (unwind M c₀ hb (trueBase M c₀ b) J)).state =
        (M.run c₀ ((J + 1) * b)).state) ∧
    ∀ m : ℕ → Fin k → ℤ, (evalTree (unwind M c₀ hb m J)).valid = true →
      (∀ i ≤ J, PhaseOK M c₀ b m i) ∧
      (evalTree (unwind M c₀ hb m J)).state = (M.run c₀ ((J + 1) * b)).state := by
  obtain ⟨⟨_, h1, h2⟩, h3⟩ := compGraph_treeEval_sound_and_complete M c₀ hb J
  exact ⟨fun m => evalTree_unwind M c₀ hb m J, ⟨h1, h2⟩, h3⟩

/-- **Pillar 3 (catalytic evaluation and search).** For finite state set and alphabet:

1. for every prime modulus `q > (2k + 1) · labelBits`, every base table `m`, every vertex
   `J`, and every bit `r`, the Cook–Mertz program for bit `r` of the encoded root writes
   that bit and restores all catalytic registers;
2. if every head starts at cell `0` and `B ≥ 1`, Williams's search over candidate tables
   returns the state after `B · b` steps. -/
theorem pillar_catalytic_search [Fintype Q] [Fintype Γ] (M : MultiTapeTM k Q Γ)
    (c₀ : Config k Q Γ) {b : ℕ} (hb : 0 < b) :
    (∀ (m : ℕ → Fin k → ℤ) (J q : ℕ) (hq : IsPrimeModulus q)
      (hDq : (2 * k + 1) * labelBits (Summary k b Q Γ) < q)
      (r : Fin (labelBits (Summary k b Q Γ))),
      CatComputesAndRestores
        (primeFieldLagrange q ((2 * k + 1) * labelBits (Summary k b Q Γ)) hq hDq).toCatRing
        (compileCatRoot (primeFieldLagrange q ((2 * k + 1) * labelBits (Summary k b Q Γ)) hq hDq)
          (bitTreeCoordToPolyTree
            (primeFieldLagrange q ((2 * k + 1) * labelBits (Summary k b Q Γ)) hq hDq).toCatRing
            (encodeTree (dummy M hb) (unwind M c₀ hb m J)) r))
        (if Nat.testBit (encLabel (val M c₀ hb m J)).val r.val
          then (primeFieldLagrange q ((2 * k + 1) * labelBits (Summary k b Q Γ)) hq hDq).one
          else (primeFieldLagrange q ((2 * k + 1) * labelBits (Summary k b Q Γ)) hq hDq).zero)) ∧
    ((∀ r, c₀.head r = 0) → ∀ B, 1 ≤ B → williamsEval M c₀ hb B = (M.run c₀ (B * b)).state) :=
  ⟨fun m J q hq hDq r => williams_catalytic_root_bit M c₀ hb m J q hq hDq r,
    fun hc₀ _ hB => williamsEval_eq M c₀ hb hc₀ hB⟩

/-- **Pillar 4 (space bounds).** For finite state set and alphabet and `T ≥ 1`:

1. at Williams's block length the evaluator computes the state after `⌈T / b⌉ · b ≥ T`
   steps, and the packed accounting costs at most `3 · packedConst · (⌊√(T (log T + 1))⌋ + 1)`
   bits;
2. at block length `⌊√T⌋ + 1` the unpacked accounting costs at most
   `2 · unpackedConst · (⌊√T⌋ + 1) · (log T + 1)` bits for an admissible prime modulus;
3. for every constant `c`, eventually `c · (⌊√(T (log T + 1))⌋ + 1) ≤ T / (log T + 1)`;
4. for every constant `c`, eventually `c · (⌊√T⌋ + 1) (log T + 1) ≤ T / (log T + 1)`;
5. for `k ≥ 1`, at least one state, and at least two symbols, depth-first pebbling of the
   encoded unwound tree costs at least `2T` bits. -/
theorem pillar_space_bounds [Fintype Q] [Fintype Γ] (M : MultiTapeTM k Q Γ) (x : List Γ)
    {T : ℕ} (hT : 1 ≤ T) :
    (williamsEval M (M.initConfig x) (williamsBlock_pos T) (blocksFor T (williamsBlock T)) =
        (M.run (M.initConfig x) (blocksFor T (williamsBlock T) * williamsBlock T)).state ∧
      packedTotalBits k (blocksFor T (williamsBlock T))
          (labelBits (Summary k (williamsBlock T) Q Γ)) ≤
        3 * packedConst k (Fintype.card Q) (Fintype.card Γ) * williamsSqrtSpace T) ∧
    (∃ q, IsPrimeModulus q ∧ (2 * k + 1) * labelBits (Summary k (sqrtBlock T) Q Γ) < q ∧
      unpackedTotalBits k (blocksFor T (sqrtBlock T))
          (labelBits (Summary k (sqrtBlock T) Q Γ)) q ≤
        2 * unpackedConst k (Fintype.card Q) (Fintype.card Γ) *
          (sqrtBlock T * (Nat.log 2 T + 1))) ∧
    (∀ c, ∃ T₀, ∀ T' ≥ T₀, c * williamsSqrtSpace T' ≤ hpvSpace T') ∧
    (∀ c, ∃ T₀, ∀ T' ≥ T₀, c * ((Nat.sqrt T' + 1) * (Nat.log 2 T' + 1)) ≤ hpvSpace T') ∧
    (1 ≤ k → 1 ≤ Fintype.card Q → 2 ≤ Fintype.card Γ → ∀ b, 0 < b →
      2 * T ≤ pebbleCleanBits (2 * k + 1) (blocksFor T b) (labelBits (Summary k b Q Γ))) :=
  ⟨williams_dtime_subset_sqrt_space M x hT,
    (williams_sqrt_space_unpacked M x hT).2,
    williams_beats_hpv_t_over_log_t,
    unpacked_beats_hpv_t_over_log_t,
    fun hk hQ hΓ _ hb => pebbling_williams_tree_linear hk hQ hΓ hb⟩

/-- **Williams's square-root-space simulation (combined statement).** For every `k`-tape
machine `M` with finite state set and alphabet, every input `x`, every acceptance predicate
`acc`, and every `T ≥ 1` by which `M` halts on `x`:

1. Williams's evaluator at block length `⌊√(T (log T + 1))⌋ + 1` accepts exactly when `M`
   accepts;
2. the packed accounting of that evaluator costs at most
   `3 · packedConst · (⌊√(T (log T + 1))⌋ + 1)` bits;
3. every root bit of every unwound candidate graph is computed by a reversible Cook–Mertz
   catalytic program for an admissible prime modulus, which exists by Bertrand's postulate;
4. Williams's space bound is eventually below `T / (log T + 1)` by any constant factor. -/
theorem williams_sqrt_space_atlas [Fintype Q] [Fintype Γ] (M : MultiTapeTM k Q Γ)
    (acc : Q → Bool) (x : List Γ) {T : ℕ} (hT : 1 ≤ T)
    (hhalt : M.Halted (M.run (M.initConfig x) T)) :
    williamsAccepts M acc x (williamsBlock_pos T) T =
        acc (M.run (M.initConfig x) T).state ∧
      packedTotalBits k (blocksFor T (williamsBlock T))
          (labelBits (Summary k (williamsBlock T) Q Γ)) ≤
        3 * packedConst k (Fintype.card Q) (Fintype.card Γ) * williamsSqrtSpace T ∧
      (∃ q, IsPrimeModulus q ∧ (2 * k + 1) * labelBits (Summary k (williamsBlock T) Q Γ) < q) ∧
      (∀ c, ∃ T₀, ∀ T' ≥ T₀, c * williamsSqrtSpace T' ≤ hpvSpace T') := by
  have hb2 : williamsBlock T ≤ 2 * T := by
    have := williamsBlock_le hT
    omega
  obtain ⟨_, q, hq, hq1, _⟩ := williams_time_to_space_tradeoff (k := k) (Q := Q) (Γ := Γ) M x hT
    (williamsBlock_pos T) hb2
  exact ⟨williams_decides_halting M acc x hT hhalt,
    (williams_dtime_subset_sqrt_space M x hT).2, ⟨q, hq, hq1⟩,
    williams_beats_hpv_t_over_log_t⟩

/-! ## A Concrete Instance -/

/-- A one-tape machine over `Bool` that never changes anything: it rewrites the scanned
symbol, keeps its head in place, and keeps its state. -/
def identityTM : MultiTapeTM 1 Bool Bool where
  start := true
  blank := false
  δ q read := (q, read, fun _ => .stay)

/-- Every configuration of `identityTM` is halted. -/
theorem identityTM_halted (c : Config 1 Bool Bool) : identityTM.Halted c := by
  unfold MultiTapeTM.Halted MultiTapeTM.step MultiTapeTM.stepOut identityTM
  cases c with
  | mk state head tape =>
    simp only [Move.delta, add_zero, Config.mk.injEq, true_and]
    funext r p
    split_ifs with h
    · rw [h]
    · rfl

/-- **Non-vacuity:** on every input and for every `T ≥ 1`, Williams's evaluator at Williams's
block length accepts `identityTM` exactly when the start state is accepting. -/
theorem identityTM_williams_nonvacuous (acc : Bool → Bool) (x : List Bool) {T : ℕ}
    (hT : 1 ≤ T) :
    williamsAccepts identityTM acc x (williamsBlock_pos T) T =
      acc true := by
  rw [(williams_sqrt_space_atlas identityTM acc x hT (identityTM_halted _)).1,
    identityTM.run_of_halted (identityTM_halted _)]
  rfl

end PNP.SqrtSpaceTimeSimulationRW25Atlas
