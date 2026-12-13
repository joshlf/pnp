/-
Copyright (c) 2026 Josh Liebow-Feeser.
-/
import PNP.SemanticIncrementalBPCore
import PNP.ThriftyDAGPebblingLBTheorem
import PNP.WehrGENLowerBoundTheorem

/-!
# Atlas for Wehr (2011) Deterministic Semantic-Incremental BP Lower Bound on GEN

Consolidates the `0`-black-box, measure-theory-free formalization of Dustin Wehr's exponential
lower bound for deterministic semantic-incremental `m`-way branching programs solving `m-GEN`
(*Lower bound for deterministic semantic-incremental branching programs solving GEN*,
`https://arxiv.org/abs/1101.2705`, Section 4.4), linking:

1. **Thrifty `k`-Way DAG Evaluation Lower Bounds (`ThriftyDAGPebblingLBTheorem`):**
   - Zero-loss compiler `wehrPebTrace_to_blackPebTrace` into `BlackPebTrace G p` (budget `s = p`).
   - `thrifty_bp_lower_bound` (Wehr Theorem 1) and `thrifty_bp_easyinputs_lower_bound`
     (Wehr Theorem 2, restricted to `HardInputSet G k`).
2. **Reduction to Semantic-Incremental `m-GEN` (`WehrGENLowerBoundTheorem`):**
   - `redGenInst_correct` (`t < l - 1` leaf indexing) and `compiledThriftyBP` with bounded-fuel
     `skipDummies` (`nextReal`) collapsing dummy chains without extra states.
   - `wehr_semantic_incremental_gen_lb` / `wehr_semantic_incremental_gen_lb_on` (Wehr Theorem 3).
3. **Unconditional `2 ^ Ω(m / log m)` Separation via `[PTC76]`:**
   - `ancSubDAG` stripping isolated padding sources from `ptcPebDAG` while preserving
     connectedness, size `≥ 2`, and `BlackPebblable` lower bounds (`ancSubDAG_blackPebblable`).
   - `wehr_corollary1_infinitely_many_gen` (Wehr Corollary 1): infinitely many `m` requiring
     `2 ^ (m / (22960240 * (Nat.log 2 m + 1))) ≤ B.size`.

**Scope:** Applies strictly to *deterministic* semantic-incremental branching programs solving
`m-GEN`; the corresponding nondeterministic semantic-incremental lower bound remains open.
-/

namespace PNP

namespace SemanticIncrementalGENAtlas

open SemanticIncrementalBPCore
open ThriftyDAGPebblingLBTheorem
open WehrGENLowerBoundTheorem
open BSIWGraphPebblingHardDAGCore

/-- **Wehr Theorem 1 (`thrifty_de_lower_bound`):** Every full-domain thrifty `k`-way BP solving
`DEProblem G k` on a connected `PebDAG` `G` (`2 ≤ G.numVerts`, `k ≥ 2`) has at least `k ^ p` states
for any black-pebbling lower bound `p` of `G`. -/
theorem thrifty_de_lower_bound {G : PebDAG} {k : Nat} (hc : IsConnectedPebDAG G)
    (h2 : 2 ≤ G.numVerts) (hk : 2 ≤ k) (B : KWayBP (DEVar G k) k)
    (hthrifty : IsThrifty B) (hcorr : B.Computes (DEProblem G k))
    (p : Nat) (hp : ∀ s, BlackPebblable G s → p ≤ s) :
    k ^ p ≤ B.size :=
  thrifty_bp_lower_bound hc h2 hk B hthrifty hcorr p hp

/-- **Wehr Theorem 2 (`thrifty_de_hard_inputs_lower_bound`):** Strengthening of Theorem 1 requiring
thriftiness and correctness only on the `HardInputSet G k` (`D_{G, k}`) subdomain. -/
theorem thrifty_de_hard_inputs_lower_bound {G : PebDAG} {k : Nat} (hc : IsConnectedPebDAG G)
    (h2 : 2 ≤ G.numVerts) (hk : 2 ≤ k) (B : KWayBP (DEVar G k) k)
    (hthrifty : IsThriftyOn B IsHardInput)
    (hcorr : B.ComputesOn IsHardInput (DEProblem G k))
    (p : Nat) (hp : ∀ s, BlackPebblable G s → p ≤ s) :
    k ^ p ≤ B.size :=
  thrifty_bp_easyinputs_lower_bound hc h2 hk B hthrifty hcorr p hp

/-- **Wehr Theorem 3 (`mgen_semantic_incremental_lb`):** Every deterministic semantic-incremental
`m`-way branching program (`m = 3 * k * G.numVerts + G.numVerts + 1`) solving `mGEN m` has at
least `k ^ p` states whenever `G` is connected, `2 ≤ G.numVerts`, `2 ≤ k`, and every black
pebbling strategy for `G` uses at least `p` pebbles. -/
theorem mgen_semantic_incremental_lb {G : PebDAG} {k : Nat} (hc : IsConnectedPebDAG G)
    (h2 : 2 ≤ G.numVerts) (hk : 2 ≤ k) (p : Nat) (hp : ∀ s, BlackPebblable G s → p ≤ s)
    (B : KWayBP (Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k)) (wehrM G.numVerts k))
    (hsem : IsSemanticIncremental B)
    (hcorr : B.Computes (mGEN (wehrM G.numVerts k) (two_le_wehrM G.hasVert (by omega)))) :
    k ^ p ≤ B.size :=
  wehr_semantic_incremental_gen_lb hc h2 hk p hp B hsem hcorr

/-- **Wehr Theorem 3 (Easy-Inputs Form):** Same `k ^ p ≤ B.size` lower bound assuming semantic
incrementality and correctness only on hard-input reduction instances `{redGenInst _ I}`. -/
theorem mgen_semantic_incremental_lb_on {G : PebDAG} {k : Nat} (hc : IsConnectedPebDAG G)
    (h2 : 2 ≤ G.numVerts) (hk : 2 ≤ k) (p : Nat) (hp : ∀ s, BlackPebblable G s → p ≤ s)
    (B : KWayBP (Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k)) (wehrM G.numVerts k))
    (hsem : IsSemanticIncrementalOn B
      (fun T => ∃ I, IsHardInput I ∧ T = redGenInst (by omega) I))
    (hcorr : B.ComputesOn
      (fun T => ∃ I, IsHardInput I ∧ T = redGenInst (by omega) I)
      (mGEN (wehrM G.numVerts k) (two_le_wehrM G.hasVert (by omega)))) :
    k ^ p ≤ B.size :=
  wehr_semantic_incremental_gen_lb_on hc h2 hk p hp B hsem hcorr

/-- **Wehr Corollary 1 (`mgen_unconditional_exp_lb`):** There exist arbitrarily large `m ≥ 2` such
that every deterministic semantic-incremental `m`-way branching program computing `mGEN m`
requires at least `2 ^ (m / (22960240 * (Nat.log 2 m + 1)))` states. -/
theorem mgen_unconditional_exp_lb (N : Nat) :
    ∃ m : Nat, N ≤ m ∧ ∃ hm : 2 ≤ m,
      ∀ B : KWayBP (Fin m × Fin m) m,
        IsSemanticIncremental B → B.Computes (mGEN m hm) →
        2 ^ (m / (22960240 * (Nat.log 2 m + 1))) ≤ B.size :=
  wehr_corollary1_infinitely_many_gen N

/-- **Master Packaging Theorem:** Bundles the reduction lower bound, the unconditional
`2 ^ Ω(m / log m)` separation for infinitely many `m`, and zero-loss pebbling compilation into a
single statement. -/
theorem wehr11_semantic_incremental_gen_synthesis (N : Nat) :
    (∀ {G : PebDAG} {k : Nat}, IsConnectedPebDAG G →
      2 ≤ G.numVerts → (hk : 2 ≤ k) → ∀ p, (∀ s, BlackPebblable G s → p ≤ s) →
      ∀ B : KWayBP (Fin (wehrM G.numVerts k) × Fin (wehrM G.numVerts k)) (wehrM G.numVerts k),
      IsSemanticIncremental B →
      B.Computes (mGEN (wehrM G.numVerts k) (two_le_wehrM G.hasVert (by omega))) →
      k ^ p ≤ B.size) ∧
    (∃ m : Nat, N ≤ m ∧ ∃ hm : 2 ≤ m,
      ∀ B : KWayBP (Fin m × Fin m) m,
        IsSemanticIncremental B → B.Computes (mGEN m hm) →
        2 ^ (m / (22960240 * (Nat.log 2 m + 1))) ≤ B.size) :=
  ⟨fun hc h2 hk p hp B hsem hcorr => mgen_semantic_incremental_lb hc h2 hk p hp B hsem hcorr,
   mgen_unconditional_exp_lb N⟩

end SemanticIncrementalGENAtlas

end PNP
