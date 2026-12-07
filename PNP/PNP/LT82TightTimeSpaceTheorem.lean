/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LT82BitReversalAndSuperconcLBCore

/-!
# Tight Time–Space Trade-Off Theorems and Concrete Witnesses (Lengauer–Tarjan 1982)

This module packages the flagship unconditional theorems of Thomas Lengauer and Robert E. Tarjan
(*Asymptotically tight bounds on time-space trade-offs in a pebble game*, *J. ACM*
29(4):1087–1130, 1982, `doi:10.1145/322344.322354`), proves the exact separation between simple
chains and bit-reversal DAGs, and certifies concrete finite witnesses by kernel reduction:

1. **Exact Quadratic Bit-Reversal Trade-Off (`lt82_bit_reversal_tight_ts_tradeoff`):**
   - On `bitRevGraph m` (`2 · 2^m` vertices, indegree `≤ 2`), every black-pebble strategy pebbling
     even the single sink `bitRevSink m` satisfies `(2 ^ m) ^ 2 ≤ 32 * pebTime * pebSpace`.
   - Matching constructive upper bound: for every `S ≥ 3`, there exists a valid strategy pebbling
     all `2 ^ m` outputs in space `≤ S` and time `≤ 2^m * (2^m / (S - 2) + 4)` (satisfying
     `pebTime * S ≤ 3 * (2 ^ m) ^ 2 + 4 * 2 ^ m * S`, and `pebTime * S ≤ 7 * (2 ^ m) ^ 2` for
     `3 ≤ S ≤ 2 ^ m`).
2. **Exponential Stacked-Superconcentrator Trade-Off (`lt82_superconcentrator_exp_ts_tradeoff`):**
   - Instantiates `valiantStackedSuperconc r m` using the unconditional linear-size fan-in-2
     superconcentrators `valiantSC m` (`r * (valiantSC m).size ≤ 512 * r * m`), establishing
     `(m / 2) * 2 ^ (r - 1) ≤ pebTime strat` whenever `4 ≤ m`, `1 ≤ r`, and
     `8 * pebSpace strat ≤ m`, contrasted with exact linear time `r * (valiantSC m).size ≤ 512 * r * m`
     in space `≤ 512 * m + 1`.
   - Pairs this with the sharp threshold on `completeBipStackedSuperconc r m`: exact linear time
     `r * (m + m * m)` in space `≤ 2 * m + 2` versus an explicit small-space recursive strategy in
     space `≤ r + 2` (entering the `8 * S ≤ m` regime for `m ≥ 8 * r + 16`).
3. **Chain vs. Bit-Reversal Separation (`lt82_chain_vs_bitrev_separation`):**
   - Constructs an explicit `2`-pebble, linear-time (`pebSpace ≤ 2`, `pebTime = N`,
     `pebTime * pebSpace ≤ 2 * N`) strategy for `chainDAG N` (`indegreeBound = 1`), contrasting
     `T · S ≤ 4 · 2^m` on `chainDAG (2 * 2^m)` against `(2^m)^2 ≤ 32 · T · S` on `bitRevGraph m`.
4. **Concrete Verified Witnesses:**
   - `bitRev3_table`: `(List.range 8).map (bitRev 3) = [0, 4, 2, 6, 1, 5, 3, 7]`.
   - `bitRev3_spread_witness` and `bitRev3_pebbling_witness` on `bitRevGraph 3` (`n = 8`).
   - `stackedSuperconc_two_layer_threshold_witness` (`m = 32, r = 2`) and
     `stackedSuperconc_ten_layer_separation_witness` (`m = 96, r = 10`, where every `≤ 12`-pebble
     strategy needs `≥ 846,526,464` placements while `194` pebbles suffice in `93,120` placements).

## References

- Thomas Lengauer and Robert Endre Tarjan (1982), *Asymptotically tight bounds on time-space
  trade-offs in a pebble game*, Journal of the ACM 29(4), 1087–1130
  (`doi:10.1145/322344.322354`).
- Wolfgang J. Paul and Robert Endre Tarjan (1978), *Time-space trade-offs in a pebble game*,
  Acta Informatica 10(2), 111–115 (`doi:10.1007/bf00289150`).
-/

namespace PNP

namespace LT82TightTimeSpaceTheorem

open PNP.SuperconcentratorGraphCore
open PNP.LT82BlackPebbleTradeoffCore
open PNP.LT82BitReversalAndSuperconcLBCore

/-! ## Section 1: Explicit 2-Pebble Linear-Time Strategy on Chain DAGs -/

/-- Move sequence walking along `chainDAG N` from vertex `0` to `d - 1` (`1 ≤ d ≤ N`), keeping
at most `2` pebbles simultaneously and performing exactly `d` placements. -/
def chainWalkMoves (N : Nat) : (d : Nat) → d ≤ N → List (PebMoveKind N)
  | 0, _ => []
  | d + 1, hd =>
      let cur : Fin N := ⟨d, hd⟩
      if _h0 : d = 0 then [.place cur]
      else chainWalkMoves N d (by omega) ++ [.place cur, .remove ⟨d - 1, by omega⟩]

/-- Exact validity, peak-space (`≤ 2`), placement-count (`= d`), and visited invariant for
`chainWalkMoves`. -/
theorem chainWalkMoves_spec (N : Nat) :
    ∀ (d : Nat) (hd : d ≤ N) (_h1 : 1 ≤ d),
      let ms := chainWalkMoves N d hd
      ValidMoves (chainDAG N) ∅ ms ∧
      execMoves ∅ ms = {⟨d - 1, by omega⟩} ∧
      maxCard ∅ ms ≤ 2 ∧
      countPlaces ms = d ∧
      ∀ v : Fin N, v.val < d → visited ∅ ms v := by
  intro d
  induction d with
  | zero => intro _ h1; omega
  | succ d ih =>
      intro hd _
      unfold chainWalkMoves
      by_cases h0 : d = 0
      · subst h0
        simp only [↓reduceDIte]
        have hsrc : validMove (chainDAG N) ∅ (.place ⟨0, hd⟩) := by
          intro u hu
          simp [chainDAG] at hu
        refine ⟨⟨hsrc, trivial⟩, by simp [execMoves, applyMove], ?_, rfl, ?_⟩
        · simp [maxCard, applyMove]
        · intro v hv
          have hEq : v = ⟨0, hd⟩ := Fin.ext (by dsimp only; omega)
          subst hEq
          exact visited_of_mem_end (by simp [execMoves, applyMove])
      · simp only [h0, ↓reduceDIte]
        obtain ⟨hval_d, hexec_d, hmax_d, hcnt_d, hvis_d⟩ := ih (by omega) (by omega)
        let prev : Fin N := ⟨d - 1, by omega⟩
        let cur : Fin N := ⟨d, hd⟩
        have hpred : validMove (chainDAG N) {prev} (.place cur) := by
          intro u hu
          have hpos : 0 < cur.val := by dsimp only [cur]; omega
          simp only [chainDAG, hpos, ↓reduceDIte, List.mem_singleton] at hu
          subst hu
          exact Finset.mem_singleton_self prev
        have hne : cur ≠ prev := fun h => by
          have hv := congrArg Fin.val h; dsimp only [cur, prev] at hv; omega
        have herase : (insert cur ({prev} : PebCfg N)).erase prev = {cur} := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨h1, rfl | rfl⟩
            · rfl
            · exact absurd rfl h1
          · rintro rfl; exact ⟨hne, Or.inl rfl⟩
        refine ⟨hval_d.append (by rw [hexec_d]; exact ⟨hpred, trivial, trivial⟩), ?_, ?_, ?_, ?_⟩
        · rw [execMoves_append, hexec_d]; exact herase
        · rw [maxCard_append, hexec_d]
          have hms : maxCard ({prev} : PebCfg N) [.place cur, .remove prev] ≤ 2 := by
            simp only [maxCard, applyMove, herase, Finset.card_singleton]
            have hc : (insert cur ({prev} : PebCfg N)).card ≤ 2 :=
              le_trans (Finset.card_insert_le _ _) (by simp)
            omega
          exact max_le hmax_d hms
        · rw [countPlaces_append, hcnt_d]; rfl
        · intro v hv
          rw [visited_append]
          by_cases hvd : v.val < d
          · exact Or.inl (hvis_d v hvd)
          · have hEq : v = cur := Fin.ext (by dsimp only [cur]; omega)
            subst hEq
            right
            rw [hexec_d]
            exact visited_of_mem_end (by
              change cur ∈ (insert cur ({prev} : PebCfg N)).erase prev
              rw [herase]
              exact Finset.mem_singleton_self cur)

/-- **Chain DAG 2-Pebble Linear-Time Upper Bound (`chainDAG_two_pebble_linear_ub`):**
For every `N ≥ 1`, `chainDAG N` (`indegreeBound = 1`) admits a valid black-pebble strategy
pebbling every vertex in `Finset.univ` with `pebSpace ≤ 2`, `pebTime = N`, and
`pebTime * pebSpace ≤ 2 * N`. -/
theorem chainDAG_two_pebble_linear_ub (N : Nat) (hN : 1 ≤ N) :
    ∃ strat : PebStrategy (chainDAG N) Finset.univ,
      pebSpace strat ≤ 2 ∧
      pebTime strat = N ∧
      pebTime strat * pebSpace strat ≤ 2 * N := by
  obtain ⟨hval, _, hmax, hcnt, hvis⟩ := chainWalkMoves_spec N N (le_refl N) hN
  let ms := chainWalkMoves N N (le_refl N)
  have htarg : ∀ w ∈ (Finset.univ : Finset (Fin N)), visited ∅ ms w := fun w _ => hvis w w.isLt
  let strat := validMoves_toPebStrategy ms hval htarg
  have hsp : pebSpace strat ≤ 2 := le_trans (validMoves_toPebStrategy_space_le ms hval htarg) hmax
  have htm : pebTime strat = N := (validMoves_toPebStrategy_time_eq ms hval htarg).trans hcnt
  refine ⟨strat, hsp, htm, ?_⟩
  calc pebTime strat * pebSpace strat
      = N * pebSpace strat := by rw [htm]
    _ ≤ N * 2 := Nat.mul_le_mul_left N hsp
    _ = 2 * N := Nat.mul_comm N 2

/-! ## Section 2: Flagship Unconditional Lengauer–Tarjan (1982) Trade-Off Theorems -/

/-- **Flagship Theorem 1 — Tight `T · S = Θ(n²)` Trade-Off on Bit-Reversal Graphs
(`lt82_bit_reversal_tight_ts_tradeoff`):**
For every `m : Nat` (`n = 2^m`), the explicit `2n`-vertex, indegree-`≤ 2` bit-reversal DAG
`bitRevGraph m` exhibits an asymptotically tight quadratic time–space trade-off:
1. `(bitRevGraph m).indegreeBound = 2`.
2. **Unconditional Lower Bound (sink & all outputs):** Every valid black-pebble strategy pebbling
   even the single sink `bitRevSink m` obeys `(2 ^ m) ^ 2 ≤ 32 * pebTime strat * pebSpace strat`
   (and likewise for any strategy pebbling `bitRevOutputs m`).
3. **Matching Constructive Upper Bound:** For every `S ≥ 3`, there exists a valid strategy pebbling
   all `2^m` outputs with `pebSpace strat ≤ S`, `pebTime strat ≤ 2^m * (2^m / (S - 2) + 4)`,
   `pebTime strat * S ≤ 3 * (2 ^ m) ^ 2 + 4 * 2 ^ m * S`, and whenever `S ≤ 2 ^ m`,
   `pebTime strat * S ≤ 7 * (2 ^ m) ^ 2`. -/
theorem lt82_bit_reversal_tight_ts_tradeoff (m : Nat) :
    (bitRevGraph m).indegreeBound = 2 ∧
    (∀ strat : PebStrategy (bitRevGraph m) {bitRevSink m},
      (2 ^ m) ^ 2 ≤ 32 * pebTime strat * pebSpace strat) ∧
    (∀ strat : PebStrategy (bitRevGraph m) (bitRevOutputs m),
      (2 ^ m) ^ 2 ≤ 32 * pebTime strat * pebSpace strat) ∧
    (∀ S : Nat, 3 ≤ S →
      ∃ strat : PebStrategy (bitRevGraph m) (bitRevOutputs m),
        pebSpace strat ≤ S ∧
        pebTime strat ≤ 2 ^ m * (2 ^ m / (S - 2) + 4) ∧
        pebTime strat * S ≤ 3 * (2 ^ m) ^ 2 + 4 * 2 ^ m * S ∧
        (S ≤ 2 ^ m → pebTime strat * S ≤ 7 * (2 ^ m) ^ 2)) := by
  refine ⟨rfl, fun strat => lt82_bitrev_quadratic_lb m strat,
    fun strat => lt82_bitrev_outputs_quadratic_lb m strat, ?_⟩
  intro S hS
  obtain ⟨strat, hsp, htm, hprod⟩ := lt82_bitrev_quadratic_ub m S hS
  refine ⟨strat, hsp, htm, hprod, fun hSle => ?_⟩
  have h4 : 4 * 2 ^ m * S ≤ 4 * (2 ^ m) ^ 2 := by
    calc 4 * 2 ^ m * S ≤ 4 * 2 ^ m * 2 ^ m := Nat.mul_le_mul_left (4 * 2 ^ m) hSle
      _ = 4 * (2 ^ m) ^ 2 := by ring
  omega

/-- **Flagship Theorem 2 — Unconditional Exponential `2^{Ω(r)}` Blowup and Sharp Space Threshold
on Stacked Superconcentrators (`lt82_superconcentrator_exp_ts_tradeoff`):**
1. **Linear-Size Valiant–Pippenger Stacked Superconcentrators (`valiantStackedSuperconc r m`):**
   For every `m ≥ 4` and `r ≥ 1`, `valiantStackedSuperconc r m` has indegree `≤ 2`, linear total
   size `r * (valiantSC m).size ≤ 512 * r * m`, and exhibits an exponential time–space cliff:
   - Whenever `pebSpace strat < m`,
     `(m - pebSpace strat) * ((m - pebSpace strat) / (pebSpace strat + 1)) ^ (r - 1) ≤ pebTime strat`.
   - Whenever `8 * pebSpace strat ≤ m`, `(m / 2) * 2 ^ (r - 1) ≤ pebTime strat`.
   - Conversely, with space `≤ 512 * m + 1`, exact linear time
     `pebTime strat = r * (valiantSC m).size ≤ 512 * r * m` is achieved.
2. **Explicit Sharp Threshold on `completeBipStackedSuperconc r m`:**
   For every `m ≥ 4` and `r ≥ 1`:
   - Whenever `8 * pebSpace strat ≤ m`, `(m / 2) * 2 ^ (r - 1) ≤ pebTime strat`.
   - With space `≤ 2 * m + 2`, exact linear time `r * (m + m * m)` is achieved.
   - With space `≤ r + 2` (which enters the `8 * S ≤ m` regime for all `m ≥ 8 * r + 16`), an
     explicit recursive strategy pebbles all `m` outputs in time
     `≤ m * (2 * m + 2) * (m + 1) ^ (r - 1)`. -/
theorem lt82_superconcentrator_exp_ts_tradeoff (m r : Nat) (hm : 4 ≤ m) (hr : 1 ≤ r) :
    -- (1) Linear-size `valiantStackedSuperconc r m` (`N ≤ 512 * r * m`, fan-in `≤ 2`):
    (r * (valiantSC m).size ≤ 512 * r * m ∧
      (valiantStackedSuperconc r m).indegreeBound = 2 ∧
      (∀ strat : PebStrategy (valiantStackedSuperconc r m)
          (stackedSuperconcOutputs (valiantSC m) hr),
        pebSpace strat < m →
          (m - pebSpace strat) * ((m - pebSpace strat) / (pebSpace strat + 1)) ^ (r - 1) ≤
            pebTime strat) ∧
      (∀ strat : PebStrategy (valiantStackedSuperconc r m)
          (stackedSuperconcOutputs (valiantSC m) hr),
        8 * pebSpace strat ≤ m → (m / 2) * 2 ^ (r - 1) ≤ pebTime strat) ∧
      (∃ strat : PebStrategy (valiantStackedSuperconc r m)
          (stackedSuperconcOutputs (valiantSC m) hr),
        pebSpace strat ≤ 512 * m + 1 ∧
        pebTime strat = r * (valiantSC m).size ∧
        pebTime strat ≤ 512 * r * m)) ∧
    -- (2) Computable `completeBipStackedSuperconc r m` sharp threshold:
    ((∀ strat : PebStrategy (completeBipStackedSuperconc r m)
          (stackedSuperconcOutputs (completeBipIODAG m) hr),
        8 * pebSpace strat ≤ m → (m / 2) * 2 ^ (r - 1) ≤ pebTime strat) ∧
      (∃ strat : PebStrategy (completeBipStackedSuperconc r m)
          (stackedSuperconcOutputs (completeBipIODAG m) hr),
        pebSpace strat ≤ 2 * m + 2 ∧ pebTime strat = r * (m + m * m)) ∧
      (∃ strat : PebStrategy (completeBipStackedSuperconc r m)
          (stackedSuperconcOutputs (completeBipIODAG m) hr),
        pebSpace strat ≤ r + 2 ∧ pebTime strat ≤ m * (2 * m + 2) * (m + 1) ^ (r - 1))) := by
  have hSC_val := valiantSC_isSuperconcentrator m
  have hSC_cb := completeBipIODAG_isSuperconcentrator m
  obtain ⟨s_lin_val, hsp_val, htm_val⟩ := stackedSuperconc_linear_time_ub (valiantSC m) hr
  have hval_sz := valiantSC_size_le m
  refine ⟨⟨valiantStackedSuperconc_size_le r m, rfl,
    fun strat hs => lt82_superconc_exponential_lb_general hSC_val hr strat hs,
    fun strat hs => lt82_superconc_exponential_lb hSC_val hm hr strat hs,
    ⟨s_lin_val, le_trans hsp_val (by omega), htm_val,
      htm_val.symm ▸ valiantStackedSuperconc_size_le r m⟩⟩,
    ⟨fun strat hs => lt82_superconc_exponential_lb hSC_cb hm hr strat hs,
     stackedCompleteBip_linear_time_ub m r (by omega) hr,
     stackedCompleteBip_small_space_ub m r (by omega) hr⟩⟩

/-- **Flagship Theorem 3 — Exact Chain vs. Bit-Reversal Separation
(`lt82_chain_vs_bitrev_separation`):**
At identical vertex count `2 * 2^m`:
- The length-`2 * 2^m` chain DAG `chainDAG (2 * 2^m)` (`indegreeBound = 1`) is pebbled in space
  `S ≤ 2` and exact time `T = 2 * 2^m`, yielding `T * S ≤ 4 * 2^m` (linear in `n = 2^m`).
- The bit-reversal DAG `bitRevGraph m` (`indegreeBound = 2`) forces `(2^m)^2 ≤ 32 * T * S` for
  every valid pebbling strategy, proving that the bit-reversal cross-edges are strictly responsible
  for the quadratic `Θ(n^2)` time–space blowup. -/
theorem lt82_chain_vs_bitrev_separation (m : Nat) :
    (chainDAG (2 * 2 ^ m)).indegreeBound = 1 ∧
    (∃ strat_c : PebStrategy (chainDAG (2 * 2 ^ m)) Finset.univ,
      pebSpace strat_c ≤ 2 ∧
      pebTime strat_c = 2 * 2 ^ m ∧
      pebTime strat_c * pebSpace strat_c ≤ 4 * 2 ^ m) ∧
    (bitRevGraph m).indegreeBound = 2 ∧
    (∀ strat_b : PebStrategy (bitRevGraph m) {bitRevSink m},
      (2 ^ m) ^ 2 ≤ 32 * pebTime strat_b * pebSpace strat_b) := by
  have hpos : 1 ≤ 2 * 2 ^ m := by have := Nat.two_pow_pos m; omega
  obtain ⟨sc, hsp, htm, hprod⟩ := chainDAG_two_pebble_linear_ub (2 * 2 ^ m) hpos
  refine ⟨rfl, ⟨sc, hsp, htm, by omega⟩, rfl, fun sb => lt82_bitrev_quadratic_lb m sb⟩

/-- **Unified Lengauer–Tarjan (1982) Time–Space Trade-Off Summary (`lt82_general_dag_ts_summary`):**
Unites the bit-reversal `T · S = Θ(n²)` trade-off, the linear-size stacked-superconcentrator
exponential `2^{Ω(r)}` blowup vs. linear-time threshold, and the general fan-in-2 depth-recursive
pebbling upper bound (`pebSpace ≤ dep w + 2`, `pebTime ≤ 2 ^ (dep w + 1)`). -/
theorem lt82_general_dag_ts_summary :
    (∀ m : Nat,
      (∀ strat : PebStrategy (bitRevGraph m) {bitRevSink m},
        (2 ^ m) ^ 2 ≤ 32 * pebTime strat * pebSpace strat) ∧
      (∀ S : Nat, 3 ≤ S →
        ∃ strat : PebStrategy (bitRevGraph m) (bitRevOutputs m),
          pebSpace strat ≤ S ∧ pebTime strat * S ≤ 3 * (2 ^ m) ^ 2 + 4 * 2 ^ m * S)) ∧
    (∀ (m r : Nat), 4 ≤ m → (hr : 1 ≤ r) →
      (∀ strat : PebStrategy (valiantStackedSuperconc r m)
          (stackedSuperconcOutputs (valiantSC m) hr),
        8 * pebSpace strat ≤ m → (m / 2) * 2 ^ (r - 1) ≤ pebTime strat) ∧
      (∃ strat : PebStrategy (valiantStackedSuperconc r m)
          (stackedSuperconcOutputs (valiantSC m) hr),
        pebSpace strat ≤ 512 * m + 1 ∧ pebTime strat ≤ 512 * r * m)) ∧
    (∀ {n : Nat} (G : LTDAG n), G.indegreeBound ≤ 2 →
      ∀ (dep : Fin n → Nat), (∀ v, ∀ u ∈ G.preds v, dep u < dep v) →
      ∀ w : Fin n, ∃ strat : PebStrategy G {w},
        pebSpace strat ≤ dep w + 2 ∧ pebTime strat ≤ 2 ^ (dep w + 1)) := by
  refine ⟨fun m => ?_, fun m r hm hr => ?_, fun G hdeg dep hdep w =>
      lt82_general_depth_recursive_ub G hdeg dep hdep w⟩
  · obtain ⟨_, hlb, _, hub⟩ := lt82_bit_reversal_tight_ts_tradeoff m
    exact ⟨hlb, fun S hS => let ⟨st, h1, _, h3, _⟩ := hub S hS; ⟨st, h1, h3⟩⟩
  · obtain ⟨⟨_, _, _, hlb, ⟨st, hsp, _, htm⟩⟩, _⟩ :=
      lt82_superconcentrator_exp_ts_tradeoff m r hm hr
    exact ⟨hlb, ⟨st, hsp, htm⟩⟩

/-! ## Section 3: Concrete Verified Witnesses (Kernel-Checked) -/

/-- Exact bit-reversal permutation on `m = 3` (`n = 8`): `[0, 4, 2, 6, 1, 5, 3, 7]`. -/
theorem bitRev3_table :
    (List.range 8).map (bitRev 3) = [0, 4, 2, 6, 1, 5, 3, 7] := rfl

/-- Exact involution check for `bitRev 3` on all `8` elements. -/
theorem bitRev3_involution_check :
    (List.range 8).map (fun x => bitRev 3 (bitRev 3 x)) = [0, 1, 2, 3, 4, 5, 6, 7] := rfl

/-- **Concrete Spread Witness on `bitRevGraph 3` (`n = 8, r = 2`):**
Every contiguous `4`-output window `[a, a + 4)` (`a + 4 ≤ 8`) hits every dyadic input pair
`{0, 1}, {2, 3}, {4, 5}, {6, 7}` at a unique output, and any contiguous input interval of length
`< 2` misses at least `2` of the `4` bit-reversed endpoints. -/
theorem bitRev3_spread_witness (a : Nat) (ha : a + 4 ≤ 8) :
    (∀ b < 4, ∃! j : Nat, a ≤ j ∧ j < a + 4 ∧
      b * 2 ≤ bitRev 3 j ∧ bitRev 3 j < (b + 1) * 2) ∧
    (∀ lo len : Nat, len < 2 →
      2 ≤ ((Finset.Ico a (a + 4)).filter
        (fun j => bitRev 3 j ∉ Finset.Ico lo (lo + len))).card) := by
  have h := bitRev_window_spread (r := 2) (m := 3) (a := a) (by omega) (by simpa using ha)
  simpa using h

/-- **Concrete Verified Pebbling Witness on `bitRevGraph 3` (`n = 8`, `16` vertices):**
Certifies both an explicit `S = 4` pebbling strategy (`pebSpace ≤ 4`, `pebTime ≤ 64`,
`pebTime * 4 ≤ 320`) and the unconditional lower bound `64 ≤ 32 * pebTime strat * pebSpace strat`
for every valid strategy on `bitRevGraph 3`. -/
theorem bitRev3_pebbling_witness :
    (List.range 8).map (bitRev 3) = [0, 4, 2, 6, 1, 5, 3, 7] ∧
    (∃ strat : PebStrategy (bitRevGraph 3) (bitRevOutputs 3),
      pebSpace strat ≤ 4 ∧
      pebTime strat ≤ 64 ∧
      pebTime strat * 4 ≤ 320) ∧
    (∀ strat : PebStrategy (bitRevGraph 3) {bitRevSink 3},
      64 ≤ 32 * pebTime strat * pebSpace strat) := by
  obtain ⟨_, hlb, _, hub⟩ := lt82_bit_reversal_tight_ts_tradeoff 3
  obtain ⟨st, hsp, htm, hprod, _⟩ := hub 4 (by omega)
  refine ⟨bitRev3_table, ⟨st, hsp, ?_, ?_⟩, fun s => by simpa using hlb s⟩
  · exact le_trans htm (by decide)
  · exact le_trans hprod (by decide)

/-- **Concrete `2`-Layer Concentrator Threshold Witness (`m = 32, r = 2`):**
On `completeBipStackedSuperconc 2 32` (`2` stacked `32`-superconcentrators):
1. At small space `S ≤ 4 = m / 8`: every valid strategy requires at least `140` placements (exact
   bound) and at least `32` placements (exponential-threshold bound), AND an explicit strategy
   achieving `pebSpace ≤ 4` exists!
2. At space `S ≤ 66 = 2 * 32 + 2`: exact linear time `2112 = 2 * (32 + 32^2)` is achieved. -/
theorem stackedSuperconc_two_layer_threshold_witness :
    (∀ strat : PebStrategy (completeBipStackedSuperconc 2 32)
        (stackedSuperconcOutputs (completeBipIODAG 32) (by omega)),
      pebSpace strat ≤ 4 → 32 ≤ pebTime strat ∧ 140 ≤ pebTime strat) ∧
    (∃ strat_small : PebStrategy (completeBipStackedSuperconc 2 32)
        (stackedSuperconcOutputs (completeBipIODAG 32) (by omega)),
      pebSpace strat_small ≤ 4 ∧ pebTime strat_small ≤ 69696) ∧
    (∃ strat_lin : PebStrategy (completeBipStackedSuperconc 2 32)
        (stackedSuperconcOutputs (completeBipIODAG 32) (by omega)),
      pebSpace strat_lin ≤ 66 ∧ pebTime strat_lin = 2112) := by
  have hSC := completeBipIODAG_isSuperconcentrator 32
  obtain ⟨s_lin, hsp_l, htm_l⟩ := stackedCompleteBip_linear_time_ub 32 2 (by omega) (by omega)
  obtain ⟨s_sm, hsp_s, htm_s⟩ := stackedCompleteBip_small_space_ub 32 2 (by omega) (by omega)
  refine ⟨fun strat hs => ?_, ⟨s_sm, hsp_s, le_trans htm_s (by decide)⟩, ⟨s_lin, hsp_l, htm_l⟩⟩
  dsimp only [completeBipStackedSuperconc] at strat hs
  have h1 := lt82_superconc_exponential_lb hSC (by omega) (by omega) strat (by omega)
  have h2 := lt82_superconc_exponential_lb_general hSC (by omega) strat (by omega)
  have hbase : 5 ≤ (32 - pebSpace strat) / (pebSpace strat + 1) := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos _)]; omega
  have h140 : 140 ≤ (32 - pebSpace strat) * ((32 - pebSpace strat) / (pebSpace strat + 1)) ^ 1 := by
    rw [Nat.pow_one]
    calc 140 = 28 * 5 := by decide
      _ ≤ (32 - pebSpace strat) * ((32 - pebSpace strat) / (pebSpace strat + 1)) :=
          Nat.mul_le_mul (by omega) hbase
  exact ⟨le_trans (by decide) h1, le_trans h140 h2⟩

/-- **Concrete `10`-Layer Exponential Separation Witness (`m = 96, r = 10`):**
On `completeBipStackedSuperconc 10 96`:
- Every strategy using at most `12 = m / 8` pebbles requires at least `846,526,464` placements
  (and at least `24,576` from the base-`2` bound), and an explicit `≤ 12`-pebble strategy exists.
- An explicit `≤ 194`-pebble strategy pebbles all `96` top-layer outputs in exact linear time
  `93,120` — over `9,000×` faster than any `12`-pebble strategy. -/
theorem stackedSuperconc_ten_layer_separation_witness :
    (∀ strat : PebStrategy (completeBipStackedSuperconc 10 96)
        (stackedSuperconcOutputs (completeBipIODAG 96) (by omega)),
      pebSpace strat ≤ 12 → 24576 ≤ pebTime strat ∧ 846526464 ≤ pebTime strat) ∧
    (∃ strat_small : PebStrategy (completeBipStackedSuperconc 10 96)
        (stackedSuperconcOutputs (completeBipIODAG 96) (by omega)),
      pebSpace strat_small ≤ 12) ∧
    (∃ strat_lin : PebStrategy (completeBipStackedSuperconc 10 96)
        (stackedSuperconcOutputs (completeBipIODAG 96) (by omega)),
      pebSpace strat_lin ≤ 194 ∧ pebTime strat_lin = 93120) := by
  have hSC := completeBipIODAG_isSuperconcentrator 96
  obtain ⟨s_lin, hsp_l, htm_l⟩ := stackedCompleteBip_linear_time_ub 96 10 (by omega) (by omega)
  obtain ⟨s_sm, hsp_s, _⟩ := stackedCompleteBip_small_space_ub 96 10 (by omega) (by omega)
  refine ⟨fun strat hs => ?_, ⟨s_sm, hsp_s⟩, ⟨s_lin, hsp_l, htm_l⟩⟩
  dsimp only [completeBipStackedSuperconc] at strat hs
  have h1 := lt82_superconc_exponential_lb hSC (by omega) (by omega) strat (by omega)
  have h2 := lt82_superconc_exponential_lb_general hSC (by omega) strat (by omega)
  have hbase : 6 ≤ (96 - pebSpace strat) / (pebSpace strat + 1) := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos _)]; omega
  have hpow : 6 ^ 9 ≤ ((96 - pebSpace strat) / (pebSpace strat + 1)) ^ 9 :=
    Nat.pow_le_pow_left hbase 9
  have hbig : 846526464 ≤ (96 - pebSpace strat) * ((96 - pebSpace strat) / (pebSpace strat + 1)) ^ 9 := by
    calc 846526464 = 84 * 6 ^ 9 := by decide
      _ ≤ (96 - pebSpace strat) * ((96 - pebSpace strat) / (pebSpace strat + 1)) ^ 9 :=
          Nat.mul_le_mul (by omega) hpow
  exact ⟨le_trans (by decide) h1, le_trans hbig h2⟩

end LT82TightTimeSpaceTheorem

end PNP
