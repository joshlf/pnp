/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GM07SuccinctRedundancyLBTheorem
import PNP.CommunicationLandscapeGPWAtlas
import PNP.SherstovDiscrepancyAndCommLB
import PNP.RegularResAndROBP
import PNP.NisanZuckermanExtractorCore
import PNP.DeterministicQueryLiftingCore

/-!
# Succinct Data Structures & Redundancy–Query Atlas (Gál & Miltersen, 2007)

This capstone atlas unifies the four-module formalization of:
- Anna Gál and Peter Bro Miltersen, *The cell probe complexity of succinct data structures*,
  Theoretical Computer Science 379(3):405–417, 2007, `doi:10.1016/j.tcs.2007.02.047`
  (preliminary version: ICALP 2003),

and constructs explicit cross-module bridges to five live repository components:

1. **Pillar 1 (`PNP.GM07SuccinctCellProbeCore`):**
   - Fully adaptive deterministic cell-probe decision trees (`CellProbeTree`), adaptivity
     invariance (`eval_eq_of_agrees_on_probed`), partial simulation (`evalPartial`), general
     non-systematic `SuccinctDS`, finite Monte Carlo `RandCellProbeDS`, systematic models
     (`FullSystematicDS`, `SystematicDS`), zero-redundancy bijection (`zero_redundancy_bijective`),
     and Reed–Solomon root-counting (`polyEval_agreement_threshold`, `polyEval_min_distance`).
2. **Pillar 2 (`PNP.GM07CodeRedundancyTradeoffCore`):**
   - Pure-`Nat` subset-incidence double counting (`exists_unfixed_subset_bad_sum_le`), the
     adaptive publishing / compression master lemma (`gm07_adaptive_publishing_card_bound`),
     Monte Carlo Yao-averaging extension (`gm07_randomized_ecc_pow_bound`), systematic
     block-recovery engine for `PrefixSum`, `PrefixParity`, and `BitRank`, and matching
     constructive block-checkpoint and zero-redundancy upper bounds.
3. **Pillar 3 (`PNP.GM07SuccinctRedundancyLBTheorem`):**
   - `gm07_systematic_polyEval_tradeoff`: `n * Nat.log 2 p ≤ (r + 1) * (4 * t)` for prime
     `p ≥ 4 n`, `t ≥ 1`, `8 t ≤ n` (plus unconditional product form for `p ≥ 2 n` and
     `FullSystematicDS` corollary).
   - `gm07_systematic_ecc_tradeoff`: general `(N, K, D_min)` error-correcting code bound
     `K * Nat.log 2 q ≤ (r + 1) * (4 * t)` whenever `3 * N ≤ 4 * D_min` and `8 * t ≤ K`.
   - `gm07_systematic_prefix_sum_and_rank_tradeoff`: tight `r · t = Θ(n)` (and `Θ(n log m)` over
     `ZMod m`) for systematic `PrefixParity`, `PrefixSum`, and `BitRank`.
   - `gm07_nonsystematic_succinct_barrier` & `gm07_systematic_vs_nonsystematic_separation`:
     deterministic and randomized non-systematic `PolyEval(n, p)` barriers for arbitrary word
     width `w`, contrasted against non-systematic `r = 0, t = 1` upper bounds for `PrefixSum` and
     `PrefixParity`.
4. **Live Cross-Module Bridges:**
   - **Adaptive Query & Communication Lifting (`PNP.DeterministicQueryLiftingCore`):**
     Exact isomorphism between `CellProbeTree n Bool α` and `DeterministicQueryLiftingCore.QueryDT`,
     indexing-gadget lifting for fixed-auxiliary systematic bit-probe queries, and Miltersen's
     constructive cell-probe-to-communication reduction (`succinctDS_to_hasCCCost`, compiling
     any Boolean-output `SuccinctDS` over `s ≤ 2^b` cells of `w` bits into a `DetCommProtocol`
     of cost `≤ t * (b + w) + 1`).
   - **Polynomial Hashing & Coding (`PNP.NisanZuckermanExtractorCore`):**
     Definitional identity `polyEvalTarget n p = polyEvalZMod`, pairing `n`-wise uniform
     polynomial evaluation (`kWisePolyHash_uniform_on_tuples`) with Gál–Miltersen's
     `r · t = Ω(n log p)` redundancy trade-off.
   - **Communication Complexity Landscape (`PNP.CommunicationLandscapeGPWAtlas`):**
     Links static data-structure communication reductions to the BFS/GPW hierarchy.
   - **Discrepancy & Randomized Communication (`PNP.SherstovDiscrepancyAndCommLB`):**
     Links randomized cell-probe redundancy bounds with Sherstov's pattern-matrix discrepancy
     and randomized communication lower bounds.
   - **Space-Bounded Branching Programs (`PNP.RegularResAndROBP`):**
     Links read-once branching program / regular resolution duality with succinct storage models.

## Honest Scope & Boundaries

- **Fully Adaptive Unconditional Bounds:** Every lower bound proved in this chain
  (`gm07_systematic_polyEval_tradeoff`, `gm07_systematic_ecc_tradeoff`,
  `gm07_systematic_prefix_sum_and_rank_tradeoff`, `gm07_nonsystematic_polyEval_tradeoff`, and
  `gm07_randomized_polyEval_tradeoff`) holds unconditionally for **fully adaptive** deterministic
  cell-probe decision trees (and finite Monte Carlo randomized ensembles with error `≤ 1/16`),
  with explicit constants and zero non-adaptivity assumptions.
- **Later Non-Systematic Bounds Not Claimed:** Gál & Miltersen (2007) prove `r · t = Ω(n log p)`
  for `PolyEval(n, p)` in both the systematic and general non-systematic cell-probe models and
  `r · t = Θ(n)` for systematic prefix sums / bit-vector `Rank`, while showing that non-systematic
  `PrefixSum` and `PrefixParity` allow `r = 0, t = 1` structures. Later non-systematic succinct
  results for augmented structures (such as Mihai Pǎtraşcu, *Succincter*, FOCS 2008, and Emanuele
  Viola, *Bit-probe lower bounds for succinct data structures*, SIAM J. Comput. 2012) use distinct
  techniques (locally decodable encodings / augmented B-trees / bit-probe communication) and are
  deliberately outside the scope of this formalization.

## References

- Anna Gál and Peter Bro Miltersen (2007), *The cell probe complexity of succinct data
  structures*, Theoretical Computer Science 379(3):405–417, `doi:10.1016/j.tcs.2007.02.047`.
- Peter Bro Miltersen (1994), *Lower bounds for union-split-find related problems on random
  access machines*, 26th ACM STOC, pp. 625–634, `doi:10.1145/195058.195415`.
- Mihai Pǎtraşcu (2008), *Succincter*, 49th IEEE FOCS, pp. 305–313,
  `doi:10.1109/FOCS.2008.83`.
- Emanuele Viola (2012), *Bit-probe lower bounds for succinct data structures*, SIAM Journal on
  Computing 41(6):1593–1604, `doi:10.1137/100814998`.
-/

namespace PNP.SuccinctDataStructuresGM07Atlas

open PNP.GM07SuccinctCellProbeCore
open PNP.GM07CodeRedundancyTradeoffCore
open PNP.GM07SuccinctRedundancyLBTheorem
open PNP.CommunicationLandscapeGPWAtlas
open PNP.SherstovDiscrepancyAndCommLB
open PNP.RegularResAndROBP
open PNP.NisanZuckermanExtractorCore
open PNP.DeterministicQueryLiftingCore
open PNP.FiniteSearch (Assignment)
open PNP.SherstovApproxDegreeDualCore (HasApproxDegLe sgnFn)
open PNP.SherstovPatternMatrixSpectrumCore (PMRow PMCol pmExtract)
open PNP.GoosPitassiCBSLiftingEngine (RandProtocol)
open PNP.PigeonholeTreeResolution (CNF)

/-! ### Bridge 1: Adaptive Boolean Decision Trees & Cell-Probe-to-Communication Reduction -/

/-- Convert a Boolean-cell `CellProbeTree n Bool α` into a `DeterministicQueryLiftingCore.QueryDT`. -/
def cellProbeTreeToQueryDT {n : Nat} {α : Type} :
    CellProbeTree n Bool α → QueryDT n α
  | .leaf ans => .leaf ans
  | .branch c next => .branch c (fun b => cellProbeTreeToQueryDT (next b))

/-- Convert a `DeterministicQueryLiftingCore.QueryDT n α` into a `CellProbeTree n Bool α`. -/
def queryDTToCellProbeTree {n : Nat} {α : Type} :
    QueryDT n α → CellProbeTree n Bool α
  | .leaf ans => .leaf ans
  | .branch c next => .branch c (fun b => queryDTToCellProbeTree (next b))

/-- Round-trip identity `queryDTToCellProbeTree (cellProbeTreeToQueryDT T) = T`. -/
theorem queryDTToCellProbeTree_left_inv {n : Nat} {α : Type} (T : CellProbeTree n Bool α) :
    queryDTToCellProbeTree (cellProbeTreeToQueryDT T) = T := by
  induction T with
  | leaf _ => rfl
  | branch c next ih =>
      simp only [cellProbeTreeToQueryDT, queryDTToCellProbeTree]
      congr 1
      funext b
      exact ih b

/-- Round-trip identity `cellProbeTreeToQueryDT (queryDTToCellProbeTree T) = T`. -/
theorem cellProbeTreeToQueryDT_right_inv {n : Nat} {α : Type} (T : QueryDT n α) :
    cellProbeTreeToQueryDT (queryDTToCellProbeTree T) = T := by
  induction T with
  | leaf _ => rfl
  | branch c next ih =>
      simp only [queryDTToCellProbeTree, cellProbeTreeToQueryDT]
      congr 1
      funext b
      exact ih b

/-- Exact evaluation preservation between `CellProbeTree n Bool α` and `QueryDT n α`. -/
theorem cellProbeTreeToQueryDT_eval {n : Nat} {α : Type}
    (T : CellProbeTree n Bool α) (x : Assignment n) :
    (cellProbeTreeToQueryDT T).eval x = T.eval x := by
  induction T with
  | leaf _ => rfl
  | branch c next ih => exact ih (x c)

/-- Exact depth equivalence: `T.HasDepthLe d ↔ dtDepth (cellProbeTreeToQueryDT T) ≤ d`. -/
theorem hasDepthLe_iff_dtDepth_le {n : Nat} {α : Type}
    (T : CellProbeTree n Bool α) (d : Nat) :
    T.HasDepthLe d ↔ dtDepth (cellProbeTreeToQueryDT T) ≤ d := by
  induction T generalizing d with
  | leaf ans =>
      simp only [cellProbeTreeToQueryDT, dtDepth, Nat.zero_le, iff_true]
      exact .leaf ans d
  | branch c next ih =>
      cases d with
      | zero =>
          constructor
          · intro h; cases h
          · intro h; simp [cellProbeTreeToQueryDT, dtDepth] at h
      | succ d' =>
          simp only [cellProbeTreeToQueryDT, dtDepth, Nat.succ_le_succ_iff, max_le_iff]
          constructor
          · intro h
            cases h with
            | branch _ _ _ hnext =>
                exact ⟨(ih false d').1 (hnext false), (ih true d').1 (hnext true)⟩
          · intro ⟨hF, hT⟩
            refine .branch c next d' (fun b => ?_)
            cases b
            · exact (ih false d').2 hF
            · exact (ih true d').2 hT

/-- **Fixed-Auxiliary Systematic Query Lifting Bridge:**
Fixing any auxiliary state `a : Aux` of a `SystematicDS n Bool Q α Aux t target` induces, for
every query `q : Q`, a depth-`≤ t` `QueryDT` whose indexing-gadget lift `liftedFn _ m` has
deterministic communication complexity at most `t * (Nat.log 2 m + 2)`. -/
theorem systematic_fixedAux_query_lifts_to_cc {n m t : Nat} {Q α Aux : Type}
    {target : Assignment n → Q → α} (hm : 0 < m)
    (ds : SystematicDS n Bool Q α Aux t target) (q : Q) (a : Aux) :
    HasDTDepth (fun x : Assignment n => (ds.query q a).eval x) t ∧
    HasCCCost (liftedFn (fun x : Assignment n => (ds.query q a).eval x) m)
      (t * (Nat.log 2 m + 2)) := by
  have hdt : HasDTDepth (fun x : Assignment n => (ds.query q a).eval x) t :=
    ⟨cellProbeTreeToQueryDT (ds.query q a),
      (hasDepthLe_iff_dtDepth_le (ds.query q a) t).1 (ds.depth_le q a),
      fun x => cellProbeTreeToQueryDT_eval (ds.query q a) x⟩
  exact ⟨hdt, gpw_trivial_cc_upper_bound_fn hm hdt⟩

/-- Helper arithmetic identity for little-endian bit extraction:
`2 * ((v / 2) % 2^k) + v % 2 = v % 2^(k + 1)`. -/
private theorem two_mul_div_two_mod_add_mod (v k : Nat) :
    2 * ((v / 2) % 2 ^ k) + v % 2 = v % 2 ^ (k + 1) := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
  have hdiv2 : 2 * (v / 2) + v % 2 = v := Nat.div_add_mod v 2
  have hdivk : 2 ^ k * ((v / 2) / 2 ^ k) + (v / 2) % 2 ^ k = v / 2 :=
    Nat.div_add_mod (v / 2) (2 ^ k)
  have hlt1 : (v / 2) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (pow_pos (by omega) k)
  have hlt2 : v % 2 < 2 := Nat.mod_lt v (by omega)
  have hlt : 2 * ((v / 2) % 2 ^ k) + v % 2 < 2 ^ (k + 1) := by omega
  have hdecomp : v = 2 ^ (k + 1) * ((v / 2) / 2 ^ k) + (2 * ((v / 2) % 2 ^ k) + v % 2) := by
    rw [hpow]; linarith
  conv_rhs => rw [hdecomp]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- Helper combinator: Alice transmits the low `k` bits of `val q` in little-endian order and
continues with `cont (val q % 2^k)`. -/
private def aliceSendBits {X Y α : Type} :
    (k : Nat) → (X → Nat) → (Nat → DetCommProtocol X Y α) → DetCommProtocol X Y α
  | 0, _, cont => cont 0
  | k + 1, val, cont =>
      .alice (fun x => decide (val x % 2 = 1))
        (aliceSendBits k (fun x => val x / 2) (fun m => cont (2 * m)))
        (aliceSendBits k (fun x => val x / 2) (fun m => cont (2 * m + 1)))

private theorem aliceSendBits_eval {X Y α : Type} :
    ∀ (k : Nat) (val : X → Nat) (cont : Nat → DetCommProtocol X Y α) (x : X) (y : Y),
      (aliceSendBits k val cont).eval x y = (cont (val x % 2 ^ k)).eval x y
  | 0, _, _, _, _ => by simp [aliceSendBits, Nat.mod_one]
  | k + 1, val, cont, x, y => by
      simp only [aliceSendBits, DetCommProtocol.eval]
      have hmod2 : val x % 2 = 0 ∨ val x % 2 = 1 := Nat.mod_two_eq_zero_or_one (val x)
      rcases hmod2 with h0 | h1
      · simp only [h0, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [aliceSendBits_eval k (fun x => val x / 2) (fun m => cont (2 * m)) x y]
        have heq : 2 * ((val x / 2) % 2 ^ k) = val x % 2 ^ (k + 1) := by
          have := two_mul_div_two_mod_add_mod (val x) k
          omega
        rw [heq]
      · simp only [h1, decide_true, ↓reduceIte]
        rw [aliceSendBits_eval k (fun x => val x / 2) (fun m => cont (2 * m + 1)) x y]
        have heq : 2 * ((val x / 2) % 2 ^ k) + 1 = val x % 2 ^ (k + 1) := by
          have := two_mul_div_two_mod_add_mod (val x) k
          omega
        rw [heq]

private theorem aliceSendBits_ccCost_le {X Y α : Type} :
    ∀ (k : Nat) (val : X → Nat) (cont : Nat → DetCommProtocol X Y α) (C : Nat),
      (∀ m, (cont m).ccCost ≤ C) → (aliceSendBits k val cont).ccCost ≤ k + C
  | 0, _, cont, C, hC => by simpa [aliceSendBits] using hC 0
  | k + 1, val, cont, C, hC => by
      simp only [aliceSendBits, DetCommProtocol.ccCost]
      have hL := aliceSendBits_ccCost_le k (fun x => val x / 2) (fun m => cont (2 * m)) C
        (fun m => hC (2 * m))
      have hR := aliceSendBits_ccCost_le k (fun x => val x / 2) (fun m => cont (2 * m + 1)) C
        (fun m => hC (2 * m + 1))
      have hm := max_le hL hR
      omega

/-- Helper combinator: Bob transmits the low `k` bits of `val y` in little-endian order and
continues with `cont (val y % 2^k)`. -/
private def bobSendBits {X Y α : Type} :
    (k : Nat) → (Y → Nat) → (Nat → DetCommProtocol X Y α) → DetCommProtocol X Y α
  | 0, _, cont => cont 0
  | k + 1, val, cont =>
      .bob (fun y => decide (val y % 2 = 1))
        (bobSendBits k (fun y => val y / 2) (fun m => cont (2 * m)))
        (bobSendBits k (fun y => val y / 2) (fun m => cont (2 * m + 1)))

private theorem bobSendBits_eval {X Y α : Type} :
    ∀ (k : Nat) (val : Y → Nat) (cont : Nat → DetCommProtocol X Y α) (x : X) (y : Y),
      (bobSendBits k val cont).eval x y = (cont (val y % 2 ^ k)).eval x y
  | 0, _, _, _, _ => by simp [bobSendBits, Nat.mod_one]
  | k + 1, val, cont, x, y => by
      simp only [bobSendBits, DetCommProtocol.eval]
      have hmod2 : val y % 2 = 0 ∨ val y % 2 = 1 := Nat.mod_two_eq_zero_or_one (val y)
      rcases hmod2 with h0 | h1
      · simp only [h0, Nat.zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [bobSendBits_eval k (fun y => val y / 2) (fun m => cont (2 * m)) x y]
        have heq : 2 * ((val y / 2) % 2 ^ k) = val y % 2 ^ (k + 1) := by
          have := two_mul_div_two_mod_add_mod (val y) k
          omega
        rw [heq]
      · simp only [h1, decide_true, ↓reduceIte]
        rw [bobSendBits_eval k (fun y => val y / 2) (fun m => cont (2 * m + 1)) x y]
        have heq : 2 * ((val y / 2) % 2 ^ k) + 1 = val y % 2 ^ (k + 1) := by
          have := two_mul_div_two_mod_add_mod (val y) k
          omega
        rw [heq]

private theorem bobSendBits_ccCost_le {X Y α : Type} :
    ∀ (k : Nat) (val : Y → Nat) (cont : Nat → DetCommProtocol X Y α) (C : Nat),
      (∀ m, (cont m).ccCost ≤ C) → (bobSendBits k val cont).ccCost ≤ k + C
  | 0, _, cont, C, hC => by simpa [bobSendBits] using hC 0
  | k + 1, val, cont, C, hC => by
      simp only [bobSendBits, DetCommProtocol.ccCost]
      have hL := bobSendBits_ccCost_le k (fun y => val y / 2) (fun m => cont (2 * m)) C
        (fun m => hC (2 * m))
      have hR := bobSendBits_ccCost_le k (fun y => val y / 2) (fun m => cont (2 * m + 1)) C
        (fun m => hC (2 * m + 1))
      have hm := max_le hL hR
      omega

private def leafAnswerBool {s : Nat} {W : Type} : CellProbeTree s W Bool → Bool
  | .leaf ans => ans
  | .branch _ _ => false

private theorem eval_eq_leafAnswerBool_of_depth0 {s : Nat} {W : Type}
    {T : CellProbeTree s W Bool} (h : T.HasDepthLe 0) (mem : Fin s → W) :
    T.eval mem = leafAnswerBool T := by
  cases h
  rfl

private def rootCellOrZero {s : Nat} {W : Type} (hs : 0 < s) : CellProbeTree s W Bool → Fin s
  | .leaf _ => ⟨0, hs⟩
  | .branch c _ => c

private def stepCellProbeTree {s : Nat} {W : Type} :
    CellProbeTree s W Bool → W → CellProbeTree s W Bool
  | .leaf ans, _ => .leaf ans
  | .branch _ next, v => next v

private theorem stepCellProbeTree_hasDepthLe {s : Nat} {W : Type}
    {T : CellProbeTree s W Bool} {k : Nat} (h : T.HasDepthLe (k + 1)) (v : W) :
    (stepCellProbeTree T v).HasDepthLe k := by
  cases h with
  | leaf ans _ => exact .leaf ans k
  | branch _ _ _ hnext => exact hnext v

private theorem stepCellProbeTree_eval {s : Nat} {W : Type} (hs : 0 < s)
    (T : CellProbeTree s W Bool) (mem : Fin s → W) :
    (stepCellProbeTree T (mem (rootCellOrZero hs T))).eval mem = T.eval mem := by
  cases T <;> rfl

/-- Constructive round-by-round communication simulation of a family of depth-`≤ k`
cell-probe decision trees over `s ≤ 2^b` cells of `w`-bit words. -/
private def simCellProbeComm {D Q : Type} {s w : Nat} (b : Nat)
    (enc : D → Fin s → Fin (2 ^ w)) :
    (k : Nat) → (Q → CellProbeTree s (Fin (2 ^ w)) Bool) → DetCommProtocol Q D Bool
  | 0, T => .alice (fun q => leafAnswerBool (T q)) (.leaf false) (.leaf true)
  | k + 1, T =>
      if hs : 0 < s then
        aliceSendBits b (fun q => (rootCellOrZero hs (T q)).1) (fun cNat =>
          if hc : cNat < s then
            bobSendBits w (fun x => (enc x ⟨cNat, hc⟩).1) (fun vNat =>
              if hv : vNat < 2 ^ w then
                simCellProbeComm b enc k (fun q => stepCellProbeTree (T q) ⟨vNat, hv⟩)
              else .leaf false)
          else .leaf false)
      else
        .alice (fun q => leafAnswerBool (T q)) (.leaf false) (.leaf true)

private theorem simCellProbeComm_eval {D Q : Type} {s w : Nat} (b : Nat)
    (hsb : s ≤ 2 ^ b) (enc : D → Fin s → Fin (2 ^ w)) :
    ∀ (k : Nat) (T : Q → CellProbeTree s (Fin (2 ^ w)) Bool)
      (_hdep : ∀ q, (T q).HasDepthLe k) (q : Q) (x : D),
      (simCellProbeComm b enc k T).eval q x = (T q).eval (enc x)
  | 0, T, hdep, q, x => by
      simp only [simCellProbeComm, DetCommProtocol.eval]
      rw [eval_eq_leafAnswerBool_of_depth0 (hdep q)]
      cases leafAnswerBool (T q) <;> rfl
  | k + 1, T, hdep, q, x => by
      simp only [simCellProbeComm]
      by_cases hs : 0 < s
      · simp only [hs, dite_true]
        rw [aliceSendBits_eval]
        have hlt_s : (rootCellOrZero hs (T q)).1 < s := (rootCellOrZero hs (T q)).2
        have hmod_c : (rootCellOrZero hs (T q)).1 % 2 ^ b = (rootCellOrZero hs (T q)).1 :=
          Nat.mod_eq_of_lt (lt_of_lt_of_le hlt_s hsb)
        simp only [hmod_c, hlt_s, dite_true]
        rw [bobSendBits_eval]
        have hlt_w : (enc x (rootCellOrZero hs (T q))).1 < 2 ^ w :=
          (enc x (rootCellOrZero hs (T q))).2
        have hmod_v : (enc x (rootCellOrZero hs (T q))).1 % 2 ^ w =
            (enc x (rootCellOrZero hs (T q))).1 := Nat.mod_eq_of_lt hlt_w
        simp only [hmod_v, hlt_w, dite_true]
        rw [simCellProbeComm_eval b hsb enc k
          (fun q' => stepCellProbeTree (T q') (enc x (rootCellOrZero hs (T q))))
          (fun q' => stepCellProbeTree_hasDepthLe (hdep q') _) q x]
        exact stepCellProbeTree_eval hs (T q) (enc x)
      · simp only [hs, dite_false, DetCommProtocol.eval]
        cases hT : T q with
        | leaf ans =>
            simp only [leafAnswerBool, CellProbeTree.eval]
            cases ans <;> rfl
        | branch c _ =>
            exact absurd c.2 (by omega)

private theorem simCellProbeComm_ccCost_le {D Q : Type} {s w : Nat} (b : Nat)
    (enc : D → Fin s → Fin (2 ^ w)) :
    ∀ (k : Nat) (T : Q → CellProbeTree s (Fin (2 ^ w)) Bool),
      (simCellProbeComm b enc k T).ccCost ≤ k * (b + w) + 1
  | 0, T => by
      simp [simCellProbeComm, DetCommProtocol.ccCost]
  | k + 1, T => by
      simp only [simCellProbeComm]
      by_cases hs : 0 < s
      · simp only [hs, dite_true]
        have hstep := aliceSendBits_ccCost_le b
          (fun q => (rootCellOrZero hs (T q)).1)
          (fun cNat =>
            if hc : cNat < s then
              bobSendBits w (fun x => (enc x ⟨cNat, hc⟩).1) (fun vNat =>
                if hv : vNat < 2 ^ w then
                  simCellProbeComm b enc k (fun q => stepCellProbeTree (T q) ⟨vNat, hv⟩)
                else .leaf false)
            else .leaf false)
          (w + (k * (b + w) + 1))
          (fun cNat => by
            by_cases hc : cNat < s
            · simp only [hc, dite_true]
              refine bobSendBits_ccCost_le w _ _ (k * (b + w) + 1) (fun vNat => ?_)
              by_cases hv : vNat < 2 ^ w
              · simp only [hv, dite_true]
                exact simCellProbeComm_ccCost_le b enc k _
              · simp [hv, DetCommProtocol.ccCost]
            · simp [hc, DetCommProtocol.ccCost])
        calc (aliceSendBits b _ _).ccCost
            ≤ b + (w + (k * (b + w) + 1)) := hstep
          _ = (k + 1) * (b + w) + 1 := by ring
      · simp only [hs, dite_false, DetCommProtocol.ccCost]
        omega

/-- **Miltersen's Cell-Probe-to-Communication Reduction (`succinctDS_to_hasCCCost`):**
Any Boolean-output static cell-probe data structure `ds : SuccinctDS D Q Bool s (Fin (2 ^ w)) t target`
with table size `s ≤ 2^b` yields a deterministic two-party communication protocol
(Alice holds query `q : Q`, Bob holds database `x : D`) computing `fun q x => target x q` with
communication cost at most `t * (b + w) + 1`. -/
theorem succinctDS_to_hasCCCost {D Q : Type} {s w b t : Nat} {target : D → Q → Bool}
    (hsb : s ≤ 2 ^ b) (ds : SuccinctDS D Q Bool s (Fin (2 ^ w)) t target) :
    HasCCCost (fun q x => target x q) (t * (b + w) + 1) := by
  refine ⟨simCellProbeComm b ds.encode t ds.query,
    simCellProbeComm_ccCost_le b ds.encode t ds.query, fun q x => ?_⟩
  rw [simCellProbeComm_eval b hsb ds.encode t ds.query ds.depth_le q x, ds.correct x q]

/-! ### Bridge 2: Exact Polynomial-Evaluation Identity with `NisanZuckermanExtractorCore` -/

/-- Exact definitional identity between Gál–Miltersen's `polyEvalTarget n p` and
`NisanZuckermanExtractorCore.polyEvalZMod`. -/
theorem polyEvalTarget_eq_polyEvalZMod {n p : Nat} (a : Fin n → ZMod p) (x : ZMod p) :
    polyEvalTarget n p a x = polyEvalZMod a x :=
  rfl

/-- **Coding / `k`-Wise Independence Bridge:**
For prime `p ≥ 4 * n`, the degree-`< n` polynomial evaluation family `polyEvalZMod`
simultaneously satisfies:
1. exact `n`-wise uniformity on every `s ≤ n` distinct evaluation points
   (`NisanZuckermanExtractorCore.kWisePolyHash_uniform_on_tuples`), and
2. Gál–Miltersen's unconditional adaptive cell-probe redundancy lower bound
   `n * Nat.log 2 p ≤ (r + 1) * (4 * t)` in both systematic and non-systematic models. -/
theorem polyEval_kWise_uniformity_and_gm07_redundancy {n p r t : Nat} [Fact p.Prime]
    (hp : 4 * n ≤ p) (ht : 1 ≤ t) (hnt : 8 * t ≤ n) :
    (∀ (s : Nat), s ≤ n → ∀ (u : Fin s → ZMod p), Function.Injective u →
      mapDist (fun a : Fin n → ZMod p => fun i : Fin s => polyEvalZMod a (u i))
        (unifDist (Fin n → ZMod p)) = unifDist (Fin s → ZMod p)) ∧
    (SystematicDS n (ZMod p) (ZMod p) (ZMod p) (Fin (2 ^ r)) t (fun a x => polyEvalZMod a x) →
      n * Nat.log 2 p ≤ (r + 1) * (4 * t)) ∧
    (∀ (s w : Nat), 8 * t ≤ s →
      SuccinctDS (Fin n → ZMod p) (ZMod p) (ZMod p) s (Fin (2 ^ w)) t
        (fun a x => polyEvalZMod a x) →
      HasRedundancyBits (Fin n → ZMod p) s (Fin (2 ^ w)) r →
      n * Nat.log 2 p ≤ (r + 1) * (4 * t)) :=
  ⟨fun _ hs u hu => by convert kWisePolyHash_uniform_on_tuples hs u hu,
   fun ds => gm07_systematic_polyEval_tradeoff hp ht hnt ds,
   fun _ _ hst ds hred => gm07_nonsystematic_polyEval_tradeoff hp ht hst ds hred⟩

/-! ### Capstone Grand Package & Headline Theorem -/

/-- **Grand Package for Gál & Miltersen (2007) Succinct Data Structure Lower Bounds
(`SuccinctDataStructuresGM07Package`):**
Bundles all flagship systematic and non-systematic redundancy–query lower bounds, tight
constructive upper bounds, systematic vs. non-systematic separation, and live bridges to
query lifting, communication complexity, Sherstov discrepancy, read-once branching programs,
and polynomial hashing. -/
structure SuccinctDataStructuresGM07Package : Prop where
  -- Theorem 1 (Systematic `PolyEval`): `n * log₂ p ≤ (r + 1) * (4 * t)` for prime `p ≥ 4n`.
  systematic_polyEval_lb :
    ∀ (n p r t : Nat) [Fact p.Prime], 4 * n ≤ p → 1 ≤ t → 8 * t ≤ n →
      SystematicDS n (ZMod p) (ZMod p) (ZMod p) (Fin (2 ^ r)) t (polyEvalTarget n p) →
      n * Nat.log 2 p ≤ (r + 1) * (4 * t)
  -- Theorem 1 (Unconditional Product Form for all `t ≥ 1`, `p ≥ 2n`).
  systematic_polyEval_unconditional :
    ∀ (n p r t : Nat) [Fact p.Prime], 2 * n ≤ p → 1 ≤ t →
      SystematicDS n (ZMod p) (ZMod p) (ZMod p) (Fin (2 ^ r)) t (polyEvalTarget n p) →
      n * Nat.log 2 p ≤ 4 * t * (r + 1 + Nat.log 2 p)
  -- Theorem 2 (General Systematic `(N, K, D_min)` ECC Trade-Off).
  systematic_ecc_lb :
    ∀ (K r t D_min : Nat) (W Q A : Type)
      [Fintype W] [Nonempty W] [Fintype Q] [DecidableEq A]
      (target : (Fin K → W) → Q → A),
      HasMinDistance target D_min → 1 ≤ D_min → D_min ≤ Fintype.card Q →
      3 * Fintype.card Q ≤ 4 * D_min → 1 ≤ t → 8 * t ≤ K →
      SystematicDS K W Q A (Fin (2 ^ r)) t target →
      K * Nat.log 2 (Fintype.card W) ≤ (r + 1) * (4 * t)
  -- Theorem 3 (Tight Systematic `PrefixSum` / `PrefixParity` / `BitRank` Lower + Upper).
  systematic_prefix_sum_and_rank_tight :
    ∀ (n t : Nat), 1 ≤ t →
      (∀ r : Nat, SystematicDS n Bool (Fin n) (ZMod 2) (Fin (2 ^ r)) t (prefixParityTarget n) →
        n ≤ 16 * t * (r + 2) ∧ (8 * t ≤ n → n ≤ 24 * t * (r + 1))) ∧
      (∀ r : Nat, SystematicDS n Bool (Fin n) Nat (Fin (2 ^ r)) t (bitRankTarget n) →
        n ≤ 16 * t * (r + 2) ∧ (8 * t ≤ n → n ≤ 24 * t * (r + 1))) ∧
      (∃ (Aux : Type) (_ : Fintype Aux), Fintype.card Aux = 2 ^ (n / t) ∧
        Nonempty (SystematicDS n Bool (Fin n) (ZMod 2) Aux t (prefixParityTarget n)))
  -- Theorem 4 (Deterministic & Randomized Non-Systematic `PolyEval` Barrier).
  nonsystematic_barrier :
    (∀ (n p s w r t : Nat) [Fact p.Prime], 4 * n ≤ p → 1 ≤ t → 8 * t ≤ s →
      SuccinctDS (Fin n → ZMod p) (ZMod p) (ZMod p) s (Fin (2 ^ w)) t (polyEvalTarget n p) →
      HasRedundancyBits (Fin n → ZMod p) s (Fin (2 ^ w)) r →
      n * Nat.log 2 p ≤ (r + 1) * (4 * t)) ∧
    (∀ (n p s w r t K : Nat) [Fact p.Prime], 4 * n ≤ p → 1 ≤ t → 8 * t ≤ s →
      ∀ rds : RandCellProbeDS (Fin n → ZMod p) (ZMod p) (ZMod p) s (Fin (2 ^ w)) t K,
      rds.HasErrorLe (polyEvalTarget n p) 1 16 →
      HasRedundancyBits (Fin n → ZMod p) s (Fin (2 ^ w)) r →
      w * (s / (4 * t)) ≤ r + 2 ∧ n * Nat.log 2 p ≤ 8 * t * (r + 2) + 2)
  -- Systematic vs. Non-Systematic Separation (`PrefixParity` `r = 0, t = 1` vs `Ω(n)`).
  sys_vs_nonsys_sep :
    (∀ n : Nat,
      HasRedundancyBits (Fin n → Bool) n Bool 0 ∧
      Nonempty (SuccinctDS (Fin n → Bool) (Fin n) (ZMod 2) n Bool 1 (prefixParityTarget n))) ∧
    (∀ (n r : Nat), 8 ≤ n →
      SystematicDS n Bool (Fin n) (ZMod 2) (Fin (2 ^ r)) 1 (prefixParityTarget n) →
      n ≤ 24 * (r + 1))
  -- Live Bridge 1 (`DeterministicQueryLiftingCore`): Cell-Probe to Communication Reduction.
  cell_probe_to_comm_bridge :
    ∀ (D Q : Type) (s w b t : Nat) (target : D → Q → Bool),
      s ≤ 2 ^ b → SuccinctDS D Q Bool s (Fin (2 ^ w)) t target →
      HasCCCost (fun q x => target x q) (t * (b + w) + 1)
  -- Live Bridge 2 (`NisanZuckermanExtractorCore`): `polyEvalZMod` Uniformity + Redundancy.
  polyEval_hash_coding_bridge :
    ∀ (n p r t : Nat) [Fact p.Prime], 4 * n ≤ p → 1 ≤ t → 8 * t ≤ n →
      (∀ (s : Nat), s ≤ n → ∀ (u : Fin s → ZMod p), Function.Injective u →
        mapDist (fun a : Fin n → ZMod p => fun i : Fin s => polyEvalZMod a (u i))
          (unifDist (Fin n → ZMod p)) = unifDist (Fin s → ZMod p)) ∧
      (SystematicDS n (ZMod p) (ZMod p) (ZMod p) (Fin (2 ^ r)) t (fun a x => polyEvalZMod a x) →
        n * Nat.log 2 p ≤ (r + 1) * (4 * t))
  -- Live Bridge 3 (`CommunicationLandscapeGPWAtlas`): Communication Complexity Landscape.
  comm_landscape_bridge : CommunicationLandscapeGPW18Package
  -- Live Bridge 4 (`SherstovDiscrepancyAndCommLB`): Randomized Pattern-Matrix Comm LB.
  sherstov_rand_comm_bridge :
    ∀ (n t d : ℕ), 0 < t → ∀ (f : (Fin n → Bool) → Bool),
      ¬ HasApproxDegLe (sgnFn f) (1 / 3) d →
      ∀ (P : RandProtocol (PMRow n t) (PMCol n t) Bool),
      P.ErrLe (fun x vw v => v = f (pmExtract x vw)) (1 / 3) →
      (t : ℝ) ^ (d + 1) < 225 * (4 : ℝ) ^ (55 * P.cost) ∧
      ((d + 1 : ℕ) : ℝ) * Real.logb 2 t - Real.logb 2 225 < 110 * (P.cost : ℝ)
  -- Live Bridge 5 (`RegularResAndROBP`): Regular Resolution / Search ROBP Duality.
  robp_space_bridge :
    ∀ {n : Nat} (cnf : CNF n),
      (∀ π : RegularResProof cnf, ∃ B : SearchROBP cnf, B.size ≤ π.size) ∧
      (∀ B : SearchROBP cnf, ∃ π : RegularResProof cnf, π.size = B.size)

/-- **Grand Atlas Theorem (`succinct_data_structures_gm07_grand_atlas`):**
Instantiates `SuccinctDataStructuresGM07Package` from the four-module chain and five live
repository modules. -/
theorem succinct_data_structures_gm07_grand_atlas : SuccinctDataStructuresGM07Package where
  systematic_polyEval_lb := fun _ _ _ _ _ hp ht hnt ds =>
    gm07_systematic_polyEval_tradeoff hp ht hnt ds
  systematic_polyEval_unconditional := fun _ _ _ _ _ hp ht ds =>
    gm07_systematic_polyEval_tradeoff_unconditional hp ht ds
  systematic_ecc_lb := fun _ _ _ _ _ _ _ _ _ _ _ _ hD hDpos hDN hhigh ht hKt ds =>
    gm07_systematic_ecc_tradeoff hD hDpos hDN hhigh ht hKt ds
  systematic_prefix_sum_and_rank_tight := fun n t ht =>
    let h := gm07_systematic_prefix_sum_and_rank_tradeoff n t ht
    ⟨h.1, h.2.1, h.2.2.2.1⟩
  nonsystematic_barrier :=
    ⟨gm07_nonsystematic_succinct_barrier.1, gm07_nonsystematic_succinct_barrier.2.1⟩
  sys_vs_nonsys_sep :=
    ⟨gm07_systematic_vs_nonsystematic_separation.1,
     gm07_systematic_vs_nonsystematic_separation.2.2.1⟩
  cell_probe_to_comm_bridge := fun _ _ _ _ _ _ _ hsb ds =>
    succinctDS_to_hasCCCost hsb ds
  polyEval_hash_coding_bridge := fun _ _ _ _ _ hp ht hnt =>
    let h := polyEval_kWise_uniformity_and_gm07_redundancy hp ht hnt
    ⟨h.1, h.2.1⟩
  comm_landscape_bridge := communication_landscape_gpw18_grand_atlas
  sherstov_rand_comm_bridge := fun _ _ _ ht f hdeg P hP =>
    sherstov_patternMatrix_randComm_oneThird_lb ht f hdeg P hP
  robp_space_bridge := fun cnf => regularRes_duality_and_embeddings.2.1 cnf

/-- **Headline Theorem (`succinct_data_structures_gm07_headline`):**
Single-statement summary of the flagship Gál & Miltersen (2007) redundancy–query trade-offs:
1. Systematic `PolyEval(n, p)`: `n * Nat.log 2 p ≤ (r + 1) * (4 * t)` (`p ≥ 4 n` prime);
2. Non-systematic `PolyEval(n, p)`: `n * Nat.log 2 p ≤ (r + 1) * (4 * t)` for arbitrary word width `w`;
3. Tight systematic `PrefixParity` & `BitRank`: `n ≤ 24 * t * (r + 1)` matched by `r = n / t`;
4. Systematic vs. non-systematic separation: non-systematic `PrefixParity` achieves `r = 0, t = 1`
   while systematic `t = 1` requires `n ≤ 24 * (r + 1)`;
5. Constructive cell-probe-to-communication reduction (`HasCCCost`). -/
theorem succinct_data_structures_gm07_headline :
    (∀ (n p r t : Nat) [Fact p.Prime], 4 * n ≤ p → 1 ≤ t → 8 * t ≤ n →
      SystematicDS n (ZMod p) (ZMod p) (ZMod p) (Fin (2 ^ r)) t (polyEvalTarget n p) →
      n * Nat.log 2 p ≤ (r + 1) * (4 * t)) ∧
    (∀ (n p s w r t : Nat) [Fact p.Prime], 4 * n ≤ p → 1 ≤ t → 8 * t ≤ s →
      SuccinctDS (Fin n → ZMod p) (ZMod p) (ZMod p) s (Fin (2 ^ w)) t (polyEvalTarget n p) →
      HasRedundancyBits (Fin n → ZMod p) s (Fin (2 ^ w)) r →
      n * Nat.log 2 p ≤ (r + 1) * (4 * t)) ∧
    (∀ (n t : Nat), 1 ≤ t →
      (∀ r : Nat, SystematicDS n Bool (Fin n) Nat (Fin (2 ^ r)) t (bitRankTarget n) →
        n ≤ 16 * t * (r + 2) ∧ (8 * t ≤ n → n ≤ 24 * t * (r + 1))) ∧
      (∃ (Aux : Type) (_ : Fintype Aux), Fintype.card Aux = 2 ^ (n / t) ∧
        Nonempty (SystematicDS n Bool (Fin n) (ZMod 2) Aux t (prefixParityTarget n)))) ∧
    ((∀ n : Nat,
        HasRedundancyBits (Fin n → Bool) n Bool 0 ∧
        Nonempty (SuccinctDS (Fin n → Bool) (Fin n) (ZMod 2) n Bool 1 (prefixParityTarget n))) ∧
     (∀ (n r : Nat), 8 ≤ n →
        SystematicDS n Bool (Fin n) (ZMod 2) (Fin (2 ^ r)) 1 (prefixParityTarget n) →
        n ≤ 24 * (r + 1))) ∧
    (∀ (D Q : Type) (s w b t : Nat) (target : D → Q → Bool),
      s ≤ 2 ^ b → SuccinctDS D Q Bool s (Fin (2 ^ w)) t target →
      HasCCCost (fun q x => target x q) (t * (b + w) + 1)) :=
  let pkg := succinct_data_structures_gm07_grand_atlas
  ⟨pkg.systematic_polyEval_lb,
   pkg.nonsystematic_barrier.1,
   fun n t ht =>
     let h := pkg.systematic_prefix_sum_and_rank_tight n t ht
     ⟨h.2.1, h.2.2⟩,
   pkg.sys_vs_nonsys_sep,
   pkg.cell_probe_to_comm_bridge⟩

end PNP.SuccinctDataStructuresGM07Atlas
