/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.AKLLR79GraphRandomWalkCore
import PNP.AKLLR79CoverTimeAndUTSCore
import PNP.AKLLR79USTCONInRLAndUTSTheorem
import PNP.NisanZuckermanExtractorCore
import PNP.NisanZuckermanBlockSourcePRG
import PNP.NisanZuckermanRLVsSpacePRG
import PNP.SpaceBoundedPRGNisanZuckermanAtlas
import PNP.SelfReduciblePSPACE
import PNP.SATTimeSpaceTradeoff
import PNP.ConstructiveKarpLipton
import PNP.ObliviousTMCircuitPF79Atlas
import PNP.GrandBarrierSynthesis

/-!
# Random Walks, Universal Traversal Sequences, & Space-Complexity Atlas (`RandomWalkMazeAKLLR79Atlas`)

This capstone module unifies the formalization of Romas Aleliunas, Richard M. Karp,
Richard J. Lipton, László Lovász, and Charles Rackoff (*Random walks, universal traversal
sequences, and the complexity of maze problems*, *20th Annual Symposium on Foundations of
Computer Science (FOCS 1979)*, pp. 218–223, `doi:10.1109/sfcs.1979.34`) across
`PNP.AKLLR79GraphRandomWalkCore`, `PNP.AKLLR79CoverTimeAndUTSCore`, and
`PNP.AKLLR79USTCONInRLAndUTSTheorem`, and constructs explicit verified bridges into the
repository's space-bounded pseudorandomness, `PSPACE`/time-space, non-uniform advice, and
complexity-barrier modules:

1. **Section 1 — Exact `ROBP` Compilation & Space-Bounded Derandomization of `USTCON`:**
   - Compiles the AKLLR length-`L` random walk on any `2^b`-regular `PortGraph n (2 ^ b)`
     into an exact deterministic layered read-once branching program
     `ustconROBP : RandSpaceStepMachine (ustconSpaceBits n b) (L * b)` of logarithmic width
     `2 ^ (Nat.log 2 n + b + 2)`, proved to satisfy
     `robpProb (ustconROBP hb G s t L) (unifDist _) = hitProbPort G s t L`.
   - Proves exact `HasOneSidedError` (`1/2` vs. `0` at `L = utsBlockLen n (2 ^ b)`) and
     `HasBoundedError` (`3/4 ≥ 2/3` vs. `0 ≤ 1/3` at `L = 2 * utsBlockLen n (2 ^ b)`).
   - Instantiates Nisan's (`1992`) deterministic `O((S + d) * d)`-seed enumeration
     (`nisan_deterministic_space_sim`) directly on `ustconROBP`
     (`akllr79_ustcon_nisan_deterministic_sim`), deterministically deciding `USTCON` via
     `detEnumPRG`, and instantiates Nisan–Zuckerman's (`1996`) linear-randomness PRG
     (`rl_linear_randomness_sim`, `bptisp_linear_randomness_sim`) directly on widened/padded
     `ustconROBP` (`akllr79_ustcon_nz_linear_randomness`), alongside the `L ⊆ NL ⊆ NC^2`
     pillar of `SpaceBoundedPRGNisanZuckermanAtlas`.
2. **Section 2 — Space-Complexity Landscape (`SelfReduciblePSPACE` & `SATTimeSpaceTradeoff`):**
   - Contrasts AKLLR's one-sided `USTCON ∈ RL` random-walk reachability witness (and the
     exponential failure of directed random walks `akllr79_directed_lollipop_exp_hitting`)
     against existential single-branch witnesses (`SelfReduciblePSPACE.sat_one_branch_witness`),
     universal coalition-spoofing barriers (`universal_one_sided_spoofing_barrier`), and
     Fortnow–Lipton indirect-diagonalization time-space tradeoffs
     (`SATTimeSpaceTradeoff.one_round_indirect_diag_contradiction`,
     `two_round_indirect_diag_contradiction`, `indirect_diag_ceiling_barrier`).
3. **Section 3 — Non-Uniform Advice & Obliviousness (`ConstructiveKarpLipton` & `ObliviousTMCircuitPF79Atlas`):**
   - Pairs AKLLR's `USTCON ∈ L/poly` (`akllr79_ustcon_in_l_poly`, oblivious input-independent
     polynomial-length universal traversal advice) with `ConstructiveKarpLipton` (`P ⊆ P/poly`,
     explicit `diagonalHardLang ∉ P/poly`) and `ObliviousTMCircuitPF79Atlas`
     (`pippenger_fischer_atlas`, `multitape_polytime_in_ppoly`).
4. **Section 4 — Grand Capstone Atlas & Honest Scope Attribution (`GrandBarrierSynthesis`):**
   - Bundles the entire AKLLR (1979) chain (`edge commute ≤ 2|E|`, `cover time ≤ 2|E|(n-1) < n^3`,
     `USTCON ∈ RL`, `USTCON ∈ L/poly`, `O(d^2 n^3 log(n d))` universal traversal sequences,
     concrete `K_3`/`P_n`/`P_4`/`C_4`/`UTS(3,2)`/`UTS(4,2)` witnesses, directed exponential
     separation) with the `ROBP` derandomization bridges (`akllr79_random_walk_uts_grand_atlas`)
     and situates them alongside `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`
     under `[Entailment.Consistent Peano]` (`akllr79_situated_in_four_barriers`).

## Scope & Prior-Art Attribution

- **Relation to prior Lean formalizations of undirected connectivity & random walks:**
  The `cslib-frontier` repository contains a deterministic logspace formalization of
  Omer Reingold's (2008) `USTCON ∈ L` via the zig-zag graph product (`USTCON.lean`), together
  with basic random-walk primitives (`LazyRandomWalk.lean`, `RandomWalk.lean`). The present
  four-module formalization mechanizes the earlier Aleliunas–Karp–Lipton–Lovász–Rackoff
  (FOCS 1979) probabilistic random-walk framework: Kac's return-time / stationary-distribution
  proof of the `2 |E|` adjacent-edge commute bound, spanning-tree Euler-tour `2 |E| (n - 1)`
  cover-time upper bound, one-sided logspace random-walk connectivity (`USTCON ∈ RL`),
  non-constructive probabilistic existence of `O(d^2 n^3 log(n d))` universal traversal
  sequences (`USTCON ∈ L/poly`), and exponential directed-graph hitting-time sharpness.
- **Constructivity boundary:** AKLLR (1979)'s polynomial-length `UTS` existence
  (`akllr79_exists_poly_uts`, `akllr79_ustcon_in_l_poly`) is established non-constructively
  by the probabilistic method (union bound over all `d`-regular `n`-vertex port graphs).
  Later explicit constructions — Nisan's (1992) `n^{O(log n)}`-length explicit `UTS` and
  Reingold's (2008) `O(log n)`-space explicit `UTS` / deterministic `USTCON ∈ L` — lie beyond
  the 1979 probabilistic existence theorem proved here, though Nisan's (1992) `O((S + d) * d)`-seed
  ROBP derandomization is bridged directly onto AKLLR's `USTCON` branching program in Section 1.
- **Model boundary:** Space-bounded derandomization theorems in Section 1 operate on the
  exact finite layered branching-program interface `RandSpaceStepMachine S R = ROBP (2 ^ S) R`
  of `PNP.NisanZuckermanRLVsSpacePRG`; uniform Turing-machine simulation overheads and the open
  unrelativized `RL` vs. `L` / `BPL` vs. `L` / `P` vs. `NP` questions remain outside this
  finite-model interface.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RandomWalkMazeAKLLR79Atlas

open scoped BigOperators
open PNP.AKLLR79GraphRandomWalkCore
open PNP.AKLLR79CoverTimeAndUTSCore
open PNP.AKLLR79USTCONInRLAndUTSTheorem
open PNP.NisanZuckermanExtractorCore
open PNP.NisanZuckermanBlockSourcePRG
open PNP.NisanZuckermanRLVsSpacePRG
open PNP.SpaceBoundedPRGNisanZuckermanAtlas

attribute [local instance 2000] Fintype.decidablePiFintype

/-! ## Section 1: Exact `ROBP` Compilation & Space-Bounded Derandomization of `USTCON` -/

section ROBPCompilation

/-- Number of state bits `ustconSpaceBits n b = (Nat.log 2 n + 1) + 1 + b` used by `ustconROBP`
to store `(current_vertex : Fin n, reached_target : Bool, port_accumulator : Fin (2 ^ b))`. -/
def ustconSpaceBits (n b : Nat) : Nat :=
  (Nat.log 2 n + 1) + 1 + b

private theorem encUstcon_lt {n b : Nat} (v : Fin n) (r : Bool) (a : Fin (2 ^ b)) :
    (v.1 * 2 + (if r then 1 else 0)) * 2 ^ b + a.1 < 2 ^ ustconSpaceBits n b := by
  have hvn : v.1 < n := v.isLt
  have hn_lt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h1 : v.1 * 2 + (if r then 1 else 0) + 1 ≤ 2 ^ (Nat.log 2 n + 1) * 2 := by
    split_ifs <;> omega
  have h2 : (v.1 * 2 + (if r then 1 else 0)) * 2 ^ b + a.1 <
      (v.1 * 2 + (if r then 1 else 0) + 1) * 2 ^ b := by
    have ha : a.1 < 2 ^ b := a.isLt
    rw [Nat.add_one_mul]
    omega
  have h3 : (v.1 * 2 + (if r then 1 else 0) + 1) * 2 ^ b ≤
      (2 ^ (Nat.log 2 n + 1) * 2) * 2 ^ b :=
    Nat.mul_le_mul_right (2 ^ b) h1
  have hpow : (2 ^ (Nat.log 2 n + 1) * 2) * 2 ^ b = 2 ^ ustconSpaceBits n b := by
    simp only [ustconSpaceBits, Nat.pow_add, pow_one]
  omega

/-- Encode `(v, r, a) : Fin n × Bool × Fin (2 ^ b)` canonically into
`Fin (2 ^ ustconSpaceBits n b)`. -/
def encUstconState {n b : Nat} (v : Fin n) (r : Bool) (a : Fin (2 ^ b)) :
    Fin (2 ^ ustconSpaceBits n b) :=
  ⟨(v.1 * 2 + (if r then 1 else 0)) * 2 ^ b + a.1, encUstcon_lt v r a⟩

/-- Decode a state in `Fin (2 ^ ustconSpaceBits n b)` back to `Fin n × Bool × Fin (2 ^ b)`,
falling back to `defaultV` on unreachable padding indices `≥ n`. -/
def decUstconState {n b : Nat} (defaultV : Fin n) (st : Fin (2 ^ ustconSpaceBits n b)) :
    Fin n × Bool × Fin (2 ^ b) :=
  let a : Fin (2 ^ b) := ⟨st.1 % 2 ^ b, Nat.mod_lt _ (by positivity)⟩
  let q := st.1 / 2 ^ b
  let r : Bool := decide (q % 2 = 1)
  let vNat := q / 2
  let v : Fin n := if hv : vNat < n then ⟨vNat, hv⟩ else defaultV
  (v, r, a)

/-- Exact round-trip decoding `decUstconState defaultV (encUstconState v r a) = (v, r, a)`. -/
theorem decUstconState_encUstconState {n b : Nat} (defaultV v : Fin n) (r : Bool)
    (a : Fin (2 ^ b)) :
    decUstconState defaultV (encUstconState v r a) = (v, r, a) := by
  have hb_pos : 0 < 2 ^ b := by positivity
  have ha : a.1 < 2 ^ b := a.isLt
  have hmod : ((v.1 * 2 + (if r then 1 else 0)) * 2 ^ b + a.1) % 2 ^ b = a.1 := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha]
  have hdiv : ((v.1 * 2 + (if r then 1 else 0)) * 2 ^ b + a.1) / 2 ^ b =
      v.1 * 2 + (if r then 1 else 0) := by
    rw [Nat.mul_comm _ (2 ^ b), Nat.mul_add_div hb_pos, Nat.div_eq_of_lt ha, add_zero]
  have hq2 : (v.1 * 2 + (if r then 1 else 0)) / 2 = v.1 := by
    cases r
    · simp
    · simp; omega
  have hr2 : decide ((v.1 * 2 + (if r then 1 else 0)) % 2 = 1) = r := by
    cases r <;> simp
  refine Prod.ext ?_ (Prod.ext ?_ (Fin.ext ?_))
  · simp only [decUstconState, encUstconState, hdiv, hq2, v.isLt, ↓reduceDIte]
  · simp only [decUstconState, encUstconState, hdiv, hr2]
  · exact hmod

/-- Compile the length-`L` AKLLR simple random walk on a `2 ^ b`-regular `PortGraph n (2 ^ b)`
from `s` to `t` into an exact width-`2 ^ ustconSpaceBits n b`, length-`(L * b)` read-once
branching program (`RandSpaceStepMachine (ustconSpaceBits n b) (L * b)`). Each contiguous block
of `b` input bits is assembled via LSB binary decoding (`bitsToFinVal`) into a port `p : Fin (2^b)`,
advancing the walk by one step and latching `reached := reached || (v' == t)`. -/
def ustconROBP {n b : Nat} (G : PortGraph n (2 ^ b)) (s t : Fin n) (L : Nat) :
    RandSpaceStepMachine (ustconSpaceBits n b) (L * b) where
  start := encUstconState s (decide (s = t)) ⟨0, by positivity⟩
  step i st bit :=
    let dec := decUstconState s st
    let v := dec.1
    let r := dec.2.1
    let a := dec.2.2
    let j := i.1 % b
    let aNext := a.1 + (if bit then 2 ^ j else 0)
    if j + 1 < b then
      encUstconState v r ⟨aNext % 2 ^ b, Nat.mod_lt _ (by positivity)⟩
    else
      let p : Fin (2 ^ b) := ⟨aNext % 2 ^ b, Nat.mod_lt _ (by positivity)⟩
      let v' := G.stepPort v p
      encUstconState v' (r || decide (v' = t)) ⟨0, by positivity⟩
  acc st := (decUstconState s st).2.1

private theorem bitsPrefixNat_lt' {b : Nat} (u : Fin b → Bool) (m : Nat) (hm : m ≤ b) :
    bitsPrefixNat b u m hm < 2 ^ m := by
  induction m with
  | zero => simp [bitsPrefixNat]
  | succ m ih =>
      dsimp only [bitsPrefixNat]
      have hlt := ih (Nat.le_of_lt hm)
      rw [Nat.pow_succ]
      split_ifs <;> omega

private theorem bitsPrefixNat_eq_bitsToFinVal {b : Nat} (u : Fin b → Bool) :
    bitsPrefixNat b u b le_rfl = (bitsToFinVal u).1 := by
  induction b with
  | zero => rfl
  | succ b ih =>
      dsimp only [bitsPrefixNat, bitsToFinVal]
      have hpre : ∀ (m : Nat) (hm : m ≤ b),
          bitsPrefixNat (b + 1) u m (Nat.le_trans hm (Nat.le_succ b)) =
            bitsPrefixNat b (fun i => u ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩) m hm := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m ih' =>
            dsimp only [bitsPrefixNat]
            rw [ih' (Nat.le_of_lt hm)]
      rw [hpre b le_rfl, ih]

private theorem ustconROBP_partial_block {n b L : Nat}
    (G : PortGraph n (2 ^ b)) (s t : Fin n) (v : Fin n) (r : Bool)
    (k : Nat) (blk : Fin b → Bool) (m : Nat) (hm : m < b) (hkm : k * b + m ≤ L * b) :
    robpRunFrom (ustconROBP G s t L)
      (encUstconState v r ⟨0, by positivity⟩) (k * b) m hkm
      (fun j => blk ⟨j.1, lt_trans j.isLt hm⟩) =
    encUstconState v r
      ⟨bitsPrefixNat b blk m (Nat.le_of_lt hm),
        lt_of_lt_of_le (bitsPrefixNat_lt' blk m (Nat.le_of_lt hm))
          (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hm))⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp only [robpRunFrom]
      have ih_eq := ih (Nat.lt_of_succ_lt hm) (by omega)
      rw [ih_eq]
      dsimp only [ustconROBP]
      simp only [decUstconState_encUstconState]
      have hmod : (k * b + m) % b = m := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_of_succ_lt hm)]
      simp only [hmod, hm, ↓reduceIte]
      have hlt_pow : bitsPrefixNat b blk (m + 1) (Nat.le_of_lt hm) < 2 ^ b :=
        lt_of_lt_of_le (bitsPrefixNat_lt' blk (m + 1) (Nat.le_of_lt hm))
          (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt hm))
      congr 1
      apply Fin.ext
      exact Nat.mod_eq_of_lt hlt_pow

private theorem ustconROBP_single_block {n b L : Nat} (hb : 1 ≤ b)
    (G : PortGraph n (2 ^ b)) (s t : Fin n) (v : Fin n) (r : Bool)
    (k : Nat) (hkb : k * b + b ≤ L * b) (blk : Fin b → Bool) :
    robpRunFrom (ustconROBP G s t L)
      (encUstconState v r ⟨0, by positivity⟩) (k * b) b hkb blk =
    encUstconState (G.stepPort v (bitsToFinVal blk))
      (r || decide (G.stepPort v (bitsToFinVal blk) = t)) ⟨0, by positivity⟩ := by
  cases b with
  | zero => omega
  | succ b' =>
      dsimp only [robpRunFrom]
      have hpart := ustconROBP_partial_block (L := L) G s t v r k blk b'
        (Nat.lt_succ_self b') (by omega)
      rw [hpart]
      dsimp only [ustconROBP]
      simp only [decUstconState_encUstconState]
      have hmod : (k * (b' + 1) + b') % (b' + 1) = b' := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_succ_self b')]
      have hnotlt : ¬ (b' + 1 < b' + 1) := lt_irrefl _
      simp only [hmod, hnotlt, ↓reduceIte]
      have hfull : bitsPrefixNat (b' + 1) blk b' (Nat.le_succ b') +
          (if blk ⟨b', Nat.lt_succ_self b'⟩ = true then 2 ^ b' else 0) =
          (bitsToFinVal blk).1 := by
        have h1 : bitsPrefixNat (b' + 1) blk (b' + 1) le_rfl =
            bitsPrefixNat (b' + 1) blk b' (Nat.le_succ b') +
              (if blk ⟨b', Nat.lt_succ_self b'⟩ = true then 2 ^ b' else 0) := rfl
        rw [← h1, bitsPrefixNat_eq_bitsToFinVal]
      have hp_eq : (⟨(bitsPrefixNat (b' + 1) blk b' (Nat.le_succ b') +
          (if blk ⟨b', Nat.lt_succ_self b'⟩ = true then 2 ^ b' else 0)) % 2 ^ (b' + 1),
          Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ (b' + 1))) = bitsToFinVal blk := by
        apply Fin.ext
        rw [hfull]
        exact Nat.mod_eq_of_lt (bitsToFinVal blk).isLt
      rw [hp_eq]

private theorem list_ofFn_succ_append {α : Type} {K : Nat} (f : Fin (K + 1) → α) :
    List.ofFn f = List.ofFn (fun i : Fin K => f i.castSucc) ++ [f (Fin.last K)] := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    by_cases h : i < K
    · simp only [h, ↓reduceDIte, List.getElem_ofFn]
      rfl
    · have hiK : i = K := by simp only [List.length_ofFn] at hi1; omega
      subst hiK
      simp only [h, ↓reduceDIte, Nat.sub_self, List.getElem_singleton]
      rfl

private theorem walkCheckU_append_singleton {n d : Nat} (G : PortGraph n d) (t s : Fin n)
    (w : List (Fin d)) (p : Fin d) :
    walkCheckU G t s (w ++ [p]) =
      (walkCheckU G t s w || decide (G.stepPort (G.walkPort s w) p = t)) := by
  apply Bool.eq_iff_iff.mpr
  rw [walkCheckU_eq_true_iff, Bool.or_eq_true, walkCheckU_eq_true_iff, decide_eq_true_eq]
  rw [G.visitedPort_append s w [p]]
  simp only [PortGraph.visitedPort, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inl (h ▸ G.walkPort_mem_visitedPort s w)
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)

private theorem ustconROBP_runBlocks {n b L : Nat} (hb : 1 ≤ b)
    (G : PortGraph n (2 ^ b)) (s t : Fin n) :
    ∀ (K : Nat) (hKL : 0 + K * b ≤ L * b) (blocks : Fin K → Fin b → Bool),
      robpRunBlocks (ustconROBP G s t L) (ustconROBP G s t L).start 0 K b hKL blocks =
      let w := List.ofFn (fun i : Fin K => bitsToFinVal (blocks i))
      encUstconState (G.walkPort s w) (walkCheckU G t s w) ⟨0, by positivity⟩
  | 0, _, _ => by
      dsimp only [robpRunBlocks, List.ofFn_zero, PortGraph.walkPort, walkCheckU, walkCheckAux,
        ustconROBP]
      rfl
  | K + 1, hKL, blocks => by
      dsimp only [robpRunBlocks]
      have hK_le : 0 + K * b ≤ L * b := by
        have : K * b ≤ (K + 1) * b := Nat.mul_le_mul_right b (Nat.le_succ K)
        omega
      have ih := ustconROBP_runBlocks hb G s t K hK_le (fun j => blocks j.castSucc)
      rw [ih]
      simp only [Nat.zero_add]
      have hblk := ustconROBP_single_block (L := L) hb G s t
        (G.walkPort s (List.ofFn fun i : Fin K => bitsToFinVal (blocks i.castSucc)))
        (walkCheckU G t s (List.ofFn fun i : Fin K => bitsToFinVal (blocks i.castSucc)))
        K (by rw [Nat.succ_mul] at hKL; omega) (blocks (Fin.last K))
      rw [hblk]
      have hof : List.ofFn (fun i : Fin (K + 1) => bitsToFinVal (blocks i)) =
          List.ofFn (fun i : Fin K => bitsToFinVal (blocks i.castSucc)) ++
            [bitsToFinVal (blocks (Fin.last K))] :=
        list_ofFn_succ_append (fun i => bitsToFinVal (blocks i))
      rw [hof, G.walkPort_append, walkCheckU_append_singleton]
      rfl

/-- Pointwise evaluation identity: on every block-joined input `joinMulBits blocks`,
`robpEval (ustconROBP G s t L)` agrees identically with the deterministic AKLLR walk checker
`walkCheckU G t s (List.ofFn (fun i => bitsToFinVal (blocks i)))`. -/
theorem robpEval_ustconROBP_joinMulBits {n b L : Nat} (hb : 1 ≤ b)
    (G : PortGraph n (2 ^ b)) (s t : Fin n) (blocks : Fin L → Fin b → Bool) :
    robpEval (ustconROBP G s t L) (joinMulBits blocks) =
      walkCheckU G t s (List.ofFn (fun i : Fin L => bitsToFinVal (blocks i))) := by
  unfold robpEval
  rw [robpRunFrom_joinMulBits]
  rw [ustconROBP_runBlocks hb G s t L (by omega) blocks]
  dsimp only [ustconROBP]
  rw [decUstconState_encUstconState]

/-- **Exact Random-Walk to `ROBP` Probability Equivalence (`robpProb_ustconROBP_eq_hitProbPort`):**
Under uniformly random bits `unifDist (Fin (L * b) → Bool)`, the acceptance probability of
`ustconROBP G s t L` equals AKLLR's exact rational random-walk hitting probability
`hitProbPort G s t L`. -/
theorem robpProb_ustconROBP_eq_hitProbPort {n b L : Nat} (hb : 1 ≤ b)
    (G : PortGraph n (2 ^ b)) (s t : Fin n) :
    robpProb (ustconROBP G s t L) (unifDist (Fin (L * b) → Bool)) = hitProbPort G s t L := by
  classical
  have hdec_bij : Function.Bijective
      (fun blocks : Fin L → Fin b → Bool => fun i : Fin L => bitsToFinVal (blocks i)) := by
    have h1 := bitsToFinVal_bijective b
    constructor
    · intro x y hxy
      funext i
      exact h1.1 (congrFun hxy i)
    · intro w
      refine ⟨fun i => finValToBits (w i), ?_⟩
      funext i
      have hsurj : ∀ y : Fin (2 ^ b), bitsToFinVal (finValToBits y) = y := by
        intro y
        obtain ⟨u, rfl⟩ := h1.2 y
        rw [finValToBits_bitsToFinVal]
      exact hsurj (w i)
  have hpush_join : mapDist (joinMulBits (a := L) (b := b)) (unifDist (Fin L → Fin b → Bool)) =
      unifDist (Fin (L * b) → Bool) := mapDist_joinMulBits_unif L b
  have hpush_dec : mapDist
      (fun blocks : Fin L → Fin b → Bool => fun i : Fin L => bitsToFinVal (blocks i))
      (unifDist (Fin L → Fin b → Bool)) = unifDist (Fin L → Fin (2 ^ b)) :=
    mapDist_unif_of_bijective _ hdec_bij
  unfold robpProb
  rw [← hpush_join, probEvent_mapDist]
  have hev_eq : (fun blocks : Fin L → Fin b → Bool =>
      robpEval (ustconROBP G s t L) (joinMulBits blocks)) =
      fun blocks => walkCheckU G t s (List.ofFn (fun i : Fin L => bitsToFinVal (blocks i))) := by
    funext blocks
    exact robpEval_ustconROBP_joinMulBits hb G s t blocks
  rw [hev_eq]
  have hmap := probEvent_mapDist
    (f := fun blocks : Fin L → Fin b → Bool => fun i : Fin L => bitsToFinVal (blocks i))
    (D := unifDist (Fin L → Fin b → Bool))
    (E := fun w : Fin L → Fin (2 ^ b) => walkCheckU G t s (List.ofFn w))
  rw [← hmap, hpush_dec]
  unfold probEvent unifDist hitProbPort
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Fintype.card (Fin L → Fin (2 ^ b)) : ℚ) = ((2 ^ b : Nat) : ℚ) ^ L := by
    simp [Fintype.card_fun, Fintype.card_fin]
  rw [hcard, div_eq_mul_inv]

/-- Pad an `ROBP W R` with identity layers to any larger length `R' ≥ R`. -/
def padROBP {W R R' : Nat} (M : ROBP W R) (_hR : R ≤ R') : ROBP W R' where
  start := M.start
  step i st bit := if hi : i.1 < R then M.step ⟨i.1, hi⟩ st bit else st
  acc := M.acc

private theorem padROBP_runFrom_le {W R R' : Nat} (M : ROBP W R) (hR : R ≤ R')
    (s : Fin W) (m : Nat) (hm : m ≤ R) (x : Fin R' → Bool) :
    robpRunFrom (padROBP M hR) s 0 m (by omega) (fun i => x ⟨i.1, by omega⟩) =
      robpRunFrom M s 0 m (by omega) (fun i => x ⟨i.1, by omega⟩) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp only [robpRunFrom]
      rw [ih (Nat.le_of_lt hm)]
      dsimp only [padROBP]
      have hlt : 0 + m < R := by omega
      simp only [hlt, ↓reduceDIte]

private theorem padROBP_runFrom_tail {W R R' : Nat} (M : ROBP W R) (hR : R ≤ R')
    (s : Fin W) (k m : Nat) (hk : R ≤ k) (hkm : k + m ≤ R') (bits : Fin m → Bool) :
    robpRunFrom (padROBP M hR) s k m hkm bits = s := by
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp only [robpRunFrom]
      have hnot : ¬ (k + m < R) := by omega
      dsimp only [padROBP]
      simp only [hnot, ↓reduceDIte]
      exact ih (by omega) _

private theorem robpRunFrom_len_eq {W L : Nat} (M : ROBP W L) (s : Fin W) (k : Nat)
    {m₁ m₂ : Nat} (hm : m₁ = m₂) (h1 : k + m₁ ≤ L) (x : Fin m₁ → Bool) :
    robpRunFrom M s k m₁ h1 x =
      robpRunFrom M s k m₂ (hm ▸ h1) (fun i => x ⟨i.1, hm ▸ i.isLt⟩) := by
  subst hm
  rfl

/-- Padding an ROBP with identity layers preserves evaluation up to `takePrefixBits`. -/
theorem robpEval_padROBP {W R R' : Nat} (M : ROBP W R) (hR : R ≤ R') (x : Fin R' → Bool) :
    robpEval (padROBP M hR) x = robpEval M (takePrefixBits hR x) := by
  unfold robpEval
  have hsplit : R' = R + (R' - R) := (Nat.add_sub_cancel' hR).symm
  rw [robpRunFrom_len_eq (padROBP M hR) (padROBP M hR).start 0 hsplit (by omega) x]
  rw [robpRunFrom_add, padROBP_runFrom_tail M hR _ (0 + R) (R' - R) (by omega)]
  change M.acc (robpRunFrom (padROBP M hR) M.start 0 R (by omega)
      (fun i : Fin R => x ⟨i.1, by omega⟩)) =
    M.acc (robpRunFrom M M.start 0 R (by omega) (takePrefixBits hR x))
  rw [padROBP_runFrom_le M hR M.start R le_rfl x]
  rfl

/-- Padding an ROBP preserves its uniform-input acceptance probability identically. -/
theorem robpProb_padROBP_unif {W R R' : Nat} (M : ROBP W R) (hR : R ≤ R') :
    robpProb (padROBP M hR) (unifDist (Fin R' → Bool)) =
      robpProb M (unifDist (Fin R → Bool)) := by
  unfold robpProb
  have heq : robpEval (padROBP M hR) = fun x => robpEval M (takePrefixBits hR x) := by
    funext x
    exact robpEval_padROBP M hR x
  rw [heq, ← probEvent_mapDist, mapDist_takePrefixBits_unif hR]

/-- Embed an `ROBP W L` into a wider state space `W' ≥ W` (keeping unused states inert). -/
def widenROBP {W W' L : Nat} (M : ROBP W L) (hW : W ≤ W') : ROBP W' L where
  start := ⟨M.start.1, lt_of_lt_of_le M.start.isLt hW⟩
  step i st bit :=
    if hst : st.1 < W then
      let nxt := M.step i ⟨st.1, hst⟩ bit
      ⟨nxt.1, lt_of_lt_of_le nxt.isLt hW⟩
    else st
  acc st := if hst : st.1 < W then M.acc ⟨st.1, hst⟩ else false

private theorem widenROBP_runFrom {W W' L : Nat} (M : ROBP W L) (hW : W ≤ W')
    (s : Fin W) (k m : Nat) (hkm : k + m ≤ L) (bits : Fin m → Bool) :
    robpRunFrom (widenROBP M hW) ⟨s.1, lt_of_lt_of_le s.isLt hW⟩ k m hkm bits =
      ⟨(robpRunFrom M s k m hkm bits).1,
        lt_of_lt_of_le (robpRunFrom M s k m hkm bits).isLt hW⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp only [robpRunFrom]
      rw [ih (by omega)]
      dsimp only [widenROBP]
      simp only [(robpRunFrom M s k m (by omega) _).isLt, ↓reduceDIte]

/-- Widening an ROBP preserves evaluation and acceptance probability identically. -/
theorem robpProb_widenROBP {W W' L : Nat} (M : ROBP W L) (hW : W ≤ W')
    (D : NisanZuckermanExtractorCore.Dist (Fin L → Bool)) :
    robpProb (widenROBP M hW) D = robpProb M D := by
  unfold robpProb
  have heq : robpEval (widenROBP M hW) = robpEval M := by
    funext x
    unfold robpEval
    change (widenROBP M hW).acc
      (robpRunFrom (widenROBP M hW) ⟨M.start.1, lt_of_lt_of_le M.start.isLt hW⟩ 0 L (by omega) x) =
      M.acc (robpRunFrom M M.start 0 L (by omega) x)
    rw [widenROBP_runFrom]
    dsimp only [widenROBP]
    simp only [(robpRunFrom M M.start 0 L (by omega) x).isLt, ↓reduceDIte]
  rw [heq]

/-- **One-Sided Error `RL` Branching Program for `USTCON` (`ustconROBP_hasOneSidedError`):**
For `L = utsBlockLen n (2 ^ b)`, `ustconROBP G s t L` satisfies `HasOneSidedError` (`≥ 1/2` when
`s` and `t` are connected, `= 0` when disconnected) with width `2 ^ ustconSpaceBits n b`. -/
theorem ustconROBP_hasOneSidedError {n b : Nat} (hn : 1 ≤ n) (hb : 1 ≤ b)
    (G : PortGraph n (2 ^ b)) (s t : Fin n) :
    HasOneSidedError (ustconROBP G s t (utsBlockLen n (2 ^ b)))
      (by classical exact decide (Reachable G.toUndirGraph s t)) := by
  classical
  have hrl := akllr79_ustcon_in_rl hn Nat.one_le_two_pow G s t 1
  dsimp only at hrl
  rw [one_mul] at hrl
  rw [HasOneSidedError, robpProb_ustconROBP_eq_hitProbPort hb G s t]
  by_cases hreach : Reachable G.toUndirGraph s t
  · simp only [hreach, decide_true, ↓reduceIte]
    have hcomp := hrl.2.1 hreach
    norm_num at hcomp
    exact hcomp
  · simp only [hreach, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact hrl.1 hreach

/-- **Bounded-Error (`3/4 ≥ 2/3` vs. `0 ≤ 1/3`) Branching Program for `USTCON`
(`ustconROBP_hasBoundedError`):**
Running `2` independent AKLLR blocks (`L = 2 * utsBlockLen n (2 ^ b)`) boosts completeness to
`≥ 3/4 ≥ 2/3` while retaining `0 ≤ 1/3` soundness, giving `HasBoundedError`. -/
theorem ustconROBP_hasBoundedError {n b : Nat} (hn : 1 ≤ n) (hb : 1 ≤ b)
    (G : PortGraph n (2 ^ b)) (s t : Fin n) :
    HasBoundedError (ustconROBP G s t (2 * utsBlockLen n (2 ^ b)))
      (by classical exact decide (Reachable G.toUndirGraph s t)) := by
  classical
  have hrl := akllr79_ustcon_in_rl hn Nat.one_le_two_pow G s t 2
  dsimp only at hrl
  rw [HasBoundedError, robpProb_ustconROBP_eq_hitProbPort hb G s t]
  by_cases hreach : Reachable G.toUndirGraph s t
  · simp only [hreach, decide_true, ↓reduceIte]
    have hcomp := hrl.2.1 hreach
    norm_num at hcomp
    linarith
  · simp only [hreach, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hrl.1 hreach]
    norm_num

/-- **AKLLR + Nisan (`1992`) Deterministic Space-Bounded `USTCON` Simulation
(`akllr79_ustcon_nisan_deterministic_sim`):**
For every `2^b`-regular `PortGraph n (2 ^ b)` (`1 ≤ n, 1 ≤ b`), letting `S = ustconSpaceBits n b =
(Nat.log 2 n + 1) + 1 + b` and `L = 2 * utsBlockLen n (2 ^ b)`, for any horizon exponent `d` with
`L * b ≤ 2 ^ d` (e.g., `d = Nat.log 2 (L * b) + 1 = O(log n + b)`), Nisan's explicit
`(7 * S + 3 * d + 20) * (1 + 3 * d)`-bit PRG (`O((log n + b)^2)` seed bits!) deterministically
decides `USTCON` on `(G, s, t)` via `detEnumPRG`. -/
theorem akllr79_ustcon_nisan_deterministic_sim {n b d : Nat} (hn : 1 ≤ n) (hb : 1 ≤ b)
    (G : PortGraph n (2 ^ b)) (s t : Fin n)
    (hd : (2 * utsBlockLen n (2 ^ b)) * b ≤ 2 ^ d) :
    let S := ustconSpaceBits n b
    let k := 7 * S + 3 * d + 20
    let M : RandSpaceStepMachine S (2 ^ d) :=
      padROBP (ustconROBP G s t (2 * utsBlockLen n (2 ^ b))) hd
    let G_nisan : (Fin (nisanSeedLen k d) → Bool) → (Fin (2 ^ d) → Bool) :=
      fun seed => takePrefixBits (Nat.le_mul_of_pos_right (2 ^ d) (by omega : 0 < k))
        (nisanPRG k d seed)
    nisanSeedLen k d = (7 * S + 3 * d + 20) * (1 + 3 * d) ∧
    SimulatesWithPRG G_nisan M (by classical exact decide (Reachable G.toUndirGraph s t)) ∧
    detEnumPRG G_nisan M = (by classical exact decide (Reachable G.toUndirGraph s t)) := by
  classical
  intro S k M G_nisan
  obtain ⟨hlen, hsim⟩ := nisan_deterministic_space_sim S d
  have hberr : HasBoundedError M (decide (Reachable G.toUndirGraph s t)) := by
    have h0 := ustconROBP_hasBoundedError hn hb G s t
    unfold HasBoundedError at h0 ⊢
    rw [robpProb_padROBP_unif]
    exact h0
  obtain ⟨hs, hd_eq⟩ := hsim M (decide (Reachable G.toUndirGraph s t)) hberr
  exact ⟨hlen, hs, hd_eq⟩

/-- **AKLLR + Nisan–Zuckerman (`1996`) Linear-Randomness `USTCON` Simulation
(`akllr79_ustcon_nz_linear_randomness`):**
For every stretch exponent `c ≥ 1`, there exist constants `C, S₀ ≥ 1` such that whenever
`S ≥ max S₀ (ustconSpaceBits n b)` and `utsBlockLen n (2 ^ b) * b ≤ S ^ c`, Nisan–Zuckerman's
`O(S)`-seed PRG `nzPRG c S` uses `≤ C * S` random bits and preserves a `≥ 5/12` vs. `≤ 1/12`
acceptance gap on the widened/padded AKLLR `USTCON` branching program `M`. -/
theorem akllr79_ustcon_nz_linear_randomness (c : Nat) (hc : 1 ≤ c) :
    ∃ C S₀ : Nat, 1 ≤ C ∧ 1 ≤ S₀ ∧
      ∀ {n b S : Nat}, 1 ≤ n → 1 ≤ b → S₀ ≤ S →
        (hS : ustconSpaceBits n b ≤ S) →
        (hL : utsBlockLen n (2 ^ b) * b ≤ S ^ c) →
        ∀ (G : PortGraph n (2 ^ b)) (s t : Fin n),
          let M : RandSpaceStepMachine S (S ^ c) :=
            widenROBP (padROBP (ustconROBP G s t (utsBlockLen n (2 ^ b))) hL)
              (Nat.pow_le_pow_right (by omega) hS)
          nzPRGSeedLen c S ≤ C * S ∧
          if (by classical exact decide (Reachable G.toUndirGraph s t)) = true then
            (5 : ℚ) / 12 ≤
              robpProb M (mapDist (nzPRG c S) (unifDist (Fin (nzPRGSeedLen c S) → Bool)))
          else
            robpProb M (mapDist (nzPRG c S) (unifDist (Fin (nzPRGSeedLen c S) → Bool))) ≤
              (1 : ℚ) / 12 := by
  classical
  obtain ⟨C, S₀, hC, hS0, hrl_nz⟩ := rl_linear_randomness_sim c hc
  refine ⟨C, S₀, hC, hS0, fun {n b S} hn hb hS0_le hS hL G s t => ?_⟩
  intro M
  obtain ⟨hseed, hsim⟩ := hrl_nz S hS0_le
  have h1err : HasOneSidedError M (decide (Reachable G.toUndirGraph s t)) := by
    have h0 := ustconROBP_hasOneSidedError hn hb G s t
    unfold HasOneSidedError at h0 ⊢
    rw [robpProb_widenROBP, robpProb_padROBP_unif]
    exact h0
  exact ⟨hseed, hsim M (decide (Reachable G.toUndirGraph s t)) h1err⟩

end ROBPCompilation

/-! ## Section 2: Space-Complexity Landscape (`SelfReduciblePSPACE` & `SATTimeSpaceTradeoff`) -/

section SpaceLandscapeBridge

/-- **One-Sided Random-Walk Reachability vs. Universal `QBF` Spoofing & Indirect-Diagonalization
Time-Space Tradeoffs (`akllr79_space_landscape_bridge`):**
Places AKLLR (1979) inside the space-complexity hierarchy alongside `SpaceBoundedPRGNisanZuckermanAtlas`,
`SelfReduciblePSPACE`, and `SATTimeSpaceTradeoff`:
1. **`L ⊆ NL ⊆ NC^2` & `InBM_L ⊆ InBM_P ∩ InBM_PSPACE`** (from `SpaceBoundedPRGNisanZuckermanAtlas`).
2. **Undirected vs. Directed Random-Walk Phase Transition:** `USTCON` admits a one-sided
   `O(log(n d))`-space `RL` random walk (`akllr79_ustcon_in_rl`), whereas the directed reset chain
   requires `2^(n + 1) - 2 ≥ 2^n` expected hitting steps (`akllr79_directed_lollipop_exp_hitting`).
3. **Existential Witness vs. Universal Spoofing Contrast (`SelfReduciblePSPACE`):**
   just as a single satisfying assignment witnesses an existential `SAT` formula
   (`sat_one_branch_witness`) and a single walk hitting `t` witnesses `USTCON` with zero false
   positives, any `< 2^n`-query universal `QBF` tester is spoofed (`universal_one_sided_spoofing_barrier`).
4. **Time-Space Indirect Diagonalization (`SATTimeSpaceTradeoff`):**
   one- and two-round Fortnow–Lipton refutations (`D^2 c (c + ε) < 2`, `D^3 c^2 (c + ε) < 2`)
   alongside the `c ≥ 2` finite-round ceiling barrier (`indirect_diag_ceiling_barrier`). -/
theorem akllr79_space_landscape_bridge :
    (∀ L : List Bool → Bool,
      VLVNLSecondOrder.InL L → VLVNLSecondOrder.InNL L ∧ VLVNLSecondOrder.InNC2Circuit L) ∧
    (∀ {n d : Nat}, 1 ≤ n → 1 ≤ d → ∀ (G : PortGraph n d) (s t : Fin n) (k : Nat),
      let L := k * utsBlockLen n d
      (¬ Reachable G.toUndirGraph s t → hitProbPort G s t L = 0) ∧
      (Reachable G.toUndirGraph s t → 1 - (1 / 2 : ℚ) ^ k ≤ hitProbPort G s t L)) ∧
    (∀ n : Nat, 1 ≤ n →
      chainHitTime (directedResetChain n) (directedResetChain_reach n) ⟨0, by omega⟩ =
        (2 : ℚ) ^ (n + 1) - 2 ∧
      ∀ L : Nat, L < 2 ^ (n - 1) →
        (directedHitCount n L : ℚ) / (2 : ℚ) ^ L < 1 / 2) ∧
    ((∀ (qs : List Bool), (∀ q ∈ qs, q = true) →
        ∀ (f : FiniteSearch.Formula qs.length) (a : FiniteSearch.Assignment qs.length),
          f.eval a = true → SelfReduciblePSPACE.evalQBF qs f = true) ∧
      (∀ (qs : List Bool), (∀ q ∈ qs, q = false) →
        ∀ (Q : List (FiniteSearch.Assignment qs.length)), Q.length < 2 ^ qs.length →
          ∃ s : FiniteSearch.Assignment qs.length,
            SelfReduciblePSPACE.evalQBF qs (SelfReduciblePSPACE.avoidSecret s) = false ∧
            SelfReduciblePSPACE.evalQBF qs (SelfReduciblePSPACE.tautFormula qs.length) = true ∧
            (∀ a ∈ Q,
              (SelfReduciblePSPACE.avoidSecret s).eval a =
                (SelfReduciblePSPACE.tautFormula qs.length).eval a ∧
              SelfReduciblePSPACE.qbfLocalTest SelfReduciblePSPACE.spoofTrue []
                (SelfReduciblePSPACE.restrictPath (SelfReduciblePSPACE.avoidSecret s) a) = true))) ∧
    ((∀ {Lang : Type} (sys : SATTimeSpaceTradeoff.TimeSpaceSystem Lang) {c ε : ℚ},
        0 ≤ c → 0 ≤ ε → SATTimeSpaceTradeoff.SATInDTIMESpace sys c ε →
        sys.D ^ 2 * c * (c + ε) < 2 → False) ∧
      (∀ {Lang : Type} (sys : SATTimeSpaceTradeoff.TimeSpaceSystem Lang) {c ε : ℚ},
        0 ≤ c → 0 ≤ ε → SATTimeSpaceTradeoff.SATInDTIMESpace sys c ε →
        sys.D ^ 3 * c ^ 2 * (c + ε) < 2 → False) ∧
      (∀ D c ε a₀ : ℚ, 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
        (∀ r : Nat, a₀ ≤ SATTimeSpaceTradeoff.iterOneRoundExp D c ε a₀ r) ∧
        (∀ r : Nat, a₀ ≤ SATTimeSpaceTradeoff.iterTwoRoundExp D c ε a₀ r))) := by
  refine ⟨fun L hL => ⟨VLVNLSecondOrder.inL_subset_inNL L hL,
      VLVNLSecondOrder.inNL_subset_inNC2Circuit L (VLVNLSecondOrder.inL_subset_inNL L hL)⟩,
    fun hn hd G s t k => by
      have h := akllr79_ustcon_in_rl hn hd G s t k
      exact ⟨h.1, h.2.1⟩,
    fun n hn => by
      have h := akllr79_directed_lollipop_exp_hitting n hn
      exact ⟨h.1, fun L hL => (h.2.2 L).2 hL⟩,
    ⟨fun qs hq f a ha => SelfReduciblePSPACE.sat_one_branch_witness qs hq f a ha,
     fun qs hq Q hQ => by
       obtain ⟨s, h1, h2, h3, _, _⟩ :=
         SelfReduciblePSPACE.universal_one_sided_spoofing_barrier qs hq Q hQ
       exact ⟨s, h1, h2, h3⟩⟩,
    ⟨fun {_} sys {_ _} hc hε hsat hexp =>
       SATTimeSpaceTradeoff.one_round_indirect_diag_contradiction sys hc hε hsat hexp,
     fun {_} sys {_ _} hc hε hsat hexp =>
       SATTimeSpaceTradeoff.two_round_indirect_diag_contradiction sys hc hε hsat hexp,
     fun D c ε a₀ hD hc hε ha => by
       have h := SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier D c ε a₀ hD hc hε ha
       exact ⟨h.1, h.2.1⟩⟩⟩

end SpaceLandscapeBridge

/-! ## Section 3: Non-Uniform Advice & Obliviousness (`ConstructiveKarpLipton` & `ObliviousTMCircuitPF79Atlas`) -/

section AdviceAndObliviousBridge

/-- **Non-Uniform Oblivious Advice Bridge (`akllr79_advice_and_oblivious_bridge`):**
Unites AKLLR (1979)'s `USTCON ∈ L/poly` (a single input-independent oblivious universal traversal
sequence `U` of length `≤ 12 d^2 n^3 (⌊log₂(n d)⌋ + 1)` deciding connectivity across all
`d`-regular `n`-vertex port graphs in `O(log(n d))` space) with two published non-uniformity and
obliviousness landmarks from the same 1979 era:
1. **`ConstructiveKarpLipton`:** `InP L → InPPoly L` (`inP_implies_inPPoly`) and the explicit
   diagonal language outside `P/poly` (`diagonalHardLang_not_inPPoly`), contrasting uniform
   non-uniformity inclusions (`USTCON ∈ L/poly`, `P ⊆ P/poly`) with constructive counting bounds.
2. **`ObliviousTMCircuitPF79Atlas` (Pippenger–Fischer 1979):** every `k`-tape `T`-step Turing
   machine has an input-independent oblivious `O(T log T)` cell program and `O(T log T)` circuit,
   and every polynomial-time `k`-tape machine lies in `InPPoly` (`multitape_polytime_in_ppoly`). -/
theorem akllr79_advice_and_oblivious_bridge :
    (∀ n d : Nat, 1 ≤ n → 1 ≤ d →
      ∃ U : List (Fin d),
        U.length = utsAllLen n d ∧
        U.length ≤ 12 * d ^ 2 * n ^ 3 * (Nat.log 2 (n * d) + 1) ∧
        n * (U.length + 1) * 2 ≤ 2 ^ walkSpaceBits n U.length ∧
        ∀ (G : PortGraph n d) (s t : Fin n),
          walkCheckU G t s U = true ↔ Reachable G.toUndirGraph s t) ∧
    (∀ {L : SATCertificate.Word → Bool},
      SATCertificate.InP L → ConstructiveKarpLipton.InPPoly L) ∧
    (¬ ConstructiveKarpLipton.InPPoly ConstructiveKarpLipton.diagonalHardLang) ∧
    (∀ {k : Nat} {Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
      (M : PippengerFischerObliviousTMCore.MultiTapeTM k Q Γ)
      (T : Nat → Nat) (L : OracleCircuit.Word → Bool) (c e : Nat),
      (∀ n, T n ≤ c * (n + 1) ^ e) →
      (∀ x, L x = M.accepts x (T x.length)) →
      ConstructiveKarpLipton.InPPoly L) ∧
    (∀ {k : Nat} {Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
      (M : PippengerFischerObliviousTMCore.MultiTapeTM k Q Γ) (T : Nat),
      ∃ P : List (PippengerFischerBlockShiftSimulation.PInstr k Q Γ),
        P.length ≤ (103 * k + 2) * T * (Nat.log 2 T + 1) ∧
        ∀ x : OracleCircuit.Word,
          (PippengerFischerObliviousTMCore.runProg P
            (PippengerFischerObliviousTMCore.initMem
              (PippengerFischerBlockShiftSimulation.pfInit M x.length) x) .st).1 =
            (M.run x T).state) :=
  ⟨akllr79_ustcon_in_l_poly,
   fun hP => ConstructiveKarpLipton.inP_implies_inPPoly hP,
   ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
   fun M T L c e hT hL => ObliviousTMCircuitPF79Atlas.multitape_polytime_in_ppoly M T L c e hT hL,
   fun M T => (ObliviousTMCircuitPF79Atlas.pippenger_fischer_atlas M).2.1 T⟩

end AdviceAndObliviousBridge

/-! ## Section 4: Grand Capstone Atlas & Four-Barrier Situating (`GrandBarrierSynthesis`) -/

section GrandCapstone

/-- **AKLLR (1979) Random Walks, Cover Time, `USTCON`, & Universal Traversal Sequences Grand
Capstone Atlas (`akllr79_random_walk_uts_grand_atlas`):**
Master unconditional synthesis of the entire Aleliunas–Karp–Lipton–Lovász–Rackoff (FOCS 1979)
formalization and its verified bridges:
1. **Adjacent-Edge Commute Bound & Exact Bridge Equality (M1):**
   `commuteTime G _ _ u v ≤ numDarts G` (hence `≤ 2 * |E|`) for every adjacent edge `{u, v}` in a
   connected undirected graph, with exact equality `= 2 * (n - 1)` on every edge of `P_n`.
2. **Spanning-Tree Cover-Time Bound (M2):**
   `coverTime G _ _ s ≤ (n - 1) * numDarts G` (and `< n ^ 3` for simple graphs with `2 ≤ n`).
3. **Polynomial-Length Universal Traversal Sequences (M2):**
   existence of `U` of length `≤ 12 * d^2 * n^3 * (Nat.log 2 (n * d) + 1)` simultaneously
   universal for all connected `d`-regular port graphs of size `1 ≤ m ≤ n`.
4. **Flagship Complexity Theorems `USTCON ∈ RL` & `USTCON ∈ L/poly` (M3):**
   one-sided `O(log(n d))`-space random-walk decider and zero-error `O(log(n d))`-space
   polynomial-advice decider.
5. **Exact Concrete Witnesses & Directed Exponential Sharpness (M3):**
   exact hitting/commute/cover values on `K_3`, `P_4`, `C_4`; kernel-verified concrete UTSs
   `uts32` (length 6) and `uts42` (length 14); and the directed reset chain with exact hitting
   time `2^(n + 1) - 2 ≥ 2^n`.
6. **Space-Bounded `ROBP` Derandomization Bridges (Section 1):**
   exact `ROBP` compilation of `USTCON`, Nisan (`1992`) deterministic `O((S + d) * d)`-seed
   simulation, and Nisan–Zuckerman (`1996`) `O(S)`-seed linear-randomness simulation. -/
theorem akllr79_random_walk_uts_grand_atlas :
    -- (1) Adjacent-edge commute bound ≤ 2|E| and exact path equality:
    ((∀ {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v) (hconn : IsConnected G)
        {u v : Fin n}, Adj G u v → commuteTime G hdeg hconn u v ≤ (numDarts G : ℚ)) ∧
      (∀ (n : Nat) (hn : 2 ≤ n) (i : Nat) (hi : i + 1 < n),
        commuteTime (pathGraph n hn) (pathGraph_deg_pos n hn) (pathGraph_connected n hn)
          ⟨i, by omega⟩ ⟨i + 1, hi⟩ = (2 * (n - 1) : ℚ))) ∧
    -- (2) Spanning-tree cover-time upper bound ≤ 2|E|(n - 1) and < n^3 for simple graphs:
    ((∀ {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v) (hconn : IsConnected G)
        (s : Fin n),
        coverTime G hdeg hconn s ≤ ((n - 1 : Nat) : ℚ) * (numDarts G : ℚ)) ∧
      (∀ {n : Nat} (G : UndirGraph n) (hdeg : ∀ v, 0 < G.deg v)
        (hconn : IsConnected G) (hs : IsSimple G) (s : Fin n),
        coverTime G hdeg hconn s < (n : ℚ) ^ 3)) ∧
    -- (3) Simultaneous polynomial-length UTS existence:
    (∀ n d : Nat, 1 ≤ n → 1 ≤ d →
      ∃ U : List (Fin d),
        U.length = utsAllLen n d ∧
        U.length ≤ 12 * d ^ 2 * n ^ 3 * (Nat.log 2 (n * d) + 1) ∧
        ∀ m : Nat, 1 ≤ m → m ≤ n → IsUniversalTraversalSeq m d U) ∧
    -- (4) USTCON ∈ RL and USTCON ∈ L/poly:
    ((∀ {n d : Nat}, 1 ≤ n → 1 ≤ d → ∀ (G : PortGraph n d) (s t : Fin n) (k : Nat),
        let L := k * utsBlockLen n d
        (¬ Reachable G.toUndirGraph s t → hitProbPort G s t L = 0) ∧
        (Reachable G.toUndirGraph s t → 1 - (1 / 2 : ℚ) ^ k ≤ hitProbPort G s t L)) ∧
      (∀ n d : Nat, 1 ≤ n → 1 ≤ d →
        ∃ U : List (Fin d),
          U.length = utsAllLen n d ∧
          U.length ≤ 12 * d ^ 2 * n ^ 3 * (Nat.log 2 (n * d) + 1) ∧
          ∀ (G : PortGraph n d) (s t : Fin n),
            walkCheckU G t s U = true ↔ Reachable G.toUndirGraph s t)) ∧
    -- (5) Concrete K_3 / P_4 / C_4 / UTS(3,2) / UTS(4,2) & directed exponential separation:
    (coverTime completeK3 completeK3_deg_pos completeK3_connected 0 = 3 ∧
      coverTime (pathGraph 4 (by omega)) (pathGraph_deg_pos 4 (by omega))
        (pathGraph_connected 4 (by omega)) 0 = 9 ∧
      coverTime cycleC4 cycleC4_deg_pos cycleC4_connected 0 = 6 ∧
      IsUniversalTraversalSeq 3 2 uts32 ∧
      IsUniversalTraversalSeq 4 2 uts42 ∧
      (∀ n : Nat, 1 ≤ n →
        chainHitTime (directedResetChain n) (directedResetChain_reach n) ⟨0, by omega⟩ =
          (2 : ℚ) ^ (n + 1) - 2 ∧
        (2 : ℚ) ^ n ≤
          chainHitTime (directedResetChain n) (directedResetChain_reach n) ⟨0, by omega⟩)) ∧
    -- (6) ROBP compilation + Nisan (1992) deterministic simulation + NZ (1996) linear randomness:
    ((∀ {n b d : Nat}, 1 ≤ n → 1 ≤ b → ∀ (G : PortGraph n (2 ^ b)) (s t : Fin n)
        (hd : (2 * utsBlockLen n (2 ^ b)) * b ≤ 2 ^ d),
        let S := ustconSpaceBits n b
        let k := 7 * S + 3 * d + 20
        let M : RandSpaceStepMachine S (2 ^ d) :=
          padROBP (ustconROBP G s t (2 * utsBlockLen n (2 ^ b))) hd
        let G_nisan : (Fin (nisanSeedLen k d) → Bool) → (Fin (2 ^ d) → Bool) :=
          fun seed => takePrefixBits (Nat.le_mul_of_pos_right (2 ^ d) (by omega : 0 < k))
            (nisanPRG k d seed)
        detEnumPRG G_nisan M = (by classical exact decide (Reachable G.toUndirGraph s t))) ∧
      (∀ c : Nat, 1 ≤ c →
        ∃ C S₀ : Nat, 1 ≤ C ∧ 1 ≤ S₀ ∧
          ∀ {n b S : Nat}, 1 ≤ n → 1 ≤ b → S₀ ≤ S →
            (hS : ustconSpaceBits n b ≤ S) →
            (hL : utsBlockLen n (2 ^ b) * b ≤ S ^ c) →
            ∀ (G : PortGraph n (2 ^ b)) (s t : Fin n),
              let M : RandSpaceStepMachine S (S ^ c) :=
                widenROBP (padROBP (ustconROBP G s t (utsBlockLen n (2 ^ b))) hL)
                  (Nat.pow_le_pow_right (by omega) hS)
              nzPRGSeedLen c S ≤ C * S ∧
              if (by classical exact decide (Reachable G.toUndirGraph s t)) = true then
                (5 : ℚ) / 12 ≤
                  robpProb M (mapDist (nzPRG c S) (unifDist (Fin (nzPRGSeedLen c S) → Bool)))
              else
                robpProb M (mapDist (nzPRG c S) (unifDist (Fin (nzPRGSeedLen c S) → Bool))) ≤
                  (1 : ℚ) / 12)) := by
  refine ⟨⟨fun {_} G hdeg hconn {_ _} huv => akllr79_edge_commute_le_two_m G hdeg hconn huv,
      pathGraph_commute_eq_two_m⟩,
    ⟨fun {_} G hdeg hconn s => akllr79_cover_time_le G hdeg hconn s,
      fun {_} G hdeg hconn hs s => (akllr79_simple_cover_time_lt_cube G hdeg hconn hs s).2⟩,
    fun n d hn hd => by
      obtain ⟨U, hlen, huts⟩ := akllr79_exists_poly_uts_all_sizes n d hn hd
      exact ⟨U, hlen, hlen ▸ utsAllLen_le_poly n d hn hd, huts⟩,
    ⟨fun hn hd G s t k => by
        have h := akllr79_ustcon_in_rl hn hd G s t k
        exact ⟨h.1, h.2.1⟩,
      fun n d hn hd => by
        obtain ⟨U, hlen, hpoly, _, hdec⟩ := akllr79_ustcon_in_l_poly n d hn hd
        exact ⟨U, hlen, hpoly, hdec⟩⟩,
    ⟨completeK3_exact_times.2.2.2,
      pathP4_exact_times.2.2.2.2.2.2.2,
      cycleC4_exact_times.2.2.2.2.2,
      uts32_is_uts,
      uts42_is_uts,
      fun n hn => by
        have h := akllr79_directed_lollipop_exp_hitting n hn
        exact ⟨h.1, h.2.1⟩⟩,
    ⟨fun hn hb G s t hd => (akllr79_ustcon_nisan_deterministic_sim hn hb G s t hd).2.2,
      akllr79_ustcon_nz_linear_randomness⟩⟩

/-- **AKLLR (1979) Situated Inside the Four-Barrier Synthesis (`akllr79_situated_in_four_barriers`):**
Combines `akllr79_random_walk_uts_grand_atlas`, `akllr79_space_landscape_bridge`,
`akllr79_advice_and_oblivious_bridge`, and the constructive core & four-barrier synthesis of
`PNP.GrandBarrierSynthesis` (`unconditional_constructive_separations_choice_free` and
`four_barrier_and_escape_route_synthesis`) under `[Foundation.Entailment.Consistent
Foundation.FirstOrder.Arithmetic.Peano]`. -/
theorem akllr79_situated_in_four_barriers
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ n d : Nat, 1 ≤ n → 1 ≤ d →
      ∃ U : List (Fin d),
        U.length ≤ 12 * d ^ 2 * n ^ 3 * (Nat.log 2 (n * d) + 1) ∧
        ∀ (G : PortGraph n d) (s t : Fin n),
          walkCheckU G t s U = true ↔ Reachable G.toUndirGraph s t) ∧
    (¬ ConstructiveKarpLipton.InPPoly ConstructiveKarpLipton.diagonalHardLang) ∧
    (∀ {S invDenom : Nat → Nat} (F : NaturalProofsBarrier.PRFEnsemble S),
      NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : NaturalProofsBarrier.TruthTableProperty,
        ¬ (NaturalProofsBarrier.ConstructiveProperty P ∧
          NaturalProofsBarrier.LargeDensity P invDenom ∧
          NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    SATTimeSpaceTradeoff.SATInDTIMESpace SATTimeSpaceTradeoff.barrierModel 2 0 :=
  ⟨fun n d hn hd => by
     obtain ⟨U, _, hpoly, _, hdec⟩ := akllr79_ustcon_in_l_poly n d hn hd
     exact ⟨U, hpoly, hdec⟩,
   GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
   GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.1.1,
   GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩

end GrandCapstone

end PNP.RandomWalkMazeAKLLR79Atlas
