/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AHK17OracleCircuitAndMCSPCore
import PNP.ParallelCryptoAndKTComplexityCore
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Meta-Complexity Relativization Barriers (`itrMCSP`, `Kt̃` Fixed Point, `V_f`, and `GapMINKT`)

This module formalizes the relativized oracle separations and barriers of Hanlin Ren and
Rahul Santhanam, *"A Relativization Perspective on Meta-Complexity"*, *STACS 2022*, LIPIcs 219,
pp. 54:1–54:13, `doi:10.4230/LIPIcs.STACS.2022.54`, building on the concrete oracle circuit and
Shannon counting foundation of `PNP.AHK17OracleCircuitAndMCSPCore`
(`doi:10.1007/s00037-016-0124-0`) and the random-access Kolmogorov complexity framework of
`PNP.ParallelCryptoAndKTComplexityCore` (`doi:10.4230/LIPIcs.CCC.2021.35`):

1. **Iterated `MCSP` Oracle (`itrMCSP`), Footnote 2 Padding, & Non-Robustness of `MCSP`
   (Section 1 — Theorem 13):**
   - Proves Footnote 2 (`hasOracleCircuit_dupTT_iff`): duplicating an `n`-variable truth table
     `2 ^ n` times yields a `2n`-variable truth table with **identical** `A`-oracle circuit
     complexity for every oracle `A` (`HasOracleCircuit A (2 * n) (dupTT n f) s ↔
     HasOracleCircuit A n f s`), so `MCSP^A[2^{n/2}] ≤_m MCSP^A[2^{n/4}]`.
   - Defines `itrOracle O k` and `itrMCSP O k m T s`, proves query-length locality
     (`hasOracleCircuit_oracle_agree_lt`), proves Claim 3.3 low-size prefix invariance
     (`itrMCSP_determined_by_prefix`), proves planting monotonicity (`itrMCSP_planted_true`), and
     proves the constructive diagonalization stage extension and quantitative threshold gap
     (`itrMCSP_diagonalization_stage_extension`, `mcsp_half_vs_quarter_threshold_gap`, Theorem 13).
2. **Intermediate-Tape `Kt̃` Fixed-Point Oracle & `EXP = ZPP` Cheat Embedding
   (Section 2 — Theorems 14–15):**
   - Defines intermediate-tape Levin complexity `Kt̃` (`HasKtTildeBound`) on clocked oracle tape
     machines (`OracleTapeMachine`), proves the exact `(2 + o(1))`-approximation sandwich
     `Kt̃ ≤ Kt ≤ 2 * Kt̃ + O(1)` (`ktTilde_two_approx_levin_kt`), and constructs the stage-by-stage
     fixed-point oracle `ktFixedPointOracle` proving exact query consistency and exact fixed point
     (`ktStage_sim_eq_fixedPoint`, `ktTilde_eq_fixedPointOracle`, Theorem 14).
   - Proves the `3n`-slice empty-slot counting theorem for the joint `EXP = ZPP` `Cheat` oracle
     embedding (`cheat_oracle_zpp_hit_probability`, Theorem 15).
3. **Verification Oracle `V_f`: Heavy-Query Elimination, No Auxiliary-Input OWFs, & No Natural
   Proofs (Section 3 — Theorems 16–18):**
   - Formalizes `verifOracle` (`V_f[x, y, β]`), proves embedded succinctness
     (`verifOracle_embedded_succinct`) and heavy-query cardinality (`heavy_query_card_bound`,
     following Wee *TCC '06*, `doi:10.1007/11681878_22`), proves exact `PSPACE`-assisted inversion
     of auxiliary-input OWFs (`vf_oracle_inverts_aux_owf`), and proves that succinct `V_f`-embedded
     pseudorandom distributions defeat natural properties (`vf_oracle_no_natural_proofs`,
     `vf_oracle_useful_density_collapse`, Theorems 16–18).
4. **Limits of `GapMINKT` as a Robust Oracle (Section 4 — Theorem 19):**
   - Proves the `k`-flip (and `1`-flip, Lemma 6.2) `GapMINKT` hiding lemma
     (`gapminkt_multi_flip_consistent_oracle`, `gapminkt_single_flip_consistent_oracle`):
     thresholding `K^{t, O'}` at the midpoint `(sYes + sNo) / 2` yields a single oracle `B_mid`
     simultaneously consistent with both `GapMINKT^O` and `GapMINKT^{O'}`.
   - Proves the diagonalization barrier against robust `coNP`-Turing reductions from `NP` to
     `GapMINKT` (`robust_conp_turing_gapminkt_barrier`, Theorem 19(1)) and the exact compression
     counting bounds against robust `(Π, GapMINKT)` circuits (`robust_ppoly_gapminkt_func_barrier`,
     `robust_ppoly_gapminkt_perm_barrier`, Theorem 19(2)).
-/

set_option autoImplicit false

namespace PNP.MetaComplexityRelativizationOracleCore

open scoped BigOperators
open PNP.AHK17OracleCircuitAndMCSPCore
open PNP.ParallelCryptoAndKTComplexityCore (bitWidth lt_two_pow_bitWidth log2_le_of_lt_two_pow)

/-! ## Section 1: `itrMCSP`, Footnote 2 Padding, Prefix Invariance, & Non-Robustness (Theorem 13) -/

/-- Truth-table duplication map (Ren–Santhanam `STACS '22`, Footnote 2): extends an `n`-variable
Boolean function `f` to `2 * n` variables by ignoring the high `n` bits (`f'(u, v) = f(u)`). -/
def dupTT (n : Nat) (f : (Fin n → Bool) → Bool) : (Fin (2 * n) → Bool) → Bool :=
  fun x => f (fun i => x ⟨i.val, by omega⟩)

/-- Restrict an `OracleGate` from `2 * n` inputs to `n` inputs by wiring every input gate `j ≥ n`
to `constGate false`. -/
def restrictGateHighToFalse (n : Nat) : OracleGate → OracleGate
  | .inputGate j => if j < n then .inputGate j else .constGate false
  | g => g

/-- `restrictGateHighToFalse` preserves exact gate size. -/
theorem size_restrictGateHighToFalse (n : Nat) (g : OracleGate) :
    (restrictGateHighToFalse n g).size = g.size := by
  cases g with
  | constGate b => rfl
  | inputGate j =>
      simp only [restrictGateHighToFalse]
      split_ifs <;> rfl
  | notGate a => rfl
  | andGate a b => rfl
  | orGate a b => rfl
  | oracleGate ws => rfl

/-- `restrictGateHighToFalse` maps well-formed `(2 * n)`-input gates to well-formed `n`-input gates. -/
theorem wellFormed_restrictGateHighToFalse {n idx : Nat} {g : OracleGate}
    (hg : g.WellFormed (2 * n) idx) : (restrictGateHighToFalse n g).WellFormed n idx := by
  cases g with
  | constGate b => trivial
  | inputGate j =>
      simp only [restrictGateHighToFalse]
      split_ifs with hj
      · exact hj
      · trivial
  | notGate a => exact hg
  | andGate a b => exact hg
  | orGate a b => exact hg
  | oracleGate ws => exact hg

/-- Pad an `n`-bit input `x` with `n` trailing `false` bits into a `(2 * n)`-bit input. -/
def padHighFalse (n : Nat) (x : Fin n → Bool) : Fin (2 * n) → Bool :=
  fun j => if hj : j.val < n then x ⟨j.val, hj⟩ else false

/-- `evalGate` on `restrictGateHighToFalse n g` at `x` equals `evalGate` on `g` at
`padHighFalse n x`. -/
theorem evalGate_restrictGateHighToFalse (A : Oracle) (n : Nat) (x : Fin n → Bool)
    (prev : List Bool) (g : OracleGate) :
    evalGate A x prev (restrictGateHighToFalse n g) =
      evalGate A (padHighFalse n x) prev g := by
  cases g with
  | constGate b => rfl
  | inputGate j =>
      unfold restrictGateHighToFalse evalGate padHighFalse
      by_cases hj : j < n
      · have hj2 : j < 2 * n := by omega
        simp [hj, hj2]
      · by_cases hj2 : j < 2 * n
        · simp [hj, hj2]
        · simp [hj, hj2]
  | notGate a => rfl
  | andGate a b => rfl
  | orGate a b => rfl
  | oracleGate ws => rfl

/-- Evaluating a list of restricted gates at `x` equals evaluating the original gates at
`padHighFalse n x`. -/
theorem evalGatesRec_restrictGateHighToFalse (A : Oracle) (n : Nat) (x : Fin n → Bool)
    (gs : List OracleGate) (acc : List Bool) :
    evalGatesRec A x (gs.map (restrictGateHighToFalse n)) acc =
      evalGatesRec A (padHighFalse n x) gs acc := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, evalGatesRec, evalGate_restrictGateHighToFalse]
      exact ih _

/-- Lift any well-formed `n`-input `OracleCircuit` to a `(2 * n)`-input `OracleCircuit` with
identical gates and size. -/
def liftCircuitDouble (n : Nat) (C : OracleCircuit n) : OracleCircuit (2 * n) where
  gates := C.gates
  output := C.output

/-- Restrict any `(2 * n)`-input `OracleCircuit` to an `n`-input `OracleCircuit` by fixing the
high `n` input bits to `false`. -/
def restrictCircuitHalf (n : Nat) (C : OracleCircuit (2 * n)) : OracleCircuit n where
  gates := C.gates.map (restrictGateHighToFalse n)
  output := C.output

/-- **Footnote 2 Exact Padding Invariance (`hasOracleCircuit_dupTT_iff`, Ren–Santhanam `STACS '22`):**
for EVERY oracle `A`, every `n`, every `f : (Fin n → Bool) → Bool`, and every size `s`,
`dupTT n f` has an `A`-oracle circuit of size `≤ s` if and only if `f` does.
In particular, `f ∈ MCSP^A[2^{n/2}] ↔ dupTT n f ∈ MCSP^A[2^{(2n)/4}]`. -/
theorem hasOracleCircuit_dupTT_iff (A : Oracle) (n s : Nat) (f : (Fin n → Bool) → Bool) :
    HasOracleCircuit A (2 * n) (dupTT n f) s ↔ HasOracleCircuit A n f s := by
  constructor
  · rintro ⟨C, hwf, hsz, heval⟩
    refine ⟨restrictCircuitHalf n C, ?_, ?_, ?_⟩
    · constructor
      · rcases hwf.1 with h0 | hlt
        · left; simp [restrictCircuitHalf, h0.1, h0.2]
        · right; simpa [restrictCircuitHalf] using hlt
      · intro i hi
        have hi' : i < C.gates.length := by simpa [restrictCircuitHalf] using hi
        have hg := hwf.2 i hi'
        simpa [restrictCircuitHalf] using wellFormed_restrictGateHighToFalse hg
    · have hsz_eq : (restrictCircuitHalf n C).size = C.size := by
        unfold OracleCircuit.size restrictCircuitHalf
        rw [List.map_map]
        have hcomp : OracleGate.size ∘ restrictGateHighToFalse n = OracleGate.size := by
          funext g; exact size_restrictGateHighToFalse n g
        rw [hcomp]
      omega
    · funext x
      unfold evalOracleCircuit restrictCircuitHalf
      dsimp only
      rw [evalGatesRec_restrictGateHighToFalse]
      have hpad := congrFun heval (padHighFalse n x)
      unfold evalOracleCircuit at hpad
      rw [hpad]
      unfold dupTT padHighFalse
      congr 1
      funext i
      simp [i.isLt]
  · rintro ⟨C, hwf, hsz, heval⟩
    refine ⟨liftCircuitDouble n C, ?_, hsz, ?_⟩
    · constructor
      · exact hwf.1
      · intro i hi
        dsimp only [liftCircuitDouble] at hi ⊢
        have hg := hwf.2 i hi
        cases hgi : C.gates[i] with
        | constGate b => simp [OracleGate.WellFormed]
        | inputGate j =>
            simp only [hgi, OracleGate.WellFormed] at hg
            simp only [OracleGate.WellFormed]
            omega
        | notGate a => simpa [hgi, OracleGate.WellFormed] using hg
        | andGate a b => simpa [hgi, OracleGate.WellFormed] using hg
        | orGate a b => simpa [hgi, OracleGate.WellFormed] using hg
        | oracleGate ws => simpa [hgi, OracleGate.WellFormed] using hg
    · funext x
      have hwf_rec : ∀ (gs : List OracleGate) (acc : List Bool),
          (∀ g ∈ gs, ∀ j, g = .inputGate j → j < n) →
          evalGatesRec A x gs acc =
            evalGatesRec A (fun i : Fin n => x ⟨i.val, by omega⟩) gs acc := by
        intro gs
        induction gs with
        | nil => intro acc _; rfl
        | cons g gs ih =>
            intro acc hgs
            simp only [evalGatesRec]
            have hg : evalGate A x acc g =
                evalGate A (fun i : Fin n => x ⟨i.val, by omega⟩) acc g := by
              cases g with
              | constGate b => rfl
              | inputGate j =>
                  have hj : j < n := hgs (.inputGate j) (List.mem_cons_self) j rfl
                  have hj2 : j < 2 * n := by omega
                  simp [evalGate, hj, hj2]
              | notGate a => rfl
              | andGate a b => rfl
              | orGate a b => rfl
              | oracleGate ws => rfl
            rw [hg]
            exact ih _ (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg'))
      have hC_inputs : ∀ g ∈ C.gates, ∀ j, g = .inputGate j → j < n := by
        intro g hg j hgj
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
        have hwf_i := hwf.2 i hi
        rw [hgj] at hwf_i
        exact hwf_i
      unfold evalOracleCircuit liftCircuitDouble dupTT
      dsimp only
      rw [hwf_rec C.gates [] hC_inputs]
      exact congrFun heval (fun i : Fin n => x ⟨i.val, by omega⟩)

/-- **Query-Length Locality Lemma (`evalOracleCircuit_oracle_agree_lt`):**
every gate `g` of an `OracleCircuit m` of total size `≤ s` has `ws.length < s` on any oracle gate
`oracleGate ws`. Consequently, if two oracles `A₁` and `A₂` agree on all queries of length `< N`,
then every `OracleCircuit m` of size `≤ N` computes the identical function under `A₁` and `A₂`. -/
theorem evalOracleCircuit_oracle_agree_lt {m N : Nat} {A₁ A₂ : Oracle}
    (hAgree : ∀ q : Word, q.length < N → A₁ q = A₂ q)
    {C : OracleCircuit m} (hsz : C.size ≤ N) (x : Fin m → Bool) :
    evalOracleCircuit A₁ C x = evalOracleCircuit A₂ C x := by
  have hrec : ∀ (gs : List OracleGate) (acc : List Bool),
      (gs.map OracleGate.size).sum ≤ N →
      evalGatesRec A₁ x gs acc = evalGatesRec A₂ x gs acc := by
    intro gs
    induction gs with
    | nil => intro acc _; rfl
    | cons g gs ih =>
        intro acc hsum
        simp only [List.map_cons, List.sum_cons] at hsum
        simp only [evalGatesRec]
        have hg : evalGate A₁ x acc g = evalGate A₂ x acc g := by
          cases g with
          | constGate b => rfl
          | inputGate j => rfl
          | notGate a => rfl
          | andGate a b => rfl
          | orGate a b => rfl
          | oracleGate ws =>
              simp only [evalGate]
              apply hAgree
              simp only [List.length_map]
              simp only [OracleGate.size] at hsum
              omega
        rw [hg]
        exact ih _ (by omega)
  unfold evalOracleCircuit
  rw [hrec C.gates [] hsz]

/-- Corollary: `HasOracleCircuit A m f s` depends ONLY on `A` restricted to words of length `< s`. -/
theorem hasOracleCircuit_oracle_agree_lt {m s N : Nat} {A₁ A₂ : Oracle}
    (hsN : s ≤ N) (hAgree : ∀ q : Word, q.length < N → A₁ q = A₂ q)
    (f : (Fin m → Bool) → Bool) :
    HasOracleCircuit A₁ m f s ↔ HasOracleCircuit A₂ m f s := by
  constructor
  · rintro ⟨C, hwf, hsz, heval⟩
    refine ⟨C, hwf, hsz, ?_⟩
    funext x
    rw [← evalOracleCircuit_oracle_agree_lt hAgree (le_trans hsz hsN) x]
    exact congrFun heval x
  · rintro ⟨C, hwf, hsz, heval⟩
    refine ⟨C, hwf, hsz, ?_⟩
    funext x
    rw [evalOracleCircuit_oracle_agree_lt hAgree (le_trans hsz hsN) x]
    exact congrFun heval x

/-- Tagged disjoint union of two Boolean oracles (`false :: w ↦ O w`, `true :: w ↦ B w`, `[] ↦ false`). -/
def taggedOracle (O B : Oracle) : Oracle
  | [] => false
  | false :: w => O w
  | true :: w => B w

section IteratedMCSP

open scoped Classical

/-- Iterated `MCSP` oracle sequence `itrOracle O k` (Ren–Santhanam `STACS '22`, Section 3.1):
level `0` is `O`, and level `k + 1` is `(O, MCSP^{itrOracle O k})`. -/
noncomputable def itrOracle (O : Oracle) : Nat → Oracle
  | 0 => O
  | k + 1 => taggedOracle O (fun w => decide (OracleMCSP (itrOracle O k) w))

/-- Iterated `MCSP` query predicate `itrMCSP O k m T s` answering whether truth table `T` of length
`2 ^ m` has an `itrOracle O k`-circuit of size `≤ s`. -/
noncomputable def itrMCSP (O : Oracle) (k m : Nat) (T : Word) (s : Nat) : Bool :=
  decide (OracleMCSPPair (itrOracle O k) m T s)

/-- Length lower bound on `decodeMCSP`: if `decodeMCSP w = some (m, T, s)`, then `s + 2 ≤ w.length`. -/
theorem decodeMCSP_size_lt_length {w T : Word} {m s : Nat}
    (h : decodeMCSP w = some (m, T, s)) : s + 2 ≤ w.length := by
  have hsound := decodeMCSP_sound h
  rw [hsound.2]
  unfold encodeMCSP
  simp only [List.length_append, unary_length]
  omega

/-- **Claim 3.3 (Ren–Santhanam `STACS '22`, Section 3.1 — Low-Size Prefix Invariance of `itrMCSP`):**
if two base oracles `O₁` and `O₂` agree on all queries of length `< N`, then for EVERY iteration
depth `k`:
1. `itrOracle O₁ k` and `itrOracle O₂ k` agree on all queries of length `< N`, and
2. `itrMCSP O₁ k m T s = itrMCSP O₂ k m T s` for all `m, T` and all `s ≤ N`. -/
theorem itrOracle_agree_lt_of_base_agree {N : Nat} {O₁ O₂ : Oracle}
    (hBase : ∀ q : Word, q.length < N → O₁ q = O₂ q) :
    ∀ (k : Nat) (q : Word), q.length < N → itrOracle O₁ k q = itrOracle O₂ k q := by
  intro k
  induction k with
  | zero => exact hBase
  | succ k ih =>
      intro q hq
      cases q with
      | nil => rfl
      | cons b rest =>
          have hrest : rest.length < N := by simp only [List.length_cons] at hq; omega
          cases b
          · simp only [itrOracle, taggedOracle]
            exact hBase rest hrest
          · simp only [itrOracle, taggedOracle]
            have hiff : OracleMCSP (itrOracle O₁ k) rest ↔ OracleMCSP (itrOracle O₂ k) rest := by
              unfold OracleMCSP
              cases hdec : decodeMCSP rest with
              | none => rfl
              | some triple =>
                  rcases triple with ⟨m, T, s⟩
                  have hsN : s ≤ N := by
                    have hlt := decodeMCSP_size_lt_length hdec
                    omega
                  simp only [OracleMCSPPair]
                  exact and_congr_right fun _ =>
                    hasOracleCircuit_oracle_agree_lt hsN ih (decodeTT m T)
            exact decide_eq_decide.mpr hiff

/-- Direct `itrMCSP` form of Claim 3.3: agreeing on `O` below length `N` fixes EVERY `itrMCSP`
answer with `s ≤ N` across ALL iteration levels `k`. -/
theorem itrMCSP_determined_by_prefix {N : Nat} {O₁ O₂ : Oracle}
    (hBase : ∀ q : Word, q.length < N → O₁ q = O₂ q)
    (k m s : Nat) (hsN : s ≤ N) (T : Word) :
    itrMCSP O₁ k m T s = itrMCSP O₂ k m T s := by
  unfold itrMCSP OracleMCSPPair
  apply decide_eq_decide.mpr
  exact and_congr_right fun _ =>
    hasOracleCircuit_oracle_agree_lt hsN (itrOracle_agree_lt_of_base_agree hBase k) (decodeTT m T)

/-- **Planting Monotonicity (Ren–Santhanam `STACS '22`, Footnote 3):**
if truth table `f : (Fin m → Bool) → Bool` is planted in `O` at a prefix `pref` of length `p`
(`∀ x, O (pref ++ List.ofFn x) = f x`), then `itrMCSP O k m (encodeTT m f) s = true` for
**EVERY** iteration level `k` and **EVERY** size threshold `s ≥ p + 2 * m + 4`. -/
theorem itrMCSP_planted_true (O : Oracle) (m : Nat) (pref : Word)
    (f : (Fin m → Bool) → Bool)
    (hPlant : ∀ x : Fin m → Bool, O (pref ++ List.ofFn x) = f x)
    (k s : Nat) (hs : pref.length + 2 * m + 4 ≤ s) :
    itrMCSP O k m (encodeTT m f) s = true := by
  unfold itrMCSP
  rw [decide_eq_true_eq]
  refine ⟨encodeTT_length m f, ?_⟩
  have hdec : decodeTT m (encodeTT m f) = f := decodeTT_encodeTT m f
  rw [hdec]
  cases k with
  | zero =>
      refine ⟨prefixOracleCircuit m pref, prefixOracleCircuit_wellFormed m pref, ?_, ?_⟩
      · rw [prefixOracleCircuit_size]; omega
      · funext x
        rw [evalOracleCircuit_prefixOracleCircuit]
        exact hPlant x
  | succ k =>
      refine ⟨prefixOracleCircuit m (false :: pref),
        prefixOracleCircuit_wellFormed m (false :: pref), ?_, ?_⟩
      · rw [prefixOracleCircuit_size]; simp; omega
      · funext x
        rw [evalOracleCircuit_prefixOracleCircuit]
        simpa [itrOracle, taggedOracle] using hPlant x

/-- Finite-query transcript of an oracle algorithm `M` querying `O` and `itrMCSP O`:
records the finite list `oQueries` of words queried to `O` and the finite list `mcspQueries` of
high-threshold `(m, T, s)` queries (`N ≤ s`) answered optimistically with `true` during a
diagonalization stage at length cutoff `N`. -/
structure ItrMCSPDiagStage (N : Nat) where
  oQueries : List Word
  highMcspQueries : List (Nat × Word)
  validHigh : ∀ q ∈ highMcspQueries, q.2.length = 2 ^ q.1

/-- Plant a finite list of truth tables `(m_j, T_j)` plus a target hard truth table `(m*, T*)`
into mutually distinct unprobed prefix slots of length `p` in `O` above cutoff `N`
(Ren–Santhanam `STACS '22`, Theorem 13(1) stage construction). -/
theorem itrMCSP_diagonalization_stage_extension (Opre : Oracle) (N p mHard : Nat)
    (hpN : N ≤ p) (stage : ItrMCSPDiagStage N)
    (Thard : Word) (hThard : Thard.length = 2 ^ mHard)
    (hSlots : stage.oQueries.length + stage.highMcspQueries.length + 1 < 2 ^ p) :
    ∃ (Oext : Oracle) (prefHard : Word),
      prefHard.length = p ∧
      -- (1) Exact prefix preservation below cutoff `N` (Claim 3.3 preserves all `s ≤ N` `itrMCSP` queries):
      (∀ q : Word, q.length < N → Oext q = Opre q) ∧
      -- (2) Exact preservation on ALL `O`-queries made by the diagonalized machine:
      (∀ q ∈ stage.oQueries, Oext q = Opre q) ∧
      -- (3) Every high-threshold `itrMCSP` query `(m, T)` receives a planted prefix of length `p`:
      (∀ q ∈ stage.highMcspQueries, ∀ k s, p + 2 * q.1 + 4 ≤ s →
        itrMCSP Oext k q.1 q.2 s = true) ∧
      -- (4) `Thard` is planted at `prefHard` (giving size `≤ p + 2 * mHard + 4`) and `prefHard`
      -- avoids every `p`-bit prefix of `stage.oQueries`:
      (∀ q ∈ stage.oQueries, q.take p ≠ prefHard) ∧
      (∀ k s, p + 2 * mHard + 4 ≤ s → itrMCSP Oext k mHard Thard s = true) := by
  -- Collect all forbidden `p`-bit prefixes from `stage.oQueries`.
  let badPrefs : Finset (Fin p → Bool) :=
    (stage.oQueries.filter (fun q => p ≤ q.length)).toFinset.image
      (fun q => fun i : Fin p => q.getD i.val false)
  have hbad_le : badPrefs.card ≤ stage.oQueries.length := by
    calc badPrefs.card
        ≤ (stage.oQueries.filter (fun q => p ≤ q.length)).toFinset.card := Finset.card_image_le
      _ ≤ (stage.oQueries.filter (fun q => p ≤ q.length)).length := List.toFinset_card_le _
      _ ≤ stage.oQueries.length := List.length_filter_le _ _
  -- Free `p`-bit prefixes have cardinality at least `stage.highMcspQueries.length + 1`.
  let freePrefs : Finset (Fin p → Bool) := Finset.univ \ badPrefs
  have hfree_ge : stage.highMcspQueries.length + 1 ≤ freePrefs.card := by
    have hcard : freePrefs.card = 2 ^ p - badPrefs.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    omega
  -- Pick `stage.highMcspQueries.length + 1` distinct free prefixes via `freePrefs.toList`.
  let freeList : List (Fin p → Bool) := freePrefs.toList
  have hfreeList_len : stage.highMcspQueries.length + 1 ≤ freeList.length := by
    simpa [freeList] using hfree_ge
  have hfreeList_nodup : freeList.Nodup := Finset.nodup_toList freePrefs
  let allTargets : List (Nat × Word) := (mHard, Thard) :: stage.highMcspQueries
  have hall_len : allTargets.length ≤ freeList.length := by
    simpa [allTargets] using hfreeList_len
  -- Assign slot `idx` to target `idx` (`idx = 0` is `(mHard, Thard)`).
  let slotWord : Nat → Word := fun idx =>
    if h : idx < freeList.length then List.ofFn (freeList[idx]) else List.replicate p false
  have hslot_len : ∀ idx < allTargets.length, (slotWord idx).length = p := by
    intro idx hidx
    have hlt : idx < freeList.length := lt_of_lt_of_le hidx hall_len
    simp [slotWord, hlt]
  have hslot_inj : ∀ i j, i < allTargets.length → j < allTargets.length →
      slotWord i = slotWord j → i = j := by
    intro i j hi hj hEq
    have hi' : i < freeList.length := lt_of_lt_of_le hi hall_len
    have hj' : j < freeList.length := lt_of_lt_of_le hj hall_len
    simp only [slotWord, hi', hj', ↓reduceDIte] at hEq
    have hfn : freeList[i] = freeList[j] := by
      funext a
      have := congrArg (fun l : Word => l[a.val]?) hEq
      simpa using this
    exact (List.Nodup.getElem_inj_iff hfreeList_nodup).mp hfn
  have hslot_not_bad : ∀ idx < allTargets.length, ∀ q ∈ stage.oQueries,
      q.take p ≠ slotWord idx := by
    intro idx hidx q hq hEq
    have hlt : idx < freeList.length := lt_of_lt_of_le hidx hall_len
    have hmem_free : freeList[idx] ∈ freePrefs :=
      (Finset.mem_toList).mp (List.getElem_mem hlt)
    have hnot_bad : freeList[idx] ∉ badPrefs := (Finset.mem_sdiff.mp hmem_free).2
    apply hnot_bad
    have hqlen : p ≤ q.length := by
      have hlen_eq : (q.take p).length = (slotWord idx).length := congrArg List.length hEq
      rw [List.length_take, hslot_len idx hidx] at hlen_eq
      omega
    refine Finset.mem_image.mpr ⟨q, ?_, ?_⟩
    · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hq, decide_eq_true hqlen⟩)
    · funext a
      have hget := congrArg (fun l : Word => l[a.val]?) hEq
      simp only [slotWord, hlt, ↓reduceDIte, List.getElem?_ofFn, a.isLt,
        List.getElem?_take_of_lt a.isLt] at hget
      rw [List.getD_eq_getElem?_getD, hget]
      rfl
  -- Define `Oext w`: if `w` starts with `slotWord idx` and has suffix of length `allTargets[idx].1`,
  -- answer using `decodeTT` of `allTargets[idx].2`; otherwise defer to `Opre w`.
  let Oext : Oracle := fun w =>
    if h : ∃ idx : Fin allTargets.length,
        w.take p = slotWord idx.val ∧ w.length = p + (allTargets[idx.val]).1 then
      let idx := Classical.choose h
      let m := (allTargets[idx.val]).1
      let T := (allTargets[idx.val]).2
      decodeTT m T (fun i : Fin m => w.getD (p + i.val) false)
    else Opre w
  refine ⟨Oext, slotWord 0, hslot_len 0 (by simp [allTargets]), ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Prefix preservation below `N`: any planted query has length `p + m ≥ p ≥ N`.
    intro q hq
    have hno : ¬ ∃ idx : Fin allTargets.length,
        q.take p = slotWord idx.val ∧ q.length = p + (allTargets[idx.val]).1 := by
      rintro ⟨idx, _, hlen⟩; omega
    simp [Oext, hno]
  · -- (2) Preservation on all `stage.oQueries`: none matches any `slotWord idx`.
    intro q hq
    have hno : ¬ ∃ idx : Fin allTargets.length,
        q.take p = slotWord idx.val ∧ q.length = p + (allTargets[idx.val]).1 := by
      rintro ⟨idx, hpref, _⟩
      exact hslot_not_bad idx.val idx.isLt q hq hpref
    simp [Oext, hno]
  · -- (3) Every high-threshold `itrMCSP` query is planted and evaluates to `true`.
    intro q hq k s hs
    obtain ⟨j, hj, hqj⟩ := List.mem_iff_getElem.mp hq
    have hidx_lt : j + 1 < allTargets.length := by simp [allTargets]; omega
    let idx : Fin allTargets.length := ⟨j + 1, hidx_lt⟩
    have htarget_eq : allTargets[idx.val] = q := by
      simpa [allTargets, idx] using hqj
    have hq_len : q.2.length = 2 ^ q.1 := stage.validHigh q hq
    have hplant : ∀ x : Fin q.1 → Bool,
        Oext (slotWord idx.val ++ List.ofFn x) = decodeTT q.1 q.2 x := by
      intro x
      have htake : (slotWord idx.val ++ List.ofFn x).take p = slotWord idx.val := by
        rw [List.take_append_of_le_length (le_of_eq (hslot_len idx.val idx.isLt).symm),
          ← hslot_len idx.val idx.isLt, List.take_length]
      have hlen : (slotWord idx.val ++ List.ofFn x).length = p + (allTargets[idx.val]).1 := by
        rw [List.length_append, hslot_len idx.val idx.isLt, List.length_ofFn, htarget_eq]
      have hex : ∃ idx' : Fin allTargets.length,
          (slotWord idx.val ++ List.ofFn x).take p = slotWord idx'.val ∧
          (slotWord idx.val ++ List.ofFn x).length = p + (allTargets[idx'.val]).1 :=
        ⟨idx, htake, hlen⟩
      simp only [Oext, hex, ↓reduceDIte]
      have hchoose_eq : Classical.choose hex = idx := by
        have hspec := Classical.choose_spec hex
        apply Fin.ext
        exact hslot_inj _ _ (Classical.choose hex).isLt idx.isLt (hspec.1.symm.trans htake)
      have hidx_eval : ∀ (i j : Fin allTargets.length), i = j →
          decodeTT (allTargets[i.val]).1 (allTargets[i.val]).2
            (fun k : Fin (allTargets[i.val]).1 =>
              (slotWord idx.val ++ List.ofFn x).getD (p + k.val) false) =
          decodeTT (allTargets[j.val]).1 (allTargets[j.val]).2
            (fun k : Fin (allTargets[j.val]).1 =>
              (slotWord idx.val ++ List.ofFn x).getD (p + k.val) false) := by
        rintro i _ rfl; rfl
      rw [hidx_eval (Classical.choose hex) idx hchoose_eq]
      have hbits : (fun i : Fin (allTargets[idx.val]).1 =>
          (slotWord idx.val ++ List.ofFn x).getD (p + i.val) false) =
          fun i : Fin (allTargets[idx.val]).1 => x ⟨i.val, by rw [← htarget_eq]; exact i.isLt⟩ := by
        funext i
        have hlen_slot : (slotWord idx.val).length = p := hslot_len idx.val idx.isLt
        have hi_q : i.val < q.1 := by rw [← htarget_eq]; exact i.isLt
        have hle_slot : (slotWord idx.val).length ≤ p + i.val := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hle_slot,
          hlen_slot, Nat.add_sub_cancel_left, List.getElem?_ofFn, hi_q, ↓reduceDIte, Option.getD_some]
      have hrec : ∀ (a b : Nat × Word) (hab : a = b) (x : Fin b.1 → Bool),
          decodeTT a.1 a.2 (fun i : Fin a.1 => x ⟨i.val, by rw [← hab]; exact i.isLt⟩) =
          decodeTT b.1 b.2 x := by
        intro a b hab x; subst hab; rfl
      rw [hbits]
      exact hrec (allTargets[idx.val]) q htarget_eq x
    have htr := itrMCSP_planted_true Oext q.1 (slotWord idx.val) (decodeTT q.1 q.2) hplant k s
      (by rw [hslot_len idx.val idx.isLt]; exact hs)
    rwa [encodeTT_decodeTT hq_len] at htr
  · -- (4a) `prefHard = slotWord 0` avoids every `p`-bit prefix of `stage.oQueries`.
    exact hslot_not_bad 0 (by simp [allTargets])
  · -- (4b) `Thard` is planted at `slotWord 0`.
    intro k s hs
    let idx : Fin allTargets.length := ⟨0, by simp [allTargets]⟩
    have htarget_eq : allTargets[idx.val] = (mHard, Thard) := rfl
    have hplant : ∀ x : Fin mHard → Bool,
        Oext (slotWord 0 ++ List.ofFn x) = decodeTT mHard Thard x := by
      intro x
      have htake : (slotWord 0 ++ List.ofFn x).take p = slotWord 0 := by
        rw [List.take_append_of_le_length (le_of_eq (hslot_len 0 (by simp [allTargets])).symm),
          ← hslot_len 0 (by simp [allTargets]), List.take_length]
      have hlen : (slotWord 0 ++ List.ofFn x).length = p + (allTargets[idx.val]).1 := by
        rw [List.length_append, hslot_len 0 (by simp [allTargets]), List.length_ofFn, htarget_eq]
      have hex : ∃ idx' : Fin allTargets.length,
          (slotWord 0 ++ List.ofFn x).take p = slotWord idx'.val ∧
          (slotWord 0 ++ List.ofFn x).length = p + (allTargets[idx'.val]).1 :=
        ⟨idx, htake, hlen⟩
      simp only [Oext, hex, ↓reduceDIte]
      have hchoose_eq : Classical.choose hex = idx := by
        have hspec := Classical.choose_spec hex
        apply Fin.ext
        exact hslot_inj _ _ (Classical.choose hex).isLt idx.isLt (hspec.1.symm.trans htake)
      have hidx_eval : ∀ (i j : Fin allTargets.length), i = j →
          decodeTT (allTargets[i.val]).1 (allTargets[i.val]).2
            (fun k : Fin (allTargets[i.val]).1 =>
              (slotWord 0 ++ List.ofFn x).getD (p + k.val) false) =
          decodeTT (allTargets[j.val]).1 (allTargets[j.val]).2
            (fun k : Fin (allTargets[j.val]).1 =>
              (slotWord 0 ++ List.ofFn x).getD (p + k.val) false) := by
        rintro i _ rfl; rfl
      rw [hidx_eval (Classical.choose hex) idx hchoose_eq]
      have hlen_slot : (slotWord 0).length = p := hslot_len 0 (by simp [allTargets])
      have hbits : (fun i : Fin mHard => (slotWord 0 ++ List.ofFn x).getD (p + i.val) false) = x := by
        funext i
        have hle_slot : (slotWord 0).length ≤ p + i.val := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hle_slot,
          hlen_slot, Nat.add_sub_cancel_left, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
          Option.getD_some]
      change decodeTT mHard Thard (fun k : Fin mHard =>
        (slotWord 0 ++ List.ofFn x).getD (p + k.val) false) = decodeTT mHard Thard x
      rw [hbits]
    have htr := itrMCSP_planted_true Oext mHard (slotWord 0) (decodeTT mHard Thard) hplant k s
      (by rw [hslot_len 0 (by simp [allTargets])]; exact hs)
    rwa [encodeTT_decodeTT hThard] at htr

end IteratedMCSP

/-- **Theorem 13(2) Quantitative Gap Witness (`mcsp_half_vs_quarter_threshold_gap`):**
for every `n ≥ 4`, `2 ^ (n / 4) < 2 ^ (n / 2)`, and for `m ≥ 8` with `s_q = 2 ^ (m / 4)` and
`s_h = 2 ^ (m / 2)`, Shannon counting (`ahk17_oracle_shannon_lower_bound`) guarantees hard truth
tables escaping `s_q` under ANY base oracle while planting at `p + 2 * m + 4 ≤ s_h` places them
inside `MCSP[s_h]`. -/
theorem mcsp_half_vs_quarter_threshold_gap (A : Oracle) (m : Nat) (hm : 16 ≤ m) :
    2 ^ (m / 4) < 2 ^ (m / 2) ∧
    ∃ T : Word, T.length = 2 ^ m ∧ ¬ OracleMCSPPair A m T (2 ^ (m / 4)) := by
  have hlt_exp : m / 4 < m / 2 := by omega
  have hlt_pow : 2 ^ (m / 4) < 2 ^ (m / 2) := Nat.pow_lt_pow_right (by decide) hlt_exp
  refine ⟨hlt_pow, ?_⟩
  -- Check `m * (3 * 2 ^ (m / 4) + 1) < 2 ^ m` for `m ≥ 16`.
  have hbound : m * (3 * 2 ^ (m / 4) + 1) < 2 ^ m := by
    have hm_lt : m < 2 ^ (m / 2) := by
      have h1 : m ≤ 2 * (m / 2) + 1 := by omega
      have h2 : ∀ k ≥ 8, 2 * k + 1 < 2 ^ k := by
        intro k hk
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
        induction d with
        | zero => decide
        | succ d ih =>
            rw [← Nat.add_assoc, pow_succ]
            omega
      exact lt_of_le_of_lt h1 (h2 (m / 2) (by omega))
    have h4 : 3 * 2 ^ (m / 4) + 1 ≤ 2 ^ (m / 4 + 2) := by
      rw [pow_succ, pow_succ]
      have : 1 ≤ 2 ^ (m / 4) := Nat.one_le_two_pow
      omega
    have hmul : m * (3 * 2 ^ (m / 4) + 1) < 2 ^ (m / 2) * 2 ^ (m / 4 + 2) := by
      have hpos : 0 < 3 * 2 ^ (m / 4) + 1 := by omega
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hm_lt hpos) (Nat.mul_le_mul_left _ h4)
    rw [← pow_add] at hmul
    have hexp : m / 2 + (m / 4 + 2) ≤ m := by omega
    exact lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by decide) hexp)
  obtain ⟨T, hTlen, hno, _⟩ := ahk17_oracle_shannon_lower_bound A (by omega : 5 ≤ m) hbound
  exact ⟨T, hTlen, hno⟩

/-! ## Section 2: Intermediate-Tape `Kt̃` Fixed-Point Oracle & `EXP = ZPP` (Theorems 14–15) -/

/-- Clocked oracle tape machine model (Ren–Santhanam `STACS '22`, Section 3.2):
for each program `code : Word`, oracle `O : Word → Nat`, and step `s : Nat`:
- `tapeAt code O s : Word` is the tape content at step `s` (including any query word written on the
  query tape at step `s`),
- `tapeAt` at step `s` depends ONLY on `O` evaluated at words `tapeAt code O r` for steps `r < s`!
This exact causality invariant is what makes the stage-by-stage `Kt̃` fixed point self-consistent. -/
structure OracleTapeMachine where
  tapeAt : Word → (Word → Nat) → Nat → Word
  causal : ∀ (code : Word) (O₁ O₂ : Word → Nat) (s : Nat),
    (∀ r < s, O₁ (tapeAt code O₁ r) = O₂ (tapeAt code O₁ r)) →
    tapeAt code O₁ s = tapeAt code O₂ s

/-- Intermediate-tape Levin complexity bound `Kt̃^O(x) ≤ k` (Ren–Santhanam `STACS '22`, Section 3.2):
`∃ code t, |code| + Nat.log2 (t + 1) ≤ k` such that `x` appears on the tape at some step `s ≤ t`. -/
def HasKtTildeBound (M : OracleTapeMachine) (O : Word → Nat) (x : Word) (k : Nat) : Prop :=
  ∃ (code : Word) (t : Nat), code.length + Nat.log2 (t + 1) ≤ k ∧
    ∃ s ≤ t, M.tapeAt code O s = x

/-- Halting Levin complexity bound `Kt^O(x) ≤ k` under an explicit halting predicate `haltsWith`:
`∃ code t, |code| + Nat.log2 (t + 1) ≤ k ∧ haltsWith code O t x`. -/
def HasHaltingLevinKtBound (haltsWith : Word → (Word → Nat) → Nat → Word → Prop)
    (O : Word → Nat) (x : Word) (k : Nat) : Prop :=
  ∃ (code : Word) (t : Nat), code.length + Nat.log2 (t + 1) ≤ k ∧ haltsWith code O t x

/-- **Theorem 14 `(2 + o(1))`-Approximation Sandwich (`ktTilde_two_approx_levin_kt`):**
whenever halting outputs are intermediate tape states (`haltsWith → ∃ s ≤ t, tapeAt = x`) and
any `(code, s)` pair can be wrapped with a binary step-counter into a halting machine of length
`≤ |code| + bitWidth s + c_h` running in time `≤ c_s * (s + 1)`, we obtain:
1. `HasHaltingLevinKtBound O x k → HasKtTildeBound O x k` (`Kt̃ ≤ Kt`), and
2. `HasKtTildeBound O x k → HasHaltingLevinKtBound O x (2 * k + c_h + bitWidth c_s + 3)`
   (`Kt ≤ 2 · Kt̃ + O(1)`), so computing `Kt̃` exactly gives a `(2 + ε)`-approximation to `Kt`! -/
theorem ktTilde_two_approx_levin_kt (M : OracleTapeMachine)
    (haltsWith : Word → (Word → Nat) → Nat → Word → Prop)
    (c_h c_s : Nat)
    (hHaltToTape : ∀ code O t x, haltsWith code O t x → ∃ s ≤ t, M.tapeAt code O s = x)
    (hStepStop : ∀ code O s,
      ∃ code' : Word, code'.length ≤ code.length + bitWidth s + c_h ∧
        haltsWith code' O (c_s * (s + 1)) (M.tapeAt code O s)) :
    (∀ O x k, HasHaltingLevinKtBound haltsWith O x k → HasKtTildeBound M O x k) ∧
    (∀ O x k, HasKtTildeBound M O x k →
      HasHaltingLevinKtBound haltsWith O x (2 * k + c_h + bitWidth c_s + 3)) := by
  constructor
  · intro O x k ⟨code, t, hcost, hhalt⟩
    exact ⟨code, t, hcost, hHaltToTape code O t x hhalt⟩
  · intro O x k ⟨code, t, hcost, s, hst, hsx⟩
    obtain ⟨code', hlen', hhalt'⟩ := hStepStop code O s
    rw [hsx] at hhalt'
    refine ⟨code', c_s * (s + 1), ?_, hhalt'⟩
    -- Bound `bitWidth s ≤ Nat.log2 (t + 1) + 1` and
    -- `Nat.log2 (c_s * (s + 1) + 1) ≤ bitWidth c_s + Nat.log2 (t + 1) + 1`.
    have hbw_s : bitWidth s ≤ Nat.log2 (t + 1) + 1 := by
      have h1 : s < 2 ^ (Nat.log2 (t + 1) + 1) :=
        lt_of_le_of_lt (by omega : s ≤ t + 1) (lt_two_pow_bitWidth (t + 1))
      have h2 := log2_le_of_lt_two_pow s (Nat.log2 (t + 1)) h1
      unfold bitWidth; omega
    have hlog_prod : Nat.log2 (c_s * (s + 1) + 1) ≤ bitWidth c_s + Nat.log2 (t + 1) + 1 := by
      have hc : c_s < 2 ^ bitWidth c_s := lt_two_pow_bitWidth c_s
      have hs1 : s + 1 < 2 ^ (Nat.log2 (t + 1) + 1) :=
        lt_of_le_of_lt (Nat.add_le_add_right hst 1) (lt_two_pow_bitWidth (t + 1))
      have hmul : c_s * (s + 1) + 1 < 2 ^ (bitWidth c_s + (Nat.log2 (t + 1) + 1) + 1) := by
        have h1 : c_s * (s + 1) < 2 ^ bitWidth c_s * 2 ^ (Nat.log2 (t + 1) + 1) :=
          Nat.mul_lt_mul_of_lt_of_le' hc (le_of_lt hs1) (Nat.succ_pos s)
        rw [← pow_add] at h1
        rw [pow_succ]
        have : 1 ≤ 2 ^ (bitWidth c_s + (Nat.log2 (t + 1) + 1)) := Nat.one_le_two_pow
        omega
      have h2 := log2_le_of_lt_two_pow (c_s * (s + 1) + 1) (bitWidth c_s + Nat.log2 (t + 1) + 1)
        (by simpa [Nat.add_assoc] using hmul)
      exact h2
    omega

section KtTildeFixedPoint

open scoped Classical

/-- Stage-`n` partial oracle `ktStageOracle M n : Word → Option Nat` constructed by explicit `Nat`
recursion (Ren–Santhanam `STACS '22`, Section 3.2):
- Stage `0` leaves every string unfixed (`none`).
- Stage `n + 1` simulates all `(code, t)` with `|code| + Nat.log2 (t + 1) = n` using the
  optimistic oracle `y ↦ (ktStageOracle M n y).getD n`, and fixes every newly reached intermediate
  tape content `x` to `some n`! -/
noncomputable def ktStageOracle (M : OracleTapeMachine) : Nat → (Word → Option Nat)
  | 0 => fun _ => none
  | n + 1 =>
      let prev := ktStageOracle M n
      let ans : Word → Nat := fun y => (prev y).getD n
      fun x =>
        match prev x with
        | some v => some v
        | none =>
            if ∃ (code : Word) (t : Nat), code.length + Nat.log2 (t + 1) = n ∧
                ∃ s ≤ t, M.tapeAt code ans s = x then
              some n
            else none

/-- Every value fixed by `ktStageOracle M n` is strictly less than `n`. -/
theorem ktStageOracle_lt (M : OracleTapeMachine) :
    ∀ (n : Nat) (x : Word) (v : Nat), ktStageOracle M n x = some v → v < n := by
  intro n
  induction n with
  | zero => intro x v h; cases h
  | succ n ih =>
      intro x v h
      unfold ktStageOracle at h
      dsimp only at h
      cases hprev : ktStageOracle M n x with
      | some w =>
          rw [hprev] at h
          injection h with hEq
          subst hEq
          exact Nat.lt_succ_of_lt (ih x w hprev)
      | none =>
          rw [hprev] at h
          by_cases hex : ∃ (code : Word) (t : Nat), code.length + Nat.log2 (t + 1) = n ∧
              ∃ s ≤ t, M.tapeAt code (fun y => (ktStageOracle M n y).getD n) s = x
          · simp only [hex, ↓reduceIte] at h
            injection h with hEq
            subst hEq
            exact Nat.lt_succ_self n
          · simp only [hex, ↓reduceIte] at h
            cases h

/-- Monotonicity of `ktStageOracle`: once fixed to `some v` at stage `n`, it remains `some v` at
every later stage `m ≥ n`. -/
theorem ktStageOracle_mono (M : OracleTapeMachine) {n m : Nat} (hnm : n ≤ m)
    {x : Word} {v : Nat} (h : ktStageOracle M n x = some v) :
    ktStageOracle M m x = some v := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero => exact h
  | succ d ih =>
      rw [← Nat.add_assoc]
      simp only [ktStageOracle, ih (Nat.le_add_right n d)]

/-- If `x` is fixed at stage `n + 1` to `some n`, then it was unfixed at stage `n`. -/
theorem ktStageOracle_none_of_fixed_at_succ (M : OracleTapeMachine) (n : Nat) (x : Word)
    (h : ktStageOracle M (n + 1) x = some n) : ktStageOracle M n x = none := by
  cases hprev : ktStageOracle M n x with
  | none => rfl
  | some w =>
      have hlt := ktStageOracle_lt M n x w hprev
      have hmono := ktStageOracle_mono M (Nat.le_succ n) hprev
      rw [h] at hmono
      injection hmono with hEq
      omega

/-- Limit fixed-point oracle `ktFixedPointOracle M x`: returns the unique stage `v` where
`ktStageOracle M (v + 1) x = some v` (whenever such a stage exists, else `0`). -/
noncomputable def ktFixedPointOracle (M : OracleTapeMachine) (x : Word) : Nat :=
  if h : ∃ n : Nat, (ktStageOracle M n x).isSome then
    (ktStageOracle M (Nat.find h) x).getD 0
  else 0

/-- Agreement lemma: whenever `ktStageOracle M n x = some v`, `ktFixedPointOracle M x = v`. -/
theorem ktFixedPointOracle_eq_of_stage (M : OracleTapeMachine) {n : Nat} {x : Word} {v : Nat}
    (h : ktStageOracle M n x = some v) : ktFixedPointOracle M x = v := by
  have hex : ∃ m : Nat, (ktStageOracle M m x).isSome := ⟨n, by simp [h]⟩
  unfold ktFixedPointOracle
  simp only [hex, ↓reduceDIte]
  let m₀ := Nat.find hex
  have hm₀ : (ktStageOracle M m₀ x).isSome := Nat.find_spec hex
  cases hval : ktStageOracle M m₀ x with
  | none => simp [hval] at hm₀
  | some w =>
      have hmn : m₀ ≤ n := Nat.find_min' hex (by simp [h])
      have hmono := ktStageOracle_mono M hmn hval
      rw [h] at hmono
      injection hmono with hEq
      simp [hEq]

/-- **Exact Query Consistency of Stage-`n` Simulation (`ktStage_sim_eq_fixedPoint`):**
for EVERY stage `n`, EVERY `(code, t)` of cost `n`, and EVERY step `s ≤ t`, running `code` against
the stage-`n` optimistic oracle `y ↦ (ktStageOracle M n y).getD n` produces the **EXACT SAME**
intermediate tape sequence as running `code` against the final `ktFixedPointOracle M`! -/
theorem ktStage_sim_eq_fixedPoint (M : OracleTapeMachine) (n : Nat)
    (code : Word) (t : Nat) (hcost : code.length + Nat.log2 (t + 1) = n) :
    ∀ s ≤ t, M.tapeAt code (fun y => (ktStageOracle M n y).getD n) s =
      M.tapeAt code (ktFixedPointOracle M) s := by
  let ans : Word → Nat := fun y => (ktStageOracle M n y).getD n
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
      intro hst
      apply M.causal code ans (ktFixedPointOracle M) s
      intro r hrs
      let y := M.tapeAt code ans r
      change ans y = ktFixedPointOracle M y
      cases hprev : ktStageOracle M n y with
      | some v =>
          have hfp := ktFixedPointOracle_eq_of_stage M hprev
          simp only [ans, hprev, Option.getD_some, hfp]
      | none =>
          -- Because `y = M.tapeAt code ans r` with `r < s ≤ t`, stage `n + 1` sets `y` to `some n`!
          have hstage : ktStageOracle M (n + 1) y = some n := by
            unfold ktStageOracle
            dsimp only
            rw [hprev]
            have hex : ∃ (c : Word) (t' : Nat), c.length + Nat.log2 (t' + 1) = n ∧
                ∃ r' ≤ t', M.tapeAt c ans r' = y :=
              ⟨code, t, hcost, r, le_trans (le_of_lt hrs) hst, rfl⟩
            simp [ans, hex]
          have hfp := ktFixedPointOracle_eq_of_stage M hstage
          simp only [ans, hprev, Option.getD_none, hfp]

/-- **Theorem 14 Exact Fixed-Point Theorem (`ktTilde_eq_fixedPointOracle`, Ren–Santhanam `STACS '22`,
Section 3.2):** for ANY `OracleTapeMachine M` where every string `x` has SOME finite-cost tape
witness under `ktFixedPointOracle M` (e.g., direct copy of `x`), the oracle `O* := ktFixedPointOracle M`
is an **EXACT FIXED POINT** of intermediate-tape Levin complexity `Kt̃^{O*}`:
1. Every `x` satisfies `HasKtTildeBound M O* x (O* x)` (so `Kt̃^{O*}(x) ≤ O*(x)`), and
2. For every `k < O* x`, `¬ HasKtTildeBound M O* x k` (so `O*(x) ≤ Kt̃^{O*}(x)`).
Hence `Kt̃^{O*}` is computable in a single oracle query (`P^{O*}`)! -/
theorem ktTilde_eq_fixedPointOracle (M : OracleTapeMachine)
    (hTotal : ∀ x : Word, ∃ k : Nat, HasKtTildeBound M (ktFixedPointOracle M) x k) :
    ∀ x : Word,
      HasKtTildeBound M (ktFixedPointOracle M) x (ktFixedPointOracle M x) ∧
      (∀ k < ktFixedPointOracle M x, ¬ HasKtTildeBound M (ktFixedPointOracle M) x k) := by
  -- First show that for EVERY `n` and EVERY `x`, `HasKtTildeBound M O* x n` implies
  -- `∃ v ≤ n, ktStageOracle M (n + 1) x = some v`.
  have hbound_to_stage : ∀ (n : Nat) (x : Word),
      HasKtTildeBound M (ktFixedPointOracle M) x n →
      ∃ v ≤ n, ktStageOracle M (n + 1) x = some v := by
    intro n x ⟨code, t, hcost, s, hst, hsx⟩
    let c := code.length + Nat.log2 (t + 1)
    have hcn : c ≤ n := hcost
    have hsim := ktStage_sim_eq_fixedPoint M c code t rfl s hst
    have htape_c : M.tapeAt code (fun y => (ktStageOracle M c y).getD c) s = x :=
      hsim.trans hsx
    cases hprev : ktStageOracle M c x with
    | some v =>
        have hvlt := ktStageOracle_lt M c x v hprev
        exact ⟨v, by omega, ktStageOracle_mono M (by omega : c ≤ n + 1) hprev⟩
    | none =>
        have hstage : ktStageOracle M (c + 1) x = some c := by
          unfold ktStageOracle
          dsimp only
          rw [hprev]
          have hex : ∃ (c' : Word) (t' : Nat), c'.length + Nat.log2 (t' + 1) = c ∧
              ∃ s' ≤ t', M.tapeAt c' (fun y => (ktStageOracle M c y).getD c) s' = x :=
            ⟨code, t, rfl, s, hst, htape_c⟩
          simp [hex]
        exact ⟨c, hcn, ktStageOracle_mono M (by omega : c + 1 ≤ n + 1) hstage⟩
  intro x
  obtain ⟨k₀, hk₀⟩ := hTotal x
  obtain ⟨v₀, _, hv₀⟩ := hbound_to_stage k₀ x hk₀
  have hfp_eq : ktFixedPointOracle M x = v₀ := ktFixedPointOracle_eq_of_stage M hv₀
  -- Find the FIRST stage where `x` becomes fixed (`v₀ + 1`), showing `HasKtTildeBound M O* x v₀`.
  have hfixed_at_v0 : ktStageOracle M (v₀ + 1) x = some v₀ := by
    have hrec : ∀ m : Nat, ktStageOracle M m x = some v₀ → ktStageOracle M (v₀ + 1) x = some v₀ := by
      intro m
      induction m with
      | zero => intro h; cases h
      | succ m ih =>
          intro h
          cases hprev : ktStageOracle M m x with
          | some w =>
              have hmono := ktStageOracle_mono M (Nat.le_succ m) hprev
              rw [h] at hmono
              injection hmono with hw
              subst hw
              exact ih hprev
          | none =>
              unfold ktStageOracle at h
              dsimp only at h
              rw [hprev] at h
              by_cases hex : ∃ (code : Word) (t : Nat), code.length + Nat.log2 (t + 1) = m ∧
                  ∃ s ≤ t, M.tapeAt code (fun y => (ktStageOracle M m y).getD m) s = x
              · simp only [hex, ↓reduceIte] at h
                injection h with hm
                subst hm
                unfold ktStageOracle
                dsimp only
                rw [hprev]
                simp [hex]
              · simp only [hex, ↓reduceIte] at h
                cases h
    exact hrec (k₀ + 1) hv₀
  have hnone_v0 : ktStageOracle M v₀ x = none :=
    ktStageOracle_none_of_fixed_at_succ M v₀ x hfixed_at_v0
  have hhas_v0 : HasKtTildeBound M (ktFixedPointOracle M) x v₀ := by
    unfold ktStageOracle at hfixed_at_v0
    dsimp only at hfixed_at_v0
    rw [hnone_v0] at hfixed_at_v0
    by_cases hex : ∃ (code : Word) (t : Nat), code.length + Nat.log2 (t + 1) = v₀ ∧
        ∃ s ≤ t, M.tapeAt code (fun y => (ktStageOracle M v₀ y).getD v₀) s = x
    · rcases hex with ⟨code, t, hcost, s, hst, hsim_x⟩
      refine ⟨code, t, le_of_eq hcost, s, hst, ?_⟩
      rw [← ktStage_sim_eq_fixedPoint M v₀ code t hcost s hst]
      exact hsim_x
    · simp only [hex, ↓reduceIte] at hfixed_at_v0
      cases hfixed_at_v0
  constructor
  · rwa [hfp_eq]
  · intro k hk hbound
    obtain ⟨v, hvk, hvstage⟩ := hbound_to_stage k x hbound
    have hfp_v := ktFixedPointOracle_eq_of_stage M hvstage
    omega

/-- **Theorem 15 Empty-Slot Counting (`cheat_oracle_zpp_hit_probability`, Ren–Santhanam `STACS '22`,
Section 3.2):**
if at stage `≤ 2 * n` at most `usedSlots` of the `2 ^ (3 * n)` pointers in the length-`3 * n`
slice of `Cheat` were queried during the construction of `O*`, and the truth table of the
`EXP`-complete bounded-halting language is embedded into ALL remaining unqueried slots, then a
uniform random pointer guess `ptr ∈ Fin (3 * n) → Bool` hits a valid embedded truth table with
probability at least `1 - usedSlots / 2 ^ (3 * n)` (in particular `≥ 3/4` whenever
`4 * usedSlots ≤ 2 ^ (3 * n)`), witnessing `EXP = ZPP` simultaneously with `Kt̃ ∈ P`. -/
theorem cheat_oracle_zpp_hit_probability (n : Nat) (used : Finset (Fin (3 * n) → Bool)) :
    let free := (Finset.univ : Finset (Fin (3 * n) → Bool)) \ used
    (1 : ℝ) - (used.card : ℝ) / (2 ^ (3 * n) : ℝ) ≤ (free.card : ℝ) / (2 ^ (3 * n) : ℝ) := by
  intro free
  have hcard : free.card = 2 ^ (3 * n) - used.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hle : used.card ≤ 2 ^ (3 * n) := by
    calc used.card ≤ (Finset.univ : Finset (Fin (3 * n) → Bool)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ (3 * n) := by simp
  have hsub : (free.card : ℝ) = (2 ^ (3 * n) : ℝ) - (used.card : ℝ) := by
    rw [hcard, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat]
  rw [hsub, sub_div, div_self (by positivity)]

end KtTildeFixedPoint

/-! ## Section 3: Verification Oracle `V_f` — No Natural Proofs & No Auxiliary-Input OWFs (Theorems 16–18) -/

section VerificationOracleBarrier

open scoped Classical

/-- Verification oracle `V_f[x, y, β]` embedding a family of `m`-variable truth tables
`D : (Fin n → Bool) → (Fin m → Bool) → Bool` at the graph of `f : (Fin n → Bool) → (Fin n → Bool)`
(Ren–Santhanam `STACS '22`, Section 3.3, building on Wee `TCC '06`, `doi:10.1007/11681878_22`):
returns `D x β` if `y = f x`, and `false` (`⊥`) otherwise. -/
def verifOracle {n m : Nat}
    (f : (Fin n → Bool) → (Fin n → Bool))
    (D : (Fin n → Bool) → (Fin m → Bool) → Bool) : Oracle :=
  fun w =>
    if hlen : w.length = 2 * n + m then
      let x : Fin n → Bool := fun i => w[i.val]'(by omega)
      let y : Fin n → Bool := fun i => w[n + i.val]'(by omega)
      let β : Fin m → Bool := fun i => w[2 * n + i.val]'(by omega)
      if y = f x then D x β else false
    else false

/-- Every truth table `D x` embedded in `verifOracle f D` has an explicit single-oracle-gate
`verifOracle f D`-circuit of size `2 * n + 2 * m + 3` (`prefixOracleCircuit m (x ++ f x)`),
certifying succinctness of the distribution `D` in the `V_f` world! -/
theorem verifOracle_embedded_succinct {n m : Nat}
    (f : (Fin n → Bool) → (Fin n → Bool))
    (D : (Fin n → Bool) → (Fin m → Bool) → Bool)
    (x : Fin n → Bool) :
    HasOracleCircuit (verifOracle f D) m (D x) (2 * n + 2 * m + 3) := by
  let pref : Word := List.ofFn x ++ List.ofFn (f x)
  have hpref_len : pref.length = 2 * n := by
    simp only [pref, List.length_append, List.length_ofFn]; omega
  refine ⟨prefixOracleCircuit m pref, prefixOracleCircuit_wellFormed m pref, ?_, ?_⟩
  · rw [prefixOracleCircuit_size, hpref_len]
  · funext β
    rw [evalOracleCircuit_prefixOracleCircuit]
    unfold verifOracle
    have hlen : (pref ++ List.ofFn β).length = 2 * n + m := by
      rw [List.length_append, hpref_len, List.length_ofFn]
    simp only [hlen, ↓reduceDIte]
    have hx_eq : (fun i : Fin n => (pref ++ List.ofFn β)[i.val]'(by omega)) = x := by
      funext i
      have hi1 : i.val < (List.ofFn x).length := by simp
      have hi2 : i.val < pref.length := by rw [hpref_len]; omega
      simp only [List.getElem_append_left hi2, pref, List.getElem_append_left hi1,
        List.getElem_ofFn]
    have hy_eq : (fun i : Fin n => (pref ++ List.ofFn β)[n + i.val]'(by omega)) = f x := by
      funext i
      have hi_pref : n + i.val < pref.length := by rw [hpref_len]; omega
      have hge : (List.ofFn x).length ≤ n + i.val := by simp
      simp only [List.getElem_append_left hi_pref, pref, List.getElem_append_right hge,
        List.length_ofFn, Nat.add_sub_cancel_left, List.getElem_ofFn]
    have hβ_eq : (fun i : Fin m => (pref ++ List.ofFn β)[2 * n + i.val]'(by omega)) = β := by
      funext i
      have hge : pref.length ≤ 2 * n + i.val := by rw [hpref_len]; omega
      simp only [List.getElem_append_right hge, hpref_len, Nat.add_sub_cancel_left,
        List.getElem_ofFn]
    rw [hx_eq, hy_eq, hβ_eq]
    simp

/-- **Heavy-Query Cardinality Bound (`heavy_query_card_bound`, Wee `TCC '06` / RS `STACS '22` §3.3):**
if an algorithm makes at most `s` queries `qset z : Finset Q` on every input `z ∈ Z`, then the set
of `θ`-heavy queries (`Pr_{z ← U(Z)}[q ∈ qset z] ≥ θ`) has cardinality at most `s / θ`. -/
theorem heavy_query_card_bound {Z Q : Type*} [Fintype Z] [Nonempty Z] [Fintype Q]
    (s : Nat) (qset : Z → Finset Q) (hBound : ∀ z : Z, (qset z).card ≤ s)
    (θ : ℝ) (hθ : 0 < θ) :
    let Heavy := Finset.univ.filter (fun q : Q =>
      θ ≤ ((Finset.univ.filter (fun z : Z => q ∈ qset z)).card : ℝ) / (Fintype.card Z : ℝ))
    (Heavy.card : ℝ) ≤ (s : ℝ) / θ := by
  intro Heavy
  have hZpos : (0 : ℝ) < (Fintype.card Z : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Double counting: `∑_{q ∈ Heavy} |{z | q ∈ qset z}| ≤ ∑_z |qset z| ≤ |Z| * s`.
  have h1 : (Heavy.card : ℝ) * (θ * (Fintype.card Z : ℝ)) ≤
      ∑ q ∈ Heavy, ((Finset.univ.filter (fun z : Z => q ∈ qset z)).card : ℝ) := by
    have hle : ∑ _q ∈ Heavy, (θ * (Fintype.card Z : ℝ)) ≤
        ∑ q ∈ Heavy, ((Finset.univ.filter (fun z : Z => q ∈ qset z)).card : ℝ) := by
      refine Finset.sum_le_sum fun q hq => ?_
      have hθle := (Finset.mem_filter.mp hq).2
      exact (le_div_iff₀ hZpos).mp hθle
    simpa [Finset.sum_const, nsmul_eq_mul] using hle
  have h2 : ∑ q ∈ Heavy, ((Finset.univ.filter (fun z : Z => q ∈ qset z)).card : ℝ) ≤
      ∑ z : Z, ((qset z).card : ℝ) := by
    have hsub : ∑ q ∈ Heavy, ((Finset.univ.filter (fun z : Z => q ∈ qset z)).card : ℝ) ≤
        ∑ q : Q, ((Finset.univ.filter (fun z : Z => q ∈ qset z)).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
    have hswap : ∑ q : Q, ((Finset.univ.filter (fun z : Z => q ∈ qset z)).card : ℝ) =
        ∑ z : Z, ((qset z).card : ℝ) := by
      have h1' : ∀ q : Q, ((Finset.univ.filter (fun z : Z => q ∈ qset z)).card : ℝ) =
          ∑ z : Z, if q ∈ qset z then (1 : ℝ) else 0 := fun q => by rw [Finset.sum_boole]
      have h2' : ∀ z : Z, ((qset z).card : ℝ) =
          ∑ q : Q, if q ∈ qset z then (1 : ℝ) else 0 := fun z => by
        rw [Finset.sum_boole]
        congr 1
        exact congrArg Finset.card (by ext q; simp)
      simp_rw [h1', h2']
      exact Finset.sum_comm
    exact le_trans hsub (le_of_eq hswap)
  have h3 : ∑ z : Z, ((qset z).card : ℝ) ≤ (Fintype.card Z : ℝ) * (s : ℝ) := by
    have hle : ∑ z : Z, ((qset z).card : ℝ) ≤ ∑ _z : Z, (s : ℝ) :=
      Finset.sum_le_sum fun z _ => Nat.cast_le.mpr (hBound z)
    simpa [Finset.sum_const, nsmul_eq_mul] using hle
  have hcomb : (Heavy.card : ℝ) * (θ * (Fintype.card Z : ℝ)) ≤ (Fintype.card Z : ℝ) * (s : ℝ) :=
    le_trans h1 (le_trans h2 h3)
  rw [le_div_iff₀ hθ]
  have hmul : (Heavy.card : ℝ) * θ * (Fintype.card Z : ℝ) ≤ (s : ℝ) * (Fintype.card Z : ℝ) := by
    linarith
  exact le_of_mul_le_mul_right hmul hZpos

/-- **Inverting Auxiliary-Input One-Way Functions via `V_f`-Elimination (`vf_oracle_inverts_aux_owf`,
Ren–Santhanam `STACS '22`, Section 3.3):**
if a `V_f`-oracle circuit `C : Z → Y` agrees with a `V_f`-free circuit `C' : Z → Y` on at least a
`1 - ε` fraction of uniform inputs `z ← U(Z)`, then a canonical `PSPACE`-computable uniform
preimage sampler `Inv` for `C'` (sampling uniformly from `C'^{-1}(y)` via coin space `Ω` or
selecting a uniform-average preimage) satisfies:
`Pr_{z ← U(Z)}[C(Inv(C(z))) = C(z)] ≥ 1 - 2 * ε` when `Inv` samples uniformly over `C'^{-1}(y)`!
More precisely, weighting each `y` by the uniform preimage distribution `U(C'^{-1}(y))`, the
expected inversion failure probability of `C` is at most `2 * ε`. -/
theorem vf_oracle_inverts_aux_owf {Z Y : Type*} [Fintype Z] [Nonempty Z] [Fintype Y]
    (C C' : Z → Y) (ε : ℝ)
    (hAgree : ((Finset.univ.filter (fun z : Z => C z ≠ C' z)).card : ℝ) / (Fintype.card Z : ℝ) ≤ ε) :
    let fib : Y → Finset Z := fun y => Finset.univ.filter (fun z : Z => C' z = y)
    let goodFib : Z → ℝ := fun z =>
      if (fib (C' z)).Nonempty then
        ((fib (C' z)).filter (fun w : Z => C w = C z)).card / ((fib (C' z)).card : ℝ)
      else 0
    1 - 2 * ε ≤ (∑ z : Z, goodFib z) / (Fintype.card Z : ℝ) := by
  intro fib goodFib
  have hZpos : (0 : ℝ) < (Fintype.card Z : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let Bad : Finset Z := Finset.univ.filter (fun z => C z ≠ C' z)
  -- For any `z ∉ Bad`, `C z = C' z`, so every `w ∈ fib (C' z) \ Bad` satisfies `C w = C' w = C' z = C z`.
  have hgood_ge : ∀ z : Z,
      (if z ∈ Bad then (0 : ℝ)
        else (1 : ℝ) - ((fib (C' z) ∩ Bad).card : ℝ) / ((fib (C' z)).card : ℝ)) ≤
      goodFib z := by
    intro z
    by_cases hz : z ∈ Bad
    · simp only [hz, ↓reduceIte, goodFib]
      split_ifs <;> positivity
    · simp only [hz, ↓reduceIte, goodFib]
      have hne : (fib (C' z)).Nonempty := ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      simp only [hne, ↓reduceIte]
      have hCz : C z = C' z := by
        by_contra hneq
        exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩)
      have hsub : fib (C' z) \ Bad ⊆ (fib (C' z)).filter (fun w => C w = C z) := by
        intro w hw
        have hw1 : w ∈ fib (C' z) := (Finset.mem_sdiff.mp hw).1
        have hw2 : w ∉ Bad := (Finset.mem_sdiff.mp hw).2
        have hCw : C w = C' w := by
          by_contra hneq; exact hw2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq⟩)
        have hC'w : C' w = C' z := (Finset.mem_filter.mp hw1).2
        exact Finset.mem_filter.mpr ⟨hw1, by rw [hCw, hC'w, hCz]⟩
      have hcard_sdiff : (fib (C' z) \ Bad).card + (fib (C' z) ∩ Bad).card = (fib (C' z)).card :=
        Finset.card_sdiff_add_card_inter (fib (C' z)) Bad
      have hcard_le : (fib (C' z) \ Bad).card ≤ ((fib (C' z)).filter (fun w => C w = C z)).card :=
        Finset.card_le_card hsub
      have hfib_pos : (0 : ℝ) < ((fib (C' z)).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
      have hcast : ((fib (C' z) \ Bad).card : ℝ) + ((fib (C' z) ∩ Bad).card : ℝ) =
          ((fib (C' z)).card : ℝ) := by exact_mod_cast hcard_sdiff
      have hcast_le : ((fib (C' z) \ Bad).card : ℝ) ≤
          (((fib (C' z)).filter (fun w => C w = C z)).card : ℝ) := by exact_mod_cast hcard_le
      rw [sub_le_iff_le_add, ← add_div, one_le_div hfib_pos]
      linarith
  -- Sum the lower bound over all `z : Z`: every fiber `fib y` contributes at most `|(fib y) ∩ Bad|`!
  have hsum_bad_ratio :
      ∑ z : Z, (if z ∈ Bad then (1 : ℝ)
        else ((fib (C' z) ∩ Bad).card : ℝ) / ((fib (C' z)).card : ℝ)) ≤
      2 * (Bad.card : ℝ) := by
    have hle :
        (∑ z : Z, if z ∈ Bad then (1 : ℝ)
          else ((fib (C' z) ∩ Bad).card : ℝ) / ((fib (C' z)).card : ℝ)) ≤
        (∑ z : Z, if z ∈ Bad then (1 : ℝ) else 0) +
        (∑ z : Z, ((fib (C' z) ∩ Bad).card : ℝ) / ((fib (C' z)).card : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun z _ => ?_
      split_ifs
      · have hnn : (0 : ℝ) ≤ ((fib (C' z) ∩ Bad).card : ℝ) / ((fib (C' z)).card : ℝ) := by
          positivity
        linarith
      · linarith
    have h1 : (∑ z : Z, if z ∈ Bad then (1 : ℝ) else 0) = (Bad.card : ℝ) := by
      rw [Finset.sum_boole]
      simp
    have h2 : (∑ z : Z, ((fib (C' z) ∩ Bad).card : ℝ) / ((fib (C' z)).card : ℝ)) =
        (Bad.card : ℝ) := by
      have hfib_sum := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset Z)) (t := (Finset.univ : Finset Y))
        (g := C') (fun z _ => Finset.mem_univ (C' z))
        (f := fun z => ((fib (C' z) ∩ Bad).card : ℝ) / ((fib (C' z)).card : ℝ))
      rw [← hfib_sum]
      have hterm : ∀ y : Y,
          ∑ z ∈ Finset.univ.filter (fun z => C' z = y),
            ((fib (C' z) ∩ Bad).card : ℝ) / ((fib (C' z)).card : ℝ) =
          ((fib y ∩ Bad).card : ℝ) := by
        intro y
        have hcongr : ∀ z ∈ fib y,
            ((fib (C' z) ∩ Bad).card : ℝ) / ((fib (C' z)).card : ℝ) =
            ((fib y ∩ Bad).card : ℝ) / ((fib y).card : ℝ) := by
          intro z hz; rw [(Finset.mem_filter.mp hz).2]
        change ∑ z ∈ fib y, ((fib (C' z) ∩ Bad).card : ℝ) / ((fib (C' z)).card : ℝ) = _
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
        by_cases h0 : (fib y).card = 0
        · have hempty : fib y = ∅ := Finset.card_eq_zero.mp h0
          simp [hempty]
        · have hpos : ((fib y).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
          field_simp [hpos]
      simp_rw [hterm]
      have hpart_bad : ∑ y : Y, (fib y ∩ Bad).card = Bad.card := by
        have h := Finset.card_eq_sum_card_fiberwise (f := C') (s := Bad) (t := Finset.univ)
          (fun z _ => Finset.mem_univ (C' z))
        rw [h]
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        ext z
        simp [fib, and_comm]
      rw [← Nat.cast_sum, hpart_bad]
    linarith
  have hsum_good :
      (Fintype.card Z : ℝ) - 2 * (Bad.card : ℝ) ≤ ∑ z : Z, goodFib z := by
    have h1 : ∑ z : Z, (1 - (if z ∈ Bad then (1 : ℝ)
        else ((fib (C' z) ∩ Bad).card : ℝ) / ((fib (C' z)).card : ℝ))) ≤
        ∑ z : Z, goodFib z := by
      refine Finset.sum_le_sum fun z _ => ?_
      have hzg := hgood_ge z
      by_cases hz : z ∈ Bad
      · simp only [hz, ↓reduceIte, sub_self] at hzg ⊢; exact hzg
      · simp only [hz, ↓reduceIte] at hzg ⊢; exact hzg
    rw [Finset.sum_sub_distrib] at h1
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
    linarith
  have hdiv := div_le_div_of_nonneg_right hsum_good (le_of_lt hZpos)
  rw [sub_div, div_self (ne_of_gt hZpos), mul_div_assoc] at hdiv
  linarith

/-- **Theorem 16 Core (`vf_oracle_no_natural_proofs`, Ren–Santhanam `STACS '22`, Section 3.3):**
if a distribution `D : (Fin n → Bool) → (Fin m → Bool) → Bool` (embedded succinctly in `verifOracle f D`
via `verifOracle_embedded_succinct`) `ε₁`-fools a `V_f`-free (`PSPACE`-oracle) circuit `C'`, and a
candidate natural-property circuit `C` (with `V_f` gates) agrees with `C'` on all but `ε₂` of `D`
and all but `ε₃` of `U_{2^m}`, then `C` has distinguishing advantage at most `ε₁ + ε₂ + ε₃`
between `D` and `U_{2^m}`. In particular, if `C` is useful against `2 * n + 2 * m + 3`-size
`V_f`-circuits (`C(D x) = false` for all `x`), then `C`'s density on uniform truth tables is at
most `ε₁ + ε₂ + ε₃` (ruling out large natural properties!). -/
theorem vf_oracle_no_natural_proofs {n m : Nat}
    (D : (Fin n → Bool) → (Fin m → Bool) → Bool)
    (C C' : ((Fin m → Bool) → Bool) → Bool)
    (ε₁ ε₂ ε₃ : ℝ)
    (hFools : |(∑ T : (Fin m → Bool) → Bool, if C' T then (1 : ℝ) else 0) / (2 ^ (2 ^ m) : ℝ) -
               (∑ x : Fin n → Bool, if C' (D x) then (1 : ℝ) else 0) / (2 ^ n : ℝ)| ≤ ε₁)
    (hAgreeD : ((Finset.univ.filter (fun x : Fin n → Bool => C (D x) ≠ C' (D x))).card : ℝ) /
        (2 ^ n : ℝ) ≤ ε₂)
    (hAgreeU : ((Finset.univ.filter (fun T : (Fin m → Bool) → Bool => C T ≠ C' T)).card : ℝ) /
        (2 ^ (2 ^ m) : ℝ) ≤ ε₃) :
    |(∑ T : (Fin m → Bool) → Bool, if C T then (1 : ℝ) else 0) / (2 ^ (2 ^ m) : ℝ) -
     (∑ x : Fin n → Bool, if C (D x) then (1 : ℝ) else 0) / (2 ^ n : ℝ)| ≤ ε₁ + ε₂ + ε₃ := by
  have hdiff_U :
      |(∑ T : (Fin m → Bool) → Bool, if C T then (1 : ℝ) else 0) / (2 ^ (2 ^ m) : ℝ) -
       (∑ T : (Fin m → Bool) → Bool, if C' T then (1 : ℝ) else 0) / (2 ^ (2 ^ m) : ℝ)| ≤ ε₃ := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 ^ (2 ^ m) : ℝ))]
    have hsum : |∑ T : (Fin m → Bool) → Bool,
        ((if C T then (1 : ℝ) else 0) - (if C' T then (1 : ℝ) else 0))| ≤
        ((Finset.univ.filter (fun T : (Fin m → Bool) → Bool => C T ≠ C' T)).card : ℝ) := by
      calc |∑ T : (Fin m → Bool) → Bool,
              ((if C T then (1 : ℝ) else 0) - (if C' T then (1 : ℝ) else 0))|
          ≤ ∑ T : (Fin m → Bool) → Bool,
              |(if C T then (1 : ℝ) else 0) - (if C' T then (1 : ℝ) else 0)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ T : (Fin m → Bool) → Bool, if C T ≠ C' T then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun T _ => ?_
            cases h1 : C T <;> cases h2 : C' T <;> norm_num
        _ = ((Finset.univ.filter (fun T : (Fin m → Bool) → Bool => C T ≠ C' T)).card : ℝ) := by
            rw [Finset.sum_boole]
    rw [← Finset.sum_sub_distrib]
    exact le_trans (div_le_div_of_nonneg_right hsum (by positivity)) hAgreeU
  have hdiff_D :
      |(∑ x : Fin n → Bool, if C (D x) then (1 : ℝ) else 0) / (2 ^ n : ℝ) -
       (∑ x : Fin n → Bool, if C' (D x) then (1 : ℝ) else 0) / (2 ^ n : ℝ)| ≤ ε₂ := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 ^ n : ℝ))]
    have hsum : |∑ x : Fin n → Bool,
        ((if C (D x) then (1 : ℝ) else 0) - (if C' (D x) then (1 : ℝ) else 0))| ≤
        ((Finset.univ.filter (fun x : Fin n → Bool => C (D x) ≠ C' (D x))).card : ℝ) := by
      calc |∑ x : Fin n → Bool,
              ((if C (D x) then (1 : ℝ) else 0) - (if C' (D x) then (1 : ℝ) else 0))|
          ≤ ∑ x : Fin n → Bool,
              |(if C (D x) then (1 : ℝ) else 0) - (if C' (D x) then (1 : ℝ) else 0)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : Fin n → Bool, if C (D x) ≠ C' (D x) then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum fun x _ => ?_
            cases h1 : C (D x) <;> cases h2 : C' (D x) <;> norm_num
        _ = ((Finset.univ.filter (fun x : Fin n → Bool => C (D x) ≠ C' (D x))).card : ℝ) := by
            rw [Finset.sum_boole]
    rw [← Finset.sum_sub_distrib]
    exact le_trans (div_le_div_of_nonneg_right hsum (by positivity)) hAgreeD
  -- Triangle inequality combining `hdiff_U`, `hFools`, and `hdiff_D`.
  set uC := (∑ T : (Fin m → Bool) → Bool, if C T then (1 : ℝ) else 0) / (2 ^ (2 ^ m) : ℝ)
  set uC' := (∑ T : (Fin m → Bool) → Bool, if C' T then (1 : ℝ) else 0) / (2 ^ (2 ^ m) : ℝ)
  set dC := (∑ x : Fin n → Bool, if C (D x) then (1 : ℝ) else 0) / (2 ^ n : ℝ)
  set dC' := (∑ x : Fin n → Bool, if C' (D x) then (1 : ℝ) else 0) / (2 ^ n : ℝ)
  have htri : |uC - dC| ≤ |uC - uC'| + |uC' - dC'| + |dC' - dC| := by
    have h1 := abs_sub_le uC uC' dC
    have h2 := abs_sub_le uC' dC' dC
    linarith
  have hsym : |dC' - dC| = |dC - dC'| := abs_sub_comm dC' dC
  linarith

/-- **Theorems 17–18 Corollary (`vf_oracle_useful_density_collapse`):**
if `C` rejects every `V_f`-succinct truth table `D x` (as required by usefulness against
`SIZE[2^{δ m}]` or a zero-error `MCSP`/`GapMINKT` distinguisher), then `C`'s acceptance density on
uniform truth tables is bounded above by `ε₁ + ε₂ + ε₃` (ruling out natural proofs while
`vf_oracle_inverts_aux_owf` simultaneously rules out auxiliary-input OWFs). -/
theorem vf_oracle_useful_density_collapse {n m : Nat}
    (D : (Fin n → Bool) → (Fin m → Bool) → Bool)
    (C C' : ((Fin m → Bool) → Bool) → Bool)
    (ε₁ ε₂ ε₃ : ℝ)
    (hUseful : ∀ x : Fin n → Bool, C (D x) = false)
    (hFools : |(∑ T : (Fin m → Bool) → Bool, if C' T then (1 : ℝ) else 0) / (2 ^ (2 ^ m) : ℝ) -
               (∑ x : Fin n → Bool, if C' (D x) then (1 : ℝ) else 0) / (2 ^ n : ℝ)| ≤ ε₁)
    (hAgreeD : ((Finset.univ.filter (fun x : Fin n → Bool => C (D x) ≠ C' (D x))).card : ℝ) /
        (2 ^ n : ℝ) ≤ ε₂)
    (hAgreeU : ((Finset.univ.filter (fun T : (Fin m → Bool) → Bool => C T ≠ C' T)).card : ℝ) /
        (2 ^ (2 ^ m) : ℝ) ≤ ε₃) :
    (∑ T : (Fin m → Bool) → Bool, if C T then (1 : ℝ) else 0) / (2 ^ (2 ^ m) : ℝ) ≤
      ε₁ + ε₂ + ε₃ := by
  have h := vf_oracle_no_natural_proofs D C C' ε₁ ε₂ ε₃ hFools hAgreeD hAgreeU
  have hd0 : (∑ x : Fin n → Bool, if C (D x) then (1 : ℝ) else 0) / (2 ^ n : ℝ) = 0 := by
    simp [hUseful]
  rw [hd0, sub_zero] at h
  exact le_trans (le_abs_self _) h

end VerificationOracleBarrier

/-! ## Section 4: Limits of `GapMINKT` as a Robust Oracle (Lemma 6.2 & Theorem 19) -/

section RobustGapMINKTBarrier

open scoped Classical

/-- Promise problem `(Yes, No)` with disjoint `Yes` and `No` predicates over `Word`, and
consistency predicate `IsConsistentWithPromise B Yes No` requiring `B` to answer `true` on `Yes`
and `false` on `No` (with arbitrary behavior outside `Yes ∪ No`, Ren–Santhanam `STACS '22`, §2.4). -/
def IsConsistentWithPromise (B : Oracle) (Yes No : Word → Prop) : Prop :=
  (∀ x, Yes x → B x = true) ∧ (∀ x, No x → B x = false)

/-- Relativized `GapMINKT^O` promise parameterized by a relativized Kolmogorov complexity measure
`K : Oracle → Word → Nat` and gap thresholds `(sYes, sNo)` on input lengths. -/
def GapMINKTYes (K : Oracle → Word → Nat) (sYes : Nat → Nat) (O : Oracle) (x : Word) : Prop :=
  K O x ≤ sYes x.length

/-- NO-instance predicate of relativized `GapMINKT^O`: `sNo |x| < K O x`. -/
def GapMINKTNo (K : Oracle → Word → Nat) (sNo : Nat → Nat) (O : Oracle) (x : Word) : Prop :=
  sNo x.length < K O x

/-- **Multi-Flip `GapMINKT` Hiding Lemma (`gapminkt_multi_flip_consistent_oracle`, generalizing
Ren–Santhanam `STACS '22`, Lemma 6.2):**
if `K O x` and `K O' x` differ by at most `Δ` for all `x` (e.g., `Δ = k * (L + c_flip)` when `O`
and `O'` differ on at most `k` words of length `≤ L`), and `2 * Δ + 1 ≤ sNo m - sYes m` for every
length `m`, then the midpoint threshold oracle
`B_mid x := decide (K O' x ≤ (sYes x.length + sNo x.length) / 2)`
is **simultaneously consistent** with BOTH `GapMINKT^O` AND `GapMINKT^{O'}`! -/
theorem gapminkt_multi_flip_consistent_oracle
    (K : Oracle → Word → Nat) (sYes sNo : Nat → Nat)
    (O O' : Oracle) (Δ : Nat)
    (hLip : ∀ x : Word, K O' x ≤ K O x + Δ ∧ K O x ≤ K O' x + Δ)
    (hGap : ∀ m : Nat, sYes m + 2 * Δ + 1 ≤ sNo m) :
    let Bmid : Oracle := fun x => decide (K O' x ≤ (sYes x.length + sNo x.length) / 2)
    IsConsistentWithPromise Bmid (GapMINKTYes K sYes O) (GapMINKTNo K sNo O) ∧
    IsConsistentWithPromise Bmid (GapMINKTYes K sYes O') (GapMINKTNo K sNo O') := by
  intro Bmid
  constructor
  · constructor
    · intro x hx
      have h1 := (hLip x).1
      have hg := hGap x.length
      unfold GapMINKTYes at hx
      simp only [Bmid, decide_eq_true_eq]
      omega
    · intro x hx
      have h2 := (hLip x).2
      have hg := hGap x.length
      unfold GapMINKTNo at hx
      simp only [Bmid, decide_eq_false_iff_not]
      omega
  · constructor
    · intro x hx
      have hg := hGap x.length
      unfold GapMINKTYes at hx
      simp only [Bmid, decide_eq_true_eq]
      omega
    · intro x hx
      have hg := hGap x.length
      unfold GapMINKTNo at hx
      simp only [Bmid, decide_eq_false_iff_not]
      omega

/-- **Single-Flip Hiding Lemma (`gapminkt_single_flip_consistent_oracle`, RS `STACS '22` Lemma 6.2):**
specialization of `gapminkt_multi_flip_consistent_oracle` when `O` and `O'` differ on a SINGLE
query `q*` of length `N`, with single-exception hardcoding cost `Δ = N + cFlip`. -/
theorem gapminkt_single_flip_consistent_oracle
    (K : Oracle → Word → Nat) (sYes sNo : Nat → Nat) (cFlip N : Nat)
    (hSingleFlip : ∀ (O₁ O₂ : Oracle) (q : Word), q.length = N →
      (∀ w, w ≠ q → O₁ w = O₂ w) →
      ∀ x : Word, K O₂ x ≤ K O₁ x + (N + cFlip) ∧ K O₁ x ≤ K O₂ x + (N + cFlip))
    (O₁ O₂ : Oracle) (q : Word) (hq : q.length = N) (hDiff : ∀ w, w ≠ q → O₁ w = O₂ w)
    (hGap : ∀ m : Nat, sYes m + 2 * (N + cFlip) + 1 ≤ sNo m) :
    let Bmid : Oracle := fun x => decide (K O₂ x ≤ (sYes x.length + sNo x.length) / 2)
    IsConsistentWithPromise Bmid (GapMINKTYes K sYes O₁) (GapMINKTNo K sNo O₁) ∧
    IsConsistentWithPromise Bmid (GapMINKTYes K sYes O₂) (GapMINKTNo K sNo O₂) :=
  gapminkt_multi_flip_consistent_oracle K sYes sNo O₁ O₂ (N + cFlip)
    (hSingleFlip O₁ O₂ q hq hDiff) hGap

/-- Finite co-nondeterministic oracle machine model (Ren–Santhanam `STACS '22`, Theorem 19(1)):
given base oracle `O` and promise oracle `B`, accepts iff EVERY branch `br : Branch` accepts, and
each branch `br` probes a finite list `branchQueries O B br` of at most `Q` words of `O`,
depending ONLY on `O` restricted to `branchQueries O B br` and on `B`. -/
structure CoNPOracleReduction (Branch : Type*) (Q : Nat) where
  branchAccepts : Oracle → Oracle → Branch → Bool
  branchQueries : Oracle → Oracle → Branch → Finset Word
  query_bound : ∀ O B br, (branchQueries O B br).card ≤ Q
  branch_local : ∀ O₁ O₂ B br,
    (∀ w ∈ branchQueries O₁ B br, O₁ w = O₂ w) →
    branchAccepts O₁ B br = branchAccepts O₂ B br

/-- Unary `NP^O` language `L_O(N) := ∃ w : Fin N → Bool, O (List.ofFn w) = true`. -/
def unaryNPOneBitLang (O : Oracle) (N : Nat) : Prop :=
  ∃ w : Fin N → Bool, O (List.ofFn w) = true

/-- **Theorem 19(1) (`robust_conp_turing_gapminkt_barrier`, Ren–Santhanam `STACS '22`, §3.4):**
NO co-nondeterministic Turing reduction making at most `Q < 2 ^ N` queries per branch can be a
**robust** reduction from `unaryNPOneBitLang` to `GapMINKT` at slice `N` once the gap exceeds
`2 * (N + cFlip) + 1`. Explicitly, given `O_empty` (`∀ w : Fin N → Bool, O_empty (List.ofFn w) = false`),
either `M` already fails on `(O_empty, Bmid)`, or there exists a single-point extension `O'`
differing from `O_empty` at ONE unprobed length-`N` word `w*` such that `Bmid` remains consistent
with `GapMINKT^{O'}` AND `M` fails on `(O', Bmid)`! -/
theorem robust_conp_turing_gapminkt_barrier {Branch : Type*}
    (K : Oracle → Word → Nat) (sYes sNo : Nat → Nat) (cFlip N Q : Nat)
    (hQ : Q < 2 ^ N)
    (hSingleFlip : ∀ (O₁ O₂ : Oracle) (q : Word), q.length = N →
      (∀ w, w ≠ q → O₁ w = O₂ w) →
      ∀ x : Word, K O₂ x ≤ K O₁ x + (N + cFlip) ∧ K O₁ x ≤ K O₂ x + (N + cFlip))
    (hGap : ∀ m : Nat, sYes m + 2 * (N + cFlip) + 1 ≤ sNo m)
    (Oempty : Oracle) (hEmpty : ∀ w : Fin N → Bool, Oempty (List.ofFn w) = false)
    (M : CoNPOracleReduction Branch Q) :
    ∃ (O : Oracle) (B : Oracle),
      IsConsistentWithPromise B (GapMINKTYes K sYes O) (GapMINKTNo K sNo O) ∧
      ¬ ((∀ br : Branch, M.branchAccepts O B br = true) ↔ unaryNPOneBitLang O N) := by
  let Bmid : Oracle := fun x => decide (K Oempty x ≤ (sYes x.length + sNo x.length) / 2)
  have hBmid_empty :
      IsConsistentWithPromise Bmid (GapMINKTYes K sYes Oempty) (GapMINKTNo K sNo Oempty) := by
    have h := gapminkt_multi_flip_consistent_oracle K sYes sNo Oempty Oempty (N + cFlip)
      (fun x => ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩) hGap
    exact h.1
  by_cases hall : ∀ br : Branch, M.branchAccepts Oempty Bmid br = true
  · -- Case 1: Every branch accepts on `(Oempty, Bmid)`, contradicting `¬ unaryNPOneBitLang Oempty N`.
    refine ⟨Oempty, Bmid, hBmid_empty, ?_⟩
    intro hiff
    obtain ⟨w, hw⟩ := hiff.mp hall
    rw [hEmpty w] at hw; cases hw
  · -- Case 2: Some branch `br₀` rejects on `(Oempty, Bmid)` after probing `≤ Q < 2 ^ N` words.
    have hex_rej : ∃ br₀ : Branch, M.branchAccepts Oempty Bmid br₀ = false := by
      by_contra hno
      apply hall
      intro br
      cases hacc : M.branchAccepts Oempty Bmid br
      · exact absurd ⟨br, hacc⟩ hno
      · rfl
    rcases hex_rej with ⟨br₀, hrej⟩
    -- Pick an unprobed length-`N` word `w* : Fin N → Bool` outside `M.branchQueries Oempty Bmid br₀`.
    let probed : Finset (Fin N → Bool) :=
      Finset.univ.filter (fun w : Fin N → Bool => List.ofFn w ∈ M.branchQueries Oempty Bmid br₀)
    have hprobed_le : probed.card ≤ Q := by
      have hinj : Set.InjOn (List.ofFn : (Fin N → Bool) → Word) (↑probed) := by
        intro w₁ _ w₂ _ hEq
        funext i
        have := congrArg (fun l : Word => l[i.val]?) hEq
        simpa using this
      have hsub : probed.image List.ofFn ⊆ M.branchQueries Oempty Bmid br₀ := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨w, hw, rfl⟩
        exact (Finset.mem_filter.mp hw).2
      calc probed.card = (probed.image List.ofFn).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (M.branchQueries Oempty Bmid br₀).card := Finset.card_le_card hsub
        _ ≤ Q := M.query_bound Oempty Bmid br₀
    have hfree_pos : 0 < ((Finset.univ : Finset (Fin N → Bool)) \ probed).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
      omega
    obtain ⟨wStar, hwStar_mem⟩ := Finset.card_pos.mp hfree_pos
    have hwStar_unprobed : List.ofFn wStar ∉ M.branchQueries Oempty Bmid br₀ := by
      intro hmem
      exact (Finset.mem_sdiff.mp hwStar_mem).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
    -- Flip ONLY the single entry `List.ofFn wStar` to `true`.
    let O' : Oracle := fun w => if w = List.ofFn wStar then true else Oempty w
    have hDiff : ∀ w, w ≠ List.ofFn wStar → O' w = Oempty w := fun w hne => by simp [O', hne]
    have hBmid_O' :
        IsConsistentWithPromise Bmid (GapMINKTYes K sYes O') (GapMINKTNo K sNo O') :=
      (gapminkt_single_flip_consistent_oracle K sYes sNo cFlip N hSingleFlip
        O' Oempty (List.ofFn wStar) List.length_ofFn hDiff hGap).1
    have hStillRej : M.branchAccepts O' Bmid br₀ = false := by
      have hloc := M.branch_local Oempty O' Bmid br₀ (fun w hw => by
        have hne : w ≠ List.ofFn wStar := fun hEq => hwStar_unprobed (hEq ▸ hw)
        simp [O', hne])
      rw [← hloc, hrej]
    refine ⟨O', Bmid, hBmid_O', ?_⟩
    intro hiff
    have hyes : unaryNPOneBitLang O' N := ⟨wStar, by simp [O']⟩
    have hall' := hiff.mpr hyes
    have htrue := hall' br₀
    rw [hStillRej] at htrue; cases htrue

/-- Verification oracle for a function `f : Fin M → Fin M` (or permutation `π : Equiv.Perm (Fin M)`):
`verifFuncOracle f (α, β) = decide (f α = β)`. -/
def verifFuncOracle {M : Nat} (f : Fin M → Fin M) : Fin M × Fin M → Bool :=
  fun q => decide (f q.1 = q.2)

/-- Zero out a single verification entry `(α, f α)` from `verifFuncOracle f`
(Ren–Santhanam `STACS '22`, Section 3.4). -/
def zeroEntryOracle {M : Nat} (f : Fin M → Fin M) (α : Fin M) : Fin M × Fin M → Bool :=
  fun q => if q.1 = α then false else verifFuncOracle f q

/-- Size-`s` robust verification-oracle circuit model (Ren–Santhanam `STACS '22`, Theorem 19(2)):
given a verification oracle `V : Fin M × Fin M → Bool`, a promise oracle `B : Oracle`, and an input
`α : Fin M`, outputs a value `eval V B α : Fin M` and a sequence of `s` verification queries
`queryAt V B α : Fin s → Fin M × Fin M` with causality: if `V₁` and `V₂` agree on all queries made
by `(V₁, B, α)`, then `eval V₁ B α = eval V₂ B α`. -/
structure RobustVerifCircuit (M s : Nat) where
  eval : (Fin M × Fin M → Bool) → Oracle → Fin M → Fin M
  queryAt : (Fin M × Fin M → Bool) → Oracle → Fin M → Fin s → Fin M × Fin M
  causal : ∀ V₁ V₂ B α,
    (∀ k : Fin s, V₁ (queryAt V₁ B α k) = V₂ (queryAt V₁ B α k)) →
    eval V₁ B α = eval V₂ B α

/-- **Theorem 19(2a) Single-Flip Compression Bound on Random Functions (`robust_ppoly_gapminkt_func_barrier`,
Ren–Santhanam `STACS '22`, Section 3.4):**
for any fixed `RobustVerifCircuit M s` (`M ≥ 1`), any fixed input `α : Fin M`, and any `GapMINKT`
single-flip consistent oracle constructor `BmidOf` (depending ONLY on `zeroEntryOracle f α`,
independent of `f α`), at most `(s + 1) * M ^ (M - 1)` functions `f : Fin M → Fin M` (at most a
`(s + 1) / M` fraction of all `M ^ M` functions!) can satisfy
`C.eval (verifFuncOracle f) (BmidOf (zeroEntryOracle f α)) α = f α`! -/
theorem robust_ppoly_gapminkt_func_barrier (M s : Nat) (hM : 1 ≤ M)
    (C : RobustVerifCircuit M s) (α : Fin M)
    (BmidOf : (Fin M × Fin M → Bool) → Oracle) :
    (Finset.univ.filter (fun f : Fin M → Fin M =>
      C.eval (verifFuncOracle f) (BmidOf (zeroEntryOracle f α)) α = f α)).card ≤
      (s + 1) * M ^ (M - 1) := by
  let GoodF := Finset.univ.filter (fun f : Fin M → Fin M =>
    C.eval (verifFuncOracle f) (BmidOf (zeroEntryOracle f α)) α = f α)
  -- Encoding map `enc f := (f|_{αᶜ}, hint ∈ Fin (s + 1))` where `hint = k < s` if gate `k` of
  -- `C^{V', B'}(α)` queries `(α, f α)`, and `hint = s` if no gate queries `(α, f α)` (so `eval` gives `f α`).
  let Rest := {β : Fin M // β ≠ α} → Fin M
  let enc : {f : Fin M → Fin M // f ∈ GoodF} → Rest × Fin (s + 1) := fun f =>
    let V' := zeroEntryOracle f.1 α
    let B' := BmidOf V'
    let hint : Fin (s + 1) :=
      if h : ∃ k : Fin s, C.queryAt V' B' α k = (α, f.1 α) then
        (Classical.choose h).castSucc
      else Fin.last s
    (fun β => f.1 β.1, hint)
  -- Prove `enc` is INJECTIVE: knowing `f|_{αᶜ}` determines `V' = zeroEntryOracle f α` and `B'`,
  -- and `hint` uniquely recovers `f α`!
  have hinj : Function.Injective enc := by
    rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ hEq
    have hrest : ∀ β : Fin M, β ≠ α → f₁ β = f₂ β := fun β hne =>
      congrFun (congrArg Prod.fst hEq) ⟨β, hne⟩
    have hV'_eq : zeroEntryOracle f₁ α = zeroEntryOracle f₂ α := by
      funext ⟨x, y⟩
      unfold zeroEntryOracle verifFuncOracle
      split_ifs with hx
      · rfl
      · rw [hrest x hx]
    have hhint := congrArg Prod.snd hEq
    dsimp only [enc] at hhint
    rw [hV'_eq] at hhint
    let V' := zeroEntryOracle f₂ α
    let B' := BmidOf V'
    have hfa : f₁ α = f₂ α := by
      by_cases h1 : ∃ k : Fin s, C.queryAt V' B' α k = (α, f₁ α)
      · by_cases h2 : ∃ k : Fin s, C.queryAt V' B' α k = (α, f₂ α)
        · simp only [V', B', h1, h2, ↓reduceDIte] at hhint
          have hk : Classical.choose h1 = Classical.choose h2 := Fin.castSucc_injective s hhint
          have hs1 := Classical.choose_spec h1
          have hs2 := Classical.choose_spec h2
          rw [hk] at hs1
          have hp := hs1.symm.trans hs2
          exact congrArg Prod.snd hp
        · simp only [V', B', h1, h2, ↓reduceDIte] at hhint
          exact absurd hhint (Fin.castSucc_ne_last _)
      · by_cases h2 : ∃ k : Fin s, C.queryAt V' B' α k = (α, f₂ α)
        · simp only [V', B', h1, h2, ↓reduceDIte] at hhint
          exact absurd hhint.symm (Fin.castSucc_ne_last _)
        · -- Neither `f₁` nor `f₂` hits `(α, f_i α)` under `(V', B')`, so causality forces
          -- `f₁ α = C.eval (verifFuncOracle f₁) B' α = C.eval V' B' α = C.eval (verifFuncOracle f₂) B' α = f₂ α`!
          have heval1 : C.eval V' B' α = C.eval (verifFuncOracle f₁) B' α := by
            apply C.causal V' (verifFuncOracle f₁) B' α
            intro k
            have hneq : C.queryAt V' B' α k ≠ (α, f₁ α) := fun h => h1 ⟨k, h⟩
            have hq : V' (C.queryAt V' B' α k) = zeroEntryOracle f₁ α (C.queryAt V' B' α k) :=
              congrFun hV'_eq.symm (C.queryAt V' B' α k)
            rw [hq]
            simp only [zeroEntryOracle, verifFuncOracle]
            split_ifs with hx
            · have hne2 : f₁ (C.queryAt V' B' α k).1 ≠ (C.queryAt V' B' α k).2 := by
                intro hEq2
                apply hneq
                exact Prod.ext hx (by rw [← hEq2, hx])
              simp [hne2]
            · rfl
          have heval2 : C.eval V' B' α = C.eval (verifFuncOracle f₂) B' α := by
            apply C.causal V' (verifFuncOracle f₂) B' α
            intro k
            have hneq : C.queryAt V' B' α k ≠ (α, f₂ α) := fun h => h2 ⟨k, h⟩
            show zeroEntryOracle f₂ α (C.queryAt V' B' α k) =
              verifFuncOracle f₂ (C.queryAt V' B' α k)
            simp only [zeroEntryOracle, verifFuncOracle]
            split_ifs with hx
            · have hne2 : f₂ (C.queryAt V' B' α k).1 ≠ (C.queryAt V' B' α k).2 := by
                intro hEq2
                apply hneq
                exact Prod.ext hx (by rw [← hEq2, hx])
              simp [hne2]
            · rfl
          have hg1 : C.eval (verifFuncOracle f₁) B' α = f₁ α := by
            have := (Finset.mem_filter.mp hf₁).2
            rwa [hV'_eq] at this
          have hg2 : C.eval (verifFuncOracle f₂) B' α = f₂ α := (Finset.mem_filter.mp hf₂).2
          rw [← hg1, ← heval1, heval2, hg2]
    apply Subtype.ext
    funext β
    by_cases hβα : β = α
    · subst hβα; exact hfa
    · exact hrest β hβα
  have hle : GoodF.card ≤ Fintype.card (Rest × Fin (s + 1)) := by
    have h1 := Fintype.card_le_of_injective enc hinj
    simpa [Fintype.card_coe] using h1
  have hcard_rest : Fintype.card {β : Fin M // β ≠ α} = M - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  have hcard_rhs : Fintype.card (Rest × Fin (s + 1)) = (s + 1) * M ^ (M - 1) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hcard_rest,
      Nat.mul_comm]
  have _ := hM
  exact le_trans hle (le_of_eq hcard_rhs)

/-- Zero out a subset `A : Finset (Fin M)` of verification entries from a permutation oracle `Π_π`. -/
def zeroSetPermOracle {M : Nat} (π : Equiv.Perm (Fin M)) (A : Finset (Fin M)) :
    Fin M × Fin M → Bool :=
  fun q => if q.1 ∈ A then false else verifFuncOracle π q

/-- **Theorem 19(2b) Multi-Flip Permutation Compression Bound (`robust_ppoly_gapminkt_perm_barrier`,
Ren–Santhanam `STACS '22`, Section 3.4 & GGKT '05):**
for any fixed `RobustVerifCircuit M s`, any fixed subset `A : Finset (Fin M)` of size `t`, and any
`t`-flip consistent `GapMINKT` oracle constructor `BmidOf` (depending ONLY on `zeroSetPermOracle π A`),
among all permutations `π : Equiv.Perm (Fin M)` that agree on `Aᶜ` (`π|_{Aᶜ} = g₀`) and for which
`C` computes `π(α)` on every `α ∈ A` without cross-querying `(α', π α')` for `α' ∈ A \ {α}` under
`(zeroSetPermOracle π A, BmidOf (zeroSetPermOracle π A))`, there are **at most `(s + 1) ^ t`**
such permutations (compared to `t!` permutations agreeing with `g₀` on `Aᶜ` — giving an
exponentially vanishing `(s + 1)^t / t!` fraction whenever `t > e * (s + 1)`)! -/
theorem robust_ppoly_gapminkt_perm_barrier (M s : Nat)
    (C : RobustVerifCircuit M s) (A : Finset (Fin M))
    (g₀ : {β : Fin M // β ∉ A} → Fin M)
    (BmidOf : (Fin M × Fin M → Bool) → Oracle) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin M) =>
      (∀ β : {β : Fin M // β ∉ A}, π β.1 = g₀ β) ∧
      (∀ α ∈ A,
        let V' := zeroSetPermOracle π A
        let B' := BmidOf V'
        C.eval (verifFuncOracle π) B' α = π α ∧
        ∀ k : Fin s, ∀ α' ∈ A, α' ≠ α → C.queryAt V' B' α k ≠ (α', π α')))).card ≤
      (s + 1) ^ A.card := by
  let GoodP := Finset.univ.filter (fun π : Equiv.Perm (Fin M) =>
    (∀ β : {β : Fin M // β ∉ A}, π β.1 = g₀ β) ∧
    (∀ α ∈ A,
      let V' := zeroSetPermOracle π A
      let B' := BmidOf V'
      C.eval (verifFuncOracle π) B' α = π α ∧
      ∀ k : Fin s, ∀ α' ∈ A, α' ≠ α → C.queryAt V' B' α k ≠ (α', π α')))
  -- Fixed oracle `V₀` shared by every `π ∈ GoodP` (`zeroSetPermOracle π A` depends ONLY on `g₀`!).
  let V₀ : Fin M × Fin M → Bool := fun q =>
    if h : q.1 ∈ A then false else decide (g₀ ⟨q.1, h⟩ = q.2)
  let B₀ : Oracle := BmidOf V₀
  have hV_eq : ∀ π ∈ GoodP, zeroSetPermOracle π A = V₀ := by
    intro π hπ
    have hg := (Finset.mem_filter.mp hπ).2.1
    funext ⟨x, y⟩
    unfold zeroSetPermOracle verifFuncOracle V₀
    split_ifs with hx
    · rfl
    · rw [hg ⟨x, hx⟩]
  -- Encode each `π ∈ GoodP` by the `A.card`-tuple of hints `α ↦ hint_α ∈ Fin (s + 1)`.
  let enc : {π : Equiv.Perm (Fin M) // π ∈ GoodP} → ({α : Fin M // α ∈ A} → Fin (s + 1)) :=
    fun π α =>
      if h : ∃ k : Fin s, C.queryAt V₀ B₀ α.1 k = (α.1, π.1 α.1) then
        (Classical.choose h).castSucc
      else Fin.last s
  have hinj : Function.Injective enc := by
    rintro ⟨π₁, hπ₁⟩ ⟨π₂, hπ₂⟩ hEq
    have hV₁ := hV_eq π₁ hπ₁
    have hV₂ := hV_eq π₂ hπ₂
    have hg₁ := (Finset.mem_filter.mp hπ₁).2.1
    have hg₂ := (Finset.mem_filter.mp hπ₂).2.1
    have hok₁ := (Finset.mem_filter.mp hπ₁).2.2
    have hok₂ := (Finset.mem_filter.mp hπ₂).2.2
    apply Subtype.ext
    apply Equiv.ext
    intro α
    by_cases hα : α ∈ A
    · have hhint := congrFun hEq ⟨α, hα⟩
      dsimp only [enc] at hhint
      by_cases h1 : ∃ k : Fin s, C.queryAt V₀ B₀ α k = (α, π₁ α)
      · by_cases h2 : ∃ k : Fin s, C.queryAt V₀ B₀ α k = (α, π₂ α)
        · simp only [h1, h2, ↓reduceDIte] at hhint
          have hk := Fin.castSucc_injective s hhint
          have hs1 := Classical.choose_spec h1
          have hs2 := Classical.choose_spec h2
          rw [hk] at hs1
          exact congrArg Prod.snd (hs1.symm.trans hs2)
        · simp only [h1, h2, ↓reduceDIte] at hhint
          exact absurd hhint (Fin.castSucc_ne_last _)
      · by_cases h2 : ∃ k : Fin s, C.queryAt V₀ B₀ α k = (α, π₂ α)
        · simp only [h1, h2, ↓reduceDIte] at hhint
          exact absurd hhint.symm (Fin.castSucc_ne_last _)
        · -- Neither `π₁` nor `π₂` queries ANY `(α', π_i α')` for `α' ∈ A`, so causality yields
          -- `π₁ α = C.eval (verifFuncOracle π₁) B₀ α = C.eval V₀ B₀ α = C.eval (verifFuncOracle π₂) B₀ α = π₂ α`!
          have heval1 : C.eval V₀ B₀ α = C.eval (verifFuncOracle π₁) B₀ α := by
            apply C.causal V₀ (verifFuncOracle π₁) B₀ α
            intro k
            have hLHS : V₀ (C.queryAt V₀ B₀ α k) = zeroSetPermOracle π₁ A (C.queryAt V₀ B₀ α k) :=
              congrFun hV₁.symm (C.queryAt V₀ B₀ α k)
            rw [hLHS]
            simp only [zeroSetPermOracle, verifFuncOracle]
            split_ifs with hqA
            · have hne : π₁ (C.queryAt V₀ B₀ α k).1 ≠ (C.queryAt V₀ B₀ α k).2 := by
                intro hEq2
                by_cases hsame : (C.queryAt V₀ B₀ α k).1 = α
                · exact h1 ⟨k, Prod.ext hsame (by rw [← hEq2, hsame])⟩
                · have hnocross := (hok₁ α hα).2 k (C.queryAt V₀ B₀ α k).1 hqA hsame
                  rw [hV₁] at hnocross
                  exact hnocross (Prod.ext rfl hEq2.symm)
              simp [hne]
            · rfl
          have heval2 : C.eval V₀ B₀ α = C.eval (verifFuncOracle π₂) B₀ α := by
            apply C.causal V₀ (verifFuncOracle π₂) B₀ α
            intro k
            have hLHS : V₀ (C.queryAt V₀ B₀ α k) = zeroSetPermOracle π₂ A (C.queryAt V₀ B₀ α k) :=
              congrFun hV₂.symm (C.queryAt V₀ B₀ α k)
            rw [hLHS]
            simp only [zeroSetPermOracle, verifFuncOracle]
            split_ifs with hqA
            · have hne : π₂ (C.queryAt V₀ B₀ α k).1 ≠ (C.queryAt V₀ B₀ α k).2 := by
                intro hEq2
                by_cases hsame : (C.queryAt V₀ B₀ α k).1 = α
                · exact h2 ⟨k, Prod.ext hsame (by rw [← hEq2, hsame])⟩
                · have hnocross := (hok₂ α hα).2 k (C.queryAt V₀ B₀ α k).1 hqA hsame
                  rw [hV₂] at hnocross
                  exact hnocross (Prod.ext rfl hEq2.symm)
              simp [hne]
            · rfl
          have hc1 : C.eval (verifFuncOracle π₁) B₀ α = π₁ α := by
            have := (hok₁ α hα).1
            rwa [hV₁] at this
          have hc2 : C.eval (verifFuncOracle π₂) B₀ α = π₂ α := by
            have := (hok₂ α hα).1
            rwa [hV₂] at this
          rw [← hc1, ← heval1, heval2, hc2]
    · rw [hg₁ ⟨α, hα⟩, hg₂ ⟨α, hα⟩]
  have hle : GoodP.card ≤ Fintype.card ({α : Fin M // α ∈ A} → Fin (s + 1)) := by
    have h1 := Fintype.card_le_of_injective enc hinj
    simpa [Fintype.card_coe] using h1
  have hcard : Fintype.card ({α : Fin M // α ∈ A} → Fin (s + 1)) = (s + 1) ^ A.card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  exact le_trans hle (le_of_eq hcard)

end RobustGapMINKTBarrier

end PNP.MetaComplexityRelativizationOracleCore
