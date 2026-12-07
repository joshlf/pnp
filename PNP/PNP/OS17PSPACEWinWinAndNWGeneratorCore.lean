/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.OS17PseudodeterministicModelCore
import PNP.Nisan91AC0DesignCore
import PNP.HardnessVsRandomnessNW
import PNP.SelfReduciblePSPACE
import PNP.CKSAlternatingTMCore
import PNP.PippengerFischerObliviousTMCore
import PNP.PippengerFischerTLogTCircuitTheorem

/-!
# Concrete `PSPACE` Lex-First Search, Easy-Case Self-Verified Simulation, and Subexponential NW HSG

This module is the second of four modules formalizing Igor C. Oliveira and Rahul Santhanam,
*Pseudodeterministic Constructions in Subexponential Time* (STOC '17, pp. 619–631,
`doi:10.1145/3055399.3055500`). It builds both halves of the Oliveira–Santhanam win-win engine:

1. **Lexicographically First Canonical Witness & Concrete `PSPACE` Machine (`lexFirstWitness`,
   `lexFirstBit`, `lexFirstBitDTM`, `lexFirstBitDTM_spaceBound`, `lexFirstBitDTM_correct`):**
   Defines the canonical lexicographically first `n`-bit witness `lexFirstWitness Q n` and its
   bit-extraction language `lexFirstBit Q n i`. For every `DTIME(O(n^c))`-checkable property `Q`
   decided by a concrete `MultiTapeTM`, constructs a concrete deterministic space-bounded machine
   `lexFirstBitDTM` (`CKSAlternatingTMCore.DTM`) that enumerates `{0, 1}^n` in place, reusing a
   strictly polynomial `O(n + k · T(n))` tape window, and proves both its exact workspace bound
   (`ATM.SpaceBound`) and exact halting correctness.
2. **Case 1 — Downward Self-Reducibility & Easy-`PSPACE` Pseudodeterministic Simulation
   (`DownwardSelfReducible`, `qbf_dsr_localCheck_exact`, `TwoSidedRandBitOracle`,
   `ZeroErrorRandBitOracle`, `bppBitOracle_to_pseudoDet`, `zppBitOracle_to_zeroErrorPseudoDet`):**
   Connects downward self-reducibility and local consistency checking (`SelfReduciblePSPACE.evalQBF`
   and `qbfLocalTest`) with zero-error bit-by-bit witness synthesis: any polynomial-time randomized
   bit-oracle for `lexFirstBit Q` amplifies via pure-`ℚ` majority voting / zero-error repetition and
   an exact union bound over `Fin n` to a polynomial-time (`a.e.`) pseudodeterministic (and, when
   self-verified, zero-error pseudodeterministic) construction returning `lexFirstWitness Q n`.
3. **Case 2 — `OracleCircuit → B2Circuit` Compilation, Subexponential Polynomial-Graph Design,
   and NW Hybrid Reconstruction (`compileOracleToB2`, `os17PrimeScale`, `os17PolyDesign`,
   `os17NWGen`, `nw_hybrid_reconstruction_of_not_hits`, `nwGen_hits_dtime_of_avgCaseHard`,
   `iw01_uniform_nw_sampler_success_prob`):**
   Compiles every pure `OracleCircuit.Circuit` (hence every `MultiTapeTM` via Pippenger–Fischer)
   into an equal-size `B2Circuit`; chooses a Bertrand prime `q(n) ∈ (⌊n^{1/(4k)}⌋ / 2, ⌊n^{1/(4k)}⌋]`
   and constant overlap `a = 4 * k` in `Nisan91AC0DesignCore.polyDesignFull` so seed length is
   `q(n)^2 ≤ n^{1/(2k)}` and NW overhead `3 · n · 2^{4k}` stays polynomial in `q(n)`; and proves
   by pure-`ℕ` counting that average-case hardness of `f` at scale `q(n)` forces `os17NWGen` to hit
   every `1/(n+1)^c`-dense `DTIME(O(n^c))` property deterministically. Also proves the uniform
   sampling advantage lemma underlying Impagliazzo–Wigderson (`2001`) uniform reconstruction.
4. **Deterministic Subexponential NW Search & Win-Win Collapse Interface (`os17NWSearchProg`,
   `os17NWSearchProg_time_subexp`, `UniformPSPACECollapseBridge`):**
   Packages the deterministic first-seed scanner `os17NWSearchProg` with an explicit pure-`ℕ` proof
   that its total runtime obeys `IsSubexpTimeBound k`, and defines the explicit
   `UniformPSPACECollapseBridge` interface linking `a.e.` small-circuit approximability of a
   `PSPACE`-complete function to `a.e.` zero-error randomized bit computation.
-/

set_option autoImplicit false

namespace PNP.OS17PSPACEWinWinAndNWGeneratorCore

open scoped BigOperators
open PNP.OS17PseudodeterministicModelCore
open PNP.Nisan91AC0DesignCore
open PNP.HardnessVsRandomnessNW
open PNP.NearMaxCircuitAndLinearBounds
open PNP.OracleCircuit
open PNP.PippengerFischerObliviousTMCore
open PNP.PippengerFischerTLogTCircuitTheorem
open PNP.CKSAlternatingTMCore

/-! ## Section 1: Lex-First Canonical Witness and Concrete `PSPACE` Enumeration Machine -/

section LexFirstPSPACE

/-- Canonical lexicographically first `n`-bit witness satisfying `Q`: returns `finToBits n idx`
for the smallest `idx : Fin (2 ^ n)` with `Q (finToBits n idx) = true`, or `none` if none exists. -/
def lexFirstWitness (Q : StringProp) (n : Nat) : Option (List Bool) :=
  ((List.finRange (2 ^ n)).find? (fun idx => Q (finToBits n idx))).map (finToBits n)

/-- Soundness of `lexFirstWitness`: whenever `lexFirstWitness Q n = some y`, `Q y = true` and
`y.length = n`. -/
theorem lexFirstWitness_sound {Q : StringProp} {n : Nat} {y : List Bool}
    (h : lexFirstWitness Q n = some y) : Q y = true ∧ y.length = n := by
  unfold lexFirstWitness at h
  obtain ⟨idx, hidx, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨List.find?_some (p := fun u => Q (finToBits n u)) hidx, finToBits_length n idx⟩

/-- Completeness of `lexFirstWitness`: whenever any `n`-bit string satisfies `Q`,
`lexFirstWitness Q n` returns `some y` with `Q y = true` and `y.length = n`. -/
theorem lexFirstWitness_of_exists {Q : StringProp} {n : Nat}
    (h : ∃ w : List Bool, w.length = n ∧ Q w = true) :
    ∃ y : List Bool, lexFirstWitness Q n = some y ∧ Q y = true ∧ y.length = n := by
  obtain ⟨w, hwlen, hwQ⟩ := h
  let idx0 : Fin (2 ^ n) := bitsToFin n w hwlen
  have hQ0 : Q (finToBits n idx0) = true := by simpa [idx0] using hwQ
  have hne : (List.finRange (2 ^ n)).find? (fun idx => Q (finToBits n idx)) ≠ none := by
    intro hnone
    exact List.find?_eq_none.mp hnone idx0 (List.mem_finRange idx0) hQ0
  cases hfind : (List.finRange (2 ^ n)).find? (fun idx => Q (finToBits n idx)) with
  | none => exact absurd hfind hne
  | some idx =>
      refine ⟨finToBits n idx, ?_, List.find?_some (p := fun u => Q (finToBits n u)) hfind,
        finToBits_length n idx⟩
      simp [lexFirstWitness, hfind]

/-- Every dense property with positive numerator at length `n` has a canonical `lexFirstWitness`. -/
theorem lexFirstWitness_of_dense {Q : StringProp} {n₀ n : Nat} {num den : Nat → Nat}
    (h : IsDensePropertyFrom Q n₀ num den) (hn : n₀ ≤ n) (hnum : 0 < num n) :
    ∃ y : List Bool, lexFirstWitness Q n = some y ∧ Q y = true ∧ y.length = n :=
  lexFirstWitness_of_exists (exists_witness_of_dense h hn hnum)

/-- Lexicographic minimality of `lexFirstWitness`: if `lexFirstWitness Q n = some y`, then every
`n`-bit string `z` with `bitsToNat z < bitsToNat y` fails `Q`. -/
theorem lexFirstWitness_minimal {Q : StringProp} {n : Nat} {y : List Bool}
    (h : lexFirstWitness Q n = some y) :
    ∀ z : List Bool, z.length = n → bitsToNat z < bitsToNat y → Q z = false := by
  unfold lexFirstWitness at h
  obtain ⟨idx, hfind, rfl⟩ := Option.map_eq_some_iff.mp h
  intro z hzlen hzlt
  rw [bitsToNat_finToBits] at hzlt
  let L := List.finRange (2 ^ n)
  have hfind' : L.find? (fun idx => Q (finToBits n idx)) = some idx := hfind
  obtain ⟨_, k, hk_lt, hk_eq, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hfind'
  have hlen : L.length = 2 ^ n := List.length_finRange
  have hk_val : idx.val = k := by
    have hget : L[k]'hk_lt = ⟨k, by rw [← hlen]; exact hk_lt⟩ := List.getElem_finRange hk_lt
    rw [hget] at hk_eq
    exact congrArg Fin.val hk_eq.symm
  have hz_lt_k : bitsToNat z < k := by omega
  have hz_lt_len : bitsToNat z < L.length := by omega
  have hfalse := hbefore (bitsToNat z) hz_lt_k
  have hgetz : L[bitsToNat z]'hz_lt_len = bitsToFin n z hzlen := by
    have h1 : L[bitsToNat z]'hz_lt_len = ⟨bitsToNat z, by rw [← hlen]; exact hz_lt_len⟩ :=
      List.getElem_finRange hz_lt_len
    rw [h1]
    rfl
  rw [hgetz, finToBits_bitsToFin] at hfalse
  simpa using hfalse

/-- `i`-th bit of `lexFirstWitness Q n` (defaulting to `false` if no witness exists or `i ≥ n`). -/
def lexFirstBit (Q : StringProp) (n i : Nat) : Bool :=
  match lexFirstWitness Q n with
  | none => false
  | some y => y.getD i false

/-- Recovering `lexFirstWitness Q n` by assembling its `n` bits `lexFirstBit Q n 0, …, n - 1`. -/
theorem list_ofFn_lexFirstBit {Q : StringProp} {n : Nat} {y : List Bool}
    (h : lexFirstWitness Q n = some y) :
    List.ofFn (fun i : Fin n => lexFirstBit Q n i.val) = y := by
  have hlen : y.length = n := (lexFirstWitness_sound h).2
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, lexFirstBit, h, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem hi2, Option.getD_some]

/-- Concrete configuration of the polynomial-space lexicographic witness enumerator
`lexFirstBitDTM`: holds the `n`-bit candidate index `cand`, the current step `stepIdx ≤ T` of the
`k`-tape checker `M`, the checker's tape configuration `tmCfg`, and the halting output `done`. -/
structure LexSearchCfg (k : Nat) (QState Γ : Type) where
  -- Current candidate index in `{0, …, 2^n - 1}` (stored in `n` bits).
  cand : Nat
  -- Current simulation step of the `DTIME(T)` checker `M` (`0 ≤ stepIdx ≤ T`).
  stepIdx : Nat
  -- Current `k`-tape configuration of the checker `M` on `natToBits n cand`.
  tmCfg : Cfg k QState Γ
  -- Halting output: `none` while searching, `some b` upon halting.
  done : Option Bool

/-- Total explicit workspace of a `LexSearchCfg` on input length `n` and checker time bound `T`:
`n` bits for the candidate counter, `Nat.size T` bits for the step clock, and
`k * (n + 2 * stepIdx + 1)` active tape cells across all `k` tapes. -/
def LexSearchCfg.spaceUsed {k : Nat} {QState Γ : Type} (n T : Nat)
    (c : LexSearchCfg k QState Γ) : Nat :=
  n + Nat.size T + k * (n + 2 * c.stepIdx + 1) + 2

/-- Initial configuration of `lexFirstBitDTM`: starts at candidate `0`, step `0`, with `M`
initialized on `natToBits n 0`. -/
def lexFirstBitInit {k : Nat} {QState Γ : Type} (M : MultiTapeTM k QState Γ) (n : Nat) :
    LexSearchCfg k QState Γ :=
  ⟨0, 0, M.initCfg (natToBits n 0), none⟩

/-- One deterministic transition of `lexFirstBitDTM`: steps `M` up to `T` transitions on the
current candidate `cand`; at `stepIdx = T`, accepts with bit `i` if `M` accepted, rejects if all
`2 ^ n` candidates are exhausted, or increments `cand` and resets `M` to reuse the same workspace. -/
def lexFirstBitStep {k : Nat} {QState Γ : Type} (M : MultiTapeTM k QState Γ) (T n i : Nat)
    (c : LexSearchCfg k QState Γ) : LexSearchCfg k QState Γ :=
  match c.done with
  | some _ => c
  | none =>
      if c.stepIdx < T then
        ⟨c.cand, c.stepIdx + 1, M.step c.tmCfg, none⟩
      else if M.accept c.tmCfg.state then
        ⟨c.cand, c.stepIdx, c.tmCfg, some ((natToBits n c.cand).getD i false)⟩
      else if c.cand + 1 < 2 ^ n then
        ⟨c.cand + 1, 0, M.initCfg (natToBits n (c.cand + 1)), none⟩
      else
        ⟨c.cand, c.stepIdx, c.tmCfg, some false⟩

/-- Concrete deterministic `PSPACE` machine (`CKSAlternatingTMCore.DTM`) computing
`lexFirstBit Q n i` by in-place lexicographic enumeration over `{0, 1}^n`. -/
def lexFirstBitDTM {k : Nat} {QState Γ : Type} (M : MultiTapeTM k QState Γ) (T n i : Nat) :
    DTM (LexSearchCfg k QState Γ) where
  halt c := c.done
  step c := lexFirstBitStep M T n i c

/-- Reachability invariant for `lexFirstBitDTM`: `stepIdx ≤ T`, every head of `M` stays within
`[-stepIdx, stepIdx]`, and every tape cell outside `[-stepIdx, max n stepIdx]` holds `M.blank`. -/
def LexSearchInv {k : Nat} {QState Γ : Type} (M : MultiTapeTM k QState Γ) (T n : Nat)
    (c : LexSearchCfg k QState Γ) : Prop :=
  c.cand < 2 ^ n ∧ c.stepIdx ≤ T ∧ c.tmCfg = M.run (natToBits n c.cand) c.stepIdx

private theorem multiTapeTM_head_and_blank_bound {k : Nat} {QState Γ : Type}
    (M : MultiTapeTM k QState Γ) (x : List Bool) :
    ∀ t : Nat,
      (∀ j : Fin k, |(M.run x t).head j| ≤ (t : ℤ)) ∧
      (∀ (j : Fin k) (p : ℤ), p < -(t : ℤ) ∨ (max x.length t : ℤ) ≤ p →
        (M.run x t).tape j p = M.blank)
  | 0 => by
      refine ⟨fun j => by simp [MultiTapeTM.run, MultiTapeTM.initCfg], fun j p hp => ?_⟩
      simp only [MultiTapeTM.run, MultiTapeTM.initCfg, MultiTapeTM.initTape]
      split_ifs with hcond
      · rcases hp with hlt | hge <;> omega
      · rfl
  | t + 1 => by
      obtain ⟨ih_head, ih_blank⟩ := multiTapeTM_head_and_blank_bound M x t
      refine ⟨fun j => ?_, fun j p hp => ?_⟩
      · have hstep := MultiTapeTM.head_step M (M.run x t) j
        have hprev := ih_head j
        change |(M.step (M.run x t)).head j| ≤ ((t + 1 : Nat) : ℤ)
        have htri : |(M.step (M.run x t)).head j| ≤
            |(M.step (M.run x t)).head j - (M.run x t).head j| + |(M.run x t).head j| := by
          have := abs_add_le ((M.step (M.run x t)).head j - (M.run x t).head j)
            ((M.run x t).head j)
          simpa using this
        push_cast
        linarith
      · change Function.update ((M.run x t).tape j) ((M.run x t).head j) _ p = M.blank
        have hprev_head := ih_head j
        have hne : p ≠ (M.run x t).head j := by
          intro heq
          rw [heq] at hp
          rcases hp with hlt | hge
          · have : -((t : ℤ)) ≤ (M.run x t).head j := neg_le_of_abs_le hprev_head
            omega
          · have : (M.run x t).head j ≤ (t : ℤ) := le_of_abs_le hprev_head
            have : (t : ℤ) < (max x.length (t + 1) : ℤ) := by omega
            omega
        rw [Function.update_of_ne hne]
        apply ih_blank j p
        rcases hp with hlt | hge
        · left; omega
        · right; omega

private theorem lexFirstBitStep_preserves_inv {k : Nat} {QState Γ : Type}
    (M : MultiTapeTM k QState Γ) (T n i : Nat) {c : LexSearchCfg k QState Γ}
    (hc : LexSearchInv M T n c) :
    LexSearchInv M T n (lexFirstBitStep M T n i c) := by
  obtain ⟨hcand, hstep, hcfg⟩ := hc
  unfold lexFirstBitStep
  cases hdone : c.done with
  | some _ => exact ⟨hcand, hstep, hcfg⟩
  | none =>
      split_ifs with h1 h2 h3
      · exact ⟨hcand, h1, by rw [hcfg]; rfl⟩
      · exact ⟨hcand, hstep, hcfg⟩
      · exact ⟨h3, Nat.zero_le T, rfl⟩
      · exact ⟨hcand, hstep, hcfg⟩

/-- **Concrete Polynomial-Space Bound for `lexFirstBitDTM` (`lexFirstBitDTM_spaceBound`):**
Every reachable configuration of `(lexFirstBitDTM M T n i).toATM` uses workspace at most
`n + Nat.size T + k * (n + 2 * T + 1) + 2` (and every tape head stays in `[-T, T]` with all cells
outside `[-T, max n T]` blank). For `T(n) = O((n + 1)^c)`, this is strictly polynomial in `n`. -/
theorem lexFirstBitDTM_spaceBound {k : Nat} {QState Γ : Type}
    (M : MultiTapeTM k QState Γ) (T n i : Nat) :
    (lexFirstBitDTM M T n i).toATM.SpaceBound (LexSearchCfg.spaceUsed n T)
      (n + Nat.size T + k * (n + 2 * T + 1) + 2) (lexFirstBitInit M n) ∧
    ∀ (steps : Nat) (c : LexSearchCfg k QState Γ),
      (lexFirstBitDTM M T n i).toATM.Reach steps (lexFirstBitInit M n) c →
      (∀ j : Fin k, |c.tmCfg.head j| ≤ (T : ℤ)) ∧
      (∀ (j : Fin k) (p : ℤ), p < -(T : ℤ) ∨ (max n T : ℤ) ≤ p → c.tmCfg.tape j p = M.blank) := by
  have hinv_reach : ∀ (steps : Nat) (c : LexSearchCfg k QState Γ),
      (lexFirstBitDTM M T n i).toATM.Reach steps (lexFirstBitInit M n) c →
      LexSearchInv M T n c := by
    have hgen : ∀ (steps : Nat) (c d : LexSearchCfg k QState Γ),
        (lexFirstBitDTM M T n i).toATM.Reach steps c d →
        LexSearchInv M T n c → LexSearchInv M T n d := by
      intro steps c d hr
      induction hr with
      | refl => exact id
      | step _ hd _ ih =>
          intro hc
          simp only [DTM.toATM, lexFirstBitDTM, List.mem_singleton] at hd
          subst hd
          exact ih (lexFirstBitStep_preserves_inv M T n i hc)
    intro steps c hr
    exact hgen steps (lexFirstBitInit M n) c hr ⟨Nat.two_pow_pos n, Nat.zero_le T, rfl⟩
  refine ⟨fun steps c hr => ?_, fun steps c hr => ?_⟩
  · have ⟨_, hstep, _⟩ := hinv_reach steps c hr
    unfold LexSearchCfg.spaceUsed
    have : n + 2 * c.stepIdx + 1 ≤ n + 2 * T + 1 := by omega
    have hmul : k * (n + 2 * c.stepIdx + 1) ≤ k * (n + 2 * T + 1) := Nat.mul_le_mul_left k this
    omega
  · obtain ⟨_, hstep, hcfg⟩ := hinv_reach steps c hr
    obtain ⟨hh, hb⟩ := multiTapeTM_head_and_blank_bound M (natToBits n c.cand) c.stepIdx
    rw [natToBits_length] at hb
    refine ⟨fun j => ?_, fun j p hp => ?_⟩
    · rw [hcfg]; exact le_trans (hh j) (by exact_mod_cast hstep)
    · rw [hcfg]
      apply hb j p
      rcases hp with hlt | hge
      · left; omega
      · right; omega

private theorem lexFirstBitDTM_run_from_step {k : Nat} {QState Γ : Type}
    (M : MultiTapeTM k QState Γ) (T n i cand : Nat) :
    ∀ (rem s : Nat), rem + s = T →
      ∀ (fuel : Nat),
        (lexFirstBitDTM M T n i).run (rem + fuel) ⟨cand, s, M.run (natToBits n cand) s, none⟩ =
        (lexFirstBitDTM M T n i).run fuel ⟨cand, T, M.run (natToBits n cand) T, none⟩
  | 0, s, hs, fuel => by
      have hst : s = T := by omega
      subst hst
      simp
  | rem + 1, s, hs, fuel => by
      have hlt : s < T := by omega
      rw [show rem + 1 + fuel = (rem + fuel) + 1 by omega]
      simp only [DTM.run, lexFirstBitDTM, lexFirstBitStep, hlt, ↓reduceIte]
      exact lexFirstBitDTM_run_from_step M T n i cand rem (s + 1) (by omega) fuel

private theorem lexFirstBitDTM_run_from_cand {k : Nat} {QState Γ : Type}
    (M : MultiTapeTM k QState Γ) (T n i : Nat) :
    ∀ (rem cand : Nat), cand + rem = 2 ^ n → 0 < rem →
      (lexFirstBitDTM M T n i).run (rem * (T + 1)) ⟨cand, 0, M.initCfg (natToBits n cand), none⟩ =
        match ((List.finRange (2 ^ n)).drop cand).find?
            (fun idx => M.accepts (finToBits n idx) T) with
        | none => false
        | some idx => (finToBits n idx).getD i false
  | 0, _, _, hpos => absurd hpos (by omega)
  | rem + 1, cand, hsum, _ => by
      have hcand_lt : cand < 2 ^ n := by omega
      have hdrop : (List.finRange (2 ^ n)).drop cand =
          ⟨cand, hcand_lt⟩ :: (List.finRange (2 ^ n)).drop (cand + 1) := by
        have hlen : cand < (List.finRange (2 ^ n)).length := by simpa using hcand_lt
        rw [List.drop_eq_getElem_cons hlen]
        simp
      rw [hdrop, List.find?_cons]
      have hstep_split : (rem + 1) * (T + 1) = T + (rem * (T + 1) + 1) := by ring
      rw [hstep_split]
      have hrunT := lexFirstBitDTM_run_from_step M T n i cand T 0 (by omega) (rem * (T + 1) + 1)
      change (lexFirstBitDTM M T n i).run (T + (rem * (T + 1) + 1))
          ⟨cand, 0, M.run (natToBits n cand) 0, none⟩ = _
      rw [hrunT]
      simp only [DTM.run, lexFirstBitDTM, lexFirstBitStep, lt_self_iff_false, ↓reduceIte]
      have hacc_eq : M.accepts (finToBits n ⟨cand, hcand_lt⟩) T =
          M.accept (M.run (natToBits n cand) T).state := rfl
      rw [hacc_eq]
      cases hacc : M.accept (M.run (natToBits n cand) T).state with
      | true =>
          simp only [↓reduceIte]
          cases rem * (T + 1) with
          | zero =>
              simp only [DTM.run, finToBits]
              cases (natToBits n cand).getD i false <;> rfl
          | succ m =>
              simp [DTM.run, finToBits]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases rem with
          | zero =>
              have hnot : ¬ cand + 1 < 2 ^ n := by omega
              have hdrop_nil : (List.finRange (2 ^ n)).drop (cand + 1) = [] := by
                rw [List.drop_eq_nil_iff, List.length_finRange]; omega
              simp [hnot, hdrop_nil, DTM.run]
          | succ rem' =>
              have hlt' : cand + 1 < 2 ^ n := by omega
              simp only [hlt', ↓reduceIte]
              exact lexFirstBitDTM_run_from_cand M T n i (rem' + 1) (cand + 1) (by omega) (by omega)

/-- **Concrete `PSPACE` Correctness Theorem for `lexFirstBit` (`lexFirstBitDTM_correct`):**
If `Q` is decided in deterministic time `T` on length `n` by a concrete `k`-tape machine `M`, then
running `lexFirstBitDTM M T n i` for `2 ^ n * (T + 1)` steps returns the exact bit
`lexFirstBit Q n i` while keeping workspace bounded by `n + Nat.size T + k * (n + 2 * T + 1) + 2`. -/
theorem lexFirstBitDTM_correct {k : Nat} {QState Γ : Type}
    (M : MultiTapeTM k QState Γ) (Q : StringProp) (T n i : Nat)
    (hM : ∀ x : List Bool, x.length = n → Q x = M.accepts x T) :
    (lexFirstBitDTM M T n i).run (2 ^ n * (T + 1)) (lexFirstBitInit M n) = lexFirstBit Q n i ∧
    (lexFirstBitDTM M T n i).toATM.eval (2 ^ n * (T + 1)) (lexFirstBitInit M n) =
      lexFirstBit Q n i := by
  have hrun := lexFirstBitDTM_run_from_cand M T n i (2 ^ n) 0 (by omega) (Nat.two_pow_pos n)
  rw [List.drop_zero] at hrun
  have hcongr : (List.finRange (2 ^ n)).find? (fun idx => M.accepts (finToBits n idx) T) =
      (List.finRange (2 ^ n)).find? (fun idx => Q (finToBits n idx)) := by
    have hfun : (fun idx : Fin (2 ^ n) => M.accepts (finToBits n idx) T) =
        (fun idx : Fin (2 ^ n) => Q (finToBits n idx)) := by
      funext idx
      exact (hM (finToBits n idx) (finToBits_length n idx)).symm
    rw [hfun]
  rw [hcongr] at hrun
  have hrhs : (match (List.finRange (2 ^ n)).find? (fun idx => Q (finToBits n idx)) with
      | none => false
      | some idx => (finToBits n idx).getD i false) = lexFirstBit Q n i := by
    unfold lexFirstBit lexFirstWitness
    cases (List.finRange (2 ^ n)).find? (fun idx => Q (finToBits n idx)) <;> rfl
  rw [hrhs] at hrun
  exact ⟨hrun, by rw [DTM.eval_toATM]; exact hrun⟩

private theorem nat_size_le_self (m : Nat) : m.size ≤ m :=
  Nat.size_le.mpr Nat.lt_two_pow_self

/-- **Every `P`-Checkable Property Has a Concrete Polynomial-Space `lexFirstBit` Machine:**
For every `IsDTimeCheckable c Q`, there is an explicit `MultiTapeTM` `M` and polynomial time bound
`T n = C * (n + 1) ^ c + C` whose `lexFirstBitDTM M (T n) n i` computes `lexFirstBit Q n i` in
polynomial space `O((n + 1)^c)`. -/
theorem isDTimeCheckable_lexFirstBit_in_pspace {c : Nat} {Q : StringProp}
    (hQ : IsDTimeCheckable c Q) :
    ∃ (k C : Nat) (QState Γ : Type) (_ : Fintype QState) (_ : DecidableEq QState)
      (_ : Fintype Γ) (_ : DecidableEq Γ) (M : MultiTapeTM k QState Γ),
      let T : Nat → Nat := fun n => C * (n + 1) ^ c + C
      IsPolyBound (fun n => n + Nat.size (T n) + k * (n + 2 * T n + 1) + 2) ∧
      ∀ (n i : Nat),
        (lexFirstBitDTM M (T n) n i).run (2 ^ n * (T n + 1)) (lexFirstBitInit M n) =
          lexFirstBit Q n i ∧
        (lexFirstBitDTM M (T n) n i).toATM.SpaceBound (LexSearchCfg.spaceUsed n (T n))
          (n + Nat.size (T n) + k * (n + 2 * T n + 1) + 2) (lexFirstBitInit M n) := by
  obtain ⟨k, C, QState, Γ, hQS, hdQS, hG, hdG, M, hM⟩ := hQ
  refine ⟨k, C, QState, Γ, hQS, hdQS, hG, hdG, M, ?_, fun n i => ?_⟩
  · refine ⟨(2 * k + 1) * (4 * C + 2) + 4, c + 1, fun n => ?_⟩
    dsimp only
    let P := (n + 1) ^ (c + 1)
    have hpow1 : 1 ≤ (n + 1) ^ c := Nat.one_le_pow c (n + 1) (Nat.succ_pos n)
    have hpow_le : (n + 1) ^ c ≤ P := by
      dsimp only [P]; rw [pow_succ]; nlinarith
    have hn_le : n + 1 ≤ P := by
      dsimp only [P]
      calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
        _ ≤ (n + 1) ^ (c + 1) := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
    have hT_le : C * (n + 1) ^ c + C ≤ (2 * C) * P := by
      have h1 : C * (n + 1) ^ c ≤ C * P := Nat.mul_le_mul_left C hpow_le
      have h2 : C ≤ C * P := Nat.le_mul_of_pos_right C (by omega)
      linarith
    have hsize_le : Nat.size (C * (n + 1) ^ c + C) ≤ (2 * C) * P :=
      le_trans (nat_size_le_self _) hT_le
    have hinner : n + 2 * (C * (n + 1) ^ c + C) + 1 ≤ (4 * C + 2) * P := by
      linarith
    have hk_le : k * (n + 2 * (C * (n + 1) ^ c + C) + 1) ≤ (k * (4 * C + 2)) * P := by
      calc k * (n + 2 * (C * (n + 1) ^ c + C) + 1)
          ≤ k * ((4 * C + 2) * P) := Nat.mul_le_mul_left k hinner
        _ = (k * (4 * C + 2)) * P := by ring
    have h1P : 1 ≤ P := by omega
    have hsum : n + Nat.size (C * (n + 1) ^ c + C) + k * (n + 2 * (C * (n + 1) ^ c + C) + 1) + 2
        ≤ (1 + 2 * C + k * (4 * C + 2) + 2) * P := by
      nlinarith
    have hcoeff : 1 + 2 * C + k * (4 * C + 2) + 2 ≤ (2 * k + 1) * (4 * C + 2) + 4 := by
      have : k * (4 * C + 2) ≤ (2 * k) * (4 * C + 2) := Nat.mul_le_mul_right _ (by omega)
      linarith
    exact le_trans hsum (le_trans (Nat.mul_le_mul_right P hcoeff) (Nat.le_add_right _ _))
  · exact ⟨(lexFirstBitDTM_correct M Q (C * (n + 1) ^ c + C) n i (fun x hx => by
        rw [hM x, hx])).1,
      (lexFirstBitDTM_spaceBound M (C * (n + 1) ^ c + C) n i).1⟩

end LexFirstPSPACE

/-! ## Section 2: Downward Self-Reducibility & Case-1 Easy-`PSPACE` Pseudodeterministic Simulation -/

section Case1EasyPSPACE

/-- Abstract downward-self-reducible language specification over an indexed instance type `α`:
instances carry a natural size `instSize`, and a local self-check `localCheck cand x` tests a
candidate solver `cand : α → Option Bool` on `x` using only strictly smaller sub-instances. -/
structure DownwardSelfReducible (α : Type) where
  -- Target Boolean language.
  lang : α → Bool
  -- Natural downward-induction measure on instances.
  instSize : α → Nat
  -- Local consistency check for a candidate partial solver `cand`.
  localCheck : (α → Option Bool) → α → Bool
  -- Soundness: if `cand` passes `localCheck` on `x` and agrees with `lang` on all strictly
  -- smaller instances, then `cand x = some (lang x)`.
  localCheck_sound : ∀ (cand : α → Option Bool) (x : α),
    localCheck cand x = true →
    (∀ y : α, instSize y < instSize x → cand y = some (lang y)) →
    cand x = some (lang x)

/-- **Downward-Self-Reducibility Global Soundness (`dsr_localCheck_implies_exact`):**
Any candidate solver passing `D.localCheck` on every instance of size `≤ m` is guaranteed to be
100% exact (`cand x = some (D.lang x)`) on all instances of size `≤ m` (zero-error verification!). -/
theorem dsr_localCheck_implies_exact {α : Type} (D : DownwardSelfReducible α)
    (cand : α → Option Bool) (m : Nat)
    (hcheck : ∀ x : α, D.instSize x ≤ m → D.localCheck cand x = true) :
    ∀ x : α, D.instSize x ≤ m → cand x = some (D.lang x) := by
  intro x hx
  have hstrong : ∀ (s : Nat) (y : α), D.instSize y = s → s ≤ m → cand y = some (D.lang y) := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
        intro y hy hsm
        apply D.localCheck_sound cand y (hcheck y (hy ▸ hsm))
        intro z hz
        exact ih (D.instSize z) (hy ▸ hz) z rfl (le_trans (le_of_lt (hy ▸ hz)) hsm)
  exact hstrong (D.instSize x) x rfl hx

/-- Concrete instantiation of `DownwardSelfReducible` on prenex `QBF` (`SelfReduciblePSPACE.evalQBF`
and its 3-call Bellman local test `qbfLocalTest`). -/
def qbfDownwardSelfReducible :
    DownwardSelfReducible ((qs : List Bool) × PNP.FiniteSearch.Formula qs.length) where
  lang p := PNP.SelfReduciblePSPACE.evalQBF p.1 p.2
  instSize p := p.1.length
  localCheck cand p := PNP.SelfReduciblePSPACE.qbfLocalTest (fun qs f => cand ⟨qs, f⟩) p.1 p.2
  localCheck_sound cand p hchk hsub := by
    rcases p with ⟨qs, f⟩
    cases qs with
    | nil =>
        simp only [PNP.SelfReduciblePSPACE.qbfLocalTest] at hchk ⊢
        cases hrun : cand ⟨[], f⟩ with
        | none => simp [hrun] at hchk
        | some b =>
            simp only [hrun, beq_iff_eq] at hchk
            exact congrArg some hchk
    | cons q qs =>
        simp only [PNP.SelfReduciblePSPACE.qbfLocalTest] at hchk ⊢
        have h0 := hsub ⟨qs, f.restrict false⟩ (Nat.lt_succ_self qs.length)
        have h1 := hsub ⟨qs, f.restrict true⟩ (Nat.lt_succ_self qs.length)
        rw [h0, h1] at hchk
        cases hrun : cand ⟨q :: qs, f⟩ with
        | none => simp [hrun] at hchk
        | some b =>
            simp only [hrun, beq_iff_eq] at hchk
            cases q <;> exact congrArg some hchk

/-- Exact zero-error `QBF` circuit/solver certification: any candidate passing `qbfLocalTest` on
all quantified formulas of quantifier depth `≤ m` computes `evalQBF` exactly on all depth-`≤ m`
formulas. -/
theorem qbf_dsr_localCheck_exact (cand : PNP.SelfReduciblePSPACE.BoundedQBFCandidate) (m : Nat)
    (hcheck : ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      qs.length ≤ m → PNP.SelfReduciblePSPACE.qbfLocalTest cand qs f = true) :
    ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      qs.length ≤ m → cand qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f) := by
  intro qs f hle
  exact dsr_localCheck_implies_exact qbfDownwardSelfReducible
    (fun p => cand p.1 p.2) m (fun p hp => hcheck p.1 p.2 hp) ⟨qs, f⟩ hle

/-- A finite-randomness two-sided-error (`BPP`-style) bit-oracle for a bit-indexed target
`target : Nat → Nat → Bool`: on `(n, i)` (`i < n`), agrees with `target n i` on at least `2 / 3`
of all `randBits n`-bit random seeds (for all `n ≥ threshold`). -/
structure TwoSidedRandBitOracle (target : Nat → Nat → Bool) where
  -- Randomness complexity per bit query at length `n`.
  randBits : Nat → Nat
  -- Time complexity per bit query at length `n`.
  timeBound : Nat → Nat
  -- Threshold `n₀` from which correctness holds (`a.e.`).
  threshold : Nat
  -- Randomized bit-query execution.
  query : (n i : Nat) → Fin (2 ^ randBits n) → Bool
  -- Two-sided `≥ 2/3` accuracy for every `n ≥ threshold` and every bit index `i < n`.
  accurate : ∀ (n : Nat), threshold ≤ n → ∀ (i : Nat), i < n →
    (2 : ℚ) / 3 ≤
      ((Finset.univ.filter (fun ρ : Fin (2 ^ randBits n) => query n i ρ = target n i)).card : ℚ) /
        (2 ^ randBits n : ℚ)

/-- A finite-randomness zero-error (`ZPP`-style, self-verified) bit-oracle for `target`: on `(n, i)`
(`i < n`), outputs `some (target n i)` on at least `2 / 3` of random seeds and NEVER outputs
`some (!target n i)` (remaining seeds abstain with `none`). -/
structure ZeroErrorRandBitOracle (target : Nat → Nat → Bool) where
  -- Randomness complexity per bit query at length `n`.
  randBits : Nat → Nat
  -- Time complexity per bit query at length `n`.
  timeBound : Nat → Nat
  -- Threshold `n₀` from which correctness holds (`a.e.`).
  threshold : Nat
  -- Zero-error randomized bit-query execution (`none` = abstain).
  query : (n i : Nat) → Fin (2 ^ randBits n) → Option Bool
  -- Strict zero-error soundness: any concrete bit output equals `target n i`.
  sound : ∀ (n : Nat), threshold ≤ n → ∀ (i : Nat), i < n →
    ∀ (ρ : Fin (2 ^ randBits n)) (b : Bool), query n i ρ = some b → b = target n i
  -- Completeness: outputs `some (target n i)` with probability `≥ 2 / 3`.
  complete : ∀ (n : Nat), threshold ≤ n → ∀ (i : Nat), i < n →
    (2 : ℚ) / 3 ≤
      ((Finset.univ.filter
          (fun ρ : Fin (2 ^ randBits n) => query n i ρ = some (target n i))).card : ℚ) /
        (2 ^ randBits n : ℚ)

/-- Repetition count `13 * (Nat.log 2 (3 * n + 1) + 2)` for two-sided bit amplification so each
of the `n` bits errs with probability `≤ 1 / (3 * n)`. -/
def bitAmpTrialsTwoSided (n : Nat) : Nat :=
  13 * (Nat.log 2 (3 * n + 1) + 2)

/-- Repetition count `Nat.log 2 (3 * n + 1) + 2` for zero-error bit amplification so each of the
`n` bits abstains with probability `≤ (1 / 3) ^ t ≤ 1 / (3 * n)`. -/
def bitAmpTrialsZeroError (n : Nat) : Nat :=
  Nat.log 2 (3 * n + 1) + 2

/-- Pure-`ℕ` bound: `3 * n ≤ 2 ^ (Nat.log 2 (3 * n + 1) + 2)` and `3 * n ≤ 3 ^ (Nat.log 2 (3 * n + 1) + 2)`. -/
private theorem three_mul_le_two_pow_log (n : Nat) :
    3 * n ≤ 2 ^ (Nat.log 2 (3 * n + 1) + 2) := by
  have hlt : 3 * n + 1 < 2 ^ (Nat.log 2 (3 * n + 1) + 1) :=
    Nat.lt_pow_succ_log_self (by omega) (3 * n + 1)
  have hle : 2 ^ (Nat.log 2 (3 * n + 1) + 1) ≤ 2 ^ (Nat.log 2 (3 * n + 1) + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Majority vote on `t` Boolean trial results (`true` iff strictly more than `t / 2` are `true`). -/
def boolMajority {t : Nat} (bs : Fin t → Bool) : Bool :=
  decide (t < 2 * (Finset.univ.filter (fun i : Fin t => bs i = true)).card)

/-- Lift a single-bit `TwoSidedRandBitOracle` into a `RandSearchProg` for bit `i` (outputting
the constant-`b` string `List.replicate n b` of length `n`) so we can reuse File 1's
`majorityAmplify_exp_bound` directly. -/
def bitOracleToSearchProg {target : Nat → Nat → Bool} (B : TwoSidedRandBitOracle target)
    (i : Nat) : RandSearchProg where
  randBits := B.randBits
  timeBound := B.timeBound
  run n ρ := some (List.replicate n (B.query n i ρ))

/-- Assemble an `n`-bit string by running the majority-amplified `TwoSidedRandBitOracle` across
all `n` bit positions using a shared amplified seed (union bound holds regardless of correlation!). -/
def assembleFromTwoSided {target : Nat → Nat → Bool} (B : TwoSidedRandBitOracle target) :
    RandSearchProg where
  randBits n := bitAmpTrialsTwoSided n * B.randBits n
  timeBound n := n * (bitAmpTrialsTwoSided n * B.timeBound n + bitAmpTrialsTwoSided n ^ 2) + n
  run n ρ :=
    some (List.ofFn fun i : Fin n =>
      match (majorityAmplify (bitOracleToSearchProg B i.val) (bitAmpTrialsTwoSided n)).run n ρ with
      | some (b :: _) => b
      | _ => false)

private theorem outputCount_add_ne_card (A : RandSearchProg) (n : Nat) (y : List Bool) :
    outputCount A n y +
      (Finset.univ.filter (fun ρ : Fin (2 ^ A.randBits n) =>
        decide (A.run n ρ ≠ some y) = true)).card =
    2 ^ A.randBits n := by
  unfold outputCount
  have hdisj : Disjoint
      (Finset.univ.filter (fun ρ : Fin (2 ^ A.randBits n) => A.run n ρ = some y))
      (Finset.univ.filter (fun ρ : Fin (2 ^ A.randBits n) =>
        decide (A.run n ρ ≠ some y) = true)) := by
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    exact (of_decide_eq_true (Finset.mem_filter.mp h2).2) (Finset.mem_filter.mp h1).2
  have hunion :
      Finset.univ.filter (fun ρ : Fin (2 ^ A.randBits n) => A.run n ρ = some y) ∪
      Finset.univ.filter (fun ρ : Fin (2 ^ A.randBits n) =>
        decide (A.run n ρ ≠ some y) = true) = Finset.univ := by
    ext ρ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      decide_eq_true_eq]
    exact eq_or_ne _ _
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

private theorem card_sdiff_le_outputCount (A : RandSearchProg) (n : Nat) (y : List Bool)
    (bad : Finset (Fin (2 ^ A.randBits n)))
    (h : ∀ ρ : Fin (2 ^ A.randBits n), ρ ∉ bad → A.run n ρ = some y) :
    2 ^ A.randBits n - bad.card ≤ outputCount A n y := by
  have hsub : Finset.univ \ bad ⊆
      Finset.univ.filter (fun ρ : Fin (2 ^ A.randBits n) => A.run n ρ = some y) := by
    intro ρ hρ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ρ (Finset.mem_sdiff.mp hρ).2⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ bad), Finset.card_univ,
    Fintype.card_fin] at hle
  exact hle

/-- **Case 1A — Two-Sided (`BPP`) `PSPACE` Bit-Oracle Yields `a.e.` Pseudodeterministic Witness
Construction (`bppBitOracle_to_pseudoDet`):**
Given any `TwoSidedRandBitOracle (lexFirstBit Q)` with polynomial `timeBound`, assembling all `n`
bits via majority amplification (`bitAmpTrialsTwoSided n` trials per bit, shared seed + exact
pure-`ℚ` union bound) yields a polynomial-time `a.e.` pseudodeterministic algorithm outputting the
exact canonical `lexFirstWitness Q n` with probability `≥ 2 / 3`. -/
theorem bppBitOracle_to_pseudoDet {Q : StringProp} {n₀ : Nat} {num den : Nat → Nat}
    (hDense : IsDensePropertyFrom Q n₀ num den) (hNum : ∀ n, n₀ ≤ n → 0 < num n)
    (B : TwoSidedRandBitOracle (lexFirstBit Q)) :
    (IsPolyBound B.timeBound → IsPolyBound (assembleFromTwoSided B).timeBound) ∧
    ∀ n : Nat, max n₀ B.threshold ≤ n →
      ∃ y : List Bool, lexFirstWitness Q n = some y ∧
        IsPseudoDetAt (assembleFromTwoSided B) Q n y := by
  constructor
  · intro ⟨c, d, hcd⟩
    refine ⟨(c + 1) * 4000, d + 4, fun n => ?_⟩
    have hlog : Nat.log 2 (3 * n + 1) ≤ 3 * n + 1 := Nat.log_le_self 2 (3 * n + 1)
    have ht : bitAmpTrialsTwoSided n ≤ 40 * (n + 1) := by
      unfold bitAmpTrialsTwoSided; omega
    have h1 : B.timeBound n ≤ c * (n + 1) ^ d + c := hcd n
    have hpow1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
    have hB_le : B.timeBound n ≤ (2 * c) * (n + 1) ^ d := by nlinarith
    have hmul_b : bitAmpTrialsTwoSided n * B.timeBound n ≤
        (40 * (n + 1)) * ((2 * c) * (n + 1) ^ d) := Nat.mul_le_mul ht hB_le
    have hsq_t : bitAmpTrialsTwoSided n ^ 2 ≤ 1600 * (n + 1) ^ 2 := by
      have := Nat.mul_le_mul ht ht
      simpa [sq] using by nlinarith
    dsimp only [assembleFromTwoSided]
    have hterm1 : n * (bitAmpTrialsTwoSided n * B.timeBound n + bitAmpTrialsTwoSided n ^ 2) ≤
        (n + 1) * (80 * c * (n + 1) ^ (d + 1) + 1600 * (n + 1) ^ 2) := by
      have : (40 * (n + 1)) * ((2 * c) * (n + 1) ^ d) = 80 * c * (n + 1) ^ (d + 1) := by
        rw [pow_succ]; ring
      nlinarith
    have hterm2 : (n + 1) * (80 * c * (n + 1) ^ (d + 1) + 1600 * (n + 1) ^ 2) =
        80 * c * (n + 1) ^ (d + 2) + 1600 * (n + 1) ^ 3 := by
      rw [pow_succ _ (d + 1), pow_succ _ d]; ring
    have hd2 : (n + 1) ^ (d + 2) ≤ (n + 1) ^ (d + 4) :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
    have h3 : (n + 1) ^ 3 ≤ (n + 1) ^ (d + 4) :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
    have hn1 : n ≤ (n + 1) ^ (d + 4) := by
      have : n + 1 ≤ (n + 1) ^ (d + 4) := by
        calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
          _ ≤ (n + 1) ^ (d + 4) := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
      omega
    nlinarith
  · intro n hn
    have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
    have hnb : B.threshold ≤ n := le_trans (le_max_right _ _) hn
    obtain ⟨y, hy_lex, hyQ, hylen⟩ := lexFirstWitness_of_dense hDense hn0 (hNum n hn0)
    refine ⟨y, hy_lex, hyQ, hylen, ?_⟩
    cases n with
    | zero =>
        have hynil : y = [] := List.eq_nil_of_length_eq_zero hylen
        subst hynil
        have hcnt : outputCount (assembleFromTwoSided B) 0 [] = 2 ^ (assembleFromTwoSided B).randBits 0 := by
          unfold outputCount assembleFromTwoSided
          simp
        unfold outputProb
        rw [hcnt]
        push_cast
        rw [div_self (by positivity : (2 ^ (assembleFromTwoSided B).randBits 0 : ℚ) ≠ 0)]
        norm_num
    | succ n' =>
        let n := n' + 1
        let t := bitAmpTrialsTwoSided n
        let R := t * B.randBits n
        let bad : Fin n → Finset (Fin (2 ^ R)) := fun i =>
          Finset.univ.filter (fun ρ : Fin (2 ^ R) =>
            decide ((majorityAmplify (bitOracleToSearchProg B i.val) t).run n ρ ≠
              some (List.replicate n (lexFirstBit Q n i.val))) = true)
        have hbad_card : ∀ i : Fin n,
            ((bad i).card : ℚ) / (2 ^ R : ℚ) ≤ ((1 : ℚ) / 2) ^ (Nat.log 2 (3 * n + 1) + 2) := by
          intro i
          let targetStr := List.replicate n (lexFirstBit Q n i.val)
          let P_i : StringProp := fun xs => decide (xs = targetStr)
          have hpd : IsPseudoDetAt (bitOracleToSearchProg B i.val) P_i n targetStr := by
            refine ⟨by simp [P_i], List.length_replicate, ?_⟩
            unfold outputProb outputCount bitOracleToSearchProg
            have hfilt :
                Finset.univ.filter
                  (fun ρ : Fin (2 ^ B.randBits n) =>
                    (some (List.replicate n (B.query n i.val ρ)) : Option (List Bool)) =
                      some targetStr) =
                Finset.univ.filter
                  (fun ρ : Fin (2 ^ B.randBits n) => B.query n i.val ρ = lexFirstBit Q n i.val) := by
              ext ρ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.some.injEq,
                targetStr, n, List.replicate_succ, List.cons.injEq]
              constructor
              · intro h; exact h.1
              · intro h; rw [h]; exact ⟨rfl, rfl⟩
            rw [hfilt]
            exact B.accurate n hnb i.val i.isLt
          have hexp := majorityAmplify_exp_bound (bitOracleToSearchProg B i.val) P_i n
            targetStr hpd (Nat.log 2 (3 * n + 1) + 2)
          have hpart : outputCount (majorityAmplify (bitOracleToSearchProg B i.val) t) n
              targetStr + (bad i).card = 2 ^ R :=
            outputCount_add_ne_card (majorityAmplify (bitOracleToSearchProg B i.val) t) n targetStr
          have h2R_pos : (0 : ℚ) < (2 ^ R : ℚ) := by positivity
          have hpart_q :
              (outputCount (majorityAmplify (bitOracleToSearchProg B i.val) t) n
                  targetStr : ℚ) + ((bad i).card : ℚ) = (2 ^ R : ℚ) := by
            exact_mod_cast hpart
          have hsum1 : outputProb (majorityAmplify (bitOracleToSearchProg B i.val) t) n
                targetStr + ((bad i).card : ℚ) / (2 ^ R : ℚ) = 1 := by
            unfold outputProb
            change (outputCount (majorityAmplify (bitOracleToSearchProg B i.val) t) n
                targetStr : ℚ) / (2 ^ R : ℚ) + ((bad i).card : ℚ) / (2 ^ R : ℚ) = 1
            rw [← add_div, hpart_q, div_self (ne_of_gt h2R_pos)]
          change 1 - ((1 : ℚ) / 2) ^ (Nat.log 2 (3 * n + 1) + 2) ≤
            outputProb (majorityAmplify (bitOracleToSearchProg B i.val) t) n targetStr at hexp
          linarith
        let badAll : Finset (Fin (2 ^ R)) := Finset.univ.biUnion bad
        have hbadAll_le : ((badAll.card : ℚ) / (2 ^ R : ℚ)) ≤ (1 : ℚ) / 3 := by
          have hcard_u : badAll.card ≤ ∑ i : Fin n, (bad i).card := Finset.card_biUnion_le
          have hcard_uq : (badAll.card : ℚ) ≤ ∑ i : Fin n, ((bad i).card : ℚ) := by
            exact_mod_cast hcard_u
          have h2R_pos : (0 : ℚ) < (2 ^ R : ℚ) := by positivity
          calc (badAll.card : ℚ) / (2 ^ R : ℚ)
              ≤ (∑ i : Fin n, ((bad i).card : ℚ)) / (2 ^ R : ℚ) :=
                div_le_div_of_nonneg_right hcard_uq (le_of_lt h2R_pos)
            _ = ∑ i : Fin n, ((bad i).card : ℚ) / (2 ^ R : ℚ) := Finset.sum_div _ _ _
            _ ≤ ∑ _i : Fin n, ((1 : ℚ) / 2) ^ (Nat.log 2 (3 * n + 1) + 2) :=
                Finset.sum_le_sum fun i _ => hbad_card i
            _ = (n : ℚ) * ((1 : ℚ) / 2) ^ (Nat.log 2 (3 * n + 1) + 2) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ (1 : ℚ) / 3 := by
                have h3n : (3 * n : ℚ) ≤ (2 ^ (Nat.log 2 (3 * n + 1) + 2) : ℚ) := by
                  exact_mod_cast three_mul_le_two_pow_log n
                have hpow_pos : (0 : ℚ) < (2 ^ (Nat.log 2 (3 * n + 1) + 2) : ℚ) := by positivity
                rw [one_div_pow, mul_one_div, div_le_div_iff₀ hpow_pos (by norm_num : (0 : ℚ) < 3)]
                linarith
        have hcard_good : 2 ^ R - badAll.card ≤ outputCount (assembleFromTwoSided B) n y := by
          refine card_sdiff_le_outputCount (assembleFromTwoSided B) n y badAll (fun ρ hnot_bad => ?_)
          dsimp only [assembleFromTwoSided]
          congr 1
          have hfun : (fun i : Fin n =>
              match (majorityAmplify (bitOracleToSearchProg B i.val) t).run n ρ with
              | some (b :: _) => b
              | _ => false) = (fun i : Fin n => lexFirstBit Q n i.val) := by
            funext i
            have hi : ρ ∉ bad i := fun hm =>
              hnot_bad (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hm⟩)
            have heq : (majorityAmplify (bitOracleToSearchProg B i.val) t).run n ρ =
                some (List.replicate n (lexFirstBit Q n i.val)) := by
              by_contra hne
              exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true hne⟩)
            rw [heq]
            rfl
          rw [hfun]
          exact list_ofFn_lexFirstBit hy_lex
        have hbad_le_tot : badAll.card ≤ 2 ^ R := by
          calc badAll.card ≤ (Finset.univ : Finset (Fin (2 ^ R))).card :=
                Finset.card_le_card (Finset.subset_univ _)
            _ = 2 ^ R := by simp
        have hgood_q : (2 ^ R : ℚ) - (badAll.card : ℚ) ≤
            (outputCount (assembleFromTwoSided B) n y : ℚ) := by
          have h1 : ((2 ^ R - badAll.card : Nat) : ℚ) ≤
              (outputCount (assembleFromTwoSided B) n y : ℚ) := by exact_mod_cast hcard_good
          rw [Nat.cast_sub hbad_le_tot] at h1
          push_cast at h1
          exact h1
        have h2R_pos : (0 : ℚ) < (2 ^ R : ℚ) := by positivity
        unfold outputProb
        change (2 : ℚ) / 3 ≤ (outputCount (assembleFromTwoSided B) n y : ℚ) / (2 ^ R : ℚ)
        have h1 : 1 - (badAll.card : ℚ) / (2 ^ R : ℚ) ≤
            (outputCount (assembleFromTwoSided B) n y : ℚ) / (2 ^ R : ℚ) := by
          rw [sub_le_iff_le_add, ← add_div, one_le_div h2R_pos]
          linarith
        linarith

/-- Lift a zero-error bit-oracle `B` at bit index `i` to a `RandSearchProg` outputting
`List.replicate n b` so we can reuse File 1's `zeroErrorAmplify_bound`. -/
def zeroErrorBitOracleToSearchProg {target : Nat → Nat → Bool}
    (B : ZeroErrorRandBitOracle target) (i : Nat) : RandSearchProg where
  randBits := B.randBits
  timeBound := B.timeBound
  run n ρ := (B.query n i ρ).map (fun b => List.replicate n b)

/-- Assemble an `n`-bit string strictly zero-error from a `ZeroErrorRandBitOracle`: runs
`zeroErrorAmplify` on every bit position `i : Fin n` and returns `some y` iff EVERY bit position
returns `some (b_i :: _)`, else `none`. -/
def assembleFromZeroError {target : Nat → Nat → Bool} (B : ZeroErrorRandBitOracle target) :
    RandSearchProg where
  randBits n := bitAmpTrialsZeroError n * B.randBits n
  timeBound n := n * (bitAmpTrialsZeroError n * B.timeBound n + bitAmpTrialsZeroError n) + n
  run n ρ :=
    let bitRes : Fin n → Option Bool := fun i =>
      match (zeroErrorAmplify (zeroErrorBitOracleToSearchProg B i.val)
          (bitAmpTrialsZeroError n)).run n ρ with
      | some (b :: _) => some b
      | _ => none
    if (List.finRange n).all (fun i => (bitRes i).isSome) then
      some (List.ofFn fun i : Fin n => (bitRes i).getD false)
    else
      none

/-- **Case 1B — Self-Verified (`ZPP`) `PSPACE` Bit-Oracle Yields `a.e.` ZERO-ERROR
Pseudodeterministic Witness Construction (`zppBitOracle_to_zeroErrorPseudoDet`):**
Given any `ZeroErrorRandBitOracle (lexFirstBit Q)` (e.g. from downward-self-reducible local
consistency verification or interactive-proof prover simulation), assembling all `n` bits via
`zeroErrorAmplify` + exact pure-`ℚ` union bound yields a **ZERO-ERROR** pseudodeterministic
algorithm outputting `some (lexFirstWitness Q n)` with probability `≥ 2 / 3` and NEVER outputting
any `some z` with `z ≠ lexFirstWitness Q n`. -/
theorem zppBitOracle_to_zeroErrorPseudoDet {Q : StringProp} {n₀ : Nat} {num den : Nat → Nat}
    (hDense : IsDensePropertyFrom Q n₀ num den) (hNum : ∀ n, n₀ ≤ n → 0 < num n)
    (B : ZeroErrorRandBitOracle (lexFirstBit Q)) :
    (IsPolyBound B.timeBound → IsPolyBound (assembleFromZeroError B).timeBound) ∧
    ∀ n : Nat, max n₀ B.threshold ≤ n →
      ∃ y : List Bool, lexFirstWitness Q n = some y ∧
        IsZeroErrorPseudoDetAt (assembleFromZeroError B) Q n y := by
  constructor
  · intro ⟨c, d, hcd⟩
    refine ⟨(c + 1) * 20, d + 3, fun n => ?_⟩
    have hlog : Nat.log 2 (3 * n + 1) ≤ 3 * n + 1 := Nat.log_le_self 2 (3 * n + 1)
    have ht : bitAmpTrialsZeroError n ≤ 4 * (n + 1) := by
      unfold bitAmpTrialsZeroError; omega
    have h1 : B.timeBound n ≤ c * (n + 1) ^ d + c := hcd n
    have hpow1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
    have hB_le : B.timeBound n ≤ (2 * c) * (n + 1) ^ d := by nlinarith
    have hmul_b : bitAmpTrialsZeroError n * B.timeBound n ≤
        (4 * (n + 1)) * ((2 * c) * (n + 1) ^ d) := Nat.mul_le_mul ht hB_le
    have heq1 : (4 * (n + 1)) * ((2 * c) * (n + 1) ^ d) = 8 * c * (n + 1) ^ (d + 1) := by
      rw [pow_succ]; ring
    dsimp only [assembleFromZeroError]
    have hterm : n * (bitAmpTrialsZeroError n * B.timeBound n + bitAmpTrialsZeroError n) ≤
        (n + 1) * (8 * c * (n + 1) ^ (d + 1) + 4 * (n + 1)) := by nlinarith
    have heq2 : (n + 1) * (8 * c * (n + 1) ^ (d + 1) + 4 * (n + 1)) =
        8 * c * (n + 1) ^ (d + 2) + 4 * (n + 1) ^ 2 := by
      rw [pow_succ _ (d + 1)]; ring
    have hd2 : (n + 1) ^ (d + 2) ≤ (n + 1) ^ (d + 3) :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
    have h2 : (n + 1) ^ 2 ≤ (n + 1) ^ (d + 3) :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
    have hn1 : n ≤ (n + 1) ^ (d + 3) := by
      have : n + 1 ≤ (n + 1) ^ (d + 3) := by
        calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
          _ ≤ (n + 1) ^ (d + 3) := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
      omega
    nlinarith
  · intro n hn
    have hn0 : n₀ ≤ n := le_trans (le_max_left _ _) hn
    have hnb : B.threshold ≤ n := le_trans (le_max_right _ _) hn
    obtain ⟨y, hy_lex, hyQ, hylen⟩ := lexFirstWitness_of_dense hDense hn0 (hNum n hn0)
    cases n with
    | zero =>
        have hynil : y = [] := List.eq_nil_of_length_eq_zero hylen
        subst hynil
        refine ⟨[], hy_lex, ⟨hyQ, rfl, ?_⟩, fun ρ z hz => ?_⟩
        · have hcnt : outputCount (assembleFromZeroError B) 0 [] =
              2 ^ (assembleFromZeroError B).randBits 0 := by
            unfold outputCount assembleFromZeroError
            simp
          unfold outputProb
          rw [hcnt]
          push_cast
          rw [div_self (by positivity : (2 ^ (assembleFromZeroError B).randBits 0 : ℚ) ≠ 0)]
          norm_num
        · dsimp only [assembleFromZeroError] at hz
          simp at hz
          exact hz
    | succ n' =>
        let n := n' + 1
        let t := bitAmpTrialsZeroError n
        let R := t * B.randBits n
        have ht_pos : 1 ≤ t := by unfold t bitAmpTrialsZeroError; omega
        have hbit_amp : ∀ i : Fin n,
            1 - ((1 : ℚ) / 3) ^ t ≤
              outputProb (zeroErrorAmplify (zeroErrorBitOracleToSearchProg B i.val) t) n
                (List.replicate n (lexFirstBit Q n i.val)) ∧
            IsZeroErrorPseudoDetAt (zeroErrorAmplify (zeroErrorBitOracleToSearchProg B i.val) t)
              (fun xs => decide (xs = List.replicate n (lexFirstBit Q n i.val))) n
              (List.replicate n (lexFirstBit Q n i.val)) := by
          intro i
          let targetStr := List.replicate n (lexFirstBit Q n i.val)
          let P_i : StringProp := fun xs => decide (xs = targetStr)
          have hbase : IsZeroErrorPseudoDetAt (zeroErrorBitOracleToSearchProg B i.val) P_i n
              targetStr := by
            refine ⟨⟨by simp [P_i], List.length_replicate, ?_⟩, fun ρ z hz => ?_⟩
            · unfold outputProb outputCount zeroErrorBitOracleToSearchProg
              have hfilt :
                  Finset.univ.filter (fun ρ : Fin (2 ^ B.randBits n) =>
                    (B.query n i.val ρ).map (fun b => List.replicate n b) = some targetStr) =
                  Finset.univ.filter (fun ρ : Fin (2 ^ B.randBits n) =>
                    B.query n i.val ρ = some (lexFirstBit Q n i.val)) := by
                ext ρ
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                cases B.query n i.val ρ with
                | none => simp
                | some b =>
                    simp only [Option.map_some, Option.some.injEq, targetStr, n,
                      List.replicate_succ, List.cons.injEq]
                    constructor
                    · intro h; exact h.1
                    · intro h; rw [h]; exact ⟨rfl, rfl⟩
              rw [hfilt]
              exact B.complete n hnb i.val i.isLt
            · dsimp only [zeroErrorBitOracleToSearchProg] at hz
              obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hz
              rw [B.sound n hnb i.val i.isLt ρ b hb]
          exact zeroErrorAmplify_bound (zeroErrorBitOracleToSearchProg B i.val) P_i n
            targetStr hbase ht_pos
        refine ⟨y, hy_lex, ⟨hyQ, hylen, ?_⟩, ?_⟩
        · let bad : Fin n → Finset (Fin (2 ^ R)) := fun i =>
            Finset.univ.filter (fun ρ : Fin (2 ^ R) =>
              decide ((zeroErrorAmplify (zeroErrorBitOracleToSearchProg B i.val) t).run n ρ ≠
                some (List.replicate n (lexFirstBit Q n i.val))) = true)
          have hbad_card : ∀ i : Fin n, ((bad i).card : ℚ) / (2 ^ R : ℚ) ≤ ((1 : ℚ) / 3) ^ t := by
            intro i
            let targetStr := List.replicate n (lexFirstBit Q n i.val)
            have hamp := (hbit_amp i).1
            have hpart : outputCount (zeroErrorAmplify (zeroErrorBitOracleToSearchProg B i.val) t) n
                targetStr + (bad i).card = 2 ^ R :=
              outputCount_add_ne_card (zeroErrorAmplify (zeroErrorBitOracleToSearchProg B i.val) t)
                n targetStr
            have h2R_pos : (0 : ℚ) < (2 ^ R : ℚ) := by positivity
            have hpart_q :
                (outputCount (zeroErrorAmplify (zeroErrorBitOracleToSearchProg B i.val) t) n
                    targetStr : ℚ) + ((bad i).card : ℚ) = (2 ^ R : ℚ) := by
              exact_mod_cast hpart
            have hsum1 : outputProb (zeroErrorAmplify (zeroErrorBitOracleToSearchProg B i.val) t) n
                  targetStr + ((bad i).card : ℚ) / (2 ^ R : ℚ) = 1 := by
              unfold outputProb
              change (outputCount (zeroErrorAmplify (zeroErrorBitOracleToSearchProg B i.val) t) n
                  targetStr : ℚ) / (2 ^ R : ℚ) + ((bad i).card : ℚ) / (2 ^ R : ℚ) = 1
              rw [← add_div, hpart_q, div_self (ne_of_gt h2R_pos)]
            linarith
          let badAll : Finset (Fin (2 ^ R)) := Finset.univ.biUnion bad
          have hbadAll_le : ((badAll.card : ℚ) / (2 ^ R : ℚ)) ≤ (1 : ℚ) / 3 := by
            have hcard_u : badAll.card ≤ ∑ i : Fin n, (bad i).card := Finset.card_biUnion_le
            have hcard_uq : (badAll.card : ℚ) ≤ ∑ i : Fin n, ((bad i).card : ℚ) := by
              exact_mod_cast hcard_u
            have h2R_pos : (0 : ℚ) < (2 ^ R : ℚ) := by positivity
            calc (badAll.card : ℚ) / (2 ^ R : ℚ)
                ≤ (∑ i : Fin n, ((bad i).card : ℚ)) / (2 ^ R : ℚ) :=
                  div_le_div_of_nonneg_right hcard_uq (le_of_lt h2R_pos)
              _ = ∑ i : Fin n, ((bad i).card : ℚ) / (2 ^ R : ℚ) := Finset.sum_div _ _ _
              _ ≤ ∑ _i : Fin n, ((1 : ℚ) / 3) ^ t := Finset.sum_le_sum fun i _ => hbad_card i
              _ = (n : ℚ) * ((1 : ℚ) / 3) ^ t := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              _ ≤ (n : ℚ) * ((1 : ℚ) / 2) ^ t := by
                  gcongr; norm_num
              _ ≤ (1 : ℚ) / 3 := by
                  have h3n : (3 * n : ℚ) ≤ (2 ^ t : ℚ) := by
                    exact_mod_cast three_mul_le_two_pow_log n
                  have hpow_pos : (0 : ℚ) < (2 ^ t : ℚ) := by positivity
                  rw [one_div_pow, mul_one_div,
                    div_le_div_iff₀ hpow_pos (by norm_num : (0 : ℚ) < 3)]
                  linarith
          have hcard_good : 2 ^ R - badAll.card ≤ outputCount (assembleFromZeroError B) n y := by
            refine card_sdiff_le_outputCount (assembleFromZeroError B) n y badAll (fun ρ hnot_bad => ?_)
            dsimp only [assembleFromZeroError]
            have hall_eq : ∀ i : Fin n,
                (zeroErrorAmplify (zeroErrorBitOracleToSearchProg B i.val) t).run n ρ =
                  some (List.replicate n (lexFirstBit Q n i.val)) := by
              intro i
              have hi : ρ ∉ bad i := fun hm =>
                hnot_bad (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hm⟩)
              by_contra hne
              exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true hne⟩)
            have hall_some :
                ((List.finRange n).all fun i =>
                  (match (zeroErrorAmplify (zeroErrorBitOracleToSearchProg B i.val) t).run n ρ with
                    | some (b :: _) => some b
                    | _ => none).isSome) = true := by
              rw [List.all_eq_true]
              intro i _
              rw [hall_eq i]
              rfl
            change (if ((List.finRange n).all fun i =>
                  (match (zeroErrorAmplify (zeroErrorBitOracleToSearchProg B i.val) t).run n ρ with
                    | some (b :: _) => some b
                    | _ => none).isSome) then
                some (List.ofFn fun i : Fin n =>
                  (match (zeroErrorAmplify (zeroErrorBitOracleToSearchProg B i.val) t).run n ρ with
                    | some (b :: _) => some b
                    | _ => none).getD false)
                else none) = some y
            simp only [hall_some, ↓reduceIte]
            congr 1
            have hfun : (fun i : Fin n =>
                (match (zeroErrorAmplify (zeroErrorBitOracleToSearchProg B i.val) t).run n ρ with
                  | some (b :: _) => some b
                  | _ => none).getD false) = (fun i : Fin n => lexFirstBit Q n i.val) := by
              funext i; rw [hall_eq i]; rfl
            rw [hfun]
            exact list_ofFn_lexFirstBit hy_lex
          have hbad_le_tot : badAll.card ≤ 2 ^ R := by
            calc badAll.card ≤ (Finset.univ : Finset (Fin (2 ^ R))).card :=
                  Finset.card_le_card (Finset.subset_univ _)
              _ = 2 ^ R := by simp
          have hgood_q : (2 ^ R : ℚ) - (badAll.card : ℚ) ≤
              (outputCount (assembleFromZeroError B) n y : ℚ) := by
            have h1 : ((2 ^ R - badAll.card : Nat) : ℚ) ≤
                (outputCount (assembleFromZeroError B) n y : ℚ) := by exact_mod_cast hcard_good
            rw [Nat.cast_sub hbad_le_tot] at h1
            push_cast at h1
            exact h1
          have h2R_pos : (0 : ℚ) < (2 ^ R : ℚ) := by positivity
          unfold outputProb
          change (2 : ℚ) / 3 ≤ (outputCount (assembleFromZeroError B) n y : ℚ) / (2 ^ R : ℚ)
          have h1 : 1 - (badAll.card : ℚ) / (2 ^ R : ℚ) ≤
              (outputCount (assembleFromZeroError B) n y : ℚ) / (2 ^ R : ℚ) := by
            rw [sub_le_iff_le_add, ← add_div, one_le_div h2R_pos]
            linarith
          linarith
        · intro ρ z hz
          dsimp only [assembleFromZeroError] at hz
          split_ifs at hz with hall
          have hz_eq : List.ofFn (fun i : Fin n =>
              (match (zeroErrorAmplify (zeroErrorBitOracleToSearchProg B i.val) t).run n ρ with
                | some (b :: _) => some b
                | _ => none).getD false) = z := Option.some.inj hz
          rw [← hz_eq, ← list_ofFn_lexFirstBit hy_lex]
          congr 1
          funext i
          have hi_some := List.all_eq_true.mp hall i (List.mem_finRange i)
          cases hrun : (zeroErrorAmplify (zeroErrorBitOracleToSearchProg B i.val) t).run n ρ with
          | none =>
              rw [hrun] at hi_some
              exact absurd hi_some (by decide)
          | some ws =>
              have hws := (hbit_amp i).2.2 ρ ws hrun
              rw [hws]
              rfl

end Case1EasyPSPACE

/-! ## Section 3: Pure `OracleCircuit → B2Circuit` Compiler, Subexponential Design, and NW Lemma -/

section Case2NWGenerator

/-- Translate a single `OracleCircuit.Gate` (under constant-`false` oracle) into an equivalent
`B2Gate` assuming `1 ≤ varCount` (so wire `0` is always a valid dummy wire). -/
def oracleGateToB2 (varCount : Nat) : OracleCircuit.Gate → B2Gate
  | .falsum => ⟨B2Op.constOp false, 0, 0⟩
  | .verum => ⟨B2Op.constOp true, 0, 0⟩
  | .input idx => ⟨⟨false, false, true, true⟩, idx, 0⟩
  | .neg src => ⟨⟨true, true, false, false⟩, varCount + src, 0⟩
  | .conj l r => ⟨B2Op.andOp, varCount + l, varCount + r⟩
  | .oracle _ => ⟨B2Op.constOp false, 0, 0⟩

/-- Compile any pure `OracleCircuit.Circuit` into an equal-size `B2Circuit` with zero gate
overhead. -/
def compileOracleToB2 (C : OracleCircuit.Circuit) : B2Circuit :=
  if _hvc : 1 ≤ C.varCount then
    ⟨C.varCount, C.gates.map (oracleGateToB2 C.varCount), .wire (C.varCount + C.output) false⟩
  else
    ⟨C.varCount, [], .const (evalPureCircuit C [])⟩

private theorem lookup_append_left_os17 {xs ys : List Bool} {k : Nat} (hk : k < xs.length) :
    OracleCircuit.lookup (xs ++ ys) k = OracleCircuit.lookup xs k := by
  simp [OracleCircuit.lookup, List.getElem?_append_left hk]

private theorem lookup_append_right_os17 {xs ys : List Bool} {k : Nat} (hk : xs.length ≤ k) :
    OracleCircuit.lookup (xs ++ ys) k = OracleCircuit.lookup ys (k - xs.length) := by
  simp [OracleCircuit.lookup, List.getElem?_append_right hk]

private theorem evalB2Gates_oracleGateToB2_wf (varCount : Nat) (x : List Bool)
    (hx : x.length = varCount) :
    ∀ (gs : List OracleCircuit.Gate) (vs : List Bool),
      (∀ (i : Nat) (hi : i < gs.length), gs[i].valid varCount (vs.length + i) = true) →
      evalB2Gates (gs.map (oracleGateToB2 varCount)) (x ++ vs) =
        x ++ OracleCircuit.evalGates (fun _ => false) x gs vs
  | [], vs, _ => rfl
  | g :: gs, vs, hwf => by
      have hg0 : g.valid varCount vs.length = true := by
        simpa using hwf 0 (Nat.zero_lt_succ _)
      have hrest : ∀ (i : Nat) (hi : i < gs.length),
          gs[i].valid varCount ((vs ++ [g.eval (fun _ => false) x vs]).length + i) = true := by
        intro i hi
        have h := hwf (i + 1) (Nat.succ_lt_succ hi)
        simp only [List.getElem_cons_succ] at h
        simp only [List.length_append, List.length_singleton]
        rwa [show vs.length + 1 + i = vs.length + (i + 1) by omega]
      simp only [List.map_cons, evalB2Gates, OracleCircuit.evalGates]
      have hstep :
          (oracleGateToB2 varCount g).op.eval
            (OracleCircuit.lookup (x ++ vs) (oracleGateToB2 varCount g).lhs)
            (OracleCircuit.lookup (x ++ vs) (oracleGateToB2 varCount g).rhs) =
          g.eval (fun _ => false) x vs := by
        cases g with
        | falsum => simp [oracleGateToB2, OracleCircuit.Gate.eval]
        | verum => simp [oracleGateToB2, OracleCircuit.Gate.eval]
        | input idx =>
            have hidx : idx < x.length := by
              rw [hx]; exact decide_eq_true_eq.mp hg0
            dsimp only [oracleGateToB2, OracleCircuit.Gate.eval, B2Op.eval]
            rw [lookup_append_left_os17 hidx]
            cases OracleCircuit.lookup x idx <;> cases OracleCircuit.lookup (x ++ vs) 0 <;> rfl
        | neg src =>
            dsimp only [oracleGateToB2, OracleCircuit.Gate.eval, B2Op.eval]
            rw [← hx, lookup_append_right_os17 (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
            cases OracleCircuit.lookup vs src <;> cases OracleCircuit.lookup (x ++ vs) 0 <;> rfl
        | conj l r =>
            dsimp only [oracleGateToB2, OracleCircuit.Gate.eval, B2Op.eval, B2Op.andOp]
            rw [← hx, lookup_append_right_os17 (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
              lookup_append_right_os17 (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
            cases OracleCircuit.lookup vs l <;> cases OracleCircuit.lookup vs r <;> rfl
        | oracle _ => simp [oracleGateToB2, OracleCircuit.Gate.eval]
      rw [hstep, List.append_assoc]
      exact evalB2Gates_oracleGateToB2_wf varCount x hx gs
        (vs ++ [g.eval (fun _ => false) x vs]) hrest

/-- **Soundness and Size Preservation of `compileOracleToB2`:**
Every well-formed pure `OracleCircuit.Circuit` compiles into a well-formed `B2Circuit` with the
exact same `varCount`, size `≤ C.gates.length`, and exact pointwise agreement on all inputs of
length `C.varCount`. -/
theorem compileOracleToB2_spec {C : OracleCircuit.Circuit} (hC : C.WellFormed) :
    let B := compileOracleToB2 C
    B.WellFormed ∧ B.varCount = C.varCount ∧ B.size ≤ C.gates.length ∧
      ∀ x : List Bool, x.length = C.varCount → B.eval x = evalPureCircuit C x := by
  dsimp only [compileOracleToB2]
  by_cases hvc : 1 ≤ C.varCount
  · simp only [hvc, ↓reduceDIte]
    have hwf : (⟨C.varCount, C.gates.map (oracleGateToB2 C.varCount),
        .wire (C.varCount + C.output) false⟩ : B2Circuit).WellFormed := by
      refine B2Circuit.wellFormed_of_forall ?_ ?_
      · simp only [B2Out.valid, List.length_map, decide_eq_true_eq]
        have := hC.1; omega
      · intro i hi
        rw [List.length_map] at hi
        rw [List.getElem_map]
        have hg := hC.2 ⟨i, hi⟩
        cases hgi : C.gates[i] with
        | falsum | verum | oracle _ =>
            simp only [oracleGateToB2]; exact ⟨by omega, by omega⟩
        | input idx =>
            rw [hgi] at hg
            have hidx : idx < C.varCount := decide_eq_true_eq.mp hg
            simp only [oracleGateToB2]; exact ⟨by omega, by omega⟩
        | neg src =>
            rw [hgi] at hg
            have hsrc : src < i := decide_eq_true_eq.mp hg
            simp only [oracleGateToB2]; exact ⟨by omega, by omega⟩
        | conj l r =>
            rw [hgi] at hg
            have hlr : l < i ∧ r < i := decide_eq_true_eq.mp hg
            simp only [oracleGateToB2]; exact ⟨by omega, by omega⟩
    refine ⟨hwf, trivial, by simp [B2Circuit.size], fun x hx => ?_⟩
    dsimp only [B2Circuit.eval, B2Out.eval, evalPureCircuit, OracleCircuit.evaluate]
    have hpad : padInput C.varCount x = x ++ [] := by
      rw [padInput_eq_self hx, List.append_nil]
    rw [hpad, evalB2Gates_oracleGateToB2_wf C.varCount x hx C.gates [] (fun i hi => by
      simpa using hC.2 ⟨i, hi⟩)]
    rw [← hx, lookup_append_right_os17 (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      Bool.xor_false]
  · simp only [hvc, ↓reduceDIte]
    have hvc0 : C.varCount = 0 := by omega
    refine ⟨B2Circuit.wellFormed_of_forall rfl (fun _ hi => absurd hi (Nat.not_lt_zero _)),
      trivial, Nat.zero_le _, fun x hx => ?_⟩
    have hxnil : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hxnil
    rfl

/-- **Every `DTIME(O(n^c))`-Checkable Property Has `O((n + 1)^(c + 1))`-Size `B2Circuit`s:**
Combines File 1's Pippenger–Fischer compilation with `compileOracleToB2_spec`. -/
theorem isDTimeCheckable_has_b2Circuits {c : Nat} {Q : StringProp} (hQ : IsDTimeCheckable c Q) :
    ∃ K : Nat, ∀ n : Nat, ∃ B : B2Circuit,
      B.WellFormed ∧ B.varCount = n ∧ B.size ≤ K * (n + 1) ^ (c + 1) + K ∧
        ∀ x : List Bool, x.length = n → B.eval x = Q x := by
  obtain ⟨K, hC⟩ := isDTimeCheckable_has_circuits hQ
  refine ⟨K, fun n => ?_⟩
  obtain ⟨C, hwf, hvc, hsz, hev⟩ := hC n
  obtain ⟨hBwf, hBvc, hBsz, hBev⟩ := compileOracleToB2_spec hwf
  refine ⟨compileOracleToB2 C, hBwf, hBvc.trans hvc, le_trans hBsz hsz, fun x hx => ?_⟩
  rw [hBev x (hx.trans hvc.symm), hev x hx]

private theorem floorRoot_exists (r n : Nat) (hr : 1 ≤ r) : ∃ m : Nat, n < (m + 1) ^ r := by
  refine ⟨n, ?_⟩
  calc n < n + 1 := Nat.lt_succ_self n
    _ = (n + 1) ^ 1 := (pow_one _).symm
    _ ≤ (n + 1) ^ r := Nat.pow_le_pow_right (Nat.succ_pos n) hr

/-- Exact integer `r`-th root floor: the unique `m` satisfying `m ^ r ≤ n < (m + 1) ^ r` for
`1 ≤ r`. -/
def floorRoot (r n : Nat) (hr : 1 ≤ r) : Nat :=
  Nat.find (floorRoot_exists r n hr)

/-- Upper bound `n < (floorRoot r n hr + 1) ^ r`. -/
theorem lt_succ_floorRoot_pow {r n : Nat} (hr : 1 ≤ r) : n < (floorRoot r n hr + 1) ^ r :=
  Nat.find_spec (floorRoot_exists r n hr)

/-- Lower bound `(floorRoot r n hr) ^ r ≤ n`. -/
theorem floorRoot_pow_le {r n : Nat} (hr : 1 ≤ r) : (floorRoot r n hr) ^ r ≤ n := by
  unfold floorRoot
  cases hm : Nat.find (floorRoot_exists r n hr) with
  | zero => simp [zero_pow (by omega : r ≠ 0)]
  | succ m' =>
      have hlt : m' < Nat.find (floorRoot_exists r n hr) := by omega
      have hmin := Nat.find_min (floorRoot_exists r n hr) hlt
      omega

/-- Monotonicity threshold for `floorRoot`: `M ^ r ≤ n → M ≤ floorRoot r n hr`. -/
theorem le_floorRoot_of_pow_le {r n M : Nat} (hr : 1 ≤ r) (h : M ^ r ≤ n) :
    M ≤ floorRoot r n hr := by
  by_contra hlt
  push Not at hlt
  have h1 : floorRoot r n hr + 1 ≤ M := hlt
  have h2 : (floorRoot r n hr + 1) ^ r ≤ M ^ r := Nat.pow_le_pow_left h1 r
  have h3 := lt_succ_floorRoot_pow (n := n) hr
  omega

/-- Bertrand prime scale `q(k, n)` chosen in `(⌊n^{1/(4k)}⌋ / 2, ⌊n^{1/(4k)}⌋]` for `n ≥ 2^(4k)`,
defaulting to `2` for tiny `n`. -/
noncomputable def os17PrimeScale (k n : Nat) : Nat := by
  classical
  by_cases hk : 1 ≤ k
  · let m := floorRoot (4 * k) n (by omega)
    by_cases hm : 2 ≤ m
    · exact Classical.choose (Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega))
    · exact 2
  · exact 2

/-- `os17PrimeScale k n` is always prime. -/
theorem os17PrimeScale_prime (k n : Nat) : Nat.Prime (os17PrimeScale k n) := by
  classical
  unfold os17PrimeScale
  split_ifs with hk
  · dsimp only
    split_ifs with hm
    · exact (Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul _ (by omega))).1
    · exact Nat.prime_two
  · exact Nat.prime_two

/-- Explicit threshold `(2 ^ (4 * k + 1)) ^ (4 * k)` above which `os17PrimeScale k n` satisfies
all subexponential design inequalities simultaneously. -/
def os17DesignThreshold (k : Nat) : Nat :=
  (2 ^ (4 * k + 1)) ^ (4 * k)

/-- **Subexponential Bertrand Prime Scale Bounds (`os17PrimeScale_bounds`):**
For every `k ≥ 1` and `n ≥ os17DesignThreshold k`, letting `m = floorRoot (4 * k) n` and
`q = os17PrimeScale k n`:
1. `q` is prime, `2 ≤ m`, and `2 ^ (4 * k) < q ≤ m`;
2. `n ≤ q ^ (4 * k + 1)` (so `polyDesignFull q (4 * k)` supplies at least `n` sets!);
3. `(3 * m ^ 2) ^ k ≤ n` (giving strict `2^{n^{1/k}}` subexponential time headroom!). -/
theorem os17PrimeScale_bounds {k n : Nat} (hk : 1 ≤ k) (hn : os17DesignThreshold k ≤ n) :
    let m := floorRoot (4 * k) n (by omega)
    let q := os17PrimeScale k n
    Nat.Prime q ∧ 2 ^ (4 * k + 1) ≤ m ∧ m / 2 < q ∧ q ≤ m ∧
      n ≤ q ^ (4 * k + 1) ∧ (3 * m ^ 2) ^ k ≤ n := by
  classical
  let m := floorRoot (4 * k) n (by omega)
  have hm_ge : 2 ^ (4 * k + 1) ≤ m := le_floorRoot_of_pow_le (by omega) hn
  have hm2 : 2 ≤ m := by
    have : 2 ≤ 2 ^ (4 * k + 1) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (4 * k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hq_spec :
      Nat.Prime (os17PrimeScale k n) ∧
      m / 2 < os17PrimeScale k n ∧ os17PrimeScale k n ≤ 2 * (m / 2) := by
    unfold os17PrimeScale
    simp only [hk, ↓reduceDIte]
    have hm2' : 2 ≤ floorRoot (4 * k) n (by omega) := hm2
    simp only [hm2', ↓reduceDIte]
    exact Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul _ (by omega))
  obtain ⟨hq_prime, hq_gt, hq_le2⟩ := hq_spec
  have hq_le_m : os17PrimeScale k n ≤ m := by omega
  have hm1_le_2q : m + 1 ≤ 2 * os17PrimeScale k n := by omega
  have hpow2_le_q : 2 ^ (4 * k) ≤ os17PrimeScale k n := by
    have hhalf : 2 ^ (4 * k) ≤ m / 2 := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 2)]
      have : 2 ^ (4 * k) * 2 = 2 ^ (4 * k + 1) := (pow_succ 2 (4 * k)).symm
      omega
    omega
  have hn_le_qpow : n ≤ os17PrimeScale k n ^ (4 * k + 1) := by
    have hlt := lt_succ_floorRoot_pow (r := 4 * k) (n := n) (by omega)
    calc n ≤ (m + 1) ^ (4 * k) := le_of_lt hlt
      _ ≤ (2 * os17PrimeScale k n) ^ (4 * k) := Nat.pow_le_pow_left hm1_le_2q (4 * k)
      _ = 2 ^ (4 * k) * os17PrimeScale k n ^ (4 * k) := mul_pow 2 _ (4 * k)
      _ ≤ os17PrimeScale k n * os17PrimeScale k n ^ (4 * k) :=
          Nat.mul_le_mul_right _ hpow2_le_q
      _ = os17PrimeScale k n ^ (4 * k + 1) := by rw [pow_succ, mul_comm]
  have he_pow : (3 * m ^ 2) ^ k ≤ n := by
    have h3 : 3 ≤ m ^ 2 := by nlinarith
    have hpow_le := floorRoot_pow_le (r := 4 * k) (n := n) (by omega)
    calc (3 * m ^ 2) ^ k ≤ (m ^ 2 * m ^ 2) ^ k :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_right (m ^ 2) h3) k
      _ = m ^ (4 * k) := by rw [← pow_add, ← pow_mul]
      _ ≤ n := hpow_le
  exact ⟨hq_prime, hm_ge, hq_gt, hq_le_m, hn_le_qpow, he_pow⟩

/-- Explicit subexponential `(q(k, n), 4 * k)` polynomial-graph design inside universe
`Fin (q(k, n) * q(k, n))` for every `n ≥ os17DesignThreshold k`. -/
noncomputable def os17PolyDesign {k n : Nat} (hk : 1 ≤ k) (hn : os17DesignThreshold k ≤ n) :
    NisanDesign n (os17PrimeScale k n * os17PrimeScale k n) (os17PrimeScale k n) (4 * k) :=
  (polyDesignFull (os17PrimeScale k n) (4 * k) (os17PrimeScale_prime k n)).take
    (os17PrimeScale_bounds hk hn).2.2.2.2.1

/-- Explicit Nisan–Wigderson hitting-set generator built from any design family `D` and Boolean
function family `F : (ℓ : Nat) → (Fin ℓ → Bool) → Bool`: maps seed `z : Fin (2 ^ d)` via
`finPowToVec` through `HardnessVsRandomnessNW.nwGen D.sets (F ℓ)` into an `n`-bit `List Bool`. -/
def nwHittingSetGenOfDesign (d ℓ a : Nat → Nat)
    (D : (n : Nat) → NisanDesign n (d n) (ℓ n) (a n))
    (F : (m : Nat) → (Fin m → Bool) → Bool)
    (evalTime : Nat → Nat) : HittingSetGen where
  seedBits := d
  evalTime := evalTime
  gen n z := vecToList (HardnessVsRandomnessNW.nwGen (D n).sets (F (ℓ n)) (finPowToVec z))
  len_eq _ _ := vecToList_length _

/-- Seed length `q(k, n) ^ 2` of `os17NWGen` (always `os17PrimeScale k n * os17PrimeScale k n`). -/
noncomputable def os17SeedBits (k n : Nat) : Nat :=
  os17PrimeScale k n * os17PrimeScale k n

/-- Subexponential NW hitting-set generator `os17NWGen F k evalTime`: uses `os17PolyDesign` for
`n ≥ os17DesignThreshold k` (and the all-`false` string below the threshold), with uniform seed
length `os17SeedBits k n = os17PrimeScale k n * os17PrimeScale k n`. -/
noncomputable def os17NWGen (F : (m : Nat) → (Fin m → Bool) → Bool) (k : Nat)
    (evalTime : Nat → Nat) : HittingSetGen where
  seedBits := os17SeedBits k
  evalTime := evalTime
  gen n z :=
    if h : 1 ≤ k ∧ os17DesignThreshold k ≤ n then
      let D := os17PolyDesign h.1 h.2
      vecToList (HardnessVsRandomnessNW.nwGen D.sets (F (os17PrimeScale k n)) (finPowToVec z))
    else
      List.replicate n false
  len_eq n z := by
    split_ifs with h
    · exact vecToList_length _
    · simp

/-- Exact equality between `HardnessVsRandomnessNW.finVecToWord v` and `vecToList v`. -/
theorem finVecToWord_eq_vecToList {n : Nat} (v : Fin n → Bool) :
    finVecToWord v = vecToList v := by
  apply List.ext_getElem
  · simp [finVecToWord_length]
  · intro i hi1 hi2
    simp [finVecToWord, vecToList]

/-- Exact equality between `countSatisfying Q n` and `HardnessVsRandomnessNW.acceptCount n` of
`Q ∘ vecToList`. -/
theorem countSatisfying_eq_acceptCount (Q : StringProp) (n : Nat) :
    countSatisfying Q n = acceptCount n (fun v : Fin n → Bool => Q (vecToList v)) := by
  unfold countSatisfying acceptCount
  rw [← List.toFinset_card_of_nodup ((allFinVecs_nodup n).filter _)]
  refine Finset.card_bij (fun idx _ => finPowToVec idx) ?_ ?_ ?_
  · intro idx hidx
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨mem_allFinVecs n _, ?_⟩
    have hQ := (Finset.mem_filter.mp hidx).2
    have hvl : vecToList (finPowToVec idx) = finToBits n idx :=
      vecToList_listToVec (finToBits_length n idx)
    rwa [hvl]
  · intro i₁ _ i₂ _ heq
    have := congrArg vecToFinPow heq
    simpa using this
  · intro v hv
    rw [List.mem_toFinset, List.mem_filter] at hv
    refine ⟨vecToFinPow v, ?_, finPowToVec_vecToFinPow v⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hvl : finToBits n (vecToFinPow v) = vecToList v := by
      simp [vecToFinPow]
    rw [hvl]
    exact hv.2

/-- **Failing to Hit a Dense Test Implies Distinguishing (`not_hits_implies_distinguishes`):**
If a generator `G : (Fin d → Bool) → (Fin n → Bool)` fails to hit a test `P` of acceptance density
`≥ 1 / invDenom` (`2 ^ n ≤ invDenom * acceptCount n P`), then `P` distinguishes `G` from uniform
with advantage at least `1 / invDenom` (`DistinguishesWithInvAdv d n G P invDenom`). -/
theorem not_hits_implies_distinguishes {d n invDenom : Nat}
    {G : (Fin d → Bool) → (Fin n → Bool)} {P : (Fin n → Bool) → Bool}
    (hDense : 2 ^ n ≤ invDenom * acceptCount n P)
    (hMiss : ∀ z : Fin d → Bool, P (G z) = false) :
    DistinguishesWithInvAdv d n G P invDenom := by
  by_contra hFool
  obtain ⟨z, hz⟩ := exists_hit_of_dense_and_fool hDense hFool
  rw [hMiss z] at hz
  cases hz

/-- **NW Hybrid Reconstruction Lemma for Missing a Dense `B2Circuit`
(`nw_hybrid_reconstruction_of_not_hits`):**
If `D : NisanDesign n d ℓ a` (`1 ≤ n`) and `nwGen D.sets f` fails to hit a well-formed `n`-input
`B2Circuit` `C` of size `≤ S` accepting at least `2 ^ n / invDenom` strings, then there exists a
well-formed `ℓ`-input `B2Circuit` `B` of size `≤ S + 3 * n * 2 ^ a` computing `f` on at least
`(1 / 2 + 1 / (invDenom * n)) · 2 ^ ℓ` inputs! -/
theorem nw_hybrid_reconstruction_of_not_hits {n d ℓ a S invDenom : Nat} (hn : 1 ≤ n)
    (D : NisanDesign n d ℓ a) (f : (Fin ℓ → Bool) → Bool)
    (C : B2Circuit) (hCwf : C.WellFormed) (hCvc : C.varCount = n) (hCsz : C.size ≤ S)
    (hDense : 2 ^ n ≤ invDenom * countSatisfying C.eval n)
    (hMiss : ∀ z : Fin (2 ^ d), C.eval (vecToList (nwGen D.sets f (finPowToVec z))) = false) :
    ∃ B : B2Circuit,
      B.WellFormed ∧ B.varCount = ℓ ∧ B.size ≤ S + 3 * n * 2 ^ a ∧
        (invDenom * n) * 2 ^ ℓ + 2 * 2 ^ ℓ ≤ 2 * (invDenom * n) * agreeCount ℓ (evalB2Fin B) f := by
  have hDes : IsNWDesign n d ℓ a D.sets := ⟨D.card_eq, D.inter_le⟩
  have hDense' : 2 ^ n ≤ invDenom * acceptCount n (evalB2Fin C) := by
    have heq : acceptCount n (evalB2Fin C) = countSatisfying C.eval n := by
      rw [countSatisfying_eq_acceptCount]
      congr 1; funext v
      dsimp only [evalB2Fin]
      rw [finVecToWord_eq_vecToList]
    rwa [heq]
  have hMiss' : ∀ z : Fin d → Bool, evalB2Fin C (nwGen D.sets f z) = false := by
    intro z
    dsimp only [evalB2Fin]
    rw [finVecToWord_eq_vecToList]
    have := hMiss (vecToFinPow z)
    rwa [finPowToVec_vecToFinPow] at this
  have hDist := not_hits_implies_distinguishes hDense' hMiss'
  obtain ⟨B, hBwf, hBvc, hBsz, hBagree⟩ :=
    nw_distinguisher_yields_small_circuit hn hDes f hCwf hCvc hDist
  exact ⟨B, hBwf, hBvc, le_trans hBsz (Nat.add_le_add_right hCsz _), hBagree⟩

/-- **Case 2 Core — Average-Case Hardness Implies NW Generator Hits Every Dense `B2Circuit`
(`nwGen_hits_b2_of_avgCaseHard`):**
If `f` is `(S + 3 * n * 2 ^ a, invDenom * n)`-average-case hard for `B2Circuit`s, then
`nwGen D.sets f` hits every `1 / invDenom`-dense size-`≤ S` `B2Circuit`. -/
theorem nwGen_hits_b2_of_avgCaseHard {n d ℓ a S invDenom : Nat} (hn : 1 ≤ n)
    (D : NisanDesign n d ℓ a) {f : (Fin ℓ → Bool) → Bool}
    (hHard : IsAvgCaseHardB2 ℓ (S + 3 * n * 2 ^ a) (invDenom * n) f)
    (C : B2Circuit) (hCwf : C.WellFormed) (hCvc : C.varCount = n) (hCsz : C.size ≤ S)
    (hDense : 2 ^ n ≤ invDenom * countSatisfying C.eval n) :
    ∃ z : Fin (2 ^ d), C.eval (vecToList (nwGen D.sets f (finPowToVec z))) = true := by
  by_contra hno
  push Not at hno
  have hMiss : ∀ z : Fin (2 ^ d), C.eval (vecToList (nwGen D.sets f (finPowToVec z))) = false :=
    fun z => Bool.eq_false_iff.mpr (hno z)
  obtain ⟨B, hBwf, hBvc, hBsz, hBagree⟩ :=
    nw_hybrid_reconstruction_of_not_hits hn D f C hCwf hCvc hCsz hDense hMiss
  exact hHard B hBwf hBvc hBsz hBagree

/-- **Uniform Sampling Advantage Lemma (Impagliazzo–Wigderson `2001` Probabilistic Step):**
Let `E : (Fin n → Bool) → Bool` distinguish `G(U_d)` from `U_n` with advantage `δ := distAdv G E`,
and let `i`, `flip` be the winning hybrid index and polarity from `yao_hybrid_next_bit_predictor`
(so the expectation over `r : Fin n → Bool` of `acc(r) - 1/2` is at least `δ / n`). Then at least
a `δ / (2 * n)` fraction of random suffixes `r : Fin n → Bool` satisfy
`acc(r) ≥ 1 / 2 + δ / (2 * n)` (pure-`ℚ` Markov averaging, zero `MeasureTheory`!). -/
theorem iw01_uniform_nw_sampler_success_prob {d n : Nat} (hn : 1 ≤ n)
    (G : (Fin d → Bool) → (Fin n → Bool)) (E : (Fin n → Bool) → Bool) :
    ∃ (i : Fin n) (flip : Bool),
      let acc : (Fin n → Bool) → ℚ := fun r =>
        genProb G (fun y => Nisan91AC0DesignCore.nextBitPred E flip i r y == y i)
      distAdv G E / (2 * n : ℚ) ≤
        ((Finset.univ.filter
            (fun r : Fin n → Bool => (1 : ℚ) / 2 + distAdv G E / (2 * n : ℚ) ≤ acc r)).card : ℚ) /
          (2 ^ n : ℚ) := by
  have hflip_exists : ∃ flip : Bool,
      let E' : (Fin n → Bool) → Bool := fun y => xor (E y) flip
      distAdv G E = genProb G E' - unifProb E' := by
    unfold distAdv
    by_cases hle : unifProb E ≤ genProb G E
    · refine ⟨false, ?_⟩
      dsimp only
      have hE : (fun y => xor (E y) false) = E := funext fun y => Bool.xor_false (E y)
      rw [hE, abs_of_nonneg (by linarith)]
    · refine ⟨true, ?_⟩
      dsimp only
      have hE : (fun y => xor (E y) true) = fun y => !E y := funext fun y => Bool.xor_true (E y)
      rw [hE, genProb_not, unifProb_not, abs_of_neg (by linarith)]
      ring
  obtain ⟨flip, hflip⟩ := hflip_exists
  dsimp only at hflip
  let E' : (Fin n → Bool) → Bool := fun y => xor (E y) flip
  have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := exists_mem_ge_avg hne_fin
    (fun j : Fin n => hybridProb G (j.val + 1) E' - hybridProb G j.val E')
  rw [← genProb_sub_unifProb_eq_sum_hybrid, ← hflip, Finset.card_univ, Fintype.card_fin] at hi
  refine ⟨i, flip, ?_⟩
  let acc : (Fin n → Bool) → ℚ := fun r =>
    genProb G (fun y => Nisan91AC0DesignCore.nextBitPred E flip i r y == y i)
  have hy := yao_hybrid_step_eq G E flip i
  dsimp only at hy
  have havg : (∑ r : Fin n → Bool, acc r) / (2 ^ n : ℚ) =
      (((Finset.univ : Finset ((Fin d → Bool) × (Fin n → Bool))).filter
        fun p => Nisan91AC0DesignCore.nextBitPred E flip i p.2 (G p.1) = G p.1 i).card : ℚ) /
        (2 ^ (d + n) : ℚ) := by
    have hnat : ∑ r : Fin n → Bool,
        (Finset.univ.filter (fun z : Fin d → Bool =>
          (Nisan91AC0DesignCore.nextBitPred E flip i r (G z) == G z i) = true)).card =
        ((Finset.univ : Finset ((Fin d → Bool) × (Fin n → Bool))).filter
          fun p => Nisan91AC0DesignCore.nextBitPred E flip i p.2 (G p.1) = G p.1 i).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset ((Fin d → Bool) × (Fin n → Bool))).filter
          fun p => Nisan91AC0DesignCore.nextBitPred E flip i p.2 (G p.1) = G p.1 i)
        (t := (Finset.univ : Finset (Fin n → Bool)))
        (f := Prod.snd) (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      apply Finset.sum_congr rfl
      intro r _
      refine Finset.card_bij (fun z _ => (z, r)) ?_ ?_ ?_
      · intro z hz
        have hzt := (Finset.mem_filter.mp hz).2
        simp only [beq_iff_eq] at hzt
        simp [hzt]
      · intro z₁ _ z₂ _ h; exact (Prod.mk.inj h).1
      · intro ⟨z, r'⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨heq, rfl⟩
        exact ⟨z, by simp [heq], rfl⟩
    dsimp only [acc, genProb]
    rw [← Finset.sum_div, div_div, ← pow_add]
    congr 1
    exact_mod_cast hnat
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have h2n_pos : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
  have hexp_ge : (1 : ℚ) / 2 + distAdv G E / (n : ℚ) ≤ (∑ r : Fin n → Bool, acc r) / (2 ^ n : ℚ) := by
    have h1 : distAdv G E / (n : ℚ) ≤ hybridProb G (i.val + 1) E' - hybridProb G i.val E' := by
      rw [div_le_iff₀ hn_pos]; linarith
    linarith
  -- Split `∑ r, acc r` into `good` (`acc r ≥ 1/2 + δ/(2n)`, each `≤ 1`) and `bad` (`< 1/2 + δ/(2n)`).
  let thr : ℚ := (1 : ℚ) / 2 + distAdv G E / (2 * n : ℚ)
  let goodS := Finset.univ.filter (fun r : Fin n → Bool => thr ≤ acc r)
  let badS := Finset.univ.filter (fun r : Fin n → Bool => ¬ thr ≤ acc r)
  have hdisj : Disjoint goodS badS := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : goodS ∪ badS = Finset.univ := by
    ext r
    simp only [goodS, badS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em _
  have hsum_split : ∑ r : Fin n → Bool, acc r = (∑ r ∈ goodS, acc r) + ∑ r ∈ badS, acc r := by
    rw [← Finset.sum_union hdisj, hunion]
  have hgood_ub : ∑ r ∈ goodS, acc r ≤ (goodS.card : ℚ) := by
    calc ∑ r ∈ goodS, acc r ≤ ∑ _r ∈ goodS, (1 : ℚ) :=
          Finset.sum_le_sum fun r _ => genProb_le_one G _
      _ = (goodS.card : ℚ) := by simp
  have hbad_ub : ∑ r ∈ badS, acc r ≤ (badS.card : ℚ) * thr := by
    calc ∑ r ∈ badS, acc r ≤ ∑ _r ∈ badS, thr :=
          Finset.sum_le_sum fun r hr => le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hr).2)
      _ = (badS.card : ℚ) * thr := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_sum : (goodS.card : ℚ) + (badS.card : ℚ) = (2 ^ n : ℚ) := by
    have hnat : goodS.card + badS.card = 2 ^ n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact_mod_cast hnat
  have hsum_ub : ∑ r : Fin n → Bool, acc r ≤ (goodS.card : ℚ) + (2 ^ n : ℚ) * thr := by
    have hthr_nn : 0 ≤ thr := by
      dsimp only [thr]
      have : 0 ≤ distAdv G E := abs_nonneg _
      positivity
    have hbad_le : (badS.card : ℚ) * thr ≤ (2 ^ n : ℚ) * thr :=
      mul_le_mul_of_nonneg_right (by linarith [show (0 : ℚ) ≤ goodS.card by positivity]) hthr_nn
    linarith
  have hdiv_ub : (∑ r : Fin n → Bool, acc r) / (2 ^ n : ℚ) ≤
      (goodS.card : ℚ) / (2 ^ n : ℚ) + thr := by
    have := div_le_div_of_nonneg_right hsum_ub (le_of_lt h2n_pos)
    rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt h2n_pos)] at this
    exact this
  have hgap : distAdv G E / (n : ℚ) - distAdv G E / (2 * n : ℚ) = distAdv G E / (2 * n : ℚ) := by
    have hne : (n : ℚ) ≠ 0 := ne_of_gt hn_pos
    field_simp [hne]; ring
  dsimp only [thr] at hdiv_ub
  linarith

end Case2NWGenerator

/-! ## Section 4: Subexponential NW Search Program and Win-Win Collapse Interface -/

section SubexpSearchAndWinWin

/-- Concrete circuit-size threshold at input length `n` for parameter `(k, c)`:
`(n + 1) ^ (c + 2) + 3 * n * 2 ^ (4 * k)`. -/
def os17HardnessSize (k c n : Nat) : Nat :=
  (n + 1) ^ (c + 2) + 3 * n * 2 ^ (4 * k)

/-- Inverse advantage threshold `((n + 1) ^ c) * n` at input length `n` for `1/(n+1)^c`-dense
properties. -/
def os17HardnessInvEps (c n : Nat) : Nat :=
  (n + 1) ^ c * n

/-- Average-case hardness of function family `F` at the Bertrand prime scale `os17PrimeScale k n`
against `os17HardnessSize k c n`-size `B2Circuit`s with inverse advantage `os17HardnessInvEps c n`. -/
def IsOS17AvgCaseHardAt (F : (m : Nat) → (Fin m → Bool) → Bool) (k c n : Nat) : Prop :=
  IsAvgCaseHardB2 (os17PrimeScale k n) (os17HardnessSize k c n) (os17HardnessInvEps c n)
    (F (os17PrimeScale k n))

/-- Deterministic canonical search program scanning all `2 ^ (q(k, n)^2)` seeds of `os17NWGen F k`
and returning the first output satisfying `Q`. Its reported time bound charges `2 ^ (C_F * q(k, n))`
per coordinate evaluation (matching a `PSPACE` function computable in `2^{O(m)}` time) plus
`checkTime n` for testing `Q`. -/
noncomputable def os17NWSearchProg (F : (m : Nat) → (Fin m → Bool) → Bool) (k C_F : Nat)
    (Q : StringProp) (checkTime : Nat → Nat) : DetSearchProg :=
  hsgSearchProg (os17NWGen F k (fun n => n * 2 ^ (C_F * os17PrimeScale k n))) Q checkTime

private theorem os17_subexp_eval_bound {k C_F B₁ m q n : Nat}
    (hm_ge_pow : 2 ^ (4 * k + 1) ≤ m) (hm_ge_cf : 2 * C_F + 4 ≤ m) (hm_ge_B1 : B₁ ≤ m)
    (hB₁ : ∀ u, B₁ ≤ u → u ^ (4 * k + 1) ≤ 2 ^ u)
    (hq_le_m : q ≤ m) (hn_lt : n < (m + 1) ^ (4 * k)) :
    n * 2 ^ (C_F * q) ≤ 2 ^ (m ^ 2) := by
  have h2pow_m : 2 ^ (4 * k) ≤ m :=
    le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hm_ge_pow
  have h2m_pow : n ≤ 2 ^ m := by
    calc n ≤ (m + 1) ^ (4 * k) := le_of_lt hn_lt
      _ ≤ (2 * m) ^ (4 * k) := Nat.pow_le_pow_left (by omega) (4 * k)
      _ = 2 ^ (4 * k) * m ^ (4 * k) := mul_pow 2 m (4 * k)
      _ ≤ m * m ^ (4 * k) := Nat.mul_le_mul_right _ h2pow_m
      _ = m ^ (4 * k + 1) := by rw [pow_succ, mul_comm]
      _ ≤ 2 ^ m := hB₁ m hm_ge_B1
  have hCF_le : C_F * q ≤ m ^ 2 / 2 := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 2)]
    have hmul : (2 * C_F) * q ≤ m * m := Nat.mul_le_mul (by omega) hq_le_m
    calc C_F * q * 2 = (2 * C_F) * q := by ring
      _ ≤ m * m := hmul
      _ = m ^ 2 := (sq m).symm
  have h2m_le_m2 : 2 * m ≤ m ^ 2 := by
    have : 2 * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
    simpa [sq] using this
  calc n * 2 ^ (C_F * q) ≤ 2 ^ m * 2 ^ (m ^ 2 / 2) :=
        Nat.mul_le_mul h2m_pow (Nat.pow_le_pow_right (by omega) hCF_le)
    _ = 2 ^ (m + m ^ 2 / 2) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (m ^ 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem os17_subexp_check_bound {k cQ dQ B₂ m n : Nat} (hk : 1 ≤ k)
    (hm_ge_pow : 2 ^ (4 * k + 1) ≤ m) (hm_ge_cQ : 2 * cQ + 4 ≤ m) (hm_ge_B2 : B₂ ≤ m)
    (hB₂ : ∀ u, B₂ ≤ u → u ^ (4 * k * dQ + 2) ≤ 2 ^ u)
    (hn_lt : n < (m + 1) ^ (4 * k)) :
    cQ * (n + 1) ^ dQ + cQ ≤ 2 ^ (m ^ 2) := by
  have hpow1 : 1 ≤ (n + 1) ^ dQ := Nat.one_le_pow dQ (n + 1) (Nat.succ_pos n)
  have hc2 : cQ * (n + 1) ^ dQ + cQ ≤ (2 * cQ) * (n + 1) ^ dQ := by
    have h1 : cQ ≤ cQ * (n + 1) ^ dQ := Nat.le_mul_of_pos_right cQ hpow1
    have h2 : cQ * (n + 1) ^ dQ + cQ * (n + 1) ^ dQ = (2 * cQ) * (n + 1) ^ dQ := by ring
    omega
  have hn_le_2m : n + 1 ≤ (2 * m) ^ (4 * k) :=
    le_trans hn_lt (Nat.pow_le_pow_left (by omega) (4 * k))
  have hndQ : (n + 1) ^ dQ ≤ 2 ^ (4 * k * dQ) * m ^ (4 * k * dQ) := by
    calc (n + 1) ^ dQ ≤ ((2 * m) ^ (4 * k)) ^ dQ := Nat.pow_le_pow_left hn_le_2m dQ
      _ = (2 * m) ^ (4 * k * dQ) := (pow_mul _ _ _).symm
      _ = 2 ^ (4 * k * dQ) * m ^ (4 * k * dQ) := mul_pow 2 m (4 * k * dQ)
  have h2pow_m : 2 ^ (4 * k) ≤ m :=
    le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hm_ge_pow
  have h2dQ : 2 ^ (4 * k * dQ) ≤ m ^ dQ := by
    rw [pow_mul]; exact Nat.pow_le_pow_left h2pow_m dQ
  have hprod : (2 * cQ) * (n + 1) ^ dQ ≤ m ^ dQ * (m * m ^ (4 * k * dQ)) := by
    have h1 : (n + 1) ^ dQ ≤ m ^ dQ * m ^ (4 * k * dQ) :=
      le_trans hndQ (Nat.mul_le_mul_right _ h2dQ)
    have h2 : (2 * cQ) * (n + 1) ^ dQ ≤ m * (m ^ dQ * m ^ (4 * k * dQ)) :=
      Nat.mul_le_mul (by omega) h1
    calc (2 * cQ) * (n + 1) ^ dQ ≤ m * (m ^ dQ * m ^ (4 * k * dQ)) := h2
      _ = m ^ dQ * (m * m ^ (4 * k * dQ)) := by ring
  have hdQ_le : dQ ≤ 4 * k * dQ + 2 := by
    have : 1 * dQ ≤ (4 * k) * dQ := Nat.mul_le_mul_right dQ (by omega)
    omega
  have hmdQ : m ^ dQ ≤ 2 ^ m :=
    le_trans (Nat.pow_le_pow_right (by omega) hdQ_le) (hB₂ m hm_ge_B2)
  have hm4k : m * m ^ (4 * k * dQ) ≤ 2 ^ m := by
    have heq : m * m ^ (4 * k * dQ) = m ^ (4 * k * dQ + 1) := by rw [pow_succ, mul_comm]
    rw [heq]
    exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (hB₂ m hm_ge_B2)
  have h2m_le_m2 : 2 * m ≤ m ^ 2 := by
    have : 2 * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
    simpa [sq] using this
  calc cQ * (n + 1) ^ dQ + cQ ≤ (2 * cQ) * (n + 1) ^ dQ := hc2
    _ ≤ m ^ dQ * (m * m ^ (4 * k * dQ)) := hprod
    _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul hmdQ hm4k
    _ = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
    _ ≤ 2 ^ (m ^ 2) := Nat.pow_le_pow_right (by omega) h2m_le_m2

/-- **Subexponential Time Bound for `os17NWSearchProg` (`os17NWSearchProg_time_subexp`):**
For every `k ≥ 1`, constant `C_F`, and polynomially bounded `checkTime`, the deterministic NW
first-seed scanner `os17NWSearchProg F k C_F Q checkTime` runs in strict subexponential time
`IsSubexpTimeBound k` (`≤ 2 ^ (n ^ (1 / k))` for all sufficiently large `n`). -/
theorem os17NWSearchProg_time_subexp (F : (m : Nat) → (Fin m → Bool) → Bool) {k : Nat}
    (hk : 1 ≤ k) (C_F : Nat) (Q : StringProp) {checkTime : Nat → Nat}
    (hCheck : IsPolyBound checkTime) :
    IsSubexpTimeBound k (os17NWSearchProg F k C_F Q checkTime).timeBound := by
  obtain ⟨cQ, dQ, hQ⟩ := hCheck
  obtain ⟨B₁, hB₁⟩ := pow_le_two_pow_eventually (4 * k + 1)
  obtain ⟨B₂, hB₂⟩ := pow_le_two_pow_eventually (4 * k * dQ + 2)
  let M₀ := max (2 ^ (4 * k + 1)) (max (2 * C_F + 4) (max (2 * cQ + 4) (max B₁ B₂)))
  refine ⟨M₀ ^ (4 * k), fun n hn => ?_⟩
  have hM0_ge : 2 ^ (4 * k + 1) ≤ M₀ := le_max_left _ _
  have hthresh : os17DesignThreshold k ≤ n :=
    le_trans (Nat.pow_le_pow_left hM0_ge (4 * k)) hn
  obtain ⟨_, hm_pow, _, hq_le_m, _, he_pow⟩ := os17PrimeScale_bounds hk hthresh
  let m := floorRoot (4 * k) n (by omega)
  let q := os17PrimeScale k n
  have hm_ge : M₀ ≤ m := le_floorRoot_of_pow_le (by omega) hn
  refine ⟨3 * m ^ 2, he_pow, ?_⟩
  change 2 ^ (q * q) * (n * 2 ^ (C_F * q) + checkTime n) ≤ 2 ^ (3 * m ^ 2)
  have hq2_le : q * q ≤ m ^ 2 := by
    have : q * q ≤ m * m := Nat.mul_le_mul hq_le_m hq_le_m
    simpa [sq] using this
  have hseed : 2 ^ (q * q) ≤ 2 ^ (m ^ 2) := Nat.pow_le_pow_right (by omega) hq2_le
  have hn_lt : n < (m + 1) ^ (4 * k) := lt_succ_floorRoot_pow (by omega)
  have hm_cf : 2 * C_F + 4 ≤ m :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm_ge
  have hm_cQ : 2 * cQ + 4 ≤ m :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm_ge
  have hm_B1 : B₁ ≤ m :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))) hm_ge
  have hm_B2 : B₂ ≤ m :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))) hm_ge
  have hterm1 : n * 2 ^ (C_F * q) ≤ 2 ^ (m ^ 2) :=
    os17_subexp_eval_bound hm_pow hm_cf hm_B1 hB₁ hq_le_m hn_lt
  have hterm2 : checkTime n ≤ 2 ^ (m ^ 2) :=
    le_trans (hQ n) (os17_subexp_check_bound hk hm_pow hm_cQ hm_B2 hB₂ hn_lt)
  have hsum : n * 2 ^ (C_F * q) + checkTime n ≤ 2 ^ (2 * m ^ 2) := by
    have hadd : n * 2 ^ (C_F * q) + checkTime n ≤ 2 ^ (m ^ 2) + 2 ^ (m ^ 2) :=
      Nat.add_le_add hterm1 hterm2
    have h2 : 2 ^ (m ^ 2) + 2 ^ (m ^ 2) = 2 ^ (m ^ 2 + 1) := by rw [pow_succ]; ring
    have hm1 : 1 ≤ m ^ 2 := by
      have : 1 ≤ m := by omega
      have : 1 * 1 ≤ m * m := Nat.mul_le_mul this this
      simpa [sq] using this
    exact le_trans hadd (h2 ▸ Nat.pow_le_pow_right (by omega) (by omega))
  calc 2 ^ (q * q) * (n * 2 ^ (C_F * q) + checkTime n)
      ≤ 2 ^ (m ^ 2) * 2 ^ (2 * m ^ 2) := Nat.mul_le_mul hseed hsum
    _ = 2 ^ (3 * m ^ 2) := by rw [← pow_add]; ring_nf

/-- **Case 2 Main Theorem (`os17NWSearchProg_hits_of_avgCaseHard`):**
For every `k ≥ 1`, `c ≥ 1`, and every `1 / (n + 1)^c`-dense `DTIME(O(n^c))`-checkable property `Q`,
there exists a threshold `n₀(Q)` such that at EVERY length `n ≥ n₀(Q)` where
`IsOS17AvgCaseHardAt F k c n` holds, the deterministic subexponential search program
`os17NWSearchProg F k C_F Q checkTime` outputs a canonical `n`-bit witness `y` satisfying `Q`
(and hence is probability-`1` zero-error pseudodeterministic at length `n`). -/
theorem os17NWSearchProg_hits_of_avgCaseHard (F : (m : Nat) → (Fin m → Bool) → Bool)
    {k c : Nat} (hk : 1 ≤ k) (C_F : Nat) {Q : StringProp}
    (hQ : IsDTimeCheckable c Q) (hDense : IsInvPolyDense Q c) (checkTime : Nat → Nat) :
    ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → IsOS17AvgCaseHardAt F k c n →
      ∃ y : List Bool,
        (os17NWSearchProg F k C_F Q checkTime).run n = some y ∧
        Q y = true ∧ y.length = n ∧
        IsZeroErrorPseudoDetAt
          (detToRandSearchProg (os17NWSearchProg F k C_F Q checkTime)) Q n y := by
  obtain ⟨K, hCirc⟩ := isDTimeCheckable_has_b2Circuits hQ
  refine ⟨max (os17DesignThreshold k) (max (2 * K + 1) 1), fun n hn hHard => ?_⟩
  have hthresh : os17DesignThreshold k ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have h2K : 2 * K ≤ n := by
    have : 2 * K + 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    omega
  obtain ⟨B, hBwf, hBvc, hBsz, hBev⟩ := hCirc n
  have hBsz' : B.size ≤ (n + 1) ^ (c + 2) := by
    have hpow1 : 1 ≤ (n + 1) ^ (c + 1) := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have h1 : K * (n + 1) ^ (c + 1) + K ≤ (2 * K) * (n + 1) ^ (c + 1) := by nlinarith
    have h2 : (2 * K) * (n + 1) ^ (c + 1) ≤ (n + 1) * (n + 1) ^ (c + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : (n + 1) * (n + 1) ^ (c + 1) = (n + 1) ^ (c + 2) := by ring
    omega
  have hcnt_eq : countSatisfying B.eval n = countSatisfying Q n := by
    unfold countSatisfying
    congr 1; ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hBev (finToBits n idx) (finToBits_length n idx)]
  have hBdense : 2 ^ n ≤ (n + 1) ^ c * countSatisfying B.eval n := by
    rw [hcnt_eq]
    simpa [IsInvPolyDense, IsDenseProperty] using (hDense n).2
  let D := os17PolyDesign hk hthresh
  obtain ⟨z, hz⟩ := nwGen_hits_b2_of_avgCaseHard hn1 D hHard B hBwf hBvc hBsz' hBdense
  have hHits : HitsPropertyAt (os17NWGen F k (fun m => m * 2 ^ (C_F * os17PrimeScale k m))) Q n := by
    refine ⟨z, ?_⟩
    dsimp only [os17NWGen]
    simp only [hk, hthresh, and_self, ↓reduceDIte]
    rw [← hBev _ (vecToList_length _)]
    exact hz
  exact hsgSearchProg_hits_canonical _ Q checkTime hHits

/-- **Explicit IW01 / TV07 Uniform `PSPACE` Collapse Bridge (`UniformPSPACECollapseBridge`):**
Captures the classic Impagliazzo–Wigderson (`2001`) + Trevisan–Vadhan (`2007`) uniform collapse
implication: if a `PSPACE`-complete function family `F` has `a.e.` polynomial-size
`(1/2 + 1/poly)`-approximating `B2Circuit`s along the Bertrand prime scale `os17PrimeScale k n`
(i.e. `¬ IsOS17AvgCaseHardAt F k c n` for all `n ≥ n₀`), then every `DTIME(O(n^c))`-checkable
property `Q` has a polynomial-time (`a.e.`) zero-error randomized bit-oracle
(`ZeroErrorRandBitOracle (lexFirstBit Q)`). -/
def UniformPSPACECollapseBridge (F : (m : Nat) → (Fin m → Bool) → Bool) (k c : Nat) : Prop :=
  (∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → ¬ IsOS17AvgCaseHardAt F k c n) →
    ∀ Q : StringProp, IsDTimeCheckable c Q → IsInvPolyDense Q c →
      ∃ B : ZeroErrorRandBitOracle (lexFirstBit Q), IsPolyBound B.timeBound

end SubexpSearchAndWinWin

end PNP.OS17PSPACEWinWinAndNWGeneratorCore
