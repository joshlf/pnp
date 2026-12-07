/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Fortnow87EntropyCollisionBoundCore

/-!
# Fortnow (1987) `PZK ⊆ co-AM` (1-Round Public-Coin Case), `PH` Collapse, and Sharpness

This module assembles the complexity-theoretic consequences of Lance Fortnow, *"The complexity of
perfect zero-knowledge"* (*STOC '87*, pp. 204–209, `doi:10.1145/28395.28418`), on top of the
finite-coin protocol model of `PNP.Fortnow87PZKSimulatorCore` and the simulator-derived prover and
collision/entropy gap lemmas of `PNP.Fortnow87EntropyCollisionBoundCore`:

1. **`AM` Calculus (`Section 1`):**
   - `am_exists_promise` / `am_exists_closure`: existential witness absorption (`∃ · AM ⊆ AM`) via
     the certified parallel amplification `am_amplify_promise`.
   - `am_of_three_protocols`: three-way union of promise `AM` verifiers.
2. **Word-Level 1-Round Views and Certified Simulator Tests (`Section 2`):**
   - `decodeView_eq_some_imp`: every successfully decoded view word is the canonical `encodeView`.
   - `consWord`, `accWord`, `labelWord`: `CorePolyTimeFn`-certified word tests deciding whether a raw
     simulator output is a verifier-consistent (accepting) 1-round view and extracting its coin
     tape, with exact characterizations against `simConsistent` and `accSet`.
3. **Set Lower-Bound Protocol and Flagship Theorem 1 (`Section 3`):**
   - `set_lower_bound_am`: the Goldwasser–Sipser public-coin set lower-bound protocol over
     Carter–Wegman affine hashing, with acceptance probability between `|T| / (2^ℓ + |T|)` and
     `|T| / 2^ℓ` for every `PClass` set family `T`.
   - `card_accSet_ge_on_yes`, `am_three_sample_nonaccepting`, `am_collision_lower_bound`: the
     abort/reject sampling test and the collision-set lower-bound test on the simulator.
   - **Flagship Theorem 1 (`fortnow87_pzk_subset_coAM_publicCoin`)**: every language with a 1-round
     public-coin honest-verifier Perfect Zero-Knowledge proof (`InPublicCoinPZK`: completeness
     `≥ 2/3`, soundness error `≤ 2^(-13)`, simulator abort `≤ 1/2`) lies in `co-AM`.
   - `inPublicCoinPZK_subset_inAM` and `fortnow87_pzk_subset_am_inter_coAM_publicCoin`: the
     protocol itself is an Arthur–Merlin proof, so the class lies in `AM ∩ co-AM` (and in
     `Σ_2^P ∩ Π_2^P` by `fortnow87_pzk_subset_sigma2_inter_pi2_publicCoin`).
   - `fortnow87_pzk_entropy_difference_gap`: for *general* `k`-round honest-verifier `PZK` protocols
     with soundness error `≤ 2^(-36)`, the Fortnow / Aiello–Håstad entropy-difference dichotomy
     (`H(samplerX) = H(samplerY)` on YES-instances versus a detectable defect or a `≥ 4`-bit gap on
     NO-instances).
4. **`co-AM ⊆ Σ_2^P` and `PH = Σ_2^P = Π_2^P` (`Section 4`):**
   - Lautemann shift-covering (`fortnow87_coAM_subset_sigma2`, `fortnow87_am_subset_pi2`) via
     `xorFin` and `am_amplify_promise`.
   - Boppana–Håstad–Zachos collapse `fortnow87_np_in_coAM_implies_ph_collapse`
     (`NP ⊆ co-AM → PH = Σ_2^P = Π_2^P`) and **Flagship Theorem 2**
     (`fortnow87_np_in_pzk_implies_ph_collapse`,
     `fortnow87_np_complete_in_pzk_implies_ph_collapse`): if `NP` (or one `NP`-complete language)
     has 1-round public-coin `PZK` proofs, then `PH = Σ_2^P = Π_2^P`.
5. **Sharpness and Kernel-Checked `decide` Witnesses (`Section 5`):**
   - Zero-knowledge necessity (`non_zk_witness_revealing_sharpness`): the witness-sending proof for
     an `NP` language can be simulated only if the language is in `BPP`.
   - Soundness necessity (`soundness_one_pzk_trivial_sharpness`) and non-vacuity
     (`pClass_subset_inPublicCoinPZK`) via `trivial_publicCoin_protocol`.
   - Concrete kernel-checked Carter–Wegman tables and a 2-coin `(P, V, S)` instance exhibiting the
     exact `4` versus `16` collision jump.

## Scope

Flagship Theorem 1 is mechanized for 1-round (2-message) *public-coin* honest-verifier protocols
with soundness error at most `2^(-13)`; no soundness amplification is performed inside this class.
The `AM` protocol for the complement uses only set *lower*-bound protocols, which suffice because
the simulated verifier message is the coin tape itself. For private-coin or multi-round protocols
Fortnow's argument additionally needs set *upper*-bound protocols (hidden-sample hashing followed by
the Goldwasser–Sipser `IP ⊆ AM` transformation); that step is not mechanized here, and for general
`k`-round protocols this module stops at the entropy-difference dichotomy.
-/

set_option autoImplicit false

namespace PNP.Fortnow87PZKInCoAMAndCollapseTheorem

open PNP.HeytingRefutationLattice (pairWord fstWord sndWord isPairWord pairWord_length
  fstWord_pairWord sndWord_pairWord isPairWord_pairWord pairWord_inj)
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn core_id core_const core_consBit_of core_tailW_of
  core_isNil core_isNil_of core_fst core_snd core_fst_of core_snd_of core_comp core_pair
  core_append core_eq core_iteBool)
open PNP.OgiwaraWatanabePeqNPTheorem (unaryWord unaryWord_length unaryWord_inj core_loopN_bounded
  dropUnaryW dropUnaryW_eq core_dropUnaryW takeUnaryW takeUnaryW_eq core_takeUnaryW
  unaryLeW unaryLeW_eq core_unaryLeW halfUnaryW core_halfUnaryW)
open PNP.Fortnow87PZKSimulatorCore
open PNP.Fortnow87EntropyCollisionBoundCore

/-! ## Section 1: `AM` Existential Absorption and Three-Way Union -/

/-- **Promise `AM` Existential Witness Absorption (`am_exists_promise`):**
Given a promise `AM` verifier `(r, m, V)` on `pairWord x y` (`|y| = m_y(|x|)`), returns an `AM`
verifier `(r', m', V')` on `x` achieving `≥ 2/3` whenever some `y` hits `≥ 2/3`, and `≤ 1/3`
whenever every `y` stays `≤ 1/3`. -/
theorem am_exists_promise (m_y r m : PolyExpr) {V : Lang} (hV : PClass V) :
    ∃ (r' m' : PolyExpr) (V' : Lang), PClass V' ∧
      ∀ x : Word,
        let R : Word → Word → Bool := fun u c =>
          decide (∃ i : Fin (2 ^ m.eval u.length),
            V (pairWord (pairWord u c) (wordOfFin (m.eval u.length) i)) = true)
        let R' : Word → Word → Bool := fun u c =>
          decide (∃ i : Fin (2 ^ m'.eval u.length),
            V' (pairWord (pairWord u c) (wordOfFin (m'.eval u.length) i)) = true)
        ((∃ y : Word, y.length = m_y.eval x.length ∧
            (2 : ℚ) / 3 ≤ acceptFrac R (pairWord x y) (r.eval (pairWord x y).length)) →
          (2 : ℚ) / 3 ≤ acceptFrac R' x (r'.eval x.length)) ∧
        ((∀ y : Word, y.length = m_y.eval x.length →
            acceptFrac R (pairWord x y) (r.eval (pairWord x y).length) ≤ (1 : ℚ) / 3) →
          acceptFrac R' x (r'.eval x.length) ≤ (1 : ℚ) / 3) := by
  rcases am_amplify_promise r m hV (.add m_y (.const 2)) with ⟨rA, mA, VA, hVA, _, hAspec⟩
  let pLen : PolyExpr := PolyExpr.pairLen m_y
  let r' : PolyExpr := rA.comp pLen
  let m' : PolyExpr := .add m_y (mA.comp pLen)
  let V' : Lang := fun u =>
    let x := fstWord (fstWord u)
    let c := sndWord (fstWord u)
    let w := sndWord u
    let y := sliceChunk w 0 (m_y.eval x.length)
    let wA := sliceChunk w (m_y.eval x.length) (mA.eval (pairWord x y).length)
    VA (pairWord (pairWord (pairWord x y) c) wA)
  have hV' : PClass V' := by
    have hx := core_fst_of core_fst
    have hc := core_snd_of core_fst
    have hw := core_snd
    have hmy := core_comp (core_polyExpr_unary m_y) hx
    have hy : CorePolyTimeFn (fun u => sliceChunk (sndWord u) 0 (m_y.eval (fstWord (fstWord u)).length)) :=
      (core_sliceChunk hw (core_const []) hmy).of_eq fun u => by simp [unaryWord_length]
    have hxy := core_pair hx hy
    have hmA := core_comp (core_polyExpr_unary mA) hxy
    have hwA : CorePolyTimeFn (fun u =>
        sliceChunk (sndWord u) (m_y.eval (fstWord (fstWord u)).length)
          (mA.eval (pairWord (fstWord (fstWord u))
            (sliceChunk (sndWord u) 0 (m_y.eval (fstWord (fstWord u)).length))).length)) :=
      (core_sliceChunk hw hmy hmA).of_eq fun u => by simp [unaryWord_length]
    exact (core_comp hVA (core_pair (core_pair hxy hc) hwA)).of_eq fun u => rfl
  refine ⟨r', m', V', hV', fun x => ?_⟩
  let R' : Word → Word → Bool := fun u c =>
    decide (∃ i : Fin (2 ^ m'.eval u.length),
      V' (pairWord (pairWord u c) (wordOfFin (m'.eval u.length) i)) = true)
  let RA : Word → Word → Bool := fun u c =>
    decide (∃ i : Fin (2 ^ mA.eval u.length),
      VA (pairWord (pairWord u c) (wordOfFin (mA.eval u.length) i)) = true)
  have hpairLen : ∀ y : Word, y.length = m_y.eval x.length →
      (pairWord x y).length = pLen.eval x.length := fun y hy => by
    simp [pLen, PolyExpr.eval_pairLen, pairWord_length, hy]
  have hR'_iff : ∀ c : Word, R' x c = true ↔
      ∃ j : Fin (2 ^ m_y.eval x.length), RA (pairWord x (wordOfFin (m_y.eval x.length) j)) c = true := by
    intro c
    simp only [R', RA, decide_eq_true_eq, V', fstWord_pairWord, sndWord_pairWord]
    constructor
    · rintro ⟨wIdx, hw⟩
      have hm_eq : m'.eval x.length = m_y.eval x.length + (mA.comp pLen).eval x.length := by
        simp [m', PolyExpr.eval]
      let u0 : Fin (2 ^ (m_y.eval x.length + (mA.comp pLen).eval x.length)) :=
        finCongr (by rw [hm_eq]) wIdx
      let p := splitFin (m_y.eval x.length) ((mA.comp pLen).eval x.length) u0
      have hjoin : wordOfFin (m'.eval x.length) wIdx =
          wordOfFin (m_y.eval x.length) p.1 ++ wordOfFin ((mA.comp pLen).eval x.length) p.2 := by
        have h1 := wordOfFin_finCongr hm_eq wIdx
        rw [← h1]
        change wordOfFin (m_y.eval x.length + (mA.comp pLen).eval x.length) u0 = _
        rw [← joinFin_splitFin _ _ u0, wordOfFin_joinFin]
      have hy_eq : sliceChunk (wordOfFin (m'.eval x.length) wIdx) 0 (m_y.eval x.length) =
          wordOfFin (m_y.eval x.length) p.1 := by
        simp [sliceChunk, hjoin, List.take_left' (wordOfFin_length _ p.1)]
      have hplen : (pairWord x (wordOfFin (m_y.eval x.length) p.1)).length = pLen.eval x.length :=
        hpairLen _ (wordOfFin_length _ p.1)
      have hmA_eq : (mA.comp pLen).eval x.length =
          mA.eval (pairWord x (wordOfFin (m_y.eval x.length) p.1)).length := by
        rw [hplen, PolyExpr.eval_comp]
      have hwA_eq : sliceChunk (wordOfFin (m'.eval x.length) wIdx) (m_y.eval x.length)
          (mA.eval (pairWord x (wordOfFin (m_y.eval x.length) p.1)).length) =
          wordOfFin (mA.eval (pairWord x (wordOfFin (m_y.eval x.length) p.1)).length)
            (finCongr (congrArg (2 ^ ·) hmA_eq) p.2) := by
        simp only [sliceChunk, hjoin, List.drop_left' (wordOfFin_length _ p.1)]
        have htake : (wordOfFin ((mA.comp pLen).eval x.length) p.2).length ≤
            mA.eval (pairWord x (wordOfFin (m_y.eval x.length) p.1)).length := by
          rw [wordOfFin_length]; exact le_of_eq hmA_eq
        rw [List.take_of_length_le htake]
        exact (wordOfFin_finCongr hmA_eq p.2).symm
      rw [hy_eq, hwA_eq] at hw
      exact ⟨p.1, finCongr (congrArg (2 ^ ·) hmA_eq) p.2, hw⟩
    · rintro ⟨j, iA, hVAi⟩
      have hplen : (pairWord x (wordOfFin (m_y.eval x.length) j)).length = pLen.eval x.length :=
        hpairLen _ (wordOfFin_length _ j)
      have hmA_eq : mA.eval (pairWord x (wordOfFin (m_y.eval x.length) j)).length =
          (mA.comp pLen).eval x.length := by rw [hplen, PolyExpr.eval_comp]
      have hm_eq : m_y.eval x.length + (mA.comp pLen).eval x.length = m'.eval x.length := by
        simp [m', PolyExpr.eval]
      let iA' : Fin (2 ^ (mA.comp pLen).eval x.length) := finCongr (by rw [hmA_eq]) iA
      let wIdx : Fin (2 ^ m'.eval x.length) :=
        finCongr (by rw [hm_eq]) (joinFin (m_y.eval x.length) ((mA.comp pLen).eval x.length) (j, iA'))
      have hjoin : wordOfFin (m'.eval x.length) wIdx =
          wordOfFin (m_y.eval x.length) j ++ wordOfFin ((mA.comp pLen).eval x.length) iA' := by
        have h1 := wordOfFin_finCongr hm_eq
          (joinFin (m_y.eval x.length) ((mA.comp pLen).eval x.length) (j, iA'))
        rw [h1, wordOfFin_joinFin]
      have hy_eq : sliceChunk (wordOfFin (m'.eval x.length) wIdx) 0 (m_y.eval x.length) =
          wordOfFin (m_y.eval x.length) j := by
        simp [sliceChunk, hjoin, List.take_left' (wordOfFin_length _ j)]
      have hwA_eq : sliceChunk (wordOfFin (m'.eval x.length) wIdx) (m_y.eval x.length)
          (mA.eval (pairWord x (wordOfFin (m_y.eval x.length) j)).length) =
          wordOfFin (mA.eval (pairWord x (wordOfFin (m_y.eval x.length) j)).length) iA := by
        simp only [sliceChunk, hjoin, List.drop_left' (wordOfFin_length _ j), hmA_eq]
        rw [List.take_of_length_le (le_of_eq (wordOfFin_length _ iA'))]
        exact wordOfFin_finCongr hmA_eq iA
      refine ⟨wIdx, ?_⟩
      rw [hy_eq, hwA_eq]
      exact hVAi
  constructor
  · rintro ⟨y, hyLen, hBy⟩
    let j : Fin (2 ^ m_y.eval x.length) := finOfWord (m_y.eval x.length) y hyLen
    have hjw : wordOfFin (m_y.eval x.length) j = y := wordOfFin_finOfWord _ y hyLen
    have hxyLen : (pairWord x y).length = pLen.eval x.length := hpairLen y hyLen
    have hrEq : r'.eval x.length = rA.eval (pairWord x y).length := by
      simp [r', PolyExpr.eval_comp, hxyLen]
    have hA := (hAspec (pairWord x y)).1 hBy
    have hmono : acceptFrac RA (pairWord x y) (r'.eval x.length) ≤
        acceptFrac R' x (r'.eval x.length) := by
      apply acceptFrac_mono
      intro c _ hc
      exact (hR'_iff c).mpr ⟨j, by rw [hjw]; exact hc⟩
    rw [← hrEq] at hA
    have hpow_ge : (3 : ℚ) ≤ (2 ^ (m_y.eval (pairWord x y).length + 2 + 1) : ℚ) := by
      have h1 : 8 ≤ 2 ^ (m_y.eval (pairWord x y).length + 2 + 1) := by
        calc
          8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (m_y.eval (pairWord x y).length + 2 + 1) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : (8 : ℚ) ≤ (2 ^ (m_y.eval (pairWord x y).length + 2 + 1) : ℚ) := by exact_mod_cast h1
      linarith
    have hdiv : (1 : ℚ) / (2 ^ (m_y.eval (pairWord x y).length + 2 + 1) : ℚ) ≤ (1 : ℚ) / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hA' : 1 - (1 : ℚ) / (2 ^ (m_y.eval (pairWord x y).length + 2 + 1) : ℚ) ≤
        acceptFrac RA (pairWord x y) (r'.eval x.length) := by
      simpa [PolyExpr.eval] using hA
    linarith
  · intro hnoAll
    have hub := acceptFrac_union_bound (r := r'.eval x.length)
      (P := fun j : Fin (2 ^ m_y.eval x.length) =>
        fun c => RA (pairWord x (wordOfFin (m_y.eval x.length) j)) c) x
    have hR'_eq : acceptFrac R' x (r'.eval x.length) =
        acceptFrac (fun _ c => decide (∃ j : Fin (2 ^ m_y.eval x.length),
          RA (pairWord x (wordOfFin (m_y.eval x.length) j)) c = true)) x (r'.eval x.length) := by
      simp only [acceptFrac]
      congr 1
      exact_mod_cast congrArg Finset.card (by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
        exact hR'_iff (wordOfFin (r'.eval x.length) c) :
        Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
          R' x (wordOfFin (r'.eval x.length) c) = true) = _)
    rw [hR'_eq]
    have hsum_le : ∑ j : Fin (2 ^ m_y.eval x.length),
        acceptFrac (fun _ c => RA (pairWord x (wordOfFin (m_y.eval x.length) j)) c) x
          (r'.eval x.length) ≤ (1 : ℚ) / 3 := by
      have hterm : ∀ j : Fin (2 ^ m_y.eval x.length),
          acceptFrac (fun _ c => RA (pairWord x (wordOfFin (m_y.eval x.length) j)) c) x
            (r'.eval x.length) ≤ (1 : ℚ) / (2 ^ (m_y.eval x.length + 3) : ℚ) := by
        intro j
        let y := wordOfFin (m_y.eval x.length) j
        have hyLen : y.length = m_y.eval x.length := wordOfFin_length _ j
        have hxyLen : (pairWord x y).length = pLen.eval x.length := hpairLen y hyLen
        have hrEq : r'.eval x.length = rA.eval (pairWord x y).length := by
          simp [r', PolyExpr.eval_comp, hxyLen]
        have hA := (hAspec (pairWord x y)).2 (hnoAll y hyLen)
        rw [← hrEq] at hA
        have hlen_ge : x.length ≤ (pairWord x y).length := by rw [pairWord_length]; omega
        have hmono_m : m_y.eval x.length + 3 ≤ m_y.eval (pairWord x y).length + 2 + 1 := by
          have := m_y.eval_mono hlen_ge; omega
        have hpow_le : (2 ^ (m_y.eval x.length + 3) : ℚ) ≤
            (2 ^ (m_y.eval (pairWord x y).length + 2 + 1) : ℚ) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) hmono_m
        have hdiv : (1 : ℚ) / (2 ^ (m_y.eval (pairWord x y).length + 2 + 1) : ℚ) ≤
            (1 : ℚ) / (2 ^ (m_y.eval x.length + 3) : ℚ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        have hA' : acceptFrac (fun _ c => RA (pairWord x y) c) x (r'.eval x.length) ≤
            (1 : ℚ) / (2 ^ (m_y.eval (pairWord x y).length + 2 + 1) : ℚ) := by
          exact hA
        exact le_trans hA' hdiv
      calc
        ∑ j : Fin (2 ^ m_y.eval x.length),
            acceptFrac (fun _ c => RA (pairWord x (wordOfFin (m_y.eval x.length) j)) c) x
              (r'.eval x.length)
            ≤ ∑ _j : Fin (2 ^ m_y.eval x.length),
                (1 : ℚ) / (2 ^ (m_y.eval x.length + 3) : ℚ) := Finset.sum_le_sum fun j _ => hterm j
        _ = (2 ^ m_y.eval x.length : ℚ) / (2 ^ (m_y.eval x.length + 3) : ℚ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
              push_cast; rfl
        _ = (1 : ℚ) / 8 := by
              rw [pow_add]; field_simp [(by positivity : (2 ^ m_y.eval x.length : ℚ) ≠ 0)]; norm_num
        _ ≤ (1 : ℚ) / 3 := by norm_num
    exact le_trans hub hsum_le

/-- **`AM` Existential Witness Absorption (`∃ · AM ⊆ AM`):**
If `B ∈ InAM` and `L(x) ↔ ∃ y, |y| = m_y(|x|) ∧ B(pairWord x y) = true`, then `L ∈ InAM`. -/
theorem am_exists_closure {L B : Lang} {m_y : PolyExpr} (hB : InAM B)
    (hL : ∀ x : Word, L x = true ↔ ∃ y : Word, y.length = m_y.eval x.length ∧ B (pairWord x y) = true) :
    InAM L := by
  rcases hB with ⟨r, m, V, hV, hspec⟩
  rcases am_exists_promise m_y r m hV with ⟨r', m', V', hV', hpspec⟩
  refine ⟨r', m', V', hV', fun x => ⟨fun ht => ?_, fun hf => ?_⟩⟩
  · rcases (hL x).mp ht with ⟨y, hyLen, hBy⟩
    exact (hpspec x).1 ⟨y, hyLen, (hspec (pairWord x y)).1 hBy⟩
  · refine (hpspec x).2 fun y hyLen => (hspec (pairWord x y)).2 ?_
    cases hb : B (pairWord x y) with
    | false => rfl
    | true =>
        have ht := (hL x).mpr ⟨y, hyLen, hb⟩
        rw [ht] at hf; cases hf

/-- **`AM` Three-Way Union (`am_of_three_protocols`):**
If `L x = true` implies at least one of three `AM` verifiers accepts with probability `≥ 7/8`,
and `L x = false` implies all three accept with probability `≤ 1/12`, then `L ∈ InAM`. -/
theorem am_of_three_protocols {L : Lang}
    {r₁ m₁ r₂ m₂ r₃ m₃ : PolyExpr} {V₁ V₂ V₃ : Lang}
    (hV₁ : PClass V₁) (hV₂ : PClass V₂) (hV₃ : PClass V₃)
    (hspec : ∀ x : Word,
      let R₁ : Word → Word → Bool := fun u c =>
        decide (∃ i : Fin (2 ^ m₁.eval u.length),
          V₁ (pairWord (pairWord u c) (wordOfFin (m₁.eval u.length) i)) = true)
      let R₂ : Word → Word → Bool := fun u c =>
        decide (∃ i : Fin (2 ^ m₂.eval u.length),
          V₂ (pairWord (pairWord u c) (wordOfFin (m₂.eval u.length) i)) = true)
      let R₃ : Word → Word → Bool := fun u c =>
        decide (∃ i : Fin (2 ^ m₃.eval u.length),
          V₃ (pairWord (pairWord u c) (wordOfFin (m₃.eval u.length) i)) = true)
      (L x = true →
        (7 : ℚ) / 8 ≤ acceptFrac R₁ x (r₁.eval x.length) ∨
        (7 : ℚ) / 8 ≤ acceptFrac R₂ x (r₂.eval x.length) ∨
        (7 : ℚ) / 8 ≤ acceptFrac R₃ x (r₃.eval x.length)) ∧
      (L x = false →
        acceptFrac R₁ x (r₁.eval x.length) ≤ (1 : ℚ) / 12 ∧
        acceptFrac R₂ x (r₂.eval x.length) ≤ (1 : ℚ) / 12 ∧
        acceptFrac R₃ x (r₃.eval x.length) ≤ (1 : ℚ) / 12)) :
    InAM L := by
  let r' : PolyExpr := .add r₁ (.add r₂ r₃)
  let m' : PolyExpr := .add m₁ (.add m₂ m₃)
  let V' : Lang := fun u =>
    let x := fstWord (fstWord u)
    let c := sndWord (fstWord u)
    let w := sndWord u
    let c₁ := sliceChunk c 0 (r₁.eval x.length)
    let c₂ := sliceChunk c (r₁.eval x.length) (r₂.eval x.length)
    let c₃ := sliceChunk c (r₁.eval x.length + r₂.eval x.length) (r₃.eval x.length)
    let w₁ := sliceChunk w 0 (m₁.eval x.length)
    let w₂ := sliceChunk w (m₁.eval x.length) (m₂.eval x.length)
    let w₃ := sliceChunk w (m₁.eval x.length + m₂.eval x.length) (m₃.eval x.length)
    V₁ (pairWord (pairWord x c₁) w₁) || V₂ (pairWord (pairWord x c₂) w₂) ||
      V₃ (pairWord (pairWord x c₃) w₃)
  have hV' : PClass V' := by
    have hx := core_fst_of core_fst
    have hc := core_snd_of core_fst
    have hw := core_snd
    have hr1 := core_comp (core_polyExpr_unary r₁) hx
    have hr2 := core_comp (core_polyExpr_unary r₂) hx
    have hr3 := core_comp (core_polyExpr_unary r₃) hx
    have hr12 := core_comp (core_polyExpr_unary (.add r₁ r₂)) hx
    have hm1 := core_comp (core_polyExpr_unary m₁) hx
    have hm2 := core_comp (core_polyExpr_unary m₂) hx
    have hm3 := core_comp (core_polyExpr_unary m₃) hx
    have hm12 := core_comp (core_polyExpr_unary (.add m₁ m₂)) hx
    have hc1 : CorePolyTimeFn (fun u =>
        sliceChunk (sndWord (fstWord u)) 0 (r₁.eval (fstWord (fstWord u)).length)) :=
      (core_sliceChunk hc (core_const []) hr1).of_eq fun u => by simp [unaryWord_length]
    have hc2 : CorePolyTimeFn (fun u =>
        sliceChunk (sndWord (fstWord u)) (r₁.eval (fstWord (fstWord u)).length)
          (r₂.eval (fstWord (fstWord u)).length)) :=
      (core_sliceChunk hc hr1 hr2).of_eq fun u => by simp [unaryWord_length]
    have hc3 : CorePolyTimeFn (fun u =>
        sliceChunk (sndWord (fstWord u))
          (r₁.eval (fstWord (fstWord u)).length + r₂.eval (fstWord (fstWord u)).length)
          (r₃.eval (fstWord (fstWord u)).length)) :=
      (core_sliceChunk hc hr12 hr3).of_eq fun u => by simp [PolyExpr.eval, unaryWord_length]
    have hw1 : CorePolyTimeFn (fun u =>
        sliceChunk (sndWord u) 0 (m₁.eval (fstWord (fstWord u)).length)) :=
      (core_sliceChunk hw (core_const []) hm1).of_eq fun u => by simp [unaryWord_length]
    have hw2 : CorePolyTimeFn (fun u =>
        sliceChunk (sndWord u) (m₁.eval (fstWord (fstWord u)).length)
          (m₂.eval (fstWord (fstWord u)).length)) :=
      (core_sliceChunk hw hm1 hm2).of_eq fun u => by simp [unaryWord_length]
    have hw3 : CorePolyTimeFn (fun u =>
        sliceChunk (sndWord u)
          (m₁.eval (fstWord (fstWord u)).length + m₂.eval (fstWord (fstWord u)).length)
          (m₃.eval (fstWord (fstWord u)).length)) :=
      (core_sliceChunk hw hm12 hm3).of_eq fun u => by simp [PolyExpr.eval, unaryWord_length]
    have hb1 := core_comp hV₁ (core_pair (core_pair hx hc1) hw1)
    have hb2 := core_comp hV₂ (core_pair (core_pair hx hc2) hw2)
    have hb3 := core_comp hV₃ (core_pair (core_pair hx hc3) hw3)
    exact (core_orBool (core_orBool hb1 hb2) hb3).of_eq fun u => rfl
  refine ⟨r', m', V', hV', fun x => ?_⟩
  let a₁ := r₁.eval x.length
  let a₂ := r₂.eval x.length
  let a₃ := r₃.eval x.length
  let b₁ := m₁.eval x.length
  let b₂ := m₂.eval x.length
  let b₃ := m₃.eval x.length
  let R₁ : Word → Word → Bool := fun u c =>
    decide (∃ i : Fin (2 ^ m₁.eval u.length),
      V₁ (pairWord (pairWord u c) (wordOfFin (m₁.eval u.length) i)) = true)
  let R₂ : Word → Word → Bool := fun u c =>
    decide (∃ i : Fin (2 ^ m₂.eval u.length),
      V₂ (pairWord (pairWord u c) (wordOfFin (m₂.eval u.length) i)) = true)
  let R₃ : Word → Word → Bool := fun u c =>
    decide (∃ i : Fin (2 ^ m₃.eval u.length),
      V₃ (pairWord (pairWord u c) (wordOfFin (m₃.eval u.length) i)) = true)
  let R' : Word → Word → Bool := fun u c =>
    decide (∃ i : Fin (2 ^ m'.eval u.length),
      V' (pairWord (pairWord u c) (wordOfFin (m'.eval u.length) i)) = true)
  -- Product equivalence decomposing `Fin (2 ^ (a₁ + (a₂ + a₃)))` into `(c₁, c₂, c₃)`.
  let eC : Fin (2 ^ r'.eval x.length) ≃ Fin (2 ^ a₁) × Fin (2 ^ a₂) × Fin (2 ^ a₃) :=
    ((joinEquiv a₁ (a₂ + a₃)).symm).trans
      ((Equiv.refl _).prodCongr (joinEquiv a₂ a₃).symm)
  let eW : Fin (2 ^ m'.eval x.length) ≃ Fin (2 ^ b₁) × Fin (2 ^ b₂) × Fin (2 ^ b₃) :=
    ((joinEquiv b₁ (b₂ + b₃)).symm).trans
      ((Equiv.refl _).prodCongr (joinEquiv b₂ b₃).symm)
  have hC_slices : ∀ c : Fin (2 ^ r'.eval x.length),
      sliceChunk (wordOfFin (r'.eval x.length) c) 0 a₁ = wordOfFin a₁ (eC c).1 ∧
      sliceChunk (wordOfFin (r'.eval x.length) c) a₁ a₂ = wordOfFin a₂ (eC c).2.1 ∧
      sliceChunk (wordOfFin (r'.eval x.length) c) (a₁ + a₂) a₃ = wordOfFin a₃ (eC c).2.2 := by
    intro c
    have hw : wordOfFin (r'.eval x.length) c =
        wordOfFin a₁ (eC c).1 ++ wordOfFin a₂ (eC c).2.1 ++ wordOfFin a₃ (eC c).2.2 := by
      let p1 := splitFin a₁ (a₂ + a₃) c
      let p2 := splitFin a₂ a₃ p1.2
      have he1 : (eC c).1 = p1.1 := rfl
      have he2 : (eC c).2.1 = p2.1 := rfl
      have he3 : (eC c).2.2 = p2.2 := rfl
      rw [he1, he2, he3]
      have h1 : wordOfFin (a₁ + (a₂ + a₃)) c = wordOfFin a₁ p1.1 ++ wordOfFin (a₂ + a₃) p1.2 := by
        rw [← joinFin_splitFin a₁ (a₂ + a₃) c, wordOfFin_joinFin]
      have h2 : wordOfFin (a₂ + a₃) p1.2 = wordOfFin a₂ p2.1 ++ wordOfFin a₃ p2.2 := by
        rw [← joinFin_splitFin a₂ a₃ p1.2, wordOfFin_joinFin]
      change wordOfFin (a₁ + (a₂ + a₃)) c = _
      rw [h1, h2, List.append_assoc]
    refine ⟨?_, ?_, ?_⟩
    · simp [sliceChunk, hw, List.append_assoc, List.take_left' (wordOfFin_length a₁ (eC c).1)]
    · simp [sliceChunk, hw, List.append_assoc, List.drop_left' (wordOfFin_length a₁ (eC c).1),
        List.take_left' (wordOfFin_length a₂ (eC c).2.1)]
    · simp only [sliceChunk, hw]
      rw [List.drop_left' (by simp [wordOfFin_length]),
        List.take_of_length_le (le_of_eq (wordOfFin_length _ _))]
  have hW_slices : ∀ w : Fin (2 ^ m'.eval x.length),
      sliceChunk (wordOfFin (m'.eval x.length) w) 0 b₁ = wordOfFin b₁ (eW w).1 ∧
      sliceChunk (wordOfFin (m'.eval x.length) w) b₁ b₂ = wordOfFin b₂ (eW w).2.1 ∧
      sliceChunk (wordOfFin (m'.eval x.length) w) (b₁ + b₂) b₃ = wordOfFin b₃ (eW w).2.2 := by
    intro w
    have hw : wordOfFin (m'.eval x.length) w =
        wordOfFin b₁ (eW w).1 ++ wordOfFin b₂ (eW w).2.1 ++ wordOfFin b₃ (eW w).2.2 := by
      let p1 := splitFin b₁ (b₂ + b₃) w
      let p2 := splitFin b₂ b₃ p1.2
      have he1 : (eW w).1 = p1.1 := rfl
      have he2 : (eW w).2.1 = p2.1 := rfl
      have he3 : (eW w).2.2 = p2.2 := rfl
      rw [he1, he2, he3]
      have h1 : wordOfFin (b₁ + (b₂ + b₃)) w = wordOfFin b₁ p1.1 ++ wordOfFin (b₂ + b₃) p1.2 := by
        rw [← joinFin_splitFin b₁ (b₂ + b₃) w, wordOfFin_joinFin]
      have h2 : wordOfFin (b₂ + b₃) p1.2 = wordOfFin b₂ p2.1 ++ wordOfFin b₃ p2.2 := by
        rw [← joinFin_splitFin b₂ b₃ p1.2, wordOfFin_joinFin]
      change wordOfFin (b₁ + (b₂ + b₃)) w = _
      rw [h1, h2, List.append_assoc]
    refine ⟨?_, ?_, ?_⟩
    · simp [sliceChunk, hw, List.append_assoc, List.take_left' (wordOfFin_length b₁ (eW w).1)]
    · simp [sliceChunk, hw, List.append_assoc, List.drop_left' (wordOfFin_length b₁ (eW w).1),
        List.take_left' (wordOfFin_length b₂ (eW w).2.1)]
    · simp only [sliceChunk, hw]
      rw [List.drop_left' (by simp [wordOfFin_length]),
        List.take_of_length_le (le_of_eq (wordOfFin_length _ _))]
  have hR'_iff : ∀ c : Fin (2 ^ r'.eval x.length),
      R' x (wordOfFin (r'.eval x.length) c) = true ↔
        R₁ x (wordOfFin a₁ (eC c).1) = true ∨
        R₂ x (wordOfFin a₂ (eC c).2.1) = true ∨
        R₃ x (wordOfFin a₃ (eC c).2.2) = true := by
    intro c
    rcases hC_slices c with ⟨hc1, hc2, hc3⟩
    simp only [R', R₁, R₂, R₃, decide_eq_true_eq, V', fstWord_pairWord, sndWord_pairWord,
      Bool.or_eq_true]
    constructor
    · rintro ⟨w, hw⟩
      rcases hW_slices w with ⟨hw1, hw2, hw3⟩
      rw [hc1, hc2, hc3, hw1, hw2, hw3] at hw
      rcases hw with (h1 | h2) | h3
      · exact Or.inl ⟨(eW w).1, h1⟩
      · exact Or.inr (Or.inl ⟨(eW w).2.1, h2⟩)
      · exact Or.inr (Or.inr ⟨(eW w).2.2, h3⟩)
    · intro h
      rcases h with ⟨i1, h1⟩ | ⟨i2, h2⟩ | ⟨i3, h3⟩
      · let w := eW.symm (i1, ⟨0, Nat.two_pow_pos b₂⟩, ⟨0, Nat.two_pow_pos b₃⟩)
        refine ⟨w, ?_⟩
        rcases hW_slices w with ⟨hw1, hw2, hw3⟩
        simp only [w, Equiv.apply_symm_apply] at hw1
        rw [hc1, hw1]; exact Or.inl (Or.inl h1)
      · let w := eW.symm (⟨0, Nat.two_pow_pos b₁⟩, i2, ⟨0, Nat.two_pow_pos b₃⟩)
        refine ⟨w, ?_⟩
        rcases hW_slices w with ⟨hw1, hw2, hw3⟩
        simp only [w, Equiv.apply_symm_apply] at hw2
        rw [hc2, hw2]; exact Or.inl (Or.inr h2)
      · let w := eW.symm (⟨0, Nat.two_pow_pos b₁⟩, ⟨0, Nat.two_pow_pos b₂⟩, i3)
        refine ⟨w, ?_⟩
        rcases hW_slices w with ⟨hw1, hw2, hw3⟩
        simp only [w, Equiv.apply_symm_apply] at hw3
        rw [hc3, hw3]; exact Or.inr h3
  -- Marginal fractions of the 3 coordinates equal `acceptFrac R₁`, `acceptFrac R₂`, `acceptFrac R₃`.
  have hmarg1 : ((Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
      R₁ x (wordOfFin a₁ (eC c).1) = true)).card : ℚ) / (2 ^ r'.eval x.length : ℚ) =
      acceptFrac R₁ x a₁ := by
    have himg : (Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
        R₁ x (wordOfFin a₁ (eC c).1) = true)).image eC =
        (Finset.univ.filter (fun c₁ : Fin (2 ^ a₁) => R₁ x (wordOfFin a₁ c₁) = true)) ×ˢ
          (Finset.univ : Finset (Fin (2 ^ a₂) × Fin (2 ^ a₃))) := by
      ext p; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, and_true]
      exact ⟨fun ⟨c, hc, hce⟩ => hce ▸ hc, fun hp => ⟨eC.symm p, by simpa using hp, eC.apply_symm_apply p⟩⟩
    have hc : (Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
        R₁ x (wordOfFin a₁ (eC c).1) = true)).card =
        (Finset.univ.filter (fun c₁ : Fin (2 ^ a₁) => R₁ x (wordOfFin a₁ c₁) = true)).card *
          (2 ^ a₂ * 2 ^ a₃) := by
      rw [← Finset.card_image_of_injective _ eC.injective, himg, Finset.card_product]
      simp [Fintype.card_prod]
    rw [hc]
    change (((Finset.univ.filter (fun c₁ : Fin (2 ^ a₁) => R₁ x (wordOfFin a₁ c₁) = true)).card *
        (2 ^ a₂ * 2 ^ a₃) : Nat) : ℚ) / (2 ^ (a₁ + (a₂ + a₃)) : ℚ) = _
    simp only [acceptFrac, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [(by positivity : (2 ^ a₁ : ℚ) ≠ 0), (by positivity : (2 ^ a₂ : ℚ) ≠ 0),
      (by positivity : (2 ^ a₃ : ℚ) ≠ 0)]
  have hmarg2 : ((Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
      R₂ x (wordOfFin a₂ (eC c).2.1) = true)).card : ℚ) / (2 ^ r'.eval x.length : ℚ) =
      acceptFrac R₂ x a₂ := by
    let e2 : Fin (2 ^ a₁) × Fin (2 ^ a₂) × Fin (2 ^ a₃) ≃
        Fin (2 ^ a₂) × (Fin (2 ^ a₁) × Fin (2 ^ a₃)) :=
      { toFun := fun ⟨c₁, c₂, c₃⟩ => (c₂, c₁, c₃)
        invFun := fun ⟨c₂, c₁, c₃⟩ => (c₁, c₂, c₃)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have himg : (Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
        R₂ x (wordOfFin a₂ (eC c).2.1) = true)).image (eC.trans e2) =
        (Finset.univ.filter (fun c₂ : Fin (2 ^ a₂) => R₂ x (wordOfFin a₂ c₂) = true)) ×ˢ
          (Finset.univ : Finset (Fin (2 ^ a₁) × Fin (2 ^ a₃))) := by
      ext p; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, and_true, Equiv.trans_apply]
      constructor
      · rintro ⟨c, hc, rfl⟩; exact hc
      · intro hp; exact ⟨(eC.trans e2).symm p, by simpa [e2] using hp, (eC.trans e2).apply_symm_apply p⟩
    have hc : (Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
        R₂ x (wordOfFin a₂ (eC c).2.1) = true)).card =
        (Finset.univ.filter (fun c₂ : Fin (2 ^ a₂) => R₂ x (wordOfFin a₂ c₂) = true)).card *
          (2 ^ a₁ * 2 ^ a₃) := by
      rw [← Finset.card_image_of_injective _ (eC.trans e2).injective, himg, Finset.card_product]
      simp [Fintype.card_prod]
    rw [hc]
    change (((Finset.univ.filter (fun c₂ : Fin (2 ^ a₂) => R₂ x (wordOfFin a₂ c₂) = true)).card *
        (2 ^ a₁ * 2 ^ a₃) : Nat) : ℚ) / (2 ^ (a₁ + (a₂ + a₃)) : ℚ) = _
    simp only [acceptFrac, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [(by positivity : (2 ^ a₁ : ℚ) ≠ 0), (by positivity : (2 ^ a₂ : ℚ) ≠ 0),
      (by positivity : (2 ^ a₃ : ℚ) ≠ 0)]
  have hmarg3 : ((Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
      R₃ x (wordOfFin a₃ (eC c).2.2) = true)).card : ℚ) / (2 ^ r'.eval x.length : ℚ) =
      acceptFrac R₃ x a₃ := by
    let e3 : Fin (2 ^ a₁) × Fin (2 ^ a₂) × Fin (2 ^ a₃) ≃
        Fin (2 ^ a₃) × (Fin (2 ^ a₁) × Fin (2 ^ a₂)) :=
      { toFun := fun ⟨c₁, c₂, c₃⟩ => (c₃, c₁, c₂)
        invFun := fun ⟨c₃, c₁, c₂⟩ => (c₁, c₂, c₃)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have himg : (Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
        R₃ x (wordOfFin a₃ (eC c).2.2) = true)).image (eC.trans e3) =
        (Finset.univ.filter (fun c₃ : Fin (2 ^ a₃) => R₃ x (wordOfFin a₃ c₃) = true)) ×ˢ
          (Finset.univ : Finset (Fin (2 ^ a₁) × Fin (2 ^ a₂))) := by
      ext p; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, and_true, Equiv.trans_apply]
      constructor
      · rintro ⟨c, hc, rfl⟩; exact hc
      · intro hp; exact ⟨(eC.trans e3).symm p, by simpa [e3] using hp, (eC.trans e3).apply_symm_apply p⟩
    have hc : (Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
        R₃ x (wordOfFin a₃ (eC c).2.2) = true)).card =
        (Finset.univ.filter (fun c₃ : Fin (2 ^ a₃) => R₃ x (wordOfFin a₃ c₃) = true)).card *
          (2 ^ a₁ * 2 ^ a₂) := by
      rw [← Finset.card_image_of_injective _ (eC.trans e3).injective, himg, Finset.card_product]
      simp [Fintype.card_prod]
    rw [hc]
    change (((Finset.univ.filter (fun c₃ : Fin (2 ^ a₃) => R₃ x (wordOfFin a₃ c₃) = true)).card *
        (2 ^ a₁ * 2 ^ a₂) : Nat) : ℚ) / (2 ^ (a₁ + (a₂ + a₃)) : ℚ) = _
    simp only [acceptFrac, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp [(by positivity : (2 ^ a₁ : ℚ) ≠ 0), (by positivity : (2 ^ a₂ : ℚ) ≠ 0),
      (by positivity : (2 ^ a₃ : ℚ) ≠ 0)]
  constructor
  · intro hLx
    rcases (hspec x).1 hLx with h1 | h2 | h3
    · have hsub : Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
          R₁ x (wordOfFin a₁ (eC c).1) = true) ⊆
          Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
            R' x (wordOfFin (r'.eval x.length) c) = true) := fun c hc => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact (hR'_iff c).mpr (Or.inl hc)
      have hle : acceptFrac R₁ x a₁ ≤ acceptFrac R' x (r'.eval x.length) := by
        rw [← hmarg1]; exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
          (by positivity)
      linarith
    · have hsub : Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
          R₂ x (wordOfFin a₂ (eC c).2.1) = true) ⊆
          Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
            R' x (wordOfFin (r'.eval x.length) c) = true) := fun c hc => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact (hR'_iff c).mpr (Or.inr (Or.inl hc))
      have hle : acceptFrac R₂ x a₂ ≤ acceptFrac R' x (r'.eval x.length) := by
        rw [← hmarg2]; exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
          (by positivity)
      linarith
    · have hsub : Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
          R₃ x (wordOfFin a₃ (eC c).2.2) = true) ⊆
          Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
            R' x (wordOfFin (r'.eval x.length) c) = true) := fun c hc => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        exact (hR'_iff c).mpr (Or.inr (Or.inr hc))
      have hle : acceptFrac R₃ x a₃ ≤ acceptFrac R' x (r'.eval x.length) := by
        rw [← hmarg3]; exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
          (by positivity)
      linarith
  · intro hLx
    rcases (hspec x).2 hLx with ⟨h1, h2, h3⟩
    have hsub : Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
        R' x (wordOfFin (r'.eval x.length) c) = true) ⊆
        Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
          R₁ x (wordOfFin a₁ (eC c).1) = true) ∪
        (Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
          R₂ x (wordOfFin a₂ (eC c).2.1) = true) ∪
         Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
          R₃ x (wordOfFin a₃ (eC c).2.2) = true)) := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hc ⊢
      exact (hR'_iff c).mp hc
    have hcard : (Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
        R' x (wordOfFin (r'.eval x.length) c) = true)).card ≤
        (Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
          R₁ x (wordOfFin a₁ (eC c).1) = true)).card +
        (Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
          R₂ x (wordOfFin a₂ (eC c).2.1) = true)).card +
        (Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
          R₃ x (wordOfFin a₃ (eC c).2.2) = true)).card := by
      calc
        _ ≤ _ := Finset.card_le_card hsub
        _ ≤ _ + _ := Finset.card_union_le _ _
        _ ≤ _ + (_ + _) := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ = _ := by ring
    have hcardQ : ((Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
        R' x (wordOfFin (r'.eval x.length) c) = true)).card : ℚ) ≤
        ((Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
          R₁ x (wordOfFin a₁ (eC c).1) = true)).card : ℚ) +
        ((Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
          R₂ x (wordOfFin a₂ (eC c).2.1) = true)).card : ℚ) +
        ((Finset.univ.filter (fun c : Fin (2 ^ r'.eval x.length) =>
          R₃ x (wordOfFin a₃ (eC c).2.2) = true)).card : ℚ) := by exact_mod_cast hcard
    have hle : acceptFrac R' x (r'.eval x.length) ≤
        acceptFrac R₁ x a₁ + acceptFrac R₂ x a₂ + acceptFrac R₃ x a₃ := by
      rw [← hmarg1, ← hmarg2, ← hmarg3]
      simp only [acceptFrac, ← add_div]
      exact div_le_div_of_nonneg_right hcardQ (by positivity)
    linarith

/-! ## Section 2: Word-Level 1-Round Views and Certified Simulator Tests -/

/-- If `decodeWordList k w = some ws`, then `ws.length = k` and `w = encodeWordList ws`. -/
theorem decodeWordList_eq_some_imp : ∀ (k : Nat) (w : Word) (ws : List Word),
    decodeWordList k w = some ws → ws.length = k ∧ w = encodeWordList ws
  | 0, [], ws, h => by simp [decodeWordList] at h; subst h; exact ⟨rfl, rfl⟩
  | 0, _ :: _, _, h => by simp [decodeWordList] at h
  | _ + 1, [], _, h => by simp [decodeWordList] at h
  | _ + 1, false :: _, _, h => by simp [decodeWordList] at h
  | k + 1, true :: rest, ws, h => by
      simp only [decodeWordList] at h
      split_ifs at h with hp
      cases hd : decodeWordList k (sndWord rest) with
      | none => rw [hd] at h; cases h
      | some ws' =>
          rw [hd] at h; simp only [Option.some.injEq] at h; subst h
          have ih := decodeWordList_eq_some_imp k (sndWord rest) ws' hd
          refine ⟨by simp [ih.1], ?_⟩
          have hpr : pairWord (fstWord rest) (sndWord rest) = rest := by
            unfold isPairWord at hp; exact beq_iff_eq.mp hp
          simp only [encodeWordList, ← ih.2, hpr]

/-- If `decodeView k q m w = some (r, aVec, bVec)`, then `w = encodeView r aVec bVec`. -/
theorem decodeView_eq_some_imp {k q m : Nat} {w : Word}
    {r : Fin (2 ^ q)} {aVec : Fin k → Word} {bVec : Fin k → Fin (2 ^ m)}
    (h : decodeView k q m w = some (r, aVec, bVec)) :
    w = encodeView r aVec bVec := by
  cases w with
  | nil => simp [decodeView] at h
  | cons hd rest =>
      cases hd with
      | false => simp [decodeView] at h
      | true =>
          simp only [decodeView] at h
          split_ifs at h with hp1 hrLen hp2
          cases haD : decodeWordList k (fstWord (sndWord rest)) with
          | none => rw [haD] at h; cases h
          | some aL =>
              cases hbD : decodeWordList k (sndWord (sndWord rest)) with
              | none => rw [haD, hbD] at h; cases h
              | some bL =>
                  simp only [haD, hbD] at h
                  split_ifs at h with haL hbL hbl
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl, rfl⟩ := h
                  have h1 := decodeWordList_eq_some_imp k _ aL haD
                  have h2 := decodeWordList_eq_some_imp k _ bL hbD
                  have hp1' : pairWord (fstWord rest) (sndWord rest) = rest :=
                    beq_iff_eq.mp hp1
                  have hp2' : pairWord (fstWord (sndWord rest)) (sndWord (sndWord rest)) =
                      sndWord rest := beq_iff_eq.mp hp2
                  have hofFn : ∀ (l : List Word) (hl : l.length = k),
                      List.ofFn (fun i : Fin k => l.get ⟨i.val, by omega⟩) = l := by
                    intro l hl
                    apply List.ext_getElem (by simp [hl])
                    intro i hi1 hi2
                    simp
                  simp only [encodeView, encodeTranscript, wordOfFin_finOfWord, hofFn aL haL,
                    hofFn bL hbL, ← h1.2, ← h2.2, hp2', hp1']

/-- Verifier-coin component `rW` of a raw 1-round view word. -/
def viewR (w : Word) : Word := fstWord w.tail

/-- Verifier-message component `a_0` of a raw 1-round view word. -/
def viewA (w : Word) : Word := fstWord (fstWord (sndWord w.tail)).tail

/-- Prover-reply component `b_0` of a raw 1-round view word. -/
def viewB (w : Word) : Word := fstWord (sndWord (sndWord w.tail)).tail

/-- Canonical 1-round view word rebuilt from components `(rW, a, bW)`. -/
def mkView1 (rW a bW : Word) : Word :=
  true :: pairWord rW (pairWord (true :: pairWord a []) (true :: pairWord bW []))

/-- A 1-round `encodeView` is the canonical word `mkView1` of its three components. -/
theorem encodeView_one {q m : Nat} (r : Fin (2 ^ q)) (aVec : Fin 1 → Word)
    (bVec : Fin 1 → Fin (2 ^ m)) :
    encodeView r aVec bVec = mkView1 (wordOfFin q r) (aVec 0) (wordOfFin m (bVec 0)) := by
  simp [encodeView, encodeTranscript, encodeWordList, mkView1, List.ofFn_succ]

/-- Component projections of the canonical word `mkView1 rW a bW`. -/
theorem view_mkView1 (rW a bW : Word) :
    viewR (mkView1 rW a bW) = rW ∧ viewA (mkView1 rW a bW) = a ∧ viewB (mkView1 rW a bW) = bW := by
  simp [viewR, viewA, viewB, mkView1, fstWord_pairWord, sndWord_pairWord]

/-- Boolean test: `w` is the canonical encoding of a verifier-consistent 1-round view on `x`. -/
def consWord (V : RoundVerifier 1) (x w : Word) : Bool :=
  (mkView1 (viewR w) (viewA w) (viewB w) == w) &&
  (unaryWord (viewR w).length == unaryWord (V.coinLen.eval x.length)) &&
  (unaryWord (viewB w).length == unaryWord (V.msgLen.eval x.length)) &&
  (V.vMsg x (viewR w) [] == viewA w)

/-- Boolean test: `w` encodes a verifier-consistent *accepting* 1-round view on `x`. -/
def accWord (V : RoundVerifier 1) (x w : Word) : Bool :=
  consWord V x w && V.vAccept x (viewR w) (true :: pairWord (viewB w) [])

/-- Collision label of a raw view word: `true :: rW` on consistent views and `[]` otherwise. -/
def labelWord (V : RoundVerifier 1) (x w : Word) : Word :=
  if consWord V x w then true :: viewR w else []

/-- `consWord` is certified in `CorePolyTimeFn`. -/
theorem core_consWord (V : RoundVerifier 1) {fx fw : Word → Word}
    (hx : CorePolyTimeFn fx) (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun u => [consWord V (fx u) (fw u)]) := by
  have hR : CorePolyTimeFn (fun u => viewR (fw u)) := core_fst_of (core_tailW_of hw)
  have hT := core_snd_of (core_tailW_of hw)
  have hA : CorePolyTimeFn (fun u => viewA (fw u)) := core_fst_of (core_tailW_of (core_fst_of hT))
  have hB : CorePolyTimeFn (fun u => viewB (fw u)) := core_fst_of (core_tailW_of (core_snd_of hT))
  have hmk : CorePolyTimeFn (fun u => mkView1 (viewR (fw u)) (viewA (fw u)) (viewB (fw u))) :=
    core_consBit_of (core_pair hR (core_pair (core_consBit_of (core_pair hA (core_const [])) true)
      (core_consBit_of (core_pair hB (core_const [])) true))) true
  have h1 := core_eq hmk hw
  have h2 := core_eq (core_toUnaryLen hR) (core_comp (core_polyExpr_unary V.coinLen) hx)
  have h3 := core_eq (core_toUnaryLen hB) (core_comp (core_polyExpr_unary V.msgLen) hx)
  have hmsg : CorePolyTimeFn (fun u => V.vMsg (fx u) (viewR (fw u)) []) :=
    (core_comp V.vMsg_poly (core_pair (core_pair hx hR) (core_const []))).of_eq fun u => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have h4 := core_eq hmsg hA
  exact (core_andBool (core_andBool (core_andBool h1 h2) h3) h4).of_eq fun u => rfl

/-- `accWord` is certified in `CorePolyTimeFn`. -/
theorem core_accWord (V : RoundVerifier 1) {fx fw : Word → Word}
    (hx : CorePolyTimeFn fx) (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun u => [accWord V (fx u) (fw u)]) := by
  have hR : CorePolyTimeFn (fun u => viewR (fw u)) := core_fst_of (core_tailW_of hw)
  have hB : CorePolyTimeFn (fun u => viewB (fw u)) :=
    core_fst_of (core_tailW_of (core_snd_of (core_snd_of (core_tailW_of hw))))
  have hacc : CorePolyTimeFn (fun u =>
      [V.vAccept (fx u) (viewR (fw u)) (true :: pairWord (viewB (fw u)) [])]) :=
    (core_comp V.vAccept_poly (core_pair (core_pair hx hR)
      (core_consBit_of (core_pair hB (core_const [])) true))).of_eq fun u => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  exact (core_andBool (core_consWord V hx hw) hacc).of_eq fun u => rfl

/-- `labelWord` is certified in `CorePolyTimeFn`. -/
theorem core_labelWord (V : RoundVerifier 1) {fx fw : Word → Word}
    (hx : CorePolyTimeFn fx) (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun u => labelWord V (fx u) (fw u)) :=
  core_iteBool (core_consWord V hx hw) (core_consBit_of (core_fst_of (core_tailW_of hw)) true)
    (core_const [])

/-- Exact characterization of `consWord`: `w` is the canonical `encodeView` of a verifier-consistent
view `(r, aVec, bVec)` of the 1-round verifier `V` on input `x`. -/
theorem consWord_iff (V : RoundVerifier 1) (x w : Word) :
    consWord V x w = true ↔
      ∃ (r : Fin (2 ^ V.coinLen.eval x.length)) (aVec : Fin 1 → Word)
        (bVec : Fin 1 → Fin (2 ^ V.msgLen.eval x.length)),
        w = encodeView r aVec bVec ∧ realTranscript V x r bVec = aVec := by
  have hrt : ∀ (r : Fin (2 ^ V.coinLen.eval x.length))
      (bVec : Fin 1 → Fin (2 ^ V.msgLen.eval x.length)),
      realTranscript V x r bVec = fun _ => V.vMsg x (wordOfFin _ r) [] := by
    intro r bVec; funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [realTranscript, proverPrefixWords, encodeWordList]
  constructor
  · intro h
    simp only [consWord, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hmk, hq⟩, hm⟩, hmsg⟩ := h
    refine ⟨finOfWord _ (viewR w) (unaryWord_inj hq), fun _ => viewA w,
      fun _ => finOfWord _ (viewB w) (unaryWord_inj hm), ?_, ?_⟩
    · rw [encodeView_one, wordOfFin_finOfWord, wordOfFin_finOfWord]; exact hmk.symm
    · rw [hrt, wordOfFin_finOfWord, hmsg]
  · rintro ⟨r, aVec, bVec, rfl, hcons⟩
    obtain ⟨hR, hA, hB⟩ := view_mkView1 (wordOfFin _ r) (aVec 0) (wordOfFin _ (bVec 0))
    have ha0 : V.vMsg x (wordOfFin _ r) [] = aVec 0 := by rw [← hcons, hrt]
    rw [encodeView_one]
    simp only [consWord, hR, hA, hB, wordOfFin_length, ha0, beq_self_eq_true, Bool.and_self]

/-- A consistent simulator coin has raw output equal to the canonical `encodeView` of its view. -/
theorem simRaw_of_simConsistent {k : Nat} {V : RoundVerifier k} {S : PZKSimulator V} {x : Word}
    {ρ : Fin (2 ^ S.simCoinLen.eval x.length)} {r : Fin (2 ^ V.coinLen.eval x.length)}
    {aVec : Fin k → Word} {bVec : Fin k → Fin (2 ^ V.msgLen.eval x.length)}
    (h : simConsistent S x ρ = some (r, aVec, bVec)) :
    S.simRaw x (wordOfFin _ ρ) = encodeView r aVec bVec ∧ realTranscript V x r bVec = aVec := by
  obtain ⟨hout, hcons⟩ := (simConsistent_eq_some_iff S x ρ r aVec bVec).mp h
  exact ⟨decodeView_eq_some_imp hout, hcons⟩

/-- `consWord` on the raw simulator output decides whether the coin is verifier-consistent. -/
theorem consWord_simRaw {V : RoundVerifier 1} (S : PZKSimulator V) (x : Word)
    (ρ : Fin (2 ^ S.simCoinLen.eval x.length)) :
    consWord V x (S.simRaw x (wordOfFin _ ρ)) = (simConsistent S x ρ).isSome := by
  cases h : simConsistent S x ρ with
  | none =>
      rw [Option.isSome_none]
      by_contra hc
      rw [Bool.not_eq_false] at hc
      obtain ⟨r, aVec, bVec, hw, hcons⟩ := (consWord_iff V x _).mp hc
      have hout : simOutput S x ρ = some (r, aVec, bVec) := by
        unfold simOutput; rw [hw]; exact decodeView_encodeView r aVec bVec
      have hsome := (simConsistent_eq_some_iff S x ρ r aVec bVec).mpr ⟨hout, hcons⟩
      rw [h] at hsome; cases hsome
  | some v =>
      obtain ⟨r, aVec, bVec⟩ := v
      obtain ⟨hw, hcons⟩ := simRaw_of_simConsistent h
      rw [Option.isSome_some]
      exact (consWord_iff V x _).mpr ⟨r, aVec, bVec, hw, hcons⟩

/-- `labelWord` of the raw simulator output encodes the consistent verifier-coin tape `r`. -/
theorem labelWord_simRaw {V : RoundVerifier 1} (S : PZKSimulator V) (x : Word)
    (ρ : Fin (2 ^ S.simCoinLen.eval x.length)) :
    labelWord V x (S.simRaw x (wordOfFin _ ρ)) =
      match simConsistent S x ρ with
      | some (r, _, _) => true :: wordOfFin _ r
      | none => [] := by
  unfold labelWord
  rw [consWord_simRaw]
  cases h : simConsistent S x ρ with
  | none => rfl
  | some v =>
      obtain ⟨r, aVec, bVec⟩ := v
      obtain ⟨hw, -⟩ := simRaw_of_simConsistent h
      rw [hw, encodeView_one, (view_mkView1 _ _ _).1]
      rfl

/-- `accWord` on the raw simulator output decides membership in `accSet`. -/
theorem accWord_simRaw {V : RoundVerifier 1} (S : PZKSimulator V) (x : Word)
    (ρ : Fin (2 ^ S.simCoinLen.eval x.length)) :
    accWord V x (S.simRaw x (wordOfFin _ ρ)) = true ↔ ρ ∈ accSet S x := by
  simp only [accWord, consWord_simRaw, accSet, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.and_eq_true]
  cases h : simConsistent S x ρ with
  | none => simp
  | some v =>
      obtain ⟨r, aVec, bVec⟩ := v
      obtain ⟨hw, -⟩ := simRaw_of_simConsistent h
      obtain ⟨hR, -, hB⟩ := view_mkView1 (wordOfFin _ r) (aVec 0) (wordOfFin _ (bVec 0))
      rw [hw, encodeView_one, hR, hB]
      simp [verifierAccepts, allProverWords, encodeWordList, List.ofFn_succ]

/-! ## Section 3: Set Lower-Bound Protocol and `PZK ⊆ co-AM` (1-Round Public-Coin Case) -/

/-- Slicing off the left block of a concatenation. -/
theorem sliceChunk_append_left {u v : Word} {a : Nat} (hu : u.length = a) :
    sliceChunk (u ++ v) 0 a = u := by
  simp [sliceChunk, List.take_left' hu]

/-- Slicing off the right block of a concatenation. -/
theorem sliceChunk_append_right {u v : Word} {a b : Nat} (hu : u.length = a) (hv : v.length = b) :
    sliceChunk (u ++ v) a b = v := by
  simp only [sliceChunk, List.drop_left' hu]
  exact List.take_of_length_le (le_of_eq hv)

/-- Counting over `Fin (2 ^ (a + b))` by slicing equals counting over pairs of coin indices. -/
theorem card_filter_join {a b : Nat} (P : Word → Word → Bool) :
    (Finset.univ.filter (fun c : Fin (2 ^ (a + b)) =>
      P (sliceChunk (wordOfFin (a + b) c) 0 a) (sliceChunk (wordOfFin (a + b) c) a b) = true)).card =
    (Finset.univ.filter (fun p : Fin (2 ^ a) × Fin (2 ^ b) =>
      P (wordOfFin a p.1) (wordOfFin b p.2) = true)).card := by
  symm
  refine Finset.card_equiv (joinEquiv a b) fun p => ?_
  obtain ⟨i, j⟩ := p
  have hw : wordOfFin (a + b) (joinEquiv a b (i, j)) = wordOfFin a i ++ wordOfFin b j :=
    wordOfFin_joinFin a b i j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hw,
    sliceChunk_append_left (wordOfFin_length a i),
    sliceChunk_append_right (wordOfFin_length a i) (wordOfFin_length b j)]

/-- Counting a conjunction of independent slice tests over `Fin (2 ^ (a + b))` factors as a product. -/
theorem card_filter_join_and {a b : Nat} (A B : Word → Bool) :
    (Finset.univ.filter (fun c : Fin (2 ^ (a + b)) =>
      (A (sliceChunk (wordOfFin (a + b) c) 0 a) &&
        B (sliceChunk (wordOfFin (a + b) c) a b)) = true)).card =
    (Finset.univ.filter (fun i : Fin (2 ^ a) => A (wordOfFin a i) = true)).card *
    (Finset.univ.filter (fun j : Fin (2 ^ b) => B (wordOfFin b j) = true)).card := by
  rw [card_filter_join (fun u v => A u && B v), ← Finset.card_product]
  congr 1
  ext ⟨i, j⟩
  simp [Bool.and_eq_true]

/-- **Goldwasser–Sipser Set Lower-Bound Protocol (`set_lower_bound_am`):**
For any `PClass` set family `T_x = {e ∈ {0,1}^{n(|x|)} | T (pairWord x e)}` and hash length `ℓ`,
there is a public-coin verifier (Arthur sends a Carter–Wegman affine hash key, Merlin replies with
`e ∈ T_x` hashing to the all-ones target) whose acceptance probability lies between
`|T_x| / (2^ℓ + |T_x|)` and `|T_x| / 2^ℓ`. -/
theorem set_lower_bound_am (n ℓ : PolyExpr) {T : Lang} (hT : PClass T) :
    ∃ (r m : PolyExpr) (V : Lang), PClass V ∧ ∀ (x : Word) (cnt : Nat),
      (Finset.univ.filter (fun i : Fin (2 ^ n.eval x.length) =>
        T (pairWord x (wordOfFin (n.eval x.length) i)) = true)).card = cnt →
      let R : Word → Word → Bool := fun u c =>
        decide (∃ i : Fin (2 ^ m.eval u.length),
          V (pairWord (pairWord u c) (wordOfFin (m.eval u.length) i)) = true)
      (cnt : ℚ) / ((2 ^ ℓ.eval x.length : ℚ) + (cnt : ℚ)) ≤ acceptFrac R x (r.eval x.length) ∧
      acceptFrac R x (r.eval x.length) ≤ (cnt : ℚ) / (2 ^ ℓ.eval x.length : ℚ) := by
  let V : Lang := fun u =>
    T (pairWord (fstWord (fstWord u)) (sndWord u)) &&
      (evalAffineHashWord (n.eval (fstWord (fstWord u)).length) (ℓ.eval (fstWord (fstWord u)).length)
        (sndWord (fstWord u)) (sndWord u) == unaryWord (ℓ.eval (fstWord (fstWord u)).length))
  have hV : PClass V := by
    have hx := core_fst_of core_fst
    have hn := core_comp (core_polyExpr_unary n) hx
    have hl := core_comp (core_polyExpr_unary ℓ) hx
    have hh : CorePolyTimeFn (fun u => evalAffineHashWord (n.eval (fstWord (fstWord u)).length)
        (ℓ.eval (fstWord (fstWord u)).length) (sndWord (fstWord u)) (sndWord u)) :=
      (core_evalAffineHashWord hn hl (core_snd_of core_fst) core_snd).of_eq fun u => by
        simp only [unaryWord_length]
    have hTc : CorePolyTimeFn (fun u => [T (pairWord (fstWord (fstWord u)) (sndWord u))]) :=
      core_comp hT (core_pair hx core_snd)
    exact (core_andBool hTc (core_eq hh hl)).of_eq fun u => rfl
  refine ⟨.mul ℓ (.add n (.const 1)), n, V, hV, fun x cnt hcnt => ?_⟩
  intro R
  let N := n.eval x.length
  let K := ℓ.eval x.length
  let S : Finset (Fin N → Bool) := Finset.univ.filter (fun v => T (pairWord x (List.ofFn v)) = true)
  have hword : ∀ i : Fin (2 ^ N), wordOfFin N i = List.ofFn (finVecEquiv N i) := fun i => by
    conv_lhs => rw [← (finVecEquiv N).left_inv i]
    exact wordOfFin_finOfVec N _
  have hScard : S.card = cnt := by
    rw [← hcnt]
    exact (Finset.card_equiv (finVecEquiv N) fun i => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      rw [← hword i]).symm
  have hfrac : acceptFrac R x (K * (N + 1)) = affineHashHitProb S (fun _ : Fin K => true) := by
    have hc : (Finset.univ.filter (fun idx : Fin (2 ^ (K * (N + 1))) =>
        R x (wordOfFin (K * (N + 1)) idx) = true)).card =
        (Finset.univ.filter (fun key : AffineHashKey N K =>
          ∃ v ∈ S, evalAffineHash key v = fun _ => true)).card :=
      Finset.card_equiv (affineKeyEquiv N K) fun idx => by
        have hkey : wordOfFin (K * (N + 1)) idx = wordOfAffineKey (affineKeyEquiv N K idx) := by
          conv_lhs => rw [← (affineKeyEquiv N K).left_inv idx]
          exact wordOfFin_finOfWord _ _ _
        have hones : ∀ f : Fin K → Bool, List.ofFn f = unaryWord K ↔ f = fun _ => true := fun f => by
          rw [unaryWord, ← List.ofFn_const]
          exact List.ofFn_injective.eq_iff
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, V, decide_eq_true_eq,
          fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, beq_iff_eq, S, hkey]
        constructor
        · rintro ⟨i, hTi, hhash⟩
          rw [hword i] at hTi hhash
          rw [evalAffineHashWord_eq_ofFn] at hhash
          exact ⟨finVecEquiv N i, hTi, (hones _).mp hhash⟩
        · rintro ⟨v, hv, hhash⟩
          refine ⟨(finVecEquiv N).symm v, ?_, ?_⟩
          · rw [hword, Equiv.apply_symm_apply]; exact hv
          · rw [hword, Equiv.apply_symm_apply, evalAffineHashWord_eq_ofFn]
            exact (hones _).mpr hhash
    unfold acceptFrac affineHashHitProb
    rw [hc, card_affineHashKey]
    congr 1
    push_cast
    ring_nf
  have hr : (PolyExpr.mul ℓ (.add n (.const 1))).eval x.length = K * (N + 1) := rfl
  rw [hr, hfrac, ← hScard]
  exact ⟨affineHash_hit_prob_lower S _, affineHash_hit_prob_upper S _⟩

/-- **Yes-Instance Accepting Mass:** when `S` matches `(P, V)(x)`, the verifier-consistent accepting
coins form at least an `acceptProb P x` fraction of the non-aborting simulator coins. -/
theorem card_accSet_ge_on_yes {k : Nat} {V : RoundVerifier k} {P : RoundProver V}
    {S : PZKSimulator V} {x : Word}
    (hNA : (1 : ℚ) / 2 ≤ nonAbortFrac S x)
    (hMatch : ∀ r aVec bVec, simCondProb S x r aVec bVec = realProb P x r aVec bVec) :
    ((nonAbortSet S x).card : ℚ) * acceptProb P x ≤ ((accSet S x).card : ℚ) := by
  have hcons := simConsistent_eq_simOutput_on_yes hNA hMatch
  have hNpos : (0 : ℚ) < ((nonAbortSet S x).card : ℚ) := by
    by_contra h0; push Not at h0
    have hc : (nonAbortSet S x).card = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _)
    simp only [nonAbortFrac, hc, Nat.cast_zero, zero_div] at hNA
    linarith
  let G : Fin (2 ^ V.coinLen.eval x.length) × (Fin k → Fin (2 ^ V.msgLen.eval x.length)) →
      Finset (Fin (2 ^ S.simCoinLen.eval x.length)) := fun p =>
    if verifierAccepts V x p.1 p.2 = true then
      Finset.univ.filter (fun ρ => simOutput S x ρ = some (p.1, realTranscript V x p.1 p.2, p.2))
    else ∅
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (2 ^ V.coinLen.eval x.length) ×
      (Fin k → Fin (2 ^ V.msgLen.eval x.length))))) G := by
    intro p₁ _ p₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    by_cases ha1 : verifierAccepts V x p₁.1 p₁.2 = true
    · by_cases ha2 : verifierAccepts V x p₂.1 p₂.2 = true
      · simp only [G, ha1, ha2, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have heq := h1.symm.trans h2
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        exact hne (Prod.ext heq.1 heq.2.2)
      · simp [G, ha2] at h2
    · simp [G, ha1] at h1
  have hsub : Finset.univ.biUnion G ⊆ accSet S x := by
    intro ρ hρ
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hρ
    by_cases hacc : verifierAccepts V x p.1 p.2 = true
    · simp only [G, hacc, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [accSet, Finset.mem_filter, Finset.mem_univ, true_and, hcons ρ, hp, hacc]
    · simp [G, hacc] at hp
  have hsum : ((nonAbortSet S x).card : ℚ) * acceptProb P x =
      ((Finset.univ.biUnion G).card : ℚ) := by
    rw [Finset.card_biUnion hdisj, Nat.cast_sum, Fintype.sum_prod_type]
    unfold acceptProb
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun bVec _ => ?_
    by_cases hacc : verifierAccepts V x r bVec = true
    · simp only [G, hacc, ↓reduceIte, ← hMatch, simCondProb]
      field_simp
    · simp [G, hacc]
  rw [hsum]
  exact_mod_cast Finset.card_le_card hsub

/-- Word-level test that the simulator coin `ρW` does *not* yield an accepting consistent view. -/
def nonAccWord {V : RoundVerifier 1} (S : PZKSimulator V) (x ρW : Word) : Bool :=
  !accWord V x (S.simRaw x ρW)

/-- The raw simulator output composed with certified input and coin selectors is certified. -/
theorem core_simRaw {k : Nat} {V : RoundVerifier k} (S : PZKSimulator V) {fx fρ : Word → Word}
    (hx : CorePolyTimeFn fx) (hρ : CorePolyTimeFn fρ) :
    CorePolyTimeFn (fun u => S.simRaw (fx u) (fρ u)) :=
  (core_comp S.simRaw_poly (core_pair hx hρ)).of_eq fun u => by
    simp only [fstWord_pairWord, sndWord_pairWord]

/-- Certified slicing with polynomial offset `p(|fx u|)` and polynomial length `q(|fx u|)`. -/
theorem core_slicePoly (p q : PolyExpr) {fx fw : Word → Word}
    (hx : CorePolyTimeFn fx) (hw : CorePolyTimeFn fw) :
    CorePolyTimeFn (fun u => sliceChunk (fw u) (p.eval (fx u).length) (q.eval (fx u).length)) :=
  (core_sliceChunk hw (core_comp (core_polyExpr_unary p) hx)
    (core_comp (core_polyExpr_unary q) hx)).of_eq fun u => by simp only [unaryWord_length]

/-- `acceptFrac` only depends on the pointwise values of the predicate at the fixed input. -/
theorem acceptFrac_congr {R₁ R₂ : Word → Word → Bool} {x : Word} {r : Nat}
    (h : ∀ c : Word, R₁ x c = R₂ x c) : acceptFrac R₁ x r = acceptFrac R₂ x r := by
  unfold acceptFrac
  simp only [h]

/-- Exact count of simulator coins passing `nonAccWord`: `2^s - |accSet|`. -/
theorem card_nonAccWord {V : RoundVerifier 1} (S : PZKSimulator V) (x : Word) :
    (Finset.univ.filter (fun i : Fin (2 ^ S.simCoinLen.eval x.length) =>
      nonAccWord S x (wordOfFin _ i) = true)).card =
      2 ^ S.simCoinLen.eval x.length - (accSet S x).card := by
  have hset : Finset.univ.filter (fun i : Fin (2 ^ S.simCoinLen.eval x.length) =>
      nonAccWord S x (wordOfFin _ i) = true) = (accSet S x)ᶜ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, nonAccWord,
      Bool.not_eq_true', ← accWord_simRaw, Bool.not_eq_true]
  rw [hset, Finset.card_compl, Fintype.card_fin]

/-- Three independent `s`-bit slice tests over `3 * s` uniform coins accept with the cube of the
single-test fraction. -/
theorem acceptFrac_three_slices (A : Word → Bool) (s : Nat) (x : Word) :
    acceptFrac (fun _ c => A (sliceChunk c 0 s) &&
      (A (sliceChunk (sliceChunk c s (s + s)) 0 s) &&
        A (sliceChunk (sliceChunk c s (s + s)) s s))) x (s + (s + s)) =
      (((Finset.univ.filter (fun i : Fin (2 ^ s) => A (wordOfFin s i) = true)).card : ℚ) /
        (2 ^ s : ℚ)) ^ 3 := by
  unfold acceptFrac
  rw [card_filter_join_and (a := s) (b := s + s) A
    (fun w => A (sliceChunk w 0 s) && A (sliceChunk w s s)),
    card_filter_join_and (a := s) (b := s) A A]
  have hpos : (2 ^ s : ℚ) ≠ 0 := by positivity
  push_cast
  rw [pow_add, pow_add]
  field_simp

/-- **Abort/Reject Sampling Test (`am_three_sample_nonaccepting`):**
A coin-only (`BPP`-style) verifier drawing three independent simulator coins and accepting iff none
of them yields a verifier-consistent accepting view; its acceptance probability is exactly
`(1 - |accSet| / 2^s) ^ 3`. -/
theorem am_three_sample_nonaccepting {V : RoundVerifier 1} (S : PZKSimulator V) :
    ∃ (r : PolyExpr) (VA : Lang), PClass VA ∧ ∀ x : Word,
      acceptFrac (fun u c => decide (∃ i : Fin (2 ^ (PolyExpr.const 0).eval u.length),
        VA (pairWord (pairWord u c) (wordOfFin ((PolyExpr.const 0).eval u.length) i)) = true))
          x (r.eval x.length) =
        (1 - ((accSet S x).card : ℚ) / (2 ^ S.simCoinLen.eval x.length : ℚ)) ^ 3 := by
  let VA : Lang := fun u =>
    let x := fstWord (fstWord u)
    let c := sndWord (fstWord u)
    let s := S.simCoinLen.eval x.length
    nonAccWord S x (sliceChunk c 0 s) &&
      (nonAccWord S x (sliceChunk (sliceChunk c s (s + s)) 0 s) &&
        nonAccWord S x (sliceChunk (sliceChunk c s (s + s)) s s))
  have hVA : PClass VA := by
    have hx := core_fst_of core_fst
    have hc := core_snd_of core_fst
    have hc23 := core_slicePoly S.simCoinLen (.add S.simCoinLen S.simCoinLen) hx hc
    have hn : ∀ {fρ : Word → Word}, CorePolyTimeFn fρ →
        CorePolyTimeFn (fun u => [nonAccWord S (fstWord (fstWord u)) (fρ u)]) := fun hρ =>
      core_notBool (core_accWord V hx (core_simRaw S hx hρ))
    exact (core_andBool (hn (core_slicePoly (.const 0) S.simCoinLen hx hc))
      (core_andBool (hn (core_slicePoly (.const 0) S.simCoinLen hx hc23))
        (hn (core_slicePoly S.simCoinLen S.simCoinLen hx hc23)))).of_eq fun u => rfl
  refine ⟨.add S.simCoinLen (.add S.simCoinLen S.simCoinLen), VA, hVA, fun x => ?_⟩
  have hle : (accSet S x).card ≤ 2 ^ S.simCoinLen.eval x.length :=
    le_trans (Finset.card_le_univ _) (by simp)
  have hpos : (2 ^ S.simCoinLen.eval x.length : ℚ) ≠ 0 := by positivity
  refine (acceptFrac_congr (R₂ := fun _ c =>
    nonAccWord S x (sliceChunk c 0 (S.simCoinLen.eval x.length)) &&
      (nonAccWord S x (sliceChunk (sliceChunk c (S.simCoinLen.eval x.length)
          (S.simCoinLen.eval x.length + S.simCoinLen.eval x.length)) 0
          (S.simCoinLen.eval x.length)) &&
        nonAccWord S x (sliceChunk (sliceChunk c (S.simCoinLen.eval x.length)
          (S.simCoinLen.eval x.length + S.simCoinLen.eval x.length))
          (S.simCoinLen.eval x.length) (S.simCoinLen.eval x.length)))) fun c => ?_).trans
    ((acceptFrac_three_slices (nonAccWord S x) (S.simCoinLen.eval x.length) x).trans ?_)
  · simp only [VA, fstWord_pairWord, sndWord_pairWord]
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨0, Nat.two_pow_pos _⟩, h⟩⟩
  · rw [card_nonAccWord, Nat.cast_sub hle]
    push_cast
    congr 1
    field_simp

/-- Word-level membership test for the padded simulator collision set: the first two `s`-bit blocks
of `e` are simulator coins with equal consistent verifier-coin labels (remaining bits are free). -/
def collWord {V : RoundVerifier 1} (S : PZKSimulator V) (x e : Word) : Bool :=
  let s := S.simCoinLen.eval x.length
  let p := sliceChunk e 0 (s + s)
  !(labelWord V x (S.simRaw x (sliceChunk p 0 s))).isEmpty &&
    (labelWord V x (S.simRaw x (sliceChunk p 0 s)) == labelWord V x (S.simRaw x (sliceChunk p s s)))

/-- `collWord` is certified in `PClass` on `pairWord x e`. -/
theorem pClass_collWord {V : RoundVerifier 1} (S : PZKSimulator V) :
    PClass (fun u => collWord S (fstWord u) (sndWord u)) := by
  have hx := core_fst
  have hp := core_slicePoly (.const 0) (.add S.simCoinLen S.simCoinLen) hx core_snd
  have hl1 := core_labelWord V hx (core_simRaw S hx (core_slicePoly (.const 0) S.simCoinLen hx hp))
  have hl2 := core_labelWord V hx (core_simRaw S hx (core_slicePoly S.simCoinLen S.simCoinLen hx hp))
  exact (core_andBool (core_notBool (core_isNil_of hl1)) (core_eq hl1 hl2)).of_eq fun u => rfl

/-- Combinatorial count of a two-block label-collision test padded with `q` free bits. -/
theorem card_label_collisions (lab : Word → Word) (s q : Nat) :
    (Finset.univ.filter (fun i : Fin (2 ^ ((s + s) + q)) =>
      (!(lab (sliceChunk (sliceChunk (wordOfFin ((s + s) + q) i) 0 (s + s)) 0 s)).isEmpty &&
        (lab (sliceChunk (sliceChunk (wordOfFin ((s + s) + q) i) 0 (s + s)) 0 s) ==
          lab (sliceChunk (sliceChunk (wordOfFin ((s + s) + q) i) 0 (s + s)) s s))) = true)).card =
    (Finset.univ.filter (fun p : Fin (2 ^ s) × Fin (2 ^ s) =>
      (!(lab (wordOfFin s p.1)).isEmpty && (lab (wordOfFin s p.1) == lab (wordOfFin s p.2))) =
        true)).card * 2 ^ q := by
  have h1 := card_filter_join (a := s + s) (b := q) (fun w _ =>
    !(lab (sliceChunk w 0 s)).isEmpty && (lab (sliceChunk w 0 s) == lab (sliceChunk w s s)))
  have h2 := card_filter_join (a := s) (b := s) (fun u v => !(lab u).isEmpty && (lab u == lab v))
  have h3 : (Finset.univ.filter (fun p : Fin (2 ^ (s + s)) × Fin (2 ^ q) =>
      (!(lab (sliceChunk (wordOfFin (s + s) p.1) 0 s)).isEmpty &&
        (lab (sliceChunk (wordOfFin (s + s) p.1) 0 s) ==
          lab (sliceChunk (wordOfFin (s + s) p.1) s s))) = true)) =
      (Finset.univ.filter (fun c : Fin (2 ^ (s + s)) =>
        (!(lab (sliceChunk (wordOfFin (s + s) c) 0 s)).isEmpty &&
          (lab (sliceChunk (wordOfFin (s + s) c) 0 s) ==
            lab (sliceChunk (wordOfFin (s + s) c) s s))) = true)) ×ˢ Finset.univ := by
    ext ⟨c, j⟩
    simp
  rw [h1, h3, Finset.card_product, h2]
  simp

/-- Exact count of the padded collision set: `|simCollisionSet| * 2^q`. -/
theorem card_collWord {V : RoundVerifier 1} (S : PZKSimulator V) (x : Word) :
    (Finset.univ.filter (fun i : Fin (2 ^ ((S.simCoinLen.eval x.length +
        S.simCoinLen.eval x.length) + V.coinLen.eval x.length)) =>
      collWord S x (wordOfFin _ i) = true)).card =
      (simCollisionSet S x).card * 2 ^ V.coinLen.eval x.length := by
  have h3 : (Finset.univ.filter (fun p : Fin (2 ^ S.simCoinLen.eval x.length) ×
      Fin (2 ^ S.simCoinLen.eval x.length) =>
      (!(labelWord V x (S.simRaw x (wordOfFin _ p.1))).isEmpty &&
        (labelWord V x (S.simRaw x (wordOfFin _ p.1)) ==
          labelWord V x (S.simRaw x (wordOfFin _ p.2)))) = true)) = simCollisionSet S x := by
    ext ⟨ρ₁, ρ₂⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, simCollisionSet, labelWord_simRaw]
    cases simConsistent S x ρ₁ <;> cases simConsistent S x ρ₂ <;>
      simp [(wordOfFin_injective _).eq_iff]
  rw [← h3]
  exact card_label_collisions (fun ρW => labelWord V x (S.simRaw x ρW)) _ _

/-- **1-Round Public-Coin Perfect Zero-Knowledge (`InPublicCoinPZK_params c s L`):**
`L` has a 1-round (2-message) public-coin (Arthur–Merlin) honest-verifier interactive proof — the
verifier's only message is its coin tape `r` — with completeness `≥ c`, soundness `≤ s`, and a
polynomial-time simulator aborting with probability `≤ 1/2` whose exact conditional view
distribution equals the real one on every YES-instance. -/
def InPublicCoinPZK_params (c s : ℚ) (L : Lang) : Prop :=
  ∃ (V : RoundVerifier 1) (P : RoundProver V) (S : PZKSimulator V),
    (∀ x rW prevW, V.vMsg x rW prevW = rW) ∧
    ∀ x : Word,
      (L x = true →
        c ≤ acceptProb P x ∧
        (1 : ℚ) / 2 ≤ nonAbortFrac S x ∧
        ∀ r aVec bVec, simCondProb S x r aVec bVec = realProb P x r aVec bVec) ∧
      (L x = false → ∀ P' : RoundProver V, acceptProb P' x ≤ s)

/-- Standard 1-round public-coin `PZK`: completeness `≥ 2/3` and soundness error `≤ 2^(-13)`. -/
def InPublicCoinPZK (L : Lang) : Prop :=
  InPublicCoinPZK_params ((2 : ℚ) / 3) ((1 : ℚ) / 2 ^ 13) L

/-- Every 1-round public-coin `PZK` protocol is in particular a 1-round `PZK` protocol. -/
theorem inPublicCoinPZK_params_subset {c s : ℚ} {L : Lang} (h : InPublicCoinPZK_params c s L) :
    InPZK_k_params 1 c s L := by
  obtain ⟨V, P, S, -, hspec⟩ := h
  exact ⟨V, P, S, hspec⟩

/-- **Collision-Set Lower-Bound Protocol (`am_collision_lower_bound`):**
Instantiating `set_lower_bound_am` on the padded simulator collision set with hash length
`2 * s + 4` gives a public-coin verifier whose acceptance probability lies between
`cnt / (16 * 4^s + cnt)` and `cnt / (16 * 4^s)` for `cnt = |simCollisionSet| * 2^q`. -/
theorem am_collision_lower_bound {V : RoundVerifier 1} (S : PZKSimulator V) :
    ∃ (r m : PolyExpr) (VB : Lang), PClass VB ∧ ∀ x : Word,
      let R : Word → Word → Bool := fun u c =>
        decide (∃ i : Fin (2 ^ m.eval u.length),
          VB (pairWord (pairWord u c) (wordOfFin (m.eval u.length) i)) = true)
      let cnt : ℚ := ((simCollisionSet S x).card : ℚ) * (2 ^ V.coinLen.eval x.length : ℚ)
      let D : ℚ := 16 * (2 ^ S.simCoinLen.eval x.length : ℚ) ^ 2
      cnt / (D + cnt) ≤ acceptFrac R x (r.eval x.length) ∧
      acceptFrac R x (r.eval x.length) ≤ cnt / D := by
  obtain ⟨r, m, VB, hVB, hspec⟩ := set_lower_bound_am
    (.add (.add S.simCoinLen S.simCoinLen) V.coinLen)
    (.add (.add S.simCoinLen S.simCoinLen) (.const 4)) (pClass_collWord S)
  refine ⟨r, m, VB, hVB, fun x => ?_⟩
  have h := hspec x ((simCollisionSet S x).card * 2 ^ V.coinLen.eval x.length) (by
    simp only [fstWord_pairWord, sndWord_pairWord]
    exact card_collWord S x)
  have hD : (2 ^ (PolyExpr.add (.add S.simCoinLen S.simCoinLen) (.const 4)).eval x.length : ℚ) =
      16 * (2 ^ S.simCoinLen.eval x.length : ℚ) ^ 2 := by
    change (2 : ℚ) ^ ((S.simCoinLen.eval x.length + S.simCoinLen.eval x.length) + 4) = _
    rw [pow_add, pow_add]; ring
  intro R cnt D
  simp only [hD] at h
  push_cast at h
  exact h

/-- **Flagship Theorem 1 (`fortnow87_pzk_subset_coAM_publicCoin`, Fortnow 1987, 1-round public-coin
case):** every language with a 1-round public-coin honest-verifier Perfect Zero-Knowledge proof
(completeness `≥ 2/3`, soundness error `≤ 2^(-13)`) lies in `co-AM`.

The `AM` protocol for the complement runs two tests on the simulator `S` and accepts if either
passes: (A) three random simulator coins all fail to produce an accepting verifier-consistent view
(amplified by `am_amplify_promise`), or (B) Merlin wins the Goldwasser–Sipser hash lower-bound
protocol on the padded collision set `{(ρ₁, ρ₂) | r(ρ₁) = r(ρ₂)} × {0,1}^q`. On YES-instances the
simulated verifier coins are exactly uniform, so collisions are rare (`≤ 4^s / 2^q`) and accepting
views are frequent; on NO-instances soundness against the simulator-derived prover `simProver S`
forces either few accepting views or `≥ 128 * 4^s / 2^q` collisions (`publicCoin_collision_gap`). -/
theorem fortnow87_pzk_subset_coAM_publicCoin {L : Lang} (hL : InPublicCoinPZK L) : InCoAM L := by
  obtain ⟨V, P, S, hpub, hspec⟩ := hL
  obtain ⟨rA, VA, hVA, hA⟩ := am_three_sample_nonaccepting S
  obtain ⟨rA', mA', VA', hVA', -, hA'⟩ := am_amplify_promise rA (.const 0) hVA (.const 3)
  obtain ⟨rB, mB, VB, hVB, hB⟩ := am_collision_lower_bound S
  refine am_of_three_protocols (L := fun x => !L x) (r₁ := rA') (m₁ := mA') (r₂ := rB) (m₂ := mB)
    (r₃ := rB) (m₃ := mB) hVA' hVB hVB fun x => ?_
  intro R₁ R₂ R₃
  obtain ⟨hAyes, hAno⟩ := hA' x
  obtain ⟨hBlo, hBhi⟩ := hB x
  rw [hA x] at hAyes hAno
  have hX : (0 : ℚ) < (2 ^ S.simCoinLen.eval x.length : ℚ) := by positivity
  have hQ : (0 : ℚ) < (2 ^ V.coinLen.eval x.length : ℚ) := by positivity
  have haccLe : ((accSet S x).card : ℚ) ≤ (2 ^ S.simCoinLen.eval x.length : ℚ) := by
    exact_mod_cast le_trans (Finset.card_le_univ (accSet S x)) (by simp)
  have hgap := publicCoin_collision_gap hpub S x
  cases hLx : L x with
  | false =>
      refine ⟨fun _ => ?_, fun h => by simp at h⟩
      have hsound := (hspec x).2 hLx (simProver S)
      by_cases hacc : (2 ^ S.simCoinLen.eval x.length : ℚ) / 8 ≤ ((accSet S x).card : ℚ)
      · right; left
        have hcoll := hgap.2 ((1 : ℚ) / 2 ^ 13) (by positivity) hsound hacc
        rw [div_le_iff₀ (by positivity)] at hcoll
        refine le_trans ?_ hBlo
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      · left
        push Not at hacc
        have hf : ((accSet S x).card : ℚ) / (2 ^ S.simCoinLen.eval x.length : ℚ) ≤ 1 / 8 := by
          rw [div_le_iff₀ hX]; linarith
        refine le_trans (by norm_num [PolyExpr.eval]) (hAyes ?_)
        calc (2 : ℚ) / 3 ≤ (7 / 8) ^ 3 := by norm_num
          _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  | true =>
      refine ⟨fun h => by simp at h, fun _ => ?_⟩
      obtain ⟨hc, hNA, hMatch⟩ := (hspec x).1 hLx
      have hmass := card_accSet_ge_on_yes hNA hMatch
      have hN : (2 ^ S.simCoinLen.eval x.length : ℚ) / 2 ≤ ((nonAbortSet S x).card : ℚ) := by
        unfold nonAbortFrac at hNA
        rw [le_div_iff₀ hX] at hNA
        linarith
      have hf : (1 : ℚ) / 3 ≤
          ((accSet S x).card : ℚ) / (2 ^ S.simCoinLen.eval x.length : ℚ) := by
        rw [le_div_iff₀ hX]; nlinarith
      have hf1 : ((accSet S x).card : ℚ) / (2 ^ S.simCoinLen.eval x.length : ℚ) ≤ 1 :=
        (div_le_one hX).mpr haccLe
      have hAle : (1 - ((accSet S x).card : ℚ) / (2 ^ S.simCoinLen.eval x.length : ℚ)) ^ 3 ≤
          (1 : ℚ) / 3 :=
        calc _ ≤ ((2 : ℚ) / 3) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
          _ ≤ (1 : ℚ) / 3 := by norm_num
      have hcollY := hgap.1 P hNA hMatch
      rw [le_div_iff₀ hQ] at hcollY
      have hB12 : acceptFrac R₂ x (rB.eval x.length) ≤ (1 : ℚ) / 12 := by
        refine le_trans hBhi ?_
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      exact ⟨le_trans (hAno hAle) (by norm_num [PolyExpr.eval]), hB12, hB12⟩

/-- For a 1-round public-coin verifier, the acceptance probability of any prover is at most the
fraction of coin tapes `r` for which *some* reply is accepted, and some deterministic prover
attains that fraction exactly. -/
theorem publicCoin_acceptProb_vs_good_coins {V : RoundVerifier 1}
    (hpub : ∀ x rW prevW, V.vMsg x rW prevW = rW) (x : Word) :
    let G : Finset (Fin (2 ^ V.coinLen.eval x.length)) := Finset.univ.filter (fun r =>
      ∃ b : Fin (2 ^ V.msgLen.eval x.length), verifierAccepts V x r (fun _ => b) = true)
    (∀ P : RoundProver V, acceptProb P x ≤ (G.card : ℚ) / (2 ^ V.coinLen.eval x.length : ℚ)) ∧
    (∃ P : RoundProver V, acceptProb P x = (G.card : ℚ) / (2 ^ V.coinLen.eval x.length : ℚ)) := by
  classical
  intro G
  have hqpos : (0 : ℚ) < (2 ^ V.coinLen.eval x.length : ℚ) := by positivity
  have hfun : ∀ bVec : Fin 1 → Fin (2 ^ V.msgLen.eval x.length), (fun _ => bVec 0) = bVec :=
    fun bVec => funext fun j => by rw [Subsingleton.elim j 0]
  constructor
  · intro P
    have hrow : ∀ r : Fin (2 ^ V.coinLen.eval x.length),
        (∑ bVec : Fin 1 → Fin (2 ^ V.msgLen.eval x.length),
          if verifierAccepts V x r bVec = true then
            realProb P x r (realTranscript V x r bVec) bVec else 0) ≤
        if r ∈ G then (1 : ℚ) / (2 ^ V.coinLen.eval x.length : ℚ) else 0 := by
      intro r
      by_cases hr : r ∈ G
      · simp only [hr, ↓reduceIte]
        calc _ ≤ ∑ bVec : Fin 1 → Fin (2 ^ V.msgLen.eval x.length),
              realProb P x r (realTranscript V x r bVec) bVec :=
              Finset.sum_le_sum fun bVec _ => by
                split_ifs
                · exact le_rfl
                · exact realProb_nonneg P x r _ bVec
          _ = (∑ bVec : Fin 1 → Fin (2 ^ V.msgLen.eval x.length),
                proverPathProb P x (realTranscript V x r bVec) bVec) /
                (2 ^ V.coinLen.eval x.length : ℚ) := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun bVec _ => ?_
              simp [realProb, verifierConsistent]
          _ = _ := by rw [sum_proverPathProb_realTranscript]
      · simp only [hr, ↓reduceIte]
        refine le_of_eq (Finset.sum_eq_zero fun bVec _ => ?_)
        have hna : ¬(verifierAccepts V x r bVec = true) := fun hacc =>
          hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, bVec 0, by rw [hfun]; exact hacc⟩)
        simp [hna]
    unfold acceptProb
    calc _ ≤ ∑ r : Fin (2 ^ V.coinLen.eval x.length),
          (if r ∈ G then (1 : ℚ) / (2 ^ V.coinLen.eval x.length : ℚ) else 0) :=
          Finset.sum_le_sum fun r _ => hrow r
      _ = _ := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hG : Finset.univ.filter (fun r => r ∈ G) = G := by ext r; simp
          rw [hG]; ring
  · let β : (x' : Word) → Word → Fin (2 ^ V.msgLen.eval x'.length) := fun x' a =>
      if h : ∃ b : Fin (2 ^ V.msgLen.eval x'.length), ∃ r : Fin (2 ^ V.coinLen.eval x'.length),
          wordOfFin _ r = a ∧ verifierAccepts V x' r (fun _ => b) = true
      then Classical.choose h else ⟨0, Nat.two_pow_pos _⟩
    let P : RoundProver V :=
      { prob := fun x' _ _ a b => if b = β x' a then 1 else 0
        prob_nonneg := fun _ _ _ _ _ => by split_ifs <;> norm_num
        prob_sum_one := fun _ _ _ _ => by rw [Finset.sum_ite_eq']; simp }
    refine ⟨P, ?_⟩
    have hβ : ∀ r : Fin (2 ^ V.coinLen.eval x.length),
        verifierAccepts V x r (fun _ => β x (wordOfFin _ r)) = true ↔ r ∈ G := by
      intro r
      constructor
      · intro hacc
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, _, hacc⟩
      · intro hr
        obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hr).2
        have hex : ∃ b : Fin (2 ^ V.msgLen.eval x.length), ∃ r' : Fin (2 ^ V.coinLen.eval x.length),
            wordOfFin _ r' = wordOfFin _ r ∧ verifierAccepts V x r' (fun _ => b) = true :=
          ⟨b, r, rfl, hb⟩
        obtain ⟨r', hr', hacc⟩ := Classical.choose_spec hex
        have hrr : r' = r := wordOfFin_injective _ hr'
        have hβeq : β x (wordOfFin _ r) = Classical.choose hex := by
          simp only [β, hex, ↓reduceDIte]
        rw [hβeq]
        exact hrr ▸ hacc
    have hrow : ∀ r : Fin (2 ^ V.coinLen.eval x.length),
        (∑ bVec : Fin 1 → Fin (2 ^ V.msgLen.eval x.length),
          if verifierAccepts V x r bVec = true then
            realProb P x r (realTranscript V x r bVec) bVec else 0) =
        if r ∈ G then (1 : ℚ) / (2 ^ V.coinLen.eval x.length : ℚ) else 0 := by
      intro r
      have hpath : ∀ bVec : Fin 1 → Fin (2 ^ V.msgLen.eval x.length),
          realProb P x r (realTranscript V x r bVec) bVec =
            if bVec 0 = β x (wordOfFin _ r) then (1 : ℚ) / (2 ^ V.coinLen.eval x.length : ℚ)
            else 0 := by
        intro bVec
        simp only [realProb, verifierConsistent, ↓reduceIte, proverPathProb, Fin.prod_univ_one, P,
          realTranscript, hpub]
        split_ifs <;> simp
      rw [Finset.sum_eq_single (fun _ => β x (wordOfFin _ r))]
      · rw [hpath]
        by_cases hr : r ∈ G
        · simp only [(hβ r).mpr hr, hr, ↓reduceIte]
        · have hna : ¬(verifierAccepts V x r (fun _ => β x (wordOfFin _ r)) = true) :=
            fun h => hr ((hβ r).mp h)
          simp [hna, hr]
      · intro bVec _ hne
        have hb0 : bVec 0 ≠ β x (wordOfFin _ r) := fun h => hne (by rw [← hfun bVec, h])
        rw [hpath]
        simp only [hb0, ↓reduceIte, ite_self]
      · intro h; exact absurd (Finset.mem_univ _) h
    unfold acceptProb
    rw [Finset.sum_congr rfl fun r _ => hrow r, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul]
    have hG : Finset.univ.filter (fun r => r ∈ G) = G := by ext r; simp
    rw [hG]; ring

/-- **1-Round Public-Coin `PZK ⊆ AM` (`inPublicCoinPZK_subset_inAM`):** the public-coin protocol
itself is an Arthur–Merlin proof: Arthur sends the coin tape and accepts iff Merlin supplies an
accepted reply. Completeness `≥ 2/3` and soundness `≤ 2^(-13) ≤ 1/3` carry over because the
acceptance probability of the best prover equals the fraction of coin tapes with an accepted
reply. -/
theorem inPublicCoinPZK_subset_inAM {L : Lang} (hL : InPublicCoinPZK L) : InAM L := by
  obtain ⟨V, P, S, hpub, hspec⟩ := hL
  let VA : Lang := fun u =>
    V.vAccept (fstWord (fstWord u)) (sndWord (fstWord u)) (true :: pairWord (sndWord u) [])
  have hVA : PClass VA :=
    (core_comp V.vAccept_poly (core_pair (core_pair (core_fst_of core_fst) (core_snd_of core_fst))
      (core_consBit_of (core_pair core_snd (core_const [])) true))).of_eq fun u => by
      simp only [fstWord_pairWord, sndWord_pairWord, VA]
  refine ⟨V.coinLen, V.msgLen, VA, hVA, fun x => ?_⟩
  intro R
  obtain ⟨hup, P', hP'⟩ := publicCoin_acceptProb_vs_good_coins hpub x
  have hfrac : acceptFrac R x (V.coinLen.eval x.length) =
      ((Finset.univ.filter (fun r : Fin (2 ^ V.coinLen.eval x.length) =>
        ∃ b : Fin (2 ^ V.msgLen.eval x.length), verifierAccepts V x r (fun _ => b) = true)).card : ℚ) /
        (2 ^ V.coinLen.eval x.length : ℚ) := by
    have hset : Finset.univ.filter (fun c : Fin (2 ^ V.coinLen.eval x.length) =>
        R x (wordOfFin (V.coinLen.eval x.length) c) = true) =
        Finset.univ.filter (fun r : Fin (2 ^ V.coinLen.eval x.length) =>
          ∃ b : Fin (2 ^ V.msgLen.eval x.length), verifierAccepts V x r (fun _ => b) = true) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R, VA, decide_eq_true_eq,
        fstWord_pairWord, sndWord_pairWord, verifierAccepts, allProverWords, encodeWordList,
        List.ofFn_succ, List.ofFn_zero]
    unfold acceptFrac
    rw [hset]
  rw [hfrac]
  constructor
  · intro hx
    exact le_trans ((hspec x).1 hx).1 (hup P)
  · intro hx
    rw [← hP']
    exact le_trans ((hspec x).2 hx P') (by norm_num)

/-- **1-Round Public-Coin `PZK ⊆ AM ∩ co-AM` (`fortnow87_pzk_subset_am_inter_coAM_publicCoin`):**
combining the trivial `AM` membership with Flagship Theorem 1, every language with a 1-round
public-coin honest-verifier Perfect Zero-Knowledge proof lies in `AM ∩ co-AM`. -/
theorem fortnow87_pzk_subset_am_inter_coAM_publicCoin {L : Lang} (hL : InPublicCoinPZK L) :
    InAM L ∧ InCoAM L :=
  ⟨inPublicCoinPZK_subset_inAM hL, fortnow87_pzk_subset_coAM_publicCoin hL⟩

/-- **General `k`-Round Entropy-Difference Dichotomy (`fortnow87_pzk_entropy_difference_gap`):**
For every `k`-round honest-verifier `PZK` protocol `(P, V, S)` for `L` with soundness error
`≤ 2^(-36)`, the two simulator-derived samplers `samplerX S x` and `samplerY S x` have equal Shannon
entropy on every YES-instance, whereas on every NO-instance either fewer than `1/4` of the simulator
coins are verifier-consistent, or more than `1/8` are consistent but rejecting, or
`H(samplerX) - H(samplerY) ≥ 4` bits. Deciding this dichotomy by an `AM` protocol for general
private-coin protocols needs set upper-bound protocols and is outside this module. -/
theorem fortnow87_pzk_entropy_difference_gap {k : Nat} {c : ℚ} {L : Lang}
    (hL : InPZK_k_params k c ((1 : ℚ) / 2 ^ 36) L) :
    ∃ (V : RoundVerifier k) (S : PZKSimulator V), ∀ x : Word,
      (L x = true → shannonEntropy (samplerX S x) = shannonEntropy (samplerY S x)) ∧
      (L x = false → consistentFrac S x < (1 : ℚ) / 4 ∨ (1 : ℚ) / 8 < badConsistentFrac S x ∨
        (4 : ℝ) ≤ shannonEntropy (samplerX S x) - shannonEntropy (samplerY S x)) := by
  obtain ⟨V, P, S, hspec⟩ := hL
  refine ⟨V, S, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · obtain ⟨-, hNA, hMatch⟩ := (hspec x).1 hx
    exact fortnow87_entropy_eq_on_yes hNA hMatch
  · by_cases hC : (1 : ℚ) / 4 ≤ consistentFrac S x
    · by_cases hB : badConsistentFrac S x ≤ (1 : ℚ) / 8
      · exact Or.inr (Or.inr
          (fortnow87_entropy_gap_on_no S x ((hspec x).2 hx (simProver S)) hC hB))
      · exact Or.inr (Or.inl (lt_of_not_ge hB))
    · exact Or.inl (lt_of_not_ge hC)

/-! ## Section 4: Lautemann Shift-Covering (`co-AM ⊆ Σ_2^P`) and `PH` Collapse -/

/-- Arithmetic bound for Lautemann shift-covering: `12 * (r + 8) * r + 1 < 2 ^ (r + 8)` for all `r`. -/
theorem lautemann_shift_bound (r : Nat) : 12 * (r + 8) * r + 1 < 2 ^ (r + 8) := by
  induction r with
  | zero => decide
  | succ r ih =>
      rcases r with _ | _ | r'
      · decide
      · decide
      · have h1 : 12 * (r' + 3 + 8) * (r' + 3) + 1 ≤ 2 * (12 * (r' + 2 + 8) * (r' + 2) + 1) := by
          nlinarith
        have h2 : 2 ^ (r' + 3 + 8) = 2 * 2 ^ (r' + 2 + 8) := by
          rw [show r' + 3 + 8 = (r' + 2 + 8) + 1 by omega, pow_succ, Nat.mul_comm]
        rw [h2]
        exact Nat.lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_pos_left ih (by norm_num))

/-- **Lautemann Shift-Covering (`fortnow87_coAM_subset_sigma2`):**
Every `co-AM` language lies in `Σ_2^P` (`InCoAM L → InSigma2 L`). -/
theorem fortnow87_coAM_subset_sigma2 {L : Lang} (hL : InCoAM L) : InSigma2 L := by
  rcases hL with ⟨r₀, m₀, V₀, hV₀, hspec₀⟩
  rcases am_amplify_promise r₀ m₀ hV₀ (.add r₀ (.const 7)) with ⟨r', m', V', hV', hr'_eq, hspec'⟩
  let tPoly : PolyExpr := .add r' (.const 1)
  let m1 : PolyExpr := .mul tPoly r'
  let pLen1 : PolyExpr := PolyExpr.pairLen m1
  let m2 : PolyExpr := .add r' (.mul tPoly m')
  -- `B(pairWord x sW)` is `∀ uw (|uw| = m2(|x|)), ∃ j < t(|x|), ¬V'(x, u ⊕ s_j, w_j)`.
  let Vshift : Lang := fun q =>
    let xu := fstWord (fstWord q)
    let sj := sndWord (fstWord q)
    let wj := sndWord q
    !V' (pairWord (pairWord (fstWord xu) (xorWords (sndWord xu) sj)) wj)
  have hVshift : PClass Vshift := by
    have hxu := core_fst_of core_fst
    have hsj := core_snd_of core_fst
    have hwj := core_snd
    have hxor := core_xorWords (core_snd_of hxu) hsj
    have hVc : CorePolyTimeFn (fun q =>
        [V' (pairWord (pairWord (fstWord (fstWord (fstWord q)))
          (xorWords (sndWord (fstWord (fstWord q))) (sndWord (fstWord q)))) (sndWord q))]) :=
      core_comp hV' (core_pair (core_pair (core_fst_of hxu) hxor) hwj)
    exact (core_notBool hVc).of_eq fun _ => rfl
  let A : Lang := fun p =>
    let xs := fstWord p
    let uw := sndWord p
    let x := fstWord xs
    let sW := sndWord xs
    let rL := r'.eval x.length
    let mL := m'.eval x.length
    let tL := tPoly.eval x.length
    let u := sliceChunk uw 0 rL
    let wVec := sliceChunk uw rL (tL * mL)
    decide (1 ≤ (Finset.univ.filter (fun j : Fin tL =>
      Vshift (pairWord (pairWord (pairWord x u) (sliceChunk sW (j.val * rL) rL))
        (sliceChunk wVec (j.val * mL) mL)) = true)).card)
  have hA : PClass A := by
    have hxs := core_fst
    have huw := core_snd
    have hx := core_fst_of hxs
    have hsW := core_snd_of hxs
    have hr := core_comp (core_polyExpr_unary r') hx
    have hm := core_comp (core_polyExpr_unary m') hx
    have ht := core_comp (core_polyExpr_unary tPoly) hx
    have htm := core_comp (core_polyExpr_unary (.mul tPoly m')) hx
    have hu : CorePolyTimeFn (fun p =>
        sliceChunk (sndWord p) 0 (r'.eval (fstWord (fstWord p)).length)) :=
      (core_sliceChunk huw (core_const []) hr).of_eq fun p => by simp [unaryWord_length]
    have hwVec : CorePolyTimeFn (fun p =>
        sliceChunk (sndWord p) (r'.eval (fstWord (fstWord p)).length)
          (tPoly.eval (fstWord (fstWord p)).length * m'.eval (fstWord (fstWord p)).length)) :=
      (core_sliceChunk huw hr htm).of_eq fun p => by simp [PolyExpr.eval, unaryWord_length]
    refine (core_parCountGe hVshift ht (core_const [true]) hr hm (core_pair hx hu) hsW hwVec).of_eq
      fun p => ?_
    exact decide_le_finFilter_congr
      (P := fun k => Vshift (pairWord (pairWord (pairWord (fstWord (fstWord p))
        (sliceChunk (sndWord p) 0 (r'.eval (fstWord (fstWord p)).length)))
        (sliceChunk (sndWord (fstWord p)) (k * (unaryWord (r'.eval (fstWord (fstWord p)).length)).length)
          (unaryWord (r'.eval (fstWord (fstWord p)).length)).length))
        (sliceChunk (sliceChunk (sndWord p) (r'.eval (fstWord (fstWord p)).length)
            (tPoly.eval (fstWord (fstWord p)).length * m'.eval (fstWord (fstWord p)).length))
          (k * (unaryWord (m'.eval (fstWord (fstWord p)).length)).length)
          (unaryWord (m'.eval (fstWord (fstWord p)).length)).length)))
      (Q := fun k => Vshift (pairWord (pairWord (pairWord (fstWord (fstWord p))
        (sliceChunk (sndWord p) 0 (r'.eval (fstWord (fstWord p)).length)))
        (sliceChunk (sndWord (fstWord p)) (k * r'.eval (fstWord (fstWord p)).length)
          (r'.eval (fstWord (fstWord p)).length)))
        (sliceChunk (sliceChunk (sndWord p) (r'.eval (fstWord (fstWord p)).length)
            (tPoly.eval (fstWord (fstWord p)).length * m'.eval (fstWord (fstWord p)).length))
          (k * m'.eval (fstWord (fstWord p)).length)
          (m'.eval (fstWord (fstWord p)).length))))
      (unaryWord_length _) rfl fun k => by simp only [unaryWord_length]
  let B : Lang := fun xs =>
    decide (∀ i : Fin (2 ^ m2.eval xs.length),
      A (pairWord xs (wordOfFin (m2.eval xs.length) i)) = true)
  have hB : InPiK 1 B := by
    refine ⟨m2, A, hA, fun xs => ?_⟩
    simp only [B, decide_eq_true_eq]
    constructor
    · intro hall uw huw
      have h1 := hall (finOfWord (m2.eval xs.length) uw huw)
      rwa [wordOfFin_finOfWord] at h1
    · intro hall i; exact hall (wordOfFin _ i) (wordOfFin_length _ i)
  refine ⟨m1, B, hB, fun x => ?_⟩
  let R := r'.eval x.length
  let M := m'.eval x.length
  let T := tPoly.eval x.length
  have hT_eq : T = R + 1 := by simp [T, tPoly, R, PolyExpr.eval]
  have hm1_eq : m1.eval x.length = T * R := by simp [m1, T, R, PolyExpr.eval]
  let R' : Word → Word → Bool := fun u c =>
    decide (∃ i : Fin (2 ^ m'.eval u.length),
      V' (pairWord (pairWord u c) (wordOfFin (m'.eval u.length) i)) = true)
  let G : Finset (Fin (2 ^ R)) :=
    Finset.univ.filter (fun c : Fin (2 ^ R) => R' x (wordOfFin R c) = true)
  have hG_frac : (G.card : ℚ) / (2 ^ R : ℚ) = acceptFrac R' x R := rfl
  -- Exact equivalence of `∀ uw (|uw| = m2(|pairWord x sW|)), A(pairWord (pairWord x sW) uw) = true`
  -- with shift-covering `∀ u : Fin (2^R), ∃ j : Fin T, xorFin R u (s j) ∉ G`!
  have hcover_iff : ∀ s : Fin T → Fin (2 ^ R),
      let sW := wordOfFin (T * R) ((tupleCoinEquiv T R).symm s)
      (∀ uw : Word, uw.length = m2.eval (pairWord x sW).length →
        A (pairWord (pairWord x sW) uw) = true) ↔
      (∀ u : Fin (2 ^ R), ∃ j : Fin T, xorFin R u (s j) ∉ G) := by
    intro s sW
    have hsSlice : ∀ j : Fin T, sliceChunk sW (j.val * R) R = wordOfFin R (s j) := fun j => by
      have h1 := wordOfFin_tupleCoinEquiv T R ((tupleCoinEquiv T R).symm s) j
      simpa [sW] using h1.symm
    have hlen_ge : x.length ≤ (pairWord x sW).length := by rw [pairWord_length]; omega
    have hm2_ge : R + T * M ≤ m2.eval (pairWord x sW).length := by
      have h1 := m2.eval_mono hlen_ge
      simpa [m2, R, T, M, PolyExpr.eval] using h1
    constructor
    · intro hall u
      by_contra hnone
      push Not at hnone
      -- For every `j : Fin T`, `xorFin R u (s j) ∈ G`, so pick a witness `wVec j : Fin (2 ^ M)`.
      have hwEx : ∀ j : Fin T, ∃ i : Fin (2 ^ M),
          V' (pairWord (pairWord x (xorWords (wordOfFin R u) (wordOfFin R (s j))))
            (wordOfFin M i)) = true := by
        intro j
        have hmem := hnone j
        simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, R', decide_eq_true_eq,
          xorFin, wordOfFin_finOfWord] at hmem
        exact hmem
      let wTup : Fin T → Fin (2 ^ M) := fun j => Classical.choose (hwEx j)
      let wAll : Word := wordOfFin (T * M) ((tupleCoinEquiv T M).symm wTup)
      let padLen := m2.eval (pairWord x sW).length - (R + T * M)
      let uw : Word := wordOfFin R u ++ wAll ++ List.replicate padLen false
      have huwLen : uw.length = m2.eval (pairWord x sW).length := by
        simp only [uw, wAll, List.length_append, wordOfFin_length, List.length_replicate, padLen]
        omega
      have hA_eq : A (pairWord (pairWord x sW) uw) =
          decide (1 ≤ (Finset.univ.filter (fun j : Fin T =>
            Vshift (pairWord (pairWord (pairWord x (sliceChunk uw 0 R))
                (sliceChunk sW (j.val * R) R))
              (sliceChunk (sliceChunk uw R (T * M)) (j.val * M) M)) = true)).card) :=
        List.head_eq_of_cons_eq (decide_le_finFilter_congr
          (P := fun k => Vshift (pairWord (pairWord
            (pairWord (fstWord (fstWord (pairWord (pairWord x sW) uw)))
              (sliceChunk (sndWord (pairWord (pairWord x sW) uw)) 0
                (r'.eval (fstWord (fstWord (pairWord (pairWord x sW) uw))).length)))
            (sliceChunk (sndWord (fstWord (pairWord (pairWord x sW) uw)))
              (k * r'.eval (fstWord (fstWord (pairWord (pairWord x sW) uw))).length)
              (r'.eval (fstWord (fstWord (pairWord (pairWord x sW) uw))).length)))
            (sliceChunk (sliceChunk (sndWord (pairWord (pairWord x sW) uw))
              (r'.eval (fstWord (fstWord (pairWord (pairWord x sW) uw))).length)
              (tPoly.eval (fstWord (fstWord (pairWord (pairWord x sW) uw))).length *
                m'.eval (fstWord (fstWord (pairWord (pairWord x sW) uw))).length))
              (k * m'.eval (fstWord (fstWord (pairWord (pairWord x sW) uw))).length)
              (m'.eval (fstWord (fstWord (pairWord (pairWord x sW) uw))).length))))
          (Q := fun k => Vshift (pairWord (pairWord (pairWord x (sliceChunk uw 0 R))
              (sliceChunk sW (k * R) R))
            (sliceChunk (sliceChunk uw R (T * M)) (k * M) M)))
          (by simp only [fstWord_pairWord, T]) rfl
          (fun k => by simp only [fstWord_pairWord, sndWord_pairWord, R, M, T]))
      have hAtrue := hall uw huwLen
      rw [hA_eq, decide_eq_true_eq] at hAtrue
      have hcard_pos : 0 < (Finset.univ.filter (fun j : Fin T =>
          Vshift (pairWord (pairWord (pairWord x (sliceChunk uw 0 R))
              (sliceChunk sW (j.val * R) R))
            (sliceChunk (sliceChunk uw R (T * M)) (j.val * M) M)) = true)).card :=
        Nat.lt_of_lt_of_le Nat.zero_lt_one hAtrue
      rcases Finset.card_pos.mp hcard_pos with ⟨j, hj⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Vshift, fstWord_pairWord,
        sndWord_pairWord, hsSlice] at hj
      have huSlice : sliceChunk uw 0 R = wordOfFin R u := by
        simp [sliceChunk, uw, List.append_assoc, List.take_left' (wordOfFin_length R u)]
      have hwAllSlice : sliceChunk uw R (T * M) = wAll := by
        have hwLen' : wAll.length = T * M := wordOfFin_length (T * M) _
        simp only [sliceChunk, uw, List.append_assoc, List.drop_left' (wordOfFin_length R u),
          List.take_left' hwLen']
      have hwjSlice : sliceChunk wAll (j.val * M) M = wordOfFin M (wTup j) := by
        have h1 := wordOfFin_tupleCoinEquiv T M ((tupleCoinEquiv T M).symm wTup) j
        simpa [wAll] using h1.symm
      rw [huSlice, hwAllSlice, hwjSlice] at hj
      have hspec_j := Classical.choose_spec (hwEx j)
      change V' (pairWord (pairWord x (xorWords (wordOfFin R u) (wordOfFin R (s j))))
        (wordOfFin M (wTup j))) = true at hspec_j
      rw [hspec_j] at hj; cases hj
    · intro hcov uw huwLen
      have huLen : (sliceChunk uw 0 R).length = R := by
        simp only [sliceChunk, List.drop_zero, List.length_take]; omega
      let u : Fin (2 ^ R) := finOfWord R (sliceChunk uw 0 R) huLen
      rcases hcov u with ⟨j, hjNotG⟩
      have hA_eq : A (pairWord (pairWord x sW) uw) =
          decide (1 ≤ (Finset.univ.filter (fun j' : Fin T =>
            Vshift (pairWord (pairWord (pairWord x (sliceChunk uw 0 R))
                (sliceChunk sW (j'.val * R) R))
              (sliceChunk (sliceChunk uw R (T * M)) (j'.val * M) M)) = true)).card) :=
        List.head_eq_of_cons_eq (decide_le_finFilter_congr
          (P := fun k => Vshift (pairWord (pairWord
            (pairWord (fstWord (fstWord (pairWord (pairWord x sW) uw)))
              (sliceChunk (sndWord (pairWord (pairWord x sW) uw)) 0
                (r'.eval (fstWord (fstWord (pairWord (pairWord x sW) uw))).length)))
            (sliceChunk (sndWord (fstWord (pairWord (pairWord x sW) uw)))
              (k * r'.eval (fstWord (fstWord (pairWord (pairWord x sW) uw))).length)
              (r'.eval (fstWord (fstWord (pairWord (pairWord x sW) uw))).length)))
            (sliceChunk (sliceChunk (sndWord (pairWord (pairWord x sW) uw))
              (r'.eval (fstWord (fstWord (pairWord (pairWord x sW) uw))).length)
              (tPoly.eval (fstWord (fstWord (pairWord (pairWord x sW) uw))).length *
                m'.eval (fstWord (fstWord (pairWord (pairWord x sW) uw))).length))
              (k * m'.eval (fstWord (fstWord (pairWord (pairWord x sW) uw))).length)
              (m'.eval (fstWord (fstWord (pairWord (pairWord x sW) uw))).length))))
          (Q := fun k => Vshift (pairWord (pairWord (pairWord x (sliceChunk uw 0 R))
              (sliceChunk sW (k * R) R))
            (sliceChunk (sliceChunk uw R (T * M)) (k * M) M)))
          (by simp only [fstWord_pairWord, T]) rfl
          (fun k => by simp only [fstWord_pairWord, sndWord_pairWord, R, M, T]))
      rw [hA_eq, decide_eq_true_eq]
      have hmem : j ∈ Finset.univ.filter (fun j' : Fin T =>
          Vshift (pairWord (pairWord (pairWord x (sliceChunk uw 0 R))
              (sliceChunk sW (j'.val * R) R))
            (sliceChunk (sliceChunk uw R (T * M)) (j'.val * M) M)) = true) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Vshift, fstWord_pairWord,
          sndWord_pairWord, hsSlice]
        have hwjLen : (sliceChunk (sliceChunk uw R (T * M)) (j.val * M) M).length = M := by
          have hjlt : j.val + 1 ≤ T := j.isLt
          have hmul : j.val * M + M ≤ T * M := by
            calc
              j.val * M + M = (j.val + 1) * M := by ring
              _ ≤ T * M := Nat.mul_le_mul_right M hjlt
          simp only [sliceChunk, List.length_take, List.length_drop]
          omega
        let wi : Fin (2 ^ M) := finOfWord M _ hwjLen
        have hwi : wordOfFin M wi = sliceChunk (sliceChunk uw R (T * M)) (j.val * M) M :=
          wordOfFin_finOfWord _ _ hwjLen
        have huw_eq : wordOfFin R u = sliceChunk uw 0 R := wordOfFin_finOfWord _ _ huLen
        have hfalse : V' (pairWord (pairWord x (xorWords (sliceChunk uw 0 R) (wordOfFin R (s j))))
            (sliceChunk (sliceChunk uw R (T * M)) (j.val * M) M)) = false := by
          cases hv : V' (pairWord (pairWord x (xorWords (sliceChunk uw 0 R) (wordOfFin R (s j))))
              (sliceChunk (sliceChunk uw R (T * M)) (j.val * M) M)) with
          | false => rfl
          | true =>
              exfalso
              apply hjNotG
              simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, R', decide_eq_true_eq,
                xorFin, wordOfFin_finOfWord, huw_eq]
              exact ⟨wi, by rw [hwi]; exact hv⟩
        rw [hfalse]; rfl
      exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨j, hmem⟩)
  -- Equivalence between `∃ sW (|sW| = m1(|x|)), B(pairWord x sW)` and `∃ s, ∀ u, ∃ j, u ⊕ s j ∉ G`.
  have hex_iff : (∃ sW : Word, sW.length = m1.eval x.length ∧ B (pairWord x sW) = true) ↔
      (∃ s : Fin T → Fin (2 ^ R), ∀ u : Fin (2 ^ R), ∃ j : Fin T, xorFin R u (s j) ∉ G) := by
    constructor
    · rintro ⟨sW, hsLen, hBs⟩
      have hBs' : ∀ uw : Word, uw.length = m2.eval (pairWord x sW).length →
          A (pairWord (pairWord x sW) uw) = true := by
        simp only [B, decide_eq_true_eq] at hBs
        intro uw huw; have h1 := hBs (finOfWord _ uw huw); rwa [wordOfFin_finOfWord] at h1
      let sIdx : Fin (2 ^ (T * R)) := finOfWord (T * R) sW (by rw [← hm1_eq]; exact hsLen)
      let s : Fin T → Fin (2 ^ R) := tupleCoinEquiv T R sIdx
      have hsW_eq : wordOfFin (T * R) ((tupleCoinEquiv T R).symm s) = sW := by
        simp only [s, Equiv.symm_apply_apply, sIdx, wordOfFin_finOfWord]
      refine ⟨s, (hcover_iff s).mp ?_⟩
      simpa only [hsW_eq] using hBs'
    · rintro ⟨s, hcov⟩
      let sW := wordOfFin (T * R) ((tupleCoinEquiv T R).symm s)
      refine ⟨sW, by rw [hm1_eq, wordOfFin_length], ?_⟩
      simp only [B, decide_eq_true_eq]
      intro i
      exact (hcover_iff s).mpr hcov (wordOfFin _ i) (wordOfFin_length _ i)
  rw [hex_iff]
  have hshift_card : ∀ u : Fin (2 ^ R),
      (Finset.univ.filter (fun s : Fin (2 ^ R) => xorFin R u s ∈ G)).card = G.card := by
    intro u
    let invU : Fin (2 ^ R) ≃ Fin (2 ^ R) :=
      { toFun := fun s => xorFin R u s
        invFun := fun s => xorFin R u s
        left_inv := fun s => by
          apply wordOfFin_injective
          simp only [xorFin, wordOfFin_finOfWord]
          rw [xorWords_comm (wordOfFin R u), xorWords_comm (wordOfFin R u),
            xorWords_self_cancel (by simp)]
        right_inv := fun s => by
          apply wordOfFin_injective
          simp only [xorFin, wordOfFin_finOfWord]
          rw [xorWords_comm (wordOfFin R u), xorWords_comm (wordOfFin R u),
            xorWords_self_cancel (by simp)] }
    have himg : (Finset.univ.filter (fun s : Fin (2 ^ R) => xorFin R u s ∈ G)).image invU = G := by
      ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, invU,
        Equiv.coe_fn_mk]
      constructor
      · rintro ⟨s, hs, rfl⟩; exact hs
      · intro hy
        refine ⟨invU.symm y, ?_, invU.apply_symm_apply y⟩
        have h1 : xorFin R u (invU.symm y) = y := invU.apply_symm_apply y
        rw [h1]; exact hy
    rw [← Finset.card_image_of_injective _ invU.injective, himg]
  constructor
  · intro hLx
    have hno : (!L x) = false := by simp [hLx]
    have hG_le : (G.card : ℚ) / (2 ^ R : ℚ) ≤ (1 : ℚ) / (2 ^ (r₀.eval x.length + 8) : ℚ) := by
      have h1 := (hspec' x).2 ((hspec₀ x).2 hno)
      simpa [hG_frac, PolyExpr.eval] using h1
    have hG_half : 2 * G.card ≤ 2 ^ R := by
      have hpow : (2 : ℚ) ≤ (2 ^ (r₀.eval x.length + 8) : ℚ) := by
        exact_mod_cast Nat.le_trans (by norm_num : 2 ≤ 2 ^ 1)
          (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hle : (G.card : ℚ) / (2 ^ R : ℚ) ≤ (1 : ℚ) / 2 :=
        le_trans hG_le (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
      have h2R : (0 : ℚ) < (2 ^ R : ℚ) := by positivity
      rw [div_le_iff₀ h2R] at hle
      exact_mod_cast (by linarith : (2 : ℚ) * (G.card : ℚ) ≤ (2 ^ R : ℚ))
    -- Probabilistic method: `|{s | ∃ u, ∀ j, u ⊕ s j ∈ G}| ≤ 2^R * |G|^T < (2^R)^T`.
    let Bad : Finset (Fin T → Fin (2 ^ R)) :=
      Finset.univ.biUnion (fun u : Fin (2 ^ R) =>
        Fintype.piFinset (fun _ : Fin T =>
          Finset.univ.filter (fun s : Fin (2 ^ R) => xorFin R u s ∈ G)))
    have hBad_lt : Bad.card < (Finset.univ : Finset (Fin T → Fin (2 ^ R))).card := by
      have hle1 : Bad.card ≤ ∑ u : Fin (2 ^ R),
          (Fintype.piFinset (fun _ : Fin T =>
            Finset.univ.filter (fun s : Fin (2 ^ R) => xorFin R u s ∈ G))).card :=
        Finset.card_biUnion_le
      have hterm : ∀ u : Fin (2 ^ R),
          (Fintype.piFinset (fun _ : Fin T =>
            Finset.univ.filter (fun s : Fin (2 ^ R) => xorFin R u s ∈ G))).card = G.card ^ T := by
        intro u; simp [Fintype.card_piFinset, hshift_card u]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle1
      have h2pow : 2 ^ T * G.card ^ T ≤ (2 ^ R) ^ T := by
        rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hG_half T
      have hlt : 2 ^ R * G.card ^ T < 2 ^ T * G.card ^ T ∨ G.card = 0 := by
        by_cases hG0 : G.card = 0
        · exact Or.inr hG0
        · left
          have hGT : 0 < G.card ^ T := Nat.pow_pos (Nat.pos_of_ne_zero hG0)
          have hRT : 2 ^ R < 2 ^ T := by rw [hT_eq]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
          exact Nat.mul_lt_mul_of_pos_right hRT hGT
      have huniv : (Finset.univ : Finset (Fin T → Fin (2 ^ R))).card = (2 ^ R) ^ T := by
        simp [Fintype.card_pi]
      rw [huniv]
      rcases hlt with h1 | hG0
      · exact lt_of_le_of_lt hle1 (lt_of_lt_of_le h1 h2pow)
      · have hTpos : 0 < T := by omega
        have hzero : G.card ^ T = 0 := by rw [hG0, Nat.zero_pow hTpos]
        rw [hzero, Nat.mul_zero] at hle1
        exact lt_of_le_of_lt hle1 (Nat.pow_pos (Nat.two_pow_pos R))
    have hne : (Finset.univ \ Bad).Nonempty := Finset.sdiff_nonempty.mpr (fun hsub =>
      not_lt_of_ge (Finset.card_le_card hsub) hBad_lt)
    rcases hne with ⟨s, hs⟩
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Bad, Finset.mem_biUnion,
      Fintype.mem_piFinset, Finset.mem_filter, not_exists, not_forall] at hs
    exact ⟨s, fun u => hs u⟩
  · rintro ⟨s, hcov⟩
    by_contra hnot
    have hfalse : L x = false := by cases h : L x <;> simp_all
    have hyes : (!L x) = true := by simp [hfalse]
    have hG_ge : 1 - (1 : ℚ) / (2 ^ (r₀.eval x.length + 8) : ℚ) ≤ (G.card : ℚ) / (2 ^ R : ℚ) := by
      have h1 := (hspec' x).1 ((hspec₀ x).1 hyes)
      simpa [hG_frac, PolyExpr.eval] using h1
    have hGc_le : ((Gᶜ).card : ℚ) / (2 ^ R : ℚ) ≤ (1 : ℚ) / (2 ^ (r₀.eval x.length + 8) : ℚ) := by
      have hpart : (G.card : ℚ) + ((Gᶜ).card : ℚ) = (2 ^ R : ℚ) := by
        have h1 := Finset.card_add_card_compl G
        simp only [Fintype.card_fin] at h1
        exact_mod_cast h1
      have hpos : (0 : ℚ) < (2 ^ R : ℚ) := by positivity
      rw [le_div_iff₀ hpos] at hG_ge
      rw [div_le_iff₀ hpos]
      nlinarith
    -- Every `u : Fin (2 ^ R)` is covered by some `j : Fin T`, so `2^R ≤ T * |Gᶜ|`.
    have hcov_sub : (Finset.univ : Finset (Fin (2 ^ R))) ⊆
        Finset.univ.biUnion (fun j : Fin T =>
          Finset.univ.filter (fun u : Fin (2 ^ R) => xorFin R u (s j) ∉ G)) := by
      intro u _
      rcases hcov u with ⟨j, hj⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp [hj]⟩
    have hcard_j : ∀ j : Fin T,
        (Finset.univ.filter (fun u : Fin (2 ^ R) => xorFin R u (s j) ∉ G)).card = (Gᶜ).card := by
      intro j
      let invJ : Fin (2 ^ R) ≃ Fin (2 ^ R) :=
        { toFun := fun u => xorFin R u (s j)
          invFun := fun u => xorFin R u (s j)
          left_inv := fun u => xorFin_self R u (s j)
          right_inv := fun u => xorFin_self R u (s j) }
      have himg : (Finset.univ.filter (fun u : Fin (2 ^ R) => xorFin R u (s j) ∉ G)).image invJ = Gᶜ := by
        ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_compl, invJ, Equiv.coe_fn_mk]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · intro hy; exact ⟨invJ.symm y, by simpa [invJ, xorFin_self] using hy, invJ.apply_symm_apply y⟩
      rw [← Finset.card_image_of_injective _ invJ.injective, himg]
    have h2R_le : 2 ^ R ≤ T * (Gᶜ).card := by
      calc
        2 ^ R = (Finset.univ : Finset (Fin (2 ^ R))).card := by simp
        _ ≤ (Finset.univ.biUnion (fun j : Fin T =>
              Finset.univ.filter (fun u : Fin (2 ^ R) => xorFin R u (s j) ∉ G))).card :=
            Finset.card_le_card hcov_sub
        _ ≤ ∑ j : Fin T, (Finset.univ.filter (fun u : Fin (2 ^ R) => xorFin R u (s j) ∉ G)).card :=
            Finset.card_biUnion_le
        _ = T * (Gᶜ).card := by simp [hcard_j]
    have hT_lt : T < 2 ^ (r₀.eval x.length + 8) := by
      have hRval : R = 12 * (r₀.eval x.length + 8) * r₀.eval x.length := by
        simpa [R, PolyExpr.eval] using hr'_eq x.length
      rw [hT_eq, hRval]
      exact lautemann_shift_bound (r₀.eval x.length)
    have h2R_leQ : (2 ^ R : ℚ) ≤ (T : ℚ) * ((Gᶜ).card : ℚ) := by exact_mod_cast h2R_le
    have hT_ltQ : (T : ℚ) < (2 ^ (r₀.eval x.length + 8) : ℚ) := by exact_mod_cast hT_lt
    have h2R_pos : (0 : ℚ) < (2 ^ R : ℚ) := by positivity
    have h2e_pos : (0 : ℚ) < (2 ^ (r₀.eval x.length + 8) : ℚ) := by positivity
    rw [div_le_iff₀ h2R_pos] at hGc_le
    have h1 : (T : ℚ) * ((Gᶜ).card : ℚ) ≤ (T : ℚ) * ((1 : ℚ) / (2 ^ (r₀.eval x.length + 8) : ℚ) * (2 ^ R : ℚ)) :=
      mul_le_mul_of_nonneg_left hGc_le (by positivity)
    have h2 : (T : ℚ) / (2 ^ (r₀.eval x.length + 8) : ℚ) < 1 := by
      rw [div_lt_one h2e_pos]; exact hT_ltQ
    nlinarith [show (T : ℚ) * ((1 : ℚ) / (2 ^ (r₀.eval x.length + 8) : ℚ) * (2 ^ R : ℚ)) =
      ((T : ℚ) / (2 ^ (r₀.eval x.length + 8) : ℚ)) * (2 ^ R : ℚ) by ring]

/-- Dual of Lautemann shift-covering: every `AM` language lies in `Π_2^P` (`InAM L → InPi2 L`). -/
theorem fortnow87_am_subset_pi2 {L : Lang} (hL : InAM L) : InPi2 L := by
  have hco : InCoAM (fun x => !L x) := by
    unfold InCoAM
    have heq : (fun x => !(!L x)) = L := funext fun x => by cases L x <;> rfl
    rw [heq]; exact hL
  exact (inPiK_iff_compl_inSigmaK 2 L).mpr (fortnow87_coAM_subset_sigma2 hco)

/-- `InSigma2` is closed under merging an outer polynomial-length existential quantifier. -/
theorem inSigma2_exists_closure {L B : Lang} {m_y : PolyExpr} (hB : InSigma2 B)
    (hL : ∀ x : Word, L x = true ↔ ∃ y : Word, y.length = m_y.eval x.length ∧ B (pairWord x y) = true) :
    InSigma2 L := by
  rcases hB with ⟨m_z, C, ⟨m_u, A, hA, hCspec⟩, hBspec⟩
  let pLenY : PolyExpr := PolyExpr.pairLen m_y
  let m_yz : PolyExpr := .add m_y (m_z.comp pLenY)
  let m_u' : PolyExpr := m_u.comp (PolyExpr.pairLen (m_z.comp pLenY))
  let A' : Lang := fun q =>
    let x := fstWord (fstWord q)
    let yz := sndWord (fstWord q)
    let u := sndWord q
    let y := sliceChunk yz 0 (m_y.eval x.length)
    let z := sliceChunk yz (m_y.eval x.length) (m_z.eval (pairWord x y).length)
    let u0 := sliceChunk u 0 (m_u.eval (pairWord (pairWord x y) z).length)
    A (pairWord (pairWord (pairWord x y) z) u0)
  have hA' : PClass A' := by
    have hx := core_fst_of core_fst
    have hyz := core_snd_of core_fst
    have hu := core_snd
    have hmy := core_comp (core_polyExpr_unary m_y) hx
    have hy : CorePolyTimeFn (fun q => sliceChunk (sndWord (fstWord q)) 0
        (m_y.eval (fstWord (fstWord q)).length)) :=
      (core_sliceChunk hyz (core_const []) hmy).of_eq fun q => by simp [unaryWord_length]
    have hxy := core_pair hx hy
    have hmz := core_comp (core_polyExpr_unary m_z) hxy
    have hz : CorePolyTimeFn (fun q => sliceChunk (sndWord (fstWord q))
        (m_y.eval (fstWord (fstWord q)).length)
        (m_z.eval (pairWord (fstWord (fstWord q))
          (sliceChunk (sndWord (fstWord q)) 0 (m_y.eval (fstWord (fstWord q)).length))).length)) :=
      (core_sliceChunk hyz hmy hmz).of_eq fun q => by simp [unaryWord_length]
    have hxyz := core_pair hxy hz
    have hmu := core_comp (core_polyExpr_unary m_u) hxyz
    have hu0 : CorePolyTimeFn (fun q => sliceChunk (sndWord q) 0
        (m_u.eval (pairWord (pairWord (fstWord (fstWord q))
          (sliceChunk (sndWord (fstWord q)) 0 (m_y.eval (fstWord (fstWord q)).length)))
          (sliceChunk (sndWord (fstWord q)) (m_y.eval (fstWord (fstWord q)).length)
            (m_z.eval (pairWord (fstWord (fstWord q))
              (sliceChunk (sndWord (fstWord q)) 0
                (m_y.eval (fstWord (fstWord q)).length))).length))).length)) :=
      (core_sliceChunk hu (core_const []) hmu).of_eq fun q => by simp [unaryWord_length]
    exact (core_comp hA (core_pair hxyz hu0)).of_eq fun _ => rfl
  -- Note: for `|yz| = m_yz(|x|)`, `|(x, yz)| ≥ |(x, y)|` and `|((x, y), z)| ≤ 2*(2*|x| + |y| + 1) + |z| + 1`,
  -- so use `m_u_pad = m_u.comp (PolyExpr.pairLen (.add (.const 1) (.mul (.const 2) .var)))` — even simpler:
  -- since `|((x, y), z)| ≤ 2 * |(x, yz)| + 2`, `m_u_pad = m_u.comp (.add (.mul (.const 2) .var) (.const 2))`!
  let m_uPad : PolyExpr := m_u.comp (.add (.mul (.const 2) .var) (.const 2))
  let C' : Lang := fun xyz =>
    decide (∀ i : Fin (2 ^ m_uPad.eval xyz.length),
      A' (pairWord xyz (wordOfFin (m_uPad.eval xyz.length) i)) = true)
  have hC'_iff : ∀ xyz : Word, C' xyz = true ↔
      ∀ u : Word, u.length = m_uPad.eval xyz.length → A' (pairWord xyz u) = true := by
    intro xyz
    simp only [C', decide_eq_true_eq]
    constructor
    · intro h u hu; have h1 := h (finOfWord _ u hu); rwa [wordOfFin_finOfWord] at h1
    · intro h i; exact h (wordOfFin _ i) (wordOfFin_length _ i)
  refine ⟨m_yz, C', ⟨m_uPad, A', hA', hC'_iff⟩, fun x => ?_⟩
  rw [hL x]
  simp only [hC'_iff]
  have hlen_bound : ∀ y z : Word, y.length = m_y.eval x.length → z.length = m_z.eval (pairWord x y).length →
      m_u.eval (pairWord (pairWord x y) z).length ≤ m_uPad.eval (pairWord x (y ++ z)).length := by
    intro y z _ _
    simp only [m_uPad, PolyExpr.eval_comp, PolyExpr.eval]
    apply m_u.eval_mono
    rw [pairWord_length, pairWord_length, pairWord_length, List.length_append]
    omega
  constructor
  · rintro ⟨y, hyLen, hBy⟩
    rcases (hBspec (pairWord x y)).mp hBy with ⟨z, hzLen, hCz⟩
    have hAll := (hCspec (pairWord (pairWord x y) z)).mp hCz
    have hplen : (pairWord x y).length = pLenY.eval x.length := by
      simp [pLenY, PolyExpr.eval_pairLen, pairWord_length, hyLen]
    refine ⟨y ++ z, by simp [m_yz, PolyExpr.eval, PolyExpr.eval_comp, hyLen, hzLen, hplen],
      fun u huLen => ?_⟩
    simp only [A', fstWord_pairWord, sndWord_pairWord]
    have hyS : sliceChunk (y ++ z) 0 (m_y.eval x.length) = y := by
      simp [sliceChunk, List.take_left' hyLen]
    have hzS : sliceChunk (y ++ z) (m_y.eval x.length) (m_z.eval (pairWord x y).length) = z := by
      simp only [sliceChunk, List.drop_left' hyLen]
      exact List.take_of_length_le (le_of_eq hzLen)
    rw [hyS, hzS]
    have hmuLe := hlen_bound y z hyLen hzLen
    have hu0Len : (sliceChunk u 0 (m_u.eval (pairWord (pairWord x y) z).length)).length =
        m_u.eval (pairWord (pairWord x y) z).length := by
      simp only [sliceChunk, List.drop_zero, List.length_take]; omega
    exact hAll _ hu0Len
  · rintro ⟨yz, hyzLen, hAll⟩
    let y := sliceChunk yz 0 (m_y.eval x.length)
    have hyLen : y.length = m_y.eval x.length := by
      simp only [y, sliceChunk, List.drop_zero, List.length_take, hyzLen, m_yz, PolyExpr.eval]
      omega
    have hplen : (pairWord x y).length = pLenY.eval x.length := by
      simp [pLenY, PolyExpr.eval_pairLen, pairWord_length, hyLen]
    let z := sliceChunk yz (m_y.eval x.length) (m_z.eval (pairWord x y).length)
    have hzLen : z.length = m_z.eval (pairWord x y).length := by
      simp only [z, sliceChunk, List.length_take, List.length_drop, hyzLen, m_yz, PolyExpr.eval,
        PolyExpr.eval_comp, hplen]
      omega
    have hyzEq : y ++ z = yz := by
      have htot : m_y.eval x.length + m_z.eval (pairWord x y).length = yz.length := by
        simp [hyzLen, m_yz, PolyExpr.eval, PolyExpr.eval_comp, hplen]
      have hlen_drop : (yz.drop (m_y.eval x.length)).length ≤ m_z.eval (pairWord x y).length := by
        rw [List.length_drop]; omega
      have htake : (yz.drop (m_y.eval x.length)).take (m_z.eval (pairWord x y).length) =
          yz.drop (m_y.eval x.length) := List.take_of_length_le hlen_drop
      change yz.take (m_y.eval x.length) ++
        (yz.drop (m_y.eval x.length)).take (m_z.eval (pairWord x y).length) = yz
      rw [htake, List.take_append_drop]
    refine ⟨y, hyLen, (hBspec (pairWord x y)).mpr ⟨z, hzLen, (hCspec _).mpr fun u0 hu0Len => ?_⟩⟩
    have hmuLe : m_u.eval (pairWord (pairWord x y) z).length ≤ m_uPad.eval (pairWord x yz).length := by
      rw [← hyzEq]; exact hlen_bound y z hyLen hzLen
    let pad := m_uPad.eval (pairWord x yz).length - m_u.eval (pairWord (pairWord x y) z).length
    let u := u0 ++ List.replicate pad false
    have huLen : u.length = m_uPad.eval (pairWord x yz).length := by
      simp only [u, List.length_append, hu0Len, List.length_replicate, pad]; omega
    have hAtrue := hAll u huLen
    simp only [A', fstWord_pairWord, sndWord_pairWord] at hAtrue
    have hu0S : sliceChunk u 0 (m_u.eval (pairWord (pairWord x y) z).length) = u0 := by
      simp only [sliceChunk, List.drop_zero, u, List.take_left' hu0Len]
    simpa only [y, z, hu0S] using hAtrue

/-- Every `InNP` language lies in `InSigma2` (via a 0-bit universal quantifier). -/
theorem inNP_subset_inSigma2 {L : Lang} (hL : InNP L) : InSigma2 L := by
  rcases hL with ⟨m, V, hV, hspec⟩
  refine ⟨m, V, ⟨.const 0, fun u => V (fstWord u), pClass_pullback hV core_fst, fun xy => ?_⟩, hspec⟩
  constructor
  · intro h w _; simpa [fstWord_pairWord] using h
  · intro hall; simpa [fstWord_pairWord] using hall [] rfl

/-- Every `PClass` language lies in `InSigma2`. -/
theorem pClass_subset_inSigma2 {L : Lang} (hL : PClass L) : InSigma2 L :=
  inNP_subset_inSigma2 (pClass_subset_inNP hL)

/-- **Boppana–Håstad–Zachos Collapse (`fortnow87_np_in_coAM_implies_ph_collapse`):**
If `NP ⊆ co-AM`, then the entire Polynomial Hierarchy collapses to the second level:
`∀ L, InPH L ↔ InSigma2 L` and `∀ L, InSigma2 L ↔ InPi2 L`! -/
theorem fortnow87_np_in_coAM_implies_ph_collapse
    (hNP : ∀ L : Lang, InNP L → InCoAM L) :
    (∀ L : Lang, InPH L ↔ InSigma2 L) ∧ (∀ L : Lang, InSigma2 L ↔ InPi2 L) := by
  -- Step 1: `InPi2 ⊆ InCoAM ⊆ InSigma2`.
  have hPi2_to_Sigma2 : ∀ L : Lang, InPi2 L → InSigma2 L := by
    intro L hL
    rcases hL with ⟨m, E, hE_np, hLspec⟩
    have hEco : InCoAM E := hNP E hE_np
    have hNotL_am : InAM (fun x => !L x) := by
      refine am_exists_closure (m_y := m) hEco fun x => ?_
      constructor
      · intro hnl
        have hfalse : L x = false := by cases h : L x <;> simp_all
        by_contra hall
        push Not at hall
        have htrue : L x = true := (hLspec x).mpr fun y hy => by
          have hn := hall y hy
          cases hb : E (pairWord x y) <;> simp_all
        rw [htrue] at hfalse; cases hfalse
      · rintro ⟨y, hy, hne⟩
        have hnot : ¬(L x = true) := fun ht => by
          have he := (hLspec x).mp ht y hy
          rw [he] at hne; cases hne
        cases h : L x <;> simp_all
    exact fortnow87_coAM_subset_sigma2 hNotL_am
  -- Step 2: `InSigma2 ↔ InPi2` by complement duality.
  have hS2_iff_P2 : ∀ L : Lang, InSigma2 L ↔ InPi2 L := by
    intro L
    constructor
    · intro hS2
      have hP2_not : InPi2 (fun x => !L x) := (inSigma2_iff_compl_inPi2 L).mp hS2
      have hS2_not : InSigma2 (fun x => !L x) := hPi2_to_Sigma2 _ hP2_not
      exact (inPiK_iff_compl_inSigmaK 2 L).mpr hS2_not
    · exact hPi2_to_Sigma2 L
  -- Step 3: Collapse every level `k` of `PH` by induction on `k`.
  have hlevel : ∀ (k : Nat) (L : Lang),
      (InSigmaK k L → InSigma2 L) ∧ (InPiK k L → InPi2 L) := by
    intro k
    induction k with
    | zero =>
        intro L
        exact ⟨pClass_subset_inSigma2, fun h => (hS2_iff_P2 L).mp (pClass_subset_inSigma2 h)⟩
    | succ k ih =>
        have hS : ∀ L : Lang, InSigmaK (k + 1) L → InSigma2 L := by
          intro L
          rintro ⟨m, B, hB_pi, hLspec⟩
          have hB_s2 : InSigma2 B := (hS2_iff_P2 B).mpr ((ih B).2 hB_pi)
          exact inSigma2_exists_closure hB_s2 hLspec
        intro L
        have hP : InPiK (k + 1) L → InPi2 L := fun hPi =>
          (inPiK_iff_compl_inSigmaK 2 L).mpr (hS _ ((inPiK_iff_compl_inSigmaK (k + 1) L).mp hPi))
        exact ⟨hS L, hP⟩
  exact ⟨fun L => ⟨fun ⟨k, hk⟩ => (hlevel k L).1 hk, fun h => ⟨2, h⟩⟩, hS2_iff_P2⟩

/-- **Flagship Theorem 2 (`fortnow87_np_in_pzk_implies_ph_collapse`):** if every `NP` language has a
1-round public-coin Perfect Zero-Knowledge proof, then the Polynomial Hierarchy collapses to its
second level: `PH = Σ_2^P = Π_2^P`. -/
theorem fortnow87_np_in_pzk_implies_ph_collapse
    (hNP : ∀ L : Lang, InNP L → InPublicCoinPZK L) :
    (∀ L : Lang, InPH L ↔ InSigma2 L) ∧ (∀ L : Lang, InSigma2 L ↔ InPi2 L) :=
  fortnow87_np_in_coAM_implies_ph_collapse fun L hL =>
    fortnow87_pzk_subset_coAM_publicCoin (hNP L hL)

/-- **`NP`-Complete Form (`fortnow87_np_complete_in_pzk_implies_ph_collapse`):** if any single
`NP`-complete language has a 1-round public-coin Perfect Zero-Knowledge proof, then
`PH = Σ_2^P = Π_2^P`. -/
theorem fortnow87_np_complete_in_pzk_implies_ph_collapse {L₀ : Lang}
    (hcomp : IsNPComplete L₀) (hzk : InPublicCoinPZK L₀) :
    (∀ L : Lang, InPH L ↔ InSigma2 L) ∧ (∀ L : Lang, InSigma2 L ↔ InPi2 L) :=
  fortnow87_np_in_coAM_implies_ph_collapse fun L hL =>
    coam_pullback (hcomp.2 L hL) (fortnow87_pzk_subset_coAM_publicCoin hzk)

/-- **1-Round Public-Coin `PZK ⊆ Σ_2^P ∩ Π_2^P`
(`fortnow87_pzk_subset_sigma2_inter_pi2_publicCoin`):** composing `PZK ⊆ AM ∩ co-AM` with Lautemann
shift-covering in both polarities. -/
theorem fortnow87_pzk_subset_sigma2_inter_pi2_publicCoin {L : Lang} (hL : InPublicCoinPZK L) :
    InSigma2 L ∧ InPi2 L :=
  ⟨fortnow87_coAM_subset_sigma2 (fortnow87_pzk_subset_coAM_publicCoin hL),
   fortnow87_am_subset_pi2 (inPublicCoinPZK_subset_inAM hL)⟩

/-! ## Section 5: Sharpness Theorems and Kernel-Checked `decide`/`rfl` Finite Witnesses -/

/-- **Sharpness 1 — Zero-Knowledge Necessity (Witness-Revealing `IP` for `NP`):**
For any `L ∈ InNP` with witness length `m` and `PClass` verifier `V_NP`, the trivial 1-round
witness-sending verifier `V_wit` (`coinLen = 0`, `msgLen = m`) has completeness `1` and soundness
`0`. However, if `V_wit` has a `PZKSimulator S`, then `L ∈ InBPP` (showing zero-knowledge is
strictly necessary: ordinary sound+complete `IP` encompasses all of `NP`, whereas a witness-revealing
`IP` can be `PZK` only for `BPP` languages). -/
theorem non_zk_witness_revealing_sharpness {L : Lang} {m : PolyExpr} {V_NP : Lang}
    (hV : PClass V_NP)
    (hL : ∀ x : Word, L x = true ↔ ∃ w : Word, w.length = m.eval x.length ∧ V_NP (pairWord x w) = true) :
    ∃ (V_wit : RoundVerifier 1) (P_wit : RoundProver V_wit),
      (∀ x : Word, L x = true → acceptProb P_wit x = 1) ∧
      (∀ x : Word, L x = false → ∀ P' : RoundProver V_wit, acceptProb P' x = 0) ∧
      ((∃ S : PZKSimulator V_wit, ∀ x : Word, L x = true →
          (1 : ℚ) / 2 ≤ nonAbortFrac S x ∧
          ∀ r aVec bVec, simCondProb S x r aVec bVec = realProb P_wit x r aVec bVec) →
        InBPP L) := by
  let V_wit : RoundVerifier 1 :=
    { coinLen := .const 0
      msgLen := m
      vMsg := fun _ _ _ => []
      vMsg_poly := core_const []
      vAccept := fun x _ bEnc => V_NP (pairWord x (fstWord bEnc.tail))
      vAccept_poly := (core_comp hV
        (core_pair (core_fst_of core_fst) (core_fst_of (core_tailW_of core_snd)))).of_eq fun _ => rfl }
  let P_wit : RoundProver V_wit :=
    { prob := fun x _ _ _ b =>
        if h : ∃ i : Fin (2 ^ m.eval x.length),
            V_NP (pairWord x (wordOfFin (m.eval x.length) i)) = true then
          if b = Classical.choose h then 1 else 0
        else if b = ⟨0, Nat.two_pow_pos _⟩ then 1 else 0
      prob_nonneg := fun x _ _ _ b => by split_ifs <;> norm_num
      prob_sum_one := fun x _ _ _ => by
        split_ifs with h
        · rw [Finset.sum_ite_eq']; simp
        · rw [Finset.sum_ite_eq']; simp }
  have hacc_eq : ∀ (x : Word) (r : Fin (2 ^ V_wit.coinLen.eval x.length))
      (bVec : Fin 1 → Fin (2 ^ V_wit.msgLen.eval x.length)),
      verifierAccepts V_wit x r bVec =
        V_NP (pairWord x (wordOfFin (m.eval x.length) (bVec 0))) := by
    intro x r bVec
    simp [verifierAccepts, allProverWords, V_wit, encodeWordList, fstWord_pairWord]
  refine ⟨V_wit, P_wit, ?_, ?_, ?_⟩
  · intro x hLx
    rcases (hL x).mp hLx with ⟨w, hwLen, hVw⟩
    have hex : ∃ i : Fin (2 ^ m.eval x.length),
        V_NP (pairWord x (wordOfFin (m.eval x.length) i)) = true :=
      ⟨finOfWord _ w hwLen, by rw [wordOfFin_finOfWord]; exact hVw⟩
    let i0 := Classical.choose hex
    have hi0 : V_NP (pairWord x (wordOfFin (m.eval x.length) i0)) = true :=
      Classical.choose_spec hex
    unfold acceptProb
    dsimp only
    have hr0 : (Finset.univ : Finset (Fin (2 ^ V_wit.coinLen.eval x.length))) = {0} := by
      ext r; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Fin.ext
      have hlt : r.val < 1 := by simpa [V_wit, PolyExpr.eval] using r.isLt
      change r.val = 0; omega
    rw [hr0, Finset.sum_singleton]
    have hsum : ∑ bVec : Fin 1 → Fin (2 ^ m.eval x.length),
        (if verifierAccepts V_wit x 0 bVec = true then
          realProb P_wit x 0 (realTranscript V_wit x 0 bVec) bVec else 0) = 1 := by
      rw [Finset.sum_eq_single (fun _ => i0)]
      · simp [hacc_eq, hi0, realProb, verifierConsistent, proverPathProb, P_wit, hex, V_wit,
          PolyExpr.eval, i0]
      · intro bVec _ hne
        have hb0 : bVec 0 ≠ i0 := fun heq => hne (funext fun j => by
          have hj : j = 0 := Subsingleton.elim j 0; subst hj; exact heq)
        split_ifs
        · simp [realProb, verifierConsistent, proverPathProb, P_wit, hex, hb0, i0]
        · rfl
      · simp
    exact hsum
  · intro x hLx P'
    have hall_f : ∀ bVec : Fin 1 → Fin (2 ^ m.eval x.length),
        verifierAccepts V_wit x 0 bVec = false := by
      intro bVec
      rw [hacc_eq]
      cases hv : V_NP (pairWord x (wordOfFin (m.eval x.length) (bVec 0))) with
      | false => rfl
      | true =>
          have ht := (hL x).mpr ⟨wordOfFin _ (bVec 0), wordOfFin_length _ _, hv⟩
          rw [ht] at hLx; cases hLx
    unfold acceptProb
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun bVec _ => ?_
    have hr : r = 0 := by
      apply Fin.ext
      have hlt : r.val < 1 := by simpa [V_wit, PolyExpr.eval] using r.isLt
      change r.val = 0; omega
    subst hr; simp [hall_f bVec]
  · rintro ⟨S, hS⟩
    -- Run `S` twice independently and check whether either run extracts a valid `V_NP` witness!
    let V1 : Lang := fun u =>
      let x := fstWord u
      let rho := sndWord u
      let raw := S.simRaw x rho
      let tW := sndWord raw.tail
      let bEnc := sndWord tW
      let b0 := fstWord bEnc.tail
      raw.headD false && isPairWord raw.tail && isPairWord tW &&
        bEnc.headD false && isPairWord bEnc.tail &&
        (unaryLeW (unaryWord (m.eval x.length)) b0 && unaryLeW b0 (unaryWord (m.eval x.length))) &&
        V_NP (pairWord x b0)
    have hV1 : PClass V1 := by
      have hx := core_fst
      have hraw := S.simRaw_poly
      have htail := core_tailW_of hraw
      have htW := core_snd_of htail
      have hbEnc := core_snd_of htW
      have hbTail := core_tailW_of hbEnc
      have hb0 := core_fst_of hbTail
      have hmU := core_comp (core_polyExpr_unary m) hx
      have hp1 : CorePolyTimeFn (fun u => [isPairWord (S.simRaw (fstWord u) (sndWord u)).tail]) :=
        core_comp core_isPairWord htail
      have hp2 : CorePolyTimeFn (fun u => [isPairWord (sndWord (S.simRaw (fstWord u) (sndWord u)).tail)]) :=
        core_comp core_isPairWord htW
      have hp3 : CorePolyTimeFn (fun u =>
          [isPairWord (sndWord (sndWord (S.simRaw (fstWord u) (sndWord u)).tail)).tail]) :=
        core_comp core_isPairWord hbTail
      have h1 := core_andBool (core_headDefFalse hraw) hp1
      have h2 := core_andBool h1 hp2
      have h3 := core_andBool h2 (core_headDefFalse hbEnc)
      have h4 := core_andBool h3 hp3
      have h5 := core_andBool h4 (core_andBool (core_unaryLeW hmU hb0) (core_unaryLeW hb0 hmU))
      have h6 : CorePolyTimeFn (fun u => [V_NP (pairWord (fstWord u)
          (fstWord (sndWord (sndWord (S.simRaw (fstWord u) (sndWord u)).tail)).tail))]) :=
        core_comp hV (core_pair hx hb0)
      exact (core_andBool h5 h6).of_eq fun _ => rfl
    let V2 : Lang := fun u =>
      let x := fstWord u
      let c := sndWord u
      let s := S.simCoinLen.eval x.length
      V1 (pairWord x (sliceChunk c 0 s)) || V1 (pairWord x (sliceChunk c s s))
    have hV2 : PClass V2 := by
      have hx := core_fst
      have hc := core_snd
      have hs := core_comp (core_polyExpr_unary S.simCoinLen) hx
      have hc1 : CorePolyTimeFn (fun u => sliceChunk (sndWord u) 0 (S.simCoinLen.eval (fstWord u).length)) :=
        (core_sliceChunk hc (core_const []) hs).of_eq fun u => by simp [unaryWord_length]
      have hc2 : CorePolyTimeFn (fun u => sliceChunk (sndWord u) (S.simCoinLen.eval (fstWord u).length)
          (S.simCoinLen.eval (fstWord u).length)) :=
        (core_sliceChunk hc hs hs).of_eq fun u => by simp [unaryWord_length]
      have ha1 : CorePolyTimeFn (fun u => [V1 (pairWord (fstWord u)
          (sliceChunk (sndWord u) 0 (S.simCoinLen.eval (fstWord u).length)))]) :=
        core_comp hV1 (core_pair hx hc1)
      have ha2 : CorePolyTimeFn (fun u => [V1 (pairWord (fstWord u)
          (sliceChunk (sndWord u) (S.simCoinLen.eval (fstWord u).length)
            (S.simCoinLen.eval (fstWord u).length)))]) :=
        core_comp hV1 (core_pair hx hc2)
      exact (core_orBool ha1 ha2).of_eq fun _ => rfl
    refine ⟨.add S.simCoinLen S.simCoinLen, V2, hV2, fun x => ?_⟩
    let s := S.simCoinLen.eval x.length
    have hV1_sound : L x = false → ∀ rhoW : Word, V1 (pairWord x rhoW) = false := by
      intro hLx rhoW
      cases hv : V1 (pairWord x rhoW) with
      | false => rfl
      | true =>
          exfalso
          simp only [V1, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, unaryLeW_eq,
            unaryWord_length, decide_eq_true_eq] at hv
          have hlen : (fstWord (sndWord (sndWord (S.simRaw x rhoW).tail)).tail).length = m.eval x.length := by
            omega
          have ht := (hL x).mpr ⟨_, hlen, hv.2⟩
          rw [ht] at hLx; cases hLx
    have hV1_yes : L x = true → (1 : ℚ) / 2 ≤ acceptFrac (fun u c => V1 (pairWord u c)) x s := by
      intro hLx
      rcases hS x hLx with ⟨hNA, hMatch⟩
      have hsub : nonAbortSet S x ⊆
          Finset.univ.filter (fun ρ : Fin (2 ^ s) => V1 (pairWord x (wordOfFin s ρ)) = true) := by
        intro ρ hρ
        simp only [nonAbortSet, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
        cases ho : simOutput S x ρ with
        | none => simp [ho] at hρ
        | some v =>
            rcases v with ⟨r, aVec, bVec⟩
            have hcond := hMatch r aVec bVec
            have hpos : (0 : ℚ) < simCondProb S x r aVec bVec := by
              have hNpos : (0 : ℚ) < ((nonAbortSet S x).card : ℚ) := by
                by_contra h0; push Not at h0
                have hc : (nonAbortSet S x).card = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _)
                simp only [nonAbortFrac, hc, Nat.cast_zero, zero_div] at hNA; linarith
              exact div_pos (by exact_mod_cast Finset.card_pos.mpr ⟨ρ, by simp [ho]⟩) hNpos
            rw [hcond] at hpos
            have hrb : V_NP (pairWord x (wordOfFin (m.eval x.length) (bVec 0))) = true := by
              rcases (hL x).mp hLx with ⟨w, hwLen, hVw⟩
              have hex : ∃ i : Fin (2 ^ m.eval x.length),
                  V_NP (pairWord x (wordOfFin (m.eval x.length) i)) = true :=
                ⟨finOfWord _ w hwLen, by rw [wordOfFin_finOfWord]; exact hVw⟩
              by_cases hb0 : bVec 0 = Classical.choose hex
              · rw [hb0]; exact Classical.choose_spec hex
              · exfalso
                simp only [realProb, proverPathProb, Fin.prod_univ_one, P_wit, hex, ↓reduceDIte,
                  hb0, ↓reduceIte, zero_div, ite_self] at hpos
                exact lt_irrefl 0 hpos
            -- Extract structural properties of `S.simRaw x (wordOfFin s ρ)` from `decodeView = some`.
            simp only [simOutput, decodeView] at ho
            cases hraw : S.simRaw x (wordOfFin (S.simCoinLen.eval x.length) ρ) with
            | nil => rw [hraw] at ho; cases ho
            | cons hd rest =>
                cases hd with
                | false => rw [hraw] at ho; cases ho
                | true =>
                    rw [hraw] at ho
                    dsimp only at ho
                    split_ifs at ho with h1 h2 h3
                    cases hda : decodeWordList 1 (fstWord (sndWord rest)) with
                    | none => simp [hda] at ho
                    | some aL =>
                        cases hdb : decodeWordList 1 (sndWord (sndWord rest)) with
                        | none => simp [hda, hdb] at ho
                        | some bL =>
                            simp only [hda, hdb] at ho
                            split_ifs at ho with ha hb hbl
                            simp only [Option.some.injEq, Prod.mk.injEq] at ho
                            -- `decodeWordList 1 (sndWord (sndWord rest)) = some bL` with `bL.length = 1`.
                            cases hbEnc : sndWord (sndWord rest) with
                            | nil => simp [hbEnc, decodeWordList] at hdb
                            | cons bh bt =>
                                cases bh with
                                | false => simp [hbEnc, decodeWordList] at hdb
                                | true =>
                                    simp only [hbEnc, decodeWordList] at hdb
                                    split_ifs at hdb with hpbt
                                    cases hdt : decodeWordList 0 (sndWord bt) with
                                    | none => simp [hdt] at hdb
                                    | some ws =>
                                        simp only [hdt, Option.some.injEq] at hdb
                                        have hget : bL.get ⟨0, by omega⟩ = fstWord bt := by
                                          simp [← hdb]
                                        have hb0eq : wordOfFin (m.eval x.length) (bVec 0) = fstWord bt := by
                                          have hbf := congrFun ho.2.2 0
                                          rw [← hbf, wordOfFin_finOfWord]; exact hget
                                        have hblen : (fstWord bt).length = m.eval x.length := by
                                          rw [← hb0eq, wordOfFin_length]
                                        rw [hb0eq] at hrb
                                        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                                          V1, fstWord_pairWord, sndWord_pairWord, s, hraw,
                                          List.headD_cons, List.tail_cons, h1, h3, hbEnc, hpbt,
                                          unaryLeW_eq, unaryWord_length, hblen, le_refl,
                                          decide_true, hrb, Bool.and_self]
      exact le_trans hNA (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
        (by positivity))
    constructor
    · intro hLx
      have h1 := hV1_yes hLx
      let S1 := Finset.univ.filter (fun ρ : Fin (2 ^ s) => V1 (pairWord x (wordOfFin s ρ)) = true)
      have h1' : (1 : ℚ) / 2 ≤ (S1.card : ℚ) / (2 ^ s : ℚ) := h1
      have hfail : ((S1ᶜ).card : ℚ) / (2 ^ s : ℚ) ≤ (1 : ℚ) / 2 := by
        have hpart : (S1.card : ℚ) + ((S1ᶜ).card : ℚ) = (2 ^ s : ℚ) := by
          have hc := Finset.card_add_card_compl S1; simp only [Fintype.card_fin] at hc; exact_mod_cast hc
        have hpos : (0 : ℚ) < (2 ^ s : ℚ) := by positivity
        rw [le_div_iff₀ hpos] at h1'; rw [div_le_iff₀ hpos]; linarith
      have himg : (Finset.univ.filter (fun c : Fin (2 ^ (s + s)) =>
          V2 (pairWord x (wordOfFin (s + s) c)) = false)).image (joinEquiv s s).symm = S1ᶜ ×ˢ S1ᶜ := by
        ext ⟨c1, c2⟩
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_compl, S1]
        have hslice : ∀ c : Fin (2 ^ (s + s)),
            V2 (pairWord x (wordOfFin (s + s) c)) =
              (V1 (pairWord x (wordOfFin s (splitFin s s c).1)) ||
               V1 (pairWord x (wordOfFin s (splitFin s s c).2))) := fun c => by
          have hw : wordOfFin (s + s) c =
              wordOfFin s (splitFin s s c).1 ++ wordOfFin s (splitFin s s c).2 := by
            conv_lhs => rw [← joinFin_splitFin s s c]
            exact wordOfFin_joinFin s s (splitFin s s c).1 (splitFin s s c).2
          have h1 : sliceChunk (wordOfFin (s + s) c) 0 s = wordOfFin s (splitFin s s c).1 := by
            simp [sliceChunk, hw, List.take_left' (wordOfFin_length s _)]
          have h2 : sliceChunk (wordOfFin (s + s) c) s s = wordOfFin s (splitFin s s c).2 := by
            have hlen_s : (wordOfFin s (splitFin s s c).2).length ≤ s :=
              le_of_eq (wordOfFin_length s _)
            simp only [sliceChunk, hw, List.drop_left' (wordOfFin_length s _),
              List.take_of_length_le hlen_s]
          have hV2_eq : V2 (pairWord x (wordOfFin (s + s) c)) =
              (V1 (pairWord x (sliceChunk (wordOfFin (s + s) c) 0 s)) ||
               V1 (pairWord x (sliceChunk (wordOfFin (s + s) c) s s))) := by
            simp only [V2, fstWord_pairWord, sndWord_pairWord, s]
          rw [hV2_eq, h1, h2]
        constructor
        · rintro ⟨c, hc, hce⟩
          rw [hslice c, Bool.or_eq_false_iff] at hc
          have he1 : (splitFin s s c).1 = c1 := congrArg Prod.fst hce
          have he2 : (splitFin s s c).2 = c2 := congrArg Prod.snd hce
          rw [he1, he2] at hc; simp [hc.1, hc.2]
        · rintro ⟨h1f, h2f⟩
          refine ⟨joinFin s s (c1, c2), ?_, splitFin_joinFin s s (c1, c2)⟩
          rw [hslice, splitFin_joinFin]
          have hb1 : V1 (pairWord x (wordOfFin s c1)) = false := by
            cases h : V1 (pairWord x (wordOfFin s c1)) <;> simp_all
          have hb2 : V1 (pairWord x (wordOfFin s c2)) = false := by
            cases h : V1 (pairWord x (wordOfFin s c2)) <;> simp_all
          simp [hb1, hb2]
      have hbadCard : (Finset.univ.filter (fun c : Fin (2 ^ (s + s)) =>
          V2 (pairWord x (wordOfFin (s + s) c)) = false)).card = (S1ᶜ).card * (S1ᶜ).card := by
        rw [← Finset.card_image_of_injective _ (joinEquiv s s).symm.injective, himg,
          Finset.card_product]
      have hpart : ((Finset.univ.filter (fun c : Fin (2 ^ (s + s)) =>
            V2 (pairWord x (wordOfFin (s + s) c)) = true)).card : ℚ) +
          ((Finset.univ.filter (fun c : Fin (2 ^ (s + s)) =>
            V2 (pairWord x (wordOfFin (s + s) c)) = false)).card : ℚ) = (2 ^ (s + s) : ℚ) := by
        have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 ^ (s + s)))))
          (p := fun c => V2 (pairWord x (wordOfFin (s + s) c)) = true)
        have h2 : Finset.univ.filter (fun c : Fin (2 ^ (s + s)) =>
            ¬(V2 (pairWord x (wordOfFin (s + s) c)) = true)) =
            Finset.univ.filter (fun c : Fin (2 ^ (s + s)) =>
              V2 (pairWord x (wordOfFin (s + s) c)) = false) := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases V2 (pairWord x (wordOfFin (s + s) c)) <;> simp
        rw [← h2]
        have hc : (Finset.univ : Finset (Fin (2 ^ (s + s)))).card = 2 ^ (s + s) := by simp
        rw [hc] at h1; exact_mod_cast h1
      have hbadFrac : ((Finset.univ.filter (fun c : Fin (2 ^ (s + s)) =>
            V2 (pairWord x (wordOfFin (s + s) c)) = false)).card : ℚ) / (2 ^ (s + s) : ℚ) ≤
          (1 : ℚ) / 4 := by
        rw [hbadCard, Nat.cast_mul, pow_add, ← div_mul_div_comm]
        have hnn : (0 : ℚ) ≤ ((S1ᶜ).card : ℚ) / (2 ^ s : ℚ) := by positivity
        nlinarith
      change (2 : ℚ) / 3 ≤ ((Finset.univ.filter (fun c : Fin (2 ^ (s + s)) =>
        V2 (pairWord x (wordOfFin (s + s) c)) = true)).card : ℚ) / (2 ^ (s + s) : ℚ)
      have hpos : (0 : ℚ) < (2 ^ (s + s) : ℚ) := by positivity
      rw [div_le_iff₀ hpos] at hbadFrac
      rw [le_div_iff₀ hpos]
      nlinarith
    · intro hLx
      have h0 : ∀ c : Fin (2 ^ (s + s)), V2 (pairWord x (wordOfFin (s + s) c)) = false := fun c => by
        simp [V2, fstWord_pairWord, sndWord_pairWord, hV1_sound hLx]
      change ((Finset.univ.filter (fun c : Fin (2 ^ (s + s)) =>
        V2 (pairWord x (wordOfFin (s + s) c)) = true)).card : ℚ) / (2 ^ (s + s) : ℚ) ≤ (1 : ℚ) / 3
      simp [h0]

/-- **Trivial Public-Coin Protocol (`trivial_publicCoin_protocol`):**
For any `PClass` predicate `A`, the 0-coin, 0-bit-reply public-coin verifier that accepts iff
`A x = true` has a prover and a deterministic never-aborting simulator matching the real view
distribution exactly on *every* input; its acceptance probability is `1` when `A x = true` and `0`
against every prover when `A x = false`. -/
theorem trivial_publicCoin_protocol {A : Lang} (hA : PClass A) :
    ∃ (V : RoundVerifier 1) (P : RoundProver V) (S : PZKSimulator V),
      (∀ x rW prevW, V.vMsg x rW prevW = rW) ∧
      ∀ x : Word,
        nonAbortFrac S x = 1 ∧
        (∀ r aVec bVec, simCondProb S x r aVec bVec = realProb P x r aVec bVec) ∧
        (A x = true → acceptProb P x = 1) ∧
        (A x = false → ∀ P' : RoundProver V, acceptProb P' x = 0) := by
  let V : RoundVerifier 1 :=
    { coinLen := .const 0
      msgLen := .const 0
      vMsg := fun _ rW _ => rW
      vMsg_poly := core_snd_of core_fst
      vAccept := fun x _ _ => A x
      vAccept_poly := core_comp hA (core_fst_of core_fst) }
  let P : RoundProver V :=
    { prob := fun _ _ _ _ _ => 1
      prob_nonneg := fun _ _ _ _ _ => by norm_num
      prob_sum_one := fun _ _ _ _ => by
        change (∑ _ : Fin (2 ^ 0), (1 : ℚ)) = 1
        simp }
  let S : PZKSimulator V :=
    { simCoinLen := .const 0
      simRaw := fun _ _ =>
        encodeView (0 : Fin (2 ^ 0)) (fun _ : Fin 1 => []) (fun _ : Fin 1 => (0 : Fin (2 ^ 0)))
      simRaw_poly := core_const
        (encodeView (0 : Fin (2 ^ 0)) (fun _ : Fin 1 => []) (fun _ : Fin 1 => (0 : Fin (2 ^ 0)))) }
  refine ⟨V, P, S, fun _ _ _ => rfl, fun x => ?_⟩
  let r0 : Fin (2 ^ V.coinLen.eval x.length) := ⟨0, Nat.two_pow_pos _⟩
  let b0 : Fin (2 ^ V.msgLen.eval x.length) := ⟨0, Nat.two_pow_pos _⟩
  let rho0 : Fin (2 ^ S.simCoinLen.eval x.length) := ⟨0, Nat.two_pow_pos _⟩
  have hrho_eq : ∀ ρ : Fin (2 ^ S.simCoinLen.eval x.length), ρ = rho0 := fun ρ =>
    Fin.ext (by
      have hlt : ρ.val < 1 := by simpa [S, PolyExpr.eval] using ρ.isLt
      change ρ.val = 0; omega)
  have hr_eq : ∀ r : Fin (2 ^ V.coinLen.eval x.length), r = r0 := fun r =>
    Fin.ext (by
      have hlt : r.val < 1 := by simpa [V, PolyExpr.eval] using r.isLt
      change r.val = 0; omega)
  have hb_eq : ∀ b : Fin (2 ^ V.msgLen.eval x.length), b = b0 := fun b =>
    Fin.ext (by
      have hlt : b.val < 1 := by simpa [V, PolyExpr.eval] using b.isLt
      change b.val = 0; omega)
  have hsim0 : simOutput S x rho0 = some (r0, fun _ => [], fun _ => b0) := by
    simp only [simOutput, S, V, PolyExpr.eval, r0, b0]
    exact decodeView_encodeView (0 : Fin (2 ^ 0)) (fun _ : Fin 1 => []) (fun _ : Fin 1 => 0)
  have hNAset : nonAbortSet S x = {rho0} := by
    ext ρ; simp only [nonAbortSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [hrho_eq ρ]; simp [hsim0]
  have hNA : nonAbortFrac S x = 1 := by
    rw [nonAbortFrac, hNAset]
    change ((1 : Nat) : ℚ) / (2 ^ 0 : ℚ) = 1
    norm_num
  have hNA1 : (nonAbortSet S x).card = 1 := by simp [hNAset]
  refine ⟨hNA, fun r aVec bVec => ?_, fun hAx => ?_, fun hAx P' => ?_⟩
  · have hr : r = r0 := hr_eq r
    have hb : bVec = fun _ => b0 := funext fun j => hb_eq (bVec j)
    subst hr; subst hb
    by_cases ha : aVec = fun _ => []
    · subst ha
      have hfilt : (Finset.univ.filter (fun ρ : Fin (2 ^ S.simCoinLen.eval x.length) =>
          simOutput S x ρ = some (r0, fun _ => [], fun _ => b0))).card = 1 := by
        have hs : Finset.univ.filter (fun ρ : Fin (2 ^ S.simCoinLen.eval x.length) =>
            simOutput S x ρ = some (r0, fun _ => [], fun _ => b0)) = {rho0} := by
          ext ρ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rw [hrho_eq ρ]; simp [hsim0]
        simp [hs]
      have hvc : verifierConsistent V x r0 (fun _ => []) (fun _ => b0) := by
        unfold verifierConsistent realTranscript; funext j; rfl
      rw [simCondProb, hfilt, hNA1, realProb]
      simp [hvc, proverPathProb, P, V, PolyExpr.eval]
    · have hfilt : (Finset.univ.filter (fun ρ : Fin (2 ^ S.simCoinLen.eval x.length) =>
          simOutput S x ρ = some (r0, aVec, fun _ => b0))).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ρ _
        rw [hrho_eq ρ, hsim0]; intro heq
        simp only [Option.some.injEq, Prod.mk.injEq] at heq
        exact ha heq.2.1.symm
      have hvc : ¬verifierConsistent V x r0 aVec (fun _ => b0) := by
        unfold verifierConsistent realTranscript
        intro h; apply ha; rw [← h]; funext j; rfl
      rw [simCondProb, hfilt, hNA1, realProb]
      simp [hvc]
  · have h1 := sum_realProb_eq_one P x
    unfold acceptProb
    simpa [verifierAccepts, V, hAx] using h1
  · unfold acceptProb
    simp [verifierAccepts, V, hAx]

/-- **Sharpness 2 — Soundness Necessity (`soundness_one_pzk_trivial_sharpness`):**
For EVERY language `L : Lang` (including undecidable languages), there is a 1-round public-coin
`PZK` protocol with completeness `1`, zero abort, exact simulation, and soundness error `1` — so
without a soundness bound `PZK` would contain every language, and the soundness hypothesis of
`fortnow87_pzk_subset_coAM_publicCoin` cannot be dropped. -/
theorem soundness_one_pzk_trivial_sharpness (L : Lang) :
    InPublicCoinPZK_params 1 1 L ∧ InPZK_k_params 1 1 1 L := by
  obtain ⟨V, P, S, hpub, h⟩ := trivial_publicCoin_protocol (A := fun _ => true) (core_const [true])
  have hpc : InPublicCoinPZK_params 1 1 L := ⟨V, P, S, hpub, fun x =>
    ⟨fun _ => ⟨le_of_eq ((h x).2.2.1 rfl).symm, by rw [(h x).1]; norm_num, (h x).2.1⟩,
     fun _ P' => acceptProb_le_one P' x⟩⟩
  exact ⟨hpc, inPublicCoinPZK_params_subset hpc⟩

/-- **Non-Vacuity (`pClass_subset_inPublicCoinPZK`):** every `PClass` language has a 1-round
public-coin `PZK` proof with perfect completeness and soundness error `0`; in particular the
hypothesis class of `fortnow87_pzk_subset_coAM_publicCoin` contains all of `P`. -/
theorem pClass_subset_inPublicCoinPZK {L : Lang} (hL : PClass L) : InPublicCoinPZK L := by
  obtain ⟨V, P, S, hpub, h⟩ := trivial_publicCoin_protocol hL
  exact ⟨V, P, S, hpub, fun x =>
    ⟨fun hx => ⟨by rw [(h x).2.2.1 hx]; norm_num, by rw [(h x).1]; norm_num, (h x).2.1⟩,
     fun hx P' => by rw [(h x).2.2.2 hx P']; positivity⟩⟩

/-- **Kernel-Checked Witness 1 — Carter–Wegman `m = 2, ℓ = 1` Exact 8-Key Table (`decide`):**
Verifies directly by kernel reduction (`decide`) on `AffineHashKey 2 1` (`8` keys):
1. `|AffineHashKey 2 1| = 8`;
2. Exact uniformity (`4 / 8` for every `(x, y)`);
3. Exact pairwise independence (`2 / 8` for every `x₁ ≠ x₂` and `(y₁, y₂)`);
4. Exact `co-AM` set-size gap: a 2-element set `S_big` (`|S_big| = 2 = 2^1`) hits target `0` on
   `6 / 8 ≥ 1 / 2` keys, whereas the empty set (`4 * 0 ≤ 2`) hits on `0 / 8 ≤ 1 / 4` keys, and a
   1-element set on `m = 2, ℓ = 2` (`4 * 1 ≤ 4`, `16` keys) hits target `0` on `4 / 16 = 1 / 4` keys. -/
theorem carter_wegman_concrete_decide_witness :
    Fintype.card (AffineHashKey 2 1) = 8 ∧
    (∀ (x : Fin 2 → Bool) (y : Fin 1 → Bool),
      (Finset.univ.filter (fun key : AffineHashKey 2 1 => evalAffineHash key x = y)).card = 4) ∧
    (∀ (x₁ x₂ : Fin 2 → Bool) (y₁ y₂ : Fin 1 → Bool), x₁ ≠ x₂ →
      (Finset.univ.filter (fun key : AffineHashKey 2 1 =>
        evalAffineHash key x₁ = y₁ ∧ evalAffineHash key x₂ = y₂)).card = 2) ∧
    ((Finset.univ.filter (fun key : AffineHashKey 2 1 =>
        ∃ x ∈ ({(fun _ => false), (fun _ => true)} : Finset (Fin 2 → Bool)),
          evalAffineHash key x = (fun _ => false))).card = 6) ∧
    ((Finset.univ.filter (fun key : AffineHashKey 2 2 =>
        ∃ x ∈ ({(fun _ => false)} : Finset (Fin 2 → Bool)),
          evalAffineHash key x = (fun _ => false))).card = 16) := by
  decide

/-- Concrete 2-bit public-coin verifier `demoVerifier` (`coinLen = 2`, `msgLen = 1`): on YES input
`[true]`, accepts iff `r.val % 2 = b.val`; on NO input `[false]`, rejects all `(r, b)`. -/
def demoVerifier : RoundVerifier 1 where
  coinLen := .const 2
  msgLen := .const 1
  vMsg := fun _ rW _ => rW
  vMsg_poly := core_snd_of core_fst
  vAccept := fun x rW bEnc =>
    x.headD false && ((rW.headD false) == ((fstWord bEnc.tail).headD false))
  vAccept_poly := by
    have hx := core_headDefFalse (core_fst_of core_fst)
    have hr := core_headDefFalse (core_snd_of core_fst)
    have hb := core_headDefFalse (core_fst_of (core_tailW_of core_snd))
    exact (core_andBool hx (core_notBool (core_xorBool hr hb))).of_eq fun u => by
      cases (fstWord (fstWord u)).headD false <;>
        cases (sndWord (fstWord u)).headD false <;>
        cases (fstWord (sndWord u).tail).headD false <;> rfl

/-- Concrete honest prover for `demoVerifier`: echoes bit `0` of the public verifier coin `r`. -/
def demoProver : RoundProver demoVerifier where
  prob := fun _ _ _ a b =>
    if wordOfFin 1 b = [a.headD false] then 1 else 0
  prob_nonneg := fun _ _ _ _ _ => by split_ifs <;> norm_num
  prob_sum_one := fun x _ _ a => by
    let b0 : Fin (2 ^ demoVerifier.msgLen.eval x.length) :=
      finOfWord 1 [a.headD false] rfl
    have h1 : ∀ b : Fin (2 ^ 1), wordOfFin 1 b = [a.headD false] ↔ b = b0 := fun b =>
      ⟨fun h => wordOfFin_injective 1 (by rw [h]; exact (wordOfFin_finOfWord 1 _ rfl).symm),
       fun h => by rw [h]; exact wordOfFin_finOfWord 1 _ rfl⟩
    have hsum : ∑ b : Fin (2 ^ 1), (if wordOfFin 1 b = [a.headD false] then (1 : ℚ) else 0) = 1 := by
      simp_rw [h1]
      rw [Finset.sum_ite_eq']
      simp
    exact hsum

/-- Concrete 3-bit simulator for `demoVerifier` (`8` coins): on YES input `[true]`, outputs each
valid `(r, [r], r_0)` once on coins `0..3` and aborts on `4..7` (`nonAbortFrac = 1/2`, exact match
with `demoProver`); on NO input `[false]`, concentrates all `4` non-aborting coins on `r = 0` so
`simCollisionSet` jumps from `4` (YES) to `16` (NO)! -/
def demoSimulator : PZKSimulator demoVerifier where
  simCoinLen := .const 3
  simRaw := fun x rhoW =>
    if rhoW.headD false then []
    else
      let rW := if x.headD false then rhoW.tail else [false, false]
      let bW := [rW.headD false]
      true :: pairWord rW (pairWord (encodeWordList [rW]) (encodeWordList [bW]))
  simRaw_poly := by
    have hx := core_fst
    have hrho := core_snd
    have hrt := core_tailW_of hrho
    have hrW := core_iteBool (core_headDefFalse hx) hrt (core_const [false, false])
    have hbW := core_headDefFalse hrW
    have hEncR := core_consBit_of (core_pair hrW (core_const [])) true
    have hEncB := core_consBit_of (core_pair hbW (core_const [])) true
    have hOut := core_consBit_of (core_pair hrW (core_pair hEncR hEncB)) true
    exact (core_iteBool (core_headDefFalse hrho) (core_const []) hOut).of_eq fun u => by
      simp only [encodeWordList]

/-- **Kernel-Checked Witness 2 — Concrete Finite-Coin `(P, V, S)` Instance (`decide`/`rfl`):**
Verifies directly by kernel computation (`decide`) on `demoVerifier`, `demoProver`, `demoSimulator`:
1. On YES `[true]`: `nonAbortFrac = 1/2`, `acceptProb demoProver [true] = 1`,
   `acceptProb (simProver demoSimulator) [true] = 1`, exact conditional distribution matching
   `simCondProb = realProb` on all views, and `|simCollisionSet| = 4`;
2. On NO `[false]`: cheating prover `simProver demoSimulator` achieves `acceptProb = 0`, while
   `|simCollisionSet| = 16` (`4×` collision jump matching `publicCoin_collision_gap`!). -/
theorem demo_pzk_concrete_decide_witness :
    (nonAbortSet demoSimulator [true]).card = 4 ∧
    nonAbortFrac demoSimulator [true] = (1 : ℚ) / 2 ∧
    acceptProb demoProver [true] = 1 ∧
    acceptProb (simProver demoSimulator) [true] = 1 ∧
    acceptProb (simProver demoSimulator) [false] = 0 ∧
    (simCollisionSet demoSimulator [true]).card = 4 ∧
    (simCollisionSet demoSimulator [false]).card = 16 ∧
    (∀ (r : Fin (2 ^ demoVerifier.coinLen.eval [true].length)) (aVec : Fin 1 → Word)
      (bVec : Fin 1 → Fin (2 ^ demoVerifier.msgLen.eval [true].length)),
      simCondProb demoSimulator [true] r aVec bVec = realProb demoProver [true] r aVec bVec) := by
  have hna : (nonAbortSet demoSimulator [true]).card = 4 := by decide
  have hcT : (simCollisionSet demoSimulator [true]).card = 4 := by decide
  have hcF : (simCollisionSet demoSimulator [false]).card = 16 := by decide
  have hnaF : nonAbortFrac demoSimulator [true] = (1 : ℚ) / 2 := by
    rw [nonAbortFrac, hna]; change (4 : ℚ) / (2 ^ 3 : ℚ) = 1 / 2; norm_num
  have haccP : acceptProb demoProver [true] = 1 := by
    have hrow : ∀ r : Fin 4,
        (∑ bVec : Fin 1 → Fin 2,
          if verifierAccepts demoVerifier [true] r bVec = true
          then realProb demoProver [true] r (realTranscript demoVerifier [true] r bVec) bVec
          else 0) = (1 : ℚ) / 4 := by
      intro r
      rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 2))
        _ (fun b => if verifierAccepts demoVerifier [true] r (fun _ => b) = true
          then realProb demoProver [true] r (realTranscript demoVerifier [true] r (fun _ => b)) (fun _ => b)
          else 0)
        (fun bVec => by
          have heq : (fun _ : Fin 1 => bVec 0) = bVec := funext fun j => by
            have := Subsingleton.elim j 0; subst this; rfl
          simp [Equiv.funUnique, heq])]
      have hvc : ∀ b : Fin 2,
          verifierConsistent demoVerifier [true] r
            (realTranscript demoVerifier [true] r (fun _ => b)) (fun _ => b) :=
        fun _ => rfl
      simp only [Fin.sum_univ_two, realProb, hvc, ↓reduceIte, proverPathProb, Fin.prod_univ_one]
      fin_cases r <;>
        (simp [verifierAccepts, realTranscript, demoVerifier, demoProver, PolyExpr.eval,
          encodeWordList, allProverWords, wordOfFin, fstWord_pairWord]; norm_num)
    unfold acceptProb
    change (∑ r : Fin 4, ∑ bVec : Fin 1 → Fin 2,
      if verifierAccepts demoVerifier [true] r bVec = true
      then realProb demoProver [true] r (realTranscript demoVerifier [true] r bVec) bVec
      else 0) = 1
    simp_rw [hrow]
    norm_num
  have hcanon : ∀ ρ : Fin (2 ^ demoSimulator.simCoinLen.eval [true].length),
      ((simOutput demoSimulator [true] ρ).all fun v =>
        decide (v.2.1 = fun _ => wordOfFin (demoVerifier.coinLen.eval [true].length) v.1)) = true := by
    decide
  have hmatchCanon : ∀ (r : Fin (2 ^ demoVerifier.coinLen.eval [true].length))
      (bVec : Fin 1 → Fin (2 ^ demoVerifier.msgLen.eval [true].length)),
      (Finset.univ.filter (fun ρ : Fin (2 ^ demoSimulator.simCoinLen.eval [true].length) =>
        simOutput demoSimulator [true] ρ = some (r, fun _ => wordOfFin _ r, bVec))).card =
        if wordOfFin 1 (bVec 0) =
            [(wordOfFin (demoVerifier.coinLen.eval [true].length) r).headD false] then 1 else 0 := by
    decide
  have hsimMatch : ∀ (r : Fin (2 ^ demoVerifier.coinLen.eval [true].length))
      (aVec : Fin 1 → Word) (bVec : Fin 1 → Fin (2 ^ demoVerifier.msgLen.eval [true].length)),
      simCondProb demoSimulator [true] r aVec bVec = realProb demoProver [true] r aVec bVec := by
    intro r aVec bVec
    have h4 : (2 ^ demoVerifier.coinLen.eval [true].length : ℚ) = 4 := by
      norm_num [demoVerifier, PolyExpr.eval]
    by_cases ha : aVec = fun _ => wordOfFin (demoVerifier.coinLen.eval [true].length) r
    · subst ha
      have hvc : verifierConsistent demoVerifier [true] r
          (fun _ => wordOfFin (demoVerifier.coinLen.eval [true].length) r) bVec := rfl
      have hpr : proverPathProb demoProver [true]
          (fun _ => wordOfFin (demoVerifier.coinLen.eval [true].length) r) bVec =
          if wordOfFin 1 (bVec 0) =
            [(wordOfFin (demoVerifier.coinLen.eval [true].length) r).headD false] then 1 else 0 := by
        simp [proverPathProb, demoProver]
      unfold simCondProb realProb
      rw [hmatchCanon r bVec, hna, hpr, h4]
      simp only [hvc, ↓reduceIte]
      split_ifs <;> norm_num
    · have hfilt : (Finset.univ.filter (fun ρ : Fin (2 ^ demoSimulator.simCoinLen.eval [true].length) =>
          simOutput demoSimulator [true] ρ = some (r, aVec, bVec))).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ρ _ hρ
        have hc := hcanon ρ
        rw [hρ] at hc
        exact ha (of_decide_eq_true hc)
      have hvc : ¬verifierConsistent demoVerifier [true] r aVec bVec := fun h =>
        ha (by rw [← h]; rfl)
      unfold simCondProb realProb
      rw [hfilt]
      simp only [hvc, ↓reduceIte, Nat.cast_zero, zero_div]
  have haccST : acceptProb (simProver demoSimulator) [true] = 1 :=
    (simProver_acceptProb_eq_on_yes (by rw [hnaF]) hsimMatch).trans haccP
  have haccSF : acceptProb (simProver demoSimulator) [false] = 0 := by
    unfold acceptProb
    simp [verifierAccepts, demoVerifier]
  exact ⟨hna, hnaF, haccP, haccST, haccSF, hcT, hcF, hsimMatch⟩

end PNP.Fortnow87PZKInCoAMAndCollapseTheorem
