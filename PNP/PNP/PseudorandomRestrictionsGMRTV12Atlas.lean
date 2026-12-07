/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import PNP.NisanZuckermanExtractorCore
import PNP.NisanZuckermanBlockSourcePRG
import PNP.NisanZuckermanRLVsSpacePRG
import PNP.PigeonholeTreeResolution
import PNP.RegularResAndROBP
import PNP.AC0ParityLowerBound
import PNP.HardnessVsRandomnessNW
import PNP.NaturalProofsBarrier
import PNP.GMRTV12PseudorandomRestrictCore
import PNP.GMRTV12IteratedRestrictionPRGCore
import PNP.GMRTV12ROCNFFoolingTheorem

/-!
# GMRTV (`2012`) Milder Pseudorandom Restrictions Atlas (`PseudorandomRestrictionsGMRTV12Atlas`)

Cross-module synthesis and landscape bridges for Parikshit Gopalan, Raghu Meka, Omer Reingold,
Luca Trevisan, and Salil Vadhan (*Better Pseudorandom Generators from Milder Pseudorandom
Restrictions*, *2012 IEEE 53rd Annual Symposium on Foundations of Computer Science (FOCS 2012)*,
pp. 120–129, 2012, `doi:10.1109/focs.2012.77`), connecting our three core modules
(`GMRTV12PseudorandomRestrictCore`, `GMRTV12IteratedRestrictionPRGCore`,
`GMRTV12ROCNFFoolingTheorem`) to five live pillars of the repository:

1. **Nisan / Nisan–Zuckerman Space-Bounded PRG Contrast (`Section 1`):**
   - `gmrtv12_vs_nisan_seed_separation`: Contrasts Nisan's `O(log² n)`-seed `ROBP` generator
     (`NisanZuckermanRLVsSpacePRG.nisanPRG_explicit_param`, seed `≥ 9 * d ^ 2` for `n = 2 ^ d`)
     against our explicit GMRTV generator `gmrtvROCNFPRG` (seed `< d ^ 2` for all sufficiently
     large `d` at any fixed error `1 / 2 ^ e`), proving a strict sub-`log² n` separation.
   - `roClauseToNZROBP` & `roClauseToNZROBP_eval`: Embeds every read-once clause directly into
     `NisanZuckermanBlockSourcePRG.ROBP 2 n` preserving exact Boolean semantics.
2. **Regular Resolution & `SearchROBP` Duality Bridge (`Section 2`):**
   - `rocnfToResCNF` & `rocnfToResCNF_eval`: Semantics-preserving compilation of `ROCNF n` into
     `PigeonholeTreeResolution.CNF n`.
   - `rocnf_nonempty_no_regularRes_or_searchROBP`: Every nonempty-clause `ROCNF n` has strictly
     positive uniform acceptance `∏ (1 - 2^{-|C|}) > 0`, hence is satisfiable and admits neither a
     `RegularResProof` nor a `SearchROBP` refutation (coupled with `regularRes_searchROBP_equiv`).
   - `gmrtv12_rocnf_sat_witness_for_resCNF`: Whenever `probEvent unif f.eval > 1 / E`,
     `gmrtvROCNFPRG n E` explicitly outputs a satisfying assignment for `rocnfToResCNF f`.
3. **`AC⁰` Parity Lower Bound vs. Pseudorandom Restrictions Bridge (`Section 3`):**
   - `rocnfToAC0CNF`, `rocnfToAC0CNF_eval`, and `parityVec_iff_chi_univ`: Exact semantic bridges
     to `AC0ParityLowerBound.CNF` and `AC0ParityLowerBound.parityVec`.
   - `parity_not_rocnf`: For every `n ≥ 3`, `AC0ParityLowerBound.parity_cnf_requires_exp_clauses`
     (`2 ^ (n - 1)` clauses) implies no `ROCNF n` (at most `n` nonempty clauses) computes parity,
     paired with `parity_not_fooled_by_pred_kwise` (`(n - 1)`-wise independence fails on parity).
4. **Hardness-vs-Randomness NW PRG Bridge (`Section 4`):**
   - `distinguishGap_eq_abs_probEvent_sub`: Exact rational equality between
     `HardnessVsRandomnessNW.distinguishGap` and `|probEvent (mapDist G U_d) P - probEvent U_m P|`.
   - `gmrtv12_rocnf_not_distinguishesWithInvAdv` & `gmrtv12_rodnf_not_distinguishesWithInvAdv`:
     Unconditional inverse-advantage fooling (`¬ DistinguishesWithInvAdv`) for all `ROCNF`/`RODNF`
     without any circuit-hardness assumption, contrasted with conditional NW PRGs.
5. **Natural Proofs Barrier Bridge & Master Synthesis (`Section 5`):**
   - `gmrtv12_hits_rocnf_natural_property`: Any useful, large `TruthTableProperty` computable by
     an `ROCNF` on `2 ^ n` bits is explicitly hit by `gmrtvROCNFPRG`, producing a hard truth table
     outside `HasCircuitOfBitSize`, juxtaposed with `razborov_rudich_natural_proofs_barrier`.
   - `gmrtv12_milder_restrictions_atlas`: Master theorem packaging all flagship results.

## Honest Scope & Follow-Up Directions

- **Exact Scope Achieved:** This 4-module development proves unconditional explicit `1 / E` fooling
  for **every** `n`-variable read-once CNF (`ROCNF n`) and read-once DNF (`RODNF n`) with closed-form
  seed length `O(log log(n E) * (log n + (log E + log log log(n E))²))` — specifically
  `O(log n · log log n)` for any fixed error `1 / E`, unconditionally beating `(log₂ n)²` for all
  sufficiently large `n` — together with explicit large-weight `k`-wise fooling, bounded-clause
  Bonferroni small-bias fooling, concrete non-vacuity witnesses, and sharpness lower bounds.
- **Distinct Follow-Ups Outside This Development:** GMRTV (`2012`) also extends milder pseudorandom
  restrictions to arbitrary-depth read-once De Morgan formulas (achieving seed
  `O(log(n / ε) · (log log(n / ε))²)` via read-once formula depth-reduction and conditioning), and
  subsequent work by Forbes–Kelley and Meka–Reingold–Tal refines pseudorandom restrictions to
  arbitrary-order width-3 and general space-bounded `ROBP`s; those extensions are distinct follow-up
  targets not mechanized here.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PseudorandomRestrictionsGMRTV12Atlas

open PNP.NisanZuckermanExtractorCore
open PNP.NisanZuckermanBlockSourcePRG
open PNP.NisanZuckermanRLVsSpacePRG
open PNP.GMRTV12PseudorandomRestrictCore
open PNP.GMRTV12IteratedRestrictionPRGCore
open PNP.GMRTV12ROCNFFoolingTheorem

/-! ## Section 1: Nisan / Nisan–Zuckerman Space-Bounded PRG Contrast -/

section NisanContrastBridge

/-- Embed any read-once clause `c : ROClause n` directly as a width-2 layered
`NisanZuckermanBlockSourcePRG.ROBP 2 n` (`state 0` = clause not yet satisfied, `state 1` = clause
satisfied). -/
def roClauseToNZROBP {n : Nat} (c : ROClause n) : ROBP 2 n where
  start := ⟨0, by decide⟩
  step i s b :=
    if s.1 = 1 then ⟨1, by decide⟩
    else if c.lits.any (fun l => decide (l.var = i) && (if l.neg then !b else b)) then
      ⟨1, by decide⟩
    else ⟨0, by decide⟩
  acc s := decide (s.1 = 1)

/-- Semantic soundness of `roClauseToNZROBP`: evaluating the width-2 ROBP on `x` equals `c.eval x`. -/
theorem roClauseToNZROBP_eval {n : Nat} (c : ROClause n) (x : Fin n → Bool) :
    robpEval (roClauseToNZROBP c) x = c.eval x := by
  have hrun : ∀ (m : Nat) (hm : 0 + m ≤ n),
      (robpRunFrom (roClauseToNZROBP c) (roClauseToNZROBP c).start 0 m hm
        (fun i => x ⟨i.1, by omega⟩)).1 =
        if c.lits.any (fun l => decide (l.var.1 < m) && l.eval x) then 1 else 0 := by
    intro m
    induction m with
    | zero =>
        intro hm
        simp [robpRunFrom, roClauseToNZROBP]
    | succ m ih =>
        intro hm
        have hm' : 0 + m ≤ n := by omega
        have hstep :
            robpRunFrom (roClauseToNZROBP c) (roClauseToNZROBP c).start 0 (m + 1) hm
              (fun i => x ⟨i.1, by omega⟩) =
            (roClauseToNZROBP c).step ⟨0 + m, by omega⟩
              (robpRunFrom (roClauseToNZROBP c) (roClauseToNZROBP c).start 0 m hm'
                (fun i => x ⟨i.1, by omega⟩))
              (x ⟨m, by omega⟩) := rfl
        rw [hstep]
        have hih := ih hm'
        set s := robpRunFrom (roClauseToNZROBP c) (roClauseToNZROBP c).start 0 m hm'
          (fun i => x ⟨i.1, by omega⟩)
        change ((roClauseToNZROBP c).step ⟨0 + m, by omega⟩ s (x ⟨m, by omega⟩)).1 = _
        unfold roClauseToNZROBP
        dsimp only
        rw [hih]
        have hzm : (⟨0 + m, by omega⟩ : Fin n) = ⟨m, by omega⟩ := Fin.ext (Nat.zero_add m)
        rw [hzm]
        have hlt_or :
            c.lits.any (fun l => decide (l.var.1 < m + 1) && l.eval x) =
            (c.lits.any (fun l => decide (l.var.1 < m) && l.eval x) ||
              c.lits.any (fun l => decide (l.var = ⟨m, by omega⟩) &&
                (if l.neg then !x ⟨m, by omega⟩ else x ⟨m, by omega⟩))) := by
          have hlit_eq : ∀ l : Literal n,
              (decide (l.var.1 < m + 1) && l.eval x) =
              ((decide (l.var.1 < m) && l.eval x) ||
                (decide (l.var = ⟨m, by omega⟩) &&
                  (if l.neg then !x ⟨m, by omega⟩ else x ⟨m, by omega⟩))) := by
            intro l
            by_cases h1 : l.var.1 < m
            · have h2 : l.var.1 < m + 1 := by omega
              have hne : l.var ≠ ⟨m, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              simp [h1, h2, hne]
            · by_cases h2 : l.var = ⟨m, by omega⟩
              · have hv : l.var.1 = m := congrArg Fin.val h2
                have hlt : m < m + 1 := by omega
                simp [h1, h2, hv, hlt, Literal.eval]
              · have hnot : ¬ (l.var.1 < m + 1) := by
                  intro hlt; apply h2; ext; dsimp; omega
                simp [h1, h2, hnot]
          induction c.lits with
          | nil => simp
          | cons l ls ihls =>
              simp only [List.any_cons, hlit_eq l, ihls]
              cases (decide (l.var.1 < m) && l.eval x) <;>
                cases (decide (l.var = ⟨m, by omega⟩) &&
                  if l.neg then !x ⟨m, by omega⟩ else x ⟨m, by omega⟩) <;>
                cases (ls.any fun l => decide (l.var.1 < m) && l.eval x) <;>
                cases (ls.any fun l => decide (l.var = ⟨m, by omega⟩) &&
                  if l.neg then !x ⟨m, by omega⟩ else x ⟨m, by omega⟩) <;> rfl
        rw [hlt_or]
        cases (c.lits.any fun l => decide (l.var.1 < m) && l.eval x) <;>
          cases (c.lits.any fun l => decide (l.var = ⟨m, by omega⟩) &&
            if l.neg then !x ⟨m, by omega⟩ else x ⟨m, by omega⟩) <;> simp
  unfold robpEval
  have hfin := hrun n (by omega)
  have hall : c.lits.any (fun l => decide (l.var.1 < n) && l.eval x) = c.eval x := by
    unfold ROClause.eval
    congr 1; funext l; simp [l.var.isLt]
  have hx_eq : (fun i : Fin n => x ⟨i.1, by omega⟩) = x := funext fun i => by simp
  rw [hx_eq] at hfin
  set s := robpRunFrom (roClauseToNZROBP c) (roClauseToNZROBP c).start 0 n (by omega) x
  change (roClauseToNZROBP c).acc s = c.eval x
  unfold roClauseToNZROBP
  dsimp only
  rw [hfin, hall]
  cases c.eval x <;> rfl

/-- **Strict Sub-`(log₂ n)²` Seed Separation Against Nisan's `ROBP` PRG
(`gmrtv12_vs_nisan_seed_separation`):**
For every fixed width exponent `S` and error exponent `e`, there exists `d₀` such that for all
`d ≥ d₀` (`n = 2 ^ d`):
1. Nisan's explicit `ROBP` generator (`nisanPRG_explicit_param S d e`) fools width-`2 ^ S`
   length-`2 ^ d` ROBPs within `1 / 2 ^ e` with seed length `≥ 9 * d ^ 2`;
2. GMRTV's explicit generator `gmrtvROCNFPRG (2 ^ d) (2 ^ e)` fools EVERY `ROCNF (2 ^ d)` and
   `RODNF (2 ^ d)` within `1 / 2 ^ e` with strictly smaller seed length `< d ^ 2` (more than a
   factor of `9` below Nisan's seed length, and asymptotically `o(d ^ 2)`!). -/
theorem gmrtv12_vs_nisan_seed_separation (S e : Nat) :
    ∃ d₀ : Nat, ∀ d : Nat, d₀ ≤ d →
      let n := 2 ^ d
      let k := 7 * S + 3 * d + 3 * e + 8
      9 * d ^ 2 ≤ nisanSeedLen k d ∧
      gmrtvROCNFSeedLen n (2 ^ e) < d ^ 2 ∧
      gmrtvROCNFSeedLen n (2 ^ e) < nisanSeedLen k d ∧
      robpFools (2 ^ S) n
        (fun seed => takePrefixBits (Nat.le_mul_of_pos_right n (by omega : 0 < k))
          (nisanPRG k d seed))
        ((1 : ℚ) / (2 : ℚ) ^ e) ∧
      (∀ f : ROCNF n,
        |probEvent (gmrtvROCNFDist n (2 ^ e)) f.eval -
          probEvent (unifDist (Fin n → Bool)) f.eval| ≤ (1 : ℚ) / (2 : ℚ) ^ e) ∧
      (∀ g : RODNF n,
        |probEvent (gmrtvROCNFDist n (2 ^ e)) g.eval -
          probEvent (unifDist (Fin n → Bool)) g.eval| ≤ (1 : ℚ) / (2 : ℚ) ^ e) := by
  obtain ⟨N₀, hN₀⟩ := gmrtvROCNFSeedLen_beats_log_sq (2 ^ e)
  refine ⟨Nat.clog 2 (N₀ + 1), fun d hd => ?_⟩
  intro n k
  have hn_ge : N₀ ≤ n := by
    have h1 : N₀ + 1 ≤ 2 ^ Nat.clog 2 (N₀ + 1) := Nat.le_pow_clog (by decide) (N₀ + 1)
    have h2 : 2 ^ Nat.clog 2 (N₀ + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    dsimp only [n]; omega
  have hclog_n : Nat.clog 2 n = d := Nat.clog_pow 2 d (by decide)
  have hgmrtv_lt : gmrtvROCNFSeedLen n (2 ^ e) < d ^ 2 := by
    have hlt := hN₀ n hn_ge
    rwa [hclog_n] at hlt
  obtain ⟨hnisan_len, hnisan_fools⟩ := nisanPRG_explicit_param S d e
  have hnisan_ge : 9 * d ^ 2 ≤ nisanSeedLen k d := by
    rw [hnisan_len]
    have h1 : 3 * d ≤ 7 * S + 3 * d + 3 * e + 8 := by omega
    have h2 : 3 * d ≤ 1 + 3 * d := by omega
    have h3 : (3 * d) * (3 * d) ≤ (7 * S + 3 * d + 3 * e + 8) * (1 + 3 * d) :=
      Nat.mul_le_mul h1 h2
    have h4 : (3 * d) * (3 * d) = 9 * d ^ 2 := by ring
    omega
  have h2e_pos : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by decide)
  have h2e_cast : ((2 ^ e : Nat) : ℚ) = (2 : ℚ) ^ e := by exact_mod_cast rfl
  refine ⟨hnisan_ge, hgmrtv_lt, by omega, hnisan_fools, ?_, ?_⟩
  · intro f
    have hf := gmrtv12_rocnf_prg_theorem n (2 ^ e) h2e_pos f
    rwa [h2e_cast] at hf
  · intro g
    have hg := gmrtv12_rodnf_prg_theorem n (2 ^ e) h2e_pos g
    rwa [h2e_cast] at hg

end NisanContrastBridge

/-! ## Section 2: Regular Resolution & `SearchROBP` Duality Bridge -/

section ResolutionAndSearchROBPBridge

/-- Compile a read-once literal into `PigeonholeTreeResolution.Lit`. -/
def roLitToResLit {n : Nat} (l : Literal n) : PigeonholeTreeResolution.Lit n where
  var := l.var
  sign := !l.neg

/-- Compile a read-once clause into `PigeonholeTreeResolution.Clause`. -/
def roClauseToResClause {n : Nat} (c : ROClause n) : PigeonholeTreeResolution.Clause n :=
  c.lits.map roLitToResLit

/-- Compile a read-once CNF into `PigeonholeTreeResolution.CNF`. -/
def rocnfToResCNF {n : Nat} (f : ROCNF n) : PigeonholeTreeResolution.CNF n :=
  f.clauses.map roClauseToResClause

/-- Exact semantic preservation of `rocnfToResCNF`. -/
theorem rocnfToResCNF_eval {n : Nat} (f : ROCNF n) (x : Fin n → Bool) :
    PigeonholeTreeResolution.CNF.eval (rocnfToResCNF f) x = f.eval x := by
  have hlit : ∀ l : Literal n, (roLitToResLit l).eval x = l.eval x := fun l => by
    unfold roLitToResLit PigeonholeTreeResolution.Lit.eval Literal.eval
    cases l.neg <;> cases x l.var <;> rfl
  have hcl : ∀ c : ROClause n,
      PigeonholeTreeResolution.Clause.eval (roClauseToResClause c) x = c.eval x := fun c => by
    unfold roClauseToResClause PigeonholeTreeResolution.Clause.eval ROClause.eval
    rw [List.any_map]
    congr 1; funext l; exact hlit l
  unfold rocnfToResCNF PigeonholeTreeResolution.CNF.eval ROCNF.eval
  rw [List.all_map]
  congr 1; funext c; exact hcl c

/-- Any read-once CNF whose clauses are all nonempty (`1 ≤ c.width`) has strictly positive uniform
acceptance probability (`0 < probEvent unif f.eval`). -/
theorem rocnf_expect_unif_pos_of_nonempty {n : Nat} (f : ROCNF n)
    (hne : ∀ c ∈ f.clauses, 1 ≤ c.width) :
    0 < probEvent (unifDist (Fin n → Bool)) f.eval := by
  rw [rocnf_expect_unif]
  have haux : ∀ cs : List (ROClause n), (∀ c ∈ cs, 1 ≤ c.width) →
      0 < (cs.map (fun c => 1 - (1 : ℚ) / (2 : ℚ) ^ c.width)).prod := by
    intro cs hcs
    induction cs with
    | nil => simp
    | cons c cs ih =>
        simp only [List.map_cons, List.prod_cons]
        have hc1 : 1 ≤ c.width := hcs c List.mem_cons_self
        have h2 : (2 : ℚ) ≤ (2 : ℚ) ^ c.width := by
          have : 2 ≤ 2 ^ c.width := by
            have := Nat.pow_le_pow_right (show 0 < 2 by decide) hc1
            simpa using this
          exact_mod_cast this
        have hpos1 : (0 : ℚ) < 1 - (1 : ℚ) / (2 : ℚ) ^ c.width := by
          have hle : (1 : ℚ) / (2 : ℚ) ^ c.width ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) h2
          linarith
        exact mul_pos hpos1 (ih (fun d hd => hcs d (List.mem_cons_of_mem c hd)))
  exact haux f.clauses hne

/-- **Nonempty Read-Once CNFs Admit No Regular Resolution or `SearchROBP` Refutation
(`rocnf_nonempty_no_regularRes_or_searchROBP`):**
Every read-once CNF with nonempty clauses is satisfiable (`0 < probEvent unif f.eval`), so by
`RegularResAndROBP.regularRes_sound` and `RegularResAndROBP.searchROBP_sound`, its compiled
`PigeonholeTreeResolution.CNF` admits neither a `RegularResProof` nor a `SearchROBP` refutation. -/
theorem rocnf_nonempty_no_regularRes_or_searchROBP {n : Nat} (f : ROCNF n)
    (hne : ∀ c ∈ f.clauses, 1 ≤ c.width) :
    (∃ x : Fin n → Bool, PigeonholeTreeResolution.CNF.eval (rocnfToResCNF f) x = true) ∧
    IsEmpty (RegularResAndROBP.RegularResProof (rocnfToResCNF f)) ∧
    IsEmpty (RegularResAndROBP.SearchROBP (rocnfToResCNF f)) := by
  have hpos := rocnf_expect_unif_pos_of_nonempty f hne
  have hsat : ∃ x : Fin n → Bool, f.eval x = true := by
    by_contra hall
    push Not at hall
    have hzero : probEvent (unifDist (Fin n → Bool)) f.eval = 0 := by
      rw [probEvent_eq_expect_ite]; unfold expect
      refine Finset.sum_eq_zero fun x _ => ?_
      simp [hall x]
    linarith
  obtain ⟨x, hx⟩ := hsat
  have hx_res : PigeonholeTreeResolution.CNF.eval (rocnfToResCNF f) x = true := by
    rw [rocnfToResCNF_eval]; exact hx
  refine ⟨⟨x, hx_res⟩, ⟨fun π => ?_⟩, ⟨fun B => ?_⟩⟩
  · have hunsat := RegularResAndROBP.regularRes_sound π x
    rw [hx_res] at hunsat; cases hunsat
  · have hunsat := RegularResAndROBP.searchROBP_sound B x
    rw [hx_res] at hunsat; cases hunsat

/-- **Explicit GMRTV Satisfying-Assignment Hitting for Compiled Resolution CNFs
(`gmrtv12_rocnf_sat_witness_for_resCNF`):**
Whenever `probEvent unif f.eval > 1 / E` (`1 ≤ E`), there exists a seed `z` of length
`gmrtvROCNFSeedLen n E` whose GMRTV output `gmrtvROCNFPRG n E z` satisfies `rocnfToResCNF f`. -/
theorem gmrtv12_rocnf_sat_witness_for_resCNF (n E : Nat) (hE : 1 ≤ E) (f : ROCNF n)
    (hdense : (1 : ℚ) / (E : ℚ) < probEvent (unifDist (Fin n → Bool)) f.eval) :
    ∃ z : Fin (gmrtvROCNFSeedLen n E) → Bool,
      PigeonholeTreeResolution.CNF.eval (rocnfToResCNF f) (gmrtvROCNFPRG n E z) = true := by
  have hfool := gmrtv12_rocnf_prg_theorem n E hE f
  have hDpos : 0 < probEvent (gmrtvROCNFDist n E) f.eval := by
    have hlo := (abs_le.mp hfool).1
    linarith
  by_contra hall
  push Not at hall
  have hzero : probEvent (gmrtvROCNFDist n E) f.eval = 0 := by
    unfold gmrtvROCNFDist
    rw [probEvent_eq_expect_ite, expect_mapDist]
    unfold expect
    refine Finset.sum_eq_zero fun z _ => ?_
    have hz : f.eval (gmrtvROCNFPRG n E z) = false := by
      have hne : f.eval (gmrtvROCNFPRG n E z) ≠ true := by
        rw [← rocnfToResCNF_eval]; exact hall z
      exact Bool.eq_false_iff.mpr hne
    dsimp only
    rw [hz]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
  linarith

end ResolutionAndSearchROBPBridge

/-! ## Section 3: `AC⁰` Parity Lower Bound vs. Pseudorandom Restrictions Bridge -/

section AC0ParityBridge

/-- Compile a read-once literal into `AC0ParityLowerBound.Literal`. -/
def roLitToAC0Lit {n : Nat} (l : Literal n) : AC0ParityLowerBound.Literal n where
  var := l.var
  pos := !l.neg

/-- Compile a read-once clause into `AC0ParityLowerBound.Clause`. -/
def roClauseToAC0Clause {n : Nat} (c : ROClause n) : AC0ParityLowerBound.Clause n :=
  c.lits.map roLitToAC0Lit

/-- Compile a read-once CNF into `AC0ParityLowerBound.CNF`. -/
def rocnfToAC0CNF {n : Nat} (f : ROCNF n) : AC0ParityLowerBound.CNF n :=
  f.clauses.map roClauseToAC0Clause

/-- Exact semantic preservation of `rocnfToAC0CNF`. -/
theorem rocnfToAC0CNF_eval {n : Nat} (f : ROCNF n) (x : Fin n → Bool) :
    AC0ParityLowerBound.CNF.eval x (rocnfToAC0CNF f) = f.eval x := by
  have hlit : ∀ l : Literal n, AC0ParityLowerBound.Literal.eval x (roLitToAC0Lit l) = l.eval x := by
    intro l; unfold roLitToAC0Lit AC0ParityLowerBound.Literal.eval Literal.eval
    cases l.neg <;> simp
  have hcl : ∀ c : ROClause n,
      AC0ParityLowerBound.Clause.eval x (roClauseToAC0Clause c) = c.eval x := fun c => by
    unfold roClauseToAC0Clause AC0ParityLowerBound.Clause.eval ROClause.eval
    rw [List.any_map]
    congr 1; funext l; exact hlit l
  unfold rocnfToAC0CNF AC0ParityLowerBound.CNF.eval ROCNF.eval
  rw [List.all_map]
  congr 1; funext c; exact hcl c

/-- Exact bridge between `AC0ParityLowerBound.parityWord` and `List.foldr xor false`. -/
theorem parityWord_eq_foldr_xor (bs : List Bool) :
    AC0ParityLowerBound.parityWord bs = bs.foldr xor false := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      rw [AC0ParityLowerBound.parityWord_cons, ih, List.foldr_cons]

/-- Exact bridge between `AC0ParityLowerBound.parityVec` and the full parity character
`chi Finset.univ`: `decide (chi Finset.univ x = 1) = !AC0ParityLowerBound.parityVec x`. -/
theorem parityVec_iff_chi_univ {n : Nat} (x : Fin n → Bool) :
    decide (chi (Finset.univ : Finset (Fin n)) x = 1) = !AC0ParityLowerBound.parityVec x := by
  rw [chi_univ_eq_boolSign_foldr_xor]
  unfold AC0ParityLowerBound.parityVec boolSign
  rw [parityWord_eq_foldr_xor]
  cases (List.ofFn x).foldr xor false <;> decide

/-- **Read-Once CNF Impossibility for `PARITY_n` (`parity_not_rocnf`):**
For every `n ≥ 3`, NO read-once CNF `f : ROCNF n` computes `AC0ParityLowerBound.parityVec`:
by `AC0ParityLowerBound.parity_cnf_requires_exp_clauses`, any depth-2 CNF computing parity needs
at least `2 ^ (n - 1)` clauses, whereas any nonempty-clause `ROCNF n` has at most `n < 2 ^ (n - 1)`
clauses (and any empty-clause `ROCNF n` is identically `false`). -/
theorem parity_not_rocnf {n : Nat} (hn : 3 ≤ n) (f : ROCNF n) :
    ¬ (∀ x : Fin n → Bool, f.eval x = AC0ParityLowerBound.parityVec x) := by
  intro hf
  by_cases hemp : ∃ c ∈ f.clauses, c.width = 0
  · obtain ⟨c, hc, hw0⟩ := hemp
    have hnil : c.lits = [] := List.eq_nil_of_length_eq_zero hw0
    let x1 : Fin n → Bool := fun i => decide (i.1 = 0)
    have hf0 : f.eval x1 = false := by
      unfold ROCNF.eval; rw [List.all_eq_false]
      exact ⟨c, hc, by simp [ROClause.eval, hnil]⟩
    have hpar1 : AC0ParityLowerBound.parityVec x1 = true := by
      unfold AC0ParityLowerBound.parityVec
      rw [parityWord_eq_foldr_xor]
      have hof : List.ofFn x1 = true :: List.replicate (n - 1) false := by
        apply List.ext_getElem (by simp; omega)
        intro k hk1 hk2
        simp only [List.getElem_ofFn, x1]
        cases k with
        | zero => simp
        | succ k' => simp
      rw [hof, List.foldr_cons]
      have hrep : ∀ m : Nat, (List.replicate m false).foldr xor false = false := by
        intro m; induction m with
        | zero => rfl
        | succ m ih => simp [List.replicate_succ, ih]
      rw [hrep (n - 1)]; rfl
    have hcon := hf x1
    rw [hf0, hpar1] at hcon; cases hcon
  · push Not at hemp
    have hne : ∀ c ∈ f.clauses, 1 ≤ c.width := fun c hc => Nat.pos_of_ne_zero (hemp c hc)
    have hlen_le : f.clauses.length ≤ n := ROCNF.clauses_length_le_of_nonempty f hne
    have hexp : 2 ^ (n - 1) ≤ (rocnfToAC0CNF f).length := by
      refine AC0ParityLowerBound.parity_cnf_requires_exp_clauses (by omega) (rocnfToAC0CNF f) ?_
      intro w hw
      rw [rocnfToAC0CNF_eval, hf, AC0ParityLowerBound.parityVec_wordAssignment hw]
    have hlen_eq : (rocnfToAC0CNF f).length = f.clauses.length := List.length_map _
    have hlt_gen : ∀ k : Nat, 3 + k < 2 ^ (3 + k - 1) := by
      intro k
      induction k with
      | zero => decide
      | succ k ih =>
          have heq : 3 + (k + 1) - 1 = (3 + k - 1) + 1 := by omega
          rw [heq, Nat.pow_succ]
          omega
    have hlt : n < 2 ^ (n - 1) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
      rw [hk]
      exact hlt_gen k
    omega

end AC0ParityBridge

/-! ## Section 4: Hardness-vs-Randomness NW PRG Bridge -/

section NWDistinguisherBridge

private theorem list_filter_allFinVecs_length (m : Nat) (P : (Fin m → Bool) → Bool) :
    ((HardnessVsRandomnessNW.allFinVecs m).filter P).length =
      ∑ v : Fin m → Bool, if P v = true then 1 else 0 := by
  classical
  have hnd : ((HardnessVsRandomnessNW.allFinVecs m).filter P).Nodup :=
    (HardnessVsRandomnessNW.allFinVecs_nodup m).filter P
  rw [← List.toFinset_card_of_nodup hnd]
  have hset : ((HardnessVsRandomnessNW.allFinVecs m).filter P).toFinset =
      Finset.univ.filter (fun v : Fin m → Bool => P v = true) := by
    ext v; simp [HardnessVsRandomnessNW.mem_allFinVecs]
  rw [hset, Finset.card_filter]

private theorem probEvent_unif_eq_filter_div {m : Nat} (P : (Fin m → Bool) → Bool) :
    probEvent (unifDist (Fin m → Bool)) P =
      (((HardnessVsRandomnessNW.allFinVecs m).filter P).length : ℚ) / (2 : ℚ) ^ m := by
  unfold probEvent
  have hcard : (Fintype.card (Fin m → Bool) : ℚ) = (2 : ℚ) ^ m := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast; rfl
  simp only [unifDist_apply, hcard, list_filter_allFinVecs_length, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp [div_eq_mul_inv]

/-- Exact rational equality relating `HardnessVsRandomnessNW.distinguishGap` to the statistical
fooling error `|probEvent (mapDist G U_d) P - probEvent U_m P|` for any predicate `P`. -/
theorem distinguishGap_eq_abs_probEvent_sub {d m : Nat}
    (G : (Fin d → Bool) → (Fin m → Bool)) (P : (Fin m → Bool) → Bool) :
    (HardnessVsRandomnessNW.distinguishGap d m G P : ℚ) / ((2 : ℚ) ^ d * (2 : ℚ) ^ m) =
      |probEvent (mapDist G (unifDist (Fin d → Bool))) P -
        probEvent (unifDist (Fin m → Bool)) P| := by
  have hg : probEvent (mapDist G (unifDist (Fin d → Bool))) P =
      (HardnessVsRandomnessNW.genAcceptCount d m G P : ℚ) / (2 : ℚ) ^ d := by
    rw [probEvent_mapDist]
    exact probEvent_unif_eq_filter_div (fun z => P (G z))
  have hu : probEvent (unifDist (Fin m → Bool)) P =
      (HardnessVsRandomnessNW.acceptCount m P : ℚ) / (2 : ℚ) ^ m :=
    probEvent_unif_eq_filter_div P
  have h2d : (2 : ℚ) ^ d ≠ 0 := ne_of_gt (two_pow_pos d)
  have h2m : (2 : ℚ) ^ m ≠ 0 := ne_of_gt (two_pow_pos m)
  have hgap : (HardnessVsRandomnessNW.distinguishGap d m G P : ℚ) =
      |(HardnessVsRandomnessNW.genAcceptCount d m G P : ℚ) * (2 : ℚ) ^ m -
        (HardnessVsRandomnessNW.acceptCount m P : ℚ) * (2 : ℚ) ^ d| := by
    dsimp only [HardnessVsRandomnessNW.distinguishGap]
    split_ifs with hle
    · have hle_q : (HardnessVsRandomnessNW.acceptCount m P : ℚ) * (2 : ℚ) ^ d ≤
          (HardnessVsRandomnessNW.genAcceptCount d m G P : ℚ) * (2 : ℚ) ^ m := by
        exact_mod_cast hle
      rw [Nat.cast_sub hle, abs_of_nonneg (sub_nonneg.mpr hle_q)]
      push_cast; rfl
    · have hgt : HardnessVsRandomnessNW.genAcceptCount d m G P * 2 ^ m ≤
          HardnessVsRandomnessNW.acceptCount m P * 2 ^ d := Nat.le_of_not_ge hle
      have hgt_q : (HardnessVsRandomnessNW.genAcceptCount d m G P : ℚ) * (2 : ℚ) ^ m ≤
          (HardnessVsRandomnessNW.acceptCount m P : ℚ) * (2 : ℚ) ^ d := by
        exact_mod_cast hgt
      rw [Nat.cast_sub hgt, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hgt_q)]
      push_cast; rfl
  rw [hg, hu, hgap]
  have hsub : (HardnessVsRandomnessNW.genAcceptCount d m G P : ℚ) / (2 : ℚ) ^ d -
      (HardnessVsRandomnessNW.acceptCount m P : ℚ) / (2 : ℚ) ^ m =
      ((HardnessVsRandomnessNW.genAcceptCount d m G P : ℚ) * (2 : ℚ) ^ m -
        (HardnessVsRandomnessNW.acceptCount m P : ℚ) * (2 : ℚ) ^ d) /
      ((2 : ℚ) ^ d * (2 : ℚ) ^ m) := by
    field_simp [h2d, h2m]
  rw [hsub, abs_div, abs_of_pos (mul_pos (two_pow_pos d) (two_pow_pos m))]

/-- Any generator fooling predicate `P` within `ε` with `ε * invEps < 1` is not distinguished by
`P` in the sense of `HardnessVsRandomnessNW.DistinguishesWithInvAdv`. -/
theorem probEvent_fools_not_distinguishesWithInvAdv {d m invEps : Nat} {ε : ℚ}
    {G : (Fin d → Bool) → (Fin m → Bool)} {P : (Fin m → Bool) → Bool}
    (hFool : |probEvent (mapDist G (unifDist (Fin d → Bool))) P -
        probEvent (unifDist (Fin m → Bool)) P| ≤ ε)
    (hinv : ε * (invEps : ℚ) < 1) :
    ¬ HardnessVsRandomnessNW.DistinguishesWithInvAdv d m G P invEps := by
  intro hdist
  dsimp only [HardnessVsRandomnessNW.DistinguishesWithInvAdv] at hdist
  have hdist_q : (2 : ℚ) ^ d * (2 : ℚ) ^ m ≤
      (invEps : ℚ) * (HardnessVsRandomnessNW.distinguishGap d m G P : ℚ) := by
    exact_mod_cast hdist
  have hpos : (0 : ℚ) < (2 : ℚ) ^ d * (2 : ℚ) ^ m := mul_pos (two_pow_pos d) (two_pow_pos m)
  have hdiv : (1 : ℚ) ≤ (invEps : ℚ) *
      ((HardnessVsRandomnessNW.distinguishGap d m G P : ℚ) / ((2 : ℚ) ^ d * (2 : ℚ) ^ m)) := calc
    (1 : ℚ) = ((2 : ℚ) ^ d * (2 : ℚ) ^ m) / ((2 : ℚ) ^ d * (2 : ℚ) ^ m) :=
      (div_self (ne_of_gt hpos)).symm
    _ ≤ ((invEps : ℚ) * (HardnessVsRandomnessNW.distinguishGap d m G P : ℚ)) /
          ((2 : ℚ) ^ d * (2 : ℚ) ^ m) := div_le_div_of_nonneg_right hdist_q (le_of_lt hpos)
    _ = (invEps : ℚ) * ((HardnessVsRandomnessNW.distinguishGap d m G P : ℚ) /
          ((2 : ℚ) ^ d * (2 : ℚ) ^ m)) := by ring
  rw [distinguishGap_eq_abs_probEvent_sub G P] at hdiv
  have hmul : (invEps : ℚ) *
      |probEvent (mapDist G (unifDist (Fin d → Bool))) P - probEvent (unifDist (Fin m → Bool)) P| ≤
      (invEps : ℚ) * ε := mul_le_mul_of_nonneg_left hFool (Nat.cast_nonneg invEps)
  linarith

/-- **Unconditional GMRTV `ROCNF` Non-Distinguishability in NW Form
(`gmrtv12_rocnf_not_distinguishesWithInvAdv`):**
For every `n`, `E`, `invEps < E`, and `f : ROCNF n`, `f.eval` does NOT distinguish
`gmrtvROCNFPRG n E` with inverse advantage `invEps` — unconditionally, with zero circuit-hardness
hypotheses (contrasting with conditional NW PRGs `HardnessVsRandomnessNW.polyNW_hardness_implies_prg`). -/
theorem gmrtv12_rocnf_not_distinguishesWithInvAdv (n E invEps : Nat) (hinv : invEps < E)
    (f : ROCNF n) :
    ¬ HardnessVsRandomnessNW.DistinguishesWithInvAdv (gmrtvROCNFSeedLen n E) n
        (gmrtvROCNFPRG n E) f.eval invEps := by
  have hE : 1 ≤ E := by omega
  have hlt : ((1 : ℚ) / (E : ℚ)) * (invEps : ℚ) < 1 := by
    have hEpos : (0 : ℚ) < (E : ℚ) := by exact_mod_cast hE
    have hlt_q : (invEps : ℚ) < (E : ℚ) := by exact_mod_cast hinv
    rw [one_div, inv_mul_eq_div, div_lt_one hEpos]
    exact hlt_q
  exact probEvent_fools_not_distinguishesWithInvAdv (gmrtv12_rocnf_prg_theorem n E hE f) hlt

/-- **Unconditional GMRTV `RODNF` Non-Distinguishability in NW Form
(`gmrtv12_rodnf_not_distinguishesWithInvAdv`):**
Identical unconditional `¬ DistinguishesWithInvAdv` guarantee for every read-once DNF `g : RODNF n`. -/
theorem gmrtv12_rodnf_not_distinguishesWithInvAdv (n E invEps : Nat) (hinv : invEps < E)
    (g : RODNF n) :
    ¬ HardnessVsRandomnessNW.DistinguishesWithInvAdv (gmrtvROCNFSeedLen n E) n
        (gmrtvROCNFPRG n E) g.eval invEps := by
  have hE : 1 ≤ E := by omega
  have hlt : ((1 : ℚ) / (E : ℚ)) * (invEps : ℚ) < 1 := by
    have hEpos : (0 : ℚ) < (E : ℚ) := by exact_mod_cast hE
    have hlt_q : (invEps : ℚ) < (E : ℚ) := by exact_mod_cast hinv
    rw [one_div, inv_mul_eq_div, div_lt_one hEpos]
    exact hlt_q
  exact probEvent_fools_not_distinguishesWithInvAdv (gmrtv12_rodnf_prg_theorem n E hE g) hlt

end NWDistinguisherBridge

/-! ## Section 5: Natural Proofs Barrier Bridge & Master Atlas Synthesis -/

section NaturalProofsAndMasterAtlas

/-- **GMRTV Hitting of `ROCNF`-Computable Natural Properties (`gmrtv12_hits_rocnf_natural_property`):**
If `P : NaturalProofsBarrier.TruthTableProperty` satisfies `UsefulAgainstBitSize P S_use` and
`LargeDensity P invDenom`, then for all sufficiently large `n`, whenever `P n (finVecToWord ·)` is
computed by some `f : ROCNF (2 ^ n)` and `invDenom n < E`, `gmrtvROCNFPRG (2 ^ n) E` explicitly
hits a truth table outside `HasCircuitOfBitSize _ n (S_use n)`. -/
theorem gmrtv12_hits_rocnf_natural_property {S_use invDenom : Nat → Nat}
    {P : NaturalProofsBarrier.TruthTableProperty}
    (hUse : NaturalProofsBarrier.UsefulAgainstBitSize P S_use)
    (hLarge : NaturalProofsBarrier.LargeDensity P invDenom) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ E : Nat, invDenom n < E →
      ∀ f : ROCNF (2 ^ n),
        (∀ v : Fin (2 ^ n) → Bool, f.eval v = P n (HardnessVsRandomnessNW.finVecToWord v)) →
        ∃ z : Fin (gmrtvROCNFSeedLen (2 ^ n) E) → Bool,
          ¬ ConstructiveKarpLipton.HasCircuitOfBitSize
              (ConstructiveKarpLipton.evalTable n
                (HardnessVsRandomnessNW.finVecToWord (gmrtvROCNFPRG (2 ^ n) E z)))
              n (S_use n) := by
  obtain ⟨n₀, hn₀⟩ := HardnessVsRandomnessNW.hitting_natural_property_yields_hard_table hUse hLarge
  refine ⟨n₀, fun n hn E hlt f hfev => ?_⟩
  have hnot_dist : ¬ HardnessVsRandomnessNW.DistinguishesWithInvAdv
      (gmrtvROCNFSeedLen (2 ^ n) E) (2 ^ n) (gmrtvROCNFPRG (2 ^ n) E)
      (fun v => P n (HardnessVsRandomnessNW.finVecToWord v)) (invDenom n) := by
    have hfun : (fun v : Fin (2 ^ n) → Bool => P n (HardnessVsRandomnessNW.finVecToWord v)) =
        f.eval := funext fun v => (hfev v).symm
    rw [hfun]
    exact gmrtv12_rocnf_not_distinguishesWithInvAdv (2 ^ n) E (invDenom n) hlt f
  exact hn₀ n hn (gmrtvROCNFSeedLen (2 ^ n) E) (gmrtvROCNFPRG (2 ^ n) E) hnot_dist

/-- **Master GMRTV (`2012`) Milder Pseudorandom Restrictions Atlas (`gmrtv12_milder_restrictions_atlas`):**
Packages into one top-level synthesis theorem:
1. Unconditional `1 / E` fooling of all `ROCNF n` and `RODNF n` by `gmrtvROCNFPRG n E`;
2. Strict sub-`(log₂ n)²` seed separation beating Nisan's `O(log² n)` `ROBP` PRG;
3. Nonempty-clause `ROCNF` satisfiability and non-refutability in Regular Resolution / `SearchROBP`;
4. Depth-2 `PARITY_n` impossibility for `ROCNF n` (`n ≥ 3`) paired with `(n - 1)`-wise sharpness
   and the `Ω(log(1/ε))` single-clause seed lower bound;
5. Unconditional NW non-distinguishability and natural-proofs hitting alongside the Razborov–Rudich
   barrier (`NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`). -/
theorem gmrtv12_milder_restrictions_atlas :
    (∀ n E : Nat, 1 ≤ E → ∀ f : ROCNF n,
      |probEvent (gmrtvROCNFDist n E) f.eval -
        probEvent (unifDist (Fin n → Bool)) f.eval| ≤ (1 : ℚ) / (E : ℚ)) ∧
    (∀ n E : Nat, 1 ≤ E → ∀ g : RODNF n,
      |probEvent (gmrtvROCNFDist n E) g.eval -
        probEvent (unifDist (Fin n → Bool)) g.eval| ≤ (1 : ℚ) / (E : ℚ)) ∧
    (∀ E : Nat, ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → gmrtvROCNFSeedLen n E < (Nat.clog 2 n) ^ 2) ∧
    (∀ n : Nat, ∀ f : ROCNF n, (∀ c ∈ f.clauses, 1 ≤ c.width) →
      IsEmpty (RegularResAndROBP.RegularResProof (rocnfToResCNF f)) ∧
      IsEmpty (RegularResAndROBP.SearchROBP (rocnfToResCNF f))) ∧
    (∀ n : Nat, 3 ≤ n → ∀ f : ROCNF n,
      ¬ (∀ x : Fin n → Bool, f.eval x = AC0ParityLowerBound.parityVec x)) ∧
    (∀ n : Nat, 1 ≤ n →
      ∃ D : NisanZuckermanExtractorCore.Dist (Fin n → Bool), IsKWiseIndep D (n - 1) ∧
        |probEvent D (fun x => decide (chi (Finset.univ : Finset (Fin n)) x = 1)) -
          probEvent (unifDist (Fin n → Bool))
            (fun x => decide (chi (Finset.univ : Finset (Fin n)) x = 1))| = 1 / 2) ∧
    (∀ k s : Nat, s < k → ∀ G : (Fin s → Bool) → (Fin k → Bool),
      ∃ f : ROCNF k,
        |probEvent (mapDist G (unifDist (Fin s → Bool))) f.eval -
          probEvent (unifDist (Fin k → Bool)) f.eval| = (1 : ℚ) / (2 : ℚ) ^ k) ∧
    (∀ n E invEps : Nat, invEps < E → ∀ f : ROCNF n,
      ¬ HardnessVsRandomnessNW.DistinguishesWithInvAdv (gmrtvROCNFSeedLen n E) n
          (gmrtvROCNFPRG n E) f.eval invEps) ∧
    (∀ {S invDenom : Nat → Nat} (F : NaturalProofsBarrier.PRFEnsemble S),
      NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : NaturalProofsBarrier.TruthTableProperty,
        ¬ (NaturalProofsBarrier.ConstructiveProperty P ∧
           NaturalProofsBarrier.LargeDensity P invDenom ∧
           NaturalProofsBarrier.UsefulAgainstBitSize P S)) := by
  refine ⟨fun n E hE f => gmrtv12_rocnf_prg_theorem n E hE f,
    fun n E hE g => gmrtv12_rodnf_prg_theorem n E hE g,
    fun E => gmrtvROCNFSeedLen_beats_log_sq E,
    fun n f hne => ⟨(rocnf_nonempty_no_regularRes_or_searchROBP f hne).2.1,
      (rocnf_nonempty_no_regularRes_or_searchROBP f hne).2.2⟩,
    fun n hn f => parity_not_rocnf hn f,
    fun n hn => ⟨evenParityDist n hn, parity_not_fooled_by_pred_kwise n hn⟩,
    fun k s hs G => by
      obtain ⟨f, _, _, _, hgap⟩ := single_clause_seed_lower_bound hs G
      exact ⟨f, hgap⟩,
    fun n E invEps hinv f => gmrtv12_rocnf_not_distinguishesWithInvAdv n E invEps hinv f,
    fun F hSec P => NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P⟩

end NaturalProofsAndMasterAtlas

end PNP.PseudorandomRestrictionsGMRTV12Atlas
