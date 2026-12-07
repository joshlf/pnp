/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.HHH98EasyHardTranslationAndCollapseCore

/-!
# Hemaspaandra–Hemaspaandra–Hempel (1998) Sharpness Contrasts & Executable Witnesses

This module establishes the sharpness theorems, contrapositive query-hierarchy separations,
unconditional black-box query lower bounds, and executable `decide`-checked witnesses accompanying
Edith Hemaspaandra, Lane A. Hemaspaandra, and Harald Hempel (1998), *"A Downward Collapse within
the Polynomial Hierarchy"*, *SIAM Journal on Computing* **28**(2):383–393, 1998
(`doi:10.1137/s0097539796306474`; STACS '97, LNCS 1200, pp. 319–328,
`doi:10.1007/bfb0023469`).

## Main Results

1. **Kadin Upward Collapse at `k = 1, 2` (`pSigmaKBounded1_eq_parallel2_implies_diff2_sym`,
   `kadin_k1_upward_collapse_from_1_vs_2_queries`, `kadin_k2_upward_collapse_from_1_vs_2_queries`):**
   At every level `k`, `P^{Σ_k^P[1]} = P^{Σ_k^P[2]}_{||}` collapses `DIFF_2(Σ_k^P) = co-DIFF_2(Σ_k^P)`
   and the entire Boolean hierarchy over `Σ_k^P`. At `k = 1`, this yields Kadin's *upward*
   `co-NP ⊆ NP / poly` and `PH = Σ_3^P` collapse rather than `NP = co-NP`; at `k = 2`, it yields
   `Π_2^P ⊆ Σ_2^P / poly` and `PH = Σ_4^P`.
2. **Quantifier-Budget Sharpness at `k ≥ 3` (`hhh98_k1_k2_quantifier_budget_sharpness`):**
   Exact threshold proof showing why the `Π_2^P` selector-simulation check in HHH98 fits inside
   `Σ_k^P` if and only if `k ≥ 3` (`2 < k ↔ 3 ≤ k`), contrasting the upward collapses at `k = 1, 2`
   with the strictly downward `Σ_k^P = Π_k^P = PH = P^{Σ_k^P[1]}` collapse for all `k ≥ 3`.
3. **Contrapositive Strict Query Separations (`hhh98_query_separation_if_ph_infinite`,
   `hhh98_parallel_m_separation_if_diff_hier_strict`):**
   If `Σ_k^P ≠ Π_k^P` at any `k ≥ 3`, then unconditionally
   `P^{Σ_k^P[1]} ⊊ P^{Σ_k^P[2]}_{||} ⊆ P^{Σ_k^P[2]}` and `DIFF_2(Σ_k^P) ⊈ P^{Σ_k^P[1]}`;
   more generally, if `DIFF_m(Σ_k^P) ≠ co-DIFF_m(Σ_k^P)` (`k ≥ 3, m ≥ 1`), then
   `P^{Σ_k^P[m]}_{||} ⊊ P^{Σ_k^P[m+1]}_{||}`.
4. **Unconditional Black-Box Query Lower Bounds (`blackbox_one_query_cannot_decide_andNot`,
   `blackbox_m_parallel_queries_cannot_decide_parity`):**
   No `1`-query truth-table algorithm decides `x ∧ ¬y` over `{0, 1}²`, and by finite pigeonhole no
   `m`-query parallel black-box algorithm decides `(m + 1)`-bit parity.
5. **Executable `decide`-Checked Witnesses (`witness_1query_postproc_vs_andNot`,
   `witness_fin4_easy_hard_matrix`, `witness_quantifier_budget_k_ge_3`,
   `witness_fin4_diff1_diff2_parallel2`):**
   Four kernel-checked finite witnesses verifying each structural mechanism directly by `decide`.
-/

namespace PNP.HHH98

/-! ## Section 1: Symmetry of `DIFF_2(Σ_k^P)` & Kadin Upward Collapses at `k = 1, 2` -/

/-- At EVERY level `k`, `P^{Σ_k^P[1]} = P^{Σ_k^P[2]}_{||}` implies `DIFF_2(Σ_k^P) = co-DIFF_2(Σ_k^P)`
and collapses every level `r` of `DIFF_r(Σ_k^P)` and `P^{Σ_k^P[r]}_{||}` into `DIFF_2(Σ_k^P)`. -/
theorem pSigmaKBounded1_eq_parallel2_implies_diff2_sym (k : Nat)
    (heq : ∀ L : Word → Bool, InPSigmaKBounded k 1 L ↔ InPSigmaKParallel k 2 L) :
    (∀ L : Word → Bool, InDiffHier k 2 L ↔ InCoDiffHier k 2 L) ∧
    (∀ r : Nat, ∀ L : Word → Bool, InDiffHier k r L → InDiffHier k 2 L) ∧
    (∀ r : Nat, ∀ L : Word → Bool, InPSigmaKParallel k r L → InDiffHier k 2 L) := by
  have hdiff_to_co : ∀ L : Word → Bool, InDiffHier k 2 L → InCoDiffHier k 2 L := by
    intro L hL
    have h1 : InPSigmaKBounded k 1 L :=
      (inPSigmaKBounded1_eq_parallel2_iff_diff2_subset k).mp heq L hL
    obtain ⟨sel, S, T, hsel, hS, hT, hspec⟩ := (inPSigmaKBounded1_iff_pPartition k L).mp h1
    -- `!L x = if sel x then !S x else !T x`, where `!S ∈ Π_k^P = co-DIFF_1 ⊆ DIFF_2` and
    -- `!T ∈ Σ_k^P = DIFF_1 ⊆ DIFF_2`.
    have hnotS_diff2 : InDiffHier k 2 (fun x => !S x) :=
      inCoDiffHier_subset_diffHier_succ
        ((inCoDiffHier_one_iff k (fun x => !S x)).mpr ((inPiP_compl_iff k S).mpr hS))
    have hnotT_diff2 : InDiffHier k 2 (fun x => !T x) :=
      inDiffHier_mono (by omega : 1 ≤ 2) ((inDiffHier_one_iff k (fun x => !T x)).mpr hT)
    refine inDiffHier_of_eq (inDiffHier_pPartition_same hsel hnotS_diff2 hnotT_diff2) fun x => ?_
    rw [hspec x]
    cases sel x <;> rfl
  have hsym : ∀ L : Word → Bool, InDiffHier k 2 L ↔ InCoDiffHier k 2 L := fun L =>
    ⟨hdiff_to_co L, fun hco =>
      (inCoDiffHier_compl_iff k 2 L).mp (hdiff_to_co (fun x => !L x) hco)⟩
  have hbh := diff_hier_sym_implies_bh_collapse (by omega : 1 ≤ 2) hsym
  exact ⟨hsym, hbh.1, hbh.2⟩

/-- **Kadin's (1988) Upward Collapse at `k = 1` (`kadin_k1_upward_collapse_from_1_vs_2_queries`):**
If `P^{NP[1]} = P^{NP[2]}_{||}` (in particular if `P^{NP[1]} = P^{NP[2]}`), then:
1. `DIFF_2(NP) = co-DIFF_2(NP)` and the entire Boolean hierarchy over `NP` collapses to `DIFF_2(NP)`;
2. `co-NP ⊆ NP / poly` via the Kadin easy–hard string advice dichotomy;
3. `Σ_3^P = Π_3^P` and **`PH = Σ_3^P`** (an *upward* collapse to level `k + 2 = 3`). -/
theorem kadin_k1_upward_collapse_from_1_vs_2_queries
    (heq : ∀ L : Word → Bool, InPSigmaKBounded 1 1 L ↔ InPSigmaKParallel 1 2 L) :
    (∀ L : Word → Bool, InDiffHier 1 2 L ↔ InCoDiffHier 1 2 L) ∧
    (∀ r : Nat, ∀ L : Word → Bool, InDiffHier 1 r L → InDiffHier 1 2 L) ∧
    (∀ L : Word → Bool, InCoNP L → InSigmaPAdvice 1 L) ∧
    (∀ L : Word → Bool, InSigmaP 3 L ↔ InPiP 3 L) ∧
    (∀ L : Word → Bool, InPH L ↔ InSigmaP 3 L) := by
  have hbh := pSigmaKBounded1_eq_parallel2_implies_diff2_sym 1 heq
  have hadv : ∀ L : Word → Bool, InCoNP L → InSigmaPAdvice 1 L :=
    diff2_eq_codiff2_implies_piP_in_sigmaP_advice (Nat.le_refl 1) fun L hL => (hbh.1 L).mp hL
  have hyap := piP_in_sigmaP_advice_implies_ph_collapse (Nat.le_refl 1) hadv
  exact ⟨hbh.1, hbh.2.1, hadv, hyap.1, hyap.2⟩

/-- **Kadin–Yap Upward Collapse at `k = 2` (`kadin_k2_upward_collapse_from_1_vs_2_queries`):**
If `P^{Σ_2^P[1]} = P^{Σ_2^P[2]}_{||}`, then `DIFF_2(Σ_2^P) = co-DIFF_2(Σ_2^P)`,
`Π_2^P ⊆ Σ_2^P / poly`, and `PH` collapses upward to `Σ_4^P = Π_4^P` (`k + 2 = 4`). -/
theorem kadin_k2_upward_collapse_from_1_vs_2_queries
    (heq : ∀ L : Word → Bool, InPSigmaKBounded 2 1 L ↔ InPSigmaKParallel 2 2 L) :
    (∀ L : Word → Bool, InDiffHier 2 2 L ↔ InCoDiffHier 2 2 L) ∧
    (∀ L : Word → Bool, InPiP 2 L → InSigmaPAdvice 2 L) ∧
    (∀ L : Word → Bool, InSigmaP 4 L ↔ InPiP 4 L) ∧
    (∀ L : Word → Bool, InPH L ↔ InSigmaP 4 L) := by
  have hbh := pSigmaKBounded1_eq_parallel2_implies_diff2_sym 2 heq
  have hadv : ∀ L : Word → Bool, InPiP 2 L → InSigmaPAdvice 2 L :=
    diff2_eq_codiff2_implies_piP_in_sigmaP_advice (by omega) fun L hL => (hbh.1 L).mp hL
  have hyap := piP_in_sigmaP_advice_implies_ph_collapse (by omega) hadv
  exact ⟨hbh.1, hadv, hyap.1, hyap.2⟩

/-! ## Section 2: Sharpness Contrast 1 — Why `k ≥ 3` Is Essential in HHH98's Quantifier Budget -/

/-- The alternation depth `2` (`Π_2^P`) of HHH98's selector-simulation predicate `SimL(y)`. -/
def hhh98SimQuantifierDepth : Nat := 2

/-- Decidable quantifier-budget predicate: does `Π_2^P` fit strictly below level `k` (`2 < k`)? -/
def hhh98BudgetHolds (k : Nat) : Bool :=
  decide (hhh98SimQuantifierDepth < k)

/-- Exact arithmetic threshold: `hhh98BudgetHolds k = true ↔ 3 ≤ k`. -/
theorem hhh98BudgetHolds_iff_ge_three (k : Nat) :
    hhh98BudgetHolds k = true ↔ 3 ≤ k := by
  rw [hhh98BudgetHolds, hhh98SimQuantifierDepth, decide_eq_true_eq]
  omega

/-- Equivalent level-slack characterization: `hhh98BudgetHolds k = true ↔ 2 ≤ k - 1`. -/
theorem hhh98BudgetHolds_iff_slack (k : Nat) :
    hhh98BudgetHolds k = true ↔ 2 ≤ k - 1 := by
  rw [hhh98BudgetHolds, hhh98SimQuantifierDepth, decide_eq_true_eq]
  omega

/-- **Sharpness Contrast 1 (`hhh98_k1_k2_quantifier_budget_sharpness`):**
Unites the exact quantifier-budget characterization of HHH98's downward-collapse mechanism across
all hierarchy levels `k`:
1. `hhh98BudgetHolds k = true ↔ 3 ≤ k`, failing at `k = 0, 1, 2` and holding for every `k ≥ 3`;
2. Whenever `k ≥ 3`, `Π_2^P ⊆ Σ_k^P` holds unconditionally so HHH98's `SimL ∈ Π_2^P` check fits
   inside `Σ_k^P`;
3. At `k = 1`, `P^{NP[1]} = P^{NP[2]}` yields Kadin's *upward* collapse `co-NP ⊆ NP / poly` and
   `PH = Σ_3^P` (level `k + 2 = 3`);
4. At `k = 2`, `P^{Σ_2^P[1]} = P^{Σ_2^P[2]}` yields `Π_2^P ⊆ Σ_2^P / poly` and upward collapse
   `PH = Σ_4^P` (level `k + 2 = 4`), because the `Π_2^P` check exceeds `Σ_2^P` (matching the
   historical gap closed later by Buhrman–Fortnow 1999);
5. For every `k ≥ 3`, `P^{Σ_k^P[1]} = P^{Σ_k^P[2]}` triggers HHH98's strictly *downward* collapse
   `Σ_k^P = Π_k^P = PH = P^{Σ_k^P[1]}`! -/
theorem hhh98_k1_k2_quantifier_budget_sharpness :
    (∀ k : Nat, hhh98BudgetHolds k = true ↔ 3 ≤ k) ∧
    (hhh98BudgetHolds 0 = false ∧ hhh98BudgetHolds 1 = false ∧ hhh98BudgetHolds 2 = false) ∧
    (∀ k : Nat, 3 ≤ k → ∀ L : Word → Bool, InPiP 2 L → InSigmaP k L) ∧
    ((∀ L : Word → Bool, InPSigmaKBounded 1 1 L ↔ InPSigmaKBounded 1 2 L) →
      (∀ L : Word → Bool, InCoNP L → InSigmaPAdvice 1 L) ∧
      (∀ L : Word → Bool, InPH L ↔ InSigmaP 3 L)) ∧
    ((∀ L : Word → Bool, InPSigmaKBounded 2 1 L ↔ InPSigmaKBounded 2 2 L) →
      (∀ L : Word → Bool, InPiP 2 L → InSigmaPAdvice 2 L) ∧
      (∀ L : Word → Bool, InPH L ↔ InSigmaP 4 L)) ∧
    (∀ k : Nat, 3 ≤ k →
      (∀ L : Word → Bool, InPSigmaKBounded k 1 L ↔ InPSigmaKBounded k 2 L) →
      (∀ L : Word → Bool, InSigmaP k L ↔ InPiP k L) ∧
      (∀ L : Word → Bool, InPH L ↔ InSigmaP k L) ∧
      (∀ L : Word → Bool, InPSigmaKBounded k 1 L ↔ InSigmaP k L)) := by
  refine ⟨hhh98BudgetHolds_iff_ge_three, ⟨rfl, rfl, rfl⟩,
    fun k hk _ hL => inPiP_subset_inSigmaP_of_lt (by omega) hL, ?_, ?_,
    fun k hk heq => hhh98_p_sigma_k_1_eq_2_implies_sigma_k_eq_pi_k hk heq⟩
  · intro heq1
    have hpar1 : ∀ L : Word → Bool, InPSigmaKBounded 1 1 L ↔ InPSigmaKParallel 1 2 L := fun L =>
      ⟨inPSigmaKBounded1_subset_parallel2, fun h => (heq1 L).mpr (inPSigmaKParallel_subset_bounded h)⟩
    have hk1 := kadin_k1_upward_collapse_from_1_vs_2_queries hpar1
    exact ⟨hk1.2.2.1, hk1.2.2.2.2⟩
  · intro heq2
    have hpar2 : ∀ L : Word → Bool, InPSigmaKBounded 2 1 L ↔ InPSigmaKParallel 2 2 L := fun L =>
      ⟨inPSigmaKBounded1_subset_parallel2, fun h => (heq2 L).mpr (inPSigmaKParallel_subset_bounded h)⟩
    have hk2 := kadin_k2_upward_collapse_from_1_vs_2_queries hpar2
    exact ⟨hk2.2.1, hk2.2.2.2⟩

/-! ## Section 3: Sharpness Contrast 2 — Contrapositive Strict Query Separations -/

/-- **Sharpness Contrast 2 (`hhh98_query_separation_if_ph_infinite`):**
For every `k ≥ 3`, if the Polynomial Hierarchy does not collapse at level `k`
(`∃ L, InPiP k L ∧ ¬InSigmaP k L`), then unconditionally:
1. `P^{Σ_k^P[1]} ⊊ P^{Σ_k^P[2]}_{||}` (`∃ L, InPSigmaKParallel k 2 L ∧ ¬InPSigmaKBounded k 1 L`);
2. `P^{Σ_k^P[1]} ⊊ P^{Σ_k^P[2]}` (`∃ L, InPSigmaKBounded k 2 L ∧ ¬InPSigmaKBounded k 1 L`);
3. `DIFF_2(Σ_k^P) ⊈ P^{Σ_k^P[1]}` (`∃ L, InDiffHier k 2 L ∧ ¬InPSigmaKBounded k 1 L`). -/
theorem hhh98_query_separation_if_ph_infinite {k : Nat} (hk : 3 ≤ k)
    (hsep : ∃ L : Word → Bool, InPiP k L ∧ ¬InSigmaP k L) :
    (∃ L : Word → Bool, InPSigmaKParallel k 2 L ∧ ¬InPSigmaKBounded k 1 L) ∧
    (∃ L : Word → Bool, InPSigmaKBounded k 2 L ∧ ¬InPSigmaKBounded k 1 L) ∧
    (∃ L : Word → Bool, InDiffHier k 2 L ∧ ¬InPSigmaKBounded k 1 L) := by
  have hnotDiff : ¬∀ L : Word → Bool, InDiffHier k 2 L → InPSigmaKBounded k 1 L := by
    intro hdiff
    have hpar : ∀ L : Word → Bool, InPSigmaKBounded k 1 L ↔ InPSigmaKParallel k 2 L :=
      (inPSigmaKBounded1_eq_parallel2_iff_diff2_subset k).mpr hdiff
    rcases hsep with ⟨L, hLpi, hLnotSig⟩
    exact hLnotSig (hhh98_downward_translation_from_1_vs_2_queries hk hpar hLpi)
  have hexDiff : ∃ L : Word → Bool, InDiffHier k 2 L ∧ ¬InPSigmaKBounded k 1 L :=
    Classical.byContradiction fun hno =>
      hnotDiff fun L hL => Classical.byContradiction fun hnot1 => hno ⟨L, hL, hnot1⟩
  rcases hexDiff with ⟨L0, hL0diff, hL0not1⟩
  have hL0par : InPSigmaKParallel k 2 L0 := inDiffHier_subset_parallel hL0diff
  have hL0bnd : InPSigmaKBounded k 2 L0 := inPSigmaKParallel_subset_bounded hL0par
  exact ⟨⟨L0, hL0par, hL0not1⟩, ⟨L0, hL0bnd, hL0not1⟩, ⟨L0, hL0diff, hL0not1⟩⟩

/-- General `m`-vs-`m+1` parallel query separation contrapositive: for every `k ≥ 3` and `m ≥ 1`,
if `DIFF_m(Σ_k^P) ≠ co-DIFF_m(Σ_k^P)` (`∃ L, InCoDiffHier k m L ∧ ¬InDiffHier k m L`), then
`P^{Σ_k^P[m]}_{||} ⊊ P^{Σ_k^P[m+1]}_{||}` unconditionally! -/
theorem hhh98_parallel_m_separation_if_diff_hier_strict {k m : Nat} (hk : 3 ≤ k) (hm : 1 ≤ m)
    (hsep : ∃ L : Word → Bool, InCoDiffHier k m L ∧ ¬InDiffHier k m L) :
    ∃ L : Word → Bool, InPSigmaKParallel k (m + 1) L ∧ ¬InPSigmaKParallel k m L := by
  have hnotEq : ¬∀ L : Word → Bool, InPSigmaKParallel k m L ↔ InPSigmaKParallel k (m + 1) L := by
    intro heq
    have hcol := (hhh98_diff_hier_downward_collapse hk hm heq).1
    rcases hsep with ⟨L, hLco, hLnotDiff⟩
    exact hLnotDiff ((hcol L).mpr hLco)
  exact Classical.byContradiction fun hno =>
    hnotEq fun L =>
      ⟨inPSigmaKParallel_mono (Nat.le_succ m),
       fun hL => Classical.byContradiction fun hnotm => hno ⟨L, hL, hnotm⟩⟩

/-! ## Section 4: Unconditional Black-Box Query Lower Bounds (`1` vs `2` and `m` vs `m+1`) -/

/-- All four unary Boolean post-processors available to a `1`-query oracle algorithm. -/
inductive UnaryPostProc : Type
  | constFalse
  | constTrue
  | idBit
  | negBit
  deriving DecidableEq, Repr

/-- Applies a `UnaryPostProc` to a single oracle answer bit. -/
def UnaryPostProc.eval : UnaryPostProc → Bool → Bool
  | .constFalse, _ => false
  | .constTrue, _ => true
  | .idBit, b => b
  | .negBit, b => !b

/-- A `1`-query black-box decision algorithm over 2-bit oracle worlds `Fin 2 → Bool`. -/
structure OneQueryBlackBox : Type where
  -- Which of the two oracle coordinates is queried.
  queryIdx : Fin 2
  -- Which unary Boolean post-processor is applied to the single answer bit.
  post : UnaryPostProc
  deriving DecidableEq

/-- Evaluates a `OneQueryBlackBox` algorithm on a 2-bit oracle world. -/
def OneQueryBlackBox.eval (alg : OneQueryBlackBox) (world : Fin 2 → Bool) : Bool :=
  alg.post.eval (world alg.queryIdx)

/-- The canonical 2-query difference predicate `x ∧ ¬y` on 2-bit oracle worlds. -/
def andNot2 (world : Fin 2 → Bool) : Bool :=
  world ⟨0, by omega⟩ && !world ⟨1, by omega⟩

/-- **Unconditional Black-Box `1`-vs-`2` Query Separation (`blackbox_one_query_cannot_decide_andNot`):**
No `1`-query black-box algorithm (`queryIdx : Fin 2` plus arbitrary post-processor `Bool → Bool`)
decides `andNot2` across all 2-bit oracle worlds. -/
theorem blackbox_one_query_cannot_decide_andNot (q : Fin 2) (p : Bool → Bool) :
    ∃ world : Fin 2 → Bool, p (world q) ≠ andNot2 world := by
  rcases q with ⟨idx, hidx⟩
  have hcases : idx = 0 ∨ idx = 1 := by omega
  rcases hcases with rfl | rfl
  · -- Queries coordinate 0 only: compare `(true, false)` (andNot2 = true) vs `(true, true)` (andNot2 = false).
    let w1 : Fin 2 → Bool := fun i => if i.val = 0 then true else false
    let w2 : Fin 2 → Bool := fun _ => true
    by_cases hp : p true = true
    · refine ⟨w2, ?_⟩
      simp [w2, andNot2, hp]
    · refine ⟨w1, ?_⟩
      simp [w1, andNot2, hp]
  · -- Queries coordinate 1 only: compare `(false, false)` (andNot2 = false) vs `(true, false)` (andNot2 = true).
    let w1 : Fin 2 → Bool := fun _ => false
    let w2 : Fin 2 → Bool := fun i => if i.val = 0 then true else false
    by_cases hp : p false = true
    · refine ⟨w1, ?_⟩
      simp [w1, andNot2, hp]
    · refine ⟨w2, ?_⟩
      simp [w2, andNot2, hp]

/-- Parity (XOR) of all bits of a vector `w : Fin n → Bool`. -/
def xorVec : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, w => xor (w 0) (xorVec (fun j => w j.succ))

/-- Flipping a single coordinate `j : Fin n` of a bit vector `w`. -/
def flipBit {n : Nat} (j : Fin n) (w : Fin n → Bool) : Fin n → Bool :=
  fun i => if i = j then !w i else w i

/-- Flipping any single coordinate `j` negates `xorVec w`. -/
theorem xorVec_flipBit : ∀ {n : Nat} (j : Fin n) (w : Fin n → Bool),
    xorVec (flipBit j w) = !xorVec w
  | 0, j, _ => Fin.elim0 j
  | n + 1, j, w => by
      refine Fin.cases ?_ ?_ j
      · have htail : (fun k : Fin n => flipBit 0 w k.succ) = fun k : Fin n => w k.succ := by
          funext k
          simp only [flipBit]
          have hne : k.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero k
          simp [hne]
        simp only [xorVec]
        rw [htail]
        simp only [flipBit, ↓reduceIte]
        cases w 0 <;> cases xorVec (fun k : Fin n => w k.succ) <;> rfl
      · intro j'
        have h0 : flipBit j'.succ w 0 = w 0 := by
          simp only [flipBit]
          have hne : (0 : Fin (n + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
          simp [hne]
        have htail : (fun k : Fin n => flipBit j'.succ w k.succ) =
            flipBit j' (fun k : Fin n => w k.succ) := by
          funext k
          simp only [flipBit]
          by_cases hk : k = j'
          · subst hk; simp
          · have hne : k.succ ≠ j'.succ := fun h => hk (Fin.succ_inj.mp h)
            simp [hk, hne]
        simp only [xorVec, h0, htail, xorVec_flipBit j' (fun k : Fin n => w k.succ)]
        cases w 0 <;> cases xorVec (fun k : Fin n => w k.succ) <;> rfl

/-- Helper: counting how many elements of `finList n` are missed by a list of length `< n`
shows that any function `f : Fin m → Fin (m + 1)` misses at least one target `j : Fin (m + 1)`. -/
private theorem exists_not_mem_of_length_lt :
    ∀ {n : Nat} (xs : List (Fin n)), xs.length < n → ∃ j : Fin n, j ∉ xs := by
  intro n
  induction n with
  | zero => intro xs hlt; omega
  | succ n ih =>
      intro xs hlt
      by_cases h0 : (0 : Fin (n + 1)) ∈ xs
      · -- Remove all occurrences of `0` and project the remaining `< n` elements into `Fin n`.
        let fDrop : Fin (n + 1) → Option (Fin n) := fun a =>
          if h : a.val = 0 then none else some (⟨a.val - 1, by have := a.isLt; omega⟩ : Fin n)
        have hlen_ys : (xs.filterMap fDrop).length < n := by
          have haux : ∀ (ls : List (Fin (n + 1))), (0 : Fin (n + 1)) ∈ ls →
              (ls.filterMap fDrop).length < ls.length := by
            intro ls hmem
            induction ls with
            | nil => simp at hmem
            | cons a tl ihL =>
                simp only [List.mem_cons] at hmem
                rcases hmem with rfl | htl
                · have h0 : fDrop 0 = none := by simp [fDrop]
                  rw [List.filterMap_cons, h0]
                  have hle : (tl.filterMap fDrop).length ≤ tl.length := List.length_filterMap_le _ _
                  simp only [List.length_cons]
                  omega
                · have hsub := ihL htl
                  rw [List.filterMap_cons]
                  cases hfa : fDrop a with
                  | none => simp only [List.length_cons]; omega
                  | some b => simp only [List.length_cons]; omega
          have := haux xs h0
          omega
        obtain ⟨j', hj'⟩ := ih (xs.filterMap fDrop) hlen_ys
        refine ⟨j'.succ, fun hmem => hj' ?_⟩
        rw [List.mem_filterMap]
        refine ⟨j'.succ, hmem, ?_⟩
        simp [fDrop, Fin.succ_ne_zero]
      · exact ⟨0, h0⟩

/-- Finite pigeonhole lemma: any `m` parallel queries into `Fin (m + 1)` miss at least one index. -/
theorem exists_unqueried_fin (m : Nat) (queries : Fin m → Fin (m + 1)) :
    ∃ j : Fin (m + 1), ∀ i : Fin m, queries i ≠ j := by
  have hlen : ((finList m).map queries).length < m + 1 := by
    have hfl : ∀ r : Nat, (finList r).length = r := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih => simp [finList, ih]
    simp [hfl m]
  obtain ⟨j, hj⟩ := exists_not_mem_of_length_lt ((finList m).map queries) hlen
  refine ⟨j, fun i hi => hj ?_⟩
  exact List.mem_map.mpr ⟨i, mem_finList m i, hi⟩

/-- **General Unconditional Black-Box `m`-vs-`m+1` Parallel Query Lower Bound
(`blackbox_m_parallel_queries_cannot_decide_parity`):**
No `m`-query parallel black-box algorithm over `(Fin (m + 1) → Bool)` computes `(m + 1)`-bit parity. -/
theorem blackbox_m_parallel_queries_cannot_decide_parity (m : Nat)
    (queries : Fin m → Fin (m + 1)) (post : (Fin m → Bool) → Bool) :
    ∃ w : Fin (m + 1) → Bool, post (fun i => w (queries i)) ≠ xorVec w := by
  obtain ⟨j, hj⟩ := exists_unqueried_fin m queries
  let w0 : Fin (m + 1) → Bool := fun _ => false
  let w1 : Fin (m + 1) → Bool := flipBit j w0
  have hsame : (fun i : Fin m => w1 (queries i)) = (fun i : Fin m => w0 (queries i)) := by
    funext i
    simp [w1, flipBit, hj i]
  by_cases h0 : post (fun i => w0 (queries i)) = xorVec w0
  · refine ⟨w1, ?_⟩
    rw [hsame, h0, xorVec_flipBit]
    cases xorVec w0 <;> decide
  · exact ⟨w0, h0⟩

/-! ## Section 5: Executable `decide`-Checked Finite Witness Suite (`≥ 4` Witnesses) -/

/-- Decidable check that a `OneQueryBlackBox` disagrees with `andNot2` on at least one world in `{0, 1}²`. -/
def oneQueryFailsAndNot2 (q : Fin 2) (p : UnaryPostProc) : Bool :=
  let b00 := p.eval (if q.val = 0 then false else false) != (false && !false)
  let b01 := p.eval (if q.val = 0 then false else true) != (false && !true)
  let b10 := p.eval (if q.val = 0 then true else false) != (true && !false)
  let b11 := p.eval (if q.val = 0 then true else true) != (true && !true)
  b00 || b01 || b10 || b11

/-- **Executable Witness 1 (`witness_1query_postproc_vs_andNot`):**
Every combination of query index `q : Fin 2` and unary post-processor
`p ∈ {constFalse, constTrue, idBit, negBit}` fails to express `x ∧ ¬y` on `{0, 1}²` (`decide`). -/
theorem witness_1query_postproc_vs_andNot :
    (∀ q : Fin 2,
      oneQueryFailsAndNot2 q .constFalse = true ∧
      oneQueryFailsAndNot2 q .constTrue = true ∧
      oneQueryFailsAndNot2 q .idBit = true ∧
      oneQueryFailsAndNot2 q .negBit = true) := by
  decide

/-- Finite predicate `A_fin4` on `Fin 4`: `{0, 2}` are members and `{1, 3}` are non-members. -/
def fin4LangA (x : Fin 4) : Bool :=
  x.val == 0 || x.val == 2

/-- Finite pair-difference matrix `L_pair(x, y) := A(x) ∧ ¬A(y)` on `Fin 4 × Fin 4`. -/
def fin4PairDiff (x y : Fin 4) : Bool :=
  fin4LangA x && !fin4LangA y

/-- Case A (`Hard String Exists`): `U_hard(x, y) := A(x) ∧ (y = 3)` and `V_hard(x, y) := A(x) ∧ (y = 1)`.
Here `y = 1` is easy (`x = 0` witnesses `V_hard(0, 1) = true`), while `y = 3` is hard and acts as
a single advice string recovering `A(x) = U_hard(x, 3)` for every `x : Fin 4`! -/
def fin4UHard (x y : Fin 4) : Bool := fin4LangA x && (y.val == 3)

/-- Companion `V_hard` branch for the `Hard String Exists` finite matrix witness. -/
def fin4VHard (x y : Fin 4) : Bool := fin4LangA x && (y.val == 1)

/-- Case B (`No Hard String`): `U_easy(x, y) := false` and `V_easy(x, y) := A(x) ∧ ¬A(y)`.
Every non-member `y ∈ {1, 3}` is easy (`∃ x, V_easy(x, y) = true`), directly deciding `!A`! -/
def fin4UEasy (_x _y : Fin 4) : Bool := false

/-- Companion `V_easy` branch for the `No Hard String` finite matrix witness. -/
def fin4VEasy (x y : Fin 4) : Bool := fin4PairDiff x y

/-- **Executable Witness 2 (`witness_fin4_easy_hard_matrix`):**
Exact finite `Fin 4 × Fin 4` verification of BOTH branches of `hhh98_easy_hard_string_dichotomy`:
1. `(fin4UHard, fin4VHard)` decomposes `fin4PairDiff`, has hard string `y_hard = 3` (`¬A(3)` and
   `∀ x, ¬V_hard(x, 3)`), and `y_hard = 3` decides `A(x) = U_hard(x, 3)` for all `x : Fin 4`;
2. `(fin4UEasy, fin4VEasy)` decomposes `fin4PairDiff`, has NO hard string on `Fin 4`, and
   `!A(y) ↔ ∃ x, V_easy(x, y)` holds for every `y : Fin 4` (`decide`). -/
theorem witness_fin4_easy_hard_matrix :
    (∀ x y : Fin 4, fin4PairDiff x y = (fin4UHard x y || fin4VHard x y)) ∧
    (fin4LangA ⟨3, by decide⟩ = false ∧
      (∀ x : Fin 4, fin4VHard x ⟨3, by decide⟩ = false) ∧
      (∀ x : Fin 4, fin4LangA x = fin4UHard x ⟨3, by decide⟩)) ∧
    (∀ x y : Fin 4, fin4PairDiff x y = (fin4UEasy x y || fin4VEasy x y)) ∧
    (∀ y : Fin 4, (!fin4LangA y = true) ↔ ∃ x : Fin 4, fin4VEasy x y = true) := by
  decide

/-- **Executable Witness 3 (`witness_quantifier_budget_k_ge_3`):**
Exact decidable quantifier-budget verification over `k ∈ Fin 8`:
`hhh98BudgetHolds k.val = true ↔ 2 ≤ k.val - 1`, failing at `k = 0, 1, 2` and succeeding at
`k = 3, 4, 5, 6, 7` (`decide`). -/
theorem witness_quantifier_budget_k_ge_3 :
    (∀ k : Fin 8, hhh98BudgetHolds k.val = decide (2 ≤ k.val - 1)) ∧
    hhh98BudgetHolds 0 = false ∧
    hhh98BudgetHolds 1 = false ∧
    hhh98BudgetHolds 2 = false ∧
    hhh98BudgetHolds 3 = true ∧
    hhh98BudgetHolds 4 = true := by
  decide

/-- Concrete monotone 4-element base family `Σ_fin` on `Fin 4` (prefix-closed ideals of `Fin 4`,
encoded as upper-threshold predicates `x ≥ t` for `t ∈ Fin 5`, closed under `∩` and `∪`). -/
def fin4SigmaBase (t : Fin 5) (x : Fin 4) : Bool :=
  decide (t.val ≤ x.val)

/-- Evaluates a 2-input Boolean truth table specified by its four output bits `(b00, b01, b10, b11)`. -/
def evalTT2 (b00 b01 b10 b11 a b : Bool) : Bool :=
  match a, b with
  | false, false => b00
  | false, true => b01
  | true, false => b10
  | true, true => b11

/-- A predicate `f : Fin 4 → Bool` is in `DIFF_1(Σ_fin)` if it equals some `fin4SigmaBase t`. -/
def inFin4Diff1 (f : Fin 4 → Bool) : Prop :=
  ∃ t : Fin 5, ∀ x : Fin 4, f x = fin4SigmaBase t x

/-- A predicate `f : Fin 4 → Bool` is in `DIFF_2(Σ_fin)` if `f = S₁ ∧ ¬S₂` for `S₁, S₂ ∈ Σ_fin`. -/
def inFin4Diff2 (f : Fin 4 → Bool) : Prop :=
  ∃ t₁ t₂ : Fin 5, ∀ x : Fin 4, f x = (fin4SigmaBase t₁ x && !fin4SigmaBase t₂ x)

/-- A predicate `f : Fin 4 → Bool` is in `P^{Σ_fin[2]}` if some 2-query Boolean truth table over
`Σ_fin` computes `f` on `Fin 4`. -/
def inFin4Parallel2 (f : Fin 4 → Bool) : Prop :=
  ∃ (t₁ t₂ : Fin 5) (b00 b01 b10 b11 : Bool),
    ∀ x : Fin 4, f x = evalTT2 b00 b01 b10 b11 (fin4SigmaBase t₁ x) (fin4SigmaBase t₂ x)

/-- Decidable `Bool`-valued witness check for `inFin4Diff1`. -/
def checkFin4Diff1 (f : Fin 4 → Bool) : Bool :=
  (finList 5).any fun t => (finList 4).all fun x => f x == fin4SigmaBase t x

/-- Decidable `Bool`-valued witness check for `inFin4Diff2`. -/
def checkFin4Diff2 (f : Fin 4 → Bool) : Bool :=
  (finList 5).any fun t₁ => (finList 5).any fun t₂ =>
    (finList 4).all fun x => f x == (fin4SigmaBase t₁ x && !fin4SigmaBase t₂ x)

/-- Decidable `Bool`-valued witness check for `inFin4Parallel2`. -/
def checkFin4Parallel2 (f : Fin 4 → Bool) : Bool :=
  (finList 5).any fun t₁ => (finList 5).any fun t₂ =>
    [false, true].any fun b00 => [false, true].any fun b01 =>
      [false, true].any fun b10 => [false, true].any fun b11 =>
        (finList 4).all fun x =>
          f x == evalTT2 b00 b01 b10 b11 (fin4SigmaBase t₁ x) (fin4SigmaBase t₂ x)

/-- Soundness and completeness of `checkFin4Diff1` against `inFin4Diff1`. -/
theorem checkFin4Diff1_iff (f : Fin 4 → Bool) :
    checkFin4Diff1 f = true ↔ inFin4Diff1 f := by
  simp only [checkFin4Diff1, inFin4Diff1, List.any_eq_true, List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨t, _, hall⟩; exact ⟨t, fun x => hall x (mem_finList 4 x)⟩
  · rintro ⟨t, hall⟩; exact ⟨t, mem_finList 5 t, fun x _ => hall x⟩

/-- Soundness and completeness of `checkFin4Diff2` against `inFin4Diff2`. -/
theorem checkFin4Diff2_iff (f : Fin 4 → Bool) :
    checkFin4Diff2 f = true ↔ inFin4Diff2 f := by
  simp only [checkFin4Diff2, inFin4Diff2, List.any_eq_true, List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨t₁, _, t₂, _, hall⟩; exact ⟨t₁, t₂, fun x => hall x (mem_finList 4 x)⟩
  · rintro ⟨t₁, t₂, hall⟩; exact ⟨t₁, mem_finList 5 t₁, t₂, mem_finList 5 t₂, fun x _ => hall x⟩

/-- Soundness and completeness of `checkFin4Parallel2` against `inFin4Parallel2`. -/
theorem checkFin4Parallel2_iff (f : Fin 4 → Bool) :
    checkFin4Parallel2 f = true ↔ inFin4Parallel2 f := by
  simp only [checkFin4Parallel2, inFin4Parallel2, List.any_eq_true, List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨t₁, _, t₂, _, b00, _, b01, _, b10, _, b11, _, hall⟩
    exact ⟨t₁, t₂, b00, b01, b10, b11, fun x => hall x (mem_finList 4 x)⟩
  · rintro ⟨t₁, t₂, b00, b01, b10, b11, hall⟩
    refine ⟨t₁, mem_finList 5 t₁, t₂, mem_finList 5 t₂, b00, by cases b00 <;> simp,
      b01, by cases b01 <;> simp, b10, by cases b10 <;> simp, b11, by cases b11 <;> simp,
      fun x _ => hall x⟩

/-- Concrete separating predicate `{1, 2}` on `Fin 4`: belongs to `DIFF_2 \ DIFF_1`. -/
def fin4Interval12 (x : Fin 4) : Bool :=
  x.val == 1 || x.val == 2

/-- Concrete separating predicate `{0, 3}` on `Fin 4`: belongs to `P^{Σ_fin[2]} \ DIFF_2`. -/
def fin4Endpoints03 (x : Fin 4) : Bool :=
  x.val == 0 || x.val == 3

/-- Executable `decide`-checked witness for the strict chain
`DIFF_1(Σ_fin) ⊊ DIFF_2(Σ_fin) ⊊ P^{Σ_fin[2]}` on `Fin 4`. -/
theorem witness_fin4_diff1_diff2_parallel2_decide :
    (∀ t : Fin 5, checkFin4Diff2 (fin4SigmaBase t) = true) ∧
    checkFin4Diff2 fin4Interval12 = true ∧
    checkFin4Diff1 fin4Interval12 = false ∧
    checkFin4Parallel2 fin4Interval12 = true ∧
    checkFin4Parallel2 fin4Endpoints03 = true ∧
    checkFin4Diff2 fin4Endpoints03 = false := by
  decide

/-- **Executable Witness 4 (`witness_fin4_diff1_diff2_parallel2`):**
Concrete `Fin 4` verification of the strict chain `DIFF_1(Σ_fin) ⊊ DIFF_2(Σ_fin) ⊊ P^{Σ_fin[2]}`:
1. Every `fin4SigmaBase t` lies in `DIFF_2(Σ_fin)` (via `t₂ = 4`);
2. `fin4Interval12` (`{1, 2}`) lies in `DIFF_2(Σ_fin) \ DIFF_1(Σ_fin)` and in `P^{Σ_fin[2]}`;
3. `fin4Endpoints03` (`{0, 3}`) lies in `P^{Σ_fin[2]} \ DIFF_2(Σ_fin)`. -/
theorem witness_fin4_diff1_diff2_parallel2 :
    (∀ t : Fin 5, inFin4Diff2 (fin4SigmaBase t)) ∧
    (inFin4Diff2 fin4Interval12 ∧ ¬inFin4Diff1 fin4Interval12) ∧
    (inFin4Parallel2 fin4Interval12) ∧
    (inFin4Parallel2 fin4Endpoints03 ∧ ¬inFin4Diff2 fin4Endpoints03) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := witness_fin4_diff1_diff2_parallel2_decide
  refine ⟨fun t => (checkFin4Diff2_iff _).mp (h1 t),
    ⟨(checkFin4Diff2_iff _).mp h2,
      fun h => absurd ((checkFin4Diff1_iff _).mpr h) (by simp [h3])⟩,
    (checkFin4Parallel2_iff _).mp h4,
    ⟨(checkFin4Parallel2_iff _).mp h5,
      fun h => absurd ((checkFin4Diff2_iff _).mpr h) (by simp [h6])⟩⟩

end PNP.HHH98
