/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AT13OPRestrictionAveraging
import PNP.BKT14BoundedArithmeticHOPRandPLSAtlas
import PNP.RelativizedT12PLSWitnessing
import Mathlib.Tactic.Ring

/-!
# Bounded Arithmetic `T¹₂(α) + sWPHP(PV(α)) ⊬ HOP` & `§5(i)` Narrow Resolution (`AT13_OP` §§4–5(i))

Formalizes Sections 4 and 5(i) of Albert Atserias and Neil Thapen,
*The Ordering Principle in a Fragment of Approximate Counting*,
ECCC Report TR13-149 (2013) and *ACM Transactions on Computational Logic* 15(3), Art. 19 (2014),
`doi:10.1145/2629555` (explicitly excluding `§5(ii)` arbitrary-distribution narrow resolution):

1. **Syntactic `sWPHP(PV(α)) ∨ HOP` & `Lemma 1` Amplification (`AT13_OP` pp. 3–4):**
   - `hopBodySwapped`, `at13SWPHPDisjHOPForm` (via `bkt14Lem16DisjForm`), and
     `at13_lem1_swphp_amplification` (via `bkt14_lem16_swphp_amplification`, enforcing `2 ≤ a`).
2. **Dynamic Small-Block `PLS` Adversary & `Theorem 1` (`AT13_OP` §4, pp. 13–14):**
   - `BlockSuffixState ρ`: duplicate-free small-block suffix `seen ⊆ ρ.smallBlocks`
     completing canonically to `G.toTotalOrder` compatible with `ρ`, with uniform `stepCost = 2`
     extension (`blockSuffix_define_query`) and compression (`blockSuffix_compress`).
   - `at13_block_pls_local_opt` + `at13_thm1_t12_swphp_unprovable_hop`: unconditional syntactic
     separation `T¹₂(α) + sWPHP(PV(α)) ⊬ HOP` for all clocked `g : RelPV1Func 2` and all
     oracle-free domain bounds `tTerm` with `3 ≤ t(c)`.
3. **Propositional `§5(i)` Narrow Resolution Width Lower Bound (`AT13_OP` §5(i), p. 14):**
   - Binary `O(log n)`-width encoding `hopBinaryCNF L` together with `frameDTToBoolDT`
     translation of `relPV1ToFrameDT` into `propositionalTrans`.
   - Top-down adversary over `BlockSuffixState ρ` proving
     `at13_sec5i_no_narrow_dagRes_of_propositional_swphp`,
     `at13_sec5i_no_small_width_propositional_pls` (via `bkt14_prop19_pls_to_narrow_dagRes`),
     and `at13_sec5i_dedup_size_bridge` (via `narrow_dagRes_dedup_size_le`).
-/

set_option autoImplicit false

namespace PNP.AT13OPBoundedArithAndResWidth

open PNP.PV1BoundedArithmetic hiding consEnv_succ
open PNP.BussS12Witnessing
open PNP.RelativizedBoundedArithmetic
open PNP.RelativizedT12PLSWitnessing
open PNP.BKT14HerbrandizedOrderingAndStudentTeacherCore
open PNP.BKT14PV1SurjectivePV2Lemma13Core
open PNP.BKT14BoundedArithmeticHOPRandPLSAtlas
open PNP.AT13OPFrameDecisionTreeCore
open PNP.AT13OPRestrictionAveraging
open PNP.FiniteSearch PNP.SATCertificate PNP.PigeonholeTreeResolution PNP.DAGResolutionWidthSize

/-! ## Section 1: Syntactic `sWPHP(PV(α)) ∨ HOP` & `Lemma 1` Amplification -/

/-- Variable-swapped `Σ₀ᵇ(α)` `HOP` witness body `(var 0 = c, var 1 = z)` aligned with
`bkt14Lem16DisjForm`. -/
def hopBodySwapped : RelBussForm 2 :=
  hopBody.subst (relVec2 (.var 1) (.var 0))

/-- `hopBodySwapped` is syntactically quantifier-free (`IsRelSigma0b = true`). -/
theorem hopBodySwapped_isRelSigma0b : IsRelSigma0b hopBodySwapped = true := rfl

/-- Standard total-order oracle `stdTwoOracle n ord` (`1 ≤ n`) falsifies `hopBodySwapped` at `(n, z)`
whenever `fstNat z < n → ord.elems.head? ≠ some (fstNat z)`. -/
theorem relSat_hopBodySwapped_false_of_stdTwoOracle {n : Nat} (ord : TotalOrderList n)
    (hn : 1 ≤ n) (z : Nat) (hmin : fstNat z < n → ord.elems.head? ≠ some (fstNat z)) :
    ¬ RelSat (encodeTwoOracle (stdTwoOracle n ord)) (relVec2 n z) hopBodySwapped := by
  intro hsat
  have hsub := (relSat_subst (encodeTwoOracle (stdTwoOracle n ord))
    (relVec2 (.var 1 : RelPV1Term 2) (.var 0 : RelPV1Term 2)) (relVec2 n z) hopBody).mp hsat
  have henv : (fun i : Fin 2 =>
      evalRelTerm (encodeTwoOracle (stdTwoOracle n ord)) (relVec2 n z)
        (relVec2 (.var 1 : RelPV1Term 2) (.var 0 : RelPV1Term 2) i)) =
      consEnv z (fun _ : Fin 1 => n) := by
    funext i; fin_cases i <;> rfl
  rw [henv] at hsub
  have hv1 : consEnv z (fun _ : Fin 1 => n) 1 = n := rfl
  have hleq : ∀ a b : Nat,
      Nat.min (if (stdTwoOracle n ord).leq a b then 1 else 0) 1 = 1 ↔
        (stdTwoOracle n ord).leq a b = true := fun a b => by
    cases (stdTwoOracle n ord).leq a b <;> simp
  simp only [hopBody, relLtForm, relLeqOrderForm, relStrictOrderForm, RelSat,
    evalRelTerm_relLeqTerm, evalRelTerm_relPredTermQ, encodeTwoOracle_pred, encodeTwoOracle_leq,
    evalRelTerm_succ, evalRelTerm_zero, evalRelTerm_one, evalRelTerm_fst, evalRelTerm_snd,
    evalRelTerm, consEnv_zero, hv1, hleq] at hsub
  have hnot : ∀ b : Bool, (¬ b = true) ↔ b = false := fun b => by cases b <;> simp
  simp only [hnot] at hsub
  have hnowit := stdTwoOracle_no_hopWitness_of_ne_min ord z hmin
  rcases hsub with hn0 | h1 | h2 | h3 | h4 | h5 | h6
  · omega
  · exact hnowit (Or.inl ⟨by omega, h1.2⟩)
  · exact hnowit (Or.inr (Or.inl ⟨by omega, by omega, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩))
  · exact hnowit (Or.inr (Or.inr (Or.inl
      ⟨by omega, by omega, by omega, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2⟩)))
  · exact hnowit (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, h4.2.2⟩))))
  · have hxm : fstNat z < n := by omega
    obtain ⟨hlt, _⟩ := stdTwoOracle_pred_of_ne_head ord hxm (hmin hxm)
    have hmn : Nat.min ((stdTwoOracle n ord).pred (fstNat z)) n =
        (stdTwoOracle n ord).pred (fstNat z) := Nat.min_eq_left (Nat.le_of_lt hlt)
    rw [hmn] at h5
    exact hnowit (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hxm, h5.2⟩)))))
  · have hxm : fstNat z < n := by omega
    obtain ⟨hlt, _⟩ := stdTwoOracle_pred_of_ne_head ord hxm (hmin hxm)
    have hmn : Nat.min ((stdTwoOracle n ord).pred (fstNat z)) n =
        (stdTwoOracle n ord).pred (fstNat z) := Nat.min_eq_left (Nat.le_of_lt hlt)
    rw [hmn] at h6
    exact hnowit (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hxm, by omega, h6.2.2.1.1, h6.2.2.1.2, h6.2.2.2.1, h6.2.2.2.2⟩)))))

/-- Upper bound term `pair(c, pair(c, c)) + 1` bounding all `HOP` witness triples on `[c]`. -/
def hopQueryBoundTerm : RelPV1Term 1 :=
  relSuccTerm (relPairTerm (.var 0) (relPairTerm (.var 0) (.var 0)))

/-- Syntactic `Σ₁ᵇ(α)` disjunction formula for **`AT13_OP` Theorem 1** over `(v, c)`:
`v < r(c) * t(c) → (∃ u < t(c), g(c, u) = v) ∨ HOP(c)`. -/
def at13SWPHPDisjHOPForm (tTerm rTerm : RelPV1Term 1) (g : RelPV1Func 2) : RelBussForm 2 :=
  bkt14Lem16DisjForm tTerm rTerm hopQueryBoundTerm g hopBodySwapped

/-- `at13SWPHPDisjHOPForm tTerm rTerm g` is syntactically `Σ₁ᵇ(α)`. -/
theorem at13SWPHPDisjHOPForm_isRelSigma1b (tTerm rTerm : RelPV1Term 1) (g : RelPV1Func 2) :
    IsRelSigma1b (at13SWPHPDisjHOPForm tTerm rTerm g) = true :=
  bkt14Lem16DisjForm_isRelSigma1b tTerm rTerm hopQueryBoundTerm g hopBodySwapped
    hopBodySwapped_isRelSigma0b

/-- **`AT13_OP` Lemma 1 (`at13_lem1_swphp_amplification`, p. 3–4):**
Constructive `sWPHP` amplification guarding `2 ≤ a`: any surjection `f : [a] ↠ [a²]` (`a ≥ 2`)
amplifies uniformly to `[a] ↠ [a ^ (2 ^ j)]`, and any witness `2 ≤ a < p`, `e < p` for `F a e`
yields a packed surjection `[p⁴] ↠ [r · p⁴]` whenever `r * p ^ 3 ≤ 2 ^ (2 ^ j)`. -/
theorem at13_lem1_swphp_amplification :
    (∀ (a : Nat) (f : Nat → Nat), 2 ≤ a →
      (∀ y < a * a, ∃ w < a, f w = y) →
      ∀ j y, y < a ^ (2 ^ j) → ∃ w < a, swphpIterSurj a f j w = y) ∧
    (∀ (p r j : Nat) (F : Nat → Nat → Nat → Nat),
      2 ≤ p → 1 ≤ r → r * p ^ 3 ≤ 2 ^ (2 ^ j) →
      (∃ a < p, 2 ≤ a ∧ ∃ e < p, ∀ y < a * a, ∃ w < a, F a e w = y) →
      ∃ g : Nat → Nat, ∀ v < r * p ^ 4, ∃ u < p ^ 4, g u = v) :=
  ⟨fun a f ha => bkt14_lem16_swphp_amplification.1 a f (by omega),
    bkt14_lem16_swphp_amplification.2⟩

/-- Extract a uniform parametrized `RelPV1PLSInstance 2` from any `T¹₂(α)` proof of
`at13SWPHPDisjHOPForm tTerm rTerm g`, directly witnessing `hopBodySwapped` whenever `v < r * t` is
avoided by `g(c, ·)` on `[t]`. -/
theorem at13_t12_witnessing_pls (tTerm rTerm : RelPV1Term 1) (g : RelPV1Func 2)
    (π : T12AlphaProof 2 [] [at13SWPHPDisjHOPForm tTerm rTerm g]) :
    ∃ (P : RelPV1PLSInstance 2),
      ∀ (α : Oracle) (c v : Nat),
        let t := evalRelTerm α (fun _ => c) tTerm
        let r := evalRelTerm α (fun _ => c) rTerm
        v < r * t →
        (∀ u < t, evalRelPV1 α g (relVec2 c u) ≠ v) →
        ∀ s, P.IsLocalOpt α (relVec2 v c) s →
          RelSat α (relVec2 c (fstNat (sndNat (sndNat (P.evalProj α (relVec2 v c) s)))))
            hopBodySwapped := by
  let ⟨P, hP⟩ := t12Alpha_general_sigma1b_witnessing_relPLS
    (at13SWPHPDisjHOPForm tTerm rTerm g) (at13SWPHPDisjHOPForm_isRelSigma1b tTerm rTerm g) π
  refine ⟨P, fun α c v hv hno s hopt => ?_⟩
  set t := evalRelTerm α (fun _ => c) tTerm
  set r := evalRelTerm α (fun _ => c) rTerm
  have hwit := (hP α (relVec2 v c) s hopt).1
  set w := P.evalProj α (relVec2 v c) s
  have htv : evalRelTerm α (relVec2 v c) (tTerm.subst fun _ => .var 1) = t := by
    rw [evalRelTerm_subst]; congr 1
  have hrv : evalRelTerm α (relVec2 v c) (rTerm.subst fun _ => .var 1) = r := by
    rw [evalRelTerm_subst]; congr 1
  have hrt : evalRelTerm α (relVec2 v c)
      (.app (relMulFn (.proj 0) (.proj 1))
        (relVec2 (rTerm.subst fun _ => .var 1) (tTerm.subst fun _ => .var 1))) = r * t := by
    simp only [evalRelTerm, evalRelPV1_relMulFn, evalRelPV1_proj, relVec2_0, relVec2_1, hrv, htv]
  have hsub0 : IsRelSigma0b (hopBodySwapped.subst
      (relVec2 (.var 2 : RelPV1Term 3) (.var 0 : RelPV1Term 3))) = true :=
    (isRelSigma0b_subst _ hopBodySwapped).trans hopBodySwapped_isRelSigma0b
  dsimp only [at13SWPHPDisjHOPForm, bkt14Lem16DisjForm] at hwit
  simp only [RelWitnessSat, IsRelSigma0b, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hwit
  rcases hwit with hge | (hg | hth)
  · simp only [RelSat] at hge
    rw [hrt] at hge
    simp only [evalRelTerm, relVec2_0] at hge; omega
  · exfalso
    obtain ⟨_, hconj⟩ := hg
    simp only [IsRelSigma0b, relLtForm, Bool.and_self, ↓reduceIte,
      RelSat, evalRelTerm_succ, evalRelTerm, consEnv_zero] at hconj
    have htv' : evalRelTerm α (consEnv (fstNat (fstNat (sndNat w))) (relVec2 v c))
        ((tTerm.subst fun _ => .var 1).subst fun i => .var i.succ) = t := by
      rw [evalRelTerm_subst, evalRelTerm_subst]; congr 1
    have hvec : (fun j : Fin 2 =>
        evalRelTerm α (consEnv (fstNat (fstNat (sndNat w))) (relVec2 v c))
          (relVec2 (.var 2) (.var 0) j)) = relVec2 c (fstNat (fstNat (sndNat w))) := by
      funext j; fin_cases j <;> rfl
    rw [htv', hvec] at hconj
    exact hno (fstNat (fstNat (sndNat w))) (by omega) hconj.2
  · obtain ⟨_, hconj⟩ := hth
    simp only [IsRelSigma0b, relLtForm, hsub0, Bool.and_self, ↓reduceIte, RelSat] at hconj
    have hsub := (relSat_subst α (relVec2 (.var 2 : RelPV1Term 3) (.var 0 : RelPV1Term 3))
      (consEnv (fstNat (sndNat (sndNat w))) (relVec2 v c)) hopBodySwapped).mp hconj.2
    have hvec : (fun j : Fin 2 =>
        evalRelTerm α (consEnv (fstNat (sndNat (sndNat w))) (relVec2 v c))
          (relVec2 (.var 2) (.var 0) j)) =
        relVec2 c (fstNat (sndNat (sndNat w))) := by
      funext j; fin_cases j <;> rfl
    rwa [hvec] at hsub

/-! ## Section 2: Small-Block Suffix Adversary `BlockSuffixState ρ` & `Theorem 1` (`AT13_OP` §4) -/

/-- Partial small-block ordering state `G` relative to `ρ : OrderRestr n p q`: maintains a
duplicate-free suffix `seen ⊆ ρ.smallBlocks` ordered immediately above the remaining blocks `rem`. -/
structure BlockSuffixState {n p q : Nat} (ρ : OrderRestr n p q) where
  -- Small blocks placed in the fixed upper suffix above unvisited blocks.
  seen : List (List Nat)
  -- Every block in `seen` is a small block of `ρ`.
  sub : ∀ B ∈ seen, B ∈ ρ.smallBlocks
  -- No small block appears twice in `seen`.
  nodup : seen.Nodup

/-- Number of fixed small blocks in `G.seen`. -/
def BlockSuffixState.size {n p q : Nat} {ρ : OrderRestr n p q} (G : BlockSuffixState ρ) : Nat :=
  G.seen.length

/-- Empty `BlockSuffixState ρ` with zero fixed small blocks. -/
def BlockSuffixState.empty {n p q : Nat} (ρ : OrderRestr n p q) : BlockSuffixState ρ where
  seen := []
  sub _ h := nomatch h
  nodup := List.nodup_nil

/-- Unvisited small blocks of `ρ` placed strictly below `G.seen`. -/
def BlockSuffixState.rem {n p q : Nat} {ρ : OrderRestr n p q}
    (G : BlockSuffixState ρ) : List (List Nat) :=
  ρ.smallBlocks.filter fun B => !decide (B ∈ G.seen)

/-- Canonical permutation of `ρ.smallBlocks` putting unvisited blocks before `G.seen`. -/
def BlockSuffixState.blockOrder {n p q : Nat} {ρ : OrderRestr n p q}
    (G : BlockSuffixState ρ) : List (List Nat) :=
  G.rem ++ G.seen

/-- Every block list `ρ.smallBlocks` is duplicate-free (`Nodup`). -/
theorem orderRestr_smallBlocks_nodup {n p q : Nat} (ρ : OrderRestr n p q) :
    ρ.smallBlocks.Nodup := by
  have hnd := ρ.nodup
  rw [List.flatten_cons, List.nodup_append] at hnd
  have hgen : ∀ (L : List (List Nat)), L.flatten.Nodup → (∀ B ∈ L, B ≠ []) → L.Nodup := by
    intro L; induction L with
    | nil => intro _ _; exact List.nodup_nil
    | cons A As ih =>
        intro hfl hne
        rw [List.flatten_cons, List.nodup_append] at hfl
        refine List.nodup_cons.mpr ⟨fun hmem => ?_,
          ih hfl.2.1 (fun B hB => hne B (List.mem_cons_of_mem A hB))⟩
        have hAne := hne A List.mem_cons_self
        cases hA : A with
        | nil => exact absurd hA hAne
        | cons a _ =>
            have haA : a ∈ A := by rw [hA]; exact List.mem_cons_self
            exact hfl.2.2 a haA a (List.mem_flatten.mpr ⟨A, hmem, haA⟩) rfl
  exact hgen ρ.smallBlocks hnd.2.1 (fun B hB => ρ.block_ne_nil (List.mem_cons_of_mem _ hB))

/-- `G.blockOrder` is always a permutation of `ρ.smallBlocks`. -/
theorem BlockSuffixState.blockOrder_perm {n p q : Nat} {ρ : OrderRestr n p q}
    (G : BlockSuffixState ρ) : G.blockOrder.Perm ρ.smallBlocks := by
  have hsb_nd := orderRestr_smallBlocks_nodup ρ
  have hrem_nd : G.rem.Nodup := hsb_nd.filter _
  have hbo_nd : G.blockOrder.Nodup := List.nodup_append.mpr
    ⟨hrem_nd, G.nodup, fun a ha b hb heq => by
      subst heq
      have hf := (List.mem_filter.mp ha).2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hf
      exact hf hb⟩
  refine (List.perm_ext_iff_of_nodup hbo_nd hsb_nd).mpr fun B => ?_
  simp only [BlockSuffixState.blockOrder, BlockSuffixState.rem, List.mem_append,
    List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro (⟨hB, _⟩ | hB)
    · exact hB
    · exact G.sub B hB
  · intro hB
    by_cases hs : B ∈ G.seen
    · exact Or.inr hs
    · exact Or.inl ⟨hB, hs⟩

/-- Canonical `TotalOrderList n` completion of `G`, compatible with `ρ`. -/
def BlockSuffixState.toTotalOrder {n p q : Nat} {ρ : OrderRestr n p q}
    (G : BlockSuffixState ρ) : TotalOrderList n where
  elems := G.blockOrder.flatten ++ ρ.bigBlock
  nodup := by
    have hnd := ρ.nodup
    rw [List.flatten_cons, List.nodup_append] at hnd
    have hp := G.blockOrder_perm.flatten
    have hsf : G.blockOrder.flatten.Nodup := hp.nodup_iff.mpr hnd.2.1
    exact List.nodup_append.mpr ⟨hsf, hnd.1, fun a ha b hb heq =>
      hnd.2.2 b hb a (hp.mem_iff.mp ha) heq.symm⟩
  inRange x hx := by
    rcases List.mem_append.mp hx with h1 | h2
    · exact ρ.inRange x (by
        rw [List.flatten_cons, List.mem_append]
        exact Or.inr (G.blockOrder_perm.flatten.mem_iff.mp h1))
    · exact ρ.inRange x (by rw [List.flatten_cons, List.mem_append]; exact Or.inl h2)
  complete x hx := by
    have hm := ρ.complete x hx
    rw [List.flatten_cons, List.mem_append] at hm
    rw [List.mem_append]
    rcases hm with h1 | h2
    · exact Or.inr h1
    · exact Or.inl (G.blockOrder_perm.flatten.mem_iff.mpr h2)

/-- Every `G.toTotalOrder` is compatible with `ρ`. -/
theorem BlockSuffixState.toTotalOrder_compatible {n p q : Nat} {ρ : OrderRestr n p q}
    (G : BlockSuffixState ρ) : ρ.CompatibleOrder G.toTotalOrder :=
  ⟨G.blockOrder, G.blockOrder_perm, rfl⟩

/-- Encoded two-oracle induced by `G.toTotalOrder`. -/
def BlockSuffixState.toOracle {n p q : Nat} {ρ : OrderRestr n p q}
    (G : BlockSuffixState ρ) : Oracle :=
  encodeTwoOracle (stdTwoOracle n G.toTotalOrder)

/-- Fixed upper elements `G.seen.flatten ++ ρ.bigBlock` invariant under prepending below `G.seen`. -/
def BlockSuffixState.fixedElems {n p q : Nat} {ρ : OrderRestr n p q}
    (G : BlockSuffixState ρ) : List Nat :=
  G.seen.flatten ++ ρ.bigBlock

/-- `G.toTotalOrder.elems` equals `G.rem.flatten ++ G.fixedElems`. -/
theorem BlockSuffixState.toTotalOrder_elems_eq {n p q : Nat} {ρ : OrderRestr n p q}
    (G : BlockSuffixState ρ) :
    G.toTotalOrder.elems = G.rem.flatten ++ G.fixedElems := by
  simp only [BlockSuffixState.toTotalOrder, BlockSuffixState.blockOrder,
    BlockSuffixState.fixedElems, List.flatten_append, List.append_assoc]

/-- Whenever `G.size < q`, `G.rem` is nonempty, so no element of `G.fixedElems` is the global
`≺`-minimum `G.toTotalOrder.elems.head?`. -/
theorem BlockSuffixState.rem_nonempty_of_size_lt {n p q : Nat} {ρ : OrderRestr n p q}
    (G : BlockSuffixState ρ) (hlt : G.size < q) : G.rem ≠ [] := by
  intro hemp
  have hsub : ρ.smallBlocks.Subperm G.seen := by
    apply List.Nodup.subperm (orderRestr_smallBlocks_nodup ρ)
    intro B hB
    by_contra hnin
    have hm : B ∈ G.rem := List.mem_filter.mpr ⟨hB, by simp [hnin]⟩
    rw [hemp] at hm
    cases hm
  have hle := hsub.length_le
  rw [ρ.small_len] at hle
  change q ≤ G.size at hle
  omega

/-- Whenever `G.size < q` and `x ∈ G.fixedElems`, `G.toTotalOrder.elems.head? ≠ some x`. -/
theorem BlockSuffixState.head_ne_of_mem_fixedElems {n p q : Nat} {ρ : OrderRestr n p q}
    (G : BlockSuffixState ρ) (hlt : G.size < q) {x : Nat} (hx : x ∈ G.fixedElems) :
    G.toTotalOrder.elems.head? ≠ some x := by
  have hne := G.rem_nonempty_of_size_lt hlt
  cases hr : G.rem with
  | nil => exact absurd hr hne
  | cons B Bs =>
      have hB_mem : B ∈ ρ.smallBlocks := (List.mem_filter.mp (hr ▸ List.mem_cons_self)).1
      have hB_ne := ρ.block_ne_nil (List.mem_cons_of_mem _ hB_mem)
      cases hB : B with
      | nil => exact absurd hB hB_ne
      | cons a as =>
          have hhd : G.toTotalOrder.elems.head? = some a := by
            rw [G.toTotalOrder_elems_eq, hr, List.flatten_cons, hB, List.cons_append,
              List.cons_append]; rfl
          have ha_rem : a ∈ G.rem.flatten := by
            rw [hr, List.flatten_cons, hB]; exact List.mem_append_left _ List.mem_cons_self
          have hnd := G.toTotalOrder.nodup
          rw [G.toTotalOrder_elems_eq, List.nodup_append] at hnd
          intro heq
          rw [hhd, Option.some.injEq] at heq
          exact hnd.2.2 a ha_rem x hx heq

/-- Query `q` is determined by `G` when both order endpoints lie in `G.fixedElems`, or when a
predecessor target `x < n` lies in `G.fixedElems` strictly after `G.fixedElems.head?`. -/
def BlockQueryDef {n p q : Nat} {ρ : OrderRestr n p q}
    (G : BlockSuffixState ρ) (query : Nat) : Prop :=
  match query % 4 with
  | 0 =>
      let x := fstNat (query / 4)
      let y := sndNat (query / 4)
      (x < n ∧ y < n) → x ∈ G.fixedElems ∧ y ∈ G.fixedElems
  | 1 =>
      let x := query / 4
      x < n → x ∈ G.fixedElems ∧ G.fixedElems.head? ≠ some x
  | _ => True

/-- Suffix extension relation `G'.Extends G` (`G'.seen = pre ++ G.seen`). -/
def BlockSuffixState.Extends {n p q : Nat} {ρ : OrderRestr n p q}
    (G' G : BlockSuffixState ρ) : Prop :=
  ∃ pre : List (List Nat), G'.seen = pre ++ G.seen

/-- `Extends` is reflexive. -/
theorem blockSuffix_extends_refl {n p q : Nat} {ρ : OrderRestr n p q}
    (G : BlockSuffixState ρ) : G.Extends G :=
  ⟨[], rfl⟩

/-- `Extends` is transitive. -/
theorem blockSuffix_extends_trans {n p q : Nat} {ρ : OrderRestr n p q}
    {G3 G2 G1 : BlockSuffixState ρ} (h32 : G3.Extends G2) (h21 : G2.Extends G1) :
    G3.Extends G1 := by
  obtain ⟨p1, hp1⟩ := h32
  obtain ⟨p2, hp2⟩ := h21
  exact ⟨p1 ++ p2, by rw [hp1, hp2, List.append_assoc]⟩

/-- Unifying sublist helper: if `L.Sublist (a ++ y :: x :: b)` (`M.Nodup`) contains both `y` and
`x`, then `y` also immediately precedes `x` inside `L`. -/
theorem sublist_adj_preserved :
    ∀ {L M : List Nat}, L.Sublist M → M.Nodup →
      ∀ {a b : List Nat} {y x : Nat}, M = a ++ y :: x :: b → y ∈ L → x ∈ L →
      ∃ a' b', L = a' ++ y :: x :: b' := by
  intro L M
  induction M generalizing L with
  | nil => intro _ _ a _ _ _ hM; cases a <;> simp at hM
  | cons m ms ih =>
      intro hsub hnd a b y x hM hy hx
      have hnd1 := List.nodup_cons.mp hnd
      cases a with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at hM
          obtain ⟨rfl, rfl⟩ := hM
          have hnd2 := List.nodup_cons.mp hnd1.2
          cases hsub with
          | cons _ hrest => exact absurd (hrest.subset hy) hnd1.1
          | cons_cons _ hrest =>
              have hx' : x ∈ _ := (List.mem_cons.mp hx).elim
                (fun h => absurd h (Ne.symm (fun he => hnd1.1 (he ▸ List.mem_cons_self)))) id
              cases hrest with
              | cons _ hrest2 => exact absurd (hrest2.subset hx') hnd2.1
              | cons_cons _ _ => exact ⟨[], _, rfl⟩
      | cons a0 as =>
          simp only [List.cons_append, List.cons.injEq] at hM
          obtain ⟨rfl, rfl⟩ := hM
          cases hsub with
          | cons _ hrest => exact ih hrest hnd1.2 rfl hy hx
          | cons_cons _ hrest =>
              have hy' : y ∈ _ := (List.mem_cons.mp hy).elim
                (fun h => absurd (h ▸ List.mem_append_right _ List.mem_cons_self) hnd1.1) id
              have hx' : x ∈ _ := (List.mem_cons.mp hx).elim
                (fun h => absurd (h ▸ List.mem_append_right _
                  (List.mem_cons_of_mem y List.mem_cons_self)) hnd1.1) id
              obtain ⟨a', b', heq⟩ := ih hrest hnd1.2 rfl hy' hx'
              exact ⟨m :: a', b', by simp [heq]⟩

/-- For `x ∈ G.fixedElems` with `G.fixedElems.head? ≠ some x`, `(stdTwoOracle n G.toTotalOrder).pred x`
lies strictly before `x` inside `G.fixedElems`, yielding an adjacent pair `[y, x]` in `G.fixedElems`. -/
theorem BlockSuffixState.fixedElems_pred_split {n p q : Nat} {ρ : OrderRestr n p q}
    (G : BlockSuffixState ρ) {x : Nat} (hx : x ∈ G.fixedElems)
    (hne : G.fixedElems.head? ≠ some x) :
    ∃ (y : Nat) (a b : List Nat),
      G.fixedElems = a ++ y :: x :: b ∧
      (stdTwoOracle n G.toTotalOrder).pred x = y ∧ y ∈ G.fixedElems := by
  obtain ⟨r, hr⟩ := (listPos?_isSome_iff G.fixedElems x).mpr hx
  cases r with
  | zero =>
      exfalso
      obtain ⟨h0, heq⟩ := listPos?_eq_some hr
      cases hf : G.fixedElems with
      | nil => rw [hf] at h0; cases h0
      | cons a _ =>
          simp only [hf, List.getElem_cons_zero] at heq; exact hne (by simp [hf, heq])
  | succ r' =>
      obtain ⟨hrs_lt, hrs_eq⟩ := listPos?_eq_some hr
      have hr'_lt : r' < G.fixedElems.length := by omega
      set y := G.fixedElems[r']'hr'_lt
      have hy_mem : y ∈ G.fixedElems := List.getElem_mem hr'_lt
      have hsp := List.take_append_drop r' G.fixedElems
      have hd1 : G.fixedElems.drop r' = y :: G.fixedElems.drop (r' + 1) := by
        rw [List.drop_eq_getElem_cons hr'_lt]
      have hd2 : G.fixedElems.drop (r' + 1) = x :: G.fixedElems.drop (r' + 2) := by
        rw [List.drop_eq_getElem_cons hrs_lt, hrs_eq]
      rw [hd1, hd2] at hsp
      have hall : G.toTotalOrder.elems =
          (G.rem.flatten ++ G.fixedElems.take r') ++ y :: x :: G.fixedElems.drop (r' + 2) := by
        conv_lhs => rw [G.toTotalOrder_elems_eq, ← hsp]
        simp only [← List.append_assoc]
      have hx_pos := listPos?_append_middle (G.rem.flatten ++ G.fixedElems.take r' ++ [y]) [x]
        (G.fixedElems.drop (r' + 2)) (by simpa [List.append_assoc] using hall) G.toTotalOrder.nodup
        (i := 0) (by simp)
      dsimp only [List.getElem_cons_zero] at hx_pos
      have hx_pos' : listPos? x G.toTotalOrder.elems =
          some (G.rem.flatten ++ G.fixedElems.take r' ++ [y]).length := by
        simpa [List.getElem_cons_zero] using hx_pos
      have hpred : G.toTotalOrder.pred? x = some y := by
        simp only [TotalOrderList.pred?, TotalOrderList.rank?]
        rw [hx_pos']
        have hlen_lt : (G.rem.flatten ++ G.fixedElems.take r').length <
            G.toTotalOrder.elems.length := by
          rw [hall]; simp only [List.length_append, List.length_cons]; omega
        have hlen_succ : (G.rem.flatten ++ G.fixedElems.take r' ++ [y]).length =
            (G.rem.flatten ++ G.fixedElems.take r').length + 1 := by
          simp only [List.length_append, List.length_singleton]
        rw [hlen_succ]
        dsimp only
        rw [List.getElem?_eq_getElem hlen_lt]
        have hall_mid : G.toTotalOrder.elems =
            (G.rem.flatten ++ G.fixedElems.take r') ++ [y] ++ (x :: G.fixedElems.drop (r' + 2)) := by
          simpa [List.append_assoc] using hall
        have hg := getElem_append_middle hall_mid (i := 0) (by simp) hlen_lt
        simpa using hg
      have hpred_o : (stdTwoOracle n G.toTotalOrder).pred x = y := by
        simp [stdTwoOracle, hpred]
      exact ⟨y, G.fixedElems.take r', G.fixedElems.drop (r' + 2), hsp.symm, hpred_o, hy_mem⟩

/-- If `y` immediately precedes `x` inside `G.fixedElems`, then `x ∈ G.fixedElems`,
`G.fixedElems.head? ≠ some x`, and `(stdTwoOracle n G.toTotalOrder).pred x = y`. -/
theorem BlockSuffixState.pred_of_fixedElems_split {n p q : Nat} {ρ : OrderRestr n p q}
    (G : BlockSuffixState ρ) {a b : List Nat} {y x : Nat}
    (hfe : G.fixedElems = a ++ y :: x :: b) :
    x ∈ G.fixedElems ∧ G.fixedElems.head? ≠ some x ∧
    (stdTwoOracle n G.toTotalOrder).pred x = y := by
  have hx : x ∈ G.fixedElems := by rw [hfe]; simp
  have hfe_nd : G.fixedElems.Nodup :=
    G.toTotalOrder.nodup.sublist (by rw [G.toTotalOrder_elems_eq]; exact List.sublist_append_right _ _)
  have hne : G.fixedElems.head? ≠ some x := by
    intro heq
    have hnd := hfe_nd
    rw [hfe] at hnd heq
    cases a with
    | nil =>
        simp only [List.nil_append, List.head?_cons, Option.some.injEq] at heq
        rw [heq] at hnd
        exact (List.nodup_cons.mp hnd).1 List.mem_cons_self
    | cons m ms =>
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at heq
        rw [heq] at hnd
        exact (List.nodup_cons.mp hnd).1
          (List.mem_append_right _ (List.mem_cons_of_mem y List.mem_cons_self))
  obtain ⟨y', a2, b2, hsp', hpred', _⟩ := G.fixedElems_pred_split hx hne
  have h1 := listPos?_append_middle (a ++ [y]) [x] b
    (by simpa [List.append_assoc] using hfe) hfe_nd (i := 0) (by simp)
  have h2 := listPos?_append_middle (a2 ++ [y']) [x] b2
    (by simpa [List.append_assoc] using hsp') hfe_nd (i := 0) (by simp)
  have hlen_eq : (a ++ [y]).length = (a2 ++ [y']).length := by
    have h12 := Option.some.inj (h1.symm.trans h2)
    simpa only [Nat.add_zero] using h12
  have ha_len : a.length = a2.length := by simp at hlen_eq; exact hlen_eq
  have hfe_mid : G.fixedElems = a ++ [y] ++ (x :: b) := by
    simpa [List.append_assoc] using hfe
  have hsp'_mid : G.fixedElems = a2 ++ [y'] ++ (x :: b2) := by
    simpa [List.append_assoc] using hsp'
  have hlt1 : a.length + 0 < G.fixedElems.length := by rw [hfe]; simp
  have hlt2 : a2.length + 0 < G.fixedElems.length := by rw [hsp']; simp
  have hget1 : G.fixedElems[a.length]'(by simpa using hlt1) = y := by
    have hg := getElem_append_middle hfe_mid (i := 0) (by simp) hlt1
    simpa using hg
  have hget2 : G.fixedElems[a2.length]'(by simpa using hlt2) = y' := by
    have hg := getElem_append_middle hsp'_mid (i := 0) (by simp) hlt2
    simpa using hg
  have hidx : G.fixedElems[a.length]'(by simpa using hlt1) =
      G.fixedElems[a2.length]'(by simpa using hlt2) := by congr 1
  exact ⟨hx, hne, (hget1.symm.trans (hidx.trans hget2)).symm ▸ hpred'⟩

/-- Shared `leq x y` invariance whenever `G₁.fixedElems.Sublist G₂.fixedElems` and `x, y ∈ G₁.fixedElems`. -/
theorem blockSuffix_leq_eq_of_sublist {n p q : Nat} {ρ : OrderRestr n p q}
    (G₁ G₂ : BlockSuffixState ρ) (hsub : G₁.fixedElems.Sublist G₂.fixedElems)
    {x y : Nat} (hxy : x < n ∧ y < n) (hx1 : x ∈ G₁.fixedElems) (hy1 : y ∈ G₁.fixedElems) :
    (stdTwoOracle n G₁.toTotalOrder).leq x y = (stdTwoOracle n G₂.toTotalOrder).leq x y := by
  have hx2 := hsub.subset hx1; have hy2 := hsub.subset hy1
  obtain ⟨rx1, hrx1⟩ := (listPos?_isSome_iff G₁.toTotalOrder.elems x).mpr
    (G₁.toTotalOrder.complete x hxy.1)
  obtain ⟨ry1, hry1⟩ := (listPos?_isSome_iff G₁.toTotalOrder.elems y).mpr
    (G₁.toTotalOrder.complete y hxy.2)
  obtain ⟨rx2, hrx2⟩ := (listPos?_isSome_iff G₂.toTotalOrder.elems x).mpr
    (G₂.toTotalOrder.complete x hxy.1)
  obtain ⟨ry2, hry2⟩ := (listPos?_isSome_iff G₂.toTotalOrder.elems y).mpr
    (G₂.toTotalOrder.complete y hxy.2)
  obtain ⟨rx1', hrx1'⟩ := (listPos?_isSome_iff G₁.fixedElems x).mpr hx1
  obtain ⟨ry1', hry1'⟩ := (listPos?_isSome_iff G₁.fixedElems y).mpr hy1
  obtain ⟨rx2', hrx2'⟩ := (listPos?_isSome_iff G₂.fixedElems x).mpr hx2
  obtain ⟨ry2', hry2'⟩ := (listPos?_isSome_iff G₂.fixedElems y).mpr hy2
  have hsub_e1 : G₁.fixedElems.Sublist G₁.toTotalOrder.elems := by
    rw [G₁.toTotalOrder_elems_eq]; exact List.sublist_append_right _ _
  have hsub_e2 : G₂.fixedElems.Sublist G₂.toTotalOrder.elems := by
    rw [G₂.toTotalOrder_elems_eq]; exact List.sublist_append_right _ _
  have h1 := sublist_pos_le_iff hsub_e1 G₁.toTotalOrder.nodup hrx1' hry1' hrx1 hry1
  have h2 := sublist_pos_le_iff hsub (G₂.toTotalOrder.nodup.sublist hsub_e2) hrx1' hry1' hrx2' hry2'
  have h3 := sublist_pos_le_iff hsub_e2 G₂.toTotalOrder.nodup hrx2' hry2' hrx2 hry2
  have hiff : rx1 ≤ ry1 ↔ rx2 ≤ ry2 := h1.trans (h2.symm.trans h3.symm)
  simp only [stdTwoOracle, TotalOrderList.rank?, hrx1, hry1, hrx2, hry2]
  by_cases hle : rx1 ≤ ry1
  · have hle2 := hiff.mp hle; simp [hle, hle2]
  · have hle2 : ¬ (rx2 ≤ ry2) := fun h => hle (hiff.mpr h); simp [hle, hle2]

/-- Out-of-range `leq x y` is always `false` under `stdTwoOracle`. -/
theorem stdTwoOracle_leq_false_of_not_lt {n : Nat} (ord : TotalOrderList n) {x y : Nat}
    (hnot : ¬ (x < n ∧ y < n)) : (stdTwoOracle n ord).leq x y = false := by
  by_cases hx : x < n
  · have hy : ¬ y < n := fun h => hnot ⟨hx, h⟩
    have hny : ord.rank? y = none := by
      cases hr : ord.rank? y with
      | none => rfl
      | some _ =>
          obtain ⟨hlt, rfl⟩ := listPos?_eq_some hr
          exact absurd (ord.inRange _ (List.getElem_mem hlt)) hy
    simp [stdTwoOracle, hny]
  · have hnx : ord.rank? x = none := by
      cases hr : ord.rank? x with
      | none => rfl
      | some _ =>
          obtain ⟨hlt, rfl⟩ := listPos?_eq_some hr
          exact absurd (ord.inRange _ (List.getElem_mem hlt)) hx
    simp [stdTwoOracle, hnx]

/-- Suffix extension preserves every defined oracle query and `BlockQueryDef`. -/
theorem blockSuffix_answer_extends {n p q : Nat} {ρ : OrderRestr n p q}
    {G' G : BlockSuffixState ρ} (hext : G'.Extends G) {query : Nat} (hdef : BlockQueryDef G query) :
    G'.toOracle query = G.toOracle query ∧ BlockQueryDef G' query := by
  obtain ⟨pre, hseen⟩ := hext
  have hfe : G'.fixedElems = pre.flatten ++ G.fixedElems := by
    simp only [BlockSuffixState.fixedElems, hseen, List.flatten_append, List.append_assoc]
  have hsub : G.fixedElems.Sublist G'.fixedElems := by
    rw [hfe]; exact List.sublist_append_right _ _
  have hlt4 : query % 4 < 4 := Nat.mod_lt query (by omega)
  simp only [BlockQueryDef] at hdef ⊢
  simp only [BlockSuffixState.toOracle, encodeTwoOracle]
  match hm : query % 4 with
  | 0 =>
      simp only [hm] at hdef ⊢
      set x := fstNat (query / 4); set y := sndNat (query / 4)
      refine ⟨?_, fun hxy => ⟨hsub.subset (hdef hxy).1, hsub.subset (hdef hxy).2⟩⟩
      by_cases hxy : x < n ∧ y < n
      · have heq := blockSuffix_leq_eq_of_sublist G G' hsub hxy (hdef hxy).1 (hdef hxy).2
        simp [heq]
      · simp [stdTwoOracle_leq_false_of_not_lt _ hxy]
  | 1 =>
      simp only [hm] at hdef ⊢
      set x := query / 4
      by_cases hx : x < n
      · obtain ⟨hx_fe, hne⟩ := hdef hx
        obtain ⟨y, a, b, hsp, hpred1, _⟩ := G.fixedElems_pred_split hx_fe hne
        have hsp' : G'.fixedElems = (pre.flatten ++ a) ++ y :: x :: b := by
          rw [hfe, hsp]; simp only [List.append_assoc]
        obtain ⟨hx', hne', hpred2⟩ := G'.pred_of_fixedElems_split hsp'
        exact ⟨hpred2.trans hpred1.symm, fun _ => ⟨hx', hne'⟩⟩
      · exact ⟨(stdTwoOracle_pred_of_ge G'.toTotalOrder (by omega)).trans
          (stdTwoOracle_pred_of_ge G.toTotalOrder (by omega)).symm, fun h => absurd h hx⟩
  | 2 | 3 => exact ⟨rfl, trivial⟩
  | _ + 4 => omega

/-- Prepending a single small block `B ∈ ρ.smallBlocks` onto `G.seen` (no-op if already present). -/
def BlockSuffixState.addBlock {n p q : Nat} {ρ : OrderRestr n p q}
    (G : BlockSuffixState ρ) (B : List Nat) (hB : B ∈ ρ.smallBlocks) : BlockSuffixState ρ :=
  if hmem : B ∈ G.seen then G
  else
    { seen := B :: G.seen
      sub := fun C hC => (List.mem_cons.mp hC).elim (fun h => h ▸ hB) (G.sub C)
      nodup := List.nodup_cons.mpr ⟨hmem, G.nodup⟩ }

/-- `G.addBlock B hB` extends `G` and increases `size` by at most `1`. -/
theorem BlockSuffixState.addBlock_spec {n p q : Nat} {ρ : OrderRestr n p q}
    (G : BlockSuffixState ρ) (B : List Nat) (hB : B ∈ ρ.smallBlocks) :
    (G.addBlock B hB).Extends G ∧ (G.addBlock B hB).size ≤ G.size + 1 ∧
    B ∈ (G.addBlock B hB).seen := by
  dsimp only [BlockSuffixState.addBlock]
  split_ifs with hm
  · exact ⟨⟨[], rfl⟩, Nat.le_succ _, hm⟩
  · exact ⟨⟨[B], rfl⟩, Nat.le_refl _, List.mem_cons_self⟩

/-- Ensure element `x < n` lies in `fixedElems` by adding `ρ.blockOf x` if it is a small block. -/
def BlockSuffixState.addPoint {n p q : Nat} {ρ : OrderRestr n p q}
    (G : BlockSuffixState ρ) (x : Nat) : BlockSuffixState ρ :=
  if hB : ρ.blockOf x ∈ ρ.smallBlocks then G.addBlock (ρ.blockOf x) hB else G

/-- Specification of `G.addPoint x`: extends `G`, increases size by `≤ 1`, and places `x ∈ fixedElems`
whenever `x < n`. -/
theorem BlockSuffixState.addPoint_spec {n p q : Nat} {ρ : OrderRestr n p q}
    (G : BlockSuffixState ρ) {x : Nat} (hx : x < n) :
    (G.addPoint x).Extends G ∧ (G.addPoint x).size ≤ G.size + 1 ∧
    x ∈ (G.addPoint x).fixedElems := by
  have hbs := ρ.blockOf_spec hx
  dsimp only [BlockSuffixState.addPoint]
  split_ifs with hsm
  · obtain ⟨hext, hsz, hmem⟩ := G.addBlock_spec (ρ.blockOf x) hsm
    refine ⟨hext, hsz, ?_⟩
    simp only [BlockSuffixState.fixedElems, List.mem_append, List.mem_flatten]
    exact Or.inl ⟨ρ.blockOf x, hmem, hbs.1⟩
  · refine ⟨blockSuffix_extends_refl G, Nat.le_succ _, ?_⟩
    rcases List.mem_cons.mp hbs.2.1 with hbig | hsm'
    · simp only [BlockSuffixState.fixedElems, List.mem_append]
      exact Or.inr (hbig ▸ hbs.1)
    · exact absurd hsm' hsm

/-- **`AT13_OP` Claim 1 (`stepCost = 2`):** Under `G.size + 2 ≤ q`, any single oracle query `query`
can be defined in an extension `G'` of `G` (`G'.size ≤ G.size + 2`). -/
theorem blockSuffix_define_query {n p q : Nat} {ρ : OrderRestr n p q}
    (G : BlockSuffixState ρ) (hbud : G.size + 2 ≤ q) (query : Nat) :
    ∃ G' : BlockSuffixState ρ, G'.Extends G ∧ BlockQueryDef G' query ∧ G'.size ≤ G.size + 2 := by
  have hlt4 : query % 4 < 4 := Nat.mod_lt query (by omega)
  match hm : query % 4 with
  | 0 =>
      set x := fstNat (query / 4); set y := sndNat (query / 4)
      by_cases hxy : x < n ∧ y < n
      · let G1 := G.addPoint x
        let G2 := G1.addPoint y
        obtain ⟨he1, hsz1, hx1⟩ := G.addPoint_spec hxy.1
        obtain ⟨he2, hsz2, hy2⟩ := G1.addPoint_spec hxy.2
        have hx2 : x ∈ G2.fixedElems := by
          obtain ⟨pre, hp⟩ := he2
          dsimp only [G2]
          simp only [BlockSuffixState.fixedElems, hp, List.flatten_append, List.append_assoc,
            List.mem_append]
          simp only [BlockSuffixState.fixedElems, List.mem_append] at hx1
          rcases hx1 with h1 | h2
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
        refine ⟨G2, blockSuffix_extends_trans he2 he1, ?_, ?_⟩
        · simp only [BlockQueryDef, hm]
          exact fun _ => ⟨hx2, hy2⟩
        · have h1 : G1.size ≤ G.size + 1 := hsz1
          have h2 : G2.size ≤ G1.size + 1 := hsz2
          omega
      · refine ⟨G, blockSuffix_extends_refl G, ?_, Nat.le_add_right _ _⟩
        simp only [BlockQueryDef, hm]; exact fun h => absurd h hxy
  | 1 =>
      set x := query / 4
      by_cases hx : x < n
      · let G1 := G.addPoint x
        obtain ⟨he1, hsz1, hx1⟩ := G.addPoint_spec hx
        by_cases hhead : G1.fixedElems.head? = some x
        · have hG1_lt : G1.size < q := by have h1 : G1.size ≤ G.size + 1 := hsz1; omega
          have hne : G1.rem ≠ [] := G1.rem_nonempty_of_size_lt hG1_lt
          cases hr : G1.rem with
          | nil => exact absurd hr hne
          | cons B Bs =>
              have hB_mem : B ∈ ρ.smallBlocks :=
                (List.mem_filter.mp (hr ▸ List.mem_cons_self)).1
              have hB_nin : B ∉ G1.seen := by
                have hf := (List.mem_filter.mp (hr ▸ List.mem_cons_self)).2
                simpa [Bool.not_eq_true', decide_eq_false_iff_not] using hf
              let G2 : BlockSuffixState ρ :=
                { seen := B :: G1.seen
                  sub := fun C hC => (List.mem_cons.mp hC).elim (fun h => h ▸ hB_mem) (G1.sub C)
                  nodup := List.nodup_cons.mpr ⟨hB_nin, G1.nodup⟩ }
              have hB_ne := ρ.block_ne_nil (List.mem_cons_of_mem _ hB_mem)
              have he2 : G2.Extends G1 := ⟨[B], rfl⟩
              have hx2 : x ∈ G2.fixedElems := by
                dsimp only [G2, BlockSuffixState.fixedElems]
                rw [List.flatten_cons, List.append_assoc, List.mem_append]
                exact Or.inr hx1
              have hne2 : G2.fixedElems.head? ≠ some x := by
                cases hB_eq : B with
                | nil => exact absurd hB_eq hB_ne
                | cons a as =>
                    have hhd : G2.fixedElems.head? = some a := by
                      simp [G2, BlockSuffixState.fixedElems, hB_eq]
                    have hnd2 := G2.toTotalOrder.nodup
                    have hsub2 : G2.fixedElems.Sublist G2.toTotalOrder.elems := by
                      rw [G2.toTotalOrder_elems_eq]; exact List.sublist_append_right _ _
                    have hfe2_nd := hnd2.sublist hsub2
                    have hfe2_eq : G2.fixedElems = a :: (as ++ G1.fixedElems) := by
                      simp [G2, BlockSuffixState.fixedElems, hB_eq, List.append_assoc]
                    rw [hfe2_eq] at hfe2_nd
                    have ha_nin := (List.nodup_cons.mp hfe2_nd).1
                    intro heq
                    rw [hhd, Option.some.injEq] at heq
                    exact ha_nin (heq ▸ List.mem_append_right as hx1)
              have hsz2 : G2.size ≤ G.size + 2 := by
                have h1 : G1.size ≤ G.size + 1 := hsz1
                have h2 : G2.size = G1.size + 1 := rfl
                omega
              refine ⟨G2, blockSuffix_extends_trans he2 he1, ?_, hsz2⟩
              simp only [BlockQueryDef, hm]; exact fun _ => ⟨hx2, hne2⟩
        · have hsz1' : G1.size ≤ G.size + 2 := by have h1 : G1.size ≤ G.size + 1 := hsz1; omega
          refine ⟨G1, he1, ?_, hsz1'⟩
          simp only [BlockQueryDef, hm]; exact fun _ => ⟨hx1, hhead⟩
      · refine ⟨G, blockSuffix_extends_refl G, ?_, Nat.le_add_right _ _⟩
        simp only [BlockQueryDef, hm]; exact fun h => absurd h hx
  | 2 | 3 =>
      refine ⟨G, blockSuffix_extends_refl G, ?_, Nat.le_add_right _ _⟩
      simp [BlockQueryDef, hm]
  | _ + 4 => omega

/-- Small blocks directly referenced by query `query` under `G`. -/
def BlockSuffixState.queryBlocks {n p q : Nat} {ρ : OrderRestr n p q}
    (G : BlockSuffixState ρ) (query : Nat) : List (List Nat) :=
  if query % 4 = 0 then
    [ρ.blockOf (fstNat (query / 4)), ρ.blockOf (sndNat (query / 4))]
  else if query % 4 = 1 then
    [ρ.blockOf (query / 4), ρ.blockOf ((stdTwoOracle n G.toTotalOrder).pred (query / 4))]
  else []

/-- Every single query references at most `2` blocks. -/
theorem BlockSuffixState.queryBlocks_length_le {n p q : Nat} {ρ : OrderRestr n p q}
    (G : BlockSuffixState ρ) (query : Nat) :
    (G.queryBlocks query).length ≤ 2 := by
  dsimp only [BlockSuffixState.queryBlocks]
  split_ifs <;> simp

/-- Any element `z < n` lies in `G.fixedElems` whenever `ρ.blockOf z ∈ G.seen` or
`ρ.blockOf z = ρ.bigBlock`. -/
theorem BlockSuffixState.mem_fixedElems_of_block {n p q : Nat} {ρ : OrderRestr n p q}
    (G : BlockSuffixState ρ) {z : Nat} (hz : z < n)
    (hk : ρ.blockOf z ∈ ρ.smallBlocks → ρ.blockOf z ∈ G.seen) :
    z ∈ G.fixedElems := by
  have hbs := ρ.blockOf_spec hz
  simp only [BlockSuffixState.fixedElems, List.mem_append, List.mem_flatten]
  rcases List.mem_cons.mp hbs.2.1 with hbig | hsm
  · exact Or.inr (hbig ▸ hbs.1)
  · exact Or.inl ⟨ρ.blockOf z, hk hsm, hbs.1⟩

/-- Helper bounding `(qs.flatMap G.queryBlocks).length ≤ 2 * qs.length`. -/
theorem flatMap_queryBlocks_length_le {n p q : Nat} {ρ : OrderRestr n p q}
    (G : BlockSuffixState ρ) (qs : List Nat) :
    (qs.flatMap G.queryBlocks).length ≤ 2 * qs.length := by
  induction qs with
  | nil => simp
  | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h2 := G.queryBlocks_length_le a
      omega

/-- Helper: flattening a filtered list of blocks is a sublist of flattening the original list. -/
theorem flatten_filter_sublist {α : Type} (L : List (List α)) (p : List α → Bool) :
    (L.filter p).flatten.Sublist L.flatten := by
  induction L with
  | nil => simp
  | cons B Bs ih =>
      simp only [List.filter_cons]
      split_ifs
      · simp only [List.flatten_cons]; exact List.Sublist.append (List.Sublist.refl B) ih
      · simp only [List.flatten_cons]; exact List.Sublist.append (List.nil_sublist B) ih

/-- **`AT13_OP` Claim 2 Compression (`stepCost = 2`):**
Given `G` and any query list `qs` defined in `G`, filtering `G.seen` down to the blocks
referenced by `qs` yields `G'` of size `≤ 2 * qs.length` agreeing with `G` on every `q ∈ qs`. -/
theorem blockSuffix_compress {n p q : Nat} {ρ : OrderRestr n p q}
    (G : BlockSuffixState ρ) (qs : List Nat) (hqs : ∀ query ∈ qs, BlockQueryDef G query) :
    ∃ G' : BlockSuffixState ρ, G'.size ≤ 2 * qs.length ∧
      ∀ query ∈ qs, G'.toOracle query = G.toOracle query ∧ BlockQueryDef G' query := by
  let keepPool := qs.flatMap G.queryBlocks
  let G' : BlockSuffixState ρ :=
    { seen := G.seen.filter fun B => decide (B ∈ keepPool)
      sub := fun B hB => G.sub B (List.mem_filter.mp hB).1
      nodup := G.nodup.filter _ }
  have hsub_seen : G'.seen.Subperm keepPool :=
    List.Nodup.subperm G'.nodup fun B hB => of_decide_eq_true (List.mem_filter.mp hB).2
  have hsz : G'.size ≤ 2 * qs.length := by
    have h1 := hsub_seen.length_le
    have h2 := flatMap_queryBlocks_length_le G qs
    dsimp only [keepPool] at h1
    change G'.size ≤ (qs.flatMap G.queryBlocks).length at h1
    omega
  have hfe_sub : G'.fixedElems.Sublist G.fixedElems :=
    List.Sublist.append (flatten_filter_sublist G.seen _) (List.Sublist.refl ρ.bigBlock)
  refine ⟨G', hsz, fun query hq_mem => ?_⟩
  have hdef := hqs query hq_mem
  have hlt4 : query % 4 < 4 := Nat.mod_lt query (by omega)
  have hmem_fe : ∀ z, z < n → z ∈ G.fixedElems → ρ.blockOf z ∈ keepPool → z ∈ G'.fixedElems := by
    intro z hz hz_fe hz_kp
    apply G'.mem_fixedElems_of_block hz
    intro hsm
    refine List.mem_filter.mpr ⟨?_, decide_eq_true hz_kp⟩
    simp only [BlockSuffixState.fixedElems, List.mem_append, List.mem_flatten] at hz_fe
    rcases hz_fe with ⟨B, hB_mem, hzB⟩ | hbig
    · exact (ρ.blockOf_spec hz).2.2 B (List.mem_cons_of_mem _ (G.sub B hB_mem)) hzB ▸ hB_mem
    · exfalso
      have hnd := ρ.nodup; rw [List.flatten_cons, List.nodup_append] at hnd
      exact hnd.2.2 z hbig z (List.mem_flatten.mpr ⟨ρ.blockOf z, hsm, (ρ.blockOf_spec hz).1⟩) rfl
  simp only [BlockSuffixState.toOracle, encodeTwoOracle]
  simp only [BlockQueryDef] at hdef ⊢
  match hm : query % 4 with
  | 0 =>
      simp only [hm] at hdef ⊢
      set x := fstNat (query / 4); set y := sndNat (query / 4)
      by_cases hxy : x < n ∧ y < n
      · have hqb : G.queryBlocks query = [ρ.blockOf x, ρ.blockOf y] := by
          simp [BlockSuffixState.queryBlocks, hm, x, y]
        have hkp : ρ.blockOf x ∈ keepPool ∧ ρ.blockOf y ∈ keepPool :=
          ⟨List.mem_flatMap.mpr ⟨query, hq_mem, by rw [hqb]; simp⟩,
           List.mem_flatMap.mpr ⟨query, hq_mem, by rw [hqb]; simp⟩⟩
        have hx' := hmem_fe x hxy.1 (hdef hxy).1 hkp.1
        have hy' := hmem_fe y hxy.2 (hdef hxy).2 hkp.2
        have heq := blockSuffix_leq_eq_of_sublist G' G hfe_sub hxy hx' hy'
        exact ⟨by simp [heq], fun _ => ⟨hx', hy'⟩⟩
      · exact ⟨by simp [stdTwoOracle_leq_false_of_not_lt _ hxy], fun h => absurd h hxy⟩
  | 1 =>
      simp only [hm] at hdef ⊢
      set x := query / 4
      by_cases hx : x < n
      · obtain ⟨hx_fe, hne⟩ := hdef hx
        obtain ⟨y, a, b, hsp, hpred, hy_fe⟩ := G.fixedElems_pred_split hx_fe hne
        have hy_lt : y < n := G.toTotalOrder.inRange y (by
          rw [G.toTotalOrder_elems_eq]; exact List.mem_append_right _ hy_fe)
        have hqb : G.queryBlocks query = [ρ.blockOf x, ρ.blockOf y] := by
          simp [BlockSuffixState.queryBlocks, hm, hpred, x]
        have hkp_x : ρ.blockOf x ∈ keepPool :=
          List.mem_flatMap.mpr ⟨query, hq_mem, by rw [hqb]; simp⟩
        have hkp_y : ρ.blockOf y ∈ keepPool :=
          List.mem_flatMap.mpr ⟨query, hq_mem, by rw [hqb]; simp⟩
        have hx' := hmem_fe x hx hx_fe hkp_x
        have hy' := hmem_fe y hy_lt hy_fe hkp_y
        have hfe_nd : G.fixedElems.Nodup :=
          G.toTotalOrder.nodup.sublist (by rw [G.toTotalOrder_elems_eq]; exact List.sublist_append_right _ _)
        obtain ⟨a', b', hsp'⟩ := sublist_adj_preserved hfe_sub hfe_nd hsp hy' hx'
        obtain ⟨hx'', hne'', hpred'⟩ := G'.pred_of_fixedElems_split hsp'
        exact ⟨hpred'.trans hpred.symm, fun _ => ⟨hx'', hne''⟩⟩
      · exact ⟨(stdTwoOracle_pred_of_ge G'.toTotalOrder (by omega)).trans
          (stdTwoOracle_pred_of_ge G.toTotalOrder (by omega)).symm, fun h => absurd h hx⟩
  | 2 | 3 => exact ⟨rfl, trivial⟩
  | _ + 4 => omega

/-- Iterated `blockSuffix_define_query` along all queries of `M` evaluated on `xs`, taking at most
`2 * m` additional blocks (`m ≥ queryCount`). -/
theorem blockSuffix_define_func {n p q ar : Nat} {ρ : OrderRestr n p q}
    (G : BlockSuffixState ρ) (M : RelPV1Func ar) (xs : Fin ar → Nat) (m : Nat)
    (hbud : G.size + 2 * m ≤ q)
    (hMq : ∀ α : Oracle, (evalRelPV1WithQueries M α xs).2.length ≤ m) :
    ∃ G' : BlockSuffixState ρ, G'.Extends G ∧ G'.size ≤ G.size + 2 * m ∧
      ∀ query ∈ (evalRelPV1WithQueries M G'.toOracle xs).2, BlockQueryDef G' query := by
  have hstep : ∀ steps ≤ m, ∃ G' : BlockSuffixState ρ,
      G'.Extends G ∧ G'.size ≤ G.size + 2 * steps ∧
      ∀ query ∈ (evalRelPV1WithQueries M G'.toOracle xs).2.take steps, BlockQueryDef G' query := by
    intro steps hs
    induction steps with
    | zero => exact ⟨G, blockSuffix_extends_refl G, by simp, fun _ hm => by simp at hm⟩
    | succ s' ih =>
        obtain ⟨G1, he1, hsz1, hdef1⟩ := ih (Nat.le_of_succ_le hs)
        set qs1 := (evalRelPV1WithQueries M G1.toOracle xs).2
        by_cases hlt : s' < qs1.length
        · have hG1_bud : G1.size + 2 ≤ q := by omega
          obtain ⟨G2, he2, hdef_q, hsz2⟩ := blockSuffix_define_query G1 hG1_bud qs1[s']
          have hloc := (relPV1_prefix_locality M G1.toOracle G2.toOracle xs s'
            (fun q' hq' => (blockSuffix_answer_extends he2 (hdef1 q' hq')).1.symm)).1
          refine ⟨G2, blockSuffix_extends_trans he2 he1, by omega, fun q' hq' => ?_⟩
          rw [hloc] at hq'
          obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hq'
          have hidx_le : idx ≤ s' := by simp only [List.length_take] at hidx_lt; omega
          by_cases heq_idx : idx = s'
          · have hq_eq : q' = qs1[s'] := by rw [← hidx_eq, List.getElem_take]; congr 1
            rw [hq_eq]; exact hdef_q
          · have hq_prev : q' ∈ qs1.take s' := by
              let tk := qs1.take s'
              have hlt' : idx < tk.length := by simp [tk, List.length_take]; omega
              have hval : tk[idx] = q' := by
                simp only [tk, List.getElem_take]; rw [← hidx_eq, List.getElem_take]
              exact hval ▸ List.getElem_mem hlt'
            exact (blockSuffix_answer_extends he2 (hdef1 q' hq_prev)).2
        · refine ⟨G1, he1, by omega, fun q' hq' => ?_⟩
          change q' ∈ qs1.take (s' + 1) at hq'
          have hge : qs1.length ≤ s' := by omega
          apply hdef1 q'
          rw [List.take_of_length_le hge]
          rwa [List.take_of_length_le (by omega)] at hq'
  obtain ⟨G', he, hsz, hdef⟩ := hstep m (Nat.le_refl m)
  exact ⟨G', he, hsz, fun query hq => hdef query (by rwa [List.take_of_length_le (hMq G'.toOracle)])⟩

/-- Helper bounding `maxBitLen (relVec2 a b) ≤ max (bitLen a) (bitLen b)`. -/
theorem at13MaxBitLen_relVec2 (a b : Nat) :
    maxBitLen (relVec2 a b) ≤ max (bitLen a) (bitLen b) := by
  apply maxBitLen_le
  intro i; fin_cases i
  · exact Nat.le_max_left _ _
  · exact Nat.le_max_right _ _

/-- Helper bounding `maxBitLen (consEnv s xs) ≤ max (bitLen s) (maxBitLen xs)`. -/
theorem at13MaxBitLen_consEnv {k : Nat} (s : Nat) (xs : Fin k → Nat) :
    maxBitLen (consEnv s xs) ≤ max (bitLen s) (maxBitLen xs) := by
  apply maxBitLen_le
  intro i
  cases i using Fin.cases with
  | zero => simp [consEnv]
  | succ j =>
      simp only [consEnv_succ]
      exact Nat.le_trans (bitLen_le_maxBitLen xs j) (Nat.le_max_right _ _)

/-- Helper bounding `bitLen (a * b) ≤ bitLen a + bitLen b`. -/
theorem at13_bitLen_mul_le (a b : Nat) : bitLen (a * b) ≤ bitLen a + bitLen b := by
  apply bitLen_le_iff_lt_two_pow.mpr
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul'' (lt_two_pow_bitLen a) (lt_two_pow_bitLen b)

/-- Shared query-count envelope for a parametrized `RelPV1PLSInstance 2` over input bit-length `M`. -/
def at13PLSQuerySumPoly (P : RelPV1PLSInstance 2) : PolyBound :=
  let sbLenPoly : PolyBound := (relLenPoly P.solBound).max PolyBound.id
  (((((relQueryPoly P.solBound).add (relQueryPoly P.costBound)).add (relQueryPoly P.init)).add
    ((relQueryPoly P.cost).comp sbLenPoly)).add ((relQueryPoly P.next).comp sbLenPoly)).add
    (((relQueryPoly P.proj).comp sbLenPoly).add (PolyBound.const 2))

/-- Lower bound relating individual query polynomials of `P : RelPV1PLSInstance 2` to
`at13PLSQuerySumPoly P`. -/
theorem at13PLSQuerySumPoly_ge (P : RelPV1PLSInstance 2) (M : Nat) :
    let sbLenPoly : PolyBound := (relLenPoly P.solBound).max PolyBound.id
    (relQueryPoly P.solBound).eval M + (relQueryPoly P.costBound).eval M +
      (relQueryPoly P.init).eval M + ((relQueryPoly P.cost).comp sbLenPoly).eval M +
      ((relQueryPoly P.next).comp sbLenPoly).eval M +
      ((relQueryPoly P.proj).comp sbLenPoly).eval M + 2 ≤ (at13PLSQuerySumPoly P).eval M := by
  dsimp only; unfold at13PLSQuerySumPoly; dsimp only
  let sb := (relLenPoly P.solBound).max PolyBound.id
  let p1 := (relQueryPoly P.solBound).add (relQueryPoly P.costBound)
  let p2 := p1.add (relQueryPoly P.init)
  let p3 := p2.add ((relQueryPoly P.cost).comp sb)
  let p4 := p3.add ((relQueryPoly P.next).comp sb)
  let p5 := ((relQueryPoly P.proj).comp sb).add (PolyBound.const 2)
  have h1 := PolyBound.le_eval_add (relQueryPoly P.solBound) (relQueryPoly P.costBound) M
  have h2 := PolyBound.le_eval_add p1 (relQueryPoly P.init) M
  have h3 := PolyBound.le_eval_add p2 ((relQueryPoly P.cost).comp sb) M
  have h4 := PolyBound.le_eval_add p3 ((relQueryPoly P.next).comp sb) M
  have h5 := PolyBound.le_eval_add ((relQueryPoly P.proj).comp sb) (PolyBound.const 2) M
  have h6 := PolyBound.le_eval_add p4 p5 M
  have hc2 : (PolyBound.const 2).eval M = 3 := PolyBound.eval_const 2 M
  dsimp only [p1, p2, p3, p4, p5, sb] at h1 h2 h3 h4 h5 h6 ⊢
  omega

/-- Generic `BlockSuffixState ρ` `PLS` minimality refutation (`stepCost = 2`): given
`P : RelPV1PLSInstance 2`, input pair `xs : Fin 2 → Nat`, and query bound `k` with `8 * k + 2 ≤ q`,
returns a local optimum `(sStar, Gfin)` with `Gfin.size < q` and `predQueryKey (fstNat z)` defined. -/
theorem at13_block_pls_local_opt {n p q : Nat} (ρ : OrderRestr n p q)
    (P : RelPV1PLSInstance 2) (xs : Fin 2 → Nat) (k : Nat)
    (hk_ge : (at13PLSQuerySumPoly P).eval (maxBitLen xs) ≤ k)
    (hbud : 8 * k + 2 ≤ q) :
    ∃ (sStar : Nat) (Gfin : BlockSuffixState ρ),
      Gfin.size < q ∧
      P.IsLocalOpt Gfin.toOracle xs sStar ∧
      BlockQueryDef Gfin
        (predQueryKey (fstNat (fstNat (sndNat (sndNat (P.evalProj Gfin.toOracle xs sStar)))))) := by
  let M := maxBitLen xs
  let sbLenPoly : PolyBound := (relLenPoly P.solBound).max PolyBound.id
  set qSol : Nat := (relQueryPoly P.solBound).eval M
  set qCostB : Nat := (relQueryPoly P.costBound).eval M
  set qInit : Nat := (relQueryPoly P.init).eval M
  set qCost : Nat := ((relQueryPoly P.cost).comp sbLenPoly).eval M
  set qNext : Nat := ((relQueryPoly P.next).comp sbLenPoly).eval M
  set qProj : Nat := ((relQueryPoly P.proj).comp sbLenPoly).eval M
  have hq_sum : qSol + qCostB + qInit + qCost + qNext + qProj + 2 ≤ k :=
    Nat.le_trans (at13PLSQuerySumPoly_ge P M) hk_ge
  have hsol_q : ∀ α, (evalRelPV1WithQueries P.solBound α xs).2.length ≤ qSol := fun α =>
    relPV1_query_count_bound α P.solBound xs
  have hcostB_q : ∀ α, (evalRelPV1WithQueries P.costBound α xs).2.length ≤ qCostB := fun α =>
    relPV1_query_count_bound α P.costBound xs
  have hinit_q : ∀ α, (evalRelPV1WithQueries P.init α xs).2.length ≤ qInit := fun α =>
    relPV1_query_count_bound α P.init xs
  have hbl_feas : ∀ α s, s ≤ evalRelPV1 α P.solBound xs →
      maxBitLen (consEnv s xs) ≤ sbLenPoly.eval M := fun α s hs => by
    have h1 := at13MaxBitLen_consEnv s xs
    have h2 : bitLen s ≤ (relLenPoly P.solBound).eval M :=
      Nat.le_trans (bitLen_mono hs) (relPV1_poly_bitLen α P.solBound xs)
    have h3 := PolyBound.le_eval_max_left (relLenPoly P.solBound) PolyBound.id M
    have h4 := PolyBound.le_eval_max_right (relLenPoly P.solBound) PolyBound.id M
    simp only [PolyBound.eval_id] at h4
    change maxBitLen (consEnv s xs) ≤ ((relLenPoly P.solBound).max PolyBound.id).eval M
    omega
  have hcost_q : ∀ α s, s ≤ evalRelPV1 α P.solBound xs →
      ∀ β, (evalRelPV1WithQueries P.cost β (consEnv s xs)).2.length ≤ qCost := fun α s hs β =>
    Nat.le_trans (relPV1_query_count_bound β P.cost (consEnv s xs))
      (Nat.le_trans (PolyBound.eval_mono (relQueryPoly P.cost) (hbl_feas α s hs))
        (PolyBound.le_eval_comp (relQueryPoly P.cost) sbLenPoly M))
  have hnext_q : ∀ α s, s ≤ evalRelPV1 α P.solBound xs →
      ∀ β, (evalRelPV1WithQueries P.next β (consEnv s xs)).2.length ≤ qNext := fun α s hs β =>
    Nat.le_trans (relPV1_query_count_bound β P.next (consEnv s xs))
      (Nat.le_trans (PolyBound.eval_mono (relQueryPoly P.next) (hbl_feas α s hs))
        (PolyBound.le_eval_comp (relQueryPoly P.next) sbLenPoly M))
  have hproj_q : ∀ α s, s ≤ evalRelPV1 α P.solBound xs →
      ∀ β, (evalRelPV1WithQueries P.proj β (consEnv s xs)).2.length ≤ qProj := fun α s hs β =>
    Nat.le_trans (relPV1_query_count_bound β P.proj (consEnv s xs))
      (Nat.le_trans (PolyBound.eval_mono (relQueryPoly P.proj) (hbl_feas α s hs))
        (PolyBound.le_eval_comp (relQueryPoly P.proj) sbLenPoly M))
  have hloc_ext : ∀ {ar : Nat} (F : RelPV1Func ar) (ys : Fin ar → Nat) {G' G : BlockSuffixState ρ},
      G'.Extends G → (∀ query ∈ (evalRelPV1WithQueries F G.toOracle ys).2, BlockQueryDef G query) →
      evalRelPV1WithQueries F G'.toOracle ys = evalRelPV1WithQueries F G.toOracle ys := by
    intro ar F ys G' G hext hd
    refine (relPV1_oracle_locality F G.toOracle G'.toOracle ys fun q' hq' => ?_).symm
    exact (blockSuffix_answer_extends hext (hd q' hq')).1.symm
  let ValidState (s : Nat) (G : BlockSuffixState ρ) : Prop :=
    G.size ≤ 2 * k ∧
    s ≤ evalRelPV1 G.toOracle P.solBound xs ∧
    (∀ q' ∈ (evalRelPV1WithQueries P.solBound G.toOracle xs).2, BlockQueryDef G q') ∧
    (∀ q' ∈ (evalRelPV1WithQueries P.costBound G.toOracle xs).2, BlockQueryDef G q') ∧
    (∀ q' ∈ (evalRelPV1WithQueries P.cost G.toOracle (consEnv s xs)).2, BlockQueryDef G q')
  have hcomp_valid : ∀ (G : BlockSuffixState ρ) (s : Nat),
      s ≤ evalRelPV1 G.toOracle P.solBound xs →
      (∀ q' ∈ (evalRelPV1WithQueries P.solBound G.toOracle xs).2, BlockQueryDef G q') →
      (∀ q' ∈ (evalRelPV1WithQueries P.costBound G.toOracle xs).2, BlockQueryDef G q') →
      (∀ q' ∈ (evalRelPV1WithQueries P.cost G.toOracle (consEnv s xs)).2, BlockQueryDef G q') →
      ∃ Gc : BlockSuffixState ρ, ValidState s Gc ∧
        P.evalCost Gc.toOracle xs s = P.evalCost G.toOracle xs s := by
    intro G s hs hds hdc hdt
    let qs := (evalRelPV1WithQueries P.solBound G.toOracle xs).2 ++
      (evalRelPV1WithQueries P.costBound G.toOracle xs).2 ++
      (evalRelPV1WithQueries P.cost G.toOracle (consEnv s xs)).2
    obtain ⟨Gc, hsz, hpr⟩ := blockSuffix_compress G qs (fun q' hq' => by
      simp only [qs, List.mem_append] at hq'
      rcases hq' with (h1 | h2) | h3
      · exact hds q' h1
      · exact hdc q' h2
      · exact hdt q' h3)
    have hsb : evalRelPV1WithQueries P.solBound Gc.toOracle xs =
        evalRelPV1WithQueries P.solBound G.toOracle xs :=
      (relPV1_oracle_locality P.solBound G.toOracle Gc.toOracle xs fun q' hq' =>
        (hpr q' (List.mem_append_left _ (List.mem_append_left _ hq'))).1.symm).symm
    have hcb : evalRelPV1WithQueries P.costBound Gc.toOracle xs =
        evalRelPV1WithQueries P.costBound G.toOracle xs :=
      (relPV1_oracle_locality P.costBound G.toOracle Gc.toOracle xs fun q' hq' =>
        (hpr q' (List.mem_append_left _ (List.mem_append_right _ hq'))).1.symm).symm
    have hct : evalRelPV1WithQueries P.cost Gc.toOracle (consEnv s xs) =
        evalRelPV1WithQueries P.cost G.toOracle (consEnv s xs) :=
      (relPV1_oracle_locality P.cost G.toOracle Gc.toOracle (consEnv s xs) fun q' hq' =>
        (hpr q' (List.mem_append_right _ hq')).1.symm).symm
    have hlen : qs.length ≤ k := by
      have hql : qs.length = (evalRelPV1WithQueries P.solBound G.toOracle xs).2.length +
          (evalRelPV1WithQueries P.costBound G.toOracle xs).2.length +
          (evalRelPV1WithQueries P.cost G.toOracle (consEnv s xs)).2.length := by
        dsimp only [qs]
        simp only [List.length_append]
      have h1 := hsol_q G.toOracle; have h2 := hcostB_q G.toOracle
      have h3 := hcost_q G.toOracle s hs G.toOracle
      omega
    refine ⟨Gc, ⟨Nat.le_trans hsz (Nat.mul_le_mul_left 2 hlen),
      by change s ≤ (evalRelPV1WithQueries P.solBound Gc.toOracle xs).1; rw [hsb]; exact hs,
      by rw [hsb]; intro q' hq'; exact (hpr q' (List.mem_append_left _ (List.mem_append_left _ hq'))).2,
      by rw [hcb]; intro q' hq'; exact (hpr q' (List.mem_append_left _ (List.mem_append_right _ hq'))).2,
      by rw [hct]; intro q' hq'; exact (hpr q' (List.mem_append_right _ hq')).2⟩, ?_⟩
    simp only [RelPV1PLSInstance.evalCost, evalRelPV1, hct, hcb]
  have hnonempty : ∃ v : Nat, ∃ (s : Nat) (G : BlockSuffixState ρ),
      ValidState s G ∧ P.evalCost G.toOracle xs s = v := by
    have h0sz : (BlockSuffixState.empty ρ).size = 0 := rfl
    obtain ⟨G1, _, hsz1, hdef1⟩ := blockSuffix_define_func (BlockSuffixState.empty ρ)
      P.solBound xs qSol (by omega) hsol_q
    obtain ⟨G2, he21, hsz2, hdef2⟩ := blockSuffix_define_func G1 P.costBound xs qCostB
      (by omega) hcostB_q
    obtain ⟨G3, he32, hsz3, _⟩ := blockSuffix_define_func G2 P.init xs qInit (by omega) hinit_q
    have he31 := blockSuffix_extends_trans he32 he21
    let s0 := P.evalInit G3.toOracle xs
    have hs0_le : s0 ≤ evalRelPV1 G3.toOracle P.solBound xs := Nat.min_le_right _ _
    obtain ⟨G4, he43, _, hdef4⟩ := blockSuffix_define_func G3 P.cost (consEnv s0 xs) qCost
      (by omega) (hcost_q G3.toOracle s0 hs0_le)
    have he41 := blockSuffix_extends_trans he43 he31
    have he42 := blockSuffix_extends_trans he43 he32
    have hsb4 := hloc_ext P.solBound xs he41 hdef1
    have hsb3 := hloc_ext P.solBound xs he31 hdef1
    have hcb4 := hloc_ext P.costBound xs he42 hdef2
    have hs0_eq : (evalRelPV1WithQueries P.solBound G3.toOracle xs).1 =
        (evalRelPV1WithQueries P.solBound G4.toOracle xs).1 := by rw [hsb4, ← hsb3]
    obtain ⟨G5, hV5, _⟩ := hcomp_valid G4 s0
      (by change s0 ≤ (evalRelPV1WithQueries P.solBound G4.toOracle xs).1; rw [← hs0_eq]; exact hs0_le)
      (by rw [hsb4]; intro q' hq'; exact (blockSuffix_answer_extends he41 (hdef1 q' hq')).2)
      (by rw [hcb4]; intro q' hq'; exact (blockSuffix_answer_extends he42 (hdef2 q' hq')).2) hdef4
    exact ⟨P.evalCost G5.toOracle xs s0, s0, G5, hV5, rfl⟩
  classical
  set vStar := Nat.find hnonempty
  obtain ⟨sStar, GStar, hValidStar, hCostStar⟩ := Nat.find_spec hnonempty
  have hMinStar : ∀ v s G, ValidState s G → P.evalCost G.toOracle xs s = v → vStar ≤ v :=
    fun v s G hV hE => Nat.find_min' hnonempty ⟨s, G, hV, hE⟩
  have hGStar_sz : GStar.size ≤ 2 * k := hValidStar.1
  obtain ⟨Gn1, he_n1, hsz_n1, hdef_n1⟩ := blockSuffix_define_func GStar P.next (consEnv sStar xs) qNext
    (by omega) (hnext_q GStar.toOracle sStar hValidStar.2.1)
  let sNext := P.evalNext Gn1.toOracle xs sStar
  have hsNext_le : sNext ≤ evalRelPV1 Gn1.toOracle P.solBound xs := Nat.min_le_right _ _
  obtain ⟨Gn2, he_n2, hsz_n2, hdef_n2⟩ := blockSuffix_define_func Gn1 P.cost (consEnv sNext xs) qCost
    (by omega) (hcost_q Gn1.toOracle sNext hsNext_le)
  have he_n20 := blockSuffix_extends_trans he_n2 he_n1
  have hsb_n2 := hloc_ext P.solBound xs he_n20 hValidStar.2.2.1
  have hsb_n1 := hloc_ext P.solBound xs he_n1 hValidStar.2.2.1
  have hcb_n2 := hloc_ext P.costBound xs he_n20 hValidStar.2.2.2.1
  have hcs_n2 := hloc_ext P.cost (consEnv sStar xs) he_n20 hValidStar.2.2.2.2
  have hcost_le_next : P.evalCost Gn2.toOracle xs sStar ≤ P.evalCost Gn2.toOracle xs sNext := by
    have hsn_eq : (evalRelPV1WithQueries P.solBound Gn1.toOracle xs).1 =
        (evalRelPV1WithQueries P.solBound Gn2.toOracle xs).1 := by rw [hsb_n2, ← hsb_n1]
    obtain ⟨Gc, hVc, _⟩ := hcomp_valid Gn2 sNext
      (by change sNext ≤ (evalRelPV1WithQueries P.solBound Gn2.toOracle xs).1
          rw [← hsn_eq]; exact hsNext_le)
      (by rw [hsb_n2]; intro q' hq'; exact (blockSuffix_answer_extends he_n20 (hValidStar.2.2.1 q' hq')).2)
      (by rw [hcb_n2]; intro q' hq'; exact (blockSuffix_answer_extends he_n20 (hValidStar.2.2.2.1 q' hq')).2)
      hdef_n2
    have hmin := hMinStar (P.evalCost Gc.toOracle xs sNext) sNext Gc hVc rfl
    have heq1 : P.evalCost Gn2.toOracle xs sStar = vStar := by
      change P.evalCost Gn2.toOracle xs sStar = Nat.find hnonempty
      rw [← hCostStar]; simp only [RelPV1PLSInstance.evalCost, evalRelPV1, hcs_n2, hcb_n2]
    omega
  obtain ⟨Gp1, he_p1, hsz_p1, hdef_p1⟩ := blockSuffix_define_func Gn2 P.proj (consEnv sStar xs) qProj
    (by omega) (hproj_q GStar.toOracle sStar hValidStar.2.1)
  let outVal := P.evalProj Gp1.toOracle xs sStar
  let zVal := fstNat (sndNat (sndNat outVal))
  obtain ⟨Gfin, he_fin, hdef_hz, hsz_fin⟩ := blockSuffix_define_query Gp1
    (by omega) (predQueryKey (fstNat zVal))
  have he_fin_n2 := blockSuffix_extends_trans he_fin he_p1
  have he_fin_star := blockSuffix_extends_trans he_fin_n2 he_n20
  have hsb_fin := hloc_ext P.solBound xs he_fin_star hValidStar.2.2.1
  have hcb_fin := hloc_ext P.costBound xs he_fin_star hValidStar.2.2.2.1
  have hcs_fin := hloc_ext P.cost (consEnv sStar xs) he_fin_star hValidStar.2.2.2.2
  have hnx_fin := hloc_ext P.next (consEnv sStar xs) (blockSuffix_extends_trans he_fin_n2 he_n2) hdef_n1
  have hcn_fin := hloc_ext P.cost (consEnv sNext xs) he_fin_n2 hdef_n2
  have hpr_fin := hloc_ext P.proj (consEnv sStar xs) he_fin hdef_p1
  refine ⟨sStar, Gfin, by omega, ⟨?_, ?_⟩, ?_⟩
  · change sStar ≤ (evalRelPV1WithQueries P.solBound Gfin.toOracle xs).1
    rw [hsb_fin]; exact hValidStar.2.1
  · have hnx_eq : P.evalNext Gfin.toOracle xs sStar = sNext := by
      simp only [sNext, RelPV1PLSInstance.evalNext, evalRelPV1, hnx_fin, hsb_fin, hsb_n1]
    rw [hnx_eq]
    have h1 : P.evalCost Gfin.toOracle xs sStar = P.evalCost Gn2.toOracle xs sStar := by
      simp only [RelPV1PLSInstance.evalCost, evalRelPV1, hcs_fin, hcb_fin, hcs_n2, hcb_n2]
    have h2 : P.evalCost Gfin.toOracle xs sNext = P.evalCost Gn2.toOracle xs sNext := by
      simp only [RelPV1PLSInstance.evalCost, evalRelPV1, hcn_fin, hcb_fin, hcb_n2]
    rw [h1, h2]; exact hcost_le_next
  · have hpeq : P.evalProj Gfin.toOracle xs sStar = outVal := by
      change (evalRelPV1WithQueries P.proj Gfin.toOracle (consEnv sStar xs)).1 =
        (evalRelPV1WithQueries P.proj Gp1.toOracle (consEnv sStar xs)).1
      rw [hpr_fin]
    rw [hpeq]; exact hdef_hz

/-- Oracle-free `RelPV1Func 1` constantly outputting `2 ^ k` via `k` doublings of `1`. -/
def relTwoPowFunc : Nat → RelPV1Func 1
  | 0 => .comp .s1 (fun _ => .zero 1)
  | k + 1 => .comp .s0 (fun _ => relTwoPowFunc k)

/-- `relTwoPowFunc k` evaluates to `2 ^ k` for every oracle `α` and input `xs`. -/
@[simp] theorem evalRelPV1_relTwoPowFunc (α : Oracle) :
    ∀ (k : Nat) (xs : Fin 1 → Nat), evalRelPV1 α (relTwoPowFunc k) xs = 2 ^ k
  | 0, xs => by simp [relTwoPowFunc, evalRelPV1_comp]
  | k + 1, xs => by
      simp only [relTwoPowFunc, evalRelPV1_comp, evalRelPV1_s0, evalRelPV1_relTwoPowFunc α k xs,
        Nat.pow_succ, Nat.mul_comm]

/-- `relLenPoly (relTwoPowFunc k)` has constant degree `0` and coefficient `k + 2`. -/
theorem relLenPoly_relTwoPowFunc :
    ∀ k : Nat, (relLenPoly (relTwoPowFunc k)).coeff = k + 2 ∧ (relLenPoly (relTwoPowFunc k)).deg = 0
  | 0 => by
      simp [relTwoPowFunc, relLenPoly, maxPolyFin, PolyBound.max, PolyBound.const,
        PolyBound.id, PolyBound.comp]
  | k + 1 => by
      obtain ⟨hc, hd⟩ := relLenPoly_relTwoPowFunc k
      simp only [relTwoPowFunc, relLenPoly, maxPolyFin, PolyBound.max, PolyBound.const, PolyBound.id,
        PolyBound.comp, hc, hd, Nat.pow_one, Nat.one_mul, Nat.max_def]
      split_ifs <;> exact ⟨by omega, by omega⟩

/-- `relQueryPoly (relTwoPowFunc k)` has constant degree `0` and coefficient `2 * k + 3`. -/
theorem relQueryPoly_relTwoPowFunc :
    ∀ k : Nat, (relQueryPoly (relTwoPowFunc k)).coeff = 2 * k + 3 ∧
      (relQueryPoly (relTwoPowFunc k)).deg = 0
  | 0 => by
      simp [relTwoPowFunc, relQueryPoly, sumPolyFin, maxPolyFin, PolyBound.add,
        PolyBound.const, PolyBound.comp]
  | k + 1 => by
      obtain ⟨hc, hd⟩ := relQueryPoly_relTwoPowFunc k
      simp only [relTwoPowFunc, relQueryPoly, sumPolyFin, PolyBound.add, PolyBound.const,
        PolyBound.comp, hc, hd, Nat.pow_zero, Nat.mul_one, Nat.mul_zero, Nat.max_def]
      split_ifs <;> exact ⟨by omega, by omega⟩

/-- Exact upper bound on `relQueryPoly (.comp g (relVec2 (relTwoPowFunc L) (.proj 0)))` evaluated
at `M` via the field formulas of `PolyBound.add` and `PolyBound.comp`. -/
theorem relQueryPoly_comp_twoPow_exact_le (g : RelPV1Func 2) (L M : Nat) :
    (relQueryPoly (.comp g (relVec2 (relTwoPowFunc L) (.proj 0)))).eval M ≤
      (2 * L + 5) * (M + 1) ^ (relQueryPoly g).deg +
      (relQueryPoly g).coeff * ((L + 3) * (M + 1)) ^ (relQueryPoly g).deg := by
  obtain ⟨hlc, hld⟩ := relLenPoly_relTwoPowFunc L
  obtain ⟨hqc, hqd⟩ := relQueryPoly_relTwoPowFunc L
  have hv0 : relVec2 (relTwoPowFunc L) (.proj 0) 0 = relTwoPowFunc L := rfl
  have hv1 : relVec2 (relTwoPowFunc L) (.proj 0) (Fin.succ 0) = .proj 0 := rfl
  dsimp only [relQueryPoly, sumPolyFin, maxPolyFin]
  rw [hv0, hv1]
  simp only [relLenPoly, relQueryPoly, hlc, hld, hqc, hqd, PolyBound.id, PolyBound.const,
    PolyBound.add, PolyBound.max, PolyBound.comp, PolyBound.eval, Nat.max_def]
  split_ifs <;> try omega
  all_goals
    simp only [Nat.one_mul]
    rw [show L + 2 + 1 = L + 3 by omega,
      show 2 * L + 3 + (0 + 1 + (0 + 1)) = 2 * L + 5 by omega,
      Nat.add_mul, Nat.mul_assoc, ← Nat.mul_pow]
    try exact le_rfl

/-- **`AT13_OP` Theorem 1 (`at13_thm1_t12_swphp_unprovable_hop`, `AT13_OP` p. 2 & §4):**
For EVERY oracle-free Parikh term `tTerm : RelPV1Term 1` with `3 ≤ t(c)` and EVERY clocked
`g : RelPV1Func 2`, there is NO syntactic `T¹₂(α)` proof of `sWPHP(g) ∨ HOP`! -/
theorem at13_thm1_t12_swphp_unprovable_hop (tTerm : RelPV1Term 1)
    (ht_pure : ∀ α β c, evalRelTerm α (fun _ => c) tTerm = evalRelTerm β (fun _ => c) tTerm)
    (ht_ge3 : ∀ c, 1 ≤ c → 3 ≤ evalRelTerm (fun _ => 0) (fun _ => c) tTerm)
    (g : RelPV1Func 2) :
    IsEmpty (T12AlphaProof 2 [] [at13SWPHPDisjHOPForm tTerm tTerm g]) := by
  refine ⟨fun π => ?_⟩
  obtain ⟨P, hP⟩ := at13_t12_witnessing_pls tTerm tTerm g π
  let tLenPoly : PolyBound := relLenPoly tTerm.toFunc
  let cLenPoly : PolyBound := ((PolyBound.const 40).mul PolyBound.id).add (PolyBound.const 1)
  let tCompLen : PolyBound := tLenPoly.comp cLenPoly
  let lFactorPoly : PolyBound := ((PolyBound.const 40).mul PolyBound.id).add (PolyBound.const 3)
  let tShiftPoly : PolyBound := tCompLen.add (PolyBound.const 1)
  let gArgPoly : PolyBound := lFactorPoly.mul tShiftPoly
  let gLinPart : PolyBound :=
    (((PolyBound.const 80).mul PolyBound.id).add (PolyBound.const 5)).mul
      ((⟨1, (relQueryPoly g).deg, Nat.le_refl 1⟩ : PolyBound).comp tCompLen)
  let dPoly : PolyBound :=
    (PolyBound.const 2).mul (gLinPart.add ((relQueryPoly g).comp gArgPoly))
  let xsPoly : PolyBound := (tCompLen.add tCompLen).max cLenPoly
  let kPoly : PolyBound := (at13PLSQuerySumPoly P).comp xsPoly
  let bigPoly : PolyBound := ((PolyBound.const 8).mul (dPoly.add kPoly)).add (PolyBound.const 16)
  obtain ⟨m, hm_ge, hm_lt⟩ := exists_poly_lt_two_pow bigPoly 4
  let s : Nat := (2 ^ m) ^ 5
  let n : Nat := s ^ 8
  let p : Nat := s ^ 4
  let q : Nat := s
  let L : Nat := 40 * m
  have hn_pow : n = 2 ^ L := by
    dsimp only [n, s, L]; rw [← pow_mul, ← pow_mul, show m * (5 * 8) = 40 * m by ring]
  have hbl_n : bitLen n = L + 1 := by rw [hn_pow]; exact bitLen_two_pow L
  have hcLen_ge : bitLen n ≤ cLenPoly.eval m := by
    have h1 := PolyBound.eval_mul (PolyBound.const 40) PolyBound.id m
    have h2 := PolyBound.le_eval_add ((PolyBound.const 40).mul PolyBound.id) (PolyBound.const 1) m
    have h3 : (PolyBound.const 40).eval m = 41 := PolyBound.eval_const 40 m
    have h4 : (PolyBound.const 1).eval m = 2 := PolyBound.eval_const 1 m
    have h5 : PolyBound.id.eval m = m + 1 := PolyBound.eval_id m
    rw [h3, h5] at h1
    dsimp only [cLenPoly, L] at *; omega
  let t : Nat := evalRelTerm (fun _ => 0) (fun _ => n) tTerm
  have hn1 : 1 ≤ n := by rw [hn_pow]; exact Nat.one_le_two_pow
  have ht3 : 3 ≤ t := ht_ge3 n hn1
  have hbl_t : bitLen t ≤ tCompLen.eval m := by
    have h1 := relPV1_poly_bitLen (fun _ => 0) tTerm.toFunc (fun _ => n)
    have hbl_e : maxBitLen (fun _ : Fin 1 => n) = bitLen n := by
      apply Nat.le_antisymm
      · apply maxBitLen_le; intro i; fin_cases i; exact Nat.le_refl _
      · exact bitLen_le_maxBitLen (fun _ : Fin 1 => n) 0
    rw [evalRelPV1_termToFunc] at h1
    rw [hbl_e] at h1
    exact Nat.le_trans h1 (Nat.le_trans (tLenPoly.eval_mono hcLen_ge)
      (PolyBound.le_eval_comp tLenPoly cLenPoly m))
  let d : Nat := dPoly.eval m
  let k : Nat := kPoly.eval m
  have h2m_le_s : 2 ^ m ≤ s := by
    dsimp only [s]; exact Nat.le_self_pow (by decide) _
  have hdk_lt : 8 * (d + k) + 16 < 2 ^ m := by
    have h1 := PolyBound.le_eval_add dPoly kPoly m
    have h2 := PolyBound.eval_mul (PolyBound.const 8) (dPoly.add kPoly) m
    have h3 := PolyBound.le_eval_add ((PolyBound.const 8).mul (dPoly.add kPoly))
      (PolyBound.const 16) m
    have hc8 : (PolyBound.const 8).eval m = 9 := PolyBound.eval_const 8 m
    have hc16 : (PolyBound.const 16).eval m = 17 := PolyBound.eval_const 16 m
    dsimp only [bigPoly, d, k] at hm_lt h1 h2 h3 ⊢
    nlinarith
  have hs_ok : max 2 (8 * d) ≤ s := by
    have h2m : 16 ≤ 2 ^ m := by
      have : 2 ^ 4 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm_ge
      omega
    omega
  let cFunc : RelPV1Func 1 := relTwoPowFunc L
  let f_fn : Fin t → RelPV1Func 1 := fun _ => .comp g (relVec2 cFunc (.proj 0))
  have hf_depth : ∀ u : Fin t, (relPV1ToFrameDT n (f_fn u) (fun _ => u.val)).depth ≤ d := by
    intro u
    have h1 := relPV1ToFrameDT_depth_le n (f_fn u) (fun _ => u.val)
    have hbl_u : maxBitLen (fun _ : Fin 1 => u.val) ≤ tCompLen.eval m := by
      apply maxBitLen_le; intro _
      exact Nat.le_trans (bitLen_mono (Nat.le_of_lt u.isLt)) hbl_t
    have hq_le := PolyBound.eval_mono (relQueryPoly (f_fn u)) hbl_u
    have hq_ex := relQueryPoly_comp_twoPow_exact_le g L (tCompLen.eval m)
    have hl_fac : L + 3 ≤ lFactorPoly.eval m := by
      have ha := PolyBound.eval_mul (PolyBound.const 40) PolyBound.id m
      have hb := PolyBound.le_eval_add ((PolyBound.const 40).mul PolyBound.id) (PolyBound.const 3) m
      have hc : (PolyBound.const 40).eval m = 41 := PolyBound.eval_const 40 m
      have hd : (PolyBound.const 3).eval m = 4 := PolyBound.eval_const 3 m
      have he : PolyBound.id.eval m = m + 1 := PolyBound.eval_id m
      rw [hc, he] at ha
      dsimp only [lFactorPoly, L] at *; omega
    have ht_sh : tCompLen.eval m + 1 ≤ tShiftPoly.eval m := by
      have ha := PolyBound.le_eval_add tCompLen (PolyBound.const 1) m
      have hc := PolyBound.eval_const 1 m
      dsimp only [tShiftPoly] at *; omega
    have hprod_le : (L + 3) * (tCompLen.eval m + 1) ≤ gArgPoly.eval m := by
      dsimp only [gArgPoly]; rw [PolyBound.eval_mul]; exact Nat.mul_le_mul hl_fac ht_sh
    have hg_cmp : (relQueryPoly g).coeff * ((L + 3) * (tCompLen.eval m + 1)) ^ (relQueryPoly g).deg ≤
        ((relQueryPoly g).comp gArgPoly).eval m := by
      have hm_le : ((L + 3) * (tCompLen.eval m + 1)) ^ (relQueryPoly g).deg ≤
          (gArgPoly.eval m + 1) ^ (relQueryPoly g).deg :=
        Nat.pow_le_pow_left (Nat.le_trans hprod_le (Nat.le_succ _)) (relQueryPoly g).deg
      have he1 : (relQueryPoly g).coeff * ((L + 3) * (tCompLen.eval m + 1)) ^ (relQueryPoly g).deg ≤
          (relQueryPoly g).eval (gArgPoly.eval m) :=
        Nat.mul_le_mul_left _ hm_le
      exact Nat.le_trans he1 (PolyBound.le_eval_comp (relQueryPoly g) gArgPoly m)
    have h80_le : 2 * L + 5 ≤ (((PolyBound.const 80).mul PolyBound.id).add (PolyBound.const 5)).eval m := by
      have ha := PolyBound.eval_mul (PolyBound.const 80) PolyBound.id m
      have hb := PolyBound.le_eval_add ((PolyBound.const 80).mul PolyBound.id) (PolyBound.const 5) m
      have hc : (PolyBound.const 80).eval m = 81 := PolyBound.eval_const 80 m
      have hd : (PolyBound.const 5).eval m = 6 := PolyBound.eval_const 5 m
      have he : PolyBound.id.eval m = m + 1 := PolyBound.eval_id m
      rw [hc, he] at ha
      dsimp only [L] at *; omega
    have hpow_le : (tCompLen.eval m + 1) ^ (relQueryPoly g).deg ≤
        ((⟨1, (relQueryPoly g).deg, Nat.le_refl 1⟩ : PolyBound).comp tCompLen).eval m := by
      have hev : (⟨1, (relQueryPoly g).deg, Nat.le_refl 1⟩ : PolyBound).eval (tCompLen.eval m) =
          (tCompLen.eval m + 1) ^ (relQueryPoly g).deg := by
        simp [PolyBound.eval]
      rw [← hev]
      exact PolyBound.le_eval_comp (⟨1, (relQueryPoly g).deg, Nat.le_refl 1⟩ : PolyBound) tCompLen m
    have hlin_le : (2 * L + 5) * (tCompLen.eval m + 1) ^ (relQueryPoly g).deg ≤ gLinPart.eval m := by
      dsimp only [gLinPart]; rw [PolyBound.eval_mul]; exact Nat.mul_le_mul h80_le hpow_le
    have hsum_le := Nat.le_trans (Nat.add_le_add hlin_le hg_cmp)
      (PolyBound.le_eval_add gLinPart ((relQueryPoly g).comp gArgPoly) m)
    have h2_le : 2 * ((relQueryPoly (f_fn u)).eval (maxBitLen (fun _ : Fin 1 => u.val))) ≤ d := by
      have hsub := Nat.le_trans hq_le (Nat.le_trans hq_ex hsum_le)
      have hm2 : (2 : Nat) ≤ (PolyBound.const 2).eval m := by simp [PolyBound.eval_const]
      dsimp only [d, dPoly]; rw [PolyBound.eval_mul]; exact Nat.mul_le_mul hm2 hsub
    exact Nat.le_trans h1 h2_le
  obtain ⟨ρ, v, hv_lt, havoid⟩ := at13_lem2_avoiding_pair_exists ht3 hs_ok f_fn hf_depth
  have hxs_bl : maxBitLen (relVec2 v n) ≤ xsPoly.eval m := by
    apply Nat.le_trans (at13MaxBitLen_relVec2 v n)
    have hv_t2 : v < t * t := hv_lt
    have hbl_v : bitLen v ≤ (tCompLen.add tCompLen).eval m := by
      have h1 : bitLen v ≤ bitLen (t * t) := bitLen_mono (Nat.le_of_lt hv_t2)
      have h2 := at13_bitLen_mul_le t t
      have h3 := PolyBound.le_eval_add tCompLen tCompLen m
      omega
    have hbl_max : max (bitLen v) (bitLen n) ≤
        max ((tCompLen.add tCompLen).eval m) (cLenPoly.eval m) := max_le_max hbl_v hcLen_ge
    have hmx := max_le_max (PolyBound.le_eval_max_left (tCompLen.add tCompLen) cLenPoly m)
      (PolyBound.le_eval_max_right (tCompLen.add tCompLen) cLenPoly m)
    dsimp only [xsPoly]; omega
  have hk_ge : (at13PLSQuerySumPoly P).eval (maxBitLen (relVec2 v n)) ≤ k :=
    Nat.le_trans ((at13PLSQuerySumPoly P).eval_mono hxs_bl)
      (PolyBound.le_eval_comp (at13PLSQuerySumPoly P) xsPoly m)
  have hq_bud : 8 * k + 2 ≤ q := by change 8 * k + 2 ≤ s; omega
  obtain ⟨sStar, Gfin, hG_lt, hopt, hdef_z⟩ :=
    at13_block_pls_local_opt ρ P (relVec2 v n) k hk_ge hq_bud
  have hno_g : ∀ u < t, evalRelPV1 Gfin.toOracle g (relVec2 n u) ≠ v := fun u hu => by
    have hfn_eq : evalRelPV1 Gfin.toOracle (f_fn ⟨u, hu⟩) (fun _ => u) =
        evalRelPV1 Gfin.toOracle g (relVec2 n u) := by
      simp only [f_fn, evalRelPV1_comp]
      congr 1; funext j; fin_cases j
      · simp [cFunc, hn_pow]
      · simp
    rw [← hfn_eq]
    exact havoid ⟨u, hu⟩ Gfin.toTotalOrder Gfin.toTotalOrder_compatible
  have ht_eq : evalRelTerm Gfin.toOracle (fun _ => n) tTerm = t := ht_pure _ _ _
  have hsat := hP Gfin.toOracle n v (by rw [ht_eq]; exact hv_lt)
    (fun u hu => hno_g u (ht_eq ▸ hu)) sStar hopt
  set z := fstNat (sndNat (sndNat (P.evalProj Gfin.toOracle (relVec2 v n) sStar)))
  have hmin : fstNat z < n → Gfin.toTotalOrder.elems.head? ≠ some (fstNat z) := fun hzn => by
    have hz_fe : fstNat z ∈ Gfin.fixedElems := by
      simp only [BlockQueryDef] at hdef_z
      have hm1 : predQueryKey (fstNat z) % 4 = 1 := by simp [predQueryKey]
      have hd1 : predQueryKey (fstNat z) / 4 = fstNat z := by simp [predQueryKey]; omega
      rw [hm1, hd1] at hdef_z
      exact (hdef_z hzn).1
    exact Gfin.head_ne_of_mem_fixedElems hG_lt hz_fe
  exact relSat_hopBodySwapped_false_of_stdTwoOracle Gfin.toTotalOrder hn1 z hmin hsat

/-! ## Section 3: Propositional `§5(i)` Narrow Resolution Width Lower Bound (`AT13_OP` p. 14) -/

/-- Propositional variable count `N L = 2^L · 2^L + 2^L · L` encoding binary `(≺, h)` two-oracles
on `[2^L]` (`x ≼ y` and bit `b < L` of `h(x)`). -/
def N (L : Nat) : Nat := 2 ^ L * 2 ^ L + 2 ^ L * L

/-- Ordering variable `(x ≼ y)` inside `Fin (N L)`. -/
def ordLeqVar (L : Nat) (x y : Fin (2 ^ L)) : Fin (N L) :=
  ⟨x.val * 2 ^ L + y.val, by
    have hx := x.isLt; have hy := y.isLt
    have h1 : x.val * 2 ^ L + y.val < (x.val + 1) * 2 ^ L := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (x.val + 1) * 2 ^ L ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul_right _ hx
    dsimp only [N]; omega⟩

/-- Predecessor bit variable `(testBit (h(x)) b)` inside `Fin (N L)`. -/
def predBitVar (L : Nat) (x : Fin (2 ^ L)) (b : Fin L) : Fin (N L) :=
  ⟨2 ^ L * 2 ^ L + (x.val * L + b.val), by
    have hx := x.isLt; have hb := b.isLt
    have h1 : x.val * L + b.val < (x.val + 1) * L := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (x.val + 1) * L ≤ 2 ^ L * L := Nat.mul_le_mul_right _ hx
    dsimp only [N]; omega⟩

/-- Predecessor under `stdTwoOracle n ord` always stays strictly below `n` when `x < n`. -/
theorem stdTwoOracle_pred_lt_self {n : Nat} (ord : TotalOrderList n) {x : Nat} (hx : x < n) :
    (stdTwoOracle n ord).pred x < n := by
  by_cases hhd : ord.elems.head? = some x
  · cases ho : ord.elems with
    | nil => rw [ho] at hhd; cases hhd
    | cons a as =>
        simp only [ho, List.head?_cons, Option.some.injEq] at hhd
        have hpos : listPos? x ord.elems = some 0 := by simp [ho, hhd, listPos?]
        have hpred : (stdTwoOracle n ord).pred x = x := by
          simp [stdTwoOracle, TotalOrderList.pred?, TotalOrderList.rank?, hpos]
        rwa [hpred]
  · exact (stdTwoOracle_pred_of_ne_head ord hx hhd).1

/-- Canonical `Assignment (N L)` induced by `ord : TotalOrderList (2 ^ L)`. -/
def twoOracleAssignment (L : Nat) (ord : TotalOrderList (2 ^ L)) : Assignment (N L) := fun v =>
  if _ : v.val < 2 ^ L * 2 ^ L then
    (stdTwoOracle (2 ^ L) ord).leq (v.val / 2 ^ L) (v.val % 2 ^ L)
  else
    let off := v.val - 2 ^ L * 2 ^ L
    Nat.testBit ((stdTwoOracle (2 ^ L) ord).pred (off / L)) (off % L)

/-- Evaluating `twoOracleAssignment L ord` on `ordLeqVar L x y`. -/
@[simp] theorem twoOracleAssignment_ordLeqVar (L : Nat) (ord : TotalOrderList (2 ^ L))
    (x y : Fin (2 ^ L)) :
    twoOracleAssignment L ord (ordLeqVar L x y) =
      (stdTwoOracle (2 ^ L) ord).leq x.val y.val := by
  have hx := x.isLt; have hy := y.isLt
  have hlt : x.val * 2 ^ L + y.val < 2 ^ L * 2 ^ L := by
    have h1 : x.val * 2 ^ L + y.val < (x.val + 1) * 2 ^ L := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hx)
  have h2p : 0 < 2 ^ L := Nat.pow_pos (by decide)
  have hdiv : (x.val * 2 ^ L + y.val) / 2 ^ L = x.val := by
    rw [Nat.mul_comm, Nat.mul_add_div h2p, Nat.div_eq_of_lt hy, Nat.add_zero]
  have hmod : (x.val * 2 ^ L + y.val) % 2 ^ L = y.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  simp only [twoOracleAssignment, ordLeqVar, hlt, ↓reduceDIte, hdiv, hmod]

/-- Evaluating `twoOracleAssignment L ord` on `predBitVar L x b`. -/
@[simp] theorem twoOracleAssignment_predBitVar (L : Nat) (ord : TotalOrderList (2 ^ L))
    (x : Fin (2 ^ L)) (b : Fin L) :
    twoOracleAssignment L ord (predBitVar L x b) =
      Nat.testBit ((stdTwoOracle (2 ^ L) ord).pred x.val) b.val := by
  have hx := x.isLt; have hb := b.isLt
  have hge : ¬ (2 ^ L * 2 ^ L + (x.val * L + b.val) < 2 ^ L * 2 ^ L) := by omega
  have hsub : 2 ^ L * 2 ^ L + (x.val * L + b.val) - 2 ^ L * 2 ^ L = x.val * L + b.val := by omega
  have hL : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le b.val) hb
  have hdiv : (x.val * L + b.val) / L = x.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hL, Nat.div_eq_of_lt hb, Nat.add_zero]
  have hmod : (x.val * L + b.val) % L = b.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  simp only [twoOracleAssignment, predBitVar, hge, ↓reduceDIte, hsub, hdiv, hmod]

/-- Map a propositional variable `v : Fin (N L)` to its canonical oracle query key (`% 4 = 0` or `1`). -/
def queryOfVar (L : Nat) (v : Fin (N L)) : Nat :=
  if v.val < 2 ^ L * 2 ^ L then
    leqQueryKey (v.val / 2 ^ L) (v.val % 2 ^ L)
  else
    predQueryKey ((v.val - 2 ^ L * 2 ^ L) / L)

/-- If `G₁` and `G₂ : BlockSuffixState ρ` agree on `queryOfVar L v`, then
`twoOracleAssignment L G₁.toTotalOrder v = twoOracleAssignment L G₂.toTotalOrder v`. -/
theorem twoOracleAssignment_eq_of_oracle_eq {L p q : Nat} {ρ : OrderRestr (2 ^ L) p q}
    (G₁ G₂ : BlockSuffixState ρ) (v : Fin (N L))
    (hor : G₁.toOracle (queryOfVar L v) = G₂.toOracle (queryOfVar L v)) :
    twoOracleAssignment L G₁.toTotalOrder v = twoOracleAssignment L G₂.toTotalOrder v := by
  by_cases hlt : v.val < 2 ^ L * 2 ^ L
  · simp only [queryOfVar, hlt, ↓reduceIte, BlockSuffixState.toOracle, encodeTwoOracle_leq] at hor
    simp only [twoOracleAssignment, hlt, ↓reduceDIte]
    cases h1 : (stdTwoOracle (2 ^ L) G₁.toTotalOrder).leq (v.val / 2 ^ L) (v.val % 2 ^ L) <;>
      cases h2 : (stdTwoOracle (2 ^ L) G₂.toTotalOrder).leq (v.val / 2 ^ L) (v.val % 2 ^ L)
    · rfl
    · simp [h1, h2] at hor
    · simp [h1, h2] at hor
    · rfl
  · simp only [queryOfVar, hlt, ↓reduceIte, BlockSuffixState.toOracle, encodeTwoOracle_pred] at hor
    simp only [twoOracleAssignment, hlt, ↓reduceDIte, hor]

/-- Evaluating an appended clause `c₁ ++ c₂` is the Boolean OR of `c₁.eval a` and `c₂.eval a`. -/
theorem clause_eval_append {n : Nat} (c₁ c₂ : Clause n) (a : Assignment n) :
    Clause.eval (c₁ ++ c₂) a = (Clause.eval c₁ a || Clause.eval c₂ a) := by
  simp [Clause.eval, List.any_append]

/-- A clause evaluates to `false` iff every member literal evaluates to `false`. -/
theorem clause_eval_eq_false_iff {n : Nat} (c : Clause n) (a : Assignment n) :
    Clause.eval c a = false ↔ ∀ l ∈ c, l.eval a = false := by
  simp [Clause.eval, List.any_eq_false]

/-- Disjunction clause falsified iff every bit of `predBitVar L x b` equals `y.testBit b`. -/
def bitsNeqClause (L : Nat) (x y : Fin (2 ^ L)) : Clause (N L) :=
  (List.finRange L).map fun b => ⟨predBitVar L x b, !y.val.testBit b.val⟩

/-- `Clause.eval (bitsNeqClause L x y) (twoOracleAssignment L ord) = false` iff
`(stdTwoOracle (2 ^ L) ord).pred x.val = y.val`. -/
theorem bitsNeqClause_eval_false_iff (L : Nat) (ord : TotalOrderList (2 ^ L)) (x y : Fin (2 ^ L)) :
    Clause.eval (bitsNeqClause L x y) (twoOracleAssignment L ord) = false ↔
      (stdTwoOracle (2 ^ L) ord).pred x.val = y.val := by
  have hlt_p := stdTwoOracle_pred_lt_self ord x.isLt
  have hy_lt := y.isLt
  have hall_f : Clause.eval (bitsNeqClause L x y) (twoOracleAssignment L ord) = false ↔
      ∀ b : Fin L, ((stdTwoOracle (2 ^ L) ord).pred x.val).testBit b.val = y.val.testBit b.val := by
    have hgen : ∀ bs : List (Fin L),
        Clause.eval (bs.map fun b => (⟨predBitVar L x b, !y.val.testBit b.val⟩ : Lit (N L)))
          (twoOracleAssignment L ord) = false ↔
        ∀ b ∈ bs, ((stdTwoOracle (2 ^ L) ord).pred x.val).testBit b.val = y.val.testBit b.val := by
      intro bs; induction bs with
      | nil => simp [Clause.eval]
      | cons b bs ih =>
          simp only [List.map_cons, Clause.eval_cons, Bool.or_eq_false_iff, Lit.eval,
            twoOracleAssignment_predBitVar]
          constructor
          · rintro ⟨hb, hrest⟩ b' hb'
            rcases List.mem_cons.mp hb' with hbb | hb2
            · subst hbb
              cases hyb : y.val.testBit b'.val <;>
                cases hpb : ((stdTwoOracle (2 ^ L) ord).pred x.val).testBit b'.val <;>
                simp_all
            · exact (ih.mp hrest) b' hb2
          · intro h
            have hb := h b List.mem_cons_self
            refine ⟨?_, ih.mpr fun b' hb' => h b' (List.mem_cons_of_mem b hb')⟩
            rw [hb]; cases y.val.testBit b.val <;> rfl
    simpa [bitsNeqClause] using hgen (List.finRange L)
  rw [hall_f]
  constructor
  · intro hbits
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases hb : b < L
    · exact hbits ⟨b, hb⟩
    · rw [Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hlt_p (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hy_lt (Nat.pow_le_pow_right (by decide) (by omega)))]
  · intro heq b; rw [heq]

/-- Binary `O(L)`-width propositional CNF encoding `HOP` on `[2^L]`: total order axioms plus
strict predecessor and immediacy axioms (`predBitVar`). -/
def hopBinaryCNF (L : Nat) : CNF (N L) :=
  let verts := List.finRange (2 ^ L)
  let refl := verts.map fun x => ([⟨ordLeqVar L x x, true⟩] : Clause (N L))
  let anti := verts.flatMap fun x => verts.flatMap fun y =>
    if x = y then [] else [[⟨ordLeqVar L x y, false⟩, ⟨ordLeqVar L y x, false⟩]]
  let trans := verts.flatMap fun x => verts.flatMap fun y => verts.map fun w =>
    ([⟨ordLeqVar L x y, false⟩, ⟨ordLeqVar L y w, false⟩, ⟨ordLeqVar L x w, true⟩] : Clause (N L))
  let tot := verts.flatMap fun x => verts.map fun y =>
    ([⟨ordLeqVar L x y, true⟩, ⟨ordLeqVar L y x, true⟩] : Clause (N L))
  let predLt := verts.flatMap fun x => verts.map fun y =>
    if x = y then bitsNeqClause L x y
    else bitsNeqClause L x y ++ [⟨ordLeqVar L x y, false⟩]
  let predImm := verts.flatMap fun x => verts.flatMap fun y => verts.flatMap fun z =>
    if y ≠ x ∧ z ≠ y ∧ z ≠ x then
      [bitsNeqClause L x y ++ [⟨ordLeqVar L y z, false⟩, ⟨ordLeqVar L z x, false⟩]]
    else []
  refl ++ anti ++ trans ++ tot ++ predLt ++ predImm

/-- Whenever `1 ≤ L`, any clause `C ∈ hopBinaryCNF L` falsified by `twoOracleAssignment L ord`
contains a literal `predBitVar L x ⟨0, hL⟩` whose vertex `x` is the global `≺`-minimum `ord.elems.head?`. -/
theorem hopBinaryCNF_eval_false_implies_head {L : Nat} (hL : 1 ≤ L)
    (ord : TotalOrderList (2 ^ L)) {C : Clause (N L)} (hC : C ∈ hopBinaryCNF L)
    (hfl : Clause.eval C (twoOracleAssignment L ord) = false) :
    ∃ (x : Fin (2 ^ L)) (s : Bool),
      ⟨predBitVar L x ⟨0, hL⟩, s⟩ ∈ C ∧ ord.elems.head? = some x.val := by
  have htot := stdTwoOracle_isTotalOrderOn ord
  dsimp only [hopBinaryCNF] at hC
  simp only [List.mem_append] at hC
  rcases hC with ((((hrefl | hanti) | htrans) | htotC) | hplt) | hpimm
  · exfalso
    rcases List.mem_map.mp hrefl with ⟨x, _, rfl⟩
    have ht := htot.1.1 x.val x.isLt
    simp [Clause.eval, Lit.eval, ht] at hfl
  · exfalso
    rcases List.mem_flatMap.mp hanti with ⟨x, _, hy⟩
    rcases List.mem_flatMap.mp hy with ⟨y, _, hcl⟩
    split_ifs at hcl with heq
    · cases hcl
    · rw [List.mem_singleton] at hcl; subst hcl
      simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Bool.or_eq_false_iff,
        Lit.eval, twoOracleAssignment_ordLeqVar] at hfl
      have h1 : (stdTwoOracle (2 ^ L) ord).leq x.val y.val = true := by
        cases h : (stdTwoOracle (2 ^ L) ord).leq x.val y.val <;> simp [h] at hfl; rfl
      have h2 : (stdTwoOracle (2 ^ L) ord).leq y.val x.val = true := by
        cases h : (stdTwoOracle (2 ^ L) ord).leq y.val x.val <;> simp [h] at hfl; rfl
      exact heq (Fin.ext (htot.1.2.1 x.val x.isLt y.val y.isLt h1 h2))
  · exfalso
    rcases List.mem_flatMap.mp htrans with ⟨x, _, hy⟩
    rcases List.mem_flatMap.mp hy with ⟨y, _, hw⟩
    rcases List.mem_map.mp hw with ⟨w, _, rfl⟩
    simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Bool.or_eq_false_iff,
      Lit.eval, twoOracleAssignment_ordLeqVar] at hfl
    have h1 : (stdTwoOracle (2 ^ L) ord).leq x.val y.val = true := by
      cases h : (stdTwoOracle (2 ^ L) ord).leq x.val y.val <;> simp [h] at hfl; rfl
    have h2 : (stdTwoOracle (2 ^ L) ord).leq y.val w.val = true := by
      cases h : (stdTwoOracle (2 ^ L) ord).leq y.val w.val <;> simp [h] at hfl; rfl
    have h3 := htot.1.2.2 x.val x.isLt y.val y.isLt w.val w.isLt h1 h2
    simp [h3] at hfl
  · exfalso
    rcases List.mem_flatMap.mp htotC with ⟨x, _, hy⟩
    rcases List.mem_map.mp hy with ⟨y, _, rfl⟩
    simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Bool.or_eq_false_iff,
      Lit.eval, twoOracleAssignment_ordLeqVar] at hfl
    rcases htot.2 x.val x.isLt y.val y.isLt with h1 | h2
    · simp [h1] at hfl
    · simp [h2] at hfl
  · rcases List.mem_flatMap.mp hplt with ⟨x, _, hy⟩
    rcases List.mem_map.mp hy with ⟨y, _, rfl⟩
    have hmem0 : ⟨predBitVar L x ⟨0, hL⟩, !y.val.testBit 0⟩ ∈ bitsNeqClause L x y :=
      List.mem_map.mpr ⟨⟨0, hL⟩, List.mem_finRange _, rfl⟩
    by_cases hhead : ord.elems.head? = some x.val
    · split_ifs
      · exact ⟨x, !y.val.testBit 0, hmem0, hhead⟩
      · exact ⟨x, !y.val.testBit 0, List.mem_append_left _ hmem0, hhead⟩
    · exfalso
      obtain ⟨_, ⟨hle, hne⟩, _⟩ := stdTwoOracle_pred_of_ne_head ord x.isLt hhead
      split_ifs at hfl with heq
      · have hp := (bitsNeqClause_eval_false_iff L ord x y).mp hfl
        exact hne (by rw [hp, heq])
      · rw [clause_eval_append, Bool.or_eq_false_iff] at hfl
        have hp := (bitsNeqClause_eval_false_iff L ord x y).mp hfl.1
        have hleq_t : (stdTwoOracle (2 ^ L) ord).leq x.val ((stdTwoOracle (2 ^ L) ord).pred x.val) =
            true := by
          have h := hfl.2
          simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Lit.eval,
            twoOracleAssignment_ordLeqVar] at h
          rw [← hp] at h
          cases hh : (stdTwoOracle (2 ^ L) ord).leq x.val ((stdTwoOracle (2 ^ L) ord).pred x.val) <;>
            simp [hh] at h ⊢
        have hsub := htot.1.2.1 _ (stdTwoOracle_pred_lt_self ord x.isLt) _ x.isLt hle hleq_t
        exact hne hsub
  · rcases List.mem_flatMap.mp hpimm with ⟨x, _, hy⟩
    rcases List.mem_flatMap.mp hy with ⟨y, _, hz⟩
    rcases List.mem_flatMap.mp hz with ⟨z, _, hcl⟩
    split_ifs at hcl with hne
    · rw [List.mem_singleton] at hcl; subst hcl
      have hmem0 : ⟨predBitVar L x ⟨0, hL⟩, !y.val.testBit 0⟩ ∈ bitsNeqClause L x y :=
        List.mem_map.mpr ⟨⟨0, hL⟩, List.mem_finRange _, rfl⟩
      by_cases hhead : ord.elems.head? = some x.val
      · exact ⟨x, !y.val.testBit 0, List.mem_append_left _ hmem0, hhead⟩
      · exfalso
        obtain ⟨_, _, himm⟩ := stdTwoOracle_pred_of_ne_head ord x.isLt hhead
        rw [clause_eval_append, Bool.or_eq_false_iff] at hfl
        have hp := (bitsNeqClause_eval_false_iff L ord x y).mp hfl.1
        have h2 := hfl.2
        simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Bool.or_eq_false_iff,
          Lit.eval, twoOracleAssignment_ordLeqVar] at h2
        have hleq1 : (stdTwoOracle (2 ^ L) ord).leq y.val z.val = true := by
          cases h : (stdTwoOracle (2 ^ L) ord).leq y.val z.val <;> simp [h] at h2; rfl
        have hleq2 : (stdTwoOracle (2 ^ L) ord).leq z.val x.val = true := by
          cases h : (stdTwoOracle (2 ^ L) ord).leq z.val x.val <;> simp [h] at h2; rfl
        rw [← hp] at hleq1
        exact himm z.val z.isLt ⟨⟨hleq1, by rw [hp]; exact Fin.val_ne_of_ne hne.2.1.symm⟩,
          ⟨hleq2, Fin.val_ne_of_ne hne.2.2⟩⟩
    · cases hcl

/-- Binary decision tree branching on the first `j` predecessor bits of `q`, invoking `k z` on
the decoded `j`-bit value `z < 2 ^ j`. -/
def predBitsToBoolDT (L : Nat) (q : Fin (2 ^ L)) (k : Nat → BoolDT (N L)) :
    ∀ (j : Nat), j ≤ L → Nat → BoolDT (N L)
  | 0, _, acc => k acc
  | j + 1, hj, acc =>
      .branch (predBitVar L q ⟨j, hj⟩)
        (predBitsToBoolDT L q k j (Nat.le_of_succ_le hj) acc)
        (predBitsToBoolDT L q k j (Nat.le_of_succ_le hj) (acc + 2 ^ j))

/-- Evaluating `predBitsToBoolDT L q k j hj acc` on `twoOracleAssignment L ord` recovers
`(k (acc + pred q % 2 ^ j)).eval`. -/
theorem predBitsToBoolDT_eval (L : Nat) (ord : TotalOrderList (2 ^ L))
    (q : Fin (2 ^ L)) (k : Nat → BoolDT (N L)) :
    ∀ (j : Nat) (hj : j ≤ L) (acc : Nat),
      (predBitsToBoolDT L q k j hj acc).eval (twoOracleAssignment L ord) =
      (k (acc + ((stdTwoOracle (2 ^ L) ord).pred q.val) % 2 ^ j)).eval
        (twoOracleAssignment L ord)
  | 0, _, acc => by simp [predBitsToBoolDT, Nat.mod_one]
  | j + 1, hj, acc => by
      have ih0 := predBitsToBoolDT_eval L ord q k j (Nat.le_of_succ_le hj) acc
      have ih1 := predBitsToBoolDT_eval L ord q k j (Nat.le_of_succ_le hj) (acc + 2 ^ j)
      simp only [predBitsToBoolDT, ValueDT.eval, twoOracleAssignment_predBitVar]
      set pv := (stdTwoOracle (2 ^ L) ord).pred q.val
      have hmod : pv % 2 ^ (j + 1) = pv % 2 ^ j + 2 ^ j * ((pv / 2 ^ j) % 2) :=
        @Nat.mod_pow_succ pv 2 j
      have htb : pv.testBit j = decide ((pv / 2 ^ j) % 2 = 1) := by
        conv_lhs => rw [← Nat.zero_add j, ← Nat.testBit_div_two_pow, Nat.testBit_zero]
      have hdiv2 : (pv / 2 ^ j) % 2 = 0 ∨ (pv / 2 ^ j) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      rcases hdiv2 with h0 | h1
      · have htf : pv.testBit j = false := by simp [htb, h0]
        simp only [htf, Bool.false_eq_true, ↓reduceIte, ih0, hmod, h0, Nat.mul_zero, Nat.add_zero]
      · have htt : pv.testBit j = true := by simp [htb, h1]
        simp only [htt, ↓reduceIte, ih1, hmod, h1, Nat.mul_one]
        congr 2; omega

/-- Sequential `BoolDT` locating the chain slot `i ≤ π.chains.length` for `q` by comparing `q ≼ C.head`. -/
def chainSlotToBoolDT (L : Nat) (q : Fin (2 ^ L)) (k : Nat → BoolDT (N L)) :
    List (List Nat) → Nat → BoolDT (N L)
  | [], idx => k idx
  | C :: cs, idx =>
      match C with
      | [] => chainSlotToBoolDT L q k cs (idx + 1)
      | c₀ :: _ =>
          if hlt : c₀ < 2 ^ L then
            .branch (ordLeqVar L q ⟨c₀, hlt⟩)
              (chainSlotToBoolDT L q k cs (idx + 1))
              (k idx)
          else chainSlotToBoolDT L q k cs (idx + 1)

/-- Compile a `FrameDT (2 ^ L)` into a Boolean decision tree over `N L` variables testing whether the
reached leaf output equals `target`. -/
def frameDTToBoolDT (L target : Nat) : FrameDT (2 ^ L) → BoolDT (N L)
  | .leaf _ out => .leaf (decide (out = target))
  | .orderQuery π q ch =>
      if hq : q < 2 ^ L then
        chainSlotToBoolDT L ⟨q, hq⟩
          (fun i => if hi : i < π.numChains + 1 then frameDTToBoolDT L target (ch ⟨i, hi⟩)
            else .leaf false)
          π.chains 0
      else .leaf false
  | .predQuery π q onNew onExtra =>
      if hq : q < 2 ^ L then
        predBitsToBoolDT L ⟨q, hq⟩
          (fun z =>
            if hz : z < 2 ^ L then
              if z ∈ π.elems then frameDTToBoolDT L target onExtra
              else frameDTToBoolDT L target (onNew ⟨z, hz⟩)
            else .leaf false)
          L (Nat.le_refl L) 0
      else .leaf false

/-- Helper: if `π.CompatibleOrder ord` and `q ∉ π.elems`, `chainSlotToBoolDT` evaluates to `k iStar`
at the unique slot `iStar` for which `(π.insertSingleton q ... iStar).CompatibleOrder ord`. -/
theorem chainSlotToBoolDT_eval_unique (L : Nat) (ord : TotalOrderList (2 ^ L))
    (π : Frame (2 ^ L)) (q : Fin (2 ^ L)) (hnq : q.val ∉ π.elems)
    (hπ : π.CompatibleOrder ord) (k : Nat → BoolDT (N L)) :
    ∃! i : Fin (π.numChains + 1),
      (π.insertSingleton q.val q.isLt hnq i.val).CompatibleOrder ord ∧
      (chainSlotToBoolDT L q k π.chains 0).eval (twoOracleAssignment L ord) =
        (k i.val).eval (twoOracleAssignment L ord) := by
  obtain ⟨iStar, hiStar, huniq⟩ := sublist_insert_unique_slot π q.val q.isLt hnq ord hπ
  have hwalk : ∀ (pref suf : List (List Nat)),
      π.chains = pref ++ suf →
      pref.length ≤ iStar.val →
      (∀ C ∈ pref, ∀ c₀ ∈ C, (stdTwoOracle (2 ^ L) ord).leq q.val c₀ = false) →
      (chainSlotToBoolDT L q k suf pref.length).eval (twoOracleAssignment L ord) =
        (k iStar.val).eval (twoOracleAssignment L ord) := by
    intro pref suf; induction suf generalizing pref with
    | nil =>
        intro hch hle _
        have hlen : pref.length = π.chains.length := by rw [hch]; simp
        have heq : pref.length = iStar.val := by
          have := iStar.isLt; change iStar.val < π.chains.length + 1 at this; omega
        simp [chainSlotToBoolDT, heq]
    | cons C cs ih =>
        intro hch hle hpref
        have hC_mem : C ∈ π.chains := by rw [hch]; simp
        have hC_ne := π.nonempty_chains C hC_mem
        cases hC : C with
        | nil => exact absurd hC hC_ne
        | cons c₀ cs₀ =>
            have hc₀_in : c₀ ∈ π.elems := List.mem_flatten.mpr ⟨C, hC_mem, by rw [hC]; simp⟩
            have hc₀_lt : c₀ < 2 ^ L := π.inRange c₀ hc₀_in
            simp only [chainSlotToBoolDT, hc₀_lt, ↓reduceDIte, ValueDT.eval,
              twoOracleAssignment_ordLeqVar]
            by_cases heq_idx : pref.length = iStar.val
            · have hq_before : (stdTwoOracle (2 ^ L) ord).leq q.val c₀ = true := by
                have htake : π.chains.take iStar.val = pref := by
                  rw [hch, ← heq_idx]; simp
                have hdrop : π.chains.drop iStar.val = (c₀ :: cs₀) :: cs := by
                  rw [hch, ← heq_idx]; simp [hC]
                have hsub_qc : [q.val, c₀].Sublist (π.insertSingleton q.val q.isLt hnq iStar.val).elems := by
                  change [q.val, c₀].Sublist (π.chains.take iStar.val ++ [[q.val]] ++
                    π.chains.drop iStar.val).flatten
                  rw [htake, hdrop, List.flatten_append, List.flatten_append, List.flatten_cons,
                    List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
                  exact List.Sublist.append (List.nil_sublist _)
                    (List.Sublist.cons_cons q.val (List.Sublist.cons_cons c₀ (List.nil_sublist _)))
                obtain ⟨rq, hrq⟩ := (listPos?_isSome_iff ord.elems q.val).mpr (ord.complete q.val q.isLt)
                obtain ⟨rc, hrc⟩ := (listPos?_isSome_iff ord.elems c₀).mpr (ord.complete c₀ hc₀_lt)
                have hlt := sublist_two_pos_lt ord.nodup (List.Sublist.trans hsub_qc hiStar.1) hrq hrc
                simp [stdTwoOracle, TotalOrderList.rank?, hrq, hrc, Nat.le_of_lt hlt]
              simp only [hq_before, ↓reduceIte, heq_idx]
            · have hlt_i : pref.length < iStar.val := by omega
              have hc₀_before : (stdTwoOracle (2 ^ L) ord).leq q.val c₀ = false := by
                have hc₀_take : c₀ ∈ (π.chains.take iStar.val).flatten := by
                  have : C ∈ π.chains.take iStar.val := by
                    rw [hch, List.take_append, List.take_of_length_le (by omega)]
                    exact List.mem_append_right _ (by
                      have hsplit : (C :: cs).take (iStar.val - pref.length) =
                          C :: cs.take (iStar.val - pref.length - 1) := by
                        obtain ⟨m', hm'⟩ : ∃ m', iStar.val - pref.length = m' + 1 :=
                          ⟨iStar.val - pref.length - 1, by omega⟩
                        rw [hm', List.take_succ_cons, Nat.add_sub_cancel]
                      rw [hsplit]; exact List.mem_cons_self)
                  exact List.mem_flatten.mpr ⟨C, this, by rw [hC]; simp⟩
                have hsub_cq : [c₀, q.val].Sublist (π.insertSingleton q.val q.isLt hnq iStar.val).elems := by
                  change [c₀, q.val].Sublist (π.chains.take iStar.val ++ [[q.val]] ++
                    π.chains.drop iStar.val).flatten
                  rw [List.flatten_append, List.flatten_append, List.flatten_cons, List.flatten_nil,
                    List.append_nil]
                  exact List.Sublist.append (sublist_pair_of_mem_append hc₀_take List.mem_cons_self)
                    (List.nil_sublist _)
                obtain ⟨rc, hrc⟩ := (listPos?_isSome_iff ord.elems c₀).mpr (ord.complete c₀ hc₀_lt)
                obtain ⟨rq, hrq⟩ := (listPos?_isSome_iff ord.elems q.val).mpr (ord.complete q.val q.isLt)
                have hlt := sublist_two_pos_lt ord.nodup (List.Sublist.trans hsub_cq hiStar.1) hrc hrq
                simp only [stdTwoOracle, TotalOrderList.rank?, hrq, hrc]
                exact decide_eq_false (by omega)
              simp only [hc₀_before, Bool.false_eq_true, ↓reduceIte]
              have hch' : π.chains = (pref ++ [C]) ++ cs := by rw [hch, List.append_assoc]; rfl
              have hres := ih (pref ++ [C]) hch' (by simp; omega) fun C' hC' => by
                rcases List.mem_append.mp hC' with h1 | h2
                · exact hpref C' h1
                · rw [List.mem_singleton.mp h2]
                  intro u hu
                  have hsub_uq : [u, q.val].Sublist
                      (π.insertSingleton q.val q.isLt hnq iStar.val).elems := by
                    have hC'_take : C ∈ π.chains.take iStar.val := by
                      rw [hch, List.take_append, List.take_of_length_le (by omega)]
                      have hsplit : (C :: cs).take (iStar.val - pref.length) =
                          C :: cs.take (iStar.val - pref.length - 1) := by
                        obtain ⟨m', hm'⟩ : ∃ m', iStar.val - pref.length = m' + 1 :=
                          ⟨iStar.val - pref.length - 1, by omega⟩
                        rw [hm', List.take_succ_cons, Nat.add_sub_cancel]
                      exact List.mem_append_right _ (by rw [hsplit]; exact List.mem_cons_self)
                    change [u, q.val].Sublist (π.chains.take iStar.val ++ [[q.val]] ++
                      π.chains.drop iStar.val).flatten
                    rw [List.flatten_append, List.flatten_append, List.flatten_cons,
                      List.flatten_nil, List.append_nil]
                    exact List.Sublist.append
                      (sublist_pair_of_mem_append (List.mem_flatten.mpr ⟨C, hC'_take, hu⟩)
                        List.mem_cons_self)
                      (List.nil_sublist _)
                  obtain ⟨ru, hru⟩ := (listPos?_isSome_iff ord.elems u).mpr
                    (ord.complete u (π.inRange u (List.mem_flatten.mpr ⟨C, hC_mem, hu⟩)))
                  obtain ⟨rq, hrq⟩ := (listPos?_isSome_iff ord.elems q.val).mpr (ord.complete q.val q.isLt)
                  have hlt := sublist_two_pos_lt ord.nodup (List.Sublist.trans hsub_uq hiStar.1) hru hrq
                  simp [stdTwoOracle, TotalOrderList.rank?, hru, hrq]; omega
              simpa [List.length_append, hC] using hres
  have hev := hwalk [] π.chains rfl (Nat.zero_le _) (fun _ h => nomatch h)
  exact ⟨iStar, ⟨hiStar, hev⟩, fun i hi => huniq i hi.1⟩

/-- Every compiled `relPV1ToFrameDT (2 ^ L) f xs` translates via `frameDTToBoolDT` to a `BoolDT`
evaluating identically to `decide (evalRelPV1 (encodeTwoOracle (stdTwoOracle (2 ^ L) ord)) f xs = target)`
on every `twoOracleAssignment L ord`. -/
theorem frameDTToBoolDT_eval_relPV1 (L target : Nat) {k : Nat} (f : RelPV1Func k)
    (xs : Fin k → Nat) (ord : TotalOrderList (2 ^ L)) :
    (frameDTToBoolDT L target (relPV1ToFrameDT (2 ^ L) f xs)).eval (twoOracleAssignment L ord) =
      decide (evalRelPV1 (encodeTwoOracle (stdTwoOracle (2 ^ L) ord)) f xs = target) := by
  have hleaf_agree : ∀ (π : Frame (2 ^ L)),
      (evalRelPV1WithQueries f (frameOracle π) xs).2[
        firstUndecidedIdx π (evalRelPV1WithQueries f (frameOracle π) xs).2]? = none →
      π.CompatibleOrder ord →
      evalRelPV1 (frameOracle π) f xs =
        evalRelPV1 (encodeTwoOracle (stdTwoOracle (2 ^ L) ord)) f xs := by
    intro π hnone hπ
    have hidx_eq : firstUndecidedIdx π (evalRelPV1WithQueries f (frameOracle π) xs).2 =
        (evalRelPV1WithQueries f (frameOracle π) xs).2.length := by
      have hle : firstUndecidedIdx π (evalRelPV1WithQueries f (frameOracle π) xs).2 ≤
          (evalRelPV1WithQueries f (frameOracle π) xs).2.length := by
        clear hnone
        generalize (evalRelPV1WithQueries f (frameOracle π) xs).2 = qs
        induction qs with
        | nil => simp [firstUndecidedIdx]
        | cons a as ih => simp only [firstUndecidedIdx, List.length_cons]; split_ifs <;> omega
      have hge := List.getElem?_eq_none_iff.mp hnone; omega
    exact congrArg Prod.fst (relPV1_oracle_locality f _ _ xs fun q hq => by
      have hq_tk : q ∈ (evalRelPV1WithQueries f (frameOracle π) xs).2.take
          (firstUndecidedIdx π (evalRelPV1WithQueries f (frameOracle π) xs).2) := by
        rw [hidx_eq, List.take_length]; exact hq
      exact (frameOracle_agrees_of_decided hπ (firstUndecidedIdx_prefix π _ q hq_tk)).symm)
  have hgen : ∀ (fuel : Nat) (π : Frame (2 ^ L)),
      frameCompileCost (2 ^ L) f xs π ≤ fuel → π.CompatibleOrder ord →
      (frameDTToBoolDT L target (relPV1ToFrameDTStep (2 ^ L) f xs fuel π)).eval
          (twoOracleAssignment L ord) =
        decide (evalRelPV1 (encodeTwoOracle (stdTwoOracle (2 ^ L) ord)) f xs = target) := by
    intro fuel; induction fuel with
    | zero =>
        intro π hcost hπ
        simp only [relPV1ToFrameDTStep, frameDTToBoolDT, ValueDT.eval]
        have hnone : (evalRelPV1WithQueries f (frameOracle π) xs).2[
            firstUndecidedIdx π (evalRelPV1WithQueries f (frameOracle π) xs).2]? = none := by
          simp only [frameCompileCost] at hcost
          cases hg : (evalRelPV1WithQueries f (frameOracle π) xs).2[
              firstUndecidedIdx π (evalRelPV1WithQueries f (frameOracle π) xs).2]? with
          | none => rfl
          | some q =>
              rw [hg] at hcost; dsimp only at hcost
              obtain ⟨q0, hget0, hf0⟩ := firstUndecidedIdx_getElem π _ (List.getElem?_eq_some_iff.mp hg).1
              rw [hg] at hget0; injection hget0 with hq0; subst hq0
              have htr := (frameQueryGap_spec π q).1.mp (by omega : frameQueryGap π q = 0)
              rw [hf0] at htr; cases htr
        have hagree := hleaf_agree π hnone hπ
        exact congrArg (fun x => decide (x = target)) hagree
    | succ fuel ih =>
        intro π hcost hπ
        simp only [relPV1ToFrameDTStep]
        cases hget : (evalRelPV1WithQueries f (frameOracle π) xs).2[
            firstUndecidedIdx π (evalRelPV1WithQueries f (frameOracle π) xs).2]? with
        | none =>
            simp only [frameDTToBoolDT, ValueDT.eval]
            exact congrArg (fun x => decide (x = target)) (hleaf_agree π hget hπ)
        | some q =>
            obtain ⟨q0, hget0, hdec⟩ := firstUndecidedIdx_getElem π _
              (List.getElem?_eq_some_iff.mp hget).1
            rw [hget] at hget0; injection hget0 with hq0; subst hq0
            have hord_step : ∀ (x : Nat) (hx : x < 2 ^ L) (hnx : x ∉ π.elems)
                (hdrop_gap : ∀ i : Fin (π.numChains + 1),
                  frameQueryGap (π.insertSingleton x hx hnx i.val) q < frameQueryGap π q),
                (frameDTToBoolDT L target (.orderQuery π x fun i =>
                  relPV1ToFrameDTStep (2 ^ L) f xs fuel
                    (π.insertSingleton x hx hnx i.val))).eval (twoOracleAssignment L ord) =
                  decide (evalRelPV1 (encodeTwoOracle (stdTwoOracle (2 ^ L) ord)) f xs = target) := by
              intro x hx hnx hdrop_gap
              simp only [frameDTToBoolDT, hx, ↓reduceDIte]
              obtain ⟨iStar, ⟨hiStar, hev⟩, _⟩ :=
                chainSlotToBoolDT_eval_unique L ord π ⟨x, hx⟩ hnx hπ
                  (fun i => if hi : i < π.numChains + 1 then
                    frameDTToBoolDT L target (relPV1ToFrameDTStep (2 ^ L) f xs fuel
                      (π.insertSingleton x hx hnx i))
                    else .leaf false)
              rw [hev]
              simp only [iStar.isLt, ↓reduceDIte]
              apply ih _ _ hiStar
              have hdrop := frameCompileCost_drop f xs π
                (π.insertSingleton x hx hnx iStar.val) hget
                (fun _ hq' => (frame_transitions_preserve_decided π).1 x hx hnx iStar.val hq')
                (hdrop_gap iStar)
              exact Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le hdrop hcost)
            by_cases hq4_0 : q % 4 = 0
            · simp only [hq4_0, ↓reduceIte]
              by_cases hxy : fstNat (q / 4) < 2 ^ L ∧ sndNat (q / 4) < 2 ^ L
              · simp only [hxy]
                by_cases hnx : fstNat (q / 4) ∈ π.elems
                · simp only [hnx, ↓reduceDIte]
                  by_cases hny : sndNat (q / 4) ∈ π.elems
                  · exfalso; simp [frameQueryDecided, hq4_0, hxy, hnx, hny] at hdec
                  · simp only [hny, ↓reduceDIte]
                    refine hord_step (sndNat (q / 4)) hxy.2 hny fun i => ?_
                    have hy_in : sndNat (q / 4) ∈
                        (π.insertSingleton (sndNat (q / 4)) hxy.2 hny i.val).elems := by
                      simp [Frame.elems, Frame.insertSingleton]
                    have hx_in := (π.insertSingleton_sublist (sndNat (q / 4)) hxy.2 hny i.val).subset hnx
                    simp [frameQueryGap, hq4_0, hxy, hnx, hny, hy_in, hx_in]
                · simp only [hnx, ↓reduceDIte]
                  refine hord_step (fstNat (q / 4)) hxy.1 hnx fun i => ?_
                  have hx_in : fstNat (q / 4) ∈
                      (π.insertSingleton (fstNat (q / 4)) hxy.1 hnx i.val).elems := by
                    simp [Frame.elems, Frame.insertSingleton]
                  by_cases hy0 : sndNat (q / 4) ∈ π.elems
                  · have hy1 := (π.insertSingleton_sublist (fstNat (q / 4)) hxy.1 hnx i.val).subset hy0
                    simp [frameQueryGap, hq4_0, hxy, hnx, hx_in, hy0, hy1]
                  · by_cases hy' : sndNat (q / 4) ∈
                        (π.insertSingleton (fstNat (q / 4)) hxy.1 hnx i.val).elems
                    · simp [frameQueryGap, hq4_0, hxy, hnx, hy0, hx_in, hy']
                    · simp [frameQueryGap, hq4_0, hxy, hnx, hy0, hx_in, hy']
              · simp only [hxy, ↓reduceDIte]
                exfalso; simp [frameQueryDecided, hq4_0, hxy] at hdec
            · simp only [hq4_0, ↓reduceIte]
              by_cases hq4_1 : q % 4 = 1
              · simp only [hq4_1, ↓reduceIte]
                by_cases hxn : q / 4 < 2 ^ L
                · simp only [hxn, ↓reduceDIte]
                  by_cases hxin : q / 4 ∈ π.elems
                  · simp only [hxin, ↓reduceDIte]
                    by_cases hpk : (π.predKnown? (q / 4)).isSome = true
                    · exfalso; simp [frameQueryDecided, hq4_1, hxn, hxin, hpk] at hdec
                    · have hpk_false : (π.predKnown? (q / 4)).isSome = false := Bool.eq_false_iff.mpr hpk
                      simp only [hpk_false, Bool.false_eq_true, ↓reduceIte, frameDTToBoolDT,
                        hxn, ↓reduceDIte, predBitsToBoolDT_eval]
                      set pv := (stdTwoOracle (2 ^ L) ord).pred (q / 4)
                      have hpv_lt : pv < 2 ^ L := stdTwoOracle_pred_lt_self ord hxn
                      have hpv_mod : 0 + pv % 2 ^ L = pv := by
                        rw [Nat.zero_add, Nat.mod_eq_of_lt hpv_lt]
                      rw [hpv_mod]
                      obtain ⟨hmin, hnf⟩ := π.predKnown_none_isChainMin hxin hpk_false
                      obtain ⟨hpred_new_dec, hpred_extra_dec⟩ :=
                        frame_pred_children_decide_pred π hxin hmin hnf
                      rcases frame_pred_child_compatible hπ hxin hmin with
                          ⟨z, hz, hnz, hord_pred, hcomp⟩ | hcomp
                      · have hpv_eq : pv = z := by simp [pv, stdTwoOracle, hord_pred]
                        have hpv_nin : pv ∉ π.elems := hpv_eq ▸ hnz
                        have hprep_eq : ∀ (x y : Nat) (hx : x < 2 ^ L) (hy : y < 2 ^ L)
                            (hnx : x ∉ π.elems) (hny : y ∉ π.elems), x = y →
                            π.prependToChain (π.chainIdx (q / 4)) x hx hnx =
                            π.prependToChain (π.chainIdx (q / 4)) y hy hny := by
                          rintro x y hx hy hnx hny rfl; rfl
                        simp only [hpv_lt, ↓reduceDIte, hpv_nin, ↓reduceIte]
                        rw [hprep_eq pv z hpv_lt hz _ hnz hpv_eq]
                        apply ih _ _ hcomp
                        have hx' := (π.prependToChain_sublist (π.chainIdx (q / 4)) z hz hnz).subset hxin
                        have hdrop := frameCompileCost_drop f xs π
                          (π.prependToChain (π.chainIdx (q / 4)) z hz hnz) hget
                          (fun _ hq' => (frame_transitions_preserve_decided π).2.1 _ z hz hnz hq')
                          (by simp [frameQueryGap, hq4_1, hxn, hxin, hx', hpk_false,
                                hpred_new_dec z hz hnz])
                        omega
                      · have hpv_in : pv ∈ π.elems := by
                          by_contra hpv_nin
                          have hhd_ne : ord.elems.head? ≠ some (q / 4) := by
                            intro hhd
                            have hidx0 : π.chainIdx (q / 4) = 0 := by
                              have hcomp' := hcomp
                              split_ifs at hcomp' with h0
                              · exact h0
                              · cases hix : π.chainIdx (q / 4) with
                                | zero => rfl
                                | succ i' =>
                                    exfalso
                                    rw [hix] at hcomp'
                                    obtain ⟨hidx_lt, Cq, hCq_g, hq_C, _⟩ :=
                                      π.chainIdx_of_isChainMin hxin hmin
                                    have hi'_lt : i' < π.chains.length := by omega
                                    have h1 : π.chains[i']? = some (π.chains[i']'hi'_lt) :=
                                      List.getElem?_eq_getElem hi'_lt
                                    have h2 : π.chains[i' + 1]? = some Cq := by rw [← hix]; exact hCq_g
                                    obtain ⟨pre, suf, hord_eq⟩ := hcomp'.2.1 (π.chains[i']'hi'_lt ++ Cq)
                                      (by simp [Frame.mergeWithPrev, mergeChainsAt, h1, h2])
                                    have hne_c1 := π.nonempty_chains (π.chains[i']'hi'_lt)
                                      (List.getElem_mem hi'_lt)
                                    cases hc1 : π.chains[i']'hi'_lt with
                                    | nil => exact absurd hc1 hne_c1
                                    | cons a as' =>
                                        have hnd := ord.nodup
                                        rw [hord_eq, hc1] at hnd
                                        rw [hc1] at hord_eq
                                        cases hpre : pre with
                                        | nil =>
                                            rw [hpre] at hord_eq hnd
                                            simp only [List.nil_append, List.cons_append,
                                              List.append_assoc] at hord_eq hnd
                                            have hhd_a : ord.elems.head? = some a := by
                                              rw [hord_eq]; rfl
                                            rw [hhd] at hhd_a; injection hhd_a with haq
                                            rw [haq] at hq_C
                                            exact (List.nodup_cons.mp hnd).1 (by simp [hq_C])
                                        | cons p₀ pre' =>
                                            rw [hpre] at hord_eq hnd
                                            simp only [List.cons_append,
                                              List.append_assoc] at hord_eq hnd
                                            have hhd_p : ord.elems.head? = some p₀ := by
                                              rw [hord_eq]; rfl
                                            rw [hhd] at hhd_p; injection hhd_p with hpq
                                            rw [hpq] at hq_C
                                            exact (List.nodup_cons.mp hnd).1 (by simp [hq_C])
                            have hhd_pv : pv = q / 4 := by
                              cases ho : ord.elems with
                              | nil => rw [ho] at hhd; cases hhd
                              | cons a as =>
                                  simp only [ho, List.head?_cons, Option.some.injEq] at hhd
                                  have hp : listPos? (q / 4) ord.elems = some 0 := by
                                    simp [ho, hhd, listPos?]
                                  simp [pv, stdTwoOracle, TotalOrderList.pred?, TotalOrderList.rank?, hp]
                            exact hpv_nin (hhd_pv ▸ hxin)
                          obtain ⟨rx, hrx⟩ := (listPos?_isSome_iff ord.elems (q / 4)).mpr
                            (ord.complete (q / 4) hxn)
                          cases hrx_eq : rx with
                          | zero =>
                              rw [hrx_eq] at hrx
                              obtain ⟨h0, heq0⟩ := listPos?_eq_some hrx
                              cases ho : ord.elems with
                              | nil => rw [ho] at h0; cases h0
                              | cons a _ =>
                                  have ha : a = q / 4 := by simpa [ho] using heq0
                                  exact absurd (by simp [ho, ha]) hhd_ne
                          | succ r' =>
                              rw [hrx_eq] at hrx
                              obtain ⟨hlt_s, heq_s⟩ := listPos?_eq_some hrx
                              have hlt_r' : r' < ord.elems.length := by omega
                              have hpred_r' : ord.pred? (q / 4) = some (ord.elems[r']'hlt_r') := by
                                simp only [TotalOrderList.pred?, TotalOrderList.rank?, hrx,
                                  List.getElem?_eq_getElem hlt_r']
                              have hpv_eq' : pv = ord.elems[r']'hlt_r' := by
                                simp [pv, stdTwoOracle, hpred_r']
                              split_ifs at hcomp with hidx0
                              · exfalso
                                have := hcomp.2.2 (q / 4) List.mem_cons_self
                                exact hhd_ne this
                              · exfalso
                                obtain ⟨hidx_lt, Cq, hCq_g, hq_C, hCq_hd⟩ :=
                                  π.chainIdx_of_isChainMin hxin hmin
                                obtain ⟨idx', hidx'_eq⟩ : ∃ idx', π.chainIdx (q / 4) = idx' + 1 :=
                                  ⟨π.chainIdx (q / 4) - 1, by omega⟩
                                have hi'_lt : idx' < π.chains.length := by omega
                                have h1 : π.chains[idx']? = some (π.chains[idx']'hi'_lt) :=
                                  List.getElem?_eq_getElem hi'_lt
                                have h2 : π.chains[idx' + 1]? = some Cq := by
                                  rw [← hidx'_eq]; exact hCq_g
                                obtain ⟨pre, suf, hord_eq⟩ := hcomp.2.1 (π.chains[idx']'hi'_lt ++ Cq)
                                  (by simp [Frame.mergeWithPrev, mergeChainsAt, hidx'_eq, h1, h2])
                                have hne_c1 := π.nonempty_chains (π.chains[idx']'hi'_lt)
                                  (List.getElem_mem hi'_lt)
                                set C1 := π.chains[idx']'hi'_lt
                                have hC1_last : C1.getLast hne_c1 ∈ π.elems :=
                                  List.mem_flatten.mpr ⟨C1, List.getElem_mem hi'_lt, List.getLast_mem hne_c1⟩
                                have hsp_c1 : C1 = C1.dropLast ++ [C1.getLast hne_c1] :=
                                  (List.dropLast_append_getLast hne_c1).symm
                                cases hCq_eq : Cq with
                                | nil => rw [hCq_eq] at hq_C; cases hq_C
                                | cons a as =>
                                    simp only [hCq_eq, List.head?_cons, Option.some.injEq] at hCq_hd
                                    have hord_adj : ord.elems = (pre ++ C1.dropLast) ++
                                        C1.getLast hne_c1 :: (q / 4) :: (as ++ suf) := by
                                      have h0' : ord.elems = pre ++ (C1 ++ Cq) ++ suf := hord_eq
                                      rw [h0']
                                      conv_lhs => rw [hsp_c1, hCq_eq, hCq_hd]
                                      simp [List.append_assoc]
                                    have hp_q := listPos?_append_middle (pre ++ C1.dropLast ++ [C1.getLast hne_c1])
                                      [q / 4] (as ++ suf) (by simpa [List.append_assoc] using hord_adj)
                                      ord.nodup (i := 0) (by simp)
                                    have hp_q' : listPos? (q / 4) ord.elems =
                                        some ((pre ++ C1.dropLast ++ [C1.getLast hne_c1]).length + 0) := by
                                      simpa [List.getElem_cons_zero] using hp_q
                                    rw [hrx] at hp_q'
                                    have hlen_eq : r' + 1 =
                                        (pre ++ C1.dropLast ++ [C1.getLast hne_c1]).length + 0 :=
                                      Option.some.inj hp_q'
                                    have hord_alt : ord.elems =
                                        (pre ++ C1.dropLast) ++ [C1.getLast hne_c1] ++ ((q / 4) :: (as ++ suf)) := by
                                      simpa [List.append_assoc] using hord_adj
                                    have hget_pv := getElem_append_middle hord_alt (i := 0) (by simp)
                                      (by rw [hord_alt]; simp [List.length_append])
                                    have hr'_eq : (pre ++ C1.dropLast).length = r' := by
                                      simp only [List.length_append, List.length_singleton] at hlen_eq ⊢
                                      omega
                                    have hget_eq : ∀ {i j : Nat} (hi : i < ord.elems.length)
                                        (hj : j < ord.elems.length), i = j →
                                        ord.elems[i]'hi = ord.elems[j]'hj := by
                                      rintro i j hi hj rfl; rfl
                                    have hval_pv : ord.elems[r']'hlt_r' = C1.getLast hne_c1 :=
                                      (hget_eq hlt_r' (by rw [hr'_eq]; exact hlt_r') hr'_eq.symm).trans
                                        (by simpa using hget_pv)
                                    exact hpv_nin (hpv_eq' ▸ hval_pv ▸ hC1_last)
                        simp only [hpv_lt, ↓reduceDIte, hpv_in, ↓reduceIte]
                        apply ih _ _ hcomp
                        have hpres_ex : ∀ q', frameQueryDecided π q' = true →
                            frameQueryDecided (if π.chainIdx (q / 4) = 0 then π.lockMin (q / 4) hxin
                              else π.mergeWithPrev (π.chainIdx (q / 4))) q' = true ∧
                            frameOracle (if π.chainIdx (q / 4) = 0 then π.lockMin (q / 4) hxin
                              else π.mergeWithPrev (π.chainIdx (q / 4))) q' = frameOracle π q' := by
                          intro q' hq'; split_ifs
                          · exact (frame_transitions_preserve_decided π).2.2.1 _ hxin hmin hq'
                          · exact (frame_transitions_preserve_decided π).2.2.2 _ hq'
                        have hx'_ex : q / 4 ∈ (if π.chainIdx (q / 4) = 0 then π.lockMin (q / 4) hxin
                            else π.mergeWithPrev (π.chainIdx (q / 4))).elems := by
                          split_ifs
                          · exact hxin
                          · rw [π.mergeWithPrev_elems]; exact hxin
                        have hdrop := frameCompileCost_drop f xs π
                          (if π.chainIdx (q / 4) = 0 then π.lockMin (q / 4) hxin
                            else π.mergeWithPrev (π.chainIdx (q / 4))) hget hpres_ex (by
                          simp [frameQueryGap, hq4_1, hxn, hxin, hpk_false, hx'_ex, hpred_extra_dec])
                        omega
                  · simp only [hxin, ↓reduceDIte]
                    refine hord_step (q / 4) hxn hxin fun i => ?_
                    have hx_in : q / 4 ∈ (π.insertSingleton (q / 4) hxn hxin i.val).elems := by
                      simp [Frame.elems, Frame.insertSingleton]
                    by_cases hp : ((π.insertSingleton (q / 4) hxn hxin i.val).predKnown? (q / 4)).isSome = true
                    · simp [frameQueryGap, hq4_1, hxn, hxin, hx_in, hp]
                    · have hpf : ((π.insertSingleton (q / 4) hxn hxin i.val).predKnown? (q / 4)).isSome =
                          false := Bool.eq_false_iff.mpr hp
                      simp [frameQueryGap, hq4_1, hxn, hxin, hx_in, hpf]
                · exfalso; simp [frameQueryDecided, hq4_1, hxn] at hdec
              · exfalso
                rcases (by omega : q % 4 = 2 ∨ q % 4 = 3) with h2 | h3
                · simp [frameQueryDecided, h2] at hdec
                · simp [frameQueryDecided, h3] at hdec
  exact hgen (2 * (relQueryPoly f).eval (maxBitLen xs)) (emptyFrame (2 ^ L))
    (frameCompileCost_le_two_mul (2 ^ L) f xs (emptyFrame (2 ^ L)))
    ⟨List.nil_sublist _, fun _ h => by simp [emptyFrame] at h, fun _ h => by simp [emptyFrame] at h⟩

/-- Compile an arbitrary propositional clause `C` into a `BoolDT` whose `transCNF` equals `[C]`. -/
def clauseToBoolDT {n : Nat} : Clause n → BoolDT n
  | [] => .leaf true
  | ⟨v, true⟩ :: rest => .branch v (clauseToBoolDT rest) (.leaf false)
  | ⟨v, false⟩ :: rest => .branch v (.leaf false) (clauseToBoolDT rest)

/-- `clauseToBoolDT C.reverse` has `transCNF` equal to `[C]`. -/
theorem clauseToBoolDT_transCNF_reverse {n : Nat} (C : Clause n) :
    (clauseToBoolDT C.reverse).transCNF = [C] := by
  have hgen : ∀ (L acc : Clause n),
      (clauseToBoolDT L).transCNFAcc acc = [L.reverse ++ acc] := by
    intro L; induction L with
    | nil => intro acc; simp [clauseToBoolDT, BoolDT.transCNFAcc]
    | cons lt rest ih =>
        intro acc
        rcases lt with ⟨v, (_ | _)⟩
        · simp [clauseToBoolDT, BoolDT.transCNFAcc, ih, List.append_assoc]
        · simp [clauseToBoolDT, BoolDT.transCNFAcc, ih, List.append_assoc]
  simpa [BoolDT.transCNF] using hgen C.reverse []

/-- Encoding `hopBinaryCNF L` as a list of `BoolDT (N L)` trees whose `propositionalTrans` is
literally `hopBinaryCNF L`. -/
def hopBinaryBoolDTs (L : Nat) : List (BoolDT (N L)) :=
  (hopBinaryCNF L).map fun C => clauseToBoolDT C.reverse

/-- `propositionalTrans (hopBinaryBoolDTs L) = hopBinaryCNF L`. -/
theorem propositionalTrans_hopBinaryBoolDTs (L : Nat) :
    propositionalTrans (hopBinaryBoolDTs L) = hopBinaryCNF L := by
  have hgen : ∀ l : CNF (N L),
      propositionalTrans (l.map fun C => clauseToBoolDT C.reverse) = l := by
    intro l; induction l with
    | nil => rfl
    | cons C Cs ih =>
        simp only [List.map_cons, propositionalTrans, List.flatMap_cons]
        rw [clauseToBoolDT_transCNF_reverse, List.singleton_append]
        exact congrArg (C :: ·) ih
  exact hgen (hopBinaryCNF L)

/-- Two assignments agreeing on every variable in clause `C` assign `C` the same truth value. -/
theorem clause_eval_eq_of_mem_agree {n : Nat} (a₁ a₂ : Assignment n) :
    ∀ C : Clause n, (∀ l ∈ C, a₁ l.var = a₂ l.var) → Clause.eval C a₁ = Clause.eval C a₂
  | [], _ => rfl
  | l :: ls, h => by
      have hl : l.eval a₁ = l.eval a₂ := by
        simp only [Lit.eval, h l List.mem_cons_self]
      simp only [Clause.eval_cons, hl, clause_eval_eq_of_mem_agree a₁ a₂ ls
        (fun lt hlt => h lt (List.mem_cons_of_mem l hlt))]

/-- Extracting `DAGResStep.isValid` at any index `idx < π.steps.length` of a `DAGResProof`. -/
theorem dagResProof_step_valid_at {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) {idx : Nat}
    (hidx : idx < π.steps.length) :
    (π.steps[idx]'hidx).isValid cnf ((π.steps.take idx).map DAGResStep.clause) = true := by
  have hgen : ∀ (steps : List (DAGResStep n)) (prev : List (Clause n)) (i : Nat)
      (hi : i < steps.length),
      dagStepsValid cnf prev steps = true →
      (steps[i]'hi).isValid cnf (prev ++ (steps.take i).map DAGResStep.clause) = true := by
    intro steps; induction steps with
    | nil => intro _ _ hi _; cases hi
    | cons s ss ih =>
        intro prev i hi hv
        simp only [dagStepsValid, Bool.and_eq_true] at hv
        cases i with
        | zero => simp [hv.1]
        | succ i' =>
            have hi' : i' < ss.length := by simp at hi; omega
            have hrec := ih (prev ++ [s.clause]) i' hi' hv.2
            simpa [List.take_succ_cons, List.append_assoc] using hrec
  simpa using hgen π.steps [] idx hidx π.valid

/-- **`AT13_OP` §5(i) Propositional Narrow Resolution Lower Bound (`AT13_OP` p. 14):**
Given `L = 8 * m` (`1 ≤ m`, `s = 2 ^ m`, `n = 2 ^ L = s ^ 8`), `t ≥ 3`, target width `w` with
`2 * w + 2 ≤ s`, and `t` clocked functions `f_fn : Fin t → RelPV1Func 1` of frame-DT depth `≤ d`
(`max 2 (8 * d) ≤ s`), there EXISTS `v < t * t` such that `hopBinaryCNF L ++ A_v` admits NO general
`DAGResProof` of width `≤ w` (covering all `w = polylog(n)` since `s = n^{1/8}`!). -/
theorem at13_sec5i_no_narrow_dagRes_of_propositional_swphp
    {m t d w : Nat} (hm : 1 ≤ m) (ht : 3 ≤ t) (hs : max 2 (8 * d) ≤ 2 ^ m)
    (hw_bud : 2 * w + 3 ≤ 2 ^ m)
    (f_fn : Fin t → RelPV1Func 1)
    (hdepth : ∀ u : Fin t, (relPV1ToFrameDT (2 ^ (8 * m)) (f_fn u) (fun _ => u.val)).depth ≤ d) :
    ∃ v : Nat, v < t * t ∧
      let L := 8 * m
      let Ts_bool := (List.finRange t).map fun u =>
        frameDTToBoolDT L v (relPV1ToFrameDT (2 ^ L) (f_fn u) (fun _ => u.val))
      ∀ π : DAGResProof (hopBinaryCNF L ++ propositionalTrans Ts_bool), w < π.width := by
  let L := 8 * m
  let s := 2 ^ m
  have hn_eq : (2 ^ m) ^ 8 = 2 ^ (8 * m) := by rw [← pow_mul, Nat.mul_comm]
  have havoid_lem : ∃ (ρ : OrderRestr (2 ^ L) (s ^ 4) s) (v : Nat), v < t * t ∧
      ∀ (u : Fin t) (ord : TotalOrderList (2 ^ L)), ρ.CompatibleOrder ord →
        evalRelPV1 (encodeTwoOracle (stdTwoOracle (2 ^ L) ord)) (f_fn u) (fun _ => u.val) ≠ v := by
    dsimp only [L, s]
    rw [← hn_eq]
    exact at13_lem2_avoiding_pair_exists ht hs f_fn fun u => by rw [hn_eq]; exact hdepth u
  obtain ⟨ρ, v, hv_lt, havoidL⟩ := havoid_lem
  let Ts_bool := (List.finRange t).map fun u =>
    frameDTToBoolDT L v (relPV1ToFrameDT (2 ^ L) (f_fn u) (fun _ => u.val))
  refine ⟨v, hv_lt, fun π => ?_⟩
  by_contra hle
  have hπ_w : π.width ≤ w := Nat.le_of_not_lt hle
  let cnf := hopBinaryCNF L ++ propositionalTrans Ts_bool
  have hAv_true : ∀ ord : TotalOrderList (2 ^ L), ρ.CompatibleOrder ord →
      CNF.eval (propositionalTrans Ts_bool) (twoOracleAssignment L ord) = true := by
    intro ord hρ
    apply (CNF.eval_eq_true_iff _ _).mpr
    intro cl hcl
    rcases List.mem_flatMap.mp hcl with ⟨T, hT, hclT⟩
    rcases List.mem_map.mp hT with ⟨u, _, rfl⟩
    have hfl : (frameDTToBoolDT L v
        (relPV1ToFrameDT (2 ^ L) (f_fn u) (fun _ => u.val))).eval
          (twoOracleAssignment L ord) = false := by
      rw [frameDTToBoolDT_eval_relPV1]
      exact decide_eq_false (havoidL u ord hρ)
    have htr := (boolDT_transCNF_eval_iff
      (frameDTToBoolDT L v (relPV1ToFrameDT (2 ^ L) (f_fn u) (fun _ => u.val)))
      (twoOracleAssignment L ord)).mpr hfl
    exact (CNF.eval_eq_true_iff _ _).mp htr cl hclT
  have hstep_walk : ∀ (idx : Nat) (hidx : idx < π.steps.length)
      (G : BlockSuffixState ρ), G.size ≤ 2 * w →
      (∀ l ∈ (π.steps[idx]'hidx).clause, BlockQueryDef G (queryOfVar L l.var)) →
      Clause.eval (π.steps[idx]'hidx).clause (twoOracleAssignment L G.toTotalOrder) = false →
      False := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | h idx ih =>
        intro hidx G hG_sz hC_def hC_fl
        have hv := dagResProof_step_valid_at π hidx
        have hcompress_recurse : ∀ (j : Nat) (hj : j < idx) (G0 : BlockSuffixState ρ),
            (∀ l ∈ (π.steps[j]'(Nat.lt_trans hj hidx)).clause,
              BlockQueryDef G0 (queryOfVar L l.var)) →
            Clause.eval (π.steps[j]'(Nat.lt_trans hj hidx)).clause
              (twoOracleAssignment L G0.toTotalOrder) = false →
            False := by
          intro j hj G0 h0_def h0_fl
          have hj_steps : j < π.steps.length := Nat.lt_trans hj hidx
          let cd := dedupLits (π.steps[j]'hj_steps).clause
          have hqs_def : ∀ q' ∈ cd.map (fun l => queryOfVar L l.var), BlockQueryDef G0 q' := by
            intro q' hq'
            rcases List.mem_map.mp hq' with ⟨l, hl, rfl⟩
            exact h0_def l (mem_dedupLits.mp hl)
          obtain ⟨G', hG'_sz, hG'_pr⟩ :=
            blockSuffix_compress G0 (cd.map (fun l => queryOfVar L l.var)) hqs_def
          have hcd_len : (cd.map (fun l => queryOfVar L l.var)).length ≤ w := by
            rw [List.length_map]
            exact Nat.le_trans (clauseWidth_le_dagStepsWidth (List.getElem_mem hj_steps)) hπ_w
          have hG'_def : ∀ l ∈ (π.steps[j]'hj_steps).clause,
              BlockQueryDef G' (queryOfVar L l.var) := fun l hl =>
            (hG'_pr (queryOfVar L l.var)
              (List.mem_map.mpr ⟨l, by dsimp only [cd]; exact mem_dedupLits.mpr hl, rfl⟩)).2
          have h0_fl' : Clause.eval (π.steps[j]'hj_steps).clause
              (twoOracleAssignment L G'.toTotalOrder) = false := by
            rw [← h0_fl]
            refine clause_eval_eq_of_mem_agree _ _ _ fun l hl => ?_
            exact twoOracleAssignment_eq_of_oracle_eq G' G0 l.var
              (hG'_pr (queryOfVar L l.var)
                (List.mem_map.mpr ⟨l, by dsimp only [cd]; exact mem_dedupLits.mpr hl, rfl⟩)).1
          exact ih j hj hj_steps G' (by omega) hG'_def h0_fl'
        cases hst : π.steps[idx]'hidx with
        | axiomClause cl =>
            rw [hst] at hv hC_fl hC_def
            have hmem_cnf : cl ∈ cnf := by
              simp only [DAGResStep.isValid, decide_eq_true_eq] at hv; exact hv
            rcases List.mem_append.mp hmem_cnf with hhop | hA
            · have hL_ge1 : 1 ≤ L := by dsimp only [L]; omega
              obtain ⟨x, sg, hl_mem, hhd⟩ :=
                hopBinaryCNF_eval_false_implies_head hL_ge1 G.toTotalOrder hhop hC_fl
              have hdef_x := hC_def ⟨predBitVar L x ⟨0, hL_ge1⟩, sg⟩ hl_mem
              have hx_lt_sq : ¬ (predBitVar L x ⟨0, hL_ge1⟩).val < 2 ^ L * 2 ^ L := by
                simp only [predBitVar]; omega
              have hq1 : queryOfVar L (predBitVar L x ⟨0, hL_ge1⟩) = predQueryKey x.val := by
                simp only [queryOfVar, hx_lt_sq, ↓reduceIte]
                dsimp only [predBitVar]
                rw [Nat.add_zero, Nat.add_sub_cancel_left, Nat.mul_div_left _ hL_ge1]
              rw [hq1] at hdef_x
              simp only [BlockQueryDef] at hdef_x
              have hm1 : predQueryKey x.val % 4 = 1 := by simp [predQueryKey]
              have hd1 : predQueryKey x.val / 4 = x.val := by simp [predQueryKey]; omega
              rw [hm1, hd1] at hdef_x
              have hGs : G.size < s := by change G.size < 2 ^ m; omega
              exact G.head_ne_of_mem_fixedElems hGs (hdef_x x.isLt).1 hhd
            · have htr := hAv_true G.toTotalOrder G.toTotalOrder_compatible
              have hc_tr := (CNF.eval_eq_true_iff _ _).mp htr cl hA
              simp only [DAGResStep.clause] at hC_fl
              rw [hc_tr] at hC_fl; cases hC_fl
        | weaken idx0 cl =>
            rw [hst] at hv hC_fl hC_def
            simp only [DAGResStep.isValid] at hv
            simp only [DAGResStep.clause] at hC_fl hC_def
            let prev := (π.steps.take idx).map DAGResStep.clause
            cases hget0 : prev[idx0]? with
            | none => rw [hget0] at hv; cases hv
            | some c0 =>
                rw [hget0] at hv
                have hidx0_lt : idx0 < idx := by
                  have hlt := (List.getElem?_eq_some_iff.mp hget0).1
                  simp only [prev, List.length_map, List.length_take] at hlt; omega
                have hidx0_steps : idx0 < π.steps.length := Nat.lt_trans hidx0_lt hidx
                have hc0_eq : (π.steps[idx0]'hidx0_steps).clause = c0 := by
                  have hval := (List.getElem?_eq_some_iff.mp hget0).2
                  simp only [prev, List.getElem_map, List.getElem_take] at hval; exact hval
                have hsub : ∀ l ∈ (π.steps[idx0]'hidx0_steps).clause, l ∈ cl := fun l hl =>
                  of_decide_eq_true (List.all_eq_true.mp hv l (hc0_eq ▸ hl))
                have hc0_fl : Clause.eval (π.steps[idx0]'hidx0_steps).clause
                    (twoOracleAssignment L G.toTotalOrder) = false := by
                  cases hev : Clause.eval (π.steps[idx0]'hidx0_steps).clause
                      (twoOracleAssignment L G.toTotalOrder) with
                  | false => rfl
                  | true =>
                      obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff _ _).mp hev
                      have htr := (Clause.eval_eq_true_iff cl _).mpr ⟨l, hsub l hl, hlev⟩
                      rw [hC_fl] at htr; cases htr
                exact hcompress_recurse idx0 hidx0_lt G
                  (fun l hl => hC_def l (hsub l hl)) hc0_fl
        | resolve pv iL iR cl =>
            rw [hst] at hv hC_fl hC_def
            simp only [DAGResStep.isValid] at hv
            simp only [DAGResStep.clause] at hC_fl hC_def
            let prev := (π.steps.take idx).map DAGResStep.clause
            cases hgetL : prev[iL]? with
            | none => rw [hgetL] at hv; cases hv
            | some cL =>
                cases hgetR : prev[iR]? with
                | none => rw [hgetL, hgetR] at hv; cases hv
                | some cR =>
                    rw [hgetL, hgetR] at hv
                    simp only [Bool.and_eq_true] at hv
                    obtain ⟨⟨⟨_, _⟩, hallL⟩, hallR⟩ := hv
                    have hiL_lt : iL < idx := by
                      have hlt := (List.getElem?_eq_some_iff.mp hgetL).1
                      simp only [prev, List.length_map, List.length_take] at hlt; omega
                    have hiR_lt : iR < idx := by
                      have hlt := (List.getElem?_eq_some_iff.mp hgetR).1
                      simp only [prev, List.length_map, List.length_take] at hlt; omega
                    have hiL_steps : iL < π.steps.length := Nat.lt_trans hiL_lt hidx
                    have hiR_steps : iR < π.steps.length := Nat.lt_trans hiR_lt hidx
                    have hcL_eq : (π.steps[iL]'hiL_steps).clause = cL := by
                      have hval := (List.getElem?_eq_some_iff.mp hgetL).2
                      simp only [prev, List.getElem_map, List.getElem_take] at hval; exact hval
                    have hcR_eq : (π.steps[iR]'hiR_steps).clause = cR := by
                      have hval := (List.getElem?_eq_some_iff.mp hgetR).2
                      simp only [prev, List.getElem_map, List.getElem_take] at hval; exact hval
                    obtain ⟨G_tmp, he_tmp, hdef_pv, hsz_tmp⟩ :=
                      blockSuffix_define_query G (by change G.size + 2 ≤ 2 ^ m; omega)
                        (queryOfVar L pv)
                    have hcl_agree : ∀ l ∈ cl,
                        l.eval (twoOracleAssignment L G_tmp.toTotalOrder) = false ∧
                        BlockQueryDef G_tmp (queryOfVar L l.var) := by
                      intro l hl
                      obtain ⟨hor, hdef'⟩ := blockSuffix_answer_extends he_tmp (hC_def l hl)
                      have hvar := twoOracleAssignment_eq_of_oracle_eq G_tmp G l.var hor
                      have hlf := (clause_eval_eq_false_iff cl _).mp hC_fl l hl
                      have hle_eq : l.eval (twoOracleAssignment L G_tmp.toTotalOrder) =
                          l.eval (twoOracleAssignment L G.toTotalOrder) := by
                        simp only [Lit.eval, hvar]
                      exact ⟨hle_eq.trans hlf, hdef'⟩
                    cases hpv : twoOracleAssignment L G_tmp.toTotalOrder pv with
                    | false =>
                        refine hcompress_recurse iL hiL_lt G_tmp ?_ ?_
                        · intro l hl
                          have hmem := List.all_eq_true.mp hallL l (hcL_eq ▸ hl)
                          simp only [Bool.or_eq_true, decide_eq_true_eq] at hmem
                          rcases hmem with rfl | hcl_m
                          · exact hdef_pv
                          · exact (hcl_agree l hcl_m).2
                        · apply (clause_eval_eq_false_iff _ _).mpr
                          intro l hl
                          have hmem := List.all_eq_true.mp hallL l (hcL_eq ▸ hl)
                          simp only [Bool.or_eq_true, decide_eq_true_eq] at hmem
                          rcases hmem with rfl | hcl_m
                          · simp [Lit.eval, hpv]
                          · exact (hcl_agree l hcl_m).1
                    | true =>
                        refine hcompress_recurse iR hiR_lt G_tmp ?_ ?_
                        · intro l hl
                          have hmem := List.all_eq_true.mp hallR l (hcR_eq ▸ hl)
                          simp only [Bool.or_eq_true, decide_eq_true_eq] at hmem
                          rcases hmem with rfl | hcl_m
                          · exact hdef_pv
                          · exact (hcl_agree l hcl_m).2
                        · apply (clause_eval_eq_false_iff _ _).mpr
                          intro l hl
                          have hmem := List.all_eq_true.mp hallR l (hcR_eq ▸ hl)
                          simp only [Bool.or_eq_true, decide_eq_true_eq] at hmem
                          rcases hmem with rfl | hcl_m
                          · simp [Lit.eval, hpv]
                          · exact (hcl_agree l hcl_m).1
  have hlast_idx : π.steps.length - 1 < π.steps.length := Nat.sub_lt π.one_le_size (by decide)
  have hlast_eq : (π.steps[π.steps.length - 1]'hlast_idx).clause = [] := by
    rw [← List.getLast_eq_getElem π.nonempty]; exact π.last_nil
  exact hstep_walk (π.steps.length - 1) hlast_idx
    (BlockSuffixState.empty ρ) (by simp [BlockSuffixState.empty, BlockSuffixState.size])
    (fun l hl => by rw [hlast_eq] at hl; cases hl) (by rw [hlast_eq]; rfl)

/-- **`AT13_OP` §5(i) Propositional `PLS` Width Lower Bound (`bkt14_prop19_pls_to_narrow_dagRes`):**
No `PropositionalPLS` of query depth `≤ w / 5` can witness `hopBinaryCNF (8 * m) ++ A_v` across
all `v < t * t`. -/
theorem at13_sec5i_no_small_width_propositional_pls
    {m t d w : Nat} (hm : 1 ≤ m) (ht : 3 ≤ t) (hs : max 2 (8 * d) ≤ 2 ^ m)
    (hw_bud : 2 * w + 3 ≤ 2 ^ m)
    (f_fn : Fin t → RelPV1Func 1)
    (hdepth : ∀ u : Fin t, (relPV1ToFrameDT (2 ^ (8 * m)) (f_fn u) (fun _ => u.val)).depth ≤ d) :
    ∃ v : Nat, v < t * t ∧
      let L := 8 * m
      let Ts_bool := (List.finRange t).map fun u =>
        frameDTToBoolDT L v (relPV1ToFrameDT (2 ^ L) (f_fn u) (fun _ => u.val))
      ∀ P : PropositionalPLS (N L) (hopBinaryBoolDTs L ++ Ts_bool),
        w / 5 < P.treeDepth := by
  obtain ⟨v, hv_lt, hno⟩ :=
    at13_sec5i_no_narrow_dagRes_of_propositional_swphp hm ht hs hw_bud f_fn hdepth
  refine ⟨v, hv_lt, fun P => ?_⟩
  by_contra hle
  obtain ⟨π, hpw⟩ := bkt14_prop19_pls_to_narrow_dagRes P
  have heq_cnf : propositionalTrans (hopBinaryBoolDTs (8 * m) ++
      (List.finRange t).map fun u =>
        frameDTToBoolDT (8 * m) v (relPV1ToFrameDT (2 ^ (8 * m)) (f_fn u) (fun _ => u.val))) =
      hopBinaryCNF (8 * m) ++ propositionalTrans ((List.finRange t).map fun u =>
        frameDTToBoolDT (8 * m) v (relPV1ToFrameDT (2 ^ (8 * m)) (f_fn u) (fun _ => u.val))) := by
    simp only [propositionalTrans, List.flatMap_append]
    rw [← propositionalTrans_hopBinaryBoolDTs (8 * m)]; rfl
  let π' : DAGResProof (hopBinaryCNF (8 * m) ++ propositionalTrans ((List.finRange t).map fun u =>
      frameDTToBoolDT (8 * m) v (relPV1ToFrameDT (2 ^ (8 * m)) (f_fn u) (fun _ => u.val)))) :=
    heq_cnf ▸ π
  have hw := hno π'
  have hpw' : π'.width ≤ 5 * P.treeDepth := by
    have hwe : π'.width = π.width := by
      dsimp only [π']
      generalize (hopBinaryCNF (8 * m) ++ propositionalTrans ((List.finRange t).map fun u =>
        frameDTToBoolDT (8 * m) v (relPV1ToFrameDT (2 ^ (8 * m)) (f_fn u) (fun _ => u.val)))) = C
        at heq_cnf ⊢
      subst heq_cnf
      rfl
    omega
  omega

/-- **`AT13_OP` §5(i) Deduplicated Size–Width Contrast (`narrow_dagRes_dedup_size_le`):**
Any `DAGResProof` of the `AT13_OP` §5(i) refutation target compresses via `narrow_dagRes_dedup_size_le`
to size `≤ (2 * N L + 1) ^ π.width`, while `at13_sec5i_no_narrow_dagRes_of_propositional_swphp`
forces width strictly above `w` (`2 * w + 3 ≤ 2 ^ m`). -/
theorem at13_sec5i_dedup_size_bridge
    {m t d w : Nat} (hm : 1 ≤ m) (ht : 3 ≤ t) (hs : max 2 (8 * d) ≤ 2 ^ m)
    (hw_bud : 2 * w + 3 ≤ 2 ^ m)
    (f_fn : Fin t → RelPV1Func 1)
    (hdepth : ∀ u : Fin t, (relPV1ToFrameDT (2 ^ (8 * m)) (f_fn u) (fun _ => u.val)).depth ≤ d) :
    ∃ v : Nat, v < t * t ∧
      let L := 8 * m
      let Ts_bool := (List.finRange t).map fun u =>
        frameDTToBoolDT L v (relPV1ToFrameDT (2 ^ L) (f_fn u) (fun _ => u.val))
      ∀ π : DAGResProof (hopBinaryCNF L ++ propositionalTrans Ts_bool),
        w < π.width ∧
        ∃ π' : DAGResProof (hopBinaryCNF L ++ propositionalTrans Ts_bool),
          π'.width ≤ π.width ∧ π'.size ≤ (2 * N L + 1) ^ π.width := by
  obtain ⟨v, hv_lt, hno⟩ :=
    at13_sec5i_no_narrow_dagRes_of_propositional_swphp hm ht hs hw_bud f_fn hdepth
  refine ⟨v, hv_lt, fun π => ⟨hno π, narrow_dagRes_dedup_size_le π (Nat.le_refl _)⟩⟩

end PNP.AT13OPBoundedArithAndResWidth