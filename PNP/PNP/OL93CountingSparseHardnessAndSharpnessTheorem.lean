/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.OL93CountingClassesAndSelfReducibleCore
import PNP.OL93MonotoneErrorPruningAndCollapseCore
import PNP.OL93OneWordDecreasingAndSigma2CollapseCore
import PNP.HeytingRefutationLattice
import PNP.HeytingFPBinaryBridge
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
# Ogiwara–Lozano (1993): Flagship Counting-Class Sparse-Hardness Collapses and Sharpness Witnesses

This module establishes the flagship sparse-hardness collapse theorems and concrete `decide`-verified
sharpness witnesses for the framework of Mitsunori Ogiwara and Antoni Lozano, *"On sparse hard sets
for counting classes"*, *Theoretical Computer Science* **112**(2):255–275 (1993),
`doi:10.1016/0304-3975(93)90020-t`:

1. **Unified Counting-Chain `Σ_2^P` Verification & `PP` / `C=P` Collapses (All `k : Nat`):**
   - `ol93_pp_btt_sparse_in_sigma2` and `ol93_pp_btt_sparse_implies_eq_P`:
     `PP ≤_{k-tt}^p SPARSE ⇒ PP = P` unconditionally for every `k : Nat`.
   - `ol93_ceqp_btt_sparse_in_sigma2` and `ol93_ceqp_btt_sparse_implies_eq_P`:
     `C=P ≤_{k-tt}^p SPARSE ⇒ C=P = P` unconditionally for every `k : Nat`.
   - `ol93_pp_and_ceqp_btt_sparse_collapse`: combined statement for `PP` and `C=P`.
2. **Unconditional `PSPACE` Bounded Truth-Table Collapse (All `k : Nat`):**
   - `ol93_pspace_btt_sparse_implies_eq_P`: `PSPACE ≤_{k-tt}^p SPARSE ⇒ PSPACE = P ∧ NP = P`.
3. **Modular Counting Collapses (`Mod_k P` for ALL `k ≥ 2`, Prime and Composite):**
   - `ol93_modk_ctt_sparse_implies_eq_P` and `ol93_modk_m_sparse_implies_eq_P`: unconditional
     `Mod_k P ≤_c^p SPARSE ⇒ Mod_k P = P` and `Mod_k P ≤_m^p SPARSE ⇒ Mod_k P = P` for every
     modulus `k ≥ 2` (prime or composite, lifting through `ol93_modk_eq_prime_factors_in_P`), with
     `ol93_parityP_ctt_sparse_implies_eq_P` and `ol93_parityP_m_sparse_implies_eq_P` specialized to
     `⊕P = Mod_2 P` (zero `NP`-hardness hypothesis).
   - `ol93_modk_btt_sparse_in_sigma2` (all `k ≥ 2`, all `m : Nat`) and
     `ol93_modp_btt_sparse_poly_enum` (all primes `p`, all `m : Nat`).
   - `ol93_modk_and_np_btt_sparse_implies_eq_P` and `ol93_parityP_and_np_btt_sparse_implies_eq_P`:
     for every modulus `k ≥ 2` and every `btt` arity `m : Nat`, joint `Mod_k P` and `NP` `m`-tt
     reducibility to a sparse set collapses `Mod_k P = P`.
4. **Unified Flagship Bundle & Concrete `decide` Sharpness Witnesses:**
   - `ol93_counting_sparse_hardness_flagship` packaging the unconditional collapses and upper bounds.
   - Three finite `decide`-verified sharpness witnesses: composite modulus scaling (`k = 6`,
     `p = 2, 3`), raw `Mod_2` prefix-count non-monotonicity (`2`-bit tree), and monotone error-jump
     location (`r = 6`, `D = 2`).
-/

namespace PNP.OL93CountingSparseHardnessAndSharpnessTheorem

open PNP.HeytingRefutationLattice hiding encodeWordList
open PNP.HeytingFPBinaryBridge
open PNP.OL93CountingClassesAndSelfReducibleCore
open PNP.OL93MonotoneErrorPruningAndCollapseCore
open PNP.OL93OneWordDecreasingAndSigma2CollapseCore

/-! ## Section 1: Unified Counting-Chain `Σ_2^P` Verification and `PP` / `C=P` Collapses -/

/-- Unified `Σ_2^P` verification engine for exact `uptoCount` recovery via MSB binary search.

Given a witness length `m : PolyExpr`, a verifier `V ∈ InP`, a candidate-oracle size `mA : PolyExpr`,
a polynomial-time threshold predicate `G_ge A x w t`, and a polynomial-time target predicate
`targetOk x v`, if every input `x` admits an oracle slice `wA` (`|wA| = mA(|x|)`) for which
`G_ge (fstWord wA) x w t = decide (natOfWord t ≤ uptoCount V x (m(|x|)) (natOfWord w))` across all
`|w| = m(|x|)` and `|t| = m(|x|) + 2`, then the language `L x := targetOk x (wordOfFin (m(|x|) + 2)
⟨countWitnesses V x (m(|x|)), _⟩)` belongs to `Σ_2^P`. -/
theorem ol93_uptoCount_sigma2_of_pred
    (m mA : PolyExpr) {V : Lang} (hV : InP V)
    (G_ge : Word → Word → Word → Word → Bool)
    (hG_P : InP (fun p => G_ge (fstWord (sndWord (fstWord p))) (fstWord (fstWord p))
      (sndWord (sndWord (fstWord p))) (sndWord p)))
    (targetOk : Word → Word → Bool)
    (hTarget_P : InP (fun p => targetOk (fstWord p) (sndWord p)))
    (hSlice : ∀ x : Word, ∃ wA : Word, wA.length = mA.eval x.length ∧
      ∀ w t : Word, w.length = m.eval x.length → t.length = m.eval x.length + 2 →
        G_ge (fstWord wA) x w t =
          decide (natOfWord t ≤ uptoCount V x (m.eval x.length) (natOfWord w)))
    (L : Lang)
    (hL : ∀ x : Word, L x = targetOk x
      (wordOfFin (m.eval x.length + 2)
        ⟨countWitnesses V x (m.eval x.length), by
          have h1 := countWitnesses_le V x (m.eval x.length)
          have h2 : 2 ^ (m.eval x.length + 2) = 4 * 2 ^ m.eval x.length := by
            rw [Nat.pow_succ, Nat.pow_succ]; ring
          have h3 := Nat.two_pow_pos (m.eval x.length)
          omega⟩)) :
    InSigmaP2 L := by
  let mT : PolyExpr := PolyExpr.add m (PolyExpr.const 2)
  let recoverVal : Word → Word → Word → Word := fun x A w =>
    msbBinarySearchFst mT
      (fun ctx t => G_ge (fstWord (sndWord ctx)) (fstWord ctx) (sndWord (sndWord ctx)) t)
      (pairWord x (pairWord A w))
  have hrec_core : CorePolyTimeFn (fun p0 =>
      recoverVal (fstWord (fstWord p0)) (fstWord (sndWord (fstWord p0))) (sndWord p0)) := by
    have hmsb := core_msbBinarySearchFst mT
      (pred := fun ctx t => G_ge (fstWord (sndWord ctx)) (fstWord ctx) (sndWord (sndWord ctx)) t)
      hG_P
    exact (core_comp hmsb
      (core_pair (core_fst_of core_fst)
        (core_pair (core_fst_of (core_snd_of core_fst)) core_snd))).of_eq fun _ => rfl
  let Check : Word → Word → Word → Bool := fun x wA wU =>
    let A := fstWord wA
    let w0 := List.replicate (m.eval x.length) false
    let wMax := List.replicate (m.eval x.length) true
    let zeroT := List.replicate (m.eval x.length + 2) false
    let oneT := List.replicate (m.eval x.length + 1) false ++ [true]
    let baseVal := if V (pairWord x w0) then oneT else zeroT
    let baseOk := recoverVal x A w0 == baseVal
    let topOk := targetOk x (recoverVal x A wMax)
    let wNext := incFixedWord wU
    let curVal := recoverVal x A wU
    let expNext := if V (pairWord x wNext) then incFixedWord curVal else curVal
    let stepOk := wU.all id || (recoverVal x A wNext == expNext)
    baseOk && topOk && stepOk
  have hCheck_P : InP (fun p0 =>
      Check (fstWord (fstWord p0)) (sndWord (fstWord p0)) (sndWord p0)) := by
    have hx := core_fst_of core_fst
    have hwU := core_snd
    have hw0 : CorePolyTimeFn (fun p0 => List.replicate (m.eval (fstWord (fstWord p0)).length) false) :=
      (core_replicateFalse (core_polyExpr_of m hx)).of_eq fun _ => by simp only [List.length_replicate]
    have hwMax := core_polyExpr_of m hx
    have hwNext := core_comp core_incFixedWord hwU
    have hrec_at : ∀ fw : Word → Word, CorePolyTimeFn fw →
        CorePolyTimeFn (fun p0 =>
          recoverVal (fstWord (fstWord p0)) (fstWord (sndWord (fstWord p0))) (fw p0)) := by
      intro fw hfw
      exact (core_comp hrec_core (core_pair core_fst hfw)).of_eq fun p0 => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    have hzeroT : CorePolyTimeFn (fun p0 => List.replicate (m.eval (fstWord (fstWord p0)).length + 2) false) :=
      (core_replicateFalse (core_polyExpr_of mT hx)).of_eq fun _ => by
        simp only [mT, PolyExpr.eval, List.length_replicate]
    have honeT : CorePolyTimeFn (fun p0 =>
        List.replicate (m.eval (fstWord (fstWord p0)).length + 1) false ++ [true]) := by
      have hm1 : CorePolyTimeFn (fun p0 => List.replicate (m.eval (fstWord (fstWord p0)).length + 1) false) :=
        (core_replicateFalse (core_polyExpr_of (PolyExpr.add m (PolyExpr.const 1)) hx)).of_eq fun _ => by
          simp only [PolyExpr.eval, List.length_replicate]
      exact core_append hm1 (core_const [true])
    have hV0 := inP_comp hV (core_pair hx hw0)
    have hbaseVal := core_iteBool hV0 honeT hzeroT
    have hbaseOk := inP_eqWord (hrec_at _ hw0) hbaseVal
    have htopOk : InP (fun p0 => targetOk (fstWord (fstWord p0))
        (recoverVal (fstWord (fstWord p0)) (fstWord (sndWord (fstWord p0)))
          (List.replicate (m.eval (fstWord (fstWord p0)).length) true))) :=
      (inP_comp hTarget_P (core_pair hx (hrec_at _ hwMax))).of_eq fun p0 => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    have hcur := hrec_core
    have hnext := hrec_at _ hwNext
    have hVNext := inP_comp hV (core_pair hx hwNext)
    have hexpNext := core_iteBool hVNext (core_comp core_incFixedWord hcur) hcur
    have hallTrue : InP (fun p0 => (sndWord p0).all id) := by
      have hlenW : CorePolyTimeFn (fun p0 => List.replicate (sndWord p0).length true) :=
        core_comp (core_polyExpr PolyExpr.var) hwU
      refine (inP_eqWord hwU hlenW).of_eq fun p0 => ?_
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, List.all_eq_true, id_eq]
      constructor
      · intro heq b hb; rw [heq] at hb; exact List.eq_of_mem_replicate hb
      · intro hall; exact List.eq_replicate_iff.mpr ⟨rfl, hall⟩
    have hstepOk := inP_or hallTrue (inP_eqWord hnext hexpNext)
    exact (inP_and (inP_and hbaseOk htopOk) hstepOk).of_eq fun _ => rfl
  refine inSigmaP2_of_exists_forall mA m Check hCheck_P fun x => ?_
  rw [hL x]
  have hbound_c : ∀ n : Nat, uptoCount V x (m.eval x.length) n < 2 ^ (m.eval x.length + 2) := by
    intro n
    have h1 : uptoCount V x (m.eval x.length) n ≤ 2 ^ m.eval x.length := by
      unfold uptoCount
      calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin (2 ^ m.eval x.length))).card :=
            Finset.card_filter_le _ _
        _ = 2 ^ m.eval x.length := by simp
    have h2 : 2 ^ (m.eval x.length + 2) = 4 * 2 ^ m.eval x.length := by
      rw [Nat.pow_succ, Nat.pow_succ]; ring
    have h3 := Nat.two_pow_pos (m.eval x.length)
    omega
  constructor
  · -- Completeness: use the true oracle slice `wA` from `hSlice x`.
    intro hLx
    rcases hSlice x with ⟨wA, hwAlen, hG_true⟩
    refine ⟨wA, hwAlen, fun wU hwU => ?_⟩
    have hrec_exact : ∀ w : Word, w.length = m.eval x.length →
        recoverVal x (fstWord wA) w =
          wordOfFin (m.eval x.length + 2)
            ⟨uptoCount V x (m.eval x.length) (natOfWord w), hbound_c (natOfWord w)⟩ := by
      intro w hw
      have hmT_len : mT.eval (fstWord (pairWord x (pairWord (fstWord wA) w))).length =
          m.eval x.length + 2 := by
        simp only [mT, PolyExpr.eval, fstWord_pairWord]
      have h0 : G_ge (fstWord wA) x w (List.replicate (m.eval x.length + 2) false) = true := by
        rw [hG_true w _ hw List.length_replicate, natOfWord_replicate_false]
        simp
      have h1 : G_ge (fstWord wA) x w (List.replicate (m.eval x.length + 2) true) = false := by
        rw [hG_true w _ hw List.length_replicate, natOfWord_replicate_true]
        apply decide_eq_false
        have hc : uptoCount V x (m.eval x.length) (natOfWord w) ≤ 2 ^ m.eval x.length := by
          unfold uptoCount
          calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin (2 ^ m.eval x.length))).card :=
                Finset.card_filter_le _ _
            _ = 2 ^ m.eval x.length := by simp
        have h2 : 2 ^ (m.eval x.length + 2) = 4 * 2 ^ m.eval x.length := by
          rw [Nat.pow_succ, Nat.pow_succ]; ring
        have h3 := Nat.two_pow_pos (m.eval x.length)
        omega
      have hsp := msbBinarySearchFst_spec mT
        (fun ctx t => G_ge (fstWord (sndWord ctx)) (fstWord ctx) (sndWord (sndWord ctx)) t)
        (pairWord x (pairWord (fstWord wA) w))
        (by simpa only [fstWord_pairWord, sndWord_pairWord, mT, PolyExpr.eval] using h0)
        (by simpa only [fstWord_pairWord, sndWord_pairWord, mT, PolyExpr.eval] using h1)
      simp only [fstWord_pairWord, sndWord_pairWord, mT, PolyExpr.eval] at hsp
      rcases hsp with ⟨hvlen, hvt, hvlt, hvinc⟩
      set v := recoverVal x (fstWord wA) w
      have hvt' : natOfWord v ≤ uptoCount V x (m.eval x.length) (natOfWord w) := by
        have hv1 := hG_true w v hw hvlen
        rw [hvt] at hv1
        exact of_decide_eq_true hv1.symm
      have hvinc' : ¬ (natOfWord v + 1 ≤ uptoCount V x (m.eval x.length) (natOfWord w)) := by
        have hv2 := hG_true w (incFixedWord v) hw (by rw [incFixedWord_length, hvlen])
        rw [hvinc, natOfWord_incFixedWord, hvlen, Nat.mod_eq_of_lt hvlt] at hv2
        exact of_decide_eq_false hv2.symm
      have hnat_eq : natOfWord v = uptoCount V x (m.eval x.length) (natOfWord w) := by omega
      have e := wordOfFin_finOfWord (m.eval x.length + 2) v hvlen
      rw [← e]; congr 1; apply Fin.ext
      simpa only [finOfWord] using hnat_eq
    simp only [Check, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hrec_exact _ List.length_replicate]
      have h0val : uptoCount V x (m.eval x.length) 0 =
          if V (pairWord x (List.replicate (m.eval x.length) false)) = true then 1 else 0 := by
        rw [uptoCount_zero, wordOfFin_zero]
      cases hVb : V (pairWord x (List.replicate (m.eval x.length) false))
      · simp only [hVb, Bool.false_eq_true, ↓reduceIte] at h0val ⊢
        have e := wordOfFin_finOfWord (m.eval x.length + 2)
          (List.replicate (m.eval x.length + 2) false) List.length_replicate
        rw [← e]; congr 1; apply Fin.ext
        simp only [Fin.val_mk, finOfWord, natOfWord_replicate_false, h0val]
      · simp only [hVb, ↓reduceIte] at h0val ⊢
        have hlen1 : (List.replicate (m.eval x.length + 1) false ++ [true]).length =
            m.eval x.length + 2 := by simp
        have e := wordOfFin_finOfWord (m.eval x.length + 2)
          (List.replicate (m.eval x.length + 1) false ++ [true]) hlen1
        rw [← e]; congr 1; apply Fin.ext
        have hnat1 : natOfWord [true] = 1 := by decide
        simp only [Fin.val_mk, finOfWord, natOfWord_append, natOfWord_replicate_false, Nat.zero_mul,
          Nat.zero_add, h0val, hnat1]
    · rw [hrec_exact _ List.length_replicate]
      have htop : uptoCount V x (m.eval x.length)
          (natOfWord (List.replicate (m.eval x.length) true)) =
          countWitnesses V x (m.eval x.length) := by
        rw [natOfWord_replicate_true, uptoCount_top]
      have hfin : (⟨uptoCount V x (m.eval x.length)
            (natOfWord (List.replicate (m.eval x.length) true)),
            hbound_c (natOfWord (List.replicate (m.eval x.length) true))⟩ :
            Fin (2 ^ (m.eval x.length + 2))) =
          ⟨countWitnesses V x (m.eval x.length), by
            rw [← htop]; exact hbound_c _⟩ := Fin.ext htop
      rw [hfin]; exact hLx
    · by_cases hall : wU.all id = true
      · exact Or.inl hall
      · right
        have hwlt : natOfWord wU + 1 < 2 ^ m.eval x.length := by
          have hlt := natOfWord_lt wU; rw [hwU] at hlt
          by_contra hge
          have hval : natOfWord wU = 2 ^ m.eval x.length - 1 := by omega
          have hrep : wU = List.replicate (m.eval x.length) true := by
            have e1 := wordOfFin_finOfWord (m.eval x.length) wU hwU
            have e2 := wordOfFin_finOfWord (m.eval x.length) (List.replicate (m.eval x.length) true)
              List.length_replicate
            rw [← e1, ← e2]; congr 1; apply Fin.ext
            simp [finOfWord, hval, natOfWord_replicate_true]
          rw [hrep] at hall; exact hall (by simp)
        rw [hrec_exact (incFixedWord wU) (by rw [incFixedWord_length, hwU]), hrec_exact wU hwU]
        have hword_inc : wordOfFin (m.eval x.length) ⟨natOfWord wU + 1, hwlt⟩ = incFixedWord wU := by
          have e := wordOfFin_finOfWord (m.eval x.length) (incFixedWord wU)
            (by rw [incFixedWord_length, hwU])
          rw [← e]; congr 1; apply Fin.ext
          simp only [finOfWord, natOfWord_incFixedWord]; rw [hwU, Nat.mod_eq_of_lt hwlt]
        have hsucc : uptoCount V x (m.eval x.length) (natOfWord (incFixedWord wU)) =
            uptoCount V x (m.eval x.length) (natOfWord wU) +
              if V (pairWord x (incFixedWord wU)) = true then 1 else 0 := by
          rw [natOfWord_incFixedWord, hwU, Nat.mod_eq_of_lt hwlt,
            uptoCount_succ V x (m.eval x.length) (natOfWord wU) hwlt, hword_inc]
        cases hVb : V (pairWord x (incFixedWord wU))
        · simp only [hVb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsucc ⊢
          congr 1; exact Fin.ext hsucc
        · simp only [hVb, ↓reduceIte] at hsucc ⊢
          have hlt2 : uptoCount V x (m.eval x.length) (natOfWord wU) + 1 < 2 ^ (m.eval x.length + 2) := by
            rw [← hsucc]; exact hbound_c _
          have e := wordOfFin_finOfWord (m.eval x.length + 2)
            (incFixedWord (wordOfFin (m.eval x.length + 2)
              ⟨uptoCount V x (m.eval x.length) (natOfWord wU), hbound_c (natOfWord wU)⟩))
            (by rw [incFixedWord_length, wordOfFin_length])
          rw [← e]; congr 1; apply Fin.ext
          simp only [Fin.val_mk, finOfWord]
          rw [hsucc, natOfWord_incFixedWord, wordOfFin_length, natOfWord_wordOfFin,
            Nat.mod_eq_of_lt hlt2]
  · -- Soundness: induct `n = 0 .. 2^(m(|x|)) - 1` along `wordOfFin (m(|x|))`.
    rintro ⟨wA, _, hall⟩
    have hind : ∀ (n : Nat) (hn : n < 2 ^ m.eval x.length),
        recoverVal x (fstWord wA) (wordOfFin (m.eval x.length) ⟨n, hn⟩) =
          wordOfFin (m.eval x.length + 2)
            ⟨uptoCount V x (m.eval x.length) n, hbound_c n⟩ := by
      intro n
      induction n with
      | zero =>
          intro hn
          have hc0 := hall (List.replicate (m.eval x.length) false) List.length_replicate
          simp only [Check, Bool.and_eq_true, beq_iff_eq] at hc0
          rw [wordOfFin_zero, hc0.1.1]
          have h0val : uptoCount V x (m.eval x.length) 0 =
              if V (pairWord x (List.replicate (m.eval x.length) false)) = true then 1 else 0 := by
            rw [uptoCount_zero, wordOfFin_zero]
          cases hVb : V (pairWord x (List.replicate (m.eval x.length) false))
          · simp only [hVb, Bool.false_eq_true, ↓reduceIte] at h0val ⊢
            have e := wordOfFin_finOfWord (m.eval x.length + 2)
              (List.replicate (m.eval x.length + 2) false) List.length_replicate
            rw [← e]; congr 1; apply Fin.ext
            simp only [Fin.val_mk, finOfWord, natOfWord_replicate_false, h0val]
          · simp only [hVb, ↓reduceIte] at h0val ⊢
            have hlen1 : (List.replicate (m.eval x.length + 1) false ++ [true]).length =
                m.eval x.length + 2 := by simp
            have e := wordOfFin_finOfWord (m.eval x.length + 2)
              (List.replicate (m.eval x.length + 1) false ++ [true]) hlen1
            rw [← e]; congr 1; apply Fin.ext
            have hnat1 : natOfWord [true] = 1 := by decide
            simp only [Fin.val_mk, finOfWord, natOfWord_append, natOfWord_replicate_false, Nat.zero_mul,
              Nat.zero_add, h0val, hnat1]
      | succ n ih =>
          intro hn
          have hn' : n < 2 ^ m.eval x.length := by omega
          let wn := wordOfFin (m.eval x.length) ⟨n, hn'⟩
          have hwn_len : wn.length = m.eval x.length := wordOfFin_length _ _
          have hcn := hall wn hwn_len
          simp only [Check, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcn
          have hnotall : wn.all id ≠ true := by
            intro ha
            have hrep : wn = List.replicate (m.eval x.length) true :=
              List.eq_replicate_iff.mpr ⟨hwn_len, by simpa using ha⟩
            have hnv : natOfWord wn = 2 ^ m.eval x.length - 1 := by
              rw [hrep, natOfWord_replicate_true]
            have hnv2 : natOfWord wn = n := natOfWord_wordOfFin _ _
            omega
          have hstep := hcn.2.resolve_left hnotall
          have hinc_eq : incFixedWord wn = wordOfFin (m.eval x.length) ⟨n + 1, hn⟩ := by
            have e := wordOfFin_finOfWord (m.eval x.length) (incFixedWord wn)
              (by rw [incFixedWord_length, hwn_len])
            rw [← e]; congr 1; apply Fin.ext
            simp only [finOfWord, natOfWord_incFixedWord, hwn_len, wn, natOfWord_wordOfFin,
              Nat.mod_eq_of_lt hn]
          rw [hinc_eq, ih hn'] at hstep
          rw [hstep]
          have hsucc := uptoCount_succ V x (m.eval x.length) n hn
          cases hVb : V (pairWord x (wordOfFin (m.eval x.length) ⟨n + 1, hn⟩))
          · simp only [hVb, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hsucc ⊢
            congr 1; exact Fin.ext hsucc.symm
          · simp only [hVb, ↓reduceIte] at hsucc ⊢
            have hlt2 : uptoCount V x (m.eval x.length) n + 1 < 2 ^ (m.eval x.length + 2) := by
              rw [← hsucc]; exact hbound_c _
            have e := wordOfFin_finOfWord (m.eval x.length + 2)
              (incFixedWord (wordOfFin (m.eval x.length + 2)
                ⟨uptoCount V x (m.eval x.length) n, hbound_c n⟩))
              (by rw [incFixedWord_length, wordOfFin_length])
            rw [← e]; congr 1; apply Fin.ext
            simp only [finOfWord, natOfWord_incFixedWord, wordOfFin_length, natOfWord_wordOfFin]
            rw [Nat.mod_eq_of_lt hlt2, hsucc]
    have htop_idx : 2 ^ m.eval x.length - 1 < 2 ^ m.eval x.length := by
      have := Nat.two_pow_pos (m.eval x.length); omega
    have htop_word : wordOfFin (m.eval x.length) ⟨2 ^ m.eval x.length - 1, htop_idx⟩ =
        List.replicate (m.eval x.length) true := by
      have e := wordOfFin_finOfWord (m.eval x.length) (List.replicate (m.eval x.length) true)
        List.length_replicate
      rw [← e]; congr 1; apply Fin.ext
      simp [finOfWord, natOfWord_replicate_true]
    have hrec_top := hind (2 ^ m.eval x.length - 1) htop_idx
    rw [htop_word] at hrec_top
    have htop_fin : (⟨uptoCount V x (m.eval x.length) (2 ^ m.eval x.length - 1),
          hbound_c (2 ^ m.eval x.length - 1)⟩ : Fin (2 ^ (m.eval x.length + 2))) =
        ⟨countWitnesses V x (m.eval x.length), by
          rw [← uptoCount_top]; exact hbound_c _⟩ := Fin.ext (uptoCount_top V x _)
    rw [htop_fin] at hrec_top
    have hchk := hall (List.replicate (m.eval x.length) true) List.length_replicate
    simp only [Check, Bool.and_eq_true] at hchk
    simpa only [hrec_top] using hchk.1.2

/-- Exact witness-count realization helper: given `m : PolyExpr` and `V ∈ InP`, constructs a
polynomial-time verifier `V'` on witness length `m(|z|) + 3` whose accepting witness count on
`z = pairWord (pairWord x w) t` equals `uptoCount V x (m(|x|)) (natOfWord w) + (2^(m(|z|)+2) -
natOfWord t)` when `|w| = m(|x|)` and `|t| = m(|x|) + 2`, and `1` otherwise. -/
theorem exists_upto_shifted_verifier (m : PolyExpr) {V : Lang} (hV : InP V) :
    ∃ V' : Lang, InP V' ∧
      ∀ z : Word,
        let x := fstWord (fstWord z)
        let w := sndWord (fstWord z)
        let t := sndWord z
        let M := m.eval z.length + 2
        countWitnesses V' z (M + 1) =
          if w.length = m.eval x.length ∧ t.length = m.eval x.length + 2 then
            uptoCount V x (m.eval x.length) (natOfWord w) + (2 ^ M - natOfWord t)
          else 1 := by
  let V' : Lang := fun p =>
    let z := fstWord p
    let y := sndWord p
    let x := fstWord (fstWord z)
    let w := sndWord (fstWord z)
    let t := sndWord z
    let mx := m.eval x.length
    let M := m.eval z.length + 2
    let valid := decide (w.length = mx) && decide (t.length = mx + 2)
    let b0 := y.headD false
    let lo := y.tail
    if valid then
      if !b0 then
        let pref := lo.take mx
        let pad := lo.drop mx
        pad.all (fun b => !b) && lexLeWord pref w && V (pairWord x pref)
      else
        let tPad := List.replicate (M - (mx + 2)) false ++ t
        lexLeWord tPad lo
    else
      !b0 && lo.all (fun b => !b)
  have hV'_inP : InP V' := by
    have hz := core_fst
    have hy := core_snd
    have hxw := core_fst_of hz
    have hx := core_fst_of hxw
    have hw := core_snd_of hxw
    have ht := core_snd_of hz
    have hmx := core_polyExpr_of m hx
    have hmx2 := core_polyExpr_of (PolyExpr.add m (PolyExpr.const 2)) hx
    have hM := core_polyExpr_of (PolyExpr.add m (PolyExpr.const 2)) hz
    have hlenW : InP (fun p => decide ((sndWord (fstWord (fstWord p))).length =
        m.eval (fstWord (fstWord (fstWord p))).length)) :=
      (inP_lenEq hw hmx).of_eq fun p => by
        simp only [List.length_replicate]; apply Bool.eq_iff_iff.mpr; simp
    have hlenT : InP (fun p => decide ((sndWord (fstWord p)).length =
        m.eval (fstWord (fstWord (fstWord p))).length + 2)) :=
      (inP_lenEq ht hmx2).of_eq fun p => by
        simp only [PolyExpr.eval, List.length_replicate]; apply Bool.eq_iff_iff.mpr; simp
    have hvalid := inP_and hlenW hlenT
    have hb0 := core_headBool hy
    have hlo := core_tailW_of hy
    have hpref : CorePolyTimeFn (fun p => (sndWord p).tail.take
        (m.eval (fstWord (fstWord (fstWord p))).length)) := by
      simpa only [List.length_replicate] using core_take hlo hmx
    have hpad : CorePolyTimeFn (fun p => (sndWord p).tail.drop
        (m.eval (fstWord (fstWord (fstWord p))).length)) := by
      simpa only [List.length_replicate] using core_drop hlo hmx
    have hbranch0 := inP_and (inP_and (inP_comp core_allFalse hpad) (core_lexLeWord hpref hw))
      (inP_comp hV (core_pair hx hpref))
    have hdiffBud : CorePolyTimeFn (fun p =>
        (List.replicate (m.eval (fstWord p).length + 2) true).drop
          (m.eval (fstWord (fstWord (fstWord p))).length + 2)) := by
      simpa only [PolyExpr.eval, List.length_replicate] using core_drop hM hmx2
    have htPad : CorePolyTimeFn (fun p =>
        List.replicate (m.eval (fstWord p).length + 2 -
          (m.eval (fstWord (fstWord (fstWord p))).length + 2)) false ++ sndWord (fstWord p)) := by
      have hrep := core_replicateFalse hdiffBud
      exact (core_append hrep ht).of_eq fun p => by
        simp only [List.length_drop, List.length_replicate]
    have hbranch1 := core_lexLeWord htPad hlo
    have hvalidBody := inP_ite (inP_not hb0) hbranch0 hbranch1
    have hinvBody := inP_and (inP_not hb0) (inP_comp core_allFalse hlo)
    exact (inP_ite hvalid hvalidBody hinvBody).of_eq fun _ => rfl
  refine ⟨V', hV'_inP, fun z => ?_⟩
  dsimp only
  set x := fstWord (fstWord z)
  set w := sndWord (fstWord z)
  set t := sndWord z
  set mx := m.eval x.length
  set M := m.eval z.length + 2
  have hx_le_z : x.length ≤ z.length :=
    Nat.le_trans (fstWord_length_le (fstWord z)) (fstWord_length_le z)
  have hmx_le : mx ≤ m.eval z.length := m.mono hx_le_z
  unfold countWitnesses
  have hM1 : M + 1 = 1 + M := by omega
  rw [hM1]
  let P : Fin (2 ^ 1) → Fin (2 ^ M) → Bool := fun j i =>
    V' (pairWord z (wordOfFin 1 j ++ wordOfFin M i))
  have hsplit : (Finset.univ.filter (fun idx : Fin (2 ^ (1 + M)) =>
        V' (pairWord z (wordOfFin (1 + M) idx)) = true)).card =
      (Finset.univ.filter (fun pr : Fin (2 ^ 1) × Fin (2 ^ M) => P pr.1 pr.2 = true)).card := by
    have h := card_filter_splitFinPow 1 M P
    rw [← h]
    congr 1; ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, wordOfFin_splitFinPow]
  rw [hsplit]
  have hw1_0 : wordOfFin 1 ⟨0, by decide⟩ = [false] := by decide
  have hw1_1 : wordOfFin 1 ⟨1, by decide⟩ = [true] := by decide
  by_cases hval : w.length = mx ∧ t.length = mx + 2
  · simp only [hval.1, hval.2, and_self, ↓reduceIte]
    have hvalB : (decide (w.length = mx) && decide (t.length = mx + 2)) = true := by
      simp [hval.1, hval.2]
    have hP0_eq : ∀ i : Fin (2 ^ M),
        P ⟨0, by decide⟩ i =
          (((wordOfFin M i).drop mx).all (fun b => !b) &&
            lexLeWord ((wordOfFin M i).take mx) w &&
            V (pairWord x ((wordOfFin M i).take mx))) := by
      intro i
      change V' (pairWord z (wordOfFin 1 ⟨0, by decide⟩ ++ wordOfFin M i)) = _
      rw [hw1_0]
      simp only [V', fstWord_pairWord, sndWord_pairWord, List.singleton_append,
        List.headD_cons, List.tail_cons]
      change (if (decide (w.length = mx) && decide (t.length = mx + 2)) = true then _ else _) = _
      rw [hvalB]; rfl
    have hP1_eq : ∀ i : Fin (2 ^ M),
        P ⟨1, by decide⟩ i =
          lexLeWord (List.replicate (M - (mx + 2)) false ++ t) (wordOfFin M i) := by
      intro i
      change V' (pairWord z (wordOfFin 1 ⟨1, by decide⟩ ++ wordOfFin M i)) = _
      rw [hw1_1]
      simp only [V', fstWord_pairWord, sndWord_pairWord, List.singleton_append,
        List.headD_cons, List.tail_cons]
      change (if (decide (w.length = mx) && decide (t.length = mx + 2)) = true then _ else _) = _
      rw [hvalB]; rfl
    let A0 : Finset (Fin (2 ^ 1) × Fin (2 ^ M)) :=
      Finset.univ.filter (fun pr => pr.1.val = 0 ∧ P pr.1 pr.2 = true)
    let A1 : Finset (Fin (2 ^ 1) × Fin (2 ^ M)) :=
      Finset.univ.filter (fun pr => pr.1.val = 1 ∧ P pr.1 pr.2 = true)
    have hunion : Finset.univ.filter (fun pr : Fin (2 ^ 1) × Fin (2 ^ M) => P pr.1 pr.2 = true) =
        A0 ∪ A1 := by
      ext pr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, A0, A1]
      have hlt : pr.1.val < 2 := pr.1.isLt
      constructor
      · intro hP
        by_cases h0 : pr.1.val = 0
        · exact Or.inl ⟨h0, hP⟩
        · exact Or.inr ⟨by omega, hP⟩
      · rintro (⟨_, hP⟩ | ⟨_, hP⟩) <;> exact hP
    have hdisj : Disjoint A0 A1 := by
      rw [Finset.disjoint_left]
      intro pr h0 h1
      simp only [A0, A1, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hcard0 : A0.card = uptoCount V x mx (natOfWord w) := by
      unfold uptoCount
      refine Finset.card_bij
        (fun pr _ => finOfWord mx ((wordOfFin M pr.2).take mx) (by simp [List.length_take]; omega))
        ?_ ?_ ?_
      · intro pr hpr
        simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and] at hpr
        have hj0 : pr.1 = ⟨0, by decide⟩ := Fin.ext hpr.1
        have hP0 := hpr.2
        rw [hj0, hP0_eq, Bool.and_eq_true, Bool.and_eq_true] at hP0
        rcases hP0 with ⟨⟨_, hlex⟩, hVok⟩
        have hle_nat : natOfWord ((wordOfFin M pr.2).take mx) ≤ natOfWord w :=
          (lexLeWord_iff_natOfWord_le (by simp [List.length_take, hval.1]; omega)).mp hlex
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by simpa only [finOfWord] using hle_nat, by simpa only [wordOfFin_finOfWord] using hVok⟩
      · intro pr₁ h₁ pr₂ h₂ heq
        simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        have hj1 : pr₁.1 = ⟨0, by decide⟩ := Fin.ext h₁.1
        have hj2 : pr₂.1 = ⟨0, by decide⟩ := Fin.ext h₂.1
        have hP1 := h₁.2
        have hP2 := h₂.2
        rw [hj1, hP0_eq, Bool.and_eq_true, Bool.and_eq_true] at hP1
        rw [hj2, hP0_eq, Bool.and_eq_true, Bool.and_eq_true] at hP2
        have ht_eq : (wordOfFin M pr₁.2).take mx = (wordOfFin M pr₂.2).take mx := by
          have := congrArg (wordOfFin mx) heq
          simpa only [wordOfFin_finOfWord] using this
        have hd1 : (wordOfFin M pr₁.2).drop mx = List.replicate (M - mx) false := by
          have hbeq := (beq_replicate_false_eq_allFalse ((wordOfFin M pr₁.2).drop mx)).symm
          rw [hP1.1.1] at hbeq
          have hlen_d : ((wordOfFin M pr₁.2).drop mx).length = M - mx := by simp
          rw [hlen_d] at hbeq
          exact beq_iff_eq.mp hbeq.symm
        have hd2 : (wordOfFin M pr₂.2).drop mx = List.replicate (M - mx) false := by
          have hbeq := (beq_replicate_false_eq_allFalse ((wordOfFin M pr₂.2).drop mx)).symm
          rw [hP2.1.1] at hbeq
          have hlen_d : ((wordOfFin M pr₂.2).drop mx).length = M - mx := by simp
          rw [hlen_d] at hbeq
          exact beq_iff_eq.mp hbeq.symm
        have hwf : wordOfFin M pr₁.2 = wordOfFin M pr₂.2 := by
          rw [← List.take_append_drop mx (wordOfFin M pr₁.2),
              ← List.take_append_drop mx (wordOfFin M pr₂.2), ht_eq, hd1, hd2]
        exact Prod.ext (by rw [hj1, hj2]) (wordOfFin_inj hwf)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        let wfull := wordOfFin mx i ++ List.replicate (M - mx) false
        have hwfull_len : wfull.length = M := by simp [wfull]; omega
        let idx := finOfWord M wfull hwfull_len
        have htake : (wordOfFin M idx).take mx = wordOfFin mx i := by
          simp only [idx, wordOfFin_finOfWord, wfull]
          exact List.take_left' (wordOfFin_length mx i)
        have hdrop : (wordOfFin M idx).drop mx = List.replicate (M - mx) false := by
          simp only [idx, wordOfFin_finOfWord, wfull]
          exact List.drop_left' (wordOfFin_length mx i)
        refine ⟨(⟨0, by decide⟩, idx), ?_, ?_⟩
        · simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hP0_eq, hdrop, htake, Bool.and_eq_true, Bool.and_eq_true]
          refine ⟨⟨by simp, ?_⟩, hi.2⟩
          rw [lexLeWord_iff_natOfWord_le (by simp [hval.1]), natOfWord_wordOfFin]
          exact hi.1
        · apply Fin.ext; simp only [finOfWord, htake, natOfWord_wordOfFin]
    have hcard1 : A1.card = 2 ^ M - natOfWord t := by
      have ht_lt : natOfWord t < 2 ^ M := by
        have h1 := natOfWord_lt t
        rw [hval.2] at h1
        have h2 : 2 ^ (mx + 2) ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hcard_Ico : (Finset.Ico (natOfWord t) (2 ^ M)).card = 2 ^ M - natOfWord t :=
        Nat.card_Ico _ _
      rw [← hcard_Ico]
      refine Finset.card_bij (fun pr _ => pr.2.val) ?_ ?_ ?_
      · intro pr hpr
        simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and] at hpr
        have hj1 : pr.1 = ⟨1, by decide⟩ := Fin.ext hpr.1
        have hP1 := hpr.2
        rw [hj1, hP1_eq] at hP1
        have hlen_tPad : (List.replicate (M - (mx + 2)) false ++ t).length = M := by
          simp [hval.2]; omega
        have hle := (lexLeWord_iff_natOfWord_le (by rw [hlen_tPad, wordOfFin_length])).mp hP1
        rw [natOfWord_append, natOfWord_replicate_false, Nat.zero_mul, Nat.zero_add,
          natOfWord_wordOfFin] at hle
        exact Finset.mem_Ico.mpr ⟨hle, pr.2.isLt⟩
      · intro pr₁ h₁ pr₂ h₂ heq
        simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext heq)
      · intro k hk
        rw [Finset.mem_Ico] at hk
        refine ⟨(⟨1, by decide⟩, ⟨k, hk.2⟩), ?_, rfl⟩
        simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hP1_eq]
        have hlen_tPad : (List.replicate (M - (mx + 2)) false ++ t).length = M := by
          simp [hval.2]; omega
        rw [lexLeWord_iff_natOfWord_le (by rw [hlen_tPad, wordOfFin_length]),
          natOfWord_append, natOfWord_replicate_false, Nat.zero_mul, Nat.zero_add,
          natOfWord_wordOfFin]
        exact hk.1
    rw [hcard0, hcard1]
  · simp only [hval, ↓reduceIte]
    have hvalidF : (decide (w.length = mx) && decide (t.length = mx + 2)) = false := by
      rw [Bool.eq_false_iff]; intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact hval h
    have hP0_inv : ∀ i : Fin (2 ^ M),
        P ⟨0, by decide⟩ i = (wordOfFin M i).all (fun b => !b) := by
      intro i
      change V' (pairWord z (wordOfFin 1 ⟨0, by decide⟩ ++ wordOfFin M i)) = _
      rw [hw1_0]
      simp only [V', fstWord_pairWord, sndWord_pairWord, List.singleton_append,
        List.headD_cons, List.tail_cons]
      change (if (decide (w.length = mx) && decide (t.length = mx + 2)) = true then _ else _) = _
      rw [hvalidF]; simp
    have hP1_inv : ∀ i : Fin (2 ^ M), P ⟨1, by decide⟩ i = false := by
      intro i
      change V' (pairWord z (wordOfFin 1 ⟨1, by decide⟩ ++ wordOfFin M i)) = _
      rw [hw1_1]
      simp only [V', fstWord_pairWord, sndWord_pairWord, List.singleton_append,
        List.headD_cons, List.tail_cons]
      change (if (decide (w.length = mx) && decide (t.length = mx + 2)) = true then _ else _) = _
      rw [hvalidF]; simp
    have hsing : Finset.univ.filter (fun pr : Fin (2 ^ 1) × Fin (2 ^ M) => P pr.1 pr.2 = true) =
        {(⟨0, by decide⟩, ⟨0, Nat.two_pow_pos M⟩)} := by
      ext pr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hP
        have h1 : pr.1.val = 0 ∨ pr.1.val = 1 := by have := pr.1.isLt; omega
        rcases h1 with h0 | h1
        · have hj0 : pr.1 = ⟨0, by decide⟩ := Fin.ext h0
          rw [hj0, hP0_inv, allFalse_wordOfFin_iff] at hP
          exact Prod.ext hj0 (Fin.ext hP)
        · have hj1 : pr.1 = ⟨1, by decide⟩ := Fin.ext h1
          rw [hj1, hP1_inv] at hP
          cases hP
      · rintro rfl
        rw [hP0_inv, allFalse_wordOfFin_iff]
    rw [hsing, Finset.card_singleton]

/-- Threshold language `uptoGeLang m V (pairWord (pairWord x w) t)` deciding `|w| = m(|x|) ∧
|t| = m(|x|) + 2 ∧ natOfWord t ≤ uptoCount V x (m(|x|)) (natOfWord w)`. -/
def uptoGeLang (m : PolyExpr) (V : Lang) (z : Word) : Bool :=
  decide ((sndWord (fstWord z)).length = m.eval (fstWord (fstWord z)).length ∧
    (sndWord z).length = m.eval (fstWord (fstWord z)).length + 2 ∧
    natOfWord (sndWord z) ≤
      uptoCount V (fstWord (fstWord z)) (m.eval (fstWord (fstWord z)).length)
        (natOfWord (sndWord (fstWord z))))

/-- `uptoGeLang m V` belongs to `InPP` whenever `V ∈ InP`. -/
theorem uptoGeLang_in_pp (m : PolyExpr) {V : Lang} (hV : InP V) :
    InPP (uptoGeLang m V) := by
  rcases exists_upto_shifted_verifier m hV with ⟨V', hV', hcount⟩
  refine ⟨PolyExpr.add m (PolyExpr.const 3), V', hV', fun z => ?_⟩
  have hM : (PolyExpr.add m (PolyExpr.const 3)).eval z.length = (m.eval z.length + 2) + 1 := by
    simp [PolyExpr.eval]
  rw [hM, hcount z]
  unfold uptoGeLang
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  set x := fstWord (fstWord z)
  set w := sndWord (fstWord z)
  set t := sndWord z
  set mx := m.eval x.length
  set M := m.eval z.length + 2
  have hx_le : x.length ≤ z.length :=
    Nat.le_trans (fstWord_length_le (fstWord z)) (fstWord_length_le z)
  have hmx_le : mx ≤ m.eval z.length := m.mono hx_le
  by_cases hval : w.length = mx ∧ t.length = mx + 2
  · simp only [hval, true_and, ↓reduceIte]
    have ht_lt : natOfWord t < 2 ^ M := by
      have h1 := natOfWord_lt t; rw [hval.2] at h1
      have h2 : 2 ^ (mx + 2) ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hpow : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [Nat.pow_succ]; ring
    dsimp only [M] at hpow ht_lt ⊢
    rw [hpow]
    omega
  · simp only [hval, ↓reduceIte]
    have h4 : 4 ≤ 2 ^ M := by
      have : 2 ^ 2 ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    rw [Nat.pow_succ]
    constructor
    · rintro ⟨hw, ht, _⟩; exact absurd ⟨hw, ht⟩ hval
    · intro h; omega

/-- For every `k : Nat`, if `PP` has a `k`-bounded truth-table hard sparse set `S`, then
`PP ⊆ Σ_2^P`. -/
theorem ol93_pp_btt_sparse_in_sigma2
    (k : Nat) {S : Lang} (hS : IsSparse S)
    (hHard : ∀ L : Lang, InPP L → ReducesBTT k L S) :
    ∀ L : Lang, InPP L → InSigmaP2 L := by
  intro L hL
  rcases hL with ⟨m, V, hV, hLspec⟩
  rcases hS.exists_upto_finset with ⟨cS, dS, hSfin⟩
  rcases hHard (uptoGeLang m V) (uptoGeLang_in_pp m hV) with ⟨qs, tt, hqCore, httCore, hqSpec⟩
  rcases exists_poly_bound_fin hqCore with ⟨cq, dq, hqBound⟩
  let mT : PolyExpr := PolyExpr.add m (PolyExpr.const 2)
  let lenPairP : PolyExpr := PolyExpr.add
    (PolyExpr.add (PolyExpr.mul (PolyExpr.const 2) (PolyExpr.pairLen m)) mT) (PolyExpr.const 1)
  let qBoundP : PolyExpr := (PolyExpr.monomial cq dq).comp lenPairP
  let sCardP : PolyExpr := (PolyExpr.monomial cS dS).comp qBoundP
  let mA : PolyExpr := PolyExpr.add
    (PolyExpr.mul (PolyExpr.const 2)
      (PolyExpr.mul sCardP (PolyExpr.add (PolyExpr.mul (PolyExpr.const 2) qBoundP) (PolyExpr.const 1))))
    (PolyExpr.const 2)
  have hqLen : ∀ (x w t : Word) (i : Fin k), w.length = m.eval x.length →
      t.length = m.eval x.length + 2 →
      (qs i (pairWord (pairWord x w) t)).length ≤ qBoundP.eval x.length := by
    intro x w t i hw ht
    have h1 := hqBound (pairWord (pairWord x w) t) i
    have h2 : (pairWord (pairWord x w) t).length ≤ lenPairP.eval x.length := by
      rw [pairWord_length, pairWord_length]
      simp only [lenPairP, mT, PolyExpr.eval, PolyExpr.eval_pairLen]; omega
    have h3 : cq * ((pairWord (pairWord x w) t).length + 1) ^ dq ≤ qBoundP.eval x.length := by
      simp only [qBoundP, PolyExpr.eval_comp, PolyExpr.eval_monomial]
      exact Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by omega) dq)
    omega
  let G_ge : Word → Word → Word → Word → Bool := fun A x w t =>
    evalCandOracle k qs tt A (pairWord (pairWord x w) t)
  have hG_P : InP (fun p => G_ge (fstWord (sndWord (fstWord p))) (fstWord (fstWord p))
      (sndWord (sndWord (fstWord p))) (sndWord p)) := by
    have hEv := inP_evalCandOracle k hqCore httCore
    exact (inP_comp hEv
      (core_pair (core_fst_of (core_snd_of core_fst))
        (core_pair (core_pair (core_fst_of core_fst) (core_snd_of (core_snd_of core_fst)))
          core_snd))).of_eq fun p => by
      simp only [G_ge, fstWord_pairWord, sndWord_pairWord]
  -- Threshold word of length `m(|x|) + 2` encoding `⌈2^(m(|x|)) / 2⌉`: `[false, true]` if `m = 0`,
  -- else `[false, false, true] ++ replicate (m(|x|) - 1) false`.
  let threshWord : Word → Word := fun x =>
    let bud := List.replicate (m.eval x.length) true
    if bud.isEmpty then [false, true]
    else [false, false, true] ++ List.replicate bud.tail.length false
  have hthresh_core : CorePolyTimeFn threshWord := by
    have hbud := core_polyExpr m
    exact (core_iteBool (core_isNil_of hbud) (core_const [false, true])
      (core_append (core_const [false, false, true])
        (core_replicateFalse (core_tailW_of hbud)))).of_eq fun _ => rfl
  let targetOk : Word → Word → Bool := fun x v => lexLeWord (threshWord x) v
  have hTarget_P : InP (fun p => targetOk (fstWord p) (sndWord p)) :=
    core_lexLeWord (core_comp hthresh_core core_fst) core_snd
  refine ol93_uptoCount_sigma2_of_pred m mA hV G_ge hG_P targetOk hTarget_P ?_ L ?_
  · intro x
    rcases hSfin (qBoundP.eval x.length) with ⟨T, hTmem, hTcard⟩
    have hTcard_le : T.card ≤ sCardP.eval x.length := by
      simpa only [sCardP, PolyExpr.eval_comp, PolyExpr.eval_monomial] using hTcard
    rcases exists_padded_oracle_word hTcard_le (fun q hq => ((hTmem q).mp hq).1) with
      ⟨wA, hwAlen, hAfst⟩
    refine ⟨wA, by simpa only [mA, PolyExpr.eval] using hwAlen, fun w t hw ht => ?_⟩
    rw [hAfst]
    have h1 : G_ge (encodeWordList T.toList) x w t =
        evalTTWord k (tt (pairWord (pairWord x w) t))
          (fun i => S (qs i (pairWord (pairWord x w) t))) := by
      refine evalCandOracle_eq_true_oracle fun i => ?_
      rw [Finset.mem_toList, hTmem]
      exact ⟨fun h => h.2, fun hS => ⟨hqLen x w t i hw ht, hS⟩⟩
    rw [h1, ← hqSpec (pairWord (pairWord x w) t)]
    simp only [uptoGeLang, fstWord_pairWord, sndWord_pairWord, hw, ht, true_and]
  · intro x
    rw [hLspec x]
    apply Bool.eq_iff_iff.mpr
    simp only [targetOk, decide_eq_true_eq]
    by_cases hm0 : m.eval x.length = 0
    · have hth : threshWord x = [false, true] := by simp [threshWord, hm0]
      have hlen_th : (threshWord x).length = m.eval x.length + 2 := by rw [hth, hm0]; rfl
      rw [lexLeWord_iff_natOfWord_le (by rw [hlen_th, wordOfFin_length]), natOfWord_wordOfFin, hth]
      have h1 : natOfWord [false, true] = 1 := by decide
      simp only [h1]
      rw [hm0]; omega
    · obtain ⟨k', hk'⟩ : ∃ k', m.eval x.length = k' + 1 := ⟨m.eval x.length - 1, by omega⟩
      have hth : threshWord x = [false, false, true] ++ List.replicate k' false := by
        simp [threshWord, hk']
      have hlen_th : (threshWord x).length = m.eval x.length + 2 := by rw [hth, hk']; simp
      rw [lexLeWord_iff_natOfWord_le (by rw [hlen_th, wordOfFin_length]), natOfWord_wordOfFin]
      rw [hth, natOfWord_append, natOfWord_replicate_false, Nat.add_zero, List.length_replicate]
      have h1 : natOfWord [false, false, true] = 1 := by decide
      simp only [h1, Nat.one_mul]
      have hpow : 2 ^ m.eval x.length = 2 * 2 ^ k' := by rw [hk', Nat.pow_succ]; ring
      rw [hpow]; omega

/-- Ogiwara–Lozano (1993) unconditional bounded truth-table sparse-hardness collapse for `PP`
(all `k : Nat`): if every `PP` language `k`-tt reduces to a sparse set `S`, then `PP = P`. -/
theorem ol93_pp_btt_sparse_implies_eq_P
    (k : Nat) {S : Lang} (hS : IsSparse S)
    (hHard : ∀ L : Lang, InPP L → ReducesBTT k L S) :
    ∀ L : Lang, InPP L → InP L := by
  have hNP : ∀ L : Lang, InNP L → InP L :=
    ol93_np_btt_sparse_implies_eq_P k hS (fun L hL => hHard L (inNP_subset_pp hL))
  have hSig := ol93_np_eq_P_implies_sigma2_eq_P hNP
  intro L hL
  exact hSig L (ol93_pp_btt_sparse_in_sigma2 k hS hHard L hL)

/-- Exact-count equality language `uptoEqCountLang m V (pairWord (pairWord x w) t)` deciding
`|w| = m(|x|) ∧ |t| = m(|x|) + 2 ∧ uptoCount V x (m(|x|)) (natOfWord w) = natOfWord t`. -/
def uptoEqCountLang (m : PolyExpr) (V : Lang) (z : Word) : Bool :=
  decide ((sndWord (fstWord z)).length = m.eval (fstWord (fstWord z)).length ∧
    (sndWord z).length = m.eval (fstWord (fstWord z)).length + 2 ∧
    uptoCount V (fstWord (fstWord z)) (m.eval (fstWord (fstWord z)).length)
      (natOfWord (sndWord (fstWord z))) = natOfWord (sndWord z))

/-- `uptoEqCountLang m V` belongs to `InCeqP` whenever `V ∈ InP`. -/
theorem uptoEqCountLang_in_ceqP (m : PolyExpr) {V : Lang} (hV : InP V) :
    InCeqP (uptoEqCountLang m V) := by
  rcases exists_upto_shifted_verifier m hV with ⟨V', hV', hcount⟩
  refine ⟨PolyExpr.add m (PolyExpr.const 2), V', hV', fun z => ?_⟩
  have hM : (PolyExpr.add m (PolyExpr.const 2)).eval z.length + 1 = (m.eval z.length + 2) + 1 := by
    simp [PolyExpr.eval]
  rw [hM, hcount z]
  unfold uptoEqCountLang
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  set x := fstWord (fstWord z)
  set w := sndWord (fstWord z)
  set t := sndWord z
  set mx := m.eval x.length
  set M := m.eval z.length + 2
  have hx_le : x.length ≤ z.length :=
    Nat.le_trans (fstWord_length_le (fstWord z)) (fstWord_length_le z)
  have hmx_le : mx ≤ m.eval z.length := m.mono hx_le
  by_cases hval : w.length = mx ∧ t.length = mx + 2
  · simp only [hval, true_and, ↓reduceIte]
    have ht_lt : natOfWord t < 2 ^ M := by
      have h1 := natOfWord_lt t; rw [hval.2] at h1
      have h2 : 2 ^ (mx + 2) ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hpow : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [Nat.pow_succ]; ring
    dsimp only [M] at hpow ht_lt ⊢
    rw [hpow]
    omega
  · simp only [hval, ↓reduceIte]
    have h4 : 4 ≤ 2 ^ M := by
      have : 2 ^ 2 ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    rw [Nat.pow_succ]
    constructor
    · rintro ⟨hw, ht, _⟩; exact absurd ⟨hw, ht⟩ hval
    · intro h; omega

/-- For every `k : Nat`, if `C=P` has a `k`-bounded truth-table hard sparse set `S`, then
`C=P ⊆ Σ_2^P`. -/
theorem ol93_ceqp_btt_sparse_in_sigma2
    (k : Nat) {S : Lang} (hS : IsSparse S)
    (hHard : ∀ L : Lang, InCeqP L → ReducesBTT k L S) :
    ∀ L : Lang, InCeqP L → InSigmaP2 L := by
  -- First derive `NP = P` from `coNP ⊆ C=P` and complement closure of `ReducesBTT k`.
  have hNP_hard : ∀ L : Lang, InNP L → ReducesBTT k L S := by
    intro L hL
    have hnot_coNP : InCoNP (fun x => !L x) := by
      unfold InCoNP
      rcases hL with ⟨m, V, hV, hsp⟩
      exact ⟨m, V, hV, fun x => by simp [hsp x]⟩
    have hred_not := hHard _ (inCoNP_subset_ceqP hnot_coNP)
    have hred_dbl := reducesBTT_not hred_not
    rcases hred_dbl with ⟨qs, tt, hq, htt, hsp⟩
    exact ⟨qs, tt, hq, htt, fun x => by simpa using hsp x⟩
  have hNP_eq_P : ∀ L : Lang, InNP L → InP L :=
    ol93_np_btt_sparse_implies_eq_P k hS hNP_hard
  intro L hL
  rcases hL with ⟨m, V, hV, hLspec⟩
  let m1 : PolyExpr := PolyExpr.add m (PolyExpr.const 1)
  rcases hS.exists_upto_finset with ⟨cS, dS, hSfin⟩
  rcases hHard (uptoEqCountLang m1 V) (uptoEqCountLang_in_ceqP m1 hV) with
    ⟨qs, tt, hqCore, httCore, hqSpec⟩
  rcases exists_poly_bound_fin hqCore with ⟨cq, dq, hqBound⟩
  let mT : PolyExpr := PolyExpr.add m1 (PolyExpr.const 2)
  let lenPairP : PolyExpr := PolyExpr.add
    (PolyExpr.add (PolyExpr.mul (PolyExpr.const 2) (PolyExpr.pairLen m1)) mT) (PolyExpr.const 1)
  let qBoundP : PolyExpr := (PolyExpr.monomial cq dq).comp lenPairP
  let sCardP : PolyExpr := (PolyExpr.monomial cS dS).comp qBoundP
  let mA : PolyExpr := PolyExpr.add
    (PolyExpr.mul (PolyExpr.const 2)
      (PolyExpr.mul sCardP (PolyExpr.add (PolyExpr.mul (PolyExpr.const 2) qBoundP) (PolyExpr.const 1))))
    (PolyExpr.const 2)
  have hqLen : ∀ (x w t : Word) (i : Fin k), w.length = m1.eval x.length →
      t.length = m1.eval x.length + 2 →
      (qs i (pairWord (pairWord x w) t)).length ≤ qBoundP.eval x.length := by
    intro x w t i hw ht
    have h1 := hqBound (pairWord (pairWord x w) t) i
    have h2 : (pairWord (pairWord x w) t).length ≤ lenPairP.eval x.length := by
      rw [pairWord_length, pairWord_length]
      simp only [lenPairP, mT, PolyExpr.eval, PolyExpr.eval_pairLen]; omega
    have h3 : cq * ((pairWord (pairWord x w) t).length + 1) ^ dq ≤ qBoundP.eval x.length := by
      simp only [qBoundP, PolyExpr.eval_comp, PolyExpr.eval_monomial]
      exact Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by omega) dq)
    omega
  -- Existential threshold predicate `G_ge A x w t := ∃ t' ≥ t, evalCandOracle(x, w, t') = true`.
  let G_ge : Word → Word → Word → Word → Bool := fun A x w t =>
    decide (∃ i : Fin (2 ^ (m1.eval x.length + 2)),
      let t' := wordOfFin (m1.eval x.length + 2) i
      lexLeWord t t' = true ∧ evalCandOracle k qs tt A (pairWord (pairWord x w) t') = true)
  have hG_NP : InNP (fun p => G_ge (fstWord (sndWord (fstWord p))) (fstWord (fstWord p))
      (sndWord (sndWord (fstWord p))) (sndWord p)) := by
    let Vex : Lang := fun q =>
      let p := fstWord q
      let y := sndWord q
      let x := fstWord (fstWord p)
      let A := fstWord (sndWord (fstWord p))
      let w := sndWord (sndWord (fstWord p))
      let t := sndWord p
      let t' := y.take (m1.eval x.length + 2)
      lexLeWord t t' && evalCandOracle k qs tt A (pairWord (pairWord x w) t')
    have hVex_P : InP Vex := by
      have hp := core_fst
      have hy := core_snd
      have hx := core_fst_of (core_fst_of hp)
      have hA := core_fst_of (core_snd_of (core_fst_of hp))
      have hw := core_snd_of (core_snd_of (core_fst_of hp))
      have ht := core_snd_of hp
      have hmTbud := core_polyExpr_of mT hx
      have ht' : CorePolyTimeFn (fun q => (sndWord q).take
          (m1.eval (fstWord (fstWord (fstWord q))).length + 2)) := by
        simpa only [mT, PolyExpr.eval, List.length_replicate] using core_take hy hmTbud
      have hEv := inP_evalCandOracle k hqCore httCore
      have hEv' : InP (fun q => evalCandOracle k qs tt
          (fstWord (sndWord (fstWord (fstWord q))))
          (pairWord (pairWord (fstWord (fstWord (fstWord q)))
            (sndWord (sndWord (fstWord (fstWord q)))))
            ((sndWord q).take (m1.eval (fstWord (fstWord (fstWord q))).length + 2)))) :=
        (inP_comp hEv (core_pair hA (core_pair (core_pair hx hw) ht'))).of_eq fun q => by
          simp only [fstWord_pairWord, sndWord_pairWord]
      exact (inP_and (core_lexLeWord ht ht') hEv').of_eq fun _ => rfl
    refine ⟨mT, Vex, hVex_P, fun p => ?_⟩
    have hx_le : (fstWord (fstWord p)).length ≤ p.length :=
      Nat.le_trans (fstWord_length_le (fstWord p)) (fstWord_length_le p)
    have hm_le : m1.eval (fstWord (fstWord p)).length + 2 ≤ mT.eval p.length := by
      simpa only [mT, PolyExpr.eval] using mT.mono hx_le
    simp only [G_ge, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hlex, hev⟩
      let t' := wordOfFin (m1.eval (fstWord (fstWord p)).length + 2) i
      let pad := List.replicate (mT.eval p.length - (m1.eval (fstWord (fstWord p)).length + 2)) false
      have hlen_tp : (t' ++ pad).length = mT.eval p.length := by
        simp only [t', pad, List.length_append, wordOfFin_length, List.length_replicate]; omega
      refine ⟨finOfWord (mT.eval p.length) (t' ++ pad) hlen_tp, ?_⟩
      have htake : (t' ++ pad).take (m1.eval (fstWord (fstWord p)).length + 2) = t' :=
        List.take_left' (wordOfFin_length _ _)
      simp only [Vex, fstWord_pairWord, sndWord_pairWord, wordOfFin_finOfWord, htake]
      simp only [t', hlex, hev, Bool.and_true]
    · rintro ⟨j, hVj⟩
      simp only [Vex, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true] at hVj
      let t' := (wordOfFin (mT.eval p.length) j).take (m1.eval (fstWord (fstWord p)).length + 2)
      have ht'len : t'.length = m1.eval (fstWord (fstWord p)).length + 2 := by
        simp only [t', List.length_take, wordOfFin_length]; omega
      refine ⟨finOfWord (m1.eval (fstWord (fstWord p)).length + 2) t' ht'len, ?_, ?_⟩
      · simpa only [wordOfFin_finOfWord] using hVj.1
      · simpa only [wordOfFin_finOfWord] using hVj.2
  have hG_P : InP (fun p => G_ge (fstWord (sndWord (fstWord p))) (fstWord (fstWord p))
      (sndWord (sndWord (fstWord p))) (sndWord p)) := hNP_eq_P _ hG_NP
  -- Exact half word `[false, false, true] ++ replicate (m(|x|)) false` of length `m1(|x|) + 2`
  -- representing `2 ^ (m(|x|))`.
  let halfWord : Word → Word := fun x =>
    [false, false, true] ++ List.replicate (m.eval x.length) false
  have hhalf_core : CorePolyTimeFn halfWord :=
    (core_append (core_const [false, false, true]) (core_replicateFalse (core_polyExpr m))).of_eq
      fun _ => by simp only [halfWord, List.length_replicate]
  let targetOk : Word → Word → Bool := fun x v => v == halfWord x
  have hTarget_P : InP (fun p => targetOk (fstWord p) (sndWord p)) :=
    inP_eqWord core_snd (core_comp hhalf_core core_fst)
  refine ol93_uptoCount_sigma2_of_pred m1 mA hV G_ge hG_P targetOk hTarget_P ?_ L ?_
  · intro x
    rcases hSfin (qBoundP.eval x.length) with ⟨T, hTmem, hTcard⟩
    have hTcard_le : T.card ≤ sCardP.eval x.length := by
      simpa only [sCardP, PolyExpr.eval_comp, PolyExpr.eval_monomial] using hTcard
    rcases exists_padded_oracle_word hTcard_le (fun q hq => ((hTmem q).mp hq).1) with
      ⟨wA, hwAlen, hAfst⟩
    refine ⟨wA, by simpa only [mA, PolyExpr.eval] using hwAlen, fun w t hw ht => ?_⟩
    rw [hAfst]
    have hev_true : ∀ t' : Word, t'.length = m1.eval x.length + 2 →
        evalCandOracle k qs tt (encodeWordList T.toList) (pairWord (pairWord x w) t') =
          decide (uptoCount V x (m1.eval x.length) (natOfWord w) = natOfWord t') := by
      intro t' ht'
      have h1 : evalCandOracle k qs tt (encodeWordList T.toList) (pairWord (pairWord x w) t') =
          evalTTWord k (tt (pairWord (pairWord x w) t'))
            (fun i => S (qs i (pairWord (pairWord x w) t'))) := by
        refine evalCandOracle_eq_true_oracle fun i => ?_
        rw [Finset.mem_toList, hTmem]
        exact ⟨fun h => h.2, fun hS => ⟨hqLen x w t' i hw ht', hS⟩⟩
      rw [h1, ← hqSpec (pairWord (pairWord x w) t')]
      simp only [uptoEqCountLang, fstWord_pairWord, sndWord_pairWord, hw, ht', true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [G_ge, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hlex, hev⟩
      rw [hev_true _ (wordOfFin_length _ _), decide_eq_true_eq] at hev
      have hle := (lexLeWord_iff_natOfWord_le (by rw [ht, wordOfFin_length])).mp hlex
      omega
    · intro hle
      have hc_lt : uptoCount V x (m1.eval x.length) (natOfWord w) < 2 ^ (m1.eval x.length + 2) := by
        have h1 : uptoCount V x (m1.eval x.length) (natOfWord w) ≤ 2 ^ m1.eval x.length := by
          unfold uptoCount
          calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin (2 ^ m1.eval x.length))).card :=
                Finset.card_filter_le _ _
            _ = 2 ^ m1.eval x.length := by simp
        have h2 : 2 ^ (m1.eval x.length + 2) = 4 * 2 ^ m1.eval x.length := by
          rw [Nat.pow_succ, Nat.pow_succ]; ring
        have h3 := Nat.two_pow_pos (m1.eval x.length)
        omega
      refine ⟨⟨uptoCount V x (m1.eval x.length) (natOfWord w), hc_lt⟩, ?_, ?_⟩
      · rw [lexLeWord_iff_natOfWord_le (by rw [ht, wordOfFin_length]), natOfWord_wordOfFin]
        exact hle
      · rw [hev_true _ (wordOfFin_length _ _), natOfWord_wordOfFin]; simp
  · intro x
    rw [hLspec x]
    apply Bool.eq_iff_iff.mpr
    simp only [targetOk, beq_iff_eq, decide_eq_true_eq]
    have hhalf_len : (halfWord x).length = m1.eval x.length + 2 := by
      simp [halfWord, m1, PolyExpr.eval]
    have hhalf_nat : natOfWord (halfWord x) = 2 ^ m.eval x.length := by
      simp only [halfWord, natOfWord_append, natOfWord_replicate_false, Nat.add_zero,
        List.length_replicate]
      have h1 : natOfWord [false, false, true] = 1 := by decide
      rw [h1, Nat.one_mul]
    have hm1_eq : m1.eval x.length = m.eval x.length + 1 := by simp [m1, PolyExpr.eval]
    constructor
    · intro h2c
      have heq_val : countWitnesses V x (m1.eval x.length) = 2 ^ m.eval x.length := by
        rw [hm1_eq]
        rw [Nat.pow_succ] at h2c
        omega
      have e := wordOfFin_finOfWord (m1.eval x.length + 2) (halfWord x) hhalf_len
      rw [← e]; congr 1; apply Fin.ext
      simp only [finOfWord, hhalf_nat, heq_val]
    · intro hword
      have hnat := congrArg natOfWord hword
      rw [natOfWord_wordOfFin, hhalf_nat] at hnat
      have hcnt : countWitnesses V x (m.eval x.length + 1) = 2 ^ m.eval x.length := by
        simpa only [m1, PolyExpr.eval] using hnat
      rw [hcnt, Nat.pow_succ]; ring

/-- Ogiwara–Lozano (1993) unconditional bounded truth-table sparse-hardness collapse for `C=P`
(all `k : Nat`): if every `C=P` language `k`-tt reduces to a sparse set `S`, then `C=P = P`. -/
theorem ol93_ceqp_btt_sparse_implies_eq_P
    (k : Nat) {S : Lang} (hS : IsSparse S)
    (hHard : ∀ L : Lang, InCeqP L → ReducesBTT k L S) :
    ∀ L : Lang, InCeqP L → InP L := by
  have hNP_hard : ∀ L : Lang, InNP L → ReducesBTT k L S := by
    intro L hL
    have hnot_coNP : InCoNP (fun x => !L x) := by
      unfold InCoNP
      rcases hL with ⟨m, V, hV, hsp⟩
      exact ⟨m, V, hV, fun x => by simp [hsp x]⟩
    have hred_dbl := reducesBTT_not (hHard _ (inCoNP_subset_ceqP hnot_coNP))
    rcases hred_dbl with ⟨qs, tt, hq, htt, hsp⟩
    exact ⟨qs, tt, hq, htt, fun x => by simpa using hsp x⟩
  have hNP := ol93_np_btt_sparse_implies_eq_P k hS hNP_hard
  have hSig := ol93_np_eq_P_implies_sigma2_eq_P hNP
  intro L hL
  exact hSig L (ol93_ceqp_btt_sparse_in_sigma2 k hS hHard L hL)

/-! ## Section 2: Flagship Counting-Class Sparse-Hardness Collapse Theorems -/

/-- Combined Ogiwara–Lozano (1993) bounded truth-table sparse-hardness collapses for `PP` and `C=P`
across every arity `k : Nat`. -/
theorem ol93_pp_and_ceqp_btt_sparse_collapse (k : Nat) {S : Lang} (hS : IsSparse S) :
    ((∀ L : Lang, InPP L → ReducesBTT k L S) → ∀ L : Lang, InPP L → InP L) ∧
    ((∀ L : Lang, InCeqP L → ReducesBTT k L S) → ∀ L : Lang, InCeqP L → InP L) :=
  ⟨ol93_pp_btt_sparse_implies_eq_P k hS, ol93_ceqp_btt_sparse_implies_eq_P k hS⟩

/-- Unconditional bounded truth-table sparse-hardness collapse for `PSPACE` (all `k : Nat`):
if every `PSPACE` language `k`-tt reduces to a sparse set `S`, then `PSPACE = P` and `NP = P`. -/
theorem ol93_pspace_btt_sparse_implies_eq_P
    (k : Nat) {S : Lang} (hS : IsSparse S)
    (hHard : ∀ L : Lang, InPSPACE L → ReducesBTT k L S) :
    (∀ L : Lang, InPSPACE L → InP L) ∧ (∀ L : Lang, InNP L → InP L) := by
  have hNP : ∀ L : Lang, InNP L → InP L :=
    ol93_np_btt_sparse_implies_eq_P k hS (fun L hL => hHard L (inNP_subset_pspace hL))
  have hSig := ol93_np_eq_P_implies_sigma2_eq_P hNP
  exact ⟨fun L hL => hSig L (ol93_pspace_btt_sparse_in_sigma2 k hS hHard L hL), hNP⟩

/-- Unconditional conjunctive sparse-hardness collapse for `Mod_k P` across every modulus `k ≥ 2`
(prime or composite): if every `Mod_k P` language reduces via an unbounded-arity conjunctive
reduction `≤_c^p` to a sparse set `S`, then `Mod_k P = P` (no `NP`-hardness assumption). -/
theorem ol93_modk_ctt_sparse_implies_eq_P
    {modK : Nat} (hmodK : 2 ≤ modK) {S : Lang} (hS : IsSparse S)
    (hHard : ∀ L : Lang, InModP modK L → ReducesCTT L S) :
    ∀ L : Lang, InModP modK L → InP L := by
  have hPrime : ∀ p : Nat, Nat.Prime p → p ∣ modK → ∀ L : Lang, InModP p L → InP L := by
    intro p hp hdvd
    exact ol93_modp_ctt_sparse_implies_eq_P hp hS
      (fun L hL => hHard L (ol93_modp_subset_modk hmodK hp hdvd hL))
  exact (ol93_modk_eq_prime_factors_in_P hmodK).2 hPrime

/-- Unconditional many-one sparse-hardness collapse for `Mod_k P` across every modulus `k ≥ 2`. -/
theorem ol93_modk_m_sparse_implies_eq_P
    {modK : Nat} (hmodK : 2 ≤ modK) {S : Lang} (hS : IsSparse S)
    (hHard : ∀ L : Lang, InModP modK L → ReducesM L S) :
    ∀ L : Lang, InModP modK L → InP L :=
  ol93_modk_ctt_sparse_implies_eq_P hmodK hS (fun L hL => reducesM_implies_ctt (hHard L hL))

/-- Unconditional conjunctive sparse-hardness collapse for `⊕P = Mod_2 P`. -/
theorem ol93_parityP_ctt_sparse_implies_eq_P
    {S : Lang} (hS : IsSparse S)
    (hHard : ∀ L : Lang, InParityP L → ReducesCTT L S) :
    ∀ L : Lang, InParityP L → InP L :=
  ol93_modk_ctt_sparse_implies_eq_P (by omega) hS hHard

/-- Unconditional many-one sparse-hardness collapse for `⊕P = Mod_2 P`. -/
theorem ol93_parityP_m_sparse_implies_eq_P
    {S : Lang} (hS : IsSparse S)
    (hHard : ∀ L : Lang, InParityP L → ReducesM L S) :
    ∀ L : Lang, InParityP L → InP L :=
  ol93_modk_m_sparse_implies_eq_P (by omega) hS hHard

/-- Joint bounded truth-table sparse-hardness collapse for `Mod_k P` across every modulus `k ≥ 2`
and every arity `m : Nat`: if both `Mod_k P` and `NP` reduce via `≤_{m-tt}^p` to a sparse oracle
`S`, then `Mod_k P = P`. -/
theorem ol93_modk_and_np_btt_sparse_implies_eq_P
    {modK : Nat} (hmodK : 2 ≤ modK) (k : Nat) {S : Lang} (hS : IsSparse S)
    (hModHard : ∀ L : Lang, InModP modK L → ReducesBTT k L S)
    (hNPHard : ∀ L : Lang, InNP L → ReducesBTT k L S) :
    ∀ L : Lang, InModP modK L → InP L := by
  have hNP := ol93_np_btt_sparse_implies_eq_P k hS hNPHard
  have hSig := ol93_np_eq_P_implies_sigma2_eq_P hNP
  intro L hL
  exact hSig L (ol93_modk_btt_sparse_in_sigma2 hmodK k hS hModHard L hL)

/-- Specialization of `ol93_modk_and_np_btt_sparse_implies_eq_P` to `⊕P = Mod_2 P`. -/
theorem ol93_parityP_and_np_btt_sparse_implies_eq_P
    (k : Nat) {S : Lang} (hS : IsSparse S)
    (hParHard : ∀ L : Lang, InParityP L → ReducesBTT k L S)
    (hNPHard : ∀ L : Lang, InNP L → ReducesBTT k L S) :
    ∀ L : Lang, InParityP L → InP L :=
  ol93_modk_and_np_btt_sparse_implies_eq_P (by omega) k hS hParHard hNPHard

/-- Unified Ogiwara–Lozano (1993) counting-class sparse-hardness flagship theorem bundling:
1. Unconditional `NP ≤_{k-tt}^p SPARSE ⇒ NP = P` (all `k : Nat`),
2. Unconditional `PP ≤_{k-tt}^p SPARSE ⇒ PP = P` (all `k : Nat`),
3. Unconditional `C=P ≤_{k-tt}^p SPARSE ⇒ C=P = P` (all `k : Nat`),
4. Unconditional `PSPACE ≤_{k-tt}^p SPARSE ⇒ PSPACE = P ∧ NP = P` (all `k : Nat`),
5. Unconditional `Mod_m P ≤_c^p SPARSE ⇒ Mod_m P = P` (all `m ≥ 2`, hence `≤_m^p` too), and
6. Unconditional `Mod_m P ≤_{k-tt}^p SPARSE ⇒ Mod_m P ⊆ Σ_2^P` (all `m ≥ 2`, all `k : Nat`). -/
theorem ol93_counting_sparse_hardness_flagship (k : Nat) {S : Lang} (hS : IsSparse S) :
    ((∀ L : Lang, InNP L → ReducesBTT k L S) → ∀ L : Lang, InNP L → InP L) ∧
    ((∀ L : Lang, InPP L → ReducesBTT k L S) → ∀ L : Lang, InPP L → InP L) ∧
    ((∀ L : Lang, InCeqP L → ReducesBTT k L S) → ∀ L : Lang, InCeqP L → InP L) ∧
    ((∀ L : Lang, InPSPACE L → ReducesBTT k L S) →
      (∀ L : Lang, InPSPACE L → InP L) ∧ (∀ L : Lang, InNP L → InP L)) ∧
    (∀ modK : Nat, 2 ≤ modK →
      (∀ L : Lang, InModP modK L → ReducesCTT L S) → ∀ L : Lang, InModP modK L → InP L) ∧
    (∀ modK : Nat, 2 ≤ modK →
      (∀ L : Lang, InModP modK L → ReducesBTT k L S) → ∀ L : Lang, InModP modK L → InSigmaP2 L) :=
  ⟨ol93_np_btt_sparse_implies_eq_P k hS,
   ol93_pp_btt_sparse_implies_eq_P k hS,
   ol93_ceqp_btt_sparse_implies_eq_P k hS,
   ol93_pspace_btt_sparse_implies_eq_P k hS,
   fun _ hmodK => ol93_modk_ctt_sparse_implies_eq_P hmodK hS,
   fun _ hmodK => ol93_modk_btt_sparse_in_sigma2 hmodK k hS⟩

/-! ## Section 3: Concrete `decide`-Verified Sharpness Witnesses -/

/-- Witness 1 (Composite Modulus Scaling, `k = 6`, `p = 2, 3`): multiplying a `#P` count by
`6 / 2 = 3` embeds `Mod_2 P` into `Mod_6 P`, multiplying by `6 / 3 = 2` embeds `Mod_3 P` into
`Mod_6 P`, and `#W = 2` witnesses that `Mod_6 P` detects counts that vanish modulo `2`. -/
theorem ol93_witness_composite_scaling_mod6 :
    (∀ w : Fin 24, (3 * w.val % 6 ≠ 0) ↔ (w.val % 2 ≠ 0)) ∧
    (∀ w : Fin 24, (2 * w.val % 6 ≠ 0) ↔ (w.val % 3 ≠ 0)) ∧
    (2 % 2 = 0 ∧ 2 % 6 ≠ 0) := by
  decide

/-- Concrete `2`-bit prefix tree witness counts: leaf `00 ↦ 1`, `01 ↦ 0`, `10 ↦ 1`, `11 ↦ 0`,
giving `N(0) = 1`, `N(1) = 1`, yet root `N(ε) = (1 + 1) % 2 = 0`. -/
def nonMonotoneMod2Count : List Bool → Nat
  | [false, false] => 1
  | [false, true] => 0
  | [true, false] => 1
  | [true, true] => 0
  | [false] => 1
  | [true] => 1
  | [] => 2
  | _ => 0

/-- Witness 2 (Non-Monotonicity of Raw `Mod_2` Prefix Counts): in a `2`-bit witness tree, both
children `[false]` and `[true]` have odd count (`1 mod 2`), yet the root `[]` has even count
(`0 mod 2`), showing why naive `Left`-cut monotonicity fails for raw `Mod_2` prefix counts. -/
theorem ol93_witness_mod2_prefix_nonmonotone :
    nonMonotoneMod2Count [false] =
      nonMonotoneMod2Count [false, false] + nonMonotoneMod2Count [false, true] ∧
    nonMonotoneMod2Count [true] =
      nonMonotoneMod2Count [true, false] + nonMonotoneMod2Count [true, true] ∧
    nonMonotoneMod2Count [] = nonMonotoneMod2Count [false] + nonMonotoneMod2Count [true] ∧
    nonMonotoneMod2Count [false] % 2 = 1 ∧
    nonMonotoneMod2Count [true] % 2 = 1 ∧
    nonMonotoneMod2Count [] % 2 = 0 := by
  decide

/-- Concrete `6`-node true vs. predicted binary residue vectors with exactly `D = 2` disagreements
at indices `2` and `5` (`1`-indexed). -/
def errorJumpTruth : List Nat := [0, 1, 1, 0, 1, 0]

/-- Concrete `6`-node candidate prediction vector disagreeing with `errorJumpTruth` at positions
`2` and `5` (`1`-indexed). -/
def errorJumpPred : List Nat := [0, 0, 1, 0, 0, 0]

/-- Monotone prefix error-count `E(j) := #{i < j : errorJumpTruth[i] ≠ errorJumpPred[i]}`. -/
def errorJumpPrefixCount (j : Nat) : Nat :=
  ((List.range j).filter (fun i => errorJumpTruth.getD i 0 != errorJumpPred.getD i 0)).length

/-- Witness 3 (Error-Jump Monotone Location, `r = 6`, `D = 2`): `E(j)` is monotone non-decreasing
with jumps at `j = 2` (`E(1) = 0 < 1 = E(2)`) and `j = 5` (`E(4) = 1 < 2 = E(5)`), uniquely
locating both error positions via the monotone thresholds `E(j) ≥ 1` and `E(j) ≥ 2`. -/
theorem ol93_witness_error_jump_location :
    (∀ j : Fin 6, errorJumpPrefixCount j.val ≤ errorJumpPrefixCount (j.val + 1)) ∧
    errorJumpPrefixCount 0 = 0 ∧
    errorJumpPrefixCount 1 = 0 ∧
    errorJumpPrefixCount 2 = 1 ∧
    errorJumpPrefixCount 4 = 1 ∧
    errorJumpPrefixCount 5 = 2 ∧
    errorJumpPrefixCount 6 = 2 := by
  decide

end PNP.OL93CountingSparseHardnessAndSharpnessTheorem
