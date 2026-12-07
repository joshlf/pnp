/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KF82SharpnessAndWitnessTheorem
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Ko–Friedman (1982) Real-Function Complexity Atlas

This module unites the pure-dyadic formalization of Ker-I Ko and Harvey Friedman,
*"Computational complexity of real functions"*, *Theoretical Computer Science*
**20**(3):323–352, 1982 (`doi:10.1016/s0304-3975(82)80003-0`), with five live public complexity
and barrier modules across the repository:

1. **Bridge 1 (`kf82_bridge_constructive_karp_lipton` — `PNP.ConstructiveKarpLipton`):**
   Connects `P = NP ↔ ∀ f, PolyTimeIntervalMax f` with `SATCertificate.InP`,
   `ConstructiveKarpLipton.InPPoly`, the constructive Karp–Lipton $\Pi_2 \leftrightarrow \Sigma_2$
   collapse, and the choice-free hard language `diagonalHardLang`.
2. **Bridge 2 (`kf82_bridge_self_reducible_pspace` — `PNP.SelfReduciblePSPACE`):**
   Connects the Ko–Friedman `P ⊆ NP` / `FP ⊆ #P` / bisection–maximization–integration landscape
   with `SelfReduciblePSPACE`'s `qbfWord`, `qbfExists`, `bstarQBF`, and the unconditional
   non-uniformity of `TQBF^A` solvers over `QBFCollapsingOracle`.
3. **Bridge 3 (`kf82_bridge_finite_automata` — `PNP.FiniteAutomata`):**
   Places every regular finite-list language `FiniteAutomata.decideWord words` directly into `InP`,
   constructs its `0`-witness piecewise-linear tent function `regTentFn words : PolyTimeRealFn`,
   and proves unconditionally (with zero `P = NP` or `FP = #P` assumption) that `regTentFn words`
   admits both polynomial-time parametric interval maximization (`PolyTimeIntervalMax`) and
   polynomial-time indefinite Riemann integration (`PolyTimeIndefIntegral`).
4. **Bridge 4 (`kf82_bridge_cks_aptime_pspace` — `PNP.CKSAPTimeEqPSPACETheorem`):**
   Links `InNP` verifiers directly to `CKSAPTimeEqPSPACETheorem.QPred` and `sigma_in_dspace`
   (`Σ_1 ⊆ APTIME ⊆ PSPACE`), uniting `P = NP ↔ PolyMax` and `FP = #P ↔ PolyInt` with
   `ALOGSPACE = P`, `APTIME = PSPACE`, and `APSPACE = EXPTIME`.
5. **Bridge 5 (`kf82_bridge_grand_barrier_synthesis` — `PNP.GrandBarrierSynthesis`):**
   Unites Ko–Friedman's exact equivalences, unconditional `P`-time bisection, modulus sharpness,
   and argmax non-uniqueness with the constructive separations (`unconditional_constructive_separations_choice_free`)
   and `four_barrier_and_escape_route_synthesis` (isolating
   `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to Bridge 5 and the
   unified atlas theorem).
6. **Unified Atlas (`real_functions_complexity_ko_friedman_82_atlas`):**
   Packages all three Ko–Friedman flagship theorems, all three sharpness contrasts, all four
   executable `decide` witnesses, and all five cross-module bridges into a single atlas theorem.
-/

set_option autoImplicit false

namespace PNP.RealFunctionsComplexityKoFriedman82Atlas

open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge
open PNP.CuttingPlanesWordArith hiding core_fst_of core_snd_of core_tailW_of core_isNil_of
  core_consBit_of
open PNP.KF82DyadicRealAndPolyFnCore
open PNP.KF82MaximizationAndIntegrationEquivCore
open PNP.KF82SharpnessAndWitnessTheorem

/-! ## Section 1: Bridge 1 — `PNP.ConstructiveKarpLipton` -/

/-- **Bridge 1 (`kf82_bridge_constructive_karp_lipton`):**
Connects Ko–Friedman maximization (`P = NP ↔ ∀ f, PolyTimeIntervalMax f`) with
`ConstructiveKarpLipton`:
1. `InP L ↔ SATCertificate.InP L`, hence every `InP` language lies in `InPPoly`;
2. `diagonalHardLang` lies unconditionally outside `InPPoly` and outside `InP`;
3. If every `PolyTimeRealFn` has polynomial-time interval maximization, then `satWord ∈ P`,
   `satWord ∈ P/poly`, the constructive Karp–Lipton $\Pi_2 \leftrightarrow \Sigma_2$ collapse holds,
   and `diagonalHardLang ∉ InNP`. -/
theorem kf82_bridge_constructive_karp_lipton :
    (∀ L : Lang, InP L ↔ SATCertificate.InP L) ∧
    (∀ L : Lang, InP L → ConstructiveKarpLipton.InPPoly L) ∧
    (¬ConstructiveKarpLipton.InPPoly ConstructiveKarpLipton.diagonalHardLang ∧
      ¬InP ConstructiveKarpLipton.diagonalHardLang) ∧
    ((∀ f : PolyTimeRealFn, PolyTimeIntervalMax f) →
      SATCertificate.InP SATCertificate.satWord ∧
      ConstructiveKarpLipton.InPPoly SATCertificate.satWord ∧
      (∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : FiniteSearch.Formula (n₁ + n₂)),
        ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List OracleCircuit.Circuit,
            Cs.length = (SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : Word) (hu : u.length = n₁),
              (ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => OracleCircuit.lookup
                  (ConstructiveKarpLipton.circuitSelfReduce Cs
                    (ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) ∧
      ¬InNP ConstructiveKarpLipton.diagonalHardLang) := by
  refine ⟨inP_iff_satInP,
    fun L hL => ConstructiveKarpLipton.inP_implies_inPPoly ((inP_iff_satInP L).mp hL),
    ⟨ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
      fun h => ConstructiveKarpLipton.diagonalHardLang_not_inP ((inP_iff_satInP _).mp h)⟩,
    fun hMax => ?_⟩
  have hPNP : ∀ L : Lang, InNP L → InP L := kf82_p_eq_np_iff_poly_maximization.mpr hMax
  have hSatP : InP satLang := hPNP satLang satLang_in_np
  have hSatCert : SATCertificate.InP SATCertificate.satWord := (inP_iff_satInP satLang).mp hSatP
  have hSatPPoly : ConstructiveKarpLipton.InPPoly SATCertificate.satWord :=
    ConstructiveKarpLipton.inP_implies_inPPoly hSatCert
  refine ⟨hSatCert, hSatPPoly,
    ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2 hSatPPoly,
    fun hDiagNP => ConstructiveKarpLipton.diagonalHardLang_not_inP
      ((inP_iff_satInP _).mp (hPNP _ hDiagNP))⟩

/-! ## Section 2: Bridge 2 — `PNP.SelfReduciblePSPACE` -/

/-- **Bridge 2 (`kf82_bridge_self_reducible_pspace`):**
Unites the Ko–Friedman inclusion chain (`P ⊆ NP`, `FP ⊆ #P`, `FP = #P → P = NP`, `P = NP ↔ PolyMax`,
`FP = #P ↔ PolyInt`) with `SelfReduciblePSPACE`:
1. `InP qbfWord ↔ qbfExists.Evalb (M := Nat) ![]`;
2. `bstarQBF` is a `QBFCollapsingOracle`;
3. No single uniform oracle machine solves `OracleQBF.Sat A` in polynomial time across all
   `QBFCollapsingOracle A`. -/
theorem kf82_bridge_self_reducible_pspace :
    (∀ L : Lang, InP L → InNP L) ∧
    (∀ g : Word → Nat, InFP g → InSharpP g) ∧
    ((∀ g : Word → Nat, InSharpP g → InFP g) → (∀ L : Lang, InNP L → InP L)) ∧
    (InP SelfReduciblePSPACE.qbfWord ↔ SelfReduciblePSPACE.qbfExists.Evalb (M := Nat) ![]) ∧
    SelfReduciblePSPACE.QBFCollapsingOracle SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool, SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ SelfReduciblePSPACE.OracleQBF.Sat A x)) := by
  refine ⟨fun _ => inP_subset_inNP, fun _ => inFP_subset_inSharpP,
    fp_eq_sharpP_implies_p_eq_np,
    (inP_iff_satInP _).trans SelfReduciblePSPACE.inP_qbfWord_iff_qbfExists,
    SelfReduciblePSPACE.bstarQBF_collapsing,
    SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Section 3: Bridge 3 — `PNP.FiniteAutomata` (Regular-Language Tent Functions) -/

/-- Every finite-list regular language `FiniteAutomata.decideWord words` is decidable in `InP`. -/
theorem decideWord_inP (words : List Word) : InP (FiniteAutomata.decideWord words) := by
  have hcore : CorePolyTimeFn (fun u => [FiniteAutomata.decideWord words u]) := by
    induction words with
    | nil =>
        refine (core_const [false]).of_eq fun u => ?_
        cases hd : FiniteAutomata.decideWord [] u
        · rfl
        · have hmem := (FiniteAutomata.decideWord_iff [] u).mp hd
          simp at hmem
    | cons w ws ih =>
        have hstep : CorePolyTimeFn (fun u => [(u == w) || FiniteAutomata.decideWord ws u]) :=
          core_orW ((core_eq core_id (core_const w)).of_eq fun u => by simp) ih
        refine hstep.of_eq fun u => ?_
        congr 1
        by_cases h : u = w
        · subst h
          have ht : FiniteAutomata.decideWord (u :: ws) u = true :=
            (FiniteAutomata.decideWord_iff (u :: ws) u).mpr (by simp)
          simp [ht]
        · cases hws : FiniteAutomata.decideWord ws u
          · have hnot : u ∉ ws := fun hm => by
              have := (FiniteAutomata.decideWord_iff ws u).mpr hm
              rw [hws] at this; cases this
            have hf : FiniteAutomata.decideWord (w :: ws) u = false := by
              cases hcur : FiniteAutomata.decideWord (w :: ws) u
              · rfl
              · have hm := (FiniteAutomata.decideWord_iff (w :: ws) u).mp hcur
                rcases List.mem_cons.mp hm with rfl | hm'
                · exact absurd rfl h
                · exact absurd hm' hnot
            simp [h, hf]
          · have hm : u ∈ ws := (FiniteAutomata.decideWord_iff ws u).mp hws
            have ht : FiniteAutomata.decideWord (w :: ws) u = true :=
              (FiniteAutomata.decideWord_iff (w :: ws) u).mpr (List.mem_cons_of_mem w hm)
            simp [ht]
  exact (polyWordFn_iff_corePolyTimeFn _).mpr hcore

/-- `0`-witness verifier relation for a regular finite-list language `words : List Word`. -/
def regTentRel (words : List Word) (u _ : Word) : Bool :=
  FiniteAutomata.decideWord words u

/-- `regTentRel words` is a `PolyWordFn` predicate on paired `(u, w)`. -/
theorem regTentRel_poly (words : List Word) :
    PolyWordFn (fun p => [regTentRel words (fstWord p) (sndWord p)]) := by
  have hP : CorePolyTimeFn (fun u => [FiniteAutomata.decideWord words u]) :=
    (polyWordFn_iff_corePolyTimeFn _).mp (decideWord_inP words)
  exact (polyWordFn_iff_corePolyTimeFn _).mpr (core_comp hP core_fst)

/-- Constructive `PolyTimeRealFn` tent-bump function associated with the regular language
`FiniteAutomata.decideWord words` (`cw = 0, kw = 0`, one unit-slope tent of height
`2^{-(2|u| + 2)}` on `I_u` for each `u ∈ words`). -/
def regTentFn (words : List Word) : PolyTimeRealFn :=
  tentRealFn (regTentRel words) 0 0 (regTentRel_poly words)

/-- Word-level dyadic comparison `a ≤ b` implemented via `subDyadicW` and `isNegDyadicW`. -/
def leDyadicW (aW bW : Word) : Bool :=
  !(isNegDyadicW (subDyadicW bW aW))

/-- Exact specification of `leDyadicW`: `leDyadicW (encodeDyadic a) (encodeDyadic b) = true ↔ a ≤ b`. -/
theorem leDyadicW_spec (a b : KFDyadic) :
    leDyadicW (encodeDyadic a) (encodeDyadic b) = true ↔ a.toRat ≤ b.toRat := by
  unfold leDyadicW
  rw [subDyadicW_spec, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, isNegDyadicW_spec,
    KF82DyadicRealAndPolyFnCore.Dyadic.toRat_sub]
  constructor
  · intro h; linarith [le_of_not_gt h]
  · intro h hlt; linarith

/-- `CorePolyTimeFn` closure for `leDyadicW`. -/
theorem core_leDyadicW_of {aFn bFn : Word → Word}
    (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun x => [leDyadicW (aFn x) (bFn x)]) :=
  core_notW (core_headBool_of (core_fst_of (core_fst_of (core_subDyadicW_of hb ha))))

/-- Word-level dyadic maximum `max(a, b)`. -/
def maxDyadicW (aW bW : Word) : Word :=
  if leDyadicW aW bW then bW else aW

/-- Word-level dyadic minimum `min(a, b)`. -/
def minDyadicW (aW bW : Word) : Word :=
  if leDyadicW aW bW then aW else bW

/-- `CorePolyTimeFn` closure for `maxDyadicW`. -/
theorem core_maxDyadicW_of {aFn bFn : Word → Word}
    (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun x => maxDyadicW (aFn x) (bFn x)) :=
  (core_iteBool (core_leDyadicW_of ha hb) hb ha).of_eq fun _ => rfl

/-- `CorePolyTimeFn` closure for `minDyadicW`. -/
theorem core_minDyadicW_of {aFn bFn : Word → Word}
    (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun x => minDyadicW (aFn x) (bFn x)) :=
  (core_iteBool (core_leDyadicW_of ha hb) ha hb).of_eq fun _ => rfl

/-- Exact single-interval unit-slope tent `singleTentVal u x` on `[a_u, b_u)`. -/
def singleTentVal (u : Word) (x : ℚ) : ℚ :=
  if (wordIntervalLeft u).toRat ≤ x ∧ x < (wordIntervalRight u).toRat then
    min (x - (wordIntervalLeft u).toRat) ((wordIntervalRight u).toRat - x)
  else 0

/-- Exact midpoint dyadic of `I_u = [wordIntervalLeft u, wordIntervalRight u]`. -/
def wordIntervalMid (u : Word) : KFDyadic :=
  (wordIntervalLeft u).midpoint (wordIntervalRight u)

/-- Exact peak height dyadic `1 / 2^(2|u| + 2)` of `singleTentVal u`. -/
def wordIntervalPeak (u : Word) : KFDyadic :=
  kfOfNatPow2 1 (2 * u.length + 2)

/-- Exact total area dyadic `1 / 2^(4|u| + 4)` of `singleTentVal u`. -/
def wordIntervalArea (u : Word) : KFDyadic :=
  kfOfNatPow2 1 (4 * u.length + 4)

/-- Disjointness of `wordInterval`s for distinct words `u ≠ v`. -/
theorem wordInterval_disjoint {u v : Word} (hne : u ≠ v) (x : ℚ)
    (hu : (wordIntervalLeft u).toRat ≤ x ∧ x < (wordIntervalRight u).toRat) :
    ¬((wordIntervalLeft v).toRat ≤ x ∧ x < (wordIntervalRight v).toRat) := by
  rintro ⟨hvlo, hvhi⟩
  have ⟨hblu, _, hbru, _, _⟩ := wordInterval_bounds u
  have ⟨hblv, _, hbrv, _, _⟩ := wordInterval_bounds v
  have hsu : scaleBand x = u.length := scaleBand_eq_of_bounds (le_trans hblu hu.1) (lt_of_lt_of_le hu.2 hbru)
  have hsv : scaleBand x = v.length := scaleBand_eq_of_bounds (le_trans hblv hvlo) (lt_of_lt_of_le hvhi hbrv)
  have hlen : u.length = v.length := hsu.symm.trans hsv
  have hdec_ne : decodeNatB u ≠ decodeNatB v := by
    intro heq
    apply hne
    have h1 := bitsOfNat_decodeNatB u
    have h2 := bitsOfNat_decodeNatB v
    rw [hlen, heq] at h1
    exact h1.symm.trans h2
  simp only [wordIntervalLeft, wordIntervalRight, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_ofNatPow2,
    hlen] at hu hvlo hvhi
  have hlt1 : ((2 ^ v.length + decodeNatB u : Nat) : ℚ) / (2 : ℚ) ^ (2 * v.length + 1) <
      ((2 ^ v.length + decodeNatB v + 1 : Nat) : ℚ) / (2 : ℚ) ^ (2 * v.length + 1) :=
    lt_of_le_of_lt hu.1 hvhi
  have hlt2 : ((2 ^ v.length + decodeNatB v : Nat) : ℚ) / (2 : ℚ) ^ (2 * v.length + 1) <
      ((2 ^ v.length + decodeNatB u + 1 : Nat) : ℚ) / (2 : ℚ) ^ (2 * v.length + 1) :=
    lt_of_le_of_lt hvlo hu.2
  rw [div_lt_div_iff_of_pos_right (two_pow_rat_pos _)] at hlt1 hlt2
  have h1 : 2 ^ v.length + decodeNatB u < 2 ^ v.length + decodeNatB v + 1 := by exact_mod_cast hlt1
  have h2 : 2 ^ v.length + decodeNatB v < 2 ^ v.length + decodeNatB u + 1 := by exact_mod_cast hlt2
  omega

private theorem list_map_sum_eq_zero {α : Type} (L : List α) (f : α → ℚ)
    (h : ∀ a ∈ L, f a = 0) : (L.map f).sum = 0 := by
  induction L with
  | nil => rfl
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, h a (by simp), zero_add]
      exact ih fun b hb => h b (List.mem_cons_of_mem a hb)

private theorem list_map_sum_nonneg {α : Type} (L : List α) (f : α → ℚ)
    (h : ∀ a ∈ L, 0 ≤ f a) : 0 ≤ (L.map f).sum := by
  induction L with
  | nil => exact le_rfl
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (h a (by simp)) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

private theorem list_map_sum_le {α : Type} (L : List α) (f g : α → ℚ)
    (h : ∀ a ∈ L, f a ≤ g a) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => exact le_rfl
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h a (by simp)) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

/-- Exact decomposition of `tentFnVal (regTentRel words) 0 0 x` as a finite sum over `words.dedup`. -/
theorem regTentVal_eq_sum_dedup (words : List Word) (x : ℚ) :
    tentFnVal (regTentRel words) 0 0 x =
      (words.dedup.map fun u => singleTentVal u x).sum := by
  have hsum_unique : ∀ (L : List Word), L.Nodup →
      (∀ u ∈ L, (wordIntervalLeft u).toRat ≤ x ∧ x < (wordIntervalRight u).toRat →
        tentFnVal (regTentRel words) 0 0 x = singleTentVal u x) →
      ((∀ u ∈ L, ¬((wordIntervalLeft u).toRat ≤ x ∧ x < (wordIntervalRight u).toRat)) →
        tentFnVal (regTentRel words) 0 0 x = 0) →
      tentFnVal (regTentRel words) 0 0 x = (L.map fun u => singleTentVal u x).sum := by
    intro L hnd hhit hmiss
    induction L with
    | nil => exact hmiss (fun _ hm => by cases hm)
    | cons a t ih =>
        obtain ⟨hnotmem, hndt⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.sum_cons]
        by_cases ha : (wordIntervalLeft a).toRat ≤ x ∧ x < (wordIntervalRight a).toRat
        · have ht0 : (t.map fun u => singleTentVal u x).sum = 0 := by
            have hzeros : ∀ u ∈ t, singleTentVal u x = 0 := fun u hu => by
              have hne : a ≠ u := fun heq => hnotmem (heq ▸ hu)
              have hdisj := wordInterval_disjoint hne x ha
              simp [singleTentVal, hdisj]
            clear ih hhit hmiss hnd hnotmem hndt
            induction t with
            | nil => rfl
            | cons b bs ihb =>
                simp only [List.map_cons, List.sum_cons, hzeros b (by simp), zero_add]
                exact ihb fun u hu => hzeros u (List.mem_cons_of_mem b hu)
          rw [ht0, add_zero]
          exact hhit a (by simp) ha
        · have ha0 : singleTentVal a x = 0 := by simp [singleTentVal, ha]
          rw [ha0, zero_add]
          exact ih hndt
            (fun u hu => hhit u (List.mem_cons_of_mem a hu))
            (fun hno => hmiss fun u hu => by
              rcases List.mem_cons.mp hu with rfl | hut
              · exact ha
              · exact hno u hut)
  refine hsum_unique words.dedup (List.nodup_dedup words) ?_ ?_
  · intro u hu hxin
    have hmem : u ∈ words := (List.mem_dedup).mp hu
    have ⟨_, hbase_le, hN_lt, heval⟩ := tentFnVal_on_wordInterval (regTentRel words) 0 0 u hxin.1 hxin.2
    simp only [Nat.zero_mul, pow_zero, one_mul, Nat.add_zero] at hbase_le hN_lt heval
    have hN : (x.num.toNat * 2 ^ (2 * u.length + 1)) / x.den = 2 ^ u.length + decodeNatB u := by omega
    have htrue : regTentRel words u [] = true :=
      (FiniteAutomata.decideWord_iff words u).mpr hmem
    have hbits0 : ∀ k : Nat, bitsOfNat 0 k = [] := fun _ => rfl
    rw [heval, hbits0, htrue]
    simp only [↓reduceIte, hN]
    unfold singleTentVal
    simp only [hxin.1, hxin.2, and_self, ↓reduceIte]
    simp only [wordIntervalLeft, wordIntervalRight,
      KF82DyadicRealAndPolyFnCore.Dyadic.toRat_ofNatPow2]
  · intro hnone
    by_cases h01 : 0 < x ∧ x < 1
    · rcases h01 with ⟨hx0, hx1⟩
      set n := scaleBand x
      set Q := 2 * n + 1
      set N := (x.num.toNat * 2 ^ Q) / x.den
      have ⟨hL, hR, hNlo, hNhi⟩ := tent_micro_bounds hx0 hx1 0 0
      simp only [Nat.add_zero, pow_zero, Nat.mul_one, Nat.zero_add] at hL hR hNlo hNhi
      change (N : ℚ) / (2 : ℚ) ^ Q ≤ x at hL
      change x < ((N + 1 : Nat) : ℚ) / (2 : ℚ) ^ Q at hR
      change 2 ^ n ≤ N at hNlo
      change N < 2 ^ (n + 1) at hNhi
      have hNhi' : N < 2 * 2 ^ n := by rw [pow_succ, mul_comm] at hNhi; exact hNhi
      set u := bitsOfNat n (N - 2 ^ n)
      have hulen : u.length = n := bitsOfNat_length n _
      have hudec : decodeNatB u = N - 2 ^ n := decodeNatB_bitsOfNat (by omega)
      have hxlo : (wordIntervalLeft u).toRat ≤ x := by
        simp only [wordIntervalLeft, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_ofNatPow2, hulen, hudec]
        have : 2 ^ n + (N - 2 ^ n) = N := by omega
        rw [this]; exact hL
      have hxhi : x < (wordIntervalRight u).toRat := by
        simp only [wordIntervalRight, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_ofNatPow2, hulen, hudec]
        have : 2 ^ n + (N - 2 ^ n) + 1 = N + 1 := by omega
        rw [this]; exact hR
      have hu_not_mem : u ∉ words := fun hm =>
        hnone u ((List.mem_dedup).mpr hm) ⟨hxlo, hxhi⟩
      have hfalse : regTentRel words u [] = false := by
        cases hc : FiniteAutomata.decideWord words u
        · exact hc
        · exact absurd ((FiniteAutomata.decideWord_iff words u).mp hc) hu_not_mem
      have ⟨_, _, _, heval⟩ := tentFnVal_on_wordInterval (regTentRel words) 0 0 u hxlo hxhi
      simp only [Nat.zero_mul, pow_zero, one_mul, Nat.add_zero, hulen] at heval
      have hbits0 : ∀ k : Nat, bitsOfNat 0 k = [] := fun _ => rfl
      rw [heval, hbits0, hfalse]; rfl
    · unfold tentFnVal
      simp only [h01, ↓reduceIte]

/-- Exact maximum of `singleTentVal u` over dyadic interval `[a, b]` as an exact `KFDyadic`. -/
def singleTentMaxDyadic (u : Word) (a b : KFDyadic) : KFDyadic :=
  let au := wordIntervalLeft u
  let bu := wordIntervalRight u
  let mu := wordIntervalMid u
  let L := if a.toRat ≤ au.toRat then au else a
  let R := if b.toRat ≤ bu.toRat then b else bu
  if R.toRat < L.toRat then kfZero
  else if L.toRat ≤ mu.toRat ∧ mu.toRat ≤ R.toRat then wordIntervalPeak u
  else if R.toRat ≤ mu.toRat then R.sub au
  else bu.sub L

/-- Exact `Word`-level computation of `singleTentMaxDyadic u a b`. -/
def singleTentMaxW (u : Word) (aW bW : Word) : Word :=
  let auW := encodeDyadic (wordIntervalLeft u)
  let buW := encodeDyadic (wordIntervalRight u)
  let muW := encodeDyadic (wordIntervalMid u)
  let LW := maxDyadicW aW auW
  let RW := minDyadicW bW buW
  if isNegDyadicW (subDyadicW RW LW) then encodeDyadic kfZero
  else if leDyadicW LW muW && leDyadicW muW RW then encodeDyadic (wordIntervalPeak u)
  else if leDyadicW RW muW then subDyadicW RW auW
  else subDyadicW buW LW

private theorem singleTentMaxW_core (u : Word) {aFn bFn : Word → Word}
    (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun x => singleTentMaxW u (aFn x) (bFn x)) := by
  have hau := core_const (encodeDyadic (wordIntervalLeft u))
  have hbu := core_const (encodeDyadic (wordIntervalRight u))
  have hmu := core_const (encodeDyadic (wordIntervalMid u))
  have hL := core_maxDyadicW_of ha hau
  have hR := core_minDyadicW_of hb hbu
  have hc1 : CorePolyTimeFn (fun x =>
      [isNegDyadicW (subDyadicW (minDyadicW (bFn x) (encodeDyadic (wordIntervalRight u)))
        (maxDyadicW (aFn x) (encodeDyadic (wordIntervalLeft u))))]) :=
    core_headBool_of (core_fst_of (core_fst_of (core_subDyadicW_of hR hL)))
  have hc2 := core_andBool (core_leDyadicW_of hL hmu) (core_leDyadicW_of hmu hR)
  have hc3 := core_leDyadicW_of hR hmu
  exact (core_iteBool hc1 (core_const (encodeDyadic kfZero))
    (core_iteBool hc2 (core_const (encodeDyadic (wordIntervalPeak u)))
      (core_iteBool hc3 (core_subDyadicW_of hR hau) (core_subDyadicW_of hbu hL)))).of_eq
    fun _ => rfl

private theorem leDyadicW_eq_decide (x y : KFDyadic) :
    leDyadicW (encodeDyadic x) (encodeDyadic y) = decide (x.toRat ≤ y.toRat) := by
  cases hc : leDyadicW (encodeDyadic x) (encodeDyadic y)
  · have hnot : ¬ (x.toRat ≤ y.toRat) := fun h => by
      have := (leDyadicW_spec x y).mpr h; rw [hc] at this; cases this
    simp [hnot]
  · have hok := (leDyadicW_spec x y).mp hc
    simp [hok]

private theorem maxDyadicW_spec (x y : KFDyadic) :
    maxDyadicW (encodeDyadic x) (encodeDyadic y) =
      encodeDyadic (if x.toRat ≤ y.toRat then y else x) := by
  unfold maxDyadicW
  rw [leDyadicW_eq_decide]
  by_cases h : x.toRat ≤ y.toRat <;> simp [h]

private theorem minDyadicW_spec (x y : KFDyadic) :
    minDyadicW (encodeDyadic x) (encodeDyadic y) =
      encodeDyadic (if x.toRat ≤ y.toRat then x else y) := by
  unfold minDyadicW
  rw [leDyadicW_eq_decide]
  by_cases h : x.toRat ≤ y.toRat <;> simp [h]

private theorem singleTentMaxW_spec (u : Word) (a b : KFDyadic) :
    singleTentMaxW u (encodeDyadic a) (encodeDyadic b) =
      encodeDyadic (singleTentMaxDyadic u a b) := by
  unfold singleTentMaxW singleTentMaxDyadic
  dsimp only
  rw [maxDyadicW_spec, minDyadicW_spec]
  set L := if a.toRat ≤ (wordIntervalLeft u).toRat then wordIntervalLeft u else a
  set R := if b.toRat ≤ (wordIntervalRight u).toRat then b else wordIntervalRight u
  have hlt_eq : isNegDyadicW (subDyadicW (encodeDyadic R) (encodeDyadic L)) =
      decide (R.toRat < L.toRat) := by
    rw [subDyadicW_spec]
    cases hc : isNegDyadicW (encodeDyadic (R.sub L))
    · have hnot : ¬ (R.toRat < L.toRat) := fun h => by
        have hlt : (R.sub L).toRat < 0 := by
          rw [KF82DyadicRealAndPolyFnCore.Dyadic.toRat_sub]; linarith
        have := (isNegDyadicW_spec _).mpr hlt; rw [hc] at this; cases this
      simp [hnot]
    · have hlt := (isNegDyadicW_spec _).mp hc
      rw [KF82DyadicRealAndPolyFnCore.Dyadic.toRat_sub] at hlt
      have hok : R.toRat < L.toRat := by linarith
      simp [hok]
  rw [hlt_eq, leDyadicW_eq_decide, leDyadicW_eq_decide, leDyadicW_eq_decide,
    subDyadicW_spec, subDyadicW_spec]
  by_cases c1 : R.toRat < L.toRat
  · simp [c1]
  · simp only [c1, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases c2a : L.toRat ≤ (wordIntervalMid u).toRat
    · by_cases c2b : (wordIntervalMid u).toRat ≤ R.toRat
      · simp [c2a, c2b]
      · have c3 : R.toRat ≤ (wordIntervalMid u).toRat := le_of_not_ge c2b
        simp [c2a, c2b, c3]
    · have hnot3 : ¬ (R.toRat ≤ (wordIntervalMid u).toRat) := by linarith [le_of_not_gt c1]
      simp [c2a, hnot3]

private theorem singleTentMaxDyadic_spec (u : Word) {a b : KFDyadic} (_hab : a.toRat ≤ b.toRat) :
    0 ≤ (singleTentMaxDyadic u a b).toRat ∧
    (∀ x : ℚ, a.toRat ≤ x → x ≤ b.toRat →
      singleTentVal u x ≤ (singleTentMaxDyadic u a b).toRat) ∧
    (0 < (singleTentMaxDyadic u a b).toRat →
      ∃ d : KFDyadic, a.toRat ≤ d.toRat ∧ d.toRat ≤ b.toRat ∧
        singleTentVal u d.toRat = (singleTentMaxDyadic u a b).toRat) := by
  set au := wordIntervalLeft u
  set bu := wordIntervalRight u
  set mu := wordIntervalMid u
  set L := if a.toRat ≤ au.toRat then au else a
  set R := if b.toRat ≤ bu.toRat then b else bu
  have hmid : mu.toRat = (au.toRat + bu.toRat) / 2 := by
    simp [mu, au, bu, wordIntervalMid, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_midpoint]
  have hwidth : bu.toRat - au.toRat = (1 : ℚ) / (2 : ℚ) ^ (2 * u.length + 1) :=
    wordInterval_width u
  have hlt_ab : au.toRat < bu.toRat := (wordInterval_bounds u).2.1
  have hpeak : (wordIntervalPeak u).toRat = (bu.toRat - au.toRat) / 2 := by
    rw [hwidth]; simp only [wordIntervalPeak, kfOfNatPow2,
      KF82DyadicRealAndPolyFnCore.Dyadic.toRat_ofNatPow2]
    have : 2 * u.length + 2 = (2 * u.length + 1) + 1 := by omega
    rw [this, pow_succ]; ring
  have hL_ge_a : a.toRat ≤ L.toRat := by
    dsimp only [L]; split_ifs with h <;> [exact h; exact le_rfl]
  have hL_ge_au : au.toRat ≤ L.toRat := by
    dsimp only [L]; split_ifs with h <;> [exact le_rfl; exact le_of_not_ge h]
  have hR_le_b : R.toRat ≤ b.toRat := by
    dsimp only [R]; split_ifs with h <;> [exact le_rfl; exact le_of_not_ge h]
  have hR_le_bu : R.toRat ≤ bu.toRat := by
    dsimp only [R]; split_ifs with h <;> [exact h; exact le_rfl]
  have hL_eq : L.toRat = max a.toRat au.toRat := by
    dsimp only [L]; split_ifs with h
    · exact (max_eq_right h).symm
    · exact (max_eq_left (le_of_not_ge h)).symm
  have hR_eq : R.toRat = min b.toRat bu.toRat := by
    dsimp only [R]; split_ifs with h
    · exact (min_eq_left h).symm
    · exact (min_eq_right (le_of_not_ge h)).symm
  have hval_le_peak : ∀ x : ℚ, singleTentVal u x ≤ (wordIntervalPeak u).toRat := by
    intro x
    unfold singleTentVal
    split_ifs with h
    · rcases le_total (x - au.toRat) (bu.toRat - x) with h1 | h1
      · rw [min_eq_left h1]; linarith
      · rw [min_eq_right h1]; linarith
    · linarith
  have hdef : singleTentMaxDyadic u a b =
      if R.toRat < L.toRat then kfZero
      else if L.toRat ≤ mu.toRat ∧ mu.toRat ≤ R.toRat then wordIntervalPeak u
      else if R.toRat ≤ mu.toRat then R.sub au
      else bu.sub L := rfl
  rw [hdef]
  split_ifs with c1 c2 c3
  · simp only [kfZero, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_zero]
    refine ⟨le_rfl, fun x hxa hxb => ?_, fun hpos => absurd hpos (lt_irrefl (0 : ℚ))⟩
    unfold singleTentVal
    split_ifs with h
    · exfalso
      have h1 : L.toRat ≤ x := by rw [hL_eq]; exact max_le hxa h.1
      have h2 : x ≤ R.toRat := by rw [hR_eq]; exact le_min hxb (le_of_lt h.2)
      linarith
    · exact le_rfl
  · refine ⟨by linarith, fun x _ _ => hval_le_peak x, fun _ => ?_⟩
    refine ⟨mu, le_trans hL_ge_a c2.1, le_trans c2.2 hR_le_b, ?_⟩
    unfold singleTentVal
    have hmu_in : (wordIntervalLeft u).toRat ≤ mu.toRat ∧ mu.toRat < (wordIntervalRight u).toRat :=
      ⟨by linarith, by linarith⟩
    simp only [hmu_in.1, hmu_in.2, and_self, ↓reduceIte]
    have hd1 : mu.toRat - (wordIntervalLeft u).toRat = (bu.toRat - au.toRat) / 2 := by linarith
    have hd2 : (wordIntervalRight u).toRat - mu.toRat = (bu.toRat - au.toRat) / 2 := by linarith
    rw [hd1, hd2, min_self, hpeak]
  · simp only [KF82DyadicRealAndPolyFnCore.Dyadic.toRat_sub]
    have hLR : L.toRat ≤ R.toRat := le_of_not_gt c1
    have hR_ge_au : au.toRat ≤ R.toRat := le_trans hL_ge_au hLR
    refine ⟨by linarith, fun x hxa hxb => ?_, fun hpos => ?_⟩
    · unfold singleTentVal
      split_ifs with h
      · have hxR : x ≤ R.toRat := by rw [hR_eq]; exact le_min hxb (le_of_lt h.2)
        exact le_trans (min_le_left _ _) (by linarith)
      · linarith
    · refine ⟨R, le_trans hL_ge_a hLR, hR_le_b, ?_⟩
      unfold singleTentVal
      have hRin : (wordIntervalLeft u).toRat ≤ R.toRat ∧ R.toRat < (wordIntervalRight u).toRat :=
        ⟨hR_ge_au, by linarith⟩
      simp only [hRin.1, hRin.2, and_self, ↓reduceIte]
      exact min_eq_left (by linarith)
  · simp only [KF82DyadicRealAndPolyFnCore.Dyadic.toRat_sub]
    have hLR : L.toRat ≤ R.toRat := le_of_not_gt c1
    have hmu_lt_L : mu.toRat < L.toRat := by
      have h1 : mu.toRat < R.toRat := lt_of_not_ge c3
      by_contra hle
      exact c2 ⟨le_of_not_gt hle, le_of_lt h1⟩
    have hL_le_bu : L.toRat ≤ bu.toRat := le_trans hLR hR_le_bu
    refine ⟨by linarith, fun x hxa hxb => ?_, fun hpos => ?_⟩
    · unfold singleTentVal
      split_ifs with h
      · have hLx : L.toRat ≤ x := by rw [hL_eq]; exact max_le hxa h.1
        exact le_trans (min_le_right _ _) (by linarith)
      · linarith
    · refine ⟨L, hL_ge_a, le_trans hLR hR_le_b, ?_⟩
      unfold singleTentVal
      have hLin : (wordIntervalLeft u).toRat ≤ L.toRat ∧ L.toRat < (wordIntervalRight u).toRat :=
        ⟨hL_ge_au, by linarith⟩
      simp only [hLin.1, hLin.2, and_self, ↓reduceIte]
      exact min_eq_right (by linarith)

/-- Exact dyadic maximum of `regTentFn words` on `[a, b]` folded over `words.dedup`. -/
def regTentMaxDyadic (words : List Word) (a b : KFDyadic) : KFDyadic :=
  words.dedup.foldl
    (fun acc u =>
      let v := singleTentMaxDyadic u a b
      if acc.toRat ≤ v.toRat then v else acc)
    kfZero

/-- Exact `Word`-level computation of `regTentMaxDyadic words a b`. -/
def regTentMaxW (words : List Word) (aW bW : Word) : Word :=
  words.dedup.foldl (fun acc u => maxDyadicW acc (singleTentMaxW u aW bW)) (encodeDyadic kfZero)

private theorem regTentMaxW_core (words : List Word) {aFn bFn : Word → Word}
    (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun x => regTentMaxW words (aFn x) (bFn x)) := by
  unfold regTentMaxW
  generalize words.dedup = L
  have hgen : ∀ (L : List Word) (initFn : Word → Word), CorePolyTimeFn initFn →
      CorePolyTimeFn (fun x => L.foldl (fun acc u => maxDyadicW acc (singleTentMaxW u (aFn x) (bFn x)))
        (initFn x)) := by
    intro L
    induction L with
    | nil => intro initFn hinit; exact hinit
    | cons u us ih =>
        intro initFn hinit
        exact (ih (fun x => maxDyadicW (initFn x) (singleTentMaxW u (aFn x) (bFn x)))
          (core_maxDyadicW_of hinit (singleTentMaxW_core u ha hb))).of_eq
          fun _ => by rw [List.foldl_cons]
  exact hgen L (fun _ => encodeDyadic kfZero) (core_const _)

private theorem regTentMaxW_spec (words : List Word) (a b : KFDyadic) :
    regTentMaxW words (encodeDyadic a) (encodeDyadic b) =
      encodeDyadic (regTentMaxDyadic words a b) := by
  unfold regTentMaxW regTentMaxDyadic
  generalize words.dedup = L
  have hgen : ∀ (L : List Word) (init : KFDyadic),
      L.foldl (fun acc u => maxDyadicW acc (singleTentMaxW u (encodeDyadic a) (encodeDyadic b)))
        (encodeDyadic init) =
      encodeDyadic (L.foldl (fun acc u =>
        let v := singleTentMaxDyadic u a b
        if acc.toRat ≤ v.toRat then v else acc) init) := by
    intro L
    induction L with
    | nil => intro init; rfl
    | cons u us ih =>
        intro init
        rw [List.foldl_cons, List.foldl_cons, singleTentMaxW_spec, maxDyadicW_spec]
        exact ih _
  exact hgen L kfZero

/-- Unconditional polynomial-time parametric interval maximization for every regular-language tent
function `regTentFn words`. -/
theorem regTentFn_polyTimeIntervalMax (words : List Word) :
    PolyTimeIntervalMax (regTentFn words) := by
  let maxW : Word → Word := fun p => regTentMaxW words (fstWord (fstWord p)) (sndWord (fstWord p))
  have hmaxC : CorePolyTimeFn maxW :=
    regTentMaxW_core words (core_fst_of core_fst) (core_snd_of core_fst)
  refine ⟨maxW, (polyWordFn_iff_corePolyTimeFn _).mpr hmaxC, fun a b ha0 hab hb1 => ?_⟩
  set M := regTentMaxDyadic words a b
  have hfold_spec : ∀ (L : List Word) (init : KFDyadic),
      0 ≤ init.toRat →
      let res := L.foldl (fun acc u =>
        let v := singleTentMaxDyadic u a b
        if acc.toRat ≤ v.toRat then v else acc) init
      init.toRat ≤ res.toRat ∧
      (∀ u ∈ L, (singleTentMaxDyadic u a b).toRat ≤ res.toRat) ∧
      (res.toRat = init.toRat ∨ ∃ u ∈ L, res.toRat = (singleTentMaxDyadic u a b).toRat) := by
    intro L
    induction L with
    | nil => intro init _; exact ⟨le_rfl, (fun _ h => by cases h), Or.inl rfl⟩
    | cons u us ih =>
        intro init hinit
        set v := singleTentMaxDyadic u a b
        set init' := if init.toRat ≤ v.toRat then v else init
        have hinit'_ge : init.toRat ≤ init'.toRat ∧ v.toRat ≤ init'.toRat := by
          dsimp only [init']; split_ifs with h
          · exact ⟨h, le_rfl⟩
          · exact ⟨le_rfl, le_of_not_ge h⟩
        have hstep_eq :
            (u :: us).foldl (fun acc w =>
              let vw := singleTentMaxDyadic w a b
              if acc.toRat ≤ vw.toRat then vw else acc) init =
            us.foldl (fun acc w =>
              let vw := singleTentMaxDyadic w a b
              if acc.toRat ≤ vw.toRat then vw else acc) init' := rfl
        have ⟨h1, h2, h3⟩ := ih init' (le_trans hinit hinit'_ge.1)
        refine ⟨le_trans hinit'_ge.1 h1, fun w hw => ?_, ?_⟩
        · rcases List.mem_cons.mp hw with rfl | hwu
          · exact le_trans hinit'_ge.2 h1
          · exact h2 w hwu
        · rcases h3 with heq | ⟨w, hwu, heq⟩
          · rw [hstep_eq]
            by_cases h : init.toRat ≤ v.toRat
            · right; refine ⟨u, by simp, ?_⟩
              have hi' : init' = v := by dsimp only [init']; simp [h]
              exact heq.trans (congrArg KF82DyadicRealAndPolyFnCore.Dyadic.toRat hi')
            · left
              have hi' : init' = init := by dsimp only [init']; simp [h]
              exact heq.trans (congrArg KF82DyadicRealAndPolyFnCore.Dyadic.toRat hi')
          · right; exact ⟨w, List.mem_cons_of_mem u hwu, heq⟩
  have ⟨hM0_raw, hM_ge_raw, hM_att_raw⟩ := hfold_spec words.dedup kfZero (by simp [kfZero])
  have hM0 : 0 ≤ M.toRat := by
    simpa [M, regTentMaxDyadic, kfZero, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_zero] using hM0_raw
  have hM_ge : ∀ u ∈ words.dedup, (singleTentMaxDyadic u a b).toRat ≤ M.toRat := hM_ge_raw
  have hM_att : M.toRat = 0 ∨ ∃ u ∈ words.dedup, M.toRat = (singleTentMaxDyadic u a b).toRat := by
    simpa [M, regTentMaxDyadic, kfZero, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_zero] using hM_att_raw
  have hIsMax : IsIntervalMax (regTentFn words) a b (DyadicReal.ofDyadic M) := by
    refine ⟨fun d k n hda hdb => ?_, fun n k => ?_⟩
    · have happrox := (tentApproxEval_spec (regTentRel words) 0 0 d k).2.2
      have hval_le : tentFnVal (regTentRel words) 0 0 d.toRat ≤ M.toRat := by
        rw [regTentVal_eq_sum_dedup]
        have hnd := List.nodup_dedup words
        have hsum_le : ∀ L : List Word, L.Nodup →
            (∀ u ∈ L, (singleTentMaxDyadic u a b).toRat ≤ M.toRat) →
            (L.map fun u => singleTentVal u d.toRat).sum ≤ M.toRat := by
          intro L hnd' hbound
          induction L with
          | nil => simpa using hM0
          | cons u us ih =>
              obtain ⟨hnotmem, hndus⟩ := List.nodup_cons.mp hnd'
              simp only [List.map_cons, List.sum_cons]
              by_cases hu : (wordIntervalLeft u).toRat ≤ d.toRat ∧ d.toRat < (wordIntervalRight u).toRat
              · have hus0 : (us.map fun v => singleTentVal v d.toRat).sum = 0 :=
                  list_map_sum_eq_zero us (fun v => singleTentVal v d.toRat) fun v hv => by
                    have hne : u ≠ v := fun heq => hnotmem (heq ▸ hv)
                    have hdisj := wordInterval_disjoint hne d.toRat hu
                    simp only [singleTentVal, hdisj, ↓reduceIte]
                rw [hus0, add_zero]
                exact le_trans ((singleTentMaxDyadic_spec u hab).2.1 d.toRat hda hdb)
                  (hbound u (by simp))
              · have hu0 : singleTentVal u d.toRat = 0 := by simp [singleTentVal, hu]
                rw [hu0, zero_add]
                exact ih hndus fun v hv => hbound v (List.mem_cons_of_mem u hv)
        exact hsum_le words.dedup hnd hM_ge
      have h1 := (abs_le.mp happrox).2
      have hpow : (1 : ℚ) / (2 : ℚ) ^ (2 * k + 2) ≤ (1 : ℚ) / (2 : ℚ) ^ k :=
        inv_pow2_le_of_le (by omega)
      have hn_pos : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ n := div_pos zero_lt_one (two_pow_rat_pos n)
      change (tentApproxEval (regTentRel words) 0 0 d k).toRat ≤ M.toRat + _ + _
      linarith
    · by_cases hMpos : 0 < M.toRat
      · rcases hM_att with h0 | ⟨u, hu, hMu⟩
        · exfalso; linarith
        · have hupos : 0 < (singleTentMaxDyadic u a b).toRat := by linarith
          obtain ⟨d, hda, hdb, hdval⟩ := (singleTentMaxDyadic_spec u hab).2.2 hupos
          refine ⟨d, hda, hdb, ?_⟩
          have hd_in : (wordIntervalLeft u).toRat ≤ d.toRat ∧ d.toRat < (wordIntervalRight u).toRat := by
            by_contra hnot
            have hz : singleTentVal u d.toRat = 0 := by simp [singleTentVal, hnot]
            linarith
          have hval_eq : tentFnVal (regTentRel words) 0 0 d.toRat = M.toRat := by
            rw [regTentVal_eq_sum_dedup]
            have hsum_hit : ∀ L : List Word, L.Nodup → u ∈ L →
                (L.map fun v => singleTentVal v d.toRat).sum = singleTentVal u d.toRat := by
              intro L hnd' hum
              induction L with
              | nil => cases hum
              | cons w ws ih =>
                  obtain ⟨hnotmem, hndws⟩ := List.nodup_cons.mp hnd'
                  simp only [List.map_cons, List.sum_cons]
                  rcases List.mem_cons.mp hum with rfl | hws
                  · have hws0 : (ws.map fun v => singleTentVal v d.toRat).sum = 0 :=
                      list_map_sum_eq_zero ws (fun v => singleTentVal v d.toRat) fun v hv => by
                        have hne : u ≠ v := fun heq => hnotmem (heq ▸ hv)
                        have hdisj := wordInterval_disjoint hne d.toRat hd_in
                        simp only [singleTentVal, hdisj, ↓reduceIte]
                    rw [hws0, add_zero]
                  · have hne : u ≠ w := fun heq => hnotmem (heq ▸ hws)
                    have hw0 : singleTentVal w d.toRat = 0 := by
                      have hdisj := wordInterval_disjoint hne d.toRat hd_in
                      simp [singleTentVal, hdisj]
                    rw [hw0, zero_add]
                    exact ih hndws hws
            rw [hsum_hit words.dedup (List.nodup_dedup words) hu, hdval, ← hMu]
          have happrox := (tentApproxEval_spec (regTentRel words) 0 0 d k).2.2
          rw [hval_eq] at happrox
          have h1 := (abs_le.mp happrox).1
          have hpow : (1 : ℚ) / (2 : ℚ) ^ (2 * k + 2) ≤ (1 : ℚ) / (2 : ℚ) ^ k :=
            inv_pow2_le_of_le (by omega)
          have hn_pos : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ n := div_pos zero_lt_one (two_pow_rat_pos n)
          change M.toRat ≤ (tentApproxEval (regTentRel words) 0 0 d k).toRat + _ + _
          linarith
      · refine ⟨a, le_rfl, hab, ?_⟩
        have hMzero : M.toRat = 0 := le_antisymm (le_of_not_gt hMpos) hM0
        have hf0 := ((regTentFn words).inRange a k).1
        have h1 : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ n := div_pos zero_lt_one (two_pow_rat_pos n)
        have h2 : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ k := div_pos zero_lt_one (two_pow_rat_pos k)
        change M.toRat ≤ _
        linarith
  refine ⟨DyadicReal.ofDyadic M, hIsMax, fun n => ?_⟩
  dsimp only [maxW]
  rw [fstWord_pairWord, fstWord_pairWord, sndWord_pairWord, regTentMaxW_spec]
  rfl

/-- Exact indefinite integral of `singleTentVal u` on `[0, x]` in `ℚ`. -/
def singleTentIntRat (u : Word) (x : ℚ) : ℚ :=
  let au := (wordIntervalLeft u).toRat
  let bu := (wordIntervalRight u).toRat
  let mu := (wordIntervalMid u).toRat
  let A := (wordIntervalArea u).toRat
  if x ≤ au then 0
  else if bu ≤ x then A
  else if x ≤ mu then (x - au) * (x - au) / 2
  else A - (bu - x) * (bu - x) / 2

/-- Exact dyadic indefinite integral of `singleTentVal u` on `[0, t]`. -/
def singleTentIntDyadic (u : Word) (t : KFDyadic) : KFDyadic :=
  let au := wordIntervalLeft u
  let bu := wordIntervalRight u
  let mu := wordIntervalMid u
  if t.toRat ≤ au.toRat then kfZero
  else if bu.toRat ≤ t.toRat then wordIntervalArea u
  else if t.toRat ≤ mu.toRat then
    let d := t.sub au
    (d.mul d).mul KF82DyadicRealAndPolyFnCore.Dyadic.half
  else
    let d := bu.sub t
    (wordIntervalArea u).sub ((d.mul d).mul KF82DyadicRealAndPolyFnCore.Dyadic.half)

/-- Exact `Word`-level computation of `singleTentIntDyadic u t`. -/
def singleTentIntW (u : Word) (tW : Word) : Word :=
  let auW := encodeDyadic (wordIntervalLeft u)
  let buW := encodeDyadic (wordIntervalRight u)
  let muW := encodeDyadic (wordIntervalMid u)
  let halfW := encodeDyadic KF82DyadicRealAndPolyFnCore.Dyadic.half
  let areaW := encodeDyadic (wordIntervalArea u)
  if leDyadicW tW auW then encodeDyadic kfZero
  else if leDyadicW buW tW then areaW
  else if leDyadicW tW muW then
    let d := subDyadicW tW auW
    mulDyadicW (mulDyadicW d d) halfW
  else
    let d := subDyadicW buW tW
    subDyadicW areaW (mulDyadicW (mulDyadicW d d) halfW)

private theorem singleTentIntDyadic_toRat (u : Word) (t : KFDyadic) :
    (singleTentIntDyadic u t).toRat = singleTentIntRat u t.toRat := by
  unfold singleTentIntDyadic singleTentIntRat
  by_cases c1 : t.toRat ≤ (wordIntervalLeft u).toRat
  · simp [c1, kfZero]
  · simp only [c1, ↓reduceIte]
    by_cases c2 : (wordIntervalRight u).toRat ≤ t.toRat
    · simp [c2]
    · simp only [c2, ↓reduceIte]
      by_cases c3 : t.toRat ≤ (wordIntervalMid u).toRat
      · simp only [c3, ↓reduceIte, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_mul,
          KF82DyadicRealAndPolyFnCore.Dyadic.toRat_sub,
          KF82DyadicRealAndPolyFnCore.Dyadic.toRat_half]
        ring
      · simp only [c3, ↓reduceIte, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_sub,
          KF82DyadicRealAndPolyFnCore.Dyadic.toRat_mul,
          KF82DyadicRealAndPolyFnCore.Dyadic.toRat_half]
        ring

private theorem singleTentIntW_core (u : Word) {tFn : Word → Word} (ht : CorePolyTimeFn tFn) :
    CorePolyTimeFn (fun x => singleTentIntW u (tFn x)) := by
  have hau := core_const (encodeDyadic (wordIntervalLeft u))
  have hbu := core_const (encodeDyadic (wordIntervalRight u))
  have hmu := core_const (encodeDyadic (wordIntervalMid u))
  have hhalf := core_const (encodeDyadic KF82DyadicRealAndPolyFnCore.Dyadic.half)
  have harea := core_const (encodeDyadic (wordIntervalArea u))
  have hdL := core_subDyadicW_of ht hau
  have hdR := core_subDyadicW_of hbu ht
  have hqL := core_mulDyadicW_of (core_mulDyadicW_of hdL hdL) hhalf
  have hqR := core_subDyadicW_of harea (core_mulDyadicW_of (core_mulDyadicW_of hdR hdR) hhalf)
  exact (core_iteBool (core_leDyadicW_of ht hau) (core_const (encodeDyadic kfZero))
    (core_iteBool (core_leDyadicW_of hbu ht) harea
      (core_iteBool (core_leDyadicW_of ht hmu) hqL hqR))).of_eq fun _ => rfl

private theorem singleTentIntW_spec (u : Word) (t : KFDyadic) :
    singleTentIntW u (encodeDyadic t) = encodeDyadic (singleTentIntDyadic u t) := by
  unfold singleTentIntW singleTentIntDyadic
  dsimp only
  rw [leDyadicW_eq_decide, leDyadicW_eq_decide, leDyadicW_eq_decide]
  by_cases c1 : t.toRat ≤ (wordIntervalLeft u).toRat
  · simp [c1]
  · simp only [c1, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases c2 : (wordIntervalRight u).toRat ≤ t.toRat
    · simp [c2]
    · simp only [c2, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases c3 : t.toRat ≤ (wordIntervalMid u).toRat
      · simp only [c3, decide_true, ↓reduceIte, subDyadicW_spec, mulDyadicW_spec]
      · simp only [c3, decide_false, Bool.false_eq_true, ↓reduceIte, subDyadicW_spec, mulDyadicW_spec]

/-- Exact single-interval trapezoid increment formula: on any `[p, q]` inside one monotone piece of
`singleTentVal u`, `G(q) - G(p) = (q - p) * (g(p) + g(q)) / 2`. -/
private theorem singleTentIntRat_panel_bounds (u : Word) {x y : ℚ} (hxy : x ≤ y) :
    let au := (wordIntervalLeft u).toRat
    let bu := (wordIntervalRight u).toRat
    let ov := max 0 (min y bu - max x au)
    0 ≤ singleTentIntRat u y - singleTentIntRat u x ∧
    (¬(au ≤ x ∧ x < bu) → singleTentIntRat u y - singleTentIntRat u x ≤ ov * (y - x)) ∧
    ((au ≤ x ∧ x < bu) →
      |(singleTentIntRat u y - singleTentIntRat u x) - (y - x) * singleTentVal u x| ≤
        (y - x) * (y - x)) := by
  set au := (wordIntervalLeft u).toRat
  set bu := (wordIntervalRight u).toRat
  set mu := (wordIntervalMid u).toRat
  set A := (wordIntervalArea u).toRat
  have hmid : mu = (au + bu) / 2 := by
    simp [mu, au, bu, wordIntervalMid, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_midpoint]
  have hwidth : bu - au = (1 : ℚ) / (2 : ℚ) ^ (2 * u.length + 1) := wordInterval_width u
  have hA : A = (bu - au) * (bu - au) / 4 := by
    rw [hwidth]; simp only [A, wordIntervalArea, kfOfNatPow2,
      KF82DyadicRealAndPolyFnCore.Dyadic.toRat_ofNatPow2]
    have h4 : (2 : ℚ) ^ (4 * u.length + 4) =
        (2 : ℚ) ^ (2 * u.length + 1) * (2 : ℚ) ^ (2 * u.length + 1) * 4 := by
      have : 4 * u.length + 4 = (2 * u.length + 1) + (2 * u.length + 1) + 2 := by omega
      rw [this, pow_add, pow_add]; norm_num
    rw [h4]
    have hnz := two_pow_rat_ne_zero (2 * u.length + 1)
    push_cast; field_simp [hnz]
  have hlt_ab : au < bu := (wordInterval_bounds u).2.1
  -- Exact closed-form evaluation of `singleTentIntRat` on each of the 4 regions:
  have hG_eq : ∀ z : ℚ,
      (z ≤ au → singleTentIntRat u z = 0) ∧
      (au ≤ z → z ≤ mu → singleTentIntRat u z = (z - au) * (z - au) / 2) ∧
      (mu ≤ z → z ≤ bu → singleTentIntRat u z = A - (bu - z) * (bu - z) / 2) ∧
      (bu ≤ z → singleTentIntRat u z = A) := by
    intro z
    have hGdef : singleTentIntRat u z =
        if z ≤ au then 0
        else if bu ≤ z then A
        else if z ≤ mu then (z - au) * (z - au) / 2
        else A - (bu - z) * (bu - z) / 2 := rfl
    rw [hGdef]
    refine ⟨fun h => by simp [h], fun h1 h2 => ?_, fun h1 h2 => ?_, fun h => ?_⟩
    · split_ifs with h0 hnb
      · have hz : z = au := le_antisymm h0 h1; subst hz; ring
      · linarith
      · rfl
    · split_ifs with h0 hb hm
      · linarith
      · have hz : z = bu := le_antisymm h2 hb; subst hz; ring
      · have hz : z = mu := le_antisymm hm h1
        subst hz
        rw [hA, hmid]; ring
      · rfl
    · split_ifs with h0
      · linarith
      · rfl
  -- Pointwise derivative bound: for every `p ≤ q` inside a single region,
  -- `0 ≤ G(q) - G(p) ≤ (q - p) * max(g(p), g(q))` and `G(q) - G(p) = (q - p) * (g_c(p) + g_c(q)) / 2`!
  -- Here `g_c(z) = max 0 (min (z - au) (bu - z))` is continuous everywhere (equals `singleTentVal u z`
  -- on `[au, bu)` and `0` outside!).
  let gc : ℚ → ℚ := fun z => max 0 (min (z - au) (bu - z))
  have hgc_eq : ∀ z : ℚ,
      (z ≤ au → gc z = 0) ∧
      (au ≤ z → z ≤ mu → gc z = z - au) ∧
      (mu ≤ z → z ≤ bu → gc z = bu - z) ∧
      (bu ≤ z → gc z = 0) := by
    intro z
    refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h => ?_⟩
    · dsimp only [gc]; rw [min_eq_left (by linarith), max_eq_left (by linarith)]
    · dsimp only [gc]; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    · dsimp only [gc]; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    · dsimp only [gc]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have hseg : ∀ p q : ℚ, p ≤ q →
      (q ≤ au ∨ (au ≤ p ∧ q ≤ mu) ∨ (mu ≤ p ∧ q ≤ bu) ∨ bu ≤ p) →
      singleTentIntRat u q - singleTentIntRat u p = (q - p) * (gc p + gc q) / 2 := by
    intro p q hpq hreg
    rcases hreg with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
    · rw [(hG_eq q).1 h, (hG_eq p).1 (le_trans hpq h),
        (hgc_eq q).1 h, (hgc_eq p).1 (le_trans hpq h)]; ring
    · rw [(hG_eq q).2.1 (le_trans h1 hpq) h2, (hG_eq p).2.1 h1 (le_trans hpq h2),
        (hgc_eq q).2.1 (le_trans h1 hpq) h2, (hgc_eq p).2.1 h1 (le_trans hpq h2)]; ring
    · rw [(hG_eq q).2.2.1 (le_trans h1 hpq) h2, (hG_eq p).2.2.1 h1 (le_trans hpq h2),
        (hgc_eq q).2.2.1 (le_trans h1 hpq) h2, (hgc_eq p).2.2.1 h1 (le_trans hpq h2)]; ring
    · rw [(hG_eq q).2.2.2 (le_trans h hpq), (hG_eq p).2.2.2 h,
        (hgc_eq q).2.2.2 (le_trans h hpq), (hgc_eq p).2.2.2 h]; ring
  -- Split `[x, y]` at the 3 breakpoints `au < mu < bu` via clamping to `[x, y]`:
  set p₁ := max x (min y au)
  set p₂ := max x (min y mu)
  set p₃ := max x (min y bu)
  have hx1 : x ≤ p₁ := le_max_left _ _
  have h12 : p₁ ≤ p₂ := max_le_max_left x (min_le_min_left y (by linarith))
  have h23 : p₂ ≤ p₃ := max_le_max_left x (min_le_min_left y (by linarith))
  have h3y : p₃ ≤ y := max_le hxy (min_le_left _ _)
  have hR0 : p₁ ≤ au ∨ x = p₁ := by
    rcases le_total x au with h | h
    · left; exact max_le h (min_le_right _ _)
    · right; dsimp only [p₁]; rw [max_eq_left (le_trans (min_le_right _ _) h)]
  have hS0 : singleTentIntRat u p₁ - singleTentIntRat u x = 0 := by
    rcases hR0 with h | heq
    · rw [(hG_eq p₁).1 h, (hG_eq x).1 (le_trans hx1 h)]; ring
    · rw [← heq, sub_self]
  have hS3 : singleTentIntRat u y - singleTentIntRat u p₃ = 0 := by
    rcases le_total bu y with h | h
    · have hp3 : bu ≤ p₃ := le_trans (le_min h le_rfl) (le_max_right _ _)
      rw [(hG_eq y).2.2.2 h, (hG_eq p₃).2.2.2 hp3]; ring
    · have hp3 : p₃ = y := by dsimp only [p₃]; rw [min_eq_left h, max_eq_right hxy]
      rw [hp3, sub_self]
  have hS1 : singleTentIntRat u p₂ - singleTentIntRat u p₁ = (p₂ - p₁) * (gc p₁ + gc p₂) / 2 := by
    rcases eq_or_lt_of_le h12 with heq | hlt
    · rw [heq]; ring
    · refine hseg p₁ p₂ h12 (Or.inr (Or.inl ⟨?_, ?_⟩))
      · have h1 : p₁ ≤ y := le_trans h12 (le_trans h23 h3y)
        rcases le_total x au with h | h
        · rcases le_total y au with hy | hy
          · exfalso
            have hp1 : p₁ = y := by dsimp only [p₁]; rw [min_eq_left hy, max_eq_right hxy]
            have hp2 : p₂ = y := by dsimp only [p₂]; rw [min_eq_left (by linarith), max_eq_right hxy]
            linarith
          · dsimp only [p₁]; rw [min_eq_right hy, max_eq_right h]
        · exact le_trans h hx1
      · rcases le_total x mu with h | h
        · exact max_le h (min_le_right _ _)
        · exfalso
          have hp1 : p₁ = x := by dsimp only [p₁]; rw [max_eq_left (le_trans (min_le_right _ _) (by linarith))]
          have hp2 : p₂ = x := by dsimp only [p₂]; rw [max_eq_left (le_trans (min_le_right _ _) h)]
          linarith
  have hS2 : singleTentIntRat u p₃ - singleTentIntRat u p₂ = (p₃ - p₂) * (gc p₂ + gc p₃) / 2 := by
    rcases eq_or_lt_of_le h23 with heq | hlt
    · rw [heq]; ring
    · refine hseg p₂ p₃ h23 (Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩)))
      · rcases le_total x mu with h | h
        · rcases le_total y mu with hy | hy
          · exfalso
            have hp2 : p₂ = y := by dsimp only [p₂]; rw [min_eq_left hy, max_eq_right hxy]
            have hp3 : p₃ = y := by dsimp only [p₃]; rw [min_eq_left (by linarith), max_eq_right hxy]
            linarith
          · dsimp only [p₂]; rw [min_eq_right hy, max_eq_right h]
        · exact le_trans h (le_trans hx1 h12)
      · rcases le_total x bu with h | h
        · exact max_le h (min_le_right _ _)
        · exfalso
          have hp2 : p₂ = x := by dsimp only [p₂]; rw [max_eq_left (le_trans (min_le_right _ _) (by linarith))]
          have hp3 : p₃ = x := by dsimp only [p₃]; rw [max_eq_left (le_trans (min_le_right _ _) h)]
          linarith
  have htele : singleTentIntRat u y - singleTentIntRat u x =
      (p₂ - p₁) * (gc p₁ + gc p₂) / 2 + (p₃ - p₂) * (gc p₂ + gc p₃) / 2 := by
    linarith
  have hgc_nn : ∀ z : ℚ, 0 ≤ gc z := fun z => le_max_left _ _
  have hgc_lip : ∀ a b : ℚ, |gc a - gc b| ≤ |a - b| := by
    intro a b
    have hmin_lip : ∀ c d e f : ℚ, |min c d - min e f| ≤ max |c - e| |d - f| := by
      intro c d e f
      rw [abs_le]
      have h1 := abs_le.mp (le_max_left |c - e| |d - f|)
      have h2 := abs_le.mp (le_max_right |c - e| |d - f|)
      rcases le_total c d with hcd | hcd <;> rcases le_total e f with hef | hef
      · rw [min_eq_left hcd, min_eq_left hef]; constructor <;> linarith
      · rw [min_eq_left hcd, min_eq_right hef]; constructor <;> linarith
      · rw [min_eq_right hcd, min_eq_left hef]; constructor <;> linarith
      · rw [min_eq_right hcd, min_eq_right hef]; constructor <;> linarith
    have hmax_lip : ∀ c d : ℚ, |max 0 c - max 0 d| ≤ |c - d| := by
      intro c d; rw [abs_le]
      rcases le_total 0 c with hc | hc <;> rcases le_total 0 d with hd | hd
      · rw [max_eq_right hc, max_eq_right hd]; exact abs_le.mp le_rfl
      · rw [max_eq_right hc, max_eq_left hd]; have := abs_le.mp (le_rfl : |c - d| ≤ |c - d|); constructor <;> linarith
      · rw [max_eq_left hc, max_eq_right hd]; have := abs_le.mp (le_rfl : |c - d| ≤ |c - d|); constructor <;> linarith
      · rw [max_eq_left hc, max_eq_left hd]; simp
    have h1 := hmax_lip (min (a - au) (bu - a)) (min (b - au) (bu - b))
    have h2 := hmin_lip (a - au) (bu - a) (b - au) (bu - b)
    have h3 : |(a - au) - (b - au)| = |a - b| := by ring_nf
    have h4 : |(bu - a) - (bu - b)| = |a - b| := by
      rw [show (bu - a) - (bu - b) = -(a - b) by ring, abs_neg]
    rw [h3, h4, max_self] at h2
    exact le_trans h1 h2
  have hov_eq : p₃ - p₁ = max 0 (min y bu - max x au) := by
    dsimp only [p₁, p₃]
    rcases le_total (min y bu) (max x au) with h | h
    · have hrhs : max (0 : ℚ) (min y bu - max x au) = 0 := max_eq_left (by linarith)
      rw [hrhs]
      have hle : max x (min y bu) ≤ max x (min y au) := by
        rcases le_total x au with hxa | hxa
        · have h1 : min y bu ≤ au := by rwa [max_eq_right hxa] at h
          exact max_le_max_left x (le_min (min_le_left _ _) h1)
        · have h1 : min y bu ≤ x := by rwa [max_eq_left hxa] at h
          rw [max_eq_left h1]; exact le_max_left _ _
      linarith [le_trans h12 h23]
    · have hrhs : max (0 : ℚ) (min y bu - max x au) = min y bu - max x au :=
        max_eq_right (by linarith)
      rw [hrhs]
      have hmin_bu : x ≤ min y bu := le_trans (le_max_left x au) h
      rw [max_eq_right hmin_bu]
      rcases le_total x au with hxa | hxa
      · rw [max_eq_right hxa]
        have hya : au ≤ y := le_trans (by rw [max_eq_right hxa] at h; exact h) (min_le_left y bu)
        rw [min_eq_right hya, max_eq_right hxa]
      · rw [max_eq_left hxa, max_eq_left (le_trans (min_le_right y au) hxa)]
  refine ⟨?_, ?_, ?_⟩
  · rw [htele]
    have h1 : 0 ≤ (p₂ - p₁) * (gc p₁ + gc p₂) / 2 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith [hgc_nn p₁, hgc_nn p₂])) (by norm_num)
    have h2 : 0 ≤ (p₃ - p₂) * (gc p₂ + gc p₃) / 2 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith [hgc_nn p₂, hgc_nn p₃])) (by norm_num)
    linarith
  · intro hnot
    have hgcx : gc x = 0 := by
      by_cases h1 : x ≤ au
      · exact (hgc_eq x).1 h1
      · have h2 : bu ≤ x := by
          by_contra hlt; exact hnot ⟨le_of_not_ge h1, lt_of_not_ge hlt⟩
        exact (hgc_eq x).2.2.2 h2
    have hgc_bd : ∀ z : ℚ, x ≤ z → z ≤ y → gc z ≤ y - x := fun z hxz hzy => by
      have hl := hgc_lip z x
      rw [hgcx, sub_zero, abs_of_nonneg (hgc_nn z), abs_of_nonneg (by linarith)] at hl
      linarith
    have hb1 := hgc_bd p₁ hx1 (le_trans h12 (le_trans h23 h3y))
    have hb2 := hgc_bd p₂ (le_trans hx1 h12) (le_trans h23 h3y)
    have hb1 := hgc_bd p₁ hx1 (le_trans h12 (le_trans h23 h3y))
    have hb2 := hgc_bd p₂ (le_trans hx1 h12) (le_trans h23 h3y)
    have hb3 := hgc_bd p₃ (le_trans hx1 (le_trans h12 h23)) h3y
    rw [htele, ← hov_eq]
    have hm1 : (p₂ - p₁) * ((gc p₁ + gc p₂) / 2) ≤ (p₂ - p₁) * (y - x) :=
      mul_le_mul_of_nonneg_left (by linarith only [hb1, hb2]) (by linarith only [h12])
    have hm2 : (p₃ - p₂) * ((gc p₂ + gc p₃) / 2) ≤ (p₃ - p₂) * (y - x) :=
      mul_le_mul_of_nonneg_left (by linarith only [hb2, hb3]) (by linarith only [h23])
    have hmul_eq : (p₂ - p₁) * (y - x) + (p₃ - p₂) * (y - x) = (p₃ - p₁) * (y - x) := by ring
    have hd1 : (p₂ - p₁) * (gc p₁ + gc p₂) / 2 = (p₂ - p₁) * ((gc p₁ + gc p₂) / 2) := by ring
    have hd2 : (p₃ - p₂) * (gc p₂ + gc p₃) / 2 = (p₃ - p₂) * ((gc p₂ + gc p₃) / 2) := by ring
    linarith only [hm1, hm2, hmul_eq, hd1, hd2]
  · intro hin
    have hgcx : gc x = singleTentVal u x := by
      have hst : singleTentVal u x = if au ≤ x ∧ x < bu then min (x - au) (bu - x) else 0 := rfl
      rw [hst]
      simp only [hin.1, hin.2, and_self, ↓reduceIte]
      dsimp only [gc]
      exact max_eq_right (le_min (by linarith) (by linarith))
    have hgc_near : ∀ z : ℚ, x ≤ z → z ≤ y → |gc z - gc x| ≤ y - x := fun z hxz hzy => by
      have hl := hgc_lip z x
      rw [abs_of_nonneg (show (0 : ℚ) ≤ z - x by linarith)] at hl
      linarith
    have hb1 := abs_le.mp (hgc_near p₁ hx1 (le_trans h12 (le_trans h23 h3y)))
    have hb2 := abs_le.mp (hgc_near p₂ (le_trans hx1 h12) (le_trans h23 h3y))
    have hb3 := abs_le.mp (hgc_near p₃ (le_trans hx1 (le_trans h12 h23)) h3y)
    have hpx : p₁ = x := by
      dsimp only [p₁]; rw [max_eq_left (le_trans (min_le_right y au) hin.1)]
    have hgcx_bd : gc x ≤ bu - x := by
      dsimp only [gc]; rw [max_eq_right (le_min (by linarith) (by linarith))]; exact min_le_right _ _
    have hrem : (y - p₃) * gc x ≤ (y - p₃) * (y - x) := by
      by_cases hyb : y ≤ bu
      · have hp3 : p₃ = y := by dsimp only [p₃]; rw [min_eq_left hyb, max_eq_right hxy]
        rw [hp3]; simp
      · have hp3 : p₃ = bu := by
          dsimp only [p₃]; rw [min_eq_right (le_of_not_ge hyb), max_eq_right (le_of_lt hin.2)]
        have h1 : gc x ≤ y - x := by linarith
        exact mul_le_mul_of_nonneg_left h1 (by linarith only [h3y])
    rw [← hgcx, htele, hpx, abs_le]
    have hp2x : 0 ≤ p₂ - x := by linarith only [hx1, h12, hpx]
    have hp32 : 0 ≤ p₃ - p₂ := by linarith only [h23]
    have hyp3 : 0 ≤ y - p₃ := by linarith only [h3y]
    have hyx : y - x = (p₂ - x) + (p₃ - p₂) + (y - p₃) := by ring
    have hd1 : (p₂ - x) * (gc x + gc p₂) / 2 = (p₂ - x) * ((gc x + gc p₂) / 2) := by ring
    have hd2 : (p₃ - p₂) * (gc p₂ + gc p₃) / 2 = (p₃ - p₂) * ((gc p₂ + gc p₃) / 2) := by ring
    constructor
    · -- Lower bound: `-(y - x)^2 ≤ (G(y) - G(x)) - (y - x) * gc x`
      have h1 : (p₂ - x) * (gc x - (y - x)) ≤ (p₂ - x) * ((gc x + gc p₂) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [hb2.1, hxy]) hp2x
      have h2 : (p₃ - p₂) * (gc x - (y - x)) ≤ (p₃ - p₂) * ((gc p₂ + gc p₃) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [hb2.1, hb3.1]) hp32
      have hlin1 : (p₂ - x) * (gc x - (y - x)) + (p₃ - p₂) * (gc x - (y - x)) - (y - x) * gc x =
          -((p₂ - x) + (p₃ - p₂)) * (y - x) - (y - p₃) * gc x := by rw [hyx]; ring
      have hlin2 : (y - x) * (y - x) =
          ((p₂ - x) + (p₃ - p₂)) * (y - x) + (y - p₃) * (y - x) := by rw [hyx]; ring
      linarith only [h1, h2, hrem, hlin1, hlin2, hd1, hd2]
    · -- Upper bound: `(G(y) - G(x)) - (y - x) * gc x ≤ (y - x)^2`
      have h1 : (p₂ - x) * ((gc x + gc p₂) / 2) ≤ (p₂ - x) * (gc x + (y - x)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hb2.2, hxy]) hp2x
      have h2 : (p₃ - p₂) * ((gc p₂ + gc p₃) / 2) ≤ (p₃ - p₂) * (gc x + (y - x)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hb2.2, hb3.2]) hp32
      have h3 : 0 ≤ (y - p₃) * (gc x + (y - x)) :=
        mul_nonneg hyp3 (by linarith only [hgc_nn x, hxy])
      have hlin : (p₂ - x) * (gc x + (y - x)) + (p₃ - p₂) * (gc x + (y - x)) +
          (y - p₃) * (gc x + (y - x)) = (y - x) * gc x + (y - x) * (y - x) := by rw [hyx]; ring
      linarith only [h1, h2, h3, hlin, hd1, hd2]

/-- Sum of overlap lengths of pairwise-disjoint `[wordIntervalLeft u, wordIntervalRight u)` with
`[x, y]` never exceeds `y - x`. -/
private theorem disjoint_wordInterval_overlap_sum_le (L : List Word) (hnd : L.Nodup)
    {x y : ℚ} (hxy : x ≤ y) :
    (L.map fun u => max 0 (min y (wordIntervalRight u).toRat -
      max x (wordIntervalLeft u).toRat)).sum ≤ y - x := by
  -- Proof by inserting breakpoints or simpler: prove the stronger statement that for any
  -- finite list `L` of pairwise-disjoint half-open intervals `[a_u, b_u)`, the sum of
  -- `max 0 (min y b_u - max x a_u)` is `≤ y - x` by induction on `L.length` splitting `[x, y]`
  -- around the leftmost interval overlapping `[x, y]`!
  induction hlen : L.length using Nat.strong_induction_on generalizing L x y with
  | _ n ih =>
      -- Filter to intervals strictly overlapping `[x, y]`.
      let active := L.filter fun u => decide (max x (wordIntervalLeft u).toRat <
        min y (wordIntervalRight u).toRat)
      have hsum_eq : (L.map fun u => max 0 (min y (wordIntervalRight u).toRat -
            max x (wordIntervalLeft u).toRat)).sum =
          (active.map fun u => min y (wordIntervalRight u).toRat -
            max x (wordIntervalLeft u).toRat).sum := by
        clear ih hnd hlen
        induction L with
        | nil => simp [active]
        | cons u us ihu =>
            dsimp only [active]
            by_cases h : max x (wordIntervalLeft u).toRat < min y (wordIntervalRight u).toRat
            · simp only [List.filter_cons, h, decide_true, ↓reduceIte, List.map_cons, List.sum_cons,
                max_eq_right (by linarith : (0 : ℚ) ≤ min y (wordIntervalRight u).toRat -
                  max x (wordIntervalLeft u).toRat)]
              rw [ihu]
            · simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, ↓reduceIte,
                List.map_cons, List.sum_cons,
                max_eq_left (by linarith : min y (wordIntervalRight u).toRat -
                  max x (wordIntervalLeft u).toRat ≤ 0), zero_add]
              rw [ihu]
      rw [hsum_eq]
      cases hact : active with
      | nil => simp; linarith
      | cons u₀ rest =>
          -- Pick an element `u* ∈ active` with minimal `wordIntervalLeft u*`.
          have hpick : ∀ (M : List Word), M ≠ [] →
              ∃ u ∈ M, ∀ v ∈ M, (wordIntervalLeft u).toRat ≤ (wordIntervalLeft v).toRat := by
            intro M
            induction M with
            | nil => intro h; exact absurd rfl h
            | cons a t iht =>
                intro _
                cases t with
                | nil => exact ⟨a, by simp, fun v hv => by simp at hv; subst hv; exact le_rfl⟩
                | cons b bs =>
                    obtain ⟨m, hm, hmin⟩ := iht (by simp)
                    rcases le_total (wordIntervalLeft a).toRat (wordIntervalLeft m).toRat with h | h
                    · refine ⟨a, by simp, fun v hv => ?_⟩
                      rcases List.mem_cons.mp hv with rfl | hvt
                      · exact le_rfl
                      · exact le_trans h (hmin v hvt)
                    · refine ⟨m, List.mem_cons_of_mem a hm, fun v hv => ?_⟩
                      rcases List.mem_cons.mp hv with rfl | hvt
                      · exact h
                      · exact hmin v hvt
          obtain ⟨u, hu_mem, hu_min⟩ := hpick active (by rw [hact]; simp)
          have hnd_act : active.Nodup := List.Nodup.filter _ hnd
          have hact_mem : ∀ v ∈ active, v ∈ L ∧
              max x (wordIntervalLeft v).toRat < min y (wordIntervalRight v).toRat := by
            intro v hv
            have := List.mem_filter.mp hv
            exact ⟨this.1, of_decide_eq_true this.2⟩
          have hu_ov := (hact_mem u hu_mem).2
          set y' := min y (wordIntervalRight u).toRat
          have hxy' : x ≤ y' := le_trans (le_max_left x _) (le_of_lt hu_ov)
          have hy'y : y' ≤ y := min_le_left _ _
          let other := active.erase u
          have hother_len : other.length < n := by
            have h1 : other.length + 1 = active.length := by
              rw [List.length_erase_of_mem hu_mem]
              have hpos : 0 < active.length := by rw [hact]; simp
              omega
            have h2 : active.length ≤ L.length := List.length_filter_le _ _
            omega
          have hother_nd : other.Nodup := List.Nodup.erase u hnd_act
          -- Every `v ∈ other` lies strictly to the right of `y'`, so its overlap with `[x, y]`
          -- equals its overlap with `[y', y]`!
          have hother_right : ∀ v ∈ other, (wordIntervalRight u).toRat ≤ (wordIntervalLeft v).toRat := by
            intro v hv
            have hv_act : v ∈ active := List.mem_of_mem_erase hv
            have hne : u ≠ v := fun heq => by
              subst heq
              exact (List.Nodup.not_mem_erase hnd_act) hv
            have hle := hu_min v hv_act
            by_contra hlt
            have hlt' : (wordIntervalLeft v).toRat < (wordIntervalRight u).toRat := lt_of_not_ge hlt
            have hv_in_u : (wordIntervalLeft u).toRat ≤ (wordIntervalLeft v).toRat ∧
                (wordIntervalLeft v).toRat < (wordIntervalRight u).toRat := ⟨hle, hlt'⟩
            have hv_in_v : (wordIntervalLeft v).toRat ≤ (wordIntervalLeft v).toRat ∧
                (wordIntervalLeft v).toRat < (wordIntervalRight v).toRat :=
              ⟨le_rfl, (wordInterval_bounds v).2.1⟩
            exact wordInterval_disjoint hne _ hv_in_u hv_in_v
          have hsplit_sum : (active.map fun v => min y (wordIntervalRight v).toRat -
                max x (wordIntervalLeft v).toRat).sum =
              (y' - max x (wordIntervalLeft u).toRat) +
              (other.map fun v => max 0 (min y (wordIntervalRight v).toRat -
                max y' (wordIntervalLeft v).toRat)).sum := by
            have hperm : active.Perm (u :: other) := List.perm_cons_erase hu_mem
            rw [List.Perm.sum_eq (hperm.map _), List.map_cons, List.sum_cons]
            congr 1
            refine congrArg List.sum (List.map_congr_left fun v hv => ?_)
            have hvr := hother_right v hv
            have hv_act := List.mem_of_mem_erase hv
            have hv_ov := (hact_mem v hv_act).2
            have hy'_le_av : y' ≤ (wordIntervalLeft v).toRat := le_trans (min_le_right _ _) hvr
            have hx_le_av : x ≤ (wordIntervalLeft v).toRat := le_trans hxy' hy'_le_av
            rw [max_eq_right hx_le_av, max_eq_right hy'_le_av]
            have hpos : (0 : ℚ) ≤ min y (wordIntervalRight v).toRat - (wordIntervalLeft v).toRat := by
              rw [max_eq_right hx_le_av] at hv_ov; linarith
            exact (max_eq_right hpos).symm
          rw [← hact, hsplit_sum]
          have hih := ih other.length hother_len other hother_nd hy'y rfl
          have h1 : y' - max x (wordIntervalLeft u).toRat ≤ y' - x := by
            linarith [le_max_left x (wordIntervalLeft u).toRat]
          linarith

/-- Total panel error bound for `regTentFn words` on any subinterval `[x, y]`:
`|(G_total(y) - G_total(x)) - (y - x) * tentFnVal ... x| ≤ 2 * (y - x)^2`, independent of
`words.length`! -/
private theorem regTentInt_panel_error (words : List Word) {x y : ℚ} (hxy : x ≤ y) :
    |((words.dedup.map fun u => singleTentIntRat u y).sum -
      (words.dedup.map fun u => singleTentIntRat u x).sum) -
      (y - x) * tentFnVal (regTentRel words) 0 0 x| ≤ 2 * (y - x) * (y - x) := by
  rw [regTentVal_eq_sum_dedup, list_sum_sub_rat]
  set L := words.dedup
  have hnd : L.Nodup := List.nodup_dedup words
  have hdisj_ov := disjoint_wordInterval_overlap_sum_le L hnd hxy
  by_cases hex : ∃ u₀ ∈ L, (wordIntervalLeft u₀).toRat ≤ x ∧ x < (wordIntervalRight u₀).toRat
  · obtain ⟨u₀, hu₀, hxin⟩ := hex
    let rest := L.erase u₀
    have hperm : L.Perm (u₀ :: rest) := List.perm_cons_erase hu₀
    have hrest_miss : ∀ u ∈ rest, ¬((wordIntervalLeft u).toRat ≤ x ∧ x < (wordIntervalRight u).toRat) := by
      intro u hu
      have hne : u₀ ≠ u := fun heq => by subst heq; exact (List.Nodup.not_mem_erase hnd) hu
      exact wordInterval_disjoint hne x hxin
    have hf_eq : (L.map fun u => singleTentVal u x).sum = singleTentVal u₀ x := by
      rw [List.Perm.sum_eq (hperm.map _), List.map_cons, List.sum_cons]
      have hrest0 : (rest.map fun u => singleTentVal u x).sum = 0 :=
        list_map_sum_eq_zero rest _ fun u hu => by simp [singleTentVal, hrest_miss u hu]
      rw [hrest0, add_zero]
    rw [hf_eq, List.Perm.sum_eq (hperm.map _), List.map_cons, List.sum_cons]
    have hsplit : (singleTentIntRat u₀ y - singleTentIntRat u₀ x) +
        (rest.map fun u => singleTentIntRat u y - singleTentIntRat u x).sum -
        (y - x) * singleTentVal u₀ x =
        ((singleTentIntRat u₀ y - singleTentIntRat u₀ x) - (y - x) * singleTentVal u₀ x) +
        (rest.map fun u => singleTentIntRat u y - singleTentIntRat u x).sum := by ring
    rw [hsplit]
    have htri := abs_add_le
      ((singleTentIntRat u₀ y - singleTentIntRat u₀ x) - (y - x) * singleTentVal u₀ x)
      (rest.map fun u => singleTentIntRat u y - singleTentIntRat u x).sum
    have h0 := (singleTentIntRat_panel_bounds u₀ hxy).2.2 hxin
    have hrest_nn : 0 ≤ (rest.map fun u => singleTentIntRat u y - singleTentIntRat u x).sum :=
      list_map_sum_nonneg rest _ fun u _ => (singleTentIntRat_panel_bounds u hxy).1
    have hrest_ub : (rest.map fun u => singleTentIntRat u y - singleTentIntRat u x).sum ≤
        (y - x) * (y - x) := by
      have hterm : (rest.map fun u => singleTentIntRat u y - singleTentIntRat u x).sum ≤
          (rest.map fun u => max 0 (min y (wordIntervalRight u).toRat -
            max x (wordIntervalLeft u).toRat) * (y - x)).sum :=
        list_map_sum_le rest _ _ fun u hu =>
          (singleTentIntRat_panel_bounds u hxy).2.1 (hrest_miss u hu)
      have hpull : (rest.map fun u => max 0 (min y (wordIntervalRight u).toRat -
            max x (wordIntervalLeft u).toRat) * (y - x)).sum =
          (rest.map fun u => max 0 (min y (wordIntervalRight u).toRat -
            max x (wordIntervalLeft u).toRat)).sum * (y - x) := by
        generalize rest = xs
        induction xs with
        | nil => simp
        | cons w ws ihw =>
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ihw, add_mul]
      have hrest_ov : (rest.map fun u => max 0 (min y (wordIntervalRight u).toRat -
            max x (wordIntervalLeft u).toRat)).sum ≤ y - x :=
        disjoint_wordInterval_overlap_sum_le rest (List.Nodup.erase u₀ hnd) hxy
      rw [hpull] at hterm
      nlinarith
    rw [abs_of_nonneg hrest_nn] at htri
    linarith
  · have hall_miss : ∀ u ∈ L, ¬((wordIntervalLeft u).toRat ≤ x ∧ x < (wordIntervalRight u).toRat) :=
      fun u hu hin => hex ⟨u, hu, hin⟩
    have hf0 : (L.map fun u => singleTentVal u x).sum = 0 :=
      list_map_sum_eq_zero L _ fun u hu => by simp [singleTentVal, hall_miss u hu]
    rw [hf0, mul_zero, sub_zero]
    have hnn : 0 ≤ (L.map fun u => singleTentIntRat u y - singleTentIntRat u x).sum :=
      list_map_sum_nonneg L _ fun u _ => (singleTentIntRat_panel_bounds u hxy).1
    have hub : (L.map fun u => singleTentIntRat u y - singleTentIntRat u x).sum ≤
        (y - x) * (y - x) := by
      have hterm : (L.map fun u => singleTentIntRat u y - singleTentIntRat u x).sum ≤
          (L.map fun u => max 0 (min y (wordIntervalRight u).toRat -
            max x (wordIntervalLeft u).toRat) * (y - x)).sum :=
        list_map_sum_le L _ _ fun u hu =>
          (singleTentIntRat_panel_bounds u hxy).2.1 (hall_miss u hu)
      have hpull : (L.map fun u => max 0 (min y (wordIntervalRight u).toRat -
            max x (wordIntervalLeft u).toRat) * (y - x)).sum =
          (L.map fun u => max 0 (min y (wordIntervalRight u).toRat -
            max x (wordIntervalLeft u).toRat)).sum * (y - x) := by
        generalize L = xs
        induction xs with
        | nil => simp
        | cons w ws ihw =>
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ihw, add_mul]
      rw [hpull] at hterm
      nlinarith
    rw [abs_of_nonneg hnn]
    nlinarith

/-- Exact dyadic indefinite integral of `regTentFn words` on `[0, t]` summed over `words.dedup`. -/
def regTentIntDyadic (words : List Word) (t : KFDyadic) : KFDyadic :=
  words.dedup.foldl (fun acc u => acc.add (singleTentIntDyadic u t)) kfZero

/-- Exact `Word`-level computation of `regTentIntDyadic words t`. -/
def regTentIntW (words : List Word) (tW : Word) : Word :=
  words.dedup.foldl (fun acc u => addDyadicW acc (singleTentIntW u tW)) (encodeDyadic kfZero)

private theorem regTentIntW_core (words : List Word) {tFn : Word → Word} (ht : CorePolyTimeFn tFn) :
    CorePolyTimeFn (fun x => regTentIntW words (tFn x)) := by
  unfold regTentIntW
  generalize words.dedup = L
  have hgen : ∀ (L : List Word) (initFn : Word → Word), CorePolyTimeFn initFn →
      CorePolyTimeFn (fun x => L.foldl (fun acc u => addDyadicW acc (singleTentIntW u (tFn x)))
        (initFn x)) := by
    intro L
    induction L with
    | nil => intro initFn hinit; exact hinit
    | cons u us ih =>
        intro initFn hinit
        exact (ih (fun x => addDyadicW (initFn x) (singleTentIntW u (tFn x)))
          (core_addDyadicW_of hinit (singleTentIntW_core u ht))).of_eq
          fun _ => by rw [List.foldl_cons]
  exact hgen L (fun _ => encodeDyadic kfZero) (core_const _)

private theorem regTentIntW_spec (words : List Word) (t : KFDyadic) :
    regTentIntW words (encodeDyadic t) = encodeDyadic (regTentIntDyadic words t) := by
  unfold regTentIntW regTentIntDyadic
  generalize words.dedup = L
  have hgen : ∀ (L : List Word) (init : KFDyadic),
      L.foldl (fun acc u => addDyadicW acc (singleTentIntW u (encodeDyadic t))) (encodeDyadic init) =
      encodeDyadic (L.foldl (fun acc u => acc.add (singleTentIntDyadic u t)) init) := by
    intro L
    induction L with
    | nil => intro init; rfl
    | cons u us ih =>
        intro init
        rw [List.foldl_cons, List.foldl_cons, singleTentIntW_spec, addDyadicW_spec]
        exact ih _
  exact hgen L kfZero

private theorem regTentIntDyadic_toRat (words : List Word) (t : KFDyadic) :
    (regTentIntDyadic words t).toRat = (words.dedup.map fun u => singleTentIntRat u t.toRat).sum := by
  unfold regTentIntDyadic
  generalize words.dedup = L
  have hgen : ∀ (L : List Word) (init : KFDyadic),
      (L.foldl (fun acc u => acc.add (singleTentIntDyadic u t)) init).toRat =
        init.toRat + (L.map fun u => singleTentIntRat u t.toRat).sum := by
    intro L
    induction L with
    | nil => intro init; simp
    | cons u us ih =>
        intro init
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih,
          KF82DyadicRealAndPolyFnCore.Dyadic.toRat_add, singleTentIntDyadic_toRat]
        ring
  simpa [kfZero] using hgen L kfZero

/-- Unconditional polynomial-time indefinite Riemann integration for every regular-language tent
function `regTentFn words`. -/
theorem regTentFn_polyTimeIndefIntegral (words : List Word) :
    PolyTimeIndefIntegral (regTentFn words) := by
  let intW : Word → Word := fun p => regTentIntW words (fstWord p)
  have hintC : CorePolyTimeFn intW := regTentIntW_core words core_fst
  refine ⟨intW, (polyWordFn_iff_corePolyTimeFn _).mpr hintC, fun t ht0 ht1 => ?_⟩
  set I := regTentIntDyadic words t
  have hIsInt : IsIntervalIntegral (regTentFn words) kfZero t (DyadicReal.ofDyadic I) := by
    intro n m k hm hk
    set G : ℚ → ℚ := fun x => (words.dedup.map fun u => singleTentIntRat u x).sum
    have hI_eq : I.toRat = G t.toRat := regTentIntDyadic_toRat words t
    have hG0 : G 0 = 0 := by
      dsimp only [G]
      have hz : ∀ u ∈ words.dedup, singleTentIntRat u 0 = 0 := fun u _ => by
        have ⟨hbl, _, _, _, _⟩ := wordInterval_bounds u
        have hpos : (0 : ℚ) < (wordIntervalLeft u).toRat :=
          lt_of_lt_of_le (div_pos zero_lt_one (two_pow_rat_pos _)) hbl
        unfold singleTentIntRat
        simp [le_of_lt hpos]
      generalize words.dedup = L at hz ⊢
      induction L with
      | nil => rfl
      | cons w ws ih =>
          simp only [List.map_cons, List.sum_cons, hz w (by simp), zero_add]
          exact ih fun u hu => hz u (List.mem_cons_of_mem w hu)
    set h : ℚ := t.toRat / (2 : ℚ) ^ m
    have hh0 : 0 ≤ h := div_nonneg ht0 (le_of_lt (two_pow_rat_pos m))
    have htele : ∀ N : Nat, G ((N : ℚ) * h) - G 0 =
        ((List.range N).map fun j => G (((j + 1 : Nat) : ℚ) * h) - G ((j : ℚ) * h)).sum := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero, ← ih]
          ring
    have hGt_eq : G t.toRat =
        ((List.range (2 ^ m)).map fun j => G (((j + 1 : Nat) : ℚ) * h) - G ((j : ℚ) * h)).sum := by
      have h2mh : ((2 ^ m : Nat) : ℚ) * h = t.toRat := by
        dsimp only [h]; push_cast; exact mul_div_cancel₀ _ (two_pow_rat_ne_zero m)
      have := htele (2 ^ m)
      rw [h2mh, hG0, sub_zero] at this
      exact this
    have hpt_eq : ∀ j : Nat, (dyadicGridPt kfZero t m j).toRat = (j : ℚ) * h := fun j => by
      rw [dyadicGridPt_toRat]; simp [kfZero, h]; ring
    have hriem_exact : |G t.toRat - h * ((List.range (2 ^ m)).map fun (j : Nat) =>
          tentFnVal (regTentRel words) 0 0 ((j : ℚ) * h)).sum| ≤
        2 * t.toRat * t.toRat / (2 : ℚ) ^ m := by
      have hpull : h * ((List.range (2 ^ m)).map fun (j : Nat) =>
            tentFnVal (regTentRel words) 0 0 ((j : ℚ) * h)).sum =
          ((List.range (2 ^ m)).map fun (j : Nat) =>
            h * tentFnVal (regTentRel words) 0 0 ((j : ℚ) * h)).sum := by
        generalize List.range (2 ^ m) = xs
        induction xs with
        | nil => simp
        | cons x xs ih =>
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mul_add, ih]
      rw [hGt_eq, hpull, list_sum_sub_rat]
      have hbd := list_abs_sum_le_length_mul (List.range (2 ^ m))
        (fun (j : Nat) => (G (((j + 1 : Nat) : ℚ) * h) - G ((j : ℚ) * h)) -
          h * tentFnVal (regTentRel words) 0 0 ((j : ℚ) * h))
        (2 * h * h)
        (fun j _ => by
          have hstep : ((j + 1 : Nat) : ℚ) * h - (j : ℚ) * h = h := by push_cast; ring
          have hle : (j : ℚ) * h ≤ ((j + 1 : Nat) : ℚ) * h := by linarith
          have hpe := regTentInt_panel_error words hle
          rwa [hstep] at hpe)
      rw [List.length_range] at hbd
      have hrhs : ((2 ^ m : Nat) : ℚ) * (2 * h * h) = 2 * t.toRat * t.toRat / (2 : ℚ) ^ m := by
        dsimp only [h]; push_cast; have hnz := two_pow_rat_ne_zero m; field_simp [hnz]
      rwa [hrhs] at hbd
    have hriem_approx : |h * ((List.range (2 ^ m)).map fun (j : Nat) =>
          tentFnVal (regTentRel words) 0 0 ((j : ℚ) * h)).sum -
          riemannSumRat (regTentFn words) kfZero t m k| ≤
        (1 : ℚ) / (2 : ℚ) ^ (2 * k + 2) := by
      unfold riemannSumRat
      simp only [kfZero, KF82DyadicRealAndPolyFnCore.Dyadic.toRat_zero, sub_zero]
      change |h * _ - h * _| ≤ _
      rw [← mul_sub, abs_mul, abs_of_nonneg hh0, list_sum_sub_rat]
      have hbd := list_abs_sum_le_length_mul (List.range (2 ^ m))
        (fun (j : Nat) => tentFnVal (regTentRel words) 0 0 ((j : ℚ) * h) -
          ((regTentFn words).approxEval (dyadicGridPt kfZero t m j) k).toRat)
        ((1 : ℚ) / (2 : ℚ) ^ (2 * k + 2))
        (fun j _ => by
          have hsp := (tentApproxEval_spec (regTentRel words) 0 0 (dyadicGridPt kfZero t m j) k).2.2
          rw [hpt_eq j, abs_sub_comm] at hsp
          exact hsp)
      rw [List.length_range] at hbd
      have hmul := mul_le_mul_of_nonneg_left hbd hh0
      have hcancel : h * (((2 ^ m : Nat) : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ (2 * k + 2))) =
          t.toRat * ((1 : ℚ) / (2 : ℚ) ^ (2 * k + 2)) := by
        dsimp only [h]; push_cast; have hnz := two_pow_rat_ne_zero m; field_simp [hnz]
      rw [hcancel] at hmul
      have hpos : (0 : ℚ) < (1 : ℚ) / (2 : ℚ) ^ (2 * k + 2) := div_pos zero_lt_one (two_pow_rat_pos _)
      nlinarith
    have htri : |I.toRat - riemannSumRat (regTentFn words) kfZero t m k| ≤
        |G t.toRat - h * ((List.range (2 ^ m)).map fun (j : Nat) =>
          tentFnVal (regTentRel words) 0 0 ((j : ℚ) * h)).sum| +
        |h * ((List.range (2 ^ m)).map fun (j : Nat) =>
          tentFnVal (regTentRel words) 0 0 ((j : ℚ) * h)).sum -
          riemannSumRat (regTentFn words) kfZero t m k| := by
      rw [hI_eq]
      simpa [sub_add_sub_cancel] using abs_add_le
        (G t.toRat - h * ((List.range (2 ^ m)).map fun (j : Nat) =>
          tentFnVal (regTentRel words) 0 0 ((j : ℚ) * h)).sum)
        (h * ((List.range (2 ^ m)).map fun (j : Nat) =>
          tentFnVal (regTentRel words) 0 0 ((j : ℚ) * h)).sum -
          riemannSumRat (regTentFn words) kfZero t m k)
    have hm_ge : n + 4 ≤ m := by
      have hm0 : (regTentFn words).modulus (n + 3) = 2 * (n + 4) := by
        simp [regTentFn, tentRealFn, PolyTimeRealFn.modulus, tentModC, tentModK]
      omega
    have hterm1 : 2 * t.toRat * t.toRat / (2 : ℚ) ^ m ≤ (1 : ℚ) / (2 : ℚ) ^ (n + 1) := by
      have htt : t.toRat * t.toRat ≤ 1 := by nlinarith
      have h1 : 2 * t.toRat * t.toRat / (2 : ℚ) ^ m ≤ (2 : ℚ) / (2 : ℚ) ^ m := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt (two_pow_rat_pos m))
        linarith
      have h2 : (2 : ℚ) / (2 : ℚ) ^ m ≤ (2 : ℚ) / (2 : ℚ) ^ (n + 4) :=
        div_le_div_of_nonneg_left (by norm_num) (two_pow_rat_pos (n + 4))
          (by exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm_ge)
      have h3 : (2 : ℚ) / (2 : ℚ) ^ (n + 4) ≤ (1 : ℚ) / (2 : ℚ) ^ (n + 1) := by
        have hpow_eq : n + 4 = (n + 1) + 3 := by omega
        have h23 : (2 : ℚ) ^ 3 = 8 := by norm_num
        have hpos : (0 : ℚ) < (2 : ℚ) ^ (n + 1) := two_pow_rat_pos _
        rw [hpow_eq, pow_add, h23, div_le_div_iff₀ (mul_pos hpos (by norm_num : (0 : ℚ) < 8)) hpos]
        nlinarith
      linarith
    have hterm2 : (1 : ℚ) / (2 : ℚ) ^ (2 * k + 2) ≤ (1 : ℚ) / (2 : ℚ) ^ (n + 1) :=
      inv_pow2_le_of_le (by omega)
    have hsum : (1 : ℚ) / (2 : ℚ) ^ (n + 1) + (1 : ℚ) / (2 : ℚ) ^ (n + 1) = (1 : ℚ) / (2 : ℚ) ^ n := by
      rw [pow_succ]; ring
    change |I.toRat - riemannSumRat (regTentFn words) kfZero t m k| ≤ _
    linarith
  refine ⟨DyadicReal.ofDyadic I, hIsInt, fun n => ?_⟩
  dsimp only [intW]
  rw [fstWord_pairWord, regTentIntW_spec]
  rfl

/-- **Bridge 3 (`kf82_bridge_finite_automata`):**
Every regular finite-list language `FiniteAutomata.decideWord words` belongs unconditionally to
`InP`, its tent function `regTentFn words` is a `PolyTimeRealFn` admitting **unconditional**
polynomial-time maximization (`PolyTimeIntervalMax` & `PolyTimeGlobalMax`) and **unconditional**
polynomial-time Riemann integration (`PolyTimeIndefIntegral` & `PolyTimeDefIntegral`), and every
finite prefix of a diagonalizer is regular (`FiniteAutomata.diagonal_language_regular`). -/
theorem kf82_bridge_finite_automata :
    (∀ words : List Word,
      Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
      InP (FiniteAutomata.decideWord words) ∧
      PolyTimeIntervalMax (regTentFn words) ∧
      PolyTimeGlobalMax (regTentFn words) ∧
      PolyTimeIndefIntegral (regTentFn words) ∧
      PolyTimeDefIntegral (regTentFn words)) ∧
    (∀ (run : FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({input | FiniteDiagonal.language run p input = true} : Language Bool)) := by
  refine ⟨fun words => ⟨FiniteAutomata.list_language_regular words,
      decideWord_inP words,
      regTentFn_polyTimeIntervalMax words,
      polyTimeIntervalMax_implies_globalMax (regTentFn_polyTimeIntervalMax words),
      regTentFn_polyTimeIndefIntegral words,
      polyTimeIndefIntegral_implies_defIntegral (regTentFn_polyTimeIndefIntegral words)⟩,
    fun run p => FiniteAutomata.diagonal_language_regular run p⟩

/-! ## Section 4: Bridge 4 — `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- Every `InNP` language slice at input `x` is a 1-block existential `CKSAPTimeEqPSPACETheorem.QPred`
predicate decided in polynomial deterministic space via `dfsEval (sigmaATM ...)`. -/
theorem inNP_slice_in_cks_dspace {L : Lang} (hL : InNP L) :
    ∃ (ver : Word → Word → Bool) (cw kw : Nat),
      PolyWordFn (fun p => [ver (fstWord p) (sndWord p)]) ∧
      ∀ x : Word,
        let m := cw * (x.length + 1) ^ kw
        let V : List (List Bool) → Bool := fun ys =>
          match ys with | [w] => ver x w | _ => false
        (CKSAlternatingTimeVsSpaceCore.dfsEval (CKSAPTimeEqPSPACETheorem.sigmaATM m V)
            ⟨1, true, [], []⟩ (1 * (m + 1)) [] = true ↔ L x = true) ∧
        (∀ t' q, CKSAlternatingTimeVsSpaceCore.Calls (CKSAPTimeEqPSPACETheorem.sigmaATM m V)
            ⟨1, true, [], []⟩ (1 * (m + 1)) [] t' q →
            q.length ≤ 1 * (m + 1) ∧ ∀ i ∈ q, i < 2) := by
  obtain ⟨ver, cw, kw, hver, hspec⟩ := (inNP_iff_poly_verifier L).mp hL
  refine ⟨ver, cw, kw, hver, fun x => ?_⟩
  set m := cw * (x.length + 1) ^ kw
  set V : List (List Bool) → Bool := fun ys => match ys with | [w] => ver x w | _ => false
  have hcks := CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V 1 true
  have hqpred : CKSAPTimeEqPSPACETheorem.QPred m V 1 true [] ↔ L x = true := by
    rw [hspec x]
    simp [CKSAPTimeEqPSPACETheorem.QPred, V, m]
  exact ⟨hcks.1.trans hqpred, hcks.2⟩

/-- **Bridge 4 (`kf82_bridge_cks_aptime_pspace`):**
Unites Ko–Friedman's `P = NP ↔ PolyMax` and `FP = #P ↔ PolyInt` equivalences with the Chandra–Kozen–
Stockmeyer alternation theorems (`ALOGSPACE = P`, `APTIME = PSPACE`, `APSPACE = EXPTIME`, and
`inNP_slice_in_cks_dspace` placing every `InNP` verifier slice into `sigmaATM` / `DSPACE(poly)`). -/
theorem kf82_bridge_cks_aptime_pspace :
    ((∀ L : Lang, InNP L → InP L) ↔ (∀ f : PolyTimeRealFn, PolyTimeIntervalMax f)) ∧
    ((∀ g : Word → Nat, InSharpP g → InFP g) ↔ (∀ f : PolyTimeRealFn, PolyTimeIndefIntegral f)) ∧
    (∀ L : Lang, InNP L →
      ∃ (ver : Word → Word → Bool) (cw kw : Nat),
        PolyWordFn (fun p => [ver (fstWord p) (sndWord p)]) ∧
        ∀ x : Word,
          let m := cw * (x.length + 1) ^ kw
          let V : List (List Bool) → Bool := fun ys =>
            match ys with | [w] => ver x w | _ => false
          (CKSAlternatingTimeVsSpaceCore.dfsEval (CKSAPTimeEqPSPACETheorem.sigmaATM m V)
              ⟨1, true, [], []⟩ (1 * (m + 1)) [] = true ↔ L x = true) ∧
          (∀ t' q, CKSAlternatingTimeVsSpaceCore.Calls (CKSAPTimeEqPSPACETheorem.sigmaATM m V)
              ⟨1, true, [], []⟩ (1 * (m + 1)) [] t' q →
              q.length ≤ 1 * (m + 1) ∧ ∀ i ∈ q, i < 2)) ∧
    (∀ L, CKSAPTimeEqPSPACETheorem.PSPACE L → CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, CKSAPTimeEqPSPACETheorem.APTIME L → CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
    (∀ (qs : List Bool) (f : FiniteSearch.Formula qs.length),
      CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ = SelfReduciblePSPACE.evalQBF qs f) :=
  ⟨kf82_p_eq_np_iff_poly_maximization,
   kf82_fp_eq_sharpp_iff_poly_integration,
   fun _ hL => inNP_slice_in_cks_dspace hL,
   CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
   CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2,
   CKSAPTimeEqPSPACETheorem.qbfATM_eval⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (`Peano` Consistency Isolated Here) -/

/-- **Bridge 5 (`kf82_bridge_grand_barrier_synthesis`):**
Unites Ko–Friedman's exact real-function characterizations (`P = NP ↔ PolyMax`, `FP = #P ↔ PolyInt`,
unconditional `P`-time bisection, modulus sharpness, argmax non-uniqueness) with the choice-free
constructive separations of `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`
and the full 4-barrier synthesis `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`
(isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this bridge
and the unified atlas theorem). -/
theorem kf82_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ L : Lang, InNP L → InP L) ↔ (∀ f : PolyTimeRealFn, PolyTimeIntervalMax f)) ∧
    ((∀ g : Word → Nat, InSharpP g → InFP g) ↔ (∀ f : PolyTimeRealFn, PolyTimeIndefIntegral f)) ∧
    (∀ f : SignedPolyTimeRealFn, HasSignChange f → HasPolyInverseModulus f →
      ∃ r : DyadicReal, IsRoot f r ∧ PolyTimeReal r) ∧
    (∀ c d : Nat, ∃ k₀ : Nat, ∀ k ≥ k₀,
      let m := c * (k + 1) ^ d
      expSpikeFn k (expSpikePeak k).toRat = 1 ∧
      (∀ j : Nat, j < 2 ^ m → expSpikeFn k ((j : ℚ) / (2 : ℚ) ^ m) = 0) ∧
      ∃ x y : ℚ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
        |x - y| ≤ (1 : ℚ) / (2 : ℚ) ^ m ∧ |expSpikeFn k x - expSpikeFn k y| = 1) ∧
    (∀ {n : Nat} (f : FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬ConstructiveKarpLipton.InPPoly ConstructiveKarpLipton.diagonalHardLang ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : Word, PNP.OracleCounterexample.counterexampleOracle q = PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have hcf := GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hbar := GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨kf82_p_eq_np_iff_poly_maximization,
    kf82_fp_eq_sharpp_iff_poly_integration,
    kf82_bisection_root_in_p,
    kf82_non_poly_modulus_breaks_grid_bound,
    hcf.1, hcf.2.1, hbar.1.1⟩

/-! ## Section 6: Unified Ko–Friedman (1982) Atlas Theorem -/

/-- **Unified Ko–Friedman (1982) Real-Function Complexity Atlas
(`real_functions_complexity_ko_friedman_82_atlas`):**
Master theorem bundling all flagship characterizations, sharpness contrasts, executable dyadic
witnesses, and all five live public bridges of Ko & Friedman (1982, TCS 20(3):323–352):
1. Flagship Theorem 1 (`P = NP ↔ ∀ f, PolyTimeIntervalMax f`),
2. Flagship Theorem 2 (`FP = #P ↔ ∀ f, PolyTimeIndefIntegral f`),
3. Bonus Theorem 3 (unconditional `P`-time bisection approximate and exact root-finding),
4. Sharpness contrasts (landscape separation, non-polynomial modulus grid failure, double-peak
   argmax non-uniqueness),
5. All four executable `decide`-checked dyadic witnesses,
6. All five live public bridges (`ConstructiveKarpLipton`, `SelfReduciblePSPACE`, `FiniteAutomata`,
   `CKSAPTimeEqPSPACETheorem`, and `GrandBarrierSynthesis`). -/
theorem real_functions_complexity_ko_friedman_82_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ L : Lang, InNP L → InP L) ↔ (∀ f : PolyTimeRealFn, PolyTimeIntervalMax f)) ∧
    ((∀ g : Word → Nat, InSharpP g → InFP g) ↔ (∀ f : PolyTimeRealFn, PolyTimeIndefIntegral f)) ∧
    (∀ f : SignedPolyTimeRealFn, HasSignChange f → HasPolyInverseModulus f →
      ∃ r : DyadicReal, IsRoot f r ∧ PolyTimeReal r) ∧
    (∀ c d : Nat, ∃ k₀ : Nat, ∀ k ≥ k₀,
      let m := c * (k + 1) ^ d
      expSpikeFn k (expSpikePeak k).toRat = 1 ∧
      (∀ j : Nat, j < 2 ^ m → expSpikeFn k ((j : ℚ) / (2 : ℚ) ^ m) = 0) ∧
      ∃ x y : ℚ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
        |x - y| ≤ (1 : ℚ) / (2 : ℚ) ^ m ∧ |expSpikeFn k x - expSpikeFn k y| = 1) ∧
    PolyTimeGlobalMax doublePeakFn ∧
    (∀ words : List Word,
      InP (FiniteAutomata.decideWord words) ∧
      PolyTimeIntervalMax (regTentFn words) ∧
      PolyTimeIndefIntegral (regTentFn words)) ∧
    (¬ConstructiveKarpLipton.InPPoly ConstructiveKarpLipton.diagonalHardLang ∧
      ¬InP ConstructiveKarpLipton.diagonalHardLang) ∧
    (InP SelfReduciblePSPACE.qbfWord ↔ SelfReduciblePSPACE.qbfExists.Evalb (M := Nat) ![]) ∧
    (∀ L, CKSAPTimeEqPSPACETheorem.PSPACE L → CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have hb1 := kf82_bridge_constructive_karp_lipton
  have hb2 := kf82_bridge_self_reducible_pspace
  have hb3 := kf82_bridge_finite_automata
  have hb4 := kf82_bridge_cks_aptime_pspace
  have hb5 := kf82_bridge_grand_barrier_synthesis
  have hsh := kf82_flat_plateau_argmax_nonunique
  obtain ⟨_, _, _, _, _, _, hbar1⟩ := hb5
  exact ⟨kf82_p_eq_np_iff_poly_maximization,
    kf82_fp_eq_sharpp_iff_poly_integration,
    kf82_bisection_root_in_p,
    kf82_non_poly_modulus_breaks_grid_bound,
    hsh.1,
    fun words => ⟨(hb3.1 words).2.1, (hb3.1 words).2.2.1, (hb3.1 words).2.2.2.2.1⟩,
    hb1.2.2.1,
    hb2.2.2.2.1,
    hb4.2.2.2.1,
    ⟨hbar1.1, hbar1.2.2.2.2.2.2⟩⟩

end PNP.RealFunctionsComplexityKoFriedman82Atlas
