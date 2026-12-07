/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Gill77SharpnessAndWitnessTheorem
import PNP.ConstructiveKarpLipton
import PNP.SelfReduciblePSPACE
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Unified Gill (1977) Probabilistic Complexity Atlas and Live Cross-Module Bridges

This module assembles the complete formalization of John Gill (1977), *"Computational Complexity
of Probabilistic Turing Machines"* (*SIAM Journal on Computing* **6**(4):675–695, 1977,
`doi:10.1137/0206049`; preliminary version in *6th ACM STOC '74*, pp. 91–95,
`doi:10.1145/800119.803889`), together with five live bridges to existing `PNP` modules:

1. **Bridge 1 (`gill77_bridge_constructive_karp_lipton`):** Proves Adleman's coin-fixing core for
   `BPP` directly over `PNP.ConstructiveKarpLipton.wordsOfLen` (`gill77_bpp_adleman_coin_fixing`)
   using our pure-`ℚ` amplification theorem `bpp_error_amplification`, and pairs Gill's inclusion
   and `MAJ_SAT` collapse equivalences with `PNP.ConstructiveKarpLipton`'s constructive
   `inP_implies_inPPoly`, choice-free Shannon non-uniform separation
   (`diagonalHardLang_not_inPPoly`), and witness-circuit Karp–Lipton $\Pi_2 \leftrightarrow \Sigma_2$
   collapse (`inPPoly_satWord_imp_pi2_iff_sigma2`, `constructive_karp_lipton_word_packet`).
2. **Bridge 2 (`gill77_bridge_self_reducible_pspace`):** Places `MAJ_SAT` and `THRESHOLD_SAT`
   explicitly inside `InPSPACE` via `gill77_pp_subset_pspace`, and unites Gill's `PP ⊆ PSPACE`
   with `PNP.SelfReduciblePSPACE`'s Bellman local QBF characterization
   (`passesQBFLocalTests_iff_correct`), candidate combiner (`combineQBFCandidates_correct`), and
   unconditional uniform `QBF`-collapsing oracle refutation (`no_uniform_qbf_collapsing_solver`).
3. **Bridge 3 (`gill77_bridge_finite_automata`):** Compiles EVERY regular language
   (`Language.IsRegular`, via `WordProg.dfaInput`) and every `PNP.FiniteAutomata.decideWord words`
   directly into Gill's `InP` with `0` random coins (`regular_language_inP`,
   `finiteAutomata_decideWord_inP`), thereby embedding `PNP.FiniteAutomata.list_language_regular`
   and `PNP.FiniteAutomata.diagonal_language_regular` into
   `P ⊆ ZPP ⊆ RP ⊆ NP ∩ BPP ⊆ PP ⊆ PSPACE`.
4. **Bridge 4 (`gill77_bridge_cks_aptime_pspace`):** Connects Gill's seven-class probabilistic
   lattice `P ⊆ ZPP ⊆ RP ⊆ NP ∩ BPP ⊆ PP ⊆ PSPACE` with Chandra–Kozen–Stockmeyer (1981)'s
   `APTIME = PSPACE` two-way simulations (`aptime_pspace_simulations`), `qbf_in_dspace`, and
   `sigma_in_dspace` (`Σ_k ⊆ APTIME ⊆ PSPACE`).
5. **Bridge 5 (`gill77_bridge_grand_barrier_synthesis`, Peano-consistency isolated):** Unites
   Gill's full probabilistic complexity theory (`ZPP = RP ∩ co-RP`, seven-class lattice,
   `PP = co-PP`, `MAJ_SAT`/`THRESHOLD_SAT` `PP`-completeness, `P^{PP[1]} = PP`, and the three
   sharpness contrasts) with the choice-free constructive separations (active-variable SAT and
   Shannon non-uniform lower bound) and four-barrier synthesis of `PNP.GrandBarrierSynthesis`.

**Scope & Axiom Boundary.** The `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
premise is isolated strictly to Bridge 5 and the unified atlas theorem
`probabilistic_tms_gill77_atlas`. All core Gill (1977) theorems, sharpness theorems, executable
witnesses, and Bridges 1–4 are completely unconditional and independent of Peano consistency.
Open unrelativized separations (`P` vs `BPP`, `P` vs `NP`, `NP` vs `PP`, `PP` vs `PSPACE`) remain
open and are neither claimed nor assumed.
-/

namespace PNP.ProbabilisticTMsGill77Atlas

open PNP.Gill77ProbMachineModelCore
open PNP.Gill77ProbMachineAndClassesCore
open PNP.Gill77PPCompletenessAndClosuresCore
open PNP.Gill77SharpnessAndWitnessTheorem

/-! ## Section 1: Bridge 1 — `PNP.ConstructiveKarpLipton` & Adleman Coin-Fixing for `BPP` -/

/-- **Adleman Coin-Fixing Theorem for `InBPP` (`gill77_bpp_adleman_coin_fixing`):**
For every `L` in `InBPP`, there is a single uniform probabilistic machine `M'` (obtained by
`bpp_error_amplification` at exponent `2 * (|x| + 1)`) such that for EVERY input length `n`,
there exists a single polynomial-length advice coin string `rStar` (`rStar.length = M'.coins n`)
on which `M'.prog` decides `L x` simultaneously for all `2^n` words
`x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n`. -/
theorem gill77_bpp_adleman_coin_fixing {L : Word → Bool} (hBPP : InBPP L) :
    ∃ M' : ProbProg, ∀ n : Nat, ∃ rStar : Word,
      rStar.length = M'.coins n ∧
      ∀ x : Word, x.length = n → M'.prog.eval x rStar = L x := by
  set sPoly : PolyBound := ⟨2, 1⟩
  obtain ⟨M', hM'⟩ := bpp_error_amplification (α := 3 / 4) (by norm_num) (by norm_num) hBPP sPoly
  refine ⟨M', fun n => ?_⟩
  set m := M'.coins n
  set e := sPoly.eval n
  have he_gt : n < e := by
    simp only [e, sPoly, PolyBound.eval, pow_one]; omega
  set W : Finset Word := (PNP.ConstructiveKarpLipton.wordsOfLen n).toFinset
  have hW_card : W.card ≤ 2 ^ n := by
    calc W.card ≤ (PNP.ConstructiveKarpLipton.wordsOfLen n).length := List.toFinset_card_le _
      _ = 2 ^ n := PNP.ConstructiveKarpLipton.wordsOfLen_length n
  set Bad : Word → Finset (Fin (2 ^ m)) := fun x =>
    Finset.univ.filter fun r : Fin (2 ^ m) => M'.prog.eval x (bitsOfFin m r) ≠ L x
  have hBad_bound : ∀ x ∈ W, (Bad x).card * 2 ^ e ≤ 2 ^ m := by
    intro x hx
    have hxlen : x.length = n :=
      (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mp (List.mem_toFinset.mp hx)
    have hcm : M'.coins x.length = m := by simp only [m, hxlen]
    have hse : sPoly.eval x.length = e := by simp only [e, hxlen]
    have hpos : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
    have hepos : (0 : ℚ) < (2 ^ e : ℚ) := by positivity
    have hq_le : ((Bad x).card : ℚ) / (2 ^ m : ℚ) ≤ (1 / 2 : ℚ) ^ e := by
      cases hLx : L x with
      | false =>
          have hprob := (hM' x).2 hLx
          rw [hse] at hprob
          have hcard : (Bad x).card = M'.accCount x := by
            unfold ProbProg.accCount
            rw [hcm]
            refine congrArg Finset.card (Finset.filter_congr fun r _ => ?_)
            simp [hLx]
          rw [hcard]
          simpa only [ProbProg.accProb, hcm] using hprob
      | true =>
          have hprob := (hM' x).1 hLx
          rw [hse] at hprob
          have hcard : (Bad x).card + M'.accCount x = 2 ^ m := by
            unfold ProbProg.accCount
            rw [hcm]
            have hdisj : Disjoint (Bad x)
                (Finset.univ.filter fun r : Fin (2 ^ m) => M'.prog.eval x (bitsOfFin m r) = true) := by
              rw [Finset.disjoint_left]
              intro r h1 h2
              simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, hLx] at h1 h2
              exact h1 h2
            have hunion : Bad x ∪
                (Finset.univ.filter fun r : Fin (2 ^ m) => M'.prog.eval x (bitsOfFin m r) = true) =
                Finset.univ := by
              ext r
              simp only [Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
                hLx, iff_true]
              exact (em _).symm
            rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
          have hbad_q : ((Bad x).card : ℚ) / (2 ^ m : ℚ) = 1 - M'.accProb x := by
            unfold ProbProg.accProb
            rw [hcm]
            have hsumQ : ((Bad x).card : ℚ) + (M'.accCount x : ℚ) = (2 ^ m : ℚ) := by
              exact_mod_cast hcard
            have hne : (2 ^ m : ℚ) ≠ 0 := ne_of_gt hpos
            field_simp [hne]
            linarith
          rw [hbad_q]
          linarith
    have hpow_half : (1 / 2 : ℚ) ^ e = 1 / (2 ^ e : ℚ) := by
      rw [one_div_pow]
    rw [hpow_half, div_le_div_iff₀ hpos hepos] at hq_le
    have hmul : (((Bad x).card * 2 ^ e : Nat) : ℚ) ≤ ((2 ^ m : Nat) : ℚ) := by
      push_cast; linarith
    exact_mod_cast hmul
  have hunion_lt : (W.biUnion Bad).card < 2 ^ m := by
    have h1 : (W.biUnion Bad).card ≤ ∑ x ∈ W, (Bad x).card := Finset.card_biUnion_le
    have h2 : (W.biUnion Bad).card * 2 ^ e ≤ ∑ x ∈ W, ((Bad x).card * 2 ^ e) := by
      rw [← Finset.sum_mul]
      exact Nat.mul_le_mul_right _ h1
    have h3 : ∑ x ∈ W, ((Bad x).card * 2 ^ e) ≤ ∑ _x ∈ W, 2 ^ m :=
      Finset.sum_le_sum fun x hx => hBad_bound x hx
    have h4 : ∑ _x ∈ W, 2 ^ m = W.card * 2 ^ m := by simp
    have h5 : W.card * 2 ^ m ≤ 2 ^ n * 2 ^ m := Nat.mul_le_mul_right _ hW_card
    have h6 : 2 ^ n * 2 ^ m < 2 ^ e * 2 ^ m :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1 < 2) he_gt)
        (Nat.two_pow_pos m)
    have h7 : (W.biUnion Bad).card * 2 ^ e < 2 ^ m * 2 ^ e := by
      rw [Nat.mul_comm (2 ^ m) (2 ^ e)]
      exact lt_of_le_of_lt (le_trans (le_trans h2 (h4 ▸ h3)) h5) h6
    exact Nat.lt_of_mul_lt_mul_right h7
  have hne : (Finset.univ \ W.biUnion Bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.univ ⊆ W.biUnion Bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨r0, hr0⟩ := hne
  rw [Finset.mem_sdiff] at hr0
  refine ⟨bitsOfFin m r0, bitsOfFin_length m r0, fun x hx => ?_⟩
  have hxW : x ∈ W := List.mem_toFinset.mpr ((PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff n x).mpr hx)
  by_contra hbad
  exact hr0.2 (Finset.mem_biUnion.mpr ⟨x, hxW, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩⟩)

/-- **Bridge 1 (`gill77_bridge_constructive_karp_lipton`):**
Connects Gill (1977)'s probabilistic classes (`InBPP`, `InPP`, `MAJ_SAT`) with
`PNP.ConstructiveKarpLipton`:
1. Adleman's coin-fixing theorem for every `L` in `InBPP` over `wordsOfLen n`;
2. `P = PP ↔ MAJ_SAT ∈ P` (`p_eq_pp_iff_majsat_in_p`);
3. Constructive uniform-to-nonuniform inclusion `SATCertificate.InP L → InPPoly L` and
   choice-free Shannon separation `¬InPPoly diagonalHardLang`;
4. Constructive Karp–Lipton $\Pi_2 \leftrightarrow \Sigma_2$ collapse
   (`inPPoly_satWord_imp_pi2_iff_sigma2`). -/
theorem gill77_bridge_constructive_karp_lipton :
    (∀ L : Word → Bool, InBPP L →
      ∃ M' : ProbProg, ∀ n : Nat, ∃ rStar : Word,
        rStar.length = M'.coins n ∧
        ∀ x : Word, x.length = n → M'.prog.eval x rStar = L x) ∧
    ((∀ L : Word → Bool, InPP L → InP L) ↔ InP MAJ_SAT) ∧
    (∀ L : Word → Bool, SATCertificate.InP L → PNP.ConstructiveKarpLipton.InPPoly L) ∧
    ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (PNP.ConstructiveKarpLipton.InPPoly SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) :=
  ⟨fun _ h => gill77_bpp_adleman_coin_fixing h,
   p_eq_pp_iff_majsat_in_p,
   fun _ h => PNP.ConstructiveKarpLipton.inP_implies_inPPoly h,
   PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
   PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2⟩

/-! ## Section 2: Bridge 2 — `PNP.SelfReduciblePSPACE` -/

/-- Direct corollary of `gill77_pp_subset_pspace` and `majsat_in_pp`: `MAJ_SAT ∈ PSPACE`. -/
theorem majsat_in_pspace : InPSPACE MAJ_SAT :=
  gill77_pp_subset_pspace majsat_in_pp

/-- Direct corollary of `gill77_pp_subset_pspace` and `threshold_sat_in_pp`: `THRESHOLD_SAT ∈ PSPACE`. -/
theorem threshold_sat_in_pspace : InPSPACE THRESHOLD_SAT :=
  gill77_pp_subset_pspace threshold_sat_in_pp

/-- **Bridge 2 (`gill77_bridge_self_reducible_pspace`):**
Connects Gill (1977)'s `PP ⊆ PSPACE` and `MAJ_SAT`/`THRESHOLD_SAT` `PP`-completeness with
`PNP.SelfReduciblePSPACE`:
1. `PP ⊆ PSPACE`, `MAJ_SAT ∈ PSPACE`, and `THRESHOLD_SAT ∈ PSPACE`;
2. Exact Bellman local-test characterization of `evalQBF` (`passesQBFLocalTests_iff_correct`);
3. Soundness of finite candidate combination (`combineQBFCandidates_correct`);
4. Unconditional uniform-oracle refutation across all `QBFCollapsingOracle`s
   (`no_uniform_qbf_collapsing_solver`). -/
theorem gill77_bridge_self_reducible_pspace :
    ((∀ L : Word → Bool, InPP L → InPSPACE L) ∧
      InPSPACE MAJ_SAT ∧
      InPSPACE THRESHOLD_SAT) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∀ rs : List PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∃ r ∈ rs, ∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest r qs f = true) →
      ∀ qs f, PNP.SelfReduciblePSPACE.combineQBFCandidates rs qs f =
        some (PNP.SelfReduciblePSPACE.evalQBF qs f)) ∧
    (¬∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨⟨fun _ h => gill77_pp_subset_pspace h, majsat_in_pspace, threshold_sat_in_pspace⟩,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.combineQBFCandidates_correct,
   PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Section 3: Bridge 3 — `PNP.FiniteAutomata` (Regular Languages Inside `P ⊆ ... ⊆ PP`) -/

/-- Every finite word list compiled by `PNP.FiniteAutomata.decideWord words` belongs to Gill's
`InP` (with `0` random coins), witnessed by folding `WordProg.eqInput` with `WordProg.or`. -/
theorem finiteAutomata_decideWord_inP (words : List Word) :
    InP (PNP.FiniteAutomata.decideWord words) := by
  refine ⟨words.foldr (fun w acc => WordProg.or (.eqInput w) acc) (.const false), fun x => ?_⟩
  have hfold : ∀ ws : List Word,
      (ws.foldr (fun w acc => WordProg.or (.eqInput w) acc) (.const false)).eval x [] =
        decide (x ∈ ws) := by
    intro ws
    induction ws with
    | nil => simp [WordProg.eval]
    | cons w rest ih =>
        simp only [List.foldr_cons, WordProg.eval, ih, List.mem_cons]
        cases hxw : decide (x = w) <;> cases hxr : decide (x ∈ rest) <;> simp_all
  rw [hfold words]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, PNP.FiniteAutomata.decideWord_iff]

/-- **Every Regular Language Lies in `InP` (`regular_language_inP`):**
Any Boolean language `L : Word → Bool` recognized by a finite-state Mathlib `DFA Bool Q`
(`Language.IsRegular {x | L x = true}`) compiles directly into a concrete `WordProg.dfaInput`
transition table, placing `L` in Gill's `InP` with `0` random coins. -/
theorem regular_language_inP {L : Word → Bool}
    (hreg : Language.IsRegular ({x : Word | L x = true} : Language Bool)) : InP L := by
  classical
  rcases hreg with ⟨Q, hFin, D, hacc⟩
  let _ : Fintype Q := hFin
  set N := Fintype.card Q
  set e : Q ≃ Fin N := Fintype.equivFin Q
  let init : Nat := (e D.start).val
  let stepF : List Nat := List.ofFn fun i : Fin N => (e (D.step (e.symm i) false)).val
  let stepT : List Nat := List.ofFn fun i : Fin N => (e (D.step (e.symm i) true)).val
  let accept : List Bool := List.ofFn fun i : Fin N => decide (e.symm i ∈ D.accept)
  have hrun : ∀ (xs : Word) (s : Q),
      xs.foldl (fun st b => (if b then stepT else stepF).getD st 0) (e s).val =
        (e (D.evalFrom s xs)).val := by
    intro xs
    induction xs with
    | nil => intro s; rfl
    | cons b rest ih =>
        intro s
        simp only [List.foldl_cons, DFA.evalFrom_cons]
        have hstep : (if b then stepT else stepF).getD (e s).val 0 = (e (D.step s b)).val := by
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte, stepF, List.getD_eq_getElem?_getD,
              List.getElem?_ofFn, (e s).isLt, ↓reduceDIte, Option.getD_some,
              Fin.eta, Equiv.symm_apply_apply]
          · simp only [↓reduceIte, stepT, List.getD_eq_getElem?_getD,
              List.getElem?_ofFn, (e s).isLt, ↓reduceDIte, Option.getD_some,
              Fin.eta, Equiv.symm_apply_apply]
        rw [hstep]
        exact ih (D.step s b)
  refine ⟨.dfaInput init stepF stepT accept, fun x => ?_⟩
  simp only [WordProg.eval, runDFATable]
  change accept.getD
      (x.foldl (fun st b => (if b then stepT else stepF).getD st 0) (e D.start).val) false = L x
  rw [hrun x D.start]
  have hacc_bit : accept.getD (e (D.evalFrom D.start x)).val false =
      decide (D.evalFrom D.start x ∈ D.accept) := by
    simp only [accept, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      (e (D.evalFrom D.start x)).isLt, ↓reduceDIte, Option.getD_some,
      Fin.eta, Equiv.symm_apply_apply]
  rw [hacc_bit]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  have hmem : x ∈ D.accepts ↔ L x = true := by
    rw [hacc]; rfl
  exact hmem

/-- **Bridge 3 (`gill77_bridge_finite_automata`):**
Embeds regular languages and `PNP.FiniteAutomata` inside Gill (1977)'s probabilistic hierarchy
with `0` random coins:
1. Every `PNP.FiniteAutomata.decideWord words` lies in `InP ∧ InZPP ∧ InRP ∧ InCoRP ∧ InBPP ∧
   InPP ∧ InPSPACE`;
2. Every regular language (`Language.IsRegular {x | L x = true}`) lies in `InP` (and hence in
   every class of Gill's lattice);
3. In particular, `PNP.FiniteDiagonal.language run p` (via
   `PNP.FiniteAutomata.diagonal_language_regular`) lies in `InP ∧ InZPP ∧ InRP ∧ InBPP ∧ InPP`. -/
theorem gill77_bridge_finite_automata :
    (∀ words : List Word,
      let L := PNP.FiniteAutomata.decideWord words
      InP L ∧ InZPP L ∧ InRP L ∧ InCoRP L ∧ InBPP L ∧ InPP L ∧ InPSPACE L) ∧
    (∀ L : Word → Bool,
      Language.IsRegular ({x : Word | L x = true} : Language Bool) →
      InP L ∧ InZPP L ∧ InRP L ∧ InCoRP L ∧ InBPP L ∧ InPP L ∧ InPSPACE L) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      let L := PNP.FiniteDiagonal.language run p
      InP L ∧ InZPP L ∧ InRP L ∧ InBPP L ∧ InPP L) := by
  have hchain : ∀ {L : Word → Bool}, InP L →
      InP L ∧ InZPP L ∧ InRP L ∧ InCoRP L ∧ InBPP L ∧ InPP L ∧ InPSPACE L := by
    intro L hP
    have hZ : InZPP L := gill77_p_subset_zpp hP
    obtain ⟨hRP, hCoRP⟩ := (gill77_zpp_eq_rp_inter_corp L).mp hZ
    have hBPP : InBPP L := gill77_rp_subset_bpp hRP
    have hPP : InPP L := gill77_bpp_subset_pp hBPP
    have hPS : InPSPACE L := gill77_pp_subset_pspace hPP
    exact ⟨hP, hZ, hRP, hCoRP, hBPP, hPP, hPS⟩
  refine ⟨fun words => hchain (finiteAutomata_decideWord_inP words),
    fun _ hreg => hchain (regular_language_inP hreg),
    fun run p => ?_⟩
  have h := hchain (regular_language_inP (PNP.FiniteAutomata.diagonal_language_regular run p))
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-! ## Section 4: Bridge 4 — `PNP.CKSAPTimeEqPSPACETheorem` (`PP ⊆ PSPACE = APTIME`) -/

/-- **Bridge 4 (`gill77_bridge_cks_aptime_pspace`):**
Situates Gill (1977)'s probabilistic lattice `P ⊆ ZPP ⊆ RP ⊆ NP ∩ BPP ⊆ PP ⊆ PSPACE` alongside
Chandra–Kozen–Stockmeyer (1981)'s `APTIME = PSPACE` simulations:
1. Gill's upper inclusion `NP ∪ co-NP ∪ BPP ⊆ PP ⊆ PSPACE` plus `MAJ_SAT ∈ PSPACE`;
2. CKS's `APTIME = PSPACE` two-way simulation package (`aptime_pspace_simulations`);
3. CKS's `TQBF ∈ PSPACE` path-replay evaluator (`qbf_in_dspace`) and `Σ_k ⊆ APTIME ⊆ PSPACE`
   (`sigma_in_dspace`). -/
theorem gill77_bridge_cks_aptime_pspace :
    ((∀ L : Word → Bool,
        (InNP L → InPP L) ∧ (InCoNP L → InPP L) ∧ (InBPP L → InPP L) ∧ (InPP L → InPSPACE L)) ∧
      InPSPACE MAJ_SAT) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ), ∀ x : List Bool,
          PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] =
            L x ∧
          ∀ t' q,
            PNP.CKSAlternatingTimeVsSpaceCore.Calls (M.toATM x) M.init (x.length ^ k + k) []
              t' q →
              q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
                ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
                  d.size ≤ x.length ^ k + k + 1) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval PNP.CKSAPTimeEqPSPACETheorem.qbfATM
        ⟨qs, f⟩ qs.length [] = PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM m V)
        ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        PNP.CKSAPTimeEqPSPACETheorem.QPred m V k ex []) :=
  ⟨⟨gill77_np_bpp_subset_pp_subset_pspace, majsat_in_pspace⟩,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations,
   fun qs f => (PNP.CKSAPTimeEqPSPACETheorem.qbf_in_dspace qs f).1,
   fun m V k ex => (PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace m V k ex).1⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (Peano-Consistency Isolated) -/

/-- **Bridge 5 (`gill77_bridge_grand_barrier_synthesis`):**
Unites Gill (1977)'s full probabilistic complexity theory (`ZPP = RP ∩ co-RP`, seven-class
lattice, `PP = co-PP`, `MAJ_SAT`/`THRESHOLD_SAT` `PP`-completeness, `P^{PP[1]} = PP`, and
sharpness contrasts) with `PNP.GrandBarrierSynthesis`:
- Choice-free active-variable SAT equivalence and Shannon non-uniform lower bound (the first two
  conjuncts of `unconditional_constructive_separations_choice_free`), and
- The four-barrier synthesis (`four_barrier_and_escape_route_synthesis`: relativization vs.
  white-box non-extensionality, Razborov–Rudich natural proofs vs. anti-largeness, indirect
  diagonalization quartic ceiling, and Williams/meta-complexity polarity).

The `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` assumption enters strictly via
`four_barrier_and_escape_route_synthesis`. -/
theorem gill77_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ L : Word → Bool,
        (InZPP L ↔ InRP L ∧ InCoRP L) ∧
        (InPP L → InPP (complLang L)) ∧
        (InPPP1 L ↔ InPP L)) ∧
      PPComplete MAJ_SAT ∧
      PPComplete THRESHOLD_SAT) ∧
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (p : BinaryMachine.Program) (x : Word) (m T : Nat),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hcore := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun L => ⟨gill77_zpp_eq_rp_inter_corp L, gill77_pp_closed_under_complement,
            gill77_p_pp1_eq_pp L⟩,
          gill77_majsat_pp_complete,
          gill77_threshold_sat_pp_complete⟩,
    ⟨hcore.1, hcore.2.1⟩,
    ⟨⟨hbar.1.1.1, hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩,
     hbar.2.1.1,
     hbar.2.2.1.1,
     hbar.2.2.2.1⟩⟩

/-! ## Section 6: Unified Gill (1977) Probabilistic Turing Machine Atlas -/

/-- **Unified Gill (1977) Probabilistic Turing Machine Complexity Atlas
(`probabilistic_tms_gill77_atlas`):**
Master capstone combining every flagship theorem of John Gill (1977) (*SIAM J. Comput.*
**6**(4):675–695, `doi:10.1137/0206049`; *STOC '74*, `doi:10.1145/800119.803889`):
1. **Seven-Class Probabilistic Lattice (`gill77_probabilistic_class_lattice`):**
   `ZPP = RP ∩ co-RP`, `P ⊆ ZPP ⊆ RP ⊆ NP ∩ BPP`, `ZPP ⊆ co-RP ⊆ co-NP ∩ BPP`,
   `NP ∪ co-NP ∪ BPP ⊆ PP ⊆ PSPACE`, and pure-`ℚ` threshold invariance for `RP` and `BPP`.
2. **Exact Tie-Elimination & `PP = co-PP` (`gill77_pp_iff_strict_pp`,
   `gill77_pp_closed_under_complement`):**
   Every `PP` language admits a tie-free `> 1/2` vs `< 1/2` machine, yielding `PP = co-PP`.
3. **Parsimonious Tseitin `PP`-Completeness (`gill77_majsat_pp_complete`,
   `gill77_threshold_sat_pp_complete`, `p_eq_pp_iff_majsat_in_p`):**
   Both `MAJ_SAT` and `THRESHOLD_SAT` are `PP`-complete under `≤_m^p`, and `PP = P ↔ MAJ_SAT ∈ P`.
4. **Closure Laws & Single-Query Oracle Collapse (`gill77_p_pp1_eq_pp`):**
   `ZPP`, `RP`, `co-RP`, `BPP`, `NP`, and `PP` are closed under `≤_m^p`; `ZPP` and `BPP` are
   closed under Boolean operations; `RP` is closed under union and intersection; `P^{PP[1]} = PP`.
5. **Three Sharpness Contrasts & Four `decide` Witnesses (`gill77_sharpness_and_witnesses`):**
   Naive output flip fails on `1/2` ties, vanishing-gap `BPP` collapses to `PP`, and
   non-parsimonious reductions break `MAJ_SAT`, accompanied by 4 executable `decide` witnesses.
6. **Five Live Public `PNP` Bridges:**
   Adleman coin-fixing + `ConstructiveKarpLipton`, `SelfReduciblePSPACE`, `FiniteAutomata`
   (`Language.IsRegular → InP`), `CKSAPTimeEqPSPACETheorem` (`PP ⊆ PSPACE = APTIME`), and
   `GrandBarrierSynthesis` (isolating `[FFL.Entailment.Consistent Peano]` strictly here). -/
theorem probabilistic_tms_gill77_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Complete seven-class Gill (1977) lattice & threshold invariance:
    (∀ L : Word → Bool,
      (InZPP L ↔ InRP L ∧ InCoRP L) ∧
      (InP L → InZPP L) ∧
      (InRP L → InNP L ∧ InBPP L) ∧
      (InCoRP L → InCoNP L ∧ InBPP L) ∧
      (InNP L → InPP L) ∧
      (InCoNP L → InPP L) ∧
      (InBPP L → InPP L) ∧
      (InPP L → InPSPACE L) ∧
      (∀ α β : ℚ, 0 < α → α < 1 → 0 < β → β < 1 → (InRPWith α L ↔ InRPWith β L)) ∧
      (∀ α β : ℚ, (1 / 2 : ℚ) < α → α < 1 → (1 / 2 : ℚ) < β → β < 1 →
        (InBPPWith α L ↔ InBPPWith β L))) ∧
    -- (2) Exact tie elimination & `PP = co-PP`:
    (∀ L : Word → Bool, (InPP L ↔ InPPStrict L) ∧ (InPP L → InPP (complLang L))) ∧
    -- (3) `MAJ_SAT` & `THRESHOLD_SAT` `PP`-completeness + `P = PP ↔ MAJ_SAT ∈ P`:
    (PPComplete MAJ_SAT ∧ PPComplete THRESHOLD_SAT ∧
      ((∀ L : Word → Bool, InPP L → InP L) ↔ InP MAJ_SAT)) ∧
    -- (4) `≤_m^p`, Boolean, and `P^{PP[1]} = PP` closures:
    ((∀ A B : Word → Bool, PolyManyOneRed A B →
        (InPP B → InPP A) ∧ (InBPP B → InBPP A) ∧ (InRP B → InRP A) ∧ (InZPP B → InZPP A)) ∧
      (∀ A B : Word → Bool,
        (InRP A → InRP B → InRP (fun x => A x && B x) ∧ InRP (fun x => A x || B x)) ∧
        (InBPP A → InBPP B → InBPP (fun x => A x && B x) ∧ InBPP (fun x => A x || B x)) ∧
        (InZPP A → InZPP B → InZPP (fun x => A x && B x) ∧ InZPP (fun x => A x || B x))) ∧
      (∀ L : Word → Bool, InPPP1 L ↔ InPP L)) ∧
    -- (5) Sharpness contrasts & `decide` executable witnesses:
    ((¬(∀ x : Word, complLang firstBitLang x = true ↔
          (1 / 2 : ℚ) < naiveFlipMachine.accProb x)) ∧
      (∀ L : Word → Bool, InBPPVanishingGap L ↔ InPP L) ∧
      (MAJ_SAT (encodeCNF majYes3) = true ∧
       MAJ_SAT (encodeCNF (addConstrainedAux majYes3)) = false ∧
       MAJ_SAT (encodeCNF (padMajCNF (tseitinCNF notGateCirc) 1)) = false ∧
       MAJ_SAT (encodeCNF nonParsimoniousNotCNF) = true) ∧
      (count3 (fun s r₀ r₁ => !shiftedOneCoinBool false s r₀ r₁) = 5 ∧
       zppOutcomeCount zppWitness [true] .accept = 2 ∧
       satCount (tseitinCNF threeGateWitnessCirc) = threeGateWitnessCirc.accCount ∧
       MAJ_SAT (encodeCNF majNo3) = false)) ∧
    -- (6) Five live public `PNP` bridges:
    ((∀ L : Word → Bool, InBPP L →
        ∃ M' : ProbProg, ∀ n : Nat, ∃ rStar : Word,
          rStar.length = M'.coins n ∧
          ∀ x : Word, x.length = n → M'.prog.eval x rStar = L x) ∧
      (InPSPACE MAJ_SAT ∧ InPSPACE THRESHOLD_SAT) ∧
      (∀ L : Word → Bool,
        Language.IsRegular ({x : Word | L x = true} : Language Bool) → InP L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
      (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
        ¬PNP.OracleCounterexample.RelativizedQ1)) := by
  have hsh := gill77_sharpness_and_witnesses
  have hb1 := gill77_bridge_constructive_karp_lipton
  have hb2 := gill77_bridge_self_reducible_pspace
  have hb3 := gill77_bridge_finite_automata
  have hb4 := gill77_bridge_cks_aptime_pspace
  have hb5 := gill77_bridge_grand_barrier_synthesis
  refine ⟨gill77_probabilistic_class_lattice,
    fun L => ⟨gill77_pp_iff_strict_pp L, gill77_pp_closed_under_complement⟩,
    ⟨gill77_majsat_pp_complete, gill77_threshold_sat_pp_complete, p_eq_pp_iff_majsat_in_p⟩,
    ⟨fun _ _ hred => ⟨gill77_pp_closed_under_many_one hred, gill77_bpp_closed_under_many_one hred,
        gill77_rp_closed_under_many_one hred, gill77_zpp_closed_under_many_one hred⟩,
     fun _ _ => ⟨fun hA hB => ⟨gill77_rp_closed_under_inter hA hB, gill77_rp_closed_under_union hA hB⟩,
        fun hA hB => ⟨gill77_bpp_closed_under_inter hA hB, gill77_bpp_closed_under_union hA hB⟩,
        fun hA hB => ⟨gill77_zpp_closed_under_inter hA hB, gill77_zpp_closed_under_union hA hB⟩⟩,
     gill77_p_pp1_eq_pp⟩,
    ⟨hsh.1.1, hsh.2.1, hsh.2.2.1, hsh.2.2.2⟩,
    ⟨hb1.1, ⟨hb2.1.2.1, hb2.1.2.2⟩, fun L hreg => (hb3.2.1 L hreg).1, hb4.2.1.2.2,
      ⟨hb5.2.1.2, hb5.2.2.1.2.1⟩⟩⟩

end PNP.ProbabilisticTMsGill77Atlas
