/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GZ97ErrorReductionAndUniversalHashCore
import PNP.GZ97BPPInSigma2AndMAInZPPNPCore
import PNP.GZ97TwoShiftSharpnessAndWitnessTheorem
import PNP.MerlinArthurProofSystemsAndCollapse
import PNP.Nisan91AC0DesignCore
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Goldreich–Zuckerman (1997 / 2011) Two-Shift `BPP ⊆ PH` and `MA ⊆ ZPP^{NP}` Atlas

This capstone module unites the three core modules formalizing Oded Goldreich and David Zuckerman,
*"Another Proof That `BPP ⊆ PH` (and More)"*, in *Studies in Complexity and Cryptography:
Miscellanea on the Interplay Randomness and Computation*, LNCS 6650, pp. 40–53, Springer, 2011
(`doi:10.1007/978-3-642-22670-0_6`; originally ECCC TR97-045, 1997):

- `PNP.GZ97ErrorReductionAndUniversalHashCore`: concrete clocked randomized classes (`RandWordProg`,
  `InBPP`, `InRP`, `InMA`, `InAM`, `InSigma2`, `InPi2`, `InZPPNP`), pairwise-independent hashing
  (`LinearHash`, `AffineHash`, `fieldAffineEval`), Chebyshev sampling, pure-`ℚ` square-root-free
  spectral expander walks, explicit AGHP expander amplification, and Key Lemma 1 (sub-exponential
  bad-set compression `16 * |Bad|² < 2 ^ m'`).
- `PNP.GZ97BPPInSigma2AndMAInZPPNPCore`: two-shift (`k = 2`) XOR covering, `BPP ⊆ Σ₂^P ∩ Π₂^P`,
  `BPP ⊆ ZPP^{NP}` (`≥ 15 / 16` Las Vegas success), `ZPP^{NP} ⊆ Σ₂^P ∩ Π₂^P`, perfect-completeness
  `MA`, adaptive `NP`-oracle prefix search, and `MA ⊆ ZPP^{NP} ⊆ Σ₂^P ∩ Π₂^P`.
- `PNP.GZ97TwoShiftSharpnessAndWitnessTheorem`: unconditional `k = 1` shift impossibility vs.
  `k = 2` optimality, exact difference-set characterization, `Θ(2 ^ (m / 2))` two-subspace threshold
  tightness, and five `decide`-verified finite witnesses.

## Five Live Public `PNP` Bridges

1. **Merlin–Arthur Proof Systems & BHZ Collapse (`PNP.MerlinArthurProofSystemsAndCollapse`):**
   - Proves the genuine embedding `inBM_MA_subset_gz97_inMA : InBM_MA L → InMA L`, placing every
     clocked `BinaryMachine` `MAProofSystem` inside Goldreich–Zuckerman's `InZPPNP L` and
     `InSigma2 L ∧ InPi2 L` (`inBM_MA_subset_gz97_zppnp`, `gz97_merlin_arthur_bridge`), paired
     with the Boppana–Håstad–Zachos collapse `pBounded_maProofSystem_implies_ph_collapse_sigma2`.
2. **Nisan (1991) Designs & PRGs (`PNP.Nisan91AC0DesignCore`):**
   - Proves exact equality between `acceptProb` on `Fin (2 ^ m)` and Nisan's `unifProb` on
     `Fin m → Bool` (`acceptProb_eq_nisan_unifProb`), shows how small `distAdv` preserves `BPP`
     error thresholds while large PRG error yields a Yao next-bit predictor via
     `yao_hybrid_next_bit_predictor` (`gz97_nisan91_prg_bridge`), and packages `polyDesignFull`.
3. **Finite Automata (`PNP.FiniteAutomata`):**
   - Places every deterministic language — in particular every finite-list compiled DFA language
     `decideWord words` (`list_language_regular`) and `FiniteDiagonal.language run p`
     (`diagonal_language_regular`) — inside the full chain
     `RP ⊆ BPP ⊆ MA ⊆ ZPP^{NP} ⊆ Σ₂^P ∩ Π₂^P` (`gz97_finite_automata_bridge`).
4. **Alternation & `APTIME = PSPACE` (`PNP.CKSAPTimeEqPSPACETheorem`):**
   - Compiles every `InSigma2 L` language — and hence every `InBPP L` and `InMA L` language via
     Goldreich–Zuckerman — directly into CKS's `2`-block quantifier machine `sigmaATM`, proving
     exact `sigmaATM_eval` equivalence, at-most-`1`-alternation bound (`sigmaATM_levels`), and
     deterministic path-replay `DSPACE` evaluation (`sigma_in_dspace`) (`gz97_cks_aptime_bridge`).
5. **Grand Barrier Synthesis (`PNP.GrandBarrierSynthesis`):**
   - Unites Goldreich–Zuckerman's `2`-shift `BPP ⊆ Σ₂^P ∩ Π₂^P`, `BPP ⊆ ZPP^{NP}`, `MA ⊆ ZPP^{NP}`,
     and `k = 1` vs. `k = 2` sharpness with the constructive active-variable SAT and Shannon
     non-uniform separation conjuncts of `unconditional_constructive_separations_choice_free` and
     `four_barrier_and_escape_route_synthesis`.
   - The arithmetic consistency assumption `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
     is strictly isolated to Bridge 5 and the final unified atlas theorem.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.TwoShiftBPPInPHGoldreichZuckerman97Atlas

open scoped BigOperators
open PNP.GZ97ErrorReductionAndUniversalHashCore
open PNP.GZ97BPPInSigma2AndMAInZPPNPCore
open PNP.GZ97TwoShiftSharpnessAndWitnessTheorem

/-! ## Bridge 1: Merlin–Arthur Proof Systems & BHZ Collapse (`MerlinArthurProofSystemsAndCollapse`) -/

section MerlinArthurBridge

/-- Prefix-free binary-word encoding into positive natural numbers: `[] ↦ 1`,
`b :: bs ↦ (if b then 1 else 0) + 2 * encodeWordPos bs`. -/
def encodeWordPos : Word → ℕ
  | [] => 1
  | b :: bs => (if b then 1 else 0) + 2 * encodeWordPos bs

/-- `encodeWordPos w` is always at least `1`. -/
theorem encodeWordPos_pos : ∀ w : Word, 1 ≤ encodeWordPos w
  | [] => le_refl 1
  | b :: bs => by
      have ih := encodeWordPos_pos bs
      unfold encodeWordPos
      cases b
      · simp; omega
      · simp

/-- `encodeWordPos w` is strictly less than `2 ^ (w.length + 1)`. -/
theorem encodeWordPos_lt : ∀ w : Word, encodeWordPos w < 2 ^ (w.length + 1)
  | [] => by simp [encodeWordPos]
  | b :: bs => by
      have ih := encodeWordPos_lt bs
      simp only [encodeWordPos, List.length_cons, pow_succ']
      cases b
      · simp; omega
      · simp; omega

/-- Total left-inverse decoder for `encodeWordPos`. -/
def decodeWordPos : ℕ → Word
  | 0 => []
  | 1 => []
  | n + 2 => ((n + 2) % 2 == 1) :: decodeWordPos ((n + 2) / 2)

/-- `decodeWordPos` exactly inverts `encodeWordPos` on every word `w : Word`. -/
theorem decodeWordPos_encodeWordPos : ∀ w : Word, decodeWordPos (encodeWordPos w) = w
  | [] => by simp [encodeWordPos, decodeWordPos]
  | b :: bs => by
      have hpos := encodeWordPos_pos bs
      have hge : 2 ≤ encodeWordPos (b :: bs) := by
        change 2 ≤ (if b then 1 else 0) + 2 * encodeWordPos bs
        cases b
        · simp; omega
        · simp; omega
      obtain ⟨k, hk⟩ : ∃ k, encodeWordPos (b :: bs) = k + 2 := ⟨encodeWordPos (b :: bs) - 2, by omega⟩
      rw [hk, decodeWordPos, ← hk]
      have hmod : (encodeWordPos (b :: bs) % 2 == 1) = b := by
        change (((if b then 1 else 0) + 2 * encodeWordPos bs) % 2 == 1) = b
        cases b <;> simp [Nat.add_mul_mod_self_left]
      have hdiv : encodeWordPos (b :: bs) / 2 = encodeWordPos bs := by
        change ((if b then 1 else 0) + 2 * encodeWordPos bs) / 2 = encodeWordPos bs
        cases b
        · simp
        · simp; omega
      rw [hmod, hdiv, decodeWordPos_encodeWordPos bs]

/-- Map a fixed-width coin index `r : Fin (2 ^ m)` to the `m`-bit word `List.ofFn (finPow2EquivBits m r)`. -/
def finToWord (m : ℕ) (r : Fin (2 ^ m)) : Word :=
  List.ofFn (finPow2EquivBits m r)

/-- `finToWord m r` always has exact length `m`. -/
theorem finToWord_length (m : ℕ) (r : Fin (2 ^ m)) : (finToWord m r).length = m := by
  simp [finToWord]

/-- `finToWord m` is injective on `Fin (2 ^ m)`. -/
theorem finToWord_injective (m : ℕ) : Function.Injective (finToWord m) := by
  intro r1 r2 h
  unfold finToWord at h
  have hfn : finPow2EquivBits m r1 = finPow2EquivBits m r2 := List.ofFn_inj.mp h
  exact (finPow2EquivBits m).injective hfn

/-- Every `m`-bit word lies in the image of `finToWord m`. -/
theorem exists_finToWord_eq {m : ℕ} (w : Word) (hw : w.length = m) :
    ∃ r : Fin (2 ^ m), finToWord m r = w := by
  let bits : BitVecM m := fun i => w[i.val]'(by omega)
  refine ⟨(finPow2EquivBits m).symm bits, ?_⟩
  unfold finToWord
  rw [(finPow2EquivBits m).apply_symm_apply]
  refine List.ext_getElem (by simp [hw]) fun i hi1 hi2 => ?_
  simp [bits]

/-- Exact counting equality between filtering `wordsOfLen m` and filtering `Fin (2 ^ m)`. -/
theorem count_wordsOfLen_filter_eq_acceptCount (m : ℕ) (p : Word → Bool) :
    ((PNP.ConstructiveKarpLipton.wordsOfLen m).filter p).length =
      acceptCount (fun r : Fin (2 ^ m) => p (finToWord m r)) := by
  have hnodup := PNP.ConstructiveKarpLipton.wordsOfLen_nodup m
  have hfilt_nodup : ((PNP.ConstructiveKarpLipton.wordsOfLen m).filter p).Nodup :=
    hnodup.filter p
  rw [← List.toFinset_card_of_nodup hfilt_nodup]
  unfold acceptCount
  refine (Finset.card_bij (fun r _ => finToWord m r) ?_ ?_ ?_).symm
  · intro r hr
    have hp : p (finToWord m r) = true := (Finset.mem_filter.mp hr).2
    rw [List.mem_toFinset, List.mem_filter, PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff]
    exact ⟨finToWord_length m r, hp⟩
  · intro r1 _ r2 _ heq
    exact finToWord_injective m heq
  · intro w hw
    rw [List.mem_toFinset, List.mem_filter, PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff] at hw
    obtain ⟨r, hr⟩ := exists_finToWord_eq w hw.1
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; rw [hr]; exact hw.2⟩, hr⟩

open Classical in
/-- **Genuine Embedding (`inBM_MA_subset_gz97_inMA`):**
Every clocked `BinaryMachine` Merlin–Arthur language (`PNP.MerlinArthurProofSystems.InBM_MA L`)
embeds into Goldreich–Zuckerman's `InMA L` via prefix-free proof coding (`encodeWordPos`) and
exact coin bijection (`finToWord`). -/
theorem inBM_MA_subset_gz97_inMA {L : Word → Bool}
    (hMA : PNP.MerlinArthurProofSystems.InBM_MA L) : InMA L := by
  obtain ⟨M, cw, kw, hpb⟩ := hMA
  refine ⟨cw + 1, kw, M.cr, M.kr,
    fun x w r => M.accepts x (decodeWordPos w.val) (finToWord (M.cr * (x.length + 1) ^ M.kr) r),
    fun x => ⟨fun hLx => ?_, fun hLx w => ?_⟩⟩
  · obtain ⟨π, hπ_len, hπ_acc⟩ := hpb x hLx
    have hpow1 : 1 ≤ (x.length + 1) ^ kw := Nat.one_le_pow _ _ (by omega)
    have hlt_len : π.length + 1 ≤ (cw + 1) * (x.length + 1) ^ kw := by nlinarith
    have hlt : encodeWordPos π < 2 ^ ((cw + 1) * (x.length + 1) ^ kw) :=
      lt_of_lt_of_le (encodeWordPos_lt π) (Nat.pow_le_pow_right (by decide) hlt_len)
    refine ⟨⟨encodeWordPos π, hlt⟩, ?_⟩
    have hdec : decodeWordPos (encodeWordPos π) = π := decodeWordPos_encodeWordPos π
    have hcnt := count_wordsOfLen_filter_eq_acceptCount (M.cr * (x.length + 1) ^ M.kr)
      (fun r => M.accepts x π r)
    have hacc_eq : acceptCount (fun r => M.accepts x (decodeWordPos (encodeWordPos π))
        (finToWord (M.cr * (x.length + 1) ^ M.kr) r)) =
        ((PNP.ConstructiveKarpLipton.wordsOfLen (M.rLen x)).filter fun r => M.accepts x π r).length := by
      simpa [hdec, PNP.MerlinArthurProofSystems.MAProofSystem.rLen] using hcnt.symm
    unfold acceptProb
    rw [hacc_eq]
    have hpos : (0 : ℚ) < (2 ^ (M.cr * (x.length + 1) ^ M.kr) : ℚ) := by positivity
    rw [div_le_div_iff₀ (by norm_num) hpos]
    have hq : (2 : ℚ) * (2 ^ (M.rLen x) : ℚ) ≤
        3 * (((PNP.ConstructiveKarpLipton.wordsOfLen (M.rLen x)).filter
          fun r => M.accepts x π r).length : ℚ) := by exact_mod_cast hπ_acc
    simp only [PNP.MerlinArthurProofSystems.MAProofSystem.rLen] at hq ⊢
    linarith
  · let π := decodeWordPos w.val
    have hsnd := M.sound x hLx
    have hsub : ((PNP.ConstructiveKarpLipton.wordsOfLen (M.rLen x)).filter
          fun r => M.accepts x π r).length ≤
        ((PNP.ConstructiveKarpLipton.wordsOfLen (M.rLen x)).filter fun r =>
          decide (∃ π' : Word,
            PNP.BinaryMachine.evaluate M.prog
              (PNP.HeytingRefutationLattice.pairWord
                (PNP.HeytingRefutationLattice.pairWord x π') r)
              (M.c * ((PNP.HeytingRefutationLattice.pairWord
                (PNP.HeytingRefutationLattice.pairWord x π') r).length + 1) ^ M.k) =
              some true)).length := by
      have hnodup := PNP.ConstructiveKarpLipton.wordsOfLen_nodup (M.rLen x)
      rw [← List.toFinset_card_of_nodup (hnodup.filter _),
        ← List.toFinset_card_of_nodup (hnodup.filter _)]
      refine Finset.card_le_card fun r hr => ?_
      rw [List.mem_toFinset, List.mem_filter] at hr ⊢
      refine ⟨hr.1, ?_⟩
      simp only [decide_eq_true_eq]
      exact ⟨π, by simpa [PNP.MerlinArthurProofSystems.MAProofSystem.accepts, beq_iff_eq] using hr.2⟩
    have h3le : 3 * ((PNP.ConstructiveKarpLipton.wordsOfLen (M.rLen x)).filter
          fun r => M.accepts x π r).length ≤ 2 ^ M.rLen x :=
      (Nat.mul_le_mul_left 3 hsub).trans hsnd
    have hcnt := count_wordsOfLen_filter_eq_acceptCount (M.cr * (x.length + 1) ^ M.kr)
      (fun r => M.accepts x π r)
    unfold acceptProb
    rw [← hcnt]
    have hpos : (0 : ℚ) < (2 ^ (M.cr * (x.length + 1) ^ M.kr) : ℚ) := by positivity
    rw [div_le_div_iff₀ hpos (by norm_num)]
    have hq : (3 : ℚ) * (((PNP.ConstructiveKarpLipton.wordsOfLen (M.rLen x)).filter
          fun r => M.accepts x π r).length : ℚ) ≤ (2 ^ M.rLen x : ℚ) := by exact_mod_cast h3le
    simp only [PNP.MerlinArthurProofSystems.MAProofSystem.rLen] at hq ⊢
    linarith

/-- **Bridge 1 (`gz97_merlin_arthur_bridge`):**
Every `InBM_MA L` language lies in `InZPPNP L` and `InSigma2 L ∧ InPi2 L` via Goldreich–Zuckerman
(`MA ⊆ ZPP^{NP} ⊆ Σ₂^P ∩ Π₂^P`), AND a polynomially bounded `MAProofSystem unSatWord` triggers
the Boppana–Håstad–Zachos Polynomial Hierarchy collapse to `Σ₂^P = Π₂^P`. -/
theorem gz97_merlin_arthur_bridge :
    (∀ L : Word → Bool, PNP.MerlinArthurProofSystems.InBM_MA L →
      InZPPNP L ∧ InSigma2 L ∧ InPi2 L) ∧
    ((∃ M : PNP.MerlinArthurProofSystems.MAProofSystem PNP.OptimalProofSystems.unSatWord,
        PNP.MerlinArthurProofSystems.PolyBoundedMAProofs M) →
      (∀ L : Word → Bool, PNP.SecondOrderPHHierarchy.InBM_PH L →
        PNP.SecondOrderPHHierarchy.InBM_SigmaP 2 L) ∧
      (∀ L : Word → Bool, PNP.SecondOrderPHHierarchy.InBM_SigmaP 2 L ↔
        PNP.SecondOrderPHHierarchy.InBM_PiP 2 L)) := by
  refine ⟨fun L hL => ?_, fun hMA => ?_⟩
  · have hGZ := inBM_MA_subset_gz97_inMA hL
    have hZ := gz97_ma_subset_zppnp hGZ
    have hSP := gz97_zppnp_subset_sigma2_inter_pi2 hZ
    exact ⟨hZ, hSP.1, hSP.2⟩
  · have hbhz := PNP.MerlinArthurProofSystems.pBounded_maProofSystem_implies_ph_collapse_sigma2 hMA
    exact ⟨hbhz.1, hbhz.2.2.1⟩

end MerlinArthurBridge

/-! ## Bridge 2: Nisan (1991) Combinatorial Designs & PRG Framework (`Nisan91AC0DesignCore`) -/

section Nisan91Bridge

/-- Exact probability identity between `acceptProb` on `Fin (2 ^ m)` and
`PNP.Nisan91AC0DesignCore.unifProb` on `Fin m → Bool`. -/
theorem acceptProb_eq_nisan_unifProb {m : ℕ} (P : Fin (2 ^ m) → Bool) :
    acceptProb P =
      PNP.Nisan91AC0DesignCore.unifProb (fun b : Fin m → Bool => P ((finPow2EquivBits m).symm b)) := by
  unfold acceptProb acceptCount PNP.Nisan91AC0DesignCore.unifProb
  congr 1
  have hcard : (Finset.univ.filter fun r : Fin (2 ^ m) => P r = true).card =
      (Finset.univ.filter fun b : Fin m → Bool => P ((finPow2EquivBits m).symm b) = true).card := by
    refine Finset.card_bij (fun r _ => finPow2EquivBits m r) ?_ ?_ ?_
    · intro r hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa using (Finset.mem_filter.mp hr).2
    · intro r1 _ r2 _ heq; exact (finPow2EquivBits m).injective heq
    · intro b hb
      refine ⟨(finPow2EquivBits m).symm b,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩,
        (finPow2EquivBits m).apply_symm_apply b⟩
  exact_mod_cast hcard

/-- **Bridge 2 (`gz97_nisan91_prg_bridge`):**
Connects Goldreich–Zuckerman's pure-`ℚ` error probabilities to Nisan's PRG framework:
1. Exact identity `acceptProb P = Nisan91AC0DesignCore.unifProb (P ∘ finPow2EquivBits.symm)`.
2. Any PRG `G : (Fin t → Bool) → (Fin m → Bool)` (`m ≥ 1`) whose distinguishing advantage against
   `E := P ∘ finPow2EquivBits.symm` is `≤ 1 / 6` keeps `genProb G E` within `1 / 6` of
   `acceptProb P`; conversely, `distAdv G E` always yields an explicit Yao next-bit predictor of
   advantage `≥ distAdv G E / m`.
3. For every prime `q` and degree `a`, `polyDesignFull q a hq` produces `q ^ (a + 1)` subsets of
   size `q` in `Fin (q * q)` with pairwise overlap `≤ a`. -/
theorem gz97_nisan91_prg_bridge :
    (∀ {m : ℕ} (P : Fin (2 ^ m) → Bool),
      acceptProb P =
        PNP.Nisan91AC0DesignCore.unifProb (fun b : Fin m → Bool => P ((finPow2EquivBits m).symm b))) ∧
    (∀ {t m : ℕ}, 1 ≤ m → ∀ (G : (Fin t → Bool) → (Fin m → Bool)) (P : Fin (2 ^ m) → Bool),
      let E : (Fin m → Bool) → Bool := fun b => P ((finPow2EquivBits m).symm b)
      |PNP.Nisan91AC0DesignCore.genProb G E - acceptProb P| =
        PNP.Nisan91AC0DesignCore.distAdv G E ∧
      ∃ (i : Fin m) (flip : Bool) (r₀ : Fin m → Bool),
        PNP.Nisan91AC0DesignCore.distAdv G E / (m : ℚ) ≤
          PNP.Nisan91AC0DesignCore.genProb G
            (fun y => PNP.Nisan91AC0DesignCore.nextBitPred E flip i r₀ y == y i) - (1 : ℚ) / 2) ∧
    (∀ (q a : ℕ), Nat.Prime q →
      ∃ D : PNP.Nisan91AC0DesignCore.NisanDesign (q ^ (a + 1)) (q * q) q a,
        ∀ i j : Fin (q ^ (a + 1)), i ≠ j → (D.sets i ∩ D.sets j).card ≤ a) := by
  refine ⟨fun P => acceptProb_eq_nisan_unifProb P, fun hm G P => ?_, fun q a hq => ?_⟩
  · refine ⟨?_, PNP.Nisan91AC0DesignCore.yao_hybrid_next_bit_predictor hm G _⟩
    rw [acceptProb_eq_nisan_unifProb P]
    rfl
  · exact ⟨PNP.Nisan91AC0DesignCore.polyDesignFull q a hq,
      (PNP.Nisan91AC0DesignCore.polyDesignFull q a hq).inter_le⟩

end Nisan91Bridge

/-! ## Bridge 3: Regular Languages Inside `RP ⊆ BPP ⊆ MA ⊆ ZPP^{NP} ⊆ Σ₂^P ∩ Π₂^P` (`FiniteAutomata`) -/

section FiniteAutomataBridge

/-- Every total Boolean language `L : Word → Bool` decided deterministically (0 random bits) lies
in `InRP L`, `InBPP L`, `InMA L`, `InAM L`, `InZPPNP L`, `InSigma2 L`, and `InPi2 L`. -/
theorem deterministic_in_gz97_chain (L : Word → Bool) :
    InRP L ∧ InBPP L ∧ InMA L ∧ InAM L ∧ InZPPNP L ∧ InSigma2 L ∧ InPi2 L := by
  have hRP : InRP L := by
    refine ⟨{ cr := 0, kr := 0, ct := 1, kt := 1, eval := fun x _ => L x }, fun x => ⟨fun hLx => ?_, fun hLx => ?_⟩⟩
    · unfold acceptProb acceptCount
      have hcard : (Finset.univ.filter fun _ : Fin (2 ^ (0 * (x.length + 1) ^ 0)) => L x = true).card = 1 := by
        simp only [hLx, Finset.filter_true]
        rw [Finset.card_univ, Fintype.card_fin]
        simp
      rw [hcard]; norm_num
    · unfold acceptCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro _ _
      simp [hLx]
  have hBPP := inRP_subset_inBPP hRP
  have hMA := inBPP_subset_inMA hBPP
  have hAM := inBPP_subset_inAM hBPP
  have hZ := gz97_bpp_subset_zppnp hBPP
  have hSP := gz97_bpp_subset_sigma2_inter_pi2 hBPP
  exact ⟨hRP, hBPP, hMA, hAM, hZ, hSP.1, hSP.2⟩

/-- **Bridge 3 (`gz97_finite_automata_bridge`):**
Every regular finite-list DFA language (`PNP.FiniteAutomata.decideWord words`, recognized by
`compile words`) and every finite-support diagonal DFA language (`PNP.FiniteDiagonal.language run p`,
recognized by `diagonalDFA run p`) sits at the base of the Goldreich–Zuckerman inclusion tower
`REG ⊆ RP ⊆ BPP ⊆ MA ⊆ ZPP^{NP} ⊆ Σ₂^P ∩ Π₂^P`. -/
theorem gz97_finite_automata_bridge :
    (∀ words : List Word,
      Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
      (∀ input : Word, PNP.FiniteAutomata.decideWord words input = true ↔ input ∈ words) ∧
      (InRP (PNP.FiniteAutomata.decideWord words) ∧
        InBPP (PNP.FiniteAutomata.decideWord words) ∧
        InZPPNP (PNP.FiniteAutomata.decideWord words) ∧
        InSigma2 (PNP.FiniteAutomata.decideWord words) ∧
        InPi2 (PNP.FiniteAutomata.decideWord words))) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : ℕ),
      Language.IsRegular ({input | PNP.FiniteDiagonal.language run p input = true} : Language Bool) ∧
      InBPP (PNP.FiniteDiagonal.language run p) ∧
      InZPPNP (PNP.FiniteDiagonal.language run p) ∧
      InSigma2 (PNP.FiniteDiagonal.language run p) ∧
      InPi2 (PNP.FiniteDiagonal.language run p)) := by
  refine ⟨fun words => ?_, fun run p => ?_⟩
  · have hc := deterministic_in_gz97_chain (PNP.FiniteAutomata.decideWord words)
    exact ⟨PNP.FiniteAutomata.list_language_regular words,
      PNP.FiniteAutomata.decideWord_iff words,
      ⟨hc.1, hc.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2⟩⟩
  · have hc := deterministic_in_gz97_chain (PNP.FiniteDiagonal.language run p)
    exact ⟨PNP.FiniteAutomata.diagonal_language_regular run p,
      hc.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2⟩

end FiniteAutomataBridge

/-! ## Bridge 4: Alternation & `APTIME = PSPACE` (`CKSAPTimeEqPSPACETheorem`) -/

section CKSBridge

/-- Decode the first `m` bits of a Boolean list `w` (defaulting to `false` if shorter) into
`Fin (2 ^ m)`. -/
def wordPrefixToFin (m : ℕ) (w : List Bool) : Fin (2 ^ m) :=
  (finPow2EquivBits m).symm fun i => w.getD i.val false

/-- Taking the `m`-bit prefix of `finToWord m r ++ List.replicate pad false` recovers `r` exactly. -/
theorem wordPrefixToFin_finToWord_append (m pad : ℕ) (r : Fin (2 ^ m)) :
    wordPrefixToFin m (finToWord m r ++ List.replicate pad false) = r := by
  unfold wordPrefixToFin
  apply (finPow2EquivBits m).injective
  rw [(finPow2EquivBits m).apply_symm_apply]
  funext i
  have hlt : i.val < (finToWord m r).length := by rw [finToWord_length]; exact i.isLt
  rw [List.getD_eq_getElem _ _ (by simp [finToWord_length]; omega), List.getElem_append_left hlt]
  simp [finToWord]

/-- Compile any `InSigma2 L` language into CKS's `2`-block alternating quantifier machine `sigmaATM`
and deterministic path-replay evaluator `dfsEval` (`Σ₂^P ⊆ ATIME(O(M)) ⊆ DSPACE(O(M))`). -/
theorem inSigma2_to_cks_sigmaATM_dspace {L : Word → Bool} (hS2 : InSigma2 L) :
    ∃ (cM kM : ℕ) (Vcks : Word → List (List Bool) → Bool),
      ∀ x : Word,
        let M := cM * (x.length + 1) ^ kM
        -- (1) Exact alternating-machine acceptance at depth `2 * (M + 1)`:
        ((PNP.CKSAPTimeEqPSPACETheorem.sigmaATM M (Vcks x)).eval
            (2 * (M + 1)) ⟨2, true, [], []⟩ = true ↔ L x = true) ∧
        -- (2) Deterministic path-replay `DSPACE` evaluation with stack depth `≤ 2 * (M + 1)`:
        (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM M (Vcks x))
            ⟨2, true, [], []⟩ (2 * (M + 1)) [] = true ↔ L x = true) ∧
        (∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls
            (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM M (Vcks x))
            ⟨2, true, [], []⟩ (2 * (M + 1)) [] t' q →
          q.length ≤ 2 * (M + 1) ∧ ∀ i ∈ q, i < 2) := by
  obtain ⟨c1, k1, c2, k2, V, hV⟩ := hS2
  let cM : ℕ := c1 + c2
  let kM : ℕ := max k1 k2
  have hm1 : ∀ n : ℕ, c1 * (n + 1) ^ k1 ≤ cM * (n + 1) ^ kM := by
    intro n
    have hpow : (n + 1) ^ k1 ≤ (n + 1) ^ kM := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    exact Nat.mul_le_mul (Nat.le_add_right c1 c2) hpow
  have hm2 : ∀ n : ℕ, c2 * (n + 1) ^ k2 ≤ cM * (n + 1) ^ kM := by
    intro n
    have hpow : (n + 1) ^ k2 ≤ (n + 1) ^ kM := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    exact Nat.mul_le_mul (Nat.le_add_left c2 c1) hpow
  let Vcks (x : Word) : List (List Bool) → Bool
    | [y1, y2] =>
        V x (wordPrefixToFin (c1 * (x.length + 1) ^ k1) y1)
            (wordPrefixToFin (c2 * (x.length + 1) ^ k2) y2)
    | _ => false
  refine ⟨cM, kM, Vcks, fun x => ?_⟩
  intro M
  have hQPred : PNP.CKSAPTimeEqPSPACETheorem.QPred M (Vcks x) 2 true [] ↔ L x = true := by
    rw [hV x]
    simp only [PNP.CKSAPTimeEqPSPACETheorem.QPred, List.nil_append, List.cons_append, Vcks]
    constructor
    · rintro ⟨y1, _, hall⟩
      refine ⟨wordPrefixToFin (c1 * (x.length + 1) ^ k1) y1, fun z => ?_⟩
      let pad2 := M - c2 * (x.length + 1) ^ k2
      let y2 := finToWord (c2 * (x.length + 1) ^ k2) z ++ List.replicate pad2 false
      have hy2_len : y2.length = M := by
        have hle := hm2 x.length
        simp only [y2, List.length_append, finToWord_length, List.length_replicate, pad2, M]
        omega
      have hz := hall y2 hy2_len
      rwa [wordPrefixToFin_finToWord_append] at hz
    · rintro ⟨y, hall⟩
      let pad1 := M - c1 * (x.length + 1) ^ k1
      let y1 := finToWord (c1 * (x.length + 1) ^ k1) y ++ List.replicate pad1 false
      have hy1_len : y1.length = M := by
        have hle := hm1 x.length
        simp only [y1, List.length_append, finToWord_length, List.length_replicate, pad1, M]
        omega
      refine ⟨y1, hy1_len, fun y2 _ => ?_⟩
      rw [wordPrefixToFin_finToWord_append]
      exact hall (wordPrefixToFin (c2 * (x.length + 1) ^ k2) y2)
  have heval := PNP.CKSAPTimeEqPSPACETheorem.sigmaATM_eval M (Vcks x) 2 true []
  have hdspace := PNP.CKSAPTimeEqPSPACETheorem.sigma_in_dspace M (Vcks x) 2 true
  exact ⟨heval.trans hQPred, hdspace.1.trans hQPred, hdspace.2⟩

/-- **Bridge 4 (`gz97_cks_aptime_bridge`):**
Every `BPP` and every `MA` language compiles via Goldreich–Zuckerman's `Σ₂^P` inclusion directly
into CKS's `2`-block alternating machine `sigmaATM` and deterministic `DSPACE(O(M))` path-replay
evaluator (`BPP ⊆ MA ⊆ ZPP^{NP} ⊆ Σ₂^P ⊆ APTIME ⊆ PSPACE`). -/
theorem gz97_cks_aptime_bridge :
    (∀ L : Word → Bool, InBPP L →
      ∃ (cM kM : ℕ) (Vcks : Word → List (List Bool) → Bool),
        ∀ x : Word,
          let M := cM * (x.length + 1) ^ kM
          ((PNP.CKSAPTimeEqPSPACETheorem.sigmaATM M (Vcks x)).eval
              (2 * (M + 1)) ⟨2, true, [], []⟩ = true ↔ L x = true) ∧
          (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
              (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM M (Vcks x))
              ⟨2, true, [], []⟩ (2 * (M + 1)) [] = true ↔ L x = true)) ∧
    (∀ L : Word → Bool, InMA L →
      ∃ (cM kM : ℕ) (Vcks : Word → List (List Bool) → Bool),
        ∀ x : Word,
          let M := cM * (x.length + 1) ^ kM
          ((PNP.CKSAPTimeEqPSPACETheorem.sigmaATM M (Vcks x)).eval
              (2 * (M + 1)) ⟨2, true, [], []⟩ = true ↔ L x = true) ∧
          (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
              (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM M (Vcks x))
              ⟨2, true, [], []⟩ (2 * (M + 1)) [] = true ↔ L x = true)) := by
  refine ⟨fun L hL => ?_, fun L hL => ?_⟩
  · obtain ⟨cM, kM, Vcks, h⟩ := inSigma2_to_cks_sigmaATM_dspace (gz97_bpp_in_sigma2_two_shift hL)
    exact ⟨cM, kM, Vcks, fun x => ⟨(h x).1, (h x).2.1⟩⟩
  · obtain ⟨cM, kM, Vcks, h⟩ := inSigma2_to_cks_sigmaATM_dspace (gz97_ma_subset_sigma2_inter_pi2 hL).1
    exact ⟨cM, kM, Vcks, fun x => ⟨(h x).1, (h x).2.1⟩⟩

end CKSBridge

/-! ## Bridge 5 & Unified Atlas: Grand Barrier Synthesis (`GrandBarrierSynthesis`) -/

section GrandBarrierBridgeAndAtlas

/-- **Bridge 5 (`gz97_grand_barrier_synthesis_bridge`):**
Unites Goldreich–Zuckerman's two-shift `BPP ⊆ Σ₂^P ∩ Π₂^P`, `BPP ⊆ ZPP^{NP}`, `MA ⊆ ZPP^{NP}`,
and `k = 1` vs. `k = 2` sharpness with the constructive active-variable SAT and Shannon
non-uniform lower-bound conjuncts of `unconditional_constructive_separations_choice_free` and
`four_barrier_and_escape_route_synthesis`.
Note: `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is strictly isolated here and
in the unified atlas below. -/
theorem gz97_grand_barrier_synthesis_bridge
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Goldreich–Zuckerman core inclusions (`BPP ⊆ ZPP^{NP} ⊆ Σ₂^P ∩ Π₂^P`, `MA ⊆ ZPP^{NP}`):
    ((∀ L : Word → Bool, InBPP L → InZPPNP L ∧ InSigma2 L ∧ InPi2 L) ∧
      (∀ L : Word → Bool, InMA L → InZPPNP L ∧ InSigma2 L ∧ InPi2 L)) ∧
    -- (2) Choice-free constructive SAT & Shannon non-uniform separation from `GrandBarrierSynthesis`:
    ((∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (3) Four-Barrier Synthesis (Relativization, Natural Proofs, Indirect Diagonalization, Williams):
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ4) ∧
      (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : ℕ → ℕ},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun L hL => ⟨gz97_bpp_subset_zppnp hL, gz97_bpp_subset_sigma2_inter_pi2 hL⟩,
      fun L hL => ⟨gz97_ma_subset_zppnp hL, gz97_ma_subset_sigma2_inter_pi2 hL⟩⟩,
    ⟨hcf.1, hcf.2.1⟩,
    ⟨⟨hfb.1.1.1, hfb.1.1.2.1, hfb.1.1.2.2.2.2.1⟩, hfb.2.1.1, hfb.2.2.2.1⟩⟩

/-- **Unified Goldreich–Zuckerman (1997 / 2011) Atlas Theorem
(`two_shift_bpp_in_ph_goldreich_zuckerman_97_atlas`):**
Packages all pillars of Goldreich–Zuckerman (*"Another Proof That `BPP ⊆ PH` (and More)"*,
LNCS 6650, pp. 40–53, 2011; ECCC TR97-045, 1997) together with all five live public `PNP` bridges:
1. **Error Reduction & Expander Amplification:** pairwise-independent `AffineHash`, Chebyshev
   `1/3 → 1/16` reduction, explicit pure-`ℚ` AGHP spectral expander walks, and Key Lemma 1
   (`gz97_subexp_bad_set_compression`).
2. **Two-Shift `BPP ⊆ Σ₂^P ∩ Π₂^P` & `BPP ⊆ ZPP^{NP}`:** exact `k = 2` XOR-shift separation and
   `≥ 15 / 16` zero-error `NP`-oracle certification (`gz97_bpp_subset_zppnp_fifteen_sixteenths`).
3. **`MA ⊆ ZPP^{NP} ⊆ Σ₂^P ∩ Π₂^P` ("and More"):** perfect completeness + adaptive prefix search +
   two-shift verification (`gz97_ma_subset_zppnp`, `gz97_ma_subset_sigma2_inter_pi2`).
4. **Sharpness & `decide` Witnesses:** `k = 1` impossibility vs. `k = 2` optimality, `Θ(2^(m/2))`
   two-subspace tightness, and five executable `decide` witnesses.
5. **Five Live Public `PNP` Bridges:** `MerlinArthurProofSystemsAndCollapse`,
   `Nisan91AC0DesignCore`, `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`, and `GrandBarrierSynthesis`. -/
theorem two_shift_bpp_in_ph_goldreich_zuckerman_97_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- Pillar 1: Pairwise hashing, explicit AGHP expander, and Key Lemma 1 bad-set compression:
    ((∀ (m k : ℕ) (x₁ x₂ : Cube m), x₁ ≠ x₂ → ∀ (y₁ y₂ : Cube k),
        (Finset.univ.filter fun h : AffineHash m k =>
          evalAffineHash h x₁ = y₁ ∧ evalAffineHash h x₂ = y₂).card * (2 ^ k * 2 ^ k) =
          Fintype.card (AffineHash m k)) ∧
      (∀ m : ℕ, IsSpectralExpander (aghpExpander m (Nat.log 2 m + 5)) (1 / 16)) ∧
      (∀ L : Word → Bool, InBPP L →
        ∃ P' : RandWordProg, ∀ x : Word,
          let m' := P'.rLen x.length
          18 ≤ m' ∧ 16 * (errorCount (P'.eval x) (L x)) ^ 2 < 2 ^ m' ∧
          2 ^ (x.length + 2) * errorCount (P'.eval x) (L x) < 2 ^ m')) ∧
    -- Pillar 2: Two-shift `BPP ⊆ Σ₂^P ∩ Π₂^P`, `BPP ⊆ ZPP^{NP}`, and `MA ⊆ ZPP^{NP}`:
    ((∀ L : Word → Bool, InBPP L → InZPPNP L ∧ InSigma2 L ∧ InPi2 L) ∧
      (∀ L : Word → Bool, InMA L → InZPPNP L ∧ InSigma2 L ∧ InPi2 L) ∧
      (∀ L : Word → Bool, InZPPNP L → InSigma2 L ∧ InPi2 L)) ∧
    -- Pillar 3: Exact `k = 1` vs `k = 2` optimality, `Θ(2^(m/2))` tightness, & `decide` witnesses:
    ((∀ {m : ℕ} (B : Finset (Fin (2 ^ m))), 1 ≤ B.card → B.card ^ 2 < 2 ^ m →
        (¬ ∃ s₁ : Fin (2 ^ m), ∀ r : Fin (2 ^ m), xorFin r s₁ ∉ B) ∧
        (∃ s₁ s₂ : Fin (2 ^ m), ∀ r : Fin (2 ^ m), xorFin r s₁ ∉ B ∨ xorFin r s₂ ∉ B)) ∧
      (∀ k : ℕ,
        let B := halfSubspace k ∪ compHalfSubspace k
        B.card = 2 * 2 ^ k - 1 ∧
        ∀ s₁ s₂ : Fin (2 ^ (2 * k)), ∃ r : Fin (2 ^ (2 * k)), xorFin r s₁ ∈ B ∧ xorFin r s₂ ∈ B) ∧
      (∀ s₁ : Fin (2 ^ 3), ∃ r : Fin (2 ^ 3), xorFin r s₁ = ⟨0, by decide⟩)) ∧
    -- Pillar 4: Five live public `PNP` bridges (MA/BHZ, Nisan91, DFA, CKS `APTIME=PSPACE`, Barriers):
    ((∀ L : Word → Bool, PNP.MerlinArthurProofSystems.InBM_MA L →
        InZPPNP L ∧ InSigma2 L ∧ InPi2 L) ∧
      (∀ {m : ℕ} (P : Fin (2 ^ m) → Bool),
        acceptProb P =
          PNP.Nisan91AC0DesignCore.unifProb (fun b : Fin m → Bool => P ((finPow2EquivBits m).symm b))) ∧
      (∀ words : List Word,
        Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
        InZPPNP (PNP.FiniteAutomata.decideWord words)) ∧
      (∀ L : Word → Bool, InBPP L →
        ∃ (cM kM : ℕ) (Vcks : Word → List (List Bool) → Bool),
          ∀ x : Word,
            let M := cM * (x.length + 1) ^ kM
            (PNP.CKSAlternatingTimeVsSpaceCore.dfsEval
                (PNP.CKSAPTimeEqPSPACETheorem.sigmaATM M (Vcks x))
                ⟨2, true, [], []⟩ (2 * (M + 1)) [] = true ↔ L x = true)) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  have hb1 := gz97_merlin_arthur_bridge
  have hb2 := gz97_nisan91_prg_bridge
  have hb3 := gz97_finite_automata_bridge
  have hb4 := gz97_cks_aptime_bridge
  have hb5 := gz97_grand_barrier_synthesis_bridge
  refine ⟨⟨fun m k x₁ x₂ hne y₁ y₂ => affineHash_pairwise_indep hne y₁ y₂,
      fun m => aghpExpander_lam_le_sixteenth m,
      fun _ hL => gz97_subexp_bad_set_compression hL⟩,
    ⟨hb5.1.1, hb5.1.2, fun _ hZ => gz97_zppnp_subset_sigma2_inter_pi2 hZ⟩,
    ⟨fun B hp hs => two_shift_exact_optimality B hp hs,
      fun k => two_subspaces_no_two_shift_cover k,
      witness_m3_one_shift_impossible⟩,
    ⟨hb1.1, hb2.1, fun words => ⟨(hb3.1 words).1, (hb3.1 words).2.2.2.2.1⟩,
      fun L hL => by
        obtain ⟨cM, kM, Vcks, h⟩ := hb4.1 L hL
        exact ⟨cM, kM, Vcks, fun x => (h x).2⟩,
      hb5.2.1.2⟩⟩

end GrandBarrierBridgeAndAtlas

end PNP.TwoShiftBPPInPHGoldreichZuckerman97Atlas
