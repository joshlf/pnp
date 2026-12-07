/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AKS87ExpanderWalkHittingCore
import PNP.AKS87ExpanderChernoffCore
import PNP.AKS87RandomnessEfficientDerandTheorem
import PNP.HardnessVsRandomnessNW
import PNP.NisanZuckermanExtractorCore
import PNP.SpaceBoundedPRGNisanZuckermanAtlas
import PNP.SelfReduciblePSPACE
import PNP.RegularResAndROBP

/-!
# Expander-walk derandomization: the Ajtai–Komlós–Szemerédi (1987) atlas

This capstone module collects the formalization of the expander-walk method of Ajtai, Komlós,
and Szemerédi, *Deterministic simulation in LOGSPACE* (STOC 1987, pp. 132–140,
`doi:10.1145/28395.28410`), developed in `PNP.AKS87ExpanderWalkHittingCore`,
`PNP.AKS87ExpanderChernoffCore`, and `PNP.AKS87RandomnessEfficientDerandTheorem`. It also connects
that development to five other modules of the repository.

## Bridges

1. **Finite distributions (`PNP.NisanZuckermanExtractorCore`).** For the uniform distribution,
   the exact rational `probEvent` equals the real average used here (`probEvent_unif_eq_avg`).
   Hence the one-sided amplifier's rejection probability, stated as a `probEvent`, is at most
   `2 ^ (-(k + 1))` (`aks87_rp_probEvent`).
2. **Bit-level ROBPs (`PNP.SpaceBoundedPRGNisanZuckermanAtlas`).** Every bit-level read-once
   program `ROBP W ((n + 1) m)` of that development is a block program over `𝔽₂^m` of width `W`
   (`blockProg`, `robpEval_joinMulBits`). The bit-level walk generator `walkBitGen` therefore
   satisfies `robpFools W ((n + 1) m) walkBitGen ε` whenever `n lam √W ≤ ε`
   (`walkBitGen_robpFools`).
3. **Nisan–Wigderson distinguishers (`PNP.HardnessVsRandomnessNW`).** Re-encoding the seeds as
   `aksSeedBits m n s` bits gives `aksBitGen`. By the atlas lemma
   `robpFools_not_distinguishesWithInvAdv`, no width-`W ≤ 4 ^ c` read-once program distinguishes it
   in the sense of `DistinguishesWithInvAdv` with any `invEps < 8`
   (`aksBitGen_not_distinguished`).
4. **Quantified Boolean formulas (`PNP.SelfReduciblePSPACE`).** The hitting property of the
   deterministic simulation is an existential quantifier prefix over the seed bits, evaluated by
   the published `evalQBFGen` (`aks87_hitting_evalQBFGen`).
5. **Clauses and resolution (`PNP.RegularResAndROBP`).** A nonempty clause is falsified by at most
   half of all assignments (`density_clause_reject_le_half`), so a `2 k`-step walk finds a
   satisfying assignment except with probability `2 ^ (-(k + 1))` (`aks87_walk_finds_clause_witness`).
   Conversely, if a CNF has a regular resolution refutation, the amplified search never accepts
   (`aks87_search_sound_of_regularRes`).

The capstone `expander_walk_derand_aks87_atlas` packages four pillars: hitting, tail bounds,
amplification and simulation, and the bridges.

## Scope

The concrete expander is the Alon–Goldreich–Håstad–Peralta Cayley graph on `𝔽₂^m` with
`2 ^ (2 ℓ)` labels and `lam = (m - 1) / 2 ^ ℓ`. Its degree grows polynomially in `m`, so the
explicit one-sided amplifier uses `m + 4 k (⌊log₂ m⌋ + 3)` bits; the `m + O(k)` bound holds for
every constant-degree spectral expander (`aks87_rp_amp_general`), but no constant-degree family
is constructed here. All simulation results concern layered read-once block programs; space
bounded Turing machines are not formalized.
-/

namespace PNP.ExpanderWalkDerandAKS87Atlas

open Finset PNP.AKS87ExpanderWalkHittingCore PNP.AKS87ExpanderChernoffCore
  PNP.AKS87RandomnessEfficientDerandTheorem

-- Decidable equality on `𝔽₂^m` is taken from Mathlib, as in the three core modules, rather than
-- from the specialised instance on `Fin k → β` that the imported atlas brings into scope.
attribute [local instance 2000] Fintype.decidablePiFintype

section Distributions

/-- **Bridge to `NisanZuckermanExtractorCore`.** Under the uniform distribution, the exact
rational probability of an event equals the real average of its indicator. -/
theorem probEvent_unif_eq_avg {α : Type} [Fintype α] [Nonempty α] (E : α → Bool) :
    ((PNP.NisanZuckermanExtractorCore.probEvent (PNP.NisanZuckermanExtractorCore.unifDist α) E
        : ℚ) : ℝ)
      = avg (fun x => if E x = true then (1 : ℝ) else 0) := by
  unfold PNP.NisanZuckermanExtractorCore.probEvent avg
  push_cast
  simp only [PNP.NisanZuckermanExtractorCore.unifDist_apply]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

/-- **One-sided amplification as a `probEvent`.** The rejection probability of the explicit
one-sided amplifier, computed exactly in `ℚ` under the uniform seed distribution, is at most
`2 ^ (-(k + 1))`. -/
theorem aks87_rp_probEvent (m k : ℕ) (A : Cube m → Bool) (hA : density (rejectSet A) ≤ 1 / 2) :
    ((PNP.NisanZuckermanExtractorCore.probEvent
        (PNP.NisanZuckermanExtractorCore.unifDist
          (Cube m × (Fin (2 * k) → GF2 (labelBits m 2) × GF2 (labelBits m 2))))
        (fun p => !ampOr (cubeExpander m (labelBits m 2)) (2 * k) A p) : ℚ) : ℝ)
      ≤ (1 / 2) ^ (k + 1) := by
  rw [probEvent_unif_eq_avg]
  refine le_trans (le_of_eq ?_) (aks87_rp_randomness_efficient_amp m k A hA).1
  unfold ampOrRejectProb
  congr 1
  funext p
  simp

end Distributions

section BitPrograms

variable {m : ℕ}

/-- The bits of a point of `𝔽₂^m`. -/
def cubeToBits (v : Cube m) : Fin m → Bool := fun i => decide (v i = 1)

/-- The point of `𝔽₂^m` with the given bits. -/
def bitsToCube (b : Fin m → Bool) : Cube m := fun i => if b i then 1 else 0

/-- `𝔽₂^m` is in bijection with `m`-bit strings. -/
def cubeBitsEquiv (m : ℕ) : Cube m ≃ (Fin m → Bool) where
  toFun := cubeToBits
  invFun := bitsToCube
  left_inv v := by
    funext i
    rcases zmod2_cases (v i) with h | h <;> simp [cubeToBits, bitsToCube, h]
  right_inv b := by
    funext i
    cases h : b i <;> simp [cubeToBits, bitsToCube, h]

/-- A bit-level read-once program of length `(n + 1) m`, viewed as a block program over `𝔽₂^m`:
layer `j` runs the `m` bit-steps `j m, …, j m + m - 1` on the bits of the block. -/
def blockProg {W n : ℕ} (M : PNP.NisanZuckermanBlockSourcePRG.ROBP W ((n + 1) * m)) :
    BlockProgram (Fin W) (Cube m) where
  start := M.start
  trans j s v :=
    if h : 0 + j * m + m ≤ (n + 1) * m then
      PNP.NisanZuckermanBlockSourcePRG.robpRunFrom M s (0 + j * m) m h (cubeToBits v)
    else s
  accept := M.acc

/-- Inside the program, a block layer runs the corresponding bit-steps. -/
theorem blockProg_trans {W n : ℕ} (M : PNP.NisanZuckermanBlockSourcePRG.ROBP W ((n + 1) * m))
    {j : ℕ} (h : 0 + j * m + m ≤ (n + 1) * m) (s : Fin W) (v : Cube m) :
    (blockProg M).trans j s v
      = PNP.NisanZuckermanBlockSourcePRG.robpRunFrom M s (0 + j * m) m h (cubeToBits v) := by
  simp only [blockProg, h, ↓reduceDIte]

/-- The block program run agrees with the block-wise bit-level run `robpRunBlocks`. -/
theorem run_blockProg {W n : ℕ} (M : PNP.NisanZuckermanBlockSourcePRG.ROBP W ((n + 1) * m)) :
    ∀ (K : ℕ) (hK : 0 + K * m ≤ (n + 1) * m) (x : Fin K → Cube m),
      (blockProg M).run K x
        = PNP.NisanZuckermanBlockSourcePRG.robpRunBlocks M M.start 0 K m hK
            (fun j => cubeToBits (x j))
  | 0, _, _ => rfl
  | K + 1, hK, x => by
      have h : 0 + K * m + m ≤ (n + 1) * m := by
        rw [Nat.succ_mul] at hK
        omega
      have hK' : 0 + K * m ≤ (n + 1) * m := by omega
      show (blockProg M).trans K ((blockProg M).run K (Fin.init x)) (x (Fin.last K)) = _
      rw [blockProg_trans M h, run_blockProg M K hK' (Fin.init x)]
      rfl

/-- **Bit-level evaluation of a block program.** Evaluating the bit-level program on the
concatenated bits of `n + 1` blocks is running the block program on the blocks. -/
theorem robpEval_joinMulBits {W n : ℕ} (M : PNP.NisanZuckermanBlockSourcePRG.ROBP W ((n + 1) * m))
    (x : Fin (n + 1) → Cube m) :
    PNP.NisanZuckermanBlockSourcePRG.robpEval M
        (PNP.NisanZuckermanBlockSourcePRG.joinMulBits (fun j => cubeToBits (x j)))
      = (blockProg M).accept ((blockProg M).run (n + 1) x) := by
  unfold PNP.NisanZuckermanBlockSourcePRG.robpEval
  rw [PNP.NisanZuckermanBlockSourcePRG.robpRunFrom_joinMulBits M M.start 0 (n + 1) m
    (by omega), run_blockProg M (n + 1) (by omega) x]
  rfl

/-- The block strings of `n + 1` blocks are in bijection with bit strings of length `(n + 1) m`. -/
def blocksBitsEquiv (n m : ℕ) : (Fin (n + 1) → Cube m) ≃ (Fin ((n + 1) * m) → Bool) :=
  (Equiv.arrowCongr (Equiv.refl _) (cubeBitsEquiv m)).trans
    (PNP.NisanZuckermanBlockSourcePRG.splitMulBitsEquiv (n + 1) m).symm

/-- The bijection concatenates the bits of the blocks. -/
theorem blocksBitsEquiv_apply (n m : ℕ) (x : Fin (n + 1) → Cube m) :
    blocksBitsEquiv n m x
      = PNP.NisanZuckermanBlockSourcePRG.joinMulBits (fun j => cubeToBits (x j)) := rfl

/-- The bit-level expander-walk generator: concatenate the bits of the reversed walk. -/
def walkBitGen {L : Type} (G : LabelledGraph (Cube m) L) (n : ℕ) (p : Cube m × (Fin n → L)) :
    Fin ((n + 1) * m) → Bool :=
  PNP.NisanZuckermanBlockSourcePRG.joinMulBits (fun j => cubeToBits (walkGen G n p j))

/-- The acceptance frequency of the bit-level generator is the block-level one. -/
theorem avg_walkBitGen {L : Type} [Fintype L] (G : LabelledGraph (Cube m) L)
    {W n : ℕ} (M : PNP.NisanZuckermanBlockSourcePRG.ROBP W ((n + 1) * m)) :
    avg (fun p : Cube m × (Fin n → L) =>
        if PNP.NisanZuckermanBlockSourcePRG.robpEval M (walkBitGen G n p) = true then (1 : ℝ)
        else 0)
      = genAccept G (blockProg M) n := by
  unfold genAccept
  congr 1
  funext p
  rw [walkBitGen, robpEval_joinMulBits]

/-- The acceptance frequency on uniform bits is the block-level one. -/
theorem avg_unif_bits {W n : ℕ} (M : PNP.NisanZuckermanBlockSourcePRG.ROBP W ((n + 1) * m)) :
    avg (fun y : Fin ((n + 1) * m) → Bool =>
        if PNP.NisanZuckermanBlockSourcePRG.robpEval M y = true then (1 : ℝ) else 0)
      = unifAccept (blockProg M) n := by
  rw [← avg_equiv (blocksBitsEquiv n m)]
  unfold unifAccept
  congr 1
  funext x
  rw [blocksBitsEquiv_apply, robpEval_joinMulBits]

/-- **Bridge to `SpaceBoundedPRGNisanZuckermanAtlas`.** On a `lam`-spectral expander on `𝔽₂^m`,
the bit-level walk generator fools every width-`W` bit-level read-once program of length
`(n + 1) m` within any rational `ε ≥ n lam √W`. -/
theorem walkBitGen_robpFools {L : Type} [Fintype L] [Nonempty L] {G : LabelledGraph (Cube m) L}
    {lam : ℝ} (hG : IsSpectral G lam) (W n : ℕ) (ε : ℚ)
    (hε : (n : ℝ) * lam * √(W : ℝ) ≤ ε) :
    PNP.NisanZuckermanBlockSourcePRG.robpFools W ((n + 1) * m) (walkBitGen G n) ε := by
  intro M
  have hf := aks87_walk_fools_block_program hG (blockProg M) n
  rw [Fintype.card_fin] at hf
  unfold PNP.NisanZuckermanBlockSourcePRG.robpProb
  rw [PNP.NisanZuckermanExtractorCore.probEvent_mapDist, ← Rat.cast_le (K := ℝ)]
  push_cast
  rw [probEvent_unif_eq_avg, probEvent_unif_eq_avg, avg_walkBitGen, avg_unif_bits]
  exact hf.trans hε

end BitPrograms

section NWBridge

/-- The seed space of the explicit simulation is in bijection with `aksSeedBits m n s` bits. -/
noncomputable def aksSeedEquiv (m n s : ℕ) :
    (Fin (aksSeedBits m n s) → Bool)
      ≃ (Cube m × (Fin n → GF2 (labelBits m s) × GF2 (labelBits m s))) :=
  Fintype.equivOfCardEq (by rw [card_cube_seeds]; simp)

/-- The explicit bit-level generator with seeds encoded as `aksSeedBits m n s` bits. -/
noncomputable def aksBitGen (m n s : ℕ) :
    (Fin (aksSeedBits m n s) → Bool) → (Fin ((n + 1) * m) → Bool) :=
  fun z => walkBitGen (cubeExpander m (labelBits m s)) n (aksSeedEquiv m n s z)

/-- Re-encoding the seeds does not change the acceptance frequency. -/
theorem avg_aksBitGen (m n s : ℕ) {W : ℕ}
    (M : PNP.NisanZuckermanBlockSourcePRG.ROBP W ((n + 1) * m)) :
    avg (fun z : Fin (aksSeedBits m n s) → Bool =>
        if PNP.NisanZuckermanBlockSourcePRG.robpEval M (aksBitGen m n s z) = true then (1 : ℝ)
        else 0)
      = genAccept (cubeExpander m (labelBits m s)) (blockProg M) n := by
  rw [← avg_walkBitGen, ← avg_equiv (aksSeedEquiv m n s).symm]
  congr 1
  funext p
  simp only [aksBitGen, Equiv.apply_symm_apply]

/-- The explicit bit-level generator fools width-`W ≤ 4 ^ c` programs within `1/8` when
`s = c + ⌊log₂ n⌋ + 4`. -/
theorem aksBitGen_robpFools (m n c W : ℕ) (hW : W ≤ 4 ^ c) :
    PNP.NisanZuckermanBlockSourcePRG.robpFools W ((n + 1) * m)
      (aksBitGen m n (simSpectralBits n c)) (1 / 8) := by
  intro M
  obtain ⟨hG, -⟩ := cubeExpander_small_lambda m (simSpectralBits n c)
  have hf := aks87_walk_fools_block_program hG (blockProg M) n
  rw [Fintype.card_fin] at hf
  have herr := sim_error_le n c hW
  unfold PNP.NisanZuckermanBlockSourcePRG.robpProb
  rw [PNP.NisanZuckermanExtractorCore.probEvent_mapDist, ← Rat.cast_le (K := ℝ)]
  push_cast
  rw [probEvent_unif_eq_avg, probEvent_unif_eq_avg, avg_aksBitGen, avg_unif_bits]
  linarith [hf.trans herr]

/-- **Bridge to `HardnessVsRandomnessNW`.** No bit-level read-once program of width
`W ≤ 4 ^ c` distinguishes the explicit generator `aksBitGen` (seed length
`m + 2 n (⌊log₂ m⌋ + 1 + s)`, `s = c + ⌊log₂ n⌋ + 4`) from uniform with inverse advantage
`invEps < 8`. -/
theorem aksBitGen_not_distinguished (m n c W invEps : ℕ) (hW : W ≤ 4 ^ c) (hinv : invEps < 8)
    (M : PNP.NisanZuckermanBlockSourcePRG.ROBP W ((n + 1) * m)) :
    ¬ PNP.HardnessVsRandomnessNW.DistinguishesWithInvAdv (aksSeedBits m n (simSpectralBits n c))
      ((n + 1) * m) (aksBitGen m n (simSpectralBits n c))
      (PNP.NisanZuckermanBlockSourcePRG.robpEval M) invEps := by
  refine PNP.SpaceBoundedPRGNisanZuckermanAtlas.robpFools_not_distinguishesWithInvAdv
    (aksBitGen_robpFools m n c W hW) ?_ M
  have : (invEps : ℚ) < 8 := by exact_mod_cast hinv
  linarith

end NWBridge

section QBFBridge

/-- An existential quantifier prefix of length `n` holds iff some address below `2 ^ n` is true. -/
theorem evalQBFGen_exists (n : ℕ) (g : ℕ → Bool) :
    PNP.SelfReduciblePSPACE.evalQBFGen (List.replicate n true) g = true
      ↔ ∃ a < 2 ^ n, g a = true := by
  induction n generalizing g with
  | zero => simp [PNP.SelfReduciblePSPACE.evalQBFGen]
  | succ n ih =>
      simp only [List.replicate_succ, PNP.SelfReduciblePSPACE.evalQBFGen, ↓reduceIte,
        Bool.or_eq_true, ih]
      constructor
      · rintro (⟨a, ha, hga⟩ | ⟨a, ha, hga⟩)
        · exact ⟨2 * a, by rw [Nat.pow_succ]; omega, hga⟩
        · exact ⟨2 * a + 1, by rw [Nat.pow_succ]; omega, hga⟩
      · rintro ⟨a, ha, hga⟩
        rcases Nat.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
        · left
          refine ⟨k, by rw [Nat.pow_succ] at ha; omega, ?_⟩
          rw [show 2 * k = a by omega]
          exact hga
        · right
          refine ⟨k, by rw [Nat.pow_succ] at ha; omega, ?_⟩
          rw [show 2 * k + 1 = a by omega]
          exact hga

/-- The seeds of the explicit simulation, indexed by addresses `< 2 ^ aksSeedBits m n s`. -/
noncomputable def seedIndexEquiv (m n s : ℕ) :
    (Cube m × (Fin n → GF2 (labelBits m s) × GF2 (labelBits m s)))
      ≃ Fin (2 ^ aksSeedBits m n s) :=
  Fintype.equivFinOfCardEq (card_cube_seeds m n s)

/-- The truth table of a block program over the seed addresses of the explicit simulation. -/
noncomputable def seedTable {S : Type} (m n s : ℕ) (P : BlockProgram S (Cube m)) (a : ℕ) : Bool :=
  if h : a < 2 ^ aksSeedBits m n s then
    P.accept (P.run (n + 1)
      (walkGen (cubeExpander m (labelBits m s)) n ((seedIndexEquiv m n s).symm ⟨a, h⟩)))
  else false

/-- **Bridge to `SelfReduciblePSPACE`.** For a block program of width `w ≤ 4 ^ c` whose uniform
acceptance probability exceeds `1/8`, the existential quantifier prefix over the
`aksSeedBits m n s` seed bits (`s = c + ⌊log₂ n⌋ + 4`), evaluated by the published `evalQBFGen` on
the seed table, is true: the enumerated walks form a hitting set. -/
theorem aks87_hitting_evalQBFGen {S : Type} [Fintype S] [DecidableEq S] (m n c : ℕ)
    (P : BlockProgram S (Cube m)) (hw : Fintype.card S ≤ 4 ^ c) (hacc : 1 / 8 < unifAccept P n) :
    PNP.SelfReduciblePSPACE.evalQBFGen
        (List.replicate (aksSeedBits m n (simSpectralBits n c)) true)
        (seedTable m n (simSpectralBits n c) P) = true := by
  obtain ⟨hG, -⟩ := cubeExpander_small_lambda m (simSpectralBits n c)
  have herr := sim_error_le n c hw
  obtain ⟨-, -, hhit⟩ := aks87_deterministic_logspace_sim hG P n herr
  obtain ⟨p, hp⟩ := hhit (lt_of_le_of_lt herr hacc)
  rw [evalQBFGen_exists]
  set i := seedIndexEquiv m n (simSpectralBits n c) p with hi
  refine ⟨i.1, i.2, ?_⟩
  unfold seedTable
  simp only [i.2, ↓reduceDIte]
  have : (seedIndexEquiv m n (simSpectralBits n c)).symm ⟨i.1, i.2⟩ = p := by
    rw [hi]
    simp
  rw [this]
  exact hp

end QBFBridge

section ClauseBridge

variable {m : ℕ}

/-- The test "the assignment `cubeToBits r` satisfies the clause `C`". -/
def clauseTest (C : PNP.PigeonholeTreeResolution.Clause m) (r : Cube m) : Bool :=
  C.eval (cubeToBits r)

/-- Flipping coordinate `i` negates the `i`-th bit. -/
theorem cubeToBits_flip (r : Cube m) (i : Fin m) :
    cubeToBits (r + Pi.single i 1) i = !cubeToBits r i := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  simp only [cubeToBits, Pi.add_apply, Pi.single_eq_same]
  rcases zmod2_cases (r i) with h | h <;> simp [h, h11, h01]

/-- **A nonempty clause is falsified by at most half of all assignments.** Flipping the variable
of one literal maps falsifying assignments injectively to satisfying ones. -/
theorem density_clause_reject_le_half (C : PNP.PigeonholeTreeResolution.Clause m) (hC : C ≠ []) :
    density (rejectSet (clauseTest C)) ≤ 1 / 2 := by
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil C hC
  have hmaps : ∀ r ∈ rejectSet (clauseTest C),
      (fun r : Cube m => r + Pi.single l.var 1) r ∈ Finset.univ \ rejectSet (clauseTest C) := by
    intro r hr
    have hr' : C.eval (cubeToBits r) = false := (Finset.mem_filter.mp hr).2
    have hlf : l.eval (cubeToBits r) = false := by
      cases h : l.eval (cubeToBits r)
      · rfl
      · have : C.eval (cubeToBits r) = true := List.any_eq_true.mpr ⟨l, hl, h⟩
        rw [hr'] at this
        exact absurd this Bool.false_ne_true
    have hsat : C.eval (cubeToBits (r + Pi.single l.var 1)) = true := by
      refine List.any_eq_true.mpr ⟨l, hl, ?_⟩
      unfold PNP.PigeonholeTreeResolution.Lit.eval at hlf ⊢
      rw [cubeToBits_flip]
      cases hb : cubeToBits r l.var <;> cases hs : l.sign <;> simp_all
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, fun hmem => ?_⟩
    have h2 : C.eval (cubeToBits (r + Pi.single l.var 1)) = false := (Finset.mem_filter.mp hmem).2
    rw [hsat] at h2
    exact absurd h2 (by decide)
  have hinj : Set.InjOn (fun r : Cube m => r + Pi.single l.var 1)
      (rejectSet (clauseTest C) : Set (Cube m)) := by
    intro a _ b _ hab
    simpa using hab
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at hcard
  rw [density_eq_card, div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  have : 2 * (rejectSet (clauseTest C)).card ≤ Fintype.card (Cube m) := by omega
  have h' : (2 : ℝ) * (rejectSet (clauseTest C)).card ≤ Fintype.card (Cube m) := by
    exact_mod_cast this
  linarith

/-- **Bridge to `RegularResAndROBP` (search).** For every nonempty clause `C` on `m` variables, the
OR over a `2 k`-step walk on `cubeExpander m (⌊log₂ m⌋ + 3)` finds an assignment satisfying `C`
except with probability `2 ^ (-(k + 1))`, using `m + 4 k (⌊log₂ m⌋ + 3)` random bits. -/
theorem aks87_walk_finds_clause_witness (k : ℕ) (C : PNP.PigeonholeTreeResolution.Clause m)
    (hC : C ≠ []) :
    ampOrRejectProb (cubeExpander m (labelBits m 2)) (2 * k) (clauseTest C) ≤ (1 / 2) ^ (k + 1) :=
  (aks87_rp_randomness_efficient_amp m k (clauseTest C) (density_clause_reject_le_half C hC)).1

/-- **Bridge to `RegularResAndROBP` (soundness).** If a CNF on `m` variables has a regular
resolution refutation, the OR-amplified search for a satisfying assignment never accepts, on any
labelled graph and for any number of steps. -/
theorem aks87_search_sound_of_regularRes {L : Type} (G : LabelledGraph (Cube m) L) (n : ℕ)
    {cnf : PNP.PigeonholeTreeResolution.CNF m} (π : PNP.RegularResAndROBP.RegularResProof cnf)
    (p : Cube m × (Fin n → L)) :
    ampOr G n (fun r => cnf.eval (cubeToBits r)) p = false :=
  ampOr_false_of_never G n (fun r => PNP.RegularResAndROBP.regularRes_sound π (cubeToBits r)) p

end ClauseBridge

section Atlas

/-- **Pillar 1: spectral projection and hitting.** On every `lam`-spectral expander with
`lam ≤ 1`, `‖P_B W P_B‖ ≤ β + lam (1 - β)` and walks stay inside `B` with probability at most
`β (β + lam (1 - β)) ^ n`; the explicit family achieves this with no hypothesis on the graph. -/
theorem aks87_hitting_pillar :
    (∀ {V L : Type} [Fintype V] [Fintype L] [DecidableEq V] [Nonempty V] [Nonempty L]
        {G : LabelledGraph V L} {lam : ℝ}, IsSpectral G lam → lam ≤ 1 →
        ∀ (B : Finset V) (v : V → ℝ),
          nrm (proj B (walk G (proj B v))) ≤ (density B + lam * (1 - density B)) * nrm v) ∧
      (∀ {V L : Type} [Fintype V] [Fintype L] [DecidableEq V] [Nonempty V] [Nonempty L]
        {G : LabelledGraph V L} {lam : ℝ}, IsSpectral G lam → lam ≤ 1 →
        ∀ (n : ℕ) (B : Finset V),
          walkProb G n (fun _ => B) ≤ density B * (density B + lam * (1 - density B)) ^ n) ∧
      (∀ (m s n : ℕ) (B : Finset (Cube m)),
        walkProb (cubeExpander m (labelBits m s)) n (fun _ => B)
          ≤ density B * (density B + 1 / 2 ^ s * (1 - density B)) ^ n) :=
  ⟨fun hG hl B v => aks87_proj_walk_op_norm hG hl B v,
    fun hG hl n B => (aks87_expander_walk_hitting hG hl n B).1,
    fun m s n B => (aks87_cube_walk_hitting m s n B).1⟩

/-- **Pillar 2: tail bounds.** The subset-time bound `(β + lam) ^ |S|`, the majority bound
`2 ^ (-k)` for `β + lam ≤ 1/8`, and the two-sided Chernoff bound
`2 exp (-(1 - lam) ε² (n + 1) / 4)`. -/
theorem aks87_tail_pillar :
    (∀ {V L : Type} [Fintype V] [Fintype L] [DecidableEq V] [Nonempty V] [Nonempty L]
        {G : LabelledGraph V L} {lam β : ℝ}, IsSpectral G lam → lam ≤ 1 →
        ∀ (n : ℕ) (S : Finset (Fin (n + 1))) (A : Fin (n + 1) → Finset V),
          (∀ i, density (A i) ≤ β) → subsetProb G n S A ≤ (β + lam) ^ S.card) ∧
      (∀ {V L : Type} [Fintype V] [Fintype L] [DecidableEq V] [Nonempty V] [Nonempty L]
        {G : LabelledGraph V L} {lam β : ℝ}, IsSpectral G lam → lam ≤ 1 →
        ∀ (n : ℕ) (A : Fin (n + 1) → Finset V), (∀ i, density (A i) ≤ β) → β + lam ≤ 1 / 8 →
          ∀ k : ℕ, n + 1 ≤ 2 * k → thresholdProb G n A k ≤ (1 / 2) ^ k) ∧
      (∀ {V L : Type} [Fintype V] [Fintype L] [DecidableEq V] [Nonempty V] [Nonempty L]
        {G : LabelledGraph V L} {lam : ℝ}, IsSpectral G lam → lam ≤ 1 →
        ∀ (n : ℕ) (B : Finset V) {ε : ℝ}, 0 ≤ ε → ε ≤ 2 →
          deviationProb G n B (lam + ε) ≤ 2 * Real.exp (-((1 - lam) * ε ^ 2 * (n + 1) / 4))) :=
  ⟨fun hG hl n S A hA => (aks87_expander_walk_subset_bound hG hl n S A hA).1,
    fun hG hl n A hA hs k hk => aks87_expander_walk_majority_error hG hl n A hA hs k hk,
    fun hG hl n B _ h0 h2 => aks87_expander_two_sided_chernoff hG hl n B h0 h2⟩

/-- **Pillar 3: amplification and simulation.** One-sided amplification with
`m + 4 k (⌊log₂ m⌋ + 3)` bits, two-sided amplification with `m + 2 (2 k + 1) (⌊log₂ m⌋ + 5)` bits,
and the explicit deterministic simulation of block programs. -/
theorem aks87_amplification_pillar :
    (∀ (m k : ℕ) (A : Cube m → Bool), density (rejectSet A) ≤ 1 / 2 →
        ampOrRejectProb (cubeExpander m (labelBits m 2)) (2 * k) A ≤ (1 / 2) ^ (k + 1)) ∧
      (∀ (m k : ℕ) (A : Cube m → Bool) (ans : Bool), density (errSet A ans) ≤ 1 / 16 →
        ampMajErrProb (cubeExpander m (labelBits m 4)) (2 * k + 1) A ans ≤ (1 / 2) ^ (k + 1)) ∧
      (∀ {S : Type} [Fintype S] [DecidableEq S] (m n c : ℕ) (P : BlockProgram S (Cube m)),
        Fintype.card S ≤ 4 ^ c →
          |genAccept (cubeExpander m (labelBits m (simSpectralBits n c))) P n - unifAccept P n|
            ≤ 1 / 8) :=
  ⟨fun m k A hA => (aks87_rp_randomness_efficient_amp m k A hA).1,
    fun m k A ans hA => (aks87_bpp_randomness_efficient_amp m k A ans hA).1,
    fun m n c P hw => (aks87_cube_logspace_sim m n c P hw).1⟩

/-- **Pillar 4: bridges.** The bit-level walk generator fools the read-once programs of the
Nisan–Zuckerman development, is not distinguished in the Nisan–Wigderson sense, realises
hitting through `evalQBFGen`, and finds clause witnesses soundly. -/
theorem aks87_bridge_pillar :
    (∀ (m n c W : ℕ), W ≤ 4 ^ c →
        PNP.NisanZuckermanBlockSourcePRG.robpFools W ((n + 1) * m)
          (aksBitGen m n (simSpectralBits n c)) (1 / 8)) ∧
      (∀ (m n c W invEps : ℕ), W ≤ 4 ^ c → invEps < 8 →
        ∀ M : PNP.NisanZuckermanBlockSourcePRG.ROBP W ((n + 1) * m),
          ¬ PNP.HardnessVsRandomnessNW.DistinguishesWithInvAdv
            (aksSeedBits m n (simSpectralBits n c)) ((n + 1) * m)
            (aksBitGen m n (simSpectralBits n c))
            (PNP.NisanZuckermanBlockSourcePRG.robpEval M) invEps) ∧
      (∀ {S : Type} [Fintype S] [DecidableEq S] (m n c : ℕ) (P : BlockProgram S (Cube m)),
        Fintype.card S ≤ 4 ^ c → 1 / 8 < unifAccept P n →
          PNP.SelfReduciblePSPACE.evalQBFGen
            (List.replicate (aksSeedBits m n (simSpectralBits n c)) true)
            (seedTable m n (simSpectralBits n c) P) = true) ∧
      (∀ (m k : ℕ) (C : PNP.PigeonholeTreeResolution.Clause m), C ≠ [] →
        ampOrRejectProb (cubeExpander m (labelBits m 2)) (2 * k) (clauseTest C)
          ≤ (1 / 2) ^ (k + 1)) :=
  ⟨fun m n c W hW => aksBitGen_robpFools m n c W hW,
    fun m n c W invEps hW hinv M => aksBitGen_not_distinguished m n c W invEps hW hinv M,
    fun m n c P hw hacc => aks87_hitting_evalQBFGen m n c P hw hacc,
    fun _ k C hC => aks87_walk_finds_clause_witness k C hC⟩

/-- **Expander-walk derandomization atlas (Ajtai–Komlós–Szemerédi 1987).** The four pillars:
spectral projection and hitting, subset/majority/Chernoff tail bounds, randomness-efficient
amplification with deterministic simulation, and the bridges to the Nisan–Zuckerman,
Nisan–Wigderson, quantified-Boolean-formula, and resolution developments. -/
theorem expander_walk_derand_aks87_atlas :
    ((∀ {V L : Type} [Fintype V] [Fintype L] [DecidableEq V] [Nonempty V] [Nonempty L]
        {G : LabelledGraph V L} {lam : ℝ}, IsSpectral G lam → lam ≤ 1 →
        ∀ (B : Finset V) (v : V → ℝ),
          nrm (proj B (walk G (proj B v))) ≤ (density B + lam * (1 - density B)) * nrm v) ∧
      (∀ {V L : Type} [Fintype V] [Fintype L] [DecidableEq V] [Nonempty V] [Nonempty L]
        {G : LabelledGraph V L} {lam : ℝ}, IsSpectral G lam → lam ≤ 1 →
        ∀ (n : ℕ) (B : Finset V),
          walkProb G n (fun _ => B) ≤ density B * (density B + lam * (1 - density B)) ^ n) ∧
      (∀ (m s n : ℕ) (B : Finset (Cube m)),
        walkProb (cubeExpander m (labelBits m s)) n (fun _ => B)
          ≤ density B * (density B + 1 / 2 ^ s * (1 - density B)) ^ n)) ∧
    ((∀ {V L : Type} [Fintype V] [Fintype L] [DecidableEq V] [Nonempty V] [Nonempty L]
        {G : LabelledGraph V L} {lam β : ℝ}, IsSpectral G lam → lam ≤ 1 →
        ∀ (n : ℕ) (S : Finset (Fin (n + 1))) (A : Fin (n + 1) → Finset V),
          (∀ i, density (A i) ≤ β) → subsetProb G n S A ≤ (β + lam) ^ S.card) ∧
      (∀ {V L : Type} [Fintype V] [Fintype L] [DecidableEq V] [Nonempty V] [Nonempty L]
        {G : LabelledGraph V L} {lam β : ℝ}, IsSpectral G lam → lam ≤ 1 →
        ∀ (n : ℕ) (A : Fin (n + 1) → Finset V), (∀ i, density (A i) ≤ β) → β + lam ≤ 1 / 8 →
          ∀ k : ℕ, n + 1 ≤ 2 * k → thresholdProb G n A k ≤ (1 / 2) ^ k) ∧
      (∀ {V L : Type} [Fintype V] [Fintype L] [DecidableEq V] [Nonempty V] [Nonempty L]
        {G : LabelledGraph V L} {lam : ℝ}, IsSpectral G lam → lam ≤ 1 →
        ∀ (n : ℕ) (B : Finset V) {ε : ℝ}, 0 ≤ ε → ε ≤ 2 →
          deviationProb G n B (lam + ε) ≤ 2 * Real.exp (-((1 - lam) * ε ^ 2 * (n + 1) / 4)))) ∧
    ((∀ (m k : ℕ) (A : Cube m → Bool), density (rejectSet A) ≤ 1 / 2 →
        ampOrRejectProb (cubeExpander m (labelBits m 2)) (2 * k) A ≤ (1 / 2) ^ (k + 1)) ∧
      (∀ (m k : ℕ) (A : Cube m → Bool) (ans : Bool), density (errSet A ans) ≤ 1 / 16 →
        ampMajErrProb (cubeExpander m (labelBits m 4)) (2 * k + 1) A ans ≤ (1 / 2) ^ (k + 1)) ∧
      (∀ {S : Type} [Fintype S] [DecidableEq S] (m n c : ℕ) (P : BlockProgram S (Cube m)),
        Fintype.card S ≤ 4 ^ c →
          |genAccept (cubeExpander m (labelBits m (simSpectralBits n c))) P n - unifAccept P n|
            ≤ 1 / 8)) ∧
    ((∀ (m n c W : ℕ), W ≤ 4 ^ c →
        PNP.NisanZuckermanBlockSourcePRG.robpFools W ((n + 1) * m)
          (aksBitGen m n (simSpectralBits n c)) (1 / 8)) ∧
      (∀ (m n c W invEps : ℕ), W ≤ 4 ^ c → invEps < 8 →
        ∀ M : PNP.NisanZuckermanBlockSourcePRG.ROBP W ((n + 1) * m),
          ¬ PNP.HardnessVsRandomnessNW.DistinguishesWithInvAdv
            (aksSeedBits m n (simSpectralBits n c)) ((n + 1) * m)
            (aksBitGen m n (simSpectralBits n c))
            (PNP.NisanZuckermanBlockSourcePRG.robpEval M) invEps) ∧
      (∀ {S : Type} [Fintype S] [DecidableEq S] (m n c : ℕ) (P : BlockProgram S (Cube m)),
        Fintype.card S ≤ 4 ^ c → 1 / 8 < unifAccept P n →
          PNP.SelfReduciblePSPACE.evalQBFGen
            (List.replicate (aksSeedBits m n (simSpectralBits n c)) true)
            (seedTable m n (simSpectralBits n c) P) = true) ∧
      (∀ (m k : ℕ) (C : PNP.PigeonholeTreeResolution.Clause m), C ≠ [] →
        ampOrRejectProb (cubeExpander m (labelBits m 2)) (2 * k) (clauseTest C)
          ≤ (1 / 2) ^ (k + 1))) :=
  ⟨aks87_hitting_pillar, aks87_tail_pillar, aks87_amplification_pillar, aks87_bridge_pillar⟩

end Atlas

end PNP.ExpanderWalkDerandAKS87Atlas
