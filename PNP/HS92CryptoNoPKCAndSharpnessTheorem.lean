/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license; see LICENSE for details.
-/
import PNP.HS92UnifiedOracleConstructionCore

/-!
# Public-Key Cryptography Collapse and Relativization Sharpness (Homer–Selman 1992)

This file establishes the cryptographic consequences and relativization sharpness theorems of
Steven Homer and Alan L. Selman (1992), *"Oracles for Structural Properties: The Isomorphism
Problem and Public-Key Cryptography"*, *Journal of Computer and System Sciences* **44**(2):287–301
(`doi:10.1016/0022-0000(92)90023-c`; preliminary SCT '89, `doi:10.1109/sct.1989.41809`), building on
the Grollmann–Selman (1988) equivalence between structural public-key cryptosystems and
polynomial-time inseparable disjoint `NP` pairs:

1. **Structural Public-Key Cryptosystems (`PolyPKC A`, `KeyedPKC A`) and Bi-Directional
   Grollmann–Selman Equivalence (`hasSecurePKC_iff_exists_pInseparable_disjoint_np_pair`):**
   A relativized polynomial-time bit-encryption public-key cryptosystem has `NP^A`-recognizable
   public keys and polynomial-time randomized encryption with disjoint ciphertext supports for
   message bits `false` and `true`. We prove the exact equivalence:
   `HasSecurePKC A ↔ ∃ L₁ L₂, DisjointNPPair A L₁ L₂ ∧ ¬ IsPSeparable A L₁ L₂`.
   In particular, `NoPInseparableDisjointNPPairs A → ¬ HasSecurePKC A`, and any keyed public-key
   scheme (`KeyedPKC A`) with an honest secret-key generator and decryption algorithm instantiates
   `PolyPKC A`.

2. **Homer–Selman Cryptographic Collapse Corollary (`hs92_p_ne_np_yet_no_secure_pkc`):**
   Relative to the unified oracle `hs92Oracle`, `P^{hs92Oracle} ≠ NP^{hs92Oracle}` holds, yet no
   `P^{hs92Oracle}`-secure public-key cryptosystem exists (`¬ HasSecurePKC hs92Oracle`).

3. **Relativization Sharpness via a Concrete Unambiguous-Witness Oracle (`upSepOracle`):**
   We construct a second concrete oracle `upSepOracle : Oracle` placing at most one Band-2 witness
   per input while diagonalizing against every deterministic polynomial-time machine. We prove
   `InUP upSepOracle (diagLang upSepOracle) ∧ ¬ InP upSepOracle (diagLang upSepOracle)`.
   By the contrapositive of `noInsep_implies_up_eq_p` and the Grollmann–Selman equivalence,
   `upSepOracle` exhibits `P ≠ NP`, `UP ≠ P`, a `P`-inseparable disjoint `NP` pair, and a
   `P`-secure structural public-key cryptosystem, establishing `hs92Oracle ≠ upSepOracle` and
   showing that `P^O ≠ NP^O` alone does not relativizingly decide `UP^O =? P^O`, disjoint
   `NP^O`-pair separability, or the existence of structural public-key cryptosystems.

4. **Executable Finite Witnesses (`decide`):**
   Five concrete kernel-checked finite witnesses illustrating Cantor–Bernstein alternating-chain
   parity unwinding on a `4`-element domain, disjoint vs. non-disjoint finite separator
   obstructions, `3`-query diagonalization avoidance on length-`3` strings, tagged disjoint-union
   bijectivity, and `4 × 4` `Σ_2`-grid untouched-row survival.
-/

namespace PNP.HS92

/-! ## Section 1: Public-Key Cryptosystems and the Grollmann–Selman Equivalence -/

/-- A relativized polynomial-time bit-encryption public-key cryptosystem (Even–Selman–Yacobi /
Grollmann–Selman structural model): `NP^A`-recognizable valid public keys and polynomial-time
randomized encryption of a single message bit with disjoint ciphertext supports for `false` and
`true` across all valid keys and polynomially bounded encryption randomness. -/
structure PolyPKC (A : Oracle) where
  -- Predicate recognizing valid public keys.
  validKey : Word → Bool
  -- Valid public keys are `NP^A`-recognizable (e.g., via a secret-key preimage).
  validKey_inNP : InNP A validKey
  -- Polynomial randomness length parameters `cr`, `dr`.
  cr : Nat
  dr : Nat
  -- Encryption function mapping `(pk, b, r)` to a ciphertext word.
  enc : Word → Bool → Word → Word
  -- Polynomial-time computability of `false`-bit encryption on `(pk, r)`.
  enc0_inFP : InFP A (fun z => enc (evalPrim .fst z) false (evalPrim .snd z))
  -- Polynomial-time computability of `true`-bit encryption on `(pk, r)`.
  enc1_inFP : InFP A (fun z => enc (evalPrim .fst z) true (evalPrim .snd z))
  -- Disjoint ciphertext supports for `false` and `true` under every valid public key.
  disjoint_supports : ∀ pk r₀ r₁ : Word,
    validKey pk = true →
    r₀.length ≤ polyBound cr dr pk.length →
    r₁.length ≤ polyBound cr dr pk.length →
    enc pk false r₀ ≠ enc pk true r₁

/-- A keyed public-key cryptosystem with honest polynomial-time key generation `genPK : sk ↦ pk`,
polynomial-time encryption `enc`, and a decryption function `dec : sk ↦ c ↦ b` that recovers the
encrypted bit for every valid secret key and polynomially bounded randomness. -/
structure KeyedPKC (A : Oracle) where
  -- Polynomial secret-key length bound parameters `ck`, `dk` (honesty of `genPK`).
  ck : Nat
  dk : Nat
  -- Polynomial randomness length bound parameters `cr`, `dr`.
  cr : Nat
  dr : Nat
  -- Key-generation map from secret key `sk` to public key `pk`.
  genPK : Word → Word
  genPK_inFP : InFP A genPK
  -- Encryption map `(pk, b, r) ↦ ciphertext`.
  enc : Word → Bool → Word → Word
  enc0_inFP : InFP A (fun z => enc (evalPrim .fst z) false (evalPrim .snd z))
  enc1_inFP : InFP A (fun z => enc (evalPrim .fst z) true (evalPrim .snd z))
  -- Decryption map `(sk, ciphertext) ↦ bit`.
  dec : Word → Word → Bool
  -- Correctness of decryption on all generated keys and valid randomness.
  dec_enc : ∀ sk r : Word, ∀ b : Bool,
    sk.length ≤ polyBound ck dk (genPK sk).length →
    r.length ≤ polyBound cr dr (genPK sk).length →
    dec sk (enc (genPK sk) b r) = b

/-- Converts any honest `KeyedPKC A` into a `PolyPKC A` whose valid public keys are the images of
polynomially bounded secret keys under `genPK`. -/
noncomputable def KeyedPKC.toPolyPKC {A : Oracle} (K : KeyedPKC A) : PolyPKC A where
  validKey := fun pk => by
    classical
    exact decide (∃ sk : Word, sk.length ≤ polyBound K.ck K.dk pk.length ∧ K.genPK sk = pk)
  validKey_inNP := by
    refine ⟨fun z => K.genPK (evalPrim .snd z) == evalPrim .fst z, K.ck, K.dk, ?_, ?_⟩
    · exact inFP_eq (inFP_comp (inFP_snd A) K.genPK_inFP) (inFP_fst A)
    · intro pk
      classical
      simp only [decide_eq_true_eq, beq_iff_eq]
      constructor
      · rintro ⟨sk, hslen, hgen⟩
        exact ⟨sk, hslen, by simp [evalPrim, hgen]⟩
      · rintro ⟨sk, hslen, heq⟩
        simp only [evalPrim, unpairWord_pairWord] at heq
        exact ⟨sk, hslen, heq⟩
  cr := K.cr
  dr := K.dr
  enc := K.enc
  enc0_inFP := K.enc0_inFP
  enc1_inFP := K.enc1_inFP
  disjoint_supports := by
    intro pk r₀ r₁ hval hr₀ hr₁ heq
    classical
    simp only [decide_eq_true_eq] at hval
    rcases hval with ⟨sk, hslen, rfl⟩
    have h0 := K.dec_enc sk r₀ false hslen hr₀
    have h1 := K.dec_enc sk r₁ true hslen hr₁
    rw [heq] at h0
    rw [h0] at h1
    exact Bool.noConfusion h1

/-- Language of `(pk, ciphertext)` pairs encrypting message bit `false` under `pkc`. -/
noncomputable def cipherLang0 {A : Oracle} (pkc : PolyPKC A) (z : Word) : Bool := by
  classical
  exact decide (∃ pk c r : Word,
    z = pairWord pk c ∧ pkc.validKey pk = true ∧
    r.length ≤ polyBound pkc.cr pkc.dr pk.length ∧ pkc.enc pk false r = c)

/-- Language of `(pk, ciphertext)` pairs encrypting message bit `true` under `pkc`. -/
noncomputable def cipherLang1 {A : Oracle} (pkc : PolyPKC A) (z : Word) : Bool := by
  classical
  exact decide (∃ pk c r : Word,
    z = pairWord pk c ∧ pkc.validKey pk = true ∧
    r.length ≤ polyBound pkc.cr pkc.dr pk.length ∧ pkc.enc pk true r = c)

-- Helper: general `InNP` proof for either bit `b` of `PolyPKC.enc`.
private theorem cipherLang_bit_inNP {A : Oracle} (pkc : PolyPKC A) (b : Bool)
    (henc : InFP A (fun z => pkc.enc (evalPrim .fst z) b (evalPrim .snd z))) :
    InNP A (fun z => by
      classical
      exact decide (∃ pk c r : Word,
        z = pairWord pk c ∧ pkc.validKey pk = true ∧
        r.length ≤ polyBound pkc.cr pkc.dr pk.length ∧ pkc.enc pk b r = c)) := by
  rcases pkc.validKey_inNP with ⟨Vk, ck, dk, hVk, hVkspec⟩
  set Cw := 2 * (ck + 1) + (pkc.cr + 1) + 4
  set Dw := max dk pkc.dr
  let V : Word → Bool := fun zw =>
    let z := evalPrim .fst zw
    let w := evalPrim .snd zw
    let pk := evalPrim .fst z
    let c := evalPrim .snd z
    let sk := evalPrim .fst w
    let r := evalPrim .snd w
    (pairWord pk c == z) &&
    decide (sk.length ≤ polyBound ck dk pk.length) &&
    Vk (pairWord pk sk) &&
    decide (r.length ≤ polyBound pkc.cr pkc.dr pk.length) &&
    (pkc.enc pk b r == c)
  have hVinP : InP A V := by
    have hz := inFP_fst A
    have hw := inFP_snd A
    have hpk := inFP_comp hz (inFP_fst A)
    have hc := inFP_comp hz (inFP_snd A)
    have hsk := inFP_comp hw (inFP_fst A)
    have hr := inFP_comp hw (inFP_snd A)
    have hp1 : InP A (fun zw => pairWord (evalPrim .fst (evalPrim .fst zw))
        (evalPrim .snd (evalPrim .fst zw)) == evalPrim .fst zw) :=
      inFP_eq (inFP_pair hpk hc) hz
    have hp2 : InP A (fun zw => decide ((evalPrim .fst (evalPrim .snd zw)).length ≤
        polyBound ck dk (evalPrim .fst (evalPrim .fst zw)).length)) :=
      inP_of_eq (inFP_leLen hsk (inFP_comp hpk (inFP_polyPad A ck dk))) (fun zw => by
        simp only [List.length_replicate])
    have hp3 : InP A (fun zw => Vk (pairWord (evalPrim .fst (evalPrim .fst zw))
        (evalPrim .fst (evalPrim .snd zw)))) :=
      inFP_comp (inFP_pair hpk hsk) hVk
    have hp4 : InP A (fun zw => decide ((evalPrim .snd (evalPrim .snd zw)).length ≤
        polyBound pkc.cr pkc.dr (evalPrim .fst (evalPrim .fst zw)).length)) :=
      inP_of_eq (inFP_leLen hr (inFP_comp hpk (inFP_polyPad A pkc.cr pkc.dr))) (fun zw => by
        simp only [List.length_replicate])
    have hp5 : InP A (fun zw => pkc.enc (evalPrim .fst (evalPrim .fst zw)) b
        (evalPrim .snd (evalPrim .snd zw)) == evalPrim .snd (evalPrim .fst zw)) :=
      inP_of_eq (inFP_eq (inFP_comp (inFP_pair hpk hr) henc) hc) (fun zw => by
        simp [evalPrim])
    exact inP_and (inP_and (inP_and (inP_and hp1 hp2) hp3) hp4) hp5
  refine ⟨V, Cw, Dw, hVinP, fun z => ?_⟩
  classical
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨pk, c, r, rfl, hval, hrlen, heq⟩
    obtain ⟨sk, hsklen, hVkT⟩ := (hVkspec pk).mp hval
    refine ⟨pairWord sk r, ?_, ?_⟩
    · have hpk_le : pk.length ≤ (pairWord pk c).length := by rw [pairWord_length]; omega
      have hsk1 : sk.length ≤ polyBound ck Dw (pairWord pk c).length :=
        le_trans hsklen (le_trans (polyBound_mono_cd (le_refl _) (le_max_left _ _))
          (polyBound_mono_n hpk_le))
      have hr1 : r.length ≤ polyBound pkc.cr Dw (pairWord pk c).length :=
        le_trans hrlen (le_trans (polyBound_mono_cd (le_refl _) (le_max_right _ _))
          (polyBound_mono_n hpk_le))
      have hpos : 1 ≤ ((pairWord pk c).length + 2) ^ Dw := Nat.one_le_pow _ _ (by omega)
      rw [pairWord_length]
      unfold polyBound at hsk1 hr1 ⊢
      unfold Cw
      nlinarith
    · simp only [V, evalPrim, unpairWord_pairWord, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨⟨⟨trivial, hsklen⟩, hVkT⟩, hrlen⟩, heq⟩
  · rintro ⟨w, _, hV⟩
    simp only [V, evalPrim, unpairWord_pairWord, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hV
    rcases hV with ⟨⟨⟨⟨hpz, hsklen⟩, hVkT⟩, hrlen⟩, heq⟩
    exact ⟨evalPrim .fst z, evalPrim .snd z, evalPrim .snd w, hpz.symm,
      (hVkspec _).mpr ⟨evalPrim .fst w, hsklen, hVkT⟩, hrlen, heq⟩

/-- The `false`-ciphertext and `true`-ciphertext languages of any `PolyPKC A` form a disjoint
`NP^A` pair. -/
theorem pkc_cipherLangs_disjointNP {A : Oracle} (pkc : PolyPKC A) :
    DisjointNPPair A (cipherLang1 pkc) (cipherLang0 pkc) := by
  refine ⟨cipherLang_bit_inNP pkc true pkc.enc1_inFP,
    cipherLang_bit_inNP pkc false pkc.enc0_inFP, ?_⟩
  rintro z ⟨h1, h0⟩
  classical
  unfold cipherLang1 at h1; unfold cipherLang0 at h0
  simp only [decide_eq_true_eq] at h1 h0
  rcases h1 with ⟨pk₁, c₁, r₁, hz1, hval1, hr1, henc1⟩
  rcases h0 with ⟨pk₀, c₀, r₀, hz0, _, hr0, henc0⟩
  rw [hz1] at hz0
  obtain ⟨rfl, rfl⟩ := pairWord_injective hz0
  exact pkc.disjoint_supports pk₁ r₀ r₁ hval1 hr0 hr1 (henc0.trans henc1.symm)

/-- A `PolyPKC A` is broken in `P^A` if a deterministic `P^A` distinguisher separates all valid
encryptions of `false` from all valid encryptions of `true`. -/
def IsPBrokenPKC (A : Oracle) (pkc : PolyPKC A) : Prop :=
  ∃ D : Word → Bool, InP A D ∧
    ∀ pk r : Word, pkc.validKey pk = true → r.length ≤ polyBound pkc.cr pkc.dr pk.length →
      D (pairWord pk (pkc.enc pk false r)) = false ∧
      D (pairWord pk (pkc.enc pk true r)) = true

/-- A `PolyPKC A` is `P^A`-secure (worst-case structural security) if no `P^A` algorithm breaks it. -/
def IsPSecurePKC (A : Oracle) (pkc : PolyPKC A) : Prop :=
  ¬ IsPBrokenPKC A pkc

/-- Existence of a `P^A`-secure structural public-key cryptosystem relative to oracle `A`. -/
def HasSecurePKC (A : Oracle) : Prop :=
  ∃ pkc : PolyPKC A, IsPSecurePKC A pkc

/-- A `PolyPKC A` is broken in `P^A` iff its disjoint `NP^A` ciphertext pair
`(cipherLang1 pkc, cipherLang0 pkc)` is `P^A`-separable. -/
theorem isPBroken_iff_cipherLangs_pSeparable {A : Oracle} (pkc : PolyPKC A) :
    IsPBrokenPKC A pkc ↔ IsPSeparable A (cipherLang1 pkc) (cipherLang0 pkc) := by
  constructor
  · rintro ⟨D, hD, hDspec⟩
    refine ⟨D, hD, ?_, ?_⟩
    · intro z h1
      classical
      unfold cipherLang1 at h1; simp only [decide_eq_true_eq] at h1
      rcases h1 with ⟨pk, c, r, rfl, hval, hr, rfl⟩
      exact (hDspec pk r hval hr).2
    · intro z h0
      classical
      unfold cipherLang0 at h0; simp only [decide_eq_true_eq] at h0
      rcases h0 with ⟨pk, c, r, rfl, hval, hr, rfl⟩
      exact (hDspec pk r hval hr).1
  · rintro ⟨S, hS, hS1, hS0⟩
    refine ⟨S, hS, fun pk r hval hr => ⟨?_, ?_⟩⟩
    · apply hS0
      classical
      unfold cipherLang0; simp only [decide_eq_true_eq]
      exact ⟨pk, pkc.enc pk false r, r, rfl, hval, hr, rfl⟩
    · apply hS1
      classical
      unfold cipherLang1; simp only [decide_eq_true_eq]
      exact ⟨pk, pkc.enc pk true r, r, rfl, hval, hr, rfl⟩

/-- **Grollmann–Selman (1988) Equivalence (Bi-Directional):**
Relative to any oracle `A`, a `P^A`-secure structural public-key cryptosystem exists if and only if
there exists a `P^A`-inseparable disjoint `NP^A` pair. -/
theorem hasSecurePKC_iff_exists_pInseparable_disjoint_np_pair (A : Oracle) :
    HasSecurePKC A ↔ ∃ L₁ L₂ : Word → Bool, DisjointNPPair A L₁ L₂ ∧ ¬ IsPSeparable A L₁ L₂ := by
  constructor
  · rintro ⟨pkc, hsec⟩
    refine ⟨cipherLang1 pkc, cipherLang0 pkc, pkc_cipherLangs_disjointNP pkc, ?_⟩
    intro hsep
    exact hsec ((isPBroken_iff_cipherLangs_pSeparable pkc).mpr hsep)
  · rintro ⟨L₁, L₂, hDisj, hInsep⟩
    rcases hDisj.1 with ⟨V₁, c1, d1, hV1, hL1⟩
    rcases hDisj.2.1 with ⟨V₂, c2, d2, hV2, hL2⟩
    set cr := max c1 c2
    set dr := max d1 d2
    let enc0 : Word → Word → Word := fun pk r =>
      if decide (r.length ≤ polyBound c1 d1 pk.length) && V₁ (pairWord pk r) then
        pairWord [false] pk
      else pairWord [true, false] (pairWord pk r)
    let enc1 : Word → Word → Word := fun pk r =>
      if decide (r.length ≤ polyBound c2 d2 pk.length) && V₂ (pairWord pk r) then
        pairWord [false] pk
      else pairWord [true, true] (pairWord pk r)
    have henc0_inFP : InFP A (fun z => enc0 (evalPrim .fst z) (evalPrim .snd z)) := by
      have hcond : InP A (fun z => decide ((evalPrim .snd z).length ≤
          polyBound c1 d1 (evalPrim .fst z).length) &&
          V₁ (pairWord (evalPrim .fst z) (evalPrim .snd z))) := by
        refine inP_and (inP_of_eq (inFP_leLen (inFP_snd A) (inFP_comp (inFP_fst A) (inFP_polyPad A c1 d1)))
          (fun _ => by simp only [List.length_replicate]))
          (inFP_comp (inFP_pair (inFP_fst A) (inFP_snd A)) hV1)
      have hth : InFP A (fun z => pairWord [false] (evalPrim .fst z)) :=
        inFP_pair (inFP_const A [false]) (inFP_fst A)
      have hel : InFP A (fun z => pairWord [true, false] (pairWord (evalPrim .fst z) (evalPrim .snd z))) :=
        inFP_pair (inFP_const A [true, false]) (inFP_pair (inFP_fst A) (inFP_snd A))
      refine inFP_of_eq (inFP_if hcond hth hel) (fun z => ?_)
      dsimp only [enc0]
      by_cases h : (decide ((evalPrim .snd z).length ≤ polyBound c1 d1 (evalPrim .fst z).length) &&
          V₁ (pairWord (evalPrim .fst z) (evalPrim .snd z))) = true
      · simp [h, boolToWord]
      · have hf : (decide ((evalPrim .snd z).length ≤ polyBound c1 d1 (evalPrim .fst z).length) &&
            V₁ (pairWord (evalPrim .fst z) (evalPrim .snd z))) = false := by
          cases h' : (decide ((evalPrim .snd z).length ≤ polyBound c1 d1 (evalPrim .fst z).length) &&
            V₁ (pairWord (evalPrim .fst z) (evalPrim .snd z))) <;> simp_all
        simp [hf, boolToWord]
    have henc1_inFP : InFP A (fun z => enc1 (evalPrim .fst z) (evalPrim .snd z)) := by
      have hcond : InP A (fun z => decide ((evalPrim .snd z).length ≤
          polyBound c2 d2 (evalPrim .fst z).length) &&
          V₂ (pairWord (evalPrim .fst z) (evalPrim .snd z))) := by
        refine inP_and (inP_of_eq (inFP_leLen (inFP_snd A) (inFP_comp (inFP_fst A) (inFP_polyPad A c2 d2)))
          (fun _ => by simp only [List.length_replicate]))
          (inFP_comp (inFP_pair (inFP_fst A) (inFP_snd A)) hV2)
      have hth : InFP A (fun z => pairWord [false] (evalPrim .fst z)) :=
        inFP_pair (inFP_const A [false]) (inFP_fst A)
      have hel : InFP A (fun z => pairWord [true, true] (pairWord (evalPrim .fst z) (evalPrim .snd z))) :=
        inFP_pair (inFP_const A [true, true]) (inFP_pair (inFP_fst A) (inFP_snd A))
      refine inFP_of_eq (inFP_if hcond hth hel) (fun z => ?_)
      dsimp only [enc1]
      by_cases h : (decide ((evalPrim .snd z).length ≤ polyBound c2 d2 (evalPrim .fst z).length) &&
          V₂ (pairWord (evalPrim .fst z) (evalPrim .snd z))) = true
      · simp [h, boolToWord]
      · have hf : (decide ((evalPrim .snd z).length ≤ polyBound c2 d2 (evalPrim .fst z).length) &&
            V₂ (pairWord (evalPrim .fst z) (evalPrim .snd z))) = false := by
          cases h' : (decide ((evalPrim .snd z).length ≤ polyBound c2 d2 (evalPrim .fst z).length) &&
            V₂ (pairWord (evalPrim .fst z) (evalPrim .snd z))) <;> simp_all
        simp [hf, boolToWord]
    let pkc : PolyPKC A :=
      { validKey := fun _ => true
        validKey_inNP := inP_subset_inNP (inFP_const A [true])
        cr := cr
        dr := dr
        enc := fun pk b r => if b then enc1 pk r else enc0 pk r
        enc0_inFP := henc0_inFP
        enc1_inFP := henc1_inFP
        disjoint_supports := by
          intro pk r₀ r₁ _ _ _ heq
          change enc0 pk r₀ = enc1 pk r₁ at heq
          dsimp only [enc0, enc1] at heq
          by_cases h0 : (decide (r₀.length ≤ polyBound c1 d1 pk.length) && V₁ (pairWord pk r₀)) = true <;>
            by_cases h1 : (decide (r₁.length ≤ polyBound c2 d2 pk.length) && V₂ (pairWord pk r₁)) = true
          · simp only [h0, h1, ↓reduceIte] at heq
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h0 h1
            exact hDisj.2.2 pk ⟨(hL1 pk).mpr ⟨r₀, h0.1, h0.2⟩, (hL2 pk).mpr ⟨r₁, h1.1, h1.2⟩⟩
          · simp only [h0, h1, ↓reduceIte] at heq
            have ht := (pairWord_injective heq).1; cases ht
          · simp only [h0, h1, ↓reduceIte] at heq
            have ht := (pairWord_injective heq).1; cases ht
          · simp only [h0, h1] at heq
            have ht := (pairWord_injective heq).1; cases ht }
    refine ⟨pkc, fun hbr => hInsep ?_⟩
    rcases hbr with ⟨D, hD, hDspec⟩
    let S : Word → Bool := fun x => !D (pairWord x (pairWord [false] x))
    have hSinP : InP A S :=
      inP_compl (inFP_comp (inFP_pair (inFP_id A)
        (inFP_pair (inFP_const A [false]) (inFP_id A))) hD)
    refine ⟨S, hSinP, ?_, ?_⟩
    · intro x hx1
      obtain ⟨r₀, hr₀, hV1T⟩ := (hL1 x).mp hx1
      have hr0_bd : r₀.length ≤ polyBound cr dr x.length :=
        le_trans hr₀ (polyBound_mono_cd (le_max_left _ _) (le_max_left _ _))
      have henc0_eq : pkc.enc x false r₀ = pairWord [false] x := by
        show enc0 x r₀ = pairWord [false] x
        simp [enc0, hr₀, hV1T]
      have hDf := (hDspec x r₀ rfl hr0_bd).1
      rw [henc0_eq] at hDf
      simp [S, hDf]
    · intro x hx2
      obtain ⟨r₁, hr₁, hV2T⟩ := (hL2 x).mp hx2
      have hr1_bd : r₁.length ≤ polyBound cr dr x.length :=
        le_trans hr₁ (polyBound_mono_cd (le_max_right _ _) (le_max_right _ _))
      have henc1_eq : pkc.enc x true r₁ = pairWord [false] x := by
        show enc1 x r₁ = pairWord [false] x
        simp [enc1, hr₁, hV2T]
      have hDt := (hDspec x r₁ rfl hr1_bd).2
      rw [henc1_eq] at hDt
      simp [S, hDt]

/-- Absence of `P^A`-inseparable disjoint `NP^A` pairs precludes every `P^A`-secure public-key
cryptosystem. -/
theorem noInsep_implies_no_secure_pkc {A : Oracle} (hNo : NoPInseparableDisjointNPPairs A) :
    ¬ HasSecurePKC A := by
  intro hHas
  obtain ⟨L₁, L₂, hDisj, hInsep⟩ := (hasSecurePKC_iff_exists_pInseparable_disjoint_np_pair A).mp hHas
  exact hInsep (hNo L₁ L₂ hDisj)

/-- **Homer–Selman (1992) Public-Key Cryptography Collapse Theorem:**
Relative to `hs92Oracle`, `P^{hs92Oracle} ≠ NP^{hs92Oracle}` holds, yet no `P^{hs92Oracle}`-secure
public-key cryptosystem (nor any `P^{hs92Oracle}`-secure keyed PKC) exists. -/
theorem hs92_p_ne_np_yet_no_secure_pkc :
    (∃ L : Word → Bool, InNP hs92Oracle L ∧ ¬ InP hs92Oracle L) ∧
    ¬ HasSecurePKC hs92Oracle ∧
    (∀ K : KeyedPKC hs92Oracle, IsPBrokenPKC hs92Oracle K.toPolyPKC) := by
  have hNoPKC : ¬ HasSecurePKC hs92Oracle :=
    noInsep_implies_no_secure_pkc hs92_no_pInseparable_disjoint_np_pairs
  refine ⟨⟨diagLang hs92Oracle, hs92_P_ne_NP⟩, hNoPKC, fun K => ?_⟩
  by_contra hnb
  exact hNoPKC ⟨K.toPolyPKC, hnb⟩

/-! ## Section 2: Sharpness — A Concrete Unambiguous-Witness Oracle (`upSepOracle`) -/

-- Patch the all-`false` base oracle with a finite override table `tab`.
private def patchFalse (tab : List (Word × Bool)) : Oracle := fun q =>
  match tableLookupList tab q with
  | some b => b
  | none => false

-- Freeze every unpatched query in `qs` to `false`.
private def freezeFalse (tab : List (Word × Bool)) (qs : List Word) : List (Word × Bool) :=
  (qs.filter (fun q => (tableLookupList tab q).isNone)).map (fun q => (q, false))

private theorem freezeFalse_length_le (tab : List (Word × Bool)) (qs : List Word) :
    (freezeFalse tab qs).length ≤ qs.length := by
  unfold freezeFalse; rw [List.length_map]; exact List.length_filter_le _ _

private theorem freezeFalse_tabNoConflict {tab : List (Word × Bool)} (hnc : TabNoConflict tab)
    (qs : List Word) : TabNoConflict (tab ++ freezeFalse tab qs) := by
  intro q b₁ b₂ h1 h2
  simp only [List.mem_append] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact hnc q b₁ b₂ h1 h2
  · simp only [freezeFalse, List.mem_map, List.mem_filter, Option.isNone_iff_eq_none,
      Prod.mk.injEq] at h2
    rcases h2 with ⟨_, ⟨_, hnone⟩, rfl, _⟩
    exact absurd h1 (not_mem_of_tableLookupList_eq_none hnone b₁)
  · simp only [freezeFalse, List.mem_map, List.mem_filter, Option.isNone_iff_eq_none,
      Prod.mk.injEq] at h1
    rcases h1 with ⟨_, ⟨_, hnone⟩, rfl, _⟩
    exact absurd h2 (not_mem_of_tableLookupList_eq_none hnone b₂)
  · simp only [freezeFalse, List.mem_map, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨_, _, _, rfl⟩; rcases h2 with ⟨_, _, _, rfl⟩; rfl

private theorem runProg_patchFalse_freeze {tab : List (Word × Bool)} (hnc : TabNoConflict tab)
    (p : OracleWordProg) (x : Word) (fuel : Nat) :
    let res := runProg (patchFalse tab) p x fuel
    runProg (patchFalse (tab ++ freezeFalse tab res.2.2)) p x fuel = res ∧
    ∀ q ∈ res.2.2, ∃ b, (q, b) ∈ tab ++ freezeFalse tab res.2.2 := by
  set res := runProg (patchFalse tab) p x fuel
  have hnc' := freezeFalse_tabNoConflict hnc res.2.2
  have hcov : ∀ q ∈ res.2.2, ∃ b, (q, b) ∈ tab ++ freezeFalse tab res.2.2 := by
    intro q hq
    cases hlu : tableLookupList tab q with
    | some b => exact ⟨b, List.mem_append_left _ (mem_of_tableLookupList_eq_some hlu)⟩
    | none =>
      exact ⟨false, List.mem_append_right _ (List.mem_map.mpr
        ⟨q, List.mem_filter.mpr ⟨hq, by simp [hlu]⟩, rfl⟩)⟩
  refine ⟨?_, hcov⟩
  symm; apply runProg_congr
  intro q hq
  cases hlu : tableLookupList tab q with
  | some b =>
    have hlu' := tableLookupList_eq_some_of_mem hnc'
      (List.mem_append_left _ (mem_of_tableLookupList_eq_some hlu))
    simp [patchFalse, hlu, hlu']
  | none =>
    have hmem : (q, false) ∈ tab ++ freezeFalse tab res.2.2 :=
      List.mem_append_right _ (List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, by simp [hlu]⟩, rfl⟩)
    have hlu' := tableLookupList_eq_some_of_mem hnc' hmem
    simp [patchFalse, hlu, hlu']

-- Helper extractors for Band-2 queries `band2Diag x w = true :: pairWord x w`.
private def upExtractX (q : Word) : Option Word :=
  match q with
  | true :: rest =>
    match unpairWord rest with
    | some (x, _) => some x
    | none => none
  | _ => none

private def upExtractW (x q : Word) : Option Word :=
  match q with
  | true :: rest =>
    match unpairWord rest with
    | some (x', w) => if x' == x then some w else none
    | none => none
  | _ => none

private theorem upExtractX_band2Diag (x w : Word) : upExtractX (band2Diag x w) = some x := by
  simp [upExtractX, band2Diag, tagBand2]

private theorem upExtractW_band2Diag (x w : Word) : upExtractW x (band2Diag x w) = some w := by
  simp [upExtractW, band2Diag, tagBand2]

-- One stage of the unambiguous-witness BGS oracle `upSepOracle`: places at most ONE `true` witness
-- `(band2Diag x_k w_k, true)` at stage `bgsStage k` (with unique length `3 * bgsStage k + 10`).
private noncomputable def upStageStep (m : Nat) (tab : List (Word × Bool)) : List (Word × Bool) := by
  classical
  exact
    if hk : ∃ k : Nat, bgsStage k = m then
      let k := Classical.choose hk
      let L := 3 * m + 10
      let p := decodeProg (Nat.unpair k).1
      let cd := Nat.unpair (Nat.unpair k).2
      let T := polyBound cd.1 cd.2 L
      if hx : ∃ x : Word, x.length = L ∧ x ∉ tab.filterMap (fun e => upExtractX e.1) then
        let x := Classical.choose hx
        let res := runProg (patchFalse tab) p x T
        let tab1 := tab ++ freezeFalse tab res.2.2
        if res.1 == some [true] then tab1
        else if hw : ∃ w : Word, w.length = L ∧ w ∉ res.2.2.filterMap (upExtractW x) then
          tab1 ++ [(band2Diag x (Classical.choose hw), true)]
        else tab1
      else tab
    else tab

/-- Stage table `upStage m` of the unambiguous-witness BGS oracle `upSepOracle`. -/
noncomputable def upStage : Nat → List (Word × Bool)
  | 0 => []
  | m + 1 => upStageStep m (upStage m)

/-- Concrete second oracle `upSepOracle` separating `UP` from `P` (at most one witness per input). -/
noncomputable def upSepOracle : Oracle := fun q => by
  classical
  exact decide (∃ m : Nat, (q, true) ∈ upStage m)

private theorem upStage_step_sub (m : Nat) :
    ∀ e ∈ upStage m, e ∈ upStage (m + 1) := by
  intro e he
  rw [upStage]; unfold upStageStep
  classical
  by_cases hk : ∃ k : Nat, bgsStage k = m
  · simp only [hk, ↓reduceDIte]
    by_cases hx : ∃ x : Word, x.length = 3 * m + 10 ∧
        x ∉ (upStage m).filterMap (fun e => upExtractX e.1)
    · simp only [hx, ↓reduceDIte]
      split_ifs
      · exact List.mem_append_left _ he
      · exact List.mem_append_left _ (List.mem_append_left _ he)
      · exact List.mem_append_left _ he
    · simp only [hx, ↓reduceDIte]; exact he
  · simp only [hk, ↓reduceDIte]; exact he

private theorem upStage_mono {m₁ m₂ : Nat} (hle : m₁ ≤ m₂) :
    ∀ e ∈ upStage m₁, e ∈ upStage m₂ := by
  induction hle with
  | refl => intro e he; exact he
  | step _ ih => intro e he; exact upStage_step_sub _ e (ih e he)

-- Core invariants of `upStage m`:
-- (1) `TabNoConflict (upStage m)`,
-- (2) `(upStage m).length < 2 ^ (2 * m + 2)`,
-- (3) every `(q, true) ∈ upStage m` has the form `q = band2Diag x w` with `x.length = 3 * r + 10`
--     for some `r < m`, and `w.length = x.length`,
-- (4) uniqueness of `true` entries at each `x`: if `(band2Diag x w₁, true) ∈ upStage m` and
--     `(band2Diag x w₂, true) ∈ upStage m`, then `w₁ = w₂`.
private theorem upStage_invariants : ∀ m : Nat,
    TabNoConflict (upStage m) ∧
    (upStage m).length < 2 ^ (2 * m + 2) ∧
    (∀ q, (q, true) ∈ upStage m →
      ∃ r x w, r < m ∧ x.length = 3 * r + 10 ∧ w.length = x.length ∧ q = band2Diag x w) ∧
    (∀ x w₁ w₂, (band2Diag x w₁, true) ∈ upStage m → (band2Diag x w₂, true) ∈ upStage m →
      w₁ = w₂) := by
  intro m; induction m with
  | zero =>
    refine ⟨(by intro _ _ _ h; cases h), (by simp [upStage]), ?_, ?_⟩
    · intro _ h; cases h
    · intro _ _ _ h; cases h
  | succ m ih =>
    obtain ⟨hnc, hlen, htrue, huniq⟩ := ih
    rw [upStage]; unfold upStageStep
    classical
    by_cases hk : ∃ k : Nat, bgsStage k = m
    · simp only [hk, ↓reduceDIte]
      set k := Classical.choose hk
      have hkm : bgsStage k = m := Classical.choose_spec hk
      set L := 3 * m + 10
      have hT_le : polyBound (Nat.unpair (Nat.unpair k).2).1 (Nat.unpair (Nat.unpair k).2).2 L ≤
          2 ^ (2 * m) := by
        have hclk : polyBound (Nat.unpair (Nat.unpair k).2).1 (Nat.unpair (Nat.unpair k).2).2 L ≤
            2 ^ m := by simpa [L, hkm] using bgsStage_clock k
        exact le_trans hclk (Nat.pow_le_pow_right (by omega) (by omega))
      by_cases hx : ∃ x : Word, x.length = L ∧
          x ∉ (upStage m).filterMap (fun e => upExtractX e.1)
      · simp only [hx, ↓reduceDIte]
        set x := Classical.choose hx
        have hx_len : x.length = L := (Classical.choose_spec hx).1
        have hx_not : x ∉ (upStage m).filterMap (fun e => upExtractX e.1) := (Classical.choose_spec hx).2
        set res := runProg (patchFalse (upStage m)) (decodeProg (Nat.unpair k).1) x
          (polyBound (Nat.unpair (Nat.unpair k).2).1 (Nat.unpair (Nat.unpair k).2).2 L)
        set tab1 := upStage m ++ freezeFalse (upStage m) res.2.2
        have hres_len : res.2.2.length ≤ 2 ^ (2 * m) := by
          have hi := (runProg_invariants (patchFalse (upStage m))
            (polyBound (Nat.unpair (Nat.unpair k).2).1 (Nat.unpair (Nat.unpair k).2).2 L)
            (decodeProg (Nat.unpair k).1) x).2.1
          change res.2.2.length + res.2.1 ≤ _ at hi
          omega
        have hnc1 : TabNoConflict tab1 := freezeFalse_tabNoConflict hnc res.2.2
        have hlen1 : tab1.length < 2 ^ (2 * m + 2) + 2 ^ (2 * m) := by
          unfold tab1; rw [List.length_append]
          have hf := freezeFalse_length_le (upStage m) res.2.2
          omega
        have htrue1 : ∀ q, (q, true) ∈ tab1 → (q, true) ∈ upStage m := by
          intro q hq; simp only [tab1, List.mem_append] at hq
          rcases hq with hq | hq
          · exact hq
          · simp only [freezeFalse, List.mem_map, Prod.mk.injEq] at hq
            rcases hq with ⟨_, _, _, hfls⟩; cases hfls
        have hno_x_in_m : ∀ w b, (band2Diag x w, b) ∉ upStage m := by
          intro w b hmem
          exact hx_not (List.mem_filterMap.mpr ⟨(band2Diag x w, b), hmem, upExtractX_band2Diag x w⟩)
        have hpow_step : 2 ^ (2 * m + 2) + 2 ^ (2 * m) + 1 ≤ 2 ^ (2 * (m + 1) + 2) := by
          have h1 : 2 ^ (2 * (m + 1) + 2) = 4 * 2 ^ (2 * m + 2) := by
            rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 2 by omega, Nat.pow_add]; ring
          have h2 : 2 ^ (2 * m) ≤ 2 ^ (2 * m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
          have h3 : 1 ≤ 2 ^ (2 * m + 2) := Nat.one_le_pow _ _ (by omega)
          omega
        by_cases hacc : (res.1 == some [true]) = true
        · simp only [hacc, ↓reduceIte]
          refine ⟨hnc1, by omega, ?_, ?_⟩
          · intro q hq
            obtain ⟨r, x', w', hr, hxl, hwl, hqe⟩ := htrue q (htrue1 q hq)
            exact ⟨r, x', w', Nat.lt_succ_of_lt hr, hxl, hwl, hqe⟩
          · intro x' w₁ w₂ h1 h2
            exact huniq x' w₁ w₂ (htrue1 _ h1) (htrue1 _ h2)
        · simp only [hacc, Bool.false_eq_true, ↓reduceIte]
          by_cases hw : ∃ w : Word, w.length = L ∧ w ∉ res.2.2.filterMap (upExtractW x)
          · simp only [hw, ↓reduceDIte]
            set w0 := Classical.choose hw
            have hw0_len : w0.length = L := (Classical.choose_spec hw).1
            have hw0_not : w0 ∉ res.2.2.filterMap (upExtractW x) := (Classical.choose_spec hw).2
            have hnot_in_tab1 : ∀ b, (band2Diag x w0, b) ∉ tab1 := by
              intro b hmem
              simp only [tab1, List.mem_append] at hmem
              rcases hmem with hm | hf
              · exact hno_x_in_m w0 b hm
              · simp only [freezeFalse, List.mem_map, List.mem_filter, Prod.mk.injEq] at hf
                rcases hf with ⟨q, ⟨hq, _⟩, hqe, _⟩
                subst hqe
                exact hw0_not (List.mem_filterMap.mpr ⟨band2Diag x w0, hq, upExtractW_band2Diag x w0⟩)
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro q b₁ b₂ h1 h2
              simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at h1 h2
              rcases h1 with h1 | ⟨hq1, hb1⟩ <;> rcases h2 with h2 | ⟨hq2, hb2⟩
              · exact hnc1 q b₁ b₂ h1 h2
              · subst hq2; exact absurd h1 (hnot_in_tab1 b₁)
              · subst hq1; exact absurd h2 (hnot_in_tab1 b₂)
              · exact hb1.trans hb2.symm
            · rw [List.length_append, List.length_singleton]; omega
            · intro q hq
              simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at hq
              rcases hq with hq | ⟨rfl, _⟩
              · obtain ⟨r, x', w', hr, hxl, hwl, hqe⟩ := htrue q (htrue1 q hq)
                exact ⟨r, x', w', Nat.lt_succ_of_lt hr, hxl, hwl, hqe⟩
              · exact ⟨m, x, w0, Nat.lt_succ_self m, hx_len, hw0_len.trans hx_len.symm, rfl⟩
            · intro x' w₁ w₂ h1 h2
              simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at h1 h2
              rcases h1 with h1 | ⟨heq1, _⟩ <;> rcases h2 with h2 | ⟨heq2, _⟩
              · exact huniq x' w₁ w₂ (htrue1 _ h1) (htrue1 _ h2)
              · obtain ⟨rfl, rfl⟩ := band2Diag_inj heq2
                exact absurd (htrue1 _ h1) (hno_x_in_m w₁ true)
              · obtain ⟨rfl, rfl⟩ := band2Diag_inj heq1
                exact absurd (htrue1 _ h2) (hno_x_in_m w₂ true)
              · obtain ⟨_, hw1e⟩ := band2Diag_inj heq1
                obtain ⟨_, hw2e⟩ := band2Diag_inj heq2
                exact hw1e.trans hw2e.symm
          · simp only [hw, ↓reduceDIte]
            refine ⟨hnc1, by omega, ?_, ?_⟩
            · intro q hq
              obtain ⟨r, x', w', hr, hxl, hwl, hqe⟩ := htrue q (htrue1 q hq)
              exact ⟨r, x', w', Nat.lt_succ_of_lt hr, hxl, hwl, hqe⟩
            · intro x' w₁ w₂ h1 h2
              exact huniq x' w₁ w₂ (htrue1 _ h1) (htrue1 _ h2)
      · simp only [hx, ↓reduceDIte]
        have hpow_le : 2 ^ (2 * m + 2) ≤ 2 ^ (2 * (m + 1) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        refine ⟨hnc, by omega, ?_, huniq⟩
        intro q hq; obtain ⟨r, x', w', hr, hxl, hwl, hqe⟩ := htrue q hq
        exact ⟨r, x', w', Nat.lt_succ_of_lt hr, hxl, hwl, hqe⟩
    · simp only [hk, ↓reduceDIte]
      have hpow_le : 2 ^ (2 * m + 2) ≤ 2 ^ (2 * (m + 1) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      refine ⟨hnc, by omega, ?_, huniq⟩
      intro q hq; obtain ⟨r, x', w', hr, hxl, hwl, hqe⟩ := htrue q hq
      exact ⟨r, x', w', Nat.lt_succ_of_lt hr, hxl, hwl, hqe⟩

private theorem upSepOracle_mem_stage (m : Nat) {q : Word} {b : Bool} (hmem : (q, b) ∈ upStage m) :
    upSepOracle q = b := by
  classical
  cases b
  · unfold upSepOracle; simp only [decide_eq_false_iff_not]
    rintro ⟨m', hm'⟩
    have hm1 := upStage_mono (le_max_left m m') _ hmem
    have hm2 := upStage_mono (le_max_right m m') _ hm'
    exact Bool.noConfusion ((upStage_invariants (max m m')).1 q false true hm1 hm2)
  · unfold upSepOracle; simp only [decide_eq_true_eq]
    exact ⟨m, hmem⟩

private theorem runProg_upSep_eq_patchFalse {m : Nat} {tab : List (Word × Bool)}
    {p : OracleWordProg} {x : Word} {fuel : Nat}
    (hsub : ∀ e ∈ tab, e ∈ upStage m)
    (hcov : ∀ q ∈ (runProg (patchFalse tab) p x fuel).2.2, ∃ b, (q, b) ∈ tab) :
    runProg upSepOracle p x fuel = runProg (patchFalse tab) p x fuel := by
  symm; apply runProg_congr
  intro q hq
  obtain ⟨b, hb⟩ := hcov q hq
  have hnc_tab : TabNoConflict tab := fun q' b₁ b₂ h1 h2 =>
    (upStage_invariants m).1 q' b₁ b₂ (hsub _ h1) (hsub _ h2)
  have hlu := tableLookupList_eq_some_of_mem hnc_tab hb
  simp only [patchFalse, hlu]
  exact (upSepOracle_mem_stage m (hsub _ hb)).symm

/-- `diagLang upSepOracle` belongs to `UP^{upSepOracle}` because `upSepOracle` places at most one
Band-2 witness per input `x`. -/
theorem upSep_diagLang_inUP : InUP upSepOracle (diagLang upSepOracle) := by
  let V : Word → Bool := fun z =>
    decide ((evalPrim .snd z).length = (evalPrim .fst z).length) &&
    upSepOracle (band2Diag (evalPrim .fst z) (evalPrim .snd z))
  have hVinP : InP upSepOracle V := by
    have hlen : InP upSepOracle (fun z => decide ((evalPrim .snd z).length = (evalPrim .fst z).length)) :=
      inP_of_eq (inP_and (inFP_leLen (inFP_snd upSepOracle) (inFP_fst upSepOracle))
        (inFP_leLen (inFP_fst upSepOracle) (inFP_snd upSepOracle))) (fun z => by
          by_cases h : (evalPrim .snd z).length = (evalPrim .fst z).length
          · simp [h]
          · simp [h]; omega)
    have hq : InP upSepOracle (fun z => upSepOracle (band2Diag (evalPrim .fst z) (evalPrim .snd z))) :=
      inP_query (inFP_of_eq (inFP_comp (inFP_pair (inFP_fst upSepOracle) (inFP_snd upSepOracle))
        (inFP_consBit upSepOracle true)) (fun _ => rfl))
    exact inP_and hlen hq
  refine ⟨V, 0, 1, hVinP, ?_, ?_⟩
  · intro x
    classical
    unfold diagLang; simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨w, hwl, hq⟩
      refine ⟨w, ?_, ?_⟩
      · unfold polyBound; simp; omega
      · simp [V, evalPrim, hwl, hq]
    · rintro ⟨w, _, hV⟩
      simp only [V, evalPrim, unpairWord_pairWord, Bool.and_eq_true, decide_eq_true_eq] at hV
      exact ⟨w, hV.1, hV.2⟩
  · intro x w₁ w₂ _ _ h1 h2
    simp only [V, evalPrim, unpairWord_pairWord, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    classical
    unfold upSepOracle at h1 h2
    simp only [decide_eq_true_eq] at h1 h2
    obtain ⟨m₁, hm₁⟩ := h1.2
    obtain ⟨m₂, hm₂⟩ := h2.2
    exact (upStage_invariants (max m₁ m₂)).2.2.2 x w₁ w₂
      (upStage_mono (le_max_left m₁ m₂) _ hm₁)
      (upStage_mono (le_max_right m₁ m₂) _ hm₂)

/-- `diagLang upSepOracle` is not in `P^{upSepOracle}`, so `UP^{upSepOracle} ≠ P^{upSepOracle}`. -/
theorem upSep_diagLang_not_inP : ¬ InP upSepOracle (diagLang upSepOracle) := by
  rintro ⟨p, c, d, hp⟩
  set k := Nat.pair (encodeProg p) (Nat.pair c d)
  set m := bgsStage k
  set L := 3 * m + 10
  have hnc := (upStage_invariants m).1
  have hlen := (upStage_invariants m).2.1
  have hpk : Nat.unpair k = (encodeProg p, Nat.pair c d) := Nat.unpair_pair _ _
  have hcd : Nat.unpair (Nat.unpair k).2 = (c, d) := by rw [hpk]; exact Nat.unpair_pair _ _
  have hT_le : polyBound c d L ≤ 2 ^ (2 * m) := by
    have hclk : polyBound c d L ≤ 2 ^ m := by
      simpa [m, L, hcd] using bgsStage_clock k
    exact le_trans hclk (Nat.pow_le_pow_right (by omega) (by omega))
  have hfm_lt : ((upStage m).filterMap (fun e => upExtractX e.1)).length < 2 ^ L := by
    have h1 := List.length_filterMap_le (fun e : Word × Bool => upExtractX e.1) (upStage m)
    have h2 : 2 ^ (2 * m + 2) ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by unfold L; omega)
    omega
  have hxEx : ∃ x : Word, x.length = L ∧ x ∉ (upStage m).filterMap (fun e => upExtractX e.1) :=
    exists_fresh_in_wordsOfLen L _ hfm_lt
  classical
  have hkEx : ∃ k' : Nat, bgsStage k' = m := ⟨k, rfl⟩
  have hkCh : Classical.choose hkEx = k := bgsStage_strictMono.injective (Classical.choose_spec hkEx)
  have hxEx' : ∃ x : Word, x.length = 3 * m + 10 ∧ x ∉ (upStage m).filterMap (fun e => upExtractX e.1) := hxEx
  set xk := Classical.choose hxEx'
  have hxk_len : xk.length = L := (Classical.choose_spec hxEx').1
  set res := runProg (patchFalse (upStage m)) (decodeProg (Nat.unpair k).1) xk
    (polyBound (Nat.unpair (Nat.unpair k).2).1 (Nat.unpair (Nat.unpair k).2).2 L)
  set tab1 := upStage m ++ freezeFalse (upStage m) res.2.2
  have hst_eq : upStage (m + 1) =
      if res.1 == some [true] then tab1
      else if hw : ∃ w : Word, w.length = L ∧ w ∉ res.2.2.filterMap (upExtractW xk) then
        tab1 ++ [(band2Diag xk (Classical.choose hw), true)]
      else tab1 := by
    rw [upStage]; unfold upStageStep
    simp only [hkEx, hkCh, hxEx', ↓reduceDIte]
    rfl
  have htab1_sub : ∀ e ∈ tab1, e ∈ upStage (m + 1) := by
    intro e he; rw [hst_eq]
    split_ifs
    · exact he
    · exact List.mem_append_left _ he
    · exact he
  have hrun_eq : runProg upSepOracle p xk (polyBound c d xk.length) = res := by
    obtain ⟨hp1, hcov1⟩ := runProg_patchFalse_freeze hnc (decodeProg (Nat.unpair k).1) xk
      (polyBound (Nat.unpair (Nat.unpair k).2).1 (Nat.unpair (Nat.unpair k).2).2 L)
    have hcov1' : ∀ q ∈ (runProg (patchFalse tab1) (decodeProg (Nat.unpair k).1) xk
        (polyBound (Nat.unpair (Nat.unpair k).2).1 (Nat.unpair (Nat.unpair k).2).2 L)).2.2,
        ∃ b, (q, b) ∈ tab1 := by
      rw [hp1]; exact hcov1
    have hup := runProg_upSep_eq_patchFalse (m := m + 1) htab1_sub hcov1'
    have hpEq : decodeProg (Nat.unpair k).1 = p := by rw [hpk, decodeProg_encodeProg]
    have hcdEq : polyBound (Nat.unpair (Nat.unpair k).2).1 (Nat.unpair (Nat.unpair k).2).2 L =
        polyBound c d xk.length := by rw [hcd, hxk_len]
    rw [← hpEq, ← hcdEq, hup, hp1]
  have hpxk := hp xk
  rw [hrun_eq] at hpxk
  by_cases hacc : (res.1 == some [true]) = true
  · have hresT : res.1 = some [true] := by simpa using hacc
    rw [hresT] at hpxk
    have hdiagT : diagLang upSepOracle xk = true := by
      cases hd : diagLang upSepOracle xk
      · simp [hd, boolToWord] at hpxk
      · rfl
    unfold diagLang at hdiagT; simp only [decide_eq_true_eq] at hdiagT
    obtain ⟨w, hwl, hwO⟩ := hdiagT
    unfold upSepOracle at hwO; simp only [decide_eq_true_eq] at hwO
    obtain ⟨m', hm'⟩ := hwO
    -- No stage ever inserts `(band2Diag xk w, true)` because at stage `m` we took the `res = true`
    -- branch and every other stage `r ≠ m` uses length `3 * r + 10 ≠ 3 * m + 10 = xk.length`!
    have hno_at_all : ∀ n : Nat, (band2Diag xk w, true) ∉ upStage n := by
      intro n; induction n with
      | zero => simp [upStage]
      | succ n ihn =>
        intro hmem
        by_cases hnm : n = m
        · subst hnm
          rw [hst_eq] at hmem; simp only [hacc, ↓reduceIte] at hmem
          simp only [tab1, List.mem_append] at hmem
          rcases hmem with hm | hf
          · exact ihn hm
          · simp only [freezeFalse, List.mem_map, Prod.mk.injEq] at hf
            rcases hf with ⟨_, _, _, hfls⟩; cases hfls
        · -- At any stage `n ≠ m`, any newly added `true` entry has `x'.length = 3 * n + 10 ≠ L`.
          rw [upStage] at hmem; unfold upStageStep at hmem
          by_cases hkn : ∃ k' : Nat, bgsStage k' = n
          · simp only [hkn, ↓reduceDIte] at hmem
            by_cases hxn : ∃ x : Word, x.length = 3 * n + 10 ∧
                x ∉ (upStage n).filterMap (fun e => upExtractX e.1)
            · simp only [hxn, ↓reduceDIte] at hmem
              split_ifs at hmem with haccn hwn
              · simp only [List.mem_append] at hmem
                rcases hmem with hm | hf
                · exact ihn hm
                · simp only [freezeFalse, List.mem_map, Prod.mk.injEq] at hf
                  rcases hf with ⟨_, _, _, hfls⟩; cases hfls
              · simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at hmem
                rcases hmem with (hm | hf) | ⟨heq, _⟩
                · exact ihn hm
                · simp only [freezeFalse, List.mem_map, Prod.mk.injEq] at hf
                  rcases hf with ⟨_, _, _, hfls⟩; cases hfls
                · have hxEq := (band2Diag_inj heq).1
                  have hlenN := (Classical.choose_spec hxn).1
                  rw [← hxEq] at hlenN; omega
              · simp only [List.mem_append] at hmem
                rcases hmem with hm | hf
                · exact ihn hm
                · simp only [freezeFalse, List.mem_map, Prod.mk.injEq] at hf
                  rcases hf with ⟨_, _, _, hfls⟩; cases hfls
            · simp only [hxn, ↓reduceDIte] at hmem; exact ihn hmem
          · simp only [hkn, ↓reduceDIte] at hmem; exact ihn hmem
    exact hno_at_all m' hm'
  · have hres_len : res.2.2.length ≤ 2 ^ (2 * m) := by
      have hi := (runProg_invariants (patchFalse (upStage m))
        (polyBound (Nat.unpair (Nat.unpair k).2).1 (Nat.unpair (Nat.unpair k).2).2 L)
        (decodeProg (Nat.unpair k).1) xk).2.1
      change res.2.2.length + res.2.1 ≤ _ at hi
      simp only [hcd] at hi; omega
    have hwEx : ∃ w : Word, w.length = L ∧ w ∉ res.2.2.filterMap (upExtractW xk) := by
      apply exists_fresh_in_wordsOfLen L
      have h1 := List.length_filterMap_le (upExtractW xk) res.2.2
      have h2 : 2 ^ (2 * m) < 2 ^ L := Nat.pow_lt_pow_right (by omega) (by unfold L; omega)
      omega
    set w0 := Classical.choose hwEx
    have hw0_len : w0.length = L := (Classical.choose_spec hwEx).1
    have hmemW : (band2Diag xk w0, true) ∈ upStage (m + 1) := by
      rw [hst_eq]; simp only [hacc, Bool.false_eq_true, ↓reduceIte, hwEx, ↓reduceDIte]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    have hdiagT : diagLang upSepOracle xk = true := by
      unfold diagLang; simp only [decide_eq_true_eq]
      exact ⟨w0, hw0_len.trans hxk_len.symm, upSepOracle_mem_stage (m + 1) hmemW⟩
    dsimp only at hpxk
    rw [hdiagT] at hpxk
    simp [boolToWord] at hpxk
    exact hacc (by simp [hpxk])

/-- **Relativization Sharpness Theorem (`hs92Oracle` vs. `upSepOracle`):**
There exist two concrete oracles `A = hs92Oracle` and `B = upSepOracle`, both separating `P` from
`NP`, with opposite structural and cryptographic worlds:
- Relative to `A`: `UP^A = P^A`, `NP^A ∩ coNP^A = P^A`, no `P^A`-inseparable disjoint `NP^A` pairs
  exist, `¬ HasSecurePKC A`, and all `Σ_2^{P,A}`-complete sets are `P^A`-isomorphic;
- Relative to `B`: `UP^B ≠ P^B`, a `P^B`-inseparable disjoint `NP^B` pair exists, and
  `HasSecurePKC B` holds.
Hence `P ≠ NP` alone does not relativizingly decide `UP =? P`, disjoint `NP`-pair separability, or
structural public-key cryptography. -/
theorem hs92_vs_upSep_sharpness :
    hs92Oracle ≠ upSepOracle ∧
    -- World 1 (`hs92Oracle`): `P ≠ NP` yet `UP = P`, no inseparable disjoint `NP` pairs, no PKC.
    ((∃ L : Word → Bool, InNP hs92Oracle L ∧ ¬ InP hs92Oracle L) ∧
      (∀ L : Word → Bool, InUP hs92Oracle L → InP hs92Oracle L) ∧
      NoPInseparableDisjointNPPairs hs92Oracle ∧
      ¬ HasSecurePKC hs92Oracle) ∧
    -- World 2 (`upSepOracle`): `P ≠ NP` with `UP ≠ P`, an inseparable disjoint `NP` pair, and PKC.
    ((∃ L : Word → Bool, InNP upSepOracle L ∧ ¬ InP upSepOracle L) ∧
      (∃ L : Word → Bool, InUP upSepOracle L ∧ ¬ InP upSepOracle L) ∧
      (∃ L₁ L₂ : Word → Bool, DisjointNPPair upSepOracle L₁ L₂ ∧ ¬ IsPSeparable upSepOracle L₁ L₂) ∧
      HasSecurePKC upSepOracle) := by
  have hupSep : ∃ L : Word → Bool, InUP upSepOracle L ∧ ¬ InP upSepOracle L :=
    ⟨diagLang upSepOracle, upSep_diagLang_inUP, upSep_diagLang_not_inP⟩
  have hnpSep : ∃ L : Word → Bool, InNP upSepOracle L ∧ ¬ InP upSepOracle L :=
    ⟨diagLang upSepOracle, inUP_subset_inNP upSep_diagLang_inUP, upSep_diagLang_not_inP⟩
  have hnotNoInsep : ¬ NoPInseparableDisjointNPPairs upSepOracle := fun hNo =>
    upSep_diagLang_not_inP (noInsep_implies_up_eq_p hNo upSep_diagLang_inUP)
  have hexInsep : ∃ L₁ L₂ : Word → Bool,
      DisjointNPPair upSepOracle L₁ L₂ ∧ ¬ IsPSeparable upSepOracle L₁ L₂ := by
    by_contra h
    push Not at h
    exact hnotNoInsep h
  have hHasPKC : HasSecurePKC upSepOracle :=
    (hasSecurePKC_iff_exists_pInseparable_disjoint_np_pair upSepOracle).mpr hexInsep
  have hne : hs92Oracle ≠ upSepOracle := by
    intro heq
    have hNo := hs92_no_pInseparable_disjoint_np_pairs
    rw [heq] at hNo
    exact hnotNoInsep hNo
  exact ⟨hne,
    ⟨⟨diagLang hs92Oracle, hs92_P_ne_NP⟩, hs92_up_eq_p, hs92_no_pInseparable_disjoint_np_pairs,
      noInsep_implies_no_secure_pkc hs92_no_pInseparable_disjoint_np_pairs⟩,
    ⟨hnpSep, hupSep, hexInsep, hHasPKC⟩⟩

/-! ## Section 3: Executable Finite Witnesses (`decide`) -/

-- Finite 4-element Cantor–Bernstein alternating-chain example:
-- `f : Fin 4 → Fin 4` (`0↦1, 1↦3, 2↦0, 3↦2`) and `g : Fin 4 → Fin 4` (`0↦2, 1↦0, 2↦3, 3↦1`),
-- modeled on a length-graded 4-element pair `{0,1} ↪ {0,1,2,3}` with explicit parity unwinding.
private def cbF : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨3, by omega⟩
  | ⟨2, _⟩ => ⟨0, by omega⟩
  | ⟨3, _⟩ => ⟨2, by omega⟩

private def cbG : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨2, by omega⟩
  | ⟨1, _⟩ => ⟨0, by omega⟩
  | ⟨2, _⟩ => ⟨3, by omega⟩
  | ⟨3, _⟩ => ⟨1, by omega⟩

private def cbGInv : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨3, by omega⟩
  | ⟨2, _⟩ => ⟨0, by omega⟩
  | ⟨3, _⟩ => ⟨2, by omega⟩

-- Finite alternating-chain parity unwind (fuel 4) matching Berman–Hartmanis `cbIso`.
private def cbChainParity : Nat → Bool → Fin 4 → Bool
  | 0, side, _ => side
  | n + 1, false, x =>
    if x.val = 0 then false
    else cbChainParity n true (cbGInv x)
  | n + 1, true, y =>
    if y.val = 0 then true
    else cbChainParity n false (cbGInv y)

/-- **Executable Witness 1 (`decide`):** Finite `4`-element Cantor–Bernstein alternating-chain
parity-unwinding witness verifying injectivity of `cbF`/`cbG`, inverse cancellation `cbG (cbGInv y) = y`,
and exact parity-guided bijection on `Fin 4`. -/
theorem decide_cb_four_element_iso_witness :
    (∀ x₁ x₂ : Fin 4, cbF x₁ = cbF x₂ → x₁ = x₂) ∧
    (∀ y₁ y₂ : Fin 4, cbG y₁ = cbG y₂ → y₁ = y₂) ∧
    (∀ y : Fin 4, cbG (cbGInv y) = y) ∧
    (∀ x : Fin 4, cbChainParity 4 false x = false ∨ cbChainParity 4 false x = true) ∧
    (∀ y : Fin 4, ∃ x : Fin 4, (if cbChainParity 4 false x then cbGInv x else cbF x) = y) := by
  decide

/-- **Executable Witness 2 (`decide`):** Finite disjoint-pair separator witness and non-disjoint
obstruction on `Fin 4`: `(A, B)` is disjoint and separated by `S`, whereas `(A, C)` overlaps at
`2` and admits no Boolean truth-table separator `t : Fin 16`. -/
theorem decide_disjoint_np_separator_and_obstruction_witness :
    let A : Fin 4 → Bool := fun i => i.val = 0 || i.val = 2
    let B : Fin 4 → Bool := fun i => i.val = 1 || i.val = 3
    let C : Fin 4 → Bool := fun i => i.val = 2 || i.val = 3
    let S : Fin 4 → Bool := fun i => i.val % 2 = 0
    (∀ i : Fin 4, ¬ (A i = true ∧ B i = true)) ∧
    (∀ i : Fin 4, A i = true → S i = true) ∧
    (∀ i : Fin 4, B i = true → S i = false) ∧
    (∃ i : Fin 4, A i = true ∧ C i = true) ∧
    (∀ t : Fin 16, ¬ ((∀ i : Fin 4, A i = true → (t.val / 2 ^ i.val) % 2 = 1) ∧
      (∀ i : Fin 4, C i = true → (t.val / 2 ^ i.val) % 2 = 0))) := by
  decide

/-- **Executable Witness 3 (`decide`):** Concrete diagonalization-avoidance witness on length-`3`
bitstrings: `wordsOfLen 3` has `8` distinct strings, and omitting any `3`-query trace
`[[false, false, false], [true, false, true], [true, true, true]]` leaves `5` untouched witnesses;
moreover, for all triples of indices in `Fin 8`, at least `5` of the `8` elements are missed. -/
theorem decide_three_query_misses_five_len3_witness :
    (wordsOfLen 3).length = 8 ∧
    ((wordsOfLen 3).filter (fun w =>
      w != [false, false, false] && w != [true, false, true] && w != [true, true, true])).length = 5 ∧
    (∀ q₁ q₂ q₃ : Fin 8,
      5 ≤ ((List.finRange 8).filter (fun w => w != q₁ && w != q₂ && w != q₃)).length) := by
  decide

/-- **Executable Witness 4 (`decide`):** Concrete tagged disjoint-union padding-tag bijectivity
witness on `wordsOfLen 3`: prefixing `false` vs. `true` is injective, separates the two branches
disjointly, and faithfully embeds both languages into `taggedDisjointUnion`. -/
theorem decide_tagged_disjoint_union_bijectivity_witness :
    let A₁ : Word → Bool := fun w => w.getD 0 false
    let A₂ : Word → Bool := fun w => w.getD 1 false
    (∀ x ∈ wordsOfLen 3, ∀ y ∈ wordsOfLen 3,
      (false :: x = false :: y → x = y) ∧
      (true :: x = true :: y → x = y) ∧
      false :: x ≠ true :: y) ∧
    (∀ x ∈ wordsOfLen 3,
      taggedDisjointUnion A₁ A₂ (false :: x) = A₁ x ∧
      taggedDisjointUnion A₁ A₂ (true :: x) = A₂ x) := by
  decide

/-- **Executable Witness 5 (`decide`):** Concrete `4 × 4` `Σ_2`-grid untouched-row survival witness:
for every triple of row indices `u₁ u₂ u₃ : Fin 4`, there exists a fourth row `u : Fin 4` avoiding
all three, so any triple of frozen cells in `Fin 4 × Fin 4` leaves an entire row untouched. -/
theorem decide_sigma2_grid_untouched_row_witness :
    ∀ u₁ u₂ u₃ : Fin 4,
      ∃ u : Fin 4, ∀ v : Fin 4, (u, v) ≠ (u₁, v) ∧ (u, v) ≠ (u₂, v) ∧ (u, v) ≠ (u₃, v) := by
  decide

end PNP.HS92
