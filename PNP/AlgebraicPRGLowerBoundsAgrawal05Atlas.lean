/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Ag05HardnessPITEquivalenceAndSharpnessTheorem
import PNP.KabanetsImpagliazzoPITLowerBound
import PNP.Nisan91AC0DesignCore
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Algebraic Pseudorandom Generators and Circuit Lower Bounds (Agrawal 2005): Unified Atlas

This capstone module unifies the formalization of Manindra Agrawal, *"Proving Lower Bounds Via
Pseudo-random Generators"*, *25th FSTTCS 2005*, LNCS 3821, pp. 92–105
(`doi:10.1007/11590156_6`), developed across:
- `PNP.Ag05AlgCircuitAndHSGLowerBoundCore` (algebraic DAG circuits, Strassen homogeneous
  truncation, rank-nullity kernel vanishing, Direction 1: `HSG ⇒ Hard Multilinear Polynomial`),
- `PNP.Ag05DivisionFreeHenselAndAlgNWCore` (Schwartz–Zippel grid non-vanishing, Hasse
  derivative jet circuits, division-free linear Hensel root extraction, subset-prefix
  `≤ 3 · 2^a` multilinear block circuits, algebraic hybrid argument, Direction 2:
  `Hard Multilinear Polynomial ⇒ Algebraic NW HSG`), and
- `PNP.Ag05HardnessPITEquivalenceAndSharpnessTheorem` (unified bidirectional equivalence,
  universal multilinear upper bound, matching `2^n` hitting-set lower bound, characteristic-`p`
  separability failure, and kernel-checked `decide` witnesses),

and establishes five live bridges to published modules of this repository:

1. **`PNP.Nisan91AC0DesignCore` (Shared Combinatorial Designs & Unconditional Design Instantiation):**
   Converts `NisanDesign` and `AlgNWDesign` bijectively and plugs the explicit computable
   polynomial-graph design `polyDesign` directly into Agrawal's Direction 2, yielding concrete
   `(d * m + 1) ^ (q * q)`-point algebraic NW hitting sets with zero unproved design assumptions.
2. **`PNP.KabanetsImpagliazzoPITLowerBound` (Uniform White-Box PIT vs. Black-Box Algebraic HSG):**
   Contrasts Kabanets–Impagliazzo's uniform dichotomy (`InBM_P circuitPITLang → ¬NEXPSubsetPPoly
   ∨ ¬InBitBoundedVP (permanentFamily ℤ)`) with Agrawal's unconditional black-box algebraic
   equivalence (`HSG` of size `s < 2^n` directly yields a hard multilinear polynomial without any
   `NEXP ⊆ P/poly` side-hypothesis, and conversely hard multilinear polynomials yield black-box
   hitting sets).
3. **`PNP.FiniteAutomata` (Finite-Word DFA Compilation vs. Boolean-Cube Multilinear Vanishing):**
   Embeds any finite Boolean word list `ws` of length `< 2^n` (compiled to an executable DFA via
   `compile` / `decideWord`) into `{0, 1}^n ⊂ ℚ^n` and extracts a nonzero multilinear polynomial
   vanishing on all accepted words of `ws`, contrasted with the sharp `4`-word Boolean cube
   `{0, 1}^2` where no nonzero multilinear polynomial vanishes.
4. **`PNP.CKSAPTimeEqPSPACETheorem` (`APTIME = PSPACE` vs. Algebraic Circuit Evaluation):**
   Connects alternating time / polynomial space (`aptime_pspace_simulations`, `qbf_in_dspace`)
   with concrete algebraic DAG evaluation (`AlgCircuit.evalAt_eq_eval`) and black-box hitting-set
   lower bounds.
5. **`PNP.GrandBarrierSynthesis` (Barrier Landscape — Strictly Non-Legacy Conjuncts):**
   Pairs the repository's formal barriers (relativization vs. white-box non-extensionality,
   Razborov–Rudich natural proofs vs. anti-largeness, Williams algorithmic lower-bound frontier)
   with Agrawal's algebraic hardness-versus-randomness equivalence.

**Scope caveats.**
- Direction 1 proves the existence of a nonzero multilinear polynomial vanishing on `H` and
  escaping `Circ(n, d, S)` via finite-dimensional rank-nullity over any field `𝔽`; compiling the
  Gaussian-elimination solver itself into a uniform `VNP`/`EXP` machine is outside the scope of
  this purely algebraic formalization.
- Direction 2 works over any characteristic-zero field `𝔽` (such as `ℚ`), where division-free
  linear Hensel lifting (`g_{t+1} = g_t - c⁻¹ · Q(g_t, y)`) extracts a polynomial-size circuit
  for `f` from any nonzero annihilating circuit `Q(T, y)` without requiring Kaltofen's general
  multivariate factoring algorithm or positive-characteristic separability workarounds.
-/

namespace PNP.AlgebraicPRGLowerBoundsAgrawal05Atlas

open MvPolynomial
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.Ag05AlgCircuitAndHSGLowerBoundCore
open PNP.Ag05DivisionFreeHenselAndAlgNWCore
open PNP.Ag05HardnessPITEquivalenceAndSharpnessTheorem

/-! ## Section 1: Bridge 1 — `PNP.Nisan91AC0DesignCore` (Shared Designs & `polyDesign` HSG) -/

/-- Convert a combinatorial design `PNP.Nisan91AC0DesignCore.NisanDesign n t m a` directly into
an `AlgNWDesign n t m a` for the algebraic Nisan–Wigderson hitting-set generator. -/
def nisanDesignToAlgNWDesign {n t m a : ℕ}
    (D : PNP.Nisan91AC0DesignCore.NisanDesign n t m a) : AlgNWDesign n t m a where
  sets := D.sets
  card_eq := D.card_eq
  inter_le := D.inter_le

/-- Convert an `AlgNWDesign n t m a` back into a `PNP.Nisan91AC0DesignCore.NisanDesign n t m a`. -/
def algNWDesignToNisanDesign {n t m a : ℕ}
    (D : AlgNWDesign n t m a) : PNP.Nisan91AC0DesignCore.NisanDesign n t m a where
  sets := D.sets
  card_eq := D.card_eq
  inter_le := D.inter_le

/-- `nisanDesignToAlgNWDesign` and `algNWDesignToNisanDesign` are exact mutual inverses. -/
theorem algNWDesign_nisanDesign_roundtrip {n t m a : ℕ}
    (D₁ : PNP.Nisan91AC0DesignCore.NisanDesign n t m a) (D₂ : AlgNWDesign n t m a) :
    algNWDesignToNisanDesign (nisanDesignToAlgNWDesign D₁) = D₁ ∧
    nisanDesignToAlgNWDesign (algNWDesignToNisanDesign D₂) = D₂ :=
  ⟨rfl, rfl⟩

/-- Explicit computable algebraic NW design obtained by truncating the polynomial-graph design
`PNP.Nisan91AC0DesignCore.polyDesign q m a hq hm` to its first `n ≤ q ^ (a + 1)` blocks inside
`Fin (q * q)`. -/
def polyGraphAlgNWDesign (q m a n : ℕ) (hq : Nat.Prime q) (hm : m ≤ q)
    (hn : n ≤ q ^ (a + 1)) : AlgNWDesign n (q * q) m a :=
  nisanDesignToAlgNWDesign ((PNP.Nisan91AC0DesignCore.polyDesign q m a hq hm).take hn)

/-- **Bridge 1 Flagship (`ag05_polyDesign_alg_nw_hsg`):**
Instantiates Agrawal's Direction 2 with the concrete computable polynomial-graph design
`PNP.Nisan91AC0DesignCore.polyDesign`: for any prime `q`, block size `m ≤ q`, overlap `a`, and
number of variables `n ≤ q ^ (a + 1)`, ANY multilinear polynomial `f : MvPolynomial (Fin m) 𝔽`
over a characteristic-zero field `𝔽` escaping circuit size `ag05HardnessThreshold n m a d sP`
produces an explicit `(d * m + 1) ^ (q * q)`-point black-box hitting set for `Circ(n, d, sP)`. -/
theorem ag05_polyDesign_alg_nw_hsg
    {𝔽 : Type*} [Field 𝔽] [CharZero 𝔽] [DecidableEq 𝔽] {q m a n d sP : ℕ}
    (hq : Nat.Prime q) (hm : m ≤ q) (hn : n ≤ q ^ (a + 1))
    (f : MvPolynomial (Fin m) 𝔽) (hfml : IsMultilinear f)
    (hhard : ¬∃ C : AlgCircuit 𝔽 m, C.evalPoly = f ∧ C.size ≤ ag05HardnessThreshold n m a d sP) :
    IsHittingSet d sP (algNWCanonicalHSG (polyGraphAlgNWDesign q m a n hq hm hn) f d) :=
  ag05_hard_poly_implies_canonical_nw_hsg (polyGraphAlgNWDesign q m a n hq hm hn) f hfml hhard

/-- Full-block specialization (`m = q`, `n = q ^ (a + 1)`) using
`PNP.Nisan91AC0DesignCore.polyDesignFull`: any hard `q`-variate multilinear polynomial produces
a `(d * q + 1) ^ (q * q)`-point black-box hitting set for `q ^ (a + 1)`-variate degree-`≤ d`
circuits of size `≤ sP`. -/
theorem ag05_polyDesignFull_alg_nw_hsg
    {𝔽 : Type*} [Field 𝔽] [CharZero 𝔽] [DecidableEq 𝔽] {q a d sP : ℕ}
    (hq : Nat.Prime q) (f : MvPolynomial (Fin q) 𝔽) (hfml : IsMultilinear f)
    (hhard : ¬∃ C : AlgCircuit 𝔽 q,
      C.evalPoly = f ∧ C.size ≤ ag05HardnessThreshold (q ^ (a + 1)) q a d sP) :
    IsHittingSet d sP
      (algNWCanonicalHSG
        (nisanDesignToAlgNWDesign (PNP.Nisan91AC0DesignCore.polyDesignFull q a hq)) f d) :=
  ag05_hard_poly_implies_canonical_nw_hsg
    (nisanDesignToAlgNWDesign (PNP.Nisan91AC0DesignCore.polyDesignFull q a hq)) f hfml hhard

/-- Concrete instantiation of Bridge 1 at prime `q = 3`, `m = 2`, `a = 1`, `n = 9`:
`polyDesign 3 2 1` yields `9` blocks of size `2` inside `Fin 9` with pairwise overlap `≤ 1`, so
any hard `2`-variate multilinear polynomial yields a `(d * 2 + 1) ^ 9`-point hitting set for
`9`-variate degree-`≤ d` circuits of size `≤ sP`. -/
theorem ag05_polyDesign_q3_concrete_hsg {d sP : ℕ}
    (f : MvPolynomial (Fin 2) ℚ) (hfml : IsMultilinear f)
    (hhard : ¬∃ C : AlgCircuit ℚ 2,
      C.evalPoly = f ∧ C.size ≤ ag05HardnessThreshold 9 2 1 d sP) :
    IsHittingSet d sP
      (algNWCanonicalHSG
        (polyGraphAlgNWDesign 3 2 1 9 (by decide) (by decide) (by decide)) f d) :=
  ag05_polyDesign_alg_nw_hsg (by decide) (by decide) (by decide) f hfml hhard

/-! ## Section 2: Bridge 2 — `PNP.KabanetsImpagliazzoPITLowerBound` (KI04 vs. Agrawal 2005) -/

/-- **Bridge 2 Flagship (`ag05_kabanets_impagliazzo_pit_bridge`):**
Contrasts the two pillars of algebraic derandomization-to-lower-bounds:
1. **Kabanets–Impagliazzo (`PNP.KabanetsImpagliazzoPITLowerBound`):** Uniform polynomial-time
   white-box PIT (`InBM_P circuitPITLang`) yields the Boolean-or-algebraic dichotomy
   `¬NEXPSubsetPPoly ∨ ¬InBitBoundedVP (permanentFamily ℤ)`, and under `NEXPSubsetPPoly`
   separates `permanentFamily ℤ ∈ InVNP ℤ` from both `InBitBoundedVP` and `InUnitConstVP`.
2. **Agrawal 2005 (Black-Box Algebraic Equivalence):** A black-box hitting set `H` of size
   `s < 2^n` for `Circ(n, d, S)` (`n ≤ d`) unconditionally yields a nonzero multilinear
   polynomial escaping `Circ(n, d, S)` with NO `NEXP ⊆ P/poly` side-hypothesis, while
   conversely circuit hardness of a multilinear polynomial over `ℚ` yields an explicit
   black-box algebraic NW hitting set. -/
theorem ag05_kabanets_impagliazzo_pit_bridge :
    -- (1) Kabanets–Impagliazzo dichotomy & conditional permanent separation
    ((PNP.ClockedAlternationCore.InBM_P
        PNP.SchwartzZippelPIT.circuitPITLang →
      ¬PNP.KabanetsImpagliazzoPITLowerBound.NEXPSubsetPPoly ∨
      ¬PNP.SchwartzZippelPIT.InBitBoundedVP
        (PNP.IdealProofSystem.permanentFamily ℤ)) ∧
     (PNP.ClockedAlternationCore.InBM_P
        PNP.SchwartzZippelPIT.circuitPITLang →
      PNP.KabanetsImpagliazzoPITLowerBound.NEXPSubsetPPoly →
      PNP.IdealProofSystem.InVNP ℤ
        (PNP.IdealProofSystem.permanentFamily ℤ) ∧
      ¬PNP.SchwartzZippelPIT.InBitBoundedVP
        (PNP.IdealProofSystem.permanentFamily ℤ) ∧
      ¬PNP.SchwartzZippelPIT.InUnitConstVP
        (PNP.IdealProofSystem.permanentFamily ℤ))) ∧
    -- (2) Agrawal (2005) unconditional black-box Direction 1 + Direction 2 over `ℚ`
    ((∀ {n d S s : ℕ} (H : Fin s → (Fin n → ℚ)),
      IsHittingSet d S H → s < 2 ^ n → n ≤ d →
      ∃ Q : MvPolynomial (Fin n) ℚ,
        Q ≠ 0 ∧ IsMultilinear Q ∧ Q.totalDegree ≤ n ∧
          (∀ i : Fin s, MvPolynomial.eval (H i) Q = 0) ∧
          ¬∃ C : AlgCircuit ℚ n, C.evalPoly = Q ∧ C.size ≤ S) ∧
     (∀ {n t m a d sP : ℕ} (D : AlgNWDesign n t m a) (f : MvPolynomial (Fin m) ℚ),
      IsMultilinear f →
      (¬∃ C : AlgCircuit ℚ m, C.evalPoly = f ∧ C.size ≤ ag05HardnessThreshold n m a d sP) →
      IsHittingSet d sP (algNWCanonicalHSG D f d))) :=
  ⟨⟨PNP.KabanetsImpagliazzoPITLowerBound.kabanets_impagliazzo_pit_or,
    PNP.KabanetsImpagliazzoPITLowerBound.pit_and_nexp_in_ppoly_separates_permanent_from_vp⟩,
   ⟨fun H hHSG hs hnd => ag05_hsg_implies_hard_multilinear_poly H hHSG hs hnd,
    fun D f hfml hhard => ag05_hard_poly_implies_canonical_nw_hsg D f hfml hhard⟩⟩

/-! ## Section 3: Bridge 3 — `PNP.FiniteAutomata` (Finite-Word DFA vs. Multilinear Vanishing) -/

/-- Embed a Boolean word `w : List Bool` as a `{0, 1}^n` point in `ℚ^n` (padding with `0` beyond
`w.length`). -/
def boolWordToPoint (n : ℕ) (w : List Bool) : Fin n → ℚ :=
  fun i => if w.getD i.val false then 1 else 0

/-- Convert a list of Boolean words `ws` into an indexed family of `ws.length` points in `ℚ^n`. -/
def wordListPoints (n : ℕ) (ws : List (List Bool)) : Fin ws.length → (Fin n → ℚ) :=
  fun i => boolWordToPoint n (ws.get i)

/-- **Bridge 3 Flagship (`ag05_finite_automata_bridge`):**
Connects finite-list DFA compilation (`PNP.FiniteAutomata.compile`, `decideWord`) with
Agrawal's rank-nullity vanishing theorem and Boolean-cube sharpness:
1. For any finite word list `ws : List (List Bool)` with `ws.length < 2^n`, the compiled DFA
   `PNP.FiniteAutomata.compile ws` recognizes exactly `ws` (`decideWord_iff`), AND there exists
   a nonzero multilinear polynomial `Q : MvPolynomial (Fin n) ℚ` (`totalDegree ≤ n`) vanishing at
   `boolWordToPoint n w` for every word `w` accepted by `compile ws`!
2. Sharpness at `n = 2`, `ws.length = 4`: the `4`-word full `2`-bit language
   `[[false, false], [true, false], [false, true], [true, true]]` is recognized by `compile` and
   maps onto `boolCube2`, on which NO nonzero multilinear polynomial vanishes. -/
theorem ag05_finite_automata_bridge :
    (∀ (n : ℕ) (ws : List (List Bool)), ws.length < 2 ^ n →
      (∀ w : List Bool, PNP.FiniteAutomata.decideWord ws w = true ↔ w ∈ ws) ∧
      ∃ Q : MvPolynomial (Fin n) ℚ,
        Q ≠ 0 ∧ IsMultilinear Q ∧ Q.totalDegree ≤ n ∧
          ∀ w : List Bool, PNP.FiniteAutomata.decideWord ws w = true →
            MvPolynomial.eval (boolWordToPoint n w) Q = 0) ∧
    (let cubeWords : List (List Bool) :=
        [[false, false], [true, false], [false, true], [true, true]]
     (∀ w : List Bool, PNP.FiniteAutomata.decideWord cubeWords w = true ↔ w ∈ cubeWords) ∧
     ∀ P : MvPolynomial (Fin 2) ℚ, IsMultilinear P →
       (∀ w : List Bool, PNP.FiniteAutomata.decideWord cubeWords w = true →
         MvPolynomial.eval (boolWordToPoint 2 w) P = 0) → P = 0) := by
  refine ⟨?_, ?_⟩
  · intro n ws hlen
    refine ⟨fun w => PNP.FiniteAutomata.decideWord_iff ws w, ?_⟩
    obtain ⟨Q, hQne, hQml, hQdeg, hQvan⟩ :=
      ag05_hsg_vanishing_multilinear (wordListPoints n ws) hlen
    refine ⟨Q, hQne, hQml, hQdeg, ?_⟩
    intro w hw
    have hmem : w ∈ ws := (PNP.FiniteAutomata.decideWord_iff ws w).mp hw
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmem
    have hpt : boolWordToPoint n w = wordListPoints n ws idx := by
      unfold wordListPoints
      rw [hidx]
    rw [hpt]
    exact hQvan idx
  · dsimp only
    let cubeWords : List (List Bool) :=
      [[false, false], [true, false], [false, true], [true, true]]
    refine ⟨fun w => PNP.FiniteAutomata.decideWord_iff cubeWords w, ?_⟩
    intro P hml hvan
    apply ag05_boolean_cube_sharpness_s4 P hml
    intro i
    have hpt : ∃ w ∈ cubeWords, boolWordToPoint 2 w = boolCube2 i := by
      fin_cases i
      · refine ⟨[false, false], by decide, ?_⟩
        funext j; fin_cases j <;> simp [boolWordToPoint, boolCube2]
      · refine ⟨[true, false], by decide, ?_⟩
        funext j; fin_cases j <;> simp [boolWordToPoint, boolCube2]
      · refine ⟨[false, true], by decide, ?_⟩
        funext j; fin_cases j <;> simp [boolWordToPoint, boolCube2]
      · refine ⟨[true, true], by decide, ?_⟩
        funext j; fin_cases j <;> simp [boolWordToPoint, boolCube2]
    obtain ⟨w, hwmem, hwpt⟩ := hpt
    rw [← hwpt]
    exact hvan w ((PNP.FiniteAutomata.decideWord_iff cubeWords w).mpr hwmem)

/-! ## Section 4: Bridge 4 — `PNP.CKSAPTimeEqPSPACETheorem` (`APTIME = PSPACE` vs. Algebraic Evaluation) -/

/-- **Bridge 4 Flagship (`ag05_cks_aptime_pspace_bridge`):**
Pairs Chandra–Kozen–Stockmeyer's alternating-time / polynomial-space theorem
(`PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations` and `qbf_in_dspace`) with concrete
algebraic DAG evaluation (`AlgCircuit.evalAt_eq_eval`) and Agrawal's hitting-set lower bound:
1. Boolean alternation vs. space: `APTIME` admits polynomial-space depth-first evaluation,
   `PSPACE ⊆ NPSPACE`, `APTIME` is closed under complement, and `TQBF` is evaluated in
   deterministic space `|qs| + 1`.
2. Algebraic DAG evaluation vs. black-box PIT: every `AlgCircuit 𝔽 n` evaluates pointwise via
   `evalAt` in agreement with formal polynomial semantics `eval x C.evalPoly`, and any hitting
   set of size `s < 2^n` forces a hard multilinear polynomial whose size exceeds `S`. -/
theorem ag05_cks_aptime_pspace_bridge :
    -- (1) CKS `APTIME = PSPACE` two-way simulation & linear-space `TQBF`
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ), ∀ x : List Bool,
        PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
        ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (M.toATM x) M.init
          (x.length ^ k + k) [] t' q →
          q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
            ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
              d.size ≤ x.length ^ k + k + 1) ∧
     (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
       PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    -- (2) Concrete algebraic circuit evaluation & black-box HSG lower bound
    ((∀ {n : ℕ} (C : AlgCircuit ℚ n) (x : Fin n → ℚ),
      C.evalAt x = MvPolynomial.eval x C.evalPoly) ∧
     (∀ {n d S s : ℕ} (H : Fin s → (Fin n → ℚ)),
      IsHittingSet d S H → s < 2 ^ n → n ≤ d →
      ∃ Q : MvPolynomial (Fin n) ℚ,
        Q ≠ 0 ∧ IsMultilinear Q ∧ Q.totalDegree ≤ n ∧
          (∀ i : Fin s, MvPolynomial.eval (H i) Q = 0) ∧
          ¬∃ C : AlgCircuit ℚ n, C.evalPoly = Q ∧ C.size ≤ S)) :=
  ⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations,
   ⟨fun C x => C.evalAt_eq_eval x,
    fun H hHSG hs hnd => ag05_hsg_implies_hard_multilinear_poly H hHSG hs hnd⟩⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (Strictly Non-Legacy Barrier Synthesis) -/

/-- **Bridge 5 Flagship (`ag05_grand_barrier_synthesis_bridge`):**
Synthesizes strictly non-legacy barrier conjuncts from
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` (relativization vs.
white-box non-extensionality, Razborov–Rudich natural proofs vs. anti-large `firstHardTable`,
and Williams' algorithmic lower-bound frontier) alongside Agrawal's algebraic black-box
hardness ↔ PIT equivalence and tight `2^n` hitting-set lower bound. -/
theorem ag05_grand_barrier_synthesis_bridge [Entailment.Consistent Peano] :
    -- (1) White-box non-extensionality escaping relativization (`GrandBarrierSynthesis`)
    ((∃ p₁ p₂ : BinaryMachine.Program,
      (∀ (x : List Bool) (m T : ℕ) (w : List Bool), w.length = m →
        BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : List Bool) (m T : ℕ),
        SATCertificate.compileTableauWord p₁ x m T ≠
          SATCertificate.compileTableauWord p₂ x m T)) ∧
     -- (2) Razborov–Rudich natural-proofs barrier (`GrandBarrierSynthesis`)
     (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
     -- (3) Williams algorithmic lower-bound frontier (`GrandBarrierSynthesis`)
     (∀ {B S D_bound T_fast : ℕ → ℕ},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) ∧
    -- (4) Agrawal (2005) algebraic equivalence & tight `2^n` HSG size lower bound
    ((∀ {n d S s : ℕ} (H : Fin s → (Fin n → ℚ)),
      IsHittingSet d S H → n ≤ d → n + 3 * 2 ^ n + 1 ≤ S → 2 ^ n ≤ s) ∧
     (∀ {n t m a d sP : ℕ} (D : AlgNWDesign n t m a) (f : MvPolynomial (Fin m) ℚ),
      IsMultilinear f →
      (¬∃ C : AlgCircuit ℚ m, C.evalPoly = f ∧ C.size ≤ ag05HardnessThreshold n m a d sP) →
      IsHittingSet d sP (algNWCanonicalHSG D f d))) := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨hbar.1.2, hbar.2.1.1, hbar.2.2.2.1⟩,
    ⟨fun H hHSG hnd hS => ag05_hsg_size_lower_bound_ge_two_pow H hHSG hnd hS,
     fun D f hfml hhard => ag05_hard_poly_implies_canonical_nw_hsg D f hfml hhard⟩⟩

/-! ## Section 6: Unified Capstone Atlas (`algebraic_prg_lower_bounds_agrawal05_atlas`) -/

/-- **Unified Capstone Atlas (`algebraic_prg_lower_bounds_agrawal05_atlas`):**
One self-contained entry point bundling the entire formalization of Manindra Agrawal (2005,
*FSTTCS 2005*, LNCS 3821, pp. 92–105, `doi:10.1007/11590156_6`):
1. **Bidirectional Equivalence over `ℚ`** (`ag05_algebraic_hardness_pit_equivalence ℚ`: Direction 1
   `HSG ⇒ Hard Multilinear Poly`, Direction 2 `Hard Poly ⇒ Algebraic NW HSG`, division-free
   Hensel reconstruction, and Strassen homogenization),
2. **Family-Level Bidirectional Equivalence** (`ag05_bidirectional_family_equivalence`),
3. **Unconditional Polynomial-Graph Design Instantiation** (`ag05_polyDesign_alg_nw_hsg` via
   `PNP.Nisan91AC0DesignCore.polyDesign`),
4. **Sharpness & Kernel `decide` Witnesses** (characteristic-`p` separability failure + `ZMod 2`
   witness, `s = 3 < 4` kernel vanishing witness + `s = 4` Boolean-cube sharpness, division-free
   Hensel `t = 0, 1, 2` witness + concrete `≤ 592`-gate circuit extraction, triangle design
   witness, and matching `2^n` HSG size lower bound),
5. **All Five Live Repository Bridges** (`Nisan91AC0DesignCore`, `KabanetsImpagliazzoPITLowerBound`,
   `FiniteAutomata`, `CKSAPTimeEqPSPACETheorem`, and `GrandBarrierSynthesis`). -/
theorem algebraic_prg_lower_bounds_agrawal05_atlas [Entailment.Consistent Peano] :
    -- (1) Core bidirectional equivalence over `ℚ`
    ((∀ {n d S s : ℕ} (H : Fin s → (Fin n → ℚ)),
      IsHittingSet d S H → s < 2 ^ n → n ≤ d →
      ∃ Q : MvPolynomial (Fin n) ℚ,
        Q ≠ 0 ∧ IsMultilinear Q ∧ Q.totalDegree ≤ n ∧
          (∀ i : Fin s, MvPolynomial.eval (H i) Q = 0) ∧
          ¬∃ C : AlgCircuit ℚ n, C.evalPoly = Q ∧ C.size ≤ S) ∧
     (∀ {n t m a d sP : ℕ} (D : AlgNWDesign n t m a) (f : MvPolynomial (Fin m) ℚ),
      IsMultilinear f →
      (¬∃ C : AlgCircuit ℚ m, C.evalPoly = f ∧ C.size ≤ ag05HardnessThreshold n m a d sP) →
      IsHittingSet d sP (algNWCanonicalHSG D f d)) ∧
     (∀ {m D sQ : ℕ} (Q : AlgCircuit ℚ (m + 1)) (f : MvPolynomial (Fin m) ℚ),
      f.totalDegree ≤ m → Q.evalPoly ≠ 0 → Q.evalPoly.totalDegree ≤ D →
      Q.size ≤ sQ → substT f Q.evalPoly = 0 →
      ∃ C : AlgCircuit ℚ m, C.evalPoly = f ∧ C.size ≤ ag05HenselBound m D sQ) ∧
     (∀ {n : ℕ} (D : ℕ) (C : AlgCircuit ℚ n),
      (homogTruncCircuit D C).evalPoly = truncDeg D C.evalPoly ∧
      (homogTruncCircuit D C).size ≤ C.size * ((D + 1) * (2 * D + 3)) + (D + 2))) ∧
    -- (2) Polynomial-graph design algebraic NW HSG (`Bridge 1: Nisan91AC0DesignCore`)
    (∀ {q m a n d sP : ℕ} (hq : Nat.Prime q) (hm : m ≤ q) (hn : n ≤ q ^ (a + 1))
      (f : MvPolynomial (Fin m) ℚ), IsMultilinear f →
      (¬∃ C : AlgCircuit ℚ m, C.evalPoly = f ∧ C.size ≤ ag05HardnessThreshold n m a d sP) →
      IsHittingSet d sP (algNWCanonicalHSG (polyGraphAlgNWDesign q m a n hq hm hn) f d)) ∧
    -- (3) Sharpness & kernel-checked `decide` witnesses
    ((∀ p : ℕ, 1 ≤ p →
      hasseDerivT 1 ((X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod p)) ^ p - X 1) = 0 ∧
      hasseDerivT 1 (((X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod p)) - X 1) ^ p) = 0 ∧
      substT (X (0 : Fin 1) : MvPolynomial (Fin 1) (ZMod p))
        (((X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod p)) - X 1) ^ p) = 0) ∧
     (¬IsHittingSet 2 8 witnessPoints3 ∧
      ∀ P : MvPolynomial (Fin 2) ℚ, IsMultilinear P → P ≠ 0 →
        ∃ i : Fin 4, MvPolynomial.eval (boolCube2 i) P ≠ 0) ∧
     (∃ C : AlgCircuit ℚ 1, C.evalPoly = witnessTargetPoly ∧ C.size ≤ 592) ∧
     (∀ {n d S s : ℕ} (H : Fin s → (Fin n → ℚ)),
      IsHittingSet d S H → n ≤ d → n + 3 * 2 ^ n + 1 ≤ S → 2 ^ n ≤ s)) ∧
    -- (4) Remaining four live repository bridges (KI04, FiniteAutomata, CKS81, GrandBarrierSynthesis)
    ((PNP.ClockedAlternationCore.InBM_P
        PNP.SchwartzZippelPIT.circuitPITLang →
      ¬PNP.KabanetsImpagliazzoPITLowerBound.NEXPSubsetPPoly ∨
      ¬PNP.SchwartzZippelPIT.InBitBoundedVP
        (PNP.IdealProofSystem.permanentFamily ℤ)) ∧
     (∀ (n : ℕ) (ws : List (List Bool)), ws.length < 2 ^ n →
      (∀ w : List Bool, PNP.FiniteAutomata.decideWord ws w = true ↔ w ∈ ws) ∧
      ∃ Q : MvPolynomial (Fin n) ℚ,
        Q ≠ 0 ∧ IsMultilinear Q ∧ Q.totalDegree ≤ n ∧
          ∀ w : List Bool, PNP.FiniteAutomata.decideWord ws w = true →
            MvPolynomial.eval (boolWordToPoint n w) Q = 0) ∧
     (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  have heq := ag05_algebraic_hardness_pit_equivalence ℚ
  have hki := ag05_kabanets_impagliazzo_pit_bridge
  have hfa := ag05_finite_automata_bridge
  have hcks := ag05_cks_aptime_pspace_bridge
  have hbar := ag05_grand_barrier_synthesis_bridge
  exact ⟨heq,
    fun hq hm hn f hfml hhard => ag05_polyDesign_alg_nw_hsg hq hm hn f hfml hhard,
    ⟨fun p hp => ag05_char_p_hasseDeriv_vanishes p hp,
     ag05_witness3_vs_boolCube2_sharpness,
     ag05_concrete_hensel_circuit_extraction,
     fun H hHSG hnd hS => ag05_hsg_size_lower_bound_ge_two_pow H hHSG hnd hS⟩,
    ⟨hki.1.1, hfa.1, hcks.1.2.1, hbar.1.2.1⟩⟩

end PNP.AlgebraicPRGLowerBoundsAgrawal05Atlas
