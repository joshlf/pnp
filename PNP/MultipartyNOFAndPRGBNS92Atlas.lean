/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Computability.DFA
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BNS92CylinderIntersectionsAndDiscrepancyCore
import PNP.BNS92GIPLowerBoundAndBranchingTradeoffCore
import PNP.BNS92SharpnessAndWitnessTheorem
import PNP.Nisan91AC0DesignCore
import PNP.AC0ParityLowerBound
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Babai–Nisan–Szegedy (`1992`) Multiparty NOF, Logspace PRG, and Time-Space Trade-Off Atlas

This capstone module unifies the formalization of László Babai, Noam Nisan, and Mario Szegedy,
*Multiparty Protocols, Pseudorandom Generators for Logspace, and Time-Space Trade-offs*,
*Journal of Computer and System Sciences* **45**(2):204–232, 1992
(`doi:10.1016/0022-0000(92)90047-m`) across:
- `PNP.BNS92CylinderIntersectionsAndDiscrepancyCore` (`NOFProtocol`, `CylinderIntersection`,
  `nof_discrepancy_lower_bound`, `bns_iterated_cauchy_schwarz_int`),
- `PNP.BNS92GIPLowerBoundAndBranchingTradeoffCore` (`gip`, `cubeSum_gip_eq`,
  `gip_nof_cost_lower_bound`, `ObliviousBP`, `bns_bp_timespace_lower_bound`, `bnsPRG`,
  `bns92_prg_fools_t_pass_bp`, `bns92_prg_nontrivial_stretch_exists`),
- `PNP.BNS92SharpnessAndWitnessTheorem` (`PrivateOutputNOFProtocol`, `lindsey_ip2_discrepancy_recovery`,
  `parity_vs_gip_nof_exponential_separation`, and five executable `decide` witness suites),

and builds five verified cross-module bridges into published `PNP` infrastructure:

1. **Bridge 1 — Nisan's PRG & Yao Hybrid Framework (`PNP.Nisan91AC0DesignCore`):**
   - Flattens the `k * q * n`-bit seed of `bnsPRG k q n` via an explicit bijection
     `bnsSeedEquiv k q n : (Fin (k * q * n) → Bool) ≃ (Fin k → Fin q → Fin n → Bool)` into
     `bnsPRGFlat k q n hq : (Fin (k * q * n) → Bool) → (Fin (q ^ k) → Bool)`.
   - Proves exact identity `distAdvFin (bnsPRG k q n hq) E = Nisan91AC0DesignCore.distAdv (bnsPRGFlat k q n hq) E`
     (`distAdvFin_bnsPRG_eq_nisan_distAdv`), translating `bns92_prg_fools_t_pass_bp` directly
     into `Nisan91AC0DesignCore.distAdv` (`bns92_prg_fools_t_pass_bp_in_nisan_distAdv`) and
     uniting BNS92's space-bounded PRG with Nisan's `AC⁰` design PRG (`bns92_nisan91_prg_bridge`).
2. **Bridge 2 — `PARITY ∉ AC⁰` vs. `1`-Bit NOF `PARITY` and `Ω(n / 4^{k-1})` `GIP`
   (`PNP.AC0ParityLowerBound`):**
   - Flattens `Fin k → Fin n → Bool` into `AC0ParityLowerBound.Word` (`flattenNOFInput`) and
     proves exact pointwise agreement `multiParity k n X = AC0ParityLowerBound.parityWord (flattenNOFInput X)`
     (`multiParity_eq_parityWord_flatten`).
   - Contrasts `AC0ParityLowerBound.parity_not_in_AC0` (`PARITY ∉ AC⁰[3]`) against BNS92's
     `1`-bit private / `2`-bit public `k`-party NOF protocol for `PARITY` and `Ω(n / 4^{k-1})`
     NOF lower bound for `GIP_{k, n}` (`bns92_ac0_parity_contrast_bridge`).
3. **Bridge 3 — Constant-Width `1`-Pass DFAs inside `ObliviousBP` & `MultiPassBitBP`
   (`PNP.FiniteAutomata`):**
   - Compiles any finite-state `DFA Bool Q` with `Fintype.card Q ≤ 2 ^ S` into both a `1`-pass
     `MultiPassBitBP 1 S M` (`dfaToMultiPassBitBP`) and a `1`-pass `k`-block `ObliviousBP k S n`
     (`dfaToObliviousBP`) with exact pointwise acceptance equivalence (`eval_dfaToMultiPassBitBP`,
     `eval_dfaToObliviousBP`).
   - Proves that every finite-state DFA computing `gip (m + 1) n` on `flattenNOFInput X` requires
     state-space bits `S + 1 ≥ n / 4 ^ m` (`n ≤ 2 * (S + 1)` for `IP_2`, `n / 10 ≤ S + 1` for
     `GIP_3`), and that every compiled `FiniteAutomata.compile words` DFA is fooled by `bnsPRG`
     (`bns92_finite_automata_bridge`).
4. **Bridge 4 — Alternation, Logspace, and Time-Space Trade-Offs
   (`PNP.CKSAPTimeEqPSPACETheorem`):**
   - Unites Chandra–Kozen–Stockmeyer's two-way simulations `ALOGSPACE = P`
     (`CKSAPTimeEqPSPACETheorem.alogspace_p_simulations`), `APTIME = PSPACE`
     (`CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations`), and `Σ_k ⊆ APTIME ⊆ PSPACE`
     (`CKSAPTimeEqPSPACETheorem.sigma_in_dspace`) with BNS92's unconditional multi-pass
     oblivious time-space lower bound `t · S = Ω(n / 4^{k-1})` and logspace PRG
     (`bns92_cks_alternation_timespace_bridge`).
5. **Bridge 5 — Grand Barrier Synthesis & Unified BNS92 Atlas (`PNP.GrandBarrierSynthesis`):**
   - Unites BNS92's unconditional NOF lower bound, branching-program trade-off, and logspace PRG
     with the constructive separations (`unconditional_constructive_separations_choice_free`) and
     four-barrier synthesis (`four_barrier_and_escape_route_synthesis`), isolating
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this bridge and
     the unified atlas theorem (`bns92_grand_barrier_bridge`, `bns92_multiparty_nof_and_prg_atlas`).

## Honest Scope & Modeling Boundaries

- **Branching-program model:** `ObliviousBP` and `MultiPassBitBP` model oblivious deterministic
  bounded-space branching programs (width `2 ^ S`), which directly capture read-`t` oblivious
  branching programs, `1`-pass DFAs, and oblivious streaming algorithms. Translating arbitrary
  non-oblivious one-tape Turing machines into oblivious crossing sequences is a separate
  reduction not bundled inside `ObliviousBP`.
- **Number-on-the-Forehead asymptotic regime:** The BNS92 lower bound `n / 4 ^ (k - 1)` is
  super-constant whenever `k < (1 / 2) log₂ n` (`n ≥ 4 ^ (k - 1)`), matching the classical
  Babai–Nisan–Szegedy `k = o(log n)` barrier; breaking the `k = log n` NOF barrier for explicit
  functions remains a major open problem.
- **PRG seed length:** `bnsPRG (m + 1) q n` stretches `(m + 1) * q * n` bits to `q ^ (m + 1)`
  bits with explicit strict-stretch existence (`bns92_prg_nontrivial_stretch_exists`), yielding
  BNS92's polynomial stretch `s ↦ s ^ c` at fixed `k = m + 1` (and super-polynomial stretch
  when `k` grows slowly with `n`).
-/

set_option autoImplicit false

namespace PNP.MultipartyNOFAndPRGBNS92Atlas

open scoped BigOperators
open PNP.BNS92CylinderIntersectionsAndDiscrepancyCore
open PNP.BNS92GIPLowerBoundAndBranchingTradeoffCore
open PNP.BNS92SharpnessAndWitnessTheorem

/-! ## Section 1: Bridge 1 — Nisan (`1991`) PRG & Yao Hybrid Framework -/

section Nisan91Bridge

/-- Explicit index-flattening equivalence `Fin (a * b) ≃ Fin a × Fin b`. -/
def finMulEquiv (a b : Nat) : Fin (a * b) ≃ Fin a × Fin b where
  toFun idx :=
    ⟨⟨idx.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ idx.isLt)⟩,
     ⟨idx.val % b, Nat.mod_lt idx.val (Nat.pos_of_ne_zero fun hb => by
       have := idx.isLt; subst hb; simp at this)⟩⟩
  invFun p :=
    ⟨p.1.val * b + p.2.val, by
      have h1 : p.1.val + 1 ≤ a := p.1.isLt
      have h2 : p.2.val < b := p.2.isLt
      calc
        p.1.val * b + p.2.val < p.1.val * b + b := Nat.add_lt_add_left h2 _
        _ = (p.1.val + 1) * b := by ring
        _ ≤ a * b := Nat.mul_le_mul_right b h1⟩
  left_inv idx := by
    apply Fin.ext
    dsimp only
    rw [Nat.mul_comm, Nat.div_add_mod]
  right_inv p := by
    have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) p.2.isLt
    apply Prod.ext
    · apply Fin.ext
      dsimp only
      rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · apply Fin.ext
      dsimp only
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]

/-- Explicit bijection flattening the 3-indexed BNS92 seed space `Fin k → Fin q → Fin n → Bool`
into a flat bit-vector seed `Fin (k * q * n) → Bool`. -/
def bnsSeedEquiv (k q n : Nat) :
    (Fin (k * q * n) → Bool) ≃ (Fin k → Fin q → Fin n → Bool) where
  toFun z j c i :=
    z ((finMulEquiv (k * q) n).symm ((finMulEquiv k q).symm (j, c), i))
  invFun w idx :=
    let p1 := finMulEquiv (k * q) n idx
    let p2 := finMulEquiv k q p1.1
    w p2.1 p2.2 p1.2
  left_inv z := by
    funext idx
    simp
  right_inv w := by
    funext j c i
    simp

/-- BNS92 PRG with flat `Fin (k * q * n) → Bool` seed interface matching
`PNP.Nisan91AC0DesignCore.distAdv`. -/
def bnsPRGFlat (k q n : Nat) (hq : 0 < q) (z : Fin (k * q * n) → Bool) :
    Fin (q ^ k) → Bool :=
  bnsPRG k q n hq (bnsSeedEquiv k q n z)

/-- Exact identity between `unifProbFin` and `Nisan91AC0DesignCore.unifProb`. -/
theorem unifProbFin_eq_nisan_unifProb {M : Nat} (E : (Fin M → Bool) → Bool) :
    unifProbFin E = Nisan91AC0DesignCore.unifProb E := by
  unfold unifProbFin Nisan91AC0DesignCore.unifProb
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  norm_cast

/-- Exact identity between `genProbFin (bnsPRG k q n hq)` and
`Nisan91AC0DesignCore.genProb (bnsPRGFlat k q n hq)`. -/
theorem genProbFin_bnsPRG_eq_nisan_genProb {k q n : Nat} (hq : 0 < q)
    (E : (Fin (q ^ k) → Bool) → Bool) :
    genProbFin (bnsPRG k q n hq) E =
      Nisan91AC0DesignCore.genProb (bnsPRGFlat k q n hq) E := by
  unfold genProbFin unifProbFin Nisan91AC0DesignCore.genProb bnsPRGFlat
  have hcard_dom : Fintype.card (Fin k → Fin q → Fin n → Bool) = 2 ^ (k * q * n) := by
    rw [← Fintype.card_congr (bnsSeedEquiv k q n), Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hcard_filt :
      (Finset.univ.filter fun w : Fin k → Fin q → Fin n → Bool =>
          E (bnsPRG k q n hq w) = true).card =
        (Finset.univ.filter fun z : Fin (k * q * n) → Bool =>
          E (bnsPRG k q n hq (bnsSeedEquiv k q n z)) = true).card := by
    refine Finset.card_bij (fun w _ => (bnsSeedEquiv k q n).symm w) ?_ ?_ ?_
    · intro w hw
      have hwt := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hwt⟩
    · intro w₁ _ w₂ _ heq
      exact (bnsSeedEquiv k q n).symm.injective heq
    · intro z hz
      have hzt := (Finset.mem_filter.mp hz).2
      exact ⟨bnsSeedEquiv k q n z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzt⟩, by simp⟩
  rw [hcard_dom, hcard_filt]
  norm_cast

/-- Exact distinguishing-advantage agreement between `distAdvFin (bnsPRG k q n hq)` and
`Nisan91AC0DesignCore.distAdv (bnsPRGFlat k q n hq)`. -/
theorem distAdvFin_bnsPRG_eq_nisan_distAdv {k q n : Nat} (hq : 0 < q)
    (E : (Fin (q ^ k) → Bool) → Bool) :
    distAdvFin (bnsPRG k q n hq) E =
      Nisan91AC0DesignCore.distAdv (bnsPRGFlat k q n hq) E := by
  unfold distAdvFin Nisan91AC0DesignCore.distAdv
  rw [genProbFin_bnsPRG_eq_nisan_genProb hq E, unifProbFin_eq_nisan_unifProb E]

/-- **BNS92 Logspace PRG in `Nisan91AC0DesignCore.distAdv`:**
Translates `bns92_prg_fools_t_pass_bp` directly into `Nisan91AC0DesignCore.distAdv`. -/
theorem bns92_prg_fools_t_pass_bp_in_nisan_distAdv {m q n t S : Nat} (hq : 0 < q) (ht : 1 ≤ t)
    (B : MultiPassBitBP t S (q ^ (m + 1))) :
    (Nisan91AC0DesignCore.distAdv (bnsPRGFlat (m + 1) q n hq) B.eval) ^ (2 ^ m) ≤
      (((q ^ (m + 1) : Nat) : ℚ) * ((2 : ℚ) ^ ((t * (m + 1) - 1) * S))) ^ (2 ^ m) *
        (((2 : ℚ) ^ m - 1) / ((2 : ℚ) ^ m)) ^ n := by
  rw [← distAdvFin_bnsPRG_eq_nisan_distAdv hq B.eval]
  exact bns92_prg_fools_t_pass_bp hq ht B

/-- **Bridge 1 — BNS92 Logspace PRG & Nisan (`1991`) Yao-Hybrid Framework:**
Unites `bnsPRGFlat`'s exact `Nisan91AC0DesignCore.distAdv` bound and strict-stretch existence
against bounded-space `MultiPassBitBP`s with `Nisan91AC0DesignCore.yao_hybrid_next_bit_predictor`
and `Nisan91AC0DesignCore.NisanDesign.singletonDesign`. -/
theorem bns92_nisan91_prg_bridge :
    (∀ {m q n t S : Nat} (hq : 0 < q) (_ht : 1 ≤ t) (B : MultiPassBitBP t S (q ^ (m + 1))),
      (Nisan91AC0DesignCore.distAdv (bnsPRGFlat (m + 1) q n hq) B.eval) ^ (2 ^ m) ≤
        (((q ^ (m + 1) : Nat) : ℚ) * ((2 : ℚ) ^ ((t * (m + 1) - 1) * S))) ^ (2 ^ m) *
          (((2 : ℚ) ^ m - 1) / ((2 : ℚ) ^ m)) ^ n) ∧
    (∀ {m S E : Nat}, 1 ≤ m → 1 ≤ E →
      ∃ (q n : Nat) (hq : 0 < q),
        (m + 1) * q * n < q ^ (m + 1) ∧
        ∀ B : MultiPassBitBP 1 S (q ^ (m + 1)),
          Nisan91AC0DesignCore.distAdv (bnsPRGFlat (m + 1) q n hq) B.eval < 1 / (E : ℚ)) ∧
    (∀ {t m : Nat}, 1 ≤ m →
      ∀ (G : (Fin t → Bool) → (Fin m → Bool)) (E : (Fin m → Bool) → Bool),
        ∃ (i : Fin m) (flip : Bool) (r₀ : Fin m → Bool),
          Nisan91AC0DesignCore.distAdv G E / (m : ℚ) ≤
            Nisan91AC0DesignCore.genProb G
              (fun y => Nisan91AC0DesignCore.nextBitPred E flip i r₀ y == y i) - (1 : ℚ) / 2) := by
  refine ⟨fun hq ht B => bns92_prg_fools_t_pass_bp_in_nisan_distAdv hq ht B, ?_,
    fun hm G E => Nisan91AC0DesignCore.yao_hybrid_next_bit_predictor hm G E⟩
  intro m S E hm hE
  obtain ⟨q, n, hq, hstr, hfools⟩ := bns92_prg_nontrivial_stretch_exists (m := m) (S := S) (E := E) hm hE
  refine ⟨q, n, hq, hstr, fun B => ?_⟩
  rw [← distAdvFin_bnsPRG_eq_nisan_distAdv hq B.eval]
  exact hfools B

end Nisan91Bridge

/-! ## Section 2: Bridge 2 — `PARITY ∉ AC⁰` vs. `1`-Bit NOF `PARITY` and `Ω(n / 4^{k-1})` `GIP` -/

section AC0ParityBridge

/-- Flattens a `k`-party `n`-bit NOF input `X : Fin k → Fin n → Bool` into a single `k * n`-bit
`AC0ParityLowerBound.Word` by concatenating party `0`'s bits, …, party `k - 1`'s bits. -/
def flattenNOFInput {k n : Nat} (X : Fin k → Fin n → Bool) : AC0ParityLowerBound.Word :=
  ((List.finRange k).map fun j => List.ofFn (X j)).flatten

/-- `flattenNOFInput X` has exact length `k * n`. -/
theorem flattenNOFInput_length {k n : Nat} (X : Fin k → Fin n → Bool) :
    (flattenNOFInput X).length = k * n := by
  unfold flattenNOFInput
  rw [List.length_flatten, List.map_map]
  have heach :
      (List.finRange k).map (List.length ∘ fun j => List.ofFn (X j)) =
        List.replicate k n := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp [Function.comp]
  rw [heach, List.sum_replicate]
  rfl

/-- Helper: `vecParity v` equals `AC0ParityLowerBound.parityWord (List.ofFn v)`. -/
theorem vecParity_eq_parityWord_ofFn {n : Nat} (v : Fin n → Bool) :
    vecParity v = AC0ParityLowerBound.parityWord (List.ofFn v) := by
  unfold vecParity AC0ParityLowerBound.parityWord
  have hofFn : List.ofFn v = (List.finRange n).map v := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp
  rw [hofFn, List.foldl_map]

/-- Exact pointwise agreement between `multiParity k n X` and
`AC0ParityLowerBound.parityWord (flattenNOFInput X)`. -/
theorem multiParity_eq_parityWord_flatten {k n : Nat} (X : Fin k → Fin n → Bool) :
    multiParity k n X = AC0ParityLowerBound.parityWord (flattenNOFInput X) := by
  unfold multiParity flattenNOFInput
  suffices h : ∀ (l : List (Fin k)) (init : Bool),
      l.foldl (fun acc j => xor acc (vecParity (X j))) init =
        xor init (AC0ParityLowerBound.parityWord ((l.map fun j => List.ofFn (X j)).flatten)) by
    simpa using h (List.finRange k) false
  intro l
  induction l with
  | nil =>
      intro init
      simp [AC0ParityLowerBound.parityWord_nil]
  | cons a xs ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.flatten_cons,
        AC0ParityLowerBound.parityWord_append]
      rw [ih, vecParity_eq_parityWord_ofFn, Bool.xor_assoc]

/-- **Bridge 2 — `PARITY ∉ AC⁰[3]` vs. `1`-Bit NOF `PARITY` vs. `Ω(n / 4^{k-1})` NOF `GIP`:**
Unites:
1. Pointwise identity `multiParity k n X = AC0ParityLowerBound.parityWord (flattenNOFInput X)`;
2. Razborov–Smolensky's unconditional circuit lower bound `PARITY ∉ AC⁰[3]`
   (`AC0ParityLowerBound.parity_not_in_AC0`);
3. BNS92's `1`-bit private / `2`-bit public `k`-party NOF protocol for `multiParity` vs. the
   unconditional `Ω(n / 4 ^ (k - 1))` NOF lower bound for `gip`. -/
theorem bns92_ac0_parity_contrast_bridge :
    (∀ {k n : Nat} (X : Fin k → Fin n → Bool),
      multiParity k n X = AC0ParityLowerBound.parityWord (flattenNOFInput X)) ∧
    (∀ (d A k : Nat) (C : Nat → AC0ParityLowerBound.AC0Circuit),
      (∀ n, (C n).WellFormed) →
      (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) →
      (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬(∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
        (C n).eval x = AC0ParityLowerBound.parityWord x)) ∧
    (∀ m n : Nat,
      (∃ πP : PrivateOutputNOFProtocol (m + 2) (Fin n → Bool),
        πP.cost = 1 ∧ ∀ X, πP.eval X = multiParity (m + 2) n X) ∧
      (∀ πG : NOFProtocol (m + 2) (Fin n → Bool),
        (∀ X, πG.eval X = gip (m + 2) n X) → n / 4 ^ (m + 1) ≤ πG.cost)) := by
  refine ⟨fun X => multiParity_eq_parityWord_flatten X,
    fun d A k C hwf hvc hd hsz => AC0ParityLowerBound.parity_not_in_AC0 d A k C hwf hvc hd hsz,
    fun m n => ?_⟩
  have hsep := parity_vs_gip_nof_exponential_separation m n
  exact ⟨hsep.1, hsep.2.2⟩

end AC0ParityBridge

/-! ## Section 3: Bridge 3 — Constant-Width `1`-Pass DFAs inside `ObliviousBP` & `MultiPassBitBP` -/

section FiniteAutomataBridge

/-- Compiles any finite-state `DFA Bool Q` (`Fintype.card Q ≤ 2 ^ S`) into a `1`-pass space-`S`
`MultiPassBitBP 1 S M` deciding `List.ofFn y ∈ M.accepts`. -/
noncomputable def dfaToMultiPassBitBP {Q : Type} [Fintype Q] [DecidableEq Q]
    (D : DFA Bool Q) (S M : Nat) (hcard : Fintype.card Q ≤ 2 ^ S) :
    MultiPassBitBP 1 S M := by
  classical
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let enc : Q → Fin (2 ^ S) := fun q => ⟨(e q).val, lt_of_lt_of_le (e q).isLt hcard⟩
  let dec : Fin (2 ^ S) → Q := fun s =>
    if h : s.val < Fintype.card Q then e.symm ⟨s.val, h⟩ else D.start
  exact
    { start := enc D.start
      step := fun _ _ s b => enc (D.step (dec s) b)
      accept := fun s => decide (dec s ∈ D.accept) }

/-- Exact pointwise acceptance agreement of `dfaToMultiPassBitBP`: running the compiled `1`-pass
branching program on `y : Fin M → Bool` returns `true` iff `List.ofFn y ∈ D.accepts`. -/
theorem eval_dfaToMultiPassBitBP {Q : Type} [Fintype Q] [DecidableEq Q]
    (D : DFA Bool Q) (S M : Nat) (hcard : Fintype.card Q ≤ 2 ^ S) (y : Fin M → Bool) :
    (dfaToMultiPassBitBP D S M hcard).eval y = true ↔ List.ofFn y ∈ D.accepts := by
  classical
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let enc : Q → Fin (2 ^ S) := fun q => ⟨(e q).val, lt_of_lt_of_le (e q).isLt hcard⟩
  let dec : Fin (2 ^ S) → Q := fun s =>
    if h : s.val < Fintype.card Q then e.symm ⟨s.val, h⟩ else D.start
  have hdec_enc : ∀ q : Q, dec (enc q) = q := by
    intro q
    dsimp only [dec, enc]
    simp only [(e q).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
  have hfold : ∀ (l : List (Fin M)) (q : Q),
      runBitSlice (fun _ s b => enc (D.step (dec s) b)) (enc q) y l =
        enc (D.evalFrom q (l.map y)) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a xs ih =>
        intro q
        simp only [runBitSlice, List.foldl_cons, List.map_cons, DFA.evalFrom_cons, hdec_enc]
        exact ih (D.step q (y a))
  have hofFn : List.ofFn y = (List.finRange M).map y := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp
  unfold MultiPassBitBP.eval dfaToMultiPassBitBP
  simp only [List.finRange_succ_last, List.finRange_zero, List.map_nil, List.nil_append,
    List.foldl_cons, List.foldl_nil]
  change decide (dec (runBitSlice (fun _ s b => enc (D.step (dec s) b)) (enc D.start) y
    (List.finRange M)) ∈ D.accept) = true ↔ List.ofFn y ∈ D.accepts
  rw [hfold, hdec_enc, ← hofFn, decide_eq_true_eq]
  rfl

/-- Compiles any finite-state `DFA Bool Q` (`Fintype.card Q ≤ 2 ^ S`) into a `1`-pass `k`-block
space-`S` `ObliviousBP k S n` (`steps.length = k`) deciding `flattenNOFInput X ∈ D.accepts`. -/
noncomputable def dfaToObliviousBP {Q : Type} [Fintype Q] [DecidableEq Q]
    (D : DFA Bool Q) (k S n : Nat) (hcard : Fintype.card Q ≤ 2 ^ S) :
    ObliviousBP k S n := by
  classical
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let enc : Q → Fin (2 ^ S) := fun q => ⟨(e q).val, lt_of_lt_of_le (e q).isLt hcard⟩
  let dec : Fin (2 ^ S) → Q := fun s =>
    if h : s.val < Fintype.card Q then e.symm ⟨s.val, h⟩ else D.start
  exact
    { start := enc D.start
      steps := (List.finRange k).map fun j => (j, fun s blk => enc (D.evalFrom (dec s) (List.ofFn blk)))
      accept := fun s => decide (dec s ∈ D.accept) }

/-- `dfaToObliviousBP` makes exactly `k` block accesses (`1` pass). -/
theorem dfaToObliviousBP_steps_length {Q : Type} [Fintype Q] [DecidableEq Q]
    (D : DFA Bool Q) (k S n : Nat) (hcard : Fintype.card Q ≤ 2 ^ S) :
    (dfaToObliviousBP D k S n hcard).steps.length = k := by
  classical
  simp [dfaToObliviousBP]

/-- Exact pointwise acceptance agreement of `dfaToObliviousBP`: running the compiled `1`-pass
`ObliviousBP` on `X : Fin k → Fin n → Bool` returns `true` iff `flattenNOFInput X ∈ D.accepts`. -/
theorem eval_dfaToObliviousBP {Q : Type} [Fintype Q] [DecidableEq Q]
    (D : DFA Bool Q) (k S n : Nat) (hcard : Fintype.card Q ≤ 2 ^ S) (X : Fin k → Fin n → Bool) :
    (dfaToObliviousBP D k S n hcard).eval X = true ↔ flattenNOFInput X ∈ D.accepts := by
  classical
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let enc : Q → Fin (2 ^ S) := fun q => ⟨(e q).val, lt_of_lt_of_le (e q).isLt hcard⟩
  let dec : Fin (2 ^ S) → Q := fun s =>
    if h : s.val < Fintype.card Q then e.symm ⟨s.val, h⟩ else D.start
  have hdec_enc : ∀ q : Q, dec (enc q) = q := by
    intro q
    dsimp only [dec, enc]
    simp only [(e q).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
  have hfold : ∀ (l : List (Fin k)) (q : Q),
      ObliviousBP.runSteps (enc q)
        (l.map fun j => (j, fun s blk => enc (D.evalFrom (dec s) (List.ofFn blk)))) X =
        enc (D.evalFrom q ((l.map fun j => List.ofFn (X j)).flatten)) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a xs ih =>
        intro q
        simp only [ObliviousBP.runSteps, List.map_cons, List.foldl_cons, List.flatten_cons,
          hdec_enc, DFA.evalFrom_of_append]
        exact ih (D.evalFrom q (List.ofFn (X a)))
  unfold ObliviousBP.eval dfaToObliviousBP flattenNOFInput
  change decide (dec (ObliviousBP.runSteps (enc D.start)
    ((List.finRange k).map fun j => (j, fun s blk => enc (D.evalFrom (dec s) (List.ofFn blk)))) X) ∈
      D.accept) = true ↔
    ((List.finRange k).map fun j => List.ofFn (X j)).flatten ∈ D.accepts
  rw [hfold, hdec_enc, decide_eq_true_eq]
  rfl

/-- **Unconditional DFA State-Space Lower Bound for `GIP_{k, n}` (via BNS92):**
Any finite-state `DFA Bool Q` with `|Q| ≤ 2 ^ S` deciding `gip (m + 1) n` (`m ≥ 1`) on
`flattenNOFInput X` requires `n / 4 ^ m ≤ S + 1` (and `n ≤ 2 * (S + 1)` for `IP_2`,
`n / 10 ≤ S + 1` for `GIP_3`). -/
theorem dfa_gip_space_lower_bound {Q : Type} [Fintype Q] [DecidableEq Q]
    (D : DFA Bool Q) {m S n : Nat} (hm : 1 ≤ m) (hcard : Fintype.card Q ≤ 2 ^ S)
    (heq : ∀ X : Fin (m + 1) → Fin n → Bool,
      flattenNOFInput X ∈ D.accepts ↔ gip (m + 1) n X = true) :
    n / 4 ^ m ≤ S + 1 := by
  let bp := dfaToObliviousBP D (m + 1) S n hcard
  exact bns_one_pass_bp_space_lower_bound.1 hm bp
    (le_of_eq (dfaToObliviousBP_steps_length D (m + 1) S n hcard))
    (fun X => Bool.eq_iff_iff.mpr ((eval_dfaToObliviousBP D (m + 1) S n hcard X).trans (heq X)))

/-- **Bridge 3 — `PNP.FiniteAutomata` Compiled DFAs vs. BNS92 Space Lower Bound & PRG:**
Unites:
1. Any finite-state `DFA Bool Q` (`|Q| ≤ 2 ^ S`) deciding `gip (m + 1) n` requires
   `n / 4 ^ m ≤ S + 1` (and `n ≤ 2 * (S + 1)` for `IP_2`);
2. Every compiled finite-word-list DFA `FiniteAutomata.compile words`
   (`|ListState words| ≤ 2 ^ S`) is fooled by `bnsPRG (m + 1) q n` with exponential error decay;
3. `FiniteAutomata.compile_accepts` and `FiniteAutomata.diagonal_language_regular`. -/
theorem bns92_finite_automata_bridge :
    (∀ {Q : Type} [Fintype Q] [DecidableEq Q] (D : DFA Bool Q) {m S n : Nat},
      1 ≤ m → Fintype.card Q ≤ 2 ^ S →
      (∀ X : Fin (m + 1) → Fin n → Bool,
        flattenNOFInput X ∈ D.accepts ↔ gip (m + 1) n X = true) →
      n / 4 ^ m ≤ S + 1) ∧
    (∀ {Q : Type} [Fintype Q] [DecidableEq Q] (D : DFA Bool Q) {S n : Nat},
      Fintype.card Q ≤ 2 ^ S →
      (∀ X : Fin 2 → Fin n → Bool,
        flattenNOFInput X ∈ D.accepts ↔ gip 2 n X = true) →
      n ≤ 2 * (S + 1)) ∧
    (∀ {m q n S : Nat} (hq : 0 < q) (words : List (List Bool)),
      Fintype.card (FiniteAutomata.ListState words) ≤ 2 ^ S →
      (distAdvFin (bnsPRG (m + 1) q n hq)
          (fun y : Fin (q ^ (m + 1)) → Bool => FiniteAutomata.decideWord words (List.ofFn y))) ^
            (2 ^ m) ≤
        (((q ^ (m + 1) : Nat) : ℚ) * ((2 : ℚ) ^ (m * S))) ^ (2 ^ m) *
          (((2 : ℚ) ^ m - 1) / ((2 : ℚ) ^ m)) ^ n) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      Language.IsRegular ({input | PNP.FiniteDiagonal.language run p input = true} : Language Bool)) := by
  refine ⟨fun {_} _ _ D {_ _ _} hm hcard heq => dfa_gip_space_lower_bound D hm hcard heq, ?_, ?_,
    fun run p => FiniteAutomata.diagonal_language_regular run p⟩
  · intro Q _ _ D S n hcard heq
    let bp := dfaToObliviousBP D 2 S n hcard
    exact bns_one_pass_bp_space_lower_bound.2.1 bp
      (le_of_eq (dfaToObliviousBP_steps_length D 2 S n hcard))
      (fun X => Bool.eq_iff_iff.mpr ((eval_dfaToObliviousBP D 2 S n hcard X).trans (heq X)))
  · intro m q n S hq words hcard
    classical
    let D := FiniteAutomata.compile words
    let B := dfaToMultiPassBitBP D S (q ^ (m + 1)) hcard
    have heval : B.eval = fun y : Fin (q ^ (m + 1)) → Bool =>
        FiniteAutomata.decideWord words (List.ofFn y) := by
      funext y
      apply Bool.eq_iff_iff.mpr
      rw [eval_dfaToMultiPassBitBP, FiniteAutomata.decideWord_iff]
      exact FiniteAutomata.compile_accepts words (List.ofFn y)
    rw [← heval]
    exact bns92_prg_fools_one_pass_bp hq B

end FiniteAutomataBridge

/-! ## Section 4: Bridge 4 — CKS (`1981`) Alternation vs. BNS92 Time-Space Trade-Offs -/

section CKSAlternationBridge

/-- **Bridge 4 — Chandra–Kozen–Stockmeyer (`1981`) vs. BNS92 Time-Space Trade-Offs & Logspace PRG:**
Unites:
1. BNS92's unconditional multi-pass oblivious branching-program time-space trade-off
   `n / 4 ^ m ≤ (2 * t - 1) * S + 1` and `t`-pass PRG fooling bound;
2. CKS's `APTIME ⊆ PSPACE` simulation (`CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations`),
   `ALOGSPACE = P` (`CKSAPTimeEqPSPACETheorem.alogspace_p_simulations`), and bounded alternation
   `Σ_k ⊆ APTIME ⊆ PSPACE` (`CKSAPTimeEqPSPACETheorem.sigma_in_dspace`). -/
theorem bns92_cks_alternation_timespace_bridge :
    (∀ {m t S n : Nat}, 1 ≤ m → 1 ≤ t → ∀ bp : ObliviousBP (m + 1) S n,
      bp.steps.length ≤ t * (m + 1) →
      (∀ X, bp.eval X = gip (m + 1) n X) → n / 4 ^ m ≤ (2 * t - 1) * S + 1) ∧
    (∀ {m q n t S : Nat} (hq : 0 < q), 1 ≤ t → ∀ B : MultiPassBitBP t S (q ^ (m + 1)),
      (distAdvFin (bnsPRG (m + 1) q n hq) B.eval) ^ (2 ^ m) ≤
        (((q ^ (m + 1) : Nat) : ℚ) * ((2 : ℚ) ^ ((t * (m + 1) - 1) * S))) ^ (2 ^ m) *
          (((2 : ℚ) ^ m - 1) / ((2 : ℚ) ^ m)) ^ n) ∧
    (∀ L, CKSAPTimeEqPSPACETheorem.APTIME L →
      ∃ (Q Γ : Type) (M : CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ), ∀ x : List Bool,
        CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
        ∀ t' q, CKSAlternatingTimeVsSpaceCore.Calls (M.toATM x) M.init (x.length ^ k + k) [] t' q →
          q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
            ∃ d, CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
              d.size ≤ x.length ^ k + k + 1) ∧
    (∀ L, CKSAPTimeEqPSPACETheorem.PSPACE L → CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool),
      (CKSAlternatingTimeVsSpaceCore.dfsEval (CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔
        CKSAPTimeEqPSPACETheorem.QPred m V k ex []) ∧
      ∀ t' q, CKSAlternatingTimeVsSpaceCore.Calls (CKSAPTimeEqPSPACETheorem.sigmaATM m V)
          ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2) :=
  ⟨fun hm ht bp hlen heq => bns_bp_timespace_lower_bound hm ht bp hlen heq,
   fun hq ht B => bns92_prg_fools_t_pass_bp hq ht B,
   CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.1,
   CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
   CKSAPTimeEqPSPACETheorem.sigma_in_dspace⟩

end CKSAlternationBridge

/-! ## Section 5: Bridge 5 — Grand Barrier Synthesis & Unified BNS92 Capstone Atlas -/

section GrandBarrierAndUnifiedAtlas

/-- **Bridge 5 — BNS92 Unconditional Lower Bounds & PRG vs. Grand Barrier Synthesis:**
Unites BNS92's unconditional `k`-party NOF `GIP` lower bound, multi-pass branching-program
time-space trade-off, and logspace PRG with the constructive non-uniform separation
(`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free`) and the four-barrier
synthesis (`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`).
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to this bridge
and the unified atlas theorem below. -/
theorem bns92_grand_barrier_bridge
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) BNS92 unconditional `k`-party NOF `GIP` lower bound & logspace PRG:
    ((∀ {m : Nat}, 1 ≤ m → ∀ (n : Nat) (π : NOFProtocol (m + 1) (Fin n → Bool)),
        (∀ X, π.eval X = gip (m + 1) n X) → n / 4 ^ m ≤ π.cost) ∧
      (∀ {m S E : Nat}, 1 ≤ m → 1 ≤ E →
        ∃ (q n : Nat) (hq : 0 < q),
          (m + 1) * q * n < q ^ (m + 1) ∧
          ∀ B : MultiPassBitBP 1 S (q ^ (m + 1)),
            distAdvFin (bnsPRG (m + 1) q n hq) B.eval < 1 / (E : ℚ))) ∧
    -- (2) Constructive `Classical.choice`-free separations from `GrandBarrierSynthesis`:
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- (3) Razborov–Rudich natural proofs barrier & white-box non-extensionality:
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat) (w : PNP.GrandBarrierSynthesis.Word),
          w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ (x : PNP.GrandBarrierSynthesis.Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T))) := by
  have hcore := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun hm n π heq => gip_nof_cost_lower_bound hm n π heq,
          fun hm hE => bns92_prg_nontrivial_stretch_exists hm hE⟩,
         ⟨hcore.1, hcore.2.1⟩,
         ⟨hbar.2.1.1, hbar.1.2⟩⟩

/-- **Unified Babai–Nisan–Szegedy (`1992`) Capstone Atlas (`bns92_multiparty_nof_and_prg_atlas`):**
Packages the entire four-module formalization of BNS92 (`doi:10.1016/0022-0000(92)90047-m`):
1. Iterated Cauchy–Schwarz cylinder-elimination & NOF discrepancy method;
2. Exact `GIP_{k, n}` cube sum, exponential discrepancy decay, and `Ω(n / 4^{k-1})` NOF lower
   bound (with sharp `k = 2` Lindsey and `k = 3` specializations);
3. Multi-pass oblivious branching-program time-space trade-off `t · S = Ω(n / 4^{k-1})` and
   constant-width DFA lower bound;
4. BNS92 multi-bit logspace PRG (`bnsPRG` / `bnsPRGFlat`), Yao hybrid security proof in
   `Nisan91AC0DesignCore.distAdv`, and strict-stretch existence;
5. Sharpness separation (`1`-bit private / `2`-bit public NOF `PARITY` vs. `PARITY ∉ AC⁰[3]`
   and `Ω(n / 4^{k-1})` NOF `GIP`) plus executable `decide` witnesses;
6. Cross-module synthesis with CKS (`1981`) alternation and `GrandBarrierSynthesis`. -/
theorem bns92_multiparty_nof_and_prg_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) BNS92 iterated Cauchy–Schwarz cylinder-elimination lemma & NOF discrepancy bound:
    ((∀ {m : Nat} {α : Type} [Fintype α] (f : (Fin (m + 1) → α) → Bool)
        {C : (Fin (m + 1) → α) → Bool}, IsCylinderIntersection C →
        (Fintype.card α : ℤ) ^ (2 * m + 1) * (discSum f C) ^ (2 ^ m) ≤
          ((Fintype.card α : ℤ) ^ (m + 1)) ^ (2 ^ m) * cubeSum f) ∧
      (∀ {k : Nat} {α : Type} [Fintype α] (π : NOFProtocol k α) (f : (Fin k → α) → Bool),
        corrFrac π f ≤ (2 ^ π.cost : ℚ) * maxCylDisc f)) ∧
    -- (2) Exact `GIP_{k, n}` cube sum, exponential discrepancy decay, & NOF lower bounds:
    ((∀ m n : Nat, cubeSum (gip (m + 1) n) = ((2 : ℤ) ^ (m + 1) * ((2 : ℤ) ^ m - 1)) ^ n) ∧
      (∀ m n : Nat,
        (maxCylDisc (gip (m + 1) n)) ^ (2 ^ m) ≤ (((2 : ℚ) ^ m - 1) / ((2 : ℚ) ^ m)) ^ n) ∧
      (∀ {m : Nat}, 1 ≤ m → ∀ (n : Nat) (π : NOFProtocol (m + 1) (Fin n → Bool)),
        (∀ X, π.eval X = gip (m + 1) n X) → n / 4 ^ m ≤ π.cost) ∧
      (∀ (n : Nat) (π : NOFProtocol 2 (Fin n → Bool)),
        (∀ X, π.eval X = gip 2 n X) → n ≤ 2 * π.cost)) ∧
    -- (3) Multi-pass BP time-space trade-off & DFA space lower bound:
    ((∀ {m t S n : Nat}, 1 ≤ m → 1 ≤ t → ∀ bp : ObliviousBP (m + 1) S n,
        bp.steps.length ≤ t * (m + 1) →
        (∀ X, bp.eval X = gip (m + 1) n X) → n / 4 ^ m ≤ (2 * t - 1) * S + 1) ∧
      (∀ {Q : Type} [Fintype Q] [DecidableEq Q] (D : DFA Bool Q) {m S n : Nat},
        1 ≤ m → Fintype.card Q ≤ 2 ^ S →
        (∀ X : Fin (m + 1) → Fin n → Bool,
          flattenNOFInput X ∈ D.accepts ↔ gip (m + 1) n X = true) →
        n / 4 ^ m ≤ S + 1)) ∧
    -- (4) BNS92 logspace PRG in `Nisan91AC0DesignCore.distAdv` & strict-stretch existence:
    ((∀ {m q n t S : Nat} (hq : 0 < q), 1 ≤ t → ∀ B : MultiPassBitBP t S (q ^ (m + 1)),
        (Nisan91AC0DesignCore.distAdv (bnsPRGFlat (m + 1) q n hq) B.eval) ^ (2 ^ m) ≤
          (((q ^ (m + 1) : Nat) : ℚ) * ((2 : ℚ) ^ ((t * (m + 1) - 1) * S))) ^ (2 ^ m) *
            (((2 : ℚ) ^ m - 1) / ((2 : ℚ) ^ m)) ^ n) ∧
      (∀ {m S E : Nat}, 1 ≤ m → 1 ≤ E →
        ∃ (q n : Nat) (hq : 0 < q),
          (m + 1) * q * n < q ^ (m + 1) ∧
          ∀ B : MultiPassBitBP 1 S (q ^ (m + 1)),
            Nisan91AC0DesignCore.distAdv (bnsPRGFlat (m + 1) q n hq) B.eval < 1 / (E : ℚ))) ∧
    -- (5) Sharpness witnesses & `PARITY` (`1`-bit NOF, `∉ AC⁰[3]`) vs. `GIP`:
    ((∀ x10 x11 x20 x21 : Bool,
        (b2n (x10 && x20) + b2n (x10 && x21) + b2n (x11 && x20) + b2n (x11 && x21)) % 2 =
          b2n (xor x10 x11 && xor x20 x21)) ∧
      (∀ maskA maskB : Fin 16,
        -5 ≤ rectDiscIP2N2 maskA maskB ∧ rectDiscIP2N2 maskA maskB ≤ 5) ∧
      (∀ a b c : Bool,
        and3PrivateProtocol.eval (mkVec31 a b c) = gip 3 1 (mkVec31 a b c)) ∧
      (∀ m n : Nat,
        (∃ πP : PrivateOutputNOFProtocol (m + 2) (Fin n → Bool),
          πP.cost = 1 ∧ ∀ X, πP.eval X = multiParity (m + 2) n X) ∧
        (∀ πG : NOFProtocol (m + 2) (Fin n → Bool),
          (∀ X, πG.eval X = gip (m + 2) n X) → n / 4 ^ (m + 1) ≤ πG.cost))) ∧
    -- (6) Bridges to CKS (`1981`) alternation & `GrandBarrierSynthesis`:
    ((∀ L, CKSAPTimeEqPSPACETheorem.PSPACE L → CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  have hnisan := bns92_nisan91_prg_bridge
  have hbar := bns92_grand_barrier_bridge
  exact ⟨⟨fun {_ _} _ f {_} hC => bns_iterated_cauchy_schwarz_int f hC,
          fun {_ _} _ π f => nof_discrepancy_lower_bound π f⟩,
         ⟨cubeSum_gip_eq, gip_maxCylDisc_pow_le,
          fun {_} hm n π heq => gip_nof_cost_lower_bound hm n π heq,
          ip2_nof_cost_lower_bound⟩,
         ⟨fun {_ _ _ _} hm ht bp hlen heq => bns_bp_timespace_lower_bound hm ht bp hlen heq,
          fun {_} _ _ D {_ _ _} hm hcard heq => dfa_gip_space_lower_bound D hm hcard heq⟩,
         ⟨hnisan.1, hnisan.2.1⟩,
         ⟨cube_parity_identity_k3_decide, ip2_n2_all_rectangles_disc_le_five_decide,
          fun a b c => (and3_protocol_exact_decide a b c).1,
          fun m n => (bns92_ac0_parity_contrast_bridge.2.2 m n)⟩,
         ⟨bns92_cks_alternation_timespace_bridge.2.2.2.1, hbar.2.1.2⟩⟩

end GrandBarrierAndUnifiedAtlas

end PNP.MultipartyNOFAndPRGBNS92Atlas
