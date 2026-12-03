/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GKKRWOneWayQuantumSeparation
import PNP.DeterministicQueryLiftingCore
import PNP.GPWQueryToCommLiftingTheorem

/-!
# One-Way Quantum Communication Atlas: Gavinsky–Kempe–Kerenidis–Raz–de Wolf (2008)

This capstone atlas assembles the four-module formalization of Dmitry Gavinsky, Julia Kempe,
Iordanis Kerenidis, Ran Raz, and Ronald de Wolf, *Exponential Separation for One-Way Quantum
Communication Complexity, with Applications to Cryptography*, SIAM J. Comput. 38(5):1695–1708
(2008), `doi:10.1137/070706550` (STOC 2007, pp. 516–525), along the chain
`GKKRWHypercontractivityKKLCore` → `GKKRWHiddenMatchingQuantumCore` →
`GKKRWOneWayQuantumSeparation` → `QuantumOneWayCommGKKRW08Atlas`, and connects it to the
deterministic communication model of `PNP.DeterministicQueryLiftingCore` and the
Göös–Pitassi–Watson lifting theorem of `PNP.GPWQueryToCommLiftingTheorem`.

## Pillars

1. **Quantum protocol (`Section 1`).** Boolean Hidden Matching, the one-way quantum model with
   rank-one POVMs and Born-rule normalization, the `⌈log₂ n⌉`-qubit state
   `n^{-1/2} ∑_i (-1)^{x_i} |i⟩`, exact outcome probabilities `(1 ± (-1)^{x_u ⊕ x_v})/n`, exact
   single-copy success `1/2 + k/n`, zero error for perfect matchings, and the `13`-copy protocol
   with error at most `1/3` for `n = 64k`.
2. **Hypercontractivity and KKL (`Section 2`).** Character orthogonality, Plancherel, the
   two-point inequality, Bonami–Beckner `(2 → 2m)` hypercontractivity, and the KKL level-`k`
   inequality `L_k(A) ≤ |A|^2 (2 (2C/k + 1))^k` for sets of density at least `2^{-C}`.
3. **Classical lower bound (`Section 3`).** Exact bias Fourier identity, the fiber bound,
   matching symmetry `q_j = C(k, j)/C(n, 2j)`, the level series bound, the `79/128`
   distributional bound, and `R^{1}_{1/3}(BHM) ≥ √((n - 256)/128) - 3`.
4. **Bridges (`Section 4`).** Every `c`-bit one-way deterministic protocol is a
   `DetCommProtocol` of cost at most `c + 1` computing the same function
   (`oneWay_toDetComm_eval`, `oneWay_hasCCCost`), so exact deterministic one-way protocols for
   `BHM` inherit the lower bound (`det_one_way_bhm_lb`). The GPW lifting theorem is restated
   alongside for contrast: lifting governs two-way deterministic protocols for lifted total
   functions, while the separation here concerns one-way randomized versus quantum protocols for
   a promise problem.
5. **Grand atlas (`Section 5`, `gkkrw08_grand_atlas`).**

## Scope and honest accounting

* **Matching density.** The classical lower bound is proved for `k`-edge matchings with
  `64k ≤ n` (matching density `α = k/n ≤ 1/64`), whereas the original paper allows any constant
  `α ≤ 1/4`. The constant `64` keeps the binomial estimate `C(k, j)/C(n, 2j) ≤ (8jk/n^2)^j` and
  the geometric series elementary. For perfect matchings (`n = 2k`) the quantum protocol is
  exact, but `BHM` with perfect matchings and odd `k` has a `1`-bit classical protocol (send the
  parity of `x`), which is why the separation uses sparse matchings.
* **Promise problem.** The separation is for a partial function (promise problem); for total
  functions no exponential one-way separation is known in this setting.
* **Constants.** Quantum cost `13 ⌈log₂ n⌉` qubits for `n = 64k`; classical cost `c` with
  `n < 128 (c + 3)^2 + 256`. Both are explicit.
* **Hard distribution.** Bob's matching is drawn by a uniformly random bijection from a fixed
  vertex set, and Bob is given the bijection's matching only; protocols in the lower bound are
  arbitrary public-coin protocols on the standard input format `(M, w)`.
* **Hypercontractivity.** Proved in the `(2 → 2m)` form for even integer exponents `2m`, which
  suffices for KKL with explicit constants; the real-exponent `(1 + ρ^2 → 2)` form is not
  formalized.
* **Downstream applications.** The cryptographic consequences in the paper (quantum
  key-expansion and retrieval-game style applications) are not formalized here.
-/

set_option autoImplicit false

namespace PNP.QuantumOneWayCommGKKRW08Atlas

open PNP.GKKRWHypercontractivityKKLCore
open PNP.GKKRWHiddenMatchingQuantumCore
open PNP.GKKRWOneWayQuantumSeparation
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost HasDTDepth liftedFn)
open PNP.GPWQueryToCommLiftingTheorem (gpw_lifting_bool_fn)

/-! ## Section 1: The quantum protocol -/

/-- Pillar: outcome probabilities of any one-way quantum protocol sum to `1`. -/
theorem pillar_born_normalization {X Y : Type} (P : OneWayQuantumProtocol X Y) (x : X) (y : Y) :
    ∑ o, P.outcomeProb x y o = 1 :=
  P.outcomeProb_sum_eq_one x y

/-- Pillar: the hidden-matching protocol succeeds with probability exactly `1/2 + k/n`. -/
theorem pillar_one_copy_success {n k : ℕ} (hn : 0 < n) (x : Fin n → Bool) (y : BHMInput n k)
    (b : Bool) (hprom : BHMPromise x y b) :
    (bhmProtocol n k hn).successProb x y b = 1 / 2 + (k : ℝ) / n :=
  bhm_one_copy_success hn x y b hprom

/-- Pillar: zero error and `r` qubits for perfect matchings on `n = 2^r` vertices. -/
theorem pillar_perfect_matching (r : ℕ) :
    (∀ x y b, BHMPromise x y b →
      (bhmProtocol (2 * 2 ^ (r - 1)) (2 ^ (r - 1)) (by positivity)).successProb x y b = 1) ∧
    (bhmProtocol (2 ^ r) (2 ^ (r - 1)) (by positivity)).qubits = r := by
  refine ⟨fun x y b h => bhm_perfect_matching_zero_error (by positivity) x y b h, ?_⟩
  exact bhmProtocol_qubits_pow r _

/-- Pillar: the `t`-copy protocol errs with probability exactly `(1 - 2k/n)^t / 2`. -/
theorem pillar_amplified_success {n k : ℕ} (hn : 0 < n) (t : ℕ) (x : Fin n → Bool)
    (y : BHMInput n k) (b : Bool) (hprom : BHMPromise x y b) :
    (ampProtocol n k t hn).successProb x y b = 1 - (1 - 2 * (k : ℝ) / n) ^ t / 2 :=
  bhm_amplified_success hn t x y b hprom

/-! ## Section 2: Hypercontractivity and KKL -/

/-- Pillar: Bonami–Beckner `(2 → 2m)` hypercontractivity. -/
theorem pillar_hypercontractivity (m : ℕ) (hm : 1 ≤ m) (ρ : ℝ) (hρm : ρ ^ 2 * (2 * m - 1) ≤ 1)
    (n : ℕ) (c : (Fin n → Bool) → ℝ) :
    ∑ x, (noiseEval ρ c x) ^ (2 * m) ≤ (2 : ℝ) ^ n * (∑ s, c s ^ 2) ^ m :=
  hypercontractive_bonami_beckner m hm ρ hρm n c

/-- Pillar: the KKL level-`k` inequality. -/
theorem pillar_kkl {n : ℕ} (A : Finset (Fin n → Bool)) (k C : ℕ) (hk : 1 ≤ k)
    (hdens : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ C * A.card) :
    levelWeight A k ≤ (A.card : ℝ) ^ 2 * (2 * (2 * (C : ℝ) / k + 1)) ^ k :=
  kkl_level_k_bound A k C hk hdens

/-! ## Section 3: The classical lower bound -/

/-- Pillar: the matching-symmetry identity behind `q_j = C(k, j)/C(n, 2j)`. -/
theorem pillar_matching_symmetry {n k : ℕ} (hkn : 2 * k ≤ n) (A : Finset (Fin n → Bool))
    (v : Fin k → Bool) :
    (∑ σ : Layout n k, (∑ x ∈ A, chi v ((layoutMatching σ).parity x)) ^ 2) *
        (n.choose (2 * wt v) : ℝ) =
      (Fintype.card (Layout n k) : ℝ) * levelWeight A (2 * wt v) :=
  matching_symmetry_average hkn A v

/-- Pillar: the classical one-way lower bound. -/
theorem pillar_classical_lb (n k c : ℕ) (hk : 64 * k ≤ n)
    (hcost : HasRandOneWayCost (BHMPromise (n := n) (k := k)) c (1 / 3)) :
    ((n : ℝ) - 256) / 128 < ((c : ℝ) + 3) ^ 2 :=
  gkkrw_classical_one_way_lb_sqrt n k c hk hcost

/-! ## Section 4: Bridges to deterministic communication protocols -/

/-- Alice transmits the `c` low-order bits of `a x` (least significant first) and the protocol
continues with `cont (a x mod 2^c)`. -/
def sendBits {X Y α : Type} : ℕ → (X → ℕ) → (ℕ → DetCommProtocol X Y α) → DetCommProtocol X Y α
  | 0, _, cont => cont 0
  | c + 1, a, cont => .alice (fun x => a x % 2 == 1)
      (sendBits c (fun x => a x / 2) (fun m => cont (2 * m)))
      (sendBits c (fun x => a x / 2) (fun m => cont (2 * m + 1)))

/-- Bit transmission is faithful: if `a x < 2^c`, the protocol continues with `cont (a x)`. -/
theorem sendBits_eval {X Y α : Type} :
    ∀ (c : ℕ) (a : X → ℕ) (cont : ℕ → DetCommProtocol X Y α) (x : X) (y : Y), a x < 2 ^ c →
      (sendBits c a cont).eval x y = (cont (a x)).eval x y
  | 0, a, cont, x, y, h => by
      have : a x = 0 := by simpa using h
      simp [sendBits, this]
  | c + 1, a, cont, x, y, h => by
      have h2 : a x / 2 < 2 ^ c := by
        rw [pow_succ] at h
        omega
      by_cases hb : a x % 2 = 1
      · have hbit : (a x % 2 == 1) = true := by simp [hb]
        simp only [sendBits, DetCommProtocol.eval, hbit, ↓reduceIte]
        rw [sendBits_eval c _ _ x y h2]
        have e : 2 * (a x / 2) + 1 = a x := by omega
        rw [e]
      · have hbit : (a x % 2 == 1) = false := by simp [hb]
        simp only [sendBits, DetCommProtocol.eval, hbit, Bool.false_eq_true, ↓reduceIte]
        rw [sendBits_eval c _ _ x y h2]
        have e : 2 * (a x / 2) = a x := by omega
        rw [e]

/-- Bit transmission costs `c` bits on top of the continuation. -/
theorem sendBits_ccCost {X Y α : Type} (d : ℕ) :
    ∀ (c : ℕ) (a : X → ℕ) (cont : ℕ → DetCommProtocol X Y α), (∀ m, (cont m).ccCost ≤ d) →
      (sendBits c a cont).ccCost ≤ c + d
  | 0, _, cont, h => by simpa [sendBits] using h 0
  | c + 1, a, cont, h => by
      have h1 := sendBits_ccCost d c (fun x => a x / 2) (fun m => cont (2 * m)) (fun m => h _)
      have h2 := sendBits_ccCost d c (fun x => a x / 2) (fun m => cont (2 * m + 1)) (fun m => h _)
      simp only [sendBits, DetCommProtocol.ccCost]
      omega

/-- The message with index `m mod 2^c`. -/
def msgOf (c m : ℕ) : Fin (2 ^ c) := ⟨m % 2 ^ c, Nat.mod_lt _ (by positivity)⟩

/-- Bob announces his one-way output as a single bit. -/
def bobAnnounce {X Y : Type} {c : ℕ} (P : OneWayDetProtocol X Y c) (m : ℕ) :
    DetCommProtocol X Y Bool :=
  .bob (fun y => P.bob (msgOf c m) y) (.leaf false) (.leaf true)

/-- The two-way deterministic protocol simulating a one-way protocol: Alice sends her `c`-bit
message, then Bob announces the output. -/
def oneWayToDetComm {X Y : Type} {c : ℕ} (P : OneWayDetProtocol X Y c) :
    DetCommProtocol X Y Bool :=
  sendBits c (fun x => (P.alice x).val) (bobAnnounce P)

/-- The simulation computes the one-way protocol's output. -/
theorem oneWay_toDetComm_eval {X Y : Type} {c : ℕ} (P : OneWayDetProtocol X Y c) (x : X)
    (y : Y) : (oneWayToDetComm P).eval x y = P.bob (P.alice x) y := by
  unfold oneWayToDetComm
  rw [sendBits_eval c _ _ x y (P.alice x).isLt]
  have hm : msgOf c (P.alice x).val = P.alice x := by
    apply Fin.ext
    simp [msgOf, Nat.mod_eq_of_lt (P.alice x).isLt]
  simp only [bobAnnounce, DetCommProtocol.eval, hm]
  cases P.bob (P.alice x) y <;> rfl

/-- The simulation costs at most `c + 1` bits. -/
theorem oneWay_toDetComm_ccCost {X Y : Type} {c : ℕ} (P : OneWayDetProtocol X Y c) :
    (oneWayToDetComm P).ccCost ≤ c + 1 :=
  sendBits_ccCost 1 c _ _ (fun m => by simp [bobAnnounce, DetCommProtocol.ccCost])

/-- **Bridge.** The function computed by a `c`-bit one-way protocol has deterministic two-way
communication complexity at most `c + 1` in the sense of `DeterministicQueryLiftingCore`. -/
theorem oneWay_hasCCCost {X Y : Type} {c : ℕ} (P : OneWayDetProtocol X Y c) :
    HasCCCost (fun x y => P.bob (P.alice x) y) (c + 1) :=
  ⟨oneWayToDetComm P, oneWay_toDetComm_ccCost P, fun x y => oneWay_toDetComm_eval P x y⟩

/-- **Deterministic one-way lower bound.** A `c`-bit deterministic one-way protocol that solves
`BHM` exactly on every promise instance with `64k ≤ n` satisfies `n < 128 (c + 3)^2 + 256`, and
yields a two-way `DetCommProtocol` of cost at most `c + 1` solving `BHM` on the promise. -/
theorem det_one_way_bhm_lb (n k c : ℕ) (hk : 64 * k ≤ n)
    (P : OneWayDetProtocol (Fin n → Bool) (BHMInput n k) c)
    (hP : ∀ x y b, BHMPromise x y b → P.bob (P.alice x) y = b) :
    n < 128 * (c + 3) ^ 2 + 256 ∧
      ∃ π : DetCommProtocol (Fin n → Bool) (BHMInput n k) Bool, π.ccCost ≤ c + 1 ∧
        ∀ x y b, BHMPromise x y b → π.eval x y = b := by
  refine ⟨gkkrw_classical_one_way_lb n k c hk ⟨P.toRand, fun x y b h => ?_⟩,
    oneWayToDetComm P, oneWay_toDetComm_ccCost P, fun x y b h => ?_⟩
  · rw [OneWayDetProtocol.toRand_successProb]
    simp [hP x y b h]
  · rw [oneWay_toDetComm_eval]
    exact hP x y b h

/-- **Contrast: GPW deterministic lifting.** For lifted total functions `f ∘ Ind_m^n`
(`m = M^5`, `256 n ≤ M`), every `c`-bit two-way deterministic protocol yields a decision tree
for `f` of depth `d` with `d log₂ m ≤ 12 c`. -/
theorem gpw_lifting_contrast {n M c : ℕ} {α : Type} (hn : 1 ≤ n) (hM : 256 * n ≤ M)
    {f : PNP.FiniteSearch.Assignment n → α} (hcc : HasCCCost (liftedFn f (M ^ 5)) c) :
    ∃ d : ℕ, HasDTDepth f d ∧ d * Nat.log 2 (M ^ 5) ≤ 12 * c := by
  obtain ⟨d, h1, _, h3⟩ := gpw_lifting_bool_fn hn hM hcc
  exact ⟨d, h1, h3⟩

/-! ## Section 5: Grand atlas -/

/-- **GKKRW (2008) grand atlas.** For every `k ≥ 1` and `n = 64k`:
1. `BHM` has a one-way quantum protocol with error at most `1/3` and at most `13 ⌈log₂ n⌉`
   qubits;
2. every `c`-bit public-coin one-way classical protocol with error at most `1/3` has
   `n < 128 (c + 3)^2 + 256`;
3. every exact `c`-bit deterministic one-way protocol also satisfies this bound;
4. Bonami–Beckner `(2 → 4)` hypercontractivity holds with `ρ^2 = 1/3`;
5. one-way protocols embed into two-way deterministic protocols at cost `c + 1`. -/
theorem gkkrw08_grand_atlas (k : ℕ) (hk : 0 < k) :
    (∃ P : OneWayQuantumProtocol (Fin (64 * k) → Bool) (BHMInput (64 * k) k),
        P.SolvesWithError BHMPromise (1 / 3) ∧ P.qubits ≤ 13 * Nat.clog 2 (64 * k)) ∧
    (∀ c : ℕ, HasRandOneWayCost (BHMPromise (n := 64 * k) (k := k)) c (1 / 3) →
        64 * k < 128 * (c + 3) ^ 2 + 256) ∧
    (∀ (c : ℕ) (P : OneWayDetProtocol (Fin (64 * k) → Bool) (BHMInput (64 * k) k) c),
        (∀ x y b, BHMPromise x y b → P.bob (P.alice x) y = b) → 64 * k < 128 * (c + 3) ^ 2 + 256) ∧
    (∀ (n : ℕ) (c : (Fin n → Bool) → ℝ),
        ∑ x, (noiseEval (Real.sqrt (1 / 3)) c x) ^ 4 ≤ (2 : ℝ) ^ n * (∑ s, c s ^ 2) ^ 2) ∧
    (∀ (X Y : Type) (c : ℕ) (P : OneWayDetProtocol X Y c),
        HasCCCost (fun x y => P.bob (P.alice x) y) (c + 1)) := by
  refine ⟨(gkkrw_one_way_exponential_separation k hk).1,
    (gkkrw_one_way_exponential_separation k hk).2,
    fun c P hP => (det_one_way_bhm_lb (64 * k) k c le_rfl P hP).1, fun n c => ?_,
    fun X Y c P => oneWay_hasCCCost P⟩
  have hρ : Real.sqrt (1 / 3) ^ 2 * (2 * ((2 : ℕ) : ℝ) - 1) ≤ 1 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  exact hypercontractive_bonami_beckner 2 (by norm_num) _ hρ n c

end PNP.QuantumOneWayCommGKKRW08Atlas
