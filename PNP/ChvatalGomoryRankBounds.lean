import PNP.ChvatalGomoryRankCore

/-!
# Chvátal–Gomory Protection Lemma, Linear Expander Tseitin & Parity Lower Bounds, & `O(log n)` `PHP` Rank

Establishes the geometric Protection Lemma framework and unconditional Chvátal–Gomory (`CG`)
rank lower and upper bounds building on `PNP.ChvatalGomoryRankCore`:

1. **Chvátal–Gomory Protection Lemma & Prover–Adversary Game (BOGHMP 2006 Lemmas 3.4 & 3.5):**
   - `CGProtected S x` (`cg_protection_step`, `cg_protection_induction`): general criterion
     certifying survival across one round of Chvátal–Gomory cuts.
   - `HalfIntegral`, `halfIntegral_coord_protection_lemma`: any half-integral point
     `x ∈ {0, 1/2, 1}^n` in `CGPolytope r P` whose single-coordinate flips `x^{(i ← 0)}`
     and `x^{(i ← 1)}` survive round `r` survives round `r + 1`.
   - `cgPolytope_convex_avg` and the inductive Prover–Adversary winning strategy `ProverWin P x m`
     (`proverWin_implies_cgPolytope`), formalizing the Buresh-Oppenheim–Galesi–Hoory–Magen–Pitassi
     (2006) game-theoretic lower-bound engine.

2. **Exact Linear `n - 1` `CG`-Rank on Hypercube & Parity Systems (`allCubeCNF`, `unsatParityCNF`):**
   - Proves `allCubeCNF_cgRank_exact` and `unsatParityCNF_cgRank_exact`: for every `n ≥ 2`,
     both `allCubeCNF n` and `unsatParityCNF n` have exact Chvátal–Gomory rank `n - 1`
     (`HasCGRefutation (n - 1)` matching `unsat_nodup_cnf_hasCGRefutation` AND
     `CGPolytope (n - 2)` survival of `(1/2, ..., 1/2)`, forcing `cpDivisionDepth π ≥ n - 1`).

3. **Buresh-Oppenheim–Galesi–Hoory–Magen–Pitassi (2006) Theorem 4.7 — Expander Tseitin Linear
   `Ω(n)` `CG`-Rank Lower Bound:**
   - Formalizes `(r, 2 + p / q)`-edge-expanders (`EdgeExpander G r p q`), peeling solvability
     (`peeling_exists_solution`, BOGHMP Lemma 4.6), uniform-average XOR-involution
     (`parity_solutions_average_half`, BOGHMP Lemma 4.5), and the full Prover strategy
     (`tseitin_proverWin_of_expansion`, BOGHMP Theorem 4.7).
   - Proves `tseitin_cgRank_ge_expansion`: every odd-charge Tseitin CNF on an
     `(r, 2 + p / q)`-edge-expander `G` keeps `(1/2, ..., 1/2)` in `CGPolytope m` for all
     `q * m < p * r`, forcing `CGRank ≥ ⌈p * r / q⌉` (linear `Ω(N)` for constant-degree
     expanders with expansion `c > 2`).
   - Instantiates unconditionally on explicit complete graphs `completeGraph n` (`n ≥ 6`),
     yielding `completeGraphTseitin_cgRank_lower_bound` (`Ω(n^2) = Ω(|E|)`).

4. **Chvátal–Cook–Hartmann (1989) `Clique` `Ω(log n)` Lower Bound & `O(log n)` `PHP_n` Upper Bound:**
   - Proves `clique_inequality_cgRank_log_lower_bound`: deriving the clique inequality
     `∑_{i < n} x_i ≤ 1` from pairwise constraints `x_i + x_j ≤ 1` (`cliquePolytope n`)
     requires `> r` rounds whenever `2 ^ (r + 1) < n` (`Ω(log n)`).
   - Proves `php_cgRank_log_upper_bound` and `php_cgRank_natLog_upper_bound`: balanced
     cyclic-window `CG` rounding derives `∑_{i ≤ n} x_{i, j} ≤ 1` in `⌈log₂ n⌉` rounds and
     refutes `phpCNF n` in `≤ k` rounds whenever `n ≤ 2 ^ k` (`≤ Nat.log 2 n + 1`),
     establishing `O(log n)` `CG`-rank on `PHP_n` (matching the `Clique` lower bound up to `± 1`).

## Literature & Prior-Art Attribution

- Vašek Chvátal, William Cook, and Mark Hartmann (1989), *On cutting-plane proofs in
  combinatorial optimization*, Linear Algebra and its Applications 114/115, 455–499.
- Joshua Buresh-Oppenheim, Nicola Galesi, Shlomo Hoory, Avner Magen, and Toniann Pitassi
  (2006), *Rank bounds and integrality gaps for cutting planes procedures*, Theory of
  Computing 2(4), 65–90.
- Related Lean cutting-planes formalizations: `bernborgess/lean-cutting-planes`,
  `cslib-frontier` (`CuttingPlanes/`), and `open-goat/pequalnp-proofs` (`L107`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ChvatalGomoryRankBounds

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.OptimalProofSystems
open PNP.BoundedDepthFregeAndInterpolation
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const
  intSum_comm)
open PNP.ChvatalGomoryRankCore

/-! ## Section 1: Chvátal–Gomory Protection Lemma & Prover–Adversary Game -/

private theorem rat_two_pos : (0 : ℚ) < (2 : ℚ) := by simp

private theorem rat_two_ne_zero : (2 : ℚ) ≠ 0 := ne_of_gt rat_two_pos

private theorem rat_half_nonneg : (0 : ℚ) ≤ (1 : ℚ) / 2 :=
  div_nonneg zero_le_one (le_of_lt rat_two_pos)

private theorem rat_half_le_one : (1 : ℚ) / 2 ≤ 1 := by
  rw [div_le_iff₀ rat_two_pos, one_mul]; simp

private theorem rat_two_mul_half : (2 : ℚ) * ((1 : ℚ) / 2) = 1 :=
  mul_div_cancel₀ 1 rat_two_ne_zero

private theorem rat_half_mul_two : ((1 : ℚ) / 2) * (2 : ℚ) = 1 := by
  rw [mul_comm]; exact rat_two_mul_half

private theorem rat_half_add_half : (1 : ℚ) / 2 + (1 : ℚ) / 2 = 1 := by
  have h : (1 : ℚ) / 2 + (1 : ℚ) / 2 = (2 : ℚ) * ((1 : ℚ) / 2) := by
    rw [two_mul]
  rw [h, rat_two_mul_half]

private theorem rat_one_sub_half : (1 : ℚ) - (1 : ℚ) / 2 = (1 : ℚ) / 2 := by
  have h := congrArg (fun z => z - (1 : ℚ) / 2) rat_half_add_half
  simpa [add_sub_cancel_right] using h.symm

private theorem rat_zero_ne_half : (0 : ℚ) ≠ (1 : ℚ) / 2 := by
  intro h
  have h2 := congrArg (fun z => (2 : ℚ) * z) h
  rw [mul_zero, rat_two_mul_half] at h2
  exact zero_ne_one h2

private theorem rat_one_ne_half : (1 : ℚ) ≠ (1 : ℚ) / 2 := by
  intro h
  have h2 := congrArg (fun z => (2 : ℚ) * z) h
  rw [mul_one, rat_two_mul_half] at h2
  have h12 : ((2 : Nat) : ℚ) = ((1 : Nat) : ℚ) := by simp only [Nat.cast_ofNat, Nat.cast_one]; exact h2
  have hnat : (2 : Nat) = 1 := Nat.cast_injective h12
  exact absurd hnat (by decide)

private theorem rat_half_ne_one : (1 : ℚ) / 2 ≠ 1 := rat_one_ne_half.symm

private theorem bool_eq_false_of_not_true {b : Bool} (h : (!b) = true) : b = false := by
  cases b
  · rfl
  · cases h

/-- Rational dot product `∑_i c_i · x_i` of an integer normal `c : Fin n → Int` with `x : Fin n → ℚ`. -/
def dotQ {n : Nat} (c : Fin n → Int) (x : Fin n → ℚ) : ℚ :=
  ratSum (List.finRange n) (fun i => (c i : ℚ) * x i)

/-- Strict lower-bound property of Euclidean ceiling division: `(ceilDiv b d - 1) * d < b` for `d > 0`. -/
theorem ceilDiv_sub_one_mul_lt {b : Int} {d : Nat} (hd : 0 < d) :
    (ceilDiv b d - 1) * (d : Int) < b := by
  dsimp only [ceilDiv]
  have hd0 : (0 : Int) < (d : Int) := Int.ofNat_lt.mpr hd
  have hdiv := Int.mul_ediv_add_emod (-b) (d : Int)
  have hmod : (-b) % (d : Int) < (d : Int) := Int.emod_lt_of_pos (-b) hd0
  have hexp : (-((-b) / (d : Int)) - 1) * (d : Int) = -((d : Int) * ((-b) / (d : Int)) + (d : Int)) := by
    rw [Int.sub_mul, Int.one_mul, Int.neg_mul, Int.mul_comm, Int.neg_add, Int.sub_eq_add_neg]
  rw [hexp]
  omega

/-- Geometric Chvátal–Gomory protection criterion: for every integer normal `c`, some witness
`y ∈ S` and integer `m` satisfy `c · y ≤ m ≤ c · x`. -/
def CGProtected {n : Nat} (S : (Fin n → ℚ) → Prop) (x : Fin n → ℚ) : Prop :=
  ∀ c : Fin n → Int, ∃ y : Fin n → ℚ, S y ∧ ∃ m : Int, dotQ c y ≤ (m : ℚ) ∧ (m : ℚ) ≤ dotQ c x

/-- **One-Round Chvátal–Gomory Protection Lemma (`cg_protection_step`):**
If `x ∈ [0, 1]^n` is protected by a set `S ⊆ CGPolytope r P`, then `x ∈ CGPolytope (r + 1) P`. -/
theorem cg_protection_step {n : Nat} {r : Nat} {P : PolySystem n} {S : (Fin n → ℚ) → Prop}
    {x : Fin n → ℚ} (hx : InUnitCube x)
    (hS : ∀ y : Fin n → ℚ, S y → CGPolytope r P y)
    (hprot : CGProtected S x) :
    CGPolytope (r + 1) P x := by
  refine ⟨hx, fun l hl => ConicClosure.holdsQ hx ?_ hl⟩
  intro l' hl'
  cases hl' with
  | of_mem hmem =>
      obtain ⟨y, hyS, m, hym, hmx⟩ := hprot l'.coeffs
      have hy_holds : cpHoldsQ l' y := (hS y hyS).2 l' hmem
      exact le_trans hy_holds (le_trans hym hmx)
  | @div l₀ d hd hdiv hmem =>
      let c : Fin n → Int := fun v => l₀.coeffs v / (d : Int)
      obtain ⟨y, hyS, m, hym, hmx⟩ := hprot c
      have hy_holds : cpHoldsQ l₀ y := (hS y hyS).2 l₀ hmem
      have hlhs_y : cpLhsQ l₀ y = (d : ℚ) * dotQ c y :=
        cpLhsQ_eq_mul_div hdiv y
      have hlt_int : (ceilDiv l₀.rhs d - 1) * (d : Int) < l₀.rhs :=
        ceilDiv_sub_one_mul_lt hd
      have hlt_q : (((ceilDiv l₀.rhs d - 1) * (d : Int) : Int) : ℚ) < (l₀.rhs : ℚ) :=
        Int.cast_lt.mpr hlt_int
      have hchain : ((ceilDiv l₀.rhs d - 1 : Int) : ℚ) * (d : ℚ) < (d : ℚ) * (m : ℚ) := by
        have h1 : (((ceilDiv l₀.rhs d - 1) * (d : Int) : Int) : ℚ) =
            ((ceilDiv l₀.rhs d - 1 : Int) : ℚ) * (d : ℚ) := by
          rw [Int.cast_mul, Int.cast_natCast]
        have hd_nn : (0 : ℚ) ≤ (d : ℚ) := Nat.cast_nonneg d
        have h2 : (l₀.rhs : ℚ) ≤ (d : ℚ) * dotQ c y := by
          rw [← hlhs_y]; exact hy_holds
        have h3 : (d : ℚ) * dotQ c y ≤ (d : ℚ) * (m : ℚ) :=
          mul_le_mul_of_nonneg_left hym hd_nn
        rw [← h1]
        exact lt_of_lt_of_le hlt_q (le_trans h2 h3)
      have hd_pos_q : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
      have hlt_m_q : ((ceilDiv l₀.rhs d - 1 : Int) : ℚ) < (m : ℚ) := by
        rw [mul_comm ((ceilDiv l₀.rhs d - 1 : Int) : ℚ) (d : ℚ)] at hchain
        exact lt_of_mul_lt_mul_left hchain (le_of_lt hd_pos_q)
      have hlt_m : ceilDiv l₀.rhs d - 1 < m := Int.cast_lt.mp hlt_m_q
      have hle_m : ceilDiv l₀.rhs d ≤ m := by omega
      have hle_q : (ceilDiv l₀.rhs d : ℚ) ≤ (m : ℚ) := Int.cast_le.mpr hle_m
      exact le_trans hle_q hmx

/-- **Iterated Chvátal–Gomory Protection Induction:**
Any descending family `S 0, S 1, ...` starting inside `FracSol P` with `S (k + 1)` protected by
`S k` satisfies `S r ⊆ CGPolytope r P` for every round `r`. -/
theorem cg_protection_induction {n : Nat} {P : PolySystem n}
    (S : Nat → (Fin n → ℚ) → Prop)
    (hbase : ∀ x, S 0 x → FracSol P x)
    (hcube : ∀ k x, S (k + 1) x → InUnitCube x)
    (hstep : ∀ k x, S (k + 1) x → CGProtected (S k) x) :
    ∀ r x, S r x → CGPolytope r P x := by
  intro r
  induction r with
  | zero =>
      intro x hx
      exact (cgPolytope_zero_iff_fracSol P x).mpr (hbase x hx)
  | succ r' ih =>
      intro x hx
      exact cg_protection_step (hcube r' x hx) ih (hstep r' x hx)

/-- Half-integral point predicate: every coordinate lies in `{0, 1/2, 1}`. -/
def HalfIntegral {n : Nat} (x : Fin n → ℚ) : Prop :=
  ∀ i : Fin n, x i = 0 ∨ x i = (1 : ℚ) / 2 ∨ x i = 1

/-- Every half-integral point lies in the unit hypercube `[0, 1]^n`. -/
theorem halfIntegral_inUnitCube {n : Nat} {x : Fin n → ℚ} (hx : HalfIntegral x) :
    InUnitCube x := by
  intro i
  rcases hx i with h0 | hhalf | h1
  · rw [h0]; exact ⟨le_refl 0, zero_le_one⟩
  · rw [hhalf]; exact ⟨rat_half_nonneg, rat_half_le_one⟩
  · rw [h1]; exact ⟨zero_le_one, le_refl 1⟩

/-- Pointwise coordinate update replacing coordinate `i` of `x` with `val`. -/
def updatePoint {n : Nat} (x : Fin n → ℚ) (i : Fin n) (val : ℚ) : Fin n → ℚ :=
  fun j => if j = i then val else x j

/-- Evaluating `updatePoint x i val` at `i` yields `val`. -/
@[simp] theorem updatePoint_self {n : Nat} (x : Fin n → ℚ) (i : Fin n) (val : ℚ) :
    updatePoint x i val i = val := by
  simp [updatePoint]

/-- Evaluating `updatePoint x i val` at `j ≠ i` yields `x j`. -/
@[simp] theorem updatePoint_ne {n : Nat} (x : Fin n → ℚ) {i j : Fin n} (hne : j ≠ i) (val : ℚ) :
    updatePoint x i val j = x j := by
  simp [updatePoint, hne]

/-- Updating a coordinate of a half-integral point to `0` or `1` preserves `HalfIntegral`. -/
theorem halfIntegral_update_zero {n : Nat} {x : Fin n → ℚ} (hx : HalfIntegral x) (i : Fin n) :
    HalfIntegral (updatePoint x i 0) := by
  intro j
  by_cases hji : j = i
  · subst hji; simp
  · rw [updatePoint_ne x hji]; exact hx j

/-- Updating a coordinate of a half-integral point to `1` preserves `HalfIntegral`. -/
theorem halfIntegral_update_one {n : Nat} {x : Fin n → ℚ} (hx : HalfIntegral x) (i : Fin n) :
    HalfIntegral (updatePoint x i 1) := by
  intro j
  by_cases hji : j = i
  · subst hji; simp
  · rw [updatePoint_ne x hji]; exact hx j

/-- Dot product change under a single coordinate update `updatePoint x i val`. -/
theorem dotQ_updatePoint {n : Nat} (c : Fin n → Int) (x : Fin n → ℚ) (i : Fin n) (val : ℚ) :
    dotQ c (updatePoint x i val) = dotQ c x + (c i : ℚ) * (val - x i) := by
  have hdiff : ratSum (List.finRange n)
      (fun j => (c j : ℚ) * updatePoint x i val j + -((c j : ℚ) * x j)) =
      (c i : ℚ) * (val - x i) := by
    have hsingle := ratSum_single_of_nodup (List.nodup_finRange n) (List.mem_finRange i)
      (f := fun j => (c j : ℚ) * updatePoint x i val j + -((c j : ℚ) * x j))
      fun w _ hne => by
        rw [updatePoint_ne x hne, add_neg_cancel]
    rw [hsingle, updatePoint_self, ← mul_neg, ← mul_add, sub_eq_add_neg]
  have hsplit : ratSum (List.finRange n)
      (fun j => (c j : ℚ) * updatePoint x i val j + -((c j : ℚ) * x j)) =
      dotQ c (updatePoint x i val) + -(dotQ c x) := by
    rw [ratSum_add]
    dsimp only [dotQ]
    congr 1
    have hneg : ratSum (List.finRange n) (fun j => -((c j : ℚ) * x j)) =
        (-1 : ℚ) * ratSum (List.finRange n) (fun j => (c j : ℚ) * x j) := by
      rw [← ratSum_mul_left]
      exact ratSum_congr fun j _ => by simp
    rw [hneg, neg_one_mul]
  rw [hsplit] at hdiff
  have hadd := congrArg (fun z => z + dotQ c x) hdiff
  rw [neg_add_cancel_right, add_comm] at hadd
  exact hadd

/-- For a half-integral point `x`, `2 * dotQ c x` is an exact integer. -/
theorem halfIntegral_two_mul_dotQ {n : Nat} {x : Fin n → ℚ} (hx : HalfIntegral x)
    (c : Fin n → Int) :
    ∃ t : Int, (2 : ℚ) * dotQ c x = (t : ℚ) := by
  let t : Int := intSum (List.finRange n)
    (fun i => if x i = (1 : ℚ) / 2 then c i else if x i = 1 then 2 * c i else 0)
  refine ⟨t, ?_⟩
  dsimp only [t, dotQ]
  rw [intSum_cast_rat, ← ratSum_mul_left]
  refine ratSum_congr fun i _ => ?_
  rcases hx i with h0 | hhalf | h1
  · simp only [h0, rat_zero_ne_half, zero_ne_one, ↓reduceIte, mul_zero, Int.cast_zero]
  · simp only [hhalf, ↓reduceIte]
    rw [mul_comm (2 : ℚ), mul_assoc, rat_half_mul_two, mul_one]
  · simp only [h1, rat_one_ne_half, ↓reduceIte, mul_one, Int.cast_mul]
    rfl

/-- If `x` is half-integral and `dotQ c y ≤ dotQ c x - 1 / 2`, then an integer `m` lies in
`[dotQ c y, dotQ c x]`. -/
theorem halfIntegral_shift_protects {n : Nat} {x y : Fin n → ℚ} (hx : HalfIntegral x)
    (c : Fin n → Int) (hshift : dotQ c y ≤ dotQ c x - (1 : ℚ) / 2) :
    ∃ m : Int, dotQ c y ≤ (m : ℚ) ∧ (m : ℚ) ≤ dotQ c x := by
  obtain ⟨t, ht⟩ := halfIntegral_two_mul_dotQ hx c
  let m : Int := t / 2
  refine ⟨m, ?_, ?_⟩
  · have hdiv := Int.mul_ediv_add_emod t 2
    have hmod_lt : t % 2 < 2 := Int.emod_lt_of_pos t (by decide)
    have hmod_nn : 0 ≤ t % 2 := Int.emod_nonneg t (by decide)
    have ht_le : t - 1 ≤ 2 * m := by dsimp only [m]; omega
    have hq_le : ((t - 1 : Int) : ℚ) ≤ ((2 * m : Int) : ℚ) := Int.cast_le.mpr ht_le
    have h2y : (2 : ℚ) * dotQ c y ≤ (2 : ℚ) * (m : ℚ) := by
      have h1 : (2 : ℚ) * dotQ c y ≤ (2 : ℚ) * (dotQ c x - (1 : ℚ) / 2) :=
        mul_le_mul_of_nonneg_left hshift (le_of_lt rat_two_pos)
      have h2 : (2 : ℚ) * (dotQ c x - (1 : ℚ) / 2) = (2 : ℚ) * dotQ c x - 1 := by
        rw [mul_sub, rat_two_mul_half]
      rw [h2, ht] at h1
      have h3 : (t : ℚ) - 1 = ((t - 1 : Int) : ℚ) := by rw [Int.cast_sub, Int.cast_one]
      have h4 : ((2 * m : Int) : ℚ) = (2 : ℚ) * (m : ℚ) := by rw [Int.cast_mul]; rfl
      rw [h3] at h1
      rw [h4] at hq_le
      exact le_trans h1 hq_le
    exact le_of_mul_le_mul_left h2y rat_two_pos
  · have hdiv := Int.mul_ediv_add_emod t 2
    have hmod_nn : 0 ≤ t % 2 := Int.emod_nonneg t (by decide)
    have hm_le : 2 * m ≤ t := by dsimp only [m]; omega
    have hq_le : ((2 * m : Int) : ℚ) ≤ (t : ℚ) := Int.cast_le.mpr hm_le
    have h2m : (2 : ℚ) * (m : ℚ) ≤ (2 : ℚ) * dotQ c x := by
      rw [ht]
      have h4 : ((2 * m : Int) : ℚ) = (2 : ℚ) * (m : ℚ) := by rw [Int.cast_mul]; rfl
      rw [← h4]
      exact hq_le
    exact le_of_mul_le_mul_left h2m rat_two_pos

/-- **BOGHMP (2006) Lemma 3.4 (Half-Integral Coordinate Protection Lemma):**
If `x ∈ {0, 1/2, 1}^n` lies in `CGPolytope r P` and for every `1/2`-coordinate `i` both
`updatePoint x i 0` and `updatePoint x i 1` lie in `CGPolytope r P`, then `x ∈ CGPolytope (r + 1) P`. -/
theorem halfIntegral_coord_protection_lemma {n : Nat} {r : Nat} {P : PolySystem n}
    {x : Fin n → ℚ} (hx : HalfIntegral x) (hstay : CGPolytope r P x)
    (hflips : ∀ i : Fin n, x i = (1 : ℚ) / 2 →
      CGPolytope r P (updatePoint x i 0) ∧ CGPolytope r P (updatePoint x i 1)) :
    CGPolytope (r + 1) P x := by
  refine cg_protection_step (halfIntegral_inUnitCube hx) (fun _ h => h) ?_
  intro c
  let active := (List.finRange n).filter (fun i => decide (x i = (1 : ℚ) / 2) && decide (c i ≠ 0))
  cases hact : active with
  | cons i₀ _ =>
      have hi₀_mem : i₀ ∈ active := hact ▸ List.mem_cons_self
      have hi₀_p := (List.mem_filter.mp hi₀_mem).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi₀_p
      obtain ⟨hx_half, hc_ne⟩ := hi₀_p
      by_cases hpos : 0 < c i₀
      · refine ⟨updatePoint x i₀ 0, (hflips i₀ hx_half).1, ?_⟩
        refine halfIntegral_shift_protects hx c ?_
        rw [dotQ_updatePoint, hx_half, zero_sub, mul_neg]
        have h1 : (1 : ℚ) ≤ (c i₀ : ℚ) := by
          have : (1 : Int) ≤ c i₀ := by omega
          simpa using Int.cast_le (R := ℚ).mpr this
        have hmul : (1 : ℚ) / 2 ≤ (c i₀ : ℚ) * ((1 : ℚ) / 2) := by
          have := mul_le_mul_of_nonneg_right h1 rat_half_nonneg
          simpa using this
        rw [sub_eq_add_neg]
        exact add_le_add_right (neg_le_neg hmul) (dotQ c x)
      · have hneg : c i₀ ≤ -1 := by omega
        refine ⟨updatePoint x i₀ 1, (hflips i₀ hx_half).2, ?_⟩
        refine halfIntegral_shift_protects hx c ?_
        rw [dotQ_updatePoint, hx_half, rat_one_sub_half]
        have hc1 : (c i₀ : ℚ) ≤ (-1 : ℚ) := by
          simpa using Int.cast_le (R := ℚ).mpr hneg
        have hmul : (c i₀ : ℚ) * ((1 : ℚ) / 2) ≤ -((1 : ℚ) / 2) := by
          have := mul_le_mul_of_nonneg_right hc1 rat_half_nonneg
          simpa using this
        rw [sub_eq_add_neg]
        exact add_le_add_right hmul (dotQ c x)
  | nil =>
      have heq : dotQ c x = (intSum (List.finRange n) (fun i => if x i = 1 then c i else 0) : ℚ) := by
        rw [intSum_cast_rat]
        dsimp only [dotQ]
        refine ratSum_congr fun i _ => ?_
        rcases hx i with h0 | hhalf | h1
        · simp only [h0, zero_ne_one, ↓reduceIte, mul_zero, Int.cast_zero]
        · have hci0 : c i = 0 := by
            by_contra hne
            have hin : i ∈ active := List.mem_filter.mpr
              ⟨List.mem_finRange i, by simp [hhalf, hne]⟩
            rw [hact] at hin; cases hin
          simp only [hhalf, rat_half_ne_one, hci0, ↓reduceIte, Int.cast_zero, zero_mul]
        · simp only [h1, ↓reduceIte, mul_one]
      exact ⟨x, hstay, intSum (List.finRange n) (fun i => if x i = 1 then c i else 0),
        le_of_eq heq, le_of_eq heq.symm⟩

/-- **Convexity of `CGPolytope r P` under Uniform Finite Averages:**
If `Y` is a nonempty list of points in `CGPolytope r P` whose coordinatewise average equals `x`,
then `x ∈ CGPolytope r P`. -/
theorem cgPolytope_convex_avg {n : Nat} {r : Nat} {P : PolySystem n}
    {Y : List (Fin n → ℚ)} (hY : Y ≠ []) {x : Fin n → ℚ}
    (havg : ∀ i : Fin n, ratSum Y (fun y => y i) = (Y.length : ℚ) * x i)
    (hmem : ∀ y ∈ Y, CGPolytope r P y) :
    CGPolytope r P x := by
  have hlen_pos : (0 : ℚ) < (Y.length : ℚ) :=
    Nat.cast_pos.mpr (List.length_pos_of_ne_nil hY)
  refine ⟨?_, ?_⟩
  · intro i
    have h0 : (0 : ℚ) ≤ (Y.length : ℚ) * x i := by
      rw [← havg i]
      exact ratSum_nonneg_of_forall fun y hy => ((hmem y hy).1 i).1
    have h1 : (Y.length : ℚ) * x i ≤ (Y.length : ℚ) * 1 := by
      rw [← havg i, ← ratSum_const Y 1]
      exact ratSum_le_of_forall fun y hy => ((hmem y hy).1 i).2
    have h0' : (Y.length : ℚ) * 0 ≤ (Y.length : ℚ) * x i := by simpa using h0
    exact ⟨le_of_mul_le_mul_left h0' hlen_pos, le_of_mul_le_mul_left h1 hlen_pos⟩
  · intro l hl
    have hsum_ge : (Y.length : ℚ) * (l.rhs : ℚ) ≤ ratSum Y (fun y => cpLhsQ l y) := by
      rw [← ratSum_const Y (l.rhs : ℚ)]
      exact ratSum_le_of_forall fun y hy => (hmem y hy).2 l hl
    have hsum_eq : ratSum Y (fun y => cpLhsQ l y) = (Y.length : ℚ) * cpLhsQ l x := by
      dsimp only [cpLhsQ]
      rw [ratSum_comm, ← ratSum_mul_left]
      refine ratSum_congr fun i _ => ?_
      rw [ratSum_mul_left, havg i, mul_left_comm]
    rw [hsum_eq] at hsum_ge
    exact le_of_mul_le_mul_left hsum_ge hlen_pos

/-- Inductive winning strategy for the Buresh-Oppenheim–Galesi–Hoory–Magen–Pitassi (2006)
Prover–Adversary rank game: `ProverWin P x m` certifies that the Prover earns at least `m`
adversary-move reward points starting from `x` in polytope `P`. -/
inductive ProverWin {n : Nat} (P : PolySystem n) : (Fin n → ℚ) → Nat → Prop where
  | base {x : Fin n → ℚ} : FracSol P x → ProverWin P x 0
  | proverMove {x : Fin n → ℚ} {m : Nat} (Y : List (Fin n → ℚ)) (hY : Y ≠ [])
      (havg : ∀ i : Fin n, ratSum Y (fun y => y i) = (Y.length : ℚ) * x i)
      (hwin : ∀ y ∈ Y, ProverWin P y m) :
      ProverWin P x m
  | advMove {x : Fin n → ℚ} {m : Nat}
      (hx_half : HalfIntegral x)
      (hx_stay : ProverWin P x m)
      (hstep0 : ∀ i : Fin n, x i = (1 : ℚ) / 2 → ProverWin P (updatePoint x i 0) m)
      (hstep1 : ∀ i : Fin n, x i = (1 : ℚ) / 2 → ProverWin P (updatePoint x i 1) m) :
      ProverWin P x (m + 1)

/-- **BOGHMP (2006) Lemma 3.5 (`proverWin_implies_cgPolytope`):**
Every winning strategy `ProverWin P x m` certifies `x ∈ CGPolytope m P`. -/
theorem proverWin_implies_cgPolytope {n : Nat} {P : PolySystem n} {x : Fin n → ℚ} {m : Nat}
    (h : ProverWin P x m) : CGPolytope m P x := by
  induction h with
  | base hfrac => exact (cgPolytope_zero_iff_fracSol P _).mpr hfrac
  | proverMove Y hY havg _ ih => exact cgPolytope_convex_avg hY havg ih
  | advMove hx_half _ _ _ ih_stay ih_step0 ih_step1 =>
      exact halfIntegral_coord_protection_lemma hx_half ih_stay (fun i hi => ⟨ih_step0 i hi, ih_step1 i hi⟩)

/-! ## Section 2: Exact Linear `n - 1` `CG`-Rank on `allCubeCNF n` & `unsatParityCNF n` -/

/-- Computable enumeration of all `2^n` Boolean assignments `Assignment n`. -/
def allAssignments : (n : Nat) → List (Assignment n)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
      (allAssignments n).map (fun a i => Fin.cases false a i) ++
      (allAssignments n).map (fun a i => Fin.cases true a i)

/-- Every `a : Assignment n` belongs to `allAssignments n`. -/
theorem mem_allAssignments : ∀ {n : Nat} (a : Assignment n), a ∈ allAssignments n
  | 0, a => by
      have heq : a = fun i => Fin.elim0 i := funext (fun i => Fin.elim0 i)
      rw [heq]; exact List.mem_cons_self
  | n + 1, a => by
      let tail : Assignment n := fun j => a j.succ
      have htail : tail ∈ allAssignments n := mem_allAssignments tail
      dsimp only [allAssignments]
      cases h0 : a 0
      · refine List.mem_append_left _ (List.mem_map.mpr ⟨tail, htail, ?_⟩)
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [h0]
        · intro j; rfl
      · refine List.mem_append_right _ (List.mem_map.mpr ⟨tail, htail, ?_⟩)
        funext i
        refine Fin.cases ?_ ?_ i
        · simp [h0]
        · intro j; rfl

/-- Full width-`n` clause falsified exclusively by assignment `a`. -/
def fullClause {n : Nat} (a : Assignment n) : Clause n :=
  (List.finRange n).map (fun v => ⟨v, !a v⟩)

/-- Complete unsatisfiable `n`-variable CNF containing all `2^n` full clauses `fullClause a`. -/
def allCubeCNF (n : Nat) : CNF n :=
  (allAssignments n).map fullClause

/-- `fullClause a` evaluates to `false` under `a`. -/
theorem fullClause_eval_self {n : Nat} (a : Assignment n) :
    (fullClause a).eval a = false := by
  cases hev : (fullClause a).eval a with
  | false => rfl
  | true =>
      obtain ⟨l, hl, hlt⟩ := (Clause.eval_eq_true_iff _ _).mp hev
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl
      dsimp only [Lit.eval] at hlt
      cases ha : a v <;> simp [ha] at hlt

/-- `allCubeCNF n` is unsatisfiable for every `n`. -/
theorem allCubeCNF_unsat (n : Nat) : (allCubeCNF n).Unsatisfiable := by
  intro a
  cases hev : (allCubeCNF n).eval a with
  | false => rfl
  | true =>
      have hmem : fullClause a ∈ allCubeCNF n :=
        List.mem_map.mpr ⟨a, mem_allAssignments a, rfl⟩
      have hct := (CNF.eval_eq_true_iff _ _).mp hev (fullClause a) hmem
      rw [fullClause_eval_self a] at hct
      cases hct

/-- Every clause in `allCubeCNF n` has duplicate-free variables. -/
theorem allCubeCNF_nodup (n : Nat) :
    ∀ c ∈ allCubeCNF n, (c.map Lit.var).Nodup := by
  intro c hc
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
  have hmap : (fullClause a).map Lit.var = List.finRange n := by
    dsimp only [fullClause]
    rw [List.map_map]
    exact List.map_id _
  rw [hmap]
  exact List.nodup_finRange n

/-- Number of coordinates of `x : Fin n → ℚ` equal to `1 / 2`. -/
def numHalves {n : Nat} (x : Fin n → ℚ) : Nat :=
  ((List.finRange n).filter (fun i => decide (x i = (1 : ℚ) / 2))).length

/-- The `k`-th half-integral face `HalfFace k`: half-integral points with at least `k` halves. -/
def HalfFace {n : Nat} (k : Nat) (x : Fin n → ℚ) : Prop :=
  HalfIntegral x ∧ k ≤ numHalves x

private theorem filter_length_update_from_half {n : Nat} (x : Fin n → ℚ) (i : Fin n)
    (hi : x i = (1 : ℚ) / 2) (val : ℚ) (hval : val ≠ (1 : ℚ) / 2) :
    numHalves (updatePoint x i val) + 1 = numHalves x := by
  have hgen : ∀ (l : List (Fin n)), l.Nodup → i ∈ l →
      (l.filter (fun j => decide (updatePoint x i val j = (1 : ℚ) / 2))).length + 1 =
        (l.filter (fun j => decide (x j = (1 : ℚ) / 2))).length := by
    intro l hnd hmem
    induction l with
    | nil => cases hmem
    | cons a as ih =>
        obtain ⟨ha_nin, has_nd⟩ := List.nodup_cons.mp hnd
        rcases List.mem_cons.mp hmem with hia | has
        · subst hia
          have htail : as.filter (fun j => decide (updatePoint x i val j = (1 : ℚ) / 2)) =
              as.filter (fun j => decide (x j = (1 : ℚ) / 2)) := by
            refine List.filter_congr fun j hj => ?_
            have hne : j ≠ i := fun h => ha_nin (h ▸ hj)
            rw [updatePoint_ne x hne]
          simp only [List.filter_cons, updatePoint_self, decide_eq_false hval,
            decide_eq_true hi, ↓reduceIte, Bool.false_eq_true, List.length_cons, htail]
        · have hne : a ≠ i := fun h => ha_nin (h ▸ has)
          have ih' := ih has_nd has
          simp only [List.filter_cons, updatePoint_ne x hne]
          cases decide (x a = (1 : ℚ) / 2) <;> simp only [↓reduceIte, Bool.false_eq_true,
            List.length_cons] <;> omega
  exact hgen (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i)

/-- Rational evaluation of a clause inequality `clauseToCPLineq c` decomposes into a sum over literals. -/
theorem clauseToCPLineq_lhsQ_add_negs {n : Nat} (c : Clause n) (x : Fin n → ℚ) :
    cpLhsQ (clauseToCPLineq c) x + (intSum c (fun l => if l.sign then 0 else 1) : ℚ) =
      ratSum c (fun l => if l.sign then x l.var else 1 - x l.var) := by
  have hlhs : cpLhsQ (clauseToCPLineq c) x =
      ratSum c (fun l => (if l.sign then (1 : ℚ) else -1) * x l.var) := by
    dsimp only [cpLhsQ, clauseToCPLineq]
    have hcast : ratSum (List.finRange n)
        (fun i => ((intSum c (fun l => if l.var == i then (if l.sign then 1 else -1) else 0) : Int) : ℚ) * x i) =
        ratSum (List.finRange n)
          (fun i => ratSum c
            (fun l => ((if l.var == i then (if l.sign then (1 : Int) else -1) else 0 : Int) : ℚ) * x i)) := by
      refine ratSum_congr fun i _ => ?_
      rw [intSum_cast_rat, ratSum_mul_right]
    rw [hcast, ratSum_comm]
    refine ratSum_congr fun l _ => ?_
    have hsingle := ratSum_single_of_nodup (List.nodup_finRange n) (List.mem_finRange l.var)
      (f := fun i => ((if l.var == i then (if l.sign then (1 : Int) else -1) else 0 : Int) : ℚ) * x i)
      fun w _ hne => by
        have hbf : (l.var == w) = false := decide_eq_false (fun h => hne h.symm)
        simp [hbf]
    rw [hsingle]
    have hbself : (l.var == l.var) = true := decide_eq_true rfl
    simp only [hbself, ↓reduceIte]
    cases l.sign <;> simp
  rw [hlhs, intSum_cast_rat, ← ratSum_add]
  refine ratSum_congr fun l _ => ?_
  cases l.sign <;> simp [sub_eq_add_neg, add_comm]

/-- Any clause `c` containing at least `2` literals whose variables evaluate to `1 / 2` under
`x ∈ [0, 1]^n` satisfies `cpHoldsQ (clauseToCPLineq c) x`. -/
theorem clause_holdsQ_of_two_halves {n : Nat} (c : Clause n) {x : Fin n → ℚ}
    (hx : InUnitCube x)
    (h2 : 2 ≤ (c.filter (fun l => decide (x l.var = (1 : ℚ) / 2))).length) :
    cpHoldsQ (clauseToCPLineq c) x := by
  dsimp only [cpHoldsQ]
  have hrhs : ((clauseToCPLineq c).rhs : ℚ) =
      1 - (intSum c (fun l => if l.sign then 0 else 1) : ℚ) := by
    dsimp only [clauseToCPLineq]
    rw [Int.cast_sub, Int.cast_one]
  rw [hrhs]
  have hsum := clauseToCPLineq_lhsQ_add_negs c x
  have hterm_ge : ∀ l ∈ c,
      (if decide (x l.var = (1 : ℚ) / 2) then (1 : ℚ) / 2 else 0) ≤
        (if l.sign then x l.var else 1 - x l.var) := by
    intro l _
    by_cases hh : x l.var = (1 : ℚ) / 2
    · rw [decide_eq_true hh, hh]
      simp only [↓reduceIte]
      cases l.sign
      · simp only [Bool.false_eq_true, ↓reduceIte, rat_one_sub_half, le_refl]
      · simp only [↓reduceIte, le_refl]
    · rw [decide_eq_false hh]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases l.sign
      · exact sub_nonneg.mpr (hx l.var).2
      · exact (hx l.var).1
  have hge_filter : ratSum c (fun l => if decide (x l.var = (1 : ℚ) / 2) then (1 : ℚ) / 2 else 0) =
      ((c.filter (fun l => decide (x l.var = (1 : ℚ) / 2))).length : ℚ) * ((1 : ℚ) / 2) := by
    clear h2 hrhs hsum hterm_ge
    induction c with
    | nil => simp
    | cons l ls ih =>
        simp only [ratSum_cons, List.filter_cons]
        cases decide (x l.var = (1 : ℚ) / 2)
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, ih]
        · simp only [↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ih,
            add_comm]
  have hge1 : (1 : ℚ) ≤ ratSum c (fun l => if l.sign then x l.var else 1 - x l.var) := by
    have hle := ratSum_le_of_forall hterm_ge
    rw [hge_filter] at hle
    have h2q : (2 : ℚ) ≤ ((c.filter (fun l => decide (x l.var = (1 : ℚ) / 2))).length : ℚ) := by
      simpa using Nat.cast_le (α := ℚ).mpr h2
    have hmul : (1 : ℚ) ≤ ((c.filter (fun l => decide (x l.var = (1 : ℚ) / 2))).length : ℚ) * ((1 : ℚ) / 2) := by
      have := mul_le_mul_of_nonneg_right h2q rat_half_nonneg
      rwa [rat_two_mul_half] at this
    exact le_trans hmul hle
  have hadd := add_le_add_right hge1 (-(intSum c (fun l => if l.sign then 0 else 1) : ℚ))
  rw [← hsum, add_comm (cpLhsQ (clauseToCPLineq c) x), ← add_assoc, neg_add_cancel, zero_add] at hadd
  rw [sub_eq_add_neg, add_comm]
  exact hadd

/-- Every point on `HalfFace 2` lies in `FracSol (cnfToPolySystem (allCubeCNF n))`. -/
theorem halfFace_two_fracSol_allCubeCNF {n : Nat} {x : Fin n → ℚ} (hx : HalfFace 2 x) :
    FracSol (cnfToPolySystem (allCubeCNF n)) x := by
  refine ⟨halfIntegral_inUnitCube hx.1, ?_⟩
  intro l hl
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
  refine clause_holdsQ_of_two_halves (fullClause a) (halfIntegral_inUnitCube hx.1) ?_
  dsimp only [fullClause]
  rw [List.filter_map, List.length_map]
  exact hx.2

/-- Prover winning strategy on `allCubeCNF n`: every `x ∈ HalfFace (k + 2)` wins `k` rounds. -/
theorem halfFace_proverWin_allCubeCNF {n : Nat} :
    ∀ (k : Nat) (x : Fin n → ℚ), HalfFace (k + 2) x →
      ProverWin (cnfToPolySystem (allCubeCNF n)) x k := by
  intro k
  induction k with
  | zero =>
      intro x hx
      exact .base (halfFace_two_fracSol_allCubeCNF hx)
  | succ k' ih =>
      intro x hx
      refine .advMove hx.1 (ih x ⟨hx.1, Nat.le_trans (Nat.le_succ _) hx.2⟩) ?_ ?_
      · intro i hi
        have h0 : numHalves (updatePoint x i 0) + 1 = numHalves x :=
          filter_length_update_from_half x i hi 0 rat_zero_ne_half
        exact ih _ ⟨halfIntegral_update_zero hx.1 i, by have := hx.2; omega⟩
      · intro i hi
        have h1 : numHalves (updatePoint x i 1) + 1 = numHalves x :=
          filter_length_update_from_half x i hi 1 rat_one_ne_half
        exact ih _ ⟨halfIntegral_update_one hx.1 i, by have := hx.2; omega⟩

/-- `(1/2, ..., 1/2)` survives `n - 2` Chvátal–Gomory rounds on `allCubeCNF n` (`n ≥ 2`). -/
theorem allCubeCNF_cgPolytope_survives {n : Nat} (hn : 2 ≤ n) :
    CGPolytope (n - 2) (cnfToPolySystem (allCubeCNF n)) (fun _ => (1 : ℚ) / 2) := by
  refine proverWin_implies_cgPolytope
    (halfFace_proverWin_allCubeCNF (n - 2) (fun _ => (1 : ℚ) / 2) ?_)
  refine ⟨fun _ => Or.inr (Or.inl rfl), ?_⟩
  have hnum : numHalves (fun _ : Fin n => (1 : ℚ) / 2) = n := by
    dsimp only [numHalves]
    have hf : (List.finRange n).filter (fun _ => decide ((1 : ℚ) / 2 = (1 : ℚ) / 2)) =
        List.finRange n := List.filter_eq_self.mpr (fun _ _ => decide_eq_true rfl)
    rw [hf, List.length_finRange]
  rw [hnum]
  omega

/-- **Exact Linear `n - 1` Chvátal–Gomory Rank on `allCubeCNF n` (`n ≥ 2`):**
`allCubeCNF n` is refuted in `n - 1` rounds, requires at least `n - 1` rounds, and forces every
`CPProof` to have `cpDivisionDepth π ≥ n - 1` (with an explicit matching proof of depth `≤ n - 1`). -/
theorem allCubeCNF_cgRank_exact {n : Nat} (hn : 2 ≤ n) :
    HasCGRefutation (n - 1) (cnfToPolySystem (allCubeCNF n)) ∧
    CGRankAtLeast (n - 1) (cnfToPolySystem (allCubeCNF n)) ∧
    (∀ π : CPProof (allCubeCNF n), n - 1 ≤ cpDivisionDepth π) := by
  have hpos : 0 < n := by omega
  have hup := unsat_nodup_cnf_hasCGRefutation hpos (allCubeCNF n) (allCubeCNF_nodup n) (allCubeCNF_unsat n)
  have hsurv := allCubeCNF_cgPolytope_survives hn
  have hlb : CGRankAtLeast (n - 1) (cnfToPolySystem (allCubeCNF n)) := by
    have h := cgPolytope_nonempty_cgRankAtLeast ⟨_, hsurv⟩
    have heq : n - 2 + 1 = n - 1 := by omega
    rwa [heq] at h
  have hcp : ∀ π : CPProof (allCubeCNF n), n - 1 ≤ cpDivisionDepth π := by
    intro π
    have hgt := cgPolytope_nonempty_cpDivisionDepth_gt ⟨_, hsurv⟩ π
    omega
  exact ⟨hup, hlb, hcp⟩

/-- Unsatisfiable global-parity CNF asserting both `x_0 ⊕ ... ⊕ x_{n-1} = true` and `false`. -/
def unsatParityCNF (n : Nat) : CNF n :=
  parityClausesAux (List.finRange n) true ++ parityClausesAux (List.finRange n) false

/-- `unsatParityCNF n` is unsatisfiable for every `n`. -/
theorem unsatParityCNF_unsat (n : Nat) : (unsatParityCNF n).Unsatisfiable := by
  intro a
  have hsplit : (unsatParityCNF n).eval a =
      ((parityClausesAux (List.finRange n) true).eval a &&
       (parityClausesAux (List.finRange n) false).eval a) := by
    dsimp only [unsatParityCNF, CNF.eval]
    exact List.all_append
  rw [hsplit, parityClausesAux_eval, parityClausesAux_eval]
  cases xorList a (List.finRange n) <;> rfl

/-- Every clause in `parityClausesAux vs target` has `c.map Lit.var = vs`. -/
theorem parityClausesAux_map_var {n : Nat} (vs : List (Fin n)) (target : Bool) :
    ∀ c ∈ parityClausesAux vs target, c.map Lit.var = vs := by
  induction vs generalizing target with
  | nil =>
      intro c hc
      cases target with
      | false => cases hc
      | true =>
          dsimp only [parityClausesAux, ite_true] at hc
          rcases List.mem_singleton.mp hc with rfl
          rfl
  | cons v vs ih =>
      intro c hc
      simp only [parityClausesAux, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨c₀, hc₀, rfl⟩ | ⟨c₀, hc₀, rfl⟩
      · simp only [List.map_cons, ih (!target) c₀ hc₀]
      · simp only [List.map_cons, ih target c₀ hc₀]

/-- **Exact Linear `n - 1` Chvátal–Gomory Rank on `unsatParityCNF n` (`n ≥ 2`):**
`unsatParityCNF n` has exact Chvátal–Gomory rank `n - 1`. -/
theorem unsatParityCNF_cgRank_exact {n : Nat} (hn : 2 ≤ n) :
    HasCGRefutation (n - 1) (cnfToPolySystem (unsatParityCNF n)) ∧
    CGRankAtLeast (n - 1) (cnfToPolySystem (unsatParityCNF n)) ∧
    (∀ π : CPProof (unsatParityCNF n), n - 1 ≤ cpDivisionDepth π) := by
  have hpos : 0 < n := by omega
  have hnd : ∀ c ∈ unsatParityCNF n, (c.map Lit.var).Nodup := by
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · rw [parityClausesAux_map_var _ _ c h1]; exact List.nodup_finRange n
    · rw [parityClausesAux_map_var _ _ c h2]; exact List.nodup_finRange n
  have hup := unsat_nodup_cnf_hasCGRefutation hpos (unsatParityCNF n) hnd (unsatParityCNF_unsat n)
  have hfrac : ∀ x, HalfFace 2 x → FracSol (cnfToPolySystem (unsatParityCNF n)) x := by
    intro x hx
    refine ⟨halfIntegral_inUnitCube hx.1, ?_⟩
    intro l hl
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
    have hvars : c.map Lit.var = List.finRange n := by
      rcases List.mem_append.mp hc with h1 | h2
      · exact parityClausesAux_map_var _ _ c h1
      · exact parityClausesAux_map_var _ _ c h2
    refine clause_holdsQ_of_two_halves c (halfIntegral_inUnitCube hx.1) ?_
    have hfilt : (c.filter (fun lt => decide (x lt.var = (1 : ℚ) / 2))).length =
        ((c.map Lit.var).filter (fun v => decide (x v = (1 : ℚ) / 2))).length := by
      rw [List.filter_map, List.length_map]
      rfl
    rw [hfilt, hvars]
    exact hx.2
  have hwin : ∀ (k : Nat) (x : Fin n → ℚ), HalfFace (k + 2) x →
      ProverWin (cnfToPolySystem (unsatParityCNF n)) x k := by
    intro k
    induction k with
    | zero => intro x hx; exact .base (hfrac x hx)
    | succ k' ih =>
        intro x hx
        refine .advMove hx.1 (ih x ⟨hx.1, Nat.le_trans (Nat.le_succ _) hx.2⟩) ?_ ?_
        · intro i hi
          have h0 := filter_length_update_from_half x i hi 0 rat_zero_ne_half
          exact ih _ ⟨halfIntegral_update_zero hx.1 i, by have := hx.2; omega⟩
        · intro i hi
          have h1 := filter_length_update_from_half x i hi 1 rat_one_ne_half
          exact ih _ ⟨halfIntegral_update_one hx.1 i, by have := hx.2; omega⟩
  have hsurv : CGPolytope (n - 2) (cnfToPolySystem (unsatParityCNF n)) (fun _ => (1 : ℚ) / 2) := by
    refine proverWin_implies_cgPolytope (hwin (n - 2) (fun _ => (1 : ℚ) / 2) ?_)
    refine ⟨fun _ => Or.inr (Or.inl rfl), ?_⟩
    have hnum : numHalves (fun _ : Fin n => (1 : ℚ) / 2) = n := by
      dsimp only [numHalves]
      have hf : (List.finRange n).filter (fun _ => decide ((1 : ℚ) / 2 = (1 : ℚ) / 2)) =
          List.finRange n := List.filter_eq_self.mpr (fun _ _ => decide_eq_true rfl)
      rw [hf, List.length_finRange]
    rw [hnum]; omega
  have hlb : CGRankAtLeast (n - 1) (cnfToPolySystem (unsatParityCNF n)) := by
    have h := cgPolytope_nonempty_cgRankAtLeast ⟨_, hsurv⟩
    have heq : n - 2 + 1 = n - 1 := by omega
    rwa [heq] at h
  have hcp : ∀ π : CPProof (unsatParityCNF n), n - 1 ≤ cpDivisionDepth π := by
    intro π
    have hgt := cgPolytope_nonempty_cpDivisionDepth_gt ⟨_, hsurv⟩ π
    omega
  exact ⟨hup, hlb, hcp⟩

/-! ## Section 3: BOGHMP (2006) Theorem 4.7 — Expander Tseitin Linear `Ω(n)` `CG`-Rank Lower Bound -/

/-- `(r, 2 + p / q)`-edge-expansion predicate on a `TseitinGraph G`: every nonempty duplicate-free
vertex set `R` of size `≤ r` has `q * |cutEdges G R| ≥ (2 * q + p) * |R|`. -/
def EdgeExpander (G : TseitinGraph) (r p q : Nat) : Prop :=
  0 < p ∧ 0 < q ∧
  ∀ R : List (Fin G.numV), R.Nodup → 1 ≤ R.length → R.length ≤ r →
    (2 * q + p) * R.length ≤ q * (cutEdges G R).length

/-- Active (`1/2`-valued) boundary edges crossing `cutEdges G R` at point `x`. -/
def actCut (G : TseitinGraph) (x : Fin G.numE → ℚ) (R : List (Fin G.numV)) : List (Fin G.numE) :=
  (cutEdges G R).filter (fun e => decide (x e = (1 : ℚ) / 2))

/-- Active (`1/2`-valued) edges having at least one endpoint in vertex set `B`. -/
def actInc (G : TseitinGraph) (x : Fin G.numE → ℚ) (B : List (Fin G.numV)) : List (Fin G.numE) :=
  (List.finRange G.numE).filter fun e =>
    decide (x e = (1 : ℚ) / 2) && (memBool (G.endpoints e).1 B || memBool (G.endpoints e).2 B)

private theorem memBool_iff_mem {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  dsimp only [memBool]
  rw [List.any_eq_true]
  exact ⟨fun ⟨y, hy, heq⟩ => (of_decide_eq_true heq) ▸ hy, fun hx => ⟨x, hx, decide_eq_true rfl⟩⟩

private theorem memBool_false_iff {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = false ↔ x ∉ xs := by
  constructor
  · intro hf hmem
    have ht := memBool_iff_mem.mpr hmem
    rw [hf] at ht; cases ht
  · intro hnin
    cases hm : memBool x xs with
    | false => rfl
    | true => exact False.elim (hnin (memBool_iff_mem.mp hm))

private theorem mem_cutEdges_cg {G : TseitinGraph} {S : List (Fin G.numV)} {e : Fin G.numE} :
    e ∈ cutEdges G S ↔ xor (memBool (G.endpoints e).1 S) (memBool (G.endpoints e).2 S) = true := by
  dsimp only [cutEdges]
  rw [List.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨List.mem_finRange e, h⟩⟩

private theorem mem_incEdges_cg {G : TseitinGraph} {v : Fin G.numV} {e : Fin G.numE} :
    e ∈ incEdges G v ↔ (G.endpoints e).1 = v ∨ (G.endpoints e).2 = v := by
  simp only [incEdges, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    Bool.or_eq_true]

private theorem cutEdges_singleton_eq_incEdges (G : TseitinGraph) (v : Fin G.numV) :
    cutEdges G [v] = incEdges G v := by
  dsimp only [cutEdges, incEdges]
  refine List.filter_congr fun e _ => ?_
  have hno := G.no_self_loop e
  dsimp only [memBool, List.any_cons, List.any_nil, Bool.or_false]
  by_cases h1 : (G.endpoints e).1 = v <;> by_cases h2 : (G.endpoints e).2 = v
  · exact False.elim (hno (h1.trans h2.symm))
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Boolean rounding of a point `x : Fin n → ℚ` (`x e = 1 ↦ true`, otherwise `false`). -/
def ratToAssign {n : Nat} (x : Fin n → ℚ) : Assignment n :=
  fun e => decide (x e = 1)

/-- Half-integral satisfaction criterion for `tseitinCNF G charge`: every vertex has either at
least `2` incident `1/2`-edges, or `0` incident `1/2`-edges and matching Boolean parity. -/
theorem tseitin_fracSol_of_halfIntegral (G : TseitinGraph) (charge : Fin G.numV → Bool)
    {x : Fin G.numE → ℚ} (hx : HalfIntegral x)
    (hv : ∀ v : Fin G.numV,
      2 ≤ ((incEdges G v).filter (fun e => decide (x e = (1 : ℚ) / 2))).length ∨
      ((∀ e ∈ incEdges G v, x e ≠ (1 : ℚ) / 2) ∧ parityAt G v (ratToAssign x) = charge v)) :
    FracSol (cnfToPolySystem (tseitinCNF G charge)) x := by
  refine ⟨halfIntegral_inUnitCube hx, ?_⟩
  intro l hl
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
  rw [tseitinCNF, List.mem_flatMap] at hc
  obtain ⟨v, _, hcv⟩ := hc
  have hvars : c.map Lit.var = incEdges G v := parityClausesAux_map_var (incEdges G v) (charge v) c hcv
  rcases hv v with h2 | ⟨hnohalf, hpar⟩
  · refine clause_holdsQ_of_two_halves c (halfIntegral_inUnitCube hx) ?_
    have hfilt : (c.filter (fun lt => decide (x lt.var = (1 : ℚ) / 2))).length =
        ((c.map Lit.var).filter (fun e => decide (x e = (1 : ℚ) / 2))).length := by
      rw [List.filter_map, List.length_map]; rfl
    rw [hfilt, hvars]
    exact h2
  · have hev_all : (parityClausesAux (incEdges G v) (charge v)).eval (ratToAssign x) = true := by
      rw [parityClausesAux_eval]
      change (parityAt G v (ratToAssign x) == charge v) = true
      rw [hpar]; simp
    have hce : c.eval (ratToAssign x) = true := (CNF.eval_eq_true_iff _ _).mp hev_all c hcv
    have hhold_a : cpHoldsQ (clauseToCPLineq c) (assignToRat (ratToAssign x)) :=
      (cpHoldsQ_assignToRat_iff (clauseToCPLineq c) (ratToAssign x)).mpr
        ((clauseToCPLineq_eval_iff c (ratToAssign x)).mpr hce)
    have hlhs_eq : cpLhsQ (clauseToCPLineq c) x =
        cpLhsQ (clauseToCPLineq c) (assignToRat (ratToAssign x)) := by
      have h1 := clauseToCPLineq_lhsQ_add_negs c x
      have h2 := clauseToCPLineq_lhsQ_add_negs c (assignToRat (ratToAssign x))
      have hsum_eq : ratSum c (fun lt => if lt.sign then x lt.var else 1 - x lt.var) =
          ratSum c (fun lt => if lt.sign then assignToRat (ratToAssign x) lt.var
            else 1 - assignToRat (ratToAssign x) lt.var) := by
        refine ratSum_congr fun lt hlt => ?_
        have hmem_inc : lt.var ∈ incEdges G v := by
          rw [← hvars]; exact List.mem_map.mpr ⟨lt, hlt, rfl⟩
        have hnh := hnohalf lt.var hmem_inc
        have hxe : x lt.var = assignToRat (ratToAssign x) lt.var := by
          rcases hx lt.var with h0 | hhalf | h1'
          · simp only [assignToRat, ratToAssign, h0, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
          · exact False.elim (hnh hhalf)
          · simp only [assignToRat, ratToAssign, h1', decide_true, ↓reduceIte]
        rw [hxe]
      rw [hsum_eq, ← h2] at h1
      exact add_right_cancel h1
    dsimp only [cpHoldsQ] at hhold_a ⊢
    rw [hlhs_eq]
    exact hhold_a

private theorem intSum_zero_of_forall_b {α : Type} {l : List α} {f : α → Int}
    (h : ∀ a ∈ l, f a = 0) : intSum l f = 0 := by
  have hz : intSum l (fun _ => (0 : Int)) = 0 := by rw [intSum_const, Int.mul_zero]
  rw [← hz]
  exact intSum_congr h

private theorem intSum_single_of_nodup_b {α : Type} {l : List α} (hnd : l.Nodup)
    {a : α} (ha : a ∈ l) {f : α → Int} (hz : ∀ w ∈ l, w ≠ a → f w = 0) :
    intSum l f = f a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
      rw [intSum_cons]
      have hnd' := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp ha with rfl | hmem
      · rw [intSum_zero_of_forall_b (fun w hw => hz w (List.mem_cons_of_mem _ hw) (fun h => hnd'.1 (h ▸ hw))),
          Int.add_zero]
      · rw [hz x List.mem_cons_self (fun h => hnd'.1 (h ▸ hmem)), Int.zero_add]
        exact ih hnd'.2 hmem (fun w hw hne => hz w (List.mem_cons_of_mem _ hw) hne)

private theorem mem_removeFirst_subset {α : Type} [DecidableEq α] {x y : α} {xs : List α}
    (h : y ∈ removeFirst x xs) : y ∈ xs := by
  induction xs with
  | nil => cases h
  | cons z zs ih =>
      dsimp only [removeFirst] at h
      split_ifs at h with hzx
      · exact List.mem_cons_of_mem _ h
      · rcases List.mem_cons.mp h with rfl | hmem
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hmem)

private theorem nodup_removeFirst_ok {α : Type} [DecidableEq α] {x : α} {xs : List α}
    (hnd : xs.Nodup) : (removeFirst x xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons y ys ih =>
      obtain ⟨hy_nin, hys_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [removeFirst]
      split_ifs with hyx
      · exact hys_nd
      · exact List.nodup_cons.mpr ⟨fun hm => hy_nin (mem_removeFirst_subset hm), ih hys_nd⟩

private theorem not_mem_removeFirst_of_nodup {α : Type} [DecidableEq α] {x : α} {xs : List α}
    (hnd : xs.Nodup) : x ∉ removeFirst x xs := by
  induction xs with
  | nil => intro h; cases h
  | cons y ys ih =>
      obtain ⟨hy_nin, hys_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [removeFirst]
      split_ifs with hyx
      · subst hyx; exact hy_nin
      · intro hm
        rcases List.mem_cons.mp hm with heq | hmem
        · exact hyx heq.symm
        · exact ih hys_nd hmem

private theorem mem_removeFirst_iff_of_nodup {α : Type} [DecidableEq α] {x y : α} {xs : List α}
    (hnd : xs.Nodup) : y ∈ removeFirst x xs ↔ y ∈ xs ∧ y ≠ x := by
  constructor
  · intro hm
    refine ⟨mem_removeFirst_subset hm, fun h => ?_⟩
    subst h
    exact not_mem_removeFirst_of_nodup hnd hm
  · intro ⟨hm, hne⟩
    induction xs with
    | nil => cases hm
    | cons z zs ih =>
        obtain ⟨hz_nin, hzs_nd⟩ := List.nodup_cons.mp hnd
        dsimp only [removeFirst]
        split_ifs with hzx
        · rcases List.mem_cons.mp hm with rfl | hmem
          · exact False.elim (hne hzx)
          · exact hmem
        · rcases List.mem_cons.mp hm with rfl | hmem
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih hzs_nd hmem)

private theorem length_removeFirst_of_mem_cg {α : Type} [DecidableEq α] {x : α} {xs : List α}
    (hx : x ∈ xs) : (removeFirst x xs).length + 1 = xs.length := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
      dsimp only [removeFirst]
      split_ifs with hzx
      · rfl
      · rcases List.mem_cons.mp hx with rfl | hzs
        · exact False.elim (hzx rfl)
        · simp only [List.length_cons]
          have := ih hzs
          omega

/-- **BOGHMP (2006) Lemma 4.6 (Boundary-Expander Peeling Solvability):**
If every nonempty duplicate-free subset `R ⊆ B` has an edge `e ∈ cutEdges G R` inside `Esub`,
then any initial assignment `a₀` can be modified exclusively on `Esub` to satisfy all vertex
parity constraints in `B`. -/
theorem peeling_exists_solution (G : TseitinGraph) (charge : Fin G.numV → Bool) :
    ∀ (k : Nat) (B : List (Fin G.numV)) (Esub : List (Fin G.numE)),
      B.length = k → B.Nodup →
      (∀ R : List (Fin G.numV), R.Nodup → 1 ≤ R.length → (∀ v ∈ R, v ∈ B) →
        ∃ e ∈ cutEdges G R, e ∈ Esub) →
      ∀ a₀ : Assignment G.numE,
        ∃ a : Assignment G.numE,
          (∀ e, e ∉ Esub → a e = a₀ e) ∧
          (∀ v ∈ B, parityAt G v a = charge v) := by
  intro k
  induction k with
  | zero =>
      intro B Esub hlen _ _ a₀
      cases B with
      | nil => exact ⟨a₀, fun _ _ => rfl, fun _ h => nomatch h⟩
      | cons _ _ => simp at hlen
  | succ k' ih =>
      intro B Esub hlen hBnd hex a₀
      obtain ⟨e₁, he₁_cut, he₁_sub⟩ := hex B hBnd (by omega) (fun _ h => h)
      have hxor := mem_cutEdges_cg.mp he₁_cut
      have hcases : ((G.endpoints e₁).1 ∈ B ∧ (G.endpoints e₁).2 ∉ B) ∨
                    ((G.endpoints e₁).2 ∈ B ∧ (G.endpoints e₁).1 ∉ B) := by
        cases h1 : memBool (G.endpoints e₁).1 B <;> cases h2 : memBool (G.endpoints e₁).2 B <;>
          simp [h1, h2] at hxor
        · exact Or.inr ⟨memBool_iff_mem.mp h2, memBool_false_iff.mp h1⟩
        · exact Or.inl ⟨memBool_iff_mem.mp h1, memBool_false_iff.mp h2⟩
      have hstep : ∀ (v₁ : Fin G.numV), v₁ ∈ B →
          ((G.endpoints e₁).1 = v₁ ∧ (G.endpoints e₁).2 ∉ B) ∨
          ((G.endpoints e₁).2 = v₁ ∧ (G.endpoints e₁).1 ∉ B) →
          ∃ a : Assignment G.numE,
            (∀ e, e ∉ Esub → a e = a₀ e) ∧ (∀ v ∈ B, parityAt G v a = charge v) := by
        intro v₁ hv₁_mem hv₁_end
        let B' := removeFirst v₁ B
        have hB'_len : B'.length = k' := by
          have h := length_removeFirst_of_mem_cg hv₁_mem
          dsimp only [B']; omega
        have hB'_nd : B'.Nodup := nodup_removeFirst_ok hBnd
        have hex' : ∀ R : List (Fin G.numV), R.Nodup → 1 ≤ R.length → (∀ v ∈ R, v ∈ B') →
            ∃ e ∈ cutEdges G R, e ∈ removeFirst e₁ Esub := by
          intro R hRnd hRpos hRsub
          obtain ⟨e, he_cut, he_sub⟩ := hex R hRnd hRpos
            (fun v hv => mem_removeFirst_subset (hRsub v hv))
          have hne : e ≠ e₁ := by
            intro heq
            subst heq
            have hxr := mem_cutEdges_cg.mp he_cut
            have h1nin : (G.endpoints e).1 ∉ R := fun h => by
              have hb := (mem_removeFirst_iff_of_nodup hBnd).mp (hRsub _ h)
              rcases hv₁_end with ⟨h1, _⟩ | ⟨_, h1n⟩
              · exact hb.2 h1
              · exact h1n hb.1
            have h2nin : (G.endpoints e).2 ∉ R := fun h => by
              have hb := (mem_removeFirst_iff_of_nodup hBnd).mp (hRsub _ h)
              rcases hv₁_end with ⟨_, h2n⟩ | ⟨h2, _⟩
              · exact h2n hb.1
              · exact hb.2 h2
            rw [memBool_false_iff.mpr h1nin, memBool_false_iff.mpr h2nin] at hxr
            cases hxr
          have hin_rm : e ∈ removeFirst e₁ Esub := by
            clear * - he_sub hne
            induction Esub with
            | nil => cases he_sub
            | cons z zs ihs =>
                dsimp only [removeFirst]
                split_ifs with hze
                · rcases List.mem_cons.mp he_sub with rfl | hzs
                  · exact False.elim (hne hze)
                  · exact hzs
                · rcases List.mem_cons.mp he_sub with rfl | hzs
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (ihs hzs)
          exact ⟨e, he_cut, hin_rm⟩
        obtain ⟨a₁, ha₁_out, ha₁_sat⟩ := ih B' (removeFirst e₁ Esub) hB'_len hB'_nd hex' a₀
        by_cases hpar1 : parityAt G v₁ a₁ = charge v₁
        · refine ⟨a₁, fun e he => ha₁_out e (fun hm => he (mem_removeFirst_subset hm)), fun v hv => ?_⟩
          by_cases hvv₁ : v = v₁
          · subst hvv₁; exact hpar1
          · exact ha₁_sat v ((mem_removeFirst_iff_of_nodup hBnd).mpr ⟨hv, hvv₁⟩)
        · refine ⟨flipEdge a₁ e₁, fun e he => ?_, fun v hv => ?_⟩
          · have hne : e ≠ e₁ := fun h => he (h ▸ he₁_sub)
            dsimp only [flipEdge]
            simp only [hne, ↓reduceIte]
            exact ha₁_out e (fun hm => he (mem_removeFirst_subset hm))
          · rw [parityAt_flipEdge]
            by_cases hvv₁ : v = v₁
            · subst hvv₁
              rcases hv₁_end with ⟨h1, h2n⟩ | ⟨h2, h1n⟩
              · have h2ne : (G.endpoints e₁).2 ≠ v := fun h => h2n (h ▸ hv₁_mem)
                rw [decide_eq_true h1, decide_eq_false h2ne, Bool.xor_false, Bool.true_xor]
                cases hpa : parityAt G v a₁ <;> cases hch : charge v <;> simp_all
              · have h1ne : (G.endpoints e₁).1 ≠ v := fun h => h1n (h ▸ hv₁_mem)
                rw [decide_eq_false h1ne, decide_eq_true h2, Bool.false_xor, Bool.true_xor]
                cases hpa : parityAt G v a₁ <;> cases hch : charge v <;> simp_all
            · have h1ne : (G.endpoints e₁).1 ≠ v := fun h => by
                rcases hv₁_end with ⟨h1, _⟩ | ⟨_, h1n⟩
                · exact hvv₁ (h.symm.trans h1)
                · exact h1n (h ▸ hv)
              have h2ne : (G.endpoints e₁).2 ≠ v := fun h => by
                rcases hv₁_end with ⟨_, h2n⟩ | ⟨h2, _⟩
                · exact h2n (h ▸ hv)
                · exact hvv₁ (h.symm.trans h2)
              rw [decide_eq_false h1ne, decide_eq_false h2ne, Bool.false_xor, Bool.false_xor]
              exact ha₁_sat v ((mem_removeFirst_iff_of_nodup hBnd).mpr ⟨hv, hvv₁⟩)
      rcases hcases with ⟨h1, h2n⟩ | ⟨h2, h1n⟩
      · exact hstep (G.endpoints e₁).1 h1 (Or.inl ⟨rfl, h2n⟩)
      · exact hstep (G.endpoints e₁).2 h2 (Or.inr ⟨rfl, h1n⟩)

/-- Enumerate all Boolean assignments agreeing with `a₀` outside a list of edges `es`. -/
def assignOnList {n : Nat} (a₀ : Assignment n) : List (Fin n) → List (Assignment n)
  | [] => [a₀]
  | e :: es =>
      (assignOnList a₀ es).map (fun a x => if x = e then false else a x) ++
      (assignOnList a₀ es).map (fun a x => if x = e then true else a x)

private theorem assignOnList_spec {n : Nat} (a₀ : Assignment n) :
    ∀ (es : List (Fin n)), es.Nodup →
      (assignOnList a₀ es).Nodup ∧
      (∀ a : Assignment n, a ∈ assignOnList a₀ es ↔ ∀ x, x ∉ es → a x = a₀ x) := by
  intro es
  induction es with
  | nil =>
      intro _
      refine ⟨List.nodup_singleton _, fun a => ?_⟩
      rw [assignOnList, List.mem_singleton]
      exact ⟨fun h x _ => h ▸ rfl, fun h => funext (fun x => h x (fun hm => nomatch hm))⟩
  | cons e es ih =>
      intro hnd
      obtain ⟨he_nin, hes_nd⟩ := List.nodup_cons.mp hnd
      obtain ⟨hnd_es, hiff_es⟩ := ih hes_nd
      let f0 (a : Assignment n) : Assignment n := fun x => if x = e then false else a x
      let f1 (a : Assignment n) : Assignment n := fun x => if x = e then true else a x
      have hf0_inj : ∀ a₁ ∈ assignOnList a₀ es, ∀ a₂ ∈ assignOnList a₀ es, f0 a₁ = f0 a₂ → a₁ = a₂ := by
        intro a₁ h1 a₂ h2 heq
        funext x
        by_cases hxe : x = e
        · subst hxe
          rw [(hiff_es a₁).mp h1 x he_nin, (hiff_es a₂).mp h2 x he_nin]
        · have hx := congrFun heq x
          simpa [f0, hxe] using hx
      have hf1_inj : ∀ a₁ ∈ assignOnList a₀ es, ∀ a₂ ∈ assignOnList a₀ es, f1 a₁ = f1 a₂ → a₁ = a₂ := by
        intro a₁ h1 a₂ h2 heq
        funext x
        by_cases hxe : x = e
        · subst hxe
          rw [(hiff_es a₁).mp h1 x he_nin, (hiff_es a₂).mp h2 x he_nin]
        · have hx := congrFun heq x
          simpa [f1, hxe] using hx
      have hnd_map : ∀ (f : Assignment n → Assignment n),
          (∀ a₁ ∈ assignOnList a₀ es, ∀ a₂ ∈ assignOnList a₀ es, f a₁ = f a₂ → a₁ = a₂) →
          ((assignOnList a₀ es).map f).Nodup := by
        intro f hinj
        have hgen : ∀ (l : List (Assignment n)), l.Nodup →
            (∀ a₁ ∈ l, ∀ a₂ ∈ l, f a₁ = f a₂ → a₁ = a₂) → (l.map f).Nodup := by
          intro l hln hfi
          induction l with
          | nil => exact List.nodup_nil
          | cons y ys ihy =>
              obtain ⟨hy_n, hys_n⟩ := List.nodup_cons.mp hln
              refine List.nodup_cons.mpr ⟨fun hm => ?_, ihy hys_n (fun u hu v hv =>
                hfi u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))⟩
              obtain ⟨z, hz, heq⟩ := List.mem_map.mp hm
              have hzy := hfi z (List.mem_cons_of_mem _ hz) y List.mem_cons_self heq
              exact hy_n (hzy ▸ hz)
        exact hgen _ hnd_es hinj
      refine ⟨?_, ?_⟩
      · dsimp only [assignOnList]
        refine List.nodup_append.mpr ⟨hnd_map f0 hf0_inj, hnd_map f1 hf1_inj, fun a ha b hb heq => ?_⟩
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
        have hfe := congrFun heq e
        simp [f0, f1] at hfe
      · intro a
        dsimp only [assignOnList]
        rw [List.mem_append, List.mem_map, List.mem_map]
        constructor
        · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) x hx
          · have hxe : x ≠ e := fun h => hx (h ▸ List.mem_cons_self)
            have hxes : x ∉ es := fun h => hx (List.mem_cons_of_mem _ h)
            simp [hxe, (hiff_es u).mp hu x hxes]
          · have hxe : x ≠ e := fun h => hx (h ▸ List.mem_cons_self)
            have hxes : x ∉ es := fun h => hx (List.mem_cons_of_mem _ h)
            simp [hxe, (hiff_es u).mp hu x hxes]
        · intro hout
          let u : Assignment n := fun x => if x = e then a₀ e else a x
          have hu : u ∈ assignOnList a₀ es := by
            rw [hiff_es]
            intro x hx
            by_cases hxe : x = e
            · subst hxe; simp [u]
            · simp [u, hxe, hout x (fun hm => by
                rcases List.mem_cons.mp hm with rfl | h2
                · exact hxe rfl
                · exact hx h2)]
          cases hae : a e
          · refine Or.inl ⟨u, hu, ?_⟩
            funext x
            by_cases hxe : x = e
            · subst hxe; simp [hae]
            · simp [u, hxe]
          · refine Or.inr ⟨u, hu, ?_⟩
            funext x
            by_cases hxe : x = e
            · subst hxe; simp [hae]
            · simp [u, hxe]

private theorem xorList_xor_cg {α : Type} (f g : α → Bool) (xs : List α) :
    xorList (fun x => xor (f x) (g x)) xs = xor (xorList f xs) (xorList g xs) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
      simp only [xorList, ih]
      cases f y <;> cases g y <;> cases xorList f ys <;> cases xorList g ys <;> rfl

/-- Patch point `x` on edges in `es` using Boolean assignment `a`. -/
def patchPoint {n : Nat} (x : Fin n → ℚ) (es : List (Fin n)) (a : Assignment n) : Fin n → ℚ :=
  fun e => if memBool e es then (if a e then 1 else 0) else x e

private def decEqAssign {n : Nat} : DecidableEq (Assignment n) := fun a b =>
  if h : (List.finRange n).all (fun i => a i == b i) = true then
    isTrue (funext fun i => beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_finRange i)))
  else
    isFalse fun hab => h (List.all_eq_true.mpr fun i _ => beq_iff_eq.mpr (congrFun hab i))

private theorem nodup_bijection_filter_eq {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (p : α → Bool) (f : α → α)
    (hmem : ∀ x ∈ l, f x ∈ l)
    (hinv : ∀ x, f (f x) = x)
    (hflip : ∀ x, p (f x) = !p x) :
    (l.filter p).length = (l.filter (fun x => !p x)).length := by
  have hlen_le : ∀ (A B : List α), A.Nodup → (∀ x ∈ A, f x ∈ B) → A.length ≤ B.length := by
    intro A B hAnd hmap
    have hsub : ∀ x ∈ A.map f, x ∈ B := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hmap y hy
    have hm_nd : (A.map f).Nodup := by
      have hgen : ∀ (xs : List α), xs.Nodup → (xs.map f).Nodup := by
        intro xs hxs
        induction xs with
        | nil => exact List.nodup_nil
        | cons u us ih =>
            obtain ⟨hu, hus⟩ := List.nodup_cons.mp hxs
            refine List.nodup_cons.mpr ⟨fun hm => ?_, ih hus⟩
            obtain ⟨v, hv, heq⟩ := List.mem_map.mp hm
            have hvu : v = u := by rw [← hinv v, ← hinv u, heq]
            exact hu (hvu ▸ hv)
      exact hgen A hAnd
    have hle := nodup_length_le_of_subset (A.map f) B hm_nd hsub
    rwa [List.length_map] at hle
  refine Nat.le_antisymm ?_ ?_
  · refine hlen_le _ _ (hnd.filter _) fun x hx => ?_
    obtain ⟨hxl, hpx⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨hmem x hxl, by rw [hflip, hpx]; rfl⟩
  · refine hlen_le _ _ (hnd.filter _) fun x hx => ?_
    obtain ⟨hxl, hpx⟩ := List.mem_filter.mp hx
    refine List.mem_filter.mpr ⟨hmem x hxl, ?_⟩
    rw [hflip]
    cases hp : p x <;> simp [hp] at hpx ⊢

/-- **BOGHMP (2006) Lemma 4.5 (Uniform Average of Parity Solutions):**
Given `Esub = actInc G x B`, if for every `e* ∈ Esub` and `b ∈ {false, true}` there exists a
Boolean assignment agreeing with `ratToAssign x` outside `Esub`, satisfying `B`, and setting
`e* ↦ b`, then the list `Y` of patched points for all such solutions is nonempty and averages to `x`. -/
theorem parity_solutions_average_half (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (x : Fin G.numE → ℚ) (B : List (Fin G.numV))
    (hE_ne : actInc G x B ≠ [])
    (hreach : ∀ e ∈ actInc G x B, ∀ b : Bool,
      ∃ a : Assignment G.numE,
        (∀ e', e' ∉ actInc G x B → a e' = ratToAssign x e') ∧
        (∀ v ∈ B, parityAt G v a = charge v) ∧
        a e = b) :
    ∃ Sol : List (Assignment G.numE),
      Sol ≠ [] ∧
      (∀ a ∈ Sol, (∀ e', e' ∉ actInc G x B → a e' = ratToAssign x e') ∧
                  (∀ v ∈ B, parityAt G v a = charge v)) ∧
      (∀ e : Fin G.numE,
        ratSum (Sol.map (patchPoint x (actInc G x B))) (fun y => y e) =
          (Sol.length : ℚ) * x e) := by
  let Esub := actInc G x B
  have hEsub_nd : Esub.Nodup := (List.nodup_finRange G.numE).filter _
  obtain ⟨hall_nd, hall_iff⟩ := assignOnList_spec (ratToAssign x) Esub hEsub_nd
  let satB (a : Assignment G.numE) : Bool := B.all (fun v => decide (parityAt G v a = charge v))
  let Sol := (assignOnList (ratToAssign x) Esub).filter satB
  have hSol_nd : Sol.Nodup := hall_nd.filter _
  have hSol_iff : ∀ a, a ∈ Sol ↔
      (∀ e', e' ∉ Esub → a e' = ratToAssign x e') ∧ (∀ v ∈ B, parityAt G v a = charge v) := by
    intro a
    dsimp only [Sol, satB]
    rw [List.mem_filter, hall_iff, List.all_eq_true]
    exact ⟨fun ⟨ho, hs⟩ => ⟨ho, fun v hv => of_decide_eq_true (hs v hv)⟩,
           fun ⟨ho, hs⟩ => ⟨ho, fun v hv => decide_eq_true (hs v hv)⟩⟩
  cases hE : Esub with
  | nil => exact absurd hE hE_ne
  | cons e₀ _ =>
      have he₀ : e₀ ∈ Esub := hE ▸ List.mem_cons_self
      obtain ⟨a_ex, ha_out, ha_sat, _⟩ := hreach e₀ he₀ false
      have hSol_ne : Sol ≠ [] := by
        intro hnil
        have hin : a_ex ∈ Sol := (hSol_iff a_ex).mpr ⟨ha_out, ha_sat⟩
        rw [hnil] at hin; cases hin
      refine ⟨Sol, hSol_ne, fun a ha => (hSol_iff a).mp ha, fun e => ?_⟩
      rw [ratSum_map]
      by_cases he : e ∈ Esub
      · have hx_half : x e = (1 : ℚ) / 2 := by
          have hf := (List.mem_filter.mp he).2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
          exact hf.1
        obtain ⟨a₀, ha₀_out, ha₀_sat, ha₀_e⟩ := hreach e he false
        obtain ⟨a₁, ha₁_out, ha₁_sat, ha₁_e⟩ := hreach e he true
        let f (a : Assignment G.numE) : Assignment G.numE :=
          fun e' => xor (a e') (xor (a₀ e') (a₁ e'))
        have hf_mem : ∀ a ∈ Sol, f a ∈ Sol := by
          intro a ha
          obtain ⟨ha_o, ha_s⟩ := (hSol_iff a).mp ha
          refine (hSol_iff (f a)).mpr ⟨fun e' he' => ?_, fun v hv => ?_⟩
          · dsimp only [f]
            rw [ha_o e' he', ha₀_out e' he', ha₁_out e' he', Bool.xor_self, Bool.xor_false]
          · dsimp only [parityAt, f]
            rw [xorList_xor_cg, xorList_xor_cg]
            change xor (parityAt G v a) (xor (parityAt G v a₀) (parityAt G v a₁)) = charge v
            rw [ha_s v hv, ha₀_sat v hv, ha₁_sat v hv, Bool.xor_self, Bool.xor_false]
        have hf_inv : ∀ a, f (f a) = a := by
          intro a; funext e'; dsimp only [f]
          cases a e' <;> cases a₀ e' <;> cases a₁ e' <;> rfl
        have hf_flip : ∀ a, f a e = !a e := by
          intro a; dsimp only [f]
          rw [ha₀_e, ha₁_e]; cases a e <;> rfl
        have heq_cnt := @nodup_bijection_filter_eq (Assignment G.numE) decEqAssign
          Sol hSol_nd (fun a => a e) f hf_mem hf_inv hf_flip
        have htot_cnt : (Sol.filter (fun a => a e)).length +
            (Sol.filter (fun a => !a e)).length = Sol.length := by
          clear * -; induction Sol with
          | nil => rfl
          | cons y ys ih =>
              simp only [List.filter_cons, List.length_cons]
              cases y e <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.not_true,
                List.length_cons] <;> omega
        have h2cnt : 2 * (Sol.filter (fun a => a e)).length = Sol.length := by omega
        have hsum_eq : ratSum Sol (fun a => patchPoint x Esub a e) =
            ((Sol.filter (fun a => a e)).length : ℚ) := by
          have hmb : memBool e Esub = true := memBool_iff_mem.mpr he
          have hgen : ∀ (l : List (Assignment G.numE)),
              ratSum l (fun a => patchPoint x Esub a e) = ((l.filter (fun a => a e)).length : ℚ) := by
            intro l
            induction l with
            | nil => simp
            | cons y ys ih =>
                rw [ratSum_cons, ih, List.filter_cons]
                dsimp only [patchPoint]
                rw [hmb]
                cases y e
                · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
                · simp only [↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]
          exact hgen Sol
        rw [hsum_eq, hx_half]
        have h2q : (2 : ℚ) * ((Sol.filter (fun a => a e)).length : ℚ) = (Sol.length : ℚ) := by
          have := congrArg (fun k : Nat => (k : ℚ)) h2cnt
          simpa [Nat.cast_mul] using this
        calc ((Sol.filter (fun a => a e)).length : ℚ)
            = ((1 : ℚ) / 2) * ((2 : ℚ) * ((Sol.filter (fun a => a e)).length : ℚ)) := by
                rw [← mul_assoc, rat_half_mul_two, one_mul]
          _ = ((1 : ℚ) / 2) * (Sol.length : ℚ) := by rw [h2q]
          _ = (Sol.length : ℚ) * ((1 : ℚ) / 2) := mul_comm _ _
      · have hmb : memBool e Esub = false := memBool_false_iff.mpr he
        have hcongr : ratSum Sol (fun a => patchPoint x Esub a e) = ratSum Sol (fun _ => x e) :=
          ratSum_congr fun a _ => by simp [patchPoint, hmb]
        rw [hcongr, ratSum_const]

/-- All sublists of a finite list `xs` (computable power-list enumeration). -/
def allSublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => allSublists xs ++ (allSublists xs).map (fun s => x :: s)

private theorem mem_allSublists_filter {α : Type} :
    ∀ (xs : List α) (p : α → Bool), xs.filter p ∈ allSublists xs
  | [], _ => List.mem_cons_self
  | x :: xs, p => by
      dsimp only [allSublists]
      rw [List.filter_cons]
      cases p x
      · exact List.mem_append_left _ (mem_allSublists_filter xs p)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨xs.filter p, mem_allSublists_filter xs p, rfl⟩)

private theorem allSublists_props {α : Type} :
    ∀ {xs s : List α}, xs.Nodup → s ∈ allSublists xs → s.Nodup ∧ ∀ y ∈ s, y ∈ xs
  | [], s, _, hs => by
      rcases List.mem_singleton.mp hs with rfl
      exact ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | x :: xs, s, hnd, hs => by
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
      rcases List.mem_append.mp hs with h1 | h2
      · obtain ⟨hs_nd, hs_sub⟩ := allSublists_props hxs_nd h1
        exact ⟨hs_nd, fun y hy => List.mem_cons_of_mem _ (hs_sub y hy)⟩
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h2
        obtain ⟨ht_nd, ht_sub⟩ := allSublists_props hxs_nd ht
        exact ⟨List.nodup_cons.mpr ⟨fun hm => hx_nin (ht_sub x hm), ht_nd⟩,
          fun y hy => by
            rcases List.mem_cons.mp hy with rfl | hyt
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ht_sub y hyt)⟩

private theorem list_exists_max_length {α : Type} :
    ∀ (ls : List (List α)), ls ≠ [] → ∃ B ∈ ls, ∀ R ∈ ls, R.length ≤ B.length
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_cons_self, fun R hR => by
      rcases List.mem_singleton.mp hR with rfl; exact Nat.le_refl _⟩
  | a :: b :: rs, _ => by
      obtain ⟨B, hB_mem, hB_max⟩ := list_exists_max_length (b :: rs) (List.cons_ne_nil _ _)
      by_cases hab : a.length ≤ B.length
      · refine ⟨B, List.mem_cons_of_mem _ hB_mem, fun R hR => ?_⟩
        rcases List.mem_cons.mp hR with rfl | hrest
        · exact hab
        · exact hB_max R hrest
      · refine ⟨a, List.mem_cons_self, fun R hR => ?_⟩
        rcases List.mem_cons.mp hR with rfl | hrest
        · exact Nat.le_refl _
        · exact Nat.le_trans (hB_max R hrest) (by omega)

/-- Game invariant for BOGHMP (2006) Theorem 4.7 on `tseitinCNF G charge`. -/
structure TseitinGameInv (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (r : Nat) (x : Fin G.numE → ℚ) (S : List (Fin G.numV)) (Eadv : List (Fin G.numE)) : Prop where
  half : HalfIntegral x
  S_nd : S.Nodup
  Eadv_nd : Eadv.Nodup
  S_lt : S.length < r
  nonhalf_iff : ∀ e : Fin G.numE,
    x e ≠ (1 : ℚ) / 2 ↔ e ∈ Eadv ∨ (G.endpoints e).1 ∈ S ∨ (G.endpoints e).2 ∈ S
  S_sat : ∀ v ∈ S, parityAt G v (ratToAssign x) = charge v
  cut_bound : ((cutEdges G S).filter (fun e => !memBool e Eadv)).length ≤ 2 * S.length
  rem_exp : ∀ R : List (Fin G.numV), R.Nodup → (∀ v ∈ R, v ∉ S) →
    1 ≤ R.length → R.length ≤ r - S.length → 2 * R.length < (actCut G x R).length

private theorem filter_length_le_of_subset_nodup {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (h1 : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length :=
  nodup_length_le_of_subset l₁ l₂ h1 hsub

private theorem cutEdges_congr_mem (G : TseitinGraph) {R₁ R₂ : List (Fin G.numV)}
    (heq : ∀ v, v ∈ R₁ ↔ v ∈ R₂) : cutEdges G R₁ = cutEdges G R₂ := by
  dsimp only [cutEdges]
  refine List.filter_congr fun e _ => ?_
  have hb : ∀ v, memBool v R₁ = memBool v R₂ := fun v => by
    cases h1 : memBool v R₁ <;> cases h2 : memBool v R₂
    · rfl
    · exact False.elim ((memBool_false_iff.mp h1) ((heq v).mpr (memBool_iff_mem.mp h2)))
    · exact False.elim ((memBool_false_iff.mp h2) ((heq v).mp (memBool_iff_mem.mp h1)))
    · rfl
  rw [hb, hb]

private theorem actCut_update_ge (G : TseitinGraph) (x : Fin G.numE → ℚ) (e : Fin G.numE)
    (val : ℚ) (R : List (Fin G.numV)) :
    (actCut G x R).length ≤ (actCut G (updatePoint x e val) R).length + 1 := by
  have hnd : (actCut G x R).Nodup := ((List.nodup_finRange G.numE).filter _).filter _
  have hsub : ∀ e' ∈ actCut G x R, e' ∈ e :: actCut G (updatePoint x e val) R := by
    intro e' he'
    by_cases heq : e' = e
    · subst heq; exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ ?_
      obtain ⟨hcut, hh⟩ := List.mem_filter.mp he'
      refine List.mem_filter.mpr ⟨hcut, ?_⟩
      rw [updatePoint_ne x heq]
      exact hh
  have hle := nodup_length_le_of_subset _ _ hnd hsub
  simpa using hle

/-- **BOGHMP (2006) Theorem 4.7 (`tseitin_proverWin_of_expansion`):**
On any `(r, 2 + p / q)`-edge-expander `G` with `r ≥ 1`, starting from any valid game state
`TseitinGameInv G charge r x S Eadv`, the Prover wins `m` adversary moves whenever
`q * (Eadv.length + m) < p * r`. -/
theorem tseitin_proverWin_of_expansion (G : TseitinGraph) (charge : Fin G.numV → Bool)
    {r p q : Nat} (hexp : EdgeExpander G r p q) :
    ∀ (m : Nat) (x : Fin G.numE → ℚ) (S : List (Fin G.numV)) (Eadv : List (Fin G.numE)),
      TseitinGameInv G charge r x S Eadv →
      q * (Eadv.length + m) < p * r →
      ProverWin (cnfToPolySystem (tseitinCNF G charge)) x m := by
  intro m
  induction m with
  | zero =>
      intro x S Eadv hinv _
      refine .base (tseitin_fracSol_of_halfIntegral G charge hinv.half fun v => ?_)
      by_cases hvS : v ∈ S
      · refine Or.inr ⟨fun e he => ?_, hinv.S_sat v hvS⟩
        rw [hinv.nonhalf_iff]
        rcases mem_incEdges_cg.mp he with h1 | h2
        · exact Or.inr (Or.inl (h1 ▸ hvS))
        · exact Or.inr (Or.inr (h2 ▸ hvS))
      · refine Or.inl ?_
        have h1 : [v].length = 1 := rfl
        have hrem := hinv.rem_exp [v] (List.nodup_singleton v)
          (fun w hw => by rcases List.mem_singleton.mp hw with rfl; exact hvS)
          (Nat.le_refl 1) (by have := hinv.S_lt; omega)
        dsimp only [actCut] at hrem
        rw [cutEdges_singleton_eq_incEdges] at hrem
        omega
  | succ m' ih =>
      intro x S Eadv hinv hbudget
      have hstay_budget : q * (Eadv.length + m') < p * r :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_left q (Nat.le_succ _)) hbudget
      have hbranch : ∀ (e : Fin G.numE), x e = (1 : ℚ) / 2 → ∀ (val : ℚ), (val = 0 ∨ val = 1) →
          ProverWin (cnfToPolySystem (tseitinCNF G charge)) (updatePoint x e val) m' := by
        intro e he_half val hval01
        have he_nin_adv : e ∉ Eadv := fun hm =>
          ((hinv.nonhalf_iff e).mpr (Or.inl hm)) he_half
        have hval_ne : val ≠ (1 : ℚ) / 2 := by
          rcases hval01 with rfl | rfl
          · exact rat_zero_ne_half
          · exact rat_one_ne_half
        let x' := updatePoint x e val
        have hx'_half : HalfIntegral x' := by
          rcases hval01 with rfl | rfl
          · exact halfIntegral_update_zero hinv.half e
          · exact halfIntegral_update_one hinv.half e
        let Eadv' := e :: Eadv
        have hEadv'_nd : Eadv'.Nodup := List.nodup_cons.mpr ⟨he_nin_adv, hinv.Eadv_nd⟩
        have hx'_nonhalf : ∀ e' : Fin G.numE,
            x' e' ≠ (1 : ℚ) / 2 ↔ e' ∈ Eadv' ∨ (G.endpoints e').1 ∈ S ∨ (G.endpoints e').2 ∈ S := by
          intro e'
          by_cases heq : e' = e
          · subst heq
            simp only [x', updatePoint_self, Eadv', List.mem_cons, true_or]
            exact ⟨fun _ => trivial, fun _ => hval_ne⟩
          · dsimp only [x', Eadv']
            rw [updatePoint_ne x heq, hinv.nonhalf_iff e', List.mem_cons]
            exact ⟨fun h => h.elim (fun hm => Or.inl (Or.inr hm)) Or.inr,
              fun h => h.elim (fun hm => Or.inl (hm.elim (fun h' => absurd h' heq) id)) Or.inr⟩
        have hS_sat' : ∀ v ∈ S, parityAt G v (ratToAssign x') = charge v := by
          intro v hv
          have heq_inc : ∀ e' ∈ incEdges G v, ratToAssign x' e' = ratToAssign x e' := by
            intro e' he'
            have hne : e' ≠ e := fun h => by
              subst h
              rcases mem_incEdges_cg.mp he' with h1 | h2
              · exact ((hinv.nonhalf_iff e').mpr (Or.inr (Or.inl (h1 ▸ hv)))) he_half
              · exact ((hinv.nonhalf_iff e').mpr (Or.inr (Or.inr (h2 ▸ hv)))) he_half
            dsimp only [ratToAssign, x']
            rw [updatePoint_ne x hne]
          have hpar_eq : parityAt G v (ratToAssign x') = parityAt G v (ratToAssign x) := by
            dsimp only [parityAt]
            have hgen : ∀ (es : List (Fin G.numE)), (∀ e' ∈ es, ratToAssign x' e' = ratToAssign x e') →
                xorList (ratToAssign x') es = xorList (ratToAssign x) es := by
              intro es hes
              induction es with
              | nil => rfl
              | cons u us ihs =>
                  simp only [xorList, hes u List.mem_cons_self,
                    ihs (fun z hz => hes z (List.mem_cons_of_mem _ hz))]
            exact hgen _ heq_inc
          rw [hpar_eq]
          exact hinv.S_sat v hv
        have hcut_bound' : ((cutEdges G S).filter (fun e' => !memBool e' Eadv')).length ≤ 2 * S.length := by
          refine Nat.le_trans ?_ hinv.cut_bound
          refine filter_length_le_of_subset_nodup (((List.nodup_finRange G.numE).filter _).filter _) ?_
          intro e' he'
          obtain ⟨h1, h2⟩ := List.mem_filter.mp he'
          refine List.mem_filter.mpr ⟨h1, ?_⟩
          have hnin : e' ∉ Eadv' := memBool_false_iff.mp (bool_eq_false_of_not_true h2)
          have hnin' : e' ∉ Eadv := fun hm => hnin (List.mem_cons_of_mem _ hm)
          rw [memBool_false_iff.mpr hnin']; rfl
        have hrem_ge : ∀ R : List (Fin G.numV), R.Nodup → (∀ v ∈ R, v ∉ S) →
            1 ≤ R.length → R.length ≤ r - S.length → 2 * R.length ≤ (actCut G x' R).length := by
          intro R hRnd hRdisj hR1 hRle
          have hprev := hinv.rem_exp R hRnd hRdisj hR1 hRle
          have hdrop := actCut_update_ge G x e val R
          dsimp only [x']
          omega
        let Vrem := (List.finRange G.numV).filter (fun v => !memBool v S)
        have hVrem_nd : Vrem.Nodup := (List.nodup_finRange G.numV).filter _
        let bad (R : List (Fin G.numV)) : Bool :=
          decide (1 ≤ R.length) && decide (R.length ≤ r - S.length) &&
          decide ((actCut G x' R).length ≤ 2 * R.length)
        let bads := (allSublists Vrem).filter bad
        cases hbads : bads with
        | nil =>
            have hrem' : ∀ R : List (Fin G.numV), R.Nodup → (∀ v ∈ R, v ∉ S) →
                1 ≤ R.length → R.length ≤ r - S.length → 2 * R.length < (actCut G x' R).length := by
              intro R hRnd hRdisj hR1 hRle
              by_contra hnot
              have hle2 : (actCut G x' R).length ≤ 2 * R.length := Nat.le_of_not_lt hnot
              let R₀ := Vrem.filter (fun v => memBool v R)
              have hR₀_sub : R₀ ∈ allSublists Vrem := mem_allSublists_filter Vrem _
              have hR₀_iff : ∀ v, v ∈ R₀ ↔ v ∈ R := by
                intro v
                dsimp only [R₀, Vrem]
                rw [List.mem_filter, List.mem_filter, memBool_iff_mem]
                refine ⟨fun h => h.2, fun hv => ⟨⟨List.mem_finRange v, ?_⟩, hv⟩⟩
                rw [memBool_false_iff.mpr (hRdisj v hv)]; rfl
              have hR₀_nd : R₀.Nodup := hVrem_nd.filter _
              have hR₀_len : R₀.length = R.length :=
                Nat.le_antisymm
                  (nodup_length_le_of_subset R₀ R hR₀_nd (fun v hv => (hR₀_iff v).mp hv))
                  (nodup_length_le_of_subset R R₀ hRnd (fun v hv => (hR₀_iff v).mpr hv))
              have hR₀_cut : actCut G x' R₀ = actCut G x' R := by
                dsimp only [actCut]
                rw [cutEdges_congr_mem G hR₀_iff]
              have hR₀_bad : bad R₀ = true := by
                dsimp only [bad]
                rw [hR₀_len, hR₀_cut]
                simp [hR1, hRle, hle2]
              have hin : R₀ ∈ bads := List.mem_filter.mpr ⟨hR₀_sub, hR₀_bad⟩
              rw [hbads] at hin; cases hin
            refine ih x' S Eadv' ⟨hx'_half, hinv.S_nd, hEadv'_nd, hinv.S_lt,
              hx'_nonhalf, hS_sat', hcut_bound', hrem'⟩ ?_
            have hlen_e : Eadv'.length + m' = Eadv.length + (m' + 1) := by
              dsimp only [Eadv']; simp; omega
            rw [hlen_e]; exact hbudget
        | cons b₀ bs =>
            obtain ⟨B, hB_mem, hB_max⟩ := list_exists_max_length bads (hbads ▸ List.cons_ne_nil _ _)
            obtain ⟨hB_sub, hB_bad⟩ := List.mem_filter.mp hB_mem
            obtain ⟨hB_nd, hB_inV⟩ := allSublists_props hVrem_nd hB_sub
            have hB_disj : ∀ v ∈ B, v ∉ S := fun v hv => by
              have hf := (List.mem_filter.mp (hB_inV v hv)).2
              exact memBool_false_iff.mp (bool_eq_false_of_not_true hf)
            simp only [bad, Bool.and_eq_true, decide_eq_true_eq] at hB_bad
            obtain ⟨⟨hB_pos, hB_le⟩, hB_cut_le⟩ := hB_bad
            let S' := S ++ B
            have hS'_nd : S'.Nodup :=
              List.nodup_append.mpr ⟨hinv.S_nd, hB_nd, fun a ha b hb heq => hB_disj b hb (heq ▸ ha)⟩
            have hS'_cut_bound : ((cutEdges G S').filter (fun e' => !memBool e' Eadv')).length ≤
                2 * S'.length := by
              have hpart : ∀ e' ∈ (cutEdges G S').filter (fun e' => !memBool e' Eadv'),
                  e' ∈ (cutEdges G S).filter (fun e' => !memBool e' Eadv') ++ actCut G x' B := by
                intro e' he'
                obtain ⟨hcut_s', hnin_b⟩ := List.mem_filter.mp he'
                have hnin_adv : e' ∉ Eadv' := memBool_false_iff.mp (bool_eq_false_of_not_true hnin_b)
                have hxs' := mem_cutEdges_cg.mp hcut_s'
                have hmem_app : ∀ v, memBool v S' = (memBool v S || memBool v B) := fun v => by
                  cases h1 : memBool v S <;> cases h2 : memBool v B
                  · exact memBool_false_iff.mpr (fun hm => by
                      rcases List.mem_append.mp hm with hs | hb
                      · exact memBool_false_iff.mp h1 hs
                      · exact memBool_false_iff.mp h2 hb)
                  · exact memBool_iff_mem.mpr (List.mem_append_right _ (memBool_iff_mem.mp h2))
                  · exact memBool_iff_mem.mpr (List.mem_append_left _ (memBool_iff_mem.mp h1))
                  · exact memBool_iff_mem.mpr (List.mem_append_left _ (memBool_iff_mem.mp h1))
                rw [hmem_app, hmem_app] at hxs'
                cases hs1 : memBool (G.endpoints e').1 S <;>
                  cases hb1 : memBool (G.endpoints e').1 B <;>
                  cases hs2 : memBool (G.endpoints e').2 S <;>
                  cases hb2 : memBool (G.endpoints e').2 B <;>
                  simp [hs1, hb1, hs2, hb2] at hxs'
                · refine List.mem_append_right _ (List.mem_filter.mpr ⟨?_, ?_⟩)
                  · exact mem_cutEdges_cg.mpr (by rw [hb1, hb2]; rfl)
                  · have hh : x' e' = (1 : ℚ) / 2 := by
                      by_contra hne
                      rcases (hx'_nonhalf e').mp hne with ha | h1 | h2
                      · exact hnin_adv ha
                      · exact memBool_false_iff.mp hs1 h1
                      · exact memBool_false_iff.mp hs2 h2
                    exact decide_eq_true hh
                · exact List.mem_append_left _ (List.mem_filter.mpr
                    ⟨mem_cutEdges_cg.mpr (by rw [hs1, hs2]; rfl), hnin_b⟩)
                · exact List.mem_append_left _ (List.mem_filter.mpr
                    ⟨mem_cutEdges_cg.mpr (by rw [hs1, hs2]; rfl), hnin_b⟩)
                · refine List.mem_append_right _ (List.mem_filter.mpr ⟨?_, ?_⟩)
                  · exact mem_cutEdges_cg.mpr (by rw [hb1, hb2]; rfl)
                  · have hh : x' e' = (1 : ℚ) / 2 := by
                      by_contra hne
                      rcases (hx'_nonhalf e').mp hne with ha | h1 | h2
                      · exact hnin_adv ha
                      · exact memBool_false_iff.mp hs1 h1
                      · exact memBool_false_iff.mp hs2 h2
                    exact decide_eq_true hh
                · exact List.mem_append_left _ (List.mem_filter.mpr
                    ⟨mem_cutEdges_cg.mpr (by rw [hs1, hs2]; rfl), hnin_b⟩)
                · exact List.mem_append_left _ (List.mem_filter.mpr
                    ⟨mem_cutEdges_cg.mpr (by rw [hs1, hs2]; rfl), hnin_b⟩)
              have hle := nodup_length_le_of_subset
                ((cutEdges G S').filter (fun e' => !memBool e' Eadv'))
                ((cutEdges G S).filter (fun e' => !memBool e' Eadv') ++ actCut G x' B)
                (((List.nodup_finRange G.numE).filter _).filter _) hpart
              rw [List.length_append] at hle
              have hlen_s' : S'.length = S.length + B.length := List.length_append
              omega
            have hS'_lt : S'.length < r := by
              by_contra hge
              have hlen_s' : S'.length = S.length + B.length := List.length_append
              have heq_r : S'.length = r := by omega
              have hexp_s' := hexp.2.2 S' hS'_nd (by omega) (by omega)
              have hcut_tot : (cutEdges G S').length ≤
                  ((cutEdges G S').filter (fun e' => !memBool e' Eadv')).length + Eadv'.length := by
                have hsub : ∀ e' ∈ cutEdges G S',
                    e' ∈ (cutEdges G S').filter (fun e' => !memBool e' Eadv') ++ Eadv' := by
                  intro e' he'
                  by_cases hm : e' ∈ Eadv'
                  · exact List.mem_append_right _ hm
                  · exact List.mem_append_left _ (List.mem_filter.mpr ⟨he', by rw [memBool_false_iff.mpr hm]; rfl⟩)
                have hle := nodup_length_le_of_subset (cutEdges G S')
                  ((cutEdges G S').filter (fun e' => !memBool e' Eadv') ++ Eadv')
                  ((List.nodup_finRange G.numE).filter _) hsub
                simpa [List.length_append] using hle
              have hlen_e : Eadv'.length ≤ Eadv.length + (m' + 1) := by
                dsimp only [Eadv']; simp
              have hq1 : q * (cutEdges G S').length ≤ q * (2 * r + Eadv'.length) :=
                Nat.mul_le_mul_left q (by omega)
              have hq2 : q * (2 * r + Eadv'.length) = 2 * q * r + q * Eadv'.length := by
                rw [Nat.mul_add, Nat.mul_left_comm, ← Nat.mul_assoc]
              have hq3 : (2 * q + p) * r = 2 * q * r + p * r := by
                rw [Nat.add_mul]
              rw [heq_r] at hexp_s'
              have hq4 : q * Eadv'.length ≤ q * (Eadv.length + (m' + 1)) :=
                Nat.mul_le_mul_left q hlen_e
              omega
            let Esub := actInc G x' B
            have hreach : ∀ eStar ∈ Esub, ∀ b : Bool,
                ∃ a : Assignment G.numE,
                  (∀ e', e' ∉ Esub → a e' = ratToAssign x' e') ∧
                  (∀ v ∈ B, parityAt G v a = charge v) ∧
                  a eStar = b := by
              intro eStar heStar b
              let Esub' := removeFirst eStar Esub
              let a₀ : Assignment G.numE := fun e' => if e' = eStar then b else ratToAssign x' e'
              have hex_peel : ∀ R : List (Fin G.numV), R.Nodup → 1 ≤ R.length → (∀ v ∈ R, v ∈ B) →
                  ∃ e' ∈ cutEdges G R, e' ∈ Esub' := by
                intro R hRnd hRpos hRsub
                have hge2 := hrem_ge R hRnd (fun v hv => hB_disj v (hRsub v hv))
                  hRpos (Nat.le_trans (nodup_length_le_of_subset R B hRnd hRsub) hB_le)
                have hcut_sub : ∀ e' ∈ actCut G x' R, e' ∈ Esub := by
                  intro e' he'
                  obtain ⟨hcut, hh⟩ := List.mem_filter.mp he'
                  refine List.mem_filter.mpr ⟨List.mem_finRange e', ?_⟩
                  rw [hh, Bool.true_and]
                  have hxr := mem_cutEdges_cg.mp hcut
                  cases h1 : memBool (G.endpoints e').1 R <;>
                    cases h2 : memBool (G.endpoints e').2 R <;>
                    simp [h1, h2] at hxr
                  · rw [memBool_iff_mem.mpr (hRsub _ (memBool_iff_mem.mp h2)), Bool.or_true]
                  · rw [memBool_iff_mem.mpr (hRsub _ (memBool_iff_mem.mp h1)), Bool.true_or]
                let cand := (actCut G x' R).filter (fun e' => decide (e' ≠ eStar))
                have hcand_pos : 1 ≤ cand.length := by
                  have hsub : ∀ e' ∈ actCut G x' R, e' ∈ eStar :: cand := by
                    intro e' he'
                    by_cases heq : e' = eStar
                    · subst heq; exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨he', decide_eq_true heq⟩)
                  have hle := nodup_length_le_of_subset (actCut G x' R) (eStar :: cand)
                    (((List.nodup_finRange G.numE).filter _).filter _) hsub
                  simp only [List.length_cons] at hle
                  omega
                cases hc : cand with
                | nil => simp [hc] at hcand_pos
                | cons e' _ =>
                    have hm : e' ∈ cand := hc ▸ List.mem_cons_self
                    obtain ⟨hact_m, hne_b⟩ := List.mem_filter.mp hm
                    have hne : e' ≠ eStar := of_decide_eq_true hne_b
                    have hcut_m : e' ∈ cutEdges G R := (List.mem_filter.mp hact_m).1
                    have hesub_m : e' ∈ Esub := hcut_sub e' hact_m
                    have hEsub_nd : Esub.Nodup := (List.nodup_finRange G.numE).filter _
                    exact ⟨e', hcut_m, (mem_removeFirst_iff_of_nodup hEsub_nd).mpr ⟨hesub_m, hne⟩⟩
              obtain ⟨a, ha_out, ha_sat⟩ :=
                peeling_exists_solution G charge B.length B Esub' rfl hB_nd hex_peel a₀
              have hEsub_nd : Esub.Nodup := (List.nodup_finRange G.numE).filter _
              refine ⟨a, fun e' he' => ?_, ha_sat, ?_⟩
              · have hnin : e' ∉ Esub' := fun hm => he' (mem_removeFirst_subset hm)
                have hne : e' ≠ eStar := fun h => he' (h ▸ heStar)
                rw [ha_out e' hnin]; simp [a₀, hne]
              · have hnin : eStar ∉ Esub' := not_mem_removeFirst_of_nodup hEsub_nd
                rw [ha_out eStar hnin]; simp [a₀]
            have hEsub_ne : Esub ≠ [] := by
              have hge2 := hrem_ge B hB_nd hB_disj hB_pos hB_le
              cases hac : actCut G x' B with
              | nil => rw [hac, List.length_nil] at hge2; omega
              | cons e' _ =>
                  have hm : e' ∈ actCut G x' B := hac ▸ List.mem_cons_self
                  obtain ⟨hcut, hh⟩ := List.mem_filter.mp hm
                  have hin : e' ∈ Esub := by
                    refine List.mem_filter.mpr ⟨List.mem_finRange e', ?_⟩
                    rw [hh, Bool.true_and]
                    have hxr := mem_cutEdges_cg.mp hcut
                    cases h1 : memBool (G.endpoints e').1 B <;>
                      cases h2 : memBool (G.endpoints e').2 B <;>
                      simp [h1, h2] at hxr
                    · rfl
                    · rfl
                  intro hnil; rw [hnil] at hin; cases hin
            obtain ⟨Sol, hSol_ne, hSol_prop, hSol_avg⟩ :=
              parity_solutions_average_half G charge x' B hEsub_ne hreach
            let Y := Sol.map (patchPoint x' Esub)
            have hY_ne : Y ≠ [] := by
              intro hnil; apply hSol_ne; exact List.map_eq_nil_iff.mp hnil
            refine .proverMove Y hY_ne (fun i => by rw [List.length_map]; exact hSol_avg i) ?_
            intro y hy
            obtain ⟨a, ha_mem, rfl⟩ := List.mem_map.mp hy
            obtain ⟨ha_out, ha_sat⟩ := hSol_prop a ha_mem
            let yPt := patchPoint x' Esub a
            have hy_half : HalfIntegral yPt := by
              intro e'
              dsimp only [yPt, patchPoint]
              cases memBool e' Esub
              · simp only [Bool.false_eq_true, ↓reduceIte]; exact hx'_half e'
              · cases a e' <;> simp
            have hy_nonhalf : ∀ e' : Fin G.numE,
                yPt e' ≠ (1 : ℚ) / 2 ↔ e' ∈ Eadv' ∨ (G.endpoints e').1 ∈ S' ∨ (G.endpoints e').2 ∈ S' := by
              intro e'
              dsimp only [yPt, patchPoint, S']
              by_cases hin : e' ∈ Esub
              · rw [memBool_iff_mem.mpr hin]
                simp only [↓reduceIte]
                have hne : (if a e' then (1 : ℚ) else 0) ≠ (1 : ℚ) / 2 := by
                  cases a e'
                  · simp only [Bool.false_eq_true, ↓reduceIte]; exact rat_zero_ne_half
                  · simp only [↓reduceIte]; exact rat_one_ne_half
                have hinc := (List.mem_filter.mp hin).2
                simp only [Bool.and_eq_true, Bool.or_eq_true, memBool_iff_mem] at hinc
                refine ⟨fun _ => hinc.2.elim (fun h1 => Or.inr (Or.inl (List.mem_append_right _ h1)))
                  (fun h2 => Or.inr (Or.inr (List.mem_append_right _ h2))), fun _ => hne⟩
              · rw [memBool_false_iff.mpr hin]
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [hx'_nonhalf e']
                constructor
                · rintro (ha | h1 | h2)
                  · exact Or.inl ha
                  · exact Or.inr (Or.inl (List.mem_append_left _ h1))
                  · exact Or.inr (Or.inr (List.mem_append_left _ h2))
                · rintro (ha | h1 | h2)
                  · exact Or.inl ha
                  · rcases List.mem_append.mp h1 with hS | hB
                    · exact Or.inr (Or.inl hS)
                    · by_contra hnot
                      have hh : x' e' = (1 : ℚ) / 2 := by
                        by_contra hne
                        exact hnot ((hx'_nonhalf e').mp hne)
                      exact hin (List.mem_filter.mpr ⟨List.mem_finRange e', by
                        rw [decide_eq_true hh, memBool_iff_mem.mpr hB]; rfl⟩)
                  · rcases List.mem_append.mp h2 with hS | hB
                    · exact Or.inr (Or.inr hS)
                    · by_contra hnot
                      have hh : x' e' = (1 : ℚ) / 2 := by
                        by_contra hne
                        exact hnot ((hx'_nonhalf e').mp hne)
                      exact hin (List.mem_filter.mpr ⟨List.mem_finRange e', by
                        rw [decide_eq_true hh, memBool_iff_mem.mpr hB]; simp⟩)
            have hS'_sat : ∀ v ∈ S', parityAt G v (ratToAssign yPt) = charge v := by
              intro v hv
              have hra : ∀ e', ratToAssign yPt e' = a e' := by
                intro e'
                by_cases hin : e' ∈ Esub
                · simp only [ratToAssign, yPt, patchPoint, memBool_iff_mem.mpr hin, ↓reduceIte]
                  cases a e'
                  · simp only [Bool.false_eq_true, ↓reduceIte, zero_ne_one, decide_false]
                  · simp only [↓reduceIte, decide_true]
                · simp only [ratToAssign, yPt, patchPoint, memBool_false_iff.mpr hin,
                    Bool.false_eq_true, ↓reduceIte]
                  exact (ha_out e' hin).symm
              rcases List.mem_append.mp hv with hvS | hvB
              · have heq_inc : ∀ e' ∈ incEdges G v, ratToAssign yPt e' = ratToAssign x' e' := by
                  intro e' he'
                  have hnin : e' ∉ Esub := by
                    intro hm
                    have hh : x' e' = (1 : ℚ) / 2 :=
                      of_decide_eq_true (Bool.and_eq_true_iff.mp (List.mem_filter.mp hm).2).1
                    rcases mem_incEdges_cg.mp he' with h1 | h2
                    · exact ((hx'_nonhalf e').mpr (Or.inr (Or.inl (h1 ▸ hvS)))) hh
                    · exact ((hx'_nonhalf e').mpr (Or.inr (Or.inr (h2 ▸ hvS)))) hh
                  rw [hra e', ha_out e' hnin]
                have hpe : parityAt G v (ratToAssign yPt) = parityAt G v (ratToAssign x') := by
                  dsimp only [parityAt]
                  have hgen : ∀ (es : List (Fin G.numE)),
                      (∀ e' ∈ es, ratToAssign yPt e' = ratToAssign x' e') →
                      xorList (ratToAssign yPt) es = xorList (ratToAssign x') es := by
                    intro es hes
                    induction es with
                    | nil => rfl
                    | cons u us ihs =>
                        simp only [xorList, hes u List.mem_cons_self,
                          ihs (fun z hz => hes z (List.mem_cons_of_mem _ hz))]
                  exact hgen _ heq_inc
                rw [hpe]; exact hS_sat' v hvS
              · have hfun : ratToAssign yPt = a := funext hra
                rw [hfun]; exact ha_sat v hvB
            have hrem_y : ∀ R : List (Fin G.numV), R.Nodup → (∀ v ∈ R, v ∉ S') →
                1 ≤ R.length → R.length ≤ r - S'.length → 2 * R.length < (actCut G yPt R).length := by
              intro R hRnd hRdisj hR1 hRle
              let BR := B ++ R
              have hBR_nd : BR.Nodup :=
                List.nodup_append.mpr ⟨hB_nd, hRnd, fun u hu w hw heq =>
                  hRdisj w hw (List.mem_append_right _ (heq ▸ hu))⟩
              have hBR_disj : ∀ v ∈ BR, v ∉ S := fun v hv => by
                rcases List.mem_append.mp hv with h1 | h2
                · exact hB_disj v h1
                · exact fun hm => hRdisj v h2 (List.mem_append_left _ hm)
              have hBR_len : BR.length = B.length + R.length := List.length_append
              have hS'_len : S'.length = S.length + B.length := List.length_append
              have hBR_le : BR.length ≤ r - S.length := by omega
              have hBR_gt : 2 * BR.length < (actCut G x' BR).length := by
                by_contra hnot
                have hle2 : (actCut G x' BR).length ≤ 2 * BR.length := Nat.le_of_not_lt hnot
                let BR₀ := Vrem.filter (fun v => memBool v BR)
                have hBR₀_sub : BR₀ ∈ allSublists Vrem := mem_allSublists_filter Vrem _
                have hBR₀_iff : ∀ v, v ∈ BR₀ ↔ v ∈ BR := by
                  intro v
                  dsimp only [BR₀, Vrem]
                  rw [List.mem_filter, List.mem_filter, memBool_iff_mem]
                  refine ⟨fun h => h.2, fun hv => ⟨⟨List.mem_finRange v, ?_⟩, hv⟩⟩
                  rw [memBool_false_iff.mpr (hBR_disj v hv)]; rfl
                have hBR₀_nd : BR₀.Nodup := hVrem_nd.filter _
                have hBR₀_len : BR₀.length = BR.length :=
                  Nat.le_antisymm
                    (nodup_length_le_of_subset BR₀ BR hBR₀_nd (fun v hv => (hBR₀_iff v).mp hv))
                    (nodup_length_le_of_subset BR BR₀ hBR_nd (fun v hv => (hBR₀_iff v).mpr hv))
                have hBR₀_cut : actCut G x' BR₀ = actCut G x' BR := by
                  dsimp only [actCut]; rw [cutEdges_congr_mem G hBR₀_iff]
                have hBR₀_bad : bad BR₀ = true := by
                  dsimp only [bad]; rw [hBR₀_len, hBR₀_cut]
                  simp [hBR_le, hle2]; omega
                have hle_max := hB_max BR₀ (List.mem_filter.mpr ⟨hBR₀_sub, hBR₀_bad⟩)
                omega
              have hsub_cut : ∀ e' ∈ actCut G x' BR, e' ∈ actCut G x' B ++ actCut G yPt R := by
                intro e' he'
                obtain ⟨hcut, hh⟩ := List.mem_filter.mp he'
                have hxb := mem_cutEdges_cg.mp hcut
                have hmem_app : ∀ v, memBool v BR = (memBool v B || memBool v R) := fun v => by
                  cases h1 : memBool v B <;> cases h2 : memBool v R
                  · exact memBool_false_iff.mpr (fun hm => by
                      rcases List.mem_append.mp hm with hB' | hR'
                      · exact memBool_false_iff.mp h1 hB'
                      · exact memBool_false_iff.mp h2 hR')
                  · exact memBool_iff_mem.mpr (List.mem_append_right _ (memBool_iff_mem.mp h2))
                  · exact memBool_iff_mem.mpr (List.mem_append_left _ (memBool_iff_mem.mp h1))
                  · exact memBool_iff_mem.mpr (List.mem_append_left _ (memBool_iff_mem.mp h1))
                rw [hmem_app, hmem_app] at hxb
                cases hb1 : memBool (G.endpoints e').1 B <;>
                  cases hr1 : memBool (G.endpoints e').1 R <;>
                  cases hb2 : memBool (G.endpoints e').2 B <;>
                  cases hr2 : memBool (G.endpoints e').2 R <;>
                  simp [hb1, hr1, hb2, hr2] at hxb
                · refine List.mem_append_right _ (List.mem_filter.mpr ⟨?_, ?_⟩)
                  · exact mem_cutEdges_cg.mpr (by rw [hr1, hr2]; rfl)
                  · have hnin : e' ∉ Esub := by
                      intro hm
                      have hinc := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hm).2).2
                      rw [hb1, hb2] at hinc; cases hinc
                    simp only [yPt, patchPoint, memBool_false_iff.mpr hnin,
                      Bool.false_eq_true, ↓reduceIte]
                    exact hh
                · exact List.mem_append_left _ (List.mem_filter.mpr
                    ⟨mem_cutEdges_cg.mpr (by rw [hb1, hb2]; rfl), hh⟩)
                · exact List.mem_append_left _ (List.mem_filter.mpr
                    ⟨mem_cutEdges_cg.mpr (by rw [hb1, hb2]; rfl), hh⟩)
                · refine List.mem_append_right _ (List.mem_filter.mpr ⟨?_, ?_⟩)
                  · exact mem_cutEdges_cg.mpr (by rw [hr1, hr2]; rfl)
                  · have hnin : e' ∉ Esub := by
                      intro hm
                      have hinc := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hm).2).2
                      rw [hb1, hb2] at hinc; cases hinc
                    simp only [yPt, patchPoint, memBool_false_iff.mpr hnin,
                      Bool.false_eq_true, ↓reduceIte]
                    exact hh
                · exact List.mem_append_left _ (List.mem_filter.mpr
                    ⟨mem_cutEdges_cg.mpr (by rw [hb1, hb2]; rfl), hh⟩)
                · exact List.mem_append_left _ (List.mem_filter.mpr
                    ⟨mem_cutEdges_cg.mpr (by rw [hb1, hb2]; rfl), hh⟩)
              have hle_cut := nodup_length_le_of_subset
                (actCut G x' BR) (actCut G x' B ++ actCut G yPt R)
                (((List.nodup_finRange G.numE).filter _).filter _) hsub_cut
              rw [List.length_append] at hle_cut
              omega
            refine ih yPt S' Eadv' ⟨hy_half, hS'_nd, hEadv'_nd, hS'_lt,
              hy_nonhalf, hS'_sat, hS'_cut_bound, hrem_y⟩ ?_
            have hlen_e : Eadv'.length + m' = Eadv.length + (m' + 1) := by
              dsimp only [Eadv']; simp; omega
            rw [hlen_e]; exact hbudget
      exact .advMove hinv.half (ih x S Eadv hinv hstay_budget)
        (fun e he => hbranch e he 0 (Or.inl rfl))
        (fun e he => hbranch e he 1 (Or.inr rfl))

/-- **Unconditional Expander Tseitin `CG`-Rank Lower Bound (BOGHMP 2006 Theorem 4.7 / Corollary 4.10):**
For every `TseitinGraph G` with `(r, 2 + p / q)`-edge-expansion (`1 ≤ r`), any charge vector
`charge`, and any `m` satisfying `q * m < p * r`:
1. `(1/2, ..., 1/2) ∈ CGPolytope m (cnfToPolySystem (tseitinCNF G charge))`,
2. `CGRankAtLeast (m + 1) (cnfToPolySystem (tseitinCNF G charge))`, and
3. Every `CPProof (tseitinCNF G charge)` has `m < cpDivisionDepth π`. -/
theorem tseitin_cgRank_ge_expansion (G : TseitinGraph) (charge : Fin G.numV → Bool)
    {r p q : Nat} (hr : 1 ≤ r) (hexp : EdgeExpander G r p q)
    {m : Nat} (hm : q * m < p * r) :
    CGPolytope m (cnfToPolySystem (tseitinCNF G charge)) (fun _ => (1 : ℚ) / 2) ∧
    CGRankAtLeast (m + 1) (cnfToPolySystem (tseitinCNF G charge)) ∧
    (∀ π : CPProof (tseitinCNF G charge), m < cpDivisionDepth π) := by
  have hinv0 : TseitinGameInv G charge r (fun _ => (1 : ℚ) / 2) [] [] :=
    { half := fun _ => Or.inr (Or.inl rfl)
      S_nd := List.nodup_nil
      Eadv_nd := List.nodup_nil
      S_lt := hr
      nonhalf_iff := fun _ => ⟨fun h => absurd rfl h, fun h => by
        rcases h with h1 | h2 | h3
        · cases h1
        · cases h2
        · cases h3⟩
      S_sat := fun _ h => nomatch h
      cut_bound := by simp [cutEdges, memBool]
      rem_exp := fun R hRnd _ hR1 hRle => by
        have hcut := hexp.2.2 R hRnd hR1 (by simpa using hRle)
        have hact : actCut G (fun _ => (1 : ℚ) / 2) R = cutEdges G R :=
          List.filter_eq_self.mpr (fun _ _ => decide_eq_true rfl)
        rw [hact]
        have hp := hexp.1
        have hq := hexp.2.1
        have hpr_pos : 0 < p * R.length := Nat.mul_pos hp hR1
        have hq_lt : q * (2 * R.length) < q * (cutEdges G R).length := by
          have heq1 : (2 * q + p) * R.length = q * (2 * R.length) + p * R.length := by
            rw [Nat.add_mul, Nat.mul_left_comm, Nat.mul_assoc]
          omega
        exact Nat.lt_of_mul_lt_mul_left hq_lt }
  have hwin := tseitin_proverWin_of_expansion G charge hexp m (fun _ => (1 : ℚ) / 2) [] []
    hinv0 (by simpa using hm)
  have hpoly := proverWin_implies_cgPolytope hwin
  exact ⟨hpoly, cgPolytope_nonempty_cgRankAtLeast ⟨_, hpoly⟩,
    cgPolytope_nonempty_cpDivisionDepth_gt ⟨_, hpoly⟩⟩

/-- Edge list of all unordered pairs `(u, v)` with `u < v` in the complete graph `K_n`. -/
def completeEdgeList (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun u =>
    ((List.finRange n).filter fun v => decide (u.val < v.val)).map fun v => (u, v)

/-- Complete graph `K_n` packaged as a `TseitinGraph`. -/
def completeGraph (n : Nat) : TseitinGraph where
  numV := n
  numE := (completeEdgeList n).length
  endpoints := fun e => (completeEdgeList n).get e
  no_self_loop := fun e => by
    have hm : (completeEdgeList n).get e ∈ completeEdgeList n := List.get_mem _ _
    dsimp only [completeEdgeList] at hm
    rw [List.mem_flatMap] at hm
    obtain ⟨u, _, hm2⟩ := hm
    rw [List.mem_map] at hm2
    obtain ⟨v, hv, heq⟩ := hm2
    have hlt : u.val < v.val := of_decide_eq_true (List.mem_filter.mp hv).2
    have heq' : (u, v) = (completeEdgeList n).get e := heq
    intro hself
    rw [← heq'] at hself
    dsimp only at hself
    have hv_eq := congrArg Fin.val hself
    omega

/-- Canonical odd charge on `completeGraph n` (`n ≥ 1`): vertex `0` has charge `true`, others `false`. -/
def completeOddCharge (n : Nat) : Fin n → Bool :=
  fun v => decide (v.val = 0)

/-- `completeOddCharge n` has odd total charge whenever `1 ≤ n`. -/
theorem completeOddCharge_total {n : Nat} (hn : 1 ≤ n) :
    totalCharge (completeGraph n) (completeOddCharge n) = true := by
  dsimp only [totalCharge, completeGraph]
  have hzero : ∀ (xs : List (Fin n)), (∀ v ∈ xs, v.val ≠ 0) →
      xorList (completeOddCharge n) xs = false := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        have hnx : completeOddCharge n x = false := decide_eq_false (hxs x List.mem_cons_self)
        simp only [xorList, hnx, Bool.false_xor, ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))]
  have hhead : List.finRange n = ⟨0, hn⟩ :: (List.finRange n).tail := by
    cases hfr : List.finRange n with
    | nil =>
        have hl := congrArg List.length hfr
        rw [List.length_finRange, List.length_nil] at hl; omega
    | cons x xs =>
        have hx0 : x = ⟨0, hn⟩ := by
          have hget := congrArg List.head? hfr.symm
          have hfin : (List.finRange n).head? = some ⟨0, hn⟩ := by
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hn),
              List.getElem_finRange]; rfl
          rw [hfin] at hget
          exact Option.some.inj hget
        subst hx0; rfl
  rw [hhead, xorList]
  have htail_nz : ∀ v ∈ (List.finRange n).tail, v.val ≠ 0 := by
    intro v hv hzv
    have hv0 : v = ⟨0, hn⟩ := Fin.ext hzv
    have hnd := List.nodup_finRange n
    rw [hhead, List.nodup_cons] at hnd
    exact hnd.1 (hv0 ▸ hv)
  rw [hzero _ htail_nz]; rfl

private theorem mem_completeEdgeList_iff {n : Nat} {u v : Fin n} :
    (u, v) ∈ completeEdgeList n ↔ u.val < v.val := by
  dsimp only [completeEdgeList]
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, _, hm⟩
    obtain ⟨b, hb, heq⟩ := List.mem_map.mp hm
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    exact of_decide_eq_true (List.mem_filter.mp hb).2
  · intro hlt
    exact ⟨u, List.mem_finRange u, List.mem_map.mpr
      ⟨v, List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hlt⟩, rfl⟩⟩

private theorem completeEdgeList_nodup (n : Nat) : (completeEdgeList n).Nodup := by
  dsimp only [completeEdgeList]
  have hgen : ∀ (us : List (Fin n)), us.Nodup →
      (us.flatMap fun u => ((List.finRange n).filter fun v => decide (u.val < v.val)).map fun v => (u, v)).Nodup := by
    intro us hus
    induction us with
    | nil => exact List.nodup_nil
    | cons u us ih =>
        obtain ⟨hu_nin, hus_nd⟩ := List.nodup_cons.mp hus
        rw [List.flatMap_cons]
        refine List.nodup_append.mpr ⟨?_, ih hus_nd, fun a ha b hb heq => ?_⟩
        · have hnd_f : ((List.finRange n).filter fun v => decide (u.val < v.val)).Nodup :=
            (List.nodup_finRange n).filter _
          exact List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) hnd_f
        · obtain ⟨v₁, _, rfl⟩ := List.mem_map.mp ha
          rw [List.mem_flatMap] at hb
          obtain ⟨u₂, hu₂, hm2⟩ := hb
          obtain ⟨v₂, _, rfl⟩ := List.mem_map.mp hm2
          have hu_eq : u = u₂ := (Prod.mk.inj heq).1
          exact hu_nin (hu_eq ▸ hu₂)
  exact hgen _ (List.nodup_finRange n)

/-- Every `completeGraph n` (`n ≥ 6`) is an `(n / 2, n / 2 - 2, 1)`-edge-expander. -/
theorem completeGraph_edgeExpander {n : Nat} (hn : 6 ≤ n) :
    EdgeExpander (completeGraph n) (n / 2) (n / 2 - 2) 1 := by
  refine ⟨by omega, Nat.zero_lt_one, fun (R : List (Fin n)) hRnd hR1 hRle => ?_⟩
  let compR := (List.finRange n).filter (fun v => !memBool v R)
  have hcomp_nd : compR.Nodup := (List.nodup_finRange n).filter _
  have hcomp_len : compR.length = n - R.length := by
    have hR_eq : ((List.finRange n).filter (fun v => memBool v R)).length = R.length :=
      Nat.le_antisymm
        (nodup_length_le_of_subset _ R ((List.nodup_finRange n).filter _)
          (fun v hv => memBool_iff_mem.mp (List.mem_filter.mp hv).2))
        (nodup_length_le_of_subset R _ hRnd
          (fun v hv => List.mem_filter.mpr ⟨List.mem_finRange v, memBool_iff_mem.mpr hv⟩))
    have htot : ((List.finRange n).filter (fun v => memBool v R)).length +
        ((List.finRange n).filter (fun v => !memBool v R)).length = n := by
      have hgen : ∀ (l : List (Fin n)) (p : Fin n → Bool),
          (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
        intro l p; induction l with
        | nil => rfl
        | cons y ys ih =>
            simp only [List.filter_cons, List.length_cons]
            cases p y <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.not_true,
              List.length_cons] <;> omega
      rw [hgen (List.finRange n) (fun v => memBool v R), List.length_finRange]
    dsimp only [compR]; omega
  let pairs := R.flatMap (fun u => compR.map (fun v => (u, v)))
  have hpairs_len : pairs.length = R.length * compR.length := by
    have hgen : ∀ (us : List (Fin n)), (us.flatMap (fun u => compR.map (fun v => (u, v)))).length =
        us.length * compR.length := by
      intro us
      induction us with
      | nil => simp
      | cons u us ih =>
          rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
            Nat.succ_mul, Nat.add_comm]
    exact hgen R
  have hpairs_nd : pairs.Nodup := by
    dsimp only [pairs]
    have hgen : ∀ (us : List (Fin n)), us.Nodup →
        (us.flatMap (fun u => compR.map (fun v => (u, v)))).Nodup := by
      intro us hus
      induction us with
      | nil => exact List.nodup_nil
      | cons u us ih =>
          obtain ⟨hu_nin, hus_nd⟩ := List.nodup_cons.mp hus
          rw [List.flatMap_cons]
          refine List.nodup_append.mpr ⟨List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) hcomp_nd,
            ih hus_nd, fun a ha b hb heq => ?_⟩
          obtain ⟨v₁, _, rfl⟩ := List.mem_map.mp ha
          obtain ⟨u₂, hu₂, hm2⟩ := List.mem_flatMap.mp hb
          obtain ⟨v₂, _, rfl⟩ := List.mem_map.mp hm2
          exact hu_nin ((Prod.mk.inj heq).1 ▸ hu₂)
    exact hgen R hRnd
  let orient (p : Fin n × Fin n) : Fin n × Fin n :=
    if p.1.val < p.2.val then (p.1, p.2) else (p.2, p.1)
  let cutPairs := (cutEdges (completeGraph n) R).map (completeGraph n).endpoints
  have hmap_sub : ∀ p ∈ pairs, orient p ∈ cutPairs := by
    intro p hp
    obtain ⟨u, hu, hm⟩ := List.mem_flatMap.mp hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    have hv_nin : v ∉ R := memBool_false_iff.mp (bool_eq_false_of_not_true (List.mem_filter.mp hv).2)
    have huv_ne : u ≠ v := fun h => hv_nin (h ▸ hu)
    have hlt_or : u.val < v.val ∨ v.val < u.val := by
      have : u.val ≠ v.val := fun h => huv_ne (Fin.ext h)
      omega
    rcases hlt_or with hlt | hgt
    · have hmem_e : (u, v) ∈ completeEdgeList n := mem_completeEdgeList_iff.mpr hlt
      obtain ⟨e, he⟩ := List.mem_iff_get.mp hmem_e
      refine List.mem_map.mpr ⟨e, ?_, ?_⟩
      · refine mem_cutEdges_cg.mpr ?_
        dsimp only [completeGraph]
        rw [he]
        change (memBool u R ^^ memBool v R) = true
        rw [memBool_iff_mem.mpr hu, memBool_false_iff.mpr hv_nin]; rfl
      · have hend : (completeGraph n).endpoints e = (u, v) := he
        dsimp only [orient]; simp only [hlt, ↓reduceIte]; exact hend
    · have hnot : ¬ (u.val < v.val) := by omega
      have hmem_e : (v, u) ∈ completeEdgeList n := mem_completeEdgeList_iff.mpr hgt
      obtain ⟨e, he⟩ := List.mem_iff_get.mp hmem_e
      refine List.mem_map.mpr ⟨e, ?_, ?_⟩
      · refine mem_cutEdges_cg.mpr ?_
        dsimp only [completeGraph]
        rw [he]
        change (memBool v R ^^ memBool u R) = true
        rw [memBool_false_iff.mpr hv_nin, memBool_iff_mem.mpr hu]; rfl
      · have hend : (completeGraph n).endpoints e = (v, u) := he
        dsimp only [orient]; simp only [hnot, ↓reduceIte]; exact hend
  have horient_inj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, orient p₁ = orient p₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨u₁, hu₁, hm₁⟩ := List.mem_flatMap.mp hp₁
    obtain ⟨v₁, hv₁, rfl⟩ := List.mem_map.mp hm₁
    obtain ⟨u₂, hu₂, hm₂⟩ := List.mem_flatMap.mp hp₂
    obtain ⟨v₂, hv₂, rfl⟩ := List.mem_map.mp hm₂
    have hv₁_n : v₁ ∉ R := memBool_false_iff.mp (bool_eq_false_of_not_true (List.mem_filter.mp hv₁).2)
    have hv₂_n : v₂ ∉ R := memBool_false_iff.mp (bool_eq_false_of_not_true (List.mem_filter.mp hv₂).2)
    dsimp only [orient] at heq
    split_ifs at heq with h1 h2 h2
    · exact heq
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact False.elim (hv₂_n hu₁)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact False.elim (hv₁_n hu₂)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
  have hnd_img : (pairs.map orient).Nodup := by
    have hgen : ∀ (l : List (Fin n × Fin n)), l.Nodup →
        (∀ p₁ ∈ l, ∀ p₂ ∈ l, orient p₁ = orient p₂ → p₁ = p₂) → (l.map orient).Nodup := by
      intro l hln hinj
      induction l with
      | nil => exact List.nodup_nil
      | cons y ys ihy =>
          obtain ⟨hy_n, hys_n⟩ := List.nodup_cons.mp hln
          refine List.nodup_cons.mpr ⟨fun hm => ?_, ihy hys_n (fun a ha b hb =>
            hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
          obtain ⟨z, hz, heq⟩ := List.mem_map.mp hm
          exact hy_n ((hinj z (List.mem_cons_of_mem _ hz) y List.mem_cons_self heq) ▸ hz)
    exact hgen pairs hpairs_nd horient_inj
  have hle_cut : pairs.length ≤ (cutEdges (completeGraph n) R).length := by
    have h := nodup_length_le_of_subset (pairs.map orient) cutPairs hnd_img
      (fun q hq => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq; exact hmap_sub p hp)
    have hlen1 : (pairs.map orient).length = pairs.length := List.length_map orient
    have hlen2 : cutPairs.length = (cutEdges (completeGraph n) R).length :=
      List.length_map (completeGraph n).endpoints
    have h' : (pairs.map orient).length ≤ cutPairs.length := h
    rw [hlen1, hlen2] at h'
    exact h'
  rw [hpairs_len, hcomp_len] at hle_cut
  have h1 : 2 * 1 + (n / 2 - 2) = n / 2 := by omega
  have hRle' : R.length ≤ n / 2 := hRle
  have h2 : n / 2 ≤ n - R.length := by omega
  have h3 : (n / 2) * R.length ≤ R.length * (n - R.length) := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left R.length h2
  rw [h1, Nat.one_mul]
  exact Nat.le_trans h3 hle_cut

/-- **Concrete Unconditional `Ω(n^2) = Ω(|E|)` `CG`-Rank Lower Bound on Complete-Graph Tseitin:**
For every `n ≥ 6`, `tseitinCNF (completeGraph n) (completeOddCharge n)` is unsatisfiable and
requires Chvátal–Gomory rank at least `(n / 2 - 2) * (n / 2)` (linear in the number of edges). -/
theorem completeGraphTseitin_cgRank_lower_bound {n : Nat} (hn : 6 ≤ n) :
    (tseitinCNF (completeGraph n) (completeOddCharge n)).Unsatisfiable ∧
    CGRankAtLeast ((n / 2 - 2) * (n / 2))
      (cnfToPolySystem (tseitinCNF (completeGraph n) (completeOddCharge n))) ∧
    (∀ π : CPProof (tseitinCNF (completeGraph n) (completeOddCharge n)),
      (n / 2 - 2) * (n / 2) ≤ cpDivisionDepth π) := by
  have hunsat := tseitinCNF_unsat (completeGraph n) (completeOddCharge n)
    (completeOddCharge_total (by omega))
  let m := (n / 2 - 2) * (n / 2) - 1
  have hm_lt : 1 * m < (n / 2 - 2) * (n / 2) := by
    have hpos : 1 ≤ (n / 2 - 2) * (n / 2) := Nat.mul_pos (by omega) (by omega)
    dsimp only [m]; omega
  have hres := tseitin_cgRank_ge_expansion (completeGraph n) (completeOddCharge n)
    (by omega) (completeGraph_edgeExpander hn) hm_lt
  have hpos : 1 ≤ (n / 2 - 2) * (n / 2) := Nat.mul_pos (by omega) (by omega)
  have hm_succ : m + 1 = (n / 2 - 2) * (n / 2) := by dsimp only [m]; omega
  refine ⟨hunsat, hm_succ ▸ hres.2.1, fun π => ?_⟩
  have hgt := hres.2.2 π
  omega

/-! ## Section 4: Chvátal–Cook–Hartmann `Clique` `Ω(log n)` Lower Bound & `PHP_n` `O(log n)` Upper Bound -/

/-- Pairwise edge exclusion `-x_i - x_j ≥ -1` (i.e., `x_i + x_j ≤ 1`). -/
def pairExclusion {n : Nat} (i j : Fin n) : CPLineq n :=
  ⟨fun v => (if v == i then -1 else 0) + (if v == j then -1 else 0), -1⟩

/-- Independent-set / clique edge polytope `IS(K_n) = { x_i + x_j ≤ 1 | i < j }`. -/
def cliquePolytope (n : Nat) : PolySystem n :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (i.val < j.val)).map fun j => pairExclusion i j

/-- Valid integer-hull clique inequality `-∑_{i < n} x_i ≥ -1` (i.e., `∑_{i < n} x_i ≤ 1`). -/
def cliqueIneq (n : Nat) : CPLineq n :=
  ⟨fun _ => -1, -1⟩

/-- Standard basis vector `e_i ∈ {0, 1}^n` in `Fin n → ℚ`. -/
def unitVec {n : Nat} (i : Fin n) : Fin n → ℚ :=
  fun j => if j = i then 1 else 0

/-- Protective set `CliqueProtectedSet r` for `cliquePolytope n`: the integral solutions `{0, e_i}`
together with the scaled cube `[0, 1 / 2^{r + 1}]^n`. -/
def CliqueProtectedSet {n : Nat} (r : Nat) (x : Fin n → ℚ) : Prop :=
  (x = fun _ => 0) ∨ (∃ i : Fin n, x = unitVec i) ∨
  (InUnitCube x ∧ ∀ i : Fin n, x i ≤ 1 / ((2 ^ (r + 1) : Nat) : ℚ))

private theorem rat_exists_floor (q : ℚ) : ∃ m : Int, (m : ℚ) ≤ q ∧ q < (m : ℚ) + 1 := by
  let m : Int := q.num / (q.den : Int)
  have hd_pos_n : 0 < q.den := q.den_pos
  have hd_pos_i : (0 : Int) < (q.den : Int) := Int.ofNat_lt.mpr hd_pos_n
  have hd_pos_q : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr hd_pos_n
  have hdiv := Int.mul_ediv_add_emod q.num (q.den : Int)
  have hmod_nn : 0 ≤ q.num % (q.den : Int) := Int.emod_nonneg q.num (by omega)
  have hmod_lt : q.num % (q.den : Int) < (q.den : Int) := Int.emod_lt_of_pos q.num hd_pos_i
  have hlo : (q.den : Int) * m ≤ q.num := by dsimp only [m]; omega
  have hhi : q.num < (q.den : Int) * (m + 1) := by
    have : (q.den : Int) * (m + 1) = (q.den : Int) * m + (q.den : Int) := by
      rw [Int.mul_add, Int.mul_one]
    dsimp only [m] at this ⊢; omega
  have hlo_q : (q.den : ℚ) * (m : ℚ) ≤ (q.num : ℚ) := by
    have := Int.cast_le (R := ℚ).mpr hlo
    simpa [Int.cast_mul, Int.cast_natCast] using this
  have hhi_q : (q.num : ℚ) < (q.den : ℚ) * ((m : ℚ) + 1) := by
    have := Int.cast_lt (R := ℚ).mpr hhi
    simpa [Int.cast_mul, Int.cast_add, Int.cast_natCast] using this
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  refine ⟨m, ?_, ?_⟩
  · rw [hq, le_div_iff₀ hd_pos_q, mul_comm]; exact hlo_q
  · rw [hq, div_lt_iff₀ hd_pos_q, mul_comm]; exact hhi_q

private theorem pairExclusion_lhsQ {n : Nat} (i j : Fin n) (x : Fin n → ℚ) :
    cpLhsQ (pairExclusion i j) x = -x i + -x j := by
  dsimp only [cpLhsQ, pairExclusion]
  have hsplit : ratSum (List.finRange n)
      (fun v => (((if v == i then (-1 : Int) else 0) + (if v == j then (-1 : Int) else 0) : Int) : ℚ) * x v) =
      ratSum (List.finRange n) (fun v => ((if v == i then (-1 : Int) else 0 : Int) : ℚ) * x v) +
      ratSum (List.finRange n) (fun v => ((if v == j then (-1 : Int) else 0 : Int) : ℚ) * x v) := by
    rw [← ratSum_add]
    refine ratSum_congr fun v _ => by rw [Int.cast_add, add_mul]
  rw [hsplit]
  have h1 := ratSum_single_of_nodup (List.nodup_finRange n) (List.mem_finRange i)
    (f := fun v => ((if v == i then (-1 : Int) else 0 : Int) : ℚ) * x v)
    (fun w _ hw => by
      have hbf : (w == i) = false := beq_eq_false_iff_ne.mpr hw
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, zero_mul])
  have h2 := ratSum_single_of_nodup (List.nodup_finRange n) (List.mem_finRange j)
    (f := fun v => ((if v == j then (-1 : Int) else 0 : Int) : ℚ) * x v)
    (fun w _ hw => by
      have hbf : (w == j) = false := beq_eq_false_iff_ne.mpr hw
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, Int.cast_zero, zero_mul])
  rw [h1, h2]
  have hi : (i == i) = true := beq_self_eq_true i
  have hj : (j == j) = true := beq_self_eq_true j
  simp [hi, hj]

/-- **Chvátal–Cook–Hartmann (1989) Survival Theorem on `cliquePolytope n`:**
For every `r : Nat`, the scaled point `(1 / 2^{r + 1}, ..., 1 / 2^{r + 1})` survives `r` rounds
of Chvátal–Gomory closure on `cliquePolytope n`. -/
theorem cliquePolytope_cgPolytope_survives (n r : Nat) :
    CGPolytope r (cliquePolytope n) (fun _ => 1 / ((2 ^ (r + 1) : Nat) : ℚ)) := by
  have hbase : ∀ x, CliqueProtectedSet 0 x → FracSol (cliquePolytope n) x := by
    intro x hx
    have hcube : InUnitCube x := by
      rcases hx with rfl | ⟨i, rfl⟩ | ⟨hc, _⟩
      · intro j; exact ⟨le_refl 0, zero_le_one⟩
      · intro j; dsimp only [unitVec]; split_ifs <;> simp
      · exact hc
    refine ⟨hcube, fun l hl => ?_⟩
    dsimp only [cliquePolytope] at hl
    obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp hl
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
    have hlt : i.val < j.val := of_decide_eq_true (List.mem_filter.mp hj).2
    have hne : i ≠ j := fun h => by subst h; omega
    dsimp only [cpHoldsQ]
    rw [pairExclusion_lhsQ i j x]
    have hrhs : ((pairExclusion i j).rhs : ℚ) = -1 := by simp [pairExclusion]
    rw [hrhs]
    rcases hx with rfl | ⟨k, rfl⟩ | ⟨_, hle⟩
    · simp only [neg_zero, add_zero]
      exact neg_nonpos.mpr zero_le_one
    · dsimp only [unitVec]
      by_cases hik : i = k
      · subst hik; simp [hne.symm]
      · by_cases hjk : j = k
        · subst hjk; simp [hik]
        · simp [hik, hjk]
    · have hi := hle i
      have hj' := hle j
      have h2 : ((2 ^ (0 + 1) : Nat) : ℚ) = 2 := by simp
      rw [h2] at hi hj'
      have hsum : x i + x j ≤ 1 := by
        have := add_le_add hi hj'
        rwa [rat_half_add_half] at this
      have hneg := neg_le_neg hsum
      rwa [neg_add] at hneg
  have hcube : ∀ k (x : Fin n → ℚ), CliqueProtectedSet (k + 1) x → InUnitCube x := by
    intro k x hx
    rcases hx with rfl | ⟨i, rfl⟩ | ⟨hc, _⟩
    · intro j; exact ⟨le_refl 0, zero_le_one⟩
    · intro j; dsimp only [unitVec]; split_ifs <;> simp
    · exact hc
  have hstep : ∀ k (x : Fin n → ℚ), CliqueProtectedSet (k + 1) x → CGProtected (CliqueProtectedSet k) x := by
    intro k x hx c
    rcases hx with rfl | ⟨i, rfl⟩ | ⟨hxc, hle⟩
    · refine ⟨fun _ => 0, Or.inl rfl, 0, ?_, ?_⟩
      · have hz : dotQ c (fun _ => 0) = 0 := by
          trans (ratSum (List.finRange n) (fun _ => (0 : ℚ)))
          · exact ratSum_congr fun _ _ => by simp
          · exact ratSum_zero _
        simp [hz]
      · have hz : dotQ c (fun _ => 0) = 0 := by
          trans (ratSum (List.finRange n) (fun _ => (0 : ℚ)))
          · exact ratSum_congr fun _ _ => by simp
          · exact ratSum_zero _
        simp [hz]
    · refine ⟨unitVec i, Or.inr (Or.inl ⟨i, rfl⟩), c i, ?_, ?_⟩
      · have hu : dotQ c (unitVec i) = (c i : ℚ) := by
          dsimp only [dotQ, unitVec]
          rw [ratSum_single_of_nodup (List.nodup_finRange n) (List.mem_finRange i)
            (fun w _ hne => by simp [hne])]
          simp
        exact le_of_eq hu
      · have hu : dotQ c (unitVec i) = (c i : ℚ) := by
          dsimp only [dotQ, unitVec]
          rw [ratSum_single_of_nodup (List.nodup_finRange n) (List.mem_finRange i)
            (fun w _ hne => by simp [hne])]
          simp
        exact le_of_eq hu.symm
    · let negs := (List.finRange n).filter (fun i => decide (c i < 0))
      let A : ℚ := ratSum (List.finRange n) (fun i => if 0 ≤ c i then (c i : ℚ) * x i else 0)
      let B : ℚ := ratSum (List.finRange n) (fun i => if c i < 0 then (-(c i) : ℚ) * x i else 0)
      have hA_nn : (0 : ℚ) ≤ A := ratSum_nonneg_of_forall fun i _ => by
        by_cases hc : 0 ≤ c i
        · simp only [hc, ↓reduceIte]
          have hcq : (0 : ℚ) ≤ (c i : ℚ) := by simpa using Int.cast_le (R := ℚ).mpr hc
          exact mul_nonneg hcq (hxc i).1
        · simp only [hc, ↓reduceIte]; exact le_refl 0
      have hdot_eq : dotQ c x = A + -B := by
        have hnegB : -B = ratSum (List.finRange n) (fun i => if c i < 0 then (c i : ℚ) * x i else 0) := by
          dsimp only [B]
          have hm : (-1 : ℚ) * ratSum (List.finRange n) (fun i => if c i < 0 then (-(c i) : ℚ) * x i else 0) =
              ratSum (List.finRange n) (fun i => if c i < 0 then (c i : ℚ) * x i else 0) := by
            rw [← ratSum_mul_left]
            refine ratSum_congr fun i _ => ?_
            by_cases hc : c i < 0 <;> simp [hc]
          simpa using hm
        rw [hnegB]
        dsimp only [dotQ, A]
        rw [← ratSum_add]
        refine ratSum_congr fun i _ => ?_
        by_cases hc : 0 ≤ c i
        · have hn : ¬ (c i < 0) := by omega
          simp [hc, hn]
        · have hl : c i < 0 := by omega
          simp [hc, hl]
      cases hnegs : negs with
      | nil =>
          have hB0 : B = 0 := by
            trans (ratSum (List.finRange n) (fun _ => (0 : ℚ)))
            · refine ratSum_congr fun i _ => ?_
              have hge : ¬ (c i < 0) := fun hlt => by
                have hin : i ∈ negs := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hlt⟩
                rw [hnegs] at hin; cases hin
              simp [hge]
            · exact ratSum_zero _
          refine ⟨fun _ => 0, Or.inl rfl, 0, ?_, ?_⟩
          · have hz : dotQ c (fun _ => 0) = 0 := by
              trans (ratSum (List.finRange n) (fun _ => (0 : ℚ)))
              · exact ratSum_congr fun _ _ => by simp
              · exact ratSum_zero _
            simp [hz]
          · rw [hdot_eq, hB0, neg_zero, add_zero, Int.cast_zero]; exact hA_nn
      | cons i₀ rest =>
          -- Find coordinate iMax maximizing (-c i) among negs
          have hex_max : ∀ (l : List (Fin n)), l ≠ [] →
              ∃ im ∈ l, ∀ j ∈ l, c im ≤ c j := by
            intro l
            induction l with
            | nil => intro h; exact absurd rfl h
            | cons a as ih =>
                intro _
                cases as with
                | nil => exact ⟨a, List.mem_cons_self, fun j hj => by
                    rcases List.mem_singleton.mp hj with rfl; exact Int.le_refl _⟩
                | cons b bs =>
                    obtain ⟨im, him_m, him_le⟩ := ih (List.cons_ne_nil _ _)
                    by_cases hab : c a ≤ c im
                    · refine ⟨a, List.mem_cons_self, fun j hj => ?_⟩
                      rcases List.mem_cons.mp hj with rfl | hr
                      · exact Int.le_refl _
                      · exact Int.le_trans hab (him_le j hr)
                    · refine ⟨im, List.mem_cons_of_mem _ him_m, fun j hj => ?_⟩
                      rcases List.mem_cons.mp hj with rfl | hr
                      · omega
                      · exact him_le j hr
          obtain ⟨im, him_m, _⟩ := hex_max negs (hnegs ▸ List.cons_ne_nil _ _)
          have him_neg : c im < 0 := of_decide_eq_true (List.mem_filter.mp him_m).2
          have hM_ge1 : (1 : ℚ) ≤ (-(c im) : ℚ) := by
            have : (1 : Int) ≤ -c im := by omega
            have := Int.cast_le (R := ℚ).mpr this
            simpa using this
          by_cases hBM : B ≤ (-(c im) : ℚ)
          · refine ⟨unitVec im, Or.inr (Or.inl ⟨im, rfl⟩), c im, ?_, ?_⟩
            · have hu : dotQ c (unitVec im) = (c im : ℚ) := by
                dsimp only [dotQ, unitVec]
                rw [ratSum_single_of_nodup (List.nodup_finRange n) (List.mem_finRange im)
                  (fun w _ hne => by simp [hne])]
                simp
              exact le_of_eq hu
            · have h1 : (c im : ℚ) ≤ -B := by
                have := neg_le_neg hBM
                simpa using this
              rw [hdot_eq]
              have h2 : -B ≤ A + -B := by
                have := add_le_add_right hA_nn (-B)
                simpa using this
              exact le_trans h1 h2
          · have hB_gt1 : (1 : ℚ) < B := lt_of_le_of_lt hM_ge1 (lt_of_not_ge hBM)
            let y₂ : Fin n → ℚ := fun i => if c i < 0 then (2 : ℚ) * x i else 0
            have h2_scale : ∀ i : Fin n, (2 : ℚ) * x i ≤ 1 / ((2 ^ (k + 1) : Nat) : ℚ) := by
              intro i
              have hi := hle i
              have hpow : ((2 ^ (k + 1 + 1) : Nat) : ℚ) = (2 : ℚ) * ((2 ^ (k + 1) : Nat) : ℚ) := by
                rw [Nat.pow_succ, Nat.mul_comm, Nat.cast_mul]; rfl
              rw [hpow] at hi
              have hpos : (0 : ℚ) < ((2 ^ (k + 1) : Nat) : ℚ) :=
                Nat.cast_pos.mpr (Nat.pow_pos (by decide))
              have hmul := mul_le_mul_of_nonneg_left hi (le_of_lt rat_two_pos)
              have h2d_ne : (2 : ℚ) * ((2 ^ (k + 1) : Nat) : ℚ) ≠ 0 :=
                mul_ne_zero rat_two_ne_zero (ne_of_gt hpos)
              have hsimp : (2 : ℚ) * (1 / ((2 : ℚ) * ((2 ^ (k + 1) : Nat) : ℚ))) =
                  1 / ((2 ^ (k + 1) : Nat) : ℚ) := by
                rw [eq_div_iff (ne_of_gt hpos), mul_assoc, mul_comm (1 / _), ← mul_assoc,
                  div_eq_mul_inv, one_mul, mul_inv_cancel₀ h2d_ne]
              rwa [hsimp] at hmul
            have hy₂_in : CliqueProtectedSet k y₂ := by
              refine Or.inr (Or.inr ⟨fun i => ?_, fun i => ?_⟩)
              · dsimp only [y₂]
                by_cases hc : c i < 0
                · simp only [hc, ↓reduceIte]
                  have hone : 1 / ((2 ^ (k + 1) : Nat) : ℚ) ≤ 1 := by
                    have h1le : (1 : ℚ) ≤ ((2 ^ (k + 1) : Nat) : ℚ) := by
                      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
                      simpa using Nat.cast_le (α := ℚ).mpr this
                    have hpos : (0 : ℚ) < ((2 ^ (k + 1) : Nat) : ℚ) :=
                      Nat.cast_pos.mpr (Nat.pow_pos (by decide))
                    rw [div_le_iff₀ hpos, one_mul]
                    exact h1le
                  exact ⟨mul_nonneg (le_of_lt rat_two_pos) (hxc i).1, le_trans (h2_scale i) hone⟩
                · simp only [hc, ↓reduceIte]; exact ⟨le_refl 0, zero_le_one⟩
              · dsimp only [y₂]
                by_cases hc : c i < 0
                · simp only [hc, ↓reduceIte]; exact h2_scale i
                · simp only [hc, ↓reduceIte]
                  exact div_nonneg zero_le_one (Nat.cast_nonneg _)
            have hdot_y₂ : dotQ c y₂ = -(2 : ℚ) * B := by
              dsimp only [dotQ, y₂, B]
              rw [← ratSum_mul_left]
              refine ratSum_congr fun i _ => ?_
              by_cases hc : c i < 0
              · simp only [hc, ↓reduceIte]
                rw [← mul_assoc (-(2 : ℚ)), neg_mul_neg, mul_assoc (2 : ℚ), mul_left_comm]
              · simp only [hc, ↓reduceIte, mul_zero]
            obtain ⟨m, hm_le, hm_gt⟩ := rat_exists_floor (-B)
            refine ⟨y₂, hy₂_in, m, ?_, ?_⟩
            · rw [hdot_y₂]
              have h2B : -(2 : ℚ) * B = -B + -B := by
                rw [neg_mul, two_mul, neg_add]
              have h1 : -(2 : ℚ) * B ≤ -B + -1 := by
                rw [h2B, add_comm (-B) (-1)]
                exact add_le_add_left (le_of_lt (neg_lt_neg hB_gt1)) (-B)
              have h2 : -B + -1 < (m : ℚ) := by
                have hlt' := add_lt_add_right hm_gt (-1)
                rwa [add_comm (-1 : ℚ) (-B), add_left_comm, neg_add_cancel, add_zero] at hlt'
              exact le_of_lt (lt_of_le_of_lt h1 h2)
            · rw [hdot_eq]
              have h2 : -B ≤ A + -B := by
                have := add_le_add_right hA_nn (-B)
                simpa using this
              exact le_trans hm_le h2
  refine cg_protection_induction CliqueProtectedSet hbase hcube hstep r _ ?_
  refine Or.inr (Or.inr ⟨fun _ => ?_, fun _ => le_refl _⟩)
  have hpos : (0 : ℚ) < ((2 ^ (r + 1) : Nat) : ℚ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have h1le : (1 : ℚ) ≤ ((2 ^ (r + 1) : Nat) : ℚ) := by
    have : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ _ (by decide)
    simpa using Nat.cast_le (α := ℚ).mpr this
  exact ⟨div_nonneg zero_le_one (le_of_lt hpos), (div_le_iff₀ hpos).mpr (by rw [one_mul]; exact h1le)⟩

/-- **Chvátal–Cook–Hartmann (1989) `Ω(log n)` `CG`-Rank Lower Bound on the Clique Inequality:**
Whenever `2 ^ (r + 1) < n`, the valid integer-hull inequality `∑_{i < n} x_i ≤ 1` (`cliqueIneq n`)
does not belong to `CGClosure r (cliquePolytope n)`. -/
theorem clique_inequality_cgRank_log_lower_bound {n r : Nat} (hlt : 2 ^ (r + 1) < n) :
    ¬ CGClosure r (cliquePolytope n) (cliqueIneq n) := by
  intro hmem
  have hsurv := cliquePolytope_cgPolytope_survives n r
  have hholds := hsurv.2 (cliqueIneq n) hmem
  dsimp only [cpHoldsQ, cpLhsQ, cliqueIneq] at hholds
  have hsum : ratSum (List.finRange n)
      (fun _ => ((-1 : Int) : ℚ) * (1 / ((2 ^ (r + 1) : Nat) : ℚ))) =
      -((n : ℚ) / ((2 ^ (r + 1) : Nat) : ℚ)) := by
    rw [ratSum_const, List.length_finRange]
    simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, mul_neg, mul_one_div, neg_div]
  rw [hsum] at hholds
  have hpos : (0 : ℚ) < ((2 ^ (r + 1) : Nat) : ℚ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (by decide))
  have hlt_q : ((2 ^ (r + 1) : Nat) : ℚ) < (n : ℚ) := Nat.cast_lt.mpr hlt
  have hgt1 : (1 : ℚ) < (n : ℚ) / ((2 ^ (r + 1) : Nat) : ℚ) := by
    rw [lt_div_iff₀ hpos, one_mul]; exact hlt_q
  have hrhs : ((-1 : Int) : ℚ) = -1 := by simp
  rw [hrhs] at hholds
  exact not_lt_of_ge hholds (neg_lt_neg hgt1)

/-- Hole cardinality upper-bound inequality `-∑_{i ∈ S} x_{i, j} ≥ -1` for hole `j` and pigeon
subset `S : List (Fin (n + 1))`. -/
def holeSetBound (n : Nat) (j : Fin n) (S : List (Fin (n + 1))) : CPLineq ((n + 1) * n) :=
  { coeffs := fun v =>
      if (decodePhpVar n v).2 == j && memBool (decodePhpVar n v).1 S then -1 else 0
    rhs := -1 }

private theorem decodePhpVar_phpVar_cg {n : Nat} (i : Fin (n + 1)) (j : Fin n) :
    decodePhpVar n (phpVar n i j) = (i, j) := by
  have h := phpVar_inj (phpVar_decodePhpVar (n := n) (phpVar n i j))
  exact Prod.ext h.1 h.2

private theorem phpInjectivity_eq_holeSetBound {n : Nat} {i₁ i₂ : Fin (n + 1)}
    (hlt : i₁.val < i₂.val) (j : Fin n) :
    clauseToCPLineq (phpInjectivityClause n i₁ i₂ j) = holeSetBound n j [i₁, i₂] := by
  apply CPLineq.ext
  · intro v
    dsimp only [clauseToCPLineq, phpInjectivityClause, holeSetBound]
    rw [intSum_cons, intSum_cons, intSum_nil, Int.add_zero]
    have hne : i₁ ≠ i₂ := fun h => by subst h; omega
    have hvar : ∀ (i : Fin (n + 1)),
        (phpVar n i j == v) = ((decodePhpVar n v).2 == j && (decodePhpVar n v).1 == i) := by
      intro i
      by_cases heq : phpVar n i j = v
      · subst heq
        rw [beq_self_eq_true, decodePhpVar_phpVar_cg]
        simp
      · rw [beq_eq_false_iff_ne.mpr heq]
        cases hj : (decodePhpVar n v).2 == j <;> cases hi : (decodePhpVar n v).1 == i
        · rfl
        · rfl
        · rfl
        · exfalso; apply heq
          have hj' := beq_iff_eq.mp hj
          have hi' := beq_iff_eq.mp hi
          have hpair : (decodePhpVar n v).1 = i ∧ (decodePhpVar n v).2 = j := ⟨hi', hj'⟩
          rw [← hpair.1, ← hpair.2, phpVar_decodePhpVar]
    rw [hvar i₁, hvar i₂]
    dsimp only [memBool, List.any_cons, List.any_nil, Bool.or_false]
    by_cases hj : (decodePhpVar n v).2 = j
    · by_cases h1 : (decodePhpVar n v).1 = i₁
      · by_cases h2 : (decodePhpVar n v).1 = i₂
        · exact False.elim (hne (h1.symm.trans h2))
        · simp only [beq_iff_eq.mpr hj, beq_iff_eq.mpr h1, beq_eq_false_iff_ne.mpr h2,
            decide_eq_true h1, decide_eq_false h2, Bool.true_and, Bool.true_or,
            Bool.false_eq_true, ↓reduceIte, Int.add_zero]
      · by_cases h2 : (decodePhpVar n v).1 = i₂
        · simp only [beq_iff_eq.mpr hj, beq_eq_false_iff_ne.mpr h1, beq_iff_eq.mpr h2,
            decide_eq_false h1, decide_eq_true h2, Bool.true_and, Bool.false_or, Bool.true_or,
            Bool.false_eq_true, ↓reduceIte, Int.zero_add]
        · simp only [beq_iff_eq.mpr hj, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2,
            decide_eq_false h1, decide_eq_false h2, Bool.true_and, Bool.false_or,
            Bool.false_eq_true, ↓reduceIte, Int.add_zero]
    · simp only [beq_eq_false_iff_ne.mpr hj, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Int.add_zero]
  · dsimp only [clauseToCPLineq, phpInjectivityClause, holeSetBound]
    rw [intSum_cons, intSum_cons, intSum_nil]; rfl

private theorem holeSetBound_swap_pair {n : Nat} (j : Fin n) (i₁ i₂ : Fin (n + 1)) :
    holeSetBound n j [i₁, i₂] = holeSetBound n j [i₂, i₁] := by
  apply CPLineq.ext
  · intro v
    by_cases h1 : (decodePhpVar n v).1 = i₁ <;> by_cases h2 : (decodePhpVar n v).1 = i₂ <;>
      simp [holeSetBound, memBool, h1, h2]
  · rfl

private theorem cyclic_window_nodup {α : Type} {S : List α} (hnd : S.Nodup)
    {t : Nat} (ht : t ≤ S.length) (a : Fin S.length) :
    ((List.finRange t).map fun r : Fin t =>
      S.get ⟨(a.val + r.val) % S.length, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩).Nodup := by
  have hpos : 0 < S.length := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have hget_inj : ∀ p q : Fin S.length, S.get p = S.get q → p = q := by
    intro p q heq
    have hnod := List.nodup_iff_injective_get.mp hnd
    exact hnod heq
  refine List.Nodup.map (fun r₁ r₂ heq => ?_) (List.nodup_finRange t)
  have hidx := congrArg Fin.val (hget_inj _ _ heq)
  dsimp only at hidx
  have hlt1 : r₁.val < S.length := Nat.lt_of_lt_of_le r₁.isLt ht
  have hlt2 : r₂.val < S.length := Nat.lt_of_lt_of_le r₂.isLt ht
  apply Fin.ext
  have hm1 : (a.val + r₁.val) % S.length =
      if a.val + r₁.val < S.length then a.val + r₁.val else a.val + r₁.val - S.length := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have hsub : a.val + r₁.val - S.length < S.length := by have := a.isLt; omega
      have hadd : a.val + r₁.val = S.length + (a.val + r₁.val - S.length) := by omega
      rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt hsub]; omega
  have hm2 : (a.val + r₂.val) % S.length =
      if a.val + r₂.val < S.length then a.val + r₂.val else a.val + r₂.val - S.length := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have hsub : a.val + r₂.val - S.length < S.length := by have := a.isLt; omega
      have hadd : a.val + r₂.val = S.length + (a.val + r₂.val - S.length) := by omega
      rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt hsub]; omega
  rw [hm1, hm2] at hidx
  split_ifs at hidx <;> omega

private theorem cyclic_count_eq {m t : Nat} (hm : 0 < m) (ht : t ≤ m) (p : Fin m) :
    intSum (List.finRange m) (fun a =>
      if (List.finRange t).any (fun r => decide ((a.val + r.val) % m = p.val)) then (1 : Int) else 0) =
      (t : Int) := by
  have hinner : ∀ a : Fin m,
      (if (List.finRange t).any (fun r => decide ((a.val + r.val) % m = p.val)) then (1 : Int) else 0) =
      intSum (List.finRange t) (fun r => if (a.val + r.val) % m = p.val then (1 : Int) else 0) := by
    intro a
    by_cases hex : ∃ r : Fin t, (a.val + r.val) % m = p.val
    · obtain ⟨r₀, hr₀⟩ := hex
      have hany : (List.finRange t).any (fun r => decide ((a.val + r.val) % m = p.val)) = true :=
        List.any_eq_true.mpr ⟨r₀, List.mem_finRange r₀, decide_eq_true hr₀⟩
      simp only [hany, ↓reduceIte]
      have hsingle := intSum_single_of_nodup_b (List.nodup_finRange t) (List.mem_finRange r₀)
        (f := fun r : Fin t => if (a.val + r.val) % m = p.val then (1 : Int) else 0)
        fun r _ hne => by
          have hne_mod : (a.val + r.val) % m ≠ p.val := by
            intro hmod
            have heq := hmod.trans hr₀.symm
            have hr1 : r.val < m := Nat.lt_of_lt_of_le r.isLt ht
            have hr0 : r₀.val < m := Nat.lt_of_lt_of_le r₀.isLt ht
            have hm1 : (a.val + r.val) % m =
                if a.val + r.val < m then a.val + r.val else a.val + r.val - m := by
              split_ifs with h
              · exact Nat.mod_eq_of_lt h
              · have hsub : a.val + r.val - m < m := by have := a.isLt; omega
                have hadd : a.val + r.val = m + (a.val + r.val - m) := by omega
                rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt hsub]; omega
            have hm0 : (a.val + r₀.val) % m =
                if a.val + r₀.val < m then a.val + r₀.val else a.val + r₀.val - m := by
              split_ifs with h
              · exact Nat.mod_eq_of_lt h
              · have hsub : a.val + r₀.val - m < m := by have := a.isLt; omega
                have hadd : a.val + r₀.val = m + (a.val + r₀.val - m) := by omega
                rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt hsub]; omega
            rw [hm1, hm0] at heq
            apply hne; apply Fin.ext
            split_ifs at heq <;> omega
          simp [hne_mod]
      rw [hsingle]; simp only [hr₀, ↓reduceIte]
    · have hany : (List.finRange t).any (fun r => decide ((a.val + r.val) % m = p.val)) = false := by
        cases h : (List.finRange t).any (fun r => decide ((a.val + r.val) % m = p.val)) with
        | false => rfl
        | true =>
            obtain ⟨r₀, _, hr₀⟩ := List.any_eq_true.mp h
            exact False.elim (hex ⟨r₀, of_decide_eq_true hr₀⟩)
      simp only [hany, Bool.false_eq_true, ↓reduceIte]
      exact (intSum_zero_of_forall_b fun r _ => by
        have : (a.val + r.val) % m ≠ p.val := fun h => hex ⟨r, h⟩
        simp [this]).symm
  have h1 := intSum_congr (l := List.finRange m) (fun a _ => hinner a)
  rw [h1, intSum_comm]
  have houter : ∀ r : Fin t,
      intSum (List.finRange m) (fun a => if (a.val + r.val) % m = p.val then (1 : Int) else 0) = 1 := by
    intro r
    let a₀ : Fin m := ⟨(p.val + m - r.val) % m, Nat.mod_lt _ hm⟩
    have ha₀_mod : (a₀.val + r.val) % m = p.val := by
      dsimp only [a₀]
      rw [Nat.mod_add_mod]
      have hrlt : r.val < m := Nat.lt_of_lt_of_le r.isLt ht
      have hadd : p.val + m - r.val + r.val = m + p.val := by omega
      rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt p.isLt]
    have hsingle := intSum_single_of_nodup_b (List.nodup_finRange m) (List.mem_finRange a₀)
      (f := fun a : Fin m => if (a.val + r.val) % m = p.val then (1 : Int) else 0)
      fun a _ hne => by
        have hne_m : (a.val + r.val) % m ≠ p.val := by
          intro hmod
          have heq := hmod.trans ha₀_mod.symm
          have hrlt : r.val < m := Nat.lt_of_lt_of_le r.isLt ht
          have hm1 : (a.val + r.val) % m =
              if a.val + r.val < m then a.val + r.val else a.val + r.val - m := by
            split_ifs with h
            · exact Nat.mod_eq_of_lt h
            · have hsub : a.val + r.val - m < m := by have := a.isLt; omega
              have hadd : a.val + r.val = m + (a.val + r.val - m) := by omega
              rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt hsub]; omega
          have hm0 : (a₀.val + r.val) % m =
              if a₀.val + r.val < m then a₀.val + r.val else a₀.val + r.val - m := by
            split_ifs with h
            · exact Nat.mod_eq_of_lt h
            · have hsub : a₀.val + r.val - m < m := by have := a₀.isLt; omega
              have hadd : a₀.val + r.val = m + (a₀.val + r.val - m) := by omega
              rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt hsub]; omega
          rw [hm1, hm0] at heq
          apply hne; apply Fin.ext
          split_ifs at heq <;> omega
        simp [hne_m]
    rw [hsingle]; simp only [ha₀_mod, ↓reduceIte]
  rw [intSum_congr (fun r _ => houter r), intSum_const, List.length_finRange, Int.mul_one]

/-- **Balanced Cyclic-Window `CG` Rounding for `PHP` Holes (`php_hole_bound_in_cgClosure`):**
For every hole `j : Fin n` and every duplicate-free pigeon list `S` with `1 ≤ S.length ≤ 2 ^ k + 1`,
the hole cardinality bound `holeSetBound n j S` (`∑_{i ∈ S} x_{i, j} ≤ 1`) belongs to
`CGClosure k (cnfToPolySystem (phpCNF n))`. -/
theorem php_hole_bound_in_cgClosure (n : Nat) (hn : 1 ≤ n) (j : Fin n) :
    ∀ (k : Nat) (S : List (Fin (n + 1))), S.Nodup → 1 ≤ S.length → S.length ≤ 2 ^ k + 1 →
      CGClosure k (cnfToPolySystem (phpCNF n)) (holeSetBound n j S) := by
  intro k
  induction k with
  | zero =>
      intro S hnd h1 h2
      have hlen : S.length = 1 ∨ S.length = 2 := by simp at h2; omega
      rcases hlen with hlen1 | hlen2
      · cases S with
        | nil => simp at hlen1
        | cons i₁ rest =>
            cases rest with
            | cons _ _ => simp at hlen1
            | nil =>
                have heq : boxUpper (phpVar n i₁ j) = holeSetBound n j [i₁] := by
                  apply CPLineq.ext
                  · intro v
                    dsimp only [boxUpper, holeSetBound, memBool, List.any_cons, List.any_nil,
                      Bool.or_false]
                    by_cases hv : v = phpVar n i₁ j
                    · subst hv; rw [decodePhpVar_phpVar_cg]; simp
                    · simp only [beq_eq_false_iff_ne.mpr hv, Bool.false_eq_true, ↓reduceIte]
                      by_cases hj : (decodePhpVar n v).2 = j
                      · by_cases hi : (decodePhpVar n v).1 = i₁
                        · exfalso; apply hv
                          rw [← hi, ← hj, phpVar_decodePhpVar]
                        · simp only [beq_iff_eq.mpr hj, decide_eq_false hi, Bool.true_and,
                            Bool.false_or, Bool.false_eq_true, ↓reduceIte]
                      · simp only [beq_eq_false_iff_ne.mpr hj, Bool.false_and,
                          Bool.false_eq_true, ↓reduceIte]
                  · rfl
                rw [← heq]
                exact cgClosure_axiomUpper 0 _ (phpVar n i₁ j)
      · cases S with
        | nil => simp at hlen2
        | cons i₁ rest =>
            cases rest with
            | nil => simp at hlen2
            | cons i₂ rest2 =>
                cases rest2 with
                | cons _ _ => simp at hlen2
                | nil =>
                    have hne : i₁ ≠ i₂ := fun h => by
                      have := (List.nodup_cons.mp hnd).1
                      exact this (h ▸ List.mem_cons_self)
                    have hlt_or : i₁.val < i₂.val ∨ i₂.val < i₁.val := by
                      have : i₁.val ≠ i₂.val := fun h => hne (Fin.ext h)
                      omega
                    rcases hlt_or with hlt | hgt
                    · rw [← phpInjectivity_eq_holeSetBound hlt j]
                      exact cgClosure_mem_init 0 (List.mem_map.mpr
                        ⟨phpInjectivityClause n i₁ i₂ j, phpInjectivityClause_mem_phpCNF hlt j, rfl⟩)
                    · rw [holeSetBound_swap_pair, ← phpInjectivity_eq_holeSetBound hgt j]
                      exact cgClosure_mem_init 0 (List.mem_map.mpr
                        ⟨phpInjectivityClause n i₂ i₁ j, phpInjectivityClause_mem_phpCNF hgt j, rfl⟩)
  | succ k' ih =>
      intro S hnd h1 hle
      by_cases hsmall : S.length ≤ 2 ^ k' + 1
      · exact cgClosure_succ (ih S hnd h1 hsmall)
      · let t : Nat := 2 ^ k' + 1
        have ht_pos : 0 < t := Nat.succ_pos _
        have ht_lt : t < S.length := by dsimp only [t]; omega
        have hm_pos : 0 < S.length := by omega
        have hm_le : S.length ≤ 2 * t - 1 := by
          dsimp only [t]; rw [Nat.pow_succ] at hle; omega
        have hnv : 0 < (n + 1) * n := Nat.mul_pos (Nat.succ_pos n) hn
        let win (a : Fin S.length) : List (Fin (n + 1)) :=
          (List.finRange t).map fun r : Fin t =>
            S.get ⟨(a.val + r.val) % S.length, Nat.mod_lt _ hm_pos⟩
        have hwin_mem : ∀ a : Fin S.length,
            CGClosure k' (cnfToPolySystem (phpCNF n)) (holeSetBound n j (win a)) := by
          intro a
          refine ih (win a) (cyclic_window_nodup hnd (Nat.le_of_lt ht_lt) a) ?_ ?_
          · dsimp only [win]; rw [List.length_map, List.length_finRange]; omega
          · dsimp only [win]; rw [List.length_map, List.length_finRange]
        let sumW := sumCPLineqs ((List.finRange S.length).map fun a => holeSetBound n j (win a))
        have hsumW_mem : CGClosure k' (cnfToPolySystem (phpCNF n)) sumW := by
          refine cgClosure_sumCPLineqs hnv _ ?_
          intro l hl
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hl
          exact hwin_mem a
        have hsumW_coeffs : ∀ v : Fin ((n + 1) * n),
            sumW.coeffs v = (t : Int) * (holeSetBound n j S).coeffs v := by
          intro v
          dsimp only [sumW]
          rw [sumCPLineqs_coeffs, intSum_map]
          dsimp only [holeSetBound]
          by_cases hjv : (decodePhpVar n v).2 == j
          · rw [hjv, Bool.true_and]
            by_cases hin : (decodePhpVar n v).1 ∈ S
            · simp only [memBool_iff_mem.mpr hin, ↓reduceIte]
              obtain ⟨p, hp⟩ := List.mem_iff_get.mp hin
              have hget_inj : ∀ q₁ q₂ : Fin S.length, S.get q₁ = S.get q₂ → q₁ = q₂ :=
                List.nodup_iff_injective_get.mp hnd
              have hcongr : intSum (List.finRange S.length)
                  (fun a => if (true && memBool (decodePhpVar n v).1 (win a)) = true then (-1 : Int) else 0) =
                  -intSum (List.finRange S.length)
                    (fun a => if (List.finRange t).any (fun r => decide ((a.val + r.val) % S.length = p.val))
                      then (1 : Int) else 0) := by
                rw [← intSum_neg]
                refine intSum_congr fun a _ => ?_
                have hiff : memBool (decodePhpVar n v).1 (win a) = true ↔
                    (List.finRange t).any (fun r => decide ((a.val + r.val) % S.length = p.val)) = true := by
                  rw [memBool_iff_mem, List.any_eq_true]
                  dsimp only [win]
                  rw [List.mem_map]
                  constructor
                  · rintro ⟨r, hr, heq⟩
                    refine ⟨r, hr, decide_eq_true ?_⟩
                    exact congrArg Fin.val (hget_inj _ p (heq.trans hp.symm))
                  · rintro ⟨r, hr, hmod⟩
                    refine ⟨r, hr, ?_⟩
                    rw [← hp]
                    congr 1; exact Fin.ext (of_decide_eq_true hmod)
                cases hm1 : memBool (decodePhpVar n v).1 (win a) <;>
                  cases hm2 : (List.finRange t).any (fun r => decide ((a.val + r.val) % S.length = p.val))
                · rfl
                · exact absurd (hiff.mpr hm2) (by simp [hm1])
                · exact absurd (hiff.mp hm1) (by simp [hm2])
                · rfl
              simp only [Bool.true_and] at hcongr ⊢
              rw [hcongr, cyclic_count_eq hm_pos (Nat.le_of_lt ht_lt) p]
              omega
            · simp only [memBool_false_iff.mpr hin, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
              refine intSum_zero_of_forall_b fun a _ => ?_
              have hnin : (decodePhpVar n v).1 ∉ win a := by
                intro hm
                obtain ⟨r, _, heq⟩ := List.mem_map.mp hm
                exact hin (heq ▸ List.get_mem _ _)
              rw [memBool_false_iff.mpr hnin]; rfl
          · have hjb : ((decodePhpVar n v).2 == j) = false := Bool.eq_false_iff.mpr hjv
            simp only [hjb, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
            refine intSum_zero_of_forall_b fun a _ => rfl
        have hsumW_rhs : sumW.rhs = -(S.length : Int) := by
          dsimp only [sumW]
          rw [sumCPLineqs_rhs, intSum_map]
          have hcongr : intSum (List.finRange S.length) (fun a => (holeSetBound n j (win a)).rhs) =
              intSum (List.finRange S.length) (fun _ => (-1 : Int)) :=
            intSum_congr fun _ _ => rfl
          rw [hcongr, intSum_const, List.length_finRange]
          omega
        have hdiv : ∀ v : Fin ((n + 1) * n), sumW.coeffs v % (t : Int) = 0 := by
          intro v; rw [hsumW_coeffs v]; exact Int.mul_emod_right _ _
        have hstep := cgClosure_div t ht_pos hdiv hsumW_mem
        have heq : sumW.div t = holeSetBound n j S := by
          apply CPLineq.ext
          · intro v
            dsimp only [CPLineq.div]
            rw [hsumW_coeffs v, Int.mul_ediv_cancel_left _ (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt ht_pos))]
          · dsimp only [CPLineq.div, holeSetBound, ceilDiv]
            rw [hsumW_rhs, Int.neg_neg]
            have hnum : (S.length : Int) = ((S.length - t : Nat) : Int) + (t : Int) * 1 := by omega
            have h0 : (0 : Int) ≤ ((S.length - t : Nat) : Int) := Int.natCast_nonneg _
            have hlt : ((S.length - t : Nat) : Int) < (t : Int) := by omega
            have hne : (t : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt ht_pos)
            rw [hnum, Int.add_mul_ediv_left _ 1 hne, Int.ediv_eq_zero_of_lt h0 hlt]
            rfl
        rw [heq] at hstep
        exact hstep

private theorem phpTotality_lineq_coeffs {n : Nat} (i : Fin (n + 1)) (v : Fin ((n + 1) * n)) :
    (clauseToCPLineq (phpTotalityClause n i)).coeffs v =
      if (decodePhpVar n v).1 == i then 1 else 0 := by
  dsimp only [clauseToCPLineq, phpTotalityClause]
  rw [intSum_map]
  by_cases hi : (decodePhpVar n v).1 = i
  · simp only [beq_iff_eq.mpr hi, ↓reduceIte]
    let j := (decodePhpVar n v).2
    have hsingle := intSum_single_of_nodup_b (List.nodup_finRange n) (List.mem_finRange j)
      (f := fun j' : Fin n => if phpVar n i j' == v then (1 : Int) else 0)
      fun w _ hne => by
        have hvne : phpVar n i w ≠ v := fun h => by
          have := congrArg (fun u => (decodePhpVar n u).2) h
          rw [decodePhpVar_phpVar_cg] at this
          exact hne this
        simp only [beq_eq_false_iff_ne.mpr hvne, Bool.false_eq_true, ↓reduceIte]
    rw [hsingle]
    have hveq : phpVar n i j = v := by
      dsimp only [j]; rw [← hi, phpVar_decodePhpVar]
    simp only [beq_iff_eq.mpr hveq, ↓reduceIte]
  · simp only [beq_eq_false_iff_ne.mpr hi, Bool.false_eq_true, ↓reduceIte]
    refine intSum_zero_of_forall_b fun w _ => ?_
    have hvne : phpVar n i w ≠ v := fun h => by
      have := congrArg (fun u => (decodePhpVar n u).1) h
      rw [decodePhpVar_phpVar_cg] at this
      exact hi this.symm
    simp only [beq_eq_false_iff_ne.mpr hvne, Bool.false_eq_true, ↓reduceIte]

private theorem phpTotality_lineq_rhs {n : Nat} (i : Fin (n + 1)) :
    (clauseToCPLineq (phpTotalityClause n i)).rhs = 1 := by
  dsimp only [clauseToCPLineq, phpTotalityClause]
  rw [intSum_map]
  simp only [↓reduceIte]
  rw [intSum_zero_of_forall_b (fun _ _ => rfl)]
  rfl

/-- **`O(log n)` Chvátal–Gomory Rank Upper Bound on `PHP_n` (`php_cgRank_log_upper_bound`):**
Whenever `n ≤ 2 ^ k`, the Pigeonhole Principle `phpCNF n` admits a Chvátal–Gomory refutation in
at most `k` rounds and a `CPProof` of division-depth `≤ k`. -/
theorem php_cgRank_log_upper_bound (n k : Nat) (hkn : n ≤ 2 ^ k) :
    HasCGRefutation k (cnfToPolySystem (phpCNF n)) ∧
    (∃ π : CPProof (phpCNF n), cpDivisionDepth π ≤ k) := by
  have href : HasCGRefutation k (cnfToPolySystem (phpCNF n)) := by
    cases n with
    | zero =>
        have hc : ([] : Clause ((0 + 1) * 0)) ∈ phpCNF 0 :=
          phpTotalityClause_mem_phpCNF 0 ⟨0, Nat.zero_lt_one⟩
        refine ⟨clauseToCPLineq [], cgClosure_mem_init k (List.mem_map.mpr ⟨[], hc, rfl⟩), ?_⟩
        dsimp only [CPLineq.isContradiction, clauseToCPLineq]
        simp [intSum_nil]
    | succ m =>
        let n' := m + 1
        have hn' : 1 ≤ n' := Nat.succ_pos m
        have hnv : 0 < (n' + 1) * n' := Nat.mul_pos (Nat.succ_pos n') hn'
        let allHoles := sumCPLineqs ((List.finRange n').map fun j =>
          holeSetBound n' j (List.finRange (n' + 1)))
        have hholes_mem : CGClosure k (cnfToPolySystem (phpCNF n')) allHoles := by
          refine cgClosure_sumCPLineqs hnv _ ?_
          intro l hl
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
          refine php_hole_bound_in_cgClosure n' hn' j k (List.finRange (n' + 1))
            (List.nodup_finRange _) ?_ ?_
          · rw [List.length_finRange]; omega
          · rw [List.length_finRange]; omega
        let allPigeons := sumCPLineqs ((List.finRange (n' + 1)).map fun i =>
          clauseToCPLineq (phpTotalityClause n' i))
        have hpigeons_mem : CGClosure k (cnfToPolySystem (phpCNF n')) allPigeons := by
          refine cgClosure_sumCPLineqs hnv _ ?_
          intro l hl
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
          exact cgClosure_mem_init k (List.mem_map.mpr
            ⟨phpTotalityClause n' i, phpTotalityClause_mem_phpCNF n' i, rfl⟩)
        refine ⟨allHoles.add allPigeons, cgClosure_add hholes_mem hpigeons_mem, ?_⟩
        have hcoeff_h : ∀ v : Fin ((n' + 1) * n'), allHoles.coeffs v = -1 := by
          intro v
          dsimp only [allHoles]
          rw [sumCPLineqs_coeffs, intSum_map]
          have hsingle := intSum_single_of_nodup_b (List.nodup_finRange n')
            (List.mem_finRange (decodePhpVar n' v).2)
            (f := fun j : Fin n' => (holeSetBound n' j (List.finRange (n' + 1))).coeffs v)
            fun w _ hne => by
              dsimp only [holeSetBound]
              simp only [beq_eq_false_iff_ne.mpr hne.symm, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [hsingle]
          dsimp only [holeSetBound]
          simp only [beq_self_eq_true, Bool.true_and, memBool_iff_mem.mpr (List.mem_finRange _), ↓reduceIte]
        have hcoeff_p : ∀ v : Fin ((n' + 1) * n'), allPigeons.coeffs v = 1 := by
          intro v
          dsimp only [allPigeons]
          rw [sumCPLineqs_coeffs, intSum_map]
          have hsingle := intSum_single_of_nodup_b (List.nodup_finRange (n' + 1))
            (List.mem_finRange (decodePhpVar n' v).1)
            (f := fun i : Fin (n' + 1) => (clauseToCPLineq (phpTotalityClause n' i)).coeffs v)
            fun w _ hne => by
              rw [phpTotality_lineq_coeffs]
              simp only [beq_eq_false_iff_ne.mpr hne.symm, Bool.false_eq_true, ↓reduceIte]
          rw [hsingle, phpTotality_lineq_coeffs]
          simp only [beq_self_eq_true, ↓reduceIte]
        have hrhs_h : allHoles.rhs = -(n' : Int) := by
          dsimp only [allHoles]
          rw [sumCPLineqs_rhs, intSum_map]
          have hcongr : intSum (List.finRange n') (fun j => (holeSetBound n' j (List.finRange (n' + 1))).rhs) =
              intSum (List.finRange n') (fun _ => (-1 : Int)) := intSum_congr fun _ _ => rfl
          rw [hcongr, intSum_const, List.length_finRange]; omega
        have hrhs_p : allPigeons.rhs = (n' + 1 : Int) := by
          dsimp only [allPigeons]
          rw [sumCPLineqs_rhs, intSum_map]
          have hcongr : intSum (List.finRange (n' + 1)) (fun i => (clauseToCPLineq (phpTotalityClause n' i)).rhs) =
              intSum (List.finRange (n' + 1)) (fun _ => (1 : Int)) :=
            intSum_congr fun i _ => phpTotality_lineq_rhs i
          rw [hcongr, intSum_const, List.length_finRange]; omega
        dsimp only [CPLineq.isContradiction]
        rw [Bool.and_eq_true]
        refine ⟨List.all_eq_true.mpr fun v _ => by
            dsimp only [CPLineq.add]; rw [hcoeff_h v, hcoeff_p v]; rfl,
          decide_eq_true (by dsimp only [CPLineq.add]; rw [hrhs_h, hrhs_p]; omega)⟩
  exact ⟨href, (cpProof_divisionDepth_le_iff_hasCGRefutation (phpCNF n) k).mpr href⟩

/-- Explicit `Nat.log 2 n + 1` Chvátal–Gomory rank upper bound for `phpCNF n`. -/
theorem php_cgRank_natLog_upper_bound (n : Nat) :
    HasCGRefutation (Nat.log 2 n + 1) (cnfToPolySystem (phpCNF n)) ∧
    (∃ π : CPProof (phpCNF n), cpDivisionDepth π ≤ Nat.log 2 n + 1) := by
  refine php_cgRank_log_upper_bound n (Nat.log 2 n + 1) ?_
  by_cases hn0 : n = 0
  · subst hn0; decide
  · exact Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)

/-- **Master Synthesis — Chvátal–Gomory Closure & Rank Theory:**
Bundles the six core theorems of `PNP.ChvatalGomoryRankCore` and `PNP.ChvatalGomoryRankBounds`:
1. Exact syntactic equivalence `cpDivisionDepth π ≤ r ↔ HasCGRefutation r` for every `CNF n`;
2. Finite `[0, 1]^n` completeness bound (`≤ n` rounds for every empty `PolySystem n`);
3. Exact linear `n - 1` `CG`-rank on both `allCubeCNF n` and `unsatParityCNF n` (`n ≥ 2`);
4. BOGHMP (2006) Theorem 4.7 linear `Ω(r * p / q)` `CG`-rank lower bound on `(r, 2 + p/q)`-expander
   Tseitin formulas, instantiated to `Ω(n^2) = Ω(|E|)` on `completeGraph n` (`n ≥ 6`);
5. Chvátal–Cook–Hartmann (1989) `Ω(log n)` `CG`-rank lower bound on `cliquePolytope n`;
6. Matching `O(log n)` (`≤ Nat.log 2 n + 1`) `CG`-rank upper bound on `phpCNF n`. -/
theorem chvatal_gomory_rank_synthesis :
    (∀ (n : Nat) (cnf : CNF n) (r : Nat),
      (∃ π : CPProof cnf, cpDivisionDepth π ≤ r) ↔ HasCGRefutation r (cnfToPolySystem cnf)) ∧
    (∀ (n : Nat) (P : PolySystem n), (∀ a : Assignment n, ¬ IntSol P a) → HasCGRefutation n P) ∧
    (∀ (n : Nat), 2 ≤ n →
      HasCGRefutation (n - 1) (cnfToPolySystem (allCubeCNF n)) ∧
      CGRankAtLeast (n - 1) (cnfToPolySystem (allCubeCNF n)) ∧
      HasCGRefutation (n - 1) (cnfToPolySystem (unsatParityCNF n)) ∧
      CGRankAtLeast (n - 1) (cnfToPolySystem (unsatParityCNF n))) ∧
    (∀ (n : Nat), 6 ≤ n →
      CGRankAtLeast ((n / 2 - 2) * (n / 2))
        (cnfToPolySystem (tseitinCNF (completeGraph n) (completeOddCharge n)))) ∧
    (∀ (n r : Nat), 2 ^ (r + 1) < n → ¬ CGClosure r (cliquePolytope n) (cliqueIneq n)) ∧
    (∀ (n : Nat),
      HasCGRefutation (Nat.log 2 n + 1) (cnfToPolySystem (phpCNF n)) ∧
      (∃ π : CPProof (phpCNF n), cpDivisionDepth π ≤ Nat.log 2 n + 1)) :=
  ⟨fun _ cnf r => cpProof_divisionDepth_le_iff_hasCGRefutation cnf r,
   fun _ P hu => unsat_polySystem_hasCGRefutation P hu,
   fun _ hn =>
     let h1 := allCubeCNF_cgRank_exact hn
     let h2 := unsatParityCNF_cgRank_exact hn
     ⟨h1.1, h1.2.1, h2.1, h2.2.1⟩,
   fun _ hn => (completeGraphTseitin_cgRank_lower_bound hn).2.1,
   fun _ _ hlt => clique_inequality_cgRank_log_lower_bound hlt,
   fun n => php_cgRank_natLog_upper_bound n⟩

end PNP.ChvatalGomoryRankBounds
