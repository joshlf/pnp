/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BSSV03SuperlinearTimeSpaceLBTheorem
import PNP.RegularResAndROBP
import PNP.DeterministicQueryLiftingCore
import PNP.SATTimeSpaceTradeoff
import PNP.WilliamsSqrtSpaceSimulationTheorem
import PNP.SherstovDiscrepancyAndCommLB

/-!
# Atlas: randomized branching-program time-space trade-offs (Beame–Saks–Sun–Vee 2003)

This module connects the Beame–Saks–Sun–Vee development (`PNP.BSSV03EmbeddedRectangleCore`,
`PNP.BSSV03QuadraticFormDiscrepancyCore`, `PNP.BSSV03SuperlinearTimeSpaceLBTheorem`) to the
published library and collects the main statements in one capstone theorem
(`randomized_bp_timespace_bssv03_atlas`).

1. **Decision-tree pillar (`PNP.DeterministicQueryLiftingCore`).** A Boolean decision tree of
   depth `d` is a branching program of length `d` whose states are subtrees (`dtToQBP`,
   `dtToQBP_eval`); hence every function of decision-tree depth `d` (`HasDTDepth`) is computed
   by a branching program in `d` steps (`qbp_of_hasDTDepth`). Branching programs therefore
   generalize the query model, and the time bound `T > C n` is a statement about the length of
   such generalized query algorithms.
2. **Communication pillar (`PNP.SherstovDiscrepancyAndCommLB`).** The bias bound of the
   quadratic-form module, applied with both sides equal to all coordinates, says that the
   centred indicator of the Cauchy bilinear form `[u^T M v = 0]` has discrepancy at most
   `√(|A| |B| p^n)` on every combinatorial rectangle (`bilin_rect_disc`). Feeding this into the
   published `corr_le_weighted` bounds the correlation of every deterministic protocol
   (`bilin_protocol_corr`), and gives the lower bound `p^n ≤ p² 4^c` for every protocol of cost
   `c` that computes the bilinear zero test exactly (`bilin_comm_lb`): about `(n/2) log₂ p`
   bits.
3. **Read-once pillar (`PNP.RegularResAndROBP`).** For a program that reads every variable at
   most once (the read-once branching programs of the resolution/ROBP correspondence), every
   variable is a low-read variable for `d = 1` (`lowSet_eq_univ_of_readOnce`), so the coverage
   lemma applies with the smallest possible depth parameter. The published soundness of search
   read-once branching programs (`searchROBP_sound`) is recorded in the capstone.
4. **Uniform time-space pillars (`PNP.SATTimeSpaceTradeoff`,
   `PNP.WilliamsSqrtSpaceSimulationTheorem`).** For uniform machines the library contains the
   indirect-diagonalization trade-off for SAT (in the idealized setting, `SAT ∈ DTISP(n^c, n^0)`
   forces `c² ≥ 2`, `sat_dtisp_exponent_ge`) and Williams's simulation of time `T` in space
   `O(√(T log T))`. These are uniform statements about Turing machines; the branching-program
   bound here is non-uniform and unconditional, but it applies to an explicit problem in `P`
   rather than to SAT, and it gives only a superlinear (not polynomial) time bound.
-/

namespace PNP.BSSV03

open Finset Matrix

section DecisionTrees

open PNP.DeterministicQueryLiftingCore

variable {n : ℕ}

/-- The variable a decision-tree node queries (an arbitrary fixed variable at leaves). -/
def dtQuery (i0 : Fin n) : QueryDT n Bool → Fin n
  | .leaf _ => i0
  | .branch q _ => q

/-- The subtree reached from a node on answer `a` (leaves stay put). -/
def dtNext : QueryDT n Bool → Bool → QueryDT n Bool
  | .leaf v, _ => .leaf v
  | .branch _ k, a => k a

/-- The output attached to a node (the value at a leaf). -/
def dtAcc : QueryDT n Bool → Bool
  | .leaf v => v
  | .branch _ _ => false

/-- A decision tree as a branching program whose states are subtrees. -/
def dtToQBP (i0 : Fin n) (t : QueryDT n Bool) : QBP n Bool (QueryDT n Bool) where
  start := t
  query _ s := dtQuery i0 s
  next _ s a := dtNext s a
  accept s := dtAcc s

/-- Running the tree program for `k + 1` steps is running the subtree program for `k` steps. -/
theorem dtToQBP_run_succ (i0 : Fin n) (x : Fin n → Bool) :
    ∀ k (t : QueryDT n Bool), (dtToQBP i0 t).run x (k + 1) =
      (dtToQBP i0 (dtNext t (x (dtQuery i0 t)))).run x k
  | 0, _ => rfl
  | k + 1, t => by
    rw [QBP.run_succ, dtToQBP_run_succ i0 x k t, QBP.run_succ]
    rfl

/-- **Decision trees are branching programs.** A tree of depth at most `d` is computed by
`dtToQBP` in `d` steps. -/
theorem dtToQBP_eval (i0 : Fin n) (x : Fin n → Bool) :
    ∀ (t : QueryDT n Bool) (d : ℕ), dtDepth t ≤ d → (dtToQBP i0 t).eval d x = t.eval x := by
  intro t
  induction t with
  | leaf v =>
    intro d _
    have hstay : ∀ k, (dtToQBP i0 (.leaf v)).run x k = .leaf v := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [dtToQBP_run_succ]; exact ih
    simp only [QBP.eval, hstay]
    rfl
  | branch q k ih =>
    intro d hd
    simp only [dtDepth] at hd
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hd' := Nat.le_of_succ_le_succ hd
    have hk : dtDepth (k (x q)) ≤ d' := by
      cases x q
      · exact le_trans (le_max_left _ _) hd'
      · exact le_trans (le_max_right _ _) hd'
    simp only [QBP.eval, dtToQBP_run_succ]
    exact ih (x q) d' hk

/-- Every function of decision-tree depth `d` is computed by a branching program of length
`d`. -/
theorem qbp_of_hasDTDepth (i0 : Fin n) {f : (Fin n → Bool) → Bool} {d : ℕ} (h : HasDTDepth f d) :
    ∃ P : QBP n Bool (QueryDT n Bool), ∀ x, P.eval d x = f x := by
  obtain ⟨t, hdepth, hcomp⟩ := h
  exact ⟨dtToQBP i0 t, fun x => (dtToQBP_eval i0 x t d hdepth).trans (hcomp x)⟩

end DecisionTrees

section Communication

open PNP.DeterministicQueryLiftingCore PNP.SherstovDiscrepancyAndCommLB

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

/-- The centred indicator `[u^T M v = 0] - 1/p` of the Cauchy bilinear form. -/
noncomputable def bilinPsi (n p : ℕ) [Fact p.Prime] (u v : Fin n → ZMod p) : ℝ :=
  (if u ⬝ᵥ cauchyMat n p *ᵥ v = 0 then 1 else 0) - 1 / p

/-- Every vector is supported on the full coordinate set. -/
theorem mem_suppBox_univ (u : Fin n → ZMod p) : u ∈ suppBox (univ : Finset (Fin n)) :=
  mem_suppBox.mpr (fun i hi => absurd (mem_univ i) hi)

/-- **Rectangle discrepancy of the Cauchy bilinear form.** For all `A, B ⊆ 𝔽_p^n`,
`|∑_{u ∈ A, v ∈ B} ([u^T M v = 0] - 1/p)| ≤ √(|A| |B| p^n)`. -/
theorem bilin_rect_disc (hp : 2 * n < p) (A B : Finset (Fin n → ZMod p)) :
    |∑ a ∈ A, ∑ b ∈ B, bilinPsi n p a b| ≤ Real.sqrt (A.card * B.card * (p : ℝ) ^ n) := by
  classical
  have hdev := count_dev (univ : Finset (Fin n)) univ (cauchyMat n p)
    (cauchy_mulVec_injective hp univ univ le_rfl) A B (fun u _ => mem_suppBox_univ u)
    (fun v _ => mem_suppBox_univ v) (fun _ => 0) (fun _ => 0) 0
  rw [card_univ, Fintype.card_fin] at hdev
  have hsum : ∑ a ∈ A, ∑ b ∈ B, bilinPsi n p a b =
      (((A ×ˢ B).filter (fun uv => uv.1 ⬝ᵥ cauchyMat n p *ᵥ uv.2 + (fun _ => (0 : ZMod p)) uv.1 +
        (fun _ => (0 : ZMod p)) uv.2 = 0)).card : ℝ) - A.card * B.card / p := by
    rw [card_filter, sum_product]
    simp only [bilinPsi, add_zero, sum_sub_distrib, sum_const, nsmul_eq_mul]
    push_cast
    ring
  rw [hsum]
  exact hdev

/-- **Protocol correlation bound** (via the published `corr_le_weighted`): every deterministic
two-party protocol `P` of cost `c` satisfies
`|∑_{u ∈ A, v ∈ B} ([u^T M v = 0] - 1/p) sgn(P(u, v))| ≤ 2^c √(p^(3n))`. -/
theorem bilin_protocol_corr (hp : 2 * n < p)
    (P : DetCommProtocol (Fin n → ZMod p) (Fin n → ZMod p) Bool)
    (A B : Finset (Fin n → ZMod p)) :
    |∑ a ∈ A, ∑ b ∈ B, bilinPsi n p a b * PNP.SherstovApproxDegreeDualCore.sgn (P.eval a b)| ≤
      (2 : ℝ) ^ P.ccCost * Real.sqrt ((p : ℝ) ^ n * (p : ℝ) ^ n * (p : ℝ) ^ n) := by
  refine corr_le_weighted (bilinPsi n p) _ (fun A' B' => ?_) P A B
  refine (bilin_rect_disc hp A' B').trans (Real.sqrt_le_sqrt ?_)
  have hcard : ∀ C : Finset (Fin n → ZMod p), (C.card : ℝ) ≤ (p : ℝ) ^ n := by
    intro C
    have := card_le_univ C
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
    exact_mod_cast this
  have h0 : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
  have := mul_le_mul (hcard A') (hcard B') (by positivity) h0
  exact mul_le_mul_of_nonneg_right this h0

/-- **Communication lower bound for the bilinear zero test.** A deterministic protocol of cost
`c` that computes `[u^T M v = 0]` exactly satisfies `p^n ≤ p² 4^c`, i.e.
`c ≥ ((n - 2) / 2) log₂ p`. -/
theorem bilin_comm_lb (hp : 2 * n < p)
    (P : DetCommProtocol (Fin n → ZMod p) (Fin n → ZMod p) Bool)
    (hP : ∀ u v, P.eval u v = decide (u ⬝ᵥ cauchyMat n p *ᵥ v = 0)) :
    (p : ℝ) ^ n ≤ (p : ℝ) ^ 2 * 4 ^ P.ccCost := by
  classical
  have hcorr := bilin_protocol_corr hp P univ univ
  have hppos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  set N : ℝ := (p : ℝ) ^ n with hN
  have hNpos : 0 < N := by positivity
  have hcardU : ((univ : Finset (Fin n → ZMod p)).card : ℝ) = N := by
    rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rfl
  -- each term equals `-(1 - 1/p)` on zeros and `-1/p` on nonzeros, so it is at most `-1/p`
  have hterm : ∀ u v : Fin n → ZMod p,
      bilinPsi n p u v * PNP.SherstovApproxDegreeDualCore.sgn (P.eval u v) ≤ -(1 / p) := by
    intro u v
    rw [hP]
    have h2p : 2 / (p : ℝ) ≤ 1 := by rw [div_le_one hppos]; exact hp2
    have h2p' : 2 * (1 / (p : ℝ)) ≤ 1 := by rw [mul_one_div]; exact h2p
    by_cases h : u ⬝ᵥ cauchyMat n p *ᵥ v = 0
    · simp only [bilinPsi, h, PNP.SherstovApproxDegreeDualCore.sgn, decide_true, ite_true]
      linarith
    · simp only [bilinPsi, h, PNP.SherstovApproxDegreeDualCore.sgn, decide_false, ite_false]
      norm_num
  have hsum : ∑ a ∈ (univ : Finset (Fin n → ZMod p)), ∑ b ∈ (univ : Finset (Fin n → ZMod p)),
      bilinPsi n p a b * PNP.SherstovApproxDegreeDualCore.sgn (P.eval a b) ≤ -(N * N / p) := by
    calc _ ≤ ∑ _a ∈ (univ : Finset (Fin n → ZMod p)), ∑ _b ∈ (univ : Finset (Fin n → ZMod p)),
          -(1 / (p : ℝ)) := sum_le_sum (fun a _ => sum_le_sum (fun b _ => hterm a b))
      _ = -(N * N / p) := by
          rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hcardU]
          ring
  have hpos' : 0 < N * N / p := by positivity
  have habs : N * N / p ≤ (2 : ℝ) ^ P.ccCost * Real.sqrt (N * N * N) := by
    refine le_trans ?_ hcorr
    rw [abs_of_neg (by linarith)]
    linarith
  -- square both sides
  have hs : Real.sqrt (N * N * N) ^ 2 = N * N * N := Real.sq_sqrt (by positivity)
  have hsq : (N * N / p) ^ 2 ≤ ((2 : ℝ) ^ P.ccCost) ^ 2 * (N * N * N) := by
    have h0 : 0 ≤ N * N / p := by positivity
    have := pow_le_pow_left₀ h0 habs 2
    rw [mul_pow, hs] at this
    exact this
  have h4 : ((2 : ℝ) ^ P.ccCost) ^ 2 = 4 ^ P.ccCost := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h4, div_pow] at hsq
  rw [div_le_iff₀ (by positivity)] at hsq
  have : N * (N * N * N) ≤ ((p : ℝ) ^ 2 * 4 ^ P.ccCost) * (N * N * N) := by nlinarith
  exact le_of_mul_le_mul_right this (by positivity)

end Communication

section ReadOnce

variable {n : ℕ} {D : Type*} {St : Type*}

/-- `P` is read-once during its first `r ℓ` steps: no variable is read twice on any input. -/
def IsReadOnce (P : QBP n D St) (ℓ r : ℕ) : Prop := ∀ x v, P.readCount ℓ r x v ≤ 1

/-- For read-once programs every variable is a low-read variable with `d = 1`. -/
theorem lowSet_eq_univ_of_readOnce {P : QBP n D St} {ℓ r : ℕ} (h : IsReadOnce P ℓ r)
    (x : Fin n → D) : P.lowSet ℓ r 1 x = univ := by
  ext v
  simp only [QBP.lowSet, mem_filter, mem_univ, true_and, iff_true]
  exact h x v

end ReadOnce

section Uniform

/-- The idealized indirect-diagonalization bound for SAT, in contrapositive form: if SAT is in
time `n^c` and space `n^0` in a time-space system with `D = 1`, then `c² ≥ 2`. -/
theorem sat_dtisp_exponent_ge {Lang : Type} (sys : PNP.SATTimeSpaceTradeoff.TimeSpaceSystem Lang)
    (hD1 : sys.D = 1) {c : ℚ} (hc : 0 ≤ c)
    (hsat : PNP.SATTimeSpaceTradeoff.SATInDTIMESpace sys c 0) : 2 ≤ c ^ 2 := by
  by_contra h
  push Not at h
  exact PNP.SATTimeSpaceTradeoff.one_round_c_squared_lt_two sys hD1 hc hsat h

end Uniform

/-- **Capstone: randomized branching-program time-space trade-offs (BSSV 2003) in the
published library.**

1. Embedded-rectangle decomposition: for every `D`-ary program run for `r ℓ` steps with
   `2 r ℓ ≤ (d + 1) n` and `m 2^(d+3) ≤ n`, some colouring makes both sides of size `≥ m` for all
   but a `4^(d+3)(d ℓ + 1)/n` fraction of the inputs, every class is an embedded rectangle, and
   the output is constant on classes.
2. Bias of the Cauchy quadratic form on every embedded rectangle.
3. BSSV03 main theorem for the zero test `QF` (error `≤ 1/(2p)` forces `T > C n`).
4. Bounded-error version for `QFhalf` (error `≤ 1/3` forces `T > C n`).
5. Decision trees of depth `d` are branching programs of length `d`.
6. Communication lower bound `p^n ≤ p² 4^c` for the bilinear zero test.
7. Read-once programs have every variable low-read.
8. The SAT time-space exponent bound `c² ≥ 2` (idealized indirect diagonalization).
9. Williams's simulation of time `T` in space `O(√(T log T))` (published statement).
10. Soundness of search read-once branching programs (published statement). -/
theorem randomized_bp_timespace_bssv03_atlas :
    (∀ (n : ℕ) (D St : Type) [Fintype D] [DecidableEq D] [Fintype St] [DecidableEq St]
      (P : QBP n D St) (ℓ r d m : ℕ), 0 < ℓ → 0 < n → 2 * (r * ℓ) ≤ (d + 1) * n →
      m * 2 ^ (d + 3) ≤ n →
      ∃ A : Finset (Fin r ⊕ Fin n),
        (1 - 4 ^ (d + 3) * (d * ℓ + 1) / n) * (Fintype.card D : ℝ) ^ n ≤
          ((univ.filter (fun x => P.IsGood ℓ r m A x)).card : ℝ) ∧
        (∀ x, IsEmbeddedRect (P.sideU ℓ r A x) (P.sideV ℓ r A x) x (P.cls ℓ r A x)) ∧
        (∀ x, ∀ y ∈ P.cls ℓ r A x, P.eval (r * ℓ) y = P.eval (r * ℓ) x)) ∧
    (∀ (n p : ℕ) [Fact p.Prime], 2 * n < p → 2 < p →
      ∀ (U V : Finset (Fin n)) (z : Fin n → ZMod p) (R : Finset (Fin n → ZMod p)),
        IsEmbeddedRect U V z R → ∀ s : ZMod p,
          |((R.filter (fun x => qform (cauchyMat n p) x = s)).card : ℝ) - R.card / p| ≤
            Real.sqrt (R.card * (p : ℝ) ^ max U.card V.card)) ∧
    (∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ (p : ℕ) [Fact p.Prime], 2 * n < p →
      ∀ (St : Type) [Fintype St] [DecidableEq St] (Sp : ℕ), Fintype.card St ≤ 2 ^ Sp → Sp ≤ n →
      ∀ (Ω : Type) [Fintype Ω] (R : RandQBP n (ZMod p) St Ω) (T : ℕ),
        (∀ x, R.errProb T (QF n p) x ≤ 1 / (2 * p)) → C * n < T) ∧
    (∀ C : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ (p : ℕ) [Fact p.Prime], 2 * n < p →
      ∀ (St : Type) [Fintype St] [DecidableEq St] (Sp : ℕ), Fintype.card St ≤ 2 ^ Sp → Sp ≤ n →
      ∀ (Ω : Type) [Fintype Ω] (R : RandQBP n (ZMod p) St Ω) (T : ℕ),
        (∀ x, R.errProb T (QFhalf n p) x ≤ 1 / 3) → C * n < T) ∧
    (∀ (n : ℕ) (i0 : Fin n) (t : PNP.DeterministicQueryLiftingCore.QueryDT n Bool) (d : ℕ),
      PNP.DeterministicQueryLiftingCore.dtDepth t ≤ d →
        ∀ x, (dtToQBP i0 t).eval d x = t.eval x) ∧
    (∀ (n p : ℕ) [Fact p.Prime], 2 * n < p →
      ∀ P : PNP.DeterministicQueryLiftingCore.DetCommProtocol (Fin n → ZMod p) (Fin n → ZMod p)
        Bool, (∀ u v, P.eval u v = decide (u ⬝ᵥ cauchyMat n p *ᵥ v = 0)) →
          (p : ℝ) ^ n ≤ (p : ℝ) ^ 2 * 4 ^ P.ccCost) ∧
    (∀ (n : ℕ) (D St : Type) (P : QBP n D St) (ℓ r : ℕ), IsReadOnce P ℓ r →
      ∀ x, P.lowSet ℓ r 1 x = univ) ∧
    (∀ {Lang : Type} (sys : PNP.SATTimeSpaceTradeoff.TimeSpaceSystem Lang), sys.D = 1 →
      ∀ c : ℚ, 0 ≤ c → PNP.SATTimeSpaceTradeoff.SATInDTIMESpace sys c 0 → 2 ≤ c ^ 2) ∧
    (type_of% @PNP.WilliamsSqrtSpaceSimulationTheorem.williams_dtime_subset_sqrt_space) ∧
    (type_of% @PNP.RegularResAndROBP.searchROBP_sound) :=
  ⟨fun n D St _ _ _ _ P ℓ r d m hℓ hn h2 hm => by
      obtain ⟨A, h1, h2', h3, -⟩ := bssv03_bp_embedded_rect_decomp P hℓ hn h2 hm
      exact ⟨A, h1, h2', h3⟩,
    fun n p _ hp hp2 U V z R hR s => bssv03_quad_form_rect_bias hp hp2 hR s,
    bssv03_quadratic_form_timespace_lb,
    bssv03_balanced_quadratic_form_timespace_lb,
    fun n i0 t d hd x => dtToQBP_eval i0 x t d hd,
    fun n p _ hp P hP => bilin_comm_lb hp P hP,
    fun n D St P ℓ r h x => lowSet_eq_univ_of_readOnce h x,
    fun sys hD1 c hc hsat => sat_dtisp_exponent_ge sys hD1 hc hsat,
    @PNP.WilliamsSqrtSpaceSimulationTheorem.williams_dtime_subset_sqrt_space,
    @PNP.RegularResAndROBP.searchROBP_sound⟩

end PNP.BSSV03
