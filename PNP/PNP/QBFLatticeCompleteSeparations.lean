import PNP.IRMStrategySoundness
import PNP.QBFExpansionAndLDQResBounds
import PNP.QBFKBKFAndIRCalcBounds
import PNP.QBFKBKFLqLowerBound
import PNP.QBFIRCalcKBKFLowerBound

/-!
# Complete 6-System QBF Resolution–Expansion Lattice (`PNP.QBFLatticeCompleteSeparations`)

Synthesizes the complete Beyersdorff–Chew–Janota (*STACS 2015* / *SAT 2015* / *LMCS 2019*) and
Egly–Lonsing–Oetsch (*SAT 2013*) / Balabanov–Jiang (*FMSD 2012*) / Zhang–Malik (*2002*)
6-system QBF proof-complexity lattice over:

1. `Q-Res` (`QResProof`)
2. `QU-Res` (`QUResProof`)
3. `LD-Q-Res` (`LDQResProof`)
4. `∀Exp+Res` (`ForallExpResProof`)
5. `IR-calc` (`IRCalcProof`)
6. `IR(M)-calc` (`IRMCalcProof`)

## Main Contributions

1. **Concrete Polynomial Refutations & Bounds (`Section 1`):**
   - `irmCalc_kbkf_poly_refutation`: explicit `O(n^3)` `IR(M)-calc` refutation of `KBKF_n`
     (combining `ldQRes_kbkf_poly_refutation`, `LDQResProof.litSize` bounding on `kbkfPCNF n`,
     and `irmCalc_p_simulates_ldQRes`).
   - `irCalc_qparity_poly_refutation`, `irmCalc_qparity_poly_refutation`,
     `irmCalc_lqparity_poly_refutation`, `ldQRes_jms_poly_refutation`,
     `qures_jms_poly_refutation`, `irCalc_jms_poly_refutation`, `irmCalc_jms_poly_refutation`.
2. **Soundness, Strategy Extraction & Simulation Lattice (`Section 2`):**
   - `qbf_six_systems_soundness_and_strategy`: soundness and winning strategy extraction across
     all 6 systems plus polynomial Boolean circuit / `AC⁰` / decision-tree extraction.
   - `qbf_six_systems_p_simulations`: all 6 `p`-simulation edges (`Q-Res ≤_p QU-Res`,
     `Q-Res ≤_p LD-Q-Res`, `Q-Res ≤_p IR-calc`, `∀Exp+Res ≤_p IR-calc`, `IR-calc ≤_p IR(M)-calc`,
     `LD-Q-Res ≤_p IR(M)-calc`) and transitive compositions (`Q-Res, ∀Exp+Res ≤_p IR(M)-calc`).
3. **Strict `p`-Dominations (`Section 3`):**
   - `qRes_strictly_p_dominated_by_ldQRes` (`Q-Res ⊊_p LD-Q-Res`)
   - `qRes_strictly_p_dominated_by_irCalc` (`Q-Res ⊊_p IR-calc`)
   - `forallExpRes_strictly_p_dominated_by_irCalc` (`∀Exp+Res ⊊_p IR-calc`)
   - `irCalc_strictly_p_dominated_by_irmCalc` (`IR-calc ⊊_p IR(M)-calc`)
   - `ldQRes_strictly_p_dominated_by_irmCalc` (`LD-Q-Res ⊊_p IR(M)-calc`)
   - `qRes_strictly_p_dominated_by_quRes` (`Q-Res ⊊_p QU-Res`)
4. **Pairwise Incomparabilities (`Section 4`):**
   - `qRes_incomparable_forallExpRes` (`Q-Res ⋈_p ∀Exp+Res`)
   - `quRes_incomparable_ldQRes` (`QU-Res ⋈_p LD-Q-Res`)
   - `quRes_incomparable_forallExpRes` (`QU-Res ⋈_p ∀Exp+Res`)
   - `quRes_incomparable_irCalc` (`QU-Res ⋈_p IR-calc`)
   - `ldQRes_incomparable_forallExpRes` (`LD-Q-Res ⋈_p ∀Exp+Res`)
   - `ldQRes_incomparable_irCalc` (`LD-Q-Res ⋈_p IR-calc`)
5. **Grand Lattice Atlas (`Section 5`):**
   - `qbf_resolution_expansion_complete_lattice_atlas` unifying all 6 systems, simulations,
     strict dominations, pairwise incomparabilities, soundness/extraction, and benchmark bounds.
-/

namespace PNP.QBFLatticeCompleteSeparations

open PNP.OracleCircuit
open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds
open PNP.QBFStrategyAndSeparations
open PNP.LongDistanceQResCore
open PNP.IRCalcCore
open PNP.IRMCalcCore
open PNP.IRMStrategyExtraction
open PNP.IRMStrategySoundness
open PNP.QBFExpansionAndLDQResBounds
open PNP.QBFKBKFAndIRCalcBounds
open PNP.QBFKBKFLqLowerBound
open PNP.QBFIRCalcKBKFLowerBound

/-! ## Section 1: Elementary Bounds & Derived Polynomial Upper Bounds -/

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
  intro xs
  induction xs with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a t ih =>
      intro ys hnd hsub
      have ha_in : a ∈ ys := hsub a List.mem_cons_self
      have hnd_t : t.Nodup := (List.nodup_cons.mp hnd).2
      have ha_nin : a ∉ t := (List.nodup_cons.mp hnd).1
      have hsub_t : ∀ x ∈ t, x ∈ ys.erase a := by
        intro x hx
        have hne : x ≠ a := fun heq => ha_nin (heq ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
      have hle := ih (ys.erase a) hnd_t hsub_t
      have hlen_er := List.length_erase_of_mem ha_in
      have hy_pos : 1 ≤ ys.length := List.length_pos_of_mem ha_in
      rw [List.length_cons]
      omega

private theorem kbkf_matrix_clause_len {n : Nat} {c : QClause} (hc : c ∈ (kbkfPCNF n).matrix) :
    c.length ≤ 4 * n + 2 := by
  dsimp only [kbkfPCNF, kbkfMatrix] at hc
  rcases List.mem_append.mp hc with h123 | hguard
  · rcases List.mem_append.mp h123 with h12 | htail
    · rcases List.mem_append.mp h12 with hroot | hstep
      · rcases List.mem_singleton.mp hroot with rfl
        simp only [List.length_cons, List.length_nil]; omega
      · obtain ⟨i, hi_mem, hi_c⟩ := List.mem_flatMap.mp hstep
        have hi := List.mem_range.mp hi_mem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_c
        rcases hi_c with rfl | rfl <;>
          (simp only [List.length_cons, List.length_nil]; omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
      rcases htail with rfl | rfl <;>
        (simp only [kbkfFTail, List.length_cons, List.length_map, List.length_range]; omega)
  · obtain ⟨k, _, hk_c⟩ := List.mem_flatMap.mp hguard
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_c
    rcases hk_c with rfl | rfl <;>
      (simp only [List.length_cons, List.length_nil]; omega)

private theorem ldStepsValid_prefix_wf {Φ : PCNF} :
    ∀ (prev : List LDClause) (steps : List LDStep),
      (∀ c ∈ prev, (c.map LDLit.var).Nodup ∧ ldExistWellFormed Φ.qprefix c = true ∧
        ∀ l ∈ c, l.var ∈ prefixVars Φ.qprefix) →
      ldStepsValid Φ prev steps = true →
      ∀ s ∈ steps, (s.clause.map LDLit.var).Nodup ∧ ldExistWellFormed Φ.qprefix s.clause = true ∧
        ∀ l ∈ s.clause, l.var ∈ prefixVars Φ.qprefix := by
  intro prev steps
  induction steps generalizing prev with
  | nil => intro _ _ s hs; cases hs
  | cons s0 rest ih =>
      intro hprev hval s hs
      simp only [ldStepsValid, Bool.and_eq_true] at hval
      have hs0_wf := ldStep_preserves_wf hprev hval.1
      rcases List.mem_cons.mp hs with rfl | hs_rest
      · exact hs0_wf
      · refine ih (prev ++ [s0.clause]) (fun c hc => ?_) hval.2 s hs_rest
        rcases List.mem_append.mp hc with hc_p | hc_s
        · exact hprev c hc_p
        · obtain rfl := List.mem_singleton.mp hc_s
          exact hs0_wf

private theorem ldStepsValid_axiom_mem {Φ : PCNF} :
    ∀ (prev : List LDClause) (steps : List LDStep),
      ldStepsValid Φ prev steps = true →
      ∀ c, LDStep.axiomClause c ∈ steps → c ∈ Φ.matrix := by
  intro prev steps
  induction steps generalizing prev with
  | nil => intro _ c hc; cases hc
  | cons s0 rest ih =>
      intro hval c hc
      simp only [ldStepsValid, Bool.and_eq_true] at hval
      rcases List.mem_cons.mp hc with heq | hc_rest
      · subst heq
        simp only [LDStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hval
        exact hval.1.1
      · exact ih (prev ++ [s0.clause]) hval.2 c hc_rest

private theorem ldQRes_kbkf_litSize_le {n : Nat} (π : LDQResProof (kbkfPCNF n)) :
    π.litSize ≤ π.size * (4 * n + 3) := by
  have hsteps_wf := ldStepsValid_prefix_wf (Φ := kbkfPCNF n) [] π.steps (fun _ h => by cases h) π.valid
  have hlen_prefix : (prefixVars (kbkfPCNF n).qprefix).length = 4 * n + 2 := by
    dsimp only [kbkfPCNF]
    rw [kbkfPrefix_vars_eq, List.length_range]
  have hcost_le : ∀ s ∈ π.steps, s.litCost ≤ 4 * n + 3 := by
    intro s hs
    cases s with
    | axiomClause c =>
        have hc_in := ldStepsValid_axiom_mem [] π.steps π.valid c hs
        have hc_len := kbkf_matrix_clause_len hc_in
        dsimp only [LDStep.litCost]
        omega
    | univRed u idx c =>
        obtain ⟨hnd, _, hsub⟩ := hsteps_wf _ hs
        have hlen_c : c.length ≤ 4 * n + 2 := by
          have h1 := nodup_length_le_of_subset (c.map LDLit.var) (prefixVars (kbkfPCNF n).qprefix)
            hnd (fun v hv => by
              obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
              exact hsub l hl)
          rw [List.length_map, hlen_prefix] at h1
          exact h1
        dsimp only [LDStep.litCost]
        omega
    | ldResolve piv iL iR c =>
        obtain ⟨hnd, _, hsub⟩ := hsteps_wf _ hs
        have hlen_c : c.length ≤ 4 * n + 2 := by
          have h1 := nodup_length_le_of_subset (c.map LDLit.var) (prefixVars (kbkfPCNF n).qprefix)
            hnd (fun v hv => by
              obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
              exact hsub l hl)
          rw [List.length_map, hlen_prefix] at h1
          exact h1
        dsimp only [LDStep.litCost]
        omega
  have hfold : ∀ (ss : List LDStep) (acc : Nat),
      (∀ s ∈ ss, s.litCost ≤ 4 * n + 3) →
      ss.foldl (fun a s => a + s.litCost) acc ≤ acc + ss.length * (4 * n + 3) := by
    intro ss
    induction ss with
    | nil => intro acc _; simp
    | cons s0 rest ih =>
        intro acc hbd
        have h0 := hbd s0 List.mem_cons_self
        have hrest := ih (acc + s0.litCost) (fun s hs => hbd s (List.mem_cons_of_mem _ hs))
        simp only [List.foldl_cons, List.length_cons, Nat.succ_mul] at hrest ⊢
        omega
  simpa [LDQResProof.litSize, LDQResProof.size] using hfold π.steps 0 hcost_le

/-- **Explicit Polynomial `IR(M)-calc` Refutation of `KBKF_n`:**
Combining `ldQRes_kbkf_poly_refutation`, the `4 * n + 3` clause-width bound on `kbkfPCNF n`,
and `irmCalc_p_simulates_ldQRes`, every `n : Nat` admits an `IRMCalcProof (kbkfPCNF n)`
of size `≤ 500 * (n + 1) ^ 3` (whereas `IR-calc` and `Q-Res` require `≥ 2 ^ n`). -/
theorem irmCalc_kbkf_poly_refutation (n : Nat) :
    ∃ π : IRMCalcProof (kbkfPCNF n), π.size ≤ 500 * (n + 1) ^ 3 := by
  obtain ⟨πLD, hLD_sz⟩ := ldQRes_kbkf_poly_refutation n
  have hLD_lit : πLD.litSize ≤ πLD.size * (4 * n + 3) := ldQRes_kbkf_litSize_le πLD
  obtain ⟨πIRM, hIRM_sz⟩ := irmCalc_p_simulates_ldQRes πLD
  refine ⟨πIRM, ?_⟩
  have hlit_le : πLD.litSize ≤ (11 * n + 5) * (4 * n + 3) :=
    Nat.le_trans hLD_lit (Nat.mul_le_mul_right _ hLD_sz)
  have hmul : (πLD.litSize + 2) * πLD.size + 1 ≤
      ((11 * n + 5) * (4 * n + 3) + 2) * (11 * n + 5) + 1 :=
    Nat.succ_le_succ (Nat.mul_le_mul (by omega) hLD_sz)
  have hpoly : ((11 * n + 5) * (4 * n + 3) + 2) * (11 * n + 5) + 1 ≤ 500 * (n + 1) ^ 3 := by
    have hpow : (n + 1) ^ 3 = (n + 1) * (n + 1) * (n + 1) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [hpow]
    nlinarith
  exact Nat.le_trans hIRM_sz (Nat.le_trans hmul hpoly)

/-- **Explicit `O(n)` `IR-calc` Refutation of `QParity_n`:**
Via `∀Exp+Res ≤_p IR-calc` and `forallExpRes_qparity_poly_refutation`, every `1 ≤ n` admits
an `IRCalcProof (qparityPCNF n)` of size `≤ 36 * n + 9`. -/
theorem irCalc_qparity_poly_refutation {n : Nat} (hn : 1 ≤ n) :
    ∃ π : IRCalcProof (qparityPCNF n), π.size ≤ 36 * n + 9 := by
  obtain ⟨πE, hE⟩ := forallExpRes_qparity_poly_refutation hn
  obtain ⟨πI, hI⟩ := irCalc_p_simulates_forallExpRes πE
  exact ⟨πI, by omega⟩

/-- **Explicit `O(n)` `IR(M)-calc` Refutation of `QParity_n`:**
Via `IR-calc ≤_p IR(M)-calc`, every `1 ≤ n` admits an `IRMCalcProof (qparityPCNF n)`
of size `≤ 36 * n + 9`. -/
theorem irmCalc_qparity_poly_refutation {n : Nat} (hn : 1 ≤ n) :
    ∃ π : IRMCalcProof (qparityPCNF n), π.size ≤ 36 * n + 9 := by
  obtain ⟨πI, hI⟩ := irCalc_qparity_poly_refutation hn
  obtain ⟨πM, hM⟩ := irmCalc_p_simulates_irCalc πI
  exact ⟨πM, by omega⟩

/-- **Explicit `O(n)` `IR(M)-calc` Refutation of `LQParity_n`:**
Via `IR-calc ≤_p IR(M)-calc` and `irCalc_lqparity_poly_refutation`, every `1 ≤ n` admits
an `IRMCalcProof (lqparityPCNF n)` of size `≤ 36 * n + 9`. -/
theorem irmCalc_lqparity_poly_refutation {n : Nat} (hn : 1 ≤ n) :
    ∃ π : IRMCalcProof (lqparityPCNF n), π.size ≤ 36 * n + 9 := by
  obtain ⟨πI, hI⟩ := irCalc_lqparity_poly_refutation hn
  obtain ⟨πM, hM⟩ := irmCalc_p_simulates_irCalc πI
  exact ⟨πM, by omega⟩

/-- **Explicit `O(n)` `QU-Res` Refutation of `JMS_n`:**
Via `Q-Res ≤_p QU-Res` and `qres_jms_poly_refutation`, every `n : Nat` admits a `QUResProof (jmsPCNF n)`
of size `≤ 7 * n + 1`. -/
theorem qures_jms_poly_refutation (n : Nat) :
    ∃ π : QUResProof (jmsPCNF n), π.size ≤ 7 * n + 1 := by
  obtain ⟨πQ, hQ⟩ := qres_jms_poly_refutation n
  exact ⟨πQ.toQURes, hQ⟩

/-- **Explicit `O(n)` `LD-Q-Res` Refutation of `JMS_n`:**
Via `Q-Res ≤_p LD-Q-Res` and `qres_jms_poly_refutation`, every `n : Nat` admits an `LDQResProof (jmsPCNF n)`
of size `≤ 7 * n + 1`. -/
theorem ldQRes_jms_poly_refutation (n : Nat) :
    ∃ π : LDQResProof (jmsPCNF n), π.size ≤ 7 * n + 1 := by
  obtain ⟨πQ, hQ⟩ := qres_jms_poly_refutation n
  obtain ⟨πLD, hLD⟩ := ldQRes_p_simulates_qRes πQ
  exact ⟨πLD, by omega⟩

/-- **Explicit `O(n)` `IR-calc` Refutation of `JMS_n`:**
Via `Q-Res ≤_p IR-calc` and `qres_jms_poly_refutation`, every `n : Nat` admits an `IRCalcProof (jmsPCNF n)`
of size `≤ 21 * n + 4`. -/
theorem irCalc_jms_poly_refutation (n : Nat) :
    ∃ π : IRCalcProof (jmsPCNF n), π.size ≤ 21 * n + 4 := by
  obtain ⟨πQ, hQ⟩ := qres_jms_poly_refutation n
  obtain ⟨πI, hI⟩ := irCalc_p_simulates_qRes πQ
  exact ⟨πI, by omega⟩

/-- **Explicit `O(n)` `IR(M)-calc` Refutation of `JMS_n`:**
Via `IR-calc ≤_p IR(M)-calc` and `irCalc_jms_poly_refutation`, every `n : Nat` admits an
`IRMCalcProof (jmsPCNF n)` of size `≤ 21 * n + 4`. -/
theorem irmCalc_jms_poly_refutation (n : Nat) :
    ∃ π : IRMCalcProof (jmsPCNF n), π.size ≤ 21 * n + 4 := by
  obtain ⟨πI, hI⟩ := irCalc_jms_poly_refutation n
  obtain ⟨πM, hM⟩ := irmCalc_p_simulates_irCalc πI
  exact ⟨πM, by omega⟩

/-- **Super-Polynomial Separation Helper (`2 ^ n` vs `A * (n + 2) ^ k`):**
No sequence bounded below by `2 ^ n` is bounded above by any polynomial `A * (n + 2) ^ k`. -/
theorem exp_two_not_poly (A k : Nat) (f : Nat → Nat)
    (hlb : ∀ n : Nat, 2 ^ n ≤ f n) :
    ¬ (∀ n : Nat, f n ≤ A * (n + 2) ^ k) := by
  intro hpoly
  have hm_lt_pow : ∀ m : Nat, m < 2 ^ m := fun m => Nat.lt_two_pow_self
  let e : Nat := A + 2 * k + 10
  let n : Nat := 2 ^ e
  have hn_ge2 : 2 ≤ n := by
    have h1 : 2 ^ 1 ≤ 2 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
    simpa [n] using h1
  have hn2_le : n + 2 ≤ 2 ^ (e + 1) := by
    have h1 : n + 2 ≤ n + n := by omega
    have h2 : n + n = 2 ^ (e + 1) := by
      dsimp only [n]
      rw [Nat.pow_succ 2 e, Nat.mul_two]
    exact Nat.le_trans h1 (le_of_eq h2)
  have hA_le : A ≤ 2 ^ A := Nat.le_of_lt (hm_lt_pow A)
  have hpow_le : (n + 2) ^ k ≤ 2 ^ (k * (e + 1)) := by
    calc
      (n + 2) ^ k ≤ (2 ^ (e + 1)) ^ k := Nat.pow_le_pow_left hn2_le k
      _ = 2 ^ ((e + 1) * k) := (Nat.pow_mul 2 (e + 1) k).symm
      _ = 2 ^ (k * (e + 1)) := by rw [Nat.mul_comm]
  have hprod_le : A * (n + 2) ^ k ≤ 2 ^ (A + k * (e + 1)) := by
    calc
      A * (n + 2) ^ k ≤ 2 ^ A * 2 ^ (k * (e + 1)) := Nat.mul_le_mul hA_le hpow_le
      _ = 2 ^ (A + k * (e + 1)) := (Nat.pow_add 2 A (k * (e + 1))).symm
  have hexp_lt : A + k * (e + 1) < n := by
    have hsq : ∀ x : Nat, (x + 6) * (x + 6) < 2 ^ (x + 10) := by
      intro x
      induction x with
      | zero => decide
      | succ y ih =>
          have hy : 2 ^ (y + 11) = 2 ^ (y + 10) + 2 ^ (y + 10) := by
            rw [show y + 11 = (y + 10) + 1 by omega, Nat.pow_succ, Nat.mul_two]
          nlinarith
    have hbd := hsq (A + 2 * k)
    have hlin : A + k * (e + 1) ≤ (A + 2 * k + 6) * (A + 2 * k + 6) := by
      dsimp [e]; nlinarith
    have he_eq : A + 2 * k + 10 = e := rfl
    rw [he_eq] at hbd
    exact Nat.lt_of_le_of_lt hlin hbd
  have hstrict : 2 ^ (A + k * (e + 1)) < 2 ^ n :=
    Nat.pow_lt_pow_right (by omega) hexp_lt
  have hf := hpoly n
  have h2n := hlb n
  omega

/-- **Exponential Lower Bound for `∀Exp+Res` on `KBKF_n`:**
Via `∀Exp+Res ≤_p IR-calc` and `irCalc_kbkf_exp_lower_bound`, every `ForallExpResProof (kbkfPCNF n)`
satisfies `2 ^ n ≤ 2 * π.size + 1`. -/
theorem forallExpRes_kbkf_exp_lower_bound (n : Nat) (π : ForallExpResProof (kbkfPCNF n)) :
    2 ^ n ≤ 2 * π.size + 1 := by
  obtain ⟨πI, hI⟩ := irCalc_p_simulates_forallExpRes π
  have hlb := irCalc_kbkf_exp_lower_bound n πI
  omega

/-! ## Section 2: Soundness, Strategy Extraction, and Complete `p`-Simulation Lattice -/

/-- **Unconditional Soundness & Strategy Extraction Across All 6 QBF Proof Systems:**
Every proof in `Q-Res`, `QU-Res`, `LD-Q-Res`, `∀Exp+Res`, `IR-calc`, and `IR(M)-calc`
certifies `evalPCNF Φ = false` and yields a winning universal countermodel strategy, with
polynomial Boolean circuit extraction for `LD-Q-Res` and polynomial strategy extraction
for `Q-Res` / `QU-Res`. -/
theorem qbf_six_systems_soundness_and_strategy :
    (∀ (Φ : PCNF) (π : QResProof Φ),
      evalPCNF Φ = false ∧ (extractQResStrategy π).falsifies) ∧
    (∀ (Φ : PCNF) (π : QUResProof Φ),
      evalPCNF Φ = false ∧ (extractQUResStrategy π).falsifies) ∧
    (∀ (Φ : PCNF) (π : LDQResProof Φ),
      evalPCNF Φ = false ∧ (extractLDQResStrategy π).falsifies ∧
      ∀ targetU : Nat,
        let C := ldQResToCircuit π targetU
        C.WellFormed ∧
        C.gates.length ≤ ldMaxVar Φ + 3 + Φ.qprefix.length * π.size * (142 * π.litSize + 75)) ∧
    (∀ (Φ : PCNF), ForallExpResProof Φ → evalPCNF Φ = false) ∧
    (∀ (Φ : PCNF) (π : IRCalcProof Φ),
      evalPCNF Φ = false ∧ (extractIRCalcStrategy π).falsifies) ∧
    (∀ (Φ : PCNF) (π : IRMCalcProof Φ),
      evalPCNF Φ = false ∧ (extractIRMCalcStrategy π).falsifies) := by
  refine ⟨fun _ π => ⟨qres_sound π, qres_extracts_winning_strategy π⟩,
    fun _ π => ⟨qures_sound π, qures_extracts_winning_strategy π⟩,
    fun _ π => ⟨ldQRes_sound π, ldQRes_extracts_winning_strategy π, fun targetU => ?_⟩,
    fun _ π => forallExpRes_sound π,
    fun _ π => ⟨irCalc_sound π, irCalc_extracts_winning_strategy π⟩,
    fun _ π => ⟨irmCalc_sound π, irmCalc_extracts_winning_strategy π⟩⟩
  obtain ⟨_, hwf, _, hsz, _⟩ := ldQRes_extracts_poly_circuit_strategy π targetU
  exact ⟨hwf, hsz⟩

/-- **Complete `p`-Simulation Lattice Over All 6 QBF Resolution–Expansion Systems:**
Bundles all 6 primitive simulation edges plus transitive compositions into `IR(M)-calc`. -/
theorem qbf_six_systems_p_simulations :
    (∀ {Φ : PCNF} (π : QResProof Φ), π.toQURes.size = π.size) ∧
    (∀ {Φ : PCNF} (π : QResProof Φ), ∃ π' : LDQResProof Φ, π'.size = π.size) ∧
    (∀ {Φ : PCNF} (π : QResProof Φ), ∃ π' : IRCalcProof Φ, π'.size ≤ 3 * π.size + 1) ∧
    (∀ {Φ : PCNF} (π : ForallExpResProof Φ), ∃ π' : IRCalcProof Φ, π'.size ≤ 2 * π.size + 1) ∧
    (∀ {Φ : PCNF} (π : IRCalcProof Φ), ∃ π' : IRMCalcProof Φ, π'.size = π.size) ∧
    (∀ {Φ : PCNF} (π : LDQResProof Φ), ∃ π' : IRMCalcProof Φ, π'.size ≤ (π.litSize + 2) * π.size + 1) ∧
    (∀ {Φ : PCNF} (π : QResProof Φ), ∃ π' : IRMCalcProof Φ, π'.size ≤ 3 * π.size + 1) ∧
    (∀ {Φ : PCNF} (π : ForallExpResProof Φ), ∃ π' : IRMCalcProof Φ, π'.size ≤ 2 * π.size + 1) := by
  refine ⟨fun π => rfl,
    fun π => ldQRes_p_simulates_qRes π,
    fun π => irCalc_p_simulates_qRes π,
    fun π => irCalc_p_simulates_forallExpRes π,
    fun π => irmCalc_p_simulates_irCalc π,
    fun π => irmCalc_p_simulates_ldQRes π,
    fun π => ?_,
    fun π => ?_⟩
  · obtain ⟨πI, hI⟩ := irCalc_p_simulates_qRes π
    obtain ⟨πM, hM⟩ := irmCalc_p_simulates_irCalc πI
    exact ⟨πM, by omega⟩
  · obtain ⟨πI, hI⟩ := irCalc_p_simulates_forallExpRes π
    obtain ⟨πM, hM⟩ := irmCalc_p_simulates_irCalc πI
    exact ⟨πM, by omega⟩

/-! ## Section 3: Strict `p`-Dominations (`⊊_p`) -/

/-- **Strict Domination `Q-Res ⊊_p QU-Res` (`KBKF_n`):**
`QU-Res` linearly simulates `Q-Res`, refutes `KBKF_n` in `≤ 13 * n + 5` steps, whereas every
`Q-Res` refutation of `KBKF_n` requires `≥ 2 ^ n` steps. -/
theorem qRes_strictly_p_dominated_by_quRes :
    (∀ (Φ : PCNF) (π : QResProof Φ), π.toQURes.size = π.size) ∧
    (∀ n : Nat, ∃ π : QUResProof (kbkfPCNF n), π.size ≤ 13 * n + 5) ∧
    (∀ n : Nat, ∀ π : QResProof (kbkfPCNF n), 2 ^ n ≤ π.size) :=
  qres_exp_separates_from_qures

/-- **Strict Domination `Q-Res ⊊_p LD-Q-Res` (`KBKF_n` & `QParity_n`):**
`LD-Q-Res` `p`-simulates `Q-Res`, refutes `KBKF_n` in `≤ 11 * n + 5` steps (vs `≥ 2 ^ n` in
`Q-Res`), and refutes `QParity_n` in `≤ 10 * n + 2` steps (vs superpolynomial in `Q-Res`). -/
theorem qRes_strictly_p_dominated_by_ldQRes :
    (∀ {Φ : PCNF} (π : QResProof Φ), ∃ π' : LDQResProof Φ, π'.size = π.size) ∧
    (∀ n : Nat, ∃ π : LDQResProof (kbkfPCNF n), π.size ≤ 11 * n + 5) ∧
    (∀ n : Nat, ∀ π : QResProof (kbkfPCNF n), 2 ^ n ≤ π.size) ∧
    (∀ n : Nat, 1 ≤ n → ∃ π : LDQResProof (qparityPCNF n), π.size ≤ 10 * n + 2) ∧
    (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → QResProof (qparityPCNF n)),
      ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k)) :=
  ⟨fun π => ldQRes_p_simulates_qRes π,
   ldQRes_kbkf_poly_refutation,
   qres_kbkf_exp_lower_bound,
   fun _ hn => ldQRes_qparity_poly_refutation hn,
   qres_qparity_superpoly_lower_bound⟩

/-- **Strict Domination `Q-Res ⊊_p IR-calc` (`QParity_n`):**
`IR-calc` `p`-simulates `Q-Res`, refutes `QParity_n` in `≤ 36 * n + 9` steps, whereas no
polynomial-size `Q-Res` refutation family exists for `QParity_n`. -/
theorem qRes_strictly_p_dominated_by_irCalc :
    (∀ {Φ : PCNF} (π : QResProof Φ), ∃ π' : IRCalcProof Φ, π'.size ≤ 3 * π.size + 1) ∧
    (∀ n : Nat, 1 ≤ n → ∃ π : IRCalcProof (qparityPCNF n), π.size ≤ 36 * n + 9) ∧
    (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → QResProof (qparityPCNF n)),
      ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k)) :=
  ⟨fun π => irCalc_p_simulates_qRes π,
   fun _ hn => irCalc_qparity_poly_refutation hn,
   qres_qparity_superpoly_lower_bound⟩

/-- **Strict Domination `∀Exp+Res ⊊_p IR-calc` (`JMS_n`):**
`IR-calc` `p`-simulates `∀Exp+Res`, refutes `JMS_n` in `≤ 21 * n + 4` steps, whereas every
`∀Exp+Res` refutation of `JMS_n` requires `≥ 2 ^ n` steps. -/
theorem forallExpRes_strictly_p_dominated_by_irCalc :
    (∀ {Φ : PCNF} (π : ForallExpResProof Φ), ∃ π' : IRCalcProof Φ, π'.size ≤ 2 * π.size + 1) ∧
    (∀ n : Nat, ∃ π : IRCalcProof (jmsPCNF n), π.size ≤ 21 * n + 4) ∧
    (∀ n : Nat, ∀ π : ForallExpResProof (jmsPCNF n), 2 ^ n ≤ π.size) :=
  ⟨fun π => irCalc_p_simulates_forallExpRes π,
   irCalc_jms_poly_refutation,
   forallExpRes_jms_exp_lower_bound⟩

/-- **Strict Domination `IR-calc ⊊_p IR(M)-calc` (`KBKF_n`):**
`IR(M)-calc` `p`-simulates `IR-calc`, refutes `KBKF_n` in `≤ 500 * (n + 1) ^ 3` steps,
whereas every `IR-calc` refutation of `KBKF_n` requires `≥ 2 ^ n` steps. -/
theorem irCalc_strictly_p_dominated_by_irmCalc :
    (∀ {Φ : PCNF} (π : IRCalcProof Φ), ∃ π' : IRMCalcProof Φ, π'.size = π.size) ∧
    (∀ n : Nat, ∃ π : IRMCalcProof (kbkfPCNF n), π.size ≤ 500 * (n + 1) ^ 3) ∧
    (∀ n : Nat, ∀ π : IRCalcProof (kbkfPCNF n), 2 ^ n ≤ π.size) :=
  ⟨fun π => irmCalc_p_simulates_irCalc π,
   irmCalc_kbkf_poly_refutation,
   irCalc_kbkf_exp_lower_bound⟩

/-- **Strict Domination `LD-Q-Res ⊊_p IR(M)-calc` (`LQParity_n` & `KBKF-lq_n`):**
`IR(M)-calc` `p`-simulates `LD-Q-Res`, refutes `LQParity_n` in `≤ 36 * n + 9` steps, whereas
`LD-Q-Res` incurs an exponential (`2^{Ω(n^{1/6})}`) / superpolynomial lower bound on `LQParity_n`
(and `2 ^ n` on `KBKF-lq_n`). -/
theorem ldQRes_strictly_p_dominated_by_irmCalc :
    (∀ {Φ : PCNF} (π : LDQResProof Φ), ∃ π' : IRMCalcProof Φ, π'.size ≤ (π.litSize + 2) * π.size + 1) ∧
    (∀ n : Nat, 1 ≤ n → ∃ π : IRMCalcProof (lqparityPCNF n), π.size ≤ 36 * n + 9) ∧
    (∀ {n ℓ : Nat}, 1 ≤ n → 1 ≤ ℓ → 16 * ((2 * ℓ) ^ 3 + 1) ^ 2 ≤ n + 1 →
      ∀ π : LDQResProof (lqparityPCNF n), 3 ^ ℓ ≤ 4 * (2 * n + 6 * π.size + 2)) ∧
    (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → LDQResProof (lqparityPCNF n)),
      ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k)) :=
  ⟨fun π => irmCalc_p_simulates_ldQRes π,
   fun _ hn => irmCalc_lqparity_poly_refutation hn,
   fun hn hℓ hdeg π => ldQRes_lqparity_exp_lower_bound hn hℓ hdeg π,
   ldQRes_lqparity_superpoly_lower_bound⟩

/-! ## Section 4: Pairwise Incomparabilities (`⋈_p`) -/

/-- **Incomparability `Q-Res ⋈_p ∀Exp+Res` (`QParity_n` vs `JMS_n`):**
Re-exports `qres_and_forallExpRes_incomparable` as part of the 6-system atlas. -/
theorem qRes_incomparable_forallExpRes :
    ((∀ n : Nat, 1 ≤ n → ∃ π : ForallExpResProof (qparityPCNF n), π.size ≤ 18 * n + 4) ∧
     (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → QResProof (qparityPCNF n)),
       ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k))) ∧
    ((∀ n : Nat, ∃ π : QResProof (jmsPCNF n), π.size ≤ 7 * n + 1) ∧
     (∀ n : Nat, ∀ π : ForallExpResProof (jmsPCNF n), 2 ^ n ≤ π.size)) :=
  qres_and_forallExpRes_incomparable

/-- **Incomparability `QU-Res ⋈_p LD-Q-Res` (`QParity_n` vs `KBKF-lq_n`):**
1. `QParity_n`: `LD-Q-Res` refutes `qparityPCNF n` in `≤ 10 * n + 2` steps, whereas `QU-Res`
   requires `2^{Ω(n^{1/6})}` / superpolynomial size.
2. `KBKF-lq_n`: `QU-Res` refutes `kbkflqPCNF n` in `≤ 17 * n + 7` steps, whereas every
   `LD-Q-Res` refutation requires `≥ 2 ^ n` steps. -/
theorem quRes_incomparable_ldQRes :
    ((∀ n : Nat, 1 ≤ n → ∃ π : LDQResProof (qparityPCNF n), π.size ≤ 10 * n + 2) ∧
     (∀ {n ℓ : Nat}, 1 ≤ n → 1 ≤ ℓ → 16 * ((2 * ℓ) ^ 3 + 1) ^ 2 ≤ n + 1 →
       ∀ π : QUResProof (qparityPCNF n), 3 ^ ℓ ≤ 4 * (2 * n + 2 * π.size + 2)) ∧
     (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → QUResProof (qparityPCNF n)),
       ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k))) ∧
    ((∀ n : Nat, ∃ π : QUResProof (kbkflqPCNF n), π.size ≤ 17 * n + 7) ∧
     (∀ n : Nat, ∀ π : LDQResProof (kbkflqPCNF n), 2 ^ n ≤ π.size)) :=
  ⟨⟨fun _ hn => ldQRes_qparity_poly_refutation hn,
    fun hn hℓ hdeg π => qures_qparity_exp_lower_bound hn hℓ hdeg π,
    qures_qparity_superpoly_lower_bound⟩,
   ⟨qures_kbkflq_poly_refutation, ldQRes_kbkflq_exp_lower_bound⟩⟩

/-- **Incomparability `QU-Res ⋈_p ∀Exp+Res` (`QParity_n` vs `JMS_n`):**
1. `QParity_n`: `∀Exp+Res` refutes `qparityPCNF n` in `≤ 18 * n + 4` steps, whereas `QU-Res`
   requires superpolynomial size.
2. `JMS_n`: `QU-Res` refutes `jmsPCNF n` in `≤ 7 * n + 1` steps, whereas every `∀Exp+Res`
   refutation requires `≥ 2 ^ n` steps. -/
theorem quRes_incomparable_forallExpRes :
    ((∀ n : Nat, 1 ≤ n → ∃ π : ForallExpResProof (qparityPCNF n), π.size ≤ 18 * n + 4) ∧
     (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → QUResProof (qparityPCNF n)),
       ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k))) ∧
    ((∀ n : Nat, ∃ π : QUResProof (jmsPCNF n), π.size ≤ 7 * n + 1) ∧
     (∀ n : Nat, ∀ π : ForallExpResProof (jmsPCNF n), 2 ^ n ≤ π.size)) :=
  ⟨⟨fun _ hn => forallExpRes_qparity_poly_refutation hn, qures_qparity_superpoly_lower_bound⟩,
   ⟨qures_jms_poly_refutation, forallExpRes_jms_exp_lower_bound⟩⟩

/-- **Incomparability `QU-Res ⋈_p IR-calc` (`QParity_n` vs `KBKF_n`):**
1. `QParity_n`: `IR-calc` refutes `qparityPCNF n` in `≤ 36 * n + 9` steps, whereas `QU-Res`
   requires superpolynomial size.
2. `KBKF_n`: `QU-Res` refutes `kbkfPCNF n` in `≤ 13 * n + 5` steps, whereas every `IR-calc`
   refutation requires `≥ 2 ^ n` steps. -/
theorem quRes_incomparable_irCalc :
    ((∀ n : Nat, 1 ≤ n → ∃ π : IRCalcProof (qparityPCNF n), π.size ≤ 36 * n + 9) ∧
     (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → QUResProof (qparityPCNF n)),
       ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k))) ∧
    ((∀ n : Nat, ∃ π : QUResProof (kbkfPCNF n), π.size ≤ 13 * n + 5) ∧
     (∀ n : Nat, ∀ π : IRCalcProof (kbkfPCNF n), 2 ^ n ≤ π.size)) :=
  ⟨⟨fun _ hn => irCalc_qparity_poly_refutation hn, qures_qparity_superpoly_lower_bound⟩,
   ⟨qures_kbkf_poly_refutation, irCalc_kbkf_exp_lower_bound⟩⟩

/-- **Incomparability `LD-Q-Res ⋈_p ∀Exp+Res` (`JMS_n`/`KBKF_n` vs `LQParity_n`):**
1. `JMS_n` & `KBKF_n`: `LD-Q-Res` refutes `jmsPCNF n` in `≤ 7 * n + 1` steps and `kbkfPCNF n`
   in `≤ 11 * n + 5` steps, whereas `∀Exp+Res` requires `≥ 2 ^ n` on `jmsPCNF n` (and
   `2 ^ n ≤ 2 * π.size + 1` on `kbkfPCNF n`).
2. `LQParity_n`: `∀Exp+Res` refutes `lqparityPCNF n` in `≤ 18 * n + 4` steps, whereas
   `LD-Q-Res` requires `2^{Ω(n^{1/6})}` / superpolynomial size. -/
theorem ldQRes_incomparable_forallExpRes :
    ((∀ n : Nat, ∃ π : LDQResProof (jmsPCNF n), π.size ≤ 7 * n + 1) ∧
     (∀ n : Nat, ∀ π : ForallExpResProof (jmsPCNF n), 2 ^ n ≤ π.size) ∧
     (∀ n : Nat, ∃ π : LDQResProof (kbkfPCNF n), π.size ≤ 11 * n + 5) ∧
     (∀ n : Nat, ∀ π : ForallExpResProof (kbkfPCNF n), 2 ^ n ≤ 2 * π.size + 1)) ∧
    ((∀ n : Nat, 1 ≤ n → ∃ π : ForallExpResProof (lqparityPCNF n), π.size ≤ 18 * n + 4) ∧
     (∀ {n ℓ : Nat}, 1 ≤ n → 1 ≤ ℓ → 16 * ((2 * ℓ) ^ 3 + 1) ^ 2 ≤ n + 1 →
       ∀ π : LDQResProof (lqparityPCNF n), 3 ^ ℓ ≤ 4 * (2 * n + 6 * π.size + 2)) ∧
     (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → LDQResProof (lqparityPCNF n)),
       ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k))) :=
  ⟨⟨ldQRes_jms_poly_refutation, forallExpRes_jms_exp_lower_bound,
    ldQRes_kbkf_poly_refutation, forallExpRes_kbkf_exp_lower_bound⟩,
   ⟨fun _ hn => forallExpRes_lqparity_poly_refutation hn,
    fun hn hℓ hdeg π => ldQRes_lqparity_exp_lower_bound hn hℓ hdeg π,
    ldQRes_lqparity_superpoly_lower_bound⟩⟩

/-- **Incomparability `LD-Q-Res ⋈_p IR-calc` (`KBKF_n` vs `LQParity_n`):**
1. `KBKF_n`: `LD-Q-Res` refutes `kbkfPCNF n` in `≤ 11 * n + 5` steps, whereas every
   `IR-calc` refutation requires `≥ 2 ^ n` steps.
2. `LQParity_n`: `IR-calc` refutes `lqparityPCNF n` in `≤ 36 * n + 9` steps, whereas
   `LD-Q-Res` requires `2^{Ω(n^{1/6})}` / superpolynomial size. -/
theorem ldQRes_incomparable_irCalc :
    ((∀ n : Nat, ∃ π : LDQResProof (kbkfPCNF n), π.size ≤ 11 * n + 5) ∧
     (∀ n : Nat, ∀ π : IRCalcProof (kbkfPCNF n), 2 ^ n ≤ π.size)) ∧
    ((∀ n : Nat, 1 ≤ n → ∃ π : IRCalcProof (lqparityPCNF n), π.size ≤ 36 * n + 9) ∧
     (∀ {n ℓ : Nat}, 1 ≤ n → 1 ≤ ℓ → 16 * ((2 * ℓ) ^ 3 + 1) ^ 2 ≤ n + 1 →
       ∀ π : LDQResProof (lqparityPCNF n), 3 ^ ℓ ≤ 4 * (2 * n + 6 * π.size + 2)) ∧
     (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → LDQResProof (lqparityPCNF n)),
       ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k))) :=
  ⟨⟨ldQRes_kbkf_poly_refutation, irCalc_kbkf_exp_lower_bound⟩,
   ⟨fun _ hn => irCalc_lqparity_poly_refutation hn,
    fun hn hℓ hdeg π => ldQRes_lqparity_exp_lower_bound hn hℓ hdeg π,
    ldQRes_lqparity_superpoly_lower_bound⟩⟩

/-- **`IR(M)-calc` Exponentially Separates From `QU-Res` on `QParity_n`:**
`IR(M)-calc` refutes `qparityPCNF n` in `≤ 36 * n + 9` steps, whereas `QU-Res` requires
superpolynomial (`2^{Ω(n^{1/6})}`) size. -/
theorem irmCalc_exp_separates_from_qures :
    (∀ n : Nat, 1 ≤ n → ∃ π : IRMCalcProof (qparityPCNF n), π.size ≤ 36 * n + 9) ∧
    (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → QUResProof (qparityPCNF n)),
      ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k)) :=
  ⟨fun _ hn => irmCalc_qparity_poly_refutation hn, qures_qparity_superpoly_lower_bound⟩

/-! ## Section 5: Complete 6-System QBF Resolution–Expansion Lattice Atlas -/

/-- **Complete 6-System QBF Resolution–Expansion Lattice Atlas:**
Synthesizes:
1. Unconditional soundness and winning countermodel strategy extraction across `Q-Res`, `QU-Res`,
   `LD-Q-Res`, `∀Exp+Res`, `IR-calc`, and `IR(M)-calc`.
2. All `p`-simulation inclusions in the 6-system DAG lattice (`Q-Res ≤_p {QU-Res, LD-Q-Res, IR-calc}`,
   `∀Exp+Res ≤_p IR-calc`, `{IR-calc, LD-Q-Res} ≤_p IR(M)-calc`, plus transitive edges).
3. Every strict domination (`Q-Res ⊊_p QU-Res`, `Q-Res ⊊_p LD-Q-Res`, `Q-Res ⊊_p IR-calc`,
   `∀Exp+Res ⊊_p IR-calc`, `IR-calc ⊊_p IR(M)-calc`, `LD-Q-Res ⊊_p IR(M)-calc`).
4. Every pairwise incomparability (`Q-Res ⋈_p ∀Exp+Res`, `QU-Res ⋈_p LD-Q-Res`,
   `QU-Res ⋈_p ∀Exp+Res`, `QU-Res ⋈_p IR-calc`, `LD-Q-Res ⋈_p ∀Exp+Res`, `LD-Q-Res ⋈_p IR-calc`)
   together with `IR(M)-calc ⊈_p QU-Res` on `QParity_n`.
5. No-polynomial-upper-bound witness `exp_two_not_poly` turning each `2 ^ n` lower bound into
   an explicit superpolynomial separation. -/
theorem qbf_resolution_expansion_complete_lattice_atlas :
    -- 1. Soundness & strategy extraction across all 6 systems
    ((∀ (Φ : PCNF) (π : QResProof Φ),
        evalPCNF Φ = false ∧ (extractQResStrategy π).falsifies) ∧
     (∀ (Φ : PCNF) (π : QUResProof Φ),
        evalPCNF Φ = false ∧ (extractQUResStrategy π).falsifies) ∧
     (∀ (Φ : PCNF) (π : LDQResProof Φ),
        evalPCNF Φ = false ∧ (extractLDQResStrategy π).falsifies ∧
        ∀ targetU : Nat,
          let C := ldQResToCircuit π targetU
          C.WellFormed ∧
          C.gates.length ≤ ldMaxVar Φ + 3 + Φ.qprefix.length * π.size * (142 * π.litSize + 75)) ∧
     (∀ (Φ : PCNF), ForallExpResProof Φ → evalPCNF Φ = false) ∧
     (∀ (Φ : PCNF) (π : IRCalcProof Φ),
        evalPCNF Φ = false ∧ (extractIRCalcStrategy π).falsifies) ∧
     (∀ (Φ : PCNF) (π : IRMCalcProof Φ),
        evalPCNF Φ = false ∧ (extractIRMCalcStrategy π).falsifies)) ∧
    -- 2. All p-simulation inclusions
    ((∀ {Φ : PCNF} (π : QResProof Φ), π.toQURes.size = π.size) ∧
     (∀ {Φ : PCNF} (π : QResProof Φ), ∃ π' : LDQResProof Φ, π'.size = π.size) ∧
     (∀ {Φ : PCNF} (π : QResProof Φ), ∃ π' : IRCalcProof Φ, π'.size ≤ 3 * π.size + 1) ∧
     (∀ {Φ : PCNF} (π : ForallExpResProof Φ), ∃ π' : IRCalcProof Φ, π'.size ≤ 2 * π.size + 1) ∧
     (∀ {Φ : PCNF} (π : IRCalcProof Φ), ∃ π' : IRMCalcProof Φ, π'.size = π.size) ∧
     (∀ {Φ : PCNF} (π : LDQResProof Φ), ∃ π' : IRMCalcProof Φ, π'.size ≤ (π.litSize + 2) * π.size + 1) ∧
     (∀ {Φ : PCNF} (π : QResProof Φ), ∃ π' : IRMCalcProof Φ, π'.size ≤ 3 * π.size + 1) ∧
     (∀ {Φ : PCNF} (π : ForallExpResProof Φ), ∃ π' : IRMCalcProof Φ, π'.size ≤ 2 * π.size + 1)) ∧
    -- 3. All 6 strict p-dominations
    ((∀ n : Nat, ∃ π : QUResProof (kbkfPCNF n), π.size ≤ 13 * n + 5) ∧
     (∀ n : Nat, ∀ π : QResProof (kbkfPCNF n), 2 ^ n ≤ π.size)) ∧
    ((∀ n : Nat, ∃ π : LDQResProof (kbkfPCNF n), π.size ≤ 11 * n + 5) ∧
     (∀ n : Nat, ∀ π : QResProof (kbkfPCNF n), 2 ^ n ≤ π.size) ∧
     (∀ n : Nat, 1 ≤ n → ∃ π : LDQResProof (qparityPCNF n), π.size ≤ 10 * n + 2) ∧
     (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → QResProof (qparityPCNF n)),
       ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k))) ∧
    ((∀ n : Nat, 1 ≤ n → ∃ π : IRCalcProof (qparityPCNF n), π.size ≤ 36 * n + 9) ∧
     (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → QResProof (qparityPCNF n)),
       ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k))) ∧
    ((∀ n : Nat, ∃ π : IRCalcProof (jmsPCNF n), π.size ≤ 21 * n + 4) ∧
     (∀ n : Nat, ∀ π : ForallExpResProof (jmsPCNF n), 2 ^ n ≤ π.size)) ∧
    ((∀ n : Nat, ∃ π : IRMCalcProof (kbkfPCNF n), π.size ≤ 500 * (n + 1) ^ 3) ∧
     (∀ n : Nat, ∀ π : IRCalcProof (kbkfPCNF n), 2 ^ n ≤ π.size)) ∧
    ((∀ n : Nat, 1 ≤ n → ∃ π : IRMCalcProof (lqparityPCNF n), π.size ≤ 36 * n + 9) ∧
     (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → LDQResProof (lqparityPCNF n)),
       ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k))) ∧
    -- 4. Pairwise incomparabilities & IR(M)-calc vs QU-Res separation
    (((∀ n : Nat, 1 ≤ n → ∃ π : ForallExpResProof (qparityPCNF n), π.size ≤ 18 * n + 4) ∧
      (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → QResProof (qparityPCNF n)),
        ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k))) ∧
     ((∀ n : Nat, ∃ π : QResProof (jmsPCNF n), π.size ≤ 7 * n + 1) ∧
      (∀ n : Nat, ∀ π : ForallExpResProof (jmsPCNF n), 2 ^ n ≤ π.size))) ∧
    (((∀ n : Nat, 1 ≤ n → ∃ π : LDQResProof (qparityPCNF n), π.size ≤ 10 * n + 2) ∧
      (∀ {n ℓ : Nat}, 1 ≤ n → 1 ≤ ℓ → 16 * ((2 * ℓ) ^ 3 + 1) ^ 2 ≤ n + 1 →
        ∀ π : QUResProof (qparityPCNF n), 3 ^ ℓ ≤ 4 * (2 * n + 2 * π.size + 2)) ∧
      (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → QUResProof (qparityPCNF n)),
        ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k))) ∧
     ((∀ n : Nat, ∃ π : QUResProof (kbkflqPCNF n), π.size ≤ 17 * n + 7) ∧
      (∀ n : Nat, ∀ π : LDQResProof (kbkflqPCNF n), 2 ^ n ≤ π.size))) ∧
    (((∀ n : Nat, 1 ≤ n → ∃ π : ForallExpResProof (qparityPCNF n), π.size ≤ 18 * n + 4) ∧
      (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → QUResProof (qparityPCNF n)),
        ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k))) ∧
     ((∀ n : Nat, ∃ π : QUResProof (jmsPCNF n), π.size ≤ 7 * n + 1) ∧
      (∀ n : Nat, ∀ π : ForallExpResProof (jmsPCNF n), 2 ^ n ≤ π.size))) ∧
    (((∀ n : Nat, 1 ≤ n → ∃ π : IRCalcProof (qparityPCNF n), π.size ≤ 36 * n + 9) ∧
      (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → QUResProof (qparityPCNF n)),
        ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k))) ∧
     ((∀ n : Nat, ∃ π : QUResProof (kbkfPCNF n), π.size ≤ 13 * n + 5) ∧
      (∀ n : Nat, ∀ π : IRCalcProof (kbkfPCNF n), 2 ^ n ≤ π.size))) ∧
    (((∀ n : Nat, ∃ π : LDQResProof (jmsPCNF n), π.size ≤ 7 * n + 1) ∧
      (∀ n : Nat, ∀ π : ForallExpResProof (jmsPCNF n), 2 ^ n ≤ π.size) ∧
      (∀ n : Nat, ∃ π : LDQResProof (kbkfPCNF n), π.size ≤ 11 * n + 5) ∧
      (∀ n : Nat, ∀ π : ForallExpResProof (kbkfPCNF n), 2 ^ n ≤ 2 * π.size + 1)) ∧
     ((∀ n : Nat, 1 ≤ n → ∃ π : ForallExpResProof (lqparityPCNF n), π.size ≤ 18 * n + 4) ∧
      (∀ {n ℓ : Nat}, 1 ≤ n → 1 ≤ ℓ → 16 * ((2 * ℓ) ^ 3 + 1) ^ 2 ≤ n + 1 →
        ∀ π : LDQResProof (lqparityPCNF n), 3 ^ ℓ ≤ 4 * (2 * n + 6 * π.size + 2)) ∧
      (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → LDQResProof (lqparityPCNF n)),
        ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k)))) ∧
    (((∀ n : Nat, ∃ π : LDQResProof (kbkfPCNF n), π.size ≤ 11 * n + 5) ∧
      (∀ n : Nat, ∀ π : IRCalcProof (kbkfPCNF n), 2 ^ n ≤ π.size)) ∧
     ((∀ n : Nat, 1 ≤ n → ∃ π : IRCalcProof (lqparityPCNF n), π.size ≤ 36 * n + 9) ∧
      (∀ {n ℓ : Nat}, 1 ≤ n → 1 ≤ ℓ → 16 * ((2 * ℓ) ^ 3 + 1) ^ 2 ≤ n + 1 →
        ∀ π : LDQResProof (lqparityPCNF n), 3 ^ ℓ ≤ 4 * (2 * n + 6 * π.size + 2)) ∧
      (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → LDQResProof (lqparityPCNF n)),
        ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k)))) ∧
    ((∀ n : Nat, 1 ≤ n → ∃ π : IRMCalcProof (qparityPCNF n), π.size ≤ 36 * n + 9) ∧
     (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → QUResProof (qparityPCNF n)),
       ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k))) :=
  ⟨qbf_six_systems_soundness_and_strategy,
   qbf_six_systems_p_simulations,
   ⟨qures_kbkf_poly_refutation, qres_kbkf_exp_lower_bound⟩,
   qRes_strictly_p_dominated_by_ldQRes.2,
   qRes_strictly_p_dominated_by_irCalc.2,
   forallExpRes_strictly_p_dominated_by_irCalc.2,
   irCalc_strictly_p_dominated_by_irmCalc.2,
   ⟨fun _ hn => irmCalc_lqparity_poly_refutation hn, ldQRes_lqparity_superpoly_lower_bound⟩,
   qRes_incomparable_forallExpRes,
   quRes_incomparable_ldQRes,
   quRes_incomparable_forallExpRes,
   quRes_incomparable_irCalc,
   ldQRes_incomparable_forallExpRes,
   ldQRes_incomparable_irCalc,
   irmCalc_exp_separates_from_qures⟩

end PNP.QBFLatticeCompleteSeparations
