/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QBFStrategyLowerBounds
import PNP.BoundedDepthFregeAndInterpolation
import PNP.SelfReduciblePSPACE

/-!
# QBF Exponential Separations, Feasible Interpolation, & `PSPACE` Synthesis (`PNP.QBFStrategyAndSeparations`)

This module establishes unconditional exponential separations among `Q-Res`, `QU-Res`, and `∀Exp+Res`,
and synthesizes QBF proof complexity with propositional feasible interpolation (`SplitCNF` /
`InterpCircuit`), `DAGResolutionWidthSize`, `AC0ParityLowerBound`, and `SelfReduciblePSPACE` (`TQBF`):

1. **Theorem 3A — Beyersdorff–Chew–Janota Equality Formulas (`Eq_n`):**
   - Constructs `eqPCNF n` (`eq_false`) and proves `≥ 2 ^ n` proof-size lower bounds in both
     `Q-Res` and general DAG `∀Exp+Res` (`qres_eq_exp_lower_bound`, `forallExpRes_eq_exp_lower_bound`).

2. **Theorem 3B — Janota–Marques-Silva Alternating Completion Formulas (`JMS_n`) & `Q-Res ⋈ ∀Exp+Res`:**
   - Constructs `jmsPCNF n` (`jms_false`), proves an explicit `≤ 7 * n + 1` `Q-Res` refutation
     (`qres_jms_poly_refutation`) and a `≥ 2 ^ n` `∀Exp+Res` lower bound
     (`forallExpRes_jms_exp_lower_bound`), and combines with `QParity_n` to establish full
     exponential incomparability `qres_and_forallExpRes_incomparable`.

3. **Theorem 3C — Kleine Büning–Karpinski–Flögel Formulas (`KBKF_n`) & `QU-Res` vs `Q-Res`:**
   - Constructs `kbkfPCNF n` (`kbkf_false`), proves an explicit `≤ 13 * n + 5` `QU-Res` refutation
     (`qures_kbkf_poly_refutation`) and a `≥ 2 ^ n` `Q-Res` lower bound (`qres_kbkf_exp_lower_bound`),
     yielding `qres_exp_separates_from_qures`.

4. **Theorem 4 — `SelfReduciblePSPACE` (`TQBF`), `SplitCNF` Feasible Interpolation, & Synthesis:**
   - Compiles closed `PCNF`s into `SelfReduciblePSPACE.evalQBF` and `qbfWord`
     (`pcnfToQBF_eval_eq`, `qbfWord_encodePCNF_eq_evalPCNF`), connects single-universal `Σ_3` QBFs
     to Pudlák–Krajíček `SplitCNF` `InterpCircuit` extraction (`splitCNF_interpCircuit_strategy`),
     and unifies the full QBF and propositional proof-complexity hierarchy in
     `qbf_proof_complexity_synthesis`.
-/

namespace PNP.QBFStrategyAndSeparations

open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word Clause CNF
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.AC0ParityLowerBound hiding Word Literal Term DNF Clause CNF
open PNP.SelfReduciblePSPACE
open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds

/-! ## Section 3: Theorem 3 — `Eq_n`, `KBKF_n`, `JMS_n`, and Exponential Separations -/

private theorem range_append_shift (a : Nat) : ∀ b : Nat,
    List.range a ++ (List.range b).map (a + ·) = List.range (a + b)
  | 0 => by simp only [List.range_zero, List.map_nil, List.append_nil, Nat.add_zero]
  | b + 1 => by
      rw [List.range_succ, List.map_append, List.map_singleton, ← List.append_assoc,
        range_append_shift a b, Nat.add_succ, List.range_succ]

private theorem levelOf_of_prefixVars_eq_range' :
    ∀ (P : Prefix) (s len : Nat), prefixVars P = List.range' s len →
      ∀ v : Nat, s ≤ v → v < s + len → levelOf P v = v - s
  | [], _, len, h, _, hs, hlt => by
      cases len with
      | zero => omega
      | succ _ => cases h
  | (_, w) :: rest, s, len, h, v, hs, hlt => by
      cases len with
      | zero => cases h
      | succ len' =>
          simp only [prefixVars, List.map_cons, List.range'_succ, List.cons.injEq] at h
          obtain ⟨rfl, hrest⟩ := h
          dsimp only [levelOf]
          by_cases hvw : v = w
          · simp only [hvw, ↓reduceIte, Nat.sub_self]
          · simp only [hvw, ↓reduceIte]
            have ih := levelOf_of_prefixVars_eq_range' rest (w + 1) len' hrest v (by omega) (by omega)
            omega

private theorem levelOf_of_prefixVars_eq_range {P : Prefix} {N : Nat}
    (h : prefixVars P = List.range N) {v : Nat} (hv : v < N) : levelOf P v = v := by
  rw [List.range_eq_range'] at h
  simpa only [Nat.sub_zero] using levelOf_of_prefixVars_eq_range' P 0 N h v (Nat.zero_le v) (by omega)

private theorem isNonTaut_of_vars_nodup {c : QClause} (hnd : (c.map QLit.var).Nodup) :
    isNonTaut c = true := by
  have hno_pair : ∀ (d : QClause), (d.map QLit.var).Nodup →
      ∀ v : Nat, ¬(({ var := v, sign := true } : QLit) ∈ d ∧ ({ var := v, sign := false } : QLit) ∈ d) := by
    intro d hd v ⟨ht, hf⟩
    induction d with
    | nil => cases ht
    | cons l ls ih =>
        obtain ⟨hl_nin, hls_nd⟩ := List.nodup_cons.mp hd
        rcases List.mem_cons.mp ht with rfl | ht'
        · rcases List.mem_cons.mp hf with hEq | hf'
          · cases hEq
          · exact hl_nin (List.mem_map.mpr ⟨_, hf', rfl⟩)
        · rcases List.mem_cons.mp hf with rfl | hf'
          · exact hl_nin (List.mem_map.mpr ⟨_, ht', rfl⟩)
          · exact ih hls_nd ht' hf'
  cases ht : isTautology c with
  | false => simp only [isNonTaut, ht, Bool.not_false]
  | true =>
      obtain ⟨l, hl, hcomp⟩ := List.any_eq_true.mp ht
      have hc := of_decide_eq_true hcomp
      rcases l with ⟨v, (_ | _)⟩
      · exact False.elim (hno_pair c hnd v ⟨hc, hl⟩)
      · exact False.elim (hno_pair c hnd v ⟨hl, hc⟩)

private theorem qbfStepsValid_append_local (allow : Bool) (Φ : PCNF) (s₁ s₂ : List QBFResStep) :
    ∀ prev : List QClause,
      qbfStepsValid allow Φ prev (s₁ ++ s₂) =
        (qbfStepsValid allow Φ prev s₁ && qbfStepsValid allow Φ (prev ++ s₁.map QBFResStep.clause) s₂) := by
  induction s₁ with
  | nil => intro prev; simp only [List.nil_append, qbfStepsValid, List.map_nil, List.append_nil, Bool.true_and]
  | cons s ss ih =>
      intro prev
      have h1 : (prev ++ [s.clause]) ++ ss.map QBFResStep.clause =
          prev ++ (s :: ss).map QBFResStep.clause := by
        simp only [List.map_cons, List.append_assoc, List.singleton_append]
      rw [List.cons_append, qbfStepsValid, qbfStepsValid, ih (prev ++ [s.clause]), h1, Bool.and_assoc]

private theorem qbfStepValid_axiom (allow : Bool) {Φ : PCNF} (prev : List QClause) {c : QClause}
    (hm : c ∈ Φ.matrix) (hnd : (c.map QLit.var).Nodup) :
    (QBFResStep.axiomClause c).isValid allow Φ prev = true := by
  simp only [QBFResStep.isValid, decide_eq_true hm, isNonTaut_of_vars_nodup hnd, Bool.and_self]

private theorem qbfStepValid_univRed (allow : Bool) {Φ : PCNF} {prev : List QClause}
    {u idx : Nat} {c₀ c : QClause} (hget : prev[idx]? = some c₀)
    (hu : quantOf Φ.qprefix u = some .univ)
    (hlev : ∀ l ∈ c₀, quantOf Φ.qprefix l.var = some .exist →
      levelOf Φ.qprefix l.var < levelOf Φ.qprefix u)
    (hsub₀ : ∀ l ∈ c₀, l.var = u ∨ l ∈ c)
    (hsub : ∀ l ∈ c, l ∈ c₀ ∧ l.var ≠ u)
    (hnd : (c.map QLit.var).Nodup) :
    (QBFResStep.univRed u idx c).isValid allow Φ prev = true := by
  dsimp only [QBFResStep.isValid]
  rw [hget]
  simp only [hu, beq_self_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, isNonTaut_of_vars_nodup hnd, and_true, true_and]
  refine ⟨⟨fun l hl => ?_, hsub₀⟩, hsub⟩
  by_cases hql : quantOf Φ.qprefix l.var = some .exist
  · exact Or.inr (hlev l hl hql)
  · simp only [beq_false_of_ne hql, Bool.not_false, true_or]

private theorem qbfStepValid_resolve {allow : Bool} {Φ : PCNF} {prev : List QClause}
    {piv iL iR : Nat} {cL cR c : QClause}
    (hL : prev[iL]? = some cL) (hR : prev[iR]? = some cR)
    (hpiv : (if allow then decide (piv ∈ prefixVars Φ.qprefix)
      else quantOf Φ.qprefix piv == some .exist) = true)
    (hmL : ({ var := piv, sign := true } : QLit) ∈ cL)
    (hmR : ({ var := piv, sign := false } : QLit) ∈ cR)
    (hsL : ∀ l ∈ cL, l = ⟨piv, true⟩ ∨ l ∈ c)
    (hsR : ∀ l ∈ cR, l = ⟨piv, false⟩ ∨ l ∈ c)
    (hsub : ∀ l ∈ c, (l ∈ cL ∧ l ≠ ⟨piv, true⟩) ∨ (l ∈ cR ∧ l ≠ ⟨piv, false⟩))
    (hnd : (c.map QLit.var).Nodup) :
    (QBFResStep.resolve piv iL iR c).isValid allow Φ prev = true := by
  dsimp only [QBFResStep.isValid]
  rw [hL, hR]
  simp only [hpiv, decide_eq_true hmL, decide_eq_true hmR, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, isNonTaut_of_vars_nodup hnd, and_true, true_and]
  exact ⟨⟨hsL, hsR⟩, hsub⟩

/-! ### Section 3A: Beyersdorff–Chew–Janota Equality Formulas (`Eq_n`) -/

/-- Matrix of the Beyersdorff–Chew–Janota (2015) Equality formula `Eq_n`:
`x_i ∨ u_i ∨ ¬t_i`, `¬x_i ∨ ¬u_i ∨ ¬t_i` for `i < n`, plus `t_0 ∨ ⋯ ∨ t_{n-1}`. -/
def eqMatrix (n : Nat) : List QClause :=
  ((List.range n).flatMap fun i =>
    [ [⟨i, true⟩, ⟨n + i, true⟩, ⟨2 * n + i, false⟩],
      [⟨i, false⟩, ⟨n + i, false⟩, ⟨2 * n + i, false⟩] ]) ++
  [(List.range n).map fun i => ⟨2 * n + i, true⟩]

private theorem eqPrefix_vars (n : Nat) :
    (((List.range n).map (Quant.exist, ·) ++
      (List.range n).map (fun i => (Quant.univ, n + i)) ++
      (List.range n).map (fun i => (Quant.exist, 2 * n + i))).map Prod.snd) =
    List.range (3 * n) := by
  simp only [List.map_append, List.map_map]
  change (List.range n).map id ++ (List.range n).map (n + ·) ++ (List.range n).map (2 * n + ·) =
    List.range (3 * n)
  rw [List.map_id, range_append_shift n n, show n + n = 2 * n from by omega,
    range_append_shift (2 * n) n, show 2 * n + n = 3 * n from by omega]

/-- Closed `Σ_3` `PCNF` for the Beyersdorff–Chew–Janota (2015) Equality formula `Eq_n`
(`∃ x_0..x_{n-1} ∀ u_0..u_{n-1} ∃ t_0..t_{n-1}`). -/
def eqPCNF (n : Nat) : PCNF where
  qprefix :=
    (List.range n).map (Quant.exist, ·) ++
    (List.range n).map (fun i => (Quant.univ, n + i)) ++
    (List.range n).map (fun i => (Quant.exist, 2 * n + i))
  matrix := eqMatrix n
  wf_prefix := by rw [eqPrefix_vars]; exact List.nodup_range
  wf_matrix := by
    intro c hc l hl
    rw [eqPrefix_vars, List.mem_range]
    dsimp only [eqMatrix] at hc
    rcases List.mem_append.mp hc with hpair | hgoal
    · obtain ⟨i, hi_r, hi_c⟩ := List.mem_flatMap.mp hpair
      have hi_lt := List.mem_range.mp hi_r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_c
      rcases hi_c with rfl | rfl <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl;
         rcases hl with rfl | rfl | rfl <;> dsimp only <;> omega)
    · obtain rfl := List.mem_singleton.mp hgoal
      obtain ⟨i, hi_r, rfl⟩ := List.mem_map.mp hl
      have := List.mem_range.mp hi_r; dsimp only; omega

/-- Canonical `Sigma3Split` of `eqPCNF n`. -/
def eqSplit (n : Nat) : Sigma3Split (eqPCNF n) where
  varsX := List.range n
  varsU := (List.range n).map (n + ·)
  varsT := (List.range n).map (2 * n + ·)
  qprefix_eq := by simp only [eqPCNF, List.map_map]; rfl

private theorem eq_sigma3_witness (n : Nat) :
    let sp := eqSplit n
    let inputs := (wordsOfLen n).map wordToQAssign
    let winU : QAssign → QAssign := fun e u => e (u - n)
    let witT : QAssign → QAssign → QAssign := fun e α t => !(α (t - n) == e (t - 2 * n))
    (∀ e ∈ inputs, ∀ α : QAssign, (∃ u ∈ sp.varsU, α u ≠ winU e u) →
      evalMatrix (eqPCNF n).matrix (combineSigma3 sp.varsU sp.varsT e α (witT e α)) = true) ∧
    (∀ i j : Fin inputs.length, i ≠ j →
      ∃ u ∈ sp.varsU, winU (inputs[i.val]'i.isLt) u ≠ winU (inputs[j.val]'j.isLt) u) := by
  intro sp inputs winU witT
  obtain ⟨hdis_xu, hdis_xt, hdis_ut, _⟩ := sigma3_disjoint sp
  refine ⟨fun e _ α ⟨u₀, hu₀_in, hne_u₀⟩ => ?_, fun i j hij_ne => ?_⟩
  · obtain ⟨i₀, hi₀_r, rfl⟩ := List.mem_map.mp hu₀_in
    have hi₀_lt : i₀ < n := List.mem_range.mp hi₀_r
    let A := combineSigma3 sp.varsU sp.varsT e α (witT e α)
    have hA_X : ∀ i < n, A i = e i := by
      intro i hi; have hx : i ∈ sp.varsX := List.mem_range.mpr hi
      dsimp only [A, combineSigma3]
      simp only [decide_eq_false (hdis_xu i hx), decide_eq_false (hdis_xt i hx), Bool.false_eq_true, ↓reduceIte]
    have hA_U : ∀ i < n, A (n + i) = α (n + i) := by
      intro i hi; have hu : n + i ∈ sp.varsU := List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
      dsimp only [A, combineSigma3]; simp only [decide_eq_true hu, ↓reduceIte]
    have hA_T : ∀ i < n, A (2 * n + i) = !(α (n + i) == e i) := by
      intro i hi; have ht : 2 * n + i ∈ sp.varsT := List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
      dsimp only [A, combineSigma3]
      simp only [decide_eq_false (fun hu => hdis_ut _ hu ht), decide_eq_true ht, Bool.false_eq_true, ↓reduceIte]
      dsimp only [witT]
      simp only [show 2 * n + i - n = n + i from by omega, show 2 * n + i - 2 * n = i from by omega]
    dsimp only [eqPCNF, eqMatrix]
    simp only [evalMatrix_append, Bool.and_eq_true, evalMatrix_flatMap_eq_true, List.mem_range]
    refine ⟨fun i hi => ?_, ?_⟩
    · dsimp only [A] at hA_X hA_U hA_T
      simp only [evalMatrix, QClause.eval, QLit.eval, List.all_cons, List.all_nil,
        List.any_cons, List.any_nil, Bool.or_false, Bool.and_true, hA_X i hi, hA_U i hi, hA_T i hi]
      cases α (n + i) <;> cases e i <;> decide
    · dsimp only [evalMatrix]; simp only [List.all_cons, List.all_nil, Bool.and_true]
      refine (QClause.eval_eq_true_iff _ A).mpr ⟨⟨2 * n + i₀, true⟩,
        List.mem_map.mpr ⟨i₀, List.mem_range.mpr hi₀_lt, rfl⟩, ?_⟩
      dsimp only [QLit.eval]; rw [hA_T i₀ hi₀_lt]
      dsimp only [winU] at hne_u₀
      rw [show n + i₀ - n = i₀ from by omega] at hne_u₀
      cases h1 : α (n + i₀) <;> cases h2 : e i₀
      · exact False.elim (hne_u₀ (h1.trans h2.symm))
      · rfl
      · rfl
      · exact False.elim (hne_u₀ (h1.trans h2.symm))
  · let ws := wordsOfLen n
    have hi_w : i.val < ws.length := by simpa [ws, inputs] using i.isLt
    have hj_w : j.val < ws.length := by simpa [ws, inputs] using j.isLt
    let wi := ws[i.val]'hi_w
    let wj := ws[j.val]'hj_w
    have hwi_mem : wi ∈ wordsOfLen n := List.getElem_mem hi_w
    have hwj_mem : wj ∈ wordsOfLen n := List.getElem_mem hj_w
    have hwi_ne : wi ≠ wj := fun heq => hij_ne (Fin.ext
      ((List.Nodup.getElem_inj_iff (wordsOfLen_nodup n)).mp heq))
    by_cases hdiff : (List.range n).any (fun k =>
        wordToQAssign wi k != wordToQAssign wj k) = true
    · obtain ⟨k, hk_r, hk_neq⟩ := List.any_eq_true.mp hdiff
      refine ⟨n + k, List.mem_map.mpr ⟨k, hk_r, rfl⟩, ?_⟩
      simp only [inputs, List.getElem_map, winU, show n + k - n = k from by omega]
      intro heq; dsimp only [wi, wj] at hk_neq
      rw [heq, bne_self_eq_false] at hk_neq; cases hk_neq
    · exfalso; apply hwi_ne
      rw [← map_wordToQAssign_full hwi_mem, ← map_wordToQAssign_full hwj_mem]
      refine List.map_congr_left fun k hk => ?_
      cases hb : (wordToQAssign wi k != wordToQAssign wj k)
      · cases h1 : wordToQAssign wi k <;> cases h2 : wordToQAssign wj k <;>
          rw [h1, h2] at hb <;> first | rfl | cases hb
      · exact False.elim (hdiff (List.any_eq_true.mpr ⟨k, hk, hb⟩))

/-- `eqPCNF n` is false (`evalPCNF (eqPCNF n) = false`) for every `n : Nat` (witnessed by `u_i = x_i`). -/
theorem eq_false (n : Nat) : evalPCNF (eqPCNF n) = false := by
  obtain ⟨_, hqX, hqU, _, huniv_in_U⟩ := sigma3_var_props (eqSplit n)
  let S : UnivStrategy (eqPCNF n) := {
    resp := fun u e => e (u - n)
    respects_prefix := by
      intro u hu a₁ a₂ hag
      obtain ⟨i, hi_r, rfl⟩ := List.mem_map.mp (huniv_in_U u hu)
      have hi_lt := List.mem_range.mp hi_r
      rw [show n + i - n = i from by omega]
      apply hag i (hqX i hi_r)
      have hvars : prefixVars (eqPCNF n).qprefix = List.range (3 * n) := eqPrefix_vars n
      rw [levelOf_of_prefixVars_eq_range hvars (by omega),
        levelOf_of_prefixVars_eq_range hvars (by omega)]
      omega
  }
  refine (evalPCNF_eq_false_iff_exists_strategy (eqPCNF n)).mpr ⟨S, fun e => ?_⟩
  cases hev : evalMatrix (eqPCNF n).matrix (S.playAssign e) with
  | false => rfl
  | true =>
      exfalso
      have hmat : (eqPCNF n).matrix = eqMatrix n := rfl
      rw [hmat] at hev
      dsimp only [eqMatrix] at hev
      rw [evalMatrix_append, Bool.and_eq_true] at hev
      obtain ⟨hpair, hgoal⟩ := hev
      have hT_false : ∀ i < n, S.playAssign e (2 * n + i) = false := by
        intro i hi
        have hx : S.playAssign e i = e i := by
          dsimp only [UnivStrategy.playAssign]; rw [hqX i (List.mem_range.mpr hi)]; rfl
        have hu : S.playAssign e (n + i) = e i := by
          have hu_in : n + i ∈ (eqSplit n).varsU := List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
          dsimp only [UnivStrategy.playAssign]; rw [(hqU (n + i) hu_in).1]
          simp only [beq_self_eq_true, ↓reduceIte, S, show n + i - n = i from by omega]
        have hp_i := evalMatrix_flatMap_eq_true.mp hpair i (List.mem_range.mpr hi)
        simp only [evalMatrix, QClause.eval, QLit.eval, List.all_cons, List.all_nil,
          List.any_cons, List.any_nil, Bool.or_false, Bool.and_true, hx, hu] at hp_i
        cases hbT : S.playAssign e (2 * n + i) <;> cases hbe : e i <;>
          rw [hbT, hbe] at hp_i <;> first | rfl | cases hp_i
      dsimp only [evalMatrix] at hgoal
      simp only [List.all_cons, List.all_nil, Bool.and_true] at hgoal
      obtain ⟨l, hl, hl_ev⟩ := (QClause.eval_eq_true_iff _ (S.playAssign e)).mp hgoal
      obtain ⟨i, hi_r, rfl⟩ := List.mem_map.mp hl
      dsimp only [QLit.eval] at hl_ev
      rw [hT_false i (List.mem_range.mp hi_r)] at hl_ev; cases hl_ev

/-- **Unconditional `2 ^ n` Lower Bound for `Q-Res` on `Eq_n`:**
Every `QResProof (eqPCNF n)` requires at least `2 ^ n` steps. -/
theorem qres_eq_exp_lower_bound (n : Nat) (π : QResProof (eqPCNF n)) : 2 ^ n ≤ π.size := by
  obtain ⟨hwit, hdist⟩ := eq_sigma3_witness n
  have hlb := qres_sigma3_capacity_lower_bound (eqSplit n)
    ((wordsOfLen n).map wordToQAssign) _ _ hwit hdist π
  simpa only [List.length_map, wordsOfLen_length] using hlb

/-- **Unconditional `2 ^ n` Lower Bound for `∀Exp+Res` on `Eq_n`:**
Every general DAG `ForallExpResProof (eqPCNF n)` requires at least `2 ^ n` steps. -/
theorem forallExpRes_eq_exp_lower_bound (n : Nat)
    (π : ForallExpResProof (eqPCNF n)) : 2 ^ n ≤ π.size := by
  obtain ⟨hwit, hdist⟩ := eq_sigma3_witness n
  have hlb := forallExpRes_sigma3_capacity_lower_bound (eqSplit n)
    ((wordsOfLen n).map wordToQAssign) _ _ hwit hdist π
  simpa only [List.length_map, wordsOfLen_length] using hlb

/-! ### Section 3B: Janota–Marques-Silva Alternating Completion Formulas (`JMS_n`) -/

/-- Alternating `2 * n + 1`-block prefix of `JMS_n`:
`∃ x_0 ∀ u_0 ∃ t_0 ⋯ ∃ x_{n-1} ∀ u_{n-1} ∃ t_{n-1}` (`x_i = 3 * i`, `u_i = 3 * i + 1`, `t_i = 3 * i + 2`). -/
def jmsPrefix (n : Nat) : Prefix :=
  (List.range n).flatMap fun i => [(.exist, 3 * i), (.univ, 3 * i + 1), (.exist, 3 * i + 2)]

/-- Matrix of `JMS_n` (Janota–Marques-Silva 2015):
`x_i ∨ u_i ∨ ¬t_i` and `¬x_i ∨ ¬u_i ∨ ¬t_i` for `i < n`, plus `t_0 ∨ ⋯ ∨ t_{n-1}`. -/
def jmsMatrix (n : Nat) : List QClause :=
  ((List.range n).flatMap fun i =>
    [ [⟨3 * i, true⟩, ⟨3 * i + 1, true⟩, ⟨3 * i + 2, false⟩],
      [⟨3 * i, false⟩, ⟨3 * i + 1, false⟩, ⟨3 * i + 2, false⟩] ]) ++
  [(List.range n).map fun i => ⟨3 * i + 2, true⟩]

private theorem jmsPrefix_vars : ∀ n : Nat, prefixVars (jmsPrefix n) = List.range (3 * n)
  | 0 => rfl
  | n + 1 => by
      dsimp only [jmsPrefix, prefixVars]
      rw [List.range_succ, List.flatMap_append, List.map_append]
      change prefixVars (jmsPrefix n) ++ [3 * n, 3 * n + 1, 3 * n + 2] = List.range (3 * (n + 1))
      rw [jmsPrefix_vars n, show 3 * (n + 1) = 3 * n + 1 + 1 + 1 from by omega,
        List.range_succ, List.range_succ, List.range_succ]
      simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem quantOf_jmsPrefix : ∀ (n v : Nat), v < 3 * n →
    quantOf (jmsPrefix n) v = some (if v % 3 == 1 then .univ else .exist)
  | 0, _, hv => False.elim (Nat.not_lt_zero _ hv)
  | n + 1, v, hv => by
      have hsplit : jmsPrefix (n + 1) =
          jmsPrefix n ++ [(.exist, 3 * n), (.univ, 3 * n + 1), (.exist, 3 * n + 2)] := by
        simp only [jmsPrefix, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [hsplit]
      by_cases hlt : v < 3 * n
      · rw [quantOf_append_left (by rw [jmsPrefix_vars]; exact List.mem_range.mpr hlt)]
        exact quantOf_jmsPrefix n v hlt
      · rw [quantOf_append_right (by rw [jmsPrefix_vars, List.mem_range]; omega)]
        rcases (show v = 3 * n ∨ v = 3 * n + 1 ∨ v = 3 * n + 2 by omega) with rfl | rfl | rfl
        · have hm : (3 * n) % 3 = 0 := by omega
          simp only [quantOf, ↓reduceIte, hm]; rfl
        · have hm : (3 * n + 1) % 3 = 1 := by omega
          have hne : 3 * n + 1 ≠ 3 * n := by omega
          simp only [quantOf, hne, ↓reduceIte, hm]; rfl
        · have hm : (3 * n + 2) % 3 = 2 := by omega
          have hne1 : 3 * n + 2 ≠ 3 * n := by omega
          have hne2 : 3 * n + 2 ≠ 3 * n + 1 := by omega
          simp only [quantOf, hne1, hne2, ↓reduceIte, hm]; rfl

/-- Closed `PCNF` for Janota–Marques-Silva's alternating completion formula `JMS_n`. -/
def jmsPCNF (n : Nat) : PCNF where
  qprefix := jmsPrefix n
  matrix := jmsMatrix n
  wf_prefix := by change (prefixVars (jmsPrefix n)).Nodup; rw [jmsPrefix_vars]; exact List.nodup_range
  wf_matrix := by
    intro c hc l hl
    change l.var ∈ prefixVars (jmsPrefix n)
    rw [jmsPrefix_vars, List.mem_range]
    dsimp only [jmsMatrix] at hc
    rcases List.mem_append.mp hc with hpair | hgoal
    · obtain ⟨i, hi_r, hi_c⟩ := List.mem_flatMap.mp hpair
      have hi_lt := List.mem_range.mp hi_r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_c
      rcases hi_c with rfl | rfl <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl;
         rcases hl with rfl | rfl | rfl <;> dsimp only <;> omega)
    · obtain rfl := List.mem_singleton.mp hgoal
      obtain ⟨i, hi_r, rfl⟩ := List.mem_map.mp hl
      have := List.mem_range.mp hi_r; dsimp only; omega

private def jmsGoalClause (m : Nat) : QClause :=
  (List.range m).map fun i => ⟨3 * i + 2, true⟩

private theorem jmsGoalClause_vars_nodup (m : Nat) : ((jmsGoalClause m).map QLit.var).Nodup := by
  dsimp only [jmsGoalClause]
  rw [List.map_map]
  exact nodup_map_of_inj List.nodup_range fun a b h => by dsimp only [Function.comp_def] at h; omega

private def jmsElimBlock (gIdx k : Nat) : List QBFResStep :=
  let g := jmsGoalClause k
  [ .axiomClause [⟨3 * k, true⟩, ⟨3 * k + 1, true⟩, ⟨3 * k + 2, false⟩],
    .axiomClause [⟨3 * k, false⟩, ⟨3 * k + 1, false⟩, ⟨3 * k + 2, false⟩],
    .resolve (3 * k + 2) gIdx (gIdx + 1) (g ++ [⟨3 * k, true⟩, ⟨3 * k + 1, true⟩]),
    .resolve (3 * k + 2) gIdx (gIdx + 2) (g ++ [⟨3 * k, false⟩, ⟨3 * k + 1, false⟩]),
    .univRed (3 * k + 1) (gIdx + 3) (g ++ [⟨3 * k, true⟩]),
    .univRed (3 * k + 1) (gIdx + 4) (g ++ [⟨3 * k, false⟩]),
    .resolve (3 * k) (gIdx + 5) (gIdx + 6) g ]

private theorem jmsElimBlock_valid {n k : Nat} (hk : k < n) {prev : List QClause}
    (hne : 1 ≤ prev.length)
    (hlast : prev[prev.length - 1]? = some (jmsGoalClause (k + 1))) :
    qbfStepsValid false (jmsPCNF n) prev (jmsElimBlock (prev.length - 1) k) = true := by
  let p := prev.length
  let gIdx := p - 1
  have hp_eq : gIdx + 1 = p := by omega
  let g := jmsGoalClause k
  have hg_vars_lt : ∀ l ∈ g, l.var < 3 * k := by
    intro l hl; obtain ⟨i, hi_r, rfl⟩ := List.mem_map.mp hl; have := List.mem_range.mp hi_r; dsimp only; omega
  have hg_nd2p : ∀ s : Bool, ((g ++ ([⟨3 * k, s⟩, ⟨3 * k + 1, s⟩] : QClause)).map QLit.var).Nodup := by
    intro s; rw [List.map_append]
    have ht : ([3 * k, 3 * k + 1] : List Nat).Nodup :=
      List.nodup_cons.mpr ⟨by simp only [List.mem_singleton]; omega, List.nodup_singleton _⟩
    refine List.nodup_append.mpr ⟨jmsGoalClause_vars_nodup k, ht, fun a ha b hb _ => ?_⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha; have := hg_vars_lt l hl
    change b ∈ ([3 * k, 3 * k + 1] : List Nat) at hb
    rcases List.mem_cons.mp hb with rfl | hb2
    · omega
    · obtain rfl := List.mem_singleton.mp hb2; omega
  have hg_nd1p : ∀ s : Bool, ((g ++ ([⟨3 * k, s⟩] : QClause)).map QLit.var).Nodup := by
    intro s; rw [List.map_append]
    refine List.nodup_append.mpr ⟨jmsGoalClause_vars_nodup k, List.nodup_singleton _, fun a ha b hb _ => ?_⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha; have := hg_vars_lt l hl
    change b ∈ ([3 * k] : List Nat) at hb
    obtain rfl := List.mem_singleton.mp hb; omega
  have hAk_mem : ([⟨3 * k, true⟩, ⟨3 * k + 1, true⟩, ⟨3 * k + 2, false⟩] : QClause) ∈ (jmsPCNF n).matrix :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_cons_self⟩)
  have hBk_mem : ([⟨3 * k, false⟩, ⟨3 * k + 1, false⟩, ⟨3 * k + 2, false⟩] : QClause) ∈ (jmsPCNF n).matrix :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have h3_nd : ∀ s1 s2 : Bool, (([⟨3 * k, s1⟩, ⟨3 * k + 1, s2⟩, ⟨3 * k + 2, false⟩] : QClause).map QLit.var).Nodup := by
    intro _ _; change ([3 * k, 3 * k + 1, 3 * k + 2] : List Nat).Nodup
    refine List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨by simp only [List.mem_singleton]; omega, List.nodup_singleton _⟩⟩
    intro hm; rcases List.mem_cons.mp hm with h1 | h2
    · omega
    · have := List.mem_singleton.mp h2; omega
  have hq0 : quantOf (jmsPCNF n).qprefix (3 * k) = some .exist := by
    dsimp only [jmsPCNF]; rw [quantOf_jmsPrefix n (3 * k) (by omega), show (3 * k) % 3 = 0 from by omega]; rfl
  have hq1 : quantOf (jmsPCNF n).qprefix (3 * k + 1) = some .univ := by
    dsimp only [jmsPCNF]; rw [quantOf_jmsPrefix n (3 * k + 1) (by omega), show (3 * k + 1) % 3 = 1 from by omega]; rfl
  have hq2 : quantOf (jmsPCNF n).qprefix (3 * k + 2) = some .exist := by
    dsimp only [jmsPCNF]; rw [quantOf_jmsPrefix n (3 * k + 2) (by omega), show (3 * k + 2) % 3 = 2 from by omega]; rfl
  have hg_succ : jmsGoalClause (k + 1) = g ++ [⟨3 * k + 2, true⟩] := by
    simp only [jmsGoalClause, g, List.range_succ, List.map_append, List.map_singleton]
  have hlev_lt : ∀ s0 : Bool, ∀ l ∈ g ++ ([⟨3 * k, s0⟩, ⟨3 * k + 1, s0⟩] : QClause),
      quantOf (jmsPCNF n).qprefix l.var = some .exist →
      levelOf (jmsPCNF n).qprefix l.var < levelOf (jmsPCNF n).qprefix (3 * k + 1) := by
    intro s0 l hl hql
    have hvars : prefixVars (jmsPCNF n).qprefix = List.range (3 * n) := jmsPrefix_vars n
    rw [levelOf_of_prefixVars_eq_range hvars (v := 3 * k + 1) (by omega)]
    rcases List.mem_append.mp hl with hlg | hl2
    · have hlt := hg_vars_lt l hlg
      rw [levelOf_of_prefixVars_eq_range hvars (v := l.var) (by omega)]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl2
      rcases hl2 with rfl | rfl
      · dsimp only; rw [levelOf_of_prefixVars_eq_range hvars (v := 3 * k) (by omega)]; omega
      · dsimp only at hql; rw [hq1] at hql; cases hql
  let c0 : QClause := [⟨3 * k, true⟩, ⟨3 * k + 1, true⟩, ⟨3 * k + 2, false⟩]
  let c1 : QClause := [⟨3 * k, false⟩, ⟨3 * k + 1, false⟩, ⟨3 * k + 2, false⟩]
  let c2 : QClause := g ++ [⟨3 * k, true⟩, ⟨3 * k + 1, true⟩]
  let c3 : QClause := g ++ [⟨3 * k, false⟩, ⟨3 * k + 1, false⟩]
  let c4 : QClause := g ++ [⟨3 * k, true⟩]
  let c5 : QClause := g ++ [⟨3 * k, false⟩]
  have hget_off : ∀ (tail : List QClause) (j : Nat),
      (let all := prev ++ tail; all[gIdx + (j + 1)]?) = tail[j]? := fun tail j => by
    dsimp only
    rw [show gIdx + (j + 1) = p + j from by omega, List.getElem?_append_right (Nat.le_add_right p j),
      Nat.add_sub_cancel_left]
  have hget_g : ∀ tail : List QClause,
      (let all := prev ++ tail; all[gIdx]?) = some (g ++ [⟨3 * k + 2, true⟩]) := fun tail => by
    dsimp only; rw [List.getElem?_append_left (by omega), ← hg_succ]; exact hlast
  have hres2 : ∀ (s : Bool) {pr : List QClause} (hL : pr[gIdx]? = some (g ++ [⟨3 * k + 2, true⟩]))
      {idxR : Nat} (hR : pr[idxR]? = some [⟨3 * k, s⟩, ⟨3 * k + 1, s⟩, ⟨3 * k + 2, false⟩]),
      (QBFResStep.resolve (3 * k + 2) gIdx idxR
        (g ++ [⟨3 * k, s⟩, ⟨3 * k + 1, s⟩])).isValid false (jmsPCNF n) pr = true := by
    intro s pr hL idxR hR
    refine qbfStepValid_resolve hL hR (by simp only [Bool.false_eq_true, ↓reduceIte, hq2, beq_self_eq_true])
      (List.mem_append_right _ List.mem_cons_self)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ?_ ?_ ?_ (hg_nd2p s)
    · intro l hl; exact (List.mem_append.mp hl).elim (Or.inr ∘ List.mem_append_left _) (Or.inl ∘ List.mem_singleton.mp)
    · intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact Or.inr (List.mem_append_right _ List.mem_cons_self)
      · exact Or.inr (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact Or.inl rfl
    · intro l hl; rcases List.mem_append.mp hl with hlg | hl2
      · refine Or.inl ⟨List.mem_append_left _ hlg, fun h => ?_⟩
        have := hg_vars_lt l hlg; subst h; dsimp only at this; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl2
        rcases hl2 with rfl | rfl
        · exact Or.inr ⟨List.mem_cons_self, fun h => by have := congrArg QLit.var h; dsimp only at this; omega⟩
        · refine Or.inr ⟨List.mem_cons_of_mem _ List.mem_cons_self, fun h => ?_⟩
          have := congrArg QLit.var h; dsimp only at this; omega
  have hured : ∀ (s : Bool) {pr : List QClause} {idx : Nat}
      (hP : pr[idx]? = some (g ++ [⟨3 * k, s⟩, ⟨3 * k + 1, s⟩])),
      (QBFResStep.univRed (3 * k + 1) idx (g ++ [⟨3 * k, s⟩])).isValid false (jmsPCNF n) pr = true := by
    intro s pr idx hP
    refine qbfStepValid_univRed false hP hq1 (hlev_lt s) ?_ ?_ (hg_nd1p s)
    · intro l hl; rcases List.mem_append.mp hl with hlg | hl2
      · exact Or.inr (List.mem_append_left _ hlg)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl2
        rcases hl2 with rfl | rfl
        · exact Or.inr (List.mem_append_right _ List.mem_cons_self)
        · exact Or.inl rfl
    · intro l hl; rcases List.mem_append.mp hl with hlg | hl1
      · exact ⟨List.mem_append_left _ hlg, by have := hg_vars_lt l hlg; omega⟩
      · obtain rfl := List.mem_singleton.mp hl1
        exact ⟨List.mem_append_right _ List.mem_cons_self, by dsimp only; omega⟩
  dsimp only [jmsElimBlock, qbfStepsValid, QBFResStep.clause]
  simp only [List.append_assoc, List.singleton_append, Bool.and_true, Bool.and_eq_true]
  refine ⟨qbfStepValid_axiom false prev hAk_mem (h3_nd true true),
    qbfStepValid_axiom false _ hBk_mem (h3_nd false false),
    hres2 true (hget_g [c0, c1]) (hget_off [c0, c1] 0),
    hres2 false (hget_g [c0, c1, c2]) (hget_off [c0, c1, c2] 1),
    hured true (hget_off [c0, c1, c2, c3] 2),
    hured false (hget_off [c0, c1, c2, c3, c4] 3),
    qbfStepValid_resolve (hget_off [c0, c1, c2, c3, c4, c5] 4) (hget_off [c0, c1, c2, c3, c4, c5] 5)
      (by simp only [Bool.false_eq_true, ↓reduceIte, hq0, beq_self_eq_true])
      (List.mem_append_right _ List.mem_cons_self) (List.mem_append_right _ List.mem_cons_self)
      (fun l hl => (List.mem_append.mp hl).elim Or.inr (Or.inl ∘ List.mem_singleton.mp))
      (fun l hl => (List.mem_append.mp hl).elim Or.inr (Or.inl ∘ List.mem_singleton.mp))
      (fun l hl => Or.inl ⟨List.mem_append_left _ hl,
        fun h => by have := hg_vars_lt l hl; subst h; dsimp only at this; omega⟩)
      (jmsGoalClause_vars_nodup k)⟩

/-- **Polynomial `O(n)` `Q-Res` Refutation of `JMS_n`:**
Constructs an explicit `QResProof (jmsPCNF n)` of size `7 * n + 1`. -/
theorem qres_jms_poly_refutation (n : Nat) :
    ∃ π : QResProof (jmsPCNF n), π.size ≤ 7 * n + 1 := by
  have hbuild : ∀ d ≤ n, ∃ steps : List QBFResStep,
      let cls := steps.map QBFResStep.clause
      steps.length = 1 + 7 * d ∧
      qbfStepsValid false (jmsPCNF n) [] steps = true ∧
      cls[steps.length - 1]? = some (jmsGoalClause (n - d)) := by
    intro d hd_le
    induction d with
    | zero =>
        refine ⟨[.axiomClause (jmsGoalClause n)],
          by simp only [Nat.mul_zero, Nat.add_zero, List.length_singleton], ?_, rfl⟩
        simp only [qbfStepsValid, Bool.and_true]
        exact qbfStepValid_axiom false [] (List.mem_append_right _ List.mem_cons_self) (jmsGoalClause_vars_nodup n)
    | succ d' ih =>
        obtain ⟨ss, hlen, hval, hlast⟩ := ih (by omega)
        let k := n - (d' + 1)
        have hk_succ : n - d' = k + 1 := by omega
        rw [hk_succ] at hlast
        let cls := ss.map QBFResStep.clause
        have hss_pos : 1 ≤ cls.length := by dsimp only [cls]; rw [List.length_map]; omega
        have hlast_prev : cls[cls.length - 1]? = some (jmsGoalClause (k + 1)) := by
          dsimp only [cls] at hlast ⊢; rwa [List.length_map]
        have hblk := jmsElimBlock_valid (n := n) (k := k) (by omega) hss_pos hlast_prev
        dsimp only [cls] at hblk
        rw [List.length_map] at hblk
        let ss' := ss ++ jmsElimBlock (ss.length - 1) k
        have hlen' : ss'.length = ss.length + 7 := by
          simp only [ss', jmsElimBlock, List.length_append, List.length_cons, List.length_nil]
        refine ⟨ss', by rw [hlen', hlen]; omega, ?_, ?_⟩
        · dsimp only [ss']; rw [qbfStepsValid_append_local, hval, List.nil_append, hblk, Bool.and_self]
        · have hidx6 : ss'.length - 1 - ss.length = 6 := by omega
          rw [List.map_append, List.getElem?_append_right (by rw [List.length_map]; omega),
            List.length_map, hidx6]
          rfl
  obtain ⟨steps, hlen, hval, hlast⟩ := hbuild n (Nat.le_refl n)
  rw [Nat.sub_self] at hlast
  have hne : steps ≠ [] := fun h => by rw [h, List.length_nil] at hlen; omega
  refine ⟨{
    steps := steps
    valid := hval
    nonempty := hne
    last_nil := by
      have hidx : steps.length - 1 < steps.length := by omega
      rw [List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some, Option.some.injEq] at hlast
      rw [List.getLast_eq_getElem hne]
      exact hlast
  }, by dsimp only [QResProof.size]; omega⟩

/-- `jmsPCNF n` is false (`evalPCNF (jmsPCNF n) = false`) for every `n : Nat`. -/
theorem jms_false (n : Nat) : evalPCNF (jmsPCNF n) = false := by
  obtain ⟨π, _⟩ := qres_jms_poly_refutation n
  exact qres_sound π

/-- **Unconditional `2 ^ n` Lower Bound for `∀Exp+Res` on `JMS_n`:**
Every general DAG `ForallExpResProof (jmsPCNF n)` requires at least `2 ^ n` steps. -/
theorem forallExpRes_jms_exp_lower_bound (n : Nat)
    (π : ForallExpResProof (jmsPCNF n)) : 2 ^ n ≤ π.size := by
  obtain ⟨hlen_act, _, hact_valid⟩ := forallExpRes_active_instantiations_valid π
  let act := extractActiveInstantiations π
  let actMap (m : Nat) : List (Nat × Bool) := (act.getD m ([], [])).2
  have hactMap : ∀ (m : Nat) (hm : m < act.length), actMap m = (act[m]'hm).2 := by
    intro m hm; simp only [actMap, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
  have hprec_t : ∀ i < n, ∀ uMap : List (Nat × Bool),
      lookupUAssign (annotOf (jmsPCNF n).qprefix (3 * i + 2) uMap).annot (3 * i + 1) =
        lookupUAssign uMap (3 * i + 1) := by
    intro i hi uMap
    have hvars : prefixVars (jmsPCNF n).qprefix = List.range (3 * n) := jmsPrefix_vars n
    have hqu : quantOf (jmsPCNF n).qprefix (3 * i + 1) = some .univ := by
      dsimp only [jmsPCNF]; rw [quantOf_jmsPrefix n (3 * i + 1) (by omega)]
      have hm : (3 * i + 1) % 3 = 1 := by omega
      rw [hm]; rfl
    have hlt_lev : levelOf (jmsPCNF n).qprefix (3 * i + 1) < levelOf (jmsPCNF n).qprefix (3 * i + 2) := by
      rw [levelOf_of_prefixVars_eq_range hvars (by omega), levelOf_of_prefixVars_eq_range hvars (by omega)]
      omega
    have hu_prec : 3 * i + 1 ∈ precUnivVars (jmsPCNF n).qprefix (3 * i + 2) :=
      List.mem_map.mpr ⟨(.univ, 3 * i + 1),
        List.mem_filter.mpr ⟨mem_prefix_of_quantOf hqu, Bool.and_eq_true_iff.mpr ⟨rfl, decide_eq_true hlt_lev⟩⟩,
        rfl⟩
    exact lookupUAssign_map_nodup' (nodup_map_filter' _ Prod.snd (jmsPCNF n).wf_prefix) (lookupUAssign uMap) hu_prec
  have hex_inst : ∀ β ∈ wordsOfLen n, ∃ m < act.length,
      ∀ i < n, lookupUAssign (actMap m) (3 * i + 1) = OracleCircuit.lookup β i := by
    intro β _
    by_cases hex : (List.range act.length).any (fun m =>
        (List.range n).all fun i => lookupUAssign (actMap m) (3 * i + 1) == OracleCircuit.lookup β i) = true
    · obtain ⟨m, hm_r, hm_ok⟩ := List.any_eq_true.mp hex
      exact ⟨m, List.mem_range.mp hm_r, fun i hi => eq_of_beq (List.all_eq_true.mp hm_ok i (List.mem_range.mpr hi))⟩
    · exfalso
      let σ : Assignment π.annVars.length := fun k =>
        let av := π.annVars[k.val]
        if av.var % 3 == 0 then OracleCircuit.lookup β (av.var / 3)
        else if av.var % 3 == 2 then !(lookupUAssign av.annot (av.var - 1) == OracleCircuit.lookup β (av.var / 3))
        else false
      have hdπ : DAGResProof (expandedCNF (jmsPCNF n) π.annVars act) :=
        ⟨π.dagProof.steps, hact_valid, π.dagProof.nonempty, π.dagProof.last_nil⟩
      have hsat_all : PigeonholeTreeResolution.CNF.eval (expandedCNF (jmsPCNF n) π.annVars act) σ = true := by
        refine (PigeonholeTreeResolution.CNF.eval_eq_true_iff _ σ).mpr fun ec hec => ?_
        obtain ⟨inst, hinst_in, hexp⟩ := List.mem_filterMap.mp hec
        obtain ⟨m, hm_lt, hinst_eq⟩ := List.getElem_of_mem hinst_in
        rcases inst with ⟨c, uMap⟩
        dsimp only [expandAxiom] at hexp
        cases hcond : (decide (c ∈ (jmsPCNF n).matrix) && univLitsFalsified (jmsPCNF n).qprefix c uMap)
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hexp; cases hexp
        · simp only [hcond, ↓reduceIte] at hexp
          obtain ⟨hcm, huf⟩ := Bool.and_eq_true_iff.mp hcond
          have hc_in : c ∈ jmsMatrix n := of_decide_eq_true hcm
          have hqx : ∀ i < n, quantOf (jmsPCNF n).qprefix (3 * i) = some .exist := fun i hi => by
            dsimp only [jmsPCNF]; rw [quantOf_jmsPrefix n (3 * i) (by omega)]
            have hm3 : (3 * i) % 3 = 0 := by omega
            rw [hm3]; rfl
          have hqt : ∀ i < n, quantOf (jmsPCNF n).qprefix (3 * i + 2) = some .exist := fun i hi => by
            dsimp only [jmsPCNF]; rw [quantOf_jmsPrefix n (3 * i + 2) (by omega)]
            have hm3 : (3 * i + 2) % 3 = 2 := by omega
            rw [hm3]; rfl
          have hqu : ∀ i < n, quantOf (jmsPCNF n).qprefix (3 * i + 1) = some .univ := fun i hi => by
            dsimp only [jmsPCNF]; rw [quantOf_jmsPrefix n (3 * i + 1) (by omega)]
            have hm3 : (3 * i + 1) % 3 = 1 := by omega
            rw [hm3]; rfl
          dsimp only [jmsMatrix] at hc_in
          rcases List.mem_append.mp hc_in with hpair | hgoal
          · obtain ⟨i, hi_r, hi_c⟩ := List.mem_flatMap.mp hpair
            have hi_lt := List.mem_range.mp hi_r
            have hcase : ∀ s : Bool, c = [⟨3 * i, s⟩, ⟨3 * i + 1, s⟩, ⟨3 * i + 2, false⟩] →
                PigeonholeTreeResolution.Clause.eval ec σ = true := by
              intro s hcs; subst hcs
              have hu_f := List.all_eq_true.mp huf ⟨3 * i + 1, s⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
              simp only [hqu i hi_lt, beq_self_eq_true, ↓reduceIte, Bool.not_eq_true'] at hu_f
              have hu_val : lookupUAssign uMap (3 * i + 1) = !s := by
                cases hb : lookupUAssign uMap (3 * i + 1) <;> cases s <;>
                  rw [hb] at hu_f <;> first | rfl | cases hu_f
              by_cases hbi_eq : OracleCircuit.lookup β i = s
              · refine expandExistLits_eval_true_local hexp List.mem_cons_self (hqx i hi_lt) fun k hk => ?_
                have hvar : (π.annVars[k.val]).var = 3 * i := congrArg AnnVar.var hk
                dsimp only [σ]
                simp only [hvar, show (3 * i) % 3 = 0 from by omega, show (3 * i) / 3 = i from by omega,
                  ↓reduceIte, hbi_eq, beq_self_eq_true]
              · have hbi_not : OracleCircuit.lookup β i = !s := by
                  cases hb : OracleCircuit.lookup β i <;> cases s <;>
                    first | rfl | exact False.elim (hbi_eq (hb.trans rfl))
                refine expandExistLits_eval_true_local hexp
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (hqt i hi_lt) fun k hk => ?_
                have hvar : (π.annVars[k.val]).var = 3 * i + 2 := congrArg AnnVar.var hk
                have hann : (π.annVars[k.val]).annot = (annotOf (jmsPCNF n).qprefix (3 * i + 2) uMap).annot :=
                  congrArg AnnVar.annot hk
                dsimp only [σ]
                simp only [hvar, show (3 * i + 2) % 3 = 2 from by omega, show (3 * i + 2) / 3 = i from by omega,
                  show 3 * i + 2 - 1 = 3 * i + 1 from by omega, hann, hprec_t i hi_lt uMap, hu_val, hbi_not,
                  beq_self_eq_true, Bool.not_true]
                rfl
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_c
            exact hi_c.elim (hcase true) (hcase false)
          · obtain rfl := List.mem_singleton.mp hgoal
            have hm_all_f : (List.range n).all (fun i =>
                lookupUAssign (actMap m) (3 * i + 1) == OracleCircuit.lookup β i) = false := by
              cases hb : (List.range n).all (fun i =>
                  lookupUAssign (actMap m) (3 * i + 1) == OracleCircuit.lookup β i)
              · rfl
              · exact False.elim (hex (List.any_eq_true.mpr ⟨m, List.mem_range.mpr hm_lt, hb⟩))
            obtain ⟨i₀, hi₀_r, hi₀_f⟩ := list_all_eq_false_iff.mp hm_all_f
            have hi₀_lt := List.mem_range.mp hi₀_r
            have huMap_eq : actMap m = uMap := by rw [hactMap m hm_lt, hinst_eq]
            rw [huMap_eq] at hi₀_f
            refine expandExistLits_eval_true_local hexp
              (List.mem_map.mpr ⟨i₀, hi₀_r, rfl⟩) (hqt i₀ hi₀_lt) fun k hk => ?_
            have hvar : (π.annVars[k.val]).var = 3 * i₀ + 2 := congrArg AnnVar.var hk
            have hann : (π.annVars[k.val]).annot = (annotOf (jmsPCNF n).qprefix (3 * i₀ + 2) uMap).annot :=
              congrArg AnnVar.annot hk
            dsimp only [σ]
            simp only [hvar, show (3 * i₀ + 2) % 3 = 2 from by omega, show (3 * i₀ + 2) / 3 = i₀ from by omega,
              show 3 * i₀ + 2 - 1 = 3 * i₀ + 1 from by omega, hann, hprec_t i₀ hi₀_lt uMap, hi₀_f]
            rfl
      have hunsat := dagRes_sound hdπ σ
      rw [hsat_all] at hunsat; cases hunsat
  let ws := wordsOfLen n
  let matchInst (idx : Fin ws.length) (m : Nat) : Bool :=
    (List.range n).all fun i =>
      lookupUAssign (actMap m) (3 * i + 1) == OracleCircuit.lookup (ws[idx.val]'idx.isLt) i
  let pickInst (idx : Fin ws.length) : Nat :=
    ((List.range act.length).find? (matchInst idx)).getD 0
  have hpick : ∀ idx : Fin ws.length,
      pickInst idx < act.length ∧
      ∀ i < n, lookupUAssign (actMap (pickInst idx)) (3 * i + 1) =
        OracleCircuit.lookup (ws[idx.val]'idx.isLt) i := by
    intro idx
    obtain ⟨m₀, hm₀_lt, hm₀_eq⟩ := hex_inst (ws[idx.val]'idx.isLt) (List.getElem_mem idx.isLt)
    rcases hf : (List.range act.length).find? (matchInst idx) with _ | mFound
    · exfalso
      refine (List.find?_eq_none.mp hf) m₀ (List.mem_range.mpr hm₀_lt) ?_
      exact List.all_eq_true.mpr fun i hi => beq_iff_eq.mpr (hm₀_eq i (List.mem_range.mp hi))
    · have hp_eq : pickInst idx = mFound := by dsimp only [pickInst]; rw [hf]; rfl
      rw [hp_eq]
      have hmF_lt := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have hmF_ok := List.find?_some (p := matchInst idx) hf
      exact ⟨hmF_lt, fun i hi => eq_of_beq (List.all_eq_true.mp hmF_ok i (List.mem_range.mpr hi))⟩
  have hle_act : ws.length ≤ act.length := by
    refine inj_fin_le pickInst (fun idx => (hpick idx).1) fun idx₁ idx₂ heq => ?_
    have hweq : ws[idx₁.val]'idx₁.isLt = ws[idx₂.val]'idx₂.isLt := by
      rw [← map_wordToQAssign_full (List.getElem_mem idx₁.isLt),
          ← map_wordToQAssign_full (List.getElem_mem idx₂.isLt)]
      refine List.map_congr_left fun i hi => ?_
      have hi_lt := List.mem_range.mp hi
      have h1 := (hpick idx₁).2 i hi_lt
      have h2 := (hpick idx₂).2 i hi_lt
      rw [heq] at h1
      exact h1.symm.trans h2
    exact Fin.ext ((List.Nodup.getElem_inj_iff (wordsOfLen_nodup n)).mp hweq)
  have hws_len : ws.length = 2 ^ n := wordsOfLen_length n
  dsimp only [act] at hle_act
  omega

/-- **Unconditional Exponential Incomparability Between `Q-Res` and `∀Exp+Res`:**
1. **`∀Exp+Res ≰_p Q-Res` (`QParity_n`):** `∀Exp+Res` refutes `qparityPCNF n` in `≤ 18 * n + 4` steps,
   whereas no `Q-Res` family refutes `qparityPCNF n` in polynomial size `≤ A * (n + 2) ^ k`.
2. **`Q-Res ≰_p ∀Exp+Res` (`JMS_n`):** `Q-Res` refutes `jmsPCNF n` in `≤ 7 * n + 1` steps, whereas
   every general DAG `∀Exp+Res` refutation requires `≥ 2 ^ n` steps. -/
theorem qres_and_forallExpRes_incomparable :
    ((∀ n : Nat, 1 ≤ n → ∃ π : ForallExpResProof (qparityPCNF n), π.size ≤ 18 * n + 4) ∧
     (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → QResProof (qparityPCNF n)),
       ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k))) ∧
    ((∀ n : Nat, ∃ π : QResProof (jmsPCNF n), π.size ≤ 7 * n + 1) ∧
     (∀ n : Nat, ∀ π : ForallExpResProof (jmsPCNF n), 2 ^ n ≤ π.size)) :=
  ⟨⟨fun _ hn => forallExpRes_qparity_poly_refutation hn, qres_qparity_superpoly_lower_bound⟩,
   ⟨qres_jms_poly_refutation, forallExpRes_jms_exp_lower_bound⟩⟩

/-! ### Section 3C: Kleine Büning–Karpinski–Flögel Formulas (`KBKF_n`) & `QU-Res` vs `Q-Res` -/

/-- Prefix of `KBKF_n` (Kleine Büning–Karpinski–Flögel 1995, uniform `4 * n + 2`-variable presentation):
`∃ d_0, e_0 ∀ u_0 ⋯ ∃ d_{n-1}, e_{n-1} ∀ u_{n-1} ∃ d_n, e_n, f_0, ..., f_{n-1}`
(`d_i = 3 * i`, `e_i = 3 * i + 1`, `u_i = 3 * i + 2`, `f_k = 3 * n + 2 + k`). -/
def kbkfPrefix (n : Nat) : Prefix :=
  ((List.range n).flatMap fun i => [(.exist, 3 * i), (.exist, 3 * i + 1), (.univ, 3 * i + 2)]) ++
  [(.exist, 3 * n), (.exist, 3 * n + 1)] ++
  (List.range n).map (fun k => (.exist, 3 * n + 2 + k))

/-- Positive `f`-literal tail `[f_0, ..., f_{m-1}]` (`f_k = 3 * n + 2 + k`) of `KBKF_n`. -/
def kbkfFTail (n m : Nat) : QClause :=
  (List.range m).map fun k => ⟨3 * n + 2 + k, true⟩

/-- Matrix of `KBKF_n`: root `[d_0, e_0]`, step implications `¬d_i ∨ u_i ∨ d_{i+1} ∨ e_{i+1}` and
`¬e_i ∨ ¬u_i ∨ d_{i+1} ∨ e_{i+1}` (`i < n`), tail links `¬d_n ∨ f_0 ∨ ⋯ ∨ f_{n-1}` and
`¬e_n ∨ f_0 ∨ ⋯ ∨ f_{n-1}`, and universal-pivot guards `u_k ∨ ¬f_k`, `¬u_k ∨ ¬f_k` (`k < n`). -/
def kbkfMatrix (n : Nat) : List QClause :=
  [[⟨0, true⟩, ⟨1, true⟩]] ++
  ((List.range n).flatMap fun i =>
    [ [⟨3 * i, false⟩, ⟨3 * i + 2, true⟩, ⟨3 * (i + 1), true⟩, ⟨3 * (i + 1) + 1, true⟩],
      [⟨3 * i + 1, false⟩, ⟨3 * i + 2, false⟩, ⟨3 * (i + 1), true⟩, ⟨3 * (i + 1) + 1, true⟩] ]) ++
  [⟨3 * n, false⟩ :: kbkfFTail n n, ⟨3 * n + 1, false⟩ :: kbkfFTail n n] ++
  ((List.range n).flatMap fun k =>
    [ [⟨3 * k + 2, true⟩, ⟨3 * n + 2 + k, false⟩],
      [⟨3 * k + 2, false⟩, ⟨3 * n + 2 + k, false⟩] ])

private def kbkfHead (n : Nat) : Prefix :=
  (List.range n).flatMap fun i => [(.exist, 3 * i), (.exist, 3 * i + 1), (.univ, 3 * i + 2)]

private theorem kbkfHead_vars : ∀ n : Nat, prefixVars (kbkfHead n) = List.range (3 * n)
  | 0 => rfl
  | n + 1 => by
      have hsp : kbkfHead (n + 1) = kbkfHead n ++ [(.exist, 3 * n), (.exist, 3 * n + 1), (.univ, 3 * n + 2)] := by
        simp only [kbkfHead, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [hsp]; dsimp only [prefixVars]; rw [List.map_append]
      change prefixVars (kbkfHead n) ++ [3 * n, 3 * n + 1, 3 * n + 2] = List.range (3 * (n + 1))
      rw [kbkfHead_vars n, show 3 * (n + 1) = 3 * n + 1 + 1 + 1 from by omega,
        List.range_succ, List.range_succ, List.range_succ]
      simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem kbkfPrefix_vars (n : Nat) : prefixVars (kbkfPrefix n) = List.range (4 * n + 2) := by
  have hhead : (kbkfHead n).map Prod.snd = List.range (3 * n) := kbkfHead_vars n
  dsimp only [kbkfHead] at hhead
  simp only [kbkfPrefix, prefixVars, List.map_append, List.map_cons, List.map_nil,
    List.map_map, Function.comp_def]
  rw [hhead]
  have hmid : List.range (3 * n) ++ [3 * n, 3 * n + 1] = List.range (3 * n + 2) := by
    rw [show 3 * n + 2 = 3 * n + 1 + 1 from rfl, List.range_succ, List.range_succ, List.append_assoc]; rfl
  rw [hmid, range_append_shift (3 * n + 2) n, show 3 * n + 2 + n = 4 * n + 2 from by omega]

private theorem quantOf_kbkfHead : ∀ (n v : Nat), v < 3 * n →
    quantOf (kbkfHead n) v = some (if v % 3 == 2 then .univ else .exist)
  | 0, _, hv => False.elim (Nat.not_lt_zero _ hv)
  | n + 1, v, hv => by
      have hsp : kbkfHead (n + 1) = kbkfHead n ++ [(.exist, 3 * n), (.exist, 3 * n + 1), (.univ, 3 * n + 2)] := by
        simp only [kbkfHead, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [hsp]
      by_cases hlt : v < 3 * n
      · rw [quantOf_append_left (by rw [kbkfHead_vars]; exact List.mem_range.mpr hlt)]
        exact quantOf_kbkfHead n v hlt
      · rw [quantOf_append_right (by rw [kbkfHead_vars, List.mem_range]; omega)]
        rcases (show v = 3 * n ∨ v = 3 * n + 1 ∨ v = 3 * n + 2 by omega) with rfl | rfl | rfl
        · simp only [quantOf, ↓reduceIte, show (3 * n) % 3 = 0 from by omega]; rfl
        · simp only [quantOf, show 3 * n + 1 ≠ 3 * n from by omega, ↓reduceIte,
            show (3 * n + 1) % 3 = 1 from by omega]; rfl
        · simp only [quantOf, show 3 * n + 2 ≠ 3 * n from by omega,
            show 3 * n + 2 ≠ 3 * n + 1 from by omega, ↓reduceIte,
            show (3 * n + 2) % 3 = 2 from by omega]; rfl

private theorem quantOf_kbkfPrefix {n v : Nat} (hv : v < 4 * n + 2) :
    quantOf (kbkfPrefix n) v = some (if decide (v < 3 * n) && (v % 3 == 2) then .univ else .exist) := by
  let P0 := kbkfHead n
  let P1 : Prefix := [(.exist, 3 * n), (.exist, 3 * n + 1)]
  let P2 := ((List.range n).map (3 * n + 2 + ·)).map (Quant.exist, ·)
  have hP : kbkfPrefix n = P0 ++ (P1 ++ P2) := by
    simp only [kbkfPrefix, P0, kbkfHead, P1, P2, List.append_assoc, List.map_map]; rfl
  rw [hP]
  by_cases hlt : v < 3 * n
  · rw [quantOf_append_left (by rw [kbkfHead_vars]; exact List.mem_range.mpr hlt),
      quantOf_kbkfHead n v hlt, decide_eq_true hlt, Bool.true_and]
  · rw [quantOf_append_right (by rw [kbkfHead_vars, List.mem_range]; omega),
      decide_eq_false hlt, Bool.false_and]
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h31 : v ≤ 3 * n + 1
    · rcases (show v = 3 * n ∨ v = 3 * n + 1 by omega) with rfl | rfl
      · rw [quantOf_append_left List.mem_cons_self]; simp only [P1, quantOf, ↓reduceIte]
      · rw [quantOf_append_left (List.mem_cons_of_mem _ List.mem_cons_self)]
        simp only [P1, quantOf, show 3 * n + 1 ≠ 3 * n from by omega, ↓reduceIte]
    · have hnin1 : v ∉ prefixVars P1 := by
        dsimp only [P1, prefixVars]; simp only [List.map, List.mem_cons, List.not_mem_nil, or_false]; omega
      rw [quantOf_append_right hnin1]
      exact quantOf_map_const .exist _ (List.mem_map.mpr ⟨v - (3 * n + 2), List.mem_range.mpr (by omega), by omega⟩)

/-- Closed `PCNF` for the Kleine Büning–Karpinski–Flögel formula `KBKF_n`. -/
def kbkfPCNF (n : Nat) : PCNF where
  qprefix := kbkfPrefix n
  matrix := kbkfMatrix n
  wf_prefix := by change (prefixVars (kbkfPrefix n)).Nodup; rw [kbkfPrefix_vars]; exact List.nodup_range
  wf_matrix := by
    intro c hc l hl
    change l.var ∈ prefixVars (kbkfPrefix n)
    rw [kbkfPrefix_vars, List.mem_range]
    dsimp only [kbkfMatrix] at hc
    rcases List.mem_append.mp hc with h123 | hguard
    · rcases List.mem_append.mp h123 with h12 | htail
      · rcases List.mem_append.mp h12 with hroot | hstep
        · obtain rfl := List.mem_singleton.mp hroot
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> dsimp only <;> omega
        · obtain ⟨i, hi_r, hi_c⟩ := List.mem_flatMap.mp hstep
          have hi_lt := List.mem_range.mp hi_r
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_c
          rcases hi_c with rfl | rfl <;>
            (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl;
             rcases hl with rfl | rfl | rfl | rfl <;> dsimp only <;> omega)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
        rcases htail with rfl | rfl <;>
          (rcases List.mem_cons.mp hl with rfl | hft;
           · dsimp only; omega
           · obtain ⟨k, hk_r, rfl⟩ := List.mem_map.mp hft; have := List.mem_range.mp hk_r; dsimp only; omega)
    · obtain ⟨k, hk_r, hk_c⟩ := List.mem_flatMap.mp hguard
      have hk_lt := List.mem_range.mp hk_r
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_c
      rcases hk_c with rfl | rfl <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at hl;
         rcases hl with rfl | rfl <;> dsimp only <;> omega)

private theorem kbkfFTail_head_nodup (n m v0 : Nat) (hv0 : v0 < 3 * n + 2) :
    ((⟨v0, false⟩ :: kbkfFTail n m).map QLit.var).Nodup := by
  have htail_nd : ((kbkfFTail n m).map QLit.var).Nodup := by
    dsimp only [kbkfFTail]; rw [List.map_map]
    exact nodup_map_of_inj List.nodup_range fun a b h => by dsimp only [Function.comp_def] at h; omega
  refine List.nodup_cons.mpr ⟨fun hm => ?_, htail_nd⟩
  obtain ⟨l, hl, heq⟩ := List.mem_map.mp hm
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hl
  dsimp only at heq; omega

private def kbkfPhase1Block (n k p : Nat) : List QBFResStep :=
  let fk := 3 * n + 2 + k
  [ .axiomClause [⟨3 * k + 2, true⟩, ⟨fk, false⟩],
    .axiomClause [⟨3 * k + 2, false⟩, ⟨fk, false⟩],
    .resolve (3 * k + 2) p (p + 1) [⟨fk, false⟩],
    .resolve fk (p - 2) (p + 2) (⟨3 * n, false⟩ :: kbkfFTail n k),
    .resolve fk (p - 1) (p + 2) (⟨3 * n + 1, false⟩ :: kbkfFTail n k) ]

private theorem kbkfPhase1Block_valid {n k : Nat} (hk : k < n) {prev : List QClause}
    (hp2 : 2 ≤ prev.length)
    (hD : prev[prev.length - 2]? = some (⟨3 * n, false⟩ :: kbkfFTail n (k + 1)))
    (hE : prev[prev.length - 1]? = some (⟨3 * n + 1, false⟩ :: kbkfFTail n (k + 1))) :
    qbfStepsValid true (kbkfPCNF n) prev (kbkfPhase1Block n k prev.length) = true := by
  let p := prev.length
  let fk := 3 * n + 2 + k
  have hFp_mem : ([⟨3 * k + 2, true⟩, ⟨fk, false⟩] : QClause) ∈ (kbkfPCNF n).matrix :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_cons_self⟩)
  have hFn_mem : ([⟨3 * k + 2, false⟩, ⟨fk, false⟩] : QClause) ∈ (kbkfPCNF n).matrix :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have h2_nd : ∀ s : Bool, (([⟨3 * k + 2, s⟩, ⟨fk, false⟩] : QClause).map QLit.var).Nodup := by
    intro _; change ([3 * k + 2, fk] : List Nat).Nodup
    exact List.nodup_cons.mpr ⟨by simp only [List.mem_singleton, fk]; omega, List.nodup_singleton _⟩
  have hu_mem : decide (3 * k + 2 ∈ prefixVars (kbkfPCNF n).qprefix) = true :=
    decide_eq_true (by dsimp only [kbkfPCNF]; rw [kbkfPrefix_vars]; exact List.mem_range.mpr (by omega))
  have hfk_mem : decide (fk ∈ prefixVars (kbkfPCNF n).qprefix) = true :=
    decide_eq_true (by dsimp only [kbkfPCNF]; rw [kbkfPrefix_vars]; exact List.mem_range.mpr (by omega))
  have hft_succ : ∀ v0 : Nat,
      (⟨v0, false⟩ :: kbkfFTail n (k + 1) : QClause) = (⟨v0, false⟩ :: kbkfFTail n k) ++ [⟨fk, true⟩] := fun v0 => by
    simp only [kbkfFTail, List.range_succ, List.map_append, List.map_singleton, List.cons_append, fk]
  have hoff : ∀ (tl : List QClause) (j : Nat), (let a := prev ++ tl; a[p + j]?) = tl[j]? := fun tl j => by
    dsimp only; rw [List.getElem?_append_right (Nat.le_add_right p j), Nat.add_sub_cancel_left]
  have helim_f : ∀ (v0 : Nat) (hv0 : v0 < 3 * n + 2) {pr : List QClause} {idxL : Nat}
      (hL : pr[idxL]? = some (⟨v0, false⟩ :: kbkfFTail n (k + 1)))
      (hR : pr[p + 2]? = some [⟨fk, false⟩]),
      (QBFResStep.resolve fk idxL (p + 2) (⟨v0, false⟩ :: kbkfFTail n k)).isValid true (kbkfPCNF n) pr = true := by
    intro v0 hv0 pr idxL hL hR
    rw [hft_succ v0] at hL
    have hlt_fk : ∀ l ∈ (⟨v0, false⟩ :: kbkfFTail n k : QClause), l.var < fk := by
      intro l hl; rcases List.mem_cons.mp hl with rfl | hft
      · dsimp only [fk]; omega
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hft; have := List.mem_range.mp hj; dsimp only [fk]; omega
    exact qbfStepValid_resolve hL hR (by simp only [↓reduceIte, hfk_mem])
      (List.mem_append_right _ List.mem_cons_self) List.mem_cons_self
      (fun l hl => (List.mem_append.mp hl).elim Or.inr (Or.inl ∘ List.mem_singleton.mp))
      (fun l hl => Or.inl (List.mem_singleton.mp hl))
      (fun l hl => Or.inl ⟨List.mem_append_left _ hl,
        fun h => by have := hlt_fk l hl; subst h; dsimp only at this; omega⟩)
      (kbkfFTail_head_nodup n k v0 hv0)
  let c0 : QClause := [⟨3 * k + 2, true⟩, ⟨fk, false⟩]
  let c1 : QClause := [⟨3 * k + 2, false⟩, ⟨fk, false⟩]
  let c2 : QClause := [⟨fk, false⟩]
  let c3 : QClause := ⟨3 * n, false⟩ :: kbkfFTail n k
  dsimp only [kbkfPhase1Block, qbfStepsValid, QBFResStep.clause]
  simp only [List.append_assoc, List.singleton_append, Bool.and_true, Bool.and_eq_true]
  refine ⟨qbfStepValid_axiom true prev hFp_mem (h2_nd true),
    qbfStepValid_axiom true _ hFn_mem (h2_nd false),
    qbfStepValid_resolve (hoff [c0, c1] 0) (hoff [c0, c1] 1) (by simp only [↓reduceIte, hu_mem])
      List.mem_cons_self List.mem_cons_self
      (fun l hl => (List.mem_cons.mp hl).elim Or.inl Or.inr)
      (fun l hl => (List.mem_cons.mp hl).elim Or.inl Or.inr)
      (fun l hl => by obtain rfl := List.mem_singleton.mp hl; exact Or.inl ⟨List.mem_cons_of_mem _ List.mem_cons_self,
        fun h => by have := congrArg QLit.var h; dsimp only [fk] at this; omega⟩)
      (List.nodup_singleton _),
    helim_f (3 * n) (by omega) (by rw [List.getElem?_append_left (by omega)]; exact hD) (hoff [c0, c1, c2] 2),
    helim_f (3 * n + 1) (by omega) (by rw [List.getElem?_append_left (by omega)]; exact hE) (hoff [c0, c1, c2, c3] 2)⟩

private def kbkfCascadeHalf (i : Nat) (s : Bool) (iDNext iENext p : Nat) : List QBFResStep :=
  let vSelf := if s then 3 * i else 3 * i + 1
  [ .axiomClause [⟨vSelf, false⟩, ⟨3 * i + 2, s⟩, ⟨3 * (i + 1), true⟩, ⟨3 * (i + 1) + 1, true⟩],
    .resolve (3 * (i + 1)) p iDNext [⟨vSelf, false⟩, ⟨3 * i + 2, s⟩, ⟨3 * (i + 1) + 1, true⟩],
    .resolve (3 * (i + 1) + 1) (p + 1) iENext [⟨vSelf, false⟩, ⟨3 * i + 2, s⟩],
    .univRed (3 * i + 2) (p + 2) [⟨vSelf, false⟩] ]

private theorem kbkfCascadeHalf_valid {n i : Nat} (hi : i < n) (s : Bool) {prev : List QClause}
    {iDNext iENext : Nat}
    (hD : prev[iDNext]? = some [⟨3 * (i + 1), false⟩])
    (hE : prev[iENext]? = some [⟨3 * (i + 1) + 1, false⟩]) :
    qbfStepsValid true (kbkfPCNF n) prev (kbkfCascadeHalf i s iDNext iENext prev.length) = true := by
  let p := prev.length
  let vSelf := if s then 3 * i else 3 * i + 1
  have hvS_lt : vSelf < 3 * i + 2 := by
    cases s <;> (dsimp only [vSelf]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
  have hax_mem : ([⟨vSelf, false⟩, ⟨3 * i + 2, s⟩, ⟨3 * (i + 1), true⟩, ⟨3 * (i + 1) + 1, true⟩] : QClause) ∈
      (kbkfPCNF n).matrix := by
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
    cases s
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_self
  have hnd3 : (([⟨vSelf, false⟩, ⟨3 * i + 2, s⟩, ⟨3 * (i + 1) + 1, true⟩] : QClause).map QLit.var).Nodup := by
    change ([vSelf, 3 * i + 2, 3 * (i + 1) + 1] : List Nat).Nodup
    refine List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨by simp only [List.mem_singleton]; omega, List.nodup_singleton _⟩⟩
    intro hm; rcases List.mem_cons.mp hm with h1 | h2
    · omega
    · have := List.mem_singleton.mp h2; omega
  have hnd4 : (([⟨vSelf, false⟩, ⟨3 * i + 2, s⟩,
      ⟨3 * (i + 1), true⟩, ⟨3 * (i + 1) + 1, true⟩] : QClause).map QLit.var).Nodup := by
    change ([vSelf, 3 * i + 2, 3 * (i + 1), 3 * (i + 1) + 1] : List Nat).Nodup
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
      List.nodup_cons.mpr ⟨by simp only [List.mem_singleton]; omega, List.nodup_singleton _⟩⟩⟩
    · intro hm; rcases List.mem_cons.mp hm with h1 | hm2
      · omega
      · rcases List.mem_cons.mp hm2 with h2 | h3
        · omega
        · have := List.mem_singleton.mp h3; omega
    · intro hm; rcases List.mem_cons.mp hm with h1 | h2
      · omega
      · have := List.mem_singleton.mp h2; omega
  have hnd2 : (([⟨vSelf, false⟩, ⟨3 * i + 2, s⟩] : QClause).map QLit.var).Nodup := by
    change ([vSelf, 3 * i + 2] : List Nat).Nodup
    exact List.nodup_cons.mpr ⟨by simp only [List.mem_singleton]; omega, List.nodup_singleton _⟩
  have hp1_mem : decide (3 * (i + 1) ∈ prefixVars (kbkfPCNF n).qprefix) = true :=
    decide_eq_true (by dsimp only [kbkfPCNF]; rw [kbkfPrefix_vars]; exact List.mem_range.mpr (by omega))
  have hp2_mem : decide (3 * (i + 1) + 1 ∈ prefixVars (kbkfPCNF n).qprefix) = true :=
    decide_eq_true (by dsimp only [kbkfPCNF]; rw [kbkfPrefix_vars]; exact List.mem_range.mpr (by omega))
  have hqu : quantOf (kbkfPCNF n).qprefix (3 * i + 2) = some .univ := by
    dsimp only [kbkfPCNF]; rw [quantOf_kbkfPrefix (by omega), decide_eq_true (by omega),
      show (3 * i + 2) % 3 = 2 from by omega]; rfl
  have hiD_lt : iDNext < p := (List.getElem?_eq_some_iff.mp hD).1
  have hiE_lt : iENext < p := (List.getElem?_eq_some_iff.mp hE).1
  have hoff : ∀ (tl : List QClause) (j : Nat), (let a := prev ++ tl; a[p + j]?) = tl[j]? := fun tl j => by
    dsimp only; rw [List.getElem?_append_right (Nat.le_add_right p j), Nat.add_sub_cancel_left]
  let c0 : QClause := [⟨vSelf, false⟩, ⟨3 * i + 2, s⟩, ⟨3 * (i + 1), true⟩, ⟨3 * (i + 1) + 1, true⟩]
  let c1 : QClause := [⟨vSelf, false⟩, ⟨3 * i + 2, s⟩, ⟨3 * (i + 1) + 1, true⟩]
  let c2 : QClause := [⟨vSelf, false⟩, ⟨3 * i + 2, s⟩]
  dsimp only [kbkfCascadeHalf, qbfStepsValid, QBFResStep.clause]
  simp only [List.append_assoc, List.singleton_append, Bool.and_true, Bool.and_eq_true]
  refine ⟨qbfStepValid_axiom true prev hax_mem hnd4,
    qbfStepValid_resolve (hoff [c0] 0) (by rw [List.getElem?_append_left hiD_lt]; exact hD)
      (by simp only [↓reduceIte, hp1_mem])
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) List.mem_cons_self ?_ ?_ ?_ hnd3,
    qbfStepValid_resolve (hoff [c0, c1] 1) (by rw [List.getElem?_append_left hiE_lt]; exact hE)
      (by simp only [↓reduceIte, hp2_mem])
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) List.mem_cons_self ?_ ?_ ?_ hnd2,
    qbfStepValid_univRed true (hoff [c0, c1, c2] 2) hqu ?_ ?_ ?_ (List.nodup_singleton _)⟩
  · intro l hl; simp only [c0, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact Or.inr List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · intro l hl; exact Or.inl (List.mem_singleton.mp hl)
  · intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact Or.inl ⟨List.mem_cons_self, fun h => by have := congrArg QLit.var h; dsimp only at this; omega⟩
    · refine Or.inl ⟨List.mem_cons_of_mem _ List.mem_cons_self, fun h => ?_⟩
      have := congrArg QLit.var h; dsimp only at this; omega
    · exact Or.inl ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
        fun h => by have := congrArg QLit.var h; dsimp only at this; omega⟩
  · intro l hl; simp only [c1, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact Or.inr List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact Or.inl rfl
  · intro l hl; exact Or.inl (List.mem_singleton.mp hl)
  · intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact Or.inl ⟨List.mem_cons_self, fun h => by have := congrArg QLit.var h; dsimp only at this; omega⟩
    · refine Or.inl ⟨List.mem_cons_of_mem _ List.mem_cons_self, fun h => ?_⟩
      have := congrArg QLit.var h; dsimp only at this; omega
  · intro l hl hql
    have hvars : prefixVars (kbkfPCNF n).qprefix = List.range (4 * n + 2) := kbkfPrefix_vars n
    simp only [c2, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · dsimp only
      rw [levelOf_of_prefixVars_eq_range hvars (v := vSelf) (by omega),
          levelOf_of_prefixVars_eq_range hvars (v := 3 * i + 2) (by omega)]; omega
    · dsimp only at hql; rw [hqu] at hql; cases hql
  · intro l hl; simp only [c2, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact Or.inr List.mem_cons_self
    · exact Or.inl rfl
  · intro l hl; obtain rfl := List.mem_singleton.mp hl
    exact ⟨List.mem_cons_self, by dsimp only; omega⟩

/-- **Polynomial `O(n)` `QU-Res` Refutation of `KBKF_n`:**
Constructs an explicit `QUResProof (kbkfPCNF n)` of size `13 * n + 5` by resolving on universal
pivots `u_k` to derive `¬f_k` (`5 * n + 2` steps) and cascading `¬d_i, ¬e_i` down to `i = 0`. -/
theorem qures_kbkf_poly_refutation (n : Nat) :
    ∃ π : QUResProof (kbkfPCNF n), π.size ≤ 13 * n + 5 := by
  have hph1 : ∀ d ≤ n, ∃ ss : List QBFResStep,
      let cls := ss.map QBFResStep.clause
      ss.length = 2 + 5 * d ∧
      qbfStepsValid true (kbkfPCNF n) [] ss = true ∧
      cls[ss.length - 2]? = some (⟨3 * n, false⟩ :: kbkfFTail n (n - d)) ∧
      cls[ss.length - 1]? = some (⟨3 * n + 1, false⟩ :: kbkfFTail n (n - d)) := by
    intro d hd_le
    induction d with
    | zero =>
        let td : QClause := ⟨3 * n, false⟩ :: kbkfFTail n n
        let te : QClause := ⟨3 * n + 1, false⟩ :: kbkfFTail n n
        have htd : td ∈ (kbkfPCNF n).matrix :=
          List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
        have hte : te ∈ (kbkfPCNF n).matrix :=
          List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
        refine ⟨[.axiomClause td, .axiomClause te], by simp only [Nat.mul_zero, Nat.add_zero]; rfl, ?_, rfl, rfl⟩
        simp only [qbfStepsValid, Bool.and_true, Bool.and_eq_true]
        exact ⟨qbfStepValid_axiom true [] htd (kbkfFTail_head_nodup n n (3 * n) (by omega)),
          qbfStepValid_axiom true _ hte (kbkfFTail_head_nodup n n (3 * n + 1) (by omega))⟩
    | succ d' ih =>
        obtain ⟨ss, hlen, hval, hD, hE⟩ := ih (by omega)
        let k := n - (d' + 1)
        have hk_succ : n - d' = k + 1 := by omega
        rw [hk_succ] at hD hE
        let cls := ss.map QBFResStep.clause
        have hp2 : 2 ≤ cls.length := by dsimp only [cls]; rw [List.length_map]; omega
        have hblk := kbkfPhase1Block_valid (n := n) (k := k) (by omega) hp2
          (by dsimp only [cls] at hD ⊢; rwa [List.length_map])
          (by dsimp only [cls] at hE ⊢; rwa [List.length_map])
        dsimp only [cls] at hblk; rw [List.length_map] at hblk
        let ss' := ss ++ kbkfPhase1Block n k ss.length
        have hlen' : ss'.length = ss.length + 5 := by
          simp only [ss', kbkfPhase1Block, List.length_append, List.length_cons, List.length_nil]
        refine ⟨ss', by rw [hlen', hlen]; omega, ?_, ?_, ?_⟩
        · dsimp only [ss']; rw [qbfStepsValid_append_local, hval, List.nil_append, hblk, Bool.and_self]
        · have hi3 : ss'.length - 2 - ss.length = 3 := by omega
          rw [List.map_append, List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map, hi3]; rfl
        · have hi4 : ss'.length - 1 - ss.length = 4 := by omega
          rw [List.map_append, List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map, hi4]; rfl
  obtain ⟨s1, hl1, hv1, hD1, hE1⟩ := hph1 n (Nat.le_refl n)
  rw [Nat.sub_self] at hD1 hE1
  have hph2 : ∀ d ≤ n, ∃ (ss : List QBFResStep) (iD iE : Nat),
      let cls := ss.map QBFResStep.clause
      ss.length = 2 + 5 * n + 8 * d ∧
      qbfStepsValid true (kbkfPCNF n) [] ss = true ∧
      cls[iD]? = some [⟨3 * (n - d), false⟩] ∧
      cls[iE]? = some [⟨3 * (n - d) + 1, false⟩] := by
    intro d hd_le
    induction d with
    | zero => exact ⟨s1, s1.length - 2, s1.length - 1, by rw [Nat.mul_zero, Nat.add_zero]; exact hl1, hv1, hD1, hE1⟩
    | succ d' ih =>
        obtain ⟨ss, iD, iE, hlen, hval, hD, hE⟩ := ih (by omega)
        let i := n - (d' + 1)
        have hi_succ : n - d' = i + 1 := by omega
        rw [hi_succ] at hD hE
        let cls := ss.map QBFResStep.clause
        have hiD_lt : iD < cls.length := (List.getElem?_eq_some_iff.mp hD).1
        have hiE_lt : iE < cls.length := (List.getElem?_eq_some_iff.mp hE).1
        have hb1 := kbkfCascadeHalf_valid (n := n) (i := i) (by omega) true (prev := cls) hD hE
        dsimp only [cls] at hb1; rw [List.length_map] at hb1
        let ss1 := ss ++ kbkfCascadeHalf i true iD iE ss.length
        have hlen1 : ss1.length = ss.length + 4 := by
          simp only [ss1, kbkfCascadeHalf, List.length_append, List.length_cons, List.length_nil]
        have hv_ss1 : qbfStepsValid true (kbkfPCNF n) [] ss1 = true := by
          dsimp only [ss1]; rw [qbfStepsValid_append_local, hval, List.nil_append, hb1, Bool.and_self]
        let cls1 := ss1.map QBFResStep.clause
        have hD_c1 : cls1[iD]? = some [⟨3 * (i + 1), false⟩] := by
          dsimp only [cls1, ss1]; rw [List.map_append, List.getElem?_append_left hiD_lt]; exact hD
        have hE_c1 : cls1[iE]? = some [⟨3 * (i + 1) + 1, false⟩] := by
          dsimp only [cls1, ss1]; rw [List.map_append, List.getElem?_append_left hiE_lt]; exact hE
        have hb2 := kbkfCascadeHalf_valid (n := n) (i := i) (by omega) false (prev := cls1) hD_c1 hE_c1
        dsimp only [cls1] at hb2; rw [List.length_map] at hb2
        let ss2 := ss1 ++ kbkfCascadeHalf i false iD iE ss1.length
        have hlen2 : ss2.length = ss1.length + 4 := by
          simp only [ss2, kbkfCascadeHalf, List.length_append, List.length_cons, List.length_nil]
        refine ⟨ss2, ss.length + 3, ss1.length + 3, by rw [hlen2, hlen1, hlen]; omega, ?_, ?_, ?_⟩
        · dsimp only [ss2]; rw [qbfStepsValid_append_local, hv_ss1, List.nil_append, hb2, Bool.and_self]
        · have hlt_ss1 : ss.length + 3 < (ss1.map QBFResStep.clause).length := by rw [List.length_map, hlen1]; omega
          dsimp only [ss2]
          rw [List.map_append, List.getElem?_append_left hlt_ss1]
          dsimp only [ss1]
          rw [List.map_append, List.getElem?_append_right (by rw [List.length_map]; omega),
            List.length_map, Nat.add_sub_cancel_left]
          rfl
        · dsimp only [ss2]
          rw [List.map_append, List.getElem?_append_right (by rw [List.length_map]; omega),
            List.length_map, Nat.add_sub_cancel_left]
          rfl
  obtain ⟨s2, iD0, iE0, hl2, hv2, hD0, hE0⟩ := hph2 n (Nat.le_refl n)
  simp only [Nat.sub_self, Nat.mul_zero, Nat.zero_add] at hD0 hE0
  let cls2 := s2.map QBFResStep.clause
  have hiD0_lt : iD0 < cls2.length := (List.getElem?_eq_some_iff.mp hD0).1
  have hiE0_lt : iE0 < cls2.length := (List.getElem?_eq_some_iff.mp hE0).1
  let L := s2.length
  let endSteps : List QBFResStep :=
    [ .axiomClause [⟨0, true⟩, ⟨1, true⟩],
      .resolve 0 L iD0 [⟨1, true⟩],
      .resolve 1 (L + 1) iE0 [] ]
  have hroot_mem : ([⟨0, true⟩, ⟨1, true⟩] : QClause) ∈ (kbkfPCNF n).matrix :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
  have hp0_mem : decide (0 ∈ prefixVars (kbkfPCNF n).qprefix) = true :=
    decide_eq_true (by dsimp only [kbkfPCNF]; rw [kbkfPrefix_vars]; exact List.mem_range.mpr (by omega))
  have hp1_mem : decide (1 ∈ prefixVars (kbkfPCNF n).qprefix) = true :=
    decide_eq_true (by dsimp only [kbkfPCNF]; rw [kbkfPrefix_vars]; exact List.mem_range.mpr (by omega))
  have hend_v : qbfStepsValid true (kbkfPCNF n) cls2 endSteps = true := by
    have hc2_len : cls2.length = L := List.length_map _
    let r0 : QClause := [⟨0, true⟩, ⟨1, true⟩]
    let r1 : QClause := [⟨1, true⟩]
    dsimp only [endSteps, qbfStepsValid, QBFResStep.clause]
    simp only [List.append_assoc, List.singleton_append, Bool.and_true, Bool.and_eq_true]
    refine ⟨qbfStepValid_axiom true cls2 hroot_mem (by decide),
      qbfStepValid_resolve
        (by rw [← hc2_len, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl)
        (by rw [List.getElem?_append_left hiD0_lt]; exact hD0)
        (by simp only [↓reduceIte, hp0_mem]) List.mem_cons_self List.mem_cons_self
        (fun l hl => (List.mem_cons.mp hl).elim Or.inl Or.inr)
        (fun l hl => Or.inl (List.mem_singleton.mp hl))
        (fun l hl => by
          obtain rfl := List.mem_singleton.mp hl
          exact Or.inl ⟨List.mem_cons_of_mem _ List.mem_cons_self, by decide⟩)
        (List.nodup_singleton _),
      qbfStepValid_resolve
        (by rw [← hc2_len, List.getElem?_append_right (Nat.le_add_right _ 1), Nat.add_sub_cancel_left]; rfl)
        (by rw [List.getElem?_append_left hiE0_lt]; exact hE0)
        (by simp only [↓reduceIte, hp1_mem]) List.mem_cons_self List.mem_cons_self
        (fun l hl => Or.inl (List.mem_singleton.mp hl))
        (fun l hl => Or.inl (List.mem_singleton.mp hl))
        (fun _ hl => by cases hl)
        List.nodup_nil⟩
  let allS := s2 ++ endSteps
  have hne : allS ≠ [] := by simp [allS, endSteps]
  refine ⟨{
    steps := allS
    valid := by dsimp only [allS]; rw [qbfStepsValid_append_local, hv2, List.nil_append, hend_v, Bool.and_self]
    nonempty := hne
    last_nil := by simp only [allS, endSteps]; rw [List.getLast_append_of_ne_nil _ (by simp)]; rfl
  }, by simp only [QUResProof.size, allS, endSteps, List.length_append, List.length_cons, List.length_nil, hl2]; omega⟩

/-- `kbkfPCNF n` is false (`evalPCNF (kbkfPCNF n) = false`) for every `n : Nat`. -/
theorem kbkf_false (n : Nat) : evalPCNF (kbkfPCNF n) = false := by
  obtain ⟨π, _⟩ := qures_kbkf_poly_refutation n
  exact qures_sound π

private theorem kbkf_qres_neg_f_has_u {n : Nat} (π : QResProof (kbkfPCNF n)) :
    ∀ (j : Nat) (hj : j < π.steps.length) (m : Nat), m < n →
      ({ var := 3 * n + 2 + m, sign := false } : QLit) ∈ (π.steps[j]'hj).clause →
      ({ var := 3 * m + 2, sign := true } : QLit) ∈ (π.steps[j]'hj).clause ∨
      ({ var := 3 * m + 2, sign := false } : QLit) ∈ (π.steps[j]'hj).clause := by
  have hsteps := qbfStepsValid_indexed (prev := []) (fun _ h => by cases h) π.valid
  simp only [List.nil_append] at hsteps
  have hvars : prefixVars (kbkfPCNF n).qprefix = List.range (4 * n + 2) := kbkfPrefix_vars n
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
      intro hj m hm hmf
      obtain ⟨hvj, _, _⟩ := hsteps j hj
      let prevJ := (π.steps.take j).map QBFResStep.clause
      change (π.steps[j]'hj).isValid false (kbkfPCNF n) prevJ = true at hvj
      cases hsj : π.steps[j]'hj with
      | axiomClause c =>
          rw [hsj] at hvj hmf
          dsimp only [QBFResStep.isValid, QBFResStep.clause] at hvj hmf
          have hc_in : c ∈ kbkfMatrix n := of_decide_eq_true (Bool.and_eq_true_iff.mp hvj).1
          dsimp only [kbkfMatrix] at hc_in
          rcases List.mem_append.mp hc_in with h123 | hguard
          · rcases List.mem_append.mp h123 with h12 | htail
            · rcases List.mem_append.mp h12 with hroot | hstep
              · obtain rfl := List.mem_singleton.mp hroot
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hmf
                rcases hmf with h | h <;> (have := congrArg QLit.var h; dsimp only at this; omega)
              · obtain ⟨i, hi_r, hi_c⟩ := List.mem_flatMap.mp hstep
                have := List.mem_range.mp hi_r
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_c
                rcases hi_c with rfl | rfl <;>
                  (simp only [List.mem_cons, List.not_mem_nil, or_false] at hmf;
                   rcases hmf with h | h | h | h <;> (have := congrArg QLit.var h; dsimp only at this; omega))
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
              rcases htail with rfl | rfl <;>
                (rcases List.mem_cons.mp hmf with h | hft;
                 · have := congrArg QLit.var h; dsimp only at this; omega
                 · obtain ⟨k, _, hEq⟩ := List.mem_map.mp hft; cases congrArg QLit.sign hEq)
          · obtain ⟨k, hk_r, hk_c⟩ := List.mem_flatMap.mp hguard
            have hk_lt := List.mem_range.mp hk_r
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_c
            rcases hk_c with rfl | rfl
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmf
              rcases hmf with h | h
              · cases congrArg QLit.sign h
              · have hkm : k = m := by have := congrArg QLit.var h; dsimp only at this; omega
                subst hkm; exact Or.inl List.mem_cons_self
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmf
              rcases hmf with h | h
              · have hkm : 3 * n + 2 + m = 3 * k + 2 := congrArg QLit.var h
                omega
              · have hkm : k = m := by have := congrArg QLit.var h; dsimp only at this; omega
                subst hkm; exact Or.inr List.mem_cons_self
      | univRed uRed idx c =>
          rw [hsj] at hvj hmf
          dsimp only [QBFResStep.isValid, QBFResStep.clause] at hvj hmf
          rcases hget : prevJ[idx]? with _ | c₀ <;> rw [hget] at hvj
          · cases hvj
          · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
              Bool.not_eq_true', decide_eq_true_eq] at hvj
            obtain ⟨⟨⟨⟨hu_u, hlev⟩, _⟩, hcsub⟩, _⟩ := hvj
            have hmf₀ : ({ var := 3 * n + 2 + m, sign := false } : QLit) ∈ c₀ := (hcsub _ hmf).1
            have hu_lt : uRed < 3 * n := by
              have hu_mem := mem_vars_of_quantOf_eq_some hu_u
              rw [hvars, List.mem_range] at hu_mem
              dsimp only [kbkfPCNF] at hu_u
              rw [quantOf_kbkfPrefix hu_mem] at hu_u
              cases h3 : decide (uRed < 3 * n)
              · rw [h3, Bool.false_and] at hu_u; cases hu_u
              · exact of_decide_eq_true h3
            have hqf : quantOf (kbkfPCNF n).qprefix (3 * n + 2 + m) = some .exist := by
              dsimp only [kbkfPCNF]; rw [quantOf_kbkfPrefix (by omega), decide_eq_false (by omega)]; rfl
            rcases hlev _ hmf₀ with hnot | hlt_lev
            · rw [hqf] at hnot; cases hnot
            · dsimp only at hlt_lev
              rw [levelOf_of_prefixVars_eq_range hvars (v := 3 * n + 2 + m) (by omega),
                  levelOf_of_prefixVars_eq_range hvars (v := uRed) (by omega)] at hlt_lev
              omega
      | resolve piv iL iR c =>
          rw [hsj] at hvj hmf
          dsimp only [QBFResStep.isValid, QBFResStep.clause] at hvj hmf ⊢
          rcases hL : prevJ[iL]? with _ | cL <;> rw [hL] at hvj
          · cases hvj
          · rcases hR : prevJ[iR]? with _ | cR <;> rw [hR] at hvj
            · cases hvj
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
                decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hvj
              obtain ⟨⟨⟨⟨⟨⟨hpiv_ex, _⟩, _⟩, hsL⟩, hsR⟩, hcsub⟩, _⟩ := hvj
              have hpiv_ne : piv ≠ 3 * m + 2 := fun heq => by
                subst heq; dsimp only [kbkfPCNF] at hpiv_ex
                rw [quantOf_kbkfPrefix (by omega), decide_eq_true (by omega),
                  show (3 * m + 2) % 3 = 2 from by omega] at hpiv_ex
                cases hpiv_ex
              rcases hcsub _ hmf with ⟨hmL, _⟩ | ⟨hmR, _⟩
              · have hiL_lt : iL < j := by
                  have := (List.getElem?_eq_some_iff.mp hL).1
                  simp only [prevJ, List.length_map, List.length_take] at this; omega
                have hcL_eq : (π.steps[iL]'(by omega)).clause = cL := by
                  simpa only [prevJ, List.getElem_map, List.getElem_take] using (List.getElem?_eq_some_iff.mp hL).2
                rcases ih iL hiL_lt (by omega) m hm (hcL_eq.symm ▸ hmL) with hu | hu
                · exact Or.inl ((hsL _ (hcL_eq ▸ hu)).resolve_left fun h => hpiv_ne (congrArg QLit.var h).symm)
                · exact Or.inr ((hsL _ (hcL_eq ▸ hu)).resolve_left fun h => hpiv_ne (congrArg QLit.var h).symm)
              · have hiR_lt : iR < j := by
                  have := (List.getElem?_eq_some_iff.mp hR).1
                  simp only [prevJ, List.length_map, List.length_take] at this; omega
                have hcR_eq : (π.steps[iR]'(by omega)).clause = cR := by
                  simpa only [prevJ, List.getElem_map, List.getElem_take] using (List.getElem?_eq_some_iff.mp hR).2
                rcases ih iR hiR_lt (by omega) m hm (hcR_eq.symm ▸ hmR) with hu | hu
                · exact Or.inl ((hsR _ (hcR_eq ▸ hu)).resolve_left fun h => hpiv_ne (congrArg QLit.var h).symm)
                · exact Or.inr ((hsR _ (hcR_eq ▸ hu)).resolve_left fun h => hpiv_ne (congrArg QLit.var h).symm)

private def kbkfAllMatch (β : OracleCircuit.Word) (α : QAssign) (i : Nat) : Bool :=
  (List.range i).all fun r => α (3 * r + 2) == OracleCircuit.lookup β r

private def kbkfPlay (n : Nat) (β : OracleCircuit.Word) (α : QAssign) (v : Nat) : Bool :=
  if v < 3 * n then
    if v % 3 == 0 then kbkfAllMatch β α (v / 3) && !(OracleCircuit.lookup β (v / 3))
    else if v % 3 == 1 then kbkfAllMatch β α (v / 3) && OracleCircuit.lookup β (v / 3)
    else α v
  else if v == 3 * n then kbkfAllMatch β α n
  else false

private def kbkfCanonU (β : OracleCircuit.Word) (v : Nat) : Bool :=
  OracleCircuit.lookup β (v / 3)

private theorem kbkfAllMatch_succ (β : OracleCircuit.Word) (α : QAssign) (i : Nat) :
    kbkfAllMatch β α (i + 1) = (kbkfAllMatch β α i && (α (3 * i + 2) == OracleCircuit.lookup β i)) := by
  simp only [kbkfAllMatch, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]

private theorem kbkfAllMatch_canon (β : OracleCircuit.Word) (i : Nat) :
    kbkfAllMatch β (kbkfCanonU β) i = true := by
  refine List.all_eq_true.mpr fun r _ => ?_
  simp only [kbkfCanonU, show (3 * r + 2) / 3 = r from by omega, beq_self_eq_true]

private theorem kbkfPlay_eq_canon_of_agree (n : Nat) (β : OracleCircuit.Word) {α : QAssign}
    (hag : ∀ k < n, α (3 * k + 2) = OracleCircuit.lookup β k) :
    kbkfPlay n β α = kbkfPlay n β (kbkfCanonU β) := by
  have hall : ∀ i ≤ n, kbkfAllMatch β α i = true := fun i hi =>
    List.all_eq_true.mpr fun r hr => beq_iff_eq.mpr (hag r (Nat.lt_of_lt_of_le (List.mem_range.mp hr) hi))
  funext v
  dsimp only [kbkfPlay]
  by_cases hlt : v < 3 * n
  · simp only [hlt, ↓reduceIte]
    have hv3 : v / 3 < n := by omega
    by_cases hm0 : (v % 3 == 0) = true
    · simp only [hm0, ↓reduceIte, hall (v / 3) (by omega), kbkfAllMatch_canon]
    · by_cases hm1 : (v % 3 == 1) = true
      · simp only [hm0, hm1, Bool.false_eq_true, ↓reduceIte, hall (v / 3) (by omega), kbkfAllMatch_canon]
      · simp only [hm0, hm1, Bool.false_eq_true, ↓reduceIte, kbkfCanonU]
        have hm2 : v = 3 * (v / 3) + 2 := by
          have h0 : v % 3 ≠ 0 := fun h => hm0 (beq_iff_eq.mpr h)
          have h1 : v % 3 ≠ 1 := fun h => hm1 (beq_iff_eq.mpr h)
          omega
        conv_lhs => rw [hm2]
        exact hag (v / 3) hv3
  · simp only [hlt, ↓reduceIte]
    by_cases heq : (v == 3 * n) = true
    · simp only [heq, ↓reduceIte, hall n (Nat.le_refl n), kbkfAllMatch_canon]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]

private theorem kbkfPlay_update_u {n r : Nat} (hr : r < n) (β : OracleCircuit.Word)
    (α : QAssign) (b : Bool) {v : Nat}
    (hv : v < 3 * r + 2 ∨ (v < 3 * n ∧ v % 3 = 2 ∧ v ≠ 3 * r + 2)) :
    kbkfPlay n β (updateAssign α (3 * r + 2) b) v = kbkfPlay n β α v := by
  have hall_le : ∀ m ≤ r, kbkfAllMatch β (updateAssign α (3 * r + 2) b) m = kbkfAllMatch β α m := by
    intro m hm; dsimp only [kbkfAllMatch]
    refine list_all_congr_mem fun j hj => ?_
    have hj_lt := List.mem_range.mp hj
    rw [updateAssign_ne _ (by omega)]
  rcases hv with hlt_r | ⟨hlt3, hm2, hne⟩
  · have hlt3 : v < 3 * n := by omega
    have hne : v ≠ 3 * r + 2 := by omega
    have hv3 : v / 3 ≤ r := by omega
    dsimp only [kbkfPlay]
    simp only [hlt3, ↓reduceIte, hall_le (v / 3) hv3, updateAssign_ne _ hne]
  · dsimp only [kbkfPlay]
    simp only [hlt3, ↓reduceIte, hm2, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
      Bool.false_eq_true, updateAssign_ne _ hne]

private theorem kbkf_axiom_eval_play {n : Nat} {β : OracleCircuit.Word} {c : QClause}
    (hc : c ∈ kbkfMatrix n) :
    (c = ⟨3 * n, false⟩ :: kbkfFTail n n) ∨ ∀ α : QAssign, QClause.eval c (kbkfPlay n β α) = true := by
  have hd_ev : ∀ (α : QAssign) (i : Nat), i < n →
      kbkfPlay n β α (3 * i) = (kbkfAllMatch β α i && !(OracleCircuit.lookup β i)) := fun α i hi => by
    simp only [kbkfPlay, show 3 * i < 3 * n from by omega, ↓reduceIte,
      show (3 * i) % 3 = 0 from by omega, show (3 * i) / 3 = i from by omega, beq_self_eq_true]
  have he_ev : ∀ (α : QAssign) (i : Nat), i < n →
      kbkfPlay n β α (3 * i + 1) = (kbkfAllMatch β α i && OracleCircuit.lookup β i) := fun α i hi => by
    simp only [kbkfPlay, show 3 * i + 1 < 3 * n from by omega, ↓reduceIte,
      show (3 * i + 1) % 3 = 1 from by omega, show (3 * i + 1) / 3 = i from by omega,
      show (1 == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true]
  have hu_ev : ∀ (α : QAssign) (i : Nat), i < n →
      kbkfPlay n β α (3 * i + 2) = α (3 * i + 2) := fun α i hi => by
    simp only [kbkfPlay, show 3 * i + 2 < 3 * n from by omega, ↓reduceIte,
      show (3 * i + 2) % 3 = 2 from by omega, show (2 == 0) = false from rfl,
      show (2 == 1) = false from rfl, Bool.false_eq_true]
  have hnext_or : ∀ (α : QAssign) (m : Nat), m ≤ n →
      (kbkfPlay n β α (3 * m) || kbkfPlay n β α (3 * m + 1)) = kbkfAllMatch β α m := fun α m hm => by
    by_cases hlt : m < n
    · rw [hd_ev α m hlt, he_ev α m hlt]
      cases kbkfAllMatch β α m <;> cases OracleCircuit.lookup β m <;> rfl
    · have hmn : m = n := by omega
      subst hmn
      have hdn : kbkfPlay m β α (3 * m) = kbkfAllMatch β α m := by
        simp only [kbkfPlay, Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true]
      have hen : kbkfPlay m β α (3 * m + 1) = false := by
        simp only [kbkfPlay, show ¬(3 * m + 1 < 3 * m) from by omega,
          beq_false_of_ne (show 3 * m + 1 ≠ 3 * m from by omega), Bool.false_eq_true, ↓reduceIte]
      rw [hdn, hen, Bool.or_false]
  dsimp only [kbkfMatrix] at hc
  rcases List.mem_append.mp hc with h123 | hguard
  · rcases List.mem_append.mp h123 with h12 | htail
    · rcases List.mem_append.mp h12 with hroot | hstep
      · obtain rfl := List.mem_singleton.mp hroot
        refine Or.inr fun α => ?_
        have h0 := hnext_or α 0 (Nat.zero_le n)
        simp only [Nat.mul_zero, Nat.zero_add, kbkfAllMatch, List.range_zero, List.all_nil] at h0
        simp only [QClause.eval, QLit.eval, List.any_cons, List.any_nil, Bool.or_false,
          beq_true, h0]
      · obtain ⟨i, hi_r, hi_c⟩ := List.mem_flatMap.mp hstep
        have hi_lt := List.mem_range.mp hi_r
        refine Or.inr fun α => ?_
        have hn1 := hnext_or α (i + 1) (by omega)
        rw [kbkfAllMatch_succ] at hn1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_c
        rcases hi_c with rfl | rfl
        · simp only [QClause.eval, QLit.eval, List.any_cons, List.any_nil, Bool.or_false,
            hd_ev α i hi_lt, hu_ev α i hi_lt, beq_true, hn1]
          cases kbkfAllMatch β α i <;> cases α (3 * i + 2) <;> cases OracleCircuit.lookup β i <;> decide
        · simp only [QClause.eval, QLit.eval, List.any_cons, List.any_nil, Bool.or_false,
            he_ev α i hi_lt, hu_ev α i hi_lt, beq_true, hn1]
          cases kbkfAllMatch β α i <;> cases α (3 * i + 2) <;> cases OracleCircuit.lookup β i <;> decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
      rcases htail with rfl | rfl
      · exact Or.inl rfl
      · refine Or.inr fun α => (QClause.eval_eq_true_iff _ _).mpr ⟨⟨3 * n + 1, false⟩, List.mem_cons_self, ?_⟩
        simp only [QLit.eval, kbkfPlay, show ¬(3 * n + 1 < 3 * n) from by omega,
          beq_false_of_ne (show 3 * n + 1 ≠ 3 * n from by omega), Bool.false_eq_true, ↓reduceIte]
        rfl
  · obtain ⟨k, hk_r, hk_c⟩ := List.mem_flatMap.mp hguard
    have hk_lt := List.mem_range.mp hk_r
    refine Or.inr fun α => ?_
    have hfk_f : kbkfPlay n β α (3 * n + 2 + k) = false := by
      simp only [kbkfPlay, show ¬(3 * n + 2 + k < 3 * n) from by omega,
        beq_false_of_ne (show 3 * n + 2 + k ≠ 3 * n from by omega), Bool.false_eq_true, ↓reduceIte]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_c
    rcases hk_c with rfl | rfl <;>
      exact (QClause.eval_eq_true_iff _ _).mpr ⟨⟨3 * n + 2 + k, false⟩,
        List.mem_cons_of_mem _ List.mem_cons_self, by simp only [QLit.eval, hfk_f]; rfl⟩

private theorem kbkf_qres_good_univRed {n uRed : Nat} {β : OracleCircuit.Word} {c₀ c : QClause}
    (hu_u : quantOf (kbkfPCNF n).qprefix uRed = some .univ)
    (hlev : ∀ l ∈ c₀, (quantOf (kbkfPCNF n).qprefix l.var == some .exist) = false ∨
      levelOf (kbkfPCNF n).qprefix l.var < levelOf (kbkfPCNF n).qprefix uRed)
    (hc₀_sub : ∀ l ∈ c₀, l.var = uRed ∨ l ∈ c)
    (hc₀_nt : isNonTaut c₀ = true)
    (hc₀_wf : ∀ l ∈ c₀, l.var ∈ prefixVars (kbkfPCNF n).qprefix)
    (hno_full₀ : ¬(∀ m < n, ({ var := 3 * m + 2, sign := !(OracleCircuit.lookup β m) } : QLit) ∈ c₀))
    (ih1 : ∀ α : QAssign, (∃ k < n, α (3 * k + 2) ≠ OracleCircuit.lookup β k) →
      QClause.eval c₀ (kbkfPlay n β α) = true)
    (ih2 : QClause.eval c₀ (kbkfPlay n β (kbkfCanonU β)) = true ∨
      ∀ m < n, ({ var := 3 * n + 2 + m, sign := true } : QLit) ∈ c₀ ∨
        ({ var := 3 * m + 2, sign := !(OracleCircuit.lookup β m) } : QLit) ∈ c₀) :
    ∀ α : QAssign, QClause.eval c (kbkfPlay n β α) = true := by
  have hvars : prefixVars (kbkfPCNF n).qprefix = List.range (4 * n + 2) := kbkfPrefix_vars n
  have hu_form : uRed < 3 * n ∧ uRed % 3 = 2 := by
    have hu_mem := mem_vars_of_quantOf_eq_some hu_u
    rw [hvars, List.mem_range] at hu_mem
    dsimp only [kbkfPCNF] at hu_u; rw [quantOf_kbkfPrefix hu_mem] at hu_u
    cases hcond : (decide (uRed < 3 * n) && (uRed % 3 == 2))
    · rw [hcond] at hu_u; cases hu_u
    · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hcond
      exact ⟨of_decide_eq_true h1, eq_of_beq h2⟩
  let r := uRed / 3
  have hr_lt : r < n := by dsimp only [r]; omega
  have huRed_eq : uRed = 3 * r + 2 := by dsimp only [r]; omega
  have hc₀_canon : QClause.eval c₀ (kbkfPlay n β (kbkfCanonU β)) = true := by
    rcases ih2 with ht | hall₀
    · exact ht
    · exfalso; apply hno_full₀
      intro m hm
      rcases hall₀ m hm with hfm | hum
      · exfalso
        have hqf : quantOf (kbkfPCNF n).qprefix (3 * n + 2 + m) = some .exist := by
          dsimp only [kbkfPCNF]; rw [quantOf_kbkfPrefix (by omega), decide_eq_false (by omega)]; rfl
        rcases hlev _ hfm with hnot | hlt_lev
        · rw [hqf] at hnot; cases hnot
        · dsimp only at hlt_lev
          rw [levelOf_of_prefixVars_eq_range hvars (v := 3 * n + 2 + m) (by omega),
              levelOf_of_prefixVars_eq_range hvars (v := uRed) (by omega)] at hlt_lev
          omega
      · exact hum
  intro α
  let bBad := !decide (({ var := uRed, sign := true } : QLit) ∈ c₀)
  let α' := updateAssign α uRed bBad
  have hc₀_sat : QClause.eval c₀ (kbkfPlay n β α') = true := by
    by_cases hex_d : (List.range n).any (fun k => α' (3 * k + 2) != OracleCircuit.lookup β k) = true
    · obtain ⟨k, hk_r, hk_ne⟩ := List.any_eq_true.mp hex_d
      refine ih1 α' ⟨k, List.mem_range.mp hk_r, fun heq => ?_⟩
      rw [heq, bne_self_eq_false] at hk_ne; cases hk_ne
    · have hag : ∀ k < n, α' (3 * k + 2) = OracleCircuit.lookup β k := by
        intro k hk
        cases hb : (α' (3 * k + 2) != OracleCircuit.lookup β k)
        · cases h1 : α' (3 * k + 2) <;> cases h2 : OracleCircuit.lookup β k <;>
            rw [h1, h2] at hb <;> first | rfl | cases hb
        · exact False.elim (hex_d (List.any_eq_true.mpr ⟨k, List.mem_range.mpr hk, hb⟩))
      rwa [kbkfPlay_eq_canon_of_agree n β hag]
  obtain ⟨l, hl_c₀, hl_ev⟩ := (QClause.eval_eq_true_iff c₀ _).mp hc₀_sat
  have hlu_ne : l.var ≠ uRed := by
    intro heq
    rcases l with ⟨lv, ls⟩; dsimp only at heq; subst heq
    have hplay_u : kbkfPlay n β α' lv = bBad := by
      simp only [kbkfPlay, hu_form.1, ↓reduceIte, hu_form.2,
        show (2 == 0) = false from rfl, show (2 == 1) = false from rfl, Bool.false_eq_true,
        α', updateAssign_self]
    dsimp only [QLit.eval] at hl_ev; rw [hplay_u] at hl_ev
    by_cases hpos : ({ var := lv, sign := true } : QLit) ∈ c₀
    · simp only [bBad, decide_eq_true hpos, Bool.not_true] at hl_ev
      cases ls
      · exact nonTaut_no_complementary hc₀_nt hpos hl_c₀
      · cases hl_ev
    · simp only [bBad, decide_eq_false hpos, Bool.not_false] at hl_ev
      cases ls
      · cases hl_ev
      · exact hpos hl_c₀
  have hl_c : l ∈ c := (hc₀_sub l hl_c₀).resolve_left hlu_ne
  refine (QClause.eval_eq_true_iff c _).mpr ⟨l, hl_c, ?_⟩
  have hl_bound : l.var < 4 * n + 2 := List.mem_range.mp (hvars ▸ hc₀_wf l hl_c₀)
  have hplay_same : kbkfPlay n β α' l.var = kbkfPlay n β α l.var := by
    dsimp only [α']; rw [huRed_eq]
    refine kbkfPlay_update_u hr_lt β α bBad ?_
    by_cases hql : quantOf (kbkfPCNF n).qprefix l.var = some .exist
    · rcases hlev l hl_c₀ with hnot | hlt_lev
      · rw [hql] at hnot; cases hnot
      · rw [levelOf_of_prefixVars_eq_range hvars (v := l.var) hl_bound,
            levelOf_of_prefixVars_eq_range hvars (v := uRed) (by omega), huRed_eq] at hlt_lev
        exact Or.inl hlt_lev
    · dsimp only [kbkfPCNF] at hql; rw [quantOf_kbkfPrefix hl_bound] at hql
      cases hcond : (decide (l.var < 3 * n) && (l.var % 3 == 2))
      · rw [hcond] at hql; exact False.elim (hql rfl)
      · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hcond
        exact Or.inr ⟨of_decide_eq_true h1, eq_of_beq h2, huRed_eq ▸ hlu_ne⟩
  dsimp only [QLit.eval] at hl_ev ⊢
  rwa [← hplay_same]

private theorem kbkf_qres_good {n : Nat} (π : QResProof (kbkfPCNF n)) (β : OracleCircuit.Word)
    (hno_full : ∀ (j : Nat) (hj : j < π.steps.length),
      ¬(∀ m < n, ({ var := 3 * m + 2, sign := !(OracleCircuit.lookup β m) } : QLit) ∈
        (π.steps[j]'hj).clause)) :
    ∀ (j : Nat) (hj : j < π.steps.length),
      let C := (π.steps[j]'hj).clause
      (∀ α : QAssign, (∃ k < n, α (3 * k + 2) ≠ OracleCircuit.lookup β k) →
        QClause.eval C (kbkfPlay n β α) = true) ∧
      (QClause.eval C (kbkfPlay n β (kbkfCanonU β)) = true ∨
        ∀ m < n, ({ var := 3 * n + 2 + m, sign := true } : QLit) ∈ C ∨
          ({ var := 3 * m + 2, sign := !(OracleCircuit.lookup β m) } : QLit) ∈ C) := by
  have hsteps := qbfStepsValid_indexed (prev := []) (fun _ h => by cases h) π.valid
  simp only [List.nil_append] at hsteps
  have hneg_f := kbkf_qres_neg_f_has_u π
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
      intro hj
      obtain ⟨hvj, _, _⟩ := hsteps j hj
      let prevJ := (π.steps.take j).map QBFResStep.clause
      change (π.steps[j]'hj).isValid false (kbkfPCNF n) prevJ = true at hvj
      cases hsj : π.steps[j]'hj with
      | axiomClause c =>
          rw [hsj] at hvj
          dsimp only [QBFResStep.clause]
          have hc_in : c ∈ kbkfMatrix n := of_decide_eq_true (Bool.and_eq_true_iff.mp hvj).1
          rcases kbkf_axiom_eval_play (β := β) hc_in with rfl | hall
          · refine ⟨fun α ⟨k, hk, hne⟩ => ?_,
              Or.inr fun m hm => Or.inl (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩))⟩
            refine (QClause.eval_eq_true_iff _ _).mpr ⟨⟨3 * n, false⟩, List.mem_cons_self, ?_⟩
            have hall_f : kbkfAllMatch β α n = false :=
              list_all_eq_false_iff.mpr ⟨k, List.mem_range.mpr hk, beq_false_of_ne hne⟩
            simp only [QLit.eval, kbkfPlay, Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true, hall_f]
          · exact ⟨fun α _ => hall α, Or.inl (hall _)⟩
      | resolve piv iL iR c =>
          rw [hsj] at hvj
          dsimp only [QBFResStep.isValid, QBFResStep.clause] at hvj ⊢
          rcases hL : prevJ[iL]? with _ | cL <;> rw [hL] at hvj
          · cases hvj
          · rcases hR : prevJ[iR]? with _ | cR <;> rw [hR] at hvj
            · cases hvj
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
                decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hvj
              obtain ⟨⟨⟨⟨⟨⟨hpiv_ex, _⟩, hmR_piv⟩, hsL⟩, hsR⟩, _⟩, _⟩ := hvj
              have hiL_lt : iL < j := by
                have := (List.getElem?_eq_some_iff.mp hL).1
                simp only [prevJ, List.length_map, List.length_take] at this; omega
              have hiR_lt : iR < j := by
                have := (List.getElem?_eq_some_iff.mp hR).1
                simp only [prevJ, List.length_map, List.length_take] at this; omega
              have hcL_eq : (π.steps[iL]'(by omega)).clause = cL := by
                simpa only [prevJ, List.getElem_map, List.getElem_take] using (List.getElem?_eq_some_iff.mp hL).2
              have hcR_eq : (π.steps[iR]'(by omega)).clause = cR := by
                simpa only [prevJ, List.getElem_map, List.getElem_take] using (List.getElem?_eq_some_iff.mp hR).2
              have ihL := ih iL hiL_lt (by omega); rw [hcL_eq] at ihL
              have ihR := ih iR hiR_lt (by omega); rw [hcR_eq] at ihR
              have hres_sat : ∀ A : QAssign,
                  QClause.eval cL A = true → QClause.eval cR A = true → QClause.eval c A = true := by
                intro A hsatL hsatR
                cases hpv : A piv
                · obtain ⟨l, hl, hev⟩ := (QClause.eval_eq_true_iff cL A).mp hsatL
                  rcases hsL l hl with rfl | hinc
                  · simp only [QLit.eval, hpv] at hev; cases hev
                  · exact (QClause.eval_eq_true_iff c A).mpr ⟨l, hinc, hev⟩
                · obtain ⟨l, hl, hev⟩ := (QClause.eval_eq_true_iff cR A).mp hsatR
                  rcases hsR l hl with rfl | hinc
                  · simp only [QLit.eval, hpv] at hev; cases hev
                  · exact (QClause.eval_eq_true_iff c A).mpr ⟨l, hinc, hev⟩
              refine ⟨fun α hdiff => hres_sat _ (ihL.1 α hdiff) (ihR.1 α hdiff), ?_⟩
              let Aβ := kbkfPlay n β (kbkfCanonU β)
              cases hevC : QClause.eval c Aβ with
              | true => exact Or.inl rfl
              | false =>
                  refine Or.inr fun m hm => ?_
                  have hpiv_ne_u : piv ≠ 3 * m + 2 := fun heq => by
                    subst heq; dsimp only [kbkfPCNF] at hpiv_ex
                    rw [quantOf_kbkfPrefix (by omega), decide_eq_true (by omega),
                      show (3 * m + 2) % 3 = 2 from by omega] at hpiv_ex
                    cases hpiv_ex
                  by_cases hpiv_fm : piv = 3 * n + 2 + m
                  · subst hpiv_fm
                    have hu_cR := hneg_f iR (by omega) m hm (hcR_eq.symm ▸ hmR_piv)
                    rw [hcR_eq] at hu_cR
                    have hu_c : ({ var := 3 * m + 2, sign := true } : QLit) ∈ c ∨
                        ({ var := 3 * m + 2, sign := false } : QLit) ∈ c := by
                      rcases hu_cR with h1 | h2
                      · exact Or.inl ((hsR _ h1).resolve_left fun h => hpiv_ne_u (congrArg QLit.var h).symm)
                      · exact Or.inr ((hsR _ h2).resolve_left fun h => hpiv_ne_u (congrArg QLit.var h).symm)
                    have hAβ_u : Aβ (3 * m + 2) = OracleCircuit.lookup β m := by
                      simp only [Aβ, kbkfPlay, show 3 * m + 2 < 3 * n from by omega, ↓reduceIte,
                        show (3 * m + 2) % 3 = 2 from by omega, show (2 == 0) = false from rfl,
                        show (2 == 1) = false from rfl, Bool.false_eq_true, kbkfCanonU,
                        show (3 * m + 2) / 3 = m from by omega]
                    have hnot_match : ({ var := 3 * m + 2, sign := OracleCircuit.lookup β m } : QLit) ∉ c := by
                      intro hm_in
                      have hT : QClause.eval c Aβ = true :=
                        (QClause.eval_eq_true_iff c Aβ).mpr
                          ⟨_, hm_in, by simp only [QLit.eval, hAβ_u, beq_self_eq_true]⟩
                      rw [hT] at hevC; cases hevC
                    cases hbm : OracleCircuit.lookup β m <;> rw [hbm] at hnot_match
                    · exact Or.inr (hu_c.elim id fun hf => False.elim (hnot_match hf))
                    · exact Or.inr (hu_c.elim (fun ht => False.elim (hnot_match ht)) id)
                  · cases hpv : Aβ piv
                    · have hcL_f : QClause.eval cL Aβ = false := by
                        cases he : QClause.eval cL Aβ with
                        | false => rfl
                        | true =>
                            obtain ⟨l, hl, hle⟩ := (QClause.eval_eq_true_iff cL Aβ).mp he
                            rcases hsL l hl with rfl | hinc
                            · simp only [QLit.eval, hpv] at hle; cases hle
                            · rw [(QClause.eval_eq_true_iff c Aβ).mpr ⟨l, hinc, hle⟩] at hevC; cases hevC
                      rcases ihL.2 with ht | hallL
                      · rw [ht] at hcL_f; cases hcL_f
                      · rcases hallL m hm with hfm | hum
                        · exact Or.inl ((hsL _ hfm).resolve_left fun h => hpiv_fm (congrArg QLit.var h).symm)
                        · exact Or.inr ((hsL _ hum).resolve_left fun h => hpiv_ne_u (congrArg QLit.var h).symm)
                    · have hcR_f : QClause.eval cR Aβ = false := by
                        cases he : QClause.eval cR Aβ with
                        | false => rfl
                        | true =>
                            obtain ⟨l, hl, hle⟩ := (QClause.eval_eq_true_iff cR Aβ).mp he
                            rcases hsR l hl with rfl | hinc
                            · simp only [QLit.eval, hpv] at hle; cases hle
                            · rw [(QClause.eval_eq_true_iff c Aβ).mpr ⟨l, hinc, hle⟩] at hevC; cases hevC
                      rcases ihR.2 with ht | hallR
                      · rw [ht] at hcR_f; cases hcR_f
                      · rcases hallR m hm with hfm | hum
                        · exact Or.inl ((hsR _ hfm).resolve_left fun h => hpiv_fm (congrArg QLit.var h).symm)
                        · exact Or.inr ((hsR _ hum).resolve_left fun h => hpiv_ne_u (congrArg QLit.var h).symm)
      | univRed uRed idx c =>
          rw [hsj] at hvj
          dsimp only [QBFResStep.isValid, QBFResStep.clause] at hvj ⊢
          rcases hget : prevJ[idx]? with _ | c₀ <;> rw [hget] at hvj
          · cases hvj
          · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
              Bool.not_eq_true', decide_eq_true_eq] at hvj
            obtain ⟨⟨⟨⟨hu_u, hlev⟩, hc₀_sub⟩, _⟩, _⟩ := hvj
            have hidx_lt : idx < j := by
              have := (List.getElem?_eq_some_iff.mp hget).1
              simp only [prevJ, List.length_map, List.length_take] at this; omega
            have hc₀_eq : (π.steps[idx]'(by omega)).clause = c₀ := by
              simpa only [prevJ, List.getElem_map, List.getElem_take] using (List.getElem?_eq_some_iff.mp hget).2
            obtain ⟨_, hc₀_nt, hc₀_wf⟩ := hsteps idx (by omega)
            rw [hc₀_eq] at hc₀_nt hc₀_wf
            have ihIdx := ih idx hidx_lt (by omega); rw [hc₀_eq] at ihIdx
            have hnf₀ := hno_full idx (by omega); rw [hc₀_eq] at hnf₀
            have hall_sat := kbkf_qres_good_univRed hu_u hlev hc₀_sub hc₀_nt hc₀_wf hnf₀ ihIdx.1 ihIdx.2
            exact ⟨fun α _ => hall_sat α, Or.inl (hall_sat _)⟩

/-- **Unconditional `2 ^ n` Lower Bound for `Q-Res` on `KBKF_n`:**
Every `QResProof (kbkfPCNF n)` requires at least `2 ^ n` steps. -/
theorem qres_kbkf_exp_lower_bound (n : Nat) (π : QResProof (kbkfPCNF n)) : 2 ^ n ≤ π.size := by
  by_cases hn0 : n = 0
  · subst hn0; exact π.one_le_size
  · have hn : 1 ≤ n := by omega
    have hsteps := qbfStepsValid_indexed (prev := []) (fun _ h => by cases h) π.valid
    simp only [List.nil_append] at hsteps
    let stepCl (j : Nat) : QClause := (π.steps.map QBFResStep.clause).getD j []
    have hstepCl : ∀ (j : Nat) (hj : j < π.steps.length), stepCl j = (π.steps[j]'hj).clause := fun j hj => by
      simp only [stepCl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
        Option.map_some, Option.getD_some]
    have hex_step : ∀ β ∈ wordsOfLen n, ∃ j < π.steps.length,
        ∀ m < n, ({ var := 3 * m + 2, sign := !(OracleCircuit.lookup β m) } : QLit) ∈ stepCl j := by
      intro β _
      by_cases hex : (List.range π.steps.length).any (fun j =>
          (List.range n).all fun m =>
            decide (({ var := 3 * m + 2, sign := !(OracleCircuit.lookup β m) } : QLit) ∈ stepCl j)) = true
      · obtain ⟨j, hj_r, hj_ok⟩ := List.any_eq_true.mp hex
        exact ⟨j, List.mem_range.mp hj_r,
          fun m hm => of_decide_eq_true (List.all_eq_true.mp hj_ok m (List.mem_range.mpr hm))⟩
      · exfalso
        have hno_full : ∀ (j : Nat) (hj : j < π.steps.length),
            ¬(∀ m < n, ({ var := 3 * m + 2, sign := !(OracleCircuit.lookup β m) } : QLit) ∈
              (π.steps[j]'hj).clause) := by
          intro j hj hall
          apply hex; refine List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, List.all_eq_true.mpr fun m hm => ?_⟩
          rw [hstepCl j hj]; exact decide_eq_true (hall m (List.mem_range.mp hm))
        have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
        have hlast_lt : π.steps.length - 1 < π.steps.length := Nat.sub_lt hpos Nat.one_pos
        have hgood := (kbkf_qres_good π β hno_full (π.steps.length - 1) hlast_lt).1
          (fun _ => !(OracleCircuit.lookup β 0))
          ⟨0, hn, by cases OracleCircuit.lookup β 0 <;> decide⟩
        have hnil : (π.steps[π.steps.length - 1]'hlast_lt).clause = [] := by
          rw [← List.getLast_eq_getElem π.nonempty]; exact π.last_nil
        rw [hnil] at hgood; cases hgood
    let ws := wordsOfLen n
    let matchJ (idx : Fin ws.length) (j : Nat) : Bool :=
      (List.range n).all fun m =>
        decide (({ var := 3 * m + 2, sign := !(OracleCircuit.lookup (ws[idx.val]'idx.isLt) m) } : QLit) ∈ stepCl j)
    let pickJ (idx : Fin ws.length) : Nat := ((List.range π.steps.length).find? (matchJ idx)).getD 0
    have hpick : ∀ idx : Fin ws.length,
        pickJ idx < π.steps.length ∧
        ∀ m < n, ({ var := 3 * m + 2, sign := !(OracleCircuit.lookup (ws[idx.val]'idx.isLt) m) } : QLit) ∈
          stepCl (pickJ idx) := by
      intro idx
      obtain ⟨j₀, hj₀_lt, hj₀_ok⟩ := hex_step (ws[idx.val]'idx.isLt) (List.getElem_mem idx.isLt)
      rcases hf : (List.range π.steps.length).find? (matchJ idx) with _ | jFound
      · exfalso; refine (List.find?_eq_none.mp hf) j₀ (List.mem_range.mpr hj₀_lt) ?_
        exact List.all_eq_true.mpr fun m hm => decide_eq_true (hj₀_ok m (List.mem_range.mp hm))
      · have hp : pickJ idx = jFound := by dsimp only [pickJ]; rw [hf]; rfl
        rw [hp]
        exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hf),
          fun m hm => of_decide_eq_true
            (List.all_eq_true.mp (List.find?_some (p := matchJ idx) hf) m (List.mem_range.mpr hm))⟩
    have hle : ws.length ≤ π.steps.length := by
      refine inj_fin_le pickJ (fun idx => (hpick idx).1) fun idx₁ idx₂ heq => ?_
      have hweq : ws[idx₁.val]'idx₁.isLt = ws[idx₂.val]'idx₂.isLt := by
        rw [← map_wordToQAssign_full (List.getElem_mem idx₁.isLt),
            ← map_wordToQAssign_full (List.getElem_mem idx₂.isLt)]
        refine List.map_congr_left fun m hm => ?_
        have hm_lt := List.mem_range.mp hm
        have h1 := (hpick idx₁).2 m hm_lt
        have h2 := (hpick idx₂).2 m hm_lt
        rw [heq, hstepCl _ (hpick idx₂).1] at h1
        rw [hstepCl _ (hpick idx₂).1] at h2
        have hnt := (hsteps (pickJ idx₂) (hpick idx₂).1).2.1
        dsimp only [wordToQAssign]
        cases hb1 : OracleCircuit.lookup (ws[idx₁.val]'idx₁.isLt) m <;>
          cases hb2 : OracleCircuit.lookup (ws[idx₂.val]'idx₂.isLt) m
        · rfl
        · rw [hb1] at h1; rw [hb2] at h2; exact False.elim (nonTaut_no_complementary hnt h1 h2)
        · rw [hb1] at h1; rw [hb2] at h2; exact False.elim (nonTaut_no_complementary hnt h2 h1)
        · rfl
      exact Fin.ext ((List.Nodup.getElem_inj_iff (wordsOfLen_nodup n)).mp hweq)
    have hws_len : ws.length = 2 ^ n := wordsOfLen_length n
    dsimp only [QResProof.size]; omega

/-- **Unconditional Exponential Separation Between `QU-Res` and `Q-Res`:**
`Q-Res ≤_p QU-Res` (`π.toQURes.size = π.size`), whereas on `kbkfPCNF n`, `QU-Res` has `O(n)`
refutations (`≤ 13 * n + 5`) and `Q-Res` requires `≥ 2 ^ n` steps (`QU-Res ≰_p Q-Res`). -/
theorem qres_exp_separates_from_qures :
    (∀ (Φ : PCNF) (π : QResProof Φ), π.toQURes.size = π.size) ∧
    (∀ n : Nat, ∃ π : QUResProof (kbkfPCNF n), π.size ≤ 13 * n + 5) ∧
    (∀ n : Nat, ∀ π : QResProof (kbkfPCNF n), 2 ^ n ≤ π.size) :=
  ⟨fun _ π => qres_simulates_in_qures π, qures_kbkf_poly_refutation, qres_kbkf_exp_lower_bound⟩

/-! ## Section 4: Theorem 4 — `SelfReduciblePSPACE` (`TQBF`), `SplitCNF` Interpolation, & Synthesis -/

/-- Map a `Prefix` to `SelfReduciblePSPACE`'s Boolean quantifier list (`true` = `∃`, `false` = `∀`). -/
abbrev prefixToBool (P : Prefix) : List Bool :=
  P.map fun p => p.1 == .exist

private def prefixEnv : (P : Prefix) → QAssign → Assignment (prefixToBool P).length → QAssign
  | [], out, _ => out
  | (_, w) :: rest, out, τ =>
      prefixEnv rest (updateAssign out w (τ ⟨0, Nat.succ_pos _⟩)) (fun j => τ j.succ)

private theorem prefixEnv_not_mem : ∀ (P : Prefix) {v : Nat}, v ∉ prefixVars P →
    ∀ (out : QAssign) (τ : Assignment (prefixToBool P).length), prefixEnv P out τ v = out v
  | [], _, _, _, _ => rfl
  | (_, w) :: rest, v, hnin, out, τ => by
      have hvw : v ≠ w := fun h => hnin (h ▸ List.mem_cons_self)
      have hrest : v ∉ prefixVars rest := fun hm => hnin (List.mem_cons_of_mem _ hm)
      dsimp only [prefixEnv]
      rw [prefixEnv_not_mem rest hrest, updateAssign_ne _ hvw]

private def compileQLit (P : Prefix) (out : QAssign) (l : QLit) : Formula (prefixToBool P).length :=
  if h : levelOf P l.var < (prefixToBool P).length then
    if l.sign then .var ⟨levelOf P l.var, h⟩ else .neg (.var ⟨levelOf P l.var, h⟩)
  else
    if out l.var == l.sign then .neg .falsum else .falsum

private theorem compileQLit_eval : ∀ (P : Prefix), (prefixVars P).Nodup →
    ∀ (out : QAssign) (l : QLit) (τ : Assignment (prefixToBool P).length),
      (compileQLit P out l).eval τ = l.eval (prefixEnv P out τ)
  | [], _, out, l, _ => by
      have h0 : ¬(levelOf [] l.var < (prefixToBool []).length) := Nat.not_lt_zero _
      simp only [compileQLit, prefixEnv, QLit.eval, h0, ↓reduceDIte]
      cases out l.var == l.sign <;> rfl
  | (q, w) :: rest, hnd, out, l, τ => by
      obtain ⟨hw_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      let b0 := τ ⟨0, Nat.succ_pos _⟩
      let τ' : Assignment (prefixToBool rest).length := fun j => τ j.succ
      by_cases hlw : l.var = w
      · have hlev0 : levelOf ((q, w) :: rest) l.var = 0 := by simp only [levelOf, hlw, ↓reduceIte]
        have hlt0 : levelOf ((q, w) :: rest) l.var < (prefixToBool ((q, w) :: rest)).length := by
          rw [hlev0]; exact Nat.succ_pos _
        have henv : prefixEnv ((q, w) :: rest) out τ l.var = b0 := by
          dsimp only [prefixEnv, b0]
          rw [hlw, prefixEnv_not_mem rest hw_nin, updateAssign_self]
        dsimp only [compileQLit, QLit.eval]
        simp only [hlt0, ↓reduceDIte, henv]
        have hfin0 : (⟨levelOf ((q, w) :: rest) l.var, hlt0⟩ :
            Fin (prefixToBool ((q, w) :: rest)).length) = ⟨0, Nat.succ_pos _⟩ :=
          Fin.ext hlev0
        cases l.sign <;> simp only [↓reduceIte, Bool.false_eq_true, Formula.eval, hfin0] <;>
          (dsimp only [b0]; cases τ ⟨0, Nat.succ_pos _⟩ <;> rfl)
      · have hlev_s : levelOf ((q, w) :: rest) l.var = 1 + levelOf rest l.var := by
          simp only [levelOf, hlw, ↓reduceIte]
        have hlen_s : (prefixToBool ((q, w) :: rest)).length = (prefixToBool rest).length + 1 := rfl
        have hih := compileQLit_eval rest hrest_nd (updateAssign out w b0) l τ'
        dsimp only [prefixEnv]
        rw [← hih]
        by_cases hlt : levelOf rest l.var < (prefixToBool rest).length
        · have hlt1 : levelOf ((q, w) :: rest) l.var < (prefixToBool ((q, w) :: rest)).length := by omega
          have hfin_eq : (⟨levelOf ((q, w) :: rest) l.var, hlt1⟩ :
              Fin (prefixToBool ((q, w) :: rest)).length) = (⟨levelOf rest l.var, hlt⟩ : Fin _).succ := by
            apply Fin.ext; dsimp only [Fin.val_succ]; omega
          dsimp only [compileQLit]
          simp only [hlt1, hlt, ↓reduceDIte]
          cases l.sign <;> simp only [↓reduceIte, Bool.false_eq_true, Formula.eval, hfin_eq, τ']
        · have hnlt1 : ¬(levelOf ((q, w) :: rest) l.var < (prefixToBool ((q, w) :: rest)).length) := by omega
          dsimp only [compileQLit]
          simp only [hnlt1, hlt, ↓reduceDIte, updateAssign_ne _ hlw]
          cases out l.var == l.sign <;> rfl

private def compileQClause (P : Prefix) (out : QAssign) (c : QClause) :
    Formula (prefixToBool P).length :=
  c.foldr (fun l acc => Formula.neg (Formula.conj (Formula.neg (compileQLit P out l)) (Formula.neg acc)))
    Formula.falsum

private def compileQMatrix (P : Prefix) (out : QAssign) (matrix : List QClause) :
    Formula (prefixToBool P).length :=
  matrix.foldr (fun c acc => Formula.conj (compileQClause P out c) acc)
    (Formula.neg Formula.falsum)

private theorem compilePrefixFormula_eval (P : Prefix) (hnd : (prefixVars P).Nodup)
    (matrix : List QClause) (out : QAssign) (τ : Assignment (prefixToBool P).length) :
    (compileQMatrix P out matrix).eval τ = evalMatrix matrix (prefixEnv P out τ) := by
  have hcl : ∀ c : QClause, (compileQClause P out c).eval τ = c.eval (prefixEnv P out τ) := by
    intro c; induction c with
    | nil => rfl
    | cons l ls ih =>
        dsimp only [compileQClause] at ih ⊢
        simp only [List.foldr_cons, Formula.eval, compileQLit_eval P hnd out l τ, ih]
        dsimp only [QClause.eval]; simp only [List.any_cons]
        cases l.eval (prefixEnv P out τ) <;> cases ls.any (fun l' => l'.eval (prefixEnv P out τ)) <;> rfl
  induction matrix with
  | nil => rfl
  | cons c cs ih =>
      dsimp only [compileQMatrix, evalMatrix] at ih ⊢
      simp only [List.foldr_cons, List.all_cons, Formula.eval, hcl c, ih]

private theorem evalQBF_congr : ∀ (qs : List Bool) {f₁ f₂ : Formula qs.length},
    (∀ τ : Assignment qs.length, f₁.eval τ = f₂.eval τ) → evalQBF qs f₁ = evalQBF qs f₂
  | [], _, _, h => h Fin.elim0
  | b :: qs, f₁, f₂, h => by
      have h0 : evalQBF qs (f₁.restrict false) = evalQBF qs (f₂.restrict false) :=
        evalQBF_congr qs fun τ => by rw [Formula.eval_restrict, Formula.eval_restrict, h]
      have h1 : evalQBF qs (f₁.restrict true) = evalQBF qs (f₂.restrict true) :=
        evalQBF_congr qs fun τ => by rw [Formula.eval_restrict, Formula.eval_restrict, h]
      cases b <;> simp only [evalQBF, h0, h1]

/-- Compile any closed `PCNF` `Φ` into `SelfReduciblePSPACE`'s `(qs : List Bool) × Formula qs.length`. -/
def pcnfToQBF (Φ : PCNF) : (qs : List Bool) × Formula qs.length :=
  ⟨prefixToBool Φ.qprefix, compileQMatrix Φ.qprefix (fun _ => false) Φ.matrix⟩

/-- **Exact `PCNF` ↔ `SelfReduciblePSPACE.evalQBF` Semantic Equivalence (`[propext, Quot.sound]`):**
Evaluating `pcnfToQBF Φ` via `SelfReduciblePSPACE.evalQBF` equals `evalPCNF Φ` identically. -/
theorem pcnfToQBF_eval_eq (Φ : PCNF) :
    evalQBF (pcnfToQBF Φ).1 (pcnfToQBF Φ).2 = evalPCNF Φ := by
  suffices h : ∀ (P : Prefix), (prefixVars P).Nodup → ∀ (out : QAssign),
      evalQBF (prefixToBool P) (compileQMatrix P out Φ.matrix) =
      evalPrefixAux P Φ.matrix out from
    h Φ.qprefix Φ.wf_prefix (fun _ => false)
  intro P hnd out
  induction P generalizing out with
  | nil => exact compilePrefixFormula_eval [] List.nodup_nil Φ.matrix out Fin.elim0
  | cons hd rest ih =>
      obtain ⟨_, hrest_nd⟩ := List.nodup_cons.mp hnd
      rcases hd with ⟨q, w⟩
      have hsub : ∀ (b : Bool) (τ' : Assignment (prefixToBool rest).length),
          ((compileQMatrix ((q, w) :: rest) out Φ.matrix).restrict b).eval τ' =
          (compileQMatrix rest (updateAssign out w b) Φ.matrix).eval τ' := by
        intro b τ'
        rw [Formula.eval_restrict, compilePrefixFormula_eval ((q, w) :: rest) hnd Φ.matrix out (extend b τ'),
            compilePrefixFormula_eval rest hrest_nd Φ.matrix (updateAssign out w b) τ']
        rfl
      cases q
      · change evalQBF (true :: prefixToBool rest) _ = _
        simp only [evalQBF, evalPrefixAux]
        rw [evalQBF_congr (prefixToBool rest) (hsub false), evalQBF_congr (prefixToBool rest) (hsub true),
            ih hrest_nd (updateAssign out w false), ih hrest_nd (updateAssign out w true)]
      · change evalQBF (false :: prefixToBool rest) _ = _
        simp only [evalQBF, evalPrefixAux]
        rw [evalQBF_congr (prefixToBool rest) (hsub false), evalQBF_congr (prefixToBool rest) (hsub true),
            ih hrest_nd (updateAssign out w false), ih hrest_nd (updateAssign out w true)]

/-- **Exact `PCNF` → `SelfReduciblePSPACE.qbfWord` (`TQBF`) Codec Bridge:**
Every closed `PCNF` `Φ` encodes into a raw binary word whose `qbfWord` membership equals `evalPCNF Φ`. -/
theorem qbfWord_encodePCNF_eq_evalPCNF (Φ : PCNF) :
    qbfWord (encodeQBF (pcnfToQBF Φ).1 (pcnfToQBF Φ).2) = evalPCNF Φ := by
  rw [qbfWord_encode_eq_evalQBF, pcnfToQBF_eval_eq]

/-! ### `SplitCNF` ↔ Single-Universal `Σ_3` QBF & `InterpCircuit` Strategy Extraction -/

private def splitClauseToQClause {m : Nat} (c : PigeonholeTreeResolution.Clause m) : QClause :=
  c.map fun lt => ⟨lt.var.val, lt.sign⟩

private theorem splitClauseToQClause_eval {m : Nat} (c : PigeonholeTreeResolution.Clause m)
    (σ : Assignment m) (a : QAssign) (hag : ∀ k : Fin m, a k.val = σ k) :
    QClause.eval (splitClauseToQClause c) a = PigeonholeTreeResolution.Clause.eval c σ := by
  induction c with
  | nil => rfl
  | cons lt ls ih =>
      simp only [splitClauseToQClause, List.map_cons, QClause.eval, List.any_cons, QLit.eval,
        PigeonholeTreeResolution.Clause.eval_cons, PigeonholeTreeResolution.Lit.eval, hag lt.var]
      exact congrArg (_ || ·) ih

/-- Lift a Pudlák–Krajíček `SplitCNF nA nB nZ` (`A(x, z) ∧ B(y, z)`) to a closed `Σ_3` `PCNF`
`∃ z_0..z_{nZ-1} ∀ u ∃ x_0..x_{nA-1}, y_0..y_{nB-1}` (`u = true` activates `A`; `u = false` activates `B`). -/
def splitToSigma3PCNF {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) : PCNF where
  qprefix :=
    ((List.range nZ).map fun i => (.exist, nA + nB + i)) ++
    [(.univ, nA + nB + nZ)] ++
    (List.range (nA + nB)).map (Quant.exist, ·)
  matrix :=
    (S.clausesA.map fun c => ⟨nA + nB + nZ, false⟩ :: splitClauseToQClause c) ++
    (S.clausesB.map fun c => ⟨nA + nB + nZ, true⟩ :: splitClauseToQClause c)
  wf_prefix := by
    let pZ := (List.range nZ).map (nA + nB + ·)
    let pXY := List.range (nA + nB)
    have hmap : ((((List.range nZ).map fun i => (Quant.exist, nA + nB + i)) ++
        [(Quant.univ, nA + nB + nZ)] ++
        (List.range (nA + nB)).map (Quant.exist, ·)).map Prod.snd) =
        (pZ ++ [nA + nB + nZ]) ++ pXY := by
      simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
        List.map_id', pZ, pXY]
    rw [hmap]
    have hZ_nd : pZ.Nodup := nodup_map_of_inj List.nodup_range fun a b h => by omega
    have hZu_nd : (pZ ++ [nA + nB + nZ]).Nodup := List.nodup_append.mpr ⟨hZ_nd, List.nodup_singleton _,
      fun a ha b hb _ => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha; obtain rfl := List.mem_singleton.mp hb
                            have := List.mem_range.mp hi; omega⟩
    refine List.nodup_append.mpr ⟨hZu_nd, List.nodup_range, fun a ha b hb _ => ?_⟩
    have hb_lt := List.mem_range.mp hb
    rcases List.mem_append.mp ha with haZ | hau
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp haZ; omega
    · obtain rfl := List.mem_singleton.mp hau; omega
  wf_matrix := by
    intro qc hqc l hl
    have hvar_in : ∀ v ≤ nA + nB + nZ, v ∈
        ((((List.range nZ).map fun i => (Quant.exist, nA + nB + i)) ++
          [(Quant.univ, nA + nB + nZ)] ++
          (List.range (nA + nB)).map (Quant.exist, ·)).map Prod.snd) := by
      intro v hv
      simp only [List.map_append, List.map_cons, List.map_nil, List.map_map, Function.comp_def, List.map_id']
      by_cases h1 : v < nA + nB
      · exact List.mem_append_right _ (List.mem_range.mpr h1)
      · apply List.mem_append_left
        by_cases h2 : v < nA + nB + nZ
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨v - (nA + nB), List.mem_range.mpr (by omega), by omega⟩)
        · have heq : v = nA + nB + nZ := by omega
          subst heq; exact List.mem_append_right _ List.mem_cons_self
    apply hvar_in
    rcases List.mem_append.mp hqc with hA | hB
    · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hA
      rcases List.mem_cons.mp hl with rfl | hcl
      · dsimp only; omega
      · obtain ⟨lt, _, rfl⟩ := List.mem_map.mp hcl; dsimp only; have := lt.var.isLt; omega
    · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hB
      rcases List.mem_cons.mp hl with rfl | hcl
      · dsimp only; omega
      · obtain ⟨lt, _, rfl⟩ := List.mem_map.mp hcl; dsimp only; have := lt.var.isLt; omega

/-- **Propositional Feasible Interpolation ↔ `Σ_3` Universal Strategy Extraction:**
From any propositional `π : DAGResProof S.toCNF`, Pudlák–Krajíček feasible interpolation
(`extractDAGResInterpolant S π`) produces a well-formed `InterpCircuit nZ` of size `≤ 3 * π.size + 1`
computing a winning `UnivStrategy (splitToSigma3PCNF S)`. -/
theorem splitCNF_interpCircuit_strategy {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (π : DAGResProof S.toCNF) :
    let I := extractDAGResInterpolant S π
    I.WellFormed ∧ I.size ≤ 3 * π.size + 1 ∧
    ∃ U : UnivStrategy (splitToSigma3PCNF S),
      U.falsifies ∧ ∀ e : QAssign, U.resp (nA + nB + nZ) e = I.eval (fun i => e (nA + nB + i.val)) := by
  obtain ⟨hIwf, hIsz, hIA, hIB⟩ := dagRes_feasible_interpolation S π
  let I := extractDAGResInterpolant S π
  let hsp : Sigma3Split (splitToSigma3PCNF S) := {
    varsX := (List.range nZ).map (nA + nB + ·)
    varsU := [nA + nB + nZ]
    varsT := List.range (nA + nB)
    qprefix_eq := by simp only [splitToSigma3PCNF, List.map_map, List.map_singleton]; rfl
  }
  obtain ⟨_, hqX, hqU, hqT, huniv_in_U⟩ := sigma3_var_props hsp
  let U : UnivStrategy (splitToSigma3PCNF S) := {
    resp := fun _ e => I.eval (fun i => e (nA + nB + i.val))
    respects_prefix := by
      intro u hu a₁ a₂ hag
      obtain rfl : u = nA + nB + nZ := List.mem_singleton.mp (huniv_in_U u hu)
      congr 1; funext i
      have hx_in : nA + nB + i.val ∈ hsp.varsX :=
        List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
      apply hag (nA + nB + i.val) (hqX _ hx_in)
      let PX := ((List.range nZ).map fun k => (Quant.exist, nA + nB + k))
      have hPX_vars : prefixVars PX = hsp.varsX := by
        simp only [prefixVars, PX, hsp, List.map_map, Function.comp_def]
      have hin : nA + nB + i.val ∈ prefixVars PX := hPX_vars ▸ hx_in
      have hnin : nA + nB + nZ ∉ prefixVars PX := by
        rw [hPX_vars]; intro hm; obtain ⟨k, hk, heq⟩ := List.mem_map.mp hm
        have := List.mem_range.mp hk; omega
      dsimp only [splitToSigma3PCNF]
      rw [List.append_assoc, levelOf_append_left hin, levelOf_append_right hnin]
      have hlt_len : levelOf PX (nA + nB + i.val) < PX.length := levelOf_lt_length_iff_mem_vars.mpr hin
      omega
  }
  refine ⟨hIwf, hIsz, U, fun e => ?_, fun _ => rfl⟩
  let x : Assignment nA := fun i => e i.val
  let y : Assignment nB := fun i => e (nA + i.val)
  let z : Assignment nZ := fun i => e (nA + nB + i.val)
  have hplay_var : ∀ k : Fin (nA + nB + nZ), U.playAssign e k.val = splitAssign x y z k := by
    intro k
    have hk_ne_u : quantOf (splitToSigma3PCNF S).qprefix k.val ≠ some .univ := by
      intro hqu
      have := List.mem_singleton.mp (huniv_in_U k.val hqu)
      have := k.isLt; omega
    have hplay_e : U.playAssign e k.val = e k.val := by
      dsimp only [UnivStrategy.playAssign]
      simp only [beq_false_of_ne hk_ne_u, Bool.false_eq_true, ↓reduceIte]
    rw [hplay_e]
    dsimp only [splitAssign, x, y, z]
    by_cases h1 : k.val < nA
    · simp only [h1, ↓reduceDIte]
    · by_cases h2 : k.val < nA + nB
      · simp only [h1, h2, ↓reduceDIte, show nA + (k.val - nA) = k.val from by omega]
      · simp only [h1, h2, ↓reduceDIte, show nA + nB + (k.val - (nA + nB)) = k.val from by omega]
  have hplay_u : U.playAssign e (nA + nB + nZ) = I.eval z := by
    dsimp only [UnivStrategy.playAssign]
    rw [(hqU (nA + nB + nZ) List.mem_cons_self).1]
    simp only [beq_self_eq_true, ↓reduceIte, U, z]
  cases hIz : I.eval z with
  | true =>
      have hA_f : S.clausesA.eval (splitAssign x y z) = false := by
        rw [S.evalA_eq]
        cases hAx : S.evalA x z with
        | false => rfl
        | true => have hf := hIA z ⟨x, hAx⟩; rw [hIz] at hf; cases hf
      obtain ⟨c, hc_in, hc_f⟩ := list_all_eq_false_iff.mp hA_f
      refine (evalMatrix_eq_false_iff _ _).mpr ⟨⟨nA + nB + nZ, false⟩ :: splitClauseToQClause c,
        List.mem_append_left _ (List.mem_map.mpr ⟨c, hc_in, rfl⟩), ?_⟩
      dsimp only [QClause.eval]; simp only [List.any_cons, QLit.eval, hplay_u, hIz]
      change (false || QClause.eval (splitClauseToQClause c) (U.playAssign e)) = false
      rw [Bool.false_or, splitClauseToQClause_eval c (splitAssign x y z) (U.playAssign e) hplay_var, hc_f]
  | false =>
      have hB_f : S.clausesB.eval (splitAssign x y z) = false := by
        rw [S.evalB_eq]
        cases hBy : S.evalB y z with
        | false => rfl
        | true => have ht := hIB z ⟨y, hBy⟩; rw [hIz] at ht; cases ht
      obtain ⟨c, hc_in, hc_f⟩ := list_all_eq_false_iff.mp hB_f
      refine (evalMatrix_eq_false_iff _ _).mpr ⟨⟨nA + nB + nZ, true⟩ :: splitClauseToQClause c,
        List.mem_append_right _ (List.mem_map.mpr ⟨c, hc_in, rfl⟩), ?_⟩
      dsimp only [QClause.eval]; simp only [List.any_cons, QLit.eval, hplay_u, hIz]
      change (false || QClause.eval (splitClauseToQClause c) (U.playAssign e)) = false
      rw [Bool.false_or, splitClauseToQClause_eval c (splitAssign x y z) (U.playAssign e) hplay_var, hc_f]

/-- **Grand QBF & Propositional Proof-Complexity Synthesis:**
Unifies `PCNF` ↔ `SelfReduciblePSPACE.qbfWord` (`TQBF`), unconditional soundness and exact
propositional `DAGResProof` embedding of `Q-Res`, `QU-Res`, and `∀Exp+Res`, `AC⁰` & `InterpCircuit`
winning-strategy extraction (`QParity_n` & `SplitCNF`), and unconditional exponential separations
(`Eq_n`, `KBKF_n`: `QU-Res > Q-Res`, and `QParity_n` / `JMS_n`: `Q-Res ⋈ ∀Exp+Res`). -/
theorem qbf_proof_complexity_synthesis :
    -- 1. `PCNF` ↔ `SelfReduciblePSPACE` (`TQBF`) codec & universal strategy duality
    (∀ Φ : PCNF,
      qbfWord (encodeQBF (pcnfToQBF Φ).1 (pcnfToQBF Φ).2) = evalPCNF Φ ∧
      (evalPCNF Φ = false ↔ ∃ S : UnivStrategy Φ, S.falsifies)) ∧
    -- 2. Unconditional soundness & exact purely-existential `DAGResProof` equivalence
    ((∀ Φ : PCNF, (QResProof Φ → evalPCNF Φ = false) ∧
                  (QUResProof Φ → evalPCNF Φ = false) ∧
                  (ForallExpResProof Φ → evalPCNF Φ = false)) ∧
     (∀ (n : Nat) (cnf : PigeonholeTreeResolution.CNF n),
       evalPCNF (embedExistentialCNF cnf) = false ↔ cnf.Unsatisfiable)) ∧
    -- 3. Strategy-extraction lower bounds (`QParity_n`, `QPrefixParity_n`, `Eq_n`) & `SplitCNF` bridge
    ((∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → QResProof (qparityPCNF n)),
       ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k)) ∧
     (∀ n : Nat, ∀ π : ForallExpResProof (qprefixParityPCNF n), 2 ^ n ≤ π.size) ∧
     (∀ n : Nat, (∀ π : QResProof (eqPCNF n), 2 ^ n ≤ π.size) ∧
                 (∀ π : ForallExpResProof (eqPCNF n), 2 ^ n ≤ π.size)) ∧
     (∀ {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (π : DAGResProof S.toCNF),
       let I := extractDAGResInterpolant S π
       I.WellFormed ∧ I.size ≤ 3 * π.size + 1 ∧
       ∃ U : UnivStrategy (splitToSigma3PCNF S), U.falsifies)) ∧
    -- 4. `QU-Res` strictly beats `Q-Res` (`KBKF_n`) & `Q-Res ⋈ ∀Exp+Res` (`QParity_n` & `JMS_n`)
    (((∀ (Φ : PCNF) (π : QResProof Φ), π.toQURes.size = π.size) ∧
      (∀ n : Nat, ∃ π : QUResProof (kbkfPCNF n), π.size ≤ 13 * n + 5) ∧
      (∀ n : Nat, ∀ π : QResProof (kbkfPCNF n), 2 ^ n ≤ π.size)) ∧
     (((∀ n : Nat, 1 ≤ n → ∃ π : ForallExpResProof (qparityPCNF n), π.size ≤ 18 * n + 4) ∧
       (∀ (A k : Nat) (π : (n : Nat) → 1 ≤ n → QResProof (qparityPCNF n)),
         ¬ (∀ n (hn : 1 ≤ n), (π n hn).size ≤ A * (n + 2) ^ k))) ∧
      ((∀ n : Nat, ∃ π : QResProof (jmsPCNF n), π.size ≤ 7 * n + 1) ∧
       (∀ n : Nat, ∀ π : ForallExpResProof (jmsPCNF n), 2 ^ n ≤ π.size)))) := by
  refine ⟨fun Φ => ⟨qbfWord_encodePCNF_eq_evalPCNF Φ, evalPCNF_eq_false_iff_exists_strategy Φ⟩,
    ⟨fun _ => ⟨qres_sound, qures_sound, forallExpRes_sound⟩,
     fun _ cnf => evalPCNF_embedExistentialCNF cnf⟩,
    ⟨qres_qparity_superpoly_lower_bound, forallExpRes_qparity_exp_lower_bound,
     fun n => ⟨qres_eq_exp_lower_bound n, forallExpRes_eq_exp_lower_bound n⟩,
     fun S π => ?_⟩,
    ⟨qres_exp_separates_from_qures, qres_and_forallExpRes_incomparable⟩⟩
  obtain ⟨hwf, hsz, U, hUf, _⟩ := splitCNF_interpCircuit_strategy S π
  exact ⟨hwf, hsz, U, hUf⟩

end PNP.QBFStrategyAndSeparations
