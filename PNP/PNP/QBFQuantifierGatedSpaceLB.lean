/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QBFStrategyCapacitySpaceLB
import PNP.QBFExistentialSpaceBridge
import PNP.QBFBlackboardSpaceCore
import PNP.QBFTreeStrahlerSpaceCore
import PNP.QBFProofComplexityCore
import PNP.BlackboardProofSpaceCore
import PNP.ResolutionBlackboardSpaceCore
import PNP.PebblingSubstitutionTimeSpace
import PNP.BonacinaTotalSpaceLowerBounds

/-!
# Genuine `Π₂` Quantifier-Gated Space Lower Bounds (`PNP.QBFQuantifierGatedSpaceLB`)

Lifts propositional resolution configuration space lower bounds to genuine `Π₂` QBFs via the
quantifier-guarded functor `qGateCNF` (`∀ u ∃ x_0 ... x_{m-1}. (u ∨ cnf) ∧ (¬u ∨ cnf)`):

1. **`qGateCNF` Completeness, Soundness, & Non-Vacuity:**
   - `qGatePrefix`, `qGateMatrix`, `qGateCNF`, `evalPCNF_qGateCNF_eq_false_iff`, and
     `qGateCNF_nonvacuous` (outermost universal `u = m` guards every matrix clause and balances
     both polarities).
2. **Downward Space-Preserving Projections Across QBF Calculi:**
   - `quResSpace_to_resConfig_proj`, `qResSpace_to_resConfig_qGate`, `quResSpace_to_resConfig_qGate`,
     `ldQResSpace_to_resConfig_qGate`, and `forallExpSpace_to_resConfig_qGate` projecting `Q-Res`,
     `QU-Res`, `LD-Q-Res`, and `∀Exp+Res` blackboard refutations onto `ResConfigProof cnf` while
     preserving `clauseSpace`, `totalSpace`, and `length`.
3. **Upward `Q-Res` Space Embedding & Lifted `Π₂` Space Lower Bounds:**
   - `resConfig_to_qResSpace_qGate` (`clauseSpace ≤ π.clauseSpace + 1`, `length ≤ π.length + 2`),
     `qPebXorPCNF_clauseSpace_lb` (linear `h / 2` tree `Q-Res` clause-space LB), and
     `qPhpPCNF_totalSpace_lb` (quadratic `n ^ 2 / 4` total-space LB across all four calculi).
-/

namespace PNP.QBFQuantifierGatedSpaceLB

open PNP
open PNP.PigeonholeTreeResolution hiding Word
open PNP.QBFProofComplexityCore
open PNP.QBFBlackboardSpaceCore
open PNP.QBFTreeStrahlerSpaceCore
open PNP.QBFExistentialSpaceBridge
open PNP.QBFStrategyCapacitySpaceLB
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.BonacinaTotalSpaceLowerBounds

private def findSlotOfClauseSet {M : Nat} (cfg : List (Clause M)) (c : Clause M) : Option Nat :=
  let i := cfg.findIdx (fun q => decide (clauseSet q = clauseSet c))
  if i < cfg.length then some i else none

private theorem findSlotOfClauseSet_some {M : Nat} {cfg : List (Clause M)} {c : Clause M} {k : Nat}
    (h : findSlotOfClauseSet cfg c = some k) :
    ∃ hk : k < cfg.length, clauseSet (cfg[k]'hk) = clauseSet c := by
  dsimp only [findSlotOfClauseSet] at h
  by_cases hlt : cfg.findIdx (fun q => decide (clauseSet q = clauseSet c)) < cfg.length
  · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨hlt, of_decide_eq_true (List.findIdx_getElem (w := hlt))⟩
  · simp only [hlt, ↓reduceIte] at h; cases h

private theorem evalMatrix_append (m₁ m₂ : List QClause) (a : QAssign) :
    evalMatrix (m₁ ++ m₂) a = (evalMatrix m₁ a && evalMatrix m₂ a) := by
  simp only [evalMatrix, List.all_append]

private def litNeg {N : Nat} (l : Lit N) : Lit N :=
  { var := l.var, sign := !l.sign }

private theorem mem_prefix_of_quant_eq {P : Prefix} {q : Quant} {u : Nat}
    (h : quantOf P u = some q) : (q, u) ∈ P := by
  induction P with
  | nil => cases h
  | cons p ps ih =>
      rcases p with ⟨q₀, w⟩
      dsimp only [quantOf] at h
      split_ifs at h with hu
      · cases h; subst hu; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

private theorem quantOf_embedExistentialPrefix :
    ∀ {n u : Nat}, u < n → quantOf (embedExistentialPrefix n) u = some .exist
  | 0, _, hu => False.elim (Nat.not_lt_zero _ hu)
  | m + 1, u, hu => by
      have hsp : embedExistentialPrefix (m + 1) = embedExistentialPrefix m ++ [(.exist, m)] := by
        simp [embedExistentialPrefix, List.range_succ]
      rw [hsp]
      by_cases hum : u < m
      · rw [quantOf_append_left (by rw [prefixVars_embedExistentialPrefix]; exact List.mem_range.mpr hum)]
        exact quantOf_embedExistentialPrefix hum
      · have hue : u = m := by omega
        subst hue
        rw [quantOf_append_right (by rw [prefixVars_embedExistentialPrefix]; exact List.not_mem_range_self)]
        simp [quantOf]

private theorem expandExistLits_mem_map {P : Prefix} {annVars : List AnnVar} {c : QClause}
    {uMap : List (Nat × Bool)} {B : Clause annVars.length}
    (h : expandExistLits P annVars c uMap = some B) :
    (∀ l ∈ c, ((quantOf P l.var == some .exist) = true) →
      ∃ idx : Fin annVars.length,
        annVars[idx.val]'idx.isLt = annotOf P l.var uMap ∧
        { var := idx, sign := l.sign } ∈ B) ∧
    (∀ bl ∈ B, ∃ l ∈ c, ((quantOf P l.var == some .exist) = true) ∧
      annVars[bl.var.val]'bl.var.isLt = annotOf P l.var uMap ∧ bl.sign = l.sign) := by
  induction c generalizing B with
  | nil =>
      dsimp only [expandExistLits] at h
      injection h with hB; subst hB
      exact ⟨fun _ hl => False.elim (by cases hl), fun _ hl => False.elim (by cases hl)⟩
  | cons l ls ih =>
      dsimp only [expandExistLits] at h
      split_ifs at h with hq
      · rcases hi : indexOfAnnVar? annVars (annotOf P l.var uMap) with _ | idx
        · rw [hi] at h; cases h
        · rcases hr : expandExistLits P annVars ls uMap with _ | rest
          · rw [hi, hr] at h; cases h
          · rw [hi, hr] at h
            injection h with hB; subst hB
            have hann := indexOfAnnVar?_getElem hi
            rcases ih hr with ⟨ih1, ih2⟩
            refine ⟨fun l' hl' hql' => ?_, fun bl hbl => ?_⟩
            · rcases List.mem_cons.mp hl' with rfl | hls'
              · exact ⟨idx, hann, List.mem_cons_self⟩
              · rcases ih1 l' hls' hql' with ⟨idx', h1, h2⟩
                exact ⟨idx', h1, List.mem_cons_of_mem _ h2⟩
            · rcases List.mem_cons.mp hbl with rfl | hrest
              · exact ⟨l, List.mem_cons_self, hq, hann, rfl⟩
              · rcases ih2 bl hrest with ⟨l', hl', hq', ha', hs'⟩
                exact ⟨l', List.mem_cons_of_mem _ hl', hq', ha', hs'⟩
      · rcases ih h with ⟨ih1, ih2⟩
        refine ⟨fun l' hl' hql' => ?_, fun bl hbl => ?_⟩
        · rcases List.mem_cons.mp hl' with rfl | hls'
          · exact False.elim (hq hql')
          · exact ih1 l' hls' hql'
        · rcases ih2 bl hbl with ⟨l', hl', hq', ha', hs'⟩
          exact ⟨l', List.mem_cons_of_mem _ hl', hq', ha', hs'⟩

private theorem foldl_max_le_mem {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (acc : Nat) {x : α}, x ∈ xs → f x ≤ xs.foldl (fun a y => max a (f y)) acc
  | [], _, _, hx => False.elim (by cases hx)
  | y :: ys, acc, x, hx => by
      have hstart : ∀ (zs : List α) (a : Nat), a ≤ zs.foldl (fun acc z => max acc (f z)) a := by
        intro zs; induction zs with
        | nil => intro _; exact Nat.le_refl _
        | cons z zs ihz =>
            intro a
            exact Nat.le_trans (Nat.le_max_left a (f z)) (ihz _)
      rcases List.mem_cons.mp hx with rfl | hx_ys
      · dsimp only [List.foldl_cons]
        exact Nat.le_trans (Nat.le_max_right acc (f x)) (hstart ys _)
      · dsimp only [List.foldl_cons]
        exact foldl_max_le_mem f ys (max acc (f y)) hx_ys

/-! ## Section 1: Genuine `Π₂` Quantifier-Guarded CNF Functor `qGateCNF` -/

/-- Lift a propositional `Lit m` to a `QLit` on the same variable index `l.var.val`. -/
def qGateLit {m : Nat} (l : Lit m) : QLit :=
  { var := l.var.val, sign := l.sign }

/-- Lift a propositional `Clause m` to a `QClause`. -/
def qGateClause {m : Nat} (c : Clause m) : QClause :=
  c.map qGateLit

private theorem qGateLit_inj {m : Nat} : Function.Injective (@qGateLit m) := by
  rintro ⟨va, sa⟩ ⟨vb, sb⟩ h
  dsimp only [qGateLit] at h
  injection h with hv hs
  subst hs
  exact congrArg (fun v => ({ var := v, sign := sa } : Lit m)) (Fin.ext hv)

/-- Genuine `Π₂` prefix `∀ u ∃ x_0 ... x_{m-1}` with `u = m` outermost universal and
existential variables `0..m-1`. -/
def qGatePrefix (m : Nat) : Prefix :=
  (.univ, m) :: (List.range m).map fun i => (.exist, i)

private theorem prefixVars_qGatePrefix (m : Nat) :
    prefixVars (qGatePrefix m) = m :: List.range m := by
  simp only [qGatePrefix, prefixVars, List.map_cons, List.map_map, Function.comp_def,
    List.map_id']

private theorem nodup_prefixVars_qGatePrefix (m : Nat) :
    (prefixVars (qGatePrefix m)).Nodup := by
  rw [prefixVars_qGatePrefix]
  exact List.nodup_cons.mpr ⟨List.not_mem_range_self, List.nodup_range⟩

private theorem quantOf_qGatePrefix_univ (m : Nat) :
    quantOf (qGatePrefix m) m = some .univ := by
  simp [qGatePrefix, quantOf]

private theorem quantOf_qGatePrefix_exist {m v : Nat} (hv : v < m) :
    quantOf (qGatePrefix m) v = some .exist := by
  dsimp only [qGatePrefix, quantOf]
  have hne : v ≠ m := by omega
  simp only [hne, ↓reduceIte]
  exact quantOf_embedExistentialPrefix hv

/-- Quantifier-guarded matrix pairing `cnf` with both polarities of the universal gate `m`:
`(m ∨ c)` and `(¬m ∨ c)` for every `c ∈ cnf`. -/
def qGateMatrix {m : Nat} (cnf : CNF m) : List QClause :=
  cnf.map (fun c => { var := m, sign := true } :: qGateClause c) ++
  cnf.map (fun c => { var := m, sign := false } :: qGateClause c)

/-- **Genuine `Π₂` Quantifier-Guarded CNF Functor (`qGateCNF`):**
Embeds any propositional `cnf : CNF m` as the closed `Π₂` PCNF `∀ u ∃ x_0..x_{m-1}. (u ∨ cnf) ∧ (¬u ∨ cnf)`. -/
def qGateCNF {m : Nat} (cnf : CNF m) : PCNF where
  qprefix := qGatePrefix m
  matrix := qGateMatrix cnf
  wf_prefix := nodup_prefixVars_qGatePrefix m
  wf_matrix := by
    intro qc hqc l hl
    change l.var ∈ prefixVars (qGatePrefix m)
    rw [prefixVars_qGatePrefix]
    dsimp only [qGateMatrix] at hqc
    rcases List.mem_append.mp hqc with hpos | hneg
    · rcases List.mem_map.mp hpos with ⟨c, _, rfl⟩
      rcases List.mem_cons.mp hl with rfl | hrest
      · exact List.mem_cons_self
      · rcases List.mem_map.mp hrest with ⟨lt, _, rfl⟩
        exact List.mem_cons_of_mem _ (List.mem_range.mpr lt.var.isLt)
    · rcases List.mem_map.mp hneg with ⟨c, _, rfl⟩
      rcases List.mem_cons.mp hl with rfl | hrest
      · exact List.mem_cons_self
      · rcases List.mem_map.mp hrest with ⟨lt, _, rfl⟩
        exact List.mem_cons_of_mem _ (List.mem_range.mpr lt.var.isLt)

private theorem eval_qGateClause_eq {m : Nat} (c : Clause m) (x : QAssign) :
    (qGateClause c).eval x = Clause.eval c (fun i => x i.val) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [qGateClause, List.map_cons, QClause.eval, List.any_cons, QLit.eval, qGateLit,
        Clause.eval, Lit.eval] at ih ⊢
      congr 1

private theorem evalMatrix_qGatePos_true {m : Nat} (cnf : CNF m) (x : QAssign)
    (hx : x m = true) :
    evalMatrix (cnf.map fun c => { var := m, sign := true } :: qGateClause c) x = true := by
  induction cnf with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.map_cons, evalMatrix, List.all_cons, Bool.and_eq_true]
      refine ⟨?_, ih⟩
      simp only [QClause.eval, List.any_cons, QLit.eval, hx, beq_self_eq_true, Bool.true_or]

private theorem evalMatrix_qGateNeg_true {m : Nat} (cnf : CNF m) (x : QAssign)
    (hx : x m = false) :
    evalMatrix (cnf.map fun c => { var := m, sign := false } :: qGateClause c) x = true := by
  induction cnf with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.map_cons, evalMatrix, List.all_cons, Bool.and_eq_true]
      refine ⟨?_, ih⟩
      simp only [QClause.eval, List.any_cons, QLit.eval, hx, beq_self_eq_true, Bool.true_or]

private theorem evalMatrix_qGatePos_of_false {m : Nat} (cnf : CNF m) (x : QAssign)
    (hx : x m = false) :
    evalMatrix (cnf.map fun c => { var := m, sign := true } :: qGateClause c) x =
      CNF.eval cnf (fun i => x i.val) := by
  induction cnf with
  | nil => rfl
  | cons c cs ih =>
      dsimp only [List.map, evalMatrix, List.all_cons, CNF.eval]
      rw [QClause.eval, List.any_cons, show ({ var := m, sign := true } : QLit).eval x = false from by
        simp [QLit.eval, hx], Bool.false_or, ← QClause.eval, eval_qGateClause_eq]
      exact congrArg ((Clause.eval c (fun i => x i.val)) && ·) ih

private theorem evalMatrix_qGateNeg_of_true {m : Nat} (cnf : CNF m) (x : QAssign)
    (hx : x m = true) :
    evalMatrix (cnf.map fun c => { var := m, sign := false } :: qGateClause c) x =
      CNF.eval cnf (fun i => x i.val) := by
  induction cnf with
  | nil => rfl
  | cons c cs ih =>
      dsimp only [List.map, evalMatrix, List.all_cons, CNF.eval]
      rw [QClause.eval, List.any_cons, show ({ var := m, sign := false } : QLit).eval x = false from by
        simp [QLit.eval, hx], Bool.false_or, ← QClause.eval, eval_qGateClause_eq]
      exact congrArg ((Clause.eval c (fun i => x i.val)) && ·) ih

private theorem evalMatrix_qGateMatrix_eq {m : Nat} (cnf : CNF m) (x : QAssign) :
    evalMatrix (qGateMatrix cnf) x = CNF.eval cnf (fun i => x i.val) := by
  dsimp only [qGateMatrix]
  rw [evalMatrix_append]
  cases hxm : x m
  · rw [evalMatrix_qGatePos_of_false cnf x hxm, evalMatrix_qGateNeg_true cnf x hxm, Bool.and_true]
  · rw [evalMatrix_qGatePos_true cnf x hxm, evalMatrix_qGateNeg_of_true cnf x hxm, Bool.true_and]

/-- **`qGateCNF` Completeness & Soundness:**
`qGateCNF cnf` evaluates to `false` iff `cnf` is propositionally unsatisfiable. -/
theorem evalPCNF_qGateCNF_eq_false_iff {m : Nat} (cnf : CNF m) :
    evalPCNF (qGateCNF cnf) = false ↔ cnf.Unsatisfiable := by
  rw [evalPCNF_eq_false_iff_exists_strategy]
  have hplay_lt : ∀ (S : UnivStrategy (qGateCNF cnf)) (e : QAssign) {v : Nat},
      v < m → S.playAssign e v = e v := by
    intro S e v hv
    dsimp only [UnivStrategy.playAssign]
    have hq : quantOf (qGateCNF cnf).qprefix v = some .exist := quantOf_qGatePrefix_exist hv
    change (if (quantOf (qGatePrefix m) v == some .univ) then _ else e v) = e v
    simp [quantOf_qGatePrefix_exist hv]
  constructor
  · rintro ⟨S, hS⟩ a
    let e : QAssign := fun v => if h : v < m then a ⟨v, h⟩ else false
    have hf := hS e
    change evalMatrix (qGateMatrix cnf) (S.playAssign e) = false at hf
    rw [evalMatrix_qGateMatrix_eq] at hf
    have ha : (fun i : Fin m => S.playAssign e i.val) = a := by
      funext i
      rw [hplay_lt S e i.isLt]
      dsimp only [e]; simp [i.isLt]
    rwa [ha] at hf
  · intro hunsat
    refine ⟨⟨fun _ _ => false, fun _ _ _ _ _ => rfl⟩, fun e => ?_⟩
    change evalMatrix (qGateMatrix cnf)
      (UnivStrategy.playAssign ⟨fun _ _ => false, fun _ _ _ _ _ => rfl⟩ e) = false
    rw [evalMatrix_qGateMatrix_eq]
    exact hunsat (fun i =>
      UnivStrategy.playAssign ⟨fun _ _ => false, fun _ _ _ _ _ => rfl⟩ e i.val)

/-- **Non-Vacuity of `qGateCNF cnf`:**
1. Universal variable `u = m` is bound universally at level `0` (outermost in `qGatePrefix m`).
2. Every matrix clause of `qGateCNF cnf` contains a literal on the universal gate `m`.
3. `m ↦ true` satisfies the `+m` half and `m ↦ false` satisfies the `-m` half, while on any
   total assignment `evalMatrix (qGateMatrix cnf) x = CNF.eval cnf (fun i => x i.val)`. -/
theorem qGateCNF_nonvacuous {m : Nat} (cnf : CNF m) :
    isUnivVar (qGateCNF cnf).qprefix m = true ∧
    levelOf (qGateCNF cnf).qprefix m = 0 ∧
    (∀ qc ∈ (qGateCNF cnf).matrix, ∃ l ∈ qc, l.var = m) ∧
    (∀ x : QAssign, x m = true →
      evalMatrix (cnf.map fun c => { var := m, sign := true } :: qGateClause c) x = true) ∧
    (∀ x : QAssign, x m = false →
      evalMatrix (cnf.map fun c => { var := m, sign := false } :: qGateClause c) x = true) ∧
    (∀ x : QAssign, evalMatrix (qGateMatrix cnf) x = CNF.eval cnf (fun i => x i.val)) := by
  refine ⟨by simp [qGateCNF, isUnivVar, quantOf_qGatePrefix_univ],
    by simp [qGateCNF, qGatePrefix, levelOf], ?_,
    fun x hx => evalMatrix_qGatePos_true cnf x hx,
    fun x hx => evalMatrix_qGateNeg_true cnf x hx,
    fun x => evalMatrix_qGateMatrix_eq cnf x⟩
  intro qc hqc
  dsimp only [qGateCNF, qGateMatrix] at hqc
  rcases List.mem_append.mp hqc with hpos | hneg
  · rcases List.mem_map.mp hpos with ⟨c, _, rfl⟩
    exact ⟨{ var := m, sign := true }, List.mem_cons_self, rfl⟩
  · rcases List.mem_map.mp hneg with ⟨c, _, rfl⟩
    exact ⟨{ var := m, sign := false }, List.mem_cons_self, rfl⟩

/-! ## Section 2: Downward Space-Preserving Projections Across QBF Calculi -/

private structure QUSimState (M : Nat) (cnf : CNF M) where
  cfgQ : List QClause
  cfgR : List (Clause M)
  reps : List Nat
  stepsR : List (ResConfigStep M)

private structure QUSimInv (M : Nat) (Φ : PCNF) (cnf : CNF M) (st : QUSimState M cnf) : Prop where
  hvalR : resConfigValid cnf [] st.stepsR = true
  hrunR : resConfigRun [] st.stepsR = st.cfgR
  hlen : st.reps.length = st.cfgQ.length
  hnonTaut : ∀ c ∈ st.cfgQ, isNonTaut c = true
  hslots : ∀ (i : Nat) (hi : i < st.cfgQ.length),
    let k := st.reps[i]'(hlen ▸ hi)
    ∃ hk : k < st.cfgR.length,
      ∀ l ∈ st.cfgR[k]'hk, ({ var := l.var.val, sign := l.sign } : QLit) ∈ st.cfgQ[i]'hi
  hused : ∀ k < st.cfgR.length,
    ∃ (i : Nat) (hi : i < st.cfgQ.length), st.reps[i]'(hlen ▸ hi) = k
  hsetInj : ∀ (i₁ i₂ : Nat) (h₁ : i₁ < st.cfgQ.length) (h₂ : i₂ < st.cfgQ.length),
    qClauseSet (st.cfgQ[i₁]'h₁) = qClauseSet (st.cfgQ[i₂]'h₂) →
    st.reps[i₁]'(hlen ▸ h₁) = st.reps[i₂]'(hlen ▸ h₂)

private def findSameQSetIdx (cfg : List QClause) (c : QClause) : Option Nat :=
  let i := cfg.findIdx (fun q => decide (qClauseSet q = qClauseSet c))
  if i < cfg.length then some i else none

private theorem findSameQSetIdx_some {cfg : List QClause} {c : QClause} {j : Nat}
    (h : findSameQSetIdx cfg c = some j) :
    ∃ hj : j < cfg.length, qClauseSet (cfg[j]'hj) = qClauseSet c := by
  dsimp only [findSameQSetIdx] at h
  by_cases hlt : cfg.findIdx (fun q => decide (qClauseSet q = qClauseSet c)) < cfg.length
  · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨hlt, of_decide_eq_true (List.findIdx_getElem (w := hlt))⟩
  · simp only [hlt, ↓reduceIte] at h; cases h

private theorem findSameQSetIdx_none {cfg : List QClause} {c : QClause}
    (h : findSameQSetIdx cfg c = none) :
    ∀ (j : Nat) (hj : j < cfg.length), qClauseSet (cfg[j]'hj) ≠ qClauseSet c := by
  dsimp only [findSameQSetIdx] at h
  by_cases hlt : cfg.findIdx (fun q => decide (qClauseSet q = qClauseSet c)) < cfg.length
  · simp only [hlt, ↓reduceIte] at h; cases h
  · intro j hj heq
    have := List.findIdx_le_length (p := fun q => decide (qClauseSet q = qClauseSet c)) (xs := cfg)
    have hf : cfg.findIdx (fun q => decide (qClauseSet q = qClauseSet c)) = cfg.length := by omega
    have hnot := List.findIdx_eq_length.mp hf (cfg[j]'hj) (List.getElem_mem hj)
    simp [heq] at hnot

private def quSimReuse {M : Nat} {cnf : CNF M} (st : QUSimState M cnf)
    (cNew : QClause) (k : Nat) : QUSimState M cnf :=
  { cfgQ := st.cfgQ ++ [cNew]
    cfgR := st.cfgR
    reps := st.reps ++ [k]
    stepsR := st.stepsR }

private theorem quSimReuse_inv {M : Nat} {Φ : PCNF} {cnf : CNF M} {st : QUSimState M cnf}
    (hinv : QUSimInv M Φ cnf st) (cNew : QClause) (hnt : isNonTaut cNew = true)
    (k : Nat) (hk : k < st.cfgR.length)
    (hsub : ∀ l ∈ st.cfgR[k]'hk, ({ var := l.var.val, sign := l.sign } : QLit) ∈ cNew)
    (huniq : (∀ (j : Nat) (hj : j < st.cfgQ.length), qClauseSet (st.cfgQ[j]'hj) ≠ qClauseSet cNew) ∨
      ∃ (j : Nat) (hj : j < st.cfgQ.length),
        qClauseSet (st.cfgQ[j]'hj) = qClauseSet cNew ∧ st.reps[j]'(hinv.hlen ▸ hj) = k) :
    QUSimInv M Φ cnf (quSimReuse st cNew k) := by
  dsimp only [quSimReuse]
  refine ⟨hinv.hvalR, hinv.hrunR, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hinv.hlen]
  · intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact hinv.hnonTaut c h1
    · rw [List.mem_singleton.mp h2]; exact hnt
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hilt : i < st.cfgQ.length
    · have hri : i < st.reps.length := hinv.hlen ▸ hilt
      rcases hinv.hslots i hilt with ⟨hk_old, hsub_old⟩
      let reps' := st.reps ++ [k]
      let cfgQ' := st.cfgQ ++ [cNew]
      have hri' : i < reps'.length := by simp [reps', hinv.hlen]; omega
      have hk_new : reps'[i]'hri' < st.cfgR.length := by
        simpa [reps', List.getElem_append_left hri] using hk_old
      refine ⟨hk_new, fun l hl => ?_⟩
      change ({ var := l.var.val, sign := l.sign } : QLit) ∈ cfgQ'[i]'(by simp [cfgQ']; omega)
      rw [show cfgQ'[i]'(by simp [cfgQ']; omega) = st.cfgQ[i]'hilt from List.getElem_append_left hilt]
      have hl' : l ∈ st.cfgR[st.reps[i]'hri]'hk_old := by
        convert hl using 1
        congr 1
        exact (List.getElem_append_left hri).symm
      exact hsub_old l hl'
    · have hie : i = st.cfgQ.length := by omega
      subst hie
      let reps' := st.reps ++ [k]
      let cfgQ' := st.cfgQ ++ [cNew]
      have hr_len : st.cfgQ.length < reps'.length := by simp [reps', hinv.hlen]
      have hq_len : st.cfgQ.length < cfgQ'.length := by simp [cfgQ']
      have hk_new : reps'[st.cfgQ.length]'hr_len < st.cfgR.length := by
        simpa [reps', hinv.hlen] using hk
      refine ⟨hk_new, fun l hl => ?_⟩
      change ({ var := l.var.val, sign := l.sign } : QLit) ∈ cfgQ'[st.cfgQ.length]'hq_len
      have hget_q : cfgQ'[st.cfgQ.length]'hq_len = cNew := by simp [cfgQ']
      rw [hget_q]
      have hl' : l ∈ st.cfgR[k]'hk := by
        convert hl using 1
        congr 1
        simp [hinv.hlen]
      exact hsub l hl'
  · intro r hr
    rcases hinv.hused r hr with ⟨i, hi, hik⟩
    refine ⟨i, by rw [List.length_append, List.length_singleton]; omega, ?_⟩
    rw [List.getElem_append_left (hinv.hlen ▸ hi)]; exact hik
  · intro i₁ i₂ h₁ h₂ heq
    rw [List.length_append, List.length_singleton] at h₁ h₂
    let reps' := st.reps ++ [k]
    let cfgQ' := st.cfgQ ++ [cNew]
    have getR : ∀ (a : Nat) (ha : a < reps'.length),
        reps'[a]'ha =
        if hlt : a < st.cfgQ.length then st.reps[a]'(hinv.hlen ▸ hlt) else k := by
      intro a ha
      split_ifs with hlt
      · dsimp only [reps']; exact List.getElem_append_left (hinv.hlen ▸ hlt)
      · have hae : a = st.cfgQ.length := by
          dsimp only [reps'] at ha
          rw [List.length_append, List.length_singleton, hinv.hlen] at ha; omega
        subst hae
        simp [reps', hinv.hlen]
    have getQ : ∀ (a : Nat) (ha : a < cfgQ'.length),
        cfgQ'[a]'ha =
        if hlt : a < st.cfgQ.length then st.cfgQ[a]'hlt else cNew := by
      intro a ha
      split_ifs with hlt
      · dsimp only [cfgQ']; exact List.getElem_append_left hlt
      · have hae : a = st.cfgQ.length := by
          dsimp only [cfgQ'] at ha
          rw [List.length_append, List.length_singleton] at ha; omega
        subst hae
        simp [cfgQ']
    have h1' : i₁ < cfgQ'.length := by simp [cfgQ']; omega
    have h2' : i₂ < cfgQ'.length := by simp [cfgQ']; omega
    have hr1' : i₁ < reps'.length := by simp [reps', hinv.hlen]; omega
    have hr2' : i₂ < reps'.length := by simp [reps', hinv.hlen]; omega
    change qClauseSet (cfgQ'[i₁]'h1') = qClauseSet (cfgQ'[i₂]'h2') at heq
    change reps'[i₁]'hr1' = reps'[i₂]'hr2'
    rw [getQ i₁ h1', getQ i₂ h2'] at heq
    rw [getR i₁ hr1', getR i₂ hr2']
    by_cases hlt1 : i₁ < st.cfgQ.length <;> by_cases hlt2 : i₂ < st.cfgQ.length
    · simp only [hlt1, hlt2, ↓reduceDIte] at heq ⊢
      exact hinv.hsetInj i₁ i₂ hlt1 hlt2 heq
    · simp only [hlt1, hlt2, ↓reduceDIte] at heq ⊢
      rcases huniq with hno | ⟨j, hj, hjq, hjk⟩
      · exact False.elim (hno i₁ hlt1 heq)
      · rw [hinv.hsetInj i₁ j hlt1 hj (heq.trans hjq.symm), hjk]
    · simp only [hlt1, hlt2, ↓reduceDIte] at heq ⊢
      rcases huniq with hno | ⟨j, hj, hjq, hjk⟩
      · exact False.elim (hno i₂ hlt2 heq.symm)
      · rw [hinv.hsetInj i₂ j hlt2 hj (heq.symm.trans hjq.symm), hjk]
    · simp only [hlt1, hlt2, ↓reduceDIte]

private def quSimAppend {M : Nat} {cnf : CNF M} (st : QUSimState M cnf)
    (cNew : QClause) (step : ResConfigStep M) (cR : Clause M) : QUSimState M cnf :=
  { cfgQ := st.cfgQ ++ [cNew]
    cfgR := st.cfgR ++ [cR]
    reps := st.reps ++ [st.cfgR.length]
    stepsR := st.stepsR ++ [step] }

private theorem quSimAppend_inv {M : Nat} {Φ : PCNF} {cnf : CNF M} {st : QUSimState M cnf}
    (hinv : QUSimInv M Φ cnf st) (cNew : QClause) (hnt : isNonTaut cNew = true)
    (step : ResConfigStep M) (cR : Clause M)
    (hsVal : step.isValid cnf st.cfgR = true) (hsNext : step.next st.cfgR = st.cfgR ++ [cR])
    (hsub : ∀ l ∈ cR, ({ var := l.var.val, sign := l.sign } : QLit) ∈ cNew)
    (hfres : ∀ (j : Nat) (hj : j < st.cfgQ.length), qClauseSet (st.cfgQ[j]'hj) ≠ qClauseSet cNew) :
    QUSimInv M Φ cnf (quSimAppend st cNew step cR) := by
  have hval' : resConfigValid cnf [] (st.stepsR ++ [step]) = true := by
    rw [resConfigValid_append, hinv.hvalR, hinv.hrunR]
    simp [resConfigValid, hsVal]
  have hrun' : resConfigRun [] (st.stepsR ++ [step]) = st.cfgR ++ [cR] := by
    rw [resConfigRun_append, hinv.hrunR]
    simp [resConfigRun, hsNext]
  dsimp only [quSimAppend]
  refine ⟨hval', hrun', ?_, ?_, ?_, ?_, ?_⟩
  · simp [hinv.hlen]
  · intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact hinv.hnonTaut c h1
    · rw [List.mem_singleton.mp h2]; exact hnt
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hilt : i < st.cfgQ.length
    · have hri : i < st.reps.length := hinv.hlen ▸ hilt
      rcases hinv.hslots i hilt with ⟨hk, hsub_old⟩
      let reps' := st.reps ++ [st.cfgR.length]
      let cfgQ' := st.cfgQ ++ [cNew]
      let cfgR' := st.cfgR ++ [cR]
      have hget_r : reps'[i]'(by dsimp [reps']; simp [hinv.hlen]; omega) =
          st.reps[i]'hri := by dsimp [reps']; exact List.getElem_append_left hri
      have hget_q : cfgQ'[i]'(by dsimp [cfgQ']; simp; omega) = st.cfgQ[i]'hilt := by
        dsimp [cfgQ']; exact List.getElem_append_left hilt
      have hk' : reps'[i]'(by dsimp [reps']; simp [hinv.hlen]; omega) < cfgR'.length := by
        rw [hget_r]; dsimp [cfgR']; rw [List.length_append, List.length_singleton]; omega
      change ∃ hk_c : reps'[i]'_ < cfgR'.length,
        ∀ l ∈ cfgR'[reps'[i]'_]'hk_c, ({ var := l.var.val, sign := l.sign } : QLit) ∈
          cfgQ'[i]'(by dsimp [cfgQ']; simp; omega)
      refine ⟨hk', fun l hl => ?_⟩
      rw [hget_q]
      have hl' : l ∈ st.cfgR[st.reps[i]'hri]'hk := by
        convert hl using 1
        dsimp only [cfgR']
        simp [hget_r, List.getElem_append_left hk]
      exact hsub_old l hl'
    · have hie : i = st.cfgQ.length := by omega
      subst hie
      let reps' := st.reps ++ [st.cfgR.length]
      let cfgQ' := st.cfgQ ++ [cNew]
      let cfgR' := st.cfgR ++ [cR]
      have hget_r : reps'[st.cfgQ.length]'(by simp [reps', hinv.hlen]) = st.cfgR.length := by
        simp [reps', hinv.hlen]
      have hget_q : cfgQ'[st.cfgQ.length]'(by simp [cfgQ']) = cNew := by
        simp [cfgQ']
      have hk' : reps'[st.cfgQ.length]'(by simp [reps', hinv.hlen]) < cfgR'.length := by
        rw [hget_r]; dsimp [cfgR']; simp
      change ∃ hk_c : reps'[st.cfgQ.length]'_ < cfgR'.length,
        ∀ l ∈ cfgR'[reps'[st.cfgQ.length]'_]'hk_c,
          ({ var := l.var.val, sign := l.sign } : QLit) ∈
            cfgQ'[st.cfgQ.length]'(by simp [cfgQ'])
      refine ⟨hk', fun l hl => ?_⟩
      rw [hget_q]
      have hl' : l ∈ cR := by
        convert hl using 1
        dsimp only [cfgR']
        simp [hget_r]
      exact hsub l hl'
  · intro r hr
    rw [List.length_append, List.length_singleton] at hr
    by_cases hrlt : r < st.cfgR.length
    · rcases hinv.hused r hrlt with ⟨i, hi, hik⟩
      refine ⟨i, by rw [List.length_append, List.length_singleton]; omega, ?_⟩
      rw [List.getElem_append_left (hinv.hlen ▸ hi)]; exact hik
    · have hre : r = st.cfgR.length := by omega
      subst hre
      refine ⟨st.cfgQ.length, by rw [List.length_append, List.length_singleton]; omega, ?_⟩
      simp [hinv.hlen]
  · intro i₁ i₂ h₁ h₂ heq
    rw [List.length_append, List.length_singleton] at h₁ h₂
    let cfgQ' := st.cfgQ ++ [cNew]
    let reps' := st.reps ++ [st.cfgR.length]
    have hq_end : cfgQ'[st.cfgQ.length]'(by simp [cfgQ']) = cNew := by simp [cfgQ']
    change qClauseSet (cfgQ'[i₁]'(by simp [cfgQ']; omega)) =
      qClauseSet (cfgQ'[i₂]'(by simp [cfgQ']; omega)) at heq
    change reps'[i₁]'(by simp [reps', hinv.hlen]; omega) =
      reps'[i₂]'(by simp [reps', hinv.hlen]; omega)
    by_cases hlt1 : i₁ < st.cfgQ.length <;> by_cases hlt2 : i₂ < st.cfgQ.length
    · rw [List.getElem_append_left hlt1, List.getElem_append_left hlt2] at heq
      rw [List.getElem_append_left (hinv.hlen ▸ hlt1), List.getElem_append_left (hinv.hlen ▸ hlt2)]
      exact hinv.hsetInj i₁ i₂ hlt1 hlt2 heq
    · have h2e : i₂ = st.cfgQ.length := by omega
      subst h2e
      rw [List.getElem_append_left hlt1, hq_end] at heq
      exact False.elim (hfres i₁ hlt1 heq)
    · have h1e : i₁ = st.cfgQ.length := by omega
      subst h1e
      rw [hq_end, List.getElem_append_left hlt2] at heq
      exact False.elim (hfres i₂ hlt2 heq.symm)
    · have h1e : i₁ = st.cfgQ.length := by omega
      have h2e : i₂ = st.cfgQ.length := by omega
      subst h1e; subst h2e; rfl

private noncomputable def quSimStepReal {M : Nat} {Φ : PCNF} (cnf : CNF M)
    (hmat : ∀ qc ∈ Φ.matrix, isNonTaut qc = true →
      ∃ B ∈ cnf, ∀ l ∈ B, ({ var := l.var.val, sign := l.sign } : QLit) ∈ qc)
    (st : QUSimState M cnf) (s : QResSpaceStep) : QUSimState M cnf :=
  match s with
  | .download qc =>
      match findSameQSetIdx st.cfgQ qc with
      | some j => quSimReuse st qc (st.reps.getD j 0)
      | none =>
          if hok : qc ∈ Φ.matrix ∧ isNonTaut qc = true then
            let B := Classical.choose (hmat qc hok.1 hok.2)
            match findSlotOfClauseSet st.cfgR B with
            | some k => quSimReuse st qc k
            | none => quSimAppend st qc (.download B) B
          else st
  | .univRed u idx =>
      let c₀ := st.cfgQ.getD idx []
      let cNew := univReduceClause u c₀
      match findSameQSetIdx st.cfgQ cNew with
      | some j => quSimReuse st cNew (st.reps.getD j 0)
      | none => quSimReuse st cNew (st.reps.getD idx 0)
  | .resolve piv iL iR =>
      let cL := st.cfgQ.getD iL []
      let cR := st.cfgQ.getD iR []
      let cNew := exactQResolvent cL cR piv
      match findSameQSetIdx st.cfgQ cNew with
      | some j => quSimReuse st cNew (st.reps.getD j 0)
      | none =>
          let kL := st.reps.getD iL 0
          let kR := st.reps.getD iR 0
          if hp : piv < M then
            let v : Fin M := ⟨piv, hp⟩
            let bL := st.cfgR.getD kL []
            let bR := st.cfgR.getD kR []
            if !(⟨v, true⟩ ∈ bL) then quSimReuse st cNew kL
            else if !(⟨v, false⟩ ∈ bR) then quSimReuse st cNew kR
            else quSimAppend st cNew (.resolve v kL kR) (exactResolvent bL bR v)
          else
            quSimReuse st cNew kL
  | .erase keep =>
      let repsAfter := keep.map fun i => st.reps.getD i 0
      let keepR := repsAfter.dedup
      { cfgQ := keep.map fun i => st.cfgQ.getD i []
        cfgR := keepR.map fun k => st.cfgR.getD k []
        reps := repsAfter.map fun k => keepR.idxOf k
        stepsR := st.stepsR ++ [.erase keepR] }

private theorem quSimInv_space_bounds {M : Nat} {Φ : PCNF} {cnf : CNF M} {st : QUSimState M cnf}
    (hinv : QUSimInv M Φ cnf st) :
    cfgResClauseSpace st.cfgR ≤ qCfgClauseSpace st.cfgQ ∧
    cfgResTotalSpace st.cfgR ≤ qCfgTotalSpace st.cfgQ ∧
    cfgResVarSpace st.cfgR ≤ qCfgVarSpace st.cfgQ := by
  let φSet : Finset QLit → Finset (Lit M) := fun S =>
    let j := st.cfgQ.findIdx (fun q => decide (qClauseSet q = S))
    if hj : j < st.cfgQ.length then
      let k := st.reps[j]'(hinv.hlen ▸ hj)
      if hk : k < st.cfgR.length then clauseSet (st.cfgR[k]'hk) else ∅
    else ∅
  have hφ_eq : ∀ (i : Nat) (hi : i < st.cfgQ.length),
      let k := st.reps[i]'(hinv.hlen ▸ hi)
      ∃ hk : k < st.cfgR.length, φSet (qClauseSet (st.cfgQ[i]'hi)) = clauseSet (st.cfgR[k]'hk) := by
    intro i hi
    rcases hinv.hslots i hi with ⟨hk, _⟩
    refine ⟨hk, ?_⟩
    dsimp only [φSet]
    have hmem : st.cfgQ[i]'hi ∈ st.cfgQ := List.getElem_mem hi
    have hlt : st.cfgQ.findIdx (fun q => decide (qClauseSet q = qClauseSet (st.cfgQ[i]'hi))) <
        st.cfgQ.length := by
      by_contra hge
      have hlen : st.cfgQ.findIdx (fun q => decide (qClauseSet q = qClauseSet (st.cfgQ[i]'hi))) =
          st.cfgQ.length := by
        have := List.findIdx_le_length
          (p := fun q => decide (qClauseSet q = qClauseSet (st.cfgQ[i]'hi))) (xs := st.cfgQ)
        omega
      have hall := List.findIdx_eq_length.mp hlen (st.cfgQ[i]'hi) hmem
      simp at hall
    simp only [hlt, ↓reduceDIte]
    have hq_eq : qClauseSet (st.cfgQ[st.cfgQ.findIdx
        (fun q => decide (qClauseSet q = qClauseSet (st.cfgQ[i]'hi)))]'hlt) =
        qClauseSet (st.cfgQ[i]'hi) :=
      of_decide_eq_true (List.findIdx_getElem (w := hlt))
    have hrep_eq := hinv.hsetInj _ i hlt hi hq_eq
    have hk' : st.reps[st.cfgQ.findIdx
        (fun q => decide (qClauseSet q = qClauseSet (st.cfgQ[i]'hi)))]'(hinv.hlen ▸ hlt) <
        st.cfgR.length := by
      rw [hrep_eq]; exact hk
    simp only [hrep_eq, hk, ↓reduceDIte]
  have hsub_cs : (st.cfgR.map clauseSet).toFinset ⊆
      ((st.cfgQ.map qClauseSet).toFinset).image φSet := by
    intro R hR
    rcases List.mem_map.mp (List.mem_toFinset.mp hR) with ⟨cR, hcR, rfl⟩
    rcases List.getElem_of_mem hcR with ⟨k, hk, hk_eq⟩
    rcases hinv.hused k hk with ⟨i, hi, hik⟩
    rcases hφ_eq i hi with ⟨hk', hφ⟩
    refine Finset.mem_image.mpr ⟨qClauseSet (st.cfgQ[i]'hi),
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨st.cfgQ[i]'hi, List.getElem_mem hi, rfl⟩), ?_⟩
    rw [hφ]; simp [hik, hk_eq]
  have hφ_card : ∀ S ∈ (st.cfgQ.map qClauseSet).toFinset, (φSet S).card ≤ S.card := by
    intro S hS
    rcases List.mem_map.mp (List.mem_toFinset.mp hS) with ⟨cQ, hcQ, rfl⟩
    rcases List.getElem_of_mem hcQ with ⟨i, hi, hi_eq⟩
    subst hi_eq
    rcases hφ_eq i hi with ⟨hk, hφ⟩
    rw [hφ]
    have hsub_lit : (clauseSet (st.cfgR[st.reps[i]'(hinv.hlen ▸ hi)]'hk)).image qGateLit ⊆
        qClauseSet (st.cfgQ[i]'hi) := by
      intro ql hql
      rcases Finset.mem_image.mp hql with ⟨l, hl, rfl⟩
      rw [mem_qClauseSet]
      exact (hinv.hslots i hi).2 l (List.mem_toFinset.mp hl)
    have hc_img : (clauseSet (st.cfgR[st.reps[i]'(hinv.hlen ▸ hi)]'hk)).card =
        ((clauseSet (st.cfgR[st.reps[i]'(hinv.hlen ▸ hi)]'hk)).image qGateLit).card :=
      (Finset.card_image_of_injective _ qGateLit_inj).symm
    rw [hc_img]
    exact Finset.card_le_card hsub_lit
  have hcs : cfgResClauseSpace st.cfgR ≤ qCfgClauseSpace st.cfgQ :=
    Nat.le_trans (Finset.card_le_card hsub_cs) Finset.card_image_le
  have htot : cfgResTotalSpace st.cfgR ≤ qCfgTotalSpace st.cfgQ := by
    dsimp only [cfgResTotalSpace, qCfgTotalSpace]
    have h1 : ((st.cfgR.map clauseSet).toFinset).sum Finset.card ≤
        (((st.cfgQ.map qClauseSet).toFinset).image φSet).sum Finset.card :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_cs (fun _ _ _ => Nat.zero_le _)
    have h2 : (((st.cfgQ.map qClauseSet).toFinset).image φSet).sum Finset.card ≤
        ((st.cfgQ.map qClauseSet).toFinset).sum (fun S => (φSet S).card) :=
      Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
    have h3 : ((st.cfgQ.map qClauseSet).toFinset).sum (fun S => (φSet S).card) ≤
        ((st.cfgQ.map qClauseSet).toFinset).sum Finset.card :=
      Finset.sum_le_sum hφ_card
    exact Nat.le_trans h1 (Nat.le_trans h2 h3)
  have hvs : cfgResVarSpace st.cfgR ≤ qCfgVarSpace st.cfgQ := by
    dsimp only [cfgResVarSpace, qCfgVarSpace]
    have hsub_v : (cfgVarSet st.cfgR).image Fin.val ⊆ qCfgVarSet st.cfgQ := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨fv, hfv, rfl⟩
      rw [mem_cfgVarSet_iff] at hfv
      rcases hfv with ⟨cR, hcR, l, hl, rfl⟩
      rcases List.getElem_of_mem hcR with ⟨k, hk, hk_eq⟩
      rcases hinv.hused k hk with ⟨i, hi, hik⟩
      have hl' : l ∈ st.cfgR[k]'hk := hk_eq.symm ▸ hl
      have hql : ({ var := l.var.val, sign := l.sign } : QLit) ∈ st.cfgQ[i]'hi := by
        have hsl := (hinv.hslots i hi).2 l
        simp only [hik] at hsl
        exact hsl hl'
      exact mem_qCfgVarSet_iff.mpr ⟨st.cfgQ[i]'hi, List.getElem_mem hi, _, hql, rfl⟩
    rw [← Finset.card_image_of_injective (cfgVarSet st.cfgR) Fin.val_injective]
    exact Finset.card_le_card hsub_v
  exact ⟨hcs, htot, hvs⟩

private theorem quSimStepReal_spec {M : Nat} {Φ : PCNF} {cnf : CNF M}
    (hex : ∀ v, isExistVar Φ.qprefix v = true ↔ v < M)
    (hmat : ∀ qc ∈ Φ.matrix, isNonTaut qc = true →
      ∃ B ∈ cnf, ∀ l ∈ B, ({ var := l.var.val, sign := l.sign } : QLit) ∈ qc)
    (allow : Bool) (st : QUSimState M cnf) (s : QResSpaceStep)
    (hinv : QUSimInv M Φ cnf st) (hs : s.isValid allow Φ st.cfgQ = true) :
    (quSimStepReal cnf hmat st s).cfgQ = s.next st.cfgQ ∧
    QUSimInv M Φ cnf (quSimStepReal cnf hmat st s) ∧
    (quSimStepReal cnf hmat st s).stepsR.length ≤ st.stepsR.length + 1 ∧
    (∀ m ∈ resConfigTrace [] (quSimStepReal cnf hmat st s).stepsR,
      m ∈ resConfigTrace [] st.stepsR ∨ m = (quSimStepReal cnf hmat st s).cfgR) := by
  cases s with
  | download qc =>
      simp only [QResSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hs with ⟨hqc, hnt⟩
      dsimp only [quSimStepReal, QResSpaceStep.next]
      rcases hfs : findSameQSetIdx st.cfgQ qc with _ | j
      · have hfresh := findSameQSetIdx_none hfs
        simp only [hqc, hnt, and_self, ↓reduceDIte]
        let B := Classical.choose (hmat qc hqc hnt)
        have hBm : B ∈ cnf := (Classical.choose_spec (hmat qc hqc hnt)).1
        have hBsub : ∀ l ∈ B, ({ var := l.var.val, sign := l.sign } : QLit) ∈ qc :=
          (Classical.choose_spec (hmat qc hqc hnt)).2
        rcases hslot : findSlotOfClauseSet st.cfgR B with _ | k
        · simp only [show Classical.choose _ = B from rfl]
          refine ⟨rfl, quSimAppend_inv hinv qc hnt (.download B) B
            (decide_eq_true hBm) rfl hBsub hfresh, by simp [quSimAppend], fun m hm => ?_⟩
          dsimp only [quSimAppend] at hm ⊢
          rcases mem_resConfigTrace_append _ _ _ hm with h1 | h2
          · exact Or.inl h1
          · rw [hinv.hrunR] at h2
            simp only [resConfigTrace, ResConfigStep.next, List.mem_cons, List.not_mem_nil,
              or_false] at h2
            rcases h2 with rfl | rfl
            · exact Or.inl (hinv.hrunR ▸ resConfigRun_mem_trace [] st.stepsR)
            · exact Or.inr rfl
        · rcases findSlotOfClauseSet_some hslot with ⟨hk, hceq⟩
          have hsub_k : ∀ l ∈ st.cfgR[k]'hk, ({ var := l.var.val, sign := l.sign } : QLit) ∈ qc := by
            intro l hl
            have hhl : l ∈ clauseSet B := hceq ▸ List.mem_toFinset.mpr hl
            exact hBsub l (List.mem_toFinset.mp hhl)
          exact ⟨rfl, quSimReuse_inv hinv qc hnt k hk hsub_k (Or.inl hfresh),
            by simp [quSimReuse], fun m hm => Or.inl hm⟩
      · rcases findSameQSetIdx_some hfs with ⟨hj, hqeq⟩
        rcases hinv.hslots j hj with ⟨hk, hsub_j⟩
        have hsub : ∀ l ∈ st.cfgR[st.reps[j]'(hinv.hlen ▸ hj)]'hk,
            ({ var := l.var.val, sign := l.sign } : QLit) ∈ qc := fun l hl =>
          (mem_qClauseSet).mp (hqeq ▸ (mem_qClauseSet).mpr (hsub_j l hl))
        have hrep : st.reps.getD j 0 = st.reps[j]'(hinv.hlen ▸ hj) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hinv.hlen ▸ hj), Option.getD_some]
        dsimp only
        rw [hrep]
        exact ⟨rfl, quSimReuse_inv hinv qc hnt _ hk hsub (Or.inr ⟨j, hj, hqeq, rfl⟩),
          by simp [quSimReuse], fun m hm => Or.inl hm⟩
  | univRed u idx =>
      simp only [QResSpaceStep.isValid] at hs
      rcases h0 : st.cfgQ[idx]? with _ | c₀
      · rw [h0] at hs; cases hs
      · rw [h0] at hs
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hs
        rcases hs with ⟨⟨hqU_b, _⟩, hnt⟩
        have hidx_lt : idx < st.cfgQ.length := (List.getElem?_eq_some_iff.mp h0).1
        have hc₀_eq : st.cfgQ.getD idx [] = c₀ := by
          rw [List.getD_eq_getElem?_getD, h0, Option.getD_some]
        have hqU : quantOf Φ.qprefix u = some .univ := eq_of_beq hqU_b
        let cNew := univReduceClause u c₀
        have hcNew_sub : ∀ l ∈ c₀, isExistVar Φ.qprefix l.var = true → l ∈ cNew := fun l hl hql => by
          have hne : l.var ≠ u := by
            intro heq
            dsimp only [isExistVar] at hql
            rw [heq, hqU] at hql; cases hql
          exact mem_univReduceClause.mpr ⟨hl, hne⟩
        dsimp only [quSimStepReal, QResSpaceStep.next]
        rw [hc₀_eq]
        rcases hfs : findSameQSetIdx st.cfgQ cNew with _ | j
        · have hfresh := findSameQSetIdx_none hfs
          rcases hinv.hslots idx hidx_lt with ⟨hk, hsub_idx⟩
          have hsub : ∀ l ∈ st.cfgR[st.reps[idx]'(hinv.hlen ▸ hidx_lt)]'hk,
              ({ var := l.var.val, sign := l.sign } : QLit) ∈ cNew := fun l hl =>
            hcNew_sub _ (by
              have := hsub_idx l hl
              rwa [← (List.getElem?_eq_some_iff.mp h0).2]) ((hex l.var.val).mpr l.var.isLt)
          have hrep : st.reps.getD idx 0 = st.reps[idx]'(hinv.hlen ▸ hidx_lt) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hinv.hlen ▸ hidx_lt),
              Option.getD_some]
          dsimp only
          rw [hrep]
          exact ⟨rfl, quSimReuse_inv hinv cNew hnt _ hk hsub (Or.inl hfresh),
            by simp [quSimReuse], fun m hm => Or.inl hm⟩
        · rcases findSameQSetIdx_some hfs with ⟨hj, hqeq⟩
          rcases hinv.hslots j hj with ⟨hk, hsub_j⟩
          have hsub : ∀ l ∈ st.cfgR[st.reps[j]'(hinv.hlen ▸ hj)]'hk,
              ({ var := l.var.val, sign := l.sign } : QLit) ∈ cNew := fun l hl =>
            (mem_qClauseSet).mp (hqeq ▸ (mem_qClauseSet).mpr (hsub_j l hl))
          have hrep : st.reps.getD j 0 = st.reps[j]'(hinv.hlen ▸ hj) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hinv.hlen ▸ hj),
              Option.getD_some]
          dsimp only
          rw [hrep]
          exact ⟨rfl, quSimReuse_inv hinv cNew hnt _ hk hsub (Or.inr ⟨j, hj, hqeq, rfl⟩),
            by simp [quSimReuse], fun m hm => Or.inl hm⟩
  | resolve piv iL iR =>
      simp only [QResSpaceStep.isValid] at hs
      rcases hL : st.cfgQ[iL]? with _ | cL <;> rcases hR : st.cfgQ[iR]? with _ | cR
      · rw [hL] at hs; cases hs
      · rw [hL] at hs; cases hs
      · rw [hL, hR] at hs; cases hs
      · rw [hL, hR] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        rcases hs with ⟨⟨⟨_, _⟩, _⟩, hnt⟩
        have hiL : iL < st.cfgQ.length := (List.getElem?_eq_some_iff.mp hL).1
        have hiR : iR < st.cfgQ.length := (List.getElem?_eq_some_iff.mp hR).1
        have hcL_eq : st.cfgQ.getD iL [] = cL := by
          rw [List.getD_eq_getElem?_getD, hL, Option.getD_some]
        have hcR_eq : st.cfgQ.getD iR [] = cR := by
          rw [List.getD_eq_getElem?_getD, hR, Option.getD_some]
        let cNew := exactQResolvent cL cR piv
        dsimp only [quSimStepReal, QResSpaceStep.next]
        rw [hcL_eq, hcR_eq]
        rcases hfs : findSameQSetIdx st.cfgQ cNew with _ | j
        · have hfresh := findSameQSetIdx_none hfs
          rcases hinv.hslots iL hiL with ⟨hkL, hsubL⟩
          rcases hinv.hslots iR hiR with ⟨hkR, hsubR⟩
          have hrepL : st.reps.getD iL 0 = st.reps[iL]'(hinv.hlen ▸ hiL) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hinv.hlen ▸ hiL),
              Option.getD_some]
          have hrepR : st.reps.getD iR 0 = st.reps[iR]'(hinv.hlen ▸ hiR) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hinv.hlen ▸ hiR),
              Option.getD_some]
          by_cases hp : piv < M
          · simp only [hp, ↓reduceDIte]
            let v : Fin M := ⟨piv, hp⟩
            let bL := st.cfgR.getD (st.reps.getD iL 0) []
            let bR := st.cfgR.getD (st.reps.getD iR 0) []
            have hbL_eq : bL = st.cfgR[st.reps[iL]'(hinv.hlen ▸ hiL)]'hkL := by
              dsimp only [bL]; rw [hrepL, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hkL, Option.getD_some]
            have hbR_eq : bR = st.cfgR[st.reps[iR]'(hinv.hlen ▸ hiR)]'hkR := by
              dsimp only [bR]; rw [hrepR, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hkR, Option.getD_some]
            split_ifs with hL_not hR_not
            · have hL_nin : ({ var := v, sign := true } : Lit M) ∉ bL := by
                dsimp only [bL, v]; simpa [List.getD_eq_getElem?_getD] using hL_not
              have hsub : ∀ l ∈ st.cfgR[st.reps[iL]'(hinv.hlen ▸ hiL)]'hkL,
                  ({ var := l.var.val, sign := l.sign } : QLit) ∈ cNew := by
                intro l hl
                have hne : l ≠ { var := v, sign := true } := fun heq =>
                  hL_nin (hbL_eq ▸ (heq ▸ hl))
                have hql := hsubL l hl
                rw [(List.getElem?_eq_some_iff.mp hL).2] at hql
                exact mem_exactQResolvent.mpr (Or.inl ⟨hql, fun heq => hne (by
                  cases l; injection heq with hv hs; cases hs
                  exact congrArg (fun x => ({ var := x, sign := true } : Lit M))
                    (Fin.ext (by omega)))⟩)
              rw [hrepL]
              exact ⟨rfl, quSimReuse_inv hinv cNew hnt _ hkL hsub (Or.inl hfresh),
                by simp [quSimReuse], fun m hm => Or.inl hm⟩
            · have hR_nin : ({ var := v, sign := false } : Lit M) ∉ bR := by
                dsimp only [bR, v]; simpa [List.getD_eq_getElem?_getD] using hR_not
              have hsub : ∀ l ∈ st.cfgR[st.reps[iR]'(hinv.hlen ▸ hiR)]'hkR,
                  ({ var := l.var.val, sign := l.sign } : QLit) ∈ cNew := by
                intro l hl
                have hne : l ≠ { var := v, sign := false } := fun heq =>
                  hR_nin (hbR_eq ▸ (heq ▸ hl))
                have hql := hsubR l hl
                rw [(List.getElem?_eq_some_iff.mp hR).2] at hql
                exact mem_exactQResolvent.mpr (Or.inr ⟨hql, fun heq => hne (by
                  cases l; injection heq with hv hs; cases hs
                  exact congrArg (fun x => ({ var := x, sign := false } : Lit M))
                    (Fin.ext (by omega)))⟩)
              rw [hrepR]
              exact ⟨rfl, quSimReuse_inv hinv cNew hnt _ hkR hsub (Or.inl hfresh),
                by simp [quSimReuse], fun m hm => Or.inl hm⟩
            · have hL_in : ({ var := v, sign := true } : Lit M) ∈ bL := by
                dsimp only [bL, v]; simpa [List.getD_eq_getElem?_getD] using hL_not
              have hR_in : ({ var := v, sign := false } : Lit M) ∈ bR := by
                dsimp only [bR, v]; simpa [List.getD_eq_getElem?_getD] using hR_not
              have hsVal : (ResConfigStep.resolve v (st.reps.getD iL 0) (st.reps.getD iR 0)).isValid
                  cnf st.cfgR = true := by
                simp only [ResConfigStep.isValid, hrepL, hrepR, List.getElem?_eq_getElem hkL,
                  List.getElem?_eq_getElem hkR, Bool.and_eq_true, decide_eq_true_eq]
                exact ⟨hbL_eq ▸ hL_in, hbR_eq ▸ hR_in⟩
              have hsNext : (ResConfigStep.resolve v (st.reps.getD iL 0) (st.reps.getD iR 0)).next
                  st.cfgR = st.cfgR ++ [exactResolvent bL bR v] := rfl
              have hsub : ∀ l ∈ exactResolvent bL bR v,
                  ({ var := l.var.val, sign := l.sign } : QLit) ∈ cNew := by
                intro l hl
                rcases (mem_exactResolvent bL bR v l).mp hl with ⟨hl1, hne1⟩ | ⟨hl2, hne2⟩
                · have hl1' := hbL_eq ▸ hl1
                  have hql := hsubL l hl1'
                  rw [(List.getElem?_eq_some_iff.mp hL).2] at hql
                  exact mem_exactQResolvent.mpr (Or.inl ⟨hql, fun heq => hne1 (by
                    cases l; injection heq with hv hs; cases hs
                    exact congrArg (fun x => ({ var := x, sign := true } : Lit M))
                      (Fin.ext (by omega)))⟩)
                · have hl2' := hbR_eq ▸ hl2
                  have hql := hsubR l hl2'
                  rw [(List.getElem?_eq_some_iff.mp hR).2] at hql
                  exact mem_exactQResolvent.mpr (Or.inr ⟨hql, fun heq => hne2 (by
                    cases l; injection heq with hv hs; cases hs
                    exact congrArg (fun x => ({ var := x, sign := false } : Lit M))
                      (Fin.ext (by omega)))⟩)
              refine ⟨rfl, quSimAppend_inv hinv cNew hnt
                (.resolve v (st.reps.getD iL 0) (st.reps.getD iR 0)) (exactResolvent bL bR v)
                hsVal hsNext hsub hfresh, by simp [quSimAppend], fun m hm => ?_⟩
              dsimp only [quSimAppend] at hm ⊢
              rcases mem_resConfigTrace_append _ _ _ hm with h1 | h2
              · exact Or.inl h1
              · rw [hinv.hrunR] at h2
                simp only [resConfigTrace, ResConfigStep.next, List.mem_cons,
                  List.not_mem_nil, or_false] at h2
                rcases h2 with rfl | rfl
                · exact Or.inl (hinv.hrunR ▸ resConfigRun_mem_trace [] st.stepsR)
                · exact Or.inr rfl
          · simp only [hp, ↓reduceDIte]
            have hsub : ∀ l ∈ st.cfgR[st.reps[iL]'(hinv.hlen ▸ hiL)]'hkL,
                ({ var := l.var.val, sign := l.sign } : QLit) ∈ cNew := by
              intro l hl
              have hne : ({ var := l.var.val, sign := l.sign } : QLit) ≠ { var := piv, sign := true } := by
                intro heq; injection heq with hv; exact hp (hv ▸ l.var.isLt)
              have hql := hsubL l hl
              rw [(List.getElem?_eq_some_iff.mp hL).2] at hql
              exact mem_exactQResolvent.mpr (Or.inl ⟨hql, hne⟩)
            rw [hrepL]
            exact ⟨rfl, quSimReuse_inv hinv cNew hnt _ hkL hsub (Or.inl hfresh),
              by simp [quSimReuse], fun m hm => Or.inl hm⟩
        · rcases findSameQSetIdx_some hfs with ⟨hj, hqeq⟩
          rcases hinv.hslots j hj with ⟨hk, hsub_j⟩
          have hsub : ∀ l ∈ st.cfgR[st.reps[j]'(hinv.hlen ▸ hj)]'hk,
              ({ var := l.var.val, sign := l.sign } : QLit) ∈ cNew := fun l hl =>
            (mem_qClauseSet).mp (hqeq ▸ (mem_qClauseSet).mpr (hsub_j l hl))
          have hrep : st.reps.getD j 0 = st.reps[j]'(hinv.hlen ▸ hj) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hinv.hlen ▸ hj),
              Option.getD_some]
          dsimp only
          rw [hrep]
          exact ⟨rfl, quSimReuse_inv hinv cNew hnt _ hk hsub (Or.inr ⟨j, hj, hqeq, rfl⟩),
            by simp [quSimReuse], fun m hm => Or.inl hm⟩
  | erase keep =>
      simp only [QResSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
      rcases hs with ⟨hnd_k, hlt_k⟩
      dsimp only [quSimStepReal, QResSpaceStep.next]
      let repsAfter := keep.map fun i => st.reps.getD i 0
      let keepR := repsAfter.dedup
      have hnd_R : keepR.Nodup := List.nodup_dedup repsAfter
      have hlt_R : ∀ k ∈ keepR, k < st.cfgR.length := by
        intro k hk
        have hm := List.mem_dedup.mp hk
        rcases List.mem_map.mp hm with ⟨i, hi_k, rfl⟩
        have hi_lt : i < st.cfgQ.length := hlt_k i hi_k
        have hrep : st.reps.getD i 0 = st.reps[i]'(hinv.hlen ▸ hi_lt) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hinv.hlen ▸ hi_lt),
            Option.getD_some]
        rw [hrep]
        exact (hinv.hslots i hi_lt).1
      have hsVal : (ResConfigStep.erase keepR).isValid cnf st.cfgR = true := by
        simp only [ResConfigStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        exact ⟨hnd_R, hlt_R⟩
      have hval' : resConfigValid cnf [] (st.stepsR ++ [.erase keepR]) = true := by
        rw [resConfigValid_append, hinv.hvalR, hinv.hrunR]
        simp [resConfigValid, hsVal]
      have hrun' : resConfigRun [] (st.stepsR ++ [.erase keepR]) =
          keepR.map fun k => st.cfgR.getD k [] := by
        rw [resConfigRun_append, hinv.hrunR]; rfl
      have hinv' : QUSimInv M Φ cnf
          { cfgQ := keep.map fun i => st.cfgQ.getD i []
            cfgR := keepR.map fun k => st.cfgR.getD k []
            reps := repsAfter.map fun k => keepR.idxOf k
            stepsR := st.stepsR ++ [.erase keepR] } := by
        refine ⟨hval', hrun', ?_, ?_, ?_, ?_, ?_⟩
        · simp [repsAfter]
        · intro c hc
          rcases List.mem_map.mp hc with ⟨i, hi_k, rfl⟩
          have hi_lt : i < st.cfgQ.length := hlt_k i hi_k
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]
          exact hinv.hnonTaut _ (List.getElem_mem hi_lt)
        · intro j hj
          have hj_k : j < keep.length := by simpa using hj
          have hi_lt : keep[j]'hj_k < st.cfgQ.length := hlt_k _ (List.getElem_mem hj_k)
          have hmem_ra : st.reps.getD (keep[j]'hj_k) 0 ∈ repsAfter :=
            List.mem_map.mpr ⟨keep[j]'hj_k, List.getElem_mem hj_k, rfl⟩
          have hmem_kR : st.reps.getD (keep[j]'hj_k) 0 ∈ keepR := List.mem_dedup.mpr hmem_ra
          have hidx_lt : keepR.idxOf (st.reps.getD (keep[j]'hj_k) 0) < keepR.length :=
            List.idxOf_lt_length_iff.mpr hmem_kR
          let cfgR' := keepR.map fun k => st.cfgR.getD k []
          let reps' := repsAfter.map fun k => keepR.idxOf k
          have hreps_eq : reps'[j]'(by simp [reps', repsAfter]; exact hj_k) =
              keepR.idxOf (st.reps.getD (keep[j]'hj_k) 0) := by
            simp [reps', repsAfter]
          have h_lt_R : reps'[j]'(by simp [reps', repsAfter]; exact hj_k) < cfgR'.length := by
            rw [hreps_eq]; dsimp only [cfgR']; rw [List.length_map]; exact hidx_lt
          refine ⟨h_lt_R, fun l hl => ?_⟩
          have hgetR_eq : cfgR'[keepR.idxOf (st.reps.getD (keep[j]'hj_k) 0)]'(by
              dsimp only [cfgR']; rw [List.length_map]; exact hidx_lt) =
              st.cfgR.getD (st.reps.getD (keep[j]'hj_k) 0) [] := by
            dsimp only [cfgR']; rw [List.getElem_map, List.getElem_idxOf]
          have hl' : l ∈ st.cfgR.getD (st.reps.getD (keep[j]'hj_k) 0) [] := by
            have hl0 : l ∈ cfgR'[keepR.idxOf (st.reps.getD (keep[j]'hj_k) 0)]'(by
                dsimp only [cfgR']; rw [List.length_map]; exact hidx_lt) := by
              convert hl using 1
              congr 1
              exact hreps_eq.symm
            rwa [hgetR_eq] at hl0
          have hrep : st.reps.getD (keep[j]'hj_k) 0 = st.reps[keep[j]'hj_k]'(hinv.hlen ▸ hi_lt) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hinv.hlen ▸ hi_lt),
              Option.getD_some]
          rcases hinv.hslots (keep[j]'hj_k) hi_lt with ⟨hk, hsub⟩
          have hl'' : l ∈ st.cfgR[st.reps[keep[j]'hj_k]'(hinv.hlen ▸ hi_lt)]'hk := by
            rw [hrep, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
              Option.getD_some] at hl'
            exact hl'
          rw [List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt,
            Option.getD_some]
          exact hsub l hl''
        · intro r hr
          rw [List.length_map] at hr
          have hk_mem : keepR[r]'hr ∈ keepR := List.getElem_mem hr
          have hra_mem : keepR[r]'hr ∈ repsAfter := List.mem_dedup.mp hk_mem
          rcases List.getElem_of_mem hra_mem with ⟨j, hj, hj_eq⟩
          have hj_k : j < keep.length := by simpa [repsAfter] using hj
          refine ⟨j, by rw [List.length_map]; exact hj_k, ?_⟩
          let reps' := repsAfter.map fun k => keepR.idxOf k
          have hge_idx : keepR[keepR.idxOf (keepR[r]'hr)]'(List.idxOf_lt_length_iff.mpr hk_mem) =
              keepR[r]'hr := List.getElem_idxOf _
          have hidx_self : keepR.idxOf (keepR[r]'hr) = r :=
            hnd_R.getElem_inj_iff.mp hge_idx
          have hidx_eq : keepR.idxOf (repsAfter[j]'hj) = r := by
            rw [hj_eq]; exact hidx_self
          have heq_r : reps'[j]'(by simp [reps', repsAfter]; exact hj_k) = r := by
            simp only [reps', List.getElem_map]; exact hidx_eq
          exact heq_r
        · intro j₁ j₂ h₁ h₂ heq
          rw [List.length_map] at h₁ h₂
          have hi₁ : keep[j₁]'h₁ < st.cfgQ.length := hlt_k _ (List.getElem_mem h₁)
          have hi₂ : keep[j₂]'h₂ < st.cfgQ.length := hlt_k _ (List.getElem_mem h₂)
          rw [List.getElem_map, List.getElem_map] at heq
          have hg1 : st.cfgQ.getD (keep[j₁]'h₁) [] = st.cfgQ[keep[j₁]'h₁]'hi₁ := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, Option.getD_some]
          have hg2 : st.cfgQ.getD (keep[j₂]'h₂) [] = st.cfgQ[keep[j₂]'h₂]'hi₂ := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some]
          rw [hg1, hg2] at heq
          have hreq := hinv.hsetInj _ _ hi₁ hi₂ heq
          have hrep1 : st.reps.getD (keep[j₁]'h₁) 0 = st.reps[keep[j₁]'h₁]'(hinv.hlen ▸ hi₁) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hinv.hlen ▸ hi₁),
              Option.getD_some]
          have hrep2 : st.reps.getD (keep[j₂]'h₂) 0 = st.reps[keep[j₂]'h₂]'(hinv.hlen ▸ hi₂) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hinv.hlen ▸ hi₂),
              Option.getD_some]
          simp only [List.getElem_map, repsAfter, hrep1, hrep2, hreq]
      refine ⟨rfl, hinv', by simp, fun m hm => ?_⟩
      rcases mem_resConfigTrace_append _ _ _ hm with h1 | h2
      · exact Or.inl h1
      · rw [hinv.hrunR] at h2
        simp only [resConfigTrace, ResConfigStep.next, List.mem_cons, List.not_mem_nil,
          or_false] at h2
        rcases h2 with rfl | rfl
        · exact Or.inl (hinv.hrunR ▸ resConfigRun_mem_trace [] st.stepsR)
        · exact Or.inr rfl

/-- Generic downward projection of any `QUResSpaceProof Φ` satisfying existential
variable separation `hex` and clause projection `hmat` onto `ResConfigProof cnf`,
preserving `clauseSpace`, `totalSpace`, `varSpace`, and `length`. -/
theorem quResSpace_to_resConfig_proj {M : Nat} {Φ : PCNF} {cnf : CNF M}
    (hex : ∀ v, isExistVar Φ.qprefix v = true ↔ v < M)
    (hmat : ∀ qc ∈ Φ.matrix, isNonTaut qc = true →
      ∃ B ∈ cnf, ∀ l ∈ B, ({ var := l.var.val, sign := l.sign } : QLit) ∈ qc)
    (π : QUResSpaceProof Φ) :
    ∃ πr : ResConfigProof cnf,
      πr.clauseSpace ≤ π.clauseSpace ∧
      πr.totalSpace ≤ π.totalSpace ∧
      πr.varSpace ≤ π.varSpace ∧
      πr.length ≤ π.length := by
  let init : QUSimState M cnf := ⟨[], [], [], []⟩
  have hinv0 : QUSimInv M Φ cnf init :=
    ⟨rfl, rfl, rfl, (fun _ h => by cases h),
      (fun _ hi => False.elim (Nat.not_lt_zero _ hi)),
      (fun _ hk => False.elim (Nat.not_lt_zero _ hk)),
      (fun _ _ h => False.elim (Nat.not_lt_zero _ h))⟩
  have hfold : ∀ (ss : List QResSpaceStep) (st : QUSimState M cnf),
      QUSimInv M Φ cnf st →
      qResSpaceValid true Φ st.cfgQ ss = true →
      let stF := ss.foldl (quSimStepReal cnf hmat) st
      stF.cfgQ = qResSpaceRun st.cfgQ ss ∧
      QUSimInv M Φ cnf stF ∧
      stF.stepsR.length ≤ st.stepsR.length + ss.length ∧
      (∀ m ∈ resConfigTrace [] stF.stepsR,
        m ∈ resConfigTrace [] st.stepsR ∨
        ∃ cfg ∈ qResSpaceTrace st.cfgQ ss,
          cfgResClauseSpace m ≤ qCfgClauseSpace cfg ∧
          cfgResTotalSpace m ≤ qCfgTotalSpace cfg ∧
          cfgResVarSpace m ≤ qCfgVarSpace cfg) := by
    intro ss
    induction ss with
    | nil =>
        intro st hinv _
        refine ⟨rfl, hinv, Nat.le_refl _, fun m hm => Or.inl hm⟩
    | cons s ss ih =>
        intro st hinv hval
        simp only [qResSpaceValid, Bool.and_eq_true] at hval
        have h1 := quSimStepReal_spec hex hmat true st s hinv hval.1
        have hih := ih (quSimStepReal cnf hmat st s) h1.2.1 (h1.1 ▸ hval.2)
        have hsp_st : cfgResClauseSpace (quSimStepReal cnf hmat st s).cfgR ≤
            qCfgClauseSpace (s.next st.cfgQ) := by
          rw [← h1.1]; exact (quSimInv_space_bounds h1.2.1).1
        have htot_st : cfgResTotalSpace (quSimStepReal cnf hmat st s).cfgR ≤
            qCfgTotalSpace (s.next st.cfgQ) := by
          rw [← h1.1]; exact (quSimInv_space_bounds h1.2.1).2.1
        have hvs_st : cfgResVarSpace (quSimStepReal cnf hmat st s).cfgR ≤
            qCfgVarSpace (s.next st.cfgQ) := by
          rw [← h1.1]; exact (quSimInv_space_bounds h1.2.1).2.2
        refine ⟨by simpa [List.foldl, qResSpaceRun, h1.1] using hih.1,
          hih.2.1,
          by dsimp only [List.foldl]; have := hih.2.2.1; have := h1.2.2.1; simp; omega,
          fun m hm => ?_⟩
        rcases hih.2.2.2 m hm with hm1 | ⟨cfg, hcfg, hcs, htot, hvs⟩
        · rcases h1.2.2.2 m hm1 with hm0 | rfl
          · exact Or.inl hm0
          · refine Or.inr ⟨s.next st.cfgQ, ?_, hsp_st, htot_st, hvs_st⟩
            dsimp only [qResSpaceTrace]
            cases ss <;> exact List.mem_cons_of_mem _ List.mem_cons_self
        · refine Or.inr ⟨cfg, List.mem_cons_of_mem _ ?_, hcs, htot, hvs⟩
          rwa [← h1.1]
  have hres := hfold π.steps init hinv0 π.valid
  let stF := π.steps.foldl (quSimStepReal cnf hmat) init
  have hnilQ : [] ∈ stF.cfgQ := by rw [hres.1]; exact π.derives_nil
  rcases List.getElem_of_mem hnilQ with ⟨i, hi, heq⟩
  rcases hres.2.1.hslots i hi with ⟨hk, hsub⟩
  have hk_nil : stF.cfgR[stF.reps[i]'(hres.2.1.hlen ▸ hi)]'hk = [] := by
    cases hc : stF.cfgR[stF.reps[i]'(hres.2.1.hlen ▸ hi)]'hk with
    | nil => rfl
    | cons l _ =>
        have hmem := hsub l (by rw [hc]; simp)
        rw [heq] at hmem; cases hmem
  have hnilR : [] ∈ stF.cfgR := hk_nil ▸ List.getElem_mem hk
  let πr : ResConfigProof cnf := ⟨stF.stepsR, hres.2.1.hvalR, hres.2.1.hrunR ▸ hnilR⟩
  refine ⟨πr, ?_, ?_, ?_, by simpa [πr, ResConfigProof.length, QUResSpaceProof.length, init] using hres.2.2.1⟩
  · refine resConfigTraceClauseSpace_le _ _ _ fun m hm => ?_
    rcases hres.2.2.2 m hm with h0 | ⟨cfg, hcfg, hcs, _, _⟩
    · simp only [init, resConfigTrace, List.mem_singleton] at h0; subst h0
      simp only [cfgResClauseSpace, List.map_nil, List.toFinset_nil, Finset.card_empty]
      exact Nat.zero_le _
    · exact Nat.le_trans hcs (qCfgClauseSpace_le_quResSpace_clauseSpace π hcfg)
  · refine resConfigTraceTotalSpace_le _ _ _ fun m hm => ?_
    rcases hres.2.2.2 m hm with h0 | ⟨cfg, hcfg, _, htot, _⟩
    · simp only [init, resConfigTrace, List.mem_singleton] at h0; subst h0
      simp only [cfgResTotalSpace, List.map_nil, List.toFinset_nil, Finset.sum_empty]
      exact Nat.zero_le _
    · exact Nat.le_trans htot (qCfgTotalSpace_le_quResSpace_totalSpace π hcfg)
  · refine resConfigTraceVarSpace_le _ _ _ fun m hm => ?_
    rcases hres.2.2.2 m hm with h0 | ⟨cfg, hcfg, _, _, hvs⟩
    · simp only [init, resConfigTrace, List.mem_singleton] at h0; subst h0
      simp only [cfgResVarSpace, cfgVarSet, List.flatMap_nil, List.toFinset_nil, Finset.card_empty]
      exact Nat.zero_le _
    · exact Nat.le_trans hvs (foldl_max_le_mem qCfgVarSpace _ 0 hcfg)

private theorem qGateCNF_hex {m : Nat} (cnf : CNF m) (v : Nat) :
    isExistVar (qGateCNF cnf).qprefix v = true ↔ v < m := by
  dsimp only [qGateCNF, isExistVar]
  constructor
  · intro hv
    have hqe := eq_of_beq hv
    have hmem : (Quant.exist, v) ∈ (qGateCNF cnf).qprefix := mem_prefix_of_quant_eq hqe
    have hm : v ∈ (qGateCNF cnf).qprefix.map Prod.snd :=
      List.mem_map.mpr ⟨(Quant.exist, v), hmem, rfl⟩
    change v ∈ prefixVars (qGatePrefix m) at hm
    rw [prefixVars_qGatePrefix] at hm
    rcases List.mem_cons.mp hm with rfl | hr
    · rw [quantOf_qGatePrefix_univ] at hqe; cases hqe
    · exact List.mem_range.mp hr
  · intro hv; simp [quantOf_qGatePrefix_exist hv]

private theorem qGateCNF_huniv {m : Nat} (cnf : CNF m) {v : Nat}
    (hv : isUnivVar (qGateCNF cnf).qprefix v = true) : m ≤ v := by
  dsimp only [qGateCNF, isUnivVar] at hv
  have hqu := eq_of_beq hv
  have hmem : (Quant.univ, v) ∈ (qGateCNF cnf).qprefix := mem_prefix_of_quant_eq hqu
  have hm : v ∈ (qGateCNF cnf).qprefix.map Prod.snd :=
    List.mem_map.mpr ⟨(Quant.univ, v), hmem, rfl⟩
  change v ∈ prefixVars (qGatePrefix m) at hm
  rw [prefixVars_qGatePrefix] at hm
  rcases List.mem_cons.mp hm with rfl | hr
  · exact Nat.le_refl v
  · rw [quantOf_qGatePrefix_exist (List.mem_range.mp hr)] at hqu; cases hqu

private theorem qGateCNF_hmat {m : Nat} (cnf : CNF m) :
    ∀ qc ∈ (qGateCNF cnf).matrix, isNonTaut qc = true →
      ∃ B ∈ cnf, ∀ l ∈ B, ({ var := l.var.val, sign := l.sign } : QLit) ∈ qc := by
  intro qc hqc _
  dsimp only [qGateCNF, qGateMatrix] at hqc
  rcases List.mem_append.mp hqc with hpos | hneg
  · rcases List.mem_map.mp hpos with ⟨B, hBm, rfl⟩
    exact ⟨B, hBm, fun l hl => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, hl, rfl⟩)⟩
  · rcases List.mem_map.mp hneg with ⟨B, hBm, rfl⟩
    exact ⟨B, hBm, fun l hl => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, hl, rfl⟩)⟩

/-- Project any `QResSpaceProof (qGateCNF cnf)` down to `ResConfigProof cnf`, preserving
`clauseSpace`, `totalSpace`, `varSpace`, and `length`. -/
theorem qResSpace_to_resConfig_qGate {m : Nat} {cnf : CNF m}
    (π : QResSpaceProof (qGateCNF cnf)) :
    ∃ πr : ResConfigProof cnf,
      πr.clauseSpace ≤ π.clauseSpace ∧
      πr.totalSpace ≤ π.totalSpace ∧
      πr.varSpace ≤ π.varSpace ∧
      πr.length ≤ π.length :=
  quResSpace_to_resConfig_proj (qGateCNF_hex cnf) (qGateCNF_hmat cnf) π.toQUResSpace

/-- Project any `QUResSpaceProof (qGateCNF cnf)` down to `ResConfigProof cnf`, preserving
`clauseSpace`, `totalSpace`, `varSpace`, and `length`. -/
theorem quResSpace_to_resConfig_qGate {m : Nat} {cnf : CNF m}
    (π : QUResSpaceProof (qGateCNF cnf)) :
    ∃ πr : ResConfigProof cnf,
      πr.clauseSpace ≤ π.clauseSpace ∧
      πr.totalSpace ≤ π.totalSpace ∧
      πr.varSpace ≤ π.varSpace ∧
      πr.length ≤ π.length :=
  quResSpace_to_resConfig_proj (qGateCNF_hex cnf) (qGateCNF_hmat cnf) π

/-- Project any `LDQResSpaceProof (qGateCNF cnf)` down to `ResConfigProof cnf`, preserving
`clauseSpace`, `totalSpace`, and `length`. -/
theorem ldQResSpace_to_resConfig_qGate {m : Nat} {cnf : CNF m}
    (π : LDQResSpaceProof (qGateCNF cnf)) :
    ∃ πr : ResConfigProof cnf,
      πr.clauseSpace ≤ π.clauseSpace ∧
      πr.totalSpace ≤ π.totalSpace ∧
      πr.length ≤ π.length :=
  ldQRes_to_resConfig_proj (qGateCNF_hex cnf) (fun _ hv => qGateCNF_huniv cnf hv)
    (qGateCNF_hmat cnf) π

/-- Project any `ForallExpSpaceProof (qGateCNF cnf)` down to `ResConfigProof cnf`, preserving
`clauseSpace`, `totalSpace`, `varSpace`, and `length`. -/
theorem forallExpSpace_to_resConfig_qGate {m : Nat} {cnf : CNF m}
    (π : ForallExpSpaceProof (qGateCNF cnf)) :
    ∃ πr : ResConfigProof cnf,
      πr.clauseSpace ≤ π.clauseSpace ∧
      πr.totalSpace ≤ π.totalSpace ∧
      πr.varSpace ≤ π.varSpace ∧
      πr.length ≤ π.length := by
  cases m with
  | zero =>
      have hu : cnf.Unsatisfiable := (evalPCNF_qGateCNF_eq_false_iff cnf).mp (forallExpSpace_sound π)
      have hnil : [] ∈ cnf := by
        by_contra hne
        have hsat : CNF.eval cnf (fun i => Fin.elim0 i) = true := by
          apply (CNF.eval_eq_true_iff _ _).mpr
          intro c hc
          cases c with
          | nil => exact False.elim (hne hc)
          | cons l _ => exact Fin.elim0 l.var
        rw [hu (fun i => Fin.elim0 i)] at hsat; cases hsat
      let πr : ResConfigProof cnf := ⟨[.download []], by simp [resConfigValid, ResConfigStep.isValid, hnil],
        by simp [resConfigRun, ResConfigStep.next]⟩
      have hlen_pos : 1 ≤ π.length := by
        cases hs : π.configProof.steps with
        | nil => have hd := π.configProof.derives_nil; simp [hs, resConfigRun] at hd
        | cons _ _ => simp [ForallExpSpaceProof.length, ResConfigProof.length, hs]
      exact ⟨πr, by simp [πr, ResConfigProof.clauseSpace, resConfigTraceClauseSpace, resConfigTrace,
        ResConfigStep.next, cfgResClauseSpace, ForallExpSpaceProof.one_le_clauseSpace π],
        by simp [πr, ResConfigProof.totalSpace, resConfigTraceTotalSpace, resConfigTrace,
          ResConfigStep.next, cfgResTotalSpace, clauseSet],
        by simp [πr, ResConfigProof.varSpace, resConfigTraceVarSpace, resConfigTrace,
          ResConfigStep.next, cfgResVarSpace, cfgVarSet],
        by simpa [πr, ResConfigProof.length] using hlen_pos⟩
  | succ m₀ =>
      let N := m₀ + 1
      let φ : Lit π.annVars.length → Lit N := fun bl =>
        let av := π.annVars[bl.var.val]'bl.var.isLt
        if hlt : av.var < N then { var := ⟨av.var, hlt⟩, sign := bl.sign }
        else { var := ⟨0, Nat.succ_pos m₀⟩, sign := bl.sign }
      let vmap : Fin π.annVars.length → Fin N := fun idx =>
        let av := π.annVars[idx.val]'idx.isLt
        if hlt : av.var < N then ⟨av.var, hlt⟩ else ⟨0, Nat.succ_pos m₀⟩
      have hneg : ∀ l : Lit π.annVars.length, φ (litNeg l) = litNeg (φ l) := by
        intro l; dsimp only [φ, litNeg]; split_ifs <;> rfl
      have hvmap : ∀ l : Lit π.annVars.length, (φ l).var = vmap l.var := by
        intro l; dsimp only [φ, vmap]; split_ifs <;> rfl
      have hax : ∀ A ∈ expandedCNF (qGateCNF cnf) π.annVars π.instantiations,
          (∃ w : Fin N, { var := w, sign := true } ∈ A.map φ ∧
            { var := w, sign := false } ∈ A.map φ) ∨
          ∃ B ∈ cnf, ∀ l ∈ B, l ∈ A.map φ := by
        intro A hA
        rcases List.mem_filterMap.mp hA with ⟨⟨qc, uMap⟩, _, hsome⟩
        dsimp only [expandAxiom] at hsome
        split_ifs at hsome with hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        rcases expandExistLits_mem_map hsome with ⟨hex1, _⟩
        have hB : ∃ B ∈ cnf, ∀ l ∈ B, ({ var := l.var.val, sign := l.sign } : QLit) ∈ qc := by
          dsimp only [qGateCNF, qGateMatrix] at hok
          rcases List.mem_append.mp hok.1 with hpos | hneg'
          · rcases List.mem_map.mp hpos with ⟨B, hBm, rfl⟩
            exact ⟨B, hBm, fun l hl => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, hl, rfl⟩)⟩
          · rcases List.mem_map.mp hneg' with ⟨B, hBm, rfl⟩
            exact ⟨B, hBm, fun l hl => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, hl, rfl⟩)⟩
        rcases hB with ⟨B, hBm, hBsub⟩
        right; refine ⟨B, hBm, fun l hl => ?_⟩
        have hq : (quantOf (qGateCNF cnf).qprefix l.var.val == some .exist) = true :=
          beq_iff_eq.mpr (quantOf_qGatePrefix_exist l.var.isLt)
        rcases hex1 { var := l.var.val, sign := l.sign } (hBsub l hl) hq with ⟨idx, hann, hs⟩
        refine List.mem_map.mpr ⟨⟨idx, l.sign⟩, hs, ?_⟩
        have hv : (π.annVars[idx.val]'idx.isLt).var = l.var.val := by
          rw [hann]; rfl
        have hltN : (π.annVars[idx.val]'idx.isLt).var < N := hv ▸ l.var.isLt
        dsimp only [φ]
        simp only [hltN, ↓reduceDIte]
        exact congrArg (fun x => ({ var := x, sign := l.sign } : Lit N)) (Fin.ext hv)
      exact propSubstSim_varSpace φ hneg hax vmap hvmap π.configProof

/-! ## Section 3: Upward `Q-Res` Space Embedding & Lifted `Π₂` Space Lower Bounds -/

private def gateLiftStep (m : Nat) : QResSpaceStep → QResSpaceStep
  | .download c => .download ({ var := m, sign := true } :: c)
  | .univRed u idx => .univRed u idx
  | .resolve piv iL iR => .resolve piv iL iR
  | .erase keep => .erase keep

private def GateLiftInv (m : Nat) (cfgE cfgQ : List QClause) : Prop :=
  cfgQ.length = cfgE.length ∧
  (∀ c ∈ cfgE, ∀ l ∈ c, l.var < m) ∧
  (∀ c ∈ cfgE, isNonTaut c = true) ∧
  (∀ c ∈ cfgQ, isNonTaut c = true) ∧
  (∀ i (hi : i < cfgE.length) (hiQ : i < cfgQ.length),
    let cE := cfgE[i]'hi
    let cQ := cfgQ[i]'hiQ
    { var := m, sign := true } ∈ cQ ∧
    (∀ l ∈ cQ, l.var < m ∨ l = { var := m, sign := true }) ∧
    (∀ l, l ∈ cE ↔ l.var < m ∧ l ∈ cQ))

private theorem gateLift_step_spec {m : Nat} (cnf : CNF m)
    (cfgE cfgQ : List QClause) (s : QResSpaceStep)
    (hinv : GateLiftInv m cfgE cfgQ)
    (hs : s.isValid false (embedExistentialCNF cnf) cfgE = true) :
    (gateLiftStep m s).isValid false (qGateCNF cnf) cfgQ = true ∧
    GateLiftInv m (s.next cfgE) ((gateLiftStep m s).next cfgQ) := by
  rcases hinv with ⟨hlen, hltE, hntE, hntQ, hcorr⟩
  cases s with
  | download c =>
      simp only [QResSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases List.mem_map.mp hs.1 with ⟨B, hBm, rfl⟩
      have hc_lt : ∀ l ∈ clauseToQClause B, l.var < m := by
        intro l hl; rcases List.mem_map.mp hl with ⟨bl, _, rfl⟩; exact bl.var.isLt
      have hc_m : ({ var := m, sign := true } :: clauseToQClause B) ∈ (qGateCNF cnf).matrix :=
        List.mem_append_left _ (List.mem_map.mpr ⟨B, hBm, rfl⟩)
      have hnt' : isNonTaut ({ var := m, sign := true } :: clauseToQClause B) = true := by
        by_contra hf
        have htf : isTautology ({ var := m, sign := true } :: clauseToQClause B) = true := by
          cases ht : isTautology ({ var := m, sign := true } :: clauseToQClause B)
          · simp [isNonTaut, ht] at hf
          · rfl
        rcases List.any_eq_true.mp htf with ⟨l, hl, hcomp⟩
        have hl' := of_decide_eq_true hcomp
        rcases List.mem_cons.mp hl with rfl | h1 <;> rcases List.mem_cons.mp hl' with h2 | h2
        · cases h2
        · have := hc_lt _ h2; dsimp at this; omega
        · have hv := congrArg QLit.var h2; dsimp at hv; have := hc_lt l h1; omega
        · exact nonTaut_no_complementary hs.2 h1 h2
      refine ⟨by simp [gateLiftStep, QResSpaceStep.isValid, hc_m, hnt'],
        by simp [gateLiftStep, QResSpaceStep.next, hlen], ?_, ?_, ?_, ?_⟩
      · intro q hq l hl
        rcases List.mem_append.mp hq with h1 | h2
        · exact hltE q h1 l hl
        · rw [List.mem_singleton.mp h2] at hl; exact hc_lt l hl
      · intro q hq
        rcases List.mem_append.mp hq with h1 | h2
        · exact hntE q h1
        · rw [List.mem_singleton.mp h2]; exact hs.2
      · intro q hq
        rcases List.mem_append.mp hq with h1 | h2
        · exact hntQ q h1
        · rw [List.mem_singleton.mp h2]; exact hnt'
      · intro i hi hiQ
        dsimp only [gateLiftStep, QResSpaceStep.next] at hi hiQ ⊢
        rw [List.length_append, List.length_singleton] at hi hiQ
        by_cases hilt : i < cfgE.length
        · have hiQ' : i < cfgQ.length := hlen ▸ hilt
          have h1 := hcorr i hilt hiQ'
          simpa [hilt, hiQ'] using h1
        · have hie : i = cfgE.length := by omega
          subst hie
          let cfgE' := cfgE ++ [clauseToQClause B]
          let cfgQ' := cfgQ ++ [{ var := m, sign := true } :: clauseToQClause B]
          have hi_new : cfgE.length < cfgE'.length := by simp [cfgE']
          have hiQ_new : cfgE.length < cfgQ'.length := by simp [cfgQ', hlen]
          have hge1 : cfgE'[cfgE.length]'hi_new = clauseToQClause B := by simp [cfgE']
          have hge2 : cfgQ'[cfgE.length]'hiQ_new =
              { var := m, sign := true } :: clauseToQClause B := by
            simp [cfgQ', hlen]
          change { var := m, sign := true } ∈ cfgQ'[cfgE.length]'hiQ_new ∧
            (∀ l ∈ cfgQ'[cfgE.length]'hiQ_new, l.var < m ∨ l = { var := m, sign := true }) ∧
            (∀ l, l ∈ cfgE'[cfgE.length]'hi_new ↔ l.var < m ∧ l ∈ cfgQ'[cfgE.length]'hiQ_new)
          rw [hge1, hge2]
          refine ⟨List.mem_cons_self, fun l hl => ?_, fun l => ?_⟩
          · rcases List.mem_cons.mp hl with rfl | hr
            · exact Or.inr rfl
            · exact Or.inl (hc_lt l hr)
          · constructor
            · intro hl; exact ⟨hc_lt l hl, List.mem_cons_of_mem _ hl⟩
            · rintro ⟨hlt, hl⟩
              rcases List.mem_cons.mp hl with rfl | hr
              · exact False.elim (Nat.lt_irrefl m hlt)
              · exact hr
  | univRed u idx =>
      simp only [QResSpaceStep.isValid] at hs
      rcases h0 : cfgE[idx]? with _ | c₀
      · rw [h0] at hs; cases hs
      · rw [h0] at hs; simp only [Bool.and_eq_true] at hs
        exact False.elim (quantOf_embedExistentialPrefix_ne_univ m u (eq_of_beq hs.1.1))
  | resolve piv iL iR =>
      simp only [QResSpaceStep.isValid] at hs
      rcases hL : cfgE[iL]? with _ | cL <;> rcases hR : cfgE[iR]? with _ | cR
      · rw [hL] at hs; cases hs
      · rw [hL] at hs; cases hs
      · rw [hL, hR] at hs; cases hs
      · rw [hL, hR] at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        rcases hs with ⟨⟨⟨_, hpL⟩, hpR⟩, hnt_res⟩
        have hiL : iL < cfgE.length := (List.getElem?_eq_some_iff.mp hL).1
        have hiR : iR < cfgE.length := (List.getElem?_eq_some_iff.mp hR).1
        have hcL : cL = cfgE[iL]'hiL := (List.getElem?_eq_some_iff.mp hL).2.symm
        have hcR : cR = cfgE[iR]'hiR := (List.getElem?_eq_some_iff.mp hR).2.symm
        have hpiv_lt : piv < m := hltE cL (List.mem_of_getElem? hL) _ hpL
        have hqP_gate : quantOf (qGateCNF cnf).qprefix piv = some .exist :=
          quantOf_qGatePrefix_exist hpiv_lt
        let qL := cfgQ[iL]'(hlen ▸ hiL)
        let qR := cfgQ[iR]'(hlen ▸ hiR)
        have hqL_some : cfgQ[iL]? = some qL := List.getElem?_eq_getElem (hlen ▸ hiL)
        have hqR_some : cfgQ[iR]? = some qR := List.getElem?_eq_getElem (hlen ▸ hiR)
        have hcorrL := hcorr iL hiL (hlen ▸ hiL)
        have hcorrR := hcorr iR hiR (hlen ▸ hiR)
        have hqL_lt : { var := piv, sign := true } ∈ qL :=
          (hcorrL.2.2 ⟨piv, true⟩).mp (hcL ▸ hpL) |>.2
        have hqR_lt : { var := piv, sign := false } ∈ qR :=
          (hcorrR.2.2 ⟨piv, false⟩).mp (hcR ▸ hpR) |>.2
        have hres_m : { var := m, sign := true } ∈ exactQResolvent qL qR piv := by
          apply mem_exactQResolvent.mpr; left
          refine ⟨hcorrL.1, fun heq => ?_⟩
          have hv := congrArg QLit.var heq; dsimp at hv; omega
        have hres_inv : ∀ l ∈ exactQResolvent qL qR piv,
            l.var < m ∨ l = { var := m, sign := true } := by
          intro l hl
          rcases mem_exactQResolvent.mp hl with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hcorrL.2.1 l h1
          · exact hcorrR.2.1 l h2
        have hres_iff : ∀ l, l ∈ exactQResolvent cL cR piv ↔
            l.var < m ∧ l ∈ exactQResolvent qL qR piv := by
          intro l; rw [mem_exactQResolvent, mem_exactQResolvent]
          constructor
          · rintro (⟨h1, hne1⟩ | ⟨h2, hne2⟩)
            · have h1' := (hcorrL.2.2 l).mp (hcL ▸ h1)
              exact ⟨h1'.1, Or.inl ⟨h1'.2, hne1⟩⟩
            · have h2' := (hcorrR.2.2 l).mp (hcR ▸ h2)
              exact ⟨h2'.1, Or.inr ⟨h2'.2, hne2⟩⟩
          · rintro ⟨hlt, ⟨h1, hne1⟩ | ⟨h2, hne2⟩⟩
            · exact Or.inl ⟨hcL ▸ (hcorrL.2.2 l).mpr ⟨hlt, h1⟩, hne1⟩
            · exact Or.inr ⟨hcR ▸ (hcorrR.2.2 l).mpr ⟨hlt, h2⟩, hne2⟩
        have hnt_qres : isNonTaut (exactQResolvent qL qR piv) = true := by
          by_contra hf
          have htf : isTautology (exactQResolvent qL qR piv) = true := by
            cases ht : isTautology (exactQResolvent qL qR piv)
            · simp [isNonTaut, ht] at hf
            · rfl
          rcases List.any_eq_true.mp htf with ⟨l, hl, hcomp⟩
          have hl' := of_decide_eq_true hcomp
          rcases hres_inv l hl with hlt1 | rfl
          · have hlt2 : ({ var := l.var, sign := !l.sign } : QLit).var < m := hlt1
            exact nonTaut_no_complementary hnt_res ((hres_iff l).mpr ⟨hlt1, hl⟩)
              ((hres_iff _).mpr ⟨hlt2, hl'⟩)
          · rcases hres_inv _ hl' with hlt2 | heq2
            · dsimp at hlt2; omega
            · cases heq2
        have hcL_d : cfgE.getD iL [] = cL := by
          rw [List.getD_eq_getElem?_getD, hL, Option.getD_some]
        have hcR_d : cfgE.getD iR [] = cR := by
          rw [List.getD_eq_getElem?_getD, hR, Option.getD_some]
        have hqL_d : cfgQ.getD iL [] = qL := by
          rw [List.getD_eq_getElem?_getD, hqL_some, Option.getD_some]
        have hqR_d : cfgQ.getD iR [] = qR := by
          rw [List.getD_eq_getElem?_getD, hqR_some, Option.getD_some]
        refine ⟨by simp [gateLiftStep, QResSpaceStep.isValid, hqL_some, hqR_some, hqP_gate,
            hqL_lt, hqR_lt, hnt_qres],
          by simp [gateLiftStep, QResSpaceStep.next, hlen], ?_, ?_, ?_, ?_⟩
        · intro q hq l hl
          dsimp only [QResSpaceStep.next] at hq
          rcases List.mem_append.mp hq with h1 | h2
          · exact hltE q h1 l hl
          · rw [List.mem_singleton.mp h2, hcL_d, hcR_d] at hl
            rcases mem_exactQResolvent.mp hl with ⟨hl1, _⟩ | ⟨hl2, _⟩
            · exact hltE _ (List.mem_of_getElem? hL) l hl1
            · exact hltE _ (List.mem_of_getElem? hR) l hl2
        · intro q hq
          dsimp only [QResSpaceStep.next] at hq
          rcases List.mem_append.mp hq with h1 | h2
          · exact hntE q h1
          · rw [List.mem_singleton.mp h2, hcL_d, hcR_d]; exact hnt_res
        · intro q hq
          dsimp only [gateLiftStep, QResSpaceStep.next] at hq
          rcases List.mem_append.mp hq with h1 | h2
          · exact hntQ q h1
          · rw [List.mem_singleton.mp h2, hqL_d, hqR_d]; exact hnt_qres
        · intro i hi hiQ
          dsimp only [gateLiftStep, QResSpaceStep.next] at hi hiQ ⊢
          rw [List.length_append, List.length_singleton] at hi hiQ
          by_cases hilt : i < cfgE.length
          · have hiQ' : i < cfgQ.length := hlen ▸ hilt
            have h1 := hcorr i hilt hiQ'
            simpa [hilt, hiQ'] using h1
          · have hie : i = cfgE.length := by omega
            subst hie
            let cfgE' := cfgE ++ [exactQResolvent (cfgE.getD iL []) (cfgE.getD iR []) piv]
            let cfgQ' := cfgQ ++ [exactQResolvent (cfgQ.getD iL []) (cfgQ.getD iR []) piv]
            have hi_new : cfgE.length < cfgE'.length := by simp [cfgE']
            have hiQ_new : cfgE.length < cfgQ'.length := by simp [cfgQ', hlen]
            have hge1 : cfgE'[cfgE.length]'hi_new = exactQResolvent cL cR piv := by
              simp [cfgE', List.getD_eq_getElem?_getD, hL, hR]
            have hge2 : cfgQ'[cfgE.length]'hiQ_new = exactQResolvent qL qR piv := by
              simp [cfgQ', hlen, List.getD_eq_getElem?_getD, hqL_some, hqR_some]
            change { var := m, sign := true } ∈ cfgQ'[cfgE.length]'hiQ_new ∧
              (∀ l ∈ cfgQ'[cfgE.length]'hiQ_new, l.var < m ∨ l = { var := m, sign := true }) ∧
              (∀ l, l ∈ cfgE'[cfgE.length]'hi_new ↔ l.var < m ∧ l ∈ cfgQ'[cfgE.length]'hiQ_new)
            rw [hge1, hge2]; exact ⟨hres_m, hres_inv, hres_iff⟩
  | erase keep =>
      simp only [QResSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
      rcases hs with ⟨hnd, hlt_k⟩
      refine ⟨by simp only [gateLiftStep, QResSpaceStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true]; exact ⟨hnd, fun i hi => hlen ▸ hlt_k i hi⟩,
        by simp [gateLiftStep, QResSpaceStep.next], ?_, ?_, ?_, ?_⟩
      · intro q hq l hl
        rcases List.mem_map.mp hq with ⟨i, hi_k, rfl⟩
        have hi := hlt_k i hi_k
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hl
        exact hltE _ (List.getElem_mem hi) l hl
      · intro q hq
        rcases List.mem_map.mp hq with ⟨i, hi_k, rfl⟩
        have hi := hlt_k i hi_k
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact hntE _ (List.getElem_mem hi)
      · intro q hq
        rcases List.mem_map.mp hq with ⟨i, hi_k, rfl⟩
        have hi := hlt_k i hi_k
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ hi), Option.getD_some]
        exact hntQ _ (List.getElem_mem (hlen ▸ hi))
      · intro j hj hjQ
        dsimp only [gateLiftStep, QResSpaceStep.next] at hj hjQ ⊢
        rw [List.length_map] at hj hjQ
        have hi := hlt_k _ (List.getElem_mem hj)
        simp only [List.getElem_map, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlen ▸ hi), Option.getD_some]
        exact hcorr (keep[j]'hj) hi (hlen ▸ hi)

private theorem gateLiftInv_clauseSpace_le {m : Nat} {cfgE cfgQ : List QClause}
    (hinv : GateLiftInv m cfgE cfgQ) : qCfgClauseSpace cfgQ ≤ qCfgClauseSpace cfgE := by
  dsimp only [qCfgClauseSpace]
  let insM : Finset QLit → Finset QLit := insert { var := m, sign := true }
  have hsub : (cfgQ.map qClauseSet).toFinset ⊆ ((cfgE.map qClauseSet).toFinset).image insM := by
    intro S hS
    rcases List.mem_map.mp (List.mem_toFinset.mp hS) with ⟨cQ, hcQ, rfl⟩
    rcases List.getElem_of_mem hcQ with ⟨i, hiQ, hiQ_eq⟩
    have hiE : i < cfgE.length := hinv.1 ▸ hiQ
    have hci := hinv.2.2.2.2 i hiE hiQ
    refine Finset.mem_image.mpr ⟨qClauseSet (cfgE[i]'hiE),
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨cfgE[i]'hiE, List.getElem_mem hiE, rfl⟩), ?_⟩
    rw [← hiQ_eq]
    ext l
    simp only [insM, Finset.mem_insert, mem_qClauseSet]
    constructor
    · rintro (rfl | hl)
      · exact hci.1
      · exact ((hci.2.2 l).mp hl).2
    · intro hl
      rcases hci.2.1 l hl with hlt | rfl
      · right; exact (hci.2.2 l).mpr ⟨hlt, hl⟩
      · left; rfl
  exact Nat.le_trans (Finset.card_le_card hsub) Finset.card_image_le

/-- Lift any `ResConfigProof cnf` up into a valid `QResSpaceProof (qGateCNF cnf)`
with `clauseSpace ≤ π.clauseSpace + 1` and `length ≤ π.length + 2`. -/
theorem resConfig_to_qResSpace_qGate {m : Nat} {cnf : CNF m} (π : ResConfigProof cnf) :
    ∃ πq : QResSpaceProof (qGateCNF cnf),
      πq.clauseSpace ≤ π.clauseSpace + 1 ∧
      πq.length ≤ π.length + 2 := by
  rcases resConfig_to_qResSpace_existential π with ⟨πe, hcs_e, _, _, hlen_e⟩
  have hrun_lift : ∀ (ss : List QResSpaceStep) (cfgE cfgQ : List QClause),
      qResSpaceValid false (embedExistentialCNF cnf) cfgE ss = true →
      GateLiftInv m cfgE cfgQ →
      qResSpaceValid false (qGateCNF cnf) cfgQ (ss.map (gateLiftStep m)) = true ∧
      GateLiftInv m (qResSpaceRun cfgE ss) (qResSpaceRun cfgQ (ss.map (gateLiftStep m))) ∧
      (∀ cfg' ∈ qResSpaceTrace cfgQ (ss.map (gateLiftStep m)),
        ∃ cfg₀ ∈ qResSpaceTrace cfgE ss, qCfgClauseSpace cfg' ≤ qCfgClauseSpace cfg₀) := by
    intro ss
    induction ss with
    | nil =>
        intro cfgE cfgQ _ hinv
        refine ⟨rfl, hinv, fun cfg' hcfg' => ?_⟩
        simp only [List.map_nil, qResSpaceTrace, List.mem_singleton] at hcfg'
        subst hcfg'; exact ⟨cfgE, List.mem_cons_self, gateLiftInv_clauseSpace_le hinv⟩
    | cons s ss ih =>
        intro cfgE cfgQ hval hinv
        simp only [qResSpaceValid, Bool.and_eq_true] at hval
        have hst := gateLift_step_spec cnf cfgE cfgQ s hinv hval.1
        have hih := ih (s.next cfgE) ((gateLiftStep m s).next cfgQ) hval.2 hst.2
        refine ⟨by simp [qResSpaceValid, hst.1, hih.1], hih.2.1, fun cfg' hcfg' => ?_⟩
        simp only [List.map_cons, qResSpaceTrace, List.mem_cons] at hcfg'
        rcases hcfg' with rfl | hrest
        · exact ⟨cfgE, List.mem_cons_self, gateLiftInv_clauseSpace_le hinv⟩
        · rcases hih.2.2 cfg' hrest with ⟨cfg₀, hcfg₀, hcs⟩
          exact ⟨cfg₀, List.mem_cons_of_mem _ hcfg₀, hcs⟩
  have hinv0 : GateLiftInv m [] [] :=
    ⟨rfl, (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
      (fun _ hi _ => False.elim (Nat.not_lt_zero _ hi))⟩
  have hmain := hrun_lift πe.steps [] [] πe.valid hinv0
  let ssL := πe.steps.map (gateLiftStep m)
  let cfgF := qResSpaceRun [] ssL
  rcases List.getElem_of_mem πe.derives_nil with ⟨iNil, hiNil, hiNil_eq⟩
  have hinvF := hmain.2.1
  have hiNilQ : iNil < cfgF.length := hinvF.1.symm ▸ hiNil
  let cNilQ := cfgF[iNil]'hiNilQ
  have hcNil_onlyM : ∀ l ∈ cNilQ, l.var = m := by
    intro l hl
    rcases (hinvF.2.2.2.2 iNil hiNil hiNilQ).2.1 l hl with hlt | heq
    · have hmem := ((hinvF.2.2.2.2 iNil hiNil hiNilQ).2.2 l).mpr ⟨hlt, hl⟩
      rw [hiNil_eq] at hmem; cases hmem
    · rw [heq]
  have hred_nil : univReduceClause m cNilQ = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l hl
    have h1 := mem_univReduceClause.mp hl
    exact h1.2 (hcNil_onlyM l h1.1)
  have hcNil_d : cfgF.getD iNil [] = cNilQ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiNilQ, Option.getD_some]
  have hstep1 : (QResSpaceStep.erase [iNil]).isValid false (qGateCNF cnf) cfgF = true := by
    simp [QResSpaceStep.isValid, hiNilQ]
  have hnext1 : (QResSpaceStep.erase [iNil]).next cfgF = [cNilQ] := by
    simp only [QResSpaceStep.next, List.map_cons, List.map_nil, hcNil_d]
  have hstep2 : (QResSpaceStep.univRed m 0).isValid false (qGateCNF cnf) [cNilQ] = true := by
    simp only [QResSpaceStep.isValid, List.getElem?_cons_zero, Bool.and_eq_true]
    refine ⟨⟨by simp [qGateCNF, quantOf_qGatePrefix_univ], ?_⟩, ?_⟩
    · apply List.all_eq_true.mpr
      intro l hl
      rw [hcNil_onlyM l hl]
      simp [qGateCNF, quantOf_qGatePrefix_univ]
    · rw [hred_nil]; rfl
  have hval_tail : qResSpaceValid false (qGateCNF cnf) cfgF [.erase [iNil], .univRed m 0] = true := by
    simp only [qResSpaceValid, hstep1, hnext1, hstep2, Bool.and_self]
  let stepsFinal := ssL ++ [.erase [iNil], .univRed m 0]
  have hvalFinal : qResSpaceValid false (qGateCNF cnf) [] stepsFinal = true := by
    rw [qResSpaceValid_append, hmain.1]; exact hval_tail
  have hnilFinal : [] ∈ qResSpaceRun [] stepsFinal := by
    rw [qResSpaceRun_append]
    show [] ∈ qResSpaceRun cfgF [.erase [iNil], .univRed m 0]
    dsimp only [qResSpaceRun]
    rw [hnext1]
    dsimp only [qResSpaceRun, QResSpaceStep.next]
    rw [List.getD_cons_zero, hred_nil]
    simp
  let πq : QResSpaceProof (qGateCNF cnf) := ⟨stepsFinal, hvalFinal, hnilFinal⟩
  refine ⟨πq, ?_, ?_⟩
  · refine qResSpaceTraceClauseSpace_le [] stepsFinal (π.clauseSpace + 1) fun cfg' hcfg' => ?_
    rcases mem_qResSpaceTrace_append [] ssL [.erase [iNil], .univRed m 0] hcfg' with h1 | h2
    · rcases hmain.2.2 cfg' h1 with ⟨cfg₀, hcfg₀, hcs⟩
      exact Nat.le_trans hcs (Nat.le_trans (qCfgClauseSpace_le_qResSpace_clauseSpace πe hcfg₀)
        (Nat.le_trans hcs_e (Nat.le_add_right _ _)))
    · change cfg' ∈ qResSpaceTrace cfgF [.erase [iNil], .univRed m 0] at h2
      have htr_end : qResSpaceTrace cfgF [.erase [iNil], .univRed m 0] =
          [cfgF, [cNilQ], [cNilQ, []]] := by
        dsimp only [qResSpaceTrace]
        rw [hnext1]
        dsimp only [qResSpaceTrace, QResSpaceStep.next]
        rw [List.getD_cons_zero, hred_nil]
        rfl
      rw [htr_end] at h2
      rcases List.mem_cons.mp h2 with rfl | hrest
      · exact Nat.le_trans (gateLiftInv_clauseSpace_le hinvF)
          (Nat.le_trans (qCfgClauseSpace_le_qResSpace_clauseSpace πe
            (qResSpaceRun_mem_trace [] πe.steps)) (Nat.le_trans hcs_e (Nat.le_add_right _ _)))
      · rcases List.mem_cons.mp hrest with rfl | hlast
        · exact Nat.le_trans (qCfgClauseSpace_le_length _) (by simp)
        · rw [List.mem_singleton.mp hlast]
          exact Nat.le_trans (qCfgClauseSpace_le_length _) (by
            have h1 := one_le_resConfig_clauseSpace π
            simp; omega)
  · dsimp only [πq, QResSpaceProof.length, stepsFinal, ssL]
    rw [List.length_append, List.length_map, List.length_cons, List.length_cons, List.length_nil]
    dsimp only [QResSpaceProof.length] at hlen_e
    omega

/-- Genuine `Π₂` quantifier-guarded 2-XOR pebbling QBF family `∀ u ∃ x,y. (u ∨ pebXorCNF G) ∧ (¬u ∨ pebXorCNF G)`. -/
def qPebXorPCNF (G : PebDAG) : PCNF :=
  qGateCNF (pebXorCNF G)

/-- Genuine `Π₂` quantifier-guarded pigeonhole QBF family `∀ u ∃ x_{i,j}. (u ∨ phpCNF n) ∧ (¬u ∨ phpCNF n)`. -/
def qPhpPCNF (n : Nat) : PCNF :=
  qGateCNF (phpCNF n)

/-- **`Π₂` Pebbling Tree-Clause-Space Lower Bound (`qPebXorPCNF (treePebDAG h hh)`):**
Every `TreeQResProof (qPebXorPCNF (treePebDAG h hh))` requires `h / 2 ≤ π.toQResSpace.clauseSpace`
and `h / 2 ≤ π.strahlerSpace + 1`. -/
theorem qPebXorPCNF_clauseSpace_lb (h : Nat) (hh : 1 ≤ h)
    (π : TreeQResProof (qPebXorPCNF (treePebDAG h hh))) :
    h / 2 ≤ π.toQResSpace.clauseSpace ∧ h / 2 ≤ π.strahlerSpace + 1 := by
  obtain ⟨πr, hcs, _, _, _⟩ := qResSpace_to_resConfig_qGate π.toQResSpace
  have hlb := pebXorCNF_tree_clauseSpace_lb h hh πr
  have hsp := (treeQRes_to_qResSpace_spec π).1
  exact ⟨Nat.le_trans hlb hcs, Nat.le_trans (Nat.le_trans hlb hcs) hsp⟩

/-- **`Π₂` Quadratic Total-Space Lower Bounds (`qPhpPCNF n`):**
For every `n : Nat`, `qPhpPCNF n` requires quadratic total literal space `n ^ 2 / 4 ≤ totalSpace`
simultaneously across `Q-Res`, `QU-Res`, `∀Exp+Res`, and `LD-Q-Res`. -/
theorem qPhpPCNF_totalSpace_lb (n : Nat) :
    (∀ π : QResSpaceProof (qPhpPCNF n), n ^ 2 / 4 ≤ π.totalSpace) ∧
    (∀ π : QUResSpaceProof (qPhpPCNF n), n ^ 2 / 4 ≤ π.totalSpace) ∧
    (∀ π : ForallExpSpaceProof (qPhpPCNF n), n ^ 2 / 4 ≤ π.totalSpace) ∧
    (∀ π : LDQResSpaceProof (qPhpPCNF n), n ^ 2 / 4 ≤ π.totalSpace) := by
  refine ⟨fun π => ?_, fun π => ?_, fun π => ?_, fun π => ?_⟩
  · obtain ⟨πr, _, htot, _, _⟩ := qResSpace_to_resConfig_qGate π
    exact Nat.le_trans (php_totalSpace_sharp_lb n πr) htot
  · obtain ⟨πr, _, htot, _, _⟩ := quResSpace_to_resConfig_qGate π
    exact Nat.le_trans (php_totalSpace_sharp_lb n πr) htot
  · obtain ⟨πr, _, htot, _, _⟩ := forallExpSpace_to_resConfig_qGate π
    exact Nat.le_trans (php_totalSpace_sharp_lb n πr) htot
  · obtain ⟨πr, _, htot, _⟩ := ldQResSpace_to_resConfig_qGate π
    exact Nat.le_trans (php_totalSpace_sharp_lb n πr) htot

end PNP.QBFQuantifierGatedSpaceLB
