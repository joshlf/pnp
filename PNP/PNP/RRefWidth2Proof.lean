import PNP.RRefReflectionCore
import PNP.TreeCPDensityCore

/-!
# Width-`≤ 2` Bounded-Size Satisfiable `RREF(F, s)` General DAG Resolution Proof Builder

This module provides reusable invariant-preserving `DAGResStep` builders (`pushAxBw`, `pushWeakBw`,
`pushResBw`, and their generic `{P : Clause N → Prop}` soundness theorems `pushAxBw_gen`,
`pushWeakBw_gen`, `pushResBw_gen`), the round-trip decoder identity
`encodeRRefSym_decodeRRefSym`, and the width-`≤ 2` polynomial-size `DAGResProof (rrefCNF F s)`
upper bound (`rref_sat_width2_bound`) when `F` is satisfied by `α : Fin n → Bool`.
-/

namespace PNP.RRefWidth2Proof

open PNP
open PNP.DAGResolutionWidthSize
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.RRefReflectionCore
open PNP.TreeCPDensityCore (list_nodup_len_le_of_sub)

/-! ## Section 1: Invariant-Preserving `DAGResStep` Builders and `RRefSym` Round-Trip -/

section GenericBuilders

/-- Right-inverse property `encodeRRefSym (decodeRRefSym x) = x`. -/
theorem encodeRRefSym_decodeRRefSym {n m s : Nat} (x : Fin (rrefVarCount n m s)) :
    encodeRRefSym (decodeRRefSym x) = x := by
  dsimp only [decodeRRefSym]
  split_ifs with h0 h1 h2 h3 h4 h5
  · have hn : 0 < n := by rcases Nat.eq_zero_or_pos n with rfl | hn; simp at h0; exact hn
    apply Fin.ext; dsimp only [encodeRRefSym, rrefVarD, liftRefVar, refVarD]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    exact Nat.mul_comm n (x.val / n) ▸ Nat.div_add_mod x.val n
  · have hn : 0 < n := by rcases Nat.eq_zero_or_pos n with rfl | hn; simp at h1; exact hn
    apply Fin.ext; dsimp only [encodeRRefSym, rrefVarD, liftRefVar, refVarD]
    simp only [↓reduceIte]
    have hdm : ((x.val - s * n) / n) * n + (x.val - s * n) % n = x.val - s * n :=
      Nat.mul_comm n ((x.val - s * n) / n) ▸ Nat.div_add_mod (x.val - s * n) n
    omega
  · apply Fin.ext; dsimp only [encodeRRefSym, rrefVarV, liftRefVar, refVarV]
    have hdm : ((x.val - 2 * (s * n)) / (n + 1)) * (n + 1) +
        (x.val - 2 * (s * n)) % (n + 1) = x.val - 2 * (s * n) :=
      Nat.mul_comm (n + 1) ((x.val - 2 * (s * n)) / (n + 1)) ▸
        Nat.div_add_mod (x.val - 2 * (s * n)) (n + 1)
    omega
  · apply Fin.ext; dsimp only [encodeRRefSym, rrefVarI, liftRefVar, refVarI]
    have hdm : ((x.val - (2 * (s * n) + s * (n + 1))) / (m + 1)) * (m + 1) +
        (x.val - (2 * (s * n) + s * (n + 1))) % (m + 1) =
        x.val - (2 * (s * n) + s * (n + 1)) :=
      Nat.mul_comm (m + 1) ((x.val - (2 * (s * n) + s * (n + 1))) / (m + 1)) ▸
        Nat.div_add_mod (x.val - (2 * (s * n) + s * (n + 1))) (m + 1)
    omega
  · apply Fin.ext; dsimp only [encodeRRefSym, rrefVarL, liftRefVar, refVarL]
    have hdm : ((x.val - (2 * (s * n) + s * (n + 1) + s * (m + 1))) / (s + 1)) * (s + 1) +
        (x.val - (2 * (s * n) + s * (n + 1) + s * (m + 1))) % (s + 1) =
        x.val - (2 * (s * n) + s * (n + 1) + s * (m + 1)) :=
      Nat.mul_comm (s + 1) ((x.val - (2 * (s * n) + s * (n + 1) + s * (m + 1))) / (s + 1)) ▸
        Nat.div_add_mod (x.val - (2 * (s * n) + s * (n + 1) + s * (m + 1))) (s + 1)
    omega
  · apply Fin.ext; dsimp only [encodeRRefSym, rrefVarR, liftRefVar, refVarR]
    have hdm : ((x.val - (2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1))) / (s + 1)) *
        (s + 1) +
        (x.val - (2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1))) % (s + 1) =
        x.val - (2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1)) :=
      Nat.mul_comm (s + 1) _ ▸
        Nat.div_add_mod (x.val - (2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1))) (s + 1)
    omega
  · apply Fin.ext; dsimp only [encodeRRefSym, rrefVarP]
    have hx := x.isLt; dsimp only [rrefVarCount] at hx; omega

/-- Appending a single step preserves `dagStepsValid` when the new step is valid. -/
theorem dagStepsValid_snoc_bw {N : Nat} (cnf : CNF N) :
    ∀ (prev : List (Clause N)) (steps : List (DAGResStep N)) (st : DAGResStep N),
      dagStepsValid cnf prev steps = true →
      st.isValid cnf (prev ++ steps.map DAGResStep.clause) = true →
      dagStepsValid cnf prev (steps ++ [st]) = true
  | prev, [], st, _, hst => by simpa [dagStepsValid, List.append_nil] using hst
  | prev, a :: as, st, hv, hst => by
      simp only [List.cons_append, dagStepsValid, Bool.and_eq_true] at hv ⊢
      refine ⟨hv.1, dagStepsValid_snoc_bw cnf (prev ++ [a.clause]) as st hv.2 ?_⟩
      simpa [List.append_assoc] using hst

/-- Append an axiom step `.axiomClause c` to `d`, returning `(d ++ [step], index)`. -/
def pushAxBw {N : Nat} (d : List (DAGResStep N)) (c : Clause N) :
    List (DAGResStep N) × Nat :=
  (d ++ [.axiomClause c], d.length)

/-- Append a weakening step `.weaken i c` to `d`, returning `(d ++ [step], index)`. -/
def pushWeakBw {N : Nat} (d : List (DAGResStep N)) (i : Nat) (c : Clause N) :
    List (DAGResStep N) × Nat :=
  (d ++ [.weaken i c], d.length)

/-- Append a resolution step `.resolve v iL iR c` to `d`, returning `(d ++ [step], index)`. -/
def pushResBw {N : Nat} (d : List (DAGResStep N)) (v : Fin N) (iL iR : Nat)
    (c : Clause N) : List (DAGResStep N) × Nat :=
  (d ++ [.resolve v iL iR c], d.length)

/-- Soundness and predicate preservation for `pushAxBw` under arbitrary `P : Clause N → Prop`. -/
theorem pushAxBw_gen {N : Nat} {cnf : CNF N} {P : Clause N → Prop}
    (d : List (DAGResStep N)) (c : Clause N)
    (hd : dagStepsValid cnf [] d = true) (hP : ∀ st ∈ d, P st.clause)
    (hc : c ∈ cnf) (hPc : P c) :
    dagStepsValid cnf [] (pushAxBw d c).1 = true ∧
      (∀ st ∈ (pushAxBw d c).1, P st.clause) ∧
      HasStepClause (pushAxBw d c).1 (pushAxBw d c).2 c ∧
      (pushAxBw d c).1.length = d.length + 1 ∧
      ∀ k ck, HasStepClause d k ck → HasStepClause (pushAxBw d c).1 k ck := by
  refine ⟨dagStepsValid_snoc_bw cnf [] d (.axiomClause c) hd (by simp [DAGResStep.isValid, hc]),
    fun st hst => ?_, ⟨by simp [pushAxBw], by simp [pushAxBw, DAGResStep.clause]⟩,
    by simp [pushAxBw], fun k ck ⟨hk, hck⟩ => ⟨by simp [pushAxBw]; omega, ?_⟩⟩
  · simp only [pushAxBw, List.mem_append, List.mem_singleton] at hst
    rcases hst with h | rfl
    · exact hP st h
    · simpa [DAGResStep.clause] using hPc
  · simpa [pushAxBw, List.getElem_append_left hk] using hck

/-- Soundness and predicate preservation for `pushWeakBw` under arbitrary `P : Clause N → Prop`. -/
theorem pushWeakBw_gen {N : Nat} {cnf : CNF N} {P : Clause N → Prop}
    (d : List (DAGResStep N)) (i : Nat) (ci c : Clause N)
    (hd : dagStepsValid cnf [] d = true) (hP : ∀ st ∈ d, P st.clause)
    (hi : HasStepClause d i ci) (hsub : ∀ lt ∈ ci, lt ∈ c) (hPc : P c) :
    dagStepsValid cnf [] (pushWeakBw d i c).1 = true ∧
      (∀ st ∈ (pushWeakBw d i c).1, P st.clause) ∧
      HasStepClause (pushWeakBw d i c).1 (pushWeakBw d i c).2 c ∧
      (pushWeakBw d i c).1.length = d.length + 1 ∧
      ∀ k ck, HasStepClause d k ck → HasStepClause (pushWeakBw d i c).1 k ck := by
  refine ⟨dagStepsValid_snoc_bw cnf [] d (.weaken i c) hd ?_,
    fun st hst => ?_, ⟨by simp [pushWeakBw], by simp [pushWeakBw, DAGResStep.clause]⟩,
    by simp [pushWeakBw], fun k ck ⟨hk, hck⟩ => ⟨by simp [pushWeakBw]; omega, ?_⟩⟩
  · simp only [DAGResStep.isValid, List.nil_append, List.getElem?_map,
      List.getElem?_eq_getElem hi.1, Option.map_some]
    rw [hi.2]
    exact List.all_eq_true.mpr fun lt hlt => decide_eq_true (hsub lt hlt)
  · simp only [pushWeakBw, List.mem_append, List.mem_singleton] at hst
    rcases hst with h | rfl
    · exact hP st h
    · simpa [DAGResStep.clause] using hPc
  · simpa [pushWeakBw, List.getElem_append_left hk] using hck

/-- Soundness and predicate preservation for `pushResBw` under arbitrary `P : Clause N → Prop`. -/
theorem pushResBw_gen {N : Nat} {cnf : CNF N} {P : Clause N → Prop}
    (d : List (DAGResStep N)) (v : Fin N) (iL iR : Nat) (cL cR c : Clause N)
    (hd : dagStepsValid cnf [] d = true) (hP : ∀ st ∈ d, P st.clause)
    (hL : HasStepClause d iL cL) (hR : HasStepClause d iR cR)
    (hpL : ⟨v, true⟩ ∈ cL) (hpR : ⟨v, false⟩ ∈ cR)
    (hsL : ∀ lt ∈ cL, lt = ⟨v, true⟩ ∨ lt ∈ c)
    (hsR : ∀ lt ∈ cR, lt = ⟨v, false⟩ ∨ lt ∈ c) (hPc : P c) :
    dagStepsValid cnf [] (pushResBw d v iL iR c).1 = true ∧
      (∀ st ∈ (pushResBw d v iL iR c).1, P st.clause) ∧
      HasStepClause (pushResBw d v iL iR c).1 (pushResBw d v iL iR c).2 c ∧
      (pushResBw d v iL iR c).1.length = d.length + 1 ∧
      ∀ k ck, HasStepClause d k ck → HasStepClause (pushResBw d v iL iR c).1 k ck := by
  refine ⟨dagStepsValid_snoc_bw cnf [] d (.resolve v iL iR c) hd ?_,
    fun st hst => ?_, ⟨by simp [pushResBw], by simp [pushResBw, DAGResStep.clause]⟩,
    by simp [pushResBw], fun k ck ⟨hk, hck⟩ => ⟨by simp [pushResBw]; omega, ?_⟩⟩
  · simp only [DAGResStep.isValid, List.nil_append, List.getElem?_map,
      List.getElem?_eq_getElem hL.1, List.getElem?_eq_getElem hR.1, Option.map_some,
      Bool.and_eq_true]
    rw [hL.2, hR.2]
    refine ⟨⟨⟨decide_eq_true hpL, decide_eq_true hpR⟩, ?_⟩, ?_⟩
    · exact List.all_eq_true.mpr fun lt hlt => by rcases hsL lt hlt with h | h <;> simp [h]
    · exact List.all_eq_true.mpr fun lt hlt => by rcases hsR lt hlt with h | h <;> simp [h]
  · simp only [pushResBw, List.mem_append, List.mem_singleton] at hst
    rcases hst with h | rfl
    · exact hP st h
    · simpa [DAGResStep.clause] using hPc
  · simpa [pushResBw, List.getElem_append_left hk] using hck

end GenericBuilders

/-! ## Section 2: Width-`≤ 2` Bounded-Size Satisfiable `RREF(F, s)` Builder -/

section Width2SatProof

private abbrev RRefW2 (n m s : Nat) : Clause (rrefVarCount n m s) → Prop :=
  fun cl => rrefClauseIndexWidth cl ≤ 2

private theorem rrefW2_of_pair {n m s : Nat} {c : Clause (rrefVarCount n m s)} (u v : Fin s)
    (h : ∀ lt ∈ c, rrefMentionIndex lt.var = u ∨ rrefMentionIndex lt.var = v) :
    RRefW2 n m s c := by
  dsimp only [RRefW2, rrefClauseIndexWidth]
  exact le_trans (list_nodup_len_le_of_sub _ [u, v] (List.nodup_dedup _) fun x hx => by
    obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hx)
    rcases h lt hlt with rfl | rfl <;> simp) (by simp)

private theorem rrefW2_of_one {n m s : Nat} {c : Clause (rrefVarCount n m s)} (u : Fin s)
    (h : ∀ lt ∈ c, rrefMentionIndex lt.var = u) :
    RRefW2 n m s c :=
  rrefW2_of_pair u u fun lt hlt => Or.inl (h lt hlt)

/-- Index mentioned by `rrefVarD u i b` is `u`. -/
theorem rrefMentionIndex_rrefVarD {n m s : Nat} (u : Fin s) (i : Fin n) (b : Bool) :
    rrefMentionIndex (rrefVarD (m := m) u i b) = u :=
  refMentionIndex_refVarD u i b

/-- Index mentioned by `rrefVarV u i` is `u`. -/
theorem rrefMentionIndex_rrefVarV {n m s : Nat} (u : Fin s) (i : Fin (n + 1)) :
    rrefMentionIndex (rrefVarV (m := m) u i) = u :=
  refMentionIndex_refVarV u i

/-- Index mentioned by `rrefVarI u j` is `u`. -/
theorem rrefMentionIndex_rrefVarI {n m s : Nat} (u : Fin s) (j : Fin (m + 1)) :
    rrefMentionIndex (rrefVarI (n := n) u j) = u :=
  refMentionIndex_refVarI u j

/-- Index mentioned by `rrefVarL u v` is `u`. -/
theorem rrefMentionIndex_rrefVarL {n m s : Nat} (u : Fin s) (v : Fin (s + 1)) :
    rrefMentionIndex (rrefVarL (n := n) (m := m) u v) = u :=
  refMentionIndex_refVarL u v

/-- Index mentioned by `rrefVarR u v` is `u`. -/
theorem rrefMentionIndex_rrefVarR {n m s : Nat} (u : Fin s) (v : Fin (s + 1)) :
    rrefMentionIndex (rrefVarR (n := n) (m := m) u v) = u :=
  refMentionIndex_refVarR u v

/-- Index mentioned by `rrefVarP u` is `u`. -/
theorem rrefMentionIndex_rrefVarP {n m s : Nat} (u : Fin s) :
    rrefMentionIndex (n := n) (m := m) (rrefVarP u) = u := by
  dsimp only [rrefMentionIndex]
  change (decodeRRefSym (encodeRRefSym (RRefSym.p (n := n) (m := m) u))).idx = u
  rw [decodeRRefSym_encodeRRefSym]; rfl

private theorem relativize_w2_of_pair {n m s : Nat} (c : Clause (refVarCount n m s)) (u v : Fin s)
    (h : ∀ lt ∈ c, refMentionIndex lt.var = u ∨ refMentionIndex lt.var = v) :
    RRefW2 n m s (relativizeClause c) := by
  refine rrefW2_of_pair u v fun lt hlt => ?_
  rcases List.mem_append.mp hlt with hp | hl
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
    obtain ⟨lt0, hlt0, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hw)
    rw [rrefMentionIndex_rrefVarP]; exact h lt0 hlt0
  · obtain ⟨lt0, hlt0, rfl⟩ := List.mem_map.mp hl; exact h lt0 hlt0

private theorem rrefW2_relativize_mem_ref {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s)
    {c : Clause (refVarCount n F.length s)} (hc : c ∈ refCNF F s) :
    relativizeClause c ∈ rrefCNF F s ∧ RRefW2 n F.length s (relativizeClause c) := by
  have hmem : relativizeClause c ∈ rrefCNF F s := by
    dsimp only [rrefCNF]; rw [dite_eq_left_of_eq_true (eq_true hs)]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨c, hc, rfl⟩)))
  refine ⟨hmem, ?_⟩
  dsimp only [refCNF] at hc; rw [dite_eq_left_of_eq_true (eq_true hs)] at hc
  obtain ⟨⟨kv, hkv⟩, _, hck⟩ := List.mem_flatMap.mp hc
  rcases kv with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hck
    exact relativize_w2_of_pair _ u u fun _ h => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; exact Or.inl (refMentionIndex_refVarV _ _)
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hck
    exact relativize_w2_of_pair _ u u fun _ h => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; exact Or.inl (refMentionIndex_refVarI _ _)
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hck
    exact relativize_w2_of_pair _ u u fun _ h => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; exact Or.inl (refMentionIndex_refVarL _ _)
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hck
    exact relativize_w2_of_pair _ u u fun _ h => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; exact Or.inl (refMentionIndex_refVarR _ _)
  · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hck
    obtain ⟨_, _, hp⟩ := List.mem_filterMap.mp hu; split_ifs at hp; cases hp
    exact relativize_w2_of_pair _ u u fun _ h => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl <;> exact Or.inl (refMentionIndex_refVarV _ _)
  · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hck
    obtain ⟨_, _, hp⟩ := List.mem_filterMap.mp hu; split_ifs at hp; cases hp
    exact relativize_w2_of_pair _ u u fun _ h => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl <;> exact Or.inl (refMentionIndex_refVarI _ _)
  · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hck
    obtain ⟨_, _, hp⟩ := List.mem_filterMap.mp hu; split_ifs at hp; cases hp
    exact relativize_w2_of_pair _ u u fun _ h => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl <;> exact Or.inl (refMentionIndex_refVarL _ _)
  · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hck
    obtain ⟨_, _, hp⟩ := List.mem_filterMap.mp hu; split_ifs at hp; cases hp
    exact relativize_w2_of_pair _ u u fun _ h => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl <;> exact Or.inl (refMentionIndex_refVarR _ _)
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hck
    exact relativize_w2_of_pair _ u u fun _ h => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl (refMentionIndex_refVarI _ _)
      · exact Or.inl (refMentionIndex_refVarV _ _)
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hck
    exact relativize_w2_of_pair _ u u fun _ h => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl (refMentionIndex_refVarI _ _)
      · exact Or.inl (refMentionIndex_refVarV _ _)
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hck
    exact relativize_w2_of_pair _ u u fun _ h => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl (refMentionIndex_refVarI _ _)
      · exact Or.inl (refMentionIndex_refVarL _ _)
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hck
    exact relativize_w2_of_pair _ u u fun _ h => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl (refMentionIndex_refVarI _ _)
      · exact Or.inl (refMentionIndex_refVarR _ _)
  · obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hck; split_ifs at hp; cases hp
    exact relativize_w2_of_pair _ p.1 p.1 fun _ h => by
      simp only [List.mem_singleton] at h; subst h; exact Or.inl (refMentionIndex_refVarL _ _)
  · obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hck; split_ifs at hp; cases hp
    exact relativize_w2_of_pair _ p.1 p.1 fun _ h => by
      simp only [List.mem_singleton] at h; subst h; exact Or.inl (refMentionIndex_refVarR _ _)
  · obtain ⟨uv, _, huv⟩ := List.mem_flatMap.mp hck; obtain ⟨i, _, rfl⟩ := List.mem_map.mp huv
    exact relativize_w2_of_pair _ uv.1 uv.2 fun _ h => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact Or.inl (refMentionIndex_refVarL _ _)
      · exact Or.inl (refMentionIndex_refVarV _ _)
      · exact Or.inr (refMentionIndex_refVarD _ _ _)
  · obtain ⟨uv, _, huv⟩ := List.mem_flatMap.mp hck; obtain ⟨i, _, rfl⟩ := List.mem_map.mp huv
    exact relativize_w2_of_pair _ uv.1 uv.2 fun _ h => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact Or.inl (refMentionIndex_refVarR _ _)
      · exact Or.inl (refMentionIndex_refVarV _ _)
      · exact Or.inr (refMentionIndex_refVarD _ _ _)
  · obtain ⟨uv, _, huv⟩ := List.mem_flatMap.mp hck; obtain ⟨ii', _, hii'⟩ := List.mem_flatMap.mp huv
    split_ifs at hii'
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hii'
      exact relativize_w2_of_pair _ uv.1 uv.2 fun _ h => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
        rcases h with rfl | rfl | rfl | rfl
        · exact Or.inl (refMentionIndex_refVarL _ _)
        · exact Or.inl (refMentionIndex_refVarV _ _)
        · exact Or.inr (refMentionIndex_refVarD _ _ _)
        · exact Or.inl (refMentionIndex_refVarD _ _ _)
    · cases hii'
  · obtain ⟨uv, _, huv⟩ := List.mem_flatMap.mp hck; obtain ⟨ii', _, hii'⟩ := List.mem_flatMap.mp huv
    split_ifs at hii'
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hii'
      exact relativize_w2_of_pair _ uv.1 uv.2 fun _ h => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
        rcases h with rfl | rfl | rfl | rfl
        · exact Or.inl (refMentionIndex_refVarR _ _)
        · exact Or.inl (refMentionIndex_refVarV _ _)
        · exact Or.inr (refMentionIndex_refVarD _ _ _)
        · exact Or.inl (refMentionIndex_refVarD _ _ _)
    · cases hii'
  · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hck; obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hu
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hj
    exact relativize_w2_of_pair _ u u fun _ h => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl (refMentionIndex_refVarI _ _)
      · exact Or.inl (refMentionIndex_refVarD _ _ _)
  · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hck; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    exact relativize_w2_of_pair _ u u fun _ h => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl
      · exact Or.inl (refMentionIndex_refVarD _ _ _)
      · exact Or.inl (refMentionIndex_refVarD _ _ _)
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hck; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hi
    let lastU : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩
    exact relativize_w2_of_pair _ lastU lastU fun _ h => by
      simp only [List.mem_singleton] at h; subst h; exact Or.inl (refMentionIndex_refVarD _ _ _)

private theorem relativize_sub_of_pair {n m s : Nat} {c : Clause (refVarCount n m s)}
    {c' : Clause (rrefVarCount n m s)} (u v : Fin s)
    (hp1 : ⟨rrefVarP u, false⟩ ∈ c') (hp2 : ⟨rrefVarP v, false⟩ ∈ c')
    (hm : ∀ lt ∈ c, (refMentionIndex lt.var = u ∨ refMentionIndex lt.var = v) ∧
      ⟨liftRefVar lt.var, lt.sign⟩ ∈ c') :
    ∀ lt ∈ relativizeClause c, lt ∈ c' := by
  intro lt hlt
  rcases List.mem_append.mp hlt with hp | hl
  · obtain ⟨w, hw0, rfl⟩ := List.mem_map.mp hp
    obtain ⟨lt0, hlt0, rfl⟩ := refClauseIndices_mem.mp hw0
    rcases (hm lt0 hlt0).1 with h | h <;> rw [h] <;> assumption
  · obtain ⟨lt0, hlt0, rfl⟩ := List.mem_map.mp hl; exact (hm lt0 hlt0).2

private abbrev RStep (n m s : Nat) := DAGResStep (rrefVarCount n m s)

private def addRelAx2 {n m s : Nat} (c : Clause (refVarCount n m s))
    (c' : Clause (rrefVarCount n m s)) (d : List (RStep n m s)) : List (RStep n m s) × Nat :=
  let r1 := pushAxBw d (relativizeClause c)
  pushWeakBw r1.1 r1.2 c'

private theorem addRelAx2_spec {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s)
    (d : List (RStep n F.length s))
    (c : Clause (refVarCount n F.length s)) (c' : Clause (rrefVarCount n F.length s))
    (hd : dagStepsValid (rrefCNF F s) [] d = true)
    (hw : ∀ st ∈ d, RRefW2 n F.length s st.clause)
    (hc : c ∈ refCNF F s) (hwc' : RRefW2 n F.length s c')
    (hsub : ∀ lt ∈ relativizeClause c, lt ∈ c') :
    dagStepsValid (rrefCNF F s) [] (addRelAx2 c c' d).1 = true ∧
      (∀ st ∈ (addRelAx2 c c' d).1, RRefW2 n F.length s st.clause) ∧
      HasStepClause (addRelAx2 c c' d).1 (addRelAx2 c c' d).2 c' ∧
      (addRelAx2 c c' d).1.length = d.length + 2 ∧
      ∀ j cj, HasStepClause d j cj → HasStepClause (addRelAx2 c c' d).1 j cj := by
  dsimp only [addRelAx2]
  have hrel := rrefW2_relativize_mem_ref hs hc
  have h1 := pushAxBw_gen d (relativizeClause c) hd hw hrel.1 hrel.2
  have h2 := pushWeakBw_gen (pushAxBw d (relativizeClause c)).1
    (pushAxBw d (relativizeClause c)).2 (relativizeClause c) c' h1.1 h1.2.1 h1.2.2.1 hsub hwc'
  refine ⟨h2.1, h2.2.1, h2.2.2.1, ?_, fun j cj hj => h2.2.2.2.2 j cj (h1.2.2.2.2 j cj hj)⟩
  have la := h1.2.2.2.1; have lb := h2.2.2.2.1; omega

private theorem addRelAx2_one_spec {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u : Fin s)
    (d : List (RStep n F.length s))
    (c : Clause (refVarCount n F.length s)) (c' : Clause (rrefVarCount n F.length s))
    (hd : dagStepsValid (rrefCNF F s) [] d = true)
    (hw : ∀ st ∈ d, RRefW2 n F.length s st.clause)
    (hc : c ∈ refCNF F s) (hp : ⟨rrefVarP u, false⟩ ∈ c')
    (hm : ∀ lt ∈ c, refMentionIndex lt.var = u ∧ ⟨liftRefVar lt.var, lt.sign⟩ ∈ c')
    (hw' : ∀ lt ∈ c', rrefMentionIndex lt.var = u) :
    dagStepsValid (rrefCNF F s) [] (addRelAx2 c c' d).1 = true ∧
      (∀ st ∈ (addRelAx2 c c' d).1, RRefW2 n F.length s st.clause) ∧
      HasStepClause (addRelAx2 c c' d).1 (addRelAx2 c c' d).2 c' ∧
      (addRelAx2 c c' d).1.length = d.length + 2 ∧
      ∀ j cj, HasStepClause d j cj → HasStepClause (addRelAx2 c c' d).1 j cj :=
  addRelAx2_spec hs d c c' hd hw hc (rrefW2_of_one u hw')
    (relativize_sub_of_pair (c := c) (c' := c') u u hp hp fun lt hlt =>
      ⟨Or.inl (hm lt hlt).1, (hm lt hlt).2⟩)

private theorem addRelAx2_pair_spec {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u v : Fin s)
    (d : List (RStep n F.length s))
    (c : Clause (refVarCount n F.length s)) (c' : Clause (rrefVarCount n F.length s))
    (hd : dagStepsValid (rrefCNF F s) [] d = true)
    (hw : ∀ st ∈ d, RRefW2 n F.length s st.clause)
    (hc : c ∈ refCNF F s) (hpu : ⟨rrefVarP u, false⟩ ∈ c') (hpv : ⟨rrefVarP v, false⟩ ∈ c')
    (hm : ∀ lt ∈ c, (refMentionIndex lt.var = u ∨ refMentionIndex lt.var = v) ∧
      ⟨liftRefVar lt.var, lt.sign⟩ ∈ c')
    (hw' : ∀ lt ∈ c', rrefMentionIndex lt.var = u ∨ rrefMentionIndex lt.var = v) :
    dagStepsValid (rrefCNF F s) [] (addRelAx2 c c' d).1 = true ∧
      (∀ st ∈ (addRelAx2 c c' d).1, RRefW2 n F.length s st.clause) ∧
      HasStepClause (addRelAx2 c c' d).1 (addRelAx2 c c' d).2 c' ∧
      (addRelAx2 c c' d).1.length = d.length + 2 ∧
      ∀ j cj, HasStepClause d j cj → HasStepClause (addRelAx2 c c' d).1 j cj :=
  addRelAx2_spec hs d c c' hd hw hc (rrefW2_of_pair u v hw')
    (relativize_sub_of_pair (c := c) (c' := c') u v hpu hpv hm)

private def cutPrefix2 {N : Nat} {α : Type*}
    (baseC : Clause N) (varFn : α → Fin N) (partnerIdx : α → Nat) :
    List α → List (DAGResStep N) → Nat → List (DAGResStep N) × Nat
  | [], d, curIdx => (d, curIdx)
  | x :: xs, d, curIdx =>
      let tgt := xs.map (fun y => ⟨varFn y, true⟩) ++ baseC
      let step := pushResBw d (varFn x) curIdx (partnerIdx x) tgt
      cutPrefix2 baseC varFn partnerIdx xs step.1 step.2

private theorem cutPrefix2_spec {N : Nat} {cnf : CNF N} {P : Clause N → Prop} {α : Type*}
    (baseC : Clause N) (varFn : α → Fin N) (partnerIdx : α → Nat) (partnerC : α → Clause N) :
    ∀ (xs : List α) (d : List (DAGResStep N)) (curIdx : Nat),
      dagStepsValid cnf [] d = true → (∀ st ∈ d, P st.clause) →
      (∀ suf : List α, P (suf.map (fun y => ⟨varFn y, true⟩) ++ baseC)) →
      HasStepClause d curIdx (xs.map (fun x => ⟨varFn x, true⟩) ++ baseC) →
      (∀ x ∈ xs, HasStepClause d (partnerIdx x) (partnerC x)) →
      (∀ x ∈ xs, ⟨varFn x, false⟩ ∈ partnerC x) →
      (∀ x ∈ xs, ∀ lt ∈ partnerC x, lt = ⟨varFn x, false⟩ ∨ lt ∈ baseC) →
      dagStepsValid cnf [] (cutPrefix2 baseC varFn partnerIdx xs d curIdx).1 = true ∧
        (∀ st ∈ (cutPrefix2 baseC varFn partnerIdx xs d curIdx).1, P st.clause) ∧
        HasStepClause (cutPrefix2 baseC varFn partnerIdx xs d curIdx).1
          (cutPrefix2 baseC varFn partnerIdx xs d curIdx).2 baseC ∧
        (cutPrefix2 baseC varFn partnerIdx xs d curIdx).1.length ≤ d.length + xs.length ∧
        ∀ j cj, HasStepClause d j cj →
          HasStepClause (cutPrefix2 baseC varFn partnerIdx xs d curIdx).1 j cj
  | [], d, curIdx, hd, hw, _, hCur, _, _, _ => by
      dsimp only [cutPrefix2]; exact ⟨hd, hw, hCur, by simp, fun _ _ h => h⟩
  | x :: xs, d, curIdx, hd, hw, hPw, hCur, hP, hNeg, hExt => by
      dsimp only [cutPrefix2]
      let tgt := xs.map (fun y => ⟨varFn y, true⟩) ++ baseC
      have hStep := pushResBw_gen d (varFn x) curIdx (partnerIdx x)
        ((x :: xs).map (fun y => ⟨varFn y, true⟩) ++ baseC) (partnerC x) tgt
        hd hw hCur (hP x List.mem_cons_self) (by simp) (hNeg x List.mem_cons_self)
        (fun lt hlt => by
          simp only [List.map_cons, List.cons_append, List.mem_cons] at hlt
          rcases hlt with rfl | htl; exact Or.inl rfl; exact Or.inr htl)
        (fun lt hlt => by
          rcases hExt x List.mem_cons_self lt hlt with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_append_right _ h))
        (hPw xs)
      have hRec := cutPrefix2_spec baseC varFn partnerIdx partnerC xs
        (pushResBw d (varFn x) curIdx (partnerIdx x) tgt).1
        (pushResBw d (varFn x) curIdx (partnerIdx x) tgt).2
        hStep.1 hStep.2.1 hPw hStep.2.2.1
        (fun y hy => hStep.2.2.2.2 _ _ (hP y (List.mem_cons_of_mem _ hy)))
        (fun y hy => hNeg y (List.mem_cons_of_mem _ hy))
        (fun y hy => hExt y (List.mem_cons_of_mem _ hy))
      refine ⟨hRec.1, hRec.2.1, hRec.2.2.1, ?_,
        fun j cj hj => hRec.2.2.2.2 j cj (hStep.2.2.2.2 j cj hj)⟩
      let step := pushResBw d (varFn x) curIdx (partnerIdx x) tgt
      have hs1 : step.1.length = d.length + 1 := hStep.2.2.2.1
      have hs2 : (cutPrefix2 baseC varFn partnerIdx xs step.1 step.2).1.length ≤
          step.1.length + xs.length := hRec.2.2.2.1
      change (cutPrefix2 baseC varFn partnerIdx xs step.1 step.2).1.length ≤
        d.length + (x :: xs).length
      simp only [List.length_cons]; omega

private theorem mem_trueLineLits2 {n m s : Nat} (α : Fin n → Bool) (u : Fin s) (i : Fin n) :
    ⟨rrefVarD (m := m) u i (α i), true⟩ ∈ trueLineLits (m := m) α u :=
  List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩

private theorem trueLineLits_sub2 {n m s : Nat} (α : Fin n → Bool) (u : Fin s) :
    ∀ lt ∈ trueLineLits (m := m) α u, rrefMentionIndex lt.var = u := by
  intro lt hlt; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hlt; exact rrefMentionIndex_rrefVarD u i (α i)

private theorem trueLineClause_w2 {n m s : Nat} (α : Fin n → Bool) (u : Fin s) :
    RRefW2 n m s (trueLineClause α u) := by
  refine rrefW2_of_one u fun lt hlt => ?_
  rcases List.mem_cons.mp hlt with rfl | hr
  · exact rrefMentionIndex_rrefVarP u
  · exact trueLineLits_sub2 α u lt hr

private theorem a1_m {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u : Fin s) :
    ((List.finRange (n + 1)).map fun i => ⟨refVarV (m := F.length) u i, true⟩) ∈ refCNF F s :=
  mem_refCNF_of_block hs 0 (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)

private theorem a2_m {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u : Fin s) :
    ((List.finRange (F.length + 1)).map fun j => ⟨refVarI u j, true⟩) ∈ refCNF F s :=
  mem_refCNF_of_block hs 1 (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)

private theorem a3_m {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u : Fin s) :
    ((List.finRange (s + 1)).map fun v => ⟨refVarL (n := n) (m := F.length) u v, true⟩) ∈
      refCNF F s :=
  mem_refCNF_of_block hs 2 (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)

private theorem a4_m {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u : Fin s) :
    ((List.finRange (s + 1)).map fun v => ⟨refVarR (n := n) (m := F.length) u v, true⟩) ∈
      refCNF F s :=
  mem_refCNF_of_block hs 3 (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)

private theorem a9_m {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u : Fin s) :
    [⟨refVarI u 0, false⟩, ⟨refVarV (m := F.length) u 0, false⟩] ∈ refCNF F s :=
  mem_refCNF_of_block hs 8 (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)

private theorem a11_m {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u : Fin s) :
    [⟨refVarI u 0, false⟩, ⟨refVarL (n := n) (m := F.length) u 0, false⟩] ∈ refCNF F s :=
  mem_refCNF_of_block hs 10 (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)

private theorem a12_m {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u : Fin s) :
    [⟨refVarI u 0, false⟩, ⟨refVarR (n := n) (m := F.length) u 0, false⟩] ∈ refCNF F s :=
  mem_refCNF_of_block hs 11 (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩)

private theorem a13_m {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) {u v : Fin s}
    (hle : u.val ≤ v.val) :
    [⟨refVarL (n := n) (m := F.length) u ⟨v.val + 1, by omega⟩, false⟩] ∈ refCNF F s :=
  mem_refCNF_of_block hs 12 (List.mem_filterMap.mpr ⟨(u, v), by simp [mkPairs], by simp [hle]⟩)

private theorem a14_m {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) {u v : Fin s}
    (hle : u.val ≤ v.val) :
    [⟨refVarR (n := n) (m := F.length) u ⟨v.val + 1, by omega⟩, false⟩] ∈ refCNF F s :=
  mem_refCNF_of_block hs 13 (List.mem_filterMap.mpr ⟨(u, v), by simp [mkPairs], by simp [hle]⟩)

private theorem a15_m {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u v : Fin s) (i : Fin n) :
    [⟨refVarL (n := n) (m := F.length) u ⟨v.val + 1, by omega⟩, false⟩,
      ⟨refVarV (m := F.length) u ⟨i.val + 1, by omega⟩, false⟩,
      ⟨refVarD (m := F.length) v i false, true⟩] ∈ refCNF F s :=
  mem_refCNF_of_block hs 14
    (List.mem_flatMap.mpr ⟨(u, v), by simp [mkPairs], List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩)

private theorem a16_m {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u v : Fin s) (i : Fin n) :
    [⟨refVarR (n := n) (m := F.length) u ⟨v.val + 1, by omega⟩, false⟩,
      ⟨refVarV (m := F.length) u ⟨i.val + 1, by omega⟩, false⟩,
      ⟨refVarD (m := F.length) v i true, true⟩] ∈ refCNF F s :=
  mem_refCNF_of_block hs 15
    (List.mem_flatMap.mpr ⟨(u, v), by simp [mkPairs], List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩)

private theorem a17_m {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u v : Fin s)
    {i i' : Fin n} (hne : i ≠ i') (b : Bool) :
    [⟨refVarL (n := n) (m := F.length) u ⟨v.val + 1, by omega⟩, false⟩,
      ⟨refVarV (m := F.length) u ⟨i.val + 1, by omega⟩, false⟩,
      ⟨refVarD (m := F.length) v i' b, false⟩,
      ⟨refVarD (m := F.length) u i' b, true⟩] ∈ refCNF F s := by
  refine mem_refCNF_of_block hs 16 (List.mem_flatMap.mpr ⟨(u, v), by simp [mkPairs],
    List.mem_flatMap.mpr ⟨(i, i'), by simp [mkPairs], ?_⟩⟩)
  dsimp only; split_ifs; cases b <;> simp

private theorem a18_m {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u v : Fin s)
    {i i' : Fin n} (hne : i ≠ i') (b : Bool) :
    [⟨refVarR (n := n) (m := F.length) u ⟨v.val + 1, by omega⟩, false⟩,
      ⟨refVarV (m := F.length) u ⟨i.val + 1, by omega⟩, false⟩,
      ⟨refVarD (m := F.length) v i' b, false⟩,
      ⟨refVarD (m := F.length) u i' b, true⟩] ∈ refCNF F s := by
  refine mem_refCNF_of_block hs 17 (List.mem_flatMap.mpr ⟨(u, v), by simp [mkPairs],
    List.mem_flatMap.mpr ⟨(i, i'), by simp [mkPairs], ?_⟩⟩)
  dsimp only; split_ifs; cases b <;> simp

private theorem a19_m {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u : Fin s)
    (j : Fin F.length) {lt : Lit n} (hlt : lt ∈ F[j]) :
    [⟨refVarI u ⟨j.val + 1, by omega⟩, false⟩,
      ⟨refVarD (m := F.length) u lt.var lt.sign, true⟩] ∈ refCNF F s :=
  mem_refCNF_of_block hs 18 (List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
    List.mem_flatMap.mpr ⟨j, List.mem_finRange j, List.mem_map_of_mem hlt⟩⟩)

private theorem a20_m {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u : Fin s) (i : Fin n) :
    [⟨refVarD (m := F.length) u i false, false⟩,
      ⟨refVarD (m := F.length) u i true, false⟩] ∈ refCNF F s :=
  mem_refCNF_of_block hs 19 (List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
    List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩)

private theorem a21_m {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (i : Fin n) (b : Bool) :
    [⟨refVarD (m := F.length) ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ i b, false⟩] ∈ refCNF F s := by
  refine mem_refCNF_of_block hs 20 (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩)
  cases b <;> simp

private theorem a22_m {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u v : Fin s) :
    [⟨rrefVarP (m := F.length) u, false⟩,
      ⟨rrefVarL u ⟨v.val + 1, by omega⟩, false⟩, ⟨rrefVarP v, true⟩] ∈ rrefCNF F s := by
  dsimp only [rrefCNF]; rw [dite_eq_left_of_eq_true (eq_true hs)]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨(u, v), by simp [mkPairs], rfl⟩)))

private theorem a23_m {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u v : Fin s) :
    [⟨rrefVarP (m := F.length) u, false⟩,
      ⟨rrefVarR u ⟨v.val + 1, by omega⟩, false⟩, ⟨rrefVarP v, true⟩] ∈ rrefCNF F s := by
  dsimp only [rrefCNF]; rw [dite_eq_left_of_eq_true (eq_true hs)]
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨(u, v), by simp [mkPairs], rfl⟩))

private theorem a24_m {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) :
    [⟨rrefVarP (n := n) (m := F.length) ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩, true⟩] ∈
      rrefCNF F s := by
  dsimp only [rrefCNF]; rw [dite_eq_left_of_eq_true (eq_true hs)]
  exact List.mem_append_right _ (by simp)

private def findSatLit2 {n : Nat} (α : Fin n → Bool) : Clause n → Option (Lit n)
  | [] => none
  | lt :: lts => if lt.eval α then some lt else findSatLit2 α lts

private theorem findSatLit2_eq_some {n : Nat} (α : Fin n → Bool) :
    ∀ (c : Clause n) (lt : Lit n), findSatLit2 α c = some lt → lt ∈ c ∧ lt.eval α = true
  | [], _, h => by simp [findSatLit2] at h
  | x :: xs, lt, h => by
      dsimp only [findSatLit2] at h
      by_cases hx : x.eval α = true
      · simp only [hx, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨List.mem_cons_self, hx⟩
      · have hx' : x.eval α = false := Bool.eq_false_iff.mpr hx
        simp only [hx', Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hm, he⟩ := findSatLit2_eq_some α xs lt h; exact ⟨List.mem_cons_of_mem _ hm, he⟩

private theorem findSatLit2_isSome {n : Nat} (α : Fin n → Bool) :
    ∀ (c : Clause n), c.eval α = true → ∃ lt, findSatLit2 α c = some lt
  | [], hc => by simp [PigeonholeTreeResolution.Clause.eval] at hc
  | x :: xs, hc => by
      dsimp only [findSatLit2]
      by_cases hx : x.eval α = true
      · simp [hx]
      · have hx' : x.eval α = false := Bool.eq_false_iff.mpr hx
        simp only [PigeonholeTreeResolution.Clause.eval, List.any_cons, hx', Bool.false_or] at hc
        simp only [hx', Bool.false_eq_true, ↓reduceIte]; exact findSatLit2_isSome α xs hc

private def emitAllA0_2 {n : Nat} (F : CNF n) (s : Nat) (α : Fin n → Bool) (u : Fin s) :
    List (Fin F.length) → List (RStep n F.length s) → List (RStep n F.length s) × (Fin F.length → Nat)
  | [], d => (d, fun _ => 0)
  | j :: js, d =>
      match findSatLit2 α F[j] with
      | none => (d, fun _ => 0)
      | some wit =>
          let axC : Clause (refVarCount n F.length s) :=
            [⟨refVarI u ⟨j.val + 1, by omega⟩, false⟩, ⟨refVarD u wit.var wit.sign, true⟩]
          let tgtC : Clause (rrefVarCount n F.length s) :=
            [⟨rrefVarP u, false⟩, ⟨rrefVarI u ⟨j.val + 1, by omega⟩, false⟩] ++ trueLineLits α u
          let st := addRelAx2 axC tgtC d
          let recR := emitAllA0_2 F s α u js st.1
          (recR.1, fun j' => if j' = j then st.2 else recR.2 j')

private theorem emitAllA0_2_spec {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s)
    (α : Fin n → Bool) (hsat : PigeonholeTreeResolution.CNF.eval F α = true) (u : Fin s) :
    ∀ (js : List (Fin F.length)) (d : List (RStep n F.length s)),
      dagStepsValid (rrefCNF F s) [] d = true → (∀ st ∈ d, RRefW2 n F.length s st.clause) →
      dagStepsValid (rrefCNF F s) [] (emitAllA0_2 F s α u js d).1 = true ∧
        (∀ st ∈ (emitAllA0_2 F s α u js d).1, RRefW2 n F.length s st.clause) ∧
        (∀ j ∈ js, HasStepClause (emitAllA0_2 F s α u js d).1 ((emitAllA0_2 F s α u js d).2 j)
          ([⟨rrefVarP u, false⟩, ⟨rrefVarI u ⟨j.val + 1, by omega⟩, false⟩] ++ trueLineLits α u)) ∧
        (emitAllA0_2 F s α u js d).1.length ≤ d.length + 2 * js.length ∧
        ∀ k ck, HasStepClause d k ck → HasStepClause (emitAllA0_2 F s α u js d).1 k ck
  | [], d, hd, hw => by
      dsimp only [emitAllA0_2]
      exact ⟨hd, hw, fun _ h => False.elim (List.not_mem_nil h),
        by simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, le_refl], fun _ _ h => h⟩
  | j :: js, d, hd, hw => by
      have hj_ev : (F[j]).eval α = true := List.all_eq_true.mp hsat _ (List.getElem_mem j.isLt)
      obtain ⟨wit, hwit⟩ := findSatLit2_isSome α F[j] hj_ev
      obtain ⟨hw_mem, hw_ev⟩ := findSatLit2_eq_some α F[j] wit hwit
      have hpol : wit.sign = α wit.var := by
        dsimp only [PigeonholeTreeResolution.Lit.eval] at hw_ev
        cases h1 : α wit.var <;> cases h2 : wit.sign <;> simp_all
      let axC : Clause (refVarCount n F.length s) :=
        [⟨refVarI u ⟨j.val + 1, by omega⟩, false⟩, ⟨refVarD u wit.var wit.sign, true⟩]
      let tgtC : Clause (rrefVarCount n F.length s) :=
        [⟨rrefVarP u, false⟩, ⟨rrefVarI u ⟨j.val + 1, by omega⟩, false⟩] ++ trueLineLits α u
      have hSt := addRelAx2_one_spec hs u d axC tgtC hd hw (a19_m hs u j hw_mem) (by simp [tgtC])
        (fun lt hlt => by
          rcases List.mem_cons.mp hlt with rfl | h1
          · exact ⟨refMentionIndex_refVarI _ _, by simp [tgtC, rrefVarI, liftRefVar]⟩
          · simp only [List.mem_singleton] at h1; subst h1
            exact ⟨refMentionIndex_refVarD _ _ _,
              List.mem_append_right _ (hpol ▸ mem_trueLineLits2 α u wit.var)⟩)
        (fun lt hlt => by
          rcases List.mem_append.mp hlt with hl | hr
          · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
            rcases hl with rfl | rfl
            · exact rrefMentionIndex_rrefVarP u
            · exact rrefMentionIndex_rrefVarI u _
          · exact trueLineLits_sub2 α u lt hr)
      let st := addRelAx2 axC tgtC d
      have hRec := emitAllA0_2_spec hs α hsat u js st.1 hSt.1 hSt.2.1
      dsimp only [emitAllA0_2]; rw [hwit]
      refine ⟨hRec.1, hRec.2.1, fun j' hj' => ?_, ?_, fun k ck hk => hRec.2.2.2.2 k ck (hSt.2.2.2.2 k ck hk)⟩
      · by_cases heq : j' = j
        · subst heq; simp only [↓reduceIte]; exact hRec.2.2.2.2 _ _ hSt.2.2.1
        · simp only [heq, ↓reduceIte]; exact hRec.2.2.1 j' (List.mem_of_ne_of_mem heq (by simpa using hj'))
      · have h1 : st.1.length = d.length + 2 := hSt.2.2.2.1
        have h2 : (emitAllA0_2 F s α u js st.1).1.length ≤ st.1.length + 2 * js.length := hRec.2.2.2.1
        dsimp only [st] at h1 h2 ⊢
        change (emitAllA0_2 F s α u js (addRelAx2 axC tgtC d).1).1.length ≤ d.length + 2 * (j :: js).length
        simp only [List.length_cons]; omega

private def emitA14Seq_2 {n m s : Nat} (u : Fin s) :
    List (Fin s) → List (RStep n m s) → List (RStep n m s) × (Fin s → Nat)
  | [], d => (d, fun _ => 0)
  | v :: vs, d =>
      let axC : Clause (refVarCount n m s) := [⟨refVarR (n := n) (m := m) u ⟨v.val + 1, by omega⟩, false⟩]
      let tgtC : Clause (rrefVarCount n m s) := [⟨rrefVarP u, false⟩, ⟨rrefVarR u ⟨v.val + 1, by omega⟩, false⟩]
      let step := addRelAx2 axC tgtC d
      let recR := emitA14Seq_2 u vs step.1
      (recR.1, fun v' => if v' = v then step.2 else recR.2 v')

private theorem emitA14Seq_2_spec {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (u : Fin s) :
    ∀ (vs : List (Fin s)) (d : List (RStep n F.length s)),
      (∀ v ∈ vs, u.val ≤ v.val) →
      dagStepsValid (rrefCNF F s) [] d = true → (∀ st ∈ d, RRefW2 n F.length s st.clause) →
      dagStepsValid (rrefCNF F s) [] (emitA14Seq_2 u vs d).1 = true ∧
        (∀ st ∈ (emitA14Seq_2 u vs d).1, RRefW2 n F.length s st.clause) ∧
        (∀ v ∈ vs, HasStepClause (emitA14Seq_2 u vs d).1 ((emitA14Seq_2 u vs d).2 v)
          [⟨rrefVarP u, false⟩, ⟨rrefVarR u ⟨v.val + 1, by omega⟩, false⟩]) ∧
        (emitA14Seq_2 u vs d).1.length ≤ d.length + 2 * vs.length ∧
        ∀ k ck, HasStepClause d k ck → HasStepClause (emitA14Seq_2 u vs d).1 k ck
  | [], d, _, hd, hw => by
      dsimp only [emitA14Seq_2]
      exact ⟨hd, hw, fun _ h => False.elim (List.not_mem_nil h),
        by simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, le_refl], fun _ _ h => h⟩
  | v :: vs, d, hle, hd, hw => by
      dsimp only [emitA14Seq_2]
      let axC : Clause (refVarCount n F.length s) := [⟨refVarR u ⟨v.val + 1, by omega⟩, false⟩]
      let tgtC : Clause (rrefVarCount n F.length s) :=
        [⟨rrefVarP u, false⟩, ⟨rrefVarR u ⟨v.val + 1, by omega⟩, false⟩]
      have hSt := addRelAx2_one_spec hs u d axC tgtC hd hw (a14_m hs (hle v List.mem_cons_self))
        (by simp [tgtC])
        (fun lt hlt => by
          simp only [axC, List.mem_singleton] at hlt; subst hlt
          exact ⟨refMentionIndex_refVarR _ _, by simp [tgtC, rrefVarR, liftRefVar]⟩)
        (fun lt hlt => by
          simp only [tgtC, List.mem_cons, List.mem_nil_iff, or_false] at hlt
          rcases hlt with rfl | rfl
          · exact rrefMentionIndex_rrefVarP u
          · exact rrefMentionIndex_rrefVarR u _)
      let st := addRelAx2 axC tgtC d
      have hRec := emitA14Seq_2_spec hs u vs st.1 (fun y hy => hle y (List.mem_cons_of_mem _ hy)) hSt.1 hSt.2.1
      refine ⟨hRec.1, hRec.2.1, fun v' hv' => ?_, ?_, fun k ck hk => hRec.2.2.2.2 k ck (hSt.2.2.2.2 k ck hk)⟩
      · by_cases heq : v' = v
        · subst heq; simp only [↓reduceIte]; exact hRec.2.2.2.2 _ _ hSt.2.2.1
        · simp only [heq, ↓reduceIte]; exact hRec.2.2.1 v' (List.mem_of_ne_of_mem heq (by simpa using hv'))
      · have h1 : st.1.length = d.length + 2 := hSt.2.2.2.1
        have h2 : (emitA14Seq_2 u vs st.1).1.length ≤ st.1.length + 2 * vs.length := hRec.2.2.2.1
        dsimp only [st] at h1 h2 ⊢
        change (emitA14Seq_2 u vs (addRelAx2 axC tgtC d).1).1.length ≤ d.length + 2 * (v :: vs).length
        simp only [List.length_cons]; omega

private def finishFromI0_2 {n m s : Nat} (α : Fin n → Bool) (u : Fin s)
    (a0Idx : Fin m → Nat) (i0Idx : Nat) (d : List (RStep n m s)) : List (RStep n m s) × Nat :=
  let a2C : Clause (refVarCount n m s) := (List.finRange (m + 1)).map fun j => ⟨refVarI u j, true⟩
  let a2Tgt : Clause (rrefVarCount n m s) :=
    (⟨rrefVarI u 0, true⟩ ::
      ((List.finRange m).map fun j : Fin m => ⟨rrefVarI u ⟨j.val + 1, by omega⟩, true⟩)) ++
      [⟨rrefVarP u, false⟩]
  let sa2 := addRelAx2 a2C a2Tgt d
  let baseAfterI0 : Clause (rrefVarCount n m s) :=
    (List.finRange m).map (fun j : Fin m => ⟨rrefVarI u ⟨j.val + 1, by omega⟩, true⟩) ++ trueLineClause α u
  let cut0 := pushResBw sa2.1 (rrefVarI u 0) sa2.2 i0Idx baseAfterI0
  cutPrefix2 (trueLineClause α u) (fun j : Fin m => rrefVarI u ⟨j.val + 1, by omega⟩) a0Idx
    (List.finRange m) cut0.1 cut0.2

private theorem finishFromI0_2_spec {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s)
    (α : Fin n → Bool) (u : Fin s) (d : List (RStep n F.length s))
    (a0Idx : Fin F.length → Nat) (i0Idx : Nat)
    (hd : dagStepsValid (rrefCNF F s) [] d = true) (hw : ∀ st ∈ d, RRefW2 n F.length s st.clause)
    (ha0 : ∀ j : Fin F.length, HasStepClause d (a0Idx j)
      ([⟨rrefVarP u, false⟩, ⟨rrefVarI u ⟨j.val + 1, by omega⟩, false⟩] ++ trueLineLits α u))
    (hi0 : HasStepClause d i0Idx ([⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩] ++ trueLineLits α u)) :
    dagStepsValid (rrefCNF F s) [] (finishFromI0_2 α u a0Idx i0Idx d).1 = true ∧
      (∀ st ∈ (finishFromI0_2 α u a0Idx i0Idx d).1, RRefW2 n F.length s st.clause) ∧
      HasStepClause (finishFromI0_2 α u a0Idx i0Idx d).1 (finishFromI0_2 α u a0Idx i0Idx d).2
        (trueLineClause α u) ∧
      (finishFromI0_2 α u a0Idx i0Idx d).1.length ≤ d.length + F.length + 3 ∧
      ∀ k ck, HasStepClause d k ck → HasStepClause (finishFromI0_2 α u a0Idx i0Idx d).1 k ck := by
  dsimp only [finishFromI0_2]
  let a2C : Clause (refVarCount n F.length s) :=
    (List.finRange (F.length + 1)).map fun j => ⟨refVarI u j, true⟩
  let a2Tgt : Clause (rrefVarCount n F.length s) :=
    (⟨rrefVarI u 0, true⟩ ::
      ((List.finRange F.length).map fun j : Fin F.length => ⟨rrefVarI u ⟨j.val + 1, by omega⟩, true⟩)) ++
      [⟨rrefVarP u, false⟩]
  have hsa2 := addRelAx2_one_spec hs u d a2C a2Tgt hd hw (a2_m hs u) (by simp [a2Tgt])
    (fun lt hlt => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hlt
      refine ⟨refMentionIndex_refVarI _ _, ?_⟩
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · simp [a2Tgt, rrefVarI, liftRefVar]
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j', List.mem_finRange _, rfl⟩)))
    (fun lt hlt => by
      rcases List.mem_append.mp hlt with hl | hr
      · rcases List.mem_cons.mp hl with rfl | hl'
        · exact rrefMentionIndex_rrefVarI u 0
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl'; exact rrefMentionIndex_rrefVarI u _
      · simp only [List.mem_singleton] at hr; subst hr; exact rrefMentionIndex_rrefVarP u)
  let sa2 := addRelAx2 a2C a2Tgt d
  let baseAfterI0 : Clause (rrefVarCount n F.length s) :=
    (List.finRange F.length).map (fun j : Fin F.length => ⟨rrefVarI u ⟨j.val + 1, by omega⟩, true⟩) ++
      trueLineClause α u
  have hw2_base : RRefW2 n F.length s baseAfterI0 := rrefW2_of_one u fun lt hlt => by
    rcases List.mem_append.mp hlt with hl | hr
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl; exact rrefMentionIndex_rrefVarI u _
    · rcases List.mem_cons.mp hr with rfl | hr'; exact rrefMentionIndex_rrefVarP u; exact trueLineLits_sub2 α u lt hr'
  have hcut0 := pushResBw_gen sa2.1 (rrefVarI u 0) sa2.2 i0Idx a2Tgt
    ([⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩] ++ trueLineLits α u) baseAfterI0
    hsa2.1 hsa2.2.1 hsa2.2.2.1 (hsa2.2.2.2.2 _ _ hi0) (by simp [a2Tgt]) (by simp)
    (fun lt hlt => by
      rcases List.mem_append.mp hlt with hl | hr
      · rcases List.mem_cons.mp hl with rfl | hl'; exact Or.inl rfl; exact Or.inr (List.mem_append_left _ hl')
      · simp only [List.mem_singleton] at hr; subst hr
        exact Or.inr (List.mem_append_right _ List.mem_cons_self))
    (fun lt hlt => by
      rcases List.mem_append.mp hlt with hl | hr
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
        rcases hl with rfl | rfl
        · exact Or.inr (List.mem_append_right _ List.mem_cons_self)
        · exact Or.inl rfl
      · exact Or.inr (List.mem_append_right _ (List.mem_cons_of_mem _ hr)))
    hw2_base
  let cut0 := pushResBw sa2.1 (rrefVarI u 0) sa2.2 i0Idx baseAfterI0
  let pC : Fin F.length → Clause (rrefVarCount n F.length s) := fun j =>
    [⟨rrefVarP u, false⟩, ⟨rrefVarI u ⟨j.val + 1, by omega⟩, false⟩] ++ trueLineLits α u
  have hcut := cutPrefix2_spec (P := RRefW2 n F.length s) (trueLineClause α u)
    (fun j : Fin F.length => rrefVarI u ⟨j.val + 1, by omega⟩) a0Idx pC
    (List.finRange F.length) cut0.1 cut0.2 hcut0.1 hcut0.2.1
    (fun suf => rrefW2_of_one u fun lt hlt => by
      rcases List.mem_append.mp hlt with hl | hr
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl; exact rrefMentionIndex_rrefVarI u _
      · rcases List.mem_cons.mp hr with rfl | hr'
        · exact rrefMentionIndex_rrefVarP u
        · exact trueLineLits_sub2 α u lt hr')
    hcut0.2.2.1 (fun j _ => hcut0.2.2.2.2 _ _ (hsa2.2.2.2.2 _ _ (ha0 j)))
    (fun j _ => by simp [pC])
    (fun j _ lt hlt => by
      dsimp only [pC] at hlt
      rcases List.mem_append.mp hlt with hl | hr
      · rcases List.mem_cons.mp hl with h1 | h2
        · exact Or.inr (h1 ▸ List.mem_cons_self)
        · exact Or.inl (List.mem_singleton.mp h2)
      · exact Or.inr (List.mem_cons_of_mem _ hr))
  refine ⟨hcut.1, hcut.2.1, hcut.2.2.1, ?_,
    fun k ck hk => hcut.2.2.2.2 k ck (hcut0.2.2.2.2 k ck (hsa2.2.2.2.2 k ck hk))⟩
  have h1 : sa2.1.length = d.length + 2 := hsa2.2.2.2.1
  have h2 : cut0.1.length = sa2.1.length + 1 := hcut0.2.2.2.1
  have h3 := hcut.2.2.2.1
  rw [List.length_finRange] at h3
  dsimp only [sa2, cut0, a2C, a2Tgt, baseAfterI0] at h1 h2 h3 ⊢; omega

private def deriveTrueLineZero_2 {n : Nat} (F : CNF n) (s : Nat) (hs : 0 < s) (α : Fin n → Bool)
    (d : List (RStep n F.length s)) : List (RStep n F.length s) × Nat :=
  let u : Fin s := ⟨0, hs⟩
  let a0res := emitAllA0_2 F s α u (List.finRange F.length) d
  let a14res := emitA14Seq_2 u (List.finRange s) a0res.1
  let a4C : Clause (refVarCount n F.length s) := (List.finRange (s + 1)).map fun v => ⟨refVarR u v, true⟩
  let r0Base : Clause (rrefVarCount n F.length s) := [⟨rrefVarP u, false⟩, ⟨rrefVarR u 0, true⟩]
  let a4Tgt : Clause (rrefVarCount n F.length s) :=
    (List.finRange s).map (fun v : Fin s => ⟨rrefVarR u ⟨v.val + 1, by omega⟩, true⟩) ++ r0Base
  let sa4 := addRelAx2 a4C a4Tgt a14res.1
  let cutR := cutPrefix2 r0Base (fun v : Fin s => rrefVarR u ⟨v.val + 1, by omega⟩) a14res.2
    (List.finRange s) sa4.1 sa4.2
  let a12C : Clause (refVarCount n F.length s) := [⟨refVarI u 0, false⟩, ⟨refVarR u 0, false⟩]
  let a12Tgt : Clause (rrefVarCount n F.length s) := [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩, ⟨rrefVarR u 0, false⟩]
  let sa12 := addRelAx2 a12C a12Tgt cutR.1
  let i0Base : Clause (rrefVarCount n F.length s) :=
    [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩] ++ trueLineLits α u
  let cutI0 := pushResBw sa12.1 (rrefVarR u 0) cutR.2 sa12.2 i0Base
  finishFromI0_2 α u a0res.2 cutI0.2 cutI0.1

private theorem deriveTrueLineZero_2_spec {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s)
    (α : Fin n → Bool) (hsat : PigeonholeTreeResolution.CNF.eval F α = true)
    (d : List (RStep n F.length s))
    (hd : dagStepsValid (rrefCNF F s) [] d = true) (hw : ∀ st ∈ d, RRefW2 n F.length s st.clause) :
    dagStepsValid (rrefCNF F s) [] (deriveTrueLineZero_2 F s hs α d).1 = true ∧
      (∀ st ∈ (deriveTrueLineZero_2 F s hs α d).1, RRefW2 n F.length s st.clause) ∧
      HasStepClause (deriveTrueLineZero_2 F s hs α d).1
        (deriveTrueLineZero_2 F s hs α d).2 (trueLineClause α ⟨0, hs⟩) ∧
      (deriveTrueLineZero_2 F s hs α d).1.length ≤ d.length + 3 * s + 3 * F.length + 12 ∧
      ∀ k ck, HasStepClause d k ck → HasStepClause (deriveTrueLineZero_2 F s hs α d).1 k ck := by
  dsimp only [deriveTrueLineZero_2]
  let u : Fin s := ⟨0, hs⟩
  have ha0 := emitAllA0_2_spec hs α hsat u (List.finRange F.length) d hd hw
  let a0res := emitAllA0_2 F s α u (List.finRange F.length) d
  have ha14 := emitA14Seq_2_spec hs u (List.finRange s) a0res.1 (fun v _ => Nat.zero_le v.val) ha0.1 ha0.2.1
  let a14res := emitA14Seq_2 u (List.finRange s) a0res.1
  let a4C : Clause (refVarCount n F.length s) := (List.finRange (s + 1)).map fun v => ⟨refVarR u v, true⟩
  let r0Base : Clause (rrefVarCount n F.length s) := [⟨rrefVarP u, false⟩, ⟨rrefVarR u 0, true⟩]
  let a4Tgt : Clause (rrefVarCount n F.length s) :=
    (List.finRange s).map (fun v : Fin s => ⟨rrefVarR u ⟨v.val + 1, by omega⟩, true⟩) ++ r0Base
  have hsa4 := addRelAx2_one_spec hs u a14res.1 a4C a4Tgt ha14.1 ha14.2.1 (a4_m hs u)
    (by simp [a4Tgt, r0Base])
    (fun lt hlt => by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hlt
      refine ⟨refMentionIndex_refVarR _ _, ?_⟩
      rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨v', rfl⟩
      · simp [a4Tgt, r0Base, rrefVarR, liftRefVar]
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨v', List.mem_finRange _, rfl⟩))
    (fun lt hlt => by
      rcases List.mem_append.mp hlt with hl | hr
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl; exact rrefMentionIndex_rrefVarR u _
      · simp only [r0Base, List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl; exact rrefMentionIndex_rrefVarP u; exact rrefMentionIndex_rrefVarR u 0)
  let sa4 := addRelAx2 a4C a4Tgt a14res.1
  have hcutR := cutPrefix2_spec (P := RRefW2 n F.length s) r0Base
    (fun v : Fin s => rrefVarR u ⟨v.val + 1, by omega⟩) a14res.2
    (fun v => [⟨rrefVarP u, false⟩, ⟨rrefVarR u ⟨v.val + 1, by omega⟩, false⟩])
    (List.finRange s) sa4.1 sa4.2 hsa4.1 hsa4.2.1
    (fun suf => rrefW2_of_one u fun lt hlt => by
      rcases List.mem_append.mp hlt with hl | hr
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl; exact rrefMentionIndex_rrefVarR u _
      · simp only [r0Base, List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl; exact rrefMentionIndex_rrefVarP u; exact rrefMentionIndex_rrefVarR u 0)
    hsa4.2.2.1 (fun v _ => hsa4.2.2.2.2 _ _ (ha14.2.2.1 v (List.mem_finRange v)))
    (fun _ _ => by simp)
    (fun _ _ lt hlt => by
      rcases List.mem_cons.mp hlt with rfl | htl
      · exact Or.inr (by simp [r0Base])
      · simp only [List.mem_singleton] at htl; exact Or.inl htl)
  let cutR := cutPrefix2 r0Base (fun v : Fin s => rrefVarR u ⟨v.val + 1, by omega⟩) a14res.2
    (List.finRange s) sa4.1 sa4.2
  let a12C : Clause (refVarCount n F.length s) := [⟨refVarI u 0, false⟩, ⟨refVarR u 0, false⟩]
  let a12Tgt : Clause (rrefVarCount n F.length s) :=
    [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩, ⟨rrefVarR u 0, false⟩]
  have hsa12 := addRelAx2_one_spec hs u cutR.1 a12C a12Tgt hcutR.1 hcutR.2.1 (a12_m hs u)
    (by simp [a12Tgt])
    (fun lt hlt => by
      simp only [a12C, List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with rfl | rfl
      · exact ⟨refMentionIndex_refVarI _ _, by simp [a12Tgt, rrefVarI, liftRefVar]⟩
      · exact ⟨refMentionIndex_refVarR _ _, by simp [a12Tgt, rrefVarR, liftRefVar]⟩)
    (fun lt hlt => by
      simp only [a12Tgt, List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with rfl | rfl | rfl
      · exact rrefMentionIndex_rrefVarP u
      · exact rrefMentionIndex_rrefVarI u 0
      · exact rrefMentionIndex_rrefVarR u 0)
  let sa12 := addRelAx2 a12C a12Tgt cutR.1
  let i0Base : Clause (rrefVarCount n F.length s) :=
    [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩] ++ trueLineLits α u
  have hw2_i0 : RRefW2 n F.length s i0Base := rrefW2_of_one u fun lt hlt => by
    rcases List.mem_append.mp hlt with hl | hr
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
      rcases hl with rfl | rfl; exact rrefMentionIndex_rrefVarP u; exact rrefMentionIndex_rrefVarI u 0
    · exact trueLineLits_sub2 α u lt hr
  have hcutI0 := pushResBw_gen sa12.1 (rrefVarR u 0) cutR.2 sa12.2 r0Base a12Tgt i0Base
    hsa12.1 hsa12.2.1 (hsa12.2.2.2.2 _ _ hcutR.2.2.1) hsa12.2.2.1 (by simp [r0Base]) (by simp [a12Tgt])
    (fun lt hlt => by
      simp only [r0Base, List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with rfl | rfl; exact Or.inr (by simp [i0Base]); exact Or.inl rfl)
    (fun lt hlt => by
      simp only [a12Tgt, List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (by simp [i0Base]))
    hw2_i0
  let cutI0 := pushResBw sa12.1 (rrefVarR u 0) cutR.2 sa12.2 i0Base
  have hfin := finishFromI0_2_spec hs α u cutI0.1 a0res.2 cutI0.2 hcutI0.1 hcutI0.2.1
    (fun j => hcutI0.2.2.2.2 _ _ (hsa12.2.2.2.2 _ _ (hcutR.2.2.2.2 _ _ (hsa4.2.2.2.2 _ _
      (ha14.2.2.2.2 _ _ (ha0.2.2.1 j (List.mem_finRange j)))))))
    hcutI0.2.2.1
  refine ⟨hfin.1, hfin.2.1, hfin.2.2.1, ?_, fun k ck hk => hfin.2.2.2.2 k ck
    (hcutI0.2.2.2.2 k ck (hsa12.2.2.2.2 k ck (hcutR.2.2.2.2 k ck (hsa4.2.2.2.2 k ck
      (ha14.2.2.2.2 k ck (ha0.2.2.2.2 k ck hk))))))⟩
  have h1 : a0res.1.length ≤ d.length + 2 * F.length := by simpa only [List.length_finRange] using ha0.2.2.2.1
  have h2 : a14res.1.length ≤ a0res.1.length + 2 * s := by simpa only [List.length_finRange] using ha14.2.2.2.1
  have h3 : sa4.1.length = a14res.1.length + 2 := hsa4.2.2.2.1
  have h4 : cutR.1.length ≤ sa4.1.length + s := by simpa only [List.length_finRange] using hcutR.2.2.2.1
  have h5 : sa12.1.length = cutR.1.length + 2 := hsa12.2.2.2.1
  have h6 : cutI0.1.length = sa12.1.length + 1 := hcutI0.2.2.2.1
  have h7 := hfin.2.2.2.1
  dsimp only [deriveTrueLineZero_2, a0res, a14res, a4C, r0Base, a4Tgt, sa4, cutR, a12C, a12Tgt, sa12,
      i0Base, cutI0, u] at h1 h2 h3 h4 h5 h6 h7 ⊢
  omega

private def a1BranchClause2 {n m s : Nat} (α : Fin n → Bool) (u : Fin s) (i : Fin n) :
    Clause (rrefVarCount n m s) :=
  [⟨rrefVarP u, false⟩, ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩,
    ⟨rrefVarL u 0, true⟩, ⟨rrefVarR u 0, true⟩] ++ trueLineLits α u

private theorem a1BranchClause2_sub {n m s : Nat} (α : Fin n → Bool) (u : Fin s) (i : Fin n) :
    ∀ lt ∈ a1BranchClause2 (m := m) α u i, rrefMentionIndex lt.var = u := by
  intro lt hlt
  rcases List.mem_append.mp hlt with hl | hr
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact rrefMentionIndex_rrefVarP u
    · exact rrefMentionIndex_rrefVarV u _
    · exact rrefMentionIndex_rrefVarL u 0
    · exact rrefMentionIndex_rrefVarR u 0
  · exact trueLineLits_sub2 α u lt hr

private def buildTransfer_2 {n m s : Nat} (α : Fin n → Bool) (u v : Fin s) (i : Fin n) :
    List (Fin n) → List (RStep n m s) → List (RStep n m s) × (Fin n → Nat)
  | [], d => (d, fun _ => 0)
  | i' :: is, d =>
      let eVar : Fin (rrefVarCount n m s) :=
        if α i then rrefVarL u ⟨v.val + 1, by omega⟩ else rrefVarR u ⟨v.val + 1, by omega⟩
      let eRefVar : Fin (refVarCount n m s) :=
        if α i then refVarL u ⟨v.val + 1, by omega⟩ else refVarR u ⟨v.val + 1, by omega⟩
      let axT : Clause (refVarCount n m s) :=
        [⟨eRefVar, false⟩, ⟨refVarV u ⟨i.val + 1, by omega⟩, false⟩,
          ⟨refVarD v i' (α i'), false⟩, ⟨refVarD u i' (α i'), true⟩]
      let tgtT : Clause (rrefVarCount n m s) :=
        [⟨rrefVarP u, false⟩, ⟨rrefVarP v, false⟩, ⟨eVar, false⟩,
          ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩,
          ⟨rrefVarD v i' (α i'), false⟩, ⟨rrefVarD u i' (α i'), true⟩]
      let stT := addRelAx2 axT tgtT d
      let recT := buildTransfer_2 α u v i is stT.1
      (recT.1, fun x => if x = i' then stT.2 else recT.2 x)

private theorem buildTransfer_2_spec {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s)
    (α : Fin n → Bool) (u v : Fin s) (i : Fin n) :
    ∀ (is : List (Fin n)) (d : List (RStep n F.length s)),
      (∀ i' ∈ is, i' ≠ i) →
      dagStepsValid (rrefCNF F s) [] d = true → (∀ st ∈ d, RRefW2 n F.length s st.clause) →
      dagStepsValid (rrefCNF F s) [] (buildTransfer_2 α u v i is d).1 = true ∧
        (∀ st ∈ (buildTransfer_2 α u v i is d).1, RRefW2 n F.length s st.clause) ∧
        (∀ i' ∈ is, HasStepClause (buildTransfer_2 α u v i is d).1 ((buildTransfer_2 α u v i is d).2 i')
          ([⟨rrefVarP u, false⟩, ⟨rrefVarP v, false⟩,
            ⟨if α i then rrefVarL u ⟨v.val + 1, by omega⟩ else rrefVarR u ⟨v.val + 1, by omega⟩, false⟩,
            ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩,
            ⟨rrefVarD v i' (α i'), false⟩, ⟨rrefVarD u i' (α i'), true⟩])) ∧
        (buildTransfer_2 α u v i is d).1.length ≤ d.length + 2 * is.length ∧
        ∀ k ck, HasStepClause d k ck → HasStepClause (buildTransfer_2 α u v i is d).1 k ck
  | [], d, _, hd, hw => by
      dsimp only [buildTransfer_2]
      exact ⟨hd, hw, fun _ h => False.elim (List.not_mem_nil h),
        by simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, le_refl], fun _ _ h => h⟩
  | i' :: is, d, hne, hd, hw => by
      have hne' : i ≠ i' := Ne.symm (hne i' List.mem_cons_self)
      let eVar : Fin (rrefVarCount n F.length s) :=
        if α i then rrefVarL u ⟨v.val + 1, by omega⟩ else rrefVarR u ⟨v.val + 1, by omega⟩
      let eRefVar : Fin (refVarCount n F.length s) :=
        if α i then refVarL u ⟨v.val + 1, by omega⟩ else refVarR u ⟨v.val + 1, by omega⟩
      have heRef : liftRefVar eRefVar = eVar := by
        cases hα : α i <;> simp [eRefVar, eVar, hα, liftRefVar, rrefVarL, rrefVarR]
      have hmE : refMentionIndex eRefVar = u := by
        cases hα : α i <;> simp only [eRefVar, hα, Bool.false_eq_true, ↓reduceIte]
        · exact refMentionIndex_refVarR u _
        · exact refMentionIndex_refVarL u _
      have hmEv : rrefMentionIndex eVar = u := heRef ▸ hmE
      let axT : Clause (refVarCount n F.length s) :=
        [⟨eRefVar, false⟩, ⟨refVarV u ⟨i.val + 1, by omega⟩, false⟩,
          ⟨refVarD v i' (α i'), false⟩, ⟨refVarD u i' (α i'), true⟩]
      have haxT : axT ∈ refCNF F s := by
        cases hα : α i
        · simpa [axT, eRefVar, hα] using a18_m hs u v hne' (α i')
        · simpa [axT, eRefVar, hα] using a17_m hs u v hne' (α i')
      let tgtT : Clause (rrefVarCount n F.length s) :=
        [⟨rrefVarP u, false⟩, ⟨rrefVarP v, false⟩, ⟨eVar, false⟩,
          ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩,
          ⟨rrefVarD v i' (α i'), false⟩, ⟨rrefVarD u i' (α i'), true⟩]
      have hstT := addRelAx2_pair_spec hs u v d axT tgtT hd hw haxT (by simp [tgtT]) (by simp [tgtT])
        (fun lt hlt => by
          simp only [axT, List.mem_cons, List.mem_nil_iff, or_false] at hlt
          rcases hlt with rfl | rfl | rfl | rfl
          · exact ⟨Or.inl hmE, by simp [tgtT, heRef]⟩
          · exact ⟨Or.inl (refMentionIndex_refVarV _ _), by simp [tgtT, rrefVarV, liftRefVar]⟩
          · exact ⟨Or.inr (refMentionIndex_refVarD _ _ _), by simp [tgtT, rrefVarD, liftRefVar]⟩
          · exact ⟨Or.inl (refMentionIndex_refVarD _ _ _), by simp [tgtT, rrefVarD, liftRefVar]⟩)
        (fun lt hlt => by
          simp only [tgtT, List.mem_cons, List.mem_nil_iff, or_false] at hlt
          rcases hlt with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl (rrefMentionIndex_rrefVarP u)
          · exact Or.inr (rrefMentionIndex_rrefVarP v)
          · exact Or.inl hmEv
          · exact Or.inl (rrefMentionIndex_rrefVarV u _)
          · exact Or.inr (rrefMentionIndex_rrefVarD v i' (α i'))
          · exact Or.inl (rrefMentionIndex_rrefVarD u i' (α i')))
      let stT := addRelAx2 axT tgtT d
      have hRec := buildTransfer_2_spec hs α u v i is stT.1 (fun y hy => hne y (List.mem_cons_of_mem _ hy))
        hstT.1 hstT.2.1
      dsimp only [buildTransfer_2]
      refine ⟨hRec.1, hRec.2.1, fun x hx => ?_, ?_, fun k ck hk => hRec.2.2.2.2 k ck (hstT.2.2.2.2 k ck hk)⟩
      · by_cases heq : x = i'
        · subst heq; simp only [↓reduceIte]; exact hRec.2.2.2.2 _ _ hstT.2.2.1
        · simp only [heq, ↓reduceIte]; exact hRec.2.2.1 x (List.mem_of_ne_of_mem heq (by simpa using hx))
      · have hs1 : stT.1.length = d.length + 2 := hstT.2.2.2.1
        have hs2 : (buildTransfer_2 α u v i is stT.1).1.length ≤ stT.1.length + 2 * is.length := hRec.2.2.2.1
        dsimp only [stT] at hs1 hs2 ⊢
        change (buildTransfer_2 α u v i is (addRelAx2 axT tgtT d).1).1.length ≤
          d.length + 2 * (i' :: is).length
        simp only [List.length_cons]; omega

private def deriveEdgeStep_2 {n m s : Nat} (α : Fin n → Bool) (u v : Fin s) (i : Fin n)
    (vIdx : Nat) (d : List (RStep n m s)) : List (RStep n m s) × Nat :=
  let eVar : Fin (rrefVarCount n m s) :=
    if α i then rrefVarL u ⟨v.val + 1, by omega⟩ else rrefVarR u ⟨v.val + 1, by omega⟩
  let eRefVar : Fin (refVarCount n m s) :=
    if α i then refVarL u ⟨v.val + 1, by omega⟩ else refVarR u ⟨v.val + 1, by omega⟩
  let axMain : Clause (refVarCount n m s) :=
    [⟨eRefVar, false⟩, ⟨refVarV u ⟨i.val + 1, by omega⟩, false⟩, ⟨refVarD v i (!(α i)), true⟩]
  let mainC : Clause (rrefVarCount n m s) :=
    [⟨rrefVarP u, false⟩, ⟨rrefVarP v, false⟩, ⟨eVar, false⟩,
      ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩, ⟨rrefVarD v i (!(α i)), true⟩]
  let sm := addRelAx2 axMain mainC d
  let ax20 : Clause (refVarCount n m s) := [⟨refVarD v i false, false⟩, ⟨refVarD v i true, false⟩]
  let a20C : Clause (rrefVarCount n m s) :=
    [⟨rrefVarP v, false⟩, ⟨rrefVarD v i (!(α i)), false⟩, ⟨rrefVarD v i (α i), false⟩]
  let sa20 := addRelAx2 ax20 a20C sm.1
  let flipC : Clause (rrefVarCount n m s) :=
    [⟨rrefVarP u, false⟩, ⟨rrefVarP v, false⟩, ⟨eVar, false⟩,
      ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩, ⟨rrefVarD v i (α i), false⟩]
  let cutFlip := pushResBw sa20.1 (rrefVarD v i (!(α i))) sm.2 sa20.2 flipC
  let restI := (List.finRange n).filter (· != i)
  let basePre : Clause (rrefVarCount n m s) :=
    [⟨rrefVarP u, false⟩, ⟨rrefVarP v, false⟩, ⟨eVar, false⟩, ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩]
  let postTrue : Clause (rrefVarCount n m s) :=
    restI.map (fun i' => ⟨rrefVarD v i' (α i'), true⟩) ++ basePre
  let cutTrue := pushResBw cutFlip.1 (rrefVarD v i (α i)) vIdx cutFlip.2 postTrue
  let baseAfterTransfer : Clause (rrefVarCount n m s) := basePre ++ trueLineLits α u
  let trs := buildTransfer_2 α u v i restI cutTrue.1
  let cutPreW := pushWeakBw trs.1 cutTrue.2
    (restI.map (fun i' => ⟨rrefVarD v i' (α i'), true⟩) ++ baseAfterTransfer)
  let cutTr := cutPrefix2 baseAfterTransfer (fun i' => rrefVarD v i' (α i')) trs.2 restI cutPreW.1 cutPreW.2
  let axEdge : Clause (rrefVarCount n m s) := [⟨rrefVarP u, false⟩, ⟨eVar, false⟩, ⟨rrefVarP v, true⟩]
  let sEdge := pushAxBw cutTr.1 axEdge
  let finalC : Clause (rrefVarCount n m s) :=
    [⟨rrefVarP u, false⟩, ⟨eVar, false⟩, ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩] ++ trueLineLits α u
  pushResBw sEdge.1 (rrefVarP v) sEdge.2 cutTr.2 finalC

private theorem deriveEdgeStep_2_spec {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s)
    (α : Fin n → Bool) (u v : Fin s) (i : Fin n) (vIdx : Nat) (d : List (RStep n F.length s))
    (hd : dagStepsValid (rrefCNF F s) [] d = true) (hw : ∀ st ∈ d, RRefW2 n F.length s st.clause)
    (hv : HasStepClause d vIdx (trueLineClause α v)) :
    dagStepsValid (rrefCNF F s) [] (deriveEdgeStep_2 α u v i vIdx d).1 = true ∧
      (∀ st ∈ (deriveEdgeStep_2 α u v i vIdx d).1, RRefW2 n F.length s st.clause) ∧
      HasStepClause (deriveEdgeStep_2 α u v i vIdx d).1 (deriveEdgeStep_2 α u v i vIdx d).2
        ([⟨rrefVarP u, false⟩,
          ⟨if α i then rrefVarL u ⟨v.val + 1, by omega⟩ else rrefVarR u ⟨v.val + 1, by omega⟩, false⟩,
          ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩] ++ trueLineLits α u) ∧
      (deriveEdgeStep_2 α u v i vIdx d).1.length ≤ d.length + 3 * n + 10 ∧
      ∀ k ck, HasStepClause d k ck → HasStepClause (deriveEdgeStep_2 α u v i vIdx d).1 k ck := by
  dsimp only [deriveEdgeStep_2]
  let eVar : Fin (rrefVarCount n F.length s) :=
    if α i then rrefVarL u ⟨v.val + 1, by omega⟩ else rrefVarR u ⟨v.val + 1, by omega⟩
  let eRefVar : Fin (refVarCount n F.length s) :=
    if α i then refVarL u ⟨v.val + 1, by omega⟩ else refVarR u ⟨v.val + 1, by omega⟩
  have heRef : liftRefVar eRefVar = eVar := by
    cases hα : α i <;> simp [eRefVar, eVar, hα, liftRefVar, rrefVarL, rrefVarR]
  have hmE : refMentionIndex eRefVar = u := by
    cases hα : α i <;> simp only [eRefVar, hα, Bool.false_eq_true, ↓reduceIte]
    · exact refMentionIndex_refVarR u _
    · exact refMentionIndex_refVarL u _
  have hmEv : rrefMentionIndex eVar = u := heRef ▸ hmE
  let axMain : Clause (refVarCount n F.length s) :=
    [⟨eRefVar, false⟩, ⟨refVarV u ⟨i.val + 1, by omega⟩, false⟩, ⟨refVarD v i (!(α i)), true⟩]
  have haxMain : axMain ∈ refCNF F s := by
    cases hα : α i
    · simpa [axMain, eRefVar, hα] using a16_m hs u v i
    · simpa [axMain, eRefVar, hα] using a15_m hs u v i
  let mainC : Clause (rrefVarCount n F.length s) :=
    [⟨rrefVarP u, false⟩, ⟨rrefVarP v, false⟩, ⟨eVar, false⟩,
      ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩, ⟨rrefVarD v i (!(α i)), true⟩]
  have hsm := addRelAx2_pair_spec hs u v d axMain mainC hd hw haxMain (by simp [mainC]) (by simp [mainC])
    (fun lt hlt => by
      simp only [axMain, List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with rfl | rfl | rfl
      · exact ⟨Or.inl hmE, by simp [mainC, heRef]⟩
      · exact ⟨Or.inl (refMentionIndex_refVarV _ _), by simp [mainC, rrefVarV, liftRefVar]⟩
      · exact ⟨Or.inr (refMentionIndex_refVarD _ _ _), by simp [mainC, rrefVarD, liftRefVar]⟩)
    (fun lt hlt => by
      simp only [mainC, List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (rrefMentionIndex_rrefVarP u)
      · exact Or.inr (rrefMentionIndex_rrefVarP v)
      · exact Or.inl hmEv
      · exact Or.inl (rrefMentionIndex_rrefVarV u _)
      · exact Or.inr (rrefMentionIndex_rrefVarD v i (!(α i))))
  let sm := addRelAx2 axMain mainC d
  let ax20 : Clause (refVarCount n F.length s) := [⟨refVarD v i false, false⟩, ⟨refVarD v i true, false⟩]
  let a20C : Clause (rrefVarCount n F.length s) :=
    [⟨rrefVarP v, false⟩, ⟨rrefVarD v i (!(α i)), false⟩, ⟨rrefVarD v i (α i), false⟩]
  have hsa20 := addRelAx2_one_spec hs v sm.1 ax20 a20C hsm.1 hsm.2.1 (a20_m hs v i) (by simp [a20C])
    (fun lt hlt => by
      simp only [ax20, List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with rfl | rfl <;> exact ⟨refMentionIndex_refVarD _ _ _, by
        cases hα : α i <;> simp [a20C, hα, rrefVarD, liftRefVar]⟩)
    (fun lt hlt => by
      simp only [a20C, List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with rfl | rfl | rfl
      · exact rrefMentionIndex_rrefVarP v
      · exact rrefMentionIndex_rrefVarD v i (!(α i))
      · exact rrefMentionIndex_rrefVarD v i (α i))
  let sa20 := addRelAx2 ax20 a20C sm.1
  let flipC : Clause (rrefVarCount n F.length s) :=
    [⟨rrefVarP u, false⟩, ⟨rrefVarP v, false⟩, ⟨eVar, false⟩,
      ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩, ⟨rrefVarD v i (α i), false⟩]
  have hw_flip : RRefW2 n F.length s flipC := rrefW2_of_pair u v fun lt hlt => by
    simp only [flipC, List.mem_cons, List.mem_nil_iff, or_false] at hlt
    rcases hlt with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (rrefMentionIndex_rrefVarP u)
    · exact Or.inr (rrefMentionIndex_rrefVarP v)
    · exact Or.inl hmEv
    · exact Or.inl (rrefMentionIndex_rrefVarV u _)
    · exact Or.inr (rrefMentionIndex_rrefVarD v i (α i))
  have hcutFlip := pushResBw_gen sa20.1 (rrefVarD v i (!(α i))) sm.2 sa20.2 mainC a20C flipC
    hsa20.1 hsa20.2.1 (hsa20.2.2.2.2 _ _ hsm.2.2.1) hsa20.2.2.1 (by simp [mainC]) (by simp [a20C])
    (fun lt hlt => by
      simp only [mainC, List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with rfl | rfl | rfl | rfl | rfl <;> simp [flipC])
    (fun lt hlt => by
      simp only [a20C, List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with rfl | rfl | rfl <;> simp [flipC])
    hw_flip
  let cutFlip := pushResBw sa20.1 (rrefVarD v i (!(α i))) sm.2 sa20.2 flipC
  let restI := (List.finRange n).filter (· != i)
  let basePre : Clause (rrefVarCount n F.length s) :=
    [⟨rrefVarP u, false⟩, ⟨rrefVarP v, false⟩, ⟨eVar, false⟩, ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩]
  let postTrue : Clause (rrefVarCount n F.length s) :=
    restI.map (fun i' => ⟨rrefVarD v i' (α i'), true⟩) ++ basePre
  have hw_basePre : ∀ lt ∈ basePre, rrefMentionIndex lt.var = u ∨ rrefMentionIndex lt.var = v := by
    intro lt hlt; simp only [basePre, List.mem_cons, List.mem_nil_iff, or_false] at hlt
    rcases hlt with rfl | rfl | rfl | rfl
    · exact Or.inl (rrefMentionIndex_rrefVarP u)
    · exact Or.inr (rrefMentionIndex_rrefVarP v)
    · exact Or.inl hmEv
    · exact Or.inl (rrefMentionIndex_rrefVarV u _)
  have hw_postTrue : RRefW2 n F.length s postTrue := rrefW2_of_pair u v fun lt hlt => by
    rcases List.mem_append.mp hlt with hl | hr
    · obtain ⟨i', _, rfl⟩ := List.mem_map.mp hl; exact Or.inr (rrefMentionIndex_rrefVarD v i' (α i'))
    · exact hw_basePre lt hr
  have hcutTrue := pushResBw_gen cutFlip.1 (rrefVarD v i (α i)) vIdx cutFlip.2 (trueLineClause α v) flipC postTrue
    hcutFlip.1 hcutFlip.2.1 (hcutFlip.2.2.2.2 _ _ (hsa20.2.2.2.2 _ _ (hsm.2.2.2.2 _ _ hv))) hcutFlip.2.2.1
    (List.mem_cons_of_mem _ (mem_trueLineLits2 α v i)) (by simp [flipC])
    (fun lt hlt => by
      rcases List.mem_cons.mp hlt with rfl | htl
      · exact Or.inr (List.mem_append_right _ (by simp [basePre]))
      · obtain ⟨i', _, rfl⟩ := List.mem_map.mp htl
        by_cases heq : i' = i
        · subst heq; exact Or.inl rfl
        · exact Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨i', by simp [restI, heq], rfl⟩)))
    (fun lt hlt => by
      simp only [flipC, List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr (List.mem_append_right _ (by simp [basePre])))
    hw_postTrue
  let cutTrue := pushResBw cutFlip.1 (rrefVarD v i (α i)) vIdx cutFlip.2 postTrue
  let baseAfterTransfer : Clause (rrefVarCount n F.length s) := basePre ++ trueLineLits α u
  have htrs := buildTransfer_2_spec hs α u v i restI cutTrue.1
    (fun i' hi' => by simp only [restI, List.mem_filter, bne_iff_ne] at hi'; exact hi'.2)
    hcutTrue.1 hcutTrue.2.1
  let trs := buildTransfer_2 α u v i restI cutTrue.1
  have hw_preW : RRefW2 n F.length s
      (restI.map (fun i' => ⟨rrefVarD v i' (α i'), true⟩) ++ baseAfterTransfer) :=
    rrefW2_of_pair u v fun lt hlt => by
      rcases List.mem_append.mp hlt with hl | hr
      · obtain ⟨i', _, rfl⟩ := List.mem_map.mp hl; exact Or.inr (rrefMentionIndex_rrefVarD v i' (α i'))
      · rcases List.mem_append.mp hr with h1 | h2
        · exact hw_basePre lt h1
        · exact Or.inl (trueLineLits_sub2 α u lt h2)
  have hPreW := pushWeakBw_gen trs.1 cutTrue.2 postTrue
    (restI.map (fun i' => ⟨rrefVarD v i' (α i'), true⟩) ++ baseAfterTransfer)
    htrs.1 htrs.2.1 (htrs.2.2.2.2 _ _ hcutTrue.2.2.1)
    (fun lt hlt => by
      rcases List.mem_append.mp hlt with hl | hr
      · exact List.mem_append_left _ hl
      · exact List.mem_append_right _ (List.mem_append_left _ hr))
    hw_preW
  let cutPreW := pushWeakBw trs.1 cutTrue.2
    (restI.map (fun i' => ⟨rrefVarD v i' (α i'), true⟩) ++ baseAfterTransfer)
  let trP : Fin n → Clause (rrefVarCount n F.length s) := fun i' =>
    [⟨rrefVarP u, false⟩, ⟨rrefVarP v, false⟩, ⟨eVar, false⟩,
      ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩,
      ⟨rrefVarD v i' (α i'), false⟩, ⟨rrefVarD u i' (α i'), true⟩]
  have hcutTr := cutPrefix2_spec (P := RRefW2 n F.length s) baseAfterTransfer
    (fun i' => rrefVarD v i' (α i')) trs.2 trP restI cutPreW.1 cutPreW.2 hPreW.1 hPreW.2.1
    (fun suf => rrefW2_of_pair u v fun lt hlt => by
      rcases List.mem_append.mp hlt with hl | hr
      · obtain ⟨i', _, rfl⟩ := List.mem_map.mp hl; exact Or.inr (rrefMentionIndex_rrefVarD v i' (α i'))
      · rcases List.mem_append.mp hr with h1 | h2
        · exact hw_basePre lt h1
        · exact Or.inl (trueLineLits_sub2 α u lt h2))
    hPreW.2.2.1 (fun i' hi' => hPreW.2.2.2.2 _ _ (htrs.2.2.1 i' hi'))
    (fun i' _ => by simp [trP])
    (fun i' _ lt hlt => by
      dsimp only [trP] at hlt
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (List.mem_append_left _ (by simp [basePre]))
      · exact Or.inr (List.mem_append_left _ (by simp [basePre]))
      · exact Or.inr (List.mem_append_left _ (by simp [basePre]))
      · exact Or.inr (List.mem_append_left _ (by simp [basePre]))
      · exact Or.inl rfl
      · exact Or.inr (List.mem_append_right _ (mem_trueLineLits2 α u i')))
  let cutTr := cutPrefix2 baseAfterTransfer (fun i' => rrefVarD v i' (α i')) trs.2 restI cutPreW.1 cutPreW.2
  let axEdge : Clause (rrefVarCount n F.length s) := [⟨rrefVarP u, false⟩, ⟨eVar, false⟩, ⟨rrefVarP v, true⟩]
  have haxEdge : axEdge ∈ rrefCNF F s := by
    cases hα : α i
    · simpa [axEdge, eVar, hα] using a23_m hs u v
    · simpa [axEdge, eVar, hα] using a22_m hs u v
  have hw_axEdge : RRefW2 n F.length s axEdge := rrefW2_of_pair u v fun lt hlt => by
    simp only [axEdge, List.mem_cons, List.mem_nil_iff, or_false] at hlt
    rcases hlt with rfl | rfl | rfl
    · exact Or.inl (rrefMentionIndex_rrefVarP u)
    · exact Or.inl hmEv
    · exact Or.inr (rrefMentionIndex_rrefVarP v)
  have hsEdge := pushAxBw_gen cutTr.1 axEdge hcutTr.1 hcutTr.2.1 haxEdge hw_axEdge
  let sEdge := pushAxBw cutTr.1 axEdge
  let finalC : Clause (rrefVarCount n F.length s) :=
    [⟨rrefVarP u, false⟩, ⟨eVar, false⟩, ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩] ++ trueLineLits α u
  have hw_final : RRefW2 n F.length s finalC := rrefW2_of_one u fun lt hlt => by
    rcases List.mem_append.mp hlt with hl | hr
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact rrefMentionIndex_rrefVarP u
      · exact hmEv
      · exact rrefMentionIndex_rrefVarV u _
    · exact trueLineLits_sub2 α u lt hr
  have hcutP := pushResBw_gen sEdge.1 (rrefVarP v) sEdge.2 cutTr.2 axEdge baseAfterTransfer finalC
    hsEdge.1 hsEdge.2.1 hsEdge.2.2.1 (hsEdge.2.2.2.2 _ _ hcutTr.2.2.1)
    (by simp [axEdge]) (by simp [baseAfterTransfer, basePre])
    (fun lt hlt => by
      simp only [axEdge, List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (by simp [finalC]))
    (fun lt hlt => by
      rcases List.mem_append.mp hlt with hl | hr
      · simp only [basePre, List.mem_cons, List.mem_nil_iff, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (by simp [finalC])
      · exact Or.inr (List.mem_append_right _ hr))
    hw_final
  have hrestI : restI.length ≤ n := le_trans (List.length_filter_le _ _) List.length_finRange.le
  refine ⟨hcutP.1, hcutP.2.1, hcutP.2.2.1, ?_, fun k ck hk => hcutP.2.2.2.2 k ck
    (hsEdge.2.2.2.2 k ck (hcutTr.2.2.2.2 k ck (hPreW.2.2.2.2 k ck (htrs.2.2.2.2 k ck
      (hcutTrue.2.2.2.2 k ck (hcutFlip.2.2.2.2 k ck (hsa20.2.2.2.2 k ck (hsm.2.2.2.2 k ck hk))))))))⟩
  calc (pushResBw sEdge.1 (rrefVarP v) sEdge.2 cutTr.2 finalC).1.length
      = sEdge.1.length + 1 := hcutP.2.2.2.1
    _ = cutTr.1.length + 1 + 1 := by rw [hsEdge.2.2.2.1]
    _ ≤ (cutPreW.1.length + restI.length) + 2 := Nat.add_le_add_right hcutTr.2.2.2.1 2
    _ = trs.1.length + 1 + restI.length + 2 := by rw [hPreW.2.2.2.1]
    _ ≤ (cutTrue.1.length + 2 * restI.length) + 1 + restI.length + 2 := by
        have h5 : trs.1.length ≤ cutTrue.1.length + 2 * restI.length := htrs.2.2.2.1
        omega
    _ = cutFlip.1.length + 1 + 2 * restI.length + 1 + restI.length + 2 := by rw [hcutTrue.2.2.2.1]
    _ = sa20.1.length + 1 + 1 + 2 * restI.length + 1 + restI.length + 2 := by rw [hcutFlip.2.2.2.1]
    _ = sm.1.length + 2 + 1 + 1 + 2 * restI.length + 1 + restI.length + 2 := by rw [hsa20.2.2.2.1]
    _ = d.length + 2 + 2 + 1 + 1 + 2 * restI.length + 1 + restI.length + 2 := by rw [hsm.2.2.2.1]
    _ ≤ d.length + 3 * n + 10 := by omega

private def emitEdgePartners_2 {n m s : Nat} (α : Fin n → Bool) (u : Fin s) (i : Fin n)
    (prevIdx : Fin s → Nat) :
    List (Fin s) → List (RStep n m s) → List (RStep n m s) × (Fin s → Nat)
  | [], d => (d, fun _ => 0)
  | v :: vs, d =>
      let recP := emitEdgePartners_2 α u i prevIdx vs d
      if v.val < u.val then
        let stE := deriveEdgeStep_2 α u v i (prevIdx v) recP.1
        (stE.1, fun v' => if v' = v then stE.2 else recP.2 v')
      else
        let eVar : Fin (rrefVarCount n m s) :=
          if α i then rrefVarL u ⟨v.val + 1, by omega⟩ else rrefVarR u ⟨v.val + 1, by omega⟩
        let eRef : Fin (refVarCount n m s) :=
          if α i then refVarL u ⟨v.val + 1, by omega⟩ else refVarR u ⟨v.val + 1, by omega⟩
        let stO := addRelAx2 [⟨eRef, false⟩] [⟨rrefVarP u, false⟩, ⟨eVar, false⟩] recP.1
        (stO.1, fun v' => if v' = v then stO.2 else recP.2 v')

private theorem emitEdgePartners_2_spec {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s)
    (α : Fin n → Bool) (u : Fin s) (i : Fin n) (prevIdx : Fin s → Nat) :
    ∀ (vs : List (Fin s)) (d : List (RStep n F.length s)),
      dagStepsValid (rrefCNF F s) [] d = true → (∀ st ∈ d, RRefW2 n F.length s st.clause) →
      (∀ v, v.val < u.val → HasStepClause d (prevIdx v) (trueLineClause α v)) →
      dagStepsValid (rrefCNF F s) [] (emitEdgePartners_2 α u i prevIdx vs d).1 = true ∧
        (∀ st ∈ (emitEdgePartners_2 α u i prevIdx vs d).1, RRefW2 n F.length s st.clause) ∧
        (∀ v ∈ vs, HasStepClause (emitEdgePartners_2 α u i prevIdx vs d).1
          ((emitEdgePartners_2 α u i prevIdx vs d).2 v)
          ([⟨rrefVarP u, false⟩,
            ⟨if α i then rrefVarL u ⟨v.val + 1, by omega⟩ else rrefVarR u ⟨v.val + 1, by omega⟩, false⟩] ++
            if v.val < u.val then [⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩] ++ trueLineLits α u else [])) ∧
        (emitEdgePartners_2 α u i prevIdx vs d).1.length ≤ d.length + vs.length * (3 * n + 10) ∧
        ∀ k ck, HasStepClause d k ck → HasStepClause (emitEdgePartners_2 α u i prevIdx vs d).1 k ck
  | [], d, hd, hw, _ => by
      dsimp only [emitEdgePartners_2]
      exact ⟨hd, hw, fun _ h => False.elim (List.not_mem_nil h),
        by simp only [List.length_nil, Nat.zero_mul, Nat.add_zero, le_refl], fun _ _ h => h⟩
  | v :: vs, d, hd, hw, hprev => by
      dsimp only [emitEdgePartners_2]
      have hRec := emitEdgePartners_2_spec hs α u i prevIdx vs d hd hw hprev
      let recP := emitEdgePartners_2 α u i prevIdx vs d
      by_cases hlt : v.val < u.val
      · simp only [hlt, ↓reduceIte]
        have hstE := deriveEdgeStep_2_spec hs α u v i (prevIdx v) recP.1 hRec.1 hRec.2.1
          (hRec.2.2.2.2 _ _ (hprev v hlt))
        refine ⟨hstE.1, hstE.2.1, fun v' hv' => ?_, ?_,
          fun k ck hk => hstE.2.2.2.2 k ck (hRec.2.2.2.2 k ck hk)⟩
        · by_cases heq : v' = v
          · subst heq; simp only [↓reduceIte, hlt]; exact hstE.2.2.1
          · simp only [heq, ↓reduceIte]
            exact hstE.2.2.2.2 _ _ (hRec.2.2.1 v' (List.mem_of_ne_of_mem heq (by simpa using hv')))
        · have h1 : recP.1.length ≤ d.length + vs.length * (3 * n + 10) := hRec.2.2.2.1
          have h2 : (deriveEdgeStep_2 α u v i (prevIdx v) recP.1).1.length ≤
              recP.1.length + (3 * n + 10) := hstE.2.2.2.1
          rw [List.length_cons, Nat.add_one_mul]
          calc (deriveEdgeStep_2 α u v i (prevIdx v) recP.1).1.length
              ≤ recP.1.length + (3 * n + 10) := h2
            _ ≤ d.length + vs.length * (3 * n + 10) + (3 * n + 10) :=
                Nat.add_le_add_right h1 _
            _ = d.length + (vs.length * (3 * n + 10) + (3 * n + 10)) := Nat.add_assoc _ _ _
      · simp only [hlt, ↓reduceIte]
        have hle : u.val ≤ v.val := Nat.le_of_not_lt hlt
        let eVar : Fin (rrefVarCount n F.length s) :=
          if α i then rrefVarL u ⟨v.val + 1, by omega⟩ else rrefVarR u ⟨v.val + 1, by omega⟩
        let eRef : Fin (refVarCount n F.length s) :=
          if α i then refVarL u ⟨v.val + 1, by omega⟩ else refVarR u ⟨v.val + 1, by omega⟩
        have heRef : liftRefVar eRef = eVar := by
          cases hα : α i <;> simp [eRef, eVar, hα, liftRefVar, rrefVarL, rrefVarR]
        have hmE : refMentionIndex eRef = u := by
          cases hα : α i <;> simp only [eRef, hα, Bool.false_eq_true, ↓reduceIte]
          · exact refMentionIndex_refVarR u _
          · exact refMentionIndex_refVarL u _
        have hmEv : rrefMentionIndex eVar = u := heRef ▸ hmE
        have hax : [⟨eRef, false⟩] ∈ refCNF F s := by
          cases hα : α i
          · simpa [eRef, hα] using a14_m hs hle
          · simpa [eRef, hα] using a13_m hs hle
        let tgtC : Clause (rrefVarCount n F.length s) := [⟨rrefVarP u, false⟩, ⟨eVar, false⟩]
        have hstO := addRelAx2_one_spec hs u recP.1 [⟨eRef, false⟩] tgtC hRec.1 hRec.2.1 hax (by simp [tgtC])
          (fun lt hlt0 => by
            simp only [List.mem_singleton] at hlt0; subst hlt0
            exact ⟨hmE, by simp [tgtC, heRef]⟩)
          (fun lt hlt0 => by
            simp only [tgtC, List.mem_cons, List.mem_nil_iff, or_false] at hlt0
            rcases hlt0 with rfl | rfl; exact rrefMentionIndex_rrefVarP u; exact hmEv)
        refine ⟨hstO.1, hstO.2.1, fun v' hv' => ?_, ?_,
          fun k ck hk => hstO.2.2.2.2 k ck (hRec.2.2.2.2 k ck hk)⟩
        · by_cases heq : v' = v
          · subst heq; simp only [↓reduceIte, hlt, List.append_nil]; exact hstO.2.2.1
          · simp only [heq, ↓reduceIte]
            exact hstO.2.2.2.2 _ _ (hRec.2.2.1 v' (List.mem_of_ne_of_mem heq (by simpa using hv')))
        · have h1 : recP.1.length ≤ d.length + vs.length * (3 * n + 10) := hRec.2.2.2.1
          have h2 : (addRelAx2 [⟨eRef, false⟩] tgtC recP.1).1.length = recP.1.length + 2 :=
            hstO.2.2.2.1
          rw [List.length_cons, Nat.add_one_mul]
          dsimp only [recP] at h1 h2
          calc (addRelAx2 [⟨if α i = true then refVarL u ⟨v.val + 1, by omega⟩
                  else refVarR u ⟨v.val + 1, by omega⟩, false⟩]
                [⟨rrefVarP u, false⟩, ⟨if α i = true then rrefVarL u ⟨v.val + 1, by omega⟩
                  else rrefVarR u ⟨v.val + 1, by omega⟩, false⟩]
                (emitEdgePartners_2 α u i prevIdx vs d).1).1.length
              = (emitEdgePartners_2 α u i prevIdx vs d).1.length + 2 := h2
            _ ≤ d.length + vs.length * (3 * n + 10) + 2 := Nat.add_le_add_right h1 2
            _ ≤ d.length + (vs.length * (3 * n + 10) + (3 * n + 10)) := by omega

private def deriveA1Branch_2 {n m s : Nat} (α : Fin n → Bool) (u : Fin s) (i : Fin n)
    (prevIdx : Fin s → Nat) (d : List (RStep n m s)) : List (RStep n m s) × Nat :=
  let ep := emitEdgePartners_2 α u i prevIdx (List.finRange s) d
  let edgeVar : Fin s → Fin (rrefVarCount n m s) := fun v =>
    if α i then rrefVarL u ⟨v.val + 1, by omega⟩ else rrefVarR u ⟨v.val + 1, by omega⟩
  let edge0 : Fin (rrefVarCount n m s) := if α i then rrefVarL u 0 else rrefVarR u 0
  let edgeAx : Clause (refVarCount n m s) :=
    (List.finRange (s + 1)).map fun v => ⟨if α i then refVarL u v else refVarR u v, true⟩
  let midBase : Clause (rrefVarCount n m s) :=
    [⟨rrefVarP u, false⟩, ⟨edge0, true⟩, ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩] ++ trueLineLits α u
  let axTgt : Clause (rrefVarCount n m s) := (List.finRange s).map (fun v => ⟨edgeVar v, true⟩) ++ midBase
  let sEdge := addRelAx2 edgeAx axTgt ep.1
  let cutE := cutPrefix2 midBase edgeVar ep.2 (List.finRange s) sEdge.1 sEdge.2
  pushWeakBw cutE.1 cutE.2 (a1BranchClause2 α u i)

private theorem deriveA1Branch_2_spec {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s)
    (α : Fin n → Bool) (u : Fin s) (i : Fin n) (prevIdx : Fin s → Nat) (d : List (RStep n F.length s))
    (hd : dagStepsValid (rrefCNF F s) [] d = true) (hw : ∀ st ∈ d, RRefW2 n F.length s st.clause)
    (hprev : ∀ v, v.val < u.val → HasStepClause d (prevIdx v) (trueLineClause α v)) :
    dagStepsValid (rrefCNF F s) [] (deriveA1Branch_2 α u i prevIdx d).1 = true ∧
      (∀ st ∈ (deriveA1Branch_2 α u i prevIdx d).1, RRefW2 n F.length s st.clause) ∧
      HasStepClause (deriveA1Branch_2 α u i prevIdx d).1 (deriveA1Branch_2 α u i prevIdx d).2
        (a1BranchClause2 α u i) ∧
      (deriveA1Branch_2 α u i prevIdx d).1.length ≤ d.length + s * (3 * n + 11) + 4 ∧
      ∀ k ck, HasStepClause d k ck → HasStepClause (deriveA1Branch_2 α u i prevIdx d).1 k ck := by
  dsimp only [deriveA1Branch_2]
  have hep := emitEdgePartners_2_spec hs α u i prevIdx (List.finRange s) d hd hw hprev
  let ep := emitEdgePartners_2 α u i prevIdx (List.finRange s) d
  let edgeVar : Fin s → Fin (rrefVarCount n F.length s) := fun v =>
    if α i then rrefVarL u ⟨v.val + 1, by omega⟩ else rrefVarR u ⟨v.val + 1, by omega⟩
  let edge0 : Fin (rrefVarCount n F.length s) := if α i then rrefVarL u 0 else rrefVarR u 0
  let edgeAx : Clause (refVarCount n F.length s) :=
    (List.finRange (s + 1)).map fun v => ⟨if α i then refVarL u v else refVarR u v, true⟩
  have hax : edgeAx ∈ refCNF F s := by
    cases hα : α i
    · simpa [edgeAx, hα] using a4_m hs u
    · simpa [edgeAx, hα] using a3_m hs u
  have hmEv : ∀ v : Fin s, rrefMentionIndex (edgeVar v) = u := fun v => by
    cases hα : α i <;> simp only [edgeVar, hα, Bool.false_eq_true, ↓reduceIte]
    · exact rrefMentionIndex_rrefVarR u _
    · exact rrefMentionIndex_rrefVarL u _
  have hmE0 : rrefMentionIndex edge0 = u := by
    cases hα : α i <;> simp only [edge0, hα, Bool.false_eq_true, ↓reduceIte]
    · exact rrefMentionIndex_rrefVarR u 0
    · exact rrefMentionIndex_rrefVarL u 0
  let midBase : Clause (rrefVarCount n F.length s) :=
    [⟨rrefVarP u, false⟩, ⟨edge0, true⟩, ⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩] ++ trueLineLits α u
  let axTgt : Clause (rrefVarCount n F.length s) := (List.finRange s).map (fun v => ⟨edgeVar v, true⟩) ++ midBase
  have hw_mid : ∀ lt ∈ midBase, rrefMentionIndex lt.var = u := fun lt hlt => by
    rcases List.mem_append.mp hlt with hl | hr
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
      rcases hl with rfl | rfl | rfl
      · exact rrefMentionIndex_rrefVarP u
      · exact hmE0
      · exact rrefMentionIndex_rrefVarV u _
    · exact trueLineLits_sub2 α u lt hr
  have hsEdge := addRelAx2_one_spec hs u ep.1 edgeAx axTgt hep.1 hep.2.1 hax (by simp [axTgt, midBase])
    (fun lt hlt => by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hlt
      refine ⟨?_, ?_⟩
      · cases α i; exact refMentionIndex_refVarR u v; exact refMentionIndex_refVarL u v
      · rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨v', rfl⟩
        · cases hα : α i <;> simp [axTgt, midBase, edge0, liftRefVar, hα, rrefVarL, rrefVarR]
        · refine List.mem_append_left _ (List.mem_map.mpr ⟨v', List.mem_finRange _, ?_⟩)
          have hv_eq : (⟨v'.val + 1, by omega⟩ : Fin (s + 1)) = v'.succ := Fin.ext rfl
          cases hα : α i <;> simp [edgeVar, liftRefVar, hα, rrefVarL, rrefVarR, hv_eq])
    (fun lt hlt => by
      rcases List.mem_append.mp hlt with hl | hr
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl; exact hmEv v
      · exact hw_mid lt hr)
  let sEdge := addRelAx2 edgeAx axTgt ep.1
  let epC : Fin s → Clause (rrefVarCount n F.length s) := fun v =>
    [⟨rrefVarP u, false⟩, ⟨edgeVar v, false⟩] ++
      if v.val < u.val then [⟨rrefVarV u ⟨i.val + 1, by omega⟩, false⟩] ++ trueLineLits α u else []
  have hcutE := cutPrefix2_spec (P := RRefW2 n F.length s) midBase edgeVar ep.2 epC
    (List.finRange s) sEdge.1 sEdge.2 hsEdge.1 hsEdge.2.1
    (fun suf => rrefW2_of_one u fun lt hlt => by
      rcases List.mem_append.mp hlt with hl | hr
      · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl; exact hmEv v
      · exact hw_mid lt hr)
    hsEdge.2.2.1 (fun v _ => hsEdge.2.2.2.2 _ _ (hep.2.2.1 v (List.mem_finRange v)))
    (fun v _ => by simp [epC])
    (fun v _ lt hlt => by
      dsimp only [epC] at hlt
      rcases List.mem_cons.mp hlt with rfl | htl
      · exact Or.inr (by simp [midBase])
      · rcases List.mem_cons.mp htl with rfl | htl'
        · exact Or.inl rfl
        · split_ifs at htl'
          · rcases List.mem_cons.mp htl' with rfl | htl''
            · exact Or.inr (by simp [midBase])
            · exact Or.inr (List.mem_append_right _ htl'')
          · cases htl')
  let cutE := cutPrefix2 midBase edgeVar ep.2 (List.finRange s) sEdge.1 sEdge.2
  have hfinW := pushWeakBw_gen cutE.1 cutE.2 midBase (a1BranchClause2 α u i) hcutE.1 hcutE.2.1
    hcutE.2.2.1 (fun lt hlt => by
      simp only [midBase, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hlt
      rcases hlt with (rfl | rfl | rfl) | hr
      · simp [a1BranchClause2]
      · cases hα : α i <;> simp [edge0, hα, a1BranchClause2]
      · simp [a1BranchClause2]
      · exact List.mem_append_right _ hr)
    (rrefW2_of_one u (a1BranchClause2_sub α u i))
  refine ⟨hfinW.1, hfinW.2.1, hfinW.2.2.1, ?_, fun k ck hk => hfinW.2.2.2.2 k ck
    (hcutE.2.2.2.2 k ck (hsEdge.2.2.2.2 k ck (hep.2.2.2.2 k ck hk)))⟩
  have h1 : ep.1.length ≤ d.length + s * (3 * n + 10) := by
    simpa only [List.length_finRange] using hep.2.2.2.1
  have h2 : sEdge.1.length = ep.1.length + 2 := hsEdge.2.2.2.1
  have h3 : cutE.1.length ≤ sEdge.1.length + s := by
    simpa only [List.length_finRange] using hcutE.2.2.2.1
  have h4 : (pushWeakBw cutE.1 cutE.2 (a1BranchClause2 α u i)).1.length = cutE.1.length + 1 :=
    hfinW.2.2.2.1
  have hdist : s * (3 * n + 10) + s = s * (3 * n + 11) := by
    rw [← Nat.mul_add_one s (3 * n + 10)]
  calc (deriveA1Branch_2 α u i prevIdx d).1.length
      = (pushWeakBw cutE.1 cutE.2 (a1BranchClause2 α u i)).1.length := rfl
    _ = cutE.1.length + 1 := h4
    _ ≤ sEdge.1.length + s + 1 := Nat.add_le_add_right h3 1
    _ = ep.1.length + 2 + s + 1 := by rw [h2]
    _ ≤ (d.length + s * (3 * n + 10)) + 2 + s + 1 := by omega
    _ ≤ d.length + (s * (3 * n + 11) + 4) := by omega

private def emitAllA1_2 {n m s : Nat} (α : Fin n → Bool) (u : Fin s) (prevIdx : Fin s → Nat) :
    List (Fin n) → List (RStep n m s) → List (RStep n m s) × (Fin n → Nat)
  | [], d => (d, fun _ => 0)
  | i :: is, d =>
      let b1 := deriveA1Branch_2 α u i prevIdx d
      let recB := emitAllA1_2 α u prevIdx is b1.1
      (recB.1, fun i' => if i' = i then b1.2 else recB.2 i')

private theorem emitAllA1_2_spec {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s)
    (α : Fin n → Bool) (u : Fin s) (prevIdx : Fin s → Nat) :
    ∀ (is : List (Fin n)) (d : List (RStep n F.length s)),
      dagStepsValid (rrefCNF F s) [] d = true → (∀ st ∈ d, RRefW2 n F.length s st.clause) →
      (∀ v, v.val < u.val → HasStepClause d (prevIdx v) (trueLineClause α v)) →
      dagStepsValid (rrefCNF F s) [] (emitAllA1_2 α u prevIdx is d).1 = true ∧
        (∀ st ∈ (emitAllA1_2 α u prevIdx is d).1, RRefW2 n F.length s st.clause) ∧
        (∀ i ∈ is, HasStepClause (emitAllA1_2 α u prevIdx is d).1
          ((emitAllA1_2 α u prevIdx is d).2 i) (a1BranchClause2 α u i)) ∧
        (emitAllA1_2 α u prevIdx is d).1.length ≤ d.length + is.length * (s * (3 * n + 11) + 4) ∧
        ∀ k ck, HasStepClause d k ck → HasStepClause (emitAllA1_2 α u prevIdx is d).1 k ck
  | [], d, hd, hw, _ => by
      dsimp only [emitAllA1_2]
      exact ⟨hd, hw, fun _ h => False.elim (List.not_mem_nil h),
        by simp only [List.length_nil, Nat.zero_mul, Nat.add_zero, le_refl], fun _ _ h => h⟩
  | i :: is, d, hd, hw, hprev => by
      dsimp only [emitAllA1_2]
      have hb1 := deriveA1Branch_2_spec hs α u i prevIdx d hd hw hprev
      let b1 := deriveA1Branch_2 α u i prevIdx d
      have hRec := emitAllA1_2_spec hs α u prevIdx is b1.1 hb1.1 hb1.2.1
        (fun v hv => hb1.2.2.2.2 _ _ (hprev v hv))
      refine ⟨hRec.1, hRec.2.1, fun i' hi' => ?_, ?_,
        fun k ck hk => hRec.2.2.2.2 k ck (hb1.2.2.2.2 k ck hk)⟩
      · by_cases heq : i' = i
        · subst heq; simp only [↓reduceIte]; exact hRec.2.2.2.2 _ _ hb1.2.2.1
        · simp only [heq, ↓reduceIte]; exact hRec.2.2.1 i' (List.mem_of_ne_of_mem heq (by simpa using hi'))
      · have h1 := hb1.2.2.2.1; have h2 := hRec.2.2.2.1
        dsimp only [b1] at h1 h2 ⊢; simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

private def deriveTrueLine_2 {n : Nat} (F : CNF n) (s : Nat) (hs : 0 < s)
    (α : Fin n → Bool) (u : Fin s) (prevIdx : Fin s → Nat)
    (d : List (RStep n F.length s)) : List (RStep n F.length s) × Nat :=
  if u.val = 0 then
    deriveTrueLineZero_2 F s hs α d
  else
    let a0res := emitAllA0_2 F s α u (List.finRange F.length) d
    let a1res := emitAllA1_2 α u prevIdx (List.finRange n) a0res.1
    let a1C : Clause (refVarCount n F.length s) := (List.finRange (n + 1)).map fun i => ⟨refVarV u i, true⟩
    let v0Base : Clause (rrefVarCount n F.length s) :=
      [⟨rrefVarP u, false⟩, ⟨rrefVarV u 0, true⟩, ⟨rrefVarL u 0, true⟩, ⟨rrefVarR u 0, true⟩] ++ trueLineLits α u
    let a1Tgt : Clause (rrefVarCount n F.length s) :=
      (List.finRange n).map (fun i : Fin n => ⟨rrefVarV u ⟨i.val + 1, by omega⟩, true⟩) ++ v0Base
    let sa1 := addRelAx2 a1C a1Tgt a1res.1
    let cutV := cutPrefix2 v0Base (fun i : Fin n => rrefVarV u ⟨i.val + 1, by omega⟩) a1res.2
      (List.finRange n) sa1.1 sa1.2
    let c9 : Clause (rrefVarCount n F.length s) := [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩, ⟨rrefVarV u 0, false⟩]
    let sa9 := addRelAx2 [⟨refVarI u 0, false⟩, ⟨refVarV u 0, false⟩] c9 cutV.1
    let l0Base : Clause (rrefVarCount n F.length s) :=
      [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩, ⟨rrefVarL u 0, true⟩, ⟨rrefVarR u 0, true⟩] ++ trueLineLits α u
    let cut9 := pushResBw sa9.1 (rrefVarV u 0) cutV.2 sa9.2 l0Base
    let c11 : Clause (rrefVarCount n F.length s) := [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩, ⟨rrefVarL u 0, false⟩]
    let sa11 := addRelAx2 [⟨refVarI u 0, false⟩, ⟨refVarL u 0, false⟩] c11 cut9.1
    let r0Base2 : Clause (rrefVarCount n F.length s) :=
      [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩, ⟨rrefVarR u 0, true⟩] ++ trueLineLits α u
    let cut11 := pushResBw sa11.1 (rrefVarL u 0) cut9.2 sa11.2 r0Base2
    let c12 : Clause (rrefVarCount n F.length s) := [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩, ⟨rrefVarR u 0, false⟩]
    let sa12 := addRelAx2 [⟨refVarI u 0, false⟩, ⟨refVarR u 0, false⟩] c12 cut11.1
    let i0Base : Clause (rrefVarCount n F.length s) := [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩] ++ trueLineLits α u
    let cut12 := pushResBw sa12.1 (rrefVarR u 0) cut11.2 sa12.2 i0Base
    finishFromI0_2 α u a0res.2 cut12.2 cut12.1

private theorem deriveTrueLine_2_spec {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s)
    (α : Fin n → Bool) (hsat : PigeonholeTreeResolution.CNF.eval F α = true)
    (u : Fin s) (prevIdx : Fin s → Nat) (d : List (RStep n F.length s))
    (hd : dagStepsValid (rrefCNF F s) [] d = true) (hw : ∀ st ∈ d, RRefW2 n F.length s st.clause)
    (hprev : ∀ v, v.val < u.val → HasStepClause d (prevIdx v) (trueLineClause α v)) :
    dagStepsValid (rrefCNF F s) [] (deriveTrueLine_2 F s hs α u prevIdx d).1 = true ∧
      (∀ st ∈ (deriveTrueLine_2 F s hs α u prevIdx d).1, RRefW2 n F.length s st.clause) ∧
      HasStepClause (deriveTrueLine_2 F s hs α u prevIdx d).1
        (deriveTrueLine_2 F s hs α u prevIdx d).2 (trueLineClause α u) ∧
      (deriveTrueLine_2 F s hs α u prevIdx d).1.length ≤
        d.length + n * (s * (3 * n + 11) + 4) + 3 * s + 3 * F.length + n + 20 ∧
      ∀ k ck, HasStepClause d k ck → HasStepClause (deriveTrueLine_2 F s hs α u prevIdx d).1 k ck := by
  by_cases hu : u.val = 0
  · have hu_eq : u = ⟨0, hs⟩ := Fin.ext hu
    have hz := deriveTrueLineZero_2_spec hs α hsat d hd hw
    dsimp only [deriveTrueLine_2]; simp only [hu, ↓reduceIte]
    refine ⟨hz.1, hz.2.1, by simpa [← hu_eq] using hz.2.2.1, by have hzl := hz.2.2.2.1; omega, hz.2.2.2.2⟩
  · dsimp only [deriveTrueLine_2]; simp only [hu, ↓reduceIte]
    have ha0 := emitAllA0_2_spec hs α hsat u (List.finRange F.length) d hd hw
    let a0res := emitAllA0_2 F s α u (List.finRange F.length) d
    have ha1 := emitAllA1_2_spec hs α u prevIdx (List.finRange n) a0res.1 ha0.1 ha0.2.1
      (fun v hv => ha0.2.2.2.2 _ _ (hprev v hv))
    let a1res := emitAllA1_2 α u prevIdx (List.finRange n) a0res.1
    let a1C : Clause (refVarCount n F.length s) := (List.finRange (n + 1)).map fun i => ⟨refVarV u i, true⟩
    let v0Base : Clause (rrefVarCount n F.length s) :=
      [⟨rrefVarP u, false⟩, ⟨rrefVarV u 0, true⟩, ⟨rrefVarL u 0, true⟩, ⟨rrefVarR u 0, true⟩] ++ trueLineLits α u
    let a1Tgt : Clause (rrefVarCount n F.length s) :=
      (List.finRange n).map (fun i : Fin n => ⟨rrefVarV u ⟨i.val + 1, by omega⟩, true⟩) ++ v0Base
    have hw_v0 : ∀ lt ∈ v0Base, rrefMentionIndex lt.var = u := fun lt hlt => by
      rcases List.mem_append.mp hlt with hl | hr
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl
        · exact rrefMentionIndex_rrefVarP u
        · exact rrefMentionIndex_rrefVarV u 0
        · exact rrefMentionIndex_rrefVarL u 0
        · exact rrefMentionIndex_rrefVarR u 0
      · exact trueLineLits_sub2 α u lt hr
    have hsa1 := addRelAx2_one_spec hs u a1res.1 a1C a1Tgt ha1.1 ha1.2.1 (a1_m hs u)
      (by simp [a1Tgt, v0Base])
      (fun lt hlt => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hlt
        refine ⟨refMentionIndex_refVarV _ _, ?_⟩
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · simp [a1Tgt, v0Base, rrefVarV, liftRefVar]
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨i', List.mem_finRange _, rfl⟩))
      (fun lt hlt => by
        rcases List.mem_append.mp hlt with hl | hr
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl; exact rrefMentionIndex_rrefVarV u _
        · exact hw_v0 lt hr)
    let sa1 := addRelAx2 a1C a1Tgt a1res.1
    have hcutV := cutPrefix2_spec (P := RRefW2 n F.length s) v0Base
      (fun i : Fin n => rrefVarV u ⟨i.val + 1, by omega⟩) a1res.2 (a1BranchClause2 α u)
      (List.finRange n) sa1.1 sa1.2 hsa1.1 hsa1.2.1
      (fun suf => rrefW2_of_one u fun lt hlt => by
        rcases List.mem_append.mp hlt with hl | hr
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl; exact rrefMentionIndex_rrefVarV u _
        · exact hw_v0 lt hr)
      hsa1.2.2.1 (fun i _ => hsa1.2.2.2.2 _ _ (ha1.2.2.1 i (List.mem_finRange i)))
      (fun _ _ => by simp [a1BranchClause2])
      (fun _ _ lt hlt => by
        simp only [a1BranchClause2, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hlt
        rcases hlt with (rfl | rfl | rfl | rfl) | hr
        · exact Or.inr (by simp [v0Base])
        · exact Or.inl rfl
        · exact Or.inr (by simp [v0Base])
        · exact Or.inr (by simp [v0Base])
        · exact Or.inr (List.mem_append_right _ hr))
    let cutV := cutPrefix2 v0Base (fun i : Fin n => rrefVarV u ⟨i.val + 1, by omega⟩) a1res.2
      (List.finRange n) sa1.1 sa1.2
    let c9 : Clause (rrefVarCount n F.length s) := [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩, ⟨rrefVarV u 0, false⟩]
    have hsa9 := addRelAx2_one_spec hs u cutV.1 [⟨refVarI u 0, false⟩, ⟨refVarV u 0, false⟩] c9
      hcutV.1 hcutV.2.1 (a9_m hs u) (by simp [c9])
      (fun lt hlt => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlt
        rcases hlt with rfl | rfl
        · exact ⟨refMentionIndex_refVarI _ _, by simp [c9, rrefVarI, liftRefVar]⟩
        · exact ⟨refMentionIndex_refVarV _ _, by simp [c9, rrefVarV, liftRefVar]⟩)
      (fun lt hlt => by
        simp only [c9, List.mem_cons, List.mem_nil_iff, or_false] at hlt
        rcases hlt with rfl | rfl | rfl
        · exact rrefMentionIndex_rrefVarP u
        · exact rrefMentionIndex_rrefVarI u 0
        · exact rrefMentionIndex_rrefVarV u 0)
    let sa9 := addRelAx2 [⟨refVarI u 0, false⟩, ⟨refVarV u 0, false⟩] c9 cutV.1
    let l0Base : Clause (rrefVarCount n F.length s) :=
      [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩, ⟨rrefVarL u 0, true⟩, ⟨rrefVarR u 0, true⟩] ++ trueLineLits α u
    have hw_l0 : RRefW2 n F.length s l0Base := rrefW2_of_one u fun lt hlt => by
      rcases List.mem_append.mp hlt with hl | hr
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl
        · exact rrefMentionIndex_rrefVarP u
        · exact rrefMentionIndex_rrefVarI u 0
        · exact rrefMentionIndex_rrefVarL u 0
        · exact rrefMentionIndex_rrefVarR u 0
      · exact trueLineLits_sub2 α u lt hr
    have hcut9 := pushResBw_gen sa9.1 (rrefVarV u 0) cutV.2 sa9.2 v0Base c9 l0Base
      hsa9.1 hsa9.2.1 (hsa9.2.2.2.2 _ _ hcutV.2.2.1) hsa9.2.2.1 (by simp [v0Base]) (by simp [c9])
      (fun lt hlt => by
        rcases List.mem_append.mp hlt with hl | hr
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (by simp [l0Base])
        · exact Or.inr (List.mem_append_right _ hr))
      (fun lt hlt => by
        simp only [c9, List.mem_cons, List.mem_nil_iff, or_false] at hlt
        rcases hlt with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (by simp [l0Base]))
      hw_l0
    let cut9 := pushResBw sa9.1 (rrefVarV u 0) cutV.2 sa9.2 l0Base
    let c11 : Clause (rrefVarCount n F.length s) := [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩, ⟨rrefVarL u 0, false⟩]
    have hsa11 := addRelAx2_one_spec hs u cut9.1 [⟨refVarI u 0, false⟩, ⟨refVarL u 0, false⟩] c11
      hcut9.1 hcut9.2.1 (a11_m hs u) (by simp [c11])
      (fun lt hlt => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlt
        rcases hlt with rfl | rfl
        · exact ⟨refMentionIndex_refVarI _ _, by simp [c11, rrefVarI, liftRefVar]⟩
        · exact ⟨refMentionIndex_refVarL _ _, by simp [c11, rrefVarL, liftRefVar]⟩)
      (fun lt hlt => by
        simp only [c11, List.mem_cons, List.mem_nil_iff, or_false] at hlt
        rcases hlt with rfl | rfl | rfl
        · exact rrefMentionIndex_rrefVarP u
        · exact rrefMentionIndex_rrefVarI u 0
        · exact rrefMentionIndex_rrefVarL u 0)
    let sa11 := addRelAx2 [⟨refVarI u 0, false⟩, ⟨refVarL u 0, false⟩] c11 cut9.1
    let r0Base2 : Clause (rrefVarCount n F.length s) :=
      [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩, ⟨rrefVarR u 0, true⟩] ++ trueLineLits α u
    have hw_r02 : RRefW2 n F.length s r0Base2 := rrefW2_of_one u fun lt hlt => by
      rcases List.mem_append.mp hlt with hl | hr
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
        rcases hl with rfl | rfl | rfl
        · exact rrefMentionIndex_rrefVarP u
        · exact rrefMentionIndex_rrefVarI u 0
        · exact rrefMentionIndex_rrefVarR u 0
      · exact trueLineLits_sub2 α u lt hr
    have hcut11 := pushResBw_gen sa11.1 (rrefVarL u 0) cut9.2 sa11.2 l0Base c11 r0Base2
      hsa11.1 hsa11.2.1 (hsa11.2.2.2.2 _ _ hcut9.2.2.1) hsa11.2.2.1 (by simp [l0Base]) (by simp [c11])
      (fun lt hlt => by
        rcases List.mem_append.mp hlt with hl | hr
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
          rcases hl with rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (by simp [r0Base2])
        · exact Or.inr (List.mem_append_right _ hr))
      (fun lt hlt => by
        simp only [c11, List.mem_cons, List.mem_nil_iff, or_false] at hlt
        rcases hlt with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (by simp [r0Base2]))
      hw_r02
    let cut11 := pushResBw sa11.1 (rrefVarL u 0) cut9.2 sa11.2 r0Base2
    let c12 : Clause (rrefVarCount n F.length s) := [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩, ⟨rrefVarR u 0, false⟩]
    have hsa12 := addRelAx2_one_spec hs u cut11.1 [⟨refVarI u 0, false⟩, ⟨refVarR u 0, false⟩] c12
      hcut11.1 hcut11.2.1 (a12_m hs u) (by simp [c12])
      (fun lt hlt => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hlt
        rcases hlt with rfl | rfl
        · exact ⟨refMentionIndex_refVarI _ _, by simp [c12, rrefVarI, liftRefVar]⟩
        · exact ⟨refMentionIndex_refVarR _ _, by simp [c12, rrefVarR, liftRefVar]⟩)
      (fun lt hlt => by
        simp only [c12, List.mem_cons, List.mem_nil_iff, or_false] at hlt
        rcases hlt with rfl | rfl | rfl
        · exact rrefMentionIndex_rrefVarP u
        · exact rrefMentionIndex_rrefVarI u 0
        · exact rrefMentionIndex_rrefVarR u 0)
    let sa12 := addRelAx2 [⟨refVarI u 0, false⟩, ⟨refVarR u 0, false⟩] c12 cut11.1
    let i0Base : Clause (rrefVarCount n F.length s) := [⟨rrefVarP u, false⟩, ⟨rrefVarI u 0, false⟩] ++ trueLineLits α u
    have hw_i0 : RRefW2 n F.length s i0Base := rrefW2_of_one u fun lt hlt => by
      rcases List.mem_append.mp hlt with hl | hr
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
        rcases hl with rfl | rfl; exact rrefMentionIndex_rrefVarP u; exact rrefMentionIndex_rrefVarI u 0
      · exact trueLineLits_sub2 α u lt hr
    have hcut12 := pushResBw_gen sa12.1 (rrefVarR u 0) cut11.2 sa12.2 r0Base2 c12 i0Base
      hsa12.1 hsa12.2.1 (hsa12.2.2.2.2 _ _ hcut11.2.2.1) hsa12.2.2.1 (by simp [r0Base2]) (by simp [c12])
      (fun lt hlt => by
        rcases List.mem_append.mp hlt with hl | hr
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hl
          rcases hl with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (by simp [i0Base])
        · exact Or.inr (List.mem_append_right _ hr))
      (fun lt hlt => by
        simp only [c12, List.mem_cons, List.mem_nil_iff, or_false] at hlt
        rcases hlt with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (by simp [i0Base]))
      hw_i0
    let cut12 := pushResBw sa12.1 (rrefVarR u 0) cut11.2 sa12.2 i0Base
    have hfin := finishFromI0_2_spec hs α u cut12.1 a0res.2 cut12.2 hcut12.1 hcut12.2.1
      (fun j => hcut12.2.2.2.2 _ _ (hsa12.2.2.2.2 _ _ (hcut11.2.2.2.2 _ _ (hsa11.2.2.2.2 _ _
        (hcut9.2.2.2.2 _ _ (hsa9.2.2.2.2 _ _ (hcutV.2.2.2.2 _ _ (hsa1.2.2.2.2 _ _
          (ha1.2.2.2.2 _ _ (ha0.2.2.1 j (List.mem_finRange j)))))))))))
      hcut12.2.2.1
    refine ⟨hfin.1, hfin.2.1, hfin.2.2.1, ?_, fun k ck hk => hfin.2.2.2.2 k ck (hcut12.2.2.2.2 k ck
      (hsa12.2.2.2.2 k ck (hcut11.2.2.2.2 k ck (hsa11.2.2.2.2 k ck (hcut9.2.2.2.2 k ck (hsa9.2.2.2.2 k ck
        (hcutV.2.2.2.2 k ck (hsa1.2.2.2.2 k ck (ha1.2.2.2.2 k ck (ha0.2.2.2.2 k ck hk))))))))))⟩
    have h1 : a0res.1.length ≤ d.length + 2 * F.length := by simpa only [List.length_finRange] using ha0.2.2.2.1
    have h2 : a1res.1.length ≤ a0res.1.length + n * (s * (3 * n + 11) + 4) := by
      simpa only [List.length_finRange] using ha1.2.2.2.1
    have h3 : cutV.1.length ≤ sa1.1.length + n := by simpa only [List.length_finRange] using hcutV.2.2.2.1
    calc (finishFromI0_2 α u a0res.2 cut12.2 cut12.1).1.length
        ≤ cut12.1.length + F.length + 3 := hfin.2.2.2.1
      _ = sa12.1.length + 1 + F.length + 3 := by rw [hcut12.2.2.2.1]
      _ = cut11.1.length + 2 + 1 + F.length + 3 := by rw [hsa12.2.2.2.1]
      _ = sa11.1.length + 1 + 2 + 1 + F.length + 3 := by rw [hcut11.2.2.2.1]
      _ = cut9.1.length + 2 + 1 + 2 + 1 + F.length + 3 := by rw [hsa11.2.2.2.1]
      _ = sa9.1.length + 1 + 2 + 1 + 2 + 1 + F.length + 3 := by rw [hcut9.2.2.2.1]
      _ = cutV.1.length + 2 + 1 + 2 + 1 + 2 + 1 + F.length + 3 := by rw [hsa9.2.2.2.1]
      _ ≤ (sa1.1.length + n) + 12 + F.length := by omega
      _ = a1res.1.length + 2 + n + 12 + F.length := by rw [hsa1.2.2.2.1]
      _ ≤ d.length + n * (s * (3 * n + 11) + 4) + 3 * s + 3 * F.length + n + 20 := by omega

private def deriveUpTo_2 {n : Nat} (F : CNF n) (s : Nat) (hs : 0 < s) (α : Fin n → Bool) :
    Nat → List (RStep n F.length s) × (Fin s → Nat)
  | 0 => ([], fun _ => 0)
  | k + 1 =>
      let prev := deriveUpTo_2 F s hs α k
      if hks : k < s then
        let u : Fin s := ⟨k, hks⟩
        let step := deriveTrueLine_2 F s hs α u prev.2 prev.1
        (step.1, fun v => if v = u then step.2 else prev.2 v)
      else prev

private theorem deriveUpTo_2_spec {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s)
    (α : Fin n → Bool) (hsat : PigeonholeTreeResolution.CNF.eval F α = true) :
    ∀ k : Nat,
      dagStepsValid (rrefCNF F s) [] (deriveUpTo_2 F s hs α k).1 = true ∧
        (∀ st ∈ (deriveUpTo_2 F s hs α k).1, RRefW2 n F.length s st.clause) ∧
        (∀ v : Fin s, v.val < k →
          HasStepClause (deriveUpTo_2 F s hs α k).1 ((deriveUpTo_2 F s hs α k).2 v) (trueLineClause α v)) ∧
        (deriveUpTo_2 F s hs α k).1.length ≤
          k * (n * (s * (3 * n + 11) + 4) + 3 * s + 3 * F.length + n + 20)
  | 0 => by
      dsimp only [deriveUpTo_2]
      exact ⟨rfl, fun _ h => False.elim (List.not_mem_nil h), fun _ hv => absurd hv (Nat.not_lt_zero _), by simp⟩
  | k + 1 => by
      dsimp only [deriveUpTo_2]
      have hPrev := deriveUpTo_2_spec hs α hsat k
      let prev := deriveUpTo_2 F s hs α k
      by_cases hks : k < s
      · simp only [hks, ↓reduceDIte]
        let u : Fin s := ⟨k, hks⟩
        have hStep := deriveTrueLine_2_spec hs α hsat u prev.2 prev.1 hPrev.1 hPrev.2.1 hPrev.2.2.1
        refine ⟨hStep.1, hStep.2.1, fun v hv => ?_, ?_⟩
        · by_cases hvu : v = u
          · subst hvu; simp only [u, ↓reduceIte]; exact hStep.2.2.1
          · have hne_u : v ≠ ⟨k, hks⟩ := hvu
            simp only [hne_u, ↓reduceIte]
            have hv_lt : v.val < k := by have hne : v.val ≠ k := fun he => hvu (Fin.ext he); omega
            exact hStep.2.2.2.2 _ _ (hPrev.2.2.1 v hv_lt)
        · have h1 := hPrev.2.2.2; have h2 := hStep.2.2.2.1
          dsimp only [prev, u] at h1 h2 ⊢; rw [Nat.add_mul, Nat.one_mul]; omega
      · simp only [hks, ↓reduceDIte]
        exact ⟨hPrev.1, hPrev.2.1, fun v hv => hPrev.2.2.1 v (by omega),
          le_trans hPrev.2.2.2 (Nat.mul_le_mul_right _ (Nat.le_succ k))⟩

private def emitA21Seq_2 {n m s : Nat} (hs : 0 < s) (α : Fin n → Bool) :
    List (Fin n) → List (RStep n m s) → List (RStep n m s) × (Fin n → Nat)
  | [], d => (d, fun _ => 0)
  | i :: is, d =>
      let lastU : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩
      let axC : Clause (refVarCount n m s) := [⟨refVarD lastU i (α i), false⟩]
      let tgtC : Clause (rrefVarCount n m s) := [⟨rrefVarP lastU, false⟩, ⟨rrefVarD lastU i (α i), false⟩]
      let step := addRelAx2 axC tgtC d
      let recR := emitA21Seq_2 hs α is step.1
      (recR.1, fun i' => if i' = i then step.2 else recR.2 i')

private theorem emitA21Seq_2_spec {n : Nat} {F : CNF n} {s : Nat} (hs : 0 < s) (α : Fin n → Bool) :
    ∀ (is : List (Fin n)) (d : List (RStep n F.length s)),
      dagStepsValid (rrefCNF F s) [] d = true → (∀ st ∈ d, RRefW2 n F.length s st.clause) →
      dagStepsValid (rrefCNF F s) [] (emitA21Seq_2 hs α is d).1 = true ∧
        (∀ st ∈ (emitA21Seq_2 hs α is d).1, RRefW2 n F.length s st.clause) ∧
        (∀ i ∈ is, HasStepClause (emitA21Seq_2 hs α is d).1 ((emitA21Seq_2 hs α is d).2 i)
          [⟨rrefVarP ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩, false⟩,
            ⟨rrefVarD ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ i (α i), false⟩]) ∧
        (emitA21Seq_2 hs α is d).1.length ≤ d.length + 2 * is.length ∧
        ∀ k ck, HasStepClause d k ck → HasStepClause (emitA21Seq_2 hs α is d).1 k ck
  | [], d, hd, hw => by
      dsimp only [emitA21Seq_2]
      exact ⟨hd, hw, fun _ h => False.elim (List.not_mem_nil h),
        by simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, le_refl], fun _ _ h => h⟩
  | i :: is, d, hd, hw => by
      dsimp only [emitA21Seq_2]
      let lastU : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩
      let axC : Clause (refVarCount n F.length s) := [⟨refVarD lastU i (α i), false⟩]
      let tgtC : Clause (rrefVarCount n F.length s) :=
        [⟨rrefVarP lastU, false⟩, ⟨rrefVarD lastU i (α i), false⟩]
      have hStep := addRelAx2_one_spec hs lastU d axC tgtC hd hw (a21_m hs i (α i)) (by simp [tgtC])
        (fun lt hlt => by
          simp only [axC, List.mem_singleton] at hlt; subst hlt
          exact ⟨refMentionIndex_refVarD _ _ _, by simp [tgtC, rrefVarD, liftRefVar]⟩)
        (fun lt hlt => by
          simp only [tgtC, List.mem_cons, List.mem_nil_iff, or_false] at hlt
          rcases hlt with rfl | rfl
          · exact rrefMentionIndex_rrefVarP lastU
          · exact rrefMentionIndex_rrefVarD lastU i (α i))
      let step := addRelAx2 axC tgtC d
      have hRec := emitA21Seq_2_spec hs α is step.1 hStep.1 hStep.2.1
      refine ⟨hRec.1, hRec.2.1, fun i' hi' => ?_, ?_,
        fun k ck hk => hRec.2.2.2.2 k ck (hStep.2.2.2.2 k ck hk)⟩
      · by_cases heq : i' = i
        · subst heq; simp only [↓reduceIte]; exact hRec.2.2.2.2 _ _ hStep.2.2.1
        · simp only [heq, ↓reduceIte]; exact hRec.2.2.1 i' (List.mem_of_ne_of_mem heq (by simpa using hi'))
      · have h1 : step.1.length = d.length + 2 := hStep.2.2.2.1
        have h2 : (emitA21Seq_2 hs α is step.1).1.length ≤ step.1.length + 2 * is.length :=
          hRec.2.2.2.1
        dsimp only [step, axC, tgtC, lastU] at h1 h2
        rw [List.length_cons]
        change (emitA21Seq_2 hs α is (addRelAx2 [⟨refVarD ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ i (α i), false⟩]
          [⟨rrefVarP ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩, false⟩,
           ⟨rrefVarD ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ i (α i), false⟩] d).1).1.length ≤
          d.length + 2 * (is.length + 1)
        omega

/-- **Width-`≤ 2` Bounded-Size `RREF(F, s)` SAT Upper Bound (`rref_sat_width2_bound`):**
Whenever `F : CNF n` is satisfied by `α`, `rrefCNF F s` admits an explicit general DAG Resolution
refutation `π` of size at most `14 * (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) * (F.length + 1) +
20 * (s + 1)` whose every step touches at most `2` reflection indices (`rrefClauseIndexWidth st.clause ≤ 2`). -/
theorem rref_sat_width2_bound {n : Nat} (F : CNF n) (α : Fin n → Bool)
    (hsat : PigeonholeTreeResolution.CNF.eval F α = true) (s : Nat) :
    ∃ π : DAGResProof (rrefCNF F s),
      π.size ≤ 14 * (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) * (F.length + 1) + 20 * (s + 1) ∧
      ∀ st ∈ π.steps, rrefClauseIndexWidth st.clause ≤ 2 := by
  by_cases hs : 0 < s
  · let lastU : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩
    have hup := deriveUpTo_2_spec hs α hsat s
    let up := deriveUpTo_2 F s hs α s
    have hLast : HasStepClause up.1 (up.2 lastU) (trueLineClause α lastU) :=
      hup.2.2.1 lastU (Nat.sub_lt hs Nat.zero_lt_one)
    have ha21s := emitA21Seq_2_spec hs α (List.finRange n) up.1 hup.1 hup.2.1
    let a21s := emitA21Seq_2 hs α (List.finRange n) up.1
    let wTgt : Clause (rrefVarCount n F.length s) :=
      (List.finRange n).map (fun i => ⟨rrefVarD lastU i (α i), true⟩) ++ [⟨rrefVarP lastU, false⟩]
    have hw_wTgt : RRefW2 n F.length s wTgt := rrefW2_of_one lastU fun lt hlt => by
      rcases List.mem_append.mp hlt with hl | hr
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl; exact rrefMentionIndex_rrefVarD lastU i (α i)
      · simp only [List.mem_singleton] at hr; subst hr; exact rrefMentionIndex_rrefVarP lastU
    have hwLast := pushWeakBw_gen a21s.1 (up.2 lastU) (trueLineClause α lastU) wTgt
      ha21s.1 ha21s.2.1 (ha21s.2.2.2.2 _ _ hLast)
      (fun lt hlt => by
        rcases List.mem_cons.mp hlt with rfl | htl
        · exact List.mem_append_right _ (by simp)
        · exact List.mem_append_left _ htl)
      hw_wTgt
    let wLast := pushWeakBw a21s.1 (up.2 lastU) wTgt
    let a21C : Fin n → Clause (rrefVarCount n F.length s) :=
      fun i => [⟨rrefVarP lastU, false⟩, ⟨rrefVarD lastU i (α i), false⟩]
    have hcutD := cutPrefix2_spec (P := RRefW2 n F.length s) [⟨rrefVarP lastU, false⟩]
      (fun i : Fin n => rrefVarD lastU i (α i)) a21s.2 a21C (List.finRange n) wLast.1 wLast.2
      hwLast.1 hwLast.2.1
      (fun suf => rrefW2_of_one lastU fun lt hlt => by
        rcases List.mem_append.mp hlt with hl | hr
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl; exact rrefMentionIndex_rrefVarD lastU i (α i)
        · simp only [List.mem_singleton] at hr; subst hr; exact rrefMentionIndex_rrefVarP lastU)
      hwLast.2.2.1 (fun i hi => hwLast.2.2.2.2 _ _ (ha21s.2.2.1 i hi))
      (fun i _ => by simp [a21C])
      (fun i _ lt hlt => by
        simp only [a21C, List.mem_cons, List.mem_nil_iff, or_false] at hlt
        rcases hlt with rfl | rfl; exact Or.inr (by simp); exact Or.inl rfl)
    let cutD := cutPrefix2 [⟨rrefVarP lastU, false⟩]
      (fun i : Fin n => rrefVarD lastU i (α i)) a21s.2 (List.finRange n) wLast.1 wLast.2
    let ax24 : Clause (rrefVarCount n F.length s) := [⟨rrefVarP lastU, true⟩]
    have hw_ax24 : RRefW2 n F.length s ax24 := rrefW2_of_one lastU fun lt hlt => by
      simp only [ax24, List.mem_singleton] at hlt; subst hlt; exact rrefMentionIndex_rrefVarP lastU
    have hsa24 := pushAxBw_gen cutD.1 ax24 hcutD.1 hcutD.2.1 (a24_m hs) hw_ax24
    let sa24 := pushAxBw cutD.1 ax24
    have hw_nil : RRefW2 n F.length s ([] : Clause (rrefVarCount n F.length s)) := by
      simp [RRefW2, rrefClauseIndexWidth]
    have hfinEmpty := pushResBw_gen sa24.1 (rrefVarP lastU) sa24.2 cutD.2 ax24 [⟨rrefVarP lastU, false⟩] []
      hsa24.1 hsa24.2.1 hsa24.2.2.1 (hsa24.2.2.2.2 _ _ hcutD.2.2.1)
      (by simp [ax24]) (by simp)
      (fun lt hlt => by simp only [ax24, List.mem_singleton] at hlt; exact Or.inl hlt)
      (fun lt hlt => by simp only [List.mem_singleton] at hlt; exact Or.inl hlt)
      hw_nil
    let finEmpty := pushResBw sa24.1 (rrefVarP lastU) sa24.2 cutD.2 []
    have hne : finEmpty.1 ≠ [] := by
      intro hnil; have hlen : finEmpty.1.length = 0 := by simp [hnil]
      have hlt := hfinEmpty.2.2.1.1; dsimp only [finEmpty] at hlen; omega
    have hlast_eq : (finEmpty.1.getLast hne).clause = [] := by
      rw [List.getLast_eq_getElem]
      have hlen_eq : finEmpty.2 = finEmpty.1.length - 1 := by simp [finEmpty, pushResBw]
      simpa [finEmpty, hlen_eq] using hfinEmpty.2.2.1.2
    refine ⟨⟨finEmpty.1, hfinEmpty.1, hne, hlast_eq⟩, ?_, hfinEmpty.2.1⟩
    dsimp only [DAGResProof.size]
    have h1 : up.1.length ≤ s * (n * (s * (3 * n + 11) + 4) + 3 * s + 3 * F.length + n + 20) :=
      hup.2.2.2
    have h2 : a21s.1.length ≤ up.1.length + 2 * n := by
      simpa only [List.length_finRange] using ha21s.2.2.2.1
    have h4 : cutD.1.length ≤ wLast.1.length + n := by
      simpa only [List.length_finRange] using hcutD.2.2.2.1
    have hfin_len : finEmpty.1.length ≤
        s * (n * (s * (3 * n + 11) + 4) + 3 * s + 3 * F.length + n + 20) + (3 * n + 3) + 2 := by
      calc finEmpty.1.length = sa24.1.length + 1 := hfinEmpty.2.2.2.1
        _ = cutD.1.length + 1 + 1 := by rw [hsa24.2.2.2.1]
        _ ≤ (wLast.1.length + n) + 2 := by omega
        _ = a21s.1.length + 1 + n + 2 := by rw [hwLast.2.2.2.1]
        _ ≤ (up.1.length + 2 * n) + 1 + n + 2 := by omega
        _ ≤ s * (n * (s * (3 * n + 11) + 4) + 3 * s + 3 * F.length + n + 20) + (3 * n + 3) + 2 := by
            omega
    have hexp1 : (s + 1) ^ 2 * (n + 1) ^ 2 = (s * s + 2 * s + 1) * (n * n + 2 * n + 1) := by
      simp only [Nat.pow_two]; ring
    have hexp2 : s * (n * (s * (3 * n + 11) + 4) + 3 * s + 3 * F.length + n + 20) =
        3 * s * s * n * n + 11 * s * s * n + 5 * s * n + 3 * s * s + 3 * s * F.length + 20 * s := by
      ring
    nlinarith [Nat.zero_le n, Nat.zero_le s, Nat.zero_le F.length]
  · have hs0 : s = 0 := Nat.eq_zero_of_not_pos hs
    subst hs0
    have hmem : ([] : Clause (rrefVarCount n F.length 0)) ∈ rrefCNF F 0 := by simp [rrefCNF]
    refine ⟨⟨[.axiomClause []], by simp [dagStepsValid, DAGResStep.isValid, hmem],
      by simp, by simp [DAGResStep.clause]⟩, by simp [DAGResProof.size], fun st hst => by
      simp only [List.mem_singleton] at hst; subst hst
      simp [DAGResStep.clause, rrefClauseIndexWidth]⟩

end Width2SatProof

end PNP.RRefWidth2Proof
