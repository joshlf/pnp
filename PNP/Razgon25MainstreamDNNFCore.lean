/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Razgon25TargetTripleCore
import PNP.ReadOnceNBPProofCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Imbalanced Decision DNNFs (`∧_{d,α}-FBDD`), Decomposition (`Theorem 4`), & Mainstream Paths

Formalizes Section 2, Appendix A, and Section 4.1 (`Definitions 7–12`, `Theorem 4`, `Lemmas 2–3`,
`Lemmas 5–6`, and `Lemma 9`) of Igor Razgon, *Decision DNNFs with imbalanced conjunction cannot
efficiently represent CNFs of bounded width* (`https://arxiv.org/abs/2505.16012`):

1. **Decision DNNFs (`DecDNNF`, `Defs 7–8`) & Deterministic `1-BP` Embedding:**
   - Bottom-up topological DAG `DecDNNF n` with `.falseSink`, `.trueSink`, `.branch`, and `.conj`.
   - Syntactic read-once and decomposability check `WellFormedDecDNNF`, exact variable-support
     invariance `evalAt_depends_only_on_varsAt`, and `vars_eq_univ_of_phiCNF` (for non-isolated `G`).
   - Exact size-preserving embedding `OneNBP.toDecDNNF` for deterministic `1-BP`s (`conjCount = 0`).
2. **Imbalance (`∧_{d,α}`), Target Paths (`Defs 9–12`), & `Theorem 4` (Appendix A):**
   - Exact threshold `threshQ n p q` (`c ≤ threshQ n p q ↔ c ^ q ≤ n ^ p` for `1 ≤ n`, `p < q`),
     `IsThreshImbalanced`, `IsAlphaImbalancedQ`, and inductive `TargetPath B u` from `B.root`.
   - Full read-once / decomposability support disjointness (`TargetPath.invariants`), variable-prefix
     extraction `TargetPath.takeVarPrefix`, and Appendix A `Theorem 4` (`theorem4_decomp`,
     `theorem4_v0_nonessential`, `theorem4_splice_node`).
3. **Non-Breaking & Mainstream Target-Triple Harness (`Lemmas 2–3, 5–6, 9`):**
   - `lemma2_unfixed_neg_witness` (extending clause-consistent `P` with unfixed `u ↦ false`),
   - `lemma3_phi_no_break` (connected unfixed `U` cannot be split by `SplitsAcross`),
   - `lemma5_mainstream_contains_unfixed` (explicitly via `Theorem 4` and `Lemma 3`),
   - `lemma6_carry_splice` (subtree/carry assignment splicing via `Theorem 4`),
   - `lemma9_mainstream_target_triple` (`T[h, k]` mainstream walk + `lemma8_target_triple_rat`).
-/

set_option autoImplicit false

namespace PNP.Razgon25MainstreamDNNFCore

open scoped BigOperators
open PNP.FiniteSearch
open PNP.PartialMatchingWidthCore
open PNP.SolutionCountingDecisionTreeCore
open PNP.ReadOnceNBPProofCore
open PNP.Razgon25TargetTripleCore

/-! ## Section 1: Bottom-Up Decision DNNFs (`DecDNNF`, `Defs 7–8`) -/

/-- Node in a bottom-up Decision DNNF (`∧_d`-FBDD) over `n` Boolean variables. -/
inductive DecDNNFNode (n : Nat) where
  | falseSink
  | trueSink
  | branch (var : Fin n) (lo hi : Nat)
  | conj (c₀ c₁ : Nat)
  deriving DecidableEq, Repr

/-- Bottom-up topological DAG representation of a Decision DNNF (`DecDNNF n`) over `n` variables. -/
structure DecDNNF (n : Nat) where
  nodes : List (DecDNNFNode n)
  root : Nat
  deriving DecidableEq, Repr

/-- Syntactic node count of a `DecDNNF n`. -/
def DecDNNF.size {n : Nat} (B : DecDNNF n) : Nat :=
  B.nodes.length

/-- Number of decomposable conjunction gates in `B`. -/
def DecDNNF.conjCount {n : Nat} (B : DecDNNF n) : Nat :=
  (B.nodes.filter fun nd => match nd with | .conj _ _ => true | _ => false).length

/-- Canonical `1`-node constant-`false` `DecDNNF n`. -/
def DecDNNF.falseConst (n : Nat) : DecDNNF n :=
  { nodes := [.falseSink], root := 0 }

/-- Canonical `1`-node constant-`true` `DecDNNF n`. -/
def DecDNNF.trueConst (n : Nat) : DecDNNF n :=
  { nodes := [.trueSink], root := 0 }

/-- Syntactic set of variables reachable in the sub-DAG rooted at `nd`, given prior node supports. -/
def decDNNFNodeVars {n : Nat} (prevVars : List (Finset (Fin n))) : DecDNNFNode n → Finset (Fin n)
  | .falseSink => ∅
  | .trueSink => ∅
  | .branch v lo hi => insert v (prevVars.getD lo ∅ ∪ prevVars.getD hi ∅)
  | .conj c₀ c₁ => prevVars.getD c₀ ∅ ∪ prevVars.getD c₁ ∅

/-- Accumulate node variable supports across a list of `DecDNNFNode`s. -/
def decDNNFVarsRun {n : Nat} :
    List (Finset (Fin n)) → List (DecDNNFNode n) → List (Finset (Fin n))
  | prev, [] => prev
  | prev, nd :: rest => decDNNFVarsRun (prev ++ [decDNNFNodeVars prev nd]) rest

/-- Syntactic variable set `Var(B_u)` of sub-DAG rooted at node index `u`. -/
def varsAt {n : Nat} (B : DecDNNF n) (u : Nat) : Finset (Fin n) :=
  (decDNNFVarsRun [] B.nodes).getD u ∅

/-- Total variable support `Var(B)` of `B : DecDNNF n`. -/
def DecDNNF.vars {n : Nat} (B : DecDNNF n) : Finset (Fin n) :=
  varsAt B B.root

/-- Single-node topological, read-once, and decomposability check given prior variable supports. -/
def decDNNFNodeValid {n : Nat} (prevVars : List (Finset (Fin n))) : DecDNNFNode n → Bool
  | .falseSink => true
  | .trueSink => true
  | .branch v lo hi =>
      decide (lo < prevVars.length) && decide (hi < prevVars.length) &&
      !(decide (v ∈ prevVars.getD lo ∅)) && !(decide (v ∈ prevVars.getD hi ∅))
  | .conj c₀ c₁ =>
      decide (c₀ < prevVars.length) && decide (c₁ < prevVars.length) &&
      decide (prevVars.getD c₀ ∅ ∩ prevVars.getD c₁ ∅ = ∅)

/-- Sequential topological, read-once, and decomposability check across `DecDNNFNode`s. -/
def decDNNFNodesValid {n : Nat} : List (Finset (Fin n)) → List (DecDNNFNode n) → Bool
  | _, [] => true
  | prev, nd :: rest =>
      decDNNFNodeValid prev nd && decDNNFNodesValid (prev ++ [decDNNFNodeVars prev nd]) rest

/-- Decidable check that `B : DecDNNF n` is topologically ordered (`B.root < B.size`), acyclic,
read-once along every path, and decomposable (`Var(B_{c₀}) ∩ Var(B_{c₁}) = ∅`) at every `conj`. -/
def WellFormedDecDNNF {n : Nat} (B : DecDNNF n) : Bool :=
  decide (B.root < B.nodes.length) && decDNNFNodesValid [] B.nodes

private theorem decDNNFVarsRun_length {n : Nat} (prev : List (Finset (Fin n)))
    (ns : List (DecDNNFNode n)) :
    (decDNNFVarsRun prev ns).length = prev.length + ns.length := by
  induction ns generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons nd ns ih =>
      simp only [decDNNFVarsRun]
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem decDNNFVarsRun_getElem?_prefix {n : Nat} (prev : List (Finset (Fin n)))
    (ns : List (DecDNNFNode n)) {i : Nat} (hi : i < prev.length) :
    let res := decDNNFVarsRun prev ns
    res[i]? = prev[i]? := by
  induction ns generalizing prev with
  | nil => rfl
  | cons nd ns ih =>
      have hi' : i < (prev ++ [decDNNFNodeVars prev nd]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [decDNNFVarsRun] at ih ⊢
      rw [ih _ hi', List.getElem?_append_left hi]

private theorem decDNNFVarsRun_append {n : Nat} (prev : List (Finset (Fin n)))
    (ns₁ ns₂ : List (DecDNNFNode n)) :
    decDNNFVarsRun prev (ns₁ ++ ns₂) = decDNNFVarsRun (decDNNFVarsRun prev ns₁) ns₂ := by
  induction ns₁ generalizing prev with
  | nil => rfl
  | cons nd ns ih => exact ih _

private theorem decDNNFVarsRun_getD_step {n : Nat} (nodes : List (DecDNNFNode n))
    {i : Nat} (hi : i < nodes.length) :
    (decDNNFVarsRun [] nodes).getD i ∅ =
      decDNNFNodeVars (decDNNFVarsRun [] (nodes.take i)) (nodes.getD i .falseSink) ∧
    (decDNNFVarsRun [] (nodes.take i)).length = i ∧
    ∀ j < i, (decDNNFVarsRun [] (nodes.take i)).getD j ∅ =
      (decDNNFVarsRun [] nodes).getD j ∅ := by
  have hsplit : nodes = nodes.take i ++ (nodes.getD i .falseSink :: nodes.drop (i + 1)) := by
    have h1 := (List.take_append_drop i nodes).symm
    have hdrop : nodes.drop i = nodes[i] :: nodes.drop (i + 1) := List.drop_eq_getElem_cons hi
    have hget : nodes.getD i .falseSink = nodes[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hget, ← hdrop]; exact h1
  have htake_len : (nodes.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hpre_len : (decDNNFVarsRun [] (nodes.take i)).length = i := by
    rw [decDNNFVarsRun_length, List.length_nil, Nat.zero_add, htake_len]
  refine ⟨?_, hpre_len, fun j hj => ?_⟩
  · conv_lhs => rw [hsplit]
    rw [decDNNFVarsRun_append, show decDNNFVarsRun (decDNNFVarsRun [] (nodes.take i))
        (nodes.getD i .falseSink :: nodes.drop (i + 1)) =
      decDNNFVarsRun (decDNNFVarsRun [] (nodes.take i) ++
        [decDNNFNodeVars (decDNNFVarsRun [] (nodes.take i)) (nodes.getD i .falseSink)])
        (nodes.drop (i + 1)) from rfl]
    rw [List.getD_eq_getElem?_getD,
      decDNNFVarsRun_getElem?_prefix _ (nodes.drop (i + 1))
        (by rw [List.length_append, List.length_singleton, hpre_len]; exact Nat.lt_succ_self i),
      List.getElem?_append_right (Nat.le_of_eq hpre_len), hpre_len, Nat.sub_self,
      List.getElem?_cons_zero]
    rfl
  · conv_rhs => rw [hsplit]
    rw [decDNNFVarsRun_append, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      decDNNFVarsRun_getElem?_prefix _ (nodes.getD i .falseSink :: nodes.drop (i + 1))
        (hpre_len.symm ▸ hj)]

/-- Unpack `WellFormedDecDNNF B = true` into root validity, topological acyclicity, read-once
conditions at every `branch`, and variable-disjointness (`Disjoint (varsAt B c₀) (varsAt B c₁)`)
at every `conj`. -/
theorem wellFormedDecDNNF_iff {n : Nat} {B : DecDNNF n} :
    WellFormedDecDNNF B = true ↔
      B.root < B.nodes.length ∧
      ∀ i : Nat, i < B.nodes.length →
        match B.nodes.getD i .falseSink with
        | .falseSink => True
        | .trueSink => True
        | .branch v lo hi => lo < i ∧ hi < i ∧ v ∉ varsAt B lo ∧ v ∉ varsAt B hi
        | .conj c₀ c₁ => c₀ < i ∧ c₁ < i ∧ Disjoint (varsAt B c₀) (varsAt B c₁) := by
  have haux : ∀ (ns suf : List (DecDNNFNode n)) (prev : List (Finset (Fin n))),
      decDNNFNodesValid prev (ns ++ suf) = true →
      decDNNFNodesValid prev ns = true ∧
      decDNNFNodesValid (decDNNFVarsRun prev ns) suf = true := by
    intro ns
    induction ns with
    | nil => intro suf prev h; exact ⟨rfl, h⟩
    | cons nd ns ih =>
        intro suf prev h
        rw [List.cons_append] at h
        simp only [decDNNFNodesValid, Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := ih suf _ h.2
        exact ⟨Bool.and_eq_true _ _ |>.mpr ⟨h.1, h1⟩, h2⟩
  dsimp only [WellFormedDecDNNF]
  rw [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hroot, hvalid⟩
    refine ⟨hroot, fun i hi => ?_⟩
    have hsplit : B.nodes = B.nodes.take i ++ (B.nodes.getD i .falseSink :: B.nodes.drop (i + 1)) := by
      have h1 := (List.take_append_drop i B.nodes).symm
      have hdrop : B.nodes.drop i = B.nodes[i] :: B.nodes.drop (i + 1) :=
        List.drop_eq_getElem_cons hi
      have hget : B.nodes.getD i .falseSink = B.nodes[i] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rw [hget, ← hdrop]; exact h1
    have hvalid' := hvalid
    rw [hsplit] at hvalid'
    have hnd_v : decDNNFNodeValid (decDNNFVarsRun [] (B.nodes.take i))
        (B.nodes.getD i .falseSink) = true :=
      (Bool.and_eq_true _ _).mp (haux (B.nodes.take i) _ [] hvalid').2 |>.1
    obtain ⟨_, hpre_len, hpre_get⟩ := decDNNFVarsRun_getD_step B.nodes hi
    rcases hnd : B.nodes.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩ | ⟨c₀, c₁⟩
    · trivial
    · trivial
    · rw [hnd] at hnd_v
      simp only [decDNNFNodeValid, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hnd_v
      rw [hpre_len] at hnd_v
      obtain ⟨⟨⟨hlo, hhi⟩, hmlo⟩, hmhi⟩ := hnd_v
      simp only [decide_eq_false_iff_not] at hmlo hmhi
      rw [hpre_get lo hlo] at hmlo
      rw [hpre_get hi_c hhi] at hmhi
      exact ⟨hlo, hhi, hmlo, hmhi⟩
    · rw [hnd] at hnd_v
      simp only [decDNNFNodeValid, Bool.and_eq_true, decide_eq_true_eq] at hnd_v
      rw [hpre_len] at hnd_v
      obtain ⟨⟨hc0, hc1⟩, hdisj⟩ := hnd_v
      rw [hpre_get c₀ hc0, hpre_get c₁ hc1] at hdisj
      exact ⟨hc0, hc1, Finset.disjoint_iff_inter_eq_empty.mpr hdisj⟩
  · rintro ⟨hroot, hall⟩
    refine ⟨hroot, ?_⟩
    have htail : ∀ (k : Nat) (hk : k ≤ B.nodes.length),
        decDNNFNodesValid (decDNNFVarsRun [] (B.nodes.take k)) (B.nodes.drop k) = true := by
      intro k
      suffices hrem : ∀ (rem : Nat) (hk : k + rem = B.nodes.length),
          decDNNFNodesValid (decDNNFVarsRun [] (B.nodes.take k)) (B.nodes.drop k) = true from
        fun hk => hrem (B.nodes.length - k) (Nat.add_sub_of_le hk)
      intro rem
      induction rem generalizing k with
      | zero =>
          intro hk
          have hk_eq : k = B.nodes.length := by omega
          rw [hk_eq, List.drop_length]; rfl
      | succ rem ih =>
          intro hk
          have hk_lt : k < B.nodes.length := by omega
          have hdrop : B.nodes.drop k = B.nodes[k] :: B.nodes.drop (k + 1) :=
            List.drop_eq_getElem_cons hk_lt
          have hget : B.nodes.getD k .falseSink = B.nodes[k] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt]
          rw [hdrop, decDNNFNodesValid, Bool.and_eq_true]
          obtain ⟨_, hpre_len, hpre_get⟩ := decDNNFVarsRun_getD_step B.nodes hk_lt
          have hstep : decDNNFNodeValid (decDNNFVarsRun [] (B.nodes.take k))
              (B.nodes.getD k .falseSink) = true := by
            have ha := hall k hk_lt
            rcases hnd : B.nodes.getD k .falseSink with _ | _ | ⟨v, lo, hi_c⟩ | ⟨c₀, c₁⟩
            · rfl
            · rfl
            · rw [hnd] at ha
              obtain ⟨hlo, hhi, hvlo, hvhi⟩ := ha
              simp only [decDNNFNodeValid, Bool.and_eq_true, decide_eq_true_eq,
                Bool.not_eq_true', hpre_len, hpre_get lo hlo, hpre_get hi_c hhi,
                decide_eq_false_iff_not]
              exact ⟨⟨⟨hlo, hhi⟩, hvlo⟩, hvhi⟩
            · rw [hnd] at ha
              obtain ⟨hc0, hc1, hdisj⟩ := ha
              simp only [decDNNFNodeValid, Bool.and_eq_true, decide_eq_true_eq,
                hpre_len, hpre_get c₀ hc0, hpre_get c₁ hc1]
              exact ⟨⟨hc0, hc1⟩, Finset.disjoint_iff_inter_eq_empty.mp hdisj⟩
          have htake_succ : decDNNFVarsRun [] (B.nodes.take k) ++
              [decDNNFNodeVars (decDNNFVarsRun [] (B.nodes.take k)) B.nodes[k]] =
              decDNNFVarsRun [] (B.nodes.take (k + 1)) := by
            have htk : ∀ {α : Type} (xs : List α) (m : Nat) (hm : m < xs.length),
                xs.take (m + 1) = xs.take m ++ [xs[m]] := by
              intro α xs; induction xs with
              | nil => intro m hm; cases hm
              | cons y ys ihy =>
                  intro m hm; cases m with
                  | zero => rfl
                  | succ m' =>
                      simp only [List.take_succ_cons, List.cons_append, List.getElem_cons_succ]
                      congr 1; exact ihy m' (Nat.lt_of_succ_lt_succ hm)
            rw [htk B.nodes k hk_lt, decDNNFVarsRun_append]; rfl
          rw [← hget]
          refine ⟨hstep, ?_⟩
          rw [hget, htake_succ]
          exact ih (k + 1) (by omega)
    simpa [decDNNFVarsRun] using htail 0 (Nat.zero_le _)

/-- Exact recursive expansion of `varsAt B i` at a valid node index `i < B.nodes.length`. -/
theorem varsAt_step {n : Nat} {B : DecDNNF n} (hwf : WellFormedDecDNNF B = true)
    {i : Nat} (hi : i < B.nodes.length) :
    varsAt B i =
      match B.nodes.getD i .falseSink with
      | .falseSink => ∅
      | .trueSink => ∅
      | .branch v lo hi_c => insert v (varsAt B lo ∪ varsAt B hi_c)
      | .conj c₀ c₁ => varsAt B c₀ ∪ varsAt B c₁ := by
  obtain ⟨hstep, _, hpre_get⟩ := decDNNFVarsRun_getD_step B.nodes hi
  have ha := (wellFormedDecDNNF_iff.mp hwf).2 i hi
  dsimp only [varsAt]
  rw [hstep]
  rcases hnd : B.nodes.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩ | ⟨c₀, c₁⟩
  · rfl
  · rfl
  · rw [hnd] at ha
    dsimp only [decDNNFNodeVars]
    rw [hpre_get lo ha.1, hpre_get hi_c ha.2.1]
  · rw [hnd] at ha
    dsimp only [decDNNFNodeVars]
    rw [hpre_get c₀ ha.1, hpre_get c₁ ha.2.1]

/-- Bottom-up single-node Boolean evaluation step for `DecDNNFNode`. -/
def DecDNNFNode.evalStep {n : Nat} (x : Assignment n) (vals : List Bool) : DecDNNFNode n → Bool
  | .falseSink => false
  | .trueSink => true
  | .branch v lo hi => if x v then vals.getD hi false else vals.getD lo false
  | .conj c₀ c₁ => vals.getD c₀ false && vals.getD c₁ false

/-- Bottom-up evaluation of a list of `DecDNNFNode`s starting from accumulator `acc`. -/
def evalDecDNNFNodes {n : Nat} (x : Assignment n) (nodes : List (DecDNNFNode n))
    (acc : List Bool) : List Bool :=
  nodes.foldl (fun vals nd => vals ++ [nd.evalStep x vals]) acc

/-- Boolean evaluation of sub-DAG rooted at node index `u` in `B : DecDNNF n`. -/
def evalAt {n : Nat} (B : DecDNNF n) (u : Nat) (x : Assignment n) : Bool :=
  (evalDecDNNFNodes x B.nodes []).getD u false

/-- Total Boolean evaluation of `B : DecDNNF n` on assignment `x`. -/
def evalDecDNNF {n : Nat} (B : DecDNNF n) (x : Assignment n) : Bool :=
  evalAt B B.root x

private theorem evalDecDNNFNodes_append {n : Nat} (x : Assignment n)
    (ns₁ ns₂ : List (DecDNNFNode n)) (acc : List Bool) :
    evalDecDNNFNodes x (ns₁ ++ ns₂) acc = evalDecDNNFNodes x ns₂ (evalDecDNNFNodes x ns₁ acc) :=
  List.foldl_append

private theorem evalDecDNNFNodes_length {n : Nat} (x : Assignment n)
    (ns : List (DecDNNFNode n)) (acc : List Bool) :
    (evalDecDNNFNodes x ns acc).length = acc.length + ns.length := by
  induction ns generalizing acc with
  | nil => exact (Nat.add_zero _).symm
  | cons nd ns ih =>
      simp only [evalDecDNNFNodes, List.foldl_cons] at ih ⊢
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem evalDecDNNFNodes_getElem?_prefix {n : Nat} (x : Assignment n)
    (ns : List (DecDNNFNode n)) (acc : List Bool) {i : Nat} (hi : i < acc.length) :
    let res := evalDecDNNFNodes x ns acc
    res[i]? = acc[i]? := by
  induction ns generalizing acc with
  | nil => rfl
  | cons nd ns ih =>
      have hi' : i < (acc ++ [nd.evalStep x acc]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [evalDecDNNFNodes, List.foldl_cons] at ih ⊢
      rw [ih _ hi', List.getElem?_append_left hi]

private theorem evalDecDNNFNodes_getD_prefix {n : Nat} (x : Assignment n)
    (ns₁ ns₂ : List (DecDNNFNode n)) {i : Nat} (hi : i < ns₁.length) :
    (evalDecDNNFNodes x (ns₁ ++ ns₂) []).getD i false =
      (evalDecDNNFNodes x ns₁ []).getD i false := by
  rw [evalDecDNNFNodes_append]
  have hlen : i < (evalDecDNNFNodes x ns₁ []).length := by
    rw [evalDecDNNFNodes_length, List.length_nil, Nat.zero_add]; exact hi
  simp only [List.getD_eq_getElem?_getD]
  rw [evalDecDNNFNodes_getElem?_prefix x ns₂ _ hlen]

/-- Exact single-step evaluation identity at index `i < B.nodes.length` of a `WellFormedDecDNNF`. -/
theorem evalAt_step {n : Nat} (x : Assignment n) {B : DecDNNF n}
    (hwf : WellFormedDecDNNF B = true) {i : Nat} (hi : i < B.nodes.length) :
    evalAt B i x =
      match B.nodes.getD i .falseSink with
      | .falseSink => false
      | .trueSink => true
      | .branch v lo hi_c => if x v then evalAt B hi_c x else evalAt B lo x
      | .conj c₀ c₁ => evalAt B c₀ x && evalAt B c₁ x := by
  have hsplit : B.nodes = B.nodes.take i ++ (B.nodes.getD i .falseSink :: B.nodes.drop (i + 1)) := by
    have h1 := (List.take_append_drop i B.nodes).symm
    have hdrop : B.nodes.drop i = B.nodes[i] :: B.nodes.drop (i + 1) := List.drop_eq_getElem_cons hi
    have hget : B.nodes.getD i .falseSink = B.nodes[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hget, ← hdrop]; exact h1
  have htake_len : (B.nodes.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  let pre := B.nodes.take i
  let nd := B.nodes.getD i .falseSink
  let suf := B.nodes.drop (i + 1)
  have hpre_i : (evalDecDNNFNodes x (pre ++ [nd]) []).getD i false =
      nd.evalStep x (evalDecDNNFNodes x pre []) := by
    rw [evalDecDNNFNodes_append]
    have h1 : evalDecDNNFNodes x [nd] (evalDecDNNFNodes x pre []) =
        evalDecDNNFNodes x pre [] ++ [nd.evalStep x (evalDecDNNFNodes x pre [])] := rfl
    rw [h1]
    have hlen : (evalDecDNNFNodes x pre []).length = i := by
      rw [evalDecDNNFNodes_length, List.length_nil, Nat.zero_add, htake_len]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hlen),
      hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have hall_i : evalAt B i x = (evalDecDNNFNodes x (pre ++ [nd]) []).getD i false := by
    dsimp only [evalAt]; conv_lhs => rw [hsplit]
    have hassoc : pre ++ (nd :: suf) = (pre ++ [nd]) ++ suf := by simp
    rw [hassoc]
    exact evalDecDNNFNodes_getD_prefix x (pre ++ [nd]) suf
      (by rw [List.length_append, htake_len, List.length_singleton]; exact Nat.lt_succ_self i)
  rw [hall_i, hpre_i]
  dsimp only [nd, evalAt]
  have ha := (wellFormedDecDNNF_iff.mp hwf).2 i hi
  rcases hnd : B.nodes.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩ | ⟨c₀, c₁⟩
  · rfl
  · rfl
  · rw [hnd] at ha
    dsimp only [DecDNNFNode.evalStep]
    have hlo_eq : (evalDecDNNFNodes x B.nodes []).getD lo false =
        (evalDecDNNFNodes x pre []).getD lo false := by
      conv_lhs => rw [hsplit]
      exact evalDecDNNFNodes_getD_prefix x pre (nd :: suf) (htake_len.symm ▸ ha.1)
    have hhi_eq : (evalDecDNNFNodes x B.nodes []).getD hi_c false =
        (evalDecDNNFNodes x pre []).getD hi_c false := by
      conv_lhs => rw [hsplit]
      exact evalDecDNNFNodes_getD_prefix x pre (nd :: suf) (htake_len.symm ▸ ha.2.1)
    rw [hlo_eq, hhi_eq]
  · rw [hnd] at ha
    dsimp only [DecDNNFNode.evalStep]
    have hc0_eq : (evalDecDNNFNodes x B.nodes []).getD c₀ false =
        (evalDecDNNFNodes x pre []).getD c₀ false := by
      conv_lhs => rw [hsplit]
      exact evalDecDNNFNodes_getD_prefix x pre (nd :: suf) (htake_len.symm ▸ ha.1)
    have hc1_eq : (evalDecDNNFNodes x B.nodes []).getD c₁ false =
        (evalDecDNNFNodes x pre []).getD c₁ false := by
      conv_lhs => rw [hsplit]
      exact evalDecDNNFNodes_getD_prefix x pre (nd :: suf) (htake_len.symm ▸ ha.2.1)
    rw [hc0_eq, hc1_eq]

/-- Semantic support invariance (`evalAt_depends_only_on_varsAt`): for any valid node `u` of a
`WellFormedDecDNNF B`, `evalAt B u x` depends only on `x` restricted to `varsAt B u`. -/
theorem evalAt_depends_only_on_varsAt {n : Nat} {B : DecDNNF n}
    (hwf : WellFormedDecDNNF B = true) :
    ∀ u : Nat, u < B.nodes.length →
      ∀ x y : Assignment n, (∀ v ∈ varsAt B u, x v = y v) → evalAt B u x = evalAt B u y := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
      intro hu x y hagree
      have hv_step := varsAt_step hwf hu
      have hev_x := evalAt_step x hwf hu
      have hev_y := evalAt_step y hwf hu
      have ha := (wellFormedDecDNNF_iff.mp hwf).2 u hu
      rcases hnd : B.nodes.getD u .falseSink with _ | _ | ⟨v, lo, hi_c⟩ | ⟨c₀, c₁⟩
      · rw [hev_x, hev_y, hnd]
      · rw [hev_x, hev_y, hnd]
      · rw [hnd] at ha hv_step hev_x hev_y
        dsimp only at hev_x hev_y
        have hv_eq : x v = y v := hagree v (by rw [hv_step]; exact Finset.mem_insert_self _ _)
        have hlo_eq : evalAt B lo x = evalAt B lo y :=
          ih lo ha.1 (lt_trans ha.1 hu) x y fun z hz =>
            hagree z (by rw [hv_step]; exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hz))
        have hhi_eq : evalAt B hi_c x = evalAt B hi_c y :=
          ih hi_c ha.2.1 (lt_trans ha.2.1 hu) x y fun z hz =>
            hagree z (by rw [hv_step]; exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hz))
        rw [hev_x, hev_y, hv_eq, hlo_eq, hhi_eq]
      · rw [hnd] at ha hv_step hev_x hev_y
        dsimp only at hev_x hev_y
        have hc0_eq : evalAt B c₀ x = evalAt B c₀ y :=
          ih c₀ ha.1 (lt_trans ha.1 hu) x y fun z hz =>
            hagree z (by rw [hv_step]; exact Finset.mem_union_left _ hz)
        have hc1_eq : evalAt B c₁ x = evalAt B c₁ y :=
          ih c₁ ha.2.1 (lt_trans ha.2.1 hu) x y fun z hz =>
            hagree z (by rw [hv_step]; exact Finset.mem_union_right _ hz)
        rw [hev_x, hev_y, hc0_eq, hc1_eq]

/-- Any variable essential for a well-formed `DecDNNF B` must belong to `B.vars`. -/
theorem mem_vars_of_essential {n : Nat} {B : DecDNNF n} (hwf : WellFormedDecDNNF B = true)
    {v : Fin n} {x : Assignment n}
    (hdiff : evalDecDNNF B x ≠ evalDecDNNF B (fun u => if u = v then !(x v) else x u)) :
    v ∈ B.vars := by
  by_contra hnv
  have hroot := (wellFormedDecDNNF_iff.mp hwf).1
  apply hdiff
  refine evalAt_depends_only_on_varsAt hwf B.root hroot x _ fun u hu => ?_
  have hne : u ≠ v := fun h => hnv (h ▸ hu)
  simp [hne]

/-- If `G` has no isolated vertices (`∀ v, 0 < G.deg v`) and `B` represents `phiCNF G`, then
every vertex variable appears in `B.vars`, so `B.vars = Finset.univ` and `B.vars.card = G.numV`. -/
theorem vars_eq_univ_of_phiCNF {G : SGraph} (hno_iso : ∀ v : Fin G.numV, 0 < G.deg v)
    {B : DecDNNF G.numV} (hwf : WellFormedDecDNNF B = true)
    (hrep : ∀ x : Assignment G.numV, evalDecDNNF B x = (phiCNF G).eval x) :
    B.vars = Finset.univ ∧ B.vars.card = G.numV := by
  have huniv : B.vars = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro v
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (hno_iso v)
    rw [G.mem_neighbors] at hw
    have hvw : v ≠ w := fun h => by subst h; rw [G.loopless] at hw; cases hw
    let x : Assignment G.numV := fun u => decide (u ≠ w)
    have hsat : (phiCNF G).eval x = true := by
      rw [phiCNF_eval_eq_true_iff]
      intro a b hab
      by_cases haw : a = w
      · have hbw : b ≠ w := fun hb => by rw [haw, hb, G.loopless] at hab; cases hab
        exact Or.inr (decide_eq_true hbw)
      · exact Or.inl (decide_eq_true haw)
    have hunsat : (phiCNF G).eval (fun u => if u = v then !(x v) else x u) = false := by
      by_contra hbad
      have ht := Bool.eq_true_of_not_eq_false hbad
      rw [phiCNF_eval_eq_true_iff] at ht
      have hvw_true := ht v w hw
      have hxv : x v = true := decide_eq_true hvw
      have hxw : x w = false := by simp [x]
      have hne : w ≠ v := hvw.symm
      rcases hvw_true with h1 | h2
      · simp [hxv] at h1
      · simp [hne, hxw] at h2
    apply mem_vars_of_essential hwf (x := x)
    rw [hrep x, hrep _, hsat, hunsat]
    decide
  exact ⟨huniv, by rw [huniv, Finset.card_univ, Fintype.card_fin]⟩

/-! ## Section 2: Embedding Deterministic `1-BP` (`OneNBP.isDet = true`) into `DecDNNF` -/

/-- Translate a deterministic `OneNBPNode n` into a `DecDNNFNode n` (with no conjunctions). -/
def OneNBPNode.toDecDNNFNode {n : Nat} : OneNBPNode n → DecDNNFNode n
  | .falseSink => .falseSink
  | .trueSink => .trueSink
  | .branch v lo hi => .branch v lo hi
  | .orNode _ _ => .falseSink

/-- Embed a deterministic `OneNBP n` into `DecDNNF n` node-for-node (`conjCount = 0`). -/
def OneNBP.toDecDNNF {n : Nat} (N : OneNBP n) : DecDNNF n :=
  { nodes := N.nodes.map OneNBPNode.toDecDNNFNode, root := N.root }

private theorem oneNBP_toDecDNNF_vars_eq {n : Nat} (ns : List (OneNBPNode n))
    (prevV : List (List (Fin n))) (prevD : List (Finset (Fin n)))
    (hlen : prevD.length = prevV.length)
    (hrel : ∀ j < prevV.length, prevD.getD j ∅ = (prevV.getD j []).toFinset)
    (hdet : ns.all OneNBPNode.isDet = true) :
    (decDNNFVarsRun prevD (ns.map OneNBPNode.toDecDNNFNode)).length =
      (oneNBPQueriedRun prevV ns).length ∧
    ∀ j < (oneNBPQueriedRun prevV ns).length,
      (decDNNFVarsRun prevD (ns.map OneNBPNode.toDecDNNFNode)).getD j ∅ =
        ((oneNBPQueriedRun prevV ns).getD j []).toFinset := by
  induction ns generalizing prevV prevD with
  | nil =>
      exact ⟨hlen, hrel⟩
  | cons nd ns ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hdet
      obtain ⟨hnd_det, hns_det⟩ := hdet
      have hnd_step_var : decDNNFNodeVars prevD (OneNBPNode.toDecDNNFNode nd) =
          (oneNBPNodeVars prevV nd).toFinset := by
        cases nd with
        | falseSink => rfl
        | trueSink => rfl
        | branch v lo hi =>
            dsimp only [OneNBPNode.toDecDNNFNode, decDNNFNodeVars, oneNBPNodeVars]
            have hlo : prevD.getD lo ∅ = (prevV.getD lo []).toFinset := by
              by_cases h : lo < prevV.length
              · exact hrel lo h
              · have h1 : prevD.getD lo ∅ = ∅ := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : prevD.length ≤ lo)]
                have h2 : prevV.getD lo [] = [] := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : prevV.length ≤ lo)]
                rw [h1, h2]; rfl
            have hhi : prevD.getD hi ∅ = (prevV.getD hi []).toFinset := by
              by_cases h : hi < prevV.length
              · exact hrel hi h
              · have h1 : prevD.getD hi ∅ = ∅ := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : prevD.length ≤ hi)]
                have h2 : prevV.getD hi [] = [] := by
                  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : prevV.length ≤ hi)]
                rw [h1, h2]; rfl
            rw [hlo, hhi, List.toFinset_cons, List.toFinset_append]
        | orNode _ _ => cases hnd_det
      have hlen' : (prevD ++ [decDNNFNodeVars prevD (OneNBPNode.toDecDNNFNode nd)]).length =
          (prevV ++ [oneNBPNodeVars prevV nd]).length := by
        simp [List.length_append, hlen]
      have hrel' : ∀ j < (prevV ++ [oneNBPNodeVars prevV nd]).length,
          (prevD ++ [decDNNFNodeVars prevD (OneNBPNode.toDecDNNFNode nd)]).getD j ∅ =
            ((prevV ++ [oneNBPNodeVars prevV nd]).getD j []).toFinset := by
        intro j hj
        rw [List.length_append, List.length_singleton] at hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen.symm ▸ hlt),
            List.getElem?_append_left hlt]
          exact hrel j hlt
        · simp only [List.getD_eq_getElem?_getD,
            List.getElem?_append_right (Nat.le_of_eq hlen),
            List.getElem?_append_right (le_refl _), hlen, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
          exact hnd_step_var
      exact ih _ _ hlen' hrel' hns_det

private theorem oneNBP_toDecDNNF_eval_nodes {n : Nat} (x : Assignment n)
    (ns : List (OneNBPNode n)) (acc : List Bool) (hdet : ns.all OneNBPNode.isDet = true) :
    evalDecDNNFNodes x (ns.map OneNBPNode.toDecDNNFNode) acc = evalOneNBPNodes x ns acc := by
  induction ns generalizing acc with
  | nil => rfl
  | cons nd ns ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hdet
      have hstep : (OneNBPNode.toDecDNNFNode nd).evalStep x acc = nd.evalStep x acc := by
        cases nd with
        | falseSink => rfl
        | trueSink => rfl
        | branch _ _ _ => rfl
        | orNode _ _ => cases hdet.1
      simp only [List.map_cons, evalDecDNNFNodes, evalOneNBPNodes, List.foldl_cons]
      rw [hstep]
      exact ih (acc ++ [nd.evalStep x acc]) hdet.2

/-- Exact semantics-, size-, and well-formedness-preserving embedding of any deterministic `1-BP`
(`WellFormedOneNBP N = true`, `N.isDet = true`) into `DecDNNF n` with `conjCount = 0`. -/
theorem oneNBP_toDecDNNF_spec {n : Nat} {N : OneNBP n}
    (hwf : WellFormedOneNBP N = true) (hdet : N.isDet = true) :
    WellFormedDecDNNF (OneNBP.toDecDNNF N) = true ∧
    (OneNBP.toDecDNNF N).size = N.size ∧
    (OneNBP.toDecDNNF N).conjCount = 0 ∧
    (∀ x : Assignment n, evalDecDNNF (OneNBP.toDecDNNF N) x = evalOneNBP N x) := by
  have hwf1 := wellFormedOneNBP_iff.mp hwf
  dsimp only [OneNBP.isDet] at hdet
  have h1 := oneNBP_toDecDNNF_vars_eq N.nodes [] [] rfl (fun _ h => by cases h) hdet
  refine ⟨?_, List.length_map _, ?_, fun x => ?_⟩
  · rw [wellFormedDecDNNF_iff]
    refine ⟨by simpa [OneNBP.toDecDNNF] using hwf1.1, fun i hi => ?_⟩
    simp only [OneNBP.toDecDNNF, List.length_map] at hi
    have hi_wf := hwf1.2 i hi
    have hget : (OneNBP.toDecDNNF N).nodes.getD i .falseSink =
        OneNBPNode.toDecDNNFNode (N.nodes.getD i .falseSink) := by
      simp only [OneNBP.toDecDNNF, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    rw [hget]
    rcases hnd : N.nodes.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩ | ⟨iL, iR⟩
    · trivial
    · trivial
    · rw [hnd] at hi_wf
      obtain ⟨hlo, hhi, hvlo, hvhi⟩ := hi_wf
      dsimp only [OneNBPNode.toDecDNNFNode]
      change lo < i ∧ hi_c < i ∧
        v ∉ (decDNNFVarsRun [] (N.nodes.map OneNBPNode.toDecDNNFNode)).getD lo ∅ ∧
        v ∉ (decDNNFVarsRun [] (N.nodes.map OneNBPNode.toDecDNNFNode)).getD hi_c ∅
      have hlen_q : (oneNBPQueriedRun [] N.nodes).length = N.nodes.length := by
        rw [← h1.1, decDNNFVarsRun_length, List.length_nil, Nat.zero_add, List.length_map]
      rw [h1.2 lo (by rw [hlen_q]; exact lt_trans hlo hi),
        h1.2 hi_c (by rw [hlen_q]; exact lt_trans hhi hi),
        List.mem_toFinset, List.mem_toFinset]
      exact ⟨hlo, hhi, hvlo, hvhi⟩
    · have hmem : N.nodes.getD i .falseSink ∈ N.nodes := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      have hnd_det := (List.all_eq_true.mp hdet) _ hmem
      rw [hnd] at hnd_det; cases hnd_det
  · dsimp only [DecDNNF.conjCount, OneNBP.toDecDNNF]
    rw [List.filter_map, List.length_map, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro nd hnd
    have hnd_det := (List.all_eq_true.mp hdet) nd hnd
    cases nd with
    | falseSink => intro h; cases h
    | trueSink => intro h; cases h
    | branch _ _ _ => intro h; cases h
    | orNode _ _ => cases hnd_det
  · dsimp only [evalDecDNNF, evalAt, evalOneNBP, OneNBP.toDecDNNF]
    rw [oneNBP_toDecDNNF_eval_nodes x N.nodes [] hdet]

/-! ## Section 3: Imbalanced Gates (`∧_{d,α}`), Target Paths (`Defs 9–12`), & `Theorem 4` -/

/-- Threshold imbalance: every `.conj c₀ c₁` in `B` has at least one child of variable support
size `≤ thresh`. -/
def DecDNNF.IsThreshImbalanced {n : Nat} (B : DecDNNF n) (thresh : Nat) : Prop :=
  ∀ i : Nat, i < B.nodes.length →
    match B.nodes.getD i .falseSink with
    | .conj c₀ c₁ => (varsAt B c₀).card ≤ thresh ∨ (varsAt B c₁).card ≤ thresh
    | _ => True

/-- Exact rational `α = p / q`-imbalance (`∧_{d,α}`): every `.conj c₀ c₁` in `B` satisfies
`|Var(B_{c₀})|^q ≤ |Var(B)|^p` or `|Var(B_{c₁})|^q ≤ |Var(B)|^p`. -/
def DecDNNF.IsAlphaImbalancedQ {n : Nat} (B : DecDNNF n) (p q : Nat) : Prop :=
  ∀ i : Nat, i < B.nodes.length →
    match B.nodes.getD i .falseSink with
    | .conj c₀ c₁ =>
        (varsAt B c₀).card ^ q ≤ B.vars.card ^ p ∨
        (varsAt B c₁).card ^ q ≤ B.vars.card ^ p
    | _ => True

/-- Exact integer floor `⌊n^{p/q}⌋` (`m` such that `m^q ≤ n^p < (m+1)^q`), defined constructively
via `Nat.find` whenever `1 ≤ n` and `p < q`. -/
def threshQ (n p q : Nat) : Nat :=
  if h : 1 ≤ n ∧ p < q then
    Nat.find (⟨n + 1, lt_of_le_of_lt (Nat.pow_le_pow_right h.1 (Nat.le_of_lt h.2))
      (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega))⟩ : ∃ m : Nat, n ^ p < m ^ q) - 1
  else 0

/-- Exact characterization of `threshQ n p q`: `c ≤ threshQ n p q ↔ c ^ q ≤ n ^ p`. -/
theorem le_threshQ_iff_pow_le {n p q c : Nat} (hn : 1 ≤ n) (hpq : p < q) :
    c ≤ threshQ n p q ↔ c ^ q ≤ n ^ p := by
  classical
  have hex : ∃ m : Nat, n ^ p < m ^ q :=
    ⟨n + 1, lt_of_le_of_lt (Nat.pow_le_pow_right hn (Nat.le_of_lt hpq))
      (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega))⟩
  have hdef : threshQ n p q = Nat.find hex - 1 := by simp [threshQ, hn, hpq]
  rw [hdef]
  have hm0_spec : n ^ p < (Nat.find hex) ^ q := Nat.find_spec hex
  have hm0_pos : 0 < Nat.find hex := by
    by_contra h0
    have he0 : Nat.find hex = 0 := by omega
    rw [he0, Nat.zero_pow (by omega)] at hm0_spec
    have := Nat.one_le_pow p n hn
    omega
  constructor
  · intro hc
    have hlt : c < Nat.find hex := by omega
    have hnot := Nat.find_min hex hlt
    omega
  · intro hle
    by_contra hlt
    have hm_le : Nat.find hex ≤ c := by omega
    have hpow := Nat.pow_le_pow_left hm_le q
    omega

/-- For `2 ≤ n` and `0 < p < q`, `1 ≤ threshQ n p q`. -/
theorem one_le_threshQ {n p q : Nat} (hn : 2 ≤ n) (_hp : 0 < p) (hpq : p < q) :
    1 ≤ threshQ n p q := by
  rw [le_threshQ_iff_pow_le (by omega) hpq, Nat.one_pow]
  exact Nat.one_le_pow _ _ (by omega)

/-- Exact equivalence between `IsAlphaImbalancedQ B p q` and `B.IsThreshImbalanced (threshQ B.vars.card p q)`
whenever `1 ≤ B.vars.card` and `p < q`. -/
theorem isAlphaImbalancedQ_iff_thresh {n : Nat} {B : DecDNNF n} {p q : Nat}
    (hn : 1 ≤ B.vars.card) (hpq : p < q) :
    B.IsAlphaImbalancedQ p q ↔ B.IsThreshImbalanced (threshQ B.vars.card p q) := by
  refine ⟨fun himb i hi => ?_, fun hth i hi => ?_⟩
  · have h1 := himb i hi
    cases hnd : B.nodes.getD i .falseSink with
    | falseSink => trivial
    | trueSink => trivial
    | branch _ _ _ => trivial
    | conj c₀ c₁ =>
        rw [hnd] at h1
        exact h1.imp (le_threshQ_iff_pow_le hn hpq).mpr (le_threshQ_iff_pow_le hn hpq).mpr
  · have h1 := hth i hi
    cases hnd : B.nodes.getD i .falseSink with
    | falseSink => trivial
    | trueSink => trivial
    | branch _ _ _ => trivial
    | conj c₀ c₁ =>
        rw [hnd] at h1
        exact h1.imp (le_threshQ_iff_pow_le hn hpq).mp (le_threshQ_iff_pow_le hn hpq).mp

/-- Inductive path `P` starting from `B.root` and ending at node `u` (`Defs 9–10`). -/
inductive TargetPath {n : Nat} (B : DecDNNF n) : Nat → Type where
  | start : TargetPath B B.root
  | branchLo {u : Nat} (P : TargetPath B u) (hu : u < B.nodes.length)
      (v : Fin n) (lo hi : Nat) (hnd : B.nodes.getD u .falseSink = .branch v lo hi) :
      TargetPath B lo
  | branchHi {u : Nat} (P : TargetPath B u) (hu : u < B.nodes.length)
      (v : Fin n) (lo hi : Nat) (hnd : B.nodes.getD u .falseSink = .branch v lo hi) :
      TargetPath B hi
  | conjL {u : Nat} (P : TargetPath B u) (hu : u < B.nodes.length)
      (c₀ c₁ : Nat) (hnd : B.nodes.getD u .falseSink = .conj c₀ c₁) :
      TargetPath B c₀
  | conjR {u : Nat} (P : TargetPath B u) (hu : u < B.nodes.length)
      (c₀ c₁ : Nat) (hnd : B.nodes.getD u .falseSink = .conj c₀ c₁) :
      TargetPath B c₁

/-- Ordered sequence `π(P)` of variables labelling branching nodes along `P` (`Def 9`). -/
def TargetPath.varList {n : Nat} {B : DecDNNF n} : {u : Nat} → TargetPath B u → List (Fin n)
  | _, .start => []
  | _, .branchLo P _ v _ _ _ => P.varList ++ [v]
  | _, .branchHi P _ v _ _ _ => P.varList ++ [v]
  | _, .conjL P _ _ _ _ => P.varList
  | _, .conjR P _ _ _ _ => P.varList

/-- Set `Var(P)` of variables assigned along `P`. -/
def TargetPath.varSet {n : Nat} {B : DecDNNF n} {u : Nat} (P : TargetPath B u) : Finset (Fin n) :=
  P.varList.toFinset

/-- Partial assignment `a(P)` determined by branch edge labels along `P`. -/
def TargetPath.pa {n : Nat} {B : DecDNNF n} : {u : Nat} → TargetPath B u → PartialAssign n
  | _, .start => emptyPA n
  | _, .branchLo P _ v _ _ _ => setPA P.pa v false
  | _, .branchHi P _ v _ _ _ => setPA P.pa v true
  | _, .conjL P _ _ _ _ => P.pa
  | _, .conjR P _ _ _ _ => P.pa

/-- List `Alt(P)` of alternative children at conjunction junctions along `P` (`Def 10`). -/
def TargetPath.altList {n : Nat} {B : DecDNNF n} : {u : Nat} → TargetPath B u → List Nat
  | _, .start => []
  | _, .branchLo P _ _ _ _ _ => P.altList
  | _, .branchHi P _ _ _ _ _ => P.altList
  | _, .conjL P _ _ c₁ _ => c₁ :: P.altList
  | _, .conjR P _ c₀ _ _ => c₀ :: P.altList

/-- Union of variable supports across all alternatives in `Alt(P)`. -/
def TargetPath.altVars {n : Nat} {B : DecDNNF n} {u : Nat} (P : TargetPath B u) : Finset (Fin n) :=
  P.altList.toFinset.biUnion (varsAt B)

/-- Mainstream predicate (`Def 12`): every alternative in `Alt(P)` has support size `≤ thresh`. -/
def TargetPath.IsMainstream {n : Nat} {B : DecDNNF n} (thresh : Nat) {u : Nat}
    (P : TargetPath B u) : Prop :=
  ∀ w ∈ P.altList, (varsAt B w).card ≤ thresh

/-- Core syntactic invariants of `TargetPath B u` in a `WellFormedDecDNNF B`:
read-onceness (`P.varList.Nodup`, `Disjoint P.varSet (varsAt B u)`), junction-alternative
validity and pairwise variable disjointness, and exact agreement between `P.pa` domain and
`P.varSet`. -/
theorem TargetPath.invariants {n : Nat} {B : DecDNNF n} (hwf : WellFormedDecDNNF B = true) :
    ∀ {u : Nat} (P : TargetPath B u),
      u < B.nodes.length ∧
      P.varSet ∪ varsAt B u ∪ P.altVars ⊆ B.vars ∧
      Disjoint P.varSet (varsAt B u) ∧
      (∀ w ∈ P.altList,
        w < B.nodes.length ∧ Disjoint (varsAt B w) (varsAt B u) ∧ Disjoint (varsAt B w) P.varSet) ∧
      P.altList.Pairwise (fun w₁ w₂ => Disjoint (varsAt B w₁) (varsAt B w₂)) ∧
      P.varList.Nodup ∧
      (∀ v : Fin n, P.pa v = none ↔ v ∉ P.varSet) := by
  have hwf_u := wellFormedDecDNNF_iff.mp hwf
  intro u P
  induction P with
  | start =>
      refine ⟨hwf_u.1, ?_, Finset.disjoint_empty_left _, (fun _ h => by cases h), List.Pairwise.nil,
        List.nodup_nil, fun v => by simp [TargetPath.pa, emptyPA, TargetPath.varSet, TargetPath.varList]⟩
      intro v hv
      simp only [TargetPath.varSet, TargetPath.varList, List.toFinset_nil, TargetPath.altVars,
        TargetPath.altList, Finset.biUnion_empty, Finset.empty_union, Finset.union_empty] at hv
      exact hv
  | branchLo P hu v lo hi hnd ih =>
      obtain ⟨_, ih_sub, ih_disj_u, ih_alt, ih_pw, ih_nod, ih_pa⟩ := ih
      have ha := hwf_u.2 _ hu
      rw [hnd] at ha
      obtain ⟨hlo, _, hvlo, _⟩ := ha
      have hv_step := varsAt_step hwf hu
      rw [hnd] at hv_step
      dsimp only at hv_step
      have hlo_sub_u : varsAt B lo ⊆ insert v (varsAt B lo ∪ varsAt B hi) := fun _ h =>
        Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
      have hv_in_u : v ∈ insert v (varsAt B lo ∪ varsAt B hi) := Finset.mem_insert_self _ _
      rw [← hv_step] at hlo_sub_u hv_in_u
      have hv_nin_var : v ∉ P.varSet := fun hm => Finset.disjoint_left.mp ih_disj_u hm hv_in_u
      have hvar_eq : (P.branchLo hu v lo hi hnd).varSet = insert v P.varSet := by
        dsimp only [TargetPath.varSet, TargetPath.varList]
        simp [List.toFinset_append, Finset.union_comm]
      have hdisj_lo : Disjoint (insert v P.varSet) (varsAt B lo) := by
        rw [Finset.disjoint_insert_left]
        exact ⟨hvlo, Finset.disjoint_of_subset_right hlo_sub_u ih_disj_u⟩
      refine ⟨lt_trans hlo hu, ?_, hvar_eq ▸ hdisj_lo, fun w hw => ?_, ih_pw, ?_, fun z => ?_⟩
      · intro z hz
        simp only [Finset.mem_union, TargetPath.altVars, TargetPath.altList] at hz ⊢
        rw [hvar_eq] at hz
        rcases hz with (hz1 | hz2) | hz3
        · rcases Finset.mem_insert.mp hz1 with rfl | hz1'
          · exact ih_sub (Finset.mem_union_left _ (Finset.mem_union_right _ hv_in_u))
          · exact ih_sub (Finset.mem_union_left _ (Finset.mem_union_left _ hz1'))
        · exact ih_sub (Finset.mem_union_left _ (Finset.mem_union_right _ (hlo_sub_u hz2)))
        · exact ih_sub (Finset.mem_union_right _ hz3)
      · obtain ⟨hw_lt, hw_u, hw_var⟩ := ih_alt w hw
        refine ⟨hw_lt, Finset.disjoint_of_subset_right hlo_sub_u hw_u, ?_⟩
        rw [hvar_eq, Finset.disjoint_insert_right]
        exact ⟨fun hm => Finset.disjoint_left.mp hw_u hm hv_in_u, hw_var⟩
      · dsimp only [TargetPath.varList]
        exact List.nodup_append.mpr ⟨ih_nod, List.nodup_singleton _, fun x hx y hy hxy =>
          hv_nin_var ((List.mem_singleton.mp hy) ▸ hxy ▸ List.mem_toFinset.mpr hx)⟩
      · dsimp only [TargetPath.pa, setPA]
        rw [hvar_eq, Finset.mem_insert, not_or]
        by_cases hzv : z = v
        · simp [hzv]
        · simp [hzv, ih_pa z]
  | branchHi P hu v lo hi hnd ih =>
      obtain ⟨_, ih_sub, ih_disj_u, ih_alt, ih_pw, ih_nod, ih_pa⟩ := ih
      have ha := hwf_u.2 _ hu
      rw [hnd] at ha
      obtain ⟨_, hhi, _, hvhi⟩ := ha
      have hv_step := varsAt_step hwf hu
      rw [hnd] at hv_step
      dsimp only at hv_step
      have hhi_sub_u : varsAt B hi ⊆ insert v (varsAt B lo ∪ varsAt B hi) := fun _ h =>
        Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
      have hv_in_u : v ∈ insert v (varsAt B lo ∪ varsAt B hi) := Finset.mem_insert_self _ _
      rw [← hv_step] at hhi_sub_u hv_in_u
      have hv_nin_var : v ∉ P.varSet := fun hm => Finset.disjoint_left.mp ih_disj_u hm hv_in_u
      have hvar_eq : (P.branchHi hu v lo hi hnd).varSet = insert v P.varSet := by
        dsimp only [TargetPath.varSet, TargetPath.varList]
        simp [List.toFinset_append, Finset.union_comm]
      have hdisj_hi : Disjoint (insert v P.varSet) (varsAt B hi) := by
        rw [Finset.disjoint_insert_left]
        exact ⟨hvhi, Finset.disjoint_of_subset_right hhi_sub_u ih_disj_u⟩
      refine ⟨lt_trans hhi hu, ?_, hvar_eq ▸ hdisj_hi, fun w hw => ?_, ih_pw, ?_, fun z => ?_⟩
      · intro z hz
        simp only [Finset.mem_union, TargetPath.altVars, TargetPath.altList] at hz ⊢
        rw [hvar_eq] at hz
        rcases hz with (hz1 | hz2) | hz3
        · rcases Finset.mem_insert.mp hz1 with rfl | hz1'
          · exact ih_sub (Finset.mem_union_left _ (Finset.mem_union_right _ hv_in_u))
          · exact ih_sub (Finset.mem_union_left _ (Finset.mem_union_left _ hz1'))
        · exact ih_sub (Finset.mem_union_left _ (Finset.mem_union_right _ (hhi_sub_u hz2)))
        · exact ih_sub (Finset.mem_union_right _ hz3)
      · obtain ⟨hw_lt, hw_u, hw_var⟩ := ih_alt w hw
        refine ⟨hw_lt, Finset.disjoint_of_subset_right hhi_sub_u hw_u, ?_⟩
        rw [hvar_eq, Finset.disjoint_insert_right]
        exact ⟨fun hm => Finset.disjoint_left.mp hw_u hm hv_in_u, hw_var⟩
      · dsimp only [TargetPath.varList]
        exact List.nodup_append.mpr ⟨ih_nod, List.nodup_singleton _, fun x hx y hy hxy =>
          hv_nin_var ((List.mem_singleton.mp hy) ▸ hxy ▸ List.mem_toFinset.mpr hx)⟩
      · dsimp only [TargetPath.pa, setPA]
        rw [hvar_eq, Finset.mem_insert, not_or]
        by_cases hzv : z = v
        · simp [hzv]
        · simp [hzv, ih_pa z]
  | conjL P hu c₀ c₁ hnd ih =>
      obtain ⟨_, ih_sub, ih_disj_u, ih_alt, ih_pw, ih_nod, ih_pa⟩ := ih
      have ha := hwf_u.2 _ hu
      rw [hnd] at ha
      obtain ⟨hc0, hc1, hdisj_c⟩ := ha
      have hv_step := varsAt_step hwf hu
      rw [hnd] at hv_step
      dsimp only at hv_step
      have hc0_sub : varsAt B c₀ ⊆ varsAt B c₀ ∪ varsAt B c₁ := Finset.subset_union_left
      have hc1_sub : varsAt B c₁ ⊆ varsAt B c₀ ∪ varsAt B c₁ := Finset.subset_union_right
      rw [← hv_step] at hc0_sub hc1_sub
      have hvar_eq : (P.conjL hu c₀ c₁ hnd).varSet = P.varSet := rfl
      refine ⟨lt_trans hc0 hu, ?_, hvar_eq ▸ Finset.disjoint_of_subset_right hc0_sub ih_disj_u,
        fun w hw => ?_, ?_, ih_nod, ih_pa⟩
      · intro z hz
        simp only [Finset.mem_union, TargetPath.altVars, TargetPath.altList, List.toFinset_cons,
          Finset.biUnion_insert, TargetPath.varSet, TargetPath.varList] at hz ⊢
        rcases hz with (hz1 | hz2) | (hz3 | hz4)
        · exact ih_sub (Finset.mem_union_left _ (Finset.mem_union_left _ hz1))
        · exact ih_sub (Finset.mem_union_left _ (Finset.mem_union_right _ (hc0_sub hz2)))
        · exact ih_sub (Finset.mem_union_left _ (Finset.mem_union_right _ (hc1_sub hz3)))
        · exact ih_sub (Finset.mem_union_right _ hz4)
      · rcases List.mem_cons.mp hw with rfl | hw'
        · exact ⟨lt_trans hc1 hu, hdisj_c.symm, (Finset.disjoint_of_subset_right hc1_sub ih_disj_u).symm⟩
        · obtain ⟨hw_lt, hw_u, hw_var⟩ := ih_alt w hw'
          exact ⟨hw_lt, Finset.disjoint_of_subset_right hc0_sub hw_u, hw_var⟩
      · refine List.pairwise_cons.mpr ⟨fun w hw => ?_, ih_pw⟩
        exact (Finset.disjoint_of_subset_right hc1_sub (ih_alt w hw).2.1).symm
  | conjR P hu c₀ c₁ hnd ih =>
      obtain ⟨_, ih_sub, ih_disj_u, ih_alt, ih_pw, ih_nod, ih_pa⟩ := ih
      have ha := hwf_u.2 _ hu
      rw [hnd] at ha
      obtain ⟨hc0, hc1, hdisj_c⟩ := ha
      have hv_step := varsAt_step hwf hu
      rw [hnd] at hv_step
      dsimp only at hv_step
      have hc0_sub : varsAt B c₀ ⊆ varsAt B c₀ ∪ varsAt B c₁ := Finset.subset_union_left
      have hc1_sub : varsAt B c₁ ⊆ varsAt B c₀ ∪ varsAt B c₁ := Finset.subset_union_right
      rw [← hv_step] at hc0_sub hc1_sub
      have hvar_eq : (P.conjR hu c₀ c₁ hnd).varSet = P.varSet := rfl
      refine ⟨lt_trans hc1 hu, ?_, hvar_eq ▸ Finset.disjoint_of_subset_right hc1_sub ih_disj_u,
        fun w hw => ?_, ?_, ih_nod, ih_pa⟩
      · intro z hz
        simp only [Finset.mem_union, TargetPath.altVars, TargetPath.altList, List.toFinset_cons,
          Finset.biUnion_insert, TargetPath.varSet, TargetPath.varList] at hz ⊢
        rcases hz with (hz1 | hz2) | (hz3 | hz4)
        · exact ih_sub (Finset.mem_union_left _ (Finset.mem_union_left _ hz1))
        · exact ih_sub (Finset.mem_union_left _ (Finset.mem_union_right _ (hc1_sub hz2)))
        · exact ih_sub (Finset.mem_union_left _ (Finset.mem_union_right _ (hc0_sub hz3)))
        · exact ih_sub (Finset.mem_union_right _ hz4)
      · rcases List.mem_cons.mp hw with rfl | hw'
        · exact ⟨lt_trans hc0 hu, hdisj_c, (Finset.disjoint_of_subset_right hc0_sub ih_disj_u).symm⟩
        · obtain ⟨hw_lt, hw_u, hw_var⟩ := ih_alt w hw'
          exact ⟨hw_lt, Finset.disjoint_of_subset_right hc1_sub hw_u, hw_var⟩
      · refine List.pairwise_cons.mpr ⟨fun w hw => ?_, ih_pw⟩
        exact (Finset.disjoint_of_subset_right hc0_sub (ih_alt w hw).2.1).symm

/-- Extract the prefix `TargetPath B w` of `P : TargetPath B u` matching the first `m` variables
along `P.varList` whenever `m ≤ P.varList.length`. -/
def TargetPath.takeVarPrefix {n : Nat} {B : DecDNNF n} :
    {u : Nat} → (P : TargetPath B u) → (m : Nat) → m ≤ P.varList.length →
      Σ w : Nat, TargetPath B w
  | _, P, m, hm =>
      if hfull : m = P.varList.length then ⟨_, P⟩
      else
        match P with
        | .start => ⟨B.root, .start⟩
        | .branchLo Q _ _ _ _ _ => Q.takeVarPrefix m (by
            have hle : m ≤ Q.varList.length + 1 := by simpa [TargetPath.varList] using hm
            have hne : m ≠ Q.varList.length + 1 := by simpa [TargetPath.varList] using hfull
            omega)
        | .branchHi Q _ _ _ _ _ => Q.takeVarPrefix m (by
            have hle : m ≤ Q.varList.length + 1 := by simpa [TargetPath.varList] using hm
            have hne : m ≠ Q.varList.length + 1 := by simpa [TargetPath.varList] using hfull
            omega)
        | .conjL Q _ _ _ _ => Q.takeVarPrefix m (by simpa [TargetPath.varList] using hm)
        | .conjR Q _ _ _ _ => Q.takeVarPrefix m (by simpa [TargetPath.varList] using hm)

private theorem takeVarPrefix_self {n : Nat} {B : DecDNNF n} {u : Nat} (P : TargetPath B u)
    (m : Nat) (hm : m ≤ P.varList.length) (hfull : m = P.varList.length) :
    P.takeVarPrefix m hm = ⟨u, P⟩ := by
  cases P <;> (conv_lhs => rw [TargetPath.takeVarPrefix]) <;> split_ifs <;> rfl

private theorem takeVarPrefix_branchLo_lt {n : Nat} {B : DecDNNF n} {u : Nat} (Q : TargetPath B u)
    (hu : u < B.nodes.length) (v : Fin n) (lo hi : Nat)
    (hnd : B.nodes.getD u .falseSink = .branch v lo hi)
    (m : Nat) (hm : m ≤ (Q.branchLo hu v lo hi hnd).varList.length)
    (hne : m ≠ (Q.branchLo hu v lo hi hnd).varList.length) (hle : m ≤ Q.varList.length) :
    (Q.branchLo hu v lo hi hnd).takeVarPrefix m hm = Q.takeVarPrefix m hle := by
  conv_lhs => rw [TargetPath.takeVarPrefix]
  split_ifs with hf <;> first | exact False.elim (hne hf) | rfl

private theorem takeVarPrefix_branchHi_lt {n : Nat} {B : DecDNNF n} {u : Nat} (Q : TargetPath B u)
    (hu : u < B.nodes.length) (v : Fin n) (lo hi : Nat)
    (hnd : B.nodes.getD u .falseSink = .branch v lo hi)
    (m : Nat) (hm : m ≤ (Q.branchHi hu v lo hi hnd).varList.length)
    (hne : m ≠ (Q.branchHi hu v lo hi hnd).varList.length) (hle : m ≤ Q.varList.length) :
    (Q.branchHi hu v lo hi hnd).takeVarPrefix m hm = Q.takeVarPrefix m hle := by
  conv_lhs => rw [TargetPath.takeVarPrefix]
  split_ifs with hf <;> first | exact False.elim (hne hf) | rfl

private theorem takeVarPrefix_conjL_lt {n : Nat} {B : DecDNNF n} {u : Nat} (Q : TargetPath B u)
    (hu : u < B.nodes.length) (c₀ c₁ : Nat)
    (hnd : B.nodes.getD u .falseSink = .conj c₀ c₁)
    (m : Nat) (hm : m ≤ (Q.conjL hu c₀ c₁ hnd).varList.length)
    (hne : m ≠ (Q.conjL hu c₀ c₁ hnd).varList.length) :
    (Q.conjL hu c₀ c₁ hnd).takeVarPrefix m hm = Q.takeVarPrefix m (by simpa [TargetPath.varList] using hm) := by
  conv_lhs => rw [TargetPath.takeVarPrefix]
  split_ifs with hf <;> first | exact False.elim (hne hf) | rfl

private theorem takeVarPrefix_conjR_lt {n : Nat} {B : DecDNNF n} {u : Nat} (Q : TargetPath B u)
    (hu : u < B.nodes.length) (c₀ c₁ : Nat)
    (hnd : B.nodes.getD u .falseSink = .conj c₀ c₁)
    (m : Nat) (hm : m ≤ (Q.conjR hu c₀ c₁ hnd).varList.length)
    (hne : m ≠ (Q.conjR hu c₀ c₁ hnd).varList.length) :
    (Q.conjR hu c₀ c₁ hnd).takeVarPrefix m hm = Q.takeVarPrefix m (by simpa [TargetPath.varList] using hm) := by
  conv_lhs => rw [TargetPath.takeVarPrefix]
  split_ifs with hf <;> first | exact False.elim (hne hf) | rfl

/-- Specification of `TargetPath.takeVarPrefix`: exact `varList.take m`, subset of `altList`,
and agreement (`ExtendsPA`) of partial assignments (`P.pa` extends `Q.pa`). -/
theorem TargetPath.takeVarPrefix_spec {n : Nat} {B : DecDNNF n} (hwf : WellFormedDecDNNF B = true) :
    ∀ {u : Nat} (P : TargetPath B u) (m : Nat) (hm : m ≤ P.varList.length),
      let Q := (P.takeVarPrefix m hm).2
      Q.varList = P.varList.take m ∧
      (∀ w ∈ Q.altList, w ∈ P.altList) ∧
      ExtendsPA P.pa Q.pa := by
  intro u P
  induction P with
  | start =>
      intro m hm
      have hm0 : m = 0 := by simpa [TargetPath.varList] using hm
      subst hm0
      dsimp only
      rw [takeVarPrefix_self _ 0 hm rfl]
      exact ⟨rfl, fun _ h => h, ExtendsPA.refl _⟩
  | branchLo Q hu v lo hi hnd ih =>
      intro m hm
      dsimp only
      by_cases hfull : m = (Q.branchLo hu v lo hi hnd).varList.length
      · rw [takeVarPrefix_self _ m hm hfull]
        refine ⟨?_, fun _ h => h, ExtendsPA.refl _⟩
        rw [hfull, List.take_length]
      · have hle : m ≤ Q.varList.length := by
          have hm1 : m ≤ Q.varList.length + 1 := by simpa [TargetPath.varList] using hm
          have hne : m ≠ Q.varList.length + 1 := by simpa [TargetPath.varList] using hfull
          omega
        rw [takeVarPrefix_branchLo_lt Q hu v lo hi hnd m hm hfull hle]
        obtain ⟨ih_v, ih_a, ih_p⟩ := ih m hle
        have hpa : Q.pa v = none :=
          ((TargetPath.invariants hwf Q).2.2.2.2.2.2 v).mpr fun hmem =>
            Finset.disjoint_left.mp (TargetPath.invariants hwf Q).2.2.1 hmem
              (by
                have hv := varsAt_step hwf hu; rw [hnd] at hv
                rw [hv]; exact Finset.mem_insert_self _ _)
        refine ⟨?_, fun w hw => ih_a w hw, fun z b hzb => ?_⟩
        · dsimp only [TargetPath.varList]
          rw [List.take_append_of_le_length hle]
          exact ih_v
        · exact extendsPA_setPA hpa false z b (ih_p z b hzb)
  | branchHi Q hu v lo hi hnd ih =>
      intro m hm
      dsimp only
      by_cases hfull : m = (Q.branchHi hu v lo hi hnd).varList.length
      · rw [takeVarPrefix_self _ m hm hfull]
        refine ⟨?_, fun _ h => h, ExtendsPA.refl _⟩
        rw [hfull, List.take_length]
      · have hle : m ≤ Q.varList.length := by
          have hm1 : m ≤ Q.varList.length + 1 := by simpa [TargetPath.varList] using hm
          have hne : m ≠ Q.varList.length + 1 := by simpa [TargetPath.varList] using hfull
          omega
        rw [takeVarPrefix_branchHi_lt Q hu v lo hi hnd m hm hfull hle]
        obtain ⟨ih_v, ih_a, ih_p⟩ := ih m hle
        have hpa : Q.pa v = none :=
          ((TargetPath.invariants hwf Q).2.2.2.2.2.2 v).mpr fun hmem =>
            Finset.disjoint_left.mp (TargetPath.invariants hwf Q).2.2.1 hmem
              (by
                have hv := varsAt_step hwf hu; rw [hnd] at hv
                rw [hv]; exact Finset.mem_insert_self _ _)
        refine ⟨?_, fun w hw => ih_a w hw, fun z b hzb => ?_⟩
        · dsimp only [TargetPath.varList]
          rw [List.take_append_of_le_length hle]
          exact ih_v
        · exact extendsPA_setPA hpa true z b (ih_p z b hzb)
  | conjL Q hu c₀ c₁ hnd ih =>
      intro m hm
      dsimp only
      by_cases hfull : m = (Q.conjL hu c₀ c₁ hnd).varList.length
      · rw [takeVarPrefix_self _ m hm hfull]
        refine ⟨?_, fun _ h => h, ExtendsPA.refl _⟩
        rw [hfull, List.take_length]
      · rw [takeVarPrefix_conjL_lt Q hu c₀ c₁ hnd m hm hfull]
        obtain ⟨ih_v, ih_a, ih_p⟩ := ih m (by simpa [TargetPath.varList] using hm)
        exact ⟨ih_v, fun w hw => List.mem_cons_of_mem _ (ih_a w hw), ih_p⟩
  | conjR Q hu c₀ c₁ hnd ih =>
      intro m hm
      dsimp only
      by_cases hfull : m = (Q.conjR hu c₀ c₁ hnd).varList.length
      · rw [takeVarPrefix_self _ m hm hfull]
        refine ⟨?_, fun _ h => h, ExtendsPA.refl _⟩
        rw [hfull, List.take_length]
      · rw [takeVarPrefix_conjR_lt Q hu c₀ c₁ hnd m hm hfull]
        obtain ⟨ih_v, ih_a, ih_p⟩ := ih m (by simpa [TargetPath.varList] using hm)
        exact ⟨ih_v, fun w hw => List.mem_cons_of_mem _ (ih_a w hw), ih_p⟩

/-- **Theorem 4 (`theorem4_decomp`, Appendix A):** Along any target path `P : TargetPath B u` in a
well-formed `DecDNNF B`, any assignment `x` extending `P.pa` satisfies `B` iff `x` satisfies `B_u`
and every junction alternative `B_w` (`w ∈ P.altList`). -/
theorem theorem4_decomp {n : Nat} {B : DecDNNF n} (hwf : WellFormedDecDNNF B = true) :
    ∀ {u : Nat} (P : TargetPath B u) {x : Assignment n},
      extendsBool x P.pa = true →
        (evalDecDNNF B x = true ↔ evalAt B u x = true ∧ ∀ w ∈ P.altList, evalAt B w x = true) := by
  intro u P x hx_pa
  induction P with
  | start =>
      simp [evalDecDNNF, TargetPath.altList]
  | branchLo P hu v lo hi hnd ih =>
      have hpa : P.pa v = none :=
        ((TargetPath.invariants hwf P).2.2.2.2.2.2 v).mpr fun hmem =>
          Finset.disjoint_left.mp (TargetPath.invariants hwf P).2.2.1 hmem
            (by have hv := varsAt_step hwf hu; rw [hnd] at hv; rw [hv]; exact Finset.mem_insert_self _ _)
      have hev := evalAt_step x hwf hu
      rw [hnd] at hev
      dsimp only at hev
      dsimp only [TargetPath.pa, TargetPath.altList] at hx_pa ⊢
      rw [extendsBool_setPA_iff hpa false] at hx_pa
      rw [ih hx_pa.1, hev, hx_pa.2]
      simp
  | branchHi P hu v lo hi hnd ih =>
      have hpa : P.pa v = none :=
        ((TargetPath.invariants hwf P).2.2.2.2.2.2 v).mpr fun hmem =>
          Finset.disjoint_left.mp (TargetPath.invariants hwf P).2.2.1 hmem
            (by have hv := varsAt_step hwf hu; rw [hnd] at hv; rw [hv]; exact Finset.mem_insert_self _ _)
      have hev := evalAt_step x hwf hu
      rw [hnd] at hev
      dsimp only at hev
      dsimp only [TargetPath.pa, TargetPath.altList] at hx_pa ⊢
      rw [extendsBool_setPA_iff hpa true] at hx_pa
      rw [ih hx_pa.1, hev, hx_pa.2]
      simp
  | conjL P hu c₀ c₁ hnd ih =>
      have hev := evalAt_step x hwf hu
      rw [hnd] at hev
      dsimp only at hev
      dsimp only [TargetPath.pa, TargetPath.altList] at hx_pa ⊢
      rw [ih hx_pa]
      constructor
      · rintro ⟨hux, halt⟩
        rw [hev, Bool.and_eq_true] at hux
        refine ⟨hux.1, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hux.2
        · exact halt w hw'
      · rintro ⟨hc0_x, halt⟩
        refine ⟨?_, fun w hw => halt w (List.mem_cons_of_mem _ hw)⟩
        rw [hev, Bool.and_eq_true]
        exact ⟨hc0_x, halt c₁ (List.mem_cons_self)⟩
  | conjR P hu c₀ c₁ hnd ih =>
      have hev := evalAt_step x hwf hu
      rw [hnd] at hev
      dsimp only at hev
      dsimp only [TargetPath.pa, TargetPath.altList] at hx_pa ⊢
      rw [ih hx_pa]
      constructor
      · rintro ⟨hux, halt⟩
        rw [hev, Bool.and_eq_true] at hux
        refine ⟨hux.2, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hux.1
        · exact halt w hw'
      · rintro ⟨hc1_x, halt⟩
        refine ⟨?_, fun w hw => halt w (List.mem_cons_of_mem _ hw)⟩
        rw [hev, Bool.and_eq_true]
        exact ⟨halt c₀ (List.mem_cons_self), hc1_x⟩

/-- **Theorem 4 (Non-essentiality of `V₀(P)`):** among assignments extending `P.pa`, changing `x`
arbitrarily outside `P.varSet ∪ varsAt B u ∪ P.altVars` preserves `evalDecDNNF B`. -/
theorem theorem4_v0_nonessential {n : Nat} {B : DecDNNF n} (hwf : WellFormedDecDNNF B = true)
    {u : Nat} (P : TargetPath B u) {x y : Assignment n}
    (hx_pa : extendsBool x P.pa = true)
    (hagree : ∀ v ∈ P.varSet ∪ varsAt B u ∪ P.altVars, x v = y v) :
    evalDecDNNF B x = evalDecDNNF B y := by
  have hinv := TargetPath.invariants hwf P
  have hdom : ∀ v b, P.pa v = some b → x v = y v := fun v b hvb => by
    have hv_mem : v ∈ P.varSet := by
      by_contra hnv
      have hnone := (hinv.2.2.2.2.2.2 v).mpr hnv
      rw [hnone] at hvb; cases hvb
    exact hagree v (Finset.mem_union_left _ (Finset.mem_union_left _ hv_mem))
  have hy_pa : extendsBool y P.pa = true := by
    rw [extendsBool_eq_true_iff] at hx_pa ⊢
    intro v b hvb
    rw [← hdom v b hvb]; exact hx_pa v b hvb
  apply Bool.eq_iff_iff.mpr
  rw [theorem4_decomp hwf P hx_pa, theorem4_decomp hwf P hy_pa]
  have hu_eq : evalAt B u x = evalAt B u y :=
    evalAt_depends_only_on_varsAt hwf u hinv.1 x y fun v hv =>
      hagree v (Finset.mem_union_left _ (Finset.mem_union_right _ hv))
  have halt_eq : ∀ w ∈ P.altList, evalAt B w x = evalAt B w y := fun w hw =>
    evalAt_depends_only_on_varsAt hwf w (hinv.2.2.2.1 w hw).1 x y fun v hv =>
      hagree v (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, List.mem_toFinset.mpr hw, hv⟩))
  constructor
  · rintro ⟨h2, h3⟩
    exact ⟨hu_eq ▸ h2, fun w hw => (halt_eq w hw) ▸ h3 w hw⟩
  · rintro ⟨h2, h3⟩
    exact ⟨hu_eq.symm ▸ h2, fun w hw => (halt_eq w hw).symm ▸ h3 w hw⟩

/-- **Theorem 4 (Cartesian Splicing at `u(P)`):** if `g` is carried through `u` (`P : TargetPath B u`
with `evalDecDNNF B g = true` and `extendsBool g P.pa = true`) and `evalAt B u h = true`, then
replacing `g` with `h` inside `varsAt B u` yields a satisfying assignment of `B`. -/
theorem theorem4_splice_node {n : Nat} {B : DecDNNF n} (hwf : WellFormedDecDNNF B = true)
    {u : Nat} (P : TargetPath B u) {g h : Assignment n}
    (hg_sat : evalDecDNNF B g = true) (hg_pa : extendsBool g P.pa = true)
    (hh_u : evalAt B u h = true) :
    evalDecDNNF B (fun v => if v ∈ varsAt B u then h v else g v) = true := by
  have hinv := TargetPath.invariants hwf P
  have hg_d := (theorem4_decomp hwf P hg_pa).mp hg_sat
  let y : Assignment n := fun v => if v ∈ varsAt B u then h v else g v
  have hy_pa : extendsBool y P.pa = true := by
    rw [extendsBool_eq_true_iff] at hg_pa ⊢
    intro v b hvb
    have hvs : v ∈ P.varSet := by
      by_contra hnv
      have hnone := (hinv.2.2.2.2.2.2 v).mpr hnv
      rw [hnone] at hvb; cases hvb
    have hnu : v ∉ varsAt B u := fun hm => Finset.disjoint_left.mp hinv.2.2.1 hvs hm
    simp [y, hnu, hg_pa v b hvb]
  rw [theorem4_decomp hwf P hy_pa]
  refine ⟨?_, fun w hw => ?_⟩
  · rw [← hh_u]
    refine evalAt_depends_only_on_varsAt hwf u hinv.1 y h fun v hv => by simp [y, hv]
  · rw [← hg_d.2 w hw]
    refine evalAt_depends_only_on_varsAt hwf w (hinv.2.2.2.1 w hw).1 y g fun v hv => ?_
    have hnu : v ∉ varsAt B u := fun hm => Finset.disjoint_left.mp (hinv.2.2.2.1 w hw).2.1 hv hm
    simp [y, hnu]

/-! ## Section 4: Non-Breaking & Mainstream Target-Triple Harness (`Lemmas 2–3, 5–6, 9`) -/

/-- Canonical satisfying extension of partial assignment `P` setting `u ↦ false` and all other
unassigned variables to `true`. -/
def unfixedNegExt {n : Nat} (P : PartialAssign n) (u : Fin n) : Assignment n :=
  fun v => match P v with | some b => b | none => decide (v ≠ u)

/-- **Lemma 2 (`lemma2_unfixed_neg_witness`):** If `P` has a satisfying extension `g₀` for `phiCNF G`
and `u` is unassigned and unfixed by `P`, then `unfixedNegExt P u` satisfies `phiCNF G`, extends `P`,
and assigns `false` to `u`. -/
theorem lemma2_unfixed_neg_witness {G : SGraph} {P : PartialAssign G.numV}
    {g₀ : Assignment G.numV} (hg0_sat : (phiCNF G).eval g₀ = true) (hg0_pa : extendsBool g₀ P = true)
    {u : Fin G.numV} (hu_none : P u = none)
    (hu_unfixed : ∀ w : Fin G.numV, G.adj u w = true → P w ≠ some false) :
    (phiCNF G).eval (unfixedNegExt P u) = true ∧
    extendsBool (unfixedNegExt P u) P = true ∧
    unfixedNegExt P u u = false := by
  rw [phiCNF_eval_eq_true_iff] at hg0_sat ⊢
  rw [extendsBool_eq_true_iff] at hg0_pa ⊢
  refine ⟨fun a b hab => ?_, fun v c hvc => by simp [unfixedNegExt, hvc], by simp [unfixedNegExt, hu_none]⟩
  have ha_false : unfixedNegExt P u a = false → a = u ∨ P a = some false := by
    intro hfa
    dsimp only [unfixedNegExt] at hfa
    cases hPa : P a with
    | some c =>
        rw [hPa] at hfa; exact Or.inr (congrArg some hfa)
    | none =>
        rw [hPa, decide_eq_false_iff_not, not_not] at hfa; exact Or.inl hfa
  have hb_false : unfixedNegExt P u b = false → b = u ∨ P b = some false := by
    intro hfb
    dsimp only [unfixedNegExt] at hfb
    cases hPb : P b with
    | some c =>
        rw [hPb] at hfb; exact Or.inr (congrArg some hfb)
    | none =>
        rw [hPb, decide_eq_false_iff_not, not_not] at hfb; exact Or.inl hfb
  by_contra hboth
  push Not at hboth
  have ha0 : unfixedNegExt P u a = false := Bool.eq_false_of_not_eq_true hboth.1
  have hb0 : unfixedNegExt P u b = false := Bool.eq_false_of_not_eq_true hboth.2
  rcases ha_false ha0 with rfl | haP <;> rcases hb_false hb0 with rfl | hbP
  · rw [G.loopless] at hab; cases hab
  · exact hu_unfixed b hab hbP
  · exact hu_unfixed a (by rw [G.symm]; exact hab) haP
  · rcases hg0_sat a b hab with hg1 | hg2
    · rw [hg0_pa a false haP] at hg1; cases hg1
    · rw [hg0_pa b false hbP] at hg2; cases hg2

/-- Cartesian-split invariance predicate ("does not break `A`" in the contrapositive): splicing any
two assignments in `S` across `A` stays in `S`. -/
def SplitsAcross {n : Nat} (S : Assignment n → Prop) (A : Finset (Fin n)) : Prop :=
  ∀ x y : Assignment n, S x → S y → S (fun v => if v ∈ A then x v else y v)

/-- **Lemma 3 (`lemma3_phi_no_break`):** If `S(ϕ(G))|_{P}` splits across `A` and `U` is a connected
set of `G` unassigned and unfixed by `P` (where `P` admits at least one satisfying extension `g₀`),
then either `U ⊆ A` or `Disjoint U A` (no nontrivial break across `U`). -/
theorem lemma3_phi_no_break {G : SGraph} {P : PartialAssign G.numV}
    {g₀ : Assignment G.numV} (hg0_sat : (phiCNF G).eval g₀ = true) (hg0_pa : extendsBool g₀ P = true)
    {U A : Finset (Fin G.numV)} (hconn : G.IsConnectedOn U)
    (hU_none : ∀ u ∈ U, P u = none)
    (hU_unfixed : ∀ u ∈ U, ∀ w : Fin G.numV, G.adj u w = true → P w ≠ some false)
    (hsplit : SplitsAcross (fun x => (phiCNF G).eval x = true ∧ extendsBool x P = true) A) :
    U ⊆ A ∨ Disjoint U A := by
  by_contra hbad
  rw [not_or, Finset.not_subset, Finset.not_disjoint_iff] at hbad
  obtain ⟨⟨u₁, hu1U, hu1nA⟩, ⟨u₀, hu0U, hu0A⟩⟩ := hbad
  obtain ⟨w⟩ := hconn.2 u₀ hu0U u₁ hu1U
  have hrole : decide (u₀ ∈ A) ≠ decide (u₁ ∈ A) := by simp [hu0A, hu1nA]
  obtain ⟨a, b, haU, hbU, hab, hdiff⟩ := w.exists_edge_diff (fun v => decide (v ∈ A)) hrole
  obtain ⟨g1_sat, g1_pa, g1_f⟩ :=
    lemma2_unfixed_neg_witness hg0_sat hg0_pa (hU_none a haU) (hU_unfixed a haU)
  obtain ⟨g2_sat, g2_pa, g2_f⟩ :=
    lemma2_unfixed_neg_witness hg0_sat hg0_pa (hU_none b hbU) (hU_unfixed b hbU)
  by_cases haA : a ∈ A
  · have hbA : b ∉ A := by intro hm; apply hdiff; simp [haA, hm]
    obtain ⟨hy_sat, _⟩ := hsplit (unfixedNegExt P a) (unfixedNegExt P b) ⟨g1_sat, g1_pa⟩ ⟨g2_sat, g2_pa⟩
    rcases (phiCNF_eval_eq_true_iff G _).mp hy_sat a b hab with hya | hyb
    · simp only [haA, ↓reduceIte, g1_f] at hya; cases hya
    · simp only [hbA, ↓reduceIte, g2_f] at hyb; cases hyb
  · have hbA : b ∈ A := by
      by_contra hbn; apply hdiff; simp [haA, hbn]
    obtain ⟨hy_sat, _⟩ := hsplit (unfixedNegExt P b) (unfixedNegExt P a) ⟨g2_sat, g2_pa⟩ ⟨g1_sat, g1_pa⟩
    rcases (phiCNF_eval_eq_true_iff G _).mp hy_sat a b hab with hya | hyb
    · simp only [haA, ↓reduceIte, g1_f] at hya; cases hya
    · simp only [hbA, ↓reduceIte, g2_f] at hyb; cases hyb

/-- **Lemma 5 (`lemma5_mainstream_contains_unfixed`):** Along any mainstream path `P : TargetPath B u`
whose assignment `P.pa` extends to a satisfying assignment of `phiCNF G`, if `U` is a connected subset
of `G` unfixed and disjoint from `P.varSet` with `thresh < U.card` and `2 ≤ U.card`, then
`U ⊆ varsAt B u` and `thresh < (varsAt B u).card` (via `Theorem 4` and `Lemma 3`). -/
theorem lemma5_mainstream_contains_unfixed {G : SGraph} {B : DecDNNF G.numV}
    (hwf : WellFormedDecDNNF B = true)
    (hrep : ∀ x : Assignment G.numV, evalDecDNNF B x = (phiCNF G).eval x)
    {thresh u : Nat} {P : TargetPath B u} (hmain : P.IsMainstream thresh)
    {g₀ : Assignment G.numV} (hg0_sat : (phiCNF G).eval g₀ = true) (hg0_pa : extendsBool g₀ P.pa = true)
    {U : Finset (Fin G.numV)} (hconn : G.IsConnectedOn U)
    (hthresh : thresh < U.card) (hcard2 : 2 ≤ U.card)
    (hdisj : Disjoint U P.varSet)
    (hunfixed : ∀ v ∈ U, ∀ w : Fin G.numV, G.adj v w = true → P.pa w ≠ some false) :
    U ⊆ varsAt B u ∧ thresh < (varsAt B u).card := by
  have hinv := TargetPath.invariants hwf P
  have hU_none : ∀ v ∈ U, P.pa v = none := fun v hv =>
    (hinv.2.2.2.2.2.2 v).mpr fun hm => Finset.disjoint_left.mp hdisj hv hm
  let S : Assignment G.numV → Prop := fun x => (phiCNF G).eval x = true ∧ extendsBool x P.pa = true
  have hsplit_u : SplitsAcross S (varsAt B u) := by
    intro x y ⟨hx_phi, hx_pa⟩ ⟨hy_phi, hy_pa⟩
    rw [← hrep x, theorem4_decomp hwf P hx_pa] at hx_phi
    rw [← hrep y, theorem4_decomp hwf P hy_pa] at hy_phi
    let z : Assignment G.numV := fun v => if v ∈ varsAt B u then x v else y v
    have hz_pa : extendsBool z P.pa = true := by
      rw [extendsBool_eq_true_iff] at hy_pa ⊢
      intro v b hvb
      have hv_in : v ∈ P.varSet := by
        by_contra hnv
        have hnone := (hinv.2.2.2.2.2.2 v).mpr hnv
        rw [hnone] at hvb; cases hvb
      have hnu : v ∉ varsAt B u := fun hm => Finset.disjoint_left.mp hinv.2.2.1 hv_in hm
      simp [z, hnu, hy_pa v b hvb]
    refine ⟨?_, hz_pa⟩
    rw [← hrep z, theorem4_decomp hwf P hz_pa]
    refine ⟨?_, fun w hw => ?_⟩
    · rw [← hx_phi.1]
      exact evalAt_depends_only_on_varsAt hwf u hinv.1 z x fun v hv => by simp [z, hv]
    · rw [← hy_phi.2 w hw]
      refine evalAt_depends_only_on_varsAt hwf w (hinv.2.2.2.1 w hw).1 z y fun v hv => ?_
      have hnu : v ∉ varsAt B u := fun hm => Finset.disjoint_left.mp (hinv.2.2.2.1 w hw).2.1 hv hm
      simp [z, hnu]
  rcases lemma3_phi_no_break hg0_sat hg0_pa hconn hU_none hunfixed hsplit_u with hsub | hdisj_u
  · exact ⟨hsub, lt_of_lt_of_le hthresh (Finset.card_le_card hsub)⟩
  · have hdisj_alt : ∀ w ∈ P.altList, Disjoint U (varsAt B w) := by
      intro w hw
      have hw_inv := hinv.2.2.2.1 w hw
      have hsplit_w : SplitsAcross S (varsAt B w) := by
        intro x y ⟨hx_phi, hx_pa⟩ ⟨hy_phi, hy_pa⟩
        rw [← hrep x, theorem4_decomp hwf P hx_pa] at hx_phi
        rw [← hrep y, theorem4_decomp hwf P hy_pa] at hy_phi
        let z : Assignment G.numV := fun v => if v ∈ varsAt B w then x v else y v
        have hz_pa : extendsBool z P.pa = true := by
          rw [extendsBool_eq_true_iff] at hy_pa ⊢
          intro v b hvb
          have hv_in : v ∈ P.varSet := by
            by_contra hnv
            have hnone := (hinv.2.2.2.2.2.2 v).mpr hnv
            rw [hnone] at hvb; cases hvb
          have hnw : v ∉ varsAt B w := fun hm => Finset.disjoint_left.mp hw_inv.2.2 hm hv_in
          simp [z, hnw, hy_pa v b hvb]
        refine ⟨?_, hz_pa⟩
        rw [← hrep z, theorem4_decomp hwf P hz_pa]
        refine ⟨?_, fun w' hw' => ?_⟩
        · rw [← hy_phi.1]
          refine evalAt_depends_only_on_varsAt hwf u hinv.1 z y fun v hv => ?_
          have hnw : v ∉ varsAt B w := fun hm => Finset.disjoint_left.mp hw_inv.2.1 hm hv
          simp [z, hnw]
        · by_cases heq : w' = w
          · subst heq
            rw [← hx_phi.2 w' hw]
            exact evalAt_depends_only_on_varsAt hwf w' hw_inv.1 z x fun v hv => by simp [z, hv]
          · rw [← hy_phi.2 w' hw']
            have hpw : Disjoint (varsAt B w') (varsAt B w) := by
              have hdisj_pw : ∀ l : List Nat, l.Pairwise (fun a b => Disjoint (varsAt B a) (varsAt B b)) →
                  ∀ a ∈ l, ∀ b ∈ l, a ≠ b → Disjoint (varsAt B a) (varsAt B b) := by
                intro l hl; induction l with
                | nil => intro _ h; cases h
                | cons hd tl ih =>
                    rw [List.pairwise_cons] at hl
                    intro a ha b hb hab
                    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
                    · exact False.elim (hab rfl)
                    · exact hl.1 b hb'
                    · exact (hl.1 a ha').symm
                    · exact ih hl.2 a ha' b hb' hab
              exact hdisj_pw P.altList hinv.2.2.2.2.1 w' hw' w hw heq
            refine evalAt_depends_only_on_varsAt hwf w' (hinv.2.2.2.1 w' hw').1 z y fun v hv => ?_
            have hnw : v ∉ varsAt B w := fun hm => Finset.disjoint_left.mp hpw hv hm
            simp [z, hnw]
      rcases lemma3_phi_no_break hg0_sat hg0_pa hconn hU_none hunfixed hsplit_w with hsub_w | hdisj_w
      · have hle_w := hmain w hw
        have hle_u := Finset.card_le_card hsub_w
        omega
      · exact hdisj_w
    obtain ⟨u₀, hu0⟩ := hconn.1
    have hu0_v0 : u₀ ∉ P.varSet ∪ varsAt B u ∪ P.altVars := by
      simp only [Finset.mem_union, TargetPath.altVars, Finset.mem_biUnion, List.mem_toFinset]
      rintro ((h1 | h2) | ⟨w, hw, hw_mem⟩)
      · exact Finset.disjoint_left.mp hdisj hu0 h1
      · exact Finset.disjoint_left.mp hdisj_u hu0 h2
      · exact Finset.disjoint_left.mp (hdisj_alt w hw) hu0 hw_mem
    have hsplit_u0 : SplitsAcross S ({u₀} : Finset (Fin G.numV)) := by
      intro x y ⟨hx_phi, hx_pa⟩ ⟨hy_phi, hy_pa⟩
      let z : Assignment G.numV := fun v => if v = u₀ then x v else y v
      have hz_sim : (fun v => if v ∈ ({u₀} : Finset (Fin G.numV)) then x v else y v) = z := by
        funext v; simp [z, Finset.mem_singleton]
      rw [hz_sim]
      have hz_pa : extendsBool z P.pa = true := by
        rw [extendsBool_eq_true_iff] at hy_pa ⊢
        intro v b hvb
        have hv_in : v ∈ P.varSet := by
          by_contra hnv
          have hnone := (hinv.2.2.2.2.2.2 v).mpr hnv
          rw [hnone] at hvb; cases hvb
        have hne : v ≠ u₀ := fun h => Finset.disjoint_left.mp hdisj hu0 (h ▸ hv_in)
        simp [z, hne, hy_pa v b hvb]
      have hz_noness : evalDecDNNF B z = evalDecDNNF B y :=
        (theorem4_v0_nonessential hwf P hy_pa fun v hv => by
          have hne : v ≠ u₀ := fun h => hu0_v0 (h ▸ hv)
          simp [z, hne]).symm
      have hz_phi : (phiCNF G).eval z = true := by
        rw [← hrep z, hz_noness, hrep y]; exact hy_phi
      exact ⟨hz_phi, hz_pa⟩
    rcases lemma3_phi_no_break hg0_sat hg0_pa hconn hU_none hunfixed hsplit_u0 with hsub1 | hdisj1
    · have hle := le_trans hcard2 (Finset.card_le_card hsub1)
      simp at hle
    · exact False.elim (Finset.disjoint_left.mp hdisj1 hu0 (Finset.mem_singleton_self u₀))

/-- **Lemma 6 (`lemma6_carry_splice`):** Let `B` represent `phiCNF G`. If `h` satisfies `B_u`, `g`
satisfies `phiCNF G` and is carried through `u` (`extendsBool g P.pa = true` for `P : TargetPath B u`),
`x ∈ varsAt B u`, and `y ∉ varsAt B u`, then there is a satisfying assignment of `phiCNF G` mapping
`x ↦ h x` and `y ↦ g y` (via `Theorem 4`). -/
theorem lemma6_carry_splice {G : SGraph} {B : DecDNNF G.numV}
    (hwf : WellFormedDecDNNF B = true)
    (hrep : ∀ x : Assignment G.numV, evalDecDNNF B x = (phiCNF G).eval x)
    {u : Nat} (P : TargetPath B u)
    {g h : Assignment G.numV} (hg_sat : (phiCNF G).eval g = true) (hg_pa : extendsBool g P.pa = true)
    (hh_u : evalAt B u h = true) {x y : Fin G.numV} (hx : x ∈ varsAt B u) (hy : y ∉ varsAt B u) :
    ∃ z : Assignment G.numV, (phiCNF G).eval z = true ∧ z x = h x ∧ z y = g y := by
  let z : Assignment G.numV := fun v => if v ∈ varsAt B u then h v else g v
  refine ⟨z, ?_, by simp [z, hx], by simp [z, hy]⟩
  rw [← hrep z]
  exact theorem4_splice_node hwf P ((hrep g).symm ▸ hg_sat) hg_pa hh_u

/-- Build a greedy mainstream path `P : TargetPath B u` starting from `Q : TargetPath B curnode`
along satisfying assignment `g` (`extendsBool g Q.pa = true`, `(phiCNF G).eval g = true`) that stops
only when `(varsAt B u).card ≤ thresh`. -/
private def mainstreamWalkAux {G : SGraph} {B : DecDNNF G.numV} (hwf : WellFormedDecDNNF B = true)
    (hrep : ∀ x : Assignment G.numV, evalDecDNNF B x = (phiCNF G).eval x)
    (thresh : Nat) (himb : B.IsThreshImbalanced thresh)
    (g : Assignment G.numV) (hg_sat : (phiCNF G).eval g = true) :
    (fuel : Nat) → {u : Nat} → (Q : TargetPath B u) → u < B.nodes.length → u ≤ fuel →
      extendsBool g Q.pa = true →
      Σ w : Nat, TargetPath B w
  | 0, u, Q, _, _, _ => ⟨u, Q⟩
  | fuel + 1, u, Q, hu, huf, hQ_pa =>
      if hsmall : (varsAt B u).card ≤ thresh then ⟨u, Q⟩
      else
        match hnd : B.nodes.getD u .falseSink with
        | .falseSink => ⟨u, Q⟩
        | .trueSink => ⟨u, Q⟩
        | .branch v lo hi =>
            if hgv : g v then
              have ha := (wellFormedDecDNNF_iff.mp hwf).2 u hu
              have hhi : hi < B.nodes.length := by
                rw [hnd] at ha; exact lt_trans ha.2.1 hu
              have hpa_none : Q.pa v = none :=
                ((TargetPath.invariants hwf Q).2.2.2.2.2.2 v).mpr fun hm =>
                  Finset.disjoint_left.mp (TargetPath.invariants hwf Q).2.2.1 hm
                    (by have hv := varsAt_step hwf hu; rw [hnd] at hv; rw [hv]; exact Finset.mem_insert_self _ _)
              mainstreamWalkAux hwf hrep thresh himb g hg_sat fuel (Q.branchHi hu v lo hi hnd) hhi
                (by rw [hnd] at ha; omega)
                (by dsimp only [TargetPath.pa]
                    exact (extendsBool_setPA_iff hpa_none true).mpr ⟨hQ_pa, hgv⟩)
            else
              have ha := (wellFormedDecDNNF_iff.mp hwf).2 u hu
              have hlo : lo < B.nodes.length := by
                rw [hnd] at ha; exact lt_trans ha.1 hu
              have hpa_none : Q.pa v = none :=
                ((TargetPath.invariants hwf Q).2.2.2.2.2.2 v).mpr fun hm =>
                  Finset.disjoint_left.mp (TargetPath.invariants hwf Q).2.2.1 hm
                    (by have hv := varsAt_step hwf hu; rw [hnd] at hv; rw [hv]; exact Finset.mem_insert_self _ _)
              mainstreamWalkAux hwf hrep thresh himb g hg_sat fuel (Q.branchLo hu v lo hi hnd) hlo
                (by rw [hnd] at ha; omega)
                (by dsimp only [TargetPath.pa]
                    exact (extendsBool_setPA_iff hpa_none false).mpr ⟨hQ_pa, Bool.eq_false_of_not_eq_true hgv⟩)
        | .conj c₀ c₁ =>
            if hsc1 : (varsAt B c₁).card ≤ thresh then
              have ha := (wellFormedDecDNNF_iff.mp hwf).2 u hu
              have hc0 : c₀ < B.nodes.length := by
                rw [hnd] at ha; exact lt_trans ha.1 hu
              mainstreamWalkAux hwf hrep thresh himb g hg_sat fuel (Q.conjL hu c₀ c₁ hnd) hc0
                (by rw [hnd] at ha; omega) hQ_pa
            else
              have ha := (wellFormedDecDNNF_iff.mp hwf).2 u hu
              have hc1 : c₁ < B.nodes.length := by
                rw [hnd] at ha; exact lt_trans ha.2.1 hu
              mainstreamWalkAux hwf hrep thresh himb g hg_sat fuel (Q.conjR hu c₀ c₁ hnd) hc1
                (by rw [hnd] at ha; omega) hQ_pa

private theorem mainstreamWalkAux_spec {G : SGraph} {B : DecDNNF G.numV}
    (hwf : WellFormedDecDNNF B = true)
    (hrep : ∀ x : Assignment G.numV, evalDecDNNF B x = (phiCNF G).eval x)
    (thresh : Nat) (himb : B.IsThreshImbalanced thresh)
    (g : Assignment G.numV) (hg_sat : (phiCNF G).eval g = true) :
    ∀ (fuel : Nat) {u : Nat} (Q : TargetPath B u) (hu : u < B.nodes.length) (huf : u ≤ fuel)
      (hQ_pa : extendsBool g Q.pa = true),
      Q.IsMainstream thresh →
      let res := mainstreamWalkAux hwf hrep thresh himb g hg_sat fuel Q hu huf hQ_pa
      res.2.IsMainstream thresh ∧ extendsBool g res.2.pa = true ∧ (varsAt B res.1).card ≤ thresh := by
  intro fuel
  induction fuel with
  | zero =>
      intro u Q hu huf hQ_pa hQ_m
      have hu0 : u = 0 := by omega
      have hnd := (wellFormedDecDNNF_iff.mp hwf).2 u hu
      have hvars0 : varsAt B u = ∅ := by
        have hv := varsAt_step hwf hu
        rcases hnd_u : B.nodes.getD u .falseSink with _ | _ | ⟨v, lo, hi⟩ | ⟨c₀, c₁⟩
        · rw [hv, hnd_u]
        · rw [hv, hnd_u]
        · rw [hnd_u] at hnd; omega
        · rw [hnd_u] at hnd; omega
      dsimp only [mainstreamWalkAux]
      exact ⟨hQ_m, hQ_pa, by rw [hvars0, Finset.card_empty]; exact Nat.zero_le _⟩
  | succ fuel ih =>
      intro u Q hu huf hQ_pa hQ_m
      suffices hsuff : ∀ r : Σ w : Nat, TargetPath B w,
          r = mainstreamWalkAux hwf hrep thresh himb g hg_sat (fuel + 1) Q hu huf hQ_pa →
          r.2.IsMainstream thresh ∧ extendsBool g r.2.pa = true ∧ (varsAt B r.1).card ≤ thresh from
        hsuff _ rfl
      intro r hr
      dsimp only [mainstreamWalkAux] at hr
      split at hr
      · subst hr; exact ⟨hQ_m, hQ_pa, ‹_›⟩
      · rename_i hlarge
        have hev_g : evalAt B u g = true :=
          ((theorem4_decomp hwf Q hQ_pa).mp ((hrep g).symm ▸ hg_sat)).1
        have hev_step := evalAt_step g hwf hu
        have hv_step := varsAt_step hwf hu
        split at hr
        · rename_i heq
          rw [heq] at hev_step; rw [hev_step] at hev_g; cases hev_g
        · rename_i heq
          rw [heq] at hv_step; simp [hv_step] at hlarge
        · split at hr
          · subst hr; exact ih _ _ _ _ hQ_m
          · subst hr; exact ih _ _ _ _ hQ_m
        · rename_i c₀ c₁ heq
          have himb_u := himb u hu; rw [heq] at himb_u
          split at hr
          · rename_i hsc1
            subst hr
            refine ih _ _ _ _ fun w hw => ?_
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact hsc1
            · exact hQ_m w hw'
          · rename_i hsc1
            subst hr
            refine ih _ _ _ _ fun w hw => ?_
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact himb_u.resolve_right hsc1
            · exact hQ_m w hw'

/-- **Lemma 9 (`lemma9_mainstream_target_triple`):** Let `k ≥ 256`, `h ≥ 1`, `0 < p < q` with
`2 * q * (Nat.clog 2 h + 2 * Nat.clog 3 k + 3) ≤ (q - p) * h`. For any `WellFormedDecDNNF` `B`
that is `α = p / q`-imbalanced (`IsAlphaImbalancedQ B p q`) and represents `phiCNF (thGraph k h)`,
and any satisfying assignment `g` of `phiCNF (thGraph k h)`, there exist a mainstream path
`P : TargetPath B u` carried by `g` and `U₀, U₁ ⊆ V(h, k) \ P.varSet` forming a
`TargetTriple (thGraph k h) thresh P.varSet U₀ U₁` with `520 * q * U₀.card ≥ (q - p) * h * Nat.sqrt k`. -/
theorem lemma9_mainstream_target_triple {k h p q : Nat} (hk256 : 256 ≤ k) (hh : 1 ≤ h)
    (hp : 0 < p) (hpq : p < q)
    (hh_bound : 2 * q * (Nat.clog 2 h + 2 * Nat.clog 3 k + 3) ≤ (q - p) * h)
    {B : DecDNNF (thGraph k h).numV} (hwf : WellFormedDecDNNF B = true)
    (hrep : ∀ x : Assignment (thGraph k h).numV, evalDecDNNF B x = (phiCNF (thGraph k h)).eval x)
    (himb : B.IsAlphaImbalancedQ p q)
    {g : Assignment (thGraph k h).numV} (hg_sat : (phiCNF (thGraph k h)).eval g = true) :
    let thresh := threshQ (thGraph k h).numV p q
    ∃ (u : Nat) (P : TargetPath B u) (U₀ U₁ : Finset (Fin (thGraph k h).numV)),
      P.IsMainstream thresh ∧
      extendsBool g P.pa = true ∧
      TargetTriple (thGraph k h) thresh P.varSet U₀ U₁ ∧
      (q - p) * h * Nat.sqrt k ≤ 520 * q * U₀.card := by
  intro thresh
  have hno_iso : ∀ v : Fin (thGraph k h).numV, 0 < (thGraph k h).deg v := fun v =>
    thGraph_deg_pos (by omega) v
  have hvars_univ := vars_eq_univ_of_phiCNF hno_iso hwf hrep
  have hn_pos : 1 ≤ (thGraph k h).numV := by
    change 1 ≤ ternSize h * k; exact Nat.mul_pos (ternSize_pos h) (by omega)
  have hthresh_eq : thresh = Nat.find (⟨ternSize h * k + 1, lt_of_le_of_lt
      (Nat.pow_le_pow_right hn_pos (Nat.le_of_lt hpq))
      (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega))⟩ :
      ∃ m : Nat, (ternSize h * k) ^ p < m ^ q) - 1 := by
    simp [thresh, threshQ, hn_pos, hpq]
  have himb_th : B.IsThreshImbalanced thresh := by
    have h_th := (isAlphaImbalancedQ_iff_thresh (B := B) (by rw [hvars_univ.2]; exact hn_pos) hpq).mp himb
    rwa [hvars_univ.2] at h_th
  have hroot := (wellFormedDecDNNF_iff.mp hwf).1
  let P₀ := (mainstreamWalkAux hwf hrep thresh himb_th g hg_sat
    B.nodes.length TargetPath.start hroot (le_of_lt hroot)
    (by simp [TargetPath.pa, emptyPA, extendsBool_eq_true_iff])).2
  have hP0_spec := mainstreamWalkAux_spec hwf hrep thresh himb_th g hg_sat
    B.nodes.length TargetPath.start hroot (le_of_lt hroot)
    (by simp [TargetPath.pa, emptyPA, extendsBool_eq_true_iff]) (fun _ hm => by cases hm)
  let rest := (Finset.univ \ P₀.varSet).toList
  let π := P₀.varList ++ rest
  have hP0_nod : P₀.varList.Nodup := (TargetPath.invariants hwf P₀).2.2.2.2.2.1
  have hrest_nod : rest.Nodup := Finset.nodup_toList _
  have hperm : IsPermList Finset.univ π := by
    refine ⟨List.nodup_append.mpr ⟨hP0_nod, hrest_nod, fun x hx y hy hxy => ?_⟩, fun v => ?_⟩
    · subst hxy
      have hy' := Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)
      exact hy'.2 (List.mem_toFinset.mpr hx)
    · constructor
      · intro _; exact Finset.mem_univ v
      · intro _
        rw [List.mem_append]
        rw [← List.mem_toFinset]
        change v ∈ P₀.varSet ∨ v ∈ rest
        rw [Finset.mem_toList, Finset.mem_sdiff]
        by_cases hv : v ∈ P₀.varSet
        · exact Or.inl hv
        · exact Or.inr ⟨Finset.mem_univ v, hv⟩
  obtain ⟨m, hm_len, U₀, U₁, hTT, hrank⟩ :=
    lemma8_target_triple_rat hk256 hh hp hpq hh_bound hperm
  have hU0_pos : 0 < U₀.card := by
    have hpos_lhs : 0 < (q - p) * h * Nat.sqrt k := by
      have hs : 16 ≤ Nat.sqrt k := by rw [Nat.le_sqrt]; omega
      exact Nat.mul_pos (Nat.mul_pos (by omega) hh) (by omega)
    by_contra h0
    have h0' : U₀.card = 0 := by omega
    rw [h0', Nat.mul_zero] at hrank
    omega
  have hm_lt : m ≤ P₀.varList.length := by
    by_contra hm_gt
    have hm_ge : P₀.varList.length ≤ m := by omega
    have hP0_sub_pi : P₀.varSet ⊆ (π.take m).toFinset := by
      intro v hv
      dsimp only [TargetPath.varSet] at hv
      rw [List.mem_toFinset] at hv ⊢
      have htake : π.take m = P₀.varList ++ rest.take (m - P₀.varList.length) := by
        dsimp only [π]
        rw [List.take_append, List.take_of_length_le hm_ge]
      rw [htake]; exact List.mem_append_left _ hv
    obtain ⟨u₀, hu0⟩ := Finset.card_pos.mp hU0_pos
    obtain ⟨v₀, hv0, _⟩ := (hTT.2.2.2.2.1 u₀ hu0).1
    obtain ⟨C, hCU1, _, hCconn, hCcard⟩ := hTT.2.2.2.1 v₀ hv0
    have hthresh_ge1 : 1 ≤ thresh := by
      apply one_le_threshQ _ hp hpq
      change 2 ≤ ternSize h * k
      have := ternSize_pos h; nlinarith
    have hCcard2 : 2 ≤ C.card := by omega
    have hC_disj_W : Disjoint C (π.take m).toFinset :=
      Finset.disjoint_of_subset_left hCU1 hTT.2.1.symm
    have hC_disj_P0 : Disjoint C P₀.varSet :=
      Finset.disjoint_of_subset_right hP0_sub_pi hC_disj_W
    have hC_unfixed : ∀ v ∈ C, ∀ w : Fin (thGraph k h).numV,
        (thGraph k h).adj v w = true → P₀.pa w ≠ some false := by
      intro v hv w hadj hpw
      have hw_var : w ∈ P₀.varSet := by
        by_contra hnw
        have hnone := ((TargetPath.invariants hwf P₀).2.2.2.2.2.2 w).mpr hnw
        rw [hnone] at hpw; cases hpw
      have hw_W : w ∈ (π.take m).toFinset := hP0_sub_pi hw_var
      have hno := hTT.2.2.2.2.2.1 v (hCU1 hv) w hw_W
      rw [hadj] at hno; cases hno
    have hsub_u0 := (lemma5_mainstream_contains_unfixed hwf hrep hP0_spec.1 hg_sat hP0_spec.2.1
      hCconn (hthresh_eq ▸ hCcard) hCcard2 hC_disj_P0 hC_unfixed).1
    have hle := Finset.card_le_card hsub_u0
    omega
  let res := P₀.takeVarPrefix m hm_lt
  have hres := TargetPath.takeVarPrefix_spec hwf P₀ m hm_lt
  have hvar_eq : res.2.varSet = (π.take m).toFinset := by
    dsimp only [TargetPath.varSet]
    rw [hres.1]
    dsimp only [π]
    rw [List.take_append_of_le_length hm_lt]
  refine ⟨res.1, res.2, U₀, U₁, fun w hw => hP0_spec.1 w (hres.2.1 w hw), ?_, ?_, hrank⟩
  · rw [extendsBool_eq_true_iff]
    intro v b hvb
    exact (extendsBool_eq_true_iff.mp hP0_spec.2.1) v b (hres.2.2 v b hvb)
  · rw [hvar_eq]
    exact hthresh_eq ▸ hTT

end PNP.Razgon25MainstreamDNNFCore
