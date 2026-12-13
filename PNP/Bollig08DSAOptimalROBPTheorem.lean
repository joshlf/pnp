/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Bollig08DSAOptimalROBPCore

/-!
# Exact `BP1(DSA_{2^k}) = 2 * 2^k + 1` Lower Bound & Optimality Theorem (Bollig '07/'08)

This module establishes the unconditional syntactic read-once branching program (`SyntacticROBP`)
lower bound and exact complexity theorem for `dsaFn k` (`DSA_{2^k}`) from Beate Bollig, *The Optimal
Read-Once Branching Program Complexity for the Direct Storage Access Function*, ECCC Report No. 110
(2007, `https://eccc.weizmann.ac.il/report/2007/110/`) and *Information Processing Letters*
**106**(4), pp. 165–169 (2008, `https://doi.org/10.1016/j.ipl.2007.11.009`):

1. **Direct `0`-Data-Walk Inductive Tree (`[B8-G-DIRECT]`):**
   - Operates directly on `G := trimRedundant P` without invoking `completeROBP_exists`, partitioning
     the nodes of `G` into disjoint terminal sinks (`≥ 2`), address-variable branch nodes, and
     per-coordinate data-variable branch nodes (`≥ 1` per `i : Fin (2 ^ k)`).
   - **Case 1 (Live Group Data Variables):** When `addrGroup k A b` contains an untested data
     variable `dataVar k j ∉ walkVars π`, `w` cannot be a sink and must branch on an address
     variable `addrVar k a` (`a ∉ A`), essentially depending on `dataVar k j`; topological rank
     and `addrGroup` disjointness separate `w` from every other Case-1 address node.
   - **Case 2 (Exhausted Group Data Variables, `[B8-CASE2-ASTAR]`):** When all `2^{k - |A|}` data
     variables in `addrGroup k A b` appear along `π`, taking the `1`-edge of the earliest one
     `dataVar k i₁` produces `2^{k - |A|} - 1` fresh data nodes `w_j` separated from `u_j` along
     `π`, explicitly handling both untested address bits `a* ∉ A_j` (by `u_j` essential dependence)
     and intermediate address bits `a** ∈ A_j \ A_1` (via `y₀` matching `b` on `A`).
   - **Root `k = 0` Boundary (`[B8-K0-GUARD]`):** Handles `k = 0` (`n = 1`, `size = 3`) cleanly in
     the `r = 0` base case (`2 + 1 + 0 = 3`).
2. **Exact Sharp Optimality & `p. 6` Erratum Documentation (`[B8-L261-TYPO]`):**
   - Proves `bollig08_dsa_robp_lower_bound` (`2 * 2 ^ k + 1 ≤ P.size`),
     `bollig08_dsa_exact_bp1_complexity` (exact `BP1 = OBDD = 2 * 2 ^ k + 1` optimality for all
     `k : Nat`), and `bollig08_p6_l261_typo_witness` documenting the minor printed arithmetic typo
     `2 + n + 2^k - 1 = 2n - 1` on p. 6 of `TR07-110` (vs. the true `2n + 1`).
-/

set_option autoImplicit false

namespace PNP.Bollig08DSAOptimalROBPTheorem

open scoped BigOperators
open PNP.SavickySielingRestrictedBPModelCore
open PNP.Bollig08DSAOptimalROBPCore

/-! ## Section 1: Semantic Walk Helpers & Essential Dependence -/

/-- Node `u` of `P` essentially depends on variable `v` if some assignment `x` flips `P.evalFrom`
at `u` when `x v` is negated. -/
def EssentiallyDependsOn {n : Nat} (P : DetBP n) (u : Nat) (hu : u < P.nodes.length)
    (v : Fin n) : Prop :=
  ∃ x : Fin n → Bool,
    P.evalFrom x u hu ≠ P.evalFrom (Function.update x v (!(x v))) u hu

/-- `P.evalFrom` is invariant under changing node-bounds proofs. -/
theorem evalFrom_proof_irrel {n : Nat} (P : DetBP n) (x : Fin n → Bool) (u : Nat)
    (hu₁ hu₂ : u < P.nodes.length) :
    P.evalFrom x u hu₁ = P.evalFrom x u hu₂ := by
  cases Subsingleton.elim hu₁ hu₂
  rfl

/-- `EssentiallyDependsOn` is invariant under changing node-bounds proofs. -/
theorem essentiallyDependsOn_proof_irrel {n : Nat} (P : DetBP n) (u : Nat)
    (hu₁ hu₂ : u < P.nodes.length) (v : Fin n) :
    EssentiallyDependsOn P u hu₁ v ↔ EssentiallyDependsOn P u hu₂ v := by
  cases Subsingleton.elim hu₁ hu₂
  rfl

private theorem evalFrom_congr {n : Nat} (P : DetBP n) (x : Fin n → Bool) {u w : Nat}
    (h : u = w) (hu : u < P.nodes.length) (hw : w < P.nodes.length) :
    P.evalFrom x u hu = P.evalFrom x w hw := by
  subst h
  exact evalFrom_proof_irrel P x u hu hw

private theorem essentiallyDependsOn_congr {n : Nat} (P : DetBP n) {u w : Nat}
    (h : u = w) (hu : u < P.nodes.length) (hw : w < P.nodes.length) (v : Fin n) :
    EssentiallyDependsOn P u hu v ↔ EssentiallyDependsOn P w hw v := by
  subst h
  exact essentiallyDependsOn_proof_irrel P u hu hw v

private theorem dataVar_not_lt (k : Nat) (i : Fin (2 ^ k)) : ¬ (dataVar k i).1 < k := by
  simp [dataVar]

/-- In a `SyntacticROBP`, if `x` and `y` agree outside `walkVars p` along a walk `start ~> u`,
then `evalFrom x u = evalFrom y u`. -/
theorem evalFrom_eq_of_agree_outside_walkVars {n : Nat} (P : SyntacticROBP n)
    {u : Nat} {p : List (Nat × Fin n × Bool)} (hw : P.toDetBP.Walk P.toDetBP.start u p)
    {x y : Fin n → Bool} (hag : ∀ i : Fin n, i ∉ DetBP.walkVars p → x i = y i) :
    P.toDetBP.evalFrom x u hw.dst_lt = P.toDetBP.evalFrom y u hw.dst_lt := by
  let q := P.toDetBP.compWalk x u hw.dst_lt
  have hq := P.toDetBP.compWalk_spec x u hw.dst_lt
  have hro := P.readOnce _ (p ++ q) (hw.append hq.1)
  rw [DetBP.walk_readOnce_append_iff] at hro
  have hqy : DetBP.WalkConsistent y q := by
    refine DetBP.walk_agree_prefix hq.1 hq.2.1 fun i hi => ?_
    exact hag i (Finset.disjoint_right.mp hro.2.2 hi)
  have hx := DetBP.evalFrom_eq_of_walk hq.1 hq.2.1
  have hy := DetBP.evalFrom_eq_of_walk hq.1 hqy
  rcases hq.2.2.2 with ⟨b, hsk, _⟩
  have hbx := P.toDetBP.evalFrom_sink? x hq.1.dst_lt hsk
  have hby := P.toDetBP.evalFrom_sink? y hq.1.dst_lt hsk
  exact hx.trans (hbx.trans (hby.symm.trans hy.symm))

/-- A reachable node `u` cannot essentially depend on any variable already queried on a walk
`start ~> u`. -/
theorem not_essentiallyDependsOn_of_mem_walkVars {n : Nat} (P : SyntacticROBP n)
    {u : Nat} {p : List (Nat × Fin n × Bool)} (hw : P.toDetBP.Walk P.toDetBP.start u p)
    {v : Fin n} (hv : v ∈ DetBP.walkVars p) :
    ¬ EssentiallyDependsOn P.toDetBP u hw.dst_lt v := by
  intro ⟨x, hx⟩
  apply hx
  refine evalFrom_eq_of_agree_outside_walkVars P hw fun i hi => ?_
  have hne : i ≠ v := fun heq => hi (heq ▸ hv)
  simp [Function.update, hne]

/-- Construct an assignment matching walk `p` by overriding `base` on the variables of `p`. -/
def overrideWalk {n : Nat} : List (Nat × Fin n × Bool) → (Fin n → Bool) → Fin n → Bool
  | [], base => base
  | s :: rest, base => Function.update (overrideWalk rest base) s.2.1 s.2.2

/-- Outside `walkVars p`, `overrideWalk p base` agrees with `base`. -/
theorem overrideWalk_eq_of_not_mem {n : Nat} :
    ∀ (p : List (Nat × Fin n × Bool)) (base : Fin n → Bool) {i : Fin n},
      i ∉ DetBP.walkVars p → overrideWalk p base i = base i
  | [], _, _, _ => rfl
  | s :: rest, base, i, hi => by
      have hne : i ≠ s.2.1 := fun heq => hi (DetBP.mem_walkVars_iff.mpr ⟨s, List.mem_cons_self, heq.symm⟩)
      have hnot : i ∉ DetBP.walkVars rest := fun hm => by
        obtain ⟨t, ht, htv⟩ := DetBP.mem_walkVars_iff.mp hm
        exact hi (DetBP.mem_walkVars_iff.mpr ⟨t, List.mem_cons_of_mem s ht, htv⟩)
      simp only [overrideWalk, Function.update, hne, ↓reduceDIte]
      exact overrideWalk_eq_of_not_mem rest base hnot

/-- When `p` queries each variable at most once, `overrideWalk p base` is consistent with `p`. -/
theorem overrideWalk_consistent {n : Nat} :
    ∀ (p : List (Nat × Fin n × Bool)) (base : Fin n → Bool),
      (p.map (fun s => s.2.1)).Nodup → DetBP.WalkConsistent (overrideWalk p base) p
  | [], _, _ => fun _ hm => by cases hm
  | s :: rest, base, hnd => by
      rw [List.map_cons, List.nodup_cons] at hnd
      have ih := overrideWalk_consistent rest base hnd.2
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · simp [overrideWalk]
      · have hne : t.2.1 ≠ s.2.1 := by
          intro heq
          apply hnd.1
          rw [← heq, List.mem_map]
          exact ⟨t, ht', rfl⟩
        simp only [overrideWalk, Function.update, hne, ↓reduceDIte]
        exact ih t ht'

/-- If `base₁` and `base₂` agree everywhere except `z` and `p` is read-once, then
`overrideWalk p base₁` and `overrideWalk p base₂` still agree everywhere except `z`. -/
theorem overrideWalk_eq_of_ne {n : Nat} :
    ∀ (p : List (Nat × Fin n × Bool)) (base₁ base₂ : Fin n → Bool) (z : Fin n),
      (∀ i : Fin n, i ≠ z → base₁ i = base₂ i) →
      ∀ i : Fin n, i ≠ z → overrideWalk p base₁ i = overrideWalk p base₂ i
  | [], base₁, base₂, _, h, i, hi => h i hi
  | s :: rest, base₁, base₂, z, h, i, hi => by
      by_cases his : i = s.2.1
      · subst his; simp [overrideWalk]
      · simp only [overrideWalk, Function.update, his, ↓reduceDIte]
        exact overrideWalk_eq_of_ne rest base₁ base₂ z h i hi

/-- Splitting a list at the earliest step querying `v`. -/
theorem exists_earliest_step_with_var {n : Nat} (v : Fin n) :
    ∀ (l : List (Nat × Fin n × Bool)), v ∈ DetBP.walkVars l →
      ∃ (pref : List (Nat × Fin n × Bool)) (s : Nat × Fin n × Bool)
        (suf : List (Nat × Fin n × Bool)),
        l = pref ++ s :: suf ∧ s.2.1 = v ∧ v ∉ DetBP.walkVars pref
  | [], hv => by simp [DetBP.walkVars] at hv
  | s :: rest, hv => by
      by_cases hsv : s.2.1 = v
      · exact ⟨[], s, rest, rfl, hsv, by simp [DetBP.walkVars]⟩
      · have hrest : v ∈ DetBP.walkVars rest := by
          obtain ⟨t, ht, htv⟩ := DetBP.mem_walkVars_iff.mp hv
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact absurd htv hsv
          · exact DetBP.mem_walkVars_iff.mpr ⟨t, ht', htv⟩
        obtain ⟨pref, s', suf, hl, hs', hnot⟩ := exists_earliest_step_with_var v rest hrest
        refine ⟨s :: pref, s', suf, by simp [hl], hs', ?_⟩
        intro hm
        obtain ⟨t, ht, htv⟩ := DetBP.mem_walkVars_iff.mp hm
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact hsv htv
        · exact hnot (DetBP.mem_walkVars_iff.mpr ⟨t, ht', htv⟩)

/-- Splitting `Walk u dst (pref ++ s :: suf)` at `pref` yields the branch node `s.1`. -/
theorem walk_split_step {n : Nat} {P : DetBP n} {u dst : Nat}
    {pref : List (Nat × Fin n × Bool)} {s : Nat × Fin n × Bool} {suf : List (Nat × Fin n × Bool)}
    (hw : P.Walk u dst (pref ++ s :: suf)) :
    ∃ (w : Nat),
      P.Walk u w pref ∧ P.Walk w dst (s :: suf) ∧ s.1 = w ∧
      ∃ (hw_lt : w < P.nodes.length) (lo hi : Nat),
        P.nodes[w] = .branch s.2.1 lo hi := by
  have hk : pref.length ≤ (pref ++ s :: suf).length := by simp
  obtain ⟨w, hw1, hw2⟩ := hw.split_at hk
  have htk : (pref ++ s :: suf).take pref.length = pref := by simp
  have hdr : (pref ++ s :: suf).drop pref.length = s :: suf := by simp
  rw [htk] at hw1
  rw [hdr] at hw2
  have hw2_copy := hw2
  rcases hw2 with ⟨hs1, hw_lt, lo, hi, hbr, _⟩
  exact ⟨w, hw1, hw2_copy, hs1, hw_lt, lo, hi, hbr⟩

/-- If `x₀, x₁` differ only at `v` and `P.eval x₀ ≠ P.eval x₁`, any consistent prefix `start ~> u`
not querying `v` must have a branch node `w` labeled `v` along `compWalk P x₀ u`. -/
theorem exists_branch_on_compWalk {n : Nat} (P : SyntacticROBP n)
    {x₀ x₁ : Fin n → Bool} {v : Fin n}
    (hdiff : ∀ i : Fin n, i ≠ v → x₀ i = x₁ i)
    (hne : P.eval x₀ ≠ P.eval x₁)
    {u : Nat} {p : List (Nat × Fin n × Bool)}
    (hw : P.toDetBP.Walk P.toDetBP.start u p)
    (hc : DetBP.WalkConsistent x₀ p)
    (hv_not : v ∉ DetBP.walkVars p) :
    ∃ (w : Nat) (ρ : List (Nat × Fin n × Bool)),
      P.toDetBP.Walk u w ρ ∧
      DetBP.WalkConsistent x₀ ρ ∧
      v ∉ DetBP.walkVars ρ ∧
      ∃ (hw_lt : w < P.toDetBP.nodes.length) (lo hi : Nat),
        P.toDetBP.nodes[w] = .branch v lo hi := by
  let cw := P.toDetBP.compWalk x₀ u hw.dst_lt
  have hcw := P.toDetBP.compWalk_spec x₀ u hw.dst_lt
  have hv_cw : v ∈ DetBP.walkVars cw := by
    by_contra hnot
    have hc1 : DetBP.WalkConsistent x₁ p :=
      DetBP.walk_agree_prefix hw hc fun i hi => hdiff i fun heq => hv_not (heq ▸ hi)
    have hc2 : DetBP.WalkConsistent x₁ cw :=
      DetBP.walk_agree_prefix hcw.1 hcw.2.1 fun i hi => hdiff i fun heq => hnot (heq ▸ hi)
    have hfull := hw.append hcw.1
    have hcons : DetBP.WalkConsistent x₁ (p ++ cw) :=
      DetBP.walkConsistent_append.mpr ⟨hc1, hc2⟩
    have hev1 := DetBP.evalFrom_eq_of_walk hfull hcons
    rcases hcw.2.2.2 with ⟨b, hsk, hbx⟩
    have hbs := P.toDetBP.evalFrom_sink? x₁ hfull.dst_lt hsk
    have hbx0 := P.toDetBP.evalFrom_eq_of_walk hw hc
    have heval0 : P.eval x₀ = b := hbx0.trans hbx
    have heval1 : P.eval x₁ = b := hev1.trans hbs
    exact hne (heval0.trans heval1.symm)
  obtain ⟨pref, s, suf, hcw_eq, hsv, hv_pref⟩ := exists_earliest_step_with_var v cw hv_cw
  have hcw' : P.toDetBP.Walk u (P.toDetBP.compSink x₀ u hw.dst_lt) (pref ++ s :: suf) := by
    rw [← hcw_eq]; exact hcw.1
  obtain ⟨w, hw_pref, _, _, hw_lt, lo, hi, hbr⟩ := walk_split_step hcw'
  have hc_pref : DetBP.WalkConsistent x₀ pref := by
    intro t ht
    apply hcw.2.1
    change t ∈ cw
    rw [hcw_eq]
    exact List.mem_append.mpr (Or.inl ht)
  rw [hsv] at hbr
  exact ⟨w, pref, hw_pref, hc_pref, hv_pref, hw_lt, lo, hi, hbr⟩

/-! ## Section 2: Node Partition, `2` Sinks, & `2^k` Base Data Nodes -/

/-- Terminal sink node indices of `P : DetBP n`. -/
def sinkNodes {n : Nat} (P : DetBP n) : Finset Nat :=
  (Finset.range P.size).filter fun u =>
    ((match P.nodes[u]? with
      | some (.sink _) => true
      | _ => false) : Bool) = true

/-- Address-variable branch node indices of `P : DetBP (k + 2 ^ k)`. -/
def addrNodes (k : Nat) (P : DetBP (k + 2 ^ k)) : Finset Nat :=
  (Finset.range P.size).filter fun u =>
    ((match P.nodes[u]? with
      | some (.branch v _ _) => decide (v.1 < k)
      | _ => false) : Bool) = true

/-- Branch node indices of `P : DetBP (k + 2 ^ k)` labeled by data variable `dataVar k i`. -/
def dataNodes (k : Nat) (P : DetBP (k + 2 ^ k)) (i : Fin (2 ^ k)) : Finset Nat :=
  (Finset.range P.size).filter fun u =>
    ((match P.nodes[u]? with
      | some (.branch v _ _) => decide (v = dataVar k i)
      | _ => false) : Bool) = true

/-- Membership characterization of `sinkNodes`. -/
theorem mem_sinkNodes_iff {n : Nat} {P : DetBP n} {u : Nat} :
    u ∈ sinkNodes P ↔ u < P.size ∧ P.IsSink u := by
  simp only [sinkNodes, Finset.mem_filter, Finset.mem_range, DetBP.IsSink]
  constructor
  · rintro ⟨hlt, hm⟩
    refine ⟨hlt, ?_⟩
    cases hnd : P.nodes[u]? with
    | none => rw [hnd] at hm; cases hm
    | some nd =>
        cases nd with
        | sink b => exact ⟨b, rfl⟩
        | branch _ _ _ => rw [hnd] at hm; cases hm
  · rintro ⟨hlt, b, hb⟩
    refine ⟨hlt, ?_⟩
    rw [hb]

/-- Membership characterization of `addrNodes`. -/
theorem mem_addrNodes_iff {k : Nat} {P : DetBP (k + 2 ^ k)} {u : Nat} :
    u ∈ addrNodes k P ↔ u < P.size ∧ ∃ v lo hi, P.nodes[u]? = some (.branch v lo hi) ∧ v.1 < k := by
  simp only [addrNodes, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hlt, hm⟩
    cases hnd : P.nodes[u]? with
    | none => rw [hnd] at hm; cases hm
    | some nd =>
        cases nd with
        | sink _ => rw [hnd] at hm; cases hm
        | branch v lo hi =>
            rw [hnd] at hm
            exact ⟨hlt, v, lo, hi, rfl, decide_eq_true_eq.mp hm⟩
  · rintro ⟨hlt, v, lo, hi, hnd, hvk⟩
    refine ⟨hlt, ?_⟩
    rw [hnd]
    exact decide_eq_true_eq.mpr hvk

/-- Membership characterization of `dataNodes`. -/
theorem mem_dataNodes_iff {k : Nat} {P : DetBP (k + 2 ^ k)} {i : Fin (2 ^ k)} {u : Nat} :
    u ∈ dataNodes k P i ↔ u < P.size ∧ ∃ lo hi, P.nodes[u]? = some (.branch (dataVar k i) lo hi) := by
  simp only [dataNodes, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hlt, hm⟩
    cases hnd : P.nodes[u]? with
    | none => rw [hnd] at hm; cases hm
    | some nd =>
        cases nd with
        | sink _ => rw [hnd] at hm; cases hm
        | branch v lo hi =>
            rw [hnd] at hm
            have hv : v = dataVar k i := decide_eq_true_eq.mp hm
            subst hv
            exact ⟨hlt, lo, hi, rfl⟩
  · rintro ⟨hlt, lo, hi, hnd⟩
    refine ⟨hlt, ?_⟩
    rw [hnd]
    exact decide_eq_true_eq.mpr rfl

/-- Total node count bounds the sum of sink, address, and per-coordinate data node counts. -/
theorem card_partition_le_size (k : Nat) (P : DetBP (k + 2 ^ k)) :
    (sinkNodes P).card + (addrNodes k P).card +
      ∑ i : Fin (2 ^ k), (dataNodes k P i).card ≤ P.size := by
  have hdisj_sa : Disjoint (sinkNodes P) (addrNodes k P) := by
    rw [Finset.disjoint_left]
    intro u hs ha
    obtain ⟨_, b, hb⟩ := (mem_sinkNodes_iff.mp hs)
    obtain ⟨_, v, lo, hi, hbr, _⟩ := (mem_addrNodes_iff.mp ha)
    rw [hb] at hbr
    cases hbr
  have hdisj_sd : ∀ i : Fin (2 ^ k), Disjoint (sinkNodes P) (dataNodes k P i) := by
    intro i
    rw [Finset.disjoint_left]
    intro u hs hd
    obtain ⟨_, b, hb⟩ := (mem_sinkNodes_iff.mp hs)
    obtain ⟨_, lo, hi, hbr⟩ := (mem_dataNodes_iff.mp hd)
    rw [hb] at hbr
    cases hbr
  have hdisj_ad : ∀ i : Fin (2 ^ k), Disjoint (addrNodes k P) (dataNodes k P i) := by
    intro i
    rw [Finset.disjoint_left]
    intro u ha hd
    obtain ⟨_, v, lo, hi, hbr1, hvk⟩ := (mem_addrNodes_iff.mp ha)
    obtain ⟨_, lo', hi', hbr2⟩ := (mem_dataNodes_iff.mp hd)
    rw [hbr1] at hbr2
    injection hbr2 with hnd
    injection hnd with hv _ _
    rw [hv] at hvk
    simp [dataVar] at hvk
  have hdisj_dd :
      Pairwise (fun i j : Fin (2 ^ k) => Disjoint (dataNodes k P i) (dataNodes k P j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro u hi hj
    obtain ⟨_, lo1, hi1, hbr1⟩ := (mem_dataNodes_iff.mp hi)
    obtain ⟨_, lo2, hi2, hbr2⟩ := (mem_dataNodes_iff.mp hj)
    rw [hbr1] at hbr2
    injection hbr2 with hnd
    injection hnd with hv _ _
    exact hij (dataVar_inj k hv)
  have hdisj_sa_d : Disjoint (sinkNodes P ∪ addrNodes k P)
      (Finset.univ.biUnion (fun i : Fin (2 ^ k) => dataNodes k P i)) := by
    rw [Finset.disjoint_left]
    intro u hsa hd
    rw [Finset.mem_biUnion] at hd
    rcases hd with ⟨i, _, hi⟩
    rcases Finset.mem_union.mp hsa with hs | ha
    · exact Finset.disjoint_left.mp (hdisj_sd i) hs hi
    · exact Finset.disjoint_left.mp (hdisj_ad i) ha hi
  have hsub : (sinkNodes P ∪ addrNodes k P) ∪
      Finset.univ.biUnion (fun i : Fin (2 ^ k) => dataNodes k P i) ⊆ Finset.range P.size := by
    intro u hu
    rcases Finset.mem_union.mp hu with hsa | hd
    · rcases Finset.mem_union.mp hsa with hs | ha
      · exact (Finset.mem_filter.mp hs).1
      · exact (Finset.mem_filter.mp ha).1
    · rw [Finset.mem_biUnion] at hd
      rcases hd with ⟨i, _, hi⟩
      exact (Finset.mem_filter.mp hi).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj_sa_d,
    Finset.card_union_of_disjoint hdisj_sa,
    Finset.card_biUnion (fun i _ j _ hij => hdisj_dd hij),
    Finset.card_range] at hcard
  exact hcard

/-- Every branching program computing `dsaFn k` contains at least `2` distinct sink nodes. -/
theorem two_sinks_of_dsa (k : Nat) (P : SyntacticROBP (k + 2 ^ k))
    (hP : ∀ x : Fin (k + 2 ^ k) → Bool, P.eval x = dsaFn k x) :
    2 ≤ (sinkNodes P.toDetBP).card := by
  let x0 : Fin (k + 2 ^ k) → Bool := fun _ => false
  let x1 : Fin (k + 2 ^ k) → Bool := fun _ => true
  have hs0 := P.toDetBP.compWalk_spec x0 P.toDetBP.start P.toDetBP.start_lt
  have hs1 := P.toDetBP.compWalk_spec x1 P.toDetBP.start P.toDetBP.start_lt
  let s0 := P.toDetBP.compSink x0 P.toDetBP.start P.toDetBP.start_lt
  let s1 := P.toDetBP.compSink x1 P.toDetBP.start P.toDetBP.start_lt
  rcases hs0.2.2.2 with ⟨b0, hsk0, hev0⟩
  rcases hs1.2.2.2 with ⟨b1, hsk1, hev1⟩
  have hne : s0 ≠ s1 := by
    intro heq
    have hd0 : P.eval x0 = false := by rw [hP]; rfl
    have hd1 : P.eval x1 = true := by rw [hP]; rfl
    have hb0 : b0 = false := hev0.symm.trans hd0
    have hb1 : b1 = true := hev1.symm.trans hd1
    change P.toDetBP.nodes[s0]? = some (.sink b0) at hsk0
    change P.toDetBP.nodes[s1]? = some (.sink b1) at hsk1
    rw [heq, hsk1] at hsk0
    injection hsk0 with hnd
    injection hnd with hbb
    rw [hb0, hb1] at hbb
    cases hbb
  have hm0 : s0 ∈ sinkNodes P.toDetBP :=
    mem_sinkNodes_iff.mpr ⟨hs0.1.dst_lt, hs0.2.2.1⟩
  have hm1 : s1 ∈ sinkNodes P.toDetBP :=
    mem_sinkNodes_iff.mpr ⟨hs1.1.dst_lt, hs1.2.2.1⟩
  have hsub : {s0, s1} ⊆ sinkNodes P.toDetBP := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact hm0
    · rw [Finset.mem_singleton.mp hs']; exact hm1
  have hcard : ({s0, s1} : Finset Nat).card = 2 := Finset.card_pair hne
  exact hcard.symm.trans_le (Finset.card_le_card hsub)

/-- Every `SyntacticROBP` computing `dsaFn k` contains at least one branch node labeled `dataVar k i`
for each `i : Fin (2 ^ k)`. -/
theorem one_dataNode_of_dsa (k : Nat) (P : SyntacticROBP (k + 2 ^ k))
    (hP : ∀ x : Fin (k + 2 ^ k) → Bool, P.eval x = dsaFn k x) (i : Fin (2 ^ k)) :
    1 ≤ (dataNodes k P.toDetBP i).card := by
  let x0 : Fin (k + 2 ^ k) → Bool := fun v =>
    if h : v.1 < k then binBit k i ⟨v.1, h⟩ else false
  let x1 : Fin (k + 2 ^ k) → Bool := Function.update x0 (dataVar k i) true
  have hdiff : ∀ v : Fin (k + 2 ^ k), v ≠ dataVar k i → x0 v = x1 v := by
    intro v hne
    simp [x1, hne]
  have ha0 : ∀ j : Fin k, x0 (addrVar k j) = binBit k i j := by
    intro j
    simp [x0, addrVar, j.isLt]
  have ha1 : ∀ j : Fin k, x1 (addrVar k j) = binBit k i j := by
    intro j
    rw [← hdiff (addrVar k j) (addrVar_ne_dataVar k j i)]
    exact ha0 j
  have hev0 : P.eval x0 = false := by
    rw [hP, dsaFn_eq_of_addr k ha0]
    simp [x0, dataVar]
  have hev1 : P.eval x1 = true := by
    rw [hP, dsaFn_eq_of_addr k ha1]
    simp [x1]
  have hne : P.eval x0 ≠ P.eval x1 := by rw [hev0, hev1]; decide
  have hw0 : P.toDetBP.Walk P.toDetBP.start P.toDetBP.start [] := ⟨rfl, P.toDetBP.start_lt⟩
  obtain ⟨w, _, _, _, _, hw_lt, lo, hi, hbr⟩ :=
    exists_branch_on_compWalk P hdiff hne hw0 (fun _ hm => by simp at hm)
      (by simp [DetBP.walkVars])
  exact Finset.card_pos.mpr ⟨w, mem_dataNodes_iff.mpr
    ⟨hw_lt, lo, hi, (List.getElem?_eq_getElem hw_lt).trans (congrArg some hbr)⟩⟩

/-! ## Section 3: `G`-Direct `0`-Data-Walk Tree (`[B8-G-DIRECT]`, `[B8-CASE2-ASTAR]`, `[B8-K0-GUARD]`) -/

/-- Starting at `u`, take the `0`-edge (`false`) at every data-variable branch node until reaching
either a sink or an address-variable branch node. Returns `(w, δ)`. -/
def zeroDataWalkAux (k : Nat) (P : DetBP (k + 2 ^ k)) (u : Nat)
    (hu : u < P.nodes.length) : Nat × List (Nat × Fin (k + 2 ^ k) × Bool) :=
  match hnd : P.nodes[u] with
  | .sink _ => (u, [])
  | .branch v lo hi =>
      if hv : v.1 < k then
        (u, [])
      else
        have hch := P.children_lt u hu v lo hi hnd
        have hrk := P.rank_lt u hu v lo hi hnd
        have _hrm1 := P.rank_le_maxRank hch.1
        let recRes := zeroDataWalkAux k P lo hch.1
        (recRes.1, (u, v, false) :: recRes.2)
termination_by P.maxRank - P.rank u
decreasing_by
  omega

/-- Complete specification of `zeroDataWalkAux`:
1. `P.Walk u (res.1) (res.2)`,
2. Every step in `res.2` queries a data variable (`k ≤ s.2.1.1`) along its `0`-edge (`false`),
3. The endpoint `res.1` is either a sink or an address-variable branch node (`v.1 < k`). -/
theorem zeroDataWalkAux_spec (k : Nat) (P : DetBP (k + 2 ^ k)) (u : Nat)
    (hu : u < P.nodes.length) :
    let res := zeroDataWalkAux k P u hu
    P.Walk u res.1 res.2 ∧
    (∀ s ∈ res.2, (∃ i : Fin (2 ^ k), s.2.1 = dataVar k i) ∧ s.2.2 = false) ∧
    (∀ v lo hi, P.nodes[res.1]? = some (.branch v lo hi) → v.1 < k) := by
  match hnd : P.nodes[u] with
  | .sink b =>
      have hres : zeroDataWalkAux k P u hu = (u, []) := by
        rw [zeroDataWalkAux]; split <;> [rfl; next heq => rw [hnd] at heq; cases heq]
      rw [hres]
      refine ⟨⟨rfl, hu⟩, (fun _ hm => by cases hm), fun v lo hi hbr => ?_⟩
      rw [List.getElem?_eq_getElem hu, hnd] at hbr
      cases hbr
  | .branch v lo hi =>
      have hch := P.children_lt u hu v lo hi hnd
      have hrk := P.rank_lt u hu v lo hi hnd
      have _hrm1 := P.rank_le_maxRank hch.1
      have hres : zeroDataWalkAux k P u hu =
          if hv : v.1 < k then (u, [])
          else
            let recRes := zeroDataWalkAux k P lo hch.1
            (recRes.1, (u, v, false) :: recRes.2) := by
        conv_lhs => rw [zeroDataWalkAux]
        split
        · next heq => rw [hnd] at heq; cases heq
        · next v' lo' hi' heq =>
            rw [hnd] at heq; injection heq with hv' hlo' hhi'; subst hv' hlo' hhi'; rfl
      rw [hres]
      by_cases hv : v.1 < k
      · simp only [hv, ↓reduceDIte]
        refine ⟨⟨rfl, hu⟩, (fun _ hm => by cases hm), fun v' lo' hi' hbr => ?_⟩
        rw [List.getElem?_eq_getElem hu, hnd] at hbr
        injection hbr with hnd'
        injection hnd' with hv' _ _
        exact hv' ▸ hv
      · simp only [hv, ↓reduceDIte]
        have ih := zeroDataWalkAux_spec k P lo hch.1
        refine ⟨⟨rfl, hu, lo, hi, hnd, ih.1⟩, fun s hs => ?_, ih.2.2⟩
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact ⟨⟨⟨v.1 - k, by omega⟩, Fin.ext (by simp [dataVar]; omega)⟩, rfl⟩
        · exact ih.2.1 s hs'
termination_by P.maxRank - P.rank u
decreasing_by
  omega

/-- Set of data indices `i : Fin (2 ^ k)` whose binary representations match `b` on `A`. -/
def addrGroup (k : Nat) (A : Finset (Fin k)) (b : Fin k → Bool) : Finset (Fin (2 ^ k)) :=
  Finset.univ.filter fun i => ∀ a ∈ A, binBit k i a = b a

/-- Cardinality of `addrGroup k A b` equals `2 ^ (k - A.card)`. -/
theorem addrGroup_card (k : Nat) (A : Finset (Fin k)) (b : Fin k → Bool) :
    (addrGroup k A b).card = 2 ^ (k - A.card) := by
  let S := {i : Fin (2 ^ k) // ∀ a ∈ A, binBit k i a = b a}
  have hcard_coe : (addrGroup k A b).card = Fintype.card S := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquivRight ?_)
    intro i
    simp [addrGroup]
  let e : S ≃ ({a : Fin k // a ∉ A} → Bool) :=
    { toFun := fun i a => binBit k i.1 a.1
      invFun := fun g =>
        ⟨(finBitsEquiv k).symm (fun a => if h : a ∈ A then b a else g ⟨a, h⟩), by
          intro a ha
          have hinv : binBit k ((finBitsEquiv k).symm
              (fun a => if h : a ∈ A then b a else g ⟨a, h⟩)) =
              (fun a => if h : a ∈ A then b a else g ⟨a, h⟩) :=
            (finBitsEquiv k).apply_symm_apply _
          have hpt := congrFun hinv a
          simpa [ha] using hpt⟩
      left_inv := fun i => by
        ext1
        apply (finBitsEquiv k).injective
        change (finBitsEquiv k) ((finBitsEquiv k).symm _) = binBit k i.1
        rw [(finBitsEquiv k).apply_symm_apply]
        ext a
        by_cases ha : a ∈ A
        · simp [ha, (i.2 a ha).symm]
        · simp [ha]
      right_inv := fun g => by
        ext ⟨a, ha⟩
        change ((finBitsEquiv k) ((finBitsEquiv k).symm _)) a = g ⟨a, ha⟩
        rw [(finBitsEquiv k).apply_symm_apply]
        simp [ha] }
  rw [hcard_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]

/-- Splitting `addrGroup k A b` along a fresh coordinate `a ∉ A` yields two disjoint subgroups. -/
theorem addrGroup_split {k : Nat} {A : Finset (Fin k)} {b : Fin k → Bool} {a : Fin k}
    (ha : a ∉ A) :
    addrGroup k (insert a A) (Function.update b a false) ⊆ addrGroup k A b ∧
    addrGroup k (insert a A) (Function.update b a true) ⊆ addrGroup k A b ∧
    Disjoint (addrGroup k (insert a A) (Function.update b a false))
      (addrGroup k (insert a A) (Function.update b a true)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    simp only [addrGroup, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro a' ha'
    have hne : a' ≠ a := fun h => ha (h ▸ ha')
    simpa [Function.update, hne] using hi a' (Finset.mem_insert_of_mem ha')
  · intro i hi
    simp only [addrGroup, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro a' ha'
    have hne : a' ≠ a := fun h => ha (h ▸ ha')
    simpa [Function.update, hne] using hi a' (Finset.mem_insert_of_mem ha')
  · rw [Finset.disjoint_left]
    intro i h0 h1
    simp only [addrGroup, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    have hf := h0 a (Finset.mem_insert_self a A)
    have ht := h1 a (Finset.mem_insert_self a A)
    simp only [Function.update_self] at hf ht
    rw [hf] at ht
    cases ht

/-- Invariant for nodes along the `G`-direct `0`-data-walk inductive tree (`[B8-G-DIRECT]`). -/
structure ZeroDataWalkInv {k : Nat} (G : SyntacticROBP (k + 2 ^ k))
    (w : Nat) (π : List (Nat × Fin (k + 2 ^ k) × Bool))
    (A : Finset (Fin k)) (b : Fin k → Bool) : Prop where
  -- Valid directed walk in `G` from `G.start` to `w`.
  walk : G.toDetBP.Walk G.toDetBP.start w π
  -- Every address step along `π` belongs to `A` matching `b`; every data step takes `false`.
  steps : ∀ s ∈ π,
    (∃ a ∈ A, s.2.1 = addrVar k a ∧ s.2.2 = b a) ∨
    (∃ i : Fin (2 ^ k), s.2.1 = dataVar k i ∧ s.2.2 = false)
  -- Every coordinate in `A` is tested along `π`.
  addr_mem : ∀ a ∈ A, addrVar k a ∈ DetBP.walkVars π
  -- Endpoint `w` is either a sink or an address-variable branch node.
  stopped : ∀ v lo hi, G.toDetBP.nodes[w]? = some (.branch v lo hi) → v.1 < k

private theorem zeroDataWalkInv_addr_eq {k : Nat} {G : SyntacticROBP (k + 2 ^ k)}
    {w : Nat} {π : List (Nat × Fin (k + 2 ^ k) × Bool)} {A : Finset (Fin k)} {b : Fin k → Bool}
    (hinv : ZeroDataWalkInv G w π A b) {x : Fin (k + 2 ^ k) → Bool}
    (hx : DetBP.WalkConsistent x π) {a : Fin k} (ha : a ∈ A) :
    x (addrVar k a) = b a := by
  obtain ⟨s, hs, hsv⟩ := DetBP.mem_walkVars_iff.mp (hinv.addr_mem a ha)
  rcases hinv.steps s hs with ⟨a', _, hsa, hsb⟩ | ⟨i, hsd, _⟩
  · have haa : a' = a := addrVar_inj k (hsa.symm.trans hsv)
    subst haa
    rw [← hsa, hx s hs, hsb]
  · exact absurd (hsd.symm.trans hsv) (addrVar_ne_dataVar k a i).symm

private theorem zeroDataWalkInv_consistent_of {k : Nat} {G : SyntacticROBP (k + 2 ^ k)}
    {w : Nat} {π : List (Nat × Fin (k + 2 ^ k) × Bool)} {A : Finset (Fin k)} {b : Fin k → Bool}
    (hinv : ZeroDataWalkInv G w π A b) {x : Fin (k + 2 ^ k) → Bool}
    (haddr : ∀ a ∈ A, x (addrVar k a) = b a)
    (hdata : ∀ i : Fin (2 ^ k), dataVar k i ∈ DetBP.walkVars π → x (dataVar k i) = false) :
    DetBP.WalkConsistent x π := by
  intro s hs
  rcases hinv.steps s hs with ⟨a, ha, hsa, hsb⟩ | ⟨i, hsd, hsf⟩
  · rw [hsa, haddr a ha, hsb]
  · have hm : dataVar k i ∈ DetBP.walkVars π := DetBP.mem_walkVars_iff.mpr ⟨s, hs, hsd⟩
    rw [hsd, hdata i hm, hsf]

/-- Any node `w` reached by a `0`-data-walk invariant `(A, b)` cannot essentially depend on
any data variable outside `addrGroup k A b`. -/
theorem not_essentiallyDependsOn_outside_addrGroup {k : Nat} {G : SyntacticROBP (k + 2 ^ k)}
    (hG : ∀ x : Fin (k + 2 ^ k) → Bool, G.eval x = dsaFn k x)
    {w : Nat} {π : List (Nat × Fin (k + 2 ^ k) × Bool)} {A : Finset (Fin k)} {b : Fin k → Bool}
    (hinv : ZeroDataWalkInv G w π A b) {j : Fin (2 ^ k)} (hj : j ∉ addrGroup k A b) :
    ¬ EssentiallyDependsOn G.toDetBP w hinv.walk.dst_lt (dataVar k j) := by
  intro ⟨x, hx⟩
  apply hx
  let x' := Function.update x (dataVar k j) (!(x (dataVar k j)))
  let y := overrideWalk π x
  let y' := overrideWalk π x'
  have hro := G.readOnce w π hinv.walk
  have hcy : DetBP.WalkConsistent y π := overrideWalk_consistent π x hro
  have hcy' : DetBP.WalkConsistent y' π := overrideWalk_consistent π x' hro
  have hevx : G.toDetBP.evalFrom x w hinv.walk.dst_lt = G.eval y := by
    have h1 := evalFrom_eq_of_agree_outside_walkVars G hinv.walk fun v hv =>
      (overrideWalk_eq_of_not_mem π x hv).symm
    have h2 := DetBP.evalFrom_eq_of_walk hinv.walk hcy
    exact h1.trans h2.symm
  have hevx' : G.toDetBP.evalFrom x' w hinv.walk.dst_lt = G.eval y' := by
    have h1 := evalFrom_eq_of_agree_outside_walkVars G hinv.walk fun v hv =>
      (overrideWalk_eq_of_not_mem π x' hv).symm
    have h2 := DetBP.evalFrom_eq_of_walk hinv.walk hcy'
    exact h1.trans h2.symm
  have hdiff_xx' : ∀ v : Fin (k + 2 ^ k), v ≠ dataVar k j → x v = x' v := by
    intro v hne
    simp [x', hne]
  have hdiff_yy' : ∀ v : Fin (k + 2 ^ k), v ≠ dataVar k j → y v = y' v :=
    overrideWalk_eq_of_ne π x x' (dataVar k j) hdiff_xx'
  have haddr_eq : dsaAddr k y = dsaAddr k y' := by
    rw [dsaAddr_eq_iff]
    intro a
    exact (hdiff_yy' (addrVar k a) (addrVar_ne_dataVar k a j)).trans
      ((dsaAddr_eq_iff k y' (dsaAddr k y')).mp rfl a)
  have hmem_grp : dsaAddr k y ∈ addrGroup k A b := by
    simp only [addrGroup, Finset.mem_filter, Finset.mem_univ, true_and]
    intro a ha
    have hbit := (dsaAddr_eq_iff k y (dsaAddr k y)).mp rfl a
    rw [← hbit]
    exact zeroDataWalkInv_addr_eq hinv hcy ha
  have hne_addr : dsaAddr k y ≠ j := fun heq => hj (heq ▸ hmem_grp)
  have hdsay : dsaFn k y = dsaFn k y' := by
    unfold dsaFn
    rw [← haddr_eq]
    exact hdiff_yy' (dataVar k (dsaAddr k y)) fun heq => hne_addr (dataVar_inj k heq)
  rw [hevx, hevx', hG y, hG y', hdsay]

/-- If a `0`-data-walk terminates at a sink `w`, then every data variable in `addrGroup k A b`
must already have been queried along `π`. -/
theorem sink_implies_all_group_tested {k : Nat} {G : SyntacticROBP (k + 2 ^ k)}
    (hG : ∀ x : Fin (k + 2 ^ k) → Bool, G.eval x = dsaFn k x)
    {w : Nat} {π : List (Nat × Fin (k + 2 ^ k) × Bool)} {A : Finset (Fin k)} {b : Fin k → Bool}
    (hinv : ZeroDataWalkInv G w π A b) (hsink : G.toDetBP.IsSink w) :
    ∀ j ∈ addrGroup k A b, dataVar k j ∈ DetBP.walkVars π := by
  intro j hj
  by_contra hnot
  let x0 : Fin (k + 2 ^ k) → Bool := fun v =>
    if h : v.1 < k then binBit k j ⟨v.1, h⟩ else false
  let x1 : Fin (k + 2 ^ k) → Bool := Function.update x0 (dataVar k j) true
  have hj_bits : ∀ a ∈ A, binBit k j a = b a := by
    simpa [addrGroup] using hj
  have hc0 : DetBP.WalkConsistent x0 π :=
    zeroDataWalkInv_consistent_of hinv
      (fun a ha => by simpa [x0, addrVar, a.isLt] using hj_bits a ha)
      (fun i _ => by simp [x0, dataVar_not_lt])
  have hc1 : DetBP.WalkConsistent x1 π :=
    DetBP.walk_agree_prefix hinv.walk hc0 fun v hv => by
      have hne : v ≠ dataVar k j := fun heq => hnot (heq ▸ hv)
      simp [x1, hne]
  rcases hsink with ⟨bout, hsk⟩
  have hev0 := (DetBP.evalFrom_eq_of_walk hinv.walk hc0).trans
    (G.toDetBP.evalFrom_sink? x0 hinv.walk.dst_lt hsk)
  have hev1 := (DetBP.evalFrom_eq_of_walk hinv.walk hc1).trans
    (G.toDetBP.evalFrom_sink? x1 hinv.walk.dst_lt hsk)
  have hd0 : dsaFn k x0 = false := by
    rw [dsaFn_eq_of_addr k (i := j) (fun a => by simp [x0, addrVar, a.isLt])]
    simp [x0, dataVar_not_lt]
  have hd1 : dsaFn k x1 = true := by
    have ha1 : ∀ a : Fin k, x1 (addrVar k a) = binBit k j a := fun a => by
      dsimp only [x1]
      rw [Function.update_of_ne (addrVar_ne_dataVar k a j)]
      simp [x0, addrVar]
    rw [dsaFn_eq_of_addr k ha1]
    simp [x1]
  have h01 : G.eval x0 = G.eval x1 := hev0.trans hev1.symm
  rw [hG x0, hG x1, hd0, hd1] at h01
  cases h01

/-- **Case 1 (`addrGroup k A b ∩ R_π ≠ ∅`):** Endpoint `w` must be an address-variable branch
node `addrVar k a` (`a ∉ A`), lies in `addrNodes k G`, and essentially depends on `dataVar k j`. -/
theorem case1_addrNode_spec {k : Nat} {G : SyntacticROBP (k + 2 ^ k)}
    (hG : ∀ x : Fin (k + 2 ^ k) → Bool, G.eval x = dsaFn k x)
    {w : Nat} {π : List (Nat × Fin (k + 2 ^ k) × Bool)} {A : Finset (Fin k)} {b : Fin k → Bool}
    (hinv : ZeroDataWalkInv G w π A b) {j : Fin (2 ^ k)} (hj : j ∈ addrGroup k A b)
    (hnot : dataVar k j ∉ DetBP.walkVars π) :
    ∃ (a : Fin k) (lo hi : Nat),
      G.toDetBP.nodes[w]'hinv.walk.dst_lt = .branch (addrVar k a) lo hi ∧
      a ∉ A ∧
      w ∈ addrNodes k G.toDetBP ∧
      EssentiallyDependsOn G.toDetBP w hinv.walk.dst_lt (dataVar k j) := by
  have hnsink : ¬ G.toDetBP.IsSink w :=
    fun hsk => hnot (sink_implies_all_group_tested hG hinv hsk j hj)
  have hw_lt := hinv.walk.dst_lt
  cases hnd : G.toDetBP.nodes[w]'hw_lt with
  | sink b0 =>
      exact absurd ⟨b0, (List.getElem?_eq_getElem hw_lt).trans (congrArg some hnd)⟩ hnsink
  | branch v lo hi =>
      have hvk : v.1 < k := hinv.stopped v lo hi ((List.getElem?_eq_getElem hw_lt).trans (congrArg some hnd))
      let a : Fin k := ⟨v.1, hvk⟩
      have hva : v = addrVar k a := Fin.ext rfl
      rw [hva] at hnd
      have ha_not : a ∉ A := by
        intro ha
        have hstep : G.toDetBP.Walk w lo [(w, addrVar k a, false)] :=
          ⟨rfl, hw_lt, lo, hi, hnd,
            ⟨rfl, (G.toDetBP.children_lt w hw_lt (addrVar k a) lo hi hnd).1⟩⟩
        have hro := G.readOnce lo (π ++ [(w, addrVar k a, false)]) (hinv.walk.append hstep)
        rw [DetBP.walk_readOnce_append_iff] at hro
        exact Finset.disjoint_left.mp hro.2.2 (hinv.addr_mem a ha) (by simp [DetBP.walkVars])
      have hmem_addr : w ∈ addrNodes k G.toDetBP :=
        mem_addrNodes_iff.mpr ⟨hw_lt, addrVar k a, lo, hi,
          (List.getElem?_eq_getElem hw_lt).trans (congrArg some hnd), hvk⟩
      have hedep : EssentiallyDependsOn G.toDetBP w hw_lt (dataVar k j) := by
        let x0 : Fin (k + 2 ^ k) → Bool := fun u =>
          if h : u.1 < k then binBit k j ⟨u.1, h⟩ else false
        have hj_bits : ∀ a' ∈ A, binBit k j a' = b a' := by
          simpa [addrGroup] using hj
        have hc0 : DetBP.WalkConsistent x0 π :=
          zeroDataWalkInv_consistent_of hinv
            (fun a' ha' => by simpa [x0, addrVar, a'.isLt] using hj_bits a' ha')
            (fun i _ => by simp [x0, dataVar])
        have hc1 : DetBP.WalkConsistent (Function.update x0 (dataVar k j) (!(x0 (dataVar k j)))) π :=
          DetBP.walk_agree_prefix hinv.walk hc0 fun u hu => by
            have hne : u ≠ dataVar k j := fun heq => hnot (heq ▸ hu)
            simp [hne]
        refine ⟨x0, ?_⟩
        rw [← DetBP.evalFrom_eq_of_walk hinv.walk hc0, ← DetBP.evalFrom_eq_of_walk hinv.walk hc1]
        change G.eval x0 ≠ G.eval (Function.update x0 (dataVar k j) (!(x0 (dataVar k j))))
        have hd0 : dsaFn k x0 = false := by
          rw [dsaFn_eq_of_addr k (i := j) (fun a' => by simp [x0, addrVar, a'.isLt])]
          simp [x0, dataVar]
        have hd1 : dsaFn k (Function.update x0 (dataVar k j) (!(x0 (dataVar k j)))) = true := by
          have ha1 : ∀ a' : Fin k,
              Function.update x0 (dataVar k j) (!(x0 (dataVar k j))) (addrVar k a') =
                binBit k j a' := fun a' => by
            rw [Function.update_of_ne (addrVar_ne_dataVar k a' j)]
            simp [x0, addrVar]
          rw [dsaFn_eq_of_addr k ha1]
          simp [x0, dataVar_not_lt]
        rw [hG, hG, hd0, hd1]
        decide
      exact ⟨a, lo, hi, congrArg (fun x => ROBPNode.branch x lo hi) hva, ha_not, hmem_addr, hedep⟩

private theorem exists_earliest_in_group {k : Nat} (S : Finset (Fin (2 ^ k))) (hS : S.Nonempty) :
    ∀ l : List (Nat × Fin (k + 2 ^ k) × Bool),
      (∀ i ∈ S, dataVar k i ∈ DetBP.walkVars l) →
      ∃ i₁ ∈ S, ∃ pref₁ s₁ suf₁,
        l = pref₁ ++ s₁ :: suf₁ ∧
        s₁.2.1 = dataVar k i₁ ∧
        ∀ j ∈ S.erase i₁, ∃ prefj sj sufj,
          suf₁ = prefj ++ sj :: sufj ∧ sj.2.1 = dataVar k j
  | [], hmem => by
      obtain ⟨i, hi⟩ := hS
      have := hmem i hi
      simp [DetBP.walkVars] at this
  | s :: rest, hmem => by
      by_cases hex : ∃ i ∈ S, s.2.1 = dataVar k i
      · obtain ⟨i₁, hi₁, hs⟩ := hex
        refine ⟨i₁, hi₁, [], s, rest, rfl, hs, fun j hj => ?_⟩
        obtain ⟨hne, hjS⟩ := Finset.mem_erase.mp hj
        have hjm : dataVar k j ∈ DetBP.walkVars rest := by
          obtain ⟨t, ht, htv⟩ := DetBP.mem_walkVars_iff.mp (hmem j hjS)
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact absurd (dataVar_inj k (hs.symm.trans htv)) hne.symm
          · exact DetBP.mem_walkVars_iff.mpr ⟨t, ht', htv⟩
        obtain ⟨prefj, sj, sufj, hrest, hsj, _⟩ :=
          exists_earliest_step_with_var (dataVar k j) rest hjm
        exact ⟨prefj, sj, sufj, hrest, hsj⟩
      · have hrest : ∀ i ∈ S, dataVar k i ∈ DetBP.walkVars rest := by
          intro i hi
          obtain ⟨t, ht, htv⟩ := DetBP.mem_walkVars_iff.mp (hmem i hi)
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact absurd htv (fun h => hex ⟨i, hi, h⟩)
          · exact DetBP.mem_walkVars_iff.mpr ⟨t, ht', htv⟩
        obtain ⟨i₁, hi₁, pref₁, s₁, suf₁, hreq, hs₁, hj_spec⟩ :=
          exists_earliest_in_group S hS rest hrest
        exact ⟨i₁, hi₁, s :: pref₁, s₁, suf₁, by simp [hreq], hs₁, hj_spec⟩

/-- **Case 2 (`addrGroup k A b ∩ R_π = ∅`, with `[B8-CASE2-ASTAR]`):**
Choosing the earliest `dataVar k i₁` on `π` (`i₁ ∈ addrGroup k A b`) and expanding its `1`-edge
yields a fresh `dataVar k j` node `w_j ≠ u_j` for every `j ∈ (addrGroup k A b).erase i₁`,
proving `2 ≤ (dataNodes k G j).card`. Both untested address bits `a* ∉ A_j` and intermediate
address bits `a** ∈ A_j \ A_1` are guarded rigorously. -/
theorem case2_data_expansion {k : Nat} {G : SyntacticROBP (k + 2 ^ k)}
    (hG : ∀ x : Fin (k + 2 ^ k) → Bool, G.eval x = dsaFn k x)
    {w : Nat} {π : List (Nat × Fin (k + 2 ^ k) × Bool)} {A : Finset (Fin k)} {b : Fin k → Bool}
    (hinv : ZeroDataWalkInv G w π A b) (_hA_lt : A.card < k)
    (hall : ∀ j ∈ addrGroup k A b, dataVar k j ∈ DetBP.walkVars π) :
    ∃ i₁ ∈ addrGroup k A b,
      ∀ j ∈ (addrGroup k A b).erase i₁, 2 ≤ (dataNodes k G.toDetBP j).card := by
  have hgrp_card : (addrGroup k A b).card = 2 ^ (k - A.card) := addrGroup_card k A b
  have hgrp_ne : (addrGroup k A b).Nonempty := by
    rw [← Finset.card_pos, hgrp_card]
    exact Nat.one_le_pow (k - A.card) 2 (by omega)
  obtain ⟨i₁, hi₁, pref₁, s₁, suf₁, hπ_eq, hs₁_var, hj_spec⟩ :=
    exists_earliest_in_group (addrGroup k A b) hgrp_ne π hall
  have hπ_split : G.toDetBP.Walk G.toDetBP.start w (pref₁ ++ s₁ :: suf₁) := by
    rw [← hπ_eq]; exact hinv.walk
  obtain ⟨u₁, hw₁, _, hs₁_eq, hu₁_lt, lo₁, hi₁_ch, hbr₁⟩ := walk_split_step hπ_split
  rw [hs₁_var] at hbr₁
  have hs₁_mem : s₁ ∈ π := by
    rw [hπ_eq]; exact List.mem_append.mpr (Or.inr List.mem_cons_self)
  have hs₁_dir : s₁.2.2 = false := by
    rcases hinv.steps s₁ hs₁_mem with ⟨a, _, hsa, _⟩ | ⟨_, _, hsf⟩
    · exact absurd (hsa.symm.trans hs₁_var) (addrVar_ne_dataVar k a i₁)
    · exact hsf
  refine ⟨i₁, hi₁, fun j hj => ?_⟩
  obtain ⟨hj_ne, hj_mem⟩ := Finset.mem_erase.mp hj
  obtain ⟨prefj, sj, sufj, hsuf_eq, hsj_var⟩ := hj_spec j hj
  have hπ_j_eq : π = (pref₁ ++ s₁ :: prefj) ++ sj :: sufj := by
    rw [hπ_eq, hsuf_eq]
    simp [List.append_assoc]
  have hπ_j_walk : G.toDetBP.Walk G.toDetBP.start w ((pref₁ ++ s₁ :: prefj) ++ sj :: sufj) := by
    rw [← hπ_j_eq]; exact hinv.walk
  let π_j := pref₁ ++ s₁ :: prefj
  obtain ⟨u_j, hw_j, _, _, hu_j_lt, lo_j, hi_j, hbr_j⟩ := walk_split_step hπ_j_walk
  rw [hsj_var] at hbr_j
  have hu_j_mem : u_j ∈ dataNodes k G.toDetBP j :=
    mem_dataNodes_iff.mpr ⟨hu_j_lt, lo_j, hi_j, (List.getElem?_eq_getElem hu_j_lt).trans (congrArg some hbr_j)⟩
  -- Step 1: `u_j` essentially depends on every address bit `a*` not queried in `π_j`.
  have hu_j_dep : ∀ astar : Fin k, addrVar k astar ∉ DetBP.walkVars π_j →
      EssentiallyDependsOn G.toDetBP u_j hw_j.dst_lt (addrVar k astar) := by
    intro astar hastar
    let z0 : Fin (k + 2 ^ k) → Bool := fun v =>
      if h : v.1 < k then binBit k j ⟨v.1, h⟩ else decide (v = dataVar k j)
    let z1 : Fin (k + 2 ^ k) → Bool := Function.update z0 (addrVar k astar) (!(z0 (addrVar k astar)))
    have hj_bits : ∀ a ∈ A, binBit k j a = b a := by simpa [addrGroup] using hj_mem
    have hro_π := G.readOnce w π hinv.walk
    rw [hπ_j_eq, DetBP.walk_readOnce_append_iff] at hro_π
    have hnot_j_πj : dataVar k j ∉ DetBP.walkVars π_j := by
      intro hm
      exact Finset.disjoint_left.mp hro_π.2.2 hm
        (DetBP.mem_walkVars_iff.mpr ⟨sj, List.mem_cons_self, hsj_var⟩)
    have hcz0 : DetBP.WalkConsistent z0 π_j := by
      intro s hs
      have hsπ : s ∈ π := by rw [hπ_j_eq]; exact List.mem_append.mpr (Or.inl hs)
      rcases hinv.steps s hsπ with ⟨a, ha, hsa, hsb⟩ | ⟨d, hsd, hsf⟩
      · rw [hsa]; simpa [z0, addrVar, a.isLt, hsb] using hj_bits a ha
      · have hne : dataVar k d ≠ dataVar k j := fun heq =>
          hnot_j_πj (DetBP.mem_walkVars_iff.mpr ⟨s, hs, hsd.trans heq⟩)
        rw [hsd, hsf]
        simp [z0, dataVar_not_lt, hne]
    have hcz1 : DetBP.WalkConsistent z1 π_j :=
      DetBP.walk_agree_prefix hw_j hcz0 fun v hv => by
        have hne : v ≠ addrVar k astar := fun heq => hastar (heq ▸ hv)
        simp [z1, hne]
    refine ⟨z0, ?_⟩
    rw [← DetBP.evalFrom_eq_of_walk hw_j hcz0, ← DetBP.evalFrom_eq_of_walk hw_j hcz1]
    change G.eval z0 ≠ G.eval z1
    have hd0 : dsaFn k z0 = true := by
      rw [dsaFn_eq_of_addr k (i := j) (fun a => by simp [z0, addrVar, a.isLt])]
      simp [z0, dataVar_not_lt]
    have hne_addr : dsaAddr k z1 ≠ j := by
      intro heq
      have hbit := (dsaAddr_eq_iff k z1 j).mp heq astar
      simp [z1, z0, addrVar, astar.isLt] at hbit
    have hd1 : dsaFn k z1 = false := by
      unfold dsaFn
      have hne_dv : dataVar k (dsaAddr k z1) ≠ dataVar k j :=
        fun heq => hne_addr (dataVar_inj k heq)
      have hne_av : dataVar k (dsaAddr k z1) ≠ addrVar k astar :=
        (addrVar_ne_dataVar k astar _).symm
      simp [z1, hne_av, z0, dataVar_not_lt, hne_dv]
    rw [hG, hG, hd0, hd1]
    decide
  -- Step 2: Expand `1`-edge out of `u₁` (`hi₁_ch`) to reach `w_j` labeled `dataVar k j`.
  have hstep1 : G.toDetBP.Walk u₁ hi₁_ch [(u₁, dataVar k i₁, true)] :=
    ⟨rfl, hu₁_lt, lo₁, hi₁_ch, hbr₁,
      ⟨rfl, (G.toDetBP.children_lt u₁ hu₁_lt (dataVar k i₁) lo₁ hi₁_ch hbr₁).2⟩⟩
  let π₁_hi := pref₁ ++ [(u₁, dataVar k i₁, true)]
  have hw₁_hi : G.toDetBP.Walk G.toDetBP.start hi₁_ch π₁_hi := hw₁.append hstep1
  let y0 : Fin (k + 2 ^ k) → Bool := fun v =>
    if h : v.1 < k then binBit k j ⟨v.1, h⟩ else decide (v = dataVar k i₁)
  let y1 : Fin (k + 2 ^ k) → Bool := Function.update y0 (dataVar k j) true
  have hi₁_bits : ∀ a ∈ A, binBit k i₁ a = b a := by simpa [addrGroup] using hi₁
  have hj_bits : ∀ a ∈ A, binBit k j a = b a := by simpa [addrGroup] using hj_mem
  have hro_π₁ : G.toDetBP.Walk G.toDetBP.start w (pref₁ ++ s₁ :: suf₁) := hπ_split
  have hnd_π := G.readOnce w π hinv.walk
  rw [hπ_eq, DetBP.walk_readOnce_append_iff] at hnd_π
  have hnot_i₁_pref₁ : dataVar k i₁ ∉ DetBP.walkVars pref₁ := by
    intro hm
    exact Finset.disjoint_left.mp hnd_π.2.2 hm
      (DetBP.mem_walkVars_iff.mpr ⟨s₁, List.mem_cons_self, hs₁_var⟩)
  have hcy0 : DetBP.WalkConsistent y0 π₁_hi := by
    intro s hs
    rcases List.mem_append.mp hs with hsp | hss
    · have hsπ : s ∈ π := by rw [hπ_eq]; exact List.mem_append.mpr (Or.inl hsp)
      rcases hinv.steps s hsπ with ⟨a, ha, hsa, hsb⟩ | ⟨d, hsd, hsf⟩
      · rw [hsa]
        simp only [y0, addrVar, a.isLt, ↓reduceDIte]
        exact (hj_bits a ha).trans hsb.symm
      · have hne : dataVar k d ≠ dataVar k i₁ := fun heq =>
          hnot_i₁_pref₁ (DetBP.mem_walkVars_iff.mpr ⟨s, hsp, hsd.trans heq⟩)
        rw [hsd, hsf]
        simp [y0, dataVar_not_lt, hne]
    · rw [List.mem_singleton.mp hss]
      simp [y0, dataVar_not_lt]
  have hnot_j_π₁_hi : dataVar k j ∉ DetBP.walkVars π₁_hi := by
    intro hm
    have hro_j := G.readOnce w π hinv.walk
    rw [hπ_j_eq, DetBP.walk_readOnce_append_iff] at hro_j
    obtain ⟨t, ht, htv⟩ := DetBP.mem_walkVars_iff.mp hm
    rcases List.mem_append.mp ht with ht1 | ht2
    · exact Finset.disjoint_left.mp hro_j.2.2
        (DetBP.mem_walkVars_iff.mpr ⟨t, List.mem_append.mpr (Or.inl ht1), htv⟩)
        (DetBP.mem_walkVars_iff.mpr ⟨sj, List.mem_cons_self, hsj_var⟩)
    · rw [List.mem_singleton.mp ht2] at htv
      exact hj_ne (dataVar_inj k htv.symm)
  have hdiff_y : ∀ v : Fin (k + 2 ^ k), v ≠ dataVar k j → y0 v = y1 v := by
    intro v hne
    simp [y1, hne]
  have hne_y : G.eval y0 ≠ G.eval y1 := by
    have hd0 : dsaFn k y0 = false := by
      rw [dsaFn_eq_of_addr k (i := j) (fun a => by simp [y0, addrVar, a.isLt])]
      have hdv : dataVar k j ≠ dataVar k i₁ := fun heq => hj_ne (dataVar_inj k heq)
      simp [y0, dataVar_not_lt, hdv]
    have hd1 : dsaFn k y1 = true := by
      have ha1 : ∀ a : Fin k, y1 (addrVar k a) = binBit k j a := fun a => by
        dsimp only [y1]
        rw [Function.update_of_ne (addrVar_ne_dataVar k a j)]
        simp [y0, addrVar]
      rw [dsaFn_eq_of_addr k ha1]
      simp [y1]
    rw [hG, hG, hd0, hd1]
    decide
  obtain ⟨w_j, ρ, hw_rho, hc_rho, _, hw_j_lt, lo_w, hi_w, hbr_w⟩ :=
    exists_branch_on_compWalk G hdiff_y hne_y hw₁_hi hcy0 hnot_j_π₁_hi
  have hw_j_mem : w_j ∈ dataNodes k G.toDetBP j :=
    mem_dataNodes_iff.mpr ⟨hw_j_lt, lo_w, hi_w, (List.getElem?_eq_getElem hw_j_lt).trans (congrArg some hbr_w)⟩
  -- Step 3: Separate `w_j` from `u_j` (`[B8-CASE2-ASTAR]`).
  have hne_uw : u_j ≠ w_j := by
    intro heq_uw
    let σ := π₁_hi ++ ρ
    have hw_σ : G.toDetBP.Walk G.toDetBP.start w_j σ := hw₁_hi.append hw_rho
    have h_astar_guard : ∀ a : Fin k, addrVar k a ∈ DetBP.walkVars ρ →
        addrVar k a ∈ DetBP.walkVars π_j := by
      intro a ha_ρ
      by_contra ha_not_πj
      have ha_σ : addrVar k a ∈ DetBP.walkVars σ := by
        obtain ⟨t, ht, htv⟩ := DetBP.mem_walkVars_iff.mp ha_ρ
        exact DetBP.mem_walkVars_iff.mpr ⟨t, List.mem_append.mpr (Or.inr ht), htv⟩
      have hndep := not_essentiallyDependsOn_of_mem_walkVars G hw_σ ha_σ
      have hdep := hu_j_dep a ha_not_πj
      have hdep' := (essentiallyDependsOn_congr G.toDetBP heq_uw hw_j.dst_lt hw_σ.dst_lt (addrVar k a)).mp hdep
      exact hndep hdep'
    let b_test : Fin (k + 2 ^ k) → Bool := fun v =>
      if h : v.1 < k then binBit k i₁ ⟨v.1, h⟩ else decide (v = dataVar k i₁)
    let b_test0 : Fin (k + 2 ^ k) → Bool := fun v =>
      if h : v.1 < k then binBit k i₁ ⟨v.1, h⟩ else false
    have hc_σ : DetBP.WalkConsistent b_test σ := by
      rw [DetBP.walkConsistent_append]
      constructor
      · intro s hs
        rcases List.mem_append.mp hs with hsp | hss
        · have hsπ : s ∈ π := by rw [hπ_eq]; exact List.mem_append.mpr (Or.inl hsp)
          rcases hinv.steps s hsπ with ⟨a, ha, hsa, hsb⟩ | ⟨d, hsd, hsf⟩
          · rw [hsa]
            simp only [b_test, addrVar, a.isLt, ↓reduceDIte]
            exact (hi₁_bits a ha).trans hsb.symm
          · have hne : dataVar k d ≠ dataVar k i₁ := fun heq =>
              hnot_i₁_pref₁ (DetBP.mem_walkVars_iff.mpr ⟨s, hsp, hsd.trans heq⟩)
            rw [hsd, hsf]
            simp [b_test, dataVar_not_lt, hne]
        · rw [List.mem_singleton.mp hss]
          simp [b_test, dataVar_not_lt]
      · intro s hs
        have hsy := hc_rho s hs
        rw [← hsy]
        rcases var_eq_addrVar_or_dataVar k s.2.1 with ⟨a, hva⟩ | ⟨d, hvd⟩
        · have ha_ρ : addrVar k a ∈ DetBP.walkVars ρ :=
            DetBP.mem_walkVars_iff.mpr ⟨s, hs, hva⟩
          have ha_πj := h_astar_guard a ha_ρ
          obtain ⟨t, ht, htv⟩ := DetBP.mem_walkVars_iff.mp ha_πj
          have htπ : t ∈ π := by rw [hπ_j_eq]; exact List.mem_append.mpr (Or.inl ht)
          have ha_A : a ∈ A := by
            rcases hinv.steps t htπ with ⟨a', ha', hta, _⟩ | ⟨d, htd, _⟩
            · exact (addrVar_inj k (hta.symm.trans htv)) ▸ ha'
            · exact absurd (htd.symm.trans htv) (addrVar_ne_dataVar k a d).symm
          rw [hva]
          simp only [b_test, y0, addrVar, a.isLt, ↓reduceDIte]
          exact (hi₁_bits a ha_A).trans (hj_bits a ha_A).symm
        · rw [hvd]
          simp [b_test, y0, dataVar_not_lt]
    have hev_w : G.toDetBP.evalFrom b_test w_j hw_σ.dst_lt = true := by
      rw [← DetBP.evalFrom_eq_of_walk hw_σ hc_σ]
      change G.eval b_test = true
      rw [hG, dsaFn_eq_of_addr k (i := i₁) (fun a => by simp [b_test, addrVar, a.isLt])]
      simp [b_test, dataVar_not_lt]
    have hi₁_mem_πj : dataVar k i₁ ∈ DetBP.walkVars π_j :=
      DetBP.mem_walkVars_iff.mpr ⟨s₁, List.mem_append.mpr (Or.inr List.mem_cons_self), hs₁_var⟩
    have hag_b : ∀ v : Fin (k + 2 ^ k), v ∉ DetBP.walkVars π_j → b_test v = b_test0 v := by
      intro v hv
      have hne : v ≠ dataVar k i₁ := fun heq => hv (heq ▸ hi₁_mem_πj)
      rcases var_eq_addrVar_or_dataVar k v with ⟨a, rfl⟩ | ⟨d, rfl⟩
      · simp [b_test, b_test0, addrVar, a.isLt]
      · simp [b_test, b_test0, dataVar_not_lt, hne]
    have hcb0 : DetBP.WalkConsistent b_test0 π_j := by
      intro s hs
      have hsπ : s ∈ π := by rw [hπ_j_eq]; exact List.mem_append.mpr (Or.inl hs)
      rcases hinv.steps s hsπ with ⟨a, ha, hsa, hsb⟩ | ⟨d, hsd, hsf⟩
      · rw [hsa]
        simp only [b_test0, addrVar, a.isLt, ↓reduceDIte]
        exact (hi₁_bits a ha).trans hsb.symm
      · rw [hsd, hsf]; simp [b_test0, dataVar_not_lt]
    have hev_u : G.toDetBP.evalFrom b_test u_j hw_j.dst_lt = false := by
      rw [evalFrom_eq_of_agree_outside_walkVars G hw_j hag_b,
        ← DetBP.evalFrom_eq_of_walk hw_j hcb0]
      change G.eval b_test0 = false
      rw [hG, dsaFn_eq_of_addr k (i := i₁) (fun a => by simp [b_test0, addrVar, a.isLt])]
      simp [b_test0, dataVar_not_lt]
    have hev_u' : G.toDetBP.evalFrom b_test w_j hw_σ.dst_lt = false :=
      (evalFrom_congr G.toDetBP b_test heq_uw.symm hw_σ.dst_lt hw_j.dst_lt).trans hev_u
    rw [hev_w] at hev_u'
    cases hev_u'
  have hsub : {u_j, w_j} ⊆ dataNodes k G.toDetBP j := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact hu_j_mem
    · rw [Finset.mem_singleton.mp hv']; exact hw_j_mem
  have hcard : ({u_j, w_j} : Finset Nat).card = 2 := Finset.card_pair hne_uw
  exact hcard.symm.trans_le (Finset.card_le_card hsub)

/-- **Inductive `G`-Direct `0`-Data-Walk Tree Theorem (`[B8-G-DIRECT]`, `[B8-K0-GUARD]`):**
For any `r = k - A.card`, either `r = 0` (`k = 0` root or full address path, `2^0 - 1 = 0`),
`Case 1` branches on an address node `w ∈ addrNodes k G` and recurses on `0`/`1`, or `Case 2`
terminates immediately at `2^r - 1` doubled data coordinates. -/
theorem zeroDataWalk_tree_ind {k : Nat} {G : SyntacticROBP (k + 2 ^ k)}
    (hG : ∀ x : Fin (k + 2 ^ k) → Bool, G.eval x = dsaFn k x) :
    ∀ (r : Nat) (w : Nat) (π : List (Nat × Fin (k + 2 ^ k) × Bool))
      (A : Finset (Fin k)) (b : Fin k → Bool),
      A.card ≤ k → k - A.card = r → ZeroDataWalkInv G w π A b →
      ∃ (addrs : Finset Nat) (c2s : Finset (Fin (2 ^ k))),
        addrs ⊆ addrNodes k G.toDetBP ∧
        (∀ u ∈ addrs, ∃ hu : u < G.toDetBP.nodes.length,
          G.toDetBP.rank w ≤ G.toDetBP.rank u ∧
          (∃ j ∈ addrGroup k A b, EssentiallyDependsOn G.toDetBP u hu (dataVar k j)) ∧
          (∀ j : Fin (2 ^ k), j ∉ addrGroup k A b →
            ¬ EssentiallyDependsOn G.toDetBP u hu (dataVar k j))) ∧
        c2s ⊆ addrGroup k A b ∧
        (∀ j ∈ c2s, 2 ≤ (dataNodes k G.toDetBP j).card) ∧
        2 ^ r - 1 ≤ addrs.card + c2s.card := by
  intro r
  induction r with
  | zero =>
      intro w π A b _ _ _
      exact ⟨∅, ∅, Finset.empty_subset _, fun u hm => absurd hm (Finset.notMem_empty u),
        Finset.empty_subset _, fun j hm => absurd hm (Finset.notMem_empty j), by simp⟩
  | succ r' ih =>
      intro w π A b hAle hr hinv
      by_cases hcase1 : ∃ j ∈ addrGroup k A b, dataVar k j ∉ DetBP.walkVars π
      · obtain ⟨j, hj, hnot⟩ := hcase1
        obtain ⟨a, lo, hi, hbr, ha_not, hw_mem, hw_dep⟩ :=
          case1_addrNode_spec hG hinv hj hnot
        have hch := G.toDetBP.children_lt w hinv.walk.dst_lt (addrVar k a) lo hi hbr
        have hrk := G.toDetBP.rank_lt w hinv.walk.dst_lt (addrVar k a) lo hi hbr
        let resL := zeroDataWalkAux k G.toDetBP lo hch.1
        let resR := zeroDataWalkAux k G.toDetBP hi hch.2
        have hspecL := zeroDataWalkAux_spec k G.toDetBP lo hch.1
        have hspecR := zeroDataWalkAux_spec k G.toDetBP hi hch.2
        dsimp only at hspecL hspecR
        let A' := insert a A
        let bL := Function.update b a false
        let bR := Function.update b a true
        let πL := π ++ [(w, addrVar k a, false)] ++ resL.2
        let πR := π ++ [(w, addrVar k a, true)] ++ resR.2
        have hstepL : G.toDetBP.Walk w lo [(w, addrVar k a, false)] :=
          ⟨rfl, hinv.walk.dst_lt, lo, hi, hbr, ⟨rfl, hch.1⟩⟩
        have hstepR : G.toDetBP.Walk w hi [(w, addrVar k a, true)] :=
          ⟨rfl, hinv.walk.dst_lt, lo, hi, hbr, ⟨rfl, hch.2⟩⟩
        have hinvL : ZeroDataWalkInv G resL.1 πL A' bL :=
          { walk := (hinv.walk.append hstepL).append hspecL.1
            steps := fun s hs => by
              rcases List.mem_append.mp hs with hs1 | hs2
              · rcases List.mem_append.mp hs1 with hsp | hss
                · rcases hinv.steps s hsp with ⟨a', ha', hsa, hsb⟩ | ⟨d, hsd, hsf⟩
                  · have hne : a' ≠ a := fun h => ha_not (h ▸ ha')
                    exact Or.inl ⟨a', Finset.mem_insert_of_mem ha', hsa,
                      by simp [bL, hne, hsb]⟩
                  · exact Or.inr ⟨d, hsd, hsf⟩
                · rw [List.mem_singleton.mp hss]
                  exact Or.inl ⟨a, Finset.mem_insert_self a A, rfl, by simp [bL]⟩
              · rcases hspecL.2.1 s hs2 with ⟨⟨d, hsd⟩, hsf⟩
                exact Or.inr ⟨d, hsd, hsf⟩
            addr_mem := fun a' ha' => by
              rcases Finset.mem_insert.mp ha' with rfl | ha'_A
              · exact DetBP.mem_walkVars_iff.mpr ⟨(w, addrVar k a', false),
                  List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr List.mem_cons_self))), rfl⟩
              · obtain ⟨t, ht, htv⟩ := DetBP.mem_walkVars_iff.mp (hinv.addr_mem a' ha'_A)
                exact DetBP.mem_walkVars_iff.mpr ⟨t,
                  List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ht))), htv⟩
            stopped := hspecL.2.2 }
        have hinvR : ZeroDataWalkInv G resR.1 πR A' bR :=
          { walk := (hinv.walk.append hstepR).append hspecR.1
            steps := fun s hs => by
              rcases List.mem_append.mp hs with hs1 | hs2
              · rcases List.mem_append.mp hs1 with hsp | hss
                · rcases hinv.steps s hsp with ⟨a', ha', hsa, hsb⟩ | ⟨d, hsd, hsf⟩
                  · have hne : a' ≠ a := fun h => ha_not (h ▸ ha')
                    exact Or.inl ⟨a', Finset.mem_insert_of_mem ha', hsa,
                      by simp [bR, hne, hsb]⟩
                  · exact Or.inr ⟨d, hsd, hsf⟩
                · rw [List.mem_singleton.mp hss]
                  exact Or.inl ⟨a, Finset.mem_insert_self a A, rfl, by simp [bR]⟩
              · rcases hspecR.2.1 s hs2 with ⟨⟨d, hsd⟩, hsf⟩
                exact Or.inr ⟨d, hsd, hsf⟩
            addr_mem := fun a' ha' => by
              rcases Finset.mem_insert.mp ha' with rfl | ha'_A
              · exact DetBP.mem_walkVars_iff.mpr ⟨(w, addrVar k a', true),
                  List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr List.mem_cons_self))), rfl⟩
              · obtain ⟨t, ht, htv⟩ := DetBP.mem_walkVars_iff.mp (hinv.addr_mem a' ha'_A)
                exact DetBP.mem_walkVars_iff.mpr ⟨t,
                  List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ht))), htv⟩
            stopped := hspecR.2.2 }
        have hA'_card : A'.card = A.card + 1 := Finset.card_insert_of_notMem ha_not
        have hA'_le : A'.card ≤ k := by omega
        have hrL : k - A'.card = r' := by omega
        obtain ⟨addrsL, c2sL, hsubL, hspec_aL, hc2_subL, hc2_okL, hcardL⟩ :=
          ih resL.1 πL A' bL hA'_le hrL hinvL
        obtain ⟨addrsR, c2sR, hsubR, hspec_aR, hc2_subR, hc2_okR, hcardR⟩ :=
          ih resR.1 πR A' bR hA'_le hrL hinvR
        have hsplit := addrGroup_split ha_not (b := b)
        have hrk_wL : G.toDetBP.rank w < G.toDetBP.rank resL.1 := by
          have hrk1 := hrk.1
          have hle := hspecL.1.rank_le
          change G.toDetBP.rank lo + resL.2.length ≤ G.toDetBP.rank resL.1 at hle
          omega
        have hrk_wR : G.toDetBP.rank w < G.toDetBP.rank resR.1 := by
          have hrk2 := hrk.2
          have hle := hspecR.1.rank_le
          change G.toDetBP.rank hi + resR.2.length ≤ G.toDetBP.rank resR.1 at hle
          omega
        have hdisj_LR : Disjoint addrsL addrsR := by
          rw [Finset.disjoint_left]
          intro u huL huR
          obtain ⟨hu_ltL, _, ⟨jL, hjL, hdepL⟩, _⟩ := hspec_aL u huL
          obtain ⟨hu_ltR, _, _, hndepR⟩ := hspec_aR u huR
          have hj_not_R : jL ∉ addrGroup k A' bR :=
            Finset.disjoint_left.mp hsplit.2.2 hjL
          rw [essentiallyDependsOn_proof_irrel G.toDetBP u hu_ltL hu_ltR] at hdepL
          exact hndepR jL hj_not_R hdepL
        have hw_not_L : w ∉ addrsL := fun hm => by
          obtain ⟨_, hrk_u, _⟩ := hspec_aL w hm
          omega
        have hw_not_R : w ∉ addrsR := fun hm => by
          obtain ⟨_, hrk_u, _⟩ := hspec_aR w hm
          omega
        have hdisj_c2 : Disjoint c2sL c2sR :=
          Finset.disjoint_of_subset_left hc2_subL (Finset.disjoint_of_subset_right hc2_subR hsplit.2.2)
        refine ⟨insert w (addrsL ∪ addrsR), c2sL ∪ c2sR, ?_, ?_, ?_, ?_, ?_⟩
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact hw_mem
          · rcases Finset.mem_union.mp hu' with hL | hR
            · exact hsubL hL
            · exact hsubR hR
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · refine ⟨hinv.walk.dst_lt, le_rfl, ⟨j, hj, hw_dep⟩, fun j' hj' =>
              not_essentiallyDependsOn_outside_addrGroup hG hinv hj'⟩
          · rcases Finset.mem_union.mp hu' with hL | hR
            · obtain ⟨hu_lt, hrk_u, ⟨j', hj', hdep⟩, hndep⟩ := hspec_aL u hL
              exact ⟨hu_lt, by omega, ⟨j', hsplit.1 hj', hdep⟩,
                fun j0 hj0 => hndep j0 fun hm => hj0 (hsplit.1 hm)⟩
            · obtain ⟨hu_lt, hrk_u, ⟨j', hj', hdep⟩, hndep⟩ := hspec_aR u hR
              exact ⟨hu_lt, by omega, ⟨j', hsplit.2.1 hj', hdep⟩,
                fun j0 hj0 => hndep j0 fun hm => hj0 (hsplit.2.1 hm)⟩
        · exact Finset.union_subset (hc2_subL.trans hsplit.1) (hc2_subR.trans hsplit.2.1)
        · intro j0 hj0
          rcases Finset.mem_union.mp hj0 with hL | hR
          · exact hc2_okL j0 hL
          · exact hc2_okR j0 hR
        · have hw_not_union : w ∉ addrsL ∪ addrsR := fun hm =>
            (Finset.mem_union.mp hm).elim hw_not_L hw_not_R
          rw [Finset.card_insert_of_notMem hw_not_union,
            Finset.card_union_of_disjoint hdisj_LR,
            Finset.card_union_of_disjoint hdisj_c2]
          have hpow : 1 ≤ 2 ^ r' := Nat.one_le_pow r' 2 (by omega)
          rw [Nat.pow_succ]
          omega
      · push Not at hcase1
        have hA_lt : A.card < k := by omega
        obtain ⟨i₁, hi₁, hc2⟩ := case2_data_expansion hG hinv hA_lt hcase1
        refine ⟨∅, (addrGroup k A b).erase i₁, Finset.empty_subset _,
          fun u hm => absurd hm (Finset.notMem_empty u), Finset.erase_subset _ _, hc2, ?_⟩
        rw [Finset.card_empty, Nat.zero_add, Finset.card_erase_of_mem hi₁,
          addrGroup_card, hr]

/-! ## Section 4: Lower Bound, Exact Optimality, & `p. 6` Erratum (`[B8-L261-TYPO]`) -/

/-- **Main Lower Bound (`Lemma 1` / `Theorem 1` lower half of Bollig '07/'08):**
Every syntactic read-once branching program `P : SyntacticROBP (k + 2 ^ k)` computing `dsaFn k`
has size at least `2 * 2 ^ k + 1`, for **every** `k : Nat` (including `k = 0`, size `3`).
Operates directly on `G := trimRedundant P` (`[B8-G-DIRECT]`). -/
theorem bollig08_dsa_robp_lower_bound (k : Nat) (P : SyntacticROBP (k + 2 ^ k))
    (hP : ∀ x : Fin (k + 2 ^ k) → Bool, P.eval x = dsaFn k x) :
    2 * 2 ^ k + 1 ≤ P.size := by
  let G := trimRedundant P
  have hG_spec := trimRedundant_spec P
  have hG_eval : ∀ x : Fin (k + 2 ^ k) → Bool, G.eval x = dsaFn k x :=
    fun x => (hG_spec.2.1 x).trans (hP x)
  let rootRes := zeroDataWalkAux k G.toDetBP G.toDetBP.start G.toDetBP.start_lt
  have hroot := zeroDataWalkAux_spec k G.toDetBP G.toDetBP.start G.toDetBP.start_lt
  dsimp only at hroot
  let b0 : Fin k → Bool := fun _ => false
  have hinv0 : ZeroDataWalkInv G rootRes.1 rootRes.2 ∅ b0 :=
    { walk := hroot.1
      steps := fun s hs => by
        rcases hroot.2.1 s hs with ⟨⟨d, hsd⟩, hsf⟩
        exact Or.inr ⟨d, hsd, hsf⟩
      addr_mem := fun _ ha => absurd ha (Finset.notMem_empty _)
      stopped := hroot.2.2 }
  obtain ⟨addrs, c2s, haddr_sub, _, _, hc2_ok, hsum⟩ :=
    zeroDataWalk_tree_ind hG_eval k rootRes.1 rootRes.2 ∅ b0 (Nat.zero_le k) (Nat.sub_zero k) hinv0
  have hsinks := two_sinks_of_dsa k G hG_eval
  have haddrs : addrs.card ≤ (addrNodes k G.toDetBP).card := Finset.card_le_card haddr_sub
  have hdata_base := one_dataNode_of_dsa k G hG_eval
  have hdata_sum : 2 ^ k + c2s.card ≤ ∑ i : Fin (2 ^ k), (dataNodes k G.toDetBP i).card := by
    have hpt : ∀ i : Fin (2 ^ k),
        (1 + if i ∈ c2s then 1 else 0) ≤ (dataNodes k G.toDetBP i).card := by
      intro i
      by_cases hi : i ∈ c2s
      · simp only [hi, ↓reduceIte]; exact hc2_ok i hi
      · simp only [hi, ↓reduceIte]; exact hdata_base i
    have hsum_le := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpt i)
    have hsplit_sum : ∑ i : Fin (2 ^ k), (1 + if i ∈ c2s then 1 else 0) =
        (∑ _ : Fin (2 ^ k), 1) + ∑ i : Fin (2 ^ k), (if i ∈ c2s then 1 else 0) :=
      Finset.sum_add_distrib
    rw [hsplit_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.mul_one, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_one] at hsum_le
    have hfilt : (Finset.univ.filter fun i : Fin (2 ^ k) => i ∈ c2s) = c2s := by
      ext i; simp
    rw [hfilt] at hsum_le
    exact hsum_le
  have hpart := card_partition_le_size k G.toDetBP
  have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hG_size : G.size ≤ P.size := hG_spec.1
  change G.toDetBP.size ≤ P.size at hG_size
  omega

/-- **Exact Sharp `BP1(DSA_{2^k})` & `OBDD(DSA_{2^k})` Optimality Theorem (`Theorem 1`):**
For every `k : Nat` (including `k = 0`), `dsaFn k` is computed by an `id`-OBDD (`dsaSyntacticROBP k`)
of exact size `2 * 2 ^ k + 1`, and **no** `SyntacticROBP (k + 2 ^ k)` of strictly smaller size
computes `dsaFn k`. -/
theorem bollig08_dsa_exact_bp1_complexity (k : Nat) :
    (∃ P : SyntacticROBP (k + 2 ^ k),
      P.toDetBP.IsOBDD (Equiv.refl (Fin (k + 2 ^ k))) ∧
      P.size = 2 * 2 ^ k + 1 ∧
      ∀ x : Fin (k + 2 ^ k) → Bool, P.eval x = dsaFn k x) ∧
    (∀ P : SyntacticROBP (k + 2 ^ k),
      (∀ x : Fin (k + 2 ^ k) → Bool, P.eval x = dsaFn k x) →
      2 * 2 ^ k + 1 ≤ P.size) :=
  ⟨bollig08_dsa_robp_upper_bound k, bollig08_dsa_robp_lower_bound k⟩

/-- **Printed Erratum Witness (`[B8-L261-TYPO]`):**
On p. 6 of `TR07-110` (concluding equation of `Lemma 1`), the printed arithmetic `2 + n + 2^k - 1 =
2n - 1` is a minor typo for `2n + 1` (`n = 2^k`): for all `k : Nat`,
`2 + 2 ^ k + (2 ^ k - 1) = 2 * 2 ^ k + 1 ≠ 2 * 2 ^ k - 1`, matching `Theorem 1` (p. 2), `Lemma 1`
(p. 3), and `Figure 1` (`k = 2`, `n = 4`, `9` nodes). -/
theorem bollig08_p6_l261_typo_witness (k : Nat) :
    let n := 2 ^ k
    2 + n + (2 ^ k - 1) = 2 * n + 1 ∧ 2 * n + 1 ≠ 2 * n - 1 := by
  intro n
  have hp : 1 ≤ n := Nat.one_le_pow k 2 (by omega)
  exact ⟨by omega, by omega⟩

end PNP.Bollig08DSAOptimalROBPTheorem
