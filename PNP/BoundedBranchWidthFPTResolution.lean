/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.CanonicalGraphWidthFamilies
import PNP.RegularResAndROBP
import PNP.AtseriasDalmauWidthDuality

/-!
# Bounded Branchwidth and Treewidth FPT Resolution Upper Bounds

This module formalizes the constructive Alekhnovich--Razborov fixed-parameter
tractable resolution upper bounds from hypergraph branchwidth and graph
treewidth:

1. **CNF Primal Hypergraph (`cnfHypergraph`, `HasCNFBranchWidth`)**: maps any
   `CNF n` formula `F` to its variable-clause primal `FiniteHypergraph` with
   `numV := n`, `numE := F.length`, and variable-in-clause incidence.
2. **Choice-Free Bottom-Up DP Compiler**: compiles any branch decomposition of
   width `≤ w` for an unsatisfiable `CNF n` formula `F` into a valid
   `DAGResProof F` satisfying `narrowWidth π ≤ 3 * w / 2`,
   `π.width ≤ max (3 * w / 2) (cnfWidth F)`, and
   `π.size ≤ 5 * F.length * 2 ^ (3 * w / 2)`.
3. **Centroid-Balanced Tree & Regular Resolution**: uses a 1-hole binary-tree
   centroid decomposition to obtain `TreeResProof F` and `RegularResProof F`
   refutations of quasipolynomial-FPT size `2 ^ (O(w * log |F|))`.
4. **Bounded-Treewidth Tseitin Formulas**: converts any `TreeDecomp` of width
   `tw` and max degree `Δ` via carving width into a CNF branch decomposition,
   yielding `O(|V| * 2 ^ (O(Δ * tw)))` linear-size DAG resolution refutations
   for forests, paths, cycles, and `k × n` grid strips.
-/

namespace PNP.BoundedBranchWidthFPTResolution

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.RegularResAndROBP
open PNP.AtseriasDalmauWidthDuality
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.CanonicalGraphWidthFamilies

/-! ## Section 1: Primal CNF Hypergraph, Bits, and Step-Validity Machinery -/

/-- Primal variable-clause hypergraph of a `CNF n` formula `F`: vertices are
Boolean variables `Fin n`, hyperedges are clauses `Fin F.length`, and `inc e v`
holds iff clause `F[e]` contains a literal over variable `v`. -/
def cnfHypergraph {n : Nat} (F : CNF n) : FiniteHypergraph where
  numV := n
  numE := F.length
  inc e v := (F[e.val]'e.isLt).any fun lt => decide (lt.var = v)

/-- Variable `v` is incident to hyperedge `e` in `cnfHypergraph F` iff some
literal in clause `F[e]` mentions `v`. -/
theorem cnfHypergraph_inc_iff {n : Nat} (F : CNF n) (e : Fin F.length) (v : Fin n) :
    (cnfHypergraph F).inc e v = true ↔ ∃ lt ∈ F[e.val]'e.isLt, lt.var = v := by
  dsimp only [cnfHypergraph]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨lt, hmem, hdec⟩
    exact ⟨lt, hmem, decide_eq_true_eq.mp hdec⟩
  · rintro ⟨lt, hmem, heq⟩
    exact ⟨lt, hmem, decide_eq_true heq⟩

/-- A `CNF n` formula `F` has branchwidth at most `w` when its primal
hypergraph `cnfHypergraph F` admits a branch decomposition of width `≤ w`. -/
def HasCNFBranchWidth {n : Nat} (F : CNF n) (w : Nat) : Prop :=
  HasBranchWidth (cnfHypergraph F) w

private abbrev cnfBoundary {n : Nat} (F : CNF n) (A : List (Fin (cnfHypergraph F).numE)) :
    List (Fin n) :=
  cutBoundary (cnfHypergraph F) A

private theorem cnfBoundary_nodup {n : Nat} (F : CNF n)
    (A : List (Fin (cnfHypergraph F).numE)) :
    (cnfBoundary F A).Nodup :=
  canonSubset_nodup _ _

private theorem list_any_congr {α : Type} :
    ∀ (xs : List α) (f g : α → Bool), (∀ x ∈ xs, f x = g x) → xs.any f = xs.any g
  | [], _, _, _ => rfl
  | x :: xs, f, g, h => by
      simp only [List.any_cons]
      rw [h x List.mem_cons_self, list_any_congr xs f g fun y hy => h y (List.mem_cons_of_mem x hy)]

private theorem cutBoundary_all_eq_nil (H : FiniteHypergraph) (A : List (Fin H.numE))
    (hcov : ∀ e : Fin H.numE, e ∈ A) : cutBoundary H A = [] := by
  by_contra hne
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
  rw [mem_cutBoundary_iff] at hv
  obtain ⟨_, e₂, he₂, _⟩ := hv
  exact he₂ (hcov e₂)

private theorem length_dedupLits_le_self {α : Type} [DecidableEq α] (l : List α) :
    (dedupLits l).length ≤ l.length :=
  length_dedupLits_le l

private theorem clauseWidth_le_length {n : Nat} (c : Clause n) : clauseWidth c ≤ c.length :=
  length_dedupLits_le_self c

private theorem foldl_max_le {α : Type} (f : α → Nat) (M : Nat) :
    ∀ (xs : List α) (init : Nat), init ≤ M → (∀ x ∈ xs, f x ≤ M) →
      xs.foldl (fun acc x => max acc (f x)) init ≤ M
  | [], init, hinit, _ => hinit
  | x :: xs, init, hinit, hxs => by
      simp only [List.foldl_cons]
      apply foldl_max_le f M xs (max init (f x))
      · exact Nat.max_le.mpr ⟨hinit, hxs x List.mem_cons_self⟩
      · intro y hy
        exact hxs y (List.mem_cons_of_mem x hy)

private theorem clauseWidth_le_cnfWidth_mem {n : Nat} {F : CNF n} {c : Clause n}
    (hc : c ∈ F) : clauseWidth c ≤ cnfWidth F :=
  clauseWidth_le_cnfWidth hc

private theorem dagStepsValid_append {n : Nat} {F : CNF n} :
    ∀ (s1 s2 : List (DAGResStep n)) (prev : List (Clause n)),
      dagStepsValid F prev s1 = true →
      dagStepsValid F (prev ++ s1.map DAGResStep.clause) s2 = true →
      dagStepsValid F prev (s1 ++ s2) = true
  | [], s2, prev, _, h2 => by simpa using h2
  | s :: ss, s2, prev, h1, h2 => by
      simp only [List.cons_append, dagStepsValid.eq_2, Bool.and_eq_true] at h1 ⊢
      refine ⟨h1.1, dagStepsValid_append ss s2 (prev ++ [s.clause]) h1.2 ?_⟩
      simpa [List.map_cons, List.append_assoc] using h2

private abbrev StepStateOk {n : Nat} (F : CNF n) (W w0 : Nat)
    (steps : List (DAGResStep n)) : Prop :=
  dagStepsValid F [] steps = true ∧
  (∀ s ∈ steps, stepDerivedWidth s ≤ W) ∧
  (∀ s ∈ steps, clauseWidth s.clause ≤ max W w0)

private theorem stepStateOk_nil {n : Nat} (F : CNF n) (W w0 : Nat) :
    StepStateOk F W w0 [] :=
  ⟨dagStepsValid.eq_1 F [], fun _ h => False.elim (List.not_mem_nil h),
    fun _ h => False.elim (List.not_mem_nil h)⟩

private theorem getElem?_map_clause_append_left {n : Nat}
    (s1 s2 : List (DAGResStep n)) {i : Nat} (hi : i < s1.length) :
    GetElem?.getElem? ((s1 ++ s2).map DAGResStep.clause) i =
      GetElem?.getElem? (s1.map DAGResStep.clause) i := by
  rw [List.map_append, List.getElem?_append_left (by simp [hi])]

private theorem getElem?_map_clause_self {n : Nat}
    (steps : List (DAGResStep n)) {i : Nat} (hi : i < steps.length)
    {c : Clause n} (hc : steps[i].clause = c) :
    GetElem?.getElem? (steps.map DAGResStep.clause) i = some c := by
  rw [List.getElem?_map, List.getElem?_eq_getElem hi]
  simp [hc]

private theorem stepStateOk_snoc {n : Nat} {F : CNF n} {W w0 : Nat}
    {steps : List (DAGResStep n)} (hok : StepStateOk F W w0 steps)
    (s : DAGResStep n) (hs_val : s.isValid F (steps.map DAGResStep.clause) = true)
    (hs_nw : stepDerivedWidth s ≤ W) (hs_cw : clauseWidth s.clause ≤ max W w0) :
    StepStateOk F W w0 (steps ++ [s]) := by
  refine ⟨?_, ?_, ?_⟩
  · apply dagStepsValid_append steps [s] [] hok.1
    simp [dagStepsValid.eq_2, dagStepsValid.eq_1, hs_val]
  · intro x hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hok.2.1 x hx
    · exact hs_nw
  · intro x hx
    rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hok.2.2 x hx
    · exact hs_cw

private theorem narrowWidth_le_of_stepStateOk {n : Nat} {F : CNF n} {W w0 : Nat}
    (π : DAGResProof F) (hok : StepStateOk F W w0 π.steps) : narrowWidth π ≤ W :=
  foldl_max_le stepDerivedWidth W π.steps 0 (Nat.zero_le _) hok.2.1

private theorem width_le_of_stepStateOk {n : Nat} {F : CNF n} {W w0 : Nat}
    (π : DAGResProof F) (hok : StepStateOk F W w0 π.steps) : π.width ≤ max W w0 := by
  dsimp only [DAGResProof.width, dagStepsWidth]
  exact foldl_max_le (fun s => clauseWidth s.clause) (max W w0) π.steps 0 (Nat.zero_le _) hok.2.2

private def allBools : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBools k).map (false :: ·) ++ (allBools k).map (true :: ·)

private theorem allBools_length : ∀ k, (allBools k).length = 2 ^ k
  | 0 => rfl
  | k + 1 => by
      simp only [allBools, List.length_append, List.length_map, allBools_length k]
      rw [Nat.pow_succ, Nat.mul_two]

private theorem mem_allBools_len : ∀ {k : Nat} {bits : List Bool},
    bits ∈ allBools k → bits.length = k
  | 0, bits, h => by simp [allBools] at h; subst h; rfl
  | k + 1, bits, h => by
      simp only [allBools, List.mem_append, List.mem_map] at h
      rcases h with ⟨bs, hbs, rfl⟩ | ⟨bs, hbs, rfl⟩ <;>
        simp [mem_allBools_len hbs]

private theorem mem_allBools_of_length : ∀ {k : Nat} {bits : List Bool},
    bits.length = k → bits ∈ allBools k
  | 0, [], _ => by simp [allBools]
  | 0, _ :: _, h => by simp at h
  | k + 1, [], h => by simp at h
  | k + 1, b :: bs, h => by
      have hbs : bs.length = k := by simpa using h
      simp only [allBools, List.mem_append, List.mem_map]
      cases b
      · exact Or.inl ⟨bs, mem_allBools_of_length hbs, rfl⟩
      · exact Or.inr ⟨bs, mem_allBools_of_length hbs, rfl⟩

private theorem allBools_nodup : ∀ k, (allBools k).Nodup
  | 0 => List.nodup_singleton []
  | k + 1 => by
      have ih := allBools_nodup k
      refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
      · exact List.Nodup.map (fun _ _ h => (List.cons.inj h).2) ih
      · exact List.Nodup.map (fun _ _ h => (List.cons.inj h).2) ih
      · intro a ha b hb heq
        rw [List.mem_map] at ha hb
        obtain ⟨_, _, rfl⟩ := ha
        obtain ⟨_, _, rfl⟩ := hb
        cases heq

private def clauseOfBits {n : Nat} : List (Fin n) → List Bool → Clause n
  | [], _ => []
  | _ :: _, [] => []
  | v :: vs, b :: bs => ⟨v, !b⟩ :: clauseOfBits vs bs

private theorem clauseOfBits_length_le {n : Nat} :
    ∀ (vs : List (Fin n)) (bits : List Bool), (clauseOfBits vs bits).length ≤ vs.length
  | [], _ => Nat.le_refl 0
  | _ :: _, [] => Nat.zero_le _
  | _ :: vs, _ :: bs => Nat.succ_le_succ (clauseOfBits_length_le vs bs)

private theorem clauseOfBits_map_eq {n : Nat} (α : Fin n → Bool) :
    ∀ vs : List (Fin n), clauseOfBits vs (vs.map α) = vs.map fun v => ⟨v, !α v⟩
  | [] => rfl
  | v :: vs => congrArg (({ var := v, sign := !α v } : Lit n) :: ·) (clauseOfBits_map_eq α vs)

private theorem mem_clauseOfBits_map_iff {n : Nat} (α : Fin n → Bool) (vs : List (Fin n))
    (lt : Lit n) :
    lt ∈ clauseOfBits vs (vs.map α) ↔ ∃ v ∈ vs, lt = ⟨v, !α v⟩ := by
  rw [clauseOfBits_map_eq α vs, List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩

private def evalPairs {n : Nat} : List (Fin n × Bool) → Fin n → Bool
  | [], _ => false
  | (u, b) :: rest, v => if u = v then b else evalPairs rest v

private theorem map_evalPairs_eq {n : Nat} :
    ∀ (xs : List (Fin n)) (bits : List Bool), xs.Nodup → bits.length = xs.length →
      xs.map (evalPairs (xs.zip bits)) = bits
  | [], [], _, _ => rfl
  | [], _ :: _, _, hl => by simp at hl
  | _ :: _, [], _, hl => by simp at hl
  | x :: xs, b :: bs, hnd, hl => by
      have hnd' := List.nodup_cons.mp hnd
      have hl' : bs.length = xs.length := by simpa using hl
      simp only [List.map_cons, List.zip_cons_cons, evalPairs, ↓reduceIte]
      congr 1
      have hsub : xs.map (fun v => if x = v then b else evalPairs (xs.zip bs) v) =
          xs.map (evalPairs (xs.zip bs)) := by
        apply List.map_congr_left
        intro v hv
        have hne : x ≠ v := fun h => hnd'.1 (h ▸ hv)
        exact ite_eq_right hne
      rw [hsub, map_evalPairs_eq xs bs hnd'.2 hl']

private theorem evalPairs_append_left {n : Nat} :
    ∀ (ps qs : List (Fin n × Bool)) (v : Fin n),
      (∃ b, (v, b) ∈ ps) → evalPairs (ps ++ qs) v = evalPairs ps v
  | [], _, _, ⟨_, hb⟩ => by cases hb
  | (u, b) :: ps, qs, v, hex => by
      simp only [List.cons_append, evalPairs]
      by_cases huv : u = v
      · rw [ite_eq_left huv, ite_eq_left huv]
      · rw [ite_eq_right huv, ite_eq_right huv]
        have hex' : ∃ b', (v, b') ∈ ps := by
          obtain ⟨b', hb'⟩ := hex
          rcases List.mem_cons.mp hb' with h | h
          · exact False.elim (huv (congrArg Prod.fst h).symm)
          · exact ⟨b', h⟩
        exact evalPairs_append_left ps qs v hex'

private theorem evalPairs_append_right {n : Nat} :
    ∀ (ps qs : List (Fin n × Bool)) (v : Fin n),
      (∀ b, (v, b) ∉ ps) → evalPairs (ps ++ qs) v = evalPairs qs v
  | [], _, _, _ => rfl
  | (u, b) :: ps, qs, v, hno => by
      simp only [List.cons_append, evalPairs]
      have huv : u ≠ v := fun h => hno b (by subst h; exact List.mem_cons_self)
      rw [ite_eq_right huv]
      exact evalPairs_append_right ps qs v fun b' hb' => hno b' (List.mem_cons_of_mem _ hb')

private theorem map_evalPairs_append_fst {n : Nat} (xs ys : List (Fin n))
    (bx bys : List Bool) (hx_nd : xs.Nodup) (hlx : bx.length = xs.length) :
    xs.map (evalPairs (xs.zip bx ++ ys.zip bys)) = bx := by
  have hsub : xs.map (evalPairs (xs.zip bx ++ ys.zip bys)) =
      xs.map (evalPairs (xs.zip bx)) := by
    apply List.map_congr_left
    intro v hv
    apply evalPairs_append_left
    have hmem : ∀ {A : Type} (l1 : List (Fin n)) (l2 : List A),
        l2.length = l1.length → ∀ a ∈ l1, ∃ y, (a, y) ∈ l1.zip l2 := by
      intro A l1
      induction l1 with
      | nil => intro _ _ _ ha; cases ha
      | cons a0 l1 ih =>
          intro l2 hl2 a ha
          cases l2 with
          | nil => simp at hl2
          | cons y0 l2 =>
              rcases List.mem_cons.mp ha with rfl | ha'
              · exact ⟨y0, List.mem_cons_self⟩
              · obtain ⟨y, hy⟩ := ih l2 (by simpa using hl2) a ha'
                exact ⟨y, List.mem_cons_of_mem _ hy⟩
    exact hmem xs bx hlx v hv
  rw [hsub, map_evalPairs_eq xs bx hx_nd hlx]

private theorem map_evalPairs_append_snd {n : Nat} (xs ys : List (Fin n))
    (bx bys : List Bool) (hy_nd : ys.Nodup) (hly : bys.length = ys.length)
    (hdisj : ∀ v ∈ ys, v ∉ xs) :
    ys.map (evalPairs (xs.zip bx ++ ys.zip bys)) = bys := by
  have hsub : ys.map (evalPairs (xs.zip bx ++ ys.zip bys)) =
      ys.map (evalPairs (ys.zip bys)) := by
    apply List.map_congr_left
    intro v hv
    apply evalPairs_append_right
    intro b hmem
    exact hdisj v hv (List.of_mem_zip hmem).1
  rw [hsub, map_evalPairs_eq ys bys hy_nd hly]

private def foldBoolsTbl {n : Nat}
    (stepFn : List (DAGResStep n) → List Bool → List (DAGResStep n) × Option Nat) :
    List (List Bool) → List (DAGResStep n) → (List Bool → Option Nat) →
      List (DAGResStep n) × (List Bool → Option Nat)
  | [], steps, tbl => (steps, tbl)
  | σ :: rest, steps, tbl =>
      let (steps', res) := stepFn steps σ
      foldBoolsTbl stepFn rest steps' (fun bits => if bits == σ then res else tbl bits)

private theorem foldBoolsTbl_not_mem {n : Nat}
    (stepFn : List (DAGResStep n) → List Bool → List (DAGResStep n) × Option Nat)
    (bits : List Bool) :
    ∀ (ys : List (List Bool)) (st : List (DAGResStep n)) (tb : List Bool → Option Nat),
      bits ∉ ys → (foldBoolsTbl stepFn ys st tb).2 bits = tb bits
  | [], _, _, _ => rfl
  | y :: ys', st, tb, hny => by
      simp only [foldBoolsTbl]
      have hne : bits ≠ y := fun h => hny (h ▸ List.mem_cons_self)
      have hny' : bits ∉ ys' := fun h => hny (List.mem_cons_of_mem y h)
      rw [foldBoolsTbl_not_mem stepFn bits ys' _ _ hny']
      have hbf : (bits == y) = false := beq_false_of_ne hne
      rw [ite_eq_right (by rw [hbf]; exact Bool.false_ne_true)]

private theorem foldBoolsTbl_spec {n : Nat}
    (stepFn : List (DAGResStep n) → List Bool → List (DAGResStep n) × Option Nat)
    (P_step : List (DAGResStep n) → Prop)
    (P_res : List (DAGResStep n) → List Bool → Option Nat → Prop)
    (hmono : ∀ steps1 steps2 σ res, P_step steps1 →
      (∀ i, i < steps1.length → steps2[i]? = steps1[i]?) →
      steps1.length ≤ steps2.length →
      P_res steps1 σ res → P_res steps2 σ res) :
    ∀ (xs : List (List Bool)) (steps0 : List (DAGResStep n))
      (tbl0 : List Bool → Option Nat),
      (∀ steps σ, σ ∈ xs → P_step steps →
        let (steps', res) := stepFn steps σ
        P_step steps' ∧ (∀ i, i < steps.length → steps'[i]? = steps[i]?) ∧
        steps.length ≤ steps'.length ∧ P_res steps' σ res) →
      xs.Nodup → P_step steps0 →
      (∀ bits, bits ∉ xs → P_res steps0 bits (tbl0 bits)) →
      let (steps1, tbl1) := foldBoolsTbl stepFn xs steps0 tbl0
      P_step steps1 ∧ (∀ i, i < steps0.length → steps1[i]? = steps0[i]?) ∧
      steps0.length ≤ steps1.length ∧
      (∀ bits, (bits ∈ xs ∨ (tbl1 bits = tbl0 bits)) → P_res steps1 bits (tbl1 bits))
  | [], steps0, tbl0, _, _, hP0, htbl0 => by
      dsimp only [foldBoolsTbl]
      refine ⟨hP0, ?_, Nat.le_refl _, ?_⟩
      · intro _ _; rfl
      · intro bits _; exact htbl0 bits (by simp)
  | σ :: rest, steps0, tbl0, hstepFn, hnd, hP0, htbl0 => by
      simp only [foldBoolsTbl]
      have hnd' := List.nodup_cons.mp hnd
      have hfn := hstepFn steps0 σ List.mem_cons_self hP0
      dsimp only at hfn
      obtain ⟨hP1, hget1, hlen1, hres1⟩ := hfn
      let tbl1 := fun bits => if bits == σ then (stepFn steps0 σ).2 else tbl0 bits
      have hih_tbl : ∀ bits, bits ∉ rest → P_res (stepFn steps0 σ).1 bits (tbl1 bits) := by
        intro bits hb_nrest
        dsimp only [tbl1]
        by_cases hbeq : bits = σ
        · subst hbeq
          rw [ite_eq_left (beq_self_eq_true bits)]
          exact hres1
        · have hne : (bits == σ) = false := beq_false_of_ne hbeq
          rw [ite_eq_right (by rw [hne]; exact Bool.false_ne_true)]
          have hb_ncons : bits ∉ σ :: rest := fun h => by
            rcases List.mem_cons.mp h with rfl | h'
            · exact hbeq rfl
            · exact hb_nrest h'
          exact hmono steps0 (stepFn steps0 σ).1 bits (tbl0 bits) hP0 hget1 hlen1
            (htbl0 bits hb_ncons)
      have ih := foldBoolsTbl_spec stepFn P_step P_res hmono rest
        (stepFn steps0 σ).1 tbl1 (fun st τ hτ => hstepFn st τ (List.mem_cons_of_mem σ hτ))
        hnd'.2 hP1 hih_tbl
      dsimp only at ih
      obtain ⟨hP2, hget2, hlen2, hres2⟩ := ih
      refine ⟨hP2, ?_, Nat.le_trans hlen1 hlen2, ?_⟩
      · intro i hi
        rw [hget2 i (Nat.lt_of_lt_of_le hi hlen1), hget1 i hi]
      · intro bits _
        by_cases hb_rest : bits ∈ rest
        · exact hres2 bits (Or.inl hb_rest)
        · have heq : (foldBoolsTbl stepFn rest (stepFn steps0 σ).1 tbl1).2 bits = tbl1 bits :=
            foldBoolsTbl_not_mem stepFn bits rest (stepFn steps0 σ).1 tbl1 hb_rest
          rw [heq]
          exact hmono _ _ bits (tbl1 bits) hP1 hget2 hlen2 (hih_tbl bits hb_rest)

private theorem foldBoolsTbl_steps_len {n : Nat}
    (stepFn : List (DAGResStep n) → List Bool → List (DAGResStep n) × Option Nat)
    (M : Nat) (hM : ∀ steps σ, (stepFn steps σ).1.length ≤ steps.length + M) :
    ∀ (xs : List (List Bool)) (steps0 : List (DAGResStep n))
      (tbl0 : List Bool → Option Nat),
      (foldBoolsTbl stepFn xs steps0 tbl0).1.length ≤ steps0.length + xs.length * M
  | [], steps0, _ => by simp [foldBoolsTbl]
  | σ :: rest, steps0, tbl0 => by
      simp only [foldBoolsTbl]
      have h1 := hM steps0 σ
      have h2 := foldBoolsTbl_steps_len stepFn M hM rest (stepFn steps0 σ).1
        (fun bits => if bits == σ then (stepFn steps0 σ).2 else tbl0 bits)
      simp only [List.length_cons, Nat.succ_mul]
      omega

/-! ## Section 2: Choice-Free Bottom-Up DP Compiler over Branch Decompositions -/

private def dpLeafStepFn {n : Nat} (B : List (Fin n)) (c_e : Clause n) (axIdx : Nat) :
    List (DAGResStep n) → List Bool → List (DAGResStep n) × Option Nat :=
  fun st bits =>
    let target := clauseOfBits B bits
    if c_e.all (fun lt => decide (lt ∈ target)) then
      (st ++ [DAGResStep.weaken axIdx target], some st.length)
    else
      (st, none)

private def dpLeafCompile {n : Nat} (F : CNF n) (e : Fin (cnfHypergraph F).numE)
    (steps0 : List (DAGResStep n)) :
    List (DAGResStep n) × (List Bool → Option Nat) :=
  let B := cnfBoundary F [e]
  let c_e := F[e.val]'e.isLt
  let axIdx := steps0.length
  let steps1 := steps0 ++ [DAGResStep.axiomClause c_e]
  foldBoolsTbl (dpLeafStepFn B c_e axIdx) (allBools B.length) steps1 (fun _ => none)

private theorem cutOrder_le_three_halves (w : Nat) : w ≤ 3 * w / 2 := by omega

private theorem stepDerivedWidth_le_of_clauseOfBits {n : Nat} (B : List (Fin n))
    (bits : List Bool) (idx W : Nat) (hB : B.length ≤ W) :
    stepDerivedWidth (DAGResStep.weaken idx (clauseOfBits B bits)) ≤ W := by
  dsimp only [stepDerivedWidth]
  exact Nat.le_trans (clauseWidth_le_length _) (Nat.le_trans (clauseOfBits_length_le B bits) hB)

private theorem clauseWidth_clauseOfBits_le {n : Nat} (B : List (Fin n)) (bits : List Bool)
    {W : Nat} (hB : B.length ≤ W) : clauseWidth (clauseOfBits B bits) ≤ W :=
  Nat.le_trans (clauseWidth_le_length _) (Nat.le_trans (clauseOfBits_length_le B bits) hB)

private theorem dpLeafCompile_spec {n : Nat} (F : CNF n) (W : Nat)
    (e : Fin (cnfHypergraph F).numE) (steps0 : List (DAGResStep n))
    (hB : (cnfBoundary F [e]).length ≤ W)
    (hok0 : StepStateOk F W (cnfWidth F) steps0) :
    StepStateOk F W (cnfWidth F) (dpLeafCompile F e steps0).1 ∧
    (∀ i, i < steps0.length → (dpLeafCompile F e steps0).1[i]? = steps0[i]?) ∧
    steps0.length ≤ (dpLeafCompile F e steps0).1.length ∧
    (dpLeafCompile F e steps0).1.length ≤ steps0.length + (1 + 2 ^ (cnfBoundary F [e]).length) ∧
    (∀ bits, bits.length = (cnfBoundary F [e]).length →
      match (dpLeafCompile F e steps0).2 bits with
      | some idx => idx < (dpLeafCompile F e steps0).1.length ∧
          ((dpLeafCompile F e steps0).1[idx]?.map DAGResStep.clause) =
            some (clauseOfBits (cnfBoundary F [e]) bits)
      | none => ¬ (F[e.val]'e.isLt).all
          (fun lt => decide (lt ∈ clauseOfBits (cnfBoundary F [e]) bits)) = true) := by
  dsimp only [dpLeafCompile]
  let B := cnfBoundary F [e]
  let c_e := F[e.val]'e.isLt
  let axIdx := steps0.length
  let steps1 := steps0 ++ [DAGResStep.axiomClause c_e]
  have hok1 : StepStateOk F W (cnfWidth F) steps1 := by
    have he_lt : e.val < F.length := e.isLt
    apply stepStateOk_snoc hok0 (DAGResStep.axiomClause c_e)
    · simp only [DAGResStep.isValid, c_e]
      exact decide_eq_true (List.getElem_mem he_lt)
    · simp [stepDerivedWidth]
    · exact Nat.le_trans (clauseWidth_le_cnfWidth_mem (List.getElem_mem he_lt)) (Nat.le_max_right _ _)
  have hax_lt : axIdx < steps1.length := by simp [steps1, axIdx]
  have hax_get : GetElem?.getElem? (steps1.map DAGResStep.clause) axIdx = some c_e :=
    getElem?_map_clause_self steps1 hax_lt (by simp [steps1, axIdx, DAGResStep.clause])
  let P_step : List (DAGResStep n) → Prop := fun st =>
    StepStateOk F W (cnfWidth F) st ∧
    steps1.length ≤ st.length ∧
    GetElem?.getElem? (st.map DAGResStep.clause) axIdx = some c_e
  let P_res : List (DAGResStep n) → List Bool → Option Nat → Prop := fun st bits res =>
    bits.length = B.length →
      match res with
      | some idx => idx < st.length ∧ (st[idx]?.map DAGResStep.clause) = some (clauseOfBits B bits)
      | none => ¬ c_e.all (fun lt => decide (lt ∈ clauseOfBits B bits)) = true
  have hmono : ∀ st1 st2 σ res, P_step st1 →
      (∀ i, i < st1.length → st2[i]? = st1[i]?) → st1.length ≤ st2.length →
      P_res st1 σ res → P_res st2 σ res := by
    intro st1 st2 σ res _ hget hlen hres hlenσ
    have hp := hres hlenσ
    cases res with
    | none => exact hp
    | some idx =>
        refine ⟨Nat.lt_of_lt_of_le hp.1 hlen, ?_⟩
        rw [hget idx hp.1]
        exact hp.2
  have hstepFn : ∀ st σ, σ ∈ allBools B.length → P_step st →
      let (st', res) := dpLeafStepFn B c_e axIdx st σ
      P_step st' ∧ (∀ i, i < st.length → st'[i]? = st[i]?) ∧
      st.length ≤ st'.length ∧ P_res st' σ res := by
    intro st σ _ ⟨hok_st, hlen_st, hax_st⟩
    dsimp only [dpLeafStepFn]
    by_cases hall : c_e.all (fun lt => decide (lt ∈ clauseOfBits B σ)) = true
    · rw [ite_eq_left hall]
      have hcw : clauseWidth (clauseOfBits B σ) ≤ max W (cnfWidth F) :=
        Nat.le_trans (clauseWidth_clauseOfBits_le B σ hB) (Nat.le_max_left _ _)
      have hval : (DAGResStep.weaken axIdx (clauseOfBits B σ)).isValid F (st.map DAGResStep.clause) = true := by
        simp [DAGResStep.isValid, hax_st, hall]
      have hok' : StepStateOk F W (cnfWidth F) (st ++ [DAGResStep.weaken axIdx (clauseOfBits B σ)]) :=
        stepStateOk_snoc hok_st _ hval (stepDerivedWidth_le_of_clauseOfBits B σ axIdx W hB) hcw
      refine ⟨⟨hok', Nat.le_trans hlen_st (by simp), ?_⟩, ?_, by simp, ?_⟩
      · rw [getElem?_map_clause_append_left st _ (Nat.lt_of_lt_of_le hax_lt hlen_st)]
        exact hax_st
      · intro i hi; exact List.getElem?_append_left hi
      · intro _
        refine ⟨by simp, ?_⟩
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
    · rw [ite_eq_right hall]
      exact ⟨⟨hok_st, hlen_st, hax_st⟩, fun _ _ => rfl, Nat.le_refl _, fun _ => hall⟩
  have hfold := foldBoolsTbl_spec (dpLeafStepFn B c_e axIdx) P_step P_res hmono (allBools B.length)
    steps1 (fun _ => none) hstepFn (allBools_nodup B.length)
    ⟨hok1, Nat.le_refl _, hax_get⟩ (fun bits hnb hlen =>
      False.elim (hnb (mem_allBools_of_length hlen)))
  have hlen_bd := foldBoolsTbl_steps_len (dpLeafStepFn B c_e axIdx) 1 (fun st σ => by
    dsimp only [dpLeafStepFn]
    by_cases hall : c_e.all (fun lt => decide (lt ∈ clauseOfBits B σ)) = true
    · rw [ite_eq_left hall]; simp
    · rw [ite_eq_right hall]; exact Nat.le_succ _) (allBools B.length) steps1 (fun _ => none)
  rw [allBools_length, Nat.mul_one] at hlen_bd
  obtain ⟨⟨hokF, _⟩, hgetF, hlenF, hresF⟩ := hfold
  refine ⟨hokF, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact (hgetF i (Nat.lt_of_lt_of_le hi (by simp [steps1]))).trans (List.getElem?_append_left hi)
  · exact Nat.le_trans (by simp [steps1]) hlenF
  · change (foldBoolsTbl (dpLeafStepFn B c_e axIdx) (allBools B.length) steps1 (fun _ => none)).1.length ≤
      steps0.length + (1 + 2 ^ B.length)
    simp only [steps1, List.length_append, List.length_singleton] at hlen_bd ⊢
    omega
  · intro bits hbl
    exact hresF bits (Or.inl (mem_allBools_of_length hbl)) hbl

private theorem leaf_completeness_of_all_false {n : Nat} (c : Clause n) (B : List (Fin n))
    (α : Fin n → Bool)
    (hfail : ¬ c.all (fun lt => decide (lt ∈ clauseOfBits B (B.map α))) = true) :
    ∃ β : Fin n → Bool, (∀ v ∈ B, β v = α v) ∧ c.eval β = true := by
  have hex : ∃ lt ∈ c, lt ∉ clauseOfBits B (B.map α) := by
    by_contra hnone
    apply hfail
    rw [List.all_eq_true]
    intro lt hlt
    apply decide_eq_true
    by_contra hn
    exact hnone ⟨lt, hlt, hn⟩
  obtain ⟨lt, hlt_mem, hlt_nmem⟩ := hex
  by_cases hvB : lt.var ∈ B
  · have hsign : lt.sign = α lt.var := by
      by_contra hne
      apply hlt_nmem
      rw [mem_clauseOfBits_map_iff]
      refine ⟨lt.var, hvB, ?_⟩
      cases lt with
      | mk v s =>
          dsimp only at hne hvB ⊢
          cases hb : α v <;> cases hs : s <;> simp_all
    refine ⟨α, fun _ _ => rfl, ?_⟩
    rw [Clause.eval, List.any_eq_true]
    exact ⟨lt, hlt_mem, by simp [Lit.eval, hsign]⟩
  · refine ⟨fun v => if v = lt.var then lt.sign else α v, ?_, ?_⟩
    · intro v hv
      have hne : v ≠ lt.var := fun h => hvB (h ▸ hv)
      exact ite_eq_right hne
    · rw [Clause.eval, List.any_eq_true]
      exact ⟨lt, hlt_mem, by simp [Lit.eval]⟩

private def dpElim {n : Nat} (tblL tblR : List Bool → Option Nat)
    (B B_L B_R : List (Fin n)) (bitsB : List Bool) :
    List (DAGResStep n) → List (Fin n) → List Bool → List (Fin n) →
      List (DAGResStep n) × Option Nat
  | steps, accVars, accBits, [] =>
      let σ := evalPairs (B.zip bitsB ++ accVars.zip accBits)
      let c := clauseOfBits B bitsB ++ clauseOfBits accVars accBits
      match tblL (B_L.map σ) with
      | some iL => (steps ++ [DAGResStep.weaken iL c], some steps.length)
      | none =>
          match tblR (B_R.map σ) with
          | some iR => (steps ++ [DAGResStep.weaken iR c], some steps.length)
          | none => (steps, none)
  | steps, accVars, accBits, v :: ds =>
      let (steps1, resL) := dpElim tblL tblR B B_L B_R bitsB steps (v :: accVars) (false :: accBits) ds
      let (steps2, resR) := dpElim tblL tblR B B_L B_R bitsB steps1 (v :: accVars) (true :: accBits) ds
      match resL, resR with
      | some iL, some iR =>
          let cP := clauseOfBits B bitsB ++ clauseOfBits accVars accBits
          (steps2 ++ [DAGResStep.resolve v iL iR cP], some steps2.length)
      | _, _ => (steps2, none)

private theorem dpElim_steps_le {n : Nat} (tblL tblR : List Bool → Option Nat)
    (B B_L B_R : List (Fin n)) (bitsB : List Bool) :
    ∀ (remD : List (Fin n)) (steps : List (DAGResStep n))
      (accVars : List (Fin n)) (accBits : List Bool),
      (dpElim tblL tblR B B_L B_R bitsB steps accVars accBits remD).1.length ≤
        steps.length + (2 ^ (remD.length + 1) - 1)
  | [], steps, accVars, accBits => by
      dsimp only [dpElim]
      split
      · simp
      · split
        · simp
        · simp
  | v :: ds, steps, accVars, accBits => by
      dsimp only [dpElim]
      have h1 := dpElim_steps_le tblL tblR B B_L B_R bitsB ds steps (v :: accVars) (false :: accBits)
      have h2 := dpElim_steps_le tblL tblR B B_L B_R bitsB ds
        (dpElim tblL tblR B B_L B_R bitsB steps (v :: accVars) (false :: accBits) ds).1
        (v :: accVars) (true :: accBits)
      have hp : 1 ≤ 2 ^ (ds.length + 1) := Nat.one_le_pow _ _ (by decide)
      have hpow : 2 ^ (ds.length + 1 + 1) = 2 ^ (ds.length + 1) + 2 ^ (ds.length + 1) := by
        rw [Nat.pow_succ, Nat.mul_two]
      simp only [List.length_cons]
      cases hL : (dpElim tblL tblR B B_L B_R bitsB steps (v :: accVars) (false :: accBits) ds).2 <;>
      cases hR : (dpElim tblL tblR B B_L B_R bitsB
        (dpElim tblL tblR B B_L B_R bitsB steps (v :: accVars) (false :: accBits) ds).1
        (v :: accVars) (true :: accBits) ds).2
      · dsimp only; omega
      · dsimp only; omega
      · dsimp only; omega
      · simp only [List.length_append, List.length_singleton]; omega

private theorem subset_clauseOfBits_of_vars_sub {n : Nat} (S B accVars : List (Fin n))
    (σ : Fin n → Bool) (bitsB accBits : List Bool)
    (hB_map : B.map σ = bitsB) (hacc_map : accVars.map σ = accBits)
    (hsub : ∀ v ∈ S, v ∈ B ∨ v ∈ accVars) :
    (clauseOfBits S (S.map σ)).all
      (fun lt => decide (lt ∈ clauseOfBits B bitsB ++ clauseOfBits accVars accBits)) = true := by
  rw [List.all_eq_true]
  intro lt hlt
  rw [mem_clauseOfBits_map_iff] at hlt
  obtain ⟨v, hvS, rfl⟩ := hlt
  apply decide_eq_true
  rw [List.mem_append]
  rcases hsub v hvS with hvB | hvA
  · left
    rw [← hB_map, mem_clauseOfBits_map_iff]
    exact ⟨v, hvB, rfl⟩
  · right
    rw [← hacc_map, mem_clauseOfBits_map_iff]
    exact ⟨v, hvA, rfl⟩

private theorem dpElim_valid_and_complete {n : Nat} (F : CNF n) (W : Nat)
    (tblL tblR : List Bool → Option Nat)
    (B B_L B_R : List (Fin n)) (bitsB : List Bool)
    (steps0 : List (DAGResStep n))
    (hB_nd : B.Nodup) (hbitsB : bitsB.length = B.length)
    (htblL : ∀ bits idx, bits.length = B_L.length → tblL bits = some idx →
      idx < steps0.length ∧ (steps0[idx]?.map DAGResStep.clause) = some (clauseOfBits B_L bits))
    (htblR : ∀ bits idx, bits.length = B_R.length → tblR bits = some idx →
      idx < steps0.length ∧ (steps0[idx]?.map DAGResStep.clause) = some (clauseOfBits B_R bits)) :
    ∀ (remD : List (Fin n)) (steps : List (DAGResStep n))
      (accVars : List (Fin n)) (accBits : List Bool),
      accVars.Nodup →
      remD.Nodup →
      accBits.length = accVars.length →
      (∀ v ∈ accVars, v ∉ B) →
      (∀ v ∈ remD, v ∉ B ∧ v ∉ accVars) →
      (∀ v ∈ B_L, v ∈ B ∨ v ∈ accVars ∨ v ∈ remD) →
      (∀ v ∈ B_R, v ∈ B ∨ v ∈ accVars ∨ v ∈ remD) →
      B.length + accVars.length + remD.length ≤ W →
      StepStateOk F W (cnfWidth F) steps →
      steps0.length ≤ steps.length →
      (∀ i, i < steps0.length → steps[i]? = steps0[i]?) →
      let (steps', res) := dpElim tblL tblR B B_L B_R bitsB steps accVars accBits remD
      StepStateOk F W (cnfWidth F) steps' ∧
      steps.length ≤ steps'.length ∧
      (∀ i, i < steps.length → steps'[i]? = steps[i]?) ∧
      match res with
      | some idx =>
          idx < steps'.length ∧
          (steps'[idx]?.map DAGResStep.clause) =
            some (clauseOfBits B bitsB ++ clauseOfBits accVars accBits)
      | none =>
          ∃ (fullVars : List (Fin n)) (fullBits : List Bool),
            fullVars.Nodup ∧ fullBits.length = fullVars.length ∧
            (∀ v ∈ fullVars, v ∉ B) ∧
            (∀ v ∈ B_L, v ∈ B ∨ v ∈ fullVars) ∧
            (∀ v ∈ B_R, v ∈ B ∨ v ∈ fullVars) ∧
            tblL (B_L.map (evalPairs (B.zip bitsB ++ fullVars.zip fullBits))) = none ∧
            tblR (B_R.map (evalPairs (B.zip bitsB ++ fullVars.zip fullBits))) = none
  | [], steps, accVars, accBits, hacc_nd, _, hacc_len, hacc_disj, _, hL_sub, hR_sub, hW,
      hok, hlen0, hget0 => by
      dsimp only [dpElim]
      let σ := evalPairs (B.zip bitsB ++ accVars.zip accBits)
      let c := clauseOfBits B bitsB ++ clauseOfBits accVars accBits
      have hB_map : B.map σ = bitsB := map_evalPairs_append_fst B accVars bitsB accBits hB_nd hbitsB
      have hacc_map : accVars.map σ = accBits :=
        map_evalPairs_append_snd B accVars bitsB accBits hacc_nd hacc_len hacc_disj
      have hcw_le : clauseWidth c ≤ W := by
        refine Nat.le_trans (clauseWidth_le_length c) ?_
        dsimp only [c]
        rw [List.length_append]
        have h1 := clauseOfBits_length_le B bitsB
        have h2 := clauseOfBits_length_le accVars accBits
        simp only [List.length_nil, Nat.add_zero] at hW
        omega
      have hnw_le : ∀ idx, stepDerivedWidth (DAGResStep.weaken idx c) ≤ W := fun _ => hcw_le
      have hcw_max : clauseWidth c ≤ max W (cnfWidth F) := Nat.le_trans hcw_le (Nat.le_max_left _ _)
      have hL_sub' : ∀ v ∈ B_L, v ∈ B ∨ v ∈ accVars := fun v hv => by
        rcases hL_sub v hv with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · cases h
      have hR_sub' : ∀ v ∈ B_R, v ∈ B ∨ v ∈ accVars := fun v hv => by
        rcases hR_sub v hv with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · cases h
      cases hL : tblL (B_L.map σ) with
      | some iL =>
          obtain ⟨hiL_lt, hiL_get⟩ := htblL (B_L.map σ) iL (by simp) hL
          have hiL_cur :
              GetElem?.getElem? (steps.map DAGResStep.clause) iL = some (clauseOfBits B_L (B_L.map σ)) := by
            rw [List.getElem?_map, hget0 iL hiL_lt, ← List.getElem?_map,
              List.getElem?_map, hiL_get]
          have hall : (clauseOfBits B_L (B_L.map σ)).all (fun lt => decide (lt ∈ c)) = true :=
            subset_clauseOfBits_of_vars_sub B_L B accVars σ bitsB accBits hB_map hacc_map hL_sub'
          have hval : (DAGResStep.weaken iL c).isValid F (steps.map DAGResStep.clause) = true := by
            simp [DAGResStep.isValid, hiL_cur, hall]
          refine ⟨stepStateOk_snoc hok _ hval (hnw_le iL) hcw_max, by simp,
            fun i hi => List.getElem?_append_left hi, by simp, ?_⟩
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          rfl
      | none =>
          cases hR : tblR (B_R.map σ) with
          | some iR =>
              obtain ⟨hiR_lt, hiR_get⟩ := htblR (B_R.map σ) iR (by simp) hR
              have hiR_cur :
                  GetElem?.getElem? (steps.map DAGResStep.clause) iR = some (clauseOfBits B_R (B_R.map σ)) := by
                rw [List.getElem?_map, hget0 iR hiR_lt, ← List.getElem?_map,
                  List.getElem?_map, hiR_get]
              have hall : (clauseOfBits B_R (B_R.map σ)).all (fun lt => decide (lt ∈ c)) = true :=
                subset_clauseOfBits_of_vars_sub B_R B accVars σ bitsB accBits hB_map hacc_map hR_sub'
              have hval : (DAGResStep.weaken iR c).isValid F (steps.map DAGResStep.clause) = true := by
                simp [DAGResStep.isValid, hiR_cur, hall]
              refine ⟨stepStateOk_snoc hok _ hval (hnw_le iR) hcw_max, by simp,
                fun i hi => List.getElem?_append_left hi, by simp, ?_⟩
              rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
              rfl
          | none =>
              exact ⟨hok, Nat.le_refl _, fun _ _ => rfl, accVars, accBits, hacc_nd, hacc_len,
                hacc_disj, hL_sub', hR_sub', hL, hR⟩
  | v :: ds, steps, accVars, accBits, hacc_nd, hrem_nd, hacc_len, hacc_disj, hrem_disj,
      hL_sub, hR_sub, hW, hok, hlen0, hget0 => by
      dsimp only [dpElim]
      have hv_nB : v ∉ B := (hrem_disj v List.mem_cons_self).1
      have hv_nacc : v ∉ accVars := (hrem_disj v List.mem_cons_self).2
      have hnd_v : (v :: accVars).Nodup := List.nodup_cons.mpr ⟨hv_nacc, hacc_nd⟩
      have hrem_nd' := (List.nodup_cons.mp hrem_nd).2
      have hdisj_v : ∀ u ∈ v :: accVars, u ∉ B := fun u hu => by
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hv_nB
        · exact hacc_disj u hu'
      have hdisj_ds : ∀ u ∈ ds, u ∉ B ∧ u ∉ v :: accVars := fun u hu =>
        have h1 := hrem_disj u (List.mem_cons_of_mem v hu)
        ⟨h1.1, fun hu' => by
          rcases List.mem_cons.mp hu' with rfl | hu''
          · exact (List.nodup_cons.mp hrem_nd).1 hu
          · exact h1.2 hu''⟩
      have hL_sub' : ∀ u ∈ B_L, u ∈ B ∨ u ∈ v :: accVars ∨ u ∈ ds := fun u hu => by
        rcases hL_sub u hu with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (List.mem_cons_of_mem v h))
        · rcases List.mem_cons.mp h with rfl | h'
          · exact Or.inr (Or.inl List.mem_cons_self)
          · exact Or.inr (Or.inr h')
      have hR_sub' : ∀ u ∈ B_R, u ∈ B ∨ u ∈ v :: accVars ∨ u ∈ ds := fun u hu => by
        rcases hR_sub u hu with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (List.mem_cons_of_mem v h))
        · rcases List.mem_cons.mp h with rfl | h'
          · exact Or.inr (Or.inl List.mem_cons_self)
          · exact Or.inr (Or.inr h')
      have hW' : B.length + (v :: accVars).length + ds.length ≤ W := by
        simp only [List.length_cons] at hW ⊢; omega
      have ihL := dpElim_valid_and_complete F W tblL tblR B B_L B_R bitsB steps0 hB_nd hbitsB
        htblL htblR ds steps (v :: accVars) (false :: accBits) hnd_v hrem_nd'
        (by simpa using hacc_len) hdisj_v hdisj_ds hL_sub' hR_sub' hW' hok hlen0 hget0
      dsimp only at ihL
      obtain ⟨hok1, hlen1, hget1, hresL⟩ := ihL
      let steps1 := (dpElim tblL tblR B B_L B_R bitsB steps (v :: accVars) (false :: accBits) ds).1
      have hlen0_1 : steps0.length ≤ steps1.length := Nat.le_trans hlen0 hlen1
      have hget0_1 : ∀ i, i < steps0.length → steps1[i]? = steps0[i]? := fun i hi => by
        rw [hget1 i (Nat.lt_of_lt_of_le hi hlen0), hget0 i hi]
      have ihR := dpElim_valid_and_complete F W tblL tblR B B_L B_R bitsB steps0 hB_nd hbitsB
        htblL htblR ds steps1 (v :: accVars) (true :: accBits) hnd_v hrem_nd'
        (by simpa using hacc_len) hdisj_v hdisj_ds hL_sub' hR_sub' hW' hok1 hlen0_1 hget0_1
      dsimp only at ihR
      obtain ⟨hok2, hlen2, hget2, hresR⟩ := ihR
      let steps2 := (dpElim tblL tblR B B_L B_R bitsB steps1 (v :: accVars) (true :: accBits) ds).1
      cases hEL : (dpElim tblL tblR B B_L B_R bitsB steps (v :: accVars) (false :: accBits) ds).2 with
      | none =>
          rw [hEL] at hresL
          obtain ⟨fV, fB, hfV_nd, hfB_len, hf_nB, hfL, hfR, htL, htR⟩ := hresL
          exact ⟨hok2, Nat.le_trans hlen1 hlen2, fun i hi => by
            rw [hget2 i (Nat.lt_of_lt_of_le hi hlen1), hget1 i hi],
            fV, fB, hfV_nd, hfB_len, hf_nB, hfL, hfR, htL, htR⟩
      | some iL =>
          rw [hEL] at hresL
          obtain ⟨hiL_lt, hiL_get⟩ := hresL
          cases hER : (dpElim tblL tblR B B_L B_R bitsB steps1 (v :: accVars) (true :: accBits) ds).2 with
          | none =>
              rw [hER] at hresR
              obtain ⟨fV, fB, hfV_nd, hfB_len, hf_nB, hfL, hfR, htL, htR⟩ := hresR
              exact ⟨hok2, Nat.le_trans hlen1 hlen2, fun i hi => by
                rw [hget2 i (Nat.lt_of_lt_of_le hi hlen1), hget1 i hi],
                fV, fB, hfV_nd, hfB_len, hf_nB, hfL, hfR, htL, htR⟩
          | some iR =>
              rw [hER] at hresR
              obtain ⟨hiR_lt, hiR_get⟩ := hresR
              let cP := clauseOfBits B bitsB ++ clauseOfBits accVars accBits
              let cL := clauseOfBits B bitsB ++ clauseOfBits (v :: accVars) (false :: accBits)
              let cR := clauseOfBits B bitsB ++ clauseOfBits (v :: accVars) (true :: accBits)
              have hiL_get2 : GetElem?.getElem? (steps2.map DAGResStep.clause) iL = some cL := by
                rw [List.getElem?_map, hget2 iL hiL_lt, ← List.getElem?_map, List.getElem?_map, hiL_get]
              have hiR_get2 : GetElem?.getElem? (steps2.map DAGResStep.clause) iR = some cR := by
                rw [List.getElem?_map, hiR_get]
              have hcL_pos : ({ var := v, sign := true } : Lit n) ∈ cL := by
                simp [cL, clauseOfBits]
              have hcR_neg : ({ var := v, sign := false } : Lit n) ∈ cR := by
                simp [cR, clauseOfBits]
              have hall_L : cL.all (fun lt =>
                  decide (lt = { var := v, sign := true }) || decide (lt ∈ cP)) = true := by
                rw [List.all_eq_true]
                intro lt hlt
                simp only [cL, clauseOfBits, Bool.not_false, List.mem_append, List.mem_cons] at hlt
                rcases hlt with h | rfl | h
                · simp [cP, h]
                · simp
                · simp [cP, h]
              have hall_R : cR.all (fun lt =>
                  decide (lt = { var := v, sign := false }) || decide (lt ∈ cP)) = true := by
                rw [List.all_eq_true]
                intro lt hlt
                simp only [cR, clauseOfBits, Bool.not_true, List.mem_append, List.mem_cons] at hlt
                rcases hlt with h | rfl | h
                · simp [cP, h]
                · simp
                · simp [cP, h]
              have hval : (DAGResStep.resolve v iL iR cP).isValid F (steps2.map DAGResStep.clause) = true := by
                simp [DAGResStep.isValid, hiL_get2, hiR_get2, hcL_pos, hcR_neg, hall_L, hall_R]
              have hcw_le : clauseWidth cP ≤ W := by
                refine Nat.le_trans (clauseWidth_le_length cP) ?_
                dsimp only [cP]
                rw [List.length_append]
                have h1 := clauseOfBits_length_le B bitsB
                have h2 := clauseOfBits_length_le accVars accBits
                omega
              have hok3 : StepStateOk F W (cnfWidth F) (steps2 ++ [DAGResStep.resolve v iL iR cP]) :=
                stepStateOk_snoc hok2 _ hval hcw_le (Nat.le_trans hcw_le (Nat.le_max_left _ _))
              refine ⟨hok3, Nat.le_trans hlen1 (Nat.le_trans hlen2 ?_), ?_, by simp, ?_⟩
              · dsimp only [steps1, steps2]
                simp
              · intro i hi
                rw [List.getElem?_append_left (Nat.lt_of_lt_of_le hi (Nat.le_trans hlen1 hlen2)),
                  hget2 i (Nat.lt_of_lt_of_le hi hlen1), hget1 i hi]
              · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
                rfl

private def dpCompile {n : Nat} (F : CNF n) :
    BTree (Fin (cnfHypergraph F).numE) → List (DAGResStep n) →
      List (DAGResStep n) × (List Bool → Option Nat)
  | BTree.leaf e, steps0 => dpLeafCompile F e steps0
  | BTree.node l r, steps0 =>
      let (stepsL, tblL) := dpCompile F l steps0
      let (stepsLR, tblR) := dpCompile F r stepsL
      let B := cnfBoundary F (l.leaves ++ r.leaves)
      let B_L := cnfBoundary F l.leaves
      let B_R := cnfBoundary F r.leaves
      let U := canonSubset n fun v => memBool v B || memBool v B_L || memBool v B_R
      let D := U.filter fun v => !memBool v B
      let stepFn : List (DAGResStep n) → List Bool → List (DAGResStep n) × Option Nat :=
        fun st bitsB => dpElim tblL tblR B B_L B_R bitsB st [] [] D
      foldBoolsTbl stepFn (allBools B.length) stepsLR (fun _ => none)

private theorem BTree_size_pos {α : Type} : ∀ t : BTree α, 1 ≤ t.size
  | BTree.leaf _ => Nat.le_refl 1
  | BTree.node l r => by
      have := BTree_size_pos l
      simp only [BTree.size]
      omega

private theorem BTree_size_eq_two_leaves_sub_one {α : Type} :
    ∀ t : BTree α, t.size + 1 = 2 * t.leaves.length
  | BTree.leaf _ => rfl
  | BTree.node l r => by
      have hl := BTree_size_eq_two_leaves_sub_one l
      have hr := BTree_size_eq_two_leaves_sub_one r
      simp only [BTree.size, BTree.leaves, List.length_append]
      omega

private theorem eq_on_mem_of_map_eq {α β : Type} (f g : α → β) :
    ∀ {xs : List α}, xs.map f = xs.map g → ∀ x ∈ xs, f x = g x
  | [], _, _, hx => by cases hx
  | a :: xs, h, x, hx => by
      simp only [List.map_cons, List.cons.injEq] at h
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact h.1
      · exact eq_on_mem_of_map_eq f g h.2 x hx'

private theorem mem_cutBoundary_union_left (H : FiniteHypergraph)
    (l r : List (Fin H.numE)) (v : Fin H.numV) :
    v ∈ cutBoundary H (l ++ r) → v ∈ cutBoundary H l ∨ v ∈ cutBoundary H r := by
  rw [mem_cutBoundary_iff, mem_cutBoundary_iff, mem_cutBoundary_iff]
  rintro ⟨⟨e₁, he₁, hi₁⟩, ⟨e₂, he₂, hi₂⟩⟩
  rw [List.mem_append] at he₁
  rcases he₁ with hl | hr
  · exact Or.inl ⟨⟨e₁, hl, hi₁⟩, ⟨e₂, fun h => he₂ (List.mem_append_left r h), hi₂⟩⟩
  · exact Or.inr ⟨⟨e₁, hr, hi₁⟩, ⟨e₂, fun h => he₂ (List.mem_append_right l h), hi₂⟩⟩

private theorem dpCompile_spec {n : Nat} (F : CNF n) (w : Nat) :
    ∀ (t : BTree (Fin (cnfHypergraph F).numE)) (steps0 : List (DAGResStep n)),
      t.leaves.Nodup →
      cutOrder (cnfHypergraph F) t.leaves ≤ w →
      t.internalOrder (cnfHypergraph F) ≤ w →
      StepStateOk F (3 * w / 2) (cnfWidth F) steps0 →
      let B := cnfBoundary F t.leaves
      let (steps1, tbl1) := dpCompile F t steps0
      StepStateOk F (3 * w / 2) (cnfWidth F) steps1 ∧
      steps0.length ≤ steps1.length ∧
      (∀ i, i < steps0.length → steps1[i]? = steps0[i]?) ∧
      steps1.length ≤ steps0.length + 2 * t.size * 2 ^ (3 * w / 2) ∧
      (∀ bits, bits.length = B.length →
        match tbl1 bits with
        | some idx => idx < steps1.length ∧
            (steps1[idx]?.map DAGResStep.clause) = some (clauseOfBits B bits)
        | none => ∃ (σ : Fin n → Bool), B.map σ = bits ∧
            ∃ (β : Fin n → Bool), (∀ v ∈ B, β v = σ v) ∧
              ∀ e ∈ t.leaves, (F[e.val]'e.isLt).eval β = true)
  | BTree.leaf e, steps0, _, hcut, _, hok0 => by
      dsimp only [dpCompile]
      have hB : (cnfBoundary F [e]).length ≤ 3 * w / 2 :=
        Nat.le_trans hcut (cutOrder_le_three_halves w)
      have hl := dpLeafCompile_spec F (3 * w / 2) e steps0 hB hok0
      obtain ⟨hok1, hget1, hle1, hlen1, hres1⟩ := hl
      refine ⟨hok1, hle1, hget1, ?_, ?_⟩
      · have hpow : 2 ^ (cnfBoundary F [e]).length ≤ 2 ^ (3 * w / 2) :=
          Nat.pow_le_pow_right (by decide) hB
        have h1pow : 1 ≤ 2 ^ (3 * w / 2) := Nat.one_le_pow _ _ (by decide)
        simp only [BTree.size]
        omega
      · intro bits hbl
        dsimp only [BTree.leaves] at hbl ⊢
        have hbits := hres1 bits hbl
        cases ht : (dpLeafCompile F e steps0).2 bits with
        | some idx =>
            rw [ht] at hbits
            exact hbits
        | none =>
            rw [ht] at hbits
            have hB_nd : (cnfBoundary F [e]).Nodup := cnfBoundary_nodup F [e]
            let σ := evalPairs ((cnfBoundary F [e]).zip bits)
            have hmap : (cnfBoundary F [e]).map σ = bits :=
              map_evalPairs_eq _ bits hB_nd hbl
            have hfail : ¬ (F[e.val]'e.isLt).all (fun lt =>
                decide (lt ∈ clauseOfBits (cnfBoundary F [e])
                  ((cnfBoundary F [e]).map σ))) = true := by
              rw [hmap]; exact hbits
            obtain ⟨β, hβ_eq, hβ_sat⟩ :=
              leaf_completeness_of_all_false (F[e.val]'e.isLt)
                (cnfBoundary F [e]) σ hfail
            refine ⟨σ, hmap, β, hβ_eq, ?_⟩
            intro e' he'
            rcases List.mem_singleton.mp he' with rfl
            exact hβ_sat
  | BTree.node l r, steps0, hnd, hcut, hord, hok0 => by
      dsimp only [dpCompile]
      let H := cnfHypergraph F
      have hnd_L : l.leaves.Nodup := List.Nodup.of_append_left hnd
      have hnd_R : r.leaves.Nodup := List.Nodup.of_append_right hnd
      have hord' := (BTree.internalOrder_le_iff H w (BTree.node l r)).mp hord
      obtain ⟨hcut_L, hcut_R, hord_L, hord_R⟩ := hord'
      have ihL := dpCompile_spec F w l steps0 hnd_L hcut_L hord_L hok0
      dsimp only at ihL
      obtain ⟨hokL, hleL, hgetL, hlenL, htblL⟩ := ihL
      let stepsL := (dpCompile F l steps0).1
      let tblL := (dpCompile F l steps0).2
      have ihR := dpCompile_spec F w r stepsL hnd_R hcut_R hord_R hokL
      dsimp only at ihR
      obtain ⟨hokLR, hleR, hgetR, hlenR, htblR⟩ := ihR
      let stepsLR := (dpCompile F r stepsL).1
      let tblR := (dpCompile F r stepsL).2
      let B := cnfBoundary F (l.leaves ++ r.leaves)
      let B_L := cnfBoundary F l.leaves
      let B_R := cnfBoundary F r.leaves
      let U := canonSubset n fun v => memBool v B || memBool v B_L || memBool v B_R
      let D := U.filter fun v => !memBool v B
      have hB_nd : B.Nodup := cnfBoundary_nodup F _
      have hU_nd : U.Nodup := canonSubset_nodup _ _
      have hD_nd : D.Nodup := hU_nd.filter _
      have h3way := three_way_boundary_card_le H l.leaves r.leaves hnd
      dsimp only at h3way
      have hU_le : U.length ≤ 3 * w / 2 := by
        have hsum : B.length + B_L.length + B_R.length ≤ 3 * w := by
          have h1 : B.length ≤ w := hcut
          have h2 : B_L.length ≤ w := hcut_L
          have h3 : B_R.length ≤ w := hcut_R
          omega
        exact Nat.le_trans h3way (Nat.div_le_div_right hsum)
      have hD_disj : ∀ v ∈ D, v ∉ B := fun v hv hvB => by
        have hf := (List.mem_filter.mp hv).2
        have hm : memBool v B = true :=
          List.any_eq_true.mpr ⟨v, hvB, decide_eq_true rfl⟩
        rw [hm] at hf
        simp at hf
      have hU_sub : ∀ v ∈ U, v ∈ B ∨ v ∈ D := fun v hv => by
        by_cases hvB : v ∈ B
        · exact Or.inl hvB
        · have hm : memBool v B = false := by
            cases h : memBool v B with
            | false => rfl
            | true =>
                exfalso
                obtain ⟨u, hu, hu_eq⟩ := List.any_eq_true.mp h
                exact hvB (decide_eq_true_eq.mp hu_eq ▸ hu)
          exact Or.inr (List.mem_filter.mpr ⟨hv, by simp [hm]⟩)
      have hBD_len : B.length + D.length ≤ U.length := by
        have hndBD : (B ++ D).Nodup :=
          List.nodup_append.mpr ⟨hB_nd, hD_nd, fun a ha b hb heq => hD_disj b hb (heq ▸ ha)⟩
        have hsub : ∀ v ∈ B ++ D, v ∈ U := fun v hv => by
          rw [List.mem_append] at hv
          rcases hv with hvB | hvD
          · rw [mem_canonSubset]
            have hm : memBool v B = true := List.any_eq_true.mpr ⟨v, hvB, decide_eq_true rfl⟩
            simp [hm]
          · exact (List.mem_filter.mp hvD).1
        simpa [List.length_append] using list_inj_length_le (B ++ D) U hndBD id hsub (fun _ _ _ _ h => h)
      have hBD_W : B.length + ([] : List (Fin n)).length + D.length ≤ 3 * w / 2 := by
        simp only [List.length_nil, Nat.add_zero]
        exact Nat.le_trans hBD_len hU_le
      have hL_sub_BD : ∀ v ∈ B_L, v ∈ B ∨ v ∈ ([] : List (Fin n)) ∨ v ∈ D := fun v hv => by
        have hvU : v ∈ U := by
          rw [mem_canonSubset]
          have hm : memBool v B_L = true := List.any_eq_true.mpr ⟨v, hv, decide_eq_true rfl⟩
          simp [hm]
        rcases hU_sub v hvU with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      have hR_sub_BD : ∀ v ∈ B_R, v ∈ B ∨ v ∈ ([] : List (Fin n)) ∨ v ∈ D := fun v hv => by
        have hvU : v ∈ U := by
          rw [mem_canonSubset]
          have hm : memBool v B_R = true := List.any_eq_true.mpr ⟨v, hv, decide_eq_true rfl⟩
          simp [hm]
        rcases hU_sub v hvU with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      have htblL_LR : ∀ bits idx, bits.length = B_L.length → tblL bits = some idx →
          idx < stepsLR.length ∧
            (stepsLR[idx]?.map DAGResStep.clause) = some (clauseOfBits B_L bits) := by
        intro bits idx hlen hsome
        have h0 := htblL bits hlen
        dsimp only [tblL] at hsome
        rw [hsome] at h0
        refine ⟨Nat.lt_of_lt_of_le h0.1 hleR, ?_⟩
        rw [hgetR idx h0.1]
        exact h0.2
      have htblR_LR : ∀ bits idx, bits.length = B_R.length → tblR bits = some idx →
          idx < stepsLR.length ∧
            (stepsLR[idx]?.map DAGResStep.clause) = some (clauseOfBits B_R bits) := by
        intro bits idx hlen hsome
        have h0 := htblR bits hlen
        dsimp only [tblR] at hsome
        rw [hsome] at h0
        exact h0
      let stepFn : List (DAGResStep n) → List Bool → List (DAGResStep n) × Option Nat :=
        fun st bitsB => dpElim tblL tblR B B_L B_R bitsB st [] [] D
      let P_step : List (DAGResStep n) → Prop := fun st =>
        StepStateOk F (3 * w / 2) (cnfWidth F) st ∧
        stepsLR.length ≤ st.length ∧
        (∀ i, i < stepsLR.length → st[i]? = stepsLR[i]?)
      let P_res : List (DAGResStep n) → List Bool → Option Nat → Prop := fun st bits res =>
        bits.length = B.length →
          match res with
          | some idx => idx < st.length ∧
              (st[idx]?.map DAGResStep.clause) = some (clauseOfBits B bits)
          | none => ∃ (σ : Fin n → Bool), B.map σ = bits ∧
              ∃ (β : Fin n → Bool), (∀ v ∈ B, β v = σ v) ∧
                ∀ e ∈ l.leaves ++ r.leaves, (F[e.val]'e.isLt).eval β = true
      have hmono : ∀ st1 st2 σ res, P_step st1 →
          (∀ i, i < st1.length → st2[i]? = st1[i]?) → st1.length ≤ st2.length →
          P_res st1 σ res → P_res st2 σ res := by
        intro st1 st2 σ res _ hget hlen hres hbl
        have hp := hres hbl
        cases res with
        | none => exact hp
        | some idx =>
            refine ⟨Nat.lt_of_lt_of_le hp.1 hlen, ?_⟩
            rw [hget idx hp.1]
            exact hp.2
      have hstepFn : ∀ st σ, σ ∈ allBools B.length → P_step st →
          let (st', res) := stepFn st σ
          P_step st' ∧ (∀ i, i < st.length → st'[i]? = st[i]?) ∧
          st.length ≤ st'.length ∧ P_res st' σ res := by
        intro st σ hmem ⟨hok_st, hlen_st, hget_st⟩
        have hbl : σ.length = B.length := mem_allBools_len hmem
        have helim := dpElim_valid_and_complete F (3 * w / 2) tblL tblR B B_L B_R σ stepsLR
          hB_nd hbl htblL_LR htblR_LR D st [] [] List.nodup_nil hD_nd rfl
          (fun _ h => by cases h) (fun v hv => ⟨hD_disj v hv, fun h => by cases h⟩)
          hL_sub_BD hR_sub_BD hBD_W hok_st hlen_st hget_st
        dsimp only at helim
        obtain ⟨hok', hle', hget', hres'⟩ := helim
        refine ⟨⟨hok', Nat.le_trans hlen_st hle', fun i hi => by
          rw [hget' i (Nat.lt_of_lt_of_le hi hlen_st), hget_st i hi]⟩, hget', hle', ?_⟩
        intro _
        cases hres_eq : (dpElim tblL tblR B B_L B_R σ st [] [] D).2 with
        | some idx =>
            rw [hres_eq] at hres'
            simpa [clauseOfBits] using hres'
        | none =>
            rw [hres_eq] at hres'
            obtain ⟨fV, fB, hfV_nd, hfB_len, hf_nB, _, _, htL_none, htR_none⟩ := hres'
            let γ := evalPairs (B.zip σ ++ fV.zip fB)
            have hγ_B : B.map γ = σ := map_evalPairs_append_fst B fV σ fB hB_nd hbl
            have hγ_L := htblL (B_L.map γ) (by simp [B_L])
            dsimp only [tblL] at htL_none
            rw [htL_none] at hγ_L
            obtain ⟨σ_L, hσL_map, β_L, hβL_eq, hβL_sat⟩ := hγ_L
            have hγ_R := htblR (B_R.map γ) (by simp [B_R])
            dsimp only [tblR] at htR_none
            rw [htR_none] at hγ_R
            obtain ⟨σ_R, hσR_map, β_R, hβR_eq, hβR_sat⟩ := hγ_R
            have heq_on_BL : ∀ v ∈ B_L, β_L v = γ v := fun v hv => by
              rw [hβL_eq v hv]
              exact eq_on_mem_of_map_eq σ_L γ hσL_map v hv
            have heq_on_BR : ∀ v ∈ B_R, β_R v = γ v := fun v hv => by
              rw [hβR_eq v hv]
              exact eq_on_mem_of_map_eq σ_R γ hσR_map v hv
            let β : Fin n → Bool := fun v =>
              if l.leaves.any (fun e => H.inc e v) then β_L v else β_R v
            refine ⟨γ, hγ_B, β, ?_, ?_⟩
            · intro v hvB
              rcases mem_cutBoundary_union_left H l.leaves r.leaves v hvB with hvBL | hvBR
              · have hex_l : ∃ e ∈ l.leaves, H.inc e v = true :=
                  ((mem_cutBoundary_iff H l.leaves v).mp hvBL).1
                have hany : (l.leaves.any fun e => H.inc e v) = true :=
                  List.any_eq_true.mpr hex_l
                dsimp only [β]
                rw [ite_eq_left hany, heq_on_BL v hvBL]
              · by_cases hany : (l.leaves.any fun e => H.inc e v) = true
                · have hex_l := List.any_eq_true.mp hany
                  have hex_r : ∃ e ∈ r.leaves, H.inc e v = true :=
                    ((mem_cutBoundary_iff H r.leaves v).mp hvBR).1
                  have hdisj_lr := List.nodup_append.mp hnd
                  have hvBL : v ∈ B_L :=
                    (mem_cutBoundary_iff H l.leaves v).mpr (by
                      obtain ⟨er, her, hir⟩ := hex_r
                      exact ⟨hex_l, er, fun h => hdisj_lr.2.2 er h er her rfl, hir⟩)
                  dsimp only [β]
                  rw [ite_eq_left hany, heq_on_BL v hvBL]
                · dsimp only [β]
                  rw [ite_eq_right hany, heq_on_BR v hvBR]
            · intro e he
              rw [List.mem_append] at he
              rcases he with heL | heR
              · have hev : (F[e.val]'e.isLt).eval β = (F[e.val]'e.isLt).eval β_L := by
                  simp only [Clause.eval]
                  apply list_any_congr
                  intro lt hlt
                  have hinc : H.inc e lt.var = true :=
                    (cnfHypergraph_inc_iff F e lt.var).mpr ⟨lt, hlt, rfl⟩
                  have hany : (l.leaves.any fun e' => H.inc e' lt.var) = true :=
                    List.any_eq_true.mpr ⟨e, heL, hinc⟩
                  dsimp only [Lit.eval, β]
                  rw [ite_eq_left hany]
                rw [hev]
                exact hβL_sat e heL
              · have hev : (F[e.val]'e.isLt).eval β = (F[e.val]'e.isLt).eval β_R := by
                  simp only [Clause.eval]
                  apply list_any_congr
                  intro lt hlt
                  have hinc : H.inc e lt.var = true :=
                    (cnfHypergraph_inc_iff F e lt.var).mpr ⟨lt, hlt, rfl⟩
                  by_cases hany : (l.leaves.any fun e' => H.inc e' lt.var) = true
                  · have hex_l := List.any_eq_true.mp hany
                    have hdisj_lr := List.nodup_append.mp hnd
                    have hvBL : lt.var ∈ B_L :=
                      (mem_cutBoundary_iff H l.leaves lt.var).mpr
                        ⟨hex_l, e, fun h => hdisj_lr.2.2 e h e heR rfl, hinc⟩
                    have hvBR : lt.var ∈ B_R :=
                      (mem_cutBoundary_iff H r.leaves lt.var).mpr (by
                        obtain ⟨el, hel, hil⟩ := hex_l
                        exact ⟨⟨e, heR, hinc⟩, el, fun h => hdisj_lr.2.2 el hel el h rfl, hil⟩)
                    dsimp only [Lit.eval, β]
                    rw [ite_eq_left hany, heq_on_BL lt.var hvBL, heq_on_BR lt.var hvBR]
                  · dsimp only [Lit.eval, β]
                    rw [ite_eq_right hany]
                rw [hev]
                exact hβR_sat e heR
      have hfold := foldBoolsTbl_spec stepFn P_step P_res hmono (allBools B.length)
        stepsLR (fun _ => none) hstepFn (allBools_nodup B.length)
        ⟨hokLR, Nat.le_refl _, fun _ _ => rfl⟩
        (fun bits hnb hbl => False.elim (hnb (mem_allBools_of_length hbl)))
      have hstep_len_bd : ∀ st σ, (stepFn st σ).1.length ≤ st.length + (2 ^ (D.length + 1) - 1) :=
        fun st σ => dpElim_steps_le tblL tblR B B_L B_R σ D st [] []
      have hfold_len := foldBoolsTbl_steps_len stepFn (2 ^ (D.length + 1) - 1) hstep_len_bd
        (allBools B.length) stepsLR (fun _ => none)
      rw [allBools_length] at hfold_len
      obtain ⟨⟨hokF, _, _⟩, hgetF, hlenF, hresF⟩ := hfold
      refine ⟨hokF, Nat.le_trans hleL (Nat.le_trans hleR hlenF), ?_, ?_, ?_⟩
      · intro i hi
        rw [hgetF i (Nat.lt_of_lt_of_le hi (Nat.le_trans hleL hleR)),
          hgetR i (Nat.lt_of_lt_of_le hi hleL), hgetL i hi]
      · have h2pow : 2 ^ B.length * (2 ^ (D.length + 1) - 1) ≤ 2 * 2 ^ (3 * w / 2) := by
          have hpD : 2 ^ (D.length + 1) - 1 ≤ 2 * 2 ^ D.length := by
            rw [Nat.pow_succ, Nat.mul_comm _ 2]
            exact Nat.sub_le _ 1
          have hm1 : 2 ^ B.length * (2 ^ (D.length + 1) - 1) ≤ 2 ^ B.length * (2 * 2 ^ D.length) :=
            Nat.mul_le_mul_left _ hpD
          have hm2 : 2 ^ B.length * (2 * 2 ^ D.length) = 2 * 2 ^ (B.length + D.length) := by
            rw [Nat.mul_left_comm, ← Nat.pow_add]
          have hm3 : 2 ^ (B.length + D.length) ≤ 2 ^ (3 * w / 2) :=
            Nat.pow_le_pow_right (by decide) (Nat.le_trans hBD_len hU_le)
          omega
        have hstep1 : stepsLR.length ≤
            steps0.length + 2 * l.size * 2 ^ (3 * w / 2) + 2 * r.size * 2 ^ (3 * w / 2) := by
          have hl' : stepsL.length ≤ steps0.length + 2 * l.size * 2 ^ (3 * w / 2) := hlenL
          have hr' : stepsLR.length ≤ stepsL.length + 2 * r.size * 2 ^ (3 * w / 2) := hlenR
          omega
        have hstep2 : (foldBoolsTbl stepFn (allBools B.length) stepsLR (fun _ => none)).1.length ≤
            steps0.length + (2 * l.size * 2 ^ (3 * w / 2) + 2 * r.size * 2 ^ (3 * w / 2) +
              2 * 2 ^ (3 * w / 2)) :=
          Nat.le_trans hfold_len (by omega)
        have hcalc : (2 * l.size * 2 ^ (3 * w / 2) + 2 * r.size * 2 ^ (3 * w / 2)) + 2 * 2 ^ (3 * w / 2) =
            2 * (BTree.node l r).size * 2 ^ (3 * w / 2) := by
          simp only [BTree.size, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.add_assoc]
        rw [hcalc] at hstep2
        dsimp only [stepFn] at hstep2
        exact hstep2
      · intro bits hbl
        simp only [BTree.leaves]
        exact hresF bits (Or.inl (mem_allBools_of_length hbl)) hbl

private theorem nodup_fin_length_le {α : Type} {N : Nat} (xs : List α)
    (f : α → Fin N) (hinj : ∀ a b, f a = f b → a = b) (hnd : xs.Nodup) :
    xs.length ≤ N := by
  have h := list_inj_length_le xs (List.finRange N) hnd f
    (fun a _ => List.mem_finRange (f a)) (fun a _ b _ eq => hinj a b eq)
  simpa using h

private theorem branchDecomp_some_spec {H : FiniteHypergraph} (bd : BranchDecomp H)
    {t : BTree (Fin H.numE)} (ht : bd.tree = some t) :
    t.leaves.Nodup ∧ (∀ e : Fin H.numE, e ∈ t.leaves) ∧ t.internalOrder H ≤ bd.width := by
  rcases bd with ⟨_ | t', hemp, hnd', hcov'⟩
  · cases ht
  · cases ht
    exact ⟨hnd', hcov', by simp [BranchDecomp.width]⟩

private def branchDecompSteps {n : Nat} (F : CNF n)
    (bd : BranchDecomp (cnfHypergraph F)) : List (DAGResStep n) :=
  match bd.tree with
  | none => []
  | some t₀ =>
      let comp := dpCompile F t₀ []
      match comp.2 [] with
      | none => []
      | some idx => comp.1 ++ [DAGResStep.weaken idx []]

private theorem branchDecompSteps_spec {n w : Nat} (F : CNF n) (hunsat : F.Unsatisfiable)
    (bd : BranchDecomp (cnfHypergraph F)) (hbw : bd.width ≤ w) :
    let steps := branchDecompSteps F bd
    StepStateOk F (3 * w / 2) (cnfWidth F) steps ∧
    (∃ hne : steps ≠ [], (steps.getLast hne).clause = []) ∧
    steps.length ≤ 5 * F.length * 2 ^ (3 * w / 2) := by
  have hF_ne : F.length ≠ 0 := by
    intro h0
    have hnil : F = [] := List.eq_nil_of_length_eq_zero h0
    have hev := hunsat (fun _ => false)
    rw [hnil] at hev
    simp [CNF.eval] at hev
  dsimp only [branchDecompSteps]
  cases htr : bd.tree with
  | none => exact False.elim (hF_ne (bd.empty_iff.mp htr))
  | some t₀ =>
      obtain ⟨hnd, hcov, hord_bd⟩ := branchDecomp_some_spec bd htr
      have hord : t₀.internalOrder (cnfHypergraph F) ≤ w := Nat.le_trans hord_bd hbw
      have hB_nil : cnfBoundary F t₀.leaves = [] :=
        cutBoundary_all_eq_nil (cnfHypergraph F) t₀.leaves hcov
      have hcut0 : cutOrder (cnfHypergraph F) t₀.leaves ≤ w := by
        change (cnfBoundary F t₀.leaves).length ≤ w
        simp [hB_nil]
      have hspec := dpCompile_spec F w t₀ [] hnd hcut0 hord (stepStateOk_nil F (3 * w / 2) (cnfWidth F))
      dsimp only at hspec
      obtain ⟨hok, _, _, hlen_bd, htbl⟩ := hspec
      have htbl0 := htbl [] (by rw [hB_nil]; rfl)
      cases hroot : (dpCompile F t₀ []).2 [] with
      | none =>
          exfalso
          rw [hroot] at htbl0
          obtain ⟨_, _, β, _, hsat⟩ := htbl0
          have heval : F.eval β = true := by
            rw [CNF.eval, List.all_eq_true]
            intro c hc
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
            exact hsat ⟨i, hi⟩ (hcov ⟨i, hi⟩)
          have hfalse := hunsat β
          rw [heval] at hfalse
          cases hfalse
      | some idx =>
          rw [hroot] at htbl0
          obtain ⟨hidx_lt, hidx_eq⟩ := htbl0
          have hc_nil : (dpCompile F t₀ []).1[idx].clause = [] := by
            have h1 := hidx_eq
            rw [List.getElem?_eq_getElem hidx_lt] at h1
            simp only [Option.map_some, Option.some.injEq] at h1
            rw [hB_nil] at h1
            exact h1
          have hval_last :
              (DAGResStep.weaken idx []).isValid F ((dpCompile F t₀ []).1.map DAGResStep.clause) = true := by
            have hget : GetElem?.getElem? ((dpCompile F t₀ []).1.map DAGResStep.clause) idx = some [] :=
              getElem?_map_clause_self _ hidx_lt hc_nil
            simp [DAGResStep.isValid, hget]
          have hok_final := stepStateOk_snoc hok (DAGResStep.weaken idx []) hval_last
            (by simp [stepDerivedWidth, clauseWidth, dedupLits])
            (Nat.le_trans (by simp [DAGResStep.clause, clauseWidth, dedupLits]) (Nat.le_max_left _ _))
          have hne : (dpCompile F t₀ []).1 ++ [DAGResStep.weaken idx []] ≠ [] := by simp
          dsimp only
          rw [hroot]
          refine ⟨hok_final, ⟨hne, by simp [DAGResStep.clause]⟩, ?_⟩
          have hleaves_le : t₀.leaves.length ≤ F.length :=
            nodup_fin_length_le t₀.leaves id (fun _ _ h => h) hnd
          have htsize : t₀.size ≤ 2 * F.length := by
            have hs := BTree_size_eq_two_leaves_sub_one t₀
            omega
          have hp1 : 1 ≤ F.length := Nat.pos_of_ne_zero hF_ne
          have hp2 : 1 ≤ 2 ^ (3 * w / 2) := Nat.one_le_pow _ _ (by decide)
          have hmul : 2 * t₀.size * 2 ^ (3 * w / 2) ≤ 4 * F.length * 2 ^ (3 * w / 2) := by
            have h1 := Nat.mul_le_mul_left 2 htsize
            rw [← Nat.mul_assoc 2 2 F.length, show (2 * 2 : Nat) = 4 from rfl] at h1
            exact Nat.mul_le_mul_right (2 ^ (3 * w / 2)) h1
          have h45 : 4 * F.length * 2 ^ (3 * w / 2) + F.length * 2 ^ (3 * w / 2) =
              5 * F.length * 2 ^ (3 * w / 2) := by
            rw [← Nat.add_mul, show 4 * F.length + F.length = 5 * F.length by omega]
          simp only [List.length_nil, Nat.zero_add] at hlen_bd
          dsimp only
          simp only [List.length_append, List.length_singleton]
          have h1 : 4 * F.length * 2 ^ (3 * w / 2) + 1 ≤
              4 * F.length * 2 ^ (3 * w / 2) + F.length * 2 ^ (3 * w / 2) :=
            Nat.add_le_add_left (Nat.le_trans (by decide : 1 ≤ 1 * 1) (Nat.mul_le_mul hp1 hp2)) _
          omega

/-- Constructive choice-free compiler turning any branch decomposition of width
`≤ w` for an unsatisfiable CNF `F` into a valid `DAGResProof F` with
`narrowWidth ≤ 3 * w / 2`, `width ≤ max (3 * w / 2) (cnfWidth F)`, and
`size ≤ 5 * F.length * 2 ^ (3 * w / 2)`. -/
def branchDecompToDAGResProof {n w : Nat} (F : CNF n) (hunsat : F.Unsatisfiable)
    (bd : BranchDecomp (cnfHypergraph F)) (hbw : bd.width ≤ w) :
    DAGResProof F :=
  have hsp := branchDecompSteps_spec F hunsat bd hbw
  ⟨branchDecompSteps F bd, hsp.1.1, hsp.2.1.1, hsp.2.1.2⟩

/-- Width and size guarantees for `branchDecompToDAGResProof`. -/
theorem branchDecompToDAGResProof_spec {n w : Nat} (F : CNF n) (hunsat : F.Unsatisfiable)
    (bd : BranchDecomp (cnfHypergraph F)) (hbw : bd.width ≤ w) :
    let π := branchDecompToDAGResProof F hunsat bd hbw
    narrowWidth π ≤ 3 * w / 2 ∧
    π.width ≤ max (3 * w / 2) (cnfWidth F) ∧
    π.size ≤ 5 * F.length * 2 ^ (3 * w / 2) := by
  have hsp := branchDecompSteps_spec F hunsat bd hbw
  exact ⟨narrowWidth_le_of_stepStateOk _ hsp.1, width_le_of_stepStateOk _ hsp.1, hsp.2.2⟩

/-- **Alekhnovich--Razborov Bounded Branchwidth FPT Resolution Theorem**: any
unsatisfiable CNF `F` with hypergraph branchwidth at most `w` has a DAG resolution
refutation of narrow width `≤ 3 * w / 2`, total width `≤ max (3 * w / 2) (cnfWidth F)`,
and size `≤ 5 * F.length * 2 ^ (3 * w / 2)`. -/
theorem boundedBranchWidth_dagRes_fpt {n w : Nat} (F : CNF n)
    (hunsat : F.Unsatisfiable) (hbw : HasCNFBranchWidth F w) :
    ∃ π : DAGResProof F,
      narrowWidth π ≤ 3 * w / 2 ∧
      π.width ≤ max (3 * w / 2) (cnfWidth F) ∧
      π.size ≤ 5 * F.length * 2 ^ (3 * w / 2) := by
  obtain ⟨bd, hbd⟩ := hbw
  exact ⟨branchDecompToDAGResProof F hunsat bd hbd,
    branchDecompToDAGResProof_spec F hunsat bd hbd⟩

/-! ## Section 3: Centroid-Balanced Tree and Regular Resolution Upper Bounds -/

private def stepBound (k : Nat) : Nat :=
  2 * k.log2 + if 3 * 2 ^ k.log2 ≤ 2 * k then 1 else 0

private theorem stepBound_le_two_log2_add_one (k : Nat) :
    stepBound k ≤ 2 * k.log2 + 1 := by
  dsimp only [stepBound]
  split <;> omega

private theorem log2_le_of_le {a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) : a.log2 ≤ b.log2 := by
  by_contra hlt
  have hgt : b.log2 + 1 ≤ a.log2 := Nat.lt_of_not_le hlt
  have h1 : 2 ^ a.log2 ≤ a := Nat.log2_self_le (by omega)
  have h2 : b < 2 ^ (b.log2 + 1) := Nat.lt_log2_self
  have h3 : 2 ^ (b.log2 + 1) ≤ 2 ^ a.log2 := Nat.pow_le_pow_right (by decide) hgt
  omega

private theorem stepBound_pos_of_two_le {k : Nat} (hk : 2 ≤ k) : 1 ≤ stepBound k := by
  have hk_log : 1 ≤ k.log2 := by
    have h1 := log2_le_of_le (by decide : 1 ≤ 2) hk
    simpa using h1
  dsimp only [stepBound]
  split <;> omega

private theorem stepBound_succ_le_of_le_two_thirds {k m : Nat} (hk : 2 ≤ k) (hm1 : 1 ≤ m)
    (hm2 : m ≤ 2 * k / 3) : stepBound m + 1 ≤ stepBound k := by
  have hm_le_k : m ≤ k := by omega
  have hlog_le : m.log2 ≤ k.log2 := log2_le_of_le hm1 hm_le_k
  have hk_log : 1 ≤ k.log2 := by
    have h1 := log2_le_of_le (by decide : 1 ≤ 2) hk
    simpa using h1
  have hm_pow : 2 ^ m.log2 ≤ m := Nat.log2_self_le (by omega)
  have hk_lt : k < 2 ^ (k.log2 + 1) := Nat.lt_log2_self
  rw [Nat.pow_succ, Nat.mul_comm _ 2] at hk_lt
  have h3m : 3 * m ≤ 2 * k := by omega
  dsimp only [stepBound]
  by_cases hcase : 3 * 2 ^ k.log2 ≤ 2 * k
  · rw [ite_eq_left hcase]
    rcases Nat.eq_or_lt_of_le hlog_le with heq | hlt
    · have h6m : 6 * m < 8 * 2 ^ k.log2 := by omega
      have hnot : ¬ (3 * 2 ^ m.log2 ≤ 2 * m) := by rw [heq]; omega
      rw [ite_eq_right hnot, heq]
    · split <;> omega
  · rw [ite_eq_right hcase]
    have hlt_pow : m < 2 ^ k.log2 := by omega
    have hlog_lt : m.log2 < k.log2 := by
      by_contra hge
      have hle : k.log2 ≤ m.log2 := Nat.le_of_not_lt hge
      have hpow : 2 ^ k.log2 ≤ 2 ^ m.log2 := Nat.pow_le_pow_right (by decide) hle
      omega
    split <;> omega

private inductive HoledTree (α : Type) where
  | hole (h : BTree α)
  | left (holeSide : HoledTree α) (sideTree : BTree α)
  | right (sideTree : BTree α) (holeSide : HoledTree α)

private def HoledTree.outer {α : Type} : HoledTree α → BTree α
  | .hole h => h
  | .left ht r => BTree.node ht.outer r
  | .right l ht => BTree.node l ht.outer

private def HoledTree.inner {α : Type} : HoledTree α → BTree α
  | .hole h => h
  | .left ht _ => ht.inner
  | .right _ ht => ht.inner

private def HoledTree.leaves {α : Type} : HoledTree α → List α
  | .hole _ => []
  | .left ht r => ht.leaves ++ r.leaves
  | .right l ht => l.leaves ++ ht.leaves

private def composeHoled {α : Type} : HoledTree α → HoledTree α → HoledTree α
  | .hole _, bot => bot
  | .left t r, bot => .left (composeHoled t bot) r
  | .right l t, bot => .right l (composeHoled t bot)

private theorem holedTree_outer_mem_iff {α : Type} :
    ∀ (ht : HoledTree α) (x : α),
      x ∈ ht.outer.leaves ↔ x ∈ ht.leaves ∨ x ∈ ht.inner.leaves
  | .hole _, x => by simp [HoledTree.outer, HoledTree.leaves, HoledTree.inner]
  | .left ht r, x => by
      simp only [HoledTree.outer, HoledTree.leaves, HoledTree.inner, BTree.leaves, List.mem_append]
      rw [holedTree_outer_mem_iff ht x]
      tauto
  | .right l ht, x => by
      simp only [HoledTree.outer, HoledTree.leaves, HoledTree.inner, BTree.leaves, List.mem_append]
      rw [holedTree_outer_mem_iff ht x]
      tauto

private theorem holedTree_outer_length {α : Type} :
    ∀ ht : HoledTree α, ht.outer.leaves.length = ht.leaves.length + ht.inner.leaves.length
  | .hole _ => by simp [HoledTree.outer, HoledTree.leaves, HoledTree.inner]
  | .left ht r => by
      simp only [HoledTree.outer, HoledTree.leaves, HoledTree.inner, BTree.leaves, List.length_append]
      rw [holedTree_outer_length ht]
      omega
  | .right l ht => by
      simp only [HoledTree.outer, HoledTree.leaves, HoledTree.inner, BTree.leaves, List.length_append]
      rw [holedTree_outer_length ht]
      omega

private theorem holedTree_leaves_nodup {α : Type} :
    ∀ ht : HoledTree α, ht.outer.leaves.Nodup →
      ht.leaves.Nodup ∧ ht.inner.leaves.Nodup ∧ (∀ x ∈ ht.leaves, x ∉ ht.inner.leaves)
  | .hole h, hnd => ⟨List.nodup_nil, hnd, fun _ hx => by cases hx⟩
  | .left ht r, hnd => by
      simp only [HoledTree.outer, BTree.leaves] at hnd
      have hnd_app := List.nodup_append.mp hnd
      obtain ⟨h1, h2, hdisj⟩ := holedTree_leaves_nodup ht hnd_app.1
      refine ⟨List.nodup_append.mpr ⟨h1, hnd_app.2.1, fun a ha b hb eq => ?_⟩, h2, ?_⟩
      · have ha_out : a ∈ ht.outer.leaves := (holedTree_outer_mem_iff ht a).mpr (Or.inl ha)
        exact absurd eq (hnd_app.2.2 a ha_out b hb)
      · intro x hx hx_in
        simp only [HoledTree.leaves, List.mem_append] at hx
        rcases hx with hx_ht | hx_r
        · exact hdisj x hx_ht hx_in
        · have hin_out : x ∈ ht.outer.leaves :=
            (holedTree_outer_mem_iff ht x).mpr (Or.inr hx_in)
          exact hnd_app.2.2 x hin_out x hx_r rfl
  | .right l ht, hnd => by
      simp only [HoledTree.outer, BTree.leaves] at hnd
      have hnd_app := List.nodup_append.mp hnd
      obtain ⟨h1, h2, hdisj⟩ := holedTree_leaves_nodup ht hnd_app.2.1
      refine ⟨List.nodup_append.mpr ⟨hnd_app.1, h1, fun a ha b hb eq => ?_⟩, h2, ?_⟩
      · have hb_out : b ∈ ht.outer.leaves := (holedTree_outer_mem_iff ht b).mpr (Or.inl hb)
        exact hnd_app.2.2 a ha b hb_out eq
      · intro x hx hx_in
        simp only [HoledTree.leaves, List.mem_append] at hx
        rcases hx with hx_l | hx_ht
        · have hin_out : x ∈ ht.outer.leaves :=
            (holedTree_outer_mem_iff ht x).mpr (Or.inr hx_in)
          exact hnd_app.2.2 x hx_l x hin_out rfl
        · exact hdisj x hx_ht hx_in

private theorem composeHoled_spec {α : Type} :
    ∀ (top bot : HoledTree α),
      bot.outer = top.inner →
      (composeHoled top bot).outer = top.outer ∧
      (composeHoled top bot).inner = bot.inner ∧
      (∀ x, x ∈ (composeHoled top bot).leaves ↔ x ∈ top.leaves ∨ x ∈ bot.leaves) ∧
      (composeHoled top bot).leaves.length = top.leaves.length + bot.leaves.length
  | .hole _, bot, hbo => by
      dsimp only [composeHoled, HoledTree.outer, HoledTree.inner, HoledTree.leaves] at hbo ⊢
      exact ⟨hbo, rfl, fun _ => by simp, by simp⟩
  | .left t r, bot, hbo => by
      obtain ⟨ho, hi, hm, hl⟩ := composeHoled_spec t bot hbo
      simp only [composeHoled, HoledTree.outer, HoledTree.inner, HoledTree.leaves,
        List.mem_append, List.length_append]
      refine ⟨congrArg (fun x => BTree.node x r) ho, hi, fun x => ?_, by omega⟩
      rw [hm x]; tauto
  | .right l t, bot, hbo => by
      obtain ⟨ho, hi, hm, hl⟩ := composeHoled_spec t bot hbo
      simp only [composeHoled, HoledTree.outer, HoledTree.inner, HoledTree.leaves,
        List.mem_append, List.length_append]
      refine ⟨congrArg (BTree.node l) ho, hi, fun x => ?_, by omega⟩
      rw [hm x]; tauto

private def splitZeroHole {α : Type} : Nat → BTree α → HoledTree α × BTree α
  | _, .leaf a => (.hole (.leaf a), .leaf a)
  | bound, .node l r =>
      if bound < l.leaves.length then
        let (htL, m) := splitZeroHole bound l
        (.left htL r, m)
      else if bound < r.leaves.length then
        let (htR, m) := splitZeroHole bound r
        (.right l htR, m)
      else if r.leaves.length ≤ l.leaves.length then
        (.left (.hole l) r, l)
      else
        (.right l (.hole r), r)

private theorem BTree_leaves_length_pos {α : Type} : ∀ t : BTree α, 1 ≤ t.leaves.length
  | .leaf _ => Nat.le_refl 1
  | .node l r => by
      have := BTree_leaves_length_pos l
      simp only [BTree.leaves, List.length_append]
      omega

private theorem splitZeroHole_spec {α : Type} :
    ∀ (bound : Nat) (t : BTree α), bound < t.leaves.length → 1 ≤ bound →
      let (ht, m) := splitZeroHole bound t
      ht.outer = t ∧ ht.inner = m ∧ m.leaves.length ≤ bound ∧ bound + 1 ≤ 2 * m.leaves.length
  | bound, .leaf _, hlt, hb => by simp [BTree.leaves] at hlt; omega
  | bound, .node l r, hlt, hb => by
      dsimp only [splitZeroHole]
      by_cases hl : bound < l.leaves.length
      · rw [ite_eq_left hl]
        have ih := splitZeroHole_spec bound l hl hb
        dsimp only at ih
        obtain ⟨ho, hi, hm1, hm2⟩ := ih
        exact ⟨congrArg (fun x => BTree.node x r) ho, hi, hm1, hm2⟩
      · rw [ite_eq_right hl]
        by_cases hr : bound < r.leaves.length
        · rw [ite_eq_left hr]
          have ih := splitZeroHole_spec bound r hr hb
          dsimp only at ih
          obtain ⟨ho, hi, hm1, hm2⟩ := ih
          exact ⟨congrArg (BTree.node l) ho, hi, hm1, hm2⟩
        · rw [ite_eq_right hr]
          have hsum : bound + 1 ≤ l.leaves.length + r.leaves.length := by
            simpa [BTree.leaves] using hlt
          by_cases hrl : r.leaves.length ≤ l.leaves.length
          · rw [ite_eq_left hrl]
            dsimp only
            refine ⟨rfl, rfl, Nat.le_of_not_lt hl, by omega⟩
          · rw [ite_eq_right hrl]
            dsimp only
            refine ⟨rfl, rfl, Nat.le_of_not_lt hr, by omega⟩

private theorem splitZeroHole_two_thirds {α : Type} (t : BTree α) (ht : 2 ≤ t.leaves.length) :
    let (ht', m) := splitZeroHole (2 * t.leaves.length / 3) t
    ht'.outer = t ∧ ht'.inner = m ∧
    m.leaves.length ≤ 2 * t.leaves.length / 3 ∧
    ht'.leaves.length ≤ 2 * t.leaves.length / 3 ∧
    1 ≤ m.leaves.length ∧ 1 ≤ ht'.leaves.length := by
  have hb1 : 1 ≤ 2 * t.leaves.length / 3 := by omega
  have hlt : 2 * t.leaves.length / 3 < t.leaves.length := by omega
  have hsp := splitZeroHole_spec (2 * t.leaves.length / 3) t hlt hb1
  dsimp only at hsp ⊢
  obtain ⟨ho, hi, hm1, hm2⟩ := hsp
  have hlen := holedTree_outer_length (splitZeroHole (2 * t.leaves.length / 3) t).1
  rw [ho, hi] at hlen
  have hpos_m := BTree_leaves_length_pos (splitZeroHole (2 * t.leaves.length / 3) t).2
  refine ⟨ho, hi, hm1, ?_, hpos_m, by omega⟩
  omega

private def splitOneHole {α : Type} : Nat → HoledTree α → HoledTree α × HoledTree α
  | _, .hole h => (.hole h, .hole h)
  | rem, .left t r =>
      if rem < t.leaves.length then
        let (top, bot) := splitOneHole rem t
        (.left top r, bot)
      else
        (.hole (.node t.outer r), .left t r)
  | rem, .right l t =>
      if rem < t.leaves.length then
        let (top, bot) := splitOneHole rem t
        (.right l top, bot)
      else
        (.hole (.node l t.outer), .right l t)

private theorem splitOneHole_spec {α : Type} :
    ∀ (rem : Nat) (ht : HoledTree α), rem < ht.leaves.length →
      let (top, bot) := splitOneHole rem ht
      composeHoled top bot = ht ∧
      bot.outer = top.inner ∧ top.outer = ht.outer ∧ bot.inner = ht.inner ∧
      rem < bot.leaves.length ∧
      top.leaves.length + bot.leaves.length = ht.leaves.length ∧
      match bot with
      | .hole _ => False
      | .left ch _ => ch.leaves.length ≤ rem
      | .right _ ch => ch.leaves.length ≤ rem
  | rem, .hole _, hlt => by simp [HoledTree.leaves] at hlt
  | rem, .left t r, hlt => by
      dsimp only [splitOneHole]
      by_cases ht_lt : rem < t.leaves.length
      · rw [ite_eq_left ht_lt]
        have ih := splitOneHole_spec rem t ht_lt
        dsimp only at ih
        obtain ⟨hcomp, hbo, hto, hbi, hrem, hsum, hch⟩ := ih
        refine ⟨by simp [composeHoled, hcomp], hbo,
          congrArg (fun x => BTree.node x r) hto, hbi, hrem, ?_, hch⟩
        simp only [HoledTree.leaves, List.length_append]; omega
      · rw [ite_eq_right ht_lt]
        refine ⟨rfl, rfl, rfl, rfl, hlt, by simp [HoledTree.leaves], Nat.le_of_not_lt ht_lt⟩
  | rem, .right l t, hlt => by
      dsimp only [splitOneHole]
      by_cases ht_lt : rem < t.leaves.length
      · rw [ite_eq_left ht_lt]
        have ih := splitOneHole_spec rem t ht_lt
        dsimp only at ih
        obtain ⟨hcomp, hbo, hto, hbi, hrem, hsum, hch⟩ := ih
        refine ⟨by simp [composeHoled, hcomp], hbo,
          congrArg (fun x => BTree.node l x) hto, hbi, hrem, ?_, hch⟩
        simp only [HoledTree.leaves, List.length_append]; omega
      · rw [ite_eq_right ht_lt]
        refine ⟨rfl, rfl, rfl, rfl, hlt, by simp [HoledTree.leaves], Nat.le_of_not_lt ht_lt⟩

private def GoodSubtree (H : FiniteHypergraph) (w : Nat) (t : BTree (Fin H.numE)) : Prop :=
  cutOrder H t.leaves ≤ w ∧ t.internalOrder H ≤ w ∧ t.leaves.Nodup

private theorem goodSubtree_left {H : FiniteHypergraph} {w : Nat}
    {l r : BTree (Fin H.numE)} (hg : GoodSubtree H w (.node l r)) :
    GoodSubtree H w l := by
  have hord := (BTree.internalOrder_le_iff H w (.node l r)).mp hg.2.1
  exact ⟨hord.1, hord.2.2.1, List.Nodup.of_append_left hg.2.2⟩

private theorem goodSubtree_right {H : FiniteHypergraph} {w : Nat}
    {l r : BTree (Fin H.numE)} (hg : GoodSubtree H w (.node l r)) :
    GoodSubtree H w r := by
  have hord := (BTree.internalOrder_le_iff H w (.node l r)).mp hg.2.1
  exact ⟨hord.2.1, hord.2.2.2, List.Nodup.of_append_right hg.2.2⟩

private theorem goodSubtree_inner_of_holed {H : FiniteHypergraph} {w : Nat} :
    ∀ ht : HoledTree (Fin H.numE), GoodSubtree H w ht.outer → GoodSubtree H w ht.inner
  | .hole _, hg => hg
  | .left ht _, hg => goodSubtree_inner_of_holed ht (goodSubtree_left hg)
  | .right _ ht, hg => goodSubtree_inner_of_holed ht (goodSubtree_right hg)

private theorem holedTree_cutOrder_le_two_mul {H : FiniteHypergraph} {w : Nat}
    (ht : HoledTree (Fin H.numE)) (hg : GoodSubtree H w ht.outer) :
    cutOrder H ht.leaves ≤ 2 * w := by
  have hgin := goodSubtree_inner_of_holed ht hg
  have hsub : ∀ v : Fin H.numV, v ∈ cutBoundary H ht.leaves →
      v ∈ cutBoundary H ht.outer.leaves ++ cutBoundary H ht.inner.leaves := by
    intro v hv
    rw [mem_cutBoundary_iff] at hv
    obtain ⟨⟨e₁, he₁, hi₁⟩, ⟨e₂, he₂, hi₂⟩⟩ := hv
    have he₁_out : e₁ ∈ ht.outer.leaves := (holedTree_outer_mem_iff ht e₁).mpr (Or.inl he₁)
    have hdisj := (holedTree_leaves_nodup ht hg.2.2).2.2
    have he₁_nin : e₁ ∉ ht.inner.leaves := hdisj e₁ he₁
    rw [List.mem_append, mem_cutBoundary_iff, mem_cutBoundary_iff]
    by_cases he₂_out : e₂ ∈ ht.outer.leaves
    · have he₂_in : e₂ ∈ ht.inner.leaves := by
        rcases (holedTree_outer_mem_iff ht e₂).mp he₂_out with h | h
        · exact False.elim (he₂ h)
        · exact h
      exact Or.inr ⟨⟨e₂, he₂_in, hi₂⟩, ⟨e₁, he₁_nin, hi₁⟩⟩
    · exact Or.inl ⟨⟨e₁, he₁_out, hi₁⟩, ⟨e₂, he₂_out, hi₂⟩⟩
  have hlen := list_inj_length_le (cutBoundary H ht.leaves)
    (cutBoundary H ht.outer.leaves ++ cutBoundary H ht.inner.leaves)
    (canonSubset_nodup _ _) id hsub (fun _ _ _ _ h => h)
  simp only [List.length_append] at hlen
  have h1 : (cutBoundary H ht.outer.leaves).length ≤ w := hg.1
  have h2 : (cutBoundary H ht.inner.leaves).length ≤ w := hgin.1
  change (cutBoundary H ht.leaves).length ≤ 2 * w
  omega

private theorem goodSubtree_of_holed_eq {H : FiniteHypergraph} {w : Nat} :
    ∀ (top bot : HoledTree (Fin H.numE)),
      bot.outer = top.inner → GoodSubtree H w (composeHoled top bot).outer →
      GoodSubtree H w bot.outer ∧ GoodSubtree H w top.outer
  | .hole _, bot, hbo, hcomp => by
      dsimp only [composeHoled, HoledTree.outer, HoledTree.inner] at hbo hcomp ⊢
      refine ⟨hcomp, ?_⟩
      rw [← hbo]
      exact hcomp
  | .left t r, bot, hbo, hcomp => by
      simp only [composeHoled, HoledTree.outer, HoledTree.inner] at hbo hcomp ⊢
      obtain ⟨hb, _⟩ := goodSubtree_of_holed_eq t bot hbo (goodSubtree_left hcomp)
      refine ⟨hb, ?_⟩
      rw [← (composeHoled_spec t bot hbo).1]
      exact hcomp
  | .right l t, bot, hbo, hcomp => by
      simp only [composeHoled, HoledTree.outer, HoledTree.inner] at hbo hcomp ⊢
      obtain ⟨hb, _⟩ := goodSubtree_of_holed_eq t bot hbo (goodSubtree_right hcomp)
      refine ⟨hb, ?_⟩
      rw [← (composeHoled_spec t bot hbo).1]
      exact hcomp

private theorem cutBoundary_partition_sub (H : FiniteHypergraph)
    (A A₁ A₂ S : List (Fin H.numE))
    (hcov : ∀ e, e ∈ A ↔ e ∈ A₁ ∨ e ∈ A₂)
    (hdisj₁ : ∀ e ∈ A₁, e ∉ S) (hsub₂ : ∀ e ∈ A₂, e ∈ S)
    (v : Fin H.numV)
    (hv12 : v ∈ cutBoundary H A₁ ∨ v ∈ cutBoundary H A₂)
    (hvn : v ∉ cutBoundary H A) :
    v ∈ cutBoundary H S := by
  rw [mem_cutBoundary_iff]
  rcases hv12 with hv1 | hv2
  · rw [mem_cutBoundary_iff] at hv1
    obtain ⟨⟨e₁, he₁, hi₁⟩, ⟨e₂, he₂, hi₂⟩⟩ := hv1
    have he₂_in : e₂ ∈ A := by
      by_contra he₂_nA
      exact hvn ((mem_cutBoundary_iff H A v).mpr ⟨⟨e₁, (hcov e₁).mpr (Or.inl he₁), hi₁⟩, ⟨e₂, he₂_nA, hi₂⟩⟩)
    rcases (hcov e₂).mp he₂_in with h | h
    · exact False.elim (he₂ h)
    · exact ⟨⟨e₂, hsub₂ e₂ h, hi₂⟩, ⟨e₁, hdisj₁ e₁ he₁, hi₁⟩⟩
  · rw [mem_cutBoundary_iff] at hv2
    obtain ⟨⟨e₁, he₁, hi₁⟩, ⟨e₂, he₂, hi₂⟩⟩ := hv2
    have he₂_in : e₂ ∈ A := by
      by_contra he₂_nA
      exact hvn ((mem_cutBoundary_iff H A v).mpr ⟨⟨e₁, (hcov e₁).mpr (Or.inr he₁), hi₁⟩, ⟨e₂, he₂_nA, hi₂⟩⟩)
    rcases (hcov e₂).mp he₂_in with h | h
    · exact ⟨⟨e₁, hsub₂ e₁ he₁, hi₁⟩, ⟨e₂, hdisj₁ e₂ h, hi₂⟩⟩
    · exact False.elim (he₂ h)

private inductive RegionTree (α : Type) where
  | whole (t : BTree α)
  | holed (ht : HoledTree α)

private def RegionTree.leaves {α : Type} : RegionTree α → List α
  | .whole t => t.leaves
  | .holed ht => ht.leaves

private def GoodRegion (H : FiniteHypergraph) (w : Nat) : RegionTree (Fin H.numE) → Prop
  | .whole t => GoodSubtree H w t ∧ 1 ≤ t.leaves.length
  | .holed ht => GoodSubtree H w ht.outer ∧ 1 ≤ ht.leaves.length

private theorem goodRegion_nodup {H : FiniteHypergraph} {w : Nat}
    {rt : RegionTree (Fin H.numE)} (hg : GoodRegion H w rt) : rt.leaves.Nodup := by
  cases rt with
  | whole t => exact hg.1.2.2
  | holed ht => exact (holedTree_leaves_nodup ht hg.1.2.2).1

private theorem goodRegion_cutOrder_le {H : FiniteHypergraph} {w : Nat}
    {rt : RegionTree (Fin H.numE)} (hg : GoodRegion H w rt) :
    cutOrder H rt.leaves ≤ 2 * w := by
  cases rt with
  | whole t => exact Nat.le_trans hg.1.1 (by omega)
  | holed ht => exact holedTree_cutOrder_le_two_mul ht hg.1

private def TreeTblOk {n : Nat} (F : CNF n) (W M : Nat)
    (A : List (Fin (cnfHypergraph F).numE))
    (tbl : List Bool → Option (TreeResTree n)) : Prop :=
  let B := cnfBoundary F A
  ∀ bits, bits.length = B.length →
    match tbl bits with
    | some tr =>
        TreeResTree.isValid F tr = true ∧
        (∀ lt ∈ tr.rootClause, lt ∈ clauseOfBits B bits) ∧
        tr.leaves ≤ M ∧
        treeResWidth tr ≤ max W (cnfWidth F)
    | none =>
        ∃ (σ : Fin n → Bool), B.map σ = bits ∧
          ∃ (β : Fin n → Bool), (∀ v ∈ B, β v = σ v) ∧
            ∀ e ∈ A, (F[e.val]'e.isLt).eval β = true

private def treeLeafTbl {n : Nat} (F : CNF n) (e : Fin (cnfHypergraph F).numE) :
    List Bool → Option (TreeResTree n) :=
  let B := cnfBoundary F [e]
  let c_e := F[e.val]'e.isLt
  fun bits =>
    if c_e.all (fun lt => decide (lt ∈ clauseOfBits B bits)) then
      some (TreeResTree.leaf c_e)
    else none

private theorem treeLeafTbl_spec {n : Nat} (F : CNF n) (W : Nat)
    (e : Fin (cnfHypergraph F).numE) :
    TreeTblOk F W 1 [e] (treeLeafTbl F e) := by
  intro bits hbl
  dsimp only [treeLeafTbl]
  let B := cnfBoundary F [e]
  let c_e := F[e.val]'e.isLt
  by_cases hall : c_e.all (fun lt => decide (lt ∈ clauseOfBits B bits)) = true
  · rw [ite_eq_left hall]
    refine ⟨?_, ?_, Nat.le_refl 1, ?_⟩
    · simp [TreeResTree.isValid, List.getElem_mem e.isLt]
    · intro lt hlt
      exact decide_eq_true_eq.mp (List.all_eq_true.mp hall lt hlt)
    · rw [treeResWidth.eq_1]
      exact Nat.le_trans (clauseWidth_le_cnfWidth_mem (List.getElem_mem e.isLt)) (Nat.le_max_right _ _)
  · rw [ite_eq_right hall]
    have hB_nd : B.Nodup := cnfBoundary_nodup F [e]
    let σ := evalPairs (B.zip bits)
    have hmap : B.map σ = bits := map_evalPairs_eq B bits hB_nd hbl
    have hfail : ¬ c_e.all (fun lt => decide (lt ∈ clauseOfBits B (B.map σ))) = true := by
      rw [hmap]; exact hall
    obtain ⟨β, hβ_eq, hβ_sat⟩ := leaf_completeness_of_all_false c_e B σ hfail
    refine ⟨σ, hmap, β, hβ_eq, ?_⟩
    intro e' he'
    rcases List.mem_singleton.mp he' with rfl
    exact hβ_sat

private def treeElim {n : Nat} (tbl1 tbl2 : List Bool → Option (TreeResTree n))
    (B B1 B2 : List (Fin n)) (bitsB : List Bool) :
    List (Fin n) → List Bool → List (Fin n) → Option (TreeResTree n)
  | accVars, accBits, [] =>
      let σ := evalPairs (B.zip bitsB ++ accVars.zip accBits)
      match tbl1 (B1.map σ) with
      | some tr1 => some tr1
      | none => tbl2 (B2.map σ)
  | accVars, accBits, v :: ds =>
      match treeElim tbl1 tbl2 B B1 B2 bitsB (v :: accVars) (false :: accBits) ds with
      | none => none
      | some trL =>
          if !trL.rootClause.any (fun lt => decide (lt = ⟨v, true⟩)) then some trL
          else
            match treeElim tbl1 tbl2 B B1 B2 bitsB (v :: accVars) (true :: accBits) ds with
            | none => none
            | some trR =>
                if !trR.rootClause.any (fun lt => decide (lt = ⟨v, false⟩)) then some trR
                else
                  some (TreeResTree.resolve v
                    (clauseOfBits B bitsB ++ clauseOfBits accVars accBits) trL trR)

private theorem treeElim_spec {n : Nat} (F : CNF n) (W M1 M2 : Nat)
    (tbl1 tbl2 : List Bool → Option (TreeResTree n))
    (B B1 B2 : List (Fin n)) (bitsB : List Bool)
    (hB_nd : B.Nodup) (hbitsB : bitsB.length = B.length)
    (htbl1 : ∀ bits tr, bits.length = B1.length → tbl1 bits = some tr →
      TreeResTree.isValid F tr = true ∧
      (∀ lt ∈ tr.rootClause, lt ∈ clauseOfBits B1 bits) ∧
      tr.leaves ≤ M1 ∧ treeResWidth tr ≤ max W (cnfWidth F))
    (htbl2 : ∀ bits tr, bits.length = B2.length → tbl2 bits = some tr →
      TreeResTree.isValid F tr = true ∧
      (∀ lt ∈ tr.rootClause, lt ∈ clauseOfBits B2 bits) ∧
      tr.leaves ≤ M2 ∧ treeResWidth tr ≤ max W (cnfWidth F)) :
    ∀ (remD accVars : List (Fin n)) (accBits : List Bool),
      accVars.Nodup → remD.Nodup → accBits.length = accVars.length →
      (∀ v ∈ accVars, v ∉ B) → (∀ v ∈ remD, v ∉ B ∧ v ∉ accVars) →
      (∀ v ∈ B1, v ∈ B ∨ v ∈ accVars ∨ v ∈ remD) →
      (∀ v ∈ B2, v ∈ B ∨ v ∈ accVars ∨ v ∈ remD) →
      B.length + accVars.length + remD.length ≤ W →
      match treeElim tbl1 tbl2 B B1 B2 bitsB accVars accBits remD with
      | some tr =>
          TreeResTree.isValid F tr = true ∧
          (∀ lt ∈ tr.rootClause, lt ∈ clauseOfBits B bitsB ++ clauseOfBits accVars accBits) ∧
          tr.leaves ≤ 2 ^ remD.length * max M1 M2 ∧
          treeResWidth tr ≤ max W (cnfWidth F)
      | none =>
          ∃ (fullVars : List (Fin n)) (fullBits : List Bool),
            fullVars.Nodup ∧ fullBits.length = fullVars.length ∧
            (∀ v ∈ fullVars, v ∉ B) ∧
            (∀ v ∈ B1, v ∈ B ∨ v ∈ fullVars) ∧
            (∀ v ∈ B2, v ∈ B ∨ v ∈ fullVars) ∧
            tbl1 (B1.map (evalPairs (B.zip bitsB ++ fullVars.zip fullBits))) = none ∧
            tbl2 (B2.map (evalPairs (B.zip bitsB ++ fullVars.zip fullBits))) = none
  | [], accVars, accBits, hacc_nd, _, hacc_len, hacc_disj, _, h1_sub, h2_sub, _ => by
      dsimp only [treeElim]
      let σ := evalPairs (B.zip bitsB ++ accVars.zip accBits)
      let target := clauseOfBits B bitsB ++ clauseOfBits accVars accBits
      have hB_map : B.map σ = bitsB := map_evalPairs_append_fst B accVars bitsB accBits hB_nd hbitsB
      have hacc_map : accVars.map σ = accBits :=
        map_evalPairs_append_snd B accVars bitsB accBits hacc_nd hacc_len hacc_disj
      have h1' : ∀ v ∈ B1, v ∈ B ∨ v ∈ accVars := fun v hv => by
        rcases h1_sub v hv with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · cases h
      have h2' : ∀ v ∈ B2, v ∈ B ∨ v ∈ accVars := fun v hv => by
        rcases h2_sub v hv with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · cases h
      cases h1 : tbl1 (B1.map σ) with
      | some tr1 =>
          obtain ⟨hv1, hsub1, hl1, hw1⟩ := htbl1 (B1.map σ) tr1 (by simp) h1
          have hall := subset_clauseOfBits_of_vars_sub B1 B accVars σ bitsB accBits hB_map hacc_map h1'
          refine ⟨hv1, fun lt hlt => ?_, by simpa using Nat.le_trans hl1 (Nat.le_max_left _ _), hw1⟩
          exact decide_eq_true_eq.mp (List.all_eq_true.mp hall lt (hsub1 lt hlt))
      | none =>
          cases h2 : tbl2 (B2.map σ) with
          | some tr2 =>
              obtain ⟨hv2, hsub2, hl2, hw2⟩ := htbl2 (B2.map σ) tr2 (by simp) h2
              have hall := subset_clauseOfBits_of_vars_sub B2 B accVars σ bitsB accBits hB_map hacc_map h2'
              refine ⟨hv2, fun lt hlt => ?_, by simpa using Nat.le_trans hl2 (Nat.le_max_right _ _), hw2⟩
              exact decide_eq_true_eq.mp (List.all_eq_true.mp hall lt (hsub2 lt hlt))
          | none =>
              exact ⟨accVars, accBits, hacc_nd, hacc_len, hacc_disj, h1', h2', h1, h2⟩
  | v :: ds, accVars, accBits, hacc_nd, hrem_nd, hacc_len, hacc_disj, hrem_disj,
      h1_sub, h2_sub, hW => by
      dsimp only [treeElim]
      have hv_nB : v ∉ B := (hrem_disj v List.mem_cons_self).1
      have hv_nacc : v ∉ accVars := (hrem_disj v List.mem_cons_self).2
      have hnd_v : (v :: accVars).Nodup := List.nodup_cons.mpr ⟨hv_nacc, hacc_nd⟩
      have hrem_nd' := (List.nodup_cons.mp hrem_nd).2
      have hdisj_v : ∀ u ∈ v :: accVars, u ∉ B := fun u hu => by
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hv_nB
        · exact hacc_disj u hu'
      have hdisj_ds : ∀ u ∈ ds, u ∉ B ∧ u ∉ v :: accVars := fun u hu =>
        have h1 := hrem_disj u (List.mem_cons_of_mem v hu)
        ⟨h1.1, fun hu' => by
          rcases List.mem_cons.mp hu' with rfl | hu''
          · exact (List.nodup_cons.mp hrem_nd).1 hu
          · exact h1.2 hu''⟩
      have h1_sub' : ∀ u ∈ B1, u ∈ B ∨ u ∈ v :: accVars ∨ u ∈ ds := fun u hu => by
        rcases h1_sub u hu with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (List.mem_cons_of_mem v h))
        · rcases List.mem_cons.mp h with rfl | h'
          · exact Or.inr (Or.inl List.mem_cons_self)
          · exact Or.inr (Or.inr h')
      have h2_sub' : ∀ u ∈ B2, u ∈ B ∨ u ∈ v :: accVars ∨ u ∈ ds := fun u hu => by
        rcases h2_sub u hu with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (List.mem_cons_of_mem v h))
        · rcases List.mem_cons.mp h with rfl | h'
          · exact Or.inr (Or.inl List.mem_cons_self)
          · exact Or.inr (Or.inr h')
      have hW' : B.length + (v :: accVars).length + ds.length ≤ W := by
        simp only [List.length_cons] at hW ⊢; omega
      have ihL := treeElim_spec F W M1 M2 tbl1 tbl2 B B1 B2 bitsB hB_nd hbitsB htbl1 htbl2
        ds (v :: accVars) (false :: accBits) hnd_v hrem_nd' (by simpa using hacc_len)
        hdisj_v hdisj_ds h1_sub' h2_sub' hW'
      cases hEL : treeElim tbl1 tbl2 B B1 B2 bitsB (v :: accVars) (false :: accBits) ds with
      | none =>
          rw [hEL] at ihL
          exact ihL
      | some trL =>
          rw [hEL] at ihL
          dsimp only at ihL ⊢
          obtain ⟨hvL, hsubL, hlL, hwL⟩ := ihL
          have h2pow : 2 ^ ds.length * max M1 M2 ≤ 2 ^ (v :: ds).length * max M1 M2 := by
            simp only [List.length_cons, Nat.pow_succ]
            rw [Nat.mul_assoc, Nat.mul_comm 2 (max M1 M2), ← Nat.mul_assoc, Nat.mul_two]
            exact Nat.le_add_right _ _
          by_cases hmemL : trL.rootClause.any (fun lt => decide (lt = ⟨v, true⟩)) = true
          · have hnotL : (!trL.rootClause.any (fun lt => decide (lt = ⟨v, true⟩))) = false := by
              rw [hmemL]; rfl
            rw [ite_eq_right (by rw [hnotL]; exact Bool.false_ne_true)]
            have ihR := treeElim_spec F W M1 M2 tbl1 tbl2 B B1 B2 bitsB hB_nd hbitsB htbl1 htbl2
              ds (v :: accVars) (true :: accBits) hnd_v hrem_nd' (by simpa using hacc_len)
              hdisj_v hdisj_ds h1_sub' h2_sub' hW'
            cases hER : treeElim tbl1 tbl2 B B1 B2 bitsB (v :: accVars) (true :: accBits) ds with
            | none =>
                rw [hER] at ihR
                exact ihR
            | some trR =>
                rw [hER] at ihR
                dsimp only at ihR ⊢
                obtain ⟨hvR, hsubR, hlR, hwR⟩ := ihR
                by_cases hmemR : trR.rootClause.any (fun lt => decide (lt = ⟨v, false⟩)) = true
                · have hnotR : (!trR.rootClause.any (fun lt => decide (lt = ⟨v, false⟩))) = false := by
                    rw [hmemR]; rfl
                  rw [ite_eq_right (by rw [hnotR]; exact Bool.false_ne_true)]
                  let target := clauseOfBits B bitsB ++ clauseOfBits accVars accBits
                  have hposL : ({ var := v, sign := true } : Lit n) ∈ trL.rootClause := by
                    obtain ⟨lt, hlt, heq⟩ := List.any_eq_true.mp hmemL
                    exact decide_eq_true_eq.mp heq ▸ hlt
                  have hnegR : ({ var := v, sign := false } : Lit n) ∈ trR.rootClause := by
                    obtain ⟨lt, hlt, heq⟩ := List.any_eq_true.mp hmemR
                    exact decide_eq_true_eq.mp heq ▸ hlt
                  have hallL : trL.rootClause.all (fun lt =>
                      decide (lt = { var := v, sign := true }) || decide (lt ∈ target)) = true := by
                    rw [List.all_eq_true]
                    intro lt hlt
                    have hmem := hsubL lt hlt
                    simp only [clauseOfBits, Bool.not_false, List.mem_append, List.mem_cons] at hmem
                    rcases hmem with h | rfl | h
                    · simp [target, h]
                    · simp
                    · simp [target, h]
                  have hallR : trR.rootClause.all (fun lt =>
                      decide (lt = { var := v, sign := false }) || decide (lt ∈ target)) = true := by
                    rw [List.all_eq_true]
                    intro lt hlt
                    have hmem := hsubR lt hlt
                    simp only [clauseOfBits, Bool.not_true, List.mem_append, List.mem_cons] at hmem
                    rcases hmem with h | rfl | h
                    · simp [target, h]
                    · simp
                    · simp [target, h]
                  have hval : TreeResTree.isValid F (TreeResTree.resolve v target trL trR) = true := by
                    rw [TreeResTree.isValid.eq_2]
                    simp [hvL, hvR, hposL, hnegR, hallL, hallR]
                  have hcw : clauseWidth target ≤ W := by
                    refine Nat.le_trans (clauseWidth_le_length target) ?_
                    dsimp only [target]
                    rw [List.length_append]
                    have h1 := clauseOfBits_length_le B bitsB
                    have h2 := clauseOfBits_length_le accVars accBits
                    simp only [List.length_cons] at hW
                    omega
                  have hleaves : (TreeResTree.resolve v target trL trR).leaves ≤
                      2 ^ (v :: ds).length * max M1 M2 := by
                    simp only [TreeResTree.leaves, List.length_cons, Nat.pow_succ]
                    have heq : 2 ^ ds.length * 2 * max M1 M2 =
                        2 ^ ds.length * max M1 M2 + 2 ^ ds.length * max M1 M2 := by
                      rw [Nat.mul_assoc, Nat.mul_comm 2 (max M1 M2), ← Nat.mul_assoc, Nat.mul_two]
                    omega
                  have hwidth : treeResWidth (TreeResTree.resolve v target trL trR) ≤ max W (cnfWidth F) := by
                    rw [treeResWidth.eq_2]
                    exact Nat.max_le.mpr ⟨Nat.le_trans hcw (Nat.le_max_left _ _), Nat.max_le.mpr ⟨hwL, hwR⟩⟩
                  exact ⟨hval, fun _ h => h, hleaves, hwidth⟩
                · have hyesR : (!trR.rootClause.any (fun lt => decide (lt = ⟨v, false⟩))) = true := by
                    cases hc : trR.rootClause.any (fun lt => decide (lt = ⟨v, false⟩)) with
                    | false => rfl
                    | true => exact False.elim (hmemR hc)
                  rw [ite_eq_left hyesR]
                  refine ⟨hvR, fun lt hlt => ?_, Nat.le_trans hlR h2pow, hwR⟩
                  have hmem := hsubR lt hlt
                  simp only [clauseOfBits, Bool.not_true, List.mem_append, List.mem_cons] at hmem
                  rcases hmem with h | rfl | h
                  · exact List.mem_append_left _ h
                  · exfalso
                    exact hmemR (List.any_eq_true.mpr ⟨_, hlt, decide_eq_true rfl⟩)
                  · exact List.mem_append_right _ h
          · have hyesL : (!trL.rootClause.any (fun lt => decide (lt = ⟨v, true⟩))) = true := by
              cases hc : trL.rootClause.any (fun lt => decide (lt = ⟨v, true⟩)) with
              | false => rfl
              | true => exact False.elim (hmemL hc)
            rw [ite_eq_left hyesL]
            refine ⟨hvL, fun lt hlt => ?_, Nat.le_trans hlL h2pow, hwL⟩
            have hmem := hsubL lt hlt
            simp only [clauseOfBits, Bool.not_false, List.mem_append, List.mem_cons] at hmem
            rcases hmem with h | rfl | h
            · exact List.mem_append_left _ h
            · exfalso
              exact hmemL (List.any_eq_true.mpr ⟨_, hlt, decide_eq_true rfl⟩)
            · exact List.mem_append_right _ h

private def treeMerge {n : Nat} (F : CNF n)
    (A1 A2 A : List (Fin (cnfHypergraph F).numE))
    (tbl1 tbl2 : List Bool → Option (TreeResTree n)) :
    List Bool → Option (TreeResTree n) :=
  let B := cnfBoundary F A
  let B1 := cnfBoundary F A1
  let B2 := cnfBoundary F A2
  let U := canonSubset n fun v => memBool v B || memBool v B1 || memBool v B2
  let D := U.filter fun v => !memBool v B
  fun bitsB => treeElim tbl1 tbl2 B B1 B2 bitsB [] [] D

private theorem treeMerge_spec {n : Nat} (F : CNF n) (w M1 M2 : Nat)
    (A1 A2 A : List (Fin (cnfHypergraph F).numE))
    (S : List (Fin (cnfHypergraph F).numE))
    (tbl1 tbl2 : List Bool → Option (TreeResTree n))
    (hcov : ∀ e, e ∈ A ↔ e ∈ A1 ∨ e ∈ A2)
    (hdisj12 : ∀ e ∈ A1, e ∉ A2)
    (hdisj1S : ∀ e ∈ A1, e ∉ S) (hsub2S : ∀ e ∈ A2, e ∈ S)
    (hB_le : (cnfBoundary F A).length ≤ 2 * w)
    (hS_le : (cnfBoundary F S).length ≤ w)
    (ht1 : TreeTblOk F (3 * w) M1 A1 tbl1)
    (ht2 : TreeTblOk F (3 * w) M2 A2 tbl2) :
    TreeTblOk F (3 * w) (2 ^ w * max M1 M2) A (treeMerge F A1 A2 A tbl1 tbl2) := by
  intro bitsB hbl
  dsimp only [treeMerge]
  let H := cnfHypergraph F
  let B := cnfBoundary F A
  let B1 := cnfBoundary F A1
  let B2 := cnfBoundary F A2
  let U := canonSubset n fun v => memBool v B || memBool v B1 || memBool v B2
  let D := U.filter fun v => !memBool v B
  have hB_nd : B.Nodup := cnfBoundary_nodup F A
  have hU_nd : U.Nodup := canonSubset_nodup _ _
  have hD_nd : D.Nodup := hU_nd.filter _
  have hD_sub_S : ∀ v ∈ D, v ∈ cutBoundary H S := by
    intro v hv
    have hmemU := (List.mem_filter.mp hv).1
    have hf := (List.mem_filter.mp hv).2
    have hvnB : v ∉ B := fun hvB => by
      have hm : memBool v B = true := List.any_eq_true.mpr ⟨v, hvB, decide_eq_true rfl⟩
      rw [hm] at hf; simp at hf
    rw [mem_canonSubset] at hmemU
    simp only [Bool.or_eq_true, memBool, List.any_eq_true, decide_eq_true_eq] at hmemU
    rcases hmemU with (⟨u, hu, heq⟩ | ⟨u, hu, heq⟩) | ⟨u, hu, heq⟩
    · exact False.elim (hvnB (heq ▸ hu))
    · exact cutBoundary_partition_sub H A A1 A2 S hcov hdisj1S hsub2S v (Or.inl (heq ▸ hu)) hvnB
    · exact cutBoundary_partition_sub H A A1 A2 S hcov hdisj1S hsub2S v (Or.inr (heq ▸ hu)) hvnB
  have hD_le : D.length ≤ w :=
    Nat.le_trans (list_inj_length_le D (cutBoundary H S) hD_nd id hD_sub_S (fun _ _ _ _ h => h)) hS_le
  have hD_disj : ∀ v ∈ D, v ∉ B := fun v hv hvB => by
    have hf := (List.mem_filter.mp hv).2
    have hm : memBool v B = true := List.any_eq_true.mpr ⟨v, hvB, decide_eq_true rfl⟩
    rw [hm] at hf; simp at hf
  have h1_sub : ∀ v ∈ B1, v ∈ B ∨ v ∈ ([] : List (Fin n)) ∨ v ∈ D := fun v hv => by
    by_cases hvB : v ∈ B
    · exact Or.inl hvB
    · refine Or.inr (Or.inr (List.mem_filter.mpr ⟨?_, ?_⟩))
      · rw [mem_canonSubset]
        have hm : memBool v B1 = true := List.any_eq_true.mpr ⟨v, hv, decide_eq_true rfl⟩
        simp [hm]
      · cases hm : memBool v B with
        | false => rfl
        | true =>
            exfalso
            obtain ⟨u, hu, heq⟩ := List.any_eq_true.mp hm
            exact hvB (by rw [decide_eq_true_eq.mp heq]; exact hu)
  have h2_sub : ∀ v ∈ B2, v ∈ B ∨ v ∈ ([] : List (Fin n)) ∨ v ∈ D := fun v hv => by
    by_cases hvB : v ∈ B
    · exact Or.inl hvB
    · refine Or.inr (Or.inr (List.mem_filter.mpr ⟨?_, ?_⟩))
      · rw [mem_canonSubset]
        have hm : memBool v B2 = true := List.any_eq_true.mpr ⟨v, hv, decide_eq_true rfl⟩
        simp [hm]
      · cases hm : memBool v B with
        | false => rfl
        | true =>
            exfalso
            obtain ⟨u, hu, heq⟩ := List.any_eq_true.mp hm
            exact hvB (by rw [decide_eq_true_eq.mp heq]; exact hu)
  have hht1 : ∀ bits tr, bits.length = B1.length → tbl1 bits = some tr →
      TreeResTree.isValid F tr = true ∧ (∀ lt ∈ tr.rootClause, lt ∈ clauseOfBits B1 bits) ∧
      tr.leaves ≤ M1 ∧ treeResWidth tr ≤ max (3 * w) (cnfWidth F) := by
    intro bits tr hl hs
    have h0 := ht1 bits hl
    rw [hs] at h0
    exact h0
  have hht2 : ∀ bits tr, bits.length = B2.length → tbl2 bits = some tr →
      TreeResTree.isValid F tr = true ∧ (∀ lt ∈ tr.rootClause, lt ∈ clauseOfBits B2 bits) ∧
      tr.leaves ≤ M2 ∧ treeResWidth tr ≤ max (3 * w) (cnfWidth F) := by
    intro bits tr hl hs
    have h0 := ht2 bits hl
    rw [hs] at h0
    exact h0
  have hW : B.length + ([] : List (Fin n)).length + D.length ≤ 3 * w := by
    have hB' : B.length ≤ 2 * w := hB_le
    simp only [List.length_nil, Nat.add_zero]
    omega
  have helim := treeElim_spec F (3 * w) M1 M2 tbl1 tbl2 B B1 B2 bitsB hB_nd hbl hht1 hht2
    D [] [] List.nodup_nil hD_nd rfl (fun _ h => by cases h)
    (fun v hv => ⟨hD_disj v hv, fun h => by cases h⟩) h1_sub h2_sub hW
  cases hres : treeElim tbl1 tbl2 B B1 B2 bitsB [] [] D with
  | some tr =>
      rw [hres] at helim
      obtain ⟨hval, hsub_cls, hl_le, hwid⟩ := helim
      have hpow : 2 ^ D.length ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hD_le
      refine ⟨hval, fun lt hlt => ?_, Nat.le_trans hl_le (Nat.mul_le_mul_right _ hpow), hwid⟩
      simpa [clauseOfBits] using hsub_cls lt hlt
  | none =>
      rw [hres] at helim
      obtain ⟨fV, fB, _, _, _, _, _, ht1_none, ht2_none⟩ := helim
      let γ := evalPairs (B.zip bitsB ++ fV.zip fB)
      have hγ_B : B.map γ = bitsB := map_evalPairs_append_fst B fV bitsB fB hB_nd hbl
      have hγ_1 := ht1 (B1.map γ) (by simp [B1])
      rw [ht1_none] at hγ_1
      obtain ⟨σ1, hσ1_map, β1, hβ1_eq, hβ1_sat⟩ := hγ_1
      have hγ_2 := ht2 (B2.map γ) (by simp [B2])
      rw [ht2_none] at hγ_2
      obtain ⟨σ2, hσ2_map, β2, hβ2_eq, hβ2_sat⟩ := hγ_2
      have heq1 : ∀ v ∈ B1, β1 v = γ v := fun v hv =>
        (hβ1_eq v hv).trans (eq_on_mem_of_map_eq σ1 γ hσ1_map v hv)
      have heq2 : ∀ v ∈ B2, β2 v = γ v := fun v hv =>
        (hβ2_eq v hv).trans (eq_on_mem_of_map_eq σ2 γ hσ2_map v hv)
      let β : Fin n → Bool := fun v =>
        if A1.any (fun e => H.inc e v) then β1 v else β2 v
      refine ⟨γ, hγ_B, β, ?_, ?_⟩
      · intro v hvB
        have hv12 : v ∈ B1 ∨ v ∈ B2 := by
          obtain ⟨⟨e₁, he₁, hi₁⟩, ⟨e₂, he₂, hi₂⟩⟩ := (mem_cutBoundary_iff H A v).mp hvB
          rcases (hcov e₁).mp he₁ with h1 | h2
          · exact Or.inl ((mem_cutBoundary_iff H A1 v).mpr ⟨⟨e₁, h1, hi₁⟩,
              ⟨e₂, fun h => he₂ ((hcov e₂).mpr (Or.inl h)), hi₂⟩⟩)
          · exact Or.inr ((mem_cutBoundary_iff H A2 v).mpr ⟨⟨e₁, h2, hi₁⟩,
              ⟨e₂, fun h => he₂ ((hcov e₂).mpr (Or.inr h)), hi₂⟩⟩)
        rcases hv12 with hv1 | hv2
        · have hex1 : ∃ e ∈ A1, H.inc e v = true := ((mem_cutBoundary_iff H A1 v).mp hv1).1
          have hany : (A1.any fun e => H.inc e v) = true := List.any_eq_true.mpr hex1
          dsimp only [β]
          rw [ite_eq_left hany, heq1 v hv1]
        · by_cases hany : (A1.any fun e => H.inc e v) = true
          · have hex1 := List.any_eq_true.mp hany
            have hex2 : ∃ e ∈ A2, H.inc e v = true := ((mem_cutBoundary_iff H A2 v).mp hv2).1
            have hv1 : v ∈ B1 := (mem_cutBoundary_iff H A1 v).mpr (by
              obtain ⟨e₂, he₂, hi₂⟩ := hex2
              exact ⟨hex1, e₂, fun h => hdisj12 e₂ h he₂, hi₂⟩)
            dsimp only [β]
            rw [ite_eq_left hany, heq1 v hv1]
          · dsimp only [β]
            rw [ite_eq_right hany, heq2 v hv2]
      · intro e he
        rcases (hcov e).mp he with he1 | he2
        · have hev : (F[e.val]'e.isLt).eval β = (F[e.val]'e.isLt).eval β1 := by
            simp only [Clause.eval]
            apply list_any_congr
            intro lt hlt
            have hinc : H.inc e lt.var = true :=
              (cnfHypergraph_inc_iff F e lt.var).mpr ⟨lt, hlt, rfl⟩
            have hany : (A1.any fun e' => H.inc e' lt.var) = true :=
              List.any_eq_true.mpr ⟨e, he1, hinc⟩
            dsimp only [Lit.eval, β]
            rw [ite_eq_left hany]
          rw [hev]
          exact hβ1_sat e he1
        · have hev : (F[e.val]'e.isLt).eval β = (F[e.val]'e.isLt).eval β2 := by
            simp only [Clause.eval]
            apply list_any_congr
            intro lt hlt
            have hinc : H.inc e lt.var = true :=
              (cnfHypergraph_inc_iff F e lt.var).mpr ⟨lt, hlt, rfl⟩
            by_cases hany : (A1.any fun e' => H.inc e' lt.var) = true
            · have hex1 := List.any_eq_true.mp hany
              have hv1 : lt.var ∈ B1 := (mem_cutBoundary_iff H A1 lt.var).mpr
                ⟨hex1, e, fun h => hdisj12 e h he2, hinc⟩
              have hv2 : lt.var ∈ B2 := (mem_cutBoundary_iff H A2 lt.var).mpr (by
                obtain ⟨e₁, he₁, hi₁⟩ := hex1
                exact ⟨⟨e, he2, hinc⟩, e₁, fun h => hdisj12 e₁ he₁ h, hi₁⟩)
              dsimp only [Lit.eval, β]
              rw [ite_eq_left hany, heq1 lt.var hv1, heq2 lt.var hv2]
            · dsimp only [Lit.eval, β]
              rw [ite_eq_right hany]
          rw [hev]
          exact hβ2_sat e he2

private def treeCompile {n : Nat} (F : CNF n) :
    RegionTree (Fin (cnfHypergraph F).numE) → List Bool → Option (TreeResTree n)
  | .whole t =>
      if _hN : t.leaves.length ≤ 1 then
        match t.leaves with
        | [e] => treeLeafTbl F e
        | _ => fun _ => none
      else
        let sp := splitZeroHole (2 * t.leaves.length / 3) t
        let ht := sp.1
        let m := sp.2
        if _hdec : m.leaves.length < t.leaves.length ∧ ht.leaves.length < t.leaves.length then
          let tblM := treeCompile F (.whole m)
          let tblH := treeCompile F (.holed ht)
          treeMerge F ht.leaves m.leaves t.leaves tblH tblM
        else fun _ => none
  | .holed ht =>
      if _hN : ht.leaves.length ≤ 1 then
        match ht.leaves with
        | [e] => treeLeafTbl F e
        | _ => fun _ => none
      else
        let sp := splitOneHole ((ht.leaves.length - 1) / 2) ht
        let top := sp.1
        let bot := sp.2
        match bot with
        | .hole _ => fun _ => none
        | .left child side =>
            let sideTbl : List Bool → Option (TreeResTree n) :=
              if _hside : side.leaves.length ≤ 2 * ht.leaves.length / 3 then
                if _hdecS : side.leaves.length < ht.leaves.length then
                  treeCompile F (.whole side)
                else fun _ => none
              else
                let spS := splitZeroHole (2 * side.leaves.length / 3) side
                if _hdecS : spS.2.leaves.length < ht.leaves.length ∧
                    spS.1.leaves.length < ht.leaves.length then
                  treeMerge F spS.1.leaves spS.2.leaves side.leaves
                    (treeCompile F (.holed spS.1)) (treeCompile F (.whole spS.2))
                else fun _ => none
            let botTbl : List Bool → Option (TreeResTree n) :=
              if child.leaves.length = 0 then sideTbl
              else if _hdecC : child.leaves.length < ht.leaves.length then
                treeMerge F child.leaves side.leaves bot.leaves
                  (treeCompile F (.holed child)) sideTbl
              else fun _ => none
            if top.leaves.length = 0 then botTbl
            else if _hdecT : top.leaves.length < ht.leaves.length then
              treeMerge F top.leaves bot.leaves ht.leaves
                (treeCompile F (.holed top)) botTbl
            else fun _ => none
        | .right side child =>
            let sideTbl : List Bool → Option (TreeResTree n) :=
              if _hside : side.leaves.length ≤ 2 * ht.leaves.length / 3 then
                if _hdecS : side.leaves.length < ht.leaves.length then
                  treeCompile F (.whole side)
                else fun _ => none
              else
                let spS := splitZeroHole (2 * side.leaves.length / 3) side
                if _hdecS : spS.2.leaves.length < ht.leaves.length ∧
                    spS.1.leaves.length < ht.leaves.length then
                  treeMerge F spS.1.leaves spS.2.leaves side.leaves
                    (treeCompile F (.holed spS.1)) (treeCompile F (.whole spS.2))
                else fun _ => none
            let botTbl : List Bool → Option (TreeResTree n) :=
              if child.leaves.length = 0 then sideTbl
              else if _hdecC : child.leaves.length < ht.leaves.length then
                treeMerge F side.leaves child.leaves bot.leaves
                  sideTbl (treeCompile F (.holed child))
              else fun _ => none
            if top.leaves.length = 0 then botTbl
            else if _hdecT : top.leaves.length < ht.leaves.length then
              treeMerge F top.leaves bot.leaves ht.leaves
                (treeCompile F (.holed top)) botTbl
            else fun _ => none
termination_by rt => rt.leaves.length
decreasing_by
  · exact _hdec.1
  · exact _hdec.2
  · exact _hdecS
  · exact _hdecS.2
  · exact _hdecS.1
  · exact _hdecC
  · exact _hdecT
  · exact _hdecS
  · exact _hdecS.2
  · exact _hdecS.1
  · exact _hdecC
  · exact _hdecT

private theorem pow_le_pow_of_mul_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

private theorem treeTblOk_of_eq {n : Nat} {F : CNF n} {W M1 M2 : Nat}
    {A1 A2 : List (Fin (cnfHypergraph F).numE)} {tbl : List Bool → Option (TreeResTree n)}
    (hA : A1 = A2) (hM : M1 ≤ M2) (h : TreeTblOk F W M1 A1 tbl) :
    TreeTblOk F W M2 A2 tbl := by
  subst hA
  intro bits hbl
  have h0 := h bits hbl
  cases ht : tbl bits with
  | none => rw [ht] at h0; exact h0
  | some tr =>
      rw [ht] at h0
      exact ⟨h0.1, h0.2.1, Nat.le_trans h0.2.2.1 hM, h0.2.2.2⟩

private theorem holedTree_eq_hole_of_leaves_zero {α : Type} :
    ∀ t : HoledTree α, t.leaves.length = 0 → ∃ h, t = .hole h
  | .hole h, _ => ⟨h, rfl⟩
  | .left _ r, h0 => by
      have := BTree_leaves_length_pos r
      simp only [HoledTree.leaves, List.length_append] at h0
      omega
  | .right l _, h0 => by
      have := BTree_leaves_length_pos l
      simp only [HoledTree.leaves, List.length_append] at h0
      omega

private theorem treeCompile_spec {n : Nat} (F : CNF n) (w : Nat) :
    ∀ (N : Nat) (rt : RegionTree (Fin (cnfHypergraph F).numE)),
      rt.leaves.length = N →
      GoodRegion (cnfHypergraph F) w rt →
      TreeTblOk F (3 * w) (2 ^ (3 * w * stepBound N)) rt.leaves (treeCompile F rt) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
      intro rt hlen hg
      cases rt with
      | whole t =>
          rw [treeCompile.eq_1]
          dsimp only [RegionTree.leaves] at ih hlen ⊢
          by_cases hN : t.leaves.length ≤ 1
          · have hN1 : N = 1 := by
              have hpos : 1 ≤ t.leaves.length := hg.2
              omega
            rw [dite_eq_left hN]
            rcases List.length_eq_one_iff.mp (by omega : t.leaves.length = 1) with ⟨e, heq⟩
            rw [heq]
            dsimp only
            have h1 : 1 ≤ 2 ^ (3 * w * stepBound N) := Nat.one_le_pow _ _ (by decide)
            intro bits hbl
            have hl := treeLeafTbl_spec F (3 * w) e bits hbl
            cases hlt : treeLeafTbl F e bits with
            | none => rw [hlt] at hl; exact hl
            | some tr =>
                rw [hlt] at hl
                exact ⟨hl.1, hl.2.1, Nat.le_trans hl.2.2.1 h1, hl.2.2.2⟩
          · rw [dite_eq_right hN]
            subst hlen
            have hwt : 2 ≤ t.leaves.length := by omega
            have hsp := splitZeroHole_two_thirds t hwt
            dsimp only at hsp
            obtain ⟨ho, hi, hm_le, hht_le, hm_pos, hht_pos⟩ := hsp
            let sp := splitZeroHole (2 * t.leaves.length / 3) t
            let ht := sp.1
            let m := sp.2
            have hm_le' : m.leaves.length ≤ 2 * t.leaves.length / 3 := hm_le
            have hht_le' : ht.leaves.length ≤ 2 * t.leaves.length / 3 := hht_le
            have hm_pos' : 1 ≤ m.leaves.length := hm_pos
            have hht_pos' : 1 ≤ ht.leaves.length := hht_pos
            have hdec : (splitZeroHole (2 * t.leaves.length / 3) t).2.leaves.length < t.leaves.length ∧
                (splitZeroHole (2 * t.leaves.length / 3) t).1.leaves.length < t.leaves.length := by
              change m.leaves.length < t.leaves.length ∧ ht.leaves.length < t.leaves.length
              omega
            rw [dite_eq_left hdec]
            have hg_ht : GoodRegion (cnfHypergraph F) w (.holed ht) := ⟨ho ▸ hg.1, hht_pos'⟩
            have hg_m : GoodRegion (cnfHypergraph F) w (.whole m) :=
              ⟨by dsimp only [m]; rw [← hi]; exact goodSubtree_inner_of_holed ht (ho ▸ hg.1), hm_pos'⟩
            have ihm := ih m.leaves.length hdec.1 (.whole m) rfl hg_m
            have ihht := ih ht.leaves.length hdec.2 (.holed ht) rfl hg_ht
            have hcov : ∀ e, e ∈ t.leaves ↔ e ∈ ht.leaves ∨ e ∈ m.leaves := fun e => by
              have hmem := holedTree_outer_mem_iff sp.1 e
              rw [ho, hi] at hmem
              exact hmem
            have hdisj : ∀ e ∈ ht.leaves, e ∉ m.leaves := by
              have hnd := (holedTree_leaves_nodup sp.1 (ho ▸ hg.1.2.2)).2.2
              rw [hi] at hnd
              exact hnd
            have hm_step : stepBound m.leaves.length + 1 ≤ stepBound t.leaves.length :=
              stepBound_succ_le_of_le_two_thirds hwt hm_pos' hm_le'
            have hht_step : stepBound ht.leaves.length + 1 ≤ stepBound t.leaves.length :=
              stepBound_succ_le_of_le_two_thirds hwt hht_pos' hht_le'
            have hM_max : 2 ^ w * max (2 ^ (3 * w * stepBound ht.leaves.length))
                (2 ^ (3 * w * stepBound m.leaves.length)) ≤
                2 ^ (3 * w * stepBound t.leaves.length) := by
              have hle1 : 3 * w * stepBound ht.leaves.length ≤ 3 * w * (stepBound t.leaves.length - 1) :=
                Nat.mul_le_mul_left _ (by omega)
              have hle2 : 3 * w * stepBound m.leaves.length ≤ 3 * w * (stepBound t.leaves.length - 1) :=
                Nat.mul_le_mul_left _ (by omega)
              have hmax : max (2 ^ (3 * w * stepBound ht.leaves.length))
                  (2 ^ (3 * w * stepBound m.leaves.length)) ≤
                  2 ^ (3 * w * (stepBound t.leaves.length - 1)) :=
                Nat.max_le.mpr ⟨pow_le_pow_of_mul_le hle1, pow_le_pow_of_mul_le hle2⟩
              have hm1 := Nat.mul_le_mul_left (2 ^ w) hmax
              rw [← Nat.pow_add] at hm1
              refine Nat.le_trans hm1 (pow_le_pow_of_mul_le ?_)
              have hstep1 : 1 ≤ stepBound t.leaves.length := stepBound_pos_of_two_le hwt
              have heq : 3 * w * stepBound t.leaves.length =
                  3 * w * (stepBound t.leaves.length - 1) + 3 * w := by
                conv_lhs =>
                  rw [show stepBound t.leaves.length = (stepBound t.leaves.length - 1) + 1 by omega,
                    Nat.mul_add, Nat.mul_one]
              omega
            have hmg := treeMerge_spec F w _ _ ht.leaves m.leaves t.leaves m.leaves
              (treeCompile F (.holed ht)) (treeCompile F (.whole m))
              hcov hdisj hdisj (fun _ h => h)
              (Nat.le_trans hg.1.1 (by omega)) hg_m.1.1 ihht ihm
            exact treeTblOk_of_eq rfl hM_max hmg
      | holed ht =>
          rw [treeCompile.eq_2]
          dsimp only [RegionTree.leaves] at ih hlen ⊢
          by_cases hN : ht.leaves.length ≤ 1
          · have hN1 : N = 1 := by
              have hpos : 1 ≤ ht.leaves.length := hg.2
              omega
            rw [dite_eq_left hN]
            rcases List.length_eq_one_iff.mp (by omega : ht.leaves.length = 1) with ⟨e, heq⟩
            rw [heq]
            dsimp only
            have h1 : 1 ≤ 2 ^ (3 * w * stepBound N) := Nat.one_le_pow _ _ (by decide)
            intro bits hbl
            have hl := treeLeafTbl_spec F (3 * w) e bits hbl
            cases hlt : treeLeafTbl F e bits with
            | none => rw [hlt] at hl; exact hl
            | some tr =>
                rw [hlt] at hl
                exact ⟨hl.1, hl.2.1, Nat.le_trans hl.2.2.1 h1, hl.2.2.2⟩
          · rw [dite_eq_right hN]
            subst hlen
            have hhtN : 2 ≤ ht.leaves.length := by omega
            let rem := (ht.leaves.length - 1) / 2
            have hrem_lt : rem < ht.leaves.length := by
              change (ht.leaves.length - 1) / 2 < ht.leaves.length
              omega
            have hsp := splitOneHole_spec rem ht hrem_lt
            dsimp only at hsp
            obtain ⟨hcomp, hbo, hto, hbi, hbot_gt, hsum, hch⟩ := hsp
            let top := (splitOneHole rem ht).1
            let bot := (splitOneHole rem ht).2
            have hsum' : top.leaves.length + bot.leaves.length = ht.leaves.length := hsum
            have hbot_gt' : (ht.leaves.length - 1) / 2 < bot.leaves.length := hbot_gt
            have htop_le : top.leaves.length ≤ 2 * ht.leaves.length / 3 := by omega
            have htop_lt : top.leaves.length < ht.leaves.length := by omega
            have hbot_lt_or : bot.leaves.length ≤ ht.leaves.length := by omega
            have hgood_bot_top := goodSubtree_of_holed_eq top bot hbo (hcomp.symm ▸ hg.1)
            have hg_bot_out : GoodSubtree (cnfHypergraph F) w bot.outer := hgood_bot_top.1
            have hg_top_out : GoodSubtree (cnfHypergraph F) w top.outer := hgood_bot_top.2
            have hnd_ht : ht.leaves.Nodup := (holedTree_leaves_nodup ht hg.1.2.2).1
            have hbot_nd : bot.leaves.Nodup := (holedTree_leaves_nodup bot hg_bot_out.2.2).1
            have htop_bot_cov : ∀ e, e ∈ ht.leaves ↔ e ∈ top.leaves ∨ e ∈ bot.leaves := by
              rw [← hcomp]
              exact (composeHoled_spec top bot hbo).2.2.1
            have htop_bot_disj : ∀ e ∈ top.leaves, e ∉ bot.leaves := fun e het heb => by
              have hm1 := (holedTree_leaves_nodup top hg_top_out.2.2).2.2 e het
              rw [← hbo] at hm1
              exact hm1 ((holedTree_outer_mem_iff bot e).mpr (Or.inl heb))
            have htop_disj_bout : ∀ e ∈ top.leaves, e ∉ bot.outer.leaves := fun e het => by
              rw [hbo]
              exact (holedTree_leaves_nodup top hg_top_out.2.2).2.2 e het
            have hbot_sub_bout : ∀ e ∈ bot.leaves, e ∈ bot.outer.leaves := fun e heb =>
              (holedTree_outer_mem_iff bot e).mpr (Or.inl heb)
            have helper_side_child :
                ∀ (child : HoledTree (Fin (cnfHypergraph F).numE))
                  (side : BTree (Fin (cnfHypergraph F).numE)) (isLeft : Bool),
                  (if isLeft then HoledTree.left child side else HoledTree.right side child) = bot →
                  GoodSubtree (cnfHypergraph F) w child.outer →
                  GoodSubtree (cnfHypergraph F) w side →
                  child.leaves.length ≤ rem →
                  (∀ e, e ∈ bot.leaves ↔ e ∈ child.leaves ∨ e ∈ side.leaves) →
                  (∀ e ∈ child.leaves, e ∉ side.leaves) →
                  let sideTbl : List Bool → Option (TreeResTree n) :=
                    if hside : side.leaves.length ≤ 2 * ht.leaves.length / 3 then
                      if _hdecS : side.leaves.length < ht.leaves.length then
                        treeCompile F (.whole side)
                      else fun _ => none
                    else
                      let spS := splitZeroHole (2 * side.leaves.length / 3) side
                      if _hdecS : spS.2.leaves.length < ht.leaves.length ∧ spS.1.leaves.length < ht.leaves.length then
                        treeMerge F spS.1.leaves spS.2.leaves side.leaves
                          (treeCompile F (.holed spS.1)) (treeCompile F (.whole spS.2))
                      else fun _ => none
                  let botTbl : List Bool → Option (TreeResTree n) :=
                    if child.leaves.length = 0 then sideTbl
                    else if _hdecC : child.leaves.length < ht.leaves.length then
                      if isLeft then
                        treeMerge F child.leaves side.leaves bot.leaves
                          (treeCompile F (.holed child)) sideTbl
                      else
                        treeMerge F side.leaves child.leaves bot.leaves
                          sideTbl (treeCompile F (.holed child))
                    else fun _ => none
                  let finalTbl : List Bool → Option (TreeResTree n) :=
                    if top.leaves.length = 0 then botTbl
                    else if _hdecT : top.leaves.length < ht.leaves.length then
                      treeMerge F top.leaves bot.leaves ht.leaves
                        (treeCompile F (.holed top)) botTbl
                    else fun _ => none
                  TreeTblOk F (3 * w) (2 ^ (3 * w * stepBound ht.leaves.length)) ht.leaves finalTbl := by
              intro child side isLeft hbot_eq hg_ch hg_sd hch_le hbot_cov hch_sd_disj
              let sideTbl : List Bool → Option (TreeResTree n) :=
                if hside : side.leaves.length ≤ 2 * ht.leaves.length / 3 then
                  if _hdecS : side.leaves.length < ht.leaves.length then treeCompile F (.whole side) else fun _ => none
                else
                  let spS := splitZeroHole (2 * side.leaves.length / 3) side
                  if _hdecS : spS.2.leaves.length < ht.leaves.length ∧ spS.1.leaves.length < ht.leaves.length then
                    treeMerge F spS.1.leaves spS.2.leaves side.leaves
                      (treeCompile F (.holed spS.1)) (treeCompile F (.whole spS.2))
                  else fun _ => none
              have hside_pos : 1 ≤ side.leaves.length := BTree_leaves_length_pos side
              have hbot_len_eq : bot.leaves.length = child.leaves.length + side.leaves.length := by
                cases isLeft
                · simp only [Bool.false_eq_true, ↓reduceIte] at hbot_eq
                  rw [← hbot_eq]; simp [HoledTree.leaves]; omega
                · simp only [↓reduceIte] at hbot_eq
                  rw [← hbot_eq]; simp [HoledTree.leaves]
              have hside_le_N : side.leaves.length ≤ ht.leaves.length := by omega
              have hstep_pos : 1 ≤ stepBound ht.leaves.length := stepBound_pos_of_two_le hhtN
              have hside_ok :
                  TreeTblOk F (3 * w) (2 ^ (3 * w * stepBound ht.leaves.length - 2 * w)) side.leaves sideTbl := by
                dsimp only [sideTbl]
                by_cases hside : side.leaves.length ≤ 2 * ht.leaves.length / 3
                · rw [dite_eq_left hside]
                  have hdecS : side.leaves.length < ht.leaves.length := by omega
                  rw [dite_eq_left hdecS]
                  have ihS := ih side.leaves.length hdecS (.whole side) rfl ⟨hg_sd, hside_pos⟩
                  have hst : stepBound side.leaves.length + 1 ≤ stepBound ht.leaves.length :=
                    stepBound_succ_le_of_le_two_thirds hhtN hside_pos hside
                  have hpow_le : 2 ^ (3 * w * stepBound side.leaves.length) ≤
                      2 ^ (3 * w * stepBound ht.leaves.length - 2 * w) := by
                    apply pow_le_pow_of_mul_le
                    have hmul : 3 * w * (stepBound side.leaves.length + 1) ≤
                        3 * w * stepBound ht.leaves.length :=
                      Nat.mul_le_mul_left _ hst
                    rw [Nat.mul_add, Nat.mul_one] at hmul
                    omega
                  exact treeTblOk_of_eq rfl hpow_le ihS
                · rw [dite_eq_right hside]
                  have hside2 : 2 ≤ side.leaves.length := by omega
                  have hspS := splitZeroHole_two_thirds side hside2
                  dsimp only at hspS
                  obtain ⟨hoS, hiS, hmS_le, hhtS_le, hmS_pos, hhtS_pos⟩ := hspS
                  let spS := splitZeroHole (2 * side.leaves.length / 3) side
                  have hmS_le' : spS.2.leaves.length ≤ 2 * side.leaves.length / 3 := hmS_le
                  have hhtS_le' : spS.1.leaves.length ≤ 2 * side.leaves.length / 3 := hhtS_le
                  have hmS_pos' : 1 ≤ spS.2.leaves.length := hmS_pos
                  have hhtS_pos' : 1 ≤ spS.1.leaves.length := hhtS_pos
                  have h2side_le : 2 * side.leaves.length / 3 ≤ 2 * ht.leaves.length / 3 := by omega
                  have hmS_23 : spS.2.leaves.length ≤ 2 * ht.leaves.length / 3 :=
                    Nat.le_trans hmS_le' h2side_le
                  have hhtS_23 : spS.1.leaves.length ≤ 2 * ht.leaves.length / 3 :=
                    Nat.le_trans hhtS_le' h2side_le
                  have hdecS : spS.2.leaves.length < ht.leaves.length ∧
                      spS.1.leaves.length < ht.leaves.length := by omega
                  rw [dite_eq_left hdecS]
                  have hgS_ht : GoodRegion (cnfHypergraph F) w (.holed spS.1) := ⟨hoS ▸ hg_sd, hhtS_pos'⟩
                  have hgS_m : GoodRegion (cnfHypergraph F) w (.whole spS.2) :=
                    ⟨hiS ▸ goodSubtree_inner_of_holed spS.1 (hoS ▸ hg_sd), hmS_pos'⟩
                  have ihmS := ih spS.2.leaves.length hdecS.1 (.whole spS.2) rfl hgS_m
                  have ihhtS := ih spS.1.leaves.length hdecS.2 (.holed spS.1) rfl hgS_ht
                  have hcovS : ∀ e, e ∈ side.leaves ↔ e ∈ spS.1.leaves ∨ e ∈ spS.2.leaves := fun e => by
                    rw [← hoS, ← hiS]; exact holedTree_outer_mem_iff spS.1 e
                  have hdisjS : ∀ e ∈ spS.1.leaves, e ∉ spS.2.leaves := by
                    rw [← hiS]; exact (holedTree_leaves_nodup spS.1 (hoS ▸ hg_sd.2.2)).2.2
                  have hmgS := treeMerge_spec F w _ _ spS.1.leaves spS.2.leaves side.leaves spS.2.leaves
                    (treeCompile F (.holed spS.1)) (treeCompile F (.whole spS.2))
                    hcovS hdisjS hdisjS (fun _ h => h)
                    (Nat.le_trans hg_sd.1 (by omega)) hgS_m.1.1 ihhtS ihmS
                  have hst1 := stepBound_succ_le_of_le_two_thirds hhtN hhtS_pos' hhtS_23
                  have hst2 := stepBound_succ_le_of_le_two_thirds hhtN hmS_pos' hmS_23
                  have hpowS : 2 ^ w * max (2 ^ (3 * w * stepBound spS.1.leaves.length))
                      (2 ^ (3 * w * stepBound spS.2.leaves.length)) ≤
                      2 ^ (3 * w * stepBound ht.leaves.length - 2 * w) := by
                    have hle1 : 3 * w * stepBound spS.1.leaves.length ≤
                        3 * w * (stepBound ht.leaves.length - 1) :=
                      Nat.mul_le_mul_left _ (by omega)
                    have hle2 : 3 * w * stepBound spS.2.leaves.length ≤
                        3 * w * (stepBound ht.leaves.length - 1) :=
                      Nat.mul_le_mul_left _ (by omega)
                    have hm := Nat.mul_le_mul_left (2 ^ w)
                      (Nat.max_le.mpr ⟨pow_le_pow_of_mul_le hle1, pow_le_pow_of_mul_le hle2⟩)
                    rw [← Nat.pow_add] at hm
                    refine Nat.le_trans hm (pow_le_pow_of_mul_le ?_)
                    have heq : 3 * w * stepBound ht.leaves.length =
                        3 * w * (stepBound ht.leaves.length - 1) + 3 * w := by
                      conv_lhs =>
                        rw [show stepBound ht.leaves.length = (stepBound ht.leaves.length - 1) + 1 by omega,
                          Nat.mul_add, Nat.mul_one]
                    omega
                  intro bits hbl
                  have h0 := hmgS bits hbl
                  cases hs : treeMerge F spS.1.leaves spS.2.leaves side.leaves
                      (treeCompile F (.holed spS.1)) (treeCompile F (.whole spS.2)) bits with
                  | none => rw [hs] at h0; exact h0
                  | some tr =>
                      rw [hs] at h0
                      exact ⟨h0.1, h0.2.1, Nat.le_trans h0.2.2.1 hpowS, h0.2.2.2⟩
              have hch_23 : child.leaves.length ≤ 2 * ht.leaves.length / 3 := by
                change child.leaves.length ≤ (ht.leaves.length - 1) / 2 at hch_le
                omega
              have hch_lt : child.leaves.length < ht.leaves.length := by omega
              let botTbl : List Bool → Option (TreeResTree n) :=
                if child.leaves.length = 0 then sideTbl
                else if _hdecC : child.leaves.length < ht.leaves.length then
                  if isLeft then
                    treeMerge F child.leaves side.leaves bot.leaves
                      (treeCompile F (.holed child)) sideTbl
                  else
                    treeMerge F side.leaves child.leaves bot.leaves
                      sideTbl (treeCompile F (.holed child))
                else fun _ => none
              have hbot_ok : TreeTblOk F (3 * w) (2 ^ (3 * w * stepBound ht.leaves.length - w)) bot.leaves botTbl := by
                dsimp only [botTbl]
                by_cases hch0 : child.leaves.length = 0
                · rw [ite_eq_left hch0]
                  have hnil : child.leaves = [] := List.eq_nil_of_length_eq_zero hch0
                  have hbot_eq_sd : bot.leaves = side.leaves := by
                    cases isLeft
                    · simp only [Bool.false_eq_true, ↓reduceIte] at hbot_eq
                      rw [← hbot_eq]; simp [HoledTree.leaves, hnil]
                    · simp only [↓reduceIte] at hbot_eq
                      rw [← hbot_eq]; simp [HoledTree.leaves, hnil]
                  rw [hbot_eq_sd]
                  have hpow_le : 2 ^ (3 * w * stepBound ht.leaves.length - 2 * w) ≤
                      2 ^ (3 * w * stepBound ht.leaves.length - w) :=
                    pow_le_pow_of_mul_le (by omega)
                  exact treeTblOk_of_eq rfl hpow_le hside_ok
                · rw [ite_eq_right hch0, dite_eq_left hch_lt]
                  have hch_pos : 1 ≤ child.leaves.length := Nat.pos_of_ne_zero hch0
                  have ihC := ih child.leaves.length hch_lt (.holed child) rfl ⟨hg_ch, hch_pos⟩
                  have hstC := stepBound_succ_le_of_le_two_thirds hhtN hch_pos hch_23
                  have hpowC : 2 ^ w * max (2 ^ (3 * w * stepBound child.leaves.length))
                      (2 ^ (3 * w * stepBound ht.leaves.length - 2 * w)) ≤
                      2 ^ (3 * w * stepBound ht.leaves.length - w) := by
                    have hleC : 3 * w * stepBound child.leaves.length ≤
                        3 * w * stepBound ht.leaves.length - 2 * w := by
                      have h1 : 3 * w * (stepBound child.leaves.length + 1) ≤
                          3 * w * stepBound ht.leaves.length :=
                        Nat.mul_le_mul_left _ hstC
                      rw [Nat.mul_add, Nat.mul_one] at h1
                      omega
                    have hmax := Nat.max_le.mpr ⟨pow_le_pow_of_mul_le hleC, Nat.le_refl _⟩
                    have hm := Nat.mul_le_mul_left (2 ^ w) hmax
                    rw [← Nat.pow_add] at hm
                    refine Nat.le_trans hm (pow_le_pow_of_mul_le ?_)
                    have h2w_le : 2 * w ≤ 3 * w * stepBound ht.leaves.length := by
                      have hm1 := Nat.mul_le_mul_left (3 * w) hstep_pos
                      omega
                    omega
                  have hbot_cut : (cnfBoundary F bot.leaves).length ≤ 2 * w :=
                    holedTree_cutOrder_le_two_mul bot hg_bot_out
                  cases isLeft
                  · rw [ite_eq_right Bool.false_ne_true]
                    simp only [Bool.false_eq_true, ↓reduceIte] at hbot_eq
                    have hcov' : ∀ e, e ∈ bot.leaves ↔ e ∈ side.leaves ∨ e ∈ child.leaves :=
                      fun e => (hbot_cov e).trans Or.comm
                    have hdisj' : ∀ e ∈ side.leaves, e ∉ child.leaves :=
                      fun e hes hec => hch_sd_disj e hec hes
                    have hdisj_sd_cout : ∀ e ∈ side.leaves, e ∉ child.outer.leaves := by
                      have hnd_bot := hg_bot_out.2.2
                      rw [← hbot_eq] at hnd_bot
                      simp only [HoledTree.outer, BTree.leaves] at hnd_bot
                      exact fun e hes hec => (List.nodup_append.mp hnd_bot).2.2 e hes e hec rfl
                    have hsub_ch_cout : ∀ e ∈ child.leaves, e ∈ child.outer.leaves :=
                      fun e hec => (holedTree_outer_mem_iff child e).mpr (Or.inl hec)
                    have hmg := treeMerge_spec F w _ _ side.leaves child.leaves
                      bot.leaves child.outer.leaves
                      sideTbl (treeCompile F (.holed child)) hcov' hdisj' hdisj_sd_cout
                      hsub_ch_cout hbot_cut hg_ch.1 hside_ok ihC
                    have hpowC' : 2 ^ w * max (2 ^ (3 * w * stepBound ht.leaves.length - 2 * w))
                        (2 ^ (3 * w * stepBound child.leaves.length)) ≤
                        2 ^ (3 * w * stepBound ht.leaves.length - w) := by
                      rw [Nat.max_comm]; exact hpowC
                    exact treeTblOk_of_eq rfl hpowC' hmg
                  · rw [ite_eq_left rfl]
                    have hmg := treeMerge_spec F w _ _ child.leaves side.leaves
                      bot.leaves side.leaves
                      (treeCompile F (.holed child)) sideTbl hbot_cov hch_sd_disj hch_sd_disj
                      (fun _ h => h) hbot_cut hg_sd.1 ihC hside_ok
                    exact treeTblOk_of_eq rfl hpowC hmg
              dsimp only
              by_cases htop0 : top.leaves.length = 0
              · rw [ite_eq_left htop0]
                obtain ⟨hh, htop_hole⟩ := holedTree_eq_hole_of_leaves_zero top htop0
                have hht_eq_bot : ht = bot := by
                  calc ht = composeHoled top bot := hcomp.symm
                    _ = composeHoled (.hole hh) bot := by rw [htop_hole]
                    _ = bot := rfl
                have hpow_le : 2 ^ (3 * w * stepBound ht.leaves.length - w) ≤
                    2 ^ (3 * w * stepBound ht.leaves.length) :=
                  pow_le_pow_of_mul_le (Nat.sub_le _ _)
                exact treeTblOk_of_eq (congrArg HoledTree.leaves hht_eq_bot.symm) hpow_le hbot_ok
              · rw [ite_eq_right htop0, dite_eq_left htop_lt]
                have htop_pos : 1 ≤ top.leaves.length := Nat.pos_of_ne_zero htop0
                have ihT := ih top.leaves.length htop_lt (.holed top) rfl ⟨hg_top_out, htop_pos⟩
                have hstT := stepBound_succ_le_of_le_two_thirds hhtN htop_pos htop_le
                have hpowT : 2 ^ w * max (2 ^ (3 * w * stepBound top.leaves.length))
                    (2 ^ (3 * w * stepBound ht.leaves.length - w)) ≤
                    2 ^ (3 * w * stepBound ht.leaves.length) := by
                  have hleT : 3 * w * stepBound top.leaves.length ≤
                      3 * w * stepBound ht.leaves.length - w := by
                    have h1 : 3 * w * (stepBound top.leaves.length + 1) ≤
                        3 * w * stepBound ht.leaves.length :=
                      Nat.mul_le_mul_left _ hstT
                    rw [Nat.mul_add, Nat.mul_one] at h1
                    omega
                  have hmax := Nat.max_le.mpr ⟨pow_le_pow_of_mul_le hleT, Nat.le_refl _⟩
                  have hm := Nat.mul_le_mul_left (2 ^ w) hmax
                  rw [← Nat.pow_add] at hm
                  refine Nat.le_trans hm (pow_le_pow_of_mul_le ?_)
                  have hw_le : w ≤ 3 * w * stepBound ht.leaves.length := by
                    have hm1 := Nat.mul_le_mul_left (3 * w) hstep_pos
                    omega
                  omega
                have hht_cut : (cnfBoundary F ht.leaves).length ≤ 2 * w :=
                  holedTree_cutOrder_le_two_mul ht hg.1
                have hmg := treeMerge_spec F w _ _ top.leaves bot.leaves ht.leaves bot.outer.leaves
                  (treeCompile F (.holed top)) botTbl htop_bot_cov htop_bot_disj htop_disj_bout
                  hbot_sub_bout hht_cut hg_bot_out.1 ihT hbot_ok
                intro bits hbl
                have h0 := hmg bits hbl
                cases hs : treeMerge F top.leaves bot.leaves ht.leaves
                    (treeCompile F (.holed top)) botTbl bits with
                | none => rw [hs] at h0; exact h0
                | some tr =>
                    rw [hs] at h0
                    exact ⟨h0.1, h0.2.1, Nat.le_trans h0.2.2.1 hpowT, h0.2.2.2⟩
            cases hbot_eq : (splitOneHole ((ht.leaves.length - 1) / 2) ht).2 with
            | hole h =>
                dsimp only [rem] at hch
                rw [hbot_eq] at hch
                exact False.elim hch
            | left child side =>
                dsimp only
                have hbot_cut : GoodSubtree (cnfHypergraph F) w bot.outer := hg_bot_out
                dsimp only [bot, rem] at hbot_cut
                rw [hbot_eq] at hbot_cut
                have hg_ch := goodSubtree_left hbot_cut
                have hg_sd := goodSubtree_right hbot_cut
                dsimp only [rem] at hch
                rw [hbot_eq] at hch
                have hch_le : child.leaves.length ≤ rem := hch
                have hbot_cov : ∀ e, e ∈ bot.leaves ↔ e ∈ child.leaves ∨ e ∈ side.leaves := fun e => by
                  dsimp only [bot, rem]; rw [hbot_eq]; simp [HoledTree.leaves]
                have hdisj_cs : ∀ e ∈ child.leaves, e ∉ side.leaves := fun e hec hes => by
                  have hnd_b := hbot_nd
                  dsimp only [bot, rem] at hnd_b
                  rw [hbot_eq] at hnd_b
                  simp only [HoledTree.leaves] at hnd_b
                  exact (List.nodup_append.mp hnd_b).2.2 e hec e hes rfl
                have hres := helper_side_child child side true (by dsimp only [bot, rem]; simp [hbot_eq])
                  hg_ch hg_sd hch_le hbot_cov hdisj_cs
                dsimp only [bot, rem] at hres
                rw [hbot_eq] at hres
                exact hres
            | right side child =>
                dsimp only
                have hbot_cut : GoodSubtree (cnfHypergraph F) w bot.outer := hg_bot_out
                dsimp only [bot, rem] at hbot_cut
                rw [hbot_eq] at hbot_cut
                have hg_sd := goodSubtree_left hbot_cut
                have hg_ch := goodSubtree_right hbot_cut
                dsimp only [rem] at hch
                rw [hbot_eq] at hch
                have hch_le : child.leaves.length ≤ rem := hch
                have hbot_cov : ∀ e, e ∈ bot.leaves ↔ e ∈ child.leaves ∨ e ∈ side.leaves := fun e => by
                  dsimp only [bot, rem]; rw [hbot_eq]; simp [HoledTree.leaves]; exact Or.comm
                have hdisj_cs : ∀ e ∈ child.leaves, e ∉ side.leaves := fun e hec hes => by
                  have hnd_b := hbot_nd
                  dsimp only [bot, rem] at hnd_b
                  rw [hbot_eq] at hnd_b
                  simp only [HoledTree.leaves] at hnd_b
                  exact (List.nodup_append.mp hnd_b).2.2 e hes e hec rfl
                have hres := helper_side_child child side false (by dsimp only [bot, rem]; simp [hbot_eq])
                  hg_ch hg_sd hch_le hbot_cov hdisj_cs
                dsimp only [bot, rem] at hres
                rw [hbot_eq] at hres
                exact hres

private theorem treeResTree_size_eq_two_leaves_sub_one {n : Nat} :
    ∀ t : TreeResTree n, t.size + 1 = 2 * t.leaves
  | .leaf _ => by simp [TreeResTree.size.eq_1, TreeResTree.leaves]
  | .resolve _ _ l r => by
      have hl := treeResTree_size_eq_two_leaves_sub_one l
      have hr := treeResTree_size_eq_two_leaves_sub_one r
      simp only [TreeResTree.size.eq_2, TreeResTree.leaves]
      omega

/-- **Alekhnovich--Razborov Centroid-Balanced Tree Resolution Upper Bound**: any
unsatisfiable `CNF n` formula `F` with primal hypergraph branchwidth at most `w`
has a `TreeResProof F` of width `≤ max (3 * w) (cnfWidth F)` and size bounded by
`2 * 2 ^ (3 * w * (2 * F.length.log2 + 1))`. -/
theorem boundedBranchWidth_treeRes_ub {n w : Nat} (F : CNF n)
    (hunsat : F.Unsatisfiable) (hbw : HasCNFBranchWidth F w) :
    ∃ t : TreeResProof F,
      treeResWidth t.tree ≤ max (3 * w) (cnfWidth F) ∧
      t.tree.leaves ≤ 2 ^ (3 * w * (2 * F.length.log2 + 1)) ∧
      t.tree.size ≤ 2 * 2 ^ (3 * w * (2 * F.length.log2 + 1)) := by
  have hF_ne : F.length ≠ 0 := by
    intro h0
    have hnil : F = [] := List.eq_nil_of_length_eq_zero h0
    have hev := hunsat (fun _ => false)
    rw [hnil] at hev
    simp [CNF.eval] at hev
  obtain ⟨bd, hbd⟩ := hbw
  rcases hbd_opt : bd.tree with _ | t₀
  · exact False.elim (hF_ne (bd.empty_iff.mp hbd_opt))
  · have hsp := branchDecomp_some_spec bd hbd_opt
    have hord : t₀.internalOrder (cnfHypergraph F) ≤ w := Nat.le_trans hsp.2.2 hbd
    have hB_nil : cnfBoundary F t₀.leaves = [] :=
      cutBoundary_all_eq_nil (cnfHypergraph F) t₀.leaves hsp.2.1
    have hcut0 : cutOrder (cnfHypergraph F) t₀.leaves ≤ w := by
      change (cnfBoundary F t₀.leaves).length ≤ w
      simp [hB_nil]
    have htbl := treeCompile_spec F w t₀.leaves.length (.whole t₀) rfl
      ⟨⟨hcut0, hord, hsp.1⟩, BTree_leaves_length_pos t₀⟩ [] (by simp [RegionTree.leaves, hB_nil])
    cases htr : treeCompile F (.whole t₀) [] with
    | none =>
        exfalso
        rw [htr] at htbl
        obtain ⟨_, _, β, _, hsat⟩ := htbl
        have heval : F.eval β = true := by
          rw [CNF.eval, List.all_eq_true]
          intro c hc
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
          exact hsat ⟨i, hi⟩ (hsp.2.1 ⟨i, hi⟩)
        have hfalse := hunsat β
        rw [heval] at hfalse
        cases hfalse
    | some tr =>
        rw [htr] at htbl
        have hroot_nil : tr.rootClause = [] :=
          List.eq_nil_iff_forall_not_mem.mpr fun lt hlt => by
            have hm := htbl.2.1 lt hlt
            simp [RegionTree.leaves, hB_nil, clauseOfBits] at hm
        let t : TreeResProof F := ⟨tr, htbl.1, hroot_nil⟩
        have hleaves_F : t₀.leaves.length ≤ F.length :=
          nodup_fin_length_le t₀.leaves id (fun _ _ h => h) hsp.1
        have hpos_t := BTree_leaves_length_pos t₀
        have hlog_le : t₀.leaves.length.log2 ≤ F.length.log2 := log2_le_of_le hpos_t hleaves_F
        have hsb : stepBound t₀.leaves.length ≤ 2 * F.length.log2 + 1 :=
          Nat.le_trans (stepBound_le_two_log2_add_one t₀.leaves.length) (by omega)
        have hpow_bd : 2 ^ (3 * w * stepBound t₀.leaves.length) ≤
            2 ^ (3 * w * (2 * F.length.log2 + 1)) :=
          pow_le_pow_of_mul_le (Nat.mul_le_mul_left _ hsb)
        have hleaves_bd : t.tree.leaves ≤ 2 ^ (3 * w * (2 * F.length.log2 + 1)) :=
          Nat.le_trans htbl.2.2.1 hpow_bd
        have hsize_bd : t.tree.size ≤ 2 * 2 ^ (3 * w * (2 * F.length.log2 + 1)) := by
          have hs := treeResTree_size_eq_two_leaves_sub_one t.tree
          omega
        exact ⟨t, htbl.2.2.2, hleaves_bd, hsize_bd⟩

/-- **Bounded-Branchwidth Regular Resolution Upper Bound**: every
unsatisfiable CNF `F` of hypergraph branchwidth at most `w` has a regular
resolution refutation of size at most `2 * 2 ^ (3 * w * (2 * F.length.log2 + 1))`. -/
theorem boundedBranchWidth_regularRes_ub {n w : Nat} (F : CNF n)
    (hunsat : F.Unsatisfiable) (hbw : HasCNFBranchWidth F w) :
    ∃ ρ : RegularResProof F,
      ρ.size ≤ 2 * 2 ^ (3 * w * (2 * F.length.log2 + 1)) := by
  obtain ⟨t, _, hleaves, _⟩ := boundedBranchWidth_treeRes_ub F hunsat hbw
  obtain ⟨ρ, hρ_le, _⟩ := treeRes_to_regularRes t
  exact ⟨ρ, Nat.le_trans hρ_le (Nat.mul_le_mul_left 2 hleaves)⟩

/-! ## Section 4: Bounded-Treewidth Tseitin Formulas and Canonical Linear Refutations -/

private theorem parityClausesAux_vars_mem {n : Nat} :
    ∀ (vs : List (Fin n)) (b : Bool) (c : Clause n) (lt : Lit n),
      c ∈ parityClausesAux vs b → lt ∈ c → lt.var ∈ vs
  | [], b, c, _, hc, hlt => by
      rw [parityClausesAux.eq_1] at hc
      split at hc
      · rcases List.mem_singleton.mp hc with rfl; cases hlt
      · cases hc
  | v :: vs, b, c, lt, hc, hlt => by
      rw [parityClausesAux.eq_2, List.mem_append, List.mem_map, List.mem_map] at hc
      rcases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩ <;>
        rcases List.mem_cons.mp hlt with rfl | hlt'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (parityClausesAux_vars_mem vs (!b) c' lt hc' hlt')
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (parityClausesAux_vars_mem vs b c' lt hc' hlt')

private theorem tseitinCNF_length_le (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (Δ : Nat) (hdeg : TseitinHasMaxDeg G Δ) :
    (tseitinCNF G charge).length ≤ G.numV * 2 ^ Δ := by
  have haux : ∀ (vs : List (Fin G.numE)) (b : Bool),
      (parityClausesAux vs b).length ≤ 2 ^ vs.length := by
    intro vs
    induction vs with
    | nil =>
        intro b
        cases b <;> simp [parityClausesAux.eq_1]
    | cons v vs ih =>
        intro b
        rw [parityClausesAux.eq_2, List.length_append, List.length_map, List.length_map,
          List.length_cons, Nat.pow_succ, Nat.mul_two]
        exact Nat.add_le_add (ih (!b)) (ih b)
  dsimp only [tseitinCNF]
  have hfold : ∀ (xs : List (Fin G.numV)),
      (xs.flatMap fun v => parityClausesAux (incEdges G v) (charge v)).length ≤
        xs.length * 2 ^ Δ := by
    intro xs
    induction xs with
    | nil => simp
    | cons v vs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have h1 := haux (incEdges G v) (charge v)
        have h2 : 2 ^ (incEdges G v).length ≤ 2 ^ Δ := Nat.pow_le_pow_right (by decide) (hdeg v)
        omega
  simpa using hfold (List.finRange G.numV)

private def flatMapOwnerList {α β : Type} (f : α → List β) : List α → List α
  | [] => []
  | x :: xs => (f x).map (fun _ => x) ++ flatMapOwnerList f xs

private theorem flatMapOwnerList_length {α β : Type} (f : α → List β) :
    ∀ xs : List α, (flatMapOwnerList f xs).length = (xs.flatMap f).length
  | [] => rfl
  | x :: xs => by
      simp only [flatMapOwnerList, List.flatMap_cons, List.length_append, List.length_map,
        flatMapOwnerList_length f xs]

private theorem flatMapOwnerList_spec {α β : Type} (f : α → List β) :
    ∀ (xs : List α) (i : Nat) (hi : i < (xs.flatMap f).length),
      GetElem.getElem (flatMapOwnerList f xs) i (flatMapOwnerList_length f xs ▸ hi) ∈ xs ∧
      GetElem.getElem (xs.flatMap f) i hi ∈
        f (GetElem.getElem (flatMapOwnerList f xs) i (flatMapOwnerList_length f xs ▸ hi))
  | [], i, hi => by simp at hi
  | x :: xs, i, hi => by
      simp only [flatMapOwnerList, List.flatMap_cons]
      by_cases hlt : i < (f x).length
      · have hi1 : i < ((f x).map fun _ => x).length := by simpa using hlt
        rw [List.getElem_append_left hi1, List.getElem_append_left hlt, List.getElem_map]
        exact ⟨List.mem_cons_self, List.getElem_mem hlt⟩
      · have hle : ((f x).map fun _ => x).length ≤ i := by simpa using Nat.le_of_not_lt hlt
        have hle' : (f x).length ≤ i := Nat.le_of_not_lt hlt
        have hi2 : i - (f x).length < (xs.flatMap f).length := by
          simp only [List.flatMap_cons, List.length_append] at hi; omega
        rw [List.getElem_append_right hle, List.getElem_append_right hle']
        simp only [List.length_map]
        obtain ⟨hm1, hm2⟩ := flatMapOwnerList_spec f xs (i - (f x).length) hi2
        exact ⟨List.mem_cons_of_mem _ hm1, hm2⟩

private def tseitinClauseOwner (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (i : Fin (cnfHypergraph (tseitinCNF G charge)).numE) : Fin G.numV :=
  let owners := flatMapOwnerList (fun v => parityClausesAux (incEdges G v) (charge v))
    (List.finRange G.numV)
  owners[i.val]'(by
    dsimp only [owners]
    rw [flatMapOwnerList_length]
    exact i.isLt)

private theorem tseitinCNF_inc_mem_incEdges (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (i : Fin (cnfHypergraph (tseitinCNF G charge)).numE) (e : Fin G.numE)
    (hinc : (cnfHypergraph (tseitinCNF G charge)).inc i e = true) :
    e ∈ incEdges G (tseitinClauseOwner G charge i) := by
  obtain ⟨lt, hlt_mem, rfl⟩ := (cnfHypergraph_inc_iff (tseitinCNF G charge) i e).mp hinc
  have hsp := flatMapOwnerList_spec (fun v => parityClausesAux (incEdges G v) (charge v))
    (List.finRange G.numV) i.val i.isLt
  exact parityClausesAux_vars_mem _ _ _ lt hsp.2 hlt_mem

private def optBTreeOfList {α : Type} : List α → Option (BTree α)
  | [] => none
  | [x] => some (.leaf x)
  | x :: y :: rest =>
      match optBTreeOfList (y :: rest) with
      | none => some (.leaf x)
      | some tr => some (.node (.leaf x) tr)

private theorem optBTreeOfList_eq_none_iff {α : Type} :
    ∀ xs : List α, optBTreeOfList xs = none ↔ xs = []
  | [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [_] => by constructor <;> (intro h; cases h)
  | _ :: y :: rest => by
      dsimp only [optBTreeOfList]
      cases optBTreeOfList (y :: rest) <;> constructor <;> (intro h; cases h)

private theorem optBTreeOfList_leaves {α : Type} :
    ∀ (xs : List α) (t : BTree α), optBTreeOfList xs = some t → t.leaves = xs
  | [], _, h => by cases h
  | [x], t, h => by cases h; rfl
  | x :: y :: rest, t, h => by
      dsimp only [optBTreeOfList] at h
      cases hsub : optBTreeOfList (y :: rest) with
      | none => exact absurd hsub ((optBTreeOfList_eq_none_iff (y :: rest)).not.mpr (by simp))
      | some tr =>
          rw [hsub] at h
          cases h
          simp [BTree.leaves, optBTreeOfList_leaves (y :: rest) tr hsub]

private theorem vertexBlock_internalOrder_le (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (v : Fin G.numV) (C : Nat) (hdeg : (incEdges G v).length ≤ C) :
    ∀ (t : BTree (Fin (cnfHypergraph (tseitinCNF G charge)).numE)),
      (∀ i ∈ t.leaves, tseitinClauseOwner G charge i = v) →
      cutOrder (cnfHypergraph (tseitinCNF G charge)) t.leaves ≤ C ∧
      t.internalOrder (cnfHypergraph (tseitinCNF G charge)) ≤ C := by
  have hsub_cut : ∀ (A : List (Fin (cnfHypergraph (tseitinCNF G charge)).numE)),
      (∀ i ∈ A, tseitinClauseOwner G charge i = v) →
      cutOrder (cnfHypergraph (tseitinCNF G charge)) A ≤ C := by
    intro A hA
    have hsub : ∀ e ∈ cutBoundary (cnfHypergraph (tseitinCNF G charge)) A, e ∈ incEdges G v := by
      intro e he
      obtain ⟨⟨i, hiA, hinc⟩, _⟩ := (mem_cutBoundary_iff (cnfHypergraph (tseitinCNF G charge)) A e).mp he
      rw [← hA i hiA]
      exact tseitinCNF_inc_mem_incEdges G charge i e hinc
    exact Nat.le_trans (list_inj_length_le _ _ (canonSubset_nodup _ _) id hsub (fun _ _ _ _ h => h)) hdeg
  intro t
  induction t with
  | leaf i =>
      intro hi
      refine ⟨hsub_cut [i] hi, ?_⟩
      simp [BTree.internalOrder_le_iff]
  | node l r ihl ihr =>
      intro hlr
      have hl : ∀ i ∈ l.leaves, tseitinClauseOwner G charge i = v :=
        fun i hi => hlr i (List.mem_append_left r.leaves hi)
      have hr : ∀ i ∈ r.leaves, tseitinClauseOwner G charge i = v :=
        fun i hi => hlr i (List.mem_append_right l.leaves hi)
      obtain ⟨h1, h2⟩ := ihl hl
      obtain ⟨h3, h4⟩ := ihr hr
      refine ⟨hsub_cut (l.leaves ++ r.leaves) hlr, ?_⟩
      rw [BTree.internalOrder_le_iff]
      exact ⟨h1, h3, h2, h4⟩

private def expandCarvingTree (G : TseitinGraph) (charge : Fin G.numV → Bool) :
    BTree (Fin G.numV) → Option (BTree (Fin (cnfHypergraph (tseitinCNF G charge)).numE))
  | .leaf v =>
      let block := (List.finRange (cnfHypergraph (tseitinCNF G charge)).numE).filter fun i =>
        decide (tseitinClauseOwner G charge i = v)
      optBTreeOfList block
  | .node l r =>
      match expandCarvingTree G charge l, expandCarvingTree G charge r with
      | none, tr => tr
      | tl, none => tl
      | some tl, some tr => some (.node tl tr)

private theorem expandCarvingTree_spec (G : TseitinGraph) (charge : Fin G.numV → Bool) (C : Nat) :
    ∀ vt : BTree (Fin G.numV),
      vt.leaves.Nodup → vt.carvingOrder G ≤ C →
      match expandCarvingTree G charge vt with
      | none => ∀ i : Fin (cnfHypergraph (tseitinCNF G charge)).numE, tseitinClauseOwner G charge i ∉ vt.leaves
      | some ct =>
          ct.leaves.Nodup ∧
          (∀ i : Fin (cnfHypergraph (tseitinCNF G charge)).numE,
            i ∈ ct.leaves ↔ tseitinClauseOwner G charge i ∈ vt.leaves) ∧
          cutOrder (cnfHypergraph (tseitinCNF G charge)) ct.leaves ≤ (cutEdges G vt.leaves).length ∧
          ct.internalOrder (cnfHypergraph (tseitinCNF G charge)) ≤ C
  | .leaf v, _, hord => by
      dsimp only [expandCarvingTree]
      let block : List (Fin (cnfHypergraph (tseitinCNF G charge)).numE) :=
        (List.finRange (cnfHypergraph (tseitinCNF G charge)).numE).filter fun i =>
          decide (tseitinClauseOwner G charge i = v)
      have hnd_blk : block.Nodup := (List.nodup_finRange _).filter _
      have hblk_iff : ∀ i : Fin (cnfHypergraph (tseitinCNF G charge)).numE,
          i ∈ block ↔ tseitinClauseOwner G charge i = v := fun i => by
        dsimp only [block]
        rw [List.mem_filter]
        simp only [List.mem_finRange, true_and, decide_eq_true_eq]
      have hcut_v : (incEdges G v).length ≤ C := by
        rw [← cutEdges_singleton_length G v]
        simpa [BTree.carvingOrder_le_iff] using hord
      change match optBTreeOfList block with
        | none => _
        | some ct => _
      cases hopt : optBTreeOfList block with
      | none =>
          have hnil := (optBTreeOfList_eq_none_iff block).mp hopt
          intro i hi
          simp only [BTree.leaves, List.mem_singleton] at hi
          have hib : i ∈ block := (hblk_iff i).mpr hi
          rw [hnil] at hib
          cases hib
      | some ct =>
          have hlvs := optBTreeOfList_leaves block ct hopt
          have hown : ∀ i ∈ ct.leaves, tseitinClauseOwner G charge i = v := fun i hi => by
            rw [hlvs] at hi; exact (hblk_iff i).mp hi
          obtain ⟨hco, hio⟩ := vertexBlock_internalOrder_le G charge v C hcut_v ct hown
          refine ⟨by rw [hlvs]; exact hnd_blk, fun i => ?_, ?_, hio⟩
          · rw [hlvs, hblk_iff i]; simp [BTree.leaves]
          · dsimp only [BTree.leaves]
            rw [cutEdges_singleton_length G v]
            have hsub : ∀ e ∈ cutBoundary (cnfHypergraph (tseitinCNF G charge)) ct.leaves, e ∈ incEdges G v := by
              intro e he
              obtain ⟨⟨i, hi, hinc⟩, _⟩ :=
                (mem_cutBoundary_iff (cnfHypergraph (tseitinCNF G charge)) ct.leaves e).mp he
              rw [← hown i hi]
              exact tseitinCNF_inc_mem_incEdges G charge i e hinc
            exact list_inj_length_le _ _ (canonSubset_nodup _ _) id hsub (fun _ _ _ _ h => h)
  | .node l r, hnd, hord => by
      rw [BTree.carvingOrder_le_iff] at hord
      obtain ⟨hcutL, hcutR, hordL, hordR⟩ := hord
      have hnd_app := List.nodup_append.mp hnd
      have ihl := expandCarvingTree_spec G charge C l hnd_app.1 hordL
      have ihr := expandCarvingTree_spec G charge C r hnd_app.2.1 hordR
      dsimp only [expandCarvingTree]
      have hcut_sub : ∀ (ct : BTree (Fin (cnfHypergraph (tseitinCNF G charge)).numE)),
          (∀ i, i ∈ ct.leaves ↔ tseitinClauseOwner G charge i ∈ (BTree.node l r).leaves) →
          cutOrder (cnfHypergraph (tseitinCNF G charge)) ct.leaves ≤
            (cutEdges G (BTree.node l r).leaves).length := by
        intro ct hiff
        have hsub : ∀ e : Fin G.numE,
            e ∈ cutBoundary (cnfHypergraph (tseitinCNF G charge)) ct.leaves →
            e ∈ cutEdges G (BTree.node l r).leaves := by
          intro e he
          obtain ⟨⟨i₁, hi₁, hinc₁⟩, ⟨i₂, hi₂, hinc₂⟩⟩ :=
            (mem_cutBoundary_iff (cnfHypergraph (tseitinCNF G charge)) ct.leaves e).mp he
          have hv₁ := (hiff i₁).mp hi₁
          have hv₂ : tseitinClauseOwner G charge i₂ ∉ (BTree.node l r).leaves :=
            fun h => hi₂ ((hiff i₂).mpr h)
          have he₁ := (incEdges_mem_iff G (tseitinClauseOwner G charge i₁) e).mp
            (tseitinCNF_inc_mem_incEdges G charge i₁ e hinc₁)
          have he₂ := (incEdges_mem_iff G (tseitinClauseOwner G charge i₂) e).mp
            (tseitinCNF_inc_mem_incEdges G charge i₂ e hinc₂)
          rw [cutEdges_mem_iff]
          rcases he₁ with h1 | h1 <;> rcases he₂ with h2 | h2
          · exact False.elim (hv₂ (h2 ▸ h1 ▸ hv₁))
          · exact Or.inl ⟨h1 ▸ hv₁, fun hm => hv₂ (h2 ▸ hm)⟩
          · exact Or.inr ⟨fun hm => hv₂ (h2 ▸ hm), h1 ▸ hv₁⟩
          · exact False.elim (hv₂ (h2 ▸ h1 ▸ hv₁))
        exact list_inj_length_le _ _ (canonSubset_nodup _ _) id hsub (fun _ _ _ _ h => h)
      cases hl : expandCarvingTree G charge l with
      | none =>
          rw [hl] at ihl
          cases hr : expandCarvingTree G charge r with
          | none =>
              rw [hr] at ihr; dsimp only
              intro i hi
              simp only [BTree.leaves, List.mem_append] at hi
              exact hi.elim (ihl i) (ihr i)
          | some tr =>
              rw [hr] at ihr; dsimp only
              obtain ⟨hnd_r, hiff_r, _, hio_r⟩ := ihr
              have hiff : ∀ i, i ∈ tr.leaves ↔ tseitinClauseOwner G charge i ∈ (BTree.node l r).leaves := fun i => by
                simp only [BTree.leaves, List.mem_append]
                exact ⟨fun h => Or.inr ((hiff_r i).mp h),
                  fun h => h.elim (fun h1 => absurd h1 (ihl i)) (fun h2 => (hiff_r i).mpr h2)⟩
              exact ⟨hnd_r, hiff, hcut_sub tr hiff, hio_r⟩
      | some tl =>
          rw [hl] at ihl
          cases hr : expandCarvingTree G charge r with
          | none =>
              rw [hr] at ihr; dsimp only
              obtain ⟨hnd_l, hiff_l, _, hio_l⟩ := ihl
              have hiff : ∀ i, i ∈ tl.leaves ↔ tseitinClauseOwner G charge i ∈ (BTree.node l r).leaves := fun i => by
                simp only [BTree.leaves, List.mem_append]
                exact ⟨fun h => Or.inl ((hiff_l i).mp h),
                  fun h => h.elim (fun h1 => (hiff_l i).mpr h1) (fun h2 => absurd h2 (ihr i))⟩
              exact ⟨hnd_l, hiff, hcut_sub tl hiff, hio_l⟩
          | some tr =>
              rw [hr] at ihr; dsimp only
              obtain ⟨hnd_l, hiff_l, hco_l, hio_l⟩ := ihl
              obtain ⟨hnd_r, hiff_r, hco_r, hio_r⟩ := ihr
              have hnd_lr : (BTree.node tl tr).leaves.Nodup := by
                simp only [BTree.leaves]
                refine List.nodup_append.mpr ⟨hnd_l, hnd_r, fun a ha b hb eq => ?_⟩
                subst eq
                exact hnd_app.2.2 _ ((hiff_l a).mp ha) _ ((hiff_r a).mp hb) rfl
              have hiff : ∀ i, i ∈ (BTree.node tl tr).leaves ↔
                  tseitinClauseOwner G charge i ∈ (BTree.node l r).leaves := fun i => by
                simp only [BTree.leaves, List.mem_append, hiff_l i, hiff_r i]
              have hio : (BTree.node tl tr).internalOrder (cnfHypergraph (tseitinCNF G charge)) ≤ C := by
                rw [BTree.internalOrder_le_iff]
                exact ⟨Nat.le_trans hco_l hcutL, Nat.le_trans hco_r hcutR, hio_l, hio_r⟩
              exact ⟨hnd_lr, hiff, hcut_sub _ hiff, hio⟩

private theorem hasCNFBranchWidth_tseitin_of_carving (G : TseitinGraph)
    (charge : Fin G.numV → Bool) {cw : Nat} (hcw : HasCarvingWidth G cw) :
    HasCNFBranchWidth (tseitinCNF G charge) cw := by
  obtain ⟨cd, hcd⟩ := hcw
  cases hcdt : cd.tree with
  | none =>
      have hV0 : G.numV = 0 := cd.empty_iff.mp hcdt
      have hfr : List.finRange G.numV = [] := List.eq_nil_of_length_eq_zero (by simpa using hV0)
      have hF0 : (tseitinCNF G charge).length = 0 := by dsimp only [tseitinCNF]; rw [hfr]; rfl
      exact ⟨⟨none, ⟨fun _ => hF0, fun _ => rfl⟩, trivial, trivial⟩, by simp [BranchDecomp.width]⟩
  | some vt =>
      rcases cd with ⟨opt, hemp, hnd, hcov⟩
      cases hcdt
      dsimp only at hnd hcov
      dsimp only [CarvingDecomp.width] at hcd
      have hsp := expandCarvingTree_spec G charge cw vt hnd hcd
      cases hexp : expandCarvingTree G charge vt with
      | none =>
          rw [hexp] at hsp
          have hF0 : (tseitinCNF G charge).length = 0 := by
            by_contra hne
            have hi : (0 : Nat) < (tseitinCNF G charge).length := Nat.pos_of_ne_zero hne
            exact hsp ⟨0, hi⟩ (hcov _)
          exact ⟨⟨none, ⟨fun _ => hF0, fun _ => rfl⟩, trivial, trivial⟩, by simp [BranchDecomp.width]⟩
      | some ct =>
          rw [hexp] at hsp
          obtain ⟨hnd_c, hiff_c, _, hio_c⟩ := hsp
          have hF_pos : (cnfHypergraph (tseitinCNF G charge)).numE ≠ 0 := by
            intro h0
            have hne : ct.leaves ≠ [] := List.ne_nil_of_length_pos (BTree_leaves_length_pos ct)
            obtain ⟨i, _⟩ := List.exists_mem_of_ne_nil ct.leaves hne
            exact Nat.not_lt_zero i.val (h0 ▸ i.isLt)
          have hemp_bd : (some ct : Option (BTree (Fin (cnfHypergraph (tseitinCNF G charge)).numE))) =
              none ↔ (cnfHypergraph (tseitinCNF G charge)).numE = 0 :=
            ⟨(fun h => by cases h), fun h => False.elim (hF_pos h)⟩
          exact ⟨⟨some ct, hemp_bd, hnd_c, fun i => (hiff_c i).mpr (hcov _)⟩, hio_c⟩

/-- **Bounded-Carving-Width Tseitin DAG Resolution Upper Bound**: any odd-charge
Tseitin instance over a `TseitinGraph G` with max degree `≤ Δ` and carving width
`≤ cw` admits a `DAGResProof` of narrow width `≤ 3 * cw / 2`, width
`≤ max (3 * cw / 2) Δ`, and size `≤ 5 * G.numV * 2 ^ (Δ + 3 * cw / 2)`. -/
theorem bounded_carvingWidth_tseitin_dagRes_ub (G : TseitinGraph)
    (charge : Fin G.numV → Bool) (hcharge : totalCharge G charge = true)
    {Δ cw : Nat} (hdeg : TseitinHasMaxDeg G Δ) (hcw : HasCarvingWidth G cw) :
    ∃ π : DAGResProof (tseitinCNF G charge),
      narrowWidth π ≤ 3 * cw / 2 ∧
      π.width ≤ max (3 * cw / 2) Δ ∧
      π.size ≤ 5 * G.numV * 2 ^ (Δ + 3 * cw / 2) := by
  have hunsat := tseitinCNF_unsat G charge hcharge
  have hbw := hasCNFBranchWidth_tseitin_of_carving G charge hcw
  obtain ⟨π, hnw, hw, hsz⟩ := boundedBranchWidth_dagRes_fpt (tseitinCNF G charge) hunsat hbw
  have hcnfw : cnfWidth (tseitinCNF G charge) ≤ Δ := tseitinCNF_width_le G charge Δ hdeg
  have hlen : (tseitinCNF G charge).length ≤ G.numV * 2 ^ Δ := tseitinCNF_length_le G charge Δ hdeg
  have hsz' : π.size ≤ 5 * G.numV * 2 ^ (Δ + 3 * cw / 2) := by
    refine Nat.le_trans hsz ?_
    have hmul := Nat.mul_le_mul_right (2 ^ (3 * cw / 2)) (Nat.mul_le_mul_left 5 hlen)
    rw [Nat.mul_assoc 5 (G.numV * 2 ^ Δ) (2 ^ (3 * cw / 2)),
      Nat.mul_assoc G.numV (2 ^ Δ) (2 ^ (3 * cw / 2)), ← Nat.pow_add, ← Nat.mul_assoc] at hmul
    exact hmul
  exact ⟨π, hnw, Nat.le_trans hw (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
    Nat.le_trans hcnfw (Nat.le_max_right _ _)⟩), hsz'⟩

/-- **Bounded-Treewidth Tseitin DAG Resolution Upper Bound**: for any graph `G`
of treewidth `≤ tw` and max degree `≤ Δ`, every odd-charge Tseitin CNF admits a
`DAGResProof` of width `≤ max (3 * (Δ * max 1 (tw + 1)) / 2) Δ` and size
`≤ 5 * G.numV * 2 ^ (Δ + 3 * (Δ * max 1 (tw + 1)) / 2)`. -/
theorem bounded_treewidth_tseitin_dagRes_ub (G : TseitinGraph)
    (charge : Fin G.numV → Bool) (hcharge : totalCharge G charge = true)
    {Δ tw : Nat} (hdeg : TseitinHasMaxDeg G Δ)
    (htw : HasTreeWidth (tseitinToHypergraph G) tw) :
    ∃ π : DAGResProof (tseitinCNF G charge),
      narrowWidth π ≤ 3 * (Δ * max 1 (tw + 1)) / 2 ∧
      π.width ≤ max (3 * (Δ * max 1 (tw + 1)) / 2) Δ ∧
      π.size ≤ 5 * G.numV * 2 ^ (Δ + 3 * (Δ * max 1 (tw + 1)) / 2) :=
  bounded_carvingWidth_tseitin_dagRes_ub G charge hcharge hdeg
    (cw_le_deg_mul_bw hdeg (bw_le_tw_plus_one htw))

private theorem filterMap_fin_incEdges_le {N : Nat} (xs : List Nat) (vs : List (Fin N))
    (hnd : vs.Nodup) (hsub : ∀ e ∈ vs, e.val ∈ xs) : vs.length ≤ xs.length := by
  let p : Nat → Option (Fin N) := fun k => if h : k < N then some ⟨k, h⟩ else none
  have hmem : ∀ e ∈ vs, e ∈ xs.filterMap p := fun e he =>
    List.mem_filterMap.mpr ⟨e.val, hsub e he, by simp [p, e.isLt]⟩
  exact Nat.le_trans (list_inj_length_le vs (xs.filterMap p) hnd id hmem (fun _ _ _ _ h => h))
    (List.length_filterMap_le p xs)

/-- `pathGraph n` has maximum vertex degree at most `2`. -/
theorem pathGraph_maxDeg_two (n : Nat) : TseitinHasMaxDeg (pathGraph n) 2 := by
  intro v
  refine filterMap_fin_incEdges_le [v.val, v.val - 1] (incEdges (pathGraph n) v)
    (incEdges_nodup _ v) fun e he => ?_
  rw [incEdges_mem_iff] at he
  simp only [pathGraph, pathEndpoints] at he
  rcases he with h | h
  · have hv := congrArg Fin.val h; dsimp only at hv; simp [hv]
  · have hv := congrArg Fin.val h; dsimp only at hv; simp; omega

/-- `cycleGraph n` has maximum vertex degree at most `2`. -/
theorem cycleGraph_maxDeg_two (n : Nat) : TseitinHasMaxDeg (cycleGraph n) 2 := by
  intro v
  by_cases hn : n ≤ 1
  · have he : incEdges (cycleGraph n) v = [] := by
      dsimp only [incEdges, cycleGraph]; simp [hn]
    simp [he]
  · refine filterMap_fin_incEdges_le [v.val, if v.val = 0 then n - 1 else v.val - 1]
      (incEdges (cycleGraph n) v) (incEdges_nodup _ v) fun e he => ?_
    rw [incEdges_mem_iff] at he
    simp only [cycleGraph, cycleEndpoints, dite_eq_right hn] at he
    rcases he with h | h
    · have hv := congrArg Fin.val h; dsimp only at hv; simp [hv]
    · have hv := congrArg Fin.val h; dsimp only at hv
      have he_lt : e.val < n := by simpa [cycleGraph, hn] using e.isLt
      have hvn : v.val < n := v.isLt
      by_cases hv0 : v.val = 0
      · have he1 : e.val + 1 = n := by
          by_cases hlt : e.val + 1 < n
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · omega
        simp [hv0]; omega
      · have hlt : e.val + 1 < n := by
          by_contra hge
          have heq : e.val + 1 = n := by omega
          rw [heq, Nat.mod_self] at hv
          exact hv0 hv.symm
        rw [Nat.mod_eq_of_lt hlt] at hv
        simp [hv0]; omega

private theorem mul_add_eq_inj {k a b c d : Nat} (hb : b < k) (hd : d < k)
    (h : a * k + b = c * k + d) : a = c ∧ b = d := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le b) hb
  have h1 : (a * k + b) / k = a := by
    rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt hb, Nat.add_zero]
  have h2 : (c * k + d) / k = c := by
    rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt hd, Nat.add_zero]
  have ha : a = c := by rw [← h1, h, h2]
  exact ⟨ha, by subst ha; omega⟩

/-- `rectGridGraph rows cols` has maximum vertex degree at most `4`. -/
theorem rectGridGraph_maxDeg_four (rows cols : Nat) :
    TseitinHasMaxDeg (rectGridGraph rows cols) 4 := by
  intro v
  by_cases hrc : cols = 0
  · subst hrc; exact Fin.elim0 (Fin.cast (by simp [rectGridGraph]) v)
  · let r := v.val / cols
    let c := v.val % cols
    let cands : List Nat := [r * (cols - 1) + c, r * (cols - 1) + (c - 1),
      rows * (cols - 1) + r * cols + c, rows * (cols - 1) + (r - 1) * cols + c]
    refine filterMap_fin_incEdges_le cands (incEdges (rectGridGraph rows cols) v)
      (incEdges_nodup _ v) fun e he => ?_
    rw [incEdges_mem_iff] at he
    simp only [rectGridGraph, rectGridEndpoints] at he
    have hv_div : r * cols + c = v.val := by
      dsimp only [r, c]; rw [Nat.mul_comm]; exact Nat.div_add_mod v.val cols
    have hc_lt : c < cols := Nat.mod_lt v.val (Nat.pos_of_ne_zero hrc)
    by_cases hhor : e.val < rows * (cols - 1)
    · rw [dite_eq_left hhor] at he
      have hc0 : 0 < cols - 1 := by
        by_contra hc_zero
        have : cols - 1 = 0 := by omega
        rw [this, Nat.mul_zero] at hhor; omega
      let re := e.val / (cols - 1)
      let ce := e.val % (cols - 1)
      have hdiv : re * (cols - 1) + ce = e.val := by
        dsimp only [re, ce]; rw [Nat.mul_comm]; exact Nat.div_add_mod e.val (cols - 1)
      have hce_lt : ce + 1 < cols := by have := Nat.mod_lt e.val hc0; omega
      have hce_lt' : ce < cols := by omega
      rcases he with h1 | h2
      · have heq : re * cols + ce = r * cols + c := by
          simpa [rectGridVert, re, ce, hv_div] using congrArg Fin.val h1
        obtain ⟨hrr, hcr⟩ := mul_add_eq_inj hce_lt' hc_lt heq
        simp only [cands, List.mem_cons]; left
        rw [← hdiv, hrr, hcr]
      · have heq : re * cols + (ce + 1) = r * cols + c := by
          simpa [rectGridVert, re, ce, hv_div] using congrArg Fin.val h2
        obtain ⟨hrr, hcr⟩ := mul_add_eq_inj hce_lt hc_lt heq
        have hce' : ce = c - 1 := by rw [← hcr]; omega
        simp only [cands, List.mem_cons]; right; left
        rw [← hdiv, hrr, hce']
    · rw [dite_eq_right hhor] at he
      let off := e.val - rows * (cols - 1)
      let re := off / cols
      let ce := off % cols
      have hdiv : re * cols + ce = off := by
        dsimp only [re, ce]; rw [Nat.mul_comm]; exact Nat.div_add_mod off cols
      have hsub : rows * (cols - 1) + off = e.val := by dsimp only [off]; omega
      have hce_lt : ce < cols := Nat.mod_lt off (Nat.pos_of_ne_zero hrc)
      rcases he with h1 | h2
      · have heq : re * cols + ce = r * cols + c := by
          simpa [rectGridVert, re, ce, off, hv_div] using congrArg Fin.val h1
        obtain ⟨hrr, hcr⟩ := mul_add_eq_inj hce_lt hc_lt heq
        simp only [cands, List.mem_cons]; right; right; left
        rw [← hsub, ← hdiv, hrr, hcr, Nat.add_assoc]
      · have heq : (re + 1) * cols + ce = r * cols + c := by
          simpa [rectGridVert, re, ce, off, hv_div] using congrArg Fin.val h2
        obtain ⟨hrr, hcr⟩ := mul_add_eq_inj hce_lt hc_lt heq
        have hre' : re = r - 1 := Nat.eq_sub_of_add_eq hrr
        simp only [cands, List.mem_cons]; right; right; right; left
        rw [← hsub, ← hdiv, hre', hcr, Nat.add_assoc]

/-- **Acyclic / Forest Tseitin Polynomial Upper Bound**: every odd-charge
Tseitin formula on an acyclic graph `G` with max degree `≤ Δ` admits a linear-size
`DAGResProof` of width `≤ 3 * Δ` and size `≤ 5 * G.numV * 2 ^ (4 * Δ)`. -/
theorem forest_tseitin_dagRes_ub (G : TseitinGraph) (hacyc : IsAcyclicGraph G)
    (charge : Fin G.numV → Bool) (hcharge : totalCharge G charge = true)
    {Δ : Nat} (hdeg : TseitinHasMaxDeg G Δ) :
    ∃ π : DAGResProof (tseitinCNF G charge),
      narrowWidth π ≤ 3 * Δ ∧
      π.width ≤ 3 * Δ ∧
      π.size ≤ 5 * G.numV * 2 ^ (4 * Δ) := by
  have hcw := cw_le_deg_mul_bw hdeg (forest_bw_le_two hacyc)
  obtain ⟨π, hnw, hw, hsz⟩ := bounded_carvingWidth_tseitin_dagRes_ub G charge hcharge hdeg hcw
  have h1 : 3 * (Δ * max 1 2) / 2 = 3 * Δ := by
    rw [show max 1 2 = 2 from rfl, Nat.mul_comm Δ 2, ← Nat.mul_assoc,
      show 3 * 2 = 6 from rfl, show 6 * Δ = 2 * (3 * Δ) by omega, Nat.mul_div_right _ (by decide)]
  rw [h1] at hnw hw hsz
  exact ⟨π, hnw, Nat.le_trans hw (by omega), by
    simpa [show Δ + 3 * Δ = 4 * Δ by omega] using hsz⟩

/-- **Path-Graph Tseitin Linear-Size Upper Bound**: every odd-charge Tseitin
formula on `pathGraph n` admits a `DAGResProof` of width `≤ 6` and size
`≤ 1280 * n`. -/
theorem pathGraph_tseitin_dagRes_linear (n : Nat) (charge : Fin n → Bool)
    (hcharge : totalCharge (pathGraph n) charge = true) :
    ∃ π : DAGResProof (tseitinCNF (pathGraph n) charge),
      π.width ≤ 6 ∧ π.size ≤ 1280 * n := by
  obtain ⟨π, _, hw, hsz⟩ := forest_tseitin_dagRes_ub (pathGraph n) (pathGraph_acyclic n)
    charge hcharge (pathGraph_maxDeg_two n)
  have hnum : (pathGraph n).numV = n := rfl
  have hpow : 5 * n * 2 ^ (4 * 2) = 1280 * n := by omega
  rw [hnum, hpow] at hsz
  exact ⟨π, hw, hsz⟩

/-- **Cycle-Graph Tseitin Linear-Size Upper Bound**: every odd-charge Tseitin
formula on `cycleGraph n` admits a `DAGResProof` of width `≤ 9` and size
`≤ 10240 * n`. -/
theorem cycleGraph_tseitin_dagRes_linear (n : Nat) (charge : Fin n → Bool)
    (hcharge : totalCharge (cycleGraph n) charge = true) :
    ∃ π : DAGResProof (tseitinCNF (cycleGraph n) charge),
      π.width ≤ 9 ∧ π.size ≤ 10240 * n := by
  obtain ⟨π, _, hw, hsz⟩ := bounded_treewidth_tseitin_dagRes_ub (cycleGraph n)
    charge hcharge (cycleGraph_maxDeg_two n) (cycleGraph_tw_le_two n)
  have hnum : (cycleGraph n).numV = n := rfl
  have hpow : 5 * n * 2 ^ (2 + 3 * (2 * max 1 (2 + 1)) / 2) = 10240 * n := by
    rw [show 2 + 3 * (2 * max 1 (2 + 1)) / 2 = 11 by decide]; omega
  rw [hnum, hpow] at hsz
  exact ⟨π, by omega, hsz⟩

/-- **Grid-Strip Tseitin FPT Linear Upper Bound**: every odd-charge Tseitin
formula on the `k × n` grid strip `stripGraph k n` admits a `DAGResProof` of
width `≤ 6 * (k + 1)` and size `≤ 5 * (k * n) * 2 ^ (6 * k + 10)`. -/
theorem stripGraph_tseitin_dagRes_linear (k n : Nat)
    (charge : Fin (stripGraph k n).numV → Bool)
    (hcharge : totalCharge (stripGraph k n) charge = true) :
    ∃ π : DAGResProof (tseitinCNF (stripGraph k n) charge),
      π.width ≤ 6 * (k + 1) ∧
      π.size ≤ 5 * (k * n) * 2 ^ (6 * k + 10) := by
  obtain ⟨π, _, hw, hsz⟩ := bounded_treewidth_tseitin_dagRes_ub (stripGraph k n)
    charge hcharge (rectGridGraph_maxDeg_four k n) (stripGraph_tw_le k n)
  have hm : max 1 (k + 1) = k + 1 := Nat.max_eq_right (by omega)
  rw [hm] at hw hsz
  have hdiv : 3 * (4 * (k + 1)) / 2 = 6 * (k + 1) := by
    rw [show 3 * (4 * (k + 1)) = 2 * (6 * (k + 1)) by omega, Nat.mul_div_right _ (by decide)]
  rw [hdiv] at hw hsz
  exact ⟨π, Nat.le_trans hw (Nat.max_le.mpr ⟨Nat.le_refl _, by omega⟩), by
    simpa [stripGraph, rectGridGraph, show 4 + 6 * (k + 1) = 6 * k + 10 by omega] using hsz⟩

