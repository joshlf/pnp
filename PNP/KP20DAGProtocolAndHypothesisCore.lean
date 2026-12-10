/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MonotoneKWAndRazborovBarrier
import PNP.ThresholdAndNaturalProofsFrontier

/-!
# Multiparty Karchmer–Wigderson Games, Ordered DAGs, & Hypothesis Games (`KP '20` Core)

Formalizes the foundational models and structural characterizations of Alexander Kozachinskiy and
Vladimir V. Podolskii, *Multiparty Karchmer–Wigderson Games and Threshold Circuits*, *35th CCC*
(LIPIcs Vol. 169, pp. 24:1–24:22, 2020), `https://doi.org/10.4230/LIPIcs.CCC.2020.24`,
`https://doi.org/10.48550/arXiv.2002.07444`, ECCC `https://eccc.weizmann.ac.il/report/2020/017/`:

1. **Threshold Gates `THR^b_a` & Multiparty Classes `Q_k`, `R_k` (`Definition 1`):**
   - `thrGate b a`, `thrKp1_2 k` (`THR^{k+1}_2`), and `maj3` (`MAJ_3 = THR^3_2`), together with the
     `(k + 1)`-wire pigeonhole lemma (`thrKp1_2_pigeonhole_all_false`) and self-duality of `MAJ_3`.
   - `InQk k n f` and `InRk k n f` predicates, proving `InQk ⊆ InRk`, `selfDual → R_2`,
     `monotone ∧ selfDual → Q_2`, and `THR^{kn+1}_{n+1} ∈ Q_k`.
2. **Ordered `t`-ary DAGs (`OrderedDAG t`):**
   - Acyclic finite ordered `t`-ary DAGs with `fwdRank` topological rank witnesses, parallel-edge
     support via `List (Fin t)` label paths, exact length bounds `< numNodes` and `≤ depthBound`,
     and `IsHLow` reachability invariants.
3. **`{THR^{k+1}_2}` Circuits & Formulas (`ThrCircuit`, `ThrFormula`):**
   - Well-founded DAG circuits (`ThrCircuit k n`) and formulas (`ThrFormula k n`) unified across
     monotone variable leaves (`Q_k`) and literal leaves (`R_k`), with `ThrFormula.toThrCircuit`
     and `ThrCircuit.descent_to_terminal`.
4. **Multiparty Dag-Like NIH Protocols & Light Forms (`Definitions 2–3`):**
   - `DagProtocolLight`, `DagProtocol`, `i`-compatibility (`PathCompat`, `NodeCompat`), `Visits`,
     and both `ComputesGame` and `StronglyComputesGame`.
5. **Hypotheses Games & Inline `Props 4, 5, 10, 11`:**
   - Formalizes `HypStrategy k n` (`Q_k`/`R_k`-hypotheses games) and proves `Props 10(a)–11(a)`
     (`hypStrategy_lightForm_lowerBounds`), inline `Props 10(b)–11(b)` (`thrCircuit_to_hypStrategy`,
     via `H_j(p) = {z ∈ f⁻¹(0) | eval(C_{v_j}, z) = 0}`), and inline `Props 4 & 5` (`prop4_qk_iff`,
     `prop5_rk_iff`) with zero external black-box assumptions.
-/

set_option autoImplicit false

namespace PNP.KP20DAGProtocolAndHypothesisCore

open PNP.FiniteSearch
open PNP.MonotoneKWAndRazborovBarrier

/-! ## Section 1: Threshold Gates, `Q_k`/`R_k` Properties, & Pigeonhole Primitives -/

/-- Hamming weight (number of `true` coordinates) of a Boolean assignment `x : Assignment n`. -/
def hammingWeight {n : Nat} (x : Assignment n) : Nat :=
  (Finset.univ.filter (fun i : Fin n => x i = true)).card

/-- Hamming weight is at most the input length `n`. -/
theorem hammingWeight_le {n : Nat} (x : Assignment n) : hammingWeight x ≤ n := by
  simpa [hammingWeight, Fintype.card_fin] using
    Finset.card_le_univ (Finset.univ.filter (fun i : Fin n => x i = true))

/-- Hamming weight of the bitwise complement `fun i => !x i` equals `n - hammingWeight x`. -/
theorem hammingWeight_not {n : Nat} (x : Assignment n) :
    hammingWeight (fun i => !x i) = n - hammingWeight x := by
  have hpart : Finset.univ.filter (fun i : Fin n => (!x i) = true) =
      Finset.univ \ Finset.univ.filter (fun i : Fin n => x i = true) := by
    ext i
    cases x i <;> simp
  unfold hammingWeight
  rw [hpart, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
    Finset.card_univ, Fintype.card_fin]

/-- Exact threshold gate `THR^b_a`: returns `true` iff at least `a` coordinates are `true`. -/
def thrGate (b a : Nat) (x : Assignment b) : Bool :=
  decide (a ≤ hammingWeight x)

/-- Two-threshold gate `THR^{k+1}_2` on `k + 1` Boolean inputs. -/
def thrKp1_2 (k : Nat) (x : Assignment (k + 1)) : Bool :=
  thrGate (k + 1) 2 x

/-- Three-input majority gate `MAJ_3 = THR^3_2`. -/
def maj3 (x : Assignment 3) : Bool :=
  thrKp1_2 2 x

/-- `thrKp1_2 k x = false` holds iff at most one coordinate of `x` is `true`. -/
theorem thrKp1_2_eq_false_iff {k : Nat} (x : Assignment (k + 1)) :
    thrKp1_2 k x = false ↔ hammingWeight x ≤ 1 := by
  unfold thrKp1_2 thrGate
  rw [decide_eq_false_iff_not]
  omega

/-- If at least `k` of the `k + 1` inputs to `thrKp1_2` are `false`, the gate outputs `false`. -/
theorem thrKp1_2_eq_false_of_false_card {k : Nat} (x : Assignment (k + 1))
    (h : k ≤ (Finset.univ.filter (fun j : Fin (k + 1) => x j = false)).card) :
    thrKp1_2 k x = false := by
  rw [thrKp1_2_eq_false_iff]
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin (k + 1) => x j = true))
      (Finset.univ.filter (fun j : Fin (k + 1) => x j = false)) := by
    rw [Finset.disjoint_filter]
    intro j _ ht hf
    rw [ht] at hf
    cases hf
  have hsum := Finset.card_union_of_disjoint hdisj
  have hle : (Finset.univ.filter (fun j : Fin (k + 1) => x j = true) ∪
      Finset.univ.filter (fun j : Fin (k + 1) => x j = false)).card ≤ k + 1 := by
    calc (Finset.univ.filter (fun j : Fin (k + 1) => x j = true) ∪
          Finset.univ.filter (fun j : Fin (k + 1) => x j = false)).card
        ≤ (Finset.univ : Finset (Fin (k + 1))).card := Finset.card_le_univ _
      _ = k + 1 := Fintype.card_fin _
  unfold hammingWeight
  omega

/-- Conversely, if `thrKp1_2 k x = false`, at least `k` coordinates of `x` are `false`. -/
theorem false_card_ge_of_thrKp1_2_eq_false {k : Nat} (x : Assignment (k + 1))
    (hx : thrKp1_2 k x = false) :
    k ≤ (Finset.univ.filter (fun j : Fin (k + 1) => x j = false)).card := by
  have hw : hammingWeight x ≤ 1 := (thrKp1_2_eq_false_iff x).mp hx
  have hcomp : Finset.univ.filter (fun j : Fin (k + 1) => x j = false) =
      Finset.univ \ Finset.univ.filter (fun j : Fin (k + 1) => x j = true) := by
    ext j
    cases x j <;> simp
  rw [hcomp, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
    Finset.card_univ, Fintype.card_fin]
  unfold hammingWeight at hw
  omega

/-- **(k+1)-Wire Pigeonhole Lemma:** if each of `k` inputs makes `THR^{k+1}_2` evaluate to
`false`, then some wire `j : Fin (k + 1)` evaluates to `false` on all `k` inputs simultaneously. -/
theorem thrKp1_2_pigeonhole_all_false {k : Nat} (zs : Fin k → Assignment (k + 1))
    (hz : ∀ r : Fin k, thrKp1_2 k (zs r) = false) :
    ∃ j : Fin (k + 1), ∀ r : Fin k, zs r j = false := by
  let bad : Finset (Fin (k + 1)) :=
    Finset.univ.biUnion (fun r : Fin k => Finset.univ.filter (fun j => zs r j = true))
  have hbad_le : bad.card ≤ k := by
    calc bad.card
        ≤ ∑ r : Fin k, (Finset.univ.filter (fun j => zs r j = true)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _r : Fin k, 1 := Finset.sum_le_sum fun r _ =>
          (thrKp1_2_eq_false_iff (zs r)).mp (hz r)
      _ = k := by simp
  have hdiff : (Finset.univ \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro heq
    have hsub : (Finset.univ : Finset (Fin (k + 1))) ⊆ bad :=
      Finset.sdiff_eq_empty_iff_subset.mp heq
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨j, hj⟩ := hdiff
  refine ⟨j, fun r => ?_⟩
  have hnot : j ∉ bad := (Finset.mem_sdiff.mp hj).2
  cases hval : zs r j with
  | false => rfl
  | true =>
      exfalso
      apply hnot
      exact Finset.mem_biUnion.mpr
        ⟨r, Finset.mem_univ r, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hval⟩⟩

/-- Explicit Boolean expression for `maj3`: `(x₀ ∧ x₁) ∨ (x₀ ∧ x₂) ∨ (x₁ ∧ x₂)`. -/
theorem maj3_eq_and_or (x : Assignment 3) :
    maj3 x = ((x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)) := by
  have hfn : x = fun i : Fin 3 =>
      match i.val with
      | 0 => x 0
      | 1 => x 1
      | _ => x 2 := by
    funext i
    rcases i with ⟨i, hi⟩
    rcases i with _ | _ | _ | i
    · rfl
    · rfl
    · rfl
    · omega
  conv_lhs => rw [hfn]
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> decide

/-- `MAJ_3` is self-dual: negating all three inputs negates the output. -/
theorem maj3_self_dual (x : Assignment 3) :
    maj3 (fun i => !x i) = !maj3 x := by
  rw [maj3_eq_and_or, maj3_eq_and_or]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

/-- `THR^{2n+1}_{n+1}` (`MAJ_{2n+1}`) is self-dual on odd-length inputs. -/
theorem majOdd_self_dual (n : Nat) (x : Assignment (2 * n + 1)) :
    thrGate (2 * n + 1) (n + 1) (fun i => !x i) = !thrGate (2 * n + 1) (n + 1) x := by
  unfold thrGate
  rw [hammingWeight_not]
  have hw := hammingWeight_le x
  by_cases h : n + 1 ≤ hammingWeight x
  · have h1 : ¬ (n + 1 ≤ 2 * n + 1 - hammingWeight x) := by omega
    simp [h, h1]
  · have h1 : n + 1 ≤ 2 * n + 1 - hammingWeight x := by omega
    simp [h, h1]

/-- Monotonicity predicate for a Boolean function `f : Assignment n → Bool`. -/
def IsMonotoneBool {n : Nat} (f : Assignment n → Bool) : Prop :=
  ∀ x y : Assignment n, (∀ i : Fin n, x i = true → y i = true) → f x = true → f y = true

/-- Self-duality predicate for a Boolean function `f : Assignment n → Bool`. -/
def IsSelfDualBool {n : Nat} (f : Assignment n → Bool) : Prop :=
  ∀ x : Assignment n, f (fun i => !x i) = !f x

/-- `thrGate b a` is monotone for all `b, a`. -/
theorem thrGate_isMonotone (b a : Nat) : IsMonotoneBool (thrGate b a) := by
  intro x y hxy hx
  unfold thrGate at hx ⊢
  rw [decide_eq_true_eq] at hx ⊢
  have hsub : Finset.univ.filter (fun i : Fin b => x i = true) ⊆
      Finset.univ.filter (fun i : Fin b => y i = true) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hxy i hi
  exact Nat.le_trans hx (Finset.card_le_card hsub)

/-- **`Q_k` Property (`Definition 1`):** any `k` zero-inputs of `f` share a common `0`-coordinate. -/
def InQk (k n : Nat) (f : Assignment n → Bool) : Prop :=
  ∀ xs : Fin k → Assignment n, (∀ r : Fin k, f (xs r) = false) →
    ∃ i : Fin n, ∀ r : Fin k, xs r i = false

/-- **`R_k` Property (`Definition 1`):** any `k` zero-inputs of `f` share a coordinate where all
`k` inputs take the same bit `b`. -/
def InRk (k n : Nat) (f : Assignment n → Bool) : Prop :=
  ∀ xs : Fin k → Assignment n, (∀ r : Fin k, f (xs r) = false) →
    ∃ (i : Fin n) (b : Bool), ∀ r : Fin k, xs r i = b

/-- `Q_k ⊆ R_k` for every `k` and `n`. -/
theorem inQk_subset_inRk {k n : Nat} {f : Assignment n → Bool} (hf : InQk k n f) :
    InRk k n f := by
  intro xs hxs
  obtain ⟨i, hi⟩ := hf xs hxs
  exact ⟨i, false, hi⟩

/-- Every self-dual Boolean function belongs to `R_2`. -/
theorem selfDual_in_R2 {n : Nat} {f : Assignment n → Bool} (hsd : IsSelfDualBool f) :
    InRk 2 n f := by
  intro xs hxs
  have h0 : f (xs 0) = false := hxs 0
  have h1 : f (fun i => !(xs 1) i) = true := by
    rw [hsd (xs 1), hxs 1]
    rfl
  by_contra hnone
  push Not at hnone
  have heq : xs 0 = (fun i => !(xs 1) i) := by
    funext i
    obtain ⟨r, hr⟩ := hnone i (xs 0 i)
    have hr' : r = 1 := by
      rcases r with ⟨r, hr_lt⟩
      rcases r with _ | _ | r
      · exact False.elim (hr rfl)
      · rfl
      · omega
    subst hr'
    cases h0v : xs 0 i <;> cases h1v : xs 1 i <;> simp_all
  rw [heq, h1] at h0
  cases h0

/-- Every monotone self-dual Boolean function belongs to `Q_2`. -/
theorem monotone_selfDual_in_Q2 {n : Nat} {f : Assignment n → Bool}
    (hmono : IsMonotoneBool f) (hsd : IsSelfDualBool f) : InQk 2 n f := by
  intro xs hxs
  have h0 : f (xs 0) = false := hxs 0
  have h1 : f (fun i => !(xs 1) i) = true := by
    rw [hsd (xs 1), hxs 1]
    rfl
  by_contra hnone
  push Not at hnone
  have hle : ∀ i : Fin n, (!(xs 1) i) = true → xs 0 i = true := by
    intro i hi
    obtain ⟨r, hr⟩ := hnone i
    have h1f : xs 1 i = false := by cases h : xs 1 i <;> simp_all
    rcases r with ⟨r, hr_lt⟩
    rcases r with _ | _ | r
    · cases h0v : xs 0 i
      · exfalso; exact hr h0v
      · rfl
    · exfalso; exact hr h1f
    · omega
  have ht := hmono (fun i => !(xs 1) i) (xs 0) hle h1
  rw [ht] at h0
  cases h0

/-- `THR^{kn+1}_{n+1} ∈ Q_k` for every `k` and `n`. -/
theorem thr_kn1_n1_in_Qk (k n : Nat) :
    InQk k (k * n + 1) (thrGate (k * n + 1) (n + 1)) := by
  intro xs hxs
  let ones : Finset (Fin (k * n + 1)) :=
    Finset.univ.biUnion (fun r : Fin k => Finset.univ.filter (fun i => xs r i = true))
  have hones : ones.card ≤ k * n := by
    have each : ∀ r ∈ (Finset.univ : Finset (Fin k)),
        (Finset.univ.filter (fun i => xs r i = true)).card ≤ n := by
      intro r _
      have hr := hxs r
      unfold thrGate hammingWeight at hr
      rw [decide_eq_false_iff_not] at hr
      omega
    calc ones.card
        ≤ ∑ r : Fin k, (Finset.univ.filter (fun i => xs r i = true)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _r : Fin k, n := Finset.sum_le_sum each
      _ = k * n := by simp
  have hdiff : (Finset.univ \ ones).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro heq
    have hsub := Finset.sdiff_eq_empty_iff_subset.mp heq
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨i, hi⟩ := hdiff
  refine ⟨i, fun r => ?_⟩
  have hnot := (Finset.mem_sdiff.mp hi).2
  cases hval : xs r i with
  | false => rfl
  | true =>
      exfalso
      exact hnot (Finset.mem_biUnion.mpr
        ⟨r, Finset.mem_univ r, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hval⟩⟩)

/-- `MAJ_{2n+1} ∈ Q_2` as the `k = 2` special case of `THR^{kn+1}_{n+1} ∈ Q_k`. -/
theorem majOdd_in_Q2 (n : Nat) : InQk 2 (2 * n + 1) (thrGate (2 * n + 1) (n + 1)) :=
  thr_kn1_n1_in_Qk 2 n

/-! ## Section 2: Ordered `t`-ary DAGs & Path Invariants -/

/-- An ordered `t`-ary directed acyclic graph (`t`-ary DAG) with a distinguished starting node,
terminal predicate, outgoing edges indexed by `Fin t` (allowing parallel edges), and an explicit
acyclic topological rank `fwdRank` bounded by `depthBound`. -/
structure OrderedDAG (t : Nat) where
  -- Total number of vertices (`> 0`).
  numNodes : Nat
  -- Non-emptiness proof ensuring `start : Fin numNodes` exists.
  numNodes_pos : 0 < numNodes
  -- Root/starting vertex of the DAG.
  start : Fin numNodes
  -- Terminal vertex indicator (`true` iff out-degree is `0`).
  isTerminal : Fin numNodes → Bool
  -- Outgoing edges from non-terminals, labeled by `Fin t`.
  next : Fin numNodes → Fin t → Fin numNodes
  -- Global upper bound on `fwdRank` (hence on longest path length).
  depthBound : Nat
  -- Forward topological rank strictly increasing along every edge.
  fwdRank : Fin numNodes → Nat
  -- Starting node has rank `0`.
  fwdRank_start : fwdRank start = 0
  -- All ranks are bounded by `depthBound`.
  fwdRank_le : ∀ v, fwdRank v ≤ depthBound
  -- Every outgoing edge from a non-terminal strictly increases `fwdRank`.
  acyclic : ∀ v, isTerminal v = false → ∀ j : Fin t, fwdRank v + 1 ≤ fwdRank (next v j)

namespace OrderedDAG

/-- Predicate checking that a label sequence `js : List (Fin t)` is a valid path starting at `u`
(stopping before or at terminals). -/
def ValidPath {t : Nat} (G : OrderedDAG t) (u : Fin G.numNodes) : List (Fin t) → Prop
  | [] => True
  | j :: js => G.isTerminal u = false ∧ G.ValidPath (G.next u j) js

/-- Endpoint vertex reached by following edge labels `js` from `u`. -/
def endpoint {t : Nat} (G : OrderedDAG t) (u : Fin G.numNodes) : List (Fin t) → Fin G.numNodes
  | [] => u
  | j :: js => G.endpoint (G.next u j) js

/-- Concatenated path validity decomposes into validity of the prefix and validity from the prefix
endpoint. -/
theorem validPath_append {t : Nat} (G : OrderedDAG t) (u : Fin G.numNodes)
    (p q : List (Fin t)) :
    G.ValidPath u (p ++ q) ↔ G.ValidPath u p ∧ G.ValidPath (G.endpoint u p) q := by
  induction p generalizing u with
  | nil => simp [ValidPath, endpoint]
  | cons j js ih =>
      simp only [List.cons_append, ValidPath, endpoint, ih]
      exact and_assoc.symm

/-- Endpoint of a concatenated path equals the endpoint of the suffix from the prefix endpoint. -/
theorem endpoint_append {t : Nat} (G : OrderedDAG t) (u : Fin G.numNodes)
    (p q : List (Fin t)) :
    G.endpoint u (p ++ q) = G.endpoint (G.endpoint u p) q := by
  induction p generalizing u with
  | nil => rfl
  | cons j js ih => exact ih (G.next u j)

/-- Along any valid path `p` from `u`, `fwdRank` increases by at least `p.length`. -/
theorem fwdRank_add_length_le {t : Nat} (G : OrderedDAG t) :
    ∀ (u : Fin G.numNodes) (p : List (Fin t)),
      G.ValidPath u p → G.fwdRank u + p.length ≤ G.fwdRank (G.endpoint u p)
  | _, [], _ => Nat.le_refl _
  | u, j :: js, ⟨hterm, hrest⟩ => by
      have ih := G.fwdRank_add_length_le (G.next u j) js hrest
      have ha := G.acyclic u hterm j
      simp only [endpoint, List.length_cons]
      omega

/-- Every valid path from `G.start` has length at most `G.depthBound`. -/
theorem validPath_length_le_depthBound {t : Nat} (G : OrderedDAG t) (p : List (Fin t))
    (hp : G.ValidPath G.start p) : p.length ≤ G.depthBound := by
  have h1 := G.fwdRank_add_length_le G.start p hp
  have h2 := G.fwdRank_le (G.endpoint G.start p)
  rw [G.fwdRank_start] at h1
  omega

/-- Every valid path from `u` has length strictly less than `G.numNodes` (by strict monotonicity
of `fwdRank`, no vertex repeats). -/
theorem validPath_length_lt_numNodes {t : Nat} (G : OrderedDAG t) (u : Fin G.numNodes)
    (p : List (Fin t)) (hp : G.ValidPath u p) : p.length < G.numNodes := by
  let visited : List (Fin G.numNodes) :=
    (List.range (p.length + 1)).map (fun i => G.endpoint u (p.take i))
  have hlen : visited.length = p.length + 1 := by simp [visited]
  have hnd : visited.Nodup := by
    rw [List.nodup_iff_getElem?_ne_getElem?]
    intro i j hij hjb heq
    have hjb' : j < p.length + 1 := by simpa [hlen] using hjb
    have hi_le : i ≤ p.length := by omega
    have hj_le : j ≤ p.length := by omega
    have hi_vis : i < visited.length := by omega
    have hvi : visited[i]'hi_vis = G.endpoint u (p.take i) := by
      simp [visited]
    have hvj : visited[j]'hjb = G.endpoint u (p.take j) := by
      simp [visited]
    have heq' : G.endpoint u (p.take i) = G.endpoint u (p.take j) := by
      rw [List.getElem?_eq_getElem hi_vis, List.getElem?_eq_getElem hjb, Option.some.injEq] at heq
      rwa [hvi, hvj] at heq
    have hsplit : p.take j = p.take i ++ (p.drop i).take (j - i) := by
      have h1 : p.take i ++ (p.drop i).take (j - i) = p.take (i + (j - i)) := by
        rw [List.take_add]
      rw [h1, show i + (j - i) = j by omega]
    have hvpj : G.ValidPath u (p.take j) := by
      have hp' : G.ValidPath u (p.take j ++ p.drop j) := by rwa [List.take_append_drop]
      exact ((G.validPath_append u (p.take j) (p.drop j)).mp hp').1
    rw [hsplit] at hvpj
    have hvsub := ((G.validPath_append u (p.take i) ((p.drop i).take (j - i))).mp hvpj).2
    have hlen_sub : ((p.drop i).take (j - i)).length = j - i := by
      rw [List.length_take, List.length_drop]
      omega
    have hrank := G.fwdRank_add_length_le (G.endpoint u (p.take i)) ((p.drop i).take (j - i)) hvsub
    rw [← G.endpoint_append, ← hsplit, ← heq', hlen_sub] at hrank
    omega
  have hle : visited.length ≤ G.numNodes := by
    simpa [Fintype.card_fin] using hnd.length_le_card
  omega

/-- Reachability of a vertex `v` from `G.start`. -/
def IsReachable {t : Nat} (G : OrderedDAG t) (v : Fin G.numNodes) : Prop :=
  ∃ p : List (Fin t), G.ValidPath G.start p ∧ G.endpoint G.start p = v

/-- `h`-lowness predicate (`KP '20`): `v` is reachable from `start`, and is either terminal or
reachable via a path of length at least `h`. -/
def IsHLow {t : Nat} (G : OrderedDAG t) (h : Nat) (v : Fin G.numNodes) : Prop :=
  G.IsReachable v ∧
  (G.isTerminal v = true ∨
    ∃ p : List (Fin t), G.ValidPath G.start p ∧ G.endpoint G.start p = v ∧ h ≤ p.length)

/-- `G.start` is `0`-low. -/
theorem isHLow_zero {t : Nat} (G : OrderedDAG t) : G.IsHLow 0 G.start :=
  ⟨⟨[], trivial, rfl⟩, Or.inr ⟨[], trivial, rfl, Nat.zero_le 0⟩⟩

/-- Extending an `h`-low non-terminal node by any outgoing edge produces an `(h + 1)`-low node. -/
theorem isHLow_step {t : Nat} (G : OrderedDAG t) {h : Nat} {v : Fin G.numNodes}
    (hv : G.IsHLow h v) (hterm : G.isTerminal v = false) (j : Fin t) :
    G.IsHLow (h + 1) (G.next v j) := by
  obtain ⟨⟨p₀, hp₀v, hp₀e⟩, hlow⟩ := hv
  have hreach : G.IsReachable (G.next v j) := by
    refine ⟨p₀ ++ [j], (G.validPath_append G.start p₀ [j]).mpr ⟨hp₀v, ?_⟩, ?_⟩
    · rw [hp₀e]; exact ⟨hterm, trivial⟩
    · rw [G.endpoint_append, hp₀e]; rfl
  rcases hlow with ht | ⟨p, hpv, hpe, hlen⟩
  · rw [ht] at hterm; cases hterm
  · refine ⟨hreach, Or.inr ⟨p ++ [j], (G.validPath_append G.start p [j]).mpr ⟨hpv, ?_⟩, ?_, ?_⟩⟩
    · rw [hpe]; exact ⟨hterm, trivial⟩
    · rw [G.endpoint_append, hpe]; rfl
    · simp; omega

/-- When `t > 0`, every `h`-low vertex with `h ≥ min G.depthBound G.numNodes` must be terminal. -/
theorem isHLow_terminal_of_le {t : Nat} (ht : 0 < t) (G : OrderedDAG t) {h : Nat}
    (hh : min G.depthBound G.numNodes ≤ h) {v : Fin G.numNodes} (hv : G.IsHLow h v) :
    G.isTerminal v = true := by
  cases hterm : G.isTerminal v with
  | true => rfl
  | false =>
      exfalso
      rcases hv.2 with ht' | ⟨p, hpv, hpe, hlen⟩
      · rw [ht'] at hterm; cases hterm
      · have hlt_n := G.validPath_length_lt_numNodes G.start p hpv
        have hlt_d : p.length < G.depthBound := by
          have h1 := G.fwdRank_add_length_le G.start p hpv
          have hterm_end : G.isTerminal (G.endpoint G.start p) = false := by
            rw [hpe]; exact hterm
          have h2 := G.acyclic (G.endpoint G.start p) hterm_end ⟨0, ht⟩
          have h3 := G.fwdRank_le (G.next (G.endpoint G.start p) ⟨0, ht⟩)
          rw [G.fwdRank_start] at h1
          omega
        have hmin : min G.depthBound G.numNodes ≤ p.length := Nat.le_trans hh hlen
        rcases min_le_iff.mp hmin with hbad | hbad
        · omega
        · omega

end OrderedDAG

/-! ## Section 3: `{THR^{k+1}_2}` Circuits & Formulas (`ThrCircuit`, `ThrFormula`) -/

/-- Game mode distinguishing monotone `Q_k` (positive variable leaves only) from general `R_k`
(literal leaves allowing variable negations). -/
inductive GameMode where
  | qk
  | rk
  deriving DecidableEq, Repr

/-- Target bit-evaluation for a literal `(i, neg)` on assignment `z`: evaluates to `false` iff
`z i = neg` (`neg = false` gives variable `x_i`; `neg = true` gives negated variable `¬x_i`). -/
def litEval {n : Nat} (l : Fin n × Bool) (z : Assignment n) : Bool :=
  xor (z l.1) l.2

/-- `litEval l z = false` holds iff `z l.1 = l.2`. -/
@[simp] theorem litEval_eq_false_iff {n : Nat} (l : Fin n × Bool) (z : Assignment n) :
    litEval l z = false ↔ z l.1 = l.2 := by
  cases hz : z l.1 <;> cases hb : l.2 <;> simp [litEval, hz, hb]

/-- Circuit over `{THR^{k+1}_2}` gates and literal leaves `(i, neg)` (strictly variables when
`neg = false`). -/
structure ThrCircuit (k n : Nat) where
  -- Underlying ordered `(k + 1)`-ary DAG.
  dag : OrderedDAG (k + 1)
  -- Literal `(varIdx, isNegated)` attached to each terminal node.
  leafLit : Fin dag.numNodes → Fin n × Bool

namespace ThrCircuit

/-- A `ThrCircuit` is monotone (`Q_k`-admissible) iff every terminal carries a positive variable
(`isNegated = false`). -/
def IsMonotone {k n : Nat} (C : ThrCircuit k n) : Prop :=
  ∀ v : Fin C.dag.numNodes, C.dag.isTerminal v = true → (C.leafLit v).2 = false

/-- Mode validity: monotone for `.qk`, unrestricted literal leaves for `.rk`. -/
def ValidFor {k n : Nat} (C : ThrCircuit k n) : GameMode → Prop
  | .qk => C.IsMonotone
  | .rk => True

/-- Evaluate subcircuit rooted at `v` on assignment `z`, by well-founded rank descent. -/
def evalNode {k n : Nat} (C : ThrCircuit k n) (v : Fin C.dag.numNodes) (z : Assignment n) : Bool :=
  match ht : C.dag.isTerminal v with
  | true => litEval (C.leafLit v) z
  | false =>
      have _ := ht
      thrKp1_2 k (fun j => C.evalNode (C.dag.next v j) z)
termination_by C.dag.depthBound - C.dag.fwdRank v
decreasing_by
  have ha := C.dag.acyclic v ht j
  have hl := C.dag.fwdRank_le (C.dag.next v j)
  omega

/-- Unfolding `evalNode` at a terminal node. -/
theorem evalNode_terminal {k n : Nat} (C : ThrCircuit k n) {v : Fin C.dag.numNodes}
    (ht : C.dag.isTerminal v = true) (z : Assignment n) :
    C.evalNode v z = litEval (C.leafLit v) z := by
  conv_lhs => rw [evalNode]
  split <;> rename_i h'
  · rfl
  · rw [ht] at h'; cases h'

/-- Unfolding `evalNode` at a non-terminal gate node. -/
theorem evalNode_nonterminal {k n : Nat} (C : ThrCircuit k n) {v : Fin C.dag.numNodes}
    (ht : C.dag.isTerminal v = false) (z : Assignment n) :
    C.evalNode v z = thrKp1_2 k (fun j => C.evalNode (C.dag.next v j) z) := by
  conv_lhs => rw [evalNode]
  split <;> rename_i h'
  · rw [ht] at h'; cases h'
  · rfl

/-- Boolean output of circuit `C` on input `z`. -/
def eval {k n : Nat} (C : ThrCircuit k n) (z : Assignment n) : Bool :=
  C.evalNode C.dag.start z

/-- Circuit lower-bound relation `C ≤ f`: `f z = false → C.eval z = false`. -/
def LowerBounds {k n : Nat} (C : ThrCircuit k n) (f : Assignment n → Bool) : Prop :=
  ∀ z : Assignment n, f z = false → C.eval z = false

/-- Circuit depth upper bound (`C.dag.depthBound`). -/
def depth {k n : Nat} (C : ThrCircuit k n) : Nat :=
  C.dag.depthBound

/-- Circuit gate-and-leaf count (`C.dag.numNodes`). -/
def size {k n : Nat} (C : ThrCircuit k n) : Nat :=
  C.dag.numNodes

/-- **`Props 4 & 5` Backward Core / `Prop 14` Descent (`descent_to_terminal`):**
given any node `v` and `k` assignments `zs` all evaluating to `false` at `v`, descending by
`(k + 1)`-wire pigeonhole reaches a terminal `t` whose literal evaluates to `false` on all `zs r`. -/
theorem descent_to_terminal {k n : Nat} (C : ThrCircuit k n)
    (v : Fin C.dag.numNodes) (zs : Fin k → Assignment n)
    (hv : ∀ r : Fin k, C.evalNode v (zs r) = false) :
    ∃ t : Fin C.dag.numNodes, C.dag.isTerminal t = true ∧
      ∀ r : Fin k, zs r (C.leafLit t).1 = (C.leafLit t).2 := by
  cases ht : C.dag.isTerminal v with
  | true =>
      refine ⟨v, ht, fun r => ?_⟩
      have hr := hv r
      rw [C.evalNode_terminal ht] at hr
      exact (litEval_eq_false_iff (C.leafLit v) (zs r)).mp hr
  | false =>
      have hgate : ∀ r : Fin k, thrKp1_2 k (fun j => C.evalNode (C.dag.next v j) (zs r)) = false := by
        intro r
        have hr := hv r
        rwa [C.evalNode_nonterminal ht] at hr
      obtain ⟨j, hj⟩ := thrKp1_2_pigeonhole_all_false _ hgate
      have _hdec : C.dag.depthBound - C.dag.fwdRank (C.dag.next v j) <
          C.dag.depthBound - C.dag.fwdRank v := by
        have ha := C.dag.acyclic v ht j
        have hl := C.dag.fwdRank_le (C.dag.next v j)
        omega
      exact C.descent_to_terminal (C.dag.next v j) zs hj
termination_by C.dag.depthBound - C.dag.fwdRank v

end ThrCircuit

/-- Tree-like `{THR^{k+1}_2}` formula over `n` variables (literals allowed when `neg = true`). -/
inductive ThrFormula (k n : Nat) where
  | leaf (i : Fin n) (neg : Bool)
  | gate (children : Fin (k + 1) → ThrFormula k n)

namespace ThrFormula

/-- Monotonicity predicate for `ThrFormula k n` (no negated leaves). -/
def IsMonotone {k n : Nat} : ThrFormula k n → Prop
  | .leaf _ neg => neg = false
  | .gate cs => ∀ j : Fin (k + 1), (cs j).IsMonotone

/-- Mode validity for `ThrFormula k n`. -/
def ValidFor {k n : Nat} (φ : ThrFormula k n) : GameMode → Prop
  | .qk => φ.IsMonotone
  | .rk => True

/-- Evaluate a `ThrFormula k n` on assignment `z`. -/
def eval {k n : Nat} : ThrFormula k n → Assignment n → Bool
  | .leaf i neg, z => litEval (i, neg) z
  | .gate cs, z => thrKp1_2 k (fun j => (cs j).eval z)

/-- Depth of a `ThrFormula k n` (`0` on leaves). -/
def depth {k n : Nat} : ThrFormula k n → Nat
  | .leaf _ _ => 0
  | .gate cs => (Finset.univ.sup (fun j : Fin (k + 1) => (cs j).depth)) + 1

/-- Leaf count of a `ThrFormula k n`. -/
def leafSize {k n : Nat} : ThrFormula k n → Nat
  | .leaf _ _ => 1
  | .gate cs => ∑ j : Fin (k + 1), (cs j).leafSize

/-- Gate count (internal `THR^{k+1}_2` nodes) of a `ThrFormula k n`. -/
def gateSize {k n : Nat} : ThrFormula k n → Nat
  | .leaf _ _ => 0
  | .gate cs => (∑ j : Fin (k + 1), (cs j).gateSize) + 1

/-- Total node count (`leafSize + gateSize ≥ 1`) of a `ThrFormula k n`. -/
def nodeSize {k n : Nat} (φ : ThrFormula k n) : Nat :=
  φ.leafSize + φ.gateSize

/-- Every `ThrFormula` has at least one node. -/
theorem nodeSize_pos {k n : Nat} : ∀ φ : ThrFormula k n, 1 ≤ φ.nodeSize
  | .leaf _ _ => Nat.le_refl 1
  | .gate cs => by
      have h0 := nodeSize_pos (cs 0)
      dsimp only [nodeSize, leafSize, gateSize] at h0 ⊢
      omega

/-- Every child of `.gate cs` has strictly smaller `depth` than `.gate cs`. -/
theorem depth_child_lt {k n : Nat} (cs : Fin (k + 1) → ThrFormula k n) (j : Fin (k + 1)) :
    (cs j).depth < (ThrFormula.gate cs).depth := by
  have hle : (cs j).depth ≤ Finset.univ.sup (fun i : Fin (k + 1) => (cs i).depth) :=
    Finset.le_sup (f := fun i : Fin (k + 1) => (cs i).depth) (Finset.mem_univ j)
  dsimp only [depth]
  omega

/-- Every `MAJ_3` (`k = 2`) monotone formula is self-dual (`φ.eval (!z) = !(φ.eval z)`). -/
theorem isMonotone_maj3_self_dual {n : Nat} :
    ∀ φ : ThrFormula 2 n, φ.IsMonotone →
      ∀ z : Assignment n, φ.eval (fun i => !z i) = !(φ.eval z)
  | .leaf i neg, hmono, z => by
      have hn : neg = false := hmono
      subst hn
      simp [eval, litEval]
  | .gate cs, hmono, z => by
      have ih : ∀ j : Fin 3, (cs j).eval (fun i => !z i) = !((cs j).eval z) :=
        fun j => isMonotone_maj3_self_dual (cs j) (hmono j) z
      dsimp only [eval, thrKp1_2]
      have hfun : (fun j : Fin 3 => (cs j).eval (fun i => !z i)) =
          (fun j : Fin 3 => !((cs j).eval z)) := funext ih
      rw [hfun]
      exact maj3_self_dual (fun j => (cs j).eval z)

/-- Extract a canonical leaf literal from a `ThrFormula` (always well-defined without `0 < n`). -/
def defaultLit {k n : Nat} : ThrFormula k n → Fin n × Bool
  | .leaf i neg => (i, neg)
  | .gate cs => (cs 0).defaultLit

private structure FormulaDagNode (k n : Nat) where
  isTerm : Bool
  l : Fin n × Bool
  children : Fin (k + 1) → Nat
  rank : Nat

private structure ThrBuilder (k n rankBound : Nat) where
  nodes : List (FormulaDagNode k n)
  rank_le : ∀ v : Fin nodes.length, nodes[v.val].rank ≤ rankBound
  valid_children : ∀ v : Fin nodes.length, nodes[v.val].isTerm = false →
    ∀ j : Fin (k + 1), ∃ h : nodes[v.val].children j < nodes.length,
      nodes[v.val].rank + 1 ≤ (nodes[nodes[v.val].children j]'h).rank

private def ThrBuilder.empty (k n R : Nat) : ThrBuilder k n R where
  nodes := []
  rank_le := fun v => Fin.elim0 v
  valid_children := fun v => Fin.elim0 v

private def ThrBuilder.evalNode {k n R : Nat} (b : ThrBuilder k n R)
    (v : Fin b.nodes.length) (z : Assignment n) : Bool :=
  match ht : b.nodes[v.val].isTerm with
  | true => litEval b.nodes[v.val].l z
  | false =>
      have _ := ht
      thrKp1_2 k (fun j =>
        let hc := b.valid_children v ht j
        b.evalNode ⟨b.nodes[v.val].children j, hc.1⟩ z)
termination_by R - b.nodes[v.val].rank
decreasing_by
  have hc := b.valid_children v ht j
  have hl := b.rank_le ⟨b.nodes[v.val].children j, hc.1⟩
  dsimp only at hl
  have _ := hc.2
  omega

private theorem ThrBuilder.evalNode_term {k n R : Nat} (b : ThrBuilder k n R)
    {v : Fin b.nodes.length} (ht : b.nodes[v.val].isTerm = true) (z : Assignment n) :
    b.evalNode v z = litEval b.nodes[v.val].l z := by
  conv_lhs => rw [ThrBuilder.evalNode]
  split <;> rename_i h'
  · rfl
  · rw [ht] at h'; cases h'

private theorem ThrBuilder.evalNode_nonterm {k n R : Nat} (b : ThrBuilder k n R)
    {v : Fin b.nodes.length} (ht : b.nodes[v.val].isTerm = false) (z : Assignment n) :
    b.evalNode v z = thrKp1_2 k (fun j =>
      let hc := b.valid_children v ht j
      b.evalNode ⟨b.nodes[v.val].children j, hc.1⟩ z) := by
  conv_lhs => rw [ThrBuilder.evalNode]
  split <;> rename_i h'
  · rw [ht] at h'; cases h'
  · rfl

private def ThrBuilder.pushNode {k n R : Nat} (b : ThrBuilder k n R)
    (nd : FormulaDagNode k n) (hr : nd.rank ≤ R)
    (hc : nd.isTerm = false → ∀ j : Fin (k + 1),
      ∃ h : nd.children j < b.nodes.length, nd.rank + 1 ≤ (b.nodes[nd.children j]'h).rank) :
    { p : ThrBuilder k n R × Nat //
      p.2 = b.nodes.length ∧
      p.1.nodes = b.nodes ++ [nd] ∧
      (∀ (v : Fin b.nodes.length) (hv : v.val < p.1.nodes.length) (z : Assignment n),
        p.1.evalNode ⟨v.val, hv⟩ z = b.evalNode v z) } := by
  let nodes' := b.nodes ++ [nd]
  let b' : ThrBuilder k n R :=
    { nodes := nodes'
      rank_le := fun v => by
        by_cases hlt : v.val < b.nodes.length
        · have hget : nodes'[v.val]'v.isLt = b.nodes[v.val]'hlt :=
            List.getElem_append_left hlt
          rw [hget]
          exact b.rank_le ⟨v.val, hlt⟩
        · have heq : v.val = b.nodes.length := by
            have := v.isLt
            simp only [nodes', List.length_append, List.length_singleton] at this
            omega
          have hget : nodes'[v.val]'v.isLt = nd := by
            simp only [nodes', heq, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem_singleton]
          rw [hget]
          exact hr
      valid_children := fun v hnt j => by
        by_cases hlt : v.val < b.nodes.length
        · have hget : nodes'[v.val]'v.isLt = b.nodes[v.val]'hlt :=
            List.getElem_append_left hlt
          have hnt' : (b.nodes[v.val]'hlt).isTerm = false := by rwa [← hget]
          obtain ⟨hch, hrk⟩ := b.valid_children ⟨v.val, hlt⟩ hnt' j
          have hch_eq : nodes'[v.val].children j = b.nodes[v.val].children j := by
            rw [hget]
          have hch' : nodes'[v.val].children j < nodes'.length := by
            rw [hch_eq]
            have hb_lt : b.nodes.length < nodes'.length := by
              simp [nodes']
            exact Nat.lt_trans hch hb_lt
          refine ⟨hch', ?_⟩
          have hget_c : nodes'[nodes'[v.val].children j]'hch' =
              b.nodes[b.nodes[v.val].children j]'hch := by
            simp only [hch_eq, nodes']
            exact List.getElem_append_left hch
          rw [hget_c, hget]
          exact hrk
        · have heq : v.val = b.nodes.length := by
            have := v.isLt
            simp only [nodes', List.length_append, List.length_singleton] at this
            omega
          have hget : nodes'[v.val]'v.isLt = nd := by
            simp only [nodes', heq, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem_singleton]
          have hnt' : nd.isTerm = false := by rwa [← hget]
          obtain ⟨hch, hrk⟩ := hc hnt' j
          have hch_eq : nodes'[v.val].children j = nd.children j := by rw [hget]
          have hch' : nodes'[v.val].children j < nodes'.length := by
            rw [hch_eq]
            have hb_lt : b.nodes.length < nodes'.length := by
              simp [nodes']
            exact Nat.lt_trans hch hb_lt
          refine ⟨hch', ?_⟩
          have hget_c : nodes'[nodes'[v.val].children j]'hch' =
              b.nodes[nd.children j]'hch := by
            simp only [hch_eq, nodes']
            exact List.getElem_append_left hch
          rw [hget_c, hget]
          exact hrk }
  have hpres : ∀ (v : Fin b.nodes.length) (hv : v.val < b'.nodes.length) (z : Assignment n),
      b'.evalNode ⟨v.val, hv⟩ z = b.evalNode v z := by
    intro v
    induction hrem : R - b.nodes[v.val].rank using Nat.strongRecOn generalizing v with
    | ind m ih =>
        intro hv z
        have hget : b'.nodes[v.val]'hv = b.nodes[v.val] :=
          List.getElem_append_left v.isLt
        cases ht : b.nodes[v.val].isTerm with
        | true =>
            have ht' : b'.nodes[v.val].isTerm = true := by rw [hget]; exact ht
            rw [b'.evalNode_term ht', b.evalNode_term ht]
            simp [hget]
        | false =>
            have ht' : b'.nodes[v.val].isTerm = false := by rw [hget]; exact ht
            rw [b'.evalNode_nonterm ht', b.evalNode_nonterm ht]
            congr 1
            funext j
            have hc := b.valid_children v ht j
            have hc' := b'.valid_children ⟨v.val, hv⟩ ht' j
            have hidx_eq : b'.nodes[v.val].children j = b.nodes[v.val].children j := by
              rw [hget]
            have hsub_lt : R - (b.nodes[b.nodes[v.val].children j]'hc.1).rank < m := by
              have hl : (b.nodes[b.nodes[v.val].children j]'hc.1).rank ≤ R :=
                b.rank_le ⟨b.nodes[v.val].children j, hc.1⟩
              have h1 := hc.2
              omega
            have hc'1 : b.nodes[v.val].children j < b'.nodes.length := by
              rw [← hidx_eq]; exact hc'.1
            have ihc := ih _ hsub_lt ⟨b.nodes[v.val].children j, hc.1⟩ rfl hc'1 z
            have hev : b'.evalNode ⟨(b'.nodes[v.val]'hv).children j, hc'.1⟩ z =
                b'.evalNode ⟨b.nodes[v.val].children j, hc'1⟩ z :=
              congrArg (fun u => b'.evalNode u z) (Fin.ext hidx_eq)
            exact hev.trans ihc
  exact ⟨(b', b.nodes.length), rfl, rfl, hpres⟩

private structure EmitThrResult (k n R : Nat) (b : ThrBuilder k n R)
    (rank : Nat) (φ : ThrFormula k n) where
  builder : ThrBuilder k n R
  root : Nat
  extra : List (FormulaDagNode k n)
  nodes_eq : builder.nodes = b.nodes ++ extra
  extra_len : extra.length = φ.nodeSize
  root_lt : root < builder.nodes.length
  root_rank : (builder.nodes[root]'root_lt).rank = rank
  pres_eval : ∀ (v : Fin b.nodes.length) (hv : v.val < builder.nodes.length) (z : Assignment n),
    builder.evalNode ⟨v.val, hv⟩ z = b.evalNode v z
  eval_eq : ∀ z : Assignment n, builder.evalNode ⟨root, root_lt⟩ z = φ.eval z
  mono_pres : (∀ v : Fin b.nodes.length, b.nodes[v.val].isTerm = true → (b.nodes[v.val].l).2 = false) →
    φ.IsMonotone →
    ∀ v : Fin builder.nodes.length, builder.nodes[v.val].isTerm = true →
      (builder.nodes[v.val].l).2 = false

private def emitChildrenLoop {k n R : Nat} (rank : Nat) (cs : Fin (k + 1) → ThrFormula k n)
    (step : ∀ (j : Fin (k + 1)) (b : ThrBuilder k n R),
      rank + 1 + (cs j).depth ≤ R → EmitThrResult k n R b (rank + 1) (cs j))
    (m : Nat) (hm : m ≤ k + 1) (b : ThrBuilder k n R)
    (hdepth : ∀ j : Fin (k + 1), j.val < m → rank + 1 + (cs j).depth ≤ R) :
    { p : ThrBuilder k n R × (Fin (k + 1) → Nat) × List (FormulaDagNode k n) //
      p.1.nodes = b.nodes ++ p.2.2 ∧
      p.2.2.length = ∑ j : Fin (k + 1), (if j.val < m then (cs j).nodeSize else 0) ∧
      (∀ (v : Fin b.nodes.length) (hv : v.val < p.1.nodes.length) (z : Assignment n),
        p.1.evalNode ⟨v.val, hv⟩ z = b.evalNode v z) ∧
      (∀ j : Fin (k + 1), j.val < m → ∃ h : p.2.1 j < p.1.nodes.length,
        (p.1.nodes[p.2.1 j]'h).rank = rank + 1 ∧
        ∀ z : Assignment n, p.1.evalNode ⟨p.2.1 j, h⟩ z = (cs j).eval z) ∧
      ((∀ v : Fin b.nodes.length, b.nodes[v.val].isTerm = true → (b.nodes[v.val].l).2 = false) →
        (∀ j : Fin (k + 1), j.val < m → (cs j).IsMonotone) →
        ∀ v : Fin p.1.nodes.length, p.1.nodes[v.val].isTerm = true →
          (p.1.nodes[v.val].l).2 = false) } := by
  induction m with
  | zero =>
      refine ⟨(b, (fun _ => 0), []), ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · simp
      · intro v _ z; rfl
      · intro j hj; omega
      · intro hb _ v; exact hb v
  | succ m' ih =>
      have hm' : m' ≤ k + 1 := by omega
      have hdepth' : ∀ j : Fin (k + 1), j.val < m' → rank + 1 + (cs j).depth ≤ R :=
        fun j hj => hdepth j (by omega)
      obtain ⟨⟨b1, roots1, ex1⟩, hnodes1, hex1, hpres1, hch1, hmono1⟩ := ih hm' hdepth'
      let idx : Fin (k + 1) := ⟨m', by omega⟩
      let res := step idx b1 (hdepth idx (by simp [idx]))
      let b2 := res.builder
      let roots2 : Fin (k + 1) → Nat := fun j => if j = idx then res.root else roots1 j
      refine ⟨(b2, roots2, ex1 ++ res.extra), ?_, ?_, ?_, ?_, ?_⟩
      · rw [res.nodes_eq, hnodes1, List.append_assoc]
      · rw [List.length_append, hex1, res.extra_len]
        have hsplit : ∀ j : Fin (k + 1),
            (if j.val < m' + 1 then (cs j).nodeSize else 0) =
            (if j.val < m' then (cs j).nodeSize else 0) +
              (if j = idx then (cs idx).nodeSize else 0) := by
          intro j
          by_cases hj : j.val < m'
          · have hne : j ≠ idx := fun h => by subst h; simp [idx] at hj
            have hlt1 : j.val < m' + 1 := by omega
            simp [hj, hlt1, hne]
          · by_cases heq : j = idx
            · subst heq; simp [idx]
            · have hnlt : ¬ (j.val < m' + 1) := by
                intro hlt1
                apply heq
                ext
                dsimp only [idx]
                omega
              simp [hj, hnlt, heq]
        simp_rw [hsplit, Finset.sum_add_distrib]
        congr 1
        simp
      · intro v hv z
        have hv1 : v.val < b1.nodes.length := by
          rw [hnodes1, List.length_append]; omega
        rw [res.pres_eval ⟨v.val, hv1⟩ hv z, hpres1 v hv1 z]
      · intro j hj
        by_cases heq : j = idx
        · subst heq
          have hroot_lt : roots2 idx < b2.nodes.length := by
            simpa [roots2] using res.root_lt
          refine ⟨hroot_lt, ?_, fun z => ?_⟩
          · simp only [roots2, ↓reduceIte]; exact res.root_rank
          · simpa [roots2] using res.eval_eq z
        · have hj' : j.val < m' := by
            have : j.val ≠ m' := fun h => heq (Fin.ext h)
            omega
          obtain ⟨h1, hrk1, hev1⟩ := hch1 j hj'
          have h2 : roots2 j < b2.nodes.length := by
            simp only [roots2, heq, ↓reduceIte]
            exact Nat.lt_of_lt_of_le h1 (by
              dsimp only [b2]; rw [res.nodes_eq, List.length_append]; exact Nat.le_add_right _ _)
          have hget : b2.nodes[roots2 j]'h2 = b1.nodes[roots1 j]'h1 := by
            simp only [roots2, heq, ↓reduceIte]
            have hne := res.nodes_eq
            change res.builder.nodes[roots1 j]'_ = b1.nodes[roots1 j]'h1
            simp_rw [hne]
            exact List.getElem_append_left h1
          refine ⟨h2, by rw [hget]; exact hrk1, fun z => ?_⟩
          have hlt2 : roots1 j < res.builder.nodes.length := by
            simpa [roots2, heq] using h2
          have hp := res.pres_eval ⟨roots1 j, h1⟩ hlt2 z
          simpa [roots2, heq, hev1 z] using hp
      · intro hb hm_all v
        apply res.mono_pres
        · exact hmono1 hb (fun j hj => hm_all j (by omega))
        · exact hm_all idx (by simp [idx])

private def emitThrAux {k n R : Nat} (b : ThrBuilder k n R) (rank : Nat)
    (φ : ThrFormula k n) (hr : rank + φ.depth ≤ R) : EmitThrResult k n R b rank φ :=
  match hφ : φ with
  | .leaf i neg =>
      let nd : FormulaDagNode k n := ⟨true, (i, neg), fun _ => 0, rank⟩
      let pushed := b.pushNode nd (by subst hφ; dsimp only [ThrFormula.depth] at hr; omega)
        (fun h => by cases h)
      { builder := pushed.1.1
        root := pushed.1.2
        extra := [nd]
        nodes_eq := pushed.2.2.1
        extra_len := rfl
        root_lt := by rw [pushed.2.2.1, pushed.2.1, List.length_append, List.length_singleton]; omega
        root_rank := by
          simp only [pushed.2.1, pushed.2.2.1, List.getElem_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem_singleton]
          rfl
        pres_eval := pushed.2.2.2
        eval_eq := fun z => by
          have hlt : pushed.1.2 < pushed.1.1.nodes.length := by
            rw [pushed.2.2.1, pushed.2.1, List.length_append, List.length_singleton]; omega
          have hnd : pushed.1.1.nodes[pushed.1.2]'hlt = nd := by
            simp [pushed.2.1, pushed.2.2.1]
          have ht : (pushed.1.1.nodes[pushed.1.2]'hlt).isTerm = true := by rw [hnd]
          rw [pushed.1.1.evalNode_term ht]
          simp [hnd, nd, ThrFormula.eval]
        mono_pres := fun hb hm v hv => by
          rcases v with ⟨vi, hvi⟩
          by_cases hlt : vi < b.nodes.length
          · have hopt : (some (pushed.1.1.nodes[vi]'hvi) : Option (FormulaDagNode k n)) =
                some (b.nodes[vi]'hlt) := by
              rw [← List.getElem?_eq_getElem hvi, pushed.2.2.1, List.getElem?_append_left hlt,
                List.getElem?_eq_getElem hlt]
            have hget : pushed.1.1.nodes[vi]'hvi = b.nodes[vi]'hlt :=
              Option.some.inj hopt
            have hv' : (b.nodes[vi]'hlt).isTerm = true := by rwa [← hget]
            change (pushed.1.1.nodes[vi]'hvi).l.2 = false
            rw [hget]
            exact hb ⟨vi, hlt⟩ hv'
          · have hlen : vi < (b.nodes ++ [nd]).length := by
              simpa [pushed.2.2.1] using hvi
            rw [List.length_append, List.length_singleton] at hlen
            have heq : vi = b.nodes.length := by omega
            have hopt : (some (pushed.1.1.nodes[vi]'hvi) : Option (FormulaDagNode k n)) =
                some nd := by
              rw [← List.getElem?_eq_getElem hvi, pushed.2.2.1, heq,
                List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
              rfl
            have hget : pushed.1.1.nodes[vi]'hvi = nd := Option.some.inj hopt
            change (pushed.1.1.nodes[vi]'hvi).l.2 = false
            rw [hget]
            exact hm }
  | .gate cs =>
      let hdepth : ∀ j : Fin (k + 1), j.val < k + 1 → rank + 1 + (cs j).depth ≤ R := by
        intro j _
        have hlt := depth_child_lt cs j
        omega
      let loop := emitChildrenLoop rank cs (fun j b' h => emitThrAux b' (rank + 1) (cs j) h)
        (k + 1) (Nat.le_refl _) b hdepth
      let b1 := loop.1.1
      let roots := loop.1.2.1
      let ex1 := loop.1.2.2
      let nd : FormulaDagNode k n := ⟨false, (cs 0).defaultLit, roots, rank⟩
      let pushed := b1.pushNode nd (by dsimp only [nd, ThrFormula.depth] at hr ⊢; omega) (fun _ j => by
        obtain ⟨h, hrk, _⟩ := loop.2.2.2.2.1 j j.isLt
        exact ⟨h, by rw [hrk]⟩)
      { builder := pushed.1.1
        root := pushed.1.2
        extra := ex1 ++ [nd]
        nodes_eq := by rw [pushed.2.2.1, loop.2.1, List.append_assoc]
        extra_len := by
          rw [List.length_append, List.length_singleton, loop.2.2.1]
          have hsum : (∑ j : Fin (k + 1),
              if j.val < k + 1 then (cs j).nodeSize else 0) =
              ∑ j : Fin (k + 1), (cs j).nodeSize :=
            Finset.sum_congr rfl fun j _ => by simp [j.isLt]
          rw [hsum]
          simp only [nodeSize, leafSize, gateSize, Finset.sum_add_distrib]
          omega
        root_lt := by rw [pushed.2.2.1, pushed.2.1, List.length_append, List.length_singleton]; omega
        root_rank := by
          simp only [pushed.2.1, pushed.2.2.1, List.getElem_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem_singleton]
          rfl
        pres_eval := fun v hv z => by
          have hv1 : v.val < b1.nodes.length := Nat.lt_of_lt_of_le v.isLt (by
            dsimp only [b1]; rw [loop.2.1, List.length_append]; exact Nat.le_add_right _ _)
          rw [pushed.2.2.2 ⟨v.val, hv1⟩ hv z, loop.2.2.2.1 v hv1 z]
        eval_eq := fun z => by
          have hlt : pushed.1.2 < pushed.1.1.nodes.length := by
            rw [pushed.2.2.1, pushed.2.1, List.length_append, List.length_singleton]; omega
          have hnd : pushed.1.1.nodes[pushed.1.2]'hlt = nd := by
            simp [pushed.2.1, pushed.2.2.1]
          have hnt : (pushed.1.1.nodes[pushed.1.2]'hlt).isTerm = false := by rw [hnd]
          rw [pushed.1.1.evalNode_nonterm hnt]
          dsimp only [ThrFormula.eval]
          congr 1
          funext j
          obtain ⟨h1, _, hev1⟩ := loop.2.2.2.2.1 j j.isLt
          have hc' := pushed.1.1.valid_children ⟨pushed.1.2, hlt⟩ hnt j
          have hidx_eq : pushed.1.1.nodes[pushed.1.2].children j = roots j := by
            simp [hnd, nd]
          have hlt_c : roots j < pushed.1.1.nodes.length := by
            simpa [hidx_eq] using hc'.1
          have hp := pushed.2.2.2 ⟨roots j, h1⟩ hlt_c z
          exact (congrArg (fun u => pushed.1.1.evalNode u z) (Fin.ext hidx_eq)).trans
            (hp.trans (hev1 z))
        mono_pres := fun hb hm v hv => by
          rcases v with ⟨vi, hvi⟩
          by_cases hlt : vi < b1.nodes.length
          · have hopt : (some (pushed.1.1.nodes[vi]'hvi) : Option (FormulaDagNode k n)) =
                some (b1.nodes[vi]'hlt) := by
              rw [← List.getElem?_eq_getElem hvi, pushed.2.2.1, List.getElem?_append_left hlt,
                List.getElem?_eq_getElem hlt]
            have hget : pushed.1.1.nodes[vi]'hvi = b1.nodes[vi]'hlt :=
              Option.some.inj hopt
            have hv1 : (b1.nodes[vi]'hlt).isTerm = true := by rwa [← hget]
            change (pushed.1.1.nodes[vi]'hvi).l.2 = false
            rw [hget]
            exact loop.2.2.2.2.2 hb (fun j _ => hm j) ⟨vi, hlt⟩ hv1
          · have hlen : vi < (b1.nodes ++ [nd]).length := by
              simpa [pushed.2.2.1] using hvi
            rw [List.length_append, List.length_singleton] at hlen
            have heq : vi = b1.nodes.length := by omega
            have hopt : (some (pushed.1.1.nodes[vi]'hvi) : Option (FormulaDagNode k n)) =
                some nd := by
              rw [← List.getElem?_eq_getElem hvi, pushed.2.2.1, heq,
                List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
              rfl
            have hget : pushed.1.1.nodes[vi]'hvi = nd := Option.some.inj hopt
            change (pushed.1.1.nodes[vi]'hvi).isTerm = true at hv
            rw [hget] at hv
            cases hv }
termination_by φ.depth
decreasing_by
  exact depth_child_lt cs j

/-- Compile a `ThrFormula k n` into an equivalent `ThrCircuit k n` preserving semantics,
monotone-leaf property, exact depth (`φ.depth`), and node count (`φ.nodeSize`). -/
def toThrCircuit {k n : Nat} (φ : ThrFormula k n) : ThrCircuit k n :=
  let res := emitThrAux (ThrBuilder.empty k n φ.depth) 0 φ (by simp)
  let b := res.builder
  { dag :=
      { numNodes := b.nodes.length
        numNodes_pos := by
          have hlen : b.nodes.length = φ.nodeSize := by
            rw [res.nodes_eq, List.length_append, res.extra_len]
            simp [ThrBuilder.empty]
          rw [hlen]
          exact nodeSize_pos φ
        start := ⟨res.root, res.root_lt⟩
        isTerminal := fun v => b.nodes[v.val].isTerm
        next := fun v j =>
          if h : b.nodes[v.val].isTerm = false then
            ⟨b.nodes[v.val].children j, (b.valid_children v h j).1⟩
          else v
        depthBound := φ.depth
        fwdRank := fun v => b.nodes[v.val].rank
        fwdRank_start := res.root_rank
        fwdRank_le := fun v => b.rank_le v
        acyclic := fun v hv j => by
          have hc := b.valid_children v hv j
          simp only [hv, ↓reduceDIte]
          exact hc.2 }
    leafLit := fun v => b.nodes[v.val].l }

private theorem toThrCircuit_evalNode_eq {k n : Nat} (φ : ThrFormula k n) :
    let res := emitThrAux (ThrBuilder.empty k n φ.depth) 0 φ (by simp)
    ∀ (v : Fin (toThrCircuit φ).dag.numNodes) (z : Assignment n),
      (toThrCircuit φ).evalNode v z = res.builder.evalNode v z := by
  intro res v z
  let b := res.builder
  induction hrem : φ.depth - b.nodes[v.val].rank using Nat.strongRecOn generalizing v with
  | ind m ih =>
      cases ht : b.nodes[v.val].isTerm with
      | true =>
          rw [(toThrCircuit φ).evalNode_terminal ht, b.evalNode_term ht]
          rfl
      | false =>
          rw [(toThrCircuit φ).evalNode_nonterminal ht, b.evalNode_nonterm ht]
          congr 1
          funext j
          have hc := b.valid_children v ht j
          have hl : (b.nodes[b.nodes[v.val].children j]'hc.1).rank ≤ φ.depth :=
            b.rank_le ⟨b.nodes[v.val].children j, hc.1⟩
          have hsub_lt : φ.depth - (b.nodes[b.nodes[v.val].children j]'hc.1).rank < m := by
            have h1 := hc.2
            omega
          have hnext : (toThrCircuit φ).dag.next v j = ⟨b.nodes[v.val].children j, hc.1⟩ := by
            dsimp only [toThrCircuit]
            have ht' : (emitThrAux (ThrBuilder.empty k n φ.depth) 0 φ
                (by simp)).builder.nodes[v.val].isTerm = false := ht
            simp only [ht', ↓reduceDIte]
            rfl
          rw [hnext]
          exact ih _ hsub_lt ⟨b.nodes[v.val].children j, hc.1⟩ rfl

/-- `ThrFormula.toThrCircuit` preserves Boolean evaluation identically on all inputs. -/
theorem toThrCircuit_eval {k n : Nat} (φ : ThrFormula k n) (z : Assignment n) :
    (toThrCircuit φ).eval z = φ.eval z := by
  let res := emitThrAux (ThrBuilder.empty k n φ.depth) 0 φ (by simp)
  change (toThrCircuit φ).evalNode (toThrCircuit φ).dag.start z = φ.eval z
  rw [toThrCircuit_evalNode_eq φ (toThrCircuit φ).dag.start z]
  exact res.eval_eq z

/-- `ThrFormula.toThrCircuit` preserves depth (`depth = φ.depth`) and exact node size
(`size = φ.nodeSize`). -/
theorem toThrCircuit_depth_size {k n : Nat} (φ : ThrFormula k n) :
    (toThrCircuit φ).depth = φ.depth ∧ (toThrCircuit φ).size = φ.nodeSize := by
  let res := emitThrAux (ThrBuilder.empty k n φ.depth) 0 φ (by simp)
  refine ⟨rfl, ?_⟩
  change res.builder.nodes.length = φ.nodeSize
  rw [res.nodes_eq, List.length_append, res.extra_len]
  simp [ThrBuilder.empty]

/-- `ThrFormula.toThrCircuit` preserves monotonicity (and general `ValidFor mode`). -/
theorem toThrCircuit_validFor {k n : Nat} (φ : ThrFormula k n) (mode : GameMode)
    (hm : φ.ValidFor mode) : (toThrCircuit φ).ValidFor mode := by
  cases mode with
  | rk => trivial
  | qk =>
      let res := emitThrAux (ThrBuilder.empty k n φ.depth) 0 φ (by simp)
      intro v hv
      exact res.mono_pres (fun u => Fin.elim0 u) hm v hv

end ThrFormula

/-! ## Section 4: `k`-Party Dag-Like NIH Communication Protocols & Light Forms -/

/-- Light form of a `k`-party dag-like NIH communication protocol (`Definition 3`), retaining only
the underlying ordered binary DAG, vertex ownership partition, and terminal outputs. -/
structure DagProtocolLight (k : Nat) (Y : Type) where
  -- Underlying ordered `2`-ary DAG.
  dag : OrderedDAG 2
  -- Partition of nodes across the `k` parties (`0 .. k-1`).
  owner : Fin dag.numNodes → Fin k
  -- Output label at each terminal node.
  output : Fin dag.numNodes → Y

/-- `k`-party dag-like NIH communication protocol (`Definition 2`). -/
structure DagProtocol (k : Nat) (X Y : Type) where
  -- Underlying light form `(G, P₁..P_k, l)`.
  light : DagProtocolLight k Y
  -- Communication bit transmitted by the owning party at each node on its input.
  comm : Fin light.dag.numNodes → X → Fin 2

namespace DagProtocol

/-- Relabel terminal outputs of a protocol by `f : Y → Z`. -/
def mapOutput {k : Nat} {X Y Z : Type} (f : Y → Z) (π : DagProtocol k X Y) : DagProtocol k X Z where
  light :=
    { dag := π.light.dag
      owner := π.light.owner
      output := fun v => f (π.light.output v) }
  comm := π.comm

/-- `i`-compatibility of input `x` with path `p` starting at `u` (`KP '20` Section 2.1). -/
def PathCompat {k : Nat} {X Y : Type} (π : DagProtocol k X Y) (i : Fin k) (x : X)
    (u : Fin π.light.dag.numNodes) : List (Fin 2) → Prop
  | [] => True
  | j :: js =>
      π.light.dag.isTerminal u = false ∧
      (π.light.owner u = i → π.comm u x = j) ∧
      π.PathCompat i x (π.light.dag.next u j) js

/-- Concatenating paths preserves `PathCompat` iff both halves are compatible. -/
theorem pathCompat_append {k : Nat} {X Y : Type} (π : DagProtocol k X Y) (i : Fin k) (x : X)
    (u : Fin π.light.dag.numNodes) (p q : List (Fin 2)) :
    π.PathCompat i x u (p ++ q) ↔
      π.PathCompat i x u p ∧ π.PathCompat i x (π.light.dag.endpoint u p) q := by
  induction p generalizing u with
  | nil => simp [PathCompat, OrderedDAG.endpoint]
  | cons j js ih =>
      simp only [List.cons_append, PathCompat, OrderedDAG.endpoint, ih]
      tauto

/-- Every `i`-compatible path is a valid DAG path. -/
theorem pathCompat_validPath {k : Nat} {X Y : Type} (π : DagProtocol k X Y) (i : Fin k) (x : X)
    (u : Fin π.light.dag.numNodes) (p : List (Fin 2)) :
    π.PathCompat i x u p → π.light.dag.ValidPath u p := by
  induction p generalizing u with
  | nil => intro _; trivial
  | cons j js ih =>
      rintro ⟨ht, _, hr⟩
      exact ⟨ht, ih _ hr⟩

/-- `x` is `i`-compatible with node `v` iff some path from `start` to `v` is `i`-compatible with
`x`. -/
def NodeCompat {k : Nat} {X Y : Type} (π : DagProtocol k X Y) (i : Fin k) (x : X)
    (v : Fin π.light.dag.numNodes) : Prop :=
  ∃ p : List (Fin 2), π.PathCompat i x π.light.dag.start p ∧
    π.light.dag.endpoint π.light.dag.start p = v

/-- Input tuple `xs` visits node `v` iff some path from `start` to `v` is `i`-compatible with
`xs i` for every party `i`. -/
def Visits {k : Nat} {X Y : Type} (π : DagProtocol k X Y) (xs : Fin k → X)
    (v : Fin π.light.dag.numNodes) : Prop :=
  ∃ p : List (Fin 2), π.light.dag.ValidPath π.light.dag.start p ∧
    π.light.dag.endpoint π.light.dag.start p = v ∧
    ∀ i : Fin k, π.PathCompat i (xs i) π.light.dag.start p

/-- Visiting `v` implies `NodeCompat` for every party `i`. -/
theorem visits_implies_nodeCompat {k : Nat} {X Y : Type} (π : DagProtocol k X Y)
    {xs : Fin k → X} {v : Fin π.light.dag.numNodes} (hv : π.Visits xs v) (i : Fin k) :
    π.NodeCompat i (xs i) v := by
  obtain ⟨p, _, hend, hpc⟩ := hv
  exact ⟨p, hpc i, hend⟩

private def execFrom {k : Nat} {X Y : Type} (π : DagProtocol k X Y) (xs : Fin k → X)
    (u : Fin π.light.dag.numNodes) :
    { p : List (Fin 2) //
      π.light.dag.ValidPath u p ∧
      π.light.dag.isTerminal (π.light.dag.endpoint u p) = true ∧
      ∀ i : Fin k, π.PathCompat i (xs i) u p } :=
  if h : π.light.dag.isTerminal u = true then
    ⟨[], trivial, h, fun _ => trivial⟩
  else
    let hf : π.light.dag.isTerminal u = false := Bool.eq_false_iff.mpr h
    let j : Fin 2 := π.comm u (xs (π.light.owner u))
    let _hdec : π.light.dag.depthBound - π.light.dag.fwdRank (π.light.dag.next u j) <
        π.light.dag.depthBound - π.light.dag.fwdRank u := by
      have ha := π.light.dag.acyclic u hf j
      have hl := π.light.dag.fwdRank_le (π.light.dag.next u j)
      omega
    let rest := execFrom π xs (π.light.dag.next u j)
    ⟨j :: rest.1, ⟨hf, rest.2.1⟩, rest.2.2.1, fun i =>
      ⟨hf, fun ho => by subst ho; rfl, rest.2.2.2 i⟩⟩
termination_by π.light.dag.depthBound - π.light.dag.fwdRank u

/-- Every input tuple `xs` visits at least one terminal node of `π`. -/
theorem exists_terminal_visits {k : Nat} {X Y : Type} (π : DagProtocol k X Y) (xs : Fin k → X) :
    ∃ t : Fin π.light.dag.numNodes, π.light.dag.isTerminal t = true ∧ π.Visits xs t := by
  let ex := execFrom π xs π.light.dag.start
  exact ⟨π.light.dag.endpoint π.light.dag.start ex.1, ex.2.2.1,
    ex.1, ex.2.1, rfl, ex.2.2.2⟩

/-- Target validity for literal answer `lit` on input `x` under `mode`. -/
def LitAnswerOk (mode : GameMode) {n : Nat} (l : Fin n × Bool) (x : Assignment n) : Prop :=
  (match mode with | .qk => l.2 = false | .rk => True) ∧ x l.1 = l.2

/-- Weak computability of `Q_k`/`R_k`-communication game for `f` (`KP '20` Section 2.1):
every visiting input tuple from `f⁻¹(0)^k` reaches a terminal whose output literal is valid for
every party. -/
def ComputesGame (mode : GameMode) {k n : Nat}
    (π : DagProtocol k (Assignment n) (Fin n × Bool)) (f : Assignment n → Bool) : Prop :=
  (∀ t : Fin π.light.dag.numNodes, π.light.dag.isTerminal t = true →
    match mode with | .qk => (π.light.output t).2 = false | .rk => True) ∧
  (∀ xs : Fin k → Assignment n, (∀ r : Fin k, f (xs r) = false) →
    ∀ t : Fin π.light.dag.numNodes, π.light.dag.isTerminal t = true → π.Visits xs t →
      ∀ r : Fin k, LitAnswerOk mode (π.light.output t) (xs r))

/-- Specialized `Q_k` computability predicate on `Fin n`-valued protocols. -/
def ComputesQk {k n : Nat} (π : DagProtocol k (Assignment n) (Fin n))
    (f : Assignment n → Bool) : Prop :=
  ComputesGame .qk (π.mapOutput (fun i => (i, false))) f

/-- Specialized `R_k` computability predicate on `(Fin n × Bool)`-valued protocols. -/
def ComputesRk {k n : Nat} (π : DagProtocol k (Assignment n) (Fin n × Bool))
    (f : Assignment n → Bool) : Prop :=
  ComputesGame .rk π f

/-- Strong computability of `Q_k`/`R_k`-communication game for `f` (`KP '20` Section 6):
for every terminal `t`, every `x ∈ f⁻¹(0)`, and every party `i`, `i`-compatibility with `t`
implies `x` satisfies the terminal answer literal at `t`. -/
def StronglyComputesGame (mode : GameMode) {k n : Nat}
    (π : DagProtocol k (Assignment n) (Fin n × Bool)) (f : Assignment n → Bool) : Prop :=
  (∀ t : Fin π.light.dag.numNodes, π.light.dag.isTerminal t = true →
    match mode with | .qk => (π.light.output t).2 = false | .rk => True) ∧
  (∀ t : Fin π.light.dag.numNodes, π.light.dag.isTerminal t = true →
    ∀ x : Assignment n, f x = false → ∀ i : Fin k, π.NodeCompat i x t →
      LitAnswerOk mode (π.light.output t) x)

/-- Specialized `Q_k` strong computability predicate on `Fin n`-valued protocols. -/
def StronglyComputesQk {k n : Nat} (π : DagProtocol k (Assignment n) (Fin n))
    (f : Assignment n → Bool) : Prop :=
  StronglyComputesGame .qk (π.mapOutput (fun i => (i, false))) f

/-- Specialized `R_k` strong computability predicate on `(Fin n × Bool)`-valued protocols. -/
def StronglyComputesRk {k n : Nat} (π : DagProtocol k (Assignment n) (Fin n × Bool))
    (f : Assignment n → Bool) : Prop :=
  StronglyComputesGame .rk π f

/-- Strong computability implies standard (`Visits`) computability (`KP '20` Section 6). -/
theorem stronglyComputesGame_implies_computesGame {mode : GameMode} {k n : Nat}
    {π : DagProtocol k (Assignment n) (Fin n × Bool)} {f : Assignment n → Bool}
    (hs : StronglyComputesGame mode π f) : ComputesGame mode π f := by
  refine ⟨hs.1, fun xs hxs t ht hvis r => ?_⟩
  exact hs.2 t ht (xs r) (hxs r) r (π.visits_implies_nodeCompat hvis r)

end DagProtocol

/-! ## Section 5: `Q_k`/`R_k`-Hypotheses Games & Inline `Props 4, 5, 10, 11` -/

/-- Learner's strategy in a `Q_k`/`R_k`-hypotheses game (`Section 3`). -/
structure HypStrategy (k n : Nat) where
  -- Underlying ordered `(k + 1)`-ary DAG.
  dag : OrderedDAG (k + 1)
  -- Hypotheses `H_j(p)` as predicates on `Assignment n` indexed by path `p` and edge label `j`.
  hyp : List (Fin (k + 1)) → Fin (k + 1) → Assignment n → Prop
  -- Terminal output `(varIdx, bit)` attached to each terminal node.
  leafLit : Fin dag.numNodes → Fin n × Bool

namespace HypStrategy

/-- Light form of strategy `S`, viewed directly as a `ThrCircuit k n` (`Section 3`). -/
def lightForm {k n : Nat} (S : HypStrategy k n) : ThrCircuit k n where
  dag := S.dag
  leafLit := S.leafLit

/-- Compatibility of Nature's input `z ∈ f⁻¹(0)` with path `p` from `S.dag.start`. -/
def Compatible {k n : Nat} (S : HypStrategy k n) (f : Assignment n → Bool)
    (z : Assignment n) (p : List (Fin (k + 1))) : Prop :=
  f z = false ∧ ∀ i : Nat, (hi : i < p.length) → S.hyp (p.take i) (p[i]'hi) z

/-- Compatibility with the empty path reduces to `f z = false`. -/
theorem compatible_nil {k n : Nat} (S : HypStrategy k n) (f : Assignment n → Bool)
    (z : Assignment n) : S.Compatible f z [] ↔ f z = false := by
  simp [Compatible]

/-- Extending a compatible path `p` by one edge `j` holds iff `z ∈ H_j(p)`. -/
theorem compatible_append_singleton {k n : Nat} (S : HypStrategy k n) (f : Assignment n → Bool)
    (z : Assignment n) (p : List (Fin (k + 1))) (j : Fin (k + 1)) :
    S.Compatible f z (p ++ [j]) ↔ S.Compatible f z p ∧ S.hyp p j z := by
  let pj := p ++ [j]
  change S.Compatible f z pj ↔ S.Compatible f z p ∧ S.hyp p j z
  constructor
  · rintro ⟨hf, hall⟩
    refine ⟨⟨hf, fun i hi => ?_⟩, ?_⟩
    · have hi' : i < pj.length := by simp [pj]; omega
      have htake : pj.take i = p.take i := List.take_append_of_le_length (by omega)
      have hget : pj[i]'hi' = p[i]'hi := List.getElem_append_left hi
      simpa [htake, hget] using hall i hi'
    · have hlen : p.length < pj.length := by simp [pj]
      have htake : pj.take p.length = p := by simp [pj]
      have hget : pj[p.length]'hlen = j := by simp [pj]
      simpa [htake, hget] using hall p.length hlen
  · rintro ⟨⟨hf, hall⟩, hj⟩
    refine ⟨hf, fun i hi => ?_⟩
    have hi' := hi
    simp only [pj, List.length_append, List.length_singleton] at hi'
    by_cases hlt : i < p.length
    · have htake : pj.take i = p.take i := List.take_append_of_le_length (by omega)
      have hget : pj[i]'hi = p[i]'hlt := List.getElem_append_left hlt
      rw [htake, hget]
      exact hall i hlt
    · have heq : i = p.length := by omega
      subst heq
      have htake : pj.take p.length = p := by simp [pj]
      have hget : pj[p.length]'hi = j := by simp [pj]
      rw [htake, hget]
      exact hj

/-- Winning condition for Learner's strategy `S` in the `Q_k`/`R_k`-hypotheses game for `f`. -/
def IsWinning (mode : GameMode) {k n : Nat} (S : HypStrategy k n)
    (f : Assignment n → Bool) : Prop :=
  S.lightForm.ValidFor mode ∧
  ∀ (p : List (Fin (k + 1))) (z : Assignment n),
    S.dag.ValidPath S.dag.start p → S.Compatible f z p →
    let v := S.dag.endpoint S.dag.start p
    (S.dag.isTerminal v = false →
      ∃ F : Finset (Fin (k + 1)), k ≤ F.card ∧ ∀ j ∈ F, S.hyp p j z) ∧
    (S.dag.isTerminal v = true → DagProtocol.LitAnswerOk mode (S.leafLit v) z)

/-- **`Propositions 10(a) & 11(a)` (`hypStrategy_lightForm_lowerBounds`):**
for any winning strategy `S` in the `Q_k` (`R_k`)-hypotheses game for `f`, the light form of `S`
satisfies `C ≤ f` (and is monotone when `mode = .qk`). -/
theorem lightForm_lowerBounds {mode : GameMode} {k n : Nat} {S : HypStrategy k n}
    {f : Assignment n → Bool} (hwin : S.IsWinning mode f) :
    S.lightForm.ValidFor mode ∧ S.lightForm.LowerBounds f := by
  refine ⟨hwin.1, fun z hfz => ?_⟩
  suffices hgen : ∀ (m : Nat) (p : List (Fin (k + 1))),
      S.dag.ValidPath S.dag.start p →
      S.dag.depthBound - S.dag.fwdRank (S.dag.endpoint S.dag.start p) = m →
      S.Compatible f z p →
      S.lightForm.evalNode (S.dag.endpoint S.dag.start p) z = false by
    exact hgen _ [] trivial rfl ((S.compatible_nil f z).mpr hfz)
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro p hp hm hcomp
      let v := S.dag.endpoint S.dag.start p
      have hstep := hwin.2 p z hp hcomp
      cases ht : S.dag.isTerminal v with
      | true =>
          have hok := hstep.2 ht
          rw [S.lightForm.evalNode_terminal ht]
          exact (litEval_eq_false_iff (S.leafLit v) z).mpr hok.2
      | false =>
          obtain ⟨F, hcard, hF⟩ := hstep.1 ht
          rw [S.lightForm.evalNode_nonterminal ht]
          apply thrKp1_2_eq_false_of_false_card
          have hsub : F ⊆ Finset.univ.filter (fun j : Fin (k + 1) =>
                S.lightForm.evalNode (S.dag.next v j) z = false) := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hp' : S.dag.ValidPath S.dag.start (p ++ [j]) :=
              (S.dag.validPath_append S.dag.start p [j]).mpr ⟨hp, ht, trivial⟩
            have hcomp' : S.Compatible f z (p ++ [j]) :=
              (S.compatible_append_singleton f z p j).mpr ⟨hcomp, hF j hj⟩
            have hend : S.dag.endpoint S.dag.start (p ++ [j]) = S.dag.next v j := by
              rw [S.dag.endpoint_append]; rfl
            have hlt : S.dag.depthBound - S.dag.fwdRank (S.dag.next v j) < m := by
              have ha := S.dag.acyclic v ht j
              have hl := S.dag.fwdRank_le (S.dag.next v j)
              change S.dag.depthBound - S.dag.fwdRank v = m at hm
              omega
            have hev := ih _ hlt (p ++ [j]) hp' (by rw [hend]) hcomp'
            rwa [hend] at hev
          exact Nat.le_trans hcard (Finset.card_le_card hsub)

/-- **`Propositions 10(b) & 11(b)` (`thrCircuit_to_hypStrategy`, Inline `[KP20-E4]`):**
every `{THR^{k+1}_2}` circuit `C ≤ f` yields a winning strategy `S` with identical light form `C`,
defined via `H_j(p) := {z ∈ f⁻¹(0) | eval(C_{v_j}, z) = 0}`. -/
theorem of_thrCircuit {mode : GameMode} {k n : Nat} (C : ThrCircuit k n)
    {f : Assignment n → Bool} (hval : C.ValidFor mode) (hC : C.LowerBounds f) :
    ∃ S : HypStrategy k n, S.lightForm = C ∧ S.IsWinning mode f := by
  let S : HypStrategy k n :=
    { dag := C.dag
      hyp := fun p j z =>
        C.evalNode (C.dag.next (C.dag.endpoint C.dag.start p) j) z = false
      leafLit := C.leafLit }
  refine ⟨S, rfl, hval, fun p z _ hcomp => ?_⟩
  have hev_v : C.evalNode (C.dag.endpoint C.dag.start p) z = false := by
    induction p using List.reverseRecOn with
    | nil => exact hC z hcomp.1
    | append_singleton q j _ =>
        have hq := ((S.compatible_append_singleton f z q j).mp hcomp).2
        simpa [S, C.dag.endpoint_append, OrderedDAG.endpoint] using hq
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · rw [C.evalNode_nonterminal ht] at hev_v
    refine ⟨Finset.univ.filter (fun j : Fin (k + 1) =>
      C.evalNode (C.dag.next (C.dag.endpoint C.dag.start p) j) z = false),
      false_card_ge_of_thrKp1_2_eq_false _ hev_v, fun j hj => ?_⟩
    exact (Finset.mem_filter.mp hj).2
  · rw [C.evalNode_terminal ht] at hev_v
    refine ⟨?_, (litEval_eq_false_iff (C.leafLit _) z).mp hev_v⟩
    cases mode with
    | qk => exact hval _ ht
    | rk => trivial

end HypStrategy

/-! ### Inline Proofs of `Propositions 4 & 5` (`[KP20-E4]` Zero External Black-Box) -/

section CharProof
open scoped Classical

private noncomputable def buildCharFormula (mode : GameMode) {k n : Nat} (hk : 1 ≤ k)
    (hn : 0 < n) (f : Assignment n → Bool)
    (hf : match mode with | .qk => InQk k n f | .rk => InRk k n f)
    (Z : Finset (Assignment n)) (hZ : ∀ z ∈ Z, f z = false) :
    { φ : ThrFormula k n // φ.ValidFor mode ∧ ∀ z ∈ Z, φ.eval z = false } :=
  if hle : Z.card ≤ k then
    if hne : Z.Nonempty then
      let z₀ := hne.choose
      let zs : Fin k → Assignment n := fun r => Z.toList.getD r.val z₀
      have hzs : ∀ r : Fin k, f (zs r) = false := by
        intro r
        dsimp only [zs]
        by_cases hr : r.val < Z.toList.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
          exact hZ _ (Finset.mem_toList.mp (List.getElem_mem hr))
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hr),
            Option.getD_none]
          exact hZ z₀ hne.choose_spec
      have hres : ∃ (i : Fin n) (b : Bool),
          (match mode with | .qk => b = false | .rk => True) ∧
          ∀ r : Fin k, zs r i = b := by
        cases mode with
        | qk =>
            obtain ⟨i, hi⟩ := hf zs hzs
            exact ⟨i, false, rfl, hi⟩
        | rk =>
            obtain ⟨i, b, hi⟩ := hf zs hzs
            exact ⟨i, b, trivial, hi⟩
      let i := hres.choose
      let b := hres.choose_spec.choose
      have hb_ok := hres.choose_spec.choose_spec
      ⟨.leaf i b, by cases mode with | qk => exact hb_ok.1 | rk => trivial, fun z hz => by
        have hmem : z ∈ Z.toList := Finset.mem_toList.mpr hz
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem
        have hidx_k : idx < k := by
          have := Z.length_toList
          omega
        have hzs_eq : zs ⟨idx, hidx_k⟩ = z := by
          dsimp only [zs]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some]
          exact hidx_eq
        have hzi := hb_ok.2 ⟨idx, hidx_k⟩
        rw [hzs_eq] at hzi
        dsimp only [ThrFormula.eval]
        exact (litEval_eq_false_iff (i, b) z).mpr hzi⟩
    else
      ⟨.leaf ⟨0, hn⟩ false, by cases mode <;> simp [ThrFormula.ValidFor, ThrFormula.IsMonotone],
        fun z hz => False.elim (hne ⟨z, hz⟩)⟩
  else
    have hbig : k + 1 ≤ Z.toList.length := by
      rw [Z.length_toList]
      omega
    let pivot : Fin (k + 1) → Assignment n := fun j => Z.toList[j.val]'(by omega)
    have hpivot_mem : ∀ j : Fin (k + 1), pivot j ∈ Z := fun j =>
      Finset.mem_toList.mp (List.getElem_mem (by omega))
    have hpivot_inj : Function.Injective pivot := by
      intro j₁ j₂ heq
      have hnd := Z.nodup_toList
      have heq' := (List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨j₁.val, by omega⟩) (a₂ := ⟨j₂.val, by omega⟩) heq
      exact Fin.ext (by simpa using congrArg Fin.val heq')
    let sub : (j : Fin (k + 1)) → { φ : ThrFormula k n //
        φ.ValidFor mode ∧ ∀ z ∈ Z.erase (pivot j), φ.eval z = false } := fun j =>
      have _hdec : (Z.erase (pivot j)).card < Z.card :=
        Finset.card_erase_lt_of_mem (hpivot_mem j)
      buildCharFormula mode hk hn f hf (Z.erase (pivot j))
        (fun z hz => hZ z (Finset.mem_of_mem_erase hz))
    ⟨.gate (fun j => (sub j).1),
      by cases mode with | qk => exact fun j => (sub j).2.1 | rk => trivial,
      fun z hz => by
        dsimp only [ThrFormula.eval]
        apply thrKp1_2_eq_false_of_false_card
        let avoid : Finset (Fin (k + 1)) :=
          Finset.univ.filter (fun j : Fin (k + 1) => z ≠ pivot j)
        have havoid_sub : avoid ⊆
            Finset.univ.filter (fun j : Fin (k + 1) => (sub j).1.eval z = false) := by
          intro j hj
          simp only [avoid, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact (sub j).2.2 z (Finset.mem_erase.mpr ⟨hj, hz⟩)
        have hcomp : Finset.univ \ avoid ⊆
            Finset.univ.filter (fun j : Fin (k + 1) => pivot j = z) := by
          intro j hj
          simp only [Finset.mem_sdiff, Finset.mem_univ, avoid, Finset.mem_filter, true_and,
            not_not] at hj ⊢
          exact hj.symm
        have hhit : (Finset.univ.filter (fun j : Fin (k + 1) => pivot j = z)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro j₁ hj₁ j₂ hj₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          exact hpivot_inj (hj₁.trans hj₂.symm)
        have hsdiff : (Finset.univ \ avoid).card = k + 1 - avoid.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        have hle_avoid : k ≤ avoid.card := by
          have h1 := Finset.card_le_card hcomp
          omega
        exact Nat.le_trans hle_avoid (Finset.card_le_card havoid_sub)⟩
termination_by Z.card

end CharProof

/-- **`Proposition 4` (`prop4_qk_iff`, Inline `[KP20-E4]`):**
for `1 ≤ k` and `0 < n`, a Boolean function `f` belongs to `Q_k` iff there exists a monotone
`{THR^{k+1}_2}` circuit `C ≤ f`. -/
theorem prop4_qk_iff {k n : Nat} (hk : 1 ≤ k) (hn : 0 < n) (f : Assignment n → Bool) :
    InQk k n f ↔ ∃ C : ThrCircuit k n, C.IsMonotone ∧ C.LowerBounds f := by
  classical
  constructor
  · intro hf
    let Z : Finset (Assignment n) := Finset.univ.filter (fun z => f z = false)
    let res := buildCharFormula .qk hk hn f hf Z (fun z hz => (Finset.mem_filter.mp hz).2)
    refine ⟨res.1.toThrCircuit, res.1.toThrCircuit_validFor .qk res.2.1, fun z hfz => ?_⟩
    rw [res.1.toThrCircuit_eval z]
    exact res.2.2 z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hfz⟩)
  · rintro ⟨C, hmono, hC⟩ xs hxs
    obtain ⟨t, ht, hlit⟩ := C.descent_to_terminal C.dag.start xs (fun r => hC (xs r) (hxs r))
    have hb : (C.leafLit t).2 = false := hmono t ht
    refine ⟨(C.leafLit t).1, fun r => ?_⟩
    rw [← hb]
    exact hlit r

/-- **`Proposition 5` (`prop5_rk_iff`, Inline `[KP20-E4]`):**
for `1 ≤ k` and `0 < n`, a Boolean function `f` belongs to `R_k` iff there exists a
`{THR^{k+1}_2}` circuit with literal leaves `C ≤ f`. -/
theorem prop5_rk_iff {k n : Nat} (hk : 1 ≤ k) (hn : 0 < n) (f : Assignment n → Bool) :
    InRk k n f ↔ ∃ C : ThrCircuit k n, C.LowerBounds f := by
  classical
  constructor
  · intro hf
    let Z : Finset (Assignment n) := Finset.univ.filter (fun z => f z = false)
    let res := buildCharFormula .rk hk hn f hf Z (fun z hz => (Finset.mem_filter.mp hz).2)
    refine ⟨res.1.toThrCircuit, fun z hfz => ?_⟩
    rw [res.1.toThrCircuit_eval z]
    exact res.2.2 z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hfz⟩)
  · rintro ⟨C, hC⟩ xs hxs
    obtain ⟨t, ht, hlit⟩ := C.descent_to_terminal C.dag.start xs (fun r => hC (xs r) (hxs r))
    exact ⟨(C.leafLit t).1, (C.leafLit t).2, hlit⟩

end PNP.KP20DAGProtocolAndHypothesisCore
