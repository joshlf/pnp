/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BGO89NondetBoundedQueryModelCore

/-!
# Beigel–Gasarch–Owings (1989) Nondeterministic Query Nonspeedup and Cardinality Hierarchy

This module proves the combinatorial query-saving obstructions, nonspeedup theorems, and unified
relativized bounded-query hierarchy separations from Richard Beigel, William I. Gasarch, and
James C. Owings (1989), *"Nondeterministic bounded query reducibilities"*, *Annals of Pure and
Applied Logic* **41**(2):107–118 (`doi:10.1016/0168-0072(89)90010-9`).

## Main Components

1. **Single-Query `OR_m` / `NOR_m` Classification and Pigeonhole Unqueried-String Adversary
   (`Section 1`):**
   Proves `orListLang A ∈ NP^{A[1]}` (`orListLang_in_npQuery_one`) and
   `norListLang A ∈ co-NP^{A[1]}` (`norListLang_in_coNPQuery_one`), defines single-point oracle
   updates (`updateOracle`, `flipOracle`, `setAllOn`), proves the finite pigeonhole unqueried-index
   lemma (`bgo89_pigeonhole_unqueried_index`), and shows that flipping an unqueried coordinate
   changes `censusCount` by `±1` and flips `Odd_m^A` while preserving every accepting path of a
   `k`-query machine (`k < m`).
2. **Query-Tree Leaf Bounds, Verbose Cardinality Obstruction, and Nonspeedup (`Section 2`):**
   Defines deterministic query-tree reachability, nondeterministic verbose characteristic-tuple
   and cardinality computers (`CardinalityTuple`, `VerboseTupleCover`, `VerboseCensusCover`),
   proves the deterministic `2^k` leaf bound and nondeterministic subcube-cover theorem
   (`bgo89_tree_leaf_bound_nondet`), proves the exact `2^(m - k)` / `m - k + 1` verbosity lower
   bounds (`bgo89_nondet_verbose_vs_query_bound`), and derives Flagship Theorem 2
   (`bgo89_nonspeedup_nondet_queries`): no `k`-query nondeterministic machine can compute
   `χ_{k+1}^A`, `C_{k+1}^A`, `Odd_{k+1}^A`, or `AND_{k+1}^A` uniformly across oracles.
3. **Unified Diagonalized Oracle `diagOracle` and Infinite Hierarchy Separations (`Section 3`):**
   Constructs a single stage-by-stage diagonalized oracle `diagOracle` via injective encoding of
   `ClockedProg` / `NPOracleMach` and length-separated probe blocks `probeWord`, proving
   Flagship Theorem 2's oracle separation (`bgo89_oracle_separates_np_k_from_np_k_plus_1`:
   `∀ k, NP^{A[k]} ⊊ NP^{A[k+1]}` witnessed by both `Odd_{k+1}^A` and `AND_{k+1}^A`) and Flagship
   Theorem 3 (`bgo89_det_vs_nondet_query_hierarchy`: simultaneous infinite strict `NP^{A[k]}` and
   `P^{A[k]}` hierarchies, `co-NP^{A[1]} ⊈ NP^{A[k]}` for all `k`, and `P^{A[k]} ⊊ NP^{A[k]}` and
   `NP^{A[k]} ≠ co-NP^{A[k]}` for all `k ≥ 1`).
-/

set_option autoImplicit false

namespace PNP.BGO89

open PNP.HeytingRefutationLattice (Word WordExpr encodeExpr decodeExpr decodeExpr_encodeExpr
  pairWord fstWord sndWord pairWord_length fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge

/-! ## Section 1: Single-Query `OR`/`NOR` Membership and Pigeonhole Unqueried-String Adversary -/

/-- Extracting the `i`-th component of `encodeTuple (List.ofFn ws)` recovers `ws i` directly. -/
theorem tupleProj_encodeTuple_ofFn {m : Nat} (ws : Fin m → Word) (i : Fin m) :
    tupleProj i.val (encodeTuple (List.ofFn ws)) = ws i := by
  rw [tupleProj_encodeTuple, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp

/-- Unbounded-arity negative disjunction language `NOR_m^A(x_1, ..., x_m) := ∀ i, x_i ∉ A`. -/
def norListLang (A : Oracle) (z : Word) : Bool :=
  !orListLang A z

/-- `orListLang A` belongs to `NP^{A[1]}` for every oracle `A`: nondeterministically guess a word
`w` occurring in `decodeList z.length z` and issue a single query `A w`. -/
theorem orListLang_in_npQuery_one (A : Oracle) :
    InNPQuery A 1 (orListLang A) := by
  obtain ⟨pInit, hpInit⟩ := ClockedProg.ofCorePolyTimeFn (core_const [])
  obtain ⟨pQ, hpQ⟩ := ClockedProg.ofCorePolyTimeFn (core_snd_of core_fst)
  obtain ⟨pStep, hpStep⟩ := ClockedProg.ofCorePolyTimeFn core_snd
  have hMem : InP (fun u =>
      decide (sndWord (fstWord u) ∈ decodeList (fstWord (fstWord u)).length (fstWord (fstWord u)))) :=
    inP_mem_decodeList (core_fst_of core_fst) (core_snd_of core_fst)
  have hAns : InP (fun u => (sndWord u).headD false) := inP_headD_false core_snd
  obtain ⟨pOut, hpOut⟩ := ClockedProg.ofCorePolyTimeFn (inP_and hMem hAns)
  let M : NPOracleMach := ⟨⟨pInit, pQ, pStep, pOut⟩, 1, 1⟩
  refine ⟨M, fun z => ?_⟩
  have hrun : ∀ w : Word, M.mach.run A 1 (pairWord z w) =
      (decide (w ∈ decodeList z.length z) && A w) := by
    intro w
    simp [M, DetOracleMach.run, DetOracleMach.runState, hpInit, hpQ, hpStep, hpOut,
      fstWord_pairWord, sndWord_pairWord]
  constructor
  · intro hor
    simp only [orListLang, decide_eq_true_eq] at hor
    rcases hor with ⟨w, hwMem, hwA⟩
    refine ⟨w, ?_, ?_⟩
    · have hlen := mem_decodeList_length_le z.length z w hwMem
      simp only [M, NPOracleMach.witBound, Nat.one_mul, Nat.pow_one]
      omega
    · rw [hrun w]
      simp [hwMem, hwA]
  · rintro ⟨w, _, hacc⟩
    rw [hrun w] at hacc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
    simp only [orListLang, decide_eq_true_eq]
    exact ⟨w, hacc.1, hacc.2⟩

/-- `norListLang A` belongs to `co-NP^{A[1]}` for every oracle `A`. -/
theorem norListLang_in_coNPQuery_one (A : Oracle) :
    InCoNPQuery A 1 (norListLang A) := by
  refine inNPQuery_of_eq (orListLang_in_npQuery_one A) fun z => ?_
  simp [norListLang]

/-- Single-point oracle update `updateOracle A w b` setting `w ↦ b` and preserving all other
strings. -/
def updateOracle (A : Oracle) (w : Word) (b : Bool) : Oracle :=
  fun u => if u = w then b else A u

/-- Single-point oracle flip `flipOracle A w` toggling `A w` and preserving all other strings. -/
def flipOracle (A : Oracle) (w : Word) : Oracle :=
  updateOracle A w (!A w)

/-- Multi-point oracle update setting every `ws i` (`i : Fin m`) to `b` and preserving all other
strings. -/
def setAllOn {m : Nat} (A : Oracle) (ws : Fin m → Word) (b : Bool) : Oracle :=
  fun u => if ∃ i : Fin m, ws i = u then b else A u

/-- Updating an oracle at `w` sets its value at `w` to `b`. -/
@[simp] theorem updateOracle_self (A : Oracle) (w : Word) (b : Bool) :
    updateOracle A w b w = b := by
  simp [updateOracle]

/-- Updating an oracle at `w` preserves its value at every `u ≠ w`. -/
theorem updateOracle_ne (A : Oracle) {w u : Word} (h : u ≠ w) (b : Bool) :
    updateOracle A w b u = A u := by
  simp [updateOracle, h]

/-- Flipping an oracle at `w` negates `A w`. -/
@[simp] theorem flipOracle_self (A : Oracle) (w : Word) :
    flipOracle A w w = !A w := by
  simp [flipOracle]

/-- Flipping an oracle at `w` preserves `A u` for every `u ≠ w`. -/
theorem flipOracle_ne (A : Oracle) {w u : Word} (h : u ≠ w) :
    flipOracle A w u = A u :=
  updateOracle_ne A h (!A w)

/-- `setAllOn A ws b` assigns `b` to every `ws i`. -/
@[simp] theorem setAllOn_apply {m : Nat} (A : Oracle) (ws : Fin m → Word) (b : Bool) (i : Fin m) :
    setAllOn A ws b (ws i) = b := by
  simp only [setAllOn]
  have hex : ∃ j : Fin m, ws j = ws i := ⟨i, rfl⟩
  simp [hex]

/-- `setAllOn A ws b` preserves `A u` whenever `u` is outside the range of `ws`. -/
theorem setAllOn_of_not_range {m : Nat} (A : Oracle) (ws : Fin m → Word) (b : Bool) {u : Word}
    (hu : ∀ i : Fin m, ws i ≠ u) : setAllOn A ws b u = A u := by
  simp only [setAllOn]
  have hnot : ¬ ∃ i : Fin m, ws i = u := fun ⟨i, hi⟩ => hu i hi
  simp [hnot]

/-- Updating an oracle at a string `u` not queried by `M.queries A x k` preserves `M.run`. -/
theorem DetOracleMach.run_updateOracle_of_not_mem (M : DetOracleMach) (A : Oracle) (x u : Word)
    (k : Nat) (b : Bool) (hu : u ∉ M.queries A x k) :
    M.run (updateOracle A u b) k x = M.run A k x :=
  M.run_congr_on_queries fun q hq =>
    updateOracle_ne A (fun heq => hu (by rw [← heq]; exact hq)) b

/-- Updating an oracle at a string `u` unqueried along an accepting witness path of `M : NPOracleMach`
keeps `M` accepting `x` with the exact same witness. -/
theorem NPOracleMach.accepts_updateOracle_of_not_mem (M : NPOracleMach) (A : Oracle) (x w u : Word)
    (k : Nat) (b : Bool) (hacc : M.acceptsWitness A k x w)
    (hu : u ∉ M.mach.queries A (pairWord x w) k) :
    M.accepts (updateOracle A u b) k x := by
  refine ⟨w, hacc.1, ?_⟩
  rw [M.mach.run_updateOracle_of_not_mem A (pairWord x w) u k b hu]
  exact hacc.2

/-- **Finite Pigeonhole Unqueried-Index Lemma (`bgo89_pigeonhole_unqueried_index`):**
Given `m` pairwise-distinct probe words `ws : Fin m → Word` and any query transcript `qs` of length
strictly less than `m`, there exists an index `j : Fin m` whose word `ws j` is never queried. -/
theorem bgo89_pigeonhole_unqueried_index {m : Nat} (ws : Fin m → Word)
    (hinj : Function.Injective ws) (qs : List Word) (hqs : qs.length < m) :
    ∃ j : Fin m, ws j ∉ qs := by
  let S : Finset Word := Finset.univ.image ws
  let Q : Finset Word := qs.toFinset
  have hScard : S.card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hQcard : Q.card ≤ qs.length := List.toFinset_card_le qs
  have hlt : Q.card < S.card := by omega
  obtain ⟨u, huS, huQ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rcases Finset.mem_image.mp huS with ⟨j, _, rfl⟩
  exact ⟨j, fun hmem => huQ (List.mem_toFinset.mpr hmem)⟩

/-- Cardinality of the unqueried index set `{i : Fin m | ws i ∉ qs}` is at least `m - qs.length`
whenever `ws` is injective. -/
theorem bgo89_unqueried_index_card_ge {m : Nat} (ws : Fin m → Word)
    (hinj : Function.Injective ws) (qs : List Word) :
    m - qs.length ≤ (Finset.univ.filter fun i : Fin m => ws i ∉ qs).card := by
  let U : Finset (Fin m) := Finset.univ.filter fun i : Fin m => ws i ∉ qs
  let K : Finset (Fin m) := Finset.univ.filter fun i : Fin m => ws i ∈ qs
  have hdisj : Disjoint U K := by
    refine Finset.disjoint_filter.mpr fun i _ h1 h2 => h1 h2
  have hunion : U ∪ K = Finset.univ := by
    ext i
    by_cases h : ws i ∈ qs <;> simp [U, K, h]
  have hsum : U.card + K.card = m := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_fin] at this
    exact this.symm
  have hKimg : (K.image ws).card = K.card := Finset.card_image_of_injective K hinj
  have hKsub : K.image ws ⊆ qs.toFinset := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
    exact List.mem_toFinset.mpr (Finset.mem_filter.mp hi).2
  have hKle : K.card ≤ qs.length := by
    calc
      K.card = (K.image ws).card := hKimg.symm
      _ ≤ qs.toFinset.card := Finset.card_le_card hKsub
      _ ≤ qs.length := List.toFinset_card_le qs
  change m - qs.length ≤ U.card
  omega

/-- Flipping `A` at a single coordinate `ws j` of an injective `m`-tuple shifts `censusCount` by
`+1` (if `A (ws j) = false`) or `-1` (if `A (ws j) = true`). -/
theorem censusCount_flipOracle {m : Nat} (A : Oracle) (ws : Fin m → Word)
    (hinj : Function.Injective ws) (j : Fin m) :
    (A (ws j) = false → censusCount (flipOracle A (ws j)) m ws = censusCount A m ws + 1) ∧
    (A (ws j) = true → censusCount (flipOracle A (ws j)) m ws + 1 = censusCount A m ws) := by
  let S : Finset (Fin m) := Finset.univ.filter fun i : Fin m => A (ws i) = true
  let S' : Finset (Fin m) := Finset.univ.filter fun i : Fin m => flipOracle A (ws j) (ws i) = true
  constructor
  · intro hf
    have hjnot : j ∉ S := by simp [S, hf]
    have heq : S' = insert j S := by
      ext i
      by_cases hij : i = j
      · subst hij; simp [S', S, hf]
      · have hne : ws i ≠ ws j := fun h => hij (hinj h)
        simp [S', S, hij, flipOracle_ne A hne]
    change S'.card = S.card + 1
    rw [heq, Finset.card_insert_of_notMem hjnot]
  · intro ht
    have hjmem : j ∈ S := by simp [S, ht]
    have hjnot' : j ∉ S' := by simp [S', ht]
    have heq : S = insert j S' := by
      ext i
      by_cases hij : i = j
      · subst hij; simp [S, ht]
      · have hne : ws i ≠ ws j := fun h => hij (hinj h)
        simp [S', S, hij, flipOracle_ne A hne]
    change S'.card + 1 = S.card
    rw [heq, Finset.card_insert_of_notMem hjnot']

/-- Flipping `A` at any single coordinate `ws j` of an injective `m`-tuple strictly negates
`oddTupleLang A m (encodeTuple (List.ofFn ws))`. -/
theorem oddTupleLang_flipOracle {m : Nat} (A : Oracle) (ws : Fin m → Word)
    (hinj : Function.Injective ws) (j : Fin m) :
    oddTupleLang (flipOracle A (ws j)) m (encodeTuple (List.ofFn ws)) =
      !oddTupleLang A m (encodeTuple (List.ofFn ws)) := by
  have hproj : (fun i : Fin m => tupleProj i.val (encodeTuple (List.ofFn ws))) = ws := by
    funext i
    simp [tupleProj_encodeTuple, List.getD_eq_getElem?_getD]
  simp only [oddTupleLang, hproj]
  obtain ⟨hfalse, htrue⟩ := censusCount_flipOracle A ws hinj j
  cases hj : A (ws j) with
  | false =>
      rw [hfalse hj]
      rcases Nat.mod_two_eq_zero_or_one (censusCount A m ws) with h | h <;>
        simp [h, Nat.add_mod]
  | true =>
      have hc := htrue hj
      rcases Nat.mod_two_eq_zero_or_one (censusCount (flipOracle A (ws j)) m ws) with h0 | h1
      · have hA1 : censusCount A m ws % 2 = 1 := by omega
        simp [h0, hA1]
      · have hA0 : censusCount A m ws % 2 = 0 := by omega
        simp [h1, hA0]

/-! ## Section 2: Query-Tree Leaf Bounds, Verbose Cardinality Obstruction, and Nonspeedup -/

/-- Exact `m`-tuple cardinality / characteristic-tuple target pairing `χ_m^A` and `C_m^A` on an
`m`-tuple of words `ws`. -/
def CardinalityTuple (A : Oracle) (m : Nat) (ws : Fin m → Word) : (Fin m → Bool) × Nat :=
  (charTuple A m ws, censusCount A m ws)

/-- Oracle-free replay of `M : DetOracleMach` on input `x` using an explicit `k`-bit answer
vector `b : Fin k → Bool` (`simState` evaluated on `List.ofFn b`). -/
def DetOracleMach.replayOut (M : DetOracleMach) (x : Word) (k : Nat) (b : Fin k → Bool) : Word :=
  M.outProg.eval (pairWord x (M.simState x (List.ofFn b) k))

/-- Every deterministic `k`-query oracle run on fixed input `x` agrees with `replayOut` on the
actual `k`-bit oracle answer vector along that run. -/
theorem DetOracleMach.out_eq_replayOut (M : DetOracleMach) (A : Oracle) (x : Word) (k : Nat) :
    ∃ b : Fin k → Bool,
      M.outProg.eval (pairWord x (M.runState A x k)) = M.replayOut x k b := by
  let b : Fin k → Bool := fun i =>
    A (M.queryProg.eval (pairWord x (M.runState A x i.val)))
  refine ⟨b, ?_⟩
  have hsim := M.simState_of_true_answers A x k k le_rfl
  simp only [DetOracleMach.replayOut, b, hsim]

/-- A `k`-query subcube cover of an oracle predicate `P : Oracle → Prop`: `P` holds on `B` iff
some witness path `w` from a witness set yields a transcript of length `≤ k` whose consistent
oracle subcube contains `B`. -/
def HasSubcubeCover (k : Nat) (P : Oracle → Prop) : Prop :=
  ∃ (ι : Type) (Q : ι → List Word) (ans : ι → Oracle),
    (∀ i, (Q i).length ≤ k) ∧
    (∀ B : Oracle, P B ↔ ∃ i, ∀ q ∈ Q i, B q = ans i q)

/-- Every `k`-query nondeterministic machine `M : NPOracleMach` induces an exact `k`-query
subcube cover of its acceptance predicate `fun B => M.accepts B k x` on every fixed input `x`. -/
theorem NPOracleMach.hasSubcubeCover (M : NPOracleMach) (k : Nat) (x : Word) :
    HasSubcubeCover k (fun B => M.accepts B k x) := by
  let ι := { p : Word × Oracle // M.acceptsWitness p.2 k x p.1 }
  refine ⟨ι,
    fun p => M.mach.queries p.val.2 (pairWord x p.val.1) k,
    fun p => p.val.2,
    fun p => by simp,
    fun B => ?_⟩
  constructor
  · rintro ⟨w, hw, hrun⟩
    exact ⟨⟨(w, B), hw, hrun⟩, fun q _ => rfl⟩
  · rintro ⟨⟨⟨w, A⟩, hw, hrun⟩, hagree⟩
    refine ⟨w, hw, ?_⟩
    rw [M.mach.run_congr_on_queries hagree]
    exact hrun

/-- **BGO89 Combinatorial Leaf Bound & Nondeterministic Subcube-Cover Theorem
(`bgo89_tree_leaf_bound_nondet`):**
1. For any deterministic `k`-query machine `M` on fixed input `x`, the set of reachable final
   output words across ALL oracles `A` is contained in a finite set of cardinality at most `2 ^ k`.
2. For any `k`-query nondeterministic machine `M` on fixed input `x`, `fun B => M.accepts B k x`
   has an exact `k`-query subcube cover; consequently, whenever `M` accepts `x` under `A` and
   `ws : Fin m → Word` is an injective `m`-tuple with `k < m`, at least `m - k` indices of `ws`
   can be flipped arbitrarily without invalidating acceptance. -/
theorem bgo89_tree_leaf_bound_nondet (k : Nat) (x : Word) :
    (∀ M : DetOracleMach,
      ∃ S : Finset Word, S.card ≤ 2 ^ k ∧
        ∀ A : Oracle, M.outProg.eval (pairWord x (M.runState A x k)) ∈ S) ∧
    (∀ M : NPOracleMach,
      HasSubcubeCover k (fun B => M.accepts B k x) ∧
      ∀ (A : Oracle) {m : Nat} (ws : Fin m → Word),
        Function.Injective ws → M.accepts A k x →
        ∃ U : Finset (Fin m), m - k ≤ U.card ∧
          ∀ g : Fin m → Bool,
            let B : Oracle := fun u =>
              if h : ∃ i : Fin m, i ∈ U ∧ ws i = u then g (Classical.choose h) else A u
            M.accepts B k x) := by
  constructor
  · intro M
    let S : Finset Word := Finset.univ.image (fun b : Fin k → Bool => M.replayOut x k b)
    refine ⟨S, ?_, fun A => ?_⟩
    · calc
        S.card ≤ (Finset.univ : Finset (Fin k → Bool)).card := Finset.card_image_le
        _ = 2 ^ k := by simp
    · obtain ⟨b, hb⟩ := M.out_eq_replayOut A x k
      rw [hb]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
  · intro M
    refine ⟨M.hasSubcubeCover k x, fun A m ws hinj ⟨w, hw, hrun⟩ => ?_⟩
    let qs := M.mach.queries A (pairWord x w) k
    let U : Finset (Fin m) := Finset.univ.filter fun i : Fin m => ws i ∉ qs
    have hcard : m - k ≤ U.card := by
      have h := bgo89_unqueried_index_card_ge ws hinj qs
      simpa [qs] using h
    refine ⟨U, hcard, fun g => ?_⟩
    let B : Oracle := fun u =>
      if h : ∃ i : Fin m, i ∈ U ∧ ws i = u then g (Classical.choose h) else A u
    refine ⟨w, hw, ?_⟩
    rw [M.mach.run_congr_on_queries (A := A) (B := B)]
    · exact hrun
    · intro q hq
      have hnot : ¬ ∃ i : Fin m, i ∈ U ∧ ws i = q := by
        rintro ⟨i, hiU, rfl⟩
        exact (Finset.mem_filter.mp hiU).2 hq
      simp [B, hnot]

/-- A nondeterministic `k`-query verbose `s`-cover of the `m`-fold characteristic tuple `χ_m^A`
on input `x`: every oracle `A` has a `k`-query transcript (of length `≤ k`) outputting a
candidate set `S ⊆ (Fin m → Bool)` of size `≤ s` that contains `χ_m^B(ws)` for every oracle `B`
consistent with that transcript. -/
def VerboseTupleCover (k m s : Nat) (ws : Fin m → Word) : Prop :=
  ∀ A : Oracle, ∃ (qs : List Word) (S : Finset (Fin m → Bool)),
    qs.length ≤ k ∧ S.card ≤ s ∧
    ∀ B : Oracle, (∀ q ∈ qs, B q = A q) → charTuple B m ws ∈ S

/-- A nondeterministic `k`-query verbose `s`-cover of the `m`-fold cardinality census `C_m^A`
on input `ws`: every oracle `A` has a `k`-query transcript outputting a set `S ⊆ ℕ` of size
`≤ s` containing `C_m^B(ws)` for every oracle `B` consistent with that transcript. -/
def VerboseCensusCover (k m s : Nat) (ws : Fin m → Word) : Prop :=
  ∀ A : Oracle, ∃ (qs : List Word) (S : Finset Nat),
    qs.length ≤ k ∧ S.card ≤ s ∧
    ∀ B : Oracle, (∀ q ∈ qs, B q = A q) → censusCount B m ws ∈ S

/-- **BGO89 Verbose Cardinality vs Query Bound (`bgo89_nondet_verbose_vs_query_bound`):**
For any injective `m`-tuple `ws : Fin m → Word` and query budget `k`:
1. Any nondeterministic `k`-query verbose `s`-cover of `χ_m^A(ws)` requires `2 ^ (m - k) ≤ s`.
2. Any nondeterministic `k`-query verbose `s`-cover of the census `C_m^A(ws)` requires
   `m - k + 1 ≤ s`. -/
theorem bgo89_nondet_verbose_vs_query_bound {k m s : Nat} (ws : Fin m → Word)
    (hinj : Function.Injective ws) :
    (VerboseTupleCover k m s ws → 2 ^ (m - k) ≤ s) ∧
    (VerboseCensusCover k m s ws → m - k + 1 ≤ s) := by
  let A₀ : Oracle := fun _ => false
  constructor
  · intro hcov
    obtain ⟨qs, S, hqlen, hScard, hsound⟩ := hcov A₀
    let U : Finset (Fin m) := Finset.univ.filter fun i : Fin m => ws i ∉ qs
    have hUcard : m - k ≤ U.card := by
      have h : m - qs.length ≤ U.card := bgo89_unqueried_index_card_ge ws hinj qs
      omega
    let mkOracle : (U → Bool) → Oracle := fun g u =>
      if h : ∃ i : Fin m, i ∈ U ∧ ws i = u then
        g ⟨Classical.choose h, (Classical.choose_spec h).1⟩
      else A₀ u
    let emb : (U → Bool) → (Fin m → Bool) := fun g => charTuple (mkOracle g) m ws
    have hmk_on_U : ∀ (g : U → Bool) (i : U), mkOracle g (ws i.val) = g i := by
      intro g i
      have hex : ∃ j : Fin m, j ∈ U ∧ ws j = ws i.val := ⟨i.val, i.property, rfl⟩
      simp only [mkOracle, hex, ↓reduceDIte]
      have hch : Classical.choose hex = i.val := hinj (Classical.choose_spec hex).2
      congr 1
      exact Subtype.ext hch
    have hemb_inj : Function.Injective emb := by
      intro g₁ g₂ heq
      funext i
      have hi := congrFun heq i.val
      simpa only [emb, charTuple, hmk_on_U] using hi
    have hemb_mem : ∀ g : U → Bool, emb g ∈ S := by
      intro g
      refine hsound (mkOracle g) fun q hq => ?_
      have hnot : ¬ ∃ i : Fin m, i ∈ U ∧ ws i = q := by
        rintro ⟨i, hiU, rfl⟩
        exact (Finset.mem_filter.mp hiU).2 hq
      simp [mkOracle, hnot]
    have hsub : Finset.univ.image emb ⊆ S := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨g, _, rfl⟩
      exact hemb_mem g
    have hpow : 2 ^ (m - k) ≤ 2 ^ U.card := Nat.pow_le_pow_right (by decide) hUcard
    calc
      2 ^ (m - k) ≤ 2 ^ U.card := hpow
      _ = (Finset.univ : Finset (U → Bool)).card := by simp
      _ = (Finset.univ.image emb).card := (Finset.card_image_of_injective _ hemb_inj).symm
      _ ≤ S.card := Finset.card_le_card hsub
      _ ≤ s := hScard
  · intro hcov
    obtain ⟨qs, S, hqlen, hScard, hsound⟩ := hcov A₀
    let U : Finset (Fin m) := Finset.univ.filter fun i : Fin m => ws i ∉ qs
    have hUcard : m - k ≤ U.card := by
      have h : m - qs.length ≤ U.card := bgo89_unqueried_index_card_ge ws hinj qs
      omega
    let uList : List (Fin m) := U.toList
    have huLen : uList.length = U.card := Finset.length_toList U
    have huNodup : uList.Nodup := Finset.nodup_toList U
    let mkPrefOracle : Nat → Oracle := fun t u =>
      if ∃ i ∈ uList.take t, ws i = u then true else false
    have hagree : ∀ t : Nat, ∀ q ∈ qs, mkPrefOracle t q = A₀ q := by
      intro t q hq
      have hnot : ¬ ∃ i ∈ uList.take t, ws i = q := by
        rintro ⟨i, hi, rfl⟩
        have hiU : i ∈ U := Finset.mem_toList.mp (List.mem_of_mem_take hi)
        exact (Finset.mem_filter.mp hiU).2 hq
      simp [mkPrefOracle, A₀, hnot]
    have hcount : ∀ t : Nat, t ≤ U.card → censusCount (mkPrefOracle t) m ws = t := by
      intro t ht
      have hfilt : (Finset.univ.filter fun i : Fin m => mkPrefOracle t (ws i) = true) =
          (uList.take t).toFinset := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, mkPrefOracle]
        constructor
        · intro h
          by_cases hex : ∃ j ∈ uList.take t, ws j = ws i
          · rcases hex with ⟨j, hj, hji⟩
            exact (hinj hji) ▸ hj
          · simp [hex] at h
        · intro hi
          have hex : ∃ j ∈ uList.take t, ws j = ws i := ⟨i, hi, rfl⟩
          simp [hex]
      rw [censusCount, hfilt, List.toFinset_card_of_nodup (huNodup.take), List.length_take, huLen]
      exact Nat.min_eq_left ht
    have hsub : Finset.range (U.card + 1) ⊆ S := by
      intro t ht
      have htle : t ≤ U.card := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [← hcount t htle]
      exact hsound (mkPrefOracle t) (hagree t)
    calc
      m - k + 1 ≤ U.card + 1 := by omega
      _ = (Finset.range (U.card + 1)).card := (Finset.card_range _).symm
      _ ≤ S.card := Finset.card_le_card hsub
      _ ≤ s := hScard

/-- **Flagship Theorem 2 (Beigel–Gasarch–Owings Nondeterministic `k` vs `k + 1` Query Nonspeedup
Theorem — `bgo89_nonspeedup_nondet_queries`):**
For every `k : Nat` and every injective `(k + 1)`-tuple `ws : Fin (k + 1) → Word`:
1. No `k`-query nondeterministic machine can compute `χ_{k+1}^A(ws)` single-valuedly
   (`¬ VerboseTupleCover k (k + 1) 1 ws`).
2. No `k`-query nondeterministic machine can compute the cardinality census `C_{k+1}^A(ws)`
   single-valuedly (`¬ VerboseCensusCover k (k + 1) 1 ws`).
3. No `k`-query `NP^A` machine `M` can decide `Odd_{k+1}^A` uniformly across oracles `A`.
4. No `k`-query `NP^A` machine `M` can decide `AND_{k+1}^A` uniformly across oracles `A`. -/
theorem bgo89_nonspeedup_nondet_queries (k : Nat) (ws : Fin (k + 1) → Word)
    (hinj : Function.Injective ws) :
    ¬ VerboseTupleCover k (k + 1) 1 ws ∧
    ¬ VerboseCensusCover k (k + 1) 1 ws ∧
    (∀ M : NPOracleMach, ∃ A : Oracle,
      ¬ (oddTupleLang A (k + 1) (encodeTuple (List.ofFn ws)) = true ↔
          M.accepts A k (encodeTuple (List.ofFn ws)))) ∧
    (∀ M : NPOracleMach, ∃ A : Oracle,
      ¬ (andTupleLang A (k + 1) (encodeTuple (List.ofFn ws)) = true ↔
          M.accepts A k (encodeTuple (List.ofFn ws)))) := by
  obtain ⟨hT, hC⟩ := bgo89_nondet_verbose_vs_query_bound (k := k) (m := k + 1) (s := 1) ws hinj
  refine ⟨fun h => by have := hT h; simp at this, fun h => by have := hC h; omega, ?_, ?_⟩
  · intro M
    let z := encodeTuple (List.ofFn ws)
    let A₁ : Oracle := updateOracle (fun _ => false) (ws 0) true
    have hodd1 : oddTupleLang A₁ (k + 1) z = true := by
      have hfilt : (Finset.univ.filter fun i : Fin (k + 1) => A₁ (ws i) = true) = {0} := by
        ext i
        by_cases hi : i = 0
        · subst hi; simp [A₁]
        · have hne : ws i ≠ ws 0 := fun h => hi (hinj h)
          simp [A₁, hi, updateOracle_ne _ hne]
      simp only [oddTupleLang, censusCount, z, tupleProj_encodeTuple_ofFn, hfilt,
        Finset.card_singleton]
      decide
    by_cases hacc : M.accepts A₁ k z
    · rcases hacc with ⟨w, hw, hrun⟩
      obtain ⟨j, hj⟩ := bgo89_pigeonhole_unqueried_index ws hinj
        (M.mach.queries A₁ (pairWord z w) k) (by simp)
      refine ⟨flipOracle A₁ (ws j), fun hiff => ?_⟩
      have hacc' : M.accepts (flipOracle A₁ (ws j)) k z :=
        M.accepts_updateOracle_of_not_mem A₁ z w (ws j) k (!A₁ (ws j)) ⟨hw, hrun⟩ hj
      have hodd2 : oddTupleLang (flipOracle A₁ (ws j)) (k + 1) z = false := by
        rw [oddTupleLang_flipOracle A₁ ws hinj j, hodd1]; rfl
      have htr := hiff.mpr hacc'
      rw [hodd2] at htr
      cases htr
    · exact ⟨A₁, fun hiff => hacc (hiff.mp hodd1)⟩
  · intro M
    let z := encodeTuple (List.ofFn ws)
    let Aall : Oracle := setAllOn (fun _ => false) ws true
    have hand1 : andTupleLang Aall (k + 1) z = true := by
      simp only [andTupleLang, z, tupleProj_encodeTuple_ofFn, Aall, setAllOn_apply,
        implies_true, decide_true]
    by_cases hacc : M.accepts Aall k z
    · rcases hacc with ⟨w, hw, hrun⟩
      obtain ⟨j, hj⟩ := bgo89_pigeonhole_unqueried_index ws hinj
        (M.mach.queries Aall (pairWord z w) k) (by simp)
      refine ⟨updateOracle Aall (ws j) false, fun hiff => ?_⟩
      have hacc' : M.accepts (updateOracle Aall (ws j) false) k z :=
        M.accepts_updateOracle_of_not_mem Aall z w (ws j) k false ⟨hw, hrun⟩ hj
      have htr := hiff.mpr hacc'
      simp only [andTupleLang, decide_eq_true_eq] at htr
      have hjtr := htr j
      rw [tupleProj_encodeTuple_ofFn] at hjtr
      simp at hjtr
    · exact ⟨Aall, fun hiff => hacc (hiff.mp hand1)⟩

/-! ## Section 3: Unified Diagonalized Oracle `diagOracle` and Infinite Query Hierarchies -/

/-- Bijective base-2 encoding of binary words into `Nat`. -/
def wordToNat : Word → Nat
  | [] => 0
  | false :: bs => 2 * wordToNat bs + 1
  | true :: bs => 2 * wordToNat bs + 2

/-- `wordToNat` is injective on all binary words. -/
theorem wordToNat_injective : Function.Injective wordToNat := by
  intro w₁ w₂ h
  induction w₁ generalizing w₂ with
  | nil =>
      cases w₂ with
      | nil => rfl
      | cons b bs => cases b <;> simp [wordToNat] at h
  | cons b₁ bs₁ ih =>
      cases w₂ with
      | nil => cases b₁ <;> simp [wordToNat] at h
      | cons b₂ bs₂ =>
          cases b₁ <;> cases b₂ <;> simp only [wordToNat] at h
          · exact congrArg (false :: ·) (ih (by omega))
          · omega
          · omega
          · exact congrArg (true :: ·) (ih (by omega))

/-- Injective Gödel code for a concrete `ClockedProg`. -/
def progToNat (p : ClockedProg) : Nat :=
  Nat.pair (wordToNat (encodeExpr p.expr)) (Nat.pair p.coeff p.deg)

/-- `progToNat` is injective on `ClockedProg`. -/
theorem progToNat_injective : Function.Injective progToNat := by
  intro p₁ p₂ h
  unfold progToNat at h
  have h1 := congrArg (fun n => (Nat.unpair n).1) h
  have h2 := congrArg (fun n => (Nat.unpair n).2) h
  simp only [Nat.unpair_pair] at h1 h2
  have hexprEnc : encodeExpr p₁.expr = encodeExpr p₂.expr := wordToNat_injective h1
  have hexpr : p₁.expr = p₂.expr := by
    have hd := congrArg decodeExpr hexprEnc
    simp only [decodeExpr_encodeExpr, Option.some.injEq] at hd
    exact hd
  have hc := congrArg (fun n => (Nat.unpair n).1) h2
  have hd := congrArg (fun n => (Nat.unpair n).2) h2
  simp only [Nat.unpair_pair] at hc hd
  cases p₁; cases p₂
  simp only at hexpr hc hd
  subst hexpr; subst hc; subst hd
  rfl

/-- Injective Gödel code for a concrete `DetOracleMach`. -/
def detMachToNat (M : DetOracleMach) : Nat :=
  Nat.pair (Nat.pair (progToNat M.initProg) (progToNat M.queryProg))
    (Nat.pair (progToNat M.stepProg) (progToNat M.outProg))

/-- `detMachToNat` is injective on `DetOracleMach`. -/
theorem detMachToNat_injective : Function.Injective detMachToNat := by
  intro M₁ M₂ h
  unfold detMachToNat at h
  have hL := congrArg (fun n => (Nat.unpair n).1) h
  have hR := congrArg (fun n => (Nat.unpair n).2) h
  simp only [Nat.unpair_pair] at hL hR
  have h1 := congrArg (fun n => (Nat.unpair n).1) hL
  have h2 := congrArg (fun n => (Nat.unpair n).2) hL
  have h3 := congrArg (fun n => (Nat.unpair n).1) hR
  have h4 := congrArg (fun n => (Nat.unpair n).2) hR
  simp only [Nat.unpair_pair] at h1 h2 h3 h4
  have hi := progToNat_injective h1
  have hq := progToNat_injective h2
  have hs := progToNat_injective h3
  have ho := progToNat_injective h4
  cases M₁; cases M₂
  simp only at hi hq hs ho
  subst hi; subst hq; subst hs; subst ho
  rfl

/-- Injective Gödel code for a concrete `NPOracleMach`. -/
def npMachToNat (M : NPOracleMach) : Nat :=
  Nat.pair (detMachToNat M.mach) (Nat.pair M.witCoeff M.witDeg)

/-- `npMachToNat` is injective on `NPOracleMach`. -/
theorem npMachToNat_injective : Function.Injective npMachToNat := by
  intro M₁ M₂ h
  unfold npMachToNat at h
  have h1 := congrArg (fun n => (Nat.unpair n).1) h
  have h2 := congrArg (fun n => (Nat.unpair n).2) h
  simp only [Nat.unpair_pair] at h1 h2
  have hm := detMachToNat_injective h1
  have hc := congrArg (fun n => (Nat.unpair n).1) h2
  have hd := congrArg (fun n => (Nat.unpair n).2) h2
  simp only [Nat.unpair_pair] at hc hd
  cases M₁; cases M₂
  simp only at hm hc hd
  subst hm; subst hc; subst hd
  rfl

/-- Canonical `k + 1` pairwise-distinct probe words of exact length `L` (for `L ≥ k + 1`):
`probeWord L i` has a single `false` bit at position `i.val` and `true` bits elsewhere. -/
def probeWord {k : Nat} (L : Nat) (i : Fin (k + 1)) : Word :=
  List.replicate i.val true ++ [false] ++ List.replicate (L - i.val - 1) true

/-- Every `probeWord L i` has exact length `L` whenever `k + 1 ≤ L`. -/
theorem probeWord_length {k L : Nat} (hL : k + 1 ≤ L) (i : Fin (k + 1)) :
    (probeWord L i).length = L := by
  simp only [probeWord, List.length_append, List.length_replicate, List.length_singleton]
  have hi : i.val < k + 1 := i.isLt
  omega

/-- `probeWord L` is injective on `Fin (k + 1)` whenever `k + 1 ≤ L`. -/
theorem probeWord_injective {k L : Nat} (hL : k + 1 ≤ L) :
    Function.Injective (probeWord (k := k) L) := by
  intro i j hij
  have hget : ∀ (a : Fin (k + 1)) (idx : Nat), idx < k + 1 →
      (probeWord L a).getD idx true = decide (idx ≠ a.val) := by
    intro a idx hidx
    have ha : a.val < L := by omega
    have hidxL : idx < L := by omega
    rw [List.getD_eq_getElem?_getD]
    unfold probeWord
    by_cases hlt : idx < a.val
    · rw [List.append_assoc, List.getElem?_append_left (by simp [hlt])]
      simp [hlt, Nat.ne_of_lt hlt]
    · by_cases heq : idx = a.val
      · subst heq
        rw [List.append_assoc, List.getElem?_append_right (by simp)]
        simp
      · have hgt : a.val < idx := by omega
        rw [List.append_assoc, List.getElem?_append_right (by simp; omega)]
        have hpos : idx - a.val = (idx - a.val - 1) + 1 := by omega
        rw [List.length_replicate, hpos]
        simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ,
          List.getElem?_replicate]
        have hrem : idx - a.val - 1 < L - a.val - 1 := by omega
        simp [hrem, Nat.ne_of_gt hgt]
  have hi := congrArg (fun w : Word => w.getD i.val true) hij
  rw [hget i i.val i.isLt, hget j i.val i.isLt] at hi
  simp only [ne_eq, not_true_eq_false, decide_false] at hi
  by_contra hne
  have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
  simp [hne'] at hi

section DiagConstruction

open Classical

/-- Parameterized stage-wise diagonalization transition on explicit `(tag, mcode, k)`: modifies `A`
only on words of exact length `L = B + k + 2 > B` and advances the frozen threshold `B'`. -/
noncomputable def diagStepWith (tag mcode k : Nat) (A : Oracle) (B : Nat) : Oracle × Nat :=
  if hM : ∃ M : NPOracleMach, npMachToNat M = mcode then
    let M := Classical.choose hM
    let L := B + k + 2
    let ws : Fin (k + 1) → Word := probeWord L
    let z := encodeTuple (List.ofFn ws)
    let B' := max L (max (M.queryLenBound k z.length) (M.mach.queryLenBound k z.length))
    if tag = 0 then
      -- Spoil `M` as an `NP^{A[k]}` decider for `Odd_{k+1}^A`.
      let A1 := updateOracle A (ws 0) true
      if hacc : M.accepts A1 k z then
        let w := Classical.choose hacc
        let hlen : (M.mach.queries A1 (pairWord z w) k).length < k + 1 := by simp
        let j := Classical.choose (bgo89_pigeonhole_unqueried_index ws
          (probeWord_injective (by omega)) (M.mach.queries A1 (pairWord z w) k) hlen)
        (flipOracle A1 (ws j), B')
      else
        (A1, B')
    else if tag = 1 then
      -- Spoil `M` as an `NP^{A[k]}` decider for `AND_{k+1}^A`.
      let Aall := setAllOn A ws true
      if hacc : M.accepts Aall k z then
        let w := Classical.choose hacc
        let hlen : (M.mach.queries Aall (pairWord z w) k).length < k + 1 := by simp
        let j := Classical.choose (bgo89_pigeonhole_unqueried_index ws
          (probeWord_injective (by omega)) (M.mach.queries Aall (pairWord z w) k) hlen)
        (updateOracle Aall (ws j) false, B')
      else
        (Aall, B')
    else if tag = 2 then
      -- Spoil `M` as an `NP^{A[k]}` decider for `norListLang A`.
      if hacc : M.accepts A k z then
        let w := Classical.choose hacc
        let hlen : (M.mach.queries A (pairWord z w) k).length < k + 1 := by simp
        let j := Classical.choose (bgo89_pigeonhole_unqueried_index ws
          (probeWord_injective (by omega)) (M.mach.queries A (pairWord z w) k) hlen)
        (updateOracle A (ws j) true, B')
      else
        (A, B')
    else
      -- `tag = 3`: spoil `M.mach` as a `P^{A[k]}` decider for `orListLang A`.
      if M.mach.run A k z = true then
        (A, B')
      else
        let hlen : (M.mach.queries A z k).length < k + 1 := by simp
        let j := Classical.choose (bgo89_pigeonhole_unqueried_index ws
          (probeWord_injective (by omega)) (M.mach.queries A z k) hlen)
        (updateOracle A (ws j) true, B')
  else
    (A, B + 1)

/-- Stage-wise diagonalization transition: decodes `s` into `(tag, mcode, k)` and applies
`diagStepWith`. -/
noncomputable def diagStep (s : Nat) (A : Oracle) (B : Nat) : Oracle × Nat :=
  diagStepWith (s % 4) (Nat.unpair (s / 4)).1 (Nat.unpair (s / 4)).2 A B

/-- Recursive stage-`t` state `(A_t, B_t)` of the unified diagonalization construction. -/
noncomputable def diagStage : Nat → Oracle × Nat
  | 0 => (fun _ => false, 0)
  | s + 1 =>
      let prev := diagStage s
      diagStep s prev.1 prev.2

/-- The single unified Beigel–Gasarch–Owings diagonalized oracle `A_all`: evaluates `w` at stage
`w.length` where all lengths `≤ w.length` are permanently frozen. -/
noncomputable def diagOracle (w : Word) : Bool :=
  (diagStage w.length).1 w

private theorem diagStepWith_props (tag mcode k : Nat) (A : Oracle) (B : Nat) :
    B + 1 ≤ (diagStepWith tag mcode k A B).2 ∧
    (∀ u : Word, u.length ≤ B → (diagStepWith tag mcode k A B).1 u = A u) ∧
    (∀ u : Word, (diagStepWith tag mcode k A B).2 < u.length →
      (diagStepWith tag mcode k A B).1 u = A u) := by
  have hprobe_ne : ∀ (L : Nat) (hL : k + 1 ≤ L) (i : Fin (k + 1)) (u : Word),
      u.length ≠ L → u ≠ probeWord L i := by
    intro L hL i u hlen heq
    rw [heq, probeWord_length hL i] at hlen
    exact hlen rfl
  dsimp only [diagStepWith]
  split_ifs with hM h0 hacc0 h1 hacc1 h2 hacc2 h3
  · refine ⟨by omega, fun u hu => ?_, fun u hu => ?_⟩
    · dsimp only
      rw [flipOracle_ne _ (hprobe_ne _ (by omega) _ u (by omega)),
        updateOracle_ne _ (hprobe_ne _ (by omega) _ u (by omega))]
    · dsimp only
      rw [flipOracle_ne _ (hprobe_ne _ (by omega) _ u (by omega)),
        updateOracle_ne _ (hprobe_ne _ (by omega) _ u (by omega))]
  · refine ⟨by omega, fun u hu => ?_, fun u hu => ?_⟩
    · exact updateOracle_ne _ (hprobe_ne _ (by omega) _ u (by omega)) true
    · exact updateOracle_ne _ (hprobe_ne _ (by omega) _ u (by omega)) true
  · refine ⟨by omega, fun u hu => ?_, fun u hu => ?_⟩
    · dsimp only
      rw [updateOracle_ne _ (hprobe_ne _ (by omega) _ u (by omega)),
        setAllOn_of_not_range _ _ _ fun i => (hprobe_ne _ (by omega) i u (by omega)).symm]
    · dsimp only
      rw [updateOracle_ne _ (hprobe_ne _ (by omega) _ u (by omega)),
        setAllOn_of_not_range _ _ _ fun i => (hprobe_ne _ (by omega) i u (by omega)).symm]
  · refine ⟨by omega, fun u hu => ?_, fun u hu => ?_⟩
    · exact setAllOn_of_not_range _ _ _ fun i => (hprobe_ne _ (by omega) i u (by omega)).symm
    · exact setAllOn_of_not_range _ _ _ fun i => (hprobe_ne _ (by omega) i u (by omega)).symm
  · refine ⟨by omega, fun u hu => ?_, fun u hu => ?_⟩
    · exact updateOracle_ne _ (hprobe_ne _ (by omega) _ u (by omega)) true
    · exact updateOracle_ne _ (hprobe_ne _ (by omega) _ u (by omega)) true
  · exact ⟨by omega, fun _ _ => rfl, fun _ _ => rfl⟩
  · exact ⟨by omega, fun _ _ => rfl, fun _ _ => rfl⟩
  · refine ⟨by omega, fun u hu => ?_, fun u hu => ?_⟩
    · exact updateOracle_ne _ (hprobe_ne _ (by omega) _ u (by omega)) true
    · exact updateOracle_ne _ (hprobe_ne _ (by omega) _ u (by omega)) true
  · exact ⟨le_rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem diagStep_props (s : Nat) (A : Oracle) (B : Nat) :
    B + 1 ≤ (diagStep s A B).2 ∧
    (∀ u : Word, u.length ≤ B → (diagStep s A B).1 u = A u) ∧
    (∀ u : Word, (diagStep s A B).2 < u.length → (diagStep s A B).1 u = A u) :=
  diagStepWith_props (s % 4) (Nat.unpair (s / 4)).1 (Nat.unpair (s / 4)).2 A B

private theorem diagStage_bound_ge (t : Nat) : t ≤ (diagStage t).2 := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
      have h := (diagStep_props t (diagStage t).1 (diagStage t).2).1
      change t + 1 ≤ (diagStep t (diagStage t).1 (diagStage t).2).2
      omega

private theorem diagStage_bound_mono {t₁ t₂ : Nat} (h : t₁ ≤ t₂) :
    (diagStage t₁).2 ≤ (diagStage t₂).2 := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
      have hstep := (diagStep_props m (diagStage m).1 (diagStage m).2).1
      change (diagStage t₁).2 ≤ (diagStep m (diagStage m).1 (diagStage m).2).2
      omega

private theorem diagStage_false_above (t : Nat) {u : Word} (hu : (diagStage t).2 < u.length) :
    (diagStage t).1 u = false := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have hprops := diagStep_props t (diagStage t).1 (diagStage t).2
      have hgt : (diagStage t).2 < u.length := by
        change (diagStep t (diagStage t).1 (diagStage t).2).2 < u.length at hu
        omega
      change (diagStep t (diagStage t).1 (diagStage t).2).1 u = false
      rw [hprops.2.2 u hu]
      exact ih hgt

private theorem diagStage_stable {t₁ t₂ : Nat} (h : t₁ ≤ t₂) {u : Word}
    (hu : u.length ≤ (diagStage t₁).2) :
    (diagStage t₂).1 u = (diagStage t₁).1 u := by
  induction h with
  | refl => rfl
  | @step m hm ih =>
      have hprops := diagStep_props m (diagStage m).1 (diagStage m).2
      have hle : u.length ≤ (diagStage m).2 := le_trans hu (diagStage_bound_mono hm)
      change (diagStep m (diagStage m).1 (diagStage m).2).1 u = (diagStage t₁).1 u
      rw [hprops.2.1 u hle]
      exact ih

/-- On every string of length at most `(diagStage t).2`, the limit oracle `diagOracle` agrees
identically with `(diagStage t).1`. -/
theorem diagOracle_eq_stage (t : Nat) {u : Word} (hu : u.length ≤ (diagStage t).2) :
    diagOracle u = (diagStage t).1 u := by
  unfold diagOracle
  by_cases hle : u.length ≤ t
  · exact (diagStage_stable hle (diagStage_bound_ge u.length)).symm
  · exact diagStage_stable (Nat.le_of_not_ge hle) hu

/-- Helper showing that `M` is spoiled on `oddTupleLang diagOracle (k + 1)` at stage
`s = 4 * Nat.pair (npMachToNat M) k`. -/
theorem diagOracle_spoils_odd_np (M : NPOracleMach) (k : Nat) :
    ∃ z : Word, ¬ (oddTupleLang diagOracle (k + 1) z = true ↔ M.accepts diagOracle k z) := by
  let code := Nat.pair (npMachToNat M) k
  let s := 4 * code
  let A := (diagStage s).1
  let B := (diagStage s).2
  let L := B + k + 2
  let ws : Fin (k + 1) → Word := probeWord L
  let z := encodeTuple (List.ofFn ws)
  have hcode : s / 4 = code := by omega
  have htag : s % 4 = 0 := by omega
  have hinj : Function.Injective ws := probeWord_injective (by omega)
  have hAfalse : ∀ i : Fin (k + 1), A (ws i) = false := fun i =>
    diagStage_false_above s (by rw [probeWord_length (by omega)]; omega)
  let A1 := updateOracle A (ws 0) true
  have hstep : diagStage (s + 1) =
      (if hacc : M.accepts A1 k z then
          let w := Classical.choose hacc
          let hlen : (M.mach.queries A1 (pairWord z w) k).length < k + 1 := by simp
          let j := Classical.choose (bgo89_pigeonhole_unqueried_index ws hinj
            (M.mach.queries A1 (pairWord z w) k) hlen)
          (flipOracle A1 (ws j),
            max L (max (M.queryLenBound k z.length) (M.mach.queryLenBound k z.length)))
        else
          (A1,
            max L (max (M.queryLenBound k z.length) (M.mach.queryLenBound k z.length)))) := by
    change diagStep s A B = _
    rw [diagStep, htag, hcode]
    simp only [code, Nat.unpair_pair]
    dsimp only [diagStepWith]
    have hM' : ∃ M' : NPOracleMach, npMachToNat M' = npMachToNat M := ⟨M, rfl⟩
    have hch' : Classical.choose hM' = M := npMachToNat_injective (Classical.choose_spec hM')
    simp only [hM', ↓reduceDIte, hch', ↓reduceIte]
    rfl
  have hodd1 : oddTupleLang A1 (k + 1) z = true := by
    have hfilt : (Finset.univ.filter fun i : Fin (k + 1) => A1 (ws i) = true) = {0} := by
      ext i
      by_cases hi : i = 0
      · subst hi; simp [A1]
      · have hne : ws i ≠ ws 0 := fun h => hi (hinj h)
        simp [A1, hi, updateOracle_ne _ hne, hAfalse i]
    simp only [oddTupleLang, censusCount, z, tupleProj_encodeTuple_ofFn, hfilt,
      Finset.card_singleton]
    decide
  have hB' : max L (max (M.queryLenBound k z.length) (M.mach.queryLenBound k z.length)) =
      (diagStage (s + 1)).2 := by
    rw [hstep]; split_ifs <;> rfl
  have hagree_ws : ∀ i : Fin (k + 1), diagOracle (ws i) = (diagStage (s + 1)).1 (ws i) := fun i =>
    diagOracle_eq_stage (s + 1) (by rw [← hB', probeWord_length (by omega)]; exact le_max_left _ _)
  have hodd_eq : oddTupleLang diagOracle (k + 1) z = oddTupleLang (diagStage (s + 1)).1 (k + 1) z := by
    simp only [oddTupleLang, censusCount, z, tupleProj_encodeTuple_ofFn]
    have hfilt : (Finset.univ.filter fun i : Fin (k + 1) => diagOracle (ws i) = true) =
        (Finset.univ.filter fun i : Fin (k + 1) => (diagStage (s + 1)).1 (ws i) = true) := by
      ext i; simp [hagree_ws i]
    rw [hfilt]
  have hacc_eq : M.accepts diagOracle k z ↔ M.accepts (diagStage (s + 1)).1 k z :=
    M.accepts_congr_below fun q hq =>
      (diagOracle_eq_stage (s + 1) (by
        rw [← hB']
        exact le_trans hq (le_trans (le_max_left _ _) (le_max_right _ _)))).symm
  refine ⟨z, ?_⟩
  rw [hodd_eq, hacc_eq]
  by_cases hacc : M.accepts A1 k z
  · have hA' : (diagStage (s + 1)).1 =
        flipOracle A1 (ws (Classical.choose (bgo89_pigeonhole_unqueried_index ws hinj
          (M.mach.queries A1 (pairWord z (Classical.choose hacc)) k) (by simp)))) := by
      rw [hstep]; simp [hacc]
    rw [hA']
    let w := Classical.choose hacc
    have hw : M.acceptsWitness A1 k z w := Classical.choose_spec hacc
    let j := Classical.choose (bgo89_pigeonhole_unqueried_index ws hinj
      (M.mach.queries A1 (pairWord z w) k) (by simp))
    have hj : ws j ∉ M.mach.queries A1 (pairWord z w) k :=
      Classical.choose_spec (bgo89_pigeonhole_unqueried_index ws hinj
        (M.mach.queries A1 (pairWord z w) k) (by simp))
    have hacc' : M.accepts (flipOracle A1 (ws j)) k z :=
      M.accepts_updateOracle_of_not_mem A1 z w (ws j) k (!A1 (ws j)) hw hj
    have hodd' : oddTupleLang (flipOracle A1 (ws j)) (k + 1) z = false := by
      rw [oddTupleLang_flipOracle A1 ws hinj j, hodd1]; rfl
    intro hiff
    have htr := hiff.mpr hacc'
    rw [hodd'] at htr
    cases htr
  · have hA' : (diagStage (s + 1)).1 = A1 := by
      rw [hstep]; simp [hacc]
    rw [hA']
    intro hiff
    exact hacc (hiff.mp hodd1)

/-- Helper showing that `M` is spoiled on `andTupleLang diagOracle (k + 1)` at stage
`s = 4 * Nat.pair (npMachToNat M) k + 1`. -/
theorem diagOracle_spoils_and_np (M : NPOracleMach) (k : Nat) :
    ∃ z : Word, ¬ (andTupleLang diagOracle (k + 1) z = true ↔ M.accepts diagOracle k z) := by
  let code := Nat.pair (npMachToNat M) k
  let s := 4 * code + 1
  let A := (diagStage s).1
  let B := (diagStage s).2
  let L := B + k + 2
  let ws : Fin (k + 1) → Word := probeWord L
  let z := encodeTuple (List.ofFn ws)
  have hcode : s / 4 = code := by omega
  have htag : s % 4 = 1 := by omega
  have hinj : Function.Injective ws := probeWord_injective (by omega)
  let Aall := setAllOn A ws true
  have hstep : diagStage (s + 1) =
      (if hacc : M.accepts Aall k z then
          let w := Classical.choose hacc
          let hlen : (M.mach.queries Aall (pairWord z w) k).length < k + 1 := by simp
          let j := Classical.choose (bgo89_pigeonhole_unqueried_index ws hinj
            (M.mach.queries Aall (pairWord z w) k) hlen)
          (updateOracle Aall (ws j) false,
            max L (max (M.queryLenBound k z.length) (M.mach.queryLenBound k z.length)))
        else
          (Aall,
            max L (max (M.queryLenBound k z.length) (M.mach.queryLenBound k z.length)))) := by
    change diagStep s A B = _
    rw [diagStep, htag, hcode]
    simp only [code, Nat.unpair_pair]
    dsimp only [diagStepWith]
    have hM' : ∃ M' : NPOracleMach, npMachToNat M' = npMachToNat M := ⟨M, rfl⟩
    have hch' : Classical.choose hM' = M := npMachToNat_injective (Classical.choose_spec hM')
    have h10 : ((1 : Nat) = 0) = False := by decide
    simp only [hM', ↓reduceDIte, hch', h10, ↓reduceIte]
    rfl
  have hB' : max L (max (M.queryLenBound k z.length) (M.mach.queryLenBound k z.length)) =
      (diagStage (s + 1)).2 := by
    rw [hstep]; split_ifs <;> rfl
  have hagree_ws : ∀ i : Fin (k + 1), diagOracle (ws i) = (diagStage (s + 1)).1 (ws i) := fun i =>
    diagOracle_eq_stage (s + 1) (by rw [← hB', probeWord_length (by omega)]; exact le_max_left _ _)
  have hand_eq : andTupleLang diagOracle (k + 1) z = andTupleLang (diagStage (s + 1)).1 (k + 1) z := by
    simp only [andTupleLang, z, tupleProj_encodeTuple_ofFn]
    congr 1; exact propext ⟨fun h i => by rw [← hagree_ws i]; exact h i,
      fun h i => by rw [hagree_ws i]; exact h i⟩
  have hacc_eq : M.accepts diagOracle k z ↔ M.accepts (diagStage (s + 1)).1 k z :=
    M.accepts_congr_below fun q hq =>
      (diagOracle_eq_stage (s + 1) (by
        rw [← hB']
        exact le_trans hq (le_trans (le_max_left _ _) (le_max_right _ _)))).symm
  have hand1 : andTupleLang Aall (k + 1) z = true := by
    simp only [andTupleLang, z, tupleProj_encodeTuple_ofFn, Aall, setAllOn_apply,
      implies_true, decide_true]
  refine ⟨z, ?_⟩
  rw [hand_eq, hacc_eq]
  by_cases hacc : M.accepts Aall k z
  · have hA' : (diagStage (s + 1)).1 =
        updateOracle Aall (ws (Classical.choose (bgo89_pigeonhole_unqueried_index ws hinj
          (M.mach.queries Aall (pairWord z (Classical.choose hacc)) k) (by simp)))) false := by
      rw [hstep]; simp [hacc]
    rw [hA']
    let w := Classical.choose hacc
    have hw : M.acceptsWitness Aall k z w := Classical.choose_spec hacc
    let j := Classical.choose (bgo89_pigeonhole_unqueried_index ws hinj
      (M.mach.queries Aall (pairWord z w) k) (by simp))
    have hj : ws j ∉ M.mach.queries Aall (pairWord z w) k :=
      Classical.choose_spec (bgo89_pigeonhole_unqueried_index ws hinj
        (M.mach.queries Aall (pairWord z w) k) (by simp))
    have hacc' : M.accepts (updateOracle Aall (ws j) false) k z :=
      M.accepts_updateOracle_of_not_mem Aall z w (ws j) k false hw hj
    intro hiff
    have htr := hiff.mpr hacc'
    simp only [andTupleLang, decide_eq_true_eq] at htr
    have hjtr := htr j
    rw [tupleProj_encodeTuple_ofFn] at hjtr
    change updateOracle Aall (ws j) false (ws j) = true at hjtr
    simp at hjtr
  · have hA' : (diagStage (s + 1)).1 = Aall := by
      rw [hstep]; simp [hacc]
    rw [hA']
    intro hiff
    exact hacc (hiff.mp hand1)

/-- Helper showing that `M` is spoiled on `norListLang diagOracle` at stage
`s = 4 * Nat.pair (npMachToNat M) k + 2`. -/
theorem diagOracle_spoils_nor_np (M : NPOracleMach) (k : Nat) :
    ∃ z : Word, ¬ (norListLang diagOracle z = true ↔ M.accepts diagOracle k z) := by
  let code := Nat.pair (npMachToNat M) k
  let s := 4 * code + 2
  let A := (diagStage s).1
  let B := (diagStage s).2
  let L := B + k + 2
  let ws : Fin (k + 1) → Word := probeWord L
  let z := encodeTuple (List.ofFn ws)
  have hcode : s / 4 = code := by omega
  have htag : s % 4 = 2 := by omega
  have hinj : Function.Injective ws := probeWord_injective (by omega)
  have hAfalse : ∀ i : Fin (k + 1), A (ws i) = false := fun i =>
    diagStage_false_above s (by rw [probeWord_length (by omega)]; omega)
  have hdec : decodeList z.length z = List.ofFn ws := decodeList_encodeTuple_self (List.ofFn ws)
  have hstep : diagStage (s + 1) =
      (if hacc : M.accepts A k z then
          let w := Classical.choose hacc
          let hlen : (M.mach.queries A (pairWord z w) k).length < k + 1 := by simp
          let j := Classical.choose (bgo89_pigeonhole_unqueried_index ws hinj
            (M.mach.queries A (pairWord z w) k) hlen)
          (updateOracle A (ws j) true,
            max L (max (M.queryLenBound k z.length) (M.mach.queryLenBound k z.length)))
        else
          (A,
            max L (max (M.queryLenBound k z.length) (M.mach.queryLenBound k z.length)))) := by
    change diagStep s A B = _
    rw [diagStep, htag, hcode]
    simp only [code, Nat.unpair_pair]
    dsimp only [diagStepWith]
    have hM' : ∃ M' : NPOracleMach, npMachToNat M' = npMachToNat M := ⟨M, rfl⟩
    have hch' : Classical.choose hM' = M := npMachToNat_injective (Classical.choose_spec hM')
    have h20 : ((2 : Nat) = 0) = False := by decide
    have h21 : ((2 : Nat) = 1) = False := by decide
    simp only [hM', ↓reduceDIte, hch', h20, h21, ↓reduceIte]
    rfl
  have hB' : max L (max (M.queryLenBound k z.length) (M.mach.queryLenBound k z.length)) =
      (diagStage (s + 1)).2 := by
    rw [hstep]; split_ifs <;> rfl
  have hagree_ws : ∀ i : Fin (k + 1), diagOracle (ws i) = (diagStage (s + 1)).1 (ws i) := fun i =>
    diagOracle_eq_stage (s + 1) (by rw [← hB', probeWord_length (by omega)]; exact le_max_left _ _)
  have hnor_eq : norListLang diagOracle z = norListLang (diagStage (s + 1)).1 z := by
    simp only [norListLang, orListLang, hdec]
    congr 2
    apply propext
    constructor <;> rintro ⟨u, hu, hAu⟩
    · rcases List.mem_ofFn.mp hu with ⟨i, rfl⟩
      exact ⟨ws i, hu, by rw [← hagree_ws i]; exact hAu⟩
    · rcases List.mem_ofFn.mp hu with ⟨i, rfl⟩
      exact ⟨ws i, hu, by rw [hagree_ws i]; exact hAu⟩
  have hacc_eq : M.accepts diagOracle k z ↔ M.accepts (diagStage (s + 1)).1 k z :=
    M.accepts_congr_below fun q hq =>
      (diagOracle_eq_stage (s + 1) (by
        rw [← hB']
        exact le_trans hq (le_trans (le_max_left _ _) (le_max_right _ _)))).symm
  have hnorA : norListLang A z = true := by
    simp only [norListLang, orListLang, hdec, Bool.not_eq_true', decide_eq_false_iff_not]
    rintro ⟨u, hu, hAu⟩
    rcases List.mem_ofFn.mp hu with ⟨i, rfl⟩
    rw [hAfalse i] at hAu
    cases hAu
  refine ⟨z, ?_⟩
  rw [hnor_eq, hacc_eq]
  by_cases hacc : M.accepts A k z
  · have hA' : (diagStage (s + 1)).1 =
        updateOracle A (ws (Classical.choose (bgo89_pigeonhole_unqueried_index ws hinj
          (M.mach.queries A (pairWord z (Classical.choose hacc)) k) (by simp)))) true := by
      rw [hstep]; simp [hacc]
    rw [hA']
    let w := Classical.choose hacc
    have hw : M.acceptsWitness A k z w := Classical.choose_spec hacc
    let j := Classical.choose (bgo89_pigeonhole_unqueried_index ws hinj
      (M.mach.queries A (pairWord z w) k) (by simp))
    have hj : ws j ∉ M.mach.queries A (pairWord z w) k :=
      Classical.choose_spec (bgo89_pigeonhole_unqueried_index ws hinj
        (M.mach.queries A (pairWord z w) k) (by simp))
    have hacc' : M.accepts (updateOracle A (ws j) true) k z :=
      M.accepts_updateOracle_of_not_mem A z w (ws j) k true hw hj
    intro hiff
    have htr := hiff.mpr hacc'
    simp only [norListLang, orListLang, hdec, Bool.not_eq_true', decide_eq_false_iff_not] at htr
    exact htr ⟨ws j, List.mem_ofFn.mpr ⟨j, rfl⟩, updateOracle_self A (ws j) true⟩
  · have hA' : (diagStage (s + 1)).1 = A := by
      rw [hstep]; simp [hacc]
    rw [hA']
    intro hiff
    exact hacc (hiff.mp hnorA)

/-- Helper showing that `D : DetOracleMach` is spoiled on `orListLang diagOracle` at stage
`s = 4 * Nat.pair (npMachToNat ⟨D, 0, 0⟩) k + 3`. -/
theorem diagOracle_spoils_or_p (D : DetOracleMach) (k : Nat) :
    ∃ z : Word, D.run diagOracle k z ≠ orListLang diagOracle z := by
  let M : NPOracleMach := ⟨D, 0, 0⟩
  let code := Nat.pair (npMachToNat M) k
  let s := 4 * code + 3
  let A := (diagStage s).1
  let B := (diagStage s).2
  let L := B + k + 2
  let ws : Fin (k + 1) → Word := probeWord L
  let z := encodeTuple (List.ofFn ws)
  have hcode : s / 4 = code := by omega
  have htag : s % 4 = 3 := by omega
  have hinj : Function.Injective ws := probeWord_injective (by omega)
  have hAfalse : ∀ i : Fin (k + 1), A (ws i) = false := fun i =>
    diagStage_false_above s (by rw [probeWord_length (by omega)]; omega)
  have hdec : decodeList z.length z = List.ofFn ws := decodeList_encodeTuple_self (List.ofFn ws)
  have hstep : diagStage (s + 1) =
      (if D.run A k z = true then
          (A, max L (max (M.queryLenBound k z.length) (D.queryLenBound k z.length)))
        else
          let hlen : (D.queries A z k).length < k + 1 := by simp
          let j := Classical.choose (bgo89_pigeonhole_unqueried_index ws hinj
            (D.queries A z k) hlen)
          (updateOracle A (ws j) true,
            max L (max (M.queryLenBound k z.length) (D.queryLenBound k z.length)))) := by
    change diagStep s A B = _
    rw [diagStep, htag, hcode]
    simp only [code, Nat.unpair_pair]
    dsimp only [diagStepWith]
    have hM' : ∃ M' : NPOracleMach, npMachToNat M' = npMachToNat M := ⟨M, rfl⟩
    have hch' : Classical.choose hM' = M := npMachToNat_injective (Classical.choose_spec hM')
    have h30 : ((3 : Nat) = 0) = False := by decide
    have h31 : ((3 : Nat) = 1) = False := by decide
    have h32 : ((3 : Nat) = 2) = False := by decide
    simp only [hM', ↓reduceDIte, hch', h30, h31, h32, ↓reduceIte]
    rfl
  have hB' : max L (max (M.queryLenBound k z.length) (D.queryLenBound k z.length)) =
      (diagStage (s + 1)).2 := by
    rw [hstep]; split_ifs <;> rfl
  have hagree_ws : ∀ i : Fin (k + 1), diagOracle (ws i) = (diagStage (s + 1)).1 (ws i) := fun i =>
    diagOracle_eq_stage (s + 1) (by rw [← hB', probeWord_length (by omega)]; exact le_max_left _ _)
  have hor_eq : orListLang diagOracle z = orListLang (diagStage (s + 1)).1 z := by
    simp only [orListLang, hdec]
    congr 1
    apply propext
    constructor <;> rintro ⟨u, hu, hAu⟩
    · rcases List.mem_ofFn.mp hu with ⟨i, rfl⟩
      exact ⟨ws i, hu, by rw [← hagree_ws i]; exact hAu⟩
    · rcases List.mem_ofFn.mp hu with ⟨i, rfl⟩
      exact ⟨ws i, hu, by rw [hagree_ws i]; exact hAu⟩
  have hrun_eq : D.run diagOracle k z = D.run (diagStage (s + 1)).1 k z :=
    D.run_congr_below fun q hq =>
      diagOracle_eq_stage (s + 1) (by
        rw [← hB']
        exact le_trans hq (le_trans (le_max_right _ _) (le_max_right _ _)))
  have horA : orListLang A z = false := by
    simp only [orListLang, hdec, decide_eq_false_iff_not]
    rintro ⟨u, hu, hAu⟩
    rcases List.mem_ofFn.mp hu with ⟨i, rfl⟩
    rw [hAfalse i] at hAu
    cases hAu
  refine ⟨z, ?_⟩
  rw [hor_eq, hrun_eq]
  by_cases hrun : D.run A k z = true
  · have hA' : (diagStage (s + 1)).1 = A := by
      rw [hstep]; simp [hrun]
    rw [hA', hrun, horA]
    decide
  · have hA' : (diagStage (s + 1)).1 =
        updateOracle A (ws (Classical.choose (bgo89_pigeonhole_unqueried_index ws hinj
          (D.queries A z k) (by simp)))) true := by
      rw [hstep]; simp [hrun]
    rw [hA']
    let j := Classical.choose (bgo89_pigeonhole_unqueried_index ws hinj (D.queries A z k) (by simp))
    have hj : ws j ∉ D.queries A z k :=
      Classical.choose_spec (bgo89_pigeonhole_unqueried_index ws hinj (D.queries A z k) (by simp))
    have hrun' : D.run (updateOracle A (ws j) true) k z = D.run A k z :=
      D.run_updateOracle_of_not_mem A z (ws j) k true hj
    have hor' : orListLang (updateOracle A (ws j) true) z = true := by
      simp only [orListLang, hdec, decide_eq_true_eq]
      exact ⟨ws j, List.mem_ofFn.mpr ⟨j, rfl⟩, updateOracle_self A (ws j) true⟩
    rw [hrun', hor']
    exact hrun

/-- Under `diagOracle`, `Odd_{k+1}^{diagOracle}` lies in `P^{diagOracle[k+1]} ⊆ NP^{diagOracle[k+1]}`
but NOT in `NP^{diagOracle[k]}` for every `k : Nat`. -/
theorem oddTupleLang_not_in_npQuery_diagOracle (k : Nat) :
    ¬ InNPQuery diagOracle k (oddTupleLang diagOracle (k + 1)) := by
  rintro ⟨M, hM⟩
  obtain ⟨z, hz⟩ := diagOracle_spoils_odd_np M k
  exact hz (hM z)

/-- Under `diagOracle`, `AND_{k+1}^{diagOracle}` lies in `P^{diagOracle[k+1]} ⊆ NP^{diagOracle[k+1]}`
but NOT in `NP^{diagOracle[k]}` for every `k : Nat`. -/
theorem andTupleLang_not_in_npQuery_diagOracle (k : Nat) :
    ¬ InNPQuery diagOracle k (andTupleLang diagOracle (k + 1)) := by
  rintro ⟨M, hM⟩
  obtain ⟨z, hz⟩ := diagOracle_spoils_and_np M k
  exact hz (hM z)

/-- Under `diagOracle`, `norListLang diagOracle ∈ co-NP^{diagOracle[1]}` lies outside
`NP^{diagOracle[k]}` for every `k : Nat`. -/
theorem norListLang_not_in_npQuery_diagOracle (k : Nat) :
    ¬ InNPQuery diagOracle k (norListLang diagOracle) := by
  rintro ⟨M, hM⟩
  obtain ⟨z, hz⟩ := diagOracle_spoils_nor_np M k
  exact hz (hM z)

/-- Under `diagOracle`, `orListLang diagOracle ∈ NP^{diagOracle[1]}` lies outside
`P^{diagOracle[k]}` for every `k : Nat`. -/
theorem orListLang_not_in_pQuery_diagOracle (k : Nat) :
    ¬ InPQuery diagOracle k (orListLang diagOracle) := by
  rintro ⟨D, hD⟩
  obtain ⟨z, hz⟩ := diagOracle_spoils_or_p D k
  exact hz (hD z)

/-- **BGO89 Exact `k`-Query Oracle Separation (`bgo89_oracle_separates_np_k_from_np_k_plus_1`):**
There exists a single unified oracle `A` (`diagOracle`) such that for EVERY `k : Nat`,
`NP^{A[k]} ⊊ NP^{A[k+1]}`, simultaneously witnessed by both `Odd_{k+1}^A` and `AND_{k+1}^A`. -/
theorem bgo89_oracle_separates_np_k_from_np_k_plus_1 :
    ∃ A : Oracle, ∀ k : Nat,
      (∀ L : Lang, InNPQuery A k L → InNPQuery A (k + 1) L) ∧
      (InNPQuery A (k + 1) (oddTupleLang A (k + 1)) ∧
        ¬ InNPQuery A k (oddTupleLang A (k + 1))) ∧
      (InNPQuery A (k + 1) (andTupleLang A (k + 1)) ∧
        ¬ InNPQuery A k (andTupleLang A (k + 1))) := by
  refine ⟨diagOracle, fun k => ?_⟩
  exact ⟨fun _ hL => inNPQuery_mono (Nat.le_succ k) hL,
    ⟨oddTupleLang_in_npQuery diagOracle (k + 1), oddTupleLang_not_in_npQuery_diagOracle k⟩,
    ⟨andTupleLang_in_npQuery diagOracle (k + 1), andTupleLang_not_in_npQuery_diagOracle k⟩⟩

/-- **Flagship Theorem 3 (Deterministic vs Nondeterministic Bounded-Query Hierarchy Separation —
`bgo89_det_vs_nondet_query_hierarchy`):**
There exists a single unified oracle `A` (`diagOracle`) simultaneously satisfying:
1. Infinite strict nondeterministic bounded-query hierarchy: `∀ k, NP^{A[k]} ⊊ NP^{A[k+1]}`.
2. Infinite strict deterministic bounded-query hierarchy: `∀ k, P^{A[k]} ⊊ P^{A[k+1]}`.
3. Universal `co-NP^{A[1]}` separation from `NP^{A[k]}`: `∀ k, ∃ L ∈ co-NP^{A[1]}, L ∉ NP^{A[k]}`
   (hence `NP^{A[k]} ≠ co-NP^{A[k]}` for every `k ≥ 1`).
4. Universal `NP^{A[1]}` separation from `P^{A[k]}`: `∀ k, ∃ L ∈ NP^{A[1]}, L ∉ P^{A[k]}`
   (hence `P^{A[k]} ⊊ NP^{A[k]}` for every `k ≥ 1`). -/
theorem bgo89_det_vs_nondet_query_hierarchy :
    ∃ A : Oracle,
      (∀ k : Nat,
        (∀ L : Lang, InNPQuery A k L → InNPQuery A (k + 1) L) ∧
        (∃ L : Lang, InNPQuery A (k + 1) L ∧ ¬ InNPQuery A k L)) ∧
      (∀ k : Nat,
        (∀ L : Lang, InPQuery A k L → InPQuery A (k + 1) L) ∧
        (∃ L : Lang, InPQuery A (k + 1) L ∧ ¬ InPQuery A k L)) ∧
      (∀ k : Nat, ∃ L : Lang, InCoNPQuery A 1 L ∧ ¬ InNPQuery A k L) ∧
      (∀ k : Nat, 1 ≤ k → ∃ L : Lang, InCoNPQuery A k L ∧ ¬ InNPQuery A k L) ∧
      (∀ k : Nat, ∃ L : Lang, InNPQuery A 1 L ∧ ¬ InPQuery A k L) ∧
      (∀ k : Nat, 1 ≤ k →
        (∀ L : Lang, InPQuery A k L → InNPQuery A k L) ∧
        (∃ L : Lang, InNPQuery A k L ∧ ¬ InPQuery A k L)) := by
  refine ⟨diagOracle, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact ⟨fun _ hL => inNPQuery_mono (Nat.le_succ k) hL,
      ⟨oddTupleLang diagOracle (k + 1),
        oddTupleLang_in_npQuery diagOracle (k + 1),
        oddTupleLang_not_in_npQuery_diagOracle k⟩⟩
  · intro k
    exact ⟨fun _ hL => inPQuery_mono (Nat.le_succ k) hL,
      ⟨oddTupleLang diagOracle (k + 1),
        oddTupleLang_in_pQuery diagOracle (k + 1),
        fun hP => oddTupleLang_not_in_npQuery_diagOracle k (inPQuery_subset_inNPQuery hP)⟩⟩
  · intro k
    exact ⟨norListLang diagOracle, norListLang_in_coNPQuery_one diagOracle,
      norListLang_not_in_npQuery_diagOracle k⟩
  · intro k hk
    exact ⟨norListLang diagOracle,
      inCoNPQuery_mono hk (norListLang_in_coNPQuery_one diagOracle),
      norListLang_not_in_npQuery_diagOracle k⟩
  · intro k
    exact ⟨orListLang diagOracle, orListLang_in_npQuery_one diagOracle,
      orListLang_not_in_pQuery_diagOracle k⟩
  · intro k hk
    exact ⟨fun _ hL => inPQuery_subset_inNPQuery hL,
      ⟨orListLang diagOracle,
        inNPQuery_mono hk (orListLang_in_npQuery_one diagOracle),
        orListLang_not_in_pQuery_diagOracle k⟩⟩

end DiagConstruction

end PNP.BGO89
