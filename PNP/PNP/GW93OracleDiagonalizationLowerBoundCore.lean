/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Pairing
import PNP.GW93CircuitDescriptionsAndSigma2UpperCore

/-!
# Gavaldà–Watanabe (1993): Adaptive `Fᵢ`-Locking Oracle Diagonalization Lower Bounds

This module formalizes the unconditional oracle diagonalization lower bounds of Ricard Gavaldà and
Osamu Watanabe, *"On the Computational Complexity of Small Descriptions"*, *SIAM Journal on
Computing* **22**(6):1257–1275 (1993), `doi:10.1137/0222075` (preliminary version in *6th IEEE
Structure in Complexity Theory Conference*, 1991, pp. 89–101, `doi:10.1109/sct.1991.160247`).

## Main Components

1. **Adaptive oracle decision trees (`QueryTree`) and exact compilation of `OracleProg`.**
   Compiles every syntactic clocked `OracleProg` on a fixed input `w` into an equivalent finite
   adaptive decision tree `OracleProg.toTree P w` preserving both `eval` and chronological query
   lists `queries` under every oracle `O`.
2. **Finite-slice cardinality and pigeonhole (`exists_word_of_length_not_mem`).**
   Proves that whenever `F : List Word` has `F.length < 2 ^ n`, there exists `w* : Word` of
   exact length `n` with `w* ∉ F`.
3. **Query-by-query adaptive `Fᵢ`-locking induction (`lockTree`, `gw93_adaptive_fi_locking`).**
   For any base oracle `A₀`, stage length `n`, `NP^A` verifier `(V, wB)`, and adaptive oracle
   program `M`, constructs finite sets `S* ⊆ F* ⊆ {0, 1}^n` such that every oracle extending
   `(A₀, S*, F*)` drives `M` along the exact same computation path and yields the same output,
   while `F*.length` is bounded by the product of `M`'s realized query count and `V`'s query cost.
4. **Single-stage fooling (`gw93_single_stage_fooling`) and countable machine enumeration.**
   Turns the locked pair `(S*, F*)` plus any unlocked `w* ∈ {0, 1}^n \ F*` into a concrete slice
   `S_fool ∈ {S*, w* :: S*}` of size `≤ r · t + 1` fooling `M^{NP^A}(1^n)` against any target
   circuit-size bound `q`, and gives an explicit surjection from `Nat` onto all syntactic
   `FP^{NP^A}` specifications `(M, V, wB, q)`.
5. **Global simultaneous diagonalization and fixed-budget `InPPoly` sparse separation.**
   - `gw93_exists_sparse_ppoly_fooling_budget`: for every polynomial query/verifier budget `B`,
     constructs a single `((B.mul B).add (PolyBound.const 1))`-sparse oracle `A ∈ InPPoly` whose
     circuits cannot be computed by any `FP^{NP^A}` machine within budget `B` (for any output
     circuit-size bound `q`).
   - `gw93_exists_quasipoly_sparse_not_fp_np_findable`: constructs a single explicit oracle
     `diagOracle` with quasi-polynomial sparsity `|diagOracle^{=n}| ≤ n ^ (Nat.log 2 n + 1)` (and
     empty outside a super-exponentially separated tower of stage lengths) whose polynomial-size
     circuits cannot be computed by ANY `FP^{NP^{diagOracle}}` machine of any polynomial degree.
-/

namespace PNP.GW93

/-! ## Section 1: Adaptive Oracle Decision Trees and Compilation of `OracleProg` -/

/-- A finite adaptive decision tree issuing binary oracle queries and returning a `Word`. -/
inductive QueryTree : Type where
  -- Terminal output with no further oracle queries.
  | leaf (out : Word) : QueryTree
  -- Adaptive oracle query `q`, branching to `onFalse` on `false` and `onTrue` on `true`.
  | branch (q : Word) (onFalse onTrue : QueryTree) : QueryTree
  deriving DecidableEq, Repr

/-- Evaluates a `QueryTree` relative to oracle `O`. -/
def QueryTree.eval (O : Oracle) : QueryTree → Word
  | .leaf out => out
  | .branch q onFalse onTrue => if O q then onTrue.eval O else onFalse.eval O

/-- Chronological list of oracle queries issued by a `QueryTree` under oracle `O`. -/
def QueryTree.queries (O : Oracle) : QueryTree → List Word
  | .leaf _ => []
  | .branch q onFalse onTrue => q :: (if O q then onTrue.queries O else onFalse.queries O)

/-- Sequential continuation composition on adaptive `QueryTree`s. -/
def QueryTree.bind : QueryTree → (Word → QueryTree) → QueryTree
  | .leaf out, k => k out
  | .branch q onFalse onTrue, k => .branch q (onFalse.bind k) (onTrue.bind k)

/-- `QueryTree.bind` composes evaluation sequentially. -/
theorem QueryTree.eval_bind (O : Oracle) (t : QueryTree) (k : Word → QueryTree) :
    (t.bind k).eval O = (k (t.eval O)).eval O := by
  induction t with
  | leaf out => rfl
  | branch q tF tT ihF ihT =>
    simp only [QueryTree.bind, QueryTree.eval]
    cases O q <;> simp [ihF, ihT]

/-- `QueryTree.bind` concatenates realized chronological query lists. -/
theorem QueryTree.queries_bind (O : Oracle) (t : QueryTree) (k : Word → QueryTree) :
    (t.bind k).queries O = t.queries O ++ (k (t.eval O)).queries O := by
  induction t with
  | leaf out => rfl
  | branch q tF tT ihF ihT =>
    simp only [QueryTree.bind, QueryTree.queries, QueryTree.eval]
    cases O q <;> simp [ihF, ihT]

/-- Compiles `k` iterations of `stepTree` with read-only context `orig` and output clamp `clamp`. -/
def iterToTree (stepTree : Word → QueryTree) (orig : Word) (clamp : Nat) :
    Nat → Word → QueryTree
  | 0, acc => .leaf (acc.take clamp)
  | k + 1, acc =>
    (stepTree (pairWord orig (pairWord (unary k) acc))).bind fun u =>
      iterToTree stepTree orig clamp k (u.take clamp)

/-- Exact compilation of a syntactic `OracleProg` on fixed input `w` to an adaptive `QueryTree`. -/
def OracleProg.toTree : OracleProg → Word → QueryTree
  | .prim op, w => .leaf (op.eval w)
  | .comp p q, w => (q.toTree w).bind fun u => p.toTree u
  | .pair p q, w => (p.toTree w).bind fun a => (q.toTree w).bind fun b => .leaf (pairWord a b)
  | .ite c t e, w => (c.toTree w).bind fun b => if wordToBool b then t.toTree w else e.toTree w
  | .query p, w => (p.toTree w).bind fun q => .branch q (.leaf [false]) (.leaf [true])
  | .iter bound clamp init step, w =>
    (bound.toTree w).bind fun bw =>
      (clamp.toTree w).bind fun cw =>
        (init.toTree w).bind fun iw =>
          iterToTree step.toTree w cw.length bw.length iw

/-- Helper: `iterToTree` preserves `iterEval` and `iterQueries`. -/
theorem iterToTree_spec (O : Oracle) (step : OracleProg)
    (hstep : ∀ u, (step.toTree u).eval O = step.eval O u ∧
      (step.toTree u).queries O = step.queries O u)
    (orig : Word) (clamp : Nat) :
    ∀ (k : Nat) (acc : Word),
      (iterToTree step.toTree orig clamp k acc).eval O = iterEval (step.eval O) orig clamp k acc ∧
      (iterToTree step.toTree orig clamp k acc).queries O =
        iterQueries (step.eval O) (step.queries O) orig clamp k acc
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, acc => by
    have hs := hstep (pairWord orig (pairWord (unary k) acc))
    have ih := iterToTree_spec O step hstep orig clamp k
      ((step.eval O (pairWord orig (pairWord (unary k) acc))).take clamp)
    simp only [iterToTree, QueryTree.eval_bind, QueryTree.queries_bind, hs.1, hs.2,
      iterEval, iterQueries]
    exact ⟨ih.1, by rw [ih.2]⟩

/-- Compilation soundness: `P.toTree w` preserves both `eval` and `queries` under every oracle. -/
theorem OracleProg.toTree_spec (O : Oracle) (P : OracleProg) :
    ∀ w : Word, (P.toTree w).eval O = P.eval O w ∧ (P.toTree w).queries O = P.queries O w := by
  induction P with
  | prim _ => intro w; exact ⟨rfl, rfl⟩
  | comp p q ihp ihq =>
    intro w
    have hq := ihq w; have hp := ihp (q.eval O w)
    simp [OracleProg.toTree, QueryTree.eval_bind, QueryTree.queries_bind,
      hq.1, hq.2, hp.1, hp.2, OracleProg.eval, OracleProg.queries]
  | pair p q ihp ihq =>
    intro w
    have hp := ihp w; have hq := ihq w
    simp [OracleProg.toTree, QueryTree.eval_bind, QueryTree.queries_bind,
      QueryTree.eval, QueryTree.queries,
      hp.1, hp.2, hq.1, hq.2, OracleProg.eval, OracleProg.queries]
  | ite c t e ihc iht ihe =>
    intro w
    have hc := ihc w; have ht := iht w; have he := ihe w
    simp only [OracleProg.toTree, QueryTree.eval_bind, QueryTree.queries_bind,
      hc.1, hc.2, OracleProg.eval, OracleProg.queries]
    split_ifs
    · exact ⟨ht.1, by rw [ht.2]⟩
    · exact ⟨he.1, by rw [he.2]⟩
  | query p ihp =>
    intro w
    have hp := ihp w
    simp only [OracleProg.toTree, QueryTree.eval_bind, QueryTree.queries_bind,
      QueryTree.eval, QueryTree.queries, hp.1, hp.2, OracleProg.eval, OracleProg.queries]
    cases O (p.eval O w) <;> simp
  | iter b c i s ihb ihc ihi ihs =>
    intro w
    have hb := ihb w; have hc := ihc w; have hi := ihi w
    have hit := iterToTree_spec O s ihs w (c.eval O w).length (b.eval O w).length (i.eval O w)
    simp only [OracleProg.toTree, QueryTree.eval_bind, QueryTree.queries_bind,
      hb.1, hb.2, hc.1, hc.2, hi.1, hi.2, OracleProg.eval, OracleProg.queries, List.append_assoc]
    exact ⟨hit.1, by rw [hit.2]⟩

/-! ## Section 2: Finite Hypercube Cardinality and Pigeonhole -/

/-- Exhaustive duplicate-free list of all `2 ^ n` binary words of exact length `n`. -/
def allWordsOfLen : Nat → List Word
  | 0 => [[]]
  | n + 1 => (allWordsOfLen n).map (false :: ·) ++ (allWordsOfLen n).map (true :: ·)

/-- `allWordsOfLen n` has exact length `2 ^ n`. -/
theorem allWordsOfLen_length (n : Nat) : (allWordsOfLen n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [allWordsOfLen, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

/-- Every word in `allWordsOfLen n` has length `n`. -/
theorem allWordsOfLen_mem_len (n : Nat) : ∀ w ∈ allWordsOfLen n, w.length = n := by
  induction n with
  | zero => intro w hw; simp [allWordsOfLen] at hw; simp [hw]
  | succ k ih =>
    intro w hw
    simp only [allWordsOfLen, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;> simp [ih u hu]

/-- `allWordsOfLen n` has no duplicate words. -/
theorem allWordsOfLen_nodup (n : Nat) : (allWordsOfLen n).Nodup := by
  induction n with
  | zero => simp [allWordsOfLen]
  | succ k ih =>
    simp only [allWordsOfLen, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => List.cons.inj h |>.2),
      ih.map (fun _ _ h => List.cons.inj h |>.2), fun a ha b hb heq => ?_⟩
    rcases List.mem_map.1 ha with ⟨u, _, rfl⟩
    rcases List.mem_map.1 hb with ⟨v, _, rfl⟩
    cases heq

/-- Pigeonhole on `{0, 1}^n`: any list `F` of fewer than `2 ^ n` words misses some length-`n` word. -/
theorem exists_word_of_length_not_mem (n : Nat) (F : List Word) (hF : F.length < 2 ^ n) :
    ∃ w : Word, w.length = n ∧ w ∉ F := by
  classical
  have hall_card : (allWordsOfLen n).toFinset.card = 2 ^ n := by
    rw [List.toFinset_card_of_nodup (allWordsOfLen_nodup n), allWordsOfLen_length]
  have hF_card : F.toFinset.card < (allWordsOfLen n).toFinset.card := by
    have h1 := List.toFinset_card_le F
    omega
  obtain ⟨w, hw_all, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hF_card
  exact ⟨w, allWordsOfLen_mem_len n w (List.mem_toFinset.1 hw_all),
    fun hmem => hw_not (List.mem_toFinset.2 hmem)⟩

/-! ## Section 3: Query-by-Query Adaptive `Fᵢ`-Locking Induction -/

/-- Canonical `NP^A` oracle decided by verifier `V` with witness length bound `wBound`. -/
noncomputable def npOracle (V : OracleProg) (wBound : PolyBound) (A : Oracle) : Oracle :=
  fun x =>
    @decide (∃ y : Word, y.length ≤ wBound.eval x.length ∧ V.accepts A (pairWord x y) = true)
      (Classical.propDecidable _)

/-- Characterization of `npOracle V wBound A x = true`. -/
theorem npOracle_eq_true_iff (V : OracleProg) (wBound : PolyBound) (A : Oracle) (x : Word) :
    npOracle V wBound A x = true ↔
      ∃ y : Word, y.length ≤ wBound.eval x.length ∧ V.accepts A (pairWord x y) = true := by
  unfold npOracle
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Any `O` satisfying the `InNPRel A` specification with `(V, wBound)` equals `npOracle V wBound A`. -/
theorem eq_npOracle_of_spec {A O : Oracle} {V : OracleProg} {wBound : PolyBound}
    (hspec : ∀ x, O x = true ↔
      ∃ y : Word, y.length ≤ wBound.eval x.length ∧ V.accepts A (pairWord x y) = true) :
    O = npOracle V wBound A := by
  funext x
  cases hOx : O x with
  | true => exact ((npOracle_eq_true_iff V wBound A x).2 ((hspec x).1 hOx)).symm
  | false =>
    cases hNx : npOracle V wBound A x with
    | false => rfl
    | true =>
      have := (hspec x).2 ((npOracle_eq_true_iff V wBound A x).1 hNx)
      rw [hOx] at this; cases this

/-- Replaces length-`n` answers of base oracle `A₀` with membership in finite list `S`. -/
def sliceOracle (A₀ : Oracle) (n : Nat) (S : List Word) : Oracle :=
  fun x => if x.length = n then decide (x ∈ S) else A₀ x

/-- Off length `n`, `sliceOracle A₀ n S` equals `A₀`. -/
theorem sliceOracle_ne (A₀ : Oracle) (n : Nat) (S : List Word) {x : Word} (hx : x.length ≠ n) :
    sliceOracle A₀ n S x = A₀ x := by
  simp [sliceOracle, hx]

/-- On length `n`, `sliceOracle A₀ n S` equals `decide (x ∈ S)`. -/
theorem sliceOracle_eq (A₀ : Oracle) (n : Nat) (S : List Word) {x : Word} (hx : x.length = n) :
    sliceOracle A₀ n S x = decide (x ∈ S) := by
  simp [sliceOracle, hx]

/-- Well-formedness invariant on a locked partial slice `(S, F)` at length `n`. -/
def ValidSlice (n : Nat) (S F : List Word) : Prop :=
  (∀ u ∈ S, u.length = n) ∧ (∀ u ∈ F, u.length = n) ∧ (∀ u ∈ S, u ∈ F) ∧ S.length ≤ F.length

/-- Oracle `A` agrees with `A₀` off length `n` and with `(S, F)` on every frozen string in `F`. -/
def MatchesSlice (A₀ : Oracle) (n : Nat) (S F : List Word) (A : Oracle) : Prop :=
  (∀ u : Word, u.length ≠ n → A u = A₀ u) ∧ (∀ u ∈ F, A u = decide (u ∈ S))

/-- `sliceOracle A₀ n S` always matches `(S, F)` under `ValidSlice n S F`. -/
theorem matchesSlice_sliceOracle (A₀ : Oracle) (n : Nat) (S F : List Word)
    (hV : ValidSlice n S F) : MatchesSlice A₀ n S F (sliceOracle A₀ n S) :=
  ⟨fun _ hu => sliceOracle_ne A₀ n S hu, fun u hu => sliceOracle_eq A₀ n S (hV.2.1 u hu)⟩

/-- Adding an unfrozen word `w* ∉ F` of length `n` to `S` still matches `(S, F)`. -/
theorem matchesSlice_sliceOracle_cons (A₀ : Oracle) (n : Nat) (S F : List Word)
    (hV : ValidSlice n S F) {w : Word} (hw_not : w ∉ F) :
    MatchesSlice A₀ n S F (sliceOracle A₀ n (w :: S)) := by
  refine ⟨fun _ hu => sliceOracle_ne A₀ n (w :: S) hu, fun u hu => ?_⟩
  rw [sliceOracle_eq A₀ n (w :: S) (hV.2.1 u hu)]
  have hne : u ≠ w := fun heq => hw_not (heq ▸ hu)
  simp [hne]

/-- Result record of the adaptive `Fᵢ`-locking induction on a `QueryTree`. -/
structure LockResult where
  -- Positive length-`n` strings committed into the oracle slice.
  posSet : List Word
  -- Frozen length-`n` strings queried on locked accepting `NP` paths.
  frozenSet : List Word
  -- Locked output word produced by the decision tree on every consistent extension.
  outWord : Word

/-- Query-by-query adaptive `Fᵢ`-locking recursion over a `QueryTree`. At each branch `q`:
- if some oracle `A` matching `(S, F)` makes `npOracle V wB A q = true`, freeze all length-`n`
  queries of one accepting `V`-path into `(S', F')` and follow `onTrue`;
- otherwise keep `(S, F)` unchanged (`q` is permanently locked to `false`) and follow `onFalse`. -/
noncomputable def lockTree (A₀ : Oracle) (n : Nat) (V : OracleProg) (wB : PolyBound) :
    QueryTree → List Word → List Word → LockResult
  | .leaf out, S, F => ⟨S, F, out⟩
  | .branch q onFalse onTrue, S, F =>
    let P := ∃ A : Oracle, MatchesSlice A₀ n S F A ∧ npOracle V wB A q = true
    @dite LockResult P (Classical.propDecidable P)
      (fun hEx =>
        let A₁ := Classical.choose hEx
        let hA₁ := Classical.choose_spec hEx
        let hAcc := (npOracle_eq_true_iff V wB A₁ q).1 hA₁.2
        let y := Classical.choose hAcc
        let qs := (V.queries A₁ (pairWord q y)).filter (fun u => u.length == n)
        let S' := S ++ qs.filter (fun u => A₁ u)
        let F' := F ++ qs
        lockTree A₀ n V wB onTrue S' F')
      (fun _ => lockTree A₀ n V wB onFalse S F)

/-- **Core Adaptive `Fᵢ`-Locking Soundness Theorem (`gw93_adaptive_fi_locking`):**
For any `QueryTree` `T` and valid partial slice `(S, F)`, let `res := lockTree A₀ n V wB T S F`.
Then:
1. `ValidSlice n res.posSet res.frozenSet`,
2. Every oracle matching `(res.posSet, res.frozenSet)` also matches `(S, F)`,
3. Every oracle `A` matching `(res.posSet, res.frozenSet)` evaluates `T` to `res.outWord`,
4. For every oracle `A` matching `(res.posSet, res.frozenSet)` and every uniform per-query
   `V`-cost ceiling `stepCap` covering all queries of `T` under `npOracle V wB A`,
   `res.frozenSet.length ≤ F.length + (T.queries (npOracle V wB A)).length * stepCap`. -/
theorem gw93_adaptive_fi_locking (A₀ : Oracle) (n : Nat) (V : OracleProg) (wB : PolyBound) :
    ∀ (T : QueryTree) (S F : List Word), ValidSlice n S F →
      let res := lockTree A₀ n V wB T S F
      ValidSlice n res.posSet res.frozenSet ∧
      (∀ A, MatchesSlice A₀ n res.posSet res.frozenSet A → MatchesSlice A₀ n S F A) ∧
      (∀ A, MatchesSlice A₀ n res.posSet res.frozenSet A →
        T.eval (npOracle V wB A) = res.outWord) ∧
      (∀ (A : Oracle) (stepCap : Nat),
        MatchesSlice A₀ n res.posSet res.frozenSet A →
        (∀ q ∈ T.queries (npOracle V wB A), ∀ A' y,
          y.length ≤ wB.eval q.length → V.cost A' (pairWord q y) ≤ stepCap) →
        res.frozenSet.length ≤ F.length + (T.queries (npOracle V wB A)).length * stepCap)
  | .leaf out, S, F, hV => by
    exact ⟨hV, fun _ h => h, fun _ _ => rfl, fun _ _ _ _ => by simp [lockTree]⟩
  | .branch q onFalse onTrue, S, F, hV => by
    unfold lockTree
    dsimp only
    split_ifs with hEx
    · -- YES branch: freeze one accepting path of `V` on `A₁`
      set A₁ := Classical.choose hEx
      have hA₁ : MatchesSlice A₀ n S F A₁ ∧ npOracle V wB A₁ q = true := Classical.choose_spec hEx
      have hAcc := (npOracle_eq_true_iff V wB A₁ q).1 hA₁.2
      set y := Classical.choose hAcc
      have hy : y.length ≤ wB.eval q.length ∧ V.accepts A₁ (pairWord q y) = true :=
        Classical.choose_spec hAcc
      set qs := (V.queries A₁ (pairWord q y)).filter (fun u => u.length == n)
      set S' := S ++ qs.filter (fun u => A₁ u)
      set F' := F ++ qs
      have hqs_len : ∀ u ∈ qs, u.length = n := fun u hu => by simpa using (List.mem_filter.1 hu).2
      have hV' : ValidSlice n S' F' := by
        refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, ?_⟩
        · rcases List.mem_append.1 hu with hu | hu
          · exact hV.1 u hu
          · exact hqs_len u (List.mem_filter.1 hu).1
        · rcases List.mem_append.1 hu with hu | hu
          · exact hV.2.1 u hu
          · exact hqs_len u hu
        · rcases List.mem_append.1 hu with hu | hu
          · exact List.mem_append_left _ (hV.2.2.1 u hu)
          · exact List.mem_append_right _ (List.mem_filter.1 hu).1
        · simp only [S', F', List.length_append]
          have hfl : (qs.filter (fun u => A₁ u)).length ≤ qs.length := List.length_filter_le _ _
          have hsf := hV.2.2.2
          omega
      have hmem_F : ∀ u ∈ F, (u ∈ S' ↔ u ∈ S) := by
        intro u hu
        constructor
        · intro h
          rcases List.mem_append.1 h with h | h
          · exact h
          · have hA1u : A₁ u = true := (List.mem_filter.1 h).2
            rw [hA₁.1.2 u hu] at hA1u
            exact of_decide_eq_true hA1u
        · exact List.mem_append_left _
      have hmem_qs : ∀ u ∈ qs, decide (u ∈ S') = A₁ u := by
        intro u hu
        cases hA1u : A₁ u with
        | true =>
          have hIn : u ∈ S' := List.mem_append_right _ (List.mem_filter.2 ⟨hu, hA1u⟩)
          simp [hIn]
        | false =>
          have hNot : u ∉ S' := by
            intro hIn
            rcases List.mem_append.1 hIn with hS | hQ
            · have hF_u := hV.2.2.1 u hS
              have hEq := hA₁.1.2 u hF_u
              rw [hA1u] at hEq
              simp [hS] at hEq
            · have hT := (List.mem_filter.1 hQ).2
              rw [hA1u] at hT; cases hT
          simp [hNot]
      have hmono' : ∀ A, MatchesSlice A₀ n S' F' A → MatchesSlice A₀ n S F A := by
        intro A hM
        refine ⟨hM.1, fun u hu => ?_⟩
        rw [hM.2 u (List.mem_append_left _ hu)]
        exact decide_eq_decide.2 (hmem_F u hu)
      have hq_true : ∀ A, MatchesSlice A₀ n S' F' A → npOracle V wB A q = true := by
        intro A hM
        rw [npOracle_eq_true_iff]
        refine ⟨y, hy.1, ?_⟩
        have hcongr := V.congr_queries A₁ A (pairWord q y) (fun u hu => by
          by_cases hun : u.length = n
          · have hu_qs : u ∈ qs := List.mem_filter.2 ⟨hu, by simp [hun]⟩
            rw [hM.2 u (List.mem_append_right _ hu_qs), hmem_qs u hu_qs]
          · rw [hA₁.1.1 u hun, hM.1 u hun])
        have hacc : V.accepts A₁ (pairWord q y) = V.accepts A (pairWord q y) := by
          unfold OracleProg.accepts; rw [hcongr.1]
        rw [← hacc, hy.2]
      have ⟨hresV, hresMono, hresEval, hresCard⟩ :=
        gw93_adaptive_fi_locking A₀ n V wB onTrue S' F' hV'
      refine ⟨hresV, fun A hM => hmono' A (hresMono A hM), fun A hM => ?_, fun A cap hM hcap => ?_⟩
      · have hqt := hq_true A (hresMono A hM)
        simp only [QueryTree.eval, hqt, ↓reduceIte]
        exact hresEval A hM
      · have hqt := hq_true A (hresMono A hM)
        have hQeq : (QueryTree.branch q onFalse onTrue).queries (npOracle V wB A) =
            q :: onTrue.queries (npOracle V wB A) := by simp [QueryTree.queries, hqt]
        rw [hQeq] at hcap ⊢
        have hcap_q : V.cost A₁ (pairWord q y) ≤ cap := hcap q (List.mem_cons_self ..) A₁ y hy.1
        have hcap_tail : ∀ q' ∈ onTrue.queries (npOracle V wB A), ∀ A' y',
            y'.length ≤ wB.eval q'.length → V.cost A' (pairWord q' y') ≤ cap :=
          fun q' hq' => hcap q' (List.mem_cons_of_mem q hq')
        have hcard_tail := hresCard A cap hM hcap_tail
        have hqs_cap : qs.length ≤ cap :=
          le_trans (List.length_filter_le _ _)
            (le_trans (V.queries_le_cost A₁ (pairWord q y)).1 hcap_q)
        have hF'_len : F'.length ≤ F.length + cap := by
          simp only [F', List.length_append]; omega
        simp only [List.length_cons]
        have hmul : ((onTrue.queries (npOracle V wB A)).length + 1) * cap =
            cap + (onTrue.queries (npOracle V wB A)).length * cap := by ring
        omega
    · -- NO branch: no consistent extension makes `q` true, so `q` is permanently locked `false`
      have hq_false : ∀ A, MatchesSlice A₀ n S F A → npOracle V wB A q = false := by
        intro A hM
        cases h : npOracle V wB A q with
        | false => rfl
        | true => exact absurd ⟨A, hM, h⟩ hEx
      have ⟨hresV, hresMono, hresEval, hresCard⟩ :=
        gw93_adaptive_fi_locking A₀ n V wB onFalse S F hV
      refine ⟨hresV, hresMono, fun A hM => ?_, fun A cap hM hcap => ?_⟩
      · have hqf := hq_false A (hresMono A hM)
        simp only [QueryTree.eval, hqf, Bool.false_eq_true, ↓reduceIte]
        exact hresEval A hM
      · have hqf := hq_false A (hresMono A hM)
        have hQeq : (QueryTree.branch q onFalse onTrue).queries (npOracle V wB A) =
            q :: onFalse.queries (npOracle V wB A) := by simp [QueryTree.queries, hqf]
        rw [hQeq] at hcap ⊢
        have hcap_tail : ∀ q' ∈ onFalse.queries (npOracle V wB A), ∀ A' y',
            y'.length ≤ wB.eval q'.length → V.cost A' (pairWord q' y') ≤ cap :=
          fun q' hq' => hcap q' (List.mem_cons_of_mem q hq')
        have hcard_tail := hresCard A cap hM hcap_tail
        simp only [List.length_cons]
        have hmul : (onFalse.queries (npOracle V wB A)).length * cap ≤
            ((onFalse.queries (npOracle V wB A)).length + 1) * cap :=
          Nat.mul_le_mul_right cap (Nat.le_succ _)
        omega

/-! ## Section 4: Single-Stage Fooling of Any `FP^{NP^A}` Machine -/

/-- Canonical oracle-independent polynomial cost bound for an `OracleProg`. -/
noncomputable def progCostBound (P : OracleProg) : PolyBound :=
  (P.exists_poly_cost).choose

/-- Soundness of `progCostBound`. -/
theorem progCostBound_spec (P : OracleProg) (O : Oracle) (w : Word) :
    P.cost O w ≤ (progCostBound P).eval w.length :=
  (P.exists_poly_cost).choose_spec O w

/-- Canonical oracle-independent polynomial pair-cost bound for an `OracleProg`. -/
noncomputable def progPairCostBound (P : OracleProg) : PolyBound :=
  (P.exists_poly_cost_pair2).choose

/-- Soundness of `progPairCostBound`. -/
theorem progPairCostBound_spec (P : OracleProg) (O : Oracle) (x y : Word) :
    P.cost O (pairWord x y) ≤ (progPairCostBound P).eval (x.length + y.length) :=
  (P.exists_poly_cost_pair2).choose_spec O x y

/-- Maximum length of any `A`-query inspected during `M^{npOracle V wB A}(unary n)`. -/
noncomputable def stageQueryLenBound (M V : OracleProg) (wB : PolyBound) : PolyBound :=
  let rB := progCostBound M
  let tV := progPairCostBound V
  (PolyBound.linear 1).add (tV.comp (rB.add (wB.comp rB)))

/-- Upper bound on the number of length-`n` strings frozen by `lockTree` for `(M, V, wB)` on `1^n`. -/
noncomputable def stageFreezeBound (M V : OracleProg) (wB : PolyBound) : PolyBound :=
  (progCostBound M).mul (stageQueryLenBound M V wB)

/-- Cost ceiling lemma for `stageQueryLenBound M V wB`: bounds `n` and every `V.cost A' (pairWord q y)`
with `q.length ≤ (progCostBound M).eval n` and `y.length ≤ wB.eval q.length`. -/
theorem stageQueryLenBound_ge (M V : OracleProg) (wB : PolyBound) (n : Nat) :
    n ≤ (stageQueryLenBound M V wB).eval n ∧
    ∀ (A' : Oracle) (q y : Word),
      q.length ≤ (progCostBound M).eval n →
      y.length ≤ wB.eval q.length →
      V.cost A' (pairWord q y) ≤ (stageQueryLenBound M V wB).eval n := by
  set rB := progCostBound M
  set tV := progPairCostBound V
  have hadd_top := PolyBound.add_le (PolyBound.linear 1) (tV.comp (rB.add (wB.comp rB))) n
  have hlin := PolyBound.le_linear n
  refine ⟨by dsimp only [stageQueryLenBound, rB, tV] at hadd_top ⊢; omega, fun A' q y hq hy => ?_⟩
  have hy_r : y.length ≤ (wB.comp rB).eval n :=
    le_trans hy (le_trans (wB.mono hq) (PolyBound.comp_le wB rB n))
  have hsum : q.length + y.length ≤ (rB.add (wB.comp rB)).eval n := by
    have ha := PolyBound.add_le rB (wB.comp rB) n; omega
  have htV : V.cost A' (pairWord q y) ≤ (tV.comp (rB.add (wB.comp rB))).eval n :=
    le_trans (progPairCostBound_spec V A' q y)
      (le_trans (tV.mono hsum) (PolyBound.comp_le tV (rB.add (wB.comp rB)) n))
  dsimp only [stageQueryLenBound, rB, tV] at hadd_top htV ⊢; omega

/-- Single-stage diagonalization slice selector: given base oracle `A₀`, stage length `n`,
candidate machine `(M, V, wB)`, and target circuit-size polynomial `qB`, selects a concrete finite
slice `S_fool : List Word` of length-`n` words. -/
noncomputable def singleStageSlice (A₀ : Oracle) (n : Nat)
    (M V : OracleProg) (wB qB : PolyBound) : List Word :=
  let res := lockTree A₀ n V wB (M.toTree (unary n)) [] []
  if hlt : res.frozenSet.length < 2 ^ n then
    let wStar := Classical.choose (exists_word_of_length_not_mem n res.frozenSet hlt)
    match decodeCircuit n (qB.eval n) res.outWord with
    | none => res.posSet
    | some C => if C.eval wStar then res.posSet else wStar :: res.posSet
  else []

/-- **Single-Stage Adaptive Fooling Theorem (`gw93_single_stage_fooling`):**
Suppose `A₀` is any base oracle, `(M, V, wB, qB)` is any `FP^{NP^A}` circuit-finder attempt,
and `n` satisfies `rCap * tCap < 2 ^ n` where `rCap` bounds `M`'s queries on `unary n` and
`tCap` bounds `V`'s cost on queries of `M`. Then `S := singleStageSlice A₀ n M V wB qB` satisfies:
1. Every word in `S` has length `n`,
2. `S.length ≤ rCap * tCap + 1`,
3. Under `A := sliceOracle A₀ n S`, `M.eval (npOracle V wB A) (unary n)` does NOT decode to a
   size-`qB.eval n` circuit deciding `A` on `{0, 1}^n`! -/
theorem gw93_single_stage_fooling (A₀ : Oracle) (n rCap tCap : Nat)
    (M V : OracleProg) (wB qB : PolyBound)
    (hSmall : rCap * tCap < 2 ^ n)
    (hR : ∀ A : Oracle, (M.queries (npOracle V wB A) (unary n)).length ≤ rCap)
    (hT : ∀ A : Oracle, ∀ q ∈ M.queries (npOracle V wB A) (unary n),
      ∀ A' y, y.length ≤ wB.eval q.length → V.cost A' (pairWord q y) ≤ tCap) :
    let S := singleStageSlice A₀ n M V wB qB
    (∀ u ∈ S, u.length = n) ∧
    S.length ≤ rCap * tCap + 1 ∧
    ¬ ∃ C : Circuit,
      decodeCircuit n (qB.eval n) (M.eval (npOracle V wB (sliceOracle A₀ n S)) (unary n)) = some C ∧
      ∀ x : Word, x.length = n → C.eval x = sliceOracle A₀ n S x := by
  set T := M.toTree (unary n)
  set res := lockTree A₀ n V wB T [] []
  have hV0 : ValidSlice n [] [] := ⟨by simp, by simp, by simp, le_rfl⟩
  have ⟨hresV, _, hresEval, hresCard⟩ := gw93_adaptive_fi_locking A₀ n V wB T [] [] hV0
  have hA1_match : MatchesSlice A₀ n res.posSet res.frozenSet (sliceOracle A₀ n res.posSet) :=
    matchesSlice_sliceOracle A₀ n res.posSet res.frozenSet hresV
  have hT_q1 : T.queries (npOracle V wB (sliceOracle A₀ n res.posSet)) =
      M.queries (npOracle V wB (sliceOracle A₀ n res.posSet)) (unary n) :=
    (M.toTree_spec _ (unary n)).2
  have hF_le : res.frozenSet.length ≤ rCap * tCap := by
    have hc := hresCard (sliceOracle A₀ n res.posSet) tCap hA1_match
      (fun q hq => hT (sliceOracle A₀ n res.posSet) q (by rwa [← hT_q1]))
    have hq_le : (T.queries (npOracle V wB (sliceOracle A₀ n res.posSet))).length ≤ rCap := by
      rw [hT_q1]; exact hR _
    have hmul := Nat.mul_le_mul_right tCap hq_le
    simp only [List.length_nil, zero_add] at hc
    exact le_trans hc hmul
  have hlt : res.frozenSet.length < 2 ^ n := lt_of_le_of_lt hF_le hSmall
  have hexW := exists_word_of_length_not_mem n res.frozenSet hlt
  set wStar := Classical.choose hexW
  have hwStar : wStar.length = n ∧ wStar ∉ res.frozenSet := Classical.choose_spec hexW
  have hA2_match : MatchesSlice A₀ n res.posSet res.frozenSet
      (sliceOracle A₀ n (wStar :: res.posSet)) :=
    matchesSlice_sliceOracle_cons A₀ n res.posSet res.frozenSet hresV hwStar.2
  have hM_eval1 : M.eval (npOracle V wB (sliceOracle A₀ n res.posSet)) (unary n) = res.outWord := by
    rw [← (M.toTree_spec _ (unary n)).1]; exact hresEval _ hA1_match
  have hM_eval2 : M.eval (npOracle V wB (sliceOracle A₀ n (wStar :: res.posSet))) (unary n) =
      res.outWord := by
    rw [← (M.toTree_spec _ (unary n)).1]; exact hresEval _ hA2_match
  have hS_def : singleStageSlice A₀ n M V wB qB =
      match decodeCircuit n (qB.eval n) res.outWord with
      | none => res.posSet
      | some C => if C.eval wStar then res.posSet else wStar :: res.posSet := by
    unfold singleStageSlice
    exact dite_eq_left_of_eq_true (eq_true hlt)
  rw [hS_def]
  have hpos_le : res.posSet.length ≤ rCap * tCap := le_trans hresV.2.2.2 hF_le
  cases hdec : decodeCircuit n (qB.eval n) res.outWord with
  | none =>
    dsimp only
    refine ⟨hresV.1, by omega, ?_⟩
    rintro ⟨C, hC, _⟩
    rw [hM_eval1, hdec] at hC; cases hC
  | some C₀ =>
    dsimp only
    cases hCw : C₀.eval wStar with
    | true =>
      simp only [↓reduceIte]
      refine ⟨hresV.1, by omega, ?_⟩
      rintro ⟨C, hC, hEq⟩
      rw [hM_eval1, hdec] at hC
      injection hC with hCEq; subst hCEq
      have hbad := hEq wStar hwStar.1
      rw [hCw, sliceOracle_eq A₀ n res.posSet hwStar.1] at hbad
      have hnot_pos : wStar ∉ res.posSet := fun hp => hwStar.2 (hresV.2.2.1 wStar hp)
      simp [hnot_pos] at hbad
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun u hu => ?_, by simp; omega, ?_⟩
      · rcases List.mem_cons.1 hu with rfl | hu
        · exact hwStar.1
        · exact hresV.1 u hu
      · rintro ⟨C, hC, hEq⟩
        rw [hM_eval2, hdec] at hC
        injection hC with hCEq; subst hCEq
        have hbad := hEq wStar hwStar.1
        rw [hCw, sliceOracle_eq A₀ n (wStar :: res.posSet) hwStar.1] at hbad
        simp at hbad

/-- **Single-Machine Sparse `InPPoly` Fooling Corollary (`gw93_single_machine_sparse_ppoly_fooling`):**
For EVERY fixed `FP^{NP^A}` machine `(M, V, wB)` and EVERY circuit-size bound `qB`, there exists
a concrete polynomially sparse oracle `A ∈ InPPoly` (active at a single stage length `n` with
`≤ (stageFreezeBound M V wB).eval n + 1` strings) on which `M^{npOracle V wB A}` fails to find
size-`qB` circuits for `A`. -/
theorem gw93_single_machine_sparse_ppoly_fooling (M V : OracleProg) (wB qB : PolyBound) :
    ∃ A : Oracle, IsSparse A ((stageFreezeBound M V wB).add (PolyBound.const 1)) ∧ InPPoly A ∧
      ¬ FindsCircuitsFor (M.eval (npOracle V wB A)) A qB := by
  obtain ⟨N, hN⟩ := (stageFreezeBound M V wB).eventually_lt_two_pow
  have hlt : (progCostBound M).eval N * (stageQueryLenBound M V wB).eval N < 2 ^ N :=
    lt_of_le_of_lt (PolyBound.mul_le (progCostBound M) (stageQueryLenBound M V wB) N) (hN N le_rfl)
  have hR : ∀ A : Oracle, (M.queries (npOracle V wB A) (unary N)).length ≤ (progCostBound M).eval N :=
    fun A => le_trans (M.queries_le_cost _ (unary N)).1 (by simpa using progCostBound_spec M _ (unary N))
  have hT : ∀ A : Oracle, ∀ q ∈ M.queries (npOracle V wB A) (unary N),
      ∀ A' y, y.length ≤ wB.eval q.length →
        V.cost A' (pairWord q y) ≤ (stageQueryLenBound M V wB).eval N := by
    intro A q hq A' y hy
    have hq_le : q.length ≤ (progCostBound M).eval N :=
      le_trans ((M.queries_le_cost _ (unary N)).2 q hq)
        (by simpa using progCostBound_spec M _ (unary N))
    exact (stageQueryLenBound_ge M V wB N).2 A' q y hq_le hy
  set S := singleStageSlice emptyOracle N M V wB qB
  have ⟨hS_len, hS_card, hS_fool⟩ :=
    gw93_single_stage_fooling emptyOracle N _ _ M V wB qB hlt hR hT
  let A := sliceOracle emptyOracle N S
  have hSp : IsSparse A ((stageFreezeBound M V wB).add (PolyBound.const 1)) := by
    intro k
    by_cases hk : k = N
    · subst hk
      refine ⟨S, ?_, hS_len, fun x hx => by simp [A, sliceOracle_eq _ _ _ hx]⟩
      have hmul := PolyBound.mul_le (progCostBound M) (stageQueryLenBound M V wB) k
      have hadd := PolyBound.add_le (stageFreezeBound M V wB) (PolyBound.const 1) k
      have hc1 := PolyBound.le_const 1 k
      dsimp only [stageFreezeBound, S] at hadd ⊢; omega
    · exact ⟨[], Nat.zero_le _, (fun _ h => by cases h),
        fun x hx => by simp [A, sliceOracle_ne emptyOracle N S (by omega : x.length ≠ N), emptyOracle]⟩
  refine ⟨A, hSp, isSparse_inPPoly hSp, fun hFinds => ?_⟩
  obtain ⟨C, hdec, _, _, hC⟩ := hFinds N
  exact hS_fool ⟨C, hdec, hC⟩

/-! ## Section 5: Countable Enumeration of Syntactic `FP^{NP^A}` Specifications -/

/-- A syntactic specification of an `FP^{NP^A}` circuit finder `(M, V, wB, qB)`. -/
structure FinderSpec where
  -- Outer polynomial-time oracle program querying the `NP^A` oracle.
  machine : OracleProg
  -- Inner `NP^A` verifier program querying `A`.
  verifier : OracleProg
  -- Witness-length polynomial bound for `verifier`.
  witnessBound : PolyBound
  -- Target output circuit-size polynomial bound.
  circSizeBound : PolyBound
  deriving DecidableEq, Repr

/-- Cantor pairing surjection helper: decodes a natural number into a `Word`. -/
def decodeWordNat (k : Nat) : Word :=
  let len := (Nat.unpair k).1
  let bits := (Nat.unpair k).2
  natToBitsFixed len bits

/-- Surjectivity of `decodeWordNat`. -/
theorem decodeWordNat_surj (w : Word) : ∃ k : Nat, decodeWordNat k = w := by
  refine ⟨Nat.pair w.length (bitsToNat w), ?_⟩
  unfold decodeWordNat
  simp only [Nat.unpair_pair]
  have h : ∀ u : Word, natToBitsFixed u.length (bitsToNat u) = u := by
    intro u
    induction u with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.length_cons, bitsToNat, natToBitsFixed]
      cases b
      · simp [ih]
      · have hmod : (1 + 2 * bitsToNat bs) % 2 = 1 := by omega
        have hdiv : (1 + 2 * bitsToNat bs) / 2 = bitsToNat bs := by omega
        simp [hmod, hdiv, ih]
  exact h w

/-- Decodes a natural number into a `PolyBound`. -/
def decodePolyNat (k : Nat) : PolyBound :=
  let p := Nat.unpair k
  ⟨p.1, p.2⟩

/-- Surjectivity of `decodePolyNat`. -/
theorem decodePolyNat_surj (p : PolyBound) : ∃ k : Nat, decodePolyNat k = p :=
  ⟨Nat.pair p.c p.d, by simp [decodePolyNat]⟩

/-- Decodes a natural number into a `PrimOp`. -/
def decodePrimOpNat (k : Nat) : PrimOp :=
  let p := Nat.unpair k
  match p.1 with
  | 0 => .id
  | 1 => .const (decodeWordNat p.2)
  | 2 => .fst
  | 3 => .snd
  | 4 => .appPair
  | 5 => .eqPair
  | 6 => .lenEqPair
  | 7 => .lenLePair
  | 8 => .polyU (decodePolyNat p.2)
  | 9 => .circEncLenU
  | 10 => .validCirc
  | 11 => .evalCirc
  | 12 => .evalCircTable
  | 13 => .inList
  | _ => .listCircEnc

/-- Surjectivity of `decodePrimOpNat`. -/
theorem decodePrimOpNat_surj (op : PrimOp) : ∃ k : Nat, decodePrimOpNat k = op := by
  cases op with
  | id => exact ⟨Nat.pair 0 0, by simp [decodePrimOpNat]⟩
  | const c =>
    obtain ⟨m, hm⟩ := decodeWordNat_surj c
    exact ⟨Nat.pair 1 m, by simp [decodePrimOpNat, hm]⟩
  | fst => exact ⟨Nat.pair 2 0, by simp [decodePrimOpNat]⟩
  | snd => exact ⟨Nat.pair 3 0, by simp [decodePrimOpNat]⟩
  | appPair => exact ⟨Nat.pair 4 0, by simp [decodePrimOpNat]⟩
  | eqPair => exact ⟨Nat.pair 5 0, by simp [decodePrimOpNat]⟩
  | lenEqPair => exact ⟨Nat.pair 6 0, by simp [decodePrimOpNat]⟩
  | lenLePair => exact ⟨Nat.pair 7 0, by simp [decodePrimOpNat]⟩
  | polyU b =>
    obtain ⟨m, hm⟩ := decodePolyNat_surj b
    exact ⟨Nat.pair 8 m, by simp [decodePrimOpNat, hm]⟩
  | circEncLenU => exact ⟨Nat.pair 9 0, by simp [decodePrimOpNat]⟩
  | validCirc => exact ⟨Nat.pair 10 0, by simp [decodePrimOpNat]⟩
  | evalCirc => exact ⟨Nat.pair 11 0, by simp [decodePrimOpNat]⟩
  | evalCircTable => exact ⟨Nat.pair 12 0, by simp [decodePrimOpNat]⟩
  | inList => exact ⟨Nat.pair 13 0, by simp [decodePrimOpNat]⟩
  | listCircEnc => exact ⟨Nat.pair 14 0, by simp [decodePrimOpNat]⟩

/-- Fuel-bounded surjection from `Nat` onto `OracleProg` (using `Nat.unpair`). -/
def decodeOracleProgAux : Nat → Nat → OracleProg
  | 0, k => .prim (decodePrimOpNat k)
  | fuel + 1, k =>
    let p := Nat.unpair k
    match p.1 % 6 with
    | 0 => .prim (decodePrimOpNat p.2)
    | 1 =>
      let q := Nat.unpair p.2
      .comp (decodeOracleProgAux fuel q.1) (decodeOracleProgAux fuel q.2)
    | 2 =>
      let q := Nat.unpair p.2
      .pair (decodeOracleProgAux fuel q.1) (decodeOracleProgAux fuel q.2)
    | 3 =>
      let q := Nat.unpair p.2
      let r := Nat.unpair q.2
      .ite (decodeOracleProgAux fuel q.1) (decodeOracleProgAux fuel r.1)
        (decodeOracleProgAux fuel r.2)
    | 4 => .query (decodeOracleProgAux fuel p.2)
    | _ =>
      let q := Nat.unpair p.2
      let r := Nat.unpair q.2
      let s := Nat.unpair r.2
      .iter (decodeOracleProgAux fuel q.1) (decodeOracleProgAux fuel r.1)
        (decodeOracleProgAux fuel s.1) (decodeOracleProgAux fuel s.2)

/-- Syntax depth of an `OracleProg`. -/
def OracleProg.astDepth : OracleProg → Nat
  | .prim _ => 0
  | .comp p q => max p.astDepth q.astDepth + 1
  | .pair p q => max p.astDepth q.astDepth + 1
  | .ite c t e => max c.astDepth (max t.astDepth e.astDepth) + 1
  | .query p => p.astDepth + 1
  | .iter b c i s => max b.astDepth (max c.astDepth (max i.astDepth s.astDepth)) + 1

/-- Every `OracleProg` is hit by `decodeOracleProgAux fuel` whenever `P.astDepth ≤ fuel`. -/
theorem decodeOracleProgAux_surj (P : OracleProg) :
    ∀ fuel, P.astDepth ≤ fuel → ∃ k : Nat, decodeOracleProgAux fuel k = P := by
  induction P with
  | prim op =>
    intro fuel _
    obtain ⟨m, hm⟩ := decodePrimOpNat_surj op
    cases fuel with
    | zero => exact ⟨m, by simp [decodeOracleProgAux, hm]⟩
    | succ f => exact ⟨Nat.pair 0 m, by simp [decodeOracleProgAux, hm]⟩
  | comp p q ihp ihq =>
    intro fuel hf
    cases fuel with
    | zero => simp [OracleProg.astDepth] at hf
    | succ f =>
      simp only [OracleProg.astDepth] at hf
      obtain ⟨kp, hkp⟩ := ihp f (by omega)
      obtain ⟨kq, hkq⟩ := ihq f (by omega)
      exact ⟨Nat.pair 1 (Nat.pair kp kq), by simp [decodeOracleProgAux, hkp, hkq]⟩
  | pair p q ihp ihq =>
    intro fuel hf
    cases fuel with
    | zero => simp [OracleProg.astDepth] at hf
    | succ f =>
      simp only [OracleProg.astDepth] at hf
      obtain ⟨kp, hkp⟩ := ihp f (by omega)
      obtain ⟨kq, hkq⟩ := ihq f (by omega)
      exact ⟨Nat.pair 2 (Nat.pair kp kq), by simp [decodeOracleProgAux, hkp, hkq]⟩
  | ite c t e ihc iht ihe =>
    intro fuel hf
    cases fuel with
    | zero => simp [OracleProg.astDepth] at hf
    | succ f =>
      simp only [OracleProg.astDepth] at hf
      obtain ⟨kc, hkc⟩ := ihc f (by omega)
      obtain ⟨kt, hkt⟩ := iht f (by omega)
      obtain ⟨ke, hke⟩ := ihe f (by omega)
      exact ⟨Nat.pair 3 (Nat.pair kc (Nat.pair kt ke)), by simp [decodeOracleProgAux, hkc, hkt, hke]⟩
  | query p ihp =>
    intro fuel hf
    cases fuel with
    | zero => simp [OracleProg.astDepth] at hf
    | succ f =>
      simp only [OracleProg.astDepth] at hf
      obtain ⟨kp, hkp⟩ := ihp f (by omega)
      exact ⟨Nat.pair 4 kp, by simp [decodeOracleProgAux, hkp]⟩
  | iter b c i s ihb ihc ihi ihs =>
    intro fuel hf
    cases fuel with
    | zero => simp [OracleProg.astDepth] at hf
    | succ f =>
      simp only [OracleProg.astDepth] at hf
      obtain ⟨kb, hkb⟩ := ihb f (by omega)
      obtain ⟨kc, hkc⟩ := ihc f (by omega)
      obtain ⟨ki, hki⟩ := ihi f (by omega)
      obtain ⟨ks, hks⟩ := ihs f (by omega)
      exact ⟨Nat.pair 5 (Nat.pair kb (Nat.pair kc (Nat.pair ki ks))),
        by simp [decodeOracleProgAux, hkb, hkc, hki, hks]⟩

/-- Surjection from `Nat` onto `OracleProg`. -/
def decodeOracleProgNat (k : Nat) : OracleProg :=
  let p := Nat.unpair k
  decodeOracleProgAux p.1 p.2

/-- Surjectivity of `decodeOracleProgNat`. -/
theorem decodeOracleProgNat_surj (P : OracleProg) : ∃ k : Nat, decodeOracleProgNat k = P := by
  obtain ⟨m, hm⟩ := decodeOracleProgAux_surj P P.astDepth le_rfl
  exact ⟨Nat.pair P.astDepth m, by simp [decodeOracleProgNat, hm]⟩

/-- Explicit countable enumeration of all syntactic `FinderSpec`s. -/
def enumFinderSpec (k : Nat) : FinderSpec :=
  let a := Nat.unpair k
  let b := Nat.unpair a.2
  let c := Nat.unpair b.2
  ⟨decodeOracleProgNat a.1, decodeOracleProgNat b.1, decodePolyNat c.1, decodePolyNat c.2⟩

/-- Every syntactic `FinderSpec` appears at some index `k` of `enumFinderSpec`. -/
theorem enumFinderSpec_surj (sp : FinderSpec) : ∃ k : Nat, enumFinderSpec k = sp := by
  obtain ⟨k1, h1⟩ := decodeOracleProgNat_surj sp.machine
  obtain ⟨k2, h2⟩ := decodeOracleProgNat_surj sp.verifier
  obtain ⟨k3, h3⟩ := decodePolyNat_surj sp.witnessBound
  obtain ⟨k4, h4⟩ := decodePolyNat_surj sp.circSizeBound
  exact ⟨Nat.pair k1 (Nat.pair k2 (Nat.pair k3 k4)), by simp [enumFinderSpec, h1, h2, h3, h4]⟩

/-! ## Section 6: Global Diagonalization and Fixed-Budget `InPPoly` Separation -/

/-- Threshold stage length for `FinderSpec` `sp` ensuring both `stageFreezeBound < 2 ^ n` and
`stageFreezeBound + 1 ≤ n ^ (Nat.log 2 n + 1)`. -/
noncomputable def specThreshold (sp : FinderSpec) : Nat :=
  let fb := stageFreezeBound sp.machine sp.verifier sp.witnessBound
  max (fb.eventually_lt_two_pow).choose (fb.eventually_le_quasipoly).choose

/-- Soundness of `specThreshold`. -/
theorem specThreshold_spec (sp : FinderSpec) (n : Nat) (hn : specThreshold sp ≤ n) :
    (stageFreezeBound sp.machine sp.verifier sp.witnessBound).eval n < 2 ^ n ∧
    (stageFreezeBound sp.machine sp.verifier sp.witnessBound).eval n + 1 ≤
      n ^ (Nat.log 2 n + 1) := by
  set fb := stageFreezeBound sp.machine sp.verifier sp.witnessBound
  exact ⟨(fb.eventually_lt_two_pow).choose_spec n (le_trans (le_max_left _ _) hn),
    (fb.eventually_le_quasipoly).choose_spec n (le_trans (le_max_right _ _) hn)⟩

/-- Super-exponentially separated tower of stage lengths for global diagonalization. -/
noncomputable def diagStageLen : Nat → Nat
  | 0 => specThreshold (enumFinderSpec 0)
  | k + 1 =>
    let prev := diagStageLen k
    let spPrev := enumFinderSpec k
    let qMax := (stageQueryLenBound spPrev.machine spPrev.verifier spPrev.witnessBound).eval prev
    max (qMax + 1) (specThreshold (enumFinderSpec (k + 1)))

/-- `diagStageLen k` always meets `specThreshold (enumFinderSpec k)`. -/
theorem diagStageLen_ge_threshold (k : Nat) :
    specThreshold (enumFinderSpec k) ≤ diagStageLen k := by
  cases k with
  | zero => exact le_rfl
  | succ m => exact le_max_right _ _

/-- `diagStageLen (k + 1)` strictly exceeds the maximum query length of stage `k`. -/
theorem diagStageLen_succ_gt_query (k : Nat) :
    let sp := enumFinderSpec k
    (stageQueryLenBound sp.machine sp.verifier sp.witnessBound).eval (diagStageLen k) <
      diagStageLen (k + 1) := by
  dsimp only [diagStageLen]
  have h1 := le_max_left
    ((stageQueryLenBound (enumFinderSpec k).machine (enumFinderSpec k).verifier
      (enumFinderSpec k).witnessBound).eval (diagStageLen k) + 1)
    (specThreshold (enumFinderSpec (k + 1)))
  omega

/-- `diagStageLen` is strictly increasing. -/
theorem diagStageLen_strictMono : StrictMono diagStageLen := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have h1 := (stageQueryLenBound_ge (enumFinderSpec k).machine (enumFinderSpec k).verifier
    (enumFinderSpec k).witnessBound (diagStageLen k)).1
  have h2 := diagStageLen_succ_gt_query k
  omega

/-- Recursive construction of the diagonalization oracle prefix after stages `0, ..., k - 1`,
returning `(oracleBefore_k, slice_at_k)` via mutual recursion on `k`. -/
noncomputable def diagOracleUpTo : Nat → Oracle
  | 0 => emptyOracle
  | k + 1 =>
    let Aprev := diagOracleUpTo k
    let sp := enumFinderSpec k
    let n := diagStageLen k
    let S := singleStageSlice Aprev n sp.machine sp.verifier sp.witnessBound sp.circSizeBound
    sliceOracle Aprev n S

/-- The concrete length-`diagStageLen k` slice chosen at stage `k`. -/
noncomputable def diagStageSlice (k : Nat) : List Word :=
  let sp := enumFinderSpec k
  singleStageSlice (diagOracleUpTo k) (diagStageLen k)
    sp.machine sp.verifier sp.witnessBound sp.circSizeBound

/-- `diagOracleUpTo (k + 1)` equals `sliceOracle (diagOracleUpTo k) (diagStageLen k) (diagStageSlice k)`. -/
theorem diagOracleUpTo_succ (k : Nat) :
    diagOracleUpTo (k + 1) = sliceOracle (diagOracleUpTo k) (diagStageLen k) (diagStageSlice k) := rfl

/-- `diagOracleUpTo k` is `false` on every word of length `≥ diagStageLen k`. -/
theorem diagOracleUpTo_false_ge :
    ∀ (k : Nat) (x : Word), diagStageLen k ≤ x.length → diagOracleUpTo k x = false
  | 0, _, _ => rfl
  | k + 1, x, hx => by
    rw [diagOracleUpTo_succ]
    have hlt : diagStageLen k < diagStageLen (k + 1) := diagStageLen_strictMono (Nat.lt_succ_self k)
    rw [sliceOracle_ne _ _ _ (by omega : x.length ≠ diagStageLen k)]
    exact diagOracleUpTo_false_ge k x (by omega)

/-- `diagOracleUpTo` stabilizes on every word of length `< diagStageLen k`. -/
theorem diagOracleUpTo_stable (k : Nat) :
    ∀ (j : Nat), k ≤ j → ∀ (x : Word), x.length < diagStageLen k →
      diagOracleUpTo j x = diagOracleUpTo k x := by
  intro j hkj
  induction j with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; intro _ _; rfl
  | succ m ih =>
    intro x hx
    by_cases hkm : k ≤ m
    · rw [diagOracleUpTo_succ]
      have hle : diagStageLen k ≤ diagStageLen m := diagStageLen_strictMono.monotone hkm
      rw [sliceOracle_ne _ _ _ (by omega : x.length ≠ diagStageLen m)]
      exact ih hkm x hx
    · have heq : k = m + 1 := by omega
      subst heq; rfl

/-- The globally diagonalized oracle `diagOracle`: evaluates `diagOracleUpTo (k + 1)` once
`x.length < diagStageLen (k + 1)`. -/
noncomputable def diagOracle (x : Word) : Bool :=
  diagOracleUpTo (x.length + 1) x

/-- Because `k ≤ diagStageLen k`, `diagOracle` agrees with `diagOracleUpTo k` on all words of
length `< diagStageLen k`. -/
theorem diagStageLen_ge_self (k : Nat) : k ≤ diagStageLen k :=
  diagStageLen_strictMono.id_le k

/-- `diagOracle` agrees with `diagOracleUpTo k` on all words of length `< diagStageLen k`. -/
theorem diagOracle_eq_upTo (k : Nat) (x : Word) (hx : x.length < diagStageLen k) :
    diagOracle x = diagOracleUpTo k x := by
  unfold diagOracle
  by_cases h : k ≤ x.length + 1
  · exact diagOracleUpTo_stable k (x.length + 1) h x hx
  · have hlt : x.length + 1 ≤ k := by omega
    have hx' : x.length < diagStageLen (x.length + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (diagStageLen_ge_self (x.length + 1))
    exact (diagOracleUpTo_stable (x.length + 1) k hlt x hx').symm

/-- On any length `m` that is not in the range of `diagStageLen`, `diagOracle` is identically `false`. -/
theorem diagOracle_false_off_stage (x : Word) (hoff : ∀ k, x.length ≠ diagStageLen k) :
    diagOracle x = false := by
  unfold diagOracle
  have haux : ∀ k, (∀ j, j < k → x.length ≠ diagStageLen j) → diagOracleUpTo k x = false := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro hne
      rw [diagOracleUpTo_succ, sliceOracle_ne _ _ _ (hne m (Nat.lt_succ_self m))]
      exact ih (fun j hj => hne j (Nat.lt_succ_of_lt hj))
  exact haux (x.length + 1) (fun j _ => hoff j)

/-- Exact stage properties of `diagStageSlice k`. -/
theorem diagStageSlice_spec (k : Nat) :
    let sp := enumFinderSpec k
    let n := diagStageLen k
    (∀ u ∈ diagStageSlice k, u.length = n) ∧
    (diagStageSlice k).length ≤ n ^ (Nat.log 2 n + 1) ∧
    ¬ ∃ C : Circuit,
      decodeCircuit n (sp.circSizeBound.eval n)
        (sp.machine.eval (npOracle sp.verifier sp.witnessBound (diagOracleUpTo (k + 1))) (unary n)) =
          some C ∧
      ∀ x : Word, x.length = n → C.eval x = diagOracleUpTo (k + 1) x := by
  set sp := enumFinderSpec k
  set n := diagStageLen k
  have ⟨hlt_fb, hqp_fb⟩ := specThreshold_spec sp n (diagStageLen_ge_threshold k)
  set rCap := (progCostBound sp.machine).eval n
  set tCap := (stageQueryLenBound sp.machine sp.verifier sp.witnessBound).eval n
  have hmul : rCap * tCap ≤ (stageFreezeBound sp.machine sp.verifier sp.witnessBound).eval n :=
    PolyBound.mul_le (progCostBound sp.machine)
      (stageQueryLenBound sp.machine sp.verifier sp.witnessBound) n
  have hSmall : rCap * tCap < 2 ^ n := lt_of_le_of_lt hmul hlt_fb
  have hR : ∀ A : Oracle,
      (sp.machine.queries (npOracle sp.verifier sp.witnessBound A) (unary n)).length ≤ rCap :=
    fun A => le_trans (sp.machine.queries_le_cost _ (unary n)).1
      (by simpa using progCostBound_spec sp.machine _ (unary n))
  have hT : ∀ A : Oracle, ∀ q ∈ sp.machine.queries (npOracle sp.verifier sp.witnessBound A) (unary n),
      ∀ A' y, y.length ≤ sp.witnessBound.eval q.length →
        sp.verifier.cost A' (pairWord q y) ≤ tCap := by
    intro A q hq A' y hy
    have hq_le : q.length ≤ rCap :=
      le_trans ((sp.machine.queries_le_cost _ (unary n)).2 q hq)
        (by simpa using progCostBound_spec sp.machine _ (unary n))
    exact (stageQueryLenBound_ge sp.machine sp.verifier sp.witnessBound n).2 A' q y hq_le hy
  have ⟨hLen, hCard, hFool⟩ :=
    gw93_single_stage_fooling (diagOracleUpTo k) n rCap tCap
      sp.machine sp.verifier sp.witnessBound sp.circSizeBound hSmall hR hT
  refine ⟨hLen, ?_, hFool⟩
  change (singleStageSlice (diagOracleUpTo k) n
    sp.machine sp.verifier sp.witnessBound sp.circSizeBound).length ≤ n ^ (Nat.log 2 n + 1)
  omega

/-- **Flagship Global Diagonalization Theorem (`gw93_exists_quasipoly_sparse_not_fp_np_findable`):**
The explicit oracle `diagOracle` satisfies:
1. **Quasi-polynomial sparsity:** at every length `n`, `diagOracle^{=n}` contains at most
   `n ^ (Nat.log 2 n + 1)` words (and is empty whenever `n` is not a stage length `diagStageLen k`),
2. **Unconditional non-findability in `FP^{NP^{diagOracle}}`:** NO `FP^{NP^{diagOracle}}` function
   `f` computes polynomial-size circuits for `diagOracle` (for ANY circuit-size bound `qB`). -/
theorem gw93_exists_quasipoly_sparse_not_fp_np_findable :
    (∀ n : Nat, ∃ ws : List Word,
      ws.length ≤ n ^ (Nat.log 2 n + 1) ∧ (∀ w ∈ ws, w.length = n) ∧
      ∀ x : Word, x.length = n → (diagOracle x = true ↔ x ∈ ws)) ∧
    (∀ f : Word → Word, InFPSigma1Rel diagOracle f →
      ∀ qB : PolyBound, ¬ FindsCircuitsFor f diagOracle qB) := by
  constructor
  · intro n
    by_cases hst : ∃ k : Nat, n = diagStageLen k
    · obtain ⟨k, rfl⟩ := hst
      have ⟨hLen, hCard, _⟩ := diagStageSlice_spec k
      refine ⟨diagStageSlice k, hCard, hLen, fun x hx => ?_⟩
      have hx_lt : x.length < diagStageLen (k + 1) := by
        rw [hx]; exact diagStageLen_strictMono (Nat.lt_succ_self k)
      rw [diagOracle_eq_upTo (k + 1) x hx_lt, diagOracleUpTo_succ, sliceOracle_eq _ _ _ hx,
        decide_eq_true_iff]
    · push Not at hst
      refine ⟨[], Nat.zero_le _, (fun _ h => by cases h), fun x hx => ?_⟩
      have hoff : ∀ k, x.length ≠ diagStageLen k := fun k => by rw [hx]; exact hst k
      simp [diagOracle_false_off_stage x hoff]
  · intro f hf qB hFinds
    obtain ⟨O, ⟨V, wB, _, _, hO_spec⟩, ⟨M, _, hM_eval, _⟩⟩ := hf
    have hO_eq : O = npOracle V wB diagOracle := eq_npOracle_of_spec hO_spec
    subst hO_eq
    obtain ⟨k, hk⟩ := enumFinderSpec_surj ⟨M, V, wB, qB⟩
    have hspec := diagStageSlice_spec k
    rw [hk] at hspec
    set n := diagStageLen k
    have hqMax_lt : (stageQueryLenBound M V wB).eval n < diagStageLen (k + 1) := by
      have h := diagStageLen_succ_gt_query k
      rwa [hk] at h
    -- Prove `M.eval (npOracle V wB diagOracle) (unary n) = M.eval (npOracle V wB (diagOracleUpTo (k+1))) (unary n)`.
    have hNP_agree : ∀ q ∈ M.queries (npOracle V wB (diagOracleUpTo (k + 1))) (unary n),
        npOracle V wB (diagOracleUpTo (k + 1)) q = npOracle V wB diagOracle q := by
      intro q hq
      have hq_le : q.length ≤ (progCostBound M).eval n :=
        le_trans ((M.queries_le_cost _ (unary n)).2 q hq)
          (by simpa using progCostBound_spec M _ (unary n))
      have hV_agree : ∀ y : Word, y.length ≤ wB.eval q.length →
          V.accepts (diagOracleUpTo (k + 1)) (pairWord q y) =
            V.accepts diagOracle (pairWord q y) := by
        intro y hy
        have hcost := (stageQueryLenBound_ge M V wB n).2 (diagOracleUpTo (k + 1)) q y hq_le hy
        have hcongr := V.congr_len (diagOracleUpTo (k + 1)) diagOracle (pairWord q y)
          (fun u hu => (diagOracle_eq_upTo (k + 1) u (lt_of_le_of_lt (le_trans hu hcost) hqMax_lt)).symm)
        unfold OracleProg.accepts; rw [hcongr.1]
      cases h1 : npOracle V wB (diagOracleUpTo (k + 1)) q with
      | true =>
        obtain ⟨y, hy, hacc⟩ := (npOracle_eq_true_iff V wB (diagOracleUpTo (k + 1)) q).1 h1
        exact ((npOracle_eq_true_iff V wB diagOracle q).2 ⟨y, hy, (hV_agree y hy).symm ▸ hacc⟩).symm
      | false =>
        cases h2 : npOracle V wB diagOracle q with
        | false => rfl
        | true =>
          obtain ⟨y, hy, hacc⟩ := (npOracle_eq_true_iff V wB diagOracle q).1 h2
          have h1' := (npOracle_eq_true_iff V wB (diagOracleUpTo (k + 1)) q).2
            ⟨y, hy, (hV_agree y hy) ▸ hacc⟩
          rw [h1] at h1'; cases h1'
    have hM_congr := (M.congr_queries (npOracle V wB (diagOracleUpTo (k + 1)))
      (npOracle V wB diagOracle) (unary n) hNP_agree).1
    obtain ⟨C, hdec, _, _, hC⟩ := hFinds n
    rw [← hM_eval (unary n), ← hM_congr] at hdec
    refine hspec.2.2 ⟨C, hdec, fun x hx => ?_⟩
    have hx_lt : x.length < diagStageLen (k + 1) := by
      rw [hx]; exact diagStageLen_strictMono (Nat.lt_succ_self k)
    rw [hC x hx, diagOracle_eq_upTo (k + 1) x hx_lt]

/-- Budget-bounded `FP^{NP^A}` condition: at every input length `n` and under every oracle `A`,
`M` makes at most `B.eval n` queries on `unary n`, and every `NP`-verification of `V` on those
queries has cost at most `B.eval n`. -/
def WithinNPBudget (B : PolyBound) (M V : OracleProg) (wB : PolyBound) : Prop :=
  ∀ (n : Nat) (A : Oracle),
    (M.queries (npOracle V wB A) (unary n)).length ≤ B.eval n ∧
    ∀ q ∈ M.queries (npOracle V wB A) (unary n), ∀ A' y,
      y.length ≤ wB.eval q.length → V.cost A' (pairWord q y) ≤ B.eval n

/-- Threshold stage length for budget-bounded diagonalization against `WithinNPBudget B`. -/
noncomputable def budgetStageLen (B : PolyBound) : Nat → Nat
  | 0 => ((B.mul B).eventually_lt_two_pow).choose
  | k + 1 =>
    let prev := budgetStageLen B k
    let spPrev := enumFinderSpec k
    let qMax := (stageQueryLenBound spPrev.machine spPrev.verifier spPrev.witnessBound).eval prev
    max (qMax + 1) (((B.mul B).eventually_lt_two_pow).choose)

/-- `budgetStageLen B` is strictly increasing. -/
theorem budgetStageLen_strictMono (B : PolyBound) : StrictMono (budgetStageLen B) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have h1 := (stageQueryLenBound_ge (enumFinderSpec k).machine (enumFinderSpec k).verifier
    (enumFinderSpec k).witnessBound (budgetStageLen B k)).1
  have h2 : (stageQueryLenBound (enumFinderSpec k).machine (enumFinderSpec k).verifier
      (enumFinderSpec k).witnessBound).eval (budgetStageLen B k) + 1 ≤ budgetStageLen B (k + 1) :=
    le_max_left _ _
  omega

/-- `B.eval (budgetStageLen B k) * B.eval (budgetStageLen B k) < 2 ^ (budgetStageLen B k)`. -/
theorem budgetStageLen_sq_lt_pow2 (B : PolyBound) (k : Nat) :
    B.eval (budgetStageLen B k) * B.eval (budgetStageLen B k) < 2 ^ (budgetStageLen B k) := by
  have hge : ((B.mul B).eventually_lt_two_pow).choose ≤ budgetStageLen B k := by
    cases k with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  exact lt_of_le_of_lt (PolyBound.mul_le B B (budgetStageLen B k))
    (((B.mul B).eventually_lt_two_pow).choose_spec (budgetStageLen B k) hge)

/-- Prefix oracle for the fixed-budget sparse `InPPoly` diagonalization. -/
noncomputable def budgetOracleUpTo (B : PolyBound) : Nat → Oracle
  | 0 => emptyOracle
  | k + 1 =>
    let Aprev := budgetOracleUpTo B k
    let sp := enumFinderSpec k
    let n := budgetStageLen B k
    let S := @ite (List Word) (WithinNPBudget B sp.machine sp.verifier sp.witnessBound)
      (Classical.propDecidable _)
      (singleStageSlice Aprev n sp.machine sp.verifier sp.witnessBound sp.circSizeBound)
      []
    sliceOracle Aprev n S

/-- Stage slice of `budgetOracleUpTo B` at stage `k`. -/
noncomputable def budgetStageSlice (B : PolyBound) (k : Nat) : List Word :=
  let sp := enumFinderSpec k
  @ite (List Word) (WithinNPBudget B sp.machine sp.verifier sp.witnessBound)
    (Classical.propDecidable _)
    (singleStageSlice (budgetOracleUpTo B k) (budgetStageLen B k)
      sp.machine sp.verifier sp.witnessBound sp.circSizeBound)
    []

/-- `budgetOracleUpTo B (k + 1)` updates stage `k` by `budgetStageSlice B k`. -/
theorem budgetOracleUpTo_succ (B : PolyBound) (k : Nat) :
    budgetOracleUpTo B (k + 1) =
      sliceOracle (budgetOracleUpTo B k) (budgetStageLen B k) (budgetStageSlice B k) := rfl

/-- Globally stabilized sparse `InPPoly` oracle defeating all `WithinNPBudget B` circuit finders. -/
noncomputable def budgetDiagOracle (B : PolyBound) (x : Word) : Bool :=
  budgetOracleUpTo B (x.length + 1) x

/-- `budgetOracleUpTo B` stabilizes on all words of length `< budgetStageLen B k`. -/
theorem budgetOracleUpTo_stable (B : PolyBound) (k : Nat) :
    ∀ (j : Nat), k ≤ j → ∀ (x : Word), x.length < budgetStageLen B k →
      budgetOracleUpTo B j x = budgetOracleUpTo B k x := by
  intro j hkj
  induction j with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; intro _ _; rfl
  | succ m ih =>
    intro x hx
    by_cases hkm : k ≤ m
    · rw [budgetOracleUpTo_succ]
      have hle : budgetStageLen B k ≤ budgetStageLen B m := (budgetStageLen_strictMono B).monotone hkm
      rw [sliceOracle_ne _ _ _ (by omega : x.length ≠ budgetStageLen B m)]
      exact ih hkm x hx
    · have heq : k = m + 1 := by omega
      subst heq; rfl

/-- `budgetDiagOracle B` agrees with `budgetOracleUpTo B k` on lengths `< budgetStageLen B k`. -/
theorem budgetDiagOracle_eq_upTo (B : PolyBound) (k : Nat) (x : Word)
    (hx : x.length < budgetStageLen B k) :
    budgetDiagOracle B x = budgetOracleUpTo B k x := by
  unfold budgetDiagOracle
  by_cases h : k ≤ x.length + 1
  · exact budgetOracleUpTo_stable B k (x.length + 1) h x hx
  · have hlt : x.length + 1 ≤ k := by omega
    have hx' : x.length < budgetStageLen B (x.length + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_self _) ((budgetStageLen_strictMono B).id_le (x.length + 1))
    exact (budgetOracleUpTo_stable B (x.length + 1) k hlt x hx').symm

/-- Off stage lengths, `budgetDiagOracle B` is identically `false`. -/
theorem budgetDiagOracle_false_off_stage (B : PolyBound) (x : Word)
    (hoff : ∀ k, x.length ≠ budgetStageLen B k) :
    budgetDiagOracle B x = false := by
  unfold budgetDiagOracle
  have haux : ∀ k, (∀ j, j < k → x.length ≠ budgetStageLen B j) → budgetOracleUpTo B k x = false := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro hne
      rw [budgetOracleUpTo_succ, sliceOracle_ne _ _ _ (hne m (Nat.lt_succ_self m))]
      exact ih (fun j hj => hne j (Nat.lt_succ_of_lt hj))
  exact haux (x.length + 1) (fun j _ => hoff j)

/-- **Fixed-Budget Sparse `InPPoly` Diagonalization Theorem (`gw93_exists_sparse_ppoly_fooling_budget`):**
For EVERY polynomial budget `B : PolyBound`, the explicit oracle `A := budgetDiagOracle B` is:
1. **Polynomially sparse:** `IsSparse A ((B.mul B).add (PolyBound.const 1))`,
2. **Inside `P/poly`:** `InPPoly A`,
3. **Unconditionally immune to all budget-`B` `FP^{NP^A}` circuit finders:** for EVERY
   `(M, V, wB)` satisfying `WithinNPBudget B M V wB` and EVERY target circuit-size bound `qB`,
   `M.eval (npOracle V wB A)` fails to satisfy `FindsCircuitsFor _ A qB`! -/
theorem gw93_exists_sparse_ppoly_fooling_budget (B : PolyBound) :
    let A := budgetDiagOracle B
    IsSparse A ((B.mul B).add (PolyBound.const 1)) ∧
    InPPoly A ∧
    ∀ (M V : OracleProg) (wB qB : PolyBound),
      WithinNPBudget B M V wB →
      ¬ FindsCircuitsFor (M.eval (npOracle V wB A)) A qB := by
  set A := budgetDiagOracle B
  have hSp : IsSparse A ((B.mul B).add (PolyBound.const 1)) := by
    intro n
    by_cases hst : ∃ k : Nat, n = budgetStageLen B k
    · obtain ⟨k, rfl⟩ := hst
      set sp := enumFinderSpec k
      set m := budgetStageLen B k
      refine ⟨budgetStageSlice B k, ?_, ?_, fun x hx => ?_⟩
      · unfold budgetStageSlice; dsimp only
        split_ifs with hBud
        · have hlt := budgetStageLen_sq_lt_pow2 B k
          have ⟨_, hCard, _⟩ := gw93_single_stage_fooling (budgetOracleUpTo B k) m
            (B.eval m) (B.eval m) sp.machine sp.verifier sp.witnessBound sp.circSizeBound hlt
            (fun A' => (hBud m A').1) (fun A' => (hBud m A').2)
          have hmul := PolyBound.mul_le B B m
          have hadd := PolyBound.add_le (B.mul B) (PolyBound.const 1) m
          have hc1 := PolyBound.le_const 1 m
          dsimp only [sp, m] at hCard hmul hadd hc1 ⊢
          omega
        · exact Nat.zero_le _
      · unfold budgetStageSlice; dsimp only
        split_ifs with hBud
        · have hlt := budgetStageLen_sq_lt_pow2 B k
          exact (gw93_single_stage_fooling (budgetOracleUpTo B k) m (B.eval m) (B.eval m)
            sp.machine sp.verifier sp.witnessBound sp.circSizeBound hlt
            (fun A' => (hBud m A').1) (fun A' => (hBud m A').2)).1
        · intro _ h; cases h
      · have hx_lt : x.length < budgetStageLen B (k + 1) := by
          rw [hx]; exact budgetStageLen_strictMono B (Nat.lt_succ_self k)
        dsimp only [A]
        rw [budgetDiagOracle_eq_upTo B (k + 1) x hx_lt]
        change sliceOracle (budgetOracleUpTo B k) m (budgetStageSlice B k) x = true ↔ _
        rw [sliceOracle_eq _ _ _ hx, decide_eq_true_iff]
    · push Not at hst
      refine ⟨[], Nat.zero_le _, (fun _ h => by cases h), fun x hx => ?_⟩
      have hoff : ∀ k, x.length ≠ budgetStageLen B k := fun k => by rw [hx]; exact hst k
      simp [A, budgetDiagOracle_false_off_stage B x hoff]
  refine ⟨hSp, isSparse_inPPoly hSp, fun M V wB qB hBud hFinds => ?_⟩
  obtain ⟨k, hk⟩ := enumFinderSpec_surj ⟨M, V, wB, qB⟩
  set n := budgetStageLen B k
  have hlt := budgetStageLen_sq_lt_pow2 B k
  have ⟨_, _, hFool⟩ := gw93_single_stage_fooling (budgetOracleUpTo B k) n
    (B.eval n) (B.eval n) M V wB qB hlt (fun A' => (hBud n A').1) (fun A' => (hBud n A').2)
  have hUpEq : budgetOracleUpTo B (k + 1) =
      sliceOracle (budgetOracleUpTo B k) n (singleStageSlice (budgetOracleUpTo B k) n M V wB qB) := by
    rw [budgetOracleUpTo_succ]
    congr 1
    unfold budgetStageSlice
    simp only [hk, hBud, ↓reduceIte]
    rfl
  have hqMax_lt : (stageQueryLenBound M V wB).eval n < budgetStageLen B (k + 1) := by
    have h1 : (stageQueryLenBound (enumFinderSpec k).machine (enumFinderSpec k).verifier
        (enumFinderSpec k).witnessBound).eval (budgetStageLen B k) + 1 ≤ budgetStageLen B (k + 1) :=
      le_max_left _ _
    rw [hk] at h1
    dsimp only [n] at h1 ⊢
    omega
  have hNP_agree : ∀ q ∈ M.queries (npOracle V wB (budgetOracleUpTo B (k + 1))) (unary n),
      npOracle V wB (budgetOracleUpTo B (k + 1)) q = npOracle V wB A q := by
    intro q hq
    have hq_le : q.length ≤ (progCostBound M).eval n :=
      le_trans ((M.queries_le_cost _ (unary n)).2 q hq)
        (by simpa using progCostBound_spec M _ (unary n))
    have hV_agree : ∀ y : Word, y.length ≤ wB.eval q.length →
        V.accepts (budgetOracleUpTo B (k + 1)) (pairWord q y) = V.accepts A (pairWord q y) := by
      intro y hy
      have hcost := (stageQueryLenBound_ge M V wB n).2 (budgetOracleUpTo B (k + 1)) q y hq_le hy
      have hcongr := V.congr_len (budgetOracleUpTo B (k + 1)) A (pairWord q y)
        (fun u hu => (budgetDiagOracle_eq_upTo B (k + 1) u
          (lt_of_le_of_lt (le_trans hu hcost) hqMax_lt)).symm)
      unfold OracleProg.accepts; rw [hcongr.1]
    cases h1 : npOracle V wB (budgetOracleUpTo B (k + 1)) q with
    | true =>
      obtain ⟨y, hy, hacc⟩ := (npOracle_eq_true_iff V wB (budgetOracleUpTo B (k + 1)) q).1 h1
      exact ((npOracle_eq_true_iff V wB A q).2 ⟨y, hy, (hV_agree y hy).symm ▸ hacc⟩).symm
    | false =>
      cases h2 : npOracle V wB A q with
      | false => rfl
      | true =>
        obtain ⟨y, hy, hacc⟩ := (npOracle_eq_true_iff V wB A q).1 h2
        have h1' := (npOracle_eq_true_iff V wB (budgetOracleUpTo B (k + 1)) q).2
          ⟨y, hy, (hV_agree y hy) ▸ hacc⟩
        rw [h1] at h1'; cases h1'
  have hM_congr := (M.congr_queries (npOracle V wB (budgetOracleUpTo B (k + 1)))
    (npOracle V wB A) (unary n) hNP_agree).1
  obtain ⟨C, hdec, _, _, hC⟩ := hFinds n
  rw [← hM_congr, hUpEq] at hdec
  refine hFool ⟨C, hdec, fun x hx => ?_⟩
  have hx_lt : x.length < budgetStageLen B (k + 1) := by
    rw [hx]; exact budgetStageLen_strictMono B (Nat.lt_succ_self k)
  rw [hC x hx]
  dsimp only [A]
  rw [budgetDiagOracle_eq_upTo B (k + 1) x hx_lt, hUpEq]

end PNP.GW93
