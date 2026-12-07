/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Query-Pool-Bounded Oracle Machines and Computation Trees (BLS 1984 Core)

This module lays the concrete computational foundation for Ronald V. Book, Timothy J. Long,
and Alan L. Selman, *"Quantitative Relativizations of Complexity Classes"*, *SIAM Journal on
Computing* **13**(3):461–487 (August 1984), `doi:10.1137/0213030`.

1. **Binary Words, Self-Delimiting Pairing, and Partial Oracle Tables (Sections 1–2):**
   Defines binary strings `Word := List Bool`, the empty oracle `emptyOracle`, the
   self-delimiting pairing codec `pairWord` / `unpairWord` (`unpairWord_pairWord`,
   `pairWord_injective`), exact length enumerations `wordsOfLen` / `wordsUpTo`, and
   self-delimiting finite partial oracle tables `encodeTable` / `decodeTable` with lookup
   `tableLookup`, domain `tableDom`, consistency `TableConsistent`, and induced oracle
   `tableOracle`.
2. **Concrete Adaptive Oracle Query Trees (Section 3):**
   Defines deterministic adaptive oracle query trees `DetOracleValTree` (`DetOracleTree`)
   and nondeterministic oracle computation trees `NDetOracleTree` with explicit evaluation,
   path/tree-wide query extraction (`pathQueries`, `allTreeQueries`), depth and query-length
   bounds, first-fresh-query lookup (`firstFreshQuery`), and the tree-level oracle-agreement
   invariance theorem (`ndetTree_oracle_table_eval_eq`).
3. **Concrete Uniform Polynomial-Time Oracle Programs (Section 4):**
   Defines a concrete countable uniform inductive syntax (`PolyOracleWord`, `PolyOracleBool`)
   with Cobham length-capped bounded iteration (`iter`), explicit oracle-freeness
   (`IsOracleFreeW`, `IsOracleFreeB`), executable denotational semantics (`evalW`, `evalB`),
   exact query traces (`queriesW`, `queriesB`), computable syntactic polynomial bounds on
   output length, query count, and query length (`polyBoundW_sound`, `polyBoundB_sound`),
   exact compilation to concrete `DetOracleTree`s (`compileW`, `compileB`), and empty-oracle
   syntactic erasure (`eraseOracleW`, `eraseOracleB`).
4. **Book–Long–Selman Complexity Classes & Structural Inclusions (Section 5):**
   Defines concrete nondeterministic oracle machines `NDetOracleMachine`, the exact tree-wide
   query pool `AllTreeQueries M A x : Finset Word` (proved equal to the deduplicated query
   set of `compileNDet M x`), and the classes `InP`, `InNP`, `InCoNP`, `InPA`, `InNPA`,
   `InCoNPA`, `InNPB` (`NP_B(A)`), `InCoNPB` (`co-NP_B(A)`), `InNPQ` (`NP_Q(A)`), and
   alternating polynomial-time `InPSPACE` / `InPSPACEB` (`PSPACE_B(A)`). Proves all
   unconditional inclusions (`P(A) ⊆ NP_Q(A) ⊆ NP_B(A) ⊆ NP(A)`, `NP_B(A) ⊆ PSPACE_B(A)`),
   exact unrelativized coincidences at the empty oracle (`P(∅) = P`, `NP_Q(∅) = NP_B(∅) =
   NP(∅) = NP`, `co-NP_B(∅) = co-NP`, `PSPACE_B(∅) = PSPACE`), and the machine-level
   Oracle-Table Substitution Lemma (`oracle_table_eval_eq`).
-/

set_option autoImplicit false

namespace PNP.BLS84

/-! ## Section 1: Binary Words, Self-Delimiting Pairing, and Word Enumeration -/

/-- Binary string over `{false, true}`. -/
abbrev Word := List Bool

/-- The empty oracle returning `false` on every query string. -/
def emptyOracle : Word → Bool := fun _ => false

/-- Language complement flipping the Boolean decision bit pointwise. -/
def langComplement (L : Word → Bool) : Word → Bool := fun x => !L x

/-- Double complementation is the identity on Boolean languages. -/
@[simp] theorem langComplement_involutive (L : Word → Bool) :
    langComplement (langComplement L) = L := by
  funext x
  simp [langComplement]

/-- Self-delimiting unary encoding `1^n 0` of a natural number `n`. -/
def unary (n : Nat) : Word := List.replicate n true ++ [false]

/-- Exact bit-length of `unary n`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n + 1 := by
  simp [unary]

/-- Parses a leading `1^n 0` prefix into `some (n, rest)`, returning `none` if no `false` appears. -/
def parseUnary : Word → Option (Nat × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (parseUnary rest).map fun p => (p.1 + 1, p.2)

/-- `parseUnary` recovers `(n, rest)` from `unary n ++ rest`. -/
@[simp] theorem parseUnary_append (n : Nat) (rest : Word) :
    parseUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold unary at ih ⊢
    rw [List.replicate_succ, List.cons_append, List.cons_append, parseUnary, ih]
    rfl

/-- Soundness of `parseUnary`: `parseUnary xs = some (n, rest)` forces `xs = unary n ++ rest`. -/
theorem parseUnary_sound : ∀ (xs : Word) (n : Nat) (rest : Word),
    parseUnary xs = some (n, rest) → xs = unary n ++ rest
  | [], _, _, h => by simp [parseUnary] at h
  | false :: rs, n, rest, h => by
    simp [parseUnary] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | true :: rs, n, rest, h => by
    simp only [parseUnary, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨m, r⟩, hm, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    have ih := parseUnary_sound rs m r hm
    simp [unary, List.replicate_succ, ih]

/-- Self-delimiting pairing of two binary words `x` and `w` as `unary |x| ++ x ++ w`. -/
def pairWord (x w : Word) : Word := unary x.length ++ x ++ w

/-- Parses a self-delimiting `pairWord x w` back into `some (x, w)`. -/
def unpairWord (xs : Word) : Option (Word × Word) :=
  (parseUnary xs).bind fun p =>
    if p.1 ≤ p.2.length then some (p.2.take p.1, p.2.drop p.1) else none

/-- Exact bit-length of `pairWord x w`: `2 * |x| + |w| + 1`. -/
@[simp] theorem pairWord_length (x w : Word) :
    (pairWord x w).length = 2 * x.length + w.length + 1 := by
  simp [pairWord]
  omega

/-- Round-trip law: `unpairWord (pairWord x w) = some (x, w)`. -/
@[simp] theorem unpairWord_pairWord (x w : Word) :
    unpairWord (pairWord x w) = some (x, w) := by
  simp [unpairWord, pairWord, List.append_assoc]

/-- Soundness of `unpairWord`: `unpairWord xs = some (x, w)` forces `xs = pairWord x w`. -/
theorem unpairWord_sound {xs x w : Word} (h : unpairWord xs = some (x, w)) :
    xs = pairWord x w := by
  unfold unpairWord at h
  obtain ⟨⟨n, rest⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
  split_ifs at h with hle
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  rw [parseUnary_sound xs n rest hp, pairWord,
    show (rest.take n).length = n by simp [Nat.min_eq_left hle],
    List.append_assoc, List.take_append_drop]

/-- Injectivity of `pairWord` in both coordinates. -/
theorem pairWord_injective {x₁ w₁ x₂ w₂ : Word}
    (h : pairWord x₁ w₁ = pairWord x₂ w₂) : x₁ = x₂ ∧ w₁ = w₂ := by
  have h' := congrArg unpairWord h
  simpa using h'

/-- Strict length decrease on the second component of `unpairWord`. -/
theorem unpairWord_snd_lt {xs x w : Word} (h : unpairWord xs = some (x, w)) :
    w.length < xs.length := by
  rw [unpairWord_sound h, pairWord_length]
  omega

/-- Exhaustive list of all binary words of exact length `n`. -/
def wordsOfLen : Nat → List Word
  | 0 => [[]]
  | n + 1 => (wordsOfLen n).map (false :: ·) ++ (wordsOfLen n).map (true :: ·)

/-- `wordsOfLen n` has exact length `2 ^ n`. -/
@[simp] theorem wordsOfLen_length (n : Nat) : (wordsOfLen n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [wordsOfLen, ih, Nat.pow_succ]
    omega

/-- Membership characterization for `wordsOfLen n`. -/
theorem mem_wordsOfLen_iff {n : Nat} {w : Word} :
    w ∈ wordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    simp [wordsOfLen]
  | succ n ih =>
    cases w with
    | nil =>
      simp [wordsOfLen]
    | cons b ws =>
      cases b <;> simp [wordsOfLen, ih]

/-- `wordsOfLen n` is duplicate-free. -/
theorem wordsOfLen_nodup (n : Nat) : (wordsOfLen n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [wordsOfLen, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => List.cons.inj h |>.2),
      ih.map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
    intro a ha b hb
    simp only [List.mem_map] at ha hb
    rcases ha with ⟨_, _, rfl⟩
    rcases hb with ⟨_, _, rfl⟩
    simp

/-- Exhaustive list of all binary words of length at most `m`. -/
def wordsUpTo : Nat → List Word
  | 0 => [[]]
  | m + 1 => wordsUpTo m ++ wordsOfLen (m + 1)

/-- Membership characterization for `wordsUpTo m`. -/
theorem mem_wordsUpTo_iff {m : Nat} {w : Word} :
    w ∈ wordsUpTo m ↔ w.length ≤ m := by
  induction m with
  | zero =>
    simp [wordsUpTo]
  | succ m ih =>
    simp only [wordsUpTo, List.mem_append, ih, mem_wordsOfLen_iff]
    omega

/-- `wordsUpTo m` is duplicate-free. -/
theorem wordsUpTo_nodup (m : Nat) : (wordsUpTo m).Nodup := by
  induction m with
  | zero => decide
  | succ m ih =>
    simp only [wordsUpTo, List.nodup_append]
    refine ⟨ih, wordsOfLen_nodup (m + 1), ?_⟩
    intro a ha b hb heq
    subst heq
    rw [mem_wordsUpTo_iff] at ha
    rw [mem_wordsOfLen_iff] at hb
    omega

/-! ## Section 2: Self-Delimiting Partial Oracle Tables -/

/-- Encodes a finite partial oracle table `T : List (Word × Bool)` as a nested `pairWord`-list. -/
def encodeTable : List (Word × Bool) → Word
  | [] => []
  | (q, b) :: rest => pairWord (b :: q) (encodeTable rest)

/-- Decodes a self-delimiting encoded partial oracle table back into `List (Word × Bool)`. -/
def decodeTable (w : Word) : List (Word × Bool) :=
  match _h : unpairWord w with
  | some (b :: q, rest) => (q, b) :: decodeTable rest
  | _ => []
termination_by w.length
decreasing_by exact unpairWord_snd_lt _h

/-- Consing a new `(q, b)` entry onto an encoded table `t`. -/
def tableConsWord (q : Word) (b : Bool) (t : Word) : Word :=
  pairWord (b :: q) t

/-- Exact decoding of `tableConsWord q b t`. -/
@[simp] theorem decodeTable_tableConsWord (q : Word) (b : Bool) (t : Word) :
    decodeTable (tableConsWord q b t) = (q, b) :: decodeTable t := by
  rw [decodeTable]
  unfold tableConsWord
  split
  · rename_i b' q' rest heq
    rw [unpairWord_pairWord] at heq
    injection heq with h1
    rcases Prod.mk.inj h1 with ⟨hbq, rfl⟩
    rcases List.cons.inj hbq with ⟨rfl, rfl⟩
    rfl
  · rename_i heq
    exfalso
    exact heq b q t (unpairWord_pairWord (b :: q) t)

/-- Empty word decodes to the empty table. -/
@[simp] theorem decodeTable_nil : decodeTable [] = [] := by
  rw [decodeTable]
  rfl

/-- Exact round-trip law: `decodeTable (encodeTable T) = T`. -/
@[simp] theorem decodeTable_encodeTable (T : List (Word × Bool)) :
    decodeTable (encodeTable T) = T := by
  induction T with
  | nil => exact decodeTable_nil
  | cons p rest ih =>
    rcases p with ⟨q, b⟩
    simp [encodeTable, show pairWord (b :: q) (encodeTable rest) =
      tableConsWord q b (encodeTable rest) from rfl, ih]

/-- Length bound for an encoded table whose queries all have length at most `M`. -/
theorem encodeTable_length_le (M : Nat) :
    ∀ T : List (Word × Bool), (∀ p ∈ T, p.1.length ≤ M) →
      (encodeTable T).length ≤ T.length * (2 * M + 3)
  | [], _ => by simp [encodeTable]
  | (q, b) :: rest, h => by
    have hq : q.length ≤ M := h (q, b) (List.Mem.head _)
    have hrest := encodeTable_length_le M rest (fun p hp => h p (List.Mem.tail _ hp))
    simp only [encodeTable, pairWord_length, List.length_cons]
    have hmul : (rest.length + 1) * (2 * M + 3) = rest.length * (2 * M + 3) + (2 * M + 3) := by
      ring
    omega

/-- Look up the recorded Boolean answer for query `q` in encoded partial table `t`. -/
def tableLookup (t q : Word) : Option Bool :=
  (decodeTable t).lookup q

/-- Exact lookup equation after extending a table with `(q, b)`. -/
@[simp] theorem tableLookup_tableConsWord (q q' : Word) (b : Bool) (t : Word) :
    tableLookup (tableConsWord q b t) q' =
      if q' == q then some b else tableLookup t q' := by
  simp only [tableLookup, decodeTable_tableConsWord, List.lookup]
  cases h : (q' == q) <;> simp

/-- Empty table returns `none` on every query. -/
@[simp] theorem tableLookup_nil (q : Word) : tableLookup [] q = none := by
  simp [tableLookup]

/-- Total oracle induced by encoded partial table `t`, defaulting to `false` outside `dom(t)`. -/
def tableOracle (t : Word) : Word → Bool :=
  fun q => (tableLookup t q).getD false

/-- Finite set of all queries recorded in encoded partial table `t`. -/
def tableDom (t : Word) : Finset Word :=
  ((decodeTable t).map Prod.fst).toFinset

/-- Membership in `tableDom t` is equivalent to `tableLookup t q` being `some`. -/
theorem tableLookup_isSome_iff_mem_tableDom (t q : Word) :
    (tableLookup t q).isSome ↔ q ∈ tableDom t := by
  simp only [tableLookup, tableDom, List.mem_toFinset, List.mem_map]
  induction (decodeTable t) with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [List.lookup, List.mem_cons]
    by_cases hqk : q = k
    · subst hqk
      simp
    · have hbeq : (q == k) = false := beq_false_of_ne hqk
      simp only [hbeq, ih]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, Or.inr ha, rfl⟩
      · rintro ⟨a, ha | ha, hfst⟩
        · subst ha; exact absurd hfst.symm hqk
        · exact ⟨a, ha, hfst⟩

/-- `tableDom` of the empty table is empty. -/
@[simp] theorem tableDom_nil : tableDom [] = ∅ := by
  simp [tableDom]

/-- Adding `(q, b)` inserts `q` into `tableDom`. -/
@[simp] theorem tableDom_tableConsWord (q : Word) (b : Bool) (t : Word) :
    tableDom (tableConsWord q b t) = insert q (tableDom t) := by
  ext x
  simp [tableDom]

/-- Adding a fresh query `q ∉ tableDom t` strictly increments `(tableDom t).card` by `1`. -/
theorem tableDom_tableConsWord_card {q : Word} {b : Bool} {t : Word}
    (hfresh : q ∉ tableDom t) :
    (tableDom (tableConsWord q b t)).card = (tableDom t).card + 1 := by
  rw [tableDom_tableConsWord, Finset.card_insert_of_notMem hfresh]

/-- Consistency of encoded partial table `t` with oracle `A`: every lookup matches `A`. -/
def TableConsistent (A : Word → Bool) (t : Word) : Prop :=
  ∀ q b, tableLookup t q = some b → A q = b

/-- The empty table is consistent with every oracle `A`. -/
theorem tableConsistent_nil (A : Word → Bool) : TableConsistent A [] := by
  intro q b h
  simp at h

/-- Extending a consistent table with `(q, A q)` preserves consistency with `A`. -/
theorem tableConsistent_tableConsWord {A : Word → Bool} {t : Word}
    (hcon : TableConsistent A t) (q : Word) :
    TableConsistent A (tableConsWord q (A q) t) := by
  intro q' b h
  rw [tableLookup_tableConsWord] at h
  by_cases hqq : q' = q
  · subst hqq
    simp at h
    exact h
  · have hbeq : (q' == q) = false := beq_false_of_ne hqq
    simp [hbeq] at h
    exact hcon q' b h

/-- For any consistent table `t`, `tableOracle t` agrees with `A` on every `q ∈ tableDom t`. -/
theorem tableOracle_eq_of_consistent {A : Word → Bool} {t : Word}
    (hcon : TableConsistent A t) {q : Word} (hq : q ∈ tableDom t) :
    tableOracle t q = A q := by
  have hsome : (tableLookup t q).isSome := (tableLookup_isSome_iff_mem_tableDom t q).mpr hq
  rcases Option.isSome_iff_exists.mp hsome with ⟨b, hb⟩
  have hAb := hcon q b hb
  simp [tableOracle, hb, hAb]

/-! ## Section 3: Concrete Adaptive Deterministic & Nondeterministic Oracle Query Trees -/

/-- Concrete adaptive deterministic oracle decision tree with leaf values in `α`.
Each internal node `.query q lo hi` queries `q` and branches to `lo` on `false` or `hi` on `true`. -/
inductive DetOracleValTree (α : Type) : Type where
  | leaf : α → DetOracleValTree α
  | query : Word → DetOracleValTree α → DetOracleValTree α → DetOracleValTree α
  deriving DecidableEq

/-- Concrete Boolean adaptive deterministic oracle decision tree. -/
abbrev DetOracleTree := DetOracleValTree Bool

namespace DetOracleValTree

/-- Evaluates a deterministic oracle tree against oracle `A`. -/
def eval {α : Type} (A : Word → Bool) : DetOracleValTree α → α
  | .leaf v => v
  | .query q lo hi => if A q then hi.eval A else lo.eval A

/-- Exact ordered list of oracle queries issued along the execution path on oracle `A`. -/
def pathQueries {α : Type} (A : Word → Bool) : DetOracleValTree α → List Word
  | .leaf _ => []
  | .query q lo hi => q :: (if A q then hi.pathQueries A else lo.pathQueries A)

/-- Worst-case adaptive query depth of a deterministic oracle tree. -/
def depth {α : Type} : DetOracleValTree α → Nat
  | .leaf _ => 0
  | .query _ lo hi => 1 + max lo.depth hi.depth

/-- Maximum query bit-length occurring anywhere in a deterministic oracle tree. -/
def maxQueryLen {α : Type} : DetOracleValTree α → Nat
  | .leaf _ => 0
  | .query q lo hi => max q.length (max lo.maxQueryLen hi.maxQueryLen)

/-- Functorial map over leaf values preserving tree query structure. -/
def map {α β : Type} (f : α → β) : DetOracleValTree α → DetOracleValTree β
  | .leaf v => .leaf (f v)
  | .query q lo hi => .query q (lo.map f) (hi.map f)

/-- Monadic composition of adaptive oracle trees: substitute `k v` at each leaf `v`. -/
def bind {α β : Type} : DetOracleValTree α → (α → DetOracleValTree β) → DetOracleValTree β
  | .leaf v, k => k v
  | .query q lo hi, k => .query q (lo.bind k) (hi.bind k)

/-- First unrecorded oracle query encountered when tracing a tree against partial table `t`. -/
def firstFreshQuery {α : Type} (t : Word) : DetOracleValTree α → Option Word
  | .leaf _ => none
  | .query q lo hi =>
    match tableLookup t q with
    | none => some q
    | some false => lo.firstFreshQuery t
    | some true => hi.firstFreshQuery t

/-- Evaluation law for `DetOracleValTree.map`. -/
@[simp] theorem eval_map {α β : Type} (A : Word → Bool) (f : α → β)
    (t : DetOracleValTree α) :
    (t.map f).eval A = f (t.eval A) := by
  induction t with
  | leaf v => rfl
  | query q lo hi ihlo ihhi =>
    simp [map, eval]
    split_ifs <;> assumption

/-- Query-trace law for `DetOracleValTree.map`. -/
@[simp] theorem pathQueries_map {α β : Type} (A : Word → Bool) (f : α → β)
    (t : DetOracleValTree α) :
    (t.map f).pathQueries A = t.pathQueries A := by
  induction t with
  | leaf v => rfl
  | query q lo hi ihlo ihhi =>
    simp [map, pathQueries]
    split_ifs <;> assumption

/-- Evaluation law for `DetOracleValTree.bind`. -/
@[simp] theorem eval_bind {α β : Type} (A : Word → Bool)
    (t : DetOracleValTree α) (k : α → DetOracleValTree β) :
    (t.bind k).eval A = (k (t.eval A)).eval A := by
  induction t with
  | leaf v => rfl
  | query q lo hi ihlo ihhi =>
    simp [bind, eval]
    split_ifs <;> assumption

/-- Query-trace law for `DetOracleValTree.bind`. -/
@[simp] theorem pathQueries_bind {α β : Type} (A : Word → Bool)
    (t : DetOracleValTree α) (k : α → DetOracleValTree β) :
    (t.bind k).pathQueries A = t.pathQueries A ++ (k (t.eval A)).pathQueries A := by
  induction t with
  | leaf v => rfl
  | query q lo hi ihlo ihhi =>
    simp [bind, pathQueries, eval]
    split_ifs <;> assumption

/-- Number of queries along any path is bounded by the tree depth. -/
theorem pathQueries_length_le_depth {α : Type} (A : Word → Bool)
    (t : DetOracleValTree α) :
    (t.pathQueries A).length ≤ t.depth := by
  induction t with
  | leaf _ => simp [pathQueries, depth]
  | query q lo hi ihlo ihhi =>
    simp only [pathQueries, depth, List.length_cons]
    split_ifs <;> omega

/-- Every query along any path has bit-length bounded by `maxQueryLen`. -/
theorem mem_pathQueries_len_le {α : Type} (A : Word → Bool)
    (t : DetOracleValTree α) :
    ∀ q ∈ t.pathQueries A, q.length ≤ t.maxQueryLen := by
  induction t with
  | leaf _ => simp [pathQueries]
  | query q0 lo hi ihlo ihhi =>
    intro q hq
    simp only [pathQueries, List.mem_cons] at hq
    simp only [maxQueryLen]
    rcases hq with rfl | htail
    · exact Nat.le_max_left _ _
    · split_ifs at htail
      · exact Nat.le_trans (ihhi q htail) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      · exact Nat.le_trans (ihlo q htail) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))

/-- Oracle-agreement invariance for deterministic oracle trees: if `A'` agrees with `A` on
every query in `t.pathQueries A`, then `t.eval A' = t.eval A` and `t.pathQueries A' = t.pathQueries A`. -/
theorem eval_and_queries_congr {α : Type} {A A' : Word → Bool}
    (t : DetOracleValTree α)
    (hagree : ∀ q ∈ t.pathQueries A, A' q = A q) :
    t.eval A' = t.eval A ∧ t.pathQueries A' = t.pathQueries A := by
  induction t with
  | leaf v => simp [eval, pathQueries]
  | query q lo hi ihlo ihhi =>
    have hq : A' q = A q := hagree q (by simp [pathQueries])
    have htail : ∀ q' ∈ (if A q then hi.pathQueries A else lo.pathQueries A), A' q' = A q' :=
      fun q' hq' => hagree q' (by simp [pathQueries, hq'])
    cases hAq : A q
    · rw [hAq] at hq htail
      simp only [Bool.false_eq_true, ↓reduceIte] at htail
      obtain ⟨he, hp⟩ := ihlo htail
      simp [eval, pathQueries, hq, hAq, he, hp]
    · rw [hAq] at hq htail
      simp only [↓reduceIte] at htail
      obtain ⟨he, hp⟩ := ihhi htail
      simp [eval, pathQueries, hq, hAq, he, hp]

/-- Soundness of `firstFreshQuery`: on any consistent partial table `t`, returning `some q`
implies `q ∈ t.pathQueries A` and `q ∉ tableDom t`. -/
theorem firstFreshQuery_sound {α : Type} {A : Word → Bool} {tab : Word}
    (hcon : TableConsistent A tab) (t : DetOracleValTree α) {q : Word}
    (h : t.firstFreshQuery tab = some q) :
    q ∈ t.pathQueries A ∧ q ∉ tableDom tab := by
  induction t with
  | leaf _ => simp [firstFreshQuery] at h
  | query q0 lo hi ihlo ihhi =>
    simp only [firstFreshQuery] at h
    cases hlu : tableLookup tab q0 with
    | none =>
      rw [hlu] at h
      have hq : q0 = q := Option.some.inj h
      subst hq
      refine ⟨by simp [pathQueries], ?_⟩
      intro hmem
      have hsome := (tableLookup_isSome_iff_mem_tableDom tab q0).mpr hmem
      simp [hlu] at hsome
    | some b =>
      rw [hlu] at h
      have hAb : A q0 = b := hcon q0 b hlu
      cases b
      · obtain ⟨hm, hnf⟩ := ihlo h
        exact ⟨by simp [pathQueries, hAb, hm], hnf⟩
      · obtain ⟨hm, hnf⟩ := ihhi h
        exact ⟨by simp [pathQueries, hAb, hm], hnf⟩

/-- Completeness of `firstFreshQuery`: on any consistent partial table `tab`, returning `none`
implies every query in `t.pathQueries A` lies in `tableDom tab` and `t.eval (tableOracle tab) = t.eval A`. -/
theorem firstFreshQuery_complete {α : Type} {A : Word → Bool} {tab : Word}
    (hcon : TableConsistent A tab) (t : DetOracleValTree α)
    (h : t.firstFreshQuery tab = none) :
    (∀ q ∈ t.pathQueries A, q ∈ tableDom tab) ∧
      t.eval (tableOracle tab) = t.eval A := by
  have hall : ∀ q ∈ t.pathQueries A, q ∈ tableDom tab := by
    induction t with
    | leaf _ => simp [pathQueries]
    | query q0 lo hi ihlo ihhi =>
      simp only [firstFreshQuery] at h
      cases hlu : tableLookup tab q0 with
      | none =>
        rw [hlu] at h
        simp at h
      | some b =>
        rw [hlu] at h
        have hAb : A q0 = b := hcon q0 b hlu
        have hq0 : q0 ∈ tableDom tab :=
          (tableLookup_isSome_iff_mem_tableDom tab q0).mp (by simp [hlu])
        intro q hq
        simp only [pathQueries, List.mem_cons] at hq
        rcases hq with rfl | htail
        · exact hq0
        · cases b
          · simp [hAb] at htail
            exact ihlo h q htail
          · simp [hAb] at htail
            exact ihhi h q htail
  refine ⟨hall, (eval_and_queries_congr t fun q hq =>
    tableOracle_eq_of_consistent hcon (hall q hq)).1⟩

end DetOracleValTree

/-- Concrete nondeterministic adaptive oracle computation tree.
Internal `.choice l r` nodes branch nondeterministically (disjunction of acceptance, union of
active queries); `.query q lo hi` nodes branch adaptively on `A q`. -/
inductive NDetOracleTree : Type where
  | leaf : Bool → NDetOracleTree
  | choice : NDetOracleTree → NDetOracleTree → NDetOracleTree
  | query : Word → NDetOracleTree → NDetOracleTree → NDetOracleTree
  deriving DecidableEq

namespace NDetOracleTree

/-- Acceptance semantics of `NDetOracleTree` relative to oracle `A`. -/
def eval (A : Word → Bool) : NDetOracleTree → Bool
  | .leaf b => b
  | .choice l r => l.eval A || r.eval A
  | .query q lo hi => if A q then hi.eval A else lo.eval A

/-- Exact list of all oracle queries issued across ALL active paths of `t` on oracle `A`. -/
def allTreeQueries (A : Word → Bool) : NDetOracleTree → List Word
  | .leaf _ => []
  | .choice l r => l.allTreeQueries A ++ r.allTreeQueries A
  | .query q lo hi => q :: (if A q then hi.allTreeQueries A else lo.allTreeQueries A)

/-- Embed a deterministic oracle tree as a single-branch nondeterministic oracle tree. -/
def ofDet : DetOracleTree → NDetOracleTree
  | .leaf b => .leaf b
  | .query q lo hi => .query q (ofDet lo) (ofDet hi)

/-- Combine a finite list of deterministic branch trees into a nondeterministic tree. -/
def ofList : List DetOracleTree → NDetOracleTree
  | [] => .leaf false
  | [t] => ofDet t
  | t :: ts => .choice (ofDet t) (ofList ts)

/-- Evaluation of `ofDet` matches `DetOracleTree.eval`. -/
@[simp] theorem eval_ofDet (A : Word → Bool) (t : DetOracleTree) :
    (ofDet t).eval A = t.eval A := by
  induction t with
  | leaf b => rfl
  | query q lo hi ihlo ihhi =>
    simp [ofDet, eval, DetOracleValTree.eval]
    split_ifs <;> assumption

/-- Active queries of `ofDet` match `DetOracleTree.pathQueries`. -/
@[simp] theorem allTreeQueries_ofDet (A : Word → Bool) (t : DetOracleTree) :
    (ofDet t).allTreeQueries A = t.pathQueries A := by
  induction t with
  | leaf _ => rfl
  | query q lo hi ihlo ihhi =>
    simp [ofDet, allTreeQueries, DetOracleValTree.pathQueries]
    split_ifs <;> assumption

/-- `ofList ts` accepts iff some branch `t ∈ ts` accepts. -/
theorem eval_ofList (A : Word → Bool) (ts : List DetOracleTree) :
    (ofList ts).eval A = ts.any (fun t => t.eval A) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases ts with
    | nil => simp [ofList]
    | cons t₂ ts₂ =>
      simp only [ofList, eval, eval_ofDet, List.any_cons]
      rw [ih]
      simp

/-- Membership in `(ofList ts).allTreeQueries A` is exact union over all branches `t ∈ ts`. -/
theorem mem_allTreeQueries_ofList (A : Word → Bool) (ts : List DetOracleTree) (q : Word) :
    q ∈ (ofList ts).allTreeQueries A ↔ ∃ t ∈ ts, q ∈ t.pathQueries A := by
  induction ts with
  | nil => simp [ofList, allTreeQueries]
  | cons t ts ih =>
    cases ts with
    | nil => simp [ofList]
    | cons t₂ ts₂ =>
      simp only [ofList, allTreeQueries, allTreeQueries_ofDet, List.mem_append]
      rw [ih]
      constructor
      · rintro (h | ⟨t', ht', hq⟩)
        · exact ⟨t, List.Mem.head _, h⟩
        · exact ⟨t', List.Mem.tail _ ht', hq⟩
      · rintro ⟨t', ht', hq⟩
        rw [List.mem_cons] at ht'
        rcases ht' with rfl | ht'
        · exact Or.inl hq
        · exact Or.inr ⟨t', ht', hq⟩

/-- **Tree-Level Oracle-Table Substitution Lemma (`ndetTree_oracle_table_eval_eq`):**
If two oracles `A` and `A'` agree on every string in `t.allTreeQueries A`, then `t.eval A' = t.eval A`
AND `t.allTreeQueries A' = t.allTreeQueries A`. -/
theorem oracle_table_eval_eq {A A' : Word → Bool} (t : NDetOracleTree)
    (hagree : ∀ q ∈ t.allTreeQueries A, A' q = A q) :
    t.eval A' = t.eval A ∧ t.allTreeQueries A' = t.allTreeQueries A := by
  induction t with
  | leaf b => simp [eval, allTreeQueries]
  | choice l r ihl ihr =>
    have hl := ihl fun q hq => hagree q (by simp [allTreeQueries, hq])
    have hr := ihr fun q hq => hagree q (by simp [allTreeQueries, hq])
    simp [eval, allTreeQueries, hl.1, hr.1, hl.2, hr.2]
  | query q lo hi ihlo ihhi =>
    have hq : A' q = A q := hagree q (by simp [allTreeQueries])
    have htail : ∀ q' ∈ (if A q then hi.allTreeQueries A else lo.allTreeQueries A), A' q' = A q' :=
      fun q' hq' => hagree q' (by simp [allTreeQueries, hq'])
    cases hAq : A q
    · rw [hAq] at hq htail
      simp only [Bool.false_eq_true, ↓reduceIte] at htail
      obtain ⟨he, hqs⟩ := ihlo htail
      simp [eval, allTreeQueries, hq, hAq, he, hqs]
    · rw [hAq] at hq htail
      simp only [↓reduceIte] at htail
      obtain ⟨he, hqs⟩ := ihhi htail
      simp [eval, allTreeQueries, hq, hAq, he, hqs]

/-- First unrecorded oracle query found by left-to-right DFS over a nondeterministic tree
using partial table `tab`. -/
def firstFreshQuery (tab : Word) : NDetOracleTree → Option Word
  | .leaf _ => none
  | .choice l r =>
    match l.firstFreshQuery tab with
    | some q => some q
    | none => r.firstFreshQuery tab
  | .query q lo hi =>
    match tableLookup tab q with
    | none => some q
    | some false => lo.firstFreshQuery tab
    | some true => hi.firstFreshQuery tab

/-- Soundness of `NDetOracleTree.firstFreshQuery`: any returned `q` is in `t.allTreeQueries A`
and outside `tableDom tab`. -/
theorem firstFreshQuery_sound {A : Word → Bool} {tab : Word}
    (hcon : TableConsistent A tab) (t : NDetOracleTree) {q : Word}
    (h : t.firstFreshQuery tab = some q) :
    q ∈ t.allTreeQueries A ∧ q ∉ tableDom tab := by
  induction t with
  | leaf _ => simp [firstFreshQuery] at h
  | choice l r ihl ihr =>
    simp only [firstFreshQuery] at h
    cases hl : l.firstFreshQuery tab with
    | some ql =>
      rw [hl] at h
      have hql : ql = q := Option.some.inj h
      subst hql
      obtain ⟨hm, hnf⟩ := ihl hl
      exact ⟨by simp [allTreeQueries, hm], hnf⟩
    | none =>
      rw [hl] at h
      obtain ⟨hm, hnf⟩ := ihr h
      exact ⟨by simp [allTreeQueries, hm], hnf⟩
  | query q0 lo hi ihlo ihhi =>
    simp only [firstFreshQuery] at h
    cases hlu : tableLookup tab q0 with
    | none =>
      rw [hlu] at h
      have hq : q0 = q := Option.some.inj h
      subst hq
      refine ⟨by simp [allTreeQueries], ?_⟩
      intro hmem
      have hsome := (tableLookup_isSome_iff_mem_tableDom tab q0).mpr hmem
      simp [hlu] at hsome
    | some b =>
      rw [hlu] at h
      have hAb : A q0 = b := hcon q0 b hlu
      cases b
      · obtain ⟨hm, hnf⟩ := ihlo h
        exact ⟨by simp [allTreeQueries, hAb, hm], hnf⟩
      · obtain ⟨hm, hnf⟩ := ihhi h
        exact ⟨by simp [allTreeQueries, hAb, hm], hnf⟩

/-- Completeness of `NDetOracleTree.firstFreshQuery`: returning `none` guarantees that `tab`
covers `t.allTreeQueries A` and `t.eval (tableOracle tab) = t.eval A`. -/
theorem firstFreshQuery_complete {A : Word → Bool} {tab : Word}
    (hcon : TableConsistent A tab) (t : NDetOracleTree)
    (h : t.firstFreshQuery tab = none) :
    (∀ q ∈ t.allTreeQueries A, q ∈ tableDom tab) ∧
      t.eval (tableOracle tab) = t.eval A := by
  have hall : ∀ q ∈ t.allTreeQueries A, q ∈ tableDom tab := by
    induction t with
    | leaf _ => simp [allTreeQueries]
    | choice l r ihl ihr =>
      simp only [firstFreshQuery] at h
      cases hl : l.firstFreshQuery tab with
      | some _ => rw [hl] at h; simp at h
      | none =>
        rw [hl] at h
        intro q hq
        simp only [allTreeQueries, List.mem_append] at hq
        rcases hq with hql | hqr
        · exact ihl hl q hql
        · exact ihr h q hqr
    | query q0 lo hi ihlo ihhi =>
      simp only [firstFreshQuery] at h
      cases hlu : tableLookup tab q0 with
      | none => rw [hlu] at h; simp at h
      | some b =>
        rw [hlu] at h
        have hAb : A q0 = b := hcon q0 b hlu
        have hq0 : q0 ∈ tableDom tab :=
          (tableLookup_isSome_iff_mem_tableDom tab q0).mp (by simp [hlu])
        intro q hq
        simp only [allTreeQueries, List.mem_cons] at hq
        rcases hq with rfl | htail
        · exact hq0
        · cases b
          · simp [hAb] at htail; exact ihlo h q htail
          · simp [hAb] at htail; exact ihhi h q htail
  exact ⟨hall, (oracle_table_eval_eq t fun q hq =>
    tableOracle_eq_of_consistent hcon (hall q hq)).1⟩

end NDetOracleTree

/-! ## Section 4: Concrete Uniform Polynomial-Time Oracle Programs -/

/-- Bounded-cap iteration helper: runs `n` iterations of `s ↦ (f s).take cap` from `s0.take cap`. -/
def iterLoop (f : Word → Word) (cap : Nat) (s0 : Word) : Nat → Word
  | 0 => s0.take cap
  | n + 1 => (f (iterLoop f cap s0 n)).take cap

/-- Exact cumulative query list emitted during `n` iterations of `iterLoop`. -/
def iterQueries (f : Word → Word) (qf : Word → List Word) (cap : Nat) (s0 : Word) :
    Nat → List Word
  | 0 => []
  | n + 1 => iterQueries f qf cap s0 n ++ qf (iterLoop f cap s0 n)

/-- Length invariant: `iterLoop` always produces a word of length at most `cap`. -/
theorem iterLoop_length_le (f : Word → Word) (cap : Nat) (s0 : Word) (n : Nat) :
    (iterLoop f cap s0 n).length ≤ cap := by
  cases n <;> simp [iterLoop]

/-- Compiles `n` steps of `iterLoop` into a single adaptive `DetOracleValTree Word`. -/
def iterCompile (compileStep : Word → DetOracleValTree Word) (cap : Nat)
    (s0 : Word) : Nat → DetOracleValTree Word
  | 0 => .leaf (s0.take cap)
  | n + 1 => (iterCompile compileStep cap s0 n).bind fun s =>
      (compileStep s).map fun s' => s'.take cap

/-- Evaluation soundness for `iterCompile`. -/
theorem iterCompile_eval (A : Word → Bool) (f : Word → Word)
    (compileStep : Word → DetOracleValTree Word)
    (hstep : ∀ s, (compileStep s).eval A = f s)
    (cap : Nat) (s0 : Word) (n : Nat) :
    (iterCompile compileStep cap s0 n).eval A = iterLoop f cap s0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [iterCompile, iterLoop, ih, hstep]

/-- Query-trace soundness for `iterCompile`. -/
theorem iterCompile_pathQueries (A : Word → Bool) (f : Word → Word)
    (qf : Word → List Word) (compileStep : Word → DetOracleValTree Word)
    (hstep : ∀ s, (compileStep s).eval A = f s)
    (hq : ∀ s, (compileStep s).pathQueries A = qf s)
    (cap : Nat) (s0 : Word) (n : Nat) :
    (iterCompile compileStep cap s0 n).pathQueries A = iterQueries f qf cap s0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [iterCompile, iterQueries, ih, iterCompile_eval A f compileStep hstep, hq]

mutual
  /-- Concrete countable uniform syntax for polynomial-time word-to-word oracle programs
  with Cobham length-capped bounded iteration (`iter`). -/
  inductive PolyOracleWord : Type where
    | id : PolyOracleWord
    | const : Word → PolyOracleWord
    | cons : Bool → PolyOracleWord → PolyOracleWord
    | tail : PolyOracleWord → PolyOracleWord
    | append : PolyOracleWord → PolyOracleWord → PolyOracleWord
    | pair : PolyOracleWord → PolyOracleWord → PolyOracleWord
    | fst : PolyOracleWord → PolyOracleWord
    | snd : PolyOracleWord → PolyOracleWord
    | takeLen : PolyOracleWord → PolyOracleWord → PolyOracleWord
    | polyPad : Nat → Nat → PolyOracleWord → PolyOracleWord
    | ite : PolyOracleBool → PolyOracleWord → PolyOracleWord → PolyOracleWord
    | comp : PolyOracleWord → PolyOracleWord → PolyOracleWord
    | iter : PolyOracleWord → PolyOracleWord → PolyOracleWord → PolyOracleWord → PolyOracleWord
    deriving DecidableEq

  /-- Concrete countable uniform syntax for polynomial-time Boolean oracle predicates. -/
  inductive PolyOracleBool : Type where
    | const : Bool → PolyOracleBool
    | eq : PolyOracleWord → PolyOracleWord → PolyOracleBool
    | leLen : PolyOracleWord → PolyOracleWord → PolyOracleBool
    | isPrefix : PolyOracleWord → PolyOracleWord → PolyOracleBool
    | isTally : PolyOracleWord → PolyOracleBool
    | headIsTrue : PolyOracleWord → PolyOracleBool
    | tableHas : PolyOracleWord → PolyOracleWord → PolyOracleBool
    | tableGet : PolyOracleWord → PolyOracleWord → PolyOracleBool
    | not : PolyOracleBool → PolyOracleBool
    | and : PolyOracleBool → PolyOracleBool → PolyOracleBool
    | or : PolyOracleBool → PolyOracleBool → PolyOracleBool
    | ite : PolyOracleBool → PolyOracleBool → PolyOracleBool → PolyOracleBool
    | query : PolyOracleWord → PolyOracleBool
    | comp : PolyOracleBool → PolyOracleWord → PolyOracleBool
    deriving DecidableEq
end

mutual
  /-- Syntactic predicate asserting that a `PolyOracleWord` contains zero `.query` nodes. -/
  def IsOracleFreeW : PolyOracleWord → Prop
    | .id => True
    | .const _ => True
    | .cons _ e => IsOracleFreeW e
    | .tail e => IsOracleFreeW e
    | .append e₁ e₂ => IsOracleFreeW e₁ ∧ IsOracleFreeW e₂
    | .pair e₁ e₂ => IsOracleFreeW e₁ ∧ IsOracleFreeW e₂
    | .fst e => IsOracleFreeW e
    | .snd e => IsOracleFreeW e
    | .takeLen eB e => IsOracleFreeW eB ∧ IsOracleFreeW e
    | .polyPad _ _ e => IsOracleFreeW e
    | .ite b e₁ e₂ => IsOracleFreeB b ∧ IsOracleFreeW e₁ ∧ IsOracleFreeW e₂
    | .comp e₁ e₂ => IsOracleFreeW e₁ ∧ IsOracleFreeW e₂
    | .iter eS eC init step =>
      IsOracleFreeW eS ∧ IsOracleFreeW eC ∧ IsOracleFreeW init ∧ IsOracleFreeW step

  /-- Syntactic predicate asserting that a `PolyOracleBool` contains zero `.query` nodes. -/
  def IsOracleFreeB : PolyOracleBool → Prop
    | .const _ => True
    | .eq e₁ e₂ => IsOracleFreeW e₁ ∧ IsOracleFreeW e₂
    | .leLen e₁ e₂ => IsOracleFreeW e₁ ∧ IsOracleFreeW e₂
    | .isPrefix e₁ e₂ => IsOracleFreeW e₁ ∧ IsOracleFreeW e₂
    | .isTally e => IsOracleFreeW e
    | .headIsTrue e => IsOracleFreeW e
    | .tableHas eT eQ => IsOracleFreeW eT ∧ IsOracleFreeW eQ
    | .tableGet eT eQ => IsOracleFreeW eT ∧ IsOracleFreeW eQ
    | .not p => IsOracleFreeB p
    | .and p₁ p₂ => IsOracleFreeB p₁ ∧ IsOracleFreeB p₂
    | .or p₁ p₂ => IsOracleFreeB p₁ ∧ IsOracleFreeB p₂
    | .ite b p₁ p₂ => IsOracleFreeB b ∧ IsOracleFreeB p₁ ∧ IsOracleFreeB p₂
    | .query _ => False
    | .comp p e => IsOracleFreeB p ∧ IsOracleFreeW e
end

mutual
  /-- Executable denotational evaluator for `PolyOracleWord` relative to oracle `A`. -/
  def evalW (A : Word → Bool) : PolyOracleWord → Word → Word
    | .id, x => x
    | .const w, _ => w
    | .cons b e, x => b :: evalW A e x
    | .tail e, x => (evalW A e x).tail
    | .append e₁ e₂, x => evalW A e₁ x ++ evalW A e₂ x
    | .pair e₁ e₂, x => pairWord (evalW A e₁ x) (evalW A e₂ x)
    | .fst e, x => ((unpairWord (evalW A e x)).map Prod.fst).getD []
    | .snd e, x => ((unpairWord (evalW A e x)).map Prod.snd).getD []
    | .takeLen eB e, x => (evalW A e x).take (evalW A eB x).length
    | .polyPad c d e, x => List.replicate (c * ((evalW A e x).length + 1) ^ d) true
    | .ite b e₁ e₂, x => if evalB A b x then evalW A e₁ x else evalW A e₂ x
    | .comp e₁ e₂, x => evalW A e₁ (evalW A e₂ x)
    | .iter eS eC init step, x =>
      iterLoop (fun s => evalW A step (pairWord x s))
        (evalW A eC x).length (evalW A init x) (evalW A eS x).length

  /-- Executable denotational evaluator for `PolyOracleBool` relative to oracle `A`. -/
  def evalB (A : Word → Bool) : PolyOracleBool → Word → Bool
    | .const b, _ => b
    | .eq e₁ e₂, x => evalW A e₁ x == evalW A e₂ x
    | .leLen e₁ e₂, x => decide ((evalW A e₁ x).length ≤ (evalW A e₂ x).length)
    | .isPrefix e₁ e₂, x => decide ((evalW A e₁ x) <+: (evalW A e₂ x))
    | .isTally e, x => (evalW A e x).all (· == true)
    | .headIsTrue e, x =>
      match evalW A e x with
      | true :: _ => true
      | _ => false
    | .tableHas eT eQ, x => (tableLookup (evalW A eT x) (evalW A eQ x)).isSome
    | .tableGet eT eQ, x => (tableLookup (evalW A eT x) (evalW A eQ x)).getD false
    | .not p, x => !(evalB A p x)
    | .and p₁ p₂, x => evalB A p₁ x && evalB A p₂ x
    | .or p₁ p₂, x => evalB A p₁ x || evalB A p₂ x
    | .ite b p₁ p₂, x => if evalB A b x then evalB A p₁ x else evalB A p₂ x
    | .query e, x => A (evalW A e x)
    | .comp p e, x => evalB A p (evalW A e x)
end

mutual
  /-- Exact ordered list of oracle queries issued while evaluating `PolyOracleWord`. -/
  def queriesW (A : Word → Bool) : PolyOracleWord → Word → List Word
    | .id, _ => []
    | .const _, _ => []
    | .cons _ e, x => queriesW A e x
    | .tail e, x => queriesW A e x
    | .append e₁ e₂, x => queriesW A e₁ x ++ queriesW A e₂ x
    | .pair e₁ e₂, x => queriesW A e₁ x ++ queriesW A e₂ x
    | .fst e, x => queriesW A e x
    | .snd e, x => queriesW A e x
    | .takeLen eB e, x => queriesW A eB x ++ queriesW A e x
    | .polyPad _ _ e, x => queriesW A e x
    | .ite b e₁ e₂, x =>
      queriesB A b x ++ (if evalB A b x then queriesW A e₁ x else queriesW A e₂ x)
    | .comp e₁ e₂, x => queriesW A e₂ x ++ queriesW A e₁ (evalW A e₂ x)
    | .iter eS eC init step, x =>
      queriesW A eS x ++ queriesW A eC x ++ queriesW A init x ++
        iterQueries (fun s => evalW A step (pairWord x s))
          (fun s => queriesW A step (pairWord x s))
          (evalW A eC x).length (evalW A init x) (evalW A eS x).length

  /-- Exact ordered list of oracle queries issued while evaluating `PolyOracleBool`. -/
  def queriesB (A : Word → Bool) : PolyOracleBool → Word → List Word
    | .const _, _ => []
    | .eq e₁ e₂, x => queriesW A e₁ x ++ queriesW A e₂ x
    | .leLen e₁ e₂, x => queriesW A e₁ x ++ queriesW A e₂ x
    | .isPrefix e₁ e₂, x => queriesW A e₁ x ++ queriesW A e₂ x
    | .isTally e, x => queriesW A e x
    | .headIsTrue e, x => queriesW A e x
    | .tableHas eT eQ, x => queriesW A eT x ++ queriesW A eQ x
    | .tableGet eT eQ, x => queriesW A eT x ++ queriesW A eQ x
    | .not p, x => queriesB A p x
    | .and p₁ p₂, x => queriesB A p₁ x ++ queriesB A p₂ x
    | .or p₁ p₂, x => queriesB A p₁ x ++ queriesB A p₂ x
    | .ite b p₁ p₂, x =>
      queriesB A b x ++ (if evalB A b x then queriesB A p₁ x else queriesB A p₂ x)
    | .query e, x => queriesW A e x ++ [evalW A e x]
    | .comp p e, x => queriesW A e x ++ queriesB A p (evalW A e x)
end

mutual
  /-- Compiles a `PolyOracleWord` on input `x` into a concrete adaptive `DetOracleValTree Word`. -/
  def compileW : PolyOracleWord → Word → DetOracleValTree Word
    | .id, x => .leaf x
    | .const w, _ => .leaf w
    | .cons b e, x => (compileW e x).map (b :: ·)
    | .tail e, x => (compileW e x).map List.tail
    | .append e₁ e₂, x => (compileW e₁ x).bind fun w₁ => (compileW e₂ x).map (w₁ ++ ·)
    | .pair e₁ e₂, x => (compileW e₁ x).bind fun w₁ => (compileW e₂ x).map (pairWord w₁ ·)
    | .fst e, x => (compileW e x).map fun w => ((unpairWord w).map Prod.fst).getD []
    | .snd e, x => (compileW e x).map fun w => ((unpairWord w).map Prod.snd).getD []
    | .takeLen eB e, x => (compileW eB x).bind fun wb => (compileW e x).map (·.take wb.length)
    | .polyPad c d e, x =>
      (compileW e x).map fun w => List.replicate (c * (w.length + 1) ^ d) true
    | .ite b e₁ e₂, x =>
      (compileB b x).bind fun cond => if cond then compileW e₁ x else compileW e₂ x
    | .comp e₁ e₂, x => (compileW e₂ x).bind fun w₂ => compileW e₁ w₂
    | .iter eS eC init step, x =>
      (compileW eS x).bind fun wS =>
        (compileW eC x).bind fun wC =>
          (compileW init x).bind fun wI =>
            iterCompile (fun s => compileW step (pairWord x s)) wC.length wI wS.length

  /-- Compiles a `PolyOracleBool` on input `x` into a concrete adaptive `DetOracleTree`. -/
  def compileB : PolyOracleBool → Word → DetOracleTree
    | .const b, _ => .leaf b
    | .eq e₁ e₂, x => (compileW e₁ x).bind fun w₁ => (compileW e₂ x).map (w₁ == ·)
    | .leLen e₁ e₂, x =>
      (compileW e₁ x).bind fun w₁ => (compileW e₂ x).map fun w₂ => decide (w₁.length ≤ w₂.length)
    | .isPrefix e₁ e₂, x =>
      (compileW e₁ x).bind fun w₁ => (compileW e₂ x).map fun w₂ => decide (w₁ <+: w₂)
    | .isTally e, x => (compileW e x).map fun w => w.all (· == true)
    | .headIsTrue e, x =>
      (compileW e x).map fun w => match w with | true :: _ => true | _ => false
    | .tableHas eT eQ, x =>
      (compileW eT x).bind fun wT => (compileW eQ x).map fun wQ => (tableLookup wT wQ).isSome
    | .tableGet eT eQ, x =>
      (compileW eT x).bind fun wT => (compileW eQ x).map fun wQ => (tableLookup wT wQ).getD false
    | .not p, x => (compileB p x).map (!·)
    | .and p₁ p₂, x => (compileB p₁ x).bind fun b₁ => (compileB p₂ x).map (b₁ && ·)
    | .or p₁ p₂, x => (compileB p₁ x).bind fun b₁ => (compileB p₂ x).map (b₁ || ·)
    | .ite b p₁ p₂, x =>
      (compileB b x).bind fun cond => if cond then compileB p₁ x else compileB p₂ x
    | .query e, x => (compileW e x).bind fun q => .query q (.leaf false) (.leaf true)
    | .comp p e, x => (compileW e x).bind fun w => compileB p w
end

/-- Exact equivalence between `compileW`/`compileB` and `evalW`/`evalB` + `queriesW`/`queriesB`. -/
theorem compile_sound (A : Word → Bool) :
    (∀ e x, (compileW e x).eval A = evalW A e x ∧
      (compileW e x).pathQueries A = queriesW A e x) ∧
    (∀ p x, (compileB p x).eval A = evalB A p x ∧
      (compileB p x).pathQueries A = queriesB A p x) := by
  refine ⟨?_, ?_⟩
  · intro e
    exact PolyOracleWord.rec
      (motive_1 := fun e => ∀ x, (compileW e x).eval A = evalW A e x ∧
        (compileW e x).pathQueries A = queriesW A e x)
      (motive_2 := fun p => ∀ x, (compileB p x).eval A = evalB A p x ∧
        (compileB p x).pathQueries A = queriesB A p x)
      (fun x => ⟨rfl, rfl⟩)
      (fun w x => ⟨rfl, rfl⟩)
      (fun b e ih x => by simp [compileW, evalW, queriesW, (ih x).1, (ih x).2])
      (fun e ih x => by simp [compileW, evalW, queriesW, (ih x).1, (ih x).2])
      (fun e₁ e₂ ih₁ ih₂ x => by
        simp [compileW, evalW, queriesW, (ih₁ x).1, (ih₁ x).2, (ih₂ x).1, (ih₂ x).2])
      (fun e₁ e₂ ih₁ ih₂ x => by
        simp [compileW, evalW, queriesW, (ih₁ x).1, (ih₁ x).2, (ih₂ x).1, (ih₂ x).2])
      (fun e ih x => by simp [compileW, evalW, queriesW, (ih x).1, (ih x).2])
      (fun e ih x => by simp [compileW, evalW, queriesW, (ih x).1, (ih x).2])
      (fun eB e ihB ih x => by
        simp [compileW, evalW, queriesW, (ihB x).1, (ihB x).2, (ih x).1, (ih x).2])
      (fun c d e ih x => by simp [compileW, evalW, queriesW, (ih x).1, (ih x).2])
      (fun b e₁ e₂ ihb ih₁ ih₂ x => by
        simp only [compileW, DetOracleValTree.eval_bind, DetOracleValTree.pathQueries_bind,
          (ihb x).1, (ihb x).2, evalW, queriesW]
        split_ifs
        · exact ⟨(ih₁ x).1, by simp [(ih₁ x).2]⟩
        · exact ⟨(ih₂ x).1, by simp [(ih₂ x).2]⟩)
      (fun e₁ e₂ ih₁ ih₂ x => by
        simp [compileW, evalW, queriesW, (ih₂ x).1, (ih₂ x).2, (ih₁ _).1, (ih₁ _).2])
      (fun eS eC init step ihS ihC ihI ihSt x => by
        simp only [compileW, DetOracleValTree.eval_bind, DetOracleValTree.pathQueries_bind,
          (ihS x).1, (ihS x).2, (ihC x).1, (ihC x).2, (ihI x).1, (ihI x).2,
          evalW, queriesW, List.append_assoc]
        refine ⟨iterCompile_eval A _ _ (fun s => (ihSt (pairWord x s)).1) _ _ _, ?_⟩
        rw [iterCompile_pathQueries A _ _ _ (fun s => (ihSt (pairWord x s)).1)
          (fun s => (ihSt (pairWord x s)).2)])
      (fun b x => ⟨rfl, rfl⟩)
      (fun e₁ e₂ ih₁ ih₂ x => by
        simp [compileB, evalB, queriesB, (ih₁ x).1, (ih₁ x).2, (ih₂ x).1, (ih₂ x).2])
      (fun e₁ e₂ ih₁ ih₂ x => by
        simp [compileB, evalB, queriesB, (ih₁ x).1, (ih₁ x).2, (ih₂ x).1, (ih₂ x).2])
      (fun e₁ e₂ ih₁ ih₂ x => by
        simp [compileB, evalB, queriesB, (ih₁ x).1, (ih₁ x).2, (ih₂ x).1, (ih₂ x).2])
      (fun e ih x => by simp [compileB, evalB, queriesB, (ih x).1, (ih x).2])
      (fun e ih x => by simp [compileB, evalB, queriesB, (ih x).1, (ih x).2])
      (fun eT eQ ihT ihQ x => by
        simp [compileB, evalB, queriesB, (ihT x).1, (ihT x).2, (ihQ x).1, (ihQ x).2])
      (fun eT eQ ihT ihQ x => by
        simp [compileB, evalB, queriesB, (ihT x).1, (ihT x).2, (ihQ x).1, (ihQ x).2])
      (fun p ih x => by simp [compileB, evalB, queriesB, (ih x).1, (ih x).2])
      (fun p₁ p₂ ih₁ ih₂ x => by
        simp [compileB, evalB, queriesB, (ih₁ x).1, (ih₁ x).2, (ih₂ x).1, (ih₂ x).2])
      (fun p₁ p₂ ih₁ ih₂ x => by
        simp [compileB, evalB, queriesB, (ih₁ x).1, (ih₁ x).2, (ih₂ x).1, (ih₂ x).2])
      (fun b p₁ p₂ ihb ih₁ ih₂ x => by
        simp only [compileB, DetOracleValTree.eval_bind, DetOracleValTree.pathQueries_bind,
          (ihb x).1, (ihb x).2, evalB, queriesB]
        split_ifs
        · exact ⟨(ih₁ x).1, by simp [(ih₁ x).2]⟩
        · exact ⟨(ih₂ x).1, by simp [(ih₂ x).2]⟩)
      (fun e ih x => by
        simp only [compileB, DetOracleValTree.eval_bind, DetOracleValTree.pathQueries_bind,
          (ih x).1, (ih x).2, DetOracleValTree.eval, DetOracleValTree.pathQueries, evalB, queriesB]
        cases A (evalW A e x) <;> simp)
      (fun p e ihp ihe x => by
        simp [compileB, evalB, queriesB, (ihe x).1, (ihe x).2, (ihp _).1, (ihp _).2])
      e
  · intro p
    exact PolyOracleBool.rec
      (motive_1 := fun e => ∀ x, (compileW e x).eval A = evalW A e x ∧
        (compileW e x).pathQueries A = queriesW A e x)
      (motive_2 := fun p => ∀ x, (compileB p x).eval A = evalB A p x ∧
        (compileB p x).pathQueries A = queriesB A p x)
      (fun x => ⟨rfl, rfl⟩)
      (fun w x => ⟨rfl, rfl⟩)
      (fun b e ih x => by simp [compileW, evalW, queriesW, (ih x).1, (ih x).2])
      (fun e ih x => by simp [compileW, evalW, queriesW, (ih x).1, (ih x).2])
      (fun e₁ e₂ ih₁ ih₂ x => by
        simp [compileW, evalW, queriesW, (ih₁ x).1, (ih₁ x).2, (ih₂ x).1, (ih₂ x).2])
      (fun e₁ e₂ ih₁ ih₂ x => by
        simp [compileW, evalW, queriesW, (ih₁ x).1, (ih₁ x).2, (ih₂ x).1, (ih₂ x).2])
      (fun e ih x => by simp [compileW, evalW, queriesW, (ih x).1, (ih x).2])
      (fun e ih x => by simp [compileW, evalW, queriesW, (ih x).1, (ih x).2])
      (fun eB e ihB ih x => by
        simp [compileW, evalW, queriesW, (ihB x).1, (ihB x).2, (ih x).1, (ih x).2])
      (fun c d e ih x => by simp [compileW, evalW, queriesW, (ih x).1, (ih x).2])
      (fun b e₁ e₂ ihb ih₁ ih₂ x => by
        simp only [compileW, DetOracleValTree.eval_bind, DetOracleValTree.pathQueries_bind,
          (ihb x).1, (ihb x).2, evalW, queriesW]
        split_ifs
        · exact ⟨(ih₁ x).1, by simp [(ih₁ x).2]⟩
        · exact ⟨(ih₂ x).1, by simp [(ih₂ x).2]⟩)
      (fun e₁ e₂ ih₁ ih₂ x => by
        simp [compileW, evalW, queriesW, (ih₂ x).1, (ih₂ x).2, (ih₁ _).1, (ih₁ _).2])
      (fun eS eC init step ihS ihC ihI ihSt x => by
        simp only [compileW, DetOracleValTree.eval_bind, DetOracleValTree.pathQueries_bind,
          (ihS x).1, (ihS x).2, (ihC x).1, (ihC x).2, (ihI x).1, (ihI x).2,
          evalW, queriesW, List.append_assoc]
        refine ⟨iterCompile_eval A _ _ (fun s => (ihSt (pairWord x s)).1) _ _ _, ?_⟩
        rw [iterCompile_pathQueries A _ _ _ (fun s => (ihSt (pairWord x s)).1)
          (fun s => (ihSt (pairWord x s)).2)])
      (fun b x => ⟨rfl, rfl⟩)
      (fun e₁ e₂ ih₁ ih₂ x => by
        simp [compileB, evalB, queriesB, (ih₁ x).1, (ih₁ x).2, (ih₂ x).1, (ih₂ x).2])
      (fun e₁ e₂ ih₁ ih₂ x => by
        simp [compileB, evalB, queriesB, (ih₁ x).1, (ih₁ x).2, (ih₂ x).1, (ih₂ x).2])
      (fun e₁ e₂ ih₁ ih₂ x => by
        simp [compileB, evalB, queriesB, (ih₁ x).1, (ih₁ x).2, (ih₂ x).1, (ih₂ x).2])
      (fun e ih x => by simp [compileB, evalB, queriesB, (ih x).1, (ih x).2])
      (fun e ih x => by simp [compileB, evalB, queriesB, (ih x).1, (ih x).2])
      (fun eT eQ ihT ihQ x => by
        simp [compileB, evalB, queriesB, (ihT x).1, (ihT x).2, (ihQ x).1, (ihQ x).2])
      (fun eT eQ ihT ihQ x => by
        simp [compileB, evalB, queriesB, (ihT x).1, (ihT x).2, (ihQ x).1, (ihQ x).2])
      (fun p ih x => by simp [compileB, evalB, queriesB, (ih x).1, (ih x).2])
      (fun p₁ p₂ ih₁ ih₂ x => by
        simp [compileB, evalB, queriesB, (ih₁ x).1, (ih₁ x).2, (ih₂ x).1, (ih₂ x).2])
      (fun p₁ p₂ ih₁ ih₂ x => by
        simp [compileB, evalB, queriesB, (ih₁ x).1, (ih₁ x).2, (ih₂ x).1, (ih₂ x).2])
      (fun b p₁ p₂ ihb ih₁ ih₂ x => by
        simp only [compileB, DetOracleValTree.eval_bind, DetOracleValTree.pathQueries_bind,
          (ihb x).1, (ihb x).2, evalB, queriesB]
        split_ifs
        · exact ⟨(ih₁ x).1, by simp [(ih₁ x).2]⟩
        · exact ⟨(ih₂ x).1, by simp [(ih₂ x).2]⟩)
      (fun e ih x => by
        simp only [compileB, DetOracleValTree.eval_bind, DetOracleValTree.pathQueries_bind,
          (ih x).1, (ih x).2, DetOracleValTree.eval, DetOracleValTree.pathQueries, evalB, queriesB]
        cases A (evalW A e x) <;> simp)
      (fun p e ihp ihe x => by
        simp [compileB, evalB, queriesB, (ihe x).1, (ihe x).2, (ihp _).1, (ihp _).2])
      p

/-- Compiled `DetOracleTree` evaluates identically to `evalB`. -/
@[simp] theorem compileB_eval (A : Word → Bool) (p : PolyOracleBool) (x : Word) :
    (compileB p x).eval A = evalB A p x :=
  ((compile_sound A).2 p x).1

/-- Compiled `DetOracleTree` issues the exact same query list as `queriesB`. -/
@[simp] theorem compileB_pathQueries (A : Word → Bool) (p : PolyOracleBool) (x : Word) :
    (compileB p x).pathQueries A = queriesB A p x :=
  ((compile_sound A).2 p x).2

/-- Oracle-agreement invariance for `PolyOracleBool`: if `A'` agrees with `A` on `queriesB A p x`,
then `evalB A' p x = evalB A p x` and `queriesB A' p x = queriesB A p x`. -/
theorem evalB_and_queriesB_congr {A A' : Word → Bool} (p : PolyOracleBool) (x : Word)
    (hagree : ∀ q ∈ queriesB A p x, A' q = A q) :
    evalB A' p x = evalB A p x ∧ queriesB A' p x = queriesB A p x := by
  have h := DetOracleValTree.eval_and_queries_congr (compileB p x) (by simpa using hagree)
  simpa using h

/-- Oracle-free `PolyOracleWord` programs emit zero oracle queries and are oracle-independent. -/
theorem oracleFree_eval_and_queries :
    (∀ e, IsOracleFreeW e → ∀ A A' x,
      queriesW A e x = [] ∧ evalW A' e x = evalW A e x) ∧
    (∀ p, IsOracleFreeB p → ∀ A A' x,
      queriesB A p x = [] ∧ evalB A' p x = evalB A p x) := by
  have hrec : ∀ e, IsOracleFreeW e → ∀ A A' x,
      queriesW A e x = [] ∧ evalW A' e x = evalW A e x := fun e =>
    PolyOracleWord.rec
      (motive_1 := fun e => IsOracleFreeW e → ∀ A A' x,
        queriesW A e x = [] ∧ evalW A' e x = evalW A e x)
      (motive_2 := fun p => IsOracleFreeB p → ∀ A A' x,
        queriesB A p x = [] ∧ evalB A' p x = evalB A p x)
      (fun _ _ _ _ => ⟨rfl, rfl⟩)
      (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
      (fun b e ih hf A A' x => by
        obtain ⟨hq, he⟩ := ih hf A A' x
        exact ⟨hq, by simp [evalW, he]⟩)
      (fun e ih hf A A' x => by
        obtain ⟨hq, he⟩ := ih hf A A' x
        exact ⟨hq, by simp [evalW, he]⟩)
      (fun e₁ e₂ ih₁ ih₂ hf A A' x => by
        obtain ⟨hq₁, he₁⟩ := ih₁ hf.1 A A' x
        obtain ⟨hq₂, he₂⟩ := ih₂ hf.2 A A' x
        exact ⟨by simp [queriesW, hq₁, hq₂], by simp [evalW, he₁, he₂]⟩)
      (fun e₁ e₂ ih₁ ih₂ hf A A' x => by
        obtain ⟨hq₁, he₁⟩ := ih₁ hf.1 A A' x
        obtain ⟨hq₂, he₂⟩ := ih₂ hf.2 A A' x
        exact ⟨by simp [queriesW, hq₁, hq₂], by simp [evalW, he₁, he₂]⟩)
      (fun e ih hf A A' x => by
        obtain ⟨hq, he⟩ := ih hf A A' x
        exact ⟨hq, by simp [evalW, he]⟩)
      (fun e ih hf A A' x => by
        obtain ⟨hq, he⟩ := ih hf A A' x
        exact ⟨hq, by simp [evalW, he]⟩)
      (fun eB e ihB ih hf A A' x => by
        obtain ⟨hqB, heB⟩ := ihB hf.1 A A' x
        obtain ⟨hq, he⟩ := ih hf.2 A A' x
        exact ⟨by simp [queriesW, hqB, hq], by simp [evalW, heB, he]⟩)
      (fun c d e ih hf A A' x => by
        obtain ⟨hq, he⟩ := ih hf A A' x
        exact ⟨hq, by simp [evalW, he]⟩)
      (fun b e₁ e₂ ihb ih₁ ih₂ hf A A' x => by
        obtain ⟨hqb, heb⟩ := ihb hf.1 A A' x
        obtain ⟨hq₁, he₁⟩ := ih₁ hf.2.1 A A' x
        obtain ⟨hq₂, he₂⟩ := ih₂ hf.2.2 A A' x
        refine ⟨?_, by simp [evalW, heb, he₁, he₂]⟩
        simp only [queriesW, hqb, List.nil_append]
        split_ifs <;> assumption)
      (fun e₁ e₂ ih₁ ih₂ hf A A' x => by
        obtain ⟨hq₂, he₂⟩ := ih₂ hf.2 A A' x
        obtain ⟨hq₁, he₁⟩ := ih₁ hf.1 A A' (evalW A e₂ x)
        exact ⟨by simp [queriesW, hq₂, hq₁], by simp [evalW, he₂, he₁]⟩)
      (fun eS eC init step ihS ihC ihI ihSt hf A A' x => by
        obtain ⟨hqS, heS⟩ := ihS hf.1 A A' x
        obtain ⟨hqC, heC⟩ := ihC hf.2.1 A A' x
        obtain ⟨hqI, heI⟩ := ihI hf.2.2.1 A A' x
        have hstep_q : ∀ s, queriesW A step (pairWord x s) = [] :=
          fun s => (ihSt hf.2.2.2 A A' (pairWord x s)).1
        have hstep_e : ∀ s, evalW A' step (pairWord x s) = evalW A step (pairWord x s) :=
          fun s => (ihSt hf.2.2.2 A A' (pairWord x s)).2
        have hloop_q : ∀ n, iterQueries (fun s => evalW A step (pairWord x s))
            (fun s => queriesW A step (pairWord x s))
            (evalW A eC x).length (evalW A init x) n = [] := by
          intro n
          induction n with
          | zero => rfl
          | succ n ihn =>
            rw [iterQueries, ihn, hstep_q, List.append_nil]
        have hloop_e : ∀ n,
            iterLoop (fun s => evalW A' step (pairWord x s))
              (evalW A eC x).length (evalW A init x) n =
            iterLoop (fun s => evalW A step (pairWord x s))
              (evalW A eC x).length (evalW A init x) n := by
          intro n
          induction n with
          | zero => rfl
          | succ n ihn => rw [iterLoop, iterLoop, ihn, hstep_e]
        exact ⟨by simp [queriesW, hqS, hqC, hqI, hloop_q],
          by simp [evalW, heS, heC, heI, hloop_e]⟩)
      (fun _ _ _ _ _ => ⟨rfl, rfl⟩)
      (fun e₁ e₂ ih₁ ih₂ hf A A' x => by
        obtain ⟨hq₁, he₁⟩ := ih₁ hf.1 A A' x
        obtain ⟨hq₂, he₂⟩ := ih₂ hf.2 A A' x
        exact ⟨by simp [queriesB, hq₁, hq₂], by simp [evalB, he₁, he₂]⟩)
      (fun e₁ e₂ ih₁ ih₂ hf A A' x => by
        obtain ⟨hq₁, he₁⟩ := ih₁ hf.1 A A' x
        obtain ⟨hq₂, he₂⟩ := ih₂ hf.2 A A' x
        exact ⟨by simp [queriesB, hq₁, hq₂], by simp [evalB, he₁, he₂]⟩)
      (fun e₁ e₂ ih₁ ih₂ hf A A' x => by
        obtain ⟨hq₁, he₁⟩ := ih₁ hf.1 A A' x
        obtain ⟨hq₂, he₂⟩ := ih₂ hf.2 A A' x
        exact ⟨by simp [queriesB, hq₁, hq₂], by simp [evalB, he₁, he₂]⟩)
      (fun e ih hf A A' x => by
        obtain ⟨hq, he⟩ := ih hf A A' x
        exact ⟨hq, by simp [evalB, he]⟩)
      (fun e ih hf A A' x => by
        obtain ⟨hq, he⟩ := ih hf A A' x
        exact ⟨hq, by simp [evalB, he]⟩)
      (fun eT eQ ihT ihQ hf A A' x => by
        obtain ⟨hqT, heT⟩ := ihT hf.1 A A' x
        obtain ⟨hqQ, heQ⟩ := ihQ hf.2 A A' x
        exact ⟨by simp [queriesB, hqT, hqQ], by simp [evalB, heT, heQ]⟩)
      (fun eT eQ ihT ihQ hf A A' x => by
        obtain ⟨hqT, heT⟩ := ihT hf.1 A A' x
        obtain ⟨hqQ, heQ⟩ := ihQ hf.2 A A' x
        exact ⟨by simp [queriesB, hqT, hqQ], by simp [evalB, heT, heQ]⟩)
      (fun p ih hf A A' x => by
        obtain ⟨hq, he⟩ := ih hf A A' x
        exact ⟨hq, by simp [evalB, he]⟩)
      (fun p₁ p₂ ih₁ ih₂ hf A A' x => by
        obtain ⟨hq₁, he₁⟩ := ih₁ hf.1 A A' x
        obtain ⟨hq₂, he₂⟩ := ih₂ hf.2 A A' x
        exact ⟨by simp [queriesB, hq₁, hq₂], by simp [evalB, he₁, he₂]⟩)
      (fun p₁ p₂ ih₁ ih₂ hf A A' x => by
        obtain ⟨hq₁, he₁⟩ := ih₁ hf.1 A A' x
        obtain ⟨hq₂, he₂⟩ := ih₂ hf.2 A A' x
        exact ⟨by simp [queriesB, hq₁, hq₂], by simp [evalB, he₁, he₂]⟩)
      (fun b p₁ p₂ ihb ih₁ ih₂ hf A A' x => by
        obtain ⟨hqb, heb⟩ := ihb hf.1 A A' x
        obtain ⟨hq₁, he₁⟩ := ih₁ hf.2.1 A A' x
        obtain ⟨hq₂, he₂⟩ := ih₂ hf.2.2 A A' x
        refine ⟨?_, by simp [evalB, heb, he₁, he₂]⟩
        simp only [queriesB, hqb, List.nil_append]
        split_ifs <;> assumption)
      (fun _ _ hf => False.elim hf)
      (fun p e ihp ihe hf A A' x => by
        obtain ⟨hqe, hee⟩ := ihe hf.2 A A' x
        obtain ⟨hqp, hep⟩ := ihp hf.1 A A' (evalW A e x)
        exact ⟨by simp [queriesB, hqe, hqp], by simp [evalB, hee, hep]⟩)
      e
  refine ⟨hrec, fun p hf A A' x => ?_⟩
  have h := hrec (.ite p (.const [true]) (.const [])) ⟨hf, trivial, trivial⟩ A A' x
  have hqp : queriesB A p x = [] := by
    have hq := h.1
    simp only [queriesW, List.append_eq_nil_iff] at hq
    exact hq.1
  have hep : evalB A' p x = evalB A p x := by
    have he := h.2
    simp only [evalW] at he
    cases hb' : evalB A' p x <;> cases hb : evalB A p x <;> simp [hb', hb] at he ⊢
  exact ⟨hqp, hep⟩

/-- Oracle-free Boolean programs issue zero queries on every oracle. -/
theorem queriesB_eq_nil_of_oracleFree {p : PolyOracleBool} (hf : IsOracleFreeB p)
    (A : Word → Bool) (x : Word) :
    queriesB A p x = [] :=
  (oracleFree_eval_and_queries.2 p hf A A x).1

/-- Oracle-free Boolean programs evaluate identically on all oracles. -/
theorem evalB_oracleFree_congr {p : PolyOracleBool} (hf : IsOracleFreeB p)
    (A A' : Word → Bool) (x : Word) :
    evalB A' p x = evalB A p x :=
  (oracleFree_eval_and_queries.2 p hf A A' x).2

/-- Oracle-free word programs evaluate identically on all oracles. -/
theorem evalW_oracleFree_congr {e : PolyOracleWord} (hf : IsOracleFreeW e)
    (A A' : Word → Bool) (x : Word) :
    evalW A' e x = evalW A e x :=
  (oracleFree_eval_and_queries.1 e hf A A' x).2

mutual
  /-- Syntactic empty-oracle erasure: replaces every `.query e` with `.const false`. -/
  def eraseOracleW : PolyOracleWord → PolyOracleWord
    | .id => .id
    | .const w => .const w
    | .cons b e => .cons b (eraseOracleW e)
    | .tail e => .tail (eraseOracleW e)
    | .append e₁ e₂ => .append (eraseOracleW e₁) (eraseOracleW e₂)
    | .pair e₁ e₂ => .pair (eraseOracleW e₁) (eraseOracleW e₂)
    | .fst e => .fst (eraseOracleW e)
    | .snd e => .snd (eraseOracleW e)
    | .takeLen eB e => .takeLen (eraseOracleW eB) (eraseOracleW e)
    | .polyPad c d e => .polyPad c d (eraseOracleW e)
    | .ite b e₁ e₂ => .ite (eraseOracleB b) (eraseOracleW e₁) (eraseOracleW e₂)
    | .comp e₁ e₂ => .comp (eraseOracleW e₁) (eraseOracleW e₂)
    | .iter eS eC init step =>
      .iter (eraseOracleW eS) (eraseOracleW eC) (eraseOracleW init) (eraseOracleW step)

  /-- Syntactic empty-oracle erasure for `PolyOracleBool`. -/
  def eraseOracleB : PolyOracleBool → PolyOracleBool
    | .const b => .const b
    | .eq e₁ e₂ => .eq (eraseOracleW e₁) (eraseOracleW e₂)
    | .leLen e₁ e₂ => .leLen (eraseOracleW e₁) (eraseOracleW e₂)
    | .isPrefix e₁ e₂ => .isPrefix (eraseOracleW e₁) (eraseOracleW e₂)
    | .isTally e => .isTally (eraseOracleW e)
    | .headIsTrue e => .headIsTrue (eraseOracleW e)
    | .tableHas eT eQ => .tableHas (eraseOracleW eT) (eraseOracleW eQ)
    | .tableGet eT eQ => .tableGet (eraseOracleW eT) (eraseOracleW eQ)
    | .not p => .not (eraseOracleB p)
    | .and p₁ p₂ => .and (eraseOracleB p₁) (eraseOracleB p₂)
    | .or p₁ p₂ => .or (eraseOracleB p₁) (eraseOracleB p₂)
    | .ite b p₁ p₂ => .ite (eraseOracleB b) (eraseOracleB p₁) (eraseOracleB p₂)
    | .query _ => .const false
    | .comp p e => .comp (eraseOracleB p) (eraseOracleW e)
end

/-- `eraseOracleW` and `eraseOracleB` produce oracle-free programs agreeing on `emptyOracle`. -/
theorem eraseOracle_sound :
    (∀ e, IsOracleFreeW (eraseOracleW e) ∧
      ∀ x, evalW emptyOracle (eraseOracleW e) x = evalW emptyOracle e x) ∧
    (∀ p, IsOracleFreeB (eraseOracleB p) ∧
      ∀ x, evalB emptyOracle (eraseOracleB p) x = evalB emptyOracle p x) := by
  have hrec : ∀ e, IsOracleFreeW (eraseOracleW e) ∧
      ∀ x, evalW emptyOracle (eraseOracleW e) x = evalW emptyOracle e x := fun e =>
    PolyOracleWord.rec
      (motive_1 := fun e => IsOracleFreeW (eraseOracleW e) ∧
        ∀ x, evalW emptyOracle (eraseOracleW e) x = evalW emptyOracle e x)
      (motive_2 := fun p => IsOracleFreeB (eraseOracleB p) ∧
        ∀ x, evalB emptyOracle (eraseOracleB p) x = evalB emptyOracle p x)
      ⟨trivial, fun _ => rfl⟩
      (fun _ => ⟨trivial, fun _ => rfl⟩)
      (fun b e ih => ⟨ih.1, fun x => by simp [eraseOracleW, evalW, ih.2]⟩)
      (fun e ih => ⟨ih.1, fun x => by simp [eraseOracleW, evalW, ih.2]⟩)
      (fun e₁ e₂ ih₁ ih₂ => ⟨⟨ih₁.1, ih₂.1⟩, fun x => by simp [eraseOracleW, evalW, ih₁.2, ih₂.2]⟩)
      (fun e₁ e₂ ih₁ ih₂ => ⟨⟨ih₁.1, ih₂.1⟩, fun x => by simp [eraseOracleW, evalW, ih₁.2, ih₂.2]⟩)
      (fun e ih => ⟨ih.1, fun x => by simp [eraseOracleW, evalW, ih.2]⟩)
      (fun e ih => ⟨ih.1, fun x => by simp [eraseOracleW, evalW, ih.2]⟩)
      (fun eB e ihB ih => ⟨⟨ihB.1, ih.1⟩, fun x => by simp [eraseOracleW, evalW, ihB.2, ih.2]⟩)
      (fun c d e ih => ⟨ih.1, fun x => by simp [eraseOracleW, evalW, ih.2]⟩)
      (fun b e₁ e₂ ihb ih₁ ih₂ => ⟨⟨ihb.1, ih₁.1, ih₂.1⟩,
        fun x => by simp [eraseOracleW, evalW, ihb.2, ih₁.2, ih₂.2]⟩)
      (fun e₁ e₂ ih₁ ih₂ => ⟨⟨ih₁.1, ih₂.1⟩, fun x => by simp [eraseOracleW, evalW, ih₁.2, ih₂.2]⟩)
      (fun eS eC init step ihS ihC ihI ihSt => by
        refine ⟨⟨ihS.1, ihC.1, ihI.1, ihSt.1⟩, fun x => ?_⟩
        simp only [eraseOracleW, evalW, ihS.2, ihC.2, ihI.2]
        have hloop : ∀ n,
            iterLoop (fun s => evalW emptyOracle (eraseOracleW step) (pairWord x s))
              (evalW emptyOracle eC x).length (evalW emptyOracle init x) n =
            iterLoop (fun s => evalW emptyOracle step (pairWord x s))
              (evalW emptyOracle eC x).length (evalW emptyOracle init x) n := by
          intro n
          induction n with
          | zero => rfl
          | succ n ihn => rw [iterLoop, iterLoop, ihn, ihSt.2]
        exact hloop _)
      (fun _ => ⟨trivial, fun _ => rfl⟩)
      (fun e₁ e₂ ih₁ ih₂ => ⟨⟨ih₁.1, ih₂.1⟩, fun x => by simp [eraseOracleB, evalB, ih₁.2, ih₂.2]⟩)
      (fun e₁ e₂ ih₁ ih₂ => ⟨⟨ih₁.1, ih₂.1⟩, fun x => by simp [eraseOracleB, evalB, ih₁.2, ih₂.2]⟩)
      (fun e₁ e₂ ih₁ ih₂ => ⟨⟨ih₁.1, ih₂.1⟩, fun x => by simp [eraseOracleB, evalB, ih₁.2, ih₂.2]⟩)
      (fun e ih => ⟨ih.1, fun x => by simp [eraseOracleB, evalB, ih.2]⟩)
      (fun e ih => ⟨ih.1, fun x => by simp [eraseOracleB, evalB, ih.2]⟩)
      (fun eT eQ ihT ihQ => ⟨⟨ihT.1, ihQ.1⟩, fun x => by simp [eraseOracleB, evalB, ihT.2, ihQ.2]⟩)
      (fun eT eQ ihT ihQ => ⟨⟨ihT.1, ihQ.1⟩, fun x => by simp [eraseOracleB, evalB, ihT.2, ihQ.2]⟩)
      (fun p ih => ⟨ih.1, fun x => by simp [eraseOracleB, evalB, ih.2]⟩)
      (fun p₁ p₂ ih₁ ih₂ => ⟨⟨ih₁.1, ih₂.1⟩, fun x => by simp [eraseOracleB, evalB, ih₁.2, ih₂.2]⟩)
      (fun p₁ p₂ ih₁ ih₂ => ⟨⟨ih₁.1, ih₂.1⟩, fun x => by simp [eraseOracleB, evalB, ih₁.2, ih₂.2]⟩)
      (fun b p₁ p₂ ihb ih₁ ih₂ => ⟨⟨ihb.1, ih₁.1, ih₂.1⟩,
        fun x => by simp [eraseOracleB, evalB, ihb.2, ih₁.2, ih₂.2]⟩)
      (fun _ _ => ⟨trivial, fun _ => rfl⟩)
      (fun p e ihp ihe => ⟨⟨ihp.1, ihe.1⟩, fun x => by simp [eraseOracleB, evalB, ihp.2, ihe.2]⟩)
      e
  refine ⟨hrec, fun p => ?_⟩
  have h := hrec (.ite p (.const [true]) (.const []))
  refine ⟨h.1.1, fun x => ?_⟩
  have hx := h.2 x
  simp only [eraseOracleW, evalW] at hx
  cases hb₁ : evalB emptyOracle (eraseOracleB p) x <;>
    cases hb₂ : evalB emptyOracle p x <;> simp [hb₁, hb₂] at hx ⊢

/-! ### Section 4a: Computable Syntactic Polynomial Bounds -/

/-- Helper polynomial addition bound. -/
private theorem poly_add_le {c₁ d₁ c₂ d₂ n : Nat} :
    c₁ * (n + 1) ^ d₁ + c₂ * (n + 1) ^ d₂ ≤ (c₁ + c₂) * (n + 1) ^ (max d₁ d₂) := by
  have h1 : (n + 1) ^ d₁ ≤ (n + 1) ^ (max d₁ d₂) :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _)
  have h2 : (n + 1) ^ d₂ ≤ (n + 1) ^ (max d₁ d₂) :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _)
  have hm1 := Nat.mul_le_mul_left c₁ h1
  have hm2 := Nat.mul_le_mul_left c₂ h2
  rw [Nat.add_mul]
  exact Nat.add_le_add hm1 hm2

/-- Helper polynomial composition bound:
`c₁ * (c₂ * (n + 1)^d₂ + 1)^d₁ ≤ (c₁ * (c₂ + 1)^d₁) * (n + 1)^(d₁ * d₂)`. -/
private theorem poly_comp_le {c₁ d₁ c₂ d₂ n : Nat} :
    c₁ * (c₂ * (n + 1) ^ d₂ + 1) ^ d₁ ≤
      (c₁ * (c₂ + 1) ^ d₁) * (n + 1) ^ (d₁ * d₂) := by
  have hbase : c₂ * (n + 1) ^ d₂ + 1 ≤ (c₂ + 1) * (n + 1) ^ d₂ := by
    have h1 : 1 ≤ (n + 1) ^ d₂ := Nat.one_le_pow d₂ (n + 1) (Nat.succ_pos n)
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left h1 _
  have hpow : (c₂ * (n + 1) ^ d₂ + 1) ^ d₁ ≤ ((c₂ + 1) * (n + 1) ^ d₂) ^ d₁ :=
    Nat.pow_le_pow_left hbase d₁
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm d₂ d₁] at hpow
  have := Nat.mul_le_mul_left c₁ hpow
  simpa [Nat.mul_assoc] using this

/-- Combines two polynomial bounds `(c₁, d₁)` and `(c₂, d₂)` by addition. -/
def polyAdd (p₁ p₂ : Nat × Nat) : Nat × Nat :=
  (p₁.1 + p₂.1, max p₁.2 p₂.2)

/-- Combines two polynomial bounds `(c₁, d₁)` and `(c₂, d₂)` by composition. -/
def polyComp (p₁ p₂ : Nat × Nat) : Nat × Nat :=
  (p₁.1 * (p₂.1 + 1) ^ p₁.2, p₁.2 * p₂.2)

/-- Combines two polynomial bounds `(c₁, d₁)` and `(c₂, d₂)` by multiplication. -/
def polyMul (p₁ p₂ : Nat × Nat) : Nat × Nat :=
  (p₁.1 * p₂.1, p₁.2 + p₂.2)

mutual
  /-- Computes a uniform syntactic polynomial bound `(c, d)` simultaneously bounding output length,
  query count, and maximum query bit-length of `e : PolyOracleWord`. -/
  def polyBoundW : PolyOracleWord → Nat × Nat
    | .id => (1, 1)
    | .const w => (w.length + 1, 0)
    | .cons _ e => let b := polyBoundW e; (b.1 + 1, b.2)
    | .tail e => polyBoundW e
    | .append e₁ e₂ => polyAdd (polyBoundW e₁) (polyBoundW e₂)
    | .pair e₁ e₂ =>
      let b₁ := polyBoundW e₁
      let b₂ := polyBoundW e₂
      (2 * b₁.1 + b₂.1 + 1, max b₁.2 b₂.2)
    | .fst e => polyBoundW e
    | .snd e => polyBoundW e
    | .takeLen eB e => polyAdd (polyBoundW eB) (polyBoundW e)
    | .polyPad c d e =>
      let b := polyBoundW e
      polyAdd b (polyComp (c, d) b)
    | .ite b e₁ e₂ => polyAdd (polyBoundB b) (polyAdd (polyBoundW e₁) (polyBoundW e₂))
    | .comp e₁ e₂ =>
      let b₁ := polyBoundW e₁
      let b₂ := polyBoundW e₂
      polyAdd b₂ (polyComp b₁ b₂)
    | .iter eS eC init step =>
      let bS := polyBoundW eS
      let bC := polyBoundW eC
      let bI := polyBoundW init
      let bSt := polyBoundW step
      let bArg := (2 + bC.1 + 1, max 1 bC.2)
      let bStepOnArg := polyComp bSt bArg
      polyAdd (polyAdd (polyAdd bS bC) bI)
        (polyAdd bStepOnArg (polyMul bS bStepOnArg))

  /-- Computes a uniform syntactic polynomial bound `(c, d)` simultaneously bounding query count
  and maximum query bit-length of `p : PolyOracleBool`. -/
  def polyBoundB : PolyOracleBool → Nat × Nat
    | .const _ => (1, 0)
    | .eq e₁ e₂ => polyAdd (polyBoundW e₁) (polyBoundW e₂)
    | .leLen e₁ e₂ => polyAdd (polyBoundW e₁) (polyBoundW e₂)
    | .isPrefix e₁ e₂ => polyAdd (polyBoundW e₁) (polyBoundW e₂)
    | .isTally e => polyBoundW e
    | .headIsTrue e => polyBoundW e
    | .tableHas eT eQ => polyAdd (polyBoundW eT) (polyBoundW eQ)
    | .tableGet eT eQ => polyAdd (polyBoundW eT) (polyBoundW eQ)
    | .not p => polyBoundB p
    | .and p₁ p₂ => polyAdd (polyBoundB p₁) (polyBoundB p₂)
    | .or p₁ p₂ => polyAdd (polyBoundB p₁) (polyBoundB p₂)
    | .ite b p₁ p₂ => polyAdd (polyBoundB b) (polyAdd (polyBoundB p₁) (polyBoundB p₂))
    | .query e => let b := polyBoundW e; (b.1 + 1, b.2)
    | .comp p e =>
      let bp := polyBoundB p
      let be := polyBoundW e
      polyAdd be (polyComp bp be)
end

/-- Uniform triple bound satisfied by `(polyBoundW e)`. -/
def SatisfiesBoundW (e : PolyOracleWord) (c d : Nat) : Prop :=
  ∀ (A : Word → Bool) (x : Word),
    (evalW A e x).length ≤ c * (x.length + 1) ^ d ∧
    (queriesW A e x).length ≤ c * (x.length + 1) ^ d ∧
    ∀ q ∈ queriesW A e x, q.length ≤ c * (x.length + 1) ^ d

/-- Uniform double bound satisfied by `(polyBoundB p)`. -/
def SatisfiesBoundB (p : PolyOracleBool) (c d : Nat) : Prop :=
  ∀ (A : Word → Bool) (x : Word),
    (queriesB A p x).length ≤ c * (x.length + 1) ^ d ∧
    ∀ q ∈ queriesB A p x, q.length ≤ c * (x.length + 1) ^ d

private theorem poly_mono_left {c₁ c₂ d₁ d₂ n : Nat} (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂) :
    c₁ * (n + 1) ^ d₁ ≤ c₂ * (n + 1) ^ d₂ :=
  Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos n) hd)

private theorem poly_one_le {n d : Nat} : 1 ≤ (n + 1) ^ d :=
  Nat.one_le_pow d (n + 1) (Nat.succ_pos n)

private theorem poly_eval_le_add_left {p₁ p₂ : Nat × Nat} {n : Nat} :
    p₁.1 * (n + 1) ^ p₁.2 ≤ (polyAdd p₁ p₂).1 * (n + 1) ^ (polyAdd p₁ p₂).2 :=
  poly_mono_left (Nat.le_add_right _ _) (Nat.le_max_left _ _)

private theorem poly_eval_le_add_right {p₁ p₂ : Nat × Nat} {n : Nat} :
    p₂.1 * (n + 1) ^ p₂.2 ≤ (polyAdd p₁ p₂).1 * (n + 1) ^ (polyAdd p₁ p₂).2 :=
  poly_mono_left (Nat.le_add_left _ _) (Nat.le_max_right _ _)

/-- Master soundness theorem for computable syntactic polynomial bounds `polyBoundW`/`polyBoundB`. -/
theorem polyBound_sound :
    (∀ e, SatisfiesBoundW e (polyBoundW e).1 (polyBoundW e).2) ∧
    (∀ p, SatisfiesBoundB p (polyBoundB p).1 (polyBoundB p).2) := by
  have hrec : ∀ e, SatisfiesBoundW e (polyBoundW e).1 (polyBoundW e).2 := fun e =>
    PolyOracleWord.rec
      (motive_1 := fun e => SatisfiesBoundW e (polyBoundW e).1 (polyBoundW e).2)
      (motive_2 := fun p => SatisfiesBoundB p (polyBoundB p).1 (polyBoundB p).2)
      (fun A x => by
        simp only [polyBoundW, evalW, queriesW, Nat.pow_one, Nat.one_mul, List.length_nil]
        exact ⟨Nat.le_succ _, Nat.zero_le _, fun _ h => by simp at h⟩)
      (fun w A x => by
        simp only [polyBoundW, evalW, queriesW, Nat.pow_zero, Nat.mul_one, List.length_nil]
        exact ⟨Nat.le_succ _, Nat.zero_le _, fun _ h => by simp at h⟩)
      (fun b e ih A x => by
        obtain ⟨hL, hQ, hM⟩ := ih A x
        simp only [polyBoundW, evalW, queriesW, List.length_cons]
        have h1 : 1 ≤ (x.length + 1) ^ (polyBoundW e).2 := poly_one_le
        have hstep : (polyBoundW e).1 * (x.length + 1) ^ (polyBoundW e).2 + 1 ≤
            ((polyBoundW e).1 + 1) * (x.length + 1) ^ (polyBoundW e).2 := by
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left h1 _
        refine ⟨Nat.le_trans (Nat.add_le_add_right hL 1) hstep,
          Nat.le_trans hQ (poly_mono_left (Nat.le_succ _) (Nat.le_refl _)),
          fun q hq => Nat.le_trans (hM q hq) (poly_mono_left (Nat.le_succ _) (Nat.le_refl _))⟩)
      (fun e ih A x => by
        obtain ⟨hL, hQ, hM⟩ := ih A x
        exact ⟨Nat.le_trans (by simp [evalW]) hL, hQ, hM⟩)
      (fun e₁ e₂ ih₁ ih₂ A x => by
        obtain ⟨hL₁, hQ₁, hM₁⟩ := ih₁ A x
        obtain ⟨hL₂, hQ₂, hM₂⟩ := ih₂ A x
        refine ⟨Nat.le_trans (by simp only [evalW, List.length_append]; exact Nat.add_le_add hL₁ hL₂)
            poly_add_le,
          Nat.le_trans (by simp only [queriesW, List.length_append]; exact Nat.add_le_add hQ₁ hQ₂)
            poly_add_le,
          fun q hq => ?_⟩
        simp only [queriesW, List.mem_append] at hq
        rcases hq with hq | hq
        · exact Nat.le_trans (hM₁ q hq) poly_eval_le_add_left
        · exact Nat.le_trans (hM₂ q hq) poly_eval_le_add_right)
      (fun e₁ e₂ ih₁ ih₂ A x => by
        obtain ⟨hL₁, hQ₁, hM₁⟩ := ih₁ A x
        obtain ⟨hL₂, hQ₂, hM₂⟩ := ih₂ A x
        set d := max (polyBoundW e₁).2 (polyBoundW e₂).2
        have hp₁ : (x.length + 1) ^ (polyBoundW e₁).2 ≤ (x.length + 1) ^ d :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _)
        have hp₂ : (x.length + 1) ^ (polyBoundW e₂).2 ≤ (x.length + 1) ^ d :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right _ _)
        have h1 : 1 ≤ (x.length + 1) ^ d := poly_one_le
        have hbig : (2 * (polyBoundW e₁).1 + (polyBoundW e₂).1 + 1) * (x.length + 1) ^ d =
            2 * ((polyBoundW e₁).1 * (x.length + 1) ^ d) +
            (polyBoundW e₂).1 * (x.length + 1) ^ d + (x.length + 1) ^ d := by ring
        have hL1' : (evalW A e₁ x).length ≤ (polyBoundW e₁).1 * (x.length + 1) ^ d :=
          Nat.le_trans hL₁ (Nat.mul_le_mul_left _ hp₁)
        have hL2' : (evalW A e₂ x).length ≤ (polyBoundW e₂).1 * (x.length + 1) ^ d :=
          Nat.le_trans hL₂ (Nat.mul_le_mul_left _ hp₂)
        have hQ1' : (queriesW A e₁ x).length ≤ (polyBoundW e₁).1 * (x.length + 1) ^ d :=
          Nat.le_trans hQ₁ (Nat.mul_le_mul_left _ hp₁)
        have hQ2' : (queriesW A e₂ x).length ≤ (polyBoundW e₂).1 * (x.length + 1) ^ d :=
          Nat.le_trans hQ₂ (Nat.mul_le_mul_left _ hp₂)
        refine ⟨?_, ?_, fun q hq => ?_⟩
        · simp only [polyBoundW, evalW, pairWord_length]
          change _ ≤ (2 * (polyBoundW e₁).1 + (polyBoundW e₂).1 + 1) * (x.length + 1) ^ d
          omega
        · simp only [polyBoundW, queriesW, List.length_append]
          change _ ≤ (2 * (polyBoundW e₁).1 + (polyBoundW e₂).1 + 1) * (x.length + 1) ^ d
          omega
        · simp only [queriesW, List.mem_append] at hq
          simp only [polyBoundW]
          change _ ≤ (2 * (polyBoundW e₁).1 + (polyBoundW e₂).1 + 1) * (x.length + 1) ^ d
          rcases hq with hq | hq
          · have hm := Nat.le_trans (hM₁ q hq) (Nat.mul_le_mul_left _ hp₁)
            omega
          · have hm := Nat.le_trans (hM₂ q hq) (Nat.mul_le_mul_left _ hp₂)
            omega)
      (fun e ih A x => by
        obtain ⟨hL, hQ, hM⟩ := ih A x
        refine ⟨?_, hQ, hM⟩
        simp only [evalW, polyBoundW]
        cases hup : unpairWord (evalW A e x) with
        | none => simp
        | some p =>
          have hsound := unpairWord_sound hup
          have hlen := congrArg List.length hsound
          simp only [pairWord_length] at hlen
          simp only [Option.map_some, Option.getD_some]
          omega)
      (fun e ih A x => by
        obtain ⟨hL, hQ, hM⟩ := ih A x
        refine ⟨?_, hQ, hM⟩
        simp only [evalW, polyBoundW]
        cases hup : unpairWord (evalW A e x) with
        | none => simp
        | some p =>
          have hlt := unpairWord_snd_lt hup
          simp only [Option.map_some, Option.getD_some]
          omega)
      (fun eB e ihB ih A x => by
        obtain ⟨hLB, hQB, hMB⟩ := ihB A x
        obtain ⟨hL, hQ, hM⟩ := ih A x
        refine ⟨?_, Nat.le_trans (by simp only [queriesW, List.length_append]; exact Nat.add_le_add hQB hQ)
            poly_add_le, fun q hq => ?_⟩
        · simp only [evalW, List.length_take]
          exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans hL poly_eval_le_add_right)
        · simp only [queriesW, List.mem_append] at hq
          rcases hq with hq | hq
          · exact Nat.le_trans (hMB q hq) poly_eval_le_add_left
          · exact Nat.le_trans (hM q hq) poly_eval_le_add_right)
      (fun c d e ih A x => by
        obtain ⟨hL, hQ, hM⟩ := ih A x
        refine ⟨?_, Nat.le_trans hQ poly_eval_le_add_left,
          fun q hq => Nat.le_trans (hM q hq) poly_eval_le_add_left⟩
        simp only [evalW, polyBoundW, List.length_replicate]
        have hstep : c * ((evalW A e x).length + 1) ^ d ≤
            (polyComp (c, d) (polyBoundW e)).1 *
              (x.length + 1) ^ (polyComp (c, d) (polyBoundW e)).2 :=
          Nat.le_trans
            (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hL 1) d))
            poly_comp_le
        exact Nat.le_trans hstep poly_eval_le_add_right)
      (fun b e₁ e₂ ihb ih₁ ih₂ A x => by
        obtain ⟨hQb, hMb⟩ := ihb A x
        obtain ⟨hL₁, hQ₁, hM₁⟩ := ih₁ A x
        obtain ⟨hL₂, hQ₂, hM₂⟩ := ih₂ A x
        refine ⟨?_, ?_, fun q hq => ?_⟩
        · simp only [evalW]
          split_ifs
          · exact Nat.le_trans hL₁ (Nat.le_trans poly_eval_le_add_left poly_eval_le_add_right)
          · exact Nat.le_trans hL₂ (Nat.le_trans poly_eval_le_add_right poly_eval_le_add_right)
        · simp only [queriesW, List.length_append]
          split_ifs
          · exact Nat.le_trans (Nat.add_le_add hQb (Nat.le_trans hQ₁ poly_eval_le_add_left))
              poly_add_le
          · exact Nat.le_trans (Nat.add_le_add hQb (Nat.le_trans hQ₂ poly_eval_le_add_right))
              poly_add_le
        · simp only [queriesW, List.mem_append] at hq
          rcases hq with hq | hq
          · exact Nat.le_trans (hMb q hq) poly_eval_le_add_left
          · split_ifs at hq
            · exact Nat.le_trans (hM₁ q hq) (Nat.le_trans poly_eval_le_add_left poly_eval_le_add_right)
            · exact Nat.le_trans (hM₂ q hq) (Nat.le_trans poly_eval_le_add_right poly_eval_le_add_right))
      (fun e₁ e₂ ih₁ ih₂ A x => by
        obtain ⟨hL₂, hQ₂, hM₂⟩ := ih₂ A x
        obtain ⟨hL₁, hQ₁, hM₁⟩ := ih₁ A (evalW A e₂ x)
        have hcomp : (polyBoundW e₁).1 * ((evalW A e₂ x).length + 1) ^ (polyBoundW e₁).2 ≤
            (polyComp (polyBoundW e₁) (polyBoundW e₂)).1 *
              (x.length + 1) ^ (polyComp (polyBoundW e₁) (polyBoundW e₂)).2 :=
          Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hL₂ 1) _))
            poly_comp_le
        refine ⟨Nat.le_trans hL₁ (Nat.le_trans hcomp poly_eval_le_add_right),
          Nat.le_trans (by simp only [queriesW, List.length_append]
                           exact Nat.add_le_add hQ₂ (Nat.le_trans hQ₁ hcomp)) poly_add_le,
          fun q hq => ?_⟩
        simp only [queriesW, List.mem_append] at hq
        rcases hq with hq | hq
        · exact Nat.le_trans (hM₂ q hq) poly_eval_le_add_left
        · exact Nat.le_trans (hM₁ q hq) (Nat.le_trans hcomp poly_eval_le_add_right))
      (fun eS eC init step ihS ihC ihI ihSt A x => by
        obtain ⟨hLS, hQS, hMS⟩ := ihS A x
        obtain ⟨hLC, hQC, hMC⟩ := ihC A x
        obtain ⟨hLI, hQI, hMI⟩ := ihI A x
        set bS := polyBoundW eS
        set bC := polyBoundW eC
        set bI := polyBoundW init
        set bSt := polyBoundW step
        set bArg : Nat × Nat := (2 + bC.1 + 1, max 1 bC.2)
        set bStepOnArg := polyComp bSt bArg
        have harg_le : ∀ s : Word, s.length ≤ (evalW A eC x).length →
            (pairWord x s).length ≤ bArg.1 * (x.length + 1) ^ bArg.2 := by
          intro s hs
          have hx1 : x.length ≤ (x.length + 1) ^ bArg.2 :=
            Nat.le_trans (Nat.le_succ _) (by
              have := Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.le_max_left 1 bC.2)
              simpa using this)
          have hC1 : (evalW A eC x).length ≤ bC.1 * (x.length + 1) ^ bArg.2 :=
            Nat.le_trans hLC (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _)
              (Nat.le_max_right 1 bC.2)))
          have h1 : 1 ≤ (x.length + 1) ^ bArg.2 := poly_one_le
          have hpair : (pairWord x s).length = 2 * x.length + s.length + 1 := pairWord_length x s
          have hmul : bArg.1 * (x.length + 1) ^ bArg.2 =
              2 * (x.length + 1) ^ bArg.2 + bC.1 * (x.length + 1) ^ bArg.2 + (x.length + 1) ^ bArg.2 := by
            simp only [bArg]; ring
          omega
        have hstep_on : ∀ s : Word, s.length ≤ (evalW A eC x).length →
            (queriesW A step (pairWord x s)).length ≤
              bStepOnArg.1 * (x.length + 1) ^ bStepOnArg.2 ∧
            ∀ q ∈ queriesW A step (pairWord x s),
              q.length ≤ bStepOnArg.1 * (x.length + 1) ^ bStepOnArg.2 := by
          intro s hs
          obtain ⟨_, hQs, hMs⟩ := ihSt A (pairWord x s)
          have hc : bSt.1 * ((pairWord x s).length + 1) ^ bSt.2 ≤
              bStepOnArg.1 * (x.length + 1) ^ bStepOnArg.2 :=
            Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
              (Nat.add_le_add_right (harg_le s hs) 1) _)) poly_comp_le
          exact ⟨Nat.le_trans hQs hc, fun q hq => Nat.le_trans (hMs q hq) hc⟩
        have hiter_q_len : ∀ k, (iterQueries (fun s => evalW A step (pairWord x s))
            (fun s => queriesW A step (pairWord x s))
            (evalW A eC x).length (evalW A init x) k).length ≤
            k * (bStepOnArg.1 * (x.length + 1) ^ bStepOnArg.2) := by
          intro k
          induction k with
          | zero => simp [iterQueries]
          | succ k ihk =>
            simp only [iterQueries, List.length_append]
            have hcur := (hstep_on (iterLoop (fun s => evalW A step (pairWord x s))
              (evalW A eC x).length (evalW A init x) k)
              (iterLoop_length_le (fun s => evalW A step (pairWord x s))
                (evalW A eC x).length (evalW A init x) k)).1
            have : (k + 1) * (bStepOnArg.1 * (x.length + 1) ^ bStepOnArg.2) =
                k * (bStepOnArg.1 * (x.length + 1) ^ bStepOnArg.2) +
                bStepOnArg.1 * (x.length + 1) ^ bStepOnArg.2 := by ring
            omega
        have hiter_q_mem : ∀ k q, q ∈ iterQueries (fun s => evalW A step (pairWord x s))
            (fun s => queriesW A step (pairWord x s))
            (evalW A eC x).length (evalW A init x) k →
            q.length ≤ bStepOnArg.1 * (x.length + 1) ^ bStepOnArg.2 := by
          intro k
          induction k with
          | zero => intro q hq; simp [iterQueries] at hq
          | succ k ihk =>
            intro q hq
            simp only [iterQueries, List.mem_append] at hq
            rcases hq with hq | hq
            · exact ihk q hq
            · exact (hstep_on _ (iterLoop_length_le _ _ _ k)).2 q hq
        have hiter_total : (iterQueries (fun s => evalW A step (pairWord x s))
            (fun s => queriesW A step (pairWord x s))
            (evalW A eC x).length (evalW A init x) (evalW A eS x).length).length ≤
            (polyMul bS bStepOnArg).1 * (x.length + 1) ^ (polyMul bS bStepOnArg).2 := by
          have h1 := hiter_q_len (evalW A eS x).length
          have h2 : (evalW A eS x).length * (bStepOnArg.1 * (x.length + 1) ^ bStepOnArg.2) ≤
              (bS.1 * (x.length + 1) ^ bS.2) * (bStepOnArg.1 * (x.length + 1) ^ bStepOnArg.2) :=
            Nat.mul_le_mul_right _ hLS
          have heq : (bS.1 * (x.length + 1) ^ bS.2) * (bStepOnArg.1 * (x.length + 1) ^ bStepOnArg.2) =
              (polyMul bS bStepOnArg).1 * (x.length + 1) ^ (polyMul bS bStepOnArg).2 := by
            simp only [polyMul, Nat.pow_add]; ring
          omega
        refine ⟨?_, ?_, fun q hq => ?_⟩
        · simp only [evalW, polyBoundW]
          have hl : (iterLoop (fun s => evalW A step (pairWord x s))
              (evalW A eC x).length (evalW A init x) (evalW A eS x).length).length ≤
              (evalW A eC x).length :=
            iterLoop_length_le _ _ _ _
          have h1 : bC.1 * (x.length + 1) ^ bC.2 ≤
              (polyAdd bS bC).1 * (x.length + 1) ^ (polyAdd bS bC).2 :=
            poly_eval_le_add_right
          have h2 : (polyAdd bS bC).1 * (x.length + 1) ^ (polyAdd bS bC).2 ≤
              (polyAdd (polyAdd bS bC) bI).1 * (x.length + 1) ^ (polyAdd (polyAdd bS bC) bI).2 :=
            poly_eval_le_add_left
          have h3 : (polyAdd (polyAdd bS bC) bI).1 *
                (x.length + 1) ^ (polyAdd (polyAdd bS bC) bI).2 ≤
              (polyAdd (polyAdd (polyAdd bS bC) bI)
                (polyAdd bStepOnArg (polyMul bS bStepOnArg))).1 *
                (x.length + 1) ^ (polyAdd (polyAdd (polyAdd bS bC) bI)
                  (polyAdd bStepOnArg (polyMul bS bStepOnArg))).2 :=
            poly_eval_le_add_left
          exact Nat.le_trans hl (Nat.le_trans hLC (Nat.le_trans h1 (Nat.le_trans h2 h3)))
        · simp only [queriesW, polyBoundW, List.length_append]
          have hpre : (queriesW A eS x).length + (queriesW A eC x).length +
              (queriesW A init x).length ≤
              (polyAdd (polyAdd bS bC) bI).1 * (x.length + 1) ^ (polyAdd (polyAdd bS bC) bI).2 :=
            Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.add_le_add hQS hQC) poly_add_le) hQI)
              poly_add_le
          have hpost : (iterQueries _ _ _ _ _).length ≤
              (polyAdd bStepOnArg (polyMul bS bStepOnArg)).1 *
                (x.length + 1) ^ (polyAdd bStepOnArg (polyMul bS bStepOnArg)).2 :=
            Nat.le_trans hiter_total poly_eval_le_add_right
          exact Nat.le_trans (Nat.add_le_add hpre hpost) poly_add_le
        · simp only [queriesW, List.mem_append] at hq
          simp only [polyBoundW]
          rcases hq with ((hq | hq) | hq) | hq
          · exact Nat.le_trans (hMS q hq)
              (Nat.le_trans poly_eval_le_add_left
                (Nat.le_trans poly_eval_le_add_left poly_eval_le_add_left))
          · exact Nat.le_trans (hMC q hq)
              (Nat.le_trans poly_eval_le_add_right
                (Nat.le_trans poly_eval_le_add_left poly_eval_le_add_left))
          · exact Nat.le_trans (hMI q hq)
              (Nat.le_trans poly_eval_le_add_right poly_eval_le_add_left)
          · exact Nat.le_trans (hiter_q_mem _ q hq)
              (Nat.le_trans poly_eval_le_add_left poly_eval_le_add_right))
      (fun _ A x => by
        simp only [polyBoundB, queriesB, List.length_nil]
        exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩)
      (fun e₁ e₂ ih₁ ih₂ A x => by
        obtain ⟨_, hQ₁, hM₁⟩ := ih₁ A x
        obtain ⟨_, hQ₂, hM₂⟩ := ih₂ A x
        refine ⟨Nat.le_trans (by simp only [queriesB, List.length_append]; exact Nat.add_le_add hQ₁ hQ₂)
            poly_add_le, fun q hq => ?_⟩
        simp only [queriesB, List.mem_append] at hq
        rcases hq with hq | hq
        · exact Nat.le_trans (hM₁ q hq) poly_eval_le_add_left
        · exact Nat.le_trans (hM₂ q hq) poly_eval_le_add_right)
      (fun e₁ e₂ ih₁ ih₂ A x => by
        obtain ⟨_, hQ₁, hM₁⟩ := ih₁ A x
        obtain ⟨_, hQ₂, hM₂⟩ := ih₂ A x
        refine ⟨Nat.le_trans (by simp only [queriesB, List.length_append]; exact Nat.add_le_add hQ₁ hQ₂)
            poly_add_le, fun q hq => ?_⟩
        simp only [queriesB, List.mem_append] at hq
        rcases hq with hq | hq
        · exact Nat.le_trans (hM₁ q hq) poly_eval_le_add_left
        · exact Nat.le_trans (hM₂ q hq) poly_eval_le_add_right)
      (fun e₁ e₂ ih₁ ih₂ A x => by
        obtain ⟨_, hQ₁, hM₁⟩ := ih₁ A x
        obtain ⟨_, hQ₂, hM₂⟩ := ih₂ A x
        refine ⟨Nat.le_trans (by simp only [queriesB, List.length_append]; exact Nat.add_le_add hQ₁ hQ₂)
            poly_add_le, fun q hq => ?_⟩
        simp only [queriesB, List.mem_append] at hq
        rcases hq with hq | hq
        · exact Nat.le_trans (hM₁ q hq) poly_eval_le_add_left
        · exact Nat.le_trans (hM₂ q hq) poly_eval_le_add_right)
      (fun e ih A x => let ⟨_, hQ, hM⟩ := ih A x; ⟨hQ, hM⟩)
      (fun e ih A x => let ⟨_, hQ, hM⟩ := ih A x; ⟨hQ, hM⟩)
      (fun eT eQ ihT ihQ A x => by
        obtain ⟨_, hQT, hMT⟩ := ihT A x
        obtain ⟨_, hQQ, hMQ⟩ := ihQ A x
        refine ⟨Nat.le_trans (by simp only [queriesB, List.length_append]; exact Nat.add_le_add hQT hQQ)
            poly_add_le, fun q hq => ?_⟩
        simp only [queriesB, List.mem_append] at hq
        rcases hq with hq | hq
        · exact Nat.le_trans (hMT q hq) poly_eval_le_add_left
        · exact Nat.le_trans (hMQ q hq) poly_eval_le_add_right)
      (fun eT eQ ihT ihQ A x => by
        obtain ⟨_, hQT, hMT⟩ := ihT A x
        obtain ⟨_, hQQ, hMQ⟩ := ihQ A x
        refine ⟨Nat.le_trans (by simp only [queriesB, List.length_append]; exact Nat.add_le_add hQT hQQ)
            poly_add_le, fun q hq => ?_⟩
        simp only [queriesB, List.mem_append] at hq
        rcases hq with hq | hq
        · exact Nat.le_trans (hMT q hq) poly_eval_le_add_left
        · exact Nat.le_trans (hMQ q hq) poly_eval_le_add_right)
      (fun p ih A x => ih A x)
      (fun p₁ p₂ ih₁ ih₂ A x => by
        obtain ⟨hQ₁, hM₁⟩ := ih₁ A x
        obtain ⟨hQ₂, hM₂⟩ := ih₂ A x
        refine ⟨Nat.le_trans (by simp only [queriesB, List.length_append]; exact Nat.add_le_add hQ₁ hQ₂)
            poly_add_le, fun q hq => ?_⟩
        simp only [queriesB, List.mem_append] at hq
        rcases hq with hq | hq
        · exact Nat.le_trans (hM₁ q hq) poly_eval_le_add_left
        · exact Nat.le_trans (hM₂ q hq) poly_eval_le_add_right)
      (fun p₁ p₂ ih₁ ih₂ A x => by
        obtain ⟨hQ₁, hM₁⟩ := ih₁ A x
        obtain ⟨hQ₂, hM₂⟩ := ih₂ A x
        refine ⟨Nat.le_trans (by simp only [queriesB, List.length_append]; exact Nat.add_le_add hQ₁ hQ₂)
            poly_add_le, fun q hq => ?_⟩
        simp only [queriesB, List.mem_append] at hq
        rcases hq with hq | hq
        · exact Nat.le_trans (hM₁ q hq) poly_eval_le_add_left
        · exact Nat.le_trans (hM₂ q hq) poly_eval_le_add_right)
      (fun b p₁ p₂ ihb ih₁ ih₂ A x => by
        obtain ⟨hQb, hMb⟩ := ihb A x
        obtain ⟨hQ₁, hM₁⟩ := ih₁ A x
        obtain ⟨hQ₂, hM₂⟩ := ih₂ A x
        refine ⟨?_, fun q hq => ?_⟩
        · simp only [queriesB, List.length_append]
          split_ifs
          · exact Nat.le_trans (Nat.add_le_add hQb (Nat.le_trans hQ₁ poly_eval_le_add_left))
              poly_add_le
          · exact Nat.le_trans (Nat.add_le_add hQb (Nat.le_trans hQ₂ poly_eval_le_add_right))
              poly_add_le
        · simp only [queriesB, List.mem_append] at hq
          rcases hq with hq | hq
          · exact Nat.le_trans (hMb q hq) poly_eval_le_add_left
          · split_ifs at hq
            · exact Nat.le_trans (hM₁ q hq) (Nat.le_trans poly_eval_le_add_left poly_eval_le_add_right)
            · exact Nat.le_trans (hM₂ q hq) (Nat.le_trans poly_eval_le_add_right poly_eval_le_add_right))
      (fun e ih A x => by
        obtain ⟨hL, hQ, hM⟩ := ih A x
        have h1 : 1 ≤ (x.length + 1) ^ (polyBoundW e).2 := poly_one_le
        have hstep : (polyBoundW e).1 * (x.length + 1) ^ (polyBoundW e).2 + 1 ≤
            ((polyBoundW e).1 + 1) * (x.length + 1) ^ (polyBoundW e).2 := by
          rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left h1 _
        refine ⟨by simp only [polyBoundB, queriesB, List.length_append, List.length_singleton]
                   exact Nat.le_trans (Nat.add_le_add_right hQ 1) hstep,
          fun q hq => ?_⟩
        simp only [queriesB, List.mem_append, List.mem_singleton] at hq
        simp only [polyBoundB]
        rcases hq with hq | rfl
        · exact Nat.le_trans (hM q hq) (poly_mono_left (Nat.le_succ _) (Nat.le_refl _))
        · exact Nat.le_trans hL (poly_mono_left (Nat.le_succ _) (Nat.le_refl _)))
      (fun p e ihp ihe A x => by
        obtain ⟨hLe, hQe, hMe⟩ := ihe A x
        obtain ⟨hQp, hMp⟩ := ihp A (evalW A e x)
        have hcomp : (polyBoundB p).1 * ((evalW A e x).length + 1) ^ (polyBoundB p).2 ≤
            (polyComp (polyBoundB p) (polyBoundW e)).1 *
              (x.length + 1) ^ (polyComp (polyBoundB p) (polyBoundW e)).2 :=
          Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hLe 1) _))
            poly_comp_le
        refine ⟨Nat.le_trans (by simp only [queriesB, List.length_append]
                                 exact Nat.add_le_add hQe (Nat.le_trans hQp hcomp)) poly_add_le,
          fun q hq => ?_⟩
        simp only [queriesB, List.mem_append] at hq
        rcases hq with hq | hq
        · exact Nat.le_trans (hMe q hq) poly_eval_le_add_left
        · exact Nat.le_trans (hMp q hq) (Nat.le_trans hcomp poly_eval_le_add_right))
      e
  refine ⟨hrec, ?_⟩
  intro p A x
  -- Direct extraction from `PolyOracleBool.rec`:
  exact PolyOracleBool.rec
    (motive_1 := fun e => SatisfiesBoundW e (polyBoundW e).1 (polyBoundW e).2)
    (motive_2 := fun p => SatisfiesBoundB p (polyBoundB p).1 (polyBoundB p).2)
    (fun A x => hrec .id A x)
    (fun w A x => hrec (.const w) A x)
    (fun b e _ A x => hrec (.cons b e) A x)
    (fun e _ A x => hrec (.tail e) A x)
    (fun e₁ e₂ _ _ A x => hrec (.append e₁ e₂) A x)
    (fun e₁ e₂ _ _ A x => hrec (.pair e₁ e₂) A x)
    (fun e _ A x => hrec (.fst e) A x)
    (fun e _ A x => hrec (.snd e) A x)
    (fun eB e _ _ A x => hrec (.takeLen eB e) A x)
    (fun c d e _ A x => hrec (.polyPad c d e) A x)
    (fun b e₁ e₂ _ _ _ A x => hrec (.ite b e₁ e₂) A x)
    (fun e₁ e₂ _ _ A x => hrec (.comp e₁ e₂) A x)
    (fun eS eC init step _ _ _ _ A x => hrec (.iter eS eC init step) A x)
    (fun _ A x => by
      simp only [polyBoundB, queriesB, List.length_nil]
      exact ⟨Nat.zero_le _, fun _ h => by simp at h⟩)
    (fun e₁ e₂ ih₁ ih₂ A x => by
      obtain ⟨_, hQ₁, hM₁⟩ := ih₁ A x
      obtain ⟨_, hQ₂, hM₂⟩ := ih₂ A x
      refine ⟨Nat.le_trans (by simp only [queriesB, List.length_append]; exact Nat.add_le_add hQ₁ hQ₂)
          poly_add_le, fun q hq => ?_⟩
      simp only [queriesB, List.mem_append] at hq
      rcases hq with hq | hq
      · exact Nat.le_trans (hM₁ q hq) poly_eval_le_add_left
      · exact Nat.le_trans (hM₂ q hq) poly_eval_le_add_right)
    (fun e₁ e₂ ih₁ ih₂ A x => by
      obtain ⟨_, hQ₁, hM₁⟩ := ih₁ A x
      obtain ⟨_, hQ₂, hM₂⟩ := ih₂ A x
      refine ⟨Nat.le_trans (by simp only [queriesB, List.length_append]; exact Nat.add_le_add hQ₁ hQ₂)
          poly_add_le, fun q hq => ?_⟩
      simp only [queriesB, List.mem_append] at hq
      rcases hq with hq | hq
      · exact Nat.le_trans (hM₁ q hq) poly_eval_le_add_left
      · exact Nat.le_trans (hM₂ q hq) poly_eval_le_add_right)
    (fun e₁ e₂ ih₁ ih₂ A x => by
      obtain ⟨_, hQ₁, hM₁⟩ := ih₁ A x
      obtain ⟨_, hQ₂, hM₂⟩ := ih₂ A x
      refine ⟨Nat.le_trans (by simp only [queriesB, List.length_append]; exact Nat.add_le_add hQ₁ hQ₂)
          poly_add_le, fun q hq => ?_⟩
      simp only [queriesB, List.mem_append] at hq
      rcases hq with hq | hq
      · exact Nat.le_trans (hM₁ q hq) poly_eval_le_add_left
      · exact Nat.le_trans (hM₂ q hq) poly_eval_le_add_right)
    (fun e ih A x => let ⟨_, hQ, hM⟩ := ih A x; ⟨hQ, hM⟩)
    (fun e ih A x => let ⟨_, hQ, hM⟩ := ih A x; ⟨hQ, hM⟩)
    (fun eT eQ ihT ihQ A x => by
      obtain ⟨_, hQT, hMT⟩ := ihT A x
      obtain ⟨_, hQQ, hMQ⟩ := ihQ A x
      refine ⟨Nat.le_trans (by simp only [queriesB, List.length_append]; exact Nat.add_le_add hQT hQQ)
          poly_add_le, fun q hq => ?_⟩
      simp only [queriesB, List.mem_append] at hq
      rcases hq with hq | hq
      · exact Nat.le_trans (hMT q hq) poly_eval_le_add_left
      · exact Nat.le_trans (hMQ q hq) poly_eval_le_add_right)
    (fun eT eQ ihT ihQ A x => by
      obtain ⟨_, hQT, hMT⟩ := ihT A x
      obtain ⟨_, hQQ, hMQ⟩ := ihQ A x
      refine ⟨Nat.le_trans (by simp only [queriesB, List.length_append]; exact Nat.add_le_add hQT hQQ)
          poly_add_le, fun q hq => ?_⟩
      simp only [queriesB, List.mem_append] at hq
      rcases hq with hq | hq
      · exact Nat.le_trans (hMT q hq) poly_eval_le_add_left
      · exact Nat.le_trans (hMQ q hq) poly_eval_le_add_right)
    (fun p ih A x => ih A x)
    (fun p₁ p₂ ih₁ ih₂ A x => by
      obtain ⟨hQ₁, hM₁⟩ := ih₁ A x
      obtain ⟨hQ₂, hM₂⟩ := ih₂ A x
      refine ⟨Nat.le_trans (by simp only [queriesB, List.length_append]; exact Nat.add_le_add hQ₁ hQ₂)
          poly_add_le, fun q hq => ?_⟩
      simp only [queriesB, List.mem_append] at hq
      rcases hq with hq | hq
      · exact Nat.le_trans (hM₁ q hq) poly_eval_le_add_left
      · exact Nat.le_trans (hM₂ q hq) poly_eval_le_add_right)
    (fun p₁ p₂ ih₁ ih₂ A x => by
      obtain ⟨hQ₁, hM₁⟩ := ih₁ A x
      obtain ⟨hQ₂, hM₂⟩ := ih₂ A x
      refine ⟨Nat.le_trans (by simp only [queriesB, List.length_append]; exact Nat.add_le_add hQ₁ hQ₂)
          poly_add_le, fun q hq => ?_⟩
      simp only [queriesB, List.mem_append] at hq
      rcases hq with hq | hq
      · exact Nat.le_trans (hM₁ q hq) poly_eval_le_add_left
      · exact Nat.le_trans (hM₂ q hq) poly_eval_le_add_right)
    (fun b p₁ p₂ ihb ih₁ ih₂ A x => by
      obtain ⟨hQb, hMb⟩ := ihb A x
      obtain ⟨hQ₁, hM₁⟩ := ih₁ A x
      obtain ⟨hQ₂, hM₂⟩ := ih₂ A x
      refine ⟨?_, fun q hq => ?_⟩
      · simp only [queriesB, List.length_append]
        split_ifs
        · exact Nat.le_trans (Nat.add_le_add hQb (Nat.le_trans hQ₁ poly_eval_le_add_left))
            poly_add_le
        · exact Nat.le_trans (Nat.add_le_add hQb (Nat.le_trans hQ₂ poly_eval_le_add_right))
            poly_add_le
      · simp only [queriesB, List.mem_append] at hq
        rcases hq with hq | hq
        · exact Nat.le_trans (hMb q hq) poly_eval_le_add_left
        · split_ifs at hq
          · exact Nat.le_trans (hM₁ q hq) (Nat.le_trans poly_eval_le_add_left poly_eval_le_add_right)
          · exact Nat.le_trans (hM₂ q hq) (Nat.le_trans poly_eval_le_add_right poly_eval_le_add_right))
    (fun e ih A x => by
      obtain ⟨hL, hQ, hM⟩ := ih A x
      have h1 : 1 ≤ (x.length + 1) ^ (polyBoundW e).2 := poly_one_le
      have hstep : (polyBoundW e).1 * (x.length + 1) ^ (polyBoundW e).2 + 1 ≤
          ((polyBoundW e).1 + 1) * (x.length + 1) ^ (polyBoundW e).2 := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left h1 _
      refine ⟨by simp only [polyBoundB, queriesB, List.length_append, List.length_singleton]
                 exact Nat.le_trans (Nat.add_le_add_right hQ 1) hstep,
        fun q hq => ?_⟩
      simp only [queriesB, List.mem_append, List.mem_singleton] at hq
      simp only [polyBoundB]
      rcases hq with hq | rfl
      · exact Nat.le_trans (hM q hq) (poly_mono_left (Nat.le_succ _) (Nat.le_refl _))
      · exact Nat.le_trans hL (poly_mono_left (Nat.le_succ _) (Nat.le_refl _)))
    (fun p e ihp ihe A x => by
      obtain ⟨hLe, hQe, hMe⟩ := ihe A x
      obtain ⟨hQp, hMp⟩ := ihp A (evalW A e x)
      have hcomp : (polyBoundB p).1 * ((evalW A e x).length + 1) ^ (polyBoundB p).2 ≤
          (polyComp (polyBoundB p) (polyBoundW e)).1 *
            (x.length + 1) ^ (polyComp (polyBoundB p) (polyBoundW e)).2 :=
        Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hLe 1) _))
          poly_comp_le
      refine ⟨Nat.le_trans (by simp only [queriesB, List.length_append]
                               exact Nat.add_le_add hQe (Nat.le_trans hQp hcomp)) poly_add_le,
        fun q hq => ?_⟩
      simp only [queriesB, List.mem_append] at hq
      rcases hq with hq | hq
      · exact Nat.le_trans (hMe q hq) poly_eval_le_add_left
      · exact Nat.le_trans (hMp q hq) (Nat.le_trans hcomp poly_eval_le_add_right))
    p A x

/-- Syntactic polynomial bound on output length, query count, and query length of `PolyOracleWord`. -/
theorem polyBoundW_sound (e : PolyOracleWord) :
    SatisfiesBoundW e (polyBoundW e).1 (polyBoundW e).2 :=
  polyBound_sound.1 e

/-- Syntactic polynomial bound on query count and query length of `PolyOracleBool`. -/
theorem polyBoundB_sound (p : PolyOracleBool) :
    SatisfiesBoundB p (polyBoundB p).1 (polyBoundB p).2 :=
  polyBound_sound.2 p

/-! ## Section 5: Book–Long–Selman Complexity Classes & Structural Inclusions -/

/-- Concrete nondeterministic polynomial-time oracle machine: witness length bound
`wBound(n) = wCoeff * (n + 1)^wDeg` paired with a uniform `PolyOracleBool` verifier. -/
structure NDetOracleMachine where
  wCoeff : Nat
  wDeg : Nat
  verifier : PolyOracleBool
  deriving DecidableEq

/-- Polynomial witness length bound `wCoeff * (n + 1)^wDeg` for `M`. -/
def NDetOracleMachine.wBound (M : NDetOracleMachine) (n : Nat) : Nat :=
  M.wCoeff * (n + 1) ^ M.wDeg

/-- Concrete nondeterministic computation tree compiled from `M` on input `x`, branching over
every witness `w` of length at most `M.wBound |x|`. -/
def compileNDet (M : NDetOracleMachine) (x : Word) : NDetOracleTree :=
  NDetOracleTree.ofList
    ((wordsUpTo (M.wBound x.length)).map fun w => compileB M.verifier (pairWord x w))

/-- Acceptance Boolean of `M^A(x)`: `true` iff some bounded witness `w` is accepted by `M.verifier`. -/
def NDetOracleMachine.accepts (M : NDetOracleMachine) (A : Word → Bool) (x : Word) : Bool :=
  (wordsUpTo (M.wBound x.length)).any fun w => evalB A M.verifier (pairWord x w)

/-- Exact characterization of `M.accepts A x = true`. -/
theorem NDetOracleMachine.accepts_eq_true_iff (M : NDetOracleMachine) (A : Word → Bool)
    (x : Word) :
    M.accepts A x = true ↔
      ∃ w : Word, w.length ≤ M.wBound x.length ∧ evalB A M.verifier (pairWord x w) = true := by
  simp only [NDetOracleMachine.accepts, List.any_eq_true, mem_wordsUpTo_iff]

/-- Compiled nondeterministic tree `compileNDet M x` evaluates identically to `M.accepts A x`. -/
theorem compileNDet_eval (M : NDetOracleMachine) (A : Word → Bool) (x : Word) :
    (compileNDet M x).eval A = M.accepts A x := by
  simp only [compileNDet, NDetOracleTree.eval_ofList, NDetOracleMachine.accepts, List.any_map]
  congr 1
  funext w
  exact compileB_eval A M.verifier (pairWord x w)

/-- Exact **Total Query Pool Across All Computation Paths** `AllTreeQueries M A x : Finset Word`:
the set of all strings queried on ANY branch of `M^A(x)`. -/
def AllTreeQueries (M : NDetOracleMachine) (A : Word → Bool) (x : Word) : Finset Word :=
  ((compileNDet M x).allTreeQueries A).toFinset

/-- Exact membership characterization of `AllTreeQueries M A x`. -/
theorem mem_allTreeQueries_iff (M : NDetOracleMachine) (A : Word → Bool) (x q : Word) :
    q ∈ AllTreeQueries M A x ↔
      ∃ w : Word, w.length ≤ M.wBound x.length ∧ q ∈ queriesB A M.verifier (pairWord x w) := by
  simp only [AllTreeQueries, List.mem_toFinset, compileNDet,
    NDetOracleTree.mem_allTreeQueries_ofList, List.mem_map, mem_wordsUpTo_iff]
  constructor
  · rintro ⟨t, ⟨w, hw, rfl⟩, hq⟩
    exact ⟨w, hw, by simpa using hq⟩
  · rintro ⟨w, hw, hq⟩
    exact ⟨compileB M.verifier (pairWord x w), ⟨w, hw, rfl⟩, by simpa using hq⟩

/-- Computable syntactic polynomial bound on the bit-length of EVERY query in `AllTreeQueries M A x`. -/
def NDetOracleMachine.maxQueryLenPoly (M : NDetOracleMachine) : Nat × Nat :=
  let bArg : Nat × Nat := (2 + M.wCoeff + 1, max 1 M.wDeg)
  polyComp (polyBoundB M.verifier) bArg

/-- Every string in `AllTreeQueries M A x` has bit-length bounded by `M.maxQueryLenPoly`. -/
theorem allTreeQueries_len_le (M : NDetOracleMachine) (A : Word → Bool) (x : Word) :
    ∀ q ∈ AllTreeQueries M A x,
      q.length ≤ M.maxQueryLenPoly.1 * (x.length + 1) ^ M.maxQueryLenPoly.2 := by
  intro q hq
  obtain ⟨w, hw, hqw⟩ := (mem_allTreeQueries_iff M A x q).mp hq
  have hM := (polyBoundB_sound M.verifier A (pairWord x w)).2 q hqw
  set bArg : Nat × Nat := (2 + M.wCoeff + 1, max 1 M.wDeg)
  have hpair_le : (pairWord x w).length ≤ bArg.1 * (x.length + 1) ^ bArg.2 := by
    have hx1 : x.length ≤ (x.length + 1) ^ bArg.2 :=
      Nat.le_trans (Nat.le_succ _) (by
        have := Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.le_max_left 1 M.wDeg)
        simpa using this)
    have hw1 : w.length ≤ M.wCoeff * (x.length + 1) ^ bArg.2 :=
      Nat.le_trans hw (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _)
        (Nat.le_max_right 1 M.wDeg)))
    have h1 : 1 ≤ (x.length + 1) ^ bArg.2 := poly_one_le
    have hp : (pairWord x w).length = 2 * x.length + w.length + 1 := pairWord_length x w
    have hmul : bArg.1 * (x.length + 1) ^ bArg.2 =
        2 * (x.length + 1) ^ bArg.2 + M.wCoeff * (x.length + 1) ^ bArg.2 +
        (x.length + 1) ^ bArg.2 := by simp only [bArg]; ring
    omega
  exact Nat.le_trans hM (Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hpair_le 1) _))
    poly_comp_le)

/-- **Machine-Level Oracle-Table Substitution Lemma (`oracle_table_eval_eq`):**
If two oracles `A` and `A'` agree on every string in `AllTreeQueries M A x`, then
`M.accepts A' x = M.accepts A x` AND `AllTreeQueries M A' x = AllTreeQueries M A x`. -/
theorem oracle_table_eval_eq (M : NDetOracleMachine) {A A' : Word → Bool} (x : Word)
    (hagree : ∀ q ∈ AllTreeQueries M A x, A' q = A q) :
    M.accepts A' x = M.accepts A x ∧ AllTreeQueries M A' x = AllTreeQueries M A x := by
  have htree := NDetOracleTree.oracle_table_eval_eq (compileNDet M x)
    (fun q hq => hagree q (List.mem_toFinset.mpr hq))
  refine ⟨?_, ?_⟩
  · rw [← compileNDet_eval, ← compileNDet_eval, htree.1]
  · simp [AllTreeQueries, htree.2]

/-! ### Complexity Classes (`P`, `NP`, `co-NP`, `P(A)`, `NP(A)`, `NP_B(A)`, `NP_Q(A)`, `PSPACE`, `PSPACE_B(A)`) -/

/-- Unrelativized `P`: decided by an oracle-free `PolyOracleBool` program. -/
def InP (L : Word → Bool) : Prop :=
  ∃ p : PolyOracleBool, IsOracleFreeB p ∧ ∀ x : Word, evalB emptyOracle p x = L x

/-- Unrelativized `NP`: accepted by an oracle-free `NDetOracleMachine`. -/
def InNP (L : Word → Bool) : Prop :=
  ∃ M : NDetOracleMachine, IsOracleFreeB M.verifier ∧
    ∀ x : Word, M.accepts emptyOracle x = L x

/-- Unrelativized `co-NP`: complement belongs to `InNP`. -/
def InCoNP (L : Word → Bool) : Prop :=
  InNP (langComplement L)

/-- Relativized `P(A)`: decided by a uniform `PolyOracleBool` oracle program relative to `A`. -/
def InPA (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ p : PolyOracleBool, ∀ x : Word, evalB A p x = L x

/-- Relativized `NP(A)`: accepted by a uniform `NDetOracleMachine` relative to `A`. -/
def InNPA (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ M : NDetOracleMachine, ∀ x : Word, M.accepts A x = L x

/-- Relativized `co-NP(A)`: complement belongs to `InNPA A`. -/
def InCoNPA (A : Word → Bool) (L : Word → Bool) : Prop :=
  InNPA A (langComplement L)

/-- **Book–Long–Selman Polynomially-Query-Pool-Bounded Class `NP_B(A)` (`InNPB A L`):**
`L` is accepted by an `NP(A)` machine `M` whose **total query pool across the ENTIRE
nondeterministic computation tree** on input `x` has polynomial cardinality
`|(AllTreeQueries M A x)| ≤ c_b * (|x| + 1) ^ d_b`. -/
def InNPB (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ (M : NDetOracleMachine) (c_b d_b : Nat),
    (∀ x : Word, M.accepts A x = L x) ∧
    (∀ x : Word, (AllTreeQueries M A x).card ≤ c_b * (x.length + 1) ^ d_b)

/-- **Book–Long–Selman `co-NP_B(A)` (`InCoNPB A L`):** complement belongs to `InNPB A`. -/
def InCoNPB (A : Word → Bool) (L : Word → Bool) : Prop :=
  InNPB A (langComplement L)

/-- **Book–Long–Selman Deterministic Query-Generator Class `NP_Q(A)` (`InNPQ A L`):**
a deterministic `P(A)` word transducer `gen` pre-computes polynomial-size oracle data
`evalW A gen x`, followed by an unrelativized (`IsOracleFreeB`) `NP` verifier on
`pairWord x (evalW A gen x)` with witness `w`. -/
def InNPQ (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ (gen : PolyOracleWord) (c_w d_w : Nat) (v : PolyOracleBool),
    IsOracleFreeB v ∧
    ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ c_w * (x.length + 1) ^ d_w ∧
        evalB emptyOracle v (pairWord (pairWord x (evalW A gen x)) w) = true

/-! ### Alternating Polynomial-Time / `PSPACE` & Query-Pool-Bounded `PSPACE_B(A)` -/

/-- Evaluates an alternating quantifier tree of depth `k` (`isExists = true` for `∃`,
`false` for `∀`) over binary witness suffixes extending `pref`, testing `leafPred` at depth `0`. -/
def evalAltBits (leafPred : Word → Bool) : Bool → Nat → Word → Bool
  | _, 0, pref => leafPred pref
  | true, k + 1, pref =>
    evalAltBits leafPred false k (pref ++ [false]) ||
    evalAltBits leafPred false k (pref ++ [true])
  | false, k + 1, pref =>
    evalAltBits leafPred true k (pref ++ [false]) &&
    evalAltBits leafPred true k (pref ++ [true])

/-- Congruence for `evalAltBits` when two leaf predicates agree on all length-`k` extensions. -/
theorem evalAltBits_congr {f g : Word → Bool} :
    ∀ (ex : Bool) (k : Nat) (pref : Word),
      (∀ suf : Word, suf.length = k → f (pref ++ suf) = g (pref ++ suf)) →
      evalAltBits f ex k pref = evalAltBits g ex k pref
  | _, 0, pref, h => by simpa [evalAltBits] using h [] rfl
  | true, k + 1, pref, h => by
    simp only [evalAltBits]
    congr 1
    · exact evalAltBits_congr false k (pref ++ [false]) fun suf hs => by
        simpa [List.append_assoc] using h (false :: suf) (by simp [hs])
    · exact evalAltBits_congr false k (pref ++ [true]) fun suf hs => by
        simpa [List.append_assoc] using h (true :: suf) (by simp [hs])
  | false, k + 1, pref, h => by
    simp only [evalAltBits]
    congr 1
    · exact evalAltBits_congr true k (pref ++ [false]) fun suf hs => by
        simpa [List.append_assoc] using h (false :: suf) (by simp [hs])
    · exact evalAltBits_congr true k (pref ++ [true]) fun suf hs => by
        simpa [List.append_assoc] using h (true :: suf) (by simp [hs])

/-- Exact alternating acceptance of machine `M` on oracle `A` and input `x` (depth `M.wBound |x|`). -/
def NDetOracleMachine.acceptsAlt (M : NDetOracleMachine) (A : Word → Bool) (x : Word) : Bool :=
  evalAltBits (fun w => evalB A M.verifier (pairWord x w)) true (M.wBound x.length) []

/-- Exact tree-wide query pool across all alternating computation paths of length `M.wBound |x|`. -/
def AllAltTreeQueries (M : NDetOracleMachine) (A : Word → Bool) (x : Word) : Finset Word :=
  ((wordsOfLen (M.wBound x.length)).flatMap fun w => queriesB A M.verifier (pairWord x w)).toFinset

/-- Membership characterization of `AllAltTreeQueries M A x`. -/
theorem mem_allAltTreeQueries_iff (M : NDetOracleMachine) (A : Word → Bool) (x q : Word) :
    q ∈ AllAltTreeQueries M A x ↔
      ∃ w : Word, w.length = M.wBound x.length ∧ q ∈ queriesB A M.verifier (pairWord x w) := by
  simp only [AllAltTreeQueries, List.mem_toFinset, List.mem_flatMap, mem_wordsOfLen_iff]

/-- Every alternating tree query is contained in `AllTreeQueries M A x`. -/
theorem allAltTreeQueries_subset_allTreeQueries (M : NDetOracleMachine) (A : Word → Bool)
    (x : Word) :
    AllAltTreeQueries M A x ⊆ AllTreeQueries M A x := by
  intro q hq
  obtain ⟨w, hw, hqw⟩ := (mem_allAltTreeQueries_iff M A x q).mp hq
  exact (mem_allTreeQueries_iff M A x q).mpr ⟨w, Nat.le_of_eq hw, hqw⟩

/-- Alternating Oracle-Table Substitution Lemma (`alt_oracle_table_eval_eq`). -/
theorem alt_oracle_table_eval_eq (M : NDetOracleMachine) {A A' : Word → Bool} (x : Word)
    (hagree : ∀ q ∈ AllAltTreeQueries M A x, A' q = A q) :
    M.acceptsAlt A' x = M.acceptsAlt A x ∧
      AllAltTreeQueries M A' x = AllAltTreeQueries M A x := by
  have hbranch : ∀ w : Word, w.length = M.wBound x.length →
      evalB A' M.verifier (pairWord x w) = evalB A M.verifier (pairWord x w) ∧
      queriesB A' M.verifier (pairWord x w) = queriesB A M.verifier (pairWord x w) := by
    intro w hw
    exact evalB_and_queriesB_congr M.verifier (pairWord x w) fun q hq =>
      hagree q ((mem_allAltTreeQueries_iff M A x q).mpr ⟨w, hw, hq⟩)
  refine ⟨?_, ?_⟩
  · unfold NDetOracleMachine.acceptsAlt
    exact evalAltBits_congr true (M.wBound x.length) [] fun suf hs => by
      simpa using (hbranch suf hs).1
  · ext q
    simp only [mem_allAltTreeQueries_iff]
    constructor
    · rintro ⟨w, hw, hq⟩
      exact ⟨w, hw, (hbranch w hw).2 ▸ hq⟩
    · rintro ⟨w, hw, hq⟩
      exact ⟨w, hw, (hbranch w hw).2.symm ▸ hq⟩

/-- Unrelativized `PSPACE` (via alternating polynomial time `APTIME = PSPACE`). -/
def InPSPACE (L : Word → Bool) : Prop :=
  ∃ M : NDetOracleMachine, IsOracleFreeB M.verifier ∧
    ∀ x : Word, M.acceptsAlt emptyOracle x = L x

/-- **Book–Long–Selman Query-Pool-Bounded `PSPACE_B(A)` (`InPSPACEB A L`):**
`L` is decided by an alternating polynomial-time oracle machine `M` whose total query pool
across the ENTIRE alternating computation tree has polynomial cardinality
`|(AllAltTreeQueries M A x)| ≤ c_b * (|x| + 1) ^ d_b`. -/
def InPSPACEB (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ (M : NDetOracleMachine) (c_b d_b : Nat),
    (∀ x : Word, M.acceptsAlt A x = L x) ∧
    (∀ x : Word, (AllAltTreeQueries M A x).card ≤ c_b * (x.length + 1) ^ d_b)

/-! ### Structural Inclusions & Unrelativized Empty-Oracle Coincidences -/

/-- Structural inclusion `P(A) ⊆ NP_Q(A)`. -/
theorem inPA_subset_inNPQ {A L : Word → Bool} (h : InPA A L) : InNPQ A L := by
  obtain ⟨p, hp⟩ := h
  refine ⟨.ite p (.const [true]) (.const []), 0, 0, .headIsTrue (.snd (.fst .id)),
    trivial, fun x => ?_⟩
  simp only [evalB, evalW, unpairWord_pairWord, Option.map_some, Option.getD_some,
    Nat.zero_mul]
  cases hLx : L x
  · have hpx : evalB A p x = false := by rw [hp x, hLx]
    simp [hpx]
  · have hpx : evalB A p x = true := by rw [hp x, hLx]
    simp only [hpx, ↓reduceIte, true_iff]
    exact ⟨[], by simp, trivial⟩

/-- Structural inclusion `NP_Q(A) ⊆ NP_B(A)`: every deterministic query-list pre-computation
followed by an unrelativized `NP` phase has a polynomially bounded tree-wide query pool. -/
theorem inNPQ_subset_inNPB {A L : Word → Bool} (h : InNPQ A L) : InNPB A L := by
  obtain ⟨gen, c_w, d_w, v, hvf, hspec⟩ := h
  let ver : PolyOracleBool := .comp v (.pair (.pair (.fst .id) (.comp gen (.fst .id))) (.snd .id))
  let M : NDetOracleMachine := ⟨c_w, d_w, ver⟩
  refine ⟨M, (polyBoundW gen).1, (polyBoundW gen).2, ?_, ?_⟩
  · intro x
    apply Bool.eq_iff_iff.mpr
    rw [NDetOracleMachine.accepts_eq_true_iff, hspec x]
    constructor
    · rintro ⟨w, hw, hv⟩
      refine ⟨w, hw, ?_⟩
      simpa [M, ver, evalB, evalW, evalB_oracleFree_congr hvf emptyOracle A] using hv
    · rintro ⟨w, hw, hv⟩
      refine ⟨w, hw, ?_⟩
      simpa [M, ver, evalB, evalW, evalB_oracleFree_congr hvf A emptyOracle] using hv
  · intro x
    have hsub : AllTreeQueries M A x ⊆ (queriesW A gen x).toFinset := by
      intro q hq
      obtain ⟨w, _, hqw⟩ := (mem_allTreeQueries_iff M A x q).mp hq
      have hqnil := queriesB_eq_nil_of_oracleFree hvf A (pairWord (pairWord x (evalW A gen x)) w)
      simp only [M, ver, queriesB, queriesW, evalW, unpairWord_pairWord,
        Option.map_some, Option.getD_some, hqnil, List.nil_append, List.append_nil] at hqw
      exact List.mem_toFinset.mpr hqw
    exact Nat.le_trans (Finset.card_le_card hsub)
      (Nat.le_trans (List.toFinset_card_le _) (polyBoundW_sound gen A x).2.1)

/-- Structural inclusion `P(A) ⊆ NP_B(A)`. -/
theorem inPA_subset_inNPB {A L : Word → Bool} (h : InPA A L) : InNPB A L :=
  inNPQ_subset_inNPB (inPA_subset_inNPQ h)

/-- Structural inclusion `NP_B(A) ⊆ NP(A)`. -/
theorem inNPB_subset_inNPA {A L : Word → Bool} (h : InNPB A L) : InNPA A L := by
  obtain ⟨M, _, _, hacc, _⟩ := h
  exact ⟨M, hacc⟩

/-- Unrelativized inclusion `P ⊆ NP`. -/
theorem inP_subset_inNP {L : Word → Bool} (h : InP L) : InNP L := by
  obtain ⟨p, hpf, hp⟩ := h
  refine ⟨⟨0, 0, .comp p (.fst .id)⟩, ⟨hpf, trivial⟩, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [NDetOracleMachine.accepts_eq_true_iff]
  simp only [NDetOracleMachine.wBound, Nat.zero_mul, Nat.le_zero, List.length_eq_zero_iff,
    evalB, evalW, unpairWord_pairWord, Option.map_some, Option.getD_some, hp x]
  exact ⟨fun ⟨_, _, hL⟩ => hL, fun hL => ⟨[], rfl, hL⟩⟩

/-- Unrelativized empty-oracle coincidence `P(∅) = P`. -/
theorem inPA_empty_iff_inP (L : Word → Bool) : InPA emptyOracle L ↔ InP L := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨eraseOracleB p, (eraseOracle_sound.2 p).1,
      fun x => by rw [(eraseOracle_sound.2 p).2 x, hp x]⟩
  · rintro ⟨p, _, hp⟩
    exact ⟨p, hp⟩

/-- Unrelativized empty-oracle coincidence `NP(∅) = NP`. -/
theorem inNPA_empty_iff_inNP (L : Word → Bool) : InNPA emptyOracle L ↔ InNP L := by
  constructor
  · rintro ⟨M, hM⟩
    let M' : NDetOracleMachine := ⟨M.wCoeff, M.wDeg, eraseOracleB M.verifier⟩
    refine ⟨M', (eraseOracle_sound.2 M.verifier).1, fun x => ?_⟩
    apply Bool.eq_iff_iff.mpr
    rw [NDetOracleMachine.accepts_eq_true_iff, ← hM x, NDetOracleMachine.accepts_eq_true_iff]
    constructor <;> rintro ⟨w, hw, hv⟩ <;> refine ⟨w, hw, ?_⟩
    · simpa [M', (eraseOracle_sound.2 M.verifier).2] using hv
    · simpa [M', (eraseOracle_sound.2 M.verifier).2] using hv
  · rintro ⟨M, _, hM⟩
    exact ⟨M, hM⟩

/-- Unrelativized empty-oracle coincidence `NP_B(∅) = NP`. -/
theorem inNPB_empty_iff_inNP (L : Word → Bool) : InNPB emptyOracle L ↔ InNP L := by
  constructor
  · intro h
    exact (inNPA_empty_iff_inNP L).mp (inNPB_subset_inNPA h)
  · rintro ⟨M, hMf, hM⟩
    refine ⟨M, 0, 0, hM, fun x => ?_⟩
    have hemp : AllTreeQueries M emptyOracle x = ∅ := by
      ext q
      simp only [mem_allTreeQueries_iff, Finset.notMem_empty, iff_false, not_exists, not_and]
      intro w _
      rw [queriesB_eq_nil_of_oracleFree hMf]
      simp
    simp [hemp]

/-- Unrelativized empty-oracle coincidence `NP_Q(∅) = NP`. -/
theorem inNPQ_empty_iff_inNP (L : Word → Bool) : InNPQ emptyOracle L ↔ InNP L := by
  constructor
  · intro h
    exact (inNPB_empty_iff_inNP L).mp (inNPQ_subset_inNPB h)
  · rintro ⟨M, hMf, hM⟩
    refine ⟨.const [], M.wCoeff, M.wDeg, .comp M.verifier (.pair (.fst (.fst .id)) (.snd .id)),
      ⟨hMf, trivial, trivial⟩, fun x => ?_⟩
    rw [← hM x, NDetOracleMachine.accepts_eq_true_iff]
    simp [evalB, evalW, NDetOracleMachine.wBound]

/-- Unrelativized empty-oracle coincidence `co-NP_B(∅) = co-NP`. -/
theorem inCoNPB_empty_iff_inCoNP (L : Word → Bool) : InCoNPB emptyOracle L ↔ InCoNP L :=
  inNPB_empty_iff_inNP (langComplement L)

/-- Unrelativized empty-oracle coincidence `PSPACE_B(∅) = PSPACE`. -/
theorem inPSPACEB_empty_iff_inPSPACE (L : Word → Bool) : InPSPACEB emptyOracle L ↔ InPSPACE L := by
  constructor
  · rintro ⟨M, _, _, hacc, _⟩
    let M' : NDetOracleMachine := ⟨M.wCoeff, M.wDeg, eraseOracleB M.verifier⟩
    refine ⟨M', (eraseOracle_sound.2 M.verifier).1, fun x => ?_⟩
    rw [← hacc x]
    unfold NDetOracleMachine.acceptsAlt
    exact evalAltBits_congr true (M.wBound x.length) [] fun suf _ => by
      simpa [M'] using (eraseOracle_sound.2 M.verifier).2 (pairWord x suf)
  · rintro ⟨M, hMf, hM⟩
    refine ⟨M, 0, 0, hM, fun x => ?_⟩
    have hemp : AllAltTreeQueries M emptyOracle x = ∅ := by
      ext q
      simp only [mem_allAltTreeQueries_iff, Finset.notMem_empty, iff_false, not_exists, not_and]
      intro w _
      rw [queriesB_eq_nil_of_oracleFree hMf]
      simp
    simp [hemp]

/-- Decodes a 4-bit-block alternating witness: each block `true :: _ :: b :: _` emits payload bit
`b` (ignoring the two odd-indexed universal padding bits); any other head terminates the witness. -/
def decodeAltWitness : Word → Word
  | true :: _ :: b :: _ :: rest => b :: decodeAltWitness rest
  | _ => []

/-- Length of `decodeAltWitness u` is at most `u.length / 4`. -/
theorem decodeAltWitness_length_le (u : Word) : 4 * (decodeAltWitness u).length ≤ u.length := by
  match u with
  | true :: u₁ :: b :: u₂ :: rest =>
    have ih := decodeAltWitness_length_le rest
    simp only [decodeAltWitness, List.length_cons]
    omega
  | [] => simp [decodeAltWitness]
  | [_] => simp [decodeAltWitness]
  | [_, _] => simp [decodeAltWitness]
  | [_, _, _] => simp [decodeAltWitness]
  | false :: _ :: _ :: _ :: _ => simp [decodeAltWitness]

/-- Evaluates `evalAltBits` on a constant leaf predicate: always returns that constant. -/
private theorem evalAltBits_const (c : Bool) :
    ∀ (ex : Bool) (k : Nat) (pref : Word),
      evalAltBits (fun _ => c) ex k pref = c
  | _, 0, _ => rfl
  | true, k + 1, pref => by
    simp [evalAltBits, evalAltBits_const c false k]
  | false, k + 1, pref => by
    simp [evalAltBits, evalAltBits_const c true k]

/-- Shifting a fixed prefix `p` into the leaf predicate of `evalAltBits`. -/
private theorem evalAltBits_shift (f : Word → Bool) (p : Word) :
    ∀ (ex : Bool) (k : Nat) (pref : Word),
      evalAltBits (fun u => f (p ++ u)) ex k pref = evalAltBits f ex k (p ++ pref)
  | _, 0, pref => rfl
  | true, k + 1, pref => by
    simp only [evalAltBits, evalAltBits_shift f p false k, List.append_assoc]
  | false, k + 1, pref => by
    simp only [evalAltBits, evalAltBits_shift f p true k, List.append_assoc]

/-- Alternating `4 * m`-bit evaluation over `decodeAltWitness` equals existential quantification
over all witnesses `w` of length at most `m`. -/
theorem evalAltBits_decodeAltWitness (f : Word → Bool) :
    ∀ (m : Nat) (acc : Word),
      evalAltBits (fun u => f (acc ++ decodeAltWitness u)) true (4 * m) [] = true ↔
        ∃ w : Word, w.length ≤ m ∧ f (acc ++ w) = true := by
  intro m
  induction m with
  | zero =>
    intro acc
    simp only [evalAltBits, decodeAltWitness, List.append_nil, Nat.le_zero,
      List.length_eq_zero_iff]
    exact ⟨fun h => ⟨[], rfl, by simpa using h⟩, fun ⟨w, hw, hf⟩ => by subst hw; simpa using hf⟩
  | succ m ih =>
    intro acc
    have h4 : 4 * (m + 1) = (((4 * m + 1) + 1) + 1) + 1 := by omega
    rw [h4]
    simp only [evalAltBits, List.nil_append, List.cons_append]
    have hfalse_branch : ∀ (u₁ b u₂ : Bool),
        evalAltBits (fun u => f (acc ++ decodeAltWitness u)) true (4 * m) [false, u₁, b, u₂] =
          f acc := by
      intro u₁ b u₂
      have hsh := evalAltBits_shift (fun u => f (acc ++ decodeAltWitness u)) [false, u₁, b, u₂]
        true (4 * m) []
      simp only [List.append_nil] at hsh
      rw [← hsh]
      have hcon : ∀ suf : Word, suf.length = 4 * m →
          f (acc ++ decodeAltWitness ([false, u₁, b, u₂] ++ suf)) = f acc := by
        intro suf _
        simp [decodeAltWitness]
      rw [evalAltBits_congr true (4 * m) [] (fun suf hs => by simpa using hcon suf hs)]
      exact evalAltBits_const (f acc) true (4 * m) []
    have htrue_branch : ∀ (u₁ b u₂ : Bool),
        evalAltBits (fun u => f (acc ++ decodeAltWitness u)) true (4 * m) [true, u₁, b, u₂] =
          evalAltBits (fun u => f ((acc ++ [b]) ++ decodeAltWitness u)) true (4 * m) [] := by
      intro u₁ b u₂
      have hsh := evalAltBits_shift (fun u => f (acc ++ decodeAltWitness u)) [true, u₁, b, u₂]
        true (4 * m) []
      simp only [List.append_nil] at hsh
      rw [← hsh]
      exact evalAltBits_congr true (4 * m) [] fun suf _ => by
        simp [decodeAltWitness, List.append_assoc]
    simp only [hfalse_branch, htrue_branch, Bool.and_self, Bool.or_self, Bool.or_eq_true, ih]
    constructor
    · rintro (h0 | ⟨w, hw, hf⟩ | ⟨w, hw, hf⟩)
      · exact ⟨[], Nat.zero_le _, by simpa using h0⟩
      · exact ⟨false :: w, Nat.succ_le_succ hw, by simpa [List.append_assoc] using hf⟩
      · exact ⟨true :: w, Nat.succ_le_succ hw, by simpa [List.append_assoc] using hf⟩
    · rintro ⟨w, hw, hf⟩
      cases w with
      | nil => exact Or.inl (by simpa using hf)
      | cons b rest =>
        have hrl : rest.length ≤ m := by simp at hw; omega
        cases b
        · exact Or.inr (Or.inl ⟨rest, hrl, by simpa [List.append_assoc] using hf⟩)
        · exact Or.inr (Or.inr ⟨rest, hrl, by simpa [List.append_assoc] using hf⟩)

/-- Oracle-free `PolyOracleWord` step body computing one 4-bit block of `decodeAltWitness`. -/
def decodeAltWitnessStep : PolyOracleWord :=
  let rem := .fst (.snd .id)
  let acc := .snd (.snd .id)
  let canStep := .and (.headIsTrue rem) (.leLen (.const [false, false, false, false]) rem)
  let bit := .ite (.headIsTrue (.tail (.tail rem))) (.const [true]) (.const [false])
  let remNext := .tail (.tail (.tail (.tail rem)))
  .ite canStep (.pair remNext (.append acc bit)) (.pair (.const []) acc)

/-- Oracle-free `PolyOracleWord` computing `decodeAltWitness u` in polynomial time. -/
def decodeAltWitnessProg : PolyOracleWord :=
  .snd (.iter .id (.pair .id .id) (.pair .id (.const [])) decodeAltWitnessStep)

/-- `decodeAltWitnessProg` is syntactically oracle-free. -/
theorem isOracleFreeW_decodeAltWitnessProg : IsOracleFreeW decodeAltWitnessProg := by
  simp [decodeAltWitnessProg, decodeAltWitnessStep, IsOracleFreeW, IsOracleFreeB]

/-- Exact correctness of `decodeAltWitnessProg`: evaluates to `decodeAltWitness u` on every oracle. -/
theorem evalW_decodeAltWitnessProg (A : Word → Bool) (u : Word) :
    evalW A decodeAltWitnessProg u = decodeAltWitness u := by
  have hinv : ∀ (k : Nat) (rem acc : Word),
      rem.length ≤ k → rem.length + acc.length ≤ u.length →
      iterLoop (fun s => evalW A decodeAltWitnessStep (pairWord u s))
        (3 * u.length + 1) (pairWord rem acc) k =
        pairWord [] (acc ++ decodeAltWitness rem) := by
    intro k
    induction k with
    | zero =>
      intro rem acc hr hsum
      have hnil : rem = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hr)
      subst hnil
      simp only [iterLoop, decodeAltWitness, List.append_nil]
      exact List.take_of_length_le (by simp; omega)
    | succ k ih =>
      intro rem acc hr hsum
      have hstep : iterLoop (fun s => evalW A decodeAltWitnessStep (pairWord u s))
          (3 * u.length + 1) (pairWord rem acc) (k + 1) =
          iterLoop (fun s => evalW A decodeAltWitnessStep (pairWord u s))
            (3 * u.length + 1)
            ((evalW A decodeAltWitnessStep (pairWord u ((pairWord rem acc).take (3 * u.length + 1)))).take
              (3 * u.length + 1)) k := by
        -- Shift one iteration of `iterLoop` from the front:
        have hshift : ∀ (f : Word → Word) (cap : Nat) (s0 : Word) (n : Nat),
            iterLoop f cap s0 (n + 1) = iterLoop f cap ((f (s0.take cap)).take cap) n := by
          intro f cap s0 n
          induction n with
          | zero => simp [iterLoop]
          | succ n ihn =>
            calc iterLoop f cap s0 (n + 2)
                = (f (iterLoop f cap s0 (n + 1))).take cap := rfl
              _ = (f (iterLoop f cap ((f (s0.take cap)).take cap) n)).take cap := by rw [ihn]
              _ = iterLoop f cap ((f (s0.take cap)).take cap) (n + 1) := rfl
        exact hshift _ _ _ k
      rw [hstep]
      have htake0 : (pairWord rem acc).take (3 * u.length + 1) = pairWord rem acc :=
        List.take_of_length_le (by simp; omega)
      rw [htake0]
      match rem with
      | true :: u₁ :: b :: u₂ :: rest =>
        have hstep_val : evalW A decodeAltWitnessStep (pairWord u (pairWord (true :: u₁ :: b :: u₂ :: rest) acc)) =
            pairWord rest (acc ++ [b]) := by
          cases b <;> simp [decodeAltWitnessStep, evalW, evalB]
        rw [hstep_val]
        have htake1 : (pairWord rest (acc ++ [b])).take (3 * u.length + 1) =
            pairWord rest (acc ++ [b]) :=
          List.take_of_length_le (by simp at hsum ⊢; omega)
        rw [htake1]
        have hr' : rest.length ≤ k := by simp at hr; omega
        have hsum' : rest.length + (acc ++ [b]).length ≤ u.length := by simp at hsum ⊢; omega
        rw [ih rest (acc ++ [b]) hr' hsum']
        simp [decodeAltWitness, List.append_assoc]
      | [] =>
        have hstep_val : evalW A decodeAltWitnessStep (pairWord u (pairWord [] acc)) =
            pairWord [] acc := by
          simp [decodeAltWitnessStep, evalW, evalB]
        rw [hstep_val, List.take_of_length_le (by simp; omega)]
        simpa [decodeAltWitness] using ih [] acc (Nat.zero_le _) (by simpa using hsum)
      | [b₀] =>
        have hstep_val : evalW A decodeAltWitnessStep (pairWord u (pairWord [b₀] acc)) =
            pairWord [] acc := by
          cases b₀ <;> simp [decodeAltWitnessStep, evalW, evalB]
        rw [hstep_val, List.take_of_length_le (by simp; omega)]
        simpa [decodeAltWitness] using ih [] acc (Nat.zero_le _) (by simp at hsum ⊢; omega)
      | [b₀, b₁] =>
        have hstep_val : evalW A decodeAltWitnessStep (pairWord u (pairWord [b₀, b₁] acc)) =
            pairWord [] acc := by
          cases b₀ <;> simp [decodeAltWitnessStep, evalW, evalB]
        rw [hstep_val, List.take_of_length_le (by simp; omega)]
        simpa [decodeAltWitness] using ih [] acc (Nat.zero_le _) (by simp at hsum ⊢; omega)
      | [b₀, b₁, b₂] =>
        have hstep_val : evalW A decodeAltWitnessStep (pairWord u (pairWord [b₀, b₁, b₂] acc)) =
            pairWord [] acc := by
          cases b₀ <;> simp [decodeAltWitnessStep, evalW, evalB]
        rw [hstep_val, List.take_of_length_le (by simp; omega)]
        simpa [decodeAltWitness] using ih [] acc (Nat.zero_le _) (by simp at hsum ⊢; omega)
      | false :: u₁ :: b :: u₂ :: rest =>
        have hstep_val : evalW A decodeAltWitnessStep
            (pairWord u (pairWord (false :: u₁ :: b :: u₂ :: rest) acc)) = pairWord [] acc := by
          simp [decodeAltWitnessStep, evalW, evalB]
        rw [hstep_val, List.take_of_length_le (by simp; omega)]
        simpa [decodeAltWitness] using ih [] acc (Nat.zero_le _) (by simp at hsum ⊢; omega)
  have hmain := hinv u.length u [] (Nat.le_refl _) (by simp)
  have hcap' : (pairWord u u).length = 3 * u.length + 1 := by simp; omega
  simp only [decodeAltWitnessProg, evalW, hcap']
  rw [hmain]
  simp

/-- Structural inclusion `NP_B(A) ⊆ PSPACE_B(A)` preserving the exact query-pool bound. -/
theorem inNPB_subset_inPSPACEB {A L : Word → Bool} (h : InNPB A L) : InPSPACEB A L := by
  obtain ⟨M, c_b, d_b, hacc, hpool⟩ := h
  let M' : NDetOracleMachine :=
    ⟨4 * M.wCoeff, M.wDeg, .comp M.verifier (.pair (.fst .id) (.comp decodeAltWitnessProg (.snd .id)))⟩
  refine ⟨M', c_b, d_b, ?_, ?_⟩
  · intro x
    have hw : M'.wBound x.length = 4 * M.wBound x.length := by
      simp [M', NDetOracleMachine.wBound, Nat.mul_assoc]
    apply Bool.eq_iff_iff.mpr
    rw [← hacc x, NDetOracleMachine.accepts_eq_true_iff]
    unfold NDetOracleMachine.acceptsAlt
    rw [hw]
    have hpred : (fun w => evalB A M'.verifier (pairWord x w)) =
        (fun w => evalB A M.verifier (pairWord x ([] ++ decodeAltWitness w))) := by
      funext w
      simp [M', evalB, evalW, evalW_decodeAltWitnessProg]
    rw [hpred, evalAltBits_decodeAltWitness (fun w => evalB A M.verifier (pairWord x w))
      (M.wBound x.length) []]
    simp
  · intro x
    have hsub : AllAltTreeQueries M' A x ⊆ AllTreeQueries M A x := by
      intro q hq
      obtain ⟨u, hu, hqu⟩ := (mem_allAltTreeQueries_iff M' A x q).mp hq
      have hqnil : queriesW A decodeAltWitnessProg u = [] :=
        (oracleFree_eval_and_queries.1 decodeAltWitnessProg isOracleFreeW_decodeAltWitnessProg A A u).1
      simp only [M', queriesB, queriesW, evalW, unpairWord_pairWord, Option.map_some,
        Option.getD_some, hqnil, evalW_decodeAltWitnessProg, List.nil_append] at hqu
      refine (mem_allTreeQueries_iff M A x q).mpr ⟨decodeAltWitness u, ?_, hqu⟩
      have h4 := decodeAltWitness_length_le u
      have hw : M'.wBound x.length = 4 * M.wBound x.length := by
        simp [M', NDetOracleMachine.wBound, Nat.mul_assoc]
      omega
    exact Nat.le_trans (Finset.card_le_card hsub) (hpool x)

/-- Unrelativized inclusion `NP ⊆ PSPACE`. -/
theorem inNP_subset_inPSPACE {L : Word → Bool} (h : InNP L) : InPSPACE L :=
  (inPSPACEB_empty_iff_inPSPACE L).mp (inNPB_subset_inPSPACEB ((inNPB_empty_iff_inNP L).mpr h))

/-- Structural inclusion `P(A) ⊆ PSPACE_B(A)`. -/
theorem inPA_subset_inPSPACEB {A L : Word → Bool} (h : InPA A L) : InPSPACEB A L :=
  inNPB_subset_inPSPACEB (inPA_subset_inNPB h)

/-- Unrelativized inclusion `P ⊆ PSPACE`. -/
theorem inP_subset_inPSPACE {L : Word → Bool} (h : InP L) : InPSPACE L :=
  inNP_subset_inPSPACE (inP_subset_inNP h)

end PNP.BLS84
