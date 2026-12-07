/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.BHL95SparseConjTallyTheoremCore
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi

/-!
# Buhrman–Hemaspaandra–Longpré (1995): Sharpness Contrasts & Executable Witnesses

Establishes the unconditional optimality of conjunctive polynomial-time reducibility (`≤_c^p`) in
Harry Buhrman, Edith Hemaspaandra, & Luc Longpré, *"SPARSE Reduces Conjunctively to TALLY"*,
*SIAM Journal on Computing* **24**(3):673–681, 1995 (`doi:10.1137/0224044`; preliminary version
in *8th IEEE Structure in Complexity Theory*, 1993, pp. 208–214, `doi:10.1109/sct.1993.336525`),
together with executable `decide` witnesses and the unified master theorem:

1. **Unconditional `≰_{k-tt}^p` Optimality (`bhl95_sparse_not_k_tt_to_tally`):**
   Constructs a single `1`-sparse language `S` (`|S ∩ {0, 1}^n| ≤ 1`) that is NOT `≤_{k-tt}^p`-reducible
   to ANY tally language `T`, simultaneously for EVERY fixed constant `k : Nat`, via finite profile
   pigeonhole (`(L + 3)^k · 2^{2^k} < 2^n`). Thus unbounded `poly(n)` conjunctive queries are
   strictly necessary.
2. **Unconditional `≰_m^p` Optimality (`bhl95_sparse_not_many_one_to_tally`):**
   Direct corollary showing `SPARSE ≰_m^p TALLY`: there exists a `1`-sparse language that does not
   many-one reduce to any tally language.
3. **Unconditional `≰_d^p` Optimality (`bhl95_sparse_not_disj_to_tally`):**
   Constructs an explicit `1`-sparse language `S` via the BHL95 covered-string pigeonhole argument
   (`L + 1 < 2^n` forces a string whose every unary query is shared with another `n`-bit string)
   proving `SPARSE ≰_d^p TALLY`: disjunctive reducibility cannot replace conjunctive reducibility.
4. **Executable `decide` Witnesses (Section 4):**
   Four finite kernel-evaluated witnesses verifying the CRT prime-modulus isolator on
   `S₃ = {1, 5} ⊆ {0..7}` with primes `[2, 3, 5, 7, 11, 13, 17]`, the prime-divisor cardinality
   bound `< 3` on `0 < d < 8`, the `≤_m^p` pigeonhole inequality `|unary ≤ 3| = 4 < 8 = |{0,1}³|`,
   and exact `≤_c^p` vs `≤_d^p` De Morgan duality.
5. **Master Theorem (`bhl95_master_theorem`):**
   Bundles Flagship Theorems 1 & 2, all three optimality separations, and all four `decide`
   witnesses into a single theorem.
-/

namespace PNP.BHL95

/-! ## Section 1: Strict Diagonalization Schedule & `1`-Sparse Languages -/

/-- Strictly increasing diagonalization schedule built from a lower-bound-respecting step
function `nextLen e minN ≥ minN`. -/
def diagSchedule (nextLen : Nat → Nat → Nat) : Nat → Nat
  | 0 => nextLen 0 0
  | e + 1 => nextLen (e + 1) (diagSchedule nextLen e + 1)

/-- `diagSchedule nextLen` is strictly monotone whenever `∀ e minN, minN ≤ nextLen e minN`. -/
theorem diagSchedule_strictMono {nextLen : Nat → Nat → Nat}
    (hge : ∀ e minN, minN ≤ nextLen e minN) :
    StrictMono (diagSchedule nextLen) :=
  strictMono_nat_of_lt_succ fun e =>
    lt_of_lt_of_le (Nat.lt_succ_self _) (hge (e + 1) (diagSchedule nextLen e + 1))

/-- `diagSchedule nextLen` is injective whenever `∀ e minN, minN ≤ nextLen e minN`. -/
theorem diagSchedule_injective {nextLen : Nat → Nat → Nat}
    (hge : ∀ e minN, minN ≤ nextLen e minN) :
    Function.Injective (diagSchedule nextLen) :=
  (diagSchedule_strictMono hge).injective

/-- Language containing at most one string per length `n`, selected by `pick n`. -/
def oneSparseAt (pick : Nat → Option Word) : Lang := fun x =>
  match pick x.length with
  | none => false
  | some w => decide (x = w)

/-- Every `oneSparseAt` language is `1`-sparse (`IsSparse` with constant bound `1`). -/
theorem oneSparseAt_isSparse (pick : Nat → Option Word) : IsSparse (oneSparseAt pick) := by
  refine ⟨PolyBound.const 1, fun n => ?_⟩
  cases hp : pick n with
  | none =>
    have hempty : (Finset.univ.filter fun w : Fin n → Bool =>
        oneSparseAt pick (List.ofFn w) = true) = ∅ := by
      ext w; simp [oneSparseAt, hp]
    simp [hempty, PolyBound.eval_const]
  | some u =>
    by_cases hlen : u.length = n
    · let uv : Fin n → Bool := fun j => u[j.1]'(by omega)
      have huv : List.ofFn uv = u := by
        apply List.ext_getElem (by simp [hlen])
        intro i hi _; simp [uv]
      have hsub : (Finset.univ.filter fun w : Fin n → Bool =>
          oneSparseAt pick (List.ofFn w) = true) ⊆ ({uv} : Finset (Fin n → Bool)) := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, oneSparseAt,
          List.length_ofFn, hp, decide_eq_true_eq] at hw
        rw [Finset.mem_singleton]
        funext j
        have := congrArg (fun l : Word => l.getD j.1 false) (hw.trans huv.symm)
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem] using this
      simpa [PolyBound.eval_const] using Finset.card_le_card hsub
    · have hempty : (Finset.univ.filter fun w : Fin n → Bool =>
          oneSparseAt pick (List.ofFn w) = true) = ∅ := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, oneSparseAt,
          List.length_ofFn, hp, decide_eq_true_eq, Finset.notMem_empty, iff_false]
        intro heq; exact hlen (by simpa using (congrArg List.length heq).symm)
      simp [hempty, PolyBound.eval_const]

/-- Helper: every word decoded from `decodeWordList w` has length `≤ w.length`. -/
theorem mem_decodeWordList_length_le {w q : Word} (hq : q ∈ decodeWordList w) :
    q.length ≤ w.length := by
  have hgen : ∀ (n : Nat) (u : Word), u.length ≤ n → q ∈ decodeWordList u → q.length ≤ u.length := by
    intro n
    induction n with
    | zero =>
      intro u hu h
      cases u with
      | nil => simp [decodeWordList] at h
      | cons _ _ => simp at hu
    | succ n ih =>
      intro u hu h
      cases u with
      | nil => simp [decodeWordList] at h
      | cons b bs =>
        rw [decodeWordList] at h
        simp only [List.mem_cons] at h
        rcases h with rfl | htail
        · dsimp [decodePairFst]
          exact le_trans (List.length_take_le' _ _) (by simp; omega)
        · have hsnd_lt : (decodePairSnd (b :: bs)).length ≤ n := by
            simp only [decodePairSnd, List.length_drop, List.length_cons] at hu ⊢; omega
          exact le_trans (ih _ hsnd_lt htail) (by simp [decodePairSnd]; omega)
  exact hgen w.length w (le_refl _) hq

/-- Power of a `PolyBound`: `(B.pow k).eval n = (B.eval n) ^ k`. -/
def PolyBound.pow (B : PolyBound) : Nat → PolyBound
  | 0 => PolyBound.const 1
  | k + 1 => B.mul (B.pow k)

/-- Exact evaluation formula for `PolyBound.pow`. -/
theorem PolyBound.eval_pow (B : PolyBound) (k n : Nat) :
    (B.pow k).eval n = (B.eval n) ^ k := by
  induction k with
  | zero => simp [PolyBound.pow, PolyBound.eval_const]
  | succ k ih => rw [PolyBound.pow, PolyBound.eval_mul, ih, Nat.pow_succ']

/-- `List.ofFn` on `Fin n → Bool` is injective. -/
private theorem list_ofFn_injective (n : Nat) :
    Function.Injective (List.ofFn : (Fin n → Bool) → Word) := by
  intro x y h
  funext j
  have hget := congrArg (fun l : Word => l.getD j.1 false) h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem] using hget

/-! ## Section 2: Unconditional `≰_{k-tt}^p` & `≰_m^p` Optimality Separations -/

/-- Tally-observable profile of an `n`-bit string under a `k`-query bounded truth-table
reduction `(Q, ev)` with query-length bound `L`. -/
def kttProfile (k L n : Nat) (Q : Word → List Word) (ev : Word → Word → Bool)
    (x : Fin n → Bool) :
    (Fin k → Option (Option (Fin (L + 1)))) × ((Fin k → Bool) → Bool) :=
  let wx := List.ofFn x
  (fun j : Fin k =>
    if hlt : j.1 < (Q wx).length then
      let q := (Q wx)[j.1]'hlt
      if hlen : isUnary q = true ∧ q.length ≤ L then
        some (some ⟨q.length, Nat.lt_succ_of_le hlen.2⟩)
      else
        some none
    else
      none,
   fun v : Fin k → Bool =>
    ev wx ((List.range (Q wx).length).map fun j =>
      if hj : j < k then v ⟨j, hj⟩ else false))

/-- Two strings with equal `kttProfile` produce identical outputs under `(Q, ev)` for EVERY
tally oracle `T`. -/
theorem kttProfile_eq_implies_same_output {k L n : Nat}
    {Q : Word → List Word} {ev : Word → Word → Bool} {x y : Fin n → Bool}
    (hx_cnt : (Q (List.ofFn x)).length ≤ k) (hy_cnt : (Q (List.ofFn y)).length ≤ k)
    (hx_len : ∀ q ∈ Q (List.ofFn x), q.length ≤ L)
    (hy_len : ∀ q ∈ Q (List.ofFn y), q.length ≤ L)
    (hprof : kttProfile k L n Q ev x = kttProfile k L n Q ev y)
    {T : Lang} (hT : IsTally T) :
    ev (List.ofFn x) ((Q (List.ofFn x)).map T) = ev (List.ofFn y) ((Q (List.ofFn y)).map T) := by
  have hq_eq : (kttProfile k L n Q ev x).1 = (kttProfile k L n Q ev y).1 := congrArg Prod.fst hprof
  have hev_eq : (kttProfile k L n Q ev x).2 = (kttProfile k L n Q ev y).2 := congrArg Prod.snd hprof
  have hlen_eq : (Q (List.ofFn x)).length = (Q (List.ofFn y)).length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hjk : (Q (List.ofFn x)).length < k := lt_of_lt_of_le hlt hy_cnt
      have h1 := congrFun hq_eq ⟨(Q (List.ofFn x)).length, hjk⟩
      simp only [kttProfile, lt_irrefl, ↓reduceDIte, hlt] at h1
      split_ifs at h1
    · have hjk : (Q (List.ofFn y)).length < k := lt_of_lt_of_le hgt hx_cnt
      have h1 := congrFun hq_eq ⟨(Q (List.ofFn y)).length, hjk⟩
      simp only [kttProfile, hgt, ↓reduceDIte, lt_irrefl] at h1
      split_ifs at h1
  let v : Fin k → Bool := fun j =>
    if hj : j.1 < (Q (List.ofFn x)).length then T ((Q (List.ofFn x))[j.1]'hj) else false
  have hmap_x : (Q (List.ofFn x)).map T =
      (List.range (Q (List.ofFn x)).length).map (fun j => if hj : j < k then v ⟨j, hj⟩ else false) := by
    apply List.ext_getElem (by simp)
    intro j hj₁ _
    simp only [List.length_map] at hj₁
    have hjk : j < k := lt_of_lt_of_le hj₁ hx_cnt
    simp [v, hjk, hj₁]
  have hmap_y : (Q (List.ofFn y)).map T =
      (List.range (Q (List.ofFn y)).length).map (fun j => if hj : j < k then v ⟨j, hj⟩ else false) := by
    apply List.ext_getElem (by simp)
    intro j hj₁ _
    simp only [List.length_map] at hj₁
    have hjx : j < (Q (List.ofFn x)).length := hlen_eq ▸ hj₁
    have hjk : j < k := lt_of_lt_of_le hj₁ hy_cnt
    simp only [List.getElem_map, List.getElem_range, hjk, ↓reduceDIte, v, hjx]
    have hfj := congrFun hq_eq ⟨j, hjk⟩
    simp only [kttProfile, hjx, hj₁, ↓reduceDIte] at hfj
    have hqx_le : ((Q (List.ofFn x))[j]'hjx).length ≤ L := hx_len _ (List.getElem_mem hjx)
    have hqy_le : ((Q (List.ofFn y))[j]'hj₁).length ≤ L := hy_len _ (List.getElem_mem hj₁)
    cases hux : isUnary ((Q (List.ofFn x))[j]'hjx) <;>
      cases huy : isUnary ((Q (List.ofFn y))[j]'hj₁)
    · have hTx : T ((Q (List.ofFn x))[j]'hjx) = false := by
        cases h : T ((Q (List.ofFn x))[j]'hjx)
        · rfl
        · exact absurd (hT _ h) (by simp [hux])
      have hTy : T ((Q (List.ofFn y))[j]'hj₁) = false := by
        cases h : T ((Q (List.ofFn y))[j]'hj₁)
        · rfl
        · exact absurd (hT _ h) (by simp [huy])
      rw [hTx, hTy]
    · simp only [hux, huy, hqy_le, Bool.false_eq_true, false_and, true_and, ↓reduceDIte] at hfj
      cases hfj
    · simp only [hux, huy, hqx_le, Bool.false_eq_true, false_and, true_and, ↓reduceDIte] at hfj
      cases hfj
    · simp only [hux, huy, hqx_le, hqy_le, and_self, ↓reduceDIte, Option.some.injEq, Fin.mk.injEq] at hfj
      have hwx : (Q (List.ofFn x))[j]'hjx = unary ((Q (List.ofFn x))[j]'hjx).length :=
        (isUnary_eq_true _).mp hux
      have hwy : (Q (List.ofFn y))[j]'hj₁ = unary ((Q (List.ofFn y))[j]'hj₁).length :=
        (isUnary_eq_true _).mp huy
      rw [hwy, ← hfj, ← hwx]
  rw [hmap_x, hmap_y]
  exact congrFun hev_eq v

/-- Finite pigeonhole lemma for `k`-tt reductions to tally oracles: whenever
`(L + 3) ^ k * 2 ^ (2 ^ k) < 2 ^ n`, two distinct `n`-bit strings have identical `kttProfile`. -/
theorem exists_ktt_collision {k L n : Nat}
    (Q : Word → List Word) (ev : Word → Word → Bool)
    (hcard : (L + 3) ^ k * 2 ^ (2 ^ k) < 2 ^ n) :
    ∃ x y : Fin n → Bool, x ≠ y ∧ kttProfile k L n Q ev x = kttProfile k L n Q ev y := by
  have hlt : Fintype.card ((Fin k → Option (Option (Fin (L + 1)))) × ((Fin k → Bool) → Bool)) <
      Fintype.card (Fin n → Bool) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
      Fintype.card_bool]
    simpa [Nat.add_assoc] using hcard
  exact Fintype.exists_ne_map_eq_of_card_lt (kttProfile k L n Q ev) hlt

private abbrev KTTCode := Nat × WordProg × PolyBound × WordProg × PolyBound

private instance : Nonempty WordProg := ⟨.const []⟩
private instance : Nonempty PolyBound := ⟨PolyBound.const 0⟩

private noncomputable def enumKTT : Nat → KTTCode :=
  Classical.choose (exists_surjective_nat KTTCode)

private theorem enumKTT_surjective : Function.Surjective enumKTT :=
  Classical.choose_spec (exists_surjective_nat KTTCode)

private def kttProfilePoly (k : Nat) (BQ : PolyBound) : PolyBound :=
  (PolyBound.const (2 ^ (2 ^ k))).mul ((BQ.add (PolyBound.const 3)).pow k)

private theorem kttProfilePoly_ge (k : Nat) (BQ : PolyBound) (n : Nat) :
    (BQ.eval n + 3) ^ k * 2 ^ (2 ^ k) ≤ (kttProfilePoly k BQ).eval n := by
  have ha := BQ.eval_add_ge (PolyBound.const 3) n
  simp only [PolyBound.eval_const] at ha
  have hpow : (BQ.eval n + 3) ^ k ≤ ((BQ.add (PolyBound.const 3)).pow k).eval n := by
    rw [PolyBound.eval_pow]; exact Nat.pow_le_pow_left ha k
  simp only [kttProfilePoly, PolyBound.eval_mul, PolyBound.eval_const]
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ hpow

private noncomputable def kttNextLen (e minN : Nat) : Nat :=
  let c := enumKTT e
  Classical.choose (PolyBound.exists_eval_lt_two_pow (kttProfilePoly c.1 c.2.2.1) minN)

private theorem kttNextLen_ge (e minN : Nat) : minN ≤ kttNextLen e minN :=
  (Classical.choose_spec
    (PolyBound.exists_eval_lt_two_pow (kttProfilePoly (enumKTT e).1 (enumKTT e).2.2.1) minN)).1

private theorem kttNextLen_lt (e minN : Nat) :
    let c := enumKTT e
    (c.2.2.1.eval (kttNextLen e minN) + 3) ^ c.1 * 2 ^ (2 ^ c.1) < 2 ^ (kttNextLen e minN) :=
  lt_of_le_of_lt (kttProfilePoly_ge (enumKTT e).1 (enumKTT e).2.2.1 (kttNextLen e minN))
    (Classical.choose_spec
      (PolyBound.exists_eval_lt_two_pow (kttProfilePoly (enumKTT e).1 (enumKTT e).2.2.1) minN)).2

private noncomputable def kttLen (e : Nat) : Nat := diagSchedule kttNextLen e

private theorem kttLen_injective : Function.Injective kttLen :=
  diagSchedule_injective kttNextLen_ge

private theorem kttLen_card_lt (e : Nat) :
    let c := enumKTT e
    (c.2.2.1.eval (kttLen e) + 3) ^ c.1 * 2 ^ (2 ^ c.1) < 2 ^ (kttLen e) := by
  cases e with
  | zero => exact kttNextLen_lt 0 0
  | succ e => exact kttNextLen_lt (e + 1) (diagSchedule kttNextLen e + 1)

private def decodeKTTQ (k : Nat) (pQ : WordProg) (BQ : PolyBound) (x : Word) : List Word :=
  (decodeWordList ((evalWordProg pQ (BQ.eval x.length) x).getD [])).take k

private def decodeKTTEv (pEv : WordProg) (BEv : PolyBound) (x ans : Word) : Bool :=
  ((evalWordProg pEv (BEv.eval (encodePair x ans).length) (encodePair x ans)).getD []).headD false

private theorem decodeKTTQ_length_le (k : Nat) (pQ : WordProg) (BQ : PolyBound) (x : Word) :
    (decodeKTTQ k pQ BQ x).length ≤ k := by
  simp [decodeKTTQ]

private theorem decodeKTTQ_mem_len_le (k : Nat) (pQ : WordProg) (BQ : PolyBound) (x q : Word)
    (hq : q ∈ decodeKTTQ k pQ BQ x) : q.length ≤ BQ.eval x.length := by
  have hmem : q ∈ decodeWordList ((evalWordProg pQ (BQ.eval x.length) x).getD []) :=
    List.mem_of_mem_take hq
  have h1 := mem_decodeWordList_length_le hmem
  cases hev : evalWordProg pQ (BQ.eval x.length) x with
  | none =>
    simp [hev, decodeWordList] at hmem
  | some w =>
    simp only [hev, Option.getD_some] at h1
    exact le_trans h1 (evalWordProg_length_le hev)

private noncomputable def kttDiagWitness (e : Nat) :
    { p : (Fin (kttLen e) → Bool) × (Fin (kttLen e) → Bool) //
      p.1 ≠ p.2 ∧
      let c := enumKTT e
      kttProfile c.1 (c.2.2.1.eval (kttLen e)) (kttLen e)
        (decodeKTTQ c.1 c.2.1 c.2.2.1) (decodeKTTEv c.2.2.2.1 c.2.2.2.2) p.1 =
      kttProfile c.1 (c.2.2.1.eval (kttLen e)) (kttLen e)
        (decodeKTTQ c.1 c.2.1 c.2.2.1) (decodeKTTEv c.2.2.2.1 c.2.2.2.2) p.2 } := by
  let c := enumKTT e
  have hex := exists_ktt_collision (k := c.1) (L := c.2.2.1.eval (kttLen e)) (n := kttLen e)
    (decodeKTTQ c.1 c.2.1 c.2.2.1) (decodeKTTEv c.2.2.2.1 c.2.2.2.2) (kttLen_card_lt e)
  exact ⟨⟨Classical.choose hex, Classical.choose (Classical.choose_spec hex)⟩,
    Classical.choose_spec (Classical.choose_spec hex)⟩

private noncomputable def kttDiagPick (n : Nat) : Option Word := by
  classical
  exact if h : ∃ e : Nat, kttLen e = n then
    some (List.ofFn (kttDiagWitness (Classical.choose h)).1.1)
  else
    none

/-- Explicit `1`-sparse diagonalizer defeating EVERY bounded truth-table reduction `≤_{k-tt}^p`
(for every constant `k`) to EVERY tally language simultaneously. -/
noncomputable def kttDiagSparse : Lang := oneSparseAt kttDiagPick

/-- **Sharpness Theorem 1 (`bhl95_sparse_not_k_tt_to_tally`):**
`SPARSE ≰_{k-tt}^p TALLY` simultaneously for every constant `k : Nat`: there exists a single
`1`-sparse language `S` such that for every `k : Nat` and every tally language `T`,
`¬ PolyBoundedTTRed k S T`. Unbounded `poly(n)` conjunctive queries are strictly necessary. -/
theorem bhl95_sparse_not_k_tt_to_tally :
    ∃ S : Lang, IsSparse S ∧ ∀ (k : Nat) (T : Lang), IsTally T → ¬ PolyBoundedTTRed k S T := by
  refine ⟨kttDiagSparse, oneSparseAt_isSparse kttDiagPick, fun k T hT hred => ?_⟩
  rcases hred with ⟨Q, ev, hQ, hev, hqcnt, hspec⟩
  rcases hQ.exists_eval with ⟨pQ, BQ, hpQ⟩
  rcases hev.exists_eval with ⟨pEv, BEv, hpEv⟩
  rcases enumKTT_surjective (k, pQ, BQ, pEv, BEv) with ⟨e, he⟩
  have hpick : kttDiagPick (kttLen e) = some (List.ofFn (kttDiagWitness e).1.1) := by
    unfold kttDiagPick
    have hex : ∃ e' : Nat, kttLen e' = kttLen e := ⟨e, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hch : Classical.choose hex = e := kttLen_injective (Classical.choose_spec hex)
    rw [hch]
  let x := (kttDiagWitness e).1.1
  let y := (kttDiagWitness e).1.2
  have hne : x ≠ y := (kttDiagWitness e).2.1
  have hprof := (kttDiagWitness e).2.2
  have hSx : kttDiagSparse (List.ofFn x) = true := by
    simp [kttDiagSparse, oneSparseAt, hpick, x]
  have hSy : kttDiagSparse (List.ofFn y) = false := by
    simp only [kttDiagSparse, oneSparseAt, List.length_ofFn, hpick, decide_eq_false_iff_not]
    intro hxy; exact hne (list_ofFn_injective (kttLen e) hxy).symm
  have hQ_eq : ∀ w : Word, decodeKTTQ k pQ BQ w = Q w := fun w => by
    simp only [decodeKTTQ, hpQ w, Option.getD_some, decodeWordList_encodeWordList]
    exact List.take_of_length_le (hqcnt w)
  have hEv_eq : ∀ w ans : Word, decodeKTTEv pEv BEv w ans = ev w ans := fun w ans => by
    unfold decodeKTTEv
    rw [hpEv (encodePair w ans)]
    simp
  have hsame : ev (List.ofFn x) ((Q (List.ofFn x)).map T) =
      ev (List.ofFn y) ((Q (List.ofFn y)).map T) := by
    have hprof' :
        kttProfile k (BQ.eval (kttLen e)) (kttLen e) (decodeKTTQ k pQ BQ) (decodeKTTEv pEv BEv) x =
        kttProfile k (BQ.eval (kttLen e)) (kttLen e) (decodeKTTQ k pQ BQ) (decodeKTTEv pEv BEv) y := by
      have htmp : ∀ c : KTTCode, c = enumKTT e →
          kttProfile c.1 (c.2.2.1.eval (kttLen e)) (kttLen e)
            (decodeKTTQ c.1 c.2.1 c.2.2.1) (decodeKTTEv c.2.2.2.1 c.2.2.2.2) x =
          kttProfile c.1 (c.2.2.1.eval (kttLen e)) (kttLen e)
            (decodeKTTQ c.1 c.2.1 c.2.2.1) (decodeKTTEv c.2.2.2.1 c.2.2.2.2) y := by
        rintro _ rfl; exact hprof
      exact htmp (k, pQ, BQ, pEv, BEv) he.symm
    have hs := kttProfile_eq_implies_same_output
      (decodeKTTQ_length_le k pQ BQ (List.ofFn x))
      (decodeKTTQ_length_le k pQ BQ (List.ofFn y))
      (fun q hq => by simpa using decodeKTTQ_mem_len_le k pQ BQ (List.ofFn x) q hq)
      (fun q hq => by simpa using decodeKTTQ_mem_len_le k pQ BQ (List.ofFn y) q hq)
      hprof' hT
    simpa [hQ_eq, hEv_eq] using hs
  have h1 := hspec (List.ofFn x)
  have h2 := hspec (List.ofFn y)
  rw [hSx] at h1; rw [hSy] at h2
  have hcontra : true = false := h1.trans (hsame.trans h2.symm)
  cases hcontra

/-- **Sharpness Theorem 2 (`bhl95_sparse_not_many_one_to_tally`):**
`SPARSE ≰_m^p TALLY`: there exists a `1`-sparse language `S` such that no tally language `T`
satisfies `S ≤_m^p T`. -/
theorem bhl95_sparse_not_many_one_to_tally :
    ∃ S : Lang, IsSparse S ∧ ∀ T : Lang, IsTally T → ¬ PolyManyOneRed S T := by
  obtain ⟨S, hS, hnot⟩ := bhl95_sparse_not_k_tt_to_tally
  exact ⟨S, hS, fun T hT hm => hnot 1 T hT hm.toBoundedTT⟩

/-! ## Section 3: Unconditional `≰_d^p` (Disjunctive) Optimality Separation -/

/-- A string `x ∈ {0, 1}^n` is *covered* under query generator `Q` if every unary query in `Q(x)`
also appears in `Q(y)` for some other `n`-bit string `y ≠ x`. -/
def IsCoveredWord (n : Nat) (Q : Word → List Word) (x : Fin n → Bool) : Prop :=
  ∀ q ∈ Q (List.ofFn x), isUnary q = true →
    ∃ y : Fin n → Bool, y ≠ x ∧ q ∈ Q (List.ofFn y)

/-- **BHL95 Covered-String Pigeonhole Lemma (`exists_covered_word`):**
Whenever `L + 1 < 2 ^ n` and every query in `Q(x)` has length `≤ L`, there exists an `n`-bit
string `x` that is covered under `Q` (because uncovered strings inject into `Fin (L + 1)` via
their private unary queries). -/
theorem exists_covered_word {n L : Nat} (Q : Word → List Word)
    (hlen : ∀ x : Fin n → Bool, ∀ q ∈ Q (List.ofFn x), q.length ≤ L)
    (hcard : L + 1 < 2 ^ n) :
    ∃ x : Fin n → Bool, IsCoveredWord n Q x := by
  by_contra hall
  push Not at hall
  have hpriv : ∀ x : Fin n → Bool,
      ∃ q ∈ Q (List.ofFn x), isUnary q = true ∧ ∀ y : Fin n → Bool, y ≠ x → q ∉ Q (List.ofFn y) := by
    intro x
    have hx := hall x
    unfold IsCoveredWord at hx
    push Not at hx
    exact hx
  let f : (Fin n → Bool) → Fin (L + 1) := fun x =>
    let q := Classical.choose (hpriv x)
    have hq_mem : q ∈ Q (List.ofFn x) := (Classical.choose_spec (hpriv x)).1
    ⟨q.length, Nat.lt_succ_of_le (hlen x q hq_mem)⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    let qx := Classical.choose (hpriv x)
    let qy := Classical.choose (hpriv y)
    have hqx := Classical.choose_spec (hpriv x)
    have hqy := Classical.choose_spec (hpriv y)
    have hlen_eq : qx.length = qy.length := congrArg Fin.val hxy
    have hq_eq : qx = qy := by
      rw [(isUnary_eq_true qx).mp hqx.2.1, (isUnary_eq_true qy).mp hqy.2.1, hlen_eq]
    by_contra hne
    have hyx : y ≠ x := fun h => hne h.symm
    have hmem_y : qx ∈ Q (List.ofFn y) := by rw [hq_eq]; exact hqy.1
    exact hqx.2.2 y hyx hmem_y
  have hle := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
  omega

private abbrev DisjCode := WordProg × PolyBound

private noncomputable def enumDisj : Nat → DisjCode :=
  Classical.choose (exists_surjective_nat DisjCode)

private theorem enumDisj_surjective : Function.Surjective enumDisj :=
  Classical.choose_spec (exists_surjective_nat DisjCode)

private noncomputable def disjNextLen (e minN : Nat) : Nat :=
  Classical.choose (PolyBound.exists_eval_lt_two_pow ((enumDisj e).2.add (PolyBound.const 1)) minN)

private theorem disjNextLen_ge (e minN : Nat) : minN ≤ disjNextLen e minN :=
  (Classical.choose_spec
    (PolyBound.exists_eval_lt_two_pow ((enumDisj e).2.add (PolyBound.const 1)) minN)).1

private theorem disjNextLen_lt (e minN : Nat) :
    (enumDisj e).2.eval (disjNextLen e minN) + 1 < 2 ^ (disjNextLen e minN) := by
  have h1 : ((enumDisj e).2.add (PolyBound.const 1)).eval (disjNextLen e minN) <
      2 ^ (disjNextLen e minN) :=
    (Classical.choose_spec
      (PolyBound.exists_eval_lt_two_pow ((enumDisj e).2.add (PolyBound.const 1)) minN)).2
  have h2 := (enumDisj e).2.eval_add_ge (PolyBound.const 1) (disjNextLen e minN)
  simp only [PolyBound.eval_const] at h2
  omega

private noncomputable def disjLen (e : Nat) : Nat := diagSchedule disjNextLen e

private theorem disjLen_injective : Function.Injective disjLen :=
  diagSchedule_injective disjNextLen_ge

private theorem disjLen_card_lt (e : Nat) :
    (enumDisj e).2.eval (disjLen e) + 1 < 2 ^ (disjLen e) := by
  cases e with
  | zero => exact disjNextLen_lt 0 0
  | succ e => exact disjNextLen_lt (e + 1) (diagSchedule disjNextLen e + 1)

private def decodeDisjQ (pQ : WordProg) (BQ : PolyBound) (x : Word) : List Word :=
  decodeWordList ((evalWordProg pQ (BQ.eval x.length) x).getD [])

private theorem decodeDisjQ_mem_len_le (pQ : WordProg) (BQ : PolyBound) (x q : Word)
    (hq : q ∈ decodeDisjQ pQ BQ x) : q.length ≤ BQ.eval x.length := by
  have h1 := mem_decodeWordList_length_le hq
  cases hev : evalWordProg pQ (BQ.eval x.length) x with
  | none => simp [decodeDisjQ, hev, decodeWordList] at hq
  | some w =>
    simp only [hev, Option.getD_some] at h1
    exact le_trans h1 (evalWordProg_length_le hev)

private noncomputable def disjDiagWitness (e : Nat) :
    { x : Fin (disjLen e) → Bool //
      IsCoveredWord (disjLen e) (decodeDisjQ (enumDisj e).1 (enumDisj e).2) x } := by
  let c := enumDisj e
  have hex := exists_covered_word (n := disjLen e) (L := c.2.eval (disjLen e))
    (decodeDisjQ c.1 c.2)
    (fun x q hq => by simpa using decodeDisjQ_mem_len_le c.1 c.2 (List.ofFn x) q hq)
    (disjLen_card_lt e)
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

private noncomputable def disjDiagPick (n : Nat) : Option Word := by
  classical
  exact if h : ∃ e : Nat, disjLen e = n then
    some (List.ofFn (disjDiagWitness (Classical.choose h)).1)
  else
    none

/-- Explicit `1`-sparse diagonalizer defeating EVERY disjunctive reduction `≤_d^p` to EVERY
tally language. -/
noncomputable def disjDiagSparse : Lang := oneSparseAt disjDiagPick

/-- **Sharpness Theorem 3 (`bhl95_sparse_not_disj_to_tally`):**
`SPARSE ≰_d^p TALLY`: there exists a `1`-sparse language `S` such that no tally language `T`
satisfies `S ≤_d^p T`. Disjunctive reducibility cannot replace conjunctive reducibility. -/
theorem bhl95_sparse_not_disj_to_tally :
    ∃ S : Lang, IsSparse S ∧ ∀ T : Lang, IsTally T → ¬ PolyDisjRed S T := by
  refine ⟨disjDiagSparse, oneSparseAt_isSparse disjDiagPick, fun T hT hred => ?_⟩
  rcases hred with ⟨Q, hQ, hspec⟩
  rcases hQ.exists_eval with ⟨pQ, BQ, hpQ⟩
  rcases enumDisj_surjective (pQ, BQ) with ⟨e, he⟩
  have hpick : disjDiagPick (disjLen e) = some (List.ofFn (disjDiagWitness e).1) := by
    unfold disjDiagPick
    have hex : ∃ e' : Nat, disjLen e' = disjLen e := ⟨e, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hch : Classical.choose hex = e := disjLen_injective (Classical.choose_spec hex)
    rw [hch]
  let x := (disjDiagWitness e).1
  have hcov : IsCoveredWord (disjLen e) (decodeDisjQ pQ BQ) x := by
    have htmp : ∀ c : DisjCode, c = enumDisj e →
        IsCoveredWord (disjLen e) (decodeDisjQ c.1 c.2) x := by
      rintro _ rfl; exact (disjDiagWitness e).2
    exact htmp (pQ, BQ) he.symm
  have hQ_eq : ∀ w : Word, decodeDisjQ pQ BQ w = Q w := fun w => by
    simp [decodeDisjQ, hpQ w]
  have hSx : disjDiagSparse (List.ofFn x) = true := by
    simp [disjDiagSparse, oneSparseAt, hpick, x]
  rcases (hspec (List.ofFn x)).mp hSx with ⟨q, hqx, hTq⟩
  have hun : isUnary q = true := hT q hTq
  have hqx' : q ∈ decodeDisjQ pQ BQ (List.ofFn x) := by rwa [hQ_eq]
  rcases hcov q hqx' hun with ⟨y, hyx, hqy'⟩
  have hqy : q ∈ Q (List.ofFn y) := by rwa [← hQ_eq]
  have hSy : disjDiagSparse (List.ofFn y) = true := (hspec (List.ofFn y)).mpr ⟨q, hqy, hTq⟩
  simp only [disjDiagSparse, oneSparseAt, List.length_ofFn, hpick, decide_eq_true_eq] at hSy
  exact hyx (list_ofFn_injective (disjLen e) hSy)

/-! ## Section 4: Executable `decide` Witnesses -/

/-- Executable `decide` Witness 1: Exact CRT prime-modulus isolator on `S₃ = {1, 5} ⊆ {0..7}`
using the `2 · 3 + 1 = 7` primes `[2, 3, 5, 7, 11, 13, 17]` — every `x ∈ {0..7}` passes all 7
modular checks iff `x ∈ {1, 5}`. -/
theorem bhl95_witness_crt_isolator_3bit :
    (List.range 8).all (fun x =>
      let primes := [2, 3, 5, 7, 11, 13, 17]
      let S3 := [1, 5]
      (primes.all fun p => S3.any fun y => x % p == y % p) == S3.contains x) = true := by
  decide

/-- Executable `decide` Witness 2: Exact prime-divisor cardinality bound — every nonzero
difference `0 < d < 8` has at most `2 < 3` prime divisors among `[2, 3, 5, 7]`. -/
theorem bhl95_witness_prime_divisor_card_lt_3 :
    (List.range 8).all (fun d =>
      d == 0 || ([2, 3, 5, 7].filter (fun p => d % p == 0)).length < 3) = true := by
  decide

/-- Executable `decide` Witness 3: Exact `≤_m^p` pigeonhole collision bound at length `n = 3` —
at most `4` unary strings of length `≤ 3` exist (`1⁰, 1¹, 1², 1³`), strictly fewer than the
`2³ = 8` binary strings in `{0, 1}³`. -/
theorem bhl95_witness_many_one_pigeonhole_3bit :
    ((List.range 4).map (fun k => List.replicate k true)).length < 2 ^ 3 := by
  decide

/-- Executable `decide` Witness 4: Exact `≤_c^p` vs `≤_d^p` De Morgan duality on all `3`-bit
answer vectors (`∀ b ∈ ans, b = true` iff `¬ ∃ b ∈ ans, !b = true`). -/
theorem bhl95_witness_conj_disj_duality_3bit :
    ([false, true].all fun a =>
      [false, true].all fun b =>
        [false, true].all fun c =>
          let ans := [a, b, c]
          (ans.all id) == !(ans.any (!·))) = true := by
  decide

/-! ## Section 5: Master Buhrman–Hemaspaandra–Longpré (1995) Theorem -/

/-- **Master Theorem (`bhl95_master_theorem`):**
Unifies all flagship results of Buhrman–Hemaspaandra–Longpré (1995):
1. `SPARSE ≤_c^p TALLY` (`bhl95_sparse_conj_reduces_to_tally`) and `NP ∩ SPARSE ⇒ NP ∩ TALLY`
   preservation (`bhl95_tally_in_np_of_sparse_in_np`);
2. Exact reduction-closure equalities `R_c(SPARSE) = R_c(TALLY)`, `R_{tt}(SPARSE) = R_{tt}(TALLY)`,
   `R_T(SPARSE) = R_T(TALLY)`, and five-way `P/poly` equivalence;
3. Co-sparse duality (`Sᶜ ≤_d^p Tᶜ` and `Sᶜ ≤_{tt}^p T`) and `NP` `≤_c^p`-completeness preservation;
4. Unconditional optimality separations: `SPARSE ≰_{k-tt}^p TALLY` (for all `k`),
   `SPARSE ≰_m^p TALLY`, and `SPARSE ≰_d^p TALLY`;
5. All four executable `decide` witnesses. -/
theorem bhl95_master_theorem :
    (∀ S : Lang, IsSparse S → ∃ T : Lang, IsTally T ∧ PolyConjRed S T) ∧
    (∀ (S : Lang) (p : PolyBound), InNP S → IsTally (bhl95Tally S p) ∧ InNP (bhl95Tally S p)) ∧
    (∀ L : Lang,
      ((∃ S, IsSparse S ∧ PolyConjRed L S) ↔ (∃ T, IsTally T ∧ PolyConjRed L T)) ∧
      ((∃ S, IsSparse S ∧ PolyTTRed L S) ↔ (∃ T, IsTally T ∧ PolyTTRed L T)) ∧
      ((∃ S, IsSparse S ∧ PolyTuringRed L S) ↔ (∃ T, IsTally T ∧ PolyTuringRed L T)) ∧
      (InPWithAdvice L ↔ ∃ T, IsTally T ∧ PolyTTRed L T)) ∧
    (∀ S : Lang, IsSparse S →
      ∃ T : Lang, IsTally T ∧ PolyDisjRed (complLang S) (complLang T) ∧
        PolyTTRed (complLang S) T) ∧
    ((∃ S, InNP S ∧ IsSparse S ∧ ∀ L, InNP L → PolyConjRed L S) ↔
      (∃ T, InNP T ∧ IsTally T ∧ ∀ L, InNP L → PolyConjRed L T)) ∧
    (∃ S : Lang, IsSparse S ∧ ∀ (k : Nat) (T : Lang), IsTally T → ¬ PolyBoundedTTRed k S T) ∧
    (∃ S : Lang, IsSparse S ∧ ∀ T : Lang, IsTally T → ¬ PolyManyOneRed S T) ∧
    (∃ S : Lang, IsSparse S ∧ ∀ T : Lang, IsTally T → ¬ PolyDisjRed S T) ∧
    (((List.range 8).all fun x =>
        ([2, 3, 5, 7, 11, 13, 17].all fun p => ([1, 5].any fun y => x % p == y % p)) ==
          [1, 5].contains x) = true ∧
     ((List.range 8).all fun d =>
        d == 0 || ([2, 3, 5, 7].filter (fun p => d % p == 0)).length < 3) = true ∧
     ((List.range 4).map (fun k => List.replicate k true)).length < 2 ^ 3 ∧
     ([false, true].all fun a => [false, true].all fun b => [false, true].all fun c =>
        ([a, b, c].all id) == !([a, b, c].any (!·))) = true) :=
  ⟨fun _ hS => bhl95_sparse_conj_reduces_to_tally hS,
   fun _ _ hNP => bhl95_tally_in_np_of_sparse_in_np hNP,
   fun L => ⟨bhl95_conj_closure_sparse_iff_tally L,
     bhl95_tt_closure_sparse_iff_tally L,
     bhl95_turing_closure_sparse_iff_tally L,
     (bhl95_five_way_ppoly_equivalence L).1⟩,
   fun _ hS => bhl95_co_sparse_disj_to_tally hS,
   bhl95_np_conj_complete_sparse_iff_tally,
   bhl95_sparse_not_k_tt_to_tally,
   bhl95_sparse_not_many_one_to_tally,
   bhl95_sparse_not_disj_to_tally,
   ⟨bhl95_witness_crt_isolator_3bit, bhl95_witness_prime_divisor_card_lt_3,
    bhl95_witness_many_one_pigeonhole_3bit, bhl95_witness_conj_disj_duality_3bit⟩⟩

end PNP.BHL95
