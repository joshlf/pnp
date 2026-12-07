/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BHT91NondetExpAnd1TTCollapseCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Fin

/-!
# Buhrman, Homer, and Torenvliet (1991): Strict Disjunctive Completeness Hierarchy on `NEXP` & `NE`

This module formalizes the unconditional infinite strict hierarchy of bounded disjunctive
completeness degrees on nondeterministic exponential time from Harry Buhrman, Steven Homer,
and Leen Torenvliet, *"Completeness for nondeterministic complexity classes"*, *Mathematical
Systems Theory* **24**(3):179–200 (1991), `doi:10.1007/bf02090397`.

## Main Components

1. **Equal-length `(k + 1)`-way tagged copies and pigeonhole survival (Section 1).**
   Constructs `tagCopy k j z` (`0 ≤ j ≤ k`), all of identical length `k + 1 + z.length`, proves
   injectivity (`tagCopy_inj`), decodability (`untagCopy`), pigeonhole survival against any
   list of at most `k` excluded words (`exists_tagCopy_not_mem`), and the polynomial-time query
   generator `tagCopiesListFn k`.
2. **Tower-of-twos stages and fixed-length binary word iteration (Section 2).**
   Defines the rapidly separating stage tower `towerBase k i`, the deterministic polynomial-time
   stage locator `findStage k` / `findStageFn k`, and the bijective `nextWord` iterator
   `iterNextWord` over `{0, 1}^n`.
3. **Short-query key compression and pigeonhole collision existence (Section 3).**
   Defines `peelK k`, the short-query signature `shortKey k m`, proves the cardinality bound
   `|(shortKeySpace k m)| ≤ 2 ^ (k * m) < 2 ^ ((k + 1) * m)`, and proves unconditionally that
   every stage `i` admits distinct length-`(k + 1) * towerBase k i` words with identical
   `< towerBase k i` query projections (`exists_stage_collision`).
4. **Deterministic collision finder, witness language `L_{k+1} ∈ InNE`, and `A_{k+1} ∈ InNE`
   (Section 4).**
   Constructs explicit oracle-free `WordProg` evaluators for `shortKey`, `peelK` membership,
   and first-collision search, proving `witnessLang k ∈ InNE` and `completeSet k ∈ InNE`.
5. **Flagship Theorem 2 — Unconditional infinite strict disjunctive completeness hierarchy
   (Section 5).**
   Proves for every `k ≥ 1` that `completeSet k` is `≤_{(k+1)-d}^p`-complete yet NOT
   `≤_{k-d}^p`-complete for both `InNE` (`bht91_ne_kp1_disj_not_k_disj`) and `InNEXP`
   (`bht91_nexp_kp1_disj_not_k_disj`), together with the `k = 1` flagship corollary
   `bht91_nexp_manyOne_strict_lt_2disj` (and its `InNE` analog) separating `≤_{2-d}^p` from
   `≤_{1-tt}^p = ≤_m^p`.

## Scope Notes

- All complexity classes and reducibilities are defined over the concrete `WordProg` model from
  `PNP.BHT91NondetExpModelCore` and `PNP.BHT91NondetExpAnd1TTCollapseCore`.
- No custom axioms are used; all proofs rest strictly on Lean's standard logical foundation.
-/

set_option autoImplicit false

namespace PNP.BHT91

/-! ## Section 1: Equal-Length `(k + 1)`-Way Tagged Copies and Pigeonhole Survival -/

/-- Prefix of exact length `k + 1` consisting of `j` copies of `true` followed by `k + 1 - j`
copies of `false`. -/
def tagPrefix (k j : Nat) : Word :=
  List.replicate j true ++ List.replicate (k + 1 - j) false

/-- Exact length of `tagPrefix k j` whenever `j ≤ k`. -/
@[simp] theorem tagPrefix_length {k j : Nat} (hj : j ≤ k) :
    (tagPrefix k j).length = k + 1 := by
  simp only [tagPrefix, List.length_append, List.length_replicate]; omega

/-- Equal-length `(k + 1)`-way tagged copy `tagCopy k j z` (`0 ≤ j ≤ k`). -/
def tagCopy (k j : Nat) (z : Word) : Word :=
  tagPrefix k j ++ z

/-- Exact length of `tagCopy k j z` whenever `j ≤ k`: independent of `j`! -/
@[simp] theorem tagCopy_length {k j : Nat} (hj : j ≤ k) (z : Word) :
    (tagCopy k j z).length = k + 1 + z.length := by
  simp only [tagCopy, List.length_append, tagPrefix_length hj]

/-- Counting leading `true` bits of `tagPrefix k j ++ z` recovers `j` when `j ≤ k`. -/
theorem takeWhile_id_tagCopy {k j : Nat} (hj : j ≤ k) (z : Word) :
    ((tagCopy k j z).takeWhile id).length = j := by
  have hgen : ∀ (m : Nat) (tail : Word),
      ((List.replicate m true ++ false :: tail).takeWhile id).length = m := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ihm =>
        intro tail
        simp only [List.replicate_succ, List.cons_append, List.takeWhile_cons, id_eq, ↓reduceIte,
          List.length_cons, ihm]
  unfold tagCopy tagPrefix
  have hpos : k + 1 - j = (k - j) + 1 := by omega
  rw [hpos, List.replicate_succ, List.append_assoc]
  exact hgen j (List.replicate (k - j) false ++ z)

/-- Injectivity of `tagCopy k` on `{0, …, k} × Word`. -/
theorem tagCopy_inj {k j₁ j₂ : Nat} {z₁ z₂ : Word} (h₁ : j₁ ≤ k) (h₂ : j₂ ≤ k)
    (heq : tagCopy k j₁ z₁ = tagCopy k j₂ z₂) : j₁ = j₂ ∧ z₁ = z₂ := by
  have hj : j₁ = j₂ := by
    have t1 := takeWhile_id_tagCopy h₁ z₁
    have t2 := takeWhile_id_tagCopy h₂ z₂
    rw [heq] at t1; omega
  subst hj
  exact ⟨rfl, List.append_cancel_left heq⟩

/-- Total decoder for `tagCopy k`: returns `some (j, z)` iff `u = tagCopy k j z` with `j ≤ k`. -/
def untagCopy (k : Nat) (u : Word) : Option (Nat × Word) :=
  let j := ((u.take (k + 1)).takeWhile id).length
  if k + 1 ≤ u.length ∧ j ≤ k ∧ u.take (k + 1) = tagPrefix k j then
    some (j, u.drop (k + 1))
  else none

/-- Soundness of `untagCopy k`: decoding `some (j, z)` guarantees `j ≤ k` and `u = tagCopy k j z`. -/
theorem untagCopy_sound {k j : Nat} {u z : Word} (h : untagCopy k u = some (j, z)) :
    j ≤ k ∧ u = tagCopy k j z := by
  unfold untagCopy at h
  dsimp only at h
  split_ifs at h with hc
  injection h with hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  refine ⟨hc.2.1, ?_⟩
  unfold tagCopy
  rw [← hc.2.2, List.take_append_drop]

/-- Round-trip law: `untagCopy k (tagCopy k j z) = some (j, z)` whenever `j ≤ k`. -/
@[simp] theorem untagCopy_tagCopy {k j : Nat} (hj : j ≤ k) (z : Word) :
    untagCopy k (tagCopy k j z) = some (j, z) := by
  have htake : (tagCopy k j z).take (k + 1) = tagPrefix k j := by
    unfold tagCopy
    rw [List.take_left' (tagPrefix_length hj)]
  have hdrop : (tagCopy k j z).drop (k + 1) = z := by
    unfold tagCopy
    rw [List.drop_left' (tagPrefix_length hj)]
  have htw : ((tagPrefix k j).takeWhile id).length = j := by
    simpa [tagCopy] using takeWhile_id_tagCopy hj []
  unfold untagCopy
  simp only [htake, htw, hdrop, tagCopy_length hj, Nat.le_add_right, hj, and_self, ↓reduceIte]

/-- Pigeonhole copy survival: against any list `F` of at most `k` words, at least one of the
`k + 1` equal-length tagged copies `tagCopy k j z` (`0 ≤ j ≤ k`) is absent from `F`. -/
theorem exists_tagCopy_not_mem (k : Nat) (z : Word) (F : List Word) (hF : F.length ≤ k) :
    ∃ j : Nat, j ≤ k ∧ tagCopy k j z ∉ F := by
  let S : Finset (Fin (k + 1)) := Finset.univ
  let img : Finset Word := S.image (fun j => tagCopy k j.1 z)
  have hinj : Set.InjOn (fun j : Fin (k + 1) => tagCopy k j.1 z) (S : Set (Fin (k + 1))) := by
    intro a _ b _ heq
    exact Fin.ext (tagCopy_inj (Nat.lt_succ_iff.mp a.2) (Nat.lt_succ_iff.mp b.2) heq).1
  have hcard_img : img.card = k + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_fin]
  have hcard_F : F.toFinset.card ≤ k := le_trans (List.toFinset_card_le F) hF
  by_contra hall
  push Not at hall
  have hsub : img ⊆ F.toFinset := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
    exact List.mem_toFinset.mpr (hall j.1 (Nat.lt_succ_iff.mp j.2))
  have := Finset.card_le_card hsub
  omega

/-- Recursive `PolyFn` generating the encoded list of tagged copies `tagCopy k (r - 1) z, ...,
tagCopy k 0 z`. -/
def tagCopiesListFnAux (k : Nat) : Nat → PolyFn
  | 0 => PolyFn.const []
  | r + 1 =>
      PolyFn.pair (PolyFn.append (PolyFn.const (tagPrefix k r)) PolyFn.id)
        (tagCopiesListFnAux k r)

/-- Fuel independence of `decodeWordListAux` once `ws.length ≤ fuel`. -/
theorem decodeWordListAux_eq_of_ge {ws : Word} {fuel : Nat} (h : ws.length ≤ fuel) :
    decodeWordListAux fuel ws = decodeWordList ws := by
  have hrec : ∀ {f₁ f₂ : Nat} {s : Word}, s.length ≤ f₁ → s.length ≤ f₂ →
      decodeWordListAux f₁ s = decodeWordListAux f₂ s := by
    intro f₁; induction f₁ with
    | zero =>
        intro f₂ s h1 _
        have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hs; cases f₂ <;> simp [decodeWordListAux, unpairWord, parseUnary]
    | succ a iha =>
        intro f₂ s h1 h2
        cases f₂ with
        | zero =>
            have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hs; simp [decodeWordListAux, unpairWord, parseUnary]
        | succ b =>
            simp only [decodeWordListAux]
            cases hus : unpairWord s with
            | none => rfl
            | some q =>
                have hltq := sndWord_length_lt_of_unpair hus
                exact congrArg (q.1 :: ·) (iha (by omega) (by omega))
  exact hrec h le_rfl

/-- Cons law for `decodeWordList` on `pairWord`. -/
@[simp] theorem decodeWordList_pairWord (w rest : Word) :
    decodeWordList (pairWord w rest) = w :: decodeWordList rest := by
  have hpos : 1 ≤ (pairWord w rest).length := by simp only [pairWord_length]; omega
  obtain ⟨m, hm⟩ : ∃ m, (pairWord w rest).length = m + 1 := ⟨(pairWord w rest).length - 1, by omega⟩
  unfold decodeWordList; rw [hm]
  simp only [decodeWordListAux, unpairWord_pairWord]
  congr 1
  exact decodeWordListAux_eq_of_ge (by simp only [pairWord_length] at hm; omega)

/-- Exact decoded word list of `tagCopiesListFnAux k r`. -/
theorem decodeWordList_tagCopiesListFnAux (k r : Nat) (z : Word) :
    decodeWordList ((tagCopiesListFnAux k r).fn z) =
      (List.range r).reverse.map (fun j => tagCopy k j z) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      have hfn : (tagCopiesListFnAux k (r + 1)).fn z =
          pairWord (tagCopy k r z) ((tagCopiesListFnAux k r).fn z) := rfl
      rw [hfn, decodeWordList_pairWord, ih, List.range_succ, List.reverse_append,
        List.reverse_singleton, List.singleton_append, List.map_cons]

/-- Polynomial-time `(k + 1)`-query list generator `z ↦ encodeWordList [tagCopy k k z, …,
tagCopy k 0 z]`. -/
def tagCopiesListFn (k : Nat) : PolyFn :=
  tagCopiesListFnAux k (k + 1)

/-- `tagCopiesListFn k` emits exactly `k + 1` queries on every input `z`. -/
theorem decodeWordList_tagCopiesListFn_length (k : Nat) (z : Word) :
    (decodeWordList ((tagCopiesListFn k).fn z)).length = k + 1 := by
  simp [tagCopiesListFn, decodeWordList_tagCopiesListFnAux]

/-- Membership characterization for `decodeWordList ((tagCopiesListFn k).fn z)`. -/
theorem mem_decodeWordList_tagCopiesListFn (k : Nat) (z w : Word) :
    w ∈ decodeWordList ((tagCopiesListFn k).fn z) ↔ ∃ j ≤ k, w = tagCopy k j z := by
  simp only [tagCopiesListFn, decodeWordList_tagCopiesListFnAux, List.mem_map,
    List.mem_reverse, List.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

/-! ## Section 2: Tower-of-Twos Stages and Fixed-Length Word Iteration -/

/-- Super-exponentially separated stage tower `towerBase k i`: starts at `max 4 (k + 4)` and
iterates `m ↦ 2 ^ m`. -/
def towerBase (k : Nat) : Nat → Nat
  | 0 => max 4 (k + 4)
  | i + 1 => 2 ^ towerBase k i

/-- Base lower bound `max 4 (k + 4) ≤ towerBase k i`. -/
theorem towerBase_ge_base (k i : Nat) : max 4 (k + 4) ≤ towerBase k i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact le_trans ih (le_two_pow (towerBase k i))

/-- Strict monotonicity of `towerBase k`: `towerBase k i < towerBase k (i + 1)`. -/
theorem towerBase_lt_succ (k i : Nat) : towerBase k i < towerBase k (i + 1) := by
  have hge : 4 ≤ towerBase k i := le_trans (le_max_left 4 _) (towerBase_ge_base k i)
  have hsq := sq_le_two_pow hge
  change towerBase k i < 2 ^ towerBase k i
  nlinarith

/-- Strict monotonicity of `towerBase k` in `i`. -/
theorem towerBase_strictMono (k : Nat) : StrictMono (towerBase k) :=
  strictMono_nat_of_lt_succ (towerBase_lt_succ k)

/-- Linear domination: `i < towerBase k i` for all `i`. -/
theorem lt_towerBase (k i : Nat) : i < towerBase k i := by
  induction i with
  | zero => have := towerBase_ge_base k 0; omega
  | succ i ih => have := towerBase_lt_succ k i; omega

/-- Every stage input length `(k + 1) * towerBase k i` lies strictly inside the stage window
`[towerBase k i, towerBase k (i + 1))`. -/
theorem mul_towerBase_lt_succ (k i : Nat) :
    (k + 1) * towerBase k i < towerBase k (i + 1) := by
  have hge := towerBase_ge_base k i
  have h4 : 4 ≤ towerBase k i := le_trans (le_max_left 4 _) hge
  have hk : k + 4 ≤ towerBase k i := le_trans (le_max_right 4 _) hge
  have hsq := sq_le_two_pow h4
  change (k + 1) * towerBase k i < 2 ^ towerBase k i
  nlinarith

/-- Uniqueness of the active tower window containing a given length `N`. -/
theorem towerBase_stage_unique {k i₁ i₂ N : Nat}
    (h1a : towerBase k i₁ ≤ N) (h1b : N < towerBase k (i₁ + 1))
    (h2a : towerBase k i₂ ≤ N) (h2b : N < towerBase k (i₂ + 1)) : i₁ = i₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := (towerBase_strictMono k).monotone (show i₁ + 1 ≤ i₂ by omega); omega
  · have := (towerBase_strictMono k).monotone (show i₂ + 1 ≤ i₁ by omega); omega

/-- One step of the iterative stage locator for `towerBase k`. -/
def findStageStep (N : Nat) (im : Nat × Nat) : Nat × Nat :=
  if 2 ^ im.2 ≤ N then (im.1 + 1, 2 ^ im.2) else im

/-- `t`-step iteration of `findStageStep` starting from `(0, towerBase k 0)`. -/
def findStageLoop (k N : Nat) : Nat → Nat × Nat
  | 0 => (0, towerBase k 0)
  | t + 1 => findStageStep N (findStageLoop k N t)

/-- Computable stage locator: returns `some (i, towerBase k i)` for the unique stage `i` with
`towerBase k i ≤ N < towerBase k (i + 1)`, or `none` if `N < towerBase k 0`. -/
def findStage (k N : Nat) : Option (Nat × Nat) :=
  if towerBase k 0 ≤ N then some (findStageLoop k N N) else none

private theorem findStageLoop_inv (k N : Nat) (hN : towerBase k 0 ≤ N) :
    ∀ t : Nat,
      (findStageLoop k N t).2 = towerBase k (findStageLoop k N t).1 ∧
      towerBase k (findStageLoop k N t).1 ≤ N ∧
      (t ≤ (findStageLoop k N t).1 ∨ N < towerBase k ((findStageLoop k N t).1 + 1)) := by
  intro t; induction t with
  | zero => exact ⟨rfl, hN, Or.inl le_rfl⟩
  | succ t ih =>
      rcases ih with ⟨hm, hle, hdisj⟩
      simp only [findStageLoop, findStageStep]
      rw [hm]
      by_cases hnext : 2 ^ towerBase k (findStageLoop k N t).1 ≤ N
      · simp only [hnext, ↓reduceIte]
        refine ⟨rfl, hnext, ?_⟩
        rcases hdisj with htl | hlt
        · exact Or.inl (by omega)
        · exact False.elim (by change N < 2 ^ towerBase k (findStageLoop k N t).1 at hlt; omega)
      · simp only [hnext, ↓reduceIte]
        exact ⟨hm, hle, Or.inr (by change N < 2 ^ towerBase k (findStageLoop k N t).1; omega)⟩

/-- Soundness of `findStage k`: when `towerBase k 0 ≤ N`, `findStage k N = some (i, m)` implies
`m = towerBase k i` and `towerBase k i ≤ N < towerBase k (i + 1)`. -/
theorem findStage_sound {k N i m : Nat} (h : findStage k N = some (i, m)) :
    m = towerBase k i ∧ towerBase k i ≤ N ∧ N < towerBase k (i + 1) := by
  unfold findStage at h
  split_ifs at h with hN
  injection h with hp
  obtain ⟨hm, hle, hdisj⟩ := findStageLoop_inv k N hN N
  rw [hp] at hm hle hdisj; dsimp only at hm hle hdisj
  refine ⟨hm, hle, ?_⟩
  rcases hdisj with hNi | hlt
  · have := lt_towerBase k i; omega
  · exact hlt

/-- Exact characterization: `towerBase k i ≤ N < towerBase k (i + 1)` implies
`findStage k N = some (i, towerBase k i)`. -/
theorem findStage_of_bounds {k i N : Nat} (h1 : towerBase k i ≤ N) (h2 : N < towerBase k (i + 1)) :
    findStage k N = some (i, towerBase k i) := by
  have h0 : towerBase k 0 ≤ N := le_trans (towerBase_ge_base k i) h1
  have hsome : findStage k N = some (findStageLoop k N N) := by simp [findStage, h0]
  obtain ⟨hm, ha, hb⟩ := findStage_sound hsome
  have hi : (findStageLoop k N N).1 = i := towerBase_stage_unique ha hb h1 h2
  rw [hsome]; congr 1; exact Prod.ext hi (by rw [hm, hi])

/-- `findStage k N = none` iff `N < towerBase k 0`. -/
theorem findStage_eq_none_iff (k N : Nat) :
    findStage k N = none ↔ N < towerBase k 0 := by
  unfold findStage
  split_ifs with h
  · simp; omega
  · simp; omega

/-- Exact equality `pow2Word q = natToBits (2 ^ q)`. -/
theorem pow2Word_eq_natToBits (q : Nat) : pow2Word q = natToBits (2 ^ q) := by
  induction q with
  | zero =>
      rw [Nat.pow_zero, show (1 : Nat) = 0 + 1 from rfl, natToBits]
      rw [show (0 + 1) / 2 = 0 from rfl, natToBits]; rfl
  | succ q ih =>
      obtain ⟨m, hm⟩ : ∃ m, 2 ^ (q + 1) = m + 1 :=
        ⟨2 ^ (q + 1) - 1, by have := Nat.two_pow_pos (q + 1); omega⟩
      rw [hm, natToBits, ← hm]
      have hmod : 2 ^ (q + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
      have hdiv : 2 ^ (q + 1) / 2 = 2 ^ q := by rw [Nat.pow_succ]; omega
      simp only [hmod, hdiv, pow2Word, List.replicate_succ, List.cons_append]
      exact congrArg (false :: ·) ih

/-- Verified polynomial-time `WordProg` computing `pairWord (natToBits i) (natToBits m)` for
`(i, m) = findStageLoop k u.length u.length`. -/
def findStageFn (k : Nat) : PolyFn where
  prog :=
    .loopNat (.lenE (.var 0))
      (.pairE (.const []) (.const (natToBits (towerBase k 0))))
      (.letE (.pow2E (.repTrueE (.sndE (.var 0))))
        (.ite (.leE (.var 0) (.lenE (.var 3)))
          (.pairE (.addE (.fstE (.var 1)) (.const [true])) (.var 0))
          (.var 1)))
  oracleFree := by simp [WordProg.OracleFree]
  closed := by simp [WordProg.ClosedAt]
  bound := PolyBound.mk (60 + 20 * towerBase k 0) 2
  fn := fun u =>
    let p := findStageLoop k u.length u.length
    pairWord (natToBits p.1) (natToBits p.2)
  sound := fun u => by
    let N := u.length
    let st : Nat → Word := fun t =>
      pairWord (natToBits (findStageLoop k N t).1) (natToBits (findStageLoop k N t).2)
    have hlen : EvalAt emptyOracle (.lenE (.var 0)) [u] (natToBits N) (N + 3) := by
      simpa [evalUnaryOp, N] using
        (evalAt_unary (op := .lenNat) (evalAt_var emptyOracle 0 [u])).mono
          (by simp [unaryOpCost]; omega)
    have hinit : EvalAt emptyOracle (.pairE (.const []) (.const (natToBits (towerBase k 0)))) [u]
        (st 0) (2 * (natToBits (towerBase k 0)).length + 5) := by
      have h := evalAt_binary (op := .pairW) (evalAt_const emptyOracle [] [u])
        (evalAt_const emptyOracle (natToBits (towerBase k 0)) [u])
      simp only [evalBinOp, binOpCost, List.length_nil] at h
      simpa [st, findStageLoop, natToBits] using
        h.mono (c' := 2 * (natToBits (towerBase k 0)).length + 5) (by omega)
    have hinv_m : ∀ t, (findStageLoop k N t).2 ≤ max N (towerBase k 0) ∧
        (findStageLoop k N t).1 ≤ t := by
      intro t; induction t with
      | zero => simp [findStageLoop]
      | succ t ih =>
          simp only [findStageLoop, findStageStep]
          split_ifs with hc
          · exact ⟨le_trans hc (le_max_left _ _), by omega⟩
          · exact ⟨ih.1, by omega⟩
    have hstep : ∀ t < N,
        EvalAt emptyOracle
          (.letE (.pow2E (.repTrueE (.sndE (.var 0))))
            (.ite (.leE (.var 0) (.lenE (.var 3)))
              (.pairE (.addE (.fstE (.var 1)) (.const [true])) (.var 0))
              (.var 1)))
          [st t, natToBits t, u] (st (t + 1)) (12 * (N + towerBase k 0) + 40) := fun t ht => by
      let env := [st t, natToBits t, u]
      let p := findStageLoop k N t
      have hm_le : p.2 ≤ N + towerBase k 0 := le_trans (hinv_m t).1 (by omega)
      have hi_le : p.1 ≤ N := le_trans (hinv_m t).2 (le_of_lt ht)
      have hs0 : EvalAt emptyOracle (.sndE (.var 0)) env (natToBits p.2) 3 := by
        simpa [evalUnaryOp, unaryOpCost, env, st, p] using
          evalAt_unary (op := .sndW) (evalAt_var emptyOracle 0 env)
      have hrep : EvalAt emptyOracle (.repTrueE (.sndE (.var 0))) env (List.replicate p.2 true)
          (p.2 + 5) := by
        simpa [evalUnaryOp, bitsToNat_natToBits] using
          (evalAt_unary (op := .repTrue) hs0).mono (by simp [unaryOpCost]; omega)
      have hpow : EvalAt emptyOracle (.pow2E (.repTrueE (.sndE (.var 0)))) env (pow2Word p.2)
          (2 * p.2 + 8) := by
        simpa [evalUnaryOp, List.length_replicate] using
          (evalAt_unary (op := .pow2Bits) hrep).mono (by simp [unaryOpCost, List.length_replicate]; omega)
      let env' := [pow2Word p.2, st t, natToBits t, u]
      have hv0 : EvalAt emptyOracle (.var 0) env' (pow2Word p.2) 1 := evalAt_var emptyOracle 0 env'
      have hlenU : EvalAt emptyOracle (.lenE (.var 3)) env' (natToBits N) (N + 3) := by
        have h3 : EvalAt emptyOracle (.var 3) env' u 1 := evalAt_var emptyOracle 3 env'
        simpa [evalUnaryOp, N] using (evalAt_unary (op := .lenNat) h3).mono (by simp [unaryOpCost]; omega)
      have hcond := evalAt_binary (op := .leNat) hv0 hlenU
      simp only [evalBinOp, binOpCost, bitsToNat_pow2Word, bitsToNat_natToBits, pow2Word_length] at hcond
      have hnlN := natToBits_length_le N
      have hcond' : EvalAt emptyOracle (.leE (.var 0) (.lenE (.var 3))) env'
          [decide (2 ^ p.2 ≤ N)] (p.2 + 2 * N + 8) := hcond.mono (by omega)
      have hbody : EvalAt emptyOracle
          (.ite (.leE (.var 0) (.lenE (.var 3)))
            (.pairE (.addE (.fstE (.var 1)) (.const [true])) (.var 0))
            (.var 1))
          env' (st (t + 1)) (8 * (N + towerBase k 0) + 28) := by
        by_cases hle : 2 ^ p.2 ≤ N
        · have hf1 : EvalAt emptyOracle (.fstE (.var 1)) env' (natToBits p.1) 3 := by
            simpa [evalUnaryOp, unaryOpCost, env', st, p] using
              evalAt_unary (op := .fstW) (evalAt_var emptyOracle 1 env')
          have hadd := evalAt_binary (op := .addNat) hf1 (evalAt_const emptyOracle [true] env')
          simp only [evalBinOp, binOpCost, bitsToNat_natToBits, bitsToNat, List.length_singleton] at hadd
          have hpair := evalAt_binary (op := .pairW) hadd hv0
          simp only [evalBinOp, binOpCost, pow2Word_length] at hpair
          have hnl1 := natToBits_length_le p.1
          have hnl2 := natToBits_length_le (p.1 + 1)
          have hst_eq : st (t + 1) = pairWord (natToBits (p.1 + 1)) (pow2Word p.2) := by
            simp [st, findStageLoop, findStageStep, p, hle, pow2Word_eq_natToBits]
          rw [hst_eq]
          have hite := evalAt_ite (fE := .var 1) hcond' (by simpa [hle] using hpair)
          exact hite.mono (by omega)
        · have hv1 : EvalAt emptyOracle (.var 1) env' (st t) 1 := evalAt_var emptyOracle 1 env'
          have hst_eq : st (t + 1) = st t := by simp [st, findStageLoop, findStageStep, p, hle]
          rw [hst_eq]
          have hite := evalAt_ite (t := .pairE (.addE (.fstE (.var 1)) (.const [true])) (.var 0))
            hcond' (by simpa [hle] using hv1)
          exact hite.mono (by omega)
      exact (evalAt_letE hpow hbody).mono (by omega)
    have hloop := evalAt_loopNat st hlen hinit (by simpa [bitsToNat_natToBits] using hstep)
    simp only [bitsToNat_natToBits] at hloop
    apply hloop.mono
    have hntb := natToBits_length_le (towerBase k 0)
    simp only [PolyBound.eval, N]
    have hsq : (u.length + 1) ^ 2 = u.length * u.length + 2 * u.length + 1 := by ring
    nlinarith

/-- Zero word of exact length `n`: `List.replicate n false`. -/
def zeroW (n : Nat) : Word := List.replicate n false

/-- `bitsToNat (zeroW n) = 0`. -/
@[simp] theorem bitsToNat_zeroW (n : Nat) : bitsToNat (zeroW n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [zeroW, List.replicate_succ, bitsToNat, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact Nat.mul_eq_zero.mpr (Or.inr ih)

/-- `(zeroW n).length = n`. -/
@[simp] theorem zeroW_length (n : Nat) : (zeroW n).length = n := List.length_replicate

/-- `t`-fold iteration of `nextWord`. -/
def iterNextWord : Nat → Word → Word
  | 0, w => w
  | t + 1, w => nextWord (iterNextWord t w)

/-- `iterNextWord` preserves exact word length. -/
@[simp] theorem iterNextWord_length (t : Nat) (w : Word) :
    (iterNextWord t w).length = w.length := by
  induction t with | zero => rfl | succ t ih => simp [iterNextWord, ih]

/-- `nextWord` increments `bitsToNat` by `1` whenever no overflow occurs (`bitsToNat w + 1 < 2 ^ |w|`). -/
theorem bitsToNat_nextWord {w : Word} (h : bitsToNat w + 1 < 2 ^ w.length) :
    bitsToNat (nextWord w) = bitsToNat w + 1 := by
  induction w with
  | nil => simp [bitsToNat] at h
  | cons b bs ih =>
      cases b with
      | false => simp [nextWord, bitsToNat]; omega
      | true =>
          simp only [List.length_cons, Nat.pow_succ, bitsToNat, ↓reduceIte] at h ⊢
          have hlt : bitsToNat bs + 1 < 2 ^ bs.length := by omega
          simp [nextWord, bitsToNat, ih hlt]; omega

/-- For every `t < 2 ^ n`, `iterNextWord t (zeroW n)` has exact binary value `t`. -/
theorem bitsToNat_iterNextWord {n t : Nat} (ht : t < 2 ^ n) :
    bitsToNat (iterNextWord t (zeroW n)) = t := by
  induction t with
  | zero => simp [iterNextWord]
  | succ t ih =>
      have hprev := ih (by omega)
      simp only [iterNextWord]
      rw [bitsToNat_nextWord (by rw [iterNextWord_length, zeroW_length, hprev]; omega), hprev]

/-- Injectivity of `t ↦ iterNextWord t (zeroW n)` on `{0, …, 2 ^ n - 1}`. -/
theorem iterNextWord_inj {n a b : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (heq : iterNextWord a (zeroW n) = iterNextWord b (zeroW n)) : a = b := by
  have h1 := bitsToNat_iterNextWord ha
  have h2 := bitsToNat_iterNextWord hb
  rw [heq] at h1; omega

/-! ## Section 3: Stage Queries, Short-Query Signatures, and Pigeonhole Collisions -/

/-- Bounded-depth decoding of at most `k` words from a nested-pair encoded word list. -/
def peelK : Nat → Word → List Word
  | 0, _ => []
  | r + 1, ws =>
      match unpairWord ws with
      | some (w, rest) => w :: peelK r rest
      | none => []

/-- `peelK k ws` contains at most `k` words. -/
theorem peelK_length_le (k : Nat) (ws : Word) : (peelK k ws).length ≤ k := by
  induction k generalizing ws with
  | zero => simp [peelK]
  | succ r ih =>
      simp only [peelK]
      cases unpairWord ws with
      | none => simp
      | some p => simp only [List.length_cons]; have := ih p.2; omega

/-- Every word in `peelK k ws` has length at most `ws.length`. -/
theorem mem_peelK_length_le {k : Nat} {ws w : Word} (h : w ∈ peelK k ws) :
    w.length ≤ ws.length := by
  induction k generalizing ws with
  | zero => simp [peelK] at h
  | succ r ih =>
      simp only [peelK] at h
      cases hu : unpairWord ws with
      | none => simp [hu] at h
      | some p =>
          rw [hu] at h
          rcases List.mem_cons.mp h with rfl | hmem
          · have hs := unpairWord_sound hu; rw [hs, pairWord_length]; omega
          · have hlt := sndWord_length_lt_of_unpair hu
            exact le_trans (ih hmem) (le_of_lt hlt)

/-- Exact agreement `peelK k ws = (decodeWordList ws).take k`. -/
theorem peelK_eq_take_decodeWordList (k : Nat) (ws : Word) :
    peelK k ws = (decodeWordList ws).take k := by
  have hgen : ∀ (r fuel : Nat) (s : Word), s.length ≤ fuel →
      peelK r s = (decodeWordListAux fuel s).take r := by
    intro r; induction r with
    | zero => intro _ _ _; simp [peelK]
    | succ r ih =>
        intro fuel s hlen
        cases hu : unpairWord s with
        | none =>
            cases fuel with
            | zero => simp [peelK, decodeWordListAux, hu]
            | succ f => simp [peelK, decodeWordListAux, hu]
        | some p =>
            rcases p with ⟨w, rest⟩
            have hlt := sndWord_length_lt_of_unpair hu
            have hpos : 1 ≤ fuel := by omega
            obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
            simp only [peelK, decodeWordListAux, hu, List.take_succ_cons]
            congr 1; exact ih f rest (by omega)
  exact hgen k ws.length ws le_rfl

/-- If `(decodeWordList ws).length ≤ k`, then `peelK k ws = decodeWordList ws`. -/
theorem peelK_eq_decodeWordList {k : Nat} {ws : Word} (h : (decodeWordList ws).length ≤ k) :
    peelK k ws = decodeWordList ws := by
  rw [peelK_eq_take_decodeWordList, List.take_of_length_le h]

/-- Fixed-length `k`-slot signature recording every query of length `< m` in `peelK k ws`. -/
def shortKey : Nat → Nat → Word → Word
  | 0, _, _ => []
  | r + 1, m, ws =>
      match unpairWord ws with
      | some (w, rest) =>
          let slot := if w.length < m then true :: w else []
          pairWord slot (shortKey r m rest)
      | none => pairWord [] (shortKey r m [])

/-- Soundness of `shortKey`: equal signatures imply identical `< m`-length query sets in
`peelK k`. -/
theorem shortKey_eq_imp_short_mem_iff {k m : Nat} {ws₁ ws₂ : Word}
    (h : shortKey k m ws₁ = shortKey k m ws₂) :
    ∀ w : Word, w.length < m → (w ∈ peelK k ws₁ ↔ w ∈ peelK k ws₂) := by
  induction k generalizing ws₁ ws₂ with
  | zero => intro _ _; simp [peelK]
  | succ r ih =>
      intro w hwm
      cases hu1 : unpairWord ws₁ with
      | none =>
          cases hu2 : unpairWord ws₂ with
          | none => simp [peelK, hu1, hu2]
          | some p₂ =>
              rcases p₂ with ⟨w₂, rest₂⟩
              simp only [shortKey, hu1, hu2] at h
              obtain ⟨hsl, hrest⟩ := pairWord_inj h
              have hge2 : ¬ w₂.length < m := by
                intro hlt; simp [hlt] at hsl
              have hmem_rest : w ∈ peelK r [] ↔ w ∈ peelK r rest₂ := ih hrest w hwm
              have hnil : w ∉ peelK r [] := by
                cases r with
                | zero => simp [peelK]
                | succ r' => simp [peelK, unpairWord, parseUnary]
              simp only [peelK, hu1, hu2, List.not_mem_nil, List.mem_cons, false_iff]
              rintro (rfl | hr2)
              · exact hge2 hwm
              · exact hnil (hmem_rest.mpr hr2)
      | some p₁ =>
          rcases p₁ with ⟨w₁, rest₁⟩
          cases hu2 : unpairWord ws₂ with
          | none =>
              simp only [shortKey, hu1, hu2] at h
              obtain ⟨hsl, hrest⟩ := pairWord_inj h
              have hge1 : ¬ w₁.length < m := by
                intro hlt; simp [hlt] at hsl
              have hmem_rest : w ∈ peelK r rest₁ ↔ w ∈ peelK r [] := ih hrest w hwm
              have hnil : w ∉ peelK r [] := by
                cases r with
                | zero => simp [peelK]
                | succ r' => simp [peelK, unpairWord, parseUnary]
              simp only [peelK, hu1, hu2, List.not_mem_nil, List.mem_cons, iff_false]
              rintro (rfl | hr1)
              · exact hge1 hwm
              · exact hnil (hmem_rest.mp hr1)
          | some p₂ =>
              rcases p₂ with ⟨w₂, rest₂⟩
              simp only [shortKey, hu1, hu2] at h
              obtain ⟨hsl, hrest⟩ := pairWord_inj h
              have hmem_rest := ih hrest w hwm
              simp only [peelK, hu1, hu2, List.mem_cons]
              constructor
              · rintro (rfl | hr1)
                · by_cases hlt2 : w₂.length < m
                  · simp only [hwm, hlt2, ↓reduceIte, List.cons.injEq, true_and] at hsl
                    exact Or.inl hsl
                  · simp [hwm, hlt2] at hsl
                · exact Or.inr (hmem_rest.mp hr1)
              · rintro (rfl | hr2)
                · by_cases hlt1 : w₁.length < m
                  · simp only [hlt1, hwm, ↓reduceIte, List.cons.injEq, true_and] at hsl
                    exact Or.inl hsl.symm
                  · simp [hlt1, hwm] at hsl
                · exact Or.inr (hmem_rest.mpr hr2)

/-- Exact number of words in `wordsOfLen l`: `2 ^ l`. -/
theorem wordsOfLen_length (l : Nat) : (wordsOfLen l).length = 2 ^ l := by
  induction l with
  | zero => rfl
  | succ l ih => simp [wordsOfLen, ih, Nat.pow_succ]; omega

/-- Exact number of words in `wordsLe d`: `2 ^ (d + 1) - 1`. -/
theorem wordsLe_length (d : Nat) : (wordsLe d).length + 1 = 2 ^ (d + 1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
      simp only [wordsLe, List.length_append, wordsOfLen_length]
      have hpow : 2 ^ (d + 1 + 1) = 2 * 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
      omega

/-- Explicit list of all `2 ^ m` possible single-slot values of `shortKey` when `1 ≤ m`. -/
def shortSlots (m : Nat) : List Word :=
  [] :: (wordsLe (m - 1)).map (true :: ·)

/-- Cardinality of `shortSlots m`: exact `2 ^ m` whenever `1 ≤ m`. -/
theorem shortSlots_length {m : Nat} (hm : 1 ≤ m) : (shortSlots m).length = 2 ^ m := by
  simp only [shortSlots, List.length_cons, List.length_map]
  have h := wordsLe_length (m - 1)
  have hm1 : m - 1 + 1 = m := by omega
  rw [hm1] at h; exact h

/-- Every slot value produced by `shortKey` lies in `shortSlots m` when `1 ≤ m`. -/
theorem slot_mem_shortSlots {m : Nat} (hm : 1 ≤ m) (w : Word) :
    (if w.length < m then true :: w else []) ∈ shortSlots m := by
  by_cases hlt : w.length < m
  · simp only [hlt, ↓reduceIte, shortSlots, List.mem_cons, List.mem_map]
    right; exact ⟨w, (mem_wordsLe (m - 1) w).mpr (by omega), rfl⟩
  · simp [hlt, shortSlots]

/-- Explicit finite ambient list containing every possible value of `shortKey k m ws`. -/
def shortKeySpace : Nat → Nat → List Word
  | 0, _ => [[]]
  | r + 1, m => (shortSlots m).flatMap (fun s => (shortKeySpace r m).map (pairWord s))

/-- Exact size of `shortKeySpace k m`: `2 ^ (k * m)` whenever `1 ≤ m`. -/
theorem shortKeySpace_length (k : Nat) {m : Nat} (hm : 1 ≤ m) :
    (shortKeySpace k m).length = 2 ^ (k * m) := by
  have hflat : ∀ {α β : Type} (xs : List α) (f : α → List β) (c : Nat),
      (∀ x ∈ xs, (f x).length = c) → (xs.flatMap f).length = xs.length * c := by
    intro α β xs f c hc
    induction xs with
    | nil => simp
    | cons a as iha =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons,
          hc a (List.mem_cons_self ..), iha (fun x hx => hc x (List.mem_cons_of_mem a hx))]
        ring
  induction k with
  | zero => simp [shortKeySpace]
  | succ r ih =>
      simp only [shortKeySpace]
      rw [hflat (shortSlots m) _ (2 ^ (r * m)) (fun _ _ => by simp [ih]),
        shortSlots_length hm, ← Nat.pow_add, Nat.succ_mul, Nat.add_comm]

/-- Every output of `shortKey k m ws` belongs to `shortKeySpace k m` when `1 ≤ m`. -/
theorem shortKey_mem_shortKeySpace (k : Nat) {m : Nat} (hm : 1 ≤ m) (ws : Word) :
    shortKey k m ws ∈ shortKeySpace k m := by
  induction k generalizing ws with
  | zero => simp [shortKey, shortKeySpace]
  | succ r ih =>
      simp only [shortKey, shortKeySpace, List.mem_flatMap, List.mem_map]
      cases unpairWord ws with
      | none =>
          exact ⟨[], by simp [shortSlots], shortKey r m [], ih [], rfl⟩
      | some p =>
          exact ⟨if p.1.length < m then true :: p.1 else [], slot_mem_shortSlots hm p.1,
            shortKey r m p.2, ih p.2, rfl⟩

/-- Raw output of candidate reducer `i` at stage `i` (with universal fuel `2 ^ towerBase k i`). -/
def stageRawVal (k i : Nat) (x : Word) : Word :=
  match evalWPFree (2 ^ towerBase k i) (decodeWordProg (Nat.unpair i).1) x with
  | some r => r.val
  | none => []

/-- **Pigeonhole Collision Theorem:** At every stage `i` (for any `k ≥ 1`), there exist two
indices `a ≠ b` in `{0, …, 2 ^ ((k + 1) * towerBase k i) - 1}` whose corresponding words
`iterNextWord a (zeroW n)` and `iterNextWord b (zeroW n)` produce identical `shortKey`
signatures under candidate reducer `i`. -/
theorem exists_stage_collision (k i : Nat) :
    ∃ a b : Nat, a < 2 ^ ((k + 1) * towerBase k i) ∧ b < 2 ^ ((k + 1) * towerBase k i) ∧
      a ≠ b ∧
      shortKey k (towerBase k i) (stageRawVal k i (iterNextWord a (zeroW ((k + 1) * towerBase k i)))) =
      shortKey k (towerBase k i) (stageRawVal k i (iterNextWord b (zeroW ((k + 1) * towerBase k i)))) := by
  let m := towerBase k i
  let n := (k + 1) * m
  have hm : 1 ≤ m := by have := towerBase_ge_base k i; omega
  let f : Fin (2 ^ n) → Word := fun t =>
    shortKey k m (stageRawVal k i (iterNextWord t.1 (zeroW n)))
  let cod : Finset Word := (shortKeySpace k m).toFinset
  have hmaps : ∀ t ∈ (Finset.univ : Finset (Fin (2 ^ n))), f t ∈ cod := fun t _ =>
    List.mem_toFinset.mpr (shortKey_mem_shortKeySpace k hm _)
  have hcard_lt : cod.card < (Finset.univ : Finset (Fin (2 ^ n))).card := by
    have h1 : cod.card ≤ 2 ^ (k * m) := by
      simpa [shortKeySpace_length k hm] using List.toFinset_card_le (shortKeySpace k m)
    have h2 : 2 ^ (k * m) < 2 ^ n :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (by dsimp only [n]; nlinarith)
    rw [Finset.card_fin]; omega
  obtain ⟨a, _, b, _, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
  exact ⟨a.1, b.1, a.2, b.2, fun h => hne (Fin.ext h), heq⟩

/-! ## Section 4: Deterministic Collision Finder, `witnessLang k ∈ InNE`, and `completeSet k ∈ InNE` -/

private theorem evalAt_extend1 {O : Lang} {p : WordProg} {a : Word} {extra : List Word}
    {v : Word} {c : Nat} (hcl : p.ClosedAt 1) (h : EvalAt O p [a] v c) :
    EvalAt O p (a :: extra) v c := by
  rcases h with ⟨r, hr, hv⟩
  exact ⟨r, by
    rw [show a :: extra = [a] ++ extra from rfl, evalWP_closedAt c O p [a] extra hcl]
    exact hr, hv⟩

/-- Upper bound on the output length of `shortKey k m ws`. -/
theorem shortKey_length_le (k m : Nat) (ws : Word) :
    (shortKey k m ws).length ≤ k * (2 * m + 4) := by
  induction k generalizing ws with
  | zero => simp [shortKey]
  | succ r ih =>
      simp only [shortKey]
      cases unpairWord ws with
      | none =>
          simp only [pairWord_length, List.length_nil]
          have := ih []; nlinarith
      | some p =>
          simp only [pairWord_length]
          have hslot : (if p.1.length < m then true :: p.1 else []).length ≤ m := by
            split_ifs with h
            · simp; omega
            · simp
          have := ih p.2; nlinarith

/-- Length bound on `stageRawVal k i x`: at most `2 ^ towerBase k i + x.length`. -/
theorem stageRawVal_length_le (k i : Nat) (x : Word) :
    (stageRawVal k i x).length ≤ 2 ^ towerBase k i + x.length := by
  unfold stageRawVal
  cases h : evalWPFree (2 ^ towerBase k i) (decodeWordProg (Nat.unpair i).1) x with
  | none => simp
  | some r =>
      dsimp only
      have hu := evalWP_used_le h
      have hl := evalWP_val_length_le h
      have hme : maxEnvLen [x] = x.length := by simp [maxEnvLen]
      rw [hme] at hl; omega

/-- Closed oracle-free `WordProg` computing `shortKey k m ws` from `pairWord (natToBits m) ws`
at `var 0`. -/
def shortKeyProg : Nat → WordProg
  | 0 => .const []
  | r + 1 =>
      .ite (.eqE (.pairE (.fstE (.sndE (.var 0))) (.sndE (.sndE (.var 0)))) (.sndE (.var 0)))
        (.pairE
          (.ite (.ltE (.lenE (.fstE (.sndE (.var 0)))) (.fstE (.var 0)))
            (.unary (.consBit true) (.fstE (.sndE (.var 0))))
            (.const []))
          (.letE (.pairE (.fstE (.var 0)) (.sndE (.sndE (.var 0)))) (shortKeyProg r)))
        (.pairE (.const []) (.letE (.pairE (.fstE (.var 0)) (.const [])) (shortKeyProg r)))

/-- `shortKeyProg k` is oracle-free. -/
theorem shortKeyProg_oracleFree (k : Nat) : (shortKeyProg k).OracleFree := by
  induction k with
  | zero => trivial
  | succ r ih => simp [shortKeyProg, WordProg.OracleFree, ih]

/-- `shortKeyProg k` is `ClosedAt 1`. -/
theorem shortKeyProg_closedAt (k : Nat) : (shortKeyProg k).ClosedAt 1 := by
  induction k with
  | zero => trivial
  | succ r ih =>
      simp [shortKeyProg, WordProg.ClosedAt, WordProg.closedAt_mono (by decide : 1 ≤ 2) ih]

private theorem evalAt_shortKeyProg (k : Nat) :
    ∀ (m : Nat) (ws : Word),
      EvalAt emptyOracle (shortKeyProg k) [pairWord (natToBits m) ws] (shortKey k m ws)
        ((k + 1) * (12 * k * m + 20 * m + 10 * ws.length + 4 * k + 80)) := by
  induction k with
  | zero =>
      intro m ws
      exact (evalAt_const emptyOracle [] [pairWord (natToBits m) ws]).mono (by simp)
  | succ r ih =>
      intro m ws
      let inp := pairWord (natToBits m) ws
      have hm0 : EvalAt emptyOracle (.fstE (.var 0)) [inp] (natToBits m) 3 := by
        simpa [evalUnaryOp, unaryOpCost, inp] using
          evalAt_unary (op := .fstW) (evalAt_var emptyOracle 0 [inp])
      have hs0 : EvalAt emptyOracle (.sndE (.var 0)) [inp] ws 3 := by
        simpa [evalUnaryOp, unaryOpCost, inp] using
          evalAt_unary (op := .sndW) (evalAt_var emptyOracle 0 [inp])
      have hfs : EvalAt emptyOracle (.fstE (.sndE (.var 0))) [inp] (fstWord ws) 5 := by
        simpa [evalUnaryOp, unaryOpCost] using evalAt_unary (op := .fstW) hs0
      have hss : EvalAt emptyOracle (.sndE (.sndE (.var 0))) [inp] (sndWord ws) 5 := by
        simpa [evalUnaryOp, unaryOpCost] using evalAt_unary (op := .sndW) hs0
      have hcond := evalAt_binary (op := .eqWord) (evalAt_binary (op := .pairW) hfs hss) hs0
      have hfl := fstWord_length_le ws; have hsl := sndWord_length_le ws
      have hcond' : EvalAt emptyOracle
          (.eqE (.pairE (.fstE (.sndE (.var 0))) (.sndE (.sndE (.var 0)))) (.sndE (.var 0)))
          [inp] [pairWord (fstWord ws) (sndWord ws) == ws] (3 * ws.length + 20) := by
        simp only [evalBinOp, binOpCost] at hcond
        exact hcond.mono (by omega)
      have hnm := natToBits_length_le m
      cases hu : unpairWord ws with
      | none =>
          have hne : (pairWord (fstWord ws) (sndWord ws) == ws) = false := beq_false_of_ne (fun heq => by
            have := (pairWord_fst_snd_iff ws).mp heq; simp [hu] at this)
          have hprNil := evalAt_binary (op := .pairW) hm0 (evalAt_const emptyOracle [] [inp])
          simp only [evalBinOp, binOpCost, List.length_nil] at hprNil
          have hrec := evalAt_extend1 (extra := [inp]) (shortKeyProg_closedAt r) (ih m [])
          have hlet := evalAt_letE hprNil hrec
          have hpairOut := evalAt_binary (op := .pairW) (evalAt_const emptyOracle [] [inp]) hlet
          simp only [evalBinOp, binOpCost, List.length_nil] at hpairOut
          have hsk_len := shortKey_length_le r m []
          simp only [shortKey, shortKeyProg, hu]
          exact (evalAt_ite hcond' (by simp [hne]; exact hpairOut)).mono (by nlinarith)
      | some p =>
          rcases p with ⟨w, rest⟩
          have hwf : pairWord (fstWord ws) (sndWord ws) = ws :=
            (pairWord_fst_snd_iff ws).mpr (by simp [hu])
          have hfw : fstWord ws = w := by simp [fstWord, hu]
          have hsw : sndWord ws = rest := by simp [sndWord, hu]
          have hw_le : w.length ≤ ws.length := by rw [← hfw]; exact hfl
          have hrest_le : rest.length ≤ ws.length := by rw [← hsw]; exact hsl
          have hlenW : EvalAt emptyOracle (.lenE (.fstE (.sndE (.var 0)))) [inp] (natToBits w.length)
              (w.length + 7) := by
            simpa [evalUnaryOp, hfw] using
              (evalAt_unary (op := .lenNat) hfs).mono (by simp [unaryOpCost, hfw]; omega)
          have hlt := evalAt_binary (op := .ltNat) hlenW hm0
          simp only [evalBinOp, binOpCost, bitsToNat_natToBits] at hlt
          have hnlw := natToBits_length_le w.length
          have hlt' : EvalAt emptyOracle (.ltE (.lenE (.fstE (.sndE (.var 0)))) (.fstE (.var 0)))
              [inp] [decide (w.length < m)] (2 * w.length + m + 15) := hlt.mono (by omega)
          have hslotE : EvalAt emptyOracle
              (.ite (.ltE (.lenE (.fstE (.sndE (.var 0)))) (.fstE (.var 0)))
                (.unary (.consBit true) (.fstE (.sndE (.var 0)))) (.const []))
              [inp] (if w.length < m then true :: w else []) (2 * w.length + m + 30) := by
            by_cases hwm : w.length < m
            · have hc : EvalAt emptyOracle (.unary (.consBit true) (.fstE (.sndE (.var 0))))
                  [inp] (true :: w) 7 := by
                simpa [evalUnaryOp, unaryOpCost, hfw] using evalAt_unary (op := .consBit true) hfs
              have hi := evalAt_ite (fE := .const []) hlt' (by simp [hwm]; exact hc)
              simpa [hwm] using hi.mono (by omega)
            · have hc0 : EvalAt emptyOracle (.const []) [inp] [] 1 := evalAt_const emptyOracle [] [inp]
              have hi := evalAt_ite (t := .unary (.consBit true) (.fstE (.sndE (.var 0))))
                  hlt' (by simp [hwm]; exact hc0)
              simpa [hwm] using hi.mono (by omega)
          have hprRest := evalAt_binary (op := .pairW) hm0 hss
          simp only [evalBinOp, binOpCost, hsw] at hprRest
          have hrec := evalAt_extend1 (extra := [inp]) (shortKeyProg_closedAt r) (ih m rest)
          have hlet := evalAt_letE hprRest hrec
          have hpairOut := evalAt_binary (op := .pairW) hslotE hlet
          simp only [evalBinOp, binOpCost] at hpairOut
          have hslot_len : (if w.length < m then true :: w else []).length ≤ m := by
            split_ifs with h
            · simp; omega
            · simp
          have hsk_len := shortKey_length_le r m rest
          have hite := evalAt_ite (fE := .pairE (.const [])
              (.letE (.pairE (.fstE (.var 0)) (.const [])) (shortKeyProg r)))
            hcond' (by simp [hwf]; exact hpairOut)
          simp only [shortKey, hu]
          exact hite.mono (by nlinarith)

/-- Closed oracle-free `WordProg` deciding `target ∈ peelK k ws` from `pairWord target ws`
at `var 0`. -/
def memPeelKProg : Nat → WordProg
  | 0 => .const [false]
  | r + 1 =>
      .ite (.eqE (.pairE (.fstE (.sndE (.var 0))) (.sndE (.sndE (.var 0)))) (.sndE (.var 0)))
        (.ite (.eqE (.fstE (.var 0)) (.fstE (.sndE (.var 0)))) (.const [true])
          (.letE (.pairE (.fstE (.var 0)) (.sndE (.sndE (.var 0)))) (memPeelKProg r)))
        (.const [false])

/-- `memPeelKProg k` is oracle-free. -/
theorem memPeelKProg_oracleFree (k : Nat) : (memPeelKProg k).OracleFree := by
  induction k with | zero => trivial | succ r ih => simp [memPeelKProg, WordProg.OracleFree, ih]

/-- `memPeelKProg k` is `ClosedAt 1`. -/
theorem memPeelKProg_closedAt (k : Nat) : (memPeelKProg k).ClosedAt 1 := by
  induction k with
  | zero => trivial
  | succ r ih =>
      simp [memPeelKProg, WordProg.ClosedAt, WordProg.closedAt_mono (by decide : 1 ≤ 2) ih]

private theorem evalAt_memPeelKProg (k : Nat) :
    ∀ (target ws : Word),
      EvalAt emptyOracle (memPeelKProg k) [pairWord target ws] [decide (target ∈ peelK k ws)]
        ((k + 1) * (6 * target.length + 8 * ws.length + 60)) := by
  induction k with
  | zero =>
      intro target ws
      simpa [memPeelKProg, peelK] using
        (evalAt_const emptyOracle [false] [pairWord target ws]).mono
          (c' := 1 * (6 * target.length + 8 * ws.length + 60)) (by simp)
  | succ r ih =>
      intro target ws
      let inp := pairWord target ws
      have ht0 : EvalAt emptyOracle (.fstE (.var 0)) [inp] target 3 := by
        simpa [evalUnaryOp, unaryOpCost, inp] using
          evalAt_unary (op := .fstW) (evalAt_var emptyOracle 0 [inp])
      have hs0 : EvalAt emptyOracle (.sndE (.var 0)) [inp] ws 3 := by
        simpa [evalUnaryOp, unaryOpCost, inp] using
          evalAt_unary (op := .sndW) (evalAt_var emptyOracle 0 [inp])
      have hfs : EvalAt emptyOracle (.fstE (.sndE (.var 0))) [inp] (fstWord ws) 5 := by
        simpa [evalUnaryOp, unaryOpCost] using evalAt_unary (op := .fstW) hs0
      have hss : EvalAt emptyOracle (.sndE (.sndE (.var 0))) [inp] (sndWord ws) 5 := by
        simpa [evalUnaryOp, unaryOpCost] using evalAt_unary (op := .sndW) hs0
      have hcond := evalAt_binary (op := .eqWord) (evalAt_binary (op := .pairW) hfs hss) hs0
      have hfl := fstWord_length_le ws; have hsl := sndWord_length_le ws
      have hcond' : EvalAt emptyOracle
          (.eqE (.pairE (.fstE (.sndE (.var 0))) (.sndE (.sndE (.var 0)))) (.sndE (.var 0)))
          [inp] [pairWord (fstWord ws) (sndWord ws) == ws] (3 * ws.length + 20) := by
        simp only [evalBinOp, binOpCost] at hcond
        exact hcond.mono (by omega)
      cases hu : unpairWord ws with
      | none =>
          have hne : (pairWord (fstWord ws) (sndWord ws) == ws) = false := beq_false_of_ne (fun heq => by
            have := (pairWord_fst_snd_iff ws).mp heq; simp [hu] at this)
          have hi := evalAt_ite (t := .ite (.eqE (.fstE (.var 0)) (.fstE (.sndE (.var 0))))
              (.const [true]) (.letE (.pairE (.fstE (.var 0)) (.sndE (.sndE (.var 0)))) (memPeelKProg r)))
            hcond' (by simp [hne]; exact evalAt_const emptyOracle [false] [inp])
          simp only [peelK, hu, List.not_mem_nil, decide_false]
          exact hi.mono (by simp only [List.length_singleton]; nlinarith)
      | some p =>
          rcases p with ⟨w, rest⟩
          have hwf : pairWord (fstWord ws) (sndWord ws) = ws :=
            (pairWord_fst_snd_iff ws).mpr (by simp [hu])
          have hfw : fstWord ws = w := by simp [fstWord, hu]
          have hsw : sndWord ws = rest := by simp [sndWord, hu]
          have hrest_le : rest.length ≤ ws.length := by rw [← hsw]; exact hsl
          have heqW := evalAt_binary (op := .eqWord) ht0 hfs
          simp only [evalBinOp, binOpCost, hfw] at heqW
          by_cases htw : target = w
          · have hi2 := evalAt_ite
              (fE := .letE (.pairE (.fstE (.var 0)) (.sndE (.sndE (.var 0)))) (memPeelKProg r))
              heqW (by simp [htw]; exact evalAt_const emptyOracle [true] [inp])
            have hi1 := evalAt_ite (fE := .const [false]) hcond' (by simp [hwf]; exact hi2)
            have hmem : target ∈ peelK (r + 1) ws := by simp [peelK, hu, htw]
            simp only [hmem, decide_true]
            exact hi1.mono (by simp only [List.length_singleton]; nlinarith)
          · have hpr := evalAt_binary (op := .pairW) ht0 hss
            simp only [evalBinOp, binOpCost, hsw] at hpr
            have hrec := evalAt_extend1 (extra := [inp]) (memPeelKProg_closedAt r) (ih target rest)
            have hlet := evalAt_letE hpr hrec
            have hi2 := evalAt_ite (t := .const [true]) heqW (by simp [htw]; exact hlet)
            have hi1 := evalAt_ite (fE := .const [false]) hcond' (by simp [hwf]; exact hi2)
            simp only [peelK, hu, List.mem_cons, htw, false_or]
            exact hi1.mono (by nlinarith)

/-- Closed oracle-free `WordProg` computing `stageRawVal k i x` from
`pairWord (natToBits i) (pairWord (natToBits m) x)` at `var 0` (when `m = towerBase k i`). -/
def stageRawProg : WordProg :=
  simOrDefault (.unary .unpairL (.fstE (.var 0))) (.sndE (.sndE (.var 0)))
    (.pow2E (.repTrueE (.fstE (.sndE (.var 0))))) []

/-- `stageRawProg` is oracle-free and `ClosedAt 1`. -/
theorem stageRawProg_wf : stageRawProg.OracleFree ∧ stageRawProg.ClosedAt 1 := by
  simp [stageRawProg, simOrDefault, WordProg.OracleFree, WordProg.ClosedAt]

private theorem evalAt_stageRawProg (k i : Nat) (x : Word) :
    let m := towerBase k i
    EvalAt emptyOracle stageRawProg [pairWord (natToBits i) (pairWord (natToBits m) x)]
      (stageRawVal k i x) (2 ^ m + 4 * m + 50) := by
  intro m
  let inp := pairWord (natToBits i) (pairWord (natToBits m) x)
  have hi_lt : i < m := lt_towerBase k i
  have hni := natToBits_length_le i
  have hcode : EvalAt emptyOracle (.unary .unpairL (.fstE (.var 0))) [inp]
      (natToBits (Nat.unpair i).1) (i + 5) := by
    have hf : EvalAt emptyOracle (.fstE (.var 0)) [inp] (natToBits i) 3 := by
      simpa [evalUnaryOp, unaryOpCost, inp] using
        evalAt_unary (op := .fstW) (evalAt_var emptyOracle 0 [inp])
    simpa [evalUnaryOp, bitsToNat_natToBits] using
      (evalAt_unary (op := .unpairL) hf).mono (by simp [unaryOpCost]; omega)
  have harg : EvalAt emptyOracle (.sndE (.sndE (.var 0))) [inp] x 5 := by
    have h1 := evalAt_unary (op := .sndW) (evalAt_var emptyOracle 0 [inp])
    have h2 := evalAt_unary (op := .sndW) h1
    simpa [evalUnaryOp, unaryOpCost, inp] using h2
  have hbud : EvalAt emptyOracle (.pow2E (.repTrueE (.fstE (.sndE (.var 0))))) [inp]
      (pow2Word m) (2 * m + 10) := by
    have h1 := evalAt_unary (op := .sndW) (evalAt_var emptyOracle 0 [inp])
    have h2 := evalAt_unary (op := .fstW) h1
    have h2' : EvalAt emptyOracle (.fstE (.sndE (.var 0))) [inp] (natToBits m) 5 := by
      simpa [evalUnaryOp, unaryOpCost, inp] using h2
    have h3 : EvalAt emptyOracle (.repTrueE (.fstE (.sndE (.var 0)))) [inp] (List.replicate m true)
        (m + 7) := by
      simpa [evalUnaryOp, bitsToNat_natToBits] using
        (evalAt_unary (op := .repTrue) h2').mono (by simp [unaryOpCost]; omega)
    simpa [evalUnaryOp, List.length_replicate] using
      (evalAt_unary (op := .pow2Bits) h3).mono (by simp [unaryOpCost, List.length_replicate]; omega)
  have hsim := evalAt_simOrDefault [] hcode harg hbud
  simp only [bitsToNat_natToBits, bitsToNat_pow2Word, List.length_nil] at hsim
  have hpos := Nat.two_pow_pos m
  cases hres : evalWP (2 ^ m) emptyOracle (decodeWordProg (Nat.unpair i).1) [x] with
  | none =>
      simpa [stageRawProg, stageRawVal, evalWPFree, m, hres] using
        hsim.mono (by dsimp only [m] at *; omega)
  | some r =>
      simpa [stageRawProg, stageRawVal, evalWPFree, m, hres] using
        hsim.mono (by dsimp only [m] at *; omega)

/-- Closed oracle-free `WordProg` computing `shortKey k m (stageRawVal k i x)` from
`pairWord (natToBits i) (pairWord (natToBits m) x)` at `var 0`. -/
def stageShortKeyProg (k : Nat) : WordProg :=
  .letE (.pairE (.fstE (.sndE (.var 0))) stageRawProg) (shortKeyProg k)

/-- `stageShortKeyProg k` is oracle-free and `ClosedAt 1`. -/
theorem stageShortKeyProg_wf (k : Nat) :
    (stageShortKeyProg k).OracleFree ∧ (stageShortKeyProg k).ClosedAt 1 :=
  ⟨⟨⟨trivial, stageRawProg_wf.1⟩, shortKeyProg_oracleFree k⟩,
   ⟨⟨Nat.zero_lt_one, stageRawProg_wf.2⟩,
    WordProg.closedAt_mono (by decide : 1 ≤ 2) (shortKeyProg_closedAt k)⟩⟩

/-- Constant multiplier for one `stageShortKeyProg k` evaluation (times `2 ^ m`). -/
def stageShortKeyCoeff (k : Nat) : Nat := 30 * k ^ 2 + 160 * k + 260

private theorem evalAt_stageShortKeyProg (k i : Nat) (x : Word)
    (hx : x.length = (k + 1) * towerBase k i) :
    let m := towerBase k i
    EvalAt emptyOracle (stageShortKeyProg k) [pairWord (natToBits i) (pairWord (natToBits m) x)]
      (shortKey k m (stageRawVal k i x)) (stageShortKeyCoeff k * 2 ^ m) := by
  intro m
  let inp := pairWord (natToBits i) (pairWord (natToBits m) x)
  have hmE : EvalAt emptyOracle (.fstE (.sndE (.var 0))) [inp] (natToBits m) 5 := by
    have h := evalAt_unary (op := .fstW) (evalAt_unary (op := .sndW) (evalAt_var emptyOracle 0 [inp]))
    simpa [evalUnaryOp, unaryOpCost, inp] using h
  have hraw := evalAt_stageRawProg k i x
  have hpr := evalAt_binary (op := .pairW) hmE hraw
  simp only [evalBinOp, binOpCost] at hpr
  have hsk := evalAt_extend1 (extra := [inp]) (shortKeyProg_closedAt k)
    (evalAt_shortKeyProg k m (stageRawVal k i x))
  have hlet := evalAt_letE hpr hsk
  apply hlet.mono
  have hrl : (stageRawVal k i x).length ≤ 2 ^ m + (k + 1) * m := by
    have := stageRawVal_length_le k i x; rw [hx] at this; exact this
  have hnm := natToBits_length_le m
  have hm_pow : m ≤ 2 ^ m := le_two_pow m
  have h1_pow : 1 ≤ 2 ^ m := Nat.two_pow_pos m
  have hkm : (k + 1) * m ≤ (k + 1) * 2 ^ m := Nat.mul_le_mul_left (k + 1) hm_pow
  have hrl_pow : (stageRawVal k i x).length ≤ (k + 2) * 2 ^ m := by nlinarith
  have h10k : 12 * k * m ≤ 12 * k * 2 ^ m := by
    have := Nat.mul_le_mul_left (12 * k) hm_pow; nlinarith
  have h4k : 4 * k ≤ 4 * k * 2 ^ m := Nat.le_mul_of_pos_right _ h1_pow
  have hinner : 12 * k * m + 20 * m + 10 * (stageRawVal k i x).length + 4 * k + 80 ≤
      (26 * k + 120) * 2 ^ m := by nlinarith
  have hsk_bound : (k + 1) * (12 * k * m + 20 * m + 10 * (stageRawVal k i x).length + 4 * k + 80) ≤
      (k + 1) * ((26 * k + 120) * 2 ^ m) := Nat.mul_le_mul_left (k + 1) hinner
  have hring : (k + 1) * ((26 * k + 120) * 2 ^ m) = (26 * k ^ 2 + 146 * k + 120) * 2 ^ m := by ring
  rw [hring] at hsk_bound
  dsimp only [stageShortKeyCoeff]
  nlinarith

/-- Inner scan step searching `{0, …, 2^n - 1}` for a word `y ≠ x` matching `keyX`. -/
def innerScanStep (k i m : Nat) (x keyX : Word) (st : Bool × Word) : Bool × Word :=
  if st.1 then st
  else
    let y := st.2
    if !(y == x) && (shortKey k m (stageRawVal k i y) == keyX) then (true, y)
    else (false, nextWord y)

/-- `t`-step inner collision scan starting from `(false, zeroW n)`. -/
def innerScan (k i m n : Nat) (x keyX : Word) : Nat → Bool × Word
  | 0 => (false, zeroW n)
  | t + 1 => innerScanStep k i m x keyX (innerScan k i m n x keyX t)

/-- Soundness of `innerScan`: reports `true` iff some `b < t` has `iterNextWord b (zeroW n) ≠ x`
and matching `shortKey` signature. -/
theorem innerScan_sound (k i m n : Nat) (x keyX : Word) :
    ∀ t : Nat,
      ((innerScan k i m n x keyX t).1 = true ↔
        ∃ b < t, iterNextWord b (zeroW n) ≠ x ∧
          shortKey k m (stageRawVal k i (iterNextWord b (zeroW n))) = keyX) ∧
      ((innerScan k i m n x keyX t).1 = false →
        (innerScan k i m n x keyX t).2 = iterNextWord t (zeroW n)) ∧
      (innerScan k i m n x keyX t).2.length = n := by
  intro t; induction t with
  | zero => simp [innerScan, iterNextWord]
  | succ t ih =>
      rcases ih with ⟨hiff, hfalse, hlen⟩
      simp only [innerScan, innerScanStep]
      cases hst : (innerScan k i m n x keyX t).1 with
      | true =>
          simp only [↓reduceIte]
          refine ⟨⟨fun _ => ?_, fun _ => hst⟩, fun hf => ?_, hlen⟩
          · obtain ⟨b, hb, hne, heq⟩ := hiff.mp hst
            exact ⟨b, by omega, hne, heq⟩
          · rw [hst] at hf; exact Bool.noConfusion hf
      | false =>
          have hy : (innerScan k i m n x keyX t).2 = iterNextWord t (zeroW n) := hfalse hst
          simp only [Bool.false_eq_true, ↓reduceIte, hy]
          by_cases hhit : iterNextWord t (zeroW n) ≠ x ∧
              shortKey k m (stageRawVal k i (iterNextWord t (zeroW n))) = keyX
          · have hb1 : (!(iterNextWord t (zeroW n) == x) &&
                (shortKey k m (stageRawVal k i (iterNextWord t (zeroW n))) == keyX)) = true := by
              simp [beq_false_of_ne hhit.1, hhit.2]
            simp only [hb1, ↓reduceIte]
            refine ⟨⟨fun _ => ⟨t, Nat.lt_succ_self t, hhit.1, hhit.2⟩, fun _ => trivial⟩,
              fun hf => Bool.noConfusion hf, by simp⟩
          · have hb0 : (!(iterNextWord t (zeroW n) == x) &&
                (shortKey k m (stageRawVal k i (iterNextWord t (zeroW n))) == keyX)) = false := by
              by_cases h1 : iterNextWord t (zeroW n) = x
              · simp [h1]
              · have h2 : shortKey k m (stageRawVal k i (iterNextWord t (zeroW n))) ≠ keyX :=
                  fun heq => hhit ⟨h1, heq⟩
                simp [beq_false_of_ne h2]
            simp only [hb0, Bool.false_eq_true, ↓reduceIte]
            refine ⟨⟨fun h => False.elim h, ?_⟩, fun _ => rfl, by simp⟩
            intro ⟨b, hb, hne, heq⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
            · have := hiff.mpr ⟨b, hlt, hne, heq⟩; rw [hst] at this; exact Bool.noConfusion this
            · exact False.elim (hhit ⟨hne, heq⟩)

/-- Outer scan step finding the first `x = iterNextWord a (zeroW n)` with a colliding partner. -/
def outerScanStep (k i m n : Nat) (st : Bool × Word × Word) : Bool × Word × Word :=
  if st.1 then st
  else
    let x := st.2.2
    let keyX := shortKey k m (stageRawVal k i x)
    if (innerScan k i m n x keyX (2 ^ n)).1 then (true, x, nextWord x)
    else (false, [], nextWord x)

/-- `t`-step outer collision scan starting from `(false, [], zeroW n)`. -/
def outerScan (k i m n : Nat) : Nat → Bool × Word × Word
  | 0 => (false, [], zeroW n)
  | t + 1 => outerScanStep k i m n (outerScan k i m n t)

/-- Soundness of `outerScan`: once `st.1 = true`, `st.2.1` is a length-`n` colliding word;
while `st.1 = false`, no `a < t` has a colliding partner. -/
theorem outerScan_sound (k i m n : Nat) :
    ∀ t : Nat,
      ((outerScan k i m n t).1 = true →
        (outerScan k i m n t).2.1.length = n ∧
        ∃ x₂ : Word, x₂.length = n ∧ x₂ ≠ (outerScan k i m n t).2.1 ∧
          shortKey k m (stageRawVal k i (outerScan k i m n t).2.1) =
          shortKey k m (stageRawVal k i x₂)) ∧
      ((outerScan k i m n t).1 = false →
        (outerScan k i m n t).2.2 = iterNextWord t (zeroW n) ∧
        ∀ a < t, (innerScan k i m n (iterNextWord a (zeroW n))
          (shortKey k m (stageRawVal k i (iterNextWord a (zeroW n)))) (2 ^ n)).1 = false) ∧
      (outerScan k i m n t).2.2.length = n := by
  intro t; induction t with
  | zero => simp [outerScan, iterNextWord]
  | succ t ih =>
      rcases ih with ⟨htrue, hfalse, hlen⟩
      simp only [outerScan, outerScanStep]
      cases hst : (outerScan k i m n t).1 with
      | true =>
          simp only [↓reduceIte]
          exact ⟨fun _ => htrue hst, fun hf => by rw [hst] at hf; exact Bool.noConfusion hf, hlen⟩
      | false =>
          obtain ⟨hx, hprev⟩ := hfalse hst
          simp only [Bool.false_eq_true, ↓reduceIte, hx]
          cases hin : (innerScan k i m n (iterNextWord t (zeroW n))
              (shortKey k m (stageRawVal k i (iterNextWord t (zeroW n)))) (2 ^ n)).1 with
          | true =>
              simp only [↓reduceIte]
              refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf, by simp⟩
              obtain ⟨b, _, hne, heq⟩ := (innerScan_sound k i m n _ _ (2 ^ n)).1.mp hin
              exact ⟨by simp, iterNextWord b (zeroW n), by simp, hne, heq.symm⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨fun hf => False.elim hf, fun _ => ⟨rfl, fun a ha => ?_⟩, by simp⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
              · exact hprev a hlt
              · exact hin

/-- Computable deterministic first colliding word `x₁(i)` at stage `i`. -/
def firstCollisionWord (k i : Nat) : Word :=
  let m := towerBase k i
  let n := (k + 1) * m
  (outerScan k i m n (2 ^ n)).2.1

/-- Guaranteed specification of `firstCollisionWord k i`: exact length `(k + 1) * towerBase k i`
and existence of a distinct equal-length partner `x₂` with identical `shortKey` signature. -/
theorem firstCollisionWord_spec (k i : Nat) :
    (firstCollisionWord k i).length = (k + 1) * towerBase k i ∧
    ∃ x₂ : Word, x₂.length = (k + 1) * towerBase k i ∧ x₂ ≠ firstCollisionWord k i ∧
      shortKey k (towerBase k i) (stageRawVal k i (firstCollisionWord k i)) =
      shortKey k (towerBase k i) (stageRawVal k i x₂) := by
  let m := towerBase k i
  let n := (k + 1) * m
  obtain ⟨htrue, hfalse, _⟩ := outerScan_sound k i m n (2 ^ n)
  cases hst : (outerScan k i m n (2 ^ n)).1 with
  | true => exact htrue hst
  | false =>
      obtain ⟨a, b, ha, hb, hne, heq⟩ := exists_stage_collision k i
      have hneW : iterNextWord b (zeroW n) ≠ iterNextWord a (zeroW n) :=
        fun h => hne (iterNextWord_inj ha hb h.symm)
      have hinT := (innerScan_sound k i m n (iterNextWord a (zeroW n))
        (shortKey k m (stageRawVal k i (iterNextWord a (zeroW n)))) (2 ^ n)).1.mpr
        ⟨b, hb, hneW, heq.symm⟩
      have hinF := (hfalse hst).2 a ha
      rw [hinF] at hinT; cases hinT

/-- Linear-exponential time constant `collisionExp k` dominating `findCollisionProg k`. -/
def collisionExp (k : Nat) : Nat := 2 * stageShortKeyCoeff k + 120 * k + 400

/-- Closed oracle-free `WordProg` computing `firstCollisionWord k i` from
`pairWord (natToBits i) (natToBits m)` at `var 0` (when `m = towerBase k i`). -/
def findCollisionProg (k : Nat) : WordProg :=
  let innerStep : WordProg :=
    .ite (.fstE (.var 0)) (.var 0)
      (.ite (.eqE (.sndE (.var 0)) (.var 3))
        (.pairE (.const [false]) (.unary .nextW (.sndE (.var 0))))
        (.ite (.eqE (.letE (.pairE (.fstE (.var 9)) (.pairE (.sndE (.var 9)) (.sndE (.var 0))))
            (stageShortKeyProg k)) (.var 2))
          (.pairE (.const [true]) (.sndE (.var 0)))
          (.pairE (.const [false]) (.unary .nextW (.sndE (.var 0))))))
  let outerStep : WordProg :=
    .ite (.fstE (.var 0)) (.var 0)
      (.letE (.sndE (.sndE (.var 0)))
        (.letE (.letE (.pairE (.fstE (.var 6)) (.pairE (.sndE (.var 6)) (.var 0)))
            (stageShortKeyProg k))
          (.ite (.fstE (.loopNat (.var 5) (.pairE (.const [false]) (.var 4)) innerStep))
            (.pairE (.const [true]) (.pairE (.var 1) (.unary .nextW (.var 1))))
            (.pairE (.const [false]) (.pairE (.const []) (.unary .nextW (.var 1)))))))
  .letE (.mulE (.const (natToBits (k + 1))) (.sndE (.var 0)))
    (.letE (.pow2E (.repTrueE (.var 0)))
      (.letE (.unary .repFalse (.var 1))
        (.fstE (.sndE (.loopNat (.var 1)
          (.pairE (.const [false]) (.pairE (.const []) (.var 0))) outerStep)))))

/-- `findCollisionProg k` is oracle-free and `ClosedAt 1`. -/
theorem findCollisionProg_wf (k : Nat) :
    (findCollisionProg k).OracleFree ∧ (findCollisionProg k).ClosedAt 1 := by
  have hsk := stageShortKeyProg_wf k
  refine ⟨?_, ?_⟩
  · simp [findCollisionProg, WordProg.OracleFree, hsk.1]
  · simp [findCollisionProg, WordProg.ClosedAt,
      WordProg.closedAt_mono (by decide : 1 ≤ 8) hsk.2,
      WordProg.closedAt_mono (by decide : 1 ≤ 11) hsk.2]

private theorem evalAt_findCollisionProg (k i : Nat) :
    let m := towerBase k i
    EvalAt emptyOracle (findCollisionProg k) [pairWord (natToBits i) (natToBits m)]
      (firstCollisionWord k i) (2 ^ (collisionExp k * (m + 1))) := by
  intro m
  let n := (k + 1) * m
  let im := pairWord (natToBits i) (natToBits m)
  let z0 := zeroW n
  let limW := pow2Word n
  let nW := natToBits n
  have hm_ge : 4 ≤ m := le_trans (le_max_left 4 _) (towerBase_ge_base k i)
  have hm_pow : m ≤ 2 ^ m := le_two_pow m
  have h1_pow : 1 ≤ 2 ^ m := Nat.two_pow_pos m
  have h1_pn : 1 ≤ 2 ^ n := Nat.two_pow_pos n
  have hnm := natToBits_length_le m
  have hnk := natToBits_length_le (k + 1)
  have hnn := natToBits_length_le n
  have hni := natToBits_length_le i
  have hi_lt : i < m := lt_towerBase k i
  let Csk : Nat := stageShortKeyCoeff k
  have hsk_eval : ∀ (y : Word) (extra : List Word), y.length = n →
      EvalAt emptyOracle (stageShortKeyProg k)
        (pairWord (natToBits i) (pairWord (natToBits m) y) :: extra)
        (shortKey k m (stageRawVal k i y)) (Csk * 2 ^ m) := fun y extra hy =>
    evalAt_extend1 (extra := extra) (stageShortKeyProg_wf k).2
      (evalAt_stageShortKeyProg k i y hy)
  have hnW_ev : EvalAt emptyOracle (.mulE (.const (natToBits (k + 1))) (.sndE (.var 0)))
      [im] nW ((k + 4) * (m + 2) + 10) := by
    have hs : EvalAt emptyOracle (.sndE (.var 0)) [im] (natToBits m) 3 := by
      simpa [evalUnaryOp, unaryOpCost, im] using
        evalAt_unary (op := .sndW) (evalAt_var emptyOracle 0 [im])
    have hm := evalAt_binary (op := .mulNat) (evalAt_const emptyOracle (natToBits (k + 1)) [im]) hs
    simp only [evalBinOp, binOpCost, bitsToNat_natToBits] at hm
    exact hm.mono (by nlinarith)
  have hlim_ev : EvalAt emptyOracle (.pow2E (.repTrueE (.var 0))) [nW, im] limW (2 * n + 6) := by
    have hr : EvalAt emptyOracle (.repTrueE (.var 0)) [nW, im] (List.replicate n true) (n + 3) := by
      simpa [evalUnaryOp, nW, bitsToNat_natToBits] using
        (evalAt_unary (op := .repTrue) (evalAt_var emptyOracle 0 [nW, im])).mono
          (by simp [unaryOpCost, nW]; omega)
    simpa [evalUnaryOp, List.length_replicate, limW] using
      (evalAt_unary (op := .pow2Bits) hr).mono (by simp [unaryOpCost, List.length_replicate]; omega)
  have hz0_ev : EvalAt emptyOracle (.unary .repFalse (.var 1)) [limW, nW, im] z0 (n + 3) := by
    simpa [evalUnaryOp, nW, bitsToNat_natToBits, z0, zeroW] using
      (evalAt_unary (op := .repFalse) (evalAt_var emptyOracle 1 [limW, nW, im])).mono
        (by simp [unaryOpCost, nW]; omega)
  let encIn : Bool × Word → Word := fun s => pairWord [s.1] s.2
  let encOut : Bool × Word × Word → Word := fun s => pairWord [s.1] (pairWord s.2.1 s.2.2)
  let innerStep : WordProg :=
    .ite (.fstE (.var 0)) (.var 0)
      (.ite (.eqE (.sndE (.var 0)) (.var 3))
        (.pairE (.const [false]) (.unary .nextW (.sndE (.var 0))))
        (.ite (.eqE (.letE (.pairE (.fstE (.var 9)) (.pairE (.sndE (.var 9)) (.sndE (.var 0))))
            (stageShortKeyProg k)) (.var 2))
          (.pairE (.const [true]) (.sndE (.var 0)))
          (.pairE (.const [false]) (.unary .nextW (.sndE (.var 0))))))
  let outerStep : WordProg :=
    .ite (.fstE (.var 0)) (.var 0)
      (.letE (.sndE (.sndE (.var 0)))
        (.letE (.letE (.pairE (.fstE (.var 6)) (.pairE (.sndE (.var 6)) (.var 0)))
            (stageShortKeyProg k))
          (.ite (.fstE (.loopNat (.var 5) (.pairE (.const [false]) (.var 4)) innerStep))
            (.pairE (.const [true]) (.pairE (.var 1) (.unary .nextW (.var 1))))
            (.pairE (.const [false]) (.pairE (.const []) (.unary .nextW (.var 1)))))))
  let envBase := [z0, limW, nW, im]
  have houter_step : ∀ a < 2 ^ n,
      EvalAt emptyOracle outerStep
        (encOut (outerScan k i m n a) :: natToBits a :: envBase)
        (encOut (outerScan k i m n (a + 1)))
        ((Csk + 20 * k + 80) * 2 ^ (n + m) + (Csk + 40 * k + 120) * 2 ^ m) := fun a ha => by
    let stO := outerScan k i m n a
    let envO := encOut stO :: natToBits a :: envBase
    have hfO : EvalAt emptyOracle (.fstE (.var 0)) envO [stO.1] 3 := by
      simpa [evalUnaryOp, unaryOpCost, envO, encOut] using
        evalAt_unary (op := .fstW) (evalAt_var emptyOracle 0 envO)
    cases hflag : stO.1 with
    | true =>
        have hst_eq : outerScan k i m n (a + 1) = stO := by simp [outerScan, outerScanStep, stO, hflag]
        rw [hst_eq]
        have hv0 : EvalAt emptyOracle (.var 0) envO (encOut stO) 1 := evalAt_var emptyOracle 0 envO
        dsimp only [outerStep]
        exact (evalAt_ite hfO (by simp [hflag]; exact hv0)).mono
          (by have := Nat.two_pow_pos (n + m); nlinarith)
    | false =>
        let x := stO.2.2
        have hx_len : x.length = n := (outerScan_sound k i m n a).2.2
        have hxE : EvalAt emptyOracle (.sndE (.sndE (.var 0))) envO x 5 := by
          have h := evalAt_unary (op := .sndW) (evalAt_unary (op := .sndW) (evalAt_var emptyOracle 0 envO))
          simpa [evalUnaryOp, unaryOpCost, envO, encOut, x] using h
        let envX := x :: envO
        let keyX := shortKey k m (stageRawVal k i x)
        have hkeyX_ev : EvalAt emptyOracle
            (.letE (.pairE (.fstE (.var 6)) (.pairE (.sndE (.var 6)) (.var 0))) (stageShortKeyProg k))
            envX keyX (Csk * 2 ^ m + 2 * i + 4 * m + 2 * n + 30) := by
          have hi6 : EvalAt emptyOracle (.fstE (.var 6)) envX (natToBits i) 3 := by
            simpa [evalUnaryOp, unaryOpCost, envX, envO, envBase, im] using
              evalAt_unary (op := .fstW) (evalAt_var emptyOracle 6 envX)
          have hm6 : EvalAt emptyOracle (.sndE (.var 6)) envX (natToBits m) 3 := by
            simpa [evalUnaryOp, unaryOpCost, envX, envO, envBase, im] using
              evalAt_unary (op := .sndW) (evalAt_var emptyOracle 6 envX)
          have hx0 : EvalAt emptyOracle (.var 0) envX x 1 := evalAt_var emptyOracle 0 envX
          have hp := evalAt_binary (op := .pairW) hi6 (evalAt_binary (op := .pairW) hm6 hx0)
          simp only [evalBinOp, binOpCost, pairWord_length] at hp
          exact (evalAt_letE hp (hsk_eval x envX hx_len)).mono (by omega)
        let envK := keyX :: envX
        have hlim5 : EvalAt emptyOracle (.var 5) envK limW 1 := evalAt_var emptyOracle 5 envK
        have hinitIn : EvalAt emptyOracle (.pairE (.const [false]) (.var 4)) envK
            (encIn (innerScan k i m n x keyX 0)) (n + 8) := by
          have h := evalAt_binary (op := .pairW) (evalAt_const emptyOracle [false] envK)
            (evalAt_var emptyOracle 4 envK)
          simp only [evalBinOp, binOpCost, envK, envX, envO, envBase, List.getD_cons_succ,
            List.getD_cons_zero, List.length_singleton, z0, zeroW_length] at h
          simpa [encIn, innerScan, z0] using h.mono (c' := n + 8) (by omega)
        have hinner_step : ∀ b < 2 ^ n,
            EvalAt emptyOracle innerStep
              (encIn (innerScan k i m n x keyX b) :: natToBits b :: envK)
              (encIn (innerScan k i m n x keyX (b + 1)))
              ((Csk + 10 * k + 50) * 2 ^ m) := fun b hb => by
          let stI := innerScan k i m n x keyX b
          let envI := encIn stI :: natToBits b :: envK
          have hfI : EvalAt emptyOracle (.fstE (.var 0)) envI [stI.1] 3 := by
            simpa [evalUnaryOp, unaryOpCost, envI, encIn] using
              evalAt_unary (op := .fstW) (evalAt_var emptyOracle 0 envI)
          cases hiflag : stI.1 with
          | true =>
              have hst_eq : innerScan k i m n x keyX (b + 1) = stI := by
                simp [innerScan, innerScanStep, stI, hiflag]
              rw [hst_eq]
              have hv0 : EvalAt emptyOracle (.var 0) envI (encIn stI) 1 := evalAt_var emptyOracle 0 envI
              dsimp only [innerStep]
              exact (evalAt_ite hfI (by simp [hiflag]; exact hv0)).mono (by nlinarith)
          | false =>
              let y := stI.2
              have hy_len : y.length = n := (innerScan_sound k i m n x keyX b).2.2
              have hy0 : EvalAt emptyOracle (.sndE (.var 0)) envI y 3 := by
                simpa [evalUnaryOp, unaryOpCost, envI, encIn, y] using
                  evalAt_unary (op := .sndW) (evalAt_var emptyOracle 0 envI)
              have hx3 : EvalAt emptyOracle (.var 3) envI x 1 := evalAt_var emptyOracle 3 envI
              have heqYX := evalAt_binary (op := .eqWord) hy0 hx3
              simp only [evalBinOp, binOpCost] at heqYX
              have hnextY : EvalAt emptyOracle (.pairE (.const [false]) (.unary .nextW (.sndE (.var 0))))
                  envI (pairWord [false] (nextWord y)) (2 * n + 14) := by
                have hn1 := evalAt_unary (op := .nextW) hy0
                simp only [evalUnaryOp, unaryOpCost, hy_len] at hn1
                have hp := evalAt_binary (op := .pairW) (evalAt_const emptyOracle [false] envI) hn1
                simp only [evalBinOp, binOpCost, List.length_singleton, nextWord_length, hy_len] at hp
                exact hp.mono (by omega)
              have hinner_branch : EvalAt emptyOracle
                  (.ite (.eqE (.sndE (.var 0)) (.var 3))
                    (.pairE (.const [false]) (.unary .nextW (.sndE (.var 0))))
                    (.ite (.eqE (.letE (.pairE (.fstE (.var 9)) (.pairE (.sndE (.var 9)) (.sndE (.var 0))))
                        (stageShortKeyProg k)) (.var 2))
                      (.pairE (.const [true]) (.sndE (.var 0)))
                      (.pairE (.const [false]) (.unary .nextW (.sndE (.var 0))))))
                  envI (encIn (innerScan k i m n x keyX (b + 1)))
                  ((Csk + 10 * k + 45) * 2 ^ m) := by
                by_cases hyx : y = x
                · have hst_eq : innerScan k i m n x keyX (b + 1) = (false, nextWord y) := by
                    simp [innerScan, innerScanStep, stI, hiflag, y, hyx]
                  rw [hst_eq]
                  exact (evalAt_ite heqYX (by simpa [hyx] using hnextY)).mono
                    (by dsimp only [n]; nlinarith)
                · have hi9 : EvalAt emptyOracle (.fstE (.var 9)) envI (natToBits i) 3 := by
                    simpa [evalUnaryOp, unaryOpCost, envI, envK, envX, envO, envBase, im] using
                      evalAt_unary (op := .fstW) (evalAt_var emptyOracle 9 envI)
                  have hm9 : EvalAt emptyOracle (.sndE (.var 9)) envI (natToBits m) 3 := by
                    simpa [evalUnaryOp, unaryOpCost, envI, envK, envX, envO, envBase, im] using
                      evalAt_unary (op := .sndW) (evalAt_var emptyOracle 9 envI)
                  have hpY := evalAt_binary (op := .pairW) hi9 (evalAt_binary (op := .pairW) hm9 hy0)
                  simp only [evalBinOp, binOpCost, pairWord_length, hy_len] at hpY
                  have hskY := evalAt_letE hpY (hsk_eval y envI hy_len)
                  have hkey2 : EvalAt emptyOracle (.var 2) envI keyX 1 := evalAt_var emptyOracle 2 envI
                  have heqK := evalAt_binary (op := .eqWord) hskY hkey2
                  simp only [evalBinOp, binOpCost] at heqK
                  by_cases hkeq : shortKey k m (stageRawVal k i y) = keyX
                  · have hst_eq : innerScan k i m n x keyX (b + 1) = (true, y) := by
                      simp [innerScan, innerScanStep, stI, hiflag, y, beq_false_of_ne hyx, hkeq]
                    rw [hst_eq]
                    have hpT := evalAt_binary (op := .pairW) (evalAt_const emptyOracle [true] envI) hy0
                    simp only [evalBinOp, binOpCost, List.length_singleton, hy_len] at hpT
                    have hi2 := evalAt_ite
                      (fE := .pairE (.const [false]) (.unary .nextW (.sndE (.var 0))))
                      heqK (by simp [hkeq]; exact hpT)
                    exact (evalAt_ite heqYX (by simp [hyx]; exact hi2)).mono
                      (by dsimp only [n]; nlinarith)
                  · have hst_eq : innerScan k i m n x keyX (b + 1) = (false, nextWord y) := by
                      simp [innerScan, innerScanStep, stI, hiflag, y, beq_false_of_ne hyx,
                        beq_false_of_ne hkeq]
                    rw [hst_eq]
                    have hi2 := evalAt_ite (t := .pairE (.const [true]) (.sndE (.var 0))) heqK
                      (by simp [hkeq]; exact hnextY)
                    exact (evalAt_ite heqYX (by simp [hyx]; exact hi2)).mono
                      (by dsimp only [n]; nlinarith)
              have hi0 := evalAt_ite (t := .var 0) hfI (by simp [hiflag]; exact hinner_branch)
              exact hi0.mono (by nlinarith)
        have hinner_loop := evalAt_loopNat (fun b => encIn (innerScan k i m n x keyX b))
          hlim5 hinitIn (by simpa [limW, bitsToNat_pow2Word] using hinner_step)
        simp only [limW, bitsToNat_pow2Word] at hinner_loop
        have hinner_flag : EvalAt emptyOracle
            (.fstE (.loopNat (.var 5) (.pairE (.const [false]) (.var 4)) innerStep))
            envK [(innerScan k i m n x keyX (2 ^ n)).1]
            (2 ^ n * ((Csk + 10 * k + 50) * 2 ^ m + 1) + n + 14) := by
          have h := evalAt_unary (op := .fstW) hinner_loop
          simp only [evalUnaryOp, unaryOpCost, encIn, fstWord_pairWord] at h
          exact h.mono (by omega)
        have hx1 : EvalAt emptyOracle (.var 1) envK x 1 := evalAt_var emptyOracle 1 envK
        have hnx1 : EvalAt emptyOracle (.unary .nextW (.var 1)) envK (nextWord x) (n + 3) := by
          have h := evalAt_unary (op := .nextW) hx1
          simp only [evalUnaryOp, unaryOpCost, hx_len] at h
          exact h.mono (c' := n + 3) (by omega)
        have hbrOut : EvalAt emptyOracle
            (.ite (.fstE (.loopNat (.var 5) (.pairE (.const [false]) (.var 4)) innerStep))
              (.pairE (.const [true]) (.pairE (.var 1) (.unary .nextW (.var 1))))
              (.pairE (.const [false]) (.pairE (.const []) (.unary .nextW (.var 1)))))
            envK (encOut (outerScan k i m n (a + 1)))
            (2 ^ n * ((Csk + 10 * k + 50) * 2 ^ m + 1) + 8 * n + 40) := by
          cases hinf : (innerScan k i m n x keyX (2 ^ n)).1 with
          | true =>
              have hst_eq : outerScan k i m n (a + 1) = (true, x, nextWord x) := by
                simp [outerScan, outerScanStep, stO, hflag, x, keyX, hinf]
              rw [hst_eq]
              have hp1 := evalAt_binary (op := .pairW) hx1 hnx1
              have hp2 := evalAt_binary (op := .pairW) (evalAt_const emptyOracle [true] envK) hp1
              simp only [evalBinOp, binOpCost, List.length_singleton, pairWord_length,
                nextWord_length, hx_len] at hp2
              exact (evalAt_ite hinner_flag (by simp [hinf]; exact hp2)).mono (by omega)
          | false =>
              have hst_eq : outerScan k i m n (a + 1) = (false, [], nextWord x) := by
                simp [outerScan, outerScanStep, stO, hflag, x, keyX, hinf]
              rw [hst_eq]
              have hp1 := evalAt_binary (op := .pairW) (evalAt_const emptyOracle [] envK) hnx1
              have hp2 := evalAt_binary (op := .pairW) (evalAt_const emptyOracle [false] envK) hp1
              simp only [evalBinOp, binOpCost, List.length_singleton, List.length_nil,
                pairWord_length, nextWord_length, hx_len] at hp2
              exact (evalAt_ite hinner_flag (by simp [hinf]; exact hp2)).mono (by omega)
        have hletK := evalAt_letE hkeyX_ev hbrOut
        have hletX := evalAt_letE hxE hletK
        have hi0 := evalAt_ite (t := .var 0) hfO (by simp [hflag]; exact hletX)
        apply hi0.mono
        have hmul_pow : 2 ^ n * 2 ^ m = 2 ^ (n + m) := (Nat.pow_add 2 n m).symm
        have h2n_le : 2 ^ n ≤ 2 ^ (n + m) := Nat.pow_le_pow_right (by decide) (by omega)
        have hdist : 2 ^ n * ((Csk + 10 * k + 50) * 2 ^ m + 1) =
            (Csk + 10 * k + 50) * 2 ^ (n + m) + 2 ^ n := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ n), Nat.mul_assoc, hmul_pow, Nat.mul_one]
        rw [hdist]; dsimp only [n]; nlinarith
  have hlim1 : EvalAt emptyOracle (.var 1) envBase limW 1 := evalAt_var emptyOracle 1 envBase
  have hinitOut : EvalAt emptyOracle (.pairE (.const [false]) (.pairE (.const []) (.var 0)))
      envBase (encOut (outerScan k i m n 0)) (2 * n + 14) := by
    have hp1 := evalAt_binary (op := .pairW) (evalAt_const emptyOracle [] envBase)
      (evalAt_var emptyOracle 0 envBase)
    have hp2 := evalAt_binary (op := .pairW) (evalAt_const emptyOracle [false] envBase) hp1
    simp only [evalBinOp, binOpCost, List.length_singleton, List.length_nil, pairWord_length,
      envBase, List.getD_cons_zero, z0, zeroW_length] at hp2
    simpa [encOut, outerScan, z0] using hp2.mono (c' := 2 * n + 14) (by omega)
  have houter_loop := evalAt_loopNat (fun a => encOut (outerScan k i m n a))
    hlim1 hinitOut (by simpa [limW, bitsToNat_pow2Word] using houter_step)
  simp only [limW, bitsToNat_pow2Word] at houter_loop
  have hextract : EvalAt emptyOracle
      (.fstE (.sndE (.loopNat (.var 1) (.pairE (.const [false]) (.pairE (.const []) (.var 0))) outerStep)))
      envBase (firstCollisionWord k i)
      (1 + (2 * n + 14) + 2 ^ n * ((Csk + 20 * k + 80) * 2 ^ (n + m) +
        (Csk + 40 * k + 120) * 2 ^ m + 1) + 6) := by
    have h := evalAt_unary (op := .fstW) (evalAt_unary (op := .sndW) houter_loop)
    simp only [evalUnaryOp, unaryOpCost, encOut, sndWord_pairWord, fstWord_pairWord] at h
    exact h.mono (by omega)
  have hfull := evalAt_letE hnW_ev (evalAt_letE hlim_ev (evalAt_letE hz0_ev hextract))
  apply hfull.mono
  have h2nm : 2 ^ n * 2 ^ (n + m) = 2 ^ (2 * n + m) := by rw [← Nat.pow_add]; congr 1; omega
  have h2m : 2 ^ n * 2 ^ m = 2 ^ (n + m) := (Nat.pow_add 2 n m).symm
  have hle1 : 2 ^ (n + m) ≤ 2 ^ (2 * n + m) := Nat.pow_le_pow_right (by decide) (by omega)
  have hle2 : 2 ^ n ≤ 2 ^ (2 * n + m) := Nat.pow_le_pow_right (by decide) (by omega)
  have hle3 : 2 ^ m ≤ 2 ^ (2 * n + m) := Nat.pow_le_pow_right (by decide) (by omega)
  have hcoef : (2 * Csk + 80 * k + 300) * 2 ^ (2 * n + m) ≤ 2 ^ (collisionExp k * (m + 1)) := by
    have hcoef_pow : 2 * Csk + 80 * k + 300 ≤ 2 ^ (2 * Csk + 80 * k + 300) := le_two_pow _
    have hmul := Nat.mul_le_mul_right (2 ^ (2 * n + m)) hcoef_pow
    rw [← Nat.pow_add] at hmul
    refine le_trans hmul (Nat.pow_le_pow_right (by decide) ?_)
    dsimp only [collisionExp, Csk, n]; nlinarith
  have hdist : 2 ^ n * ((Csk + 20 * k + 80) * 2 ^ (n + m) + (Csk + 40 * k + 120) * 2 ^ m + 1) =
      (Csk + 20 * k + 80) * 2 ^ (2 * n + m) + (Csk + 40 * k + 120) * 2 ^ (n + m) + 2 ^ n := by
    calc 2 ^ n * ((Csk + 20 * k + 80) * 2 ^ (n + m) + (Csk + 40 * k + 120) * 2 ^ m + 1)
        = (Csk + 20 * k + 80) * (2 ^ n * 2 ^ (n + m)) +
          (Csk + 40 * k + 120) * (2 ^ n * 2 ^ m) + 2 ^ n := by ring
      _ = (Csk + 20 * k + 80) * 2 ^ (2 * n + m) +
          (Csk + 40 * k + 120) * 2 ^ (n + m) + 2 ^ n := by rw [h2nm, h2m]
  rw [hdist]
  have hkm_le : (k + 4) * (m + 2) + 5 * n + 100 ≤ (10 * k + 50) * 2 ^ (2 * n + m) := by
    have h1 : 1 ≤ 2 ^ (2 * n + m) := Nat.two_pow_pos _
    have h2 : m ≤ 2 ^ (2 * n + m) := le_trans hm_pow hle3
    dsimp only [n]; nlinarith
  have hsum_le : (k + 4) * (m + 2) + 10 + (2 * n + 6 + (n + 3 +
      (1 + (2 * n + 14) + ((Csk + 20 * k + 80) * 2 ^ (2 * n + m) +
        (Csk + 40 * k + 120) * 2 ^ (n + m) + 2 ^ n) + 6) + 1) + 1) + 1 ≤
      (2 * Csk + 80 * k + 300) * 2 ^ (2 * n + m) := by nlinarith
  exact le_trans hsum_le hcoef

/-- Witness language `L_{k+1}` separating `≤_{(k+1)-d}^p` from `≤_{k-d}^p`: accepts `x` iff
`findStage k |x| = some (i, m)`, `|x| = (k + 1) * m`, and `x = firstCollisionWord k i`. -/
def witnessLang (k : Nat) (x : Word) : Bool :=
  match findStage k x.length with
  | some (i, m) => decide (x.length = (k + 1) * m ∧ x = firstCollisionWord k i)
  | none => false

/-- `witnessLang k ∈ InNE` for every `k`. -/
theorem witnessLang_inNE (k : Nat) : InNE (witnessLang k) := by
  let fs := findStageFn k
  let ver : WordProg :=
    .letE (.fstE (.var 0))
      (.ite (.leE (.const (natToBits (towerBase k 0))) (.lenE (.var 0)))
        (.letE fs.prog
          (.ite (.eqE (.lenE (.var 1)) (.mulE (.const (natToBits (k + 1))) (.sndE (.var 0))))
            (.eqE (.var 1) (findCollisionProg k))
            (.const [false])))
        (.const [false]))
  have hof : ver.OracleFree := by
    simp [ver, WordProg.OracleFree, fs.oracleFree, (findCollisionProg_wf k).1]
  obtain ⟨c_fs, hc_fs⟩ := polyBound_le_lin_exp (fs.bound.add (PolyBound.linear (4 * k + 20)))
  let ct : Nat := max c_fs (collisionExp k) + 7
  refine ⟨⟨ver, hof⟩, 0, ct, fun x => ?_⟩
  have hdet : ∀ w : Word, w.length ≤ 2 ^ (0 * (x.length + 1)) →
      EvalAt emptyOracle ver [pairWord x w] [witnessLang k x] (2 ^ (ct * (x.length + 1))) := by
    intro w _
    let inp := pairWord x w
    have hxE : EvalAt emptyOracle (.fstE (.var 0)) [inp] x 3 := by
      simpa [evalUnaryOp, unaryOpCost, inp] using
        evalAt_unary (op := .fstW) (evalAt_var emptyOracle 0 [inp])
    let env1 := [x, inp]
    have hx0 : EvalAt emptyOracle (.var 0) env1 x 1 := evalAt_var emptyOracle 0 env1
    have hlenX : EvalAt emptyOracle (.lenE (.var 0)) env1 (natToBits x.length) (x.length + 3) := by
      simpa [evalUnaryOp] using (evalAt_unary (op := .lenNat) hx0).mono (by simp [unaryOpCost]; omega)
    have hge0 := evalAt_binary (op := .leNat)
      (evalAt_const emptyOracle (natToBits (towerBase k 0)) env1) hlenX
    simp only [evalBinOp, binOpCost, bitsToNat_natToBits] at hge0
    have hnt0 := natToBits_length_le (towerBase k 0)
    have hnx := natToBits_length_le x.length
    have hge0' : EvalAt emptyOracle (.leE (.const (natToBits (towerBase k 0))) (.lenE (.var 0)))
        env1 [decide (towerBase k 0 ≤ x.length)] (2 * x.length + 2 * towerBase k 0 + 10) :=
      hge0.mono (by omega)
    have hfs_dom : fs.bound.eval x.length + (4 * k + 20) * (x.length + 1) ≤ 2 ^ (c_fs * (x.length + 1)) := by
      have ha := PolyBound.eval_add_le fs.bound (PolyBound.linear (4 * k + 20)) x.length
      rw [PolyBound.eval_linear] at ha
      exact le_trans ha (hc_fs x.length)
    have h64 : 128 ≤ 2 ^ (ct * (x.length + 1)) := by
      have h7 : 7 ≤ ct * (x.length + 1) :=
        le_trans (by dsimp only [ct]; omega) (Nat.le_mul_of_pos_right ct (Nat.succ_pos _))
      exact le_trans (by decide : 128 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by decide) h7)
    have h8 : 16 * 2 ^ (max c_fs (collisionExp k) * (x.length + 1)) ≤ 2 ^ (ct * (x.length + 1)) := by
      have h1 : 16 * 2 ^ (max c_fs (collisionExp k) * (x.length + 1)) =
          2 ^ (max c_fs (collisionExp k) * (x.length + 1) + 4) := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; ring
      rw [h1]; exact Nat.pow_le_pow_right (by decide) (by dsimp only [ct]; nlinarith)
    have hp1 : 2 ^ (c_fs * (x.length + 1)) ≤ 2 ^ (max c_fs (collisionExp k) * (x.length + 1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_left _ _))
    have hbody : EvalAt emptyOracle
        (.ite (.leE (.const (natToBits (towerBase k 0))) (.lenE (.var 0)))
          (.letE fs.prog
            (.ite (.eqE (.lenE (.var 1)) (.mulE (.const (natToBits (k + 1))) (.sndE (.var 0))))
              (.eqE (.var 1) (findCollisionProg k))
              (.const [false])))
          (.const [false]))
        env1 [witnessLang k x] (2 ^ (ct * (x.length + 1)) - 10) := by
      by_cases hbig : towerBase k 0 ≤ x.length
      · have hfs_eq : findStage k x.length = some (findStageLoop k x.length x.length) := by
          simp [findStage, hbig]
        obtain ⟨hm_eq, hm_le, _⟩ := findStage_sound hfs_eq
        let i := (findStageLoop k x.length x.length).1
        let m := (findStageLoop k x.length x.length).2
        have hm_def : m = towerBase k i := hm_eq
        have hfs_ev := evalAt_extend1 (extra := [inp]) fs.closed (fs.sound x)
        let im := pairWord (natToBits i) (natToBits m)
        let env2 := [im, x, inp]
        have hx1 : EvalAt emptyOracle (.var 1) env2 x 1 := evalAt_var emptyOracle 1 env2
        have hlenX2 : EvalAt emptyOracle (.lenE (.var 1)) env2 (natToBits x.length) (x.length + 3) := by
          simpa [evalUnaryOp] using (evalAt_unary (op := .lenNat) hx1).mono (by simp [unaryOpCost]; omega)
        have hs0 : EvalAt emptyOracle (.sndE (.var 0)) env2 (natToBits m) 3 := by
          simpa [evalUnaryOp, unaryOpCost, env2, im] using
            evalAt_unary (op := .sndW) (evalAt_var emptyOracle 0 env2)
        have hmul := evalAt_binary (op := .mulNat)
          (evalAt_const emptyOracle (natToBits (k + 1)) env2) hs0
        simp only [evalBinOp, binOpCost, bitsToNat_natToBits] at hmul
        have heqL := evalAt_binary (op := .eqWord) hlenX2 hmul
        simp only [evalBinOp, binOpCost] at heqL
        have hnk := natToBits_length_le (k + 1)
        have hnm := natToBits_length_le m
        have heq_iff : (natToBits x.length == natToBits ((k + 1) * m)) =
            decide (x.length = (k + 1) * m) := by
          by_cases h : x.length = (k + 1) * m
          · simp [h]
          · simp [h, beq_false_of_ne (fun he => h (natToBits_inj he))]
        rw [heq_iff] at heqL
        have hinner : EvalAt emptyOracle
            (.ite (.eqE (.lenE (.var 1)) (.mulE (.const (natToBits (k + 1))) (.sndE (.var 0))))
              (.eqE (.var 1) (findCollisionProg k))
              (.const [false]))
            env2 [witnessLang k x]
            (x.length + (k + 3) * (m + 2) + 2 ^ (collisionExp k * (m + 1)) + 30) := by
          by_cases hlen_eq : x.length = (k + 1) * m
          · have hcol0 : EvalAt emptyOracle (findCollisionProg k) [im] (firstCollisionWord k i)
                (2 ^ (collisionExp k * (m + 1))) := by
              have h := evalAt_findCollisionProg k i
              dsimp only [im]; rw [hm_def]; exact h
            have hcol := evalAt_extend1 (extra := [x, inp]) (findCollisionProg_wf k).2 hcol0
            have heqX := evalAt_binary (op := .eqWord) hx1 hcol
            simp only [evalBinOp, binOpCost] at heqX
            have hi := evalAt_ite (fE := .const [false]) heqL (by simp [hlen_eq]; exact heqX)
            have hwit : witnessLang k x = (x == firstCollisionWord k i) := by
              dsimp only [witnessLang]; rw [hfs_eq]; dsimp only
              by_cases h : x = firstCollisionWord k i
              · rw [beq_iff_eq.mpr h]; exact decide_eq_true ⟨hlen_eq, h⟩
              · rw [beq_false_of_ne h]; exact decide_eq_false (fun hc => h hc.2)
            rw [hwit]; exact hi.mono (by nlinarith)
          · have hcF : EvalAt emptyOracle (.const [false]) env2 [false] 2 :=
              evalAt_const emptyOracle [false] env2
            have hi := evalAt_ite (t := .eqE (.var 1) (findCollisionProg k)) heqL
              (by simp [hlen_eq]; exact hcF)
            have hwit : witnessLang k x = false := by
              dsimp only [witnessLang]; rw [hfs_eq]; dsimp only; simp [hlen_eq, m]
            rw [hwit]; exact hi.mono (by have := Nat.two_pow_pos (collisionExp k * (m + 1)); nlinarith)
        have hlet := evalAt_letE hfs_ev hinner
        have hi0 := evalAt_ite (fE := .const [false]) hge0' (by simp [hbig]; exact hlet)
        apply hi0.mono
        have hmx : m ≤ x.length := by rw [hm_def]; exact hm_le
        have hp2 : 2 ^ (collisionExp k * (m + 1)) ≤ 2 ^ (max c_fs (collisionExp k) * (x.length + 1)) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (le_max_right _ _) (by omega))
        have htb0 : towerBase k 0 ≤ k + 4 := by simp [towerBase]
        have hcomb : 2 * towerBase k 0 + 3 * x.length + (k + 3) * (m + 2) ≤
            (4 * k + 20) * (x.length + 1) := by nlinarith
        have hpos_m : 1 ≤ 2 ^ (max c_fs (collisionExp k) * (x.length + 1)) := Nat.two_pow_pos _
        omega
      · have hwit : witnessLang k x = false := by
          have hn : findStage k x.length = none := (findStage_eq_none_iff k x.length).mpr (by omega)
          simp [witnessLang, hn]
        rw [hwit]
        have hcF : EvalAt emptyOracle (.const [false]) env1 [false] 2 :=
          evalAt_const emptyOracle [false] env1
        apply (evalAt_ite hge0' (by simp [hbig]; exact hcF)).mono
        have htb0 : towerBase k 0 ≤ k + 4 := by simp [towerBase]
        have hc1 : 2 * x.length + 2 * towerBase k 0 ≤ (4 * k + 20) * (x.length + 1) := by nlinarith
        omega
    exact (evalAt_letE hxE hbody).mono (by omega)
  constructor
  · intro hx
    rcases hdet [] (by simp) with ⟨r, hr, hv⟩
    exact ⟨[], by simp, r, hr, by simp [hv, hx]⟩
  · intro ⟨w, hw, r, hr, hhb⟩
    rcases hdet w hw with ⟨r', hr', hv⟩
    rw [Option.some.inj (hr.symm.trans hr'), hv] at hhb
    simpa using hhb

/-- Drop a constant `d` bits from a `WordProg` via `d` nested `.tailW` calls. -/
def dropConstE : Nat → WordProg → WordProg
  | 0, e => e
  | d + 1, e => .tailW (dropConstE d e)

private theorem evalAt_dropConstE (d : Nat) {O : Lang} {e : WordProg} {env : List Word}
    {v : Word} {c : Nat} (he : EvalAt O e env v c) :
    EvalAt O (dropConstE d e) env (v.drop d) (c + 2 * d) := by
  induction d with
  | zero => simpa [dropConstE] using he
  | succ d ih =>
      have h := evalAt_unary (op := .tailW) ih
      simp only [evalUnaryOp, unaryOpCost, List.tail_drop] at h
      simpa [dropConstE, Nat.add_comm 1 d] using h.mono (by omega)

/-- Program testing whether `var 0` matches `tagPrefix k j ++ (var 0).drop (k + 1)` for some
`j < r`. -/
def hasTagCopyProgAux (k : Nat) : Nat → WordProg
  | 0 => .const [false]
  | r + 1 =>
      .ite (.eqE (.var 0) (.appendE (.const (tagPrefix k r)) (dropConstE (k + 1) (.var 0))))
        (.const [true])
        (hasTagCopyProgAux k r)

private theorem hasTagCopyProgAux_wf (k r : Nat) :
    (hasTagCopyProgAux k r).OracleFree ∧ (hasTagCopyProgAux k r).ClosedAt 1 := by
  have hdrop : ∀ d, (dropConstE d (.var 0)).OracleFree ∧ (dropConstE d (.var 0)).ClosedAt 1 := by
    intro d; induction d with
    | zero => exact ⟨trivial, Nat.zero_lt_one⟩
    | succ d ih => exact ⟨ih.1, ih.2⟩
  induction r with
  | zero => exact ⟨trivial, trivial⟩
  | succ r ih =>
      exact ⟨⟨⟨trivial, ⟨trivial, (hdrop (k + 1)).1⟩⟩, trivial, ih.1⟩,
        ⟨⟨Nat.zero_lt_one, ⟨trivial, (hdrop (k + 1)).2⟩⟩, trivial, ih.2⟩⟩

private theorem evalAt_hasTagCopyProgAux (k r : Nat) (hr : r ≤ k + 1) (u : Word) :
    EvalAt emptyOracle (hasTagCopyProgAux k r) [u]
      [decide (∃ j < r, u = tagCopy k j (u.drop (k + 1)))]
      ((r + 1) * (4 * k + 2 * u.length + 24)) := by
  induction r with
  | zero =>
      simpa [hasTagCopyProgAux] using
        (evalAt_const emptyOracle [false] [u]).mono (c' := 4 * k + 2 * u.length + 24) (by simp)
  | succ r ih =>
      have hu0 : EvalAt emptyOracle (.var 0) [u] u 1 := evalAt_var emptyOracle 0 [u]
      have hdrop := evalAt_dropConstE (k + 1) hu0
      have happ := evalAt_binary (op := .appendW) (evalAt_const emptyOracle (tagPrefix k r) [u]) hdrop
      simp only [evalBinOp, binOpCost, tagPrefix_length (by omega : r ≤ k), List.length_drop] at happ
      have heq := evalAt_binary (op := .eqWord) hu0 happ
      simp only [evalBinOp, binOpCost] at heq
      have hsub : u.length - (k + 1) ≤ u.length := Nat.sub_le _ _
      by_cases hhit : u = tagCopy k r (u.drop (k + 1))
      · have htrue : (u == tagPrefix k r ++ u.drop (k + 1)) = true := beq_iff_eq.mpr hhit
        have hi := evalAt_ite (fE := hasTagCopyProgAux k r) heq
          (by simp [htrue]; exact evalAt_const emptyOracle [true] [u])
        have hex : ∃ j < r + 1, u = tagCopy k j (u.drop (k + 1)) := ⟨r, Nat.lt_succ_self r, hhit⟩
        simp only [hex, decide_true]
        exact hi.mono (by simp only [List.length_singleton]; nlinarith)
      · have hfalse : (u == tagPrefix k r ++ u.drop (k + 1)) = false := beq_false_of_ne hhit
        have hi := evalAt_ite (t := .const [true]) heq (by simp [hfalse]; exact ih (by omega))
        have heq_dec : decide (∃ j < r, u = tagCopy k j (u.drop (k + 1))) =
            decide (∃ j < r + 1, u = tagCopy k j (u.drop (k + 1))) := by
          apply decide_eq_decide.mpr
          constructor
          · rintro ⟨j, hj, h⟩; exact ⟨j, by omega, h⟩
          · rintro ⟨j, hj, h⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact ⟨j, hlt, h⟩
            · exact False.elim (hhit h)
        rw [← heq_dec]; exact hi.mono (by nlinarith)

private def notKilledPred (k : Nat) (u : Word) : Bool :=
  match findStage k u.length with
  | none => true
  | some (i, _) => !(peelK k (stageRawVal k i (firstCollisionWord k i))).contains u

private def killCheckProg (k : Nat) : WordProg :=
  .ite (.leE (.const (natToBits (towerBase k 0))) (.lenE (.var 0)))
    (.letE (findStageFn k).prog
      (.ite (.letE (.pairE (.var 1)
          (.letE (.pairE (.fstE (.var 0)) (.pairE (.sndE (.var 0)) (findCollisionProg k)))
            stageRawProg)) (memPeelKProg k))
        (.const [false])
        (.const [true])))
    (.const [true])

private theorem killCheckProg_wf (k : Nat) :
    (killCheckProg k).OracleFree ∧ (killCheckProg k).ClosedAt 1 := by
  have hcol := findCollisionProg_wf k
  refine ⟨?_, ?_⟩
  · simp [killCheckProg, WordProg.OracleFree, (findStageFn k).oracleFree, hcol.1,
      stageRawProg_wf.1, memPeelKProg_oracleFree k]
  · simp [killCheckProg, WordProg.ClosedAt, (findStageFn k).closed,
      WordProg.closedAt_mono (by decide : 1 ≤ 2) hcol.2,
      WordProg.closedAt_mono (by decide : 1 ≤ 3) stageRawProg_wf.2,
      WordProg.closedAt_mono (by decide : 1 ≤ 3) (memPeelKProg_closedAt k)]

private theorem evalAt_killCheckProg (k c_fs : Nat)
    (hc_fs : ∀ n, ((findStageFn k).bound.add (PolyBound.linear (16 * k + 80))).eval n ≤
      2 ^ (c_fs * (n + 1))) (u : Word) :
    EvalAt emptyOracle (killCheckProg k) [u] [notKilledPred k u]
      (2 ^ ((max c_fs (collisionExp k) + 6) * (u.length + 1))) := by
  let fs := findStageFn k
  let cKill := max c_fs (collisionExp k) + 6
  have hu0 : EvalAt emptyOracle (.var 0) [u] u 1 := evalAt_var emptyOracle 0 [u]
  have hlenU : EvalAt emptyOracle (.lenE (.var 0)) [u] (natToBits u.length) (u.length + 3) := by
    simpa [evalUnaryOp] using (evalAt_unary (op := .lenNat) hu0).mono (by simp [unaryOpCost]; omega)
  have hge0 := evalAt_binary (op := .leNat)
    (evalAt_const emptyOracle (natToBits (towerBase k 0)) [u]) hlenU
  simp only [evalBinOp, binOpCost, bitsToNat_natToBits] at hge0
  have hnt0 := natToBits_length_le (towerBase k 0)
  have hnu := natToBits_length_le u.length
  have hge0' : EvalAt emptyOracle (.leE (.const (natToBits (towerBase k 0))) (.lenE (.var 0)))
      [u] [decide (towerBase k 0 ≤ u.length)] (2 * u.length + 2 * towerBase k 0 + 10) :=
    hge0.mono (by omega)
  have hfs_dom : fs.bound.eval u.length + (16 * k + 80) * (u.length + 1) ≤ 2 ^ (c_fs * (u.length + 1)) := by
    have ha := PolyBound.eval_add_le fs.bound (PolyBound.linear (16 * k + 80)) u.length
    rw [PolyBound.eval_linear] at ha
    exact le_trans ha (hc_fs u.length)
  have h2_fs : 2 ^ (c_fs * (u.length + 1)) ≤ 2 ^ (max c_fs (collisionExp k) * (u.length + 1)) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_left _ _))
  have h8 : 8 * 2 ^ (max c_fs (collisionExp k) * (u.length + 1)) ≤ 2 ^ (cKill * (u.length + 1)) := by
    have : 8 * 2 ^ (max c_fs (collisionExp k) * (u.length + 1)) =
        2 ^ (max c_fs (collisionExp k) * (u.length + 1) + 3) := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; ring
    rw [this]; exact Nat.pow_le_pow_right (by decide) (by dsimp only [cKill]; nlinarith)
  have hposK : 1 ≤ 2 ^ (max c_fs (collisionExp k) * (u.length + 1)) := Nat.two_pow_pos _
  by_cases hbig : towerBase k 0 ≤ u.length
  · have hfs_eq : findStage k u.length = some (findStageLoop k u.length u.length) := by
      simp [findStage, hbig]
    obtain ⟨hm_eq, hm_le, _⟩ := findStage_sound hfs_eq
    let i := (findStageLoop k u.length u.length).1
    let m := (findStageLoop k u.length u.length).2
    have hm_def : m = towerBase k i := hm_eq
    let im := pairWord (natToBits i) (natToBits m)
    let env2 := [im, u]
    have hfs_ev : EvalAt emptyOracle fs.prog [u] im (fs.bound.eval u.length) := fs.sound u
    have hcol0 : EvalAt emptyOracle (findCollisionProg k) [im] (firstCollisionWord k i)
        (2 ^ (collisionExp k * (m + 1))) := by
      have h := evalAt_findCollisionProg k i; dsimp only [im]; rw [hm_def]; exact h
    have hcol := evalAt_extend1 (extra := [u]) (findCollisionProg_wf k).2 hcol0
    have hf0 : EvalAt emptyOracle (.fstE (.var 0)) env2 (natToBits i) 3 := by
      simpa [evalUnaryOp, unaryOpCost, env2, im] using
        evalAt_unary (op := .fstW) (evalAt_var emptyOracle 0 env2)
    have hs0 : EvalAt emptyOracle (.sndE (.var 0)) env2 (natToBits m) 3 := by
      simpa [evalUnaryOp, unaryOpCost, env2, im] using
        evalAt_unary (op := .sndW) (evalAt_var emptyOracle 0 env2)
    have hprRaw := evalAt_binary (op := .pairW) hf0 (evalAt_binary (op := .pairW) hs0 hcol)
    simp only [evalBinOp, binOpCost, pairWord_length] at hprRaw
    let rawArg := pairWord (natToBits i) (pairWord (natToBits m) (firstCollisionWord k i))
    have hraw0 : EvalAt emptyOracle stageRawProg [rawArg]
        (stageRawVal k i (firstCollisionWord k i)) (2 ^ m + 4 * m + 50) := by
      have h := evalAt_stageRawProg k i (firstCollisionWord k i)
      dsimp only [rawArg]; rw [hm_def]; exact h
    have hraw := evalAt_extend1 (extra := env2) stageRawProg_wf.2 hraw0
    have hraw_let := evalAt_letE hprRaw hraw
    have hu1 : EvalAt emptyOracle (.var 1) env2 u 1 := evalAt_var emptyOracle 1 env2
    have hprMem := evalAt_binary (op := .pairW) hu1 hraw_let
    simp only [evalBinOp, binOpCost] at hprMem
    have hmem := evalAt_extend1 (extra := env2) (memPeelKProg_closedAt k)
      (evalAt_memPeelKProg k u (stageRawVal k i (firstCollisionWord k i)))
    have hmem_let := evalAt_letE hprMem hmem
    have hcol_len : (firstCollisionWord k i).length = (k + 1) * m := by
      rw [hm_def]; exact (firstCollisionWord_spec k i).1
    have hraw_len : (stageRawVal k i (firstCollisionWord k i)).length ≤ 2 ^ m + (k + 1) * m := by
      have h := stageRawVal_length_le k i (firstCollisionWord k i)
      rw [← hm_def, hcol_len] at h; exact h
    have hi_lt : i < m := by rw [hm_def]; exact lt_towerBase k i
    have hni := natToBits_length_le i; have hnm := natToBits_length_le m
    have hmu : m ≤ u.length := by rw [hm_def]; exact hm_le
    have hm_pow : m ≤ 2 ^ m := le_two_pow m
    have h1_pow : 1 ≤ 2 ^ m := Nat.two_pow_pos m
    have hmem_bound : (k + 1) * (6 * u.length + 8 * (stageRawVal k i (firstCollisionWord k i)).length + 60) ≤
        (k + 1) * (6 * u.length + 8 * (k + 2) * 2 ^ m + 60) := by
      apply Nat.mul_le_mul_left (k + 1)
      have hkm : (k + 1) * m ≤ (k + 1) * 2 ^ m := Nat.mul_le_mul_left (k + 1) hm_pow
      nlinarith
    have hnot_ev : EvalAt emptyOracle
        (.ite (.letE (.pairE (.var 1)
            (.letE (.pairE (.fstE (.var 0)) (.pairE (.sndE (.var 0)) (findCollisionProg k)))
              stageRawProg)) (memPeelKProg k))
          (.const [false]) (.const [true]))
        env2 [notKilledPred k u]
        (2 ^ (collisionExp k * (m + 1)) + (8 * k ^ 2 + 30 * k + 30) * 2 ^ m +
          (6 * k + 14) * u.length + 60 * k + 200) := by
      have hdist_mem : (k + 1) * (6 * u.length + 8 * (k + 2) * 2 ^ m + 60) =
          (8 * k ^ 2 + 24 * k + 16) * 2 ^ m + (6 * k + 6) * u.length + 60 * k + 60 := by ring
      rw [hdist_mem] at hmem_bound
      have hkm : (k + 1) * m ≤ (k + 1) * 2 ^ m := Nat.mul_le_mul_left (k + 1) hm_pow
      by_cases hmem_u : u ∈ peelK k (stageRawVal k i (firstCollisionWord k i))
      · have hnk_eq : notKilledPred k u = false := by
          simp [notKilledPred, hfs_eq, i, hmem_u]
        rw [hnk_eq]
        have hi := evalAt_ite (fE := .const [true]) hmem_let
          (by simp [hmem_u]; exact evalAt_const emptyOracle [false] env2)
        exact hi.mono (by simp only [List.length_singleton]; nlinarith)
      · have hnk_eq : notKilledPred k u = true := by
          simp [notKilledPred, hfs_eq, i, hmem_u]
        rw [hnk_eq]
        have hi := evalAt_ite (t := .const [false]) hmem_let
          (by simp [hmem_u]; exact evalAt_const emptyOracle [true] env2)
        exact hi.mono (by simp only [List.length_singleton]; nlinarith)
    have hlet := evalAt_letE hfs_ev hnot_ev
    have hi0 := evalAt_ite (fE := .const [true]) hge0' (by simp [hbig]; exact hlet)
    change EvalAt emptyOracle _ [u] [notKilledPred k u] (2 ^ (cKill * (u.length + 1)))
    apply hi0.mono
    have h1 : 2 ^ (collisionExp k * (m + 1)) ≤ 2 ^ (max c_fs (collisionExp k) * (u.length + 1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (le_max_right _ _) (by omega))
    have hce_ge : 8 * k ^ 2 + 50 * k + 230 ≤ max c_fs (collisionExp k) := by
      refine le_trans ?_ (le_max_right c_fs (collisionExp k))
      dsimp only [collisionExp, stageShortKeyCoeff]; nlinarith
    have h3 : (8 * k ^ 2 + 30 * k + 30) * 2 ^ m ≤ 2 ^ (max c_fs (collisionExp k) * (u.length + 1)) := by
      have hc1 := le_two_pow (8 * k ^ 2 + 30 * k + 30)
      have hmul := Nat.mul_le_mul_right (2 ^ m) hc1
      rw [← Nat.pow_add] at hmul
      refine le_trans hmul (Nat.pow_le_pow_right (by decide) ?_)
      have hstep : 8 * k ^ 2 + 30 * k + 30 + m ≤ (8 * k ^ 2 + 50 * k + 230) * (u.length + 1) := by
        have hpos : 1 ≤ u.length + 1 := Nat.succ_pos _
        have hm1 : m ≤ u.length + 1 := by omega
        have hbase : 8 * k ^ 2 + 30 * k + 30 ≤ (8 * k ^ 2 + 50 * k + 229) * (u.length + 1) :=
          le_trans (by omega) (Nat.le_mul_of_pos_right _ hpos)
        calc 8 * k ^ 2 + 30 * k + 30 + m
            ≤ (8 * k ^ 2 + 50 * k + 229) * (u.length + 1) + 1 * (u.length + 1) := by omega
          _ = (8 * k ^ 2 + 50 * k + 230) * (u.length + 1) := by ring
      exact le_trans hstep (Nat.mul_le_mul_right _ hce_ge)
    have htb0 : towerBase k 0 ≤ k + 4 := by simp [towerBase]
    have hlin : (6 * k + 14) * u.length + 60 * k + 200 + 2 * u.length + 2 * towerBase k 0 + 30 ≤
        (16 * k + 80) * (u.length + 1) + (50 * k + 200) * (u.length + 1) := by
      have h6 : (6 * k + 14) * u.length + 2 * u.length = (6 * k + 16) * u.length := by ring
      have hdist : (16 * k + 80) * (u.length + 1) + (50 * k + 200) * (u.length + 1) =
          (66 * k + 280) * u.length + (66 * k + 280) := by ring
      have hmul : (6 * k + 16) * u.length ≤ (66 * k + 280) * u.length :=
        Nat.mul_le_mul_right u.length (by omega)
      omega
    have h200 : (50 * k + 200) * (u.length + 1) ≤ 2 ^ (max c_fs (collisionExp k) * (u.length + 1)) := by
      have h1 := le_two_pow ((50 * k + 200) * (u.length + 1))
      refine le_trans h1 (Nat.pow_le_pow_right (by decide) ?_)
      exact Nat.mul_le_mul_right _ (le_trans (by omega : 50 * k + 200 ≤ 8 * k ^ 2 + 50 * k + 230) hce_ge)
    omega
  · have hfn : findStage k u.length = none := (findStage_eq_none_iff k u.length).mpr (by omega)
    have hnk_eq : notKilledPred k u = true := by simp [notKilledPred, hfn]
    rw [hnk_eq]
    have hcT : EvalAt emptyOracle (.const [true]) [u] [true] 2 := evalAt_const emptyOracle [true] [u]
    change EvalAt emptyOracle (killCheckProg k) [u] [true] (2 ^ (cKill * (u.length + 1)))
    dsimp only [killCheckProg]
    apply (evalAt_ite hge0' (by simp [hbig]; exact hcT)).mono
    have htb0 : towerBase k 0 ≤ k + 4 := by simp [towerBase]
    have hc1 : 2 * u.length + 2 * towerBase k 0 + 20 ≤ (16 * k + 80) * (u.length + 1) := by nlinarith
    omega

private def univCheckProg (codeVu : Word) (cwU ctU : Nat) : WordProg :=
  .ite (.leE (.lenE (.sndE (.var 2))) (.pow2E (repPadConstTopE cwU)))
    (simOrDefault (.const codeVu) (.pairE (.var 0) (.sndE (.var 2)))
      (.pow2E (repPadConstTopE ctU)) [false])
    (.const [false])

private theorem evalAt_univCheckProg (Vu : NDProg) (cwU ctU : Nat) (z u w : Word)
    (hz : z.length ≤ u.length) :
    EvalAt emptyOracle (univCheckProg (natToBits (encodeWordProg Vu.verifier)) cwU ctU)
      [z, u, pairWord u w]
      (if w.length ≤ 2 ^ (cwU * (z.length + 1)) then
        match evalWPFree (2 ^ (ctU * (z.length + 1))) Vu.verifier (pairWord z w) with
        | some rs => rs.val | none => [false]
      else [false])
      (3 * w.length + (4 * ((cwU + 8) ^ 2 + (ctU + 8) ^ 2) +
        (natToBits (encodeWordProg Vu.verifier)).length + 400) * (u.length + 1) +
        2 ^ (ctU * (u.length + 1))) := by
  let codeVu := natToBits (encodeWordProg Vu.verifier)
  let envZ := [z, u, pairWord u w]
  have hw2 : EvalAt emptyOracle (.sndE (.var 2)) envZ w 3 := by
    simpa [evalUnaryOp, unaryOpCost, envZ] using
      evalAt_unary (op := .sndW) (evalAt_var emptyOracle 2 envZ)
  have hlenW : EvalAt emptyOracle (.lenE (.sndE (.var 2))) envZ (natToBits w.length) (w.length + 5) := by
    simpa [evalUnaryOp] using (evalAt_unary (op := .lenNat) hw2).mono (by simp [unaryOpCost]; omega)
  have hrw := evalAt_repPad_loop (O := emptyOracle) (y := z) (rest := [u, pairWord u w])
    (evalAt_const emptyOracle (natToBits cwU) envZ)
  have hpw := evalAt_unary (op := .pow2Bits) hrw
  simp only [evalUnaryOp, unaryOpCost, repPadWord_length] at hpw
  have hcond := evalAt_binary (op := .leNat) hlenW hpw
  simp only [evalBinOp, binOpCost, bitsToNat_natToBits, bitsToNat_pow2Word, pow2Word_length] at hcond
  have hnl := natToBits_length_le w.length; have hnb_cw := natToBits_length_le cwU
  have hzu : z.length + 1 ≤ u.length + 1 := by omega
  have h1u : 1 ≤ u.length + 1 := Nat.succ_pos _
  have hcw_le : cwU * (z.length + 1) ≤ (cwU + 8) ^ 2 * (u.length + 1) :=
    le_trans (Nat.mul_le_mul_left cwU hzu) (Nat.mul_le_mul_right _ (by nlinarith : cwU ≤ (cwU + 8) ^ 2))
  have hcw_sq : cwU * ((cwU + 2) * (z.length + 1) + 12) ≤ (cwU + 8) ^ 2 * (u.length + 1) := by
    have h2 := Nat.mul_le_mul_left cwU (show (cwU + 2) * (z.length + 1) + 12 ≤ (cwU + 14) * (u.length + 1) by nlinarith)
    have h3 := Nat.mul_le_mul_right (u.length + 1) (show cwU * (cwU + 14) ≤ (cwU + 8) ^ 2 by nlinarith)
    nlinarith
  have hnb_cw2 : cwU ≤ (cwU + 8) ^ 2 * (u.length + 1) := by nlinarith
  have hcond' : EvalAt emptyOracle (.leE (.lenE (.sndE (.var 2))) (.pow2E (repPadConstTopE cwU)))
      envZ [decide (w.length ≤ 2 ^ (cwU * (z.length + 1)))]
      (2 * w.length + 4 * ((cwU + 8) ^ 2 * (u.length + 1)) + 50) := hcond.mono (by omega)
  have hpos_ct : 0 < 2 ^ (ctU * (u.length + 1)) := Nat.two_pow_pos _
  have hdist : (4 * ((cwU + 8) ^ 2 + (ctU + 8) ^ 2) + codeVu.length + 400) * (u.length + 1) =
      4 * ((cwU + 8) ^ 2 * (u.length + 1)) + 4 * ((ctU + 8) ^ 2 * (u.length + 1)) +
      codeVu.length * (u.length + 1) + 400 * (u.length + 1) := by ring
  have hcvu : codeVu.length ≤ codeVu.length * (u.length + 1) := Nat.le_mul_of_pos_right _ h1u
  by_cases hwl : w.length ≤ 2 ^ (cwU * (z.length + 1))
  · have hz0 : EvalAt emptyOracle (.var 0) envZ z 1 := evalAt_var emptyOracle 0 envZ
    have hpair := evalAt_binary (op := .pairW) hz0 hw2
    have hrt := evalAt_repPad_loop (O := emptyOracle) (y := z) (rest := [u, pairWord u w])
      (evalAt_const emptyOracle (natToBits ctU) envZ)
    have hpt := evalAt_unary (op := .pow2Bits) hrt
    simp only [evalUnaryOp, unaryOpCost, repPadWord_length] at hpt
    have hsim := evalAt_simOrDefault [false] (evalAt_const emptyOracle codeVu envZ) hpair hpt
    have hcode_dec : decodeWordProg (bitsToNat codeVu) = Vu.verifier := by simp [codeVu]
    simp only [evalBinOp, binOpCost, hcode_dec, bitsToNat_pow2Word, List.length_singleton] at hsim
    have hnb_ct := natToBits_length_le ctU
    have hpow_ct : 2 ^ (ctU * (z.length + 1)) ≤ 2 ^ (ctU * (u.length + 1)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left ctU hzu)
    have hct_sq : ctU * ((ctU + 2) * (z.length + 1) + 12) ≤ (ctU + 8) ^ 2 * (u.length + 1) := by
      have h1 := Nat.mul_le_mul_left ctU
        (show (ctU + 2) * (z.length + 1) + 12 ≤ (ctU + 14) * (u.length + 1) by nlinarith)
      have h3 := Nat.mul_le_mul_right (u.length + 1)
        (show ctU * (ctU + 14) ≤ (ctU + 8) ^ 2 by nlinarith)
      nlinarith
    have hct_lin : ctU * (z.length + 1) ≤ (ctU + 8) ^ 2 * (u.length + 1) :=
      le_trans (Nat.mul_le_mul_left ctU hzu) (Nat.mul_le_mul_right _ (by nlinarith : ctU ≤ (ctU + 8) ^ 2))
    have hnb_ct2 : ctU ≤ (ctU + 8) ^ 2 * (u.length + 1) := by nlinarith
    have hz_u2 : 2 * z.length ≤ (ctU + 8) ^ 2 * (u.length + 1) := by
      have := Nat.mul_le_mul_right (u.length + 1) (show 2 ≤ (ctU + 8) ^ 2 by nlinarith); omega
    have hite := evalAt_ite (fE := .const [false]) hcond' (by simp [hwl]; exact hsim)
    cases hres : evalWP (2 ^ (ctU * (z.length + 1))) emptyOracle Vu.verifier [pairWord z w] with
    | none =>
        simpa [univCheckProg, hwl, evalWPFree, hres, WordProg.pairE, WordProg.pow2E,
          repPadConstTopE] using hite.mono (by dsimp only [codeVu] at hdist hcvu ⊢; omega)
    | some rs =>
        simpa [univCheckProg, hwl, evalWPFree, hres, WordProg.pairE, WordProg.pow2E,
          repPadConstTopE] using hite.mono (by dsimp only [codeVu] at hdist hcvu ⊢; omega)
  · have hcF : EvalAt emptyOracle (.const [false]) envZ [false] 2 := evalAt_const emptyOracle [false] envZ
    have hite := evalAt_ite (t := simOrDefault (.const codeVu) (.pairE (.var 0) (.sndE (.var 2)))
        (.pow2E (repPadConstTopE ctU)) [false]) hcond' (by simp [hwl]; exact hcF)
    simpa [univCheckProg, hwl] using hite.mono (by dsimp only [codeVu] at hdist hcvu ⊢; omega)

/-- The `≤_{(k+1)-d}^p`-complete, non-`≤_{k-d}^p`-complete language `A_{k+1}` on `InNE` and
`InNEXP`: accepts `u` iff `u = tagCopy k j z` (`j ≤ k`), `univNE z = true`, and `u` is not in
the stage-`i` kill list `peelK k (stageRawVal k i (firstCollisionWord k i))`. -/
def completeSet (k : Nat) (u : Word) : Bool :=
  match untagCopy k u with
  | none => false
  | some (_, z) => univNE z && notKilledPred k u

/-- `completeSet k ∈ InNE` for every `k`. -/
theorem completeSet_inNE (k : Nat) : InNE (completeSet k) := by
  obtain ⟨Vu, cwU, ctU, hVu⟩ := univNE_inNE
  let codeVu := natToBits (encodeWordProg Vu.verifier)
  let ver : WordProg :=
    .letE (.fstE (.var 0))
      (.ite (hasTagCopyProgAux k (k + 1))
        (.ite (killCheckProg k) (.letE (dropConstE (k + 1) (.var 0)) (univCheckProg codeVu cwU ctU))
          (.const [false]))
        (.const [false]))
  have hof : ver.OracleFree := by
    have hdrop : ∀ d, (dropConstE d (.var 0)).OracleFree := by
      intro d; induction d with | zero => trivial | succ d ih => exact ih
    simp [ver, univCheckProg, repPadConstTopE, simOrDefault, WordProg.OracleFree,
      (hasTagCopyProgAux_wf k (k + 1)).1, (killCheckProg_wf k).1, hdrop]
  obtain ⟨c_fs, hc_fs⟩ := polyBound_le_lin_exp ((findStageFn k).bound.add (PolyBound.linear (16 * k + 80)))
  let cKill := max c_fs (collisionExp k) + 6
  let cUoh := 4 * ((cwU + 8) ^ 2 + (ctU + 8) ^ 2) + codeVu.length + 400
  obtain ⟨c_uoh, hc_uoh⟩ := polyBound_le_lin_exp (PolyBound.linear cUoh)
  let ct : Nat := max (max cKill (max cwU ctU)) c_uoh + 8
  refine ⟨⟨ver, hof⟩, cwU, ct, fun u => ?_⟩
  have hdet : ∀ w : Word, w.length ≤ 2 ^ (cwU * (u.length + 1)) →
      EvalAt emptyOracle ver [pairWord u w]
        (match untagCopy k u with
         | none => [false]
         | some (_, z) =>
             if notKilledPred k u then
               if w.length ≤ 2 ^ (cwU * (z.length + 1)) then
                 match evalWPFree (2 ^ (ctU * (z.length + 1))) Vu.verifier (pairWord z w) with
                 | some rs => rs.val | none => [false]
               else [false]
             else [false])
        (2 ^ (ct * (u.length + 1))) := fun w hw => by
    let inp := pairWord u w
    let env1 := [u, inp]
    have huE : EvalAt emptyOracle (.fstE (.var 0)) [inp] u 3 := by
      simpa [evalUnaryOp, unaryOpCost, inp] using
        evalAt_unary (op := .fstW) (evalAt_var emptyOracle 0 [inp])
    have htag : EvalAt emptyOracle (hasTagCopyProgAux k (k + 1)) env1
        [decide (∃ j < k + 1, u = tagCopy k j (u.drop (k + 1)))]
        ((k + 2) * (4 * k + 2 * u.length + 24)) :=
      evalAt_extend1 (extra := [inp]) (hasTagCopyProgAux_wf k (k + 1)).2
        (evalAt_hasTagCopyProgAux k (k + 1) le_rfl u)
    have hkill : EvalAt emptyOracle (killCheckProg k) env1 [notKilledPred k u]
        (2 ^ (cKill * (u.length + 1))) :=
      evalAt_extend1 (extra := [inp]) (killCheckProg_wf k).2
        (evalAt_killCheckProg k c_fs hc_fs u)
    let M := max (max cKill (max cwU ctU)) c_uoh * (u.length + 1)
    have h8M : 16 * 2 ^ M ≤ 2 ^ (ct * (u.length + 1)) := by
      have : 16 * 2 ^ M = 2 ^ (M + 4) := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; ring
      rw [this]; exact Nat.pow_le_pow_right (by decide) (by dsimp only [M, ct]; nlinarith)
    have hposM : 1 ≤ 2 ^ M := Nat.two_pow_pos _
    have hp_kill : 2 ^ (cKill * (u.length + 1)) ≤ 2 ^ M :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_trans (le_max_left _ _) (le_max_left _ _)))
    have hp_cw : 2 ^ (cwU * (u.length + 1)) ≤ 2 ^ M :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))
    have hp_ct : 2 ^ (ctU * (u.length + 1)) ≤ 2 ^ M :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))))
    have hp_uoh : 2 ^ (c_uoh * (u.length + 1)) ≤ 2 ^ M :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_right _ _))
    have hce_cKill : collisionExp k * (u.length + 1) ≤ cKill * (u.length + 1) :=
      Nat.mul_le_mul_right _ (le_trans (le_max_right c_fs _) (Nat.le_add_right _ 6))
    have htag_le : (k + 2) * (4 * k + 2 * u.length + 24) ≤ 2 ^ (cKill * (u.length + 1)) := by
      have h1 : (k + 2) * (4 * k + 2 * u.length + 24) ≤ collisionExp k * (u.length + 1) := by
        dsimp only [collisionExp, stageShortKeyCoeff]; nlinarith
      exact le_trans (le_trans h1 (le_two_pow _)) (Nat.pow_le_pow_right (by decide) hce_cKill)
    cases huntag : untagCopy k u with
    | none =>
        have hno : ¬ ∃ j < k + 1, u = tagCopy k j (u.drop (k + 1)) := by
          rintro ⟨j, hj, heq⟩; rw [heq, untagCopy_tagCopy (by omega : j ≤ k)] at huntag; cases huntag
        have hcF : EvalAt emptyOracle (.const [false]) env1 [false] 2 := evalAt_const emptyOracle [false] env1
        have hi := evalAt_ite (t := .ite (killCheckProg k)
            (.letE (dropConstE (k + 1) (.var 0)) (univCheckProg codeVu cwU ctU)) (.const [false]))
          htag (by simp [hno]; exact hcF)
        exact (evalAt_letE huE hi).mono (by omega)
    | some jz =>
        rcases jz with ⟨j, z⟩
        obtain ⟨hj, hu_eq⟩ := untagCopy_sound huntag
        have hz_drop : u.drop (k + 1) = z := by rw [hu_eq, tagCopy, List.drop_left' (tagPrefix_length hj)]
        have hz_le : z.length ≤ u.length := by rw [hu_eq, tagCopy_length hj]; omega
        have hex : ∃ j' < k + 1, u = tagCopy k j' (u.drop (k + 1)) :=
          ⟨j, by omega, by rw [hz_drop]; exact hu_eq⟩
        by_cases hnk : notKilledPred k u = true
        · have hzE_ev : EvalAt emptyOracle (dropConstE (k + 1) (.var 0)) env1 z (2 * k + 3) := by
            have hu0 : EvalAt emptyOracle (.var 0) env1 u 1 := evalAt_var emptyOracle 0 env1
            simpa [hz_drop] using (evalAt_dropConstE (k + 1) hu0).mono (c' := 2 * k + 3) (by omega)
          have huniv_ev := evalAt_univCheckProg Vu cwU ctU z u w hz_le
          have hletZ := evalAt_letE hzE_ev huniv_ev
          have hi2 := evalAt_ite (fE := .const [false]) hkill (by simp [hnk]; exact hletZ)
          have hi1 := evalAt_ite (fE := .const [false]) htag (by simp [hex]; exact hi2)
          have hcuoh_pow : cUoh * (u.length + 1) ≤ 2 ^ (c_uoh * (u.length + 1)) := by
            simpa [PolyBound.eval_linear] using hc_uoh u.length
          have h2k : 2 * k + 20 ≤ 2 ^ (cKill * (u.length + 1)) := by
            have : 2 * k + 20 ≤ collisionExp k * (u.length + 1) := by
              dsimp only [collisionExp, stageShortKeyCoeff]; nlinarith
            exact le_trans (le_trans this (le_two_pow _)) (Nat.pow_le_pow_right (by decide) hce_cKill)
          simpa [hnk] using (evalAt_letE huE hi1).mono (by dsimp only [cUoh, codeVu] at hcuoh_pow ⊢; omega)
        · have hnkF : notKilledPred k u = false := Bool.eq_false_iff.mpr hnk
          have hcF : EvalAt emptyOracle (.const [false]) env1 [false] 2 := evalAt_const emptyOracle [false] env1
          have hi2 := evalAt_ite (t := .letE (dropConstE (k + 1) (.var 0)) (univCheckProg codeVu cwU ctU))
            hkill (by simp [hnkF]; exact hcF)
          have hi1 := evalAt_ite (fE := .const [false]) htag (by simp [hex]; exact hi2)
          simpa [hnkF] using (evalAt_letE huE hi1).mono (by omega)
  constructor
  · intro hcs
    unfold completeSet at hcs
    cases huntag : untagCopy k u with
    | none => simp [huntag] at hcs
    | some jz =>
        rcases jz with ⟨j, z⟩
        simp only [huntag, Bool.and_eq_true] at hcs
        obtain ⟨huz, hnk⟩ := hcs
        obtain ⟨hj, hu_eq⟩ := untagCopy_sound huntag
        have hz_le : z.length ≤ u.length := by rw [hu_eq, tagCopy_length hj]; omega
        obtain ⟨w, hwz, rs, hrs, hhb⟩ := (hVu z).mp huz
        have hwu : w.length ≤ 2 ^ (cwU * (u.length + 1)) :=
          le_trans hwz (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left cwU (by omega)))
        rcases hdet w hwu with ⟨r, hr, hrv⟩
        refine ⟨w, hwu, r, hr, ?_⟩
        simp only [hrv, huntag, hnk, hwz, ↓reduceIte, hrs]; exact hhb
  · intro ⟨w, hwu, r, hr, hhb⟩
    rcases hdet w hwu with ⟨r', hr', hrv⟩
    rw [Option.some.inj (hr.symm.trans hr'), hrv] at hhb
    unfold completeSet
    cases huntag : untagCopy k u with
    | none => simp [huntag] at hhb
    | some jz =>
        rcases jz with ⟨j, z⟩
        simp only [huntag] at hhb ⊢
        cases hnk : notKilledPred k u with
        | false => simp [hnk] at hhb
        | true =>
            simp only [hnk, ↓reduceIte] at hhb
            by_cases hwz : w.length ≤ 2 ^ (cwU * (z.length + 1))
            · simp only [hwz, ↓reduceIte] at hhb
              cases hrs : evalWPFree (2 ^ (ctU * (z.length + 1))) Vu.verifier (pairWord z w) with
              | none => simp [hrs] at hhb
              | some rs =>
                  rw [hrs] at hhb
                  have huz : univNE z = true := (hVu z).mpr ⟨w, hwz, rs, hrs, hhb⟩
                  simp [huz]
            · simp [hwz] at hhb

/-! ## Section 5: Flagship Theorem 2 — Unconditional Strict Disjunctive Completeness Hierarchy -/

/-- `univNE ≤_{(k+1)-d}^p completeSet k` via the equal-length `(k + 1)`-copy generator
`tagCopiesListFn k`. -/
theorem univNE_kp1_disj_completeSet (k : Nat) :
    PolyKDisjRed (k + 1) univNE (completeSet k) := by
  refine ⟨tagCopiesListFn k, fun z => by rw [decodeWordList_tagCopiesListFn_length], fun z => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · intro hz
    let L := k + 1 + z.length
    cases hfs : findStage k L with
    | none =>
        refine ⟨tagCopy k 0 z, (mem_decodeWordList_tagCopiesListFn k z _).mpr ⟨0, Nat.zero_le k, rfl⟩, ?_⟩
        simp [completeSet, notKilledPred, untagCopy_tagCopy (Nat.zero_le k), hz,
          tagCopy_length (Nat.zero_le k), L, hfs]
    | some im =>
        rcases im with ⟨i, m⟩
        let F := peelK k (stageRawVal k i (firstCollisionWord k i))
        obtain ⟨j, hj, hnotmem⟩ := exists_tagCopy_not_mem k z F (peelK_length_le k _)
        refine ⟨tagCopy k j z, (mem_decodeWordList_tagCopiesListFn k z _).mpr ⟨j, hj, rfl⟩, ?_⟩
        have hnc : F.contains (tagCopy k j z) = false := by
          cases hc : F.contains (tagCopy k j z) with
          | false => rfl
          | true => exact False.elim (hnotmem (List.contains_iff_mem.mp hc))
        simp only [completeSet, notKilledPred, untagCopy_tagCopy hj, hz, tagCopy_length hj,
          Bool.true_and]
        rw [show k + 1 + z.length = L from rfl, hfs]
        dsimp only
        show (!F.contains (tagCopy k j z)) = true
        rw [hnc]; rfl
  · rintro ⟨w, hw, hcs⟩
    obtain ⟨j, hj, rfl⟩ := (mem_decodeWordList_tagCopiesListFn k z w).mp hw
    simp only [completeSet, untagCopy_tagCopy hj, Bool.and_eq_true] at hcs
    exact hcs.1

/-- `completeSet k` is `≤_{(k+1)-d}^p`-complete for `InNE`. -/
theorem completeSet_kp1_disj_complete_inNE (k : Nat) :
    IsCompleteFor InNE (PolyKDisjRed (k + 1)) (completeSet k) :=
  ⟨completeSet_inNE k, fun L hL =>
    polyManyOne_comp_kDisj (univNE_manyOne_complete_inNE.2 L hL) (univNE_kp1_disj_completeSet k)⟩

/-- `completeSet k` is `≤_{(k+1)-d}^p`-complete for `InNEXP`. -/
theorem completeSet_kp1_disj_complete_inNEXP (k : Nat) :
    IsCompleteFor InNEXP (PolyKDisjRed (k + 1)) (completeSet k) :=
  ⟨inNE_subset_inNEXP (completeSet_inNE k),
   (hardFor_inNE_iff_hardFor_inNEXP polyManyOne_comp_kDisj (completeSet k)).mp
     (completeSet_kp1_disj_complete_inNE k).2⟩

/-- Core diagonalization separation: `witnessLang k` is NOT `≤_{k-d}^p`-reducible to
`completeSet k` for any `k ≥ 1`. -/
theorem witnessLang_not_k_disj_to_completeSet (k : Nat) :
    ¬ PolyKDisjRed k (witnessLang k) (completeSet k) := by
  rintro ⟨q, hlen, hred⟩
  let pad := kBeatPow2 k (q.bound.c + 2) (q.bound.d + 1)
  let i := Nat.pair (encodeWordProg q.prog) pad
  let m := towerBase k i
  let n := (k + 1) * m
  have hi_unp : (Nat.unpair i).1 = encodeWordProg q.prog := by simp [i]
  have hpad_le : pad ≤ m := le_trans (Nat.right_le_pair _ _) (le_of_lt (lt_towerBase k i))
  have hdom : (q.bound.c + 2) * ((k + 1) * m + 1) ^ (q.bound.d + 1) ≤ 2 ^ m :=
    poly_le_two_pow_of_ge_kBeatPow2 hpad_le
  have hq_bud : q.bound.eval n ≤ 2 ^ m := by
    have h1 : q.bound.c * (n + 1) ^ q.bound.d ≤ (q.bound.c + 2) * (n + 1) ^ (q.bound.d + 1) := by
      rw [Nat.pow_succ]
      have hpos : 1 ≤ n + 1 := Nat.succ_pos n
      have hpow : (n + 1) ^ q.bound.d ≤ (n + 1) ^ q.bound.d * (n + 1) := Nat.le_mul_of_pos_right _ hpos
      exact Nat.mul_le_mul (by omega) hpow
    exact le_trans h1 hdom
  have hq_len_lt : q.bound.eval n + n < towerBase k (i + 1) := by
    change q.bound.eval n + n < 2 ^ m
    have hpos : 1 ≤ (n + 1) ^ q.bound.d := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hn_lt : n < (n + 1) ^ q.bound.d * (n + 1) := by nlinarith
    have h1 : q.bound.c * (n + 1) ^ q.bound.d + n < (q.bound.c + 2) * ((n + 1) ^ q.bound.d * (n + 1)) := by
      have hpow_le : (n + 1) ^ q.bound.d ≤ (n + 1) ^ q.bound.d * (n + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
      have hc_le : q.bound.c * (n + 1) ^ q.bound.d ≤ q.bound.c * ((n + 1) ^ q.bound.d * (n + 1)) :=
        Nat.mul_le_mul_left _ hpow_le
      nlinarith
    rw [← Nat.pow_succ] at h1
    exact lt_of_lt_of_le h1 hdom
  have hraw_eq : ∀ x : Word, x.length = n → stageRawVal k i x = q.fn x := fun x hx => by
    unfold stageRawVal evalWPFree
    rw [hi_unp, decodeWordProg_encodeWordProg]
    rcases q.sound x with ⟨rq, hrq, hvq⟩
    rw [hx] at hrq
    have hm_ev := evalWP_fuel_mono hq_bud hrq
    rw [hm_ev]; exact hvq
  let x₁ := firstCollisionWord k i
  obtain ⟨hx1_len, x₂, hx2_len, hx2_ne, hkey_eq⟩ := firstCollisionWord_spec k i
  have hfs_n : findStage k n = some (i, m) :=
    findStage_of_bounds (Nat.le_mul_of_pos_left m (Nat.succ_pos k)) (mul_towerBase_lt_succ k i)
  have hw1 : witnessLang k x₁ = true := by
    unfold witnessLang
    rw [hx1_len, show (k + 1) * towerBase k i = n from rfl, hfs_n]
    simp [x₁, m, n]
  have hw2 : witnessLang k x₂ = false := by
    unfold witnessLang
    rw [hx2_len, show (k + 1) * towerBase k i = n from rfl, hfs_n]
    simp [hx2_ne, m, n]
  have hred1 := hred x₁
  rw [hw1] at hred1
  obtain ⟨w, hw_mem, hw_cs⟩ := List.any_eq_true.mp hred1.symm
  have hpeel1 : peelK k (stageRawVal k i x₁) = decodeWordList (q.fn x₁) := by
    rw [hraw_eq x₁ hx1_len, peelK_eq_decodeWordList (hlen x₁)]
  have hpeel2 : peelK k (stageRawVal k i x₂) = decodeWordList (q.fn x₂) := by
    rw [hraw_eq x₂ hx2_len, peelK_eq_decodeWordList (hlen x₂)]
  have hw_len_lt : w.length < towerBase k (i + 1) := by
    have h1 : w.length ≤ (q.fn x₁).length := by
      have hmemP : w ∈ peelK k (q.fn x₁) := by rw [peelK_eq_decodeWordList (hlen x₁)]; exact hw_mem
      exact mem_peelK_length_le hmemP
    have h2 := q.length_le x₁
    rw [hx1_len] at h2
    exact lt_of_le_of_lt (le_trans h1 h2) hq_len_lt
  have hw_short : w.length < m := by
    by_contra hge
    have hge' : m ≤ w.length := by omega
    have hfs_w : findStage k w.length = some (i, m) := findStage_of_bounds hge' hw_len_lt
    unfold completeSet at hw_cs
    cases huntag : untagCopy k w with
    | none => simp [huntag] at hw_cs
    | some jz =>
        simp only [huntag, notKilledPred, hfs_w, Bool.and_eq_true, Bool.not_eq_true'] at hw_cs
        have hmem_k : w ∈ peelK k (stageRawVal k i x₁) := by rw [hpeel1]; exact hw_mem
        have hct : (peelK k (stageRawVal k i x₁)).contains w = true := List.contains_iff_mem.mpr hmem_k
        rw [hct] at hw_cs; exact Bool.false_ne_true hw_cs.2.symm
  have hw_mem2 : w ∈ decodeWordList (q.fn x₂) := by
    rw [← hpeel2]
    exact (shortKey_eq_imp_short_mem_iff hkey_eq w hw_short).mp (by rw [hpeel1]; exact hw_mem)
  have hred2 := hred x₂
  rw [hw2] at hred2
  have hany2 : (decodeWordList (q.fn x₂)).any (completeSet k) = true :=
    List.any_eq_true.mpr ⟨w, hw_mem2, hw_cs⟩
  rw [hany2] at hred2; cases hred2

/-- **Flagship Theorem 2 (`NE` Unconditional Infinite Disjunctive Completeness Hierarchy —
Buhrman–Homer–Torenvliet 1991):** For every `k ≥ 1`, there exists a language `A ∈ InNE` that is
`≤_{(k+1)-d}^p`-complete for `InNE` yet NOT `≤_{k-d}^p`-complete for `InNE`. -/
theorem bht91_ne_kp1_disj_not_k_disj (k : Nat) (_hk : 1 ≤ k) :
    ∃ A : Lang, IsCompleteFor InNE (PolyKDisjRed (k + 1)) A ∧
      ¬ IsCompleteFor InNE (PolyKDisjRed k) A :=
  ⟨completeSet k, completeSet_kp1_disj_complete_inNE k, fun h =>
    witnessLang_not_k_disj_to_completeSet k (h.2 (witnessLang k) (witnessLang_inNE k))⟩

/-- **Flagship Theorem 2 (`NEXP` Unconditional Infinite Disjunctive Completeness Hierarchy —
Buhrman–Homer–Torenvliet 1991):** For every `k ≥ 1`, there exists a language `A ∈ InNEXP` that
is `≤_{(k+1)-d}^p`-complete for `InNEXP` yet NOT `≤_{k-d}^p`-complete for `InNEXP`. -/
theorem bht91_nexp_kp1_disj_not_k_disj (k : Nat) (_hk : 1 ≤ k) :
    ∃ A : Lang, IsCompleteFor InNEXP (PolyKDisjRed (k + 1)) A ∧
      ¬ IsCompleteFor InNEXP (PolyKDisjRed k) A :=
  ⟨completeSet k, completeSet_kp1_disj_complete_inNEXP k, fun h =>
    witnessLang_not_k_disj_to_completeSet k
      (h.2 (witnessLang k) (inNE_subset_inNEXP (witnessLang_inNE k)))⟩

/-- **Flagship Corollary (`k = 1` on `NEXP`):** There exists `A ∈ InNEXP` that is
`≤_{2-d}^p`-complete (hence `≤_{2-tt}^p`-, `≤_d^p`-, `≤_{tt}^p`-, and `≤_T^p`-complete) for
`InNEXP`, yet NEITHER `≤_{1-tt}^p`-complete NOR `≤_m^p`-complete for `InNEXP`. -/
theorem bht91_nexp_manyOne_strict_lt_2disj :
    ∃ A : Lang,
      IsCompleteFor InNEXP (PolyKDisjRed 2) A ∧
      IsCompleteFor InNEXP (PolyKBttRed 2) A ∧
      IsCompleteFor InNEXP PolyDisjRed A ∧
      IsCompleteFor InNEXP PolyTTRed A ∧
      IsCompleteFor InNEXP PolyTuringRed A ∧
      ¬ IsCompleteFor InNEXP PolyOneTTRed A ∧
      ¬ IsCompleteFor InNEXP PolyManyOneRed A := by
  obtain ⟨A, h2d, hnot1d⟩ := bht91_nexp_kp1_disj_not_k_disj 1 le_rfl
  have hnotm : ¬ IsCompleteFor InNEXP PolyManyOneRed A := fun hm =>
    hnot1d ⟨hm.1, fun L hL => polyManyOneRed_to_kDisj1 (hm.2 L hL)⟩
  have hnot1tt : ¬ IsCompleteFor InNEXP PolyOneTTRed A := fun h1tt =>
    hnotm ((bht91_nexp_1tt_complete_iff_manyOne_complete A).mp h1tt)
  exact ⟨A, h2d,
    ⟨h2d.1, fun L hL => polyKDisj_to_kBtt (h2d.2 L hL)⟩,
    ⟨h2d.1, fun L hL => polyKDisj_to_disj (h2d.2 L hL)⟩,
    ⟨h2d.1, fun L hL => polyDisj_to_tt (polyKDisj_to_disj (h2d.2 L hL))⟩,
    ⟨h2d.1, fun L hL => polyTT_to_turing (polyDisj_to_tt (polyKDisj_to_disj (h2d.2 L hL)))⟩,
    hnot1tt, hnotm⟩

/-- **Flagship Corollary (`k = 1` on `NE`):** There exists `A ∈ InNE` that is
`≤_{2-d}^p`-complete (hence `≤_{2-tt}^p`-, `≤_d^p`-, `≤_{tt}^p`-, and `≤_T^p`-complete) for
`InNE`, yet NEITHER `≤_{1-tt}^p`-complete NOR `≤_m^p`-complete for `InNE`. -/
theorem bht91_ne_manyOne_strict_lt_2disj :
    ∃ A : Lang,
      IsCompleteFor InNE (PolyKDisjRed 2) A ∧
      IsCompleteFor InNE (PolyKBttRed 2) A ∧
      IsCompleteFor InNE PolyDisjRed A ∧
      IsCompleteFor InNE PolyTTRed A ∧
      IsCompleteFor InNE PolyTuringRed A ∧
      ¬ IsCompleteFor InNE PolyOneTTRed A ∧
      ¬ IsCompleteFor InNE PolyManyOneRed A := by
  obtain ⟨A, h2d, hnot1d⟩ := bht91_ne_kp1_disj_not_k_disj 1 le_rfl
  have hnotm : ¬ IsCompleteFor InNE PolyManyOneRed A := fun hm =>
    hnot1d ⟨hm.1, fun L hL => polyManyOneRed_to_kDisj1 (hm.2 L hL)⟩
  have hnot1tt : ¬ IsCompleteFor InNE PolyOneTTRed A := fun h1tt =>
    hnotm ((bht91_ne_1tt_complete_iff_manyOne_complete A).mp h1tt)
  exact ⟨A, h2d,
    ⟨h2d.1, fun L hL => polyKDisj_to_kBtt (h2d.2 L hL)⟩,
    ⟨h2d.1, fun L hL => polyKDisj_to_disj (h2d.2 L hL)⟩,
    ⟨h2d.1, fun L hL => polyDisj_to_tt (polyKDisj_to_disj (h2d.2 L hL))⟩,
    ⟨h2d.1, fun L hL => polyTT_to_turing (polyDisj_to_tt (polyKDisj_to_disj (h2d.2 L hL)))⟩,
    hnot1tt, hnotm⟩

end PNP.BHT91
