/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MultiSourceEndOfLineCore
import PNP.MultiSourceSinkAndImbalanceCore

/-!
# Multiple-Solution `End-of-Line` Equivalence (`HG18 §4.2`: `k-EoL ≡_m EoL`)

Formalizes Section 4.2 (**Theorem 3**, mixed-solutions corollary, and **Remark 3**) of
Alexandros Hollender and Paul W. Goldberg, *The Complexity of Multi-source Variants of the
End-of-Line Problem, and the Concise Mutilated Chessboard*, ECCC TR18-120
(`https://eccc.weizmann.ac.il/report/2018/120/`):

1. **Track A — Prefix-Free `GHatVertex` Codec & Exact Bit Budget (`§4.2`):**
   - `encodeGHatVertex` / `decodeGHatVertex` with lossless round-trip `decodeGHatVertex_encode`
     and exact bit-length upper bound `(k + v.layer) * n + (k + v.layer) * (k + v.layer) +
     v.layer * bitLen k` matching Hollender–Goldberg Lemma `Ĝ_k`.
2. **Track B — Layer Alternating `G̃_{k+ℓ}`, Cancellation Graph `Ĝ_k^p`, `Thm 3`, & `Rem 3`:**
   - Pure semantic layer-alternating transition `ghatSemStep` over disjoint union layers
     `0 ≤ ℓ < p` with explicit `|U| < p` and `i_ℓ > max K̄` down/up cancellation edges,
     eliminating all bad unknown-deficient endpoints except the canonical start vertex
     `(0, {ss}, [])`.
   - Pure `PV₁` compiler `glStackStepDynTerm` and `ghatEoL` with choice-free `PV₁` witness
     extraction `ghatWitExtract`, proving **`k-EoL ≡_m EoL`** (`Thm 3`), the mixed-solutions
     variant (`kEoLMixed ≡_m EoL`), and **`Remark 3`** (`k` known sources, find `k` sinks or
     `p(n)` unknown sources).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.MultipleSolutionEOLEquivCore

open PNP.PV1BoundedArithmetic PNP.KPTStudentTeacherAndT12PLS PNP.TFNPBoundedArithLattice
open PNP.MultiSourceEndOfLineCore PNP.MultiSourceSinkAndImbalanceCore

/-! ## Section 1: Prefix-Free `GHatVertex` Codec & Exact `HG18 §4.2` Bit Budget -/

/-- Structured vertex of Hollender–Goldberg's union graph `Ĝ_k^p`: layer `layer`, inner
`HG18Vertex` of arity `k + layer`, and non-decreasing copy tuple `tuple` of length `layer`. -/
structure GHatVertex where
  -- Union layer index `ℓ ∈ {0, ..., p - 1}`.
  layer : Nat
  -- Underlying alternating `G_{k+ℓ}` / `Ḡ_{k+ℓ}` state.
  inner : HG18Vertex
  -- Non-decreasing `ℓ`-tuple `(i₁, ..., i_ℓ)` identifying the copy.
  tuple : List Nat
  deriving DecidableEq

/-- Validity invariant for `GHatVertex` at layer `ℓ`, `k` known sources, and vertex upper bound. -/
def GHatVertex.Valid {ctx : Nat} (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat)
    (k : Nat) (v : GHatVertex) : Prop :=
  v.inner.Valid I ρ (k + v.layer) ∧ v.tuple.length = v.layer ∧
    v.tuple.Pairwise (· ≤ ·) ∧ ∀ i ∈ v.tuple, i < k

/-- Boundedness of every graph element inside `v.inner` below `2 ^ n`. -/
def GHatVertex.Bounded (K : Nat) (v : GHatVertex) : Prop :=
  v.inner.Bounded K

/-- Tight linear overhead bound for `encodeHG18Vertex`: when `A ≥ 2`, tag overhead is `≤ 2 * A - 2`. -/
theorem length_encodeHG18Vertex_linear_le {ctx : Nat} {I : PV1EndOfLineInstance ctx}
    {ρ : Fin ctx → Nat} (n : Nat) :
    ∀ {l : Nat} {v : HG18Vertex}, v.Valid I ρ l →
      (encodeHG18Vertex n v).length ≤ l * n + if l ≤ 1 then 0 else 2 * l - 2
  | l, .subset xs, ⟨hl, h1, _, _⟩ => by
      dsimp only [encodeHG18Vertex]; split_ifs with hle <;>
        simp only [List.length_cons, length_encodeNatListBits, hl] <;> omega
  | l, .stack ps z, ⟨hp1, hlt, _, _, hz⟩ => by
      have ih := length_encodeHG18Vertex_linear_le n hz
      simp only [encodeHG18Vertex, List.length_cons, List.length_nil, List.length_append,
        List.length_replicate, List.length_singleton, length_encodeNatListBits]
      set i := ps.length; set m := l - i
      have hmul : i * n + m * n = l * n := by rw [← Nat.add_mul, show i + m = l by omega]
      have hif : ¬ l ≤ 1 := by omega
      simp only [hif, ↓reduceIte]
      split_ifs at ih <;> omega

/-- Every `x < k` satisfies `x < 2 ^ bitLen (k - 1)`. -/
theorem lt_two_pow_bitLen_pred {k x : Nat} (hx : x < k) :
    x < 2 ^ bitLen (k - 1) :=
  Nat.lt_of_le_of_lt (Nat.le_sub_one_of_lt hx) (lt_two_pow_bitLen (k - 1))

/-- Prefix-free binary encoder for `GHatVertex` achieving the `HG18 §4.2` bit budget. -/
def encodeGHatVertex (n k : Nat) (v : GHatVertex) : List Bool :=
  List.replicate v.layer false ++ [true] ++ encodeHG18Vertex n v.inner ++
    encodeNatListBits (bitLen (k - 1)) v.tuple

/-- Exact `HG18 p. 13` bit-budget bound for valid `GHatVertex`:
`len ≤ (k + l) * n + (k + l) * (k + l) + l * bitLen k`. -/
theorem length_encodeGHatVertex_le {ctx : Nat} {I : PV1EndOfLineInstance ctx} {ρ : Fin ctx → Nat}
    (n k : Nat) (_hk : 1 ≤ k) {v : GHatVertex} (hv : v.Valid I ρ k) :
    (encodeGHatVertex n k v).length ≤
      (k + v.layer) * n + (k + v.layer) * (k + v.layer) + v.layer * bitLen k := by
  have hlin := length_encodeHG18Vertex_linear_le n hv.1
  have hbit : bitLen (k - 1) ≤ bitLen k := bitLen_mono (Nat.sub_le k 1)
  have hmulB : v.layer * bitLen (k - 1) ≤ v.layer * bitLen k := Nat.mul_le_mul_left _ hbit
  simp only [encodeGHatVertex, List.length_append, List.length_replicate, List.length_singleton,
    length_encodeNatListBits, hv.2.1]
  by_cases hA : k + v.layer ≤ 1
  · have hk1 : k = 1 := by omega
    have hl0 : v.layer = 0 := by omega
    rw [hl0, hk1] at hlin ⊢
    simp only [Nat.add_zero, Nat.one_mul, Nat.zero_mul, show (1 : Nat) ≤ 1 from Nat.le_refl 1, ↓reduceIte]
      at hlin ⊢
    omega
  · have hA2 : 2 ≤ k + v.layer := by omega
    have hquad : 3 * (k + v.layer) - 2 ≤ (k + v.layer) * (k + v.layer) := by
      by_cases hA2e : k + v.layer = 2
      · rw [hA2e]
      · have hA3 : 3 ≤ k + v.layer := by omega
        have hmul3 := Nat.mul_le_mul_right (k + v.layer) hA3
        omega
    simp only [hA, ↓reduceIte] at hlin
    omega

/-- Prefix-free decoder for `encodeGHatVertex`, returning `some v` iff the suffix is empty. -/
def decodeGHatVertex (n k : Nat) (bs : List Bool) : Option GHatVertex := do
  let (l, r1) ← readUnaryPrefix bs
  let (inner, r2) ← decodeHG18Aux n (k + l) r1
  let (tup, r3) ← decodeNatListBits (bitLen (k - 1)) l r2
  if r3.isEmpty then some ⟨l, inner, tup⟩ else none

/-- Global lossless round-trip `decodeGHatVertex n k (encodeGHatVertex n k v) = some v`. -/
theorem decodeGHatVertex_encode {ctx : Nat} {I : PV1EndOfLineInstance ctx} {ρ : Fin ctx → Nat}
    (n k : Nat) (_hk : 1 ≤ k) (v : GHatVertex) (hv : v.Valid I ρ k) (hbd : v.Bounded (2 ^ n)) :
    decodeGHatVertex n k (encodeGHatVertex n k v) = some v := by
  dsimp only [encodeGHatVertex, decodeGHatVertex]
  rw [List.append_assoc, List.append_assoc, List.singleton_append, readUnaryPrefix_replicate]
  dsimp only [Bind.bind, Option.bind]
  rw [decodeHG18Aux_encode n _ hv.1 hbd]
  dsimp only
  have htup := decodeNatListBits_append (bitLen (k - 1)) v.tuple []
    (fun i hi => lt_two_pow_bitLen_pred (hv.2.2.2 i hi))
  rw [List.append_nil] at htup
  have htup' : decodeNatListBits (bitLen (k - 1)) v.layer (encodeNatListBits (bitLen (k - 1)) v.tuple) =
      some (v.tuple, []) := by rw [← hv.2.1]; exact htup
  rw [htup']
  rfl

/-! ## Section 2: Semantic `Ĝ_k^p` Cancellation Graph & Endpoint Invariants (`§4.2`) -/

/-- Pure state representation of a node in `Ĝ_k^p` parameterized by source list `ss`. -/
structure GHatState where
  -- Disjoint union layer index `r < p`.
  layer : Nat
  -- Current stack vertex in `G_{k+r}` or `Ḡ_{k+r}`.
  v : HG18Vertex
  -- Non-decreasing `r`-tuple of elements of `ss`.
  tup : List Nat
  deriving DecidableEq

/-- Validity invariant for a `GHatState` relative to `(In, ρ, ss, p)`. -/
def GHatState.Valid {ctx : Nat} (In : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat)
    (ss : List Nat) (p : Nat) (st : GHatState) : Prop :=
  st.layer < p ∧ st.v.Valid In ρ (ss.length + st.layer) ∧ st.tup.length = st.layer ∧
    st.tup.Pairwise (· ≤ ·) ∧ ∀ i ∈ st.tup, i ∈ ss

/-- Canonical start vertex `(0, .subset ss, [])` of `Ĝ_k^p`. -/
def ghatStart (ss : List Nat) : GHatState := ⟨0, .subset ss, []⟩

/-- Complement list `K̄ = ss \ xs` preserving strict ascending order of `ss`. -/
def ghatKnownBar (ss xs : List Nat) : List Nat := ss.filter (fun s => !decide (s ∈ xs))

/-- Unknown sources `U = xs \ ss` preserving strict ascending order of `xs`. -/
def ghatUnknowns (ss xs : List Nat) : List Nat := xs.filter (fun x => !decide (x ∈ ss))

/-- Boolean check identifying bad source endpoints (`st.v = .subset xs`, all `In`-sources, `|U| < p`). -/
def ghatIsBadEnd {ctx : Nat} (In : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat)
    (ss : List Nat) (p : Nat) (st : GHatState) : Bool :=
  match st.v with
  | .subset xs =>
      xs.all (fun x => evalSharp (consEnv x ρ) (eolIsSourceForm In)) &&
        decide ((ghatUnknowns ss xs).length < p)
  | .stack _ _ => false

/-- Semantic cancellation transition for `Ĝ_k^p` (`dirSucc = true` for `Ŝ`, `false` for `P̂`). -/
def ghatSemStep (dirSucc : Bool) {ctx : Nat} (In : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat)
    (ss : List Nat) (p : Nat) (st : GHatState) : GHatState :=
  let oddLayer := st.layer % 2 == 1
  let isCancelDir := dirSucc == oddLayer
  if ghatIsBadEnd In ρ ss p st && isCancelDir then
    let xs := st.v.subsetElems
    let kbar := ghatKnownBar ss xs
    let us := ghatUnknowns ss xs
    let lastI := st.tup.reverse.head!
    if decide (1 ≤ st.layer) && (kbar.isEmpty || decide (kbar.reverse.head! < lastI)) then
      ⟨st.layer - 1, .subset (xs.filter (fun x => decide (x ≠ lastI))), st.tup.reverse.tail.reverse⟩
    else if (!decide (1 ≤ st.layer) && decide (1 ≤ us.length)) ||
        (decide (1 ≤ st.layer) && !kbar.isEmpty && decide (lastI ≤ kbar.reverse.head!)) then
      let j := kbar.reverse.head!
      ⟨st.layer + 1, .subset (sortDedupNat (j :: xs)), st.tup ++ [j]⟩
    else st
  else
    { st with v := glStepRec false (xor dirSucc oddLayer) In ρ st.v }

/-- Helper: in any non-empty strictly sorted list `L`, `L.reverse.head!` is its maximum. -/
theorem reverse_head_max_of_strictSorted : ∀ {L : List Nat}, L.Pairwise (· < ·) → L ≠ [] →
    L.reverse.head! ∈ L ∧ ∀ y ∈ L, y ≤ L.reverse.head! ∧ (y ≠ L.reverse.head! → y < L.reverse.head!)
  | [], _, hne => absurd rfl hne
  | [a], _, _ => ⟨List.mem_cons_self, fun y hy => by
      rw [List.mem_singleton.mp hy]; exact ⟨Nat.le_refl _, fun h => absurd rfl h⟩⟩
  | a :: b :: t, hpw, _ => by
      have hpw_bt : (b :: t).Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
      obtain ⟨hmem, hmax⟩ := reverse_head_max_of_strictSorted hpw_bt (List.cons_ne_nil _ _)
      have heq : (a :: b :: t).reverse.head! = (b :: t).reverse.head! := by
        cases hr : (b :: t).reverse with
        | nil => exact absurd (List.reverse_eq_nil_iff.mp hr) (List.cons_ne_nil _ _)
        | cons _ _ => simp [List.reverse_cons, hr]
      rw [heq]
      refine ⟨List.mem_cons_of_mem a hmem, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy_bt
      · have hlt : y < b := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
        have hbm := (hmax b List.mem_cons_self).1
        exact ⟨Nat.le_of_lt (Nat.lt_of_lt_of_le hlt hbm), fun _ => Nat.lt_of_lt_of_le hlt hbm⟩
      · exact hmax y hy_bt

/-- Helper: any two disjoint `Nodup` sublists cover a `Nodup` superlist's length by inclusion. -/
theorem nodup_split_filter_lengths (p : Nat → Bool) (xs : List Nat) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
      simp only [List.filter_cons, List.length_cons]
      cases hpa : p a <;> simp [hpa] <;> omega

/-- Helper: in `ghatSemStep`, `lastI ∈ xs` whenever `dropCond` triggers. -/
theorem ghatDrop_lastI_mem {ss xs tup : List Nat}
    (hpw_ss : ss.Pairwise (· < ·)) (hsub : ∀ i ∈ tup, i ∈ ss) (hne : tup ≠ [])
    (hdrop : (ghatKnownBar ss xs).isEmpty = true ∨ (ghatKnownBar ss xs).reverse.head! < tup.reverse.head!) :
    tup.reverse.head! ∈ xs := by
  set lastI := tup.reverse.head!
  have hmem_ss : lastI ∈ ss := hsub lastI (List.mem_reverse.mp (List.head!_mem_self (List.reverse_ne_nil_iff.mpr hne)))
  by_contra hnot
  have hkb_mem : lastI ∈ ghatKnownBar ss xs := List.mem_filter.mpr ⟨hmem_ss, by simp [hnot]⟩
  have hkb_ne : ghatKnownBar ss xs ≠ [] := fun he => by rw [he] at hkb_mem; cases hkb_mem
  have hkb_empty : (ghatKnownBar ss xs).isEmpty = false := List.isEmpty_eq_false_iff.mpr hkb_ne
  rw [hkb_empty] at hdrop
  rcases hdrop with hc | hlt
  · cases hc
  · have hmax : tup.reverse.head! ≤ (ghatKnownBar ss xs).reverse.head! :=
      (reverse_head_max_of_strictSorted (hpw_ss.filter _) hkb_ne).2 lastI hkb_mem |>.1
    omega

/-- Helper: filtering for `y = x` on a `Nodup` list containing `x` yields `[x]`. -/
theorem filter_eq_singleton_of_nodup : ∀ {xs : List Nat} {x : Nat},
    xs.Nodup → x ∈ xs → xs.filter (fun y => decide (y = x)) = [x]
  | [], _, _, hx => by cases hx
  | a :: t, x, hnd, hx => by
      have hat := List.nodup_cons.mp hnd
      by_cases ha : a = x
      · subst ha
        have ht0 : t.filter (fun y => decide (y = a)) = [] := List.filter_eq_nil_iff.mpr
          fun y hy => by simp [show y ≠ a from fun he => hat.1 (he ▸ hy)]
        simp [List.filter_cons, ht0]
      · have hx_t : x ∈ t := (List.mem_cons.mp hx).elim (fun h => absurd h.symm ha) id
        simp [List.filter_cons, decide_eq_false ha, filter_eq_singleton_of_nodup hat.2 hx_t]

/-- Helper: erasing an element `x ∈ xs` from a `Nodup` list drops its length by exactly `1`. -/
theorem length_filter_ne_mem {xs : List Nat} (hnd : xs.Nodup) {x : Nat} (hx : x ∈ xs) :
    (xs.filter (fun y => decide (y ≠ x))).length + 1 = xs.length := by
  have hsum := nodup_split_filter_lengths (fun y => decide (y ≠ x)) xs
  have hsgl : xs.filter (fun y => !decide (y ≠ x)) = [x] := by
    have heq_f : xs.filter (fun y => !decide (y ≠ x)) = xs.filter (fun y => decide (y = x)) :=
      list_filter_congr_mem fun y _ => by cases h : decide (y = x) <;> simp_all
    rw [heq_f]
    exact filter_eq_singleton_of_nodup hnd hx
  rw [hsgl, List.length_singleton] at hsum; omega

/-- Helper: `ghatKnownBar ss xs` is non-empty and `r + 1 < p` whenever `addCond` fires. -/
theorem ghatAdd_spec {ss xs : List Nat} {r p : Nat}
    (hpw_ss : ss.Pairwise (· < ·)) (hpw_xs : xs.Pairwise (· < ·))
    (hlen : xs.length = ss.length + r) (hrp : r < p) (hu_lt : (ghatUnknowns ss xs).length < p)
    (hadd : (r = 0 ∧ 1 ≤ (ghatUnknowns ss xs).length) ∨
      (1 ≤ r ∧ (ghatKnownBar ss xs).isEmpty = false)) :
    ghatKnownBar ss xs ≠ [] ∧ (ghatKnownBar ss xs).reverse.head! ∈ ss ∧
      (ghatKnownBar ss xs).reverse.head! ∉ xs ∧ r + 1 < p := by
  have hsplit := nodup_split_filter_lengths (fun x => decide (x ∈ ss)) xs
  have hxs_nd := List.Pairwise.imp (fun h => Nat.ne_of_lt h) hpw_xs
  have hss_nd := List.Pairwise.imp (fun h => Nat.ne_of_lt h) hpw_ss
  have hkb_ne : ghatKnownBar ss xs ≠ [] := by
    rcases hadd with ⟨rfl, hu1⟩ | ⟨_, hne_b⟩
    · have hK_lt : (xs.filter (fun x => decide (x ∈ ss))).length < ss.length := by
        change (xs.filter (fun x => decide (x ∈ ss))).length + (ghatUnknowns ss xs).length = xs.length at hsplit
        omega
      intro hnil
      have hsub : ∀ s ∈ ss, s ∈ xs.filter (fun x => decide (x ∈ ss)) := fun s hs => by
        by_cases hm : s ∈ xs
        · exact List.mem_filter.mpr ⟨hm, decide_eq_true hs⟩
        · have hf : s ∈ ghatKnownBar ss xs := List.mem_filter.mpr ⟨hs, by simp [hm]⟩
          rw [hnil] at hf; cases hf
      have := nodup_length_le_of_subset hss_nd hsub; omega
    · exact List.isEmpty_eq_false_iff.mp hne_b
  have hmax_mem := (reverse_head_max_of_strictSorted (hpw_ss.filter _) hkb_ne).1
  have hmax_fil := List.mem_filter.mp hmax_mem
  have hj_ss : (ghatKnownBar ss xs).reverse.head! ∈ ss := hmax_fil.1
  have hj_not : (ghatKnownBar ss xs).reverse.head! ∉ xs := by simpa [ghatKnownBar] using hmax_fil.2
  have hK_strict : (xs.filter (fun x => decide (x ∈ ss))).length ≤ ss.length - 1 := by
    have hsub : ∀ x ∈ xs.filter (fun x => decide (x ∈ ss)),
        x ∈ ss.erase (ghatKnownBar ss xs).reverse.head! := fun x hx => by
      refine (List.mem_erase_of_ne ?_).mpr (of_decide_eq_true (List.mem_filter.mp hx).2)
      intro he; rw [he] at hx; exact hj_not (List.mem_filter.mp hx).1
    have hle := nodup_length_le_of_subset (hxs_nd.filter _) hsub
    rwa [List.length_erase_of_mem hj_ss] at hle
  have hpos_ss : 1 ≤ ss.length := List.length_pos_of_mem hj_ss
  have hsum : (xs.filter (fun x => decide (x ∈ ss))).length + (ghatUnknowns ss xs).length = xs.length := hsplit
  exact ⟨hkb_ne, hj_ss, hj_not, by omega⟩

/-- Erasing `y ∈ ss` from `xs` leaves `ghatUnknowns ss` invariant. -/
theorem ghatUnknowns_filter_ne_eq {ss xs : List Nat} {y : Nat} (hy : y ∈ ss) :
    ghatUnknowns ss (xs.filter (fun x => decide (x ≠ y))) = ghatUnknowns ss xs := by
  dsimp only [ghatUnknowns]
  rw [List.filter_filter]
  refine list_filter_congr_mem fun x _ => ?_
  by_cases hxy : x = y
  · subst hxy; simp [hy]
  · simp [hxy]

/-- Inserting `j ∈ ss` via `sortDedupNat (j :: xs)` preserves `ghatUnknowns ss` length. -/
theorem ghatUnknowns_sortDedup_cons_eq {ss xs : List Nat} {j : Nat}
    (hj : j ∈ ss) (hpw : xs.Pairwise (· < ·)) :
    ghatUnknowns ss (sortDedupNat (j :: xs)) = ghatUnknowns ss xs := by
  refine strictSorted_eq_of_mem_iff ((pairwise_sortDedupNat _).filter _) (hpw.filter _) fun x => ?_
  simp only [ghatUnknowns, List.mem_filter, mem_sortDedupNat, List.mem_cons, Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨rfl | hx, hns⟩
    · exact absurd hj hns
    · exact ⟨hx, hns⟩
  · rintro ⟨hx, hns⟩
    exact ⟨Or.inr hx, hns⟩

/-- Dropping `lastI` establishes `ghatKnownBar` max equal to `lastI`. -/
theorem ghatKnownBar_drop_spec {ss xs : List Nat} {lastI : Nat}
    (hpw_ss : ss.Pairwise (· < ·)) (hlast_ss : lastI ∈ ss) (_hlast_xs : lastI ∈ xs)
    (hmax : (ghatKnownBar ss xs).isEmpty = true ∨ (ghatKnownBar ss xs).reverse.head! < lastI) :
    let xs' := xs.filter (fun x => decide (x ≠ lastI))
    ghatKnownBar ss xs' ≠ [] ∧ (ghatKnownBar ss xs').reverse.head! = lastI := by
  intro xs'
  have hmem' : lastI ∈ ghatKnownBar ss xs' := List.mem_filter.mpr ⟨hlast_ss, by simp [xs']⟩
  have hne' : ghatKnownBar ss xs' ≠ [] := fun he => by rw [he] at hmem'; cases hmem'
  have hspec := reverse_head_max_of_strictSorted (hpw_ss.filter _) hne'
  refine ⟨hne', Nat.le_antisymm ?_ (hspec.2 lastI hmem').1⟩
  have hfil := List.mem_filter.mp hspec.1
  by_cases he : (ghatKnownBar ss xs').reverse.head! = lastI
  · exact le_of_eq he
  · have hnot_xs : (ghatKnownBar ss xs').reverse.head! ∉ xs := fun hx =>
      (by simpa [ghatKnownBar] using hfil.2 : (ghatKnownBar ss xs').reverse.head! ∉ xs')
        (List.mem_filter.mpr ⟨hx, decide_eq_true he⟩)
    have hkb : (ghatKnownBar ss xs').reverse.head! ∈ ghatKnownBar ss xs :=
      List.mem_filter.mpr ⟨hfil.1, by simp [hnot_xs]⟩
    rcases hmax with he_b | hlt_b
    · have hne_b : ghatKnownBar ss xs ≠ [] := fun h => by rw [h] at hkb; cases hkb
      rw [List.isEmpty_eq_false_iff.mpr hne_b] at he_b; cases he_b
    · have hkb_ne : ghatKnownBar ss xs ≠ [] := fun h => by rw [h] at hkb; cases hkb
      have hle := (reverse_head_max_of_strictSorted (hpw_ss.filter _) hkb_ne).2 _ hkb |>.1
      exact Nat.le_of_lt (Nat.lt_of_le_of_lt hle hlt_b)

/-- Adding `j = (ghatKnownBar ss xs).reverse.head!` shrinks `ghatKnownBar` below `j`. -/
theorem ghatKnownBar_add_spec {ss xs : List Nat}
    (hpw_ss : ss.Pairwise (· < ·)) (hkb_ne : ghatKnownBar ss xs ≠ []) :
    let j := (ghatKnownBar ss xs).reverse.head!
    let xs' := sortDedupNat (j :: xs)
    (ghatKnownBar ss xs').isEmpty = true ∨ (ghatKnownBar ss xs').reverse.head! < j := by
  intro j xs'
  by_cases hemp : (ghatKnownBar ss xs').isEmpty = true
  · exact Or.inl hemp
  · right
    have hne' : ghatKnownBar ss xs' ≠ [] := List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hemp)
    have hspec' := reverse_head_max_of_strictSorted (hpw_ss.filter _) hne'
    have hfil := List.mem_filter.mp hspec'.1
    have hnot : (ghatKnownBar ss xs').reverse.head! ∉ xs' := by simpa [ghatKnownBar] using hfil.2
    have hne_j : (ghatKnownBar ss xs').reverse.head! ≠ j := fun he =>
      hnot (mem_sortDedupNat.mpr (List.mem_cons.mpr (Or.inl he)))
    have hkb : (ghatKnownBar ss xs').reverse.head! ∈ ghatKnownBar ss xs := by
      refine List.mem_filter.mpr ⟨hfil.1, ?_⟩
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      exact fun hx => hnot (mem_sortDedupNat.mpr (List.mem_cons_of_mem j hx))
    exact ((reverse_head_max_of_strictSorted (hpw_ss.filter _) hkb_ne).2 _ hkb).2 hne_j

/-- Non-decreasing tuple helpers for popping the last element or appending `j ≥ last`. -/
theorem pairwise_le_dropLast_and_snoc {tup : List Nat} (hpw : tup.Pairwise (· ≤ ·)) :
    (tup.reverse.tail.reverse).Pairwise (· ≤ ·) ∧
    (tup ≠ [] → tup = tup.reverse.tail.reverse ++ [tup.reverse.head!] ∧
      (tup.reverse.tail.reverse).length + 1 = tup.length ∧
      ∀ x ∈ tup.reverse.tail.reverse, x ≤ tup.reverse.head!) ∧
    (∀ j : Nat, (tup = [] ∨ tup.reverse.head! ≤ j) → (tup ++ [j]).Pairwise (· ≤ ·)) := by
  refine ⟨?_, ?_, ?_⟩
  · cases hr : tup.reverse with
    | nil => simp [List.reverse_eq_nil_iff.mp hr]
    | cons a rt =>
        have htu : tup = rt.reverse ++ [a] := by
          have := congrArg List.reverse hr; simp only [List.reverse_reverse, List.reverse_cons] at this; exact this
        rw [htu] at hpw
        exact (List.pairwise_append.mp hpw).1
  · intro hne
    cases hr : tup.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp hr) hne
    | cons a rt =>
        have htu : tup = rt.reverse ++ [a] := by
          have := congrArg List.reverse hr; simp only [List.reverse_reverse, List.reverse_cons] at this; exact this
        have hpa := List.pairwise_append.mp (htu ▸ hpw)
        refine ⟨by simp [htu], by simp [htu], fun x hx => ?_⟩
        simp only [List.tail_cons, List.head!_cons] at hx ⊢
        exact hpa.2.2 x hx a List.mem_cons_self
  · intro j hj
    rw [List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
    rw [List.mem_singleton.mp hy]
    rcases hj with rfl | hle
    · cases hx
    · have hne : tup ≠ [] := fun h => by rw [h] at hx; cases hx
      cases hr : tup.reverse with
      | nil => exact absurd (List.reverse_eq_nil_iff.mp hr) hne
      | cons a rt =>
          have htu : tup = rt.reverse ++ [a] := by
            have := congrArg List.reverse hr; simp only [List.reverse_reverse, List.reverse_cons] at this; exact this
          have hpa := List.pairwise_append.mp (htu ▸ hpw)
          have hhead : tup.reverse.head! = a := by simp [hr]
          rw [hhead] at hle
          rw [htu, List.mem_append, List.mem_singleton] at hx
          rcases hx with hxr | rfl
          · exact Nat.le_trans (hpa.2.2 x hxr a List.mem_cons_self) hle
          · exact hle

/-- Helper: active property of `xs` for `eolIsSourceForm In`. -/
theorem eolIsActive_of_isSourceForm {ctx : Nat} {In : PV1EndOfLineInstance ctx} {ρ : Fin ctx → Nat} {x : Nat}
    (hs : evalSharp (consEnv x ρ) (eolIsSourceForm In) = true) : eolIsActive In ρ x :=
  let h := (evalSharp_eolClass_iff In ρ x).1.mp hs
  ⟨h.1, Or.inr h.2.2⟩

/-- **Validity Preservation (`ghatSemStep_valid_pres`):** `ghatSemStep` preserves `GHatState.Valid`. -/
theorem ghatSemStep_valid_pres (dirSucc : Bool) {ctx : Nat} {In : PV1EndOfLineInstance ctx}
    {ρ : Fin ctx → Nat} {ss : List Nat} {p : Nat}
    (hmc : MutuallyConsistentGraph In ρ) (hpw_ss : ss.Pairwise (· < ·))
    (hsrc_ss : ∀ s ∈ ss, evalSharp (consEnv s ρ) (eolIsSourceForm In) = true)
    {st : GHatState} (hv : st.Valid In ρ ss p) :
    (ghatSemStep dirSucc In ρ ss p st).Valid In ρ ss p := by
  rcases st with ⟨r_st, v_st, tup_st⟩
  dsimp only [GHatState.Valid] at hv
  rcases hv with ⟨hrp, hv_v, hlen_t, hpw_t, hsub_t⟩
  dsimp only [ghatSemStep]
  split_ifs with hcan hdrop hadd
  · obtain ⟨xs, rfl⟩ : ∃ xs, v_st = .subset xs := by
      cases v_st <;> simp [ghatIsBadEnd] at hcan; exact ⟨_, rfl⟩
    dsimp only [HG18Vertex.subsetElems] at hdrop hcan ⊢
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hdrop hcan
    rcases hv_v with ⟨hlen_xs, h1_xs, hpw_xs, hact_xs⟩
    have hne_tup : tup_st ≠ [] := fun h => by rw [h, List.length_nil] at hlen_t; omega
    have hlast_xs := ghatDrop_lastI_mem (xs := xs) hpw_ss hsub_t hne_tup
      (hdrop.2.elim Or.inl fun h => Or.inr (of_decide_eq_true h))
    have hnd_xs := List.Pairwise.imp (fun h => Nat.ne_of_lt h) hpw_xs
    have hlen_sub := length_filter_ne_mem hnd_xs hlast_xs
    have hpt := pairwise_le_dropLast_and_snoc hpw_t
    have ht_spec := hpt.2.1 hne_tup
    have hpos_ss : 1 ≤ ss.length :=
      List.length_pos_of_mem
        (hsub_t _ (List.mem_reverse.mp (List.head!_mem_self (List.reverse_ne_nil_iff.mpr hne_tup))))
    dsimp only [GHatState.Valid]
    refine ⟨by omega, ⟨by omega, by omega,
      hpw_xs.filter _, fun x hx => hact_xs x (List.mem_filter.mp hx).1⟩, by omega, hpt.1, fun i hi => ?_⟩
    exact hsub_t i (ht_spec.1 ▸ List.mem_append_left _ hi)
  · obtain ⟨xs, rfl⟩ : ∃ xs, v_st = .subset xs := by
      cases v_st <;> simp [ghatIsBadEnd] at hcan; exact ⟨_, rfl⟩
    simp only [ghatIsBadEnd, HG18Vertex.subsetElems, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_le] at hcan hadd ⊢
    rcases hv_v with ⟨hlen_xs, h1_xs, hpw_xs, hact_xs⟩
    have hadd' : (r_st = 0 ∧ 1 ≤ (ghatUnknowns ss xs).length) ∨
        (1 ≤ r_st ∧ (ghatKnownBar ss xs).isEmpty = false) := by
      rcases hadd with ⟨h0, hu⟩ | ⟨⟨h1, hne_b⟩, _⟩
      · exact Or.inl ⟨Nat.lt_one_iff.mp h0, of_decide_eq_true hu⟩
      · exact Or.inr ⟨h1, hne_b⟩
    obtain ⟨_, hj_ss, hj_not, hr1p⟩ := ghatAdd_spec hpw_ss hpw_xs hlen_xs hrp hcan.1.2 hadd'
    set j := (ghatKnownBar ss xs).reverse.head!
    have hnd_j : (j :: xs).Nodup :=
      List.nodup_cons.mpr ⟨hj_not, List.Pairwise.imp (fun h => Nat.ne_of_lt h) hpw_xs⟩
    have hlen_j : (sortDedupNat (j :: xs)).length = ss.length + (r_st + 1) := by
      rw [length_sortDedupNat_of_nodup hnd_j, List.length_cons, hlen_xs]; omega
    have hpt := pairwise_le_dropLast_and_snoc hpw_t
    have ht_le : tup_st = [] ∨ tup_st.reverse.head! ≤ j := by
      rcases hadd with ⟨h0, _⟩ | ⟨_, hle_j⟩
      · exact Or.inl (List.length_eq_zero_iff.mp (by have := Nat.lt_one_iff.mp h0; omega))
      · exact Or.inr (of_decide_eq_true hle_j)
    have hpos_ss : 1 ≤ ss.length := List.length_pos_of_mem hj_ss
    dsimp only [GHatState.Valid]
    refine ⟨hr1p, ⟨hlen_j, by omega, pairwise_sortDedupNat _, fun x hx => ?_⟩,
      by simp [hlen_t], hpt.2.2 j ht_le, fun i hi => ?_⟩
    · rcases List.mem_cons.mp (mem_sortDedupNat.mp hx) with rfl | hmem
      · exact eolIsActive_of_isSourceForm (hsrc_ss _ hj_ss)
      · exact hact_xs x hmem
    · rcases List.mem_append.mp hi with hi_t | hi_s
      · exact hsub_t i hi_t
      · rw [List.mem_singleton.mp hi_s]; exact hj_ss
  · exact ⟨hrp, hv_v, hlen_t, hpw_t, hsub_t⟩
  · exact ⟨hrp, glStepRec_valid_pres hmc _ hv_v, hlen_t, hpw_t, hsub_t⟩

/-- **Mutual Consistency (`ghatSemStep_mutuallyConsistent`):** non-fixed `ghatSemStep` steps invert cleanly. -/
theorem ghatSemStep_mutuallyConsistent (dirSucc : Bool) {ctx : Nat} {In : PV1EndOfLineInstance ctx}
    {ρ : Fin ctx → Nat} {ss : List Nat} {p : Nat}
    (hmc : MutuallyConsistentGraph In ρ) (hpw_ss : ss.Pairwise (· < ·))
    (hsrc_ss : ∀ s ∈ ss, evalSharp (consEnv s ρ) (eolIsSourceForm In) = true)
    {st : GHatState} (hv : st.Valid In ρ ss p)
    (hne : ghatSemStep dirSucc In ρ ss p st ≠ st) :
    ghatSemStep (!dirSucc) In ρ ss p (ghatSemStep dirSucc In ρ ss p st) = st := by
  rcases st with ⟨r_st, v_st, tup_st⟩
  dsimp only [GHatState.Valid] at hv
  rcases hv with ⟨hrp, hv_v, hlen_t, hpw_t, hsub_t⟩
  dsimp only [ghatSemStep] at hne ⊢
  by_cases hcan : (ghatIsBadEnd In ρ ss p ⟨r_st, v_st, tup_st⟩ && (dirSucc == (r_st % 2 == 1))) = true
  · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hcan)] at hne ⊢
    obtain ⟨xs, rfl⟩ : ∃ xs, v_st = .subset xs := by
      cases v_st <;> simp [ghatIsBadEnd] at hcan; exact ⟨_, rfl⟩
    simp only [ghatIsBadEnd, HG18Vertex.subsetElems, Bool.and_eq_true, decide_eq_true_eq] at hcan
    rw [show (HG18Vertex.subset xs).subsetElems = xs from rfl] at hne ⊢
    rcases hv_v with ⟨hlen_xs, h1_xs, hpw_xs, hact_xs⟩
    have hnd_xs := List.Pairwise.imp (fun h => Nat.ne_of_lt h) hpw_xs
    cases hdrop : decide (1 ≤ r_st) &&
        ((ghatKnownBar ss xs).isEmpty || decide ((ghatKnownBar ss xs).reverse.head! < tup_st.reverse.head!))
    · rw [hdrop] at hne
      simp only [Bool.false_eq_true, ↓reduceIte] at hne ⊢
      cases hadd : (!decide (1 ≤ r_st) && decide (1 ≤ (ghatUnknowns ss xs).length)) ||
          (decide (1 ≤ r_st) && !(ghatKnownBar ss xs).isEmpty &&
            decide (tup_st.reverse.head! ≤ (ghatKnownBar ss xs).reverse.head!))
      · rw [hadd] at hne
        simp only [Bool.false_eq_true, ↓reduceIte] at hne; exact absurd rfl hne
      · rw [hadd] at hne
        simp only [↓reduceIte]
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          decide_eq_false_iff_not, Nat.not_le] at hadd
        have hadd' : (r_st = 0 ∧ 1 ≤ (ghatUnknowns ss xs).length) ∨
            (1 ≤ r_st ∧ (ghatKnownBar ss xs).isEmpty = false) := by
          rcases hadd with ⟨h0, hu⟩ | ⟨⟨h1, hne_b⟩, _⟩
          · exact Or.inl ⟨Nat.lt_one_iff.mp h0, hu⟩
          · exact Or.inr ⟨h1, hne_b⟩
        obtain ⟨hkb_ne, hj_ss, hj_not, _⟩ := ghatAdd_spec hpw_ss hpw_xs hlen_xs hrp hcan.1.2 hadd'
        set j := (ghatKnownBar ss xs).reverse.head!
        set xs' := sortDedupNat (j :: xs)
        set tup' := tup_st ++ [j]
        have hkbar' := ghatKnownBar_add_spec hpw_ss hkb_ne
        have hu_eq : ghatUnknowns ss xs' = ghatUnknowns ss xs := ghatUnknowns_sortDedup_cons_eq hj_ss hpw_xs
        have hbad' : ghatIsBadEnd In ρ ss p ⟨r_st + 1, .subset xs', tup'⟩ = true := by
          simp only [ghatIsBadEnd, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, hu_eq]
          refine ⟨fun x hx => ?_, hcan.1.2⟩
          rcases List.mem_cons.mp (mem_sortDedupNat.mp hx) with rfl | hmem
          · exact hsrc_ss _ hj_ss
          · exact List.all_eq_true.mp hcan.1.1 x hmem
        have hodd' : ((!dirSucc) == ((r_st + 1) % 2 == 1)) = true := by
          have hpar : (r_st + 1) % 2 = 1 - r_st % 2 := by omega
          cases dirSucc <;> cases hm : r_st % 2 == 1 <;> simp_all
        have hcan' : (ghatIsBadEnd In ρ ss p ⟨r_st + 1, .subset xs', tup'⟩ &&
            ((!dirSucc) == ((r_st + 1) % 2 == 1))) = true := by simp [hbad', hodd']
        have hhead' : tup'.reverse.head! = j := by simp [tup', List.reverse_append]
        have htail' : tup'.reverse.tail.reverse = tup_st := by simp [tup', List.reverse_append]
        have hdrop' : (decide (1 ≤ r_st + 1) && ((ghatKnownBar ss xs').isEmpty ||
            decide ((ghatKnownBar ss xs').reverse.head! < tup'.reverse.head!))) = true := by
          simp only [hhead', Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
          exact ⟨by omega, hkbar'.elim Or.inl fun h => Or.inr h⟩
        rw [show (HG18Vertex.subset xs').subsetElems = xs' from rfl]
        rw [hcan']; simp only [↓reduceIte]
        rw [hdrop']; simp only [↓reduceIte, hhead', htail']
        have hxs_eq : xs'.filter (fun x => decide (x ≠ j)) = xs := by
          refine strictSorted_eq_of_mem_iff ((pairwise_sortDedupNat _).filter _) hpw_xs fun x => ?_
          simp only [xs', List.mem_filter, mem_sortDedupNat, List.mem_cons, decide_eq_true_eq]
          exact ⟨fun ⟨hx, hne_j⟩ => hx.elim (fun h => absurd h hne_j) id,
            fun hx => ⟨Or.inr hx, fun he => hj_not (he ▸ hx)⟩⟩
        rw [hxs_eq, show r_st + 1 - 1 = r_st from by omega]
    · rw [hdrop] at hne
      simp only [↓reduceIte]
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hdrop
      set lastI := tup_st.reverse.head!
      set tup' := tup_st.reverse.tail.reverse
      set xs' := xs.filter (fun x => decide (x ≠ lastI))
      have hne_tup : tup_st ≠ [] := fun h => by rw [h, List.length_nil] at hlen_t; omega
      have hlast_xs := ghatDrop_lastI_mem (xs := xs) hpw_ss hsub_t hne_tup hdrop.2
      have hlast_ss : lastI ∈ ss :=
        hsub_t lastI (List.mem_reverse.mp (List.head!_mem_self (List.reverse_ne_nil_iff.mpr hne_tup)))
      have hkbar' := ghatKnownBar_drop_spec hpw_ss hlast_ss hlast_xs hdrop.2
      have hkbar_hd : (ghatKnownBar ss xs').reverse.head! = lastI := hkbar'.2
      have hu_eq : ghatUnknowns ss xs' = ghatUnknowns ss xs := ghatUnknowns_filter_ne_eq hlast_ss
      have hbad' : ghatIsBadEnd In ρ ss p ⟨r_st - 1, .subset xs', tup'⟩ = true := by
        simp only [ghatIsBadEnd, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, hu_eq]
        exact ⟨fun x hx => List.all_eq_true.mp hcan.1.1 x (List.mem_filter.mp hx).1, hcan.1.2⟩
      have hodd' : ((!dirSucc) == ((r_st - 1) % 2 == 1)) = true := by
        have hpar : (r_st - 1) % 2 = 1 - r_st % 2 := by omega
        cases dirSucc <;> cases hm : r_st % 2 == 1 <;> simp_all
      have hpt := pairwise_le_dropLast_and_snoc hpw_t
      have ht_spec := hpt.2.1 hne_tup
      have hcan' : (ghatIsBadEnd In ρ ss p ⟨r_st - 1, .subset xs', tup'⟩ &&
          ((!dirSucc) == ((r_st - 1) % 2 == 1))) = true := by simp [hbad', hodd']
      have hkbar_ne' : (ghatKnownBar ss xs').isEmpty = false := List.isEmpty_eq_false_iff.mpr hkbar'.1
      have hdrop' : (decide (1 ≤ r_st - 1) && ((ghatKnownBar ss xs').isEmpty ||
          decide ((ghatKnownBar ss xs').reverse.head! < tup'.reverse.head!))) = false := by
        cases h0 : r_st - 1
        · simp
        · have ht_ne' : tup' ≠ [] := fun h => by
            have hl := ht_spec.2.1
            change tup'.length + 1 = tup_st.length at hl
            rw [h, List.length_nil] at hl; omega
          have hhead_le : tup'.reverse.head! ≤ lastI := ht_spec.2.2 tup'.reverse.head!
            (List.mem_reverse.mp (List.head!_mem_self (List.reverse_ne_nil_iff.mpr ht_ne')))
          simp only [hkbar_ne', hkbar_hd, Bool.false_or, Bool.and_eq_false_iff,
            decide_eq_false_iff_not, Nat.not_lt]
          exact Or.inr hhead_le
      have hadd' : ((!decide (1 ≤ r_st - 1) && decide (1 ≤ (ghatUnknowns ss xs').length)) ||
          (decide (1 ≤ r_st - 1) && !(ghatKnownBar ss xs').isEmpty &&
            decide (tup'.reverse.head! ≤ (ghatKnownBar ss xs').reverse.head!))) = true := by
        cases h0 : r_st - 1
        · have hxs'_len : xs'.length = ss.length := by
            have := length_filter_ne_mem hnd_xs hlast_xs
            dsimp only [xs', lastI] at *
            omega
          have hu_pos : 1 ≤ (ghatUnknowns ss xs').length := by
            have hsp := nodup_split_filter_lengths (fun x => decide (x ∈ ss)) xs'
            have hK_le : (xs'.filter (fun x => decide (x ∈ ss))).length ≤ ss.length - 1 := by
              have hsub : ∀ x ∈ xs'.filter (fun x => decide (x ∈ ss)), x ∈ ss.erase lastI := fun x hx =>
                (List.mem_erase_of_ne fun he => by
                  have := List.mem_filter.mp (he ▸ (List.mem_filter.mp hx).1); simp [xs'] at this).mpr
                  (of_decide_eq_true (List.mem_filter.mp hx).2)
              have := nodup_length_le_of_subset ((hnd_xs.filter _).filter _) hsub
              rwa [List.length_erase_of_mem hlast_ss] at this
            have hpos_ss : 1 ≤ ss.length := List.length_pos_of_mem hlast_ss
            change (xs'.filter (fun x => decide (x ∈ ss))).length + (ghatUnknowns ss xs').length = xs'.length at hsp
            omega
          simp [hu_pos]
        · rename_i n_prev
          have ht_ne' : tup' ≠ [] := fun h => by
            have hl := ht_spec.2.1
            change tup'.length + 1 = tup_st.length at hl
            rw [h, List.length_nil] at hl; omega
          have hhead_le : tup'.reverse.head! ≤ lastI := ht_spec.2.2 tup'.reverse.head!
            (List.mem_reverse.mp (List.head!_mem_self (List.reverse_ne_nil_iff.mpr ht_ne')))
          simp [hkbar_ne', hkbar_hd, hhead_le, show 1 ≤ n_prev + 1 from by omega]
      rw [show (HG18Vertex.subset xs').subsetElems = xs' from rfl]
      rw [hcan']; simp only [↓reduceIte]
      rw [hdrop']; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hadd']; simp only [↓reduceIte, hkbar_hd]
      have hxs_eq : sortDedupNat (lastI :: xs') = xs := by
        refine strictSorted_eq_of_mem_iff (pairwise_sortDedupNat _) hpw_xs fun x => ?_
        simp only [xs', mem_sortDedupNat, List.mem_cons, List.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => h.elim (fun h1 => h1 ▸ hlast_xs) And.left,
          fun hx => if he : x = lastI then Or.inl he else Or.inr ⟨hx, he⟩⟩
      rw [hxs_eq, ← ht_spec.1, show r_st - 1 + 1 = r_st from by omega]
  · rw [ite_eq_right_iff.mpr fun hc => False.elim (hcan hc)] at hne ⊢
    let d := xor dirSucc (r_st % 2 == 1)
    let v' := glStepRec false d In ρ v_st
    have hv_ne : v' ≠ v_st := fun he => hne (by change GHatState.mk r_st v' tup_st = ⟨r_st, v_st, tup_st⟩; rw [he])
    have hinv_v := glStepRec_mutuallyConsistent hmc d hv_v hv_ne
    have hnot_can : (ghatIsBadEnd In ρ ss p ⟨r_st, v', tup_st⟩ &&
        ((!dirSucc) == (r_st % 2 == 1))) = false := by
      cases hb : ghatIsBadEnd In ρ ss p ⟨r_st, v', tup_st⟩
      · rfl
      · cases hd : (!dirSucc) == (r_st % 2 == 1)
        · simp [hb, hd]
        · exfalso
          have hd_false : !d = false := by
            rcases Nat.mod_two_eq_zero_or_one r_st with hm | hm <;> cases dirSucc <;>
              simp [d, hm] at hd ⊢
          obtain ⟨xs', hx'⟩ : ∃ xs', v' = .subset xs' := by
            cases hv' : v' <;> simp [ghatIsBadEnd, hv'] at hb; exact ⟨_, rfl⟩
          have hv'_val : v'.Valid In ρ (ss.length + r_st) := glStepRec_valid_pres hmc d hv_v
          rw [hx'] at hv'_val
          have hinv_v' : glStepRec false false In ρ (.subset xs') = v_st := by
            dsimp only [v'] at hx'
            cases hd_val : d <;> rw [hd_val] at hinv_v hd_false hx'
            · cases hd_false
            · rw [hx'] at hinv_v; exact hinv_v
          have hsub := (glStepRec_subset_endpoint_iff hmc hv'_val).1.mpr (by
            simp only [ghatIsBadEnd, hx', Bool.and_eq_true, List.all_eq_true] at hb
            exact hb.1)
          rw [hinv_v'] at hsub
          exact hv_ne (hx' ▸ hsub.1.symm)
    rw [ite_eq_right_iff.mpr fun hc => by rw [hnot_can] at hc; cases hc]
    have hpar_flip : xor (!dirSucc) (r_st % 2 == 1) = !d := by
      rcases Nat.mod_two_eq_zero_or_one r_st with hm | hm <;> cases dirSucc <;> simp [d, hm]
    change GHatState.mk r_st (glStepRec false (xor (!dirSucc) (r_st % 2 == 1)) In ρ v') tup_st = _
    rw [hpar_flip, hinv_v]

/-- **Endpoint Specification (`ghatSemStep_endpoint_spec`):**
every fixed-end non-start endpoint of `ghatSemStep` yields `≥ |ss|` sinks or `≥ p` unknown sources. -/
theorem ghatSemStep_endpoint_spec (dirSucc : Bool) {ctx : Nat} {In : PV1EndOfLineInstance ctx}
    {ρ : Fin ctx → Nat} {ss : List Nat} {p : Nat}
    (hmc : MutuallyConsistentGraph In ρ) (hpw_ss : ss.Pairwise (· < ·)) (_hne_ss : ss ≠ [])
    {st : GHatState} (hv : st.Valid In ρ ss p)
    (hfix : ghatSemStep dirSucc In ρ ss p st = st)
    (hstep : ghatSemStep (!dirSucc) In ρ ss p st ≠ st) :
    ∃ xs : List Nat, st.v = .subset xs ∧
      ((dirSucc = false ∧ st = ghatStart ss) ∨
       (∀ x ∈ xs, evalSharp (consEnv x ρ) (eolIsSinkForm In) = true) ∨
       ((∀ x ∈ xs, evalSharp (consEnv x ρ) (eolIsSourceForm In) = true) ∧
         p ≤ (ghatUnknowns ss xs).length)) := by
  rcases st with ⟨r_st, v_st, tup_st⟩
  dsimp only [GHatState.Valid] at hv
  rcases hv with ⟨hrp, hv_v, hlen_t, hpw_t, hsub_t⟩
  dsimp only [ghatSemStep] at hfix hstep
  by_cases hcan1 : (ghatIsBadEnd In ρ ss p ⟨r_st, v_st, tup_st⟩ && (dirSucc == (r_st % 2 == 1))) = true
  · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hcan1)] at hfix
    have hno_drop : (decide (1 ≤ r_st) &&
        ((ghatKnownBar ss v_st.subsetElems).isEmpty ||
          decide ((ghatKnownBar ss v_st.subsetElems).reverse.head! < tup_st.reverse.head!))) = false := by
      cases hd : decide (1 ≤ r_st) &&
          ((ghatKnownBar ss v_st.subsetElems).isEmpty ||
            decide ((ghatKnownBar ss v_st.subsetElems).reverse.head! < tup_st.reverse.head!))
      · rfl
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hd)] at hfix
        have hst_l : r_st - 1 = r_st := congrArg GHatState.layer hfix
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hd; omega
    have hno_add : ((!decide (1 ≤ r_st) && decide (1 ≤ (ghatUnknowns ss v_st.subsetElems).length)) ||
        (decide (1 ≤ r_st) && !(ghatKnownBar ss v_st.subsetElems).isEmpty &&
          decide (tup_st.reverse.head! ≤ (ghatKnownBar ss v_st.subsetElems).reverse.head!))) = false := by
      cases ha : (!decide (1 ≤ r_st) && decide (1 ≤ (ghatUnknowns ss v_st.subsetElems).length)) ||
          (decide (1 ≤ r_st) && !(ghatKnownBar ss v_st.subsetElems).isEmpty &&
            decide (tup_st.reverse.head! ≤ (ghatKnownBar ss v_st.subsetElems).reverse.head!))
      · rfl
      · rw [ite_eq_right_iff.mpr fun hc => by rw [hno_drop] at hc; cases hc] at hfix
        rw [ite_eq_left_iff.mpr fun hn => False.elim (hn ha)] at hfix
        have hst_l : r_st + 1 = r_st := congrArg GHatState.layer hfix; omega
    obtain ⟨xs, rfl⟩ : ∃ xs, v_st = .subset xs := by
      cases v_st <;> simp [ghatIsBadEnd] at hcan1; exact ⟨_, rfl⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, Ne,
      decide_eq_true_eq, decide_eq_false_iff_not, not_or, not_and, not_lt, not_le, HG18Vertex.subsetElems]
      at hno_drop hno_add
    have hl0 : r_st = 0 := by
      by_contra hne0
      have h1l : 1 ≤ r_st := Nat.pos_of_ne_zero hne0
      by_cases hemp : (ghatKnownBar ss xs).isEmpty = true
      · exact (hno_drop h1l).1 hemp
      · have hle : tup_st.reverse.head! ≤ (ghatKnownBar ss xs).reverse.head! :=
          Nat.le_of_not_lt fun hc => (hno_drop h1l).2 (decide_eq_true hc)
        exact (hno_add.2 ⟨h1l, hemp⟩) (decide_eq_true hle)
    have hu0 : (ghatUnknowns ss xs).length = 0 := by
      have hu_not := hno_add.1 (by omega)
      exact Nat.eq_zero_of_not_pos fun hpos => hu_not (decide_eq_true hpos)
    have htup0 : tup_st = [] := List.length_eq_zero_iff.mp (by omega)
    have hdir0 : dirSucc = false := by
      rcases Nat.mod_two_eq_zero_or_one r_st with hm | hm <;> cases dirSucc <;> simp_all
    have hxs_eq : xs = ss := by
      rcases hv_v with ⟨hlen_xs, _, hpw_xs, _⟩
      have hss_sub : ∀ x ∈ xs, x ∈ ss := fun x hx => by
        by_contra hns
        have hmem_u : x ∈ ghatUnknowns ss xs := List.mem_filter.mpr ⟨hx, by simp [hns]⟩
        rw [List.eq_nil_of_length_eq_zero hu0] at hmem_u; cases hmem_u
      exact strictSorted_eq_of_mem_iff hpw_xs hpw_ss fun x => ⟨hss_sub x, fun hx => by
        by_contra hnx
        have hnd_xs := List.Pairwise.imp (fun h => Nat.ne_of_lt h) hpw_xs
        have := nodup_length_le_of_subset (L₂ := ss.erase x) hnd_xs fun y hy => by
          refine (List.mem_erase_of_ne ?_).mpr (hss_sub y hy)
          intro he; rw [he] at hy; exact hnx hy
        rw [List.length_erase_of_mem hx] at this; have := List.length_pos_of_mem hx; omega⟩
    refine ⟨xs, rfl, Or.inl ⟨hdir0, ?_⟩⟩
    dsimp only [ghatStart]; rw [hl0, htup0, hxs_eq]
  · rw [ite_eq_right_iff.mpr fun hc => False.elim (hcan1 hc)] at hfix
    let d := xor dirSucc (r_st % 2 == 1)
    have hv_fix : glStepRec false d In ρ v_st = v_st := congrArg GHatState.v hfix
    have hcan2 : (ghatIsBadEnd In ρ ss p ⟨r_st, v_st, tup_st⟩ && ((!dirSucc) == (r_st % 2 == 1))) = false := by
      cases hb : ghatIsBadEnd In ρ ss p ⟨r_st, v_st, tup_st⟩
      · rfl
      · cases hd2 : (!dirSucc) == (r_st % 2 == 1)
        · simp [hb, hd2]
        · exfalso
          obtain ⟨xs, rfl⟩ : ∃ xs, v_st = .subset xs := by
            cases v_st <;> simp [ghatIsBadEnd] at hb; exact ⟨_, rfl⟩
          have hd_true : d = true := by
            rcases Nat.mod_two_eq_zero_or_one r_st with hm | hm <;> cases dirSucc <;> simp [d, hm] at hd2 ⊢
          rw [hd_true] at hv_fix
          have hns_sink := (glStepRec_subset_endpoint_iff hmc hv_v).1.mpr (by
            simp only [ghatIsBadEnd, Bool.and_eq_true, List.all_eq_true] at hb; exact hb.1)
          exact hns_sink.2 hv_fix
    rw [ite_eq_right_iff.mpr fun hc => by rw [hcan2] at hc; cases hc] at hstep
    have hpar2 : xor (!dirSucc) (r_st % 2 == 1) = !d := by
      rcases Nat.mod_two_eq_zero_or_one r_st with hm | hm <;> cases dirSucc <;> simp [d, hm]
    have hv_ne : glStepRec false (!d) In ρ v_st ≠ v_st := fun he =>
      hstep (by simp only [d] at he ⊢; rw [hpar2, he])
    obtain ⟨xs, rfl⟩ := glStepRec_endpoint_exists_subset In ρ d hv_fix hv_ne
    have hss_vs := glStepRec_subset_endpoint_iff hmc hv_v
    refine ⟨xs, rfl, Or.inr ?_⟩
    cases hd : d
    · rw [hd] at hv_fix hv_ne
      exact Or.inr ⟨hss_vs.1.mp ⟨hv_fix, hv_ne⟩, by
        by_contra hlt
        simp only [not_le] at hlt
        have hb : ghatIsBadEnd In ρ ss p ⟨r_st, .subset xs, tup_st⟩ = true := by
          simp only [ghatIsBadEnd, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
          exact ⟨hss_vs.1.mp ⟨hv_fix, hv_ne⟩, hlt⟩
        have hdd : (dirSucc == (r_st % 2 == 1)) = true := by
          rcases Nat.mod_two_eq_zero_or_one r_st with hm | hm <;> cases dirSucc <;> simp [d, hm] at hd ⊢
        exact absurd (by simp [hb, hdd]) hcan1⟩
    · rw [hd] at hv_fix hv_ne
      exact Or.inl (hss_vs.2.mp ⟨hv_fix, hv_ne⟩)

/-- Canonical `ghatStart ss` is a true source of `ghatSemStep` whenever all `ss` are sources and `1 ≤ p`. -/
theorem ghatStart_isSource {ctx : Nat} {In : PV1EndOfLineInstance ctx} {ρ : Fin ctx → Nat}
    {ss : List Nat} {p : Nat} (hmc : MutuallyConsistentGraph In ρ) (hpw_ss : ss.Pairwise (· < ·))
    (hne_ss : ss ≠ []) (hp1 : 1 ≤ p)
    (hsrc_ss : ∀ s ∈ ss, evalSharp (consEnv s ρ) (eolIsSourceForm In) = true) :
    ghatSemStep false In ρ ss p (ghatStart ss) = ghatStart ss ∧
    ghatSemStep true In ρ ss p (ghatStart ss) ≠ ghatStart ss := by
  have hu0 : ghatUnknowns ss ss = [] := List.filter_eq_nil_iff.mpr fun s hs => by simp [hs]
  have hbad : ghatIsBadEnd In ρ ss p (ghatStart ss) = true := by
    simp only [ghatIsBadEnd, ghatStart, hu0, List.length_nil, List.all_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨hsrc_ss, hp1⟩
  have hv_st : (HG18Vertex.subset ss).Valid In ρ ss.length :=
    ⟨rfl, List.length_pos_of_ne_nil hne_ss, hpw_ss, fun s hs => eolIsActive_of_isSourceForm (hsrc_ss s hs)⟩
  dsimp only [ghatStart] at hbad
  refine ⟨?_, ?_⟩
  · dsimp only [ghatSemStep, ghatStart]
    rw [hbad]
    simp only [HG18Vertex.subsetElems, hu0, List.length_nil]
    rfl
  · intro heq
    dsimp only [ghatSemStep, ghatStart] at heq
    rw [hbad, show (true == ((0 : Nat) % 2 == 1)) = false from rfl, Bool.and_false,
      show (0 % 2 == 1) = false from rfl, Bool.xor_false] at heq
    simp only [Bool.false_eq_true, ↓reduceIte] at heq
    have hneq := (glStepRec_subset_endpoint_iff hmc hv_st).1.mpr hsrc_ss |>.2
    exact hneq (congrArg GHatState.v heq)

/-! ## Section 3: Pure `PV₁` Compiler for `Ĝ_k^p` (`ghatEoL`) & Witness Extraction -/

/-- Bit-length never exceeds value: `bitLen x ≤ x`. -/
theorem bitLen_le_self : ∀ x : Nat, bitLen x ≤ x := fun x => by
  induction x using Nat.strongRecOn with
  | ind x ih =>
      cases x with
      | zero => simp [bitLen_zero]
      | succ m =>
          rw [bitLen_pos (Nat.succ_ne_zero m), show m.succ / 2 = (m + 1) / 2 from rfl]
          have := ih ((m + 1) / 2) (by omega)
          omega

/-- Any element `x` of `xs` satisfies `bitLen x ≤ bitLen (encSeq xs)`. -/
theorem bitLen_le_bitLen_encSeq_of_mem : ∀ {x : Nat} {xs : List Nat},
    x ∈ xs → bitLen x ≤ bitLen (encSeq xs)
  | _, [], hx => by cases hx
  | _, a :: rest, hx => by
      simp only [encSeq, bitLen_seqConsNat]
      rcases List.mem_cons.mp hx with rfl | hr
      · omega
      · have := bitLen_le_bitLen_encSeq_of_mem hr; omega

/-- Any `x` with `bitLen x ≤ B` satisfies `x ≤ onesWord B`. -/
theorem le_onesWord_of_bitLen_le {x B : Nat} (h : bitLen x ≤ B) : x ≤ onesWord B := by
  have hlt := lt_two_pow_bitLen x
  have hpow : 2 ^ bitLen x ≤ 2 ^ B := Nat.pow_le_pow_right (by omega : 0 < 2) h
  unfold onesWord; omega

/-- Pure `PV₁` odd-parity sharply bounded formula `eval t % 2 == 1`. -/
def isOddForm {ctx : Nat} (t : PV1Term false ctx) : PV1SharpFormula ctx :=
  .neg (.eq t (s0Term (halfTerm t)))

/-- Evaluation of `isOddForm t` equals `decide (evalTermPure ρ t % 2 = 1)`. -/
@[simp] theorem evalSharp_isOddForm_iff {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    evalSharp ρ (isOddForm t) = (evalTermPure ρ t % 2 == 1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [isOddForm, evalSharp, Bool.not_eq_true', Bool.eq_false_iff, Ne, decide_eq_true_eq,
    evalTermPure_s0Term, evalTermPure_halfTerm, beq_iff_eq]
  omega

/-- Pure `PV₁` non-decreasing sequence predicate `xs.Pairwise (· ≤ ·)` over `encSeq xs`. -/
def seqIsNonDecrForm {ctx : Nat} (s : PV1Term false ctx) : PV1SharpFormula ctx :=
  let bd := pairBoundTerm oneTerm (onesLenTerm s)
  let bd2 : PV1Term false (ctx + 2) := bd.rename (fun i => i.succ.succ)
  let okPrev := fstTerm (.var 1)
  let valPrev := sndTerm (.var 1)
  let newOk := condSharp (.conj (.eq okPrev oneTerm) (.le valPrev (.var 0))) oneTerm zeroTerm
  let step := minTerm (pairTerm newOk (.var 0)) bd2
  let init := pairTerm oneTerm zeroTerm
  .conj (isEncSeqForm s) (.eq (fstTerm (seqFoldTerm s init step bd)) oneTerm)

/-- Helper tracking the `(ok, prev)` non-decreasing scan on `List Nat`. -/
def nonDecrScan : List Nat → Bool × Nat → Bool × Nat
  | [], st => st
  | a :: rest, (ok, prev) => nonDecrScan rest (ok && decide (prev ≤ a), a)

/-- Characterization of `nonDecrScan`: stays `false` once violated, otherwise checks `Pairwise (· ≤ ·)`. -/
theorem nonDecrScan_spec : ∀ (ys : List Nat) (ok : Bool) (prev : Nat),
    (ok = false → (nonDecrScan ys (ok, prev)).1 = false) ∧
    (ok = true → ((nonDecrScan ys (ok, prev)).1 = true ↔ ys.Pairwise (· ≤ ·) ∧ ∀ y ∈ ys, prev ≤ y))
  | [], ok, prev => ⟨fun h => h, fun h => by simp [nonDecrScan, h]⟩
  | a :: rest, ok, prev => by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · subst h; exact (nonDecrScan_spec rest false a).1 rfl
      · subst h
        simp only [nonDecrScan, Bool.true_and, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
        by_cases hpa : prev ≤ a
        · rw [decide_eq_true hpa, (nonDecrScan_spec rest true a).2 rfl]
          constructor
          · rintro ⟨hpw, hall⟩; exact ⟨⟨hall, hpw⟩, hpa, fun y hy => Nat.le_trans hpa (hall y hy)⟩
          · rintro ⟨⟨hall, hpw⟩, _, _⟩; exact ⟨hpw, hall⟩
        · rw [decide_eq_false hpa]
          constructor
          · intro hc; rw [(nonDecrScan_spec rest false a).1 rfl] at hc; cases hc
          · rintro ⟨_, hbad, _⟩; exact absurd hbad hpa

/-- Evaluation of `seqIsNonDecrForm s` on `encSeq xs` matches `xs.Pairwise (· ≤ ·)`. -/
theorem evalSharp_seqIsNonDecrForm_iff {ctx : Nat} (ρ : Fin ctx → Nat) (s : PV1Term false ctx)
    (xs : List Nat) (hxs : evalTermPure ρ s = encSeq xs) :
    evalSharp ρ (seqIsNonDecrForm s) = true ↔ xs.Pairwise (· ≤ ·) := by
  let bd := pairBoundTerm oneTerm (onesLenTerm s)
  let bdVal := evalTermPure ρ bd
  let bd2 : PV1Term false (ctx + 2) := bd.rename (fun i => i.succ.succ)
  let step := minTerm (pairTerm (condSharp (.conj (.eq (fstTerm (.var 1)) oneTerm)
    (.le (sndTerm (.var 1)) (.var 0))) oneTerm zeroTerm) (.var 0)) bd2
  let init : PV1Term false ctx := pairTerm oneTerm zeroTerm
  have hinit_le : evalTermPure ρ init ≤ bdVal := by
    simp only [init, evalTermPure_pairTerm, evalTermPure_oneTerm, evalTermPure_zeroTerm]
    exact pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ oneTerm (onesLenTerm s)
      (by rw [evalTerm_oneTerm]) (Nat.zero_le _)
  have hstep_le : ∀ a p, p ≤ bdVal → evalTermPure (consEnv a (consEnv p ρ)) step ≤ bdVal := fun a p _ => by
    have hbd2 : evalTermPure (consEnv a (consEnv p ρ)) bd2 = bdVal := by rw [evalTermPure_rename]; rfl
    simp only [step, evalTermPure_minTerm, hbd2]
    exact Nat.min_le_right _ _
  have hfold := evalTermPure_seqFoldTerm ρ s xs hxs init step bd bdVal rfl hinit_le hstep_le
  have hstep_eq : ∀ a : Nat, a ∈ xs → ∀ ok : Bool, ∀ prev : Nat,
      evalTermPure (consEnv a (consEnv (pairNat (if ok then 1 else 0) prev) ρ)) step =
        pairNat (if ok && decide (prev ≤ a) then 1 else 0) a := fun a ha ok prev => by
    have hbd2 : evalTermPure (consEnv a (consEnv (pairNat (if ok then 1 else 0) prev) ρ)) bd2 = bdVal := by
      rw [evalTermPure_rename]; rfl
    have ha_bd : a ≤ evalTermPure ρ (onesLenTerm s) := by
      rw [evalTermPure_onesLenTerm, hxs]
      exact le_onesWord_of_bitLen_le (bitLen_le_bitLen_encSeq_of_mem ha)
    have hp_le : pairNat (if ok && decide (prev ≤ a) then 1 else 0) a ≤ bdVal :=
      pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ oneTerm (onesLenTerm s)
        (by rw [evalTerm_oneTerm]; cases ok <;> cases decide (prev ≤ a) <;> simp) ha_bd
    have hnewOk : evalTermPure (consEnv a (consEnv (pairNat (if ok then 1 else 0) prev) ρ))
        (condSharp (.conj (.eq (fstTerm (.var 1)) oneTerm) (.le (sndTerm (.var 1)) (.var 0)))
          oneTerm zeroTerm) = if ok && decide (prev ≤ a) then 1 else 0 := by
      simp only [evalTermPure_condSharp, evalSharp, Bool.and_eq_true, decide_eq_true_eq, evalTermPure_fstTerm,
        evalTermPure_sndTerm, evalTermPure_var, evalTermPure_oneTerm, evalTermPure_zeroTerm]
      have h1v : consEnv a (consEnv (pairNat (if ok then 1 else 0) prev) ρ) 1 =
          pairNat (if ok then 1 else 0) prev := rfl
      have h0v : consEnv a (consEnv (pairNat (if ok then 1 else 0) prev) ρ) 0 = a := rfl
      rw [h1v, h0v, fstNat_pairNat, sndNat_pairNat]
      cases ok <;> by_cases hpa : prev ≤ a <;> simp [hpa]
    simp only [step, evalTermPure_minTerm, evalTermPure_pairTerm, hnewOk, evalTermPure_var, consEnv_zero, hbd2]
    exact Nat.min_eq_left hp_le
  have hrun : ∀ (ys : List Nat) (ok : Bool) (prev : Nat), (∀ y ∈ ys, y ∈ xs) →
      ys.foldl (fun acc a => evalTermPure (consEnv a (consEnv acc ρ)) step)
        (pairNat (if ok then 1 else 0) prev) =
        pairNat (if (nonDecrScan ys (ok, prev)).1 then 1 else 0) (nonDecrScan ys (ok, prev)).2 := by
    intro ys; induction ys with
    | nil => intro ok prev _; rfl
    | cons a rest ih =>
        intro ok prev hmem
        simp only [List.foldl_cons, nonDecrScan]
        rw [hstep_eq a (hmem a List.mem_cons_self) ok prev]
        exact ih (ok && decide (prev ≤ a)) a fun y hy => hmem y (List.mem_cons_of_mem a hy)
  have hfst : evalTermPure ρ (fstTerm (seqFoldTerm s init step bd)) =
      if (nonDecrScan xs (true, 0)).1 then 1 else 0 := by
    rw [evalTermPure_fstTerm, hfold]
    simp only [init, evalTermPure_pairTerm, evalTermPure_oneTerm, evalTermPure_zeroTerm]
    have h1if : pairNat (1 : Nat) 0 = pairNat (if true then 1 else 0) 0 := rfl
    rw [h1if, hrun xs true 0 fun _ h => h, fstNat_pairNat]
  have henc := (evalSharp_isEncSeqForm_iff ρ s).mpr ⟨xs, hxs⟩
  dsimp only [seqIsNonDecrForm]
  simp only [evalSharp, Bool.and_eq_true, henc, true_and, decide_eq_true_eq]
  change evalTermPure ρ (fstTerm (seqFoldTerm s init step bd)) = evalTermPure ρ oneTerm ↔ _
  rw [hfst, evalTermPure_oneTerm]
  have hsp := (nonDecrScan_spec xs true 0).2 rfl
  constructor
  · intro h1
    cases hb : (nonDecrScan xs (true, 0)).1
    · rw [hb] at h1; simp at h1
    · exact (hsp.mp hb).1
  · intro hpw
    have ht : (nonDecrScan xs (true, 0)).1 = true := hsp.mpr ⟨hpw, fun _ _ => Nat.zero_le _⟩
    rw [ht]; rfl

/-- Pure `PV₁` term extracting the last element `xs.reverse.head!` of `s = encSeq xs`. -/
def seqLastTerm {ctx : Nat} (s : PV1Term false ctx) : PV1Term false ctx :=
  seqHeadTerm (seqRevTerm s)

/-- Pure `PV₁` term dropping the last element (`xs.reverse.tail.reverse`) of `s = encSeq xs`. -/
def seqDropLastTerm {ctx : Nat} (s : PV1Term false ctx) : PV1Term false ctx :=
  seqRevTerm (seqTailTerm (seqRevTerm s))

/-- Evaluation of `seqLastTerm s` on a non-empty `encSeq xs` equals `xs.reverse.head!`. -/
theorem evalTermPure_seqLastTerm {ctx : Nat} (ρ : Fin ctx → Nat) (s : PV1Term false ctx)
    {xs : List Nat} (hxs : evalTermPure ρ s = encSeq xs) (hne : xs ≠ []) :
    evalTermPure ρ (seqLastTerm s) = xs.reverse.head! := by
  simp only [seqLastTerm, evalTermPure_seqHeadTerm, evalTermPure_seqRevTerm ρ s xs hxs]
  cases hr : xs.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hr) hne
  | cons a t => simp [encSeq]

/-- Evaluation of `seqDropLastTerm s` on a non-empty `encSeq xs` equals `encSeq xs.reverse.tail.reverse`. -/
theorem evalTermPure_seqDropLastTerm {ctx : Nat} (ρ : Fin ctx → Nat) (s : PV1Term false ctx)
    {xs : List Nat} (hxs : evalTermPure ρ s = encSeq xs) (hne : xs ≠ []) :
    evalTermPure ρ (seqDropLastTerm s) = encSeq xs.reverse.tail.reverse := by
  have hr_eq : evalTermPure ρ (seqRevTerm s) = encSeq xs.reverse := evalTermPure_seqRevTerm ρ s xs hxs
  cases hr : xs.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hr) hne
  | cons a t =>
      have htl : evalTermPure ρ (seqTailTerm (seqRevTerm s)) = encSeq t := by
        rw [evalTermPure_seqTailTerm, hr_eq, hr]; simp [encSeq]
      exact evalTermPure_seqRevTerm ρ _ t htl

/-- Pure `PV₁` helper building the 3-element `encSeq [a, b, c]`. -/
def encSeq3Term {ctx : Nat} (a b c : PV1Term false ctx) : PV1Term false ctx :=
  seqConsTerm a (seqConsTerm b (seqConsTerm c zeroTerm))

/-- Evaluation of `encSeq3Term`. -/
@[simp] theorem evalTermPure_encSeq3Term {ctx : Nat} (ρ : Fin ctx → Nat)
    (a b c : PV1Term false ctx) :
    evalTermPure ρ (encSeq3Term a b c) =
      encSeq [evalTermPure ρ a, evalTermPure ρ b, evalTermPure ρ c] := by
  simp only [encSeq3Term, evalTermPure_seqConsTerm, evalTermPure_zeroTerm]; rfl

/-- Encode a `GHatState` semantically into `Nat` (`[layer, encSeq ((hg18ToStack v).map encSeq), encSeq tup]`). -/
def ghatEncState (st : GHatState) : Nat :=
  encSeq [st.layer, encSeq ((hg18ToStack st.v).map encSeq), encSeq st.tup]

/-- Injectivity of `ghatEncState` across valid (all `HG18Vertex`) states. -/
theorem ghatEncState_injective {s₁ s₂ : GHatState} (h : ghatEncState s₁ = ghatEncState s₂) :
    s₁ = s₂ := by
  have hdec := congrArg decSeq h
  simp only [ghatEncState, decSeq_encSeq, List.cons.injEq, and_true] at hdec
  rcases hdec with ⟨hl, hv, ht⟩
  have hv' := hg18ToStack_enc_inj hv
  have ht' := encSeq_injective ht
  cases s₁; cases s₂
  dsimp only at hl hv' ht'
  subst hl; subst hv'; subst ht'; rfl

/-- Dominant pure `PV₁` polynomial bit-budget term for `Ĝ_k^p` vertices and witness lists. -/
def ghatBoundTerm {ctx : Nat} (ssTerm pCap rawB : PV1Term false ctx) : PV1Term false ctx :=
  let c7 := constTerm 7
  let c5 := s1Term (s1Term c7)
  let c51 := smashTerm c5 (smashTerm c7 c7)
  predTerm (smashTerm (seqConsTerm ssTerm pCap) (smashTerm (s1Term (maxTerm rawB pCap)) c51))

/-- Closed evaluation of `ghatBoundTerm`. -/
theorem evalTermPure_ghatBoundTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (ssTerm pCap rawB : PV1Term false ctx) :
    evalTermPure ρ (ghatBoundTerm ssTerm pCap rawB) =
      onesWord ((2 * bitLen (evalTermPure ρ ssTerm) + 3 + bitLen (evalTermPure ρ pCap)) *
        ((bitLen (Nat.max (evalTermPure ρ rawB) (evalTermPure ρ pCap)) + 1) * 51 + 1)) := by
  dsimp only [ghatBoundTerm]
  rw [evalTermPure_predTerm, evalTermPure_smashTerm, evalTermPure_seqConsTerm,
    evalTermPure_smashTerm, evalTermPure_s1Term, evalTermPure_smashTerm,
    evalTermPure_s1Term, evalTermPure_s1Term, evalTermPure_constTerm,
    evalTermPure_smashTerm, evalTermPure_constTerm]
  have hmx : evalTermPure ρ (maxTerm rawB pCap) =
      Nat.max (evalTermPure ρ rawB) (evalTermPure ρ pCap) := by
    dsimp only [evalTermPure]; exact evalTerm_maxTerm _ _ _ _
  rw [hmx]
  simp only [smash, bitLen_two_pow_eq, bitLen_s1, bitLen_seven, bitLen_seqConsNat, onesWord]

/-- `ghatEncState st` fits inside `ghatBoundTerm ssTerm pCap rawB` for every valid `st`. -/
theorem ghatEncState_le_ghatBound {ctx : Nat} {In : PV1EndOfLineInstance ctx}
    (ρ : Fin ctx → Nat) (ssTerm pCap : PV1Term false ctx)
    (ss : List Nat) (hss : evalTermPure ρ ssTerm = encSeq ss)
    (hbd_ss : ∀ s ∈ ss, s ≤ evalTermPure ρ In.bound)
    {p : Nat} (hp : p ≤ bitLen (evalTermPure ρ pCap) + 1)
    {st : GHatState} (hv : st.Valid In ρ ss p) :
    ghatEncState st ≤ evalTermPure ρ (ghatBoundTerm ssTerm pCap In.bound) := by
  rcases hv with ⟨hrp, hv_v, hlen_t, _, hsub_t⟩
  obtain ⟨_, hpw_s, hbot, hpath, hsum⟩ := hg18ToStack_props hv_v
  have hst_prop : ∀ q ∈ hg18ToStack st.v, 1 ≤ q.length ∧ ∀ x ∈ q, x ≤ evalTermPure ρ In.bound := by
    intro q hq
    refine ⟨Nat.pos_of_ne_zero fun h => (hpw_s q hq).2 (List.length_eq_zero_iff.mp h), fun x hx => ?_⟩
    rcases hr : (hg18ToStack st.v).reverse with _ | ⟨hd, tl⟩
    · have hqr := List.mem_reverse.mpr hq; rw [hr] at hqr; cases hqr
    · rcases List.mem_cons.mp (by rw [← hr]; exact List.mem_reverse.mpr hq) with rfl | htl
      · exact (hbot x (by simpa [hr])).1
      · exact (hpath q (by rw [hr]; exact htl) x hx).1
  set b := bitLen (evalTermPure ρ In.bound)
  set b_ss := bitLen (evalTermPure ρ ssTerm)
  set b_p := bitLen (evalTermPure ρ pCap)
  set b_e := bitLen (Nat.max (evalTermPure ρ In.bound) (evalTermPure ρ pCap)) + 1
  have hb_be : b ≤ b_e :=
    Nat.le_trans (bitLen_mono (Nat.le_max_left (evalTermPure ρ In.bound) (evalTermPure ρ pCap))) (Nat.le_succ _)
  have hbp_be : b_p ≤ b_e :=
    Nat.le_trans (bitLen_mono (Nat.le_max_right (evalTermPure ρ In.bound) (evalTermPure ρ pCap))) (Nat.le_succ _)
  have h1_be : 1 ≤ b_e := Nat.le_add_left 1 _
  have hr_bp : st.layer ≤ b_p := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hrp hp)
  have hbr_be : bitLen st.layer ≤ b_e := Nat.le_trans (bitLen_le_self st.layer) (Nat.le_trans hr_bp hbp_be)
  have hss_len : 3 * ss.length ≤ b_ss := by
    dsimp only [b_ss]; rw [hss]; exact three_mul_length_le_bitLen_encSeq ss
  set M := b_ss + b_p + 1
  have hM_ge : 1 ≤ M := Nat.le_add_left 1 _
  have har_M : ss.length + st.layer ≤ M := by
    dsimp only [M]; omega
  have hr_M : st.layer ≤ M := by
    dsimp only [M]; omega
  have h1 := bitLen_encSeq_map_encSeq_le (evalTermPure ρ In.bound) (hg18ToStack st.v) hst_prop
  rw [hsum] at h1
  have h2 := bitLen_encSeq_le_of_all_le (evalTermPure ρ In.bound) st.tup
    fun i hi => hbd_ss i (hsub_t i hi)
  rw [hlen_t] at h2
  have hbl_all : bitLen (ghatEncState st) ≤
      (2 * b_ss + 3 + b_p) * (b_e * 51 + 1) := by
    have hmul_st : (ss.length + st.layer) * (4 * b + 9) ≤ M * (4 * b_e + 9) :=
      Nat.mul_le_mul har_M (by omega)
    have hmul_tup : st.layer * (2 * b + 3) ≤ M * (2 * b_e + 3) :=
      Nat.mul_le_mul hr_M (by omega)
    have h1_be : bitLen (encSeq ((hg18ToStack st.v).map encSeq)) ≤ M * (4 * b_e + 9) :=
      Nat.le_trans h1 hmul_st
    have h2_be : bitLen (encSeq st.tup) ≤ M * (2 * b_e + 3) :=
      Nat.le_trans h2 hmul_tup
    have hM_mul1 : 2 * (M * (4 * b_e + 9)) = M * (8 * b_e + 18) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 M, Nat.mul_assoc]; congr 1; omega
    have hM_mul2 : 2 * (M * (2 * b_e + 3)) = M * (4 * b_e + 6) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2 M, Nat.mul_assoc]; congr 1; omega
    have hsum_m : 2 * b_e + 2 * (M * (4 * b_e + 9)) + 2 * (M * (2 * b_e + 3)) + 9 ≤
        M * (47 * b_e) := by
      have h2b : 2 * b_e ≤ M * (2 * b_e) := Nat.le_mul_of_pos_left _ hM_ge
      have h9 : 9 ≤ M * 9 := Nat.le_mul_of_pos_left 9 hM_ge
      rw [hM_mul1, hM_mul2]
      calc 2 * b_e + M * (8 * b_e + 18) + M * (4 * b_e + 6) + 9
          ≤ M * (2 * b_e) + M * (8 * b_e + 18) + M * (4 * b_e + 6) + M * 9 := by omega
        _ = M * (14 * b_e + 33) := by
            rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
        _ ≤ M * (47 * b_e) := Nat.mul_le_mul_left M (by omega)
    have hM_le : M ≤ 2 * b_ss + 3 + b_p := by dsimp only [M]; omega
    have hfin : M * (47 * b_e) ≤ (2 * b_ss + 3 + b_p) * (b_e * 51 + 1) :=
      Nat.mul_le_mul hM_le (by omega)
    have hbl_dec : bitLen (ghatEncState st) =
        2 * bitLen st.layer + 2 * bitLen (encSeq ((hg18ToStack st.v).map encSeq)) +
          2 * bitLen (encSeq st.tup) + 9 := by
      simp only [ghatEncState, encSeq, bitLen_seqConsNat, bitLen_zero]
      omega
    omega
  rw [evalTermPure_ghatBoundTerm]
  exact encSeq_le_onesWord_of_bitLen_le _ _ hbl_all

/-- Any bounded list `xs` of length `≤ ss.length + p` fits inside `ghatBoundTerm`. -/
theorem encSeq_le_ghatBound {ctx : Nat} {In : PV1EndOfLineInstance ctx}
    (ρ : Fin ctx → Nat) (ssTerm pCap : PV1Term false ctx)
    (ss : List Nat) (hss : evalTermPure ρ ssTerm = encSeq ss)
    {p : Nat} (hp : p ≤ bitLen (evalTermPure ρ pCap) + 1)
    {xs : List Nat} (hlen : xs.length ≤ ss.length + p) (hbd : ∀ x ∈ xs, x ≤ evalTermPure ρ In.bound) :
    encSeq xs ≤ evalTermPure ρ (ghatBoundTerm ssTerm pCap In.bound) := by
  rw [evalTermPure_ghatBoundTerm]
  apply encSeq_le_onesWord_of_bitLen_le
  set b := bitLen (evalTermPure ρ In.bound)
  set b_ss := bitLen (evalTermPure ρ ssTerm)
  set b_p := bitLen (evalTermPure ρ pCap)
  set b_e := bitLen (Nat.max (evalTermPure ρ In.bound) (evalTermPure ρ pCap)) + 1
  have hb_be : b ≤ b_e :=
    Nat.le_trans (bitLen_mono (Nat.le_max_left (evalTermPure ρ In.bound) (evalTermPure ρ pCap))) (Nat.le_succ _)
  have h1_be : 1 ≤ b_e := Nat.le_add_left 1 _
  have hss_len : 3 * ss.length ≤ b_ss := by
    dsimp only [b_ss]; rw [hss]; exact three_mul_length_le_bitLen_encSeq ss
  have h1 := bitLen_encSeq_le_of_all_le (evalTermPure ρ In.bound) xs hbd
  have hlen_m : xs.length ≤ 2 * b_ss + 3 + b_p := by omega
  have h2 : xs.length * (2 * b + 3) ≤ (2 * b_ss + 3 + b_p) * (b_e * 51 + 1) :=
    Nat.mul_le_mul hlen_m (by omega)
  exact Nat.le_trans h1 h2

/-- Dynamic-parity pure `PV₁` flat-stack transition term supporting symbolic `dirForm` and `lenSeqTerm`. -/
def glStackStepDynTerm {ctx : Nat} (dirForm : PV1SharpFormula ctx)
    (stTerm lenSeqTerm : PV1Term false ctx) (I : PV1EndOfLineInstance ctx) : PV1Term false ctx :=
  let validSt := seqStackValidForm stTerm lenSeqTerm I
  let revSt := seqRevTerm stTerm; let xs0 := seqHeadTerm revSt; let rest := seqTailTerm revSt
  let p1 := seqHeadTerm rest; let revRest := seqTailTerm rest
  let parityStep : PV1Term false (ctx + 2) := condSharp (.eq (.var 1) zeroTerm) oneTerm zeroTerm
  let oddForm : PV1SharpFormula ctx := .eq (seqFoldTerm revRest oneTerm parityStep oneTerm) oneTerm
  let effSucc : PV1SharpFormula ctx :=
    .disj (.conj dirForm (.neg oddForm)) (.conj (.neg dirForm) oddForm)
  let isPop : PV1SharpFormula ctx :=
    .disj (.conj effSucc (seqAllForm (eolIsSinkForm I) xs0))
      (.conj (.neg effSucc) (seqAllForm (eolIsSourceForm I) xs0))
  let popRes := seqAppendTerm (seqRevTerm revRest) (seqSingletonTerm (seqSortTerm (seqAppendTerm p1 xs0)))
  let pushT := seqAppendTerm (seqRevTerm revRest) (seqConsTerm p1 (glBaseStepRawTerm true I xs0))
  let pushF := seqAppendTerm (seqRevTerm revRest) (seqConsTerm p1 (glBaseStepRawTerm false I xs0))
  condSharp validSt
    (condSharp (.eq rest zeroTerm)
      (condSharp dirForm (glBaseStepRawTerm true I xs0) (glBaseStepRawTerm false I xs0))
      (condSharp isPop popRes (condSharp effSucc pushT pushF)))
    stTerm

/-- Exact evaluation of `glStackStepDynTerm` matching `glStackStep` on valid states and self-looping otherwise. -/
theorem evalTermPure_glStackStepDynTerm {ctx : Nat} (dirForm : PV1SharpFormula ctx)
    (stTerm lenSeqTerm : PV1Term false ctx) (I : PV1EndOfLineInstance ctx)
    (ρ : Fin ctx → Nat) (ls : List Nat) (hls : evalTermPure ρ lenSeqTerm = encSeq ls) :
    (evalSharp ρ (seqStackValidForm stTerm lenSeqTerm I) = false →
      evalTermPure ρ (glStackStepDynTerm dirForm stTerm lenSeqTerm I) = evalTermPure ρ stTerm) ∧
    (∀ v : HG18Vertex, evalTermPure ρ stTerm = encSeq ((hg18ToStack v).map encSeq) →
      v.Valid I ρ ls.length →
      evalTermPure ρ (glStackStepDynTerm dirForm stTerm lenSeqTerm I) =
        encSeq ((glStackStep (evalSharp ρ dirForm) I ρ (hg18ToStack v)).map encSeq)) := by
  refine ⟨fun hf => by dsimp only [glStackStepDynTerm]; rw [evalTermPure_condSharp, hf]; rfl, ?_⟩
  intro v hst hv
  have hval := (evalSharp_seqStackValidForm_iff ρ stTerm lenSeqTerm I ls hls).mpr ⟨v, hst, hv⟩
  have hst_ne : hg18ToStack v ≠ [] := (hg18ToStack_props hv).1
  dsimp only [glStackStepDynTerm, glStackStep]
  rw [evalTermPure_condSharp, hval]; simp only [↓reduceIte]
  have hrev_st : evalTermPure ρ (seqRevTerm stTerm) = encSeq (((hg18ToStack v).reverse).map encSeq) := by
    rw [evalTermPure_seqRevTerm ρ stTerm _ hst, List.map_reverse]
  cases hrev : (hg18ToStack v).reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hst_ne
  | cons xs0 t1 =>
      have hxs0 : evalTermPure ρ (seqHeadTerm (seqRevTerm stTerm)) = encSeq xs0 := by
        rw [evalTermPure_seqHeadTerm, hrev_st, hrev]; simp [encSeq]
      have hrest : evalTermPure ρ (seqTailTerm (seqRevTerm stTerm)) = encSeq (t1.map encSeq) := by
        rw [evalTermPure_seqTailTerm, hrev_st, hrev]; simp [encSeq]
      cases t1 with
      | nil =>
          simp only [evalTermPure_condSharp, evalSharp, decide_eq_true_eq, evalTermPure_zeroTerm, hrest,
            List.map_nil, ↓reduceIte, encSeq]
          cases hd : evalSharp ρ dirForm
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact evalTermPure_glBaseStepRawTerm false I ρ _ xs0 hxs0
          · simp only [↓reduceIte]
            exact evalTermPure_glBaseStepRawTerm true I ρ _ xs0 hxs0
      | cons p1 revRest =>
          have hne0 : encSeq ((p1 :: revRest).map encSeq) ≠ 0 := by
            have := four_le_seqConsNat (encSeq p1) (encSeq (revRest.map encSeq)); simp [encSeq]; omega
          have hp1 : evalTermPure ρ (seqHeadTerm (seqTailTerm (seqRevTerm stTerm))) = encSeq p1 := by
            rw [evalTermPure_seqHeadTerm, hrest]; simp [encSeq]
          have hrr : evalTermPure ρ (seqTailTerm (seqTailTerm (seqRevTerm stTerm))) =
              encSeq (revRest.map encSeq) := by
            rw [evalTermPure_seqTailTerm, hrest]; simp [encSeq]
          let parF : PV1SharpFormula ctx := .eq (seqFoldTerm (seqTailTerm (seqTailTerm (seqRevTerm stTerm)))
            oneTerm (condSharp (.eq (.var 1) zeroTerm) oneTerm zeroTerm) oneTerm) oneTerm
          have hparB : evalSharp ρ parF = ((revRest.length + 1) % 2 == 1) :=
            Bool.eq_iff_iff.mpr (parityFold_eval ρ (seqTailTerm (seqTailTerm (seqRevTerm stTerm))) revRest hrr)
          have heff : evalSharp ρ (.disj (.conj dirForm (.neg parF)) (.conj (.neg dirForm) parF)) =
              xor (evalSharp ρ dirForm) ((revRest.length + 1) % 2 == 1) := by
            simp only [evalSharp]
            rw [hparB]
            cases evalSharp ρ dirForm <;> cases ((revRest.length + 1) % 2 == 1) <;> rfl
          have hallT : evalSharp ρ (seqAllForm (eolIsSinkForm I) (seqHeadTerm (seqRevTerm stTerm))) =
              xs0.all (fun x => evalSharp (consEnv x ρ) (eolIsSinkForm I)) :=
            Bool.eq_iff_iff.mpr (by rw [evalSharp_seqAllForm_iff ρ _ _ xs0 hxs0, List.all_eq_true])
          have hallS : evalSharp ρ (seqAllForm (eolIsSourceForm I) (seqHeadTerm (seqRevTerm stTerm))) =
              xs0.all (fun x => evalSharp (consEnv x ρ) (eolIsSourceForm I)) :=
            Bool.eq_iff_iff.mpr (by rw [evalSharp_seqAllForm_iff ρ _ _ xs0 hxs0, List.all_eq_true])
          have hrev_rr : evalTermPure ρ (seqRevTerm (seqTailTerm (seqTailTerm (seqRevTerm stTerm)))) =
              encSeq (revRest.reverse.map encSeq) := by rw [evalTermPure_seqRevTerm ρ _ _ hrr, List.map_reverse]
          have hpush : ∀ d : Bool, evalTermPure ρ (seqAppendTerm (seqRevTerm (seqTailTerm (seqTailTerm
              (seqRevTerm stTerm)))) (seqConsTerm (seqHeadTerm (seqTailTerm (seqRevTerm stTerm)))
                (glBaseStepRawTerm d I (seqHeadTerm (seqRevTerm stTerm))))) =
              encSeq (List.map encSeq (match glBaseStep d I ρ xs0 with
                | .one ys => revRest.reverse ++ [p1, ys] | .push pn rn => revRest.reverse ++ [p1, pn, rn])) :=
            fun d => by
              cases hgb : glBaseStep d I ρ xs0 with
              | one ys =>
                  rw [evalTermPure_seqAppendTerm ρ _ _ (revRest.reverse.map encSeq) [encSeq p1, encSeq ys] hrev_rr
                    (by rw [evalTermPure_seqConsTerm, hp1, evalTermPure_glBaseStepRawTerm d I ρ _ xs0 hxs0, hgb]; rfl)]
                  simp [List.map_append, encSeq]
              | push pn rn =>
                  rw [evalTermPure_seqAppendTerm ρ _ _ (revRest.reverse.map encSeq) [encSeq p1, encSeq pn, encSeq rn]
                    hrev_rr
                    (by rw [evalTermPure_seqConsTerm, hp1, evalTermPure_glBaseStepRawTerm d I ρ _ xs0 hxs0, hgb]; rfl)]
                  simp [List.map_append, encSeq]
          let effSuccF : PV1SharpFormula ctx := .disj (.conj dirForm (.neg parF)) (.conj (.neg dirForm) parF)
          have hisPop_eq : evalSharp ρ (.disj (.conj effSuccF (seqAllForm (eolIsSinkForm I)
                (seqHeadTerm (seqRevTerm stTerm))))
              (.conj (.neg effSuccF) (seqAllForm (eolIsSourceForm I)
                (seqHeadTerm (seqRevTerm stTerm))))) =
              ((xor (evalSharp ρ dirForm) ((revRest.length + 1) % 2 == 1) &&
                  xs0.all (fun x => evalSharp (consEnv x ρ) (eolIsSinkForm I))) ||
                (!(xor (evalSharp ρ dirForm) ((revRest.length + 1) % 2 == 1)) &&
                  xs0.all (fun x => evalSharp (consEnv x ρ) (eolIsSourceForm I)))) := by
            change (evalSharp ρ (.conj effSuccF _) || evalSharp ρ (.conj (.neg effSuccF) _)) = _
            change ((evalSharp ρ effSuccF && evalSharp ρ _) || (!(evalSharp ρ effSuccF) && evalSharp ρ _)) = _
            rw [heff, hallT, hallS]
          dsimp only [parF, effSuccF] at hisPop_eq heff
          rw [evalTermPure_condSharp]
          simp only [evalSharp, evalTermPure_zeroTerm, hrest, decide_eq_false hne0, Bool.false_eq_true, ↓reduceIte]
          rw [evalTermPure_condSharp, hisPop_eq]
          cases hpop : ((xor (evalSharp ρ dirForm) ((revRest.length + 1) % 2 == 1) &&
              xs0.all (fun x => evalSharp (consEnv x ρ) (eolIsSinkForm I))) ||
            (!(xor (evalSharp ρ dirForm) ((revRest.length + 1) % 2 == 1)) &&
              xs0.all (fun x => evalSharp (consEnv x ρ) (eolIsSourceForm I))))
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [evalTermPure_condSharp, heff]
            cases heffB : xor (evalSharp ρ dirForm) ((revRest.length + 1) % 2 == 1)
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact hpush false
            · simp only [↓reduceIte]; exact hpush true
          · simp only [↓reduceIte]
            have hst := evalTermPure_seqSortTerm ρ _ _ (evalTermPure_seqAppendTerm ρ _ _ p1 xs0 hp1 hxs0)
            rw [evalTermPure_seqAppendTerm ρ _ _ (revRest.reverse.map encSeq)
              [encSeq (sortDedupNat (p1 ++ xs0))] hrev_rr (by rw [evalTermPure_seqSingletonTerm, hst])]
            simp [List.map_append, encSeq]

/-- Pure `PV₁` state validity predicate checking `aTerm = ghatEncState st` and `st.Valid I ρ ss p`. -/
def ghatStateValidForm {ctx : Nat} (aTerm ssTerm pTerm : PV1Term false ctx)
    (I : PV1EndOfLineInstance ctx) : PV1SharpFormula ctx :=
  let rTerm := seqHeadTerm aTerm
  let stTerm := seqHeadTerm (seqTailTerm aTerm)
  let tupTerm := seqHeadTerm (seqTailTerm (seqTailTerm aTerm))
  .conj (isEncSeqForm aTerm)
    (.conj (.eq (seqLenTerm aTerm) (constTerm 3))
      (.conj (.neg (.le pTerm rTerm))
        (.conj (.eq (seqLenTerm tupTerm) rTerm)
          (.conj (seqIsNonDecrForm tupTerm)
            (.conj (seqAllForm (seqMemForm (.var 0) (ssTerm.rename Fin.succ)) tupTerm)
              (seqStackValidForm stTerm (seqAppendTerm ssTerm tupTerm) I))))))

/-- Choice-free characterization of `ghatStateValidForm` matching `GHatState.Valid`. -/
theorem evalSharp_ghatStateValidForm_iff {ctx : Nat} (ρ : Fin ctx → Nat)
    (aTerm ssTerm pTerm : PV1Term false ctx) (I : PV1EndOfLineInstance ctx)
    (ss : List Nat) (hss : evalTermPure ρ ssTerm = encSeq ss) :
    evalSharp ρ (ghatStateValidForm aTerm ssTerm pTerm I) = true ↔
      ∃ st : GHatState, evalTermPure ρ aTerm = ghatEncState st ∧ st.Valid I ρ ss (evalTermPure ρ pTerm) := by
  constructor
  · intro h
    simp only [ghatStateValidForm, evalSharp, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_le, evalTermPure_constTerm] at h
    rcases h with ⟨hEnc, hLen3, hrp, hTupLen, hTupND, hTupSub, hStack⟩
    obtain ⟨rawA, hrawA⟩ := (evalSharp_isEncSeqForm_iff ρ aTerm).mp hEnc
    rw [evalTermPure_seqLenTerm ρ aTerm rawA hrawA] at hLen3
    rcases rawA with _ | ⟨r0, _ | ⟨st0, _ | ⟨tup0, _ | _⟩⟩⟩ <;> simp at hLen3
    have hr_eval : evalTermPure ρ (seqHeadTerm aTerm) = r0 := by
      rw [evalTermPure_seqHeadTerm, hrawA]; simp [encSeq]
    have hst_eval : evalTermPure ρ (seqHeadTerm (seqTailTerm aTerm)) = st0 := by
      rw [evalTermPure_seqHeadTerm, evalTermPure_seqTailTerm, hrawA]; simp [encSeq]
    have htup_eval : evalTermPure ρ (seqHeadTerm (seqTailTerm (seqTailTerm aTerm))) = tup0 := by
      rw [evalTermPure_seqHeadTerm, evalTermPure_seqTailTerm, evalTermPure_seqTailTerm, hrawA]
      simp [encSeq]
    have hTupEnc : evalSharp ρ (isEncSeqForm (seqHeadTerm (seqTailTerm (seqTailTerm aTerm)))) = true := by
      simp only [seqIsNonDecrForm, evalSharp, Bool.and_eq_true] at hTupND
      exact hTupND.1
    obtain ⟨tup, htup_eq⟩ := (evalSharp_isEncSeqForm_iff ρ _).mp hTupEnc
    have hpw_t : tup.Pairwise (· ≤ ·) :=
      (evalSharp_seqIsNonDecrForm_iff ρ _ tup htup_eq).mp hTupND
    rw [hr_eval] at hrp hTupLen
    rw [evalTermPure_seqLenTerm ρ _ tup htup_eq] at hTupLen
    have hsub_t : ∀ i ∈ tup, i ∈ ss := fun i hi => by
      have hm := (evalSharp_seqAllForm_iff ρ _ _ tup htup_eq).mp hTupSub i hi
      exact (evalSharp_seqMemForm_iff (consEnv i ρ) (.var 0) (ssTerm.rename Fin.succ) ss
        ((evalTermPure_weaken i ρ ssTerm).trans hss)).mp hm
    have happ : evalTermPure ρ (seqAppendTerm ssTerm (seqHeadTerm (seqTailTerm (seqTailTerm aTerm)))) =
        encSeq (ss ++ tup) :=
      evalTermPure_seqAppendTerm ρ ssTerm _ ss tup hss htup_eq
    obtain ⟨v, hv_eq, hv_val⟩ := (evalSharp_seqStackValidForm_iff ρ _ _ I (ss ++ tup) happ).mp hStack
    rw [List.length_append, hTupLen] at hv_val
    refine ⟨⟨r0, v, tup⟩, ?_, hrp, hv_val, hTupLen, hpw_t, hsub_t⟩
    simp only [ghatEncState, hrawA, ← hst_eval, ← htup_eval, hv_eq, htup_eq]
  · rintro ⟨⟨r0, v, tup⟩, ha, hrp, hv_val, hlen_t, hpw_t, hsub_t⟩
    have hr_eval : evalTermPure ρ (seqHeadTerm aTerm) = r0 := by
      rw [evalTermPure_seqHeadTerm, ha]; simp [ghatEncState, encSeq]
    have hst_eval : evalTermPure ρ (seqHeadTerm (seqTailTerm aTerm)) =
        encSeq ((hg18ToStack v).map encSeq) := by
      rw [evalTermPure_seqHeadTerm, evalTermPure_seqTailTerm, ha]; simp [ghatEncState, encSeq]
    have htup_eval : evalTermPure ρ (seqHeadTerm (seqTailTerm (seqTailTerm aTerm))) = encSeq tup := by
      rw [evalTermPure_seqHeadTerm, evalTermPure_seqTailTerm, evalTermPure_seqTailTerm, ha]
      simp [ghatEncState, encSeq]
    have happ : evalTermPure ρ (seqAppendTerm ssTerm (seqHeadTerm (seqTailTerm (seqTailTerm aTerm)))) =
        encSeq (ss ++ tup) :=
      evalTermPure_seqAppendTerm ρ ssTerm _ ss tup hss htup_eval
    have hstk : evalSharp ρ (seqStackValidForm (seqHeadTerm (seqTailTerm aTerm))
        (seqAppendTerm ssTerm (seqHeadTerm (seqTailTerm (seqTailTerm aTerm)))) I) = true :=
      (evalSharp_seqStackValidForm_iff ρ _ _ I (ss ++ tup) happ).mpr ⟨v, hst_eval, by
        rw [List.length_append, hlen_t]; exact hv_val⟩
    dsimp only [ghatStateValidForm]
    simp only [evalSharp, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_le,
      evalTermPure_constTerm]
    refine ⟨(evalSharp_isEncSeqForm_iff ρ aTerm).mpr ⟨_, ha⟩,
      decide_eq_true (by rw [evalTermPure_seqLenTerm ρ aTerm _ ha]; rfl),
      (by rwa [hr_eval]),
      decide_eq_true (by rw [evalTermPure_seqLenTerm ρ _ tup htup_eval, hr_eval]; exact hlen_t),
      (evalSharp_seqIsNonDecrForm_iff ρ _ tup htup_eval).mpr hpw_t,
      (evalSharp_seqAllForm_iff ρ _ _ tup htup_eval).mpr fun i hi =>
        (evalSharp_seqMemForm_iff (consEnv i ρ) (.var 0) (ssTerm.rename Fin.succ) ss
          ((evalTermPure_weaken i ρ ssTerm).trans hss)).mpr (hsub_t i hi),
      hstk⟩

/-- Pure `PV₁` transition term for `Ĝ_k^p` matching `ghatSemStep dirSucc` on valid states. -/
def ghatRawStepTerm {ctx : Nat} (dirSucc : Bool)
    (aTerm ssTerm pTerm : PV1Term false ctx) (I : PV1EndOfLineInstance ctx) : PV1Term false ctx :=
  let allSrc := seqAllForm (eolIsSourceForm I) ssTerm
  let validSt := ghatStateValidForm aTerm ssTerm pTerm I
  let rTerm := seqHeadTerm aTerm
  let stTerm := seqHeadTerm (seqTailTerm aTerm)
  let tupTerm := seqHeadTerm (seqTailTerm (seqTailTerm aTerm))
  let lenSeq := seqAppendTerm ssTerm tupTerm
  let xsTerm := seqHeadTerm stTerm
  let isSub := .eq (seqTailTerm stTerm) zeroTerm
  let kbar := seqFilterTerm (.neg (seqMemForm (.var 0) (xsTerm.rename Fin.succ))) ssTerm
  let us := seqFilterTerm (.neg (seqMemForm (.var 0) (ssTerm.rename Fin.succ))) xsTerm
  let isBadEnd := .conj isSub
    (.conj (seqAllForm (eolIsSourceForm I) xsTerm) (.neg (.le pTerm (seqLenTerm us))))
  let oddLayer := isOddForm rTerm
  let isCancelDir := if dirSucc then oddLayer else .neg oddLayer
  let lastI := seqLastTerm tupTerm
  let dropCond := .conj (.le oneTerm rTerm)
    (.disj (.eq kbar zeroTerm) (.neg (.le lastI (seqLastTerm kbar))))
  let dropRes := encSeq3Term (predTerm rTerm)
    (seqSingletonTerm (seqFilterTerm (.neg (.eq (.var 0) (lastI.rename Fin.succ))) xsTerm))
    (seqDropLastTerm tupTerm)
  let jTerm := seqLastTerm kbar
  let addCond := .disj (.conj (.neg (.le oneTerm rTerm)) (.le oneTerm (seqLenTerm us)))
    (.conj (.le oneTerm rTerm) (.conj (.neg (.eq kbar zeroTerm)) (.le lastI jTerm)))
  let addRes := encSeq3Term (succTerm rTerm)
    (seqSingletonTerm (seqSortTerm (seqConsTerm jTerm xsTerm)))
    (seqAppendTerm tupTerm (seqSingletonTerm jTerm))
  let effDir := if dirSucc then .neg oddLayer else oddLayer
  let innerStep := encSeq3Term rTerm (glStackStepDynTerm effDir stTerm lenSeq I) tupTerm
  condSharp (.conj allSrc validSt)
    (condSharp (.conj isBadEnd isCancelDir) (condSharp dropCond dropRes (condSharp addCond addRes aTerm))
      innerStep)
    aTerm

/-- Exact evaluation of `ghatRawStepTerm` matching `ghatSemStep` on valid states and self-looping otherwise. -/
theorem evalTermPure_ghatRawStepTerm {ctx : Nat} (dirSucc : Bool)
    (aTerm ssTerm pTerm : PV1Term false ctx) (I : PV1EndOfLineInstance ctx)
    (ρ : Fin ctx → Nat) (ss : List Nat) (hss : evalTermPure ρ ssTerm = encSeq ss) :
    (evalSharp ρ (.conj (seqAllForm (eolIsSourceForm I) ssTerm)
        (ghatStateValidForm aTerm ssTerm pTerm I)) = false →
      evalTermPure ρ (ghatRawStepTerm dirSucc aTerm ssTerm pTerm I) = evalTermPure ρ aTerm) ∧
    (MutuallyConsistentGraph I ρ → ss.Pairwise (· < ·) →
      ∀ st : GHatState, evalSharp ρ (seqAllForm (eolIsSourceForm I) ssTerm) = true →
        evalTermPure ρ aTerm = ghatEncState st → st.Valid I ρ ss (evalTermPure ρ pTerm) →
        evalTermPure ρ (ghatRawStepTerm dirSucc aTerm ssTerm pTerm I) =
          ghatEncState (ghatSemStep dirSucc I ρ ss (evalTermPure ρ pTerm) st)) := by
  refine ⟨fun hf => by dsimp only [ghatRawStepTerm]; rw [evalTermPure_condSharp, hf]; rfl, ?_⟩
  intro hmc hpw_ss st hsrc ha hv
  have hval := (evalSharp_ghatStateValidForm_iff ρ aTerm ssTerm pTerm I ss hss).mpr ⟨st, ha, hv⟩
  have hboth : evalSharp ρ (.conj (seqAllForm (eolIsSourceForm I) ssTerm)
      (ghatStateValidForm aTerm ssTerm pTerm I)) = true := by simp [evalSharp, hsrc, hval]
  rcases st with ⟨r_st, v_st, tup_st⟩
  rcases hv with ⟨hrp, hv_v, hlen_t, hpw_t, hsub_t⟩
  dsimp only at hrp hv_v hlen_t hpw_t hsub_t
  have hr_eval : evalTermPure ρ (seqHeadTerm aTerm) = r_st := by
    rw [evalTermPure_seqHeadTerm, ha]; simp [ghatEncState, encSeq]
  have hst_eval : evalTermPure ρ (seqHeadTerm (seqTailTerm aTerm)) =
      encSeq ((hg18ToStack v_st).map encSeq) := by
    rw [evalTermPure_seqHeadTerm, evalTermPure_seqTailTerm, ha]; simp [ghatEncState, encSeq]
  have htup_eval : evalTermPure ρ (seqHeadTerm (seqTailTerm (seqTailTerm aTerm))) = encSeq tup_st := by
    rw [evalTermPure_seqHeadTerm, evalTermPure_seqTailTerm, evalTermPure_seqTailTerm, ha]
    simp [ghatEncState, encSeq]
  have happ : evalTermPure ρ (seqAppendTerm ssTerm (seqHeadTerm (seqTailTerm (seqTailTerm aTerm)))) =
      encSeq (ss ++ tup_st) := evalTermPure_seqAppendTerm ρ ssTerm _ ss tup_st hss htup_eval
  have hodd : evalSharp ρ (isOddForm (seqHeadTerm aTerm)) = (r_st % 2 == 1) := by
    rw [evalSharp_isOddForm_iff, hr_eval]
  have hisCan : evalSharp ρ (if dirSucc then isOddForm (seqHeadTerm aTerm)
      else .neg (isOddForm (seqHeadTerm aTerm))) = (dirSucc == (r_st % 2 == 1)) := by
    cases dirSucc <;> simp [evalSharp, hodd]
  have heffDir : evalSharp ρ (if dirSucc then .neg (isOddForm (seqHeadTerm aTerm))
      else isOddForm (seqHeadTerm aTerm)) = xor dirSucc (r_st % 2 == 1) := by
    cases dirSucc <;> simp [evalSharp, hodd]
  let stTerm := seqHeadTerm (seqTailTerm aTerm)
  let xsTerm := seqHeadTerm stTerm
  let kbarTerm := seqFilterTerm (.neg (seqMemForm (.var 0) (xsTerm.rename Fin.succ))) ssTerm
  let usTerm := seqFilterTerm (.neg (seqMemForm (.var 0) (ssTerm.rename Fin.succ))) xsTerm
  let isSubF : PV1SharpFormula ctx := .eq (seqTailTerm stTerm) zeroTerm
  let allSrcXsF : PV1SharpFormula ctx := seqAllForm (eolIsSourceForm I) xsTerm
  let usLenLtF : PV1SharpFormula ctx := .neg (.le pTerm (seqLenTerm usTerm))
  let isBadF : PV1SharpFormula ctx := .conj isSubF (.conj allSrcXsF usLenLtF)
  let isCanF : PV1SharpFormula ctx :=
    if dirSucc then isOddForm (seqHeadTerm aTerm) else .neg (isOddForm (seqHeadTerm aTerm))
  dsimp only [ghatRawStepTerm, ghatSemStep]
  rw [evalTermPure_condSharp, hboth]; simp only [↓reduceIte]
  rw [evalTermPure_condSharp]
  change (if evalSharp ρ (.conj isBadF isCanF) = true then _ else _) = _
  cases hv_v_eq : v_st with
  | stack ps z =>
      have hsubF : evalSharp ρ isSubF = false := by
        dsimp only [isSubF, stTerm]
        simp only [evalSharp, evalTermPure_seqTailTerm, evalTermPure_zeroTerm, hst_eval, hv_v_eq]
        cases hz : hg18ToStack z with
        | nil => cases z <;> simp [hg18ToStack] at hz
        | cons a b =>
            simp only [hg18ToStack, List.map_cons, hz, encSeq, sndEncNat_seqConsNat]
            exact Bool.eq_false_iff.mpr fun hc => by
              rw [decide_eq_true_eq] at hc
              have := four_le_seqConsNat (encSeq a) (encSeq (b.map encSeq))
              omega
      have hcanF : evalSharp ρ (.conj isBadF isCanF) = false := by
        simp only [evalSharp, isBadF, hsubF, Bool.false_and]
      rw [show ghatIsBadEnd I ρ ss (evalTermPure ρ pTerm) ⟨r_st, .stack ps z, tup_st⟩ = false from rfl]
      simp only [hcanF, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hv_val' : (HG18Vertex.stack ps z).Valid I ρ (ss ++ tup_st).length := by
        rw [List.length_append, hlen_t]; exact hv_v_eq ▸ hv_v
      let effDirF := if dirSucc then .neg (isOddForm (seqHeadTerm aTerm)) else isOddForm (seqHeadTerm aTerm)
      have hdyn := (evalTermPure_glStackStepDynTerm effDirF stTerm
        (seqAppendTerm ssTerm (seqHeadTerm (seqTailTerm (seqTailTerm aTerm)))) I ρ (ss ++ tup_st) happ).2
        (.stack ps z) (hv_v_eq ▸ hst_eval) hv_val'
      dsimp only [effDirF] at hdyn
      rw [heffDir] at hdyn
      rw [evalTermPure_encSeq3Term, hr_eval, hdyn, htup_eval,
        ← glStackStep_equiv_hg18 hmc (xor dirSucc (r_st % 2 == 1)) hv_val']
      rfl
  | subset xs =>
      subst hv_v_eq
      rcases hv_v with ⟨hlen_xs, h1_xs, hpw_xs, hact_xs⟩
      have hsubT : evalSharp ρ isSubF = true := by
        dsimp only [isSubF, stTerm]
        simp [evalSharp, evalTermPure_seqTailTerm, evalTermPure_zeroTerm, hst_eval, hg18ToStack, encSeq]
      have hxs_eval : evalTermPure ρ xsTerm = encSeq xs := by
        dsimp only [xsTerm, stTerm]; rw [evalTermPure_seqHeadTerm, hst_eval]; simp [hg18ToStack, encSeq]
      have hkbar_eval : evalTermPure ρ kbarTerm = encSeq (ghatKnownBar ss xs) := by
        dsimp only [kbarTerm]
        refine (evalTermPure_seqFilterTerm ρ _ ssTerm ss hss).trans (congrArg encSeq ?_)
        refine list_filter_congr_mem fun x _ => ?_
        have hm := evalSharp_seqMemForm_iff (consEnv x ρ) (.var 0) (xsTerm.rename Fin.succ) xs
          ((evalTermPure_weaken x ρ xsTerm).trans hxs_eval)
        dsimp only [evalSharp]
        exact congrArg Bool.not (Bool.eq_iff_iff.mpr (by simpa [evalTermPure_var, consEnv_zero] using hm))
      have hus_eval : evalTermPure ρ usTerm = encSeq (ghatUnknowns ss xs) := by
        dsimp only [usTerm]
        refine (evalTermPure_seqFilterTerm ρ _ _ xs hxs_eval).trans (congrArg encSeq ?_)
        refine list_filter_congr_mem fun x _ => ?_
        have hm := evalSharp_seqMemForm_iff (consEnv x ρ) (.var 0) (ssTerm.rename Fin.succ) ss
          ((evalTermPure_weaken x ρ ssTerm).trans hss)
        dsimp only [evalSharp]
        exact congrArg Bool.not (Bool.eq_iff_iff.mpr (by simpa [evalTermPure_var, consEnv_zero] using hm))
      have hisBad_eq : evalSharp ρ isBadF =
          ghatIsBadEnd I ρ ss (evalTermPure ρ pTerm) ⟨r_st, .subset xs, tup_st⟩ := by
        have hall_eq : evalSharp ρ allSrcXsF =
            xs.all (fun x => evalSharp (consEnv x ρ) (eolIsSourceForm I)) :=
          Bool.eq_iff_iff.mpr (by rw [evalSharp_seqAllForm_iff ρ _ xsTerm xs hxs_eval, List.all_eq_true])
        have hus_lt : evalSharp ρ usLenLtF = decide ((ghatUnknowns ss xs).length < evalTermPure ρ pTerm) := by
          apply Bool.eq_iff_iff.mpr
          simp only [usLenLtF, evalSharp, Bool.not_eq_true', Bool.eq_false_iff, Ne,
            evalTermPure_seqLenTerm ρ usTerm _ hus_eval, decide_eq_true_eq, Nat.not_le]
        dsimp only [isBadF, ghatIsBadEnd]
        change (evalSharp ρ isSubF && (evalSharp ρ allSrcXsF && evalSharp ρ usLenLtF)) = _
        rw [hsubT, hall_eq, hus_lt, Bool.true_and]
      have hcan_eq : evalSharp ρ (.conj isBadF isCanF) =
          (ghatIsBadEnd I ρ ss (evalTermPure ρ pTerm) ⟨r_st, .subset xs, tup_st⟩ &&
            (dirSucc == (r_st % 2 == 1))) := by
        change (evalSharp ρ isBadF && evalSharp ρ isCanF) = _
        rw [hisBad_eq, hisCan]
      rw [hcan_eq]
      by_cases hcan : (ghatIsBadEnd I ρ ss (evalTermPure ρ pTerm) ⟨r_st, .subset xs, tup_st⟩ &&
          (dirSucc == (r_st % 2 == 1))) = true
      · rw [hcan]; simp only [↓reduceIte]
        rw [show (HG18Vertex.subset xs).subsetElems = xs from rfl]
        have hbad_mem : ghatIsBadEnd I ρ ss (evalTermPure ρ pTerm) ⟨r_st, .subset xs, tup_st⟩ = true := by
          simp only [Bool.and_eq_true] at hcan; exact hcan.1
        simp only [ghatIsBadEnd, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hbad_mem
        have hkb_ne_iff : ((ghatKnownBar ss xs).isEmpty = true) ↔ evalTermPure ρ kbarTerm = 0 := by
          rw [hkbar_eval, encSeq_eq_zero_iff, List.isEmpty_iff]
        have hdrop_eq : evalSharp ρ (.conj (.le oneTerm (seqHeadTerm aTerm))
            (.disj (.eq kbarTerm zeroTerm)
              (.neg (.le (seqLastTerm (seqHeadTerm (seqTailTerm (seqTailTerm aTerm)))) (seqLastTerm kbarTerm))))) =
            (decide (1 ≤ r_st) && ((ghatKnownBar ss xs).isEmpty ||
              decide ((ghatKnownBar ss xs).reverse.head! < tup_st.reverse.head!))) := by
          apply Bool.eq_iff_iff.mpr
          simp only [evalSharp, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, Ne,
            decide_eq_true_eq, evalTermPure_oneTerm, hr_eval, evalTermPure_zeroTerm, ← hkb_ne_iff]
          constructor
          · rintro ⟨hr1, hemp | hlt⟩
            · exact ⟨hr1, Or.inl hemp⟩
            · by_cases hkb : ghatKnownBar ss xs = []
              · exact ⟨hr1, Or.inl (List.isEmpty_iff.mpr hkb)⟩
              · have hne_t : tup_st ≠ [] := fun h => by rw [h, List.length_nil] at hlen_t; omega
                rw [evalTermPure_seqLastTerm ρ _ htup_eval hne_t,
                  evalTermPure_seqLastTerm ρ kbarTerm hkbar_eval hkb] at hlt
                exact ⟨hr1, Or.inr (Nat.lt_of_not_le hlt)⟩
          · rintro ⟨hr1, hemp | hlt⟩
            · exact ⟨hr1, Or.inl hemp⟩
            · by_cases hkb : ghatKnownBar ss xs = []
              · exact ⟨hr1, Or.inl (List.isEmpty_iff.mpr hkb)⟩
              · refine ⟨hr1, Or.inr fun hle => ?_⟩
                have hne_t : tup_st ≠ [] := fun h => by rw [h, List.length_nil] at hlen_t; omega
                rw [evalTermPure_seqLastTerm ρ _ htup_eval hne_t,
                  evalTermPure_seqLastTerm ρ kbarTerm hkbar_eval hkb] at hle
                omega
        change evalTermPure ρ (condSharp (.conj (.le oneTerm (seqHeadTerm aTerm)) (.disj (.eq kbarTerm zeroTerm)
            (.neg (.le (seqLastTerm (seqHeadTerm (seqTailTerm (seqTailTerm aTerm)))) (seqLastTerm kbarTerm)))))
            _ _) = _
        rw [evalTermPure_condSharp, hdrop_eq]
        cases hdrop : decide (1 ≤ r_st) && ((ghatKnownBar ss xs).isEmpty ||
            decide ((ghatKnownBar ss xs).reverse.head! < tup_st.reverse.head!))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hadd_eq : evalSharp ρ (.disj (.conj (.neg (.le oneTerm (seqHeadTerm aTerm)))
                (.le oneTerm (seqLenTerm usTerm)))
              (.conj (.le oneTerm (seqHeadTerm aTerm))
                (.conj (.neg (.eq kbarTerm zeroTerm))
                  (.le (seqLastTerm (seqHeadTerm (seqTailTerm (seqTailTerm aTerm)))) (seqLastTerm kbarTerm))))) =
              ((!decide (1 ≤ r_st) && decide (1 ≤ (ghatUnknowns ss xs).length)) ||
                (decide (1 ≤ r_st) && !(ghatKnownBar ss xs).isEmpty &&
                  decide (tup_st.reverse.head! ≤ (ghatKnownBar ss xs).reverse.head!))) := by
            apply Bool.eq_iff_iff.mpr
            simp only [evalSharp, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, Ne,
              decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_le, evalTermPure_oneTerm, hr_eval,
              evalTermPure_seqLenTerm ρ usTerm _ hus_eval, evalTermPure_zeroTerm, ← hkb_ne_iff]
            constructor
            · rintro (⟨h0, hu⟩ | ⟨hr1, hkb_ne_b, hle⟩)
              · exact Or.inl ⟨h0, hu⟩
              · have hkb_f : (ghatKnownBar ss xs).isEmpty = false := Bool.eq_false_iff.mpr hkb_ne_b
                have hkb_ne : ghatKnownBar ss xs ≠ [] := List.isEmpty_eq_false_iff.mp hkb_f
                have hne_t : tup_st ≠ [] := fun h => by rw [h, List.length_nil] at hlen_t; omega
                rw [evalTermPure_seqLastTerm ρ _ htup_eval hne_t,
                  evalTermPure_seqLastTerm ρ kbarTerm hkbar_eval hkb_ne] at hle
                exact Or.inr ⟨⟨hr1, hkb_ne_b⟩, hle⟩
            · rintro (⟨h0, hu⟩ | ⟨⟨hr1, hkb_ne_b⟩, hle⟩)
              · exact Or.inl ⟨h0, hu⟩
              · have hkb_f : (ghatKnownBar ss xs).isEmpty = false := Bool.eq_false_iff.mpr hkb_ne_b
                have hkb_ne : ghatKnownBar ss xs ≠ [] := List.isEmpty_eq_false_iff.mp hkb_f
                have hne_t : tup_st ≠ [] := fun h => by rw [h, List.length_nil] at hlen_t; omega
                refine Or.inr ⟨hr1, hkb_ne_b, ?_⟩
                rw [evalTermPure_seqLastTerm ρ _ htup_eval hne_t,
                  evalTermPure_seqLastTerm ρ kbarTerm hkbar_eval hkb_ne]
                exact hle
          change evalTermPure ρ (condSharp (.disj (.conj (.neg (.le oneTerm (seqHeadTerm aTerm)))
              (.le oneTerm (seqLenTerm usTerm))) (.conj (.le oneTerm (seqHeadTerm aTerm))
              (.conj (.neg (.eq kbarTerm zeroTerm))
                (.le (seqLastTerm (seqHeadTerm (seqTailTerm (seqTailTerm aTerm)))) (seqLastTerm kbarTerm)))))
              _ aTerm) = _
          rw [evalTermPure_condSharp, hadd_eq]
          cases hadd : (!decide (1 ≤ r_st) && decide (1 ≤ (ghatUnknowns ss xs).length)) ||
              (decide (1 ≤ r_st) && !(ghatKnownBar ss xs).isEmpty &&
                decide (tup_st.reverse.head! ≤ (ghatKnownBar ss xs).reverse.head!))
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ha
          · simp only [↓reduceIte]
            simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
              decide_eq_false_iff_not, Nat.not_le] at hadd
            have hadd' : (r_st = 0 ∧ 1 ≤ (ghatUnknowns ss xs).length) ∨
                (1 ≤ r_st ∧ (ghatKnownBar ss xs).isEmpty = false) := by
              rcases hadd with ⟨h0, hu⟩ | ⟨⟨h1, hne_b⟩, _⟩
              · exact Or.inl ⟨Nat.lt_one_iff.mp h0, hu⟩
              · exact Or.inr ⟨h1, hne_b⟩
            obtain ⟨hkb_ne, _, _, _⟩ := ghatAdd_spec hpw_ss hpw_xs hlen_xs hrp hbad_mem.2 hadd'
            have hj_eval : evalTermPure ρ (seqLastTerm kbarTerm) = (ghatKnownBar ss xs).reverse.head! :=
              evalTermPure_seqLastTerm ρ kbarTerm hkbar_eval hkb_ne
            change evalTermPure ρ (encSeq3Term (succTerm (seqHeadTerm aTerm))
              (seqSingletonTerm (seqSortTerm (seqConsTerm (seqLastTerm kbarTerm) xsTerm)))
              (seqAppendTerm (seqHeadTerm (seqTailTerm (seqTailTerm aTerm)))
                (seqSingletonTerm (seqLastTerm kbarTerm)))) = _
            rw [evalTermPure_encSeq3Term, evalTermPure_succTerm, hr_eval, evalTermPure_seqSingletonTerm,
              evalTermPure_seqSortTerm ρ _ ((ghatKnownBar ss xs).reverse.head! :: xs)
                (by rw [evalTermPure_seqConsTerm, hj_eval, hxs_eval]; rfl),
              evalTermPure_seqAppendTerm ρ _ _ tup_st [(ghatKnownBar ss xs).reverse.head!] htup_eval
                (by rw [evalTermPure_seqSingletonTerm, hj_eval])]
            rfl
        · simp only [↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hdrop
          have hne_t : tup_st ≠ [] := fun h => by rw [h, List.length_nil] at hlen_t; omega
          have hlast_eval : evalTermPure ρ (seqLastTerm (seqHeadTerm (seqTailTerm (seqTailTerm aTerm)))) =
              tup_st.reverse.head! := evalTermPure_seqLastTerm ρ _ htup_eval hne_t
          change evalTermPure ρ (encSeq3Term (predTerm (seqHeadTerm aTerm))
            (seqSingletonTerm (seqFilterTerm (.neg (.eq (.var 0)
              ((seqLastTerm (seqHeadTerm (seqTailTerm (seqTailTerm aTerm)))).rename Fin.succ))) xsTerm))
            (seqDropLastTerm (seqHeadTerm (seqTailTerm (seqTailTerm aTerm))))) = _
          rw [evalTermPure_encSeq3Term, evalTermPure_predTerm, hr_eval, evalTermPure_seqSingletonTerm,
            evalTermPure_seqFilterTerm ρ _ xsTerm xs hxs_eval,
            evalTermPure_seqDropLastTerm ρ _ htup_eval hne_t]
          refine congrArg (fun u => encSeq [r_st - 1, encSeq [encSeq u], encSeq tup_st.reverse.tail.reverse]) ?_
          refine list_filter_congr_mem fun x _ => ?_
          simp only [evalSharp, Bool.not_eq_true', evalTermPure_var, consEnv_zero, evalTermPure_weaken, hlast_eval]
          cases h : decide (x = tup_st.reverse.head!) <;> simp_all
      · have hcan' : (ghatIsBadEnd I ρ ss (evalTermPure ρ pTerm) ⟨r_st, .subset xs, tup_st⟩ &&
            (dirSucc == (r_st % 2 == 1))) = false := Bool.eq_false_iff.mpr hcan
        rw [hcan']; simp only [Bool.false_eq_true, ↓reduceIte]
        have hv_val' : (HG18Vertex.subset xs).Valid I ρ (ss ++ tup_st).length := by
          rw [List.length_append, hlen_t]; exact ⟨hlen_xs, h1_xs, hpw_xs, hact_xs⟩
        let effDirF := if dirSucc then .neg (isOddForm (seqHeadTerm aTerm)) else isOddForm (seqHeadTerm aTerm)
        have hdyn := (evalTermPure_glStackStepDynTerm effDirF stTerm
          (seqAppendTerm ssTerm (seqHeadTerm (seqTailTerm (seqTailTerm aTerm)))) I ρ (ss ++ tup_st) happ).2
          (.subset xs) hst_eval hv_val'
        dsimp only [effDirF] at hdyn
        rw [heffDir] at hdyn
        rw [evalTermPure_encSeq3Term, hr_eval, hdyn, htup_eval,
          ← glStackStep_equiv_hg18 hmc (xor dirSucc (r_st % 2 == 1)) hv_val']
        rfl

/-- Single-source `Ĝ_k^p` End-of-Line reduction `ghatEoL ssTerm pEffTerm pCapTerm I` (`HG18 §4.2`),
built on `In := eolNormalize I` by swapping `0 ↔ (0, {ss}, [])`. -/
def ghatEoL {ctx : Nat} (ssTerm pEffTerm pCapTerm : PV1Term false ctx)
    (I : PV1EndOfLineInstance ctx) : PV1EndOfLineInstance ctx :=
  let In := eolNormalize I
  let ssRen := ssTerm.rename Fin.succ
  let pEffRen := pEffTerm.rename Fin.succ
  let startEnc := encSeq3Term zeroTerm (seqSingletonTerm ssRen) zeroTerm
  let phi := swapZeroTerm (.var 0) startEnc
  let Iw := eolWeaken In
  { bound := ghatBoundTerm ssTerm pCapTerm In.bound
    predRaw := swapZeroTerm (ghatRawStepTerm false phi ssRen pEffRen Iw) startEnc
    succRaw := swapZeroTerm (ghatRawStepTerm true phi ssRen pEffRen Iw) startEnc }

/-- Pure `PV₁` witness extractor mapping a `ghatEoL` solution back to `[badSrc]` or `k` sinks or `p` sources. -/
def ghatWitExtract {ctx : Nat} (ssTerm pEffTerm : PV1Term false ctx)
    (I : PV1EndOfLineInstance ctx) : PV1Term false (ctx + 1) :=
  let ssRen := ssTerm.rename Fin.succ
  let ssRen2 := ssRen.rename Fin.succ
  let pEffRen := pEffTerm.rename Fin.succ
  let Iw := eolWeaken I
  let allSrc := seqAllForm (eolIsSourceForm Iw) ssRen
  let startEnc := encSeq3Term zeroTerm (seqSingletonTerm ssRen) zeroTerm
  let a := swapZeroTerm (.var 0) startEnc
  let st := seqHeadTerm (seqTailTerm a)
  let xs := seqHeadTerm st
  let us := seqFilterTerm (.neg (seqMemForm (.var 0) ssRen2)) xs
  condSharp allSrc
    (condSharp (seqAllForm (eolIsSinkForm Iw) xs)
      (seqTakeTerm xs (seqLenTerm ssRen))
      (seqTakeTerm us pEffRen))
    (seqSingletonTerm (seqHeadTerm (seqFilterTerm (.neg (eolIsSourceForm Iw)) ssRen)))

/-- Helper: weakening preserves `GHatState.Valid`. -/
theorem ghatStateValid_weaken {ctx : Nat} {I : PV1EndOfLineInstance ctx} {ρ : Fin ctx → Nat} (a : Nat)
    {ss : List Nat} {p : Nat} {st : GHatState} :
    st.Valid (eolWeaken I) (consEnv a ρ) ss p ↔ st.Valid I ρ ss p := by
  simp only [GHatState.Valid, hg18Vertex_valid_weaken a]

/-- Helper: weakening preserves `glStepRec false`. -/
theorem glStepRec_weaken {ctx : Nat} (dirSucc : Bool) (I : PV1EndOfLineInstance ctx)
    (ρ : Fin ctx → Nat) (a : Nat) :
    ∀ v : HG18Vertex, glStepRec false dirSucc (eolWeaken I) (consEnv a ρ) v = glStepRec false dirSucc I ρ v
  | .subset xs => by
      have hs := fun x => eolWeaken_sem_iff I ρ a x
      have he := fun x => eolWeaken_eval I ρ a x
      have hfP := list_filter_congr_mem (L := xs) fun x _ => (hs x).2.2.2.2.1
      have hfS := list_filter_congr_mem (L := xs) fun x _ => (hs x).2.2.1
      have hfT := list_filter_congr_mem (L := xs) fun x _ => (hs x).2.2.2.1
      have hmS := List.map_congr_left (l := xs) fun x _ => (he x).2.2
      have hmP := List.map_congr_left (l := xs) fun x _ => (he x).2.1
      dsimp only [glStepRec]
      rw [hfP, hfS, hfT, hmS, hmP]
  | .stack ps z => by
      have h0 := glStepRec_weaken false I ρ a z
      have h1 := glStepRec_weaken true I ρ a z
      dsimp only [glStepRec]
      rw [h0, h1]

/-- Helper: weakening preserves `ghatSemStep`. -/
theorem ghatSemStep_weaken {ctx : Nat} (dirSucc : Bool) (In : PV1EndOfLineInstance ctx)
    (ρ : Fin ctx → Nat) (a : Nat) (ss : List Nat) (p : Nat) (st : GHatState) :
    ghatSemStep dirSucc (eolWeaken In) (consEnv a ρ) ss p st = ghatSemStep dirSucc In ρ ss p st := by
  have hb : ghatIsBadEnd (eolWeaken In) (consEnv a ρ) ss p st = ghatIsBadEnd In ρ ss p st := by
    cases hv : st.v <;> simp [ghatIsBadEnd, hv]
    congr 1; apply congrArg (List.all _)
    funext x; exact (eolWeaken_sem_iff In ρ a x).2.2.1
  dsimp only [ghatSemStep]
  rw [hb, glStepRec_weaken]

/-- Exact single-step evaluation of `ghatEoL` without unfolding inner `ghatRawStepTerm` ASTs. -/
theorem evalTermPure_ghatEoL_step {ctx : Nat} (ssTerm pEffTerm pCapTerm : PV1Term false ctx)
    (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) (dirS : Bool) (a : Nat) :
    let In := eolNormalize I
    let ssRen := ssTerm.rename Fin.succ
    let pEffRen := pEffTerm.rename Fin.succ
    let startT := encSeq3Term zeroTerm (seqSingletonTerm ssRen) zeroTerm
    let phiT := swapZeroTerm (.var 0) startT
    let v1 := evalTermPure (consEnv a ρ) startT
    let raw := evalTermPure (consEnv a ρ) (ghatRawStepTerm dirS phiT ssRen pEffRen (eolWeaken In))
    evalTermPure (consEnv a ρ)
        (if dirS then (ghatEoL ssTerm pEffTerm pCapTerm I).succ
         else (ghatEoL ssTerm pEffTerm pCapTerm I).pred) =
      Nat.min (if raw = 0 then v1 else if raw = v1 then 0 else raw)
        (evalTermPure ρ (ghatEoL ssTerm pEffTerm pCapTerm I).bound) := by
  cases dirS <;>
    simp only [ghatEoL, PV1EndOfLineInstance.pred, PV1EndOfLineInstance.succ, ↓reduceIte, Bool.false_eq_true,
      evalTermPure_minTerm, evalTermPure_weaken, evalTermPure_swapZeroTerm]

/-- Soundness (`ghatEoL_extract_witness`): every `ghatEoL` solution extracts `[badSrc]`, `|ss|` sinks,
or `p` unknown sources of `I` via `ghatWitExtract`. -/
theorem ghatEoL_extract_witness {ctx : Nat} (ssTerm pEffTerm pCapTerm : PV1Term false ctx)
    (I : PV1EndOfLineInstance ctx) (ρ : Fin ctx → Nat) (ss : List Nat)
    (hss : evalTermPure ρ ssTerm = encSeq ss) (hpw : ss.Pairwise (· < ·)) (hne : ss ≠ [])
    (hbd : ∀ s ∈ ss, s ≤ evalTermPure ρ I.bound)
    (hp1 : 1 ≤ evalTermPure ρ pEffTerm)
    (hp_cap : evalTermPure ρ pEffTerm ≤ bitLen (evalTermPure ρ pCapTerm) + 1)
    (z : Nat) (hz : (ghatEoL ssTerm pEffTerm pCapTerm I).IsSolution ρ z) :
    ∃ xs : List Nat,
      evalTermPure (consEnv z ρ) (ghatWitExtract ssTerm pEffTerm I) = encSeq xs ∧
      ((∃ s ∈ ss, xs = [s] ∧ (¬ I.HasOut ρ s ∨ I.HasIn ρ s)) ∨
       (xs.length = ss.length ∧ xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, eolIsSink I ρ x) ∨
       (xs.length = evalTermPure ρ pEffTerm ∧ xs.Pairwise (· < ·) ∧
         ∀ x ∈ xs, x ∉ ss ∧ eolIsSource I ρ x)) := by
  let In := eolNormalize I
  let G := ghatEoL ssTerm pEffTerm pCapTerm I
  let p := evalTermPure ρ pEffTerm
  have hmc := eolNormalize_mutuallyConsistent I ρ
  let startEnc := ghatEncState (ghatStart ss)
  have hstart_eq : evalTermPure (consEnv z ρ)
      (encSeq3Term zeroTerm (seqSingletonTerm (ssTerm.rename Fin.succ)) zeroTerm) = startEnc := by
    simp only [evalTermPure_encSeq3Term, evalTermPure_zeroTerm, evalTermPure_seqSingletonTerm,
      evalTermPure_weaken, hss, startEnc, ghatEncState, ghatStart, hg18ToStack, List.map_cons, List.map_nil]
    rfl
  let phi : Nat → Nat := fun a => if a = 0 then startEnc else if a = startEnc then 0 else a
  have hphi_inv : ∀ a, phi (phi a) = a := fun a => by dsimp only [phi]; split_ifs <;> simp_all
  have hphi_inj : ∀ a b, phi a = phi b → a = b := fun a b h => by rw [← hphi_inv a, ← hphi_inv b, h]
  let ssRen := ssTerm.rename Fin.succ
  let ssRen2 := ssRen.rename Fin.succ
  let pEffRen := pEffTerm.rename Fin.succ
  let startT := encSeq3Term zeroTerm (seqSingletonTerm ssRen) zeroTerm
  let phiT := swapZeroTerm (.var 0) startT
  have hss_w : ∀ a, evalTermPure (consEnv a ρ) ssRen = encSeq ss := fun a =>
    (evalTermPure_weaken a ρ ssTerm).trans hss
  have hp_w : ∀ a, evalTermPure (consEnv a ρ) pEffRen = p := fun a =>
    evalTermPure_weaken a ρ pEffTerm
  have hstart_w : ∀ a, evalTermPure (consEnv a ρ) startT = startEnc := fun a => by
    simp only [startT, evalTermPure_encSeq3Term, evalTermPure_zeroTerm, evalTermPure_seqSingletonTerm,
      hss_w a, startEnc, ghatEncState, ghatStart, hg18ToStack, List.map_cons, List.map_nil]; rfl
  have hphi_eval : ∀ a, evalTermPure (consEnv a ρ) phiT = phi a := fun a => by
    simp [phiT, hstart_w a, phi]
  have hall_eq : ∀ (J : PV1EndOfLineInstance ctx) (a : Nat),
      (∀ s, evalSharp (consEnv s ρ) (eolIsSourceForm J) = evalSharp (consEnv s ρ) (eolIsSourceForm I)) →
      evalSharp (consEnv a ρ) (seqAllForm (eolIsSourceForm (eolWeaken J)) ssRen) =
        ss.all (fun s => evalSharp (consEnv s ρ) (eolIsSourceForm I)) := fun J a hJI => by
    apply Bool.eq_iff_iff.mpr
    rw [evalSharp_seqAllForm_iff _ _ _ ss (hss_w a), List.all_eq_true]
    exact ⟨fun h s hs => by have h' := h s hs; rwa [(eolWeaken_sem_iff _ _ _ _).2.2.1, hJI] at h',
      fun h s hs => by rw [(eolWeaken_sem_iff _ _ _ _).2.2.1, hJI]; exact h s hs⟩
  cases hsrc_ok : ss.all (fun s => evalSharp (consEnv s ρ) (eolIsSourceForm I))
  · let bad := ss.filter (fun s => !(evalSharp (consEnv s ρ) (eolIsSourceForm I)))
    have hbad_ne : bad ≠ [] := fun he => by
      rw [List.all_eq_true.mpr fun s hs => Bool.eq_true_of_not_eq_false fun hc =>
        absurd (List.mem_filter.mpr ⟨hs, by simp [hc]⟩) (he ▸ List.not_mem_nil)] at hsrc_ok
      cases hsrc_ok
    have hwit : evalTermPure (consEnv z ρ) (ghatWitExtract ssTerm pEffTerm I) = encSeq [bad.head!] := by
      dsimp only [ghatWitExtract]
      rw [evalTermPure_condSharp, hall_eq I z (fun _ => rfl), hsrc_ok]
      simp only [Bool.false_eq_true, ↓reduceIte, evalTermPure_seqSingletonTerm, evalTermPure_seqHeadTerm]
      rw [evalTermPure_seqFilterTerm _ _ _ ss (hss_w z), list_filter_congr_mem
        (Q := fun s => !(evalSharp (consEnv s ρ) (eolIsSourceForm I))) fun s _ => by
          dsimp only [evalSharp]; rw [(eolWeaken_sem_iff I ρ z s).2.2.1]]
      change encSeq [fstNat (encSeq bad)] = encSeq [bad.head!]
      cases hL : bad with
      | nil => exact absurd hL hbad_ne
      | cons _ _ => simp [encSeq]
    obtain ⟨hms, hns⟩ := List.mem_filter.mp (List.head!_mem_self hbad_ne)
    simp only [Bool.not_eq_true'] at hns
    refine ⟨[bad.head!], hwit, Or.inl ⟨bad.head!, hms, rfl, ?_⟩⟩
    have decI : Decidable (I.HasIn ρ bad.head!) := by dsimp only [PV1EndOfLineInstance.HasIn]; exact inferInstance
    exact decI.byCases Or.inr fun hni => Or.inl fun hO =>
      by rw [(evalSharp_eolClass_iff I ρ _).1.mpr ⟨hbd _ hms, hni, hO⟩] at hns; cases hns
  · have hsrc_all : ∀ s ∈ ss, eolIsSource In ρ s := fun s hs => (evalSharp_eolClass_iff In ρ s).1.mp
      ((evalSharp_eolNormalize_forms I ρ s).1.trans (List.all_eq_true.mp hsrc_ok s hs))
    have hsrc_form_all : ∀ s ∈ ss, evalSharp (consEnv s ρ) (eolIsSourceForm In) = true := fun s hs =>
      (evalSharp_eolClass_iff In ρ s).1.mpr (hsrc_all s hs)
    have hst0_val : (ghatStart ss).Valid In ρ ss p := by
      refine ⟨hp1, ⟨rfl, List.length_pos_of_ne_nil hne, hpw, fun s hs =>
        ⟨(hsrc_all s hs).1, Or.inr (hsrc_all s hs).2.2⟩⟩, rfl, List.Pairwise.nil, fun _ h => by cases h⟩
    have hstate_le : ∀ st : GHatState, st.Valid In ρ ss p →
        ghatEncState st ≤ evalTermPure ρ G.bound := fun st hv => by
      change ghatEncState st ≤ evalTermPure ρ (ghatBoundTerm ssTerm pCapTerm In.bound)
      exact ghatEncState_le_ghatBound (In := In) ρ ssTerm pCapTerm ss hss (fun s hs => hbd s hs) hp_cap hv
    have hstep_pred_succ : ∀ (dirS : Bool) (a : Nat),
        evalTermPure (consEnv a ρ) (if dirS then G.succ else G.pred) =
          Nat.min (phi (evalTermPure (consEnv a ρ) (ghatRawStepTerm dirS phiT ssRen pEffRen (eolWeaken In))))
            (evalTermPure ρ G.bound) := fun dirS a => by
      dsimp only [G]
      rw [evalTermPure_ghatEoL_step ssTerm pEffTerm pCapTerm I ρ dirS a, hstart_w a]
    have hstep_valid : ∀ (dirS : Bool) (a : Nat) (st : GHatState),
        phi a = ghatEncState st → st.Valid In ρ ss p →
        evalTermPure (consEnv a ρ) (if dirS then G.succ else G.pred) =
          phi (ghatEncState (ghatSemStep dirS In ρ ss p st)) := fun dirS a st hpa hv => by
      have hsrcW : evalSharp (consEnv a ρ) (seqAllForm (eolIsSourceForm (eolWeaken In)) ssRen) = true :=
        (hall_eq In a fun s => (evalSharp_eolNormalize_forms I ρ s).1).trans hsrc_ok
      have hvW : st.Valid (eolWeaken In) (consEnv a ρ) ss (evalTermPure (consEnv a ρ) pEffRen) :=
        (ghatStateValid_weaken a).mpr (by rw [hp_w a]; exact hv)
      have hmcW : MutuallyConsistentGraph (eolWeaken In) (consEnv a ρ) := fun w hwB => by
        have hw := eolWeaken_eval In ρ a
        have hwB' : w ≤ evalTermPure ρ In.bound := by simpa [(hw w).1] using hwB
        constructor <;> intro hne_w
        · rw [(hw w).2.2] at hne_w ⊢; rw [(hw _).2.1]; exact (hmc w hwB').1 hne_w
        · rw [(hw w).2.1] at hne_w ⊢; rw [(hw _).2.2]; exact (hmc w hwB').2 hne_w
      have hraw := (evalTermPure_ghatRawStepTerm dirS phiT ssRen pEffRen (eolWeaken In) (consEnv a ρ) ss
        (hss_w a)).2 hmcW hpw st hsrcW (by rw [hphi_eval, hpa]) hvW
      rw [hp_w a, ghatSemStep_weaken] at hraw
      rw [hstep_pred_succ dirS a, hraw]
      exact Nat.min_eq_left (by
        have ha := hstate_le _ (ghatSemStep_valid_pres dirS hmc hpw hsrc_form_all hv)
        dsimp only [phi]; split_ifs
        · exact hstate_le _ hst0_val
        · exact Nat.zero_le _
        · exact ha)
    have hstart_ne0 : startEnc ≠ 0 := by
      dsimp only [startEnc, ghatEncState, ghatStart, hg18ToStack, List.map_cons, List.map_nil]
      change seqConsNat 0 (encSeq [encSeq [encSeq ss], 0]) ≠ 0
      have := four_le_seqConsNat 0 (encSeq [encSeq [encSeq ss], 0])
      omega
    have h0_src := ghatStart_isSource hmc hpw hne hp1 hsrc_form_all
    have h0_out : G.HasOut ρ 0 := by
      let st1 := ghatSemStep true In ρ ss p (ghatStart ss)
      have hs0 := hstep_valid true 0 (ghatStart ss) (by simp [phi, startEnc]) hst0_val
      have hp1_step := hstep_valid false (phi (ghatEncState st1)) st1 (hphi_inv _)
        (ghatSemStep_valid_pres true hmc hpw hsrc_form_all hst0_val)
      have hmc1 : ghatSemStep false In ρ ss p st1 = ghatStart ss :=
        ghatSemStep_mutuallyConsistent true hmc hpw hsrc_form_all hst0_val h0_src.2
      simp only [↓reduceIte] at hs0
      simp only [Bool.false_eq_true, ↓reduceIte] at hp1_step
      refine ⟨fun heq => h0_src.2 (ghatEncState_injective (hphi_inj _ _ (by
        rw [← hs0, heq, show ghatEncState (ghatStart ss) = startEnc from rfl]
        dsimp only [phi]; simp [hstart_ne0]))),
        by rw [hs0, hp1_step, hmc1, show ghatEncState (ghatStart ss) = startEnc from rfl]
           dsimp only [phi]; simp [hstart_ne0]⟩
    have hz_ne0 : z ≠ 0 := by
      rintro rfl
      rcases hz.2 with ⟨_, hno | hi⟩ | ⟨hn, _⟩
      · exact hno h0_out
      · exact hi.1 (by
          have hp0 := hstep_valid false 0 (ghatStart ss) (by simp [phi, startEnc]) hst0_val
          simp only [Bool.false_eq_true, ↓reduceIte] at hp0
          rw [hp0, h0_src.1]; simp [phi, startEnc, hstart_ne0])
      · exact hn rfl
    have hz_io := hz.2.elim (fun h => absurd h.1 hz_ne0) (·.2)
    have hst_val : evalSharp (consEnv z ρ) (ghatStateValidForm phiT ssRen pEffRen (eolWeaken In)) = true := by
      cases hs : evalSharp (consEnv z ρ) (ghatStateValidForm phiT ssRen pEffRen (eolWeaken In))
      · exfalso
        have hf : ∀ d : Bool, evalTermPure (consEnv z ρ) (if d then G.succ else G.pred) = z := fun d => by
          have h1 := (evalTermPure_ghatRawStepTerm d phiT ssRen pEffRen (eolWeaken In) (consEnv z ρ) ss
            (hss_w z)).1 (by simp [evalSharp, hs])
          have hps := hstep_pred_succ d z
          rw [h1, hphi_eval, hphi_inv] at hps; exact hps.trans (Nat.min_eq_left hz.1)
        rcases hz_io with ⟨hI, _⟩ | ⟨hO, _⟩; exact hI.1 (hf false); exact hO.1 (hf true)
      · rfl
    obtain ⟨st, hst_enc, hst_w⟩ := (evalSharp_ghatStateValidForm_iff (consEnv z ρ) phiT ssRen pEffRen
      (eolWeaken In) ss (hss_w z)).mp hst_val
    rw [hp_w z] at hst_w
    have hv_st : st.Valid In ρ ss p := (ghatStateValid_weaken z).mp hst_w
    rw [hphi_eval] at hst_enc
    have hst_ne0 : st ≠ ghatStart ss := fun heq => hz_ne0 (hphi_inj z 0 (by rw [hst_enc, heq]; simp [phi, startEnc]))
    have hdir_iff : ∀ dirS : Bool, ghatSemStep dirS In ρ ss p st ≠ st ↔
        (if dirS then G.HasOut ρ z else G.HasIn ρ z) := fun dirS =>
      ⟨fun hne_st => by
        let st' := ghatSemStep dirS In ρ ss p st
        have ha' := hstep_valid dirS z st hst_enc hv_st
        have hne_z : evalTermPure (consEnv z ρ) (if dirS then G.succ else G.pred) ≠ z := fun heq =>
          hne_st (ghatEncState_injective (hphi_inj _ _ (by rw [← ha', heq, ← hst_enc, hphi_inv])))
        have hback := hstep_valid (!dirS) (evalTermPure (consEnv z ρ) (if dirS then G.succ else G.pred)) st'
          (by rw [ha', hphi_inv]) (ghatSemStep_valid_pres dirS hmc hpw hsrc_form_all hv_st)
        rw [ghatSemStep_mutuallyConsistent dirS hmc hpw hsrc_form_all hv_st hne_st, ← hst_enc, hphi_inv] at hback
        cases dirS <;> exact ⟨hne_z, hback⟩,
      fun hIO heq => by
        have hstep := hstep_valid dirS z st hst_enc hv_st
        rw [heq, ← hst_enc, hphi_inv] at hstep
        cases dirS <;> exact hIO.1 hstep⟩
    have hst_end : (ghatSemStep false In ρ ss p st = st ∧ ghatSemStep true In ρ ss p st ≠ st) ∨
        (ghatSemStep true In ρ ss p st = st ∧ ghatSemStep false In ρ ss p st ≠ st) :=
      hz_io.elim
        (fun ⟨hI, hO⟩ => Or.inr ⟨if h : ghatSemStep true In ρ ss p st = st then h else absurd ((hdir_iff true).mp h) hO,
          (hdir_iff false).mpr hI⟩)
        (fun ⟨hO, hI⟩ => Or.inl
          ⟨if h : ghatSemStep false In ρ ss p st = st then h else absurd ((hdir_iff false).mp h) hI,
          (hdir_iff true).mpr hO⟩)
    obtain ⟨xs, hxs_st, hend_spec⟩ : ∃ xs : List Nat, st.v = .subset xs ∧
        ((∀ x ∈ xs, evalSharp (consEnv x ρ) (eolIsSinkForm In) = true) ∨
         ((∀ x ∈ xs, evalSharp (consEnv x ρ) (eolIsSourceForm In) = true) ∧
           p ≤ (ghatUnknowns ss xs).length)) := by
      rcases hst_end with h | h
      · obtain ⟨xs, hv, hr⟩ := ghatSemStep_endpoint_spec false hmc hpw hne hv_st h.1 (by simpa using h.2)
        exact ⟨xs, hv, hr.elim (fun ⟨_, h0⟩ => absurd h0 hst_ne0) id⟩
      · obtain ⟨xs, hv, hr⟩ := ghatSemStep_endpoint_spec true hmc hpw hne hv_st h.1 (by simpa using h.2)
        exact ⟨xs, hv, hr.elim (fun ⟨hc, _⟩ => by cases hc) id⟩
    have hxs_only : (∀ x ∈ xs, evalSharp (consEnv x ρ) (eolIsSinkForm I) = true) ∨
        ((∀ x ∈ xs, evalSharp (consEnv x ρ) (eolIsSourceForm I) = true) ∧ p ≤ (ghatUnknowns ss xs).length) := by
      rcases hend_spec with hT | hS
      · exact Or.inl fun x hx => (evalSharp_eolNormalize_forms I ρ x).2.1 ▸ hT x hx
      · exact Or.inr ⟨fun x hx => (evalSharp_eolNormalize_forms I ρ x).1 ▸ hS.1 x hx, hS.2⟩
    have hv_xs := hv_st.2.1
    rw [hxs_st] at hv_xs
    rcases hv_xs with ⟨hlen_xs, h1_xs, hpw_xs, _⟩
    have hxs_eval : evalTermPure (consEnv z ρ) (seqHeadTerm (seqHeadTerm (seqTailTerm phiT))) = encSeq xs := by
      rw [evalTermPure_seqHeadTerm, evalTermPure_seqHeadTerm, evalTermPure_seqTailTerm, hphi_eval, hst_enc]
      simp [ghatEncState, hxs_st, hg18ToStack, encSeq]
    have hus_eval : evalTermPure (consEnv z ρ) (seqFilterTerm (.neg (seqMemForm (.var 0) ssRen2))
        (seqHeadTerm (seqHeadTerm (seqTailTerm phiT)))) = encSeq (ghatUnknowns ss xs) := by
      refine (evalTermPure_seqFilterTerm _ _ _ xs hxs_eval).trans (congrArg encSeq ?_)
      refine list_filter_congr_mem fun x _ => ?_
      have hm := evalSharp_seqMemForm_iff (consEnv x (consEnv z ρ)) (.var 0) ssRen2 ss
        ((evalTermPure_weaken x (consEnv z ρ) ssRen).trans (hss_w z))
      dsimp only [evalSharp]
      exact congrArg Bool.not (Bool.eq_iff_iff.mpr (by simpa [evalTermPure_var, consEnv_zero] using hm))
    have hsink_eval : evalSharp (consEnv z ρ) (seqAllForm (eolIsSinkForm (eolWeaken I))
        (seqHeadTerm (seqHeadTerm (seqTailTerm phiT)))) =
        xs.all (fun x => evalSharp (consEnv x ρ) (eolIsSinkForm I)) := by
      apply Bool.eq_iff_iff.mpr
      rw [evalSharp_seqAllForm_iff _ _ _ xs hxs_eval, List.all_eq_true]
      exact ⟨fun h x hx => by have h' := h x hx; rwa [(eolWeaken_sem_iff I ρ z x).2.2.2.1] at h',
        fun h x hx => by rw [(eolWeaken_sem_iff I ρ z x).2.2.2.1]; exact h x hx⟩
    dsimp only [ghatWitExtract]
    rw [evalTermPure_condSharp, hall_eq I z (fun _ => rfl), hsrc_ok]
    simp only [↓reduceIte]
    rw [evalTermPure_condSharp, show evalSharp (consEnv z ρ) (seqAllForm (eolIsSinkForm (eolWeaken I))
      (seqHeadTerm (seqHeadTerm (seqTailTerm (swapZeroTerm (.var 0) startT))))) =
      xs.all (fun x => evalSharp (consEnv x ρ) (eolIsSinkForm I)) from hsink_eval]
    cases hT : xs.all (fun x => evalSharp (consEnv x ρ) (eolIsSinkForm I))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hsrc_u : (∀ x ∈ xs, evalSharp (consEnv x ρ) (eolIsSourceForm I) = true) ∧
          p ≤ (ghatUnknowns ss xs).length :=
        hxs_only.elim (fun hs => by rw [List.all_eq_true.mpr hs] at hT; cases hT) id
      have htake : evalTermPure (consEnv z ρ) (seqTakeTerm
          (seqFilterTerm (.neg (seqMemForm (.var 0) ssRen2))
            (seqHeadTerm (seqHeadTerm (seqTailTerm (swapZeroTerm (.var 0) startT))))) pEffRen) =
          encSeq ((ghatUnknowns ss xs).take p) := by
        rw [evalTermPure_seqTakeTerm (consEnv z ρ) _ pEffRen (ghatUnknowns ss xs) hus_eval, hp_w z]
      refine ⟨(ghatUnknowns ss xs).take p, htake, Or.inr (Or.inr ⟨?_, (hpw_xs.filter _).take, fun x hx => ?_⟩)⟩
      · rw [List.length_take, Nat.min_eq_left hsrc_u.2]
      · have hxf := List.mem_filter.mp (List.mem_of_mem_take hx)
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hxf
        exact ⟨hxf.2, (evalSharp_eolClass_iff I ρ x).1.mp (hsrc_u.1 x hxf.1)⟩
    · simp only [↓reduceIte]
      have hsink_all : ∀ x ∈ xs, evalSharp (consEnv x ρ) (eolIsSinkForm I) = true := List.all_eq_true.mp hT
      have htake : evalTermPure (consEnv z ρ) (seqTakeTerm
          (seqHeadTerm (seqHeadTerm (seqTailTerm (swapZeroTerm (.var 0) startT)))) (seqLenTerm ssRen)) =
          encSeq (xs.take ss.length) := by
        rw [evalTermPure_seqTakeTerm (consEnv z ρ) _ (seqLenTerm ssRen) xs hxs_eval,
          evalTermPure_seqLenTerm (consEnv z ρ) ssRen ss (hss_w z)]
      refine ⟨xs.take ss.length, htake, Or.inr (Or.inl ⟨?_, hpw_xs.take, fun x hx => ?_⟩)⟩
      · rw [List.length_take, Nat.min_eq_left (by omega)]
      · exact (evalSharp_eolClass_iff I ρ x).2.1.mp (hsink_all x (List.mem_of_mem_take hx))

/-! ## Section 4: `Theorem 3` (`k-EoL ≡_m EoL`), Mixed-Solutions Corollary, & `Remark 3` -/

/-- Helper: any `encSeq xs` with `xs.length ≤ ss.length` and elements `≤ rawB` fits in `glBoundTerm ssTerm rawB`. -/
theorem encSeq_le_glBoundTerm {ctx : Nat} (ρ : Fin ctx → Nat) (ssTerm rawB : PV1Term false ctx)
    (ss xs : List Nat) (hss : evalTermPure ρ ssTerm = encSeq ss) (hlen : xs.length ≤ ss.length)
    (hbd : ∀ x ∈ xs, x ≤ evalTermPure ρ rawB) :
    encSeq xs ≤ evalTermPure ρ (glBoundTerm ssTerm rawB) := by
  have h1 := bitLen_encSeq_le_of_all_le (evalTermPure ρ rawB) xs hbd
  have h2 := three_mul_length_le_bitLen_encSeq ss
  have hmul := Nat.mul_le_mul (show xs.length ≤ bitLen (encSeq ss) by omega)
    (show 2 * bitLen (evalTermPure ρ rawB) + 3 ≤ 3 * (bitLen (evalTermPure ρ rawB) + 1) + 1 by omega)
  rw [evalTermPure_glBoundTerm, hss]
  exact le_onesWord_of_bitLen_le (le_trans h1 hmul)

/-- Helper: any `encSeq xs` with `xs.length ≤ |ss|` or `xs.length ≤ bitLen pCap + 1` fits in `ghatBoundTerm`. -/
theorem encSeq_le_ghatBoundTerm {ctx : Nat} (ρ : Fin ctx → Nat) (ssTerm pCap rawB : PV1Term false ctx)
    (ss xs : List Nat) (hss : evalTermPure ρ ssTerm = encSeq ss)
    (hlen : xs.length ≤ ss.length ∨ xs.length ≤ bitLen (evalTermPure ρ pCap) + 1)
    (hbd : ∀ x ∈ xs, x ≤ evalTermPure ρ rawB) :
    encSeq xs ≤ evalTermPure ρ (ghatBoundTerm ssTerm pCap rawB) := by
  have h1 := bitLen_encSeq_le_of_all_le (evalTermPure ρ rawB) xs hbd
  have h2 := three_mul_length_le_bitLen_encSeq ss
  have hlenB : xs.length ≤ 2 * bitLen (evalTermPure ρ ssTerm) + 3 + bitLen (evalTermPure ρ pCap) := by
    rw [hss]; rcases hlen with h | h <;> omega
  have hbm : bitLen (evalTermPure ρ rawB) ≤
      bitLen (Nat.max (evalTermPure ρ rawB) (evalTermPure ρ pCap)) := bitLen_mono (Nat.le_max_left _ _)
  have hmul := Nat.mul_le_mul hlenB
    (show 2 * bitLen (evalTermPure ρ rawB) + 3 ≤
      (bitLen (Nat.max (evalTermPure ρ rawB) (evalTermPure ρ pCap)) + 1) * 51 + 1 by omega)
  rw [evalTermPure_ghatBoundTerm]
  exact le_onesWord_of_bitLen_le (le_trans h1 hmul)

/-- Helper: any offending vertex or endpoint in `eolToKSource k hk I` projects via `x / 2^bitLen k`
to a valid `EndOfLine` solution of `I`. -/
theorem eolToKSource_vertex_solves {k ctx : Nat} (hk : 1 ≤ k) (I : PV1EndOfLineInstance ctx)
    (ρ : Fin ctx → Nat) (x : Nat) (hxB : x ≤ evalTermPure ρ (eolToKSource k hk I).bound)
    (hx : (x < k ∧ (¬ (eolToKSource k hk I).toGraph.HasOut ρ x ∨ (eolToKSource k hk I).toGraph.HasIn ρ x)) ∨
      eolIsSink (eolToKSource k hk I).toGraph ρ x ∨
      (k ≤ x ∧ eolIsSource (eolToKSource k hk I).toGraph ρ x)) :
    I.IsSolution ρ (x / 2 ^ bitLen k) := by
  let K := eolToKSource k hk I
  let P := 2 ^ bitLen k
  obtain ⟨hB, hsem⟩ := eolToKSource_sem k hk I ρ
  have hP : 0 < P := Nat.pow_pos (by omega)
  have hk_lt : k < P := lt_two_pow_bitLen k
  have hx_lt : x % P < k := by
    by_contra hge
    have hn := (hsem x hxB).2 (Nat.le_of_not_lt hge)
    rcases hx with ⟨hxk, _⟩ | hxS | ⟨_, hxS⟩
    · have : x % P ≤ x := Nat.mod_le x P; omega
    · exact hn.2 hxS.2.1
    · exact hn.1 hxS.2.2
  have hvB := div_le_of_mul_add_lt hP
    (le_trans (hB ▸ hxB) (Nat.add_le_add_left (by omega : k - 1 ≤ P - 1) _))
  have hio := (hsem x hxB).1 hx_lt
  refine ⟨hvB, ?_⟩
  rcases hx with ⟨hxk, hbad⟩ | hxS | ⟨hkx, hxS⟩
  · have hv0 : x / P = 0 := Nat.div_eq_of_lt (Nat.lt_trans hxk hk_lt)
    exact Or.inl ⟨hv0, hbad.elim (fun hno => Or.inl fun h => hno (hio.1.mpr (hv0 ▸ h)))
      (fun hi => Or.inr (hv0 ▸ hio.2.mp hi))⟩
  · by_cases hxk : x < k
    · have hv0 : x / P = 0 := Nat.div_eq_of_lt (Nat.lt_trans hxk hk_lt)
      exact Or.inl ⟨hv0, Or.inr (hv0 ▸ hio.2.mp hxS.2.1)⟩
    · have hne0 : x / P ≠ 0 := fun h0 => by
        have := Nat.div_add_mod x P; rw [h0] at this; omega
      exact Or.inr ⟨hne0, Or.inl ⟨hio.2.mp hxS.2.1, fun h => hxS.2.2 (hio.1.mpr h)⟩⟩
  · have hne0 : x / P ≠ 0 := fun h0 => by
      have := Nat.div_add_mod x P; rw [h0] at this; omega
    exact Or.inr ⟨hne0, Or.inr ⟨hio.1.mp hxS.2.2, fun h => hxS.2.1 (hio.2.mpr h)⟩⟩

/-- Syntactic `PV₁`-encoded multiple-solution `k`-End-of-Line instance (`k-EoL`, `HG18 §4.2`, Def. 6):
given known sources `[0, k)` (`1 ≤ k`), find a faulty source `[s]` (`s < k`), `k` distinct sinks, or
`k` distinct unknown (`≥ k`) sources, serialized canonically as `encSeq xs`. -/
structure PV1KEoLInstance (k ctx : Nat) where
  -- Positive source count (`k ≥ 1`).
  hk : 1 ≤ k
  -- Raw vertex upper bound `B₀(ρ)`.
  rawBound : PV1Term false ctx
  -- Raw predecessor pointer term.
  predRaw : PV1Term false (ctx + 1)
  -- Raw successor pointer term.
  succRaw : PV1Term false (ctx + 1)

/-- Vertex upper bound `max(rawBound(ρ), k - 1)`, ensuring `{0, ..., k - 1} ⊆ [0, bound(ρ)]`. -/
def PV1KEoLInstance.bound {k ctx : Nat} (I : PV1KEoLInstance k ctx) : PV1Term false ctx :=
  maxTerm I.rawBound (constTerm (k - 1))

/-- Every known source `s < k` satisfies `s ≤ evalTermPure ρ I.bound`. -/
theorem PV1KEoLInstance.lt_k_le_bound {k ctx : Nat} (I : PV1KEoLInstance k ctx)
    (ρ : Fin ctx → Nat) {u : Nat} (hu : u < k) : u ≤ evalTermPure ρ I.bound := by
  simp only [PV1KEoLInstance.bound, evalTermPure, evalTerm_maxTerm, evalTerm_constTerm]
  exact Nat.le_trans (by omega) (Nat.le_max_right _ _)

/-- Underlying `PV1EndOfLineInstance` graph of a `PV1KEoLInstance`. -/
def PV1KEoLInstance.toGraph {k ctx : Nat} (I : PV1KEoLInstance k ctx) : PV1EndOfLineInstance ctx :=
  ⟨I.bound, I.predRaw, I.succRaw⟩

/-- Polynomial `encSeq` witness upper bound for `PV1KEoLInstance`. -/
def PV1KEoLInstance.witBound {k ctx : Nat} (I : PV1KEoLInstance k ctx) : PV1Term false ctx :=
  glBoundTerm (encSeqConstTerm (List.range k)) I.bound

/-- Every bounded witness sequence `xs` of length `≤ k` fits inside `I.witBound(ρ)`. -/
theorem PV1KEoLInstance.wit_le_witBound {k ctx : Nat} (I : PV1KEoLInstance k ctx)
    (ρ : Fin ctx → Nat) (xs : List Nat) (hlen : xs.length ≤ k)
    (hbd : ∀ x ∈ xs, x ≤ evalTermPure ρ I.bound) :
    encSeq xs ≤ evalTermPure ρ I.witBound :=
  encSeq_le_glBoundTerm ρ (encSeqConstTerm (List.range k)) I.bound (List.range k) xs
    (evalTermPure_encSeqConstTerm ρ _) (by simpa [List.length_range] using hlen) hbd

/-- `k-EoL` solution predicate (`HG18` Definition 6). -/
def PV1KEoLInstance.IsSolution {k ctx : Nat} (I : PV1KEoLInstance k ctx)
    (ρ : Fin ctx → Nat) (w : Nat) : Prop :=
  ∃ xs : List Nat, w = encSeq xs ∧
    ((∃ s < k, xs = [s] ∧ (¬ I.toGraph.HasOut ρ s ∨ I.toGraph.HasIn ρ s)) ∨
     (xs.length = k ∧ xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, eolIsSink I.toGraph ρ x) ∨
     (xs.length = k ∧ xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, k ≤ x ∧ eolIsSource I.toGraph ρ x))

/-- Sharply bounded solution formula for `k-EoL`. -/
def PV1KEoLInstance.isSolutionForm {k ctx : Nat} (I : PV1KEoLInstance k ctx) :
    PV1SharpFormula (ctx + 1) :=
  let s := seqHeadTerm (.var 0)
  let Iw := eolWeaken I.toGraph
  let badSrc : PV1SharpFormula (ctx + 1) :=
    .conj (.eq (seqLenTerm (.var 0)) oneTerm)
      (.conj (.neg (.le (constTerm k) s))
        (.disj (.neg (I.toGraph.hasOutForm.subst (substZeroInPlace s)))
          (I.toGraph.hasInForm.subst (substZeroInPlace s))))
  let goodSinks : PV1SharpFormula (ctx + 1) :=
    .conj (.eq (seqLenTerm (.var 0)) (constTerm k))
      (.conj (seqIsStrictSortedForm (.var 0)) (seqAllForm (eolIsSinkForm Iw) (.var 0)))
  let goodSrcs : PV1SharpFormula (ctx + 1) :=
    .conj (.eq (seqLenTerm (.var 0)) (constTerm k))
      (.conj (seqIsStrictSortedForm (.var 0))
        (seqAllForm (.conj (.le (constTerm k) (.var 0)) (eolIsSourceForm Iw)) (.var 0)))
  .conj (isEncSeqForm (.var 0)) (.disj badSrc (.disj goodSinks goodSrcs))

/-- Evaluation of `PV1KEoLInstance.isSolutionForm` matches `PV1KEoLInstance.IsSolution`. -/
theorem PV1KEoLInstance.eval_isSolutionForm_iff {k ctx : Nat} (I : PV1KEoLInstance k ctx)
    (ρ : Fin ctx → Nat) (w : Nat) :
    evalSharp (consEnv w ρ) I.isSolutionForm = true ↔ I.IsSolution ρ w := by
  constructor
  · intro h
    dsimp only [PV1KEoLInstance.isSolutionForm] at h
    simp only [evalSharp, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h with ⟨hEnc, hDisj⟩
    obtain ⟨xs, hxs⟩ := (evalSharp_isEncSeqForm_iff (consEnv w ρ) (.var 0)).mp hEnc
    have hxs' : w = encSeq xs := hxs
    refine ⟨xs, hxs', ?_⟩
    rcases hDisj with ⟨hLen1, hLtK, hBad⟩ | ⟨hLenK, hSort, hAll⟩ | ⟨hLenK, hSort, hAll⟩
    · left
      simp only [evalSharp, Bool.not_eq_true', Bool.eq_false_iff, Ne, decide_eq_true_eq,
        evalTermPure_oneTerm, evalTermPure_constTerm, evalTermPure_seqHeadTerm, evalTermPure_var,
        consEnv_zero, evalSharp_substZeroInPlace, I.toGraph.eval_hasOutForm_iff,
        I.toGraph.eval_hasInForm_iff, Nat.not_le] at hLen1 hLtK hBad
      rw [evalTermPure_seqLenTerm _ (.var 0) xs hxs] at hLen1
      cases xs with
      | nil => simp at hLen1
      | cons s rest =>
          cases rest with
          | cons _ _ => simp at hLen1
          | nil =>
              rw [hxs'] at hLtK hBad
              simp only [encSeq, fstNat_seqConsNat] at hLtK hBad
              exact ⟨s, hLtK, rfl, hBad⟩
    · right; left
      simp only [evalSharp, decide_eq_true_eq, evalTermPure_constTerm] at hLenK
      rw [evalTermPure_seqLenTerm _ (.var 0) xs hxs] at hLenK
      have hpw := (evalSharp_seqIsStrictSortedForm_iff (consEnv w ρ) (.var 0) xs hxs).mp hSort
      have hall := (evalSharp_seqAllForm_iff (consEnv w ρ) _ (.var 0) xs hxs).mp hAll
      exact ⟨hLenK, hpw, fun x hx => by
        have hx' := hall x hx
        rw [(eolWeaken_sem_iff I.toGraph ρ w x).2.2.2.1] at hx'
        exact (evalSharp_eolClass_iff I.toGraph ρ x).2.1.mp hx'⟩
    · right; right
      simp only [evalSharp, decide_eq_true_eq, evalTermPure_constTerm] at hLenK
      rw [evalTermPure_seqLenTerm _ (.var 0) xs hxs] at hLenK
      have hpw := (evalSharp_seqIsStrictSortedForm_iff (consEnv w ρ) (.var 0) xs hxs).mp hSort
      have hall := (evalSharp_seqAllForm_iff (consEnv w ρ) _ (.var 0) xs hxs).mp hAll
      refine ⟨hLenK, hpw, fun x hx => ?_⟩
      have hx' := hall x hx
      simp only [evalSharp, Bool.and_eq_true, decide_eq_true_eq, evalTermPure_constTerm,
        evalTermPure_var, consEnv_zero] at hx'
      rw [(eolWeaken_sem_iff I.toGraph ρ w x).2.2.1] at hx'
      exact ⟨hx'.1, (evalSharp_eolClass_iff I.toGraph ρ x).1.mp hx'.2⟩
  · rintro ⟨xs, rfl, hcase⟩
    dsimp only [PV1KEoLInstance.isSolutionForm]
    simp only [evalSharp, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨(evalSharp_isEncSeqForm_iff _ (.var 0)).mpr ⟨xs, rfl⟩, ?_⟩
    rcases hcase with ⟨s, hsk, rfl, hbad⟩ | ⟨hlen, hpw, hall⟩ | ⟨hlen, hpw, hall⟩
    · left
      refine ⟨?_, ?_, ?_⟩
      · simp only [evalSharp, decide_eq_true_eq]
        rw [evalTermPure_seqLenTerm _ (.var 0) [s] rfl, evalTermPure_oneTerm]; rfl
      · simp only [evalSharp, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
          evalTermPure_constTerm, evalTermPure_seqHeadTerm, evalTermPure_var, consEnv_zero,
          encSeq, fstNat_seqConsNat]
        exact Nat.not_le.mpr hsk
      · simp only [evalSharp, Bool.not_eq_true', Bool.eq_false_iff, Ne,
          evalSharp_substZeroInPlace, evalTermPure_seqHeadTerm, evalTermPure_var, consEnv_zero,
          I.toGraph.eval_hasOutForm_iff, I.toGraph.eval_hasInForm_iff, encSeq, fstNat_seqConsNat]
        exact hbad
    · right; left
      refine ⟨?_, (evalSharp_seqIsStrictSortedForm_iff _ _ xs rfl).mpr hpw,
        (evalSharp_seqAllForm_iff _ _ (.var 0) xs rfl).mpr fun x hx => ?_⟩
      · simp only [evalSharp, decide_eq_true_eq, evalTermPure_constTerm]
        rw [evalTermPure_seqLenTerm _ (.var 0) xs rfl, hlen]
      · rw [(eolWeaken_sem_iff I.toGraph ρ (encSeq xs) x).2.2.2.1]
        exact (evalSharp_eolClass_iff I.toGraph ρ x).2.1.mpr (hall x hx)
    · right; right
      refine ⟨?_, (evalSharp_seqIsStrictSortedForm_iff _ _ xs rfl).mpr hpw,
        (evalSharp_seqAllForm_iff _ _ (.var 0) xs rfl).mpr fun x hx => ?_⟩
      · simp only [evalSharp, decide_eq_true_eq, evalTermPure_constTerm]
        rw [evalTermPure_seqLenTerm _ (.var 0) xs rfl, hlen]
      · simp only [evalSharp, Bool.and_eq_true, decide_eq_true_eq, evalTermPure_constTerm,
          evalTermPure_var, consEnv_zero]
        rw [(eolWeaken_sem_iff I.toGraph ρ (encSeq xs) x).2.2.1]
        exact ⟨(hall x hx).1, (evalSharp_eolClass_iff I.toGraph ρ x).1.mpr (hall x hx).2⟩

/-- **Choice-Free `k-EoL` Totality (`kEoL_total`, `[propext, Quot.sound]`):**
Every `PV1KEoLInstance` admits a bounded valid solution `w ≤ I.witBound(ρ)` on every `ρ`. -/
theorem kEoL_total {k ctx : Nat} (I : PV1KEoLInstance k ctx) (ρ : Fin ctx → Nat) :
    ∃ w ≤ evalTermPure ρ I.witBound, I.IsSolution ρ w := by
  let bad := (List.range k).filter (fun s => !evalSharp (consEnv s ρ) (eolIsSourceForm I.toGraph))
  cases hbad : bad with
  | cons s _ =>
      have hm := List.mem_filter.mp (hbad ▸ List.mem_cons_self)
      have hsk := List.mem_range.mp hm.1
      have hns : ¬ eolIsSource I.toGraph ρ s := fun hs => by
        have ht := (evalSharp_eolClass_iff I.toGraph ρ s).1.mpr hs
        have hbf : (!evalSharp (consEnv s ρ) (eolIsSourceForm I.toGraph)) = true := hm.2
        rw [ht] at hbf; cases hbf
      refine ⟨encSeq [s], I.wit_le_witBound ρ [s] I.hk
        (fun x hx => (List.mem_singleton.mp hx) ▸ I.lt_k_le_bound ρ hsk),
        ⟨[s], rfl, Or.inl ⟨s, hsk, rfl, ?_⟩⟩⟩
      have decI : Decidable (I.toGraph.HasIn ρ s) := by
        dsimp only [PV1EndOfLineInstance.HasIn]; exact inferInstance
      exact decI.byCases Or.inr fun hni => Or.inl fun hO =>
        hns ⟨I.lt_k_le_bound ρ hsk, hni, hO⟩
  | nil =>
      have hsrc : ∀ s ∈ List.range k, eolIsSource I.toGraph ρ s := fun s hs => by
        have hst : evalSharp (consEnv s ρ) (eolIsSourceForm I.toGraph) = true := by
          by_contra hf
          have hmem : s ∈ bad := List.mem_filter.mpr ⟨hs, by cases h : evalSharp _ _ <;> simp_all⟩
          rw [hbad] at hmem; cases hmem
        exact (evalSharp_eolClass_iff I.toGraph ρ s).1.mp hst
      obtain ⟨ts, hlen, hpwT, hts⟩ := exists_k_sinks_of_sources I.toGraph ρ
        (List.range k) List.nodup_range hsrc
      rw [List.length_range] at hlen
      exact ⟨encSeq ts, I.wit_le_witBound ρ ts (by omega) (fun t ht => (hts t ht).1),
        ⟨ts, rfl, Or.inr (Or.inl ⟨hlen, hpwT, hts⟩)⟩⟩

/-- Package any `PV1KEoLInstance` as a uniform `PV1SearchProblem`. -/
def PV1KEoLInstance.toSearchProblem {k ctx : Nat} (I : PV1KEoLInstance k ctx) :
    PV1SearchProblem ctx :=
  sharpSearchProblem I.witBound I.isSolutionForm
    (fun r => let ⟨w, hwB, hw⟩ := kEoL_total I r; ⟨w, hwB, (I.eval_isSolutionForm_iff r w).mpr hw⟩)

/-- `I.toSearchProblem.IsSolution ρ w` equals `w ≤ I.witBound(ρ) ∧ I.IsSolution ρ w`. -/
theorem PV1KEoLInstance.toSearchProblem_isSolution_iff {k ctx : Nat} (I : PV1KEoLInstance k ctx)
    (ρ : Fin ctx → Nat) (w : Nat) :
    I.toSearchProblem.IsSolution ρ w ↔ (w ≤ evalTermPure ρ I.witBound ∧ I.IsSolution ρ w) :=
  searchProblem_isSolution_of_sharp I.witBound I.isSolutionForm _ _ I.eval_isSolutionForm_iff ρ w

/-- **Hollender–Goldberg Theorem 3 (`k-EoL ≤_m EoL`, forward, `kEoL_reduces_to_eol`):**
Reduces `PV1KEoLInstance` (`HG18 §4.2`) in pure `PV₁` to single-source `ghatEoL`. -/
def kEoL_reduces_to_eol {k ctx : Nat} (I : PV1KEoLInstance k ctx) :
    ManyOneReduces I.toSearchProblem
      (ghatEoL (encSeqConstTerm (List.range k)) (constTerm k)
        (encSeqConstTerm (List.range k)) I.toGraph).toSearchProblem where
  instMap i := .proj i
  witMap := (ghatWitExtract (encSeqConstTerm (List.range k)) (constTerm k) I.toGraph).toFunc
  sound ρ z hz := by
    rw [show (fun i => evalPV1Pure (.proj i) ρ) = ρ from rfl,
      PV1EndOfLineInstance.toSearchProblem_isSolution_iff] at hz
    rw [PV1KEoLInstance.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc]
    have hne : List.range k ≠ [] := fun h => by
      have := congrArg List.length h; simp [List.length_range] at this; have := I.hk; omega
    have hcap : evalTermPure ρ (constTerm k) ≤
        bitLen (evalTermPure ρ (encSeqConstTerm (List.range k))) + 1 := by
      have h3 := three_mul_length_le_bitLen_encSeq (List.range k)
      rw [evalTermPure_constTerm, evalTermPure_encSeqConstTerm]
      rw [List.length_range] at h3; omega
    obtain ⟨xs, hxs, hcase⟩ := ghatEoL_extract_witness (encSeqConstTerm (List.range k)) (constTerm k)
      (encSeqConstTerm (List.range k)) I.toGraph ρ (List.range k) (evalTermPure_encSeqConstTerm ρ _)
      (range_pairwise_lt k) hne (fun s hs => I.lt_k_le_bound ρ (List.mem_range.mp hs))
      (by rw [evalTermPure_constTerm]; exact I.hk) hcap z hz
    rw [hxs]
    rcases hcase with ⟨s, hs, rfl, hbad⟩ | ⟨hlen, hpw, hts⟩ | ⟨hlen, hpw, hss⟩
    · have hsk := List.mem_range.mp hs
      exact ⟨I.wit_le_witBound ρ [s] I.hk
        (fun x hx => (List.mem_singleton.mp hx) ▸ I.lt_k_le_bound ρ hsk),
        ⟨[s], rfl, Or.inl ⟨s, hsk, rfl, hbad⟩⟩⟩
    · rw [List.length_range] at hlen
      exact ⟨I.wit_le_witBound ρ xs (by omega) (fun t ht => (hts t ht).1),
        ⟨xs, rfl, Or.inr (Or.inl ⟨hlen, hpw, hts⟩)⟩⟩
    · rw [evalTermPure_constTerm] at hlen
      exact ⟨I.wit_le_witBound ρ xs (by omega) (fun x hx => (hss x hx).2.1),
        ⟨xs, rfl, Or.inr (Or.inr ⟨hlen, hpw, fun x hx =>
          ⟨Nat.le_of_not_lt (List.mem_range.not.mp (hss x hx).1), (hss x hx).2⟩⟩)⟩⟩

/-- **Hollender–Goldberg Theorem 3 (`EoL ≤_m k-EoL`, reverse, `eol_reduces_to_kEoL`):**
Embeds `PV1EndOfLineInstance` into `PV1KEoLInstance k` (`1 ≤ k`) via `eolToKSource`. -/
def eol_reduces_to_kEoL {ctx : Nat} (k : Nat) (hk : 1 ≤ k) (I : PV1EndOfLineInstance ctx) :
    ManyOneReduces I.toSearchProblem
      (let K := eolToKSource k hk I
       PV1KEoLInstance.mk hk K.rawBound K.predRaw K.succRaw).toSearchProblem where
  instMap i := .proj i
  witMap := (iterHalfTerm (bitLen k) (seqHeadTerm (.var 0))).toFunc
  sound ρ w hw := by
    let K := eolToKSource k hk I
    let K' : PV1KEoLInstance k ctx := ⟨hk, K.rawBound, K.predRaw, K.succRaw⟩
    rw [show (fun i => evalPV1Pure (.proj i) ρ) = ρ from rfl] at hw
    change K'.toSearchProblem.IsSolution ρ w at hw
    rw [PV1KEoLInstance.toSearchProblem_isSolution_iff] at hw
    rw [PV1EndOfLineInstance.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc,
      evalTermPure_iterHalfTerm, evalTermPure_seqHeadTerm, evalTermPure_var, consEnv_zero]
    rcases hw.2 with ⟨xs, rfl, hcase⟩
    have hK_eq : K'.toGraph = K.toGraph := rfl
    have hB_eq : K'.bound = K.bound := rfl
    rcases hcase with ⟨s, hsk, rfl, hbad⟩ | ⟨hlen, _, hts⟩ | ⟨hlen, _, hss⟩
    · simp only [encSeq, fstNat_seqConsNat]
      exact eolToKSource_vertex_solves hk I ρ s (hB_eq ▸ K'.lt_k_le_bound ρ hsk)
        (Or.inl ⟨hsk, hK_eq ▸ hbad⟩)
    · cases xs with
      | nil => simp at hlen; omega
      | cons x _ =>
          have hx := hts x List.mem_cons_self
          simp only [encSeq, fstNat_seqConsNat]
          exact eolToKSource_vertex_solves hk I ρ x (hB_eq ▸ hx.1) (Or.inr (Or.inl (hK_eq ▸ hx)))
    · cases xs with
      | nil => simp at hlen; omega
      | cons x _ =>
          have hx := hss x List.mem_cons_self
          simp only [encSeq, fstNat_seqConsNat]
          exact eolToKSource_vertex_solves hk I ρ x (hB_eq ▸ hx.2.1)
            (Or.inr (Or.inr ⟨hx.1, hK_eq ▸ hx.2⟩))

/-- Syntactic mixed-solutions `k-EoL` instance (`HG18 §4.2` Corollary): find `[badSrc]` (`s < k`),
or `k` distinct endpoints each either a sink or an unknown (`≥ k`) source. -/
structure PV1KEoLMixedInstance (k ctx : Nat) where
  -- Positive source count (`k ≥ 1`).
  hk : 1 ≤ k
  -- Raw vertex upper bound `B₀(ρ)`.
  rawBound : PV1Term false ctx
  -- Raw predecessor pointer term.
  predRaw : PV1Term false (ctx + 1)
  -- Raw successor pointer term.
  succRaw : PV1Term false (ctx + 1)

/-- View a `PV1KEoLMixedInstance` as its underlying `PV1KEoLInstance`. -/
def PV1KEoLMixedInstance.toKEoL {k ctx : Nat} (I : PV1KEoLMixedInstance k ctx) :
    PV1KEoLInstance k ctx :=
  ⟨I.hk, I.rawBound, I.predRaw, I.succRaw⟩

/-- Vertex upper bound of a `PV1KEoLMixedInstance`. -/
def PV1KEoLMixedInstance.bound {k ctx : Nat} (I : PV1KEoLMixedInstance k ctx) : PV1Term false ctx :=
  I.toKEoL.bound

/-- Underlying `PV1EndOfLineInstance` graph of a `PV1KEoLMixedInstance`. -/
def PV1KEoLMixedInstance.toGraph {k ctx : Nat} (I : PV1KEoLMixedInstance k ctx) :
    PV1EndOfLineInstance ctx :=
  I.toKEoL.toGraph

/-- Polynomial `encSeq` witness upper bound of a `PV1KEoLMixedInstance`. -/
def PV1KEoLMixedInstance.witBound {k ctx : Nat} (I : PV1KEoLMixedInstance k ctx) :
    PV1Term false ctx :=
  I.toKEoL.witBound

/-- Mixed-solutions `k-EoL` solution predicate (`HG18 §4.2` Corollary). -/
def PV1KEoLMixedInstance.IsSolution {k ctx : Nat} (I : PV1KEoLMixedInstance k ctx)
    (ρ : Fin ctx → Nat) (w : Nat) : Prop :=
  ∃ xs : List Nat, w = encSeq xs ∧
    ((∃ s < k, xs = [s] ∧ (¬ I.toGraph.HasOut ρ s ∨ I.toGraph.HasIn ρ s)) ∨
     (xs.length = k ∧ xs.Pairwise (· < ·) ∧
       ∀ x ∈ xs, eolIsSink I.toGraph ρ x ∨ (k ≤ x ∧ eolIsSource I.toGraph ρ x)))

/-- Sharply bounded solution formula for `PV1KEoLMixedInstance`. -/
def PV1KEoLMixedInstance.isSolutionForm {k ctx : Nat} (I : PV1KEoLMixedInstance k ctx) :
    PV1SharpFormula (ctx + 1) :=
  let s := seqHeadTerm (.var 0)
  let Iw := eolWeaken I.toGraph
  let badSrc : PV1SharpFormula (ctx + 1) :=
    .conj (.eq (seqLenTerm (.var 0)) oneTerm)
      (.conj (.neg (.le (constTerm k) s))
        (.disj (.neg (I.toGraph.hasOutForm.subst (substZeroInPlace s)))
          (I.toGraph.hasInForm.subst (substZeroInPlace s))))
  let goodMixed : PV1SharpFormula (ctx + 1) :=
    .conj (.eq (seqLenTerm (.var 0)) (constTerm k))
      (.conj (seqIsStrictSortedForm (.var 0))
        (seqAllForm (.disj (eolIsSinkForm Iw) (.conj (.le (constTerm k) (.var 0)) (eolIsSourceForm Iw)))
          (.var 0)))
  .conj (isEncSeqForm (.var 0)) (.disj badSrc goodMixed)

/-- Evaluation of `PV1KEoLMixedInstance.isSolutionForm` matches `PV1KEoLMixedInstance.IsSolution`. -/
theorem PV1KEoLMixedInstance.eval_isSolutionForm_iff {k ctx : Nat}
    (I : PV1KEoLMixedInstance k ctx) (ρ : Fin ctx → Nat) (w : Nat) :
    evalSharp (consEnv w ρ) I.isSolutionForm = true ↔ I.IsSolution ρ w := by
  constructor
  · intro h
    dsimp only [PV1KEoLMixedInstance.isSolutionForm] at h
    simp only [evalSharp, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h with ⟨hEnc, hDisj⟩
    obtain ⟨xs, hxs⟩ := (evalSharp_isEncSeqForm_iff (consEnv w ρ) (.var 0)).mp hEnc
    have hxs' : w = encSeq xs := hxs
    refine ⟨xs, hxs', ?_⟩
    rcases hDisj with ⟨hLen1, hLtK, hBad⟩ | ⟨hLenK, hSort, hAll⟩
    · left
      simp only [evalSharp, Bool.not_eq_true', Bool.eq_false_iff, Ne, decide_eq_true_eq,
        evalTermPure_oneTerm, evalTermPure_constTerm, evalTermPure_seqHeadTerm, evalTermPure_var,
        consEnv_zero, evalSharp_substZeroInPlace, I.toGraph.eval_hasOutForm_iff,
        I.toGraph.eval_hasInForm_iff, Nat.not_le] at hLen1 hLtK hBad
      rw [evalTermPure_seqLenTerm _ (.var 0) xs hxs] at hLen1
      cases xs with
      | nil => simp at hLen1
      | cons s rest =>
          cases rest with
          | cons _ _ => simp at hLen1
          | nil =>
              rw [hxs'] at hLtK hBad
              simp only [encSeq, fstNat_seqConsNat] at hLtK hBad
              exact ⟨s, hLtK, rfl, hBad⟩
    · right
      simp only [evalSharp, decide_eq_true_eq, evalTermPure_constTerm] at hLenK
      rw [evalTermPure_seqLenTerm _ (.var 0) xs hxs] at hLenK
      have hpw := (evalSharp_seqIsStrictSortedForm_iff (consEnv w ρ) (.var 0) xs hxs).mp hSort
      have hall := (evalSharp_seqAllForm_iff (consEnv w ρ) _ (.var 0) xs hxs).mp hAll
      refine ⟨hLenK, hpw, fun x hx => ?_⟩
      have hx' := hall x hx
      simp only [evalSharp, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        evalTermPure_constTerm, evalTermPure_var, consEnv_zero] at hx'
      rw [(eolWeaken_sem_iff I.toGraph ρ w x).2.2.2.1,
        (eolWeaken_sem_iff I.toGraph ρ w x).2.2.1] at hx'
      exact hx'.elim (fun ht => Or.inl ((evalSharp_eolClass_iff I.toGraph ρ x).2.1.mp ht))
        (fun hs => Or.inr ⟨hs.1, (evalSharp_eolClass_iff I.toGraph ρ x).1.mp hs.2⟩)
  · rintro ⟨xs, rfl, hcase⟩
    dsimp only [PV1KEoLMixedInstance.isSolutionForm]
    simp only [evalSharp, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨(evalSharp_isEncSeqForm_iff _ (.var 0)).mpr ⟨xs, rfl⟩, ?_⟩
    rcases hcase with ⟨s, hsk, rfl, hbad⟩ | ⟨hlen, hpw, hall⟩
    · left
      refine ⟨?_, ?_, ?_⟩
      · simp only [evalSharp, decide_eq_true_eq]
        rw [evalTermPure_seqLenTerm _ (.var 0) [s] rfl, evalTermPure_oneTerm]; rfl
      · simp only [evalSharp, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
          evalTermPure_constTerm, evalTermPure_seqHeadTerm, evalTermPure_var, consEnv_zero,
          encSeq, fstNat_seqConsNat]
        exact Nat.not_le.mpr hsk
      · simp only [evalSharp, Bool.not_eq_true', Bool.eq_false_iff, Ne,
          evalSharp_substZeroInPlace, evalTermPure_seqHeadTerm, evalTermPure_var, consEnv_zero,
          I.toGraph.eval_hasOutForm_iff, I.toGraph.eval_hasInForm_iff, encSeq, fstNat_seqConsNat]
        exact hbad
    · right
      refine ⟨?_, (evalSharp_seqIsStrictSortedForm_iff _ _ xs rfl).mpr hpw,
        (evalSharp_seqAllForm_iff _ _ (.var 0) xs rfl).mpr fun x hx => ?_⟩
      · simp only [evalSharp, decide_eq_true_eq, evalTermPure_constTerm]
        rw [evalTermPure_seqLenTerm _ (.var 0) xs rfl, hlen]
      · simp only [evalSharp, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          evalTermPure_constTerm, evalTermPure_var, consEnv_zero]
        rw [(eolWeaken_sem_iff I.toGraph ρ (encSeq xs) x).2.2.2.1,
          (eolWeaken_sem_iff I.toGraph ρ (encSeq xs) x).2.2.1]
        exact (hall x hx).elim (fun ht => Or.inl ((evalSharp_eolClass_iff I.toGraph ρ x).2.1.mpr ht))
          (fun hs => Or.inr ⟨hs.1, (evalSharp_eolClass_iff I.toGraph ρ x).1.mpr hs.2⟩)

/-- **Choice-Free Mixed `k-EoL` Totality (`kEoLMixed_total`, `[propext, Quot.sound]`):**
Every `PV1KEoLMixedInstance` admits a bounded valid solution `w ≤ I.witBound(ρ)`. -/
theorem kEoLMixed_total {k ctx : Nat} (I : PV1KEoLMixedInstance k ctx) (ρ : Fin ctx → Nat) :
    ∃ w ≤ evalTermPure ρ I.witBound, I.IsSolution ρ w := by
  obtain ⟨w, hwB, xs, rfl, hcase⟩ := kEoL_total I.toKEoL ρ
  refine ⟨encSeq xs, hwB, xs, rfl, ?_⟩
  rcases hcase with h | ⟨hl, hp, hts⟩ | ⟨hl, hp, hss⟩
  · exact Or.inl h
  · exact Or.inr ⟨hl, hp, fun x hx => Or.inl (hts x hx)⟩
  · exact Or.inr ⟨hl, hp, fun x hx => Or.inr (hss x hx)⟩

/-- Package any `PV1KEoLMixedInstance` as a uniform `PV1SearchProblem`. -/
def PV1KEoLMixedInstance.toSearchProblem {k ctx : Nat} (I : PV1KEoLMixedInstance k ctx) :
    PV1SearchProblem ctx :=
  sharpSearchProblem I.witBound I.isSolutionForm
    (fun r => let ⟨w, hwB, hw⟩ := kEoLMixed_total I r; ⟨w, hwB, (I.eval_isSolutionForm_iff r w).mpr hw⟩)

/-- `I.toSearchProblem.IsSolution ρ w` equals `w ≤ I.witBound(ρ) ∧ I.IsSolution ρ w`. -/
theorem PV1KEoLMixedInstance.toSearchProblem_isSolution_iff {k ctx : Nat}
    (I : PV1KEoLMixedInstance k ctx) (ρ : Fin ctx → Nat) (w : Nat) :
    I.toSearchProblem.IsSolution ρ w ↔ (w ≤ evalTermPure ρ I.witBound ∧ I.IsSolution ρ w) :=
  searchProblem_isSolution_of_sharp I.witBound I.isSolutionForm _ _ I.eval_isSolutionForm_iff ρ w

/-- **Mixed-Solutions Corollary (`kEoLMixed ≤_m k-EoL`, `kEoLMixed_reduces_to_kEoL`):**
The identity witness map embeds pure `k-EoL` solutions directly into mixed-solutions `k-EoL`. -/
def kEoLMixed_reduces_to_kEoL {k ctx : Nat} (I : PV1KEoLMixedInstance k ctx) :
    ManyOneReduces I.toSearchProblem I.toKEoL.toSearchProblem where
  instMap i := .proj i
  witMap := .proj 0
  sound ρ w hw := by
    rw [show (fun i => evalPV1Pure (.proj i) ρ) = ρ from rfl,
      PV1KEoLInstance.toSearchProblem_isSolution_iff] at hw
    rw [PV1KEoLMixedInstance.toSearchProblem_isSolution_iff]
    simp only [evalPV1Pure, evalTerm_var, consEnv_zero]
    rcases hw with ⟨hwB, xs, rfl, hcase⟩
    refine ⟨hwB, xs, rfl, ?_⟩
    rcases hcase with h | ⟨hl, hp, hts⟩ | ⟨hl, hp, hss⟩
    · exact Or.inl h
    · exact Or.inr ⟨hl, hp, fun x hx => Or.inl (hts x hx)⟩
    · exact Or.inr ⟨hl, hp, fun x hx => Or.inr (hss x hx)⟩

/-- **Mixed-Solutions Corollary (`kEoLMixed ≤_m EoL`, `kEoLMixed_reduces_to_eol`):**
Transitive reduction of mixed-solutions `k-EoL` to standard single-source `End-of-Line`. -/
def kEoLMixed_reduces_to_eol {k ctx : Nat} (I : PV1KEoLMixedInstance k ctx) :
    ManyOneReduces I.toSearchProblem
      (ghatEoL (encSeqConstTerm (List.range k)) (constTerm k)
        (encSeqConstTerm (List.range k)) I.toKEoL.toGraph).toSearchProblem :=
  (kEoLMixed_reduces_to_kEoL I).trans (kEoL_reduces_to_eol I.toKEoL)

/-- **Mixed-Solutions Corollary (`EoL ≤_m kEoLMixed`, `eol_reduces_to_kEoLMixed`):**
Embeds `PV1EndOfLineInstance` into mixed-solutions `k-EoL` via `eolToKSource`. -/
def eol_reduces_to_kEoLMixed {ctx : Nat} (k : Nat) (hk : 1 ≤ k) (I : PV1EndOfLineInstance ctx) :
    ManyOneReduces I.toSearchProblem
      (let K := eolToKSource k hk I
       PV1KEoLMixedInstance.mk hk K.rawBound K.predRaw K.succRaw).toSearchProblem where
  instMap i := .proj i
  witMap := (iterHalfTerm (bitLen k) (seqHeadTerm (.var 0))).toFunc
  sound ρ w hw := by
    let K := eolToKSource k hk I
    let K' : PV1KEoLMixedInstance k ctx := ⟨hk, K.rawBound, K.predRaw, K.succRaw⟩
    rw [show (fun i => evalPV1Pure (.proj i) ρ) = ρ from rfl] at hw
    change K'.toSearchProblem.IsSolution ρ w at hw
    rw [PV1KEoLMixedInstance.toSearchProblem_isSolution_iff] at hw
    rw [PV1EndOfLineInstance.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc,
      evalTermPure_iterHalfTerm, evalTermPure_seqHeadTerm, evalTermPure_var, consEnv_zero]
    rcases hw.2 with ⟨xs, rfl, hcase⟩
    have hK_eq : K'.toGraph = K.toGraph := rfl
    have hB_eq : K'.bound = K.bound := rfl
    rcases hcase with ⟨s, hsk, rfl, hbad⟩ | ⟨hlen, _, hm⟩
    · simp only [encSeq, fstNat_seqConsNat]
      exact eolToKSource_vertex_solves hk I ρ s (hB_eq ▸ K'.toKEoL.lt_k_le_bound ρ hsk)
        (Or.inl ⟨hsk, hK_eq ▸ hbad⟩)
    · cases xs with
      | nil => simp at hlen; omega
      | cons x _ =>
          have hx := hm x List.mem_cons_self
          simp only [encSeq, fstNat_seqConsNat]
          rcases hx with hS | ⟨hkx, hS⟩
          · exact eolToKSource_vertex_solves hk I ρ x (hB_eq ▸ hS.1) (Or.inr (Or.inl (hK_eq ▸ hS)))
          · exact eolToKSource_vertex_solves hk I ρ x (hB_eq ▸ hS.1)
              (Or.inr (Or.inr ⟨hkx, hK_eq ▸ hS⟩))

/-- Syntactic `PV₁`-encoded Remark 3 generalized multi-source / multiple-solution `EoL` instance
(`HG18 §4.2`, Remark 3): given explicit `k(n)` known sources (`sourcesSeq`) and an explicit
polynomial source target `p(n) = targetTerm(ρ) ∈ [1, bitLen(targetCap(ρ)) + 1]`, find a faulty
known source `[s]`, `k(n)` distinct sinks, or `p(n)` distinct unknown sources (`∉ ss`). -/
structure PV1MultiSourceGenEoLInstance (ctx : Nat) where
  -- Vertex upper bound `B(ρ)`.
  bound : PV1Term false ctx
  -- Guaranteed first known source term.
  defaultSourceRaw : PV1Term false ctx
  -- Additional polynomial-size encoded source sequence `encSeq [...]`.
  extraSourcesSeq : PV1Term false ctx
  -- Bit-length cap driver for `p(n) ≤ bitLen(targetCap(ρ)) + 1`.
  targetCap : PV1Term false ctx
  -- Desired unknown-source target count `p₀(ρ)` clamped into `[1, bitLen(targetCap(ρ)) + 1]`.
  targetRaw : PV1Term false ctx
  -- Raw predecessor pointer term.
  predRaw : PV1Term false (ctx + 1)
  -- Raw successor pointer term.
  succRaw : PV1Term false (ctx + 1)

/-- Canonical `MS-EoL` core of a `PV1MultiSourceGenEoLInstance`. -/
def PV1MultiSourceGenEoLInstance.toMSEoL {ctx : Nat} (I : PV1MultiSourceGenEoLInstance ctx) :
    PV1MultiSourceEoLInstance ctx :=
  ⟨I.bound, I.defaultSourceRaw, I.extraSourcesSeq, I.predRaw, I.succRaw⟩

/-- Canonical sorted non-empty known-sources `encSeq` term (`I.toMSEoL.sourcesSeq`). -/
def PV1MultiSourceGenEoLInstance.sourcesSeq {ctx : Nat} (I : PV1MultiSourceGenEoLInstance ctx) :
    PV1Term false ctx :=
  I.toMSEoL.sourcesSeq

/-- Underlying graph of a `PV1MultiSourceGenEoLInstance`. -/
def PV1MultiSourceGenEoLInstance.toGraph {ctx : Nat} (I : PV1MultiSourceGenEoLInstance ctx) :
    PV1EndOfLineInstance ctx :=
  I.toMSEoL.toGraph

/-- Effective unknown-source target `max(1, min(targetRaw, bitLen(targetCap) + 1))`. -/
def PV1MultiSourceGenEoLInstance.targetTerm {ctx : Nat} (I : PV1MultiSourceGenEoLInstance ctx) :
    PV1Term false ctx :=
  maxTerm oneTerm (minTerm I.targetRaw (bitLenTerm (s1Term I.targetCap)))

/-- `targetTerm` always satisfies `1 ≤ eval targetTerm ≤ bitLen (eval targetCap) + 1`. -/
theorem PV1MultiSourceGenEoLInstance.targetTerm_spec {ctx : Nat}
    (I : PV1MultiSourceGenEoLInstance ctx) (ρ : Fin ctx → Nat) :
    1 ≤ evalTermPure ρ I.targetTerm ∧
      evalTermPure ρ I.targetTerm ≤ bitLen (evalTermPure ρ I.targetCap) + 1 := by
  dsimp only [PV1MultiSourceGenEoLInstance.targetTerm, evalTermPure]
  rw [evalTerm_maxTerm, evalTerm_oneTerm, PV1BoundedArithmetic.evalTerm_minTerm,
    evalTerm_bitLenTerm, evalTerm_s1Term, bitLen_s1]
  exact ⟨Nat.le_max_left _ _, Nat.max_le.mpr ⟨by omega, Nat.min_le_right _ _⟩⟩

/-- Polynomial `encSeq` witness upper bound dominating both `|ss|`-sink and `p`-source witnesses. -/
def PV1MultiSourceGenEoLInstance.witBound {ctx : Nat} (I : PV1MultiSourceGenEoLInstance ctx) :
    PV1Term false ctx :=
  ghatBoundTerm I.sourcesSeq I.targetCap I.bound

/-- Any witness list of length `≤ |ss|` or `≤ targetTerm` with elements `≤ I.bound` fits `I.witBound`. -/
theorem PV1MultiSourceGenEoLInstance.wit_le_witBound {ctx : Nat}
    (I : PV1MultiSourceGenEoLInstance ctx) (ρ : Fin ctx → Nat) (ss xs : List Nat)
    (hss : evalTermPure ρ I.sourcesSeq = encSeq ss)
    (hlen : xs.length ≤ ss.length ∨ xs.length ≤ evalTermPure ρ I.targetTerm)
    (hbd : ∀ x ∈ xs, x ≤ evalTermPure ρ I.bound) :
    encSeq xs ≤ evalTermPure ρ I.witBound :=
  encSeq_le_ghatBoundTerm ρ I.sourcesSeq I.targetCap I.bound ss xs hss
    (hlen.elim Or.inl fun h => Or.inr (le_trans h (I.targetTerm_spec ρ).2)) hbd

/-- Generalized Remark-3 solution predicate (`HG18 §4.2`). -/
def PV1MultiSourceGenEoLInstance.IsSolution {ctx : Nat} (I : PV1MultiSourceGenEoLInstance ctx)
    (ρ : Fin ctx → Nat) (w : Nat) : Prop :=
  ∃ ss xs : List Nat, evalTermPure ρ I.sourcesSeq = encSeq ss ∧ w = encSeq xs ∧
    ((∃ s ∈ ss, xs = [s] ∧ (¬ I.toGraph.HasOut ρ s ∨ I.toGraph.HasIn ρ s)) ∨
     (xs.length = ss.length ∧ xs.Pairwise (· < ·) ∧ ∀ x ∈ xs, eolIsSink I.toGraph ρ x) ∨
     (xs.length = evalTermPure ρ I.targetTerm ∧ xs.Pairwise (· < ·) ∧
       ∀ x ∈ xs, x ∉ ss ∧ eolIsSource I.toGraph ρ x))

/-- Sharply bounded solution formula for `PV1MultiSourceGenEoLInstance` (`HG18 §4.2` Remark 3). -/
def PV1MultiSourceGenEoLInstance.isSolutionForm {ctx : Nat}
    (I : PV1MultiSourceGenEoLInstance ctx) : PV1SharpFormula (ctx + 1) :=
  let s := seqHeadTerm (.var 0)
  let ssRen := I.sourcesSeq.rename Fin.succ
  let ssRen2 := ssRen.rename Fin.succ
  let Iw := eolWeaken I.toGraph
  let badSrc : PV1SharpFormula (ctx + 1) :=
    .conj (.eq (seqLenTerm (.var 0)) oneTerm)
      (.conj (seqMemForm s ssRen)
        (.disj (.neg (I.toGraph.hasOutForm.subst (substZeroInPlace s)))
          (I.toGraph.hasInForm.subst (substZeroInPlace s))))
  let goodSinks : PV1SharpFormula (ctx + 1) :=
    .conj (.eq (seqLenTerm (.var 0)) (seqLenTerm ssRen))
      (.conj (seqIsStrictSortedForm (.var 0)) (seqAllForm (eolIsSinkForm Iw) (.var 0)))
  let goodSrcs : PV1SharpFormula (ctx + 1) :=
    .conj (.eq (seqLenTerm (.var 0)) (I.targetTerm.rename Fin.succ))
      (.conj (seqIsStrictSortedForm (.var 0))
        (seqAllForm (.conj (.neg (seqMemForm (.var 0) ssRen2)) (eolIsSourceForm Iw)) (.var 0)))
  .conj (isEncSeqForm (.var 0)) (.disj badSrc (.disj goodSinks goodSrcs))

/-- Evaluation of `PV1MultiSourceGenEoLInstance.isSolutionForm` matches `IsSolution`. -/
theorem PV1MultiSourceGenEoLInstance.eval_isSolutionForm_iff {ctx : Nat}
    (I : PV1MultiSourceGenEoLInstance ctx) (ρ : Fin ctx → Nat) (w : Nat) :
    evalSharp (consEnv w ρ) I.isSolutionForm = true ↔ I.IsSolution ρ w := by
  obtain ⟨ss, hss, _, _, _, _⟩ := I.toMSEoL.sourcesSeq_spec ρ
  have hssW : evalTermPure (consEnv w ρ) (I.sourcesSeq.rename Fin.succ) = encSeq ss := by
    rw [evalTermPure_weaken]; exact hss
  have hssW2 : ∀ x, evalTermPure (consEnv x (consEnv w ρ))
      ((I.sourcesSeq.rename Fin.succ).rename Fin.succ) = encSeq ss := fun x => by
    rw [evalTermPure_weaken]; exact hssW
  have htarW : evalTermPure (consEnv w ρ) (I.targetTerm.rename Fin.succ) =
      evalTermPure ρ I.targetTerm := evalTermPure_weaken w ρ I.targetTerm
  constructor
  · intro h
    dsimp only [PV1MultiSourceGenEoLInstance.isSolutionForm] at h
    simp only [evalSharp, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h with ⟨hEnc, hDisj⟩
    obtain ⟨xs, hxs⟩ := (evalSharp_isEncSeqForm_iff (consEnv w ρ) (.var 0)).mp hEnc
    have hxs' : w = encSeq xs := hxs
    refine ⟨ss, xs, hss, hxs', ?_⟩
    rcases hDisj with ⟨hLen1, hMem, hBad⟩ | ⟨hLenK, hSort, hAll⟩ | ⟨hLenP, hSort, hAll⟩
    · left
      simp only [evalSharp, Bool.not_eq_true', Bool.eq_false_iff, Ne, decide_eq_true_eq,
        evalTermPure_oneTerm, evalTermPure_seqHeadTerm, evalTermPure_var, consEnv_zero,
        evalSharp_substZeroInPlace, I.toGraph.eval_hasOutForm_iff,
        I.toGraph.eval_hasInForm_iff] at hLen1 hBad
      rw [evalTermPure_seqLenTerm _ (.var 0) xs hxs] at hLen1
      have hMem' := (evalSharp_seqMemForm_iff (consEnv w ρ) _ _ ss hssW).mp hMem
      simp only [evalTermPure_seqHeadTerm, evalTermPure_var, consEnv_zero, hxs'] at hMem'
      cases xs with
      | nil => simp at hLen1
      | cons s rest =>
          cases rest with
          | cons _ _ => simp at hLen1
          | nil =>
              rw [hxs'] at hBad
              simp only [encSeq, fstNat_seqConsNat] at hMem' hBad
              exact ⟨s, hMem', rfl, hBad⟩
    · right; left
      simp only [evalSharp, decide_eq_true_eq] at hLenK
      rw [evalTermPure_seqLenTerm _ (.var 0) xs hxs,
        evalTermPure_seqLenTerm _ (I.sourcesSeq.rename Fin.succ) ss hssW] at hLenK
      have hpw := (evalSharp_seqIsStrictSortedForm_iff (consEnv w ρ) (.var 0) xs hxs).mp hSort
      have hall := (evalSharp_seqAllForm_iff (consEnv w ρ) _ (.var 0) xs hxs).mp hAll
      exact ⟨hLenK, hpw, fun x hx => by
        have hx' := hall x hx
        rw [(eolWeaken_sem_iff I.toGraph ρ w x).2.2.2.1] at hx'
        exact (evalSharp_eolClass_iff I.toGraph ρ x).2.1.mp hx'⟩
    · right; right
      simp only [evalSharp, decide_eq_true_eq] at hLenP
      rw [evalTermPure_seqLenTerm _ (.var 0) xs hxs, htarW] at hLenP
      have hpw := (evalSharp_seqIsStrictSortedForm_iff (consEnv w ρ) (.var 0) xs hxs).mp hSort
      have hall := (evalSharp_seqAllForm_iff (consEnv w ρ) _ (.var 0) xs hxs).mp hAll
      refine ⟨hLenP, hpw, fun x hx => ?_⟩
      have hx' := hall x hx
      simp only [evalSharp, Bool.and_eq_true, Bool.not_eq_true'] at hx'
      have hnm : x ∉ ss := fun hm => by
        have ht := (evalSharp_seqMemForm_iff (consEnv x (consEnv w ρ)) (.var 0) _ ss (hssW2 x)).mpr hm
        rw [ht] at hx'; cases hx'.1
      rw [(eolWeaken_sem_iff I.toGraph ρ w x).2.2.1] at hx'
      exact ⟨hnm, (evalSharp_eolClass_iff I.toGraph ρ x).1.mp hx'.2⟩
  · rintro ⟨ss', xs, hss', rfl, hcase⟩
    have heqSS : ss' = ss := encSeq_injective (hss'.symm.trans hss)
    rw [heqSS] at hss' hcase
    dsimp only [PV1MultiSourceGenEoLInstance.isSolutionForm]
    simp only [evalSharp, Bool.and_eq_true, Bool.or_eq_true]
    refine ⟨(evalSharp_isEncSeqForm_iff _ (.var 0)).mpr ⟨xs, rfl⟩, ?_⟩
    rcases hcase with ⟨s, hs, rfl, hbad⟩ | ⟨hlen, hpw, hall⟩ | ⟨hlen, hpw, hall⟩
    · left
      have hmem := (evalSharp_seqMemForm_iff (consEnv (encSeq [s]) ρ)
        (seqHeadTerm (.var 0)) (I.sourcesSeq.rename Fin.succ) ss
        (by rw [evalTermPure_weaken]; exact hss)).mpr (by simpa [encSeq] using hs)
      refine ⟨?_, hmem, ?_⟩
      · simp only [evalSharp, decide_eq_true_eq]
        rw [evalTermPure_seqLenTerm _ (.var 0) [s] rfl, evalTermPure_oneTerm]; rfl
      · simp only [evalSharp, Bool.not_eq_true', Bool.eq_false_iff, Ne,
          evalSharp_substZeroInPlace, evalTermPure_seqHeadTerm, evalTermPure_var, consEnv_zero,
          I.toGraph.eval_hasOutForm_iff, I.toGraph.eval_hasInForm_iff, encSeq, fstNat_seqConsNat]
        exact hbad
    · right; left
      refine ⟨?_, (evalSharp_seqIsStrictSortedForm_iff _ _ xs rfl).mpr hpw,
        (evalSharp_seqAllForm_iff _ _ (.var 0) xs rfl).mpr fun x hx => ?_⟩
      · simp only [evalSharp, decide_eq_true_eq]
        rw [evalTermPure_seqLenTerm _ (.var 0) xs rfl,
          evalTermPure_seqLenTerm _ (I.sourcesSeq.rename Fin.succ) ss
            (by rw [evalTermPure_weaken]; exact hss), hlen]
      · rw [(eolWeaken_sem_iff I.toGraph ρ (encSeq xs) x).2.2.2.1]
        exact (evalSharp_eolClass_iff I.toGraph ρ x).2.1.mpr (hall x hx)
    · right; right
      refine ⟨?_, (evalSharp_seqIsStrictSortedForm_iff _ _ xs rfl).mpr hpw,
        (evalSharp_seqAllForm_iff _ _ (.var 0) xs rfl).mpr fun x hx => ?_⟩
      · simp only [evalSharp, decide_eq_true_eq]
        rw [evalTermPure_seqLenTerm _ (.var 0) xs rfl, evalTermPure_weaken, hlen]
      · simp only [evalSharp, Bool.and_eq_true, Bool.not_eq_true']
        have hnm : evalSharp (consEnv x (consEnv (encSeq xs) ρ))
            (seqMemForm (.var 0) ((I.sourcesSeq.rename Fin.succ).rename Fin.succ)) = false :=
          Bool.eq_false_iff.mpr fun hm => by
            have := (evalSharp_seqMemForm_iff (consEnv x (consEnv (encSeq xs) ρ)) (.var 0) _ ss
              (by rw [evalTermPure_weaken, evalTermPure_weaken]; exact hss)).mp hm
            simp only [evalTermPure_var, consEnv_zero] at this
            exact (hall x hx).1 this
        rw [(eolWeaken_sem_iff I.toGraph ρ (encSeq xs) x).2.2.1]
        exact ⟨hnm, (evalSharp_eolClass_iff I.toGraph ρ x).1.mpr (hall x hx).2⟩

/-- **Choice-Free `Rem 3` Totality (`multiSourceGenEoL_total`, `[propext, Quot.sound]`):**
Every `PV1MultiSourceGenEoLInstance` admits a bounded valid solution `w ≤ I.witBound(ρ)`. -/
theorem multiSourceGenEoL_total {ctx : Nat} (I : PV1MultiSourceGenEoLInstance ctx)
    (ρ : Fin ctx → Nat) :
    ∃ w ≤ evalTermPure ρ I.witBound, I.IsSolution ρ w := by
  obtain ⟨ss, hss, hpw, hne, _, hbd⟩ := I.toMSEoL.sourcesSeq_spec ρ
  have hpos : 1 ≤ ss.length := Nat.pos_of_ne_zero fun h => hne (List.length_eq_zero_iff.mp h)
  let bad := ss.filter (fun s => !evalSharp (consEnv s ρ) (eolIsSourceForm I.toGraph))
  cases hbad : bad with
  | cons s _ =>
      have hm := List.mem_filter.mp (hbad ▸ List.mem_cons_self)
      have hns : ¬ eolIsSource I.toGraph ρ s := fun hs => by
        have ht := (evalSharp_eolClass_iff I.toGraph ρ s).1.mpr hs
        have hbf : (!evalSharp (consEnv s ρ) (eolIsSourceForm I.toGraph)) = true := hm.2
        rw [ht] at hbf; cases hbf
      refine ⟨encSeq [s], I.wit_le_witBound ρ ss [s] hss (Or.inl hpos)
        (fun x hx => (List.mem_singleton.mp hx) ▸ hbd s hm.1),
        ⟨ss, [s], hss, rfl, Or.inl ⟨s, hm.1, rfl, ?_⟩⟩⟩
      have decI : Decidable (I.toGraph.HasIn ρ s) := by
        dsimp only [PV1EndOfLineInstance.HasIn]; exact inferInstance
      exact decI.byCases Or.inr fun hni => Or.inl fun hO =>
        hns ⟨hbd s hm.1, hni, hO⟩
  | nil =>
      have hsrc : ∀ s ∈ ss, eolIsSource I.toGraph ρ s := fun s hs => by
        have hst : evalSharp (consEnv s ρ) (eolIsSourceForm I.toGraph) = true := by
          by_contra hf
          have hmem : s ∈ bad := List.mem_filter.mpr ⟨hs, by cases h : evalSharp _ _ <;> simp_all⟩
          rw [hbad] at hmem; cases hmem
        exact (evalSharp_eolClass_iff I.toGraph ρ s).1.mp hst
      obtain ⟨ts, hlen, hpwT, hts⟩ := exists_k_sinks_of_sources I.toGraph ρ ss
        (List.Pairwise.imp (fun h => Nat.ne_of_lt h) hpw) hsrc
      exact ⟨encSeq ts, I.wit_le_witBound ρ ss ts hss (Or.inl (by omega)) (fun t ht => (hts t ht).1),
        ⟨ss, ts, hss, rfl, Or.inr (Or.inl ⟨hlen, hpwT, hts⟩)⟩⟩

/-- Package any `PV1MultiSourceGenEoLInstance` as a uniform `PV1SearchProblem`. -/
def PV1MultiSourceGenEoLInstance.toSearchProblem {ctx : Nat}
    (I : PV1MultiSourceGenEoLInstance ctx) : PV1SearchProblem ctx :=
  sharpSearchProblem I.witBound I.isSolutionForm
    (fun r => let ⟨w, hwB, hw⟩ := multiSourceGenEoL_total I r;
      ⟨w, hwB, (I.eval_isSolutionForm_iff r w).mpr hw⟩)

/-- `I.toSearchProblem.IsSolution ρ w` equals `w ≤ I.witBound(ρ) ∧ I.IsSolution ρ w`. -/
theorem PV1MultiSourceGenEoLInstance.toSearchProblem_isSolution_iff {ctx : Nat}
    (I : PV1MultiSourceGenEoLInstance ctx) (ρ : Fin ctx → Nat) (w : Nat) :
    I.toSearchProblem.IsSolution ρ w ↔ (w ≤ evalTermPure ρ I.witBound ∧ I.IsSolution ρ w) :=
  searchProblem_isSolution_of_sharp I.witBound I.isSolutionForm _ _ I.eval_isSolutionForm_iff ρ w

/-- **Hollender–Goldberg Remark 3 (`MS-Gen-EoL ≤_m EoL`, `multiSourceGenEoL_reduces_to_eol`):**
Reduces generalized multi-source / multiple-solution `EoL` (`HG18 §4.2`) to single-source `ghatEoL`. -/
def multiSourceGenEoL_reduces_to_eol {ctx : Nat} (I : PV1MultiSourceGenEoLInstance ctx) :
    ManyOneReduces I.toSearchProblem
      (ghatEoL I.sourcesSeq I.targetTerm I.targetCap I.toGraph).toSearchProblem where
  instMap i := .proj i
  witMap := (ghatWitExtract I.sourcesSeq I.targetTerm I.toGraph).toFunc
  sound ρ z hz := by
    rw [show (fun i => evalPV1Pure (.proj i) ρ) = ρ from rfl,
      PV1EndOfLineInstance.toSearchProblem_isSolution_iff] at hz
    rw [PV1MultiSourceGenEoLInstance.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc]
    obtain ⟨ss, hss, hpw, hne, _, hbd⟩ := I.toMSEoL.sourcesSeq_spec ρ
    have hpos : 1 ≤ ss.length := Nat.pos_of_ne_zero fun h => hne (List.length_eq_zero_iff.mp h)
    have htar := I.targetTerm_spec ρ
    obtain ⟨xs, hxs, hcase⟩ := ghatEoL_extract_witness I.sourcesSeq I.targetTerm I.targetCap
      I.toGraph ρ ss hss hpw hne hbd htar.1 htar.2 z hz
    rw [hxs]
    rcases hcase with ⟨s, hs, rfl, hbad⟩ | ⟨hlen, hpwT, hts⟩ | ⟨hlen, hpwS, hss'⟩
    · exact ⟨I.wit_le_witBound ρ ss [s] hss (Or.inl hpos)
        (fun x hx => (List.mem_singleton.mp hx) ▸ hbd s hs),
        ⟨ss, [s], hss, rfl, Or.inl ⟨s, hs, rfl, hbad⟩⟩⟩
    · exact ⟨I.wit_le_witBound ρ ss xs hss (Or.inl (by omega)) (fun t ht => (hts t ht).1),
        ⟨ss, xs, hss, rfl, Or.inr (Or.inl ⟨hlen, hpwT, hts⟩)⟩⟩
    · exact ⟨I.wit_le_witBound ρ ss xs hss (Or.inr (by omega)) (fun x hx => (hss' x hx).2.1),
        ⟨ss, xs, hss, rfl, Or.inr (Or.inr ⟨hlen, hpwS, hss'⟩)⟩⟩

/-- Canonical `[0]`-source, `p = 1` Remark-3 embedding of any `PV1EndOfLineInstance`. -/
def eolToMultiSourceGenEoL {ctx : Nat} (I : PV1EndOfLineInstance ctx) :
    PV1MultiSourceGenEoLInstance ctx where
  bound := I.bound
  defaultSourceRaw := zeroTerm
  extraSourcesSeq := zeroTerm
  targetCap := zeroTerm
  targetRaw := oneTerm
  predRaw := I.predRaw
  succRaw := I.succRaw

/-- **Hollender–Goldberg Remark 3 (`EoL ≤_m MS-Gen-EoL`, `eol_reduces_to_multiSourceGenEoL`):**
Embeds `EoL` cleanly into `[0]`-source, `p = 1` `PV1MultiSourceGenEoLInstance`. -/
def eol_reduces_to_multiSourceGenEoL {ctx : Nat} (I : PV1EndOfLineInstance ctx) :
    ManyOneReduces I.toSearchProblem (eolToMultiSourceGenEoL I).toSearchProblem where
  instMap i := .proj i
  witMap := (seqHeadTerm (.var 0)).toFunc
  sound ρ w hw := by
    let M := eolToMultiSourceGenEoL I
    rw [show (fun i => evalPV1Pure (.proj i) ρ) = ρ from rfl] at hw
    change M.toSearchProblem.IsSolution ρ w at hw
    rw [PV1MultiSourceGenEoLInstance.toSearchProblem_isSolution_iff] at hw
    rw [PV1EndOfLineInstance.toSearchProblem_isSolution_iff, evalPV1Pure_toFunc,
      evalTermPure_seqHeadTerm, evalTermPure_var, consEnv_zero]
    rcases hw.2 with ⟨ss, xs, hss, rfl, hcase⟩
    have hcons : evalTermPure ρ (seqConsTerm (minTerm zeroTerm I.bound)
        (seqFilterTerm (.le (.var 0) (I.bound.rename Fin.succ)) zeroTerm)) = encSeq [0] := by
      rw [evalTermPure_seqConsTerm, evalTermPure_minTerm, evalTermPure_zeroTerm,
        show Nat.min 0 (evalTermPure ρ I.bound) = 0 from by unfold Nat.min; simp,
        evalTermPure_seqFilterTerm ρ _ zeroTerm [] rfl]
      rfl
    have hss0 : evalTermPure ρ M.sourcesSeq = encSeq [0] := by
      dsimp only [PV1MultiSourceGenEoLInstance.sourcesSeq, PV1MultiSourceGenEoLInstance.toMSEoL,
        PV1MultiSourceEoLInstance.sourcesSeq, PV1MultiSourceEoLInstance.defaultSource,
        eolToMultiSourceGenEoL, M]
      rw [evalTermPure_condSharp, (evalSharp_isEncSeqForm_iff ρ zeroTerm).mpr ⟨[], rfl⟩]
      simp only [↓reduceIte]
      exact evalTermPure_seqSortTerm ρ _ _ hcons
    have heq : ss = [0] := encSeq_injective (hss.symm.trans hss0)
    subst heq
    have htar1 : evalTermPure ρ M.targetTerm = 1 := by
      dsimp only [PV1MultiSourceGenEoLInstance.targetTerm, eolToMultiSourceGenEoL, M, evalTermPure]
      rw [evalTerm_maxTerm, evalTerm_oneTerm, PV1BoundedArithmetic.evalTerm_minTerm, evalTerm_oneTerm,
        evalTerm_bitLenTerm, evalTerm_s1Term, evalTerm_zeroTerm, bitLen_s1, bitLen_zero]
      rfl
    rcases hcase with ⟨s, hs, rfl, hbad⟩ | ⟨hlen, _, hts⟩ | ⟨hlen, _, hss'⟩
    · have hs0 : s = 0 := List.mem_singleton.mp hs
      subst hs0; simp only [encSeq, fstNat_seqConsNat]
      exact ⟨Nat.zero_le _, Or.inl ⟨rfl, hbad⟩⟩
    · cases xs with
      | nil => simp at hlen
      | cons z _ =>
          have hz := hts z List.mem_cons_self
          simp only [encSeq, fstNat_seqConsNat]
          by_cases hz0 : z = 0
          · exact ⟨hz.1, Or.inl ⟨hz0, Or.inr (hz0 ▸ hz.2.1)⟩⟩
          · exact ⟨hz.1, Or.inr ⟨hz0, Or.inl ⟨hz.2.1, hz.2.2⟩⟩⟩
    · rw [htar1] at hlen
      cases xs with
      | nil => simp at hlen
      | cons z _ =>
          have hz := hss' z List.mem_cons_self
          simp only [encSeq, fstNat_seqConsNat]
          have hne0 : z ≠ 0 := fun h0 => hz.1 (h0 ▸ List.mem_singleton.mpr rfl)
          exact ⟨hz.2.1, Or.inr ⟨hne0, Or.inr ⟨hz.2.2.2, hz.2.2.1⟩⟩⟩

end PNP.MultipleSolutionEOLEquivCore



