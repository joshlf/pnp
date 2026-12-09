/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BKT14HerbrandizedOrderingAndStudentTeacherCore
import PNP.RelativizedT12PLSWitnessing
import Mathlib.Tactic.Ring

/-!
# Relativized `T¹₂ + iWPHP(PV₁) ⊬ HOP` and `T¹₂ + WRAM(PV₁) ⊬ HOP` (BKT '14 §3)

Formalizes Section 3 of Samuel R. Buss, Leszek Aleksander Kołodziejczyk, and Neil Thapen,
*Fragments of Approximate Counting*, *The Journal of Symbolic Logic*, Vol. 79, Issue 2,
pp. 496–525 (2014), `doi:10.1017/jsl.2013.37`:

1. **Four-Oracle Query Locality & Substructure Restriction (`Claim 1` & `Claim 2`):**
   - `HOPPartialStruct.IsSuffixOf` preservation under `extendTotal`, `moveToBottom`, and `restrict`.
   - `GoodPartialStructIWPHP` over genuine clocked `RelPV1Func 2` functions `f_a : [a²] → [a]`
     with explicit query-touch accounting (`touchedPoints_length_le`).
   - Explicit unrestricted-extension overflow counterexample (`c = 64, ℓ = 2`) showing why
     returning a total extension `H_i` breaks `|P| < c / 3`, paired with the repaired
     substructure restriction `P' := P ∪ touched(f_a(x₁)) ∪ touched(f_a(x₂))` keeping
     `|H'| ≤ |P| + 4ℓ`.
   - `bkt14_thm8_claim1_skolem_extend`, `bkt14_thm8_claim1_any_query`, and
     `bkt14_thm8_claim2_compress` (`|H'| ≤ 4 n ℓ`).
2. **`Theorem 8` & `Corollary 9` (`T¹₂(α) + iWPHP(PV₁(α)) ⊬ HOP`):**
   - Clocked `RelPV1PLSInstance` refutation (`bkt14_thm8_pls_refutation`) via cost-minimal
     good partial structures.
   - Syntactic `T12AlphaProof` unprovability (`bkt14_thm8_t12_iwphp_unprovable_hop`) wired
     directly through `t12Alpha_general_sigma1b_witnessing_relPLS`.
   - `∀Σ₁ᵇ(α)` separation `bkt14_cor9_t12_iwphp_vs_t22_apc2` contrasting `T¹₂(α) + iWPHP(PV₁(α))`
     with `T²₂(α)` (`bkt14_prop4_relT22_proves_hop`) and `APC₂(α)` (`bkt14_prop4_apc2_hop_via_dwphp`).
3. **`Theorem 10` (`T¹₂(α) + WRAM(PV₁(α)) ⊬ HOP`):**
   - Iterated logarithm `logStar`, constructive finite Ramsey theorem (`R(r, s) ≤ 2^{r+s-2}`,
     homogeneous subset of `[m]` of size `bitLen m / 2`), and explicit threshold sharpness
     counterexamples:
     - Stage-budget overflow at `ℓ = 3, c = 110 > 12 ℓ²` vs. sufficient `c > 216 ℓ³`;
     - Small-size threshold failure at `a = 2` vs. sufficient `|a| ≥ 4`;
     - Parikh-degree threshold failure at `D = 3, |c| = 64, log*(a) = 4` vs. sufficient
       `log*(c) ≥ 2 D` (`|c| ≥ 42`).
   - Unified `Claim 1` (covering both `a ≥ ⌊c^{1/3}⌋` and `a < ⌊c^{1/3}⌋` via `m = min a d₀`),
     `Claim 2`, and `bkt14_thm10_pls_refutation`.
-/

namespace PNP.BKT14T12InjectiveWPHPAndWRAMSeparation

open PNP.RelativizedBoundedArithmetic
open PNP.RelativizedT12PLSWitnessing
open PNP.PV1BoundedArithmetic hiding consEnv_succ
open PNP.BussS12Witnessing
open PNP.BKT14HerbrandizedOrderingAndStudentTeacherCore

/-! ## Section 1: Suffix Preservation, Touched Points, and Oracle Locality -/

/-- `evalRelPV1 α f xs` is definitionally `(evalRelPV1WithQueries f α xs).1`. -/
private theorem evalRelPV1WithQueries_fst {k : Nat} (f : RelPV1Func k) (α : Oracle)
    (xs : Fin k → Nat) : (evalRelPV1WithQueries f α xs).1 = evalRelPV1 α f xs := rfl

/-- Symmetric oracle-locality helper: if `α` and `β` agree on the query trace under `β`, then
`evalRelPV1WithQueries f α xs = evalRelPV1WithQueries f β xs`. -/
private theorem relPV1_oracle_locality_symm {k : Nat} (f : RelPV1Func k) (α β : Oracle)
    (xs : Fin k → Nat) (h : ∀ q ∈ (evalRelPV1WithQueries f β xs).2, α q = β q) :
    evalRelPV1WithQueries f α xs = evalRelPV1WithQueries f β xs :=
  (relPV1_oracle_locality f β α xs fun q hq => (h q hq).symm).symm

/-- `G` is a top-suffix of `H` when `H.chain = pre ++ G.chain` for some prefix `pre`.
Every `extendTotal`, disjoint `moveToBottom`, and `G`-preserving `restrict` preserves `hopIsSuffix`,
and `hopIsSuffix` implies `H.Extends G`. -/
def hopIsSuffix {c : Nat} (G H : HOPPartialStruct c) : Prop :=
  ∃ pre : List Nat, H.chain = pre ++ G.chain

/-- `hopIsSuffix G H` implies `H.Extends G`. -/
theorem hopPartialStruct_extends_of_isSuffixOf {c : Nat} {G H : HOPPartialStruct c}
    (hsuf : hopIsSuffix G H) : H.Extends G := by
  obtain ⟨pre, hchain⟩ := hsuf
  have hnd_app : (pre ++ G.chain).Nodup := hchain ▸ H.nodup
  obtain ⟨hpre_nd, _, hdisj⟩ := List.nodup_append.mp hnd_app
  have hrng : ∀ p ∈ pre, p < c := fun p hp =>
    H.inRange p (hchain ▸ List.mem_append_left G.chain hp)
  have hdisj' : ∀ p ∈ pre, p ∉ G.chain := fun p hp hG => hdisj p hp p hG rfl
  have heq : H = G.prependFresh pre hpre_nd hrng hdisj' := by
    cases H; simp only [HOPPartialStruct.prependFresh]; congr
  rw [heq]
  exact hopPartialStruct_prependFresh_extends G pre hpre_nd hrng hdisj'

/-- `G` is always a top-suffix of `G.extendTotal`. -/
theorem hopPartialStruct_isSuffixOf_extendTotal {c : Nat} (G : HOPPartialStruct c) :
    hopIsSuffix G G.extendTotal :=
  ⟨(List.range c).filter (fun p => !decide (p ∈ G.chain)), rfl⟩

/-- Moving any point `p₁ ∉ G.chain` to the bottom of `H` preserves `hopIsSuffix`. -/
theorem hopPartialStruct_isSuffixOf_moveToBottom {c : Nat} {G H : HOPPartialStruct c}
    (hsuf : hopIsSuffix G H) (p₁ : Nat) (hp₁ : p₁ ∈ H.chain) (hnG : p₁ ∉ G.chain) :
    hopIsSuffix G (H.moveToBottom p₁ hp₁) := by
  obtain ⟨pre, hchain⟩ := hsuf
  have hp₁_pre : p₁ ∈ pre := by
    rw [hchain] at hp₁
    exact (List.mem_append.mp hp₁).resolve_right hnG
  refine ⟨p₁ :: pre.erase p₁, ?_⟩
  change p₁ :: H.chain.erase p₁ = p₁ :: pre.erase p₁ ++ G.chain
  rw [hchain, List.erase_append_left G.chain hp₁_pre]; rfl

/-- Restricting `H` with `keep` such that `∀ p ∈ G.chain, keep p = true` preserves `hopIsSuffix`. -/
theorem hopPartialStruct_isSuffixOf_restrict {c : Nat} {G H : HOPPartialStruct c}
    (hsuf : hopIsSuffix G H) (keep : Nat → Bool) (hkeep : ∀ p ∈ G.chain, keep p = true) :
    hopIsSuffix G (H.restrict keep) := by
  obtain ⟨pre, hchain⟩ := hsuf
  refine ⟨pre.filter keep, ?_⟩
  simp only [HOPPartialStruct.restrict, hchain, List.filter_append]
  congr 1
  exact List.filter_eq_self.mpr hkeep

/-- Points of `[c]` directly touched by a single encoded oracle query `q` under `H`:
- `q % 4 = 0` (`p ≼ q'?`): `[fstNat (q / 4), sndNat (q / 4)]`
- `q % 4 = 1` (`h(p) = ?`): `[p, y]` if `H.pred? p = some y`, else `[p]`
- `q % 4 ∈ {2, 3}` (Skolem query): `[]`. -/
def decodeQueryPoints {c : Nat} (H : HOPPartialStruct c) (q : Nat) : List Nat :=
  match q % 4 with
  | 0 => [fstNat (q / 4), sndNat (q / 4)]
  | 1 =>
      let x := q / 4
      match H.pred? x with
      | some y => [x, y]
      | none => [x]
  | _ => []

/-- Every single query touches at most `2` points. -/
theorem decodeQueryPoints_length_le_two {c : Nat} (H : HOPPartialStruct c) (q : Nat) :
    (decodeQueryPoints H q).length ≤ 2 := by
  unfold decodeQueryPoints
  split
  · simp
  · dsimp only; split <;> simp
  · simp

/-- Deduplicated list of all points touched by a query trace `qs` under `H`. -/
def touchedPoints {c : Nat} (H : HOPPartialStruct c) (qs : List Nat) : List Nat :=
  qs.flatMap (decodeQueryPoints H)

/-- Total points touched by `qs` has length at most `2 * qs.length`. -/
theorem touchedPoints_length_le {c : Nat} (H : HOPPartialStruct c) (qs : List Nat) :
    (touchedPoints H qs).length ≤ 2 * qs.length := by
  induction qs with
  | nil => simp [touchedPoints]
  | cons q rest ih =>
      simp only [touchedPoints, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      have h2 := decodeQueryPoints_length_le_two H q
      omega

/-- A two-oracle `(≼, h)` query `q` is defined in `H : HOPPartialStruct c` if:
- `q % 4 = 0` (`x ≼ y?`): whenever `x < c ∧ y < c`, both `x, y ∈ H.chain`;
- `q % 4 = 1` (`h(x) = ?`): whenever `x < c`, `H.pred? x` is `some y`;
- `q % 4 ≥ 2`: trivially defined (two-oracle returns `0`). -/
def HOPQueryDefined {c : Nat} (H : HOPPartialStruct c) (q : Nat) : Prop :=
  match q % 4 with
  | 0 =>
      let x := fstNat (q / 4)
      let y := sndNat (q / 4)
      (x < c ∧ y < c) → x ∈ H.chain ∧ y ∈ H.chain
  | 1 =>
      let x := q / 4
      x < c → ∃ y, H.pred? x = some y
  | _ => True

/-- Helper: `H.rank? x = none` whenever `x ≥ c`. -/
private theorem hopPartialStruct_rank?_ge {c : Nat} (H : HOPPartialStruct c) {x : Nat}
    (hx : c ≤ x) : H.rank? x = none := by
  cases h : H.rank? x with
  | none => rfl
  | some i =>
      have hmem : x ∈ H.chain := (listPos?_isSome_iff H.chain x).mp ⟨i, h⟩
      have hlt := H.inRange x hmem
      omega

/-- Helper: `H.leq? x y = none` whenever `c ≤ x` or `c ≤ y`. -/
private theorem hopPartialStruct_leq?_outOfRange {c : Nat} (H : HOPPartialStruct c) {x y : Nat}
    (h : c ≤ x ∨ c ≤ y) : H.leq? x y = none := by
  simp only [HOPPartialStruct.leq?]
  rcases h with hx | hy
  · rw [hopPartialStruct_rank?_ge H hx]
  · rw [hopPartialStruct_rank?_ge H hy]
    cases H.rank? x <;> rfl

/-- Helper: `H.pred? x = none` whenever `c ≤ x`. -/
private theorem hopPartialStruct_pred?_outOfRange {c : Nat} (H : HOPPartialStruct c) {x : Nat}
    (hx : c ≤ x) : H.pred? x = none := by
  simp only [HOPPartialStruct.pred?, hopPartialStruct_rank?_ge H hx]

/-- Any `HOPPartialStruct` extension preserves defined two-oracle queries and their answers. -/
theorem hopQuery_answer_extends {c : Nat} {H' H : HOPPartialStruct c}
    (hext : H'.Extends H) {q : Nat} (hdef : HOPQueryDefined H q) :
    H'.toOracle q = H.toOracle q ∧ HOPQueryDefined H' q := by
  have hlt4 : q % 4 < 4 := Nat.mod_lt q (by omega)
  simp only [HOPPartialStruct.toOracle, encodeTwoOracle, HOPPartialStruct.toTwoOracle]
  simp only [HOPQueryDefined] at hdef ⊢
  match hm : q % 4 with
  | 0 =>
      simp only [hm] at hdef ⊢
      set x := fstNat (q / 4)
      set y := sndNat (q / 4)
      by_cases hxy : x < c ∧ y < c
      · obtain ⟨hx, hy⟩ := hdef hxy
        obtain ⟨rx, hrx⟩ := (listPos?_isSome_iff H.chain x).mpr hx
        obtain ⟨ry, hry⟩ := (listPos?_isSome_iff H.chain y).mpr hy
        have hleq : H.leq? x y = some (decide (rx ≤ ry)) := by
          simp [HOPPartialStruct.leq?, HOPPartialStruct.rank?, hrx, hry]
        have hleq' := hext.2.1 x y (decide (rx ≤ ry)) hleq
        exact ⟨by simp only [hleq, hleq'], fun _ => ⟨hext.1 x hx, hext.1 y hy⟩⟩
      · have hor : c ≤ x ∨ c ≤ y := by omega
        simp only [hopPartialStruct_leq?_outOfRange H' hor, hopPartialStruct_leq?_outOfRange H hor]
        exact ⟨trivial, fun h => False.elim (hxy h)⟩
  | 1 =>
      simp only [hm] at hdef ⊢
      set x := q / 4
      by_cases hx : x < c
      · obtain ⟨y, hy⟩ := hdef hx
        have hy' := hext.2.2 x y hy
        exact ⟨by rw [hy, hy'], fun _ => ⟨y, hy'⟩⟩
      · rw [hopPartialStruct_pred?_outOfRange H' (by omega),
          hopPartialStruct_pred?_outOfRange H (by omega)]
        exact ⟨rfl, fun h => False.elim (hx h)⟩
  | 2 | 3 => exact ⟨rfl, trivial⟩
  | _ + 4 => omega

/-- Restricting `H` to `keep` preserves every defined query whose touched points are kept. -/
theorem hopQuery_answer_restrict {c : Nat} (H : HOPPartialStruct c) (keep : Nat → Bool)
    {q : Nat} (hdef : HOPQueryDefined H q)
    (hkept : ∀ p ∈ decodeQueryPoints H q, keep p = true) :
    (H.restrict keep).toOracle q = H.toOracle q ∧ HOPQueryDefined (H.restrict keep) q := by
  have hlt4 : q % 4 < 4 := Nat.mod_lt q (by omega)
  have hpres := hopPartialStruct_restrict_preserves H keep
  simp only [HOPPartialStruct.toOracle, encodeTwoOracle, HOPPartialStruct.toTwoOracle]
  simp only [HOPQueryDefined] at hdef ⊢
  simp only [decodeQueryPoints] at hkept
  match hm : q % 4 with
  | 0 =>
      simp only [hm] at hdef hkept ⊢
      set x := fstNat (q / 4)
      set y := sndNat (q / 4)
      have hkx : keep x = true := hkept x (by simp)
      have hky : keep y = true := hkept y (by simp)
      by_cases hxy : x < c ∧ y < c
      · obtain ⟨hx, hy⟩ := hdef hxy
        obtain ⟨rx, hrx⟩ := (listPos?_isSome_iff H.chain x).mpr hx
        obtain ⟨ry, hry⟩ := (listPos?_isSome_iff H.chain y).mpr hy
        have hleq : H.leq? x y = some (decide (rx ≤ ry)) := by
          simp [HOPPartialStruct.leq?, HOPPartialStruct.rank?, hrx, hry]
        have hleq' := hpres.1 x y (decide (rx ≤ ry)) hkx hky hleq
        refine ⟨by simp only [hleq, hleq'], fun _ => ?_⟩
        exact ⟨List.mem_filter.mpr ⟨hx, hkx⟩, List.mem_filter.mpr ⟨hy, hky⟩⟩
      · have hor : c ≤ x ∨ c ≤ y := by omega
        simp only [hopPartialStruct_leq?_outOfRange (H.restrict keep) hor,
          hopPartialStruct_leq?_outOfRange H hor]
        exact ⟨trivial, fun h => False.elim (hxy h)⟩
  | 1 =>
      simp only [hm] at hdef hkept ⊢
      set x := q / 4
      by_cases hx : x < c
      · obtain ⟨y, hy⟩ := hdef hx
        simp only [hy] at hkept
        have hkx : keep x = true := hkept x (by simp)
        have hky : keep y = true := hkept y (by simp)
        have hy' := hpres.2 x y hkx hky hy
        exact ⟨by rw [hy, hy'], fun _ => ⟨y, hy'⟩⟩
      · rw [hopPartialStruct_pred?_outOfRange (H.restrict keep) (by omega),
          hopPartialStruct_pred?_outOfRange H (by omega)]
        exact ⟨rfl, fun h => False.elim (hx h)⟩
  | 2 | 3 => exact ⟨rfl, trivial⟩
  | _ + 4 => omega

/-- Moving `p₁ ∈ H.chain` to the bottom preserves every defined query that does not touch `p₁`. -/
theorem hopQuery_answer_moveToBottom {c : Nat} (H : HOPPartialStruct c)
    (p₁ : Nat) (hp₁ : p₁ ∈ H.chain) {q : Nat}
    (hdef : HOPQueryDefined H q) (hnt : p₁ ∉ decodeQueryPoints H q) :
    (H.moveToBottom p₁ hp₁).toOracle q = H.toOracle q ∧
      HOPQueryDefined (H.moveToBottom p₁ hp₁) q := by
  have hlt4 : q % 4 < 4 := Nat.mod_lt q (by omega)
  have hpres := hopPartialStruct_moveToBottom_preserves H p₁ hp₁
  have hmem := hopPartialStruct_moveToBottom_mem H p₁ hp₁
  simp only [HOPPartialStruct.toOracle, encodeTwoOracle, HOPPartialStruct.toTwoOracle]
  simp only [HOPQueryDefined] at hdef ⊢
  simp only [decodeQueryPoints] at hnt
  match hm : q % 4 with
  | 0 =>
      simp only [hm] at hdef hnt ⊢
      set x := fstNat (q / 4)
      set y := sndNat (q / 4)
      have hxp : x ≠ p₁ := fun heq => hnt (by simp [heq])
      have hyp : y ≠ p₁ := fun heq => hnt (by simp [heq])
      refine ⟨?_, fun hxy => ?_⟩
      · exact congrArg (fun o => if o.getD false = true then 1 else 0) (hpres.1 x y hxp hyp)
      · obtain ⟨hx, hy⟩ := hdef hxy
        exact ⟨(hmem x).mpr hx, (hmem y).mpr hy⟩
  | 1 =>
      simp only [hm] at hdef hnt ⊢
      set x := q / 4
      by_cases hx : x < c
      · obtain ⟨y, hy⟩ := hdef hx
        simp only [hy] at hnt
        have hxp : x ≠ p₁ := fun heq => hnt (by simp [heq])
        have hyp : y ≠ p₁ := fun heq => hnt (by simp [heq])
        have hy' := hpres.2.1 x y hxp hyp hy
        exact ⟨by rw [hy, hy'], fun _ => ⟨y, hy'⟩⟩
      · rw [hopPartialStruct_pred?_outOfRange (H.moveToBottom p₁ hp₁) (by omega),
          hopPartialStruct_pred?_outOfRange H (by omega)]
        exact ⟨rfl, fun h => False.elim (hx h)⟩
  | 2 | 3 => exact ⟨rfl, trivial⟩
  | _ + 4 => omega

/-- On a total `H : HOPPartialStruct c` (`∀ p < c, p ∈ H.chain`, `0 < H.chain.length`), a query
`q` is defined in `H` iff `q ≠ predQueryKey H.chain[0]`. -/
theorem hopQueryDefined_of_total_iff {c : Nat} (H : HOPPartialStruct c)
    (htot : ∀ p < c, p ∈ H.chain) (h0 : 0 < H.chain.length) (q : Nat) :
    HOPQueryDefined H q ↔ q ≠ predQueryKey H.chain[0] := by
  have hlt4 : q % 4 < 4 := Nat.mod_lt q (by omega)
  simp only [HOPQueryDefined, predQueryKey]
  match hm : q % 4 with
  | 0 =>
      constructor
      · intro _ heq; omega
      · intro _ hxy; exact ⟨htot _ hxy.1, htot _ hxy.2⟩
  | 1 =>
      set x := q / 4
      constructor
      · intro hdef heq
        have hx_eq : x = H.chain[0] := by omega
        have hxlt : x < c := hx_eq ▸ H.inRange _ (List.getElem_mem h0)
        obtain ⟨y, hy⟩ := hdef hxlt
        rw [hx_eq, hopPartialStruct_pred?_getElem_zero H h0] at hy
        cases hy
      · intro hne hxlt
        obtain ⟨idx, hidx⟩ := (listPos?_isSome_iff H.chain x).mpr (htot x hxlt)
        obtain ⟨hlt, hval⟩ := listPos?_eq_some hidx
        cases idx with
        | zero =>
            exfalso; apply hne
            have : q = 4 * (q / 4) + q % 4 := (Nat.div_add_mod q 4).symm
            omega
        | succ idx' =>
            refine ⟨H.chain[idx'], ?_⟩
            rw [← hval]
            exact hopPartialStruct_pred?_getElem_succ H hlt
  | 2 => exact ⟨fun _ heq => by omega, fun _ => trivial⟩
  | 3 => exact ⟨fun _ heq => by omega, fun _ => trivial⟩
  | _ + 4 => omega

/-- If `G.size < c / 3` and `0 < c`, then `G.extendTotal` is nonempty and its bottom point lies
outside `G.chain`. -/
private theorem hopPartialStruct_extendTotal_head_nin {c : Nat} (G : HOPPartialStruct c)
    (hG : G.size < c / 3) (hc : 0 < c) :
    ∃ h0 : 0 < G.extendTotal.chain.length, G.extendTotal.chain[0] ∉ G.chain := by
  have hspec := hopPartialStruct_extendTotal_spec G
  have h0 : 0 < G.extendTotal.chain.length := by change 0 < G.extendTotal.size; rw [hspec.2.2]; omega
  refine ⟨h0, ?_⟩
  have hmiss_ne : ((List.range c).filter (fun p => !decide (p ∈ G.chain))) ≠ [] := by
    intro hemp
    have hlen : G.extendTotal.chain.length = G.chain.length := by
      simp [HOPPartialStruct.extendTotal, HOPPartialStruct.prependFresh, hemp]
    have hsz : G.extendTotal.size = c := hspec.2.2
    change G.chain.length < c / 3 at hG; change G.extendTotal.chain.length = c at hsz; omega
  cases hml : (List.range c).filter (fun p => !decide (p ∈ G.chain)) with
  | nil => exact absurd hml hmiss_ne
  | cons m ms =>
      have hm_nin : m ∉ G.chain := by
        have h := (List.mem_filter.mp (hml ▸ List.mem_cons_self)).2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h; exact h
      have hget0 : G.extendTotal.chain[0] = m := by
        simp [HOPPartialStruct.extendTotal, HOPPartialStruct.prependFresh, hml]
      rwa [hget0]

/-- If `forbid.length < c`, there exists a fresh point `y < c` with `y ∉ forbid`. -/
private theorem bkt14_exists_fresh_lt (c : Nat) (forbid : List Nat) (hlt : forbid.length < c) :
    ∃ y < c, y ∉ forbid := by
  by_contra hno
  have hsub : (List.range c).Subperm forbid :=
    List.Nodup.subperm List.nodup_range fun p hp => by
      by_contra hnin; exact hno ⟨p, List.mem_range.mp hp, hnin⟩
  have hle := hsub.length_le; rw [List.length_range] at hle; omega

/-- Complement partition length identity: `|(L.filter p)| + |(L.filter (!p))| = L.length`. -/
private theorem bkt14_filter_compl_sum {α : Type} (L : List α) (p : α → Bool) :
    (L.filter p).length + (L.filter fun x => !p x).length = L.length := by
  induction L with
  | nil => simp
  | cons u us ih =>
      simp only [List.filter_cons]
      cases p u <;> simp [List.length_cons] <;> omega

/-- Shared two-oracle (`≼` or `h`) `Claim 1` step on any `HOPPartialStruct c`: if `H.size < c / 3`
and `12 < c`, any query `q` with `q % 4 ∈ {0, 1}` is made `HOPQueryDefined` by prepending a fresh
prefix `pre` of length `≤ 2`. -/
private theorem hopPartialStruct_define_hopQuery {c : Nat} (H : HOPPartialStruct c)
    (hH : H.size < c / 3) (_hc : 12 < c) (q : Nat) (hq : q % 4 = 0 ∨ q % 4 = 1) :
    ∃ (pre : List Nat) (hnd : pre.Nodup) (hrng : ∀ p ∈ pre, p < c) (hdisj : ∀ p ∈ pre, p ∉ H.chain),
      pre.length ≤ 2 ∧ HOPQueryDefined (H.prependFresh pre hnd hrng hdisj) q := by
  rcases hq with hm | hm
  · set x := fstNat (q / 4)
    set y := sndNat (q / 4)
    by_cases hxy : x < c ∧ y < c
    · let pre := ([x, y].dedup).filter (fun p => !decide (p ∈ H.chain))
      have hnd : pre.Nodup := (List.nodup_dedup _).filter _
      have hrng : ∀ p ∈ pre, p < c := fun p hp => by
        have h1 : p ∈ [x, y] := List.mem_dedup.mp (List.mem_filter.mp hp).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl <;> [exact hxy.1; exact hxy.2]
      have hdisj : ∀ p ∈ pre, p ∉ H.chain := fun p hp => by
        have h := (List.mem_filter.mp hp).2
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h; exact h
      have hpre_le : pre.length ≤ 2 := by
        have h1 : pre.length ≤ ([x, y].dedup).length :=
          List.length_filter_le (fun p => !decide (p ∈ H.chain)) ([x, y].dedup)
        have h2 := (List.dedup_sublist [x, y]).length_le
        simp only [List.length_cons, List.length_nil] at h2; omega
      refine ⟨pre, hnd, hrng, hdisj, hpre_le, ?_⟩
      simp only [HOPQueryDefined, hm]
      intro _; constructor
      · by_cases hx : x ∈ H.chain
        · exact List.mem_append_right _ hx
        · exact List.mem_append_left _ (List.mem_filter.mpr
            ⟨List.mem_dedup.mpr List.mem_cons_self,
              by simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hx⟩)
      · by_cases hy : y ∈ H.chain
        · exact List.mem_append_right _ hy
        · exact List.mem_append_left _ (List.mem_filter.mpr
            ⟨List.mem_dedup.mpr (List.mem_cons_of_mem _ List.mem_cons_self),
              by simp only [Bool.not_eq_true', decide_eq_false_iff_not]; exact hy⟩)
    · refine ⟨[], List.nodup_nil, fun _ h => False.elim (List.not_mem_nil h),
        fun _ h => False.elim (List.not_mem_nil h), by simp, ?_⟩
      simp only [HOPQueryDefined, hm]; exact fun h => False.elim (hxy h)
  · set x := q / 4
    by_cases hx : x < c
    · by_cases hxH : x ∈ H.chain
      · obtain ⟨idx, hidx⟩ := (listPos?_isSome_iff H.chain x).mpr hxH
        cases idx with
        | zero =>
            obtain ⟨y, hy_lt, hy_nin⟩ := bkt14_exists_fresh_lt c H.chain (by change H.chain.length < c / 3 at hH; omega)
            refine ⟨[y], List.nodup_singleton y,
              fun p hp => (List.mem_singleton.mp hp) ▸ hy_lt,
              fun p hp => (List.mem_singleton.mp hp) ▸ hy_nin, by simp, ?_⟩
            simp only [HOPQueryDefined, hm]; intro _
            obtain ⟨hlt0, hval0⟩ := listPos?_eq_some hidx
            let H1 := H.prependFresh [y] (List.nodup_singleton y)
              (fun p hp => (List.mem_singleton.mp hp) ▸ hy_lt)
              (fun p hp => (List.mem_singleton.mp hp) ▸ hy_nin)
            have hlt1 : 1 < H1.chain.length := by simp [H1, HOPPartialStruct.prependFresh]; omega
            have hget1 : H1.chain[1] = x := by
              simp only [H1, HOPPartialStruct.prependFresh, List.singleton_append, List.getElem_cons_succ]; exact hval0
            exact ⟨y, by have hpr := hopPartialStruct_pred?_getElem_succ H1 hlt1; rwa [hget1] at hpr⟩
        | succ idx' =>
            refine ⟨[], List.nodup_nil, fun _ h => False.elim (List.not_mem_nil h),
              fun _ h => False.elim (List.not_mem_nil h), by simp, ?_⟩
            simp only [HOPQueryDefined, hm]; intro _
            obtain ⟨hlt, hval⟩ := listPos?_eq_some hidx
            have hnil : H.prependFresh [] List.nodup_nil
                (fun _ h => False.elim (List.not_mem_nil h))
                (fun _ h => False.elim (List.not_mem_nil h)) = H := by cases H; rfl
            rw [hnil]
            exact ⟨H.chain[idx'], by have hpr := hopPartialStruct_pred?_getElem_succ H hlt; rwa [hval] at hpr⟩
      · obtain ⟨y, hy_lt, hy_nin⟩ := bkt14_exists_fresh_lt c (x :: H.chain) (by
          change H.chain.length < c / 3 at hH; simp only [List.length_cons]; omega)
        have hnd : ([y, x] : List Nat).Nodup :=
          List.nodup_cons.mpr ⟨fun hm => hy_nin ((List.mem_singleton.mp hm) ▸ List.mem_cons_self),
            List.nodup_singleton x⟩
        have hrng : ∀ p ∈ ([y, x] : List Nat), p < c := fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hy_lt
          · exact (List.mem_singleton.mp hp') ▸ hx
        have hdisj : ∀ p ∈ ([y, x] : List Nat), p ∉ H.chain := fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact fun h => hy_nin (List.mem_cons_of_mem _ h)
          · exact (List.mem_singleton.mp hp') ▸ hxH
        refine ⟨[y, x], hnd, hrng, hdisj, by simp, ?_⟩
        simp only [HOPQueryDefined, hm]; intro _
        let H2 := H.prependFresh [y, x] hnd hrng hdisj
        have hlt1 : 1 < H2.chain.length := by change 1 < ([y, x] ++ H.chain).length; simp
        exact ⟨y, hopPartialStruct_pred?_getElem_succ H2 hlt1⟩
    · refine ⟨[], List.nodup_nil, fun _ h => False.elim (List.not_mem_nil h),
        fun _ h => False.elim (List.not_mem_nil h), by simp, ?_⟩
      simp only [HOPQueryDefined, hm]; exact fun h => False.elim (hx h)

/-- Helper: first index of `q` in `qs`, or `qs.length` if `q ∉ qs`. -/
private def firstIdxOrLen (q : Nat) (qs : List Nat) : Nat :=
  (listPos? q qs).getD qs.length

private theorem firstIdxOrLen_lt_of_mem {q : Nat} {qs : List Nat} (hm : q ∈ qs) :
    firstIdxOrLen q qs < qs.length ∧ qs[firstIdxOrLen q qs]? = some q ∧
      q ∉ qs.take (firstIdxOrLen q qs) := by
  induction qs with
  | nil => cases hm
  | cons a rest ih =>
      by_cases haq : a = q
      · subst haq; simp [firstIdxOrLen, listPos?]
      · have hrest : q ∈ rest := (List.mem_cons.mp hm).resolve_left (Ne.symm haq)
        obtain ⟨i, hi⟩ := (listPos?_isSome_iff rest q).mpr hrest
        obtain ⟨hlt, hget, hnin⟩ := ih hrest
        have heq_f : firstIdxOrLen q (a :: rest) = firstIdxOrLen q rest + 1 := by
          simp [firstIdxOrLen, listPos?, haq, hi]
        refine ⟨by rw [heq_f, List.length_cons]; omega, ?_, ?_⟩
        · rw [heq_f, List.getElem?_cons_succ]; exact hget
        · rw [heq_f, List.take_succ_cons]
          intro hmem; rcases List.mem_cons.mp hmem with rfl | h'
          · exact haq rfl
          · exact hnin h'

private theorem predQueryKey_inj {x y : Nat} (h : predQueryKey x = predQueryKey y) : x = y := by
  simp only [predQueryKey] at h; omega

/-- Uniform `flatMap` length bound: if every element `x ∈ L` maps to a list of length `≤ B`, then
`(L.flatMap f).length ≤ B * L.length`. -/
theorem bkt14_flatMap_length_le_mul {α β : Type} (L : List α) (f : α → List β) (B : Nat)
    (hf : ∀ x ∈ L, (f x).length ≤ B) : (L.flatMap f).length ≤ B * L.length := by
  induction L with
  | nil => simp
  | cons a as ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have ha := hf a List.mem_cons_self
      have hrest := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
      have hmul : B * (as.length + 1) = B * as.length + B := by ring
      omega

/-- Prefix-preservation under `moveToBottom`: on a total `H : HOPPartialStruct c` with bottom
`p0 = H.chain[0]`, moving a point `p₁ ≠ p0` untouched by `f(xs)` strictly before `h(p0)` preserves
all prefix queries before `h(p0)` inside the prefix before `h(p₁)` under `H.moveToBottom p₁`,
and if `f(xs)` queried `h(p0)` then `h(p0)` also enters the prefix before `h(p₁)`. -/
private theorem hop_moveToBottom_prefix_preserved {c k : Nat} (H : HOPPartialStruct c)
    (htot : ∀ p < c, p ∈ H.chain) (h0 : 0 < H.chain.length)
    (p₁ : Nat) (hp₁ : p₁ ∈ H.chain) (hp₁_ne : p₁ ≠ H.chain[0])
    (f : RelPV1Func k) (xs : Fin k → Nat)
    (hnt : p₁ ∉ touchedPoints H ((evalRelPV1WithQueries f H.toOracle xs).2.take
      (firstIdxOrLen (predQueryKey H.chain[0]) (evalRelPV1WithQueries f H.toOracle xs).2))) :
    let p0 := H.chain[0]
    let H' := H.moveToBottom p₁ hp₁
    let qs := (evalRelPV1WithQueries f H.toOracle xs).2
    let qs' := (evalRelPV1WithQueries f H'.toOracle xs).2
    let m0 := firstIdxOrLen (predQueryKey p0) qs
    let m1 := firstIdxOrLen (predQueryKey p₁) qs'
    (∀ u ∈ qs.take m0, u ∈ qs'.take m1) ∧
    (predQueryKey p0 ∈ qs → predQueryKey p0 ∈ qs'.take m1) := by
  dsimp only
  set p0 := H.chain[0]
  set H' := H.moveToBottom p₁ hp₁
  set qs := (evalRelPV1WithQueries f H.toOracle xs).2
  set qs' := (evalRelPV1WithQueries f H'.toOracle xs).2
  set m0 := firstIdxOrLen (predQueryKey p0) qs
  set m1 := firstIdxOrLen (predQueryKey p₁) qs'
  have hm0_nin : predQueryKey p0 ∉ qs.take m0 := by
    by_cases hmp : predQueryKey p0 ∈ qs
    · exact (firstIdxOrLen_lt_of_mem hmp).2.2
    · exact fun hm => hmp (List.mem_of_mem_take hm)
  have hagr : ∀ q' ∈ qs.take m0, H.toOracle q' = H'.toOracle q' := fun q' hq' => by
    have hdef : HOPQueryDefined H q' :=
      (hopQueryDefined_of_total_iff H htot h0 q').mpr (fun hEq => hm0_nin (hEq ▸ hq'))
    have hnt' : p₁ ∉ decodeQueryPoints H q' := fun hm => hnt (List.mem_flatMap.mpr ⟨q', hq', hm⟩)
    exact (hopQuery_answer_moveToBottom H p₁ hp₁ hdef hnt').1.symm
  have hloc := (relPV1_prefix_locality f H.toOracle H'.toOracle xs m0 hagr).1
  have htake_m0 : qs'.take m0 = qs.take m0 := by
    have h := congrArg (List.take m0) hloc
    simpa only [List.take_take, Nat.min_eq_left (Nat.le_succ m0)] using h
  have hm0_le_m1 : m0 ≤ m1 := by
    by_contra hlt
    have hm1_lt_m0 : m1 < m0 := by omega
    have hlen_m0 := congrArg List.length htake_m0
    simp only [List.length_take] at hlen_m0
    have hm0_le_len : m0 ≤ qs.length := by
      cases h : listPos? (predQueryKey p0) qs with
      | none =>
          have : m0 = qs.length := by simp only [m0, firstIdxOrLen, h]; rfl
          omega
      | some idx =>
          have := (listPos?_eq_some h).1
          have : m0 = idx := by simp only [m0, firstIdxOrLen, h]; rfl
          omega
    have hm1_lt_qs' : m1 < qs'.length := by omega
    have hp1_in : predQueryKey p₁ ∈ qs' := by
      cases h : listPos? (predQueryKey p₁) qs' with
      | none =>
          have : m1 = qs'.length := by simp only [m1, firstIdxOrLen, h]; rfl
          omega
      | some idx => exact (listPos?_isSome_iff qs' _).mp ⟨idx, h⟩
    obtain ⟨_, hm1_get, _⟩ := firstIdxOrLen_lt_of_mem hp1_in
    change qs'[m1]? = some (predQueryKey p₁) at hm1_get
    have hp1_take : predQueryKey p₁ ∈ qs.take m0 := by
      rw [← htake_m0]
      let tk := qs'.take m0
      have hlt1 : m1 < tk.length := by simp [tk, List.length_take]; omega
      have hget1 : tk[m1]? = some (predQueryKey p₁) := by
        simp only [tk, List.getElem?_take_of_lt hm1_lt_m0]; exact hm1_get
      rw [List.getElem?_eq_getElem hlt1] at hget1
      exact (Option.some.inj hget1) ▸ List.getElem_mem hlt1
    have hp1_dec : p₁ ∈ decodeQueryPoints H (predQueryKey p₁) := by
      have hmod : (4 * p₁ + 1) % 4 = 1 := by omega
      have hdiv : (4 * p₁ + 1) / 4 = p₁ := by omega
      simp only [decodeQueryPoints, predQueryKey, hmod, hdiv]; cases H.pred? p₁ <;> simp
    exact hnt (List.mem_flatMap.mpr ⟨predQueryKey p₁, hp1_take, hp1_dec⟩)
  refine ⟨fun u hu => ?_, fun hp0_in => ?_⟩
  · rw [← htake_m0] at hu
    have htk : (qs'.take m1).take m0 = qs'.take m0 := by
      rw [List.take_take, Nat.min_eq_left hm0_le_m1]
    rw [← htk] at hu; exact List.mem_of_mem_take hu
  · obtain ⟨hm0_lt, hm0_get, _⟩ := firstIdxOrLen_lt_of_mem hp0_in
    change m0 < qs.length at hm0_lt
    change qs[m0]? = some (predQueryKey p0) at hm0_get
    have hm0_lt_m1 : m0 + 1 ≤ m1 := by
      by_contra hge
      have hm1_eq : m1 = m0 := by omega
      have hlen_eq : (qs'.take (m0 + 1)).length = (qs.take (m0 + 1)).length :=
        congrArg List.length hloc
      simp only [List.length_take] at hlen_eq
      have hp1_in : predQueryKey p₁ ∈ qs' := by
        cases h : listPos? (predQueryKey p₁) qs' with
        | none =>
            have : m1 = qs'.length := by simp only [m1, firstIdxOrLen, h]; rfl
            omega
        | some idx => exact (listPos?_isSome_iff qs' _).mp ⟨idx, h⟩
      obtain ⟨_, hm1_get, _⟩ := firstIdxOrLen_lt_of_mem hp1_in
      change qs'[m1]? = some (predQueryKey p₁) at hm1_get
      have hget_m0 : qs'[m0]? = qs[m0]? := by
        have ht1 := congrArg (fun l => l[m0]?) hloc
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)] at ht1
        exact ht1
      rw [hm1_eq, hget_m0, hm0_get] at hm1_get
      exact hp₁_ne (predQueryKey_inj (Option.some.inj hm1_get.symm))
    have hp0_take1 : predQueryKey p0 ∈ qs'.take (m0 + 1) := by
      rw [hloc]
      let tk := qs.take (m0 + 1)
      have hlt1 : m0 < tk.length := by simp [tk, List.length_take]; omega
      have hget1 : tk[m0]? = some (predQueryKey p0) := by
        simp only [tk, List.getElem?_take_of_lt (Nat.lt_succ_self m0)]; exact hm0_get
      have hval1 : tk[m0] = predQueryKey p0 := by
        rw [List.getElem?_eq_getElem hlt1] at hget1; exact Option.some.inj hget1
      exact hval1 ▸ List.getElem_mem hlt1
    have htk : (qs'.take m1).take (m0 + 1) = qs'.take (m0 + 1) := by
      rw [List.take_take, Nat.min_eq_left hm0_lt_m1]
    rw [← htk] at hp0_take1; exact List.mem_of_mem_take hp0_take1

/-! ## Section 2: `GoodPartialStructIWPHP`, Overflow Negative Control, `Claim 1` & `Claim 2` -/

/-- A clocked `RelPV1Func k` only queries the two-oracle channels `≼` (`% 4 = 0`) and `h` (`% 4 = 1`). -/
def UsesTwoOracleOnly {k : Nat} (f : RelPV1Func k) : Prop :=
  ∀ (α : Oracle) (xs : Fin k → Nat),
    ∀ q ∈ (evalRelPV1WithQueries f α xs).2, q % 4 = 0 ∨ q % 4 = 1

/-- If `f` uses only the two-oracle channels (`q % 4 ∈ {0, 1}`), then evaluating `f` under
`encodeFourOracle O` is identical to evaluating `f` under `encodeTwoOracle O.toTwoOracle`. -/
theorem evalRelPV1WithQueries_four_eq_two {k : Nat} (f : RelPV1Func k) (hf : UsesTwoOracleOnly f)
    (O : FourOracle) (xs : Fin k → Nat) :
    evalRelPV1WithQueries f (encodeFourOracle O) xs =
      evalRelPV1WithQueries f (encodeTwoOracle O.toTwoOracle) xs := by
  apply relPV1_oracle_locality
  intro q hq
  rcases hf (encodeFourOracle O) xs q hq with h0 | h1
  · simp only [encodeFourOracle, encodeTwoOracle, h0]
  · simp only [encodeFourOracle, encodeTwoOracle, h1]

/-- Lookup helper for an association list `List (Nat × α)`. -/
def assocLookup {α : Type} (a : Nat) : List (Nat × α) → Option α
  | [] => none
  | (k, v) :: rest => if k = a then some v else assocLookup a rest

/-- If `assocLookup a l = some v`, then `(a, v) ∈ l`. -/
theorem assocLookup_eq_some_mem {α : Type} :
    ∀ {l : List (Nat × α)} {a : Nat} {v : α},
      assocLookup a l = some v → (a, v) ∈ l
  | [], _, _, h => by simp [assocLookup] at h
  | (k, w) :: rest, a, v, h => by
      simp only [assocLookup] at h
      split_ifs at h with hka
      · subst hka; injection h with hw; subst hw; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (assocLookup_eq_some_mem h)

/-- On a key-duplicate-free association list, `(a, v) ∈ l` implies `assocLookup a l = some v`. -/
theorem assocLookup_of_mem {α : Type} :
    ∀ {l : List (Nat × α)} (_hnd : (l.map Prod.fst).Nodup) {a : Nat} {v : α},
      (a, v) ∈ l → assocLookup a l = some v
  | [], _, _, _, hm => nomatch hm
  | (k, w) :: rest, hnd, a, v, hm => by
      obtain ⟨hk_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hm with heq | hmem
      · injection heq with h1 h2; subst h1; subst h2; simp [assocLookup]
      · have hne : k ≠ a := fun h => hk_nin (by subst h; exact List.mem_map.mpr ⟨(k, v), hmem, rfl⟩)
        simp only [assocLookup, hne, ↓reduceIte]
        exact assocLookup_of_mem hrest_nd hmem

/-- `assocLookup a l` is `none` iff `a ∉ l.map Prod.fst`. -/
theorem assocLookup_eq_none_iff {α : Type} (l : List (Nat × α)) (a : Nat) :
    assocLookup a l = none ↔ a ∉ l.map Prod.fst := by
  induction l with
  | nil => simp [assocLookup]
  | cons kv rest ih =>
      rcases kv with ⟨k, v⟩
      simp only [assocLookup, List.map_cons, List.mem_cons, not_or]
      split_ifs with hka
      · subst hka; simp
      · rw [ih]; exact ⟨fun h => ⟨Ne.symm hka, h⟩, fun h => h.2⟩

/-- Good partial structure for BKT '14 Theorem 8 (`T¹₂(α) + iWPHP(PV₁(α)) ⊬ HOP`):
a linear partial ordering `hop : HOPPartialStruct c` together with a finite map `skolem`
assigning collision pairs `(r₁(a), r₂(a))` (`r₁(a) < r₂(a) < a²`, `f_a(r₁(a)) = f_a(r₂(a))`)
for keys `a ∈ [c, tBound)` whose computations are completely defined in `hop`. -/
structure GoodPartialStructIWPHP (c tBound : Nat) (f : RelPV1Func 2) where
  -- Underlying linear-chain partial `(≼, h)` structure on `[c]`.
  hop : HOPPartialStruct c
  -- Finite Skolem table `a ↦ (r₁(a), r₂(a))` for `a ∈ [c, tBound)`.
  skolem : List (Nat × Nat × Nat)
  -- No duplicate keys `a` in `skolem`.
  keys_nodup : (skolem.map Prod.fst).Nodup
  -- Every entry `(a, x₁, x₂)` is a valid collision whose `f` queries are defined in `hop`.
  skolem_valid : ∀ entry ∈ skolem,
    let a := entry.1
    let x₁ := entry.2.1
    let x₂ := entry.2.2
    c ≤ a ∧ a < tBound ∧ x₁ < x₂ ∧ x₂ < a * a ∧
    (∀ q ∈ (evalRelPV1WithQueries f hop.toOracle (relVec2 a x₁)).2, HOPQueryDefined hop q) ∧
    (∀ q ∈ (evalRelPV1WithQueries f hop.toOracle (relVec2 a x₂)).2, HOPQueryDefined hop q) ∧
    evalRelPV1 hop.toOracle f (relVec2 a x₁) = evalRelPV1 hop.toOracle f (relVec2 a x₂)

/-- Size `|G| = |P|` of a `GoodPartialStructIWPHP`. -/
def GoodPartialStructIWPHP.size {c tBound : Nat} {f : RelPV1Func 2}
    (G : GoodPartialStructIWPHP c tBound f) : Nat :=
  G.hop.size

/-- Lookup `(r₁(a), r₂(a))` in `G.skolem`. -/
def GoodPartialStructIWPHP.lookup {c tBound : Nat} {f : RelPV1Func 2}
    (G : GoodPartialStructIWPHP c tBound f) (a : Nat) : Option (Nat × Nat) :=
  assocLookup a G.skolem

/-- Four-oracle completion of `G` (defaulting to `0` outside defined domains). -/
def GoodPartialStructIWPHP.toFourOracle {c tBound : Nat} {f : RelPV1Func 2}
    (G : GoodPartialStructIWPHP c tBound f) : FourOracle where
  leq := G.hop.toTwoOracle.leq
  pred := G.hop.toTwoOracle.pred
  sk1 a := (G.lookup a).map Prod.fst |>.getD 0
  sk2 a := (G.lookup a).map Prod.snd |>.getD 0

/-- Unary `Oracle` encoding of `G.toFourOracle`. -/
def GoodPartialStructIWPHP.toOracle {c tBound : Nat} {f : RelPV1Func 2}
    (G : GoodPartialStructIWPHP c tBound f) : Oracle :=
  encodeFourOracle G.toFourOracle

/-- Extension relation `G' extends G` for `GoodPartialStructIWPHP`. -/
def GoodPartialStructIWPHP.Extends {c tBound : Nat} {f : RelPV1Func 2}
    (G' G : GoodPartialStructIWPHP c tBound f) : Prop :=
  G'.hop.Extends G.hop ∧ ∀ a p, G.lookup a = some p → G'.lookup a = some p

/-- Reflexivity of `GoodPartialStructIWPHP.Extends`. -/
theorem goodIWPHP_extends_refl {c tBound : Nat} {f : RelPV1Func 2}
    (G : GoodPartialStructIWPHP c tBound f) : G.Extends G :=
  ⟨⟨fun _ h => h, fun _ _ _ h => h, fun _ _ h => h⟩, fun _ _ h => h⟩

/-- Transitivity of `GoodPartialStructIWPHP.Extends`. -/
theorem goodIWPHP_extends_trans {c tBound : Nat} {f : RelPV1Func 2}
    {G₃ G₂ G₁ : GoodPartialStructIWPHP c tBound f}
    (h32 : G₃.Extends G₂) (h21 : G₂.Extends G₁) : G₃.Extends G₁ :=
  ⟨⟨fun x hx => h32.1.1 x (h21.1.1 x hx),
    fun x y b h => h32.1.2.1 x y b (h21.1.2.1 x y b h),
    fun x y h => h32.1.2.2 x y (h21.1.2.2 x y h)⟩,
   fun a p h => h32.2 a p (h21.2 a p h)⟩

/-- A four-oracle query `q` is defined in `G : GoodPartialStructIWPHP c tBound f` if:
- `q % 4 ∈ {0, 1}`: `HOPQueryDefined G.hop q`;
- `q % 4 ∈ {2, 3}` (`r₁(a)` or `r₂(a)`): whenever `c ≤ q / 4 < tBound`, `G.lookup (q / 4)` is `some`. -/
def FourQueryDefined {c tBound : Nat} {f : RelPV1Func 2}
    (G : GoodPartialStructIWPHP c tBound f) (q : Nat) : Prop :=
  match q % 4 with
  | 0 => HOPQueryDefined G.hop q
  | 1 => HOPQueryDefined G.hop q
  | _ =>
      let a := q / 4
      (c ≤ a ∧ a < tBound) → ∃ p, G.lookup a = some p

/-- Outside `[c, tBound)`, `G.lookup a = none`. -/
private theorem goodIWPHP_lookup_outOfRange {c tBound : Nat} {f : RelPV1Func 2}
    (G : GoodPartialStructIWPHP c tBound f) {a : Nat} (ha : ¬ (c ≤ a ∧ a < tBound)) :
    G.lookup a = none := by
  cases h : G.lookup a with
  | none => rfl
  | some p =>
      have hmem := assocLookup_eq_some_mem h
      have hv := G.skolem_valid (a, p) hmem
      exact False.elim (ha ⟨hv.1, hv.2.1⟩)

/-- Any `GoodPartialStructIWPHP` extension preserves all defined four-oracle queries and answers. -/
theorem fourQuery_answer_extends {c tBound : Nat} {f : RelPV1Func 2}
    {G' G : GoodPartialStructIWPHP c tBound f} (hext : G'.Extends G) {q : Nat}
    (hdef : FourQueryDefined G q) :
    G'.toOracle q = G.toOracle q ∧ FourQueryDefined G' q := by
  have hlt4 : q % 4 < 4 := Nat.mod_lt q (by omega)
  simp only [GoodPartialStructIWPHP.toOracle, encodeFourOracle, GoodPartialStructIWPHP.toFourOracle]
  simp only [FourQueryDefined] at hdef ⊢
  match hm : q % 4 with
  | 0 | 1 =>
      simp only [hm] at hdef ⊢
      have hq := hopQuery_answer_extends hext.1 hdef
      simp only [HOPPartialStruct.toOracle, encodeTwoOracle, hm] at hq; exact hq
  | 2 | 3 =>
      simp only [hm] at hdef ⊢
      set a := q / 4
      by_cases ha : c ≤ a ∧ a < tBound
      · obtain ⟨p, hp⟩ := hdef ha
        have hp' := hext.2 a p hp
        exact ⟨by rw [hp, hp'], fun _ => ⟨p, hp'⟩⟩
      · rw [goodIWPHP_lookup_outOfRange G' ha, goodIWPHP_lookup_outOfRange G ha]
        exact ⟨rfl, fun h => False.elim (ha h)⟩
  | _ + 4 => omega

/-- **Substructure-Restriction Overflow Negative Control (`bkt14_thm8_unrestricted_overflow_negctrl`):**
At `c = 64, ℓ = 2` (`64 > 12 * 2² = 48`) starting from `|P| = 7 < 64 / 3 = 21`, returning the
unrestricted total structure `H_i` has size `64 ≥ 64 / 3`, breaking the `Claim 1` size invariant,
whereas restricting `H_i` to `P ∪ touched(f_a(x₁)) ∪ touched(f_a(x₂))` has size at most
`7 + 4 * 2 = 15 < 64 / 3`. -/
theorem bkt14_thm8_unrestricted_overflow_negctrl :
    let c := 64
    let ell := 2
    let pSize := 7
    c > 12 * ell * ell ∧ pSize < c / 3 ∧
    ¬ (c < c / 3) ∧ pSize + 4 * ell < c / 3 := by
  omega

/-- Finite double-counting averaging lemma: if `T` is a nonempty list of candidate points and
each `x ∈ Y` touches at most `B` points of `T`, then some `p ∈ T` is touched by at most
`Y.length * B / T.length` elements of `Y` (exact `Nat` form `bad * T.length ≤ Y.length * B`). -/
theorem bkt14_list_averaging_min_touched (T Y : List Nat) (touches : Nat → Nat → Bool)
    (B : Nat) (hT : T ≠ [])
    (hbound : ∀ x ∈ Y, (T.filter (fun p => touches x p)).length ≤ B) :
    ∃ p ∈ T, (Y.filter (fun x => touches x p)).length * T.length ≤ Y.length * B := by
  -- Double counting: `∑_{p ∈ T} |{x ∈ Y : touches x p}| = ∑_{x ∈ Y} |{p ∈ T : touches x p}|`.
  have hdc : ∀ (A B' : List Nat),
      (A.map fun p => (B'.filter fun x => touches x p).length).sum =
        (B'.map fun x => (A.filter fun p => touches x p).length).sum := by
    intro A
    induction A with
    | nil =>
        intro B'; simp only [List.map_nil, List.sum_nil]
        induction B' with
        | nil => rfl
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.filter_nil, List.length_nil,
            Nat.zero_add]; exact ih
    | cons a as ih =>
        intro B'
        simp only [List.map_cons, List.sum_cons, ih B']
        have hstep : ∀ L : List Nat,
            (L.map fun x => ((a :: as).filter fun p => touches x p).length).sum =
              (L.filter fun x => touches x a).length +
                (L.map fun x => (as.filter fun p => touches x p).length).sum := by
          intro L; induction L with
          | nil => simp
          | cons y ys ihy =>
              simp only [List.map_cons, List.sum_cons, ihy]
              simp only [List.filter_cons]
              cases touches y a <;>
                simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
        rw [hstep B']
  have hsum_le : (T.map fun p => (Y.filter fun x => touches x p).length).sum ≤ Y.length * B := by
    rw [hdc T Y]
    clear hdc hT
    induction Y with
    | nil => simp
    | cons y ys ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have hy := hbound y List.mem_cons_self
        have hrest := ih (fun x hx => hbound x (List.mem_cons_of_mem _ hx))
        have hmul : (ys.length + 1) * B = ys.length * B + B := by rw [Nat.add_mul, Nat.one_mul]
        omega
  -- Minimum element of a nonempty `List Nat` satisfies `m * L.length ≤ L.sum`.
  have hmin : ∀ (L : List Nat) (f : Nat → Nat), L ≠ [] →
      ∃ p ∈ L, f p * L.length ≤ (L.map f).sum := by
    intro L f
    induction L with
    | nil => intro h; exact absurd rfl h
    | cons a as ih =>
        intro _
        cases as with
        | nil => exact ⟨a, List.mem_cons_self, by simp⟩
        | cons b bs =>
            obtain ⟨q, hq, hqle⟩ := ih (List.cons_ne_nil b bs)
            simp only [List.map_cons, List.sum_cons, List.length_cons] at hqle ⊢
            by_cases hab : f a ≤ f q
            · refine ⟨a, List.mem_cons_self, ?_⟩
              have h1 : f a * (bs.length + 1) ≤ f q * (bs.length + 1) :=
                Nat.mul_le_mul_right _ hab
              have h2 : f a * (bs.length + 1 + 1) = f a * (bs.length + 1) + f a := by ring
              omega
            · refine ⟨q, List.mem_cons_of_mem _ hq, ?_⟩
              have h2 : f q * (bs.length + 1 + 1) = f q * (bs.length + 1) + f q := by ring
              omega
  obtain ⟨p, hp, hple⟩ := hmin T (fun p => (Y.filter fun x => touches x p).length) hT
  exact ⟨p, hp, Nat.le_trans hple hsum_le⟩

/-- Finite pigeonhole principle on duplicate-free lists: if `X.Nodup`, `X.length > a`, and
`∀ x ∈ X, val x < a`, then there exist `x₁ ∈ X, x₂ ∈ X` with `x₁ < x₂` and `val x₁ = val x₂`. -/
theorem list_pigeonhole_collision (X : List Nat) (val : Nat → Nat) (a : Nat)
    (hnd : X.Nodup) (hgt : a < X.length) (hrng : ∀ x ∈ X, val x < a) :
    ∃ x₁ ∈ X, ∃ x₂ ∈ X, x₁ < x₂ ∧ val x₁ = val x₂ := by
  have hnot_inj : ¬ (∀ x₁ ∈ X, ∀ x₂ ∈ X, val x₁ = val x₂ → x₁ = x₂) := by
    intro hinj
    have hmap_nd : (X.map val).Nodup := by
      clear hgt hrng
      induction X with
      | nil => simp
      | cons u us ih =>
          obtain ⟨hu_nin, hus_nd⟩ := List.nodup_cons.mp hnd
          refine List.nodup_cons.mpr ⟨?_, ih hus_nd fun x₁ hx₁ x₂ hx₂ =>
            hinj x₁ (List.mem_cons_of_mem _ hx₁) x₂ (List.mem_cons_of_mem _ hx₂)⟩
          intro hmem
          rcases List.mem_map.mp hmem with ⟨v, hv, hv_eq⟩
          have heq : v = u := hinj v (List.mem_cons_of_mem _ hv) u List.mem_cons_self hv_eq
          exact hu_nin (heq ▸ hv)
    have hsub : (X.map val).Subperm (List.range a) :=
      List.Nodup.subperm hmap_nd fun y hy => by
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        exact List.mem_range.mpr (hrng x hx)
    have hle := hsub.length_le
    simp only [List.length_map, List.length_range] at hle
    omega
  by_contra hno
  apply hnot_inj
  intro x₁ hx₁ x₂ hx₂ heq
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt'
  · exact hno ⟨x₁, hx₁, x₂, hx₂, hlt, heq⟩
  · exact hno ⟨x₂, hx₂, x₁, hx₁, hgt', heq.symm⟩

/-- Helper: build a restricted `GoodPartialStructIWPHP` from a collision `(x₁, x₂)` in a total
suffix extension `H` of `G.hop`, achieving the exact substructure-restriction size bound
`G'.size ≤ G.size + 4 * ℓ`. -/
private theorem goodIWPHP_restrict_from_collision {c tBound ℓ a : Nat} {f : RelPV1Func 2}
    (G : GoodPartialStructIWPHP c tBound f) (H : HOPPartialStruct c)
    (hsuf : hopIsSuffix G.hop H) (ha_lo : c ≤ a) (ha_hi : a < tBound)
    (ha_nin : G.lookup a = none)
    {x₁ x₂ : Nat} (hx12 : x₁ < x₂) (hx2 : x₂ < a * a)
    (hq1_len : (evalRelPV1WithQueries f H.toOracle (relVec2 a x₁)).2.length ≤ ℓ)
    (hq2_len : (evalRelPV1WithQueries f H.toOracle (relVec2 a x₂)).2.length ≤ ℓ)
    (hq1_def : ∀ q ∈ (evalRelPV1WithQueries f H.toOracle (relVec2 a x₁)).2, HOPQueryDefined H q)
    (hq2_def : ∀ q ∈ (evalRelPV1WithQueries f H.toOracle (relVec2 a x₂)).2, HOPQueryDefined H q)
    (heq_val : evalRelPV1 H.toOracle f (relVec2 a x₁) = evalRelPV1 H.toOracle f (relVec2 a x₂)) :
    ∃ G' : GoodPartialStructIWPHP c tBound f,
      G'.Extends G ∧ G'.lookup a = some (x₁, x₂) ∧ G'.size ≤ G.size + 4 * ℓ := by
  let qs₁ := (evalRelPV1WithQueries f H.toOracle (relVec2 a x₁)).2
  let qs₂ := (evalRelPV1WithQueries f H.toOracle (relVec2 a x₂)).2
  let t₁ := touchedPoints H qs₁
  let t₂ := touchedPoints H qs₂
  let keep : Nat → Bool := fun p => decide (p ∈ G.hop.chain ∨ p ∈ t₁ ∨ p ∈ t₂)
  let H' := H.restrict keep
  have hsuf' : hopIsSuffix G.hop H' :=
    hopPartialStruct_isSuffixOf_restrict hsuf keep (fun p hp => by simp [keep, hp])
  have hextH : H'.Extends G.hop := hopPartialStruct_extends_of_isSuffixOf hsuf'
  -- Both `f(a, x₁)` and `f(a, x₂)` have identical traces and defined queries in `H'`.
  have hk1 : ∀ q ∈ qs₁, ∀ p ∈ decodeQueryPoints H q, keep p = true := fun q hq p hp => by
    simp only [keep, decide_eq_true_eq]; exact Or.inr (Or.inl (List.mem_flatMap.mpr ⟨q, hq, hp⟩))
  have hk2 : ∀ q ∈ qs₂, ∀ p ∈ decodeQueryPoints H q, keep p = true := fun q hq p hp => by
    simp only [keep, decide_eq_true_eq]; exact Or.inr (Or.inr (List.mem_flatMap.mpr ⟨q, hq, hp⟩))
  have htrace1 : evalRelPV1WithQueries f H'.toOracle (relVec2 a x₁) =
      evalRelPV1WithQueries f H.toOracle (relVec2 a x₁) :=
    relPV1_oracle_locality_symm _ _ _ _ fun q hq => (hopQuery_answer_restrict H keep (hq1_def q hq) (hk1 q hq)).1
  have htrace2 : evalRelPV1WithQueries f H'.toOracle (relVec2 a x₂) =
      evalRelPV1WithQueries f H.toOracle (relVec2 a x₂) :=
    relPV1_oracle_locality_symm _ _ _ _ fun q hq => (hopQuery_answer_restrict H keep (hq2_def q hq) (hk2 q hq)).1
  let G' : GoodPartialStructIWPHP c tBound f :=
    { hop := H'
      skolem := (a, x₁, x₂) :: G.skolem
      keys_nodup := List.nodup_cons.mpr ⟨(assocLookup_eq_none_iff G.skolem a).mp ha_nin, G.keys_nodup⟩
      skolem_valid := fun entry hmem => by
        rcases List.mem_cons.mp hmem with rfl | hGmem
        · exact ⟨ha_lo, ha_hi, hx12, hx2,
            by rw [htrace1]; intro q hq; exact (hopQuery_answer_restrict H keep (hq1_def q hq) (hk1 q hq)).2,
            by rw [htrace2]; intro q hq; exact (hopQuery_answer_restrict H keep (hq2_def q hq) (hk2 q hq)).2,
            by rw [← evalRelPV1WithQueries_fst, ← evalRelPV1WithQueries_fst, htrace1, htrace2,
                 evalRelPV1WithQueries_fst, evalRelPV1WithQueries_fst]; exact heq_val⟩
        · obtain ⟨h1, h2, h3, h4, hd1, hd2, heq⟩ := G.skolem_valid entry hGmem
          have ht1 : evalRelPV1WithQueries f H'.toOracle (relVec2 entry.1 entry.2.1) =
              evalRelPV1WithQueries f G.hop.toOracle (relVec2 entry.1 entry.2.1) :=
            relPV1_oracle_locality_symm _ _ _ _ fun q hq => (hopQuery_answer_extends hextH (hd1 q hq)).1
          have ht2 : evalRelPV1WithQueries f H'.toOracle (relVec2 entry.1 entry.2.2) =
              evalRelPV1WithQueries f G.hop.toOracle (relVec2 entry.1 entry.2.2) :=
            relPV1_oracle_locality_symm _ _ _ _ fun q hq => (hopQuery_answer_extends hextH (hd2 q hq)).1
          exact ⟨h1, h2, h3, h4,
            by rw [ht1]; intro q hq; exact (hopQuery_answer_extends hextH (hd1 q hq)).2,
            by rw [ht2]; intro q hq; exact (hopQuery_answer_extends hextH (hd2 q hq)).2,
            by rw [← evalRelPV1WithQueries_fst, ← evalRelPV1WithQueries_fst, ht1, ht2,
                 evalRelPV1WithQueries_fst, evalRelPV1WithQueries_fst]; exact heq⟩ }
  refine ⟨G', ⟨hextH, fun b p hb => ?_⟩, by simp [GoodPartialStructIWPHP.lookup, G', assocLookup], ?_⟩
  · have hne : a ≠ b := fun h => by subst h; rw [ha_nin] at hb; cases hb
    simp only [GoodPartialStructIWPHP.lookup, G', assocLookup, hne, ↓reduceIte]; exact hb
  · have hsub : H'.chain.Subperm (G.hop.chain ++ t₁ ++ t₂) :=
      List.Nodup.subperm H'.nodup fun p hp => by
        have hk : keep p = true := (List.mem_filter.mp hp).2
        simp only [keep, decide_eq_true_eq] at hk
        rcases hk with h1 | h2 | h3
        · exact List.mem_append_left _ (List.mem_append_left _ h1)
        · exact List.mem_append_left _ (List.mem_append_right _ h2)
        · exact List.mem_append_right _ h3
    have hlen := hsub.length_le; simp only [List.length_append] at hlen
    have ht1_le : t₁.length ≤ 2 * ℓ :=
      Nat.le_trans (touchedPoints_length_le H qs₁) (Nat.mul_le_mul_left 2 hq1_len)
    have ht2_le : t₂.length ≤ 2 * ℓ :=
      Nat.le_trans (touchedPoints_length_le H qs₂) (Nat.mul_le_mul_left 2 hq2_len)
    change H'.chain.length ≤ G.hop.chain.length + 4 * ℓ; omega

/-- **Theorem 8 `Claim 1` (Skolem Collision Extension with Substructure Restriction, BKT '14 pp. 14–15):**
Given `G : GoodPartialStructIWPHP c tBound f` with `|G| < c / 3`, `ℓ ≥ 1`, `c > 12 ℓ²`, and
`c ≤ a < tBound` such that `f` makes at most `ℓ` queries and outputs `< a` on every `x < a²` under
every `H.toOracle`, there exists `G'` extending `G` in which `(r₁(a), r₂(a))` is defined AND
`|G'| ≤ |G| + 4ℓ`. -/
theorem bkt14_thm8_claim1_skolem_extend {c tBound ℓ a : Nat} {f : RelPV1Func 2}
    (G : GoodPartialStructIWPHP c tBound f)
    (hℓ : 1 ≤ ℓ) (hc : 12 * ℓ * ℓ < c) (hG : G.size < c / 3)
    (ha_lo : c ≤ a) (ha_hi : a < tBound)
    (hf_q : ∀ (H : HOPPartialStruct c) (x : Nat), x < a * a →
      (evalRelPV1WithQueries f H.toOracle (relVec2 a x)).2.length ≤ ℓ)
    (hf_rng : ∀ (H : HOPPartialStruct c) (x : Nat), x < a * a →
      evalRelPV1 H.toOracle f (relVec2 a x) < a) :
    ∃ G' : GoodPartialStructIWPHP c tBound f,
      G'.Extends G ∧ (∃ p, G'.lookup a = some p) ∧ G'.size ≤ G.size + 4 * ℓ := by
  cases hlook : G.lookup a with
  | some p => exact ⟨G, goodIWPHP_extends_refl G, ⟨p, hlook⟩, by omega⟩
  | none =>
      -- Stage invariant `Stage i`: either we already succeeded, or we have `(H, prev, Z)` at stage `i`.
      let StageProp (i : Nat) : Prop :=
        (∃ G' : GoodPartialStructIWPHP c tBound f,
          G'.Extends G ∧ (∃ p, G'.lookup a = some p) ∧ G'.size ≤ G.size + 4 * ℓ) ∨
        ∃ (H : HOPPartialStruct c) (prev : List Nat) (Z : List Nat),
          hopIsSuffix G.hop H ∧ (∀ p < c, p ∈ H.chain) ∧ H.size = c ∧
          prev.Nodup ∧ prev.length = i ∧ (∀ p ∈ prev, p < c ∧ p ∉ G.hop.chain) ∧
          (∃ h0 : 0 < H.chain.length, H.chain[0] ∉ G.hop.chain ∧ H.chain[0] ∉ prev) ∧
          Z.Nodup ∧ (∀ x ∈ Z, x < a * a) ∧
          2 * ℓ * (a * a) ≤ 2 * ℓ * Z.length + i * (a * a) ∧
          ∀ x ∈ Z, ∀ q ∈ prev,
            let qs := (evalRelPV1WithQueries f H.toOracle (relVec2 a x)).2
            predQueryKey q ∈ qs.take (firstIdxOrLen (predQueryKey (H.chain.headD 0)) qs)
      have hstage : ∀ i ≤ ℓ, StageProp i := by
        intro i hi
        induction i with
        | zero =>
            right
            let H₀ := G.hop.extendTotal
            have hspec := hopPartialStruct_extendTotal_spec G.hop
            have hc_pos : 0 < c := by
              have : 12 * 1 * 1 ≤ 12 * ℓ * ℓ := Nat.mul_le_mul (Nat.mul_le_mul_left 12 hℓ) hℓ; omega
            obtain ⟨h0, hhead_nin⟩ := hopPartialStruct_extendTotal_head_nin G.hop hG hc_pos
            refine ⟨H₀, [], List.range (a * a), hopPartialStruct_isSuffixOf_extendTotal G.hop,
              hspec.2.1, hspec.2.2, List.nodup_nil, rfl, fun _ hm => False.elim (List.not_mem_nil hm),
              ⟨h0, hhead_nin, fun hm => False.elim (List.not_mem_nil hm)⟩, List.nodup_range,
              fun _ hx => List.mem_range.mp hx, by simp, fun _ _ _ hm => False.elim (List.not_mem_nil hm)⟩
        | succ i' ih =>
            rcases ih (Nat.le_of_succ_le hi) with hdone |
              ⟨H, prev, Z, hsuf, htot, hsz, hprev_nd, hprev_len, hprev_ok,
                ⟨h0, hp0_ninG, hp0_ninPrev⟩, hZ_nd, hZ_rng, hZ_len, hZ_q⟩
            · exact Or.inl hdone
            · let p0 := H.chain[0]
              have hhead_p0 : H.chain.headD 0 = p0 := by
                cases hch : H.chain with
                | nil => simp [hch] at h0
                | cons hd tl => simp [p0, hch]
              let queriesP0 : Nat → Bool := fun x =>
                decide (predQueryKey p0 ∈ (evalRelPV1WithQueries f H.toOracle (relVec2 a x)).2)
              let X := Z.filter (fun x => !queriesP0 x)
              let Y := Z.filter (fun x => queriesP0 x)
              by_cases hXgt : a < X.length
              · -- Collision in `X`: none of `X` queries `h(p0)`, so all queries are defined in `H`!
                obtain ⟨x₁, hx₁X, x₂, hx₂X, hx12, heq⟩ :=
                  list_pigeonhole_collision X (fun x => evalRelPV1 H.toOracle f (relVec2 a x)) a
                    (hZ_nd.filter _) hXgt
                    (fun x hx => hf_rng H x (hZ_rng x (List.mem_filter.mp hx).1))
                have hx1_nin : predQueryKey p0 ∉
                    (evalRelPV1WithQueries f H.toOracle (relVec2 a x₁)).2 := by
                  have h := (List.mem_filter.mp hx₁X).2
                  simp only [queriesP0, Bool.not_eq_true', decide_eq_false_iff_not] at h; exact h
                have hx2_nin : predQueryKey p0 ∉
                    (evalRelPV1WithQueries f H.toOracle (relVec2 a x₂)).2 := by
                  have h := (List.mem_filter.mp hx₂X).2
                  simp only [queriesP0, Bool.not_eq_true', decide_eq_false_iff_not] at h; exact h
                obtain ⟨G', hext, hlk, hG'sz⟩ := goodIWPHP_restrict_from_collision G H hsuf
                  ha_lo ha_hi hlook hx12 (hZ_rng x₂ (List.mem_filter.mp hx₂X).1)
                  (hf_q H x₁ (hZ_rng x₁ (List.mem_filter.mp hx₁X).1))
                  (hf_q H x₂ (hZ_rng x₂ (List.mem_filter.mp hx₂X).1))
                  (fun q hq => (hopQueryDefined_of_total_iff H htot h0 q).mpr
                    (fun hEq => hx1_nin (hEq ▸ hq)))
                  (fun q hq => (hopQueryDefined_of_total_iff H htot h0 q).mpr
                    (fun hEq => hx2_nin (hEq ▸ hq)))
                  heq
                exact Or.inl ⟨G', hext, ⟨(x₁, x₂), hlk⟩, hG'sz⟩
              · -- `|X| ≤ a`: average over tentative points `T` and move least-touched `p₁` to bottom!
                right
                have hXY_sum : X.length + Y.length = Z.length := by
                  simpa only [X, Y, Nat.add_comm] using bkt14_filter_compl_sum Z queriesP0
                let T := (List.range c).filter (fun p =>
                  !decide (p ∈ G.hop.chain ∨ p ∈ prev ∨ p = p0))
                have hT_len : c ≤ T.length + G.size + i' + 1 := by
                  have hsub : (List.range c).Subperm (T ++ G.hop.chain ++ prev ++ [p0]) :=
                    List.Nodup.subperm List.nodup_range fun p hp => by
                      by_cases hmem : p ∈ G.hop.chain ∨ p ∈ prev ∨ p = p0
                      · rcases hmem with h1 | h2 | h3
                        · exact List.mem_append_left _ (List.mem_append_left _
                            (List.mem_append_right _ h1))
                        · exact List.mem_append_left _ (List.mem_append_right _ h2)
                        · subst h3; exact List.mem_append_right _ List.mem_cons_self
                      · exact List.mem_append_left _ (List.mem_append_left _
                          (List.mem_append_left _
                            (List.mem_filter.mpr ⟨hp, by simp [hmem]⟩)))
                  have hle := hsub.length_le
                  simp only [List.length_range, List.length_append, List.length_singleton,
                    hprev_len] at hle
                  change c ≤ T.length + G.hop.chain.length + i' + 1
                  omega
                have h2T : c ≤ 2 * T.length := by
                  have h3G : 3 * G.size + 3 ≤ c := by omega
                  have h6ell : 6 * ℓ < c := by nlinarith
                  omega
                have hT_ne : T ≠ [] := by
                  intro hemp; rw [hemp, List.length_nil] at h2T; nlinarith
                -- Prefix before `h(p0)` touched points for each `x ∈ Y`.
                let prefPts : Nat → List Nat := fun x =>
                  let qs := (evalRelPV1WithQueries f H.toOracle (relVec2 a x)).2
                  touchedPoints H (qs.take (firstIdxOrLen (predQueryKey p0) qs))
                let touches : Nat → Nat → Bool := fun x p => decide (p ∈ prefPts x)
                have ht_bound : ∀ x ∈ Y, (T.filter (fun p => touches x p)).length ≤ 2 * ℓ := by
                  intro x hx
                  have hxZ : x ∈ Z := (List.mem_filter.mp hx).1
                  have hT_nd : T.Nodup := List.nodup_range.filter _
                  have hsub : (T.filter (fun p => touches x p)).Subperm (prefPts x) :=
                    List.Nodup.subperm (hT_nd.filter _) fun p hp =>
                      of_decide_eq_true (List.mem_filter.mp hp).2
                  have h1 := hsub.length_le
                  set qs := (evalRelPV1WithQueries f H.toOracle (relVec2 a x)).2
                  have h2 := touchedPoints_length_le H (qs.take (firstIdxOrLen (predQueryKey p0) qs))
                  have htk : (qs.take (firstIdxOrLen (predQueryKey p0) qs)).length ≤ qs.length := by
                    simp [List.length_take]
                  have h3 := Nat.le_trans htk (hf_q H x (hZ_rng x hxZ))
                  change (T.filter (fun p => touches x p)).length ≤ 2 * ℓ
                  have h1' : (T.filter (fun p => touches x p)).length ≤
                      (touchedPoints H (qs.take (firstIdxOrLen (predQueryKey p0) qs))).length := h1
                  omega
                obtain ⟨p₁, hp₁T, hbad_le⟩ :=
                  bkt14_list_averaging_min_touched T Y touches (2 * ℓ) hT_ne ht_bound
                have hp₁_lt : p₁ < c := List.mem_range.mp (List.mem_filter.mp hp₁T).1
                have hp₁_disj : ¬ (p₁ ∈ G.hop.chain ∨ p₁ ∈ prev ∨ p₁ = p0) := by
                  have h := (List.mem_filter.mp hp₁T).2
                  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h; exact h
                have hp₁_ninG : p₁ ∉ G.hop.chain := fun h => hp₁_disj (Or.inl h)
                have hp₁_ninPrev : p₁ ∉ prev := fun h => hp₁_disj (Or.inr (Or.inl h))
                have hp₁_nep0 : p₁ ≠ p0 := fun h => hp₁_disj (Or.inr (Or.inr h))
                have hp₁_memH : p₁ ∈ H.chain := htot p₁ hp₁_lt
                let H' := H.moveToBottom p₁ hp₁_memH
                let Z' := Y.filter (fun x => !touches x p₁)
                have hbad_sum : (Y.filter (fun x => touches x p₁)).length + Z'.length = Y.length :=
                  bkt14_filter_compl_sum Y (fun x => touches x p₁)
                have hY_le_a2 : Y.length ≤ a * a := by
                  have hsub : Y.Subperm (List.range (a * a)) :=
                    List.Nodup.subperm (hZ_nd.filter _) fun x hx =>
                      List.mem_range.mpr (hZ_rng x (List.mem_filter.mp hx).1)
                  simpa only [List.length_range] using hsub.length_le
                have hloss : 2 * ℓ * (a + (Y.filter (fun x => touches x p₁)).length) ≤ a * a := by
                  set bad := (Y.filter (fun x => touches x p₁)).length
                  have hbc : bad * c ≤ 4 * ℓ * (a * a) := by
                    have h1 := Nat.mul_le_mul_left bad h2T
                    have h4 := Nat.mul_le_mul_left 2
                      (Nat.le_trans hbad_le (Nat.mul_le_mul_right (2 * ℓ) hY_le_a2))
                    linarith only [h1, h4]
                  have h2l_bad : 2 * ℓ * bad * c ≤ 8 * ℓ * ℓ * (a * a) := by
                    have h1 := Nat.mul_le_mul_left (2 * ℓ) hbc; linarith only [h1]
                  have h2l_a : 2 * ℓ * a * c ≤ 2 * ℓ * ℓ * (a * a) := by
                    have hle1 := Nat.mul_le_mul_left (2 * ℓ * a) ha_lo
                    have hle2 := Nat.mul_le_mul_left (2 * ℓ) (Nat.le_mul_of_pos_left (a * a) (by omega : 0 < ℓ))
                    linarith only [hle1, hle2]
                  have h10_lt : 10 * ℓ * ℓ * (a * a) ≤ c * (a * a) := by
                    have h10 : 10 * ℓ * ℓ ≤ 12 * ℓ * ℓ := by
                      have := Nat.mul_le_mul_right (ℓ * ℓ) (by omega : 10 ≤ 12); linarith only [this]
                    exact Nat.mul_le_mul_right (a * a) (by omega)
                  have hc_pos : 0 < c := by
                    have : 12 * 1 * 1 ≤ 12 * ℓ * ℓ :=
                      Nat.mul_le_mul (Nat.mul_le_mul_left 12 hℓ) hℓ
                    omega
                  exact Nat.le_of_mul_le_mul_right (by linarith only [h2l_bad, h2l_a, h10_lt]) hc_pos
                have hZ'_len : 2 * ℓ * (a * a) ≤ 2 * ℓ * Z'.length + (i' + 1) * (a * a) := by
                  have hZ'ge : Z.length ≤ Z'.length + (a + (Y.filter (fun x => touches x p₁)).length) := by omega
                  have hmul := Nat.mul_le_mul_left (2 * ℓ) hZ'ge
                  linarith only [hZ_len, hmul, hloss]
                have h0' : 0 < H'.chain.length := by
                  simp [H', HOPPartialStruct.moveToBottom]
                have hhead' : H'.chain[0] = p₁ := rfl
                have hheadD' : H'.chain.headD 0 = p₁ := rfl
                refine ⟨H', p0 :: prev, Z',
                  hopPartialStruct_isSuffixOf_moveToBottom hsuf p₁ hp₁_memH hp₁_ninG,
                  fun p hp => (hopPartialStruct_moveToBottom_mem H p₁ hp₁_memH p).mpr (htot p hp),
                  by rw [hopPartialStruct_moveToBottom_size, hsz],
                  List.nodup_cons.mpr ⟨hp0_ninPrev, hprev_nd⟩,
                  by simp [hprev_len],
                  fun p hp => by
                    rcases List.mem_cons.mp hp with rfl | hpm
                    · exact ⟨H.inRange _ (List.getElem_mem h0), hp0_ninG⟩
                    · exact hprev_ok p hpm,
                  ⟨h0', by rw [hhead']; exact hp₁_ninG, by
                    rw [hhead']; intro hm
                    rcases List.mem_cons.mp hm with hEq | hpm
                    · exact hp₁_nep0 hEq
                    · exact hp₁_ninPrev hpm⟩,
                  (hZ_nd.filter _).filter _,
                  fun x hx => hZ_rng x (List.mem_filter.mp (List.mem_filter.mp hx).1).1,
                  hZ'_len,
                  fun x hx q hq => ?_⟩
                -- Prefix locality: `x ∈ Z'` never touched `p₁` before querying `h(p0)` under `H`!
                dsimp only
                rw [hheadD']
                have hxY : x ∈ Y := (List.mem_filter.mp hx).1
                have hxZ : x ∈ Z := (List.mem_filter.mp hxY).1
                have hx_nt : p₁ ∉ prefPts x := by
                  have h := (List.mem_filter.mp hx).2
                  simp only [touches, Bool.not_eq_true', decide_eq_false_iff_not] at h; exact h
                have hx_p0 : predQueryKey p0 ∈
                    (evalRelPV1WithQueries f H.toOracle (relVec2 a x)).2 :=
                  of_decide_eq_true (List.mem_filter.mp hxY).2
                have hpref := hop_moveToBottom_prefix_preserved H htot h0 p₁ hp₁_memH hp₁_nep0
                  f (relVec2 a x) hx_nt
                rcases List.mem_cons.mp hq with rfl | hq_prev
                · exact hpref.2 hx_p0
                · have hprev_in_m := hZ_q x hxZ q hq_prev
                  dsimp only at hprev_in_m
                  rw [hhead_p0] at hprev_in_m
                  exact hpref.1 _ hprev_in_m
      -- Evaluate `hstage ℓ`: either already done, or `Z_ℓ` has size `> a` and never queries `h(p_ℓ)`!
      rcases hstage ℓ (Nat.le_refl ℓ) with hdone |
        ⟨H, prev, Z, hsuf, htot, hsz, hprev_nd, hprev_len, _, ⟨h0, _, _⟩, hZ_nd, hZ_rng, hZ_len, hZ_q⟩
      · exact hdone
      · let pL := H.chain[0]
        have hhead_pL : H.chain.headD 0 = pL := by
          cases hch : H.chain with
          | nil => simp [hch] at h0
          | cons hd tl => simp [pL, hch]
        -- Since `2 * ℓ * a² ≤ 2 * ℓ * Z.length + ℓ * a²`, `2 * Z.length ≥ a² > 2 * a` (`a ≥ 13`).
        have hZ_gt : a < Z.length := by
          have ha_ge : 13 ≤ a := by
            have : 12 * 1 * 1 ≤ 12 * ℓ * ℓ := Nat.mul_le_mul (Nat.mul_le_mul_left 12 hℓ) hℓ
            omega
          have h2Z : a * a ≤ 2 * Z.length := by
            have h1 : ℓ * (a * a) ≤ ℓ * (2 * Z.length) := by linarith only [hZ_len]
            exact Nat.le_of_mul_le_mul_left h1 (by omega)
          have h2a_lt : 2 * a < a * a := by nlinarith only [ha_ge]
          omega
        obtain ⟨x₁, hx₁Z, x₂, hx₂Z, hx12, heq⟩ :=
          list_pigeonhole_collision Z (fun x => evalRelPV1 H.toOracle f (relVec2 a x)) a
            hZ_nd hZ_gt (fun x hx => hf_rng H x (hZ_rng x hx))
        -- For any `x ∈ Z`, `prev.map predQueryKey` (`Nodup`, length `ℓ`) ⊆ `qs.take m`, forcing `m ≥ ℓ ≥ qs.length`!
        have hno_pL : ∀ x ∈ Z,
            predQueryKey pL ∉ (evalRelPV1WithQueries f H.toOracle (relVec2 a x)).2 := by
          intro x hx hmem
          set qs := (evalRelPV1WithQueries f H.toOracle (relVec2 a x)).2
          set m := firstIdxOrLen (predQueryKey pL) qs
          obtain ⟨hm_lt, _, _⟩ := firstIdxOrLen_lt_of_mem hmem
          have hmap_nd : (prev.map predQueryKey).Nodup :=
            hprev_nd.map (fun _ _ h => predQueryKey_inj h)
          have hsub : (prev.map predQueryKey).Subperm (qs.take m) :=
            List.Nodup.subperm hmap_nd fun u hu => by
              rcases List.mem_map.mp hu with ⟨q, hq, rfl⟩
              have h := hZ_q x hx q hq
              dsimp only at h
              rwa [hhead_pL] at h
          have hlen1 := hsub.length_le
          simp only [List.length_map, hprev_len, List.length_take] at hlen1
          have hlen2 : qs.length ≤ ℓ := hf_q H x (hZ_rng x hx)
          omega
        obtain ⟨G', hext, hlk, hG'sz⟩ := goodIWPHP_restrict_from_collision G H hsuf
          ha_lo ha_hi hlook hx12 (hZ_rng x₂ hx₂Z)
          (hf_q H x₁ (hZ_rng x₁ hx₁Z))
          (hf_q H x₂ (hZ_rng x₂ hx₂Z))
          (fun q hq => (hopQueryDefined_of_total_iff H htot h0 q).mpr
            (fun hEq => hno_pL x₁ hx₁Z (hEq ▸ hq)))
          (fun q hq => (hopQueryDefined_of_total_iff H htot h0 q).mpr
            (fun hEq => hno_pL x₂ hx₂Z (hEq ▸ hq)))
          heq
        exact ⟨G', hext, ⟨(x₁, x₂), hlk⟩, hG'sz⟩

/-- Helper: prepend a list `pre` of fresh points (`< c`, `Nodup`, disjoint from `G.hop.chain`)
strictly below `G.hop.chain`, lifting a `GoodPartialStructIWPHP` while preserving all Skolem rows. -/
private def goodIWPHP_prependFresh {c tBound : Nat} {f : RelPV1Func 2}
    (G : GoodPartialStructIWPHP c tBound f) (pre : List Nat)
    (hnd : pre.Nodup) (hrng : ∀ p ∈ pre, p < c) (hdisj : ∀ p ∈ pre, p ∉ G.hop.chain) :
    GoodPartialStructIWPHP c tBound f :=
  let H' := G.hop.prependFresh pre hnd hrng hdisj
  have hextH : H'.Extends G.hop := hopPartialStruct_prependFresh_extends G.hop pre hnd hrng hdisj
  { hop := H'
    skolem := G.skolem
    keys_nodup := G.keys_nodup
    skolem_valid := fun entry hmem => by
      obtain ⟨h1, h2, h3, h4, hd1, hd2, heq⟩ := G.skolem_valid entry hmem
      have ht1 : evalRelPV1WithQueries f H'.toOracle (relVec2 entry.1 entry.2.1) =
          evalRelPV1WithQueries f G.hop.toOracle (relVec2 entry.1 entry.2.1) := by
        apply relPV1_oracle_locality_symm; intro q hq; exact (hopQuery_answer_extends hextH (hd1 q hq)).1
      have ht2 : evalRelPV1WithQueries f H'.toOracle (relVec2 entry.1 entry.2.2) =
          evalRelPV1WithQueries f G.hop.toOracle (relVec2 entry.1 entry.2.2) := by
        apply relPV1_oracle_locality_symm; intro q hq; exact (hopQuery_answer_extends hextH (hd2 q hq)).1
      refine ⟨h1, h2, h3, h4, ?_, ?_, ?_⟩
      · rw [ht1]; intro q hq; exact (hopQuery_answer_extends hextH (hd1 q hq)).2
      · rw [ht2]; intro q hq; exact (hopQuery_answer_extends hextH (hd2 q hq)).2
      · rw [← evalRelPV1WithQueries_fst, ← evalRelPV1WithQueries_fst, ht1, ht2,
          evalRelPV1WithQueries_fst, evalRelPV1WithQueries_fst]
        exact heq }

/-- **Theorem 8 `Claim 1` (All Four Oracle Channels, BKT '14 p. 13):**
Given `G : GoodPartialStructIWPHP c tBound f` (`|G| < c / 3`, `ℓ ≥ 1`, `c > 12 ℓ²`) and ANY
oracle query `q : Nat`, there exists `G'` extending `G` such that `FourQueryDefined G' q` and
`|G'| ≤ |G| + 4ℓ`. -/
theorem bkt14_thm8_claim1_any_query {c tBound ℓ : Nat} {f : RelPV1Func 2}
    (G : GoodPartialStructIWPHP c tBound f)
    (hℓ : 1 ≤ ℓ) (hc : 12 * ℓ * ℓ < c) (hG : G.size < c / 3)
    (hf_q : ∀ (H : HOPPartialStruct c) (a x : Nat), c ≤ a → a < tBound → x < a * a →
      (evalRelPV1WithQueries f H.toOracle (relVec2 a x)).2.length ≤ ℓ)
    (hf_rng : ∀ (H : HOPPartialStruct c) (a x : Nat), c ≤ a → a < tBound → x < a * a →
      evalRelPV1 H.toOracle f (relVec2 a x) < a)
    (q : Nat) :
    ∃ G' : GoodPartialStructIWPHP c tBound f,
      G'.Extends G ∧ FourQueryDefined G' q ∧ G'.size ≤ G.size + 4 * ℓ := by
  have hlt4 : q % 4 < 4 := Nat.mod_lt q (by omega)
  have hc_gt12 : 12 < c := by
    have : 12 * 1 * 1 ≤ 12 * ℓ * ℓ := Nat.mul_le_mul (Nat.mul_le_mul_left 12 hℓ) hℓ; omega
  by_cases hhop : q % 4 = 0 ∨ q % 4 = 1
  · obtain ⟨pre, hnd, hrng, hdisj, hlen, hdef⟩ :=
      hopPartialStruct_define_hopQuery G.hop hG hc_gt12 q hhop
    refine ⟨goodIWPHP_prependFresh G pre hnd hrng hdisj,
      ⟨hopPartialStruct_prependFresh_extends G.hop pre hnd hrng hdisj, fun _ _ h => h⟩,
      by rcases hhop with h0 | h1 <;> [simp only [FourQueryDefined, h0] at hdef ⊢;
        simp only [FourQueryDefined, h1] at hdef ⊢] <;> exact hdef,
      by change (pre ++ G.hop.chain).length ≤ G.hop.chain.length + 4 * ℓ; rw [List.length_append]; omega⟩
  · set a := q / 4
    have hge2 : q % 4 = 2 ∨ q % 4 = 3 := by omega
    by_cases ha : c ≤ a ∧ a < tBound
    · obtain ⟨G', hext, hlk, hsz⟩ := bkt14_thm8_claim1_skolem_extend G hℓ hc hG ha.1 ha.2
        (fun H x hx => hf_q H a x ha.1 ha.2 hx) (fun H x hx => hf_rng H a x ha.1 ha.2 hx)
      exact ⟨G', hext, by rcases hge2 with hm | hm <;> simp only [FourQueryDefined, hm] <;> exact fun _ => hlk, hsz⟩
    · exact ⟨G, goodIWPHP_extends_refl G,
        by rcases hge2 with hm | hm <;> simp only [FourQueryDefined, hm] <;> exact fun h => False.elim (ha h),
        by omega⟩

/-- Generic `Claim 1` iteration along any clocked `RelPV1Func ar` making at most `n` queries,
yielding an extension `G'` (`size G' ≤ size G + n * stepCost`) defining every query of `M`. -/
private theorem bkt14_generic_define_func {S : Type} {c stepCost ar : Nat}
    (size : S → Nat) (toOracle : S → Oracle) (Extends : S → S → Prop) (QDef : S → Nat → Prop)
    (hext_refl : ∀ G, Extends G G)
    (hext_trans : ∀ {G3 G2 G1}, Extends G3 G2 → Extends G2 G1 → Extends G3 G1)
    (hq_ext : ∀ {G' G}, Extends G' G → ∀ {q}, QDef G q → toOracle G' q = toOracle G q ∧ QDef G' q)
    (hclaim1 : ∀ G, size G < c / 3 → ∀ q,
      ∃ G', Extends G' G ∧ QDef G' q ∧ size G' ≤ size G + stepCost)
    (G : S) (M : RelPV1Func ar) (xs : Fin ar → Nat) (n : Nat)
    (hbud : size G + n * stepCost < c / 3)
    (hMq : ∀ α, (evalRelPV1WithQueries M α xs).2.length ≤ n) :
    ∃ G' : S, Extends G' G ∧ size G' ≤ size G + n * stepCost ∧
      ∀ q ∈ (evalRelPV1WithQueries M (toOracle G') xs).2, QDef G' q := by
  have hstep : ∀ s ≤ n, ∃ G' : S,
      Extends G' G ∧ size G' ≤ size G + s * stepCost ∧
      ∀ q ∈ (evalRelPV1WithQueries M (toOracle G') xs).2.take s, QDef G' q := by
    intro s hs
    induction s with
    | zero => exact ⟨G, hext_refl G, by simp, fun _ hm => by simp at hm⟩
    | succ s' ih =>
        obtain ⟨G₁, hext1, hsz1, hdef1⟩ := ih (Nat.le_of_succ_le hs)
        set qs₁ := (evalRelPV1WithQueries M (toOracle G₁) xs).2
        by_cases hlt : s' < qs₁.length
        · have hG₁_lt : size G₁ < c / 3 := by
            have hmul : s' * stepCost ≤ n * stepCost :=
              Nat.mul_le_mul_right stepCost (Nat.le_of_succ_le hs)
            omega
          obtain ⟨G₂, hext2, hdef_q, hsz2⟩ := hclaim1 G₁ hG₁_lt qs₁[s']
          have hloc := (relPV1_prefix_locality M (toOracle G₁) (toOracle G₂) xs s'
            (fun q hq => (hq_ext hext2 (hdef1 q hq)).1.symm)).1
          refine ⟨G₂, hext_trans hext2 hext1, ?_, fun q hq => ?_⟩
          · have : (s' + 1) * stepCost = s' * stepCost + stepCost := by ring
            omega
          · rw [hloc] at hq
            obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hq
            have hidx_le : idx ≤ s' := by simp only [List.length_take] at hidx_lt; omega
            by_cases heq_idx : idx = s'
            · have hq_eq : q = qs₁[s'] := by rw [← hidx_eq, List.getElem_take]; congr 1
              rw [hq_eq]; exact hdef_q
            · have hq_prev : q ∈ qs₁.take s' := by
                let tk := qs₁.take s'
                have hlt' : idx < tk.length := by simp [tk, List.length_take]; omega
                have hval : tk[idx] = q := by simp only [tk, List.getElem_take]; rw [← hidx_eq, List.getElem_take]
                exact hval ▸ List.getElem_mem hlt'
              exact (hq_ext hext2 (hdef1 q hq_prev)).2
        · refine ⟨G₁, hext1, ?_, fun q hq => ?_⟩
          · have := Nat.mul_le_mul_right stepCost (by omega : s' ≤ s' + 1); omega
          · change q ∈ qs₁.take (s' + 1) at hq
            have hge : qs₁.length ≤ s' := by omega
            apply hdef1 q; rw [List.take_of_length_le hge]; rwa [List.take_of_length_le (by omega)] at hq
  obtain ⟨G', hext, hsz, hdef⟩ := hstep n (Nat.le_refl n)
  exact ⟨G', hext, hsz, fun q hq => hdef q (by rwa [List.take_of_length_le (hMq (toOracle G'))])⟩

/-- Iterate `Claim 1` along any clocked `RelPV1Func k` `M` making at most `n` queries, yielding an
extension `G'` of `G` (`|G'| ≤ |G| + 4 n ℓ`) in which every query of `M` on `xs` is defined. -/
theorem bkt14_thm8_claim1_define_func {c tBound ℓ k n : Nat} {f : RelPV1Func 2}
    (G : GoodPartialStructIWPHP c tBound f) (M : RelPV1Func k) (xs : Fin k → Nat)
    (hℓ : 1 ≤ ℓ) (hc : 12 * ℓ * ℓ < c) (hbudget : G.size + 4 * n * ℓ < c / 3)
    (hMq : ∀ (α : Oracle), (evalRelPV1WithQueries M α xs).2.length ≤ n)
    (hf_q : ∀ (H : HOPPartialStruct c) (a x : Nat), c ≤ a → a < tBound → x < a * a →
      (evalRelPV1WithQueries f H.toOracle (relVec2 a x)).2.length ≤ ℓ)
    (hf_rng : ∀ (H : HOPPartialStruct c) (a x : Nat), c ≤ a → a < tBound → x < a * a →
      evalRelPV1 H.toOracle f (relVec2 a x) < a) :
    ∃ G' : GoodPartialStructIWPHP c tBound f,
      G'.Extends G ∧ G'.size ≤ G.size + 4 * n * ℓ ∧
      ∀ q ∈ (evalRelPV1WithQueries M G'.toOracle xs).2, FourQueryDefined G' q := by
  have hmul : n * (4 * ℓ) = 4 * n * ℓ := by ring
  obtain ⟨G', hext, hsz, hdef⟩ := bkt14_generic_define_func
    (stepCost := 4 * ℓ) GoodPartialStructIWPHP.size GoodPartialStructIWPHP.toOracle
    GoodPartialStructIWPHP.Extends FourQueryDefined
    goodIWPHP_extends_refl goodIWPHP_extends_trans fourQuery_answer_extends
    (fun G hG q => bkt14_thm8_claim1_any_query G hℓ hc hG hf_q hf_rng q)
    G M xs n (by omega) hMq
  exact ⟨G', hext, by omega, hdef⟩

/-- **Theorem 8 `Claim 2` (Substructure Compression, BKT '14 pp. 13–14):**
Given `G : GoodPartialStructIWPHP c tBound f` and a list `qs` of already-defined four-oracle
queries (`qs.length ≤ n`), restricts `G` to `A'` (Skolem keys queried in `qs`) and `P'` (points
touched by `qs` or by `f_a(r₁(a)), f_a(r₂(a))` for `a ∈ A'`), yielding `G'` with `|G'| ≤ 4 n ℓ`
that preserves every query in `qs` and its exact oracle answer! -/
theorem bkt14_thm8_claim2_compress {c tBound ℓ : Nat} {f : RelPV1Func 2}
    (G : GoodPartialStructIWPHP c tBound f) (hℓ : 1 ≤ ℓ)
    (hf_q : ∀ (a x : Nat), c ≤ a → a < tBound → x < a * a →
      (evalRelPV1WithQueries f G.hop.toOracle (relVec2 a x)).2.length ≤ ℓ)
    (qs : List Nat) (hqs_def : ∀ q ∈ qs, FourQueryDefined G q) :
    ∃ G' : GoodPartialStructIWPHP c tBound f,
      G'.size ≤ 4 * qs.length * ℓ ∧
      (∀ q ∈ qs, G'.toOracle q = G.toOracle q ∧ FourQueryDefined G' q) := by
  let queriedKeys : List Nat :=
    (qs.filter (fun q => decide (2 ≤ q % 4))).map (fun q => q / 4)
  let sk' : List (Nat × Nat × Nat) :=
    G.skolem.filter (fun entry => decide (entry.1 ∈ queriedKeys))
  let skPts : List Nat :=
    sk'.flatMap (fun entry =>
      touchedPoints G.hop (evalRelPV1WithQueries f G.hop.toOracle (relVec2 entry.1 entry.2.1)).2 ++
      touchedPoints G.hop (evalRelPV1WithQueries f G.hop.toOracle (relVec2 entry.1 entry.2.2)).2)
  let dirPts : List Nat := touchedPoints G.hop qs
  let keep : Nat → Bool := fun p => decide (p ∈ dirPts ∨ p ∈ skPts)
  let H' := G.hop.restrict keep
  have hsk_nd : (sk'.map Prod.fst).Nodup := by
    have hsub : (sk'.map Prod.fst).Sublist (G.skolem.map Prod.fst) :=
      (List.filter_sublist).map Prod.fst
    exact G.keys_nodup.sublist hsub
  let G' : GoodPartialStructIWPHP c tBound f :=
    { hop := H'
      skolem := sk'
      keys_nodup := hsk_nd
      skolem_valid := fun entry hmem => by
        obtain ⟨h1, h2, h3, h4, hd1, hd2, heq⟩ := G.skolem_valid entry (List.mem_filter.mp hmem).1
        have hk1 : ∀ q ∈ (evalRelPV1WithQueries f G.hop.toOracle (relVec2 entry.1 entry.2.1)).2,
            ∀ p ∈ decodeQueryPoints G.hop q, keep p = true := fun q hq p hp => by
          simp only [keep, decide_eq_true_eq]
          exact Or.inr (List.mem_flatMap.mpr ⟨entry, hmem, List.mem_append_left _ (List.mem_flatMap.mpr ⟨q, hq, hp⟩)⟩)
        have hk2 : ∀ q ∈ (evalRelPV1WithQueries f G.hop.toOracle (relVec2 entry.1 entry.2.2)).2,
            ∀ p ∈ decodeQueryPoints G.hop q, keep p = true := fun q hq p hp => by
          simp only [keep, decide_eq_true_eq]
          exact Or.inr (List.mem_flatMap.mpr ⟨entry, hmem, List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, hp⟩)⟩)
        have ht1 : evalRelPV1WithQueries f H'.toOracle (relVec2 entry.1 entry.2.1) =
            evalRelPV1WithQueries f G.hop.toOracle (relVec2 entry.1 entry.2.1) :=
          relPV1_oracle_locality_symm _ _ _ _ fun q hq => (hopQuery_answer_restrict G.hop keep (hd1 q hq) (hk1 q hq)).1
        have ht2 : evalRelPV1WithQueries f H'.toOracle (relVec2 entry.1 entry.2.2) =
            evalRelPV1WithQueries f G.hop.toOracle (relVec2 entry.1 entry.2.2) :=
          relPV1_oracle_locality_symm _ _ _ _ fun q hq => (hopQuery_answer_restrict G.hop keep (hd2 q hq) (hk2 q hq)).1
        exact ⟨h1, h2, h3, h4,
          by rw [ht1]; intro q hq; exact (hopQuery_answer_restrict G.hop keep (hd1 q hq) (hk1 q hq)).2,
          by rw [ht2]; intro q hq; exact (hopQuery_answer_restrict G.hop keep (hd2 q hq) (hk2 q hq)).2,
          by rw [← evalRelPV1WithQueries_fst, ← evalRelPV1WithQueries_fst, ht1, ht2,
               evalRelPV1WithQueries_fst, evalRelPV1WithQueries_fst]; exact heq⟩ }
  refine ⟨G', ?_, ?_⟩
  · -- Size bound: `|H'| ≤ |dirPts| + |skPts|`:
    -- Each HOP query (`q % 4 < 2`) contributes `≤ 2 ≤ 4ℓ` to `dirPts` and `0` to `skPts`;
    -- each Skolem query (`2 ≤ q % 4`) contributes `0` to `dirPts` and `≤ 4ℓ` to `skPts`.
    have hdir_le : dirPts.length ≤ 2 * (qs.filter (fun q => !decide (2 ≤ q % 4))).length := by
      have hgen : ∀ L : List Nat,
          (touchedPoints G.hop L).length ≤ 2 * (L.filter (fun q => !decide (2 ≤ q % 4))).length := by
        intro L; induction L with
        | nil => simp [touchedPoints]
        | cons q rest ih =>
            simp only [touchedPoints, List.flatMap_cons, List.length_append, List.filter_cons] at ih ⊢
            by_cases h2 : 2 ≤ q % 4
            · have hdec : decodeQueryPoints G.hop q = [] := by
                simp only [decodeQueryPoints]
                have hlt4 : q % 4 < 4 := Nat.mod_lt q (by omega)
                match hm : q % 4 with
                | 0 => omega
                | 1 => omega
                | 2 => rfl
                | 3 => rfl
                | _ + 4 => omega
              simp only [hdec, List.length_nil, Nat.zero_add, decide_eq_true h2, Bool.not_true,
                Bool.false_eq_true, ↓reduceIte]
              exact ih
            · have hle2 := decodeQueryPoints_length_le_two G.hop q
              simp only [decide_eq_false h2, Bool.not_false, ↓reduceIte, List.length_cons]
              omega
      exact hgen qs
    have hsk_len : sk'.length ≤ (qs.filter (fun q => decide (2 ≤ q % 4))).length := by
      have hsub : (sk'.map Prod.fst).Subperm queriedKeys :=
        List.Nodup.subperm hsk_nd fun a ha => by
          rcases List.mem_map.mp ha with ⟨e, he, rfl⟩
          exact of_decide_eq_true (List.mem_filter.mp he).2
      have hle := hsub.length_le
      simp only [List.length_map, queriedKeys] at hle
      exact hle
    have hskPts_le : skPts.length ≤ 4 * ℓ * sk'.length := by
      apply bkt14_flatMap_length_le_mul sk' _ (4 * ℓ)
      intro e he
      obtain ⟨h1, h2, h3, h4, _, _, _⟩ := G.skolem_valid e (List.mem_filter.mp he).1
      rw [List.length_append]
      have hq1 := touchedPoints_length_le G.hop (evalRelPV1WithQueries f G.hop.toOracle (relVec2 e.1 e.2.1)).2
      have hq2 := touchedPoints_length_le G.hop (evalRelPV1WithQueries f G.hop.toOracle (relVec2 e.1 e.2.2)).2
      have hl1 := hf_q e.1 e.2.1 h1 h2 (Nat.lt_trans h3 h4)
      have hl2 := hf_q e.1 e.2.2 h1 h2 h4
      omega
    have hpart_qs :
        (qs.filter (fun q => !decide (2 ≤ q % 4))).length +
          (qs.filter (fun q => decide (2 ≤ q % 4))).length = qs.length := by
      have h := bkt14_filter_compl_sum qs (fun q => decide (2 ≤ q % 4)); omega
    have hsubH : H'.chain.Subperm (dirPts ++ skPts) :=
      List.Nodup.subperm H'.nodup fun p hp => by
        have hk : keep p = true := (List.mem_filter.mp hp).2
        simp only [keep, decide_eq_true_eq] at hk
        rcases hk with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ h2
    have hHle := hsubH.length_le
    simp only [List.length_append] at hHle
    change H'.chain.length ≤ 4 * qs.length * ℓ
    nlinarith
  · -- Query preservation for every `q ∈ qs`.
    intro q hq
    have hlt4 : q % 4 < 4 := Nat.mod_lt q (by omega)
    have hdef := hqs_def q hq
    simp only [GoodPartialStructIWPHP.toOracle, encodeFourOracle, GoodPartialStructIWPHP.toFourOracle]
    simp only [FourQueryDefined] at hdef ⊢
    match hm : q % 4 with
    | 0 | 1 =>
        simp only [hm] at hdef ⊢
        have hkept : ∀ p ∈ decodeQueryPoints G.hop q, keep p = true := fun p hp => by
          simp only [keep, decide_eq_true_eq]; exact Or.inl (List.mem_flatMap.mpr ⟨q, hq, hp⟩)
        have hres := hopQuery_answer_restrict G.hop keep hdef hkept
        simp only [HOPPartialStruct.toOracle, encodeTwoOracle, hm] at hres; exact hres
    | 2 | 3 =>
        simp only [hm] at hdef ⊢
        set a := q / 4
        by_cases ha : c ≤ a ∧ a < tBound
        · obtain ⟨p, hp⟩ := hdef ha
          have ha_in_qk : a ∈ queriedKeys :=
            List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, by simp [hm]⟩, rfl⟩
          have hp' : G'.lookup a = some p := assocLookup_of_mem G'.keys_nodup
            (List.mem_filter.mpr ⟨assocLookup_eq_some_mem hp, decide_eq_true ha_in_qk⟩)
          exact ⟨by rw [hp, hp'], fun _ => ⟨p, hp'⟩⟩
        · rw [goodIWPHP_lookup_outOfRange G' ha, goodIWPHP_lookup_outOfRange G ha]
          exact ⟨rfl, fun h => False.elim (ha h)⟩
    | _ + 4 => omega

/-! ## Section 3: `Theorem 8` & `Corollary 9` (`T¹₂(α) + iWPHP(PV₁(α)) ⊬ HOP`) -/

/-- Helper: given `G : GoodPartialStructIWPHP c tBound f`, extend `G` to a total `FourOracle` `O`
whose underlying `(≼, h)` chain is `G.hop.extendTotal` and whose Skolem functions equal `G.lookup`. -/
def GoodPartialStructIWPHP.toTotalFourOracle {c tBound : Nat} {f : RelPV1Func 2}
    (G : GoodPartialStructIWPHP c tBound f) : FourOracle where
  leq := G.hop.extendTotal.toTwoOracle.leq
  pred := G.hop.extendTotal.toTwoOracle.pred
  sk1 a := (G.lookup a).map Prod.fst |>.getD 0
  sk2 a := (G.lookup a).map Prod.snd |>.getD 0

/-- `G.toTotalFourOracle` agrees with `G.toOracle` on every query defined in `G`. -/
theorem goodIWPHP_toTotalFourOracle_agrees {c tBound : Nat} {f : RelPV1Func 2}
    (G : GoodPartialStructIWPHP c tBound f) {q : Nat} (hdef : FourQueryDefined G q) :
    encodeFourOracle G.toTotalFourOracle q = G.toOracle q := by
  have hlt4 : q % 4 < 4 := Nat.mod_lt q (by omega)
  have hextH := (hopPartialStruct_extendTotal_spec G.hop).1
  simp only [GoodPartialStructIWPHP.toOracle, encodeFourOracle,
    GoodPartialStructIWPHP.toTotalFourOracle, GoodPartialStructIWPHP.toFourOracle]
  simp only [FourQueryDefined] at hdef
  match hm : q % 4 with
  | 0 | 1 =>
      simp only [hm] at hdef ⊢
      have hq := (hopQuery_answer_extends hextH hdef).1
      simp only [HOPPartialStruct.toOracle, encodeTwoOracle, hm] at hq; exact hq
  | 2 | 3 => rfl
  | _ + 4 => omega

/-- Helper: if `z : Nat` has `fstNat z`, `fstNat (sndNat z)`, `sndNat (sndNat z)` defined for `≼`
and `h(fstNat z)` defined in `G.hop` (whenever `< c`), then `z` is NOT a `HOP` witness in
`G.toTotalFourOracle`! -/
theorem goodIWPHP_total_no_hopWitness {c tBound : Nat} {f : RelPV1Func 2}
    (G : GoodPartialStructIWPHP c tBound f) (z : Nat)
    (hpred_def : fstNat z < c → ∃ y, G.hop.pred? (fstNat z) = some y) :
    ¬ IsHOPWitness c G.toTotalFourOracle.leq G.toTotalFourOracle.pred z := by
  let Ht := G.hop.extendTotal
  have hspec := hopPartialStruct_extendTotal_spec G.hop
  have hnw := hopPartialStruct_no_witness Ht
  have hleq_eq : ∀ u < c, ∀ v < c,
      G.toTotalFourOracle.leq u v = true ↔ Ht.leq? u v = some true := fun u hu v hv => by
    have hmu : u ∈ Ht.chain := hspec.2.1 u hu
    have hmv : v ∈ Ht.chain := hspec.2.1 v hv
    obtain ⟨ru, hru⟩ := (listPos?_isSome_iff Ht.chain u).mpr hmu
    obtain ⟨rv, hrv⟩ := (listPos?_isSome_iff Ht.chain v).mpr hmv
    simp [GoodPartialStructIWPHP.toTotalFourOracle, HOPPartialStruct.toTwoOracle,
      HOPPartialStruct.leq?, HOPPartialStruct.rank?, Ht, hru, hrv]
  rintro (h1 | h2 | h3 | h4 | h5 | h6)
  · have h := (hleq_eq _ h1.1 _ h1.1).mpr (hnw.1 _ (hspec.2.1 _ h1.1))
    rw [h] at h1; cases h1.2
  · have h1t := (hleq_eq _ h2.1 _ h2.2.1).mp h2.2.2.1
    have h2t := (hleq_eq _ h2.2.1 _ h2.1).mp h2.2.2.2.1
    exact h2.2.2.2.2 (hnw.2.1 _ (hspec.2.1 _ h2.1) _ (hspec.2.1 _ h2.2.1) h1t h2t)
  · have h1t := (hleq_eq _ h3.1 _ h3.2.1).mp h3.2.2.2.1
    have h2t := (hleq_eq _ h3.2.1 _ h3.2.2.1).mp h3.2.2.2.2.1
    have h3t := hnw.2.2.1 _ (hspec.2.1 _ h3.1) _ (hspec.2.1 _ h3.2.1) _ (hspec.2.1 _ h3.2.2.1) h1t h2t
    have h3b := (hleq_eq _ h3.1 _ h3.2.2.1).mpr h3t
    rw [h3b] at h3; cases h3.2.2.2.2.2
  · rcases hnw.2.2.2.1 _ (hspec.2.1 _ h4.1) _ (hspec.2.1 _ h4.2.1) with ha | hb
    · rw [(hleq_eq _ h4.1 _ h4.2.1).mpr ha] at h4; cases h4.2.2.1
    · rw [(hleq_eq _ h4.2.1 _ h4.1).mpr hb] at h4; cases h4.2.2.2
  · obtain ⟨y, hy⟩ := hpred_def h5.1
    have hyt : Ht.pred? (fstNat z) = some y := hspec.1.2.2 _ _ hy
    have hpeq : G.toTotalFourOracle.pred (fstNat z) = y := by
      simp [GoodPartialStructIWPHP.toTotalFourOracle, HOPPartialStruct.toTwoOracle, Ht, hyt]
    obtain ⟨hylt, hyleq, hyne⟩ := hnw.2.2.2.2.1 _ _ hyt
    rw [hpeq] at h5
    rcases h5.2 with hge | hfls | heq
    · omega
    · rw [(hleq_eq y hylt _ h5.1).mpr hyleq] at hfls; cases hfls
    · exact hyne heq
  · obtain ⟨y, hy⟩ := hpred_def h6.1
    have hyt : Ht.pred? (fstNat z) = some y := hspec.1.2.2 _ _ hy
    have hpeq : G.toTotalFourOracle.pred (fstNat z) = y := by
      simp [GoodPartialStructIWPHP.toTotalFourOracle, HOPPartialStruct.toTwoOracle, Ht, hyt]
    obtain ⟨hylt, _, _⟩ := hnw.2.2.2.2.1 _ _ hyt
    rw [hpeq] at h6
    exact hnw.2.2.2.2.2 _ _ (fstNat (sndNat z)) hyt (hspec.2.1 _ h6.2.1)
      ⟨(hleq_eq y hylt _ h6.2.1).mp h6.2.2.1, h6.2.2.2.1,
       (hleq_eq _ h6.2.1 _ h6.1).mp h6.2.2.2.2.1, h6.2.2.2.2.2⟩

/-- Helper: `maxBitLen (consEnv s (fun _ : Fin 1 => c)) ≤ max (bitLen s) (bitLen c)`. -/
private theorem maxBitLen_consEnv1 (s c : Nat) :
    maxBitLen (consEnv s (fun _ : Fin 1 => c)) ≤ max (bitLen s) (bitLen c) := by
  apply maxBitLen_le
  intro i
  fin_cases i
  · exact Nat.le_max_left _ _
  · exact Nat.le_max_right _ _

/-- Helper: `maxBitLen (relVec2 a x) ≤ max (bitLen a) (bitLen x)`. -/
private theorem maxBitLen_relVec2 (a x : Nat) :
    maxBitLen (relVec2 a x) ≤ max (bitLen a) (bitLen x) := by
  apply maxBitLen_le
  intro i; fin_cases i
  · exact Nat.le_max_left _ _
  · exact Nat.le_max_right _ _

/-- Shared query-count envelope for a `RelPV1PLSInstance 1`: bounds the sum of queries of
`solBound`, `costBound`, `init`, `cost`, `next`, `proj` plus `2`. -/
private def plsQuerySumPoly (P : RelPV1PLSInstance 1) : PolyBound :=
  let sbLenPoly : PolyBound := (relLenPoly P.solBound).max PolyBound.id
  (((((relQueryPoly P.solBound).add (relQueryPoly P.costBound)).add (relQueryPoly P.init)).add
    ((relQueryPoly P.cost).comp sbLenPoly)).add ((relQueryPoly P.next).comp sbLenPoly)).add
    (((relQueryPoly P.proj).comp sbLenPoly).add (PolyBound.const 2))

private theorem plsQuerySumPoly_ge (P : RelPV1PLSInstance 1) (M : Nat) :
    let sbLenPoly : PolyBound := (relLenPoly P.solBound).max PolyBound.id
    (relQueryPoly P.solBound).eval M + (relQueryPoly P.costBound).eval M +
      (relQueryPoly P.init).eval M + ((relQueryPoly P.cost).comp sbLenPoly).eval M +
      ((relQueryPoly P.next).comp sbLenPoly).eval M +
      ((relQueryPoly P.proj).comp sbLenPoly).eval M + 2 ≤ (plsQuerySumPoly P).eval M := by
  dsimp only; unfold plsQuerySumPoly; dsimp only
  let sb := (relLenPoly P.solBound).max PolyBound.id
  let p1 := (relQueryPoly P.solBound).add (relQueryPoly P.costBound)
  let p2 := p1.add (relQueryPoly P.init)
  let p3 := p2.add ((relQueryPoly P.cost).comp sb)
  let p4 := p3.add ((relQueryPoly P.next).comp sb)
  let p5 := ((relQueryPoly P.proj).comp sb).add (PolyBound.const 2)
  have h1 := PolyBound.le_eval_add (relQueryPoly P.solBound) (relQueryPoly P.costBound) M
  have h2 := PolyBound.le_eval_add p1 (relQueryPoly P.init) M
  have h3 := PolyBound.le_eval_add p2 ((relQueryPoly P.cost).comp sb) M
  have h4 := PolyBound.le_eval_add p3 ((relQueryPoly P.next).comp sb) M
  have h5 := PolyBound.le_eval_add ((relQueryPoly P.proj).comp sb) (PolyBound.const 2) M
  have h6 := PolyBound.le_eval_add p4 p5 M
  have hc2 : (PolyBound.const 2).eval M = 3 := PolyBound.eval_const 2 M
  dsimp only [p1, p2, p3, p4, p5, sb] at h1 h2 h3 h4 h5 h6 ⊢
  omega

/-- Generic BKT '14 §3 `PLS` minimality refutation over any partial-structure carrier `S`
supporting `Claim 1` (`|G'| ≤ |G| + stepCost`) and `Claim 2` (`|G'| ≤ qs.length * stepCost`). -/
private theorem bkt14_generic_pls_local_opt {S : Type} {c stepCost : Nat}
    (P : RelPV1PLSInstance 1)
    (size : S → Nat) (toOracle : S → Oracle) (Extends : S → S → Prop) (QDef : S → Nat → Prop)
    (emptyS : S) (hempty : size emptyS = 0)
    (hext_refl : ∀ G, Extends G G)
    (hext_trans : ∀ {G3 G2 G1}, Extends G3 G2 → Extends G2 G1 → Extends G3 G1)
    (hq_ext : ∀ {G' G}, Extends G' G → ∀ {q}, QDef G q → toOracle G' q = toOracle G q ∧ QDef G' q)
    (hclaim1 : ∀ G, size G < c / 3 → ∀ q,
      ∃ G', Extends G' G ∧ QDef G' q ∧ size G' ≤ size G + stepCost)
    (hcompress : ∀ G (qs : List Nat), (∀ q ∈ qs, QDef G q) →
      ∃ G', size G' ≤ qs.length * stepCost ∧
        ∀ q ∈ qs, toOracle G' q = toOracle G q ∧ QDef G' q)
    (k : Nat)
    (hk_ge : (relQueryPoly P.solBound).eval (bitLen c) +
      (relQueryPoly P.costBound).eval (bitLen c) +
      (relQueryPoly P.init).eval (bitLen c) +
      ((relQueryPoly P.cost).comp ((relLenPoly P.solBound).max PolyBound.id)).eval (bitLen c) +
      ((relQueryPoly P.next).comp ((relLenPoly P.solBound).max PolyBound.id)).eval (bitLen c) +
      ((relQueryPoly P.proj).comp ((relLenPoly P.solBound).max PolyBound.id)).eval (bitLen c) +
      2 ≤ k)
    (hbud : 4 * k * stepCost + 3 * stepCost < c / 3) :
    ∃ (sStar : Nat) (Gfin : S),
      (∀ α : Oracle, (∀ q, QDef Gfin q → α q = toOracle Gfin q) →
        P.IsLocalOpt α (fun _ => c) sStar ∧
        P.evalProj α (fun _ => c) sStar = P.evalProj (toOracle Gfin) (fun _ => c) sStar) ∧
      QDef Gfin (skolem1QueryKey (fstNat (P.evalProj (toOracle Gfin) (fun _ => c) sStar))) ∧
      QDef Gfin (predQueryKey (fstNat (sndNat (P.evalProj (toOracle Gfin) (fun _ => c) sStar)))) := by
  set sbLenPoly : PolyBound := (relLenPoly P.solBound).max PolyBound.id
  set qSol : Nat := (relQueryPoly P.solBound).eval (bitLen c)
  set qCostB : Nat := (relQueryPoly P.costBound).eval (bitLen c)
  set qInit : Nat := (relQueryPoly P.init).eval (bitLen c)
  set qCost : Nat := ((relQueryPoly P.cost).comp sbLenPoly).eval (bitLen c)
  set qNext : Nat := ((relQueryPoly P.next).comp sbLenPoly).eval (bitLen c)
  set qProj : Nat := ((relQueryPoly P.proj).comp sbLenPoly).eval (bitLen c)
  have hbl_rho : maxBitLen (fun _ : Fin 1 => c) = bitLen c := by
    apply Nat.le_antisymm
    · apply maxBitLen_le; intro i; fin_cases i; exact Nat.le_refl _
    · exact bitLen_le_maxBitLen (fun _ : Fin 1 => c) 0
  have hsol_q : ∀ α, (evalRelPV1WithQueries P.solBound α (fun _ => c)).2.length ≤ qSol := fun α => by
    have h := relPV1_query_count_bound α P.solBound (fun _ => c); rwa [hbl_rho] at h
  have hcostB_q : ∀ α, (evalRelPV1WithQueries P.costBound α (fun _ => c)).2.length ≤ qCostB := fun α => by
    have h := relPV1_query_count_bound α P.costBound (fun _ => c); rwa [hbl_rho] at h
  have hinit_q : ∀ α, (evalRelPV1WithQueries P.init α (fun _ => c)).2.length ≤ qInit := fun α => by
    have h := relPV1_query_count_bound α P.init (fun _ => c); rwa [hbl_rho] at h
  have hbl_feas : ∀ α s, s ≤ evalRelPV1 α P.solBound (fun _ => c) →
      maxBitLen (consEnv s (fun _ : Fin 1 => c)) ≤ sbLenPoly.eval (bitLen c) := fun α s hs => by
    have h1 := maxBitLen_consEnv1 s c
    have h2 : bitLen s ≤ (relLenPoly P.solBound).eval (bitLen c) := by
      have hlen := relPV1_poly_bitLen α P.solBound (fun _ => c); rw [hbl_rho] at hlen
      exact Nat.le_trans (bitLen_mono hs) hlen
    have h3 := PolyBound.le_eval_max_left (relLenPoly P.solBound) PolyBound.id (bitLen c)
    have h4 := PolyBound.le_eval_max_right (relLenPoly P.solBound) PolyBound.id (bitLen c)
    simp only [PolyBound.eval_id] at h4
    change maxBitLen (consEnv s (fun _ : Fin 1 => c)) ≤ ((relLenPoly P.solBound).max PolyBound.id).eval (bitLen c)
    omega
  have hcost_q : ∀ α s, s ≤ evalRelPV1 α P.solBound (fun _ => c) →
      ∀ β, (evalRelPV1WithQueries P.cost β (consEnv s (fun _ => c))).2.length ≤ qCost := fun α s hs β =>
    Nat.le_trans (relPV1_query_count_bound β P.cost (consEnv s (fun _ => c)))
      (Nat.le_trans (PolyBound.eval_mono (relQueryPoly P.cost) (hbl_feas α s hs))
        (PolyBound.le_eval_comp (relQueryPoly P.cost) sbLenPoly (bitLen c)))
  have hnext_q : ∀ α s, s ≤ evalRelPV1 α P.solBound (fun _ => c) →
      ∀ β, (evalRelPV1WithQueries P.next β (consEnv s (fun _ => c))).2.length ≤ qNext := fun α s hs β =>
    Nat.le_trans (relPV1_query_count_bound β P.next (consEnv s (fun _ => c)))
      (Nat.le_trans (PolyBound.eval_mono (relQueryPoly P.next) (hbl_feas α s hs))
        (PolyBound.le_eval_comp (relQueryPoly P.next) sbLenPoly (bitLen c)))
  have hproj_q : ∀ α s, s ≤ evalRelPV1 α P.solBound (fun _ => c) →
      ∀ β, (evalRelPV1WithQueries P.proj β (consEnv s (fun _ => c))).2.length ≤ qProj := fun α s hs β =>
    Nat.le_trans (relPV1_query_count_bound β P.proj (consEnv s (fun _ => c)))
      (Nat.le_trans (PolyBound.eval_mono (relQueryPoly P.proj) (hbl_feas α s hs))
        (PolyBound.le_eval_comp (relQueryPoly P.proj) sbLenPoly (bitLen c)))
  have hmul_le : ∀ a b : Nat, a ≤ b → a * stepCost ≤ b * stepCost := fun _ _ h =>
    Nat.mul_le_mul_right stepCost h
  have hdef_fn : ∀ {ar : Nat} (G : S) (M : RelPV1Func ar) (xs : Fin ar → Nat) (n : Nat),
      size G + n * stepCost < c / 3 → (∀ α, (evalRelPV1WithQueries M α xs).2.length ≤ n) →
      ∃ G' : S, Extends G' G ∧ size G' ≤ size G + n * stepCost ∧
        ∀ q ∈ (evalRelPV1WithQueries M (toOracle G') xs).2, QDef G' q := by
    intro ar G M xs n hb hq
    exact bkt14_generic_define_func size toOracle Extends QDef hext_refl hext_trans hq_ext hclaim1 G M xs n hb hq
  have hloc_ext : ∀ {ar : Nat} (M : RelPV1Func ar) (xs : Fin ar → Nat) {G' G : S},
      Extends G' G → (∀ q ∈ (evalRelPV1WithQueries M (toOracle G) xs).2, QDef G q) →
      evalRelPV1WithQueries M (toOracle G') xs = evalRelPV1WithQueries M (toOracle G) xs := by
    intro ar M xs G' G hext hd
    exact relPV1_oracle_locality_symm M _ _ xs fun q hq => (hq_ext hext (hd q hq)).1
  let ValidState (s : Nat) (G : S) : Prop :=
    size G ≤ k * stepCost ∧
    s ≤ evalRelPV1 (toOracle G) P.solBound (fun _ => c) ∧
    (∀ q ∈ (evalRelPV1WithQueries P.solBound (toOracle G) (fun _ => c)).2, QDef G q) ∧
    (∀ q ∈ (evalRelPV1WithQueries P.costBound (toOracle G) (fun _ => c)).2, QDef G q) ∧
    (∀ q ∈ (evalRelPV1WithQueries P.cost (toOracle G) (consEnv s (fun _ => c))).2, QDef G q)
  have hcomp_valid : ∀ (G : S) (s : Nat),
      s ≤ evalRelPV1 (toOracle G) P.solBound (fun _ => c) →
      (∀ q ∈ (evalRelPV1WithQueries P.solBound (toOracle G) (fun _ => c)).2, QDef G q) →
      (∀ q ∈ (evalRelPV1WithQueries P.costBound (toOracle G) (fun _ => c)).2, QDef G q) →
      (∀ q ∈ (evalRelPV1WithQueries P.cost (toOracle G) (consEnv s (fun _ => c))).2, QDef G q) →
      ∃ Gc : S, ValidState s Gc ∧ P.evalCost (toOracle Gc) (fun _ => c) s = P.evalCost (toOracle G) (fun _ => c) s := by
    intro G s hs hds hdc hdt
    let qs := (evalRelPV1WithQueries P.solBound (toOracle G) (fun _ => c)).2 ++
      (evalRelPV1WithQueries P.costBound (toOracle G) (fun _ => c)).2 ++
      (evalRelPV1WithQueries P.cost (toOracle G) (consEnv s (fun _ => c))).2
    obtain ⟨Gc, hsz, hpr⟩ := hcompress G qs (fun q hq => by
      simp only [qs, List.mem_append] at hq
      rcases hq with (h1 | h2) | h3
      · exact hds q h1
      · exact hdc q h2
      · exact hdt q h3)
    have hsb : evalRelPV1WithQueries P.solBound (toOracle Gc) (fun _ => c) =
        evalRelPV1WithQueries P.solBound (toOracle G) (fun _ => c) :=
      relPV1_oracle_locality_symm _ _ _ _ fun q hq => (hpr q (List.mem_append_left _ (List.mem_append_left _ hq))).1
    have hcb : evalRelPV1WithQueries P.costBound (toOracle Gc) (fun _ => c) =
        evalRelPV1WithQueries P.costBound (toOracle G) (fun _ => c) :=
      relPV1_oracle_locality_symm _ _ _ _ fun q hq => (hpr q (List.mem_append_left _ (List.mem_append_right _ hq))).1
    have hct : evalRelPV1WithQueries P.cost (toOracle Gc) (consEnv s (fun _ => c)) =
        evalRelPV1WithQueries P.cost (toOracle G) (consEnv s (fun _ => c)) :=
      relPV1_oracle_locality_symm _ _ _ _ fun q hq => (hpr q (List.mem_append_right _ hq)).1
    have hlen : qs.length ≤ k := by
      simp only [qs, List.length_append]
      have h1 := hsol_q (toOracle G); have h2 := hcostB_q (toOracle G)
      have h3 := hcost_q (toOracle G) s hs (toOracle G); omega
    refine ⟨Gc, ⟨Nat.le_trans hsz (hmul_le qs.length k hlen),
      by rw [← evalRelPV1WithQueries_fst, hsb, evalRelPV1WithQueries_fst]; exact hs,
      by rw [hsb]; intro q hq; exact (hpr q (List.mem_append_left _ (List.mem_append_left _ hq))).2,
      by rw [hcb]; intro q hq; exact (hpr q (List.mem_append_left _ (List.mem_append_right _ hq))).2,
      by rw [hct]; intro q hq; exact (hpr q (List.mem_append_right _ hq)).2⟩, ?_⟩
    simp only [RelPV1PLSInstance.evalCost, ← evalRelPV1WithQueries_fst, hct, hcb]
  have hnonempty : ∃ v : Nat, ∃ (s : Nat) (G : S),
      ValidState s G ∧ P.evalCost (toOracle G) (fun _ => c) s = v := by
    obtain ⟨G1, _, hsz1, hdef1⟩ := hdef_fn emptyS P.solBound (fun _ => c) qSol
      (by have := hmul_le qSol (4 * k) (by omega); omega) hsol_q
    obtain ⟨G2, hext21, hsz2, hdef2⟩ := hdef_fn G1 P.costBound (fun _ => c) qCostB
      (by have := hmul_le (qSol + qCostB) (4 * k) (by omega); rw [Nat.add_mul] at this; omega) hcostB_q
    obtain ⟨G3, hext32, hsz3, _⟩ := hdef_fn G2 P.init (fun _ => c) qInit
      (by have := hmul_le (qSol + qCostB + qInit) (4 * k) (by omega)
          rw [Nat.add_mul, Nat.add_mul] at this; omega) hinit_q
    have hext31 := hext_trans hext32 hext21
    let s0 := P.evalInit (toOracle G3) (fun _ => c)
    have hs0_le : s0 ≤ evalRelPV1 (toOracle G3) P.solBound (fun _ => c) := Nat.min_le_right _ _
    obtain ⟨G4, hext43, _, hdef4⟩ := hdef_fn G3 P.cost (consEnv s0 (fun _ => c)) qCost
      (by have := hmul_le (qSol + qCostB + qInit + qCost) (4 * k) (by omega)
          rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at this; omega)
      (hcost_q (toOracle G3) s0 hs0_le)
    have hext41 := hext_trans hext43 hext31; have hext42 := hext_trans hext43 hext32
    have hsb4 := hloc_ext P.solBound (fun _ => c) hext41 hdef1
    have hsb3 := hloc_ext P.solBound (fun _ => c) hext31 hdef1
    have hcb4 := hloc_ext P.costBound (fun _ => c) hext42 hdef2
    obtain ⟨G5, hV5, _⟩ := hcomp_valid G4 s0
      (by rw [← evalRelPV1WithQueries_fst, hsb4, ← hsb3, evalRelPV1WithQueries_fst]; exact hs0_le)
      (by rw [hsb4]; intro q hq; exact (hq_ext hext41 (hdef1 q hq)).2)
      (by rw [hcb4]; intro q hq; exact (hq_ext hext42 (hdef2 q hq)).2) hdef4
    exact ⟨P.evalCost (toOracle G5) (fun _ => c) s0, s0, G5, hV5, rfl⟩
  classical
  set vStar := Nat.find hnonempty
  obtain ⟨sStar, GStar, hValidStar, hCostStar⟩ := Nat.find_spec hnonempty
  have hMinStar : ∀ v s G, ValidState s G → P.evalCost (toOracle G) (fun _ => c) s = v → vStar ≤ v :=
    fun v s G hV hE => Nat.find_min' hnonempty ⟨s, G, hV, hE⟩
  obtain ⟨Gn1, hext_n1, hsz_n1, hdef_n1⟩ := hdef_fn GStar P.next (consEnv sStar (fun _ => c)) qNext
    (by have h1 := hValidStar.1; have h2 := hmul_le (k + qNext) (4 * k) (by omega)
        rw [Nat.add_mul] at h2; omega)
    (hnext_q (toOracle GStar) sStar hValidStar.2.1)
  let sNext := P.evalNext (toOracle Gn1) (fun _ => c) sStar
  have hsNext_le : sNext ≤ evalRelPV1 (toOracle Gn1) P.solBound (fun _ => c) := Nat.min_le_right _ _
  obtain ⟨Gn2, hext_n2, hsz_n2, hdef_n2⟩ := hdef_fn Gn1 P.cost (consEnv sNext (fun _ => c)) qCost
    (by have h1 := hValidStar.1; have h2 := hmul_le (k + qNext + qCost) (4 * k) (by omega)
        rw [Nat.add_mul, Nat.add_mul] at h2; omega)
    (hcost_q (toOracle Gn1) sNext hsNext_le)
  have hext_n20 := hext_trans hext_n2 hext_n1
  have hsb_n2 := hloc_ext P.solBound (fun _ => c) hext_n20 hValidStar.2.2.1
  have hsb_n1 := hloc_ext P.solBound (fun _ => c) hext_n1 hValidStar.2.2.1
  have hcb_n2 := hloc_ext P.costBound (fun _ => c) hext_n20 hValidStar.2.2.2.1
  have hcs_n2 := hloc_ext P.cost (consEnv sStar (fun _ => c)) hext_n20 hValidStar.2.2.2.2
  have hcost_le_next : P.evalCost (toOracle Gn2) (fun _ => c) sStar ≤
      P.evalCost (toOracle Gn2) (fun _ => c) sNext := by
    obtain ⟨Gc, hVc, heq2⟩ := hcomp_valid Gn2 sNext
      (by rw [← evalRelPV1WithQueries_fst, hsb_n2, ← hsb_n1, evalRelPV1WithQueries_fst]; exact hsNext_le)
      (by rw [hsb_n2]; intro q hq; exact (hq_ext hext_n20 (hValidStar.2.2.1 q hq)).2)
      (by rw [hcb_n2]; intro q hq; exact (hq_ext hext_n20 (hValidStar.2.2.2.1 q hq)).2) hdef_n2
    have hmin := hMinStar (P.evalCost (toOracle Gc) (fun _ => c) sNext) sNext Gc hVc rfl
    have heq1 : P.evalCost (toOracle Gn2) (fun _ => c) sStar = vStar := by
      change P.evalCost (toOracle Gn2) (fun _ => c) sStar = Nat.find hnonempty
      rw [← hCostStar]; simp only [RelPV1PLSInstance.evalCost, ← evalRelPV1WithQueries_fst, hcs_n2, hcb_n2]
    omega
  obtain ⟨Gp1, hext_p1, hsz_p1, hdef_p1⟩ := hdef_fn Gn2 P.proj (consEnv sStar (fun _ => c)) qProj
    (by have h1 := hValidStar.1; have h2 := hmul_le (k + qNext + qCost + qProj) (4 * k) (by omega)
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at h2; omega)
    (hproj_q (toOracle GStar) sStar hValidStar.2.1)
  let outVal := P.evalProj (toOracle Gp1) (fun _ => c) sStar
  obtain ⟨Gp2, hext_p2, hdef_sk, hsz_p2⟩ := hclaim1 Gp1
    (by have h1 := hValidStar.1; have h2 := hmul_le (k + qNext + qCost + qProj) (4 * k) (by omega)
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at h2; omega)
    (skolem1QueryKey (fstNat outVal))
  obtain ⟨Gfin, hext_p3, hdef_hz, _⟩ := hclaim1 Gp2
    (by have h1 := hValidStar.1; have h2 := hmul_le (k + qNext + qCost + qProj) (4 * k) (by omega)
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul] at h2; omega)
    (predQueryKey (fstNat (sndNat outVal)))
  have hext_fin_n2 := hext_trans hext_p3 (hext_trans hext_p2 hext_p1)
  have hext_fin_star := hext_trans hext_fin_n2 hext_n20
  have hext_fin_p1 := hext_trans hext_p3 hext_p2
  have hpr_fin : P.evalProj (toOracle Gfin) (fun _ => c) sStar = outVal :=
    congrArg Prod.fst (hloc_ext P.proj (consEnv sStar (fun _ => c)) hext_fin_p1 hdef_p1)
  refine ⟨sStar, Gfin, ?_, ?_, ?_⟩
  · intro α hα
    have hα_ext : ∀ {ar : Nat} (M : RelPV1Func ar) (xs : Fin ar → Nat) {G : S},
        Extends Gfin G → (∀ q ∈ (evalRelPV1WithQueries M (toOracle G) xs).2, QDef G q) →
        evalRelPV1 α M xs = evalRelPV1 (toOracle G) M xs := by
      intro ar M xs G hext hd
      exact congrArg Prod.fst (relPV1_oracle_locality_symm M _ _ xs fun q hq => by
        have h := hq_ext hext (hd q hq); rw [hα q h.2, h.1])
    have hsb_O := hα_ext P.solBound (fun _ => c) hext_fin_star hValidStar.2.2.1
    have hcb_O := hα_ext P.costBound (fun _ => c) hext_fin_star hValidStar.2.2.2.1
    have hcs_O := hα_ext P.cost (consEnv sStar (fun _ => c)) hext_fin_star hValidStar.2.2.2.2
    have hnx_O := hα_ext P.next (consEnv sStar (fun _ => c)) (hext_trans hext_fin_n2 hext_n2) hdef_n1
    have hcn_O := hα_ext P.cost (consEnv sNext (fun _ => c)) hext_fin_n2 hdef_n2
    have hpr_O : P.evalProj α (fun _ => c) sStar = outVal :=
      hα_ext P.proj (consEnv sStar (fun _ => c)) hext_fin_p1 hdef_p1
    have hsb_n1_v : evalRelPV1 (toOracle Gn1) P.solBound (fun _ => c) =
        evalRelPV1 (toOracle GStar) P.solBound (fun _ => c) := congrArg Prod.fst hsb_n1
    refine ⟨⟨by rw [hsb_O]; exact hValidStar.2.1, ?_⟩, by rw [hpr_O, hpr_fin]⟩
    have hnext_O_eq : P.evalNext α (fun _ => c) sStar = sNext := by
      simp only [sNext, RelPV1PLSInstance.evalNext, hnx_O, hsb_O, hsb_n1_v]
    rw [hnext_O_eq]
    have h1 : P.evalCost α (fun _ => c) sStar = P.evalCost (toOracle Gn2) (fun _ => c) sStar := by
      simp only [RelPV1PLSInstance.evalCost, hcs_O, hcb_O, ← evalRelPV1WithQueries_fst, hcs_n2, hcb_n2]
    have h2 : P.evalCost α (fun _ => c) sNext = P.evalCost (toOracle Gn2) (fun _ => c) sNext := by
      simp only [RelPV1PLSInstance.evalCost, hcn_O, hcb_O, ← evalRelPV1WithQueries_fst, hcb_n2]
    rw [h1, h2]; exact hcost_le_next
  · rw [hpr_fin]; exact (hq_ext hext_p3 hdef_sk).2
  · rw [hpr_fin]; exact hdef_hz

/-- **Theorem 8 (`bkt14_thm8_pls_refutation`, Clocked `PLS` Refutation, BKT '14 pp. 12–15):**
For EVERY clocked `RelPV1PLSInstance 1` `P`, EVERY two-oracle `RelPV1Func 2` `f` (with outputs
capped `< a` via `min (f(a, x)) (a - 1)`), and EVERY polynomial bit-length bound `tPoly`, there
exist `c ≥ 1`, a total `FourOracle` `O`, and a local optimum `s` of `P` at `(encodeFourOracle O, c)`
whose projected pair `(a, z) = (fstNat (P.evalProj ... s), sndNat (P.evalProj ... s))` satisfies:
1. If `c ≤ a < 2^(tPoly.eval (bitLen c))`, then `O.sk1 a < O.sk2 a < a²` and
   `min (evalRelPV1 (encodeFourOracle O) f (relVec2 a (O.sk1 a))) (a - 1) =
    min (evalRelPV1 (encodeFourOracle O) f (relVec2 a (O.sk2 a))) (a - 1)`;
2. `¬ IsHOPWitness c O.leq O.pred z`! -/
theorem bkt14_thm8_pls_refutation (P : RelPV1PLSInstance 1) (f : RelPV1Func 2)
    (hf_two : UsesTwoOracleOnly f) (tPoly : PolyBound) :
    ∃ (c : Nat) (O : FourOracle) (s : Nat),
      1 ≤ c ∧
      P.IsLocalOpt (encodeFourOracle O) (fun _ => c) s ∧
      let a := fstNat (P.evalProj (encodeFourOracle O) (fun _ => c) s)
      let z := sndNat (P.evalProj (encodeFourOracle O) (fun _ => c) s)
      (c ≤ a → a < 2 ^ (tPoly.eval (bitLen c)) →
        O.sk1 a < O.sk2 a ∧ O.sk2 a < a * a ∧
        Nat.min (evalRelPV1 (encodeFourOracle O) f (relVec2 a (O.sk1 a))) (a - 1) =
        Nat.min (evalRelPV1 (encodeFourOracle O) f (relVec2 a (O.sk2 a))) (a - 1)) ∧
      ¬ IsHOPWitness c O.leq O.pred z := by
  let fCap : RelPV1Func 2 := relMinFn f (relPredFn (.proj 0))
  have hfCap_eval : ∀ (α : Oracle) (a x : Nat),
      evalRelPV1 α fCap (relVec2 a x) = Nat.min (evalRelPV1 α f (relVec2 a x)) (a - 1) := by
    intro α a x
    simp [fCap, evalRelPV1_relMinFn, evalRelPV1_relPredFn, evalRelPV1_proj, relVec2, vec2]
  let kPoly : PolyBound := plsQuerySumPoly P
  let a2LenPoly : PolyBound := (tPoly.add tPoly).add (PolyBound.const 4)
  let ellPoly : PolyBound := ((relQueryPoly fCap).comp a2LenPoly).add (PolyBound.const 1)
  let L1 : PolyBound := ellPoly.comp PolyBound.id
  let K1 : PolyBound := kPoly.comp PolyBound.id
  let bigPoly : PolyBound :=
    ((PolyBound.const 12).mul (L1.mul L1)).add
      (((PolyBound.const 60).mul (K1.mul L1)).add
        (((PolyBound.const 40).mul L1).add (PolyBound.const 60)))
  obtain ⟨m, _, hm_lt⟩ := exists_poly_lt_two_pow bigPoly 4
  let c : Nat := 2 ^ m
  have hbl_c : bitLen c = m + 1 := bitLen_two_pow m
  let tBound : Nat := 2 ^ (tPoly.eval (bitLen c))
  let ℓ : Nat := ellPoly.eval (bitLen c)
  let k : Nat := kPoly.eval (bitLen c)
  have hℓ_pos : 1 ≤ ℓ := PolyBound.eval_pos ellPoly (bitLen c)
  have hL1_ge : ℓ ≤ L1.eval m := by
    have h1 := PolyBound.le_eval_comp ellPoly PolyBound.id m
    simpa only [L1, ℓ, hbl_c, PolyBound.eval_id] using h1
  have hK1_ge : k ≤ K1.eval m := by
    have h1 := PolyBound.le_eval_comp kPoly PolyBound.id m
    simpa only [K1, k, hbl_c, PolyBound.eval_id] using h1
  have hbig_ge : 12 * ℓ * ℓ + 60 * (k * ℓ) + 40 * ℓ + 60 ≤ bigPoly.eval m := by
    have h1 : 12 * ℓ * ℓ ≤ ((PolyBound.const 12).mul (L1.mul L1)).eval m := by
      rw [PolyBound.eval_mul, PolyBound.eval_mul, PolyBound.eval_const]
      have := Nat.mul_le_mul (by omega : 12 ≤ 12 + 1) (Nat.mul_le_mul hL1_ge hL1_ge); linarith only [this]
    have h2 : 60 * (k * ℓ) ≤ ((PolyBound.const 60).mul (K1.mul L1)).eval m := by
      rw [PolyBound.eval_mul, PolyBound.eval_mul, PolyBound.eval_const]
      exact Nat.mul_le_mul (by omega : 60 ≤ 60 + 1) (Nat.mul_le_mul hK1_ge hL1_ge)
    have h3 : 40 * ℓ ≤ ((PolyBound.const 40).mul L1).eval m := by
      rw [PolyBound.eval_mul, PolyBound.eval_const]; exact Nat.mul_le_mul (by omega : 40 ≤ 40 + 1) hL1_ge
    have h4 : 60 ≤ (PolyBound.const 60).eval m := by simp [PolyBound.eval_const]
    have ha1 := PolyBound.le_eval_add ((PolyBound.const 40).mul L1) (PolyBound.const 60) m
    have ha2 := PolyBound.le_eval_add ((PolyBound.const 60).mul (K1.mul L1))
      (((PolyBound.const 40).mul L1).add (PolyBound.const 60)) m
    have ha3 := PolyBound.le_eval_add ((PolyBound.const 12).mul (L1.mul L1))
      (((PolyBound.const 60).mul (K1.mul L1)).add (((PolyBound.const 40).mul L1).add (PolyBound.const 60))) m
    change _ ≤ (((PolyBound.const 12).mul (L1.mul L1)).add _).eval m; omega
  have hc_gt_12l2 : 12 * ℓ * ℓ < c := by omega
  have hc_budget : 4 * k * (4 * ℓ) + 3 * (4 * ℓ) < c / 3 := by
    have h1 : 4 * k * (4 * ℓ) = 16 * (k * ℓ) := by ring
    omega
  have hf_q : ∀ (H : HOPPartialStruct c) (a x : Nat), c ≤ a → a < tBound → x < a * a →
      (evalRelPV1WithQueries fCap H.toOracle (relVec2 a x)).2.length ≤ ℓ := by
    intro H a x _ ha_hi hx_lt
    have hbl_a : bitLen a ≤ tPoly.eval (bitLen c) := bitLen_le_iff_lt_two_pow.mpr ha_hi
    have hbl_x : bitLen x ≤ 2 * tPoly.eval (bitLen c) := by
      have ha2 : a * a < 2 ^ (tPoly.eval (bitLen c)) * 2 ^ (tPoly.eval (bitLen c)) :=
        Nat.mul_lt_mul'' ha_hi ha_hi
      have hpow : 2 ^ (tPoly.eval (bitLen c)) * 2 ^ (tPoly.eval (bitLen c)) =
          2 ^ (2 * tPoly.eval (bitLen c)) := by rw [← Nat.pow_add]; congr 1; omega
      exact bitLen_le_iff_lt_two_pow.mpr (by omega)
    have hmax_le : max (bitLen a) (bitLen x) ≤ a2LenPoly.eval (bitLen c) := by
      have h1 := PolyBound.le_eval_add tPoly tPoly (bitLen c)
      have h2 := PolyBound.le_eval_add (tPoly.add tPoly) (PolyBound.const 4) (bitLen c)
      change max (bitLen a) (bitLen x) ≤ ((tPoly.add tPoly).add (PolyBound.const 4)).eval (bitLen c)
      omega
    have hq1 := Nat.le_trans (relPV1_query_count_bound H.toOracle fCap (relVec2 a x))
      (PolyBound.eval_mono (relQueryPoly fCap) (maxBitLen_relVec2 a x))
    have hq2 := PolyBound.eval_mono (relQueryPoly fCap) hmax_le
    have hq3 := PolyBound.le_eval_comp (relQueryPoly fCap) a2LenPoly (bitLen c)
    have hq4 := PolyBound.le_eval_add ((relQueryPoly fCap).comp a2LenPoly) (PolyBound.const 1) (bitLen c)
    change (evalRelPV1WithQueries fCap H.toOracle (relVec2 a x)).2.length ≤
      (((relQueryPoly fCap).comp a2LenPoly).add (PolyBound.const 1)).eval (bitLen c)
    omega
  have hf_rng : ∀ (H : HOPPartialStruct c) (a x : Nat), c ≤ a → a < tBound → x < a * a →
      evalRelPV1 H.toOracle fCap (relVec2 a x) < a := fun H a x ha_lo _ _ => by
    rw [hfCap_eval]
    have hc1 : 1 ≤ c := Nat.one_le_two_pow
    exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
  let G0 : GoodPartialStructIWPHP c tBound fCap :=
    ⟨⟨[], List.nodup_nil, fun _ h => nomatch h⟩, [], List.nodup_nil, fun _ h => nomatch h⟩
  obtain ⟨sStar, Gfin, hOptAll, hdef_sk, hdef_hz⟩ := bkt14_generic_pls_local_opt
    (stepCost := 4 * ℓ) P GoodPartialStructIWPHP.size GoodPartialStructIWPHP.toOracle
    GoodPartialStructIWPHP.Extends FourQueryDefined G0 rfl
    goodIWPHP_extends_refl goodIWPHP_extends_trans fourQuery_answer_extends
    (fun G hG q => bkt14_thm8_claim1_any_query G hℓ_pos hc_gt_12l2 hG hf_q hf_rng q)
    (fun G qs hqs => by
      obtain ⟨G', hsz, hpres⟩ := bkt14_thm8_claim2_compress G hℓ_pos
        (fun a x ha1 ha2 hx => hf_q G.hop a x ha1 ha2 hx) qs hqs
      have hmul : qs.length * (4 * ℓ) = 4 * qs.length * ℓ := by ring
      exact ⟨G', by omega, hpres⟩)
    k (plsQuerySumPoly_ge P (bitLen c)) hc_budget
  let O := Gfin.toTotalFourOracle
  obtain ⟨hoptO, hprO⟩ := hOptAll (encodeFourOracle O) (fun q hq => goodIWPHP_toTotalFourOracle_agrees Gfin hq)
  refine ⟨c, O, sStar, Nat.one_le_two_pow, hoptO, ?_, ?_⟩
  · rw [hprO]
    intro ha_lo ha_hi
    set aOut := fstNat (P.evalProj Gfin.toOracle (fun _ => c) sStar)
    have hmod2 : (4 * aOut + 2) % 4 = 2 := by omega
    have hdiv2 : (4 * aOut + 2) / 4 = aOut := by omega
    simp only [FourQueryDefined, skolem1QueryKey, hmod2, hdiv2] at hdef_sk
    obtain ⟨⟨x₁, x₂⟩, hlk⟩ := hdef_sk ⟨ha_lo, ha_hi⟩
    obtain ⟨_, _, hx12, hx2, hd1, hd2, heq_cap⟩ :=
      Gfin.skolem_valid (aOut, x₁, x₂) (assocLookup_eq_some_mem hlk)
    have hsk1_O : O.sk1 aOut = x₁ := by simp [O, GoodPartialStructIWPHP.toTotalFourOracle, hlk]
    have hsk2_O : O.sk2 aOut = x₂ := by simp [O, GoodPartialStructIWPHP.toTotalFourOracle, hlk]
    rw [hsk1_O, hsk2_O]
    refine ⟨hx12, hx2, ?_⟩
    have hextTot := (hopPartialStruct_extendTotal_spec Gfin.hop).1
    have ht1 : evalRelPV1WithQueries fCap Gfin.hop.extendTotal.toOracle (relVec2 aOut x₁) =
        evalRelPV1WithQueries fCap Gfin.hop.toOracle (relVec2 aOut x₁) :=
      relPV1_oracle_locality_symm _ _ _ _ fun q hq => (hopQuery_answer_extends hextTot (hd1 q hq)).1
    have ht2 : evalRelPV1WithQueries fCap Gfin.hop.extendTotal.toOracle (relVec2 aOut x₂) =
        evalRelPV1WithQueries fCap Gfin.hop.toOracle (relVec2 aOut x₂) :=
      relPV1_oracle_locality_symm _ _ _ _ fun q hq => (hopQuery_answer_extends hextTot (hd2 q hq)).1
    have hO_two1 : evalRelPV1 (encodeFourOracle O) f (relVec2 aOut x₁) =
        evalRelPV1 Gfin.hop.extendTotal.toOracle f (relVec2 aOut x₁) :=
      congrArg Prod.fst (evalRelPV1WithQueries_four_eq_two f hf_two O (relVec2 aOut x₁))
    have hO_two2 : evalRelPV1 (encodeFourOracle O) f (relVec2 aOut x₂) =
        evalRelPV1 Gfin.hop.extendTotal.toOracle f (relVec2 aOut x₂) :=
      congrArg Prod.fst (evalRelPV1WithQueries_four_eq_two f hf_two O (relVec2 aOut x₂))
    rw [hO_two1, hO_two2, ← hfCap_eval, ← hfCap_eval,
      ← evalRelPV1WithQueries_fst, ← evalRelPV1WithQueries_fst, ht1, ht2,
      evalRelPV1WithQueries_fst, evalRelPV1WithQueries_fst]
    exact heq_cap
  · rw [hprO]
    apply goodIWPHP_total_no_hopWitness Gfin (sndNat (P.evalProj Gfin.toOracle (fun _ => c) sStar))
    have hmod1 : (4 * fstNat (sndNat (P.evalProj Gfin.toOracle (fun _ => c) sStar)) + 1) % 4 = 1 := by omega
    have hdiv1 : (4 * fstNat (sndNat (P.evalProj Gfin.toOracle (fun _ => c) sStar)) + 1) / 4 =
        fstNat (sndNat (P.evalProj Gfin.toOracle (fun _ => c) sStar)) := by omega
    simpa only [FourQueryDefined, HOPQueryDefined, predQueryKey, hmod1, hdiv1] using hdef_hz

/-- Syntactic `RelPV1Term` querying Skolem oracle `r₁(a)` bounded by `pairNat a a`. -/
def relSk1Term {ctx : Nat} (a : RelPV1Term ctx) : RelPV1Term ctx :=
  relOracleTerm (relPairTerm a a) (relS0Term (relS1Term a))

/-- Syntactic `RelPV1Term` querying Skolem oracle `r₂(a)` bounded by `pairNat a a`. -/
def relSk2Term {ctx : Nat} (a : RelPV1Term ctx) : RelPV1Term ctx :=
  relOracleTerm (relPairTerm a a) (relS1Term (relS1Term a))

/-- Syntactic `Σ₁ᵇ(α)` Skolemized `iWPHP(PV₁(α)) → HOP` disjunction for clocked `f : RelPV1Func 2`
and Parikh term `tTerm : RelPV1Term 1`:
`[∃ a ≤ t(c), c ≤ a ∧ a < t(c) ∧ (r₁(a) < r₂(a) ∧ r₂(a) < pairNat a a → f_cap(a, r₁(a)) ≠ f_cap(a, r₂(a)))]`
disjoined with `hopForm`. -/
def skolemIWPHPDisjHOPForm (f : RelPV1Func 2) (tTerm : RelPV1Term 1) : RelBussForm 1 :=
  let fCap : RelPV1Func 2 := relMinFn f (relPredFn (.proj 0))
  let a : RelPV1Term 2 := .var 0
  let c : RelPV1Term 2 := .var 1
  let r1 : RelPV1Term 2 := relSk1Term a
  let r2 : RelPV1Term 2 := relSk2Term a
  let iwphpBody : RelBussForm 2 :=
    .conj (.le c a)
      (.conj (relLtForm a (weakenRelTerm tTerm))
        (.impl (.conj (relLtForm r1 r2) (relLtForm r2 (relPairTerm a a)))
          (.neg (.eq (.app fCap (relVec2 a r1)) (.app fCap (relVec2 a r2))))))
  .disj (.exB tTerm iwphpBody) hopForm

/-- `skolemIWPHPDisjHOPForm f tTerm` is `Σ₁ᵇ(α)` (`IsRelSigma1b = true`). -/
theorem skolemIWPHPDisjHOPForm_isRelSigma1b (f : RelPV1Func 2) (tTerm : RelPV1Term 1) :
    IsRelSigma1b (skolemIWPHPDisjHOPForm f tTerm) = true := rfl

private theorem mul_self_lt_pairNat (a : Nat) : a * a < pairNat a a := by
  simp only [pairNat, max_self]
  have hlt : a < 2 ^ bitLen a := lt_two_pow_bitLen a
  have hsq : a * a < 2 ^ bitLen a * 2 ^ bitLen a := Nat.mul_lt_mul'' hlt hlt
  have hle : 2 ^ bitLen a * 2 ^ bitLen a ≤ (2 ^ bitLen a + a) * 2 ^ bitLen a + a := by nlinarith
  omega

/-- **Theorem 8 (Syntactic `T¹₂(α) + iWPHP(PV₁(α)) ⊬ HOP`, BKT '14 Theorem 8):**
For EVERY two-oracle clocked `f : RelPV1Func 2` and EVERY Parikh bound term `tTerm : RelPV1Term 1`,
there is NO `T12AlphaProof 1 [] [skolemIWPHPDisjHOPForm f tTerm]`! -/
theorem bkt14_thm8_t12_iwphp_unprovable_hop (f : RelPV1Func 2) (hf_two : UsesTwoOracleOnly f)
    (tTerm : RelPV1Term 1) :
    IsEmpty (T12AlphaProof 1 [] [skolemIWPHPDisjHOPForm f tTerm]) := by
  refine ⟨fun π => ?_⟩
  let ⟨P, hP⟩ := t12Alpha_general_sigma1b_witnessing_relPLS
    (skolemIWPHPDisjHOPForm f tTerm) (skolemIWPHPDisjHOPForm_isRelSigma1b f tTerm) π
  -- Extract a uniform bit-length polynomial for `tTerm` via `relLenPoly tTerm.toFunc`.
  let tPoly : PolyBound := relLenPoly tTerm.toFunc
  -- Build an adapted PLS instance whose `proj` extracts `(a, z)` directly from `P.evalProj`.
  -- `RelWitnessSat` for `.disj (.exB tTerm iwphpBody) hopForm` stores:
  -- `fst w = 0` → `snd w = pairNat a _` (left branch witness `a`);
  -- `fst w ≠ 0` → `snd w = pairNat z _` (right branch witness `z`).
  let projAZ : RelPV1Func 2 :=
    relPairFn (relFstFn (relFstFn P.proj)) (relFstFn (relSndFn P.proj))
  let P' : RelPV1PLSInstance 1 := { P with proj := projAZ }
  obtain ⟨c, O, s, hc1, hopt', hsk_ok, hno_hop⟩ := bkt14_thm8_pls_refutation P' f hf_two tPoly
  have hopt : P.IsLocalOpt (encodeFourOracle O) (fun _ => c) s := hopt'
  have hsat := (hP (encodeFourOracle O) (fun _ => c) s hopt).1
  have hbl_rho : maxBitLen (fun _ : Fin 1 => c) = bitLen c := by
    apply Nat.le_antisymm
    · apply maxBitLen_le; intro i; fin_cases i; exact Nat.le_refl _
    · exact bitLen_le_maxBitLen (fun _ : Fin 1 => c) 0
  have ht_lt : evalRelTerm (encodeFourOracle O) (fun _ => c) tTerm < 2 ^ (tPoly.eval (bitLen c)) := by
    rw [← evalRelPV1_termToFunc (encodeFourOracle O) (fun _ => c) tTerm]
    have h2 := relPV1_poly_bitLen (encodeFourOracle O) tTerm.toFunc (fun _ => c)
    rw [hbl_rho] at h2
    exact Nat.lt_of_lt_of_le (lt_two_pow_bitLen _) (Nat.pow_le_pow_right (by omega) h2)
  have hproj_eq : fstNat (P'.evalProj (encodeFourOracle O) (fun _ => c) s) =
      fstNat (fstNat (P.evalProj (encodeFourOracle O) (fun _ => c) s)) ∧
      sndNat (P'.evalProj (encodeFourOracle O) (fun _ => c) s) =
      fstNat (sndNat (P.evalProj (encodeFourOracle O) (fun _ => c) s)) := by
    simp [P', projAZ, RelPV1PLSInstance.evalProj, evalRelPV1_relPairFn,
      evalRelPV1_relFstFn, evalRelPV1_relSndFn, fstNat_pairNat, sndNat_pairNat]
  rw [hproj_eq.1] at hsk_ok
  rw [hproj_eq.2] at hno_hop
  -- Unpack `RelWitnessSat` for `skolemIWPHPDisjHOPForm = .disj (.exB tTerm iwphpBody) hopForm`.
  have hdisj :
      RelWitnessSat (encodeFourOracle O) (fun _ => c)
        (.exB tTerm
          (.conj (.le (.var 1) (.var 0))
            (.conj (relLtForm (.var 0) (weakenRelTerm tTerm))
              (.impl (.conj (relLtForm (relSk1Term (.var 0)) (relSk2Term (.var 0)))
                  (relLtForm (relSk2Term (.var 0)) (relPairTerm (.var 0) (.var 0))))
                (.neg (.eq (.app (relMinFn f (relPredFn (.proj 0)))
                    (relVec2 (.var 0) (relSk1Term (.var 0))))
                  (.app (relMinFn f (relPredFn (.proj 0)))
                    (relVec2 (.var 0) (relSk2Term (.var 0))))))))))
        (fstNat (P.evalProj (encodeFourOracle O) (fun _ => c) s)) ∨
      RelWitnessSat (encodeFourOracle O) (fun _ => c) hopForm
        (sndNat (P.evalProj (encodeFourOracle O) (fun _ => c) s)) := hsat
  rcases hdisj with hleft | hright
  · -- Left branch witnessed: `a = fstNat (fstNat (P.evalProj ... s))` violates `iWPHP`!
    set a := fstNat (fstNat (P.evalProj (encodeFourOracle O) (fun _ => c) s))
    obtain ⟨_, hbody⟩ := hleft
    have ha_sat := relWitnessSat_sound (encodeFourOracle O) (consEnv a (fun _ => c)) rfl hbody
    have hv1 : consEnv a (fun _ : Fin 1 => c) 1 = c := rfl
    simp only [RelSat, relLtForm, evalRelTerm_succ, evalRelTerm_weaken, weakenRelTerm,
      evalRelTerm_pair, relSk1Term, relSk2Term, evalRelTerm_oracle, evalRelTerm_s0, evalRelTerm_s1,
      evalRelTerm, consEnv_zero, hv1] at ha_sat
    have ha_lo : c ≤ a := ha_sat.1
    have ha_hi_term : a < evalRelTerm (encodeFourOracle O) (fun _ => c) tTerm := by
      have := ha_sat.2.1; omega
    obtain ⟨hx12, hx2, heq_cap⟩ := hsk_ok ha_lo (Nat.lt_trans ha_hi_term ht_lt)
    have h4a2 : 2 * (2 * a + 1) = skolem1QueryKey a := by simp [skolem1QueryKey]; omega
    have h4a3 : 2 * (2 * a + 1) + 1 = skolem2QueryKey a := by simp [skolem2QueryKey]; omega
    have hsk1_eq : Nat.min (encodeFourOracle O (2 * (2 * a + 1))) (pairNat a a) = O.sk1 a := by
      rw [h4a2, encodeFourOracle_sk1]
      exact Nat.min_eq_left (Nat.le_of_lt (Nat.lt_trans hx12 (Nat.lt_trans hx2 (mul_self_lt_pairNat a))))
    have hsk2_eq : Nat.min (encodeFourOracle O (2 * (2 * a + 1) + 1)) (pairNat a a) = O.sk2 a := by
      rw [h4a3, encodeFourOracle_sk2]
      exact Nat.min_eq_left (Nat.le_of_lt (Nat.lt_trans hx2 (mul_self_lt_pairNat a)))
    have harg1 : (fun i : Fin 2 => evalRelTerm (encodeFourOracle O) (consEnv a (fun _ : Fin 1 => c))
        (relVec2 (.var 0) (relOracleTerm (relPairTerm (.var 0) (.var 0)) (relS0Term (relS1Term (.var 0)))) i)) =
        relVec2 a (O.sk1 a) := by
      funext i; fin_cases i
      · simp [relVec2, vec2, evalRelTerm, consEnv_zero]
      · simp [relVec2, vec2, evalRelTerm_oracle, evalRelTerm_s0, evalRelTerm_s1,
          evalRelTerm_pair, evalRelTerm, consEnv_zero, hsk1_eq]
    have harg2 : (fun i : Fin 2 => evalRelTerm (encodeFourOracle O) (consEnv a (fun _ : Fin 1 => c))
        (relVec2 (.var 0) (relOracleTerm (relPairTerm (.var 0) (.var 0)) (relS1Term (relS1Term (.var 0)))) i)) =
        relVec2 a (O.sk2 a) := by
      funext i; fin_cases i
      · simp [relVec2, vec2, evalRelTerm, consEnv_zero]
      · simp [relVec2, vec2, evalRelTerm_oracle, evalRelTerm_s1,
          evalRelTerm_pair, evalRelTerm, consEnv_zero, hsk2_eq]
    have hne_cap := ha_sat.2.2 ⟨by rw [hsk1_eq, hsk2_eq]; omega,
      by rw [hsk2_eq]; exact Nat.lt_trans hx2 (mul_self_lt_pairNat a)⟩
    have hfn : ∀ x, evalRelPV1 (encodeFourOracle O) (relMinFn f (relPredFn (.proj 0))) (relVec2 a x) =
        Nat.min (evalRelPV1 (encodeFourOracle O) f (relVec2 a x)) (a - 1) := fun x => by
      simp [evalRelPV1_relMinFn, evalRelPV1_relPredFn, evalRelPV1_proj, relVec2, vec2]
    rw [harg1, harg2, hfn, hfn] at hne_cap; exact hne_cap heq_cap
  · -- Right branch witnessed: `z = fstNat (sndNat (P.evalProj ... s))` witnesses `hopForm`!
    set z := fstNat (sndNat (P.evalProj (encodeFourOracle O) (fun _ => c) s))
    have hsat_z2 : RelSat (encodeTwoOracle O.toTwoOracle) (consEnv z (fun _ => c)) hopBody := by
      have hsat_z := relWitnessSat_sound (encodeFourOracle O) (consEnv z (fun _ => c)) rfl hright.2
      simp only [hopBody, relLtForm, relLeqOrderForm, relStrictOrderForm, RelSat,
        evalRelTerm_relLeqTerm, evalRelTerm_relPredTermQ, encodeFourOracle_leq,
        encodeFourOracle_pred, encodeTwoOracle_leq, encodeTwoOracle_pred,
        evalRelTerm_succ, evalRelTerm_zero, evalRelTerm_one, evalRelTerm_fst, evalRelTerm_snd,
        evalRelTerm, consEnv_zero] at hsat_z ⊢
      exact hsat_z
    have hv1 : consEnv z (fun _ : Fin 1 => c) 1 = c := rfl
    have hleq : ∀ u v, Nat.min (encodeTwoOracle O.toTwoOracle (leqQueryKey u v)) 1 = 1 ↔
        O.leq u v = true := fun u v => by
      simp only [encodeTwoOracle_leq]; cases O.leq u v <;> simp
    have hnot : ∀ b : Bool, (¬ b = true) ↔ b = false := fun b => by cases b <;> simp
    simp only [hopBody, relLtForm, relLeqOrderForm, relStrictOrderForm, RelSat,
      evalRelTerm_relLeqTerm, evalRelTerm_relPredTermQ, encodeTwoOracle_pred,
      evalRelTerm_succ, evalRelTerm_zero, evalRelTerm_one,
      evalRelTerm_fst, evalRelTerm_snd, evalRelTerm, consEnv_zero, hv1,
      hleq, hnot] at hsat_z2
    rcases hsat_z2 with hc0 | h1 | h2 | h3 | h4 | h5 | h6
    · omega
    · exact hno_hop (Or.inl ⟨by omega, h1.2⟩)
    · exact hno_hop (Or.inr (Or.inl ⟨by omega, by omega, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩))
    · exact hno_hop (Or.inr (Or.inr (Or.inl
        ⟨by omega, by omega, by omega, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2⟩)))
    · exact hno_hop (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, h4.2.2⟩))))
    · apply hno_hop; right; right; right; right; left
      refine ⟨by omega, ?_⟩
      by_cases hlt : O.pred (fstNat z) < c
      · have hm : (O.pred (fstNat z)).min c = O.pred (fstNat z) := Nat.min_eq_left (Nat.le_of_lt hlt)
        rw [hm] at h5; exact h5.2
      · exact Or.inl (by omega)
    · by_cases hlt : O.pred (fstNat z) < c
      · have hm : (O.pred (fstNat z)).min c = O.pred (fstNat z) := Nat.min_eq_left (Nat.le_of_lt hlt)
        rw [hm] at h6
        exact hno_hop (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨by omega, by omega, h6.2.2.1.1, h6.2.2.1.2, h6.2.2.2.1, h6.2.2.2.2⟩)))))
      · exact hno_hop (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inl (by omega)⟩)))))

/-- **Corollary 9 (BKT '14, `∀Σ₁ᵇ(α)` Separation of `T¹₂(α) + iWPHP(PV₁(α))` from `T²₂(α)` and `APC₂(α)`):**
Combines `bkt14_thm8_t12_iwphp_unprovable_hop` with `bkt14_prop4_relT22_proves_hop` (`T²₂(α) ⊢ HOP`)
and `bkt14_prop4_apc2_hop_via_dwphp` (`APC₂(α) ⊢ HOP` via `DWPHPCoveringPrinciple`). -/
theorem bkt14_cor9_t12_iwphp_vs_t22_apc2 :
    (∀ (f : RelPV1Func 2), UsesTwoOracleOnly f → ∀ (tTerm : RelPV1Term 1),
      IsEmpty (T12AlphaProof 1 [] [skolemIWPHPDisjHOPForm f tTerm])) ∧
    RelT22Proof 1 [relTransOnForm, relAntisymOnForm, relPredStrictOnForm] [] ∧
    (∀ (_ : PNP.ProbabilisticBoundedArithmeticAPX1.DWPHPCoveringPrinciple)
      {c : Nat}, 0 < c → ∀ (leq : Nat → Nat → Bool) (h : Nat → Nat),
      ¬ IsHOPViolation c leq h) :=
  ⟨bkt14_thm8_t12_iwphp_unprovable_hop, bkt14_prop4_relT22_proves_hop,
    fun D _ hc leq h => bkt14_prop4_apc2_hop_via_dwphp D hc leq h⟩

/-! ## Section 4: `Theorem 10` (`T¹₂(α) + WRAM(PV₁(α)) ⊬ HOP`) & Sharp Threshold Guards -/

/-- Iterated base-2 logarithm `log*(n)`: `0` for `n ≤ 1`, and `1 + log*(⌊log₂ n⌋)` for `n ≥ 2`. -/
def logStar : Nat → Nat
  | n =>
      if _ : n ≤ 1 then 0
      else 1 + logStar (Nat.log 2 n)
termination_by n => n
decreasing_by
  exact Nat.log_lt_self 2 (by omega)

/-- Exact evaluations of `logStar` at key thresholds (`log*(2)=1, log*(4)=2, log*(16)=3, log*(2^64)=4`). -/
theorem logStar_key_values :
    logStar 2 = 1 ∧ logStar 4 = 2 ∧ logStar 16 = 3 ∧ logStar (2 ^ 64) = 4 := by
  have h1 : logStar 1 = 0 := by rw [logStar]; simp
  have h2 : logStar 2 = 1 := by
    rw [logStar]; simp only [show ¬ (2 ≤ 1) by omega, ↓reduceDIte]
    have : Nat.log 2 2 = 1 := by decide
    rw [this, h1]
  have h4 : logStar 4 = 2 := by
    rw [logStar]; simp only [show ¬ (4 ≤ 1) by omega, ↓reduceDIte]
    have : Nat.log 2 4 = 2 := by decide
    rw [this, h2]
  have h6 : logStar 6 = 2 := by
    rw [logStar]; simp only [show ¬ (6 ≤ 1) by omega, ↓reduceDIte]
    have : Nat.log 2 6 = 2 := by decide
    rw [this, h2]
  have h16 : logStar 16 = 3 := by
    rw [logStar]; simp only [show ¬ (16 ≤ 1) by omega, ↓reduceDIte]
    have : Nat.log 2 16 = 4 := by decide
    rw [this, h4]
  have h64 : logStar 64 = 3 := by
    rw [logStar]; simp only [show ¬ (64 ≤ 1) by omega, ↓reduceDIte]
    have : Nat.log 2 64 = 6 := by decide
    rw [this, h6]
  have h2_64 : logStar (2 ^ 64) = 4 := by
    rw [logStar]
    have hgt : ¬ (2 ^ 64 ≤ 1) := by decide
    simp only [hgt, ↓reduceDIte, Nat.log_pow (by omega : 1 < 2)]
    rw [h64]
  exact ⟨h2, h4, h16, h2_64⟩

/-- Monotonicity of `logStar`. -/
theorem logStar_mono : ∀ {a b : Nat}, a ≤ b → logStar a ≤ logStar b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
      intro b hab
      conv_lhs => rw [logStar]
      split_ifs with ha
      · exact Nat.zero_le _
      · conv_rhs => rw [logStar]
        split_ifs with hb
        · omega
        · have hlog : Nat.log 2 a ≤ Nat.log 2 b := Nat.log_mono_right hab
          have hlt : Nat.log 2 a < a := Nat.log_lt_self 2 (by omega)
          have := ih (Nat.log 2 a) hlt hlog
          omega

/-- Lower bound `2 ^ (bitLen n - 1) ≤ n` for every nonzero `n`. -/
private theorem two_pow_bitLen_sub_one_le : ∀ {n : Nat}, n ≠ 0 → 2 ^ (bitLen n - 1) ≤ n := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ihn =>
      intro hn
      by_cases h1 : n = 1
      · subst h1; simp [bitLen_one]
      · have hdiv_ne : n / 2 ≠ 0 := by omega
        have hrec := ihn (n / 2) (by omega) hdiv_ne
        rw [bitLen_pos hn]
        have hbl_div : 1 ≤ bitLen (n / 2) := by rw [bitLen_pos hdiv_ne]; omega
        have hexp : bitLen (n / 2) + 1 - 1 = (bitLen (n / 2) - 1) + 1 := by omega
        rw [hexp, Nat.pow_succ]; omega

/-- Integer floor of the cube root `⌊c^{1/3}⌋` computed constructively. -/
def cubeRootFloor (c : Nat) : Nat :=
  ((List.range (c + 1)).filter (fun d => decide (d * d * d ≤ c))).getLastD 0

/-- Exact specification of `cubeRootFloor`: `d³ ≤ c < (d + 1)³`. -/
theorem cubeRootFloor_spec (c : Nat) :
    cubeRootFloor c * cubeRootFloor c * cubeRootFloor c ≤ c ∧
    c < (cubeRootFloor c + 1) * (cubeRootFloor c + 1) * (cubeRootFloor c + 1) := by
  let L := (List.range (c + 1)).filter (fun d => decide (d * d * d ≤ c))
  have h0_mem : 0 ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.zero_lt_succ c), by simp⟩
  have hL_ne : L ≠ [] := List.ne_nil_of_mem h0_mem
  have hlast_eq : cubeRootFloor c = L.getLast hL_ne := by
    have hgen : ∀ (M : List Nat) (d : Nat) (hM : M ≠ []), M.getLastD d = M.getLast hM := by
      intro M; induction M with
      | nil => intro _ h; exact absurd rfl h
      | cons a as ih =>
          intro d _; cases as with
          | nil => rfl
          | cons b bs =>
              rw [List.getLastD_cons, List.getLast_cons (List.cons_ne_nil b bs)]
              exact ih a (List.cons_ne_nil b bs)
    exact hgen L 0 hL_ne
  have hlast_mem : L.getLast hL_ne ∈ L := List.getLast_mem hL_ne
  have hle : cubeRootFloor c * cubeRootFloor c * cubeRootFloor c ≤ c := by
    rw [hlast_eq]
    exact of_decide_eq_true (List.mem_filter.mp hlast_mem).2
  refine ⟨hle, ?_⟩
  by_contra hge
  have hnext_le : (cubeRootFloor c + 1) * (cubeRootFloor c + 1) * (cubeRootFloor c + 1) ≤ c := by
    omega
  have hnext_lt : cubeRootFloor c + 1 < c + 1 := by nlinarith
  have hnext_mem : cubeRootFloor c + 1 ∈ L :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hnext_lt, decide_eq_true hnext_le⟩
  -- Since `L` is strictly sorted (filter of `List.range`), every member of `L` is `≤ L.getLast`.
  have hsorted : L.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
  have hle_last : ∀ (M : List Nat) (hM : M ≠ []), M.Pairwise (· < ·) →
      ∀ x ∈ M, x ≤ M.getLast hM := by
    intro M
    induction M with
    | nil => intro hM _ _ _; exact absurd rfl hM
    | cons u us ih =>
        intro _ hp x hx
        cases us with
        | nil =>
            simp only [List.getLast_singleton]
            rcases List.mem_cons.mp hx with rfl | hm
            · exact Nat.le_refl _
            · cases hm
        | cons v vs =>
            rw [List.getLast_cons (List.cons_ne_nil v vs)]
            obtain ⟨hu_lt, hvs_p⟩ := List.pairwise_cons.mp hp
            rcases List.mem_cons.mp hx with rfl | hm
            · have hv_le := ih (List.cons_ne_nil v vs) hvs_p v List.mem_cons_self
              have huv := hu_lt v List.mem_cons_self
              omega
            · exact ih (List.cons_ne_nil v vs) hvs_p x hm
  have hcontra := hle_last L hL_ne hsorted (cubeRootFloor c + 1) hnext_mem
  rw [← hlast_eq] at hcontra
  omega

/-- **Theorem 10 Stage-Budget Negative Control (`bkt14_thm10_wram_c110_stage_overflow_negctrl`):**
At `ℓ = 3, c = 110` (`110 > 12 * 3² = 108` satisfies Theorem 8's threshold!), `d = ⌊110^{1/3}⌋ = 4`,
`2 * ℓ * C(d, 2) = 36`, and starting from `|P| = 35 < 110 / 3 = 36`, `|P| + 2 * ℓ * C(d, 2) = 71 ≥ 55 = 110 / 2`,
showing `c > 12 ℓ²` is insufficient for `WRAM`'s `2 ℓ C(d, 2)` stage budget. -/
theorem bkt14_thm10_wram_c110_stage_overflow_negctrl :
    let c := 110
    let ell := 3
    let d := cubeRootFloor c
    let pSize := 35
    c > 12 * ell * ell ∧ d = 4 ∧ pSize < c / 3 ∧
    ¬ (pSize + 2 * ell * (d * (d - 1) / 2) < c / 2) := by
  have hd : cubeRootFloor 110 = 4 := by
    have h := cubeRootFloor_spec 110
    have h1 : cubeRootFloor 110 < 5 := by nlinarith
    have h2 : 4 ≤ cubeRootFloor 110 := by nlinarith
    omega
  dsimp only
  rw [hd]; decide

/-- **Theorem 10 Sufficient Stage-Budget Threshold (`bkt14_thm10_wram_216_ell_cubed_sufficient`):**
Whenever `c > 216 * ℓ³` (`ℓ ≥ 1`), setting `d = ⌊c^{1/3}⌋` guarantees
`2 * ℓ * (d * (d - 1) / 2) < c / 6` (and hence `|P| + 2 ℓ C(d, 2) < c / 2` for every `|P| < c / 3`). -/
theorem bkt14_thm10_wram_216_ell_cubed_sufficient {c ℓ : Nat} (hℓ : 1 ≤ ℓ)
    (hc : 216 * ℓ * ℓ * ℓ < c) :
    let d := cubeRootFloor c
    2 * ℓ * (d * (d - 1) / 2) < c / 6 := by
  dsimp only
  set d := cubeRootFloor c
  have hspec : d * d * d ≤ c ∧ c < (d + 1) * (d + 1) * (d + 1) := cubeRootFloor_spec c
  have hd_ge : 6 * ℓ ≤ d := by
    by_contra hlt
    have hle : d + 1 ≤ 6 * ℓ := by omega
    have hcub := Nat.mul_le_mul (Nat.mul_le_mul hle hle) hle
    have h216 : (6 * ℓ) * (6 * ℓ) * (6 * ℓ) = 216 * ℓ * ℓ * ℓ := by ring
    omega
  have hmul : 6 * (2 * ℓ * (d * (d - 1) / 2)) ≤ 6 * ℓ * (d * (d - 1)) := by
    have : 6 * (2 * ℓ * (d * (d - 1) / 2)) = 6 * ℓ * (2 * (d * (d - 1) / 2)) := by ring
    rw [this]; exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ 2)
  have hlt_c : 6 * ℓ * (d * (d - 1)) + 6 ≤ d * d * d := by
    have hd6 : 6 ≤ d := by omega
    have h1 := Nat.mul_le_mul_right (d * (d - 1)) hd_ge
    have h2 : d * (d * (d - 1)) + d * d = d * d * d := by
      cases d with | zero => omega | succ k => simp only [Nat.add_sub_cancel]; ring
    have h3 : 6 ≤ d * d := by nlinarith only [hd6]
    omega
  omega

/-- **Theorem 10 Small-`a` Negative Control & `|a| ≥ 4` Threshold (`bkt14_thm10_wram_a2_threshold`):**
At `a = 2` (`|a| = 2, log*(2) = 1`), `(|a| / 2)^{log*(a)} = 1 < 2 = |a|`, whereas for EVERY `a`
with `4 ≤ bitLen a` and `2 ≤ logStar a`, `bitLen a ≤ (bitLen a / 2) ^ (logStar a)`. -/
theorem bkt14_thm10_wram_a2_threshold :
    (bitLen 2 / 2) ^ (logStar 2) < bitLen 2 ∧
    ∀ a : Nat, 4 ≤ bitLen a → 2 ≤ logStar a → bitLen a ≤ (bitLen a / 2) ^ (logStar a) := by
  constructor
  · rw [logStar_key_values.1]
    have hbl2 : bitLen 2 = 2 := by simpa using bitLen_two_pow 1
    rw [hbl2]; omega
  · intro a h4 hls
    by_cases h4eq : bitLen a = 4
    · rw [h4eq]
      have hpow : (4 / 2) ^ 2 ≤ (4 / 2) ^ (logStar a) := Nat.pow_le_pow_right (by omega) hls
      exact Nat.le_trans (by decide) hpow
    · by_cases h5eq : bitLen a = 5
      · have ha_ne : a ≠ 0 := fun h => by subst h; simp at h5eq
        have ha_ge16 : 16 ≤ a := by
          have := two_pow_bitLen_sub_one_le ha_ne; rw [h5eq] at this; exact this
        have hls3 : 3 ≤ logStar a := by
          have := logStar_mono ha_ge16; rw [logStar_key_values.2.2.1] at this; exact this
        rw [h5eq]
        have hpow : (5 / 2) ^ 3 ≤ (5 / 2) ^ (logStar a) := Nat.pow_le_pow_right (by omega) hls3
        exact Nat.le_trans (by decide) hpow
      · have hq3 : 3 ≤ bitLen a / 2 := by omega
        have hsq : bitLen a ≤ (bitLen a / 2) ^ 2 := by
          have h1 : bitLen a ≤ 2 * (bitLen a / 2) + 1 := by omega
          have h2 : 2 * (bitLen a / 2) + 1 ≤ (bitLen a / 2) * (bitLen a / 2) := by
            have := Nat.mul_le_mul_right (bitLen a / 2) hq3; omega
          have h3 : (bitLen a / 2) ^ 2 = (bitLen a / 2) * (bitLen a / 2) := by ring
          omega
        exact Nat.le_trans hsq (Nat.pow_le_pow_right (by omega) hls)

/-- **Theorem 10 Parikh-Degree `log*(c) ≥ 2 D` Negative Control & Sufficient Guard
(`bkt14_thm10_wram_logstar_2D_guard`):**
1. Counterexample at `D = 3, |c| = 64, log*(a) = 4, |a| = |c|³`: `(|c| / 6)^4 = 10000 < 262144 = |a|`
   (and exact rational `(64/6)^4 < 64^3`, i.e., `64^4 < 6^4 * 64^3`).
2. Sufficient guard: whenever `D ≥ 1`, `log*(c) ≥ 2 D`, and `|a| ≤ |c|^D`:
   - For `|c| ≥ 37`: exact rational domination `6^(2 D) * |a| ≤ |c|^(2 D)`;
   - For `|c| ≥ 42`: integer-floor domination `|a| ≤ (|c| / 6)^(log*(c))`! -/
theorem bkt14_thm10_wram_logstar_2D_guard :
    ((64 / 6) ^ 4 < 64 ^ 3 ∧ 64 ^ 4 < 6 ^ 4 * 64 ^ 3) ∧
    (∀ (D bc ba : Nat), 1 ≤ D → 37 ≤ bc → ba ≤ bc ^ D → 6 ^ (2 * D) * ba ≤ bc ^ (2 * D)) ∧
    (∀ (D c a : Nat), 1 ≤ D → 42 ≤ bitLen c → 2 * D ≤ logStar c → bitLen a ≤ (bitLen c) ^ D →
      bitLen a ≤ (bitLen c / 6) ^ (logStar c)) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro D bc ba _ hbc hba
    have hstep : 36 * bc ≤ bc * bc := by nlinarith
    have hpow : ∀ k : Nat, 6 ^ (2 * k) * bc ^ k ≤ bc ^ (2 * k) := by
      intro k; induction k with
      | zero => simp
      | succ k' ih =>
          have h1 : 6 ^ (2 * (k' + 1)) * bc ^ (k' + 1) =
              (6 ^ (2 * k') * bc ^ k') * (36 * bc) := by ring
          have h2 : bc ^ (2 * (k' + 1)) = bc ^ (2 * k') * (bc * bc) := by ring
          rw [h1, h2]
          exact Nat.mul_le_mul ih hstep
    exact Nat.le_trans (Nat.mul_le_mul_left _ hba) (hpow D)
  · intro D c a _ hbc hls hba
    have hsq : bitLen c ≤ (bitLen c / 6) ^ 2 := by
      have hq : 7 ≤ bitLen c / 6 := by omega
      have h1 : bitLen c ≤ 6 * (bitLen c / 6) + 5 := by omega
      have h2 : 6 * (bitLen c / 6) + 5 ≤ (bitLen c / 6) * (bitLen c / 6) := by nlinarith
      have h3 : (bitLen c / 6) ^ 2 = (bitLen c / 6) * (bitLen c / 6) := by ring
      omega
    have hpow1 : (bitLen c) ^ D ≤ ((bitLen c / 6) ^ 2) ^ D := Nat.pow_le_pow_left hsq D
    have hpow2 : ((bitLen c / 6) ^ 2) ^ D = (bitLen c / 6) ^ (2 * D) := by rw [← Nat.pow_mul]
    have hpow3 : (bitLen c / 6) ^ (2 * D) ≤ (bitLen c / 6) ^ (logStar c) :=
      Nat.pow_le_pow_right (by omega) hls
    omega

/-- A subset `S : List Nat` is homogeneous with color `col : Bool` for an edge relation
`E : Nat → Nat → Bool` if every distinct pair `u < v` in `S` has `E u v = col`. -/
def IsHomogeneousSet (E : Nat → Nat → Bool) (S : List Nat) (col : Bool) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u < v → E u v = col

/-- **Constructive Finite Ramsey Theorem (`bkt14_ramsey_homogeneous_subset`):**
For any `r, s ≥ 1`, any `E : Nat → Nat → Bool`, and any duplicate-free list `V : List Nat` with
`2^(r + s - 2) ≤ V.length`, there exists a `Nodup` subset `S ⊆ V` that is either `true`-homogeneous
of size `r` or `false`-homogeneous of size `s`! -/
theorem bkt14_ramsey_homogeneous_subset (E : Nat → Nat → Bool) :
    ∀ (k r s : Nat), r + s = k → 1 ≤ r → 1 ≤ s →
      ∀ (V : List Nat), V.Nodup → 2 ^ (r + s - 2) ≤ V.length →
      (∃ S : List Nat, S.Nodup ∧ (∀ x ∈ S, x ∈ V) ∧ S.length = r ∧ IsHomogeneousSet E S true) ∨
      (∃ S : List Nat, S.Nodup ∧ (∀ x ∈ S, x ∈ V) ∧ S.length = s ∧ IsHomogeneousSet E S false) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro r s hsum hr hs V hV_nd hV_len
      cases V with
      | nil =>
          have hpos : 1 ≤ 2 ^ (r + s - 2) := Nat.one_le_two_pow
          simp at hV_len
      | cons v rest =>
          by_cases hr1 : r = 1
          · left
            refine ⟨[v], List.nodup_singleton v, fun x hx => (List.mem_singleton.mp hx) ▸ List.mem_cons_self,
              by simp [hr1], fun u hu w hw hlt => ?_⟩
            simp only [List.mem_singleton] at hu hw; omega
          · by_cases hs1 : s = 1
            · right
              refine ⟨[v], List.nodup_singleton v, fun x hx => (List.mem_singleton.mp hx) ▸ List.mem_cons_self,
                by simp [hs1], fun u hu w hw hlt => ?_⟩
              simp only [List.mem_singleton] at hu hw; omega
            · obtain ⟨hv_nin, hrest_nd⟩ := List.nodup_cons.mp hV_nd
              let edgeV : Nat → Bool := fun w => if v < w then E v w else E w v
              let V1 := rest.filter (fun w => edgeV w)
              let V0 := rest.filter (fun w => !edgeV w)
              have hpart : V1.length + V0.length = rest.length := bkt14_filter_compl_sum rest edgeV
              have hpow_split : 2 ^ (r + s - 2) = 2 ^ (r + s - 3) + 2 ^ (r + s - 3) := by
                have hge3 : r + s - 2 = (r + s - 3) + 1 := by omega
                rw [hge3, Nat.pow_succ]; ring
              simp only [List.length_cons] at hV_len
              by_cases hV1 : 2 ^ (r + s - 3) ≤ V1.length
              · have heq_exp : (r - 1) + s - 2 = r + s - 3 := by omega
                rcases ih (k - 1) (by omega) (r - 1) s (by omega) (by omega) hs V1
                    (hrest_nd.filter _) (by rw [heq_exp]; exact hV1) with
                    ⟨S, hS_nd, hS_sub, hS_len, hS_hom⟩ | ⟨S, hS_nd, hS_sub, hS_len, hS_hom⟩
                · left
                  have hv_ninS : v ∉ S := fun hm => hv_nin (List.mem_filter.mp (hS_sub v hm)).1
                  refine ⟨v :: S, List.nodup_cons.mpr ⟨hv_ninS, hS_nd⟩, fun x hx => ?_,
                    by simp [hS_len]; omega, fun u hu w hw hlt => ?_⟩
                  · rcases List.mem_cons.mp hx with rfl | hxS
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_filter.mp (hS_sub x hxS)).1
                  · rcases List.mem_cons.mp hu with rfl | huS <;>
                      rcases List.mem_cons.mp hw with rfl | hwS
                    · omega
                    · have he := (List.mem_filter.mp (hS_sub w hwS)).2
                      simpa only [edgeV, hlt, ↓reduceIte] using he
                    · have he := (List.mem_filter.mp (hS_sub u huS)).2
                      have hnl : ¬ (w < u) := by omega
                      simpa only [edgeV, hnl, ↓reduceIte] using he
                    · exact hS_hom u huS w hwS hlt
                · right
                  exact ⟨S, hS_nd, fun x hx => List.mem_cons_of_mem _ (List.mem_filter.mp (hS_sub x hx)).1,
                    hS_len, hS_hom⟩
              · have hV0 : 2 ^ (r + s - 3) ≤ V0.length := by omega
                have heq_exp : r + (s - 1) - 2 = r + s - 3 := by omega
                rcases ih (k - 1) (by omega) r (s - 1) (by omega) hr (by omega) V0
                    (hrest_nd.filter _) (by rw [heq_exp]; exact hV0) with
                    ⟨S, hS_nd, hS_sub, hS_len, hS_hom⟩ | ⟨S, hS_nd, hS_sub, hS_len, hS_hom⟩
                · left
                  exact ⟨S, hS_nd, fun x hx => List.mem_cons_of_mem _ (List.mem_filter.mp (hS_sub x hx)).1,
                    hS_len, hS_hom⟩
                · right
                  have hv_ninS : v ∉ S := fun hm => hv_nin (List.mem_filter.mp (hS_sub v hm)).1
                  refine ⟨v :: S, List.nodup_cons.mpr ⟨hv_ninS, hS_nd⟩, fun x hx => ?_,
                    by simp [hS_len]; omega, fun u hu w hw hlt => ?_⟩
                  · rcases List.mem_cons.mp hx with rfl | hxS
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_filter.mp (hS_sub x hxS)).1
                  · rcases List.mem_cons.mp hu with rfl | huS <;>
                      rcases List.mem_cons.mp hw with rfl | hwS
                    · omega
                    · have he := (List.mem_filter.mp (hS_sub w hwS)).2
                      simp only [edgeV, hlt, ↓reduceIte, Bool.not_eq_true'] at he; exact he
                    · have he := (List.mem_filter.mp (hS_sub u huS)).2
                      have hnl : ¬ (w < u) := by omega
                      simp only [edgeV, hnl, ↓reduceIte, Bool.not_eq_true'] at he; exact he
                    · exact hS_hom u huS w hwS hlt

/-- Corollary (`bkt14_ramsey_bitlen_half`): every graph on `[m]` (`m ≥ 2`) contains a homogeneous
subset `S ⊆ [m]` of size `bitLen m / 2`. -/
theorem bkt14_ramsey_bitlen_half (E : Nat → Nat → Bool) {m : Nat} (hm : 2 ≤ m) :
    ∃ (S : List Nat) (col : Bool),
      S.Nodup ∧ (∀ x ∈ S, x < m) ∧ S.length = bitLen m / 2 ∧ IsHomogeneousSet E S col := by
  have hbl_ge2 : 2 ≤ bitLen m := by
    have h1 : bitLen 2 ≤ bitLen m := bitLen_mono hm
    have h2 : bitLen 2 = 2 := by simpa using bitLen_two_pow 1
    omega
  set r := bitLen m / 2
  have hr1 : 1 ≤ r := by omega
  have hpow : 2 ^ (r + r - 2) ≤ m := by
    have hlow : 2 ^ (bitLen m - 1) ≤ m := two_pow_bitLen_sub_one_le (by omega)
    have hexp_le : r + r - 2 ≤ bitLen m - 1 := by omega
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hexp_le) hlow
  rcases bkt14_ramsey_homogeneous_subset E (r + r) r r rfl hr1 hr1 (List.range m)
      List.nodup_range (by rw [List.length_range]; exact hpow) with
      ⟨S, h1, h2, h3, h4⟩ | ⟨S, h1, h2, h3, h4⟩
  · exact ⟨S, true, h1, fun x hx => List.mem_range.mp (h2 x hx), h3, h4⟩
  · exact ⟨S, false, h1, fun x hx => List.mem_range.mp (h2 x hx), h3, h4⟩

/-- Good partial structure for BKT '14 Theorem 10 (`T¹₂(α) + WRAM(PV₁(α)) ⊬ HOP`):
a linear partial ordering `hop : HOPPartialStruct c` together with a finite map `ramseyMap`
assigning each pair `pairNat a b` (`2 ≤ a < tBound, b < tBound`) a homogeneous subset `S` of
`[min a ⌊c^{1/3}⌋]` of size `bitLen (min a ⌊c^{1/3}⌋) / 2` whose edge queries `E(b, u, v)`
(`u < v ∈ S`) are all defined in `hop`. -/
structure GoodPartialStructWRAM (c tBound : Nat) (E : RelPV1Func 3) where
  -- Underlying linear-chain partial `(≼, h)` structure on `[c]`.
  hop : HOPPartialStruct c
  -- Finite table `pairNat a b ↦ (S, col)` with `S` homogeneous for `E(b, ·, ·)`.
  ramseyMap : List (Nat × (List Nat × Bool))
  -- No duplicate keys `pairNat a b`.
  keys_nodup : (ramseyMap.map Prod.fst).Nodup
  -- Every entry `(key, S, col)` is a valid homogeneous subset whose edge queries are defined in `hop`.
  ramsey_valid : ∀ entry ∈ ramseyMap,
    let a := fstNat entry.1
    let b := sndNat entry.1
    let m := Nat.min a (cubeRootFloor c)
    let S := entry.2.1
    let col := entry.2.2
    2 ≤ a ∧ a < tBound ∧ b < tBound ∧
    S.Nodup ∧ (∀ x ∈ S, x < m) ∧ S.length = bitLen m / 2 ∧
    ∀ u ∈ S, ∀ v ∈ S, u < v →
      (∀ q ∈ (evalRelPV1WithQueries E hop.toOracle (relVec3 b u v)).2, HOPQueryDefined hop q) ∧
      decide (evalRelPV1 hop.toOracle E (relVec3 b u v) ≠ 0) = col

/-- Size `|G| = |P|` of a `GoodPartialStructWRAM`. -/
def GoodPartialStructWRAM.size {c tBound : Nat} {E : RelPV1Func 3}
    (G : GoodPartialStructWRAM c tBound E) : Nat :=
  G.hop.size

/-- Lookup `(S, col)` for `key = pairNat a b` in `G.ramseyMap`. -/
def GoodPartialStructWRAM.lookup {c tBound : Nat} {E : RelPV1Func 3}
    (G : GoodPartialStructWRAM c tBound E) (key : Nat) : Option (List Nat × Bool) :=
  assocLookup key G.ramseyMap

/-- Canonical natural-number encoding of a homogeneous subset `S : List Nat` for oracle `r(a, b)`:
encodes `S` iteratively via `pairNat` (injective on lists via length prefix). -/
def encodeNatList : List Nat → Nat
  | [] => 0
  | x :: xs => pairNat x (encodeNatList xs) + 1

/-- Extension relation `G' extends G` for `GoodPartialStructWRAM`. -/
def GoodPartialStructWRAM.Extends {c tBound : Nat} {E : RelPV1Func 3}
    (G' G : GoodPartialStructWRAM c tBound E) : Prop :=
  G'.hop.Extends G.hop ∧ ∀ key v, G.lookup key = some v → G'.lookup key = some v

/-- Four-oracle completion of `G : GoodPartialStructWRAM c tBound E` (channel 2 = `r(a, b)`). -/
def GoodPartialStructWRAM.toFourOracle {c tBound : Nat} {E : RelPV1Func 3}
    (G : GoodPartialStructWRAM c tBound E) : FourOracle where
  leq := G.hop.toTwoOracle.leq
  pred := G.hop.toTwoOracle.pred
  sk1 key := (G.lookup (pairNat (fstNat key) (sndNat key))).map (fun p => encodeNatList p.1) |>.getD 0
  sk2 _ := 0

/-- Unary `Oracle` encoding of `G.toFourOracle`. -/
def GoodPartialStructWRAM.toOracle {c tBound : Nat} {E : RelPV1Func 3}
    (G : GoodPartialStructWRAM c tBound E) : Oracle :=
  encodeFourOracle G.toFourOracle

/-- Query definedness for `GoodPartialStructWRAM`:
channels `0, 1` via `HOPQueryDefined`; channel `2` (`r(a, b)`) requires
`G.lookup (pairNat a b) = some _` when `2 ≤ a < tBound ∧ b < tBound`; channel `3` is always `0`. -/
def WRAMQueryDefined {c tBound : Nat} {E : RelPV1Func 3}
    (G : GoodPartialStructWRAM c tBound E) (q : Nat) : Prop :=
  match q % 4 with
  | 0 => HOPQueryDefined G.hop q
  | 1 => HOPQueryDefined G.hop q
  | 2 =>
      let k0 := q / 4
      (2 ≤ fstNat k0 ∧ fstNat k0 < tBound ∧ sndNat k0 < tBound) →
        ∃ v, G.lookup (pairNat (fstNat k0) (sndNat k0)) = some v
  | _ => True

/-- Helper: list of all ordered pairs `(u, v)` with `u < v < m` (length `= m * (m - 1) / 2`). -/
private def orderedPairs (m : Nat) : List (Nat × Nat) :=
  (List.range m).flatMap fun v => (List.range v).map fun u => (u, v)

private theorem orderedPairs_mem_iff (m u v : Nat) :
    (u, v) ∈ orderedPairs m ↔ u < v ∧ v < m := by
  simp only [orderedPairs, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨v', hv', u', hu', rfl, rfl⟩; exact ⟨hu', hv'⟩
  · rintro ⟨huv, hvm⟩; exact ⟨v, hvm, u, huv, rfl, rfl⟩

private theorem orderedPairs_length (m : Nat) : (orderedPairs m).length = m * (m - 1) / 2 := by
  induction m with
  | zero => simp [orderedPairs]
  | succ m' ih =>
      simp only [orderedPairs, List.range_succ, List.flatMap_append, List.length_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_map, List.length_range]
      change (orderedPairs m').length + m' = (m' + 1) * m' / 2
      rw [ih, ← Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
      cases m' with
      | zero => rfl
      | succ k => congr 1; simp only [Nat.add_sub_cancel]; ring

/-- **Theorem 10 `Claim 1` (WRAM Homogeneous-Subset Extension, BKT '14 p. 16):**
Covers BOTH `a ≥ ⌊c^{1/3}⌋` AND `a < ⌊c^{1/3}⌋` uniformly via `m := min a ⌊c^{1/3}⌋`!
Under `c > 216 ℓ³` (`ℓ ≥ 1`) and `|G| < c / 3`, extends `G` to `G'` defining `r(a, b)` as a
homogeneous subset `S ⊆ [m]` of size `bitLen m / 2` with restricted size bound
`|G'| ≤ |G| + ℓ * (bitLen m / 2)²`. -/
theorem bkt14_thm10_wram_claim1 {c tBound ℓ a b : Nat} {E : RelPV1Func 3}
    (G : GoodPartialStructWRAM c tBound E)
    (hℓ : 1 ≤ ℓ) (hc : 216 * ℓ * ℓ * ℓ < c) (hG : G.size < c / 3)
    (ha_lo : 2 ≤ a) (ha_hi : a < tBound) (hb_hi : b < tBound)
    (hE_q : ∀ (H : HOPPartialStruct c) (u v : Nat), u < v → v < Nat.min a (cubeRootFloor c) →
      (evalRelPV1WithQueries E H.toOracle (relVec3 b u v)).2.length ≤ ℓ) :
    ∃ G' : GoodPartialStructWRAM c tBound E,
      G'.Extends G ∧ (∃ v, G'.lookup (pairNat a b) = some v) ∧
      G'.size ≤ G.size + ℓ * (bitLen (Nat.min a (cubeRootFloor c)) / 2) *
        (bitLen (Nat.min a (cubeRootFloor c)) / 2) := by
  let key := pairNat a b
  set d0 := cubeRootFloor c
  set m := Nat.min a d0
  have hd0_ge : 6 * ℓ ≤ d0 := by
    have hspec : d0 * d0 * d0 ≤ c ∧ c < (d0 + 1) * (d0 + 1) * (d0 + 1) := cubeRootFloor_spec c
    by_contra hlt
    have hle : d0 + 1 ≤ 6 * ℓ := by omega
    have hcub : (d0 + 1) * (d0 + 1) * (d0 + 1) ≤ (6 * ℓ) * (6 * ℓ) * (6 * ℓ) :=
      Nat.mul_le_mul (Nat.mul_le_mul hle hle) hle
    have h216 : (6 * ℓ) * (6 * ℓ) * (6 * ℓ) = 216 * ℓ * ℓ * ℓ := by ring
    omega
  have hm_ge2 : 2 ≤ m := Nat.le_min.mpr ⟨ha_lo, by omega⟩
  have hm_le_d0 : m ≤ d0 := Nat.min_le_right a d0
  cases hlk : G.lookup key with
  | some v => exact ⟨G, ⟨⟨fun _ h => h, fun _ _ _ h => h, fun _ _ h => h⟩, fun _ _ h => h⟩, ⟨v, hlk⟩, by omega⟩
  | none =>
      let pairs := orderedPairs m
      have hpairs_len : pairs.length = m * (m - 1) / 2 := orderedPairs_length m
      have hstage_budget : 2 * ℓ * pairs.length < c / 6 := by
        have h1 : 2 * ℓ * (d0 * (d0 - 1) / 2) < c / 6 :=
          bkt14_thm10_wram_216_ell_cubed_sufficient hℓ hc
        have h2 : m * (m - 1) / 2 ≤ d0 * (d0 - 1) / 2 :=
          Nat.div_le_div_right (Nat.mul_le_mul hm_le_d0 (Nat.sub_le_sub_right hm_le_d0 1))
        have h3 : 2 * ℓ * pairs.length ≤ 2 * ℓ * (d0 * (d0 - 1) / 2) := by
          rw [hpairs_len]; exact Nat.mul_le_mul_left _ h2
        omega
      -- Potential `Φ(H, prev)`: total count over `(u, v) ∈ pairs` of `q ∈ prev` queried before `h(H.chain[0])`.
      let phi (H : HOPPartialStruct c) (prev : List Nat) : Nat :=
        (pairs.map fun uv =>
          let qs := (evalRelPV1WithQueries E H.toOracle (relVec3 b uv.1 uv.2)).2
          let pref := qs.take (firstIdxOrLen (predQueryKey (H.chain.headD 0)) qs)
          (prev.filter fun q => decide (predQueryKey q ∈ pref)).length).sum
      let maxStages : Nat := ℓ * pairs.length
      let WramStage (i : Nat) : Prop :=
        (∃ G' : GoodPartialStructWRAM c tBound E,
          G'.Extends G ∧ (∃ v, G'.lookup key = some v) ∧
          G'.size ≤ G.size + ℓ * (bitLen m / 2) * (bitLen m / 2)) ∨
        ∃ (H : HOPPartialStruct c) (prev : List Nat),
          hopIsSuffix G.hop H ∧ (∀ p < c, p ∈ H.chain) ∧ H.size = c ∧
          prev.Nodup ∧ prev.length = i ∧ (∀ p ∈ prev, p < c ∧ p ∉ G.hop.chain) ∧
          (∃ h0 : 0 < H.chain.length, H.chain[0] ∉ G.hop.chain ∧ H.chain[0] ∉ prev) ∧
          i ≤ phi H prev
      have hWstage : ∀ i ≤ maxStages + 1, WramStage i := by
        intro i hi
        induction i with
        | zero =>
            right
            let H₀ := G.hop.extendTotal
            have hspec := hopPartialStruct_extendTotal_spec G.hop
            have hc_pos : 0 < c := by
              have : 216 * 1 * 1 * 1 ≤ 216 * ℓ * ℓ * ℓ :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 216 hℓ) hℓ) hℓ
              omega
            obtain ⟨h0, hhead_nin⟩ := hopPartialStruct_extendTotal_head_nin G.hop hG hc_pos
            exact ⟨H₀, [], hopPartialStruct_isSuffixOf_extendTotal G.hop, hspec.2.1, hspec.2.2,
              List.nodup_nil, rfl, fun _ hm => False.elim (List.not_mem_nil hm),
              ⟨h0, hhead_nin, fun hm => False.elim (List.not_mem_nil hm)⟩, Nat.zero_le _⟩
        | succ i' ih =>
            rcases ih (Nat.le_of_succ_le hi) with hdone |
              ⟨H, prev, hsuf, htot, hsz, hprev_nd, hprev_len, hprev_ok,
                ⟨h0, hp0_ninG, hp0_ninPrev⟩, hphi⟩
            · exact Or.inl hdone
            · let p0 := H.chain[0]
              have hhead_p0 : H.chain.headD 0 = p0 := by
                cases hch : H.chain with
                | nil => simp [hch] at h0
                | cons hd tl => simp [p0, hch]
              by_cases hall : ∀ uv ∈ pairs,
                  predQueryKey p0 ∉ (evalRelPV1WithQueries E H.toOracle (relVec3 b uv.1 uv.2)).2
              · -- Case 1: ALL pairs `(u, v)` avoid `h(p0)`, so EVERY edge on `[m]` is defined in `H`!
                let colEdge : Nat → Nat → Bool := fun u v =>
                  decide (evalRelPV1 H.toOracle E (relVec3 b u v) ≠ 0)
                obtain ⟨S, col, hS_nd, hS_lt, hS_len, hS_hom⟩ :=
                  bkt14_ramsey_bitlen_half colEdge hm_ge2
                -- Restrict `H` to `G.hop.chain` plus points touched by edges inside `S`!
                let sPairs := S.flatMap fun u => (S.filter fun v => decide (u < v)).map (fun v => (u, v))
                let sPts := sPairs.flatMap fun uv =>
                  touchedPoints H (evalRelPV1WithQueries E H.toOracle (relVec3 b uv.1 uv.2)).2
                let keep : Nat → Bool := fun p => decide (p ∈ G.hop.chain ∨ p ∈ sPts)
                let H' := H.restrict keep
                have hsuf' : hopIsSuffix G.hop H' :=
                  hopPartialStruct_isSuffixOf_restrict hsuf keep (fun p hp => by simp [keep, hp])
                have hextH : H'.Extends G.hop := hopPartialStruct_extends_of_isSuffixOf hsuf'
                have hkey_nin : key ∉ G.ramseyMap.map Prod.fst :=
                  (assocLookup_eq_none_iff G.ramseyMap key).mp hlk
                have hedge_ok : ∀ u ∈ S, ∀ v ∈ S, u < v →
                    evalRelPV1WithQueries E H'.toOracle (relVec3 b u v) =
                      evalRelPV1WithQueries E H.toOracle (relVec3 b u v) ∧
                    ∀ q ∈ (evalRelPV1WithQueries E H'.toOracle (relVec3 b u v)).2,
                      HOPQueryDefined H' q := fun u hu v hv huv => by
                  have huv_p : (u, v) ∈ pairs := (orderedPairs_mem_iff m u v).mpr ⟨huv, hS_lt v hv⟩
                  have huv_sp : (u, v) ∈ sPairs :=
                    List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr
                      ⟨v, List.mem_filter.mpr ⟨hv, decide_eq_true huv⟩, rfl⟩⟩
                  have hdefH : ∀ q ∈ (evalRelPV1WithQueries E H.toOracle (relVec3 b u v)).2,
                      HOPQueryDefined H q := fun q hq =>
                    (hopQueryDefined_of_total_iff H htot h0 q).mpr (fun hEq => hall (u, v) huv_p (hEq ▸ hq))
                  have hkept : ∀ q ∈ (evalRelPV1WithQueries E H.toOracle (relVec3 b u v)).2,
                      ∀ p ∈ decodeQueryPoints H q, keep p = true := fun q hq p hp => by
                    simp only [keep, decide_eq_true_eq]
                    exact Or.inr (List.mem_flatMap.mpr ⟨(u, v), huv_sp, List.mem_flatMap.mpr ⟨q, hq, hp⟩⟩)
                  have htr : evalRelPV1WithQueries E H'.toOracle (relVec3 b u v) =
                      evalRelPV1WithQueries E H.toOracle (relVec3 b u v) :=
                    relPV1_oracle_locality_symm _ _ _ _ fun q hq =>
                      (hopQuery_answer_restrict H keep (hdefH q hq) (hkept q hq)).1
                  refine ⟨htr, ?_⟩
                  rw [htr]; intro q hq
                  exact (hopQuery_answer_restrict H keep (hdefH q hq) (hkept q hq)).2
                let G' : GoodPartialStructWRAM c tBound E :=
                  { hop := H'
                    ramseyMap := (key, S, col) :: G.ramseyMap
                    keys_nodup := List.nodup_cons.mpr ⟨hkey_nin, G.keys_nodup⟩
                    ramsey_valid := fun entry hmem => by
                      rcases List.mem_cons.mp hmem with rfl | hGmem
                      · simp only [key, fstNat_pairNat, sndNat_pairNat]
                        refine ⟨ha_lo, ha_hi, hb_hi, hS_nd, hS_lt, hS_len, fun u hu v hv huv => ?_⟩
                        obtain ⟨htr, hdef'⟩ := hedge_ok u hu v hv huv
                        refine ⟨hdef', ?_⟩
                        rw [← evalRelPV1WithQueries_fst, htr, evalRelPV1WithQueries_fst]
                        exact hS_hom u hu v hv huv
                      · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := G.ramsey_valid entry hGmem
                        refine ⟨h1, h2, h3, h4, h5, h6, fun u hu v hv huv => ?_⟩
                        obtain ⟨hd, hcol⟩ := h7 u hu v hv huv
                        have htr : evalRelPV1WithQueries E H'.toOracle (relVec3 (sndNat entry.1) u v) =
                            evalRelPV1WithQueries E G.hop.toOracle (relVec3 (sndNat entry.1) u v) :=
                          relPV1_oracle_locality_symm _ _ _ _ fun q hq =>
                            (hopQuery_answer_extends hextH (hd q hq)).1
                        refine ⟨?_, ?_⟩
                        · rw [htr]; intro q hq; exact (hopQuery_answer_extends hextH (hd q hq)).2
                        · rw [← evalRelPV1WithQueries_fst, htr, evalRelPV1WithQueries_fst]; exact hcol }
                left
                refine ⟨G', ⟨hextH, fun k' v' hk' => ?_⟩,
                  ⟨(S, col), by simp [GoodPartialStructWRAM.lookup, G', assocLookup]⟩, ?_⟩
                · have hne : key ≠ k' := fun h => by subst h; rw [hlk] at hk'; cases hk'
                  simp only [GoodPartialStructWRAM.lookup, G', assocLookup, hne, ↓reduceIte]; exact hk'
                · -- Size bound: `|sPairs| ≤ |S| * (|S| - 1) / 2` (ordered pairs of `S`) ⇒ `|sPts| ≤ ℓ * |S|²`!
                  have hsPairs_le : 2 * sPairs.length ≤ S.length * S.length := by
                    have hgen : ∀ L : List Nat,
                        2 * (L.flatMap fun u =>
                          (L.filter fun v => decide (u < v)).map (fun v => (u, v))).length ≤
                        L.length * L.length := by
                      intro L
                      induction L with
                      | nil => simp
                      | cons u us ih =>
                          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
                          have hsplit : ∀ A : List Nat,
                              (A.flatMap fun x =>
                                ((u :: us).filter fun v => decide (x < v)).map (fun v => (x, v))).length =
                              (A.filter fun x => decide (x < u)).length +
                              (A.flatMap fun x =>
                                (us.filter fun v => decide (x < v)).map (fun v => (x, v))).length := by
                            intro A; induction A with
                            | nil => simp
                            | cons w ws ihw =>
                                rw [List.flatMap_cons, List.length_append, List.length_map, ihw,
                                  List.flatMap_cons, List.length_append, List.length_map,
                                  List.filter_cons, List.filter_cons]
                                by_cases hwu : w < u <;> simp [hwu, List.length_cons] <;> omega
                          rw [hsplit us, List.filter_cons]
                          have h1 : ¬ (u < u) := Nat.lt_irrefl u
                          simp only [decide_eq_false h1, Bool.false_eq_true, ↓reduceIte]
                          have hdisj : (us.filter fun v => decide (u < v)).length +
                              (us.filter fun x => decide (x < u)).length ≤ us.length := by
                            clear ih hsplit
                            induction us with
                            | nil => simp
                            | cons w ws ihw =>
                                simp only [List.filter_cons, List.length_cons]
                                by_cases h1' : u < w
                                · have h2' : ¬ (w < u) := by omega
                                  simp [h1', h2']; omega
                                · by_cases h2' : w < u <;> simp [h1', h2'] <;> omega
                          have hsq : (us.length + 1) * (us.length + 1) =
                              us.length * us.length + 2 * us.length + 1 := by ring
                          omega
                    exact hgen S
                  have hsPts_le : sPts.length ≤ 2 * ℓ * sPairs.length := by
                    apply bkt14_flatMap_length_le_mul sPairs _ (2 * ℓ)
                    intro uv huv
                    rcases List.mem_flatMap.mp huv with ⟨u, _, hm2⟩
                    rcases List.mem_map.mp hm2 with ⟨v, hv, heq⟩
                    have hflt := List.mem_filter.mp hv
                    have h1 : uv.1 < uv.2 := by rw [← heq]; exact of_decide_eq_true hflt.2
                    have h2 : uv.2 < m := by rw [← heq]; exact hS_lt v hflt.1
                    have ht := touchedPoints_length_le H
                      (evalRelPV1WithQueries E H.toOracle (relVec3 b uv.1 uv.2)).2
                    have hq := hE_q H uv.1 uv.2 h1 h2
                    omega
                  have hsubH : H'.chain.Subperm (G.hop.chain ++ sPts) :=
                    List.Nodup.subperm H'.nodup fun p hp => by
                      have hk : keep p = true := (List.mem_filter.mp hp).2
                      simp only [keep, decide_eq_true_eq] at hk
                      rcases hk with h1 | h2
                      · exact List.mem_append_left _ h1
                      · exact List.mem_append_right _ h2
                  have hHle := hsubH.length_le
                  simp only [List.length_append] at hHle
                  change H'.chain.length ≤ G.hop.chain.length + ℓ * (bitLen m / 2) * (bitLen m / 2)
                  rw [hS_len] at hsPairs_le
                  have hmul1 : ℓ * (2 * sPairs.length) ≤ ℓ * ((bitLen m / 2) * (bitLen m / 2)) :=
                    Nat.mul_le_mul_left ℓ hsPairs_le
                  linarith only [hHle, hsPts_le, hmul1]
              · -- Case 2: some pair `uv* ∈ pairs` queries `h(p0)`! Pick `p₁` untouched by ALL `pairs`!
                right
                have hex : ∃ uv ∈ pairs,
                    predQueryKey p0 ∈ (evalRelPV1WithQueries E H.toOracle (relVec3 b uv.1 uv.2)).2 := by
                  by_contra hno; exact hall fun uv huv hmem => hno ⟨uv, huv, hmem⟩
                obtain ⟨uvStar, huvStar_mem, huvStar_q⟩ := hex
                let allTouched : List Nat :=
                  pairs.flatMap fun uv =>
                    let qs := (evalRelPV1WithQueries E H.toOracle (relVec3 b uv.1 uv.2)).2
                    touchedPoints H (qs.take (firstIdxOrLen (predQueryKey p0) qs))
                have hallT_le : allTouched.length ≤ 2 * ℓ * pairs.length := by
                  apply bkt14_flatMap_length_le_mul pairs _ (2 * ℓ)
                  intro uv huv
                  obtain ⟨h1, h2⟩ := (orderedPairs_mem_iff m uv.1 uv.2).mp huv
                  set qs := (evalRelPV1WithQueries E H.toOracle (relVec3 b uv.1 uv.2)).2
                  have ht := touchedPoints_length_le H (qs.take (firstIdxOrLen (predQueryKey p0) qs))
                  have htk : (qs.take (firstIdxOrLen (predQueryKey p0) qs)).length ≤ qs.length := by
                    simp [List.length_take]
                  have hq := Nat.le_trans htk (hE_q H uv.1 uv.2 h1 h2)
                  dsimp only; omega
                let forbid := G.hop.chain ++ prev ++ [p0] ++ allTouched
                have hforbid_lt : forbid.length < c := by
                  simp only [forbid, List.length_append, List.length_singleton, hprev_len]
                  change G.hop.chain.length < c / 3 at hG
                  have h2m : 2 * maxStages = 2 * ℓ * pairs.length := by simp only [maxStages]; ring
                  omega
                obtain ⟨p₁, hp₁_lt, hp₁_nin⟩ := bkt14_exists_fresh_lt c forbid hforbid_lt
                have hp₁_ninG : p₁ ∉ G.hop.chain := fun h =>
                  hp₁_nin (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
                have hp₁_ninPrev : p₁ ∉ prev := fun h =>
                  hp₁_nin (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
                have hp₁_nep0 : p₁ ≠ p0 := fun h =>
                  hp₁_nin (List.mem_append_left _ (List.mem_append_right _ (h ▸ List.mem_cons_self)))
                have hp₁_ntAll : p₁ ∉ allTouched := fun h =>
                  hp₁_nin (List.mem_append_right _ h)
                have hp₁_memH : p₁ ∈ H.chain := htot p₁ hp₁_lt
                let H' := H.moveToBottom p₁ hp₁_memH
                have h0' : 0 < H'.chain.length := by simp [H', HOPPartialStruct.moveToBottom]
                have hhead' : H'.chain[0] = p₁ := rfl
                have hheadD' : H'.chain.headD 0 = p₁ := rfl
                refine ⟨H', p0 :: prev,
                  hopPartialStruct_isSuffixOf_moveToBottom hsuf p₁ hp₁_memH hp₁_ninG,
                  fun p hp => (hopPartialStruct_moveToBottom_mem H p₁ hp₁_memH p).mpr (htot p hp),
                  by rw [hopPartialStruct_moveToBottom_size, hsz],
                  List.nodup_cons.mpr ⟨hp0_ninPrev, hprev_nd⟩,
                  by simp [hprev_len],
                  fun p hp => by
                    rcases List.mem_cons.mp hp with rfl | hpm
                    · exact ⟨H.inRange _ (List.getElem_mem h0), hp0_ninG⟩
                    · exact hprev_ok p hpm,
                  ⟨h0', by rw [hhead']; exact hp₁_ninG, by
                    rw [hhead']; intro hm
                    rcases List.mem_cons.mp hm with hEq | hpm
                    · exact hp₁_nep0 hEq
                    · exact hp₁_ninPrev hpm⟩,
                  ?_⟩
                -- Show `phi H' (p0 :: prev) ≥ phi H prev + 1`!
                -- For EVERY `uv ∈ pairs`, prefix before `h(p0)` is preserved strictly before `h(p₁)`!
                have hterm_ge : ∀ uv ∈ pairs,
                    let qs := (evalRelPV1WithQueries E H.toOracle (relVec3 b uv.1 uv.2)).2
                    let qs' := (evalRelPV1WithQueries E H'.toOracle (relVec3 b uv.1 uv.2)).2
                    let pref := qs.take (firstIdxOrLen (predQueryKey p0) qs)
                    let pref' := qs'.take (firstIdxOrLen (predQueryKey p₁) qs')
                    (∀ q ∈ prev, predQueryKey q ∈ pref → predQueryKey q ∈ pref') ∧
                    (predQueryKey p0 ∈ qs → predQueryKey p0 ∈ pref') := by
                  intro uv huv
                  have huv_nt : p₁ ∉ touchedPoints H ((evalRelPV1WithQueries E H.toOracle (relVec3 b uv.1 uv.2)).2.take
                      (firstIdxOrLen (predQueryKey p0) (evalRelPV1WithQueries E H.toOracle (relVec3 b uv.1 uv.2)).2)) :=
                    fun hm => hp₁_ntAll (List.mem_flatMap.mpr ⟨uv, huv, hm⟩)
                  have hpref := hop_moveToBottom_prefix_preserved H htot h0 p₁ hp₁_memH hp₁_nep0
                    E (relVec3 b uv.1 uv.2) huv_nt
                  exact ⟨fun q _ hq => hpref.1 _ hq, hpref.2⟩
                -- Compare sums over `pairs`: every term is `≥` and `uvStar`'s term strictly increases by `≥ 1`!
                have hsum_step : phi H prev + 1 ≤ phi H' (p0 :: prev) := by
                  let fOld : Nat × Nat → Nat := fun uv =>
                    let qs := (evalRelPV1WithQueries E H.toOracle (relVec3 b uv.1 uv.2)).2
                    let pref := qs.take (firstIdxOrLen (predQueryKey p0) qs)
                    (prev.filter fun q => decide (predQueryKey q ∈ pref)).length
                  let fNew : Nat × Nat → Nat := fun uv =>
                    let qs' := (evalRelPV1WithQueries E H'.toOracle (relVec3 b uv.1 uv.2)).2
                    let pref' := qs'.take (firstIdxOrLen (predQueryKey p₁) qs')
                    ((p0 :: prev).filter fun q => decide (predQueryKey q ∈ pref')).length
                  have hsub_len : ∀ uv ∈ pairs,
                      let qs := (evalRelPV1WithQueries E H.toOracle (relVec3 b uv.1 uv.2)).2
                      let qs' := (evalRelPV1WithQueries E H'.toOracle (relVec3 b uv.1 uv.2)).2
                      (prev.filter fun q =>
                        decide (predQueryKey q ∈ qs.take (firstIdxOrLen (predQueryKey p0) qs))).length ≤
                      (prev.filter fun q =>
                        decide (predQueryKey q ∈ qs'.take (firstIdxOrLen (predQueryKey p₁) qs'))).length :=
                    fun uv huv => (List.Nodup.subperm (hprev_nd.filter _) fun q hq => by
                      obtain ⟨hq1, hq2⟩ := List.mem_filter.mp hq
                      exact List.mem_filter.mpr
                        ⟨hq1, decide_eq_true ((hterm_ge uv huv).1 q hq1 (of_decide_eq_true hq2))⟩).length_le
                  have hle_all : ∀ uv ∈ pairs, fOld uv ≤ fNew uv := fun uv huv => by
                    have h1 := hsub_len uv huv; simp only [fOld, fNew, List.filter_cons]
                    split_ifs
                    · simp only [List.length_cons]; omega
                    · omega
                  have hlt_star : fOld uvStar + 1 ≤ fNew uvStar := by
                    have h1 := hsub_len uvStar huvStar_mem
                    have hp0_new := (hterm_ge uvStar huvStar_mem).2 huvStar_q
                    simp only [fOld, fNew, List.filter_cons, decide_eq_true hp0_new, ↓reduceIte,
                      List.length_cons]
                    omega
                  have hsum_le : ∀ (L : List (Nat × Nat)), (∀ uv ∈ L, fOld uv ≤ fNew uv) →
                      (L.map fOld).sum ≤ (L.map fNew).sum := by
                    intro L hL; induction L with
                    | nil => simp
                    | cons y ys ihy =>
                        have := hL y List.mem_cons_self
                        have := ihy (fun z hz => hL z (List.mem_cons_of_mem _ hz)); simp; omega
                  have hsum_strict : ∀ (L : List (Nat × Nat)), uvStar ∈ L →
                      (∀ uv ∈ L, fOld uv ≤ fNew uv) → (L.map fOld).sum + 1 ≤ (L.map fNew).sum := by
                    intro L hmem hall_le; induction L with
                    | nil => cases hmem
                    | cons x xs ihx =>
                        simp only [List.map_cons, List.sum_cons]
                        rcases List.mem_cons.mp hmem with rfl | hxs
                        · have := hsum_le xs (fun z hz => hall_le z (List.mem_cons_of_mem _ hz)); omega
                        · have := hall_le x List.mem_cons_self
                          have := ihx hxs (fun z hz => hall_le z (List.mem_cons_of_mem _ hz)); omega
                  have hEqOld : phi H prev = (pairs.map fOld).sum := by simp only [phi, fOld, hhead_p0]
                  have hEqNew : phi H' (p0 :: prev) = (pairs.map fNew).sum := by simp only [phi, fNew, hheadD']
                  rw [hEqOld, hEqNew]; exact hsum_strict pairs huvStar_mem hle_all
                omega
      -- At stage `maxStages + 1`, `phi H prev ≤ ℓ * pairs.length = maxStages` gives contradiction!
      rcases hWstage (maxStages + 1) (Nat.le_refl _) with hdone |
        ⟨H, prev, _, _, _, hprev_nd, _, _, _, hphi⟩
      · exact hdone
      · exfalso
        have hphi_le : phi H prev ≤ ℓ * pairs.length := by
          have hgen : ∀ L : List (Nat × Nat), (∀ uv ∈ L, uv.1 < uv.2 ∧ uv.2 < m) →
              (L.map fun uv =>
                let qs := (evalRelPV1WithQueries E H.toOracle (relVec3 b uv.1 uv.2)).2
                let pref := qs.take (firstIdxOrLen (predQueryKey (H.chain.headD 0)) qs)
                (prev.filter fun q => decide (predQueryKey q ∈ pref)).length).sum ≤ ℓ * L.length := by
            intro L hL; induction L with
            | nil => simp
            | cons uv rest ihr =>
                simp only [List.map_cons, List.sum_cons, List.length_cons]
                obtain ⟨h1, h2⟩ := hL uv List.mem_cons_self
                set qs := (evalRelPV1WithQueries E H.toOracle (relVec3 b uv.1 uv.2)).2
                set pref := qs.take (firstIdxOrLen (predQueryKey (H.chain.headD 0)) qs)
                have hsub : ((prev.filter fun q => decide (predQueryKey q ∈ pref)).map predQueryKey).Subperm pref :=
                  List.Nodup.subperm ((hprev_nd.filter _).map fun _ _ h => predQueryKey_inj h) fun u hu => by
                    rcases List.mem_map.mp hu with ⟨q, hq, rfl⟩; exact of_decide_eq_true (List.mem_filter.mp hq).2
                have hle1 := hsub.length_le; rw [List.length_map] at hle1
                have htk : pref.length ≤ qs.length := by simp [pref, List.length_take]
                have hle2 := Nat.le_trans htk (hE_q H uv.1 uv.2 h1 h2)
                have hrest := ihr (fun x hx => hL x (List.mem_cons_of_mem _ hx)); dsimp only at hrest
                have hmul : ℓ * (rest.length + 1) = ℓ * rest.length + ℓ := by ring
                omega
          exact hgen pairs (fun uv huv => (orderedPairs_mem_iff m uv.1 uv.2).mp huv)
        omega

/-- Iterated base-2 power tower `tower2 k` (`tower2 0 = 1`, `tower2 (k+1) = 2^(tower2 k)`). -/
private def tower2 : Nat → Nat
  | 0 => 1
  | k + 1 => 2 ^ tower2 k

/-- `k ≤ logStar (tower2 k)` for all `k`. -/
private theorem le_logStar_tower2 : ∀ k, k ≤ logStar (tower2 k)
  | 0 => Nat.zero_le _
  | k' + 1 => by
      have ih := le_logStar_tower2 k'
      have hpos : 1 ≤ tower2 k' := by
        cases k' with
        | zero => exact Nat.le_refl 1
        | succ _ => exact Nat.one_le_two_pow
      have hgt : ¬ (2 ^ tower2 k' ≤ 1) := by
        have : 2 ≤ 2 ^ tower2 k' :=
          Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) hpos)
        omega
      simp only [tower2]
      rw [logStar]; simp only [hgt, ↓reduceDIte, Nat.log_pow (by omega : 1 < 2)]; omega

/-- **Theorem 10 (`bkt14_thm10_pls_refutation`, Clocked `PLS` Refutation for `T¹₂(α) + WRAM(PV₁(α)) ⊬ HOP`):**
For EVERY clocked `RelPV1PLSInstance 1` `P`, EVERY two-oracle `RelPV1Func 3` edge relation `E(b, u, v)`,
and EVERY polynomial degree `D ≥ 1` (bounding `|a|, |b| ≤ |c|^D`), there exist `c ≥ 2^42` with
`log*(c) ≥ 2 D`, a total `FourOracle` `O`, and a local optimum `s` of `P` at `(encodeFourOracle O, c)`
whose projected pair `(key, z)` (`a = fstNat key, b = sndNat key`) satisfies:
1. If `2 ≤ a < 2^(|c|^D)` and `b < 2^(|c|^D)`, then `O.sk1 (pairNat a b)` encodes a genuine
   `E_b`-homogeneous subset `S ⊆ [min a ⌊c^{1/3}⌋]` of size `bitLen (min a ⌊c^{1/3}⌋) / 2`
   (which dominates `|a|^{1 / log*(a)}` whenever `4 ≤ |a|` and `log*(a) ≥ 2 D`);
2. `¬ IsHOPWitness c O.leq O.pred z`! -/
theorem bkt14_thm10_pls_refutation (P : RelPV1PLSInstance 1) (E : RelPV1Func 3)
    (hE_two : UsesTwoOracleOnly E) (D : Nat) (_hD : 1 ≤ D) :
    ∃ (c : Nat) (O : FourOracle) (s : Nat),
      42 ≤ bitLen c ∧ 2 * D ≤ logStar c ∧
      P.IsLocalOpt (encodeFourOracle O) (fun _ => c) s ∧
      let key := fstNat (P.evalProj (encodeFourOracle O) (fun _ => c) s)
      let a := fstNat key
      let b := sndNat key
      let z := sndNat (P.evalProj (encodeFourOracle O) (fun _ => c) s)
      (2 ≤ a → a < 2 ^ ((bitLen c) ^ D) → b < 2 ^ ((bitLen c) ^ D) →
        ∃ (S : List Nat) (col : Bool),
          O.sk1 (pairNat a b) = encodeNatList S ∧
          S.Nodup ∧ (∀ x ∈ S, x < Nat.min a (cubeRootFloor c)) ∧
          S.length = bitLen (Nat.min a (cubeRootFloor c)) / 2 ∧
          IsHomogeneousSet (fun u v => decide (evalRelPV1 (encodeFourOracle O) E (relVec3 b u v) ≠ 0))
            S col) ∧
      ¬ IsHOPWitness c O.leq O.pred z := by
  have htower_ls := le_logStar_tower2
  -- Construct polynomial query bounds `kPoly` (for `P`) and `ℓPoly` (for `E`) in `m = bitLen c`.
  let kPoly : PolyBound := plsQuerySumPoly P
  let tPoly : PolyBound := ⟨1, D, Nat.le_refl 1⟩
  let ellPoly : PolyBound := ((relQueryPoly E).comp (tPoly.add PolyBound.id)).add (PolyBound.const 1)
  let m0 : Nat := max 42 (tower2 (2 * D))
  let L1 : PolyBound := ellPoly.comp PolyBound.id
  let K1 : PolyBound := kPoly.comp PolyBound.id
  let W1 : PolyBound := (L1.mul (PolyBound.id.mul PolyBound.id)).add (PolyBound.const 2)
  let bigPoly : PolyBound :=
    ((PolyBound.const 216).mul (L1.mul (L1.mul L1))).add
      (((PolyBound.const 60).mul (K1.mul W1)).add
        (((PolyBound.const 40).mul W1).add (PolyBound.const 60)))
  obtain ⟨m, hm_ge, hm_lt⟩ := exists_poly_lt_two_pow bigPoly m0
  let c : Nat := 2 ^ m
  have hbl_c : bitLen c = m + 1 := bitLen_two_pow m
  have hbl_ge42 : 42 ≤ bitLen c := by omega
  have hls_ge2D : 2 * D ≤ logStar c := by
    have h1 : tower2 (2 * D) ≤ m := le_trans (le_max_right _ _) hm_ge
    have h2 : m ≤ c := by have : m < 2 ^ m := Nat.lt_two_pow_self; omega
    exact le_trans (htower_ls (2 * D)) (logStar_mono (le_trans h1 h2))
  let tBound : Nat := 2 ^ ((bitLen c) ^ D)
  let ℓ : Nat := ellPoly.eval (bitLen c)
  let k : Nat := kPoly.eval (bitLen c)
  let wStep : Nat := ℓ * (bitLen c * bitLen c) + 2
  have hℓ_pos : 1 ≤ ℓ := PolyBound.eval_pos ellPoly (bitLen c)
  have hL1_ge : ℓ ≤ L1.eval m := by
    simpa only [L1, ℓ, hbl_c, PolyBound.eval_id] using PolyBound.le_eval_comp ellPoly PolyBound.id m
  have hK1_ge : k ≤ K1.eval m := by
    simpa only [K1, k, hbl_c, PolyBound.eval_id] using PolyBound.le_eval_comp kPoly PolyBound.id m
  have hW1_ge : wStep ≤ W1.eval m := by
    have h1 : ℓ * (bitLen c * bitLen c) ≤ (L1.mul (PolyBound.id.mul PolyBound.id)).eval m := by
      rw [PolyBound.eval_mul, PolyBound.eval_mul, PolyBound.eval_id, ← hbl_c]
      exact Nat.mul_le_mul_right _ hL1_ge
    have h2 : 2 ≤ (PolyBound.const 2).eval m := by simp [PolyBound.eval_const]
    have h3 := PolyBound.le_eval_add (L1.mul (PolyBound.id.mul PolyBound.id)) (PolyBound.const 2) m
    change ℓ * (bitLen c * bitLen c) + 2 ≤ ((L1.mul (PolyBound.id.mul PolyBound.id)).add (PolyBound.const 2)).eval m
    omega
  have hbig_ge : 216 * ℓ * ℓ * ℓ + 60 * (k * wStep) + 40 * wStep + 60 ≤ bigPoly.eval m := by
    have h1 : 216 * ℓ * ℓ * ℓ ≤ ((PolyBound.const 216).mul (L1.mul (L1.mul L1))).eval m := by
      rw [PolyBound.eval_mul, PolyBound.eval_mul, PolyBound.eval_mul, PolyBound.eval_const]
      have := Nat.mul_le_mul (by omega : 216 ≤ 216 + 1) (Nat.mul_le_mul hL1_ge (Nat.mul_le_mul hL1_ge hL1_ge))
      linarith only [this]
    have h2 : 60 * (k * wStep) ≤ ((PolyBound.const 60).mul (K1.mul W1)).eval m := by
      rw [PolyBound.eval_mul, PolyBound.eval_mul, PolyBound.eval_const]
      exact Nat.mul_le_mul (by omega : 60 ≤ 60 + 1) (Nat.mul_le_mul hK1_ge hW1_ge)
    have h3 : 40 * wStep ≤ ((PolyBound.const 40).mul W1).eval m := by
      rw [PolyBound.eval_mul, PolyBound.eval_const]; exact Nat.mul_le_mul (by omega : 40 ≤ 40 + 1) hW1_ge
    have h4 : 60 ≤ (PolyBound.const 60).eval m := by simp [PolyBound.eval_const]
    have ha1 := PolyBound.le_eval_add ((PolyBound.const 40).mul W1) (PolyBound.const 60) m
    have ha2 := PolyBound.le_eval_add ((PolyBound.const 60).mul (K1.mul W1))
      (((PolyBound.const 40).mul W1).add (PolyBound.const 60)) m
    have ha3 := PolyBound.le_eval_add ((PolyBound.const 216).mul (L1.mul (L1.mul L1)))
      (((PolyBound.const 60).mul (K1.mul W1)).add (((PolyBound.const 40).mul W1).add (PolyBound.const 60))) m
    change _ ≤ (((PolyBound.const 216).mul (L1.mul (L1.mul L1))).add _).eval m; omega
  have hc_gt_216l3 : 216 * ℓ * ℓ * ℓ < c := by omega
  have hc_gt12 : 12 < c := by
    have : 216 * 1 * 1 * 1 ≤ 216 * ℓ * ℓ * ℓ :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 216 hℓ_pos) hℓ_pos) hℓ_pos
    omega
  have hc_budget : 4 * k * wStep + 3 * wStep < c / 3 := by
    have h1 : 4 * k * wStep = 4 * (k * wStep) := by ring
    omega
  have hcube_le_c : cubeRootFloor c ≤ c := by
    have h1 := (cubeRootFloor_spec c).1
    cases h0 : cubeRootFloor c with
    | zero => exact Nat.zero_le c
    | succ d' =>
        have hpos : 1 ≤ d' + 1 := Nat.succ_pos d'
        have hle1 : d' + 1 ≤ (d' + 1) * (d' + 1) := Nat.le_mul_of_pos_right _ hpos
        have hle2 : (d' + 1) * (d' + 1) ≤ (d' + 1) * (d' + 1) * (d' + 1) :=
          Nat.le_mul_of_pos_right _ hpos
        rw [h0] at h1; omega
  have hE_q : ∀ (H : HOPPartialStruct c) (a b u v : Nat),
      2 ≤ a → a < tBound → b < tBound → u < v → v < Nat.min a (cubeRootFloor c) →
      (evalRelPV1WithQueries E H.toOracle (relVec3 b u v)).2.length ≤ ℓ := by
    intro H a b u v _ _ hb huv hv
    have hvc : v < c := lt_of_lt_of_le (lt_of_lt_of_le hv (Nat.min_le_right _ _)) hcube_le_c
    have huc : u < c := lt_trans huv hvc
    have hbl_b : bitLen b ≤ (bitLen c) ^ D := bitLen_le_iff_lt_two_pow.mpr hb
    have hbl_u : bitLen u ≤ bitLen c := bitLen_mono (Nat.le_of_lt huc)
    have hbl_v : bitLen v ≤ bitLen c := bitLen_mono (Nat.le_of_lt hvc)
    have ht_ge : (bitLen c) ^ D ≤ tPoly.eval (bitLen c) := by
      simp only [tPoly, PolyBound.eval, Nat.one_mul]
      exact Nat.pow_le_pow_left (Nat.le_succ _) D
    have hadd_ge := PolyBound.le_eval_add tPoly PolyBound.id (bitLen c)
    have hid : PolyBound.id.eval (bitLen c) = bitLen c + 1 := PolyBound.eval_id (bitLen c)
    have hmax : maxBitLen (relVec3 b u v) ≤ (tPoly.add PolyBound.id).eval (bitLen c) := by
      apply maxBitLen_le; intro i; fin_cases i
      · change bitLen b ≤ _; omega
      · change bitLen u ≤ _; omega
      · change bitLen v ≤ _; omega
    have hq1 := relPV1_query_count_bound H.toOracle E (relVec3 b u v)
    have hq2 := PolyBound.eval_mono (relQueryPoly E) hmax
    have hq3 := PolyBound.le_eval_comp (relQueryPoly E) (tPoly.add PolyBound.id) (bitLen c)
    have hq4 := PolyBound.le_eval_add ((relQueryPoly E).comp (tPoly.add PolyBound.id)) (PolyBound.const 1) (bitLen c)
    change (evalRelPV1WithQueries E H.toOracle (relVec3 b u v)).2.length ≤
      (((relQueryPoly E).comp (tPoly.add PolyBound.id)).add (PolyBound.const 1)).eval (bitLen c)
    omega
  have hlookup_oor : ∀ (G : GoodPartialStructWRAM c tBound E) (key : Nat),
      ¬ (2 ≤ fstNat key ∧ fstNat key < tBound ∧ sndNat key < tBound) → G.lookup key = none := by
    intro G key hno
    cases h : G.lookup key with
    | none => rfl
    | some v =>
        have hv := G.ramsey_valid (key, v) (assocLookup_eq_some_mem h)
        exact False.elim (hno ⟨hv.1, hv.2.1, hv.2.2.1⟩)
  have hext_refl : ∀ G : GoodPartialStructWRAM c tBound E, G.Extends G := fun _ =>
    ⟨⟨fun _ h => h, fun _ _ _ h => h, fun _ _ h => h⟩, fun _ _ h => h⟩
  have hext_trans : ∀ {G3 G2 G1 : GoodPartialStructWRAM c tBound E},
      G3.Extends G2 → G2.Extends G1 → G3.Extends G1 := fun h32 h21 =>
    ⟨⟨fun x hx => h32.1.1 x (h21.1.1 x hx),
      fun x y b h => h32.1.2.1 x y b (h21.1.2.1 x y b h),
      fun x y h => h32.1.2.2 x y (h21.1.2.2 x y h)⟩,
     fun k' v' h => h32.2 k' v' (h21.2 k' v' h)⟩
  have hq_ext : ∀ {G' G : GoodPartialStructWRAM c tBound E}, G'.Extends G → ∀ {q : Nat},
      WRAMQueryDefined G q → G'.toOracle q = G.toOracle q ∧ WRAMQueryDefined G' q := by
    intro G' G hext q hdef
    have hlt4 : q % 4 < 4 := Nat.mod_lt q (by omega)
    simp only [GoodPartialStructWRAM.toOracle, encodeFourOracle, GoodPartialStructWRAM.toFourOracle]
    simp only [WRAMQueryDefined] at hdef ⊢
    match hm : q % 4 with
    | 0 | 1 =>
        simp only [hm] at hdef ⊢
        have h := hopQuery_answer_extends hext.1 hdef
        simp only [HOPPartialStruct.toOracle, encodeTwoOracle, hm] at h; exact h
    | 2 =>
        simp only [hm] at hdef ⊢
        set k0 := q / 4
        set nkey := pairNat (fstNat k0) (sndNat k0)
        by_cases hk : 2 ≤ fstNat k0 ∧ fstNat k0 < tBound ∧ sndNat k0 < tBound
        · obtain ⟨v, hv⟩ := hdef hk
          have hv' := hext.2 nkey v hv
          exact ⟨by rw [hv, hv'], fun _ => ⟨v, hv'⟩⟩
        · have hnk : ¬ (2 ≤ fstNat nkey ∧ fstNat nkey < tBound ∧ sndNat nkey < tBound) := by
            simpa only [nkey, fstNat_pairNat, sndNat_pairNat] using hk
          rw [hlookup_oor G' nkey hnk, hlookup_oor G nkey hnk]
          exact ⟨rfl, fun h => False.elim (hk h)⟩
    | 3 => exact ⟨rfl, trivial⟩
    | _ + 4 => omega
  have hclaim1_any : ∀ (G : GoodPartialStructWRAM c tBound E), G.size < c / 3 → ∀ q : Nat,
      ∃ G' : GoodPartialStructWRAM c tBound E,
        G'.Extends G ∧ WRAMQueryDefined G' q ∧ G'.size ≤ G.size + wStep := by
    intro G hG q
    have hlt4 : q % 4 < 4 := Nat.mod_lt q (by omega)
    by_cases hhop : q % 4 = 0 ∨ q % 4 = 1
    · obtain ⟨pre, hnd, hrng, hdisj, hlen, hdef⟩ :=
        hopPartialStruct_define_hopQuery G.hop hG hc_gt12 q hhop
      let H' := G.hop.prependFresh pre hnd hrng hdisj
      have hextH := hopPartialStruct_prependFresh_extends G.hop pre hnd hrng hdisj
      let G' : GoodPartialStructWRAM c tBound E :=
        { hop := H'
          ramseyMap := G.ramseyMap
          keys_nodup := G.keys_nodup
          ramsey_valid := fun entry hmem => by
            obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := G.ramsey_valid entry hmem
            refine ⟨h1, h2, h3, h4, h5, h6, fun u hu v hv huv => ?_⟩
            obtain ⟨hd, hcol⟩ := h7 u hu v hv huv
            have htr : evalRelPV1WithQueries E H'.toOracle (relVec3 (sndNat entry.1) u v) =
                evalRelPV1WithQueries E G.hop.toOracle (relVec3 (sndNat entry.1) u v) :=
              relPV1_oracle_locality_symm _ _ _ _ fun q' hq' => (hopQuery_answer_extends hextH (hd q' hq')).1
            exact ⟨by rw [htr]; intro q' hq'; exact (hopQuery_answer_extends hextH (hd q' hq')).2,
              by rw [← evalRelPV1WithQueries_fst, htr, evalRelPV1WithQueries_fst]; exact hcol⟩ }
      refine ⟨G', ⟨hextH, fun _ _ h => h⟩, ?_, ?_⟩
      · rcases hhop with h0 | h1
        · simp only [WRAMQueryDefined, h0] at hdef ⊢; exact hdef
        · simp only [WRAMQueryDefined, h1] at hdef ⊢; exact hdef
      · change (pre ++ G.hop.chain).length ≤ G.hop.chain.length + wStep
        rw [List.length_append]; omega
    · match hm : q % 4 with
      | 0 => exact absurd (Or.inl hm) hhop
      | 1 => exact absurd (Or.inr hm) hhop
      | 2 =>
          set k0 := q / 4
          by_cases hk : 2 ≤ fstNat k0 ∧ fstNat k0 < tBound ∧ sndNat k0 < tBound
          · obtain ⟨G', hext, hlk, hsz⟩ := bkt14_thm10_wram_claim1 G hℓ_pos hc_gt_216l3 hG
              hk.1 hk.2.1 hk.2.2 (fun H u v huv hv => hE_q H _ _ u v hk.1 hk.2.1 hk.2.2 huv hv)
            have hbl_m : bitLen (Nat.min (fstNat k0) (cubeRootFloor c)) / 2 ≤ bitLen c :=
              le_trans (Nat.div_le_self _ 2) (bitLen_mono (le_trans (Nat.min_le_right _ _) hcube_le_c))
            have hstep_le : ℓ * (bitLen (Nat.min (fstNat k0) (cubeRootFloor c)) / 2) *
                (bitLen (Nat.min (fstNat k0) (cubeRootFloor c)) / 2) ≤ wStep := by
              have hsq := Nat.mul_le_mul hbl_m hbl_m
              have hmul := Nat.mul_le_mul_left ℓ hsq
              change ℓ * _ * _ ≤ ℓ * (bitLen c * bitLen c) + 2
              rw [Nat.mul_assoc]; omega
            refine ⟨G', hext, ?_, by omega⟩
            simp only [WRAMQueryDefined, hm]; exact fun _ => hlk
          · exact ⟨G, hext_refl G, by simp only [WRAMQueryDefined, hm]; exact fun h => False.elim (hk h),
              by omega⟩
      | 3 => exact ⟨G, hext_refl G, by simp only [WRAMQueryDefined, hm], by omega⟩
      | _ + 4 => omega
  have hcompress : ∀ (G : GoodPartialStructWRAM c tBound E) (qs : List Nat),
      (∀ q ∈ qs, WRAMQueryDefined G q) →
      ∃ G' : GoodPartialStructWRAM c tBound E,
        G'.size ≤ qs.length * wStep ∧
        ∀ q ∈ qs, G'.toOracle q = G.toOracle q ∧ WRAMQueryDefined G' q := by
    intro G qs hqs_def
    let qKeys := (qs.filter (fun q => decide (q % 4 = 2))).map (fun q => pairNat (fstNat (q / 4)) (sndNat (q / 4)))
    let rm' := G.ramseyMap.filter (fun e => decide (e.1 ∈ qKeys))
    let rmPts := rm'.flatMap fun e =>
      (e.2.1.flatMap fun u => (e.2.1.filter fun v => decide (u < v)).map (fun v => (u, v))).flatMap
        fun uv => touchedPoints G.hop
          (evalRelPV1WithQueries E G.hop.toOracle (relVec3 (sndNat e.1) uv.1 uv.2)).2
    let dirPts := touchedPoints G.hop qs
    let keep : Nat → Bool := fun p => decide (p ∈ dirPts ∨ p ∈ rmPts)
    let H' := G.hop.restrict keep
    have hrm_nd : (rm'.map Prod.fst).Nodup := G.keys_nodup.sublist (List.filter_sublist.map Prod.fst)
    let G' : GoodPartialStructWRAM c tBound E :=
      { hop := H'
        ramseyMap := rm'
        keys_nodup := hrm_nd
        ramsey_valid := fun e hmem => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := G.ramsey_valid e (List.mem_filter.mp hmem).1
          refine ⟨h1, h2, h3, h4, h5, h6, fun u hu v hv huv => ?_⟩
          obtain ⟨hd, hcol⟩ := h7 u hu v hv huv
          have hkept : ∀ q' ∈ (evalRelPV1WithQueries E G.hop.toOracle (relVec3 (sndNat e.1) u v)).2,
              ∀ p ∈ decodeQueryPoints G.hop q', keep p = true := fun q' hq' p hp => by
            simp only [keep, decide_eq_true_eq]
            refine Or.inr (List.mem_flatMap.mpr ⟨e, hmem, List.mem_flatMap.mpr ⟨(u, v), ?_,
              List.mem_flatMap.mpr ⟨q', hq', hp⟩⟩⟩)
            exact List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr
              ⟨v, List.mem_filter.mpr ⟨hv, decide_eq_true huv⟩, rfl⟩⟩
          have htr : evalRelPV1WithQueries E H'.toOracle (relVec3 (sndNat e.1) u v) =
              evalRelPV1WithQueries E G.hop.toOracle (relVec3 (sndNat e.1) u v) :=
            relPV1_oracle_locality_symm _ _ _ _ fun q' hq' =>
              (hopQuery_answer_restrict G.hop keep (hd q' hq') (hkept q' hq')).1
          exact ⟨by rw [htr]; intro q' hq'; exact (hopQuery_answer_restrict G.hop keep (hd q' hq') (hkept q' hq')).2,
            by rw [← evalRelPV1WithQueries_fst, htr, evalRelPV1WithQueries_fst]; exact hcol⟩ }
    refine ⟨G', ?_, ?_⟩
    · have hdir_le : dirPts.length ≤ 2 * qs.length := touchedPoints_length_le G.hop qs
      have hrm_len : rm'.length ≤ qs.length := by
        have hsub : (rm'.map Prod.fst).Subperm qKeys :=
          List.Nodup.subperm hrm_nd fun a ha => by
            rcases List.mem_map.mp ha with ⟨e, he, rfl⟩
            exact of_decide_eq_true (List.mem_filter.mp he).2
        have h1 := hsub.length_le; simp only [List.length_map, qKeys] at h1
        exact le_trans h1 (List.length_filter_le _ _)
      have hrmPts_le : rmPts.length ≤ ℓ * (bitLen c * bitLen c) * rm'.length := by
        apply bkt14_flatMap_length_le_mul rm' _ (ℓ * (bitLen c * bitLen c))
        intro e he
        obtain ⟨h1, h2, h3, _, hS_lt, hS_len, _⟩ := G.ramsey_valid e (List.mem_filter.mp he).1
        let sp := e.2.1.flatMap fun u => (e.2.1.filter fun v => decide (u < v)).map (fun v => (u, v))
        have hsp_le : sp.length ≤ e.2.1.length * e.2.1.length := by
          have := bkt14_flatMap_length_le_mul e.2.1
            (fun u => (e.2.1.filter fun v => decide (u < v)).map (fun v => (u, v))) e.2.1.length
            (fun u _ => by rw [List.length_map]; exact List.length_filter_le _ _)
          exact this
        have hsp_pts : (sp.flatMap fun uv => touchedPoints G.hop
            (evalRelPV1WithQueries E G.hop.toOracle (relVec3 (sndNat e.1) uv.1 uv.2)).2).length
            ≤ 2 * ℓ * sp.length := by
          apply bkt14_flatMap_length_le_mul sp _ (2 * ℓ)
          intro uv huv
          rcases List.mem_flatMap.mp huv with ⟨u, _, hm2⟩
          rcases List.mem_map.mp hm2 with ⟨v, hv, heq⟩
          have hflt := List.mem_filter.mp hv
          have hu1 : uv.1 < uv.2 := by rw [← heq]; exact of_decide_eq_true hflt.2
          have hu2 : uv.2 < Nat.min (fstNat e.1) (cubeRootFloor c) := by rw [← heq]; exact hS_lt v hflt.1
          have ht := touchedPoints_length_le G.hop
            (evalRelPV1WithQueries E G.hop.toOracle (relVec3 (sndNat e.1) uv.1 uv.2)).2
          have hq := hE_q G.hop (fstNat e.1) (sndNat e.1) uv.1 uv.2 h1 h2 h3 hu1 hu2
          omega
        have hbl_e : 2 * e.2.1.length ≤ bitLen c := by
          have hbm : bitLen (Nat.min (fstNat e.1) (cubeRootFloor c)) ≤ bitLen c :=
            bitLen_mono (le_trans (Nat.min_le_right (fstNat e.1) (cubeRootFloor c)) hcube_le_c)
          rw [hS_len]; omega
        have h2sp : 2 * sp.length ≤ bitLen c * bitLen c := by
          have h1' := Nat.mul_le_mul hbl_e hbl_e
          have h2' : 2 * sp.length ≤ 4 * (e.2.1.length * e.2.1.length) := by linarith only [hsp_le]
          have h3' : (2 * e.2.1.length) * (2 * e.2.1.length) = 4 * (e.2.1.length * e.2.1.length) := by ring
          omega
        have hmul := Nat.mul_le_mul_left ℓ h2sp
        have hcomm : 2 * ℓ * sp.length = ℓ * (2 * sp.length) := by ring
        change (sp.flatMap fun uv => touchedPoints G.hop
          (evalRelPV1WithQueries E G.hop.toOracle (relVec3 (sndNat e.1) uv.1 uv.2)).2).length ≤ _
        omega
      have hsubH : H'.chain.Subperm (dirPts ++ rmPts) :=
        List.Nodup.subperm H'.nodup fun p hp => by
          have hk : keep p = true := (List.mem_filter.mp hp).2
          simp only [keep, decide_eq_true_eq] at hk
          rcases hk with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ h2
      have hHle := hsubH.length_le; simp only [List.length_append] at hHle
      have hrm_qs : ℓ * (bitLen c * bitLen c) * rm'.length ≤ ℓ * (bitLen c * bitLen c) * qs.length :=
        Nat.mul_le_mul_left _ hrm_len
      change H'.chain.length ≤ qs.length * (ℓ * (bitLen c * bitLen c) + 2)
      have hexp : qs.length * (ℓ * (bitLen c * bitLen c) + 2) =
          2 * qs.length + ℓ * (bitLen c * bitLen c) * qs.length := by ring
      omega
    · intro q hq
      have hlt4 : q % 4 < 4 := Nat.mod_lt q (by omega)
      have hdef := hqs_def q hq
      simp only [GoodPartialStructWRAM.toOracle, encodeFourOracle, GoodPartialStructWRAM.toFourOracle]
      simp only [WRAMQueryDefined] at hdef ⊢
      match hm : q % 4 with
      | 0 | 1 =>
          simp only [hm] at hdef ⊢
          have hkept : ∀ p ∈ decodeQueryPoints G.hop q, keep p = true := fun p hp => by
            simp only [keep, decide_eq_true_eq]; exact Or.inl (List.mem_flatMap.mpr ⟨q, hq, hp⟩)
          have hres := hopQuery_answer_restrict G.hop keep hdef hkept
          simp only [HOPPartialStruct.toOracle, encodeTwoOracle, hm] at hres; exact hres
      | 2 =>
          simp only [hm] at hdef ⊢
          set k0 := q / 4
          set nkey := pairNat (fstNat k0) (sndNat k0)
          by_cases hk : 2 ≤ fstNat k0 ∧ fstNat k0 < tBound ∧ sndNat k0 < tBound
          · obtain ⟨v, hv⟩ := hdef hk
            have hk_in : nkey ∈ qKeys :=
              List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, by simp [hm]⟩, rfl⟩
            have hv' : G'.lookup nkey = some v :=
              assocLookup_of_mem G'.keys_nodup
                (List.mem_filter.mpr ⟨assocLookup_eq_some_mem hv, decide_eq_true hk_in⟩)
            exact ⟨by rw [hv, hv'], fun _ => ⟨v, hv'⟩⟩
          · have hnk : ¬ (2 ≤ fstNat nkey ∧ fstNat nkey < tBound ∧ sndNat nkey < tBound) := by
              simpa only [nkey, fstNat_pairNat, sndNat_pairNat] using hk
            rw [hlookup_oor G' nkey hnk, hlookup_oor G nkey hnk]
            exact ⟨rfl, fun h => False.elim (hk h)⟩
      | 3 => exact ⟨rfl, trivial⟩
      | _ + 4 => omega
  let G0 : GoodPartialStructWRAM c tBound E :=
    ⟨⟨[], List.nodup_nil, fun _ h => nomatch h⟩, [], List.nodup_nil, fun _ h => nomatch h⟩
  obtain ⟨sStar, Gfin, hOptAll, hdef_rm, hdef_hz⟩ := bkt14_generic_pls_local_opt
    (stepCost := wStep) P GoodPartialStructWRAM.size GoodPartialStructWRAM.toOracle
    GoodPartialStructWRAM.Extends WRAMQueryDefined G0 rfl
    hext_refl hext_trans hq_ext hclaim1_any hcompress k (plsQuerySumPoly_ge P (bitLen c)) hc_budget
  let O : FourOracle :=
    { leq := Gfin.hop.extendTotal.toTwoOracle.leq
      pred := Gfin.hop.extendTotal.toTwoOracle.pred
      sk1 key := (Gfin.lookup (pairNat (fstNat key) (sndNat key))).map (fun p => encodeNatList p.1) |>.getD 0
      sk2 _ := 0 }
  have hO_agrees : ∀ q, WRAMQueryDefined Gfin q → encodeFourOracle O q = Gfin.toOracle q := by
    intro q hdef
    have hlt4 : q % 4 < 4 := Nat.mod_lt q (by omega)
    have hextH := (hopPartialStruct_extendTotal_spec Gfin.hop).1
    simp only [O, GoodPartialStructWRAM.toOracle, encodeFourOracle, GoodPartialStructWRAM.toFourOracle]
    simp only [WRAMQueryDefined] at hdef
    match hm : q % 4 with
    | 0 | 1 =>
        simp only [hm] at hdef ⊢
        have h := (hopQuery_answer_extends hextH hdef).1
        simp only [HOPPartialStruct.toOracle, encodeTwoOracle, hm] at h; exact h
    | 2 | 3 => rfl
    | _ + 4 => omega
  obtain ⟨hoptO, hprO⟩ := hOptAll (encodeFourOracle O) hO_agrees
  refine ⟨c, O, sStar, hbl_ge42, hls_ge2D, hoptO, ?_, ?_⟩
  · rw [hprO]
    intro ha_lo ha_hi hb_hi
    set keyOut := fstNat (P.evalProj Gfin.toOracle (fun _ => c) sStar)
    set nkey := pairNat (fstNat keyOut) (sndNat keyOut)
    have hmod2 : (4 * keyOut + 2) % 4 = 2 := by omega
    have hdiv2 : (4 * keyOut + 2) / 4 = keyOut := by omega
    simp only [WRAMQueryDefined, skolem1QueryKey, hmod2, hdiv2] at hdef_rm
    obtain ⟨⟨S, col⟩, hlk⟩ := hdef_rm ⟨ha_lo, ha_hi, hb_hi⟩
    obtain ⟨_, _, _, hS_nd, hS_lt, hS_len, hS_hom⟩ :=
      Gfin.ramsey_valid (nkey, S, col) (assocLookup_eq_some_mem hlk)
    simp only [nkey, fstNat_pairNat, sndNat_pairNat] at hS_lt hS_len hS_hom
    refine ⟨S, col, by simp [O, nkey, fstNat_pairNat, sndNat_pairNat, hlk],
      hS_nd, hS_lt, hS_len, fun u hu v hv huv => ?_⟩
    obtain ⟨hd, hcol⟩ := hS_hom u hu v hv huv
    have hextTot := (hopPartialStruct_extendTotal_spec Gfin.hop).1
    have htr : evalRelPV1WithQueries E Gfin.hop.extendTotal.toOracle (relVec3 (sndNat keyOut) u v) =
        evalRelPV1WithQueries E Gfin.hop.toOracle (relVec3 (sndNat keyOut) u v) :=
      relPV1_oracle_locality_symm _ _ _ _ fun q hq => (hopQuery_answer_extends hextTot (hd q hq)).1
    have hO_two : evalRelPV1 (encodeFourOracle O) E (relVec3 (sndNat keyOut) u v) =
        evalRelPV1 Gfin.hop.extendTotal.toOracle E (relVec3 (sndNat keyOut) u v) :=
      congrArg Prod.fst (evalRelPV1WithQueries_four_eq_two E hE_two O (relVec3 (sndNat keyOut) u v))
    dsimp only
    rw [hO_two, ← evalRelPV1WithQueries_fst, htr, evalRelPV1WithQueries_fst]
    exact hcol
  · rw [hprO]
    let Gdummy : GoodPartialStructIWPHP c 0 (.zero 2) :=
      ⟨Gfin.hop, [], List.nodup_nil, fun _ h => nomatch h⟩
    have hO_leq : O.leq = Gdummy.toTotalFourOracle.leq := rfl
    have hO_pred : O.pred = Gdummy.toTotalFourOracle.pred := rfl
    rw [hO_leq, hO_pred]
    apply goodIWPHP_total_no_hopWitness Gdummy (sndNat (P.evalProj Gfin.toOracle (fun _ => c) sStar))
    have hmod1 : (4 * fstNat (sndNat (P.evalProj Gfin.toOracle (fun _ => c) sStar)) + 1) % 4 = 1 := by omega
    have hdiv1 : (4 * fstNat (sndNat (P.evalProj Gfin.toOracle (fun _ => c) sStar)) + 1) / 4 =
        fstNat (sndNat (P.evalProj Gfin.toOracle (fun _ => c) sStar)) := by omega
    simpa only [WRAMQueryDefined, HOPQueryDefined, predQueryKey, hmod1, hdiv1] using hdef_hz

end PNP.BKT14T12InjectiveWPHPAndWRAMSeparation
