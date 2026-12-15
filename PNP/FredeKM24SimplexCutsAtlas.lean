/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.FredeKM24CyclicTransversalCore
import PNP.FredeKM24CGRankAndKummerCore
import PNP.FredeKM24Rank2LOSAndFLXTheorem
import PNP.RationalPolyhedronBitSizeCore
import PNP.PY84PolytopeFacetsAndCriticalityCore
import PNP.SATCertificate

/-!
# Binary Cyclic Transversal Polytopes (`FredeKM24`): Executable Certificates & Cross-Anchor Atlas

This module integrates our formalization of Frede, Kaibel, & Merkert (*Binary Cyclic Transversal
Polytopes*, `arXiv:2404.06088v1` / *SIAM J. Discrete Math.* 2025, `10.1137/24m1652027`) with
**zero direct `import Mathlib.*`** and purely in the `Prop`/`ℚ`/`ℤ`/`ℕ` regime (`0-Real`, `0-MT`,
`0-Heyt`, `0-BB`):

1. **Executable `Nat`/`Int`/`Bool`/`List` Cyclic Bitvectors & Parity Laws (`Section 1`):**
   - Length-safe componentwise `𝔽₂` word XOR (`xorWord`), tuple cyclic sum (`foldXorWords`,
     `isCyclicTuple`), parity inner product (`dotParity`), and executable `σ`-shift and odd-set
     (`LOS`) parity identities proved directly by structural induction on `List Bool`.
   - Concrete decidable witnesses (`decide` / `rfl`): `CTP(1, 3)` (`P_3` even-parity polytope and
     incomplete `B_inc` `CT`-rank-`0` LOS cut), `CTP(2, 3)` (`16` cyclic transversals), the `6`-scaled
     integer `Prop 5.4` `(3, 3)` separation certificate against all `28` `LOS` inequalities, the
     hypersimplex `Δ(1, 2)` vs. `Δ(2, 4)` non-power-of-two gap, `K_3` `STAB` packing witness, and
     `TSP(5)` `12`-tour midpoint witness.
2. **`§§1–7` Structural Synthesis Bundles (`Section 2`):**
   - Module-by-module synthesis theorems unifying `§§1–2, §4` (`fredeKM24_foundations_and_even_atlas`),
     `§3` (`fredeKM24_combinatorial_hardness_atlas`), and `§§5–7` (`fredeKM24_rank_hierarchy_and_flx_atlas`).
3. **Master Cross-Anchor Bridges & Grand Capstone (`Section 3`):**
   - `fredeKM24_schrijver_bitSize_bridge`: Schrijver `vertexSize`/`facetSize` complexity & explicit
     H-to-V and `FLX` rational-polyhedron extended-formulation bounds via
     `RationalPolyhedronBitSizeCore`.
   - `fredeKM24_py84_facets_bridge`: full-dimensionality and facet dichotomies of `CTP`, `P_n`, and
     `STAB(G) ≃aff CTP` alongside `PY84DPFacets` (`INDSET_RANK_FACET ∈ D^P`).
   - `fredeKM24_sat_certificate_bridge`: constructive Cook–Levin `compileTableauWord` equivalence
     linking `SATCertificate.satWord` directly to `(CT (satBlockConfig (npVerifier3SAT ...))).Nonempty`
     and `InNP` polynomial-time reductions.
   - `fredeKM24_binary_cyclic_transversal_atlas`: unified capstone across all seven paper sections,
     executable certificates, and all three anchor bridges.
-/

set_option autoImplicit false

namespace PNP.FredeKM24SimplexCutsAtlas

open scoped Pointwise BigOperators

open PNP.FredeKM24CyclicTransversalCore
open PNP.FredeKM24CGRankAndKummerCore
open PNP.FredeKM24Rank2LOSAndFLXTheorem
open PNP.RationalPolyhedronBitSizeCore
open PNP.PY84DPClassAndReductionCore
open PNP.PY84DPFacets
open PNP.SATCertificate

/-! ## Section 1: Executable `Nat`/`Int`/`Bool`/`List` Bitvectors & Small `CTP` Certificates -/

section ExecutableBitvectors

/-- Zero bitvector of dimension `d` represented as `List Bool`. -/
def allFalseWord (d : Nat) : List Bool :=
  List.replicate d false

/-- Bitwise XOR on binary words `List Bool`, treating omitted trailing coordinates as `false`. -/
def xorWord : List Bool → List Bool → List Bool
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => Bool.xor x y :: xorWord xs ys

/-- Componentwise XOR is involutive (`u ⊕ u = 0^|u|`). -/
theorem xorWord_self (xs : List Bool) : xorWord xs xs = allFalseWord xs.length := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [xorWord, allFalseWord, List.replicate_succ, ih]

/-- Componentwise XOR is commutative. -/
theorem xorWord_comm (xs ys : List Bool) : xorWord xs ys = xorWord ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a as ih =>
      cases ys with
      | nil => rfl
      | cons b bs => simp [xorWord, Bool.xor_comm, ih bs]

/-- Componentwise XOR is associative. -/
theorem xorWord_assoc (xs ys zs : List Bool) :
    xorWord (xorWord xs ys) zs = xorWord xs (xorWord ys zs) := by
  induction xs generalizing ys zs with
  | nil => rfl
  | cons a as ih =>
      cases ys with
      | nil => cases zs <;> rfl
      | cons b bs =>
          cases zs with
          | nil => rfl
          | cons c cs => simp [xorWord, ih bs cs]

/-- XOR with `allFalseWord d` leaves any word of length `d` unchanged. -/
theorem xorWord_allFalse_right {xs : List Bool} {d : Nat} (h : xs.length = d) :
    xorWord xs (allFalseWord d) = xs := by
  induction xs generalizing d with
  | nil =>
      cases h
      rfl
  | cons a as ih =>
      cases d with
      | zero => simp at h
      | succ k =>
          simp only [List.length_cons, Nat.succ.injEq] at h
          dsimp only [allFalseWord] at ih ⊢
          rw [List.replicate_succ, xorWord, Bool.xor_false, ih h]

/-- Parity inner product `⟨η, ω⟩₂ : Bool` on `List Bool`. -/
def dotParity : List Bool → List Bool → Bool
  | [], _ => false
  | _, [] => false
  | a :: as, b :: bs => Bool.xor (a && b) (dotParity as bs)

/-- Parity dot product vanishes on any all-false word `allFalseWord d`. -/
theorem dotParity_allFalse_right (η : List Bool) (d : Nat) :
    dotParity η (allFalseWord d) = false := by
  induction η generalizing d with
  | nil => rfl
  | cons e es ih =>
      cases d with
      | zero => rfl
      | succ k =>
          dsimp only [allFalseWord] at ih ⊢
          rw [List.replicate_succ, dotParity, Bool.and_false, Bool.false_xor, ih k]

/-- Bilinearity of `dotParity` in the right argument (`⟨η, u ⊕ v⟩₂ = ⟨η, u⟩₂ ⊕ ⟨η, v⟩₂`),
holding unconditionally without equal-length hypotheses. -/
theorem dotParity_xorWord (η u v : List Bool) :
    dotParity η (xorWord u v) = Bool.xor (dotParity η u) (dotParity η v) := by
  induction η generalizing u v with
  | nil => rfl
  | cons e es ih =>
      cases u with
      | nil => simp [xorWord, dotParity]
      | cons a as =>
          cases v with
          | nil => simp [xorWord, dotParity]
          | cons b bs =>
              simp only [xorWord, dotParity, ih as bs]
              cases e <;> cases a <;> cases b <;> cases dotParity es as <;> cases dotParity es bs <;>
                rfl

/-- Total XOR sum in `𝔽₂^d` of a list of binary words. -/
def foldXorWords (d : Nat) : List (List Bool) → List Bool
  | [] => allFalseWord d
  | w :: ws => xorWord w (foldXorWords d ws)

/-- Executable cyclic-tuple predicate in `𝔽₂^d`: every block has length `d` and the total XOR sum
equals `allFalseWord d`. -/
def isCyclicTuple (d : Nat) (ts : List (List Bool)) : Bool :=
  (ts.all fun w => w.length == d) && (foldXorWords d ts == allFalseWord d)

/-- Length of `xorWord xs ys` equals `d` whenever both inputs have length `d`. -/
theorem xorWord_length {xs ys : List Bool} {d : Nat} (hx : xs.length = d) (hy : ys.length = d) :
    (xorWord xs ys).length = d := by
  induction xs generalizing ys d with
  | nil =>
      cases hx
      simpa [xorWord] using hy
  | cons a as ih =>
      cases ys with
      | nil =>
          cases hy
          simp at hx
      | cons b bs =>
          cases d with
          | zero => simp at hx
          | succ k =>
              simp only [List.length_cons, Nat.succ.injEq] at hx hy
              simp only [xorWord, List.length_cons, Nat.succ.injEq]
              exact ih hx hy

/-- Output length of `foldXorWords d ts` equals `d` whenever every entry of `ts` has length `d`. -/
theorem foldXorWords_length {d : Nat} {ts : List (List Bool)}
    (hlen : ∀ w ∈ ts, w.length = d) :
    (foldXorWords d ts).length = d := by
  induction ts with
  | nil => simp [foldXorWords, allFalseWord]
  | cons w ws ih =>
      exact xorWord_length (hlen w List.mem_cons_self)
        (ih fun u hu => hlen u (List.mem_cons_of_mem w hu))

/-- `dotParity η` commutes with `foldXorWords d`. -/
theorem dotParity_foldXorWords (η : List Bool) (d : Nat) (ts : List (List Bool)) :
    dotParity η (foldXorWords d ts) = (ts.map (dotParity η)).foldr Bool.xor false := by
  induction ts with
  | nil => exact dotParity_allFalse_right η d
  | cons w ws ih => simp [foldXorWords, dotParity_xorWord, ih]

/-- Componentwise XOR distribution across `List.zipWith xorWord`. -/
theorem foldXorWords_zipWith {d : Nat} (σ ts : List (List Bool))
    (hlen : σ.length = ts.length)
    (hσ : ∀ w ∈ σ, w.length = d) (hts : ∀ w ∈ ts, w.length = d) :
    foldXorWords d (List.zipWith xorWord σ ts) = xorWord (foldXorWords d σ) (foldXorWords d ts) := by
  induction σ generalizing ts with
  | nil =>
      cases ts with
      | nil =>
          simp only [List.zipWith_nil_left, foldXorWords]
          exact (xorWord_allFalse_right (by simp [allFalseWord])).symm
      | cons _ _ => simp at hlen
  | cons s ss ih =>
      cases ts with
      | nil => simp at hlen
      | cons t tt =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          have hs' : ∀ w ∈ ss, w.length = d := fun w hw => hσ w (List.mem_cons_of_mem s hw)
          have hts' : ∀ w ∈ tt, w.length = d := fun w hw => hts w (List.mem_cons_of_mem t hw)
          simp only [List.zipWith_cons_cons, foldXorWords, ih tt hlen hs' hts']
          rw [xorWord_assoc, xorWord_assoc]
          congr 1
          rw [← xorWord_assoc, xorWord_comm t (foldXorWords d ss), xorWord_assoc]

/-- Executable `σ`-shift invariance of `isCyclicTuple`: shifting every block by a cyclic tuple `σ`
preserves cyclicity. -/
theorem isCyclicTuple_zipWith_xorWord {d : Nat} {σ ts : List (List Bool)}
    (hcycσ : isCyclicTuple d σ = true) (hlen : σ.length = ts.length)
    (hσ : ∀ w ∈ σ, w.length = d) (hts : ∀ w ∈ ts, w.length = d)
    (htscyc : isCyclicTuple d ts = true) :
    isCyclicTuple d (List.zipWith xorWord σ ts) = true := by
  simp only [isCyclicTuple, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hcycσ htscyc ⊢
  constructor
  · clear htscyc hcycσ
    induction σ generalizing ts with
    | nil =>
        cases ts with
        | nil => simp [List.zipWith]
        | cons _ _ => simp at hlen
    | cons s ss ih =>
        cases ts with
        | nil => simp at hlen
        | cons t tt =>
            simp only [List.length_cons, Nat.succ.injEq] at hlen
            intro z hz
            simp only [List.zipWith_cons_cons, List.mem_cons] at hz
            rcases hz with rfl | hz
            · exact xorWord_length (hσ s List.mem_cons_self) (hts t List.mem_cons_self)
            · exact ih hlen (fun w hw => hσ w (List.mem_cons_of_mem s hw))
                (fun w hw => hts w (List.mem_cons_of_mem t hw)) z hz
  · rw [foldXorWords_zipWith σ ts hlen hσ hts, hcycσ.2, htscyc.2]
    exact xorWord_allFalse_right (by simp [allFalseWord])

/-- Executable odd-set (`LOS`) indicator bit on `(mask_i, ts_i)`: `true` iff `i ∈ I` and
`⟨η, ts_i⟩₂ = 0`, or `i ∉ I` and `⟨η, ts_i⟩₂ = 1`, which equals `Bool.xor mask_i (dotParity η ts_i)`. -/
def losBit (η : List Bool) (p : Bool × List Bool) : Bool :=
  if p.1 then !(dotParity η p.2) else dotParity η p.2

/-- Total count of active `LOS` coordinates along a masked tuple `pairs : List (Bool × List Bool)`. -/
def losCount (η : List Bool) (pairs : List (Bool × List Bool)) : Nat :=
  (pairs.map (losBit η)).count true

/-- Parity fold invariant connecting `losCount` to the `Bool.xor` sum of `mask` and `dotParity η`. -/
theorem foldr_xor_losBit (η : List Bool) (d : Nat) (pairs : List (Bool × List Bool)) :
    (pairs.map (losBit η)).foldr Bool.xor false =
      Bool.xor ((pairs.map Prod.fst).foldr Bool.xor false)
        (dotParity η (foldXorWords d (pairs.map Prod.snd))) := by
  induction pairs with
  | nil => simp [foldXorWords, dotParity_allFalse_right]
  | cons p ps ih =>
      simp only [List.map_cons, List.foldr_cons, ih, foldXorWords, dotParity_xorWord, losBit]
      cases p.1 <;> cases dotParity η p.2 <;>
        cases (ps.map Prod.fst).foldr Bool.xor false <;>
        cases dotParity η (foldXorWords d (ps.map Prod.snd)) <;> rfl

/-- If the `Bool.xor` fold of a `List Bool` is `true`, then at least one entry equals `true`. -/
theorem exists_true_of_foldr_xor_eq_true {bs : List Bool} (h : bs.foldr Bool.xor false = true) :
    1 ≤ bs.count true := by
  induction bs with
  | nil => simp at h
  | cons b bs ih =>
      cases b with
      | false =>
          simp only [List.foldr_cons, Bool.false_xor] at h
          have := ih h
          simp [this]
      | true =>
          simp only [List.count_cons_self]
          omega

/-- **Executable `List Bool` LOS Validity Theorem:**
Every cyclic tuple (`foldXorWords d = allFalseWord d`) satisfies `losCount η pairs ≥ 1` whenever
the mask fold `(pairs.map Prod.fst).foldr Bool.xor false = true` (i.e., `I` has odd cardinality). -/
theorem isCyclicTuple_losCount_pos {η : List Bool} {d : Nat} (pairs : List (Bool × List Bool))
    (hcyc : foldXorWords d (pairs.map Prod.snd) = allFalseWord d)
    (hodd : (pairs.map Prod.fst).foldr Bool.xor false = true) :
    1 ≤ losCount η pairs := by
  unfold losCount
  apply exists_true_of_foldr_xor_eq_true
  rw [foldr_xor_losBit η d pairs, hcyc, hodd, dotParity_allFalse_right]
  rfl

/-- All 4 binary cyclic tuples in `CTP(1, 3)` (`d = 1, n = 3`). -/
def ctp13Tuples : List (List (List Bool)) :=
  [ [[false], [false], [false]],
    [[false], [true], [true]],
    [[true], [false], [true]],
    [[true], [true], [false]] ]

/-- Enumerates all `2^3 = 8` binary triples in `{0, 1}^3` filtered by `isCyclicTuple 1`. -/
def all13CyclicTuples : List (List (List Bool)) :=
  let bits : List (List Bool) := [[false], [true]]
  let all3 := bits.flatMap fun a => bits.flatMap fun b => bits.map fun c => [a, b, c]
  all3.filter (isCyclicTuple 1)

/-- All 16 binary cyclic tuples in `CTP(2, 3)` (`d = 2, n = 3`). -/
def all23CyclicTuples : List (List (List Bool)) :=
  let vecs : List (List Bool) := [[false, false], [false, true], [true, false], [true, true]]
  let all3 := vecs.flatMap fun a => vecs.flatMap fun b => vecs.map fun c => [a, b, c]
  all3.filter (isCyclicTuple 2)

/-- Integer `6`-scaled values on `{w0, w100, w010, w001, w111}` matching `prop54Witness 3 3` for
`d = 3, n = 3` (`x̄` multiplied by `6` in `ℤ`). -/
def prop54ScaledVal (i : Nat) (ω : List Bool) : Int :=
  let w0 := [false, false, false]
  let w100 := [true, false, false]
  let w010 := [false, true, false]
  let w001 := [false, false, true]
  let w111 := [true, true, true]
  if i == 0 then
    if ω == w0 then 2 else if ω == w111 then 4 else 0
  else if i == 1 || i == 2 then
    if ω == w0 then 2 else
      if ω == w100 || ω == w010 || ω == w001 || ω == w111 then 1 else 0
  else 0

/-- Sum of `prop54ScaledVal` over all `8` vectors `ω ∈ 𝔽₂³` inside block `i` (`= 6` for `i < 3`). -/
def prop54ScaledBlockSum (i : Nat) : Int :=
  let bits := [false, true]
  let f2_3 := bits.flatMap fun a => bits.flatMap fun b => bits.map fun c => [a, b, c]
  (f2_3.map (prop54ScaledVal i)).sum

/-- Scaled `LOS(η, I)` value `6 * losEval η I (prop54Witness 3 3)` in `ℤ`. -/
def prop54ScaledLOS (η : List Bool) (I : List Nat) : Int :=
  let bits := [false, true]
  let f2_3 := bits.flatMap fun a => bits.flatMap fun b => bits.map fun c => [a, b, c]
  ([0, 1, 2].map fun i =>
    (f2_3.map fun ω =>
      let target := !(I.contains i)
      if dotParity η ω == target then prop54ScaledVal i ω else 0).sum).sum

/-- Decidable check that every one of the `7 × 4 = 28` nontrivial `LOS` cuts (`η ∈ 𝔽₂³ \ {0}`,
`Odd |I|`) is satisfied by `prop54Witness 3 3` (scaled value `≥ 6`). -/
def prop54All28LosHold : Bool :=
  let bits := [false, true]
  let nonzeroF2_3 := (bits.flatMap fun a => bits.flatMap fun b => bits.map fun c => [a, b, c]).filter
    (fun η => η != [false, false, false])
  let oddSubsets3 : List (List Nat) := [[0], [1], [2], [0, 1, 2]]
  nonzeroF2_3.all fun η => oddSubsets3.all fun I => decide (6 ≤ prop54ScaledLOS η I)

/-- Integer `CT`-separating witness `sep` from `prop54Witness_not_mem_fullCTP` (`sep ≤ 2` on
every cyclic triple of `𝔽₂³`, while `6 * sep(prop54Witness 3 3) = 14 > 12`). -/
def prop54SepScore (t : List (List Bool)) : Int :=
  match t with
  | [t0, t1, t2] =>
      let w0 := [false, false, false]
      let w100 := [true, false, false]
      let w010 := [false, true, false]
      let w001 := [false, false, true]
      let w111 := [true, true, true]
      let s0 : Int := if t0 == w111 then 1 else 0
      let s1 : Int :=
        if t1 == w0 || t1 == w100 || t1 == w010 || t1 == w001 then 1 else 0
      let s2 : Int :=
        if t2 == w0 || t2 == w100 || t2 == w010 || t2 == w001 then 1 else 0
      s0 + s1 + s2
  | _ => 0

/-- Decidable check verifying `sep ≤ 2` on all `64` cyclic triples of `fullCT 3 3` while achieving
`6 * sep(prop54Witness 3 3) = 14 > 12`. -/
def prop54SepCertificateOK : Bool :=
  let bits := [false, true]
  let f2_3 := bits.flatMap fun a => bits.flatMap fun b => bits.map fun c => [a, b, c]
  let all3 := f2_3.flatMap fun a => f2_3.flatMap fun b => f2_3.map fun c => [a, b, c]
  let cyc3 := all3.filter (isCyclicTuple 3)
  let w0 := [false, false, false]
  let w100 := [true, false, false]
  let w010 := [false, true, false]
  let w001 := [false, false, true]
  let w111 := [true, true, true]
  let obj :=
    (f2_3.map fun ω => if ω == w111 then prop54ScaledVal 0 ω else 0).sum +
    (f2_3.map fun ω =>
      if ω == w0 || ω == w100 || ω == w010 || ω == w001 then prop54ScaledVal 1 ω else 0).sum +
    (f2_3.map fun ω =>
      if ω == w0 || ω == w100 || ω == w010 || ω == w001 then prop54ScaledVal 2 ω else 0).sum
  (cyc3.length == 64) && (cyc3.all fun t => decide (prop54SepScore t ≤ 2)) && (obj == 14)

/-- **Executable Small-`CTP` & Combinatorial Obstruction Certificate Theorem:**
Certifies by pure kernel reduction (`decide` / `rfl`):
1. `CTP(1, 3)` equals the 4-vertex even-parity tuple set `ctp13Tuples` (`4 = 2^2` vertices).
2. `CTP(2, 3)` has exactly `16 = 4^2` cyclic tuples.
3. The `6`-scaled `prop54Witness 3 3` has block sums `[6, 6, 6]`, passes all `28` `LOS` cuts, and
   achieves `6 * sep = 14 > 12` against a separating linear form bounded by `2` on all `64` cyclic
   triples.
4. Hypersimplex/cross-polytope/`TSP(5)` vertex counts (`Choose 4 2 = 6`, `2*3 = 6`, `12` tours) are
   never powers of two `2^k`. -/
theorem fredeKM24_executable_certificates :
    (all13CyclicTuples = ctp13Tuples ∧ all13CyclicTuples.length = 4) ∧
    (all23CyclicTuples.length = 16) ∧
    (prop54ScaledBlockSum 0 = 6 ∧ prop54ScaledBlockSum 1 = 6 ∧ prop54ScaledBlockSum 2 = 6 ∧
      prop54All28LosHold = true ∧ prop54SepCertificateOK = true) ∧
    (Nat.choose (2 * 1) 1 = 2 ^ 1 ∧ Nat.choose 4 2 = 6 ∧ (¬ ∃ k : Nat, 6 = 2 ^ k) ∧
      (¬ ∃ k : Nat, 12 = 2 ^ k)) := by
  refine ⟨⟨rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl, ?_, ?_⟩, rfl, rfl, ?_, ?_⟩
  · decide
  · decide
  · rintro ⟨k, hk⟩
    have hklt : k < 3 := by
      by_contra hge
      have : 8 ≤ 2 ^ k := by
        calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      omega
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> omega
  · rintro ⟨k, hk⟩
    have hklt : k < 4 := by
      by_contra hge
      have : 16 ≤ 2 ^ k := by
        calc 16 = 2 ^ 4 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      omega
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> omega

end ExecutableBitvectors

/-! ## Section 2: `§§1–7` Synthesis Bundles (`0-Real, 0-MT, 0-Heyt, 0-BB`) -/

section StructuralBundles

/-- **`§§1–2` & `§4` Foundations, Basic Constructions, `P_n`, and `fullCTP` Facet Atlas:**
Packages the foundational `CTP`/`TP`/`BVec` correspondences from `FredeKM24CyclicTransversalCore`:
binary subspace polytopes (`Ex 1.3`), length-2 simplices (`Ex 2.1`), products (`Ex 2.3`), unit
cubes (`Ex 2.4`), `P_n = fullCTP 1 n` (`Rem 2.6`, `Rem 4.1`), face restrictions (`Rem 2.7`), linear
map lifts and rank reduction (`Rem 2.9–2.10`), cyclic shifts (`Rem 2.12`, `Rem 4.3`), `LOS` vertex
characterization (`Prop 4.2`), and full-dimensionality + exact facet classification (`Thm 4.4.2–4.4.4`,
and the `1, 3` non-facet witness). -/
theorem fredeKM24_foundations_and_even_atlas :
    (∀ {d n : Nat} (M : Matrix (Fin d) (Fin n) (ZMod 2)),
      (∀ i : Fin n, (fun r => M r i) ≠ 0) →
      AffIso (binarySubspacePolytope M) (CTP (bspBlockConfig M))) ∧
    (∀ {d : Nat} (B : BlockConfig d 2),
      AffIso (CTP B) (stdSimplex (B.blocks 0 ∩ B.blocks 1).card)) ∧
    (∀ {d1 n1 d2 n2 : Nat} (B1 : BlockConfig d1 n1) (B2 : BlockConfig d2 n2),
      AffIso (CTP (B1.prod B2)) (CTP B1 ×ˢ CTP B2)) ∧
    (∀ q : Nat, AffIso (unitCube q) (CTP (cubeBlockConfig q)) ∧ (cubeBlockConfig q).size = 4 * q) ∧
    (∀ n : Nat, AffIso (fullCTP 1 n) (parityPolytope n)) ∧
    (∀ {d n : Nat} (B : BlockConfig d n),
      AffIso (fullCTP d n ∩ (subspaceL B : Set (FullVec d n))) (CTP B) ∧
      ∃ B' : BlockConfig B.rank n,
        B'.size = B.size ∧ AffIso (CTP B) (CTP B') ∧
        AffIso (CTP B) (fullCTP B.rank n ∩ (subspaceL B' : Set (FullVec B.rank n)))) ∧
    (∀ {d n : Nat} {σ : Fin n → F2Vec d}, IsCyclic σ → ∀ B : BlockConfig d n,
      shiftVecEquiv σ B '' CTP B = CTP (B.shift σ) ∧ AffIso (CTP B) (CTP (B.shift σ))) ∧
    (∀ {d n : Nat} (B : BlockConfig d n),
      CTP B = convexHull ℚ {x ∈ TP B |
        (∀ c : BCoord B, x c = 0 ∨ x c = 1) ∧
        ∀ k : Fin d, ∀ I : Finset (Fin n), Odd I.card → 1 ≤ losEvalB B (f2Unit k) I x}) ∧
    (∀ {d n : Nat}, 1 ≤ d → 3 ≤ n →
      PY84DPFacets.IsFullDim (ctpRedVerts d n) ∧
      (¬ (d = 1 ∧ n = 3) → ∀ (i0 : Fin n) (ω0 : F2Vec d),
        PY84DPFacets.IsFacet (ctpRedVerts d n)
          (redIneqVec d n (nonnegFullVec i0 ω0)) (redIneqRhs n (nonnegFullVec i0 ω0) 0)) ∧
      (∀ {η : F2Vec d} (_hη : η ≠ 0) {I : Finset (Fin n)} (_hI : Odd I.card),
        PY84DPFacets.IsFacet (ctpRedVerts d n)
          (redIneqVec d n (losVec η I)) (redIneqRhs n (losVec η I) 1))) ∧
    (∀ (i0 : Fin 3) (ω0 : F2Vec 1),
      ¬ PY84DPFacets.IsFacet (ctpRed 1 3)
        (redIneqVec 1 3 (nonnegFullVec i0 ω0)) (redIneqRhs 3 (nonnegFullVec i0 ω0) 0)) :=
  ⟨fun M h => ex_1_3_bsp_affIso_ctp M h,
   fun B => ex_2_1_length_two_simplex B,
   fun B1 B2 => ex_2_3_prod_affIso B1 B2,
   fun q => ex_2_4_cube_affIso q,
   fun n => rem_2_6_ctp_one_affIso_even n,
   fun B => ⟨rem_2_7_face_iso B, rem_2_10_rank_face_iso B⟩,
   fun hσ B => rem_2_12_cyclic_shift hσ B,
   fun B => prop_4_2_los_characterization B,
   fun hd hn =>
     ⟨(thm_4_4_2_dim_fullCTP hd hn).1,
      fun hdn i0 ω0 => (thm_4_4_3_nonneg_isFacet hd hn hdn i0 ω0).1,
      fun {_} hη {_} hI => (thm_4_4_4_los_isFacet hd hn hη hI).1⟩,
   fun i0 ω0 => not_isFacet_nonneg_one_three i0 ω0⟩

open Classical in
/-- **`§3` Combinatorial & Complexity-Theoretic Universality and Non-Representability Atlas:**
Packages all `Section 3` theorems from `FredeKM24CGRankAndKummerCore`:
`SAT`/`3-SAT`/`k-SAT` extended formulations (`Thm 3.2`, `Cor 3.3`, `Cor 3.4`), `InNP` cubic-DAG `CT`
reduction (`Thm 3.6`), set-packing / `STAB` / matching / perfect-matching affine isomorphisms
(`Thm 3.8`, `Thm 3.9`, `Cor 3.10`), midpoint power-of-two obstruction (`Thm 3.11`, `Rem 3.12`), and
non-representability of hypersimplices `Δ(r, 2r)` (`r ≥ 2`, vs. `r = 1` counterexample), cross
polytopes (`2d ≠ 2^k`, `dim = 3`), and `TSP(5)` (`Ex 3.15`). -/
theorem fredeKM24_combinatorial_hardness_atlas :
    (∀ {q : Nat} (φ : KSATFormula q 3),
      IsProjExt (satPolytope φ) (ctpFin (satBlockConfig φ)) ∧
      (∀ idx, ((satBlockConfig φ).blocks idx).card ≤ 7) ∧
      (satBlockConfig φ).size ≤ 4 * q + 7 * φ.clauses.length ∧
      (φ.IsSatisfiable ↔ (CT (satBlockConfig φ)).Nonempty)) ∧
    (∀ {q k : Nat} (φ : KSATFormula q k),
      IsProjExt (satPolytope φ) (ctpFin (satBlockConfig (kSatTo3Sat φ))) ∧
      (∀ idx, ((satBlockConfig (kSatTo3Sat φ)).blocks idx).card ≤ 7) ∧
      (φ.IsSatisfiable ↔ (CT (satBlockConfig (kSatTo3Sat φ))).Nonempty)) ∧
    (∀ {U q : Nat} (inst : SetPackingInst U q),
      AffIso (packPolytope inst) (ctpFin (packBlockConfig inst))) ∧
    (∀ G : FinGraph,
      AffIso (stabPolytope G) (ctpFin (packBlockConfig (stabPackingInst G))) ∧
      AffIso (matchingPolytope G) (ctpFin (packBlockConfig (matchPackingInst G)))) ∧
    (∀ (G : FinGraph) (hnoIso : ∀ v : Fin G.n, ∃ w : Fin G.n, G.hasEdge v.val w.val = true),
      AffIso (perfMatchingPolytope G) (ctpFin (perfMatchBlockConfig G hnoIso))) ∧
    (∀ {E : Type} [AddCommGroup E] [Module ℚ E] [DecidableEq E]
        (Verts : Finset E) (_hExt : ∀ w ∈ Verts, IsExtremePoint (convexHull ℚ (Verts : Set E)) w)
        {d n : Nat} (B : BlockConfig d n) (_hIso : AffIso (convexHull ℚ (Verts : Set E)) (ctpFin B))
        {u v : E} (_hu : u ∈ Verts) (_hv : v ∈ Verts),
        ∃ k : Nat,
          (Finset.univ.filter fun w : Verts => w.1 ∈ carrierFinset Verts ((1 / 2 : ℚ) • (u + v))).card = 2 ^ k) ∧
    (∀ {r d n : Nat} (_hr : 2 ≤ r) (B : BlockConfig d n),
      ¬ Nonempty (AffIso (uPolytope r) (ctpFin B))) ∧
    (Nat.choose (2 * 1) 1 = 2 ^ 1 ∧
      Nonempty (AffIso (uPolytope 1) (ctpFin (fullBlockConfig 1 2)))) ∧
    (∀ {m n : Nat} (B : BlockConfig m n),
      ¬ Nonempty (AffIso (crossPolytope 3) (CTP B)) ∧
      ¬ Nonempty (AffIso (tspPolytope 5) (ctpFin B))) :=
  ⟨fun φ => cor_3_3_threeSat_ctp φ,
   fun φ =>
     ⟨(cor_3_4_kSat_reduces_to_threeSat_ctp φ).1,
      (cor_3_4_kSat_reduces_to_threeSat_ctp φ).2.1,
      (cor_3_4_kSat_reduces_to_threeSat_ctp φ).2.2.2⟩,
   fun inst => thm_3_8_pack_affIso_ctpFin inst,
   fun G => ⟨(thm_3_8_stab_affIso_ctpFin G).1, thm_3_9_matching_affIso_ctpFin G⟩,
   fun G hnoIso => cor_3_10_perfMatching_affIso_ctpFin G hnoIso,
   fun {_E} _ _ _ Verts hExt {_d _n} B hIso {_u _v} hu hv =>
     thm_3_11_affIso_ctpFin_midpoint_pow_two Verts hExt B hIso hu hv,
   fun hr B => cor_3_13_hypersimplex_not_affIso_ctpFin hr B,
   ⟨cor_3_13_r_eq_1_counterexample.1, cor_3_13_r_eq_1_counterexample.2.2⟩,
   fun B => ⟨ex_3_14_crossPolytope_dim3 B, ex_3_15_tsp5_not_affIso_ctpFin B⟩⟩

/-- **`§§5–7` Rank-2 `LOS`, `FLX` Flow Extended Formulation, and `RP_r(B)` Hierarchy Atlas:**
Packages `FredeKM24Rank2LOSAndFLXTheorem`:
`rank ≤ 2` `CTP = losPolytope` (`Cor 5.2`, `Thm 5.3`), the `d ≥ 3, n ≥ 3` strict gap (`Prop 5.4`),
`FLX` extended formulations of size `≤ 2^rank * size` (`Thm 6.1`), `RP_r(B)` finite-quotient and
rationality (`Rem 7.4`, `Prop 7.6`, `Rem 7.7`), `RP_2 = RP_1 = losPolytope` vs. strict `RP_3 ⊂ RP_2`
(`Cor 7.8`, `Thm 7.9`, `Rem 7.10`), `RP_r` `FLX` extended formulation (`Rem 7.12`), and the `CT`-rank
dichotomy (`Cor 7.13`: no rank `2`, rank `≤ 1` = `LOS` valid, counterexamples at `(1, 3)` and
`(2, 4)`). -/
theorem fredeKM24_rank_hierarchy_and_flx_atlas :
    (∀ {d n : Nat} (B : BlockConfig d n), B.rank ≤ 2 → CTP B = losPolytope B) ∧
    (∀ {d n : Nat}, 3 ≤ d → 3 ≤ n →
      fullCTP d n ⊂ fullLosPolytope d n ∧ CTP (fullBlockConfig d n) ≠ losPolytope (fullBlockConfig d n)) ∧
    (∀ {d n : Nat} (B : BlockConfig d n),
      ∃ (m : Nat) (Q : Set (Fin m → ℚ)),
        IsProjExt (CTP B) Q ∧
        RationalPolyhedronBitSizeCore.IsRationalPolyhedron Q ∧
        m ≤ 2 ^ B.rank * B.size) ∧
    (∀ {d n : Nat} (r : Nat) (B : BlockConfig d n),
      rankRelax r B = rankRelax (min r d) B ∧
      RationalPolyhedronBitSizeCore.IsRationalPolyhedron ((toFinVec B) '' rankRelax r B) ∧
      ∃ (M : Nat) (Q : Set (Fin M → ℚ)),
        IsProjExt ((toFinVec B) '' rankRelax r B) Q ∧
        RationalPolyhedronBitSizeCore.IsRationalPolyhedron Q ∧
        M ≤ B.size + Fintype.card (F2Vec d →ₗ[ZMod 2] F2Vec (min r d)) * (2 ^ (min r d) * B.size)) ∧
    (∀ {d n : Nat} (B : BlockConfig d n),
      rankRelax 2 B = losPolytope B ∧ rankRelax 2 B = rankRelax 1 B) ∧
    (∀ {d n : Nat}, 3 ≤ d → 3 ≤ n →
      rankRelax 3 (fullBlockConfig d n) ⊂ rankRelax 2 (fullBlockConfig d n)) ∧
    (∀ {d n : Nat} (B : BlockConfig d n) (a : BVec B) (β : ℚ), ¬ HasCTRank B a β 2) ∧
    (∀ {d n : Nat} (B : BlockConfig d n) (a : BVec B) (β : ℚ),
      HasCTRankValid B a β 1 ↔ ∀ x ∈ losPolytope B, (∑ c : BCoord B, a c * x c) ≤ β) ∧
    (∃ (B_inc : BlockConfig 1 3) (a : BVec B_inc) (β : ℚ),
      IsLOSCut B_inc a β ∧ HasCTRank B_inc a β 0) ∧
    (∃ (B_prod2 : BlockConfig 2 4) (a : BVec B_prod2) (β : ℚ),
      HasCTRank B_prod2 a β 1 ∧ ¬ IsLOSCut B_prod2 a β) :=
  ⟨fun B h => thm_5_3_rank_two_ctp_eq_los B h,
   fun hd hn => prop_5_4_rank_three_strict_subset hd hn,
   fun B => thm_6_1_flx B,
   fun r B =>
     ⟨(prop_7_6_rankRelax_fin r B).1, (prop_7_6_rankRelax_fin r B).2,
      rem_7_12_full_rankRelax_ext_form r B⟩,
   fun B => thm_7_9_rankRelax_two_eq_one B,
   fun hd hn => (rem_7_10_rankRelax_three_strict hd hn).1,
   cor_7_13_ct_rank.1,
   cor_7_13_ct_rank.2.1,
   cor_7_13_ct_rank.2.2.1,
   cor_7_13_ct_rank.2.2.2⟩

end StructuralBundles

/-! ## Section 3: Master Anchor Bridges & Grand Unified Capstone -/

section MasterBridges

/-- **Master Bridge A (`RationalPolyhedronBitSizeCore`):**
Connects `FredeKM24` `CTP`, `FLX`, and `RP_r(B)` polyhedra directly to Schrijver's rational and
integer polyhedron bit-size bounds (`IsIntegerPolyhedron`, `IsRationalPolyhedron`, `vertexSize`,
`facetSize`, `schrijver_rational_vrep_bitSize_bound`, `schrijver_vrep_to_hrep_bitSize_bound`):
1. Every `ctpFin B` is an integer (hence rational) polyhedron with `vertexSize (ctpFin B) ≤ 3 * B.size`
   and explicit polynomial-bounded `FLX` rational extended formulation of ambient dimension
   `≤ 2 ^ B.rank * B.size`.
2. Every rank-`r` relaxation `toFinVec B '' rankRelax r B` is a rational polyhedron yielding an
   explicit Minkowski–Weyl generator pair `(x, y)` bounded by `4 * B.size ^ 2 * facetSize P` via
   `isLeast_facetSize` + `schrijver_rational_vrep_bitSize_bound`.
3. Every `P = conv(x) + cone(y)` satisfies Schrijver's V-to-H complexity bound
   `facetSize P ≤ 4 * n ^ 2 * ψ`. -/
theorem fredeKM24_schrijver_bitSize_bridge :
    (∀ {d n : Nat} (B : BlockConfig d n),
      IsIntegerPolyhedron (ctpFin B) ∧
      RationalPolyhedronBitSizeCore.IsRationalPolyhedron (ctpFin B) ∧
      vertexSize (ctpFin B) ≤ 3 * B.size ∧
      ∃ (m : Nat) (Q : Set (Fin m → ℚ)),
        IsProjExt (CTP B) Q ∧
        RationalPolyhedronBitSizeCore.IsRationalPolyhedron Q ∧
        m ≤ 2 ^ B.rank * B.size) ∧
    (∀ {d n : Nat} (r : Nat) (B : BlockConfig d n),
      let P : Set (Fin B.size → ℚ) := (toFinVec B) '' rankRelax r B
      RationalPolyhedronBitSizeCore.IsRationalPolyhedron P ∧
      ∃ (k l : Nat) (x : Fin k → Fin B.size → ℚ) (y : Fin l → Fin B.size → ℤ),
        P = convexHull ℚ (Set.range x) +
          (PointedCone.hull ℚ (Set.range fun j => intVecToRat (y j)) : Set (Fin B.size → ℚ)) ∧
        (∀ i, vecBitSize (x i) ≤ 4 * B.size ^ 2 * facetSize P) ∧
        (∀ j, vecBitSize (intVecToRat (y j)) ≤ 4 * B.size ^ 2 * facetSize P) ∧
        (∀ j, ∀ z ∈ P, z + intVecToRat (y j) ∈ P)) ∧
    (∀ {n k l : Nat} (x : Fin k → Fin n → ℚ) (y : Fin l → Fin n → ℚ) (ψ : Nat),
      n ≤ ψ → (∀ i, vecBitSize (x i) ≤ ψ) → (∀ j, vecBitSize (y j) ≤ ψ) →
      let P : Set (Fin n → ℚ) :=
        convexHull ℚ (Set.range x) + (PointedCone.hull ℚ (Set.range y) : Set (Fin n → ℚ))
      RationalPolyhedronBitSizeCore.IsRationalPolyhedron P ∧
      (0 < k → facetSize P ≤ 4 * n ^ 2 * ψ)) := by
  refine ⟨fun B => ⟨ctpFin_isIntegerPolyhedron B, ctpFin_isRationalPolyhedron B,
      ctpFin_vertexSize_le B, thm_6_1_flx B⟩,
    fun r B => ?_,
    fun x y ψ hnψ hx hy => ?_⟩
  · dsimp only
    have hrat := (prop_7_6_rankRelax_fin r B).2
    have hleast := isLeast_facetSize hrat
    exact ⟨hrat, schrijver_rational_vrep_bitSize_bound hleast.1⟩
  · have hsv := schrijver_vrep_to_hrep_bitSize_bound x y ψ hnψ hx hy
    exact ⟨hsv.1, hsv.2.1⟩

/-- **Master Bridge B (`PY84PolytopeFacetsAndCriticalityCore`):**
Connects `FredeKM24` polyhedral facet geometry directly to `PY84DPFacets` (`INDSET_RANK_FACET`):
1. For every graph `G`, `stabPolytope G = convexHull ℚ (indSetVerts G)` is full-dimensional
   (`isFullDim_indSetVerts`), affinely isomorphic to `ctpFin (packBlockConfig (stabPackingInst G))`
   (`blocks` size `≤ 3`), with Chvátal–Padberg clique facets characterized by maximal cliques and
   rank inequalities `∑ x_i ≤ k` unconditionally in `D^P` (`indSetRankFacetLang_inDP`, `D^P`-complete
   under `NP`-hardness of `SAT`).
2. Inside `fullCTP d n` (`1 ≤ d`, `3 ≤ n`, `(d, n) ≠ (1, 3)`), `ctpRedVerts d n` is unconditionally
   full-dimensional and its `CT`-rank-`0` / `CT`-rank-`1` `PY84DPFacets.IsFacet` inequalities are
   precisely characterized by nonnegativity constraints and positive multiples of `LOS` cuts
   (`cor_7_13_fullBlock_facet`), alongside the even-parity facet characterization `rem_4_1_even_facets`. -/
theorem fredeKM24_py84_facets_bridge :
    (∀ G : FinGraph,
      stabPolytope G = convexHull ℚ (indSetVerts G) ∧
      PY84DPFacets.IsFullDim (indSetVerts G) ∧
      AffIso (stabPolytope G) (ctpFin (packBlockConfig (stabPackingInst G))) ∧
      (∀ idx, ((packBlockConfig (stabPackingInst G)).blocks idx).card ≤ 3) ∧
      (∀ {C : Finset (Fin G.n)}, G.isClique C →
        (PY84DPFacets.IsFacet (indSetVerts G) (indVec C) 1 ↔ G.isMaximalClique C))) ∧
    (∀ {G : FinGraph}, 1 ≤ G.n → ∀ k : Nat,
      PY84DPFacets.IsFacet (indSetVerts G) (fun _ => 1) (k : ℚ) ↔
        1 ≤ k ∧ G.exactIndSet k ∧
        ∃ S : Fin G.n → Finset (Fin G.n),
          (∀ i, G.isIndSet (S i) ∧ (S i).card = k) ∧
          AffineIndependent ℚ (fun i => indVec (S i))) ∧
    (InDP indSetRankFacetLang ∧
      (IsNPHard satLang → IsDPComplete indSetRankFacetLang)) ∧
    (∀ {d n : Nat}, 1 ≤ d → 3 ≤ n → ¬(d = 1 ∧ n = 3) →
      PY84DPFacets.IsFullDim (ctpRedVerts d n) ∧
      (∀ (i0 : Fin n) (ω0 : F2Vec d),
        PY84DPFacets.IsFacet (ctpRedVerts d n)
          (redIneqVec d n (nonnegFullVec i0 ω0)) (redIneqRhs n (nonnegFullVec i0 ω0) 0) ∧
        HasCTRank (fullBlockConfig d n) (redToBVec (redIneqVec d n (nonnegFullVec i0 ω0)))
          (redIneqRhs n (nonnegFullVec i0 ω0) 0) 0) ∧
      (∀ (a : Fin (ctpRedDim d n) → ℚ) (β : ℚ),
        (PY84DPFacets.IsFacet (ctpRedVerts d n) a β ∧
          HasCTRank (fullBlockConfig d n) (redToBVec a) β 1) ↔
        ∃ (c : ℚ) (η : F2Vec d) (I : Finset (Fin n)), 0 < c ∧ η ≠ 0 ∧ Odd I.card ∧
          a = c • redIneqVec d n (losVec η I) ∧ β = c * redIneqRhs n (losVec η I) 1)) ∧
    (∀ {n : Nat}, 3 ≤ n →
      PY84DPFacets.IsFullDim (parityPolytope n) ∧
      ∀ I : Finset (Fin n), Odd I.card →
        PY84DPFacets.IsFacet (parityPolytope n) (fun j => if j ∈ I then 1 else -1) ((I.card : ℚ) - 1)) :=
  ⟨fun G =>
     ⟨rfl, isFullDim_indSetVerts G, (thm_3_8_stab_affIso_ctpFin G).1,
      (thm_3_8_stab_affIso_ctpFin G).2, fun hC => isFacet_cliqueIneq_iff_isMaximalClique hC⟩,
   fun hG k => isFacet_rank_iff hG k,
   ⟨indSetRankFacetLang_inDP, fun h => indSetRankFacetLang_dpComplete_of_sat_npHard h⟩,
   fun hd hn hdn =>
     ⟨(thm_4_4_2_dim_fullCTP hd hn).1, (cor_7_13_fullBlock_facet hd hn hdn).1,
      (cor_7_13_fullBlock_facet hd hn hdn).2⟩,
   fun hn => ⟨(rem_4_1_even_facets hn).1, (rem_4_1_even_facets hn).2.2⟩⟩

/-- Direct Cook–Levin bridge equating `SATCertificate.satWord` of a compiled verifier tableau word
with emptiness of `CT` on the induced `3`-SAT block configuration (`npVerifier3SAT`). -/
theorem satWord_compileTableauWord_iff_ct_nonempty (p : BinaryMachine.Program)
    (y : SATCertificate.Word) (W T : Nat) :
    SATCertificate.satWord (SATCertificate.compileTableauWord p y W T) = true ↔
      (CT (satBlockConfig (npVerifier3SAT p y 0 W T))).Nonempty := by
  have hproj := (thm_3_6_np_verifier_proj_ctp p y 0 W T).1
  rcases hproj with ⟨π, hπ⟩
  have hne_np : (npVerifierPolytope p y 0 W T).Nonempty ↔
      (ctpFin (satBlockConfig (npVerifier3SAT p y 0 W T))).Nonempty := by
    rw [← hπ]
    exact ⟨fun ⟨_, ⟨q, hq, _⟩⟩ => ⟨q, hq⟩, fun ⟨q, hq⟩ => ⟨π q, q, hq, rfl⟩⟩
  have hne_ct : (ctpFin (satBlockConfig (npVerifier3SAT p y 0 W T))).Nonempty ↔
      (CT (satBlockConfig (npVerifier3SAT p y 0 W T))).Nonempty := by
    rw [ctpFin_eq_convexHull, convexHull_nonempty_iff, Set.image_nonempty]
    constructor
    · rintro ⟨ξ, hξ⟩
      exact ⟨ξ, (mem_ctFinset_iff _ _).mp hξ⟩
    · rintro ⟨ξ, hξ⟩
      exact ⟨ξ, (mem_ctFinset_iff _ _).mpr hξ⟩
  have hne_w : (npVerifierPolytope p y 0 W T).Nonempty ↔
      ∃ w : SATCertificate.Word, w.length = W ∧ BinaryMachine.evaluate p (y ++ w) T = some true := by
    unfold npVerifierPolytope
    rw [convexHull_nonempty_iff]
    constructor
    · rintro ⟨_, ⟨x, w, hw, hev, _⟩⟩
      rw [show List.ofFn x = [] by simp] at hev
      exact ⟨w, hw, hev⟩
    · rintro ⟨w, hw, hev⟩
      refine ⟨boolToRatVec (Fin.elim0 : Fin 0 → Bool),
        Fin.elim0, w, hw, ?_, rfl⟩
      simpa using hev
  rw [SATCertificate.satWord_compileTableauWord_iff, ← hne_w, hne_np, hne_ct]

/-- **Master Bridge C (`SATCertificate`, `0-Real, 0-MT, 0-Heyt, 0-BB`):**
Unifies `SATCertificate`'s Cook–Levin `Word` reduction (`inNP_polyPrimrecReduces_satWord`,
`satWord_compileTableauWord_iff`, `compileTableauWord_length_le`) with `FredeKM24` `Theorem 3.2` /
`Corollaries 3.3–3.4` / `Theorem 3.6`, demonstrating that every `InNP` language reduces both to
`satWord` (`PolyPrimrecReduces`) and to polynomial-size `CT` non-emptiness with max block size `≤ 7`
and cubic DAG bounds. -/
theorem fredeKM24_sat_certificate_bridge :
    (∀ (p : BinaryMachine.Program) (y : SATCertificate.Word) (W T : Nat),
      (SATCertificate.satWord (SATCertificate.compileTableauWord p y W T) = true ↔
        (CT (satBlockConfig (npVerifier3SAT p y 0 W T))).Nonempty) ∧
      (SATCertificate.compileTableauWord p y W T).length ≤
        91000000 * (p.length + y.length + W + T + 1) ^ 6 ∧
      (∀ idx, ((satBlockConfig (npVerifier3SAT p y 0 W T)).blocks idx).card ≤ 7)) ∧
    (∀ {L : SATCertificate.Word → Bool}, SATCertificate.InNP L →
      SATCertificate.PolyPrimrecReduces L SATCertificate.satWord ∧
      ∃ (p : BinaryMachine.Program) (cw kw ct kt : Nat),
        ∀ y : SATCertificate.Word,
          let W := cw * (y.length + 1) ^ kw
          let T := ct * (y.length + 1) ^ kt
          let ψ := npVerifier3SAT p y 0 W T
          (L y = true ↔ (CT (satBlockConfig ψ)).Nonempty) ∧
            (∀ idx, ((satBlockConfig ψ).blocks idx).card ≤ 7) ∧
            (SATCertificate.tableauDAG p y (0 + W) T).1.length ≤
              1320 * (p.length + y.length + W + T + 1) ^ 3) ∧
    (∀ {q k : Nat} (φ : KSATFormula q k),
      IsProjExt (satPolytope φ) (ctpFin (satBlockConfig φ)) ∧
      IsProjExt (satPolytope φ) (ctpFin (satBlockConfig (kSatTo3Sat φ))) ∧
      (∀ idx, ((satBlockConfig (kSatTo3Sat φ)).blocks idx).card ≤ 7)) :=
  ⟨fun p y W T =>
     ⟨satWord_compileTableauWord_iff_ct_nonempty p y W T,
      SATCertificate.compileTableauWord_length_le p y W T,
      (thm_3_6_np_verifier_proj_ctp p y 0 W T).2.1⟩,
   fun hL => ⟨SATCertificate.inNP_polyPrimrecReduces_satWord hL, thm_3_6_inNP_reduces_to_ctp hL⟩,
   fun φ =>
     ⟨thm_3_2_satPolytope_isProjExt_ctpFin φ,
      (cor_3_4_kSat_reduces_to_threeSat_ctp φ).1,
      (cor_3_4_kSat_reduces_to_threeSat_ctp φ).2.1⟩⟩

/-- **Grand Unified Frede–Kaibel–Merkert Atlas (`fredeKM24_binary_cyclic_transversal_atlas`):**
Simultaneously packages:
1. Executable pure `Nat`/`Int`/`Bool`/`List` `σ`-shift & `LOS` parity laws + decidable small `CTP`
   witnesses (`fredeKM24_executable_certificates`);
2. Structural `§§1–2, §4` foundations & `fullCTP` facets (`fredeKM24_foundations_and_even_atlas`);
3. `§3` `CT`-universality & `2^k`-midpoint obstructions (`fredeKM24_combinatorial_hardness_atlas`);
4. `§§5–7` rank-`2` `LOS`, `FLX` flows, & `RP_r(B)` hierarchy (`fredeKM24_rank_hierarchy_and_flx_atlas`);
5. Master cross-anchor bridges to Schrijver bit-size bounds (`RationalPolyhedronBitSizeCore`),
   `INDSET_RANK_FACET ∈ D^P` (`PY84DPFacets`), and `SATCertificate` (`compileTableauWord` / `InNP`). -/
theorem fredeKM24_binary_cyclic_transversal_atlas :
    ((∀ {η : List Bool} {d : Nat} (pairs : List (Bool × List Bool)),
        foldXorWords d (pairs.map Prod.snd) = allFalseWord d →
        (pairs.map Prod.fst).foldr Bool.xor false = true →
        1 ≤ losCount η pairs) ∧
      (all13CyclicTuples = ctp13Tuples ∧ all23CyclicTuples.length = 16 ∧
        prop54All28LosHold = true ∧ prop54SepCertificateOK = true)) ∧
    (∀ {d n : Nat} (B : BlockConfig d n),
      (B.rank ≤ 2 → CTP B = losPolytope B) ∧
      (∀ r : Nat, rankRelax 2 B = losPolytope B ∧ rankRelax 2 B = rankRelax 1 B ∧
        rankRelax r B = rankRelax (min r d) B) ∧
      (∃ (m : Nat) (Q : Set (Fin m → ℚ)),
        IsProjExt (CTP B) Q ∧
        RationalPolyhedronBitSizeCore.IsRationalPolyhedron Q ∧
        m ≤ 2 ^ B.rank * B.size ∧
        IsIntegerPolyhedron (ctpFin B) ∧
        vertexSize (ctpFin B) ≤ 3 * B.size)) ∧
    (∀ {d n : Nat}, 3 ≤ d → 3 ≤ n →
      fullCTP d n ⊂ fullLosPolytope d n ∧
      rankRelax 3 (fullBlockConfig d n) ⊂ rankRelax 2 (fullBlockConfig d n)) ∧
    (∀ {d n : Nat} (B : BlockConfig d n) (a : BVec B) (β : ℚ), ¬ HasCTRank B a β 2) ∧
    (∀ G : FinGraph,
      AffIso (stabPolytope G) (ctpFin (packBlockConfig (stabPackingInst G))) ∧
      PY84DPFacets.IsFullDim (indSetVerts G) ∧
      InDP indSetRankFacetLang) ∧
    (∀ {L : SATCertificate.Word → Bool}, SATCertificate.InNP L →
      SATCertificate.PolyPrimrecReduces L SATCertificate.satWord ∧
      ∃ (p : BinaryMachine.Program) (cw kw ct kt : Nat),
        ∀ y : SATCertificate.Word,
          let W := cw * (y.length + 1) ^ kw
          let T := ct * (y.length + 1) ^ kt
          L y = true ↔ (CT (satBlockConfig (npVerifier3SAT p y 0 W T))).Nonempty) := by
  refine ⟨⟨fun pairs hc ho => isCyclicTuple_losCount_pos pairs hc ho,
      fredeKM24_executable_certificates.1.1, fredeKM24_executable_certificates.2.1,
      fredeKM24_executable_certificates.2.2.1.2.2.2.1,
      fredeKM24_executable_certificates.2.2.1.2.2.2.2⟩,
    fun B => ⟨thm_5_3_rank_two_ctp_eq_los B,
      fun r => ⟨(thm_7_9_rankRelax_two_eq_one B).1, (thm_7_9_rankRelax_two_eq_one B).2,
        (prop_7_6_rankRelax_fin r B).1⟩,
      by
        obtain ⟨m, Q, hP, hQ, hm⟩ := thm_6_1_flx B
        exact ⟨m, Q, hP, hQ, hm, ctpFin_isIntegerPolyhedron B, ctpFin_vertexSize_le B⟩⟩,
    fun hd hn => ⟨(prop_5_4_rank_three_strict_subset hd hn).1,
      (rem_7_10_rankRelax_three_strict hd hn).1⟩,
    cor_7_13_ct_rank.1,
    fun G => ⟨(thm_3_8_stab_affIso_ctpFin G).1, isFullDim_indSetVerts G, indSetRankFacetLang_inDP⟩,
    fun hL => ?_⟩
  obtain ⟨p, cw, kw, ct, kt, hspec⟩ := thm_3_6_inNP_reduces_to_ctp hL
  exact ⟨SATCertificate.inNP_polyPrimrecReduces_satWord hL,
    p, cw, kw, ct, kt, fun y => (hspec y).1⟩

end MasterBridges

end PNP.FredeKM24SimplexCutsAtlas
