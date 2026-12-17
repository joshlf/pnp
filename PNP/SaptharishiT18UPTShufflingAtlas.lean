/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SaptharishiT18UPTFoundationsCore
import PNP.SaptharishiT18UPTDepthReductionCore
import PNP.SaptharishiT18UPTDegreeAndWidthCore
import PNP.SaptharishiT18BIWAHittingSetTheorem
import PNP.SaptharishiT18MovingPalindromeLBTheorem

/-!
# Saptharishi–Tengse (FSTTCS 2018) Shuffling Parse-Tree Atlas

Unified top-level entrypoint collecting the complete formalization of Saptharishi & Tengse,
*On Shuffling the Parse Trees of Algebraic Circuits* (FSTTCS 2018, `doi:10.4230/LIPIcs.FSTTCS.2018.6` /
`arXiv:1709.03068v2`):

1. **Structural Foundations (`SaptharishiT18UPTFoundationsCore`)**:
   parse shapes (`ParseShape`), canonical WLOG typing (`lemma27_canonical_wlog`), tree decomposition
   (`lemma28_parse_tree_to_p_product`), and parse-tree shuffling (`shufflePoly`, `UPTCircuit`).
2. **Depth Reduction (`SaptharishiT18UPTDepthReductionCore`)**:
   `O(log d)`-depth balanced reduction (`lemma32_depth_red_to_otimes`), shuffling equivalence
   (`lemma36_otimes_to_shuffling`), and full `Theorem 1.4` (`theorem14_upt_depth_reduction`).
3. **Degree, Width, and SML Translation (`SaptharishiT18UPTDegreeAndWidthCore`)**:
   skew-free `NCFieldCircuit` realization (`theorem14_to_ncFieldCircuit`), quasipolynomial `NCABP`
   width (`corollary37_upt_to_ncabp`), and `Observation C.3` / `UPTSML` translation
   (`obsC3_upt_to_uptSML`, `theorem14_to_uptSML`).
4. **Hitting Sets via BIWA (`SaptharishiT18BIWAHittingSetTheorem`)**:
   Erdős prime-counting lower bound (`pi_lower_bound_4B2`), bounded-independence weighted assignment
   hitting set (`theorem58_biwa_uptSML_hitting_set`), and main `Theorem 1.1`
   (`theorem11_upt_hitting_set`, `theorem11_upt_hitting_set_of_size`).
5. **Moving Palindrome Separation (`SaptharishiT18MovingPalindromeLBTheorem`)**:
   `O(d * n)` skew `NCFieldCircuit` upper bound (`palMovCircuit_spec`) vs. exponential `n ^ (d / 600)`
   `UPT` preimage-width and size lower bound (`claimB2_cut_rank_ge`, `claimB3_cut_exists`,
   `lemmaB4_window_pos_exists`, `theoremB1_moving_palindrome_width_lb`,
   `theoremB1_moving_palindrome_lb`, `theoremB1_moving_palindrome_size_lb`).
-/

namespace PNP.SaptharishiT18UPTShufflingAtlas

open PNP.Nisan91NonCommABPCore
open PNP.SaptharishiT18UPTFoundationsCore
open PNP.SaptharishiT18UPTDepthReductionCore
open PNP.SaptharishiT18UPTDegreeAndWidthCore
open PNP.SaptharishiT18BIWAHittingSetTheorem
open PNP.SaptharishiT18MovingPalindromeLBTheorem

/-- Combined **Depth-Reduction & Simulation Package (`Theorem 1.4`, `Corollary 3.7`, `Obs. C.3`)**:
any `UPTCircuit` `C` of shape `T` and preimage-width `w` with a valid parse tree admits:
(1) a depth-reduced `O(log d)`-depth parse-equivalent `UPTCircuit` after permuting leaf inputs,
(2) a small-depth `NCFieldCircuit`, (3) a quasipolynomial `NCABP`, and (4) a set-multilinear
`UPTSMLCircuit` computing the commutative/set-multilinear image `fsPsi C.evalPoly`. -/
theorem theorem14_upt_simulation_atlas {F : Type*} [CommSemiring F] {n : Nat}
    (C : UPTCircuit F n) (T : ParseShape) (w : Nat)
    (hUPT : IsUPT C T w) (hout : ∃ pt, ValidPT C C.out pt) :
    (∃ σ : Equiv.Perm (Fin T.leafCount), ∃ C' S typeOf',
      S.leafCount = T.leafCount ∧
      TypedUPT C' S typeOf' (w ^ 3) ∧
      C'.evalPoly = shufflePoly σ C.evalPoly ∧
      uptMulDepth C' ≤ 4 * Nat.log 2 T.leafCount ∧
      uptDepth C' ≤ 5 * Nat.log 2 T.leafCount + 1 ∧
      C'.size ≤ 5 * T.leafCount * w ^ 3 ∧
      ∀ (i : Nat) (terms : List (F × Nat)),
        C'.gates[i]? = some (UPTGate.sum terms) → terms.length ≤ w) ∧
    (∃ σ : Equiv.Perm (Fin T.leafCount), ∃ C_fc : NCFieldCircuit F n,
      C_fc.evalPoly = shufflePoly σ C.evalPoly ∧
      C_fc.depth ≤ 2 * (5 * Nat.log 2 T.leafCount + 1) ∧
      C_fc.size ≤ 5 * T.leafCount * w ^ 3 * (2 * w + 1)) ∧
    (∃ σ : Equiv.Perm (Fin T.leafCount), ∃ B : NCABP F n T.leafCount,
      B.evalPoly = shufflePoly σ C.evalPoly ∧
      B.totalSize ≤ (T.leafCount + 1) * (4 * w + 3) ^ (5 * Nat.log 2 T.leafCount + 1)) ∧
    (∃ C_sml S typeOf partAt,
      S.leafCount = T.leafCount ∧
      TypedUPTSML C_sml S typeOf partAt (w ^ 3) ∧
      C_sml.evalPoly = fsPsi F T.leafCount n C.evalPoly ∧
      C_sml.mulDepth ≤ 4 * Nat.log 2 T.leafCount ∧
      C_sml.depth ≤ 5 * Nat.log 2 T.leafCount + 1 ∧
      C_sml.size ≤ 5 * T.leafCount * w ^ 3 ∧
      ∀ (i : Nat) (terms : List (F × Nat)),
        C_sml.gates[i]? = some (UPTSMLGate.sum terms) → terms.length ≤ w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases theorem14_upt_depth_reduction C T w hUPT hout with
      ⟨σ, C', S, typeOf', hS, hT', hev, hmd, hd, _, hsz, hsum⟩
    exact ⟨σ, C', S, typeOf', hS, hT', hev, hmd, hd, hsz, hsum⟩
  · exact theorem14_to_ncFieldCircuit C T w hUPT hout
  · exact corollary37_upt_to_ncabp C T w hUPT hout
  · exact theorem14_to_uptSML C T w hUPT hout

/-- Combined **Black-Box Deterministic PIT Package (`Theorem 1.1`, `Theorem 5.8`, `Lemma 4.B.2`)**:
for any `[Field F]`, nonzero `C : UPTCircuit F n` of shape `T` and preimage-width `w`, and domain
`A : Finset F` of sufficient size, `biwaHittingSet` hits both the commutative/set-multilinear image
and matrix-evaluated `C.evalPoly`, while the Erdős prime-counting lower bound `pi_lower_bound_4B2`
guarantees enough distinct primes for `biwaHittingSet`. -/
theorem theorem11_upt_hitting_set_atlas {F : Type*} [Field F] {n : Nat}
    (C : UPTCircuit F n) (T : ParseShape) (w : Nat)
    (hUPT : IsUPT C T w) (hnz : C.evalPoly ≠ 0) (A : Finset F)
    (hA : T.leafCount *
      max n (erdosBound (T.leafCount ^ 2 * n * ((w ^ 3) ^ 2).choose 2)) + 1 ≤ A.card) :
    (∀ B : Nat, B + 1 ≤ piCount (erdosBound B)) ∧
    (∃ pt ∈ biwaHittingSet F n T.leafCount
        (erdosBound (T.leafCount ^ 2 * n * ((w ^ 3) ^ 2).choose 2))
        (4 * Nat.log 2 T.leafCount) A,
      evalNCMat (fsScalarMat pt) C.evalPoly ⟨0, Nat.zero_lt_succ _⟩
        ⟨T.leafCount, Nat.lt_succ_self _⟩ ≠ 0 ∧
      evalNCMat (fsScalarMat pt) C.evalPoly ≠ 0) :=
  ⟨pi_lower_bound_4B2, theorem11_upt_hitting_set C T w hUPT hnz A hA⟩

/-- Combined **Moving-Palindrome Circuit Upper vs. `UPT` Lower Bound (`Theorem B.1`, `Claims B.2–B.3`,
`Lemma B.4`)**: over any `[Field F]`, `1 ≤ n`, `1 ≤ d`, `palMov F d n` is computed by a skew
`NCFieldCircuit` of linear size `2 * d * n + 7 * d + n + 2`, whereas every `UPT` circuit of shape
`T` (`T.leafCount = 4 * d`) computing any shuffle `Δ_σ(palMov F d n)` has preimage-width and circuit
size at least `n ^ (d / 600)`. -/
theorem appendixB_moving_palindrome_dichotomy {F : Type*} [Field F] {n d : Nat}
    (hn : 1 ≤ n) (hd : 1 ≤ d) :
    ((palMovCircuit F d n).evalPoly = palMov F d n ∧
      (palMovCircuit F d n).size = 2 * d * n + 7 * d + n + 2 ∧
      IsSkewNCFieldCircuit (palMovCircuit F d n)) ∧
    (∀ (σ : Equiv.Perm (Fin (4 * d))) (C : UPTCircuit F (n + 1)) (T : ParseShape),
      T.leafCount = 4 * d →
      (∀ pt, ValidPT C C.out pt → pt.shape = T) →
      C.evalPoly = shufflePoly σ (palMov F d n) →
      n ^ (d / 600) ≤ uptPreimageWidth C T ∧
      uptPreimageWidth C T ≤ C.size ∧
      n ^ (d / 600) ≤ C.size) ∧
    (∀ (σ : Equiv.Perm (Fin (4 * d))) (C : UPTCircuit F (n + 1)) (T : ParseShape) (w : Nat),
      T.leafCount = 4 * d →
      IsUPT C T w →
      C.evalPoly = shufflePoly σ (palMov F d n) →
      n ^ (d / 600) ≤ w) := by
  refine ⟨palMovCircuit_spec F d n, ?_, ?_⟩
  · intro σ C T hT hshape hev
    have h := theoremB1_moving_palindrome_lb hn hd σ C T hT hshape hev
    exact ⟨h.1, h.2, le_trans h.1 h.2⟩
  · intro σ C T w hT hUPT hev
    exact theoremB1_moving_palindrome_width_lb hn hd σ C T w hT hUPT hev

/-- Combined **Circuit-Size Parameterized `NCABP` & `UPTSML` Hitting-Set Package
(`Corollary 3.7`, `Theorem 5.8`, `Theorem 1.1`)**: derives the quasipolynomial `NCABP` width
bound and matrix-evaluation `UPT` hitting set directly from `C.size` using only a fixed
parse-tree shape assumption (and exposes `theorem58_biwa_uptSML_hitting_set` over `UPTSML`). -/
theorem theorem11_upt_size_and_sml_atlas {F : Type*} [Field F] {n : Nat}
    (C : UPTCircuit F n) (T : ParseShape)
    (hshape : ∀ pt : UPTParseTree F, ValidPT C C.out pt → pt.shape = T)
    (hout : ∃ pt, ValidPT C C.out pt)
    (hnz : C.evalPoly ≠ 0) (A : Finset F)
    (hA : T.leafCount *
      max n (erdosBound (T.leafCount ^ 2 * n * ((C.size ^ 3) ^ 2).choose 2)) + 1 ≤ A.card) :
    (∃ σ : Equiv.Perm (Fin T.leafCount), ∃ B : NCABP F n T.leafCount,
      B.evalPoly = shufflePoly σ C.evalPoly ∧
      B.totalSize ≤ (T.leafCount + 1) * (4 * C.size + 3) ^ (5 * Nat.log 2 T.leafCount + 1)) ∧
    (∃ pt ∈ biwaHittingSet F n T.leafCount
        (erdosBound (T.leafCount ^ 2 * n * ((C.size ^ 3) ^ 2).choose 2))
        (4 * Nat.log 2 T.leafCount) A,
      evalNCMat (fsScalarMat pt) C.evalPoly ⟨0, Nat.zero_lt_succ _⟩
        ⟨T.leafCount, Nat.lt_succ_self _⟩ ≠ 0 ∧
      evalNCMat (fsScalarMat pt) C.evalPoly ≠ 0) ∧
    (∀ (d r : Nat) (C_sml : UPTSMLCircuit F d n) (S : ParseShape)
        (typeOf : Nat → TreePos) (partAt : TreePos → Finset (Fin d)) (w0 : Nat),
      TypedUPTSML C_sml S typeOf partAt w0 → S.leafCount = d → C_sml.mulDepth ≤ r →
      C_sml.evalPoly ≠ 0 →
      d * max n (erdosBound (d ^ 2 * n * (w0 ^ 2).choose 2)) + 1 ≤ A.card →
      ∃ pt ∈ biwaHittingSet F n d (erdosBound (d ^ 2 * n * (w0 ^ 2).choose 2)) r A,
        MvPolynomial.eval pt C_sml.evalPoly ≠ 0) :=
  ⟨corollary37_upt_to_ncabp_of_size C T hshape hout,
   theorem11_upt_hitting_set_of_size C T hshape hnz A hA,
   fun _ _ C_sml S typeOf partAt w0 hT' hd hr hnz' hA' =>
     theorem58_biwa_uptSML_hitting_set C_sml S typeOf partAt w0 hT' hd hr hnz' A hA'⟩

/-- **Unified Paper-Level Atlas for Saptharishi–Tengse (FSTTCS 2018):**
packages all three main theorems over `[Field F]`:
1. `Theorem 1.4` & `Corollary 3.7`: depth reduction + `NCFieldCircuit` + `NCABP` + `UPTSML`
   translation for bounded preimage-width `UPT` circuits.
2. `Theorem 1.1` & `Theorem 5.8`: deterministic quasipolynomial hitting set for `UPT` (both
   explicit width `w` and circuit-size `C.size` bounds).
3. `Theorem B.1`: `O(d * n)` skew `NCFieldCircuit` upper bound vs. `n ^ (d / 600)` `UPT` lower
   bound on shuffled moving palindromes. -/
theorem saptharishiT18_parse_tree_atlas {F : Type*} [Field F] {n d : Nat}
    (hn : 1 ≤ n) (hd : 1 ≤ d)
    (C : UPTCircuit F n) (T : ParseShape) (w : Nat)
    (hUPT : IsUPT C T w) (hout : ∃ pt, ValidPT C C.out pt)
    (hnz : C.evalPoly ≠ 0) (A : Finset F)
    (hA : T.leafCount *
      max n (erdosBound (T.leafCount ^ 2 * n * ((w ^ 3) ^ 2).choose 2)) + 1 ≤ A.card) :
    (∃ σ : Equiv.Perm (Fin T.leafCount), ∃ C' S typeOf',
      S.leafCount = T.leafCount ∧
      TypedUPT C' S typeOf' (w ^ 3) ∧
      C'.evalPoly = shufflePoly σ C.evalPoly ∧
      uptMulDepth C' ≤ 4 * Nat.log 2 T.leafCount ∧
      uptDepth C' ≤ 5 * Nat.log 2 T.leafCount + 1 ∧
      C'.size ≤ 5 * T.leafCount * w ^ 3 ∧
      ∀ (i : Nat) (terms : List (F × Nat)),
        C'.gates[i]? = some (UPTGate.sum terms) → terms.length ≤ w) ∧
    (∃ σ : Equiv.Perm (Fin T.leafCount), ∃ B : NCABP F n T.leafCount,
      B.evalPoly = shufflePoly σ C.evalPoly ∧
      B.totalSize ≤ (T.leafCount + 1) * (4 * w + 3) ^ (5 * Nat.log 2 T.leafCount + 1)) ∧
    (∃ pt ∈ biwaHittingSet F n T.leafCount
        (erdosBound (T.leafCount ^ 2 * n * ((w ^ 3) ^ 2).choose 2))
        (4 * Nat.log 2 T.leafCount) A,
      evalNCMat (fsScalarMat pt) C.evalPoly ⟨0, Nat.zero_lt_succ _⟩
        ⟨T.leafCount, Nat.lt_succ_self _⟩ ≠ 0 ∧
      evalNCMat (fsScalarMat pt) C.evalPoly ≠ 0) ∧
    ((palMovCircuit F d n).evalPoly = palMov F d n ∧
      (palMovCircuit F d n).size = 2 * d * n + 7 * d + n + 2 ∧
      IsSkewNCFieldCircuit (palMovCircuit F d n)) ∧
    (∀ (σ : Equiv.Perm (Fin (4 * d))) (C_pal : UPTCircuit F (n + 1)) (T_pal : ParseShape),
      T_pal.leafCount = 4 * d →
      (∀ pt, ValidPT C_pal C_pal.out pt → pt.shape = T_pal) →
      C_pal.evalPoly = shufflePoly σ (palMov F d n) →
      n ^ (d / 600) ≤ uptPreimageWidth C_pal T_pal ∧
      uptPreimageWidth C_pal T_pal ≤ C_pal.size ∧
      n ^ (d / 600) ≤ C_pal.size) := by
  have h14 := theorem14_upt_simulation_atlas C T w hUPT hout
  have h11 := theorem11_upt_hitting_set_atlas C T w hUPT hnz A hA
  have hB1 := appendixB_moving_palindrome_dichotomy (F := F) hn hd
  exact ⟨h14.1, h14.2.2.1, h11.2, hB1.1, hB1.2.1⟩

/-- Concrete sanity check on `ParseShape.findWindowPos` for an 8-leaf balanced multiplication tree:
locates a valid internal node of degree `2` within `[2, 3]` for threshold `U = 3`. -/
theorem atlas_sanity_window_pos_8 :
    let leaf2 := ParseShape.mul .leaf .leaf
    let T4 := ParseShape.mul leaf2 leaf2
    let T8 := ParseShape.mul T4 T4
    T8.leafCount = 8 ∧
    findWindowPos T8 3 = [.mulLeft, .mulLeft] ∧
    T8.ValidPos (findWindowPos T8 3) ∧
    T8.degAt (findWindowPos T8 3) = 2 := by
  exact ⟨by decide, by decide,
    by simp [ParseShape.ValidPos, ParseShape.subtree?, findWindowPos, ParseShape.leafCount],
    by decide⟩

/-- Concrete sanity check on `palMovCircuit` gate counts over `Nat` for `(d, n) = (2, 3)`:
`2 * 2 * 3 + 7 * 2 + 3 + 2 = 31` gates, strictly skew. -/
theorem atlas_sanity_palMovCircuit_size :
    (palMovCircuit Nat 2 3).size = 31 ∧ IsSkewNCFieldCircuit (palMovCircuit Nat 2 3) := by
  have h := palMovCircuit_spec Nat 2 3
  exact ⟨by simpa using h.2.1, h.2.2⟩

/-- Concrete sanity check on `listInsertAt` word interleaving. -/
theorem atlas_sanity_listInsertAt :
    listInsertAt 1 [10, 20] [1, 2, 3] = [1, 10, 20, 2, 3] := by
  decide

/-- Concrete sanity check on `palWord` symmetry for `d = 2`, `n = 3`. -/
theorem atlas_sanity_palWord :
    let w : Fin 2 → Fin 3 := fun i => if i.val = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
    palWord 2 3 w = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩] := by
  decide

/-- Concrete sanity check on `palMovWord` shifted palindrome layout for `d = 1`, `n = 2`, `ℓ = 1`. -/
theorem atlas_sanity_palMovWord :
    palMovWord 1 2 ⟨1, by decide⟩ (fun _ => ⟨0, by decide⟩) =
      [Fin.last 2, ⟨0, by decide⟩, ⟨0, by decide⟩, Fin.last 2] := by
  decide

end PNP.SaptharishiT18UPTShufflingAtlas
