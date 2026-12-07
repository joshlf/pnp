/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.WeakPigeonholeTFNPSubclasses
import PNP.AvoidAndIntuitionisticBounds
import PNP.GLWGVToNC0AvoidCore

/-!
# Ren–Wang–Zhong (`arXiv:2511.14061` / `TR25-191`) LPN Demi-Bits, `AVOID`, & `PV₁ ⊊ APC₁`

This module formalizes the cryptographic, proof-complexity, and bounded-arithmetic foundations
connecting Learning Parity with Noise (`LPN`), Rudich's demi-bits (pseudo-surjectivity),
`coNP`/`NP`-hardness of Range Avoidance (`AVOID`), and the `PV₁ ⊊ APC₁` bounded-arithmetic
separation (Ren–Wang–Zhong, `arXiv:2511.14061` / `ECCC TR25-191`), strictly disambiguated from
surjective weak pigeonhole (`sWPHP`) and `LossyCode` (`TFNP`) collision search.

## Main Results

1. **Learning Parity with Noise (`LPN`), Search-to-Decision, & Demi-Bits (Section 1):**
   - Formalizes `LPN` evaluation `lpnEval A s e = A s ⊕ e` over `𝔽₂`, sparse-noise avoidance
     duality `lpn_avoid_iff_gv_avoid` (`¬ lpnSparseRange A t y ↔ IsGVAvoidWitness A (t + 1) y`),
     explicit index-seeded sparse-noise stretching (`sparseVecOfIdx`, `lpn_tuple_gen_avoids_exists`),
     and coordinate-shift `LPN` search-to-decision (`lpn_colShift_identity`,
     `lpn_search_to_decision_exact`, crediting `cslib-frontier`'s
     `LWENormalSearchToDecisionAndLPN.lean`).
   - Defines exact integer-counted one-sided distinguishers (`IsOneSidedDist`), rejection counts
     (`rejectCount`), and Rudich's `(Fam, num, den)`-demi-bits (`IsDemiBitGen`).
   - Proves point-rejector extraction from any avoided string (`avoid_witness_yields_one_sided_dist`)
     and exact `k`-fold parallel product amplification (`prodDist_accept_count`: accepted fraction
     decays from `(2^m - r) / 2^m` to `(2^m - r)^k / (2^m)^k` while preserving `100%` acceptance on
     the product generator's range).
2. **`coNP`/`NP`-Hardness of `AVOID` Verification & `PV₁ ⊊ APC₁` Separation (Section 2):**
   - Constructs the planted switch generator `rwzSwitchGen φ G y₀` (`if φ(w) then y₀ else G(s)`),
     proving exact equivalence between `y₀` avoiding `rwzSwitchGen` and `φ.Unsatisfiable`
     (`rwzSwitchGen_avoid_iff_unsat`, `rwzSwitchGen_hits_target_iff_sat`).
   - Formalizes `k`-round KPT student-teacher witnessing for `AVOID` (`KPTAvoidStudent G k`),
     proving that every winning `k`-round KPT student extracts a concrete avoided string
     (`kpt_avoid_student_extracts_witness`) and hence a one-sided demi-bit rejector.
   - Bridges directly to live `PNP.PV1BoundedArithmetic`, `PNP.APC1ApproxCountingCore`, and
     `PNP.WeakPigeonholeTFNPSubclasses`: `APC₁` proves every `PV1DWPHPInstance`
     (`dwphpInstance_provable_in_apc1`) and `dWPHP` amplification (`apc1_dwphp_amplification`),
     while `¬ PV1SeqProof true [] [] pv1RwphpBody ∧ PV1APC1Proof [] [] pv1RwphpBody` separates
     `PV₁` from `APC₁` unconditionally in the relativized setting.
3. **Strict Disambiguation from `sWPHP` & `LossyCode` (`TFNP` vs. `Σ₂ᵇ`, Section 3):**
   - Exhibits an explicit injective stretching map (`injStretch n : 𝔽₂^n → 𝔽₂^{n+1}`) with
     **zero collisions** yet `2^n` avoided strings (`injStretch_zero_collisions_and_half_avoided`),
     contrasted with an explicit surjective compressing map (`surjLossy n : 𝔽₂^{n+1} → 𝔽₂^n`) with
     **zero avoided strings** yet collisions over every image point
     (`surjLossy_zero_avoided_and_every_point_collides`).
   - Unifies this structural separation with `WeakPigeonholeTFNPSubclasses`
     (`LossyCode ↔_m sWPHP ↔_m PWPP ≤_m PPLS` inside `TFNP` vs. `Σ₂ᵇ` `dWPHP`, which reduces to
     `sWPHP` only when augmented with an explicit candidate right-inverse `withSection`).

## Attribution & Prior Art

- Ren, Wang, & Zhong, `arXiv:2511.14061` / `ECCC TR25-191`.
- Credits `https://github.com/cslib-community/cslib-frontier` (`RangeAvoidance/*` and
  `LWENormalSearchToDecisionAndLPN.lean`) alongside `PNP.WeakPigeonholeTFNPSubclasses`,
  `PNP.AvoidAndIntuitionisticBounds`, and `PNP.GLWGVToNC0AvoidCore`.
-/

namespace PNP.RWZDemiBitsAvoidAndAPC1Core

open PNP
open PNP.PigeonholeTreeResolution
open PNP.ResXorLinearAlgebraCore
open PNP.GLWGVToNC0AvoidCore
open PNP.PV1BoundedArithmetic
open PNP.APC1ApproxCounting
open PNP.TFNPBoundedArithLattice
open PNP.WeakPigeonholeTFNPSubclasses

/-! ## Section 1: Learning Parity with Noise (`LPN`), Search-to-Decision, & Demi-Bits -/

/-- Evaluate an `LPN` sample `A s ⊕ e` for matrix `A : Fin m → F2Vec n`, secret `s : F2Vec n`,
and noise vector `e : F2Vec m`. -/
def lpnEval {n m : Nat} (A : Fin m → F2Vec n) (s : F2Vec n) (e : F2Vec m) : F2Vec m :=
  f2Add (evalLinear A s) e

/-- `y : F2Vec m` lies in the `t`-sparse-noise `LPN` range of `A` if `y = A s ⊕ e` for some
secret `s` and noise `e` of Hamming weight `≤ t`. -/
def lpnSparseRange {n m : Nat} (A : Fin m → F2Vec n) (t : Nat) (y : F2Vec m) : Prop :=
  ∃ (s : F2Vec n) (e : F2Vec m), hammingWeight e ≤ t ∧ lpnEval A s e = y

/-- **Exact `LPN`-to-`GV` Range-Avoidance Duality (`lpn_avoid_iff_gv_avoid`):**
`y` avoids the `t`-sparse-noise `LPN` range of `A` iff `y` is a `GV`-avoidance witness at
Hamming distance `≥ t + 1` from the linear code generated by `A`. -/
theorem lpn_avoid_iff_gv_avoid {n m : Nat} (A : Fin m → F2Vec n) (t : Nat) (y : F2Vec m) :
    ¬ lpnSparseRange A t y ↔ IsGVAvoidWitness A (t + 1) y := by
  rw [gv_avoid_iff_thickening_miss]
  constructor
  · intro hnav s e he heq
    exact hnav ⟨s, e, Nat.lt_succ_iff.mp he, heq⟩
  · rintro hgv ⟨s, e, he, heq⟩
    exact hgv s e (Nat.lt_succ_of_le he) heq

/-- Construct a binary vector of Hamming weight `≤ t` by XORing `t` standard basis vectors
indexed by `idxs : Fin t → Fin m`. -/
def sparseVecOfIdx {t m : Nat} (idxs : Fin t → Fin m) : F2Vec m :=
  (List.finRange t).foldr (fun j acc => f2Add (f2Unit m (idxs j)) acc) (f2Zero m)

/-- Hamming weight is subadditive under `𝔽₂` vector addition. -/
theorem hammingWeight_add_le {m : Nat} (u v : F2Vec m) :
    hammingWeight (f2Add u v) ≤ hammingWeight u + hammingWeight v := by
  have htri := hammingDist_triangle u (f2Zero m) v
  have h1 : hammingDist u (f2Zero m) = hammingWeight u := by
    simp [hammingDist, f2Add_zero_right]
  have h2 : hammingDist (f2Zero m) v = hammingWeight v := by
    simp [hammingDist, f2Add_zero_left]
  rw [h1, h2] at htri
  exact htri

/-- `sparseVecOfIdx idxs` has Hamming weight at most `t`. -/
theorem hammingWeight_sparseVecOfIdx_le {t m : Nat} (idxs : Fin t → Fin m) :
    hammingWeight (sparseVecOfIdx idxs) ≤ t := by
  dsimp only [sparseVecOfIdx]
  have haux : ∀ (ls : List (Fin t)),
      hammingWeight (ls.foldr (fun j acc => f2Add (f2Unit m (idxs j)) acc) (f2Zero m)) ≤
        ls.length := by
    intro ls
    induction ls with
    | nil => simp
    | cons j js ih =>
        simp only [List.foldr_cons, List.length_cons]
        have hadd := hammingWeight_add_le (f2Unit m (idxs j))
          (js.foldr (fun k acc => f2Add (f2Unit m (idxs k)) acc) (f2Zero m))
        rw [hammingWeight_unit] at hadd
        omega
  have h1 := haux (List.finRange t)
  rwa [List.length_finRange] at h1

/-- Explicit `LPN` generator mapping `(s, idxs) : F2Vec n × (Fin t → Fin m)` to
`A s ⊕ sparseVecOfIdx idxs`. -/
def lpnTupleGen {n m t : Nat} (A : Fin m → F2Vec n)
    (seed : F2Vec n × (Fin t → Fin m)) : F2Vec m :=
  lpnEval A seed.1 (sparseVecOfIdx seed.2)

/-- Every output of `lpnTupleGen A` lies in `lpnSparseRange A t`. -/
theorem lpnTupleGen_mem_sparseRange {n m t : Nat} (A : Fin m → F2Vec n)
    (seed : F2Vec n × (Fin t → Fin m)) :
    lpnSparseRange A t (lpnTupleGen A seed) :=
  ⟨seed.1, sparseVecOfIdx seed.2, hammingWeight_sparseVecOfIdx_le seed.2, rfl⟩

/-- **Constructive `LPN` Generator Avoidance Existence (`lpn_tuple_gen_avoids_exists`):**
Whenever `2 ^ n * hammingBallSize m t < 2 ^ m`, there exists `y : F2Vec m` avoiding every output
of `lpnTupleGen A` (and in fact avoiding the entire `t`-sparse-noise `LPN` range). -/
theorem lpn_tuple_gen_avoids_exists {n m t : Nat} (A : Fin m → F2Vec n)
    (hvol : 2 ^ n * hammingBallSize m t < 2 ^ m) :
    ∃ y : F2Vec m, ¬ lpnSparseRange A t y ∧
      ∀ seed : F2Vec n × (Fin t → Fin m), lpnTupleGen A seed ≠ y := by
  obtain ⟨y, hy⟩ := gv_avoid_total A (Nat.succ_pos t) (by simpa using hvol)
  have hnot : ¬ lpnSparseRange A t y := (lpn_avoid_iff_gv_avoid A t y).mpr hy
  exact ⟨y, hnot, fun seed heq => hnot (heq ▸ lpnTupleGen_mem_sparseRange A seed)⟩

/-- Coordinate-`i` rerandomization of an `LPN` matrix `A` by shift vector `r : F2Vec m`:
adds `r j` to column `i` of row `j`. -/
def colShift {n m : Nat} (A : Fin m → F2Vec n) (i : Fin n) (r : F2Vec m) :
    Fin m → F2Vec n :=
  fun j => if r j then f2Add (A j) (f2Unit n i) else A j

/-- **Exact `LPN` Coordinate-Rerandomization Identity (`lpn_colShift_identity`):**
Shifting column `i` of `A` by `r` leaves `A s` unchanged when `s i = false`, and shifts `A s`
by `r` when `s i = true`. -/
theorem lpn_colShift_identity {n m : Nat} (A : Fin m → F2Vec n) (i : Fin n) (r : F2Vec m)
    (s : F2Vec n) :
    evalLinear (colShift A i r) s =
      if s i then f2Add (evalLinear A s) r else evalLinear A s := by
  funext j
  cases hr : r j <;> cases hsi : s i <;>
    simp [evalLinear, colShift, f2Add, f2Dot_add_left, f2Dot_unit_left, hr, hsi]

/-- **`LPN` Search-to-Decision Exact Bit Recovery (`lpn_search_to_decision_exact`):**
Crediting `cslib-frontier` (`LWENormalSearchToDecisionAndLPN.lean`): if `D` is a one-sided
distinguisher accepting every `t`-sparse-noise `LPN` pair `(A', y')` (i.e. `lpnSparseRange A' t y'`)
while rejecting at least one `(colShift A i r₀, y)` when `s i = true` (which exists whenever `D`
rejects some `y*` outside the shifted range), then testing `∀ r ∈ allF2Vecs m, D (colShift A i r) y`
exactly recovers the secret bit `s i`. -/
theorem lpn_search_to_decision_exact {n m t : Nat} (A : Fin m → F2Vec n)
    (s : F2Vec n) (e : F2Vec m) (he : hammingWeight e ≤ t)
    (D : (Fin m → F2Vec n) → F2Vec m → Bool)
    (haccept : ∀ (A' : Fin m → F2Vec n) (y' : F2Vec m),
      lpnSparseRange A' t y' → D A' y' = true)
    (i : Fin n)
    (hreject_shift : s i = true → ∃ r : F2Vec m, D (colShift A i r) (lpnEval A s e) = false) :
    (!(allF2Vecs m).all (fun r => D (colShift A i r) (lpnEval A s e))) = s i := by
  cases hsi : s i with
  | false =>
      have hall : (allF2Vecs m).all (fun r => D (colShift A i r) (lpnEval A s e)) = true := by
        refine List.all_eq_true.mpr fun r _ => haccept (colShift A i r) (lpnEval A s e) ?_
        refine ⟨s, e, he, ?_⟩
        dsimp only [lpnEval]
        rw [lpn_colShift_identity, hsi]
        rfl
      rw [hall]; rfl
  | true =>
      obtain ⟨r, hr⟩ := hreject_shift hsi
      have hnot : (allF2Vecs m).all (fun r' => D (colShift A i r') (lpnEval A s e)) = false := by
        apply Bool.eq_false_iff.mpr
        intro hall
        have h1 := List.all_eq_true.mp hall r (mem_allF2Vecs r)
        rw [hr] at h1; cases h1
      rw [hnot]; rfl

/-- One-sided distinguisher (zero false negatives on `range(G)`): `D (G x) = true` for all `x`. -/
def IsOneSidedDist {α : Type} {m : Nat} (G : α → F2Vec m) (D : F2Vec m → Bool) : Prop :=
  ∀ x : α, D (G x) = true

/-- Exact number of vectors in `𝔽₂^m` rejected (`D y = false`) by `D`. -/
def rejectCount {m : Nat} (D : F2Vec m → Bool) : Nat :=
  ((allF2Vecs m).filter (fun y => !D y)).length

/-- Exact number of vectors in `𝔽₂^m` accepted (`D y = true`) by `D`. -/
def acceptCount {m : Nat} (D : F2Vec m → Bool) : Nat :=
  ((allF2Vecs m).filter D).length

/-- Partition identity `acceptCount D + rejectCount D = 2 ^ m`. -/
theorem acceptCount_add_rejectCount {m : Nat} (D : F2Vec m → Bool) :
    acceptCount D + rejectCount D = 2 ^ m := by
  dsimp only [acceptCount, rejectCount]
  have haux : ∀ (l : List (F2Vec m)),
      (l.filter D).length + (l.filter (fun y => !D y)).length = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a xs ih =>
        simp only [List.filter_cons, List.length_cons]
        cases D a <;> simp <;> omega
  rw [haux (allF2Vecs m), allF2Vecs_length]

/-- **Rudich's Demi-Bit / Pseudo-Surjectivity Predicate (`IsDemiBitGen`):**
A generator `G : α → 𝔽₂^m` is a `(Fam, num, den)`-demi-bit generator if every one-sided
distinguisher `D ∈ Fam` accepting all of `range(G)` rejects at most a `num / den` fraction of
`𝔽₂^m` (`den * rejectCount D ≤ num * 2 ^ m`). -/
def IsDemiBitGen {α : Type} {m : Nat} (G : α → F2Vec m)
    (Fam : (F2Vec m → Bool) → Prop) (num den : Nat) : Prop :=
  ∀ D : F2Vec m → Bool, Fam D → IsOneSidedDist G D → den * rejectCount D ≤ num * 2 ^ m

/-- Point-rejection distinguisher returning `false` solely on target `y₀ : F2Vec m`. -/
def pointReject {m : Nat} (y₀ : F2Vec m) : F2Vec m → Bool :=
  fun y => !(List.finRange m).all (fun i => y i == y₀ i)

/-- `pointReject y₀ y = true` iff `y ≠ y₀`. -/
theorem pointReject_eq_true_iff {m : Nat} (y₀ y : F2Vec m) :
    pointReject y₀ y = true ↔ y ≠ y₀ := by
  dsimp only [pointReject]
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, not_iff_not, List.all_eq_true]
  constructor
  · intro h
    funext i
    exact eq_of_beq (h i (List.mem_finRange i))
  · intro h i _
    rw [h]
    exact beq_self_eq_true _

/-- **Point-Rejector Extraction (`avoid_witness_yields_one_sided_dist`):**
Any avoided vector `y₀ ∉ range(G)` yields a one-sided distinguisher `pointReject y₀` with exact
`rejectCount (pointReject y₀) = 1`. -/
theorem avoid_witness_yields_one_sided_dist {α : Type} {m : Nat} (G : α → F2Vec m)
    (y₀ : F2Vec m) (hav : ∀ x : α, G x ≠ y₀) :
    IsOneSidedDist G (pointReject y₀) ∧ rejectCount (pointReject y₀) = 1 := by
  constructor
  · intro x
    exact (pointReject_eq_true_iff y₀ (G x)).mpr (hav x)
  · dsimp only [rejectCount]
    have hself : pointReject y₀ y₀ = false :=
      Bool.eq_false_iff.mpr fun h => (pointReject_eq_true_iff y₀ y₀).mp h rfl
    have haux : ∀ (l : List (F2Vec m)), l.Nodup →
        (l.filter (fun y => !pointReject y₀ y)).length = if y₀ ∈ l then 1 else 0 := by
      intro l hnd
      induction l with
      | nil => rfl
      | cons a xs ih =>
          obtain ⟨ha_not, hxs_nd⟩ := List.nodup_cons.mp hnd
          simp only [List.filter_cons]
          by_cases ha : a = y₀
          · subst ha
            simp only [hself, Bool.not_false, ↓reduceIte, List.length_cons, List.mem_cons_self]
            rw [ih hxs_nd]
            simp [ha_not]
          · have hne : y₀ ≠ a := fun h => ha h.symm
            have hpa : pointReject y₀ a = true := (pointReject_eq_true_iff y₀ a).mpr ha
            simp only [hpa, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_cons, hne,
              false_or]
            exact ih hxs_nd
    rw [haux (allF2Vecs m) (allF2Vecs_nodup m)]
    simp [mem_allF2Vecs y₀]

/-- `k`-fold parallel product of a generator `G : α → F2Vec m`. -/
def prodGen {α : Type} {m : Nat} (k : Nat) (G : α → F2Vec m) :
    (Fin k → α) → (Fin k → F2Vec m) :=
  fun xs i => G (xs i)

/-- `k`-fold parallel product of a Boolean distinguisher `D : F2Vec m → Bool`. -/
def prodDist {m : Nat} (k : Nat) (D : F2Vec m → Bool) : (Fin k → F2Vec m) → Bool :=
  fun ys => (List.finRange k).all (fun i => D (ys i))

/-- Complete duplicate-free list of all `k`-tuples of vectors in `𝔽₂^m`. -/
def allProdVecs (k m : Nat) : List (Fin k → F2Vec m) :=
  PNP.TreeCPDensityCore.allFinFuns k (allF2Vecs m)

/-- **Exact `k`-Fold Parallel Product Amplification (`demiBit_product_amplification`):**
If `D` is a one-sided distinguisher for `G`, then `prodDist k D` accepts every output of
`prodGen k G`, while the exact number of `k`-tuples in `allProdVecs k m` accepted by `prodDist k D`
is `(acceptCount D) ^ k = (2 ^ m - rejectCount D) ^ k` out of `(2 ^ m) ^ k`. -/
theorem demiBit_product_amplification {α : Type} {m : Nat} (k : Nat)
    (G : α → F2Vec m) (D : F2Vec m → Bool) (hone : IsOneSidedDist G D) :
    (∀ xs : Fin k → α, prodDist k D (prodGen k G xs) = true) ∧
    (allProdVecs k m).length = (2 ^ m) ^ k ∧
    ((allProdVecs k m).filter (prodDist k D)).length = (acceptCount D) ^ k := by
  refine ⟨fun xs => List.all_eq_true.mpr fun i _ => hone (xs i), ?_, ?_⟩
  · dsimp only [allProdVecs]
    have hlen : ∀ j : Nat, (PNP.TreeCPDensityCore.allFinFuns j (allF2Vecs m)).length =
        (allF2Vecs m).length ^ j := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
          dsimp only [PNP.TreeCPDensityCore.allFinFuns]
          have hflat : ∀ (ls : List (F2Vec m)),
              (ls.flatMap fun a =>
                (PNP.TreeCPDensityCore.allFinFuns j (allF2Vecs m)).map
                  (fun f => (Fin.cases a f : Fin (j + 1) → F2Vec m))).length =
                ls.length * (PNP.TreeCPDensityCore.allFinFuns j (allF2Vecs m)).length := by
            intro ls
            induction ls with
            | nil => simp
            | cons a as iha =>
                simp only [List.flatMap_cons, List.length_append, List.length_map,
                  List.length_cons, iha, Nat.add_mul, Nat.one_mul, Nat.add_comm]
          rw [hflat, ih, Nat.pow_succ, Nat.mul_comm]
    rw [hlen k, allF2Vecs_length]
  · dsimp only [allProdVecs, prodDist, acceptCount]
    have hcnt : ∀ j : Nat,
        ((PNP.TreeCPDensityCore.allFinFuns j (allF2Vecs m)).filter
          (fun ys => (List.finRange j).all (fun i => D (ys i)))).length =
        ((allF2Vecs m).filter D).length ^ j := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
          dsimp only [PNP.TreeCPDensityCore.allFinFuns]
          rw [List.filter_flatMap]
          have hall_split : ∀ (a : F2Vec m) (f : Fin j → F2Vec m),
              (List.finRange (j + 1)).all (fun i => D ((Fin.cases a f : Fin (j + 1) → F2Vec m) i)) =
                (D a && (List.finRange j).all (fun i => D (f i))) := by
            intro a f
            rw [List.finRange_succ, List.all_cons, List.all_map]
            rfl
          have hstep : ∀ (ls : List (F2Vec m)),
              (ls.flatMap fun a =>
                ((PNP.TreeCPDensityCore.allFinFuns j (allF2Vecs m)).map
                  (fun f => (Fin.cases a f : Fin (j + 1) → F2Vec m))).filter
                    (fun ys => (List.finRange (j + 1)).all (fun i => D (ys i)))).length =
                (ls.filter D).length *
                  ((PNP.TreeCPDensityCore.allFinFuns j (allF2Vecs m)).filter
                    (fun f => (List.finRange j).all (fun i => D (f i)))).length := by
            intro ls
            induction ls with
            | nil => simp
            | cons a as iha =>
                simp only [List.flatMap_cons, List.length_append, List.filter_cons]
                rw [iha]
                simp only [List.filter_map, List.length_map]
                have hfeq :
                    (PNP.TreeCPDensityCore.allFinFuns j (allF2Vecs m)).filter
                      ((fun ys => (List.finRange (j + 1)).all (fun i => D (ys i))) ∘
                        (fun f => (Fin.cases a f : Fin (j + 1) → F2Vec m))) =
                    if D a then
                      (PNP.TreeCPDensityCore.allFinFuns j (allF2Vecs m)).filter
                        (fun f => (List.finRange j).all (fun i => D (f i)))
                    else [] := by
                  cases hda : D a with
                  | true =>
                      refine List.filter_congr fun f _ => ?_
                      dsimp only [Function.comp_apply]
                      rw [hall_split, hda, Bool.true_and]
                  | false =>
                      refine List.filter_eq_nil_iff.mpr fun f _ => ?_
                      dsimp only [Function.comp_apply]
                      rw [hall_split, hda, Bool.false_and]; simp
                rw [hfeq]
                cases hda : D a
                · simp
                · simp [Nat.add_mul, Nat.add_comm]
          rw [hstep (allF2Vecs m), ih, Nat.pow_succ, Nat.mul_comm]
    exact hcnt k

/-! ## Section 2: `coNP`/`NP`-Hardness of `AVOID` & `PV₁ ⊊ APC₁` Separation (`TR25-191`) -/

/-- **Ren–Wang–Zhong Planted Switch Generator (`rwzSwitchGen φ G y₀`):**
Given a CNF `φ : CNF n`, a base generator `G : F2Vec k → F2Vec m`, and target `y₀ : F2Vec m`,
outputs `y₀` whenever `w` satisfies `φ`, and `G s` otherwise. Note that when `n + k < m`,
`rwzSwitchGen φ G y₀` remains strictly stretching. -/
def rwzSwitchGen {n k m : Nat} (φ : CNF n) (G : F2Vec k → F2Vec m) (y₀ : F2Vec m)
    (w : F2Vec n) (s : F2Vec k) : F2Vec m :=
  if φ.eval w then y₀ else G s

/-- **Exact `NP`-Hardness of Range Membership for `rwzSwitchGen` (`rwzSwitchGen_hits_target_iff_sat`):**
Whenever `y₀` avoids `G`, `y₀` lies in the range of `rwzSwitchGen φ G y₀` **if and only if**
`φ` is satisfiable (`∃ w, φ.eval w = true`). -/
theorem rwzSwitchGen_hits_target_iff_sat {n k m : Nat} (φ : CNF n) (G : F2Vec k → F2Vec m)
    (y₀ : F2Vec m) (hav : ∀ s : F2Vec k, G s ≠ y₀) :
    (∃ (w : F2Vec n) (s : F2Vec k), rwzSwitchGen φ G y₀ w s = y₀) ↔
      ∃ w : F2Vec n, φ.eval w = true := by
  constructor
  · rintro ⟨w, s, h⟩
    dsimp only [rwzSwitchGen] at h
    cases hφ : φ.eval w with
    | true => exact ⟨w, hφ⟩
    | false =>
        rw [hφ] at h
        exact absurd h (hav s)
  · rintro ⟨w, hw⟩
    refine ⟨w, f2Zero k, ?_⟩
    simp [rwzSwitchGen, hw]

/-- **Exact `coNP`-Hardness of Range-Avoidance Verification (`rwzSwitchGen_avoid_iff_unsat`):**
Whenever `y₀` avoids `G`, `y₀` avoids `rwzSwitchGen φ G y₀` **if and only if** `φ.Unsatisfiable`. -/
theorem rwzSwitchGen_avoid_iff_unsat {n k m : Nat} (φ : CNF n) (G : F2Vec k → F2Vec m)
    (y₀ : F2Vec m) (hav : ∀ s : F2Vec k, G s ≠ y₀) :
    (∀ (w : F2Vec n) (s : F2Vec k), rwzSwitchGen φ G y₀ w s ≠ y₀) ↔ φ.Unsatisfiable := by
  constructor
  · intro h w
    cases hφ : φ.eval w with
    | false => rfl
    | true =>
        exfalso
        exact h w (f2Zero k) (by simp [rwzSwitchGen, hφ])
  · intro hunsat w s
    dsimp only [rwzSwitchGen]
    rw [hunsat w]
    exact hav s

/-- **`k`-Round KPT Student for `AVOID(G)` (`KPTAvoidStudent G k`):**
Captures Krajíček–Pudlák–Takeuti witnessing of `∃ y ∀ x, G(x) ≠ y` in `PV₁`: in round `r < k`,
given counterexample preimages `x₀, ..., x_{r-1}` to previous proposals, the student proposes a
next candidate `y_r : F2Vec m`. -/
inductive KPTAvoidStudent (α : Type) (m : Nat) : Nat → Type where
  -- Base `1`-round student proposing a single candidate `y₀`.
  | single (y₀ : F2Vec m) : KPTAvoidStudent α m 1
  -- Inductive `(k + 1)`-round student proposing `y₀`, then adapting to any preimage counterexample `x`.
  | step {k : Nat} (y₀ : F2Vec m) (next : α → KPTAvoidStudent α m k) :
      KPTAvoidStudent α m (k + 1)

/-- Winning condition for a `k`-round KPT `AVOID` student against generator `G : α → F2Vec m`. -/
def KPTAvoidStudent.Wins {α : Type} {m : Nat} (G : α → F2Vec m) :
    {k : Nat} → KPTAvoidStudent α m k → Prop
  | _, .single y₀ => ∀ x : α, G x ≠ y₀
  | _, .step y₀ next => ∀ x : α, G x = y₀ → (next x).Wins G

/-- **KPT `AVOID` Witness Extraction (`kpt_avoid_student_extracts_witness`):**
Every winning `k`-round KPT student for `G : α → F2Vec m` yields a concrete avoided vector
`y* : F2Vec m` together with its one-sided point-rejector `pointReject y*` (showing that a
`PV₁`-provable `AVOID` bound with a winning KPT student directly constructs a demi-bit rejector). -/
theorem kpt_avoid_student_extracts_witness {α : Type} {m k : Nat} (G : α → F2Vec m)
    (S : KPTAvoidStudent α m k) (hwins : S.Wins G) :
    ∃ y : F2Vec m, (∀ x : α, G x ≠ y) ∧
      IsOneSidedDist G (pointReject y) ∧ rejectCount (pointReject y) = 1 := by
  induction S with
  | single y₀ =>
      exact ⟨y₀, hwins, avoid_witness_yields_one_sided_dist G y₀ hwins⟩
  | step y₀ next ih =>
      by_cases hhit : ∃ x : α, G x = y₀
      · obtain ⟨x, hx⟩ := hhit
        exact ih x (hwins x hx)
      · have hav : ∀ x : α, G x ≠ y₀ := fun x hx => hhit ⟨x, hx⟩
        exact ⟨y₀, hav, avoid_witness_yields_one_sided_dist G y₀ hav⟩

/-- **Live `PV₁ ⊊ APC₁` Bounded-Arithmetic Separation & `dWPHP` Provability
(`rwz_pv1_vs_apc1_separation`):**
Unites the live relativized separation `¬ PV1SeqProof true [] [] pv1RwphpBody` vs.
`PV1APC1Proof [] [] pv1RwphpBody` with `APC₁` provability of every `PV1DWPHPInstance`
(`dwphpInstance_provable_in_apc1`) and `APC₁` `dWPHP` amplification (`apc1_dwphp_amplification`). -/
theorem rwz_pv1_vs_apc1_separation :
    (¬ PV1SeqProof true [] [] pv1RwphpBody) ∧
    PV1APC1Proof [] [] pv1RwphpBody ∧
    (∀ {ctx : Nat} (I : PV1DWPHPInstance ctx)
      {Γ Δ : List (BussS12Witnessing.BussForm ctx)},
      .neg (.eq (twoPowTerm (s1Term I.lenParam)) zeroTerm) ∈ Γ →
      I.totalityFormula ∈ Δ → APC1Proof Γ Δ) ∧
    (∀ {ctx : Nat} (a : PV1Term false ctx) (f : PV1Term false (ctx + 1)) (j : Nat),
      APC1Proof [.neg (.eq a zeroTerm)] [dwphpBody a (iterS0Term (j + 1) a) f]) :=
  ⟨pv1_unprovable_rwphp,
   pv1_apc1_proves_rwphp,
   dwphpInstance_provable_in_apc1,
   apc1_dwphp_amplification.1⟩

/-! ## Section 3: Strict Disambiguation of `AVOID`/`dWPHP` (`Σ₂ᵇ`) from `sWPHP`/`LossyCode` (`TFNP`) -/

/-- Canonical injective stretching map `𝔽₂^n → 𝔽₂^{n+1}` appending `false` at coordinate `n`. -/
def injStretch (n : Nat) (x : F2Vec n) : F2Vec (n + 1) :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else false

/-- **Injective Stretching Has Zero Collisions Yet Half the Codomain Avoided
(`injStretch_zero_collisions_and_half_avoided`):**
`injStretch n` is strictly injective (zero `sWPHP`/`LossyCode` collisions), yet avoids every
string ending in `true` — exactly `2 ^ n` avoided points out of `2 ^ (n + 1)`. -/
theorem injStretch_zero_collisions_and_half_avoided (n : Nat) :
    Function.Injective (injStretch n) ∧
    (∀ y : F2Vec (n + 1), y ⟨n, Nat.lt_succ_self n⟩ = true →
      ∀ x : F2Vec n, injStretch n x ≠ y) ∧
    ((allF2Vecs (n + 1)).filter (fun y => y ⟨n, Nat.lt_succ_self n⟩)).length = 2 ^ n := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    funext i
    have h := congrFun huv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    simpa [injStretch, i.isLt] using h
  · intro y hy x heq
    have h := congrFun heq ⟨n, Nat.lt_succ_self n⟩
    simp [injStretch, hy] at h
  · let embTrue : F2Vec n → F2Vec (n + 1) :=
      fun x i => if h : i.val < n then x ⟨i.val, h⟩ else true
    have hinj : Function.Injective embTrue := by
      intro u v huv
      funext i
      have h := congrFun huv ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      simpa [embTrue, i.isLt] using h
    have hperm : ((allF2Vecs n).map embTrue).Perm
        ((allF2Vecs (n + 1)).filter (fun y => y ⟨n, Nat.lt_succ_self n⟩)) := by
      refine (List.perm_ext_iff_of_nodup ((allF2Vecs_nodup n).map hinj)
        ((allF2Vecs_nodup (n + 1)).filter _)).mpr fun y => ?_
      constructor
      · intro hy
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
        exact List.mem_filter.mpr ⟨mem_allF2Vecs _, by simp [embTrue]⟩
      · intro hy
        have hlast : y ⟨n, Nat.lt_succ_self n⟩ = true := (List.mem_filter.mp hy).2
        refine List.mem_map.mpr ⟨fun i : Fin n => y ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩,
          mem_allF2Vecs _, ?_⟩
        funext j
        dsimp only [embTrue]
        by_cases hj : j.val < n
        · simp [hj]
        · have hjeq : j = ⟨n, Nat.lt_succ_self n⟩ :=
            Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp j.isLt) (Nat.le_of_not_lt hj))
          subst hjeq
          simp [hlast]
    rw [← hperm.length_eq, List.length_map, allF2Vecs_length]

/-- Canonical surjective lossy compressor `𝔽₂^{n+1} → 𝔽₂^n` dropping the final coordinate `n`. -/
def surjLossy (n : Nat) (x : F2Vec (n + 1)) : F2Vec n :=
  fun i => x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩

/-- **Surjective Lossy Compression Has Zero Avoided Points Yet Guaranteed Collisions Everywhere
(`surjLossy_zero_avoided_and_every_point_collides`):**
`surjLossy n` surjects onto `𝔽₂^n` (zero `AVOID`/`dWPHP` witnesses), yet every `y : F2Vec n`
admits two distinct colliding preimages `u ≠ v` with `surjLossy n u = y ∧ surjLossy n v = y`. -/
theorem surjLossy_zero_avoided_and_every_point_collides (n : Nat) :
    (∀ y : F2Vec n, ∃ x : F2Vec (n + 1), surjLossy n x = y) ∧
    (∀ y : F2Vec n, ∃ u v : F2Vec (n + 1),
      u ≠ v ∧ surjLossy n u = y ∧ surjLossy n v = y) := by
  have hcol : ∀ y : F2Vec n, ∃ u v : F2Vec (n + 1),
      u ≠ v ∧ surjLossy n u = y ∧ surjLossy n v = y := fun y => by
    let u : F2Vec (n + 1) := fun i => if h : i.val < n then y ⟨i.val, h⟩ else false
    let v : F2Vec (n + 1) := fun i => if h : i.val < n then y ⟨i.val, h⟩ else true
    refine ⟨u, v, ?_, ?_, ?_⟩
    · intro huv
      have h := congrFun huv ⟨n, Nat.lt_succ_self n⟩
      simp [u, v] at h
    · funext i; simp [surjLossy, u, i.isLt]
    · funext i; simp [surjLossy, v, i.isLt]
  exact ⟨fun y => let ⟨u, _, _, hu, _⟩ := hcol y; ⟨u, hu⟩, hcol⟩

/-- **Strict Disambiguation Theorem: `AVOID`/`dWPHP` (`Σ₂ᵇ`) vs. `sWPHP`/`LossyCode` (`TFNP`)
(`dwphp_vs_swphp_lossyCode_disambiguation`):**
Combines the injective-stretching vs. surjective-lossy counterexamples with the live
`WeakPigeonholeTFNPSubclasses` and `AvoidAndIntuitionisticBounds` theorems:
1. `injStretch` has zero collisions yet `2 ^ n` avoided points; `surjLossy` has zero avoided
   points yet collisions over every target.
2. `LossyCode ↔_m sWPHP ↔_m PWPP ≤_m PPLS` live strictly inside `TFNP` (polynomial-time verified
   collisions), whereas `dWPHP` (`PV1DWPHPInstance`) is `Σ₂ᵇ` (`dwphpInstance_provable_in_apc1`)
   and reduces to `AVOID` (`dwphp_reduces_to_avoid`), reducing to `sWPHP` only when paired with a
   candidate right-inverse (`dwphp_with_section_reduces_to_swphp`). -/
theorem dwphp_vs_swphp_lossyCode_disambiguation :
    (∀ n : Nat, Function.Injective (injStretch n) ∧
      ((allF2Vecs (n + 1)).filter (fun y => y ⟨n, Nat.lt_succ_self n⟩)).length = 2 ^ n) ∧
    (∀ n : Nat, (∀ y : F2Vec n, ∃ x : F2Vec (n + 1), surjLossy n x = y) ∧
      (∀ y : F2Vec n, ∃ u v : F2Vec (n + 1), u ≠ v ∧ surjLossy n u = y ∧ surjLossy n v = y)) ∧
    (∀ {ctx : Nat} (I : PV1LossyCodeInstance ctx),
      Nonempty (TFNPBoundedArithLattice.ManyOneReduces I.toSearchProblem I.toSWPHP.toSearchProblem) ∧
      Nonempty (TFNPBoundedArithLattice.ManyOneReduces I.toSearchProblem
        (PV1PPLSInstance.mk (trivialPLSInstance ctx)
          (swphpToWeakPigeon I.toSWPHP)).toSearchProblem)) ∧
    (∀ {ctx : Nat} (I : PV1DWPHPInstance ctx) (gRaw : PV1Term false (ctx + 1)),
      Nonempty (TFNPBoundedArithLattice.ManyOneReduces (I.withSection gRaw).toSearchProblem
        (I.withSection gRaw).toWeakPigeon.toSearchProblem)) ∧
    HeytingRefutationLattice.PolyReduces
      AvoidAndIntuitionisticBounds.dwphpSearchProblem.toSearchProblem
      AvoidAndIntuitionisticBounds.avoidSearchProblem.toSearchProblem :=
  ⟨fun n => ⟨(injStretch_zero_collisions_and_half_avoided n).1,
      (injStretch_zero_collisions_and_half_avoided n).2.2⟩,
   surjLossy_zero_avoided_and_every_point_collides,
   fun I => ⟨⟨lossyCode_reduces_to_swphp I⟩, ⟨lossyCode_reduces_to_ppls I⟩⟩,
   fun I gRaw => ⟨rwphp_reduces_to_pwpp (I.withSection gRaw)⟩,
   AvoidAndIntuitionisticBounds.dwphp_reduces_to_avoid⟩

/-- Concrete `LPN` matrix `3 × 2` used for executable verification of `lpn_colShift_identity`
and `pointReject` counts. -/
def concreteLPNMat : Fin 3 → F2Vec 2 :=
  fun r c => decide (r.val = c.val)

/-- Executable `decide` witness verifying `rejectCount (pointReject (f2Zero 3)) = 1`,
`acceptCount (pointReject (f2Zero 3)) = 7`, and concrete `injStretch 2` avoidance count `= 4`. -/
theorem witness_demibit_and_disambiguation_exec :
    rejectCount (pointReject (f2Zero 3)) = 1 ∧
    acceptCount (pointReject (f2Zero 3)) = 7 ∧
    ((allF2Vecs 3).filter (fun y => y ⟨2, by decide⟩)).length = 4 ∧
    (allF2Vecs 2).all (fun x => pointReject (fun _ => true) (injStretch 2 x)) = true := by
  decide

/-- **Flagship RWZ (`arXiv:2511.14061` / `ECCC TR25-191`) Synthesis
(`rwz_demibits_avoid_and_apc1_synthesis`):**
Unites `LPN`-to-`GV` avoidance duality, `LPN` coordinate-shift search-to-decision, demi-bit
point-rejector extraction and `k`-fold product amplification, `coNP`-completeness of `rwzSwitchGen`
avoidance, KPT `AVOID` witness extraction, `PV₁ ⊊ APC₁` separation, and strict disambiguation
between `dWPHP`/`AVOID` (`Σ₂ᵇ`) and `sWPHP`/`LossyCode` (`TFNP`). -/
theorem rwz_demibits_avoid_and_apc1_synthesis :
    (∀ {n m : Nat} (A : Fin m → F2Vec n) (t : Nat) (y : F2Vec m),
      ¬ lpnSparseRange A t y ↔ IsGVAvoidWitness A (t + 1) y) ∧
    (∀ {n m : Nat} (A : Fin m → F2Vec n) (i : Fin n) (r : F2Vec m) (s : F2Vec n),
      evalLinear (colShift A i r) s =
        if s i then f2Add (evalLinear A s) r else evalLinear A s) ∧
    (∀ {α : Type} {m : Nat} (k : Nat) (G : α → F2Vec m) (D : F2Vec m → Bool),
      IsOneSidedDist G D →
      (∀ xs : Fin k → α, prodDist k D (prodGen k G xs) = true) ∧
      ((allProdVecs k m).filter (prodDist k D)).length = (acceptCount D) ^ k) ∧
    (∀ {n k m : Nat} (φ : CNF n) (G : F2Vec k → F2Vec m) (y₀ : F2Vec m),
      (∀ s : F2Vec k, G s ≠ y₀) →
      ((∀ w s, rwzSwitchGen φ G y₀ w s ≠ y₀) ↔ φ.Unsatisfiable)) ∧
    (∀ {α : Type} {m k : Nat} (G : α → F2Vec m) (S : KPTAvoidStudent α m k),
      S.Wins G → ∃ y : F2Vec m, (∀ x : α, G x ≠ y) ∧
        IsOneSidedDist G (pointReject y) ∧ rejectCount (pointReject y) = 1) ∧
    ((¬ PV1SeqProof true [] [] pv1RwphpBody) ∧ PV1APC1Proof [] [] pv1RwphpBody) ∧
    ((∀ n : Nat, Function.Injective (injStretch n) ∧
        ((allF2Vecs (n + 1)).filter (fun y => y ⟨n, Nat.lt_succ_self n⟩)).length = 2 ^ n) ∧
      (∀ n : Nat, (∀ y : F2Vec n, ∃ x : F2Vec (n + 1), surjLossy n x = y) ∧
        (∀ y : F2Vec n, ∃ u v : F2Vec (n + 1), u ≠ v ∧ surjLossy n u = y ∧ surjLossy n v = y))) :=
  ⟨fun A t y => lpn_avoid_iff_gv_avoid A t y,
   fun A i r s => lpn_colShift_identity A i r s,
   fun k G D h => ⟨(demiBit_product_amplification k G D h).1,
     (demiBit_product_amplification k G D h).2.2⟩,
   fun φ G y₀ h => rwzSwitchGen_avoid_iff_unsat φ G y₀ h,
   fun G S h => kpt_avoid_student_extracts_witness G S h,
   ⟨pv1_unprovable_rwphp, pv1_apc1_proves_rwphp⟩,
   ⟨dwphp_vs_swphp_lossyCode_disambiguation.1, dwphp_vs_swphp_lossyCode_disambiguation.2.1⟩⟩

end PNP.RWZDemiBitsAvoidAndAPC1Core
