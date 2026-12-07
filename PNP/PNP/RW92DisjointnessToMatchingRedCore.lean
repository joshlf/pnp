/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import PNP.RW92MatchingKWGameCore
import PNP.GPWQueryToCommClassLiftingCore
import PNP.SherstovDiscrepancyAndCommLB

/-!
# The Raz–Wigderson Reduction from Set Disjointness to the Matching Game

This module proves the communication-complexity heart of Ran Raz and Avi Wigderson, *Monotone
circuits for matching require linear depth* (*J. ACM* 39(3):736–744, 1992): a deterministic
protocol for the monotone Karchmer–Wigderson game of bipartite perfect matching on `K_{n,n}`
yields a bounded-error public-coin protocol for set disjointness on `m < n` bits that
communicates twice as many bits.

1. **The gadget (`Section 1`).** Vertex `0` (on both sides) is a dummy, coordinate `i : Fin m`
   is vertex `i + 1`, and all remaining vertices are padding.
   - Alice turns `x` into the single cycle `aliceSigma x` through the dummy and her coordinates
     (`List.formPerm` of `dummy :: [coordinates of x]`), fixing every other vertex.
   - Bob turns `y` into the Hall violator `L = {dummy} ∪ coord(y)`, `N = coord(y)` with
     `|N| < |L|` (`bobN_card_lt`).
   A vertex `u` is *crossing* when `u ∈ L` and `σ u ∉ N`; these are exactly the possible
   protocol outputs. Every crossing vertex other than the dummy certifies an intersection
   (`isCross_certifies`). If `x ∩ y ≠ ∅` then some non-dummy vertex is crossing
   (`exists_certifying_cross`), because the cycle must leave the set of intersection vertices.
2. **Symmetrisation (`Section 2`).** Both parties relabel the left and right sides by public
   random permutations `ρ = (π_L, π_R)` before running the protocol. Swapping two crossing
   vertices `u₀, u₁` on the left and their partners on the right leaves the relabelled instance
   unchanged (`gadgetAlice_swapRelabel`, `gadgetBob_swapRelabel`) and swaps the decoded output
   (`gadgetOut_swapRelabel`). Hence, when `x ∩ y ≠ ∅`, the protocol returns the dummy for at most
   half of all relabellings (`two_mul_card_dummy_le`). When `x ∩ y = ∅` it always returns the dummy
   (`gadgetOut_eq_dummy_of_disjoint`).
3. **The randomized protocol (`Section 3`).** Running the relabelled protocol twice with
   independent relabellings and accepting iff both runs return the dummy gives one-sided error
   at most `1/4`, so `HasBPPCost (disjFn m) (2 * π.depth)` (`rw92_disj_hasBPPCost`). The two runs
   are composed with the published sequential composition `protoBind`.
4. **Linear lower bound (`Section 4`).** Combined with the published unconditional
   `R_{1/3}(DISJ_{192r-1}) ≥ (r - 6) / 120` (`disj_bpp_lb`, Razborov's corruption bound on balanced
   `(48r, 48r)`-subset pairs), every protocol for the monotone game of `bipPMFn n` has depth at
   least `(n - 1343) / 46080` (`rw92_kw_bipPM_linear`).
5. **Every input length (`Section 5`).** Zero-padding shows randomized disjointness complexity is
   monotone in the length (`disj_hasBPPCost_mono`), so `R_{1/3}(DISJ_m) ≥ (m - 1342) / 23040` for
   every `m` (`razborov_disj_linear`).
-/

set_option linter.unusedSectionVars false

namespace PNP.RW92DisjointnessToMatchingRedCore

open PNP.FiniteSearch (Assignment)
open PNP.MonotoneKWAndRazborovBarrier (KWProtocol)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol)
open PNP.CommunicationComplexityClassesCore (PubRandProtocol countFin HasBPPCost)
open PNP.GPWQueryToCommClassLiftingCore (disjFn disj_bpp_lb)
open PNP.RW92MatchingKWGameCore
open PNP.SherstovDiscrepancyAndCommLB (protoBind protoBind_eval protoBind_ccCost_le)

/-! ## Section 1: The gadget -/

section Gadget

variable {m n : Nat} (hmn : m + 1 ≤ n)

/-- The dummy vertex `0` (used on both sides of `K_{n,n}`). -/
def dummyVert : Fin n :=
  ⟨0, by omega⟩

/-- The vertex `i + 1` of coordinate `i : Fin m`. -/
def coordVert (i : Fin m) : Fin n :=
  ⟨i.val + 1, by omega⟩

/-- Coordinate vertices are pairwise distinct. -/
theorem coordVert_injective : Function.Injective (coordVert hmn) := by
  intro i j h
  have := congrArg Fin.val h
  simp only [coordVert] at this
  exact Fin.ext (by omega)

/-- No coordinate vertex is the dummy vertex. -/
theorem coordVert_ne_dummy (i : Fin m) : coordVert hmn i ≠ dummyVert hmn := by
  intro h
  have := congrArg Fin.val h
  simp [coordVert, dummyVert] at this

/-- Alice's cycle list: the dummy vertex followed by the coordinate vertices of `x` in order. -/
def xList (x : Fin m → Bool) : List (Fin n) :=
  dummyVert hmn :: ((List.finRange m).filter fun i => x i).map (coordVert hmn)

/-- Membership in Alice's cycle list. -/
theorem mem_xList (x : Fin m → Bool) (v : Fin n) :
    v ∈ xList hmn x ↔ v = dummyVert hmn ∨ ∃ i, x i = true ∧ coordVert hmn i = v := by
  simp [xList]

/-- Alice's cycle list has no duplicates. -/
theorem xList_nodup (x : Fin m → Bool) : (xList hmn x).Nodup := by
  refine List.nodup_cons.mpr ⟨?_, ?_⟩
  · intro h
    obtain ⟨i, _, hi⟩ := List.mem_map.mp h
    exact coordVert_ne_dummy hmn i hi
  · exact ((List.nodup_finRange m).filter _).map (coordVert_injective hmn)

/-- Alice's permutation: the single cycle through her list, fixing every other vertex. -/
def aliceSigma (x : Fin m → Bool) : Equiv.Perm (Fin n) :=
  (xList hmn x).formPerm

/-- Bob's right set `N = coord(y)`. -/
def bobN (y : Fin m → Bool) : Finset (Fin n) :=
  (Finset.univ.filter fun i => y i = true).map ⟨coordVert hmn, coordVert_injective hmn⟩

/-- Bob's left set `L = {dummy} ∪ coord(y)`. -/
def bobL (y : Fin m → Bool) : Finset (Fin n) :=
  insert (dummyVert hmn) (bobN hmn y)

/-- Membership in Bob's right set. -/
theorem mem_bobN (y : Fin m → Bool) (v : Fin n) :
    v ∈ bobN hmn y ↔ ∃ i, y i = true ∧ coordVert hmn i = v := by
  simp [bobN]

/-- The dummy vertex is not in Bob's right set. -/
theorem dummy_not_mem_bobN (y : Fin m → Bool) : dummyVert hmn ∉ bobN hmn y := by
  rw [mem_bobN]
  rintro ⟨i, _, hi⟩
  exact coordVert_ne_dummy hmn i hi

/-- Bob's right set is contained in his left set. -/
theorem bobN_subset_bobL (y : Fin m → Bool) : bobN hmn y ⊆ bobL hmn y :=
  Finset.subset_insert _ _

/-- **Bob's input is a Hall violator:** `|N| < |L|`. -/
theorem bobN_card_lt (y : Fin m → Bool) : (bobN hmn y).card < (bobL hmn y).card := by
  rw [bobL, Finset.card_insert_of_notMem (dummy_not_mem_bobN hmn y)]
  omega

/-- A *crossing* vertex: `u ∈ L` while its matching partner `σ u` lies outside `N`. The KW
outputs on the gadget are exactly the edges `(u, σ u)` at crossing vertices. -/
def IsCross (x y : Fin m → Bool) (u : Fin n) : Prop :=
  u ∈ bobL hmn y ∧ aliceSigma hmn x u ∉ bobN hmn y

/-- **Non-dummy crossing vertices certify an intersection.** If `u ≠ dummy` is crossing, then
`u = coordVert i` with `x i = y i = true`. -/
theorem isCross_certifies {x y : Fin m → Bool} {u : Fin n} (hc : IsCross hmn x y u)
    (hu : u ≠ dummyVert hmn) : ∃ i, coordVert hmn i = u ∧ x i = true ∧ y i = true := by
  obtain ⟨hL, hN⟩ := hc
  have huN : u ∈ bobN hmn y := by
    rcases Finset.mem_insert.mp hL with h | h
    · exact absurd h hu
    · exact h
  obtain ⟨i, hyi, hi⟩ := (mem_bobN hmn y u).mp huN
  refine ⟨i, hi, ?_, hyi⟩
  by_contra hxi
  have hnot : u ∉ xList hmn x := by
    rw [mem_xList]
    rintro (h | ⟨j, hxj, hj⟩)
    · exact hu h
    · have : j = i := coordVert_injective hmn (hj.trans hi.symm)
      subst this
      exact hxi hxj
  have hfix : aliceSigma hmn x u = u := List.formPerm_apply_of_notMem hnot
  rw [hfix] at hN
  exact hN huN

/-- **Intersections force a certifying crossing vertex.** If `x i = y i = true` for some `i`, then
some vertex other than the dummy is crossing. The cycle `aliceSigma x` runs through every
intersection vertex and through the dummy, which lies outside `N`; so it must leave `N` right after
some intersection vertex. -/
theorem exists_certifying_cross {x y : Fin m → Bool} (hint : ∃ i, x i = true ∧ y i = true) :
    ∃ u, u ≠ dummyVert hmn ∧ IsCross hmn x y u := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  -- `N` is closed under `σ` on Alice's list.
  have hclosed : ∀ v ∈ bobN hmn y, aliceSigma hmn x v ∈ bobN hmn y := by
    intro v hv
    by_contra hvN
    exact hno v (fun h => dummy_not_mem_bobN hmn y (h ▸ hv)) ⟨bobN_subset_bobL hmn y hv, hvN⟩
  have hpow : ∀ k : Nat, ∀ v ∈ bobN hmn y, (aliceSigma hmn x ^ k) v ∈ bobN hmn y := by
    intro k
    induction k with
    | zero => intro v hv; simpa using hv
    | succ k ih =>
        intro v hv
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact hclosed _ (ih v hv)
  obtain ⟨i, hxi, hyi⟩ := hint
  have hmem : coordVert hmn i ∈ xList hmn x := (mem_xList hmn x _).mpr (Or.inr ⟨i, hxi, rfl⟩)
  obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp hmem
  have hvN : coordVert hmn i ∈ bobN hmn y := (mem_bobN hmn y _).mpr ⟨i, hyi, rfl⟩
  have key := hpow ((xList hmn x).length - j) _ hvN
  rw [← hjv, aliceSigma, List.formPerm_pow_apply_getElem _ (xList_nodup hmn x) _ _ hj] at key
  have hidx : (j + ((xList hmn x).length - j)) % (xList hmn x).length = 0 := by
    rw [Nat.add_sub_cancel' (Nat.le_of_lt hj), Nat.mod_self]
  simp only [hidx] at key
  exact dummy_not_mem_bobN hmn y key

/-- When `x ∩ y = ∅`, the dummy vertex is the only crossing vertex. -/
theorem isCross_eq_dummy_of_disjoint {x y : Fin m → Bool}
    (hdisj : ∀ i, ¬(x i = true ∧ y i = true)) {u : Fin n} (hc : IsCross hmn x y u) :
    u = dummyVert hmn := by
  by_contra hu
  obtain ⟨i, _, hxi, hyi⟩ := isCross_certifies hmn hc hu
  exact hdisj i ⟨hxi, hyi⟩

end Gadget

/-! ## Section 2: Public-coin relabelling and the swap symmetry -/

/-- A relabelling of `K_{n,n}`: independent permutations of the left and of the right side. -/
abbrev Relabel (n : Nat) : Type :=
  Equiv.Perm (Fin n) × Equiv.Perm (Fin n)

/-- The matching `σ` after relabelling by `ρ`: `u' ↦ π_R (σ (π_L⁻¹ u'))`. -/
def relSigma {n : Nat} (ρ : Relabel n) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  ρ.1.symm.trans (σ.trans ρ.2)

/-- The image of a vertex set under a side permutation. -/
def relSet {n : Nat} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.map π.toEmbedding

/-- Membership in a relabelled vertex set. -/
theorem mem_relSet {n : Nat} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (v : Fin n) :
    v ∈ relSet π S ↔ π.symm v ∈ S :=
  Finset.mem_map_equiv

/-- Relabelling preserves cardinality. -/
theorem card_relSet {n : Nat} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    (relSet π S).card = S.card :=
  Finset.card_map _

section Relabelled

variable {m n : Nat} (hmn : m + 1 ≤ n)

/-- Alice's relabelled input graph. -/
def gadgetAlice (ρ : Relabel n) (x : Fin m → Bool) : Assignment (n * n) :=
  permAssign n (relSigma ρ (aliceSigma hmn x))

/-- Bob's relabelled input graph. -/
def gadgetBob (ρ : Relabel n) (y : Fin m → Bool) : Assignment (n * n) :=
  hallAssign n (relSet ρ.1 (bobL hmn y)) (relSet ρ.2 (bobN hmn y))

/-- Bob's relabelled graph is still a Hall violator. -/
theorem gadgetBob_card_lt (ρ : Relabel n) (y : Fin m → Bool) :
    (relSet ρ.2 (bobN hmn y)).card < (relSet ρ.1 (bobL hmn y)).card := by
  rw [card_relSet, card_relSet]; exact bobN_card_lt hmn y

/-- **Alice's gadget input is a `1`-input:** for every `x` and every relabelling, her graph is a
single perfect matching of `K_{n,n}`. -/
theorem gadgetAlice_isPM (ρ : Relabel n) (x : Fin m → Bool) :
    bipPMFn n (gadgetAlice hmn ρ x) = true :=
  bipPMFn_permAssign _

/-- **Bob's gadget input is a `0`-input:** for every `y` and every relabelling, his graph has no
perfect matching (it is a Hall violator). -/
theorem gadgetBob_noPM (ρ : Relabel n) (y : Fin m → Bool) :
    bipPMFn n (gadgetBob hmn ρ y) = false :=
  bipPMFn_hallAssign (gadgetBob_card_lt hmn ρ y)

/-- The output of the relabelled run, decoded back to an original left vertex. -/
def gadgetOut (π : KWProtocol (n * n)) (ρ : Relabel n) (x y : Fin m → Bool) : Fin n :=
  ρ.1.symm (kwMatchOut π (relSigma ρ (aliceSigma hmn x)) (relSet ρ.1 (bobL hmn y))
    (relSet ρ.2 (bobN hmn y)))

/-- The decoded output is the left endpoint of the protocol's edge, pulled back by `π_L`. -/
theorem gadgetOut_eq (π : KWProtocol (n * n)) (ρ : Relabel n) (x y : Fin m → Bool) :
    gadgetOut hmn π ρ x y = ρ.1.symm (bipLeft (π.run (gadgetAlice hmn ρ x) (gadgetBob hmn ρ y))) :=
  rfl

/-- **The decoded output is always a crossing vertex.** -/
theorem gadgetOut_isCross {π : KWProtocol (n * n)} (hπ : π.SolvesMonoKW (bipPMFn n))
    (ρ : Relabel n) (x y : Fin m → Bool) : IsCross hmn x y (gadgetOut hmn π ρ x y) := by
  obtain ⟨hL, hN, _⟩ := kwMatchOut_spec hπ (relSigma ρ (aliceSigma hmn x))
    (gadgetBob_card_lt hmn ρ y)
  rw [mem_relSet] at hL hN
  refine ⟨hL, ?_⟩
  simpa [relSigma, gadgetOut] using hN

/-- When `x ∩ y = ∅`, every relabelled run returns the dummy vertex. -/
theorem gadgetOut_eq_dummy_of_disjoint {π : KWProtocol (n * n)}
    (hπ : π.SolvesMonoKW (bipPMFn n)) (ρ : Relabel n) {x y : Fin m → Bool}
    (hdisj : ∀ i, ¬(x i = true ∧ y i = true)) : gadgetOut hmn π ρ x y = dummyVert hmn :=
  isCross_eq_dummy_of_disjoint hmn hdisj (gadgetOut_isCross hmn hπ ρ x y)

end Relabelled

/-- The relabelling `ρ` composed with the swap of `u₀, u₁` on the left and of their partners
`σ u₀, σ u₁` on the right. -/
def swapRelabel {n : Nat} (σ : Equiv.Perm (Fin n)) (u₀ u₁ : Fin n) (ρ : Relabel n) : Relabel n :=
  (ρ.1 * Equiv.swap u₀ u₁, ρ.2 * Equiv.swap (σ u₀) (σ u₁))

/-- Swapping two points that are both inside or both outside `S` preserves membership in `S`. -/
theorem swap_mem_iff {n : Nat} {S : Finset (Fin n)} {a b : Fin n} (hab : a ∈ S ↔ b ∈ S)
    (w : Fin n) : Equiv.swap a b w ∈ S ↔ w ∈ S := by
  rcases eq_or_ne w a with rfl | hwa
  · rw [Equiv.swap_apply_left]; exact hab.symm
  rcases eq_or_ne w b with rfl | hwb
  · rw [Equiv.swap_apply_right]; exact hab
  rw [Equiv.swap_apply_of_ne_of_ne hwa hwb]

/-- Composing a side permutation with a set-preserving swap does not change the relabelled set. -/
theorem relSet_mul_swap {n : Nat} (π : Equiv.Perm (Fin n)) {S : Finset (Fin n)} {a b : Fin n}
    (hab : a ∈ S ↔ b ∈ S) : relSet (π * Equiv.swap a b) S = relSet π S := by
  ext v
  rw [mem_relSet, mem_relSet]
  have : (π * Equiv.swap a b).symm v = Equiv.swap a b (π.symm v) := by
    rw [Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap]
  rw [this, swap_mem_iff hab]

/-- The core conjugation identity: `swap (σ a) (σ b) (σ (swap a b w)) = σ w`. -/
theorem swap_conj_apply {n : Nat} (σ : Equiv.Perm (Fin n)) (a b w : Fin n) :
    Equiv.swap (σ a) (σ b) (σ (Equiv.swap a b w)) = σ w := by
  rw [Equiv.swap_apply_apply]
  simp [Equiv.Perm.mul_apply]

/-- Swapping two left points and their partners on the right leaves the relabelled matching
unchanged. -/
theorem relSigma_swapRelabel {n : Nat} (σ : Equiv.Perm (Fin n)) (u₀ u₁ : Fin n) (ρ : Relabel n) :
    relSigma (swapRelabel σ u₀ u₁ ρ) σ = relSigma ρ σ := by
  ext v
  simp only [relSigma, swapRelabel, Equiv.trans_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
    Equiv.symm_swap]
  rw [swap_conj_apply]

section Symmetry

variable {m n : Nat} (hmn : m + 1 ≤ n)

/-- If `u₀, u₁` are both crossing, the swapped relabelling gives Alice the same graph. -/
theorem gadgetAlice_swapRelabel (x : Fin m → Bool) (u₀ u₁ : Fin n) (ρ : Relabel n) :
    gadgetAlice hmn (swapRelabel (aliceSigma hmn x) u₀ u₁ ρ) x = gadgetAlice hmn ρ x := by
  simp only [gadgetAlice, relSigma_swapRelabel]

/-- If `u₀, u₁` are both crossing, the swapped relabelling gives Bob the same graph. -/
theorem gadgetBob_swapRelabel {x y : Fin m → Bool} {u₀ u₁ : Fin n} (h₀ : IsCross hmn x y u₀)
    (h₁ : IsCross hmn x y u₁) (ρ : Relabel n) :
    gadgetBob hmn (swapRelabel (aliceSigma hmn x) u₀ u₁ ρ) y = gadgetBob hmn ρ y := by
  simp only [gadgetBob, swapRelabel]
  rw [relSet_mul_swap ρ.1 (iff_of_true h₀.1 h₁.1), relSet_mul_swap ρ.2 (iff_of_false h₀.2 h₁.2)]

/-- **Swap symmetry of the decoded output.** For crossing `u₀, u₁`, the swapped relabelling
returns `swap u₀ u₁` of the original decoded output. -/
theorem gadgetOut_swapRelabel (π : KWProtocol (n * n)) {x y : Fin m → Bool} {u₀ u₁ : Fin n}
    (h₀ : IsCross hmn x y u₀) (h₁ : IsCross hmn x y u₁) (ρ : Relabel n) :
    gadgetOut hmn π (swapRelabel (aliceSigma hmn x) u₀ u₁ ρ) x y =
      Equiv.swap u₀ u₁ (gadgetOut hmn π ρ x y) := by
  rw [gadgetOut_eq, gadgetOut_eq, gadgetAlice_swapRelabel, gadgetBob_swapRelabel hmn h₀ h₁]
  simp only [swapRelabel, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap]

/-- `swapRelabel` is injective in the relabelling. -/
theorem swapRelabel_injective (σ : Equiv.Perm (Fin n)) (u₀ u₁ : Fin n) :
    Function.Injective (swapRelabel σ u₀ u₁) := by
  intro ρ ρ' h
  simp only [swapRelabel, Prod.mk.injEq] at h
  exact Prod.ext (mul_right_cancel h.1) (mul_right_cancel h.2)

/-- **Exact symmetry of the output distribution.** For any two crossing vertices `u₀, u₁`, the
relabelled protocol returns `u₀` and `u₁` for exactly the same number of relabellings. -/
theorem card_gadgetOut_eq (π : KWProtocol (n * n)) {x y : Fin m → Bool} {u₀ u₁ : Fin n}
    (h₀ : IsCross hmn x y u₀) (h₁ : IsCross hmn x y u₁) :
    (Finset.univ.filter fun ρ : Relabel n => gadgetOut hmn π ρ x y = u₀).card =
      (Finset.univ.filter fun ρ : Relabel n => gadgetOut hmn π ρ x y = u₁).card := by
  have key : ∀ {a b : Fin n}, IsCross hmn x y a → IsCross hmn x y b →
      (Finset.univ.filter fun ρ : Relabel n => gadgetOut hmn π ρ x y = a).card ≤
        (Finset.univ.filter fun ρ : Relabel n => gadgetOut hmn π ρ x y = b).card := by
    intro a b ha hb
    refine Finset.card_le_card_of_injOn (swapRelabel (aliceSigma hmn x) a b)
      (fun ρ hρ => ?_) (fun ρ _ ρ' _ h => swapRelabel_injective _ _ _ h)
    have hρ' : gadgetOut hmn π ρ x y = a := (Finset.mem_filter.mp hρ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [gadgetOut_swapRelabel hmn π ha hb, hρ', Equiv.swap_apply_left]
  exact le_antisymm (key h₀ h₁) (key h₁ h₀)

/-- The set of relabellings on which the decoded output is the dummy vertex. -/
def dummySet (π : KWProtocol (n * n)) (x y : Fin m → Bool) : Finset (Relabel n) :=
  Finset.univ.filter fun ρ => gadgetOut hmn π ρ x y = dummyVert hmn

/-- **Half-probability bound.** If `x ∩ y ≠ ∅`, the relabelled protocol returns the dummy vertex
for at most half of all relabellings. -/
theorem two_mul_card_dummy_le {π : KWProtocol (n * n)} (hπ : π.SolvesMonoKW (bipPMFn n))
    {x y : Fin m → Bool} (hint : ∃ i, x i = true ∧ y i = true) :
    2 * (dummySet hmn π x y).card ≤ Fintype.card (Relabel n) := by
  by_cases hd : IsCross hmn x y (dummyVert hmn)
  · obtain ⟨u₁, hu₁, hc₁⟩ := exists_certifying_cross hmn hint
    let U : Finset (Relabel n) := Finset.univ.filter fun ρ => gadgetOut hmn π ρ x y = u₁
    have hDU : (dummySet hmn π x y).card ≤ U.card := by
      refine Finset.card_le_card_of_injOn (swapRelabel (aliceSigma hmn x) (dummyVert hmn) u₁)
        (fun ρ hρ => ?_) (fun a _ b _ hab => swapRelabel_injective _ _ _ hab)
      have hρ' : gadgetOut hmn π ρ x y = dummyVert hmn := (Finset.mem_filter.mp hρ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [gadgetOut_swapRelabel hmn π hd hc₁, hρ', Equiv.swap_apply_left]
    have hdisj : Disjoint (dummySet hmn π x y) U := by
      refine Finset.disjoint_filter.mpr fun ρ _ h1 h2 => hu₁ ?_
      exact h2.symm.trans h1
    have hunion := Finset.card_union_of_disjoint hdisj
    have hle : (dummySet hmn π x y ∪ U).card ≤ Fintype.card (Relabel n) :=
      Finset.card_le_univ _
    omega
  · have hempty : dummySet hmn π x y = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun ρ _ h => hd ?_
      rw [← h]; exact gadgetOut_isCross hmn hπ ρ x y
    rw [hempty, Finset.card_empty]
    omega

end Symmetry

/-! ## Section 3: The bounded-error public-coin protocol for disjointness -/

/-- Compile a monotone KW protocol into a deterministic two-party protocol on arbitrary inputs:
Alice encodes `x ↦ encA x`, Bob encodes `y ↦ encB y`, and the leaf variable is decoded by `dec`. -/
def kwToDet {N : Nat} {X Y α : Type} (encA : X → Assignment N) (encB : Y → Assignment N)
    (dec : Fin N → α) : KWProtocol N → DetCommProtocol X Y α
  | .leaf i => .leaf (dec i)
  | .alice bit onF onT => .alice (fun x => bit (encA x)) (kwToDet encA encB dec onF)
      (kwToDet encA encB dec onT)
  | .bob bit onF onT => .bob (fun y => bit (encB y)) (kwToDet encA encB dec onF)
      (kwToDet encA encB dec onT)

/-- `kwToDet` evaluates to the decoded output of the original protocol on the encoded inputs. -/
theorem kwToDet_eval {N : Nat} {X Y α : Type} (encA : X → Assignment N) (encB : Y → Assignment N)
    (dec : Fin N → α) (π : KWProtocol N) (x : X) (y : Y) :
    (kwToDet encA encB dec π).eval x y = dec (π.run (encA x) (encB y)) := by
  induction π with
  | leaf _ => rfl
  | alice _ onF onT ihF ihT =>
      simp only [kwToDet, DetCommProtocol.eval, KWProtocol.run]
      split_ifs <;> assumption
  | bob _ onF onT ihF ihT =>
      simp only [kwToDet, DetCommProtocol.eval, KWProtocol.run]
      split_ifs <;> assumption

/-- `kwToDet` communicates exactly as many bits as the depth of the original protocol. -/
theorem kwToDet_ccCost {N : Nat} {X Y α : Type} (encA : X → Assignment N) (encB : Y → Assignment N)
    (dec : Fin N → α) (π : KWProtocol N) : (kwToDet encA encB dec π).ccCost = π.depth := by
  induction π with
  | leaf _ => rfl
  | alice _ onF onT ihF ihT =>
      simp only [kwToDet, DetCommProtocol.ccCost, KWProtocol.depth, ihF, ihT]
  | bob _ onF onT ihF ihT =>
      simp only [kwToDet, DetCommProtocol.ccCost, KWProtocol.depth, ihF, ihT]

section Protocol

variable {m n : Nat} (hmn : m + 1 ≤ n)

/-- Does the edge variable `e`, read in the relabelled instance `ρ`, decode to the dummy vertex? -/
def decodesDummy (ρ : Relabel n) (e : Fin (n * n)) : Bool :=
  decide (ρ.1.symm (bipLeft e) = dummyVert hmn)

/-- One relabelled run of `π`, with leaf decoder `dec`. -/
def oneRun (π : KWProtocol (n * n)) (ρ : Relabel n) {α : Type} (dec : Fin (n * n) → α) :
    DetCommProtocol (Fin m → Bool) (Fin m → Bool) α :=
  kwToDet (gadgetAlice hmn ρ) (gadgetBob hmn ρ) dec π

/-- Two independent relabelled runs; accept (`true`, "disjoint") iff both return the dummy. -/
def twoRun (π : KWProtocol (n * n)) (ω : Relabel n × Relabel n) :
    DetCommProtocol (Fin m → Bool) (Fin m → Bool) Bool :=
  protoBind (oneRun hmn π ω.1 (decodesDummy hmn ω.1))
    fun b => oneRun hmn π ω.2 fun e => b && decodesDummy hmn ω.2 e

/-- `twoRun` accepts exactly when both relabelled runs return the dummy vertex. -/
theorem twoRun_eval (π : KWProtocol (n * n)) (ω : Relabel n × Relabel n) (x y : Fin m → Bool) :
    (twoRun hmn π ω).eval x y =
      (decide (gadgetOut hmn π ω.1 x y = dummyVert hmn) &&
        decide (gadgetOut hmn π ω.2 x y = dummyVert hmn)) := by
  rw [twoRun, protoBind_eval, oneRun, kwToDet_eval, oneRun, kwToDet_eval]
  rfl

/-- `twoRun` communicates at most `2 * π.depth` bits. -/
theorem twoRun_ccCost_le (π : KWProtocol (n * n)) (ω : Relabel n × Relabel n) :
    (twoRun (m := m) hmn π ω).ccCost ≤ 2 * π.depth := by
  unfold twoRun
  refine (protoBind_ccCost_le _ _ (C := π.depth) fun b => (kwToDet_ccCost _ _ _ π).le).trans ?_
  rw [oneRun, kwToDet_ccCost]
  omega

/-- The Raz–Wigderson public-coin protocol: the random string is a pair of relabellings. -/
noncomputable def rw92Protocol (π : KWProtocol (n * n)) : PubRandProtocol (Fin m → Bool) (Fin m → Bool) Bool where
  R := Fintype.card (Relabel n × Relabel n)
  hR := Fintype.card_pos
  prot r := twoRun hmn π ((Fintype.equivFin _).symm r)
  cost := 2 * π.depth
  cost_le _ := twoRun_ccCost_le hmn π _

end Protocol

/-- Counting random strings through the canonical equivalence `Fin (card Ω) ≃ Ω`. -/
theorem countFin_equivFin {Ω : Type} [Fintype Ω] [DecidableEq Ω] (q : Ω → Bool) :
    countFin (fun r => q ((Fintype.equivFin Ω).symm r)) =
      (Finset.univ.filter fun ω => q ω = true).card := by
  unfold countFin
  refine Finset.card_bij (fun r _ => (Fintype.equivFin Ω).symm r) (fun r hr => ?_)
    (fun a _ b _ h => (Fintype.equivFin Ω).symm.injective h) (fun ω hω => ?_)
  · simpa using hr
  · exact ⟨Fintype.equivFin Ω ω, by simpa using hω, by simp⟩

/-- Set disjointness `disjFn m x y` is `true` exactly when no coordinate is set in both inputs. -/
theorem disjFn_eq_true_iff {m : Nat} (x y : Fin m → Bool) :
    disjFn m x y = true ↔ ∀ i, ¬(x i = true ∧ y i = true) := by
  simp only [disjFn, List.all_eq_true, List.mem_finRange, true_implies, Bool.not_eq_true',
    Bool.and_eq_false_iff]
  refine forall_congr' fun i => ?_
  cases x i <;> cases y i <;> simp

/-- **Raz–Wigderson reduction.** For `m + 1 ≤ n`, every deterministic protocol `π` for the
monotone Karchmer–Wigderson game of `bipPMFn n` yields a public-coin protocol computing set
disjointness on `m` bits with error at most `1/3` (in fact one-sided error at most `1/4`) using
`2 * π.depth` bits: `R_{1/3}(DISJ_m) ≤ 2 · D^{cc}(KW_m(BipPM_n))`. -/
theorem rw92_disj_hasBPPCost {m n : Nat} (hmn : m + 1 ≤ n) {π : KWProtocol (n * n)}
    (hπ : π.SolvesMonoKW (bipPMFn n)) : HasBPPCost (disjFn m) (2 * π.depth) := by
  classical
  refine ⟨rw92Protocol hmn π, le_refl _, fun x y => ?_⟩
  show 3 * countFin (fun r => (twoRun hmn π ((Fintype.equivFin _).symm r)).eval x y !=
      disjFn m x y) ≤ Fintype.card (Relabel n × Relabel n)
  rw [countFin_equivFin (fun ω => (twoRun hmn π ω).eval x y != disjFn m x y)]
  cases hd : disjFn m x y with
  | true =>
      have hdisj := (disjFn_eq_true_iff x y).mp hd
      have hempty : (Finset.univ.filter fun ω : Relabel n × Relabel n =>
          ((twoRun hmn π ω).eval x y != true) = true) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun ω _ => ?_
        rw [twoRun_eval, gadgetOut_eq_dummy_of_disjoint hmn hπ _ hdisj,
          gadgetOut_eq_dummy_of_disjoint hmn hπ _ hdisj]
        simp
      rw [hempty, Finset.card_empty]
      omega
  | false =>
      have hint : ∃ i, x i = true ∧ y i = true := by
        by_contra h
        simp only [not_exists] at h
        rw [(disjFn_eq_true_iff x y).mpr h] at hd
        cases hd
      have hfilt : (Finset.univ.filter fun ω : Relabel n × Relabel n =>
          ((twoRun hmn π ω).eval x y != false) = true) =
          dummySet hmn π x y ×ˢ dummySet hmn π x y := by
        ext ω
        simp [twoRun_eval, dummySet]
      rw [hfilt, Finset.card_product, Fintype.card_prod]
      have h2 := two_mul_card_dummy_le hmn hπ hint
      nlinarith

/-! ## Section 4: Linear lower bound for the matching game -/

/-- **Raz–Wigderson linear lower bound for the matching game.** Every deterministic protocol for
the monotone Karchmer–Wigderson game of bipartite perfect matching on `K_{n,n}` has depth `d`
with `n ≤ 46080 * d + 1343`, i.e. `d ≥ (n - 1343) / 46080 = Ω(n)`. -/
theorem rw92_kw_bipPM_linear {n : Nat} {π : KWProtocol (n * n)}
    (hπ : π.SolvesMonoKW (bipPMFn n)) : n ≤ 46080 * π.depth + 1343 := by
  by_cases hn : 192 ≤ n
  · have hr : 1 ≤ n / 192 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
    have hmn : 192 * (n / 192) - 1 + 1 ≤ n := by omega
    have hbpp := rw92_disj_hasBPPCost hmn hπ
    have hlb := disj_bpp_lb hr hbpp
    omega
  · omega

/-- **Randomized disjointness lower-bounds the matching game.** For `r ≥ 1` and `192 r ≤ n`,
`r ≤ 240 · D^{cc}(KW_m(BipPM_n)) + 6`. -/
theorem rw92_kw_bipPM_ge_disj {n r : Nat} (hr : 1 ≤ r) (hrn : 192 * r ≤ n)
    {π : KWProtocol (n * n)} (hπ : π.SolvesMonoKW (bipPMFn n)) : r ≤ 240 * π.depth + 6 := by
  have hmn : 192 * r - 1 + 1 ≤ n := by omega
  have hlb := disj_bpp_lb hr (rw92_disj_hasBPPCost hmn hπ)
  omega

/-! ## Section 5: Razborov's linear bound for every input length -/

/-- Pre-compose the inputs of a deterministic protocol with maps `fA` (Alice) and `fB` (Bob). -/
def detComap {X Y X' Y' α : Type} (fA : X' → X) (fB : Y' → Y) :
    DetCommProtocol X Y α → DetCommProtocol X' Y' α
  | .leaf a => .leaf a
  | .alice f l r => .alice (fun x => f (fA x)) (detComap fA fB l) (detComap fA fB r)
  | .bob g l r => .bob (fun y => g (fB y)) (detComap fA fB l) (detComap fA fB r)

/-- Evaluation of a pre-composed protocol. -/
theorem detComap_eval {X Y X' Y' α : Type} (fA : X' → X) (fB : Y' → Y)
    (P : DetCommProtocol X Y α) (x : X') (y : Y') :
    (detComap fA fB P).eval x y = P.eval (fA x) (fB y) := by
  induction P with
  | leaf _ => rfl
  | alice _ l r ihl ihr =>
      simp only [detComap, DetCommProtocol.eval]
      split_ifs <;> assumption
  | bob _ l r ihl ihr =>
      simp only [detComap, DetCommProtocol.eval]
      split_ifs <;> assumption

/-- Pre-composition does not change the communication cost. -/
theorem detComap_ccCost {X Y X' Y' α : Type} (fA : X' → X) (fB : Y' → Y)
    (P : DetCommProtocol X Y α) : (detComap fA fB P).ccCost = P.ccCost := by
  induction P with
  | leaf _ => rfl
  | alice _ l r ihl ihr => simp only [detComap, DetCommProtocol.ccCost, ihl, ihr]
  | bob _ l r ihl ihr => simp only [detComap, DetCommProtocol.ccCost, ihl, ihr]

/-- Zero-padding of an `m'`-bit input to `m` bits. -/
def padVec {m' m : Nat} (x : Fin m' → Bool) : Fin m → Bool :=
  fun i => if h : i.val < m' then x ⟨i.val, h⟩ else false

/-- Zero-padding preserves set disjointness. -/
theorem disjFn_padVec {m' m : Nat} (hm : m' ≤ m) (x y : Fin m' → Bool) :
    disjFn m (padVec x) (padVec y) = disjFn m' x y := by
  apply Bool.eq_iff_iff.mpr
  rw [disjFn_eq_true_iff, disjFn_eq_true_iff]
  constructor
  · intro h j hj
    apply h (Fin.castLE hm j)
    simpa [padVec] using hj
  · intro h i hi
    by_cases hlt : i.val < m'
    · apply h ⟨i.val, hlt⟩
      simpa [padVec, hlt] using hi
    · simp [padVec, hlt] at hi

/-- Randomized disjointness complexity is monotone in the input length. -/
theorem disj_hasBPPCost_mono {m' m c : Nat} (hm : m' ≤ m) (h : HasBPPCost (disjFn m) c) :
    HasBPPCost (disjFn m') c := by
  obtain ⟨π, hcost, herr⟩ := h
  let P' : PubRandProtocol (Fin m' → Bool) (Fin m' → Bool) Bool :=
    { R := π.R
      hR := π.hR
      prot := fun r => detComap padVec padVec (π.prot r)
      cost := π.cost
      cost_le := fun r => by rw [detComap_ccCost]; exact π.cost_le r }
  refine ⟨P', hcost, fun x y => ?_⟩
  have := herr (padVec x) (padVec y)
  simp only [P', detComap_eval]
  simpa only [disjFn_padVec hm] using this

/-- **Razborov's linear lower bound for every length.** Every public-coin protocol computing
set disjointness on `m` bits with error at most `1/3` and cost `c` satisfies
`m ≤ 23040 * c + 1342`, i.e. `R_{1/3}(DISJ_m) = Ω(m)`. -/
theorem razborov_disj_linear {m c : Nat} (h : HasBPPCost (disjFn m) c) : m ≤ 23040 * c + 1342 := by
  by_cases hm : 191 ≤ m
  · have hr : 1 ≤ (m + 1) / 192 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
    have hle : 192 * ((m + 1) / 192) - 1 ≤ m := by omega
    have hlb := disj_bpp_lb hr (disj_hasBPPCost_mono hle h)
    omega
  · omega

/-- **The reduction in complexity-measure form.** For every `m`, a deterministic depth-`d` protocol
for the matching game on `K_{m+1,m+1}` gives `R_{1/3}(DISJ_m) ≤ 2 d`, and hence
`m ≤ 46080 * d + 1342`. -/
theorem rw92_disj_le_two_kw (m : Nat) {π : KWProtocol ((m + 1) * (m + 1))}
    (hπ : π.SolvesMonoKW (bipPMFn (m + 1))) :
    HasBPPCost (disjFn m) (2 * π.depth) ∧ m ≤ 46080 * π.depth + 1342 := by
  have h := rw92_disj_hasBPPCost (Nat.le_refl (m + 1)) hπ
  refine ⟨h, ?_⟩
  have := razborov_disj_linear h
  omega

end PNP.RW92DisjointnessToMatchingRedCore
