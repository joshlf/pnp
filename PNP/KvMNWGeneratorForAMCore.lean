/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KvMOracleCircuitHardnessCore
import Mathlib.LinearAlgebra.Lagrange

/-!
# The Nisan–Wigderson Generator Against Oracle Circuits

This module proves the relativized Nisan–Wigderson theorem used by Klivans and van Melkebeek,
*Graph Nonisomorphism Has Subexponential Size Proofs Unless the Polynomial-Time Hierarchy
Collapses* (*SIAM J. Comput.* 31(5):1501–1526, 2002; *STOC 1999*). The theorem holds for every
oracle `A`, with explicit sizes.

1. **Reconstruction (`relativized_nw_reconstruction`).** Let `S` be an `(ℓ, a)`-design of `M` sets
   (`IsNWDesign`, from the published module `PNP.HardnessVsRandomnessNW`) and
   `f : {0,1}^ℓ → {0,1}`. Suppose an `A`-oracle circuit `D` distinguishes `nwGen S f (U_d)` from
   `U_M` with advantage `≥ 1/invEps`. Then some `A`-oracle circuit `C` of size
   `≤ size D + M (7 · 2^a + 1) + 2`, making exactly the oracle queries of `D`, agrees with `f` on
   a `1/2 + 1/(invEps · M)` fraction of `{0,1}^ℓ`. The circuit is `D` fed by the relativized next-bit
   predictor (`predGenC`), where each earlier output bit is computed by a junta circuit on the
   `≤ a` seed positions shared with the predicted bit (`juntaC`). Neither ingredient inspects the
   oracle.

2. **Security (`relativized_nw_generator_fools_oracle_circuits`, `kvm_nw_prg_security`).** If `f`
   is average-case hard for `A`-oracle circuits of size `s + M (7 · 2^a + 1) + 2` with bias
   `1/(invEps · M)`, then `nwGen S f` fools every `A`-oracle circuit of size `≤ s` to within
   `1/invEps`. `kvm_nw_prg_security` instantiates this with the published polynomial design
   `polyNWDesign` (seed length `q²`, output length `q^(a+1)` for a prime `q ≥ ℓ`).

3. **Oracle-free distinguishers (`nw_fools_oracle_free_circuits`).** Hardness against `A`-oracle
   circuits also gives fooling of oracle-free circuits evaluated relative to any oracle.

4. **Low-degree extension and local self-correction (`kvm_relativized_lde_and_local_correction`).**
   The multilinear extension `mle f` of a truth table over a finite field `F` agrees with `f` on
   the cube (`mle_agrees`). On every line it is a polynomial of degree `≤ m`
   (`mle_lowDegreeOnLines`). Let `g` differ from it on at most `δ` points. The line corrector
   `lineCorrect g T x y = Σ_{t ∈ T} c_t · g (x + t • y)` uses `m + 1` nonzero nodes `T` and
   Lagrange coefficients `c_t`. At every point `x` it returns `mle f x` for all but `(m + 1) δ`
   directions `y` (`line_self_correction`). The corrector reads `g` only at the points
   `x + t • y` (`lineCorrect_query_access`), so the argument does not depend on how `g` is
   computed, in particular not on an oracle.

**Scope.** The generator theorem assumes average-case hardness against oracle circuits. Section 4
is the first step of the worst-case-to-average-case conversion, stated for functions. It is not
compiled into oracle circuits, which would require Boolean circuits for the field arithmetic. The
remaining step, amplifying mild hardness to `1/2 + 2^{-Ω(m)}` (Yao's XOR lemma or Impagliazzo's
hardcore lemma, relativized), is not proved here. So the average-case theorem above is kept
separate from any worst-case hypothesis.
-/

namespace PNP.KvMNWGeneratorForAMCore

open PNP.HardnessVsRandomnessNW
open PNP.KvMOracleCircuitHardnessCore

/-! ## Section 1: Seed Restrictions -/

private theorem indexInList_some {α : Type} [DecidableEq α] :
    ∀ (l : List α) (x : α) (i : Nat),
      indexInList l x = some i → ∃ hi : i < l.length, l[i] = x
  | [], _, _, h => by cases h
  | y :: ys, x, i, h => by
      dsimp only [indexInList] at h
      by_cases hyx : y = x
      · simp only [hyx, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨Nat.zero_lt_succ _, hyx⟩
      · simp only [hyx, ↓reduceIte] at h
        cases hsub : indexInList ys x with
        | none => rw [hsub] at h; cases h
        | some j =>
            rw [hsub] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨hj, hget⟩ := indexInList_some ys x j hsub
            exact ⟨Nat.succ_lt_succ hj, hget⟩

private theorem allFinVecs_ne_nil' (n : Nat) : allFinVecs n ≠ [] := by
  intro hnil
  have h := congrArg List.length hnil
  rw [allFinVecs_length, List.length_nil] at h
  have := Nat.one_le_two_pow (n := n)
  omega

private theorem list_sum_ite_const' {α : Type} (xs : List α) (p : α → Bool) (c : Nat) :
    (xs.map fun x => if p x then c else 0).sum = (xs.filter p).length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
      cases p x with
      | true => simp [Nat.add_mul, Nat.add_comm]
      | false => simp

/-- Every index listed by `overlapVarIndices` is a valid coordinate `< ℓ`. -/
theorem overlap_lt {d ℓ : Nat} (A B : Finset (Fin d)) :
    ∀ v ∈ overlapVarIndices (ℓ := ℓ) A B, v < ℓ := by
  intro v hv
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv
  exact k.isLt

/-- The coordinates of `A` lying in `B` number at most `|B ∩ A|`. -/
theorem overlap_length_le {d ℓ : Nat} {A B : Finset (Fin d)} (hA : A.card = ℓ) :
    (overlapVarIndices (ℓ := ℓ) A B).length ≤ (B ∩ A).card := by
  dsimp only [overlapVarIndices]
  rw [List.length_map, ← finsetElems_length (B ∩ A)]
  let elemsA := finsetElems A
  let flt := (List.finRange ℓ).filter (fun k =>
    match elemsA[k.val]? with
    | some p => decide (p ∈ B)
    | none => false)
  have hnd : flt.Nodup := (List.nodup_finRange ℓ).filter _
  let g : Fin ℓ → Fin d := fun k =>
    elemsA[k.val]'(by dsimp only [elemsA]; rw [finsetElems_length, hA]; exact k.isLt)
  apply nodup_length_le_of_inj_maps g hnd
  · intro k hk
    have hk_p := (List.mem_filter.mp hk).2
    have hk_lt : k.val < elemsA.length := by
      dsimp only [elemsA]; rw [finsetElems_length, hA]; exact k.isLt
    rw [List.getElem?_eq_getElem hk_lt] at hk_p
    have hfB : g k ∈ B := decide_eq_true_eq.mp hk_p
    have hfA : g k ∈ A := mem_finsetElems.mp (List.getElem_mem hk_lt)
    exact mem_finsetElems.mpr (Finset.mem_inter.mpr ⟨hfB, hfA⟩)
  · intro k₁ _ k₂ _ heq
    have hndA : elemsA.Nodup := finsetElems_nodup A
    exact Fin.ext ((List.Nodup.getElem_inj_iff hndA).mp heq)

/-- After planting `x` on the coordinates of `A`, the bits read by `B` depend only on the
coordinates of `x` listed by `overlapVarIndices A B`. -/
theorem mergeSeed_local {d ℓ : Nat} {A B : Finset (Fin d)} (hA : A.card = ℓ)
    (z₀ : Fin d → Bool) {x₁ x₂ : Fin ℓ → Bool}
    (hagree : ∀ k : Fin ℓ, k.val ∈ overlapVarIndices (ℓ := ℓ) A B → x₁ k = x₂ k) :
    restrictBit (ℓ := ℓ) B (mergeSeed A z₀ x₁) = restrictBit (ℓ := ℓ) B (mergeSeed A z₀ x₂) := by
  funext q
  dsimp only [restrictBit]
  let elemsB := finsetElems B
  cases hB : elemsB[q.val]? with
  | none => rfl
  | some p =>
      have hpB : p ∈ B := by
        obtain ⟨hq_lt, hp_eq⟩ : ∃ hq_lt : q.val < elemsB.length, elemsB[q.val] = p := by
          by_cases hlt : q.val < elemsB.length
          · rw [List.getElem?_eq_getElem hlt] at hB
            exact ⟨hlt, Option.some.inj hB⟩
          · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hB
            cases hB
        exact mem_finsetElems.mp (hp_eq ▸ List.getElem_mem hq_lt)
      dsimp only [mergeSeed]
      let elemsA := finsetElems A
      cases hidx : indexInList elemsA p with
      | none => rfl
      | some k =>
          obtain ⟨hk_lt, hp_eqA⟩ := indexInList_some elemsA p k hidx
          have hk : k < ℓ := by
            dsimp only [elemsA] at hk_lt; rw [finsetElems_length, hA] at hk_lt; exact hk_lt
          simp only [hk, ↓reduceDIte]
          apply hagree ⟨k, hk⟩
          refine List.mem_map.mpr ⟨⟨k, hk⟩, List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩, rfl⟩
          change (match elemsA[k]? with | some p => decide (p ∈ B) | none => false) = true
          rw [List.getElem?_eq_getElem hk_lt, hp_eqA]
          exact decide_eq_true hpB

/-- Averaging over the coordinates outside `A`: summing, over all seeds `z_out`, the number of
`x` with `Q (mergeSeed A z_out x)` gives `2^ℓ` times the number of seeds satisfying `Q`. -/
theorem swap_slice_count {d ℓ : Nat} {A : Finset (Fin d)} (hA : A.card = ℓ)
    (Q : (Fin d → Bool) → Bool) :
    ((allFinVecs d).map fun z_out =>
      ((allFinVecs ℓ).filter (fun x => Q (mergeSeed A z_out x))).length).sum =
    2 ^ ℓ * ((allFinVecs d).filter Q).length := by
  let pairs : List ((Fin d → Bool) × (Fin ℓ → Bool)) :=
    (allFinVecs d).flatMap fun z => (allFinVecs ℓ).map fun x => (z, x)
  have hpairs_nodup : pairs.Nodup := by
    dsimp only [pairs]
    refine List.nodup_flatMap.mpr ⟨fun z _ =>
      (allFinVecs_nodup ℓ).map (fun x₁ x₂ h => (Prod.mk.inj h).2), ?_⟩
    refine (allFinVecs_nodup d).pairwise_of_forall_ne ?_
    intro z₁ _ z₂ _ hne p hp₁ hp₂
    obtain ⟨x₁, _, rfl⟩ := List.mem_map.mp hp₁
    obtain ⟨x₂, _, h2⟩ := List.mem_map.mp hp₂
    exact hne (Prod.mk.inj h2).1.symm
  have hpairs_mem : ∀ p : (Fin d → Bool) × (Fin ℓ → Bool), p ∈ pairs := by
    rintro ⟨z, x⟩
    exact List.mem_flatMap.mpr ⟨z, mem_allFinVecs d z, List.mem_map.mpr ⟨x, mem_allFinVecs ℓ x, rfl⟩⟩
  let σ : (Fin d → Bool) × (Fin ℓ → Bool) → (Fin d → Bool) × (Fin ℓ → Bool) :=
    fun p => (mergeSeed A p.1 p.2, restrictBit A p.1)
  have hσ_inv : ∀ p, σ (σ p) = p := by
    rintro ⟨z, x⟩
    dsimp only [σ]
    exact Prod.ext (mergeSeed_restrictBit_inv hA z x) (restrictBit_mergeSeed hA z x)
  have hflat_filter : ∀ (xs : List (Fin d → Bool)) (P : (Fin d → Bool) × (Fin ℓ → Bool) → Bool),
      ((xs.flatMap fun z => (allFinVecs ℓ).map fun x => (z, x)).filter P).length =
      (xs.map fun z => ((allFinVecs ℓ).filter (fun x => P (z, x))).length).sum := by
    intro xs P
    induction xs with
    | nil => simp
    | cons z zs ih =>
        simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
          List.sum_cons, ih]
        apply congrArg (· + _); rw [List.filter_map, List.length_map]; rfl
  have hinv := filter_length_involution hpairs_nodup hpairs_mem σ hσ_inv (fun p => Q p.1)
  have hlhs : (pairs.filter (fun p => Q (σ p).1)).length =
      ((allFinVecs d).map fun z_out =>
        ((allFinVecs ℓ).filter (fun x => Q (mergeSeed A z_out x))).length).sum := by
    exact hflat_filter (allFinVecs d) (fun p => Q (mergeSeed A p.1 p.2))
  have hrhs : (pairs.filter (fun p => Q p.1)).length =
      2 ^ ℓ * ((allFinVecs d).filter Q).length := by
    rw [hflat_filter (allFinVecs d) (fun p => Q p.1)]
    have hstep : ∀ z : Fin d → Bool,
        ((allFinVecs ℓ).filter (fun _ => Q z)).length = if Q z then 2 ^ ℓ else 0 := fun z => by
      cases Q z <;> simp [allFinVecs_length]
    simp only [hstep]
    rw [list_sum_ite_const', Nat.mul_comm]
  rw [← hlhs, hinv, hrhs]

/-! ## Section 2: The Relativized Reconstruction Circuit -/

/-- The bit vector stored in a list (missing positions read as `false`). -/
def vecOf (ℓ : Nat) (xs : List Bool) : Fin ℓ → Bool := fun k => rd xs k.val

/-- Reading back an input vector. -/
@[simp] theorem vecOf_ofFn {ℓ : Nat} (x : Fin ℓ → Bool) : vecOf ℓ (List.ofFn x) = x :=
  funext fun k => rd_ofFn x k

/-- Output bit `j` of the generator when the seed carries `xs` on `S i` and `z₀` elsewhere. -/
def nwWire {M d ℓ : Nat} (S : Fin M → Finset (Fin d)) (f : (Fin ℓ → Bool) → Bool) (i j : Fin M)
    (z₀ : Fin d → Bool) : List Bool → Bool :=
  fun xs => f (restrictBit (S j) (mergeSeed (S i) z₀ (vecOf ℓ xs)))

/-- Output bit `j` depends only on the coordinates of `S i` that lie in `S j`. -/
theorem nwWire_dependsOn {M d ℓ : Nat} {S : Fin M → Finset (Fin d)} (f : (Fin ℓ → Bool) → Bool)
    {i : Fin M} (hA : (S i).card = ℓ) (j : Fin M) (z₀ : Fin d → Bool) :
    DependsOn ℓ (nwWire S f i j z₀) (overlapVarIndices (ℓ := ℓ) (S i) (S j)) := by
  intro xs ys _ _ hag
  unfold nwWire
  rw [mergeSeed_local hA z₀ (x₁ := vecOf ℓ xs) (x₂ := vecOf ℓ ys) (fun k hk => hag k.val hk)]

/-- **The reconstruction circuit.** For the hybrid index `i`, polarity `flip`, suffix `r₀`, and
fixed seed bits `z₀` outside `S i`: the relativized predictor whose earlier inputs are junta
circuits for the generator's output bits. -/
def nwRecC {M d ℓ : Nat} (S : Fin M → Finset (Fin d)) (f : (Fin ℓ → Bool) → Bool) (D : OCircuit)
    (flip : Bool) (i : Fin M) (r₀ : Fin M → Bool) (z₀ : Fin d → Bool) : OCircuit :=
  predGenC ℓ M (fun j => juntaC ℓ (nwWire S f i j z₀) (overlapVarIndices (ℓ := ℓ) (S i) (S j)))
    D flip i r₀

/-- The reconstruction circuit computes the next-bit predictor on the generator output, relative
to every oracle. -/
theorem nwRecC_evalFin (A : Oracle) {M d ℓ a : Nat} {S : Fin M → Finset (Fin d)}
    (hDes : IsNWDesign M d ℓ a S) (f : (Fin ℓ → Bool) → Bool) (D : OCircuit) (flip : Bool)
    (i : Fin M) (r₀ : Fin M → Bool) (z₀ : Fin d → Bool) (x : Fin ℓ → Bool) :
    (nwRecC S f D flip i r₀ z₀).evalFin A x =
      nextBitPred (D.evalFin A) flip i r₀ (nwGen S f (mergeSeed (S i) z₀ x)) := by
  unfold nwRecC OCircuit.evalFin
  refine predGenC_eval A _ D flip i r₀ List.length_ofFn _ (fun j _ => ?_)
  rw [juntaC_eval A _ _ (overlap_lt _ _) (nwWire_dependsOn f (hDes.1 i) j z₀) _
    List.length_ofFn]
  simp [nwWire, nwGen]

/-- Size of the reconstruction circuit: at most `size D + M (7 · 2^a + 1) + 2`. -/
theorem nwRecC_size {M d ℓ a : Nat} {S : Fin M → Finset (Fin d)} (hDes : IsNWDesign M d ℓ a S)
    (f : (Fin ℓ → Bool) → Bool) (D : OCircuit) (flip : Bool) (i : Fin M) (r₀ : Fin M → Bool)
    (z₀ : Fin d → Bool) :
    (nwRecC S f D flip i r₀ z₀).size ≤ D.size + M * (7 * 2 ^ a + 1) + 2 := by
  unfold nwRecC
  refine predGenC_size _ D flip i r₀ (by have := Nat.one_le_two_pow (n := a); omega) ?_
  intro j hj
  have hne : i ≠ j := fun h => by subst h; omega
  have hlen : (overlapVarIndices (ℓ := ℓ) (S i) (S j)).length ≤ a := by
    refine le_trans (overlap_length_le (hDes.1 i)) ?_
    rw [Finset.inter_comm]
    exact hDes.2 i j hne
  have h1 := juntaC_size ℓ (overlapVarIndices (ℓ := ℓ) (S i) (S j)) (nwWire S f i j z₀)
  have h2 : 2 ^ (overlapVarIndices (ℓ := ℓ) (S i) (S j)).length ≤ 2 ^ a :=
    Nat.pow_le_pow_right (by norm_num) hlen
  omega

/-- The reconstruction circuit makes exactly the oracle queries of `D`. -/
theorem nwRecC_queries {M d ℓ : Nat} (S : Fin M → Finset (Fin d)) (f : (Fin ℓ → Bool) → Bool)
    (D : OCircuit) (flip : Bool) (i : Fin M) (r₀ : Fin M → Bool) (z₀ : Fin d → Bool) :
    (nwRecC S f D flip i r₀ z₀).queries = D.queries :=
  predGenC_queries _ D flip i r₀ (fun _ _ => juntaC_queries ℓ _ _)

/-- **Relativized Nisan–Wigderson reconstruction.** For every oracle `A`: if the `A`-oracle circuit
`D` distinguishes `nwGen S f (U_d)` from `U_M` with advantage `≥ 1/invEps`, where `S` is an
`(ℓ, a)`-design of `M ≥ 1` sets, then some `A`-oracle circuit `C` of size
`≤ size D + M (7 · 2^a + 1) + 2`, making exactly the queries of `D`, agrees with `f` on at least a
`1/2 + 1/(invEps · M)` fraction of `{0,1}^ℓ`. -/
theorem relativized_nw_reconstruction (A : Oracle) {M d ℓ a invEps : Nat} (hM : 1 ≤ M)
    {S : Fin M → Finset (Fin d)} (hDes : IsNWDesign M d ℓ a S) (f : (Fin ℓ → Bool) → Bool)
    (D : OCircuit) (hDist : DistinguishesWithInvAdv d M (nwGen S f) (D.evalFin A) invEps) :
    ∃ C : OCircuit,
      C.size ≤ D.size + M * (7 * 2 ^ a + 1) + 2 ∧ C.queries = D.queries ∧
      (invEps * M) * 2 ^ ℓ + 2 * 2 ^ ℓ ≤ 2 * (invEps * M) * agreeCount ℓ (C.evalFin A) f := by
  obtain ⟨i, flip, r₀, hpred⟩ := distinguisher_to_nextBit_predictor hM (nwGen S f) (D.evalFin A)
  let Q : (Fin d → Bool) → Bool :=
    fun z => nextBitPred (D.evalFin A) flip i r₀ (nwGen S f z) == nwGen S f z i
  obtain ⟨z₀, _, hz₀⟩ := exists_mem_nat_mul_ge_sum (allFinVecs d) (allFinVecs_ne_nil' d)
    (fun z_out => ((allFinVecs ℓ).filter (fun x => Q (mergeSeed (S i) z_out x))).length)
  rw [swap_slice_count (hDes.1 i) Q, allFinVecs_length] at hz₀
  refine ⟨nwRecC S f D flip i r₀ z₀, nwRecC_size hDes f D flip i r₀ z₀,
    nwRecC_queries S f D flip i r₀ z₀, ?_⟩
  have hagree_eq : agreeCount ℓ ((nwRecC S f D flip i r₀ z₀).evalFin A) f =
      ((allFinVecs ℓ).filter (fun x => Q (mergeSeed (S i) z₀ x))).length := by
    dsimp only [agreeCount, Q]; apply congrArg List.length; apply List.filter_congr; intro x _
    rw [nwRecC_evalFin A hDes f D flip i r₀ z₀ x]; dsimp only [nwGen]
    rw [restrictBit_mergeSeed (hDes.1 i) z₀ x]
  rw [hagree_eq]
  dsimp only [DistinguishesWithInvAdv] at hDist
  have hpow_pos : 0 < 2 ^ d * 2 ^ M := Nat.mul_pos (Nat.two_pow_pos d) (Nat.two_pow_pos M)
  have hstep1 : invEps * M * 2 ^ d * 2 ^ M + 2 * (2 ^ d * 2 ^ M) ≤
      2 * invEps * M * 2 ^ M * ((allFinVecs d).filter Q).length := by
    have h1 := Nat.mul_le_mul_left invEps hpred
    have h2 := Nat.mul_le_mul_left 2 hDist
    dsimp only [Q]; rw [Nat.mul_add] at h1; simp only [Nat.mul_assoc] at h1 h2 ⊢
    rw [Nat.mul_left_comm invEps 2, Nat.mul_left_comm invEps 2] at h1; omega
  have hstep2 : (2 ^ d * 2 ^ M) * ((invEps * M) * 2 ^ ℓ + 2 * 2 ^ ℓ) ≤
      (2 ^ d * 2 ^ M) *
        (2 * (invEps * M) * ((allFinVecs ℓ).filter (fun x => Q (mergeSeed (S i) z₀ x))).length) := by
    have h1 := Nat.mul_le_mul_right (2 ^ ℓ) hstep1
    have h2 := Nat.mul_le_mul_left (2 * invEps * M * 2 ^ M) hz₀
    have hl : (invEps * M * 2 ^ d * 2 ^ M + 2 * (2 ^ d * 2 ^ M)) * 2 ^ ℓ =
        (2 ^ d * 2 ^ M) * ((invEps * M) * 2 ^ ℓ + 2 * 2 ^ ℓ) := by
      rw [Nat.add_mul, Nat.mul_add]; exact congrArg₂ (· + ·) (by ac_rfl) (by ac_rfl)
    have hm1 : 2 * invEps * M * 2 ^ M * ((allFinVecs d).filter Q).length * 2 ^ ℓ =
        2 * invEps * M * 2 ^ M * (2 ^ ℓ * ((allFinVecs d).filter Q).length) := by ac_rfl
    have hr : 2 * invEps * M * 2 ^ M *
        (2 ^ d * ((allFinVecs ℓ).filter (fun x => Q (mergeSeed (S i) z₀ x))).length) =
        (2 ^ d * 2 ^ M) * (2 * (invEps * M) *
          ((allFinVecs ℓ).filter (fun x => Q (mergeSeed (S i) z₀ x))).length) := by ac_rfl
    rw [hl, hm1] at h1; rw [hr] at h2; exact Nat.le_trans h1 h2
  exact Nat.le_of_mul_le_mul_left hstep2 hpow_pos

/-! ## Section 3: Security Against Oracle Circuits -/

/-- **Relativized Nisan–Wigderson generator theorem.** For every oracle `A`: if `f` is
`(s + M (7 · 2^a + 1) + 2, invEps · M)`-average-case hard for `A`-oracle circuits and `S` is an
`(ℓ, a)`-design of `M ≥ 1` sets, then `nwGen S f` fools every `A`-oracle circuit of size `≤ s` to
within advantage `< 1/invEps`. -/
theorem relativized_nw_generator_fools_oracle_circuits (A : Oracle) {M d ℓ a s invEps : Nat}
    (hM : 1 ≤ M) {S : Fin M → Finset (Fin d)} (hDes : IsNWDesign M d ℓ a S)
    {f : (Fin ℓ → Bool) → Bool}
    (hHard : AvgHardForOracle A ℓ (s + M * (7 * 2 ^ a + 1) + 2) (invEps * M) f) :
    FoolsOracleCircuits A d M (nwGen S f) s invEps := by
  intro D hDs hDist
  obtain ⟨C, hCs, _, hCagree⟩ := relativized_nw_reconstruction A hM hDes f D hDist
  exact hHard C (by omega) hCagree

/-- **Polynomial-design instantiation.** For a prime `q ≥ ℓ` and every oracle `A`, the published
design `polyNWDesign q ℓ a` turns an `(s + q^(a+1) (7 · 2^a + 1) + 2, invEps · q^(a+1))`-hard `f`
into a generator from `q²` to `q^(a+1)` bits fooling all `A`-oracle circuits of size `≤ s`. -/
theorem kvm_nw_prg_security (A : Oracle) {q ℓ a s invEps : Nat} (hprime : Nat.Prime q)
    (hq : ℓ ≤ q) {f : (Fin ℓ → Bool) → Bool}
    (hHard : AvgHardForOracle A ℓ (s + q ^ (a + 1) * (7 * 2 ^ a + 1) + 2) (invEps * q ^ (a + 1)) f) :
    FoolsOracleCircuits A (q ^ 2) (q ^ (a + 1)) (nwGen (polyNWDesign q ℓ a hq hprime.pos) f) s
      invEps :=
  relativized_nw_generator_fools_oracle_circuits A (Nat.one_le_pow (a + 1) q hprime.pos)
    (polyNWDesign_isNWDesign hprime hq) hHard

/-- **Oracle-free distinguishers.** If `nwGen S f` fools `A`-oracle circuits of size `≤ s`, it
also fools every oracle-free circuit of size `≤ s` evaluated relative to any oracle `B`. -/
theorem nw_fools_oracle_free_circuits (A B : Oracle) {M d ℓ s invEps : Nat}
    {S : Fin M → Finset (Fin d)} {f : (Fin ℓ → Bool) → Bool}
    (hFool : FoolsOracleCircuits A d M (nwGen S f) s invEps) (D : OCircuit) (hD : D.queries = 0)
    (hs : D.size ≤ s) : ¬ DistinguishesWithInvAdv d M (nwGen S f) (D.evalFin B) invEps := by
  have : @OCircuit.evalFin B D M = @OCircuit.evalFin A D M := by
    funext x; exact eval_oracle_indep_of_queries_zero hD B A _
  rw [this]; exact hFool D hs

/-! ## Section 4: Low-Degree Extension and Local Self-Correction (Black-Box Access Only) -/

section LowDegree

open Polynomial

variable {F : Type} [Field F] [DecidableEq F]

/-- `P` is low-degree along lines: on every line `t ↦ x + t • y` it agrees with a univariate
polynomial of degree `≤ d`. Every polynomial of total degree `≤ d` has this property. -/
def LowDegreeOnLines {m : Nat} (P : (Fin m → F) → F) (d : Nat) : Prop :=
  ∀ x y : Fin m → F, ∃ q : F[X], q.natDegree ≤ d ∧ ∀ t : F, P (x + t • y) = q.eval t

/-- The Lagrange coefficient of node `t ∈ T` for interpolating the value at `0`. -/
noncomputable def lagCoef (T : Finset F) (t : F) : F := (Lagrange.basis T id t).eval 0

/-- The line corrector at `x` in direction `y`: `Σ_{t ∈ T} lagCoef T t · g (x + t • y)`. It reads
`g` only at the `|T|` points `x + t • y`. -/
noncomputable def lineCorrect {m : Nat} (g : (Fin m → F) → F) (T : Finset F) (x y : Fin m → F) :
    F :=
  ∑ t ∈ T, lagCoef T t * g (x + t • y)

/-- **Black-box access.** The corrector depends on `g` only through its values at the points
`x + t • y` (`t ∈ T`). So it applies verbatim when `g` is computed by an oracle circuit, for any
oracle. -/
theorem lineCorrect_query_access {m : Nat} (g g' : (Fin m → F) → F) (T : Finset F)
    (x y : Fin m → F) (h : ∀ t ∈ T, g (x + t • y) = g' (x + t • y)) :
    lineCorrect g T x y = lineCorrect g' T x y :=
  Finset.sum_congr rfl fun t ht => by rw [h t ht]

/-- On a function that is low-degree along lines, the corrector with `≥ d + 1` nodes is exact. -/
theorem lineCorrect_exact {m d : Nat} {P : (Fin m → F) → F} (hP : LowDegreeOnLines P d)
    {T : Finset F} (hT : d + 1 ≤ T.card) (x y : Fin m → F) : lineCorrect P T x y = P x := by
  obtain ⟨q, hq, hqe⟩ := hP x y
  have hdeg : q.degree < (T.card : WithBot Nat) := by
    refine lt_of_le_of_lt degree_le_natDegree ?_
    exact_mod_cast (by omega : q.natDegree < T.card)
  have hint := Lagrange.eq_interpolate_of_eval_eq (s := T) (v := id) (r := fun t => q.eval t)
    (Set.injOn_id _) hdeg (fun i _ => rfl)
  calc lineCorrect P T x y = ∑ t ∈ T, lagCoef T t * q.eval t := by simp [lineCorrect, hqe]
    _ = (Lagrange.interpolate T id (fun t => q.eval t)).eval 0 := by
        rw [Lagrange.interpolate_apply, eval_finsetSum]
        simp [lagCoef, mul_comm]
    _ = q.eval 0 := by rw [← hint]
    _ = P x := by simpa using (hqe 0).symm

omit [DecidableEq F] in
/-- Moving along a line in a nonzero direction scale is a bijection of `F^m`. -/
theorem card_filter_line [Fintype F] {m : Nat} (Q : (Fin m → F) → Prop) [DecidablePred Q] (x : Fin m → F)
    {t : F} (ht : t ≠ 0) :
    (Finset.univ.filter (fun y => Q (x + t • y))).card = (Finset.univ.filter Q).card := by
  apply Finset.card_bij' (fun y _ => x + t • y) (fun u _ => t⁻¹ • (u - x))
  · intro y hy; simpa using hy
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rwa [smul_smul, mul_inv_cancel₀ ht, one_smul, add_sub_cancel]
  · intro y _
    simp [smul_smul, inv_mul_cancel₀ ht]
  · intro u _
    simp [smul_smul, mul_inv_cancel₀ ht]

/-- **Local self-correction.** Let `P` be low-degree along lines (degree `≤ d`), let `T` be `d + 1`
nonzero nodes, and let `g` differ from `P` on at most `δ` points. Then for every point `x`, the
corrector at `x` is wrong for at most `(d + 1) δ` directions `y`. -/
theorem line_self_correction [Fintype F] {m d : Nat} {P : (Fin m → F) → F} (hP : LowDegreeOnLines P d)
    {T : Finset F} (hT : T.card = d + 1) (h0 : (0 : F) ∉ T) (g : (Fin m → F) → F)
    (x : Fin m → F) :
    (Finset.univ.filter (fun y => lineCorrect g T x y ≠ P x)).card ≤
      (d + 1) * (Finset.univ.filter (fun u => g u ≠ P u)).card := by
  have hsub : Finset.univ.filter (fun y => lineCorrect g T x y ≠ P x) ⊆
      T.biUnion (fun t => Finset.univ.filter (fun y => g (x + t • y) ≠ P (x + t • y))) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hy ⊢
    by_contra hall
    push Not at hall
    apply hy
    rw [lineCorrect_query_access g P T x y hall, lineCorrect_exact hP (by omega) x y]
  calc (Finset.univ.filter (fun y => lineCorrect g T x y ≠ P x)).card
      ≤ (T.biUnion (fun t => Finset.univ.filter (fun y => g (x + t • y) ≠ P (x + t • y)))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ t ∈ T, (Finset.univ.filter (fun y => g (x + t • y) ≠ P (x + t • y))).card :=
        Finset.card_biUnion_le
    _ = ∑ _t ∈ T, (Finset.univ.filter (fun u => g u ≠ P u)).card := by
        apply Finset.sum_congr rfl
        intro t ht
        exact card_filter_line (fun u => g u ≠ P u) x (fun h => h0 (h ▸ ht))
    _ = (d + 1) * (Finset.univ.filter (fun u => g u ≠ P u)).card := by
        rw [Finset.sum_const, hT, smul_eq_mul]

/-- The multilinear extension of a truth table `f : {0,1}^m → F` to `F^m`. -/
noncomputable def mle {m : Nat} (f : (Fin m → Bool) → F) (z : Fin m → F) : F :=
  ∑ w : Fin m → Bool, f w * ∏ i, (if w i then z i else 1 - z i)

omit [DecidableEq F] in
/-- The multilinear extension agrees with `f` on the Boolean cube. -/
theorem mle_agrees {m : Nat} (f : (Fin m → Bool) → F) (w : Fin m → Bool) :
    mle f (fun i => if w i then 1 else 0) = f w := by
  unfold mle
  rw [Finset.sum_eq_single w]
  · rw [Finset.prod_eq_one (fun i _ => by cases h : w i <;> simp [h]), mul_one]
  · intro w' _ hne
    obtain ⟨i, hi⟩ : ∃ i, w' i ≠ w i := by
      by_contra h; push Not at h; exact hne (funext h)
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hw' : w' i <;> cases hw : w i <;> simp_all
  · intro h; exact absurd (Finset.mem_univ w) h

omit [DecidableEq F] in
/-- The multilinear extension of an `m`-variable table is low-degree along lines, of degree
`≤ m`. -/
theorem mle_lowDegreeOnLines {m : Nat} (f : (Fin m → Bool) → F) : LowDegreeOnLines (mle f) m := by
  intro x y
  let fac : (Fin m → Bool) → Fin m → F[X] := fun w i =>
    if w i then C (y i) * X + C (x i) else C (-(y i)) * X + C (1 - x i)
  refine ⟨∑ w : Fin m → Bool, C (f w) * ∏ i, fac w i, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro w _
    refine le_trans (natDegree_C_mul_le _ _) (le_trans (natDegree_prod_le Finset.univ (fac w)) ?_)
    calc ∑ i, (fac w i).natDegree ≤ ∑ _i : Fin m, 1 := by
          apply Finset.sum_le_sum
          intro i _
          simp only [fac]
          split_ifs
          · exact natDegree_linear_le
          · exact natDegree_linear_le
      _ = m := by simp
  · intro t
    simp only [mle, eval_finsetSum, eval_mul, eval_C, eval_prod]
    apply Finset.sum_congr rfl
    intro w _
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    simp only [fac, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp <;> ring

/-- **Low-degree extension with local self-correction.** Take a truth table `f`, its multilinear
extension `mle f`, `m + 1` nonzero field elements `T`, and any `g` differing from `mle f` on at
most `δ` points. Then for every `x ∈ F^m` the corrector `lineCorrect g T x y` equals `mle f x`
for all but `(m + 1) δ` directions `y`. Because the corrector reads `g` only at `m + 1` points
(`lineCorrect_query_access`), the same holds when `g` is computed by an `A`-oracle circuit, for
any oracle `A`. -/
theorem kvm_relativized_lde_and_local_correction [Fintype F] {m : Nat} (f : (Fin m → Bool) → F)
    {T : Finset F} (hT : T.card = m + 1) (h0 : (0 : F) ∉ T) (g : (Fin m → F) → F) :
    (∀ w : Fin m → Bool, mle f (fun i => if w i then 1 else 0) = f w) ∧
      ∀ x : Fin m → F,
        (Finset.univ.filter (fun y => lineCorrect g T x y ≠ mle f x)).card ≤
          (m + 1) * (Finset.univ.filter (fun u => g u ≠ mle f u)).card :=
  ⟨mle_agrees f, line_self_correction (mle_lowDegreeOnLines f) hT h0 g⟩

end LowDegree

end PNP.KvMNWGeneratorForAMCore
