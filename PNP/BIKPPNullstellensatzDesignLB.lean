/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BIKPPNullstellensatzDesignCore

/-!
# Explicit BGIP (2001) & BIKPP (1996) Linear `Ω(N / q²)` Lower Bounds for `Count_q^N`

This module constructs the explicit Buss–Grigoriev–Impagliazzo–Pitassi (*JCSS* 62(2):267–289,
2001) boundary-expander embedding into the complete `q`-uniform hypergraph `K_N^{(q)}` and proves
linear `Ω(N / q²)` Nullstellensatz (`AlgNS_F`) and Polynomial Calculus (`PC_F`) degree lower bounds
— together with explicit degree-`Ω(N / q²)` `BIKPPDesign F (completeCountSpec q N) d` witnesses —
for EVERY prime `q`, EVERY field `[Field F]` with `(q : F) ≠ 0`, and EVERY `N ≥ 35 * 30804 * q ^ 2`
with `¬ (q ∣ N)`:

- `bgip_bikpp_count_q_linear_lb_all_fields`: combined BIKPP design, `AlgNS_F`, and `PC_F` lower
  bound theorem;
- `bikpp_count_q_design_all_fields`: explicit `BIKPPDesign F (completeCountSpec q N) d` witness;
- `bikpp_count_q_ns_degree_lb`: linear `Ω(N / q²)` Nullstellensatz degree lower bound;
- `bgip_count_q_pc_degree_lb`: linear `Ω(N / q²)` Polynomial Calculus degree lower bound.

## Prior Art & Attribution

- Paul Beame, Russell Impagliazzo, Jan Krajíček, Toniann Pitassi, and Pavel Pudlák (1996),
  *"Lower bounds on Hilbert's Nullstellensatz and propositional proofs"*,
  Proc. London Math. Soc. 73(1):1–26 (*STOC* 1994).
- Sam Buss, Dima Grigoriev, Russell Impagliazzo, and Toniann Pitassi (2001),
  *"Linear gaps between degrees for the polynomial calculus modulo distinct primes"*,
  J. Comput. Syst. Sci. 62(2):267–289.
- Constructively complements `cslib-community/cslib-frontier`
  (`Logics/Propositional/Algebraic/Nullstellensatz/{Proof,Combination,Tseitin}.lean` and
  `Logics/Propositional/Algebraic/PolynomialCalculus/`), `open-goat/pequalnp-proofs`
  (`ProofComplexity/Helpers/*`), and `PNP.BIKPPNullstellensatzDesignCore`.
-/

namespace PNP.BIKPPNullstellensatzDesignLB

open Classical in
attribute [local instance] Classical.propDecidable

open scoped BigOperators
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix)
open PNP.AC02FregeWRPBarrier (rowSupport)
open PNP.ABSRWGenerator
open PNP.BoundaryExpanderKCNFCore
open PNP.AlgebraicProofCore
open PNP.ExpanderCosetROperatorCore
open PNP.AlekhnovichRazborovExpanderPC
open PNP.ModularCountingPrinciplesCore
open PNP.BIKPPNullstellensatzDesignCore

section
variable {K_alg : Type} [Field K_alg] {q n N : Nat} [Fact q.Prime] {r : ZMod q}
 

-- Combinatorial cardinality of `{a : Fin bound | a.val < m}` when `m ≤ bound`.
private theorem card_fin_filter_lt (m bound : Nat) (hm : m ≤ bound) :
    ((Finset.univ : Finset (Fin bound)).filter fun a : Fin bound => a.val < m).card = m := by
  have hbij : ((Finset.univ : Finset (Fin bound)).filter fun a : Fin bound => a.val < m).card =
      (Finset.range m).card :=
    Finset.card_bij (fun a _ => a.val)
      (fun a ha => Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun x hx => ⟨⟨x, lt_of_lt_of_le (Finset.mem_range.mp hx) hm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩)
  rw [hbij, Finset.card_range]

-- Combinatorial cardinality of `{a : Fin bound | m ≤ a.val}`.
private theorem card_fin_filter_ge (m bound : Nat) :
    ((Finset.univ : Finset (Fin bound)).filter fun a : Fin bound => m ≤ a.val).card =
      bound - m := by
  have hbij : ((Finset.univ : Finset (Fin bound)).filter fun a : Fin bound => m ≤ a.val).card =
      (Finset.Ico m bound).card :=
    Finset.card_bij (fun a _ => a.val)
      (fun a ha => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp ha).2, a.isLt⟩)
      (fun _ _ _ _ h => Fin.ext h)
      (fun x hx => ⟨⟨x, (Finset.mem_Ico.mp hx).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hx).1⟩, rfl⟩)
  rw [hbij, Nat.card_Ico]

-- Cast identity `((q - 1 : Nat) : ZMod q) = -1` for prime `q`.
private theorem zmod_pred_cast (q : Nat) [Fact q.Prime] : ((q - 1 : Nat) : ZMod q) = -1 := by
  rw [Nat.cast_sub (Fact.out : q.Prime).pos, ZMod.natCast_self, Nat.cast_one, zero_sub]

-- Linearity of `cosetROp` over finite sums.
private theorem cosetROp_sum {m K : Nat} (M : F2Matrix m n) (b : Fin m → ZMod q)
    (ζPow : ZMod q → K_alg) {ι : Type} (T : Finset ι) (f : ι → ZModGroupAlg K_alg q n) :
    cosetROp M b ζPow K (∑ x ∈ T, f x) = ∑ x ∈ T, cosetROp M b ζPow K (f x) := by
  induction T using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, cosetROp_zero]
  | @insert x T' hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, cosetROp_add, ih]

-- Row-support lookup index, local assignment, and satisfiability predicate.
private abbrev LocalAssign (q n : Nat) (i : Fin (2 * n)) : Type :=
  Fin (rowSupport (explicitExpanderMat n) i).length → ZMod q

private noncomputable def rowIndexOf (i : Fin (2 * n)) (j : Fin n)
    (hM : explicitExpanderMat n i j = true) :
    Fin (rowSupport (explicitExpanderMat n) i).length :=
  have hj : j ∈ rowSupport (explicitExpanderMat n) i := by
    simp only [rowSupport, List.mem_filter, List.mem_finRange, hM, and_self]
  ⟨(rowSupport (explicitExpanderMat n) i).idxOf j, List.idxOf_lt_length_iff.mpr hj⟩

private theorem rowIndexOf_get (i : Fin (2 * n)) (j : Fin n)
    (hM : explicitExpanderMat n i j = true) :
    (rowSupport (explicitExpanderMat n) i).get (rowIndexOf i j hM) = j := by
  dsimp only [rowIndexOf]
  rw [List.get_eq_getElem]
  exact List.getElem_idxOf _

private noncomputable def bgipRHS (q n : Nat) [Fact q.Prime] (r : ZMod q) : Fin (2 * n) → ZMod q :=
  expanderModQRHS q n r

private def localSat (r : ZMod q) (i : Fin (2 * n)) (α : LocalAssign q n i) : Prop :=
  (∑ idx : Fin (rowSupport (explicitExpanderMat n) i).length, α idx) = bgipRHS q n r i

-- Dummy vertices outside `embPt`, and their deterministic `q`-block partition.
private noncomputable def dummyPts (embPt : BGIPPt q n r ↪ Fin N) : Finset (Fin N) :=
  Finset.univ \ Finset.univ.image embPt

private noncomputable def dummyBlocks (embPt : BGIPPt q n r ↪ Fin N) : Finset (Finset (Fin N)) :=
  partitionIntoQBlocks q (dummyPts embPt)

private theorem dummyPts_disj (embPt : BGIPPt q n r ↪ Fin N) {x : Fin N} (hx : x ∈ dummyPts embPt)
    (p : BGIPPt q n r) : embPt p ≠ x := fun hp =>
  (Finset.mem_sdiff.mp hx).2 (hp ▸ Finset.mem_image_of_mem embPt (Finset.mem_univ p))

-- Cross-edge `q`-subset `H(i, j, hM, k, t)` for `t ≠ 0`.
private noncomputable def crossSet (embPt : BGIPPt q n r ↪ Fin N) (i : Fin (2 * n)) (j : Fin n)
    (hM : explicitExpanderMat n i j = true) (k : Fin (expanderModQDual q n i).val)
    (t : ZMod q) : Finset (Fin N) :=
  ((Finset.univ : Finset (Fin (q - 1))).filter (fun a => a.val < t.val)).image
      (fun a => embPt (.rowPort i j hM k a)) ∪
  ((Finset.univ : Finset (Fin (q - 1))).filter (fun b' => b'.val < q - t.val)).image
      (fun b' => embPt (.colPort i j hM k b'))

-- Unmatched points in column cloud `V_j` at value `t : ZMod q`, and their `q`-blocks.
private noncomputable def colUnmatched (embPt : BGIPPt q n r ↪ Fin N) (j : Fin n)
    (t : ZMod q) : Finset (Fin N) :=
  (Finset.univ.filter fun p : BGIPPt q n r =>
    match p with
    | .colPort _ j' _ _ b' => j' = j ∧ (t = 0 ∨ q - t.val ≤ b'.val)
    | _ => False).image embPt

private noncomputable def colBlocks (embPt : BGIPPt q n r ↪ Fin N) (j : Fin n)
    (t : ZMod q) : Finset (Finset (Fin N)) :=
  partitionIntoQBlocks q (colUnmatched embPt j t)

-- Unmatched points in row cloud `R_i` under `α`, and their `q`-blocks.
private def rowUnmatchedPred (i : Fin (2 * n)) (α : LocalAssign q n i) :
    BGIPPt q n r → Prop
  | .rowCharge i' _ => i' = i
  | .rowPort i' j hM _ a => ∃ h : i' = i, (α (rowIndexOf i j (h ▸ hM))).val ≤ a.val
  | .colPort _ _ _ _ _ => False

private noncomputable def rowUnmatched (embPt : BGIPPt q n r ↪ Fin N) (i : Fin (2 * n))
    (α : LocalAssign q n i) : Finset (Fin N) :=
  (Finset.univ.filter (rowUnmatchedPred (r := r) i α)).image embPt

private noncomputable def rowBlocks (embPt : BGIPPt q n r ↪ Fin N) (i : Fin (2 * n))
    (α : LocalAssign q n i) : Finset (Finset (Fin N)) :=
  partitionIntoQBlocks q (rowUnmatched embPt i α)

-- Incident `q`-subsets of `Fin N` containing vertex `v`.
private noncomputable def evSet (q N : Nat) (v : Fin N) : Finset (Finset (Fin N)) :=
  (Finset.powersetCard q (Finset.univ : Finset (Fin N))).filter (fun S => v ∈ S)

private theorem colUnmatched_dvd (hn : 8 ≤ n) (embPt : BGIPPt q n r ↪ Fin N) (j : Fin n)
    (t : ZMod q) : q ∣ (colUnmatched embPt j t).card := by
  dsimp only [colUnmatched]
  rw [Finset.card_image_of_injective _ embPt.injective]
  let M := explicitExpanderMat n
  let u := expanderModQDual q n
  let A := Σ (i : Fin (2 * n)) (_ : PLift (M i j = true)), Fin (u i).val
  let B := { b' : Fin (q - 1) // t = 0 ∨ q - t.val ≤ b'.val }
  have hsub : (Finset.univ.filter fun p : BGIPPt q n r =>
      match p with
      | .colPort _ j' _ _ b' => j' = j ∧ (t = 0 ∨ q - t.val ≤ b'.val)
      | _ => False).card =
      Fintype.card { p : BGIPPt q n r //
        match p with
        | .colPort _ j' _ _ b' => j' = j ∧ (t = 0 ∨ q - t.val ≤ b'.val)
        | _ => False } := by rw [Fintype.card_subtype]
  have hcard_prod : (Finset.univ.filter fun p : BGIPPt q n r =>
      match p with
      | .colPort _ j' _ _ b' => j' = j ∧ (t = 0 ∨ q - t.val ≤ b'.val)
      | _ => False).card = Fintype.card A * Fintype.card B := by
    rw [hsub, ← Fintype.card_prod]
    refine Fintype.card_congr
      { toFun := fun ⟨p, hp⟩ =>
          match p, hp with
          | .colPort i j' hM k b', ⟨hj', hb'⟩ => (⟨i, ⟨hj' ▸ hM⟩, k⟩, ⟨b', hb'⟩)
        invFun := fun (⟨i, ⟨hM⟩, k⟩, ⟨b', hb'⟩) => ⟨.colPort i j hM k b', ⟨rfl, hb'⟩⟩
        left_inv := fun ⟨p, hp⟩ => by
          cases p with
          | rowPort _ _ _ _ _ => cases hp
          | rowCharge _ _ => cases hp
          | colPort _ _ _ _ _ => rcases hp with ⟨rfl, _⟩; rfl
        right_inv := fun (⟨_, ⟨_⟩, _⟩, ⟨_, _⟩) => rfl }
  rw [hcard_prod]
  refine dvd_mul_of_dvd_left ((ZMod.natCast_eq_zero_iff _ q).mp ?_) _
  have hA_card : Fintype.card A = ∑ i : Fin (2 * n), if M i j = true then (u i).val else 0 := by
    dsimp only [A]
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.card_sigma]
    by_cases hM : M i j = true
    · have : Unique (PLift (M i j = true)) := ⟨⟨⟨hM⟩⟩, fun ⟨_⟩ => rfl⟩
      simp only [hM, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_unique,
        one_smul, Fintype.card_fin]
    · have : IsEmpty (PLift (M i j = true)) := ⟨fun ⟨h⟩ => hM h⟩
      simp only [hM, Bool.false_eq_true, ↓reduceIte, Finset.univ_eq_empty, Finset.sum_empty]
  rw [hA_card, Nat.cast_sum]
  have hrew : (∑ i : Fin (2 * n), ((if M i j = true then (u i).val else 0 : Nat) : ZMod q)) =
      zmodMatT M u j := by
    dsimp only [zmodMatT]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases M i j <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero,
      ZMod.natCast_zmod_val]
  rw [hrew]
  exact congrFun (expanderModQDual_spec q n (by omega) r).1 j

private theorem rowSupport_get_mem (i : Fin (2 * n))
    (idx : Fin (rowSupport (explicitExpanderMat n) i).length) :
    explicitExpanderMat n i ((rowSupport (explicitExpanderMat n) i).get idx) = true := by
  have hm := List.get_mem (rowSupport (explicitExpanderMat n) i) idx
  simp only [rowSupport, List.mem_filter, List.mem_finRange, true_and] at hm
  exact hm

private theorem rowIndexOf_get_self (i : Fin (2 * n))
    (idx : Fin (rowSupport (explicitExpanderMat n) i).length) :
    rowIndexOf i ((rowSupport (explicitExpanderMat n) i).get idx) (rowSupport_get_mem i idx) = idx :=
  (List.Nodup.get_inj_iff ((List.nodup_finRange n).filter _)).mp (rowIndexOf_get i _ _)

private theorem rowPort_eq_of_j_eq {i : Fin (2 * n)} {j₁ j₂ : Fin n} (hj : j₁ = j₂)
    {hM₁ : explicitExpanderMat n i j₁ = true} {hM₂ : explicitExpanderMat n i j₂ = true}
    (k : Fin (expanderModQDual q n i).val) (a : Fin (q - 1)) :
    (BGIPPt.rowPort i j₁ hM₁ k a : BGIPPt q n r) = .rowPort i j₂ hM₂ k a := by
  subst hj; rfl

private noncomputable def rowUnmatchedEquiv (r : ZMod q) (i : Fin (2 * n))
    (α : LocalAssign q n i) :
    { p : BGIPPt q n r // rowUnmatchedPred (r := r) i α p } ≃
      ({ p : Fin (rowSupport (explicitExpanderMat n) i).length × Fin (q - 1) //
          (α p.1).val ≤ p.2.val } × Fin (expanderModQDual q n i).val) ⊕
      Fin (bgipRowChargeCount q n r i) :=
  { toFun := fun ⟨p, hp⟩ =>
      match p, hp with
      | .rowCharge _ c, hp => Sum.inr (c.cast (congrArg (bgipRowChargeCount q n r) hp))
      | .rowPort _ j hM k a, hp =>
          let hi' := hp.choose
          Sum.inl (⟨(rowIndexOf i j (hi' ▸ hM), a), hp.choose_spec⟩,
            k.cast (congrArg (fun x => (expanderModQDual q n x).val) hi'))
      | .colPort _ _ _ _ _, hp => False.elim hp
    invFun := fun
      | Sum.inr c => ⟨.rowCharge i c, rfl⟩
      | Sum.inl (⟨⟨idx, a⟩, ha⟩, k) =>
          ⟨.rowPort i ((rowSupport (explicitExpanderMat n) i).get idx)
            (rowSupport_get_mem i idx) k a,
            ⟨rfl, by rw [rowIndexOf_get_self]; exact ha⟩⟩
    left_inv := fun ⟨p, hp⟩ => by
      cases p with
      | rowCharge i' c => have hi' : i' = i := hp; cases hi'; rfl
      | rowPort i' j hM k a =>
          obtain ⟨hi', _⟩ := hp; cases hi'
          exact Subtype.ext (rowPort_eq_of_j_eq (rowIndexOf_get i j hM) k a)
      | colPort _ _ _ _ _ => exact False.elim hp
    right_inv := fun
      | Sum.inr _ => congrArg Sum.inr (Fin.ext rfl)
      | Sum.inl (⟨⟨idx, a⟩, _⟩, _) =>
          congrArg Sum.inl (Prod.ext (Subtype.ext (Prod.ext (rowIndexOf_get_self i idx) rfl))
            (Fin.ext rfl)) }

private theorem rowUnmatched_dvd
    (embPt : BGIPPt q n r ↪ Fin N) (i : Fin (2 * n))
    (α : LocalAssign q n i) (hsat : localSat r i α) :
    q ∣ (rowUnmatched embPt i α).card := by
  dsimp only [rowUnmatched]
  rw [Finset.card_image_of_injective _ embPt.injective, ← Fintype.card_subtype,
    Fintype.card_congr (rowUnmatchedEquiv r i α), Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  have ePair : { p : Fin (rowSupport (explicitExpanderMat n) i).length × Fin (q - 1) //
        (α p.1).val ≤ p.2.val } ≃
      Σ idx : Fin (rowSupport (explicitExpanderMat n) i).length,
        { a : Fin (q - 1) // (α idx).val ≤ a.val } :=
    { toFun := fun ⟨⟨idx, a⟩, ha⟩ => ⟨idx, ⟨a, ha⟩⟩
      invFun := fun ⟨idx, ⟨a, ha⟩⟩ => ⟨⟨idx, a⟩, ha⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hA1 : Fintype.card { p : Fin (rowSupport (explicitExpanderMat n) i).length × Fin (q - 1) //
        (α p.1).val ≤ p.2.val } =
      ∑ idx : Fin (rowSupport (explicitExpanderMat n) i).length, (q - 1 - (α idx).val) := by
    rw [Fintype.card_congr ePair, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Fintype.card_subtype]
    exact card_fin_filter_ge (α idx).val (q - 1)
  rw [hA1, Finset.sum_mul]
  refine (ZMod.natCast_eq_zero_iff _ q).mp ?_
  have hterm_mod : ∀ idx,
      (((q - 1 - (α idx).val) * (expanderModQDual q n i).val : Nat) : ZMod q) =
        expanderModQDual q n i * (-1 - α idx) := fun idx => by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm,
      Nat.cast_sub (Nat.le_sub_one_of_lt (ZMod.val_lt (α idx))),
      ZMod.natCast_zmod_val, zmod_pred_cast q]
  rw [Nat.cast_add, Nat.cast_sum]
  simp_rw [hterm_mod, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg_one]
  dsimp only [bgipRowChargeCount]
  rw [ZMod.natCast_zmod_val]
  have hsat' : (∑ idx, α idx) = bgipRHS q n r i := hsat
  dsimp only [bgipRHS] at hsat'
  rw [hsat']; ring

private theorem crossSet_pts (embPt : BGIPPt q n r ↪ Fin N) (i : Fin (2 * n)) (j : Fin n)
    (hM : explicitExpanderMat n i j = true) (k : Fin (expanderModQDual q n i).val)
    {t : ZMod q} (ht : t ≠ 0) :
    (∃ a, embPt (.rowPort i j hM k a) ∈ crossSet embPt i j hM k t) ∧
    (∃ b', embPt (.colPort i j hM k b') ∈ crossSet embPt i j hM k t) := by
  have ht_pos : 0 < t.val := Nat.pos_of_ne_zero (fun h0 => ht ((ZMod.val_eq_zero t).mp h0))
  have ht_lt : t.val < q := ZMod.val_lt t
  have hq_sub_pos : 0 < q - t.val := by omega
  refine ⟨⟨⟨0, by omega⟩, Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_pos⟩, rfl⟩)⟩,
    ⟨⟨0, by omega⟩, Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_sub_pos⟩, rfl⟩)⟩⟩

private theorem crossSet_card (embPt : BGIPPt q n r ↪ Fin N) (i : Fin (2 * n)) (j : Fin n)
    (hM : explicitExpanderMat n i j = true) (k : Fin (expanderModQDual q n i).val)
    {t : ZMod q} (ht : t ≠ 0) :
    (crossSet embPt i j hM k t).card = q := by
  dsimp only [crossSet]
  have hdisj : Disjoint
      (((Finset.univ : Finset (Fin (q - 1))).filter (fun a => a.val < t.val)).image
        (fun a => embPt (.rowPort i j hM k a)))
      (((Finset.univ : Finset (Fin (q - 1))).filter (fun b' => b'.val < q - t.val)).image
        (fun b' => embPt (.colPort i j hM k b'))) := by
    rw [Finset.disjoint_left]
    intro _ hx1 hx2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hx2
    cases embPt.injective h2
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => by cases embPt.injective h; rfl),
    Finset.card_image_of_injective _ (fun _ _ h => by cases embPt.injective h; rfl)]
  have ht_lt : t.val < q := ZMod.val_lt t
  have ht_pos : 0 < t.val := Nat.pos_of_ne_zero (fun h0 => ht ((ZMod.val_eq_zero t).mp h0))
  rw [card_fin_filter_lt t.val (q - 1) (by omega),
    card_fin_filter_lt (q - t.val) (q - 1) (by omega)]
  omega

private theorem crossSet_unique (embPt : BGIPPt q n r ↪ Fin N) {i₁ i₂ j₁ j₂ hM₁ hM₂ k₁ k₂ t₁ t₂}
    (ht₁ : t₁ ≠ 0)
    (heq : crossSet embPt i₁ j₁ hM₁ k₁ t₁ = crossSet embPt i₂ j₂ hM₂ k₂ t₂) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ k₁.val = k₂.val ∧ t₁ = t₂ := by
  obtain ⟨⟨_, hx⟩, _⟩ := crossSet_pts embPt i₁ j₁ hM₁ k₁ ht₁
  rw [heq] at hx
  have hijk : i₁ = i₂ ∧ j₁ = j₂ ∧ k₁.val = k₂.val := by
    rcases Finset.mem_union.mp hx with h1 | h2
    · obtain ⟨_, _, ha'⟩ := Finset.mem_image.mp h1
      injection embPt.injective ha' with hi hj hk _
      subst hi; subst hj; exact ⟨rfl, rfl, by cases hk; rfl⟩
    · obtain ⟨_, _, hb'⟩ := Finset.mem_image.mp h2
      cases embPt.injective hb'
  rcases hijk with ⟨rfl, rfl, hk_val⟩
  have hk_eq : k₁ = k₂ := Fin.ext hk_val
  subst hk_eq
  refine ⟨rfl, rfl, rfl, ?_⟩
  have hcnt : ∀ t : ZMod q,
      ((crossSet embPt i₁ j₁ hM₁ k₁ t).filter
        fun x => ∃ a, x = embPt (.rowPort i₁ j₁ hM₁ k₁ a)).card = t.val := by
    intro t
    have hfilt : (crossSet embPt i₁ j₁ hM₁ k₁ t).filter
          (fun x => ∃ a, x = embPt (.rowPort i₁ j₁ hM₁ k₁ a)) =
        ((Finset.univ : Finset (Fin (q - 1))).filter (fun a => a.val < t.val)).image
          (fun a => embPt (.rowPort i₁ j₁ hM₁ k₁ a)) := by
      ext x
      simp only [Finset.mem_filter, crossSet, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩ | ⟨b', _, rfl⟩, ⟨a', ha'⟩⟩
        · exact ⟨a, ha, rfl⟩
        · cases embPt.injective ha'
      · rintro ⟨a, ha, rfl⟩
        exact ⟨Or.inl ⟨a, ha, rfl⟩, ⟨a, rfl⟩⟩
    rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => by cases embPt.injective h; rfl)]
    exact card_fin_filter_lt t.val (q - 1) (Nat.le_sub_one_of_lt (ZMod.val_lt t))
  exact ZMod.val_injective q (by rw [← hcnt t₁, ← hcnt t₂, heq])

private theorem colBlocks_sub (hn : 8 ≤ n) (embPt : BGIPPt q n r ↪ Fin N) (j : Fin n) (t : ZMod q)
    (S : Finset (Fin N)) (hS : S ∈ colBlocks embPt j t) {x : Fin N} (hx : x ∈ S) :
    ∃ i hM k b', x = embPt (.colPort i j hM k b') ∧ (t = 0 ∨ q - t.val ≤ b'.val) := by
  have hq0 : 0 < q := (Fact.out : q.Prime).pos
  have hxm := (partitionIntoQBlocks_spec hq0 _ (colUnmatched_dvd hn embPt j t)).2.1 S hS hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxm
  have hpf := (Finset.mem_filter.mp hp).2
  cases p with
  | rowPort _ _ _ _ _ => cases hpf
  | rowCharge _ _ => cases hpf
  | colPort i j' hM k b' => rcases hpf with ⟨rfl, hb'⟩; exact ⟨i, hM, k, b', rfl, hb'⟩

private theorem rowBlocks_sub
    (embPt : BGIPPt q n r ↪ Fin N) (i : Fin (2 * n))
    (α : LocalAssign q n i) (hsat : localSat r i α) (S : Finset (Fin N))
    (hS : S ∈ rowBlocks embPt i α) {x : Fin N} (hx : x ∈ S) :
    (∃ c, x = embPt (.rowCharge i c)) ∨
    (∃ j hM k a, x = embPt (.rowPort i j hM k a) ∧ (α (rowIndexOf i j hM)).val ≤ a.val) := by
  have hq0 : 0 < q := (Fact.out : q.Prime).pos
  have hxm := (partitionIntoQBlocks_spec hq0 _ (rowUnmatched_dvd embPt i α hsat)).2.1 S hS hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxm
  have hpf := (Finset.mem_filter.mp hp).2
  cases p with
  | rowCharge i' c => dsimp only [rowUnmatchedPred] at hpf; subst hpf; exact Or.inl ⟨c, rfl⟩
  | rowPort i' j hM k a => rcases hpf with ⟨rfl, ha⟩; exact Or.inr ⟨j, hM, k, a, rfl, ha⟩
  | colPort _ _ _ _ _ => cases hpf

-- Local row indicator `Ind_i(α)` in `ZModGroupAlg K_alg q n`.
private noncomputable def rowInd (K_alg : Type) [Field K_alg] (q n : Nat) [Fact q.Prime]
    (ω : K_alg) (i : Fin (2 * n)) (α : LocalAssign q n i) : ZModGroupAlg K_alg q n :=
  ∏ idx : Fin (rowSupport (explicitExpanderMat n) i).length,
    modQIdemp ω ((rowSupport (explicitExpanderMat n) i).get idx) (α idx)

private theorem rowInd_wt (hn : 8 ≤ n) (ω : K_alg) (i : Fin (2 * n)) (α : LocalAssign q n i) :
    ZModGroupAlg.algSupportWtLe 8 (rowInd K_alg q n ω i α) := by
  have hprod : ∀ S : Finset (Fin (rowSupport (explicitExpanderMat n) i).length),
      ZModGroupAlg.algSupportWtLe S.card
        (∏ idx ∈ S, modQIdemp ω ((rowSupport (explicitExpanderMat n) i).get idx) (α idx)) := by
    intro S
    induction S using Finset.induction with
    | empty => rw [Finset.card_empty, Finset.prod_empty]; exact ZModGroupAlg.algSupportWtLe_one 0
    | @insert x T hx ih =>
        rw [Finset.card_insert_of_notMem hx, Finset.prod_insert hx, Nat.add_comm]
        exact ZModGroupAlg.algSupportWtLe_mul (modQIdemp_wt_le_one ω _ _) ih
  have hle8 : (Finset.univ : Finset (Fin (rowSupport (explicitExpanderMat n) i).length)).card ≤ 8 := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact explicitExpanderMat_rowWeight_le_8 n hn i
  exact ZModGroupAlg.algSupportWtLe_mono hle8 (hprod Finset.univ)

private theorem rowInd_mul {ω : K_alg} (hω : ω ^ q = 1) (hω1 : ω ≠ 1) (hqK : (q : K_alg) ≠ 0)
    (i : Fin (2 * n)) (α β : LocalAssign q n i) :
    rowInd K_alg q n ω i α * rowInd K_alg q n ω i β =
      if α = β then rowInd K_alg q n ω i α else 0 := by
  dsimp only [rowInd]
  rw [← Finset.prod_mul_distrib]
  have hterm : ∀ idx : Fin (rowSupport (explicitExpanderMat n) i).length,
      modQIdemp ω ((rowSupport (explicitExpanderMat n) i).get idx) (α idx) *
        modQIdemp ω ((rowSupport (explicitExpanderMat n) i).get idx) (β idx) =
      if α idx = β idx then
        modQIdemp ω ((rowSupport (explicitExpanderMat n) i).get idx) (α idx)
      else 0 :=
    fun idx => modQIdemp_mul hω hω1 hqK _ _ _
  simp_rw [hterm]
  by_cases heq : α = β
  · subst heq; simp only [↓reduceIte]
  · simp only [heq, ↓reduceIte]
    have hex : ∃ idx, α idx ≠ β idx := by
      by_contra hall; push Not at hall; exact heq (funext hall)
    obtain ⟨idx₀, hne₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ idx₀) (by simp only [hne₀, ↓reduceIte])

private theorem rowInd_sum {ω : K_alg} (hω : ω ^ q = 1) (hω1 : ω ≠ 1) (hqK : (q : K_alg) ≠ 0)
    (i : Fin (2 * n)) : (∑ α : LocalAssign q n i, rowInd K_alg q n ω i α) = 1 := by
  dsimp only [rowInd]
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun idx _ => modQIdemp_sum_eq_one hω hω1 hqK _

private theorem rowInd_proj {ω : K_alg} (hω : ω ^ q = 1) (hω1 : ω ≠ 1) (hqK : (q : K_alg) ≠ 0)
    (i : Fin (2 * n)) (j : Fin n) (hM : explicitExpanderMat n i j = true) (t : ZMod q) :
    modQIdemp ω j t =
      ∑ α : LocalAssign q n i, if α (rowIndexOf i j hM) = t then rowInd K_alg q n ω i α else 0 := by
  let idx₀ := rowIndexOf i j hM
  have hget₀ : (rowSupport (explicitExpanderMat n) i).get idx₀ = j := rowIndexOf_get i j hM
  have h1 : modQIdemp ω j t =
      modQIdemp ω j t * (∑ α : LocalAssign q n i, rowInd K_alg q n ω i α) := by
    rw [rowInd_sum hω hω1 hqK i, mul_one]
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only [rowInd]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx₀), ← mul_assoc, hget₀,
    modQIdemp_mul hω hω1 hqK j t (α idx₀)]
  by_cases ht : α idx₀ = t
  · have ht' : t = α idx₀ := ht.symm
    rw [ht']
    simp only [idx₀] at ht ⊢
    simp only [ht, ↓reduceIte]
  · have hne : t ≠ α idx₀ := Ne.symm ht
    simp only [hne, ↓reduceIte, zero_mul]
    simp only [idx₀] at ht ⊢
    simp only [ht, ↓reduceIte]

private theorem rowInd_unsat_R0 (hn : 8 ≤ n) (r : ZMod q) {ω : K_alg}
    (hω : ω ^ q = 1) (hω1 : ω ≠ 1) {K_par : Nat} (hK1 : 1 ≤ K_par) (h3K : 3 * K_par ≤ n / 604)
    (hK17 : 17 ≤ K_par) (i : Fin (2 * n)) (α : LocalAssign q n i) (hnsat : ¬ localSat r i α) :
    cosetROp (explicitExpanderMat n) (bgipRHS q n r) (rootPow ω) K_par (rowInd K_alg q n ω i α) = 0 := by
  let M := explicitExpanderMat n
  let b := bgipRHS q n r
  have hexp : IsBoundaryExpander M (n / 604) 2 := explicitExpanderMat_boundary_expander n hn
  have hwt8 : HasBoundedRowWeight M 8 := explicitExpanderMat_rowWeight_le_8 n hn
  have heig : ZModGroupAlg.basis (rowZModVec M i (1 : ZMod q)) * rowInd K_alg q n ω i α =
      rootPow ω (∑ idx : Fin (rowSupport M i).length, α idx) • rowInd K_alg q n ω i α := by
    have hnd := (List.nodup_finRange n).filter (fun j => M i j)
    have hvec_eq : rowZModVec M i (1 : ZMod q) =
        ∑ idx : Fin (rowSupport M i).length, zmodUnitVec ((rowSupport M i).get idx) (1 : ZMod q) := by
      funext j
      dsimp only [rowZModVec, zmodUnitVec]
      rw [Finset.sum_apply]
      by_cases hM : M i j = true
      · simp only [hM, ↓reduceIte]
        let idx₀ := rowIndexOf i j hM
        rw [eq_comm, Finset.sum_eq_single idx₀]
        · dsimp only [zmodUnitVec]
          split_ifs with h
          · rfl
          · exact absurd (rowIndexOf_get i j hM).symm h
        · intro idx _ hne
          have hj_ne : j ≠ (rowSupport M i).get idx := fun heq =>
            hne ((List.Nodup.get_inj_iff hnd).mp (heq.symm.trans (rowIndexOf_get i j hM).symm))
          dsimp only [zmodUnitVec]
          split_ifs with h
          · exact absurd h hj_ne
          · rfl
        · intro hnot; exact absurd (Finset.mem_univ idx₀) hnot
      · simp only [hM, Bool.false_eq_true, ↓reduceIte]
        refine (Finset.sum_eq_zero fun idx _ => ?_).symm
        have hj_ne : j ≠ (rowSupport M i).get idx := fun heq => by
          have hm : (rowSupport M i).get idx ∈ rowSupport M i := List.get_mem _ idx
          rw [← heq] at hm
          exact hM (by simpa only [rowSupport, List.mem_filter, List.mem_finRange, true_and] using hm)
        dsimp only [zmodUnitVec]
        split_ifs with h
        · exact absurd h hj_ne
        · rfl
    rw [hvec_eq]
    have hprod_basis : ∀ S : Finset (Fin (rowSupport M i).length),
        (ZModGroupAlg.basis (∑ idx ∈ S, zmodUnitVec ((rowSupport M i).get idx) 1) :
          ZModGroupAlg K_alg q n) *
          (∏ idx ∈ S, modQIdemp ω ((rowSupport M i).get idx) (α idx)) =
        rootPow ω (∑ idx ∈ S, α idx) •
          (∏ idx ∈ S, modQIdemp ω ((rowSupport M i).get idx) (α idx)) := by
      intro S
      induction S using Finset.induction with
      | empty => simp only [Finset.sum_empty, ZModGroupAlg.basis_zero, Finset.prod_empty,
          mul_one, rootPow_zero, one_smul]
      | @insert x T hx ih =>
          rw [Finset.sum_insert hx, ← ZModGroupAlg.basis_mul_basis, Finset.prod_insert hx,
            Finset.sum_insert hx, rootPow_add hω, mul_mul_mul_comm, basis_unitVec_mul_modQIdemp hω,
            ih, one_mul, ZModGroupAlg.smul_mul_assoc_alg, ZModGroupAlg.mul_smul_comm_alg, smul_smul]
    exact hprod_basis Finset.univ
  have hshift := cosetROp_row_shift M hexp hwt8 b (rootPow_add hω) hK1 h3K
    (by omega : 8 + 8 < K_par) i 1 (rowInd_wt hn ω i α)
  rw [heig, cosetROp_smul, one_mul] at hshift
  have hdiff : (rootPow ω (∑ idx : Fin (rowSupport M i).length, α idx) - rootPow ω (b i)) •
      cosetROp M (bgipRHS q n r) (rootPow ω) K_par (rowInd K_alg q n ω i α) = 0 := by
    rw [sub_smul, hshift, sub_self]
  have hne_c : rootPow ω (∑ idx : Fin (rowSupport M i).length, α idx) - rootPow ω (b i) ≠ 0 :=
    sub_ne_zero.mpr (rootPow_ne_of_ne hω hω1 hnsat)
  exact (smul_eq_zero.mp hdiff).resolve_left hne_c

-- Four pairwise-disjoint generator terms for a `q`-subset `S : Finset (Fin N)`.
private noncomputable def dummyGen (K_alg : Type) [Field K_alg] (embPt : BGIPPt q n r ↪ Fin N)
    (S : Finset (Fin N)) : ZModGroupAlg K_alg q n :=
  if S ∈ dummyBlocks embPt then 1 else 0

private noncomputable def crossGen (embPt : BGIPPt q n r ↪ Fin N) (ω : K_alg)
    (S : Finset (Fin N)) : ZModGroupAlg K_alg q n :=
  ∑ i : Fin (2 * n), ∑ j : Fin n,
    if hM : explicitExpanderMat n i j = true then
      ∑ k : Fin (expanderModQDual q n i).val, ∑ t : ZMod q,
        if t ≠ 0 ∧ crossSet embPt i j hM k t = S then modQIdemp ω j t else 0
    else 0

private noncomputable def colGen (embPt : BGIPPt q n r ↪ Fin N) (ω : K_alg)
    (S : Finset (Fin N)) : ZModGroupAlg K_alg q n :=
  ∑ j : Fin n, ∑ t : ZMod q, if S ∈ colBlocks embPt j t then modQIdemp ω j t else 0

private noncomputable def rowGen (embPt : BGIPPt q n r ↪ Fin N)
    (ω : K_alg) (S : Finset (Fin N)) : ZModGroupAlg K_alg q n :=
  ∑ i : Fin (2 * n), ∑ α : LocalAssign q n i,
    if localSat r i α ∧ S ∈ rowBlocks embPt i α then rowInd K_alg q n ω i α else 0

private noncomputable def genSet (embPt : BGIPPt q n r ↪ Fin N)
    (ω : K_alg) (S : Finset (Fin N)) : ZModGroupAlg K_alg q n :=
  dummyGen K_alg embPt S + crossGen embPt ω S + colGen embPt ω S + rowGen embPt ω S

-- Disjoint-family classification of `genSet` on any `q`-subset `S`.
private theorem genSet_cases (hn : 8 ≤ n)
    (embPt : BGIPPt q n r ↪ Fin N)
    (hdummy_dvd : q ∣ (dummyPts embPt).card) (ω : K_alg) (S : Finset (Fin N)) (hSq : S.card = q) :
    let gen := genSet embPt ω S
    (S ∈ dummyBlocks embPt ∧ gen = 1) ∨
    (∃ i j hM k t, t ≠ 0 ∧ crossSet embPt i j hM k t = S ∧ gen = modQIdemp ω j t) ∨
    (∃ j, (∃ t, S ∈ colBlocks embPt j t) ∧
      gen = ∑ t : ZMod q, if S ∈ colBlocks embPt j t then modQIdemp ω j t else 0) ∨
    (∃ i, (∃ α, localSat r i α ∧ S ∈ rowBlocks embPt i α) ∧
      gen = ∑ α, if localSat r i α ∧ S ∈ rowBlocks embPt i α then
        rowInd K_alg q n ω i α else 0) ∨
    gen = 0 := by
  intro gen
  have hq0 : 0 < q := (Fact.out : q.Prime).pos
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hdummy_sub : ∀ T ∈ dummyBlocks embPt, ∀ x ∈ T, x ∈ dummyPts embPt :=
    fun T hT _ hx => (partitionIntoQBlocks_spec hq0 _ hdummy_dvd).2.1 T hT hx
  by_cases hdum : S ∈ dummyBlocks embPt
  · left; refine ⟨hdum, ?_⟩
    obtain ⟨x₀, hx₀⟩ := hSne
    have hnot_img : ∀ p, embPt p ≠ x₀ := dummyPts_disj embPt (hdummy_sub S hdum x₀ hx₀)
    have hcr0 : crossGen embPt ω S = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hM
      · refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun t _ => ?_
        split_ifs with h
        · exfalso; obtain ⟨⟨_, hy⟩, _⟩ := crossSet_pts embPt i j hM k h.1
          rw [h.2] at hy
          exact dummyPts_disj embPt (hdummy_sub S hdum _ hy) _ rfl
        · rfl
      · rfl
    have hco0 : colGen embPt ω S = 0 := by
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun t _ => ?_
      split_ifs with h
      · exfalso; obtain ⟨_, _, _, _, heq, _⟩ := colBlocks_sub hn embPt j t S h hx₀
        exact hnot_img _ heq.symm
      · rfl
    have hro0 : rowGen embPt ω S = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun α _ => ?_
      split_ifs with h
      · exfalso
        rcases rowBlocks_sub embPt i α h.1 S h.2 hx₀ with ⟨_, heq⟩ | ⟨_, _, _, _, heq, _⟩
        · exact hnot_img _ heq.symm
        · exact hnot_img _ heq.symm
      · rfl
    dsimp only [gen, genSet, dummyGen]
    rw [hcr0, hco0, hro0, add_zero, add_zero, add_zero]
    split_ifs; rfl
  · have hd0 : dummyGen K_alg embPt S = 0 := by dsimp only [dummyGen]; split_ifs; rfl
    by_cases hcr : ∃ i j hM k t, t ≠ 0 ∧ crossSet embPt i j hM k t = S
    · right; left
      obtain ⟨i₀, j₀, hM₀, k₀, t₀, ht₀, hS₀⟩ := hcr
      refine ⟨i₀, j₀, hM₀, k₀, t₀, ht₀, hS₀, ?_⟩
      obtain ⟨⟨_, hxr⟩, ⟨_, hxc⟩⟩ := crossSet_pts embPt i₀ j₀ hM₀ k₀ ht₀
      rw [hS₀] at hxr hxc
      have hco0 : colGen embPt ω S = 0 := by
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun t _ => ?_
        split_ifs with h
        · exfalso; obtain ⟨_, _, _, _, hcol_eq, _⟩ := colBlocks_sub hn embPt j t S h hxr
          cases embPt.injective hcol_eq
        · rfl
      have hro0 : rowGen embPt ω S = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun α _ => ?_
        split_ifs with h
        · exfalso
          rcases rowBlocks_sub embPt i α h.1 S h.2 hxc with
            ⟨_, hr_eq⟩ | ⟨_, _, _, _, hr_eq, _⟩ <;> cases embPt.injective hr_eq
        · rfl
      have hcr_val : crossGen embPt ω S = modQIdemp ω j₀ t₀ := by
        dsimp only [crossGen]
        rw [Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single j₀]
          · simp only [hM₀, ↓reduceDIte]
            rw [Finset.sum_eq_single k₀]
            · rw [Finset.sum_eq_single t₀]
              · split_ifs with h; rfl; exact absurd ⟨ht₀, hS₀⟩ h
              · intro t _ hne
                split_ifs with h
                · exact False.elim (hne (crossSet_unique embPt h.1 (h.2.trans hS₀.symm)).2.2.2)
                · rfl
              · exact fun h => absurd (Finset.mem_univ _) h
            · intro k _ hne
              refine Finset.sum_eq_zero fun t _ => ?_
              split_ifs with h
              · exact False.elim (hne (Fin.ext (crossSet_unique embPt h.1
                  (h.2.trans hS₀.symm)).2.2.1))
              · rfl
            · exact fun h => absurd (Finset.mem_univ _) h
          · intro j _ hne
            split_ifs with hM
            · refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun t _ => ?_
              split_ifs with h
              · exact False.elim (hne (crossSet_unique embPt h.1 (h.2.trans hS₀.symm)).2.1)
              · rfl
            · rfl
          · exact fun h => absurd (Finset.mem_univ _) h
        · intro i _ hne
          refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs with hM
          · refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun t _ => ?_
            split_ifs with h
            · exact False.elim (hne (crossSet_unique embPt h.1 (h.2.trans hS₀.symm)).1)
            · rfl
          · rfl
        · exact fun h => absurd (Finset.mem_univ _) h
      simp only [gen, genSet, hd0, zero_add, hcr_val, hco0, add_zero, hro0]
    · have hcr0 : crossGen embPt ω S = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hM
        · refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun t _ => ?_
          split_ifs with h
          · exact False.elim (hcr ⟨i, j, hM, k, t, h.1, h.2⟩)
          · rfl
        · rfl
      by_cases hco : ∃ j t, S ∈ colBlocks embPt j t
      · right; right; left
        obtain ⟨j₀, t₀, hS₀⟩ := hco
        obtain ⟨x₀, hx₀⟩ := hSne
        obtain ⟨_, _, _, _, hx₀_eq, _⟩ := colBlocks_sub hn embPt j₀ t₀ S hS₀ hx₀
        have hro0 : rowGen embPt ω S = 0 := by
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun α _ => ?_
          split_ifs with h
          · exfalso
            rcases rowBlocks_sub embPt i α h.1 S h.2 hx₀ with
              ⟨_, hr_eq⟩ | ⟨_, _, _, _, hr_eq, _⟩ <;>
              cases embPt.injective (hx₀_eq.symm.trans hr_eq)
          · rfl
        have hco_val : colGen embPt ω S =
            ∑ t : ZMod q, if S ∈ colBlocks embPt j₀ t then modQIdemp ω j₀ t else 0 := by
          dsimp only [colGen]
          rw [Finset.sum_eq_single j₀]
          · intro j _ hne
            refine Finset.sum_eq_zero fun t _ => ?_
            split_ifs with h
            · exfalso
              obtain ⟨_, _, _, _, hx_eq, _⟩ := colBlocks_sub hn embPt j t S h hx₀
              injection embPt.injective (hx_eq.symm.trans hx₀_eq) with _ hj_eq
              exact hne hj_eq
            · rfl
          · exact fun h => absurd (Finset.mem_univ _) h
        refine ⟨j₀, ⟨t₀, hS₀⟩, ?_⟩
        simp only [gen, genSet, hd0, zero_add, hcr0, hco_val, hro0, add_zero]
      · have hco0 : colGen embPt ω S = 0 := by
          refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun t _ => ?_
          split_ifs with h
          · exact False.elim (hco ⟨j, t, h⟩)
          · rfl
        by_cases hro : ∃ i α, localSat r i α ∧ S ∈ rowBlocks embPt i α
        · right; right; right; left
          obtain ⟨i₀, α₀, hsat₀, hS₀⟩ := hro
          obtain ⟨x₀, hx₀⟩ := hSne
          have hi₀_of : ∀ i α, localSat r i α → S ∈ rowBlocks embPt i α → i = i₀ := by
            intro i α hsat hS
            rcases rowBlocks_sub embPt i α hsat S hS hx₀ with
              ⟨_, hx_eq⟩ | ⟨_, _, _, _, hx_eq, _⟩ <;>
            rcases rowBlocks_sub embPt i₀ α₀ hsat₀ S hS₀ hx₀ with
              ⟨_, hx0_eq⟩ | ⟨_, _, _, _, hx0_eq, _⟩
            · injection embPt.injective (hx_eq.symm.trans hx0_eq)
            · cases embPt.injective (hx_eq.symm.trans hx0_eq)
            · cases embPt.injective (hx_eq.symm.trans hx0_eq)
            · injection embPt.injective (hx_eq.symm.trans hx0_eq)
          have hro_val : rowGen embPt ω S = ∑ α,
              if localSat r i₀ α ∧ S ∈ rowBlocks embPt i₀ α then
                rowInd K_alg q n ω i₀ α
              else 0 := by
            dsimp only [rowGen]
            rw [Finset.sum_eq_single i₀]
            · intro i _ hne
              refine Finset.sum_eq_zero fun α _ => ?_
              split_ifs with h
              · exact False.elim (hne (hi₀_of i α h.1 h.2))
              · rfl
            · exact fun h => absurd (Finset.mem_univ _) h
          refine ⟨i₀, ⟨α₀, hsat₀, hS₀⟩, ?_⟩
          simp only [gen, genSet, hd0, zero_add, hcr0, hco0, hro_val]
        · right; right; right; right
          have hro0 : rowGen embPt ω S = 0 := by
            refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun α _ => ?_
            split_ifs with h
            · exact False.elim (hro ⟨i, α, h.1, h.2⟩)
            · rfl
          simp only [gen, genSet, hd0, zero_add, hcr0, hco0, hro0]

private theorem genSet_wt (hn : 8 ≤ n)
    (embPt : BGIPPt q n r ↪ Fin N)
    (hdummy_dvd : q ∣ (dummyPts embPt).card) (ω : K_alg) (S : Finset (Fin N)) (hSq : S.card = q) :
    ZModGroupAlg.algSupportWtLe 8 (genSet embPt ω S) := by
  rcases genSet_cases hn embPt hdummy_dvd ω S hSq with
    ⟨_, heq⟩ | ⟨_, j, _, _, t, _, _, heq⟩ | ⟨j, _, heq⟩ | ⟨i, _, heq⟩ | heq
  · rw [heq]; exact ZModGroupAlg.algSupportWtLe_one 8
  · rw [heq]; exact ZModGroupAlg.algSupportWtLe_mono (by omega) (modQIdemp_wt_le_one ω j t)
  · rw [heq]
    have hsum : ∀ T : Finset (ZMod q), ZModGroupAlg.algSupportWtLe 8
        (∑ t ∈ T, if S ∈ colBlocks embPt j t then modQIdemp ω j t else 0) := by
      intro T; induction T using Finset.induction with
      | empty => rw [Finset.sum_empty]; exact ZModGroupAlg.algSupportWtLe_zero 8
      | @insert t T' ht ih =>
          rw [Finset.sum_insert ht]
          refine ZModGroupAlg.algSupportWtLe_add ?_ ih
          split_ifs
          · exact ZModGroupAlg.algSupportWtLe_mono (by omega) (modQIdemp_wt_le_one ω j t)
          · exact ZModGroupAlg.algSupportWtLe_zero 8
    exact hsum Finset.univ
  · rw [heq]
    have hsum : ∀ T : Finset (LocalAssign q n i),
        ZModGroupAlg.algSupportWtLe 8
          (∑ α ∈ T, if localSat r i α ∧ S ∈ rowBlocks embPt i α then
            rowInd K_alg q n ω i α else 0) := by
      intro T; induction T using Finset.induction with
      | empty => rw [Finset.sum_empty]; exact ZModGroupAlg.algSupportWtLe_zero 8
      | @insert α T' hα ih =>
          rw [Finset.sum_insert hα]
          refine ZModGroupAlg.algSupportWtLe_add ?_ ih
          split_ifs
          · exact rowInd_wt hn ω i α
          · exact ZModGroupAlg.algSupportWtLe_zero 8
    exact hsum Finset.univ
  · rw [heq]; exact ZModGroupAlg.algSupportWtLe_zero 8

private theorem genSet_idemp (hn : 8 ≤ n)
    (embPt : BGIPPt q n r ↪ Fin N)
    (hdummy_dvd : q ∣ (dummyPts embPt).card) {ω : K_alg} (hω : ω ^ q = 1) (hω1 : ω ≠ 1)
    (hqK : (q : K_alg) ≠ 0) (S : Finset (Fin N)) (hSq : S.card = q) :
    genSet embPt ω S ^ 2 = genSet embPt ω S := by
  rcases genSet_cases hn embPt hdummy_dvd ω S hSq with
    ⟨_, heq⟩ | ⟨_, j, _, _, t, _, _, heq⟩ | ⟨j, _, heq⟩ | ⟨i, _, heq⟩ | heq
  · rw [heq, one_pow]
  · rw [heq, sq, modQIdemp_mul hω hω1 hqK]; simp only [↓reduceIte]
  · rw [heq, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single t₁]
    · split_ifs
      · rw [modQIdemp_mul hω hω1 hqK]; simp only [↓reduceIte]
      · rw [mul_zero]
    · intro t₂ _ hne
      split_ifs
      · rw [modQIdemp_mul hω hω1 hqK]; simp only [Ne.symm hne, ↓reduceIte]
      · rw [mul_zero]
      · rw [zero_mul]
      · rw [zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [heq, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single α₁]
    · split_ifs
      · rw [rowInd_mul hω hω1 hqK i α₁ α₁]; simp only [↓reduceIte]
      · rw [mul_zero]
    · intro α₂ _ hne
      split_ifs
      · rw [rowInd_mul hω hω1 hqK i α₁ α₂]; simp only [Ne.symm hne, ↓reduceIte]
      · rw [mul_zero]
      · rw [zero_mul]
      · rw [zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [heq, zero_pow (by omega)]

-- Cross-set vs column-block orthogonality when sharing a vertex `v`.
private theorem cross_mul_col_zero (hn : 8 ≤ n) (embPt : BGIPPt q n r ↪ Fin N)
    {ω : K_alg} (hω : ω ^ q = 1) (hω1 : ω ≠ 1) (hqK : (q : K_alg) ≠ 0)
    {v : Fin N} {S₁ S₂ : Finset (Fin N)}
    {i₁ j₁ hM₁ k₁ t₁} (ht₁ : t₁ ≠ 0) (hcr1 : crossSet embPt i₁ j₁ hM₁ k₁ t₁ = S₁)
    (hv1 : v ∈ S₁) (hv2 : v ∈ S₂) (j₂ : Fin n) :
    modQIdemp ω j₁ t₁ *
      (∑ t₂ : ZMod q, if S₂ ∈ colBlocks embPt j₂ t₂ then modQIdemp ω j₂ t₂ else 0) = 0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun t₂ _ => ?_
  split_ifs with hS2t
  · obtain ⟨_, _, _, b', hv_eq, hb'⟩ := colBlocks_sub hn embPt j₂ t₂ S₂ hS2t hv2
    rw [← hcr1] at hv1
    rcases Finset.mem_union.mp hv1 with h1' | h1'
    · obtain ⟨_, _, ha1⟩ := Finset.mem_image.mp h1'
      cases embPt.injective (ha1.trans hv_eq)
    · obtain ⟨b₁, hb₁, ha1⟩ := Finset.mem_image.mp h1'
      have hb1_lt : b₁.val < q - t₁.val := (Finset.mem_filter.mp hb₁).2
      injection embPt.injective (ha1.trans hv_eq) with _ hj_eq _ hb_eq
      subst hj_eq
      have hb_val : b₁.val = b'.val := congrArg Fin.val hb_eq
      have ht_ne : t₁ ≠ t₂ := by
        intro heq; subst heq
        rcases hb' with h0 | hge
        · exact ht₁ h0
        · omega
      rw [modQIdemp_mul hω hω1 hqK]; simp only [ht_ne, ↓reduceIte]
  · rw [mul_zero]

-- Cross-set vs row-block orthogonality when sharing a vertex `v`.
private theorem cross_mul_row_zero
    (embPt : BGIPPt q n r ↪ Fin N)
    {ω : K_alg} (hω : ω ^ q = 1) (hω1 : ω ≠ 1) (hqK : (q : K_alg) ≠ 0)
    {v : Fin N} {S₁ S₂ : Finset (Fin N)}
    {i₁ j₁ hM₁ k₁ t₁} (hcr1 : crossSet embPt i₁ j₁ hM₁ k₁ t₁ = S₁)
    (hv1 : v ∈ S₁) (hv2 : v ∈ S₂) (i₂ : Fin (2 * n)) :
    modQIdemp ω j₁ t₁ *
      (∑ α₂ : LocalAssign q n i₂,
        if localSat r i₂ α₂ ∧ S₂ ∈ rowBlocks embPt i₂ α₂ then
          rowInd K_alg q n ω i₂ α₂ else 0) = 0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun α₂ _ => ?_
  split_ifs with hS2α
  · rcases rowBlocks_sub embPt i₂ α₂ hS2α.1 S₂ hS2α.2 hv2 with
      ⟨_, hv_eq⟩ | ⟨j', hM', k', a', hv_eq, ha'⟩
    · rw [← hcr1] at hv1
      rcases Finset.mem_union.mp hv1 with h1' | h1' <;>
      · obtain ⟨_, _, ha1⟩ := Finset.mem_image.mp h1'
        cases embPt.injective (ha1.trans hv_eq)
    · rw [← hcr1] at hv1
      rcases Finset.mem_union.mp hv1 with h1' | h1'
      · obtain ⟨a₁, ha₁, ha1⟩ := Finset.mem_image.mp h1'
        have ha1_lt : a₁.val < t₁.val := (Finset.mem_filter.mp ha₁).2
        injection embPt.injective (ha1.trans hv_eq) with hi_eq hj_eq _ ha_eq
        subst hi_eq; subst hj_eq
        have ha_val : a₁.val = a'.val := congrArg Fin.val ha_eq
        have ht_ne : t₁ ≠ α₂ (rowIndexOf i₁ j₁ hM₁) := by
          intro heq; rw [← heq] at ha'; omega
        dsimp only [rowInd]
        let idx₀ := rowIndexOf i₁ j₁ hM₁
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx₀), ← mul_assoc,
          rowIndexOf_get i₁ j₁ hM₁, modQIdemp_mul hω hω1 hqK]
        split_ifs with heq
        · exact absurd heq ht_ne
        · rw [zero_mul]
      · obtain ⟨_, _, ha1⟩ := Finset.mem_image.mp h1'
        cases embPt.injective (ha1.trans hv_eq)
  · rw [mul_zero]

private theorem genSet_overlap_zero (hn : 8 ≤ n)
    (embPt : BGIPPt q n r ↪ Fin N)
    (hdummy_dvd : q ∣ (dummyPts embPt).card) {ω : K_alg} (hω : ω ^ q = 1) (hω1 : ω ≠ 1)
    (hqK : (q : K_alg) ≠ 0) {v : Fin N} {e₁ e₂ : Fin (combLists q N).length}
    (hne : e₁ ≠ e₂) (hv1 : v ∈ combEdgeSet q N e₁) (hv2 : v ∈ combEdgeSet q N e₂) :
    genSet embPt ω (combEdgeSet q N e₁) * genSet embPt ω (combEdgeSet q N e₂) = 0 := by
  have hq0 : 0 < q := (Fact.out : q.Prime).pos
  let S₁ := combEdgeSet q N e₁
  let S₂ := combEdgeSet q N e₂
  have hS_ne : S₁ ≠ S₂ := fun h => hne (combEdgeSet_injective q N h)
  have hdummy_sub : ∀ T ∈ dummyBlocks embPt, ∀ x ∈ T, x ∈ dummyPts embPt :=
    fun T hT _ hx => (partitionIntoQBlocks_spec hq0 _ hdummy_dvd).2.1 T hT hx
  change genSet embPt ω S₁ * genSet embPt ω S₂ = 0
  rcases genSet_cases hn embPt hdummy_dvd ω S₁ (combEdgeSet_card q N e₁) with
    ⟨hd1, h1⟩ | ⟨i₁, j₁, hM₁, k₁, t₁, ht₁, hcr1, h1⟩ | ⟨j₁, ⟨tc1, hco1⟩, h1⟩ |
    ⟨i₁, ⟨αc1, hsc1, hro1⟩, h1⟩ | h1 <;>
  rcases genSet_cases hn embPt hdummy_dvd ω S₂ (combEdgeSet_card q N e₂) with
    ⟨hd2, h2⟩ | ⟨i₂, j₂, hM₂, k₂, t₂, ht₂, hcr2, h2⟩ | ⟨j₂, ⟨tc2, hco2⟩, h2⟩ |
    ⟨i₂, ⟨αc2, hsc2, hro2⟩, h2⟩ | h2
  · exact False.elim (Finset.disjoint_left.mp
      (partitionIntoQBlocks_disjoint hq0 _ hdummy_dvd hd1 hd2 hS_ne) hv1 hv2)
  · exfalso; change v ∈ S₂ at hv2; rw [← hcr2] at hv2
    rcases Finset.mem_union.mp hv2 with h | h <;>
    · obtain ⟨_, _, hv_eq⟩ := Finset.mem_image.mp h
      exact dummyPts_disj embPt (hdummy_sub S₁ hd1 v hv1) _ hv_eq
  · exfalso; obtain ⟨_, _, _, _, hv_eq, _⟩ := colBlocks_sub hn embPt j₂ tc2 S₂ hco2 hv2
    exact dummyPts_disj embPt (hdummy_sub S₁ hd1 v hv1) _ hv_eq.symm
  · exfalso
    rcases rowBlocks_sub embPt i₂ αc2 hsc2 S₂ hro2 hv2 with
      ⟨_, hv_eq⟩ | ⟨_, _, _, _, hv_eq, _⟩ <;>
      exact dummyPts_disj embPt (hdummy_sub S₁ hd1 v hv1) _ hv_eq.symm
  · rw [h2, mul_zero]
  · exfalso; change v ∈ S₁ at hv1; rw [← hcr1] at hv1
    rcases Finset.mem_union.mp hv1 with h | h <;>
    · obtain ⟨_, _, hv_eq⟩ := Finset.mem_image.mp h
      exact dummyPts_disj embPt (hdummy_sub S₂ hd2 v hv2) _ hv_eq
  · change v ∈ S₁ at hv1; change v ∈ S₂ at hv2
    rw [← hcr1] at hv1; rw [← hcr2] at hv2
    have hijk : i₁ = i₂ ∧ j₁ = j₂ ∧ k₁.val = k₂.val := by
      rcases Finset.mem_union.mp hv1 with h1' | h1' <;> rcases Finset.mem_union.mp hv2 with h2' | h2'
      · obtain ⟨_, _, ha1⟩ := Finset.mem_image.mp h1'; obtain ⟨_, _, ha2⟩ := Finset.mem_image.mp h2'
        injection embPt.injective (ha1.trans ha2.symm) with hi hj hk _
        subst hi; subst hj; exact ⟨rfl, rfl, by cases hk; rfl⟩
      · obtain ⟨_, _, ha1⟩ := Finset.mem_image.mp h1'; obtain ⟨_, _, ha2⟩ := Finset.mem_image.mp h2'
        cases embPt.injective (ha1.trans ha2.symm)
      · obtain ⟨_, _, ha1⟩ := Finset.mem_image.mp h1'; obtain ⟨_, _, ha2⟩ := Finset.mem_image.mp h2'
        cases embPt.injective (ha1.trans ha2.symm)
      · obtain ⟨_, _, ha1⟩ := Finset.mem_image.mp h1'; obtain ⟨_, _, ha2⟩ := Finset.mem_image.mp h2'
        injection embPt.injective (ha1.trans ha2.symm) with hi hj hk _
        subst hi; subst hj; exact ⟨rfl, rfl, by cases hk; rfl⟩
    rcases hijk with ⟨rfl, rfl, hkv⟩
    have hkeq : k₁ = k₂ := Fin.ext hkv; subst hkeq
    have ht_ne : t₁ ≠ t₂ := fun h => hS_ne (hcr1.symm.trans (h ▸ hcr2))
    rw [h1, h2, modQIdemp_mul hω hω1 hqK]; simp only [ht_ne, ↓reduceIte]
  · rw [h1, h2]; exact cross_mul_col_zero hn embPt hω hω1 hqK ht₁ hcr1 hv1 hv2 j₂
  · rw [h1, h2]; exact cross_mul_row_zero embPt hω hω1 hqK hcr1 hv1 hv2 i₂
  · rw [h2, mul_zero]
  · exfalso; obtain ⟨_, _, _, _, hv_eq, _⟩ := colBlocks_sub hn embPt j₁ tc1 S₁ hco1 hv1
    exact dummyPts_disj embPt (hdummy_sub S₂ hd2 v hv2) _ hv_eq.symm
  · rw [h1, h2, mul_comm]; exact cross_mul_col_zero hn embPt hω hω1 hqK ht₂ hcr2 hv2 hv1 j₁
  · obtain ⟨_, _, _, _, hv1_eq, _⟩ := colBlocks_sub hn embPt j₁ tc1 S₁ hco1 hv1
    obtain ⟨_, _, _, _, hv2_eq, _⟩ := colBlocks_sub hn embPt j₂ tc2 S₂ hco2 hv2
    injection embPt.injective (hv1_eq.symm.trans hv2_eq) with _ hj_eq
    subst hj_eq
    rw [h1, h2, Finset.sum_mul]
    refine Finset.sum_eq_zero fun t₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun t₂ _ => ?_
    split_ifs with hS1t hS2t
    · by_cases ht : t₁ = t₂
      · subst ht
        exact False.elim (Finset.disjoint_left.mp (partitionIntoQBlocks_disjoint hq0 _
          (colUnmatched_dvd hn embPt j₁ t₁) hS1t hS2t hS_ne) hv1 hv2)
      · rw [modQIdemp_mul hω hω1 hqK]; simp only [ht, ↓reduceIte]
    · rw [mul_zero]
    · rw [zero_mul]
    · rw [zero_mul]
  · exfalso
    obtain ⟨_, _, _, _, hv1_eq, _⟩ := colBlocks_sub hn embPt j₁ tc1 S₁ hco1 hv1
    rcases rowBlocks_sub embPt i₂ αc2 hsc2 S₂ hro2 hv2 with
      ⟨_, hv2_eq⟩ | ⟨_, _, _, _, hv2_eq, _⟩ <;> cases embPt.injective (hv1_eq.symm.trans hv2_eq)
  · rw [h2, mul_zero]
  · exfalso
    rcases rowBlocks_sub embPt i₁ αc1 hsc1 S₁ hro1 hv1 with
      ⟨_, hv_eq⟩ | ⟨_, _, _, _, hv_eq, _⟩ <;>
      exact dummyPts_disj embPt (hdummy_sub S₂ hd2 v hv2) _ hv_eq.symm
  · rw [h1, h2, mul_comm]; exact cross_mul_row_zero embPt hω hω1 hqK hcr2 hv2 hv1 i₁
  · exfalso
    obtain ⟨_, _, _, _, hv2_eq, _⟩ := colBlocks_sub hn embPt j₂ tc2 S₂ hco2 hv2
    rcases rowBlocks_sub embPt i₁ αc1 hsc1 S₁ hro1 hv1 with
      ⟨_, hv1_eq⟩ | ⟨_, _, _, _, hv1_eq, _⟩ <;> cases embPt.injective (hv1_eq.symm.trans hv2_eq)
  · have hi_eq : i₁ = i₂ := by
      rcases rowBlocks_sub embPt i₁ αc1 hsc1 S₁ hro1 hv1 with
        ⟨_, h1e⟩ | ⟨_, _, _, _, h1e, _⟩ <;>
      rcases rowBlocks_sub embPt i₂ αc2 hsc2 S₂ hro2 hv2 with
        ⟨_, h2e⟩ | ⟨_, _, _, _, h2e, _⟩
      · injection embPt.injective (h1e.symm.trans h2e)
      · cases embPt.injective (h1e.symm.trans h2e)
      · cases embPt.injective (h1e.symm.trans h2e)
      · injection embPt.injective (h1e.symm.trans h2e)
    subst hi_eq
    rw [h1, h2, Finset.sum_mul]
    refine Finset.sum_eq_zero fun α₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun α₂ _ => ?_
    split_ifs with hS1α hS2α
    · by_cases hα : α₁ = α₂
      · subst hα
        exact False.elim (Finset.disjoint_left.mp (partitionIntoQBlocks_disjoint hq0 _
          (rowUnmatched_dvd embPt i₁ α₁ hS1α.1) hS1α.2 hS2α.2 hS_ne) hv1 hv2)
      · rw [rowInd_mul hω hω1 hqK i₁ α₁ α₂]; simp only [hα, ↓reduceIte]
    · rw [mul_zero]
    · rw [zero_mul]
    · rw [zero_mul]
  · rw [h2, mul_zero]
  · rw [h1, zero_mul]
  · rw [h1, zero_mul]
  · rw [h1, zero_mul]
  · rw [h1, zero_mul]
  · rw [h1, zero_mul]

-- Common `evSet` cross-generator sum for a `rowPort` or `colPort` vertex.
private theorem sum_Ev_crossGen_of_port (embPt : BGIPPt q n r ↪ Fin N) (ω : K_alg)
    (v : Fin N) (i₀ : Fin (2 * n)) (j₀ : Fin n) (hM₀ : explicitExpanderMat n i₀ j₀ = true)
    (k₀ : Fin (expanderModQDual q n i₀).val) (P : ZMod q → Prop) [DecidablePred P]
    (hP_nz : ∀ t, P t → t ≠ 0)
    (hiff : ∀ i j hM k t, t ≠ 0 →
      (v ∈ crossSet embPt i j hM k t ↔ i = i₀ ∧ j = j₀ ∧ k.val = k₀.val ∧ P t)) :
    (∑ S ∈ evSet q N v, crossGen embPt ω S) = ∑ t : ZMod q, if P t then modQIdemp ω j₀ t else 0 := by
  dsimp only [crossGen]
  rw [Finset.sum_comm, Finset.sum_eq_single i₀]
  · rw [Finset.sum_comm, Finset.sum_eq_single j₀]
    · have hdite : (∑ S ∈ evSet q N v,
          if hM : explicitExpanderMat n i₀ j₀ = true then
            ∑ k : Fin (expanderModQDual q n i₀).val, ∑ t : ZMod q,
              if t ≠ 0 ∧ crossSet embPt i₀ j₀ hM k t = S then modQIdemp ω j₀ t else 0
          else 0) =
          ∑ S ∈ evSet q N v,
            ∑ k : Fin (expanderModQDual q n i₀).val, ∑ t : ZMod q,
              if t ≠ 0 ∧ crossSet embPt i₀ j₀ hM₀ k t = S then modQIdemp ω j₀ t else 0 :=
        Finset.sum_congr rfl fun S _ => by simp only [hM₀, ↓reduceDIte]
      rw [hdite, Finset.sum_comm, Finset.sum_eq_single k₀]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : P t
        · have ht_nz : t ≠ 0 := hP_nz t ht
          simp only [ht, ↓reduceIte]
          have hv_mem : v ∈ crossSet embPt i₀ j₀ hM₀ k₀ t :=
            (hiff i₀ j₀ hM₀ k₀ t ht_nz).mpr ⟨rfl, rfl, rfl, ht⟩
          have hmem_Ev : crossSet embPt i₀ j₀ hM₀ k₀ t ∈ evSet q N v :=
            Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
              crossSet_card embPt i₀ j₀ hM₀ k₀ ht_nz⟩, hv_mem⟩
          rw [Finset.sum_eq_single (crossSet embPt i₀ j₀ hM₀ k₀ t)]
          · split_ifs with h; rfl; exact absurd ⟨ht_nz, rfl⟩ h
          · intro S _ hne; simp only [Ne.symm hne, and_false, ↓reduceIte]
          · intro hnot; exact absurd hmem_Ev hnot
        · simp only [ht, ↓reduceIte]
          refine Finset.sum_eq_zero fun S hS => ?_
          split_ifs with h
          · exfalso
            have hvS : v ∈ crossSet embPt i₀ j₀ hM₀ k₀ t := h.2 ▸ (Finset.mem_filter.mp hS).2
            exact ht ((hiff i₀ j₀ hM₀ k₀ t h.1).mp hvS).2.2.2
          · rfl
      · intro k _ hne
        refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun t _ => ?_
        split_ifs with h
        · exfalso
          have hvS : v ∈ crossSet embPt i₀ j₀ hM₀ k t := h.2 ▸ (Finset.mem_filter.mp hS).2
          exact hne (Fin.ext ((hiff i₀ j₀ hM₀ k t h.1).mp hvS).2.2.1)
        · rfl
      · exact fun h => absurd (Finset.mem_univ _) h
    · intro j _ hne
      refine Finset.sum_eq_zero fun S hS => ?_
      split_ifs with hM
      · refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun t _ => ?_
        split_ifs with h
        · exfalso
          have hvS : v ∈ crossSet embPt i₀ j hM k t := h.2 ▸ (Finset.mem_filter.mp hS).2
          exact hne ((hiff i₀ j hM k t h.1).mp hvS).2.1
        · rfl
      · rfl
    · exact fun h => absurd (Finset.mem_univ _) h
  · intro i _ hne
    refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hM
    · refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun t _ => ?_
      split_ifs with h
      · exfalso
        have hvS : v ∈ crossSet embPt i j hM k t := h.2 ▸ (Finset.mem_filter.mp hS).2
        exact hne ((hiff i j hM k t h.1).mp hvS).1
      · rfl
    · rfl
  · exact fun h => absurd (Finset.mem_univ _) h

-- Common `evSet` row-generator sum for a `rowCharge` or `rowPort` vertex at row `i₀`.
private theorem sum_Ev_rowGen_of_rowPt
    (embPt : BGIPPt q n r ↪ Fin N) (ω : K_alg)
    (v : Fin N) (i₀ : Fin (2 * n)) (P : LocalAssign q n i₀ → Prop) [DecidablePred P]
    (hP_sat : ∀ α, P α → localSat r i₀ α)
    (hmem : ∀ α, P α → v ∈ rowUnmatched embPt i₀ α)
    (hnot_eq : ∀ α, ¬ P α → ∀ S, localSat r i₀ α → S ∈ rowBlocks embPt i₀ α → v ∈ S → False)
    (hnot_other : ∀ i, i ≠ i₀ → ∀ α S, localSat r i α → S ∈ rowBlocks embPt i α → v ∈ S → False) :
    (∑ S ∈ evSet q N v, rowGen embPt ω S) = ∑ α, if P α then rowInd K_alg q n ω i₀ α else 0 := by
  have hq0 : 0 < q := (Fact.out : q.Prime).pos
  dsimp only [rowGen]
  rw [Finset.sum_comm, Finset.sum_eq_single i₀]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases hcond : P α
    · have hsat : localSat r i₀ α := hP_sat α hcond
      simp only [hcond, ↓reduceIte]
      have hsp := partitionIntoQBlocks_spec hq0 _ (rowUnmatched_dvd embPt i₀ α hsat)
      obtain ⟨B₀, ⟨hB₀m, hvB₀⟩, hB₀u⟩ := hsp.2.2 _ (hmem α hcond)
      rw [Finset.sum_eq_single B₀]
      · simp only [rowBlocks, hsat, hB₀m, and_self, ↓reduceIte]
      · intro S hS hne
        split_ifs with hSm
        · exact False.elim (hne (hB₀u S ⟨hSm.2, (Finset.mem_filter.mp hS).2⟩))
        · rfl
      · exact fun hnot => absurd (Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hsp.1 B₀ hB₀m⟩, hvB₀⟩) hnot
    · simp only [hcond, ↓reduceIte]
      refine Finset.sum_eq_zero fun S hS => ?_
      split_ifs with h
      · exact False.elim (hnot_eq α hcond S h.1 h.2 (Finset.mem_filter.mp hS).2)
      · rfl
  · intro i _ hne
    refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun α _ => ?_
    split_ifs with h
    · exact False.elim (hnot_other i hne α S h.1 h.2 (Finset.mem_filter.mp hS).2)
    · rfl
  · exact fun h => absurd (Finset.mem_univ _) h

private theorem sum_Ev_crossGen_eq_zero (embPt : BGIPPt q n r ↪ Fin N) (ω : K_alg) (v : Fin N)
    (hnot_rp : ∀ i j hM k a, v ≠ embPt (.rowPort i j hM k a))
    (hnot_cp : ∀ i j hM k b', v ≠ embPt (.colPort i j hM k b')) :
    (∑ S ∈ evSet q N v, crossGen embPt ω S) = 0 := by
  refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun i _ =>
    Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hM
  · refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun t _ => ?_
    split_ifs with h
    · exfalso; have hvS := (Finset.mem_filter.mp hS).2; rw [← h.2] at hvS
      rcases Finset.mem_union.mp hvS with h1 | h1
      · obtain ⟨a, _, heq⟩ := Finset.mem_image.mp h1; exact hnot_rp i j hM k a heq.symm
      · obtain ⟨b', _, heq⟩ := Finset.mem_image.mp h1; exact hnot_cp i j hM k b' heq.symm
    · rfl
  · rfl

private theorem sum_Ev_colGen_eq_zero (hn : 8 ≤ n) (embPt : BGIPPt q n r ↪ Fin N) (ω : K_alg)
    (v : Fin N) (hnot : ∀ i j hM k b', v ≠ embPt (.colPort i j hM k b')) :
    (∑ S ∈ evSet q N v, colGen embPt ω S) = 0 := by
  refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun j _ =>
    Finset.sum_eq_zero fun t _ => ?_
  split_ifs with h
  · obtain ⟨i, hM, k, b', heq, _⟩ := colBlocks_sub hn embPt j t S h (Finset.mem_filter.mp hS).2
    exact absurd heq (hnot i j hM k b')
  · rfl

private theorem sum_Ev_rowGen_eq_zero
    (embPt : BGIPPt q n r ↪ Fin N) (ω : K_alg) (v : Fin N)
    (hnot_rc : ∀ i c, v ≠ embPt (.rowCharge i c))
    (hnot_rp : ∀ i j hM k a, v ≠ embPt (.rowPort i j hM k a)) :
    (∑ S ∈ evSet q N v, rowGen embPt ω S) = 0 := by
  refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun i _ =>
    Finset.sum_eq_zero fun α _ => ?_
  split_ifs with h
  · rcases rowBlocks_sub embPt i α h.1 S h.2 (Finset.mem_filter.mp hS).2 with
      ⟨c, heq⟩ | ⟨j, hM, k, a, heq, _⟩
    · exact absurd heq (hnot_rc i c)
    · exact absurd heq (hnot_rp i j hM k a)
  · rfl

private theorem vertex_R0 (hn : 8 ≤ n)
    (embPt : BGIPPt q n r ↪ Fin N) (hdummy_dvd : q ∣ (dummyPts embPt).card)
    {ω : K_alg} (hω : ω ^ q = 1) (hω1 : ω ≠ 1) (hqK : (q : K_alg) ≠ 0)
    {K_par : Nat} (hK1 : 1 ≤ K_par) (h3K : 3 * K_par ≤ n / 604) (hK17 : 17 ≤ K_par)
    (v : Fin N) :
    cosetROp (explicitExpanderMat n) (bgipRHS q n r) (rootPow ω) K_par
      ((∑ e ∈ (completeInc q N v).toFinset, genSet embPt ω (combEdgeSet q N e)) - 1) = 0 := by
  have hq0 : 0 < q := (Fact.out : q.Prime).pos
  let M := explicitExpanderMat n
  let ptImg : Finset (Fin N) := Finset.univ.image embPt
  let Ev := evSet q N v
  have hsum_pow : (∑ e ∈ (completeInc q N v).toFinset, genSet embPt ω (combEdgeSet q N e)) =
      ∑ S ∈ Ev, genSet embPt ω S := by
    refine Finset.sum_bij (fun e _ => combEdgeSet q N e) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        combEdgeSet_card q N e⟩, (mem_completeInc_iff q N v e).mp (List.mem_toFinset.mp he)⟩
    · intro e₁ _ e₂ _ h; exact combEdgeSet_injective q N h
    · intro S hS
      obtain ⟨hSp, hvS⟩ := Finset.mem_filter.mp hS
      obtain ⟨e, he_eq, _⟩ := existsUnique_combEdgeSet q N S (Finset.mem_powersetCard.mp hSp).2
      exact ⟨e, List.mem_toFinset.mpr ((mem_completeInc_iff q N v e).mpr (he_eq.symm ▸ hvS)), he_eq⟩
  have hEv_split : (∑ S ∈ Ev, genSet embPt ω S) =
      (∑ S ∈ Ev, dummyGen K_alg embPt S) + (∑ S ∈ Ev, crossGen embPt ω S) +
      (∑ S ∈ Ev, colGen embPt ω S) + (∑ S ∈ Ev, rowGen embPt ω S) := by
    simp only [genSet, Finset.sum_add_distrib]
  rw [hsum_pow, hEv_split]
  by_cases hv_img : v ∈ ptImg
  · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv_img
    have hdm0 : (∑ S ∈ Ev, dummyGen K_alg embPt S) = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      dsimp only [dummyGen]
      split_ifs with hd
      · exfalso
        have hmem_d := (partitionIntoQBlocks_spec hq0 _ hdummy_dvd).2.1 S hd
          (Finset.mem_filter.mp hS).2
        exact dummyPts_disj embPt hmem_d p rfl
      · rfl
    rw [hdm0, zero_add]
    cases p with
    | colPort i₀ j₀ hM₀ k₀ b₀ =>
        have hro0 : (∑ S ∈ Ev, rowGen embPt ω S) = 0 :=
          sum_Ev_rowGen_eq_zero embPt ω _
            (fun _ _ h => by cases embPt.injective h)
            (fun _ _ _ _ _ h => by cases embPt.injective h)
        have hcr_sum : (∑ S ∈ Ev, crossGen embPt ω S) =
            ∑ t : ZMod q, if t ≠ 0 ∧ b₀.val < q - t.val then modQIdemp ω j₀ t else 0 := by
          refine sum_Ev_crossGen_of_port embPt ω _ i₀ j₀ hM₀ k₀
            (fun t => t ≠ 0 ∧ b₀.val < q - t.val) (fun _ h => h.1) ?_
          intro i j hM k t ht
          constructor
          · intro hm
            rcases Finset.mem_union.mp hm with h1 | h2
            · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h1; cases embPt.injective heq
            · obtain ⟨b', hb', heq⟩ := Finset.mem_image.mp h2
              injection embPt.injective heq with hi hj hk hb_eq
              subst hi; subst hj; subst hb_eq
              exact ⟨rfl, rfl, by cases hk; rfl, ht, (Finset.mem_filter.mp hb').2⟩
          · rintro ⟨rfl, rfl, hk_val, _, hlt⟩
            have hk_eq : k = k₀ := Fin.ext hk_val; subst hk_eq
            exact Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩)
        have hco_sum : (∑ S ∈ Ev, colGen embPt ω S) =
            ∑ t : ZMod q, if t = 0 ∨ q - t.val ≤ b₀.val then modQIdemp ω j₀ t else 0 := by
          dsimp only [colGen]
          rw [Finset.sum_comm, Finset.sum_eq_single j₀]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases ht : t = 0 ∨ q - t.val ≤ b₀.val
            · simp only [ht, ↓reduceIte]
              have hpt : embPt (.colPort i₀ j₀ hM₀ k₀ b₀) ∈ colUnmatched embPt j₀ t :=
                Finset.mem_image.mpr ⟨.colPort i₀ j₀ hM₀ k₀ b₀,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, ht⟩⟩, rfl⟩
              have hsp := partitionIntoQBlocks_spec hq0 _ (colUnmatched_dvd hn embPt j₀ t)
              obtain ⟨B₀, ⟨hB₀m, hvB₀⟩, hB₀u⟩ := hsp.2.2 _ hpt
              rw [Finset.sum_eq_single B₀]
              · simp only [colBlocks, hB₀m, ↓reduceIte]
              · intro S hS hne
                split_ifs with hSm
                · exact False.elim (hne (hB₀u S ⟨hSm, (Finset.mem_filter.mp hS).2⟩))
                · rfl
              · exact fun hnot => absurd (Finset.mem_filter.mpr
                  ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hsp.1 B₀ hB₀m⟩, hvB₀⟩) hnot
            · simp only [ht, ↓reduceIte]
              refine Finset.sum_eq_zero fun S hS => ?_
              split_ifs with hSm
              · exfalso
                obtain ⟨_, _, _, b', heq, hb'⟩ :=
                  colBlocks_sub hn embPt j₀ t S hSm (Finset.mem_filter.mp hS).2
                injection embPt.injective heq with _ _ _ hb_eq
                subst hb_eq; exact ht hb'
              · rfl
          · intro j _ hne
            refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun t _ => ?_
            split_ifs with hSm
            · exfalso
              obtain ⟨_, _, _, _, heq, _⟩ :=
                colBlocks_sub hn embPt j t S hSm (Finset.mem_filter.mp hS).2
              injection embPt.injective heq with _ hj _
              exact hne hj.symm
            · rfl
          · exact fun h => absurd (Finset.mem_univ _) h
        rw [hcr_sum, hco_sum, hro0, add_zero, ← Finset.sum_add_distrib]
        have hcomb : (∑ t : ZMod q,
            ((if t ≠ 0 ∧ b₀.val < q - t.val then modQIdemp ω j₀ t else 0) +
             (if t = 0 ∨ q - t.val ≤ b₀.val then modQIdemp ω j₀ t else 0))) =
            ∑ t : ZMod q, modQIdemp ω j₀ t := by
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases ht0 : t = 0
          · simp only [ht0, ne_eq, not_true_eq_false, false_and, ↓reduceIte, true_or, zero_add]
          · by_cases hlt : b₀.val < q - t.val
            · have hnge : ¬ (q - t.val ≤ b₀.val) := by omega
              simp only [ht0, ne_eq, not_false_eq_true, hlt, and_self, ↓reduceIte, hnge, or_self,
                add_zero]
            · have hge : q - t.val ≤ b₀.val := by omega
              simp only [ht0, ne_eq, not_false_eq_true, hlt, and_false, ↓reduceIte, hge, or_true,
                zero_add]
        rw [hcomb, modQIdemp_sum_eq_one hω hω1 hqK j₀, sub_self, cosetROp_zero]
    | rowCharge i₀ c₀ =>
        have hcr0 : (∑ S ∈ Ev, crossGen embPt ω S) = 0 :=
          sum_Ev_crossGen_eq_zero embPt ω _
            (fun _ _ _ _ _ h => by cases embPt.injective h)
            (fun _ _ _ _ _ h => by cases embPt.injective h)
        have hco0 : (∑ S ∈ Ev, colGen embPt ω S) = 0 :=
          sum_Ev_colGen_eq_zero hn embPt ω (embPt (.rowCharge i₀ c₀))
            (fun _ _ _ _ _ h => by cases embPt.injective h)
        have hro_sum : (∑ S ∈ Ev, rowGen embPt ω S) =
            ∑ α, if localSat r i₀ α then rowInd K_alg q n ω i₀ α else 0 := by
          refine sum_Ev_rowGen_of_rowPt embPt ω (embPt (.rowCharge i₀ c₀)) i₀
            (fun α => localSat r i₀ α) (fun _ h => h)
            (fun _ _ => Finset.mem_image.mpr ⟨.rowCharge i₀ c₀,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
            (fun _ hnc _ hsat _ _ => hnc hsat) ?_
          intro i hne α S hsat hS hvS
          rcases rowBlocks_sub embPt i α hsat S hS hvS with ⟨_, heq⟩ | ⟨_, _, _, _, heq, _⟩
          · injection embPt.injective heq with hi _; exact hne hi.symm
          · cases embPt.injective heq
        rw [hcr0, hco0, zero_add, zero_add, hro_sum]
        have hsp : (∑ α, rowInd K_alg q n ω i₀ α) =
            (∑ α, if localSat r i₀ α then rowInd K_alg q n ω i₀ α else 0) +
            (∑ α, if localSat r i₀ α then 0 else rowInd K_alg q n ω i₀ α) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun α _ => by split_ifs <;> simp only [add_zero, zero_add]
        rw [← rowInd_sum hω hω1 hqK i₀, hsp, sub_add_eq_sub_sub, sub_self, zero_sub,
          ← neg_one_smul K_alg, cosetROp_smul, cosetROp_sum]
        have hz : (∑ α, cosetROp M (bgipRHS q n r) (rootPow ω) K_par
            (if localSat r i₀ α then 0 else rowInd K_alg q n ω i₀ α)) = 0 := by
          refine Finset.sum_eq_zero fun α _ => ?_
          split_ifs with hsat
          · exact cosetROp_zero _ _ _ _
          · exact rowInd_unsat_R0 hn r hω hω1 hK1 h3K hK17 i₀ α hsat
        rw [hz, smul_zero]
    | rowPort i₀ j₀ hM₀ k₀ a₀ =>
        have hco0 : (∑ S ∈ Ev, colGen embPt ω S) = 0 :=
          sum_Ev_colGen_eq_zero hn embPt ω (embPt (.rowPort i₀ j₀ hM₀ k₀ a₀))
            (fun _ _ _ _ _ h => by cases embPt.injective h)
        have hcr_sum : (∑ S ∈ Ev, crossGen embPt ω S) =
            ∑ t : ZMod q, if a₀.val < t.val then modQIdemp ω j₀ t else 0 := by
          refine sum_Ev_crossGen_of_port embPt ω _ i₀ j₀ hM₀ k₀
            (fun t => a₀.val < t.val) (fun t ht h0 => by rw [h0, ZMod.val_zero] at ht; omega) ?_
          intro i j hM k t _
          constructor
          · intro hm
            rcases Finset.mem_union.mp hm with h1 | h2
            · obtain ⟨a', ha', heq⟩ := Finset.mem_image.mp h1
              injection embPt.injective heq with hi hj hk ha_eq
              subst hi; subst hj; subst ha_eq
              exact ⟨rfl, rfl, by cases hk; rfl, (Finset.mem_filter.mp ha').2⟩
            · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2; cases embPt.injective heq
          · rintro ⟨rfl, rfl, hk_val, hlt⟩
            have hk_eq : k = k₀ := Fin.ext hk_val; subst hk_eq
            exact Finset.mem_union_left _ (Finset.mem_image.mpr
              ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩)
        have hro_sum : (∑ S ∈ Ev, rowGen embPt ω S) =
            ∑ α, if localSat r i₀ α ∧ (α (rowIndexOf i₀ j₀ hM₀)).val ≤ a₀.val then
              rowInd K_alg q n ω i₀ α else 0 := by
          refine sum_Ev_rowGen_of_rowPt embPt ω (embPt (.rowPort i₀ j₀ hM₀ k₀ a₀)) i₀
            (fun α => localSat r i₀ α ∧ (α (rowIndexOf i₀ j₀ hM₀)).val ≤ a₀.val)
            (fun _ h => h.1)
            (fun α h => Finset.mem_image.mpr ⟨.rowPort i₀ j₀ hM₀ k₀ a₀,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, h.2⟩⟩, rfl⟩) ?_ ?_
          · intro α hcond S hsat hS hvS
            rcases rowBlocks_sub embPt i₀ α hsat S hS hvS with
              ⟨_, heq⟩ | ⟨j', hM', k', a', heq, ha'⟩
            · cases embPt.injective heq
            · injection embPt.injective heq with _ hj_eq _ ha_eq
              subst hj_eq; subst ha_eq; exact hcond ⟨hsat, ha'⟩
          · intro i hne α S hsat hS hvS
            rcases rowBlocks_sub embPt i α hsat S hS hvS with ⟨_, heq⟩ | ⟨_, _, _, _, heq, _⟩
            · cases embPt.injective heq
            · injection embPt.injective heq with hi _; exact hne hi.symm
        have hcr_ind : (∑ S ∈ Ev, crossGen embPt ω S) =
            ∑ α, if a₀.val < (α (rowIndexOf i₀ j₀ hM₀)).val then
              rowInd K_alg q n ω i₀ α else 0 := by
          rw [hcr_sum]
          have hrew : (∑ t : ZMod q, if a₀.val < t.val then modQIdemp ω j₀ t else 0) =
              ∑ t : ZMod q, ∑ α,
                if a₀.val < t.val ∧ α (rowIndexOf i₀ j₀ hM₀) = t then
                  rowInd K_alg q n ω i₀ α else 0 := by
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases ht : a₀.val < t.val
            · simp only [ht, true_and, ↓reduceIte]
              exact rowInd_proj hω hω1 hqK i₀ j₀ hM₀ t
            · simp only [ht, false_and, ↓reduceIte, Finset.sum_const_zero]
          rw [hrew, Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_eq_single (α (rowIndexOf i₀ j₀ hM₀))]
          · simp only [and_true]
          · intro t _ hne; simp only [Ne.symm hne, and_false, ↓reduceIte]
          · exact fun h => absurd (Finset.mem_univ _) h
        rw [hcr_ind, hco0, add_zero, hro_sum, ← Finset.sum_add_distrib]
        have hdiff_eq : (∑ α,
            ((if a₀.val < (α (rowIndexOf i₀ j₀ hM₀)).val then rowInd K_alg q n ω i₀ α else 0) +
             (if localSat r i₀ α ∧ (α (rowIndexOf i₀ j₀ hM₀)).val ≤ a₀.val then
                rowInd K_alg q n ω i₀ α else 0))) - 1 =
            ∑ α, if ¬ localSat r i₀ α ∧ (α (rowIndexOf i₀ j₀ hM₀)).val ≤ a₀.val then
              (-1 : K_alg) • rowInd K_alg q n ω i₀ α else 0 := by
          rw [← rowInd_sum hω hω1 hqK i₀, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun α _ => ?_
          by_cases hlt : a₀.val < (α (rowIndexOf i₀ j₀ hM₀)).val
          · have hnge : ¬ ((α (rowIndexOf i₀ j₀ hM₀)).val ≤ a₀.val) := by omega
            simp only [hlt, ↓reduceIte, hnge, and_false, add_zero, sub_self]
          · have hge : (α (rowIndexOf i₀ j₀ hM₀)).val ≤ a₀.val := by omega
            by_cases hsat : localSat r i₀ α
            · simp only [hlt, ↓reduceIte, hsat, hge, and_self, zero_add, sub_self,
                not_true_eq_false, false_and]
            · simp only [hlt, ↓reduceIte, hsat, hge, false_and, add_zero, zero_sub,
                not_false_eq_true, and_self, neg_one_smul]
        rw [hdiff_eq, cosetROp_sum]
        refine Finset.sum_eq_zero fun α _ => ?_
        split_ifs with h
        · rw [cosetROp_smul, rowInd_unsat_R0 hn r hω hω1 hK1 h3K hK17 i₀ α h.1, smul_zero]
        · exact cosetROp_zero _ _ _ _
  · have hv_d : v ∈ dummyPts embPt := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_img⟩
    have hnot_img : ∀ p, embPt p ≠ v := fun p hp =>
      hv_img (hp ▸ Finset.mem_image_of_mem embPt (Finset.mem_univ p))
    have hdm1 : (∑ S ∈ Ev, dummyGen K_alg embPt S) = 1 := by
      have hsp := partitionIntoQBlocks_spec hq0 (dummyPts embPt) hdummy_dvd
      obtain ⟨B₀, ⟨hB₀m, hvB₀⟩, hB₀u⟩ := hsp.2.2 v hv_d
      rw [Finset.sum_eq_single B₀]
      · simp only [dummyGen, dummyBlocks, hB₀m, ↓reduceIte]
      · intro S hS hne
        dsimp only [dummyGen]
        split_ifs with hSm
        · exact False.elim (hne (hB₀u S ⟨hSm, (Finset.mem_filter.mp hS).2⟩))
        · rfl
      · exact fun hnot => absurd (Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hsp.1 B₀ hB₀m⟩, hvB₀⟩) hnot
    have hcr0 : (∑ S ∈ Ev, crossGen embPt ω S) = 0 :=
      sum_Ev_crossGen_eq_zero embPt ω v
        (fun _ _ _ _ _ heq => hnot_img _ heq.symm)
        (fun _ _ _ _ _ heq => hnot_img _ heq.symm)
    have hco0 : (∑ S ∈ Ev, colGen embPt ω S) = 0 :=
      sum_Ev_colGen_eq_zero hn embPt ω v (fun _ _ _ _ _ heq => hnot_img _ heq.symm)
    have hro0 : (∑ S ∈ Ev, rowGen embPt ω S) = 0 :=
      sum_Ev_rowGen_eq_zero embPt ω v
        (fun _ _ heq => hnot_img _ heq.symm)
        (fun _ _ _ _ _ heq => hnot_img _ heq.symm)
    rw [hdm1, hcr0, hco0, hro0, add_zero, add_zero, add_zero, sub_self, cosetROp_zero]

end

/-- **BGIP (2001) & BIKPP (1996) Explicit `Ω(N / q²)` `BIKPPDesign`, `NS_F`, and `PC_F` Lower Bounds
for Complete-Hypergraph `Count_q^N` over Every Field `F` with `(q : F) ≠ 0`:**
for every prime `q`, every `[Field F]` with `(q : F) ≠ 0` (including `F = ZMod p` for every prime
`p ≠ q` and `F = ℚ`), and every `N ≥ 35 * 30804 * q ^ 2` with `¬ (q ∣ N)`:
1. There exists an explicit **`BIKPPDesign F (completeCountSpec q N) d`** with
   `d = ((N / (35 * q ^ 2)) / 604 / 3) / 8 - 2` (`= Ω(N / q²)`).
2. Every Nullstellensatz refutation `π : AlgNSRefutation F (countCompletePolySystem F q N)` satisfies
   `d < π.deg`.
3. Every Polynomial Calculus refutation `π : PCProof F (countCompletePolySystem F q N)` satisfies
   `d < π.deg`. -/
theorem bgip_bikpp_count_q_linear_lb_all_fields (F : Type) [Field F] {q N : Nat} [Fact q.Prime]
    (hqF : (q : F) ≠ 0) (_hndiv : ¬ (q ∣ N)) (hN : 35 * 30804 * q ^ 2 ≤ N) :
    let d := ((N / (35 * q ^ 2)) / 604 / 3) / 8 - 2
    Nonempty (BIKPPDesign F (completeCountSpec q N) d) ∧
    (∀ π : AlgNSRefutation F (countCompletePolySystem F q N), d < π.deg) ∧
    (∀ π : PCProof F (countCompletePolySystem F q N), d < π.deg) := by
  intro d
  have hqPrime : q.Prime := Fact.out
  have hq0 : 0 < q := hqPrime.pos
  let n := N / (35 * q ^ 2)
  have hn_ge : 30804 ≤ n := (Nat.le_div_iff_mul_le (by positivity)).mpr (by
    rw [mul_left_comm, ← mul_assoc]; exact hN)
  have hn8 : 8 ≤ n := by omega
  let r : ZMod q := (N : ZMod q)
  let M := explicitExpanderMat n
  let b := expanderModQRHS q n r
  have hexp : IsBoundaryExpander M (n / 604) 2 := explicitExpanderMat_boundary_expander n hn8
  obtain ⟨_, hcard_mod⟩ := card_bgipPt_spec q n hn8 r
  have hcard_le_N : Fintype.card (BGIPPt q n r) ≤ N := by
    have hmul : 35 * q ^ 2 * n ≤ N := Nat.mul_div_le N (35 * q ^ 2)
    have h34 : 34 * q ^ 2 * n ≤ 35 * q ^ 2 * n :=
      Nat.mul_le_mul_right n (Nat.mul_le_mul_right (q ^ 2) (by omega))
    omega
  let embPt : BGIPPt q n r ↪ Fin N :=
    (Fintype.equivFin (BGIPPt q n r)).toEmbedding.trans (Fin.castLEEmb hcard_le_N)
  have hdummy_dvd : q ∣ (dummyPts embPt).card := by
    have hcard_d : (dummyPts embPt).card = N - Fintype.card (BGIPPt q n r) := by
      dsimp only [dummyPts]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ embPt.injective, Finset.card_univ]
    rw [hcard_d]
    refine (ZMod.natCast_eq_zero_iff _ q).mp ?_
    rw [Nat.cast_sub hcard_le_N, hcard_mod, sub_self]
  let K_alg := AlgebraicClosure F
  obtain ⟨ω, hω, hω1⟩ := exists_qth_root_of_unity_field hqPrime hqF
  have hqK : (q : K_alg) ≠ 0 := fun h0 =>
    hqF ((RingHom.injective (algebraMap F K_alg)) (by simpa only [map_natCast, map_zero] using h0))
  let K_par := (n / 604) / 3
  have hK1 : 1 ≤ K_par := by dsimp only [K_par]; omega
  have h3K : 3 * K_par ≤ n / 604 := Nat.mul_div_le (n / 604) 3
  have hK17 : 17 ≤ K_par := by dsimp only [K_par]; omega
  let gen : Fin (combLists q N).length → ZModGroupAlg K_alg q n :=
    fun e => genSet embPt ω (combEdgeSet q N e)
  have hgen_wt : ∀ e, ZModGroupAlg.algSupportWtLe 8 (gen e) := fun e =>
    genSet_wt hn8 embPt hdummy_dvd ω (combEdgeSet q N e) (combEdgeSet_card q N e)
  have hgen_idemp : ∀ e, gen e ^ 2 = gen e := fun e =>
    genSet_idemp hn8 embPt hdummy_dvd hω hω1 hqK (combEdgeSet q N e) (combEdgeSet_card q N e)
  let Φ := MvPolynomial.eval₂Hom ((ZModGroupAlg.ofScalar K_alg q n).comp (algebraMap F K_alg)) gen
  have hax_zero : ∀ ax ∈ countCompletePolySystem F q N,
      cosetROp M (bgipRHS q n r) (rootPow ω) K_par (Φ ax) = 0 := by
    intro ax hax
    dsimp only [countCompletePolySystem, countPolySystem] at hax
    rcases List.mem_append.mp hax with hv_m | hov_m
    · dsimp only [completeCountSpec] at hv_m
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hv_m
      have hΦv : Φ (vertexCountPoly F (completeCountSpec q N) v) =
          (∑ e ∈ (completeInc q N v).toFinset, gen e) - 1 := by
        dsimp only [Φ, vertexCountPoly, completeCountSpec]
        simp only [map_sub, map_sum, MvPolynomial.eval₂Hom_X', map_one]
      change cosetROp M (bgipRHS q n r) (rootPow ω) K_par (Φ (vertexCountPoly F (completeCountSpec q N) v)) = 0
      rw [hΦv]
      exact vertex_R0 hn8 embPt hdummy_dvd hω hω1 hqK hK1 h3K hK17 v
    · dsimp only [completeCountSpec] at hov_m
      obtain ⟨v, _, hfv⟩ := List.mem_flatMap.mp hov_m
      dsimp only [overlapPairPolys] at hfv
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hfv
      obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hi
      by_cases hij : i.val < j.val
      · simp only [hij, ↓reduceIte, Option.some.injEq] at hj
        subst hj
        let e₁ := (completeInc q N v).get i
        let e₂ := (completeInc q N v).get j
        have hne : e₁ ≠ e₂ := fun heq => by
          have hnd : (completeInc q N v).Nodup := (List.nodup_finRange _).filter _
          have := (List.Nodup.get_inj_iff hnd).mp heq; omega
        have hΦp : Φ (MvPolynomial.X e₁ * MvPolynomial.X e₂) = gen e₁ * gen e₂ := by
          dsimp only [Φ]; rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
        rw [hΦp, genSet_overlap_zero hn8 embPt hdummy_dvd hω hω1 hqK
          hne ((mem_completeInc_iff q N v e₁).mp (List.get_mem _ i))
          ((mem_completeInc_iff q N v e₂).mp (List.get_mem _ j)), cosetROp_zero]
      · simp only [hij, ↓reduceIte, reduceCtorEq] at hj
  have hax_wt : ∀ ax ∈ countCompletePolySystem F q N,
      ZModGroupAlg.algSupportWtLe (8 * polyDeg ax) (Φ ax) :=
    fun ax _ => algSupportWtLe_eval₂_wt (algebraMap F K_alg) gen hgen_wt ax (le_refl _)
  have hDW : 8 * d + 8 < K_par := by
    have hd_def : d = K_par / 8 - 2 := rfl
    rw [hd_def]
    omega
  let D_bikpp : BIKPPDesign F (completeCountSpec q N) d :=
    bikppDesign_of_groupAlg_R_wt (completeCountSpec q N) M hexp b
      (rootPow_zero ω) (rootPow_add hω) hK1 h3K hDW gen hgen_wt hgen_idemp hax_zero hax_wt
  refine ⟨⟨D_bikpp⟩, fun π => ns_degree_gt_of_bikpp_design D_bikpp π, fun π => ?_⟩
  exact pc_deg_lb_of_groupAlg_R_wt M hexp b (rootPow_zero ω) (rootPow_add hω)
    hK1 h3K hDW (algebraMap F K_alg) gen hgen_wt hgen_idemp hax_zero π

/-- **BIKPP Explicit `Ω(N / q²)` `q`-Design over Arbitrary Fields (`bikpp_count_q_design_all_fields`):**
for every prime `q`, every `[Field F]` with `(q : F) ≠ 0`, and every `N ≥ 35 * 30804 * q ^ 2` with
`¬ (q ∣ N)`, there exists an explicit `BIKPPDesign F (completeCountSpec q N) d` with
`d = ((N / (35 * q ^ 2)) / 604 / 3) / 8 - 2`. -/
theorem bikpp_count_q_design_all_fields (F : Type) [Field F] {q N : Nat} [Fact q.Prime]
    (hqF : (q : F) ≠ 0) (hndiv : ¬ (q ∣ N)) (hN : 35 * 30804 * q ^ 2 ≤ N) :
    Nonempty (BIKPPDesign F (completeCountSpec q N) (((N / (35 * q ^ 2)) / 604 / 3) / 8 - 2)) :=
  (bgip_bikpp_count_q_linear_lb_all_fields F hqF hndiv hN).1

/-- **BIKPP Linear `Ω(N / q²)` Nullstellensatz Degree Lower Bound (`bikpp_count_q_ns_degree_lb`):**
for every prime `q`, every `[Field F]` with `(q : F) ≠ 0`, and every `N ≥ 35 * 30804 * q ^ 2` with
`¬ (q ∣ N)`, every `π : AlgNSRefutation F (countCompletePolySystem F q N)` requires degree
`> ((N / (35 * q ^ 2)) / 604 / 3) / 8 - 2`. -/
theorem bikpp_count_q_ns_degree_lb (F : Type) [Field F] {q N : Nat} [Fact q.Prime]
    (hqF : (q : F) ≠ 0) (hndiv : ¬ (q ∣ N)) (hN : 35 * 30804 * q ^ 2 ≤ N)
    (π : AlgNSRefutation F (countCompletePolySystem F q N)) :
    ((N / (35 * q ^ 2)) / 604 / 3) / 8 - 2 < π.deg :=
  (bgip_bikpp_count_q_linear_lb_all_fields F hqF hndiv hN).2.1 π

/-- **BGIP Linear `Ω(N / q²)` Polynomial Calculus Degree Lower Bound (`bgip_count_q_pc_degree_lb`):**
for every prime `q`, every `[Field F]` with `(q : F) ≠ 0`, and every `N ≥ 35 * 30804 * q ^ 2` with
`¬ (q ∣ N)`, every `π : PCProof F (countCompletePolySystem F q N)` requires degree
`> ((N / (35 * q ^ 2)) / 604 / 3) / 8 - 2`. -/
theorem bgip_count_q_pc_degree_lb (F : Type) [Field F] {q N : Nat} [Fact q.Prime]
    (hqF : (q : F) ≠ 0) (hndiv : ¬ (q ∣ N)) (hN : 35 * 30804 * q ^ 2 ≤ N)
    (π : PCProof F (countCompletePolySystem F q N)) :
    ((N / (35 * q ^ 2)) / 604 / 3) / 8 - 2 < π.deg :=
  (bgip_bikpp_count_q_linear_lb_all_fields F hqF hndiv hN).2.2 π

end PNP.BIKPPNullstellensatzDesignLB
