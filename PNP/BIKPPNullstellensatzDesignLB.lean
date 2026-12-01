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

set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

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
  have hq2 : 2 ≤ q := hqPrime.two_le
  have hq0 : 0 < q := hqPrime.pos
  let n := N / (35 * q ^ 2)
  have hn_ge : 30804 ≤ n := by
    dsimp only [n]
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
  have hn8 : 8 ≤ n := by omega
  let r : ZMod q := (N : ZMod q)
  let M := explicitExpanderMat n
  let u := expanderModQDual q n
  let b := expanderModQRHS q n r
  have hexp : IsBoundaryExpander M (n / 604) 2 := explicitExpanderMat_boundary_expander n hn8
  have hwt8 : HasBoundedRowWeight M 8 := explicitExpanderMat_rowWeight_le_8 n hn8
  obtain ⟨hker, hrhs⟩ := expanderModQDual_spec q n (by omega) r
  obtain ⟨hcard_le, hcard_mod⟩ := card_bgipPt_spec q n hn8 r
  have hcard_le_N : Fintype.card (BGIPPt q n r) ≤ N := by
    have hmul : 35 * q ^ 2 * n ≤ N := Nat.mul_div_le N (35 * q ^ 2)
    have h34 : 34 * q ^ 2 * n ≤ 35 * q ^ 2 * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_right (q ^ 2) (by decide))
    omega
  -- Embed `BGIPPt q n r ↪ Fin N`:
  let embPt : BGIPPt q n r ↪ Fin N :=
    (Fintype.equivFin (BGIPPt q n r)).toEmbedding.trans (Fin.castLEEmb hcard_le_N)
  -- Remaining dummy points `Fin N \ range(embPt)` have cardinality divisible by `q`:
  let ptImg : Finset (Fin N) := Finset.univ.image embPt
  let dummyPts : Finset (Fin N) := Finset.univ \ ptImg
  have hdummy_dvd : q ∣ dummyPts.card := by
    have hcard_d : dummyPts.card = N - Fintype.card (BGIPPt q n r) := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_image_of_injective _ embPt.injective, Finset.card_univ]
    rw [hcard_d]
    refine (ZMod.natCast_eq_zero_iff _ q).mp ?_
    rw [Nat.cast_sub hcard_le_N, hcard_mod, sub_self]
  let dummyBlocks : Finset (Finset (Fin N)) := partitionIntoQBlocks q dummyPts
  -- Primitive `q`-th root of unity in `K_alg := AlgebraicClosure F`:
  let K_alg := AlgebraicClosure F
  obtain ⟨ω, hω, hω1⟩ := exists_qth_root_of_unity_field hqPrime hqF
  have hqK : (q : K_alg) ≠ 0 := by
    intro h0; exact hqF ((RingHom.injective (algebraMap F K_alg)) (by simpa using h0))
  -- Define cross-edges `H(i, j, hM, k, t)` for `t : ZMod q` with `t ≠ 0`:
  let crossSet (i : Fin (2 * n)) (j : Fin n) (hM : M i j = true)
      (k : Fin (u i).val) (t : ZMod q) : Finset (Fin N) :=
    ((Finset.univ : Finset (Fin (q - 1))).filter (fun a => a.val < t.val)).image
        (fun a => embPt (.rowPort i j hM k a)) ∪
    ((Finset.univ : Finset (Fin (q - 1))).filter (fun b' => b'.val < q - t.val)).image
        (fun b' => embPt (.colPort i j hM k b'))
  -- Unmatched points in column cloud `V_j` at value `t : ZMod q`:
  let colUnmatched (j : Fin n) (t : ZMod q) : Finset (Fin N) :=
    (Finset.univ.filter fun p : BGIPPt q n r =>
      match p with
      | .colPort _ j' _ _ b' => j' = j ∧ (t = 0 ∨ q - t.val ≤ b'.val)
      | _ => False).image embPt
  have hcol_dvd : ∀ (j : Fin n) (t : ZMod q), q ∣ (colUnmatched j t).card := by
    intro j t
    rw [Finset.card_image_of_injective _ embPt.injective]
    -- Bijection with `(Σ (i : Fin (2 * n)) (_ : PLift (M i j = true)), Fin (u i).val) × {b' : Fin (q - 1) | ...}`
    let A := Σ (i : Fin (2 * n)) (_ : PLift (M i j = true)), Fin (u i).val
    let B := { b' : Fin (q - 1) // t = 0 ∨ q - t.val ≤ b'.val }
    have hcard_prod : (Finset.univ.filter fun p : BGIPPt q n r =>
        match p with
        | .colPort _ j' _ _ b' => j' = j ∧ (t = 0 ∨ q - t.val ≤ b'.val)
        | _ => False).card = Fintype.card A * Fintype.card B := by
      rw [← Fintype.card_prod]
      have hsub : (Finset.univ.filter fun p : BGIPPt q n r =>
          match p with
          | .colPort _ j' _ _ b' => j' = j ∧ (t = 0 ∨ q - t.val ≤ b'.val)
          | _ => False).card =
          Fintype.card { p : BGIPPt q n r //
            match p with
            | .colPort _ j' _ _ b' => j' = j ∧ (t = 0 ∨ q - t.val ≤ b'.val)
            | _ => False } := by
        rw [Fintype.card_subtype]
      rw [hsub]
      refine Fintype.card_congr
        { toFun := fun ⟨p, hp⟩ =>
            match p, hp with
            | .colPort i j' hM k b', ⟨hj', hb'⟩ =>
                (⟨i, ⟨hj' ▸ hM⟩, k⟩, ⟨b', hb'⟩)
          invFun := fun (⟨i, ⟨hM⟩, k⟩, ⟨b', hb'⟩) =>
            ⟨.colPort i j hM k b', ⟨rfl, hb'⟩⟩
          left_inv := fun ⟨p, hp⟩ => by
            cases p with
            | rowPort _ _ _ _ _ => cases hp
            | rowCharge _ _ => cases hp
            | colPort i j' hM k b' =>
                rcases hp with ⟨rfl, _⟩; rfl
          right_inv := fun (⟨_, ⟨_⟩, _⟩, ⟨_, _⟩) => rfl }
    rw [hcard_prod]
    refine dvd_mul_of_dvd_left ?_ _
    refine (ZMod.natCast_eq_zero_iff _ q).mp ?_
    have hA_card : Fintype.card A = ∑ i : Fin (2 * n), if M i j = true then (u i).val else 0 := by
      dsimp only [A]
      rw [Fintype.card_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.card_sigma]
      by_cases hM : M i j = true
      · have : Unique (PLift (M i j = true)) := ⟨⟨⟨hM⟩⟩, fun ⟨_⟩ => rfl⟩
        simp [hM]
      · have : IsEmpty (PLift (M i j = true)) := ⟨fun ⟨h⟩ => hM h⟩
        simp [hM]
    rw [hA_card]
    push_cast
    have hrew : (∑ i : Fin (2 * n), if M i j = true then ((u i).val : ZMod q) else 0) = zmodMatT M u j := by
      dsimp only [zmodMatT]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases M i j <;> simp [ZMod.natCast_zmod_val]
    rw [hrew]
    exact congrFun hker j
  -- Local assignment type at row `i`: `α : Fin n → ZMod q` (we restrict to `rowSupport M i` via indicator!)
  -- Even cleaner: `LocalAssign i := Fin (rowSupport M i).length → ZMod q`!
  let LocalAssign (i : Fin (2 * n)) := Fin (rowSupport M i).length → ZMod q
  let rowIndexOf (i : Fin (2 * n)) (j : Fin n) (hM : M i j = true) : Fin (rowSupport M i).length :=
    have hj_mem : j ∈ rowSupport M i := by simp [rowSupport, List.mem_filter, List.mem_finRange, hM]
    ⟨(rowSupport M i).idxOf j, List.idxOf_lt_length_iff.mpr hj_mem⟩
  have hrowIndexOf_get : ∀ (i : Fin (2 * n)) (j : Fin n) (hM : M i j = true),
      (rowSupport M i).get (rowIndexOf i j hM) = j := fun i j hM => by
    dsimp only [rowIndexOf]
    rw [List.get_eq_getElem]
    exact List.getElem_idxOf _
  let localSat (i : Fin (2 * n)) (α : LocalAssign i) : Prop :=
    (∑ idx : Fin (rowSupport M i).length, α idx) = b i
  -- Unmatched points in row cloud `R_i` under local assignment `α`:
  let rowUnmatchedPred (i : Fin (2 * n)) (α : LocalAssign i) : BGIPPt q n r → Prop
    | .rowCharge i' _ => i' = i
    | .rowPort i' j hM _ a => ∃ h : i' = i, (α (rowIndexOf i j (h ▸ hM))).val ≤ a.val
    | .colPort _ _ _ _ _ => False
  let rowUnmatched' (i : Fin (2 * n)) (α : LocalAssign i) : Finset (Fin N) :=
    (Finset.univ.filter (rowUnmatchedPred i α)).image embPt
  have hrow_dvd : ∀ (i : Fin (2 * n)) (α : LocalAssign i), localSat i α → q ∣ (rowUnmatched' i α).card := by
    intro i α hsat
    rw [Finset.card_image_of_injective _ embPt.injective]
    let A1 := Σ (j : Fin n) (_ : PLift (M i j = true)),
      Fin (u i).val × { a : Fin (q - 1) // ∃ hM : M i j = true, (α (rowIndexOf i j hM)).val ≤ a.val }
    let A2 := Fin (bgipRowChargeCount q n r i)
    let filtSet := { p : BGIPPt q n r // rowUnmatchedPred i α p }
    let toF : filtSet → A1 ⊕ A2 := fun ⟨p, hp⟩ =>
      match p, hp with
      | .rowCharge i' c, hp =>
          let hi' : i' = i := hp
          Sum.inr (c.cast (congrArg (bgipRowChargeCount q n r) hi'))
      | .rowPort i' j hM k a, hp =>
          let hi' : i' = i := hp.choose
          let hM' : M i j = true := by rw [← hi']; exact hM
          let k' : Fin (u i).val := k.cast (congrArg (fun x => (u x).val) hi')
          let hle : (α (rowIndexOf i j hM')).val ≤ a.val := hp.choose_spec
          Sum.inl ⟨j, ⟨hM'⟩, (k', ⟨a, ⟨hM', hle⟩⟩)⟩
      | .colPort _ _ _ _ _, hp => False.elim hp
    let invF : A1 ⊕ A2 → filtSet := fun s =>
      match s with
      | Sum.inr c => ⟨.rowCharge i c, rfl⟩
      | Sum.inl p => ⟨.rowPort i p.1 p.2.1.down p.2.2.1 p.2.2.2.1, ⟨rfl, p.2.2.2.2.choose_spec⟩⟩
    let equivA : filtSet ≃ A1 ⊕ A2 :=
      { toFun := toF
        invFun := invF
        left_inv := fun ⟨p, hp⟩ => by
          cases p with
          | rowCharge i' c =>
              have hi' : i' = i := hp
              dsimp only [toF, invF]; cases hi'; rfl
          | rowPort i' j hM k a =>
              obtain ⟨hi', _⟩ := hp
              dsimp only [toF, invF]; cases hi'; rfl
          | colPort _ _ _ _ _ => exact False.elim hp
        right_inv := fun x => by
          rcases x with ⟨j, ⟨hM⟩, ⟨k, ⟨a, ha⟩⟩⟩ | c
          · dsimp only [toF, invF]
            exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq
              (Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext rfl) (Subtype.ext rfl))))))
          · dsimp only [toF, invF]
            exact congrArg Sum.inr (Fin.ext rfl) }
    have hcard_eq : (Finset.univ.filter (rowUnmatchedPred i α)).card = Fintype.card A1 + Fintype.card A2 := by
      have h1 : (Finset.univ.filter (rowUnmatchedPred i α)).card = Fintype.card filtSet :=
        (Fintype.card_subtype (rowUnmatchedPred i α)).symm
      rw [h1, Fintype.card_congr equivA, Fintype.card_sum]
    rw [hcard_eq]
    refine (ZMod.natCast_eq_zero_iff _ q).mp ?_
    have hnd := (List.nodup_finRange n).filter (fun j => M i j)
    have hA1 : Fintype.card A1 =
        ∑ idx : Fin (rowSupport M i).length, (u i).val * (q - 1 - (α idx).val) := by
      have h1 : Fintype.card A1 = ∑ j : Fin n,
          if hM : M i j = true then (u i).val * (q - 1 - (α (rowIndexOf i j hM)).val) else 0 := by
        dsimp only [A1]
        rw [Fintype.card_sigma]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.card_sigma]
        by_cases hM : M i j = true
        · split_ifs
          have : Unique (PLift (M i j = true)) := ⟨⟨⟨hM⟩⟩, fun ⟨_⟩ => rfl⟩
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul,
            Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype]
          congr 1
          have hcard_f : (Finset.univ.filter fun a : Fin (q - 1) =>
              ∃ hM' : M i j = true, (α (rowIndexOf i j hM')).val ≤ a.val).card =
              q - 1 - (α (rowIndexOf i j hM)).val := by
            have hbij : (Finset.univ.filter fun a : Fin (q - 1) =>
                ∃ hM' : M i j = true, (α (rowIndexOf i j hM')).val ≤ a.val).card =
                (Finset.Ico (α (rowIndexOf i j hM)).val (q - 1)).card := by
              refine Finset.card_bij (fun a _ => a.val)
                (fun a ha => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp ha).2.choose_spec, a.isLt⟩)
                (fun _ _ _ _ h => Fin.ext h)
                (fun x hx => ⟨⟨x, (Finset.mem_Ico.mp hx).2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hM, (Finset.mem_Ico.mp hx).1⟩⟩, rfl⟩)
            rw [hbij, Nat.card_Ico]
          exact hcard_f
        · split_ifs
          have : IsEmpty (PLift (M i j = true)) := ⟨fun ⟨h⟩ => hM h⟩
          simp
      have hite : (∑ j : Fin n, if hM : M i j = true then
          (u i).val * (q - 1 - (α (rowIndexOf i j hM)).val) else 0) =
          ∑ j ∈ Finset.univ.filter (fun j => M i j = true),
            if hM : M i j = true then (u i).val * (q - 1 - (α (rowIndexOf i j hM)).val) else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hM : M i j = true <;> split_ifs <;> rfl
      rw [h1, hite]
      refine Finset.sum_bij (fun j hj => rowIndexOf i j (Finset.mem_filter.mp hj).2)
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ heq => by
          have hm1 : M i j₁ = true := (Finset.mem_filter.mp hj₁).2
          have hm2 : M i j₂ = true := (Finset.mem_filter.mp hj₂).2
          have hg := congrArg (rowSupport M i).get heq
          rwa [hrowIndexOf_get i j₁ hm1, hrowIndexOf_get i j₂ hm2] at hg)
        (fun idx _ => by
          have hm : M i ((rowSupport M i).get idx) = true := by
            have := List.get_mem (rowSupport M i) idx
            simpa [rowSupport, List.mem_filter, List.mem_finRange] using this
          refine ⟨(rowSupport M i).get idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, ?_⟩
          exact (List.Nodup.get_inj_iff hnd).mp (hrowIndexOf_get i _ hm))
        (fun j hj => by have hm := (Finset.mem_filter.mp hj).2; split_ifs; rfl)
    rw [hA1, Fintype.card_fin]
    have hterm_mod : ∀ idx : Fin (rowSupport M i).length,
        (((u i).val * (q - 1 - (α idx).val) : Nat) : ZMod q) = u i * (-1 - α idx) := by
      intro idx
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
      congr 1
      have hlt : (α idx).val ≤ q - 1 := Nat.le_sub_one_of_lt (ZMod.val_lt (α idx))
      rw [Nat.cast_sub hlt, ZMod.natCast_zmod_val]
      have hq1 : ((q - 1 : Nat) : ZMod q) = -1 := by
        have hsub : (q - 1 : Nat) + 1 = q := by omega
        have hcast : ((q - 1 : Nat) : ZMod q) + 1 = (q : ZMod q) := by
          calc ((q - 1 : Nat) : ZMod q) + 1 = ((q - 1 + 1 : Nat) : ZMod q) := by push_cast; rfl
            _ = (q : ZMod q) := by rw [hsub]
        rw [ZMod.natCast_self] at hcast; linear_combination hcast
      rw [hq1]
    rw [Nat.cast_add, Nat.cast_sum]
    simp_rw [hterm_mod, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg_one]
    dsimp only [bgipRowChargeCount]
    rw [ZMod.natCast_zmod_val, hsat]
    ring
  -- Row local indicator `Ind_i(α) = ∏_{idx} modQIdemp ω (rowSupport M i).get idx (α idx)`:
  let rowInd (i : Fin (2 * n)) (α : LocalAssign i) : ZModGroupAlg K_alg q n :=
    ∏ idx : Fin (rowSupport M i).length, modQIdemp ω ((rowSupport M i).get idx) (α idx)
  have hrowInd_wt : ∀ (i : Fin (2 * n)) (α : LocalAssign i),
      ZModGroupAlg.algSupportWtLe 8 (rowInd i α) := by
    intro i α
    have hprod : ∀ (S : Finset (Fin (rowSupport M i).length)),
        ZModGroupAlg.algSupportWtLe S.card
          (∏ idx ∈ S, modQIdemp ω ((rowSupport M i).get idx) (α idx)) := by
      intro S; induction S using Finset.induction with
      | empty => rw [Finset.card_empty, Finset.prod_empty]; exact ZModGroupAlg.algSupportWtLe_one 0
      | @insert x T hx ih =>
          rw [Finset.card_insert_of_notMem hx, Finset.prod_insert hx, Nat.add_comm]
          exact ZModGroupAlg.algSupportWtLe_mul (modQIdemp_wt_le_one ω _ _) ih
    have hle8 : (Finset.univ : Finset (Fin (rowSupport M i).length)).card ≤ 8 := by
      rw [Finset.card_univ, Fintype.card_fin]; exact hwt8 i
    exact ZModGroupAlg.algSupportWtLe_mono hle8 (hprod Finset.univ)
  have hrowInd_mul : ∀ (i : Fin (2 * n)) (α β : LocalAssign i),
      rowInd i α * rowInd i β = if α = β then rowInd i α else 0 := by
    intro i α β
    dsimp only [rowInd]
    rw [← Finset.prod_mul_distrib]
    have hterm : ∀ idx : Fin (rowSupport M i).length,
        modQIdemp ω ((rowSupport M i).get idx) (α idx) *
          modQIdemp ω ((rowSupport M i).get idx) (β idx) =
        if α idx = β idx then modQIdemp ω ((rowSupport M i).get idx) (α idx) else 0 :=
      fun idx => modQIdemp_mul hω hω1 hqK _ _ _
    simp_rw [hterm]
    by_cases heq : α = β
    · subst heq; simp
    · simp only [heq, ↓reduceIte]
      have hex : ∃ idx, α idx ≠ β idx := by
        by_contra hall; push Not at hall; exact heq (funext hall)
      obtain ⟨idx₀, hne₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ idx₀) (by simp only [hne₀, ↓reduceIte])
  have hrowInd_sum : ∀ (i : Fin (2 * n)), (∑ α : LocalAssign i, rowInd i α) = 1 := by
    intro i
    dsimp only [rowInd]
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun idx _ => modQIdemp_sum_eq_one hω hω1 hqK _
  have hrowInd_proj : ∀ (i : Fin (2 * n)) (j : Fin n) (hM : M i j = true) (t : ZMod q),
      modQIdemp ω j t = ∑ α : LocalAssign i, if α (rowIndexOf i j hM) = t then rowInd i α else 0 := by
    intro i j hM t
    let idx₀ := rowIndexOf i j hM
    have hget₀ : (rowSupport M i).get idx₀ = j := hrowIndexOf_get i j hM
    have h1 : modQIdemp ω j t = modQIdemp ω j t * (∑ α : LocalAssign i, rowInd i α) := by
      rw [hrowInd_sum i, mul_one]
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
  -- Core eigen-vanishing: for every `α : LocalAssign i` with `¬ localSat i α`, `cosetROp (rowInd i α) = 0`!
  let K_par := (n / 604) / 3
  have hK1 : 1 ≤ K_par := by dsimp only [K_par]; omega
  have h3K : 3 * K_par ≤ n / 604 := Nat.mul_div_le (n / 604) 3
  have hK17 : 17 ≤ K_par := by dsimp only [K_par]; omega
  have hrowInd_unsat_R0 : ∀ (i : Fin (2 * n)) (α : LocalAssign i),
      ¬ localSat i α → cosetROp M b (rootPow ω) K_par (rowInd i α) = 0 := by
    intro i α hnsat
    -- `basis (rowZModVec M i 1) * rowInd i α = ω^{∑ α} • rowInd i α`:
    have heig : ZModGroupAlg.basis (rowZModVec M i (1 : ZMod q)) * rowInd i α =
        rootPow ω (∑ idx : Fin (rowSupport M i).length, α idx) • rowInd i α := by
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
            · exact absurd (hrowIndexOf_get i j hM).symm h
          · intro idx _ hne
            have hj_ne : j ≠ (rowSupport M i).get idx := fun heq => by
              apply hne
              exact (List.Nodup.get_inj_iff hnd).mp (heq.symm.trans (hrowIndexOf_get i j hM).symm)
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
            exact hM (by simpa [rowSupport, List.mem_filter, List.mem_finRange] using hm)
          dsimp only [zmodUnitVec]
          split_ifs with h
          · exact absurd h hj_ne
          · rfl
      rw [hvec_eq]
      have hprod_basis : ∀ (S : Finset (Fin (rowSupport M i).length)),
          (ZModGroupAlg.basis (∑ idx ∈ S, zmodUnitVec ((rowSupport M i).get idx) 1) :
            ZModGroupAlg K_alg q n) *
            (∏ idx ∈ S, modQIdemp ω ((rowSupport M i).get idx) (α idx)) =
          rootPow ω (∑ idx ∈ S, α idx) •
            (∏ idx ∈ S, modQIdemp ω ((rowSupport M i).get idx) (α idx)) := by
        intro S; induction S using Finset.induction with
        | empty => simp [ZModGroupAlg.basis_zero, rootPow_zero]
        | @insert x T hx ih =>
            rw [Finset.sum_insert hx, ← ZModGroupAlg.basis_mul_basis, Finset.prod_insert hx,
              Finset.sum_insert hx, rootPow_add hω]
            calc (ZModGroupAlg.basis (zmodUnitVec ((rowSupport M i).get x) 1) *
                    ZModGroupAlg.basis (∑ idx ∈ T, zmodUnitVec ((rowSupport M i).get idx) 1)) *
                  (modQIdemp ω ((rowSupport M i).get x) (α x) *
                    ∏ idx ∈ T, modQIdemp ω ((rowSupport M i).get idx) (α idx))
                = (ZModGroupAlg.basis (zmodUnitVec ((rowSupport M i).get x) 1) *
                    modQIdemp ω ((rowSupport M i).get x) (α x)) *
                  (ZModGroupAlg.basis (∑ idx ∈ T, zmodUnitVec ((rowSupport M i).get idx) 1) *
                    ∏ idx ∈ T, modQIdemp ω ((rowSupport M i).get idx) (α idx)) := by ring
              _ = (rootPow ω (1 * α x) • modQIdemp ω ((rowSupport M i).get x) (α x)) *
                  (rootPow ω (∑ idx ∈ T, α idx) •
                    ∏ idx ∈ T, modQIdemp ω ((rowSupport M i).get idx) (α idx)) := by
                  rw [basis_unitVec_mul_modQIdemp hω, ih]
              _ = (rootPow ω (α x) * rootPow ω (∑ idx ∈ T, α idx)) •
                  (modQIdemp ω ((rowSupport M i).get x) (α x) *
                    ∏ idx ∈ T, modQIdemp ω ((rowSupport M i).get idx) (α idx)) := by
                  rw [one_mul, ZModGroupAlg.smul_mul_assoc_alg, ZModGroupAlg.mul_smul_comm_alg, smul_smul]
      exact hprod_basis Finset.univ
    have hshift := cosetROp_row_shift M hexp hwt8 b (rootPow_add hω) hK1 h3K
      (by omega : 8 + 8 < K_par) i 1 (hrowInd_wt i α)
    rw [heig, cosetROp_smul, one_mul] at hshift
    have hdiff : (rootPow ω (∑ idx : Fin (rowSupport M i).length, α idx) - rootPow ω (b i)) •
        cosetROp M b (rootPow ω) K_par (rowInd i α) = 0 := by
      rw [sub_smul, hshift, sub_self]
    have hne_c : rootPow ω (∑ idx : Fin (rowSupport M i).length, α idx) - rootPow ω (b i) ≠ 0 :=
      sub_ne_zero.mpr (rootPow_ne_of_ne hω hω1 hnsat)
    exact (smul_eq_zero.mp hdiff).resolve_left hne_c
  -- Now define the unified generator map `gen : Fin (combLists q N).length → ZModGroupAlg K_alg q n`:
  -- For any `q`-subset `S = combEdgeSet q N e`, `gen e` is the sum of:
  --   (1) dummy block contribution: `if S ∈ dummyBlocks then 1 else 0`,
  --   (2) cross-edge contribution: `∑_{i,j,hM,k,t≠0 : crossSet = S} modQIdemp ω j t`,
  --   (3) column-internal contribution: `∑_{j, t : S ∈ partitionIntoQBlocks q (colUnmatched j t)} modQIdemp ω j t`,
  --   (4) row-internal contribution: `∑_{i, α sat : S ∈ partitionIntoQBlocks q (rowUnmatched' i α)} rowInd i α`.
  -- Notice these 4 families of `q`-subsets are PAIRWISE DISJOINT!
  let colBlocks (j : Fin n) (t : ZMod q) : Finset (Finset (Fin N)) :=
    partitionIntoQBlocks q (colUnmatched j t)
  let rowBlocks (i : Fin (2 * n)) (α : LocalAssign i) : Finset (Finset (Fin N)) :=
    partitionIntoQBlocks q (rowUnmatched' i α)
  let dummyGen (S : Finset (Fin N)) : ZModGroupAlg K_alg q n :=
    if S ∈ dummyBlocks then 1 else 0
  let crossGen (S : Finset (Fin N)) : ZModGroupAlg K_alg q n :=
    ∑ i : Fin (2 * n), ∑ j : Fin n,
      if hM : M i j = true then
        ∑ k : Fin (u i).val, ∑ t : ZMod q,
          if t ≠ 0 ∧ crossSet i j hM k t = S then modQIdemp ω j t else 0
      else 0
  let colGen (S : Finset (Fin N)) : ZModGroupAlg K_alg q n :=
    ∑ j : Fin n, ∑ t : ZMod q, if S ∈ colBlocks j t then modQIdemp ω j t else 0
  let rowGen (S : Finset (Fin N)) : ZModGroupAlg K_alg q n :=
    ∑ i : Fin (2 * n), ∑ α : LocalAssign i,
      if localSat i α ∧ S ∈ rowBlocks i α then rowInd i α else 0
  let genSet (S : Finset (Fin N)) : ZModGroupAlg K_alg q n :=
    dummyGen S + crossGen S + colGen S + rowGen S
  let gen : Fin (combLists q N).length → ZModGroupAlg K_alg q n :=
    fun e => genSet (combEdgeSet q N e)
  -- Helper: classify every `q`-subset `S` by which of the 4 families it can belong to!
  have hdummy_sub : ∀ S ∈ dummyBlocks, ∀ x ∈ S, x ∈ dummyPts :=
    fun S hS _ hx => (partitionIntoQBlocks_spec hq0 dummyPts hdummy_dvd).2.1 S hS hx
  have hcross_pts : ∀ i j hM k t, t ≠ 0 →
      (∃ x ∈ crossSet i j hM k t, ∃ a, x = embPt (.rowPort i j hM k a)) ∧
      (∃ y ∈ crossSet i j hM k t, ∃ b', y = embPt (.colPort i j hM k b')) := by
    intro i j hM k t ht
    have ht_pos : 0 < t.val := Nat.pos_of_ne_zero (fun h0 => ht ((ZMod.val_eq_zero t).mp h0))
    have ht_lt : t.val < q := ZMod.val_lt t
    have hq_sub_pos : 0 < q - t.val := by omega
    refine ⟨⟨embPt (.rowPort i j hM k ⟨0, by omega⟩), ?_, ⟨0, by omega⟩, rfl⟩,
      ⟨embPt (.colPort i j hM k ⟨0, by omega⟩), ?_, ⟨0, by omega⟩, rfl⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_pos⟩, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_sub_pos⟩, rfl⟩)
  have hcol_sub : ∀ j t S, S ∈ colBlocks j t → ∀ x ∈ S,
      ∃ i hM k b', x = embPt (.colPort i j hM k b') ∧ (t = 0 ∨ q - t.val ≤ b'.val) := by
    intro j t S hS x hx
    have hxm := (partitionIntoQBlocks_spec hq0 _ (hcol_dvd j t)).2.1 S hS hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxm
    have hpf := (Finset.mem_filter.mp hp).2
    cases p with
    | rowPort _ _ _ _ _ => cases hpf
    | rowCharge _ _ => cases hpf
    | colPort i j' hM k b' =>
        rcases hpf with ⟨rfl, hb'⟩
        exact ⟨i, hM, k, b', rfl, hb'⟩
  have hrow_sub : ∀ i α, localSat i α → ∀ S ∈ rowBlocks i α, ∀ x ∈ S,
      (∃ c, x = embPt (.rowCharge i c)) ∨
      (∃ j hM k a, x = embPt (.rowPort i j hM k a) ∧ (α (rowIndexOf i j hM)).val ≤ a.val) := by
    intro i α hsat S hS x hx
    have hxm := (partitionIntoQBlocks_spec hq0 _ (hrow_dvd i α hsat)).2.1 S hS hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxm
    have hpf := (Finset.mem_filter.mp hp).2
    cases p with
    | rowCharge i' c =>
        dsimp only [rowUnmatchedPred] at hpf; subst hpf; exact Or.inl ⟨c, rfl⟩
    | rowPort i' j hM k a =>
        rcases hpf with ⟨rfl, ha⟩; exact Or.inr ⟨j, hM, k, a, rfl, ha⟩
    | colPort _ _ _ _ _ => cases hpf
  -- Crucial simplification: for ANY nonempty `q`-set `S` (`S.card = q`), AT MOST ONE of the 4 terms
  -- (`dummyGen`, `crossGen`, `colGen`, `rowGen`) is nonzero, AND at most ONE `(i, j, k, t)` / `j` / `i` matches!
  have hcross_unique : ∀ {i₁ i₂ j₁ j₂ hM₁ hM₂ k₁ k₂ t₁ t₂},
      t₁ ≠ 0 → t₂ ≠ 0 → crossSet i₁ j₁ hM₁ k₁ t₁ = crossSet i₂ j₂ hM₂ k₂ t₂ →
      i₁ = i₂ ∧ j₁ = j₂ ∧ k₁.val = k₂.val ∧ t₁ = t₂ := by
    intro i₁ i₂ j₁ j₂ hM₁ hM₂ k₁ k₂ t₁ t₂ ht₁ ht₂ heq
    obtain ⟨⟨x, hx, a, rfl⟩, _⟩ := hcross_pts i₁ j₁ hM₁ k₁ t₁ ht₁
    rw [heq] at hx
    have hijk : i₁ = i₂ ∧ j₁ = j₂ ∧ k₁.val = k₂.val := by
      rcases Finset.mem_union.mp hx with h1 | h2
      · obtain ⟨a', _, ha'⟩ := Finset.mem_image.mp h1
        have hp := embPt.injective ha'
        injection hp with hi hj hk _
        subst hi; subst hj; exact ⟨rfl, rfl, by cases hk; rfl⟩
      · obtain ⟨b', _, hb'⟩ := Finset.mem_image.mp h2
        have hp := embPt.injective hb'; cases hp
    rcases hijk with ⟨rfl, rfl, hk_val⟩
    have hk_eq : k₁ = k₂ := Fin.ext hk_val
    subst hk_eq
    refine ⟨rfl, rfl, rfl, ?_⟩
    -- Compare counts of `rowPort` elements in `crossSet`: equals `t.val`!
    have hcnt : ∀ t : ZMod q,
        ((crossSet i₁ j₁ hM₁ k₁ t).filter fun x => ∃ a, x = embPt (.rowPort i₁ j₁ hM₁ k₁ a)).card = t.val := by
      intro t
      have hfilt : (crossSet i₁ j₁ hM₁ k₁ t).filter (fun x => ∃ a, x = embPt (.rowPort i₁ j₁ hM₁ k₁ a)) =
          ((Finset.univ : Finset (Fin (q - 1))).filter (fun a => a.val < t.val)).image
            (fun a => embPt (.rowPort i₁ j₁ hM₁ k₁ a)) := by
        ext x
        simp only [Finset.mem_filter, crossSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩ | ⟨b', _, rfl⟩, ⟨a', ha'⟩⟩
          · exact ⟨a, ha, rfl⟩
          · exfalso; have := embPt.injective ha'; cases this
        · rintro ⟨a, ha, rfl⟩
          exact ⟨Or.inl ⟨a, ha, rfl⟩, ⟨a, rfl⟩⟩
      rw [hfilt, Finset.card_image_of_injective _ (fun a₁ a₂ h => by
          have := embPt.injective h; cases this; rfl)]
      have hbij : ((Finset.univ : Finset (Fin (q - 1))).filter fun a => a.val < t.val).card =
          (Finset.range t.val).card := by
        have ht_lt : t.val ≤ q - 1 := Nat.le_sub_one_of_lt (ZMod.val_lt t)
        refine Finset.card_bij (fun a _ => a.val)
          (fun a ha => Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun x hx => ⟨⟨x, lt_of_lt_of_le (Finset.mem_range.mp hx) ht_lt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    have ht_eq : t₁.val = t₂.val := by rw [← hcnt t₁, ← hcnt t₂, heq]
    exact ZMod.val_injective q ht_eq
  -- Helper: classify `genSet S` for any `q`-subset `S` (`S.card = q`):
  have hgen_cases : ∀ S : Finset (Fin N), S.card = q →
      (S ∈ dummyBlocks ∧ genSet S = 1) ∨
      (∃ i j hM k t, t ≠ 0 ∧ crossSet i j hM k t = S ∧ genSet S = modQIdemp ω j t) ∨
      (∃ j, (∃ t, S ∈ colBlocks j t) ∧ genSet S = ∑ t : ZMod q, if S ∈ colBlocks j t then modQIdemp ω j t else 0) ∨
      (∃ i, (∃ α, localSat i α ∧ S ∈ rowBlocks i α) ∧
        genSet S = ∑ α : LocalAssign i, if localSat i α ∧ S ∈ rowBlocks i α then rowInd i α else 0) ∨
      genSet S = 0 := by
    intro S hSq
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    by_cases hdum : S ∈ dummyBlocks
    · left; refine ⟨hdum, ?_⟩
      obtain ⟨x₀, hx₀⟩ := hSne
      have hx₀_d : x₀ ∈ dummyPts := hdummy_sub S hdum x₀ hx₀
      have hnot_img : ∀ p, embPt p ≠ x₀ := fun p hp =>
        (Finset.mem_sdiff.mp hx₀_d).2 (hp ▸ Finset.mem_image_of_mem embPt (Finset.mem_univ p))
      have hcr0 : crossGen S = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hM
        · refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun t _ => ?_
          split_ifs with h
          · exfalso; obtain ⟨⟨y, hy, _, rfl⟩, _⟩ := hcross_pts i j hM k t h.1
            rw [h.2] at hy
            exact (Finset.mem_sdiff.mp (hdummy_sub S hdum _ hy)).2 (Finset.mem_image_of_mem embPt (Finset.mem_univ _))
          · rfl
        · rfl
      have hco0 : colGen S = 0 := by
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun t _ => ?_
        split_ifs with h
        · exfalso; obtain ⟨_, _, _, _, heq, _⟩ := hcol_sub j t S h x₀ hx₀
          exact hnot_img _ heq.symm
        · rfl
      have hro0 : rowGen S = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun α _ => ?_
        split_ifs with h
        · exfalso
          rcases hrow_sub i α h.1 S h.2 x₀ hx₀ with ⟨_, heq⟩ | ⟨_, _, _, _, heq, _⟩
          · exact hnot_img _ heq.symm
          · exact hnot_img _ heq.symm
        · rfl
      simp [genSet, dummyGen, hdum, hcr0, hco0, hro0]
    · by_cases hcr : ∃ i j hM k t, t ≠ 0 ∧ crossSet i j hM k t = S
      · right; left
        obtain ⟨i₀, j₀, hM₀, k₀, t₀, ht₀, hS₀⟩ := hcr
        refine ⟨i₀, j₀, hM₀, k₀, t₀, ht₀, hS₀, ?_⟩
        obtain ⟨⟨xr, hxr, ar, hxr_eq⟩, ⟨xc, hxc, bc, hxc_eq⟩⟩ := hcross_pts i₀ j₀ hM₀ k₀ t₀ ht₀
        rw [hS₀] at hxr hxc
        have hd0 : dummyGen S = 0 := by simp [dummyGen, hdum]
        have hco0 : colGen S = 0 := by
          refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun t _ => ?_
          split_ifs with h
          · exfalso; obtain ⟨_, _, _, _, hcol_eq, _⟩ := hcol_sub j t S h xr hxr
            have := embPt.injective (hxr_eq.symm.trans hcol_eq); cases this
          · rfl
        have hro0 : rowGen S = 0 := by
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun α _ => ?_
          split_ifs with h
          · exfalso
            rcases hrow_sub i α h.1 S h.2 xc hxc with ⟨_, hr_eq⟩ | ⟨_, _, _, _, hr_eq, _⟩
            · have := embPt.injective (hxc_eq.symm.trans hr_eq); cases this
            · have := embPt.injective (hxc_eq.symm.trans hr_eq); cases this
          · rfl
        have hcr_val : crossGen S = modQIdemp ω j₀ t₀ := by
          dsimp only [crossGen]
          rw [Finset.sum_eq_single i₀]
          · rw [Finset.sum_eq_single j₀]
            · simp only [hM₀, ↓reduceDIte]
              rw [Finset.sum_eq_single k₀]
              · rw [Finset.sum_eq_single t₀]
                · simp [ht₀, hS₀]
                · intro t _ hne
                  split_ifs with h
                  · exfalso; exact hne (hcross_unique h.1 ht₀ (h.2.trans hS₀.symm)).2.2.2
                  · rfl
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro k _ hne
                refine Finset.sum_eq_zero fun t _ => ?_
                split_ifs with h
                · exfalso; exact hne (Fin.ext (hcross_unique h.1 ht₀ (h.2.trans hS₀.symm)).2.2.1)
                · rfl
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro j _ hne
              split_ifs with hM
              · refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun t _ => ?_
                split_ifs with h
                · exfalso; exact hne (hcross_unique h.1 ht₀ (h.2.trans hS₀.symm)).2.1
                · rfl
              · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro i _ hne
            refine Finset.sum_eq_zero fun j _ => ?_
            split_ifs with hM
            · refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun t _ => ?_
              split_ifs with h
              · exfalso; exact hne (hcross_unique h.1 ht₀ (h.2.trans hS₀.symm)).1
              · rfl
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
        simp [genSet, hd0, hcr_val, hco0, hro0]
      · have hcr0 : crossGen S = 0 := by
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          split_ifs with hM
          · refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun t _ => ?_
            split_ifs with h
            · exact False.elim (hcr ⟨i, j, hM, k, t, h.1, h.2⟩)
            · rfl
          · rfl
        by_cases hco : ∃ j t, S ∈ colBlocks j t
        · right; right; left
          obtain ⟨j₀, t₀, hS₀⟩ := hco
          obtain ⟨x₀, hx₀⟩ := hSne
          obtain ⟨_, _, _, _, hx₀_eq, _⟩ := hcol_sub j₀ t₀ S hS₀ x₀ hx₀
          have hro0 : rowGen S = 0 := by
            refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun α _ => ?_
            split_ifs with h
            · exfalso
              rcases hrow_sub i α h.1 S h.2 x₀ hx₀ with ⟨_, hr_eq⟩ | ⟨_, _, _, _, hr_eq, _⟩
              · have := embPt.injective (hx₀_eq.symm.trans hr_eq); cases this
              · have := embPt.injective (hx₀_eq.symm.trans hr_eq); cases this
            · rfl
          have hco_val : colGen S = ∑ t : ZMod q, if S ∈ colBlocks j₀ t then modQIdemp ω j₀ t else 0 := by
            dsimp only [colGen]
            rw [Finset.sum_eq_single j₀]
            · intro j _ hne
              refine Finset.sum_eq_zero fun t _ => ?_
              split_ifs with h
              · exfalso
                obtain ⟨_, _, _, _, hx_eq, _⟩ := hcol_sub j t S h x₀ hx₀
                have := embPt.injective (hx_eq.symm.trans hx₀_eq)
                injection this with _ hj_eq
                exact hne hj_eq
              · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          refine ⟨j₀, ⟨t₀, hS₀⟩, ?_⟩
          simp [genSet, dummyGen, hdum, hcr0, hco_val, hro0]
        · have hco0 : colGen S = 0 := by
            refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun t _ => ?_
            split_ifs with h
            · exact False.elim (hco ⟨j, t, h⟩)
            · rfl
          by_cases hro : ∃ i α, localSat i α ∧ S ∈ rowBlocks i α
          · right; right; right; left
            obtain ⟨i₀, α₀, hsat₀, hS₀⟩ := hro
            obtain ⟨x₀, hx₀⟩ := hSne
            have hi₀_of : ∀ i α, localSat i α → S ∈ rowBlocks i α → i = i₀ := by
              intro i α hsat hS
              rcases hrow_sub i α hsat S hS x₀ hx₀ with ⟨_, hx_eq⟩ | ⟨_, _, _, _, hx_eq, _⟩ <;>
              rcases hrow_sub i₀ α₀ hsat₀ S hS₀ x₀ hx₀ with ⟨_, hx0_eq⟩ | ⟨_, _, _, _, hx0_eq, _⟩
              · have := embPt.injective (hx_eq.symm.trans hx0_eq); injection this
              · have := embPt.injective (hx_eq.symm.trans hx0_eq); cases this
              · have := embPt.injective (hx_eq.symm.trans hx0_eq); cases this
              · have := embPt.injective (hx_eq.symm.trans hx0_eq); injection this
            have hro_val : rowGen S = ∑ α : LocalAssign i₀,
                if localSat i₀ α ∧ S ∈ rowBlocks i₀ α then rowInd i₀ α else 0 := by
              dsimp only [rowGen]
              rw [Finset.sum_eq_single i₀]
              · intro i _ hne
                refine Finset.sum_eq_zero fun α _ => ?_
                split_ifs with h
                · exact False.elim (hne (hi₀_of i α h.1 h.2))
                · rfl
              · intro h; exact absurd (Finset.mem_univ _) h
            refine ⟨i₀, ⟨α₀, hsat₀, hS₀⟩, ?_⟩
            simp [genSet, dummyGen, hdum, hcr0, hco0, hro_val]
          · right; right; right; right
            have hro0 : rowGen S = 0 := by
              refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun α _ => ?_
              split_ifs with h
              · exact False.elim (hro ⟨i, α, h.1, h.2⟩)
              · rfl
            simp [genSet, dummyGen, hdum, hcr0, hco0, hro0]
  -- Verify ALL 4 hypotheses of `pc_deg_lb_of_groupAlg_R_wt` & `bikppDesign_of_groupAlg_R_wt` (with `W = 8`):
  have hgen_wt : ∀ e : Fin (combLists q N).length, ZModGroupAlg.algSupportWtLe 8 (gen e) := by
    intro e
    dsimp only [gen]
    rcases hgen_cases (combEdgeSet q N e) (combEdgeSet_card q N e) with
      ⟨_, heq⟩ | ⟨_, j, _, _, t, _, _, heq⟩ | ⟨j, _, heq⟩ | ⟨i, _, heq⟩ | heq
    · rw [heq]; exact ZModGroupAlg.algSupportWtLe_one 8
    · rw [heq]; exact ZModGroupAlg.algSupportWtLe_mono (by decide) (modQIdemp_wt_le_one ω j t)
    · rw [heq]
      have hsum : ∀ (T : Finset (ZMod q)), ZModGroupAlg.algSupportWtLe 8
          (∑ t ∈ T, if combEdgeSet q N e ∈ colBlocks j t then modQIdemp ω j t else 0) := by
        intro T; induction T using Finset.induction with
        | empty => rw [Finset.sum_empty]; exact ZModGroupAlg.algSupportWtLe_zero 8
        | @insert t T' ht ih =>
            rw [Finset.sum_insert ht]
            refine ZModGroupAlg.algSupportWtLe_add ?_ ih
            split_ifs
            · exact ZModGroupAlg.algSupportWtLe_mono (by decide) (modQIdemp_wt_le_one ω j t)
            · exact ZModGroupAlg.algSupportWtLe_zero 8
      exact hsum Finset.univ
    · rw [heq]
      have hsum : ∀ (T : Finset (LocalAssign i)), ZModGroupAlg.algSupportWtLe 8
          (∑ α ∈ T, if localSat i α ∧ combEdgeSet q N e ∈ rowBlocks i α then rowInd i α else 0) := by
        intro T; induction T using Finset.induction with
        | empty => rw [Finset.sum_empty]; exact ZModGroupAlg.algSupportWtLe_zero 8
        | @insert α T' hα ih =>
            rw [Finset.sum_insert hα]
            refine ZModGroupAlg.algSupportWtLe_add ?_ ih
            split_ifs
            · exact hrowInd_wt i α
            · exact ZModGroupAlg.algSupportWtLe_zero 8
      exact hsum Finset.univ
    · rw [heq]; exact ZModGroupAlg.algSupportWtLe_zero 8
  have hgen_idemp : ∀ e : Fin (combLists q N).length, gen e ^ 2 = gen e := by
    intro e
    dsimp only [gen]
    rcases hgen_cases (combEdgeSet q N e) (combEdgeSet_card q N e) with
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
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [heq, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α₁ _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single α₁]
      · split_ifs
        · rw [hrowInd_mul i α₁ α₁]; simp only [↓reduceIte]
        · rw [mul_zero]
      · intro α₂ _ hne
        split_ifs
        · rw [hrowInd_mul i α₁ α₂]; simp only [Ne.symm hne, ↓reduceIte]
        · rw [mul_zero]
        · rw [zero_mul]
        · rw [zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [heq, zero_pow (by decide)]
  -- Overlap vanishing: `gen e₁ * gen e₂ = 0` whenever `e₁ ≠ e₂` share a vertex `v`!
  have hoverlap_zero : ∀ (v : Fin N) (e₁ e₂ : Fin (combLists q N).length),
      e₁ ≠ e₂ → v ∈ combEdgeSet q N e₁ → v ∈ combEdgeSet q N e₂ → gen e₁ * gen e₂ = 0 := by
    intro v e₁ e₂ hne hv1 hv2
    let S₁ := combEdgeSet q N e₁
    let S₂ := combEdgeSet q N e₂
    have hS_ne : S₁ ≠ S₂ := fun h => hne (combEdgeSet_injective q N h)
    change genSet S₁ * genSet S₂ = 0
    -- Helper: if `S₁` and `S₂` are in incompatible families via point `v`, impossible; otherwise orthogonal!
    rcases hgen_cases S₁ (combEdgeSet_card q N e₁) with
      ⟨hd1, h1⟩ | ⟨i₁, j₁, hM₁, k₁, t₁, ht₁, hcr1, h1⟩ | ⟨j₁, ⟨tc1, hco1⟩, h1⟩ | ⟨i₁, ⟨αc1, hsc1, hro1⟩, h1⟩ | h1 <;>
    rcases hgen_cases S₂ (combEdgeSet_card q N e₂) with
      ⟨hd2, h2⟩ | ⟨i₂, j₂, hM₂, k₂, t₂, ht₂, hcr2, h2⟩ | ⟨j₂, ⟨tc2, hco2⟩, h2⟩ | ⟨i₂, ⟨αc2, hsc2, hro2⟩, h2⟩ | h2
    -- Eliminate `genSet = 0` cases first, then handle remaining pairs:
    · -- both dummy:
      exact False.elim (Finset.disjoint_left.mp
        (partitionIntoQBlocks_disjoint hq0 dummyPts hdummy_dvd hd1 hd2 hS_ne) hv1 hv2)
    · -- dummy vs cross:
      exfalso; have hv_d := hdummy_sub S₁ hd1 v hv1
      change v ∈ S₂ at hv2
      rw [← hcr2] at hv2
      rcases Finset.mem_union.mp hv2 with h | h <;>
      · obtain ⟨_, _, hv_eq⟩ := Finset.mem_image.mp h
        exact (Finset.mem_sdiff.mp hv_d).2 (hv_eq ▸ Finset.mem_image_of_mem embPt (Finset.mem_univ _))
    · -- dummy vs col:
      exfalso; have hv_d := hdummy_sub S₁ hd1 v hv1
      obtain ⟨_, _, _, _, hv_eq, _⟩ := hcol_sub j₂ tc2 S₂ hco2 v hv2
      exact (Finset.mem_sdiff.mp hv_d).2 (hv_eq ▸ Finset.mem_image_of_mem embPt (Finset.mem_univ _))
    · -- dummy vs row:
      exfalso; have hv_d := hdummy_sub S₁ hd1 v hv1
      rcases hrow_sub i₂ αc2 hsc2 S₂ hro2 v hv2 with ⟨_, hv_eq⟩ | ⟨_, _, _, _, hv_eq, _⟩ <;>
        exact (Finset.mem_sdiff.mp hv_d).2 (hv_eq ▸ Finset.mem_image_of_mem embPt (Finset.mem_univ _))
    · rw [h2, mul_zero]
    · -- cross vs dummy:
      exfalso; have hv_d := hdummy_sub S₂ hd2 v hv2
      change v ∈ S₁ at hv1
      rw [← hcr1] at hv1
      rcases Finset.mem_union.mp hv1 with h | h <;>
      · obtain ⟨_, _, hv_eq⟩ := Finset.mem_image.mp h
        exact (Finset.mem_sdiff.mp hv_d).2 (hv_eq ▸ Finset.mem_image_of_mem embPt (Finset.mem_univ _))
    · -- cross vs cross:
      change v ∈ S₁ at hv1; change v ∈ S₂ at hv2
      rw [← hcr1] at hv1; rw [← hcr2] at hv2
      have hijk : i₁ = i₂ ∧ j₁ = j₂ ∧ k₁.val = k₂.val := by
        rcases Finset.mem_union.mp hv1 with h1' | h1' <;> rcases Finset.mem_union.mp hv2 with h2' | h2'
        · obtain ⟨a₁, _, ha1⟩ := Finset.mem_image.mp h1'; obtain ⟨a₂, _, ha2⟩ := Finset.mem_image.mp h2'
          have := embPt.injective (ha1.trans ha2.symm); injection this with hi hj hk _
          subst hi; subst hj; exact ⟨rfl, rfl, by cases hk; rfl⟩
        · obtain ⟨_, _, ha1⟩ := Finset.mem_image.mp h1'; obtain ⟨_, _, ha2⟩ := Finset.mem_image.mp h2'
          have := embPt.injective (ha1.trans ha2.symm); cases this
        · obtain ⟨_, _, ha1⟩ := Finset.mem_image.mp h1'; obtain ⟨_, _, ha2⟩ := Finset.mem_image.mp h2'
          have := embPt.injective (ha1.trans ha2.symm); cases this
        · obtain ⟨_, _, ha1⟩ := Finset.mem_image.mp h1'; obtain ⟨_, _, ha2⟩ := Finset.mem_image.mp h2'
          have := embPt.injective (ha1.trans ha2.symm); injection this with hi hj hk _
          subst hi; subst hj; exact ⟨rfl, rfl, by cases hk; rfl⟩
      rcases hijk with ⟨rfl, rfl, hkv⟩
      have hkeq : k₁ = k₂ := Fin.ext hkv; subst hkeq
      have ht_ne : t₁ ≠ t₂ := fun h => hS_ne (hcr1.symm.trans (h ▸ hcr2))
      rw [h1, h2, modQIdemp_mul hω hω1 hqK]; simp only [ht_ne, ↓reduceIte]
    · -- cross vs col:
      rw [h1, h2, Finset.mul_sum]
      refine Finset.sum_eq_zero fun t₂ _ => ?_
      split_ifs with hS2t
      · obtain ⟨i', hM', k', b', hv_eq, hb'⟩ := hcol_sub j₂ t₂ S₂ hS2t v hv2
        change v ∈ S₁ at hv1
        rw [← hcr1] at hv1
        rcases Finset.mem_union.mp hv1 with h1' | h1'
        · exfalso; obtain ⟨_, _, ha1⟩ := Finset.mem_image.mp h1'
          have := embPt.injective (ha1.trans hv_eq); cases this
        · obtain ⟨b₁, hb₁, ha1⟩ := Finset.mem_image.mp h1'
          have hb1_lt : b₁.val < q - t₁.val := (Finset.mem_filter.mp hb₁).2
          have hp := embPt.injective (ha1.trans hv_eq)
          injection hp with _ hj_eq _ hb_eq
          subst hj_eq
          have hb_val : b₁.val = b'.val := congrArg Fin.val hb_eq
          have ht_ne : t₁ ≠ t₂ := by
            intro heq; subst heq
            rcases hb' with h0 | hge
            · exact ht₁ h0
            · omega
          rw [modQIdemp_mul hω hω1 hqK]; simp only [ht_ne, ↓reduceIte]
      · rw [mul_zero]
    · -- cross vs row:
      rw [h1, h2, Finset.mul_sum]
      refine Finset.sum_eq_zero fun α₂ _ => ?_
      split_ifs with hS2α
      · rcases hrow_sub i₂ α₂ hS2α.1 S₂ hS2α.2 v hv2 with ⟨_, hv_eq⟩ | ⟨j', hM', k', a', hv_eq, ha'⟩
        · exfalso; change v ∈ S₁ at hv1; rw [← hcr1] at hv1
          rcases Finset.mem_union.mp hv1 with h1' | h1' <;>
          · obtain ⟨_, _, ha1⟩ := Finset.mem_image.mp h1'
            have := embPt.injective (ha1.trans hv_eq); cases this
        · change v ∈ S₁ at hv1; rw [← hcr1] at hv1
          rcases Finset.mem_union.mp hv1 with h1' | h1'
          · obtain ⟨a₁, ha₁, ha1⟩ := Finset.mem_image.mp h1'
            have ha1_lt : a₁.val < t₁.val := (Finset.mem_filter.mp ha₁).2
            have hp := embPt.injective (ha1.trans hv_eq)
            injection hp with hi_eq hj_eq _ ha_eq
            subst hi_eq; subst hj_eq
            have ha_val : a₁.val = a'.val := congrArg Fin.val ha_eq
            have ht_ne : t₁ ≠ α₂ (rowIndexOf i₁ j₁ hM₁) := by
              intro heq; rw [← heq] at ha'; omega
            -- Multiply `modQIdemp ω j₁ t₁` with `rowInd i₁ α₂`:
            dsimp only [rowInd]
            let idx₀ := rowIndexOf i₁ j₁ hM₁
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx₀), ← mul_assoc,
              hrowIndexOf_get i₁ j₁ hM₁, modQIdemp_mul hω hω1 hqK]
            split_ifs with heq
            · exact absurd heq ht_ne
            · rw [zero_mul]
          · exfalso; obtain ⟨_, _, ha1⟩ := Finset.mem_image.mp h1'
            have := embPt.injective (ha1.trans hv_eq); cases this
      · rw [mul_zero]
    · rw [h2, mul_zero]
    · -- col vs dummy:
      exfalso; have hv_d := hdummy_sub S₂ hd2 v hv2
      obtain ⟨_, _, _, _, hv_eq, _⟩ := hcol_sub j₁ tc1 S₁ hco1 v hv1
      exact (Finset.mem_sdiff.mp hv_d).2 (hv_eq ▸ Finset.mem_image_of_mem embPt (Finset.mem_univ _))
    · -- col vs cross:
      rw [h1, h2, Finset.sum_mul]
      refine Finset.sum_eq_zero fun t₁ _ => ?_
      split_ifs with hS1t
      · obtain ⟨i', hM', k', b', hv_eq, hb'⟩ := hcol_sub j₁ t₁ S₁ hS1t v hv1
        change v ∈ S₂ at hv2
        rw [← hcr2] at hv2
        rcases Finset.mem_union.mp hv2 with h2' | h2'
        · exfalso; obtain ⟨_, _, ha2⟩ := Finset.mem_image.mp h2'
          have := embPt.injective (ha2.trans hv_eq); cases this
        · obtain ⟨b₂, hb₂, ha2⟩ := Finset.mem_image.mp h2'
          have hb2_lt : b₂.val < q - t₂.val := (Finset.mem_filter.mp hb₂).2
          have hp := embPt.injective (ha2.trans hv_eq)
          injection hp with _ hj_eq _ hb_eq
          subst hj_eq
          have hb_val : b₂.val = b'.val := congrArg Fin.val hb_eq
          have ht_ne : t₁ ≠ t₂ := by
            intro heq; subst heq
            rcases hb' with h0 | hge
            · exact ht₂ h0
            · omega
          rw [modQIdemp_mul hω hω1 hqK]; simp only [ht_ne, ↓reduceIte]
      · rw [zero_mul]
    · -- col vs col:
      obtain ⟨_, _, _, _, hv1_eq, _⟩ := hcol_sub j₁ tc1 S₁ hco1 v hv1
      obtain ⟨_, _, _, _, hv2_eq, _⟩ := hcol_sub j₂ tc2 S₂ hco2 v hv2
      have hj_eq : j₁ = j₂ := by
        have := embPt.injective (hv1_eq.symm.trans hv2_eq); injection this
      subst hj_eq
      rw [h1, h2, Finset.sum_mul]
      refine Finset.sum_eq_zero fun t₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun t₂ _ => ?_
      split_ifs with hS1t hS2t
      · by_cases ht : t₁ = t₂
        · subst ht
          exact False.elim (Finset.disjoint_left.mp
            (partitionIntoQBlocks_disjoint hq0 _ (hcol_dvd j₁ t₁) hS1t hS2t hS_ne) hv1 hv2)
        · rw [modQIdemp_mul hω hω1 hqK]; simp only [ht, ↓reduceIte]
      · rw [mul_zero]
      · rw [zero_mul]
      · rw [zero_mul]
    · -- col vs row:
      exfalso
      obtain ⟨_, _, _, _, hv1_eq, _⟩ := hcol_sub j₁ tc1 S₁ hco1 v hv1
      rcases hrow_sub i₂ αc2 hsc2 S₂ hro2 v hv2 with ⟨_, hv2_eq⟩ | ⟨_, _, _, _, hv2_eq, _⟩ <;>
        (have := embPt.injective (hv1_eq.symm.trans hv2_eq); cases this)
    · rw [h2, mul_zero]
    · -- row vs dummy:
      exfalso; have hv_d := hdummy_sub S₂ hd2 v hv2
      rcases hrow_sub i₁ αc1 hsc1 S₁ hro1 v hv1 with ⟨_, hv_eq⟩ | ⟨_, _, _, _, hv_eq, _⟩ <;>
        exact (Finset.mem_sdiff.mp hv_d).2 (hv_eq ▸ Finset.mem_image_of_mem embPt (Finset.mem_univ _))
    · -- row vs cross:
      rw [h1, h2, Finset.sum_mul]
      refine Finset.sum_eq_zero fun α₁ _ => ?_
      split_ifs with hS1α
      · rcases hrow_sub i₁ α₁ hS1α.1 S₁ hS1α.2 v hv1 with ⟨_, hv_eq⟩ | ⟨j', hM', k', a', hv_eq, ha'⟩
        · exfalso; change v ∈ S₂ at hv2; rw [← hcr2] at hv2
          rcases Finset.mem_union.mp hv2 with h2' | h2' <;>
          · obtain ⟨_, _, ha2⟩ := Finset.mem_image.mp h2'
            have := embPt.injective (ha2.trans hv_eq); cases this
        · change v ∈ S₂ at hv2; rw [← hcr2] at hv2
          rcases Finset.mem_union.mp hv2 with h2' | h2'
          · obtain ⟨a₂, ha₂, ha2⟩ := Finset.mem_image.mp h2'
            have ha2_lt : a₂.val < t₂.val := (Finset.mem_filter.mp ha₂).2
            have hp := embPt.injective (ha2.trans hv_eq)
            injection hp with hi_eq hj_eq _ ha_eq
            subst hi_eq; subst hj_eq
            have ha_val : a₂.val = a'.val := congrArg Fin.val ha_eq
            have ht_ne : α₁ (rowIndexOf i₂ j₂ hM₂) ≠ t₂ := by
              intro heq; rw [heq] at ha'; omega
            dsimp only [rowInd]
            let idx₀ := rowIndexOf i₂ j₂ hM₂
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx₀), mul_comm _ (modQIdemp ω j₂ t₂),
              ← mul_assoc, hrowIndexOf_get i₂ j₂ hM₂, modQIdemp_mul hω hω1 hqK]
            split_ifs with heq
            · exact absurd heq.symm ht_ne
            · rw [zero_mul]
          · exfalso; obtain ⟨_, _, ha2⟩ := Finset.mem_image.mp h2'
            have := embPt.injective (ha2.trans hv_eq); cases this
      · rw [zero_mul]
    · -- row vs col:
      exfalso
      obtain ⟨_, _, _, _, hv2_eq, _⟩ := hcol_sub j₂ tc2 S₂ hco2 v hv2
      rcases hrow_sub i₁ αc1 hsc1 S₁ hro1 v hv1 with ⟨_, hv1_eq⟩ | ⟨_, _, _, _, hv1_eq, _⟩ <;>
        (have := embPt.injective (hv1_eq.symm.trans hv2_eq); cases this)
    · -- row vs row:
      have hi_eq : i₁ = i₂ := by
        rcases hrow_sub i₁ αc1 hsc1 S₁ hro1 v hv1 with ⟨_, h1e⟩ | ⟨_, _, _, _, h1e, _⟩ <;>
        rcases hrow_sub i₂ αc2 hsc2 S₂ hro2 v hv2 with ⟨_, h2e⟩ | ⟨_, _, _, _, h2e, _⟩
        · have := embPt.injective (h1e.symm.trans h2e); injection this
        · have := embPt.injective (h1e.symm.trans h2e); cases this
        · have := embPt.injective (h1e.symm.trans h2e); cases this
        · have := embPt.injective (h1e.symm.trans h2e); injection this
      subst hi_eq
      rw [h1, h2, Finset.sum_mul]
      refine Finset.sum_eq_zero fun α₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun α₂ _ => ?_
      split_ifs with hS1α hS2α
      · by_cases hα : α₁ = α₂
        · subst hα
          exact False.elim (Finset.disjoint_left.mp
            (partitionIntoQBlocks_disjoint hq0 _ (hrow_dvd i₁ α₁ hS1α.1) hS1α.2 hS2α.2 hS_ne) hv1 hv2)
        · rw [hrowInd_mul i₁ α₁ α₂]; simp only [hα, ↓reduceIte]
      · rw [mul_zero]
      · rw [zero_mul]
      · rw [zero_mul]
    · rw [h2, mul_zero]
    · rw [h1, zero_mul]
    · rw [h1, zero_mul]
    · rw [h1, zero_mul]
    · rw [h1, zero_mul]
    · rw [h1, zero_mul]
  -- Vertex-axiom vanishing: `cosetROp (∑_{e ∈ completeInc q N v} gen e - 1) = 0` for every `v : Fin N`!
  have hvertex_R0 : ∀ v : Fin N,
      cosetROp M b (rootPow ω) K_par ((∑ e ∈ (completeInc q N v).toFinset, gen e) - 1) = 0 := by
    intro v
    -- Rewrite sum over `e ∈ completeInc q N v` as sum over `S ∈ powersetCard q Finset.univ` with `v ∈ S`:
    have hsum_pow : (∑ e ∈ (completeInc q N v).toFinset, gen e) =
        ∑ S ∈ (Finset.powersetCard q (Finset.univ : Finset (Fin N))).filter (fun S => v ∈ S), genSet S := by
      refine Finset.sum_bij (fun e _ => combEdgeSet q N e) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, combEdgeSet_card q N e⟩,
          (mem_completeInc_iff q N v e).mp (List.mem_toFinset.mp he)⟩
      · intro e₁ _ e₂ _ h; exact combEdgeSet_injective q N h
      · intro S hS
        obtain ⟨hSp, hvS⟩ := Finset.mem_filter.mp hS
        obtain ⟨e, he_eq, _⟩ := existsUnique_combEdgeSet q N S (Finset.mem_powersetCard.mp hSp).2
        exact ⟨e, List.mem_toFinset.mpr ((mem_completeInc_iff q N v e).mpr (he_eq.symm ▸ hvS)), he_eq⟩
    rw [hsum_pow]
    let Ev := (Finset.powersetCard q (Finset.univ : Finset (Fin N))).filter (fun S => v ∈ S)
    have hEv_split : (∑ S ∈ Ev, genSet S) =
        (∑ S ∈ Ev, dummyGen S) + (∑ S ∈ Ev, crossGen S) + (∑ S ∈ Ev, colGen S) + (∑ S ∈ Ev, rowGen S) := by
      simp only [genSet, Finset.sum_add_distrib]
    rw [hEv_split]
    by_cases hv_img : v ∈ ptImg
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv_img
      -- Dummy sum is `0` since `embPt p ∉ dummyPts`:
      have hdm0 : (∑ S ∈ Ev, dummyGen S) = 0 := by
        refine Finset.sum_eq_zero fun S hS => ?_
        dsimp only [dummyGen]
        split_ifs with hd
        · exfalso
          have hvp := (Finset.mem_filter.mp hS).2
          exact (Finset.mem_sdiff.mp (hdummy_sub S hd _ hvp)).2 (Finset.mem_image_of_mem embPt (Finset.mem_univ p))
        · rfl
      rw [hdm0, zero_add]
      cases p with
      | colPort i₀ j₀ hM₀ k₀ b₀ =>
          -- Row sum is `0`; cross + col sums equal `∑_{t : ZMod q} modQIdemp ω j₀ t = 1`!
          have hro0 : (∑ S ∈ Ev, rowGen S) = 0 := by
            refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun i _ =>
              Finset.sum_eq_zero fun α _ => ?_
            split_ifs with h
            · exfalso
              have hvS := (Finset.mem_filter.mp hS).2
              rcases hrow_sub i α h.1 S h.2 _ hvS with ⟨_, heq⟩ | ⟨_, _, _, _, heq, _⟩ <;>
                (have := embPt.injective heq; cases this)
            · rfl
          have hcr_sum : (∑ S ∈ Ev, crossGen S) =
              ∑ t : ZMod q, if t ≠ 0 ∧ b₀.val < q - t.val then modQIdemp ω j₀ t else 0 := by
            dsimp only [crossGen]
            rw [Finset.sum_comm]
            rw [Finset.sum_eq_single i₀]
            · rw [Finset.sum_comm]
              rw [Finset.sum_eq_single j₀]
              · have hdite : (∑ S ∈ Ev,
                    if hM : M i₀ j₀ = true then
                      ∑ k : Fin (u i₀).val, ∑ t : ZMod q,
                        if t ≠ 0 ∧ crossSet i₀ j₀ hM k t = S then modQIdemp ω j₀ t else 0
                    else 0) =
                    ∑ S ∈ Ev, ∑ k : Fin (u i₀).val, ∑ t : ZMod q,
                      if t ≠ 0 ∧ crossSet i₀ j₀ hM₀ k t = S then modQIdemp ω j₀ t else 0 :=
                  Finset.sum_congr rfl fun S _ => by
                    split_ifs with hM
                    · rfl
                    · exact absurd hM₀ hM
                rw [hdite, Finset.sum_comm]
                rw [Finset.sum_eq_single k₀]
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun t _ => ?_
                  by_cases ht : t ≠ 0 ∧ b₀.val < q - t.val
                  · simp only [ht, ↓reduceIte]
                    have hcard_cr : (crossSet i₀ j₀ hM₀ k₀ t).card = q := by
                      dsimp only [crossSet]
                      have hdisj : Disjoint
                          (((Finset.univ : Finset (Fin (q - 1))).filter (fun a => a.val < t.val)).image
                            (fun a => embPt (.rowPort i₀ j₀ hM₀ k₀ a)))
                          (((Finset.univ : Finset (Fin (q - 1))).filter (fun b' => b'.val < q - t.val)).image
                            (fun b' => embPt (.colPort i₀ j₀ hM₀ k₀ b'))) := by
                        rw [Finset.disjoint_left]
                        intro x hx1 hx2
                        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
                        obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hx2
                        have := embPt.injective h2; cases this
                      rw [Finset.card_union_of_disjoint hdisj,
                        Finset.card_image_of_injective _ (fun a₁ a₂ h => by
                          have := embPt.injective h; cases this; rfl),
                        Finset.card_image_of_injective _ (fun b₁ b₂ h => by
                          have := embPt.injective h; cases this; rfl)]
                      have ht_lt : t.val < q := ZMod.val_lt t
                      have ht_pos : 0 < t.val := Nat.pos_of_ne_zero (fun h0 => ht.1 ((ZMod.val_eq_zero t).mp h0))
                      have hc1 : ((Finset.univ : Finset (Fin (q - 1))).filter
                          (fun a => a.val < t.val)).card = t.val := by
                        have hbij : ((Finset.univ : Finset (Fin (q - 1))).filter fun a => a.val < t.val).card =
                            (Finset.range t.val).card :=
                          Finset.card_bij (fun a _ => a.val)
                            (fun a ha => Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
                            (fun _ _ _ _ h => Fin.ext h)
                            (fun x hx => ⟨⟨x, by have := Finset.mem_range.mp hx; omega⟩,
                              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩)
                        rw [hbij, Finset.card_range]
                      have hc2 : ((Finset.univ : Finset (Fin (q - 1))).filter (fun b' => b'.val < q - t.val)).card =
                          q - t.val := by
                        have hbij : ((Finset.univ : Finset (Fin (q - 1))).filter fun b' => b'.val < q - t.val).card =
                            (Finset.range (q - t.val)).card :=
                          Finset.card_bij (fun a _ => a.val)
                            (fun a ha => Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
                            (fun _ _ _ _ h => Fin.ext h)
                            (fun x hx => ⟨⟨x, by have := Finset.mem_range.mp hx; omega⟩,
                              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩)
                        rw [hbij, Finset.card_range]
                      rw [hc1, hc2]; omega
                    have hmem_Ev : crossSet i₀ j₀ hM₀ k₀ t ∈ Ev :=
                      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard_cr⟩,
                        Finset.mem_union_right _ (Finset.mem_image.mpr
                          ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.2⟩, rfl⟩)⟩
                    rw [Finset.sum_eq_single (crossSet i₀ j₀ hM₀ k₀ t)]
                    · simp [ht.1]
                    · intro S _ hne; simp [Ne.symm hne]
                    · intro hnot; exact absurd hmem_Ev hnot
                  · simp only [ht, ↓reduceIte]
                    refine Finset.sum_eq_zero fun S hS => ?_
                    split_ifs with h
                    · exfalso
                      have hvS := (Finset.mem_filter.mp hS).2
                      rw [← h.2] at hvS
                      rcases Finset.mem_union.mp hvS with h1 | h2
                      · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h1
                        have := embPt.injective heq; cases this
                      · obtain ⟨b', hb', heq⟩ := Finset.mem_image.mp h2
                        have hp := embPt.injective heq; injection hp with _ _ _ hb_eq
                        subst hb_eq
                        exact ht ⟨h.1, (Finset.mem_filter.mp hb').2⟩
                    · rfl
                · intro k _ hne
                  refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun t _ => ?_
                  split_ifs with h
                  · exfalso; have hvS := (Finset.mem_filter.mp hS).2; rw [← h.2] at hvS
                    rcases Finset.mem_union.mp hvS with h1 | h2
                    · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h1; have := embPt.injective heq; cases this
                    · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
                      have hp := embPt.injective heq; injection hp with _ _ hk _; exact hne hk
                  · rfl
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro j _ hne
                refine Finset.sum_eq_zero fun S hS => ?_
                split_ifs with hM
                · refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun t _ => ?_
                  split_ifs with h
                  · exfalso; have hvS := (Finset.mem_filter.mp hS).2; rw [← h.2] at hvS
                    rcases Finset.mem_union.mp hvS with h1 | h2
                    · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h1; have := embPt.injective heq; cases this
                    · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
                      have hp := embPt.injective heq; injection hp with _ hj _; exact hne hj
                  · rfl
                · rfl
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro i _ hne
              refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun j _ => ?_
              split_ifs with hM
              · refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun t _ => ?_
                split_ifs with h
                · exfalso; have hvS := (Finset.mem_filter.mp hS).2; rw [← h.2] at hvS
                  rcases Finset.mem_union.mp hvS with h1 | h2
                  · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h1; have := embPt.injective heq; cases this
                  · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
                    have hp := embPt.injective heq; injection hp with hi _; exact hne hi
                · rfl
              · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          have hco_sum : (∑ S ∈ Ev, colGen S) =
              ∑ t : ZMod q, if t = 0 ∨ q - t.val ≤ b₀.val then modQIdemp ω j₀ t else 0 := by
            dsimp only [colGen]
            rw [Finset.sum_comm, Finset.sum_eq_single j₀]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => ?_
              by_cases ht : t = 0 ∨ q - t.val ≤ b₀.val
              · simp only [ht, ↓reduceIte]
                have hpt : embPt (.colPort i₀ j₀ hM₀ k₀ b₀) ∈ colUnmatched j₀ t :=
                  Finset.mem_image.mpr ⟨.colPort i₀ j₀ hM₀ k₀ b₀,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, ht⟩⟩, rfl⟩
                have hsp := partitionIntoQBlocks_spec hq0 (colUnmatched j₀ t) (hcol_dvd j₀ t)
                obtain ⟨B₀, ⟨hB₀m, hvB₀⟩, hB₀u⟩ := hsp.2.2 _ hpt
                have hB₀_Ev : B₀ ∈ Ev := Finset.mem_filter.mpr
                  ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hsp.1 B₀ hB₀m⟩, hvB₀⟩
                rw [Finset.sum_eq_single B₀]
                · simp [colBlocks, hB₀m]
                · intro S hS hne
                  split_ifs with hSm
                  · exact False.elim (hne (hB₀u S ⟨hSm, (Finset.mem_filter.mp hS).2⟩))
                  · rfl
                · intro hnot; exact absurd hB₀_Ev hnot
              · simp only [ht, ↓reduceIte]
                refine Finset.sum_eq_zero fun S hS => ?_
                split_ifs with hSm
                · exfalso
                  obtain ⟨_, _, _, b', heq, hb'⟩ := hcol_sub j₀ t S hSm _ (Finset.mem_filter.mp hS).2
                  have hp := embPt.injective heq; injection hp with _ _ _ hb_eq
                  subst hb_eq; exact ht hb'
                · rfl
            · intro j _ hne
              refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun t _ => ?_
              split_ifs with hSm
              · exfalso
                obtain ⟨_, _, _, _, heq, _⟩ := hcol_sub j t S hSm _ (Finset.mem_filter.mp hS).2
                have hp := embPt.injective heq; injection hp with _ hj _
                exact hne hj.symm
              · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hcr_sum, hco_sum, hro0, add_zero, ← Finset.sum_add_distrib]
          have hcomb : (∑ t : ZMod q,
              ((if t ≠ 0 ∧ b₀.val < q - t.val then modQIdemp ω j₀ t else 0) +
               (if t = 0 ∨ q - t.val ≤ b₀.val then modQIdemp ω j₀ t else 0))) =
              ∑ t : ZMod q, modQIdemp ω j₀ t := by
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases ht0 : t = 0
            · simp [ht0]
            · by_cases hlt : b₀.val < q - t.val
              · have hnge : ¬ (q - t.val ≤ b₀.val) := by omega
                simp [ht0, hlt, hnge]
              · have hge : q - t.val ≤ b₀.val := by omega
                simp [ht0, hlt, hge]
          rw [hcomb, modQIdemp_sum_eq_one hω hω1 hqK j₀, sub_self, cosetROp_zero]
      | rowCharge i₀ c₀ =>
          have hcr0 : (∑ S ∈ Ev, crossGen S) = 0 := by
            refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun i _ =>
              Finset.sum_eq_zero fun j _ => ?_
            split_ifs with hM
            · refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun t _ => ?_
              split_ifs with h
              · exfalso; have hvS := (Finset.mem_filter.mp hS).2; rw [← h.2] at hvS
                rcases Finset.mem_union.mp hvS with h1 | h1 <;>
                · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h1; have := embPt.injective heq; cases this
              · rfl
            · rfl
          have hco0 : (∑ S ∈ Ev, colGen S) = 0 := by
            refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun j _ =>
              Finset.sum_eq_zero fun t _ => ?_
            split_ifs with h
            · exfalso; obtain ⟨_, _, _, _, heq, _⟩ := hcol_sub j t S h _ (Finset.mem_filter.mp hS).2
              have := embPt.injective heq; cases this
            · rfl
          have hro_sum : (∑ S ∈ Ev, rowGen S) = ∑ α : LocalAssign i₀, if localSat i₀ α then rowInd i₀ α else 0 := by
            dsimp only [rowGen]
            rw [Finset.sum_comm, Finset.sum_eq_single i₀]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun α _ => ?_
              by_cases hsat : localSat i₀ α
              · simp only [hsat, true_and, ↓reduceIte]
                have hpt : embPt (.rowCharge i₀ c₀) ∈ rowUnmatched' i₀ α :=
                  Finset.mem_image.mpr ⟨.rowCharge i₀ c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
                have hsp := partitionIntoQBlocks_spec hq0 (rowUnmatched' i₀ α) (hrow_dvd i₀ α hsat)
                obtain ⟨B₀, ⟨hB₀m, hvB₀⟩, hB₀u⟩ := hsp.2.2 _ hpt
                have hB₀_Ev : B₀ ∈ Ev := Finset.mem_filter.mpr
                  ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hsp.1 B₀ hB₀m⟩, hvB₀⟩
                rw [Finset.sum_eq_single B₀]
                · simp [rowBlocks, hB₀m]
                · intro S hS hne
                  split_ifs with hSm
                  · exact False.elim (hne (hB₀u S ⟨hSm, (Finset.mem_filter.mp hS).2⟩))
                  · rfl
                · intro hnot; exact absurd hB₀_Ev hnot
              · simp [hsat]
            · intro i _ hne
              refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun α _ => ?_
              split_ifs with h
              · exfalso
                rcases hrow_sub i α h.1 S h.2 _ (Finset.mem_filter.mp hS).2 with ⟨_, heq⟩ | ⟨_, _, _, _, heq, _⟩
                · have hp := embPt.injective heq; injection hp with hi _; exact hne hi.symm
                · have := embPt.injective heq; cases this
              · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hcr0, hco0, zero_add, zero_add, hro_sum]
          have hsub_eq : (∑ α : LocalAssign i₀, if localSat i₀ α then rowInd i₀ α else 0) - 1 =
              -(∑ α : LocalAssign i₀, if localSat i₀ α then 0 else rowInd i₀ α) := by
            have htot := hrowInd_sum i₀
            have hsp : (∑ α : LocalAssign i₀, rowInd i₀ α) =
                (∑ α : LocalAssign i₀, if localSat i₀ α then rowInd i₀ α else 0) +
                (∑ α : LocalAssign i₀, if localSat i₀ α then 0 else rowInd i₀ α) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun α _ => by split_ifs <;> simp
            rw [hsp] at htot
            rw [← htot]
            abel
          rw [hsub_eq, show -(∑ α : LocalAssign i₀, if localSat i₀ α then 0 else rowInd i₀ α) =
              (-1 : K_alg) • ∑ α : LocalAssign i₀, if localSat i₀ α then 0 else rowInd i₀ α by simp,
            cosetROp_smul]
          have hlin_sum : ∀ (T : Finset (LocalAssign i₀)) (f : LocalAssign i₀ → ZModGroupAlg K_alg q n),
              cosetROp M b (rootPow ω) K_par (∑ α ∈ T, f α) = ∑ α ∈ T, cosetROp M b (rootPow ω) K_par (f α) := by
            intro T f; induction T using Finset.induction with
            | empty => rw [Finset.sum_empty, Finset.sum_empty, cosetROp_zero]
            | @insert x T' hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, cosetROp_add, ih]
          rw [hlin_sum]
          have hz : (∑ α : LocalAssign i₀, cosetROp M b (rootPow ω) K_par
              (if localSat i₀ α then 0 else rowInd i₀ α)) = 0 := by
            refine Finset.sum_eq_zero fun α _ => ?_
            split_ifs with hsat
            · exact cosetROp_zero _ _ _ _
            · exact hrowInd_unsat_R0 i₀ α hsat
          rw [hz, smul_zero]
      | rowPort i₀ j₀ hM₀ k₀ a₀ =>
          have hco0 : (∑ S ∈ Ev, colGen S) = 0 := by
            refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun j _ =>
              Finset.sum_eq_zero fun t _ => ?_
            split_ifs with h
            · exfalso; obtain ⟨_, _, _, _, heq, _⟩ := hcol_sub j t S h _ (Finset.mem_filter.mp hS).2
              have := embPt.injective heq; cases this
            · rfl
          have hcr_sum : (∑ S ∈ Ev, crossGen S) =
              ∑ t : ZMod q, if a₀.val < t.val then modQIdemp ω j₀ t else 0 := by
            dsimp only [crossGen]
            rw [Finset.sum_comm, Finset.sum_eq_single i₀]
            · rw [Finset.sum_comm, Finset.sum_eq_single j₀]
              · have hdite : (∑ S ∈ Ev,
                    if hM : M i₀ j₀ = true then
                      ∑ k : Fin (u i₀).val, ∑ t : ZMod q,
                        if t ≠ 0 ∧ crossSet i₀ j₀ hM k t = S then modQIdemp ω j₀ t else 0
                    else 0) =
                    ∑ S ∈ Ev, ∑ k : Fin (u i₀).val, ∑ t : ZMod q,
                      if t ≠ 0 ∧ crossSet i₀ j₀ hM₀ k t = S then modQIdemp ω j₀ t else 0 :=
                  Finset.sum_congr rfl fun S _ => by
                    split_ifs with hM
                    · rfl
                    · exact absurd hM₀ hM
                rw [hdite, Finset.sum_comm, Finset.sum_eq_single k₀]
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun t _ => ?_
                  by_cases ht : a₀.val < t.val
                  · have ht_nz : t ≠ 0 := fun h0 => by rw [h0, ZMod.val_zero] at ht; omega
                    simp only [ht, ↓reduceIte]
                    have hcard_cr : (crossSet i₀ j₀ hM₀ k₀ t).card = q := by
                      dsimp only [crossSet]
                      have hdisj : Disjoint
                          (((Finset.univ : Finset (Fin (q - 1))).filter (fun a => a.val < t.val)).image
                            (fun a => embPt (.rowPort i₀ j₀ hM₀ k₀ a)))
                          (((Finset.univ : Finset (Fin (q - 1))).filter (fun b' => b'.val < q - t.val)).image
                            (fun b' => embPt (.colPort i₀ j₀ hM₀ k₀ b'))) := by
                        rw [Finset.disjoint_left]; intro x hx1 hx2
                        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
                        obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hx2
                        have := embPt.injective h2; cases this
                      rw [Finset.card_union_of_disjoint hdisj,
                        Finset.card_image_of_injective _ (fun a₁ a₂ h => by
                          have := embPt.injective h; cases this; rfl),
                        Finset.card_image_of_injective _ (fun b₁ b₂ h => by
                          have := embPt.injective h; cases this; rfl)]
                      have ht_lt : t.val < q := ZMod.val_lt t
                      have ht_pos : 0 < t.val := by omega
                      have hc1 : ((Finset.univ : Finset (Fin (q - 1))).filter
                          (fun a => a.val < t.val)).card = t.val := by
                        have hbij : ((Finset.univ : Finset (Fin (q - 1))).filter fun a => a.val < t.val).card =
                            (Finset.range t.val).card :=
                          Finset.card_bij (fun a _ => a.val)
                            (fun a ha => Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
                            (fun _ _ _ _ h => Fin.ext h)
                            (fun x hx => ⟨⟨x, by have := Finset.mem_range.mp hx; omega⟩,
                              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩)
                        rw [hbij, Finset.card_range]
                      have hc2 : ((Finset.univ : Finset (Fin (q - 1))).filter (fun b' => b'.val < q - t.val)).card =
                          q - t.val := by
                        have hbij : ((Finset.univ : Finset (Fin (q - 1))).filter fun b' => b'.val < q - t.val).card =
                            (Finset.range (q - t.val)).card :=
                          Finset.card_bij (fun a _ => a.val)
                            (fun a ha => Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
                            (fun _ _ _ _ h => Fin.ext h)
                            (fun x hx => ⟨⟨x, by have := Finset.mem_range.mp hx; omega⟩,
                              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩)
                        rw [hbij, Finset.card_range]
                      rw [hc1, hc2]; omega
                    have hmem_Ev : crossSet i₀ j₀ hM₀ k₀ t ∈ Ev :=
                      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard_cr⟩,
                        Finset.mem_union_left _ (Finset.mem_image.mpr
                          ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩)⟩
                    rw [Finset.sum_eq_single (crossSet i₀ j₀ hM₀ k₀ t)]
                    · simp [ht_nz]
                    · intro S _ hne; simp [Ne.symm hne]
                    · intro hnot; exact absurd hmem_Ev hnot
                  · simp only [ht, ↓reduceIte]
                    refine Finset.sum_eq_zero fun S hS => ?_
                    split_ifs with h
                    · exfalso; have hvS := (Finset.mem_filter.mp hS).2; rw [← h.2] at hvS
                      rcases Finset.mem_union.mp hvS with h1 | h2
                      · obtain ⟨a', ha', heq⟩ := Finset.mem_image.mp h1
                        have hp := embPt.injective heq; injection hp with _ _ _ ha_eq
                        subst ha_eq; exact ht (Finset.mem_filter.mp ha').2
                      · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2; have := embPt.injective heq; cases this
                    · rfl
                · intro k _ hne
                  refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun t _ => ?_
                  split_ifs with h
                  · exfalso; have hvS := (Finset.mem_filter.mp hS).2; rw [← h.2] at hvS
                    rcases Finset.mem_union.mp hvS with h1 | h2
                    · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h1
                      have hp := embPt.injective heq; injection hp with _ _ hk _; exact hne hk
                    · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2; have := embPt.injective heq; cases this
                  · rfl
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro j _ hne
                refine Finset.sum_eq_zero fun S hS => ?_
                split_ifs with hM
                · refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun t _ => ?_
                  split_ifs with h
                  · exfalso; have hvS := (Finset.mem_filter.mp hS).2; rw [← h.2] at hvS
                    rcases Finset.mem_union.mp hvS with h1 | h2
                    · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h1
                      have hp := embPt.injective heq; injection hp with _ hj _; exact hne hj
                    · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2; have := embPt.injective heq; cases this
                  · rfl
                · rfl
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro i _ hne
              refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun j _ => ?_
              split_ifs with hM
              · refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun t _ => ?_
                split_ifs with h
                · exfalso; have hvS := (Finset.mem_filter.mp hS).2; rw [← h.2] at hvS
                  rcases Finset.mem_union.mp hvS with h1 | h2
                  · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h1
                    have hp := embPt.injective heq; injection hp with hi _; exact hne hi
                  · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2; have := embPt.injective heq; cases this
                · rfl
              · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          have hro_sum : (∑ S ∈ Ev, rowGen S) =
              ∑ α : LocalAssign i₀,
                if localSat i₀ α ∧ (α (rowIndexOf i₀ j₀ hM₀)).val ≤ a₀.val then rowInd i₀ α else 0 := by
            dsimp only [rowGen]
            rw [Finset.sum_comm, Finset.sum_eq_single i₀]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun α _ => ?_
              by_cases hcond : localSat i₀ α ∧ (α (rowIndexOf i₀ j₀ hM₀)).val ≤ a₀.val
              · simp only [hcond, hcond.1, true_and, ↓reduceIte]
                have hpt : embPt (.rowPort i₀ j₀ hM₀ k₀ a₀) ∈ rowUnmatched' i₀ α :=
                  Finset.mem_image.mpr ⟨.rowPort i₀ j₀ hM₀ k₀ a₀,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, hcond.2⟩⟩, rfl⟩
                have hsp := partitionIntoQBlocks_spec hq0 (rowUnmatched' i₀ α) (hrow_dvd i₀ α hcond.1)
                obtain ⟨B₀, ⟨hB₀m, hvB₀⟩, hB₀u⟩ := hsp.2.2 _ hpt
                have hB₀_Ev : B₀ ∈ Ev := Finset.mem_filter.mpr
                  ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hsp.1 B₀ hB₀m⟩, hvB₀⟩
                rw [Finset.sum_eq_single B₀]
                · simp [rowBlocks, hB₀m]
                · intro S hS hne
                  split_ifs with hSm
                  · exact False.elim (hne (hB₀u S ⟨hSm, (Finset.mem_filter.mp hS).2⟩))
                  · rfl
                · intro hnot; exact absurd hB₀_Ev hnot
              · simp only [hcond, ↓reduceIte]
                refine Finset.sum_eq_zero fun S hS => ?_
                split_ifs with h
                · exfalso
                  rcases hrow_sub i₀ α h.1 S h.2 _ (Finset.mem_filter.mp hS).2 with
                    ⟨_, heq⟩ | ⟨j', hM', k', a', heq, ha'⟩
                  · have := embPt.injective heq; cases this
                  · have hp := embPt.injective heq; injection hp with _ hj_eq _ ha_eq
                    subst hj_eq; subst ha_eq
                    exact hcond ⟨h.1, ha'⟩
                · rfl
            · intro i _ hne
              refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun α _ => ?_
              split_ifs with h
              · exfalso
                rcases hrow_sub i α h.1 S h.2 _ (Finset.mem_filter.mp hS).2 with ⟨_, heq⟩ | ⟨_, _, _, _, heq, _⟩
                · have := embPt.injective heq; cases this
                · have hp := embPt.injective heq; injection hp with hi _; exact hne hi.symm
              · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          -- Expand `hcr_sum` into `rowInd i₀ α` via `hrowInd_proj`:
          have hcr_ind : (∑ S ∈ Ev, crossGen S) =
              ∑ α : LocalAssign i₀, if a₀.val < (α (rowIndexOf i₀ j₀ hM₀)).val then rowInd i₀ α else 0 := by
            rw [hcr_sum]
            have hrew : (∑ t : ZMod q, if a₀.val < t.val then modQIdemp ω j₀ t else 0) =
                ∑ t : ZMod q, ∑ α : LocalAssign i₀,
                  if a₀.val < t.val ∧ α (rowIndexOf i₀ j₀ hM₀) = t then rowInd i₀ α else 0 := by
              refine Finset.sum_congr rfl fun t _ => ?_
              by_cases ht : a₀.val < t.val
              · simp only [ht, true_and, ↓reduceIte]
                exact hrowInd_proj i₀ j₀ hM₀ t
              · simp [ht]
            rw [hrew, Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_eq_single (α (rowIndexOf i₀ j₀ hM₀))]
            · simp
            · intro t _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hcr_ind, hco0, add_zero, hro_sum, ← Finset.sum_add_distrib]
          have hdiff_eq : (∑ α : LocalAssign i₀,
              ((if a₀.val < (α (rowIndexOf i₀ j₀ hM₀)).val then rowInd i₀ α else 0) +
               (if localSat i₀ α ∧ (α (rowIndexOf i₀ j₀ hM₀)).val ≤ a₀.val then rowInd i₀ α else 0))) - 1 =
              ∑ α : LocalAssign i₀,
                if ¬ localSat i₀ α ∧ (α (rowIndexOf i₀ j₀ hM₀)).val ≤ a₀.val then -(rowInd i₀ α) else 0 := by
            have htot := hrowInd_sum i₀
            rw [← htot, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun α _ => ?_
            by_cases hlt : a₀.val < (α (rowIndexOf i₀ j₀ hM₀)).val
            · have hnge : ¬ ((α (rowIndexOf i₀ j₀ hM₀)).val ≤ a₀.val) := by omega
              simp [hlt, hnge]
            · have hge : (α (rowIndexOf i₀ j₀ hM₀)).val ≤ a₀.val := by omega
              by_cases hsat : localSat i₀ α <;> simp [hlt, hge, hsat]
          rw [hdiff_eq]
          have hlin_sum : ∀ (T : Finset (LocalAssign i₀)) (f : LocalAssign i₀ → ZModGroupAlg K_alg q n),
              cosetROp M b (rootPow ω) K_par (∑ α ∈ T, f α) = ∑ α ∈ T, cosetROp M b (rootPow ω) K_par (f α) := by
            intro T f; induction T using Finset.induction with
            | empty => rw [Finset.sum_empty, Finset.sum_empty, cosetROp_zero]
            | @insert x T' hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, cosetROp_add, ih]
          rw [hlin_sum]
          refine Finset.sum_eq_zero fun α _ => ?_
          split_ifs with h
          · rw [show -(rowInd i₀ α) = (-1 : K_alg) • rowInd i₀ α by simp, cosetROp_smul,
              hrowInd_unsat_R0 i₀ α h.1, smul_zero]
          · exact cosetROp_zero _ _ _ _
    · -- Dummy point `v ∈ dummyPts`: `dummyGen` sum equals `1`, other 3 sums equal `0`!
      have hv_d : v ∈ dummyPts := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv_img⟩
      have hnot_img : ∀ p, embPt p ≠ v := fun p hp =>
        hv_img (hp ▸ Finset.mem_image_of_mem embPt (Finset.mem_univ p))
      have hdm1 : (∑ S ∈ Ev, dummyGen S) = 1 := by
        have hsp := partitionIntoQBlocks_spec hq0 dummyPts hdummy_dvd
        obtain ⟨B₀, ⟨hB₀m, hvB₀⟩, hB₀u⟩ := hsp.2.2 v hv_d
        have hB₀_Ev : B₀ ∈ Ev := Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hsp.1 B₀ hB₀m⟩, hvB₀⟩
        rw [Finset.sum_eq_single B₀]
        · simp [dummyGen, dummyBlocks, hB₀m]
        · intro S hS hne
          dsimp only [dummyGen]
          split_ifs with hSm
          · exact False.elim (hne (hB₀u S ⟨hSm, (Finset.mem_filter.mp hS).2⟩))
          · rfl
        · intro hnot; exact absurd hB₀_Ev hnot
      have hcr0 : (∑ S ∈ Ev, crossGen S) = 0 := by
        refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun i _ =>
          Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hM
        · refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun t _ => ?_
          split_ifs with h
          · exfalso; have hvS := (Finset.mem_filter.mp hS).2; rw [← h.2] at hvS
            rcases Finset.mem_union.mp hvS with h1 | h1 <;>
            · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h1; exact hnot_img _ heq
          · rfl
        · rfl
      have hco0 : (∑ S ∈ Ev, colGen S) = 0 := by
        refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun j _ =>
          Finset.sum_eq_zero fun t _ => ?_
        split_ifs with h
        · exfalso; obtain ⟨_, _, _, _, heq, _⟩ := hcol_sub j t S h v (Finset.mem_filter.mp hS).2
          exact hnot_img _ heq.symm
        · rfl
      have hro0 : (∑ S ∈ Ev, rowGen S) = 0 := by
        refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun i _ =>
          Finset.sum_eq_zero fun α _ => ?_
        split_ifs with h
        · exfalso
          rcases hrow_sub i α h.1 S h.2 v (Finset.mem_filter.mp hS).2 with ⟨_, heq⟩ | ⟨_, _, _, _, heq, _⟩ <;>
            exact hnot_img _ heq.symm
        · rfl
      rw [hdm1, hcr0, hco0, hro0, add_zero, add_zero, add_zero, sub_self, cosetROp_zero]
  -- Assemble axiom vanishing & weight bounds for `countCompletePolySystem F q N`:
  let Φ := MvPolynomial.eval₂Hom ((ZModGroupAlg.ofScalar K_alg q n).comp (algebraMap F K_alg)) gen
  have hax_zero : ∀ ax ∈ countCompletePolySystem F q N, cosetROp M b (rootPow ω) K_par (Φ ax) = 0 := by
    intro ax hax
    dsimp only [countCompletePolySystem, countPolySystem] at hax
    rcases List.mem_append.mp hax with hv_m | hov_m
    · dsimp only [completeCountSpec] at hv_m
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hv_m
      have hΦv : Φ (vertexCountPoly F (completeCountSpec q N) v) =
          (∑ e ∈ (completeInc q N v).toFinset, gen e) - 1 := by
        dsimp only [Φ, vertexCountPoly, completeCountSpec]
        simp [map_sub, map_sum, MvPolynomial.eval₂Hom_X']
      change cosetROp M b (rootPow ω) K_par (Φ (vertexCountPoly F (completeCountSpec q N) v)) = 0
      rw [hΦv]
      exact hvertex_R0 v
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
        have hne : e₁ ≠ e₂ := by
          intro heq
          have hnd : (completeInc q N v).Nodup := (List.nodup_finRange _).filter _
          have := (List.Nodup.get_inj_iff hnd).mp heq; omega
        have hΦp : Φ (MvPolynomial.X e₁ * MvPolynomial.X e₂) = gen e₁ * gen e₂ := by
          dsimp only [Φ]; rw [map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
        rw [hΦp, hoverlap_zero v e₁ e₂ hne
          ((mem_completeInc_iff q N v e₁).mp (List.get_mem _ i))
          ((mem_completeInc_iff q N v e₂).mp (List.get_mem _ j)), cosetROp_zero]
      · simp [hij] at hj
  have hax_wt : ∀ ax ∈ countCompletePolySystem F q N,
      ZModGroupAlg.algSupportWtLe (8 * polyDeg ax) (Φ ax) :=
    fun ax _ => algSupportWtLe_eval₂_wt (algebraMap F K_alg) gen hgen_wt ax (le_refl _)
  have hDW : 8 * d + 8 < K_par := by
    have hK_ge : 17 ≤ K_par := hK17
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
