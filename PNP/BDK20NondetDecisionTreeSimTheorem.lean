/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BDK20LNDTNormalFormTheorem

/-!
# Nondeterministic Decision-Tree Sequent Simulation (`Tree-LNDT ≡_p LDT`)

Formalizes Theorem 4.7 and Claim 4.8 of Buss, Das, and Knop (*CSL 2020*, LIPIcs Vol. 152,
pp. 12:1–12:17, https://doi.org/10.4230/LIPIcs.CSL.2020.12 ):

1. **Forward direction (`LDT ≤_p Tree-LNDT`, `dagLDT_to_treeLNDT`):** DAG `LDT` proofs translate
   into polynomial-size normal-form `Tree-LNDT` proofs by encoding each sequent `S` as the
   normal-form disjunction `seqToNDT S = ⋁_{D ∈ S.ant} ¬D ∨ ⋁_{E ∈ S.suc} E` and chaining
   single-use local gadgets in a reverse cut caterpillar (`O(|π|^5)`).
2. **Backward direction (`Tree-LNDT ≤_p LDT`, `treeLNDT_to_dagLDT` via Claim 4.8):** Normal-form
   `Tree-LNDT` proofs translate into polynomial-size DAG `LDT` proofs via hypothesis-indexed DAG
   `LDT` derivations with deduplicated sequents (`treeLNDT_to_hypDAG`), discharging every `∨-l`
   and `cut` without duplicating subderivations, composed with Theorem 4.6 (`treeLNDT_to_NF`).
3. **CNF Proof-System Packaging:** Exports `cnfNDTSeq`, `ValidTreeLNDT`, `lndtCNFSystem`,
   `treeLNDTCNFSystem`, `treeLNDT_p_simulates_ldt`, and `ldt_p_simulates_treeLNDT`.
   (Theorem 4.9 `LNDT ≡_p 2-LK` and `Tree-LNDT ≡_p Tree-2-LK` is formalized in
   `PNP.BDK20Depth2LKSimTheorem`.)
-/

set_option autoImplicit false

namespace PNP.BDK20NondetDecisionTreeSimTheorem

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize PSimulates)
open PNP.BDK20DecisionTreeSequentCore
open PNP.BDK20Depth1LKSimTheorem
open PNP.BDK20LNDTNormalFormTheorem

private theorem pow_le_pow_one_right {x k : Nat} (hx : 1 ≤ x) (hk : 1 ≤ k) : x ≤ x ^ k := by
  simpa using Nat.pow_le_pow_right hx hk

private theorem dedup_singleton' {α : Type} [DecidableEq α] (a : α) : [a].dedup = [a] :=
  (List.nodup_singleton a).dedup

private theorem dedup_dedup' {α : Type} [DecidableEq α] (xs : List α) :
    xs.dedup.dedup = xs.dedup :=
  (List.nodup_dedup xs).dedup

local macro "sub_t" : tactic =>
  `(tactic| (intro _ h
             dsimp only [TreeLNDT.sequent, TreeBDKLK.sequent] at h ⊢
             try simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
             try (have h_or : _ ∨ _ := h; clear h; rcases h_or with rfl | h)
             all_goals try (have h_or : _ ∨ _ := h; clear h; rcases h_or with rfl | h)
             all_goals try (have h_or : _ ∨ _ := h; clear h; rcases h_or with rfl | h)
             all_goals try (have h_eq : _ = _ := h; clear h; subst h_eq)
             all_goals first
               | exact False.elim ‹_›
               | exact rfl
               | assumption
               | exact Or.inl rfl
               | exact Or.inr rfl
               | exact Or.inr (Or.inl rfl)
               | exact Or.inr (Or.inr rfl)
               | exact Or.inr (Or.inr (Or.inl rfl))
               | exact Or.inr (Or.inr (Or.inr rfl))
               | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
               | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
               | (apply Or.inr; assumption)
               | (apply Or.inr; apply Or.inr; assumption)
               | (apply Or.inr; apply Or.inr; apply Or.inr; assumption)))

private theorem mem_sz_le_sum' {α : Type} (f : α → Nat) {x : α} {xs : List α} (hx : x ∈ xs) :
    f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · have := ih hx'; omega

private theorem dt_toNDT_nf {n : Nat} (D : DTForm n) : D.toNDT.isNormalForm = true :=
  NDTForm.isNormalForm_of_isDT _ (DTForm.toNDT_isDT D)

private theorem sum_map_le_of_nodup_sub {α : Type} [DecidableEq α] (f : α → Nat) :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) →
      (xs.map f).sum ≤ (ys.map f).sum := by
  intro xs; induction xs with
  | nil => intro _ _ _; simp
  | cons a rest ih =>
      intro ys hnd hsub
      rw [List.nodup_cons] at hnd
      have ha : a ∈ ys := hsub a List.mem_cons_self
      have hrest : ∀ x ∈ rest, x ∈ ys.erase a := by
        intro x hx
        have hne : x ≠ a := fun heq => hnd.1 (heq ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem _ hx))
      have h1 := ih (ys.erase a) hnd.2 hrest
      have h2 : (ys.map f).sum = f a + ((ys.erase a).map f).sum := by
        clear ih hnd hrest hsub h1
        induction ys with
        | nil => cases ha
        | cons b bs ihb =>
            simp only [List.erase_cons]
            by_cases hba : (b == a) = true
            · have heq : b = a := eq_of_beq hba
              subst heq; simp only [beq_self_eq_true, ite_true, List.map_cons, List.sum_cons]
            · have hba' : (b == a) = false := Bool.eq_false_iff.mpr hba
              simp only [hba', Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons]
              have ha' : a ∈ bs := by
                rcases List.mem_cons.mp ha with rfl | h
                · exact False.elim (hba (beq_self_eq_true _))
                · exact h
              have := ihb ha'; omega
      simp only [List.map_cons, List.sum_cons]; omega

/-! ## Section 1: Theorem 4.7 (`Tree-LNDT ≡_p LDT`) -/

/-! ### Part 1A: `LDT ≤_p Tree-LNDT` -/

/-- List of `NDTForm` disjuncts representing a `DTForm` sequent `S`: negated antecedent formulas
appended with succedent formulas. -/
def dtSeqDisjList {n : Nat} (S : BDKSeq (DTForm n)) : List (NDTForm n) :=
  S.ant.map (fun D => D.neg.toNDT) ++ S.suc.map DTForm.toNDT

/-- Single normal-form `NDTForm` encoding a `DTForm` sequent `S` as the disjunction of its negated
antecedent formulas and succedent formulas (Buss–Das–Knop 2020, Theorem 4.7). -/
def seqToNDT {n : Nat} (S : BDKSeq (DTForm n)) : NDTForm n :=
  ndtOrList (dtSeqDisjList S)

/-- Every formula in `dtSeqDisjList S` is in normal form (in fact, a decision tree). -/
theorem dtSeqDisjList_isNormalForm {n : Nat} (S : BDKSeq (DTForm n)) :
    ∀ X ∈ dtSeqDisjList S, X.isNormalForm = true := by
  intro X hX
  rcases List.mem_append.mp hX with h1 | h2
  · obtain ⟨D, _, rfl⟩ := List.mem_map.mp h1; exact dt_toNDT_nf D.neg
  · obtain ⟨D, _, rfl⟩ := List.mem_map.mp h2; exact dt_toNDT_nf D

/-- `seqToNDT S` is always in normal form. -/
theorem seqToNDT_isNormalForm {n : Nat} (S : BDKSeq (DTForm n)) :
    (seqToNDT S).isNormalForm = true :=
  ndtOrList_isNormalForm _ (dtSeqDisjList_isNormalForm S)

/-- Sum of formula sizes and length bounds for `dtSeqDisjList S`. -/
theorem dtSeqDisjList_bounds {n : Nat} (S : BDKSeq (DTForm n)) :
    ((dtSeqDisjList S).map NDTForm.size).sum =
      (S.ant.map DTForm.size).sum + (S.suc.map DTForm.size).sum ∧
    (dtSeqDisjList S).length ≤ S.size DTForm.size := by
  have h1 : ((S.ant.map (fun D => D.neg.toNDT)).map NDTForm.size).sum =
      (S.ant.map DTForm.size).sum := by
    induction S.ant with
    | nil => rfl
    | cons D rest ih =>
        simp only [List.map_cons, List.sum_cons, DTForm.size_toNDT, DTForm.size_neg, ih]
  have h2 : ((S.suc.map DTForm.toNDT).map NDTForm.size).sum = (S.suc.map DTForm.size).sum := by
    induction S.suc with
    | nil => rfl
    | cons D rest ih => simp only [List.map_cons, List.sum_cons, DTForm.size_toNDT, ih]
  have hlen : ∀ xs : List (DTForm n), xs.length ≤ (xs.map DTForm.size).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons D rest ih =>
        have := D.size_pos; simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
  constructor
  · simp only [dtSeqDisjList, List.map_append, List.sum_append, h1, h2]
  · have := hlen S.ant; have := hlen S.suc
    simp only [dtSeqDisjList, List.length_append, List.length_map, BDKSeq.size]; omega

/-- Linear size bound on `seqToNDT S`. -/
theorem seqToNDT_size_le {n : Nat} (S : BDKSeq (DTForm n)) :
    (seqToNDT S).size ≤ 2 * S.size DTForm.size + 1 := by
  have h0 := ndtOrList_size_le (dtSeqDisjList S)
  obtain ⟨hs, hl⟩ := dtSeqDisjList_bounds S
  simp only [seqToNDT, BDKSeq.size] at h0 hl ⊢; omega

/-- Sum of formula sizes in `dtSeqDisjList S` is strictly less than `S.size`. -/
private theorem dtSeqDisjList_sum_le {n : Nat} (S : BDKSeq (DTForm n)) :
    ((dtSeqDisjList S).map NDTForm.size).sum ≤ S.size DTForm.size := by
  obtain ⟨hs, _⟩ := dtSeqDisjList_bounds S
  simp only [BDKSeq.size]; omega

/-- General (possibly with cuts) `Tree-LNDT_NF` elimination of `ndtOrList xs` on the left from
branch derivations `X, Γ ⟹ Δ` of size `≤ B`. -/
theorem treeLNDT_orList_elim_gen {n : Nat} (B : Nat) :
    ∀ (xs Γ Δ : List (NDTForm n)),
      (∀ X ∈ xs, X.isNormalForm = true) →
      Γ.all NDTForm.isNormalForm = true → Δ.all NDTForm.isNormalForm = true →
      (∀ X ∈ xs, ∃ t : TreeLNDT n, t.isValid = true ∧
        t.allForm NDTForm.isNormalForm = true ∧ t.sequent = ⟨X :: Γ, Δ⟩ ∧ t.size ≤ B) →
      ∃ u : TreeLNDT n, u.isValid = true ∧
        u.allForm NDTForm.isNormalForm = true ∧ u.sequent = ⟨ndtOrList xs :: Γ, Δ⟩ ∧
        u.size ≤ xs.length * (B + (xs.map NDTForm.size).sum + xs.length +
          (Γ.map NDTForm.size).sum + (Δ.map NDTForm.size).sum + 2) +
          (Γ.map NDTForm.size).sum + (Δ.map NDTForm.size).sum + 2 := by
  intro xs; induction xs with
  | nil =>
      intro Γ Δ _ hΓ hΔ _
      refine ⟨.axFalse ⟨.const false :: Γ, Δ⟩, by simp [TreeLNDT.isValid],
        by simp [TreeLNDT.allForm, BDKSeq.allForm, hΓ, hΔ, NDTForm.isNormalForm, NDTForm.isDT],
        rfl, by simp [TreeLNDT.size, BDKSeq.size, NDTForm.size]; omega⟩
  | cons a rest ih =>
      intro Γ Δ hxs hΓ hΔ hbr
      cases rest with
      | nil =>
          obtain ⟨t, hvt, hat, hseqt, hszt⟩ := hbr a List.mem_cons_self
          exact ⟨t, hvt, hat, by simpa [ndtOrList] using hseqt,
            by simp only [List.length_singleton, Nat.one_mul]; omega⟩
      | cons b rest' =>
          have ha_nf := hxs a List.mem_cons_self
          have hrest_nf : ∀ Y ∈ b :: rest', Y.isNormalForm = true :=
            fun Y hY => hxs Y (List.mem_cons_of_mem _ hY)
          have hrest_or := ndtOrList_isNormalForm (b :: rest') hrest_nf
          obtain ⟨t₁, hvt₁, hat₁, hseqt₁, hszt₁⟩ := hbr a List.mem_cons_self
          obtain ⟨t₂, hvt₂, hat₂, hseqt₂, hszt₂⟩ :=
            ih Γ Δ hrest_nf hΓ hΔ (fun Y hY => hbr Y (List.mem_cons_of_mem _ hY))
          refine ⟨.orL t₁ t₂ a (ndtOrList (b :: rest')) ⟨.or a (ndtOrList (b :: rest')) :: Γ, Δ⟩,
            TreeLNDT.isValid_orL hvt₁ hvt₂ List.mem_cons_self
              (by rw [hseqt₁]; sub_t) (by rw [hseqt₁]; sub_t)
              (by rw [hseqt₂]; sub_t) (by rw [hseqt₂]; sub_t),
            by simp [TreeLNDT.allForm, hat₁, hat₂, BDKSeq.allForm, hΓ, hΔ,
              NDTForm.isNormalForm, ha_nf, hrest_or],
            rfl, ?_⟩
          have hsz := ndtOrList_size_le (b :: rest')
          set G := (Γ.map NDTForm.size).sum + (Δ.map NDTForm.size).sum
          set S₁ := B + ((b :: rest').map NDTForm.size).sum + (b :: rest').length + G + 2
          set S₂ := B + ((a :: b :: rest').map NDTForm.size).sum + (a :: b :: rest').length + G + 2
          have hmul : (b :: rest').length * S₁ ≤ (b :: rest').length * S₂ :=
            Nat.mul_le_mul_left _
              (by simp only [S₁, S₂, List.map_cons, List.sum_cons, List.length_cons]; omega)
          have hcur : t₁.size +
              (BDKSeq.mk (.or a (ndtOrList (b :: rest')) :: Γ) Δ).size NDTForm.size ≤ S₂ := by
            simp only [BDKSeq.size, List.map_cons, List.sum_cons, NDTForm.size, S₂, G,
              List.length_cons] at hsz ⊢
            omega
          have hadd : (a :: b :: rest').length * S₂ = (b :: rest').length * S₂ + S₂ := by
            simp only [List.length_cons]; ring
          have h2' : t₂.size ≤ (b :: rest').length * S₁ + G + 2 := by
            simpa only [S₁, G, Nat.add_assoc] using hszt₂
          dsimp only [TreeLNDT.size]
          have hgoal : (a :: b :: rest').length *
              (B + ((a :: b :: rest').map NDTForm.size).sum + (a :: b :: rest').length +
                (Γ.map NDTForm.size).sum + (Δ.map NDTForm.size).sum + 2) +
              (Γ.map NDTForm.size).sum + (Δ.map NDTForm.size).sum + 2 =
              (a :: b :: rest').length * S₂ + G + 2 := by
            simp only [S₂, G]; ring
          rw [hgoal]; omega

/-- Introduce `ndtOrList xs` on the right from a `TreeLNDT` derivation of `Γ ⟹ xs ++ Δ`. -/
theorem treeLNDT_orList_intro {n : Nat} :
    ∀ (xs Γ Δ : List (NDTForm n)) (t : TreeLNDT n),
      t.isValid = true → t.allForm NDTForm.isNormalForm = true →
      (∀ X ∈ xs, X.isNormalForm = true) →
      Γ.all NDTForm.isNormalForm = true → Δ.all NDTForm.isNormalForm = true →
      t.sequent = ⟨Γ, xs ++ Δ⟩ →
      ∃ u : TreeLNDT n, u.isValid = true ∧ u.allForm NDTForm.isNormalForm = true ∧
        u.sequent = ⟨Γ, ndtOrList xs :: Δ⟩ ∧
        u.size ≤ t.size + (xs.length + 1) *
          (2 * (xs.map NDTForm.size).sum + xs.length +
            2 * ((Γ.map NDTForm.size).sum + (Δ.map NDTForm.size).sum) + 4) := by
  intro xs; induction xs with
  | nil =>
      intro Γ Δ t hvt hat _ hΓ hΔ hseq
      refine ⟨.struct t ⟨Γ, .const false :: Δ⟩,
        TreeLNDT.isValid_struct hvt (by rw [hseq]; intro _ h; exact h)
          (by rw [hseq]; intro _ h; exact List.mem_cons_of_mem _ h),
        by simp [TreeLNDT.allForm, hat, BDKSeq.allForm, hΓ, hΔ, NDTForm.isNormalForm, NDTForm.isDT],
        rfl, ?_⟩
      simp only [TreeLNDT.size, BDKSeq.size, List.map_cons, List.sum_cons, List.map_nil,
        List.sum_nil, List.length_nil, NDTForm.size, Nat.zero_add, Nat.one_mul]; omega
  | cons a rest ih =>
      intro Γ Δ t hvt hat hxs hΓ hΔ hseq
      cases rest with
      | nil =>
          exact ⟨t, hvt, hat, by simpa [ndtOrList] using hseq, Nat.le_add_right _ _⟩
      | cons b rest' =>
          have ha : a.isNormalForm = true := hxs a List.mem_cons_self
          have hrest : ∀ X ∈ b :: rest', X.isNormalForm = true :=
            fun X hX => hxs X (List.mem_cons_of_mem _ hX)
          have hrest_or := ndtOrList_isNormalForm (b :: rest') hrest
          obtain ⟨u₁, hvu₁, hau₁, hsequ₁, hszu₁⟩ :=
            ih Γ (a :: Δ) (.struct t ⟨Γ, (b :: rest') ++ (a :: Δ)⟩)
              (TreeLNDT.isValid_struct hvt (by rw [hseq]; intro _ h; exact h)
                (by rw [hseq]; intro Y hY
                    rcases List.mem_cons.mp hY with rfl | hY'
                    · exact List.mem_append_right _ List.mem_cons_self
                    · rcases List.mem_append.mp hY' with h1 | h2
                      · exact List.mem_append_left _ h1
                      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)))
              (by simp only [TreeLNDT.allForm, hat, BDKSeq.allForm, hΓ, List.all_append,
                    List.all_cons, ha, hΔ, Bool.and_self, Bool.and_true, Bool.true_and]
                  exact List.all_eq_true.mpr hrest)
              hrest hΓ (by simp [ha, hΔ]) rfl
          refine ⟨.orR u₁ a (ndtOrList (b :: rest')) ⟨Γ, .or a (ndtOrList (b :: rest')) :: Δ⟩,
            TreeLNDT.isValid_orR hvu₁ List.mem_cons_self
              (by rw [hsequ₁]; intro _ h; exact h)
              (by rw [hsequ₁]; intro Y hY
                  rcases List.mem_cons.mp hY with rfl | hY'
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · rcases List.mem_cons.mp hY' with rfl | hY''
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ hY''))),
            by simp [TreeLNDT.allForm, hau₁, BDKSeq.allForm, hΓ, hΔ, NDTForm.isNormalForm,
              ha, hrest_or],
            rfl, ?_⟩
          have hor := ndtOrList_size_le (b :: rest')
          set G := (Γ.map NDTForm.size).sum + (Δ.map NDTForm.size).sum
          set S1 := 2 * ((b :: rest').map NDTForm.size).sum + (b :: rest').length +
            2 * ((Γ.map NDTForm.size).sum + (a.size + (Δ.map NDTForm.size).sum)) + 4
          set S2 := 2 * (a.size + ((b :: rest').map NDTForm.size).sum) +
            ((b :: rest').length + 1) + 2 * G + 4
          have hS12 : S1 ≤ S2 := by dsimp only [S1, S2, G]; omega
          have hmul : ((b :: rest').length + 1) * S1 ≤ ((b :: rest').length + 1) * S2 :=
            Nat.mul_le_mul_left _ hS12
          have hstep : (BDKSeq.mk Γ ((b :: rest') ++ (a :: Δ))).size NDTForm.size +
              (BDKSeq.mk Γ (.or a (ndtOrList (b :: rest')) :: Δ)).size NDTForm.size ≤ S2 := by
            simp only [BDKSeq.size, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
              NDTForm.size, S2, G] at hor ⊢
            omega
          simp only [TreeLNDT.size, List.length_cons, List.map_cons, List.sum_cons] at hszu₁ ⊢
          have hsz1 : u₁.size ≤ t.size +
              (BDKSeq.mk Γ ((b :: rest') ++ (a :: Δ))).size NDTForm.size +
              ((b :: rest').length + 1) * S1 := by
            simpa only [S1, List.length_cons, List.map_cons, List.sum_cons] using hszu₁
          have hgoal : ((b :: rest').length + 1 + 1) * S2 =
              ((b :: rest').length + 1) * S2 + S2 := by ring
          change u₁.size +
              (BDKSeq.mk Γ (.or a (ndtOrList (b :: rest')) :: Δ)).size NDTForm.size ≤
              t.size + ((b :: rest').length + 1 + 1) * S2
          rw [hgoal]; omega

/-- Helper: lift `D.toNDT, Γ ⟹ seqToNDT S` when `D.toNDT ∈ dtSeqDisjList S`. -/
private theorem treeLNDT_dt_mem_seqToNDT {n : Nat} (D : DTForm n) (S : BDKSeq (DTForm n))
    (Γ : List (NDTForm n)) (hΓ : Γ.all NDTForm.isNormalForm = true)
    (hmem : D.toNDT ∈ dtSeqDisjList S) :
    ∃ u : TreeLNDT n, u.isValid = true ∧ u.allForm NDTForm.isNormalForm = true ∧
      u.sequent = ⟨D.toNDT :: Γ, [seqToNDT S]⟩ ∧
      u.size ≤ 20 * (S.size DTForm.size + (Γ.map NDTForm.size).sum + 2) ^ 2 := by
  obtain ⟨hv0, _, hseq0, _, hsz0⟩ := treeLDT_id_spec D [] []
  have hsp := (treeLDT_id D [] []).toTreeLNDT_spec
  let t0 := TreeLNDT.struct (treeLDT_id D [] []).toTreeLNDT ⟨D.toNDT :: Γ, [D.toNDT]⟩
  obtain ⟨u, hvu, _, hau, hsequ, hszu⟩ :=
    treeLNDT_orList_right_lift (dtSeqDisjList S) D.toNDT (D.toNDT :: Γ) [] t0 hmem
      (TreeLNDT.isValid_struct (hsp.2.1 hv0)
        (by rw [hsp.1, hseq0]; intro X hX; simp [dtSeqToNDT] at hX; subst hX
            exact List.mem_cons_self)
        (by rw [hsp.1, hseq0]; intro Y hY; simp [dtSeqToNDT] at hY; subst hY
            exact List.mem_cons_self))
      (by simp [t0, TreeLNDT.allForm, hsp.2.2.2.1, BDKSeq.allForm, dt_toNDT_nf, hΓ])
      (dtSeqDisjList_isNormalForm S) (by simp [dt_toNDT_nf, hΓ]) rfl rfl
  refine ⟨u, hvu, hau, hsequ, ?_⟩
  obtain ⟨hs, hl⟩ := dtSeqDisjList_bounds S
  have hDsz : D.size ≤ S.size DTForm.size := by
    have := mem_sz_le_sum' NDTForm.size hmem
    simp only [DTForm.size_toNDT, hs, BDKSeq.size] at this ⊢; omega
  set M := S.size DTForm.size + (Γ.map NDTForm.size).sum + 2
  have hSpos := S.size_pos DTForm.size
  simp only [t0, TreeLNDT.size, hsp.2.2.2.2, BDKSeq.size, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, DTForm.size_toNDT, Nat.add_zero] at hsz0 hszu
  have h1 : 5 * D.size * (2 * D.size + 3) ≤ 10 * M ^ 2 + 15 * M := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 5 (show D.size ≤ M by omega))
      (show 2 * D.size + 3 ≤ 2 * M + 3 by omega)
    have : 5 * M * (2 * M + 3) = 10 * M ^ 2 + 15 * M := by ring
    omega
  have hs_le := dtSeqDisjList_sum_le S
  have h2 : (dtSeqDisjList S).length *
      (((dtSeqDisjList S).map NDTForm.size).sum + (dtSeqDisjList S).length +
        (D.size + (Γ.map NDTForm.size).sum) + 2) ≤ 3 * M ^ 2 := by
    have := Nat.mul_le_mul (show (dtSeqDisjList S).length ≤ M by omega)
      (show ((dtSeqDisjList S).map NDTForm.size).sum + (dtSeqDisjList S).length +
        (D.size + (Γ.map NDTForm.size).sum) + 2 ≤ 3 * M by omega)
    have : M * (3 * M) = 3 * M ^ 2 := by ring
    omega
  have hM3 : 19 * M ≤ 7 * M ^ 2 := by
    have : 3 ≤ M := by omega
    have : 3 * M ≤ M ^ 2 := by nlinarith
    omega
  omega

/-- Helper: derive `X, Y ⟹ seqToNDT S` for the 4 leaf cases in `decL`/`decR` gadgets. -/
private theorem treeLNDT_dec_pair_gadget {n : Nat} (A B : DTForm n) (p : Lit n)
    (S : BDKSeq (DTForm n)) (hmem : (DTForm.ite A p B).toNDT ∈ dtSeqDisjList S) :
    (∃ u : TreeLNDT n, u.isValid = true ∧ u.allForm NDTForm.isNormalForm = true ∧
      u.sequent = ⟨[A.toNDT, B.toNDT], [seqToNDT S]⟩ ∧
      u.size ≤ 40 * (S.size DTForm.size + 2) ^ 2) ∧
    (∃ u : TreeLNDT n, u.isValid = true ∧ u.allForm NDTForm.isNormalForm = true ∧
      u.sequent = ⟨[A.toNDT, .atom (negLit p)], [seqToNDT S]⟩ ∧
      u.size ≤ 40 * (S.size DTForm.size + 2) ^ 2) ∧
    (∃ u : TreeLNDT n, u.isValid = true ∧ u.allForm NDTForm.isNormalForm = true ∧
      u.sequent = ⟨[.atom p, B.toNDT], [seqToNDT S]⟩ ∧
      u.size ≤ 40 * (S.size DTForm.size + 2) ^ 2) ∧
    (∃ u : TreeLNDT n, u.isValid = true ∧ u.allForm NDTForm.isNormalForm = true ∧
      u.sequent = ⟨[.atom p, .atom (negLit p)], [seqToNDT S]⟩ ∧
      u.size ≤ 40 * (S.size DTForm.size + 2) ^ 2) := by
  obtain ⟨hs, hl⟩ := dtSeqDisjList_bounds S
  have hIsz : A.size + B.size + 1 ≤ S.size DTForm.size := by
    have := mem_sz_le_sum' NDTForm.size hmem
    simp only [DTForm.size_toNDT, DTForm.size, hs, BDKSeq.size] at this ⊢; omega
  set M := S.size DTForm.size + 2
  have hSpos := S.size_pos DTForm.size
  have hlift : ∀ (X Y : NDTForm n) (t : TreeLNDT n),
      t.isValid = true → t.allForm NDTForm.isNormalForm = true →
      X.isNormalForm = true → Y.isNormalForm = true →
      X.size + Y.size ≤ M →
      t.sequent = ⟨[X, Y], [(DTForm.ite A p B).toNDT]⟩ →
      t.size ≤ 30 * M ^ 2 →
      ∃ u : TreeLNDT n, u.isValid = true ∧ u.allForm NDTForm.isNormalForm = true ∧
        u.sequent = ⟨[X, Y], [seqToNDT S]⟩ ∧ u.size ≤ 40 * M ^ 2 := by
    intro X Y t hvt hat hX hY hXY hseq ht
    obtain ⟨u, hvu, _, hau, hsequ, hszu⟩ :=
      treeLNDT_orList_right_lift (dtSeqDisjList S) (DTForm.ite A p B).toNDT [X, Y] [] t hmem
        hvt hat (dtSeqDisjList_isNormalForm S) (by simp [hX, hY]) rfl hseq
    refine ⟨u, hvu, hau, hsequ, ?_⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hszu
    have hs_le := dtSeqDisjList_sum_le S
    have hmul : (dtSeqDisjList S).length *
        (((dtSeqDisjList S).map NDTForm.size).sum + (dtSeqDisjList S).length +
          (X.size + Y.size) + 2) ≤ 4 * M ^ 2 := by
      have := Nat.mul_le_mul (show (dtSeqDisjList S).length ≤ M by omega)
        (show ((dtSeqDisjList S).map NDTForm.size).sum + (dtSeqDisjList S).length +
          (X.size + Y.size) + 2 ≤ 4 * M by omega)
      have : M * (4 * M) = 4 * M ^ 2 := by ring
      omega
    omega
  have hM3 : 3 ≤ M := by omega
  have hMsq : 3 * M ≤ M ^ 2 := by
    have := Nat.mul_le_mul_right M hM3
    have : M * M = M ^ 2 := by ring
    omega
  obtain ⟨hvA, _, hseqA, _, hszA⟩ := treeLDT_id_spec A [] []
  obtain ⟨hvB, _, hseqB, _, hszB⟩ := treeLDT_id_spec B [] []
  have hspA := (treeLDT_id A [] []).toTreeLNDT_spec
  have hspB := (treeLDT_id B [] []).toTreeLNDT_spec
  have hszA' : (treeLDT_id A [] []).size ≤ 15 * M ^ 2 := by
    simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hszA
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 5 (show A.size ≤ M by omega))
      (show 2 * A.size + 3 ≤ 3 * M by omega)
    have : 5 * M * (3 * M) = 15 * M ^ 2 := by ring
    omega
  have hszB' : (treeLDT_id B [] []).size ≤ 15 * M ^ 2 := by
    simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hszB
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 5 (show B.size ≤ M by omega))
      (show 2 * B.size + 3 ≤ 3 * M by omega)
    have : 5 * M * (3 * M) = 15 * M ^ 2 := by ring
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · let t := TreeLNDT.decR (treeLDT_id A [] []).toTreeLNDT (treeLDT_id B [] []).toTreeLNDT
      A.toNDT B.toNDT p ⟨[A.toNDT, B.toNDT], [(DTForm.ite A p B).toNDT]⟩
    apply hlift A.toNDT B.toNDT t
    · exact TreeLNDT.isValid_decR (hspA.2.1 hvA) (hspB.2.1 hvB) List.mem_cons_self
        (by rw [hspA.1, hseqA]; intro X hX; simp [dtSeqToNDT] at hX; subst hX
            exact List.mem_cons_self)
        (by rw [hspA.1, hseqA]; intro Y hY; simp [dtSeqToNDT] at hY; subst hY
            exact List.mem_cons_self)
        (by rw [hspB.1, hseqB]; intro X hX; simp [dtSeqToNDT] at hX; subst hX
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (by rw [hspB.1, hseqB]; intro Y hY; simp [dtSeqToNDT] at hY; subst hY
            exact List.mem_cons_self)
    · simp only [t, TreeLNDT.allForm, hspA.2.2.2.1, hspB.2.2.2.1, BDKSeq.allForm,
        List.all_cons, List.all_nil, dt_toNDT_nf, Bool.and_self]
    · exact dt_toNDT_nf A
    · exact dt_toNDT_nf B
    · simp only [DTForm.size_toNDT]; omega
    · rfl
    · simp only [t, TreeLNDT.size, hspA.2.2.2.2, hspB.2.2.2.2, BDKSeq.size, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, DTForm.size_toNDT, DTForm.size, Nat.add_zero]
      have hsumAB : (treeLDT_id A [] []).size + (treeLDT_id B [] []).size ≤ 20 * M ^ 2 := by
        simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hszA hszB
        have : 5 * A.size * (2 * A.size + 3) + 5 * B.size * (2 * B.size + 3) ≤
            10 * (A.size + B.size) ^ 2 + 15 * (A.size + B.size) := by nlinarith
        have : (A.size + B.size) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      omega
  · let t := TreeLNDT.decR (treeLDT_id A [] []).toTreeLNDT
      (.axContra p ⟨[.atom p, .atom (negLit p)], [B.toNDT]⟩)
      A.toNDT B.toNDT p ⟨[A.toNDT, .atom (negLit p)], [(DTForm.ite A p B).toNDT]⟩
    apply hlift A.toNDT (.atom (negLit p)) t
    · exact TreeLNDT.isValid_decR (hspA.2.1 hvA) (by simp [TreeLNDT.isValid]) List.mem_cons_self
        (by rw [hspA.1, hseqA]; intro X hX; simp [dtSeqToNDT] at hX; subst hX
            exact List.mem_cons_self)
        (by rw [hspA.1, hseqA]; intro Y hY; simp [dtSeqToNDT] at hY; subst hY
            exact List.mem_cons_self)
        (by sub_t) (by sub_t)
    · simp only [t, TreeLNDT.allForm, hspA.2.2.2.1, BDKSeq.allForm, List.all_cons, List.all_nil,
        dt_toNDT_nf, NDTForm.isNormalForm, NDTForm.isDT, Bool.and_self]
    · exact dt_toNDT_nf A
    · simp [NDTForm.isNormalForm, NDTForm.isDT]
    · simp only [DTForm.size_toNDT, NDTForm.size]; omega
    · rfl
    · simp only [t, TreeLNDT.size, hspA.2.2.2.2, BDKSeq.size, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, DTForm.size_toNDT, DTForm.size, NDTForm.size, Nat.add_zero]
      omega
  · let t := TreeLNDT.decR (.axId p ⟨[.atom p], [A.toNDT, .atom p]⟩)
      (treeLDT_id B [] []).toTreeLNDT
      A.toNDT B.toNDT p ⟨[.atom p, B.toNDT], [(DTForm.ite A p B).toNDT]⟩
    apply hlift (.atom p) B.toNDT t
    · exact TreeLNDT.isValid_decR (by simp [TreeLNDT.isValid]) (hspB.2.1 hvB) List.mem_cons_self
        (by sub_t) (by sub_t)
        (by rw [hspB.1, hseqB]; intro X hX; simp [dtSeqToNDT] at hX; subst hX
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (by rw [hspB.1, hseqB]; intro Y hY; simp [dtSeqToNDT] at hY; subst hY
            exact List.mem_cons_self)
    · simp only [t, TreeLNDT.allForm, hspB.2.2.2.1, BDKSeq.allForm, List.all_cons, List.all_nil,
        dt_toNDT_nf, NDTForm.isNormalForm, NDTForm.isDT, Bool.and_self]
    · simp [NDTForm.isNormalForm, NDTForm.isDT]
    · exact dt_toNDT_nf B
    · simp only [DTForm.size_toNDT, NDTForm.size]; omega
    · rfl
    · simp only [t, TreeLNDT.size, hspB.2.2.2.2, BDKSeq.size, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, DTForm.size_toNDT, DTForm.size, NDTForm.size, Nat.add_zero]
      omega
  · refine ⟨.axContra p ⟨[.atom p, .atom (negLit p)], [seqToNDT S]⟩,
      by simp [TreeLNDT.isValid],
      by simp [TreeLNDT.allForm, BDKSeq.allForm, NDTForm.isNormalForm, NDTForm.isDT,
        seqToNDT_isNormalForm],
      rfl, ?_⟩
    have hss := seqToNDT_size_le S
    simp only [TreeLNDT.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, NDTForm.size, Nat.add_zero]
    omega

/-- Helper: eliminate `seqToNDT S₁` then `seqToNDT S₂` to prove
`seqToNDT S₁, seqToNDT S₂ ⟹ seqToNDT S` from per-pair branch derivations of size `≤ B`. -/
private theorem treeLNDT_seqToNDT_binary_elim {n : Nat} (B : Nat)
    (S₁ S₂ S : BDKSeq (DTForm n))
    (hbr : ∀ X ∈ dtSeqDisjList S₁, ∀ Y ∈ dtSeqDisjList S₂,
      ∃ u : TreeLNDT n, u.isValid = true ∧ u.allForm NDTForm.isNormalForm = true ∧
        u.sequent = ⟨[X, Y], [seqToNDT S]⟩ ∧ u.size ≤ B) :
    ∃ u : TreeLNDT n, u.isValid = true ∧ u.allForm NDTForm.isNormalForm = true ∧
      u.sequent = ⟨[seqToNDT S₁, seqToNDT S₂], [seqToNDT S]⟩ ∧
      u.size ≤ (S₁.size DTForm.size + 1) * (S₂.size DTForm.size + 1) *
        (B + 12 * (S₁.size DTForm.size + S₂.size DTForm.size + S.size DTForm.size + 2)) := by
  set M := S₁.size DTForm.size + S₂.size DTForm.size + S.size DTForm.size + 2
  obtain ⟨hs₁, hl₁⟩ := dtSeqDisjList_bounds S₁
  obtain ⟨hs₂, hl₂⟩ := dtSeqDisjList_bounds S₂
  have hS1sz := seqToNDT_size_le S₁; have hS2sz := seqToNDT_size_le S₂
  have hSsz := seqToNDT_size_le S
  have hB1 : ∀ X ∈ dtSeqDisjList S₁,
      ∃ t : TreeLNDT n, t.isValid = true ∧ t.allForm NDTForm.isNormalForm = true ∧
        t.sequent = ⟨[X, seqToNDT S₂], [seqToNDT S]⟩ ∧
        t.size ≤ (S₂.size DTForm.size + 1) * (B + 7 * M) := by
    intro X hX
    have hXnf := dtSeqDisjList_isNormalForm S₁ X hX
    have hXsz : X.size ≤ S₁.size DTForm.size := by
      have := mem_sz_le_sum' NDTForm.size hX; simp only [hs₁, BDKSeq.size] at this ⊢; omega
    obtain ⟨t₀, hvt₀, hat₀, hseqt₀, hszt₀⟩ :=
      treeLNDT_orList_elim_gen (B + 3 * M) (dtSeqDisjList S₂) [X] [seqToNDT S]
        (dtSeqDisjList_isNormalForm S₂) (by simp [hXnf]) (by simp [seqToNDT_isNormalForm])
        (fun Y hY => by
          obtain ⟨u, hvu, hau, hsequ, hszu⟩ := hbr X hX Y hY
          have hYsz : Y.size ≤ S₂.size DTForm.size := by
            have := mem_sz_le_sum' NDTForm.size hY; simp only [hs₂, BDKSeq.size] at this ⊢; omega
          refine ⟨.struct u ⟨[Y, X], [seqToNDT S]⟩,
            TreeLNDT.isValid_struct hvu (by rw [hsequ]; sub_t) (by rw [hsequ]; sub_t),
            by simp [TreeLNDT.allForm, hau, BDKSeq.allForm, hXnf,
              dtSeqDisjList_isNormalForm S₂ Y hY, seqToNDT_isNormalForm],
            rfl, ?_⟩
          simp only [TreeLNDT.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, Nat.add_zero]; omega)
    refine ⟨.struct t₀ ⟨[X, seqToNDT S₂], [seqToNDT S]⟩,
      TreeLNDT.isValid_struct hvt₀ (by rw [hseqt₀]; sub_t) (by rw [hseqt₀]; sub_t),
      by simp [TreeLNDT.allForm, hat₀, BDKSeq.allForm, hXnf, seqToNDT_isNormalForm],
      rfl, ?_⟩
    simp only [TreeLNDT.size, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero] at hszt₀ ⊢
    have hseqsz : (BDKSeq.mk [X, seqToNDT S₂] [seqToNDT S]).size NDTForm.size =
        X.size + (seqToNDT S₂).size + (seqToNDT S).size + 1 := by
      simp [BDKSeq.size]
    rw [hseqsz]
    have hs₂_le := dtSeqDisjList_sum_le S₂
    have hmul : (dtSeqDisjList S₂).length *
        (B + 3 * M + ((dtSeqDisjList S₂).map NDTForm.size).sum + (dtSeqDisjList S₂).length +
          X.size + (seqToNDT S).size + 2) ≤ S₂.size DTForm.size * (B + 7 * M) :=
      Nat.mul_le_mul hl₂ (by omega)
    have hring : (S₂.size DTForm.size + 1) * (B + 7 * M) =
        S₂.size DTForm.size * (B + 7 * M) + (B + 7 * M) := by ring
    omega
  obtain ⟨u, hvu, hau, hsequ, hszu⟩ :=
    treeLNDT_orList_elim_gen ((S₂.size DTForm.size + 1) * (B + 7 * M))
      (dtSeqDisjList S₁) [seqToNDT S₂] [seqToNDT S]
      (dtSeqDisjList_isNormalForm S₁) (by simp [seqToNDT_isNormalForm])
      (by simp [seqToNDT_isNormalForm]) hB1
  refine ⟨u, hvu, hau, hsequ, ?_⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hszu
  have hs₁_le := dtSeqDisjList_sum_le S₁
  have h1 : (S₂.size DTForm.size + 1) * (B + 7 * M) +
      ((dtSeqDisjList S₁).map NDTForm.size).sum + (dtSeqDisjList S₁).length +
      (seqToNDT S₂).size + (seqToNDT S).size + 2 ≤
      (S₂.size DTForm.size + 1) * (B + 12 * M) := by
    have hpos : 1 ≤ S₂.size DTForm.size + 1 := by omega
    have : 5 * M ≤ (S₂.size DTForm.size + 1) * (5 * M) := Nat.le_mul_of_pos_left _ hpos
    have : (S₂.size DTForm.size + 1) * (B + 12 * M) =
        (S₂.size DTForm.size + 1) * (B + 7 * M) + (S₂.size DTForm.size + 1) * (5 * M) := by ring
    omega
  have h2 := Nat.mul_le_mul hl₁ h1
  have htail : (seqToNDT S₂).size + (seqToNDT S).size + 2 ≤
      (S₂.size DTForm.size + 1) * (B + 12 * M) := by
    have hpos : 1 ≤ S₂.size DTForm.size + 1 := by omega
    have : 12 * M ≤ (S₂.size DTForm.size + 1) * (B + 12 * M) :=
      Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ hpos)
    omega
  have hring : (S₁.size DTForm.size + 1) * (S₂.size DTForm.size + 1) * (B + 12 * M) =
      S₁.size DTForm.size * ((S₂.size DTForm.size + 1) * (B + 12 * M)) +
      (S₂.size DTForm.size + 1) * (B + 12 * M) := by ring
  omega

/-- Local single-step `Tree-LNDT_NF` gadget simulating any valid `LDTStep` over `prev`: derives
`prev.map seqToNDT ⟹ seqToNDT s.sequent` of size `O(P^4)` where `P` bounds step and total sizes. -/
private theorem dagLDT_step_gadget {n : Nat} {prev : List (BDKSeq (DTForm n))} {s : LDTStep n}
    (hv : s.isValid prev = true)
    (P : Nat) (hS : s.sequent.size DTForm.size ≤ P)
    (hprev : ∀ S ∈ prev, S.size DTForm.size ≤ P)
    (hprevSum : (prev.map (fun S => (seqToNDT S).size)).sum ≤ 4 * P)
    (hP : 1 ≤ P) :
    ∃ t : TreeLNDT n, t.isValid = true ∧ t.allForm NDTForm.isNormalForm = true ∧
      t.sequent = ⟨prev.map seqToNDT, [seqToNDT s.sequent]⟩ ∧
      t.size ≤ 200 * (P + 2) ^ 4 := by
  have hprev_nf : (prev.map seqToNDT).all NDTForm.isNormalForm = true :=
    List.all_eq_true.mpr (fun X hX => by
      obtain ⟨S, _, rfl⟩ := List.mem_map.mp hX; exact seqToNDT_isNormalForm S)
  have hax : ∀ (S : BDKSeq (DTForm n)) (t₀ : TreeLNDT n),
      S.size DTForm.size ≤ P →
      t₀.isValid = true → t₀.allForm NDTForm.isNormalForm = true →
      t₀.sequent = ⟨[], dtSeqDisjList S⟩ →
      t₀.size ≤ 2 * P + 2 →
      ∃ t : TreeLNDT n, t.isValid = true ∧ t.allForm NDTForm.isNormalForm = true ∧
        t.sequent = ⟨prev.map seqToNDT, [seqToNDT S]⟩ ∧ t.size ≤ 200 * (P + 2) ^ 4 := by
    intro S t₀ hS' hvt₀ hat₀ hseqt₀ hszt₀
    obtain ⟨u, hvu, hau, hsequ, hszu⟩ :=
      treeLNDT_orList_intro (dtSeqDisjList S) [] [] t₀ hvt₀ hat₀
        (dtSeqDisjList_isNormalForm S) rfl rfl (by simpa using hseqt₀)
    refine ⟨.struct u ⟨prev.map seqToNDT, [seqToNDT S]⟩,
      TreeLNDT.isValid_struct hvu (by rw [hsequ]; intro _ h; cases h)
        (by rw [hsequ]; intro _ h; exact h),
      by simp [TreeLNDT.allForm, hau, BDKSeq.allForm, hprev_nf, seqToNDT_isNormalForm],
      rfl, ?_⟩
    obtain ⟨hs, hl⟩ := dtSeqDisjList_bounds S
    have hs_le := dtSeqDisjList_sum_le S
    have hSsz := seqToNDT_size_le S
    have hsum_eq : (List.map NDTForm.size (List.map seqToNDT prev)).sum =
        (prev.map (fun S => (seqToNDT S).size)).sum := by simp [List.map_map, Function.comp_def]
    simp only [TreeLNDT.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero, Nat.mul_zero, hsum_eq] at hszu ⊢
    have hmul : ((dtSeqDisjList S).length + 1) *
        (2 * ((dtSeqDisjList S).map NDTForm.size).sum + (dtSeqDisjList S).length + 4) ≤
        5 * (P + 2) ^ 2 := by
      have := Nat.mul_le_mul (show (dtSeqDisjList S).length + 1 ≤ P + 2 by omega)
        (show 2 * ((dtSeqDisjList S).map NDTForm.size).sum + (dtSeqDisjList S).length + 4 ≤
          5 * (P + 2) by omega)
      have : (P + 2) * (5 * (P + 2)) = 5 * (P + 2) ^ 2 := by ring
      omega
    have hpow2 : (P + 2) ^ 2 ≤ (P + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    have hpow1 : P + 2 ≤ (P + 2) ^ 4 := pow_le_pow_one_right (by omega) (by decide)
    omega
  have hpair_wrap : ∀ (S₁ S₂ S : BDKSeq (DTForm n)) (u : TreeLNDT n),
      S₁ ∈ prev → S₂ ∈ prev → S.size DTForm.size ≤ P →
      u.isValid = true → u.allForm NDTForm.isNormalForm = true →
      u.sequent = ⟨[seqToNDT S₁, seqToNDT S₂], [seqToNDT S]⟩ →
      u.size ≤ (S₁.size DTForm.size + 1) * (S₂.size DTForm.size + 1) *
        (50 * (P + 2) ^ 2 + 12 * (S₁.size DTForm.size + S₂.size DTForm.size + S.size DTForm.size + 2)) →
      ∃ t : TreeLNDT n, t.isValid = true ∧ t.allForm NDTForm.isNormalForm = true ∧
        t.sequent = ⟨prev.map seqToNDT, [seqToNDT S]⟩ ∧ t.size ≤ 200 * (P + 2) ^ 4 := by
    intro S₁ S₂ S u hS1m hS2m hS' hvu hau hsequ hszu
    have hS1P := hprev S₁ hS1m; have hS2P := hprev S₂ hS2m
    have hSsz := seqToNDT_size_le S
    refine ⟨.struct u ⟨prev.map seqToNDT, [seqToNDT S]⟩,
      TreeLNDT.isValid_struct hvu
        (by rw [hsequ]; intro X hX; simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
            rcases hX with rfl | rfl
            · exact List.mem_map_of_mem hS1m
            · exact List.mem_map_of_mem hS2m)
        (by rw [hsequ]; intro _ h; exact h),
      by simp [TreeLNDT.allForm, hau, BDKSeq.allForm, hprev_nf, seqToNDT_isNormalForm],
      rfl, ?_⟩
    simp only [TreeLNDT.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero]
    have hmul : (S₁.size DTForm.size + 1) * (S₂.size DTForm.size + 1) *
        (50 * (P + 2) ^ 2 + 12 * (S₁.size DTForm.size + S₂.size DTForm.size + S.size DTForm.size + 2)) ≤
        100 * (P + 2) ^ 4 := by
      have h1 : (S₁.size DTForm.size + 1) * (S₂.size DTForm.size + 1) ≤ (P + 2) ^ 2 := by
        have := Nat.mul_le_mul (show S₁.size DTForm.size + 1 ≤ P + 2 by omega)
          (show S₂.size DTForm.size + 1 ≤ P + 2 by omega)
        have : (P + 2) * (P + 2) = (P + 2) ^ 2 := by ring
        omega
      have h2 : 50 * (P + 2) ^ 2 +
          12 * (S₁.size DTForm.size + S₂.size DTForm.size + S.size DTForm.size + 2) ≤
          100 * (P + 2) ^ 2 := by nlinarith
      have := Nat.mul_le_mul h1 h2
      have : (P + 2) ^ 2 * (100 * (P + 2) ^ 2) = 100 * (P + 2) ^ 4 := by ring
      omega
    have htail : (List.map NDTForm.size (List.map seqToNDT prev)).sum + (seqToNDT S).size + 1 ≤
        100 * (P + 2) ^ 4 := by
      have hsum_eq : (List.map NDTForm.size (List.map seqToNDT prev)).sum =
          (prev.map (fun S => (seqToNDT S).size)).sum := by simp [List.map_map, Function.comp_def]
      rw [hsum_eq]
      have h14 : P + 2 ≤ (P + 2) ^ 4 := pow_le_pow_one_right (by omega) (by decide)
      omega
    omega
  have hpair_memL : ∀ (S₁ S₂ S : BDKSeq (DTForm n)) (X Y : NDTForm n),
      S₁.size DTForm.size ≤ P → S₂.size DTForm.size ≤ P → S.size DTForm.size ≤ P →
      X ∈ dtSeqDisjList S₁ → Y ∈ dtSeqDisjList S₂ → X ∈ dtSeqDisjList S →
      ∃ t : TreeLNDT n, t.isValid = true ∧ t.allForm NDTForm.isNormalForm = true ∧
        t.sequent = ⟨[X, Y], [seqToNDT S]⟩ ∧ t.size ≤ 50 * (P + 2) ^ 2 := by
    intro S₁ S₂ S X Y hS1P hS2P hS' hX hY hXS
    have hdt : ∃ D : DTForm n, X = D.toNDT := by
      rcases List.mem_append.mp hX with ha | hb
      · obtain ⟨D, _, rfl⟩ := List.mem_map.mp ha; exact ⟨D.neg, rfl⟩
      · obtain ⟨D, _, rfl⟩ := List.mem_map.mp hb; exact ⟨D, rfl⟩
    obtain ⟨D, rfl⟩ := hdt
    obtain ⟨t, hvt, hat, hseqt, hszt⟩ := treeLNDT_dt_mem_seqToNDT D S [] rfl hXS
    have hYnf := dtSeqDisjList_isNormalForm S₂ Y hY
    have hXsz : D.toNDT.size ≤ P := by
      have := mem_sz_le_sum' NDTForm.size hX
      obtain ⟨hs₁, _⟩ := dtSeqDisjList_bounds S₁
      simp only [hs₁, BDKSeq.size] at this hS1P ⊢; omega
    have hYsz : Y.size ≤ P := by
      have := mem_sz_le_sum' NDTForm.size hY
      obtain ⟨hs₂, _⟩ := dtSeqDisjList_bounds S₂
      simp only [hs₂, BDKSeq.size] at this hS2P ⊢; omega
    have hSsz := seqToNDT_size_le S
    refine ⟨.struct t ⟨[D.toNDT, Y], [seqToNDT S]⟩,
      TreeLNDT.isValid_struct hvt (by rw [hseqt]; sub_t) (by rw [hseqt]; sub_t),
      by simp [TreeLNDT.allForm, hat, BDKSeq.allForm, dt_toNDT_nf, hYnf, seqToNDT_isNormalForm],
      rfl, ?_⟩
    simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hszt
    simp only [TreeLNDT.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero]
    have hsq : (S.size DTForm.size + 2) ^ 2 ≤ (P + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h12 : P + 2 ≤ (P + 2) ^ 2 := pow_le_pow_one_right (by omega) (by decide)
    omega
  have hpair_memR : ∀ (S₁ S₂ S : BDKSeq (DTForm n)) (X Y : NDTForm n),
      S₁.size DTForm.size ≤ P → S₂.size DTForm.size ≤ P → S.size DTForm.size ≤ P →
      X ∈ dtSeqDisjList S₁ → Y ∈ dtSeqDisjList S₂ → Y ∈ dtSeqDisjList S →
      ∃ t : TreeLNDT n, t.isValid = true ∧ t.allForm NDTForm.isNormalForm = true ∧
        t.sequent = ⟨[X, Y], [seqToNDT S]⟩ ∧ t.size ≤ 50 * (P + 2) ^ 2 := by
    intro S₁ S₂ S X Y hS1P hS2P hS' hX hY hYS
    have hdt : ∃ D : DTForm n, Y = D.toNDT := by
      rcases List.mem_append.mp hY with ha | hb
      · obtain ⟨D, _, rfl⟩ := List.mem_map.mp ha; exact ⟨D.neg, rfl⟩
      · obtain ⟨D, _, rfl⟩ := List.mem_map.mp hb; exact ⟨D, rfl⟩
    obtain ⟨D, rfl⟩ := hdt
    obtain ⟨t, hvt, hat, hseqt, hszt⟩ := treeLNDT_dt_mem_seqToNDT D S [] rfl hYS
    have hXnf := dtSeqDisjList_isNormalForm S₁ X hX
    have hXsz : X.size ≤ P := by
      have := mem_sz_le_sum' NDTForm.size hX
      obtain ⟨hs₁, _⟩ := dtSeqDisjList_bounds S₁
      simp only [hs₁, BDKSeq.size] at this hS1P ⊢; omega
    have hYsz : D.toNDT.size ≤ P := by
      have := mem_sz_le_sum' NDTForm.size hY
      obtain ⟨hs₂, _⟩ := dtSeqDisjList_bounds S₂
      simp only [hs₂, BDKSeq.size] at this hS2P ⊢; omega
    have hSsz := seqToNDT_size_le S
    refine ⟨.struct t ⟨[X, D.toNDT], [seqToNDT S]⟩,
      TreeLNDT.isValid_struct hvt (by rw [hseqt]; sub_t) (by rw [hseqt]; sub_t),
      by simp [TreeLNDT.allForm, hat, BDKSeq.allForm, dt_toNDT_nf, hXnf, seqToNDT_isNormalForm],
      rfl, ?_⟩
    simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hszt
    simp only [TreeLNDT.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero]
    have hsq : (S.size DTForm.size + 2) ^ 2 ≤ (P + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h12 : P + 2 ≤ (P + 2) ^ 2 := pow_le_pow_one_right (by omega) (by decide)
    omega
  cases s with
  | axId p S =>
      dsimp only [LDTStep.sequent] at hS
      simp only [LDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have h1 : (NDTForm.atom (negLit p)) ∈ dtSeqDisjList S :=
        List.mem_append_left _ (by
          simpa [DTForm.neg, DTForm.toNDT] using
            List.mem_map_of_mem (f := fun D : DTForm n => D.neg.toNDT) hv.1)
      have h2 : (NDTForm.atom p) ∈ dtSeqDisjList S :=
        List.mem_append_right _ (by
          simpa [DTForm.toNDT] using List.mem_map_of_mem (f := DTForm.toNDT) hv.2)
      have hs_le := dtSeqDisjList_sum_le S
      exact hax S (.axEM p ⟨[], dtSeqDisjList S⟩) hS
        (by simp only [TreeLNDT.isValid, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h2, h1⟩)
        (by simp only [TreeLNDT.allForm, BDKSeq.allForm, List.all_nil, Bool.true_and]
            exact List.all_eq_true.mpr (dtSeqDisjList_isNormalForm S))
        rfl (by simp only [TreeLNDT.size, BDKSeq.size, List.map_nil, List.sum_nil, Nat.zero_add]; omega)
  | axEM p S =>
      dsimp only [LDTStep.sequent] at hS
      simp only [LDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have h1 : (NDTForm.atom p) ∈ dtSeqDisjList S :=
        List.mem_append_right _ (by
          simpa [DTForm.toNDT] using List.mem_map_of_mem (f := DTForm.toNDT) hv.1)
      have h2 : (NDTForm.atom (negLit p)) ∈ dtSeqDisjList S :=
        List.mem_append_right _ (by
          simpa [DTForm.toNDT] using List.mem_map_of_mem (f := DTForm.toNDT) hv.2)
      have hs_le := dtSeqDisjList_sum_le S
      exact hax S (.axEM p ⟨[], dtSeqDisjList S⟩) hS
        (by simp only [TreeLNDT.isValid, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, h2⟩)
        (by simp only [TreeLNDT.allForm, BDKSeq.allForm, List.all_nil, Bool.true_and]
            exact List.all_eq_true.mpr (dtSeqDisjList_isNormalForm S))
        rfl (by simp only [TreeLNDT.size, BDKSeq.size, List.map_nil, List.sum_nil, Nat.zero_add]; omega)
  | axContra p S =>
      dsimp only [LDTStep.sequent] at hS
      simp only [LDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have h1 : (NDTForm.atom (negLit p)) ∈ dtSeqDisjList S :=
        List.mem_append_left _ (by
          simpa [DTForm.neg, DTForm.toNDT] using
            List.mem_map_of_mem (f := fun D : DTForm n => D.neg.toNDT) hv.1)
      have h2 : (NDTForm.atom p) ∈ dtSeqDisjList S :=
        List.mem_append_left _ (by
          simpa [DTForm.neg, DTForm.toNDT, negLit_negLit] using
            List.mem_map_of_mem (f := fun D : DTForm n => D.neg.toNDT) hv.2)
      have hs_le := dtSeqDisjList_sum_le S
      exact hax S (.axEM p ⟨[], dtSeqDisjList S⟩) hS
        (by simp only [TreeLNDT.isValid, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h2, h1⟩)
        (by simp only [TreeLNDT.allForm, BDKSeq.allForm, List.all_nil, Bool.true_and]
            exact List.all_eq_true.mpr (dtSeqDisjList_isNormalForm S))
        rfl (by simp only [TreeLNDT.size, BDKSeq.size, List.map_nil, List.sum_nil, Nat.zero_add]; omega)
  | axFalse S =>
      dsimp only [LDTStep.sequent] at hS
      simp only [LDTStep.isValid, decide_eq_true_eq] at hv
      have h1 : (NDTForm.const true) ∈ dtSeqDisjList S :=
        List.mem_append_left _ (by
          simpa [DTForm.neg, DTForm.toNDT] using
            List.mem_map_of_mem (f := fun D : DTForm n => D.neg.toNDT) hv)
      have hs_le := dtSeqDisjList_sum_le S
      exact hax S (.axTrue ⟨[], dtSeqDisjList S⟩) hS
        (by simp only [TreeLNDT.isValid, decide_eq_true_eq]; exact h1)
        (by simp only [TreeLNDT.allForm, BDKSeq.allForm, List.all_nil, Bool.true_and]
            exact List.all_eq_true.mpr (dtSeqDisjList_isNormalForm S))
        rfl (by simp only [TreeLNDT.size, BDKSeq.size, List.map_nil, List.sum_nil, Nat.zero_add]; omega)
  | axTrue S =>
      dsimp only [LDTStep.sequent] at hS
      simp only [LDTStep.isValid, decide_eq_true_eq] at hv
      have h1 : (NDTForm.const true) ∈ dtSeqDisjList S :=
        List.mem_append_right _ (by
          simpa [DTForm.toNDT] using List.mem_map_of_mem (f := DTForm.toNDT) hv)
      have hs_le := dtSeqDisjList_sum_le S
      exact hax S (.axTrue ⟨[], dtSeqDisjList S⟩) hS
        (by simp only [TreeLNDT.isValid, decide_eq_true_eq]; exact h1)
        (by simp only [TreeLNDT.allForm, BDKSeq.allForm, List.all_nil, Bool.true_and]
            exact List.all_eq_true.mpr (dtSeqDisjList_isNormalForm S))
        rfl (by simp only [TreeLNDT.size, BDKSeq.size, List.map_nil, List.sum_nil, Nat.zero_add]; omega)
  | struct i S =>
      dsimp only [LDTStep.sequent] at hS
      dsimp only [LDTStep.isValid] at hv
      cases h1 : prev[i]? with
      | none => rw [h1] at hv; cases hv
      | some S₁ =>
          rw [h1] at hv; simp only [Bool.and_eq_true, listSubBool_eq_true_iff] at hv
          have hS1m : S₁ ∈ prev := List.mem_of_getElem? h1
          have hS1P := hprev S₁ hS1m
          obtain ⟨u, hvu, hau, hsequ, hszu⟩ :=
            treeLNDT_orList_elim_gen (20 * (P + 2) ^ 2) (dtSeqDisjList S₁) [] [seqToNDT S]
              (dtSeqDisjList_isNormalForm S₁) rfl (by simp [seqToNDT_isNormalForm])
              (fun X hX => by
                have hXmem : X ∈ dtSeqDisjList S := by
                  rcases List.mem_append.mp hX with ha | hb
                  · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp ha
                    exact List.mem_append_left _ (List.mem_map_of_mem (hv.1 D hD))
                  · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hb
                    exact List.mem_append_right _ (List.mem_map_of_mem (hv.2 D hD))
                rcases List.mem_append.mp hX with ha | hb
                · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp ha
                  obtain ⟨t, hvt, hat, hseqt, hszt⟩ := treeLNDT_dt_mem_seqToNDT D.neg S [] rfl hXmem
                  exact ⟨t, hvt, hat, hseqt, Nat.le_trans hszt (by
                    simp only [List.map_nil, List.sum_nil, Nat.add_zero]
                    exact Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left (by omega) 2))⟩
                · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hb
                  obtain ⟨t, hvt, hat, hseqt, hszt⟩ := treeLNDT_dt_mem_seqToNDT D S [] rfl hXmem
                  exact ⟨t, hvt, hat, hseqt, Nat.le_trans hszt (by
                    simp only [List.map_nil, List.sum_nil, Nat.add_zero]
                    exact Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left (by omega) 2))⟩)
          refine ⟨.struct u ⟨prev.map seqToNDT, [seqToNDT S]⟩,
            TreeLNDT.isValid_struct hvu
              (by rw [hsequ]; intro X hX; obtain rfl := List.mem_singleton.mp hX
                  exact List.mem_map_of_mem hS1m)
              (by rw [hsequ]; intro _ h; exact h),
            by simp [TreeLNDT.allForm, hau, BDKSeq.allForm, hprev_nf, seqToNDT_isNormalForm],
            rfl, ?_⟩
          obtain ⟨hs₁, hl₁⟩ := dtSeqDisjList_bounds S₁
          have hs₁_le := dtSeqDisjList_sum_le S₁
          have hSsz := seqToNDT_size_le S
          have hsum_eq : (List.map NDTForm.size (List.map seqToNDT prev)).sum =
              (prev.map (fun S => (seqToNDT S).size)).sum := by simp [List.map_map, Function.comp_def]
          simp only [TreeLNDT.size, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, Nat.add_zero, hsum_eq] at hszu ⊢
          have hS' : S.size DTForm.size ≤ P := hS
          have hmul : (dtSeqDisjList S₁).length *
              (20 * (P + 2) ^ 2 + ((dtSeqDisjList S₁).map NDTForm.size).sum +
                (dtSeqDisjList S₁).length + (seqToNDT S).size + 2) ≤ 25 * (P + 2) ^ 3 := by
            have h12 : P + 2 ≤ (P + 2) ^ 2 := pow_le_pow_one_right (by omega) (by decide)
            have hle : 20 * (P + 2) ^ 2 + ((dtSeqDisjList S₁).map NDTForm.size).sum +
                (dtSeqDisjList S₁).length + (seqToNDT S).size + 2 ≤ 25 * (P + 2) ^ 2 := by omega
            have := Nat.mul_le_mul (show (dtSeqDisjList S₁).length ≤ P + 2 by omega) hle
            have : (P + 2) * (25 * (P + 2) ^ 2) = 25 * (P + 2) ^ 3 := by ring
            omega
          have h34 : (P + 2) ^ 3 ≤ (P + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
          have h14 : P + 2 ≤ (P + 2) ^ 4 := pow_le_pow_one_right (by omega) (by decide)
          omega
  | cut i₁ i₂ A S =>
      dsimp only [LDTStep.isValid] at hv
      cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
      rw [h1, h2] at hv; simp only [Bool.and_eq_true, listSubBool_eq_true_iff] at hv
      have hS1m : S₁ ∈ prev := List.mem_of_getElem? h1
      have hS2m : S₂ ∈ prev := List.mem_of_getElem? h2
      have hS1P := hprev S₁ hS1m; have hS2P := hprev S₂ hS2m
      obtain ⟨u, hvu, hau, hsequ, hszu⟩ :=
        treeLNDT_seqToNDT_binary_elim (50 * (P + 2) ^ 2) S₁ S₂ S (fun X hX Y hY => by
          have hXmem_or : X ∈ dtSeqDisjList S ∨ X = A.toNDT := by
            rcases List.mem_append.mp hX with ha | hb
            · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp ha
              exact Or.inl (List.mem_append_left _ (List.mem_map_of_mem (hv.1.1.1 D hD)))
            · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hb
              rcases List.mem_cons.mp (hv.1.1.2 D hD) with rfl | hDs
              · exact Or.inr rfl
              · exact Or.inl (List.mem_append_right _ (List.mem_map_of_mem hDs))
          have hYmem_or : Y ∈ dtSeqDisjList S ∨ Y = A.neg.toNDT := by
            rcases List.mem_append.mp hY with ha | hb
            · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp ha
              rcases List.mem_cons.mp (hv.1.2 D hD) with rfl | hDa
              · exact Or.inr rfl
              · exact Or.inl (List.mem_append_left _ (List.mem_map_of_mem hDa))
            · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hb
              exact Or.inl (List.mem_append_right _ (List.mem_map_of_mem (hv.2 D hD)))
          rcases hXmem_or with hXS | rfl
          · exact hpair_memL S₁ S₂ S X Y hS1P hS2P hS hX hY hXS
          · rcases hYmem_or with hYS | rfl
            · exact hpair_memR S₁ S₂ S A.toNDT Y hS1P hS2P hS hX hY hYS
            · obtain ⟨hvc, _, hseqc, hszc⟩ := treeLDT_contra_spec A [] []
              have hsp := (treeLDT_contra A [] []).toTreeLNDT_spec
              have hAsz : A.size ≤ P := by
                have := mem_sz_le_sum' NDTForm.size hX
                obtain ⟨hs₁, _⟩ := dtSeqDisjList_bounds S₁
                simp only [DTForm.size_toNDT, hs₁, BDKSeq.size] at this hS1P ⊢; omega
              have hSsz := seqToNDT_size_le S
              refine ⟨.struct (treeLDT_contra A [] []).toTreeLNDT ⟨[A.toNDT, A.neg.toNDT], [seqToNDT S]⟩,
                TreeLNDT.isValid_struct (hsp.2.1 hvc)
                  (by rw [hsp.1, hseqc]; intro Z hZ; simp [dtSeqToNDT] at hZ; rcases hZ with rfl | rfl <;> simp)
                  (by rw [hsp.1, hseqc]; intro _ h; cases h),
                by simp [TreeLNDT.allForm, hsp.2.2.2.1, BDKSeq.allForm, dt_toNDT_nf,
                  seqToNDT_isNormalForm],
                rfl, ?_⟩
              simp only [TreeLNDT.size, hsp.2.2.2.2, BDKSeq.size, List.map_cons, List.map_nil,
                List.sum_cons, List.sum_nil, DTForm.size_toNDT, DTForm.size_neg, Nat.add_zero] at hszc ⊢
              have hS' : S.size DTForm.size ≤ P := hS
              have hA1 : 5 * A.size * (2 * A.size + 3) ≤ 15 * (P + 2) ^ 2 := by
                have := Nat.mul_le_mul (Nat.mul_le_mul_left 5 (show A.size ≤ P + 2 by omega))
                  (show 2 * A.size + 3 ≤ 3 * (P + 2) by omega)
                have : 5 * (P + 2) * (3 * (P + 2)) = 15 * (P + 2) ^ 2 := by ring
                omega
              have h12 : P + 2 ≤ (P + 2) ^ 2 := pow_le_pow_one_right (by omega) (by decide)
              omega)
      exact hpair_wrap S₁ S₂ S u hS1m hS2m hS hvu hau hsequ hszu
  | decL i₁ i₂ A B p S =>
      dsimp only [LDTStep.isValid] at hv
      cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
      rw [h1, h2] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      have hS1m : S₁ ∈ prev := List.mem_of_getElem? h1
      have hS2m : S₂ ∈ prev := List.mem_of_getElem? h2
      have hS1P := hprev S₁ hS1m; have hS2P := hprev S₂ hS2m
      have hImem : (DTForm.ite A.neg p B.neg).toNDT ∈ dtSeqDisjList S :=
        List.mem_append_left _ (by
          simpa [DTForm.neg] using
            List.mem_map_of_mem (f := fun D : DTForm n => D.neg.toNDT) hv.1.1.1.1)
      obtain ⟨gAB, gAp, gpB, gpp⟩ := treeLNDT_dec_pair_gadget A.neg B.neg p S hImem
      obtain ⟨u, hvu, hau, hsequ, hszu⟩ :=
        treeLNDT_seqToNDT_binary_elim (50 * (P + 2) ^ 2) S₁ S₂ S (fun X hX Y hY => by
          have hXmem : X ∈ dtSeqDisjList S ∨ X = A.neg.toNDT ∨ X = .atom p := by
            rcases List.mem_append.mp hX with ha | hb
            · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp ha
              rcases List.mem_cons.mp (hv.1.1.1.2 D hD) with rfl | hDa
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl (List.mem_append_left _ (List.mem_map_of_mem hDa))
            · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hb
              rcases List.mem_cons.mp (hv.1.1.2 D hD) with rfl | hDs
              · exact Or.inr (Or.inr rfl)
              · exact Or.inl (List.mem_append_right _ (List.mem_map_of_mem hDs))
          have hYmem : Y ∈ dtSeqDisjList S ∨ Y = B.neg.toNDT ∨ Y = .atom (negLit p) := by
            rcases List.mem_append.mp hY with ha | hb
            · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp ha
              rcases List.mem_cons.mp (hv.1.2 D hD) with rfl | hDa
              · exact Or.inr (Or.inr (by simp [DTForm.neg, DTForm.toNDT]))
              · rcases List.mem_cons.mp hDa with rfl | hDa'
                · exact Or.inr (Or.inl rfl)
                · exact Or.inl (List.mem_append_left _ (List.mem_map_of_mem hDa'))
            · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hb
              exact Or.inl (List.mem_append_right _ (List.mem_map_of_mem (hv.2 D hD)))
          have hS' : S.size DTForm.size ≤ P := hS
          have hsq : 40 * (S.size DTForm.size + 2) ^ 2 ≤ 50 * (P + 2) ^ 2 := by
            have := Nat.pow_le_pow_left (show S.size DTForm.size + 2 ≤ P + 2 by omega) 2; omega
          rcases hXmem with hXS | rfl | rfl
          · exact hpair_memL S₁ S₂ S X Y hS1P hS2P hS hX hY hXS
          · rcases hYmem with hYS | rfl | rfl
            · exact hpair_memR S₁ S₂ S A.neg.toNDT Y hS1P hS2P hS hX hY hYS
            · obtain ⟨t, hvt, hat, hseqt, hszt⟩ := gAB; exact ⟨t, hvt, hat, hseqt, by omega⟩
            · obtain ⟨t, hvt, hat, hseqt, hszt⟩ := gAp; exact ⟨t, hvt, hat, hseqt, by omega⟩
          · rcases hYmem with hYS | rfl | rfl
            · exact hpair_memR S₁ S₂ S (.atom p) Y hS1P hS2P hS hX hY hYS
            · obtain ⟨t, hvt, hat, hseqt, hszt⟩ := gpB; exact ⟨t, hvt, hat, hseqt, by omega⟩
            · obtain ⟨t, hvt, hat, hseqt, hszt⟩ := gpp; exact ⟨t, hvt, hat, hseqt, by omega⟩)
      exact hpair_wrap S₁ S₂ S u hS1m hS2m hS hvu hau hsequ hszu
  | decR i₁ i₂ A B p S =>
      dsimp only [LDTStep.isValid] at hv
      cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
      rw [h1, h2] at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      have hS1m : S₁ ∈ prev := List.mem_of_getElem? h1
      have hS2m : S₂ ∈ prev := List.mem_of_getElem? h2
      have hS1P := hprev S₁ hS1m; have hS2P := hprev S₂ hS2m
      have hImem : (DTForm.ite A p B).toNDT ∈ dtSeqDisjList S :=
        List.mem_append_right _ (List.mem_map_of_mem hv.1.1.1.1)
      obtain ⟨gAB, gAp, gpB, gpp⟩ := treeLNDT_dec_pair_gadget A B p S hImem
      obtain ⟨u, hvu, hau, hsequ, hszu⟩ :=
        treeLNDT_seqToNDT_binary_elim (50 * (P + 2) ^ 2) S₁ S₂ S (fun X hX Y hY => by
          have hXmem : X ∈ dtSeqDisjList S ∨ X = A.toNDT ∨ X = .atom p := by
            rcases List.mem_append.mp hX with ha | hb
            · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp ha
              exact Or.inl (List.mem_append_left _ (List.mem_map_of_mem (hv.1.1.1.2 D hD)))
            · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hb
              rcases List.mem_cons.mp (hv.1.1.2 D hD) with rfl | hDs
              · exact Or.inr (Or.inl rfl)
              · rcases List.mem_cons.mp hDs with rfl | hDs'
                · exact Or.inr (Or.inr rfl)
                · exact Or.inl (List.mem_append_right _ (List.mem_map_of_mem hDs'))
          have hYmem : Y ∈ dtSeqDisjList S ∨ Y = B.toNDT ∨ Y = .atom (negLit p) := by
            rcases List.mem_append.mp hY with ha | hb
            · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp ha
              rcases List.mem_cons.mp (hv.1.2 D hD) with rfl | hDa
              · exact Or.inr (Or.inr (by simp [DTForm.neg, DTForm.toNDT]))
              · exact Or.inl (List.mem_append_left _ (List.mem_map_of_mem hDa))
            · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hb
              rcases List.mem_cons.mp (hv.2 D hD) with rfl | hDs
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl (List.mem_append_right _ (List.mem_map_of_mem hDs))
          have hS' : S.size DTForm.size ≤ P := hS
          have hsq : 40 * (S.size DTForm.size + 2) ^ 2 ≤ 50 * (P + 2) ^ 2 := by
            have := Nat.pow_le_pow_left (show S.size DTForm.size + 2 ≤ P + 2 by omega) 2; omega
          rcases hXmem with hXS | rfl | rfl
          · exact hpair_memL S₁ S₂ S X Y hS1P hS2P hS hX hY hXS
          · rcases hYmem with hYS | rfl | rfl
            · exact hpair_memR S₁ S₂ S A.toNDT Y hS1P hS2P hS hX hY hYS
            · obtain ⟨t, hvt, hat, hseqt, hszt⟩ := gAB; exact ⟨t, hvt, hat, hseqt, by omega⟩
            · obtain ⟨t, hvt, hat, hseqt, hszt⟩ := gAp; exact ⟨t, hvt, hat, hseqt, by omega⟩
          · rcases hYmem with hYS | rfl | rfl
            · exact hpair_memR S₁ S₂ S (.atom p) Y hS1P hS2P hS hX hY hYS
            · obtain ⟨t, hvt, hat, hseqt, hszt⟩ := gpB; exact ⟨t, hvt, hat, hseqt, by omega⟩
            · obtain ⟨t, hvt, hat, hseqt, hszt⟩ := gpp; exact ⟨t, hvt, hat, hseqt, by omega⟩)
      exact hpair_wrap S₁ S₂ S u hS1m hS2m hS hvu hau hsequ hszu

/-- **Theorem 4.7, forward direction (Buss–Das–Knop 2020):** Every DAG `LDT` proof of a `DTForm`
sequent `goal` translates into a polynomial-size normal-form `Tree-LNDT` proof of `dtSeqToNDT goal`
of size `≤ 300 * (π.size + 2) ^ 5`. -/
theorem dagLDT_to_treeLNDT {n : Nat} {goal : BDKSeq (DTForm n)} (π : LDTProof goal) :
    ∃ t : TreeLNDT n, t.isValid = true ∧ t.allForm NDTForm.isNormalForm = true ∧
      t.sequent = dtSeqToNDT goal ∧ t.size ≤ 300 * (π.size + 2) ^ 5 := by
  have hgoal_le : goal.size DTForm.size ≤ π.size := by
    simpa [LDTProof.size, π.last_eq] using
      mem_sz_le_sum' (fun s : LDTStep n => s.sequent.size DTForm.size) (List.getLast_mem π.nonempty)
  have hPpos : 1 ≤ π.size := Nat.le_trans (goal.size_pos DTForm.size) hgoal_le
  -- Base: seqToNDT goal, goal.ant' ⟹ goal.suc'
  have hbase : ∃ t : TreeLNDT n, t.isValid = true ∧ t.allForm NDTForm.isNormalForm = true ∧
      t.sequent = ⟨seqToNDT goal :: goal.ant.map DTForm.toNDT, goal.suc.map DTForm.toNDT⟩ ∧
      t.size ≤ 50 * (π.size + 2) ^ 3 := by
    have hant_nf : (goal.ant.map DTForm.toNDT).all NDTForm.isNormalForm = true :=
      List.all_eq_true.mpr (fun X hX => by
        obtain ⟨D, _, rfl⟩ := List.mem_map.mp hX; exact dt_toNDT_nf D)
    have hsuc_nf : (goal.suc.map DTForm.toNDT).all NDTForm.isNormalForm = true :=
      List.all_eq_true.mpr (fun X hX => by
        obtain ⟨D, _, rfl⟩ := List.mem_map.mp hX; exact dt_toNDT_nf D)
    obtain ⟨u, hvu, hau, hsequ, hszu⟩ :=
      treeLNDT_orList_elim_gen (25 * (π.size + 2) ^ 2) (dtSeqDisjList goal)
        (goal.ant.map DTForm.toNDT) (goal.suc.map DTForm.toNDT)
        (dtSeqDisjList_isNormalForm goal) hant_nf hsuc_nf (fun X hX => by
          rcases List.mem_append.mp hX with ha | hb
          · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp ha
            obtain ⟨hvc, _, hseqc, hszc⟩ := treeLDT_contra_spec D [] []
            have hsp := (treeLDT_contra D [] []).toTreeLNDT_spec
            have hDsz : D.size ≤ π.size := by
              have := mem_sz_le_sum' DTForm.size hD
              simp only [BDKSeq.size] at hgoal_le; omega
            refine ⟨.struct (treeLDT_contra D [] []).toTreeLNDT
                ⟨D.neg.toNDT :: goal.ant.map DTForm.toNDT, goal.suc.map DTForm.toNDT⟩,
              TreeLNDT.isValid_struct (hsp.2.1 hvc)
                (by rw [hsp.1, hseqc]; intro Z hZ; simp [dtSeqToNDT] at hZ
                    rcases hZ with rfl | rfl
                    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hD)
                    · exact List.mem_cons_self)
                (by rw [hsp.1, hseqc]; intro _ h; cases h),
              by simp [TreeLNDT.allForm, hsp.2.2.2.1, BDKSeq.allForm, dt_toNDT_nf,
                hant_nf, hsuc_nf],
              rfl, ?_⟩
            have hgsz : (dtSeqToNDT goal).size NDTForm.size = goal.size DTForm.size :=
              dtSeqToNDT_size goal
            simp only [TreeLNDT.size, hsp.2.2.2.2, BDKSeq.size, List.map_cons, List.sum_cons,
              List.map_nil, List.sum_nil, DTForm.size_toNDT, DTForm.size_neg, Nat.add_zero] at hszc hgsz ⊢
            simp only [dtSeqToNDT, BDKSeq.size] at hgsz hgoal_le
            have hD1 : 5 * D.size * (2 * D.size + 3) ≤ 15 * (π.size + 2) ^ 2 := by
              have := Nat.mul_le_mul (Nat.mul_le_mul_left 5 (show D.size ≤ π.size + 2 by omega))
                (show 2 * D.size + 3 ≤ 3 * (π.size + 2) by omega)
              have : 5 * (π.size + 2) * (3 * (π.size + 2)) = 15 * (π.size + 2) ^ 2 := by ring
              omega
            have h12 : π.size + 2 ≤ (π.size + 2) ^ 2 := pow_le_pow_one_right (by omega) (by decide)
            omega
          · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hb
            obtain ⟨hvi, _, hseqi, _, hszi⟩ := treeLDT_id_spec D [] []
            have hsp := (treeLDT_id D [] []).toTreeLNDT_spec
            have hDsz : D.size ≤ π.size := by
              have := mem_sz_le_sum' DTForm.size hD
              simp only [BDKSeq.size] at hgoal_le; omega
            refine ⟨.struct (treeLDT_id D [] []).toTreeLNDT
                ⟨D.toNDT :: goal.ant.map DTForm.toNDT, goal.suc.map DTForm.toNDT⟩,
              TreeLNDT.isValid_struct (hsp.2.1 hvi)
                (by rw [hsp.1, hseqi]; intro Z hZ; simp [dtSeqToNDT] at hZ; subst hZ
                    exact List.mem_cons_self)
                (by rw [hsp.1, hseqi]; intro Z hZ; simp [dtSeqToNDT] at hZ; subst hZ
                    exact List.mem_map_of_mem hD),
              by simp [TreeLNDT.allForm, hsp.2.2.2.1, BDKSeq.allForm, dt_toNDT_nf,
                hant_nf, hsuc_nf],
              rfl, ?_⟩
            have hgsz : (dtSeqToNDT goal).size NDTForm.size = goal.size DTForm.size :=
              dtSeqToNDT_size goal
            simp only [TreeLNDT.size, hsp.2.2.2.2, BDKSeq.size, List.map_cons, List.sum_cons,
              List.map_nil, List.sum_nil, DTForm.size_toNDT, Nat.add_zero] at hszi hgsz ⊢
            simp only [dtSeqToNDT, BDKSeq.size] at hgsz hgoal_le
            have hD1 : 5 * D.size * (2 * D.size + 3) ≤ 15 * (π.size + 2) ^ 2 := by
              have := Nat.mul_le_mul (Nat.mul_le_mul_left 5 (show D.size ≤ π.size + 2 by omega))
                (show 2 * D.size + 3 ≤ 3 * (π.size + 2) by omega)
              have : 5 * (π.size + 2) * (3 * (π.size + 2)) = 15 * (π.size + 2) ^ 2 := by ring
              omega
            have h12 : π.size + 2 ≤ (π.size + 2) ^ 2 := pow_le_pow_one_right (by omega) (by decide)
            omega)
    refine ⟨u, hvu, hau, hsequ, ?_⟩
    obtain ⟨hs, hl⟩ := dtSeqDisjList_bounds goal
    have hs_le := dtSeqDisjList_sum_le goal
    have hgsz : (dtSeqToNDT goal).size NDTForm.size = goal.size DTForm.size := dtSeqToNDT_size goal
    have h12 : π.size + 2 ≤ (π.size + 2) ^ 2 := pow_le_pow_one_right (by omega) (by decide)
    have hsum_goal : ((goal.ant.map DTForm.toNDT).map NDTForm.size).sum +
        ((goal.suc.map DTForm.toNDT).map NDTForm.size).sum ≤ goal.size DTForm.size := by
      simp only [dtSeqToNDT, BDKSeq.size] at hgsz; simp only [BDKSeq.size]; omega
    have h1 : 25 * (π.size + 2) ^ 2 + ((dtSeqDisjList goal).map NDTForm.size).sum +
        (dtSeqDisjList goal).length + ((goal.ant.map DTForm.toNDT).map NDTForm.size).sum +
        ((goal.suc.map DTForm.toNDT).map NDTForm.size).sum + 2 ≤ 35 * (π.size + 2) ^ 2 := by omega
    have h2 := Nat.mul_le_mul (show (dtSeqDisjList goal).length ≤ π.size + 2 by omega) h1
    have : (π.size + 2) * (35 * (π.size + 2) ^ 2) = 35 * (π.size + 2) ^ 3 := by ring
    have : (π.size + 2) ≤ (π.size + 2) ^ 3 := pow_le_pow_one_right (by omega) (by decide)
    omega
  -- Reverse cut caterpillar peeling steps off a valid prefix
  have hpeel : ∀ (ss : List (LDTStep n)) (acc : TreeLNDT n),
      ldtStepsValid [] ss = true →
      (ss.map (fun s => s.sequent.size DTForm.size)).sum ≤ π.size →
      acc.isValid = true → acc.allForm NDTForm.isNormalForm = true →
      acc.sequent = ⟨(ss.map (fun s => seqToNDT s.sequent)) ++ goal.ant.map DTForm.toNDT,
        goal.suc.map DTForm.toNDT⟩ →
      ∃ t : TreeLNDT n, t.isValid = true ∧ t.allForm NDTForm.isNormalForm = true ∧
        t.sequent = dtSeqToNDT goal ∧
        t.size ≤ acc.size + ss.length * 220 * (π.size + 2) ^ 4 := by
    intro ss
    induction ss using List.reverseRecOn with
    | nil =>
        intro acc _ _ hva haa hseq
        exact ⟨acc, hva, haa, by simpa [dtSeqToNDT] using hseq, Nat.le_add_right _ _⟩
    | append_singleton pref s ih =>
        intro acc hval hsum hva haa hseq
        have hv_split := ldtStepsValid_append [] pref [s]
        rw [hv_split, List.nil_append, Bool.and_eq_true] at hval
        simp only [ldtStepsValid, Bool.and_true] at hval
        have hpref_sum : (pref.map (fun x => x.sequent.size DTForm.size)).sum ≤ π.size := by
          simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hsum
          omega
        have hs_le : s.sequent.size DTForm.size ≤ π.size := by
          simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hsum
          omega
        have hprev_le : ∀ S ∈ pref.map LDTStep.sequent, S.size DTForm.size ≤ π.size := by
          intro S hS; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hS
          exact Nat.le_trans (mem_sz_le_sum' (fun y : LDTStep n => y.sequent.size DTForm.size) hx)
            hpref_sum
        have hprev_sum : ((pref.map LDTStep.sequent).map (fun S => (seqToNDT S).size)).sum ≤
            4 * π.size := by
          have haux : ∀ xs : List (LDTStep n),
              ((xs.map LDTStep.sequent).map (fun S => (seqToNDT S).size)).sum ≤
                3 * (xs.map (fun x => x.sequent.size DTForm.size)).sum := by
            intro xs; induction xs with
            | nil => simp
            | cons x rest ihx =>
                have h1 := seqToNDT_size_le x.sequent
                have h2 := x.sequent.size_pos DTForm.size
                simp only [List.map_cons, List.sum_cons] at ihx ⊢; omega
          have := haux pref; omega
        obtain ⟨g, hvg, hag, hseqg, hszg⟩ :=
          dagLDT_step_gadget hval.2 π.size hs_le hprev_le hprev_sum hPpos
        let mid : BDKSeq (NDTForm n) :=
          ⟨pref.map (fun x => seqToNDT x.sequent) ++ goal.ant.map DTForm.toNDT,
            goal.suc.map DTForm.toNDT⟩
        have hpref_nf : (pref.map (fun x => seqToNDT x.sequent)).all NDTForm.isNormalForm = true :=
          List.all_eq_true.mpr (fun X hX => by
            obtain ⟨x, _, rfl⟩ := List.mem_map.mp hX; exact seqToNDT_isNormalForm x.sequent)
        have hgnf : (dtSeqToNDT goal).allForm NDTForm.isNormalForm = true :=
          dtSeqToNDT_isNormalForm goal
        simp only [dtSeqToNDT, BDKSeq.allForm, Bool.and_eq_true] at hgnf
        have hcut_v : (TreeLNDT.cut g acc (seqToNDT s.sequent) mid).isValid = true :=
          TreeLNDT.isValid_cut hvg hva
            (by rw [hseqg]; intro X hX; rw [List.map_map] at hX
                exact List.mem_append_left _ hX)
            (by rw [hseqg]; intro Y hY; obtain rfl := List.mem_singleton.mp hY
                exact List.mem_cons_self)
            (by rw [hseq]; intro X hX
                rcases List.mem_append.mp hX with h1 | h2
                · simp only [List.map_append, List.map_singleton] at h1
                  rcases List.mem_append.mp h1 with h1a | h1b
                  · exact List.mem_cons_of_mem _ (List.mem_append_left _ h1a)
                  · obtain rfl := List.mem_singleton.mp h1b; exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_append_right _ h2))
            (by rw [hseq]; intro _ h; exact h)
        have hcut_a : (TreeLNDT.cut g acc (seqToNDT s.sequent) mid).allForm
            NDTForm.isNormalForm = true := by
          simp only [TreeLNDT.allForm, hag, haa, mid, BDKSeq.allForm, List.all_append,
            hpref_nf, hgnf.1, hgnf.2, Bool.and_self]
        obtain ⟨t, hvt, hat, hseqt, hszt⟩ :=
          ih (.cut g acc (seqToNDT s.sequent) mid) hval.1 hpref_sum hcut_v hcut_a rfl
        refine ⟨t, hvt, hat, hseqt, ?_⟩
        have hmid_sz : mid.size NDTForm.size ≤ 5 * π.size + 1 := by
          have hgsz : (dtSeqToNDT goal).size NDTForm.size = goal.size DTForm.size :=
            dtSeqToNDT_size goal
          simp only [dtSeqToNDT, BDKSeq.size] at hgsz
          have hmap_eq : ((pref.map (fun x => seqToNDT x.sequent)).map NDTForm.size).sum =
              ((pref.map LDTStep.sequent).map (fun S => (seqToNDT S).size)).sum := by
            simp [List.map_map, Function.comp_def]
          simp only [mid, BDKSeq.size, List.map_append, List.sum_append, hmap_eq]
          simp only [BDKSeq.size] at hgoal_le; omega
        simp only [TreeLNDT.size, List.length_append, List.length_singleton] at hszt ⊢
        have h14 : 5 * π.size + 1 ≤ 20 * (π.size + 2) ^ 4 := by
          have := pow_le_pow_one_right (show 1 ≤ π.size + 2 by omega) (by decide : 1 ≤ 4); omega
        have hring : (pref.length + 1) * 220 * (π.size + 2) ^ 4 =
            pref.length * 220 * (π.size + 2) ^ 4 + 220 * (π.size + 2) ^ 4 := by ring
        omega
  obtain ⟨t0, hvt0, hat0, hseqt0, hszt0⟩ := hbase
  have hgoal_mem : seqToNDT goal ∈ π.steps.map (fun s => seqToNDT s.sequent) := by
    have hgl := List.mem_map_of_mem (f := fun s : LDTStep n => seqToNDT s.sequent)
      (List.getLast_mem π.nonempty)
    rwa [π.last_eq] at hgl
  let acc0 := TreeLNDT.struct t0
    ⟨π.steps.map (fun s => seqToNDT s.sequent) ++ goal.ant.map DTForm.toNDT,
      goal.suc.map DTForm.toNDT⟩
  have hacc0_v : acc0.isValid = true :=
    TreeLNDT.isValid_struct hvt0
      (by rw [hseqt0]; intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
          · exact List.mem_append_left _ hgoal_mem
          · exact List.mem_append_right _ hX')
      (by rw [hseqt0]; intro _ h; exact h)
  have hacc0_a : acc0.allForm NDTForm.isNormalForm = true := by
    have hgnf := dtSeqToNDT_isNormalForm goal
    simp only [dtSeqToNDT, BDKSeq.allForm, Bool.and_eq_true] at hgnf
    have hsnf : (π.steps.map (fun s => seqToNDT s.sequent)).all NDTForm.isNormalForm = true :=
      List.all_eq_true.mpr (fun X hX => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hX; exact seqToNDT_isNormalForm x.sequent)
    simp only [acc0, TreeLNDT.allForm, hat0, BDKSeq.allForm, List.all_append,
      hsnf, hgnf.1, hgnf.2, Bool.and_self]
  obtain ⟨t, hvt, hat, hseqt, hszt⟩ :=
    hpeel π.steps acc0 π.valid (Nat.le_refl _) hacc0_v hacc0_a rfl
  refine ⟨t, hvt, hat, hseqt, ?_⟩
  have hlen : π.steps.length ≤ π.size := by
    have haux : ∀ xs : List (LDTStep n),
        xs.length ≤ (xs.map (fun x => x.sequent.size DTForm.size)).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons x rest ihx =>
          have := x.sequent.size_pos DTForm.size
          simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    exact haux π.steps
  have hacc0_sz : acc0.size ≤ 50 * (π.size + 2) ^ 3 + 5 * π.size + 1 := by
    have haux : ∀ xs : List (LDTStep n),
        ((xs.map (fun x => seqToNDT x.sequent)).map NDTForm.size).sum ≤
          3 * (xs.map (fun x => x.sequent.size DTForm.size)).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons x rest ihx =>
          have h1 := seqToNDT_size_le x.sequent
          have h2 := x.sequent.size_pos DTForm.size
          simp only [List.map_cons, List.sum_cons] at ihx ⊢; omega
    have hgsz : (dtSeqToNDT goal).size NDTForm.size = goal.size DTForm.size := dtSeqToNDT_size goal
    simp only [dtSeqToNDT, BDKSeq.size] at hgsz
    have h1 : ((π.steps.map (fun x => seqToNDT x.sequent)).map NDTForm.size).sum ≤ 3 * π.size :=
      haux π.steps
    simp only [acc0, TreeLNDT.size, BDKSeq.size, List.map_append, List.sum_append]
    simp only [BDKSeq.size] at hgoal_le; omega
  have hmul : π.steps.length * 220 * (π.size + 2) ^ 4 ≤ 220 * (π.size + 2) ^ 5 := by
    have h1 := Nat.mul_le_mul_right ((π.size + 2) ^ 4)
      (show π.steps.length * 220 ≤ (π.size + 2) * 220 by omega)
    have h2 : (π.size + 2) * 220 * (π.size + 2) ^ 4 = 220 * (π.size + 2) ^ 5 := by ring
    omega
  have h35 : (π.size + 2) ^ 3 ≤ (π.size + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have h15 : π.size + 2 ≤ (π.size + 2) ^ 5 := pow_le_pow_one_right (by omega) (by decide)
  omega

/-! ### Part 1B: `Tree-LNDT ≤_p LDT` (Theorem 4.7, Backward Direction via Claim 4.8) -/

/-- Convert a decision-tree `NDTForm` (`isDT = true`) back into a `DTForm`. -/
def ndtToDT {n : Nat} : NDTForm n → DTForm n
  | .const b => .const b
  | .atom p => .atom p
  | .ite A p B => .ite (ndtToDT A) p (ndtToDT B)
  | .or A _ => ndtToDT A

/-- `ndtToDT` is left inverse to `DTForm.toNDT`. -/
theorem ndtToDT_toNDT {n : Nat} : ∀ D : DTForm n, ndtToDT D.toNDT = D
  | .const _ => rfl
  | .atom _ => rfl
  | .ite A p B => by simp [DTForm.toNDT, ndtToDT, ndtToDT_toNDT A, ndtToDT_toNDT B]

/-- `DTForm.toNDT` is right inverse to `ndtToDT` on `isDT` formulas. -/
theorem toNDT_ndtToDT {n : Nat} : ∀ {A : NDTForm n}, A.isDT = true → (ndtToDT A).toNDT = A
  | .const _, _ => rfl
  | .atom _, _ => rfl
  | .ite A p B, h => by
      simp only [NDTForm.isDT, Bool.and_eq_true] at h
      simp [ndtToDT, DTForm.toNDT, toNDT_ndtToDT h.1, toNDT_ndtToDT h.2]
  | .or _ _, h => by cases h

/-- Size preservation of `ndtToDT`. -/
theorem ndtToDT_size_le {n : Nat} : ∀ A : NDTForm n, (ndtToDT A).size ≤ A.size
  | .const _ => Nat.le_refl _
  | .atom _ => Nat.le_refl _
  | .ite A p B => by
      have := ndtToDT_size_le A; have := ndtToDT_size_le B
      simp only [ndtToDT, DTForm.size, NDTForm.size]; omega
  | .or A _ => by
      have := ndtToDT_size_le A; simp only [ndtToDT, NDTForm.size]; omega

/-- Flatten a normal-form `NDTForm` (disjunction of decision trees) into its list of `DTForm`
disjuncts. -/
def ndtDisjuncts {n : Nat} : NDTForm n → List (DTForm n)
  | .or A B => ndtDisjuncts A ++ ndtDisjuncts B
  | A => [ndtToDT A]

/-- On a lifted `DTForm`, `ndtDisjuncts D.toNDT = [D]`. -/
theorem ndtDisjuncts_toNDT {n : Nat} : ∀ D : DTForm n, ndtDisjuncts D.toNDT = [D]
  | .const _ => rfl
  | .atom _ => rfl
  | .ite A p B => by simp [DTForm.toNDT, ndtDisjuncts, ndtToDT, ndtToDT_toNDT]

/-- On a `isDT` formula, `ndtDisjuncts A = [ndtToDT A]`. -/
theorem ndtDisjuncts_of_isDT {n : Nat} :
    ∀ {A : NDTForm n}, A.isDT = true → ndtDisjuncts A = [ndtToDT A]
  | .const _, _ => rfl
  | .atom _, _ => rfl
  | .ite _ _ _, _ => rfl
  | .or _ _, h => by cases h

/-- Sum of sizes of `ndtDisjuncts A` is bounded by `A.size`. -/
theorem ndtDisjuncts_sum_le {n : Nat} :
    ∀ A : NDTForm n, ((ndtDisjuncts A).map DTForm.size).sum ≤ A.size
  | .const _ => by simp [ndtDisjuncts, ndtToDT, DTForm.size, NDTForm.size]
  | .atom _ => by simp [ndtDisjuncts, ndtToDT, DTForm.size, NDTForm.size]
  | .ite A p B => by
      have := ndtToDT_size_le (.ite A p B)
      simp only [ndtDisjuncts, List.map_singleton, List.sum_singleton]; exact this
  | .or A B => by
      have := ndtDisjuncts_sum_le A; have := ndtDisjuncts_sum_le B
      simp only [ndtDisjuncts, List.map_append, List.sum_append, NDTForm.size]; omega

/-- All subtrees (and decision atoms) of a `DTForm`, used to bound deduplicated sequent sizes in
Claim 4.8. -/
def dtSub {n : Nat} : DTForm n → List (DTForm n)
  | .const b => [.const b]
  | .atom p => [.atom p]
  | .ite A p B => .ite A p B :: .atom p :: (dtSub A ++ dtSub B)

/-- `D` belongs to `dtSub D`. -/
theorem mem_dtSub_self {n : Nat} : ∀ D : DTForm n, D ∈ dtSub D
  | .const _ => List.mem_cons_self
  | .atom _ => List.mem_cons_self
  | .ite _ _ _ => List.mem_cons_self

/-- Quadratic sum-of-sizes bound on `dtSub D`. -/
theorem dtSub_sum_le {n : Nat} :
    ∀ D : DTForm n, ((dtSub D).map DTForm.size).sum ≤ 2 * D.size ^ 2
  | .const _ => by simp [dtSub, DTForm.size]
  | .atom _ => by simp [dtSub, DTForm.size]
  | .ite A p B => by
      have hA := dtSub_sum_le A; have hB := dtSub_sum_le B
      have ha := A.size_pos; have hb := B.size_pos
      simp only [dtSub, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
        DTForm.size]
      have hexp : 2 * (A.size + B.size + 1) ^ 2 =
          2 * A.size ^ 2 + 2 * B.size ^ 2 + 4 * A.size * B.size + 4 * A.size + 4 * B.size + 2 := by
        ring
      omega

/-- The list of sequents emitted by `TreeLDT.toSteps off t` is independent of `off`. -/
private theorem treeLDT_toSteps_sequents_indep {n : Nat} :
    ∀ (t : TreeLDT n) (off : Nat),
      (t.toSteps off).map LDTStep.sequent = (t.toSteps 0).map LDTStep.sequent
  | .axId _ _, _ | .axEM _ _, _ | .axContra _ _, _ | .axFalse _, _ | .axTrue _, _ => rfl
  | .struct t S, off => by
      simp [TreeLDT.toSteps, LDTStep.sequent, treeLDT_toSteps_sequents_indep t off]
  | .cut t₁ t₂ _ S, off | .decL t₁ t₂ _ _ _ S, off | .decR t₁ t₂ _ _ _ S, off => by
      simp [TreeLDT.toSteps, LDTStep.sequent, treeLDT_toSteps_sequents_indep t₁ off,
        treeLDT_toSteps_sequents_indep t₂]

/-- Every formula appearing in `treeLDT_id D Γ Δ` belongs to `dtSub D ++ Γ ++ Δ`. -/
private theorem treeLDT_id_mem_sub {n : Nat} :
    ∀ (D : DTForm n) (Γ Δ : List (DTForm n)) (U : List (DTForm n)),
      (∀ X ∈ dtSub D, X ∈ U) → (∀ X ∈ Γ, X ∈ U) → (∀ X ∈ Δ, X ∈ U) →
      ∀ s ∈ (treeLDT_id D Γ Δ).toSteps 0,
        (∀ X ∈ s.sequent.ant, X ∈ U) ∧ (∀ Y ∈ s.sequent.suc, Y ∈ U) := by
  have hmem_off : ∀ (t : TreeLDT n) (off : Nat) (U : List (DTForm n)),
      (∀ s ∈ t.toSteps 0, (∀ X ∈ s.sequent.ant, X ∈ U) ∧ (∀ Y ∈ s.sequent.suc, Y ∈ U)) →
      ∀ s ∈ t.toSteps off, (∀ X ∈ s.sequent.ant, X ∈ U) ∧ (∀ Y ∈ s.sequent.suc, Y ∈ U) := by
    intro t off U h s hs
    have hmem : s.sequent ∈ (t.toSteps 0).map LDTStep.sequent := by
      rw [← treeLDT_toSteps_sequents_indep t off]; exact List.mem_map_of_mem hs
    obtain ⟨s₀, hs₀, heq⟩ := List.mem_map.mp hmem
    rw [← heq]; exact h s₀ hs₀
  intro D; induction D with
  | const b =>
      intro Γ Δ U hD hΓ hΔ s hs
      cases b <;>
        (simp only [treeLDT_id, TreeLDT.toSteps, List.mem_singleton] at hs; subst hs
         simp only [LDTStep.sequent]
         exact ⟨fun X hX => by
             rcases List.mem_cons.mp hX with rfl | hX'
             · exact hD _ (mem_dtSub_self _)
             · exact hΓ X hX',
           fun Y hY => by
             rcases List.mem_cons.mp hY with rfl | hY'
             · exact hD _ (mem_dtSub_self _)
             · exact hΔ Y hY'⟩)
  | atom p =>
      intro Γ Δ U hD hΓ hΔ s hs
      simp only [treeLDT_id, TreeLDT.toSteps, List.mem_singleton] at hs; subst hs
      simp only [LDTStep.sequent]
      exact ⟨fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hX'
          · exact hD _ (mem_dtSub_self _)
          · exact hΓ X hX',
        fun Y hY => by
          rcases List.mem_cons.mp hY with rfl | hY'
          · exact hD _ (mem_dtSub_self _)
          · exact hΔ Y hY'⟩
  | ite A p B ihA ihB =>
      intro Γ Δ U hD hΓ hΔ s hs
      have hpU : DTForm.atom p ∈ U := hD _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hAU : ∀ X ∈ dtSub A, X ∈ U := fun X hX =>
        hD X (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hX)))
      have hBU : ∀ X ∈ dtSub B, X ∈ U := fun X hX =>
        hD X (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hX)))
      have hIU : DTForm.ite A p B ∈ U := hD _ List.mem_cons_self
      have hA_self : A ∈ U := hAU A (mem_dtSub_self A)
      have hB_self : B ∈ U := hBU B (mem_dtSub_self B)
      simp only [treeLDT_id, TreeLDT.toSteps, List.mem_append, List.mem_singleton] at hs
      rcases hs with (((h1 | h2) | h3) | ((h4 | h5) | h6)) | rfl
      · exact ihA Γ (.atom p :: Δ) U hAU hΓ
          (fun Y hY => by rcases List.mem_cons.mp hY with rfl | hY'; exact hpU; exact hΔ Y hY') s h1
      · subst h2; simp only [LDTStep.sequent]
        exact ⟨fun X hX => by
            rcases List.mem_cons.mp hX with rfl | hX'
            · exact hpU
            · rcases List.mem_cons.mp hX' with rfl | hX''
              · exact hB_self
              · exact hΓ X hX'',
          fun Y hY => by
            rcases List.mem_cons.mp hY with rfl | hY'
            · exact hA_self
            · rcases List.mem_cons.mp hY' with rfl | hY''
              · exact hpU
              · exact hΔ Y hY''⟩
      · subst h3; simp only [LDTStep.sequent]
        exact ⟨fun X hX => by
            rcases List.mem_cons.mp hX with rfl | hX'
            · exact hIU
            · exact hΓ X hX',
          fun Y hY => by
            rcases List.mem_cons.mp hY with rfl | hY'
            · exact hA_self
            · rcases List.mem_cons.mp hY' with rfl | hY''
              · exact hpU
              · exact hΔ Y hY''⟩
      · subst h4; simp only [LDTStep.sequent]
        exact ⟨fun X hX => by
            rcases List.mem_cons.mp hX with rfl | hX'
            · exact hA_self
            · rcases List.mem_cons.mp hX' with rfl | hX''
              · exact hpU
              · exact hΓ X hX'',
          fun Y hY => by
            rcases List.mem_cons.mp hY with rfl | hY'
            · exact hpU
            · rcases List.mem_cons.mp hY' with rfl | hY''
              · exact hB_self
              · exact hΔ Y hY''⟩
      · exact hmem_off _ _ U (ihB (.atom p :: Γ) Δ U hBU
          (fun X hX => by rcases List.mem_cons.mp hX with rfl | hX'; exact hpU; exact hΓ X hX')
          hΔ) s h5
      · subst h6; simp only [LDTStep.sequent]
        exact ⟨fun X hX => by
            rcases List.mem_cons.mp hX with rfl | hX'
            · exact hpU
            · rcases List.mem_cons.mp hX' with rfl | hX''
              · exact hIU
              · exact hΓ X hX'',
          fun Y hY => by
            rcases List.mem_cons.mp hY with rfl | hY'
            · exact hB_self
            · exact hΔ Y hY'⟩
      · simp only [LDTStep.sequent]
        exact ⟨fun X hX => by
            rcases List.mem_cons.mp hX with rfl | hX'
            · exact hIU
            · exact hΓ X hX',
          fun Y hY => by
            rcases List.mem_cons.mp hY with rfl | hY'
            · exact hIU
            · exact hΔ Y hY'⟩

/-- Hypothesis-indexed DAG `LDT` step: standard `LDTStep` rules plus an open hypothesis rule
`hyp H S` discharging a succedent-only hypothesis `⟹ H` (`H ∈ hyps`) weakened into `S`. -/
inductive LDTHypStep (n : Nat) where
  | hyp (H : List (DTForm n)) (S : BDKSeq (DTForm n))
  | axId (p : Lit n) (S : BDKSeq (DTForm n))
  | axEM (p : Lit n) (S : BDKSeq (DTForm n))
  | axContra (p : Lit n) (S : BDKSeq (DTForm n))
  | axFalse (S : BDKSeq (DTForm n))
  | axTrue (S : BDKSeq (DTForm n))
  | struct (i : Nat) (S : BDKSeq (DTForm n))
  | cut (i₁ i₂ : Nat) (A : DTForm n) (S : BDKSeq (DTForm n))
  | decL (i₁ i₂ : Nat) (A B : DTForm n) (p : Lit n) (S : BDKSeq (DTForm n))
  | decR (i₁ i₂ : Nat) (A B : DTForm n) (p : Lit n) (S : BDKSeq (DTForm n))
  deriving DecidableEq

/-- Conclusion sequent of an `LDTHypStep`. -/
def LDTHypStep.sequent {n : Nat} : LDTHypStep n → BDKSeq (DTForm n)
  | .hyp _ S | .axId _ S | .axEM _ S | .axContra _ S | .axFalse S | .axTrue S
  | .struct _ S | .cut _ _ _ S | .decL _ _ _ _ _ S | .decR _ _ _ _ _ S => S

/-- Local validity of an `LDTHypStep` against hypotheses `hyps` and prior sequents `prev`. -/
def LDTHypStep.isValid {n : Nat} (hyps : List (List (DTForm n)))
    (prev : List (BDKSeq (DTForm n))) : LDTHypStep n → Bool
  | .hyp H S => decide (H ∈ hyps) && listSubBool H S.suc
  | .axId p S => decide (.atom p ∈ S.ant) && decide (.atom p ∈ S.suc)
  | .axEM p S => decide (.atom p ∈ S.suc) && decide (.atom (negLit p) ∈ S.suc)
  | .axContra p S => decide (.atom p ∈ S.ant) && decide (.atom (negLit p) ∈ S.ant)
  | .axFalse S => decide (.const false ∈ S.ant)
  | .axTrue S => decide (.const true ∈ S.suc)
  | .struct i S =>
      match prev[i]? with
      | some S₁ => listSubBool S₁.ant S.ant && listSubBool S₁.suc S.suc
      | none => false
  | .cut i₁ i₂ A S =>
      match prev[i₁]?, prev[i₂]? with
      | some S₁, some S₂ =>
          listSubBool S₁.ant S.ant && listSubBool S₁.suc (A :: S.suc) &&
          listSubBool S₂.ant (A :: S.ant) && listSubBool S₂.suc S.suc
      | _, _ => false
  | .decL i₁ i₂ A B p S =>
      match prev[i₁]?, prev[i₂]? with
      | some S₁, some S₂ =>
          decide (.ite A p B ∈ S.ant) &&
          listSubBool S₁.ant (A :: S.ant) && listSubBool S₁.suc (.atom p :: S.suc) &&
          listSubBool S₂.ant (.atom p :: B :: S.ant) && listSubBool S₂.suc S.suc
      | _, _ => false
  | .decR i₁ i₂ A B p S =>
      match prev[i₁]?, prev[i₂]? with
      | some S₁, some S₂ =>
          decide (.ite A p B ∈ S.suc) &&
          listSubBool S₁.ant S.ant && listSubBool S₁.suc (A :: .atom p :: S.suc) &&
          listSubBool S₂.ant (.atom p :: S.ant) && listSubBool S₂.suc (B :: S.suc)
      | _, _ => false

/-- Sequential validity of a list of `LDTHypStep`s. -/
def ldtHypStepsValid {n : Nat} (hyps : List (List (DTForm n))) :
    List (BDKSeq (DTForm n)) → List (LDTHypStep n) → Bool
  | _, [] => true
  | prev, s :: rest => s.isValid hyps prev && ldtHypStepsValid hyps (prev ++ [s.sequent]) rest

private theorem ldtHypStepsValid_append {n : Nat} (hyps : List (List (DTForm n))) :
    ∀ (prev : List (BDKSeq (DTForm n))) (xs ys : List (LDTHypStep n)),
      ldtHypStepsValid hyps prev (xs ++ ys) =
        (ldtHypStepsValid hyps prev xs &&
          ldtHypStepsValid hyps (prev ++ xs.map LDTHypStep.sequent) ys) := by
  intro prev xs; induction xs generalizing prev with
  | nil => intro ys; simp [ldtHypStepsValid]
  | cons x rest ih =>
      intro ys; simp only [List.cons_append, ldtHypStepsValid, List.map_cons, Bool.and_assoc]
      rw [ih (prev ++ [x.sequent]) ys, List.append_assoc, List.singleton_append]

private theorem ldtHypStepsValid_mono_hyps {n : Nat} {hyps₁ hyps₂ : List (List (DTForm n))}
    (hsub : ∀ H ∈ hyps₁, H ∈ hyps₂) :
    ∀ (prev : List (BDKSeq (DTForm n))) (ss : List (LDTHypStep n)),
      ldtHypStepsValid hyps₁ prev ss = true → ldtHypStepsValid hyps₂ prev ss = true := by
  intro prev ss; induction ss generalizing prev with
  | nil => intro _; rfl
  | cons s rest ih =>
      intro h; simp only [ldtHypStepsValid, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ih _ h.2⟩
      cases s with
      | hyp H S =>
          simp only [LDTHypStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
          exact ⟨hsub H h.1.1, h.1.2⟩
      | axId _ _ | axEM _ _ | axContra _ _ | axFalse _ | axTrue _
      | struct _ _ | cut _ _ _ _ | decL _ _ _ _ _ _ | decR _ _ _ _ _ _ => exact h.1

/-- Lift a pure `LDTStep` to an `LDTHypStep` (using zero hypotheses). -/
def ldtStepToHyp {n : Nat} : LDTStep n → LDTHypStep n
  | .axId p S => .axId p S
  | .axEM p S => .axEM p S
  | .axContra p S => .axContra p S
  | .axFalse S => .axFalse S
  | .axTrue S => .axTrue S
  | .struct i S => .struct i S
  | .cut i₁ i₂ A S => .cut i₁ i₂ A S
  | .decL i₁ i₂ A B p S => .decL i₁ i₂ A B p S
  | .decR i₁ i₂ A B p S => .decR i₁ i₂ A B p S

private theorem ldtStepToHyp_sequent {n : Nat} (s : LDTStep n) :
    (ldtStepToHyp s).sequent = s.sequent := by
  cases s <;> rfl

private theorem ldtStepToHyp_valid {n : Nat} (hyps : List (List (DTForm n))) :
    ∀ (prev : List (BDKSeq (DTForm n))) (ss : List (LDTStep n)),
      ldtStepsValid prev ss = true →
      ldtHypStepsValid hyps prev (ss.map ldtStepToHyp) = true := by
  intro prev ss; induction ss generalizing prev with
  | nil => intro _; rfl
  | cons s rest ih =>
      intro h; simp only [ldtStepsValid, Bool.and_eq_true] at h
      simp only [List.map_cons, ldtHypStepsValid, ldtStepToHyp_sequent, Bool.and_eq_true]
      refine ⟨?_, ih _ h.2⟩
      cases s <;> exact h.1

/-- Sequent-wise deduplicating map on `BDKSeq (DTForm n)`. -/
def seqMapDedup {n : Nat} (addAnt addSuc : List (DTForm n))
    (S : BDKSeq (DTForm n)) : BDKSeq (DTForm n) :=
  ⟨(addAnt ++ S.ant).dedup, (addSuc ++ S.suc).dedup⟩

private theorem seqMapDedup_sub {n : Nat} (a s : List (DTForm n)) (S₁ S₂ : BDKSeq (DTForm n)) :
    (∀ X ∈ S₁.ant, X ∈ S₂.ant) → ∀ X ∈ (seqMapDedup a s S₁).ant, X ∈ (seqMapDedup a s S₂).ant := by
  intro h X hX; simp only [seqMapDedup, List.mem_dedup, List.mem_append] at hX ⊢
  exact hX.imp id (h X)

private theorem seqMapDedup_sub_suc {n : Nat} (a s : List (DTForm n)) (S₁ S₂ : BDKSeq (DTForm n)) :
    (∀ Y ∈ S₁.suc, Y ∈ S₂.suc) → ∀ Y ∈ (seqMapDedup a s S₁).suc, Y ∈ (seqMapDedup a s S₂).suc := by
  intro h Y hY; simp only [seqMapDedup, List.mem_dedup, List.mem_append] at hY ⊢
  exact hY.imp id (h Y)

private theorem seqMapDedup_sub_cons_ant {n : Nat} (a s : List (DTForm n))
    (A : DTForm n) (S₁ S₂ : BDKSeq (DTForm n)) :
    (∀ X ∈ S₁.ant, X ∈ A :: S₂.ant) →
    ∀ X ∈ (seqMapDedup a s S₁).ant, X ∈ A :: (seqMapDedup a s S₂).ant := by
  intro h X hX; simp only [seqMapDedup, List.mem_dedup, List.mem_append] at hX
  rcases hX with ha | h1
  · exact List.mem_cons_of_mem _ (List.mem_dedup.mpr (List.mem_append_left _ ha))
  · rcases List.mem_cons.mp (h X h1) with rfl | h2
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_dedup.mpr (List.mem_append_right _ h2))

private theorem seqMapDedup_sub_cons_suc {n : Nat} (a s : List (DTForm n))
    (A : DTForm n) (S₁ S₂ : BDKSeq (DTForm n)) :
    (∀ Y ∈ S₁.suc, Y ∈ A :: S₂.suc) →
    ∀ Y ∈ (seqMapDedup a s S₁).suc, Y ∈ A :: (seqMapDedup a s S₂).suc := by
  intro h Y hY; simp only [seqMapDedup, List.mem_dedup, List.mem_append] at hY
  rcases hY with hs | h1
  · exact List.mem_cons_of_mem _ (List.mem_dedup.mpr (List.mem_append_left _ hs))
  · rcases List.mem_cons.mp (h Y h1) with rfl | h2
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_dedup.mpr (List.mem_append_right _ h2))

/-- Generic zero-added-step structural transformation of an `LDTHypStep` list: shifts indices by
`off`, wraps every sequent via `seqMapDedup addAnt addSuc`, and rewrites every `.hyp H S` via
`onHyp H (seqMapDedup addAnt addSuc S)`. -/
def mapHypStep {n : Nat} (off : Nat) (addAnt addSuc : List (DTForm n))
    (onHyp : List (DTForm n) → BDKSeq (DTForm n) → LDTHypStep n) :
    LDTHypStep n → LDTHypStep n
  | .hyp H S => onHyp H (seqMapDedup addAnt addSuc S)
  | .axId p S => .axId p (seqMapDedup addAnt addSuc S)
  | .axEM p S => .axEM p (seqMapDedup addAnt addSuc S)
  | .axContra p S => .axContra p (seqMapDedup addAnt addSuc S)
  | .axFalse S => .axFalse (seqMapDedup addAnt addSuc S)
  | .axTrue S => .axTrue (seqMapDedup addAnt addSuc S)
  | .struct i S => .struct (i + off) (seqMapDedup addAnt addSuc S)
  | .cut i₁ i₂ A S => .cut (i₁ + off) (i₂ + off) A (seqMapDedup addAnt addSuc S)
  | .decL i₁ i₂ A B p S => .decL (i₁ + off) (i₂ + off) A B p (seqMapDedup addAnt addSuc S)
  | .decR i₁ i₂ A B p S => .decR (i₁ + off) (i₂ + off) A B p (seqMapDedup addAnt addSuc S)

private theorem mapHypStep_sequent {n : Nat} (off : Nat) (a s : List (DTForm n))
    (onHyp : List (DTForm n) → BDKSeq (DTForm n) → LDTHypStep n)
    (hseq : ∀ H S, (onHyp H S).sequent = S) (st : LDTHypStep n) :
    (mapHypStep off a s onHyp st).sequent = seqMapDedup a s st.sequent := by
  cases st with
  | hyp H S => exact hseq H (seqMapDedup a s S)
  | axId _ _ | axEM _ _ | axContra _ _ | axFalse _ | axTrue _
  | struct _ _ | cut _ _ _ _ | decL _ _ _ _ _ _ | decR _ _ _ _ _ _ => rfl

private theorem mapHypStep_valid {n : Nat} {hyps₁ hyps₂ : List (List (DTForm n))}
    (base : List (BDKSeq (DTForm n))) (a s : List (DTForm n))
    (onHyp : List (DTForm n) → BDKSeq (DTForm n) → LDTHypStep n)
    (hseq : ∀ H S, (onHyp H S).sequent = S)
    (hhyp : ∀ (prev' : List (BDKSeq (DTForm n))) (H : List (DTForm n)) (S : BDKSeq (DTForm n)),
      H ∈ hyps₁ → (∀ X ∈ H, X ∈ S.suc) →
      (onHyp H (seqMapDedup a s S)).isValid hyps₂ (base ++ prev') = true) :
    ∀ (prev : List (BDKSeq (DTForm n))) (ss : List (LDTHypStep n)),
      ldtHypStepsValid hyps₁ prev ss = true →
      ldtHypStepsValid hyps₂ (base ++ prev.map (seqMapDedup a s))
        (ss.map (mapHypStep base.length a s onHyp)) = true := by
  have hget : ∀ (prev : List (BDKSeq (DTForm n))) (i : Nat) (S₁ : BDKSeq (DTForm n)),
      prev[i]? = some S₁ →
      GetElem?.getElem? (base ++ prev.map (seqMapDedup a s)) (i + base.length) = some (seqMapDedup a s S₁) := by
    intro prev i S₁ h
    rw [List.getElem?_append_right (by omega)]
    have hidx : i + base.length - base.length = i := by omega
    rw [hidx, List.getElem?_map, h]; rfl
  intro prev ss; induction ss generalizing prev with
  | nil => intro _; rfl
  | cons st rest ih =>
      intro hv; simp only [ldtHypStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, ldtHypStepsValid, mapHypStep_sequent _ _ _ _ hseq, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · cases st with
        | hyp H S =>
            simp only [LDTHypStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
              listSubBool_eq_true_iff] at hv
            exact hhyp (prev.map (seqMapDedup a s)) H S hv.1.1 hv.1.2
        | axId p S =>
            simp only [LDTHypStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
            simp only [mapHypStep, LDTHypStep.isValid, seqMapDedup, Bool.and_eq_true,
              decide_eq_true_eq, List.mem_dedup, List.mem_append]
            exact ⟨Or.inr hv.1.1, Or.inr hv.1.2⟩
        | axEM p S =>
            simp only [LDTHypStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
            simp only [mapHypStep, LDTHypStep.isValid, seqMapDedup, Bool.and_eq_true,
              decide_eq_true_eq, List.mem_dedup, List.mem_append]
            exact ⟨Or.inr hv.1.1, Or.inr hv.1.2⟩
        | axContra p S =>
            simp only [LDTHypStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
            simp only [mapHypStep, LDTHypStep.isValid, seqMapDedup, Bool.and_eq_true,
              decide_eq_true_eq, List.mem_dedup, List.mem_append]
            exact ⟨Or.inr hv.1.1, Or.inr hv.1.2⟩
        | axFalse S =>
            simp only [LDTHypStep.isValid, decide_eq_true_eq] at hv
            simp only [mapHypStep, LDTHypStep.isValid, seqMapDedup, decide_eq_true_eq,
              List.mem_dedup, List.mem_append]
            exact Or.inr hv.1
        | axTrue S =>
            simp only [LDTHypStep.isValid, decide_eq_true_eq] at hv
            simp only [mapHypStep, LDTHypStep.isValid, seqMapDedup, decide_eq_true_eq,
              List.mem_dedup, List.mem_append]
            exact Or.inr hv.1
        | struct i S =>
            dsimp only [LDTHypStep.isValid] at hv
            cases h1 : prev[i]? with | none => rw [h1] at hv; cases hv.1 | some S₁ =>
            rw [h1] at hv; simp only [Bool.and_eq_true, listSubBool_eq_true_iff] at hv
            simp only [mapHypStep, LDTHypStep.isValid, hget prev i S₁ h1, Bool.and_eq_true,
              listSubBool_eq_true_iff]
            exact ⟨seqMapDedup_sub a s S₁ S hv.1.1, seqMapDedup_sub_suc a s S₁ S hv.1.2⟩
        | cut i₁ i₂ A S =>
            dsimp only [LDTHypStep.isValid] at hv
            cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv.1 | some S₁ =>
            cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv.1 | some S₂ =>
            rw [h1, h2] at hv; simp only [Bool.and_eq_true, listSubBool_eq_true_iff] at hv
            simp only [mapHypStep, LDTHypStep.isValid, hget prev i₁ S₁ h1, hget prev i₂ S₂ h2,
              Bool.and_eq_true, listSubBool_eq_true_iff]
            exact ⟨⟨⟨seqMapDedup_sub a s S₁ S hv.1.1.1.1,
              seqMapDedup_sub_cons_suc a s A S₁ S hv.1.1.1.2⟩,
              seqMapDedup_sub_cons_ant a s A S₂ S hv.1.1.2⟩,
              seqMapDedup_sub_suc a s S₂ S hv.1.2⟩
        | decL i₁ i₂ A B p S =>
            dsimp only [LDTHypStep.isValid] at hv
            cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv.1 | some S₁ =>
            cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv.1 | some S₂ =>
            rw [h1, h2] at hv
            simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
            simp only [mapHypStep, LDTHypStep.isValid, hget prev i₁ S₁ h1, hget prev i₂ S₂ h2,
              Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff]
            refine ⟨⟨⟨⟨?_, seqMapDedup_sub_cons_ant a s A S₁ S hv.1.1.1.1.2⟩,
              seqMapDedup_sub_cons_suc a s (.atom p) S₁ S hv.1.1.1.2⟩, ?_⟩,
              seqMapDedup_sub_suc a s S₂ S hv.1.2⟩
            · simp only [seqMapDedup, List.mem_dedup, List.mem_append]; exact Or.inr hv.1.1.1.1.1
            · intro X hX; simp only [seqMapDedup, List.mem_dedup, List.mem_append] at hX
              rcases hX with ha | h1'
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_dedup.mpr (List.mem_append_left _ ha)))
              · rcases List.mem_cons.mp (hv.1.1.2 X h1') with rfl | h2'
                · exact List.mem_cons_self
                · rcases List.mem_cons.mp h2' with rfl | h3'
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_dedup.mpr (List.mem_append_right _ h3')))
        | decR i₁ i₂ A B p S =>
            dsimp only [LDTHypStep.isValid] at hv
            cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv.1 | some S₁ =>
            cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv.1 | some S₂ =>
            rw [h1, h2] at hv
            simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
            simp only [mapHypStep, LDTHypStep.isValid, hget prev i₁ S₁ h1, hget prev i₂ S₂ h2,
              Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff]
            refine ⟨⟨⟨⟨?_, seqMapDedup_sub a s S₁ S hv.1.1.1.1.2⟩, ?_⟩,
              seqMapDedup_sub_cons_ant a s (.atom p) S₂ S hv.1.1.2⟩,
              seqMapDedup_sub_cons_suc a s B S₂ S hv.1.2⟩
            · simp only [seqMapDedup, List.mem_dedup, List.mem_append]; exact Or.inr hv.1.1.1.1.1
            · intro Y hY; simp only [seqMapDedup, List.mem_dedup, List.mem_append] at hY
              rcases hY with hs' | h1'
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_dedup.mpr (List.mem_append_left _ hs')))
              · rcases List.mem_cons.mp (hv.1.1.1.2 Y h1') with rfl | h2'
                · exact List.mem_cons_self
                · rcases List.mem_cons.mp h2' with rfl | h3'
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_dedup.mpr (List.mem_append_right _ h3')))
      · have := ih (prev ++ [st.sequent]) hv.2
        simpa only [List.map_append, List.map_singleton, List.append_assoc] using this

/-- Universe of all `DTForm` subtrees and atoms referenced anywhere in a `TreeLNDT`. -/
def treeLNDTUniverse {n : Nat} : TreeLNDT n → List (DTForm n)
  | .axId p S | .axEM p S | .axContra p S =>
      .atom p :: .atom (negLit p) ::
        ((S.ant.flatMap ndtDisjuncts ++ S.suc.flatMap ndtDisjuncts).flatMap dtSub)
  | .axFalse S =>
      .const false :: ((S.ant.flatMap ndtDisjuncts ++ S.suc.flatMap ndtDisjuncts).flatMap dtSub)
  | .axTrue S =>
      .const true :: ((S.ant.flatMap ndtDisjuncts ++ S.suc.flatMap ndtDisjuncts).flatMap dtSub)
  | .struct t S | .orR t _ _ S =>
      treeLNDTUniverse t ++
        ((S.ant.flatMap ndtDisjuncts ++ S.suc.flatMap ndtDisjuncts).flatMap dtSub)
  | .cut t₁ t₂ _ S | .orL t₁ t₂ _ _ S =>
      treeLNDTUniverse t₁ ++ treeLNDTUniverse t₂ ++
        ((S.ant.flatMap ndtDisjuncts ++ S.suc.flatMap ndtDisjuncts).flatMap dtSub)
  | .decL t₁ t₂ _ _ p S | .decR t₁ t₂ _ _ p S =>
      .atom p :: .atom (negLit p) ::
        (treeLNDTUniverse t₁ ++ treeLNDTUniverse t₂ ++
          ((S.ant.flatMap ndtDisjuncts ++ S.suc.flatMap ndtDisjuncts).flatMap dtSub))

private theorem flatMap_dtSub_sum_le {n : Nat} :
    ∀ xs : List (DTForm n),
      ((xs.flatMap dtSub).map DTForm.size).sum ≤ 2 * (xs.map DTForm.size).sum ^ 2 := by
  intro xs; induction xs with
  | nil => simp
  | cons D rest ih =>
      have hD := dtSub_sum_le D
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
      have hexp : 2 * (D.size + (rest.map DTForm.size).sum) ^ 2 =
          2 * D.size ^ 2 + 4 * D.size * (rest.map DTForm.size).sum +
          2 * (rest.map DTForm.size).sum ^ 2 := by ring
      omega

private theorem seq_disj_sub_sum_le {n : Nat} (S : BDKSeq (NDTForm n)) :
    (((S.ant.flatMap ndtDisjuncts ++ S.suc.flatMap ndtDisjuncts).flatMap dtSub).map
      DTForm.size).sum ≤ 2 * (S.size NDTForm.size) ^ 2 := by
  have h1 := flatMap_dtSub_sum_le (S.ant.flatMap ndtDisjuncts ++ S.suc.flatMap ndtDisjuncts)
  have hflat : ∀ xs : List (NDTForm n),
      ((xs.flatMap ndtDisjuncts).map DTForm.size).sum ≤ (xs.map NDTForm.size).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons A rest ih =>
        have := ndtDisjuncts_sum_le A
        simp only [List.flatMap_cons, List.map_append, List.sum_append,
          List.map_cons, List.sum_cons]; omega
  have ha := hflat S.ant; have hs := hflat S.suc
  have hsum : ((S.ant.flatMap ndtDisjuncts ++ S.suc.flatMap ndtDisjuncts).map DTForm.size).sum ≤
      S.size NDTForm.size := by
    simp only [List.map_append, List.sum_append, BDKSeq.size]; omega
  have hsq := Nat.pow_le_pow_left hsum 2
  omega

/-- Quadratic sum-of-sizes bound on `treeLNDTUniverse t`. -/
private theorem treeLNDTUniverse_sum_le {n : Nat} :
    ∀ t : TreeLNDT n, ((treeLNDTUniverse t).map DTForm.size).sum ≤ 8 * t.size ^ 2 := by
  intro t; induction t with
  | axId p S | axEM p S | axContra p S =>
      have hS := seq_disj_sub_sum_le S; have hpos := S.size_pos NDTForm.size
      simp only [treeLNDTUniverse, TreeLNDT.size, List.map_cons, List.sum_cons, DTForm.size]
      have : 2 ≤ 6 * (S.size NDTForm.size) ^ 2 := by nlinarith
      omega
  | axFalse S | axTrue S =>
      have hS := seq_disj_sub_sum_le S; have hpos := S.size_pos NDTForm.size
      simp only [treeLNDTUniverse, TreeLNDT.size, List.map_cons, List.sum_cons, DTForm.size]
      have : 1 ≤ 6 * (S.size NDTForm.size) ^ 2 := by nlinarith
      omega
  | struct t S ih | orR t _ _ S ih =>
      have hS := seq_disj_sub_sum_le S
      simp only [treeLNDTUniverse, TreeLNDT.size, List.map_append, List.sum_append]
      have hexp : 8 * (t.size + S.size NDTForm.size) ^ 2 =
          8 * t.size ^ 2 + 16 * t.size * S.size NDTForm.size + 8 * (S.size NDTForm.size) ^ 2 := by
        ring
      omega
  | cut t₁ t₂ _ S ih₁ ih₂ | orL t₁ t₂ _ _ S ih₁ ih₂ =>
      have hS := seq_disj_sub_sum_le S
      simp only [treeLNDTUniverse, TreeLNDT.size, List.map_append, List.sum_append]
      have hexp : 8 * (t₁.size + t₂.size + S.size NDTForm.size) ^ 2 =
          8 * t₁.size ^ 2 + 8 * t₂.size ^ 2 + 8 * (S.size NDTForm.size) ^ 2 +
          16 * t₁.size * t₂.size + 16 * t₁.size * S.size NDTForm.size +
          16 * t₂.size * S.size NDTForm.size := by ring
      omega
  | decL t₁ t₂ _ _ p S ih₁ ih₂ | decR t₁ t₂ _ _ p S ih₁ ih₂ =>
      have hS := seq_disj_sub_sum_le S; have hpos := S.size_pos NDTForm.size
      simp only [treeLNDTUniverse, TreeLNDT.size, List.map_cons, List.sum_cons,
        List.map_append, List.sum_append, DTForm.size]
      have h2 : 2 ≤ 6 * (S.size NDTForm.size) ^ 2 := by nlinarith
      have hexp : 8 * (t₁.size + t₂.size + S.size NDTForm.size) ^ 2 =
          8 * t₁.size ^ 2 + 8 * t₂.size ^ 2 + 8 * (S.size NDTForm.size) ^ 2 +
          16 * t₁.size * t₂.size + 16 * t₁.size * S.size NDTForm.size +
          16 * t₂.size * S.size NDTForm.size := by ring
      omega

/-- Predicate that every step in `ss` has deduplicated antecedent/succedent contained in `U`. -/
private def stepsInU {n : Nat} (U : List (DTForm n)) (ss : List (LDTHypStep n)) : Prop :=
  ∀ s ∈ ss, s.sequent.ant.Nodup ∧ s.sequent.suc.Nodup ∧
    (∀ X ∈ s.sequent.ant, X ∈ U) ∧ (∀ Y ∈ s.sequent.suc, Y ∈ U)

private theorem stepsInU_append {n : Nat} {U : List (DTForm n)} {xs ys : List (LDTHypStep n)}
    (hx : stepsInU U xs) (hy : stepsInU U ys) : stepsInU U (xs ++ ys) := by
  intro s hs; rcases List.mem_append.mp hs with h1 | h2; exact hx s h1; exact hy s h2

private theorem stepsInU_mapHyp {n : Nat} {U : List (DTForm n)} (off : Nat)
    (a s : List (DTForm n)) (ha : ∀ X ∈ a, X ∈ U) (hs : ∀ Y ∈ s, Y ∈ U)
    (onHyp : List (DTForm n) → BDKSeq (DTForm n) → LDTHypStep n)
    (hseq : ∀ H S, (onHyp H S).sequent = S) {ss : List (LDTHypStep n)} (hss : stepsInU U ss) :
    stepsInU U (ss.map (mapHypStep off a s onHyp)) := by
  intro st hst; obtain ⟨st₀, hst₀, rfl⟩ := List.mem_map.mp hst
  rw [mapHypStep_sequent _ _ _ _ hseq]
  obtain ⟨_, _, hant, hsuc⟩ := hss st₀ hst₀
  refine ⟨List.nodup_dedup _, List.nodup_dedup _, ?_, ?_⟩
  · intro X hX; simp only [seqMapDedup, List.mem_dedup, List.mem_append] at hX
    rcases hX with h1 | h2; exact ha X h1; exact hant X h2
  · intro Y hY; simp only [seqMapDedup, List.mem_dedup, List.mem_append] at hY
    rcases hY with h1 | h2; exact hs Y h1; exact hsuc Y h2

private theorem stepsInU_mono {n : Nat} {U₁ U₂ : List (DTForm n)} (hsub : ∀ X ∈ U₁, X ∈ U₂)
    {ss : List (LDTHypStep n)} (h : stepsInU U₁ ss) : stepsInU U₂ ss := by
  intro s hs; obtain ⟨h1, h2, h3, h4⟩ := h s hs
  exact ⟨h1, h2, fun X hX => hsub X (h3 X hX), fun Y hY => hsub Y (h4 Y hY)⟩

/-- Helper: lift a valid `TreeLDT` whose step sequents lie in `U` into a deduplicated `LDTHypStep`
list with zero hypothesis uses. -/
private theorem treeLDT_toHyp_inU {n : Nat} (hyps : List (List (DTForm n)))
    (U : List (DTForm n)) (t : TreeLDT n) (hv : t.isValid = true)
    (hU : ∀ s ∈ t.toSteps 0, (∀ X ∈ s.sequent.ant, X ∈ U) ∧ (∀ Y ∈ s.sequent.suc, Y ∈ U)) :
    ∃ (ss : List (LDTHypStep n)) (hne : ss ≠ []),
      ldtHypStepsValid hyps [] ss = true ∧
      stepsInU U ss ∧
      (ss.getLast hne).sequent =
        ⟨t.sequent.ant.dedup, t.sequent.suc.dedup⟩ ∧
      ss.length = (t.toSteps 0).length := by
  have hsp := t.toSteps_spec []
  obtain ⟨_, ⟨hne_t, hlast_t⟩, hval_t, _⟩ := hsp
  have hval_t' := hval_t hv
  simp only [List.length_nil] at hne_t hlast_t hval_t'
  let ss₀ := (t.toSteps 0).map ldtStepToHyp
  let ss := ss₀.map (mapHypStep 0 [] [] (fun H S => .hyp H S))
  have hne₀ : ss₀ ≠ [] := by simp [ss₀, hne_t]
  have hne : ss ≠ [] := by simp [ss, hne₀]
  have hval' : ldtHypStepsValid hyps [] ss = true := by
    have := mapHypStep_valid (hyps₁ := []) (hyps₂ := hyps) [] [] [] (fun H S => .hyp H S)
      (fun _ _ => rfl) (fun _ _ _ hH _ => False.elim (List.not_mem_nil hH)) [] ss₀
      (ldtStepToHyp_valid [] [] (t.toSteps 0) hval_t')
    simpa [ss] using this
  have hinU : stepsInU U ss := by
    intro st hst; obtain ⟨st₁, hst₁, rfl⟩ := List.mem_map.mp hst
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hst₁
    rw [mapHypStep_sequent 0 [] [] (fun H S => .hyp H S) (fun _ _ => rfl), ldtStepToHyp_sequent]
    obtain ⟨ha, hs⟩ := hU s₀ hs₀
    exact ⟨List.nodup_dedup _, List.nodup_dedup _,
      fun X hX => ha X (List.mem_dedup.mp (by simpa [seqMapDedup] using hX)),
      fun Y hY => hs Y (List.mem_dedup.mp (by simpa [seqMapDedup] using hY))⟩
  have hlast : (ss.getLast hne).sequent = ⟨t.sequent.ant.dedup, t.sequent.suc.dedup⟩ := by
    simp only [ss, ss₀, List.getLast_map,
      mapHypStep_sequent 0 [] [] (fun H S => .hyp H S) (fun _ _ => rfl),
      ldtStepToHyp_sequent, hlast_t, seqMapDedup, List.nil_append]
  exact ⟨ss, hne, hval', hinU, hlast, by simp [ss, ss₀]⟩

/-- Helper: append a single valid `struct` step at the end of a nonempty `LDTHypStep` list. -/
private theorem append_hyp_struct {n : Nat} {hyps : List (List (DTForm n))} {U : List (DTForm n)}
    (ss : List (LDTHypStep n)) (hne : ss ≠ []) (hv : ldtHypStepsValid hyps [] ss = true)
    (hinU : stepsInU U ss) (S : BDKSeq (DTForm n))
    (hSnd : S.ant.Nodup ∧ S.suc.Nodup) (hSU : (∀ X ∈ S.ant, X ∈ U) ∧ (∀ Y ∈ S.suc, Y ∈ U))
    (hsubA : ∀ X ∈ (ss.getLast hne).sequent.ant, X ∈ S.ant)
    (hsubS : ∀ Y ∈ (ss.getLast hne).sequent.suc, Y ∈ S.suc) :
    let ss' := ss ++ [.struct (ss.length - 1) S]
    ∃ hne' : ss' ≠ [], ldtHypStepsValid hyps [] ss' = true ∧ stepsInU U ss' ∧
      (ss'.getLast hne').sequent = S ∧ ss'.length = ss.length + 1 := by
  intro ss'
  have hne' : ss' ≠ [] := by simp [ss']
  have hval' : ldtHypStepsValid hyps [] ss' = true := by
    rw [ldtHypStepsValid_append, List.nil_append, Bool.and_eq_true]
    refine ⟨hv, ?_⟩
    simp only [ldtHypStepsValid, Bool.and_true, LDTHypStep.isValid]
    have hget : GetElem?.getElem? (ss.map LDTHypStep.sequent) (ss.length - 1) = some (ss.getLast hne).sequent := by
      rw [List.getElem?_map,
        List.getElem?_eq_getElem (by have := List.length_pos_of_ne_nil hne; omega),
        Option.map_some, ← List.getLast_eq_getElem hne]
    rw [hget, Bool.and_eq_true, listSubBool_eq_true_iff, listSubBool_eq_true_iff]
    exact ⟨hsubA, hsubS⟩
  have hinU' : stepsInU U ss' :=
    stepsInU_append hinU (fun s hs => by
      obtain rfl := List.mem_singleton.mp hs
      exact ⟨hSnd.1, hSnd.2, hSU.1, hSU.2⟩)
  exact ⟨hne', hval', hinU', by simp [ss', LDTHypStep.sequent], by simp [ss']⟩

/-- **Claim 4.8 (Buss–Das–Knop 2020):** Every valid normal-form `Tree-LNDT` derivation `t` of
`Γ ⟹ Δ` translates into a hypothesis-indexed DAG `LDT` derivation of
`⟹ (Δ.flatMap ndtDisjuncts).dedup` from hypotheses `Γ.map ndtDisjuncts`, with deduplicated
sequents inside `treeLNDTUniverse t` and step count `≤ 30 * t.size ^ 2`. -/
theorem treeLNDT_to_hypDAG {n : Nat} :
    ∀ t : TreeLNDT n, t.isValid = true → t.allForm NDTForm.isNormalForm = true →
      ∃ (ss : List (LDTHypStep n)) (hne : ss ≠ []),
        ldtHypStepsValid (t.sequent.ant.map ndtDisjuncts) [] ss = true ∧
        stepsInU (treeLNDTUniverse t) ss ∧
        (ss.getLast hne).sequent = ⟨[], (t.sequent.suc.flatMap ndtDisjuncts).dedup⟩ ∧
        ss.length ≤ 30 * t.size ^ 2 := by
  have hmem_seq : ∀ (S : BDKSeq (NDTForm n)) (U : List (DTForm n)),
      (∀ X ∈ (S.ant.flatMap ndtDisjuncts ++ S.suc.flatMap ndtDisjuncts).flatMap dtSub, X ∈ U) →
      (∀ X ∈ S.ant.flatMap ndtDisjuncts, X ∈ U) ∧ (∀ Y ∈ S.suc.flatMap ndtDisjuncts, Y ∈ U) := by
    intro S U h
    exact ⟨fun X hX => h X (List.mem_flatMap.mpr ⟨X, List.mem_append_left _ hX, mem_dtSub_self X⟩),
      fun Y hY => h Y (List.mem_flatMap.mpr ⟨Y, List.mem_append_right _ hY, mem_dtSub_self Y⟩)⟩
  intro t; induction t with
  | axId p S =>
      intro hv _
      simp only [TreeLNDT.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hU : ∀ Y ∈ (S.suc.flatMap ndtDisjuncts).dedup, Y ∈ treeLNDTUniverse (.axId p S) := by
        intro Y hY; simp only [List.mem_dedup] at hY
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_flatMap.mpr ⟨Y, List.mem_append_right _ hY, mem_dtSub_self Y⟩))
      have hp_in_suc : DTForm.atom p ∈ (S.suc.flatMap ndtDisjuncts).dedup :=
        List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨.atom p, hv.2, List.mem_cons_self⟩)
      have hp_hyp : [DTForm.atom p] ∈ S.ant.map ndtDisjuncts := by
        simpa [ndtDisjuncts, ndtToDT] using List.mem_map_of_mem (f := ndtDisjuncts) hv.1
      refine ⟨[.hyp [.atom p] ⟨[], (S.suc.flatMap ndtDisjuncts).dedup⟩], by simp, ?_, ?_, rfl, ?_⟩
      · simp only [ldtHypStepsValid, Bool.and_true, LDTHypStep.isValid, Bool.and_eq_true,
          decide_eq_true_eq, listSubBool_eq_true_iff]
        exact ⟨hp_hyp, fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact hp_in_suc⟩
      · intro s hs; obtain rfl := List.mem_singleton.mp hs
        exact ⟨List.nodup_nil, List.nodup_dedup _, fun _ h => False.elim (List.not_mem_nil h), hU⟩
      · have := S.size_pos NDTForm.size; simp only [List.length_singleton, TreeLNDT.size]; nlinarith
  | axEM p S =>
      intro hv _
      simp only [TreeLNDT.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hU : ∀ Y ∈ (S.suc.flatMap ndtDisjuncts).dedup, Y ∈ treeLNDTUniverse (.axEM p S) := by
        intro Y hY; simp only [List.mem_dedup] at hY
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_flatMap.mpr ⟨Y, List.mem_append_right _ hY, mem_dtSub_self Y⟩))
      have hp1 : DTForm.atom p ∈ (S.suc.flatMap ndtDisjuncts).dedup :=
        List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨.atom p, hv.1, List.mem_cons_self⟩)
      have hp2 : DTForm.atom (negLit p) ∈ (S.suc.flatMap ndtDisjuncts).dedup :=
        List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨.atom (negLit p), hv.2, List.mem_cons_self⟩)
      refine ⟨[.axEM p ⟨[], (S.suc.flatMap ndtDisjuncts).dedup⟩], by simp, ?_, ?_, rfl, ?_⟩
      · simp only [ldtHypStepsValid, Bool.and_true, LDTHypStep.isValid, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨hp1, hp2⟩
      · intro s hs; obtain rfl := List.mem_singleton.mp hs
        exact ⟨List.nodup_nil, List.nodup_dedup _, fun _ h => False.elim (List.not_mem_nil h), hU⟩
      · have := S.size_pos NDTForm.size; simp only [List.length_singleton, TreeLNDT.size]; nlinarith
  | axContra p S =>
      intro hv _
      simp only [TreeLNDT.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      set suc' := (S.suc.flatMap ndtDisjuncts).dedup
      have hU : ∀ Y ∈ suc', Y ∈ treeLNDTUniverse (.axContra p S) := by
        intro Y hY; simp only [suc', List.mem_dedup] at hY
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_flatMap.mpr ⟨Y, List.mem_append_right _ hY, mem_dtSub_self Y⟩))
      have hp1 : [DTForm.atom p] ∈ S.ant.map ndtDisjuncts := by
        simpa [ndtDisjuncts, ndtToDT] using List.mem_map_of_mem (f := ndtDisjuncts) hv.1
      have hp2 : [DTForm.atom (negLit p)] ∈ S.ant.map ndtDisjuncts := by
        simpa [ndtDisjuncts, ndtToDT] using List.mem_map_of_mem (f := ndtDisjuncts) hv.2
      have hne_lit : DTForm.atom p ≠ DTForm.atom (negLit p) := by
        intro heq; injection heq with hlit; exact negLit_ne_self p hlit.symm
      let ss : List (LDTHypStep n) :=
        [ .hyp [.atom p] ⟨[], [.atom p]⟩,
          .hyp [.atom (negLit p)] ⟨[], [.atom (negLit p)]⟩,
          .axContra p ⟨[.atom p, .atom (negLit p)], suc'⟩,
          .cut 0 2 (.atom p) ⟨[.atom (negLit p)], suc'⟩,
          .cut 1 3 (.atom (negLit p)) ⟨[], suc'⟩ ]
      refine ⟨ss, by simp [ss], ?_, ?_, rfl, ?_⟩
      · simp only [ss, ldtHypStepsValid, LDTHypStep.isValid, LDTHypStep.sequent,
          List.nil_append, List.cons_append, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq,
          listSubBool_eq_true_iff]
        refine ⟨⟨hp1, fun _ h => h⟩, ⟨hp2, fun _ h => h⟩, ⟨List.mem_cons_self,
          List.mem_cons_of_mem _ List.mem_cons_self⟩,
          ⟨⟨⟨fun _ h => False.elim (List.not_mem_nil h), fun X hX => by
              obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self⟩,
            fun X hX => hX⟩, fun _ h => h⟩,
          ⟨⟨⟨fun _ h => False.elim (List.not_mem_nil h), fun X hX => by
              obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self⟩,
            fun X hX => hX⟩, fun _ h => h⟩⟩
      · intro s hs; simp only [ss, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl
        · exact ⟨List.nodup_nil, List.nodup_singleton _, fun _ h => False.elim (List.not_mem_nil h),
            fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self⟩
        · exact ⟨List.nodup_nil, List.nodup_singleton _, fun _ h => False.elim (List.not_mem_nil h),
            fun Y hY => by
              obtain rfl := List.mem_singleton.mp hY
              exact List.mem_cons_of_mem _ List.mem_cons_self⟩
        · exact ⟨by simp [LDTHypStep.sequent, hne_lit], List.nodup_dedup _,
            fun X hX => by
              simp only [LDTHypStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hX
              rcases hX with rfl | rfl
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ List.mem_cons_self, hU⟩
        · exact ⟨List.nodup_singleton _, List.nodup_dedup _,
            fun X hX => by
              obtain rfl := List.mem_singleton.mp hX
              exact List.mem_cons_of_mem _ List.mem_cons_self, hU⟩
        · exact ⟨List.nodup_nil, List.nodup_dedup _, fun _ h => False.elim (List.not_mem_nil h), hU⟩
      · have := S.size_pos NDTForm.size; simp only [ss, List.length_cons, List.length_nil,
          TreeLNDT.size]; nlinarith
  | axFalse S =>
      intro hv _
      simp only [TreeLNDT.isValid, decide_eq_true_eq] at hv
      set suc' := (S.suc.flatMap ndtDisjuncts).dedup
      have hU : ∀ Y ∈ suc', Y ∈ treeLNDTUniverse (.axFalse S) := by
        intro Y hY; simp only [suc', List.mem_dedup] at hY
        exact List.mem_cons_of_mem _
          (List.mem_flatMap.mpr ⟨Y, List.mem_append_right _ hY, mem_dtSub_self Y⟩)
      have hf : [DTForm.const false] ∈ S.ant.map ndtDisjuncts := by
        simpa [ndtDisjuncts, ndtToDT] using List.mem_map_of_mem (f := ndtDisjuncts) hv
      let ss : List (LDTHypStep n) :=
        [ .hyp [.const false] ⟨[], [.const false]⟩,
          .axFalse ⟨[.const false], suc'⟩,
          .cut 0 1 (.const false) ⟨[], suc'⟩ ]
      refine ⟨ss, by simp [ss], ?_, ?_, rfl, ?_⟩
      · simp only [ss, ldtHypStepsValid, LDTHypStep.isValid, LDTHypStep.sequent,
          List.nil_append, List.cons_append, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq,
          listSubBool_eq_true_iff]
        exact ⟨⟨hf, fun _ h => h⟩, List.mem_cons_self,
          ⟨⟨⟨fun _ h => False.elim (List.not_mem_nil h), fun X hX => by
              obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self⟩,
            fun X hX => hX⟩, fun _ h => h⟩⟩
      · intro s hs; simp only [ss, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl
        · exact ⟨List.nodup_nil, List.nodup_singleton _, fun _ h => False.elim (List.not_mem_nil h),
            fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self⟩
        · exact ⟨List.nodup_singleton _, List.nodup_dedup _,
            fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self, hU⟩
        · exact ⟨List.nodup_nil, List.nodup_dedup _, fun _ h => False.elim (List.not_mem_nil h), hU⟩
      · have := S.size_pos NDTForm.size; simp only [ss, List.length_cons, List.length_nil,
          TreeLNDT.size]; nlinarith
  | axTrue S =>
      intro hv _
      simp only [TreeLNDT.isValid, decide_eq_true_eq] at hv
      set suc' := (S.suc.flatMap ndtDisjuncts).dedup
      have hU : ∀ Y ∈ suc', Y ∈ treeLNDTUniverse (.axTrue S) := by
        intro Y hY; simp only [suc', List.mem_dedup] at hY
        exact List.mem_cons_of_mem _
          (List.mem_flatMap.mpr ⟨Y, List.mem_append_right _ hY, mem_dtSub_self Y⟩)
      have ht : DTForm.const true ∈ suc' :=
        List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨.const true, hv, List.mem_cons_self⟩)
      refine ⟨[.axTrue ⟨[], suc'⟩], by simp, ?_, ?_, rfl, ?_⟩
      · simp only [ldtHypStepsValid, Bool.and_true, LDTHypStep.isValid, decide_eq_true_eq]; exact ht
      · intro s hs; obtain rfl := List.mem_singleton.mp hs
        exact ⟨List.nodup_nil, List.nodup_dedup _, fun _ h => False.elim (List.not_mem_nil h), hU⟩
      · have := S.size_pos NDTForm.size; simp only [List.length_singleton, TreeLNDT.size]; nlinarith
  | struct t S ih =>
      intro hv ha
      simp only [TreeLNDT.isValid, Bool.and_eq_true, listSubBool_eq_true_iff] at hv
      simp only [TreeLNDT.allForm, Bool.and_eq_true] at ha
      obtain ⟨ss, hne, hval, hinU, hlast, hlen⟩ := ih hv.1.1 ha.1
      have hval' : ldtHypStepsValid (S.ant.map ndtDisjuncts) [] ss = true :=
        ldtHypStepsValid_mono_hyps (fun H hH => by
          obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hH; exact List.mem_map_of_mem (hv.1.2 A hA))
          [] ss hval
      have hinU' : stepsInU (treeLNDTUniverse (.struct t S)) ss :=
        stepsInU_mono (fun X hX => List.mem_append_left _ hX) hinU
      have hSsub : ∀ Y ∈ (S.suc.flatMap ndtDisjuncts).dedup, Y ∈ treeLNDTUniverse (.struct t S) := by
        intro Y hY; simp only [List.mem_dedup] at hY
        exact List.mem_append_right _
          (List.mem_flatMap.mpr ⟨Y, List.mem_append_right _ hY, mem_dtSub_self Y⟩)
      obtain ⟨hne', hval2, hinU2, hlast2, hlen2⟩ :=
        append_hyp_struct ss hne hval' hinU' ⟨[], (S.suc.flatMap ndtDisjuncts).dedup⟩
          ⟨List.nodup_nil, List.nodup_dedup _⟩ ⟨fun _ h => False.elim (List.not_mem_nil h), hSsub⟩
          (by rw [hlast]; intro _ h; cases h)
          (by rw [hlast]; intro Y hY; simp only [List.mem_dedup, List.mem_flatMap] at hY ⊢
              obtain ⟨A, hA, hYA⟩ := hY; exact ⟨A, hv.2 A hA, hYA⟩)
      refine ⟨_, hne', hval2, hinU2, hlast2, ?_⟩
      have := t.size_pos; have := S.size_pos NDTForm.size
      simp only [TreeLNDT.size]; nlinarith
  | orR t A B S ih =>
      intro hv ha
      simp only [TreeLNDT.isValid, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      simp only [TreeLNDT.allForm, Bool.and_eq_true] at ha
      obtain ⟨ss, hne, hval, hinU, hlast, hlen⟩ := ih hv.1.1.1 ha.1
      have hval' : ldtHypStepsValid (S.ant.map ndtDisjuncts) [] ss = true :=
        ldtHypStepsValid_mono_hyps (fun H hH => by
          obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hH; exact List.mem_map_of_mem (hv.1.2 X hX))
          [] ss hval
      have hinU' : stepsInU (treeLNDTUniverse (.orR t A B S)) ss :=
        stepsInU_mono (fun X hX => List.mem_append_left _ hX) hinU
      have hSsub : ∀ Y ∈ (S.suc.flatMap ndtDisjuncts).dedup,
          Y ∈ treeLNDTUniverse (.orR t A B S) := by
        intro Y hY; simp only [List.mem_dedup] at hY
        exact List.mem_append_right _
          (List.mem_flatMap.mpr ⟨Y, List.mem_append_right _ hY, mem_dtSub_self Y⟩)
      obtain ⟨hne', hval2, hinU2, hlast2, hlen2⟩ :=
        append_hyp_struct ss hne hval' hinU' ⟨[], (S.suc.flatMap ndtDisjuncts).dedup⟩
          ⟨List.nodup_nil, List.nodup_dedup _⟩ ⟨fun _ h => False.elim (List.not_mem_nil h), hSsub⟩
          (by rw [hlast]; intro _ h; cases h)
          (by rw [hlast]; intro Y hY; simp only [List.mem_dedup, List.mem_flatMap] at hY ⊢
              obtain ⟨X, hX, hYX⟩ := hY
              rcases List.mem_cons.mp (hv.2 X hX) with hXA | hX'
              · exact ⟨.or A B, hv.1.1.2, List.mem_append_left _ (hXA ▸ hYX)⟩
              · rcases List.mem_cons.mp hX' with hXB | hX''
                · exact ⟨.or A B, hv.1.1.2, List.mem_append_right _ (hXB ▸ hYX)⟩
                · exact ⟨X, hX'', hYX⟩)
      refine ⟨_, hne', hval2, hinU2, hlast2, ?_⟩
      have := t.size_pos; have := S.size_pos NDTForm.size
      simp only [TreeLNDT.size]; nlinarith
  | cut t₁ t₂ A S ih₁ ih₂ =>
      intro hv ha
      simp only [TreeLNDT.isValid, Bool.and_eq_true, listSubBool_eq_true_iff] at hv
      simp only [TreeLNDT.allForm, Bool.and_eq_true] at ha
      obtain ⟨ss₁, hne₁, hval₁, hinU₁, hlast₁, hlen₁⟩ := ih₁ hv.1.1.1.1.1 ha.1.1
      obtain ⟨ss₂, hne₂, hval₂, hinU₂, hlast₂, hlen₂⟩ := ih₂ hv.1.1.1.1.2 ha.1.2
      set U := treeLNDTUniverse (.cut t₁ t₂ A S)
      set suc' := (S.suc.flatMap ndtDisjuncts).dedup
      have hU₁ : ∀ X ∈ treeLNDTUniverse t₁, X ∈ U := fun X hX =>
        List.mem_append_left _ (List.mem_append_left _ hX)
      have hU₂ : ∀ X ∈ treeLNDTUniverse t₂, X ∈ U := fun X hX =>
        List.mem_append_left _ (List.mem_append_right _ hX)
      have hSsub : ∀ Y ∈ suc', Y ∈ U := fun Y hY =>
        List.mem_append_right _
          (List.mem_flatMap.mpr ⟨Y, List.mem_append_right _ (List.mem_dedup.mp hY),
            mem_dtSub_self Y⟩)
      -- Check if A is actually used in t₂.sequent.ant
      by_cases hA_in : A ∈ t₂.sequent.ant
      · have hval₁' : ldtHypStepsValid (S.ant.map ndtDisjuncts) [] ss₁ = true :=
          ldtHypStepsValid_mono_hyps (fun H hH => by
            obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hH
            exact List.mem_map_of_mem (hv.1.1.1.2 X hX)) [] ss₁ hval₁
        have hidx₁ : GetElem?.getElem? (ss₁.map LDTHypStep.sequent) (ss₁.length - 1) =
            some ⟨[], (t₁.sequent.suc.flatMap ndtDisjuncts).dedup⟩ := by
          rw [List.getElem?_map,
            List.getElem?_eq_getElem (by have := List.length_pos_of_ne_nil hne₁; omega),
            Option.map_some, ← List.getLast_eq_getElem hne₁, hlast₁]
        let onHyp : List (DTForm n) → BDKSeq (DTForm n) → LDTHypStep n :=
          fun H S₀ => if H = ndtDisjuncts A then .struct (ss₁.length - 1) S₀ else .hyp H S₀
        let ss₂' := ss₂.map (mapHypStep ss₁.length [] suc' onHyp)
        have hne₂' : ss₂' ≠ [] := by simp [ss₂', hne₂]
        have hval₂' : ldtHypStepsValid (S.ant.map ndtDisjuncts)
            (ss₁.map LDTHypStep.sequent) ss₂' = true := by
          have := mapHypStep_valid (hyps₁ := t₂.sequent.ant.map ndtDisjuncts)
            (hyps₂ := S.ant.map ndtDisjuncts) (ss₁.map LDTHypStep.sequent) [] suc' onHyp
            (fun H S₀ => by dsimp only [onHyp]; split <;> rfl)
            (fun prev' H S₀ hH hHsuc => by
              dsimp only [onHyp]
              by_cases hHA : H = ndtDisjuncts A
              · subst hHA; simp only [ite_true, LDTHypStep.isValid]
                have hget : GetElem?.getElem? (ss₁.map LDTHypStep.sequent ++ prev') (ss₁.length - 1) =
                    some ⟨[], (t₁.sequent.suc.flatMap ndtDisjuncts).dedup⟩ := by
                  rw [List.getElem?_append_left
                    (by rw [List.length_map]; have := List.length_pos_of_ne_nil hne₁; omega)]
                  exact hidx₁
                rw [hget, Bool.and_eq_true, listSubBool_eq_true_iff, listSubBool_eq_true_iff]
                refine ⟨fun _ h => False.elim (List.not_mem_nil h), fun Y hY => ?_⟩
                simp only [List.mem_dedup, List.mem_flatMap] at hY
                obtain ⟨X, hX, hYX⟩ := hY
                simp only [seqMapDedup, List.mem_dedup, List.mem_append]
                rcases List.mem_cons.mp (hv.1.1.2 X hX) with rfl | hXs
                · exact Or.inr (hHsuc Y hYX)
                · exact Or.inl (List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨X, hXs, hYX⟩))
              · simp only [hHA, ite_false, LDTHypStep.isValid, Bool.and_eq_true,
                  decide_eq_true_eq, listSubBool_eq_true_iff]
                obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hH
                rcases List.mem_cons.mp (hv.1.2 X hX) with rfl | hXa
                · exact False.elim (hHA rfl)
                · exact ⟨List.mem_map_of_mem hXa, fun Y hY => by
                    simp only [seqMapDedup, List.mem_dedup, List.mem_append]
                    exact Or.inr (hHsuc Y hY)⟩)
            [] ss₂ hval₂
          simpa [ss₂', List.length_map] using this
        have hcomb_val : ldtHypStepsValid (S.ant.map ndtDisjuncts) [] (ss₁ ++ ss₂') = true := by
          rw [ldtHypStepsValid_append, List.nil_append, Bool.and_eq_true]
          exact ⟨hval₁', hval₂'⟩
        have hcomb_U : stepsInU U (ss₁ ++ ss₂') :=
          stepsInU_append (stepsInU_mono hU₁ hinU₁)
            (stepsInU_mapHyp ss₁.length [] suc' (fun _ h => False.elim (List.not_mem_nil h)) hSsub onHyp
              (fun H S₀ => by dsimp only [onHyp]; split <;> rfl) (stepsInU_mono hU₂ hinU₂))
        have hcomb_ne : ss₁ ++ ss₂' ≠ [] := by simp [hne₁]
        have hcomb_last : ((ss₁ ++ ss₂').getLast hcomb_ne).sequent =
            seqMapDedup [] suc' ⟨[], (t₂.sequent.suc.flatMap ndtDisjuncts).dedup⟩ := by
          rw [List.getLast_append_of_ne_nil _ hne₂']
          simp only [ss₂', List.getLast_map,
            mapHypStep_sequent ss₁.length [] suc' onHyp
              (fun H S₀ => by dsimp only [onHyp]; split <;> rfl), hlast₂]
        obtain ⟨hne', hval', hinU', hlast', hlen'⟩ :=
          append_hyp_struct (ss₁ ++ ss₂') hcomb_ne hcomb_val hcomb_U ⟨[], suc'⟩
            ⟨List.nodup_nil, List.nodup_dedup _⟩ ⟨fun _ h => False.elim (List.not_mem_nil h), hSsub⟩
            (by rw [hcomb_last]; simp [seqMapDedup])
            (by rw [hcomb_last]; intro Y hY
                simp only [seqMapDedup, List.mem_dedup, List.mem_append, List.mem_flatMap] at hY
                rcases hY with h1 | h2
                · exact h1
                · obtain ⟨X, hX, hYX⟩ := h2
                  exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨X, hv.2 X hX, hYX⟩))
        refine ⟨_, hne', hval', hinU', hlast', ?_⟩
        have := t₁.size_pos; have := t₂.size_pos; have := S.size_pos NDTForm.size
        simp only [List.length_append, ss₂', List.length_map, TreeLNDT.size] at hlen' ⊢
        nlinarith
      · -- Vacuous cut: A ∉ t₂.sequent.ant, so t₂ already uses only hypotheses in S.ant
        have hval₂' : ldtHypStepsValid (S.ant.map ndtDisjuncts) [] ss₂ = true :=
          ldtHypStepsValid_mono_hyps (fun H hH => by
            obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hH
            rcases List.mem_cons.mp (hv.1.2 X hX) with rfl | hXa
            · exact False.elim (hA_in hX)
            · exact List.mem_map_of_mem hXa) [] ss₂ hval₂
        obtain ⟨hne', hval', hinU', hlast', hlen'⟩ :=
          append_hyp_struct ss₂ hne₂ hval₂' (stepsInU_mono hU₂ hinU₂) ⟨[], suc'⟩
            ⟨List.nodup_nil, List.nodup_dedup _⟩ ⟨fun _ h => False.elim (List.not_mem_nil h), hSsub⟩
            (by rw [hlast₂]; intro _ h; cases h)
            (by rw [hlast₂]; intro Y hY; simp only [suc', List.mem_dedup, List.mem_flatMap] at hY ⊢
                obtain ⟨X, hX, hYX⟩ := hY; exact ⟨X, hv.2 X hX, hYX⟩)
        refine ⟨_, hne', hval', hinU', hlast', ?_⟩
        have := t₁.size_pos; have := t₂.size_pos; have := S.size_pos NDTForm.size
        simp only [TreeLNDT.size]; nlinarith
  | orL t₁ t₂ A B S ih₁ ih₂ =>
      intro hv ha
      simp only [TreeLNDT.isValid, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      simp only [TreeLNDT.allForm, Bool.and_eq_true] at ha
      obtain ⟨ss₁, hne₁, hval₁, hinU₁, hlast₁, hlen₁⟩ := ih₁ hv.1.1.1.1.1.1 ha.1.1
      obtain ⟨ss₂, hne₂, hval₂, hinU₂, hlast₂, hlen₂⟩ := ih₂ hv.1.1.1.1.1.2 ha.1.2
      set U := treeLNDTUniverse (.orL t₁ t₂ A B S)
      set suc' := (S.suc.flatMap ndtDisjuncts).dedup
      have hU₁ : ∀ X ∈ treeLNDTUniverse t₁, X ∈ U := fun X hX =>
        List.mem_append_left _ (List.mem_append_left _ hX)
      have hU₂ : ∀ X ∈ treeLNDTUniverse t₂, X ∈ U := fun X hX =>
        List.mem_append_left _ (List.mem_append_right _ hX)
      have hSsub : ∀ Y ∈ suc', Y ∈ U := fun Y hY =>
        List.mem_append_right _
          (List.mem_flatMap.mpr ⟨Y, List.mem_append_right _ (List.mem_dedup.mp hY),
            mem_dtSub_self Y⟩)
      have hBsub : ∀ Y ∈ ndtDisjuncts B, Y ∈ U := fun Y hY =>
        List.mem_append_right _ (List.mem_flatMap.mpr ⟨Y, List.mem_append_left _
          (List.mem_flatMap.mpr ⟨.or A B, hv.1.1.1.1.2, List.mem_append_right _ hY⟩),
          mem_dtSub_self Y⟩)
      have hAB_hyp : ndtDisjuncts A ++ ndtDisjuncts B ∈ S.ant.map ndtDisjuncts := by
        simpa [ndtDisjuncts] using List.mem_map_of_mem (f := ndtDisjuncts) hv.1.1.1.1.2
      -- Step 1: weaken ss₁ with ndtDisjuncts B, replacing .hyp (ndtDisjuncts A) with .hyp (A ++ B)
      let onHyp₁ : List (DTForm n) → BDKSeq (DTForm n) → LDTHypStep n :=
        fun H S₀ => if H = ndtDisjuncts A then .hyp (ndtDisjuncts A ++ ndtDisjuncts B) S₀
          else .hyp H S₀
      let ss₁' := ss₁.map (mapHypStep 0 [] (ndtDisjuncts B) onHyp₁)
      have hne₁' : ss₁' ≠ [] := by simp [ss₁', hne₁]
      have hval₁' : ldtHypStepsValid (S.ant.map ndtDisjuncts) [] ss₁' = true := by
        have := mapHypStep_valid (hyps₁ := t₁.sequent.ant.map ndtDisjuncts)
          (hyps₂ := S.ant.map ndtDisjuncts) [] [] (ndtDisjuncts B) onHyp₁
          (fun H S₀ => by dsimp only [onHyp₁]; split <;> rfl)
          (fun _ H S₀ hH hHsuc => by
            dsimp only [onHyp₁]
            by_cases hHA : H = ndtDisjuncts A
            · subst hHA; simp only [ite_true, LDTHypStep.isValid, Bool.and_eq_true,
                decide_eq_true_eq, listSubBool_eq_true_iff]
              refine ⟨hAB_hyp, fun Y hY => ?_⟩
              simp only [seqMapDedup, List.mem_dedup, List.mem_append]
              rcases List.mem_append.mp hY with h1 | h2
              · exact Or.inr (hHsuc Y h1)
              · exact Or.inl h2
            · simp only [hHA, ite_false, LDTHypStep.isValid, Bool.and_eq_true,
                decide_eq_true_eq, listSubBool_eq_true_iff]
              obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hH
              rcases List.mem_cons.mp (hv.1.1.1.2 X hX) with rfl | hXa
              · exact False.elim (hHA rfl)
              · exact ⟨List.mem_map_of_mem hXa, fun Y hY => by
                  simp only [seqMapDedup, List.mem_dedup, List.mem_append]; exact Or.inr (hHsuc Y hY)⟩)
          [] ss₁ hval₁
        simpa [ss₁'] using this
      have hlast₁' : (ss₁'.getLast hne₁').sequent =
          seqMapDedup [] (ndtDisjuncts B) ⟨[], (t₁.sequent.suc.flatMap ndtDisjuncts).dedup⟩ := by
        simp only [ss₁', List.getLast_map,
          mapHypStep_sequent 0 [] (ndtDisjuncts B) onHyp₁
            (fun H S₀ => by dsimp only [onHyp₁]; split <;> rfl), hlast₁]
      -- Step 2: weaken ss₂ with suc' and substitute ss₁' for .hyp (ndtDisjuncts B)
      have hidx₁ : GetElem?.getElem? (ss₁'.map LDTHypStep.sequent) (ss₁'.length - 1) =
          some (ss₁'.getLast hne₁').sequent := by
        rw [List.getElem?_map,
          List.getElem?_eq_getElem (by have := List.length_pos_of_ne_nil hne₁'; omega),
          Option.map_some, ← List.getLast_eq_getElem hne₁']
      let onHyp₂ : List (DTForm n) → BDKSeq (DTForm n) → LDTHypStep n :=
        fun H S₀ => if H = ndtDisjuncts B then .struct (ss₁'.length - 1) S₀ else .hyp H S₀
      let ss₂' := ss₂.map (mapHypStep ss₁'.length [] suc' onHyp₂)
      have hne₂' : ss₂' ≠ [] := by simp [ss₂', hne₂]
      have hval₂' : ldtHypStepsValid (S.ant.map ndtDisjuncts)
          (ss₁'.map LDTHypStep.sequent) ss₂' = true := by
        have := mapHypStep_valid (hyps₁ := t₂.sequent.ant.map ndtDisjuncts)
          (hyps₂ := S.ant.map ndtDisjuncts) (ss₁'.map LDTHypStep.sequent) [] suc' onHyp₂
          (fun H S₀ => by dsimp only [onHyp₂]; split <;> rfl)
          (fun prev' H S₀ hH hHsuc => by
            dsimp only [onHyp₂]
            by_cases hHB : H = ndtDisjuncts B
            · subst hHB; simp only [ite_true, LDTHypStep.isValid]
              have hget : GetElem?.getElem? (ss₁'.map LDTHypStep.sequent ++ prev') (ss₁'.length - 1) =
                  some (ss₁'.getLast hne₁').sequent := by
                have hpos1 := List.length_pos_of_ne_nil hne₁'
                rw [List.getElem?_append_left (by simp only [List.length_map]; omega)]
                exact hidx₁
              rw [hget, hlast₁', Bool.and_eq_true, listSubBool_eq_true_iff, listSubBool_eq_true_iff]
              refine ⟨fun _ h => by simp [seqMapDedup] at h, fun Y hY => ?_⟩
              simp only [seqMapDedup, List.mem_dedup, List.mem_append, List.mem_flatMap] at hY ⊢
              rcases hY with h1 | ⟨X, hX, hYX⟩
              · exact Or.inr (hHsuc Y h1)
              · exact Or.inl (List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨X, hv.1.1.2 X hX, hYX⟩))
            · simp only [hHB, ite_false, LDTHypStep.isValid, Bool.and_eq_true,
                decide_eq_true_eq, listSubBool_eq_true_iff]
              obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hH
              rcases List.mem_cons.mp (hv.1.2 X hX) with rfl | hXa
              · exact False.elim (hHB rfl)
              · exact ⟨List.mem_map_of_mem hXa, fun Y hY => by
                  simp only [seqMapDedup, List.mem_dedup, List.mem_append]; exact Or.inr (hHsuc Y hY)⟩)
          [] ss₂ hval₂
        simpa [ss₂', List.length_map] using this
      have hcomb_val : ldtHypStepsValid (S.ant.map ndtDisjuncts) [] (ss₁' ++ ss₂') = true := by
        rw [ldtHypStepsValid_append, List.nil_append, Bool.and_eq_true]
        exact ⟨hval₁', hval₂'⟩
      have hcomb_U : stepsInU U (ss₁' ++ ss₂') :=
        stepsInU_append
          (stepsInU_mapHyp 0 [] (ndtDisjuncts B) (fun _ h => False.elim (List.not_mem_nil h)) hBsub onHyp₁
            (fun H S₀ => by dsimp only [onHyp₁]; split <;> rfl) (stepsInU_mono hU₁ hinU₁))
          (stepsInU_mapHyp ss₁'.length [] suc' (fun _ h => False.elim (List.not_mem_nil h)) hSsub onHyp₂
            (fun H S₀ => by dsimp only [onHyp₂]; split <;> rfl) (stepsInU_mono hU₂ hinU₂))
      have hcomb_ne : ss₁' ++ ss₂' ≠ [] := by simp [hne₁']
      have hcomb_last : ((ss₁' ++ ss₂').getLast hcomb_ne).sequent =
          seqMapDedup [] suc' ⟨[], (t₂.sequent.suc.flatMap ndtDisjuncts).dedup⟩ := by
        rw [List.getLast_append_of_ne_nil _ hne₂']
        simp only [ss₂', List.getLast_map,
          mapHypStep_sequent ss₁'.length [] suc' onHyp₂
            (fun H S₀ => by dsimp only [onHyp₂]; split <;> rfl), hlast₂]
      obtain ⟨hne', hval', hinU', hlast', hlen'⟩ :=
        append_hyp_struct (ss₁' ++ ss₂') hcomb_ne hcomb_val hcomb_U ⟨[], suc'⟩
          ⟨List.nodup_nil, List.nodup_dedup _⟩ ⟨fun _ h => False.elim (List.not_mem_nil h), hSsub⟩
          (by rw [hcomb_last]; simp [seqMapDedup])
          (by rw [hcomb_last]; intro Y hY
              simp only [seqMapDedup, List.mem_dedup, List.mem_append, List.mem_flatMap] at hY
              rcases hY with h1 | ⟨X, hX, hYX⟩
              · exact h1
              · exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨X, hv.2 X hX, hYX⟩))
      refine ⟨_, hne', hval', hinU', hlast', ?_⟩
      have := t₁.size_pos; have := t₂.size_pos; have := S.size_pos NDTForm.size
      simp only [List.length_append, ss₁', ss₂', List.length_map, TreeLNDT.size] at hlen' ⊢
      nlinarith
  | decR t₁ t₂ A B p S ih₁ ih₂ =>
      intro hv ha
      simp only [TreeLNDT.isValid, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      simp only [TreeLNDT.allForm, Bool.and_eq_true] at ha
      obtain ⟨ss₁, hne₁, hval₁, hinU₁, hlast₁, hlen₁⟩ := ih₁ hv.1.1.1.1.1.1 ha.1.1
      obtain ⟨ss₂, hne₂, hval₂, hinU₂, hlast₂, hlen₂⟩ := ih₂ hv.1.1.1.1.1.2 ha.1.2
      -- Because S is in normal form and .ite A p B ∈ S.suc, A and B are pure DTForms!
      have hIn_nf : (NDTForm.ite A p B).isNormalForm = true := by
        simp only [BDKSeq.allForm, Bool.and_eq_true, List.all_eq_true] at ha
        exact ha.2.2 _ hv.1.1.1.1.2
      simp only [NDTForm.isNormalForm, NDTForm.isDT, Bool.and_eq_true] at hIn_nf
      have hdisjA : ndtDisjuncts A = [ndtToDT A] := ndtDisjuncts_of_isDT hIn_nf.1
      have hdisjB : ndtDisjuncts B = [ndtToDT B] := ndtDisjuncts_of_isDT hIn_nf.2
      set D_A := ndtToDT A; set D_B := ndtToDT B
      set U := treeLNDTUniverse (.decR t₁ t₂ A B p S)
      set suc' := (S.suc.flatMap ndtDisjuncts).dedup
      have hU₁ : ∀ X ∈ treeLNDTUniverse t₁, X ∈ U := fun X hX =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_append_left _ hX)))
      have hU₂ : ∀ X ∈ treeLNDTUniverse t₂, X ∈ U := fun X hX =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_append_right _ hX)))
      have hSsub : ∀ Y ∈ suc', Y ∈ U := fun Y hY =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨Y, List.mem_append_right _ (List.mem_dedup.mp hY),
            mem_dtSub_self Y⟩)))
      have hpU : DTForm.atom p ∈ U := List.mem_cons_self
      have hImem_suc : DTForm.ite D_A p D_B ∈ suc' :=
        List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨.ite A p B, hv.1.1.1.1.2, by
          simp [ndtDisjuncts, ndtToDT, D_A, D_B]⟩)
      have hval₁' : ldtHypStepsValid (S.ant.map ndtDisjuncts) [] ss₁ = true :=
        ldtHypStepsValid_mono_hyps (fun H hH => by
          obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hH
          exact List.mem_map_of_mem (hv.1.1.1.2 X hX)) [] ss₁ hval₁
      -- Add .atom p to antecedent of ss₂, killing .hyp [.atom p] into .axId p
      let onHyp₂ : List (DTForm n) → BDKSeq (DTForm n) → LDTHypStep n :=
        fun H S₀ => if H = [.atom p] then .axId p S₀ else .hyp H S₀
      let ss₂' := ss₂.map (mapHypStep ss₁.length [.atom p] [] onHyp₂)
      have hne₂' : ss₂' ≠ [] := by simp [ss₂', hne₂]
      have hval₂' : ldtHypStepsValid (S.ant.map ndtDisjuncts)
          (ss₁.map LDTHypStep.sequent) ss₂' = true := by
        have := mapHypStep_valid (hyps₁ := t₂.sequent.ant.map ndtDisjuncts)
          (hyps₂ := S.ant.map ndtDisjuncts) (ss₁.map LDTHypStep.sequent) [.atom p] [] onHyp₂
          (fun H S₀ => by dsimp only [onHyp₂]; split <;> rfl)
          (fun _ H S₀ hH hHsuc => by
            dsimp only [onHyp₂]
            by_cases hHp : H = [.atom p]
            · subst hHp; simp only [ite_true, LDTHypStep.isValid, seqMapDedup, Bool.and_eq_true,
                decide_eq_true_eq, List.mem_dedup, List.mem_append]
              exact ⟨Or.inl List.mem_cons_self, Or.inr (hHsuc _ List.mem_cons_self)⟩
            · simp only [hHp, ite_false, LDTHypStep.isValid, Bool.and_eq_true,
                decide_eq_true_eq, listSubBool_eq_true_iff]
              obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hH
              rcases List.mem_cons.mp (hv.1.2 X hX) with rfl | hXa
              · exact False.elim (hHp rfl)
              · exact ⟨List.mem_map_of_mem hXa, fun Y hY => by
                  simp only [seqMapDedup, List.mem_dedup, List.mem_append]; exact Or.inr (hHsuc Y hY)⟩)
          [] ss₂ hval₂
        simpa [ss₂', List.length_map] using this
      let finalStep : LDTHypStep n :=
        .decR (ss₁.length - 1) (ss₁.length + ss₂'.length - 1) D_A D_B p ⟨[], suc'⟩
      let ss := (ss₁ ++ ss₂') ++ [finalStep]
      have hne : ss ≠ [] := by simp [ss]
      have hval_fin : ldtHypStepsValid (S.ant.map ndtDisjuncts) [] ss = true := by
        rw [ldtHypStepsValid_append, List.nil_append, Bool.and_eq_true,
          ldtHypStepsValid_append, List.nil_append, Bool.and_eq_true]
        refine ⟨⟨hval₁', hval₂'⟩, ?_⟩
        simp only [ldtHypStepsValid, Bool.and_true, finalStep, LDTHypStep.isValid]
        have hlen1_pos := List.length_pos_of_ne_nil hne₁
        have hlen2_pos := List.length_pos_of_ne_nil hne₂'
        have hget1 : GetElem?.getElem? ((ss₁ ++ ss₂').map LDTHypStep.sequent) (ss₁.length - 1) =
            some ⟨[], (t₁.sequent.suc.flatMap ndtDisjuncts).dedup⟩ := by
          rw [List.map_append, List.getElem?_append_left (by rw [List.length_map]; omega),
            List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some,
            ← List.getLast_eq_getElem hne₁, hlast₁]
        have hget2 : GetElem?.getElem? ((ss₁ ++ ss₂').map LDTHypStep.sequent) (ss₁.length + ss₂'.length - 1) =
            some ⟨[.atom p], (t₂.sequent.suc.flatMap ndtDisjuncts).dedup⟩ := by
          rw [List.map_append, List.getElem?_append_right (by rw [List.length_map]; omega)]
          simp only [List.length_map]
          have hidx : ss₁.length + ss₂'.length - 1 - ss₁.length = ss₂'.length - 1 := by omega
          rw [hidx, List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some,
            ← List.getLast_eq_getElem hne₂']
          simp only [ss₂', List.getLast_map,
            mapHypStep_sequent ss₁.length [.atom p] [] onHyp₂
              (fun H S₀ => by dsimp only [onHyp₂]; split <;> rfl),
            hlast₂, seqMapDedup, List.append_nil, List.nil_append, dedup_singleton',
            dedup_dedup']
        rw [hget1, hget2, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, listSubBool_eq_true_iff, listSubBool_eq_true_iff,
          listSubBool_eq_true_iff, listSubBool_eq_true_iff]
        refine ⟨⟨⟨⟨hImem_suc, fun _ h => False.elim (List.not_mem_nil h)⟩, fun Y hY => ?_⟩, fun X hX => hX⟩,
          fun Y hY => ?_⟩
        · simp only [List.mem_dedup, List.mem_flatMap] at hY
          obtain ⟨X, hX, hYX⟩ := hY
          rcases List.mem_cons.mp (hv.1.1.2 X hX) with rfl | hX'
          · rw [hdisjA] at hYX; obtain rfl := List.mem_singleton.mp hYX; exact List.mem_cons_self
          · rcases List.mem_cons.mp hX' with rfl | hXs
            · simp only [ndtDisjuncts, ndtToDT] at hYX
              obtain rfl := List.mem_singleton.mp hYX
              exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨X, hXs, hYX⟩)))
        · simp only [List.mem_dedup, List.mem_flatMap] at hY
          obtain ⟨X, hX, hYX⟩ := hY
          rcases List.mem_cons.mp (hv.2 X hX) with rfl | hXs
          · rw [hdisjB] at hYX; obtain rfl := List.mem_singleton.mp hYX; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _
              (List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨X, hXs, hYX⟩))
      have hinU_fin : stepsInU U ss :=
        stepsInU_append
          (stepsInU_append (stepsInU_mono hU₁ hinU₁)
            (stepsInU_mapHyp ss₁.length [.atom p] []
              (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact hpU)
              (fun _ h => False.elim (List.not_mem_nil h)) onHyp₂
              (fun H S₀ => by dsimp only [onHyp₂]; split <;> rfl) (stepsInU_mono hU₂ hinU₂)))
          (fun s hs => by
            obtain rfl := List.mem_singleton.mp hs
            exact ⟨List.nodup_nil, List.nodup_dedup _, fun _ h => False.elim (List.not_mem_nil h), hSsub⟩)
      refine ⟨ss, hne, hval_fin, hinU_fin, by
          simp [ss, finalStep, LDTHypStep.sequent, TreeLNDT.sequent, suc'], ?_⟩
      have := t₁.size_pos; have := t₂.size_pos; have := S.size_pos NDTForm.size
      simp only [ss, ss₂', List.length_append, List.length_singleton, List.length_map,
        TreeLNDT.size]
      nlinarith
  | decL t₁ t₂ A B p S ih₁ ih₂ =>
      intro hv ha
      simp only [TreeLNDT.isValid, Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      simp only [TreeLNDT.allForm, Bool.and_eq_true] at ha
      obtain ⟨ss₁, hne₁, hval₁, hinU₁, hlast₁, hlen₁⟩ := ih₁ hv.1.1.1.1.1.1 ha.1.1
      obtain ⟨ss₂, hne₂, hval₂, hinU₂, hlast₂, hlen₂⟩ := ih₂ hv.1.1.1.1.1.2 ha.1.2
      have hIn_nf : (NDTForm.ite A p B).isNormalForm = true := by
        simp only [BDKSeq.allForm, Bool.and_eq_true, List.all_eq_true] at ha
        exact ha.2.1 _ hv.1.1.1.1.2
      simp only [NDTForm.isNormalForm, NDTForm.isDT, Bool.and_eq_true] at hIn_nf
      have hdisjA : ndtDisjuncts A = [ndtToDT A] := ndtDisjuncts_of_isDT hIn_nf.1
      have hdisjB : ndtDisjuncts B = [ndtToDT B] := ndtDisjuncts_of_isDT hIn_nf.2
      set D_A := ndtToDT A; set D_B := ndtToDT B
      set D_I : DTForm n := .ite D_A p D_B
      set U := treeLNDTUniverse (.decL t₁ t₂ A B p S)
      set suc' := (S.suc.flatMap ndtDisjuncts).dedup
      have hU₁ : ∀ X ∈ treeLNDTUniverse t₁, X ∈ U := fun X hX =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_append_left _ hX)))
      have hU₂ : ∀ X ∈ treeLNDTUniverse t₂, X ∈ U := fun X hX =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_append_right _ hX)))
      have hSsub : ∀ Y ∈ suc', Y ∈ U := fun Y hY =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨Y, List.mem_append_right _ (List.mem_dedup.mp hY),
            mem_dtSub_self Y⟩)))
      have hpU : DTForm.atom p ∈ U := List.mem_cons_self
      have hIsubU : ∀ X ∈ dtSub D_I, X ∈ U := fun X hX =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨D_I, List.mem_append_left _
            (List.mem_flatMap.mpr ⟨.ite A p B, hv.1.1.1.1.2, by
              simp [ndtDisjuncts, ndtToDT, D_I, D_A, D_B]⟩), hX⟩)))
      have hDA_U : ∀ X ∈ dtSub D_A, X ∈ U := fun X hX =>
        hIsubU X (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hX)))
      have hDB_U : ∀ X ∈ dtSub D_B, X ∈ U := fun X hX =>
        hIsubU X (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hX)))
      have hDI_hyp : [D_I] ∈ S.ant.map ndtDisjuncts := by
        simpa [ndtDisjuncts, ndtToDT, D_I, D_A, D_B] using
          List.mem_map_of_mem (f := ndtDisjuncts) hv.1.1.1.1.2
      -- Build the 2 tiny TreeLDT gadgets for D_I ⟹ D_A, p and D_I, p ⟹ D_B directly using treeLDT_id
      have hIsz : D_A.size + D_B.size + 1 ≤ S.size NDTForm.size := by
        have h1 := mem_sz_le_sum' NDTForm.size hv.1.1.1.1.2
        have h2 := ndtToDT_size_le A; have h3 := ndtToDT_size_le B
        simp only [NDTForm.size, BDKSeq.size] at h1 ⊢; dsimp only [D_A, D_B]; omega
      obtain ⟨hvA, _, hseqA, hnodesA, _⟩ := treeLDT_id_spec D_A [] [.atom p]
      obtain ⟨hvB, _, hseqB, hnodesB, _⟩ := treeLDT_id_spec D_B [.atom p] []
      let gL : TreeLDT n := .decL (treeLDT_id D_A [] [.atom p])
        (.axId p ⟨[.atom p, D_B], [D_A, .atom p]⟩) D_A D_B p ⟨[D_I], [D_A, .atom p]⟩
      let gR : TreeLDT n := .decL (.axId p ⟨[D_A, .atom p], [.atom p, D_B]⟩)
        (treeLDT_id D_B [.atom p] []) D_A D_B p ⟨[D_I, .atom p], [D_B]⟩
      have hvgL : gL.isValid = true :=
        TreeLDT.isValid_decL hvA (by simp [TreeLDT.isValid]) List.mem_cons_self
          (by rw [hseqA]; intro X hX; obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
          (by rw [hseqA]; intro Y hY; simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
              rcases hY with rfl | rfl
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_self)
          (by intro X hX; simp only [TreeLDT.sequent, List.mem_cons, List.not_mem_nil, or_false] at hX
              rcases hX with rfl | rfl
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ List.mem_cons_self)
          (by intro Y hY; exact hY)
      have hvgR : gR.isValid = true :=
        TreeLDT.isValid_decL (by simp [TreeLDT.isValid]) hvB List.mem_cons_self
          (by intro X hX; simp only [TreeLDT.sequent, List.mem_cons, List.not_mem_nil, or_false] at hX
              rcases hX with rfl | rfl
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          (by intro Y hY; simp only [TreeLDT.sequent, List.mem_cons, List.not_mem_nil, or_false] at hY
              rcases hY with rfl | rfl
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ List.mem_cons_self)
          (by rw [hseqB]; intro X hX; simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
              rcases hX with rfl | rfl
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_self)
          (by rw [hseqB]; intro Y hY; obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
      have hgL_U : ∀ s ∈ gL.toSteps 0, (∀ X ∈ s.sequent.ant, X ∈ U) ∧ (∀ Y ∈ s.sequent.suc, Y ∈ U) := by
        intro s hs; simp only [gL, TreeLDT.toSteps, List.mem_append, List.mem_singleton] at hs
        rcases hs with (h1 | h2) | rfl
        · exact treeLDT_id_mem_sub D_A [] [.atom p] U hDA_U (fun _ h => False.elim (List.not_mem_nil h))
            (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact hpU) s h1
        · obtain rfl := h2; simp only [LDTStep.sequent]
          exact ⟨fun X hX => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
              rcases hX with rfl | rfl; exact hpU; exact hDB_U _ (mem_dtSub_self _),
            fun Y hY => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
              rcases hY with rfl | rfl; exact hDA_U _ (mem_dtSub_self _); exact hpU⟩
        · simp only [LDTStep.sequent]
          exact ⟨fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact hIsubU _ List.mem_cons_self,
            fun Y hY => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
              rcases hY with rfl | rfl; exact hDA_U _ (mem_dtSub_self _); exact hpU⟩
      have hgR_U : ∀ s ∈ gR.toSteps 0, (∀ X ∈ s.sequent.ant, X ∈ U) ∧ (∀ Y ∈ s.sequent.suc, Y ∈ U) := by
        intro s hs; simp only [gR, TreeLDT.toSteps, List.mem_append, List.mem_singleton] at hs
        rcases hs with (h1 | h2) | rfl
        · obtain rfl := h1; simp only [LDTStep.sequent]
          exact ⟨fun X hX => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
              rcases hX with rfl | rfl; exact hDA_U _ (mem_dtSub_self _); exact hpU,
            fun Y hY => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
              rcases hY with rfl | rfl; exact hpU; exact hDB_U _ (mem_dtSub_self _)⟩
        · have hmem : s.sequent ∈ ((treeLDT_id D_B [.atom p] []).toSteps 0).map LDTStep.sequent := by
            rw [← treeLDT_toSteps_sequents_indep]; exact List.mem_map_of_mem h2
          obtain ⟨s₀, hs₀, heq⟩ := List.mem_map.mp hmem
          rw [← heq]
          exact treeLDT_id_mem_sub D_B [.atom p] [] U hDB_U
            (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact hpU)
            (fun _ h => False.elim (List.not_mem_nil h)) s₀ hs₀
        · simp only [LDTStep.sequent]
          exact ⟨fun X hX => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
              rcases hX with rfl | rfl; exact hIsubU _ List.mem_cons_self; exact hpU,
            fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact hDB_U _ (mem_dtSub_self _)⟩
      obtain ⟨sgL, hneL, hvalL, hinUL, hlastL, hlenL⟩ :=
        treeLDT_toHyp_inU (S.ant.map ndtDisjuncts) U gL hvgL hgL_U
      obtain ⟨sgR, hneR, hvalR, hinUR, hlastR, hlenR⟩ :=
        treeLDT_toHyp_inU (S.ant.map ndtDisjuncts) U gR hvgR hgR_U
      -- Build prefix P₁ = sgL ++ [.hyp [D_I] ⟨[], [D_I]⟩, .cut sgL_last_cut] deriving ⟹ [D_A, .atom p].dedup
      let p1_ext : List (LDTHypStep n) :=
        [ .hyp [D_I] ⟨[], [D_I]⟩,
          .cut sgL.length (sgL.length - 1) D_I ⟨[], ([D_A, .atom p]).dedup⟩ ]
      let P₁ := sgL ++ p1_ext
      have hP1_val : ldtHypStepsValid (S.ant.map ndtDisjuncts) [] P₁ = true := by
        rw [ldtHypStepsValid_append, List.nil_append, Bool.and_eq_true]
        refine ⟨hvalL, ?_⟩
        have hlenL_pos := List.length_pos_of_ne_nil hneL
        have hgetL : GetElem?.getElem? (sgL.map LDTHypStep.sequent) (sgL.length - 1) =
            some ⟨[D_I], ([D_A, .atom p]).dedup⟩ := by
          rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some,
            ← List.getLast_eq_getElem hneL, hlastL]
          simp [gL, TreeLDT.sequent]
        have hget_h : GetElem?.getElem?
            (sgL.map LDTHypStep.sequent ++ [⟨[], [D_I]⟩]) sgL.length = some ⟨[], [D_I]⟩ := by
          rw [List.getElem?_append_right (by rw [List.length_map]), List.length_map, Nat.sub_self]; rfl
        have hgetL2 : GetElem?.getElem? (sgL.map LDTHypStep.sequent ++ [⟨[], [D_I]⟩]) (sgL.length - 1) =
            some ⟨[D_I], ([D_A, .atom p]).dedup⟩ := by
          rw [List.getElem?_append_left (by rw [List.length_map]; omega)]; exact hgetL
        simp only [p1_ext, ldtHypStepsValid, LDTHypStep.isValid, LDTHypStep.sequent,
          hget_h, hgetL2, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq,
          listSubBool_eq_true_iff]
        exact ⟨⟨hDI_hyp, fun _ h => h⟩, ⟨⟨⟨fun _ h => False.elim (List.not_mem_nil h), fun Y hY => by
            obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self⟩,
          fun X hX => hX⟩, fun _ h => h⟩⟩
      have hP1_U : stepsInU U P₁ :=
        stepsInU_append hinUL (fun s hs => by
          simp only [p1_ext, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl
          · exact ⟨List.nodup_nil, List.nodup_singleton _, fun _ h => False.elim (List.not_mem_nil h),
              fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact hIsubU _ List.mem_cons_self⟩
          · exact ⟨List.nodup_nil, List.nodup_dedup _, fun _ h => False.elim (List.not_mem_nil h),
              fun Y hY => by
                simp only [LDTHypStep.sequent, List.mem_dedup, List.mem_cons, List.not_mem_nil,
                  or_false] at hY
                rcases hY with rfl | rfl; exact hDA_U _ (mem_dtSub_self _); exact hpU⟩)
      have hP1_last : GetElem?.getElem? (P₁.map LDTHypStep.sequent) (P₁.length - 1) =
          some ⟨[], ([D_A, .atom p]).dedup⟩ := by
        simp only [P₁, p1_ext, List.map_append, List.length_append, List.length_cons,
          List.length_nil]
        rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map]
        have : sgL.length + 2 - 1 - sgL.length = 1 := by omega
        rw [this]; rfl
      -- Substitute P₁ (⟹ D_A, p) for .hyp [D_A] inside ss₁ (weakened by .atom p) -> ⟹ (.atom p :: suc').dedup
      let onHyp₁ : List (DTForm n) → BDKSeq (DTForm n) → LDTHypStep n :=
        fun H S₀ => if H = [D_A] then .struct (P₁.length - 1) S₀ else .hyp H S₀
      let ss₁' := ss₁.map (mapHypStep P₁.length [] [.atom p] onHyp₁)
      have hne₁' : ss₁' ≠ [] := by simp [ss₁', hne₁]
      have hval₁' : ldtHypStepsValid (S.ant.map ndtDisjuncts)
          (P₁.map LDTHypStep.sequent) ss₁' = true := by
        have := mapHypStep_valid (hyps₁ := t₁.sequent.ant.map ndtDisjuncts)
          (hyps₂ := S.ant.map ndtDisjuncts) (P₁.map LDTHypStep.sequent) [] [.atom p] onHyp₁
          (fun H S₀ => by dsimp only [onHyp₁]; split <;> rfl)
          (fun prev' H S₀ hH hHsuc => by
            dsimp only [onHyp₁]
            by_cases hHA : H = [D_A]
            · subst hHA; simp only [ite_true, LDTHypStep.isValid]
              have hP1_pos : 0 < P₁.length := by simp [P₁, p1_ext]
              have hget : GetElem?.getElem? (P₁.map LDTHypStep.sequent ++ prev') (P₁.length - 1) =
                  some ⟨[], ([D_A, .atom p]).dedup⟩ := by
                rw [List.getElem?_append_left (by rw [List.length_map]; omega)]; exact hP1_last
              rw [hget, Bool.and_eq_true, listSubBool_eq_true_iff, listSubBool_eq_true_iff]
              refine ⟨fun _ h => False.elim (List.not_mem_nil h), fun Y hY => ?_⟩
              simp only [List.mem_dedup, List.mem_cons, List.not_mem_nil, or_false] at hY
              simp only [seqMapDedup, List.mem_dedup, List.mem_append]
              rcases hY with rfl | rfl
              · exact Or.inr (hHsuc _ List.mem_cons_self)
              · exact Or.inl List.mem_cons_self
            · simp only [hHA, ite_false, LDTHypStep.isValid, Bool.and_eq_true,
                decide_eq_true_eq, listSubBool_eq_true_iff]
              obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hH
              rcases List.mem_cons.mp (hv.1.1.1.2 X hX) with rfl | hXa
              · exact False.elim (hHA hdisjA)
              · exact ⟨List.mem_map_of_mem hXa, fun Y hY => by
                  simp only [seqMapDedup, List.mem_dedup, List.mem_append]; exact Or.inr (hHsuc Y hY)⟩)
          [] ss₁ hval₁
        simpa [ss₁', List.length_map] using this
      -- Now append P₂ = sgR (shifted by P₁.length + ss₁'.length) + hyp [D_I] + cut -> .atom p ⟹ [D_B]
      let B1 := P₁ ++ ss₁'
      have hB1_val : ldtHypStepsValid (S.ant.map ndtDisjuncts) [] B1 = true := by
        rw [ldtHypStepsValid_append, List.nil_append, Bool.and_eq_true]; exact ⟨hP1_val, hval₁'⟩
      have hB1_U : stepsInU U B1 :=
        stepsInU_append hP1_U
          (stepsInU_mapHyp P₁.length [] [.atom p] (fun _ h => False.elim (List.not_mem_nil h))
            (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact hpU) onHyp₁
            (fun H S₀ => by dsimp only [onHyp₁]; split <;> rfl) (stepsInU_mono hU₁ hinU₁))
      let sgR' := sgR.map (mapHypStep B1.length [] [] (fun H S₀ => .hyp H S₀))
      have hsgR'_val : ldtHypStepsValid (S.ant.map ndtDisjuncts)
          (B1.map LDTHypStep.sequent) sgR' = true := by
        have := mapHypStep_valid (hyps₁ := S.ant.map ndtDisjuncts) (hyps₂ := S.ant.map ndtDisjuncts)
          (B1.map LDTHypStep.sequent) [] [] (fun H S₀ => .hyp H S₀) (fun _ _ => rfl)
          (fun _ H S₀ hH hHsuc => by
            simp only [LDTHypStep.isValid, seqMapDedup, Bool.and_eq_true, decide_eq_true_eq,
              listSubBool_eq_true_iff, List.nil_append, List.mem_dedup]
            exact ⟨hH, hHsuc⟩)
          [] sgR hvalR
        simpa [sgR', List.length_map] using this
      let p2_ext : List (LDTHypStep n) :=
        [ .hyp [D_I] ⟨[], [D_I]⟩,
          .cut (B1.length + sgR'.length) (B1.length + sgR'.length - 1) D_I ⟨[.atom p], [D_B]⟩ ]
      let B2 := B1 ++ sgR' ++ p2_ext
      have hsgR'_last : GetElem?.getElem? ((B1 ++ sgR').map LDTHypStep.sequent) (B1.length + sgR'.length - 1) =
          some ⟨([D_I, .atom p]).dedup, [D_B]⟩ := by
        have hlenR_pos : 0 < sgR'.length := by simp [sgR', List.length_pos_of_ne_nil hneR]
        rw [List.map_append, List.getElem?_append_right (by rw [List.length_map]; omega)]
        simp only [List.length_map]
        have hidx : B1.length + sgR'.length - 1 - B1.length = sgR'.length - 1 := by omega
        have hneR' : sgR' ≠ [] := by simp [sgR', hneR]
        rw [hidx, List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some,
          ← List.getLast_eq_getElem hneR']
        simp only [sgR', List.getLast_map,
          mapHypStep_sequent B1.length [] [] (fun H S₀ => .hyp H S₀) (fun _ _ => rfl),
          hlastR, gR, TreeLDT.sequent, seqMapDedup, List.nil_append, dedup_singleton', dedup_dedup']
      have hB2_val : ldtHypStepsValid (S.ant.map ndtDisjuncts) [] B2 = true := by
        rw [ldtHypStepsValid_append, List.nil_append, Bool.and_eq_true,
          ldtHypStepsValid_append, List.nil_append, Bool.and_eq_true]
        refine ⟨⟨hB1_val, hsgR'_val⟩, ?_⟩
        have hlenR_pos : 0 < sgR'.length := by simp [sgR', List.length_pos_of_ne_nil hneR]
        have hget_h : GetElem?.getElem? ((B1 ++ sgR').map LDTHypStep.sequent ++ [⟨[], [D_I]⟩])
            (B1.length + sgR'.length) = some ⟨[], [D_I]⟩ := by
          rw [List.getElem?_append_right (by simp)]
          simp only [List.length_map, List.length_append, Nat.sub_self]; rfl
        have hgetR2 : GetElem?.getElem? ((B1 ++ sgR').map LDTHypStep.sequent ++ [⟨[], [D_I]⟩])
            (B1.length + sgR'.length - 1) = some ⟨([D_I, .atom p]).dedup, [D_B]⟩ := by
          rw [List.getElem?_append_left (by simp; omega)]; exact hsgR'_last
        simp only [p2_ext, ldtHypStepsValid, LDTHypStep.isValid, LDTHypStep.sequent,
          hget_h, hgetR2, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq,
          listSubBool_eq_true_iff]
        refine ⟨⟨hDI_hyp, fun _ h => h⟩, ⟨⟨⟨fun _ h => False.elim (List.not_mem_nil h), fun Y hY => by
            obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self⟩,
          fun X hX => by
            simp only [List.mem_dedup, List.mem_cons, List.not_mem_nil, or_false] at hX
            rcases hX with rfl | rfl; exact List.mem_cons_self
            exact List.mem_cons_of_mem _ List.mem_cons_self⟩, fun _ h => h⟩⟩
      have hB2_U : stepsInU U B2 :=
        stepsInU_append
          (stepsInU_append hB1_U
            (stepsInU_mapHyp B1.length [] []
              (fun _ h => False.elim (List.not_mem_nil h))
              (fun _ h => False.elim (List.not_mem_nil h))
              (fun H S₀ => .hyp H S₀) (fun _ _ => rfl) hinUR))
          (fun s hs => by
            simp only [p2_ext, List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl
            · exact ⟨List.nodup_nil, List.nodup_singleton _, fun _ h => False.elim (List.not_mem_nil h),
                fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact hIsubU _ List.mem_cons_self⟩
            · exact ⟨List.nodup_singleton _, List.nodup_singleton _,
                fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact hpU,
                fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact hDB_U _ (mem_dtSub_self _)⟩)
      have hB2_last : GetElem?.getElem? (B2.map LDTHypStep.sequent) (B2.length - 1) = some ⟨[.atom p], [D_B]⟩ := by
        simp only [B2, p2_ext, List.map_append, List.length_append, List.length_cons, List.length_nil]
        rw [List.getElem?_append_right (by simp)]
        simp only [List.length_map, List.length_append]
        have : B1.length + sgR'.length + 2 - 1 - (B1.length + sgR'.length) = 1 := by omega
        rw [this]; rfl
      -- Substitute B2 (.atom p ⟹ [D_B]) for .hyp [D_B] and kill .hyp [.atom p] via .axId p inside ss₂
      let onHyp₂ : List (DTForm n) → BDKSeq (DTForm n) → LDTHypStep n :=
        fun H S₀ => if H = [.atom p] then .axId p S₀
          else if H = [D_B] then .struct (B2.length - 1) S₀ else .hyp H S₀
      let ss₂' := ss₂.map (mapHypStep B2.length [.atom p] [] onHyp₂)
      have hne₂' : ss₂' ≠ [] := by simp [ss₂', hne₂]
      have hval₂' : ldtHypStepsValid (S.ant.map ndtDisjuncts)
          (B2.map LDTHypStep.sequent) ss₂' = true := by
        have := mapHypStep_valid (hyps₁ := t₂.sequent.ant.map ndtDisjuncts)
          (hyps₂ := S.ant.map ndtDisjuncts) (B2.map LDTHypStep.sequent) [.atom p] [] onHyp₂
          (fun H S₀ => by dsimp only [onHyp₂]; split <;> (try split) <;> rfl)
          (fun prev' H S₀ hH hHsuc => by
            dsimp only [onHyp₂]
            by_cases hHp : H = [.atom p]
            · subst hHp; simp only [ite_true, LDTHypStep.isValid, seqMapDedup, Bool.and_eq_true,
                decide_eq_true_eq, List.mem_dedup, List.mem_append]
              exact ⟨Or.inl List.mem_cons_self, Or.inr (hHsuc _ List.mem_cons_self)⟩
            · simp only [hHp, ite_false]
              by_cases hHB : H = [D_B]
              · subst hHB; simp only [ite_true, LDTHypStep.isValid]
                have hB2_pos : 0 < B2.length := by simp [B2, p2_ext]
                have hget : GetElem?.getElem? (B2.map LDTHypStep.sequent ++ prev') (B2.length - 1) =
                    some ⟨[.atom p], [D_B]⟩ := by
                  rw [List.getElem?_append_left (by rw [List.length_map]; omega)]; exact hB2_last
                rw [hget, Bool.and_eq_true, listSubBool_eq_true_iff, listSubBool_eq_true_iff]
                refine ⟨fun X hX => by
                    obtain rfl := List.mem_singleton.mp hX
                    simp only [seqMapDedup, List.mem_dedup, List.mem_append]
                    exact Or.inl List.mem_cons_self,
                  fun Y hY => by
                    obtain rfl := List.mem_singleton.mp hY
                    simp only [seqMapDedup, List.mem_dedup, List.mem_append]
                    exact Or.inr (hHsuc _ List.mem_cons_self)⟩
              · simp only [hHB, ite_false, LDTHypStep.isValid, Bool.and_eq_true,
                  decide_eq_true_eq, listSubBool_eq_true_iff]
                obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hH
                rcases List.mem_cons.mp (hv.1.2 X hX) with rfl | hX'
                · exact False.elim (hHp rfl)
                · rcases List.mem_cons.mp hX' with rfl | hXa
                  · exact False.elim (hHB hdisjB)
                  · exact ⟨List.mem_map_of_mem hXa, fun Y hY => by
                      simp only [seqMapDedup, List.mem_dedup, List.mem_append]
                      exact Or.inr (hHsuc Y hY)⟩)
          [] ss₂ hval₂
        simpa [ss₂', List.length_map] using this
      -- Final cut on .atom p between B1.last (⟹ .atom p, t₁.suc') and ss₂'.last (.atom p ⟹ t₂.suc')
      let B3 := B2 ++ ss₂'
      let finalCut : LDTHypStep n := .cut (B1.length - 1) (B3.length - 1) (.atom p) ⟨[], suc'⟩
      let ss := B3 ++ [finalCut]
      have hne : ss ≠ [] := by simp [ss]
      have hval_fin : ldtHypStepsValid (S.ant.map ndtDisjuncts) [] ss = true := by
        rw [ldtHypStepsValid_append, List.nil_append, Bool.and_eq_true,
          ldtHypStepsValid_append, List.nil_append, Bool.and_eq_true]
        refine ⟨⟨hB2_val, hval₂'⟩, ?_⟩
        simp only [ldtHypStepsValid, Bool.and_true, finalCut, LDTHypStep.isValid]
        have hB1_pos : 0 < B1.length := by simp [B1, List.length_pos_of_ne_nil hne₁']
        have hB1_le : B1.length ≤ B2.length := by simp [B2]
        have hget1 : GetElem?.getElem? (B3.map LDTHypStep.sequent) (B1.length - 1) =
            some (seqMapDedup [] [.atom p] ⟨[], (t₁.sequent.suc.flatMap ndtDisjuncts).dedup⟩) := by
          have h1 : B1.length - 1 < B1.length := by omega
          have h2 : B1.length - 1 < (B1 ++ sgR').length := by simp; omega
          have h3 : B1.length - 1 < B2.length := by simp [B2]; omega
          simp only [B3, B2, List.map_append]
          rw [List.getElem?_append_left (by simp; omega),
            List.getElem?_append_left (by simp; omega),
            List.getElem?_append_left (by simp; omega)]
          have hneB1 : B1 ≠ [] := by simp [B1, hne₁']
          rw [List.getElem?_map, List.getElem?_eq_getElem h1, Option.map_some,
            ← List.getLast_eq_getElem hneB1]
          simp only [B1, List.getLast_append_of_ne_nil _ hne₁', ss₁', List.getLast_map,
            mapHypStep_sequent P₁.length [] [.atom p] onHyp₁
              (fun H S₀ => by dsimp only [onHyp₁]; split <;> rfl), hlast₁]
        have hget2 : GetElem?.getElem? (B3.map LDTHypStep.sequent) (B3.length - 1) =
            some ⟨[.atom p], (t₂.sequent.suc.flatMap ndtDisjuncts).dedup⟩ := by
          have hneB3 : B3 ≠ [] := by simp [B3, hne₂']
          have hpos3 := List.length_pos_of_ne_nil hneB3
          rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some,
            ← List.getLast_eq_getElem hneB3]
          simp only [B3, List.getLast_append_of_ne_nil _ hne₂', ss₂', List.getLast_map,
            mapHypStep_sequent B2.length [.atom p] [] onHyp₂ (fun H S₀ => by
              dsimp only [onHyp₂]; split <;> (try split) <;> rfl),
            hlast₂, seqMapDedup, List.append_nil, List.nil_append, dedup_singleton',
            dedup_dedup']
        rw [hget1, hget2, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
          listSubBool_eq_true_iff, listSubBool_eq_true_iff, listSubBool_eq_true_iff,
          listSubBool_eq_true_iff]
        refine ⟨⟨⟨fun _ h => by simp [seqMapDedup] at h, fun Y hY => ?_⟩,
          fun X hX => hX⟩, fun Y hY => ?_⟩
        · simp only [seqMapDedup, List.mem_dedup, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false, List.mem_flatMap] at hY
          rcases hY with rfl | ⟨X, hX, hYX⟩
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp (hv.1.1.2 X hX) with rfl | hXs
            · simp only [ndtDisjuncts, ndtToDT] at hYX
              obtain rfl := List.mem_singleton.mp hYX; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _
                (List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨X, hXs, hYX⟩))
        · simp only [List.mem_dedup, List.mem_flatMap] at hY
          obtain ⟨X, hX, hYX⟩ := hY
          exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨X, hv.2 X hX, hYX⟩)
      have hinU_fin : stepsInU U ss :=
        stepsInU_append
          (stepsInU_append hB2_U
            (stepsInU_mapHyp B2.length [.atom p] []
              (fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact hpU)
              (fun _ h => False.elim (List.not_mem_nil h)) onHyp₂
              (fun H S₀ => by dsimp only [onHyp₂]; split <;> (try split) <;> rfl)
              (stepsInU_mono hU₂ hinU₂)))
          (fun s hs => by
            obtain rfl := List.mem_singleton.mp hs
            exact ⟨List.nodup_nil, List.nodup_dedup _, fun _ h => False.elim (List.not_mem_nil h), hSsub⟩)
      refine ⟨ss, hne, hval_fin, hinU_fin, by
          simp [ss, finalCut, LDTHypStep.sequent, TreeLNDT.sequent, suc'], ?_⟩
      have hlen_gL : (gL.toSteps 0).length ≤ 5 * D_A.size + 2 := by
        have h1 : (gL.toSteps 0).length = gL.nodes := by simpa using (gL.toSteps_spec []).1
        rw [h1]; simp only [gL, TreeLDT.nodes]; omega
      have hlen_gR : (gR.toSteps 0).length ≤ 5 * D_B.size + 2 := by
        have h1 : (gR.toSteps 0).length = gR.nodes := by simpa using (gR.toSteps_spec []).1
        rw [h1]; simp only [gR, TreeLDT.nodes]; omega
      have := t₁.size_pos; have := t₂.size_pos; have := S.size_pos NDTForm.size
      simp only [ss, B3, B2, B1, P₁, p1_ext, p2_ext, sgR', ss₁', ss₂', List.length_append,
        List.length_cons, List.length_nil, List.length_map, TreeLNDT.size] at hlenL hlenR ⊢
      nlinarith

/-- **Theorem 4.7, backward direction (Buss–Das–Knop 2020):** Every valid `Tree-LNDT` proof of a
`DTForm` sequent `dtSeqToNDT goal` translates into a polynomial-size DAG `LDT` proof of `goal`. -/
theorem treeLNDT_to_dagLDT {n : Nat} {goal : BDKSeq (DTForm n)}
    (t : TreeLNDT n) (hv : t.isValid = true) (hseq : t.sequent = dtSeqToNDT goal) :
    ∃ π : LDTProof goal, π.size ≤ 2000 * (2000 * (t.size + 1) ^ 6 + 2) ^ 4 := by
  obtain ⟨u, hvu, hau, hsequ, hszu⟩ :=
    treeLNDT_to_NF t hv (by rw [hseq]; exact dtSeqToNDT_isNormalForm goal)
  rw [hseq] at hsequ
  obtain ⟨ss, hne, hval, hinU, hlast, hlen⟩ := treeLNDT_to_hypDAG u hvu hau
  -- Build LDTBuf pushing treeLDT_id D [] [] once for each D ∈ goal.ant
  have hbuild_ids : ∀ (xs : List (DTForm n)) (b : LDTBuf n),
      ∃ (b' : LDTBuf n) (idIdx : DTForm n → Nat),
        (∀ i S, b.seqAt i = some S → b'.seqAt i = some S) ∧
        (∀ D ∈ xs, b'.seqAt (idIdx D) = some ⟨[D], [D]⟩) ∧
        b'.size ≤ b.size + 15 * (xs.map DTForm.size).sum * ((xs.map DTForm.size).sum + 3) := by
    intro xs; induction xs with
    | nil =>
        intro b
        exact ⟨b, fun _ => 0, fun _ _ h => h, fun _ h => False.elim (List.not_mem_nil h), Nat.le_add_right _ _⟩
    | cons D rest ih =>
        intro b
        obtain ⟨hvi, _, hseqi, _, hszi⟩ := treeLDT_id_spec D [] []
        let b1 := b.pushTree (treeLDT_id D [] []) hvi
        obtain ⟨b2, idx, hold2, hmap2, hsz2⟩ := ih b1
        refine ⟨b2, fun X => if X = D then b1.steps.length - 1 else idx X,
          fun i S h => hold2 i S (b.pushTree_old _ hvi h), ?_, ?_⟩
        · intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
          · simp only [ite_true]
            have h1 := b.pushTree_new (treeLDT_id X [] []) hvi
            rw [hseqi] at h1; exact hold2 _ _ h1
          · by_cases hXD : X = D
            · subst hXD; simp only [ite_true]
              have h1 := b.pushTree_new (treeLDT_id X [] []) hvi
              rw [hseqi] at h1; exact hold2 _ _ h1
            · simp only [hXD, ite_false]; exact hmap2 X hX'
        · have hb1sz := b.pushTree_size (treeLDT_id D [] []) hvi
          simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hszi
          simp only [List.map_cons, List.sum_cons]
          have h1 : 5 * D.size * (2 * D.size + 3) ≤ 15 * D.size * (D.size + 3) := by
            have : 5 * D.size * (2 * D.size + 3) = 10 * D.size ^ 2 + 15 * D.size := by ring
            have : 15 * D.size * (D.size + 3) = 15 * D.size ^ 2 + 45 * D.size := by ring
            omega
          have h2 : 15 * D.size * (D.size + 3) +
              15 * (rest.map DTForm.size).sum * ((rest.map DTForm.size).sum + 3) ≤
              15 * (D.size + (rest.map DTForm.size).sum) *
                (D.size + (rest.map DTForm.size).sum + 3) := by
            have : 15 * (D.size + (rest.map DTForm.size).sum) *
                (D.size + (rest.map DTForm.size).sum + 3) =
                15 * D.size * (D.size + 3) +
                15 * (rest.map DTForm.size).sum * ((rest.map DTForm.size).sum + 3) +
                30 * D.size * (rest.map DTForm.size).sum := by ring
            omega
          dsimp only [b1] at hb1sz hsz2; omega
  obtain ⟨b0, idIdx, _, hidMap, hb0sz⟩ := hbuild_ids goal.ant ⟨[], rfl⟩
  -- Convert every LDTHypStep in ss into a pure LDTStep appended after b0
  let off := b0.steps.length
  let toLDT : LDTHypStep n → LDTStep n
    | .hyp H S =>
        match H with
        | [D] => .struct (idIdx D) (seqMapDedup goal.ant [] S)
        | _ => .axTrue (seqMapDedup goal.ant [] S)
    | .axId p S => .axId p (seqMapDedup goal.ant [] S)
    | .axEM p S => .axEM p (seqMapDedup goal.ant [] S)
    | .axContra p S => .axContra p (seqMapDedup goal.ant [] S)
    | .axFalse S => .axFalse (seqMapDedup goal.ant [] S)
    | .axTrue S => .axTrue (seqMapDedup goal.ant [] S)
    | .struct i S => .struct (i + off) (seqMapDedup goal.ant [] S)
    | .cut i₁ i₂ A S => .cut (i₁ + off) (i₂ + off) A (seqMapDedup goal.ant [] S)
    | .decL i₁ i₂ A B p S => .decL (i₁ + off) (i₂ + off) A B p (seqMapDedup goal.ant [] S)
    | .decR i₁ i₂ A B p S => .decR (i₁ + off) (i₂ + off) A B p (seqMapDedup goal.ant [] S)
  have htoLDT_seq : ∀ st : LDTHypStep n, (toLDT st).sequent = seqMapDedup goal.ant [] st.sequent := by
    intro st; cases st with
    | hyp H S => cases H with
      | nil => rfl
      | cons D rest => cases rest <;> rfl
    | axId _ _ | axEM _ _ | axContra _ _ | axFalse _ | axTrue _
    | struct _ _ | cut _ _ _ _ | decL _ _ _ _ _ _ | decR _ _ _ _ _ _ => rfl
  have hhyps_eq : u.sequent.ant.map ndtDisjuncts = goal.ant.map (fun D => [D]) := by
    rw [hsequ]; simp only [dtSeqToNDT, List.map_map]
    congr 1; funext D; exact ndtDisjuncts_toNDT D
  rw [hhyps_eq] at hval
  have hconv : ∀ (prev : List (BDKSeq (DTForm n))) (xs : List (LDTHypStep n)),
      ldtHypStepsValid (goal.ant.map (fun D => [D])) prev xs = true →
      ldtStepsValid (b0.steps.map LDTStep.sequent ++ prev.map (seqMapDedup goal.ant []))
        (xs.map toLDT) = true := by
    have hget : ∀ (prev : List (BDKSeq (DTForm n))) (i : Nat) (S₁ : BDKSeq (DTForm n)),
        prev[i]? = some S₁ →
        GetElem?.getElem? (b0.steps.map LDTStep.sequent ++ prev.map (seqMapDedup goal.ant [])) (i + off) =
          some (seqMapDedup goal.ant [] S₁) := by
      intro prev i S₁ h
      rw [List.getElem?_append_right (by simp only [List.length_map, off]; omega)]
      have hidx : i + off - (b0.steps.map LDTStep.sequent).length = i := by
        simp only [List.length_map, off]; omega
      rw [hidx, List.getElem?_map, h]; rfl
    intro prev xs; induction xs generalizing prev with
    | nil => intro _; rfl
    | cons st rest ih =>
        intro hxs; simp only [ldtHypStepsValid, Bool.and_eq_true] at hxs
        simp only [List.map_cons, ldtStepsValid, htoLDT_seq, Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · cases st with
          | hyp H S =>
              simp only [LDTHypStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
                listSubBool_eq_true_iff] at hxs
              obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hxs.1.1
              have hgetD : GetElem?.getElem? (b0.steps.map LDTStep.sequent ++
                  prev.map (seqMapDedup goal.ant [])) (idIdx D) = some ⟨[D], [D]⟩ := by
                have hm := hidMap D hD; dsimp only [LDTBuf.seqAt] at hm
                have hlt : idIdx D < (b0.steps.map LDTStep.sequent).length := by
                  cases h_eq : GetElem?.getElem? (b0.steps.map LDTStep.sequent) (idIdx D) with
                  | none => rw [h_eq] at hm; cases hm
                  | some _ => exact List.getElem?_eq_some_iff.mp h_eq |>.1
                rw [List.getElem?_append_left hlt]; exact hm
              simp only [toLDT, LDTStep.isValid, hgetD, Bool.and_eq_true, listSubBool_eq_true_iff]
              exact ⟨fun X hX => by
                  obtain rfl := List.mem_singleton.mp hX
                  simp only [seqMapDedup, List.mem_dedup, List.mem_append]; exact Or.inl hD,
                fun Y hY => by
                  obtain rfl := List.mem_singleton.mp hY
                  simp only [seqMapDedup, List.mem_dedup, List.mem_append]
                  exact Or.inr (hxs.1.2 Y List.mem_cons_self)⟩
          | axId p S =>
              simp only [LDTHypStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hxs
              simp only [toLDT, LDTStep.isValid, seqMapDedup, Bool.and_eq_true, decide_eq_true_eq,
                List.mem_dedup, List.mem_append]
              exact ⟨Or.inr hxs.1.1, Or.inr hxs.1.2⟩
          | axEM p S =>
              simp only [LDTHypStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hxs
              simp only [toLDT, LDTStep.isValid, seqMapDedup, Bool.and_eq_true, decide_eq_true_eq,
                List.mem_dedup, List.mem_append]
              exact ⟨Or.inr hxs.1.1, Or.inr hxs.1.2⟩
          | axContra p S =>
              simp only [LDTHypStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hxs
              simp only [toLDT, LDTStep.isValid, seqMapDedup, Bool.and_eq_true, decide_eq_true_eq,
                List.mem_dedup, List.mem_append]
              exact ⟨Or.inr hxs.1.1, Or.inr hxs.1.2⟩
          | axFalse S =>
              simp only [LDTHypStep.isValid, decide_eq_true_eq] at hxs
              simp only [toLDT, LDTStep.isValid, seqMapDedup, decide_eq_true_eq,
                List.mem_dedup, List.mem_append]
              exact Or.inr hxs.1
          | axTrue S =>
              simp only [LDTHypStep.isValid, decide_eq_true_eq] at hxs
              simp only [toLDT, LDTStep.isValid, seqMapDedup, decide_eq_true_eq,
                List.mem_dedup, List.mem_append]
              exact Or.inr hxs.1
          | struct i S =>
              dsimp only [LDTHypStep.isValid] at hxs
              cases h1 : prev[i]? with | none => rw [h1] at hxs; cases hxs.1 | some S₁ =>
              rw [h1] at hxs; simp only [Bool.and_eq_true, listSubBool_eq_true_iff] at hxs
              simp only [toLDT, LDTStep.isValid, hget prev i S₁ h1, Bool.and_eq_true,
                listSubBool_eq_true_iff]
              exact ⟨seqMapDedup_sub goal.ant [] S₁ S hxs.1.1,
                seqMapDedup_sub_suc goal.ant [] S₁ S hxs.1.2⟩
          | cut i₁ i₂ A S =>
              dsimp only [LDTHypStep.isValid] at hxs
              cases h1 : prev[i₁]? with | none => rw [h1] at hxs; cases hxs.1 | some S₁ =>
              cases h2 : prev[i₂]? with | none => rw [h1, h2] at hxs; cases hxs.1 | some S₂ =>
              rw [h1, h2] at hxs; simp only [Bool.and_eq_true, listSubBool_eq_true_iff] at hxs
              simp only [toLDT, LDTStep.isValid, hget prev i₁ S₁ h1, hget prev i₂ S₂ h2,
                Bool.and_eq_true, listSubBool_eq_true_iff]
              exact ⟨⟨⟨seqMapDedup_sub goal.ant [] S₁ S hxs.1.1.1.1,
                seqMapDedup_sub_cons_suc goal.ant [] A S₁ S hxs.1.1.1.2⟩,
                seqMapDedup_sub_cons_ant goal.ant [] A S₂ S hxs.1.1.2⟩,
                seqMapDedup_sub_suc goal.ant [] S₂ S hxs.1.2⟩
          | decL i₁ i₂ A B p S =>
              dsimp only [LDTHypStep.isValid] at hxs
              cases h1 : prev[i₁]? with | none => rw [h1] at hxs; cases hxs.1 | some S₁ =>
              cases h2 : prev[i₂]? with | none => rw [h1, h2] at hxs; cases hxs.1 | some S₂ =>
              rw [h1, h2] at hxs
              simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hxs
              simp only [toLDT, LDTStep.isValid, hget prev i₁ S₁ h1, hget prev i₂ S₂ h2,
                Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff]
              refine ⟨⟨⟨⟨?_, seqMapDedup_sub_cons_ant goal.ant [] A S₁ S hxs.1.1.1.1.2⟩,
                seqMapDedup_sub_cons_suc goal.ant [] (.atom p) S₁ S hxs.1.1.1.2⟩, ?_⟩,
                seqMapDedup_sub_suc goal.ant [] S₂ S hxs.1.2⟩
              · simp only [seqMapDedup, List.mem_dedup, List.mem_append]; exact Or.inr hxs.1.1.1.1.1
              · intro X hX; simp only [seqMapDedup, List.mem_dedup, List.mem_append] at hX
                rcases hX with ha | h1'
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_dedup.mpr (List.mem_append_left _ ha)))
                · rcases List.mem_cons.mp (hxs.1.1.2 X h1') with rfl | h2'
                  · exact List.mem_cons_self
                  · rcases List.mem_cons.mp h2' with rfl | h3'
                    · exact List.mem_cons_of_mem _ List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_dedup.mpr (List.mem_append_right _ h3')))
          | decR i₁ i₂ A B p S =>
              dsimp only [LDTHypStep.isValid] at hxs
              cases h1 : prev[i₁]? with | none => rw [h1] at hxs; cases hxs.1 | some S₁ =>
              cases h2 : prev[i₂]? with | none => rw [h1, h2] at hxs; cases hxs.1 | some S₂ =>
              rw [h1, h2] at hxs
              simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hxs
              simp only [toLDT, LDTStep.isValid, hget prev i₁ S₁ h1, hget prev i₂ S₂ h2,
                Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff]
              refine ⟨⟨⟨⟨?_, seqMapDedup_sub goal.ant [] S₁ S hxs.1.1.1.1.2⟩, ?_⟩,
                seqMapDedup_sub_cons_ant goal.ant [] (.atom p) S₂ S hxs.1.1.2⟩,
                seqMapDedup_sub_cons_suc goal.ant [] B S₂ S hxs.1.2⟩
              · simp only [seqMapDedup, List.mem_dedup, List.mem_append]; exact Or.inr hxs.1.1.1.1.1
              · intro Y hY; simp only [seqMapDedup, List.mem_dedup, List.mem_append] at hY
                rcases hY with hs' | h1'
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_dedup.mpr (List.mem_append_left _ hs')))
                · rcases List.mem_cons.mp (hxs.1.1.1.2 Y h1') with rfl | h2'
                  · exact List.mem_cons_self
                  · rcases List.mem_cons.mp h2' with rfl | h3'
                    · exact List.mem_cons_of_mem _ List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_dedup.mpr (List.mem_append_right _ h3')))
        · have := ih (prev ++ [st.sequent]) hxs.2
          simpa only [List.map_append, List.map_singleton, List.append_assoc] using this
  let body := ss.map toLDT
  let allSteps := b0.steps ++ body ++ [.struct (off + body.length - 1) goal]
  have hne_body : body ≠ [] := by simp [body, hne]
  have hval_all : ldtStepsValid [] allSteps = true := by
    rw [ldtStepsValid_append, List.nil_append, Bool.and_eq_true,
      ldtStepsValid_append, List.nil_append, Bool.and_eq_true]
    refine ⟨⟨b0.valid, by simpa using hconv [] ss hval⟩, ?_⟩
    simp only [ldtStepsValid, Bool.and_true, LDTStep.isValid]
    have hpos_b := List.length_pos_of_ne_nil hne_body
    have hget_last : GetElem?.getElem? ((b0.steps ++ body).map LDTStep.sequent) (off + body.length - 1) =
        some (seqMapDedup goal.ant [] ⟨[], (u.sequent.suc.flatMap ndtDisjuncts).dedup⟩) := by
      rw [List.map_append, List.getElem?_append_right (by simp only [List.length_map, off]; omega)]
      simp only [List.length_map]
      have hidx : off + body.length - 1 - b0.steps.length = body.length - 1 := by
        dsimp only [off]; omega
      rw [hidx, List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some,
        ← List.getLast_eq_getElem hne_body]
      simp only [body, List.getLast_map, htoLDT_seq, hlast]
    rw [hget_last, Bool.and_eq_true, listSubBool_eq_true_iff, listSubBool_eq_true_iff]
    refine ⟨fun X hX => by
        simp only [seqMapDedup, List.append_nil, List.mem_dedup] at hX; exact hX,
      fun Y hY => by
        simp only [seqMapDedup, List.nil_append, List.mem_dedup, List.mem_flatMap, hsequ,
          dtSeqToNDT] at hY
        obtain ⟨A, hA, hYA⟩ := hY
        obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hA
        rw [ndtDisjuncts_toNDT] at hYA
        obtain rfl := List.mem_singleton.mp hYA; exact hD⟩
  refine ⟨{ steps := allSteps, valid := hval_all, nonempty := by simp [allSteps],
            last_eq := by simp [allSteps, LDTStep.sequent] }, ?_⟩
  -- Size bound: each step of body has deduplicated ant/suc inside goal.ant ++ treeLNDTUniverse u
  have hgoal_le_u : goal.size DTForm.size ≤ u.size := by
    have := u.sequent_size_le; rw [hsequ, dtSeqToNDT_size] at this; exact this
  have hUsum := treeLNDTUniverse_sum_le u
  have hbody_step : ∀ st ∈ body,
      st.sequent.size DTForm.size ≤ 16 * u.size ^ 2 + goal.size DTForm.size + 1 := by
    intro st hst; obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hst
    rw [htoLDT_seq]
    obtain ⟨_, _, haU, hsU⟩ := hinU s0 hs0
    have ha_le : (((goal.ant ++ s0.sequent.ant).dedup).map DTForm.size).sum ≤
        ((goal.ant ++ treeLNDTUniverse u).map DTForm.size).sum :=
      sum_map_le_of_nodup_sub DTForm.size _ _ (List.nodup_dedup _) (fun X hX => by
        simp only [List.mem_dedup, List.mem_append] at hX ⊢
        exact hX.imp id (haU X))
    have hs_le : ((s0.sequent.suc.dedup).map DTForm.size).sum ≤
        ((treeLNDTUniverse u).map DTForm.size).sum :=
      sum_map_le_of_nodup_sub DTForm.size _ _ (List.nodup_dedup _) (fun Y hY =>
        hsU Y (List.mem_dedup.mp hY))
    simp only [seqMapDedup, BDKSeq.size, List.nil_append, List.map_append, List.sum_append] at ha_le ⊢
    simp only [BDKSeq.size] at hgoal_le_u ⊢
    omega
  have hbody_sum : (body.map (fun s => s.sequent.size DTForm.size)).sum ≤
      body.length * (16 * u.size ^ 2 + goal.size DTForm.size + 1) := by
    have haux : ∀ (xs : List (LDTStep n)) (B : Nat),
        (∀ x ∈ xs, x.sequent.size DTForm.size ≤ B) →
        (xs.map (fun x => x.sequent.size DTForm.size)).sum ≤ xs.length * B := by
      intro xs B; induction xs with
      | nil => intro _; simp
      | cons x rest ih =>
          intro h; have h1 := h x List.mem_cons_self
          have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have : (rest.length + 1) * B = rest.length * B + B := by ring
          omega
    exact haux body _ hbody_step
  set M := 2000 * (t.size + 1) ^ 6 + 2
  have hu_le : u.size ≤ M := by omega
  have hu_pos := u.size_pos
  have hb0_le : b0.size ≤ 15 * M * (M + 3) := by
    simp only [LDTBuf.size, List.map_nil, List.sum_nil, Nat.zero_add] at hb0sz ⊢
    have hant_le : (goal.ant.map DTForm.size).sum ≤ M := by
      simp only [BDKSeq.size] at hgoal_le_u; omega
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 15 hant_le)
      (show (goal.ant.map DTForm.size).sum + 3 ≤ M + 3 by omega)
    omega
  have hbody_le : (body.map (fun s => s.sequent.size DTForm.size)).sum ≤ 600 * M ^ 4 := by
    have h1 : body.length ≤ 30 * M ^ 2 := by
      have : u.size ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hu_le 2
      simp only [body, List.length_map]; omega
    have h2 : 16 * u.size ^ 2 + goal.size DTForm.size + 1 ≤ 20 * M ^ 2 := by
      have : u.size ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hu_le 2
      have : M ≤ M ^ 2 := pow_le_pow_one_right (by omega) (by decide)
      omega
    have := Nat.mul_le_mul h1 h2
    have : (30 * M ^ 2) * (20 * M ^ 2) = 600 * M ^ 4 := by ring
    omega
  have hb0_4 : 15 * M * (M + 3) ≤ 60 * M ^ 4 := by
    have : M + 3 ≤ 4 * M := by omega
    have : 15 * M * (M + 3) ≤ 60 * M ^ 2 := by
      have := Nat.mul_le_mul_left (15 * M) this
      have : 15 * M * (4 * M) = 60 * M ^ 2 := by ring
      omega
    have : M ^ 2 ≤ M ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have hgoal_4 : goal.size DTForm.size ≤ M ^ 4 :=
    Nat.le_trans (by omega : goal.size DTForm.size ≤ M) (pow_le_pow_one_right (by omega) (by decide))
  simp only [LDTProof.size, allSteps, List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton, LDTStep.sequent]
  change b0.size + (body.map (fun s => s.sequent.size DTForm.size)).sum +
    goal.size DTForm.size ≤ 2000 * M ^ 4
  omega

/-! ### CNF Proof-System Packaging for `LNDT` and `Tree-LNDT` -/

/-- Encode a CNF formula as the `NDTForm` refutation sequent `dtSeqToNDT (cnfDTSeq cnf)`. -/
def cnfNDTSeq {n : Nat} (cnf : CNF n) : BDKSeq (NDTForm n) :=
  dtSeqToNDT (cnfDTSeq cnf)

/-- Validity of `cnfNDTSeq cnf` implies `cnf` is unsatisfiable. -/
theorem unsat_of_cnfNDTSeq_valid {n : Nat} {cnf : CNF n}
    (hv : (cnfNDTSeq cnf).Valid NDTForm.eval) : cnf.Unsatisfiable := by
  apply unsat_of_cnfDTSeq_valid
  intro ρ
  have h := hv ρ
  simp only [BDKSeq.eval, cnfNDTSeq, dtSeqToNDT, cnfDTSeq, List.map_nil, List.any_nil,
    Bool.or_false, List.any_eq_true, Bool.not_eq_true'] at h ⊢
  obtain ⟨A, hA, hAf⟩ := h
  obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hA
  rw [DTForm.eval_toNDT] at hAf
  exact ⟨D, hD, hAf⟩

/-- Valid tree-like `Tree-LNDT` proof bundled with its proof tree, validity witness, and
endsequent equality. -/
structure ValidTreeLNDT {n : Nat} (goal : BDKSeq (NDTForm n)) where
  -- Underlying `Tree-LNDT` proof tree.
  tree : TreeLNDT n
  -- Validity witness.
  valid : tree.isValid = true
  -- Proved endsequent.
  sequent_eq : tree.sequent = goal

/-- DAG-like `LNDT` packaged as a sound `CNFProofSystem`. -/
def lndtCNFSystem : CNFProofSystem where
  Proof := fun cnf => LNDTProof (cnfNDTSeq cnf)
  size := fun π => π.size
  sound := fun π => unsat_of_cnfNDTSeq_valid (lndt_sound π)

/-- Tree-like `Tree-LNDT` packaged as a sound `CNFProofSystem`. -/
def treeLNDTCNFSystem : CNFProofSystem where
  Proof := fun cnf => ValidTreeLNDT (cnfNDTSeq cnf)
  size := fun π => π.tree.size
  sound := fun π => unsat_of_cnfNDTSeq_valid
    (by rw [← π.sequent_eq]; exact π.tree.sound π.valid)

/-- **Theorem 4.7(a) (`CNFProofSystem` form, Buss–Das–Knop 2020): `LDT ≤_p Tree-LNDT`.** -/
theorem treeLNDT_p_simulates_ldt : PSimulates treeLNDTCNFSystem ldtCNFSystem := by
  refine ⟨300, 5, fun {n cnf} π => ?_⟩
  obtain ⟨t, hvt, _, hseqt, hszt⟩ := dagLDT_to_treeLNDT π
  refine ⟨⟨t, hvt, hseqt⟩, ?_⟩
  dsimp only [treeLNDTCNFSystem, ldtCNFSystem]
  exact Nat.le_trans hszt (Nat.mul_le_mul_left 300
    (Nat.pow_le_pow_left (by omega : π.size + 2 ≤ π.size + cnfSize cnf + n + 2) 5))

/-- **Theorem 4.7(b) (`CNFProofSystem` form, Buss–Das–Knop 2020): `Tree-LNDT ≤_p LDT`.** -/
theorem ldt_p_simulates_treeLNDT : PSimulates ldtCNFSystem treeLNDTCNFSystem := by
  refine ⟨2000 * 2002 ^ 4, 24, fun {n cnf} π => ?_⟩
  obtain ⟨p, hszp⟩ := treeLNDT_to_dagLDT π.tree π.valid π.sequent_eq
  refine ⟨p, ?_⟩
  dsimp only [ldtCNFSystem, treeLNDTCNFSystem]
  set S := π.tree.size + cnfSize cnf + n + 2
  have hM : 2000 * (π.tree.size + 1) ^ 6 + 2 ≤ 2002 * S ^ 6 := by
    have h1 : (π.tree.size + 1) ^ 6 ≤ S ^ 6 := Nat.pow_le_pow_left (by omega) 6
    have h2 : 1 ≤ S ^ 6 := Nat.one_le_pow 6 S (by omega)
    omega
  calc p.size ≤ 2000 * (2000 * (π.tree.size + 1) ^ 6 + 2) ^ 4 := hszp
    _ ≤ 2000 * (2002 * S ^ 6) ^ 4 := Nat.mul_le_mul_left 2000 (Nat.pow_le_pow_left hM 4)
    _ = 2000 * 2002 ^ 4 * S ^ 24 := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]

end PNP.BDK20NondetDecisionTreeSimTheorem



