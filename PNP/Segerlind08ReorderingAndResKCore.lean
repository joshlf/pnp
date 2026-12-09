/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OBDDFeasibleInterpolation
import PNP.KrajicekRLogAndWPHPCore
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand

/-!
# Segerlind (2008) Substitution, Pairwise-Independent Reordering, & Weak-PHP `Res(log n)` Core

Formalizes the core proof-theoretic and combinatorial machinery of Nathan Segerlind,
*On the Relative Efficiency of Resolution-Like Proofs and Ordered Binary Decision Diagram Proofs*
(CCC 2008 / ECCC TR07-126):

1. **Section 1 — No-Compound-Negation `Res(k)`, Bounded Negative Width, & Lemma 8 (Appendix A):**
   - Defines `termIsPos`, `noCompoundNegDNF`, `negVarsOfDNF`, `negWidthDNF`, and proof-level
     predicates `NoCompoundNeg` and `NegWidthLe` on `PNP.ResKCoreAndHierarchy.ResKProof`.
   - Defines positive `k₁`-DNF substitutions `PosDNFSubst`, the expanded DNF family `substDNFSet`
     (`Σ_D`), proves Segerlind Corollary 6, **Segerlind Lemma 8** (`segerlind_lemma8_subst_resK`),
     the disjunctive blow-up `orifyCNF` (`F^m`), and **Corollary 9** for both `Res(k)` and `DAGRes`.
2. **Section 2 — Pairwise-Independent `ZMod p` Permutations, `permBlowupCNF`, & Reordering Lemma 14:**
   - Constructs the explicit prime modulus `segerlindPrime` via `Nat.exists_prime_lt_and_le_two_mul`,
     the affine permutation family `x ↦ (a + 1) * x + b (mod p)` over `ZMod p`, and the
     selector-guarded permuted blow-up CNF `permBlowupCNF F m` (`perm(F^m)`).
   - Proves variable/clause/size bounds (**Lemma 11**), refutation lifting (**Lemma 12**) for both
     `DAGResProof` and `ResKProof k`, and **Reordering Lemma 14** via the exact integer
     second-moment identity `p * m * q * (p - m) * (p - q)` over `ZMod p`, yielding exact
     size-preserving `OBDDProjProof` pullbacks to any target variable ordering `π_target`.
-/

namespace PNP.Segerlind08ReorderingAndResKCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize cnfSize_le)
open PNP.BussPudlakLiarGame (ceilLog2 le_two_pow_ceilLog2 two_pow_ceilLog2_le ceilLog2_mono
  ceilLog2_two_pow)
open PNP.OBDDProofSystemCore
open PNP.OBDDFeasibleInterpolation
open PNP.ResKCoreAndHierarchy
open PNP.WeakPigeonholeComposition

/-! ## Section 1: No-Compound-Negation `Res(k)`, `PosDNFSubst`, & Segerlind Lemma 8 -/

/-- Check whether every literal in a conjunctive term `t` is positive (`l.sign = true`). -/
def termIsPos {n : Nat} (t : ResKTerm n) : Bool :=
  t.all (fun l => l.sign)

/-- Check that a DNF line `F` has no negative literals inside compound terms (`|t| ≥ 2`). -/
def noCompoundNegDNF {n : Nat} (F : ResKDNF n) : Bool :=
  F.all (fun t => termIsPos t || decide (t.length ≤ 1))

/-- Deduplicated list of variables appearing as singleton negated terms `[⟨v, false⟩]` in `F`. -/
def negVarsOfDNF {n : Nat} (F : ResKDNF n) : List (Fin n) :=
  (F.filterMap fun t =>
    match t with
    | [⟨v, false⟩] => some v
    | _ => none).dedup

/-- Negative width of a DNF line `F`: number of distinct negated variables in singleton terms. -/
def negWidthDNF {n : Nat} (F : ResKDNF n) : Nat :=
  (negVarsOfDNF F).length

/-- Negative width of a CNF clause `c`: number of distinct negatively occurring variables. -/
def clauseNegWidth {n : Nat} (c : Clause n) : Nat :=
  negWidthDNF (clauseToDNF c)

/-- A `Res(k)` refutation `π` is in no-compound-negation form if every derived line satisfies
`noCompoundNegDNF`. -/
def NoCompoundNeg {k n : Nat} {cnf : CNF n} (π : ResKProof k cnf) : Prop :=
  ∀ s ∈ π.steps, noCompoundNegDNF s.dnf = true

/-- A `Res(k)` refutation `π` has negative width at most `w` if every line has `negWidthDNF ≤ w`. -/
def NegWidthLe {k n : Nat} {cnf : CNF n} (w : Nat) (π : ResKProof k cnf) : Prop :=
  ∀ s ∈ π.steps, negWidthDNF s.dnf ≤ w

/-- A `DAGResProof` has negative width at most `w` if every step clause has `clauseNegWidth ≤ w`. -/
def DAGNegWidthLe {n : Nat} {cnf : CNF n} (w : Nat) (δ : DAGResProof cnf) : Prop :=
  ∀ s ∈ δ.steps, clauseNegWidth s.clause ≤ w

/-- Characterization of `termIsPos t = true`. -/
theorem termIsPos_iff {n : Nat} {t : ResKTerm n} :
    termIsPos t = true ↔ ∀ l ∈ t, l.sign = true :=
  List.all_eq_true

/-- Characterization of `noCompoundNegDNF F = true`. -/
theorem noCompoundNegDNF_iff {n : Nat} {F : ResKDNF n} :
    noCompoundNegDNF F = true ↔ ∀ t ∈ F, termIsPos t = true ∨ ∃ v : Fin n, t = [⟨v, false⟩] := by
  dsimp only [noCompoundNegDNF]
  rw [List.all_eq_true]
  constructor
  · intro h t ht
    rcases (Bool.or_eq_true _ _).mp (h t ht) with hp | hlen
    · exact Or.inl hp
    · have hle : t.length ≤ 1 := of_decide_eq_true hlen
      cases t with
      | nil => exact Or.inl rfl
      | cons l ls =>
          cases ls with
          | nil =>
              rcases l with ⟨v, (_ | _)⟩
              · exact Or.inr ⟨v, rfl⟩
              · exact Or.inl rfl
          | cons _ _ => simp at hle
  · intro h t ht
    rcases h t ht with hp | ⟨v, rfl⟩
    · simp [hp]
    · simp

/-- `negVarsOfDNF F` is duplicate-free. -/
theorem negVarsOfDNF_nodup {n : Nat} (F : ResKDNF n) : (negVarsOfDNF F).Nodup :=
  List.nodup_dedup _

/-- Membership characterization for `negVarsOfDNF F`. -/
theorem mem_negVarsOfDNF_iff {n : Nat} {F : ResKDNF n} {v : Fin n} :
    v ∈ negVarsOfDNF F ↔ [⟨v, false⟩] ∈ F := by
  dsimp only [negVarsOfDNF]
  rw [List.mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, hmatch⟩
    cases t with
    | nil => cases hmatch
    | cons l ls =>
        cases ls with
        | nil =>
            rcases l with ⟨w, (_ | _)⟩
            · simp only [Option.some.injEq] at hmatch
              subst hmatch; exact ht
            · cases hmatch
        | cons _ _ => simp at hmatch
  · intro hmem
    exact ⟨[⟨v, false⟩], hmem, rfl⟩

/-- Every `1`-DNF (and in particular every `clauseToDNF c`) satisfies `noCompoundNegDNF`. -/
theorem noCompoundNegDNF_of_isKDNF_one {n : Nat} {F : ResKDNF n} (h : isKDNF 1 F = true) :
    noCompoundNegDNF F = true := by
  dsimp only [noCompoundNegDNF]
  rw [List.all_eq_true]
  intro t ht
  have hle := isKDNF_eq_true_iff.mp h t ht
  simp [hle]

/-- `noCompoundNegDNF` is closed under list append. -/
theorem noCompoundNegDNF_append {n : Nat} {F G : ResKDNF n}
    (hF : noCompoundNegDNF F = true) (hG : noCompoundNegDNF G = true) :
    noCompoundNegDNF (F ++ G) = true := by
  rw [noCompoundNegDNF_iff] at hF hG ⊢
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hF t h
  · exact hG t h

/-- Appending a purely positive DNF on the left preserves `negVarsOfDNF`. -/
theorem negVarsOfDNF_append_pos_left {n : Nat} {P F : ResKDNF n}
    (hP : ∀ t ∈ P, termIsPos t = true) :
    negVarsOfDNF (P ++ F) = negVarsOfDNF F := by
  dsimp only [negVarsOfDNF]
  have hnil : P.filterMap (fun t => match t with | [⟨v, false⟩] => some v | _ => none) = [] := by
    induction P with
    | nil => rfl
    | cons t ts ih =>
        have ht := hP t List.mem_cons_self
        have hts := ih (fun s hs => hP s (List.mem_cons_of_mem t hs))
        cases t with
        | nil => simpa [List.filterMap_cons] using hts
        | cons l ls =>
            cases ls with
            | nil =>
                rcases l with ⟨v, (_ | _)⟩
                · simp [termIsPos] at ht
                · simpa [List.filterMap_cons] using hts
            | cons _ _ => simpa [List.filterMap_cons] using hts
  rw [List.filterMap_append, hnil, List.nil_append]

/-- Prepending a purely positive DNF preserves `negWidthDNF`. -/
theorem negWidthDNF_append_pos_left {n : Nat} {P F : ResKDNF n}
    (hP : ∀ t ∈ P, termIsPos t = true) :
    negWidthDNF (P ++ F) = negWidthDNF F := by
  dsimp only [negWidthDNF]
  rw [negVarsOfDNF_append_pos_left hP]

/-- Positive `k₁`-DNF substitution assigning each variable `v : Fin n` a nonempty positive
`k₁`-DNF `dnf v : ResKDNF N` of at most `m` terms (`1 ≤ m`). -/
structure PosDNFSubst (n N k₁ m : Nat) where
  -- Positive `k₁`-DNF substituted for variable `v`.
  dnf : Fin n → ResKDNF N
  -- Term-count bound is positive (`1 ≤ m`).
  m_pos : 1 ≤ m
  -- Every substituted DNF is nonempty.
  nonempty : ∀ v : Fin n, dnf v ≠ []
  -- Every substituted DNF has at most `m` terms.
  len_le : ∀ v : Fin n, (dnf v).length ≤ m
  -- Every term in every substituted DNF is purely positive.
  pos : ∀ v : Fin n, ∀ T ∈ dnf v, termIsPos T = true
  -- Every term in every substituted DNF has length at most `k₁`.
  width_le : ∀ v : Fin n, ∀ T ∈ dnf v, T.length ≤ k₁

/-- Distributive expansion of a positive term `t` under a `PosDNFSubst D`. -/
def substPosTerm {n N k₁ m : Nat} (D : PosDNFSubst n N k₁ m) : ResKTerm n → ResKDNF N
  | [] => [[]]
  | l :: ls => (D.dnf l.var).flatMap fun T => (substPosTerm D ls).map fun U => T ++ U

/-- Length of `substPosTerm D t` is at most `m ^ t.length`. -/
theorem substPosTerm_length_le {n N k₁ m : Nat} (D : PosDNFSubst n N k₁ m) :
    ∀ t : ResKTerm n, (substPosTerm D t).length ≤ m ^ t.length
  | [] => by simp [substPosTerm]
  | l :: ls => by
      dsimp only [substPosTerm]
      have hfl : ∀ (xs : List (ResKTerm N)) (B : Nat),
          (∀ T ∈ xs, ((substPosTerm D ls).map (fun U => T ++ U)).length ≤ B) →
          (xs.flatMap fun T => (substPosTerm D ls).map fun U => T ++ U).length ≤ xs.length * B := by
        intro xs B hB
        induction xs with
        | nil => simp
        | cons x xs ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_cons,
              Nat.add_mul, Nat.one_mul]
            have h1 := hB x List.mem_cons_self
            have h2 := ih (fun y hy => hB y (List.mem_cons_of_mem x hy))
            omega
      have h1 := hfl (D.dnf l.var) (m ^ ls.length) (fun _ _ => by
        rw [List.length_map]; exact substPosTerm_length_le D ls)
      have h2 := Nat.mul_le_mul_right (m ^ ls.length) (D.len_le l.var)
      rw [List.length_cons, Nat.pow_succ']
      exact Nat.le_trans h1 h2

/-- Every term in `substPosTerm D t` is purely positive and has length at most `t.length * k₁`. -/
theorem substPosTerm_spec {n N k₁ m : Nat} (D : PosDNFSubst n N k₁ m) :
    ∀ (t : ResKTerm n), ∀ u ∈ substPosTerm D t, termIsPos u = true ∧ u.length ≤ t.length * k₁
  | [], u, hu => by
      obtain rfl := List.mem_singleton.mp hu
      exact ⟨rfl, Nat.zero_le _⟩
  | l :: ls, u, hu => by
      obtain ⟨T, hT, hm⟩ := List.mem_flatMap.mp hu
      obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hm
      obtain ⟨hUpos, hUlen⟩ := substPosTerm_spec D ls U hU
      have hTpos := D.pos l.var T hT
      have hTlen := D.width_le l.var T hT
      refine ⟨?_, ?_⟩
      · rw [termIsPos_iff] at hTpos hUpos ⊢
        intro lt hlt
        rcases List.mem_append.mp hlt with h | h
        · exact hTpos lt h
        · exact hUpos lt h
      · rw [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega

/-- Every literal `l ∈ t` contributes a constituent term `T ∈ D.dnf l.var` whose literals all
belong to `u ∈ substPosTerm D t`. -/
theorem mem_substPosTerm_witness {n N k₁ m : Nat} (D : PosDNFSubst n N k₁ m) :
    ∀ (t : ResKTerm n) (u : ResKTerm N), u ∈ substPosTerm D t →
      ∀ l ∈ t, ∃ T ∈ D.dnf l.var, ∀ lt ∈ T, lt ∈ u
  | [], _, _, _, hl => by cases hl
  | l₀ :: ls, u, hu, l, hl => by
      obtain ⟨T, hT, hm⟩ := List.mem_flatMap.mp hu
      obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hm
      rcases List.mem_cons.mp hl with rfl | hls
      · exact ⟨T, hT, fun lt hlt => List.mem_append_left U hlt⟩
      · obtain ⟨T', hT', hsub⟩ := mem_substPosTerm_witness D ls U hU l hls
        exact ⟨T', hT', fun lt hlt => List.mem_append_right T (hsub lt hlt)⟩

/-- Subterm monotonicity of `substPosTerm`: if `s ⊆ t` then every `u ∈ substPosTerm D t` is
subsumed by some `v ∈ substPosTerm D s`. -/
theorem substPosTerm_sub_of_sub {n N k₁ m : Nat} (D : PosDNFSubst n N k₁ m)
    (t : ResKTerm n) (u : ResKTerm N) (hu : u ∈ substPosTerm D t) :
    ∀ (s : ResKTerm n), (∀ l ∈ s, l ∈ t) →
      ∃ v ∈ substPosTerm D s, ∀ lt ∈ v, lt ∈ u
  | [], _ => ⟨[], List.mem_cons_self, fun _ h => by cases h⟩
  | l :: ls, hsub => by
      obtain ⟨T, hT, hTu⟩ := mem_substPosTerm_witness D t u hu l (hsub l List.mem_cons_self)
      obtain ⟨v', hv', hv'u⟩ := substPosTerm_sub_of_sub D t u hu ls
        (fun l' hl' => hsub l' (List.mem_cons_of_mem l hl'))
      refine ⟨T ++ v', List.mem_flatMap.mpr ⟨T, hT, List.mem_map.mpr ⟨v', hv', rfl⟩⟩, ?_⟩
      intro lt hlt
      rcases List.mem_append.mp hlt with h | h
      · exact hTu lt h
      · exact hv'u lt h

/-- Union monotonicity of `substPosTerm` for `AND`-introduction: if `∀ l ∈ t, l ∈ t₁ ∨ l ∈ t₂`,
then any `u₁ ∈ substPosTerm D t₁` and `u₂ ∈ substPosTerm D t₂` yield `w ∈ substPosTerm D t`
with `∀ lt ∈ w, lt ∈ u₁ ∨ lt ∈ u₂`. -/
theorem substPosTerm_union_of_sub {n N k₁ m : Nat} (D : PosDNFSubst n N k₁ m)
    (t₁ t₂ : ResKTerm n) (u₁ u₂ : ResKTerm N)
    (hu₁ : u₁ ∈ substPosTerm D t₁) (hu₂ : u₂ ∈ substPosTerm D t₂) :
    ∀ (t : ResKTerm n), (∀ l ∈ t, l ∈ t₁ ∨ l ∈ t₂) →
      ∃ w ∈ substPosTerm D t, ∀ lt ∈ w, lt ∈ u₁ ∨ lt ∈ u₂
  | [], _ => ⟨[], List.mem_cons_self, fun _ h => by cases h⟩
  | l :: ls, hsub => by
      obtain ⟨T, hT, hTu⟩ : ∃ T ∈ D.dnf l.var, ∀ lt ∈ T, lt ∈ u₁ ∨ lt ∈ u₂ := by
        rcases hsub l List.mem_cons_self with h1 | h2
        · obtain ⟨T, hT, hTu⟩ := mem_substPosTerm_witness D t₁ u₁ hu₁ l h1
          exact ⟨T, hT, fun lt h => Or.inl (hTu lt h)⟩
        · obtain ⟨T, hT, hTu⟩ := mem_substPosTerm_witness D t₂ u₂ hu₂ l h2
          exact ⟨T, hT, fun lt h => Or.inr (hTu lt h)⟩
      obtain ⟨w', hw', hw'u⟩ := substPosTerm_union_of_sub D t₁ t₂ u₁ u₂ hu₁ hu₂ ls
        (fun l' hl' => hsub l' (List.mem_cons_of_mem l hl'))
      refine ⟨T ++ w', List.mem_flatMap.mpr ⟨T, hT, List.mem_map.mpr ⟨w', hw', rfl⟩⟩, ?_⟩
      intro lt hlt
      rcases List.mem_append.mp hlt with h | h
      · exact hTu lt h
      · exact hw'u lt h

/-- Positive-part substitution `G₀` of a DNF `F` under `D`. -/
def substPosDNF {n N k₁ m : Nat} (D : PosDNFSubst n N k₁ m) (F : ResKDNF n) : ResKDNF N :=
  (F.filter termIsPos).flatMap (substPosTerm D)

/-- Every term in `substPosDNF D F` is positive and has length `≤ k₀ * k₁` when `isKDNF k₀ F`. -/
theorem substPosDNF_spec {n N k₁ m k₀ : Nat} (D : PosDNFSubst n N k₁ m) {F : ResKDNF n}
    (hF : isKDNF k₀ F = true) :
    ∀ u ∈ substPosDNF D F, termIsPos u = true ∧ u.length ≤ k₀ * k₁ := by
  intro u hu
  obtain ⟨t, ht, hut⟩ := List.mem_flatMap.mp hu
  have htF : t ∈ F := (List.mem_filter.mp ht).1
  obtain ⟨hpos, hlen⟩ := substPosTerm_spec D t u hut
  exact ⟨hpos, Nat.le_trans hlen (Nat.mul_le_mul_right k₁ (isKDNF_eq_true_iff.mp hF t htF))⟩

/-- Length bound for `substPosDNF D F`: at most `F.length * m ^ k₀`. -/
theorem substPosDNF_length_le {n N k₁ m k₀ : Nat} (D : PosDNFSubst n N k₁ m) {F : ResKDNF n}
    (hF : isKDNF k₀ F = true) :
    (substPosDNF D F).length ≤ F.length * m ^ k₀ := by
  dsimp only [substPosDNF]
  have hfl : ∀ (xs : List (ResKTerm n)),
      (∀ t ∈ xs, t.length ≤ k₀) →
      (xs.flatMap (substPosTerm D)).length ≤ xs.length * m ^ k₀ := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons t ts ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
        have h1 : (substPosTerm D t).length ≤ m ^ k₀ :=
          Nat.le_trans (substPosTerm_length_le D t)
            (Nat.pow_le_pow_right D.m_pos (hxs t List.mem_cons_self))
        have h2 := ih (fun s hs => hxs s (List.mem_cons_of_mem t hs))
        omega
  have hfilt := hfl (F.filter termIsPos) (fun t ht =>
    isKDNF_eq_true_iff.mp hF t (List.mem_filter.mp ht).1)
  exact Nat.le_trans hfilt (Nat.mul_le_mul_right _ (List.length_filter_le termIsPos F))

/-- All choice tables assigning each variable `v ∈ vs` a term `T ∈ D.dnf v`. -/
def allChoices {n N k₁ m : Nat} (D : PosDNFSubst n N k₁ m) :
    List (Fin n) → List (List (Fin n × ResKTerm N))
  | [] => [[]]
  | v :: vs => (D.dnf v).flatMap fun T => (allChoices D vs).map fun ch => (v, T) :: ch

/-- Length of `allChoices D vs` is at most `m ^ vs.length`. -/
theorem allChoices_length_le {n N k₁ m : Nat} (D : PosDNFSubst n N k₁ m) :
    ∀ vs : List (Fin n), (allChoices D vs).length ≤ m ^ vs.length
  | [] => by simp [allChoices]
  | v :: vs => by
      dsimp only [allChoices]
      have hfl : ∀ (xs : List (ResKTerm N)) (B : Nat),
          (∀ T ∈ xs, ((allChoices D vs).map (fun ch => (v, T) :: ch)).length ≤ B) →
          (xs.flatMap fun T => (allChoices D vs).map fun ch => (v, T) :: ch).length ≤
            xs.length * B := by
        intro xs B hB
        induction xs with
        | nil => simp
        | cons x xs ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_cons,
              Nat.add_mul, Nat.one_mul]
            have h1 := hB x List.mem_cons_self
            have h2 := ih (fun y hy => hB y (List.mem_cons_of_mem x hy))
            omega
      have h1 := hfl (D.dnf v) (m ^ vs.length) (fun _ _ => by
        rw [List.length_map]; exact allChoices_length_le D vs)
      have h2 := Nat.mul_le_mul_right (m ^ vs.length) (D.len_le v)
      rw [List.length_cons, Nat.pow_succ']
      exact Nat.le_trans h1 h2

/-- Every choice table in `allChoices D vs` has keys `vs` and valid terms in `D.dnf`. -/
theorem mem_allChoices_spec {n N k₁ m : Nat} (D : PosDNFSubst n N k₁ m) :
    ∀ (vs : List (Fin n)) (ch : List (Fin n × ResKTerm N)), ch ∈ allChoices D vs →
      ch.map Prod.fst = vs ∧ ∀ p ∈ ch, p.2 ∈ D.dnf p.1
  | [], ch, hch => by
      obtain rfl := List.mem_singleton.mp hch
      exact ⟨rfl, fun _ h => by cases h⟩
  | v :: vs, ch, hch => by
      obtain ⟨T, hT, hm⟩ := List.mem_flatMap.mp hch
      obtain ⟨ch', hch', rfl⟩ := List.mem_map.mp hm
      obtain ⟨hkeys, hval⟩ := mem_allChoices_spec D vs ch' hch'
      refine ⟨by simp [hkeys], fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hT
      · exact hval p hp'

/-- Construct a choice table on `vs` from any function `f : Fin n → ResKTerm N`. -/
def mkChoice {n N : Nat} (f : Fin n → ResKTerm N) (vs : List (Fin n)) :
    List (Fin n × ResKTerm N) :=
  vs.map fun v => (v, f v)

/-- `mkChoice f vs` belongs to `allChoices D vs` whenever `∀ v ∈ vs, f v ∈ D.dnf v`. -/
theorem mkChoice_mem_allChoices {n N k₁ m : Nat} (D : PosDNFSubst n N k₁ m)
    (f : Fin n → ResKTerm N) :
    ∀ (vs : List (Fin n)), (∀ v ∈ vs, f v ∈ D.dnf v) → mkChoice f vs ∈ allChoices D vs
  | [], _ => List.mem_cons_self
  | v :: vs, hf => by
      dsimp only [mkChoice, List.map_cons, allChoices]
      exact List.mem_flatMap.mpr ⟨f v, hf v List.mem_cons_self,
        List.mem_map.mpr ⟨mkChoice f vs,
          mkChoice_mem_allChoices D f vs (fun w hw => hf w (List.mem_cons_of_mem v hw)), rfl⟩⟩

/-- Helper: extract the boolean predicate fact from `List.find? p xs = some a`. -/
private theorem find?_some_true {α : Type} {p : α → Bool} {xs : List α} {a : α}
    (h : xs.find? p = some a) : p a = true :=
  List.find?_some h

/-- Lookup function extracted from a choice table `ch`, defaulting to the head of `D.dnf v`. -/
def choiceFn {n N k₁ m : Nat} (D : PosDNFSubst n N k₁ m) (ch : List (Fin n × ResKTerm N))
    (v : Fin n) : ResKTerm N :=
  match ch.find? (fun p => decide (p.1 = v)) with
  | some p => p.2
  | none => (D.dnf v).head (D.nonempty v)

/-- `choiceFn D ch v` always belongs to `D.dnf v` when `ch ∈ allChoices D vs`. -/
theorem choiceFn_mem {n N k₁ m : Nat} (D : PosDNFSubst n N k₁ m) {vs : List (Fin n)}
    {ch : List (Fin n × ResKTerm N)} (hch : ch ∈ allChoices D vs) (v : Fin n) :
    choiceFn D ch v ∈ D.dnf v := by
  dsimp only [choiceFn]
  cases hf : ch.find? (fun p => decide (p.1 = v)) with
  | none => exact List.head_mem (D.nonempty v)
  | some p =>
      have hmem := List.mem_of_find?_eq_some hf
      have hps := List.find?_some hf
      have heq : p.1 = v := of_decide_eq_true hps
      have hval := (mem_allChoices_spec D vs ch hch).2 p hmem
      rwa [heq] at hval

/-- When `vs` is duplicate-free and `(v, T) ∈ ch ∈ allChoices D vs`, `choiceFn D ch v = T`. -/
theorem choiceFn_eq_of_mem {n N k₁ m : Nat} (D : PosDNFSubst n N k₁ m) {vs : List (Fin n)}
    (hnd : vs.Nodup) {ch : List (Fin n × ResKTerm N)} (hch : ch ∈ allChoices D vs)
    {v : Fin n} {T : ResKTerm N} (hp : (v, T) ∈ ch) :
    choiceFn D ch v = T := by
  dsimp only [choiceFn]
  have hkeys : ch.map Prod.fst = vs := (mem_allChoices_spec D vs ch hch).1
  cases hf : ch.find? (fun p => decide (p.1 = v)) with
  | none =>
      exfalso
      exact (List.find?_eq_none.mp hf) (v, T) hp (decide_eq_true rfl)
  | some p =>
      have hp_mem := List.mem_of_find?_eq_some hf
      have hps := List.find?_some hf
      have hp1 : p.1 = v := of_decide_eq_true hps
      have huniq : ∀ (xs : List (Fin n × ResKTerm N)), (xs.map Prod.fst).Nodup →
          ∀ a b : Fin n × ResKTerm N, a ∈ xs → b ∈ xs → a.1 = b.1 → a = b := by
        intro xs hxs
        induction xs with
        | nil => intro _ _ ha; cases ha
        | cons x xs ih =>
            rw [List.map_cons, List.nodup_cons] at hxs
            intro a b ha hb heq
            rcases List.mem_cons.mp ha with rfl | ha' <;>
              rcases List.mem_cons.mp hb with rfl | hb'
            · rfl
            · exfalso; exact hxs.1 (heq ▸ List.mem_map_of_mem hb')
            · exfalso; exact hxs.1 (heq.symm ▸ List.mem_map_of_mem ha')
            · exact ih hxs.2 a b ha' hb' heq
      have heq_pair := huniq ch (hkeys ▸ hnd) p (v, T) hp_mem hp hp1
      exact congrArg Prod.snd heq_pair

/-- Negated-literal expansion of a choice table `ch`. -/
def choiceNegDNF {n N : Nat} (ch : List (Fin n × ResKTerm N)) : ResKDNF N :=
  ch.flatMap fun p => p.2.map fun l => [negLit l]

/-- Single expanded DNF line in `Σ_D(F)` corresponding to choice table `ch`. -/
def substDNFAt {n N k₁ m : Nat} (D : PosDNFSubst n N k₁ m) (F : ResKDNF n)
    (ch : List (Fin n × ResKTerm N)) : ResKDNF N :=
  substPosDNF D F ++ choiceNegDNF ch

/-- Full Segerlind substitution family `Σ_D(F)` as an explicit list of `(k₀ * k₁)`-DNFs. -/
def substDNFSet {n N k₁ m : Nat} (D : PosDNFSubst n N k₁ m) (F : ResKDNF n) : List (ResKDNF N) :=
  (allChoices D (negVarsOfDNF F)).map (substDNFAt D F)

/-- Every term in `choiceNegDNF ch` is a negated singleton `[⟨w, false⟩]` when `ch ∈ allChoices`. -/
theorem choiceNegDNF_spec {n N k₁ m : Nat} (D : PosDNFSubst n N k₁ m) {vs : List (Fin n)}
    {ch : List (Fin n × ResKTerm N)} (hch : ch ∈ allChoices D vs) :
    (∀ t ∈ choiceNegDNF ch, ∃ w : Fin N, t = [⟨w, false⟩]) ∧
    (choiceNegDNF ch).length ≤ vs.length * k₁ := by
  obtain ⟨hkeys, hval⟩ := mem_allChoices_spec D vs ch hch
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨p, hp, hm⟩ := List.mem_flatMap.mp ht
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
    have hpos := termIsPos_iff.mp (D.pos p.1 p.2 (hval p hp)) l hl
    rcases l with ⟨w, (_ | _)⟩
    · cases hpos
    · exact ⟨w, rfl⟩
  · have hlen : ch.length = vs.length := by rw [← hkeys, List.length_map]
    rw [← hlen]
    dsimp only [choiceNegDNF]
    have hfl : ∀ xs : List (Fin n × ResKTerm N), (∀ p ∈ xs, p.2.length ≤ k₁) →
        (xs.flatMap fun p => p.2.map fun l => [negLit l]).length ≤ xs.length * k₁ := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons p ps ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
            Nat.add_mul, Nat.one_mul]
          have h1 := hxs p List.mem_cons_self
          have h2 := ih (fun q hq => hxs q (List.mem_cons_of_mem p hq))
          omega
    exact hfl ch (fun p hp => D.width_le p.1 p.2 (hval p hp))

/-- **Segerlind Corollary 6:** For every `k₀`-DNF `F` (`1 ≤ k₀`, `1 ≤ k₁`) and positive
`k₁`-DNF substitution `D` of at most `m` terms per variable:
1. `(substDNFSet D F).length ≤ m ^ negWidthDNF F`,
2. every `G ∈ substDNFSet D F` is a `(k₀ * k₁)`-DNF,
3. every `G ∈ substDNFSet D F` satisfies `noCompoundNegDNF G = true`,
4. every `G ∈ substDNFSet D F` has `negWidthDNF G ≤ negWidthDNF F * k₁`. -/
theorem segerlind_cor6_substDNFSet_spec {n N k₀ k₁ m : Nat}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (D : PosDNFSubst n N k₁ m) {F : ResKDNF n}
    (hF : isKDNF k₀ F = true) :
    (substDNFSet D F).length ≤ m ^ negWidthDNF F ∧
    ∀ ch ∈ allChoices D (negVarsOfDNF F),
      let G := substDNFAt D F ch
      isKDNF (k₀ * k₁) G = true ∧
      noCompoundNegDNF G = true ∧
      negWidthDNF G ≤ negWidthDNF F * k₁ := by
  refine ⟨?_, fun ch hch => ?_⟩
  · dsimp only [substDNFSet, negWidthDNF]
    rw [List.length_map]
    exact allChoices_length_le D (negVarsOfDNF F)
  · dsimp only
    obtain ⟨hneg_sing, hneg_len⟩ := choiceNegDNF_spec D hch
    have hpos_spec := substPosDNF_spec D hF
    have hk12 : 1 ≤ k₀ * k₁ := Nat.mul_pos hk₀ hk₁
    refine ⟨?_, ?_, ?_⟩
    · refine isKDNF_eq_true_iff.mpr fun t ht => ?_
      rcases List.mem_append.mp ht with h1 | h2
      · exact (hpos_spec t h1).2
      · obtain ⟨w, rfl⟩ := hneg_sing t h2
        exact hk12
    · refine noCompoundNegDNF_iff.mpr fun t ht => ?_
      rcases List.mem_append.mp ht with h1 | h2
      · exact Or.inl (hpos_spec t h1).1
      · exact Or.inr (hneg_sing t h2)
    · dsimp only [substDNFAt]
      rw [negWidthDNF_append_pos_left (fun t ht => (hpos_spec t ht).1)]
      dsimp only [negWidthDNF, negVarsOfDNF]
      calc ((choiceNegDNF ch).filterMap _).dedup.length
          ≤ ((choiceNegDNF ch).filterMap _).length := List.Sublist.length_le (List.dedup_sublist _)
        _ ≤ (choiceNegDNF ch).length := List.length_filterMap_le _ _
        _ ≤ (negVarsOfDNF F).length * k₁ := hneg_len

/-- Uniform symbol-size bound for a DNF whose terms all have length `≤ K`. -/
theorem dnfSize_le_of_term_bounds {N : Nat} (F : ResKDNF N) (K : Nat)
    (hK : ∀ t ∈ F, t.length ≤ K) :
    dnfSize F ≤ F.length * (K + 1) + 1 := by
  induction F with
  | nil => simp [dnfSize]
  | cons t ts ih =>
      simp only [dnfSize, termSize, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := hK t List.mem_cons_self
      have h2 := ih (fun s hs => hK s (List.mem_cons_of_mem t hs))
      omega

/-- Symbol size of a list of steps bounded uniformly by `ext.length * M`. -/
theorem resKStepsSymbolSize_le_mul {N : Nat} (ss : List (ResKStep N)) (M : Nat)
    (hM : ∀ s ∈ ss, dnfSize s.dnf ≤ M) :
    resKStepsSymbolSize ss ≤ ss.length * M := by
  induction ss with
  | nil => simp [resKStepsSymbolSize]
  | cons s ss ih =>
      simp only [resKStepsSymbolSize, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := hM s List.mem_cons_self
      have h2 := ih (fun x hx => hM x (List.mem_cons_of_mem s hx))
      omega

/-- Bounded-line-size extension trace for `ResKBuilder`, tracking `noCompoundNegDNF` and
`negWidthDNF ≤ W_neg` on every appended step. -/
structure ResKBoundedExt {k N : Nat} {cnf : CNF N} (b : ResKBuilder k cnf)
    (W_neg maxSteps maxLineSize : Nat) (P : ResKBuilder k cnf → Prop) where
  -- Extended builder.
  builder : ResKBuilder k cnf
  -- Newly appended steps.
  ext : List (ResKStep N)
  -- Extension trace equality `builder.steps = b.steps ++ ext`.
  steps_eq : builder.steps = b.steps ++ ext
  -- Step count bound.
  ext_len : ext.length ≤ maxSteps
  -- Every appended step is in no-compound-negation form.
  ext_noNeg : ∀ s ∈ ext, noCompoundNegDNF s.dnf = true
  -- Every appended step has negative width at most `W_neg`.
  ext_negW : ∀ s ∈ ext, negWidthDNF s.dnf ≤ W_neg
  -- Every appended step has `dnfSize ≤ maxLineSize`.
  ext_lineSz : ∀ s ∈ ext, dnfSize s.dnf ≤ maxLineSize
  -- Target invariant established on `builder`.
  prop : P builder

/-- Lift a derived line index across a `ResKBoundedExt`. -/
theorem ResKBoundedExt.liftIdx {k N W_neg S M : Nat} {cnf : CNF N}
    {b : ResKBuilder k cnf} {P : ResKBuilder k cnf → Prop}
    (r : ResKBoundedExt b W_neg S M P) {i : Nat} {F : ResKDNF N}
    (h : b.derived[i]? = some F) : r.builder.derived[i]? = some F :=
  ResKBuilder.get_mono r.steps_eq h

/-- Push a single valid step as a `ResKBoundedExt`. -/
def ResKBoundedExt.ofPush {k N W_neg M : Nat} {cnf : CNF N}
    (b : ResKBuilder k cnf) (s : ResKStep N) (hv : s.isValid k cnf b.derived = true)
    (hnn : noCompoundNegDNF s.dnf = true) (hnw : negWidthDNF s.dnf ≤ W_neg)
    (hsz : dnfSize s.dnf ≤ M) :
    ResKBoundedExt b W_neg 1 M (fun b' => ∃ idx : Nat, b'.derived[idx]? = some s.dnf) :=
  let r := b.push s hv
  { builder := r.1.1
    ext := [s]
    steps_eq := r.2.1
    ext_len := Nat.le_refl 1
    ext_noNeg := fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact hnn
    ext_negW := fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact hnw
    ext_lineSz := fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact hsz
    prop := ⟨r.1.2, r.2.2.2⟩ }

/-- Empty no-op `ResKBoundedExt`. -/
def ResKBoundedExt.nil {k N W_neg M : Nat} {cnf : CNF N}
    (b : ResKBuilder k cnf) {P : ResKBuilder k cnf → Prop} (hP : P b) :
    ResKBoundedExt b W_neg 0 M P where
  builder := b
  ext := []
  steps_eq := (List.append_nil _).symm
  ext_len := Nat.le_refl 0
  ext_noNeg := fun _ h => by cases h
  ext_negW := fun _ h => by cases h
  ext_lineSz := fun _ h => by cases h
  prop := hP

/-- Compose two `ResKBoundedExt` extensions sequentially. -/
def ResKBoundedExt.chain {k N W_neg S₁ S₂ M : Nat} {cnf : CNF N}
    {b : ResKBuilder k cnf} {P₁ P₂ : ResKBuilder k cnf → Prop}
    (r₁ : ResKBoundedExt b W_neg S₁ M P₁)
    (r₂ : ResKBoundedExt r₁.builder W_neg S₂ M P₂) :
    ResKBoundedExt b W_neg (S₁ + S₂) M P₂ where
  builder := r₂.builder
  ext := r₁.ext ++ r₂.ext
  steps_eq := by rw [r₂.steps_eq, r₁.steps_eq, List.append_assoc]
  ext_len := by rw [List.length_append]; exact Nat.add_le_add r₁.ext_len r₂.ext_len
  ext_noNeg := fun s hs => by
    rcases List.mem_append.mp hs with h | h
    · exact r₁.ext_noNeg s h
    · exact r₂.ext_noNeg s h
  ext_negW := fun s hs => by
    rcases List.mem_append.mp hs with h | h
    · exact r₁.ext_negW s h
    · exact r₂.ext_negW s h
  ext_lineSz := fun s hs => by
    rcases List.mem_append.mp hs with h | h
    · exact r₁.ext_lineSz s h
    · exact r₂.ext_lineSz s h
  prop := r₂.prop

/-- Relax the step bound of a `ResKBoundedExt`. -/
def ResKBoundedExt.relax {k N W_neg S₁ S₂ M : Nat} {cnf : CNF N}
    {b : ResKBuilder k cnf} {P : ResKBuilder k cnf → Prop}
    (r : ResKBoundedExt b W_neg S₁ M P) (hS : S₁ ≤ S₂) :
    ResKBoundedExt b W_neg S₂ M P where
  builder := r.builder
  ext := r.ext
  steps_eq := r.steps_eq
  ext_len := Nat.le_trans r.ext_len hS
  ext_noNeg := r.ext_noNeg
  ext_negW := r.ext_negW
  ext_lineSz := r.ext_lineSz
  prop := r.prop

/-- Find the first derived index in `b` matching target DNF `target`. -/
private def findDerivedIdx {k N : Nat} {cnf : CNF N} (b : ResKBuilder k cnf)
    (target : ResKDNF N) : Nat :=
  ((List.range b.derived.length).find? fun idx => decide (b.derived[idx]? = some target)).getD 0

private theorem findDerivedIdx_spec {k N : Nat} {cnf : CNF N} (b : ResKBuilder k cnf)
    {target : ResKDNF N} (hex : ∃ idx : Nat, b.derived[idx]? = some target) :
    b.derived[findDerivedIdx b target]? = some target := by
  dsimp only [findDerivedIdx]
  cases hf : (List.range b.derived.length).find? (fun idx => decide (b.derived[idx]? = some target)) with
  | none =>
      exfalso
      obtain ⟨idx, hidx⟩ := hex
      have hlt : idx < b.derived.length := (List.getElem?_eq_some_iff.mp hidx).1
      exact (List.find?_eq_none.mp hf) idx (List.mem_range.mpr hlt) (decide_eq_true hidx)
  | some idx =>
      have hps := List.find?_some hf
      exact of_decide_eq_true hps

/-- Helper: inner `AND`-introduction loop eliminating positive terms `rem₂` against a fixed
positive term `u₁` using `w ∈ tail`. -/
private def substAndIntroInner {k N W_neg L_rem M : Nat} {cnf : CNF N}
    (u₁ : ResKTerm N) (tail : ResKDNF N)
    (htail_k : isKDNF k tail = true)
    (htail_nn : noCompoundNegDNF tail = true)
    (htail_nw : negWidthDNF tail ≤ W_neg)
    (i₁ : Nat)
    (hbound : ∀ rem : ResKDNF N, (∀ u ∈ rem, termIsPos u = true ∧ u.length ≤ k) →
      rem.length ≤ L_rem → dnfSize (rem ++ tail) ≤ M) :
    ∀ (rem₂ : ResKDNF N),
      (∀ u₂ ∈ rem₂, termIsPos u₂ = true ∧ u₂.length ≤ k) →
      rem₂.length ≤ L_rem →
      (∀ u₂ ∈ rem₂, ∃ w ∈ tail, ∀ lt ∈ w, lt ∈ u₁ ∨ lt ∈ u₂) →
      ∀ (b : ResKBuilder k cnf) (i₂ : Nat),
        b.derived[i₁]? = some (u₁ :: tail) →
        b.derived[i₂]? = some (rem₂ ++ tail) →
        ResKBoundedExt b W_neg rem₂.length M (fun b' => ∃ idx : Nat, b'.derived[idx]? = some tail)
  | [], _, _, _, b, i₂, _, hi₂ =>
      ResKBoundedExt.nil b (P := fun b' => ∃ idx : Nat, b'.derived[idx]? = some tail) ⟨i₂, hi₂⟩
  | u₂ :: rest₂, hrem, hlen, hwit, b, i₂, hi₁, hi₂ => by
      have hw_ex := hwit u₂ List.mem_cons_self
      let w := (tail.find? fun t => t.all fun lt => decide (lt ∈ u₁) || decide (lt ∈ u₂)).getD []
      have hw_ok : w ∈ tail ∧ ∀ lt ∈ w, lt ∈ u₁ ∨ lt ∈ u₂ := by
        dsimp only [w]
        cases hf : tail.find? (fun t => t.all fun lt => decide (lt ∈ u₁) || decide (lt ∈ u₂)) with
        | none =>
            exfalso
            obtain ⟨w₀, hw₀, hw₀_sub⟩ := hw_ex
            have hall : (w₀.all fun lt => decide (lt ∈ u₁) || decide (lt ∈ u₂)) = true :=
              List.all_eq_true.mpr fun lt hlt => by
                rcases hw₀_sub lt hlt with h | h <;> simp [h]
            exact (List.find?_eq_none.mp hf) w₀ hw₀ hall
        | some w₀ =>
            refine ⟨List.mem_of_find?_eq_some hf, fun lt hlt => ?_⟩
            have hps := List.find?_some hf
            have hall := List.all_eq_true.mp hps lt hlt
            rcases (Bool.or_eq_true _ _).mp hall with h | h
            · exact Or.inl (of_decide_eq_true h)
            · exact Or.inr (of_decide_eq_true h)
      let nextF := rest₂ ++ tail
      have hrest_spec : ∀ u ∈ rest₂, termIsPos u = true ∧ u.length ≤ k :=
        fun u hu => hrem u (List.mem_cons_of_mem u₂ hu)
      have hnext_k : isKDNF k nextF = true := by
        refine isKDNF_eq_true_iff.mpr fun t ht => ?_
        rcases List.mem_append.mp ht with h | h
        · exact (hrest_spec t h).2
        · exact isKDNF_eq_true_iff.mp htail_k t h
      have hnext_nn : noCompoundNegDNF nextF = true :=
        noCompoundNegDNF_append
          (noCompoundNegDNF_iff.mpr fun t ht => Or.inl (hrest_spec t ht).1) htail_nn
      have hnext_nw : negWidthDNF nextF ≤ W_neg := by
        dsimp only [nextF]
        rw [negWidthDNF_append_pos_left (fun t ht => (hrest_spec t ht).1)]
        exact htail_nw
      have hnext_sz : dnfSize nextF ≤ M :=
        hbound rest₂ hrest_spec (by dsimp only [List.length_cons] at hlen; omega)
      let st : ResKStep N := .andIntro i₁ i₂ u₁ u₂ w nextF
      have hsv : st.isValid k cnf b.derived = true := by
        dsimp only [st, ResKStep.isValid]
        rw [hi₁, hi₂]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
        refine ⟨⟨⟨⟨⟨⟨hnext_k, List.mem_cons_self⟩, List.mem_cons_self⟩,
            List.mem_append_right rest₂ hw_ok.1⟩, hw_ok.2⟩, fun s hs => ?_⟩, fun s hs => ?_⟩
        · rcases List.mem_cons.mp hs with rfl | ht
          · exact Or.inl rfl
          · exact Or.inr (List.mem_append_right rest₂ ht)
        · rcases List.mem_cons.mp hs with rfl | hrest
          · exact Or.inl rfl
          · exact Or.inr hrest
      let r1 := ResKBoundedExt.ofPush b st hsv hnext_nn hnext_nw hnext_sz
      let iNext := findDerivedIdx r1.builder nextF
      have hiNext : r1.builder.derived[iNext]? = some nextF :=
        findDerivedIdx_spec r1.builder r1.prop
      let r2 := substAndIntroInner u₁ tail htail_k htail_nn htail_nw i₁ hbound rest₂
        hrest_spec (by dsimp only [List.length_cons] at hlen; omega)
        (fun u hu => hwit u (List.mem_cons_of_mem u₂ hu))
        r1.builder iNext (r1.liftIdx hi₁) hiNext
      exact (r1.chain r2).relax (by dsimp only [List.length_cons]; omega)

/-- Helper: outer `AND`-introduction loop eliminating all positive terms `rem₁` using `ts₂`. -/
private def substAndIntroOuter {k N W_neg L_rem M : Nat} {cnf : CNF N}
    (ts₂ F' : ResKDNF N)
    (hts₂ : ∀ u₂ ∈ ts₂, termIsPos u₂ = true ∧ u₂.length ≤ k)
    (hts₂_len : ts₂.length ≤ L_rem)
    (hF'_k : isKDNF k F' = true)
    (hF'_nn : noCompoundNegDNF F' = true)
    (hF'_nw : negWidthDNF F' ≤ W_neg)
    (iL₂ : Nat)
    (hbound : ∀ r₁ r₂ : ResKDNF N,
      (∀ u ∈ r₁, termIsPos u = true ∧ u.length ≤ k) →
      (∀ u ∈ r₂, termIsPos u = true ∧ u.length ≤ k) →
      r₁.length ≤ L_rem → r₂.length ≤ L_rem → dnfSize (r₂ ++ (r₁ ++ F')) ≤ M) :
    ∀ (rem₁ : ResKDNF N),
      (∀ u₁ ∈ rem₁, termIsPos u₁ = true ∧ u₁.length ≤ k) →
      rem₁.length ≤ L_rem →
      (∀ u₁ ∈ rem₁, ∀ u₂ ∈ ts₂, ∃ w ∈ F', ∀ lt ∈ w, lt ∈ u₁ ∨ lt ∈ u₂) →
      ∀ (b : ResKBuilder k cnf) (iCur : Nat),
        b.derived[iL₂]? = some (ts₂ ++ F') →
        b.derived[iCur]? = some (rem₁ ++ F') →
        ResKBoundedExt b W_neg (rem₁.length * (ts₂.length + 1)) M
          (fun b' => ∃ idx : Nat, b'.derived[idx]? = some F')
  | [], _, _, _, b, iCur, _, hiCur =>
      (ResKBoundedExt.nil b (W_neg := W_neg) (M := M)
        (P := fun b' => ∃ idx : Nat, b'.derived[idx]? = some F') ⟨iCur, hiCur⟩).relax (by simp)
  | u₁ :: rest₁, hrem₁, hlen₁, hwit, b, iCur, hiL₂, hiCur => by
      let tail := rest₁ ++ F'
      have hrest₁ : ∀ u ∈ rest₁, termIsPos u = true ∧ u.length ≤ k :=
        fun u hu => hrem₁ u (List.mem_cons_of_mem u₁ hu)
      have hrest₁_len : rest₁.length ≤ L_rem := by dsimp only [List.length_cons] at hlen₁; omega
      have htail_k : isKDNF k tail = true := by
        refine isKDNF_eq_true_iff.mpr fun t ht => ?_
        rcases List.mem_append.mp ht with h | h
        · exact (hrest₁ t h).2
        · exact isKDNF_eq_true_iff.mp hF'_k t h
      have htail_nn : noCompoundNegDNF tail = true :=
        noCompoundNegDNF_append
          (noCompoundNegDNF_iff.mpr fun t ht => Or.inl (hrest₁ t ht).1) hF'_nn
      have htail_nw : negWidthDNF tail ≤ W_neg := by
        dsimp only [tail]
        rw [negWidthDNF_append_pos_left (fun t ht => (hrest₁ t ht).1)]
        exact hF'_nw
      let prepF := ts₂ ++ tail
      have hprep_k : isKDNF k prepF = true := by
        refine isKDNF_eq_true_iff.mpr fun t ht => ?_
        rcases List.mem_append.mp ht with h | h
        · exact (hts₂ t h).2
        · exact isKDNF_eq_true_iff.mp htail_k t h
      have hprep_nn : noCompoundNegDNF prepF = true :=
        noCompoundNegDNF_append
          (noCompoundNegDNF_iff.mpr fun t ht => Or.inl (hts₂ t ht).1) htail_nn
      have hprep_nw : negWidthDNF prepF ≤ W_neg := by
        dsimp only [prepF]
        rw [negWidthDNF_append_pos_left (fun t ht => (hts₂ t ht).1)]
        exact htail_nw
      have hprep_sz : dnfSize prepF ≤ M := hbound rest₁ ts₂ hrest₁ hts₂ hrest₁_len hts₂_len
      let stPrep : ResKStep N := .weaken iL₂ prepF
      have hsvPrep : stPrep.isValid k cnf b.derived = true := by
        dsimp only [stPrep, ResKStep.isValid]
        rw [hiL₂]
        simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
        refine ⟨hprep_k, fun s hs => ⟨s, ?_, termSubBool_eq_true_iff.mpr (fun _ h => h)⟩⟩
        rcases List.mem_append.mp hs with h | h
        · exact List.mem_append_left tail h
        · exact List.mem_append_right ts₂ (List.mem_append_right rest₁ h)
      let rPrep := ResKBoundedExt.ofPush b stPrep hsvPrep hprep_nn hprep_nw hprep_sz
      let iPrep := findDerivedIdx rPrep.builder prepF
      have hiPrep : rPrep.builder.derived[iPrep]? = some prepF :=
        findDerivedIdx_spec rPrep.builder rPrep.prop
      have hCur1 : rPrep.builder.derived[iCur]? = some (u₁ :: tail) := rPrep.liftIdx hiCur
      let rInner := substAndIntroInner u₁ tail htail_k htail_nn htail_nw iCur
        (fun rem hrem hrl => hbound rest₁ rem hrest₁ hrem hrest₁_len hrl)
        ts₂ hts₂ hts₂_len
        (fun u₂ hu₂ =>
          let ⟨w, hwF, hsub⟩ := hwit u₁ List.mem_cons_self u₂ hu₂
          ⟨w, List.mem_append_right rest₁ hwF, hsub⟩)
        rPrep.builder iPrep hCur1 hiPrep
      let rStep := rPrep.chain rInner
      let iNext := findDerivedIdx rStep.builder tail
      have hiNext : rStep.builder.derived[iNext]? = some tail :=
        findDerivedIdx_spec rStep.builder rStep.prop
      let rTail := substAndIntroOuter ts₂ F' hts₂ hts₂_len hF'_k hF'_nn hF'_nw iL₂ hbound
        rest₁ hrest₁ hrest₁_len
        (fun u hu => hwit u (List.mem_cons_of_mem u₁ hu))
        rStep.builder iNext (rStep.liftIdx hiL₂) hiNext
      exact (rStep.chain rTail).relax (by
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega)

/-- Helper: positive-term cut loop eliminating `rem` from `rem ++ F'` by cutting each `u ∈ rem`
against a pre-derived negated partner `G₂` in `b`. -/
private def substCutPosLoop {k N W_neg L_rem M : Nat} {cnf : CNF N}
    (F' : ResKDNF N)
    (hF'_k : isKDNF k F' = true)
    (hF'_nn : noCompoundNegDNF F' = true)
    (hF'_nw : negWidthDNF F' ≤ W_neg)
    (hbound : ∀ rem : ResKDNF N, (∀ u ∈ rem, termIsPos u = true ∧ u.length ≤ k) →
      rem.length ≤ L_rem → dnfSize (rem ++ F') ≤ M) :
    ∀ (rem : ResKDNF N),
      (∀ u ∈ rem, termIsPos u = true ∧ u.length ≤ k) →
      rem.length ≤ L_rem →
      ∀ (b : ResKBuilder k cnf) (iCur : Nat),
        b.derived[iCur]? = some (rem ++ F') →
        (∀ u ∈ rem, ∃ (j : Nat) (G₂ : ResKDNF N), b.derived[j]? = some G₂ ∧
          ∀ s ∈ G₂, (∃ l ∈ u, s = [negLit l]) ∨ s ∈ F') →
        ResKBoundedExt b W_neg rem.length M (fun b' => ∃ idx : Nat, b'.derived[idx]? = some F')
  | [], _, _, b, iCur, hiCur, _ =>
      ResKBoundedExt.nil b (P := fun b' => ∃ idx : Nat, b'.derived[idx]? = some F') ⟨iCur, hiCur⟩
  | u :: rest, hrem, hlen, b, iCur, hiCur, hpart => by
      have hex_j := hpart u List.mem_cons_self
      let j := ((List.range b.derived.length).find? fun idx =>
        match b.derived[idx]? with
        | some G₂ => G₂.all fun s => u.any (fun l => decide (s = [negLit l])) || decide (s ∈ F')
        | none => false).getD 0
      have hj_ok : ∃ G₂, b.derived[j]? = some G₂ ∧
          ∀ s ∈ G₂, (∃ l ∈ u, s = [negLit l]) ∨ s ∈ F' := by
        dsimp only [j]
        cases hf : (List.range b.derived.length).find? (fun idx =>
            match b.derived[idx]? with
            | some G₂ => G₂.all fun s => u.any (fun l => decide (s = [negLit l])) || decide (s ∈ F')
            | none => false) with
        | none =>
            exfalso
            obtain ⟨j₀, G₀, hj₀, hG₀⟩ := hex_j
            have hlt : j₀ < b.derived.length := (List.getElem?_eq_some_iff.mp hj₀).1
            have hpred : (match b.derived[j₀]? with
                | some G₂ => G₂.all fun s => u.any (fun l => decide (s = [negLit l])) || decide (s ∈ F')
                | none => false) = true := by
              rw [hj₀]
              refine List.all_eq_true.mpr fun s hs => ?_
              rcases hG₀ s hs with ⟨l, hl, rfl⟩ | hsF
              · exact (Bool.or_eq_true _ _).mpr (Or.inl (List.any_eq_true.mpr ⟨l, hl, decide_eq_true rfl⟩))
              · exact (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true hsF))
            exact (List.find?_eq_none.mp hf) j₀ (List.mem_range.mpr hlt) hpred
        | some j₀ =>
            have hpred := find?_some_true hf
            cases hg : b.derived[j₀]? with
            | none => rw [hg] at hpred; cases hpred
            | some G₀ =>
                rw [hg] at hpred
                refine ⟨G₀, hg, fun s hs => ?_⟩
                have hs' := List.all_eq_true.mp hpred s hs
                rcases (Bool.or_eq_true _ _).mp hs' with h1 | h2
                · obtain ⟨l, hl, heq⟩ := List.any_eq_true.mp h1
                  exact Or.inl ⟨l, hl, of_decide_eq_true heq⟩
                · exact Or.inr (of_decide_eq_true h2)
      have hu_spec := hrem u List.mem_cons_self
      have hrest_spec : ∀ x ∈ rest, termIsPos x = true ∧ x.length ≤ k :=
        fun x hx => hrem x (List.mem_cons_of_mem u hx)
      let nextF := rest ++ F'
      have hnext_k : isKDNF k nextF = true := by
        refine isKDNF_eq_true_iff.mpr fun t ht => ?_
        rcases List.mem_append.mp ht with h | h
        · exact (hrest_spec t h).2
        · exact isKDNF_eq_true_iff.mp hF'_k t h
      have hnext_nn : noCompoundNegDNF nextF = true :=
        noCompoundNegDNF_append
          (noCompoundNegDNF_iff.mpr fun t ht => Or.inl (hrest_spec t ht).1) hF'_nn
      have hnext_nw : negWidthDNF nextF ≤ W_neg := by
        dsimp only [nextF]
        rw [negWidthDNF_append_pos_left (fun t ht => (hrest_spec t ht).1)]
        exact hF'_nw
      have hnext_sz : dnfSize nextF ≤ M :=
        hbound rest hrest_spec (by dsimp only [List.length_cons] at hlen; omega)
      let st : ResKStep N := .cut iCur j u nextF
      have hsv : st.isValid k cnf b.derived = true := by
        obtain ⟨G₂, hj, hG₂⟩ := hj_ok
        dsimp only [st, ResKStep.isValid]
        rw [hiCur, hj]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
          List.any_eq_true]
        refine ⟨⟨⟨hnext_k, hu_spec.2⟩, fun s hs => ?_⟩, fun s hs => ?_⟩
        · rcases List.mem_cons.mp hs with rfl | hrest
          · exact Or.inl rfl
          · exact Or.inr hrest
        · rcases hG₂ s hs with ⟨l, hl, rfl⟩ | hsF
          · exact Or.inl ⟨l, hl, rfl⟩
          · exact Or.inr (List.mem_append_right rest hsF)
      let r1 := ResKBoundedExt.ofPush b st hsv hnext_nn hnext_nw hnext_sz
      let iNext := findDerivedIdx r1.builder nextF
      have hiNext : r1.builder.derived[iNext]? = some nextF :=
        findDerivedIdx_spec r1.builder r1.prop
      let r2 := substCutPosLoop F' hF'_k hF'_nn hF'_nw hbound rest hrest_spec
        (by dsimp only [List.length_cons] at hlen; omega)
        r1.builder iNext hiNext
        (fun x hx =>
          let ⟨jx, Gx, hjx, hGx⟩ := hpart x (List.mem_cons_of_mem u hx)
          ⟨jx, Gx, r1.liftIdx hjx, hGx⟩)
      exact (r1.chain r2).relax (by dsimp only [List.length_cons]; omega)

/-- Helper: simulate a single `F' = substDNFAt D F ch` from a prior line `G` whenever
`∀ t ∈ G, ∃ s ∈ F, s ⊆ t` (`1` weakening step). -/
private def substSimWeaken {n N k₀ k₁ m W_neg M : Nat} {cnf' : CNF N}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (D : PosDNFSubst n N k₁ m)
    {G F : ResKDNF n} (hF_k : isKDNF k₀ F = true)
    (hF_nn : noCompoundNegDNF F = true) (hF_nw : negWidthDNF F * k₁ ≤ W_neg)
    (hsub : ∀ t ∈ G, ∃ s ∈ F, ∀ l ∈ s, l ∈ t)
    (ch : List (Fin n × ResKTerm N)) (hch : ch ∈ allChoices D (negVarsOfDNF F))
    (hF'_sz : dnfSize (substDNFAt D F ch) ≤ M)
    (b : ResKBuilder (k₀ * k₁) cnf')
    (hG_avail : ∀ chG ∈ allChoices D (negVarsOfDNF G),
      ∃ idx : Nat, b.derived[idx]? = some (substDNFAt D G chG)) :
    ResKBoundedExt b W_neg 1 M (fun b' => ∃ idx : Nat, b'.derived[idx]? = some (substDNFAt D F ch)) := by
  let F' := substDNFAt D F ch
  obtain ⟨hF'_k, hF'_nn, hF'_nw0⟩ := (segerlind_cor6_substDNFSet_spec hk₀ hk₁ D hF_k).2 ch hch
  have hF'_nw : negWidthDNF F' ≤ W_neg := Nat.le_trans hF'_nw0 hF_nw
  let f := choiceFn D ch
  let chG := mkChoice f (negVarsOfDNF G)
  have hchG_mem : chG ∈ allChoices D (negVarsOfDNF G) :=
    mkChoice_mem_allChoices D f _ (fun v _ => choiceFn_mem D hch v)
  let iG := findDerivedIdx b (substDNFAt D G chG)
  have hiG : b.derived[iG]? = some (substDNFAt D G chG) :=
    findDerivedIdx_spec b (hG_avail chG hchG_mem)
  let st : ResKStep N := .weaken iG F'
  have hsv : st.isValid (k₀ * k₁) cnf' b.derived = true := by
    dsimp only [st, ResKStep.isValid]
    rw [hiG]
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
    refine ⟨hF'_k, fun u hu => ?_⟩
    rcases List.mem_append.mp hu with huPos | huNeg
    · obtain ⟨t, htFilt, huT⟩ := List.mem_flatMap.mp huPos
      obtain ⟨htG, htPos⟩ := List.mem_filter.mp htFilt
      obtain ⟨s, hsF, hst⟩ := hsub t htG
      have hsPos : termIsPos s = true := termIsPos_iff.mpr fun l hl =>
        termIsPos_iff.mp htPos l (hst l hl)
      obtain ⟨v, hvS, hvu⟩ := substPosTerm_sub_of_sub D t u huT s hst
      refine ⟨v, List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨s, List.mem_filter.mpr ⟨hsF, hsPos⟩, hvS⟩), termSubBool_eq_true_iff.mpr hvu⟩
    · obtain ⟨p, hpChG, hm⟩ := List.mem_flatMap.mp huNeg
      obtain ⟨v, hvG, rfl⟩ := List.mem_map.mp hpChG
      have hv_mem : [⟨v, false⟩] ∈ G := mem_negVarsOfDNF_iff.mp hvG
      obtain ⟨s, hsF, hsv⟩ := hsub [⟨v, false⟩] hv_mem
      rcases noCompoundNegDNF_iff.mp hF_nn s hsF with hsPos | ⟨v', rfl⟩
      · cases s with
        | nil =>
            refine ⟨[], List.mem_append_left _ (List.mem_flatMap.mpr
              ⟨[], List.mem_filter.mpr ⟨hsF, rfl⟩, List.mem_cons_self⟩),
              termSubBool_eq_true_iff.mpr (fun _ h => by cases h)⟩
        | cons l ls =>
            have hl_eq : l = ⟨v, false⟩ := List.mem_singleton.mp (hsv l List.mem_cons_self)
            have hsign := termIsPos_iff.mp hsPos l List.mem_cons_self
            rw [hl_eq] at hsign; cases hsign
      · have hv_eq : v' = v := by
          have := List.mem_singleton.mp (hsv ⟨v', false⟩ List.mem_cons_self)
          exact congrArg Lit.var this
        subst hv_eq
        have hvF : v' ∈ negVarsOfDNF F := mem_negVarsOfDNF_iff.mpr hsF
        have hkeys := (mem_allChoices_spec D (negVarsOfDNF F) ch hch).1
        have hp_ex : ∃ T, (v', T) ∈ ch := by
          have : v' ∈ ch.map Prod.fst := hkeys.symm ▸ hvF
          obtain ⟨⟨w, T⟩, hp, hw⟩ := List.mem_map.mp this
          dsimp only at hw; subst hw; exact ⟨T, hp⟩
        obtain ⟨T, hTch⟩ := hp_ex
        have hfT : f v' = T := choiceFn_eq_of_mem D (negVarsOfDNF_nodup F) hch hTch
        obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hm
        rw [hfT] at hlt
        exact ⟨[negLit lt], List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨(v', T), hTch, List.mem_map.mpr ⟨lt, hlt, rfl⟩⟩),
          termSubBool_eq_true_iff.mpr (fun _ h => h)⟩
  exact ResKBoundedExt.ofPush b st hsv hF'_nn hF'_nw hF'_sz

/-- Helper: weaken `substDNFAt D G (mkChoice (choiceFn D ch) (negVarsOfDNF G))` to
`prefixPos ++ substDNFAt D F ch` when every positive term `t ∈ G` either satisfies
`substPosTerm D t ⊆ prefixPos` or `t ∈ F`, and every `[⟨v, false⟩] ∈ G` belongs to `F`. -/
private def substWeakenWithPrefix {n N k₀ k₁ m W_neg M : Nat} {cnf' : CNF N}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (D : PosDNFSubst n N k₁ m)
    {G F : ResKDNF n} (hF_k : isKDNF k₀ F = true)
    (hF_nw : negWidthDNF F * k₁ ≤ W_neg)
    (prefixPos : ResKDNF N)
    (hpref_spec : ∀ u ∈ prefixPos, termIsPos u = true ∧ u.length ≤ k₀ * k₁)
    (hG_pos : ∀ t ∈ G, termIsPos t = true →
      (∀ u ∈ substPosTerm D t, u ∈ prefixPos) ∨ t ∈ F)
    (hG_neg : ∀ v ∈ negVarsOfDNF G, v ∈ negVarsOfDNF F)
    (ch : List (Fin n × ResKTerm N)) (hch : ch ∈ allChoices D (negVarsOfDNF F))
    (hsz : dnfSize (prefixPos ++ substDNFAt D F ch) ≤ M)
    (b : ResKBuilder (k₀ * k₁) cnf')
    (hG_avail : ∀ chG ∈ allChoices D (negVarsOfDNF G),
      ∃ idx : Nat, b.derived[idx]? = some (substDNFAt D G chG)) :
    ResKBoundedExt b W_neg 1 M
      (fun b' => ∃ idx : Nat, b'.derived[idx]? = some (prefixPos ++ substDNFAt D F ch)) := by
  let F' := substDNFAt D F ch
  obtain ⟨hF'_k, hF'_nn, hF'_nw0⟩ := (segerlind_cor6_substDNFSet_spec hk₀ hk₁ D hF_k).2 ch hch
  have hF'_nw : negWidthDNF F' ≤ W_neg := Nat.le_trans hF'_nw0 hF_nw
  let f := choiceFn D ch
  let chG := mkChoice f (negVarsOfDNF G)
  have hchG_mem : chG ∈ allChoices D (negVarsOfDNF G) :=
    mkChoice_mem_allChoices D f _ (fun v _ => choiceFn_mem D hch v)
  let iG := findDerivedIdx b (substDNFAt D G chG)
  have hiG : b.derived[iG]? = some (substDNFAt D G chG) :=
    findDerivedIdx_spec b (hG_avail chG hchG_mem)
  let target := prefixPos ++ F'
  have htgt_k : isKDNF (k₀ * k₁) target = true := by
    refine isKDNF_eq_true_iff.mpr fun t ht => ?_
    rcases List.mem_append.mp ht with h | h
    · exact (hpref_spec t h).2
    · exact isKDNF_eq_true_iff.mp hF'_k t h
  have htgt_nn : noCompoundNegDNF target = true :=
    noCompoundNegDNF_append
      (noCompoundNegDNF_iff.mpr fun t ht => Or.inl (hpref_spec t ht).1) hF'_nn
  have htgt_nw : negWidthDNF target ≤ W_neg := by
    dsimp only [target]
    rw [negWidthDNF_append_pos_left (fun t ht => (hpref_spec t ht).1)]
    exact hF'_nw
  let st : ResKStep N := .weaken iG target
  have hsv : st.isValid (k₀ * k₁) cnf' b.derived = true := by
    dsimp only [st, ResKStep.isValid]
    rw [hiG]
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
    refine ⟨htgt_k, fun u hu => ⟨u, ?_, termSubBool_eq_true_iff.mpr (fun _ h => h)⟩⟩
    rcases List.mem_append.mp hu with huPos | huNeg
    · obtain ⟨t, htFilt, huT⟩ := List.mem_flatMap.mp huPos
      obtain ⟨htG, htPos⟩ := List.mem_filter.mp htFilt
      rcases hG_pos t htG htPos with hpref | htF
      · exact List.mem_append_left F' (hpref u huT)
      · exact List.mem_append_right prefixPos (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨t, List.mem_filter.mpr ⟨htF, htPos⟩, huT⟩))
    · obtain ⟨p, hpChG, hm⟩ := List.mem_flatMap.mp huNeg
      obtain ⟨v, hvG, rfl⟩ := List.mem_map.mp hpChG
      have hvF : v ∈ negVarsOfDNF F := hG_neg v hvG
      have hkeys := (mem_allChoices_spec D (negVarsOfDNF F) ch hch).1
      have hp_ex : ∃ T, (v, T) ∈ ch := by
        have : v ∈ ch.map Prod.fst := hkeys.symm ▸ hvF
        obtain ⟨⟨w, T⟩, hp, hw⟩ := List.mem_map.mp this
        dsimp only at hw; subst hw; exact ⟨T, hp⟩
      obtain ⟨T, hTch⟩ := hp_ex
      have hfT : f v = T := choiceFn_eq_of_mem D (negVarsOfDNF_nodup F) hch hTch
      obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hm
      rw [hfT] at hlt
      exact List.mem_append_right prefixPos (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨(v, T), hTch, List.mem_map.mpr ⟨lt, hlt, rfl⟩⟩))
  exact ResKBoundedExt.ofPush b st hsv htgt_nn htgt_nw hsz

/-- Helper: simulate the `andIntro` rule under `PosDNFSubst D`. -/
private theorem substSimAndIntro {n N k₀ k₁ m W_neg M : Nat} {cnf' : CNF N}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (D : PosDNFSubst n N k₁ m)
    {G₁ G₂ F : ResKDNF n} {t₁ t₂ t : ResKTerm n}
    (hs_k : isKDNF k₀ F = true) (hs_nn : noCompoundNegDNF F = true)
    (hs_nw' : negWidthDNF F * k₁ ≤ W_neg)
    (hG₁_k : isKDNF k₀ G₁ = true) (hG₂_k : isKDNF k₀ G₂ = true)
    (hG₁_nn : noCompoundNegDNF G₁ = true) (hG₂_nn : noCompoundNegDNF G₂ = true)
    (ht₁G₁ : t₁ ∈ G₁) (ht₂G₂ : t₂ ∈ G₂) (htF : t ∈ F)
    (htl : ∀ l ∈ t, l ∈ t₁ ∨ l ∈ t₂)
    (hG₁sub : ∀ s ∈ G₁, s = t₁ ∨ s ∈ F)
    (hG₂sub : ∀ s ∈ G₂, s = t₂ ∨ s ∈ F)
    (ch : List (Fin n × ResKTerm N)) (hch : ch ∈ allChoices D (negVarsOfDNF F))
    (hbound2 : ∀ r₁ r₂ : ResKDNF N,
      (∀ u ∈ r₁, termIsPos u = true ∧ u.length ≤ k₀ * k₁) →
      (∀ u ∈ r₂, termIsPos u = true ∧ u.length ≤ k₀ * k₁) →
      r₁.length ≤ m ^ k₀ → r₂.length ≤ m ^ k₀ →
      dnfSize (r₂ ++ (r₁ ++ substDNFAt D F ch)) ≤ M)
    (b : ResKBuilder (k₀ * k₁) cnf')
    (hG₁ : ∀ chG ∈ allChoices D (negVarsOfDNF G₁),
      ∃ idx : Nat, b.derived[idx]? = some (substDNFAt D G₁ chG))
    (hG₂ : ∀ chG ∈ allChoices D (negVarsOfDNF G₂),
      ∃ idx : Nat, b.derived[idx]? = some (substDNFAt D G₂ chG)) :
    Nonempty (ResKBoundedExt b W_neg (m ^ (2 * k₀) + m ^ k₀ + 2) M
      (fun b' => ∃ idx : Nat, b'.derived[idx]? = some (substDNFAt D F ch))) := by
  refine ⟨?_⟩
  let F' := substDNFAt D F ch
  obtain ⟨hF'_k, hF'_nn, hF'_nw0⟩ := (segerlind_cor6_substDNFSet_spec hk₀ hk₁ D hs_k).2 ch hch
  have hF'_nw : negWidthDNF F' ≤ W_neg := Nat.le_trans hF'_nw0 hs_nw'
  have hF'_sz : dnfSize F' ≤ M := by
    simpa [F'] using hbound2 [] [] (fun _ h => by cases h) (fun _ h => by cases h)
      (Nat.zero_le _) (Nat.zero_le _)
  have hbound1 : ∀ rem : ResKDNF N,
      (∀ u ∈ rem, termIsPos u = true ∧ u.length ≤ k₀ * k₁) →
      rem.length ≤ m ^ k₀ → dnfSize (rem ++ F') ≤ M := fun rem hr hrl => by
    simpa [F'] using hbound2 [] rem (fun _ h => by cases h) hr (Nat.zero_le _) hrl
  by_cases ht_pos : termIsPos t = true
  · by_cases ht₁_pos : termIsPos t₁ = true
    · by_cases ht₂_pos : termIsPos t₂ = true
      · have ht₁_len : t₁.length ≤ k₀ := isKDNF_eq_true_iff.mp hG₁_k t₁ ht₁G₁
        have ht₂_len : t₂.length ≤ k₀ := isKDNF_eq_true_iff.mp hG₂_k t₂ ht₂G₂
        let ts₁ := substPosTerm D t₁
        let ts₂ := substPosTerm D t₂
        have hts₁_spec : ∀ u ∈ ts₁, termIsPos u = true ∧ u.length ≤ k₀ * k₁ :=
          fun u hu =>
            let ⟨hp, hl⟩ := substPosTerm_spec D t₁ u hu
            ⟨hp, Nat.le_trans hl (Nat.mul_le_mul_right k₁ ht₁_len)⟩
        have hts₂_spec : ∀ u ∈ ts₂, termIsPos u = true ∧ u.length ≤ k₀ * k₁ :=
          fun u hu =>
            let ⟨hp, hl⟩ := substPosTerm_spec D t₂ u hu
            ⟨hp, Nat.le_trans hl (Nat.mul_le_mul_right k₁ ht₂_len)⟩
        have hts₁_len : ts₁.length ≤ m ^ k₀ :=
          Nat.le_trans (substPosTerm_length_le D t₁) (Nat.pow_le_pow_right D.m_pos ht₁_len)
        have hts₂_len : ts₂.length ≤ m ^ k₀ :=
          Nat.le_trans (substPosTerm_length_le D t₂) (Nat.pow_le_pow_right D.m_pos ht₂_len)
        have hG₁_neg : ∀ v ∈ negVarsOfDNF G₁, v ∈ negVarsOfDNF F := by
          intro v hv
          rcases hG₁sub [⟨v, false⟩] (mem_negVarsOfDNF_iff.mp hv) with heq | hF
          · rw [← heq] at ht₁_pos; simp [termIsPos] at ht₁_pos
          · exact mem_negVarsOfDNF_iff.mpr hF
        have hG₂_neg : ∀ v ∈ negVarsOfDNF G₂, v ∈ negVarsOfDNF F := by
          intro v hv
          rcases hG₂sub [⟨v, false⟩] (mem_negVarsOfDNF_iff.mp hv) with heq | hF
          · rw [← heq] at ht₂_pos; simp [termIsPos] at ht₂_pos
          · exact mem_negVarsOfDNF_iff.mpr hF
        let r1 := substWeakenWithPrefix hk₀ hk₁ D hs_k hs_nw' ts₁ hts₁_spec
          (fun s hs _ => by
            rcases hG₁sub s hs with rfl | hsF
            · exact Or.inl (fun _ hu => hu)
            · exact Or.inr hsF)
          hG₁_neg ch hch (hbound1 ts₁ hts₁_spec hts₁_len) b hG₁
        let iL₁ := findDerivedIdx r1.builder (ts₁ ++ F')
        have hiL₁ : r1.builder.derived[iL₁]? = some (ts₁ ++ F') :=
          findDerivedIdx_spec r1.builder r1.prop
        let r2 := substWeakenWithPrefix hk₀ hk₁ D hs_k hs_nw' ts₂ hts₂_spec
          (fun s hs _ => by
            rcases hG₂sub s hs with rfl | hsF
            · exact Or.inl (fun _ hu => hu)
            · exact Or.inr hsF)
          hG₂_neg ch hch (hbound1 ts₂ hts₂_spec hts₂_len) r1.builder
          (fun chG hchG => let ⟨idx, hidx⟩ := hG₂ chG hchG; ⟨idx, r1.liftIdx hidx⟩)
        let iL₂ := findDerivedIdx r2.builder (ts₂ ++ F')
        have hiL₂ : r2.builder.derived[iL₂]? = some (ts₂ ++ F') :=
          findDerivedIdx_spec r2.builder r2.prop
        let r12 := r1.chain r2
        have hstep_le : 1 + 1 + ts₁.length * (ts₂.length + 1) ≤ m ^ (2 * k₀) + m ^ k₀ + 2 := by
          have hmul : ts₁.length * ts₂.length ≤ m ^ (2 * k₀) := by
            calc ts₁.length * ts₂.length ≤ m ^ k₀ * m ^ k₀ := Nat.mul_le_mul hts₁_len hts₂_len
              _ = m ^ (k₀ + k₀) := (Nat.pow_add m k₀ k₀).symm
              _ = m ^ (2 * k₀) := by congr 1; omega
          rw [Nat.mul_add, Nat.mul_one]
          omega
        let r3 := substAndIntroOuter (L_rem := m ^ k₀) ts₂ F' hts₂_spec hts₂_len
          hF'_k hF'_nn hF'_nw iL₂ hbound2 ts₁ hts₁_spec hts₁_len
          (fun u₁ hu₁ u₂ hu₂ =>
            let ⟨w, hw, hsub⟩ := substPosTerm_union_of_sub D t₁ t₂ u₁ u₂ hu₁ hu₂ t htl
            ⟨w, List.mem_append_left _ (List.mem_flatMap.mpr
              ⟨t, List.mem_filter.mpr ⟨htF, ht_pos⟩, hw⟩), hsub⟩)
          r12.builder iL₁ hiL₂ (r2.liftIdx hiL₁)
        exact (r12.chain r3).relax hstep_le
      · have hsubG₁ : ∀ s ∈ G₁, ∃ s' ∈ F, ∀ l ∈ s', l ∈ s := by
          rcases noCompoundNegDNF_iff.mp hG₂_nn t₂ ht₂G₂ with hp | ⟨v, rfl⟩
          · exact False.elim (ht₂_pos hp)
          · intro s hs
            rcases hG₁sub s hs with rfl | hsF
            · refine ⟨t, htF, fun l hl => ?_⟩
              rcases htl l hl with h1 | h2
              · exact h1
              · have heq := List.mem_singleton.mp h2
                have hpos := termIsPos_iff.mp ht_pos l hl
                rw [heq] at hpos; cases hpos
            · exact ⟨s, hsF, fun _ h => h⟩
        exact (substSimWeaken hk₀ hk₁ D hs_k hs_nn hs_nw' hsubG₁ ch hch hF'_sz b hG₁).relax
          (by omega)
    · have hsubG₂ : ∀ s ∈ G₂, ∃ s' ∈ F, ∀ l ∈ s', l ∈ s := by
        rcases noCompoundNegDNF_iff.mp hG₁_nn t₁ ht₁G₁ with hp | ⟨v, rfl⟩
        · exact False.elim (ht₁_pos hp)
        · intro s hs
          rcases hG₂sub s hs with rfl | hsF
          · refine ⟨t, htF, fun l hl => ?_⟩
            rcases htl l hl with h1 | h2
            · have heq := List.mem_singleton.mp h1
              have hpos := termIsPos_iff.mp ht_pos l hl
              rw [heq] at hpos; cases hpos
            · exact h2
          · exact ⟨s, hsF, fun _ h => h⟩
      exact (substSimWeaken hk₀ hk₁ D hs_k hs_nn hs_nw' hsubG₂ ch hch hF'_sz b hG₂).relax
        (by omega)
  · cases ht_eq : t with
    | nil => exact False.elim (ht_pos (by simp [ht_eq, termIsPos]))
    | cons lt₀ rest₀ =>
        cases rest₀ with
        | cons _ _ =>
            exact False.elim (by
              rcases noCompoundNegDNF_iff.mp hs_nn _ (ht_eq ▸ htF) with hp | ⟨v, hv⟩
              · exact ht_pos (ht_eq.symm ▸ hp)
              · simp at hv)
        | nil =>
            if hv₁ : lt₀ ∈ t₁ then
              have hsubG₁ : ∀ s ∈ G₁, ∃ s' ∈ F, ∀ l ∈ s', l ∈ s := by
                rcases noCompoundNegDNF_iff.mp hs_nn _ (ht_eq ▸ htF) with hp | ⟨v, hv⟩
                · exact False.elim (ht_pos (ht_eq.symm ▸ hp))
                · have hlt₀ : lt₀ = ⟨v, false⟩ := (List.cons.inj hv).1
                  have ht₁_eq : t₁ = [⟨v, false⟩] := by
                    rcases noCompoundNegDNF_iff.mp hG₁_nn t₁ ht₁G₁ with hp₁ | ⟨w, rfl⟩
                    · have := termIsPos_iff.mp hp₁ lt₀ hv₁
                      rw [hlt₀] at this; cases this
                    · have := List.mem_singleton.mp hv₁
                      rw [hlt₀] at this; rw [this]
                  intro s hs
                  rcases hG₁sub s hs with rfl | hsF
                  · exact ⟨[lt₀], ht_eq ▸ htF, by rw [ht₁_eq, hlt₀]; exact fun _ h => h⟩
                  · exact ⟨s, hsF, fun _ h => h⟩
              exact (substSimWeaken hk₀ hk₁ D hs_k hs_nn hs_nw' hsubG₁ ch hch hF'_sz b hG₁).relax
                (by omega)
            else
              have hsubG₂ : ∀ s ∈ G₂, ∃ s' ∈ F, ∀ l ∈ s', l ∈ s := by
                rcases noCompoundNegDNF_iff.mp hs_nn _ (ht_eq ▸ htF) with hp | ⟨v, hv⟩
                · exact False.elim (ht_pos (ht_eq.symm ▸ hp))
                · have hlt₀ : lt₀ = ⟨v, false⟩ := (List.cons.inj hv).1
                  have hv₂ : lt₀ ∈ t₂ :=
                    (htl lt₀ (ht_eq.symm ▸ List.mem_cons_self)).resolve_left hv₁
                  have ht₂_eq : t₂ = [⟨v, false⟩] := by
                    rcases noCompoundNegDNF_iff.mp hG₂_nn t₂ ht₂G₂ with hp₂ | ⟨w, rfl⟩
                    · have := termIsPos_iff.mp hp₂ lt₀ hv₂
                      rw [hlt₀] at this; cases this
                    · have := List.mem_singleton.mp hv₂
                      rw [hlt₀] at this; rw [this]
                  intro s hs
                  rcases hG₂sub s hs with rfl | hsF
                  · exact ⟨[lt₀], ht_eq ▸ htF, by rw [ht₂_eq, hlt₀]; exact fun _ h => h⟩
                  · exact ⟨s, hsF, fun _ h => h⟩
              exact (substSimWeaken hk₀ hk₁ D hs_k hs_nn hs_nw' hsubG₂ ch hch hF'_sz b hG₂).relax
                (by omega)

/-- Helper: simulate the `cut` rule when the cut term `t` is positive (`termIsPos t = true`). -/
private theorem substSimCutPos {n N k₀ k₁ m W_neg M : Nat} {cnf' : CNF N}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (D : PosDNFSubst n N k₁ m)
    {G₁ G₂ F : ResKDNF n} {t : ResKTerm n}
    (hs_k : isKDNF k₀ F = true) (hs_nw' : negWidthDNF F * k₁ ≤ W_neg)
    (ht_len : t.length ≤ k₀) (ht_pos : termIsPos t = true)
    (hG₁sub : ∀ s ∈ G₁, s = t ∨ s ∈ F)
    (hG₂sub : ∀ s ∈ G₂, (∃ l ∈ t, s = [negLit l]) ∨ s ∈ F)
    (ch : List (Fin n × ResKTerm N)) (hch : ch ∈ allChoices D (negVarsOfDNF F))
    (hbound1 : ∀ rem : ResKDNF N,
      (∀ u ∈ rem, termIsPos u = true ∧ u.length ≤ k₀ * k₁) →
      rem.length ≤ m ^ k₀ → dnfSize (rem ++ substDNFAt D F ch) ≤ M)
    (b : ResKBuilder (k₀ * k₁) cnf')
    (hG₁ : ∀ chG ∈ allChoices D (negVarsOfDNF G₁),
      ∃ idx : Nat, b.derived[idx]? = some (substDNFAt D G₁ chG))
    (hG₂ : ∀ chG ∈ allChoices D (negVarsOfDNF G₂),
      ∃ idx : Nat, b.derived[idx]? = some (substDNFAt D G₂ chG)) :
    Nonempty (ResKBoundedExt b W_neg (m ^ k₀ + 1) M
      (fun b' => ∃ idx : Nat, b'.derived[idx]? = some (substDNFAt D F ch))) := by
  refine ⟨?_⟩
  let F' := substDNFAt D F ch
  obtain ⟨hF'_k, hF'_nn, hF'_nw0⟩ := (segerlind_cor6_substDNFSet_spec hk₀ hk₁ D hs_k).2 ch hch
  have hF'_nw : negWidthDNF F' ≤ W_neg := Nat.le_trans hF'_nw0 hs_nw'
  let ts := substPosTerm D t
  have hts_spec : ∀ u ∈ ts, termIsPos u = true ∧ u.length ≤ k₀ * k₁ :=
    fun u hu =>
      let ⟨hp, hl⟩ := substPosTerm_spec D t u hu
      ⟨hp, Nat.le_trans hl (Nat.mul_le_mul_right k₁ ht_len)⟩
  have hts_len : ts.length ≤ m ^ k₀ :=
    Nat.le_trans (substPosTerm_length_le D t) (Nat.pow_le_pow_right D.m_pos ht_len)
  have hG₁_neg : ∀ v ∈ negVarsOfDNF G₁, v ∈ negVarsOfDNF F := by
    intro v hv
    rcases hG₁sub [⟨v, false⟩] (mem_negVarsOfDNF_iff.mp hv) with heq | hF
    · rw [← heq] at ht_pos; simp [termIsPos] at ht_pos
    · exact mem_negVarsOfDNF_iff.mpr hF
  let r1 := substWeakenWithPrefix hk₀ hk₁ D hs_k hs_nw' ts hts_spec
    (fun s hs _ => by
      rcases hG₁sub s hs with rfl | hsF
      · exact Or.inl (fun _ hu => hu)
      · exact Or.inr hsF)
    hG₁_neg ch hch (hbound1 ts hts_spec hts_len) b hG₁
  let iCur := findDerivedIdx r1.builder (ts ++ F')
  have hiCur : r1.builder.derived[iCur]? = some (ts ++ F') :=
    findDerivedIdx_spec r1.builder r1.prop
  have hpart : ∀ u ∈ ts, ∃ (j : Nat) (G₂' : ResKDNF N), r1.builder.derived[j]? = some G₂' ∧
      ∀ s ∈ G₂', (∃ l ∈ u, s = [negLit l]) ∨ s ∈ F' := by
    intro u hu
    let f₂ : Fin n → ResKTerm N := fun v =>
      if v ∈ negVarsOfDNF F then choiceFn D ch v
      else match (D.dnf v).find? (fun T => T.all fun lt => decide (lt ∈ u)) with
        | some T => T
        | none => (D.dnf v).head (D.nonempty v)
    have hf₂_mem : ∀ v, f₂ v ∈ D.dnf v := by
      intro v; dsimp only [f₂]
      split_ifs
      · exact choiceFn_mem D hch v
      · cases hfd : (D.dnf v).find? (fun T => T.all fun lt => decide (lt ∈ u)) with
        | some T => exact List.mem_of_find?_eq_some hfd
        | none => exact List.head_mem (D.nonempty v)
    let chG₂ := mkChoice f₂ (negVarsOfDNF G₂)
    have hchG₂ : chG₂ ∈ allChoices D (negVarsOfDNF G₂) :=
      mkChoice_mem_allChoices D f₂ _ (fun v _ => hf₂_mem v)
    obtain ⟨j, hj⟩ := hG₂ chG₂ hchG₂
    refine ⟨j, substDNFAt D G₂ chG₂, r1.liftIdx hj, fun s hs => ?_⟩
    rcases List.mem_append.mp hs with hsPos | hsNeg
    · obtain ⟨t', ht'Filt, hsT⟩ := List.mem_flatMap.mp hsPos
      obtain ⟨ht'G₂, ht'Pos⟩ := List.mem_filter.mp ht'Filt
      rcases hG₂sub t' ht'G₂ with ⟨l, hl, heq⟩ | ht'F
      · have hsign := termIsPos_iff.mp ht_pos l hl
        have hns : (negLit l).sign = false := by
          rcases l with ⟨w, (_ | _)⟩
          · cases hsign
          · rfl
        have ht'sign := termIsPos_iff.mp ht'Pos (negLit l) (heq ▸ List.mem_cons_self)
        rw [hns] at ht'sign; cases ht'sign
      · exact Or.inr (List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨t', List.mem_filter.mpr ⟨ht'F, ht'Pos⟩, hsT⟩))
    · obtain ⟨p, hp, hm⟩ := List.mem_flatMap.mp hsNeg
      obtain ⟨v, hvG₂, rfl⟩ := List.mem_map.mp hp
      obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hm
      by_cases hvF : v ∈ negVarsOfDNF F
      · have hkeys := (mem_allChoices_spec D (negVarsOfDNF F) ch hch).1
        have hp_ex : ∃ T, (v, T) ∈ ch := by
          have : v ∈ ch.map Prod.fst := hkeys.symm ▸ hvF
          obtain ⟨⟨w, T⟩, hp', hw⟩ := List.mem_map.mp this
          dsimp only at hw; subst hw; exact ⟨T, hp'⟩
        obtain ⟨T, hTch⟩ := hp_ex
        have hfT : f₂ v = T := by
          dsimp only [f₂]; simp only [hvF, ↓reduceIte]
          exact choiceFn_eq_of_mem D (negVarsOfDNF_nodup F) hch hTch
        rw [hfT] at hlt
        exact Or.inr (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨(v, T), hTch, List.mem_map.mpr ⟨lt, hlt, rfl⟩⟩))
      · have hmemG₂ : [⟨v, false⟩] ∈ G₂ := mem_negVarsOfDNF_iff.mp hvG₂
        rcases hG₂sub [⟨v, false⟩] hmemG₂ with ⟨l, hl, heq⟩ | hFmem
        · have hl_eq : l = ⟨v, true⟩ := by
            have := List.cons.inj heq |>.1
            rcases l with ⟨w, (_ | _)⟩ <;> simp [negLit] at this ⊢
            exact this.symm
          have hv_in_t : ⟨v, true⟩ ∈ t := hl_eq ▸ hl
          obtain ⟨Tw, hTw, hTw_u⟩ := mem_substPosTerm_witness D t u hu ⟨v, true⟩ hv_in_t
          have hlit_u : lt ∈ u := by
            dsimp only [f₂] at hlt
            simp only [hvF, ↓reduceIte] at hlt
            cases hfd : (D.dnf v).find? (fun T => T.all fun x => decide (x ∈ u)) with
            | none =>
                exfalso
                exact (List.find?_eq_none.mp hfd) Tw hTw
                  (List.all_eq_true.mpr fun x hx => decide_eq_true (hTw_u x hx))
            | some T₀ =>
                rw [hfd] at hlt
                have hps := List.find?_some hfd
                exact of_decide_eq_true (List.all_eq_true.mp hps lt hlt)
          exact Or.inl ⟨lt, hlit_u, rfl⟩
        · exact False.elim (hvF (mem_negVarsOfDNF_iff.mpr hFmem))
  let r2 := substCutPosLoop (L_rem := m ^ k₀) F' hF'_k hF'_nn hF'_nw hbound1
    ts hts_spec hts_len r1.builder iCur hiCur hpart
  exact (r1.chain r2).relax (by omega)

/-- Helper: simulate the `cut` rule when the cut term is a singleton negative literal `[⟨v, false⟩]`. -/
private theorem substSimCutNeg {n N k₀ k₁ m W_neg M : Nat} {cnf' : CNF N}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (D : PosDNFSubst n N k₁ m)
    {G₁ G₂ F : ResKDNF n} (v : Fin n)
    (hs_k : isKDNF k₀ F = true) (hs_nw' : negWidthDNF F * k₁ ≤ W_neg)
    (hG₁sub : ∀ s ∈ G₁, s = [⟨v, false⟩] ∨ s ∈ F)
    (hG₂sub : ∀ s ∈ G₂, (∃ l ∈ ([⟨v, false⟩] : ResKTerm n), s = [negLit l]) ∨ s ∈ F)
    (ch : List (Fin n × ResKTerm N)) (hch : ch ∈ allChoices D (negVarsOfDNF F))
    (hbound1 : ∀ rem : ResKDNF N,
      (∀ u ∈ rem, termIsPos u = true ∧ u.length ≤ k₀ * k₁) →
      rem.length ≤ m ^ k₀ → dnfSize (rem ++ substDNFAt D F ch) ≤ M)
    (b : ResKBuilder (k₀ * k₁) cnf')
    (hG₁ : ∀ chG ∈ allChoices D (negVarsOfDNF G₁),
      ∃ idx : Nat, b.derived[idx]? = some (substDNFAt D G₁ chG))
    (hG₂ : ∀ chG ∈ allChoices D (negVarsOfDNF G₂),
      ∃ idx : Nat, b.derived[idx]? = some (substDNFAt D G₂ chG)) :
    Nonempty (ResKBoundedExt b W_neg (m ^ k₀ + 1) M
      (fun b' => ∃ idx : Nat, b'.derived[idx]? = some (substDNFAt D F ch))) := by
  refine ⟨?_⟩
  let F' := substDNFAt D F ch
  obtain ⟨hF'_k, hF'_nn, hF'_nw0⟩ := (segerlind_cor6_substDNFSet_spec hk₀ hk₁ D hs_k).2 ch hch
  have hF'_nw : negWidthDNF F' ≤ W_neg := Nat.le_trans hF'_nw0 hs_nw'
  let ts := D.dnf v
  have hts_spec : ∀ u ∈ ts, termIsPos u = true ∧ u.length ≤ k₀ * k₁ :=
    fun u hu => ⟨D.pos v u hu, Nat.le_trans (D.width_le v u hu) (Nat.le_mul_of_pos_left k₁ hk₀)⟩
  have hts_len : ts.length ≤ m ^ k₀ := by
    calc ts.length ≤ m := D.len_le v
      _ = m ^ 1 := (Nat.pow_one m).symm
      _ ≤ m ^ k₀ := Nat.pow_le_pow_right D.m_pos hk₀
  have hG₂_neg : ∀ w ∈ negVarsOfDNF G₂, w ∈ negVarsOfDNF F := by
    intro w hw
    rcases hG₂sub [⟨w, false⟩] (mem_negVarsOfDNF_iff.mp hw) with ⟨l, hl, heq⟩ | hF
    · have hl_eq := List.mem_singleton.mp hl
      subst hl_eq; simp [negLit] at heq
    · exact mem_negVarsOfDNF_iff.mpr hF
  have hG₂_pos : ∀ s ∈ G₂, termIsPos s = true → (∀ u ∈ substPosTerm D s, u ∈ ts) ∨ s ∈ F := by
    intro s hs _
    rcases hG₂sub s hs with ⟨l, hl, heq⟩ | hsF
    · have hl_eq := List.mem_singleton.mp hl
      subst hl_eq; subst heq
      left; intro u hu
      dsimp only [substPosTerm, negLit] at hu
      obtain ⟨T, hT, hm⟩ := List.mem_flatMap.mp hu
      obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hm
      obtain rfl := List.mem_singleton.mp hU
      simpa using hT
    · exact Or.inr hsF
  let r1 := substWeakenWithPrefix hk₀ hk₁ D hs_k hs_nw' ts hts_spec
    hG₂_pos hG₂_neg ch hch (hbound1 ts hts_spec hts_len) b hG₂
  let iCur := findDerivedIdx r1.builder (ts ++ F')
  have hiCur : r1.builder.derived[iCur]? = some (ts ++ F') :=
    findDerivedIdx_spec r1.builder r1.prop
  have hpart : ∀ T ∈ ts, ∃ (j : Nat) (G₁' : ResKDNF N),
      r1.builder.derived[j]? = some G₁' ∧
      ∀ s ∈ G₁', (∃ l ∈ T, s = [negLit l]) ∨ s ∈ F' := by
    intro T hT
    let f₁ : Fin n → ResKTerm N := fun w =>
      if w ∈ negVarsOfDNF F then choiceFn D ch w
      else if w = v then T else (D.dnf w).head (D.nonempty w)
    have hf₁_mem : ∀ w, f₁ w ∈ D.dnf w := by
      intro w; dsimp only [f₁]
      split_ifs with h1' h2'
      · exact choiceFn_mem D hch w
      · subst h2'; exact hT
      · exact List.head_mem (D.nonempty w)
    let chG₁ := mkChoice f₁ (negVarsOfDNF G₁)
    have hchG₁ : chG₁ ∈ allChoices D (negVarsOfDNF G₁) :=
      mkChoice_mem_allChoices D f₁ _ (fun w _ => hf₁_mem w)
    obtain ⟨j, hj⟩ := hG₁ chG₁ hchG₁
    refine ⟨j, substDNFAt D G₁ chG₁, r1.liftIdx hj, fun s hs => ?_⟩
    rcases List.mem_append.mp hs with hsPos | hsNeg
    · obtain ⟨t', ht'Filt, hsT⟩ := List.mem_flatMap.mp hsPos
      obtain ⟨ht'G₁, ht'Pos⟩ := List.mem_filter.mp ht'Filt
      rcases hG₁sub t' ht'G₁ with rfl | ht'F
      · simp [termIsPos] at ht'Pos
      · exact Or.inr (List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨t', List.mem_filter.mpr ⟨ht'F, ht'Pos⟩, hsT⟩))
    · obtain ⟨p, hp, hm⟩ := List.mem_flatMap.mp hsNeg
      obtain ⟨w, hwG₁, rfl⟩ := List.mem_map.mp hp
      obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hm
      by_cases hwF : w ∈ negVarsOfDNF F
      · have hkeys := (mem_allChoices_spec D (negVarsOfDNF F) ch hch).1
        have hp_ex : ∃ T₀, (w, T₀) ∈ ch := by
          have : w ∈ ch.map Prod.fst := hkeys.symm ▸ hwF
          obtain ⟨⟨w', T₀⟩, hp', hw'⟩ := List.mem_map.mp this
          dsimp only at hw'; subst hw'; exact ⟨T₀, hp'⟩
        obtain ⟨T₀, hT₀ch⟩ := hp_ex
        have hfT₀ : f₁ w = T₀ := by
          dsimp only [f₁]; simp only [hwF, ↓reduceIte]
          exact choiceFn_eq_of_mem D (negVarsOfDNF_nodup F) hch hT₀ch
        rw [hfT₀] at hlt
        exact Or.inr (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨(w, T₀), hT₀ch, List.mem_map.mpr ⟨lt, hlt, rfl⟩⟩))
      · rcases hG₁sub [⟨w, false⟩] (mem_negVarsOfDNF_iff.mp hwG₁) with heq | hFmem
        · have hwv : w = v := congrArg Lit.var (List.cons.inj heq).1
          dsimp only [f₁] at hlt
          simp only [hwF, ↓reduceIte] at hlt
          simp only [hwv, ↓reduceIte] at hlt
          exact Or.inl ⟨lt, hlt, rfl⟩
        · exact False.elim (hwF (mem_negVarsOfDNF_iff.mpr hFmem))
  let r2 := substCutPosLoop (L_rem := m ^ k₀) F' hF'_k hF'_nn hF'_nw hbound1
    ts hts_spec hts_len r1.builder iCur hiCur hpart
  exact (r1.chain r2).relax (by omega)

/-- Helper: simulate one target choice `ch ∈ allChoices D (negVarsOfDNF s.dnf)` for a single
`ResKStep n` in at most `m ^ (2 * k₀) + m ^ k₀ + 2` steps. -/
private theorem substSimSingleChoice {n N k₀ k₁ m w W_neg L_max M : Nat} {cnf : CNF n} {cnf' : CNF N}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (D : PosDNFSubst n N k₁ m)
    (hw_le : w * k₁ ≤ W_neg)
    (hM_def : ((L_max + 2) * m ^ k₀ + w * k₁) * (k₀ * k₁ + 1) + 1 + m ^ k₀ ≤ M)
    {prev : List (ResKDNF n)}
    (hprev_k : ∀ G ∈ prev, isKDNF k₀ G = true)
    (hprev_nn : ∀ G ∈ prev, noCompoundNegDNF G = true)
    {s : ResKStep n}
    (hsv : s.isValid k₀ cnf prev = true)
    (hs_nn : noCompoundNegDNF s.dnf = true)
    (hs_nw : negWidthDNF s.dnf ≤ w)
    (hs_len : s.dnf.length ≤ L_max)
    (ch : List (Fin n × ResKTerm N)) (hch : ch ∈ allChoices D (negVarsOfDNF s.dnf))
    (b : ResKBuilder (k₀ * k₁) cnf')
    (hAx : ∀ c ∈ cnf, ∀ chC ∈ allChoices D (negVarsOfDNF (clauseToDNF c)),
      ∃ idx : Nat, b.derived[idx]? = some (substDNFAt D (clauseToDNF c) chC))
    (hPrev : ∀ G ∈ prev, ∀ chG ∈ allChoices D (negVarsOfDNF G),
      ∃ idx : Nat, b.derived[idx]? = some (substDNFAt D G chG)) :
    Nonempty (ResKBoundedExt b W_neg (m ^ (2 * k₀) + m ^ k₀ + 2) M
      (fun b' => ∃ idx : Nat, b'.derived[idx]? = some (substDNFAt D s.dnf ch))) := by
  have hs_k : isKDNF k₀ s.dnf = true := ResKStep.isKDNF_of_valid hsv
  have hs_nw' : negWidthDNF s.dnf * k₁ ≤ W_neg :=
    Nat.le_trans (Nat.mul_le_mul_right k₁ hs_nw) hw_le
  let F' := substDNFAt D s.dnf ch
  obtain ⟨hF'_k, _, _⟩ := (segerlind_cor6_substDNFSet_spec hk₀ hk₁ D hs_k).2 ch hch
  have hF'_len : F'.length ≤ L_max * m ^ k₀ + w * k₁ := by
    dsimp only [F', substDNFAt]
    rw [List.length_append]
    have h1 := Nat.le_trans (substPosDNF_length_le D hs_k) (Nat.mul_le_mul_right _ hs_len)
    have h2 := Nat.le_trans (choiceNegDNF_spec D hch).2 (Nat.mul_le_mul_right k₁ hs_nw)
    exact Nat.add_le_add h1 h2
  have hbound2 : ∀ r₁ r₂ : ResKDNF N,
      (∀ u ∈ r₁, termIsPos u = true ∧ u.length ≤ k₀ * k₁) →
      (∀ u ∈ r₂, termIsPos u = true ∧ u.length ≤ k₀ * k₁) →
      r₁.length ≤ m ^ k₀ → r₂.length ≤ m ^ k₀ →
      dnfSize (r₂ ++ (r₁ ++ F')) ≤ M := by
    intro r₁ r₂ hr₁ hr₂ hl₁ hl₂
    have hterm : ∀ t ∈ r₂ ++ (r₁ ++ F'), t.length ≤ k₀ * k₁ := by
      intro t ht
      rcases List.mem_append.mp ht with h | h
      · exact (hr₂ t h).2
      · rcases List.mem_append.mp h with h1 | h2
        · exact (hr₁ t h1).2
        · exact isKDNF_eq_true_iff.mp hF'_k t h2
    have hds := dnfSize_le_of_term_bounds (r₂ ++ (r₁ ++ F')) (k₀ * k₁) hterm
    have htot : (r₂ ++ (r₁ ++ F')).length ≤ (L_max + 2) * m ^ k₀ + w * k₁ := by
      rw [List.length_append, List.length_append]
      have hexp : (L_max + 2) * m ^ k₀ = L_max * m ^ k₀ + m ^ k₀ + m ^ k₀ := by
        rw [Nat.add_mul]; omega
      omega
    have hmul := Nat.mul_le_mul_right (k₀ * k₁ + 1) htot
    omega
  have hF'_sz : dnfSize F' ≤ M := by
    simpa using hbound2 [] [] (fun _ h => by cases h) (fun _ h => by cases h)
      (Nat.zero_le _) (Nat.zero_le _)
  have hbound1 : ∀ rem : ResKDNF N,
      (∀ u ∈ rem, termIsPos u = true ∧ u.length ≤ k₀ * k₁) →
      rem.length ≤ m ^ k₀ → dnfSize (rem ++ F') ≤ M := fun rem hr hrl => by
    simpa using hbound2 [] rem (fun _ h => by cases h) hr (Nat.zero_le _) hrl
  cases s with
  | axiomClause c =>
      dsimp only [ResKStep.isValid] at hsv
      have hc : c ∈ cnf := of_decide_eq_true ((Bool.and_eq_true _ _).mp hsv).2
      exact ⟨(ResKBoundedExt.nil b (hAx c hc ch hch)).relax (Nat.zero_le _)⟩
  | weaken idx F =>
      dsimp only [ResKStep.isValid] at hsv
      cases hget : prev[idx]? with
      | none => rw [hget] at hsv; cases hsv
      | some G =>
          rw [hget] at hsv
          have hsub : ∀ t ∈ G, ∃ s ∈ F, ∀ l ∈ s, l ∈ t := by
            intro t ht
            obtain ⟨s, hs, hst⟩ := List.any_eq_true.mp
              (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp hsv).2 t ht)
            exact ⟨s, hs, termSubBool_eq_true_iff.mp hst⟩
          exact ⟨(substSimWeaken hk₀ hk₁ D hs_k hs_nn hs_nw' hsub ch hch hF'_sz b
            (hPrev G (List.mem_of_getElem? hget))).relax (by omega)⟩
  | andIntro i₁ i₂ t₁ t₂ t F =>
      dsimp only [ResKStep.isValid] at hsv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hsv; cases hsv
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hsv; cases hsv
          | some G₂ =>
              rw [h1, h2] at hsv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true] at hsv
              obtain ⟨⟨⟨⟨⟨⟨_, ht₁G₁⟩, ht₂G₂⟩, htF⟩, htl⟩, hG₁sub⟩, hG₂sub⟩ := hsv
              exact substSimAndIntro hk₀ hk₁ D hs_k hs_nn hs_nw'
                (hprev_k G₁ (List.mem_of_getElem? h1)) (hprev_k G₂ (List.mem_of_getElem? h2))
                (hprev_nn G₁ (List.mem_of_getElem? h1)) (hprev_nn G₂ (List.mem_of_getElem? h2))
                ht₁G₁ ht₂G₂ htF htl hG₁sub hG₂sub ch hch hbound2 b
                (hPrev G₁ (List.mem_of_getElem? h1)) (hPrev G₂ (List.mem_of_getElem? h2))
  | cut i₁ i₂ t F =>
      dsimp only [ResKStep.isValid] at hsv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hsv; cases hsv
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hsv; cases hsv
          | some G₂ =>
              rw [h1, h2] at hsv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true, List.any_eq_true] at hsv
              obtain ⟨⟨⟨_, ht_len⟩, hG₁sub⟩, hG₂sub⟩ := hsv
              have hG₁_nn := hprev_nn G₁ (List.mem_of_getElem? h1)
              by_cases ht_in : t ∈ G₁
              · by_cases ht_pos : termIsPos t = true
                · obtain ⟨r⟩ := substSimCutPos hk₀ hk₁ D hs_k hs_nw' ht_len ht_pos hG₁sub hG₂sub
                    ch hch hbound1 b (hPrev G₁ (List.mem_of_getElem? h1))
                    (hPrev G₂ (List.mem_of_getElem? h2))
                  exact ⟨r.relax (by omega)⟩
                · cases ht_eq : t with
                  | nil => exact False.elim (ht_pos (by simp [ht_eq, termIsPos]))
                  | cons lt₀ rest₀ =>
                      cases rest₀ with
                      | cons _ _ =>
                          exact False.elim (by
                            rcases noCompoundNegDNF_iff.mp hG₁_nn _ (ht_eq ▸ ht_in) with hp | ⟨v, hv⟩
                            · exact ht_pos (ht_eq.symm ▸ hp)
                            · simp at hv)
                      | nil =>
                          cases hlt₀_sg : lt₀.sign with
                          | true =>
                              exact False.elim (ht_pos (by simp [ht_eq, termIsPos, hlt₀_sg]))
                          | false =>
                              have ht_v : t = [⟨lt₀.var, false⟩] := by
                                rw [ht_eq]; rcases lt₀ with ⟨w, sg⟩; cases hlt₀_sg; rfl
                              obtain ⟨r⟩ := substSimCutNeg hk₀ hk₁ D lt₀.var hs_k hs_nw'
                                (ht_v ▸ hG₁sub) (ht_v ▸ hG₂sub) ch hch hbound1 b
                                (hPrev G₁ (List.mem_of_getElem? h1))
                                (hPrev G₂ (List.mem_of_getElem? h2))
                              exact ⟨r.relax (by omega)⟩
              · have hsubG₁ : ∀ s ∈ G₁, ∃ s' ∈ F, ∀ l ∈ s', l ∈ s := fun s hs => by
                  rcases hG₁sub s hs with rfl | hsF
                  · exact False.elim (ht_in hs)
                  · exact ⟨s, hsF, fun _ h => h⟩
                exact ⟨(substSimWeaken hk₀ hk₁ D hs_k hs_nn hs_nw' hsubG₁ ch hch hF'_sz b
                  (hPrev G₁ (List.mem_of_getElem? h1))).relax (by omega)⟩

/-- Helper: simulate all choice tables `chs ⊆ allChoices D (negVarsOfDNF s.dnf)` for one step `s`. -/
private theorem substSimChoiceList {n N k₀ k₁ m w W_neg L_max M : Nat} {cnf : CNF n} {cnf' : CNF N}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (D : PosDNFSubst n N k₁ m)
    (hw_le : w * k₁ ≤ W_neg)
    (hM_def : ((L_max + 2) * m ^ k₀ + w * k₁) * (k₀ * k₁ + 1) + 1 + m ^ k₀ ≤ M)
    {prev : List (ResKDNF n)}
    (hprev_k : ∀ G ∈ prev, isKDNF k₀ G = true)
    (hprev_nn : ∀ G ∈ prev, noCompoundNegDNF G = true)
    {s : ResKStep n}
    (hsv : s.isValid k₀ cnf prev = true)
    (hs_nn : noCompoundNegDNF s.dnf = true)
    (hs_nw : negWidthDNF s.dnf ≤ w)
    (hs_len : s.dnf.length ≤ L_max) :
    ∀ (chs : List (List (Fin n × ResKTerm N))),
      (∀ ch ∈ chs, ch ∈ allChoices D (negVarsOfDNF s.dnf)) →
      ∀ (b : ResKBuilder (k₀ * k₁) cnf'),
        (∀ c ∈ cnf, ∀ chC ∈ allChoices D (negVarsOfDNF (clauseToDNF c)),
          ∃ idx : Nat, b.derived[idx]? = some (substDNFAt D (clauseToDNF c) chC)) →
        (∀ G ∈ prev, ∀ chG ∈ allChoices D (negVarsOfDNF G),
          ∃ idx : Nat, b.derived[idx]? = some (substDNFAt D G chG)) →
        Nonempty (ResKBoundedExt b W_neg (chs.length * (m ^ (2 * k₀) + m ^ k₀ + 2)) M
          (fun b' => ∀ ch ∈ chs, ∃ idx : Nat, b'.derived[idx]? = some (substDNFAt D s.dnf ch))) := by
  intro chs
  induction chs with
  | nil =>
      intro _ b _ _
      exact ⟨(ResKBoundedExt.nil b (W_neg := W_neg) (M := M)
        (P := fun b' => ∀ ch ∈ ([] : List (List (Fin n × ResKTerm N))),
          ∃ idx : Nat, b'.derived[idx]? = some (substDNFAt D s.dnf ch))
        (fun _ h => nomatch h)).relax (by simp)⟩
  | cons ch rest ih =>
      intro hchs b hAx hPrev
      obtain ⟨r1⟩ := substSimSingleChoice hk₀ hk₁ D hw_le hM_def hprev_k hprev_nn hsv hs_nn hs_nw hs_len
        ch (hchs ch List.mem_cons_self) b hAx hPrev
      obtain ⟨r2⟩ := ih (fun x hx => hchs x (List.mem_cons_of_mem ch hx)) r1.builder
        (fun c hc chC hchC => let ⟨idx, hidx⟩ := hAx c hc chC hchC; ⟨idx, r1.liftIdx hidx⟩)
        (fun G hG chG hchG => let ⟨idx, hidx⟩ := hPrev G hG chG hchG; ⟨idx, r1.liftIdx hidx⟩)
      exact ⟨{
        builder := r2.builder
        ext := r1.ext ++ r2.ext
        steps_eq := by rw [r2.steps_eq, r1.steps_eq, List.append_assoc]
        ext_len := by
          rw [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
          have h1 := r1.ext_len; have h2 := r2.ext_len; omega
        ext_noNeg := fun x hx => by
          rcases List.mem_append.mp hx with h | h
          · exact r1.ext_noNeg x h
          · exact r2.ext_noNeg x h
        ext_negW := fun x hx => by
          rcases List.mem_append.mp hx with h | h
          · exact r1.ext_negW x h
          · exact r2.ext_negW x h
        ext_lineSz := fun x hx => by
          rcases List.mem_append.mp hx with h | h
          · exact r1.ext_lineSz x h
          · exact r2.ext_lineSz x h
        prop := fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hrest
          · obtain ⟨idx, hidx⟩ := r1.prop
            exact ⟨idx, r2.liftIdx hidx⟩
          · exact r2.prop x hrest }⟩

/-- Helper: simulate a full valid sequence of `ResKStep n`s under `PosDNFSubst D`. -/
private theorem substSimSteps {n N k₀ k₁ m w W_neg L_max M : Nat} {cnf : CNF n} {cnf' : CNF N}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (D : PosDNFSubst n N k₁ m)
    (hw_le : w * k₁ ≤ W_neg)
    (hM_def : ((L_max + 2) * m ^ k₀ + w * k₁) * (k₀ * k₁ + 1) + 1 + m ^ k₀ ≤ M) :
    ∀ (steps : List (ResKStep n)) (prev : List (ResKDNF n)),
      resKStepsValid k₀ cnf prev steps = true →
      (∀ G ∈ prev, isKDNF k₀ G = true) →
      (∀ G ∈ prev, noCompoundNegDNF G = true) →
      (∀ s ∈ steps, noCompoundNegDNF s.dnf = true) →
      (∀ s ∈ steps, negWidthDNF s.dnf ≤ w) →
      (∀ s ∈ steps, s.dnf.length ≤ L_max) →
      ∀ (b : ResKBuilder (k₀ * k₁) cnf'),
        (∀ c ∈ cnf, ∀ chC ∈ allChoices D (negVarsOfDNF (clauseToDNF c)),
          ∃ idx : Nat, b.derived[idx]? = some (substDNFAt D (clauseToDNF c) chC)) →
        (∀ G ∈ prev, ∀ chG ∈ allChoices D (negVarsOfDNF G),
          ∃ idx : Nat, b.derived[idx]? = some (substDNFAt D G chG)) →
        Nonempty (ResKBoundedExt b W_neg (steps.length * (m ^ w * (m ^ (2 * k₀) + m ^ k₀ + 2))) M
          (fun b' => ∀ G ∈ prev ++ steps.map ResKStep.dnf,
            ∀ chG ∈ allChoices D (negVarsOfDNF G),
              ∃ idx : Nat, b'.derived[idx]? = some (substDNFAt D G chG))) := by
  intro steps
  induction steps with
  | nil =>
      intro prev _ _ _ _ _ _ b _ hPrev
      exact ⟨(ResKBoundedExt.nil b (W_neg := W_neg) (M := M)
        (P := fun b' => ∀ G ∈ prev ++ ([] : List (ResKStep n)).map ResKStep.dnf,
          ∀ chG ∈ allChoices D (negVarsOfDNF G),
            ∃ idx : Nat, b'.derived[idx]? = some (substDNFAt D G chG))
        (by simpa using hPrev)).relax (by simp)⟩
  | cons s ss ih =>
      intro prev hv hprev_k hprev_nn hnn hnw hlen b hAx hPrev
      have hv' : s.isValid k₀ cnf prev = true ∧ resKStepsValid k₀ cnf (prev ++ [s.dnf]) ss = true :=
        (Bool.and_eq_true _ _).mp hv
      have hs_nn := hnn s List.mem_cons_self
      have hs_nw := hnw s List.mem_cons_self
      have hs_len := hlen s List.mem_cons_self
      have hs_k : isKDNF k₀ s.dnf = true := ResKStep.isKDNF_of_valid hv'.1
      let chs := allChoices D (negVarsOfDNF s.dnf)
      have hchs_len : chs.length ≤ m ^ w :=
        Nat.le_trans (allChoices_length_le D (negVarsOfDNF s.dnf))
          (Nat.pow_le_pow_right D.m_pos hs_nw)
      obtain ⟨r1_raw⟩ := substSimChoiceList hk₀ hk₁ D hw_le hM_def hprev_k hprev_nn hv'.1
        hs_nn hs_nw hs_len chs (fun _ h => h) b hAx hPrev
      let r1 := r1_raw.relax (Nat.mul_le_mul_right _ hchs_len)
      have hprev'_k : ∀ G ∈ prev ++ [s.dnf], isKDNF k₀ G = true := fun G hG => by
        rcases List.mem_append.mp hG with h | h
        · exact hprev_k G h
        · obtain rfl := List.mem_singleton.mp h; exact hs_k
      have hprev'_nn : ∀ G ∈ prev ++ [s.dnf], noCompoundNegDNF G = true := fun G hG => by
        rcases List.mem_append.mp hG with h | h
        · exact hprev_nn G h
        · obtain rfl := List.mem_singleton.mp h; exact hs_nn
      have hPrev' : ∀ G ∈ prev ++ [s.dnf], ∀ chG ∈ allChoices D (negVarsOfDNF G),
          ∃ idx : Nat, r1.builder.derived[idx]? = some (substDNFAt D G chG) := fun G hG chG hchG => by
        rcases List.mem_append.mp hG with h | h
        · obtain ⟨idx, hidx⟩ := hPrev G h chG hchG
          exact ⟨idx, r1.liftIdx hidx⟩
        · obtain rfl := List.mem_singleton.mp h
          exact r1.prop chG hchG
      obtain ⟨r2⟩ := ih (prev ++ [s.dnf]) hv'.2 hprev'_k hprev'_nn
        (fun x hx => hnn x (List.mem_cons_of_mem s hx))
        (fun x hx => hnw x (List.mem_cons_of_mem s hx))
        (fun x hx => hlen x (List.mem_cons_of_mem s hx))
        r1.builder
        (fun c hc chC hchC => let ⟨idx, hidx⟩ := hAx c hc chC hchC; ⟨idx, r1.liftIdx hidx⟩)
        hPrev'
      have hstep_eq : m ^ w * (m ^ (2 * k₀) + m ^ k₀ + 2) +
          ss.length * (m ^ w * (m ^ (2 * k₀) + m ^ k₀ + 2)) =
          (s :: ss).length * (m ^ w * (m ^ (2 * k₀) + m ^ k₀ + 2)) := by
        rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      exact ⟨{
        builder := r2.builder
        ext := r1.ext ++ r2.ext
        steps_eq := by rw [r2.steps_eq, r1.steps_eq, List.append_assoc]
        ext_len := by
          rw [List.length_append, ← hstep_eq]
          exact Nat.add_le_add r1.ext_len r2.ext_len
        ext_noNeg := fun x hx => by
          rcases List.mem_append.mp hx with h | h
          · exact r1.ext_noNeg x h
          · exact r2.ext_noNeg x h
        ext_negW := fun x hx => by
          rcases List.mem_append.mp hx with h | h
          · exact r1.ext_negW x h
          · exact r2.ext_negW x h
        ext_lineSz := fun x hx => by
          rcases List.mem_append.mp hx with h | h
          · exact r1.ext_lineSz x h
          · exact r2.ext_lineSz x h
        prop := by
          have happ : prev ++ (s :: ss).map ResKStep.dnf =
              (prev ++ [s.dnf]) ++ ss.map ResKStep.dnf := by simp [List.append_assoc]
          rw [happ]; exact r2.prop }⟩

/-- **Segerlind Lemma 8 (Appendix A — Substitution into No-Compound-Negation `Res(k)`):**
Given a `Res(k₀)` refutation `π` of `cnf` with `NoCompoundNeg π` and `NegWidthLe w π`
(`1 ≤ k₀`, `1 ≤ k₁`), a positive `k₁`-DNF substitution `D : PosDNFSubst n N k₁ m`, and a
pre-derivation `b₀ : ResKBuilder (k₀ * k₁) cnf'` deriving every `G ∈ substDNFSet D (clauseToDNF c)`
for every `c ∈ cnf` (with `noCompoundNegDNF` and `negWidthDNF ≤ W_neg`, `w * k₁ ≤ W_neg`),
there exists a `Res(k₀ * k₁)` refutation `π'` of `cnf'` satisfying:
1. `NoCompoundNeg π'` and `NegWidthLe W_neg π'`,
2. `π'.lineCount ≤ b₀.steps.length + π.lineCount * (m ^ w * (m ^ (2 * k₀) + m ^ k₀ + 2)) + 1`,
3. explicit polynomial/quasipolynomial `symbolSize` bound in `(b₀, π.symbolSize, m ^ (w + 3 * k₀))`. -/
theorem segerlind_lemma8_subst_resK {n N k₀ k₁ m w W_neg : Nat} {cnf : CNF n} {cnf' : CNF N}
    (hk₀ : 1 ≤ k₀) (hk₁ : 1 ≤ k₁) (D : PosDNFSubst n N k₁ m)
    (hw_le : w * k₁ ≤ W_neg)
    (π : ResKProof k₀ cnf) (hnn : NoCompoundNeg π) (hnw : NegWidthLe w π)
    (b₀ : ResKBuilder (k₀ * k₁) cnf')
    (hb₀_nn : ∀ s ∈ b₀.steps, noCompoundNegDNF s.dnf = true)
    (hb₀_nw : ∀ s ∈ b₀.steps, negWidthDNF s.dnf ≤ W_neg)
    (hAx : ∀ c ∈ cnf, ∀ ch ∈ allChoices D (negVarsOfDNF (clauseToDNF c)),
      ∃ idx : Nat, b₀.derived[idx]? = some (substDNFAt D (clauseToDNF c) ch)) :
    ∃ π' : ResKProof (k₀ * k₁) cnf',
      NoCompoundNeg π' ∧
      NegWidthLe W_neg π' ∧
      π'.lineCount ≤ b₀.steps.length + π.lineCount * (m ^ w * (m ^ (2 * k₀) + m ^ k₀ + 2)) + 1 ∧
      π'.symbolSize ≤
        resKStepsSymbolSize b₀.steps +
        π.lineCount * (m ^ w * (m ^ (2 * k₀) + m ^ k₀ + 2)) *
          (((π.symbolSize + 2) * m ^ k₀ + w * k₁) * (k₀ * k₁ + 1) + 1 + m ^ k₀) + 2 := by
  let L_max := π.symbolSize
  let M := ((L_max + 2) * m ^ k₀ + w * k₁) * (k₀ * k₁ + 1) + 1 + m ^ k₀
  have hlen_all : ∀ s ∈ π.steps, s.dnf.length ≤ L_max := fun s hs => by
    have h1 := length_lt_dnfSize s.dnf
    have h2 := dnfSize_le_resKStepsSymbolSize hs
    dsimp only [L_max, ResKProof.symbolSize]
    omega
  obtain ⟨rAll⟩ := substSimSteps (L_max := L_max) (M := M) hk₀ hk₁ D hw_le (Nat.le_refl M)
    π.steps [] π.valid (fun _ h => by cases h) (fun _ h => by cases h) hnn hnw hlen_all
    b₀ hAx (fun _ h => by cases h)
  have hnil_in : ([] : ResKDNF n) ∈ [] ++ π.steps.map ResKStep.dnf := by
    rw [List.nil_append]
    have hlast_mem : π.steps.getLast π.nonempty ∈ π.steps := List.getLast_mem π.nonempty
    exact List.mem_map.mpr ⟨π.steps.getLast π.nonempty, hlast_mem, π.last_nil⟩
  have hch_nil : ([] : List (Fin n × ResKTerm N)) ∈ allChoices D (negVarsOfDNF ([] : ResKDNF n)) :=
    List.mem_cons_self
  have hsubst_nil : substDNFAt D ([] : ResKDNF n) [] = [] := rfl
  have hex_nil : ∃ idx : Nat, rAll.builder.derived[idx]? = some ([] : ResKDNF N) := by
    simpa [hsubst_nil] using rAll.prop [] hnil_in [] hch_nil
  let iNil := findDerivedIdx rAll.builder []
  have hiNil : rAll.builder.derived[iNil]? = some [] := findDerivedIdx_spec rAll.builder hex_nil
  let stEnd : ResKStep N := .weaken iNil []
  have hsvEnd : stEnd.isValid (k₀ * k₁) cnf' rAll.builder.derived = true := by
    dsimp only [stEnd, ResKStep.isValid]; rw [hiNil]; rfl
  let pEnd := rAll.builder.push stEnd hsvEnd
  have hne : pEnd.1.1.steps ≠ [] := by
    rw [pEnd.2.1]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hlast : (pEnd.1.1.steps.getLast hne).dnf = [] := by
    rw [List.getLast_eq_getElem]
    simp only [pEnd.2.1, List.length_append, List.length_singleton, Nat.add_sub_cancel]
    rw [List.getElem_append_right (by omega)]
    simp [stEnd, ResKStep.dnf]
  let π' : ResKProof (k₀ * k₁) cnf' := pEnd.1.1.toProof hne hlast
  refine ⟨π', ?_, ?_, ?_, ?_⟩
  · intro s hs
    change s ∈ pEnd.1.1.steps at hs
    rw [pEnd.2.1, rAll.steps_eq] at hs
    rcases List.mem_append.mp hs with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · exact hb₀_nn s h1a
      · exact rAll.ext_noNeg s h1b
    · obtain rfl := List.mem_singleton.mp h2; rfl
  · intro s hs
    change s ∈ pEnd.1.1.steps at hs
    rw [pEnd.2.1, rAll.steps_eq] at hs
    rcases List.mem_append.mp hs with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · exact hb₀_nw s h1a
      · exact rAll.ext_negW s h1b
    · obtain rfl := List.mem_singleton.mp h2; exact Nat.zero_le W_neg
  · dsimp only [π', ResKProof.lineCount, ResKBuilder.toProof]
    rw [pEnd.2.1, rAll.steps_eq, List.length_append, List.length_append, List.length_singleton]
    have h1 := rAll.ext_len
    omega
  · dsimp only [π', ResKProof.symbolSize, ResKBuilder.toProof]
    rw [pEnd.2.1, rAll.steps_eq, ResKCoreAndHierarchy.resKStepsSymbolSize_append,
      ResKCoreAndHierarchy.resKStepsSymbolSize_append]
    have hsym_end : resKStepsSymbolSize [stEnd] = 1 := rfl
    have hsym_ext : resKStepsSymbolSize rAll.ext ≤
        π.lineCount * (m ^ w * (m ^ (2 * k₀) + m ^ k₀ + 2)) * M :=
      Nat.le_trans (resKStepsSymbolSize_le_mul rAll.ext M rAll.ext_lineSz)
        (Nat.mul_le_mul_right M rAll.ext_len)
    rw [hsym_end]
    dsimp only [M, L_max, ResKProof.symbolSize] at hsym_ext
    omega

/-! ### Disjunctive Blow-Up `F^m` (`orifyCNF`) & Segerlind Corollary 9 -/

/-- Variable index `(v, j) ↦ v * m + j` for the `m`-copy disjunctive blow-up `F^m`. -/
def orifyVar (n m : Nat) (v : Fin n) (j : Fin m) : Fin (n * m) :=
  ⟨v.val * m + j.val, by
    have h1 : v.val * m + j.val < (v.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right m v.isLt)⟩

/-- Positive `1`-DNF substitution replacing each variable `v : Fin n` with `⋁_{j < m} y_{v, j}`. -/
def orifySubst (n m : Nat) (hm : 1 ≤ m) : PosDNFSubst n (n * m) 1 m where
  dnf v := (List.finRange m).map fun j => [⟨orifyVar n m v j, true⟩]
  m_pos := hm
  nonempty v := by
    intro h
    have hlen := congrArg List.length h
    rw [List.length_map, List.length_finRange, List.length_nil] at hlen
    omega
  len_le v := by rw [List.length_map, List.length_finRange]
  pos v T hT := by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hT; rfl
  width_le v T hT := by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hT; exact Nat.le_refl 1

/-- Convert a `1`-DNF consisting of singleton terms back to a `Clause`. -/
def singletonDNFToClause {N : Nat} (F : ResKDNF N) : Clause N :=
  F.filterMap fun t => match t with | [l] => some l | _ => none

/-- `clauseToDNF (singletonDNFToClause F) = F` whenever every term in `F` has length `1`. -/
theorem clauseToDNF_singletonDNFToClause {N : Nat} :
    ∀ (F : ResKDNF N), (∀ t ∈ F, t.length = 1) → clauseToDNF (singletonDNFToClause F) = F
  | [], _ => rfl
  | t :: ts, hall => by
      have ht := hall t List.mem_cons_self
      cases t with
      | nil => simp at ht
      | cons l ls =>
          cases ls with
          | nil =>
              simp only [singletonDNFToClause, List.filterMap_cons, clauseToDNF, List.map_cons]
              congr 1
              exact clauseToDNF_singletonDNFToClause ts (fun s hs => hall s (List.mem_cons_of_mem _ hs))
          | cons _ _ => simp at ht

/-- Clauses of the `m`-copy disjunctive blow-up of a single clause `c`. -/
def orifyClause (n m : Nat) (hm : 1 ≤ m) (c : Clause n) : CNF (n * m) :=
  (substDNFSet (orifySubst n m hm) (clauseToDNF c)).map singletonDNFToClause

/-- The `m`-copy disjunctive blow-up CNF `F^m` (`orifyCNF m cnf`). -/
def orifyCNF {n : Nat} (m : Nat) (hm : 1 ≤ m) (cnf : CNF n) : CNF (n * m) :=
  cnf.flatMap (orifyClause n m hm)

/-- Every `G ∈ substDNFSet (orifySubst n m hm) (clauseToDNF c)` consists of singleton terms
and therefore equals `clauseToDNF c'` for `c' = singletonDNFToClause G ∈ orifyClause n m hm c`. -/
theorem orifySubst_clause_is_axiom {n m : Nat} (hm : 1 ≤ m) {cnf : CNF n} {c : Clause n}
    (hc : c ∈ cnf) {ch : List (Fin n × ResKTerm (n * m))}
    (hch : ch ∈ allChoices (orifySubst n m hm) (negVarsOfDNF (clauseToDNF c))) :
    singletonDNFToClause (substDNFAt (orifySubst n m hm) (clauseToDNF c) ch) ∈ orifyCNF m hm cnf ∧
    clauseToDNF (singletonDNFToClause (substDNFAt (orifySubst n m hm) (clauseToDNF c) ch)) =
      substDNFAt (orifySubst n m hm) (clauseToDNF c) ch := by
  have hmem : singletonDNFToClause (substDNFAt (orifySubst n m hm) (clauseToDNF c) ch) ∈
      orifyCNF m hm cnf :=
    List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr
      ⟨substDNFAt (orifySubst n m hm) (clauseToDNF c) ch, List.mem_map_of_mem hch, rfl⟩⟩
  refine ⟨hmem, clauseToDNF_singletonDNFToClause _ fun t ht => ?_⟩
  rcases List.mem_append.mp ht with hpos | hneg
  · obtain ⟨s, hsFilt, hts⟩ := List.mem_flatMap.mp hpos
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hsFilt).1
    dsimp only [substPosTerm] at hts
    obtain ⟨T, hT, hm'⟩ := List.mem_flatMap.mp hts
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hm'
    obtain rfl := List.mem_singleton.mp hU
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hT
    rfl
  · obtain ⟨w, rfl⟩ := (choiceNegDNF_spec (orifySubst n m hm) hch).1 t hneg
    rfl

/-- Push `axiomClause` steps for all clauses in `axList ⊆ cnf'`. -/
private def pushAxiomClauses {k N : Nat} {cnf' : CNF N} (hk : 1 ≤ k) (W_neg : Nat) :
    ∀ (axList : CNF N), (∀ c ∈ axList, c ∈ cnf') → (∀ c ∈ axList, clauseNegWidth c ≤ W_neg) →
      ∀ (b : ResKBuilder k cnf'),
        { r : ResKBuilder k cnf' × List (ResKStep N) //
          r.1.steps = b.steps ++ r.2 ∧
          r.2.length = axList.length ∧
          (∀ s ∈ r.2, noCompoundNegDNF s.dnf = true) ∧
          (∀ s ∈ r.2, negWidthDNF s.dnf ≤ W_neg) ∧
          resKStepsSymbolSize r.2 ≤ (axList.map (fun c => 2 * c.length + 1)).foldl (· + ·) 0 ∧
          (∀ c ∈ axList, ∃ idx : Nat, r.1.derived[idx]? = some (clauseToDNF c)) }
  | [], _, _, b => by
      refine ⟨(b, []), (List.append_nil _).symm, rfl, (fun _ h => nomatch h),
        (fun _ h => nomatch h), Nat.zero_le _, (fun _ h => nomatch h)⟩
  | c :: cs, hmem, hnw, b => by
      let st : ResKStep N := .axiomClause c
      have hsv : st.isValid k cnf' b.derived = true := by
        simp only [st, ResKStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hk, hmem c List.mem_cons_self⟩
      let p1 := b.push st hsv
      obtain ⟨⟨b2, ext2⟩, hsteps2, hlen2, hnn2, hnw2, hsym2, hder2⟩ :=
        pushAxiomClauses hk W_neg cs (fun x hx => hmem x (List.mem_cons_of_mem c hx))
          (fun x hx => hnw x (List.mem_cons_of_mem c hx)) p1.1.1
      refine ⟨(b2, st :: ext2), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hsteps2, p1.2.1, List.append_assoc]; rfl
      · simp [hlen2]
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact noCompoundNegDNF_of_isKDNF_one (isKDNF_clauseToDNF (Nat.le_refl 1) c)
        · exact hnn2 s hs'
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact hnw c List.mem_cons_self
        · exact hnw2 s hs'
      · simp only [resKStepsSymbolSize, List.map_cons, List.foldl_cons, Nat.zero_add]
        rw [foldl_size_add_init (fun x => x) (cs.map (fun c => 2 * c.length + 1)) (2 * c.length + 1)]
        have hc_sz : dnfSize st.dnf = 2 * c.length + 1 := dnfSize_clauseToDNF c
        rw [hc_sz]
        dsimp only at hsym2
        have hfold_id : (cs.map (fun c => 2 * c.length + 1)).foldl (fun acc x => acc + x) 0 =
            (cs.map (fun c => 2 * c.length + 1)).foldl (· + ·) 0 := rfl
        omega
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨p1.1.2, ResKBuilder.get_mono hsteps2 p1.2.2.2⟩
        · exact hder2 x hx'

/-- **Segerlind Corollary 9 (`Res(k)` Disjunctive Blow-Up):**
If `cnf : CNF n` has a `Res(k)` refutation `π` (`1 ≤ k`) in no-compound-negation form with
`NegWidthLe w π`, and every clause `c ∈ cnf` has `clauseNegWidth c ≤ w` and `c.length ≤ L_c`,
then `orifyCNF m hm cnf` has a `Res(k)` refutation `π'` with `NoCompoundNeg π'`,
`NegWidthLe w π'`, and explicit line-count and symbol-size bounds polynomial in `m ^ (w + 3 * k)`. -/
theorem segerlind_cor9_orify_resK {n k m w L_c : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m) {cnf : CNF n}
    (hcnf_nw : ∀ c ∈ cnf, clauseNegWidth c ≤ w)
    (hcnf_len : ∀ c ∈ cnf, c.length ≤ L_c)
    (π : ResKProof k cnf) (hnn : NoCompoundNeg π) (hnw : NegWidthLe w π) :
    ∃ π' : ResKProof k (orifyCNF m hm cnf),
      NoCompoundNeg π' ∧
      NegWidthLe w π' ∧
      π'.lineCount ≤ cnf.length * m ^ w + π.lineCount * (m ^ w * (m ^ (2 * k) + m ^ k + 2)) + 1 ∧
      π'.symbolSize ≤
        cnf.length * m ^ w * (2 * (L_c * m + w) + 1) +
        π.lineCount * (m ^ w * (m ^ (2 * k) + m ^ k + 2)) *
          (((π.symbolSize + 2) * m ^ k + w) * (k + 1) + 1 + m ^ k) + 2 := by
  let D := orifySubst n m hm
  let axList := orifyCNF m hm cnf
  have hax_nw : ∀ c' ∈ axList, clauseNegWidth c' ≤ w := by
    intro c' hc'
    obtain ⟨c, hc, hc'_in⟩ := List.mem_flatMap.mp hc'
    obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hc'_in
    obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hG
    have hcl_eq := (orifySubst_clause_is_axiom hm hc hch).2
    dsimp only [clauseNegWidth]
    rw [hcl_eq]
    have hcor := (segerlind_cor6_substDNFSet_spec hk (Nat.le_refl 1) D
      (isKDNF_clauseToDNF hk c)).2 ch hch
    have hnw_c := hcnf_nw c hc
    dsimp only [clauseNegWidth] at hnw_c
    have h1 := hcor.2.2
    rw [Nat.mul_one] at h1
    exact Nat.le_trans h1 hnw_c
  have hax_len : axList.length ≤ cnf.length * m ^ w := by
    dsimp only [axList, orifyCNF]
    have hfl : ∀ xs : CNF n, (∀ c ∈ xs, clauseNegWidth c ≤ w) →
        (xs.flatMap (orifyClause n m hm)).length ≤ xs.length * m ^ w := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons c cs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
          have h1 : (orifyClause n m hm c).length ≤ m ^ w := by
            dsimp only [orifyClause]
            rw [List.length_map]
            have hc6 := (segerlind_cor6_substDNFSet_spec hk (Nat.le_refl 1) D
              (isKDNF_clauseToDNF hk c)).1
            have hnw_c : negWidthDNF (clauseToDNF c) ≤ w := hxs c List.mem_cons_self
            exact Nat.le_trans hc6 (Nat.pow_le_pow_right hm hnw_c)
          have h2 := ih (fun x hx => hxs x (List.mem_cons_of_mem c hx))
          omega
    exact hfl cnf hcnf_nw
  have hax_clen : ∀ c' ∈ axList, c'.length ≤ L_c * m + w := by
    intro c' hc'
    obtain ⟨c, hc, hc'_in⟩ := List.mem_flatMap.mp hc'
    obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hc'_in
    obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hG
    have hcl_len : (singletonDNFToClause (substDNFAt D (clauseToDNF c) ch)).length ≤
        (substPosDNF D (clauseToDNF c)).length + (choiceNegDNF ch).length := by
      have h1 : (singletonDNFToClause (substDNFAt D (clauseToDNF c) ch)).length ≤
          (substDNFAt D (clauseToDNF c) ch).length := List.length_filterMap_le _ _
      dsimp only [substDNFAt] at h1
      rw [List.length_append] at h1
      exact h1
    have hpos_len : (substPosDNF D (clauseToDNF c)).length ≤ c.length * m := by
      have h1 := substPosDNF_length_le D (isKDNF_clauseToDNF (Nat.le_refl 1) c)
      dsimp only [clauseToDNF] at h1
      rw [List.length_map, Nat.pow_one] at h1
      exact h1
    have hneg_len : (choiceNegDNF ch).length ≤ w := by
      have h1 := (choiceNegDNF_spec D hch).2
      rw [Nat.mul_one] at h1
      have hnw_c : (negVarsOfDNF (clauseToDNF c)).length ≤ w := hcnf_nw c hc
      exact Nat.le_trans h1 hnw_c
    have hlen_c : c.length ≤ L_c := hcnf_len c hc
    have hm_mul := Nat.mul_le_mul_right m hlen_c
    change (singletonDNFToClause (substDNFAt D (clauseToDNF c) ch)).length ≤ L_c * m + w
    omega
  obtain ⟨⟨b₀, ext₀⟩, hsteps₀, hlen₀, hnn₀, hnw₀, hsym₀, hder₀⟩ :=
    pushAxiomClauses (cnf' := axList) (Nat.mul_pos hk (Nat.le_refl 1)) w axList (fun _ h => h) hax_nw
      (ResKBuilder.empty (k * 1) axList)
  have hb₀_steps : b₀.steps = ext₀ := by simpa [ResKBuilder.empty] using hsteps₀
  have hAx : ∀ c ∈ cnf, ∀ ch ∈ allChoices D (negVarsOfDNF (clauseToDNF c)),
      ∃ idx : Nat, b₀.derived[idx]? = some (substDNFAt D (clauseToDNF c) ch) := by
    intro c hc ch hch
    obtain ⟨hmem, heq⟩ := orifySubst_clause_is_axiom hm hc hch
    obtain ⟨idx, hidx⟩ := hder₀ _ hmem
    exact ⟨idx, heq ▸ hidx⟩
  obtain ⟨prf1, hprf1_nn, hprf1_nw, hprf1_lc, hprf1_sym⟩ :=
    segerlind_lemma8_subst_resK (W_neg := w) hk (Nat.le_refl 1) D (by omega)
      π hnn hnw b₀ (hb₀_steps ▸ hnn₀) (hb₀_steps ▸ hnw₀) hAx
  let π' : ResKProof k (orifyCNF m hm cnf) := resK_embed_le (by omega : k * 1 ≤ k) prf1
  have hfold_bound : (axList.map (fun c => 2 * c.length + 1)).foldl (· + ·) 0 ≤
      axList.length * (2 * (L_c * m + w) + 1) := by
    have hgen : ∀ (xs : CNF (n * m)) (init : Nat), (∀ c ∈ xs, c.length ≤ L_c * m + w) →
        (xs.map (fun c => 2 * c.length + 1)).foldl (· + ·) init ≤
          init + xs.length * (2 * (L_c * m + w) + 1) := by
      intro xs
      induction xs with
      | nil => intro init _; simp
      | cons x xs ih =>
          intro init hall
          simp only [List.map_cons, List.foldl_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
          have hx := hall x List.mem_cons_self
          have hrec := ih (init + (2 * x.length + 1)) (fun y hy => hall y (List.mem_cons_of_mem x hy))
          omega
    simpa using hgen axList 0 hax_clen
  have hsym₀_le : resKStepsSymbolSize b₀.steps ≤ cnf.length * m ^ w * (2 * (L_c * m + w) + 1) := by
    rw [hb₀_steps]
    exact Nat.le_trans hsym₀ (Nat.le_trans hfold_bound (Nat.mul_le_mul_right _ hax_len))
  refine ⟨π', hprf1_nn, hprf1_nw, ?_, ?_⟩
  · change prf1.lineCount ≤ _
    rw [hb₀_steps, hlen₀] at hprf1_lc
    omega
  · change prf1.symbolSize ≤ _
    have hsym_clean : prf1.symbolSize ≤
        resKStepsSymbolSize b₀.steps +
        π.lineCount * (m ^ w * (m ^ (2 * k) + m ^ k + 2)) *
          (((π.symbolSize + 2) * m ^ k + w) * (k + 1) + 1 + m ^ k) + 2 := by
      simpa only [Nat.mul_one] using hprf1_sym
    omega

/-- **Segerlind Corollary 9 (`DAGRes` Disjunctive Blow-Up):**
If `cnf : CNF n` has a `DAGResProof` `δ` with `DAGNegWidthLe w δ` and every clause `c ∈ cnf`
has `clauseNegWidth c ≤ w`, then `orifyCNF m hm cnf` has a `DAGResProof` of size
`≤ cnf.length * m ^ w + δ.size * (m ^ w * (m ^ 2 + m + 2)) + 1`. -/
theorem segerlind_cor9_orify_dagRes {n m w : Nat} (hm : 1 ≤ m) {cnf : CNF n}
    (hcnf_nw : ∀ c ∈ cnf, clauseNegWidth c ≤ w)
    (δ : DAGResProof cnf) (hnw : DAGNegWidthLe w δ) :
    ∃ δ' : DAGResProof (orifyCNF m hm cnf),
      δ'.size ≤ cnf.length * m ^ w + δ.size * (m ^ w * (m ^ 2 + m + 2)) + 1 := by
  let prf1 := dagRes_to_res1_exact δ
  have hnn : NoCompoundNeg prf1 := fun s hs =>
    noCompoundNegDNF_of_isKDNF_one (prf1.step_isKDNF hs)
  have hnw₁ : NegWidthLe w prf1 := by
    intro s hs
    obtain ⟨ds, hds, rfl⟩ := List.mem_map.mp hs
    rw [dagStepToRes1Exact_dnf]
    exact hnw ds hds
  let L_c := cnf.foldl (fun acc c => max acc c.length) 0
  have hL_c : ∀ c ∈ cnf, c.length ≤ L_c := by
    have haux : ∀ (xs : CNF n) (init : Nat),
        init ≤ xs.foldl (fun acc c => max acc c.length) init ∧
        ∀ c ∈ xs, c.length ≤ xs.foldl (fun acc c => max acc c.length) init := by
      intro xs
      induction xs with
      | nil => intro init; exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
      | cons x xs ih =>
          intro init
          simp only [List.foldl_cons]
          obtain ⟨h1, h2⟩ := ih (max init x.length)
          refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun c hc => ?_⟩
          rcases List.mem_cons.mp hc with rfl | hxs
          · exact Nat.le_trans (Nat.le_max_right _ _) h1
          · exact h2 c hxs
    exact (haux cnf 0).2
  obtain ⟨π', _, _, hlc, _⟩ := segerlind_cor9_orify_resK (Nat.le_refl 1) hm hcnf_nw hL_c prf1 hnn hnw₁
  obtain ⟨δ', hδ'⟩ := res1_to_dagRes π'
  have hlc_eq : prf1.lineCount = δ.size := dagRes_to_res1_exact_lineCount δ
  rw [hlc_eq, Nat.mul_one, Nat.pow_one] at hlc
  exact ⟨δ', Nat.le_trans hδ' hlc⟩

/-! ## Section 2: Pairwise-Independent `ZMod p` Permutations, `permBlowupCNF`, & Reordering Lemma 14 -/

private theorem segerlindPrime_exists (n m : Nat) :
    ∃ p : Nat, Nat.Prime p ∧ max 5 (n * m) ≤ p ∧ p ≤ 2 * max 5 (n * m) := by
  let K := max 5 (n * m)
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (K - 1) (by omega)
  exact ⟨p, hp, by omega, by omega⟩

/-- Explicit prime modulus `p` with `max 5 (n * m) ≤ p ≤ 2 * max 5 (n * m)`. -/
def segerlindPrime (n m : Nat) : Nat := Nat.find (segerlindPrime_exists n m)

/-- `segerlindPrime n m` is prime. -/
theorem segerlindPrime_prime (n m : Nat) : Nat.Prime (segerlindPrime n m) :=
  (Nat.find_spec (segerlindPrime_exists n m)).1

/-- `Fact (Nat.Prime (segerlindPrime n m))` instance for `ZMod (segerlindPrime n m)`. -/
instance segerlindPrime_fact (n m : Nat) : Fact (Nat.Prime (segerlindPrime n m)) :=
  ⟨segerlindPrime_prime n m⟩

/-- Lower bound `max 5 (n * m) ≤ segerlindPrime n m`. -/
theorem segerlindPrime_ge (n m : Nat) : max 5 (n * m) ≤ segerlindPrime n m :=
  (Nat.find_spec (segerlindPrime_exists n m)).2.1

/-- Upper bound `segerlindPrime n m ≤ 2 * max 5 (n * m)`. -/
theorem segerlindPrime_le (n m : Nat) : segerlindPrime n m ≤ 2 * max 5 (n * m) :=
  (Nat.find_spec (segerlindPrime_exists n m)).2.2

/-- Total Boolean variables in `permBlowupCNF`: `(p - 1) * p` selectors plus `p` slots (`p * p`). -/
def segNumVars (n m : Nat) : Nat := segerlindPrime n m * segerlindPrime n m

/-- Selector variable `s_{a, b}` (`0 ≤ a < p - 1`, `0 ≤ b < p`) occupying `[0, (p - 1) * p)`. -/
def segSelVar (n m : Nat) (a : Fin (segerlindPrime n m - 1)) (b : Fin (segerlindPrime n m)) :
    Fin (segNumVars n m) :=
  let p := segerlindPrime n m
  ⟨a.val * p + b.val, by
    have hp : 5 ≤ p := le_trans (Nat.le_max_left 5 (n * m)) (segerlindPrime_ge n m)
    have h1 : a.val * p + b.val < (a.val + 1) * p := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (a.val + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p a.isLt
    have h3 : (p - 1) * p ≤ p * p := Nat.mul_le_mul_right p (Nat.sub_le p 1)
    exact lt_of_lt_of_le h1 (le_trans h2 h3)⟩

/-- Slot variable `z_y` (`0 ≤ y < p`) occupying `[(p - 1) * p, p * p)`. -/
def segSlotVar (n m : Nat) (y : Fin (segerlindPrime n m)) : Fin (segNumVars n m) :=
  let p := segerlindPrime n m
  ⟨(p - 1) * p + y.val, by
    have hp : 5 ≤ p := le_trans (Nat.le_max_left 5 (n * m)) (segerlindPrime_ge n m)
    have hsplit : (p - 1) * p + p = p * p := by
      calc (p - 1) * p + p = (p - 1 + 1) * p := by rw [Nat.add_mul, Nat.one_mul]
        _ = p * p := by rw [Nat.sub_add_cancel (by omega)]
    have := y.isLt; dsimp only [segNumVars, p] at *; omega⟩

/-- Injectivity of `segSelVar n m`. -/
theorem segSelVar_inj {n m : Nat} {a₁ a₂ : Fin (segerlindPrime n m - 1)}
    {b₁ b₂ : Fin (segerlindPrime n m)}
    (h : segSelVar n m a₁ b₁ = segSelVar n m a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  let p := segerlindPrime n m
  have hval : a₁.val * p + b₁.val = a₂.val * p + b₂.val := congrArg Fin.val h
  have hp : 0 < p := by have := segerlindPrime_ge n m; omega
  have ha : a₁.val = a₂.val := by
    have h1 : (a₁.val * p + b₁.val) / p = a₁.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt b₁.isLt, Nat.add_zero]
    have h2 : (a₂.val * p + b₂.val) / p = a₂.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt b₂.isLt, Nat.add_zero]
    rw [← h1, ← h2, hval]
  have hb : b₁.val = b₂.val := by rw [ha] at hval; omega
  exact ⟨Fin.ext ha, Fin.ext hb⟩

/-- Injectivity of `segSlotVar n m`. -/
theorem segSlotVar_inj {n m : Nat} {y₁ y₂ : Fin (segerlindPrime n m)}
    (h : segSlotVar n m y₁ = segSlotVar n m y₂) : y₁ = y₂ :=
  Fin.ext (by have := congrArg Fin.val h; dsimp only [segSlotVar] at this; omega)

/-- Selector variables and slot variables are disjoint. -/
theorem segSelVar_ne_segSlotVar {n m : Nat} (a : Fin (segerlindPrime n m - 1))
    (b y : Fin (segerlindPrime n m)) : segSelVar n m a b ≠ segSlotVar n m y := by
  intro h
  have hval : a.val * segerlindPrime n m + b.val = (segerlindPrime n m - 1) * segerlindPrime n m + y.val :=
    congrArg Fin.val h
  have h1 : a.val * segerlindPrime n m + b.val < (a.val + 1) * segerlindPrime n m := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : (a.val + 1) * segerlindPrime n m ≤ (segerlindPrime n m - 1) * segerlindPrime n m :=
    Nat.mul_le_mul_right _ a.isLt
  omega

/-- Affine permutation `u ↦ ((a + 1) * u + b) mod p` on `Fin (n * m)` into `Fin p`. -/
def segAffineIdx (n m : Nat) (a : Fin (segerlindPrime n m - 1)) (b : Fin (segerlindPrime n m))
    (u : Fin (n * m)) : Fin (segerlindPrime n m) :=
  let p := segerlindPrime n m
  ⟨((a.val + 1) * u.val + b.val) % p,
    Nat.mod_lt _ (by have := segerlindPrime_ge n m; omega)⟩

/-- Affine permutation slot for original variable `v : Fin n` and copy `j : Fin m`. -/
def segAffineSlot (n m : Nat) (a : Fin (segerlindPrime n m - 1)) (b : Fin (segerlindPrime n m))
    (v : Fin n) (j : Fin m) : Fin (segerlindPrime n m) :=
  segAffineIdx n m a b (orifyVar n m v j)

/-- Variable embedding `Fin (n * m) → Fin (segNumVars n m)` for affine index `(a, b)`. -/
def segVarMap (n m : Nat) (a : Fin (segerlindPrime n m - 1)) (b : Fin (segerlindPrime n m))
    (u : Fin (n * m)) : Fin (segNumVars n m) :=
  segSlotVar n m (segAffineIdx n m a b u)

/-- Injectivity of `segAffineIdx n m a b` via invertibility of `a + 1` in `ZMod p`. -/
theorem segAffineIdx_inj {n m : Nat} (a : Fin (segerlindPrime n m - 1))
    (b : Fin (segerlindPrime n m)) {u₁ u₂ : Fin (n * m)}
    (h : segAffineIdx n m a b u₁ = segAffineIdx n m a b u₂) : u₁ = u₂ := by
  let p := segerlindPrime n m
  have hp_ge : max 5 (n * m) ≤ p := segerlindPrime_ge n m
  have hu₁ : u₁.val < p := lt_of_lt_of_le u₁.isLt (le_trans (Nat.le_max_right 5 (n * m)) hp_ge)
  have hu₂ : u₂.val < p := lt_of_lt_of_le u₂.isLt (le_trans (Nat.le_max_right 5 (n * m)) hp_ge)
  have hmod : ((a.val + 1) * u₁.val + b.val) % p = ((a.val + 1) * u₂.val + b.val) % p :=
    congrArg Fin.val h
  have hz : (((a.val + 1) * u₁.val + b.val : Nat) : ZMod p) =
      (((a.val + 1) * u₂.val + b.val : Nat) : ZMod p) := by
    apply ZMod.val_injective p
    rw [ZMod.val_natCast, ZMod.val_natCast]; exact hmod
  push_cast at hz
  have hmul : (((a.val + 1 : Nat) : ZMod p)) * ((u₁.val : ZMod p) - (u₂.val : ZMod p)) = 0 := by
    push_cast; linear_combination hz
  have ha_ne : ((a.val + 1 : Nat) : ZMod p) ≠ 0 := by
    intro h0
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by have := a.isLt; omega)] at hval
    omega
  have hu_eq : (u₁.val : ZMod p) = (u₂.val : ZMod p) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha_ne)
  have hv_eq := congrArg ZMod.val hu_eq
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hu₁, Nat.mod_eq_of_lt hu₂] at hv_eq
  exact Fin.ext hv_eq

/-- Injectivity of `segAffineSlot n m a b` in both `(v, j)`. -/
theorem segAffineSlot_inj {n m : Nat} (a : Fin (segerlindPrime n m - 1))
    (b : Fin (segerlindPrime n m)) {v₁ v₂ : Fin n} {j₁ j₂ : Fin m}
    (h : segAffineSlot n m a b v₁ j₁ = segAffineSlot n m a b v₂ j₂) :
    v₁ = v₂ ∧ j₁ = j₂ := by
  have hor := segAffineIdx_inj a b h
  have hval : v₁.val * m + j₁.val = v₂.val * m + j₂.val := congrArg Fin.val hor
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) j₁.isLt
  have hv : v₁.val = v₂.val := by
    have h1 : (v₁.val * m + j₁.val) / m = v₁.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j₁.isLt, Nat.add_zero]
    have h2 : (v₂.val * m + j₂.val) / m = v₂.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j₂.isLt, Nat.add_zero]
    rw [← h1, ← h2, hval]
  have hj : j₁.val = j₂.val := by rw [hv] at hval; omega
  exact ⟨Fin.ext hv, Fin.ext hj⟩

/-- Map a literal through a variable map `f : Fin n → Fin N`. -/
def mapLitVar {n N : Nat} (f : Fin n → Fin N) (l : Lit n) : Lit N :=
  ⟨f l.var, l.sign⟩

/-- Selector totality clause `⋁_{a, b} s_{a, b}` forcing at least one affine block to be active. -/
def segSelAnyClause (n m : Nat) : Clause (segNumVars n m) :=
  (List.finRange (segerlindPrime n m - 1)).flatMap fun a =>
    (List.finRange (segerlindPrime n m)).map fun b => ⟨segSelVar n m a b, true⟩

/-- Single block clause `¬s_{a, b} ∨ (mapLitVar (segVarMap n m a b) <$> c)`. -/
def permBlockClause (n m : Nat) (a : Fin (segerlindPrime n m - 1)) (b : Fin (segerlindPrime n m))
    (c : Clause (n * m)) : Clause (segNumVars n m) :=
  ⟨segSelVar n m a b, false⟩ :: c.map (mapLitVar (segVarMap n m a b))

/-- **Segerlind Permuted Disjunctive Blow-Up `perm(F^m)` (`permBlowupCNF`):**
Combines `segSelAnyClause` with all `(p - 1) * p` affine-permuted copies of `orifyCNF m hm cnf`,
each guarded by `¬s_{a, b}`. -/
def permBlowupCNF {n : Nat} (m : Nat) (hm : 1 ≤ m) (cnf : CNF n) : CNF (segNumVars n m) :=
  segSelAnyClause n m ::
    ((List.finRange (segerlindPrime n m - 1)).flatMap fun a =>
      (List.finRange (segerlindPrime n m)).flatMap fun b =>
        (orifyCNF m hm cnf).map (permBlockClause n m a b))

/-- `segSelAnyClause` is the head clause of `permBlowupCNF`. -/
theorem segSelAnyClause_mem {n : Nat} (m : Nat) (hm : 1 ≤ m) (cnf : CNF n) :
    segSelAnyClause n m ∈ permBlowupCNF m hm cnf :=
  List.mem_cons_self

/-- Every guarded permuted `orifyCNF` clause belongs to `permBlowupCNF`. -/
theorem permBlockClause_mem {n : Nat} (m : Nat) (hm : 1 ≤ m) {cnf : CNF n}
    (a : Fin (segerlindPrime n m - 1)) (b : Fin (segerlindPrime n m)) {c : Clause (n * m)}
    (hc : c ∈ orifyCNF m hm cnf) :
    permBlockClause n m a b c ∈ permBlowupCNF m hm cnf :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a, List.mem_finRange a,
    List.mem_flatMap.mpr ⟨b, List.mem_finRange b, List.mem_map_of_mem hc⟩⟩)

/-- **Segerlind Lemma 11 (Variable, Clause, & Size Bounds for `permBlowupCNF`):**
Bounds the number of variables, clauses, and `cnfSize` of `permBlowupCNF m hm cnf`. -/
theorem segerlind_lemma11_permBlowup_size {n m w L_c : Nat} (hm : 1 ≤ m) {cnf : CNF n}
    (hcnf_nw : ∀ c ∈ cnf, clauseNegWidth c ≤ w)
    (hcnf_len : ∀ c ∈ cnf, c.length ≤ L_c) :
    let p := segerlindPrime n m
    segNumVars n m ≤ 4 * (max 5 (n * m)) ^ 2 ∧
    (permBlowupCNF m hm cnf).length ≤ 1 + (p - 1) * p * (cnf.length * m ^ w) ∧
    cnfSize (permBlowupCNF m hm cnf) ≤
      (1 + (p - 1) * p * (cnf.length * m ^ w)) * (max ((p - 1) * p) (L_c * m + w + 1) + 1) := by
  intro p
  have hp_le : p ≤ 2 * max 5 (n * m) := segerlindPrime_le n m
  have hvars : segNumVars n m ≤ 4 * (max 5 (n * m)) ^ 2 := by
    dsimp only [segNumVars]
    calc p * p ≤ (2 * max 5 (n * m)) * (2 * max 5 (n * m)) := Nat.mul_le_mul hp_le hp_le
      _ = 4 * (max 5 (n * m)) ^ 2 := by ring
  have hor_len : (orifyCNF m hm cnf).length ≤ cnf.length * m ^ w := by
    have hfl : ∀ xs : CNF n, (∀ c ∈ xs, clauseNegWidth c ≤ w) →
        (xs.flatMap (orifyClause n m hm)).length ≤ xs.length * m ^ w := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons c cs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
          have h1 : (orifyClause n m hm c).length ≤ m ^ w := by
            dsimp only [orifyClause]; rw [List.length_map]
            have hc6 := (segerlind_cor6_substDNFSet_spec (Nat.le_refl 1) (Nat.le_refl 1)
              (orifySubst n m hm) (isKDNF_clauseToDNF (Nat.le_refl 1) c)).1
            exact Nat.le_trans hc6 (Nat.pow_le_pow_right hm (hxs c List.mem_cons_self))
          have h2 := ih (fun x hx => hxs x (List.mem_cons_of_mem c hx))
          omega
    exact hfl cnf hcnf_nw
  have hcl_len : (permBlowupCNF m hm cnf).length ≤ 1 + (p - 1) * p * (cnf.length * m ^ w) := by
    dsimp only [permBlowupCNF, p]
    rw [List.length_cons]
    have h1 : ((List.finRange (segerlindPrime n m - 1)).flatMap fun a =>
        (List.finRange (segerlindPrime n m)).flatMap fun b =>
          (orifyCNF m hm cnf).map (permBlockClause n m a b)).length ≤
        (segerlindPrime n m - 1) * (segerlindPrime n m * (orifyCNF m hm cnf).length) := by
      refine Nat.le_trans (wphp_flatMap_length_le_of _ _
          (segerlindPrime n m * (orifyCNF m hm cnf).length) fun a _ => ?_) ?_
      · refine Nat.le_trans (wphp_flatMap_length_le_of _ _ (orifyCNF m hm cnf).length fun b _ => ?_) ?_
        · rw [List.length_map]
        · rw [List.length_finRange]
      · rw [List.length_finRange]
    have h2 : (segerlindPrime n m - 1) * (segerlindPrime n m * (orifyCNF m hm cnf).length) ≤
        (segerlindPrime n m - 1) * segerlindPrime n m * (cnf.length * m ^ w) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ hor_len
    omega
  have hsel_len : (segSelAnyClause n m).length ≤ (p - 1) * p := by
    dsimp only [segSelAnyClause, p]
    refine Nat.le_trans (wphp_flatMap_length_le_of _ _ (segerlindPrime n m)
      fun a _ => by rw [List.length_map, List.length_finRange]) ?_
    rw [List.length_finRange]
  have heach : ∀ c' ∈ permBlowupCNF m hm cnf, c'.length ≤ max ((p - 1) * p) (L_c * m + w + 1) := by
    intro c' hc'
    rcases List.mem_cons.mp hc' with rfl | hrest
    · exact Nat.le_trans hsel_len (Nat.le_max_left _ _)
    · obtain ⟨a, _, h1⟩ := List.mem_flatMap.mp hrest
      obtain ⟨b, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨co, hco, rfl⟩ := List.mem_map.mp h2
      dsimp only [permBlockClause]; rw [List.length_cons, List.length_map]
      obtain ⟨c, hc, hco_in⟩ := List.mem_flatMap.mp hco
      obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hco_in
      obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hG
      have h1' : (singletonDNFToClause (substDNFAt (orifySubst n m hm) (clauseToDNF c) ch)).length ≤
          (substPosDNF (orifySubst n m hm) (clauseToDNF c)).length + (choiceNegDNF ch).length :=
        Nat.le_trans (List.length_filterMap_le _ _) (by rw [substDNFAt, List.length_append])
      have h2' : (substPosDNF (orifySubst n m hm) (clauseToDNF c)).length ≤ c.length * m := by
        have h := substPosDNF_length_le (orifySubst n m hm) (isKDNF_clauseToDNF (Nat.le_refl 1) c)
        dsimp only [clauseToDNF] at h; rw [List.length_map, Nat.pow_one] at h; exact h
      have h3' : (choiceNegDNF ch).length ≤ w := by
        have h := (choiceNegDNF_spec (orifySubst n m hm) hch).2
        rw [Nat.mul_one] at h; exact Nat.le_trans h (hcnf_nw c hc)
      have h4' := Nat.mul_le_mul_right m (hcnf_len c hc)
      exact Nat.le_trans (by omega : _ ≤ L_c * m + w + 1) (Nat.le_max_right _ _)
  refine ⟨hvars, hcl_len, ?_⟩
  exact Nat.le_trans (cnfSize_le (max ((p - 1) * p) (L_c * m + w + 1) + 1)
    (permBlowupCNF m hm cnf) fun c' hc' => Nat.add_le_add_right (heach c' hc') 1)
    (Nat.mul_le_mul_right _ hcl_len)

/-! ### Segerlind Lemma 12: Lifting `Res(k)` and `DAGRes` Refutations to `permBlowupCNF` -/

private def mapTermVar {n N : Nat} (f : Fin n → Fin N) (t : ResKTerm n) : ResKTerm N :=
  t.map (mapLitVar f)

private def guardDNF {n N : Nat} (f : Fin n → Fin N) (sel : Lit N) (F : ResKDNF n) : ResKDNF N :=
  [sel] :: F.map (mapTermVar f)

private def guardStep {n N : Nat} (f : Fin n → Fin N) (sel : Lit N) (off : Nat) :
    ResKStep n → ResKStep N
  | .axiomClause c => .axiomClause (sel :: c.map (mapLitVar f))
  | .weaken i F => .weaken (off + i) (guardDNF f sel F)
  | .andIntro i₁ i₂ t₁ t₂ t F =>
      .andIntro (off + i₁) (off + i₂) (mapTermVar f t₁) (mapTermVar f t₂) (mapTermVar f t)
        (guardDNF f sel F)
  | .cut i₁ i₂ t F => .cut (off + i₁) (off + i₂) (mapTermVar f t) (guardDNF f sel F)

private theorem guardStep_dnf {n N : Nat} (f : Fin n → Fin N) (sel : Lit N) (off : Nat)
    (s : ResKStep n) : (guardStep f sel off s).dnf = guardDNF f sel s.dnf := by
  cases s with
  | axiomClause c =>
      simp only [guardStep, ResKStep.dnf, guardDNF, clauseToDNF, List.map_cons, List.map_map]
      rfl
  | weaken _ _ => rfl
  | andIntro _ _ _ _ _ _ => rfl
  | cut _ _ _ _ => rfl

private theorem dnfSize_guardDNF {n N : Nat} (f : Fin n → Fin N) (sel : Lit N) (F : ResKDNF n) :
    dnfSize (guardDNF f sel F) = dnfSize F + 2 := by
  have hmap : ∀ xs : ResKDNF n, dnfSize (xs.map (mapTermVar f)) = dnfSize xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons t ts ih => simp [dnfSize, termSize, mapTermVar, ih]
  simp only [guardDNF, dnfSize, termSize, List.length_singleton, hmap]
  omega

private theorem isKDNF_guardDNF {n N k : Nat} (hk : 1 ≤ k) (f : Fin n → Fin N) (sel : Lit N)
    {F : ResKDNF n} (hF : isKDNF k F = true) : isKDNF k (guardDNF f sel F) = true := by
  refine isKDNF_eq_true_iff.mpr fun t ht => ?_
  rcases List.mem_cons.mp ht with rfl | hm
  · exact hk
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hm
    dsimp only [mapTermVar]; rw [List.length_map]
    exact isKDNF_eq_true_iff.mp hF t' ht'

private theorem guardStep_isValid {n N k : Nat} (hk : 1 ≤ k) (f : Fin n → Fin N) (sel : Lit N)
    {cnf : CNF n} {cnf' : CNF N}
    (hax : ∀ c ∈ cnf, sel :: c.map (mapLitVar f) ∈ cnf')
    {prev : List (ResKDNF n)} {bprev : List (ResKDNF N)} (off : Nat)
    (halign : ∀ i : Nat, ∀ G : ResKDNF n, prev[i]? = some G → bprev[off + i]? = some (guardDNF f sel G))
    {s : ResKStep n} (hv : s.isValid k cnf prev = true) :
    (guardStep f sel off s).isValid k cnf' bprev = true := by
  cases s with
  | axiomClause c =>
      simp only [ResKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simp only [guardStep, ResKStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hk, hax c hv.2⟩
  | weaken i F =>
      dsimp only [ResKStep.isValid] at hv
      cases hget : prev[i]? with
      | none => rw [hget] at hv; cases hv
      | some G =>
          rw [hget] at hv
          simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at hv
          dsimp only [guardStep, ResKStep.isValid]
          rw [halign i G hget]
          simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true]
          refine ⟨isKDNF_guardDNF hk f sel hv.1, fun t ht => ?_⟩
          rcases List.mem_cons.mp ht with rfl | hm
          · exact ⟨[sel], List.mem_cons_self, termSubBool_eq_true_iff.mpr fun _ h => h⟩
          · obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hm
            obtain ⟨s', hs', hsub⟩ := hv.2 t' ht'
            refine ⟨mapTermVar f s', List.mem_cons_of_mem _ (List.mem_map_of_mem hs'),
              termSubBool_eq_true_iff.mpr fun l hl => ?_⟩
            obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
            exact List.mem_map_of_mem (termSubBool_eq_true_iff.mp hsub l' hl')
  | andIntro i₁ i₂ t₁ t₂ t F =>
      dsimp only [ResKStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hv
              obtain ⟨⟨⟨⟨⟨⟨hFk, ht1⟩, ht2⟩, htF⟩, htl⟩, hG1⟩, hG2⟩ := hv
              dsimp only [guardStep, ResKStep.isValid]
              rw [halign i₁ G₁ h1, halign i₂ G₂ h2]
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
              refine ⟨⟨⟨⟨⟨⟨isKDNF_guardDNF hk f sel hFk,
                  List.mem_cons_of_mem _ (List.mem_map_of_mem ht1)⟩,
                  List.mem_cons_of_mem _ (List.mem_map_of_mem ht2)⟩,
                  List.mem_cons_of_mem _ (List.mem_map_of_mem htF)⟩, fun l hl => ?_⟩,
                  fun s hs => ?_⟩, fun s hs => ?_⟩
              · obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
                rcases htl l' hl' with h | h
                · exact Or.inl (List.mem_map_of_mem h)
                · exact Or.inr (List.mem_map_of_mem h)
              · rcases List.mem_cons.mp hs with rfl | hm
                · exact Or.inr List.mem_cons_self
                · obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hm
                  rcases hG1 s' hs' with rfl | hs'F
                  · exact Or.inl rfl
                  · exact Or.inr (List.mem_cons_of_mem _ (List.mem_map_of_mem hs'F))
              · rcases List.mem_cons.mp hs with rfl | hm
                · exact Or.inr List.mem_cons_self
                · obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hm
                  rcases hG2 s' hs' with rfl | hs'F
                  · exact Or.inl rfl
                  · exact Or.inr (List.mem_cons_of_mem _ (List.mem_map_of_mem hs'F))
  | cut i₁ i₂ t F =>
      dsimp only [ResKStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true, List.any_eq_true] at hv
              obtain ⟨⟨⟨hFk, htlen⟩, hG1⟩, hG2⟩ := hv
              dsimp only [guardStep, ResKStep.isValid]
              rw [halign i₁ G₁ h1, halign i₂ G₂ h2]
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true, List.any_eq_true]
              refine ⟨⟨⟨isKDNF_guardDNF hk f sel hFk, by dsimp [mapTermVar]; rw [List.length_map]; exact htlen⟩,
                  fun s hs => ?_⟩, fun s hs => ?_⟩
              · rcases List.mem_cons.mp hs with rfl | hm
                · exact Or.inr List.mem_cons_self
                · obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hm
                  rcases hG1 s' hs' with rfl | hs'F
                  · exact Or.inl rfl
                  · exact Or.inr (List.mem_cons_of_mem _ (List.mem_map_of_mem hs'F))
              · rcases List.mem_cons.mp hs with rfl | hm
                · exact Or.inr List.mem_cons_self
                · obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hm
                  rcases hG2 s' hs' with ⟨l', hl', rfl⟩ | hs'F
                  · exact Or.inl ⟨mapLitVar f l', List.mem_map_of_mem hl', by
                      cases l' with | mk v sg => rfl⟩
                  · exact Or.inr (List.mem_cons_of_mem _ (List.mem_map_of_mem hs'F))

private theorem liftGuardProofBlock {n N k : Nat} (hk : 1 ≤ k) (f : Fin n → Fin N) (sel : Lit N)
    {cnf : CNF n} {cnf' : CNF N}
    (hax : ∀ c ∈ cnf, sel :: c.map (mapLitVar f) ∈ cnf')
    (π : ResKProof k cnf) (b : ResKBuilder k cnf') :
    ∃ (b' : ResKBuilder k cnf') (ext : List (ResKStep N)) (iSel : Nat),
      b'.steps = b.steps ++ ext ∧
      ext.length = π.lineCount ∧
      resKStepsSymbolSize ext = resKStepsSymbolSize π.steps + 2 * π.lineCount ∧
      b'.derived[iSel]? = some [[sel]] := by
  let off := b.steps.length
  have hwalk : ∀ (ss : List (ResKStep n)) (prev : List (ResKDNF n)),
      resKStepsValid k cnf prev ss = true →
      ∀ (cur : ResKBuilder k cnf'),
        cur.steps.length = off + prev.length →
        (∀ i G, prev[i]? = some G → cur.derived[off + i]? = some (guardDNF f sel G)) →
        ∃ (fin : ResKBuilder k cnf') (ext : List (ResKStep N)),
          fin.steps = cur.steps ++ ext ∧
          ext.length = ss.length ∧
          resKStepsSymbolSize ext = resKStepsSymbolSize ss + 2 * ss.length ∧
          (∀ i G, (let L := prev ++ ss.map ResKStep.dnf; L[i]?) = some G →
            fin.derived[off + i]? = some (guardDNF f sel G)) := by
    intro ss
    induction ss with
    | nil =>
        intro prev _ cur _ halign
        exact ⟨cur, [], (List.append_nil _).symm, rfl, rfl, by simpa using halign⟩
    | cons s ss ih =>
        intro prev hv cur hlen halign
        simp only [resKStepsValid, Bool.and_eq_true] at hv
        let st' := guardStep f sel off s
        have hsv' : st'.isValid k cnf' cur.derived = true :=
          guardStep_isValid hk f sel hax off halign hv.1
        let p1 := cur.push st' hsv'
        have hlen1 : p1.1.1.steps.length = off + (prev ++ [s.dnf]).length := by
          rw [p1.2.1, List.length_append, List.length_singleton, List.length_append,
            List.length_singleton]; omega
        have halign1 : ∀ i G, (let L1 := prev ++ [s.dnf]; L1[i]?) = some G →
            p1.1.1.derived[off + i]? = some (guardDNF f sel G) := by
          intro i G hget
          dsimp only at hget
          by_cases hi : i < prev.length
          · rw [List.getElem?_append_left hi] at hget
            exact ResKBuilder.get_mono p1.2.1 (halign i G hget)
          · rw [List.getElem?_append_right (by omega)] at hget
            have hi0 : i - prev.length = 0 := by
              by_contra hne
              let sl : List (ResKDNF n) := [s.dnf]
              have hsl : sl[i - prev.length]? = none := List.getElem?_eq_none (by simp [sl]; omega)
              change sl[i - prev.length]? = some G at hget
              rw [hsl] at hget; cases hget
            have heq : i = prev.length := by omega
            subst heq
            simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
            subst hget
            have hidx : off + prev.length = p1.1.2 := by rw [p1.2.2.1]; exact hlen.symm
            rw [hidx, p1.2.2.2, guardStep_dnf]
        obtain ⟨fin, ext2, hsteps2, hlen2, hsym2, halign2⟩ :=
          ih (prev ++ [s.dnf]) hv.2 p1.1.1 hlen1 halign1
        refine ⟨fin, st' :: ext2, ?_, ?_, ?_, ?_⟩
        · rw [hsteps2, p1.2.1, List.append_assoc]; rfl
        · simp [hlen2]
        · have hstep_sz : dnfSize st'.dnf = dnfSize s.dnf + 2 := by
            rw [guardStep_dnf]; exact dnfSize_guardDNF f sel s.dnf
          have hcons1 : resKStepsSymbolSize (st' :: ext2) = dnfSize st'.dnf + resKStepsSymbolSize ext2 := by
            have h := ResKCoreAndHierarchy.resKStepsSymbolSize_append [st'] ext2
            simp [resKStepsSymbolSize] at h ⊢
          have hcons2 : resKStepsSymbolSize (s :: ss) = dnfSize s.dnf + resKStepsSymbolSize ss := by
            have h := ResKCoreAndHierarchy.resKStepsSymbolSize_append [s] ss
            simp [resKStepsSymbolSize] at h ⊢
          rw [hcons1, hcons2, hstep_sz, hsym2, List.length_cons]; omega
        · intro i G hget
          have happ : (prev ++ [s.dnf]) ++ ss.map ResKStep.dnf = prev ++ (s :: ss).map ResKStep.dnf := by
            simp [List.append_assoc]
          exact halign2 i G (happ.symm ▸ hget)
  obtain ⟨fin, ext, hsteps, hlen, hsym, halign⟩ :=
    hwalk π.steps [] π.valid b (by simp [off]) (fun _ _ h => by cases h)
  have hlast_idx : (let M := π.steps.map ResKStep.dnf; M[π.steps.length - 1]?) = some [] := by
    dsimp only
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)]
    have hlast := π.last_nil
    rw [List.getLast_eq_getElem] at hlast
    simp [hlast]
  have hnil : fin.derived[off + (π.steps.length - 1)]? = some [[sel]] := by
    have h := halign (π.steps.length - 1) [] (by simpa using hlast_idx)
    simpa [guardDNF] using h
  exact ⟨fin, ext, off + (π.steps.length - 1), hsteps, hlen, hsym, hnil⟩

private theorem cutSelectorList {N k : Nat} {cnf' : CNF N} (hk : 1 ≤ k) :
    ∀ (lits : List (Lit N)) (b : ResKBuilder k cnf') (iCur : Nat),
      b.derived[iCur]? = some (clauseToDNF lits) →
      (∀ l ∈ lits, ∃ j : Nat, b.derived[j]? = some [[negLit l]]) →
      ∃ (fin : ResKBuilder k cnf') (ext : List (ResKStep N)) (iEmpty : Nat),
        fin.steps = b.steps ++ ext ∧
        ext.length = lits.length ∧
        resKStepsSymbolSize ext ≤ lits.length * (2 * lits.length + 1) ∧
        fin.derived[iEmpty]? = some [] := by
  intro lits
  induction lits with
  | nil =>
      intro b iCur hcur _
      exact ⟨b, [], iCur, (List.append_nil _).symm, rfl, Nat.zero_le _, hcur⟩
  | cons l rest ih =>
      intro b iCur hcur hneg
      obtain ⟨jNeg, hjNeg⟩ := hneg l List.mem_cons_self
      let st : ResKStep N := .cut iCur jNeg [l] (clauseToDNF rest)
      have hsv : st.isValid k cnf' b.derived = true := by
        dsimp only [st, ResKStep.isValid]
        rw [hcur, hjNeg]
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
          List.any_eq_true]
        refine ⟨⟨⟨isKDNF_clauseToDNF hk rest, hk⟩, fun s hs => ?_⟩, fun s hs => ?_⟩
        · dsimp only [clauseToDNF, List.map_cons] at hs
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact Or.inl rfl
          · exact Or.inr hs'
        · obtain rfl := List.mem_singleton.mp hs
          exact Or.inl ⟨l, List.mem_cons_self, rfl⟩
      let p1 := b.push st hsv
      obtain ⟨fin, ext2, iEmpty, hsteps2, hlen2, hsym2, hEmpty⟩ :=
        ih p1.1.1 p1.1.2 p1.2.2.2 (fun l' hl' =>
          let ⟨j, hj⟩ := hneg l' (List.mem_cons_of_mem l hl')
          ⟨j, ResKBuilder.get_mono p1.2.1 hj⟩)
      refine ⟨fin, st :: ext2, iEmpty, ?_, ?_, ?_, hEmpty⟩
      · rw [hsteps2, p1.2.1, List.append_assoc]; rfl
      · simp [hlen2]
      · have hcons : resKStepsSymbolSize (st :: ext2) = dnfSize st.dnf + resKStepsSymbolSize ext2 := by
          have h := ResKCoreAndHierarchy.resKStepsSymbolSize_append [st] ext2
          simp [resKStepsSymbolSize] at h ⊢
        have hst_sz : dnfSize st.dnf = 2 * rest.length + 1 := dnfSize_clauseToDNF rest
        rw [hcons, hst_sz, List.length_cons]
        have hmul : rest.length * (2 * rest.length + 1) ≤ rest.length * (2 * (rest.length + 1) + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have hadd : (rest.length + 1) * (2 * (rest.length + 1) + 1) =
            rest.length * (2 * (rest.length + 1) + 1) + (2 * (rest.length + 1) + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega

/-- **Segerlind Lemma 12 (`Res(k)` Lifting to `permBlowupCNF`):**
Any `ResKProof k (orifyCNF m hm cnf)` (`1 ≤ k`) lifts to a `ResKProof k (permBlowupCNF m hm cnf)`
with identical conjunction width `k` and polynomial overhead in `p = segerlindPrime n m`. -/
theorem segerlind_lemma12_permBlowup_resK {n k m : Nat} (hk : 1 ≤ k) (hm : 1 ≤ m) {cnf : CNF n}
    (π : ResKProof k (orifyCNF m hm cnf)) :
    let p := segerlindPrime n m
    ∃ π' : ResKProof k (permBlowupCNF m hm cnf),
      π'.lineCount ≤ (p - 1) * p * π.lineCount + (p - 1) * p + 2 ∧
      π'.symbolSize ≤ (p - 1) * p * (π.symbolSize + 2 * π.lineCount) +
        ((p - 1) * p + 2) * (2 * ((p - 1) * p) + 1) + 2 := by
  intro p
  let allPairs : List (Fin (p - 1) × Fin p) :=
    (List.finRange (p - 1)).flatMap fun a => (List.finRange p).map fun b => (a, b)
  have hallPairs_len : allPairs.length = (p - 1) * p := by
    dsimp only [allPairs]
    have haux : ∀ xs : List (Fin (p - 1)),
        (xs.flatMap fun a => (List.finRange p).map fun b => (a, b)).length = xs.length * p := by
      intro xs
      induction xs with
      | nil => simp
      | cons a as ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
            List.length_cons, Nat.add_mul, Nat.one_mul, ih]; omega
    rw [haux, List.length_finRange]
  have hblocks : ∀ (ps : List (Fin (p - 1) × Fin p)) (b : ResKBuilder k (permBlowupCNF m hm cnf)),
      ∃ (b' : ResKBuilder k (permBlowupCNF m hm cnf)) (ext : List (ResKStep (segNumVars n m))),
        b'.steps = b.steps ++ ext ∧
        ext.length = ps.length * π.lineCount ∧
        resKStepsSymbolSize ext = ps.length * (resKStepsSymbolSize π.steps + 2 * π.lineCount) ∧
        (∀ ab ∈ ps, ∃ i : Nat, b'.derived[i]? = some [[⟨segSelVar n m ab.1 ab.2, false⟩]]) := by
    intro ps
    induction ps with
    | nil =>
        intro b
        exact ⟨b, [], (List.append_nil _).symm, by simp, by simp [resKStepsSymbolSize], fun _ h => by cases h⟩
    | cons ab rest ih =>
        intro b
        obtain ⟨b1, ext1, i1, hsteps1, hlen1, hsym1, hder1⟩ :=
          liftGuardProofBlock hk (segVarMap n m ab.1 ab.2) ⟨segSelVar n m ab.1 ab.2, false⟩
            (fun c hc => permBlockClause_mem m hm ab.1 ab.2 hc) π b
        obtain ⟨b2, ext2, hsteps2, hlen2, hsym2, hder2⟩ := ih b1
        refine ⟨b2, ext1 ++ ext2, ?_, ?_, ?_, ?_⟩
        · rw [hsteps2, hsteps1, List.append_assoc]
        · rw [List.length_append, hlen1, hlen2, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
        · rw [ResKCoreAndHierarchy.resKStepsSymbolSize_append, hsym1, hsym2, List.length_cons,
            Nat.add_mul, Nat.one_mul]; omega
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hrest
          · exact ⟨i1, ResKBuilder.get_mono hsteps2 hder1⟩
          · exact hder2 x hrest
  obtain ⟨bBlk, extBlk, hstepsBlk, hlenBlk, hsymBlk, hderBlk⟩ :=
    hblocks allPairs (ResKBuilder.empty k (permBlowupCNF m hm cnf))
  have hbBlk_eq : bBlk.steps = extBlk := by simpa [ResKBuilder.empty] using hstepsBlk
  let stSel : ResKStep (segNumVars n m) := .axiomClause (segSelAnyClause n m)
  have hsvSel : stSel.isValid k (permBlowupCNF m hm cnf) bBlk.derived = true := by
    simp only [stSel, ResKStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hk, segSelAnyClause_mem m hm cnf⟩
  let pSel := bBlk.push stSel hsvSel
  have hnegSel : ∀ l ∈ segSelAnyClause n m,
      ∃ j : Nat, pSel.1.1.derived[j]? = some [[negLit l]] := by
    intro l hl
    obtain ⟨a, _, hl1⟩ := List.mem_flatMap.mp hl
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hl1
    have hab : (a, b) ∈ allPairs :=
      List.mem_flatMap.mpr ⟨a, List.mem_finRange a, List.mem_map_of_mem (List.mem_finRange b)⟩
    obtain ⟨i, hi⟩ := hderBlk (a, b) hab
    exact ⟨i, ResKBuilder.get_mono pSel.2.1 hi⟩
  obtain ⟨bCut, extCut, iEmpty, hstepsCut, hlenCut, hsymCut, hEmpty⟩ :=
    cutSelectorList hk (segSelAnyClause n m) pSel.1.1 pSel.1.2 pSel.2.2.2 hnegSel
  let stEnd : ResKStep (segNumVars n m) := .weaken iEmpty []
  have hsvEnd : stEnd.isValid k (permBlowupCNF m hm cnf) bCut.derived = true := by
    dsimp only [stEnd, ResKStep.isValid]; rw [hEmpty]; rfl
  let pEnd := bCut.push stEnd hsvEnd
  have hne : pEnd.1.1.steps ≠ [] := by
    rw [pEnd.2.1]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
  have hlast : (pEnd.1.1.steps.getLast hne).dnf = [] := by
    rw [List.getLast_eq_getElem]
    simp only [pEnd.2.1, List.length_append, List.length_singleton, Nat.add_sub_cancel]
    rw [List.getElem_append_right (by omega)]
    simp [stEnd, ResKStep.dnf]
  let π' := pEnd.1.1.toProof hne hlast
  have hsel_len : (segSelAnyClause n m).length = (p - 1) * p := by
    dsimp only [segSelAnyClause]
    have haux : ∀ xs : List (Fin (p - 1)),
        (xs.flatMap fun a => (List.finRange p).map fun b =>
          (⟨segSelVar n m a b, true⟩ : Lit (segNumVars n m))).length = xs.length * p := by
      intro xs
      induction xs with
      | nil => simp
      | cons a as ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
            List.length_cons, Nat.add_mul, Nat.one_mul, ih]; omega
    rw [haux, List.length_finRange]
  refine ⟨π', ?_, ?_⟩
  · dsimp only [π', ResKProof.lineCount, ResKBuilder.toProof]
    rw [pEnd.2.1, hstepsCut, pSel.2.1, hbBlk_eq]
    simp only [List.length_append, List.length_singleton, hlenBlk, hallPairs_len, hlenCut, hsel_len,
      ResKProof.lineCount]
    omega
  · dsimp only [π', ResKProof.symbolSize, ResKBuilder.toProof]
    rw [pEnd.2.1, hstepsCut, pSel.2.1, hbBlk_eq,
      ResKCoreAndHierarchy.resKStepsSymbolSize_append,
      ResKCoreAndHierarchy.resKStepsSymbolSize_append,
      ResKCoreAndHierarchy.resKStepsSymbolSize_append, hsymBlk, hallPairs_len]
    have hstSel_sz : resKStepsSymbolSize [stSel] = 2 * ((p - 1) * p) + 1 := by
      change dnfSize (clauseToDNF (segSelAnyClause n m)) = 2 * ((p - 1) * p) + 1
      rw [dnfSize_clauseToDNF, hsel_len]
    have hstEnd_sz : resKStepsSymbolSize [stEnd] = 1 := rfl
    rw [hstSel_sz, hstEnd_sz]
    rw [hsel_len] at hsymCut
    have hpi_sym : resKStepsSymbolSize π.steps ≤ π.symbolSize := by
      dsimp only [ResKProof.symbolSize]; omega
    have hmul_pi : (p - 1) * p * (resKStepsSymbolSize π.steps + 2 * π.lineCount) ≤
        (p - 1) * p * (π.symbolSize + 2 * π.lineCount) :=
      Nat.mul_le_mul_left _ (by omega)
    have hmul_sel : (p - 1) * p * (2 * ((p - 1) * p) + 1) + (2 * ((p - 1) * p) + 1) ≤
        ((p - 1) * p + 2) * (2 * ((p - 1) * p) + 1) := by
      rw [Nat.add_mul]
      have : 2 * (2 * ((p - 1) * p) + 1) = (2 * ((p - 1) * p) + 1) + (2 * ((p - 1) * p) + 1) := by omega
      omega
    dsimp only [ResKProof.symbolSize] at hmul_pi ⊢
    omega

/-- **Segerlind Lemma 12 (`DAGRes` Lifting to `permBlowupCNF`):**
Any `DAGResProof (orifyCNF m hm cnf)` lifts to a `DAGResProof (permBlowupCNF m hm cnf)` of size
`≤ (p - 1) * p * δ.size + (p - 1) * p + 2`. -/
theorem segerlind_lemma12_permBlowup_dagRes {n m : Nat} (hm : 1 ≤ m) {cnf : CNF n}
    (δ : DAGResProof (orifyCNF m hm cnf)) :
    let p := segerlindPrime n m
    ∃ δ' : DAGResProof (permBlowupCNF m hm cnf),
      δ'.size ≤ (p - 1) * p * δ.size + (p - 1) * p + 2 := by
  intro p
  let prf1 := dagRes_to_res1_exact δ
  obtain ⟨π', hlc, _⟩ := segerlind_lemma12_permBlowup_resK (Nat.le_refl 1) hm prf1
  obtain ⟨δ', hδ'⟩ := res1_to_dagRes π'
  rw [dagRes_to_res1_exact_lineCount δ] at hlc
  exact ⟨δ', Nat.le_trans hδ' hlc⟩

/-! ### Segerlind Reordering Lemma 14: Exact `ZMod p` Second-Moment Block Embedding -/

private theorem seg_discrete_ivt (N K : Nat) {f : Nat → Nat}
    (h0 : f 0 ≤ K) (hN : K ≤ f N) (hstep : ∀ i, f (i + 1) ≤ f i + 1) :
    ∃ T : Nat, T ≤ N ∧ f T = K := by
  induction N with
  | zero => exact ⟨0, le_rfl, le_antisymm h0 hN⟩
  | succ N ih =>
      rcases le_or_gt K (f N) with hle | hgt
      · obtain ⟨T, hTN, hT⟩ := ih hle
        exact ⟨T, Nat.le_succ_of_le hTN, hT⟩
      · have hs := hstep N
        exact ⟨N + 1, le_rfl, by omega⟩

private theorem seg_exists_rank_threshold {n m : Nat} (τ : Equiv.Perm (Fin (segNumVars n m)))
    (K : Nat) (hK : K ≤ segerlindPrime n m) :
    ∃ T : Nat, T ≤ segNumVars n m ∧
      (Finset.univ.filter fun y : Fin (segerlindPrime n m) =>
        (τ.symm (segSlotVar n m y)).val < T).card = K := by
  let cnt (T : Nat) : Nat :=
    (Finset.univ.filter fun y : Fin (segerlindPrime n m) =>
      (τ.symm (segSlotVar n m y)).val < T).card
  have h0 : cnt 0 ≤ K := by simp [cnt]
  have hN : K ≤ cnt (segNumVars n m) := by
    have : (Finset.univ.filter fun y : Fin (segerlindPrime n m) =>
        (τ.symm (segSlotVar n m y)).val < segNumVars n m) = Finset.univ := by
      ext y; simp
    simp [cnt, hK]
  have hstep : ∀ T, cnt (T + 1) ≤ cnt T + 1 := by
    intro T
    have hsub : (Finset.univ.filter fun y : Fin (segerlindPrime n m) =>
          (τ.symm (segSlotVar n m y)).val < T + 1) ⊆
        (Finset.univ.filter fun y : Fin (segerlindPrime n m) =>
          (τ.symm (segSlotVar n m y)).val < T) ∪
        (Finset.univ.filter fun y : Fin (segerlindPrime n m) =>
          (τ.symm (segSlotVar n m y)).val = T) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hy ⊢
      omega
    have hle1 : (Finset.univ.filter fun y : Fin (segerlindPrime n m) =>
        (τ.symm (segSlotVar n m y)).val = T).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
      exact segSlotVar_inj (τ.symm.injective (Fin.ext (hy₁.trans hy₂.symm)))
    exact le_trans (Finset.card_le_card hsub)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left hle1 _))
  exact seg_discrete_ivt (segNumVars n m) K h0 hN hstep

private theorem seg_zmod_first_moment (p : Nat) [Fact (Nat.Prime p)]
    (S : Finset (ZMod p)) (z : ZMod p) :
    ∑ ab ∈ (Finset.univ.erase (0 : ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p)),
      (if ab.1 * z + ab.2 ∈ S then (1 : Nat) else 0) = (p - 1) * S.card := by
  rw [Finset.sum_product]
  have hinner : ∀ a : ZMod p,
      ∑ b : ZMod p, (if a * z + b ∈ S then (1 : Nat) else 0) = S.card := by
    intro a
    rw [← Finset.sum_filter]
    have hcard : (Finset.univ.filter fun b : ZMod p => a * z + b ∈ S).card = S.card := by
      refine Finset.card_bij (fun b _ => a * z + b)
        (fun b hb => (Finset.mem_filter.mp hb).2)
        (fun _ _ _ _ h => add_left_cancel h)
        (fun y hy => ⟨y - a * z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩,
          by rw [add_comm, sub_add_cancel]⟩)
    simp [hcard]
  simp_rw [hinner, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, ZMod.card, smul_eq_mul]

private theorem seg_zmod_second_moment (p : Nat) [Fact (Nat.Prime p)]
    (S : Finset (ZMod p)) {z₁ z₂ : ZMod p} (hz : z₁ ≠ z₂) :
    ∑ ab ∈ (Finset.univ.erase (0 : ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p)),
      (if ab.1 * z₁ + ab.2 ∈ S then (1 : Nat) else 0) *
      (if ab.1 * z₂ + ab.2 ∈ S then (1 : Nat) else 0) = S.card * (S.card - 1) := by
  let pairs := (Finset.univ.erase (0 : ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p))
  let offAll := (Finset.univ ×ˢ (Finset.univ : Finset (ZMod p))).filter fun yy : ZMod p × ZMod p =>
    yy.1 ≠ yy.2
  have hbij : ∑ ab ∈ pairs,
        (if ab.1 * z₁ + ab.2 ∈ S then (1 : Nat) else 0) *
        (if ab.1 * z₂ + ab.2 ∈ S then (1 : Nat) else 0) =
      ∑ yy ∈ offAll,
        (if yy.1 ∈ S then (1 : Nat) else 0) * (if yy.2 ∈ S then (1 : Nat) else 0) := by
    refine Finset.sum_bij (fun ab _ => (ab.1 * z₁ + ab.2, ab.1 * z₂ + ab.2))
      (fun ab hab => ?_) (fun ab₁ _ ab₂ _ heq => ?_) (fun yy hyy => ?_) (fun _ _ => rfl)
    · simp only [pairs, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true] at hab
      simp only [offAll, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      intro heq
      have h0 : ab.1 * (z₁ - z₂) = 0 := by linear_combination heq
      rcases mul_eq_zero.mp h0 with ha0 | hz0
      · exact hab ha0
      · exact hz (sub_eq_zero.mp hz0)
    · have h1 : ab₁.1 * z₁ + ab₁.2 = ab₂.1 * z₁ + ab₂.2 := congrArg Prod.fst heq
      have h2 : ab₁.1 * z₂ + ab₁.2 = ab₂.1 * z₂ + ab₂.2 := congrArg Prod.snd heq
      have hdiff : (ab₁.1 - ab₂.1) * (z₁ - z₂) = 0 := by linear_combination h1 - h2
      have ha : ab₁.1 = ab₂.1 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hz))
      have hb : ab₁.2 = ab₂.2 := by linear_combination h1 - z₁ * ha
      exact Prod.ext ha hb
    · simp only [offAll, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hyy
      let a := (yy.1 - yy.2) * (z₁ - z₂)⁻¹
      let b := yy.1 - a * z₁
      have hz0 : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hz
      have ha0 : a ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hyy) (inv_ne_zero hz0)
      refine ⟨(a, b), by simp [pairs, ha0], Prod.ext (by dsimp [b]; ring) ?_⟩
      dsimp [a, b]
      calc (yy.1 - yy.2) * (z₁ - z₂)⁻¹ * z₂ + (yy.1 - (yy.1 - yy.2) * (z₁ - z₂)⁻¹ * z₁)
          = yy.1 - (yy.1 - yy.2) * ((z₁ - z₂) * (z₁ - z₂)⁻¹) := by ring
        _ = yy.1 - (yy.1 - yy.2) * 1 := by rw [mul_inv_cancel₀ hz0]
        _ = yy.2 := by ring
  rw [hbij]
  have hsum : ∑ yy ∈ offAll,
        (if yy.1 ∈ S then (1 : Nat) else 0) * (if yy.2 ∈ S then (1 : Nat) else 0) =
      ((S ×ˢ S).filter fun yy => yy.1 ≠ yy.2).card := by
    have hsplit : ∀ yy : ZMod p × ZMod p,
        (if yy.1 ∈ S then (1 : Nat) else 0) * (if yy.2 ∈ S then 1 else 0) =
          if yy ∈ S ×ˢ S then 1 else 0 := fun ⟨y₁, y₂⟩ => by
      by_cases h1 : y₁ ∈ S <;> by_cases h2 : y₂ ∈ S <;> simp [h1, h2]
    simp_rw [hsplit, Finset.sum_boole, Nat.cast_id]
    exact congrArg Finset.card (by
      ext ⟨y₁, y₂⟩
      simp only [Finset.mem_filter, offAll, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hne, h1, h2⟩ => ⟨⟨h1, h2⟩, hne⟩, fun ⟨⟨h1, h2⟩, hne⟩ => ⟨hne, h1, h2⟩⟩)
  rw [hsum]
  let diagS := (S ×ˢ S).filter fun yy : ZMod p × ZMod p => yy.1 = yy.2
  have hdiag : diagS.card = S.card :=
    Finset.card_bij (fun yy _ => yy.1)
      (fun yy hy => by simp only [diagS, Finset.mem_filter, Finset.mem_product] at hy; exact hy.1.1)
      (fun yy₁ hy₁ yy₂ hy₂ h => by
        simp only [diagS, Finset.mem_filter] at hy₁ hy₂
        exact Prod.ext h (hy₁.2.symm.trans (h.trans hy₂.2)))
      (fun y hy => ⟨(y, y), by simp [diagS, hy], rfl⟩)
  have hpart : ((S ×ˢ S).filter fun yy => yy.1 ≠ yy.2).card + diagS.card = (S ×ˢ S).card := by
    rw [← Finset.card_union_of_disjoint]
    · exact congrArg Finset.card (by
        ext ⟨y₁, y₂⟩
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, diagS]
        exact ⟨fun h => h.elim And.left And.left,
          fun h => (em (y₁ = y₂)).elim (fun e => Or.inr ⟨h, e⟩) (fun e => Or.inl ⟨h, e⟩)⟩)
    · rw [Finset.disjoint_left]
      intro yy h1 h2; simp only [Finset.mem_filter, diagS] at h1 h2; exact h1.2 h2.2
  rw [hdiag, Finset.card_product] at hpart
  rcases Nat.eq_zero_or_pos S.card with hs0 | hspos
  · simp [hs0] at hpart ⊢; exact hpart
  · have hmul : S.card * (S.card - 1) + S.card = S.card * S.card := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hspos]
    omega

private theorem seg_chebyshev_block_bound {n m : Nat} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (S : Finset (ZMod (segerlindPrime n m))) (hS_pos : 1 ≤ S.card) (v : Fin n) :
    let p := segerlindPrime n m
    let pairs := (Finset.univ.erase (0 : ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p))
    let bad := pairs.filter fun ab =>
      ((Finset.univ : Finset (Fin m)).filter fun j =>
        ab.1 * ((v.val * m + j.val : Nat) : ZMod p) + ab.2 ∈ S).card = 0
    bad.card * (m * S.card) ≤ p ^ 3 := by
  intro p pairs bad
  have hp_ge := segerlindPrime_ge n m
  have hp5 : 5 ≤ p := le_trans (Nat.le_max_left 5 (n * m)) hp_ge
  have hnm_le_p : n * m ≤ p := le_trans (Nat.le_max_right 5 (n * m)) hp_ge
  have hm_le_p : m ≤ p := le_trans (Nat.le_mul_of_pos_left m hn) hnm_le_p
  let ind (ab : ZMod p × ZMod p) (j : Fin m) : Nat :=
    if ab.1 * ((v.val * m + j.val : Nat) : ZMod p) + ab.2 ∈ S then 1 else 0
  let hit (ab : ZMod p × ZMod p) : Nat :=
    ((Finset.univ : Finset (Fin m)).filter fun j =>
      ab.1 * ((v.val * m + j.val : Nat) : ZMod p) + ab.2 ∈ S).card
  have hhit_eq : ∀ ab, hit ab = ∑ j : Fin m, ind ab j := fun ab => by
    simp [hit, ind, Finset.sum_boole]
  have hsum1 : ∑ ab ∈ pairs, hit ab = m * (p - 1) * S.card := by
    simp_rw [hhit_eq]; rw [Finset.sum_comm]
    have hinner : ∀ j : Fin m, ∑ ab ∈ pairs, ind ab j = (p - 1) * S.card :=
      fun j => seg_zmod_first_moment p S _
    simp_rw [hinner, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.mul_assoc]
  have hsum2 : ∑ ab ∈ pairs, (hit ab) ^ 2 =
      m * (p - 1) * S.card + m * (m - 1) * S.card * (S.card - 1) := by
    have hrew : ∀ ab, (hit ab) ^ 2 = ∑ j₁ : Fin m, ∑ j₂ : Fin m, ind ab j₁ * ind ab j₂ := fun ab => by
      rw [Nat.pow_two, hhit_eq, Finset.sum_mul_sum]
    simp_rw [hrew]; rw [Finset.sum_comm]
    have hdiag : ∀ j₁ : Fin m,
        ∑ ab ∈ pairs, ∑ j₂ : Fin m, ind ab j₁ * ind ab j₂ =
          (p - 1) * S.card + (m - 1) * (S.card * (S.card - 1)) := by
      intro j₁; rw [Finset.sum_comm]
      have hterm : ∀ j₂ : Fin m,
          ∑ ab ∈ pairs, ind ab j₁ * ind ab j₂ =
            if j₁ = j₂ then (p - 1) * S.card else S.card * (S.card - 1) := by
        intro j₂
        by_cases heq : j₁ = j₂
        · subst heq; simp only [↓reduceIte]
          have hsq : ∀ ab, ind ab j₁ * ind ab j₁ = ind ab j₁ := fun ab => by
            dsimp only [ind]; split_ifs <;> rfl
          simp_rw [hsq]; exact seg_zmod_first_moment p S _
        · simp only [heq, ↓reduceIte]
          have hlt1 : v.val * m + j₁.val < p :=
            lt_of_lt_of_le (orifyVar n m v j₁).isLt hnm_le_p
          have hlt2 : v.val * m + j₂.val < p :=
            lt_of_lt_of_le (orifyVar n m v j₂).isLt hnm_le_p
          have hzne : ((v.val * m + j₁.val : Nat) : ZMod p) ≠
              ((v.val * m + j₂.val : Nat) : ZMod p) := by
            intro hzeq
            have hv1 : ZMod.val ((v.val * m + j₁.val : Nat) : ZMod p) = v.val * m + j₁.val := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1]
            have hv2 : ZMod.val ((v.val * m + j₂.val : Nat) : ZMod p) = v.val * m + j₂.val := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt2]
            have hc : v.val * m + j₁.val = v.val * m + j₂.val := by rw [← hv1, ← hv2, hzeq]
            exact heq (Fin.ext (by omega))
          exact seg_zmod_second_moment p S hzne
      simp_rw [hterm]
      have hsplit : ∑ j₂ : Fin m, (if j₁ = j₂ then (p - 1) * S.card else S.card * (S.card - 1)) =
          (p - 1) * S.card + ∑ j₂ ∈ Finset.univ.erase j₁, S.card * (S.card - 1) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁)]
        simp only [↓reduceIte, Nat.add_left_cancel_iff]
        exact Finset.sum_congr rfl fun j₂ hj₂ => by simp [(Finset.mem_erase.mp hj₂).1.symm]
      rw [hsplit, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₁),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    simp_rw [hdiag, Finset.sum_const, Finset.card_fin, smul_eq_mul, Nat.mul_add, Nat.mul_assoc]
  have hpairs_card : pairs.card = (p - 1) * p := by
    simp [pairs, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), ZMod.card]
  have hS_le_p : S.card ≤ p := by have := S.card_le_univ; rwa [ZMod.card] at this
  have hvar_z : (∑ ab ∈ pairs, ((p : Int) * (hit ab : Int) - (m * S.card : Int)) ^ 2) =
      (p : Int) * (m : Int) * (S.card : Int) * ((p : Int) - m) * ((p : Int) - S.card) := by
    have hexp : ∀ ab, ((p : Int) * (hit ab : Int) - (m * S.card : Int)) ^ 2 =
        (p : Int) ^ 2 * (hit ab : Int) ^ 2 -
        2 * (p : Int) * (m : Int) * (S.card : Int) * (hit ab : Int) +
        (m : Int) ^ 2 * (S.card : Int) ^ 2 := fun ab => by ring
    have hexp_sum : (∑ ab ∈ pairs, ((p : Int) * (hit ab : Int) - (m * S.card : Int)) ^ 2) =
        (p : Int) ^ 2 * (∑ ab ∈ pairs, (hit ab : Int) ^ 2) -
        2 * (p : Int) * (m : Int) * (S.card : Int) * (∑ ab ∈ pairs, (hit ab : Int)) +
        (pairs.card : Int) * ((m : Int) ^ 2 * (S.card : Int) ^ 2) := by
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]
    have hz1 : (∑ ab ∈ pairs, (hit ab : Int)) = ((m * (p - 1) * S.card : Nat) : Int) := by
      exact_mod_cast hsum1
    have hz2 : (∑ ab ∈ pairs, (hit ab : Int) ^ 2) =
        ((m * (p - 1) * S.card + m * (m - 1) * S.card * (S.card - 1) : Nat) : Int) := by
      exact_mod_cast hsum2
    rw [hexp_sum, hz1, hz2, hpairs_card]
    have hp1 : ((p - 1 : Nat) : Int) = (p : Int) - 1 := by omega
    have hm1 : ((m - 1 : Nat) : Int) = (m : Int) - 1 := by omega
    have hS1 : ((S.card - 1 : Nat) : Int) = (S.card : Int) - 1 := by omega
    push_cast; rw [hp1, hm1, hS1]; ring
  have hbad_le : ((bad.card : Nat) : Int) * ((m : Int) * (S.card : Int)) ^ 2 ≤
      ∑ ab ∈ pairs, ((p : Int) * (hit ab : Int) - (m * S.card : Int)) ^ 2 := by
    have h1 : ∑ ab ∈ bad, ((p : Int) * (hit ab : Int) - (m * S.card : Int)) ^ 2 ≤
        ∑ ab ∈ pairs, ((p : Int) * (hit ab : Int) - (m * S.card : Int)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hterm : ∀ ab ∈ bad, ((p : Int) * (hit ab : Int) - (m * S.card : Int)) ^ 2 =
        ((m : Int) * (S.card : Int)) ^ 2 := fun ab hab => by
      rw [show hit ab = 0 from (Finset.mem_filter.mp hab).2, Int.ofNat_zero, mul_zero,
        zero_sub, neg_sq]
    have h2 : ∑ ab ∈ bad, ((p : Int) * (hit ab : Int) - (m * S.card : Int)) ^ 2 =
        ((bad.card : Nat) : Int) * ((m : Int) * (S.card : Int)) ^ 2 := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    omega
  rw [hvar_z] at hbad_le
  have hvar_nat : bad.card * (m * S.card) ^ 2 ≤ p * m * S.card * (p - m) * (p - S.card) := by
    have hp_m : ((p - m : Nat) : Int) = (p : Int) - m := by omega
    have hp_S : ((p - S.card : Nat) : Int) = (p : Int) - S.card := by omega
    have := hbad_le; rw [← hp_m, ← hp_S] at this; exact_mod_cast this
  have hpm : p - m ≤ p := Nat.sub_le p m
  have hpS : p - S.card ≤ p := Nat.sub_le p S.card
  have hmS_pos : 0 < m * S.card := Nat.mul_pos hm hS_pos
  have hcomb : (bad.card * (m * S.card)) * (m * S.card) ≤ p ^ 3 * (m * S.card) :=
    calc (bad.card * (m * S.card)) * (m * S.card) = bad.card * (m * S.card) ^ 2 := by ring
      _ ≤ p * m * S.card * (p - m) * (p - S.card) := hvar_nat
      _ ≤ p * m * S.card * p * p := by gcongr
      _ = p ^ 3 * (m * S.card) := by ring
  exact Nat.le_of_mul_le_mul_right hcomb hmS_pos

/-- **Segerlind Reordering Lemma 14 (Order-Preserving Affine Block Embedding):**
For any `n ≥ 1`, `m ≥ 4 * n ^ 2`, nonempty `cnf : CNF n`, target ordering `π_target : Equiv.Perm (Fin n)`,
and arbitrary ordering `τ : Equiv.Perm (Fin (segNumVars n m))`, there exist an injective embedding
`emb : Fin n → Fin (segNumVars n m)`, base assignment `base : Assignment (segNumVars n m)`, and
clause map `mapClause : Clause (segNumVars n m) → Clause n` such that `emb` strictly reflects
`τ`-order into `π_target`-order and every clause of `permBlowupCNF m hm cnf` is semantically
implied under `liftAssign emb base` by its image `mapClause C ∈ cnf`. -/
theorem segerlind_reordering_lemma14_exists_emb {n m : Nat} (hn : 1 ≤ n) (hm : 4 * n ^ 2 ≤ m)
    {cnf : CNF n} (hcnf_ne : cnf ≠ [])
    (π_target : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin (segNumVars n m))) :
    let hm1 : 1 ≤ m := by
      have : 1 ≤ n ^ 2 := Nat.pow_pos hn; omega
    ∃ (emb : Fin n → Fin (segNumVars n m)) (base : Assignment (segNumVars n m))
      (mapClause : Clause (segNumVars n m) → Clause n),
      Function.Injective emb ∧
      (∀ u v : Fin n, (τ.symm (emb u)).val < (τ.symm (emb v)).val →
        (π_target.symm u).val < (π_target.symm v).val) ∧
      (∀ C ∈ permBlowupCNF m hm1 cnf, mapClause C ∈ cnf ∧
        ∀ x : Assignment n, (mapClause C).eval x = true → C.eval (liftAssign emb base x) = true) := by
  intro hm1
  let p := segerlindPrime n m
  let q := p / n
  have hp_ge := segerlindPrime_ge n m
  have hp5 : 5 ≤ p := le_trans (Nat.le_max_left 5 (n * m)) hp_ge
  have hnm_le_p : n * m ≤ p := le_trans (Nat.le_max_right 5 (n * m)) hp_ge
  have hq_ge_m : m ≤ q := by
    have : n * m ≤ p := hnm_le_p
    exact (Nat.le_div_iff_mul_le hn).mpr (by rw [Nat.mul_comm]; exact this)
  have hq_pos : 1 ≤ q := le_trans hm1 hq_ge_m
  have hT_ex : ∀ r : Fin (n + 1), ∃ T : Nat, T ≤ segNumVars n m ∧
      (Finset.univ.filter fun y : Fin p => (τ.symm (segSlotVar n m y)).val < T).card = r.val * q :=
    fun r => seg_exists_rank_threshold τ (r.val * q) (by
      calc r.val * q ≤ n * q := Nat.mul_le_mul_right q (Nat.le_of_lt_succ r.isLt)
        _ ≤ p := Nat.mul_div_le p n)
  let T : Fin (n + 1) → Nat := fun r => Classical.choose (hT_ex r)
  have hT_card : ∀ r : Fin (n + 1),
      (Finset.univ.filter fun y : Fin p => (τ.symm (segSlotVar n m y)).val < T r).card = r.val * q :=
    fun r => (Classical.choose_spec (hT_ex r)).2
  have hT_mono : ∀ r₁ r₂ : Fin (n + 1), r₁.val < r₂.val → T r₁ < T r₂ := by
    intro r₁ r₂ hlt
    by_contra hge
    have hle : T r₂ ≤ T r₁ := Nat.le_of_not_lt hge
    have hsub : (Finset.univ.filter fun y : Fin p => (τ.symm (segSlotVar n m y)).val < T r₂) ⊆
        (Finset.univ.filter fun y : Fin p => (τ.symm (segSlotVar n m y)).val < T r₁) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; omega
    have hcard := Finset.card_le_card hsub
    rw [hT_card r₂, hT_card r₁] at hcard
    have hstrict : r₁.val * q < r₂.val * q := Nat.mul_lt_mul_of_pos_right hlt hq_pos
    omega
  let S (k : Fin n) : Finset (ZMod p) :=
    Finset.univ.filter fun z =>
      T ⟨k.val, by omega⟩ ≤ (τ.symm (segSlotVar n m ⟨z.val, ZMod.val_lt z⟩)).val ∧
      (τ.symm (segSlotVar n m ⟨z.val, ZMod.val_lt z⟩)).val < T ⟨k.val + 1, by omega⟩
  have hS_card : ∀ k : Fin n, (S k).card = q := by
    intro k
    let L := Finset.univ.filter fun y : Fin p => (τ.symm (segSlotVar n m y)).val < T ⟨k.val, by omega⟩
    let U := Finset.univ.filter fun y : Fin p => (τ.symm (segSlotVar n m y)).val < T ⟨k.val + 1, by omega⟩
    let B := Finset.univ.filter fun y : Fin p =>
      T ⟨k.val, by omega⟩ ≤ (τ.symm (segSlotVar n m y)).val ∧
      (τ.symm (segSlotVar n m y)).val < T ⟨k.val + 1, by omega⟩
    have hTlt : T ⟨k.val, by omega⟩ < T ⟨k.val + 1, by omega⟩ := hT_mono _ _ (Nat.lt_succ_self _)
    have hdisj : Disjoint L B := Finset.disjoint_left.mpr fun y h1 h2 => by
      simp only [L, B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hunion : L ∪ B = U := by
      ext y; simp only [L, B, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hB_card : B.card = q := by
      have h1 : L.card + B.card = U.card := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
      rw [hT_card ⟨k.val, by omega⟩, hT_card ⟨k.val + 1, by omega⟩] at h1
      dsimp only at h1; rw [Nat.add_mul, Nat.one_mul] at h1; omega
    rw [← hB_card]
    refine Finset.card_bij (fun z _ => (⟨z.val, ZMod.val_lt z⟩ : Fin p))
      (fun z hz => by simpa [S, B] using hz)
      (fun _ _ _ _ h => ZMod.val_injective p (congrArg Fin.val h))
      (fun y hy => ?_)
    have hvy : ((y.val : ZMod p)).val = y.val := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt y.isLt]
    refine ⟨(y.val : ZMod p), ?_, Fin.ext hvy⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hfin : (⟨ZMod.val (y.val : ZMod p), ZMod.val_lt _⟩ : Fin p) = y := Fin.ext hvy
    rw [congrArg (fun u : Fin p => (τ.symm (segSlotVar n m u)).val) hfin]
    exact (Finset.mem_filter.mp hy).2
  let pairs := (Finset.univ.erase (0 : ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p))
  let badK (k : Fin n) := pairs.filter fun ab =>
    ((Finset.univ : Finset (Fin m)).filter fun j =>
      ab.1 * (((π_target k).val * m + j.val : Nat) : ZMod p) + ab.2 ∈ S k).card = 0
  let badAll := Finset.univ.biUnion badK
  have hpairs_card : pairs.card = (p - 1) * p := by
    simp [pairs, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), ZMod.card]
  have hbad_lt : badAll.card * (m * q) < pairs.card * (m * q) := by
    have h1 : badAll.card * (m * q) ≤ ∑ k : Fin n, (badK k).card * (m * q) := by
      rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ Finset.card_biUnion_le
    have h2 : ∑ k : Fin n, (badK k).card * (m * q) ≤ n * p ^ 3 :=
      calc ∑ k : Fin n, (badK k).card * (m * q)
          ≤ ∑ _k : Fin n, p ^ 3 := Finset.sum_le_sum fun k _ => by
            have hb := seg_chebyshev_block_bound hn hm1 (S k) (by rw [hS_card k]; exact hq_pos) (π_target k)
            rwa [hS_card k] at hb
        _ = n * p ^ 3 := by simp
    have hp_ge_4n : 4 * n ≤ p := by
      have h1' : 4 * n ≤ n * m := by
        have h4 : 4 * n ≤ 4 * n ^ 2 := by
          calc 4 * n = 4 * (n * 1) := by ring
            _ ≤ 4 * (n * n) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left n hn)
            _ = 4 * n ^ 2 := by ring
        calc 4 * n ≤ 4 * n ^ 2 := h4
          _ ≤ m := hm
          _ ≤ n * m := Nat.le_mul_of_pos_left m hn
      omega
    have h2nq : p < 2 * (n * q) := by
      have hdiv : n * q + p % n = p := Nat.div_add_mod p n
      have hmod : p % n < n := Nat.mod_lt p hn
      omega
    have h2p1 : p < 2 * (p - 1) := by omega
    have h4prod : p * p < 4 * (p - 1) * (n * q) :=
      calc p * p < (2 * (p - 1)) * (2 * (n * q)) := Nat.mul_lt_mul'' h2p1 h2nq
        _ = 4 * (p - 1) * (n * q) := by ring
    have hn2_lt : n ^ 2 * p ^ 2 < (p - 1) * m * (n * q) :=
      calc n ^ 2 * p ^ 2 = n ^ 2 * (p * p) := by ring
        _ < n ^ 2 * (4 * (p - 1) * (n * q)) := Nat.mul_lt_mul_of_pos_left h4prod (Nat.pow_pos hn)
        _ = (p - 1) * (4 * n ^ 2) * (n * q) := by ring
        _ ≤ (p - 1) * m * (n * q) := by gcongr
    have hnp2_lt : n * p ^ 2 < (p - 1) * m * q := by
      have hrew : n * (n * p ^ 2) < n * ((p - 1) * m * q) := by
        calc n * (n * p ^ 2) = n ^ 2 * p ^ 2 := by ring
          _ < (p - 1) * m * (n * q) := hn2_lt
          _ = n * ((p - 1) * m * q) := by ring
      exact Nat.lt_of_mul_lt_mul_left hrew
    have hnp3_lt : n * p ^ 3 < pairs.card * (m * q) := by
      rw [hpairs_card]
      calc n * p ^ 3 = (n * p ^ 2) * p := by ring
        _ < ((p - 1) * m * q) * p := Nat.mul_lt_mul_of_pos_right hnp2_lt (by omega)
        _ = (p - 1) * p * (m * q) := by ring
    exact lt_of_le_of_lt (le_trans h1 h2) hnp3_lt
  have hnonempty : (pairs \ badAll).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hsub := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    have hlt := Nat.lt_of_mul_lt_mul_right hbad_lt
    omega
  obtain ⟨⟨aZ, bZ⟩, hab⟩ := hnonempty
  have hab_pairs : (aZ, bZ) ∈ pairs := (Finset.mem_sdiff.mp hab).1
  have hab_not_bad : (aZ, bZ) ∉ badAll := (Finset.mem_sdiff.mp hab).2
  have ha_pos : 0 < aZ.val := Nat.pos_of_ne_zero fun h =>
    (by simp [pairs] at hab_pairs; exact hab_pairs : aZ ≠ 0) (ZMod.val_injective p (by simpa using h))
  let a : Fin (p - 1) := ⟨aZ.val - 1, by have := ZMod.val_lt aZ; omega⟩
  let b : Fin p := ⟨bZ.val, ZMod.val_lt bZ⟩
  have haff_eq : ∀ (v : Fin n) (j : Fin m),
      (aZ * ((v.val * m + j.val : Nat) : ZMod p) + bZ).val = (segAffineSlot n m a b v j).val := by
    intro v j
    dsimp only [segAffineSlot, segAffineIdx, orifyVar, a, b]
    rw [Nat.sub_add_cancel ha_pos]
    have hz : aZ * ((v.val * m + j.val : Nat) : ZMod p) + bZ =
        (((aZ.val * (v.val * m + j.val) + bZ.val : Nat)) : ZMod p) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hz, ZMod.val_natCast]
  have hj_ex : ∀ k : Fin n, ∃ j : Fin m,
      T ⟨k.val, by omega⟩ ≤ (τ.symm (segSlotVar n m (segAffineSlot n m a b (π_target k) j))).val ∧
      (τ.symm (segSlotVar n m (segAffineSlot n m a b (π_target k) j))).val <
        T ⟨k.val + 1, by omega⟩ := by
    intro k
    have hnot : (aZ, bZ) ∉ badK k := fun hm =>
      hab_not_bad (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hm⟩)
    have hpos : 0 < ((Finset.univ : Finset (Fin m)).filter fun j =>
        aZ * (((π_target k).val * m + j.val : Nat) : ZMod p) + bZ ∈ S k).card := by
      by_contra hc
      exact hnot (Finset.mem_filter.mpr ⟨hab_pairs, Nat.le_zero.mp (Nat.le_of_not_lt hc)⟩)
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    have hmem := (Finset.mem_filter.mp hj).2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have hfin : (⟨(aZ * (((π_target k).val * m + j.val : Nat) : ZMod p) + bZ).val, ZMod.val_lt _⟩ :
        Fin p) = segAffineSlot n m a b (π_target k) j := Fin.ext (haff_eq _ _)
    rw [hfin] at hmem
    exact ⟨j, hmem⟩
  let chosenJ (v : Fin n) : Fin m := Classical.choose (hj_ex (π_target.symm v))
  let emb (v : Fin n) : Fin (segNumVars n m) :=
    segSlotVar n m (segAffineSlot n m a b v (chosenJ v))
  have hemb_inj : Function.Injective emb := fun v₁ v₂ h =>
    (segAffineSlot_inj a b (segSlotVar_inj h)).1
  have hemb_block : ∀ v : Fin n,
      T ⟨(π_target.symm v).val, by omega⟩ ≤ (τ.symm (emb v)).val ∧
      (τ.symm (emb v)).val < T ⟨(π_target.symm v).val + 1, by omega⟩ := by
    intro v
    have hspec := Classical.choose_spec (hj_ex (π_target.symm v))
    have hpi : π_target (π_target.symm v) = v := π_target.apply_symm_apply v
    have hslot : segAffineSlot n m a b (π_target (π_target.symm v)) (chosenJ v) =
        segAffineSlot n m a b v (chosenJ v) := congrArg (fun u => segAffineSlot n m a b u (chosenJ v)) hpi
    dsimp only [emb]
    rw [← hslot]
    exact hspec
  have hmono : ∀ u v : Fin n, (τ.symm (emb u)).val < (τ.symm (emb v)).val →
      (π_target.symm u).val < (π_target.symm v).val := by
    intro u v hlt
    by_contra hge
    have hle : (π_target.symm v).val ≤ (π_target.symm u).val := Nat.le_of_not_lt hge
    rcases Nat.eq_or_lt_of_le hle with heq | hgt
    · have huv : u = v := π_target.symm.injective (Fin.ext heq.symm)
      subst huv; exact Nat.lt_irrefl _ hlt
    · have hu := (hemb_block u).1
      have hv := (hemb_block v).2
      have hTv_le_Tu : T ⟨(π_target.symm v).val + 1, by omega⟩ ≤ T ⟨(π_target.symm u).val, by omega⟩ := by
        rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hlt'
        · exact le_of_eq (congrArg T (Fin.ext heq))
        · exact le_of_lt (hT_mono _ _ hlt')
      omega
  let base : Assignment (segNumVars n m) := fun w => decide (w = segSelVar n m a b)
  let c0 : Clause n := cnf.head hcnf_ne
  have hc0_mem : c0 ∈ cnf := List.head_mem hcnf_ne
  let matchesChosen (cl : Clause n) (C : Clause (segNumVars n m)) : Bool :=
    decide (C ∈ (orifyClause n m hm1 cl).map (permBlockClause n m a b) ∧
      ∀ v : Fin n, ∀ j : Fin m,
        (⟨segSlotVar n m (segAffineSlot n m a b v j), false⟩ : Lit (segNumVars n m)) ∈ C →
        j = chosenJ v)
  let mapClause (C : Clause (segNumVars n m)) : Clause n :=
    (cnf.find? (fun cl => matchesChosen cl C)).getD c0
  refine ⟨emb, base, mapClause, hemb_inj, hmono, fun C hC => ?_⟩
  have hmem_map : mapClause C ∈ cnf := by
    dsimp only [mapClause]
    cases hf : cnf.find? (fun cl => matchesChosen cl C) with
    | none => exact hc0_mem
    | some cl => exact List.mem_of_find?_eq_some hf
  refine ⟨hmem_map, fun x hmap => ?_⟩
  have hbase_sel : ∀ (a' : Fin (p - 1)) (b' : Fin p),
      liftAssign emb base x (segSelVar n m a' b') = decide (a' = a ∧ b' = b) := by
    intro a' b'
    dsimp only [liftAssign, invEmb?]
    cases hf : (List.finRange n).find? (fun v => decide (emb v = segSelVar n m a' b')) with
    | some v =>
        have hps := List.find?_some hf
        exact False.elim (segSelVar_ne_segSlotVar a' b' _ (of_decide_eq_true hps).symm)
    | none =>
        dsimp only [base]
        by_cases h1 : a' = a ∧ b' = b
        · obtain ⟨rfl, rfl⟩ := h1; simp
        · have hne : segSelVar n m a' b' ≠ segSelVar n m a b := fun heq => h1 (segSelVar_inj heq)
          simp [h1, hne]
  have hlift_slot : ∀ (v : Fin n) (j : Fin m),
      liftAssign emb base x (segSlotVar n m (segAffineSlot n m a b v j)) =
        if j = chosenJ v then x v else false := by
    intro v j
    dsimp only [liftAssign, invEmb?]
    cases hf : (List.finRange n).find?
        (fun u => decide (emb u = segSlotVar n m (segAffineSlot n m a b v j))) with
    | some u =>
        have hps := List.find?_some hf
        have heq := segAffineSlot_inj a b (segSlotVar_inj (of_decide_eq_true hps))
        obtain ⟨rfl, hjeq⟩ := heq
        simp [hjeq.symm]
    | none =>
        by_cases hj : j = chosenJ v
        · exfalso
          exact (List.find?_eq_none.mp hf) v (List.mem_finRange v) (decide_eq_true (by simp [emb, hj]))
        · simp only [hj, ↓reduceIte]
          dsimp only [base]
          have hne : segSlotVar n m (segAffineSlot n m a b v j) ≠ segSelVar n m a b :=
            (segSelVar_ne_segSlotVar a b _).symm
          simp [hne]
  rcases List.mem_cons.mp hC with rfl | hrest
  · refine List.any_eq_true.mpr ⟨⟨segSelVar n m a b, true⟩, ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨a, List.mem_finRange a, List.mem_map_of_mem (List.mem_finRange b)⟩
    · dsimp only [Lit.eval]; rw [hbase_sel a b]; simp
  · obtain ⟨a', _, h1⟩ := List.mem_flatMap.mp hrest
    obtain ⟨b', _, h2⟩ := List.mem_flatMap.mp h1
    obtain ⟨co, hco, rfl⟩ := List.mem_map.mp h2
    by_cases hab' : a' = a ∧ b' = b
    · obtain ⟨rfl, rfl⟩ := hab'
      obtain ⟨cl, hcl, hco_in⟩ := List.mem_flatMap.mp hco
      by_cases hall : ∀ v : Fin n, ∀ j : Fin m,
          (⟨segSlotVar n m (segAffineSlot n m a b v j), false⟩ : Lit (segNumVars n m)) ∈
            permBlockClause n m a b co → j = chosenJ v
      · have hmatch_cl : matchesChosen cl (permBlockClause n m a b co) = true :=
          decide_eq_true ⟨List.mem_map_of_mem hco_in, hall⟩
        have hfind_some : ∃ cl', cnf.find? (fun c => matchesChosen c (permBlockClause n m a b co)) = some cl' := by
          cases hf : cnf.find? (fun c => matchesChosen c (permBlockClause n m a b co)) with
          | none => exact False.elim ((List.find?_eq_none.mp hf) cl hcl hmatch_cl)
          | some cl' => exact ⟨cl', rfl⟩
        obtain ⟨cl', hcl'⟩ := hfind_some
        have hmap_eq : mapClause (permBlockClause n m a b co) = cl' := by simp [mapClause, hcl']
        rw [hmap_eq] at hmap
        have hps := List.find?_some hcl'
        obtain ⟨hC_in, hall'⟩ := of_decide_eq_true hps
        obtain ⟨co', hco'_in, hC_eq⟩ := List.mem_map.mp hC_in
        obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hco'_in
        obtain ⟨ch, hch, rfl⟩ := List.mem_map.mp hG
        obtain ⟨lt, hlt_cl', hlt_ev⟩ := List.any_eq_true.mp hmap
        rcases lt with ⟨v, (_ | _)⟩
        · -- Negative literal `⟨v, false⟩ ∈ cl'` (`x v = false`)
          have hxv : x v = false := by simpa [Lit.eval] using hlt_ev
          have hv_neg : v ∈ negVarsOfDNF (clauseToDNF cl') :=
            mem_negVarsOfDNF_iff.mpr (List.mem_map.mpr ⟨⟨v, false⟩, hlt_cl', rfl⟩)
          have hkeys := (mem_allChoices_spec (orifySubst n m hm1) (negVarsOfDNF (clauseToDNF cl')) ch hch).1
          have hv_ch : v ∈ ch.map Prod.fst := hkeys.symm ▸ hv_neg
          obtain ⟨⟨w, T⟩, hp_ch, hw_eq⟩ := List.mem_map.mp hv_ch
          dsimp only at hw_eq; rw [hw_eq] at hp_ch
          have hT_mem := (mem_allChoices_spec (orifySubst n m hm1) _ ch hch).2 (v, T) hp_ch
          dsimp only at hT_mem
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hT_mem
          have hterm_in : [⟨orifyVar n m v j, false⟩] ∈
              substDNFAt (orifySubst n m hm1) (clauseToDNF cl') ch :=
            List.mem_append_right _ (List.mem_flatMap.mpr
              ⟨(v, [⟨orifyVar n m v j, true⟩]), hp_ch, List.mem_cons_self⟩)
          have hlit_co' : ⟨orifyVar n m v j, false⟩ ∈
              singletonDNFToClause (substDNFAt (orifySubst n m hm1) (clauseToDNF cl') ch) :=
            List.mem_filterMap.mpr ⟨[⟨orifyVar n m v j, false⟩], hterm_in, rfl⟩
          have hlit_C : ⟨segSlotVar n m (segAffineSlot n m a b v j), false⟩ ∈
              permBlockClause n m a b co := by
            rw [← hC_eq]
            exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨orifyVar n m v j, false⟩, hlit_co', rfl⟩)
          have hj_eq : j = chosenJ v := hall' v j hlit_C
          refine List.any_eq_true.mpr ⟨⟨segSlotVar n m (segAffineSlot n m a b v j), false⟩, hlit_C, ?_⟩
          dsimp only [Lit.eval]; rw [hlift_slot v j]; simp [hj_eq, hxv]
        · -- Positive literal `⟨v, true⟩ ∈ cl'` (`x v = true`)
          have hxv : x v = true := by simpa [Lit.eval] using hlt_ev
          have hterm_in : [⟨orifyVar n m v (chosenJ v), true⟩] ∈
              substDNFAt (orifySubst n m hm1) (clauseToDNF cl') ch :=
            List.mem_append_left _ (List.mem_flatMap.mpr
              ⟨[⟨v, true⟩], List.mem_filter.mpr ⟨List.mem_map.mpr ⟨⟨v, true⟩, hlt_cl', rfl⟩, rfl⟩,
                List.mem_flatMap.mpr ⟨[⟨orifyVar n m v (chosenJ v), true⟩],
                  List.mem_map.mpr ⟨chosenJ v, List.mem_finRange _, rfl⟩, List.mem_cons_self⟩⟩)
          have hlit_co' : ⟨orifyVar n m v (chosenJ v), true⟩ ∈
              singletonDNFToClause (substDNFAt (orifySubst n m hm1) (clauseToDNF cl') ch) :=
            List.mem_filterMap.mpr ⟨[⟨orifyVar n m v (chosenJ v), true⟩], hterm_in, rfl⟩
          have hlit_C : ⟨segSlotVar n m (segAffineSlot n m a b v (chosenJ v)), true⟩ ∈
              permBlockClause n m a b co := by
            rw [← hC_eq]
            exact List.mem_cons_of_mem _
              (List.mem_map.mpr ⟨⟨orifyVar n m v (chosenJ v), true⟩, hlit_co', rfl⟩)
          refine List.any_eq_true.mpr
            ⟨⟨segSlotVar n m (segAffineSlot n m a b v (chosenJ v)), true⟩, hlit_C, ?_⟩
          dsimp only [Lit.eval]; rw [hlift_slot v (chosenJ v)]; simp [hxv]
      · -- Some negative copy `j ≠ chosenJ v` appears in `C`, satisfied because `base` sets it to `false`
        push Not at hall
        obtain ⟨v, j, hlit_C, hj_ne⟩ := hall
        refine List.any_eq_true.mpr ⟨⟨segSlotVar n m (segAffineSlot n m a b v j), false⟩, hlit_C, ?_⟩
        dsimp only [Lit.eval]; rw [hlift_slot v j]; simp [hj_ne]
    · -- `(a', b') ≠ (a, b)`: satisfied by `⟨segSelVar n m a' b', false⟩`
      refine List.any_eq_true.mpr ⟨⟨segSelVar n m a' b', false⟩, List.mem_cons_self, ?_⟩
      dsimp only [Lit.eval]; rw [hbase_sel a' b']; simp [hab']

/-- **Segerlind Reordering Lemma 14 (`OBDD(∧, ∃)` Size-Preserving Pullback to Any Target Order):**
For any `n ≥ 1`, `m ≥ 4 * n ^ 2`, any `cnf : CNF n`, any target variable ordering
`π_target : Equiv.Perm (Fin n)`, and any source ordering `τ : Equiv.Perm (Fin (segNumVars n m))`,
every `OBDDProjProof τ (permBlowupCNF m hm1 cnf)` pulls back to an
`OBDDProjProof π_target cnf` of **identical `totalSize`**. -/
theorem segerlind_reordering_lemma14_obddProj {n m : Nat} (hn : 1 ≤ n) (hm : 4 * n ^ 2 ≤ m)
    (cnf : CNF n) (π_target : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin (segNumVars n m)))
    (P : OBDDProjProof τ (permBlowupCNF m (by have := Nat.pow_pos (n := 2) hn; omega) cnf)) :
    ∃ P' : OBDDProjProof π_target cnf, P'.totalSize = P.totalSize := by
  have hm1 : 1 ≤ m := by have := Nat.pow_pos (n := 2) hn; omega
  by_cases hne : cnf = []
  · exfalso
    have hunsat := obddProj_sound P
    subst hne
    have hsat : (permBlowupCNF (n := n) m hm1 ([] : CNF n)).eval (fun _ => true) = true := by
      refine List.all_eq_true.mpr fun C hC => ?_
      rcases List.mem_cons.mp hC with rfl | hrest
      · have hp5 : 5 ≤ segerlindPrime n m :=
          le_trans (Nat.le_max_left 5 (n * m)) (segerlindPrime_ge n m)
        refine List.any_eq_true.mpr ⟨⟨segSelVar n m ⟨0, by omega⟩ ⟨0, by omega⟩, true⟩, ?_, rfl⟩
        exact List.mem_flatMap.mpr ⟨⟨0, by omega⟩, List.mem_finRange _,
          List.mem_map_of_mem (List.mem_finRange _)⟩
      · obtain ⟨_, _, h1⟩ := List.mem_flatMap.mp hrest
        obtain ⟨_, _, h2⟩ := List.mem_flatMap.mp h1
        obtain ⟨_, hco, _⟩ := List.mem_map.mp h2
        simp [orifyCNF] at hco
    exact absurd hsat (by rw [hunsat (fun _ => true)]; decide)
  · obtain ⟨emb, base, mapClause, hinj, hmono, hclause⟩ :=
      segerlind_reordering_lemma14_exists_emb hn hm hne π_target τ
    exact ⟨pullbackOBDDProjProof emb base mapClause hinj hmono hclause P,
      pullbackOBDDProjProof_totalSize emb base mapClause hinj hmono hclause P⟩

end PNP.Segerlind08ReorderingAndResKCore

