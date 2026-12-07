/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HardMatrixIdentitiesF2IPS
import PNP.ExtendedResEquivEF

/-!
# Compositional Extended Resolution Combinators & Matrix-Identity Adapters

Constructs explicit polynomial-size Tseitin Extended Resolution (`ERProof`) and Cook–Reckhow
Extended Frege (`EFProof`) refutations of the rectangular propositional matrix-inverse contradiction
`rectMatInvF2CNF n` (`A_{(n+1)×n} · B_{n×(n+1)} = I_{n+1}` over `𝔽₂`), together with reusable
additive `ERReduction` combinators for Soltys–Cook (*APAL* 2004) and Hrubeš–Tzameret (*SICOMP* 2015;
Tzameret–Cook *JACM* 2021) square matrix identities, crediting Mathlib's `Matrix` library and
`cslib`'s `ZMod` linear algebra:

1. **Bounded-Variable Semantic Completeness & Additive `ERReduction` (`Section 1`):**
   - `dagDeriveLocal`: `Classical.choice`-free bounded-variable semantic completeness for
     `DAGResBuilder`, deriving any non-tautological clause `cur` semantically entailed by local
     premises `hyps` over variable support `vs` in `≤ 2 * 2 ^ vs.length - 1` steps.
   - `RawER`: two-pass acyclic Tseitin extension builder (`emitAnd`, `emitXor`, `emitMux`,
     `emitXorProd`, `emitCopy`, `emitStepEq`) over `Nat` wire indices with automatic `Fin` lifting.
   - `ERReduction F G` and `ERReduction.pullback`: pure-variable Extended Resolution reductions
     with strictly additive size `(R.pullback π).size = R.size + π.size`.
2. **Schur-Complement Elimination & Rectangular Refutations (`Section 2`):**
   - `finishGenMatInvERReduction`: universal output adapter deriving every mapped clause of
     `genMatInvF2CNF m' s'` from unit boundary and `StepEqWitness` invariants.
   - `schurStepReduction`: reduces `genMatInvF2CNF (r + 1) (s + 1)` to `genMatInvF2CNF r s` in
     `O((r + s + 2)^3)` size via `s` adjacent conditional column/row swaps plus Schur complement,
     folding to `O(n^4)`-size `ERProof (rectMatInvF2CNF n)` (`er_refutes_rect_matrix_identity_poly`)
     and polynomial-size `EFProof` refutations (`extendedFrege_refutes_rect_matrix_identity_poly`).
-/

namespace PNP.HardMatrixIdentitiesERCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word liftClause liftFormula
open PNP.ExtendedAndSubstitutionFrege
open PNP.BussFregePHP
open PNP.OptimalProofSystems
open PNP.ExtendedResAndPR
open PNP.HardMatrixIdentitiesIPS
open PNP.HardMatrixIdentitiesF2IPS

private theorem dite_pos_er {α : Sort _} {p : Prop} [inst : Decidable p] {a : p → α} {b : ¬p → α}
    (hp : p) : (if h : p then a h else b h) = a hp := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnp => exact absurd hp hnp

private theorem dite_neg_er {α : Sort _} {p : Prop} [inst : Decidable p] {a : p → α} {b : ¬p → α}
    (hp : ¬p) : (if h : p then a h else b h) = b hp := by
  cases inst with
  | isTrue hp' => exact absurd hp' hp
  | isFalse _ => rfl

/-! ## Section 1: Local `DAGRes` Completeness, `RawER` Builder, & Additive `ERReduction` -/

/-- Canonical assignment falsifying every literal of a non-tautological clause `cur`. -/
def canonFalseAssign {N : Nat} (cur : Clause N) : Assignment N :=
  fun w =>
    match cur.find? (fun l => l.var == w) with
    | some l => !l.sign
    | none => false

/-- For any non-tautological clause `cur` (`∀ l ∈ cur, l.neg ∉ cur`), `canonFalseAssign cur`
evaluates `cur` to `false`. -/
theorem canonFalseAssign_falsifies {N : Nat} {cur : Clause N}
    (hnt : ∀ l ∈ cur, l.neg ∉ cur) :
    cur.eval (canonFalseAssign cur) = false := by
  cases hev : cur.eval (canonFalseAssign cur) with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff cur (canonFalseAssign cur)).mp hev
      dsimp only [Lit.eval, canonFalseAssign] at hle
      cases hf : cur.find? (fun x => x.var == l.var) with
      | none =>
          have hnone := (List.find?_eq_none.mp hf) l hl
          simp only [beq_self_eq_true, not_true_eq_false] at hnone
      | some l₀ =>
          rw [hf] at hle
          have hl0_mem : l₀ ∈ cur := List.mem_of_find?_eq_some hf
          have hbeq : (l₀.var == l.var) = true := (List.find?_eq_some_iff_append.mp hf).1
          have hl0_var : l₀.var = l.var := eq_of_beq hbeq
          have hsign : l₀.sign = !l.sign := by
            cases h1 : l₀.sign <;> cases h2 : l.sign <;> simp_all
          have hl0_eq : l₀ = l.neg := by
            rcases l₀ with ⟨v₀, s₀⟩
            rcases l with ⟨v, s⟩
            dsimp only [Lit.neg] at hl0_var hsign ⊢
            subst hl0_var; subst hsign; rfl
          exact hnt l hl (hl0_eq ▸ hl0_mem)

private theorem nonTaut_cons {N : Nat} {cur : Clause N} (v : Fin N) (s : Bool)
    (hnt : ∀ l ∈ cur, l.neg ∉ cur) (hnot : v ∉ cur.map Lit.var) :
    ∀ l ∈ (⟨v, s⟩ :: cur), l.neg ∉ (⟨v, s⟩ :: cur) := by
  intro l hl hneg
  rcases List.mem_cons.mp hl with rfl | hl'
  · rcases List.mem_cons.mp hneg with heq | hneg'
    · exact lit_neg_ne_self ⟨v, s⟩ heq
    · exact hnot (List.mem_map.mpr ⟨⟨v, !s⟩, hneg', rfl⟩)
  · rcases List.mem_cons.mp hneg with heq | hneg'
    · have hv : l.var = v := by
        have h := congrArg Lit.var heq
        simpa [Lit.neg] using h
      exact hnot (hv ▸ List.mem_map.mpr ⟨l, hl', rfl⟩)
    · exact hnt l hl' hneg'

/-- Every singleton (unit) clause `[l]` is non-tautological. -/
theorem unit_nonTaut {N : Nat} (l : Lit N) : ∀ x ∈ ([l] : Clause N), x.neg ∉ ([l] : Clause N) := by
  intro x hx hneg
  obtain rfl := List.mem_singleton.mp hx
  obtain heq := List.mem_singleton.mp hneg
  exact lit_neg_ne_self x heq

/-- Every clause with duplicate-free variables `(c.map Lit.var).Nodup` is non-tautological. -/
theorem nodupVars_nonTaut {N : Nat} {c : Clause N} (hnd : (c.map Lit.var).Nodup) :
    ∀ l ∈ c, l.neg ∉ c := by
  induction c with
  | nil => intro l hl; cases hl
  | cons head tail ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      intro u hu hun
      rcases List.mem_cons.mp hu with rfl | hut
      · rcases List.mem_cons.mp hun with heq | hunt
        · exact lit_neg_ne_self u heq
        · exact hnd.1 ⟨u.neg, hunt, rfl⟩
      · rcases List.mem_cons.mp hun with heq | hunt
        · have hv : u.var = head.var := by
            have h := congrArg Lit.var heq
            simpa [Lit.neg] using h
          exact hnd.1 ⟨u, hut, hv⟩
        · exact ih hnd.2 u hut hunt

private theorem four_lits_nonTaut {N : Nat} {v1 v2 v3 v4 : Fin N} (s1 s2 s3 s4 : Bool)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h34 : v3 ≠ v4) :
    ∀ l ∈ ([⟨v1, s1⟩, ⟨v2, s2⟩, ⟨v3, s3⟩, ⟨v4, s4⟩] : Clause N),
      l.neg ∉ ([⟨v1, s1⟩, ⟨v2, s2⟩, ⟨v3, s3⟩, ⟨v4, s4⟩] : Clause N) := by
  intro l hl hneg
  rcases List.mem_cons.mp hl with rfl | hl2
  · rcases List.mem_cons.mp hneg with heq | hn2
    · exact lit_neg_ne_self _ heq
    · rcases List.mem_cons.mp hn2 with heq | hn3
      · exact h12 (congrArg Lit.var heq)
      · rcases List.mem_cons.mp hn3 with heq | hn4
        · exact h13 (congrArg Lit.var heq)
        · exact h14 (congrArg Lit.var (List.mem_singleton.mp hn4))
  · rcases List.mem_cons.mp hl2 with rfl | hl3
    · rcases List.mem_cons.mp hneg with heq | hn2
      · exact h12 (congrArg Lit.var heq).symm
      · rcases List.mem_cons.mp hn2 with heq | hn3
        · exact lit_neg_ne_self _ heq
        · rcases List.mem_cons.mp hn3 with heq | hn4
          · exact h23 (congrArg Lit.var heq)
          · exact h24 (congrArg Lit.var (List.mem_singleton.mp hn4))
    · rcases List.mem_cons.mp hl3 with rfl | hl4
      · rcases List.mem_cons.mp hneg with heq | hn2
        · exact h13 (congrArg Lit.var heq).symm
        · rcases List.mem_cons.mp hn2 with heq | hn3
          · exact h23 (congrArg Lit.var heq).symm
          · rcases List.mem_cons.mp hn3 with heq | hn4
            · exact lit_neg_ne_self _ heq
            · exact h34 (congrArg Lit.var (List.mem_singleton.mp hn4))
      · obtain rfl := List.mem_singleton.mp hl4
        rcases List.mem_cons.mp hneg with heq | hn2
        · exact h14 (congrArg Lit.var heq).symm
        · rcases List.mem_cons.mp hn2 with heq | hn3
          · exact h24 (congrArg Lit.var heq).symm
          · rcases List.mem_cons.mp hn3 with heq | hn4
            · exact h34 (congrArg Lit.var heq).symm
            · exact lit_neg_ne_self _ (List.mem_singleton.mp hn4)

/-- Every clause of `xorProdStepClauses s' s a b` is non-tautological whenever `s', s, a, b` are
pairwise distinct variables. -/
theorem xorProdStepClauses_nonTaut {N : Nat} {s' s a b : Fin N}
    (h1 : s' ≠ s) (h2 : s' ≠ a) (h3 : s' ≠ b)
    (h4 : s ≠ a) (h5 : s ≠ b) (h6 : a ≠ b)
    {c : Clause N} (hc : c ∈ xorProdStepClauses s' s a b) :
    ∀ l ∈ c, l.neg ∉ c := by
  simp only [xorProdStepClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact four_lits_nonTaut _ _ _ _ h1 h2 h3 h4 h5 h6

/-- **Choice-Free Bounded-Variable Semantic Completeness (`dagDeriveLocal`):**
Given premises `hyps` already present in `b : DAGResBuilder extCNF` whose variables outside `cur`
all lie in `vs`, if `cur` is non-tautological and semantically entailed by `hyps`, then `cur` is
derivable in `≤ 2 * 2 ^ vs.length - 1` `DAGRes` steps. -/
def dagDeriveLocal {N : Nat} {extCNF : CNF N} (hyps : List (Nat × Clause N)) :
    (vs : List (Fin N)) → (b : DAGResBuilder extCNF) →
      (_hHas : ∀ p ∈ hyps, b.HasClause p.1 p.2) → (cur : Clause N) →
      (∀ l ∈ cur, l.neg ∉ cur) →
      (∀ p ∈ hyps, ∀ l ∈ p.2, l.var ∈ vs ∨ l.var ∈ cur.map Lit.var) →
      (∀ α : Assignment N, (∀ p ∈ hyps, p.2.eval α = true) → cur.eval α = true) →
      DAGResStepOut b (2 * 2 ^ vs.length - 1) cur
  | [], b, hHas, cur, hnt, hOcc, hSem =>
      let α₀ := canonFalseAssign cur
      have hcur_f : cur.eval α₀ = false := canonFalseAssign_falsifies hnt
      match hf : hyps.find? (fun p => !p.2.eval α₀) with
      | none =>
          False.elim (by
            have hall : ∀ p ∈ hyps, p.2.eval α₀ = true := fun p hp => by
              have hn := (List.find?_eq_none.mp hf) p hp
              cases he : p.2.eval α₀ <;> simp_all
            have ht := hSem α₀ hall
            rw [hcur_f] at ht; cases ht)
      | some p₀ =>
          have hp_mem : p₀ ∈ hyps := List.mem_of_find?_eq_some hf
          have hp_f : p₀.2.eval α₀ = false := by
            have hs : (!p₀.2.eval α₀) = true := (List.find?_eq_some_iff_append.mp hf).1
            cases he : p₀.2.eval α₀ <;> simp_all
          have hsub : ∀ l ∈ p₀.2, l ∈ cur := fun l hl => by
            have hle : l.eval α₀ = false := by
              cases h1 : l.eval α₀ with
              | false => rfl
              | true =>
                  have ht := (Clause.eval_eq_true_iff p₀.2 α₀).mpr ⟨l, hl, h1⟩
                  rw [hp_f] at ht; cases ht
            have hmem_var : l.var ∈ cur.map Lit.var := by
              rcases hOcc p₀ hp_mem l hl with hnil | hm
              · cases hnil
              · exact hm
            obtain ⟨lc, hlc_mem, hlc_var⟩ := List.mem_map.mp hmem_var
            have hlce : lc.eval α₀ = false := by
              cases h1 : lc.eval α₀ with
              | false => rfl
              | true =>
                  have ht := (Clause.eval_eq_true_iff cur α₀).mpr ⟨lc, hlc_mem, h1⟩
                  rw [hcur_f] at ht; cases ht
            have hsign : l.sign = lc.sign := by
              dsimp only [Lit.eval] at hle hlce
              rw [hlc_var] at hlce
              cases h1 : α₀ l.var <;> cases h2 : l.sign <;> cases h3 : lc.sign <;>
                simp only [h1, h2, h3] at hle hlce <;> try cases hle <;> try cases hlce <;> rfl
            have heq : l = lc := by
              rcases l with ⟨vl, sl⟩; rcases lc with ⟨vc, sc⟩
              dsimp only at hlc_var hsign
              subst hlc_var; subst hsign; rfl
            exact heq ▸ hlc_mem
          dagPushWeaken b p₀.1 p₀.2 cur (hHas p₀ hp_mem) hsub
  | v :: rest, b, hHas, cur, hnt, hOcc, hSem =>
      if hv : v ∈ cur.map Lit.var then
        have hOcc' : ∀ p ∈ hyps, ∀ l ∈ p.2, l.var ∈ rest ∨ l.var ∈ cur.map Lit.var := by
          intro p hp l hl
          rcases hOcc p hp l hl with hvr | hm
          · rcases List.mem_cons.mp hvr with rfl | hr
            · exact Or.inr hv
            · exact Or.inl hr
          · exact Or.inr hm
        have hp_pos : 1 ≤ 2 ^ rest.length := Nat.one_le_pow rest.length 2 (by decide)
        have hpow : 2 * 2 ^ rest.length - 1 ≤ 2 * 2 ^ (v :: rest).length - 1 := by
          simp only [List.length_cons, Nat.pow_succ]; omega
        dagStepWeakenBound (dagDeriveLocal hyps rest b hHas cur hnt hOcc' hSem) hpow
      else
        let curT : Clause N := ⟨v, true⟩ :: cur
        let curF : Clause N := ⟨v, false⟩ :: cur
        have hOccSub : ∀ (s : Bool) (p : Nat × Clause N), p ∈ hyps → ∀ l ∈ p.2,
            l.var ∈ rest ∨ l.var ∈ (⟨v, s⟩ :: cur).map Lit.var := by
          intro s p hp l hl
          simp only [List.map_cons, List.mem_cons]
          rcases hOcc p hp l hl with hvr | hm
          · rcases List.mem_cons.mp hvr with rfl | hr
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl hr
          · exact Or.inr (Or.inr hm)
        have hSemSub : ∀ (s : Bool) (α : Assignment N),
            (∀ p ∈ hyps, p.2.eval α = true) → Clause.eval (⟨v, s⟩ :: cur) α = true := by
          intro s α hall
          simp only [Clause.eval_cons, hSem α hall, Bool.or_true]
        have hp_pos : 1 ≤ 2 ^ rest.length := Nat.one_le_pow rest.length 2 (by decide)
        have hbound : (2 * 2 ^ rest.length - 1) + ((2 * 2 ^ rest.length - 1) + 1) ≤
            2 * 2 ^ (v :: rest).length - 1 := by
          simp only [List.length_cons, Nat.pow_succ]; omega
        dagStepWeakenBound
          (dagStepSeq
            (dagDeriveLocal hyps rest b hHas curT (nonTaut_cons v true hnt hv)
              (hOccSub true) (hSemSub true))
            fun b1 hm1 iT hT =>
              dagStepSeq
                (dagDeriveLocal hyps rest b1 (fun p hp => hm1 _ _ (hHas p hp)) curF
                  (nonTaut_cons v false hnt hv) (hOccSub false) (hSemSub false))
                fun b2 hm2 iF hF =>
                  dagPushResLit b2 ⟨v, true⟩ iT iF curT curF cur
                    (hm2 _ _ hT) hF List.mem_cons_self List.mem_cons_self
                    (fun x hx => by
                      rcases List.mem_cons.mp hx with rfl | hxc
                      · exact Or.inl rfl
                      · exact Or.inr hxc)
                    (fun x hx => by
                      rcases List.mem_cons.mp hx with rfl | hxc
                      · exact Or.inl rfl
                      · exact Or.inr hxc))
          hbound
termination_by structural vs => vs

/-- Sequentially push a list of axiom clauses from `extCNF` into `b : DAGResBuilder extCNF`. -/
def dagPushAxList {N : Nat} {extCNF : CNF N} (b : DAGResBuilder extCNF) :
    ∀ (cs : List (Clause N)), (∀ c ∈ cs, c ∈ extCNF) →
    { p : DAGResBuilder extCNF × List (Nat × Clause N) //
      p.1.steps.length = b.steps.length + cs.length ∧
      (∀ i X, b.HasClause i X → p.1.HasClause i X) ∧
      p.2.map Prod.snd = cs ∧
      (∀ q ∈ p.2, p.1.HasClause q.1 q.2) }
  | [], _ => ⟨(b, []), by simp, fun _ _ h => h, rfl, fun _ h => by cases h⟩
  | c :: cs, hmem => by
      let st1 := dagPushAx b c (hmem c List.mem_cons_self)
      have hlen1 : st1.out.steps.length = b.steps.length + 1 := by
        have h1 := st1.lt; have h2 := st1.up; omega
      obtain ⟨⟨b2, qs⟩, hlen2, hmono2, hmap2, hhas2⟩ :=
        dagPushAxList st1.out cs (fun d hd => hmem d (List.mem_cons_of_mem c hd))
      dsimp only at hlen2 hmono2 hmap2 hhas2
      refine ⟨(b2, (st1.idx, c) :: qs), ?_, ?_, ?_, ?_⟩
      · dsimp only; simp only [List.length_cons]; omega
      · exact fun i X hi => hmono2 _ _ (st1.mono _ _ hi)
      · simp only [List.map_cons, hmap2]
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hqr
        · exact hmono2 _ _ st1.hasC
        · exact hhas2 q hqr

/-! ### Subsection 1.1: Two-Pass `RawER` Acyclic Tseitin Gate Builder -/

/-- Unbounded `Nat`-indexed literal used during Pass 1 of `RawER` extension construction. -/
structure RawLit where
  var : Nat
  sign : Bool
  deriving DecidableEq, Repr

/-- Negate a `RawLit`. -/
def RawLit.neg (l : RawLit) : RawLit :=
  ⟨l.var, !l.sign⟩

/-- Convert a `RawLit` with `l.var < N` into `Lit N`. -/
def RawLit.toLit {N : Nat} (l : RawLit) (h : l.var < N) : Lit N :=
  ⟨⟨l.var, h⟩, l.sign⟩

/-- Negating a `RawLit` preserves its underlying `Nat` variable index. -/
@[simp] theorem rawLit_neg_var (l : RawLit) : l.neg.var = l.var := rfl

/-- Congruence for `RawLit.toLit` across equal `RawLit`s and arbitrary bound proofs. -/
theorem toLit_congr {N : Nat} {a b : RawLit} (hab : a = b)
    (ha : a.var < N) (hb : b.var < N) : a.toLit ha = b.toLit hb := by
  subst hab; rfl

/-- `RawLit.toLit` commutes with literal negation. -/
@[simp] theorem toLit_neg {N : Nat} (l : RawLit) (h : l.var < N) :
    l.neg.toLit h = (l.toLit h).neg := rfl

/-- Variable projection of `l.toLit h` equals `⟨l.var, h⟩`. -/
@[simp] theorem toLit_var {N : Nat} (l : RawLit) (h : l.var < N) :
    (l.toLit h).var = ⟨l.var, h⟩ := rfl

/-- Evaluate a negated `RawLit` directly under an `Assignment N`. -/
theorem toLit_eval_neg {N : Nat} (l : RawLit) (h1 : l.neg.var < N) (h2 : l.var < N)
    (α : Assignment N) :
    (l.neg.toLit h1).eval α = !((l.toLit h2).eval α) :=
  lit_eval_neg (l.toLit h2) α

/-- Acyclicity predicate for raw extension definitions starting at index `idx` over `n` base vars. -/
def rawDefsValid (n : Nat) : Nat → List (RawLit × RawLit) → Bool
  | _, [] => true
  | idx, (l1, l2) :: rest =>
      decide (l1.var < n + idx) && decide (l2.var < n + idx) && rawDefsValid n (idx + 1) rest

private theorem rawDefsValid_append (n : Nat) :
    ∀ (d1 d2 : List (RawLit × RawLit)) (idx : Nat),
      rawDefsValid n idx (d1 ++ d2) =
        (rawDefsValid n idx d1 && rawDefsValid n (idx + d1.length) d2)
  | [], d2, idx => by simp [rawDefsValid]
  | (l1, l2) :: rest, d2, idx => by
      simp only [List.cons_append, rawDefsValid, List.length_cons, Bool.and_assoc]
      rw [rawDefsValid_append n rest d2 (idx + 1)]
      have hidx : idx + 1 + rest.length = idx + (rest.length + 1) := by omega
      rw [hidx]

private theorem rawDefsValid_lt_total (n : Nat) :
    ∀ (defs : List (RawLit × RawLit)) (idx j : Nat) (p : RawLit × RawLit),
      rawDefsValid n idx defs = true →
      defs[j]? = some p →
      p.1.var < n + idx + j ∧ p.2.var < n + idx + j
  | [], _, _, _, _, hj => by simp at hj
  | (l1, l2) :: rest, idx, j, p, hv, hj => by
      simp only [rawDefsValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      cases j with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          subst hj
          dsimp only
          omega
      | succ j' =>
          simp only [List.getElem?_cons_succ] at hj
          have hrec := rawDefsValid_lt_total n rest (idx + 1) j' p hv.2 hj
          omega

/-- Acyclic Tseitin gate-table builder over `n` base variables. -/
structure RawER (n : Nat) where
  defs : List (RawLit × RawLit)
  valid : rawDefsValid n 0 defs = true

/-- Empty `RawER` state (`0` extension variables). -/
def RawER.empty (n : Nat) : RawER n :=
  ⟨[], rfl⟩

/-- Monotonic prefix relation on `RawER n`. -/
def RawER.IsPrefix {n : Nat} (st₁ st₂ : RawER n) : Prop :=
  ∃ tail, st₂.defs = st₁.defs ++ tail

/-- Reflexivity of `RawER.IsPrefix`. -/
theorem RawER.IsPrefix.refl {n : Nat} (st : RawER n) : st.IsPrefix st :=
  ⟨[], (List.append_nil _).symm⟩

/-- Transitivity of `RawER.IsPrefix`. -/
theorem RawER.IsPrefix.trans {n : Nat} {st₁ st₂ st₃ : RawER n}
    (h12 : st₁.IsPrefix st₂) (h23 : st₂.IsPrefix st₃) : st₁.IsPrefix st₃ := by
  obtain ⟨t1, ht1⟩ := h12
  obtain ⟨t2, ht2⟩ := h23
  exact ⟨t1 ++ t2, by rw [ht2, ht1, List.append_assoc]⟩

/-- `IsPrefix` implies `st₁.defs.length ≤ st₂.defs.length`. -/
theorem RawER.IsPrefix.len_le {n : Nat} {st₁ st₂ : RawER n} (hp : st₁.IsPrefix st₂) :
    st₁.defs.length ≤ st₂.defs.length := by
  obtain ⟨tail, htail⟩ := hp
  rw [htail, List.length_append]
  omega

/-- Bound predicate asserting `l.var < n + st.defs.length`. -/
def WireLt {n : Nat} (st : RawER n) (l : RawLit) : Prop :=
  l.var < n + st.defs.length

/-- `WireLt` is preserved under `RawLit.neg`. -/
theorem WireLt.neg {n : Nat} {st : RawER n} {l : RawLit} (h : WireLt st l) : WireLt st l.neg := h

/-- `WireLt` is monotonic under `RawER.IsPrefix`. -/
theorem WireLt.mono {n : Nat} {st₁ st₂ : RawER n} {l : RawLit}
    (hp : st₁.IsPrefix st₂) (h : WireLt st₁ l) : WireLt st₂ l := by
  have hle := hp.len_le
  dsimp only [WireLt] at h ⊢
  omega

/-- Base variable `v : Fin n` wrapped as a positive `RawLit`. -/
def RawLit.ofBase {n : Nat} (v : Fin n) : RawLit :=
  ⟨v.val, true⟩

/-- Every `RawLit.ofBase v` satisfies `WireLt st`. -/
theorem WireLt.ofBase {n : Nat} (st : RawER n) (v : Fin n) : WireLt st (RawLit.ofBase v) := by
  have := v.isLt
  dsimp only [WireLt, RawLit.ofBase]
  omega

/-- Predicate witnessing that `z = ⟨n + j, true⟩` (`j = z.var - n`) is defined by `z ↔ (l1 ∧ l2)` in `st`. -/
def HasAndGate {n : Nat} (st : RawER n) (z l1 l2 : RawLit) : Prop :=
  z.sign = true ∧ n ≤ z.var ∧ st.defs[z.var - n]? = some (l1, l2)

/-- `HasAndGate` is monotonic under `RawER.IsPrefix`. -/
theorem HasAndGate.mono {n : Nat} {st₁ st₂ : RawER n} {z l1 l2 : RawLit}
    (hp : st₁.IsPrefix st₂) (hg : HasAndGate st₁ z l1 l2) : HasAndGate st₂ z l1 l2 := by
  obtain ⟨tail, htail⟩ := hp
  obtain ⟨hs, hge, hj⟩ := hg
  have hj_lt : z.var - n < st₁.defs.length := (List.getElem?_eq_some_iff.mp hj).1
  refine ⟨hs, hge, ?_⟩
  rw [htail, List.getElem?_append_left hj_lt]
  exact hj

/-- Any `HasAndGate st z l1 l2` implies `l1.var < z.var`, `l2.var < z.var`, and `WireLt st z`. -/
theorem HasAndGate.bounds {n : Nat} {st : RawER n} {z l1 l2 : RawLit}
    (hg : HasAndGate st z l1 l2) :
    l1.var < z.var ∧ l2.var < z.var ∧ WireLt st z ∧ WireLt st l1 ∧ WireLt st l2 := by
  obtain ⟨_, hge, hj⟩ := hg
  have hj_lt : z.var - n < st.defs.length := (List.getElem?_eq_some_iff.mp hj).1
  have hlt := rawDefsValid_lt_total n st.defs 0 (z.var - n) (l1, l2) st.valid hj
  dsimp only [WireLt] at *
  omega

/-- Allocate a fresh Tseitin `AND` gate `z ↔ (l1 ∧ l2)` (`1` extension variable). -/
def RawER.emitAnd {n : Nat} (st : RawER n) (l1 l2 : RawLit)
    (h1 : WireLt st l1) (h2 : WireLt st l2) :
    { p : RawER n × RawLit //
      st.IsPrefix p.1 ∧
      p.1.defs.length = st.defs.length + 1 ∧
      p.2 = ⟨n + st.defs.length, true⟩ ∧
      HasAndGate p.1 p.2 l1 l2 ∧
      WireLt p.1 p.2 } :=
  let defs' := st.defs ++ [(l1, l2)]
  have hval : rawDefsValid n 0 defs' = true := by
    dsimp only [defs']
    rw [rawDefsValid_append, st.valid, Bool.true_and, Nat.zero_add]
    dsimp only [rawDefsValid, WireLt] at h1 h2 ⊢
    simp [h1, h2]
  let st' : RawER n := ⟨defs', hval⟩
  let z : RawLit := ⟨n + st.defs.length, true⟩
  ⟨(st', z),
    ⟨[(l1, l2)], rfl⟩,
    by dsimp only [st', defs']; rw [List.length_append, List.length_singleton],
    rfl,
    ⟨rfl, Nat.le_add_right n _, by
      dsimp only [st', defs', z]
      rw [Nat.add_sub_cancel_left, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero]⟩,
    by dsimp only [WireLt, st', defs', z]; rw [List.length_append, List.length_singleton]; omega⟩

/-- Allocate a fresh positive copy wire `z ↔ (l ∧ l)` (`1` extension variable). -/
def RawER.emitCopy {n : Nat} (st : RawER n) (l : RawLit) (hl : WireLt st l) :
    { p : RawER n × RawLit //
      st.IsPrefix p.1 ∧
      p.1.defs.length = st.defs.length + 1 ∧
      p.2 = ⟨n + st.defs.length, true⟩ ∧
      HasAndGate p.1 p.2 l l ∧
      WireLt p.1 p.2 } :=
  st.emitAnd l l hl hl

/-- Witness structure for a `3`-gate `XOR` construction (`z ↔ l1 ⊕ l2`). -/
structure HasXorGate {n : Nat} (st : RawER n) (z l1 l2 : RawLit) where
  u1 : RawLit
  u2 : RawLit
  u3 : RawLit
  hz : z = u3.neg
  g1 : HasAndGate st u1 l1 l2.neg
  g2 : HasAndGate st u2 l1.neg l2
  g3 : HasAndGate st u3 u1.neg u2.neg

/-- Monotonicity of `HasXorGate` under `RawER.IsPrefix`. -/
def HasXorGate.mono {n : Nat} {st₁ st₂ : RawER n} {z l1 l2 : RawLit}
    (hp : st₁.IsPrefix st₂) (hx : HasXorGate st₁ z l1 l2) : HasXorGate st₂ z l1 l2 :=
  ⟨hx.u1, hx.u2, hx.u3, hx.hz, hx.g1.mono hp, hx.g2.mono hp, hx.g3.mono hp⟩

/-- Bundled output of `RawER.emitXor`. -/
structure XorEmit {n : Nat} (st : RawER n) (l1 l2 : RawLit) where
  stOut : RawER n
  z : RawLit
  gate : HasXorGate stOut z l1 l2
  pref : st.IsPrefix stOut
  len : stOut.defs.length = st.defs.length + 3
  var_eq : z.var = n + st.defs.length + 2
  wlt : WireLt stOut z

/-- Allocate a `3`-gate `XOR` wire `z ↔ (l1 ⊕ l2)`. -/
def RawER.emitXor {n : Nat} (st : RawER n) (l1 l2 : RawLit)
    (h1 : WireLt st l1) (h2 : WireLt st l2) : XorEmit st l1 l2 :=
  let s1 := st.emitAnd l1 l2.neg h1 h2.neg
  let hp1 := s1.2.1; let hl1 := s1.2.2.1; let hg1 := s1.2.2.2.2.1; let hw1 := s1.2.2.2.2.2
  let s2 := s1.1.1.emitAnd l1.neg l2 (h1.mono hp1).neg (h2.mono hp1)
  let hp2 := s2.2.1; let hl2 := s2.2.2.1; let hg2 := s2.2.2.2.2.1; let hw2 := s2.2.2.2.2.2
  let s3 := s2.1.1.emitAnd s1.1.2.neg s2.1.2.neg (hw1.mono hp2).neg hw2.neg
  let hp3 := s3.2.1; let hl3 := s3.2.2.1; let hu3 := s3.2.2.2.1
  let hg3 := s3.2.2.2.2.1; let hw3 := s3.2.2.2.2.2
  { stOut := s3.1.1
    z := s3.1.2.neg
    gate := ⟨s1.1.2, s2.1.2, s3.1.2, rfl, hg1.mono (hp2.trans hp3), hg2.mono hp3, hg3⟩
    pref := hp1.trans (hp2.trans hp3)
    len := by omega
    var_eq := by rw [hu3]; dsimp only [RawLit.neg]; omega
    wlt := hw3.neg }

/-- Witness structure for a `3`-gate `MUX` construction (`z ↔ if sel then t else f`). -/
structure HasMuxGate {n : Nat} (st : RawER n) (z sel t f : RawLit) where
  u1 : RawLit
  u2 : RawLit
  u3 : RawLit
  hz : z = u3.neg
  g1 : HasAndGate st u1 sel t
  g2 : HasAndGate st u2 sel.neg f
  g3 : HasAndGate st u3 u1.neg u2.neg

/-- Monotonicity of `HasMuxGate` under `RawER.IsPrefix`. -/
def HasMuxGate.mono {n : Nat} {st₁ st₂ : RawER n} {z sel t f : RawLit}
    (hp : st₁.IsPrefix st₂) (hm : HasMuxGate st₁ z sel t f) : HasMuxGate st₂ z sel t f :=
  ⟨hm.u1, hm.u2, hm.u3, hm.hz, hm.g1.mono hp, hm.g2.mono hp, hm.g3.mono hp⟩

/-- Bundled output of `RawER.emitMux`. -/
structure MuxEmit {n : Nat} (st : RawER n) (sel t f : RawLit) where
  stOut : RawER n
  z : RawLit
  gate : HasMuxGate stOut z sel t f
  pref : st.IsPrefix stOut
  len : stOut.defs.length = st.defs.length + 3
  var_eq : z.var = n + st.defs.length + 2
  wlt : WireLt stOut z

/-- Allocate a `3`-gate `MUX` wire `z ↔ (if sel then t else f)`. -/
def RawER.emitMux {n : Nat} (st : RawER n) (sel t f : RawLit)
    (hs : WireLt st sel) (ht : WireLt st t) (hf : WireLt st f) : MuxEmit st sel t f :=
  let s1 := st.emitAnd sel t hs ht
  let hp1 := s1.2.1; let hl1 := s1.2.2.1; let hg1 := s1.2.2.2.2.1; let hw1 := s1.2.2.2.2.2
  let s2 := s1.1.1.emitAnd sel.neg f (hs.mono hp1).neg (hf.mono hp1)
  let hp2 := s2.2.1; let hl2 := s2.2.2.1; let hg2 := s2.2.2.2.2.1; let hw2 := s2.2.2.2.2.2
  let s3 := s2.1.1.emitAnd s1.1.2.neg s2.1.2.neg (hw1.mono hp2).neg hw2.neg
  let hp3 := s3.2.1; let hl3 := s3.2.2.1; let hu3 := s3.2.2.2.1
  let hg3 := s3.2.2.2.2.1; let hw3 := s3.2.2.2.2.2
  { stOut := s3.1.1
    z := s3.1.2.neg
    gate := ⟨s1.1.2, s2.1.2, s3.1.2, rfl, hg1.mono (hp2.trans hp3), hg2.mono hp3, hg3⟩
    pref := hp1.trans (hp2.trans hp3)
    len := by omega
    var_eq := by rw [hu3]; dsimp only [RawLit.neg]; omega
    wlt := hw3.neg }

/-- Witness structure for a `4`-gate `XOR-PROD` step `z ↔ s ⊕ (a ∧ b)`. -/
structure HasXorProdGate {n : Nat} (st : RawER n) (z s a b : RawLit) where
  prod : RawLit
  gProd : HasAndGate st prod a b
  gXor : HasXorGate st z s prod

/-- Monotonicity of `HasXorProdGate` under `RawER.IsPrefix`. -/
def HasXorProdGate.mono {n : Nat} {st₁ st₂ : RawER n} {z s a b : RawLit}
    (hp : st₁.IsPrefix st₂) (hxp : HasXorProdGate st₁ z s a b) : HasXorProdGate st₂ z s a b :=
  ⟨hxp.prod, hxp.gProd.mono hp, hxp.gXor.mono hp⟩

/-- Bundled output of `RawER.emitXorProd`. -/
structure XorProdEmit {n : Nat} (st : RawER n) (s a b : RawLit) where
  stOut : RawER n
  z : RawLit
  gate : HasXorProdGate stOut z s a b
  pref : st.IsPrefix stOut
  len : stOut.defs.length = st.defs.length + 4
  var_eq : z.var = n + st.defs.length + 3
  wlt : WireLt stOut z

/-- Allocate a `4`-gate `XOR-PROD` wire `z ↔ s ⊕ (a ∧ b)`. -/
def RawER.emitXorProd {n : Nat} (st : RawER n) (s a b : RawLit)
    (hs : WireLt st s) (ha : WireLt st a) (hb : WireLt st b) : XorProdEmit st s a b :=
  let sp := st.emitAnd a b ha hb
  let hpp := sp.2.1; let hlp := sp.2.2.1; let hgp := sp.2.2.2.2.1; let hwp := sp.2.2.2.2.2
  let sx := sp.1.1.emitXor s sp.1.2 (hs.mono hpp) hwp
  { stOut := sx.stOut
    z := sx.z
    gate := ⟨sp.1.2, hgp.mono sx.pref, sx.gate⟩
    pref := hpp.trans sx.pref
    len := by have := sx.len; omega
    var_eq := by have := sx.var_eq; omega
    wlt := sx.wlt }

private def mkERDefAt {n : Nat} (st : RawER n) (j : Fin st.defs.length) :
    ERExtDef (n + st.defs.length) :=
  let p := st.defs[j.val]'j.isLt
  have hp : st.defs[j.val]? = some p := List.getElem?_eq_getElem j.isLt
  have hlt := rawDefsValid_lt_total n st.defs 0 j.val p st.valid hp
  ⟨p.1.toLit (by omega), p.2.toLit (by omega)⟩

/-- Compile `st : RawER n` into `List (ERExtDef (n + st.defs.length))`. -/
def RawER.toERExtDefs {n : Nat} (st : RawER n) : List (ERExtDef (n + st.defs.length)) :=
  (List.finRange st.defs.length).map (mkERDefAt st)

/-- Length of `st.toERExtDefs` equals `st.defs.length`. -/
theorem RawER.toERExtDefs_length {n : Nat} (st : RawER n) :
    st.toERExtDefs.length = st.defs.length := by
  simp [RawER.toERExtDefs]

/-- Acyclicity `erExtDefsValid` of `st.toERExtDefs`. -/
theorem RawER.toERExtDefs_valid {n : Nat} (st : RawER n) :
    erExtDefsValid n st.defs.length 0 st.toERExtDefs = true := by
  let k := st.defs.length
  have haux : ∀ (js : List (Fin k)) (idx : Nat),
      (∀ u (hu : u < js.length), (js[u]'hu).val = idx + u) →
      erExtDefsValid n k idx (js.map (mkERDefAt st)) = true := by
    intro js
    induction js with
    | nil => intro _ _; rfl
    | cons j rest ih =>
        intro idx hjs
        have hj0 : j.val = idx := by
          have h0 := hjs 0 (by simp)
          simp only [List.getElem_cons_zero, Nat.add_zero] at h0
          exact h0
        let p := st.defs[j.val]'j.isLt
        have hp : st.defs[j.val]? = some p := List.getElem?_eq_getElem j.isLt
        have hlt := rawDefsValid_lt_total n st.defs 0 j.val p st.valid hp
        rw [List.map_cons]
        dsimp only [erExtDefsValid, mkERDefAt, RawLit.toLit, p] at hlt ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨by omega, by omega⟩, ih (idx + 1) fun u hu => ?_⟩
        have hsu := hjs (u + 1) (by simp only [List.length_cons]; omega)
        simp only [List.getElem_cons_succ] at hsu
        omega
  exact haux (List.finRange k) 0 (fun u hu => by simp)

private theorem mem_erAllExtClauses_of_getElem {n k : Nat} :
    ∀ (defs : List (ERExtDef (n + k))) (idx j : Nat) (d : ERExtDef (n + k))
      (hjk : n + (idx + j) < n + k),
      defs[j]? = some d →
      ∀ c ∈ tseitinAndClauses ⟨n + (idx + j), hjk⟩ d,
        c ∈ erAllExtClauses n k idx defs
  | [], _, _, _, _, hj => by simp at hj
  | d0 :: rest, idx, j, d, hjk, hj => by
      cases j with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          subst hj
          have hlt0 : n + idx < n + k := by omega
          intro c hc
          dsimp only [erAllExtClauses]
          rw [dite_pos_er hlt0]
          have hfin : (⟨n + idx, hlt0⟩ : Fin (n + k)) = ⟨n + (idx + 0), hjk⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hfin]
          exact List.mem_append_left _ hc
      | succ j' =>
          simp only [List.getElem?_cons_succ] at hj
          have hlt0 : n + idx < n + k := by omega
          intro c hc
          dsimp only [erAllExtClauses]
          rw [dite_pos_er hlt0]
          refine List.mem_append_right _ ?_
          have hjk' : n + ((idx + 1) + j') < n + k := by omega
          have hfin : (⟨n + (idx + (j' + 1)), hjk⟩ : Fin (n + k)) =
              ⟨n + ((idx + 1) + j'), hjk'⟩ := Fin.ext (by dsimp only; omega)
          rw [hfin] at hc
          exact mem_erAllExtClauses_of_getElem rest (idx + 1) j' d hjk' hj c hc

/-- Equivalence of `tseitinAndClauses z d` satisfaction with `α z = (d.lit1.eval α && d.lit2.eval α)`. -/
theorem tseitinAndClauses_eval_iff {N : Nat} (z : Fin N) (d : ERExtDef N) (α : Assignment N) :
    (∀ c ∈ tseitinAndClauses z d, c.eval α = true) ↔
      α z = (d.lit1.eval α && d.lit2.eval α) := by
  have hiff : ((tseitinAndClauses z d).all (fun c => c.eval α) = true) ↔
      α z = (d.lit1.eval α && d.lit2.eval α) := by
    rcases d with ⟨⟨v1, s1⟩, ⟨v2, s2⟩⟩
    dsimp only [tseitinAndClauses, List.all, Clause.eval, List.any, Lit.eval, Lit.neg]
    cases (α z) <;> cases (α v1) <;> cases (α v2) <;> cases s1 <;> cases s2 <;> decide
  rw [← hiff, List.all_eq_true]

/-- Push the `3` Tseitin clauses of any `HasAndGate st z l1 l2` into `b : DAGResBuilder`. -/
def pushAndGateHyps {n : Nat} {F : CNF n} {st : RawER n}
    (b : DAGResBuilder (erExtendedCNF F st.toERExtDefs))
    {z l1 l2 : RawLit} (hg : HasAndGate st z l1 l2) :
    let N := n + st.defs.length
    let hb := hg.bounds
    let zL := z.toLit hb.2.2.1
    let l1L := l1.toLit hb.2.2.2.1
    let l2L := l2.toLit hb.2.2.2.2
    { p : DAGResBuilder (erExtendedCNF F st.toERExtDefs) × List (Nat × Clause N) //
      p.1.steps.length = b.steps.length + 3 ∧
      (∀ i X, b.HasClause i X → p.1.HasClause i X) ∧
      (∀ q ∈ p.2, p.1.HasClause q.1 q.2) ∧
      (∀ q ∈ p.2, ∀ u ∈ q.2, u.var ∈ [zL.var, l1L.var, l2L.var]) ∧
      (∀ α : Assignment N, (∀ q ∈ p.2, q.2.eval α = true) →
        zL.eval α = (l1L.eval α && l2L.eval α)) } := by
  intro N hb zL l1L l2L
  obtain ⟨hz_sign, hz_ge, hj_get⟩ := hg
  let j := z.var - n
  have hz_var : z.var = n + j := by dsimp only [j]; omega
  have hj_lt : j < st.defs.length := (List.getElem?_eq_some_iff.mp hj_get).1
  let zFin : Fin N := ⟨z.var, hb.2.2.1⟩
  let d : ERExtDef N := ⟨l1L, l2L⟩
  have hd_get : st.toERExtDefs[j]? = some d := by
    dsimp only [RawER.toERExtDefs]
    rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa using hj_lt)]
    dsimp only [Option.map]
    rw [Option.some.injEq]
    let fr := List.finRange st.defs.length
    have hfin_eq : fr[j]'(by simpa [fr] using hj_lt) = ⟨j, hj_lt⟩ := by simp [fr]
    dsimp only [fr] at hfin_eq
    rw [hfin_eq]
    have hp_eq : st.defs[j]'hj_lt = (l1, l2) :=
      Option.some.inj ((List.getElem?_eq_getElem hj_lt).symm.trans hj_get)
    dsimp only [mkERDefAt, d, l1L, l2L]
    have h1 : (st.defs[j]'hj_lt).1 = l1 := congrArg Prod.fst hp_eq
    have h2 : (st.defs[j]'hj_lt).2 = l2 := congrArg Prod.snd hp_eq
    exact congrArg₂ ERExtDef.mk (toLit_congr h1 _ _) (toLit_congr h2 _ _)
  have hcs_mem : ∀ c ∈ tseitinAndClauses zFin d, c ∈ erExtendedCNF F st.toERExtDefs := by
    intro c hc
    refine List.mem_append_right _ ?_
    have hjk : n + (0 + j) < N := by omega
    have hfin : zFin = ⟨n + (0 + j), hjk⟩ := Fin.ext (by dsimp only [zFin]; omega)
    rw [hfin] at hc
    exact mem_erAllExtClauses_of_getElem st.toERExtDefs 0 j d hjk hd_get c hc
  obtain ⟨⟨b1, qs⟩, hlen, hmono, hmap, hhas⟩ := dagPushAxList b (tseitinAndClauses zFin d) hcs_mem
  dsimp only at hlen hmono hmap hhas
  have hts_len : (tseitinAndClauses zFin d).length = 3 := rfl
  refine ⟨(b1, qs), by dsimp only; rw [hlen, hts_len], hmono, hhas, ?_, ?_⟩
  · rintro ⟨qi, qc⟩ hq u hu
    have hqm : qc ∈ tseitinAndClauses zFin d := by
      rw [← hmap]; exact List.mem_map.mpr ⟨(qi, qc), hq, rfl⟩
    simp only [tseitinAndClauses, List.mem_cons, List.not_mem_nil, or_false] at hqm
    rcases hqm with rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu <;>
      rcases hu with rfl | rfl | rfl <;>
      simp [zFin, zL, d, l1L, l2L, RawLit.toLit, Lit.neg]
  · intro α hall
    have hts : ∀ c ∈ tseitinAndClauses zFin d, c.eval α = true := by
      intro c hc
      rw [← hmap] at hc
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
      exact hall q hq
    have hz_eval := (tseitinAndClauses_eval_iff zFin d α).mp hts
    have hzL_eq : zL.eval α = α zFin := by
      dsimp only [zL, RawLit.toLit, Lit.eval, zFin]
      rw [hz_sign]
      simp
    exact hzL_eq.trans hz_eval

/-- Push all `9` Tseitin clauses of a `HasXorGate st z l1 l2` into `b : DAGResBuilder`. -/
def pushXorGateHyps {n : Nat} {F : CNF n} {st : RawER n}
    (b : DAGResBuilder (erExtendedCNF F st.toERExtDefs))
    {z l1 l2 : RawLit} (hx : HasXorGate st z l1 l2) :
    let N := n + st.defs.length
    let hb1 := hx.g1.bounds
    let hb2 := hx.g2.bounds
    let hb3 := hx.g3.bounds
    let hz_lt : z.var < N := by rw [hx.hz]; exact hb3.2.2.1
    let zL := z.toLit hz_lt
    let l1L := l1.toLit hb1.2.2.2.1
    let l2L := l2.toLit hb2.2.2.2.2
    let u1v : Fin N := ⟨hx.u1.var, hb1.2.2.1⟩
    let u2v : Fin N := ⟨hx.u2.var, hb2.2.2.1⟩
    let u3v : Fin N := ⟨hx.u3.var, hb3.2.2.1⟩
    { p : DAGResBuilder (erExtendedCNF F st.toERExtDefs) × List (Nat × Clause N) //
      p.1.steps.length = b.steps.length + 9 ∧
      (∀ i X, b.HasClause i X → p.1.HasClause i X) ∧
      (∀ q ∈ p.2, p.1.HasClause q.1 q.2) ∧
      (∀ q ∈ p.2, ∀ u ∈ q.2, u.var ∈ [u1v, u2v, u3v, l1L.var, l2L.var]) ∧
      (∀ α : Assignment N, (∀ q ∈ p.2, q.2.eval α = true) →
        zL.eval α = xor (l1L.eval α) (l2L.eval α)) } := by
  intro N hb1 hb2 hb3 hz_lt zL l1L l2L u1v u2v u3v
  obtain ⟨⟨b1, q1⟩, hl1, hm1, hh1, ho1, hs1⟩ := pushAndGateHyps b hx.g1
  obtain ⟨⟨b2, q2⟩, hl2, hm2, hh2, ho2, hs2⟩ := pushAndGateHyps b1 hx.g2
  obtain ⟨⟨b3, q3⟩, hl3, hm3, hh3, ho3, hs3⟩ := pushAndGateHyps b2 hx.g3
  dsimp only at hl1 hm1 hh1 ho1 hs1 hl2 hm2 hh2 ho2 hs2 hl3 hm3 hh3 ho3 hs3
  refine ⟨(b3, q1 ++ q2 ++ q3),
    by dsimp only; omega,
    fun i X hi => hm3 _ _ (hm2 _ _ (hm1 _ _ hi)),
    fun q hq => by
      rcases List.mem_append.mp hq with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact hm3 _ _ (hm2 _ _ (hh1 q h1))
        · exact hm3 _ _ (hh2 q h2)
      · exact hh3 q h3,
    fun q hq u hu => by
      rcases List.mem_append.mp hq with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · have hv := ho1 q h1 u hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with h' | h' | h' <;> simp [h', u1v, l1L, l2L, RawLit.toLit]
        · have hv := ho2 q h2 u hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with h' | h' | h' <;> simp [h', u2v, l1L, l2L, RawLit.toLit]
      · have hv := ho3 q h3 u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with h' | h' | h' <;> simp [h', u1v, u2v, u3v, RawLit.toLit],
    fun α hall => by
      have e1 := hs1 α (fun q hq => hall q (List.mem_append_left _ (List.mem_append_left _ hq)))
      have e2 := hs2 α (fun q hq => hall q (List.mem_append_left _ (List.mem_append_right _ hq)))
      have e3 := hs3 α (fun q hq => hall q (List.mem_append_right _ hq))
      have hz_eq : zL.eval α = !((hx.u3.toLit hb3.2.2.1).eval α) := by
        rw [show zL = hx.u3.neg.toLit hb3.2.2.1 from toLit_congr hx.hz _ _,
          toLit_eval_neg (N := n + st.defs.length) hx.u3 hb3.2.2.1 hb3.2.2.1 α]
      rw [toLit_eval_neg (N := n + st.defs.length) l2 hb1.2.2.2.2 hb2.2.2.2.2 α] at e1
      rw [toLit_eval_neg (N := n + st.defs.length) l1 hb2.2.2.2.1 hb1.2.2.2.1 α] at e2
      rw [toLit_eval_neg (N := n + st.defs.length) hx.u1 hb3.2.2.2.1 hb1.2.2.1 α,
        toLit_eval_neg (N := n + st.defs.length) hx.u2 hb3.2.2.2.2 hb2.2.2.1 α] at e3
      have hl1_eq : (l1.toLit hb2.2.2.2.1).eval α = l1L.eval α := rfl
      have hl2_eq : (l2.toLit hb1.2.2.2.2).eval α = l2L.eval α := rfl
      rw [hz_eq, e3, e1, e2, hl1_eq, hl2_eq]
      cases (l1L.eval α) <;> cases (l2L.eval α) <;> rfl⟩

/-- Push all `9` Tseitin clauses of a `HasMuxGate st z sel t f` into `b : DAGResBuilder`. -/
def pushMuxGateHyps {n : Nat} {F : CNF n} {st : RawER n}
    (b : DAGResBuilder (erExtendedCNF F st.toERExtDefs))
    {z sel t f : RawLit} (hm : HasMuxGate st z sel t f) :
    let N := n + st.defs.length
    let hb1 := hm.g1.bounds
    let hb2 := hm.g2.bounds
    let hb3 := hm.g3.bounds
    let hz_lt : z.var < N := by rw [hm.hz]; exact hb3.2.2.1
    let zL := z.toLit hz_lt
    let selL := sel.toLit hb1.2.2.2.1
    let tL := t.toLit hb1.2.2.2.2
    let fL := f.toLit hb2.2.2.2.2
    let u1v : Fin N := ⟨hm.u1.var, hb1.2.2.1⟩
    let u2v : Fin N := ⟨hm.u2.var, hb2.2.2.1⟩
    let u3v : Fin N := ⟨hm.u3.var, hb3.2.2.1⟩
    { p : DAGResBuilder (erExtendedCNF F st.toERExtDefs) × List (Nat × Clause N) //
      p.1.steps.length = b.steps.length + 9 ∧
      (∀ i X, b.HasClause i X → p.1.HasClause i X) ∧
      (∀ q ∈ p.2, p.1.HasClause q.1 q.2) ∧
      (∀ q ∈ p.2, ∀ u ∈ q.2, u.var ∈ [u1v, u2v, u3v, selL.var, tL.var, fL.var]) ∧
      (∀ α : Assignment N, (∀ q ∈ p.2, q.2.eval α = true) →
        zL.eval α = (if selL.eval α then tL.eval α else fL.eval α)) } := by
  intro N hb1 hb2 hb3 hz_lt zL selL tL fL u1v u2v u3v
  obtain ⟨⟨b1, q1⟩, hl1, hm1, hh1, ho1, hs1⟩ := pushAndGateHyps b hm.g1
  obtain ⟨⟨b2, q2⟩, hl2, hm2, hh2, ho2, hs2⟩ := pushAndGateHyps b1 hm.g2
  obtain ⟨⟨b3, q3⟩, hl3, hm3, hh3, ho3, hs3⟩ := pushAndGateHyps b2 hm.g3
  dsimp only at hl1 hm1 hh1 ho1 hs1 hl2 hm2 hh2 ho2 hs2 hl3 hm3 hh3 ho3 hs3
  refine ⟨(b3, q1 ++ q2 ++ q3),
    by dsimp only; omega,
    fun i X hi => hm3 _ _ (hm2 _ _ (hm1 _ _ hi)),
    fun q hq => by
      rcases List.mem_append.mp hq with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact hm3 _ _ (hm2 _ _ (hh1 q h1))
        · exact hm3 _ _ (hh2 q h2)
      · exact hh3 q h3,
    fun q hq u hu => by
      rcases List.mem_append.mp hq with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · have hv := ho1 q h1 u hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with h' | h' | h' <;> simp [h', u1v, selL, tL, RawLit.toLit]
        · have hv := ho2 q h2 u hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with h' | h' | h' <;> simp [h', u2v, selL, fL, RawLit.toLit]
      · have hv := ho3 q h3 u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with h' | h' | h' <;> simp [h', u1v, u2v, u3v, RawLit.toLit],
    fun α hall => by
      have e1 := hs1 α (fun q hq => hall q (List.mem_append_left _ (List.mem_append_left _ hq)))
      have e2 := hs2 α (fun q hq => hall q (List.mem_append_left _ (List.mem_append_right _ hq)))
      have e3 := hs3 α (fun q hq => hall q (List.mem_append_right _ hq))
      have hz_eq : zL.eval α = !((hm.u3.toLit hb3.2.2.1).eval α) := by
        rw [show zL = hm.u3.neg.toLit hb3.2.2.1 from toLit_congr hm.hz _ _,
          toLit_eval_neg (N := n + st.defs.length) hm.u3 hb3.2.2.1 hb3.2.2.1 α]
      rw [toLit_eval_neg (N := n + st.defs.length) sel hb2.2.2.2.1 hb1.2.2.2.1 α] at e2
      rw [toLit_eval_neg (N := n + st.defs.length) hm.u1 hb3.2.2.2.1 hb1.2.2.1 α,
        toLit_eval_neg (N := n + st.defs.length) hm.u2 hb3.2.2.2.2 hb2.2.2.1 α] at e3
      rw [hz_eq, e3, e1, e2]
      cases (selL.eval α) <;> cases (tL.eval α) <;> cases (fL.eval α) <;> rfl⟩

/-- Push all `12` Tseitin clauses of a `HasXorProdGate st z s a b` into `b : DAGResBuilder`. -/
def pushXorProdGateHyps {n : Nat} {F : CNF n} {st : RawER n}
    (b : DAGResBuilder (erExtendedCNF F st.toERExtDefs))
    {z s a bLit : RawLit} (hxp : HasXorProdGate st z s a bLit) :
    let N := n + st.defs.length
    let hbp := hxp.gProd.bounds
    let hb1 := hxp.gXor.g1.bounds
    let hb2 := hxp.gXor.g2.bounds
    let hb3 := hxp.gXor.g3.bounds
    let hz_lt : z.var < N := by rw [hxp.gXor.hz]; exact hb3.2.2.1
    let zL := z.toLit hz_lt
    let sL := s.toLit hb1.2.2.2.1
    let aL := a.toLit hbp.2.2.2.1
    let bL := bLit.toLit hbp.2.2.2.2
    let pv : Fin N := ⟨hxp.prod.var, hbp.2.2.1⟩
    let u1v : Fin N := ⟨hxp.gXor.u1.var, hb1.2.2.1⟩
    let u2v : Fin N := ⟨hxp.gXor.u2.var, hb2.2.2.1⟩
    let u3v : Fin N := ⟨hxp.gXor.u3.var, hb3.2.2.1⟩
    { p : DAGResBuilder (erExtendedCNF F st.toERExtDefs) × List (Nat × Clause N) //
      p.1.steps.length = b.steps.length + 12 ∧
      (∀ i X, b.HasClause i X → p.1.HasClause i X) ∧
      (∀ q ∈ p.2, p.1.HasClause q.1 q.2) ∧
      (∀ q ∈ p.2, ∀ u ∈ q.2, u.var ∈ [pv, u1v, u2v, u3v, sL.var, aL.var, bL.var]) ∧
      (∀ α : Assignment N, (∀ q ∈ p.2, q.2.eval α = true) →
        zL.eval α = xor (sL.eval α) (aL.eval α && bL.eval α)) } := by
  intro N hbp hb1 hb2 hb3 hz_lt zL sL aL bL pv u1v u2v u3v
  obtain ⟨⟨b1, qp⟩, hlp, hmp, hhp, hop, hsp⟩ := pushAndGateHyps b hxp.gProd
  obtain ⟨⟨b2, qx⟩, hlx, hmx, hhx, hox, hsx⟩ := pushXorGateHyps b1 hxp.gXor
  dsimp only at hlp hmp hhp hop hsp hlx hmx hhx hox hsx
  refine ⟨(b2, qp ++ qx),
    by dsimp only; omega,
    fun i X hi => hmx _ _ (hmp _ _ hi),
    fun q hq => by
      rcases List.mem_append.mp hq with hp | hx
      · exact hmx _ _ (hhp q hp)
      · exact hhx q hx,
    fun q hq u hu => by
      rcases List.mem_append.mp hq with hp | hx
      · have hv := hop q hp u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with h' | h' | h' <;> simp [h', pv, aL, bL, RawLit.toLit]
      · have hv := hox q hx u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with h' | h' | h' | h' | h' <;> simp [h', pv, u1v, u2v, u3v, sL, RawLit.toLit],
    fun α hall => by
      have ep := hsp α (fun q hq => hall q (List.mem_append_left _ hq))
      have ex := hsx α (fun q hq => hall q (List.mem_append_right _ hq))
      have hp_eq : (hxp.prod.toLit hb2.2.2.2.2).eval α = (hxp.prod.toLit hbp.2.2.1).eval α := rfl
      rw [ex, hp_eq, ep]⟩

/-! ### Subsection 1.2: Additive Pure-Variable Extended Resolution Reductions (`ERReduction`) -/

/-- Map a variable rename `φ : Fin M → Fin N` across a literal. -/
def mapLitVar {M N : Nat} (φ : Fin M → Fin N) (l : Lit M) : Lit N :=
  ⟨φ l.var, l.sign⟩

/-- Map a variable rename `φ : Fin M → Fin N` across a clause. -/
def mapClauseVar {M N : Nat} (φ : Fin M → Fin N) (c : Clause M) : Clause N :=
  c.map (mapLitVar φ)

@[simp] private theorem mapLitVar_neg {M N : Nat} (φ : Fin M → Fin N) (l : Lit M) :
    mapLitVar φ l.neg = (mapLitVar φ l).neg := rfl

@[simp] private theorem mapClauseVar_nil {M N : Nat} (φ : Fin M → Fin N) :
    mapClauseVar φ [] = [] := rfl

@[simp] private theorem mapClauseVar_cons {M N : Nat} (φ : Fin M → Fin N)
    (l : Lit M) (ls : Clause M) :
    mapClauseVar φ (l :: ls) = mapLitVar φ l :: mapClauseVar φ ls := rfl

/-- **Pure-Variable Extended Resolution Reduction (`ERReduction F G`):**
Introduces `extCount` Tseitin extension variables over `F`, defines a variable map
`varMap : Fin n₂ → Fin (n₁ + extCount)`, and constructively derives every mapped clause of `G`
inside `DAGResBuilder (erExtendedCNF F extDefs)`. -/
structure ERReduction {n₁ n₂ : Nat} (F : CNF n₁) (G : CNF n₂) where
  extCount : Nat
  extDefs : List (ERExtDef (n₁ + extCount))
  extLen : extDefs.length = extCount
  extValid : erExtDefsValid n₁ extCount 0 extDefs = true
  varMap : Fin n₂ → Fin (n₁ + extCount)
  builder : DAGResBuilder (erExtendedCNF F extDefs)
  clausesDerived : (c : Clause n₂) → c ∈ G →
    { idx : Nat // builder.HasClause idx (mapClauseVar varMap c) }

/-- Total size (`extCount + builder.steps.length`) of an `ERReduction`. -/
def ERReduction.size {n₁ n₂ : Nat} {F : CNF n₁} {G : CNF n₂} (R : ERReduction F G) : Nat :=
  R.extCount + R.builder.steps.length

private def liftSubVar (N₁ k₂ : Nat) (N : Nat) (hN : N₁ + k₂ = N) (u : Fin N₁) : Fin N :=
  ⟨u.val, by have := u.isLt; omega⟩

private def pullbackVarMap {n₁ k₁ n₂ k₂ : Nat} (varMap : Fin n₂ → Fin (n₁ + k₁))
    (u : Fin (n₂ + k₂)) : Fin (n₁ + (k₁ + k₂)) :=
  if h : u.val < n₂ then
    ⟨(varMap ⟨u.val, h⟩).val, by have := (varMap ⟨u.val, h⟩).isLt; omega⟩
  else
    ⟨n₁ + k₁ + (u.val - n₂), by have := u.isLt; omega⟩

@[simp] private theorem pullbackVarMap_castAdd {n₁ k₁ n₂ k₂ : Nat}
    (varMap : Fin n₂ → Fin (n₁ + k₁)) (v : Fin n₂) :
    pullbackVarMap (k₂ := k₂) varMap (Fin.castAdd k₂ v) =
      ⟨(varMap v).val, by have := (varMap v).isLt; omega⟩ := by
  dsimp only [pullbackVarMap, Fin.val_castAdd]
  rw [dite_pos_er v.isLt]

private theorem pullbackVarMap_ext {n₁ k₁ n₂ k₂ : Nat}
    (varMap : Fin n₂ → Fin (n₁ + k₁)) (idx : Nat) (h : n₂ + idx < n₂ + k₂) :
    pullbackVarMap varMap ⟨n₂ + idx, h⟩ = ⟨n₁ + (k₁ + idx), by omega⟩ := by
  have hnot : ¬ (n₂ + idx < n₂) := by omega
  dsimp only [pullbackVarMap]
  rw [dite_neg_er hnot]
  exact Fin.ext (by dsimp only; omega)

private theorem pullbackVarMap_lt_bound {n₁ k₁ n₂ k₂ : Nat}
    (varMap : Fin n₂ → Fin (n₁ + k₁)) (idx : Nat) (u : Fin (n₂ + k₂))
    (hu : u.val < n₂ + idx) :
    (pullbackVarMap varMap u).val < n₁ + (k₁ + idx) := by
  dsimp only [pullbackVarMap]
  split_ifs with h <;> dsimp only
  · have := (varMap ⟨u.val, h⟩).isLt
    omega
  · omega

private def mapERExtDef {M N : Nat} (φ : Fin M → Fin N) (d : ERExtDef M) : ERExtDef N :=
  ⟨mapLitVar φ d.lit1, mapLitVar φ d.lit2⟩

private theorem erAllExtClauses_prefix_mem {n k₁ k₂ : Nat}
    (φL : Fin (n + k₁) → Fin (n + (k₁ + k₂)))
    (hφL : ∀ u : Fin (n + k₁), (φL u).val = u.val) :
    ∀ (d1 : List (ERExtDef (n + k₁))) (d2 : List (ERExtDef (n + (k₁ + k₂)))) (idx : Nat),
      idx + d1.length = k₁ →
      ∀ c ∈ erAllExtClauses n k₁ idx d1,
        mapClauseVar φL c ∈ erAllExtClauses n (k₁ + k₂) idx (d1.map (mapERExtDef φL) ++ d2)
  | [], _, _, _, c, hc => by simp [erAllExtClauses] at hc
  | d :: rest, d2, idx, hlen, c, hc => by
      simp only [List.length_cons] at hlen
      have hlt1 : n + idx < n + k₁ := by omega
      have hlt2 : n + idx < n + (k₁ + k₂) := by omega
      simp only [List.map_cons, List.cons_append]
      dsimp only [erAllExtClauses] at hc ⊢
      rw [dite_pos_er hlt1] at hc
      rw [dite_pos_er hlt2]
      rcases List.mem_append.mp hc with hhead | htail
      · refine List.mem_append_left _ ?_
        have hfin : φL ⟨n + idx, hlt1⟩ = ⟨n + idx, hlt2⟩ := Fin.ext (hφL _)
        simp only [tseitinAndClauses, List.mem_cons, List.not_mem_nil, or_false] at hhead ⊢
        rcases hhead with rfl | rfl | rfl <;>
          simp [mapClauseVar, mapLitVar, mapERExtDef, hfin, Lit.neg]
      · exact List.mem_append_right _
          (erAllExtClauses_prefix_mem φL hφL rest d2 (idx + 1) (by omega) c htail)

private theorem erAllExtClauses_suffix_mem {n₁ k₁ n₂ k₂ : Nat}
    (varMap : Fin n₂ → Fin (n₁ + k₁)) :
    ∀ (d1 : List (ERExtDef (n₁ + (k₁ + k₂)))) (d2 : List (ERExtDef (n₂ + k₂))) (idx : Nat),
      d1.length = k₁ + idx →
      idx + d2.length ≤ k₂ →
      ∀ c ∈ erAllExtClauses n₂ k₂ idx d2,
        mapClauseVar (pullbackVarMap varMap) c ∈
          erAllExtClauses n₁ (k₁ + k₂) 0 (d1 ++ d2.map (mapERExtDef (pullbackVarMap varMap)))
  | d1, [], idx, _, _, c, hc => by simp [erAllExtClauses] at hc
  | d1, d :: rest, idx, hd1, hd2, c, hc => by
      simp only [List.length_cons] at hd2
      have hlt2 : n₂ + idx < n₂ + k₂ := by omega
      have hlt1 : n₁ + (0 + (k₁ + idx)) < n₁ + (k₁ + k₂) := by omega
      dsimp only [erAllExtClauses] at hc
      rw [dite_pos_er hlt2] at hc
      rcases List.mem_append.mp hc with hhead | htail
      · let fullDefs := d1 ++ (d :: rest).map (mapERExtDef (pullbackVarMap varMap))
        have hget : fullDefs[k₁ + idx]? =
            some (mapERExtDef (pullbackVarMap varMap) d) := by
          dsimp only [fullDefs]
          rw [List.getElem?_append_right (by omega), hd1, Nat.sub_self]
          rfl
        refine mem_erAllExtClauses_of_getElem _ 0 (k₁ + idx) _ hlt1 hget _ ?_
        have hfin : pullbackVarMap varMap ⟨n₂ + idx, hlt2⟩ = ⟨n₁ + (0 + (k₁ + idx)), hlt1⟩ := by
          rw [pullbackVarMap_ext]
          exact Fin.ext (by dsimp only; omega)
        simp only [tseitinAndClauses, List.mem_cons, List.not_mem_nil, or_false] at hhead ⊢
        rcases hhead with rfl | rfl | rfl <;>
          simp [mapClauseVar, mapLitVar, mapERExtDef, hfin, Lit.neg]
      · have hsplit : d1 ++ (d :: rest).map (mapERExtDef (pullbackVarMap varMap)) =
            (d1 ++ [mapERExtDef (pullbackVarMap varMap) d]) ++
              rest.map (mapERExtDef (pullbackVarMap varMap)) := by
          simp [List.append_assoc]
        rw [hsplit]
        exact erAllExtClauses_suffix_mem varMap _ rest (idx + 1)
          (by rw [List.length_append, List.length_singleton, hd1]; omega) (by omega) c htail

private def mapDAGStepVar {M N : Nat} (φ : Fin M → Fin N) : DAGResStep M → DAGResStep N
  | .axiomClause c => .axiomClause (mapClauseVar φ c)
  | .weaken idx c => .weaken idx (mapClauseVar φ c)
  | .resolve v iL iR c => .resolve (φ v) iL iR (mapClauseVar φ c)

@[simp] private theorem mapDAGStepVar_clause {M N : Nat} (φ : Fin M → Fin N) (s : DAGResStep M) :
    (mapDAGStepVar φ s).clause = mapClauseVar φ s.clause := by
  cases s <;> rfl

private theorem mapDAGStepVar_valid {M N : Nat} {F₁ : CNF M} {F₂ : CNF N}
    (φ : Fin M → Fin N) (hAx : ∀ c ∈ F₁, mapClauseVar φ c ∈ F₂) :
    ∀ (ss : List (DAGResStep M)) (prev : List (Clause M)),
      dagStepsValid F₁ prev ss = true →
      dagStepsValid F₂ (prev.map (mapClauseVar φ)) (ss.map (mapDAGStepVar φ)) = true
  | [], _, _ => rfl
  | s :: rest, prev, hv => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, dagStepsValid, Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · cases s with
        | axiomClause c =>
            exact decide_eq_true (hAx c (of_decide_eq_true hv.1))
        | weaken idx c =>
            dsimp only [mapDAGStepVar, DAGResStep.isValid] at hv ⊢
            cases hp : prev[idx]? with
            | none => rw [hp] at hv; cases hv.1
            | some c0 =>
                rw [hp] at hv
                rw [List.getElem?_map, hp]
                dsimp only [Option.map]
                rw [List.all_eq_true] at hv ⊢
                intro lt hlt
                obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hlt
                exact decide_eq_true (List.mem_map.mpr ⟨l0, of_decide_eq_true (hv.1 l0 hl0), rfl⟩)
        | resolve v iL iR c =>
            dsimp only [mapDAGStepVar, DAGResStep.isValid] at hv ⊢
            cases hL : prev[iL]? with
            | none => rw [hL] at hv; cases hv.1
            | some cL =>
                cases hR : prev[iR]? with
                | none => rw [hL, hR] at hv; cases hv.1
                | some cR =>
                    rw [hL, hR] at hv
                    rw [List.getElem?_map, List.getElem?_map, hL, hR]
                    dsimp only [Option.map]
                    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                      Bool.or_eq_true] at hv ⊢
                    obtain ⟨⟨⟨hmL, hmR⟩, hsL⟩, hsR⟩ := hv.1
                    refine ⟨⟨⟨List.mem_map.mpr ⟨⟨v, true⟩, hmL, rfl⟩,
                      List.mem_map.mpr ⟨⟨v, false⟩, hmR, rfl⟩⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
                    · obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hlt
                      rcases hsL l0 hl0 with rfl | hinc
                      · exact Or.inl rfl
                      · exact Or.inr (List.mem_map.mpr ⟨l0, hinc, rfl⟩)
                    · obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hlt
                      rcases hsR l0 hl0 with rfl | hinc
                      · exact Or.inl rfl
                      · exact Or.inr (List.mem_map.mpr ⟨l0, hinc, rfl⟩)
      · have hrec := mapDAGStepVar_valid φ hAx rest (prev ++ [s.clause]) hv.2
        rw [List.map_append, List.map_singleton] at hrec
        rw [mapDAGStepVar_clause]
        exact hrec

/-- **Strictly Additive Pullback of `ERProof` along `ERReduction` (`ERReduction.pullback`):**
Composes `R : ERReduction F G` with `π : ERProof G` into an `ERProof F` with exact additive size
`(R.pullback π).size = R.size + π.size`. -/
def ERReduction.pullback {n₁ n₂ : Nat} {F : CNF n₁} {G : CNF n₂}
    (R : ERReduction F G) (π : ERProof G) :
    { π' : ERProof F // π'.size = R.size + π.size } := by
  let k₁ := R.extCount
  let k₂ := π.extCount
  let φL : Fin (n₁ + k₁) → Fin (n₁ + (k₁ + k₂)) := fun u => ⟨u.val, by have := u.isLt; omega⟩
  let φR : Fin (n₂ + k₂) → Fin (n₁ + (k₁ + k₂)) := pullbackVarMap R.varMap
  let defsL := R.extDefs.map (mapERExtDef φL)
  let defsR := π.extDefs.map (mapERExtDef φR)
  let extDefs := defsL ++ defsR
  have hextLen : extDefs.length = k₁ + k₂ := by
    simp only [extDefs, defsL, defsR, List.length_append, List.length_map, R.extLen, π.extLen]
    rfl
  have hextValid : erExtDefsValid n₁ (k₁ + k₂) 0 extDefs = true := by
    have hvL : ∀ (ds : List (ERExtDef (n₁ + k₁))) (idx : Nat),
        erExtDefsValid n₁ k₁ idx ds = true →
        erExtDefsValid n₁ (k₁ + k₂) idx (ds.map (mapERExtDef φL) ++ defsR) =
          erExtDefsValid n₁ (k₁ + k₂) (idx + ds.length) defsR := by
      intro ds
      induction ds with
      | nil => intro idx _; simp
      | cons d rest ih =>
          intro idx hv
          simp only [erExtDefsValid, Bool.and_eq_true, decide_eq_true_eq] at hv
          simp only [List.map_cons, List.cons_append, erExtDefsValid, List.length_cons,
             mapERExtDef, mapLitVar]
          have h1 : decide ((φL d.lit1.var).val < n₁ + idx) = true := decide_eq_true hv.1.1
          have h2 : decide ((φL d.lit2.var).val < n₁ + idx) = true := decide_eq_true hv.1.2
          rw [h1, h2, Bool.true_and, Bool.true_and, ih (idx + 1) hv.2]
          have hidx : idx + 1 + rest.length = idx + (rest.length + 1) := by omega
          rw [hidx]
    have hvR : ∀ (ds : List (ERExtDef (n₂ + k₂))) (idx : Nat),
        erExtDefsValid n₂ k₂ idx ds = true →
        erExtDefsValid n₁ (k₁ + k₂) (k₁ + idx) (ds.map (mapERExtDef φR)) = true := by
      intro ds
      induction ds with
      | nil => intro _ _; rfl
      | cons d rest ih =>
          intro idx hv
          simp only [erExtDefsValid, Bool.and_eq_true, decide_eq_true_eq] at hv
          simp only [List.map_cons, erExtDefsValid, mapERExtDef, mapLitVar, Bool.and_eq_true,
            decide_eq_true_eq]
          refine ⟨⟨pullbackVarMap_lt_bound R.varMap idx d.lit1.var hv.1.1,
            pullbackVarMap_lt_bound R.varMap idx d.lit2.var hv.1.2⟩, ?_⟩
          have hidx : k₁ + idx + 1 = k₁ + (idx + 1) := by omega
          rw [hidx]
          exact ih (idx + 1) hv.2
    dsimp only [extDefs, defsL]
    rw [hvL R.extDefs 0 R.extValid, Nat.zero_add, R.extLen]
    exact hvR π.extDefs 0 π.extValid
  let extF := erExtendedCNF F extDefs
  have hAxL : ∀ c ∈ erExtendedCNF F R.extDefs, mapClauseVar φL c ∈ extF := by
    intro c hc
    rcases List.mem_append.mp hc with hbase | hext
    · refine List.mem_append_left _ ?_
      obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hbase
      refine List.mem_map.mpr ⟨c0, hc0, ?_⟩
      dsimp only [mapClauseVar, liftClause]
      rw [List.map_map]
      rfl
    · exact List.mem_append_right _
        (erAllExtClauses_prefix_mem φL (fun _ => rfl) R.extDefs defsR 0
          (by rw [Nat.zero_add, R.extLen]) c hext)
  let stepsL := R.builder.steps.map (mapDAGStepVar φL)
  let linesL := R.builder.lines.map (mapClauseVar φL)
  have hlinesL_eq : linesL = stepsL.map DAGResStep.clause := by
    dsimp only [linesL, stepsL]
    rw [R.builder.lines_eq, List.map_map, List.map_map]
    exact List.map_congr_left fun s _ => (mapDAGStepVar_clause φL s).symm
  have hvalL : dagStepsValid extF [] stepsL = true :=
    mapDAGStepVar_valid φL hAxL R.builder.steps [] R.builder.valid
  let off := linesL.length
  have hoff_eq : off = stepsL.length := by
    dsimp only [off]; rw [hlinesL_eq, List.length_map]
  let trStep : DAGResStep (n₂ + k₂) → DAGResStep (n₁ + (k₁ + k₂)) := fun s =>
    match s with
    | .axiomClause c =>
        match G.find? (fun g => decide (liftClause k₂ g = c)) with
        | some g =>
            if hg : g ∈ G then
              .weaken (R.clausesDerived g hg).1 (mapClauseVar φR c)
            else
              .axiomClause (mapClauseVar φR c)
        | none => .axiomClause (mapClauseVar φR c)
    | .weaken i c => .weaken (off + i) (mapClauseVar φR c)
    | .resolve v iL iR c => .resolve (φR v) (off + iL) (off + iR) (mapClauseVar φR c)
  have htr_clause : ∀ s, (trStep s).clause = mapClauseVar φR s.clause := by
    intro s
    cases s with
    | axiomClause c =>
        dsimp only [trStep]
        cases G.find? (fun g => decide (liftClause k₂ g = c)) with
        | none => rfl
        | some g => dsimp only; split_ifs <;> rfl
    | weaken _ _ => rfl
    | resolve _ _ _ _ => rfl
  have hvalR : ∀ (ss : List (DAGResStep (n₂ + k₂))) (prev : List (Clause (n₂ + k₂))),
      dagStepsValid (erExtendedCNF G π.extDefs) prev ss = true →
      dagStepsValid extF (linesL ++ prev.map (mapClauseVar φR)) (ss.map trStep) = true := by
    intro ss
    induction ss with
    | nil => intro _ _; rfl
    | cons s rest ih =>
        intro prev hv
        simp only [dagStepsValid, Bool.and_eq_true] at hv
        simp only [List.map_cons, dagStepsValid, Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · cases s with
          | axiomClause c =>
              dsimp only [trStep]
              cases hfind : G.find? (fun g => decide (liftClause k₂ g = c)) with
              | some g =>
                  have hg_mem : g ∈ G := List.mem_of_find?_eq_some hfind
                  have hgc : liftClause k₂ g = c :=
                    of_decide_eq_true (List.find?_eq_some_iff_append.mp hfind).1
                  dsimp only
                  rw [dite_pos_er hg_mem]
                  let idx0 := (R.clausesDerived g hg_mem).1
                  have hhas0 : R.builder.lines[idx0]? = some (mapClauseVar R.varMap g) :=
                    (R.clausesDerived g hg_mem).2
                  have hidx0_lt : idx0 < linesL.length := by
                    dsimp only [linesL]
                    rw [List.length_map]
                    exact (List.getElem?_eq_some_iff.mp hhas0).1
                  set curLines := linesL ++ prev.map (mapClauseVar φR)
                  have hgetL : curLines[idx0]? =
                      some (mapClauseVar φL (mapClauseVar R.varMap g)) := by
                    dsimp only [curLines]
                    rw [List.getElem?_append_left hidx0_lt]
                    dsimp only [linesL]
                    rw [List.getElem?_map, hhas0]
                    rfl
                  have hmap_eq : mapClauseVar φL (mapClauseVar R.varMap g) = mapClauseVar φR c := by
                    rw [← hgc]
                    dsimp only [mapClauseVar, liftClause]
                    rw [List.map_map, List.map_map]
                    refine List.map_congr_left fun l _ => ?_
                    dsimp only [Function.comp, mapLitVar, liftLit, φR]
                    rw [pullbackVarMap_castAdd]
                  dsimp only [DAGResStep.isValid]
                  cases hp : curLines[idx0]? with
                  | none => rw [hgetL] at hp; cases hp
                  | some c0 =>
                      rw [hgetL] at hp
                      injection hp with hp_eq
                      subst hp_eq
                      rw [hmap_eq]
                      exact List.all_eq_true.mpr fun l hl => decide_eq_true hl
              | none =>
                  have hc_mem : c ∈ erExtendedCNF G π.extDefs := of_decide_eq_true hv.1
                  rcases List.mem_append.mp hc_mem with hlift | hext
                  · exfalso
                    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hlift
                    have hno := (List.find?_eq_none.mp hfind) g hg
                    dsimp only [k₂] at hno
                    simp at hno
                  · have hin := erAllExtClauses_suffix_mem R.varMap defsL π.extDefs 0
                      (by simp [defsL, R.extLen]) (by rw [Nat.zero_add, π.extLen]) c hext
                    exact decide_eq_true (List.mem_append_right _ hin)
          | weaken i c =>
              dsimp only [trStep, DAGResStep.isValid] at hv ⊢
              cases hp : prev[i]? with
              | none => rw [hp] at hv; cases hv.1
              | some c0 =>
                  rw [hp] at hv
                  rw [List.getElem?_append_right (Nat.le_add_right off i),
                    Nat.add_sub_cancel_left, List.getElem?_map, hp]
                  dsimp only [Option.map]
                  rw [List.all_eq_true] at hv ⊢
                  intro lt hlt
                  obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hlt
                  exact decide_eq_true (List.mem_map.mpr ⟨l0, of_decide_eq_true (hv.1 l0 hl0), rfl⟩)
          | resolve v iL iR c =>
              dsimp only [trStep, DAGResStep.isValid] at hv ⊢
              cases hL : prev[iL]? with
              | none => rw [hL] at hv; cases hv.1
              | some cL =>
                  cases hR : prev[iR]? with
                  | none => rw [hL, hR] at hv; cases hv.1
                  | some cR =>
                      rw [hL, hR] at hv
                      rw [List.getElem?_append_right (Nat.le_add_right off iL),
                        List.getElem?_append_right (Nat.le_add_right off iR),
                        Nat.add_sub_cancel_left, Nat.add_sub_cancel_left,
                        List.getElem?_map, List.getElem?_map, hL, hR]
                      dsimp only [Option.map]
                      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                        Bool.or_eq_true] at hv ⊢
                      obtain ⟨⟨⟨hmL, hmR⟩, hsL⟩, hsR⟩ := hv.1
                      refine ⟨⟨⟨List.mem_map.mpr ⟨⟨v, true⟩, hmL, rfl⟩,
                        List.mem_map.mpr ⟨⟨v, false⟩, hmR, rfl⟩⟩, fun lt hlt => ?_⟩, fun lt hlt => ?_⟩
                      · obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hlt
                        rcases hsL l0 hl0 with rfl | hinc
                        · exact Or.inl rfl
                        · exact Or.inr (List.mem_map.mpr ⟨l0, hinc, rfl⟩)
                      · obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hlt
                        rcases hsR l0 hl0 with rfl | hinc
                        · exact Or.inl rfl
                        · exact Or.inr (List.mem_map.mpr ⟨l0, hinc, rfl⟩)
        · have hrec := ih (prev ++ [s.clause]) hv.2
          rw [List.map_append, List.map_singleton, ← List.append_assoc] at hrec
          rw [htr_clause]
          exact hrec
  have hsteps_append : ∀ (s1 s2 : List (DAGResStep (n₁ + (k₁ + k₂)))) (p : List _),
      dagStepsValid extF p s1 = true →
      dagStepsValid extF (p ++ s1.map DAGResStep.clause) s2 = true →
      dagStepsValid extF p (s1 ++ s2) = true := by
    intro s1
    induction s1 with
    | nil => intro s2 p _ h2; simpa using h2
    | cons st rest ih =>
        intro s2 p h1 h2
        simp only [dagStepsValid, Bool.and_eq_true, List.cons_append] at h1 ⊢
        refine ⟨h1.1, ih s2 (p ++ [st.clause]) h1.2 ?_⟩
        simpa [List.append_assoc] using h2
  let allSteps := stepsL ++ π.resProof.steps.map trStep
  have hallValid : dagStepsValid extF [] allSteps = true := by
    refine hsteps_append stepsL (π.resProof.steps.map trStep) [] hvalL ?_
    rw [List.nil_append, ← hlinesL_eq]
    simpa using hvalR π.resProof.steps [] π.resProof.valid
  have hallNe : allSteps ≠ [] := by
    refine List.append_ne_nil_of_right_ne_nil _ ?_
    intro hnil
    exact π.resProof.nonempty (List.map_eq_nil_iff.mp hnil)
  have hallLast : (allSteps.getLast hallNe).clause = [] := by
    have hrNe : π.resProof.steps.map trStep ≠ [] := fun hnil =>
      π.resProof.nonempty (List.map_eq_nil_iff.mp hnil)
    dsimp only [allSteps]
    rw [List.getLast_append_of_ne_nil _ hrNe, List.getLast_map, htr_clause,
      π.resProof.last_nil, mapClauseVar_nil]
  let resProof : DAGResProof extF := ⟨allSteps, hallValid, hallNe, hallLast⟩
  let outProof : ERProof F := ⟨k₁ + k₂, extDefs, hextLen, hextValid, resProof⟩
  refine ⟨outProof, ?_⟩
  dsimp only [outProof, ERProof.size, resProof, DAGResProof.size, allSteps, stepsL, ERReduction.size]
  rw [List.length_append, List.length_map, List.length_map]
  omega

/-! ## Section 2: Compositional `LocalHyps`, `genMatInvF2CNF` Adapters, & Schur Elimination -/

/-- Compositional local premise accumulator over `b₀ : DAGResBuilder extCNF` tracking added step
count `≤ sBound`, support variable count `≤ vBound`, and semantic invariant `P : Assignment N → Prop`. -/
structure LocalHyps {N : Nat} {extCNF : CNF N}
    (b₀ : DAGResBuilder extCNF) (sBound vBound : Nat) (P : Assignment N → Prop) where
  out : DAGResBuilder extCNF
  le : b₀.steps.length ≤ out.steps.length
  up : out.steps.length ≤ b₀.steps.length + sBound
  mono : ∀ i X, b₀.HasClause i X → out.HasClause i X
  hyps : List (Nat × Clause N)
  vars : List (Fin N)
  vars_le : vars.length ≤ vBound
  hasC : ∀ q ∈ hyps, out.HasClause q.1 q.2
  occ : ∀ q ∈ hyps, ∀ u ∈ q.2, u.var ∈ vars
  sem : ∀ α : Assignment N, (∀ q ∈ hyps, q.2.eval α = true) → P α

/-- Empty `LocalHyps` accumulator (`0` steps, `0` support variables). -/
def LocalHyps.empty {N : Nat} {extCNF : CNF N} (b₀ : DAGResBuilder extCNF) :
    LocalHyps b₀ 0 0 (fun _ => True) where
  out := b₀
  le := Nat.le_refl _
  up := Nat.le_refl _
  mono := fun _ _ h => h
  hyps := []
  vars := []
  vars_le := Nat.le_refl 0
  hasC := fun _ h => by cases h
  occ := fun _ h => by cases h
  sem := fun _ _ => trivial

/-- Add a previously derived unit clause `[l]` (present in `b₀` at `idx`) to `LocalHyps`. -/
def LocalHyps.withUnit {N : Nat} {extCNF : CNF N} {b₀ : DAGResBuilder extCNF}
    {sB vB : Nat} {P : Assignment N → Prop}
    (H : LocalHyps b₀ sB vB P) (idx : Nat) (l : Lit N) (hl : b₀.HasClause idx [l]) :
    LocalHyps b₀ sB (vB + 1) (fun α => P α ∧ l.eval α = true) where
  out := H.out
  le := H.le
  up := H.up
  mono := H.mono
  hyps := H.hyps ++ [(idx, [l])]
  vars := H.vars ++ [l.var]
  vars_le := by have := H.vars_le; simp only [List.length_append, List.length_singleton]; omega
  hasC := fun q hq => by
    rcases List.mem_append.mp hq with h1 | h2
    · exact H.hasC q h1
    · obtain rfl := List.mem_singleton.mp h2
      exact H.mono idx [l] hl
  occ := fun q hq u hu => by
    rcases List.mem_append.mp hq with h1 | h2
    · exact List.mem_append_left _ (H.occ q h1 u hu)
    · obtain rfl := List.mem_singleton.mp h2
      obtain rfl := List.mem_singleton.mp hu
      exact List.mem_append_right _ List.mem_cons_self
  sem := fun α hall =>
    ⟨H.sem α (fun q hq => hall q (List.mem_append_left _ hq)), by
      have hev := hall (idx, [l]) (List.mem_append_right _ List.mem_cons_self)
      simpa [Clause.eval] using hev⟩

/-- Add a `HasAndGate` (`z ↔ l1 ∧ l2`) to `LocalHyps` (`+3` steps, `+3` vars). -/
def LocalHyps.withAnd {n : Nat} {F : CNF n} {st : RawER n}
    {b₀ : DAGResBuilder (erExtendedCNF F st.toERExtDefs)}
    {sB vB : Nat} {P : Assignment (n + st.defs.length) → Prop}
    (H : LocalHyps b₀ sB vB P) {z l1 l2 : RawLit} (hg : HasAndGate st z l1 l2) :
    let hb := hg.bounds
    LocalHyps b₀ (sB + 3) (vB + 3) (fun α =>
      P α ∧ (z.toLit hb.2.2.1).eval α =
        ((l1.toLit hb.2.2.2.1).eval α && (l2.toLit hb.2.2.2.2).eval α)) := by
  intro hb
  obtain ⟨⟨b1, qs⟩, hlen, hmono, hhas, hocc, hsem⟩ := pushAndGateHyps H.out hg
  dsimp only at hlen hmono hhas hocc hsem
  refine
    { out := b1
      le := by have := H.le; omega
      up := by have := H.up; omega
      mono := fun i X hi => hmono _ _ (H.mono _ _ hi)
      hyps := H.hyps ++ qs
      vars := H.vars ++ [(z.toLit hb.2.2.1).var, (l1.toLit hb.2.2.2.1).var, (l2.toLit hb.2.2.2.2).var]
      vars_le := by have := H.vars_le; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      hasC := fun q hq => by
        rcases List.mem_append.mp hq with h1 | h2
        · exact hmono _ _ (H.hasC q h1)
        · exact hhas q h2
      occ := fun q hq u hu => by
        rcases List.mem_append.mp hq with h1 | h2
        · exact List.mem_append_left _ (H.occ q h1 u hu)
        · exact List.mem_append_right _ (hocc q h2 u hu)
      sem := fun α hall =>
        ⟨H.sem α (fun q hq => hall q (List.mem_append_left _ hq)),
         hsem α (fun q hq => hall q (List.mem_append_right _ hq))⟩ }

/-- Add a `HasXorGate` (`z ↔ l1 ⊕ l2`) to `LocalHyps` (`+9` steps, `+5` vars). -/
def LocalHyps.withXor {n : Nat} {F : CNF n} {st : RawER n}
    {b₀ : DAGResBuilder (erExtendedCNF F st.toERExtDefs)}
    {sB vB : Nat} {P : Assignment (n + st.defs.length) → Prop}
    (H : LocalHyps b₀ sB vB P) {z l1 l2 : RawLit} (hx : HasXorGate st z l1 l2) :
    let hb1 := hx.g1.bounds; let hb2 := hx.g2.bounds; let hb3 := hx.g3.bounds
    let hz_lt : z.var < n + st.defs.length := by rw [hx.hz]; exact hb3.2.2.1
    LocalHyps b₀ (sB + 9) (vB + 5) (fun α =>
      P α ∧ (z.toLit hz_lt).eval α =
        xor ((l1.toLit hb1.2.2.2.1).eval α) ((l2.toLit hb2.2.2.2.2).eval α)) := by
  intro hb1 hb2 hb3 hz_lt
  obtain ⟨⟨b1, qs⟩, hlen, hmono, hhas, hocc, hsem⟩ := pushXorGateHyps H.out hx
  dsimp only at hlen hmono hhas hocc hsem
  refine
    { out := b1
      le := by have := H.le; omega
      up := by have := H.up; omega
      mono := fun i X hi => hmono _ _ (H.mono _ _ hi)
      hyps := H.hyps ++ qs
      vars := H.vars ++ [⟨hx.u1.var, hb1.2.2.1⟩, ⟨hx.u2.var, hb2.2.2.1⟩, ⟨hx.u3.var, hb3.2.2.1⟩,
        (l1.toLit hb1.2.2.2.1).var, (l2.toLit hb2.2.2.2.2).var]
      vars_le := by have := H.vars_le; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      hasC := fun q hq => by
        rcases List.mem_append.mp hq with h1 | h2
        · exact hmono _ _ (H.hasC q h1)
        · exact hhas q h2
      occ := fun q hq u hu => by
        rcases List.mem_append.mp hq with h1 | h2
        · exact List.mem_append_left _ (H.occ q h1 u hu)
        · exact List.mem_append_right _ (hocc q h2 u hu)
      sem := fun α hall =>
        ⟨H.sem α (fun q hq => hall q (List.mem_append_left _ hq)),
         hsem α (fun q hq => hall q (List.mem_append_right _ hq))⟩ }

/-- Add a `HasMuxGate` (`z ↔ if sel then t else f`) to `LocalHyps` (`+9` steps, `+6` vars). -/
def LocalHyps.withMux {n : Nat} {F : CNF n} {st : RawER n}
    {b₀ : DAGResBuilder (erExtendedCNF F st.toERExtDefs)}
    {sB vB : Nat} {P : Assignment (n + st.defs.length) → Prop}
    (H : LocalHyps b₀ sB vB P) {z sel t f : RawLit} (hm : HasMuxGate st z sel t f) :
    let hb1 := hm.g1.bounds; let hb2 := hm.g2.bounds; let hb3 := hm.g3.bounds
    let hz_lt : z.var < n + st.defs.length := by rw [hm.hz]; exact hb3.2.2.1
    LocalHyps b₀ (sB + 9) (vB + 6) (fun α =>
      P α ∧ (z.toLit hz_lt).eval α =
        (if (sel.toLit hb1.2.2.2.1).eval α then (t.toLit hb1.2.2.2.2).eval α
         else (f.toLit hb2.2.2.2.2).eval α)) := by
  intro hb1 hb2 hb3 hz_lt
  obtain ⟨⟨b1, qs⟩, hlen, hmono, hhas, hocc, hsem⟩ := pushMuxGateHyps H.out hm
  dsimp only at hlen hmono hhas hocc hsem
  refine
    { out := b1
      le := by have := H.le; omega
      up := by have := H.up; omega
      mono := fun i X hi => hmono _ _ (H.mono _ _ hi)
      hyps := H.hyps ++ qs
      vars := H.vars ++ [⟨hm.u1.var, hb1.2.2.1⟩, ⟨hm.u2.var, hb2.2.2.1⟩, ⟨hm.u3.var, hb3.2.2.1⟩,
        (sel.toLit hb1.2.2.2.1).var, (t.toLit hb1.2.2.2.2).var, (f.toLit hb2.2.2.2.2).var]
      vars_le := by have := H.vars_le; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      hasC := fun q hq => by
        rcases List.mem_append.mp hq with h1 | h2
        · exact hmono _ _ (H.hasC q h1)
        · exact hhas q h2
      occ := fun q hq u hu => by
        rcases List.mem_append.mp hq with h1 | h2
        · exact List.mem_append_left _ (H.occ q h1 u hu)
        · exact List.mem_append_right _ (hocc q h2 u hu)
      sem := fun α hall =>
        ⟨H.sem α (fun q hq => hall q (List.mem_append_left _ hq)),
         hsem α (fun q hq => hall q (List.mem_append_right _ hq))⟩ }

/-- Add a `HasXorProdGate` (`z ↔ s ⊕ (a ∧ b)`) to `LocalHyps` (`+12` steps, `+7` vars). -/
def LocalHyps.withXorProd {n : Nat} {F : CNF n} {st : RawER n}
    {b₀ : DAGResBuilder (erExtendedCNF F st.toERExtDefs)}
    {sB vB : Nat} {P : Assignment (n + st.defs.length) → Prop}
    (H : LocalHyps b₀ sB vB P) {z s a bLit : RawLit} (hxp : HasXorProdGate st z s a bLit) :
    let hbp := hxp.gProd.bounds; let hb1 := hxp.gXor.g1.bounds
    let hb3 := hxp.gXor.g3.bounds
    let hz_lt : z.var < n + st.defs.length := by rw [hxp.gXor.hz]; exact hb3.2.2.1
    LocalHyps b₀ (sB + 12) (vB + 7) (fun α =>
      P α ∧ (z.toLit hz_lt).eval α =
        xor ((s.toLit hb1.2.2.2.1).eval α)
          ((a.toLit hbp.2.2.2.1).eval α && (bLit.toLit hbp.2.2.2.2).eval α)) := by
  intro hbp hb1 hb3 hz_lt
  let hb2 := hxp.gXor.g2.bounds
  obtain ⟨⟨b1, qs⟩, hlen, hmono, hhas, hocc, hsem⟩ := pushXorProdGateHyps H.out hxp
  dsimp only at hlen hmono hhas hocc hsem
  refine
    { out := b1
      le := by have := H.le; omega
      up := by have := H.up; omega
      mono := fun i X hi => hmono _ _ (H.mono _ _ hi)
      hyps := H.hyps ++ qs
      vars := H.vars ++ [⟨hxp.prod.var, hbp.2.2.1⟩, ⟨hxp.gXor.u1.var, hb1.2.2.1⟩,
        ⟨hxp.gXor.u2.var, hb2.2.2.1⟩, ⟨hxp.gXor.u3.var, hb3.2.2.1⟩,
        (s.toLit hb1.2.2.2.1).var, (a.toLit hbp.2.2.2.1).var, (bLit.toLit hbp.2.2.2.2).var]
      vars_le := by have := H.vars_le; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      hasC := fun q hq => by
        rcases List.mem_append.mp hq with h1 | h2
        · exact hmono _ _ (H.hasC q h1)
        · exact hhas q h2
      occ := fun q hq u hu => by
        rcases List.mem_append.mp hq with h1 | h2
        · exact List.mem_append_left _ (H.occ q h1 u hu)
        · exact List.mem_append_right _ (hocc q h2 u hu)
      sem := fun α hall =>
        ⟨H.sem α (fun q hq => hall q (List.mem_append_left _ hq)),
         hsem α (fun q hq => hall q (List.mem_append_right _ hq))⟩ }

/-- Add the `8` axiom clauses of `xorProdStepClauses s' s a b` from `extCNF` (`+8` steps, `+4` vars). -/
def LocalHyps.withAxXorStep {N : Nat} {extCNF : CNF N} {b₀ : DAGResBuilder extCNF}
    {sB vB : Nat} {P : Assignment N → Prop}
    (H : LocalHyps b₀ sB vB P) (s' s a b : Fin N)
    (hmem : ∀ c ∈ xorProdStepClauses s' s a b, c ∈ extCNF) :
    LocalHyps b₀ (sB + 8) (vB + 4) (fun α =>
      P α ∧ α s' = xor (α s) (α a && α b)) := by
  obtain ⟨⟨b1, qs⟩, hlen, hmono, hmap, hhas⟩ := dagPushAxList H.out (xorProdStepClauses s' s a b) hmem
  dsimp only at hlen hmono hmap hhas
  have h8 : (xorProdStepClauses s' s a b).length = 8 := rfl
  refine
    { out := b1
      le := by have := H.le; omega
      up := by have := H.up; rw [h8] at hlen; omega
      mono := fun i X hi => hmono _ _ (H.mono _ _ hi)
      hyps := H.hyps ++ qs
      vars := H.vars ++ [s', s, a, b]
      vars_le := by have := H.vars_le; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      hasC := fun q hq => by
        rcases List.mem_append.mp hq with h1 | h2
        · exact hmono _ _ (H.hasC q h1)
        · exact hhas q h2
      occ := fun q hq u hu => by
        rcases List.mem_append.mp hq with h1 | h2
        · exact List.mem_append_left _ (H.occ q h1 u hu)
        · refine List.mem_append_right _ ?_
          rcases q with ⟨qi, qc⟩
          have hqm : qc ∈ xorProdStepClauses s' s a b := by
            rw [← hmap]; exact List.mem_map.mpr ⟨(qi, qc), h2, rfl⟩
          simp only [xorProdStepClauses, List.mem_cons, List.not_mem_nil, or_false] at hqm
          rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu <;>
            rcases hu with rfl | rfl | rfl | rfl <;> simp
      sem := fun α hall =>
        ⟨H.sem α (fun q hq => hall q (List.mem_append_left _ hq)), by
          refine (xorProdStepClauses_eval_iff s' s a b α).mp fun c hc => ?_
          rw [← hmap] at hc
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
          exact hall q (List.mem_append_right _ hq)⟩ }

/-- Derive any non-tautological clause `cur` entailed by `P` in `≤ sB + 2 * 2 ^ vB` steps. -/
def LocalHyps.derive {N : Nat} {extCNF : CNF N} {b₀ : DAGResBuilder extCNF}
    {sB vB : Nat} {P : Assignment N → Prop}
    (H : LocalHyps b₀ sB vB P) (cur : Clause N) (hnt : ∀ l ∈ cur, l.neg ∉ cur)
    (hEntails : ∀ α : Assignment N, P α → cur.eval α = true) :
    DAGResStepOut b₀ (sB + 2 * 2 ^ vB) cur := by
  let st := dagDeriveLocal H.hyps H.vars H.out H.hasC cur hnt
    (fun q hq u hu => Or.inl (H.occ q hq u hu))
    (fun α hall => hEntails α (H.sem α hall))
  have hpow : 2 ^ H.vars.length ≤ 2 ^ vB := Nat.pow_le_pow_right (by decide) H.vars_le
  exact
    { out := st.out
      lt := Nat.lt_of_le_of_lt H.le st.lt
      up := by have := H.up; have := st.up; omega
      idx := st.idx
      hasC := st.hasC
      mono := fun i X hi => st.mono _ _ (H.mono _ _ hi)
      lastEq := st.lastEq }

/-! ### Subsection 2.1: Indexed Folds & `StepEqWitness` (`s' ↔ s ⊕ (a ∧ b)`) -/

/-- Single step output of `foldRawFin`. -/
structure FoldRawStep {n : Nat} (st : RawER n) (g : Nat) (Out : RawER n → Type) where
  stOut : RawER n
  pref : st.IsPrefix stOut
  len_le : stOut.defs.length ≤ st.defs.length + g
  val : Out stOut

/-- Result of folding a parameterized `RawER` step across `Fin K`. -/
structure FoldRawRes {n : Nat} (st₀ : RawER n) (K g : Nat) (Out : RawER n → Fin K → Type) where
  stOut : RawER n
  pref : st₀.IsPrefix stOut
  len_le : stOut.defs.length ≤ st₀.defs.length + K * g
  vals : (k : Fin K) → Out stOut k

private def castRawOut {n K : Nat} (Out : RawER n → Fin K → Type) (st : RawER n)
    {a b : Fin K} (h : a = b) (x : Out st a) : Out st b := by
  subst h; exact x

/-- Fold a parameterized `RawER` step across `Fin K` with monotonic output family `Out`. -/
def foldRawFin {n : Nat} (g : Nat) :
    ∀ (K : Nat) (Out : RawER n → Fin K → Type)
      (_monoOut : ∀ {k : Fin K} {st₁ st₂ : RawER n}, st₁.IsPrefix st₂ → Out st₁ k → Out st₂ k)
      (st₀ : RawER n)
      (_step : (k : Fin K) → (st : RawER n) → st₀.IsPrefix st →
        FoldRawStep st g (fun st' => Out st' k)),
      FoldRawRes st₀ K g Out
  | 0, _, _, st₀, _ =>
      ⟨st₀, .refl _, by simp, fun k => Fin.elim0 k⟩
  | K + 1, Out, monoOut, st₀, step =>
      let rInit := foldRawFin g K (fun st k => Out st k.castSucc)
        (fun hp x => monoOut hp x) st₀ (fun k st hp => step k.castSucc st hp)
      let rLast := step (Fin.last K) rInit.stOut rInit.pref
      { stOut := rLast.stOut
        pref := rInit.pref.trans rLast.pref
        len_le := by
          have h1 := rInit.len_le; have h2 := rLast.len_le
          rw [Nat.succ_mul]; omega
        vals := fun k =>
          if hk : k.val < K then
            castRawOut Out rLast.stOut (Fin.ext rfl) (monoOut rLast.pref (rInit.vals ⟨k.val, hk⟩))
          else
            castRawOut Out rLast.stOut
              (Fin.ext (by have := k.isLt; dsimp only [Fin.last]; omega)) rLast.val }

/-- Result of folding a `DAGResStepOut` derivation across `Fin K`. -/
structure FoldDagRes {N : Nat} {extCNF : CNF N}
    (b₀ : DAGResBuilder extCNF) (K C : Nat) (goal : Fin K → Clause N) where
  out : DAGResBuilder extCNF
  up : out.steps.length ≤ b₀.steps.length + K * C
  mono : ∀ i X, b₀.HasClause i X → out.HasClause i X
  idxs : (k : Fin K) → { idx : Nat // out.HasClause idx (goal k) }

/-- Fold a `DAGResStepOut` derivation across `Fin K`. -/
def foldDagFin {N : Nat} {extCNF : CNF N} (C : Nat) :
    ∀ (K : Nat) (goal : Fin K → Clause N) (b₀ : DAGResBuilder extCNF)
      (_step : (k : Fin K) → (b : DAGResBuilder extCNF) →
        (∀ i X, b₀.HasClause i X → b.HasClause i X) → DAGResStepOut b C (goal k)),
      FoldDagRes b₀ K C goal
  | 0, _, b₀, _ =>
      ⟨b₀, by simp, fun _ _ h => h, fun k => Fin.elim0 k⟩
  | K + 1, goal, b₀, step =>
      let rInit := foldDagFin C K (fun k => goal k.castSucc) b₀
        (fun k b hm => step k.castSucc b hm)
      let rLast := step (Fin.last K) rInit.out rInit.mono
      { out := rLast.out
        up := by
          have h1 := rInit.up; have h2 := rLast.up
          rw [Nat.succ_mul]; omega
        mono := fun i X hi => rLast.mono _ _ (rInit.mono _ _ hi)
        idxs := fun k =>
          if hk : k.val < K then
            let prev := rInit.idxs ⟨k.val, hk⟩
            have hcast : goal (⟨k.val, hk⟩ : Fin K).castSucc = goal k :=
              congrArg goal (Fin.ext rfl)
            ⟨prev.1, by rw [← hcast]; exact rLast.mono _ _ prev.2⟩
          else
            have hlast : goal (Fin.last K) = goal k :=
              congrArg goal (Fin.ext (by have := k.isLt; dsimp only [Fin.last]; omega))
            ⟨rLast.idx, by rw [← hlast]; exact rLast.hasC⟩ }

/-- `7`-gate witness encoding `eqLit ↔ (s' == (s ⊕ (a ∧ b)))`. -/
structure StepEqWitness {n : Nat} (st : RawER n) (eqLit s' s a b : RawLit) where
  rhs : RawLit
  diff : RawLit
  heq : eqLit = diff.neg
  gRhs : HasXorProdGate st rhs s a b
  gDiff : HasXorGate st diff s' rhs

/-- Monotonicity of `StepEqWitness` under `RawER.IsPrefix`. -/
def StepEqWitness.mono {n : Nat} {st₁ st₂ : RawER n} {eqLit s' s a b : RawLit}
    (hp : st₁.IsPrefix st₂) (hw : StepEqWitness st₁ eqLit s' s a b) :
    StepEqWitness st₂ eqLit s' s a b :=
  ⟨hw.rhs, hw.diff, hw.heq, hw.gRhs.mono hp, hw.gDiff.mono hp⟩

/-- Bundled output of `RawER.emitStepEq`. -/
structure StepEqEmit {n : Nat} (st : RawER n) (s' s a b : RawLit) where
  stOut : RawER n
  eqLit : RawLit
  wit : StepEqWitness stOut eqLit s' s a b
  pref : st.IsPrefix stOut
  len : stOut.defs.length = st.defs.length + 7
  wlt : WireLt stOut eqLit

/-- Allocate a `7`-gate equality tracker `eqLit ↔ (s' == (s ⊕ (a ∧ b)))`. -/
def RawER.emitStepEq {n : Nat} (st : RawER n) (s' s a b : RawLit)
    (hs' : WireLt st s') (hs : WireLt st s) (ha : WireLt st a) (hb : WireLt st b) :
    StepEqEmit st s' s a b :=
  let xp := st.emitXorProd s a b hs ha hb
  let xd := xp.stOut.emitXor s' xp.z (hs'.mono xp.pref) xp.wlt
  { stOut := xd.stOut
    eqLit := xd.z.neg
    wit := ⟨xp.z, xd.z, rfl, xp.gate.mono xd.pref, xd.gate⟩
    pref := xp.pref.trans xd.pref
    len := by have := xp.len; have := xd.len; omega
    wlt := xd.wlt.neg }

/-- Add a `StepEqWitness` (`eqLit ↔ (s' == (s ⊕ (a ∧ b)))`) to `LocalHyps` (`+21` steps, `+12` vars). -/
def LocalHyps.withStepEq {n : Nat} {F : CNF n} {st : RawER n}
    {b₀ : DAGResBuilder (erExtendedCNF F st.toERExtDefs)}
    {sB vB : Nat} {P : Assignment (n + st.defs.length) → Prop}
    (H : LocalHyps b₀ sB vB P) {eqLit s' s a bLit : RawLit}
    (hw : StepEqWitness st eqLit s' s a bLit) :
    let hs' := hw.gDiff.g1.bounds.2.2.2.1
    let hs := hw.gRhs.gXor.g1.bounds.2.2.2.1
    let ha := hw.gRhs.gProd.bounds.2.2.2.1
    let hb := hw.gRhs.gProd.bounds.2.2.2.2
    let heq_lt : eqLit.var < n + st.defs.length := by
      rw [hw.heq, rawLit_neg_var, hw.gDiff.hz, rawLit_neg_var]
      exact hw.gDiff.g3.bounds.2.2.1
    LocalHyps b₀ (sB + 21) (vB + 12) (fun α =>
      P α ∧ (eqLit.toLit heq_lt).eval α =
        ((s'.toLit hs').eval α ==
          xor ((s.toLit hs).eval α) ((a.toLit ha).eval α && (bLit.toLit hb).eval α))) := by
  intro hs' hs ha hb heq_lt
  let H1 := H.withXorProd hw.gRhs
  let H2 := H1.withXor hw.gDiff
  exact
    { out := H2.out
      le := H2.le
      up := by have := H2.up; omega
      mono := H2.mono
      hyps := H2.hyps
      vars := H2.vars
      vars_le := by have := H2.vars_le; omega
      hasC := H2.hasC
      occ := H2.occ
      sem := fun α hall => by
        obtain ⟨⟨hp, hrhs⟩, hdiff⟩ := H2.sem α hall
        refine ⟨hp, ?_⟩
        have hdn : hw.diff.neg.var < n + st.defs.length := by
          rw [rawLit_neg_var, hw.gDiff.hz, rawLit_neg_var]
          exact hw.gDiff.g3.bounds.2.2.1
        have hd_lt : hw.diff.var < n + st.defs.length := by
          rw [hw.gDiff.hz, rawLit_neg_var]
          exact hw.gDiff.g3.bounds.2.2.1
        have heq_ev : (eqLit.toLit heq_lt).eval α = !((hw.diff.toLit hd_lt).eval α) := by
          rw [show eqLit.toLit heq_lt = hw.diff.neg.toLit hdn from toLit_congr hw.heq heq_lt hdn,
            toLit_eval_neg (N := n + st.defs.length) hw.diff hdn hd_lt α]
        have hrhs_same : (hw.rhs.toLit hw.gDiff.g2.bounds.2.2.2.2).eval α =
            (hw.rhs.toLit (by rw [hw.gRhs.gXor.hz]; exact hw.gRhs.gXor.g3.bounds.2.2.1)).eval α := rfl
        rw [heq_ev, hdiff, hrhs_same, hrhs]
        cases ((s'.toLit hs').eval α) <;>
          cases (xor ((s.toLit hs).eval α) ((a.toLit ha).eval α && (bLit.toLit hb).eval α)) <;>
          rfl }

/-! ### Subsection 2.2: Universal `genMatInvF2CNF` Output Reduction Adapter -/

/-- Select the source `RawLit` corresponding to `v : Fin (genMatInvVars m' s')`. -/
def selectGenMatInvSrc {m' s' : Nat}
    (srcA : Fin m' → Fin s' → RawLit)
    (srcB : Fin s' → Fin m' → RawLit)
    (srcS : Fin m' → Fin m' → Fin (s' + 1) → RawLit)
    (v : Fin (genMatInvVars m' s')) : RawLit :=
  match decodeGenMatInvVar v with
  | .varA i k => srcA i k
  | .varB k j => srcB k j
  | .varS i j r => srcS i j r

private def appendCopiesLoop {n₁ V₂ : Nat} (src : Fin V₂ → RawLit)
    (st₀ : RawER n₁) (hsrc : ∀ v : Fin V₂, WireLt st₀ (src v)) :
    ∀ (m : Nat) (_hm : m ≤ V₂),
    { st : RawER n₁ //
      st₀.IsPrefix st ∧
      st.defs.length = st₀.defs.length + m ∧
      ∀ (u : Nat) (hu : u < m),
        let v : Fin V₂ := ⟨u, Nat.lt_of_lt_of_le hu _hm⟩
        HasAndGate st ⟨n₁ + (st₀.defs.length + u), true⟩ (src v) (src v) }
  | 0, _ => ⟨st₀, .refl _, by simp, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩
  | m + 1, hm => by
      obtain ⟨st1, hp1, hl1, hg1⟩ := appendCopiesLoop src st₀ hsrc m (by omega)
      let vLast : Fin V₂ := ⟨m, hm⟩
      let sc := st1.emitCopy (src vLast) ((hsrc vLast).mono hp1)
      let st2 := sc.1.1
      have hp2 : st1.IsPrefix st2 := sc.2.1
      have hl2 : st2.defs.length = st1.defs.length + 1 := sc.2.2.1
      have hz2 : sc.1.2 = ⟨n₁ + st1.defs.length, true⟩ := sc.2.2.2.1
      have hg2 : HasAndGate st2 sc.1.2 (src vLast) (src vLast) := sc.2.2.2.2.1
      refine ⟨st2, hp1.trans hp2, by omega, fun u hu => ?_⟩
      by_cases hum : u < m
      · exact (hg1 u hum).mono hp2
      · have hueq : u = m := by omega
        subst hueq
        have hzeq : (⟨n₁ + (st₀.defs.length + u), true⟩ : RawLit) = sc.1.2 := by
          rw [hz2, hl1]
        rw [hzeq]
        exact hg2

/-- Bundled result of `appendGenMatInvCopies`. -/
structure GenMatInvCopiesOut {n₁ : Nat} (st₀ : RawER n₁) (m' s' : Nat)
    (srcA : Fin m' → Fin s' → RawLit)
    (srcB : Fin s' → Fin m' → RawLit)
    (srcS : Fin m' → Fin m' → Fin (s' + 1) → RawLit) where
  stOut : RawER n₁
  pref : st₀.IsPrefix stOut
  len_eq : stOut.defs.length = st₀.defs.length + genMatInvVars m' s'
  copyLit : Fin (genMatInvVars m' s') → RawLit
  copy_eq : ∀ v, copyLit v = ⟨n₁ + (st₀.defs.length + v.val), true⟩
  copy_gate : ∀ v, HasAndGate stOut (copyLit v)
    (selectGenMatInvSrc srcA srcB srcS v) (selectGenMatInvSrc srcA srcB srcS v)
  varMap : Fin (genMatInvVars m' s') → Fin (n₁ + stOut.defs.length)
  varMap_val : ∀ v, (varMap v).val = n₁ + (st₀.defs.length + v.val)
  varMap_inj : Function.Injective varMap

/-- Append `genMatInvVars m' s'` fresh copy wires `z_v ↔ (src_v ∧ src_v)` onto `st₀ : RawER n₁`. -/
def appendGenMatInvCopies {n₁ m' s' : Nat} (st₀ : RawER n₁)
    (srcA : Fin m' → Fin s' → RawLit)
    (srcB : Fin s' → Fin m' → RawLit)
    (srcS : Fin m' → Fin m' → Fin (s' + 1) → RawLit)
    (hA : ∀ i k, WireLt st₀ (srcA i k))
    (hB : ∀ k j, WireLt st₀ (srcB k j))
    (hS : ∀ i j r, WireLt st₀ (srcS i j r)) :
    GenMatInvCopiesOut st₀ m' s' srcA srcB srcS := by
  let V₂ := genMatInvVars m' s'
  have hsrc : ∀ v : Fin V₂, WireLt st₀ (selectGenMatInvSrc srcA srcB srcS v) := fun v => by
    dsimp only [selectGenMatInvSrc]
    cases decodeGenMatInvVar v with
    | varA i k => exact hA i k
    | varB k j => exact hB k j
    | varS i j r => exact hS i j r
  obtain ⟨stOut, hpref, hlen, hgates⟩ :=
    appendCopiesLoop (selectGenMatInvSrc srcA srcB srcS) st₀ hsrc V₂ (Nat.le_refl _)
  refine
    { stOut := stOut
      pref := hpref
      len_eq := hlen
      copyLit := fun v => ⟨n₁ + (st₀.defs.length + v.val), true⟩
      copy_eq := fun _ => rfl
      copy_gate := fun v => hgates v.val v.isLt
      varMap := fun v => ⟨n₁ + (st₀.defs.length + v.val), by have := v.isLt; omega⟩
      varMap_val := fun _ => rfl
      varMap_inj := fun v₁ v₂ h => by
        have hv := congrArg Fin.val h
        dsimp only at hv
        exact Fin.ext (by omega) }

/-- Computable syntactic classification of any clause `c ∈ genMatInvF2CNF m' s'`. -/
inductive GenClauseShape (m' s' : Nat) : Clause (genMatInvVars m' s') → Type where
  | init (i j : Fin m') :
      GenClauseShape m' s' [⟨genVarS i j ⟨0, Nat.zero_lt_succ s'⟩, false⟩]
  | step (i j : Fin m') (k : Fin s') {c : Clause (genMatInvVars m' s')}
      (hc : c ∈ xorProdStepClauses (genVarS i j k.succ) (genVarS i j k.castSucc)
        (genVarA i k) (genVarB k j)) :
      GenClauseShape m' s' c
  | last (i j : Fin m') :
      GenClauseShape m' s' [⟨genVarS i j (Fin.last s'), decide (i = j)⟩]

private def classifyCellClause {m' s' : Nat} (i j : Fin m')
    (c : Clause (genMatInvVars m' s')) (hc : c ∈ genCellClauses m' s' i j) :
    GenClauseShape m' s' c :=
  if h1 : c = [⟨genVarS i j ⟨0, Nat.zero_lt_succ s'⟩, false⟩] then
    h1 ▸ .init i j
  else if h3 : c = [⟨genVarS i j (Fin.last s'), decide (i = j)⟩] then
    h3 ▸ .last i j
  else
    match hfind : (List.finRange s').find? (fun k =>
      decide (c ∈ xorProdStepClauses (genVarS i j k.succ) (genVarS i j k.castSucc)
        (genVarA i k) (genVarB k j))) with
    | some k =>
        have hk : c ∈ xorProdStepClauses (genVarS i j k.succ) (genVarS i j k.castSucc)
            (genVarA i k) (genVarB k j) :=
          of_decide_eq_true (List.find?_eq_some_iff_append.mp hfind).1
        .step i j k hk
    | none =>
        False.elim (by
          dsimp only [genCellClauses] at hc
          rcases List.mem_append.mp hc with h12 | hl
          · rcases List.mem_append.mp h12 with hi | hm
            · exact h1 (List.mem_singleton.mp hi)
            · obtain ⟨k, hk_mem, hkc⟩ := List.mem_flatMap.mp hm
              have hno := (List.find?_eq_none.mp hfind) k hk_mem
              exact absurd (decide_eq_true hkc) hno
          · exact h3 (List.mem_singleton.mp hl))

/-- Computably classify any `c ∈ genMatInvF2CNF m' s'` into `.init`, `.step`, or `.last`. -/
def classifyGenMatInvClause {m' s' : Nat} (c : Clause (genMatInvVars m' s'))
    (hc : c ∈ genMatInvF2CNF m' s') : GenClauseShape m' s' c :=
  match hfind : (List.finRange (m' * m')).find? (fun u =>
    let ij := unflatSq u
    decide (c ∈ genCellClauses m' s' ij.1 ij.2)) with
  | some u =>
      have hcu : c ∈ genCellClauses m' s' (unflatSq u).1 (unflatSq u).2 :=
        of_decide_eq_true (List.find?_eq_some_iff_append.mp hfind).1
      classifyCellClause (unflatSq u).1 (unflatSq u).2 c hcu
  | none =>
      False.elim (by
        dsimp only [genMatInvF2CNF] at hc
        obtain ⟨u, hu_mem, hcu⟩ := List.mem_flatMap.mp hc
        have hno := (List.find?_eq_none.mp hfind) u hu_mem
        exact absurd (decide_eq_true hcu) hno)

private theorem genStepVars_distinct {m' s' : Nat} (i j : Fin m') (k : Fin s') :
    genVarS i j k.succ ≠ genVarS i j k.castSucc ∧
    genVarS i j k.succ ≠ genVarA i k ∧
    genVarS i j k.succ ≠ genVarB k j ∧
    genVarS i j k.castSucc ≠ genVarA i k ∧
    genVarS i j k.castSucc ≠ genVarB k j ∧
    genVarA i k ≠ genVarB k j := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hd := congrArg decodeGenMatInvVar h
    simp only [decodeGenMatInvVar_genVarS, GenMatInvRole.varS.injEq] at hd
    have hv := congrArg Fin.val hd.2.2
    dsimp only [Fin.val_succ, Fin.val_castSucc] at hv
    omega
  · intro h; have hd := congrArg decodeGenMatInvVar h; simp at hd
  · intro h; have hd := congrArg decodeGenMatInvVar h; simp at hd
  · intro h; have hd := congrArg decodeGenMatInvVar h; simp at hd
  · intro h; have hd := congrArg decodeGenMatInvVar h; simp at hd
  · intro h; have hd := congrArg decodeGenMatInvVar h; simp at hd

/-- **Universal `genMatInvF2CNF` Output Reduction Adapter (`finishGenMatInvERReduction`):**
Given unit clauses for initial zeros, step equalities (`StepEqWitness`), and final diagonal targets
over `(srcA, srcB, srcS)`, derives every mapped clause of `genMatInvF2CNF m' s'` and packages a
complete `ERReduction F (genMatInvF2CNF m' s')`. -/
def finishGenMatInvERReduction {n₁ m' s' : Nat} {F : CNF n₁} {st₀ : RawER n₁}
    {srcA : Fin m' → Fin s' → RawLit}
    {srcB : Fin s' → Fin m' → RawLit}
    {srcS : Fin m' → Fin m' → Fin (s' + 1) → RawLit}
    {eqW : Fin m' → Fin m' → Fin s' → RawLit}
    (cp : GenMatInvCopiesOut st₀ m' s' srcA srcB srcS)
    (hS : ∀ i j r, WireLt cp.stOut (srcS i j r))
    (heqW : ∀ i j k, WireLt cp.stOut (eqW i j k))
    (stepW : ∀ (i j : Fin m') (k : Fin s'),
      StepEqWitness cp.stOut (eqW i j k) (srcS i j k.succ) (srcS i j k.castSucc)
        (srcA i k) (srcB k j))
    (b₀ : DAGResBuilder (erExtendedCNF F cp.stOut.toERExtDefs))
    (hasInit : ∀ i j : Fin m',
      { idx : Nat // b₀.HasClause idx [((srcS i j ⟨0, Nat.zero_lt_succ s'⟩).neg).toLit (hS i j _)] })
    (hasStep : ∀ (i j : Fin m') (k : Fin s'),
      { idx : Nat // b₀.HasClause idx [(eqW i j k).toLit (heqW i j k)] })
    (hasLast : ∀ i j : Fin m',
      { idx : Nat // b₀.HasClause idx
        [(if i = j then srcS i j (Fin.last s') else (srcS i j (Fin.last s')).neg).toLit
          (by split_ifs <;> exact hS i j _)] }) :
    { R : ERReduction F (genMatInvF2CNF m' s') //
      R.extCount = cp.stOut.defs.length ∧
      R.builder.steps.length ≤
        b₀.steps.length + ((m' * m') * (8 * s' + 2)) * (33 + 2 * 2 ^ 25) } := by
  let G := genMatInvF2CNF m' s'
  let Cstep := 33 + 2 * 2 ^ 25
  have copy_toLit_eq : ∀ (v : Fin (genMatInvVars m' s'))
      (h : (cp.copyLit v).var < n₁ + cp.stOut.defs.length),
      (cp.copyLit v).toLit h = ⟨cp.varMap v, true⟩ := fun v h => by
    have hraw : (⟨n₁ + (st₀.defs.length + v.val), true⟩ : RawLit).var <
        n₁ + cp.stOut.defs.length := by
      dsimp only
      have := v.isLt; have := cp.len_eq; omega
    refine (toLit_congr (cp.copy_eq v) h hraw).trans ?_
    dsimp only [RawLit.toLit]
    congr 1
    exact Fin.ext (cp.varMap_val v).symm
  have deriveOne : ∀ (c : Clause (genMatInvVars m' s')), c ∈ G →
      ∀ (b : DAGResBuilder (erExtendedCNF F cp.stOut.toERExtDefs)),
        (∀ idx X, b₀.HasClause idx X → b.HasClause idx X) →
        DAGResStepOut b Cstep (mapClauseVar cp.varMap c) := by
    intro c hc b hmono
    cases classifyGenMatInvClause c hc with
    | init i j =>
        let v0 := genVarS i j ⟨0, Nat.zero_lt_succ s'⟩
        have hg0 := cp.copy_gate v0
        dsimp only [selectGenMatInvSrc] at hg0
        rw [decodeGenMatInvVar_genVarS] at hg0
        dsimp only at hg0
        let H0 := (LocalHyps.empty b).withUnit (hasInit i j).1 _ (hmono _ _ (hasInit i j).2)
        let H1 := H0.withAnd hg0
        have hgoal_eq : mapClauseVar cp.varMap [⟨v0, false⟩] = [⟨cp.varMap v0, false⟩] := rfl
        rw [hgoal_eq]
        refine dagStepWeakenBound (H1.derive [⟨cp.varMap v0, false⟩] (unit_nonTaut _) ?_)
          (by dsimp only [Cstep]; omega)
        rintro α ⟨⟨_, hinit_ev⟩, hcopy_ev⟩
        rw [copy_toLit_eq v0 hg0.bounds.2.2.1] at hcopy_ev
        have hneg_ev := toLit_eval_neg (N := n₁ + cp.stOut.defs.length)
          (srcS i j ⟨0, Nat.zero_lt_succ s'⟩) (hS i j _) hg0.bounds.2.2.2.1 α
        rw [hneg_ev] at hinit_ev
        have hs_eq : ((srcS i j ⟨0, Nat.zero_lt_succ s'⟩).toLit hg0.bounds.2.2.2.1).eval α = false := by
          cases h : ((srcS i j ⟨0, Nat.zero_lt_succ s'⟩).toLit hg0.bounds.2.2.2.1).eval α <;>
            simp_all
        rw [hs_eq] at hcopy_ev
        dsimp only [Clause.eval, List.any, Lit.eval] at hcopy_ev ⊢
        cases h : α (cp.varMap v0) <;> simp_all
    | last i j =>
        let vl := genVarS i j (Fin.last s')
        have hgl := cp.copy_gate vl
        dsimp only [selectGenMatInvSrc] at hgl
        rw [decodeGenMatInvVar_genVarS] at hgl
        dsimp only at hgl
        let H0 := (LocalHyps.empty b).withUnit (hasLast i j).1 _ (hmono _ _ (hasLast i j).2)
        let H1 := H0.withAnd hgl
        have hgoal_eq : mapClauseVar cp.varMap [⟨vl, decide (i = j)⟩] =
            [⟨cp.varMap vl, decide (i = j)⟩] := rfl
        rw [hgoal_eq]
        refine dagStepWeakenBound
          (H1.derive [⟨cp.varMap vl, decide (i = j)⟩] (unit_nonTaut _) ?_)
          (by dsimp only [Cstep]; omega)
        rintro α ⟨⟨_, hlast_ev⟩, hcopy_ev⟩
        rw [copy_toLit_eq vl hgl.bounds.2.2.1] at hcopy_ev
        let hLastLt : (if i = j then srcS i j (Fin.last s') else (srcS i j (Fin.last s')).neg).var <
            n₁ + cp.stOut.defs.length := by
          split_ifs <;> exact hS i j _
        by_cases hij : i = j
        · have hif : (if i = j then srcS i j (Fin.last s') else (srcS i j (Fin.last s')).neg) =
              srcS i j (Fin.last s') := by simp [hij]
          have hcongr := toLit_congr hif hLastLt hgl.bounds.2.2.2.1
          rw [hcongr] at hlast_ev
          rw [hlast_ev] at hcopy_ev
          simp only [hij, decide_true]
          dsimp only [Clause.eval, List.any, Lit.eval] at hcopy_ev ⊢
          cases h : α (cp.varMap vl) <;> simp_all
        · have hif : (if i = j then srcS i j (Fin.last s') else (srcS i j (Fin.last s')).neg) =
              (srcS i j (Fin.last s')).neg := by simp [hij]
          have hcongr := toLit_congr hif hLastLt (hS i j _)
          rw [hcongr, toLit_eval_neg (N := n₁ + cp.stOut.defs.length)
            (srcS i j (Fin.last s')) (hS i j _) hgl.bounds.2.2.2.1 α] at hlast_ev
          have hs_eq : ((srcS i j (Fin.last s')).toLit hgl.bounds.2.2.2.1).eval α = false := by
            cases h : ((srcS i j (Fin.last s')).toLit hgl.bounds.2.2.2.1).eval α <;> simp_all
          rw [hs_eq] at hcopy_ev
          simp only [hij, decide_false]
          dsimp only [Clause.eval, List.any, Lit.eval] at hcopy_ev ⊢
          cases h : α (cp.varMap vl) <;> simp_all
    | step i j k hc0 =>
        let vs' := genVarS i j k.succ
        let vs := genVarS i j k.castSucc
        let va := genVarA i k
        let vb := genVarB k j
        have hgs' := cp.copy_gate vs'
        have hgs := cp.copy_gate vs
        have hga := cp.copy_gate va
        have hgb := cp.copy_gate vb
        dsimp only [selectGenMatInvSrc] at hgs' hgs hga hgb
        rw [decodeGenMatInvVar_genVarS] at hgs' hgs
        rw [decodeGenMatInvVar_genVarA] at hga
        rw [decodeGenMatInvVar_genVarB] at hgb
        dsimp only at hgs' hgs hga hgb
        let H0 := (LocalHyps.empty b).withUnit (hasStep i j k).1 _ (hmono _ _ (hasStep i j k).2)
        let H1 := H0.withStepEq (stepW i j k)
        let H2 := (((H1.withAnd hgs').withAnd hgs).withAnd hga).withAnd hgb
        have hmap_mem : mapClauseVar cp.varMap c ∈
            xorProdStepClauses (cp.varMap vs') (cp.varMap vs) (cp.varMap va) (cp.varMap vb) := by
          simp only [xorProdStepClauses, List.mem_cons, List.not_mem_nil, or_false] at hc0 ⊢
          rcases hc0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            dsimp only [mapClauseVar, List.map, mapLitVar, vs', vs, va, vb] <;> simp
        obtain ⟨hd1, hd2, hd3, hd4, hd5, hd6⟩ := genStepVars_distinct i j k
        have hnt := xorProdStepClauses_nonTaut
          (fun h => hd1 (cp.varMap_inj h)) (fun h => hd2 (cp.varMap_inj h))
          (fun h => hd3 (cp.varMap_inj h)) (fun h => hd4 (cp.varMap_inj h))
          (fun h => hd5 (cp.varMap_inj h)) (fun h => hd6 (cp.varMap_inj h)) hmap_mem
        refine H2.derive (mapClauseVar cp.varMap c) hnt ?_
        rintro α ⟨⟨⟨⟨⟨⟨_, heq_true⟩, hstep_eq⟩, hcs'⟩, hcs⟩, hca⟩, hcb⟩
        have hlit_ev : ∀ (v : Fin (genMatInvVars m' s'))
            (h : (cp.copyLit v).var < n₁ + cp.stOut.defs.length),
            ((cp.copyLit v).toLit h).eval α = α (cp.varMap v) := fun v h => by
          rw [copy_toLit_eq v h]; dsimp only [Lit.eval]; simp
        rw [hlit_ev vs' hgs'.bounds.2.2.1] at hcs'
        rw [hlit_ev vs hgs.bounds.2.2.1] at hcs
        rw [hlit_ev va hga.bounds.2.2.1] at hca
        rw [hlit_ev vb hgb.bounds.2.2.1] at hcb
        have and_id : ∀ b0 : Bool, (b0 && b0) = b0 := fun b0 => by cases b0 <;> rfl
        have h1 : α (cp.varMap vs') = ((srcS i j k.succ).toLit hgs'.bounds.2.2.2.1).eval α :=
          hcs'.trans (and_id _)
        have h2 : α (cp.varMap vs) = ((srcS i j k.castSucc).toLit hgs.bounds.2.2.2.1).eval α :=
          hcs.trans (and_id _)
        have h3 : α (cp.varMap va) = ((srcA i k).toLit hga.bounds.2.2.2.1).eval α :=
          hca.trans (and_id _)
        have h4 : α (cp.varMap vb) = ((srcB k j).toLit hgb.bounds.2.2.2.1).eval α :=
          hcb.trans (and_id _)
        have heq_same : ((eqW i j k).toLit _).eval α = ((eqW i j k).toLit (heqW i j k)).eval α := rfl
        rw [heq_same, heq_true] at hstep_eq
        have hrel : ((srcS i j k.succ).toLit hgs'.bounds.2.2.2.1).eval α =
            xor (((srcS i j k.castSucc).toLit hgs.bounds.2.2.2.1).eval α)
              (((srcA i k).toLit hga.bounds.2.2.2.1).eval α &&
               ((srcB k j).toLit hgb.bounds.2.2.2.1).eval α) :=
          (beq_iff_eq.mp hstep_eq.symm)
        have hrel_map : α (cp.varMap vs') =
            xor (α (cp.varMap vs)) (α (cp.varMap va) && α (cp.varMap vb)) := by
          rw [h1, h2, h3, h4]; exact hrel
        exact (xorProdStepClauses_eval_iff _ _ _ _ α).mpr hrel_map _ hmap_mem
  let fRes := foldDagFin Cstep G.length (fun t => mapClauseVar cp.varMap (G[t.val]'t.isLt)) b₀
    (fun t b hm => deriveOne (G[t.val]'t.isLt) (List.getElem_mem t.isLt) b hm)
  have hG_len : G.length = (m' * m') * (8 * s' + 2) := (genMatInvF2CNF_len_width m' s').1
  let R : ERReduction F G :=
    { extCount := cp.stOut.defs.length
      extDefs := cp.stOut.toERExtDefs
      extLen := cp.stOut.toERExtDefs_length
      extValid := cp.stOut.toERExtDefs_valid
      varMap := cp.varMap
      builder := fRes.out
      clausesDerived := fun c hc =>
        match hfind : (List.finRange G.length).find? (fun t => decide (G[t.val]'t.isLt = c)) with
        | some t =>
            have htc : G[t.val]'t.isLt = c :=
              of_decide_eq_true (List.find?_eq_some_iff_append.mp hfind).1
            let p := fRes.idxs t
            ⟨p.1, htc ▸ p.2⟩
        | none =>
            False.elim (by
              obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc
              have hno := (List.find?_eq_none.mp hfind) ⟨idx, hidx⟩ (List.mem_finRange _)
              exact absurd (decide_eq_true rfl) hno) }
  refine ⟨R, rfl, ?_⟩
  calc R.builder.steps.length
      = fRes.out.steps.length := rfl
    _ ≤ b₀.steps.length + G.length * Cstep := fRes.up
    _ = b₀.steps.length + ((m' * m') * (8 * s' + 2)) * Cstep := by rw [hG_len]

/-! ### Subsection 2.3: Schur-Complement Elimination & Poly-Size Rectangular `ER` / `EF` Refutations -/

/-- Direct `3`-step Extended Resolution refutation of the `1 × 0` base contradiction
`genMatInvF2CNF 1 0` (`size = 3 ≤ 5`). -/
def erRefuteGen10 : { π : ERProof (genMatInvF2CNF 1 0) // π.size ≤ 5 } := by
  let v0 : Fin (genMatInvVars 1 0) := genVarS 0 0 0
  let s0 : List (DAGResStep (genMatInvVars 1 0)) :=
    [ .axiomClause [⟨v0, true⟩]
    , .axiomClause [⟨v0, false⟩]
    , .resolve v0 0 1 [] ]
  have hval : dagStepsValid (genMatInvF2CNF 1 0) [] s0 = true := by decide
  have hne : s0 ≠ [] := by decide
  have hlast : (s0.getLast hne).clause = [] := rfl
  let dπ : DAGResProof (genMatInvF2CNF 1 0) := ⟨s0, hval, hne, hlast⟩
  have hsize : dπ.size = 3 := rfl
  exact ⟨dagResToER dπ, by rw [dagResToER_size, hsize]; omega⟩

private theorem fregeListFormSize_cons_eq {N : Nat} (φ : FregeFormula N)
    (rest : List (FregeFormula N)) :
    fregeListFormSize (φ :: rest) = φ.formSize + fregeListFormSize rest := by
  have hfold : ∀ (fs : List (FregeFormula N)) (init : Nat),
      fs.foldl (fun acc ψ => acc + ψ.formSize) init =
        init + fs.foldl (fun acc ψ => acc + ψ.formSize) 0 := by
    intro fs
    induction fs with
    | nil => intro init; exact (Nat.add_zero init).symm
    | cons ψ rs ih =>
        intro init
        simp only [List.foldl_cons, Nat.zero_add]
        rw [ih (init + ψ.formSize), ih ψ.formSize, Nat.add_assoc]
  dsimp only [fregeListFormSize]
  simp only [List.foldl_cons, Nat.zero_add]
  exact hfold rest φ.formSize

private theorem list_len_le_fregeListFormSize {N : Nat} :
    ∀ (fs : List (FregeFormula N)), fs.length ≤ fregeListFormSize fs
  | [] => Nat.zero_le _
  | φ :: rest => by
      rw [List.length_cons, fregeListFormSize_cons_eq]
      have hp := FregeFormula.formSize_pos φ
      have ih := list_len_le_fregeListFormSize rest
      omega

/-- Every Extended Frege refutation `π : EFProof cnf` satisfies `π.size ≤ π.symbolSize`. -/
theorem efProof_size_le_symbolSize {n : Nat} {cnf : CNF n} (π : EFProof cnf) :
    π.size ≤ π.symbolSize := by
  have h1 := list_len_le_fregeListFormSize π.extDefs
  rw [π.extLen] at h1
  have h2 := list_len_le_fregeListFormSize (efRun π.extDefs [] π.steps)
  rw [efRun_length, List.length_nil, Nat.zero_add] at h2
  dsimp only [EFProof.size, EFDeriv.size, EFProof.symbolSize, EFDeriv.symbolSize]
  omega

/-- Clause membership in `genCellClauses m s i j` lifts to `genMatInvF2CNF m s`. -/
theorem mem_genMatInvF2CNF_of_cell {m s : Nat} (i j : Fin m)
    {c : Clause (genMatInvVars m s)} (hc : c ∈ genCellClauses m s i j) :
    c ∈ genMatInvF2CNF m s := by
  dsimp only [genMatInvF2CNF]
  refine List.mem_flatMap.mpr ⟨rectFlat i j, List.mem_finRange _, ?_⟩
  rw [unflatSq_rectFlat]
  exact hc

/-- Initial zero-wire unit clause of `genMatInvF2CNF m s` lifted into `erExtendedCNF`. -/
theorem genInit_mem_erExt {m s : Nat} (st : RawER (genMatInvVars m s)) (i j : Fin m) :
    [((RawLit.ofBase (genVarS i j ⟨0, Nat.zero_lt_succ s⟩)).neg).toLit
      (WireLt.ofBase st _)] ∈ erExtendedCNF (genMatInvF2CNF m s) st.toERExtDefs := by
  have hbase : [⟨genVarS i j ⟨0, Nat.zero_lt_succ s⟩, false⟩] ∈ genMatInvF2CNF m s := by
    refine mem_genMatInvF2CNF_of_cell i j ?_
    dsimp only [genCellClauses]
    exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  refine List.mem_append_left _ (List.mem_map.mpr ⟨_, hbase, ?_⟩)
  dsimp only [liftClause, List.map, liftLit, RawLit.toLit, RawLit.ofBase, RawLit.neg]
  exact congrArg (· :: []) (congrArg (Lit.mk · false) (Fin.ext rfl))

/-- Final diagonal-target unit clause of `genMatInvF2CNF m s` lifted into `erExtendedCNF`. -/
theorem genLast_mem_erExt {m s : Nat} (st : RawER (genMatInvVars m s)) (i j : Fin m) :
    [(if i = j then RawLit.ofBase (genVarS i j (Fin.last s))
      else (RawLit.ofBase (genVarS i j (Fin.last s))).neg).toLit
      (by split_ifs <;> exact WireLt.ofBase st _)] ∈
      erExtendedCNF (genMatInvF2CNF m s) st.toERExtDefs := by
  have hbase : [⟨genVarS i j (Fin.last s), decide (i = j)⟩] ∈ genMatInvF2CNF m s := by
    refine mem_genMatInvF2CNF_of_cell i j ?_
    dsimp only [genCellClauses]
    exact List.mem_append_right _ List.mem_cons_self
  refine List.mem_append_left _ (List.mem_map.mpr ⟨_, hbase, ?_⟩)
  dsimp only [liftClause, List.map, liftLit, RawLit.toLit, RawLit.ofBase, RawLit.neg]
  congr 1
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte, decide_true, Lit.mk.injEq, and_true]
    exact Fin.ext rfl
  · simp only [hij, ↓reduceIte, decide_false, Lit.mk.injEq]
    exact ⟨Fin.ext rfl, rfl⟩

/-- Step `xorProdStepClauses` of `genMatInvF2CNF m s` lifted into `erExtendedCNF`. -/
theorem genStep_mem_erExt {m s : Nat} (st : RawER (genMatInvVars m s))
    (i j : Fin m) (k : Fin s) :
    ∀ c ∈ xorProdStepClauses
      (Fin.castAdd st.defs.length (genVarS i j k.succ))
      (Fin.castAdd st.defs.length (genVarS i j k.castSucc))
      (Fin.castAdd st.defs.length (genVarA i k))
      (Fin.castAdd st.defs.length (genVarB k j)),
      c ∈ erExtendedCNF (genMatInvF2CNF m s) st.toERExtDefs := by
  intro c hc
  have hcell : ∀ c0 ∈ xorProdStepClauses (genVarS i j k.succ) (genVarS i j k.castSucc)
      (genVarA i k) (genVarB k j), c0 ∈ genMatInvF2CNF m s := fun c0 hc0 => by
    refine mem_genMatInvF2CNF_of_cell i j ?_
    dsimp only [genCellClauses]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hc0⟩))
  have hmap : (xorProdStepClauses (genVarS i j k.succ) (genVarS i j k.castSucc)
      (genVarA i k) (genVarB k j)).map (liftClause st.defs.length) =
      xorProdStepClauses
        (Fin.castAdd st.defs.length (genVarS i j k.succ))
        (Fin.castAdd st.defs.length (genVarS i j k.castSucc))
        (Fin.castAdd st.defs.length (genVarA i k))
        (Fin.castAdd st.defs.length (genVarB k j)) := rfl
  rw [← hmap] at hc
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  exact List.mem_append_left _ (List.mem_map.mpr ⟨c0, hcell c0 hc0, rfl⟩)

/-- Result of folding a `2D`-indexed `RawER` step across `Fin K₁ × Fin K₂`. -/
structure FoldRawRes2 {n : Nat} (st₀ : RawER n) (K₁ K₂ g : Nat)
    (Out : RawER n → Fin K₁ → Fin K₂ → Type) where
  stOut : RawER n
  pref : st₀.IsPrefix stOut
  len_le : stOut.defs.length ≤ st₀.defs.length + K₁ * (K₂ * g)
  vals : (i : Fin K₁) → (j : Fin K₂) → Out stOut i j

/-- Fold a `2D`-indexed `RawER` step across `Fin K₁ × Fin K₂`. -/
def foldRawFin2 {n : Nat} (g K₁ K₂ : Nat)
    (Out : RawER n → Fin K₁ → Fin K₂ → Type)
    (monoOut : ∀ {i j st₁ st₂}, st₁.IsPrefix st₂ → Out st₁ i j → Out st₂ i j)
    (st₀ : RawER n)
    (step : (i : Fin K₁) → (j : Fin K₂) → (st : RawER n) → st₀.IsPrefix st →
      FoldRawStep st g (fun st' => Out st' i j)) :
    FoldRawRes2 st₀ K₁ K₂ g Out :=
  let r := foldRawFin (K₂ * g) K₁ (fun st i => (j : Fin K₂) → Out st i j)
    (fun hp f j => monoOut hp (f j)) st₀
    (fun i st hp1 =>
      let sub := foldRawFin g K₂ (fun st' j => Out st' i j)
        (fun hp x => monoOut hp x) st (fun j st' hp2 => step i j st' (hp1.trans hp2))
      ⟨sub.stOut, sub.pref, sub.len_le, sub.vals⟩)
  ⟨r.stOut, r.pref, r.len_le, r.vals⟩

/-- Result of folding a `3D`-indexed `RawER` step across `Fin K₁ × Fin K₂ × Fin K₃`. -/
structure FoldRawRes3 {n : Nat} (st₀ : RawER n) (K₁ K₂ K₃ g : Nat)
    (Out : RawER n → Fin K₁ → Fin K₂ → Fin K₃ → Type) where
  stOut : RawER n
  pref : st₀.IsPrefix stOut
  len_le : stOut.defs.length ≤ st₀.defs.length + K₁ * (K₂ * (K₃ * g))
  vals : (i : Fin K₁) → (j : Fin K₂) → (k : Fin K₃) → Out stOut i j k

/-- Fold a `3D`-indexed `RawER` step across `Fin K₁ × Fin K₂ × Fin K₃`. -/
def foldRawFin3 {n : Nat} (g K₁ K₂ K₃ : Nat)
    (Out : RawER n → Fin K₁ → Fin K₂ → Fin K₃ → Type)
    (monoOut : ∀ {i j k st₁ st₂}, st₁.IsPrefix st₂ → Out st₁ i j k → Out st₂ i j k)
    (st₀ : RawER n)
    (step : (i : Fin K₁) → (j : Fin K₂) → (k : Fin K₃) → (st : RawER n) → st₀.IsPrefix st →
      FoldRawStep st g (fun st' => Out st' i j k)) :
    FoldRawRes3 st₀ K₁ K₂ K₃ g Out :=
  let r := foldRawFin (K₂ * (K₃ * g)) K₁ (fun st i => (j : Fin K₂) → (k : Fin K₃) → Out st i j k)
    (fun hp f j k => monoOut hp (f j k)) st₀
    (fun i st hp1 =>
      let sub := foldRawFin2 g K₂ K₃ (fun st' j k => Out st' i j k)
        (fun hp x => monoOut hp x) st (fun j k st' hp2 => step i j k st' (hp1.trans hp2))
      ⟨sub.stOut, sub.pref, sub.len_le, sub.vals⟩)
  ⟨r.stOut, r.pref, r.len_le, r.vals⟩

/-- Result of folding a `2D`-indexed `DAGResStepOut` derivation across `Fin K₁ × Fin K₂`. -/
structure FoldDagRes2 {N : Nat} {extCNF : CNF N}
    (b₀ : DAGResBuilder extCNF) (K₁ K₂ C : Nat) (goal : Fin K₁ → Fin K₂ → Clause N) where
  out : DAGResBuilder extCNF
  up : out.steps.length ≤ b₀.steps.length + K₁ * (K₂ * C)
  mono : ∀ idx X, b₀.HasClause idx X → out.HasClause idx X
  idxs : (i : Fin K₁) → (j : Fin K₂) → { idx : Nat // out.HasClause idx (goal i j) }

/-- Fold a `2D`-indexed `DAGResStepOut` derivation across `Fin K₁ × Fin K₂`. -/
def foldDagFin2 {N : Nat} {extCNF : CNF N} (C : Nat) :
    ∀ (K₁ K₂ : Nat) (goal : Fin K₁ → Fin K₂ → Clause N) (b₀ : DAGResBuilder extCNF)
      (_step : (i : Fin K₁) → (j : Fin K₂) → (b : DAGResBuilder extCNF) →
        (∀ idx X, b₀.HasClause idx X → b.HasClause idx X) → DAGResStepOut b C (goal i j)),
      FoldDagRes2 b₀ K₁ K₂ C goal
  | 0, _, _, b₀, _ => ⟨b₀, by simp, fun _ _ h => h, fun i => Fin.elim0 i⟩
  | K₁ + 1, K₂, goal, b₀, step =>
      let rInit := foldDagFin2 C K₁ K₂ (fun i j => goal i.castSucc j) b₀
        (fun i j b hm => step i.castSucc j b hm)
      let rLast := foldDagFin C K₂ (fun j => goal (Fin.last K₁) j) rInit.out
        (fun j b hm => step (Fin.last K₁) j b (fun idx X h => hm _ _ (rInit.mono _ _ h)))
      { out := rLast.out
        up := by have h1 := rInit.up; have h2 := rLast.up; rw [Nat.succ_mul]; omega
        mono := fun idx X h => rLast.mono _ _ (rInit.mono _ _ h)
        idxs := fun i j =>
          if hi : i.val < K₁ then
            let prev := rInit.idxs ⟨i.val, hi⟩ j
            have hcast : goal (⟨i.val, hi⟩ : Fin K₁).castSucc j = goal i j :=
              congrArg (· j) (congrArg goal (Fin.ext rfl))
            ⟨prev.1, by rw [← hcast]; exact rLast.mono _ _ prev.2⟩
          else
            have hlast : goal (Fin.last K₁) j = goal i j :=
              congrArg (· j) (congrArg goal (Fin.ext (by have := i.isLt; dsimp only [Fin.last]; omega)))
            let cur := rLast.idxs j
            ⟨cur.1, by rw [← hlast]; exact cur.2⟩ }

/-- Result of folding a `3D`-indexed `DAGResStepOut` derivation across `Fin K₁ × Fin K₂ × Fin K₃`. -/
structure FoldDagRes3 {N : Nat} {extCNF : CNF N}
    (b₀ : DAGResBuilder extCNF) (K₁ K₂ K₃ C : Nat)
    (goal : Fin K₁ → Fin K₂ → Fin K₃ → Clause N) where
  out : DAGResBuilder extCNF
  up : out.steps.length ≤ b₀.steps.length + K₁ * (K₂ * (K₃ * C))
  mono : ∀ idx X, b₀.HasClause idx X → out.HasClause idx X
  idxs : (i : Fin K₁) → (j : Fin K₂) → (k : Fin K₃) →
    { idx : Nat // out.HasClause idx (goal i j k) }

/-- Fold a `3D`-indexed `DAGResStepOut` derivation across `Fin K₁ × Fin K₂ × Fin K₃`. -/
def foldDagFin3 {N : Nat} {extCNF : CNF N} (C : Nat) :
    ∀ (K₁ K₂ K₃ : Nat) (goal : Fin K₁ → Fin K₂ → Fin K₃ → Clause N) (b₀ : DAGResBuilder extCNF)
      (_step : (i : Fin K₁) → (j : Fin K₂) → (k : Fin K₃) → (b : DAGResBuilder extCNF) →
        (∀ idx X, b₀.HasClause idx X → b.HasClause idx X) → DAGResStepOut b C (goal i j k)),
      FoldDagRes3 b₀ K₁ K₂ K₃ C goal
  | 0, _, _, _, b₀, _ => ⟨b₀, by simp, fun _ _ h => h, fun i => Fin.elim0 i⟩
  | K₁ + 1, K₂, K₃, goal, b₀, step =>
      let rInit := foldDagFin3 C K₁ K₂ K₃ (fun i j k => goal i.castSucc j k) b₀
        (fun i j k b hm => step i.castSucc j k b hm)
      let rLast := foldDagFin2 C K₂ K₃ (fun j k => goal (Fin.last K₁) j k) rInit.out
        (fun j k b hm => step (Fin.last K₁) j k b (fun idx X h => hm _ _ (rInit.mono _ _ h)))
      { out := rLast.out
        up := by have h1 := rInit.up; have h2 := rLast.up; rw [Nat.succ_mul]; omega
        mono := fun idx X h => rLast.mono _ _ (rInit.mono _ _ h)
        idxs := fun i j k =>
          if hi : i.val < K₁ then
            let prev := rInit.idxs ⟨i.val, hi⟩ j k
            have hcast : goal (⟨i.val, hi⟩ : Fin K₁).castSucc j k = goal i j k :=
              congrArg (fun f => f j k) (congrArg goal (Fin.ext rfl))
            ⟨prev.1, by rw [← hcast]; exact rLast.mono _ _ prev.2⟩
          else
            have hlast : goal (Fin.last K₁) j k = goal i j k :=
              congrArg (fun f => f j k)
                (congrArg goal (Fin.ext (by have := i.isLt; dsimp only [Fin.last]; omega)))
            let cur := rLast.idxs j k
            ⟨cur.1, by rw [← hlast]; exact cur.2⟩ }

/-- Evaluating `(RawLit.ofBase v).toLit h` under `α` equals `α (Fin.castAdd st.defs.length v)`. -/
theorem ofBase_toLit_eval {n : Nat} {st : RawER n} (v : Fin n)
    (h : (RawLit.ofBase v).var < n + st.defs.length)
    (α : Assignment (n + st.defs.length)) :
    ((RawLit.ofBase v).toLit h).eval α = α (Fin.castAdd st.defs.length v) := by
  have hfin : (⟨(RawLit.ofBase v).var, h⟩ : Fin (n + st.defs.length)) =
      Fin.castAdd st.defs.length v := Fin.ext rfl
  dsimp only [RawLit.toLit, Lit.eval]
  rw [hfin]
  dsimp only [RawLit.ofBase]
  simp


/-- Lift a family of polynomial-size `ERProof` refutations on width-`≤ 4` CNFs constructively
(via `ef_p_simulates_er` and `efProof_size_le_symbolSize`) into a family of `EFProof` refutations
with simultaneous polynomial step-size and symbol-size bounds. -/
theorem efProof_of_erProof_poly {α : Type} (V : α → Nat) (F : (x : α) → CNF (V x))
    (param : α → Nat) (cER cF cV d : Nat)
    (hWidth : ∀ x, ∀ c ∈ F x, c.length ≤ 4)
    (hLen : ∀ x, (F x).length ≤ cF * (param x + 2) ^ d)
    (hVar : ∀ x, V x ≤ cV * (param x + 2) ^ d)
    (hER : ∀ x, ∃ π : ERProof (F x), π.size ≤ cER * (param x + 2) ^ d) :
    ∃ C k : Nat, ∀ x : α,
      ∃ π : EFProof (F x),
        π.size ≤ C * (param x + 2) ^ k ∧
        π.symbolSize ≤ C * (param x + 2) ^ k := by
  obtain ⟨cSim, kSim, hSim⟩ := ef_p_simulates_er
  let M := cER + 5 * cF + cV + 2
  refine ⟨cSim * M ^ kSim, d * kSim, fun x => ?_⟩
  obtain ⟨πER, hπER⟩ := hER x
  obtain ⟨πEF, hSym⟩ := hSim πER
  dsimp only [efSymbolSystem, erSystem] at hSym
  have hcs : cnfSize (F x) ≤ (F x).length * 5 :=
    cnfSize_le 5 (F x) (fun c hc => by have := hWidth x c hc; omega)
  have hP1 : 1 ≤ (param x + 2) ^ d := Nat.one_le_pow d (param x + 2) (by omega)
  have hZ : πER.size + cnfSize (F x) + V x + 2 ≤ M * (param x + 2) ^ d := by
    have hL := hLen x
    have hVx := hVar x
    have h2 : 2 ≤ 2 * (param x + 2) ^ d := by omega
    have h5L : (F x).length * 5 ≤ (5 * cF) * (param x + 2) ^ d := by
      calc (F x).length * 5 = 5 * (F x).length := Nat.mul_comm _ _
        _ ≤ 5 * (cF * (param x + 2) ^ d) := Nat.mul_le_mul_left 5 hL
        _ = (5 * cF) * (param x + 2) ^ d := (Nat.mul_assoc _ _ _).symm
    calc πER.size + cnfSize (F x) + V x + 2
        ≤ cER * (param x + 2) ^ d + (5 * cF) * (param x + 2) ^ d +
            cV * (param x + 2) ^ d + 2 * (param x + 2) ^ d := by omega
      _ = M * (param x + 2) ^ d := by dsimp only [M]; ring
  have hPow : (πER.size + cnfSize (F x) + V x + 2) ^ kSim ≤
      M ^ kSim * (param x + 2) ^ (d * kSim) := by
    calc (πER.size + cnfSize (F x) + V x + 2) ^ kSim
        ≤ (M * (param x + 2) ^ d) ^ kSim := Nat.pow_le_pow_left hZ kSim
      _ = M ^ kSim * ((param x + 2) ^ d) ^ kSim := Nat.mul_pow _ _ _
      _ = M ^ kSim * (param x + 2) ^ (d * kSim) := by rw [Nat.pow_mul]
  have hBound : πEF.symbolSize ≤ (cSim * M ^ kSim) * (param x + 2) ^ (d * kSim) := by
    calc πEF.symbolSize
        ≤ cSim * (πER.size + cnfSize (F x) + V x + 2) ^ kSim := hSym
      _ ≤ cSim * (M ^ kSim * (param x + 2) ^ (d * kSim)) := Nat.mul_le_mul_left cSim hPow
      _ = (cSim * M ^ kSim) * (param x + 2) ^ (d * kSim) := (Nat.mul_assoc _ _ _).symm
  exact ⟨πEF, Nat.le_trans (efProof_size_le_symbolSize πEF) hBound, hBound⟩

end PNP.HardMatrixIdentitiesERCore
